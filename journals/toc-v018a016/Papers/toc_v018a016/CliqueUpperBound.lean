module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Austrin, Petteri Kaski, and Kaie Kubjas,
   "Tensor Network Complexity of Multilinear Maps", toc-v018a016, DOI:
   https://doi.org/10.4086/toc.2022.v018a016. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v018a016.Branchwidth
public import Papers.toc_v018a016.ConcreteMaps
public import Papers.toc_v018a016.MatMulSpecDefs
public import Papers.toc_v018a016.RectMatMulExponent
public import Papers.toc_v018a016.Submultiplicativity

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clique-Counting Upper Bound (§5.4, Lemma 5.7) and `K₂` Boundary Witness

This module provides:

* General tree-cost helpers (`execTreeOpCount_le_card_mul_execTreeCost`,
  `execTreeArithOpCount_le_execTreeOpCount`) and Kronecker-power zero-padding for homomorphism
  forms (`paddedHomFormOfKronPow`).
* **Case-1 boundary witness (`theorem_1_1_homForm_counterexample_K2`)**: for `P = K₂`,
  `hypergraphBranchwidth K₂ = 0`, yet `n ^ 2 ≤ mapCost (homFormMap F K₂ n)` for all `n ≥ 1`,
  justifying the `+ n ^ 2` (`+ n ^ k`) term in Lemma 5.6.
* **Lemma 5.7 (`lemma_5_7_cliqueForm`)**: for every `v ≥ 3` and `ε > 0`, the `v`-clique
  homomorphism-counting form `homFormMap F (completeGraph (Fin v)).toUniformHypergraph n` admits a
  zero-padded tensor network execution of cost and operation count
  `O(n ^ (omegaTriple F (v / 3) ((v + 1) / 3) ((v + 2) / 3) + ε))`.
-/

public section

namespace Papers.toc_v018a016

open scoped BigOperators HyperTensorNetwork SocketedMap
open Cslib.Circuits.Frontier.Carving

/-! ### General execution-tree operation count helpers -/

/-- Identity-skipping arithmetic operation count is at most raw operation count. -/
theorem execTreeArithOpCount_le_execTreeOpCount {F : Type*} [CommSemiring F]
    (D : HyperTensorNetwork.{0} F) (t : BinTree D.V) :
    D.execTreeArithOpCount t ≤ D.execTreeOpCount t := by
  induction t with
  | leaf _ => simp
  | node l r ihl ihr =>
    rw [D.execTreeOpCount_node]
    exact (D.execTreeArithOpCount_node_le l r).trans
      (Nat.add_le_add (Nat.add_le_add_left ihl _) ihr)

/-- Fold a nonempty list of binary trees into a left-associated binary tree. -/
private def foldNonemptyTrees {α : Type*} : (ts : List (BinTree α)) → ts ≠ [] → BinTree α
  | t :: rest, _ => rest.foldl BinTree.node t

private lemma treeLeaves_foldl_node {α : Type*} (acc : BinTree α) (rest : List (BinTree α)) :
    treeLeaves (rest.foldl BinTree.node acc) = treeLeaves acc ++ rest.flatMap treeLeaves := by
  induction rest generalizing acc with
  | nil => simp
  | cons u us ih => simpa [List.append_assoc] using ih (acc.node u)

private lemma treeLeaves_foldNonemptyTrees {α : Type*} (ts : List (BinTree α)) (hne : ts ≠ []) :
    treeLeaves (foldNonemptyTrees ts hne) = ts.flatMap treeLeaves := by
  cases ts with
  | nil => exact absurd rfl hne
  | cons t rest => simpa [foldNonemptyTrees] using treeLeaves_foldl_node t rest

private lemma subBoundary_union_subset {F : Type*}
    (D : HyperTensorNetwork.{0} F) (A B : Finset D.V) :
    D.subBoundary (A ∪ B) ⊆ D.subBoundary A ∪ D.subBoundary B := by
  intro e he
  rcases (D.mem_subBoundary_iff _ _).mp he with ⟨⟨u, hu, hinc⟩, hbd⟩
  rw [Finset.mem_union] at hu ⊢
  rcases hu with huA | huB
  · left
    rw [D.mem_subBoundary_iff]
    refine ⟨⟨u, huA, hinc⟩, ?_⟩
    rcases hbd with hb | ⟨v, hv, hvinc⟩
    · exact Or.inl hb
    · exact Or.inr ⟨v, fun h => hv (Finset.mem_union_left B h), hvinc⟩
  · right
    rw [D.mem_subBoundary_iff]
    refine ⟨⟨u, huB, hinc⟩, ?_⟩
    rcases hbd with hb | ⟨v, hv, hvinc⟩
    · exact Or.inl hb
    · exact Or.inr ⟨v, fun h => hv (Finset.mem_union_right A h), hvinc⟩

private lemma foldl_node_amortized_and_subB {F : Type*}
    (D : HyperTensorNetwork.{0} F) (isSock : D.V → Prop) (B : ℕ) (S : Finset D.E)
    (hS_prod : (∏ e ∈ S, Fintype.card (D.idx e)) ≤ B)
    (acc : BinTree D.V) (rest : List (BinTree D.V))
    (hacc : D.execTreeAmortizedCost isSock acc ≤ B ∧ D.subBoundary (treeFinset acc) ⊆ S)
    (hrest : ∀ t ∈ rest, D.execTreeAmortizedCost isSock t ≤ B ∧ D.subBoundary (treeFinset t) ⊆ S) :
    D.execTreeAmortizedCost isSock (rest.foldl BinTree.node acc) ≤ B ∧
      D.subBoundary (treeFinset (rest.foldl BinTree.node acc)) ⊆ S := by
  induction rest generalizing acc with
  | nil => exact hacc
  | cons u us ih =>
    obtain ⟨hu_a, hu_s⟩ := hrest u (List.mem_cons_self ..)
    have hunion_sub : D.subBoundary (treeFinset acc) ∪ D.subBoundary (treeFinset u) ⊆ S :=
      Finset.union_subset hacc.2 hu_s
    have hnode_le : D.nodeCost acc u ≤ B := by
      rw [D.nodeCost_eq_prod]
      exact (Finset.prod_le_prod_of_subset_of_one_le hunion_sub fun e _ _ =>
        Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (D.nonemptyIdx e))).trans hS_prod
    refine ih (acc.node u) ⟨?_, ?_⟩ (fun t ht => hrest t (List.mem_cons_of_mem _ ht))
    · rw [D.execTreeAmortizedCost_node]
      exact max_le ((D.nodeAmortizedCost_le_nodeCost isSock acc u).trans hnode_le)
        (max_le hacc.1 hu_a)
    · rw [treeFinset_node]
      exact (subBoundary_union_subset D (treeFinset acc) (treeFinset u)).trans hunion_sub

private lemma foldNonemptyTrees_amortized_and_subB {F : Type*}
    (D : HyperTensorNetwork.{0} F) (isSock : D.V → Prop) (B : ℕ) (S : Finset D.E)
    (hS_prod : (∏ e ∈ S, Fintype.card (D.idx e)) ≤ B)
    (ts : List (BinTree D.V)) (hne : ts ≠ [])
    (hsub : ∀ t ∈ ts, D.execTreeAmortizedCost isSock t ≤ B ∧ D.subBoundary (treeFinset t) ⊆ S) :
    D.execTreeAmortizedCost isSock (foldNonemptyTrees ts hne) ≤ B ∧
      D.subBoundary (treeFinset (foldNonemptyTrees ts hne)) ⊆ S := by
  cases ts with
  | nil => exact absurd rfl hne
  | cons t rest =>
    exact foldl_node_amortized_and_subB D isSock B S hS_prod t rest
      (hsub t (List.mem_cons_self ..)) (fun u hu => hsub u (List.mem_cons_of_mem _ hu))

/-! ### Zero-padding `homFormMap` into its Kronecker power -/

/-- Zero-padded realization of `homFormMap F P n` obtained from any realization of
`(homFormMap F P c).kronPow q` whenever `n ≤ c ^ q`. -/
@[expose] noncomputable def paddedHomFormOfKronPow {F : Type*} [CommSemiring F]
    {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : TauCeti.UniformHypergraph k V) (hk : 0 < k) (hP : P.edges.Nonempty)
    {c q n : ℕ} (hc : 0 < c) (hq : 0 < q) (hn : 0 < n) (hn_le : n ≤ c ^ q)
    (R : Realization ((homFormMap F P hk hP c hc).kronPow q hq)) :
    PaddedRealization (homFormMap F P hk hP n hn) :=
  let en : Fin n ↪ (Fin q → Fin c) :=
    embedFinOfLeCard (by simpa [Fintype.card_pi, Fintype.card_fin] using hn_le)
  let inEmbed (idx : Fin P.edges.card) :
      Position {v : V // v ∈ (homFormEdgeEquiv P idx).1} (fun _ => Fin n) ↪
        Position ({v : V // v ∈ (homFormEdgeEquiv P idx).1} × ULift (Fin q)) (fun _ => Fin c) :=
    { toFun := fun pos p => en (pos p.1) p.2.down
      inj' := fun p₁ p₂ hEq => by
        funext v
        exact en.injective (funext fun t => congrFun hEq (v, ⟨t⟩)) }
  let outEmbed :
      Position PEmpty.{1} (fun e => e.elim) ↪
        Position (PEmpty.{1} × ULift (Fin q)) (fun e => e.1.elim) :=
    { toFun := fun _ e => e.1.elim
      inj' := fun _ _ _ => funext fun e => e.elim }
  { padded := (homFormMap F P hk hP c hc).kronPow q hq
    arity_eq := rfl
    inEmbed := inEmbed
    outEmbed := outEmbed
    real := R
    hatTensor_eq := fun j j' => by
      classical
      have hite_pos : ∀ {Q : Prop} {d : Decidable Q} {a b : F} (hQ : Q),
          @ite F Q d a b = a := by
        intro Q d a b hQ; cases d with | isTrue _ => rfl | isFalse hf => exact absurd hQ hf
      have hite_neg : ∀ {Q : Prop} {d : Decidable Q} {a b : F} (hQ : ¬Q),
          @ite F Q d a b = b := by
        intro Q d a b hQ; cases d with | isTrue ht => exact absurd ht hQ | isFalse _ => rfl
      rw [SocketedMap.hatTensor_kronPow, hatTensor_homFormMap (F := F) P hk hP n hn j j']
      trans (∏ t : Fin q, if ∃ σ : V → Fin c, ∀ (idx : Fin P.edges.card)
          (v : {v : V // v ∈ (homFormEdgeEquiv P idx).1}),
          en (j idx v) t = σ v.1
        then (1 : F) else 0)
      · refine Finset.prod_congr rfl fun t _ => ?_
        let jt : ∀ idx : Fin P.edges.card,
            Position {v : V // v ∈ (homFormEdgeEquiv P idx).1} (fun _ => Fin c) :=
          fun idx v => en (j idx v) t
        let jt' : Position PEmpty.{1} (fun e => e.elim) := fun e => e.elim
        refine (congrArg (homFormMap F P hk hP c hc).hatTensor (show _ =
            (homFormMap F P hk hP c hc).combinePos jt jt' from funext fun e => by
          cases e with | inl p => rfl | inr mo => exact mo.elim)).trans ?_
        exact hatTensor_homFormMap (F := F) P hk hP c hc jt jt'
      by_cases hEx : ∃ σ : V → Fin n, ∀ (idx : Fin P.edges.card)
          (v : {v : V // v ∈ (homFormEdgeEquiv P idx).1}), j idx v = σ v.1
      · rcases hEx with ⟨σ, hσ⟩
        refine (Finset.prod_eq_one fun t _ =>
          hite_pos ⟨fun w => en (σ w) t, fun idx v => congrFun (congrArg en (hσ idx v)) t⟩).trans ?_
        exact (hite_pos ⟨σ, hσ⟩).symm
      · have hnotall : ∃ t : Fin q, ¬ ∃ σ : V → Fin c, ∀ (idx : Fin P.edges.card)
            (v : {v : V // v ∈ (homFormEdgeEquiv P idx).1}), en (j idx v) t = σ v.1 := by
          by_contra hall
          push Not at hall
          choose σt hσt using hall
          apply hEx
          refine ⟨fun w => if hw : ∃ idx : Fin P.edges.card, w ∈ (homFormEdgeEquiv P idx).1
              then j hw.choose ⟨w, hw.choose_spec⟩ else ⟨0, hn⟩, fun idx v => ?_⟩
          have hw : ∃ idx' : Fin P.edges.card, v.1 ∈ (homFormEdgeEquiv P idx').1 := ⟨idx, v.2⟩
          dsimp only
          refine Eq.trans ?_ (dite_eq_left hw).symm
          apply en.injective
          funext t
          exact (hσt t idx v).trans (hσt t hw.choose ⟨v.1, hw.choose_spec⟩).symm
        rcases hnotall with ⟨t, ht⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ t) (hite_neg ht)).trans (hite_neg hEx).symm }

/-! ### Case-1 boundary witness: `P = K₂` requires the `+ n ^ 2` term in Lemma 5.6 -/

/-- **Case-1 boundary counterexample for Theorem 1.1(2) at `P = K₂`**:
the 1-edge graph `K₂` has `bw(K₂) = 0`, yet `n ^ 2 ≤ mapCost (homFormMap F K₂ n)` for every
`n ≥ 1`. Thus an `O(n ^ (bw(P) * (ω + ε) / 2))` upper bound without the `+ n ^ 2` (`+ n ^ k`)
term of Lemma 5.6 fails for `P = K₂`. -/
theorem theorem_1_1_homForm_counterexample_K2 (F : Type*) [Field F] {ε : ℝ} :
    let P := (SimpleGraph.completeGraph (Fin 2)).toUniformHypergraph
    have hP : P.edges.Nonempty := by
      refine ⟨{0, 1}, ?_⟩
      rw [SimpleGraph.mem_toUniformHypergraph_edges]
      refine ⟨fun _ _ _ _ hxy => hxy, by decide⟩
    hypergraphBranchwidth P = 0 ∧
    (∀ n : ℕ, (hn : 0 < n) → n ^ 2 ≤ mapCost (homFormMap F P (by omega) hP n hn)) ∧
    ¬ ∃ C : ℝ, ∀ n : ℕ, (hn : 1 ≤ n) →
      (mapCost (homFormMap F P (by omega) hP n (by omega)) : ℝ) ≤
        C * (n : ℝ) ^ ((hypergraphBranchwidth P : ℝ) * (omegaRank F + ε) / 2) := by
  classical
  let P := (SimpleGraph.completeGraph (Fin 2)).toUniformHypergraph
  have hP : P.edges.Nonempty := by
    refine ⟨{0, 1}, ?_⟩
    rw [SimpleGraph.mem_toUniformHypergraph_edges]
    exact ⟨fun _ _ _ _ hxy => hxy, by decide⟩
  have hcard1 : P.edges.card = 1 := by
    have hle := P.card_edges_le
    have hpos : 0 < P.edges.card := Finset.card_pos.mpr hP
    have hc : (Fintype.card (Fin 2)).choose 2 = 1 := by decide
    omega
  have hbw0 : hypergraphBranchwidth P = 0 :=
    hypergraphBranchwidth_eq_zero_of_card_le_one P (le_of_eq hcard1)
  have hlb : ∀ n : ℕ, (hn : 0 < n) → n ^ 2 ≤ mapCost (homFormMap F P (by omega) hP n hn) := by
    intro n hn
    let A := homFormMap F P (by omega) hP n hn
    obtain ⟨R, hR⟩ := exists_minCost_realization A
    rw [← hR]
    let D := R.attach 0
    let _ := D.fintypeV
    let _ := D.decEqV
    let _ := D.fintypeE
    let _ := D.decEqE
    let _ := D.decInc
    let _ := D.fintypeIdx
    let s0 : D.V := Sum.inr ⟨0, A.arity_pos⟩
    have hge2 : 2 ≤ Fintype.card D.V := by
      have hm_ne : Nonempty {v : Fin 2 // v ∈ (homFormEdgeEquiv P ⟨0, A.arity_pos⟩).1} :=
        nonemptyHomFormInModes P (by omega) ⟨0, A.arity_pos⟩
      let b0 := R.boundaryEquiv.symm (.inl ⟨⟨0, A.arity_pos⟩, hm_ne.some⟩)
      obtain ⟨u, _⟩ := R.core.nondeg b0.1
      have hne : (Sum.inl u : D.V) ≠ s0 := by dsimp only [s0]; intro h; cases h
      have hcard : ({(Sum.inl u : D.V), s0} : Finset D.V).card ≤ Fintype.card D.V :=
        Finset.card_le_univ _
      exact (Finset.card_pair hne).symm.le.trans hcard
    have hcost_ge : ∀ (N : HyperTensorNetwork.{0} F) (v : N.V),
        2 ≤ Fintype.card N.V → ∀ E : N.Execution, N.contractCost {v} ≤ E.cost := by
      intro N v h2 E
      revert v h2
      induction E with
      | @done N₀ hcard _ =>
        intro v h2; omega
      | @step N₀ W hW hvalid rest ih =>
        intro v h2
        let _ := N₀.fintypeV; let _ := N₀.decEqV; let _ := N₀.fintypeE
        let _ := N₀.decEqE; let _ := N₀.decInc; let _ := N₀.fintypeIdx
        rw [HyperTensorNetwork.Execution.cost_step]
        by_cases hvW : v ∈ W
        · have hsub : N₀.incidentModes {v} ⊆ N₀.incidentModes W := fun e he => by
            rw [N₀.mem_incidentModes_iff] at he ⊢
            rcases he with ⟨w, hw, hi⟩
            rw [Finset.mem_singleton] at hw; rw [hw] at hi
            exact ⟨v, hvW, hi⟩
          have hle : N₀.contractCost {v} ≤ N₀.contractCost W := by
            rw [N₀.contractCost_eq_prod, N₀.contractCost_eq_prod]
            exact Finset.prod_le_prod_of_subset_of_one_le hsub fun e _ _ =>
              Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (N₀.nonemptyIdx e))
          exact hle.trans (le_max_left _ _)
        · let v' : (N₀.contract W hW).V := some ⟨v, hvW⟩
          by_cases h1 : Fintype.card (N₀.contract W hW).V ≤ 1
          · have hne : (none : (N₀.contract W hW).V) ≠ v' := by dsimp only [v']; intro h; cases h
            have h2' : 2 ≤ Fintype.card (N₀.contract W hW).V :=
              (Finset.card_pair hne).symm.le.trans (Finset.card_le_univ _)
            omega
          · have hge2' : 2 ≤ Fintype.card (N₀.contract W hW).V := by omega
            have heq : (N₀.contract W hW).contractCost {v'} = N₀.contractCost {v} := by
              rw [HyperTensorNetwork.contractCost_eq_prod, HyperTensorNetwork.contractCost_eq_prod]
              refine Finset.prod_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
              · intro e he
                rw [HyperTensorNetwork.mem_incidentModes_iff] at he ⊢
                rcases he with ⟨y, hy, hi⟩
                rw [Finset.mem_singleton] at hy; rw [hy] at hi
                exact ⟨v, Finset.mem_singleton_self v, hi⟩
              · intro _ _ _ _ h; exact Subtype.ext h
              · intro e he
                rw [HyperTensorNetwork.mem_incidentModes_iff] at he
                rcases he with ⟨y, hy, hi⟩
                rw [Finset.mem_singleton] at hy; rw [hy] at hi
                let toEc : {e : N₀.E // N₀.boundary e ∨ ∃ w ∉ W, N₀.inc w e} →
                    (N₀.contract W hW).E := id
                refine ⟨toEc ⟨e, Or.inr ⟨v, hvW, hi⟩⟩, ?_, rfl⟩
                rw [(N₀.contract W hW).mem_incidentModes_iff]
                exact ⟨v', Finset.mem_singleton_self v', hi⟩
              · intro _ _; rfl
            exact (heq ▸ ih v' hge2').trans (le_max_right _ _)
    have hvol : D.contractCost {s0} = n ^ 2 := by
      let idx0 : Fin P.edges.card := ⟨0, A.arity_pos⟩
      have hcard_e0 : Fintype.card {v : Fin 2 // v ∈ (homFormEdgeEquiv P idx0).1} = 2 := by
        simpa [Fintype.card_coe] using
          P.edge_card (homFormEdgeEquiv P idx0).1 (homFormEdgeEquiv P idx0).2
      rw [D.contractCost_eq_prod]
      have hbij : (∏ e ∈ D.incidentModes {s0}, Fintype.card (D.idx e)) =
          ∏ _ : {v : Fin 2 // v ∈ (homFormEdgeEquiv P idx0).1}, n := by
        let toER : D.E → R.core.E := id
        let toED : R.core.E → D.E := id
        refine Finset.prod_bij (fun (e : D.E) he => R.inModeEquiv idx0 ⟨toER e, by
          rw [D.mem_incidentModes_iff] at he
          rcases he with ⟨v, hv, hi⟩
          rw [Finset.mem_singleton] at hv; rw [hv] at hi; exact hi⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ heq
          exact congrArg Subtype.val ((R.inModeEquiv idx0).injective heq)
        · intro v _
          let b0 := R.boundaryEquiv.symm (.inl ⟨idx0, v⟩)
          have hin : R.isInputMode idx0 b0.1 :=
            (R.isInputMode_iff idx0 b0.1).mpr ⟨b0.2, v, Equiv.apply_symm_apply _ _⟩
          have hmem : toED b0.1 ∈ D.incidentModes {s0} := by
            rw [D.mem_incidentModes_iff]; exact ⟨s0, Finset.mem_singleton_self s0, hin⟩
          refine ⟨toED b0.1, hmem, ?_⟩
          have hbe := R.boundaryEquiv_inModeEquiv idx0 ⟨toER (toED b0.1), hin⟩
          have hbe' : R.boundaryEquiv b0 = .inl ⟨idx0, v⟩ := Equiv.apply_symm_apply _ _
          exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj (hbe.symm.trans hbe'))).2
        · intro e he
          have hin : R.isInputMode idx0 (toER e) := by
            rw [D.mem_incidentModes_iff] at he
            rcases he with ⟨v, hv, hi⟩
            rw [Finset.mem_singleton] at hv; rw [hv] at hi; exact hi
          have hbe := R.boundaryEquiv_inModeEquiv idx0 ⟨toER e, hin⟩
          have hidx_eq : A.allIdx (R.boundaryEquiv ⟨toER e, hin.1⟩) = Fin n := by rw [hbe]; rfl
          exact (Fintype.card_congr ((R.idxEquiv ⟨toER e, hin.1⟩).trans (Equiv.cast hidx_eq))).trans
            (Fintype.card_fin n)
      rw [hbij, Finset.prod_const, Finset.card_univ, hcard_e0]
    let _ : Nonempty D.V := ⟨s0⟩
    obtain ⟨E, hE⟩ := D.exists_minCost_execution
    change n ^ 2 ≤ D.netCost
    rw [← hE, ← hvol]
    exact hcost_ge D s0 hge2 E
  refine ⟨hbw0, hlb, ?_⟩
  rintro ⟨C, hC⟩
  let N : ℕ := Nat.ceil (max C 0) + 2
  have hN1 : 1 ≤ N := by omega
  have h1 := hC N hN1
  rw [hbw0] at h1
  simp only [Nat.cast_zero, zero_mul, zero_div, Real.rpow_zero, mul_one] at h1
  have h2 : ((N ^ 2 : ℕ) : ℝ) ≤ (mapCost (homFormMap F P (by omega) hP N (by omega)) : ℝ) := by
    exact_mod_cast hlb N (by omega)
  have hC_le : C ≤ (N : ℝ) := by
    have hle1 : C ≤ max C 0 := le_max_left C 0
    have hle2 : max C 0 ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil _
    have hN_eq : (N : ℝ) = (Nat.ceil (max C 0) : ℝ) + 2 := by dsimp only [N]; push_cast; ring
    linarith
  have hN_ge2 : (2 : ℝ) ≤ N := by
    dsimp only [N]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil (max C 0))]
  have hsq : (N : ℝ) < (N : ℝ) ^ 2 := by nlinarith
  push_cast at h2
  linarith

/-! ### Section 5.4 (Lemma 5.7): Clique-counting forms via balanced 3-partition & Theorem 5.1 -/

/-- Vertex set of part `p : Fin 3` in the balanced 3-partition of `Fin v`:
`p = 0` holds `S₁ ∪ S₂`, `p = 1` holds `S₂ ∪ S₃`, `p = 2` holds `S₁ ∪ S₃`. -/
@[expose] def CliquePartVert (v : ℕ) (p : Fin 3) : Type :=
  match p with
  | ⟨0, _⟩ => Fin (v / 3) ⊕ Fin ((v + 1) / 3)
  | ⟨1, _⟩ => Fin ((v + 1) / 3) ⊕ Fin ((v + 2) / 3)
  | ⟨2, _⟩ => Fin (v / 3) ⊕ Fin ((v + 2) / 3)

/-- Finiteness of `CliquePartVert v p`. -/
scoped instance instFintypeCliquePartVert (v : ℕ) (p : Fin 3) : Fintype (CliquePartVert v p) :=
  match p with
  | ⟨0, _⟩ => inferInstanceAs (Fintype (Fin (v / 3) ⊕ Fin ((v + 1) / 3)))
  | ⟨1, _⟩ => inferInstanceAs (Fintype (Fin ((v + 1) / 3) ⊕ Fin ((v + 2) / 3)))
  | ⟨2, _⟩ => inferInstanceAs (Fintype (Fin (v / 3) ⊕ Fin ((v + 2) / 3)))

/-- Decidable equality on `CliquePartVert v p`. -/
scoped instance instDecEqCliquePartVert (v : ℕ) (p : Fin 3) :
    DecidableEq (CliquePartVert v p) :=
  match p with
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq (Fin (v / 3) ⊕ Fin ((v + 1) / 3)))
  | ⟨1, _⟩ => inferInstanceAs (DecidableEq (Fin ((v + 1) / 3) ⊕ Fin ((v + 2) / 3)))
  | ⟨2, _⟩ => inferInstanceAs (DecidableEq (Fin (v / 3) ⊕ Fin ((v + 2) / 3)))

/-- Injection of `CliquePartVert v p` into `Fin v`. -/
@[expose] def cliquePartVertToFin {v : ℕ} (p : Fin 3) : CliquePartVert v p → Fin v :=
  match p with
  | ⟨0, _⟩ => fun w => match w with
      | .inl i => ⟨i.1, by omega⟩
      | .inr j => ⟨v / 3 + j.1, by omega⟩
  | ⟨1, _⟩ => fun w => match w with
      | .inl j => ⟨v / 3 + j.1, by omega⟩
      | .inr k => ⟨v / 3 + (v + 1) / 3 + k.1, by omega⟩
  | ⟨2, _⟩ => fun w => match w with
      | .inl i => ⟨i.1, by omega⟩
      | .inr k => ⟨v / 3 + (v + 1) / 3 + k.1, by omega⟩

/-- Assign each edge `S` of `K_v` to `E₁₂` (`0`), `E₂₃` (`1`), or `E₃₁` (`2`). -/
@[expose] def cliqueEdgePart {v : ℕ} (S : Finset (Fin v)) : Fin 3 :=
  if ∀ x ∈ S, x.1 < v / 3 + (v + 1) / 3 then
    if ∃ x ∈ S, x.1 < v / 3 then 0 else 1
  else
    if ∃ x ∈ S, v / 3 ≤ x.1 ∧ x.1 < v / 3 + (v + 1) / 3 then 1 else 2

private lemma cliqueEdgePart_mem_range {v : ℕ} {S : Finset (Fin v)} (hcard : S.card = 2)
    {x : Fin v} (hx : x ∈ S) :
    ∃ w : CliquePartVert v (cliqueEdgePart S), cliquePartVertToFin (cliqueEdgePart S) w = x := by
  by_cases h1 : ∀ y ∈ S, y.1 < v / 3 + (v + 1) / 3
  · by_cases h2 : ∃ y ∈ S, y.1 < v / 3
    · have hp : cliqueEdgePart S = 0 := by
        dsimp only [cliqueEdgePart]; rw [ite_eq_left h1, ite_eq_left h2]
      rw [hp]
      have hx1 := h1 x hx
      by_cases hxa : x.1 < v / 3
      · exact ⟨Sum.inl ⟨x.1, hxa⟩, Fin.ext rfl⟩
      · exact ⟨Sum.inr ⟨x.1 - v / 3, by omega⟩, Fin.ext (by dsimp [cliquePartVertToFin]; omega)⟩
    · have hp : cliqueEdgePart S = 1 := by
        dsimp only [cliqueEdgePart]; rw [ite_eq_left h1, ite_eq_right h2]
      rw [hp]
      push Not at h2
      have hx1 := h1 x hx
      have hxa := h2 x hx
      exact ⟨Sum.inl ⟨x.1 - v / 3, by omega⟩, Fin.ext (by dsimp [cliquePartVertToFin]; omega)⟩
  · by_cases h3 : ∃ y ∈ S, v / 3 ≤ y.1 ∧ y.1 < v / 3 + (v + 1) / 3
    · have hp : cliqueEdgePart S = 1 := by
        dsimp only [cliqueEdgePart]; rw [ite_eq_right h1, ite_eq_left h3]
      rw [hp]
      rcases h3 with ⟨y, hy, hy1, hy2⟩
      push Not at h1
      rcases h1 with ⟨z, hz, hz1⟩
      have hyz : y ≠ z := fun h => by subst h; omega
      have hS : S = {y, z} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro u hu; rw [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;> assumption
        · rw [Finset.card_pair hyz, hcard]
      rw [hS, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨Sum.inl ⟨x.1 - v / 3, by omega⟩, Fin.ext (by dsimp [cliquePartVertToFin]; omega)⟩
      · exact ⟨Sum.inr ⟨x.1 - (v / 3 + (v + 1) / 3), by omega⟩,
          Fin.ext (by dsimp [cliquePartVertToFin]; omega)⟩
    · have hp : cliqueEdgePart S = 2 := by
        dsimp only [cliqueEdgePart]; rw [ite_eq_right h1, ite_eq_right h3]
      rw [hp]
      push Not at h3
      by_cases hxa : x.1 < v / 3
      · exact ⟨Sum.inl ⟨x.1, hxa⟩, Fin.ext rfl⟩
      · have hx2 : v / 3 + (v + 1) / 3 ≤ x.1 := h3 x hx (by omega)
        exact ⟨Sum.inr ⟨x.1 - (v / 3 + (v + 1) / 3), by omega⟩,
          Fin.ext (by dsimp [cliquePartVertToFin]; omega)⟩

private lemma cliquePartVert_exists_edge {v : ℕ} (hv : 3 ≤ v) (p : Fin 3)
    (w : CliquePartVert v p) :
    let P := (SimpleGraph.completeGraph (Fin v)).toUniformHypergraph
    ∃ idx : Fin P.edges.card,
      cliqueEdgePart (homFormEdgeEquiv P idx).1 = p ∧
      cliquePartVertToFin p w ∈ (homFormEdgeEquiv P idx).1 := by
  intro P
  let x := cliquePartVertToFin p w
  have ha : 0 < v / 3 := by omega
  have hb : 0 < (v + 1) / 3 := by omega
  have he : 0 < (v + 2) / 3 := by omega
  let x0 : Fin v := ⟨0, by omega⟩
  let x1 : Fin v := ⟨v / 3, by omega⟩
  let x2 : Fin v := ⟨v / 3 + (v + 1) / 3, by omega⟩
  have mkEdge : ∀ y : Fin v, x ≠ y → cliqueEdgePart ({x, y} : Finset (Fin v)) = p →
      ∃ idx : Fin P.edges.card,
        cliqueEdgePart (homFormEdgeEquiv P idx).1 = p ∧
        x ∈ (homFormEdgeEquiv P idx).1 := by
    intro y hxy hp
    have hmem : ({x, y} : Finset (Fin v)) ∈ P.edges := by
      rw [SimpleGraph.mem_toUniformHypergraph_edges]
      exact ⟨fun _ _ _ _ hne => hne, Finset.card_pair hxy⟩
    refine ⟨(homFormEdgeEquiv P).symm ⟨{x, y}, hmem⟩, ?_, ?_⟩
    · rw [Equiv.apply_symm_apply]; exact hp
    · rw [Equiv.apply_symm_apply]; exact Finset.mem_insert_self x {y}
  fin_cases p
  · rcases w with i | j
    · refine mkEdge x1 (fun h => by
        have := congrArg Fin.val h; dsimp [x, x1, cliquePartVertToFin] at this; omega) ?_
      dsimp only [cliqueEdgePart]
      rw [ite_eq_left (fun u hu => by
        rw [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> dsimp [x, x1, cliquePartVertToFin] <;> omega)]
      exact ite_eq_left ⟨x, Finset.mem_insert_self _ _, i.2⟩
    · refine mkEdge x0 (fun h => by
        have := congrArg Fin.val h; dsimp [x, x0, cliquePartVertToFin] at this; omega) ?_
      dsimp only [cliqueEdgePart]
      rw [ite_eq_left (fun u hu => by
        rw [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> dsimp [x, x0, cliquePartVertToFin] <;> omega)]
      exact ite_eq_left ⟨x0, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ha⟩
  · rcases w with j | k
    · refine mkEdge x2 (fun h => by
        have := congrArg Fin.val h; dsimp [x, x2, cliquePartVertToFin] at this; omega) ?_
      dsimp only [cliqueEdgePart]
      rw [ite_eq_right (fun hall => by
        have := hall x2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        dsimp [x2] at this; omega)]
      exact ite_eq_left ⟨x, Finset.mem_insert_self _ _,
        by dsimp [x, cliquePartVertToFin]; omega, by dsimp [x, cliquePartVertToFin]; omega⟩
    · refine mkEdge x1 (fun h => by
        have := congrArg Fin.val h; dsimp [x, x1, cliquePartVertToFin] at this; omega) ?_
      dsimp only [cliqueEdgePart]
      rw [ite_eq_right (fun hall => by
        have := hall x (Finset.mem_insert_self _ _)
        dsimp [x, cliquePartVertToFin] at this; omega)]
      exact ite_eq_left ⟨x1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        by dsimp [x1]; omega, by dsimp [x1]; omega⟩
  · rcases w with i | k
    · refine mkEdge x2 (fun h => by
        have := congrArg Fin.val h; dsimp [x, x2, cliquePartVertToFin] at this; omega) ?_
      dsimp only [cliqueEdgePart]
      rw [ite_eq_right (fun hall => by
        have := hall x2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        dsimp [x2] at this; omega)]
      exact ite_eq_right (by
        rintro ⟨u, hu, hu1, hu2⟩
        rw [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> dsimp [x, x2, cliquePartVertToFin] at hu1 hu2 <;> omega)
    · refine mkEdge x0 (fun h => by
        have := congrArg Fin.val h; dsimp [x, x0, cliquePartVertToFin] at this; omega) ?_
      dsimp only [cliqueEdgePart]
      rw [ite_eq_right (fun hall => by
        have := hall x (Finset.mem_insert_self _ _)
        dsimp [x, cliquePartVertToFin] at this; omega)]
      exact ite_eq_right (by
        rintro ⟨u, hu, hu1, hu2⟩
        rw [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> dsimp [x, x0, cliquePartVertToFin] at hu1 hu2 <;> omega)

/-- Core network of the constant-size base realization of `homFormMap F K_v c` (§5.4). -/
@[expose] noncomputable def cliqueBaseCore {F : Type*} [CommSemiring F]
    {v c d : ℕ} (_hv : 3 ≤ v) (hc : 0 < c) (hd : 0 < d)
    (hrank : Cslib.Tensor.Rank d
      (Cslib.Tensor.mm (c ^ (v / 3)) (c ^ ((v + 1) / 3)) (c ^ ((v + 2) / 3)) :
        Cslib.Tensor F _ _ _)) :
    HyperTensorNetwork.{0} F :=
  let P := (SimpleGraph.completeGraph (Fin v)).toUniformHypergraph
  let a := v / 3; let b := (v + 1) / 3; let e := (v + 2) / 3
  let α : Fin d → Fin (c ^ a) × Fin (c ^ b) → F := hrank.choose
  let β : Fin d → Fin (c ^ b) × Fin (c ^ e) → F := hrank.choose_spec.choose
  let γ : Fin (c ^ a) × Fin (c ^ e) → Fin d → F := hrank.choose_spec.choose_spec.choose
  let eA : (Fin a → Fin c) ≃ Fin (c ^ a) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, Fintype.card_fin])
  let eB : (Fin b → Fin c) ≃ Fin (c ^ b) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, Fintype.card_fin])
  let eE : (Fin e → Fin c) ≃ Fin (c ^ e) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, Fintype.card_fin])
  { V := Fin 3 ⊕ Fin P.edges.card
    E := PUnit ⊕ ((Σ p : Fin 3, CliquePartVert v p) ⊕
      (Σ idx : Fin P.edges.card, {x : Fin v // x ∈ (homFormEdgeEquiv P idx).1}))
    fintypeV := inferInstance
    decEqV := inferInstance
    fintypeE := inferInstance
    decEqE := inferInstance
    inc := fun u m =>
      match u, m with
      | .inl _, .inl () => True
      | .inl p, .inr (.inl ⟨p', _⟩) => p = p'
      | .inl _, .inr (.inr _) => False
      | .inr _, .inl () => False
      | .inr idx, .inr (.inl ⟨p, w⟩) =>
          cliqueEdgePart (homFormEdgeEquiv P idx).1 = p ∧
            cliquePartVertToFin p w ∈ (homFormEdgeEquiv P idx).1
      | .inr idx, .inr (.inr ⟨idx', _⟩) => idx = idx'
    decInc := fun u m => by
      cases u <;> cases m with
      | inl _ => exact inferInstance
      | inr m' => cases m' <;> exact inferInstance
    boundary := fun m => match m with | .inr (.inr _) => True | _ => False
    decBoundary := fun m => by
      cases m with
      | inl _ => exact inferInstance
      | inr m' => cases m' <;> exact inferInstance
    nondeg := fun m => by
      cases m with
      | inl _ => exact ⟨.inl 0, True.intro⟩
      | inr m' =>
        cases m' with
        | inl q => exact ⟨.inl q.1, rfl⟩
        | inr q => exact ⟨.inr q.1, rfl⟩
    idx := fun m => match m with | .inl _ => Fin d | .inr _ => Fin c
    fintypeIdx := fun m => by cases m <;> exact inferInstance
    decEqIdx := fun m => by cases m <;> exact inferInstance
    nonemptyIdx := fun m => by
      cases m with
      | inl _ => exact ⟨⟨0, hd⟩⟩
      | inr _ => exact ⟨⟨0, hc⟩⟩
    tensor := fun u x => by
      classical
      exact match u with
      | .inl ⟨0, _⟩ =>
          let r : Fin d := x ⟨.inl (), True.intro⟩
          let x₁ : Fin a → Fin c := fun i => x ⟨.inr (.inl ⟨0, .inl i⟩), rfl⟩
          let x₂ : Fin b → Fin c := fun j => x ⟨.inr (.inl ⟨0, .inr j⟩), rfl⟩
          α r (eA x₁, eB x₂)
      | .inl ⟨1, _⟩ =>
          let r : Fin d := x ⟨.inl (), True.intro⟩
          let x₂ : Fin b → Fin c := fun j => x ⟨.inr (.inl ⟨1, .inl j⟩), rfl⟩
          let x₃ : Fin e → Fin c := fun k => x ⟨.inr (.inl ⟨1, .inr k⟩), rfl⟩
          β r (eB x₂, eE x₃)
      | .inl ⟨2, _⟩ =>
          let r : Fin d := x ⟨.inl (), True.intro⟩
          let x₁ : Fin a → Fin c := fun i => x ⟨.inr (.inl ⟨2, .inl i⟩), rfl⟩
          let x₃ : Fin e → Fin c := fun k => x ⟨.inr (.inl ⟨2, .inr k⟩), rfl⟩
          γ (eA x₁, eE x₃) r
      | .inr idx =>
          if ∀ (w : CliquePartVert v (cliqueEdgePart (homFormEdgeEquiv P idx).1))
              (hw : cliquePartVertToFin (cliqueEdgePart (homFormEdgeEquiv P idx).1) w ∈
                (homFormEdgeEquiv P idx).1),
              x ⟨.inr (.inl ⟨cliqueEdgePart (homFormEdgeEquiv P idx).1, w⟩), ⟨rfl, hw⟩⟩ =
              x ⟨.inr (.inr ⟨idx, ⟨cliquePartVertToFin _ w, hw⟩⟩), rfl⟩
          then 1 else 0 }

/-- Exact realization of `homFormMap F K_v c` via `cliqueBaseCore`. -/
@[expose] noncomputable def cliqueBaseRealization {F : Type*} [CommSemiring F]
    {v c d : ℕ} (hv : 3 ≤ v) (hc : 0 < c) (hd : 0 < d)
    (hP : (SimpleGraph.completeGraph (Fin v)).toUniformHypergraph.edges.Nonempty)
    (hrank : Cslib.Tensor.Rank d
      (Cslib.Tensor.mm (c ^ (v / 3)) (c ^ ((v + 1) / 3)) (c ^ ((v + 2) / 3)) :
        Cslib.Tensor F _ _ _)) :
    Realization (homFormMap F (SimpleGraph.completeGraph (Fin v)).toUniformHypergraph
      (by omega) hP c hc) :=
  let P := (SimpleGraph.completeGraph (Fin v)).toUniformHypergraph
  let core := cliqueBaseCore hv hc hd hrank
  let a := v / 3; let b := (v + 1) / 3; let e := (v + 2) / 3
  let α : Fin d → Fin (c ^ a) × Fin (c ^ b) → F := hrank.choose
  let β : Fin d → Fin (c ^ b) × Fin (c ^ e) → F := hrank.choose_spec.choose
  let γ : Fin (c ^ a) × Fin (c ^ e) → Fin d → F := hrank.choose_spec.choose_spec.choose
  let hdecomp := hrank.choose_spec.choose_spec.choose_spec
  let eA : (Fin a → Fin c) ≃ Fin (c ^ a) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, Fintype.card_fin])
  let eB : (Fin b → Fin c) ≃ Fin (c ^ b) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, Fintype.card_fin])
  let eE : (Fin e → Fin c) ≃ Fin (c ^ e) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, Fintype.card_fin])
  { core := core
    boundaryEquiv :=
      { toFun := fun ⟨m, hm⟩ =>
          match m, hm with
          | .inr (.inr q), _ => .inl q
          | .inl (), hm => False.elim hm
          | .inr (.inl _), hm => False.elim hm
        invFun := fun m =>
          match m with
          | .inl q => ⟨.inr (.inr q), True.intro⟩
          | .inr mo => mo.elim
        left_inv := fun ⟨m, hm⟩ => by
          cases m with
          | inl _ => exact False.elim hm
          | inr m' => cases m' with | inl _ => exact False.elim hm | inr _ => rfl
        right_inv := fun m => by
          cases m with | inl _ => rfl | inr mo => exact mo.elim }
    idxEquiv := fun ⟨m, hm⟩ =>
      match m, hm with
      | .inr (.inr _), _ => Equiv.refl _
      | .inl (), hm => False.elim hm
      | .inr (.inl _), hm => False.elim hm
    value_eq := fun x => by
      classical
      have hite_pos : ∀ {Q : Prop} {dQ : Decidable Q} {u w : F} (hQ : Q),
          @ite F Q dQ u w = u := by
        intro Q dQ u w hQ; cases dQ with | isTrue _ => rfl | isFalse hf => exact absurd hQ hf
      have hite_neg : ∀ {Q : Prop} {dQ : Decidable Q} {u w : F} (hQ : ¬Q),
          @ite F Q dQ u w = w := by
        intro Q dQ u w hQ; cases dQ with | isTrue ht => exact absurd ht hQ | isFalse _ => rfl
      let bPos : Position core.BoundaryMode (fun m => core.idx m.1) := fun ⟨m, hm⟩ =>
        match m, hm with
        | .inr (.inr q), _ => x (.inl q)
        | .inl (), hm => False.elim hm
        | .inr (.inl _), hm => False.elim hm
      refine (congrArg core.value (show _ = bPos from funext fun ⟨m, hm⟩ => by
        cases m with
        | inl _ => exact False.elim hm
        | inr m' => cases m' with | inl _ => exact False.elim hm | inr _ => rfl)).trans ?_
      let _ := core.fintypeE; let _ := core.decEqE
      let _ := core.decBoundary; let _ := core.fintypeIdx
      rw [core.value_eq_sum_prod]
      let IntT := Fin d × ((p : Fin 3) → CliquePartVert v p → Fin c)
      let eInt : IntT ≃ Position core.InternalMode (fun m => core.idx m.1) :=
        { toFun := fun ⟨r, y⟩ ⟨m, hm⟩ =>
            match m, hm with
            | .inl (), _ => r
            | .inr (.inl ⟨p, w⟩), _ => y p w
            | .inr (.inr _), hm => False.elim (hm True.intro)
          invFun := fun z =>
            (z ⟨.inl (), fun h => h⟩, fun p w => z ⟨.inr (.inl ⟨p, w⟩), fun h => h⟩)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun z => funext fun ⟨m, hm⟩ => by
            cases m with
            | inl u => cases u; rfl
            | inr m' => cases m' with | inl _ => rfl | inr _ => exact False.elim (hm True.intro) }
      rw [← Fintype.sum_equiv eInt _ _ fun _ => rfl, Fintype.sum_prod_type]
      have hterm : ∀ (r : Fin d) (y : (p : Fin 3) → CliquePartVert v p → Fin c),
          (∏ u : core.V, core.tensor u (fun m => core.combinePos bPos (eInt (r, y)) m.1)) =
          (α r (eA (fun i => y 0 (.inl i)), eB (fun j => y 0 (.inr j))) *
           β r (eB (fun j => y 1 (.inl j)), eE (fun k => y 1 (.inr k))) *
           γ (eA (fun i => y 2 (.inl i)), eE (fun k => y 2 (.inr k))) r) *
          (if ∀ (p : Fin 3) (w : CliquePartVert v p) (idx : Fin P.edges.card)
              (_ : cliqueEdgePart (homFormEdgeEquiv P idx).1 = p)
              (hw : cliquePartVertToFin p w ∈ (homFormEdgeEquiv P idx).1),
              y p w = (x (.inl ⟨idx, ⟨cliquePartVertToFin p w, hw⟩⟩) : Fin c)
           then 1 else 0) := by
        intro r y
        let pos := core.combinePos bPos (eInt (r, y))
        have hpos_r : pos (.inl ()) = r := by
          dsimp only [pos]
          rw [core.combinePos_of_not_boundary bPos _ (e := .inl ()) (fun h => h)]; rfl
        have hpos_sh : ∀ p w, pos (.inr (.inl ⟨p, w⟩)) = y p w := fun p w => by
          dsimp only [pos]
          rw [core.combinePos_of_not_boundary bPos _ (e := .inr (.inl ⟨p, w⟩)) (fun h => h)]; rfl
        have hpos_bd : ∀ q, pos (.inr (.inr q)) = x (.inl q) := fun q => by
          dsimp only [pos]
          rw [core.combinePos_of_boundary bPos _ (e := .inr (.inr q)) True.intro]
        change (∏ u : Fin 3 ⊕ Fin P.edges.card, core.tensor u (fun m => pos m.1)) = _
        rw [Fintype.prod_sum_type, Fin.prod_univ_three]
        congr 1
        · dsimp only [core, cliqueBaseCore]
          rw [hpos_r]
          have h0l : (fun i => pos (.inr (.inl ⟨0, .inl i⟩))) = fun i => y 0 (.inl i) :=
            funext fun i => hpos_sh 0 (.inl i)
          have h0r : (fun j => pos (.inr (.inl ⟨0, .inr j⟩))) = fun j => y 0 (.inr j) :=
            funext fun j => hpos_sh 0 (.inr j)
          have h1l : (fun j => pos (.inr (.inl ⟨1, .inl j⟩))) = fun j => y 1 (.inl j) :=
            funext fun j => hpos_sh 1 (.inl j)
          have h1r : (fun k => pos (.inr (.inl ⟨1, .inr k⟩))) = fun k => y 1 (.inr k) :=
            funext fun k => hpos_sh 1 (.inr k)
          have h2l : (fun i => pos (.inr (.inl ⟨2, .inl i⟩))) = fun i => y 2 (.inl i) :=
            funext fun i => hpos_sh 2 (.inl i)
          have h2r : (fun k => pos (.inr (.inl ⟨2, .inr k⟩))) = fun k => y 2 (.inr k) :=
            funext fun k => hpos_sh 2 (.inr k)
          rw [h0l, h0r, h1l, h1r, h2l, h2r]
        · have hidx_eq : ∀ idx : Fin P.edges.card,
              core.tensor (.inr idx) (fun m => pos m.1) =
              if ∀ (w : CliquePartVert v (cliqueEdgePart (homFormEdgeEquiv P idx).1))
                  (hw : cliquePartVertToFin (cliqueEdgePart (homFormEdgeEquiv P idx).1) w ∈
                    (homFormEdgeEquiv P idx).1),
                  y (cliqueEdgePart (homFormEdgeEquiv P idx).1) w =
                    (x (.inl ⟨idx, ⟨cliquePartVertToFin _ w, hw⟩⟩) : Fin c)
              then 1 else 0 := fun idx => by
            dsimp only [core, cliqueBaseCore]
            simp only [hpos_sh, hpos_bd]
            exact if_congr Iff.rfl rfl rfl
          rw [Finset.prod_congr rfl fun idx _ => hidx_eq idx]
          by_cases hall : ∀ (p : Fin 3) (w : CliquePartVert v p) (idx : Fin P.edges.card)
              (_ : cliqueEdgePart (homFormEdgeEquiv P idx).1 = p)
              (hw : cliquePartVertToFin p w ∈ (homFormEdgeEquiv P idx).1),
              y p w = (x (.inl ⟨idx, ⟨cliquePartVertToFin p w, hw⟩⟩) : Fin c)
          · rw [hite_pos hall]
            exact Finset.prod_eq_one fun idx _ =>
              hite_pos fun w hw => hall _ w idx rfl hw
          · rw [hite_neg hall]
            push Not at hall
            rcases hall with ⟨p, w, idx, hp, hw, hne⟩
            subst hp
            exact Finset.prod_eq_zero (Finset.mem_univ idx)
              (hite_neg fun h => hne (h w hw))
      rw [Finset.sum_comm]
      have hcollapse :
          (∑ y : (p : Fin 3) → CliquePartVert v p → Fin c,
            ∑ r : Fin d, ∏ u : core.V,
              core.tensor u (fun m => core.combinePos bPos (eInt (r, y)) m.1)) =
          ∑ y : (p : Fin 3) → CliquePartVert v p → Fin c,
            (if (∀ i : Fin a, y 0 (.inl i) = y 2 (.inl i)) ∧
                (∀ j : Fin b, y 0 (.inr j) = y 1 (.inl j)) ∧
                (∀ k' : Fin e, y 1 (.inr k') = y 2 (.inr k'))
             then (1 : F) else 0) *
            (if ∀ (p : Fin 3) (w : CliquePartVert v p) (idx : Fin P.edges.card)
                (_ : cliqueEdgePart (homFormEdgeEquiv P idx).1 = p)
                (hw : cliquePartVertToFin p w ∈ (homFormEdgeEquiv P idx).1),
                y p w = (x (.inl ⟨idx, ⟨cliquePartVertToFin p w, hw⟩⟩) : Fin c)
             then 1 else 0) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_congr rfl fun r _ => hterm r y, ← Finset.sum_mul]
        congr 1
        have hmm := congrFun (congrFun (congrFun hdecomp
          (eA (fun i => y 0 (.inl i)), eB (fun j => y 0 (.inr j))))
          (eB (fun j => y 1 (.inl j)), eE (fun k' => y 1 (.inr k'))))
          (eA (fun i => y 2 (.inl i)), eE (fun k' => y 2 (.inr k')))
        rw [Cslib.Tensor.restrict_unit, Cslib.Tensor.mm_apply] at hmm
        refine Eq.trans hmm ?_
        dsimp only
        have hiff :
            (eA (fun i => y 0 (.inl i)) = eA (fun i => y 2 (.inl i)) ∧
             eB (fun j => y 0 (.inr j)) = eB (fun j => y 1 (.inl j)) ∧
             eE (fun k' => y 1 (.inr k')) = eE (fun k' => y 2 (.inr k'))) ↔
            ((∀ i : Fin a, y 0 (.inl i) = y 2 (.inl i)) ∧
             (∀ j : Fin b, y 0 (.inr j) = y 1 (.inl j)) ∧
             (∀ k' : Fin e, y 1 (.inr k') = y 2 (.inr k'))) := by
          constructor
          · rintro ⟨h1, h2, h3⟩
            exact ⟨congrFun (eA.injective h1), congrFun (eB.injective h2),
              congrFun (eE.injective h3)⟩
          · rintro ⟨h1, h2, h3⟩
            exact ⟨congrArg eA (funext h1), congrArg eB (funext h2), congrArg eE (funext h3)⟩
        by_cases hQ : (∀ i : Fin a, y 0 (.inl i) = y 2 (.inl i)) ∧
            (∀ j : Fin b, y 0 (.inr j) = y 1 (.inl j)) ∧
            (∀ k' : Fin e, y 1 (.inr k') = y 2 (.inr k'))
        · exact (hite_pos (hiff.mpr hQ)).trans (hite_pos hQ).symm
        · exact (hite_neg (fun h' => hQ (hiff.mp h'))).trans (hite_neg hQ).symm
      rw [hcollapse]
      let j : ∀ idx : Fin P.edges.card,
          Position {w : Fin v // w ∈ (homFormEdgeEquiv P idx).1} (fun _ => Fin c) :=
        fun idx w => x (.inl ⟨idx, w⟩)
      let j' : Position PEmpty.{1} (fun m => m.elim) := fun m => m.elim
      have hx : x = (homFormMap F P (by omega) hP c hc).combinePos j j' := by
        funext m; cases m with | inl _ => rfl | inr mo => exact mo.elim
      have hhat := hatTensor_homFormMap (F := F) P (by omega) hP c hc j j'
      rw [← hx] at hhat
      rw [hhat]
      -- Compare the sum over `y` with `if ∃ σ, ∀ idx w, j idx w = σ w.1 then 1 else 0`!
      by_cases hEx : ∃ σ : Fin v → Fin c, ∀ (idx : Fin P.edges.card)
          (w : {w : Fin v // w ∈ (homFormEdgeEquiv P idx).1}), j idx w = σ w.1
      · rw [hite_pos hEx]
        rcases hEx with ⟨σ, hσ⟩
        let yStar : (p : Fin 3) → CliquePartVert v p → Fin c :=
          fun p w => σ (cliquePartVertToFin p w)
        rw [Finset.sum_eq_single yStar]
        · have hagree : (∀ i : Fin a, yStar 0 (.inl i) = yStar 2 (.inl i)) ∧
              (∀ j' : Fin b, yStar 0 (.inr j') = yStar 1 (.inl j')) ∧
              (∀ k' : Fin e, yStar 1 (.inr k') = yStar 2 (.inr k')) :=
            ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
          have hmatch : ∀ (p : Fin 3) (w : CliquePartVert v p) (idx : Fin P.edges.card)
              (_ : cliqueEdgePart (homFormEdgeEquiv P idx).1 = p)
              (hw : cliquePartVertToFin p w ∈ (homFormEdgeEquiv P idx).1),
              yStar p w = (x (.inl ⟨idx, ⟨cliquePartVertToFin p w, hw⟩⟩) : Fin c) :=
            fun p w idx _ hw => (hσ idx ⟨cliquePartVertToFin p w, hw⟩).symm
          rw [hite_pos hagree, hite_pos hmatch, mul_one]
        · intro y _ hne
          have hnot : ¬ ∀ (p : Fin 3) (w : CliquePartVert v p) (idx : Fin P.edges.card)
              (_ : cliqueEdgePart (homFormEdgeEquiv P idx).1 = p)
              (hw : cliquePartVertToFin p w ∈ (homFormEdgeEquiv P idx).1),
              y p w = (x (.inl ⟨idx, ⟨cliquePartVertToFin p w, hw⟩⟩) : Fin c) := by
            intro hall; apply hne; funext p w
            obtain ⟨idx, hp, hw⟩ := cliquePartVert_exists_edge hv p w
            exact (hall p w idx hp hw).trans (hσ idx ⟨cliquePartVertToFin p w, hw⟩)
          rw [hite_neg hnot, mul_zero]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · rw [hite_neg hEx]
        refine Finset.sum_eq_zero fun y _ => ?_
        by_cases hagree : (∀ i : Fin a, y 0 (.inl i) = y 2 (.inl i)) ∧
            (∀ j' : Fin b, y 0 (.inr j') = y 1 (.inl j')) ∧
            (∀ k' : Fin e, y 1 (.inr k') = y 2 (.inr k'))
        · have hnot : ¬ ∀ (p : Fin 3) (w : CliquePartVert v p) (idx : Fin P.edges.card)
              (_ : cliqueEdgePart (homFormEdgeEquiv P idx).1 = p)
              (hw : cliquePartVertToFin p w ∈ (homFormEdgeEquiv P idx).1),
              y p w = (x (.inl ⟨idx, ⟨cliquePartVertToFin p w, hw⟩⟩) : Fin c) := by
            intro hall; apply hEx
            let σ : Fin v → Fin c := fun u =>
              if h1 : u.1 < a then y 0 (.inl ⟨u.1, h1⟩)
              else if h2 : u.1 < a + b then y 1 (.inl ⟨u.1 - a, by omega⟩)
              else y 2 (.inr ⟨u.1 - (a + b), by omega⟩)
            refine ⟨σ, fun idx ⟨u, hu⟩ => ?_⟩
            have hcard2 := P.edge_card (homFormEdgeEquiv P idx).1 (homFormEdgeEquiv P idx).2
            obtain ⟨w, hw_eq⟩ := cliqueEdgePart_mem_range hcard2 hu
            have h1 := hall (cliqueEdgePart (homFormEdgeEquiv P idx).1) w idx rfl (hw_eq.symm ▸ hu)
            have hσ_eq : σ (cliquePartVertToFin (cliqueEdgePart (homFormEdgeEquiv P idx).1) w) =
                y (cliqueEdgePart (homFormEdgeEquiv P idx).1) w := by
              generalize cliqueEdgePart (homFormEdgeEquiv P idx).1 = p at w
              fin_cases p
              · rcases w with i | j'
                · dsimp only [σ, cliquePartVertToFin]; rw [dite_eq_left i.2]
                  exact congrArg (fun x => y 0 (.inl x)) (Fin.ext rfl)
                · dsimp only [σ, cliquePartVertToFin]
                  rw [dite_eq_right (by dsimp only [a]; omega),
                    dite_eq_left (by dsimp only [a, b]; omega)]
                  exact (congrArg (fun x => y 1 (.inl x))
                    (Fin.ext (by dsimp only [a]; omega))).trans (hagree.2.1 j').symm
              · rcases w with j' | k'
                · dsimp only [σ, cliquePartVertToFin]
                  rw [dite_eq_right (by dsimp only [a]; omega),
                    dite_eq_left (by dsimp only [a, b]; omega)]
                  exact congrArg (fun x => y 1 (.inl x)) (Fin.ext (by dsimp only [a]; omega))
                · dsimp only [σ, cliquePartVertToFin]
                  rw [dite_eq_right (by dsimp only [a]; omega),
                    dite_eq_right (by dsimp only [a, b]; omega)]
                  exact (congrArg (fun x => y 2 (.inr x))
                    (Fin.ext (by dsimp only [a, b]; omega))).trans (hagree.2.2 k').symm
              · rcases w with i | k'
                · dsimp only [σ, cliquePartVertToFin]; rw [dite_eq_left i.2]
                  exact (congrArg (fun x => y 0 (.inl x)) (Fin.ext rfl)).trans (hagree.1 i)
                · dsimp only [σ, cliquePartVertToFin]
                  rw [dite_eq_right (by dsimp only [a]; omega),
                    dite_eq_right (by dsimp only [a, b]; omega)]
                  exact congrArg (fun x => y 2 (.inr x)) (Fin.ext (by dsimp only [a, b]; omega))
            have h2 : j idx ⟨u, hu⟩ =
                (x (.inl ⟨idx, ⟨cliquePartVertToFin _ w, hw_eq.symm ▸ hu⟩⟩) : Fin c) := by
              change x (.inl ⟨idx, ⟨u, hu⟩⟩) = _
              congr 1; exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Subtype.ext hw_eq.symm)))
            rw [h2, ← h1, ← hσ_eq, hw_eq]
          rw [hite_neg hnot, mul_zero]
        · rw [hite_neg hagree, zero_mul] }

/-- Base looplessness and amortized-cost-`≤ d` execution tree for `cliqueBaseRealization`. -/
private theorem cliqueBase_execTree {F : Type*} [CommSemiring F]
    {v c d : ℕ} (hv : 3 ≤ v) (hc : 0 < c) (hd : 0 < d)
    (hP : (SimpleGraph.completeGraph (Fin v)).toUniformHypergraph.edges.Nonempty)
    (hrank : Cslib.Tensor.Rank d
      (Cslib.Tensor.mm (c ^ (v / 3)) (c ^ ((v + 1) / 3)) (c ^ ((v + 2) / 3)) :
        Cslib.Tensor F _ _ _))
    (hd_ge : max (c ^ (v / 3) * c ^ ((v + 1) / 3))
      (max (c ^ ((v + 1) / 3) * c ^ ((v + 2) / 3))
        (c ^ (v / 3) * c ^ ((v + 2) / 3))) ≤ d) :
    let R := cliqueBaseRealization hv hc hd hP hrank
    let D := R.attach 0
    D.IsLoopless ∧
    ∃ t : BinTree D.V, D.IsExecTree t ∧
      D.execTreeAmortizedCost (fun u => Sum.isRight u = true) t ≤ d := by
  classical
  let P := (SimpleGraph.completeGraph (Fin v)).toUniformHypergraph
  let R := cliqueBaseRealization hv hc hd hP hrank
  let D := R.attach 0
  let _ := D.fintypeV; let _ := D.decEqV; let _ := D.fintypeE
  let _ := D.decEqE; let _ := D.decInc; let _ := D.fintypeIdx
  let isSock : D.V → Prop := fun u => Sum.isRight u = true
  let sockV (idx : Fin P.edges.card) : D.V := Sum.inr idx
  let edgeV (idx : Fin P.edges.card) : D.V := Sum.inl (.inr idx)
  let partV (p : Fin 3) : D.V := Sum.inl (.inl p)
  let rankE : D.E := Sum.inl ()
  have hll : D.IsLoopless := by
    intro m ⟨_, hcard1⟩
    have hnot1 : ∀ u₁ u₂ : D.V, u₁ ≠ u₂ → D.inc u₁ m → D.inc u₂ m → False :=
        fun u₁ u₂ hne h1 h2 => by
      have hsub : ({u₁, u₂} : Finset D.V) ⊆ Finset.univ.filter fun u => D.inc u m :=
        Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
      have hcard1' : (Finset.univ.filter fun u => D.inc u m).card = 1 := by convert hcard1
      have h2' := (Finset.card_pair hne).symm.le.trans (Finset.card_le_card hsub)
      omega
    rcases m with ⟨⟩ | (⟨p, w⟩ | ⟨idx, x⟩)
    · exact hnot1 (partV 0) (partV 1)
        (fun h => absurd (Sum.inl.inj (Sum.inl.inj h)) (by decide)) True.intro True.intro
    · obtain ⟨idx, hp, hw⟩ := cliquePartVert_exists_edge hv p w
      exact hnot1 (partV p) (edgeV idx) (fun h => by cases Sum.inl.inj h) rfl ⟨hp, hw⟩
    · exact hnot1 (edgeV idx) (sockV idx) (fun h => by cases h) rfl
        ((R.isInputMode_iff idx (.inr (.inr ⟨idx, x⟩))).mpr ⟨True.intro, x, rfl⟩)
  -- Build leaf pairs `pairT idx := node (leaf (sockV idx)) (leaf (edgeV idx))`.
  let pairT (idx : Fin P.edges.card) : BinTree D.V :=
    .node (.leaf (sockV idx)) (.leaf (edgeV idx))
  have hinc_sock : ∀ (idx : Fin P.edges.card) (m : D.E),
      D.inc (sockV idx) m ↔ ∃ x : {x : Fin v // x ∈ (homFormEdgeEquiv P idx).1},
        m = .inr (.inr ⟨idx, x⟩) := fun idx m =>
    (R.isInputMode_iff idx m).trans ⟨by
      rintro ⟨hbd, x, hEq⟩
      cases m with
      | inl _ => exact False.elim hbd
      | inr m' =>
        cases m' with
        | inl _ => exact False.elim hbd
        | inr q =>
          have hq := Sum.inl.inj hEq
          rcases q with ⟨idx', x'⟩
          have hi : idx' = idx := (Sigma.mk.inj_iff.mp hq).1
          subst hi
          exact ⟨x', rfl⟩,
      fun ⟨x, hx⟩ => hx ▸ ⟨True.intro, x, rfl⟩⟩
  have hpart_vol : ∀ p : Fin 3,
      (∏ _w : CliquePartVert v p, c) ≤ d := by
    intro p
    fin_cases p
    · have h : (∏ _ : CliquePartVert v 0, c) = c ^ (v / 3) * c ^ ((v + 1) / 3) := by
        change (∏ _ : Fin (v / 3) ⊕ Fin ((v + 1) / 3), c) = _
        rw [Fintype.prod_sum_type]; simp
      exact h.le.trans ((le_max_left _ _).trans hd_ge)
    · have h : (∏ _ : CliquePartVert v 1, c) = c ^ ((v + 1) / 3) * c ^ ((v + 2) / 3) := by
        change (∏ _ : Fin ((v + 1) / 3) ⊕ Fin ((v + 2) / 3), c) = _
        rw [Fintype.prod_sum_type]; simp
      exact h.le.trans (((le_max_left _ _).trans (le_max_right _ _)).trans hd_ge)
    · have h : (∏ _ : CliquePartVert v 2, c) = c ^ (v / 3) * c ^ ((v + 2) / 3) := by
        change (∏ _ : Fin (v / 3) ⊕ Fin ((v + 2) / 3), c) = _
        rw [Fintype.prod_sum_type]; simp
      exact h.le.trans (((le_max_right _ _).trans (le_max_right _ _)).trans hd_ge)
  have hc2_le_d : c ^ 2 ≤ d := by
    have h1 : c ^ 1 * c ^ 1 ≤ c ^ (v / 3) * c ^ ((v + 1) / 3) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right hc (by omega)) (Nat.pow_le_pow_right hc (by omega))
    have h2 : c ^ 2 = c ^ 1 * c ^ 1 := by ring
    exact h2.le.trans (h1.trans ((le_max_left _ _).trans hd_ge))
  have hbd_D : ∀ m : D.E, ¬ D.boundary m := fun m hm => by
    change R.isOutputMode m at hm
    rcases (R.isOutputMode_iff m).mp hm with ⟨_, mo, _⟩
    exact mo.elim
  have hsubB_pair_sub : ∀ idx : Fin P.edges.card,
      D.subBoundary (treeFinset (pairT idx)) ⊆
        Finset.univ.image fun w : CliquePartVert v (cliqueEdgePart (homFormEdgeEquiv P idx).1) =>
          (Sum.inr (.inl ⟨cliqueEdgePart (homFormEdgeEquiv P idx).1, w⟩) : D.E) := by
    intro idx m hm
    rw [D.mem_subBoundary_iff] at hm
    rcases hm with ⟨⟨u, hu, hinc⟩, hbd | ⟨u', hu', hinc'⟩⟩
    · exact False.elim (hbd_D m hbd)
    · rw [treeFinset_node, treeFinset_leaf, treeFinset_leaf, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_singleton] at hu
      cases m with
      | inl _ =>
        rcases hu with rfl | rfl
        · exact absurd ((hinc_sock idx _).mp hinc) (by rintro ⟨_, h⟩; cases h)
        · cases hinc
      | inr m' =>
        cases m' with
        | inl q =>
          rcases hu with rfl | rfl
          · exact absurd ((hinc_sock idx _).mp hinc) (by rintro ⟨_, h⟩; cases h)
          · rcases hinc with ⟨hp, _⟩
            rcases q with ⟨p, w⟩
            subst hp
            exact Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩
        | inr q =>
          rcases q with ⟨idx', x'⟩
          have hidx_eq : idx' = idx := by
            rcases hu with rfl | rfl
            · rcases (hinc_sock idx _).mp hinc with ⟨_, h⟩
              exact (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj h))).1
            · exact hinc.symm
          subst hidx_eq
          exfalso; apply hu'
          rw [treeFinset_node, treeFinset_leaf, treeFinset_leaf, Finset.mem_union,
            Finset.mem_singleton, Finset.mem_singleton]
          cases u' with
          | inr idx'' =>
            rcases (hinc_sock idx'' _).mp hinc' with ⟨_, h⟩
            left; exact congrArg sockV (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj h))).1.symm
          | inl u'' =>
            cases u'' with
            | inl _ => cases hinc'
            | inr idx'' => right; exact congrArg edgeV hinc'
  have hpair_amort : ∀ idx : Fin P.edges.card,
      D.execTreeAmortizedCost isSock (pairT idx) ≤ d := by
    intro idx
    rw [D.execTreeAmortizedCost_node, D.execTreeAmortizedCost_leaf, D.execTreeAmortizedCost_leaf]
    have hsl : HyperTensorNetwork.subtreeHasSocket isSock (.leaf (sockV idx)) :=
      ⟨sockV idx, List.mem_cons_self .., rfl⟩
    have hsr : ¬ HyperTensorNetwork.subtreeHasSocket isSock (.leaf (edgeV idx)) := by
      rintro ⟨v', hv', hrv⟩; simp only [treeLeaves_leaf,
        List.mem_singleton] at hv'; subst hv'; cases hrv
    rw [D.nodeAmortizedCost_left hsl hsr]
    have hcard_fin_c : ∀ m : D.E, (∃ q, m = .inr q) → @Fintype.card _ (D.fintypeIdx m) = c := by
      rintro m ⟨q, rfl⟩; exact Fintype.card_fin c
    have hvol_sock : D.subVolume (treeFinset (.leaf (sockV idx))) ≤ d := by
      rw [D.subVolume_eq_prod]
      have hsub : D.subBoundary (treeFinset (.leaf (sockV idx))) ⊆
          Finset.univ.image fun x : {x : Fin v // x ∈ (homFormEdgeEquiv P idx).1} =>
            (Sum.inr (.inr ⟨idx, x⟩) : D.E) := by
        intro m hm
        rcases (D.mem_subBoundary_iff _ _).mp hm with ⟨⟨u, hu, hinc⟩, _⟩
        rw [treeFinset_leaf, Finset.mem_singleton] at hu; subst hu
        rcases (hinc_sock idx m).mp hinc with ⟨x, rfl⟩
        exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
      have h1 := Finset.prod_le_prod_of_subset_of_one_le hsub fun m _ _ =>
        Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (D.nonemptyIdx m))
      have h2 : (∏ m ∈ Finset.univ.image (fun x : {x : Fin v // x ∈ (homFormEdgeEquiv P idx).1} =>
          (Sum.inr (.inr ⟨idx, x⟩) : D.E)), @Fintype.card _ (D.fintypeIdx m)) = c ^ 2 := by
        rw [Finset.prod_image (fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp
          (Sum.inr.inj (Sum.inr.inj h))).2)]
        have hcard2 : Fintype.card {x : Fin v // x ∈ (homFormEdgeEquiv P idx).1} = 2 := by
          simpa [Fintype.card_coe] using
            P.edge_card (homFormEdgeEquiv P idx).1 (homFormEdgeEquiv P idx).2
        rw [Finset.prod_congr rfl fun x _ => hcard_fin_c _ ⟨_, rfl⟩, Finset.prod_const,
          Finset.card_univ, hcard2]
      exact (h1.trans_eq h2).trans hc2_le_d
    have hvol_pair : D.subVolume (treeFinset (pairT idx)) ≤ d := by
      rw [D.subVolume_eq_prod]
      have h1 := Finset.prod_le_prod_of_subset_of_one_le (hsubB_pair_sub idx) fun m _ _ =>
        Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (D.nonemptyIdx m))
      have h2 : (∏ m ∈ Finset.univ.image (fun w : CliquePartVert v
          (cliqueEdgePart (homFormEdgeEquiv P idx).1) =>
          (Sum.inr (.inl ⟨cliqueEdgePart (homFormEdgeEquiv P idx).1, w⟩) : D.E)),
          @Fintype.card _ (D.fintypeIdx m)) =
          ∏ _w : CliquePartVert v (cliqueEdgePart (homFormEdgeEquiv P idx).1), c := by
        rw [Finset.prod_image (fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp
          (Sum.inl.inj (Sum.inr.inj h))).2)]
        exact Finset.prod_congr rfl fun _ _ => hcard_fin_c _ ⟨_, rfl⟩
      exact (h1.trans_eq h2).trans (hpart_vol _)
    exact max_le (max_le hvol_pair hvol_sock) (max_le hd.le hd.le)
  -- For each `p : Fin 3`, fold all `pairT idx` with `cliqueEdgePart idx = p` into `Tp`, then
  -- contract with `leaf (partV p)` into `Up`.
  let partList (p : Fin 3) : List (Fin P.edges.card) :=
    (List.finRange P.edges.card).filter fun idx => cliqueEdgePart (homFormEdgeEquiv P idx).1 == p
  have hpartList_ne : ∀ p : Fin 3, (partList p).map pairT ≠ [] := fun p => by
    have hw0 : Nonempty (CliquePartVert v p) := by
      fin_cases p
      · exact ⟨.inl ⟨0, by omega⟩⟩
      · exact ⟨.inl ⟨0, by omega⟩⟩
      · exact ⟨.inl ⟨0, by omega⟩⟩
    obtain ⟨idx, hp, _⟩ := cliquePartVert_exists_edge hv p hw0.some
    have hmem : idx ∈ partList p :=
      List.mem_filter.mpr ⟨List.mem_finRange idx, by simp [P, hp]⟩
    exact List.ne_nil_of_mem (List.mem_map_of_mem hmem)
  let Tp (p : Fin 3) : BinTree D.V := foldNonemptyTrees ((partList p).map pairT) (hpartList_ne p)
  let Up (p : Fin 3) : BinTree D.V := .node (Tp p) (.leaf (partV p))
  let t : BinTree D.V := .node (.node (Up 0) (Up 1)) (Up 2)
  have hmem_Tp : ∀ (p : Fin 3) (u : D.V), u ∈ treeLeaves (Tp p) ↔
      ∃ idx : Fin P.edges.card, cliqueEdgePart (homFormEdgeEquiv P idx).1 = p ∧
        (u = sockV idx ∨ u = edgeV idx) := fun p u => by
    rw [treeLeaves_foldNonemptyTrees, List.mem_flatMap]
    constructor
    · rintro ⟨tr, htr, hu⟩
      rcases List.mem_map.mp htr with ⟨idx, hidx, rfl⟩
      have hp : cliqueEdgePart (homFormEdgeEquiv P idx).1 = p := by
        simpa using (List.mem_filter.mp hidx).2
      simp only [pairT, treeLeaves_node, treeLeaves_leaf, List.mem_append, List.mem_singleton] at hu
      exact ⟨idx, hp, hu⟩
    · rintro ⟨idx, hp, hu⟩
      refine ⟨pairT idx, List.mem_map.mpr ⟨idx,
        List.mem_filter.mpr ⟨List.mem_finRange idx, by simp [hp]⟩, rfl⟩, ?_⟩
      simp only [pairT, treeLeaves_node, treeLeaves_leaf, List.mem_append, List.mem_singleton]
      exact hu
  have hsubB_Up : ∀ p : Fin 3, D.subBoundary (treeFinset (Up p)) ⊆ {rankE} := by
    intro p m hm
    rw [Finset.mem_singleton]
    rcases (D.mem_subBoundary_iff _ m).mp hm with ⟨⟨u, hu, hinc⟩, hbd | ⟨u', hu', hinc'⟩⟩
    · exact False.elim (hbd_D m hbd)
    · rw [treeFinset_node, treeFinset_leaf, Finset.mem_union, Finset.mem_singleton,
        mem_treeFinset_iff_mem_treeLeaves, hmem_Tp] at hu
      have hnot_in : ∀ w : D.V, w ∉ treeFinset (Up p) ↔
          w ≠ partV p ∧
          ∀ idx : Fin P.edges.card, cliqueEdgePart (homFormEdgeEquiv P idx).1 = p →
            w ≠ sockV idx ∧ w ≠ edgeV idx := fun w => by
        rw [treeFinset_node, treeFinset_leaf, Finset.mem_union, Finset.mem_singleton,
          mem_treeFinset_iff_mem_treeLeaves, hmem_Tp]
        push Not; exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
      rcases (hnot_in u').mp hu' with ⟨hu'_ne_p, hu'_ne_idx⟩
      cases m with
      | inl u₀ => cases u₀; rfl
      | inr m' =>
        exfalso
        cases m' with
        | inl q =>
          rcases q with ⟨p', w⟩
          have hp_eq : p' = p := by
            rcases hu with ⟨idx, hp, rfl | rfl⟩ | rfl
            · exact absurd ((hinc_sock idx _).mp hinc) (by rintro ⟨_, h⟩; cases h)
            · exact hinc.1.symm.trans hp
            · exact hinc.symm
          subst hp_eq
          cases u' with
          | inr idx' => exact absurd ((hinc_sock idx' _).mp hinc') (by rintro ⟨_, h⟩; cases h)
          | inl u'' =>
            cases u'' with
            | inl p'' => exact hu'_ne_p (congrArg partV hinc')
            | inr idx' => exact (hu'_ne_idx idx' hinc'.1).2 rfl
        | inr q =>
          rcases q with ⟨idx', x'⟩
          have hp_eq : cliqueEdgePart (homFormEdgeEquiv P idx').1 = p := by
            rcases hu with ⟨idx, hp, rfl | rfl⟩ | rfl
            · rcases (hinc_sock idx _).mp hinc with ⟨_, h⟩
              have hi : idx' = idx := (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj h))).1
              subst hi; exact hp
            · have hi : idx' = idx := hinc.symm; subst hi; exact hp
            · cases hinc
          cases u' with
          | inr idx'' =>
            rcases (hinc_sock idx'' _).mp hinc' with ⟨_, h⟩
            have hi : idx'' = idx' := (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj h))).1.symm
            exact (hu'_ne_idx idx'' (hi ▸ hp_eq)).1 rfl
          | inl u'' =>
            cases u'' with
            | inl _ => cases hinc'
            | inr idx'' =>
              have hi : idx'' = idx' := hinc'
              exact (hu'_ne_idx idx'' (hi ▸ hp_eq)).2 rfl
  have hcard_fin_c : ∀ m : D.E, (∃ q, m = .inr q) → @Fintype.card _ (D.fintypeIdx m) = c := by
    rintro m ⟨q, rfl⟩; exact Fintype.card_fin c
  have hTp_prop : ∀ p : Fin 3,
      D.execTreeAmortizedCost isSock (Tp p) ≤ d ∧
      D.subBoundary (treeFinset (Tp p)) ⊆
        Finset.univ.image fun w : CliquePartVert v p => (Sum.inr (.inl ⟨p, w⟩) : D.E) := by
    intro p
    have hSp_prod : (∏ m ∈ Finset.univ.image (fun w : CliquePartVert v p =>
        (Sum.inr (.inl ⟨p, w⟩) : D.E)), @Fintype.card _ (D.fintypeIdx m)) ≤ d := by
      rw [Finset.prod_image (fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp
        (Sum.inl.inj (Sum.inr.inj h))).2)]
      exact (Finset.prod_congr rfl fun _ _ => hcard_fin_c _ ⟨_, rfl⟩).le.trans (hpart_vol p)
    refine foldNonemptyTrees_amortized_and_subB D isSock d _ hSp_prod _ (hpartList_ne p) ?_
    intro tr htr
    rcases List.mem_map.mp htr with ⟨idx, hidx, rfl⟩
    have hp : cliqueEdgePart (homFormEdgeEquiv P idx).1 = p := by
      simpa using (List.mem_filter.mp hidx).2
    refine ⟨hpair_amort idx, ?_⟩
    exact hp ▸ hsubB_pair_sub idx
  have hUp_amort : ∀ p : Fin 3, D.execTreeAmortizedCost isSock (Up p) ≤ d := by
    intro p
    rw [D.execTreeAmortizedCost_node, D.execTreeAmortizedCost_leaf]
    have hsl : HyperTensorNetwork.subtreeHasSocket isSock (Tp p) := by
      have hw0 : Nonempty (CliquePartVert v p) := by
        fin_cases p
        · exact ⟨.inl ⟨0, by omega⟩⟩
        · exact ⟨.inl ⟨0, by omega⟩⟩
        · exact ⟨.inl ⟨0, by omega⟩⟩
      obtain ⟨idx, hp, _⟩ := cliquePartVert_exists_edge hv p hw0.some
      exact ⟨sockV idx, (hmem_Tp p _).mpr ⟨idx, hp, Or.inl rfl⟩, rfl⟩
    have hsr : ¬ HyperTensorNetwork.subtreeHasSocket isSock (.leaf (partV p)) := by
      rintro ⟨v', hv', hrv⟩; simp only [treeLeaves_leaf,
        List.mem_singleton] at hv'; subst hv'; cases hrv
    rw [D.nodeAmortizedCost_left hsl hsr]
    have hvol_Tp : D.subVolume (treeFinset (Tp p)) ≤ d := by
      rw [D.subVolume_eq_prod]
      have h1 := Finset.prod_le_prod_of_subset_of_one_le (hTp_prop p).2 fun m _ _ =>
        Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (D.nonemptyIdx m))
      have h2 : (∏ m ∈ Finset.univ.image (fun w : CliquePartVert v p =>
          (Sum.inr (.inl ⟨p, w⟩) : D.E)), @Fintype.card _ (D.fintypeIdx m)) ≤ d := by
        rw [Finset.prod_image (fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp
          (Sum.inl.inj (Sum.inr.inj h))).2)]
        exact (Finset.prod_congr rfl fun _ _ => hcard_fin_c _ ⟨_, rfl⟩).le.trans (hpart_vol p)
      exact h1.trans h2
    have hvol_Up : D.subVolume (treeFinset (Up p)) ≤ d := by
      rw [D.subVolume_eq_prod]
      have h1 := Finset.prod_le_prod_of_subset_of_one_le (hsubB_Up p) fun m _ _ =>
        Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (D.nonemptyIdx m))
      have h2 : (∏ m ∈ ({rankE} : Finset D.E), Fintype.card (D.idx m)) = d := by
        rw [Finset.prod_singleton]; exact Fintype.card_fin d
      exact h1.trans_eq h2
    exact max_le (max_le hvol_Up hvol_Tp) (max_le (hTp_prop p).1 hd.le)
  have hsubB_01 : D.subBoundary (treeFinset (.node (Up 0) (Up 1))) ⊆ {rankE} := by
    rw [treeFinset_node]
    exact (subBoundary_union_subset D _ _).trans (Finset.union_subset (hsubB_Up 0) (hsubB_Up 1))
  have hnode_le_d : ∀ (a b : BinTree D.V),
      D.subBoundary (treeFinset a) ⊆ {rankE} →
      D.subBoundary (treeFinset b) ⊆ {rankE} →
      D.nodeCost a b ≤ d := by
    intro a b ha hb
    rw [D.nodeCost_eq_prod]
    have h1 := Finset.prod_le_prod_of_subset_of_one_le (Finset.union_subset ha hb) fun m _ _ =>
      Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (D.nonemptyIdx m))
    have h2 : (∏ m ∈ ({rankE} : Finset D.E), Fintype.card (D.idx m)) = d := by
      rw [Finset.prod_singleton]; exact Fintype.card_fin d
    exact h1.trans_eq h2
  have ht_amort : D.execTreeAmortizedCost isSock t ≤ d := by
    dsimp only [t]
    rw [D.execTreeAmortizedCost_node, D.execTreeAmortizedCost_node]
    exact max_le ((D.nodeAmortizedCost_le_nodeCost isSock _ _).trans
        (hnode_le_d _ _ hsubB_01 (hsubB_Up 2)))
      (max_le (max_le ((D.nodeAmortizedCost_le_nodeCost isSock _ _).trans
          (hnode_le_d _ _ (hsubB_Up 0) (hsubB_Up 1)))
        (max_le (hUp_amort 0) (hUp_amort 1))) (hUp_amort 2))
  have hnd_Tp : ∀ p : Fin 3, (treeLeaves (Tp p)).Nodup := fun p => by
    rw [treeLeaves_foldNonemptyTrees, List.flatMap_map, List.nodup_flatMap]
    refine ⟨fun idx _ => ?_, ?_⟩
    · rw [treeLeaves_node, treeLeaves_leaf, treeLeaves_leaf, List.nodup_append]
      exact ⟨List.nodup_singleton _, List.nodup_singleton _,
        fun _ hu _ hv hEq => by
          rw [List.mem_singleton] at hu hv; subst hu; subst hv; cases hEq⟩
    · have hnd_p : (partList p).Nodup := (List.nodup_finRange _).filter _
      exact hnd_p.imp fun hne u hu1 hu2 => by
        simp only [pairT, treeLeaves_node, treeLeaves_leaf, List.mem_append,
          List.mem_singleton] at hu1 hu2
        rcases hu1 with rfl | rfl <;> rcases hu2 with h | h
        · exact hne (Sum.inr.inj h)
        · cases h
        · cases h
        · exact hne (Sum.inr.inj (Sum.inl.inj h))
  have hmem_Up : ∀ (p : Fin 3) (u : D.V), u ∈ treeLeaves (Up p) ↔
      u = partV p ∨ ∃ idx : Fin P.edges.card,
        cliqueEdgePart (homFormEdgeEquiv P idx).1 = p ∧ (u = sockV idx ∨ u = edgeV idx) :=
    fun p u => by
      dsimp only [Up]
      rw [treeLeaves_node, treeLeaves_leaf, List.mem_append, List.mem_singleton, hmem_Tp, or_comm]
  have hnd_Up : ∀ p : Fin 3, (treeLeaves (Up p)).Nodup := fun p => by
    rw [treeLeaves_node, List.nodup_append]
    refine ⟨hnd_Tp p, List.nodup_singleton _, fun u hu1 _ hu2 hEq => ?_⟩
    rw [treeLeaves_leaf, List.mem_singleton] at hu2; subst hEq; subst hu2
    rcases (hmem_Tp p _).mp hu1 with ⟨_, _, h | h⟩ <;> cases h
  have hdisj_Up : ∀ p₁ p₂ : Fin 3, p₁ ≠ p₂ →
      ∀ u ∈ treeLeaves (Up p₁), u ∉ treeLeaves (Up p₂) := by
    intro p₁ p₂ hne u hu1 hu2
    rcases (hmem_Up p₁ u).mp hu1 with rfl | ⟨idx₁, hp₁, rfl | rfl⟩ <;>
      rcases (hmem_Up p₂ _).mp hu2 with h | ⟨idx₂, hp₂, h | h⟩
    · exact hne (Sum.inl.inj (Sum.inl.inj h))
    · cases h
    · cases h
    · cases h
    · cases Sum.inr.inj h; exact hne (hp₁.symm.trans hp₂)
    · cases h
    · cases h
    · cases h
    · cases Sum.inr.inj (Sum.inl.inj h); exact hne (hp₁.symm.trans hp₂)
  have ht_exec : D.IsExecTree t := by
    refine ⟨?_, ?_⟩
    · dsimp only [t]
      simp only [treeLeaves_node, List.nodup_append]
      refine ⟨⟨hnd_Up 0, hnd_Up 1, fun u hu1 v hv1 hEq => by
          subst hEq; exact hdisj_Up 0 1 (by decide) u hu1 hv1⟩,
        hnd_Up 2, fun u hu1 v hv2 hEq => by
          subst hEq
          rcases List.mem_append.mp hu1 with h0 | h1
          · exact hdisj_Up 0 2 (by decide) u h0 hv2
          · exact hdisj_Up 1 2 (by decide) u h1 hv2⟩
    · ext u
      rw [← mem_treeLeaves_iff_mem_leafSet]
      simp only [Set.mem_univ, iff_true, t, treeLeaves_node, List.mem_append]
      rcases u with (p | idx) | idx
      · fin_cases p
        · exact Or.inl (Or.inl ((hmem_Up 0 _).mpr (Or.inl rfl)))
        · exact Or.inl (Or.inr ((hmem_Up 1 _).mpr (Or.inl rfl)))
        · exact Or.inr ((hmem_Up 2 _).mpr (Or.inl rfl))
      · generalize hp' : cliqueEdgePart (homFormEdgeEquiv P idx).1 = p
        fin_cases p
        · exact Or.inl (Or.inl ((hmem_Up 0 _).mpr (Or.inr ⟨idx, hp', Or.inr rfl⟩)))
        · exact Or.inl (Or.inr ((hmem_Up 1 _).mpr (Or.inr ⟨idx, hp', Or.inr rfl⟩)))
        · exact Or.inr ((hmem_Up 2 _).mpr (Or.inr ⟨idx, hp', Or.inr rfl⟩))
      · generalize hp' : cliqueEdgePart (homFormEdgeEquiv P idx).1 = p
        fin_cases p
        · exact Or.inl (Or.inl ((hmem_Up 0 _).mpr (Or.inr ⟨idx, hp', Or.inl rfl⟩)))
        · exact Or.inl (Or.inr ((hmem_Up 1 _).mpr (Or.inr ⟨idx, hp', Or.inl rfl⟩)))
        · exact Or.inr ((hmem_Up 2 _).mpr (Or.inr ⟨idx, hp', Or.inl rfl⟩))
  exact ⟨hll, t, ht_exec, ht_amort⟩

/-- **Lemma 5.7 (Clique-counting forms, §5.4)**: For all constants `v ≥ 3` and `ε > 0`, the
`v`-clique homomorphism-counting form `homFormMap F K_v n` admits a zero-padded tensor network
execution of cost and operation count `O(n ^ (β + ε))`, where
`β = omegaTriple F (v / 3) ((v + 1) / 3) ((v + 2) / 3)` satisfies
`ω * v / 3 ≤ β ≤ ω * v / 3 + (v % 3)`. -/
theorem lemma_5_7_cliqueForm (F : Type*) [Field F] {v : ℕ} (hv : 3 ≤ v) {ε : ℝ} (hε : 0 < ε) :
    let P := (SimpleGraph.completeGraph (Fin v)).toUniformHypergraph
    have hP : P.edges.Nonempty := by
      refine ⟨{⟨0, by omega⟩, ⟨1, by omega⟩}, ?_⟩
      rw [SimpleGraph.mem_toUniformHypergraph_edges]
      exact ⟨fun _ _ _ _ hne => hne, Finset.card_pair (by intro h; simp [Fin.ext_iff] at h)⟩
    let β : ℝ := omegaTriple F (v / 3 : ℕ) ((v + 1) / 3 : ℕ) ((v + 2) / 3 : ℕ)
    omegaRank F * (v : ℝ) / 3 ≤ β ∧
    β ≤ omegaRank F * (v : ℝ) / 3 + ((v % 3 : ℕ) : ℝ) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (hn : 1 ≤ n) →
      ∃ (Q : PaddedRealization (homFormMap F P (by omega) hP n (by omega)))
        (t : BinTree (Q.real.attach 0).V),
        (Q.real.attach 0).IsLoopless ∧
        (Q.real.attach 0).IsExecTree t ∧
        (Q.real.cost : ℝ) ≤ C * (n : ℝ) ^ (β + ε) ∧
        ((Q.real.attach 0).execTreeCost t : ℝ) ≤ C * (n : ℝ) ^ (β + ε) ∧
        ((Q.real.attach 0).execTreeOpCount t : ℝ) ≤ C * (n : ℝ) ^ (β + ε) ∧
        ((Q.real.attach 0).execTreeArithOpCount t : ℝ) ≤ C * (n : ℝ) ^ (β + ε) := by
  intro P hP β
  obtain ⟨hβ_lo, hβ_hi⟩ := omega_clique_bounds F hv
  refine ⟨hβ_lo, hβ_hi, ?_⟩
  have hδ : 0 < ε / 2 := by linarith
  obtain ⟨c, d, hc2, hd_ge, hd_hi, hrank⟩ :=
    exists_base_mm_rank_of_gt_omegaTriple_nat F (a := v / 3) (b := (v + 1) / 3)
      (e := (v + 2) / 3) hδ
  have hc1 : 1 ≤ c := by omega
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hlogc : 0 < Real.log (c : ℝ) := Real.log_pos (by exact_mod_cast hc2)
  have hd_pos : 0 < d := lt_of_lt_of_le (Nat.mul_pos (pow_pos hc1 _) (pow_pos hc1 _))
    ((le_max_left _ _).trans hd_ge)
  have hd_rpos : (0 : ℝ) < d := by exact_mod_cast hd_pos
  have hω_ge2 : 2 ≤ omegaRank F := (omegaRank_bounds F).1
  have hβ_nn : 0 ≤ β := by
    have hv_nn : (0 : ℝ) ≤ v := Nat.cast_nonneg v
    nlinarith
  let Rbase := cliqueBaseRealization hv hc1 hd_pos hP hrank
  obtain ⟨hll_base, tbase, htbase, hamort_base⟩ :=
    cliqueBase_execTree hv hc1 hd_pos hP hrank hd_ge
  let cbase : ℕ := max 1 ((Rbase.attach 0).execTreeCost tbase)
  let Vcore : ℕ := 3 + P.edges.card
  let Vsock : ℕ := P.edges.card
  let α_log : ℝ := 1 / Real.log (c : ℝ)
  let C_log : ℝ := ((Vcore : ℝ) * α_log + (Vcore : ℝ) + (Vsock : ℝ) + 1) * (1 / (ε / 2) + 1)
  let C_const : ℝ := C_log * (cbase : ℝ)
  have hC_pos : 0 < C_const := by
    have hcb : (0 : ℝ) < cbase := by exact_mod_cast (le_max_left 1 _ : 1 ≤ cbase)
    dsimp only [C_const, C_log, α_log]; positivity
  refine ⟨C_const, hC_pos, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨q, hq1, hn_le_cq, hcq1_le_n, hq_log⟩ := exists_pow_bracket hc2 hn
  let Rq := Rbase.kronPow q hq1
  have hll_q : (Rq.attach 0).IsLoopless :=
    Realization.kronPow_attach_isLoopless (Realization.core_isLoopless_of_attach hll_base) q hq1
  obtain ⟨tq, htq, htq_cost⟩ := exists_kronPow_execTree Rbase tbase htbase q hq1
  let Q := paddedHomFormOfKronPow P (by omega) hP hc1 hq1 (by omega : 0 < n) hn_le_cq Rq
  have hdq1_le : ((d ^ (q - 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ (β + ε / 2) := by
    have hcq1_r : (c : ℝ) ^ (q - 1) ≤ (n : ℝ) := by exact_mod_cast hcq1_le_n
    push_cast
    calc (d : ℝ) ^ (q - 1)
        = (d : ℝ) ^ ((q - 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ ((c : ℝ) ^ (β + ε / 2)) ^ ((q - 1 : ℕ) : ℝ) :=
          Real.rpow_le_rpow hd_rpos.le hd_hi (Nat.cast_nonneg _)
      _ = ((c : ℝ) ^ ((q - 1 : ℕ) : ℝ)) ^ (β + ε / 2) := by
          rw [← Real.rpow_mul hc0.le, ← Real.rpow_mul hc0.le, mul_comm]
      _ = ((c : ℝ) ^ (q - 1)) ^ (β + ε / 2) := by rw [Real.rpow_natCast]
      _ ≤ (n : ℝ) ^ (β + ε / 2) :=
          Real.rpow_le_rpow (by positivity) hcq1_r (by linarith)
  have hcost_nat : (Q.real.attach 0).execTreeCost tq ≤ d ^ (q - 1) * cbase :=
    htq_cost.trans (Nat.mul_le_mul (Nat.pow_le_pow_left hamort_base _) (le_max_right 1 _))
  have hcard_V : Fintype.card (Q.real.attach 0).V = q * Vcore + Vsock := by
    change Fintype.card (((Fin 3 ⊕ Fin P.edges.card) × ULift (Fin q)) ⊕ Fin P.edges.card) = _
    simp [Vcore, Vsock, mul_comm]
  have hop_nat : (Q.real.attach 0).execTreeOpCount tq ≤
      (q * Vcore + Vsock) * (d ^ (q - 1) * cbase) := by
    have h1 : (Q.real.attach 0).execTreeOpCount tq ≤
        Fintype.card (Q.real.attach 0).V * (Q.real.attach 0).execTreeCost tq :=
      execTreeOpCount_le_card_mul_execTreeCost htq
    rw [hcard_V] at h1
    exact h1.trans (Nat.mul_le_mul_left _ hcost_nat)
  have hV_le : ((q * Vcore + Vsock : ℕ) : ℝ) ≤ C_log * (n : ℝ) ^ (ε / 2) := by
    have hlog := log_add_one_le_rpow hδ hn
    have hq_r : (q : ℝ) ≤ α_log * Real.log (n : ℝ) + 1 := by
      simpa only [α_log, one_div_mul_eq_div] using hq_log
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    have hlin : ((q * Vcore + Vsock : ℕ) : ℝ) ≤
        ((Vcore : ℝ) * α_log + (Vcore : ℝ) + (Vsock : ℝ) + 1) * (Real.log (n : ℝ) + 1) := by
      have hVc_nn : (0 : ℝ) ≤ Vcore := Nat.cast_nonneg _
      have hVs_nn : (0 : ℝ) ≤ Vsock := Nat.cast_nonneg _
      have hα_nn : 0 ≤ α_log := by dsimp only [α_log]; positivity
      have h1 : (q : ℝ) * (Vcore : ℝ) ≤ (α_log * Real.log (n : ℝ) + 1) * (Vcore : ℝ) :=
        mul_le_mul_of_nonneg_right hq_r hVc_nn
      have h2 : 0 ≤ (Vcore : ℝ) * Real.log (n : ℝ) := mul_nonneg hVc_nn hlog_nn
      have h3 : 0 ≤ (Vsock : ℝ) * Real.log (n : ℝ) := mul_nonneg hVs_nn hlog_nn
      have h4 : 0 ≤ (Vcore : ℝ) * α_log := mul_nonneg hVc_nn hα_nn
      have hcast : ((q * Vcore + Vsock : ℕ) : ℝ) = (q : ℝ) * (Vcore : ℝ) + (Vsock : ℝ) := by
        push_cast; ring
      rw [hcast]; linarith
    calc ((q * Vcore + Vsock : ℕ) : ℝ)
        ≤ ((Vcore : ℝ) * α_log + (Vcore : ℝ) + (Vsock : ℝ) + 1) * (Real.log (n : ℝ) + 1) := hlin
      _ ≤ ((Vcore : ℝ) * α_log + (Vcore : ℝ) + (Vsock : ℝ) + 1) *
            ((1 / (ε / 2) + 1) * (n : ℝ) ^ (ε / 2)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = C_log * (n : ℝ) ^ (ε / 2) := by dsimp only [C_log]; ring
  have hop_real : ((Q.real.attach 0).execTreeOpCount tq : ℝ) ≤ C_const * (n : ℝ) ^ (β + ε) := by
    have hcast : ((Q.real.attach 0).execTreeOpCount tq : ℝ) ≤
        ((q * Vcore + Vsock : ℕ) : ℝ) * (((d ^ (q - 1) : ℕ) : ℝ) * (cbase : ℝ)) := by
      exact_mod_cast hop_nat
    have hrpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (β + ε / 2) = (n : ℝ) ^ (β + ε) := by
      rw [← Real.rpow_add hn0]; congr 1; ring
    calc ((Q.real.attach 0).execTreeOpCount tq : ℝ)
        ≤ ((q * Vcore + Vsock : ℕ) : ℝ) * (((d ^ (q - 1) : ℕ) : ℝ) * (cbase : ℝ)) := hcast
      _ ≤ (C_log * (n : ℝ) ^ (ε / 2)) * ((n : ℝ) ^ (β + ε / 2) * (cbase : ℝ)) :=
          mul_le_mul hV_le (mul_le_mul_of_nonneg_right hdq1_le (Nat.cast_nonneg _))
            (by positivity) (by positivity)
      _ = C_const * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (β + ε / 2)) := by dsimp only [C_const]; ring
      _ = C_const * (n : ℝ) ^ (β + ε) := by rw [hrpow]
  have hcost_le_op : (Q.real.attach 0).execTreeCost tq ≤ (Q.real.attach 0).execTreeOpCount tq := by
    have hgen : ∀ (N : HyperTensorNetwork.{0} F) (u : BinTree N.V),
        N.execTreeCost u ≤ N.execTreeOpCount u := fun N u => by
      induction u with
      | leaf _ => simp
      | node l r ihl ihr => rw [N.execTreeCost_node, N.execTreeOpCount_node]; omega
    exact hgen (Q.real.attach 0) tq
  have hcost_real : ((Q.real.attach 0).execTreeCost tq : ℝ) ≤ C_const * (n : ℝ) ^ (β + ε) :=
    (by exact_mod_cast hcost_le_op : ((Q.real.attach 0).execTreeCost tq : ℝ) ≤ _).trans hop_real
  have harith_real : ((Q.real.attach 0).execTreeArithOpCount tq : ℝ) ≤
      C_const * (n : ℝ) ^ (β + ε) :=
    (by exact_mod_cast execTreeArithOpCount_le_execTreeOpCount (Q.real.attach 0) tq :
      ((Q.real.attach 0).execTreeArithOpCount tq : ℝ) ≤ _).trans hop_real
  have hreal_cost : (Q.real.cost : ℝ) ≤ C_const * (n : ℝ) ^ (β + ε) :=
    (by exact_mod_cast HyperTensorNetwork.netCost_le_execTreeCost hll_q htq :
      (Q.real.cost : ℝ) ≤ _).trans hcost_real
  exact ⟨Q, tq, hll_q, htq, hreal_cost, hcost_real, hop_real, harith_real⟩

end Papers.toc_v018a016
