module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Alexandros Hollender, Siddhartha
   Jain, Gilbert Maystre, William Pires, Robert Robere, Ran Tao, "Separations in Proof
   Complexity and TFNP", arXiv:2205.02168, https://arxiv.org/abs/2205.02168, DOI:
   https://doi.org/10.1145/3663758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Papers.arxiv_2205_02168.AlgebraicCharBase
public import Papers.arxiv_2205_02168.Defs
public import Papers.arxiv_2205_02168.ProofSystems
public import Papers.arxiv_2205_02168.RevResSimulations

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pruned Decision-Tree Weakening and Lemma 11 (`lem:dt-weakening`, Section 6.3)

This module establishes the reversible weakening and resolution infrastructure along arbitrary
decision trees used to simulate `SoPL_L` and `EoPL_L` formulations in `RevRes` and `RevResT`:
- Non-tautological clauses (`RevClause.IsNonTaut`) and pruned decision-tree simulation
  (`dtPrunePairs`), skipping redundant queries whose variables already occur in the current clause.
- Exact commutativity of composed pruned decision trees (`dtPruneBind_comm`).
- Lemma 11 (`lemma_dt_weakening_prune`, `lemma_dt_resolution_prune`, `lemma_dt_weakening`,
  `main.tex:1544-1556`).
- Axiom-to-weakening derivation (`revRes_from_axioms_to_weakenings`) and multiset expansion
  (`revRes_expand_multiset`).
-/

namespace Papers.arxiv_2205_02168

open Cslib Cslib.Logic.PL

public section

/-! ## Non-tautological clauses and pruned decision-tree simulation -/

/-- A `RevClause` is non-tautological if it contains no complementary pair
`(v, true), (v, false)`. -/
@[expose] public def RevClause.IsNonTaut {V : Type*} (C : RevClause V) : Prop :=
  ∀ v : V, ¬ ((v, true) ∈ C ∧ (v, false) ∈ C)

public theorem RevClause.isNonTaut_empty {V : Type*} : (∅ : RevClause V).IsNonTaut := by
  intro v h; simp at h

/-- Size (node count) of a decision tree, used for strong induction on composed trees. -/
private def dtNodeCount {V α : Type*} : DecisionTree V α → ℕ
  | DecisionTree.leaf _ => 1
  | DecisionTree.node _ l r => 1 + dtNodeCount l + dtNodeCount r

/-- Multiset of `(leafClause, output)` pairs obtained by simulating decision tree `T` starting from
clause `C`, skipping any query whose variable already appears in `C` (`main.tex:1571`). -/
@[expose] public def dtPrunePairs {V α : Type*} [DecidableEq V] :
    RevClause V → DecisionTree V α → Multiset (RevClause V × α)
  | C, DecisionTree.leaf a => {(C, a)}
  | C, DecisionTree.node v l r =>
    if (v, true) ∈ C then dtPrunePairs C l
    else if (v, false) ∈ C then dtPrunePairs C r
    else dtPrunePairs (insert (v, true) C) l + dtPrunePairs (insert (v, false) C) r

public theorem dtPrunePairs_leaf {V α : Type*} [DecidableEq V] (C : RevClause V) (a : α) :
    dtPrunePairs C (DecisionTree.leaf a) = {(C, a)} := rfl

public theorem dtPrunePairs_node {V α : Type*} [DecidableEq V] (C : RevClause V)
    (v : V) (l r : DecisionTree V α) :
    dtPrunePairs C (DecisionTree.node v l r) =
      if (v, true) ∈ C then dtPrunePairs C l
      else if (v, false) ∈ C then dtPrunePairs C r
      else dtPrunePairs (insert (v, true) C) l + dtPrunePairs (insert (v, false) C) r := rfl

public theorem dtPrunePairs_subset {V α : Type*} [DecidableEq V]
    (C : RevClause V) (T : DecisionTree V α) {D : RevClause V} {a : α}
    (h : (D, a) ∈ dtPrunePairs C T) : C ⊆ D := by
  induction T generalizing C with
  | leaf b =>
    simp only [dtPrunePairs, Multiset.mem_singleton, Prod.mk.injEq] at h
    rw [h.1]
  | node v l r ihl ihr =>
    dsimp only [dtPrunePairs] at h
    split_ifs at h
    · exact ihl C h
    · exact ihr C h
    · rcases Multiset.mem_add.mp h with h1 | h2
      · exact (Finset.subset_insert _ C).trans (ihl _ h1)
      · exact (Finset.subset_insert _ C).trans (ihr _ h2)

public theorem dtPrunePairs_isNonTaut {V α : Type*} [DecidableEq V]
    {C : RevClause V} (hC : C.IsNonTaut) (T : DecisionTree V α) {D : RevClause V} {a : α}
    (h : (D, a) ∈ dtPrunePairs C T) : D.IsNonTaut := by
  induction T generalizing C with
  | leaf b =>
    simp only [dtPrunePairs, Multiset.mem_singleton, Prod.mk.injEq] at h
    rw [h.1]; exact hC
  | node v l r ihl ihr =>
    dsimp only [dtPrunePairs] at h
    split_ifs at h with h1 h2
    · exact ihl hC h
    · exact ihr hC h
    · rcases Multiset.mem_add.mp h with hl | hr
      · refine ihl ?_ hl
        intro u ⟨ht, hf⟩
        rcases Finset.mem_insert.mp ht with heq | htC
        · rcases Finset.mem_insert.mp hf with heq2 | hfC
          · exact Bool.false_ne_true (congrArg Prod.snd heq2)
          · have : u = v := congrArg Prod.fst heq
            subst this; exact h2 hfC
        · rcases Finset.mem_insert.mp hf with heq2 | hfC
          · exact Bool.false_ne_true (congrArg Prod.snd heq2)
          · exact hC u ⟨htC, hfC⟩
      · refine ihr ?_ hr
        intro u ⟨ht, hf⟩
        rcases Finset.mem_insert.mp ht with heq | htC
        · exact Bool.false_ne_true (congrArg Prod.snd heq).symm
        · rcases Finset.mem_insert.mp hf with heq2 | hfC
          · have : u = v := congrArg Prod.fst heq2
            subst this; exact h1 htC
          · exact hC u ⟨htC, hfC⟩

public theorem dtPrunePairs_eval_eq {V α : Type*} [DecidableEq V]
    (C : RevClause V) (T : DecisionTree V α) {D : RevClause V} {a : α}
    (h : (D, a) ∈ dtPrunePairs C T) {x : V → Bool} (hD : evalRevClause x D = false) :
    T.eval x = a := by
  have hfalse_sub : ∀ {E F : RevClause V}, E ⊆ F → evalRevClause x F = false →
      evalRevClause x E = false := by
    intro E F hEF hF
    by_contra hne; simp only [Bool.not_eq_false] at hne
    rcases (evalRevClause_eq_true_iff x E).mp hne with ⟨l, hl, hxl⟩
    have := (evalRevClause_eq_true_iff x F).mpr ⟨l, hEF hl, hxl⟩
    rw [this] at hF; exact Bool.false_ne_true hF.symm
  have hlit_false : ∀ {E : RevClause V} {l : Literal V},
      l ∈ E → evalRevClause x E = false → x l.1 ≠ l.2 := by
    intro E l hl hE heq
    have := (evalRevClause_eq_true_iff x E).mpr ⟨l, hl, heq⟩
    rw [this] at hE; exact Bool.false_ne_true hE.symm
  induction T generalizing C with
  | leaf b =>
    simp only [dtPrunePairs, Multiset.mem_singleton, Prod.mk.injEq] at h
    exact h.2.symm
  | node v l r ihl ihr =>
    have hCsub : C ⊆ D := dtPrunePairs_subset C (DecisionTree.node v l r) h
    have hCfalse : evalRevClause x C = false := hfalse_sub hCsub hD
    dsimp only [dtPrunePairs] at h
    split_ifs at h with h1 h2
    · have hxv : x v = false := by
        have := hlit_false h1 hCfalse
        cases hv : x v <;> simp_all
      rw [DecisionTree.eval_node, hxv]
      exact ihl C h
    · have hxv : x v = true := by
        have := hlit_false h2 hCfalse
        cases hv : x v <;> simp_all
      rw [DecisionTree.eval_node, hxv]
      exact ihr C h
    · rcases Multiset.mem_add.mp h with hl | hr
      · have hsub := dtPrunePairs_subset _ l hl
        have hxv : x v = false := by
          have := hlit_false (hsub (Finset.mem_insert_self (v, true) C)) hD
          cases hv : x v <;> simp_all
        rw [DecisionTree.eval_node, hxv]
        exact ihl _ hl
      · have hsub := dtPrunePairs_subset _ r hr
        have hxv : x v = true := by
          have := hlit_false (hsub (Finset.mem_insert_self (v, false) C)) hD
          cases hv : x v <;> simp_all
        rw [DecisionTree.eval_node, hxv]
        exact ihr _ hr

public theorem dtPrunePairs_width_le {V α : Type*} [DecidableEq V]
    (C : RevClause V) (T : DecisionTree V α) {D : RevClause V} {a : α}
    (h : (D, a) ∈ dtPrunePairs C T) :
    D.card ≤ C.card + T.depth := by
  induction T generalizing C with
  | leaf b =>
    simp only [dtPrunePairs, Multiset.mem_singleton, Prod.mk.injEq] at h
    rw [← h.1]; simp [DecisionTree.depth_leaf]
  | node v l r ihl ihr =>
    dsimp only [dtPrunePairs] at h
    simp only [DecisionTree.depth_node]
    split_ifs at h
    · have := ihl C h; omega
    · have := ihr C h; omega
    · rcases Multiset.mem_add.mp h with hl | hr
      · have h1 := ihl (insert (v, true) C) hl
        have h2 := Finset.card_insert_le (v, true) C
        omega
      · have h1 := ihr (insert (v, false) C) hr
        have h2 := Finset.card_insert_le (v, false) C
        omega

public theorem dtPrunePairs_card_le {V α : Type*} [DecidableEq V]
    (C : RevClause V) (T : DecisionTree V α) :
    (dtPrunePairs C T).card ≤ 2 ^ T.depth := by
  induction T generalizing C with
  | leaf b => simp [dtPrunePairs, DecisionTree.depth_leaf]
  | node v l r ihl ihr =>
    dsimp only [dtPrunePairs]
    simp only [DecisionTree.depth_node]
    have hpowl : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by decide) (le_max_left _ _)
    have hpowr : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    have hpow :
        2 ^ (max l.depth r.depth + 1) =
          2 ^ max l.depth r.depth + 2 ^ max l.depth r.depth := by
      ring
    split_ifs
    · have := ihl C; omega
    · have := ihr C; omega
    · rw [Multiset.card_add]
      have := ihl (insert (v, true) C)
      have := ihr (insert (v, false) C)
      omega

public theorem dtPrunePairs_bind {V α β : Type*} [DecidableEq V]
    (C : RevClause V) (T : DecisionTree V α) (f : α → DecisionTree V β) :
    dtPrunePairs C (T.bind f) = (dtPrunePairs C T).bind fun p => dtPrunePairs p.1 (f p.2) := by
  induction T generalizing C with
  | leaf a => simp [dtPrunePairs, DecisionTree.bind]
  | node v l r ihl ihr =>
    dsimp only [DecisionTree.bind, dtPrunePairs]
    split_ifs
    · exact ihl C
    · exact ihr C
    · rw [Multiset.add_bind, ihl _, ihr _]

public theorem dtPrunePairs_map {V α β : Type*} [DecidableEq V]
    (C : RevClause V) (T : DecisionTree V α) (f : α → β) :
    dtPrunePairs C (T.map f) = (dtPrunePairs C T).map fun p => (p.1, f p.2) := by
  induction T generalizing C with
  | leaf a => simp [dtPrunePairs, DecisionTree.map]
  | node v l r ihl ihr =>
    dsimp only [DecisionTree.map, dtPrunePairs]
    split_ifs
    · exact ihl C
    · exact ihr C
    · rw [Multiset.map_add, ihl _, ihr _]

public theorem multiset_map_sum_le_card_mul {α : Type*} (M : Multiset α) (f : α → ℕ) (B : ℕ)
    (hB : ∀ a ∈ M, f a ≤ B) : (M.map f).sum ≤ M.card * B := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a r ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have ha := hB a (Multiset.mem_cons_self a r)
    have hr := ih (fun b hb => hB b (Multiset.mem_cons_of_mem hb))
    have : (r.card + 1) * B = r.card * B + B := Nat.succ_mul _ _
    omega

private theorem dtPrunePairs_not_mem_pos {V γ : Type*} [DecidableEq V]
    (v : V) (D : RevClause V) (T : DecisionTree V γ)
    (hnt : (v, true) ∉ D) (hnf : (v, false) ∈ D) :
    ∀ p ∈ dtPrunePairs D T, (v, true) ∉ p.1 := by
  induction T generalizing D with
  | leaf _ =>
    intro p hp
    simp only [dtPrunePairs, Multiset.mem_singleton] at hp
    rw [hp]; exact hnt
  | node u l r ihl ihr =>
    intro p hp
    dsimp only [dtPrunePairs] at hp
    split_ifs at hp with hu1 hu2
    · exact ihl D hnt hnf p hp
    · exact ihr D hnt hnf p hp
    · have huv : u ≠ v := fun heq => hu2 (heq ▸ hnf)
      rcases Multiset.mem_add.mp hp with hl | hr
      · exact ihl _ (fun hm => by
          rcases Finset.mem_insert.mp hm with heq | hm
          · exact huv (congrArg Prod.fst heq).symm
          · exact hnt hm) (Finset.mem_insert_of_mem hnf) p hl
      · exact ihr _ (fun hm => by
          rcases Finset.mem_insert.mp hm with heq | hm
          · exact huv (congrArg Prod.fst heq).symm
          · exact hnt hm) (Finset.mem_insert_of_mem hnf) p hr

/-- **Exact commutativity of pruned decision-tree simulation**: simulating `T₁` then `T₂` from any
clause `C` yields the exact same multiset of `(clause, a, b)` triples as simulating `T₂` then
`T₁`. -/
public theorem dtPruneBind_comm {V α β : Type*} [DecidableEq V]
    (C : RevClause V) (T₁ : DecisionTree V α) (T₂ : DecisionTree V β) :
    (dtPrunePairs C T₁).bind (fun p => (dtPrunePairs p.1 T₂).map fun q => (q.1, p.2, q.2)) =
    (dtPrunePairs C T₂).bind (fun q => (dtPrunePairs q.1 T₁).map fun p => (p.1, p.2, q.2)) := by
  suffices ∀ (N : ℕ) (C : RevClause V) (T₁ : DecisionTree V α) (T₂ : DecisionTree V β),
      dtNodeCount T₁ + dtNodeCount T₂ ≤ N →
      (dtPrunePairs C T₁).bind (fun p => (dtPrunePairs p.1 T₂).map fun q => (q.1, p.2, q.2)) =
      (dtPrunePairs C T₂).bind (fun q => (dtPrunePairs q.1 T₁).map fun p => (p.1, p.2, q.2)) by
    exact this (dtNodeCount T₁ + dtNodeCount T₂) C T₁ T₂ le_rfl
  intro N
  induction N with
  | zero =>
    intro C T₁ T₂ hN
    cases T₁ <;> simp [dtNodeCount] at hN
  | succ N ih =>
    intro C T₁ T₂ hN
    cases T₁ with
    | leaf a =>
      simp only [dtPrunePairs, Multiset.singleton_bind]
      have hbind_leaf : ∀ (M : Multiset (RevClause V × β)),
          M.map (fun q => (q.1, a, q.2)) =
          M.bind (fun q =>
            ({(q.1, a)} : Multiset (RevClause V × α)).map fun p => (p.1, p.2, q.2)) := by
        intro M
        induction M using Multiset.induction_on with
        | empty => simp
        | cons q rest ihr =>
          rw [Multiset.map_cons, Multiset.cons_bind, Multiset.map_singleton, Multiset.singleton_add,
            ihr]
      exact hbind_leaf (dtPrunePairs C T₂)
    | node v₁ l₁ r₁ =>
      cases T₂ with
      | leaf b =>
        simp only [dtPrunePairs, Multiset.singleton_bind]
        have hbind_leaf : ∀ (M : Multiset (RevClause V × α)),
            M.bind (fun p =>
              ({(p.1, b)} : Multiset (RevClause V × β)).map fun q => (q.1, p.2, q.2)) =
            M.map (fun p => (p.1, p.2, b)) := by
          intro M
          induction M using Multiset.induction_on with
          | empty => simp
          | cons p rest ihl =>
            rw [Multiset.cons_bind, Multiset.map_singleton, Multiset.singleton_add,
              Multiset.map_cons, ihl]
        exact hbind_leaf (dtPrunePairs C (DecisionTree.node v₁ l₁ r₁))
      | node v₂ l₂ r₂ =>
        simp only [dtNodeCount] at hN
        by_cases h1t : (v₁, true) ∈ C
        · have hst : dtPrunePairs C (DecisionTree.node v₁ l₁ r₁) = dtPrunePairs C l₁ := by
            simp [dtPrunePairs, h1t]
          rw [hst]
          have ih1 := ih C l₁ (DecisionTree.node v₂ l₂ r₂) (by simp [dtNodeCount]; omega)
          rw [ih1]
          symm
          refine Multiset.bind_congr fun q hq => ?_
          have hmem : (v₁, true) ∈ q.1 := dtPrunePairs_subset C _ hq h1t
          simp [dtPrunePairs, hmem]
        · by_cases h1f : (v₁, false) ∈ C
          · have hst : dtPrunePairs C (DecisionTree.node v₁ l₁ r₁) = dtPrunePairs C r₁ := by
              simp [dtPrunePairs, h1t, h1f]
            rw [hst]
            have ih1 := ih C r₁ (DecisionTree.node v₂ l₂ r₂) (by simp [dtNodeCount]; omega)
            rw [ih1]
            symm
            refine Multiset.bind_congr fun q hq => ?_
            have hmem : (v₁, false) ∈ q.1 := dtPrunePairs_subset C _ hq h1f
            have hnt := dtPrunePairs_not_mem_pos v₁ C (DecisionTree.node v₂ l₂ r₂) h1t h1f q hq
            simp [dtPrunePairs, hnt, hmem]
          · by_cases h2t : (v₂, true) ∈ C
            · have hst : dtPrunePairs C (DecisionTree.node v₂ l₂ r₂) = dtPrunePairs C l₂ := by
                simp [dtPrunePairs, h2t]
              rw [hst]
              have ih2 := ih C (DecisionTree.node v₁ l₁ r₁) l₂ (by simp [dtNodeCount]; omega)
              rw [← ih2]
              refine Multiset.bind_congr fun p hp => ?_
              have hmem : (v₂, true) ∈ p.1 := dtPrunePairs_subset C _ hp h2t
              simp [dtPrunePairs, hmem]
            · by_cases h2f : (v₂, false) ∈ C
              · have hst : dtPrunePairs C (DecisionTree.node v₂ l₂ r₂) = dtPrunePairs C r₂ := by
                  simp [dtPrunePairs, h2t, h2f]
                rw [hst]
                have ih2 := ih C (DecisionTree.node v₁ l₁ r₁) r₂ (by simp [dtNodeCount]; omega)
                rw [← ih2]
                refine Multiset.bind_congr fun p hp => ?_
                have hmem : (v₂, false) ∈ p.1 := dtPrunePairs_subset C _ hp h2f
                have hnt := dtPrunePairs_not_mem_pos v₂ C (DecisionTree.node v₁ l₁ r₁) h2t h2f p hp
                simp [dtPrunePairs, hnt, hmem]
              · have hstep1 : dtPrunePairs C (DecisionTree.node v₁ l₁ r₁) =
                    dtPrunePairs (insert (v₁, true) C) l₁ +
                    dtPrunePairs (insert (v₁, false) C) r₁ := by
                  simp [dtPrunePairs, h1t, h1f]
                have hstep2 : dtPrunePairs C (DecisionTree.node v₂ l₂ r₂) =
                    dtPrunePairs (insert (v₂, true) C) l₂ +
                    dtPrunePairs (insert (v₂, false) C) r₂ := by
                  simp [dtPrunePairs, h2t, h2f]
                rw [hstep1, hstep2, Multiset.add_bind, Multiset.add_bind]
                rw [ih (insert (v₁, true) C) l₁ (DecisionTree.node v₂ l₂ r₂)
                  (by simp [dtNodeCount]; omega)]
                rw [ih (insert (v₁, false) C) r₁ (DecisionTree.node v₂ l₂ r₂)
                  (by simp [dtNodeCount]; omega)]
                rw [← ih (insert (v₂, true) C) (DecisionTree.node v₁ l₁ r₁) l₂
                  (by simp [dtNodeCount]; omega)]
                rw [← ih (insert (v₂, false) C) (DecisionTree.node v₁ l₁ r₁) r₂
                  (by simp [dtNodeCount]; omega)]
                by_cases hv : v₁ = v₂
                · subst hv
                  have hnt_f : (v₁, true) ∉ insert (v₁, false) C := by simp [h1t]
                  have h1 : dtPrunePairs (insert (v₁, true) C) (DecisionTree.node v₁ l₂ r₂) =
                      dtPrunePairs (insert (v₁, true) C) l₂ := by simp [dtPrunePairs]
                  have h2 : dtPrunePairs (insert (v₁, false) C) (DecisionTree.node v₁ l₂ r₂) =
                      dtPrunePairs (insert (v₁, false) C) r₂ := by simp [dtPrunePairs, hnt_f]
                  have h3 : dtPrunePairs (insert (v₁, true) C) (DecisionTree.node v₁ l₁ r₁) =
                      dtPrunePairs (insert (v₁, true) C) l₁ := by simp [dtPrunePairs]
                  have h4 : dtPrunePairs (insert (v₁, false) C) (DecisionTree.node v₁ l₁ r₁) =
                      dtPrunePairs (insert (v₁, false) C) r₁ := by simp [dtPrunePairs, hnt_f]
                  rw [h1, h2, h3, h4]
                  rw [← ih (insert (v₁, true) C) l₁ l₂ (by omega)]
                  rw [← ih (insert (v₁, false) C) r₁ r₂ (by omega)]
                · have hne12 : ∀ b₁ b₂ : Bool, (v₂, b₂) ∉ insert (v₁, b₁) C := by
                    intro b₁ b₂ hm
                    rcases Finset.mem_insert.mp hm with heq | hm
                    · exact hv (congrArg Prod.fst heq).symm
                    · cases b₂
                      · exact h2f hm
                      · exact h2t hm
                  have hne21 : ∀ b₁ b₂ : Bool, (v₁, b₁) ∉ insert (v₂, b₂) C := by
                    intro b₁ b₂ hm
                    rcases Finset.mem_insert.mp hm with heq | hm
                    · exact hv (congrArg Prod.fst heq)
                    · cases b₁
                      · exact h1f hm
                      · exact h1t hm
                  have hswap : ∀ b₁ b₂ : Bool,
                      insert (v₂, b₂) (insert (v₁, b₁) C) =
                        insert (v₁, b₁) (insert (v₂, b₂) C) :=
                    fun b₁ b₂ => Finset.insert_comm _ _ _
                  simp only [dtPrunePairs, hne12, hne21, ↓reduceIte, Multiset.add_bind]
                  rw [hswap true true, hswap true false, hswap false true, hswap false false]
                  rw [← ih (insert (v₁, true) (insert (v₂, true) C)) l₁ l₂ (by omega)]
                  rw [← ih (insert (v₁, true) (insert (v₂, false) C)) l₁ r₂ (by omega)]
                  rw [← ih (insert (v₁, false) (insert (v₂, true) C)) r₁ l₂ (by omega)]
                  rw [← ih (insert (v₁, false) (insert (v₂, false) C)) r₁ r₂ (by omega)]
                  abel

/-! ## Lemma 11 (`lem:dt-weakening`, `main.tex:1544-1556`): decision-tree weakening in `RevRes` -/

/-- **Lemma 11 (`lem:dt-weakening`, pruned form)**: starting from `{C}`, reversible weakening
simulates `T` to produce `(dtPrunePairs C T).map Prod.fst` in width `≤ C.card + T.depth`,
`≤ 2 ^ T.depth` configurations, and max cardinality `≤ 2 ^ T.depth`. -/
public theorem lemma_dt_weakening_prune {V α : Type*} [DecidableEq V]
    (C : RevClause V) (T : DecisionTree V α) :
    ∃ π : RevResDeriv V,
      π.start = {C} ∧
      π.finish = (dtPrunePairs C T).map Prod.fst ∧
      π.width ≤ C.card + T.depth ∧
      π.configs.length ≤ 2 ^ T.depth ∧
      (∀ M ∈ π.configs, M.card ≤ 2 ^ T.depth) := by
  induction T generalizing C with
  | leaf a =>
    refine ⟨RevResDeriv.refl {C}, rfl,
      by simp [RevResDeriv.refl_finish, dtPrunePairs], ?_,
      by simp [RevResDeriv.refl_configs, DecisionTree.depth_leaf], ?_⟩
    · rw [RevResDeriv.width_le_iff]; simp [RevResDeriv.refl_configs, DecisionTree.depth_leaf]
    · intro M hM; simp only [RevResDeriv.refl_configs, List.mem_singleton] at hM; subst hM; simp
  | node v l r ihl ihr =>
    have hpowl : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by decide) (le_max_left _ _)
    have hpowr : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    have hpow :
        2 ^ (max l.depth r.depth + 1) =
          2 ^ max l.depth r.depth + 2 ^ max l.depth r.depth := by
      ring
    have hpow1 : 1 ≤ 2 ^ max l.depth r.depth := Nat.one_le_pow _ _ (by decide)
    by_cases h1 : (v, true) ∈ C
    · obtain ⟨π, hs, hf, hw, hl, hc⟩ := ihl C
      refine ⟨π, hs, by simpa [dtPrunePairs, h1] using hf, ?_, ?_, ?_⟩
      · simp only [DecisionTree.depth_node]; omega
      · simp only [DecisionTree.depth_node]; omega
      · intro M hM; have := hc M hM; simp only [DecisionTree.depth_node]; omega
    · by_cases h2 : (v, false) ∈ C
      · obtain ⟨π, hs, hf, hw, hl, hc⟩ := ihr C
        refine ⟨π, hs, by simpa [dtPrunePairs, h1, h2] using hf, ?_, ?_, ?_⟩
        · simp only [DecisionTree.depth_node]; omega
        · simp only [DecisionTree.depth_node]; omega
        · intro M hM; have := hc M hM; simp only [DecisionTree.depth_node]; omega
      · have hstep0 : RevResStep V {C}
            (insert (v, true) C ::ₘ insert (v, false) C ::ₘ 0) :=
          RevResStep.weaken 0 C v h1 h2
        obtain ⟨π0, hs0, hf0, hw0, hl0, hc0⟩ := ihl (insert (v, true) C)
        obtain ⟨π1, hs1, hf1, hw1, hl1, hc1⟩ := ihr (insert (v, false) C)
        have hci : ∀ b : Bool, (insert (v, b) C).card ≤ C.card + 1 := fun b =>
          Finset.card_insert_le _ _
        let πA := RevResDeriv.single hstep0
        let πB := π0.addRight {insert (v, false) C}
        let πC := π1.addRight π0.finish
        have hAB : πA.finish = πB.start := by
          rw [RevResDeriv.start_addRight, hs0]
          simp [πA, RevResDeriv.single_finish]
        have hBC : (πA.trans πB hAB).finish = πC.start := by
          rw [RevResDeriv.finish_trans, RevResDeriv.finish_addRight, RevResDeriv.start_addRight,
            hs1, add_comm]
        let π := (πA.trans πB hAB).trans πC hBC
        refine ⟨π, ?_, ?_, ?_, ?_, ?_⟩
        · rw [RevResDeriv.start_trans, RevResDeriv.start_trans]; rfl
        · rw [RevResDeriv.finish_trans, RevResDeriv.finish_addRight, hf0, hf1, add_comm]
          simp [dtPrunePairs, h1, h2]
        · simp only [DecisionTree.depth_node]
          refine le_trans (RevResDeriv.width_trans_le _ _ _) (max_le ?_ ?_)
          · refine le_trans (RevResDeriv.width_trans_le _ _ _) (max_le ?_ ?_)
            · rw [RevResDeriv.width_le_iff]
              intro M hM D hD
              simp only [πA, RevResDeriv.single_configs, List.mem_cons, List.not_mem_nil,
                or_false] at hM
              rcases hM with rfl | rfl
              · simp only [Multiset.mem_singleton] at hD; subst hD; omega
              · rcases Multiset.mem_cons.mp hD with rfl | hD
                · have := hci true; omega
                · rcases Multiset.mem_cons.mp hD with rfl | hD
                  · have := hci false; omega
                  · simp at hD
            · refine RevResDeriv.width_addRight_le π0 _ _ (by have := hci true; omega) ?_
              intro D hD; simp only [Multiset.mem_singleton] at hD; subst hD
              have := hci false; omega
          · refine RevResDeriv.width_addRight_le π1 _ _ (by have := hci false; omega) ?_
            intro D hD
            have := π0.card_le_width (List.getLast_mem π0.nonempty) hD
            have := hci true; omega
        · rw [RevResDeriv.length_trans, RevResDeriv.length_trans]
          have hlA : πA.configs.length = 2 := rfl
          have hlB : πB.configs.length = π0.configs.length := List.length_map _
          have hlC : πC.configs.length = π1.configs.length := List.length_map _
          have hp0 : 1 ≤ π0.configs.length := List.length_pos_iff.mpr π0.nonempty
          have hp1 : 1 ≤ π1.configs.length := List.length_pos_iff.mpr π1.nonempty
          simp only [DecisionTree.depth_node]
          omega
        · intro M hM
          simp only [DecisionTree.depth_node]
          rcases List.mem_append.mp hM with hAB' | hC'
          · rcases List.mem_append.mp hAB' with hA' | hB'
            · simp only [πA, RevResDeriv.single_configs, List.mem_cons, List.not_mem_nil,
              or_false] at hA'
              rcases hA' with rfl | rfl <;> simp <;> omega
            · rcases List.mem_map.mp (List.mem_of_mem_tail hB') with ⟨M₀, hM₀, rfl⟩
              have := hc0 M₀ hM₀
              simp only [Multiset.card_add, Multiset.card_singleton]; omega
          · rcases List.mem_map.mp (List.mem_of_mem_tail hC') with ⟨M₀, hM₀, rfl⟩
            have := hc1 M₀ hM₀
            have := hc0 π0.finish (List.getLast_mem π0.nonempty)
            rw [Multiset.card_add]; omega

/-- **Lemma 11 (`lem:dt-weakening`, reverse direction)**: reversible resolution along a decision
tree `T` derives `{C}` from `(dtPrunePairs C T).map Prod.fst` with the same width and size
bounds. -/
public theorem lemma_dt_resolution_prune {V α : Type*} [DecidableEq V]
    (C : RevClause V) (T : DecisionTree V α) :
    ∃ π : RevResDeriv V,
      π.start = (dtPrunePairs C T).map Prod.fst ∧
      π.finish = {C} ∧
      π.width ≤ C.card + T.depth ∧
      π.configs.length ≤ 2 ^ T.depth ∧
      (∀ M ∈ π.configs, M.card ≤ 2 ^ T.depth) := by
  obtain ⟨π, hs, hf, hw, hl, hc⟩ := lemma_dt_weakening_prune C T
  refine ⟨π.symm, (RevResDeriv.start_symm π).trans hf, (RevResDeriv.finish_symm π).trans hs,
    (RevResDeriv.width_symm π).le.trans hw, by simpa [RevResDeriv.symm_configs] using hl, ?_⟩
  intro M hM
  exact hc M (List.mem_reverse.mp hM)

/-- **Lemma 11 (`lem:dt-weakening`, disjoint-variables form, `main.tex:1544-1556`)**: when `T`
queries no variable appearing in `C`, `(dtPrunePairs C T).map Prod.fst` equals the exact multiset
of `{C ∪ C_P : P ∈ 𝒫(T)}`. -/
public theorem lemma_dt_weakening {V α : Type*} [DecidableEq V]
    (C : RevClause V) (T : DecisionTree V α)
    (hdisj : ∀ p ∈ dtLeaves T, ∀ l ∈ p.1, (l.1, true) ∉ C ∧ (l.1, false) ∉ C)
    (hnd : ∀ p ∈ dtLeaves T, (p.1.map Prod.fst).Nodup) :
    ∃ π : RevResDeriv V,
      π.start = {C} ∧
      π.finish =
        ((dtLeaves T).map fun p => C ∪ (p.1.map Std.Sat.Literal.negate).toFinset :
          Multiset (RevClause V)) ∧
      π.width ≤ C.card + T.depth ∧
      π.configs.length ≤ 2 ^ T.depth ∧
      (∀ M ∈ π.configs, M.card ≤ 2 ^ T.depth) := by
  have heq : (dtPrunePairs C T).map Prod.fst =
      ((dtLeaves T).map fun p => C ∪ (p.1.map Std.Sat.Literal.negate).toFinset :
        Multiset (RevClause V)) := by
    induction T generalizing C with
    | leaf a => simp [dtPrunePairs, dtLeaves_leaf]
    | node v l r ihl ihr =>
      have hne_leaves : ∀ (T : DecisionTree V α), dtLeaves T ≠ [] := by
        intro T; induction T with
        | leaf _ => simp [dtLeaves_leaf]
        | node _ l' _ ihl' _ =>
          simp only [dtLeaves_node, ne_eq, List.append_eq_nil_iff, List.map_eq_nil_iff]
          intro h; exact ihl' h.1
      have hdisj_v : (v, true) ∉ C ∧ (v, false) ∉ C := by
        rcases List.exists_mem_of_ne_nil (dtLeaves l) (hne_leaves l) with ⟨p0, hp0⟩
        exact hdisj ((v, false) :: p0.1, p0.2)
          (List.mem_append_left _ (List.mem_map.mpr ⟨p0, hp0, rfl⟩))
          (v, false) List.mem_cons_self
      simp only [dtPrunePairs, hdisj_v.1, hdisj_v.2, ↓reduceIte, Multiset.map_add]
      have hdl : ∀ p ∈ dtLeaves l, ∀ lit ∈ p.1,
          (lit.1, true) ∉ insert (v, true) C ∧ (lit.1, false) ∉ insert (v, true) C := by
        intro p hp lit hlit
        have hp_in : ((v, false) :: p.1, p.2) ∈ dtLeaves (DecisionTree.node v l r) :=
          List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
        have hndp := hnd _ hp_in
        simp only [List.map_cons, List.nodup_cons, List.mem_map] at hndp
        have hne : lit.1 ≠ v := fun h => hndp.1 ⟨lit, hlit, h⟩
        have h0 := hdisj _ hp_in lit (List.mem_cons_of_mem _ hlit)
        exact ⟨fun hm => by
            rcases Finset.mem_insert.mp hm with heq | hC
            · exact hne (congrArg Prod.fst heq)
            · exact h0.1 hC,
          fun hm => by
            rcases Finset.mem_insert.mp hm with heq | hC
            · exact hne (congrArg Prod.fst heq)
            · exact h0.2 hC⟩
      have hdr : ∀ p ∈ dtLeaves r, ∀ lit ∈ p.1,
          (lit.1, true) ∉ insert (v, false) C ∧ (lit.1, false) ∉ insert (v, false) C := by
        intro p hp lit hlit
        have hp_in : ((v, true) :: p.1, p.2) ∈ dtLeaves (DecisionTree.node v l r) :=
          List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
        have hndp := hnd _ hp_in
        simp only [List.map_cons, List.nodup_cons, List.mem_map] at hndp
        have hne : lit.1 ≠ v := fun h => hndp.1 ⟨lit, hlit, h⟩
        have h0 := hdisj _ hp_in lit (List.mem_cons_of_mem _ hlit)
        exact ⟨fun hm => by
            rcases Finset.mem_insert.mp hm with heq | hC
            · exact hne (congrArg Prod.fst heq)
            · exact h0.1 hC,
          fun hm => by
            rcases Finset.mem_insert.mp hm with heq | hC
            · exact hne (congrArg Prod.fst heq)
            · exact h0.2 hC⟩
      have hndl : ∀ p ∈ dtLeaves l, (p.1.map Prod.fst).Nodup := fun p hp => by
        have hp_in : ((v, false) :: p.1, p.2) ∈ dtLeaves (DecisionTree.node v l r) :=
          List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
        exact (List.nodup_cons.mp (hnd _ hp_in)).2
      have hndr : ∀ p ∈ dtLeaves r, (p.1.map Prod.fst).Nodup := fun p hp => by
        have hp_in : ((v, true) :: p.1, p.2) ∈ dtLeaves (DecisionTree.node v l r) :=
          List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
        exact (List.nodup_cons.mp (hnd _ hp_in)).2
      rw [ihl (insert (v, true) C) hdl hndl, ihr (insert (v, false) C) hdr hndr]
      simp only [dtLeaves_node, List.map_append, List.map_map]
      rw [Multiset.coe_add]
      congr 2
      · refine List.map_congr_left fun p _ => ?_
        ext x; simp only [Function.comp_apply, List.map_cons, List.toFinset_cons,
          Std.Sat.Literal.negate, Bool.not_false, Finset.mem_union, Finset.mem_insert]; tauto
      · refine List.map_congr_left fun p _ => ?_
        ext x; simp only [Function.comp_apply, List.map_cons, List.toFinset_cons,
          Std.Sat.Literal.negate, Bool.not_true, Finset.mem_union, Finset.mem_insert]; tauto
  obtain ⟨π, hs, hf, hw, hl, hc⟩ := lemma_dt_weakening_prune C T
  exact ⟨π, hs, hf.trans heq, hw, hl, hc⟩

/-! ## Weakening axioms to clauses and lifting multiset derivations -/

/-- If `D` is non-tautological and every assignment falsifying `D` falsifies `c`, then
`c.toFinset ⊆ D`. -/
public theorem subset_of_nonTaut_imp_false {V : Type*} [DecidableEq V]
    {D : RevClause V} (hD : D.IsNonTaut) {c : Clause V}
    (himp : ∀ x : V → Bool, evalRevClause x D = false → c.eval x = false) :
    c.toFinset ⊆ D := by
  intro l hl
  by_contra hnot
  rcases l with ⟨v, b⟩
  let x : V → Bool := fun u =>
    if u = v then b
    else if (u, true) ∈ D then false else true
  have hDf : evalRevClause x D = false := by
    by_contra hne; simp only [Bool.not_eq_false] at hne
    rcases (evalRevClause_eq_true_iff x D).mp hne with ⟨⟨u, bu⟩, huD, hxu⟩
    by_cases huv : u = v
    · subst huv
      have hb : bu = b := by simpa [x] using hxu.symm
      subst hb; exact hnot huD
    · dsimp only [x] at hxu
      simp only [huv, ↓reduceIte] at hxu
      split_ifs at hxu with hut
      · cases bu
        · exact hD u ⟨hut, huD⟩
        · exact Bool.false_ne_true hxu
      · cases bu
        · exact Bool.false_ne_true hxu.symm
        · exact hut huD
  have hcf := himp x hDf
  have hct : c.eval x = true :=
    (Clause.eval_eq_true_iff x c).mpr ⟨(v, b), List.mem_toFinset.mp hl, by simp [x]⟩
  rw [hcf] at hct
  exact Bool.false_ne_true hct

/-- Derive a non-tautological weakening `D` of `C` from `{C}` in `RevRes` (producing `D` plus
extra clauses that are ALL weakenings of `C`), in width `≤ D.card` and `≤ D.card + 1` steps. -/
public theorem revRes_weaken_subset {V : Type*} [DecidableEq V]
    {C D : RevClause V} (hsub : C ⊆ D) (hD : D.IsNonTaut) :
    ∃ (π : RevResDeriv V) (extra : Multiset (RevClause V)),
      π.start = {C} ∧
      π.finish = D ::ₘ extra ∧
      (∀ E ∈ extra, C ⊆ E ∧ E.card ≤ D.card) ∧
      π.width ≤ D.card ∧
      π.configs.length ≤ D.card + 1 ∧
      (∀ M ∈ π.configs, M.card ≤ D.card + 1) := by
  suffices ∀ (k : ℕ) (C : RevClause V), C ⊆ D → (D \ C).card = k →
      ∃ (π : RevResDeriv V) (extra : Multiset (RevClause V)),
        π.start = {C} ∧
        π.finish = D ::ₘ extra ∧
        (∀ E ∈ extra, C ⊆ E ∧ E.card ≤ D.card) ∧
        π.width ≤ D.card ∧
        π.configs.length ≤ k + 1 ∧
        (∀ M ∈ π.configs, M.card ≤ k + 1) by
    obtain ⟨π, extra, hs, hf, hex, hw, hl, hc⟩ := this (D \ C).card C hsub rfl
    have hkle : (D \ C).card ≤ D.card := Finset.card_le_card Finset.sdiff_subset
    exact ⟨π, extra, hs, hf, hex, hw, by omega, fun M hM => le_trans (hc M hM) (by omega)⟩
  intro k
  induction k with
  | zero =>
    intro C hsub hk
    have hEq : C = D := Finset.Subset.antisymm hsub
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hk))
    subst hEq
    refine ⟨RevResDeriv.refl {C}, 0, rfl, rfl, by simp, ?_, by simp [RevResDeriv.refl_configs], ?_⟩
    · rw [RevResDeriv.width_le_iff]; simp [RevResDeriv.refl_configs]
    · intro M hM; simp only [RevResDeriv.refl_configs, List.mem_singleton] at hM; subst hM; simp
  | succ k ih =>
    intro C hsub hk
    have hne : (D \ C).Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨l, hl⟩
    rcases Finset.mem_sdiff.mp hl with ⟨hlD, hlnotC⟩
    have hnot_neg : l.negate ∉ C := fun hneg => by
      rcases l with ⟨v, b⟩
      cases b
      · exact hD v ⟨hsub hneg, hlD⟩
      · exact hD v ⟨hlD, hsub hneg⟩
    have hp : (l.1, true) ∉ C := by rcases l with ⟨v, b⟩; cases b <;> assumption
    have hn : (l.1, false) ∉ C := by rcases l with ⟨v, b⟩; cases b <;> assumption
    have hstep : RevResStep V {C} (insert l C ::ₘ insert l.negate C ::ₘ 0) := by
      have hbase := RevResStep.weaken (0 : Multiset (RevClause V)) C l.1 hp hn
      rcases l with ⟨v, b⟩
      cases b
      · rw [Std.Sat.Literal.negate, Bool.not_false, Multiset.cons_swap]; exact hbase
      · rw [Std.Sat.Literal.negate, Bool.not_true]; exact hbase
    have hsub' : insert l C ⊆ D := Finset.insert_subset_iff.mpr ⟨hlD, hsub⟩
    have hk' : (D \ insert l C).card = k := by
      have heq : D \ insert l C = (D \ C).erase l := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
      rw [heq, Finset.card_erase_of_mem hl, hk]; simp
    obtain ⟨π1, ex1, hs1, hf1, hex1, hw1, hl1, hc1⟩ := ih (insert l C) hsub' hk'
    let πA := RevResDeriv.single hstep
    let πB := π1.addRight {insert l.negate C}
    have hlink : πA.finish = πB.start := by
      rw [RevResDeriv.start_addRight, hs1]; simp [πA, RevResDeriv.single_finish]
    have hcard_ins : (insert l.negate C).card ≤ D.card := by
      have h1 : (insert l C).card ≤ D.card := Finset.card_le_card hsub'
      rw [Finset.card_insert_of_notMem hlnotC] at h1
      rw [Finset.card_insert_of_notMem hnot_neg]
      exact h1
    refine ⟨πA.trans πB hlink, insert l.negate C ::ₘ ex1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [RevResDeriv.start_trans]; rfl
    · rw [RevResDeriv.finish_trans, RevResDeriv.finish_addRight, hf1]
      simp only [← Multiset.singleton_add]; abel
    · intro E hE
      rcases Multiset.mem_cons.mp hE with rfl | hE1
      · exact ⟨Finset.subset_insert _ C, hcard_ins⟩
      · exact ⟨(Finset.subset_insert _ C).trans (hex1 E hE1).1, (hex1 E hE1).2⟩
    · refine le_trans (RevResDeriv.width_trans_le _ _ _) (max_le ?_ ?_)
      · rw [RevResDeriv.width_le_iff]
        intro M hM E hE
        simp only [πA, RevResDeriv.single_configs, List.mem_cons, List.not_mem_nil, or_false] at hM
        rcases hM with rfl | rfl
        · simp only [Multiset.mem_singleton] at hE; subst hE; exact Finset.card_le_card hsub
        · rcases Multiset.mem_cons.mp hE with rfl | hE
          · exact Finset.card_le_card hsub'
          · rcases Multiset.mem_cons.mp hE with rfl | hE
            · exact hcard_ins
            · simp at hE
      · refine RevResDeriv.width_addRight_le π1 _ D.card hw1 ?_
        intro E hE; simp only [Multiset.mem_singleton] at hE; subst hE; exact hcard_ins
    · rw [RevResDeriv.length_trans]
      have hlA : πA.configs.length = 2 := rfl
      have hlB : πB.configs.length = π1.configs.length := List.length_map _
      have hp1 : 1 ≤ π1.configs.length := List.length_pos_iff.mpr π1.nonempty
      omega
    · intro M hM
      rcases List.mem_append.mp hM with hA | hB
      · simp only [πA, RevResDeriv.single_configs, List.mem_cons, List.not_mem_nil, or_false] at hA
        rcases hA with rfl | rfl <;> simp
      · rcases List.mem_map.mp (List.mem_of_mem_tail hB) with ⟨M₀, hM₀, rfl⟩
        have := hc1 M₀ hM₀
        simp only [Multiset.card_add, Multiset.card_singleton]; omega

private theorem mem_list_map_sum_multiset {α β : Type*} (xs : List α)
    (f : α → Multiset β) (E : β) (hE : E ∈ (xs.map f).sum) :
    ∃ a ∈ xs, E ∈ f a := by
  induction xs with
  | nil => simp at hE
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, Multiset.mem_add] at hE
    rcases hE with h | h
    · exact ⟨a, List.mem_cons_self, h⟩
    · rcases ih h with ⟨b, hb, hEb⟩; exact ⟨b, List.mem_cons_of_mem a hb, hEb⟩

/-- Given a multiset `W` of non-tautological weakenings of clauses from `φ` (each of width `≤ d`),
derive `W + extra` from a multiset `init` of exact clauses of `φ`, where every clause in `extra`
is also a weakening of a clause of `φ`, with width `≤ d` and controlled steps/card. -/
public theorem revRes_from_axioms_to_weakenings {V : Type*} [DecidableEq V] {φ : CNF V}
    (W : Multiset (RevClause V)) (d : ℕ)
    (hW_nt : ∀ D ∈ W, D.IsNonTaut)
    (hW_w : ∀ D ∈ W, D.card ≤ d)
    (hW_ax : ∀ D ∈ W, ∃ c ∈ φ, c.toFinset ⊆ D) :
    ∃ (init extra : Multiset (RevClause V)) (π : RevResDeriv V),
      (∀ C ∈ init, ∃ c ∈ φ, c.toFinset = C) ∧
      (∀ E ∈ extra, ∃ c ∈ φ, c.toFinset ⊆ E) ∧
      π.start = init ∧
      π.finish = W + extra ∧
      π.width ≤ d ∧
      π.configs.length ≤ 1 + W.card * (d + 1) ∧
      (∀ M ∈ π.configs, M.card ≤ (W.card + 1) * (d + 1)) ∧
      extra.card ≤ W.card * (d + 1) := by
  classical
  let L := W.toList
  have hL : (L : Multiset (RevClause V)) = W := Multiset.coe_toList W
  have hpick : ∀ D : RevClause V, D ∈ W → ∃ c ∈ φ, c.toFinset ⊆ D := hW_ax
  let src (D : RevClause V) : Multiset (RevClause V) :=
    if h : D ∈ W then {(Classical.choose (hpick D h)).toFinset} else 0
  have hstep_each : ∀ D ∈ L,
      ∃ (ex : Multiset (RevClause V)) (π : RevResDeriv V),
        π.start = src D ∧
        π.finish = D ::ₘ ex ∧
        (∀ E ∈ ex, ∃ c ∈ φ, c.toFinset ⊆ E) ∧
        (∀ E ∈ ex, E.card ≤ d) ∧
        ex.card ≤ d + 1 ∧
        π.width ≤ d ∧
        π.configs.length ≤ d + 1 ∧
        (∀ M ∈ π.configs, M.card ≤ d + 1) := by
    intro D hDL
    have hDW : D ∈ W := Multiset.mem_toList.mp hDL
    have hspec := Classical.choose_spec (hpick D hDW)
    obtain ⟨π, ex, hs, hf, hex, hw, hl, hc⟩ := revRes_weaken_subset hspec.2 (hW_nt D hDW)
    have hDw := hW_w D hDW
    have hex_card : ex.card ≤ d + 1 := by
      have hfin := hc π.finish (List.getLast_mem π.nonempty)
      rw [hf, Multiset.card_cons] at hfin; omega
    refine ⟨ex, π, by simp [src, hDW, hs], hf,
      fun E hE => ⟨Classical.choose (hpick D hDW), hspec.1, (hex E hE).1⟩,
      fun E hE => le_trans (hex E hE).2 hDw, hex_card,
      le_trans hw hDw, le_trans hl (by omega), fun M hM => le_trans (hc M hM) (by omega)⟩
  let dstEx (D : RevClause V) : Multiset (RevClause V) :=
    if h : D ∈ L then Classical.choose (hstep_each D h) else 0
  let dst (D : RevClause V) : Multiset (RevClause V) := D ::ₘ dstEx D
  obtain ⟨π, hs, hf, hw, hl, hc⟩ := RevResDeriv.exists_flatMap_list L src dst d (d + 1) (d + 1)
    (fun D hD => by
      have hsp := Classical.choose_spec (hstep_each D hD)
      rcases hsp with ⟨πD, h1, h2, _, _, _, h6, h7, h8⟩
      exact ⟨πD, h1, by simpa [dst, dstEx, hD] using h2, h6, h7, h8⟩)
    (fun D hD C hC => by
      have hDW : D ∈ W := Multiset.mem_toList.mp hD
      simp only [src, hDW, ↓reduceDIte, Multiset.mem_singleton] at hC
      subst hC
      exact le_trans (Finset.card_le_card (Classical.choose_spec (hpick D hDW)).2) (hW_w D hDW))
    (fun D hD C hC => by
      have hDW : D ∈ W := Multiset.mem_toList.mp hD
      rcases Multiset.mem_cons.mp hC with hCD | hEx
      · rw [hCD]; exact hW_w D hDW
      · simp only [dstEx, hD, ↓reduceDIte] at hEx
        rcases Classical.choose_spec (hstep_each D hD) with ⟨_, _, _, _, h4, _, _, _, _⟩
        exact h4 C hEx)
    (fun D hD => by
      have hDW : D ∈ W := Multiset.mem_toList.mp hD
      simp [src, hDW])
    (fun D hD => by
      rcases Classical.choose_spec (hstep_each D hD) with ⟨πD, _, hfinD, _, _, _, _, _, hcD⟩
      have h1 := hcD πD.finish (List.getLast_mem πD.nonempty)
      have hdst_eq : dst D = πD.finish := by simpa [dst, dstEx, hD] using hfinD.symm
      rw [hdst_eq]; exact h1)
  have hdst_split : (L.map dst).sum = W + (L.map dstEx).sum := by
    rw [← hL]
    have hgen : ∀ xs : List (RevClause V),
        (xs.map fun D => D ::ₘ dstEx D).sum =
          (xs : Multiset (RevClause V)) + (xs.map dstEx).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        change (a ::ₘ dstEx a) + _ = (a ::ₘ (tl : Multiset (RevClause V))) + _
        simp only [← Multiset.singleton_add]; abel
    exact hgen L
  have hcard_ex : (L.map dstEx).sum.card ≤ W.card * (d + 1) := by
    have hlenL : L.length = W.card := Multiset.length_toList W
    rw [← hlenL]
    have hgen : ∀ xs : List (RevClause V), (∀ D ∈ xs, (dstEx D).card ≤ d + 1) →
        (xs.map dstEx).sum.card ≤ xs.length * (d + 1) := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, Multiset.card_add, List.length_cons]
        have h1 := hxs a List.mem_cons_self
        have h2 := ih (fun b hb => hxs b (List.mem_cons_of_mem a hb))
        have : (tl.length + 1) * (d + 1) = tl.length * (d + 1) + (d + 1) := Nat.succ_mul _ _
        omega
    refine hgen L fun D hD => ?_
    simp only [dstEx, hD, ↓reduceDIte]
    rcases Classical.choose_spec (hstep_each D hD) with ⟨_, _, _, _, _, h5, _, _, _⟩
    exact h5
  refine ⟨(L.map src).sum, (L.map dstEx).sum, π, ?_, ?_, hs, hf.trans hdst_split, hw,
    by simpa [L, Multiset.length_toList] using hl,
    by simpa [L, Multiset.length_toList] using hc, hcard_ex⟩
  · intro C hC
    rcases mem_list_map_sum_multiset L src C hC with ⟨D, hDL, hCD⟩
    have hDW : D ∈ W := Multiset.mem_toList.mp hDL
    simp only [src, hDW, ↓reduceDIte, Multiset.mem_singleton] at hCD
    subst hCD
    exact ⟨Classical.choose (hpick D hDW), (Classical.choose_spec (hpick D hDW)).1, rfl⟩
  · intro E hE
    rcases mem_list_map_sum_multiset L dstEx E hE with ⟨D, hDL, hED⟩
    simp only [dstEx, hDL, ↓reduceDIte] at hED
    rcases Classical.choose_spec (hstep_each D hDL) with ⟨_, _, _, h3, _, _, _, _, _⟩
    exact h3 E hED

/-- Compose a multiset of labeled clauses `M` with a family `T : α → DecisionTree V β` via
`dtPrunePairs`, deriving `(M.bind ...).map Prod.fst` from `M.map Prod.fst` in `RevRes`. -/
public theorem revRes_expand_multiset {V α β : Type*} [DecidableEq V]
    (M : Multiset (RevClause V × α)) (T : α → DecisionTree V β)
    (d₀ dT : ℕ)
    (hM_w : ∀ p ∈ M, p.1.card ≤ d₀)
    (hT_d : ∀ p ∈ M, (T p.2).depth ≤ dT) :
    ∃ π : RevResDeriv V,
      π.start = M.map Prod.fst ∧
      π.finish = (M.bind fun p => dtPrunePairs p.1 (T p.2)).map Prod.fst ∧
      π.width ≤ d₀ + dT ∧
      π.configs.length ≤ 1 + M.card * 2 ^ dT ∧
      (∀ K ∈ π.configs, K.card ≤ (M.card + 1) * 2 ^ dT) := by
  let L := M.toList
  have hL : (L : Multiset (RevClause V × α)) = M := Multiset.coe_toList M
  let src (p : RevClause V × α) : Multiset (RevClause V) := {p.1}
  let dst (p : RevClause V × α) : Multiset (RevClause V) :=
    (dtPrunePairs p.1 (T p.2)).map Prod.fst
  obtain ⟨π, hs, hf, hw, hl, hc⟩ :=
    RevResDeriv.exists_flatMap_list L src dst (d₀ + dT) (2 ^ dT) (2 ^ dT)
    (fun p hp => by
      have hpM : p ∈ M := Multiset.mem_toList.mp hp
      obtain ⟨πp, hsp, hfp, hwp, hlp, hcp⟩ := lemma_dt_weakening_prune p.1 (T p.2)
      have hdp := hT_d p hpM
      have hwp0 := hM_w p hpM
      have hpow : 2 ^ (T p.2).depth ≤ 2 ^ dT := Nat.pow_le_pow_right (by decide) hdp
      exact ⟨πp, hsp, hfp, by omega, le_trans hlp hpow, fun K hK => le_trans (hcp K hK) hpow⟩)
    (fun p hp C hC => by
      simp only [src, Multiset.mem_singleton] at hC; subst hC
      have := hM_w p (Multiset.mem_toList.mp hp); omega)
    (fun p hp C hC => by
      have hpM := Multiset.mem_toList.mp hp
      rcases Multiset.mem_map.mp hC with ⟨⟨D, b⟩, hD, rfl⟩
      have h1 := dtPrunePairs_width_le p.1 (T p.2) hD
      have h2 := hM_w p hpM; have h3 := hT_d p hpM; dsimp only at h1 ⊢; omega)
    (fun _ _ => by simp only [src, Multiset.card_singleton]; exact Nat.one_le_pow _ _ (by decide))
    (fun p hp => by
      have hpM := Multiset.mem_toList.mp hp
      have h1 := dtPrunePairs_card_le p.1 (T p.2)
      have h2 : 2 ^ (T p.2).depth ≤ 2 ^ dT := Nat.pow_le_pow_right (by decide) (hT_d p hpM)
      simpa [dst] using le_trans h1 h2)
  have hs_eq : (L.map src).sum = M.map Prod.fst := by
    rw [← hL]
    have hgen : ∀ xs : List (RevClause V × α),
        (xs.map src).sum = (xs : Multiset (RevClause V × α)).map Prod.fst := by
      intro xs; induction xs with
      | nil => simp
      | cons a tl ih => simp [src, ih]
    exact hgen L
  have hf_eq : (L.map dst).sum = (M.bind fun p => dtPrunePairs p.1 (T p.2)).map Prod.fst := by
    rw [← hL]
    have hgen : ∀ xs : List (RevClause V × α),
        (xs.map dst).sum = ((xs : Multiset (RevClause V × α)).bind fun p =>
          dtPrunePairs p.1 (T p.2)).map Prod.fst := by
      intro xs; induction xs with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        change (dtPrunePairs a.1 (T a.2)).map Prod.fst + _ =
          ((a ::ₘ (tl : Multiset (RevClause V × α))).bind fun p =>
            dtPrunePairs p.1 (T p.2)).map Prod.fst
        rw [Multiset.cons_bind, Multiset.map_add]
    exact hgen L
  exact ⟨π, hs.trans hs_eq, hf.trans hf_eq, hw,
    by simpa [L, Multiset.length_toList] using hl,
    by simpa [L, Multiset.length_toList] using hc⟩

end

end Papers.arxiv_2205_02168
