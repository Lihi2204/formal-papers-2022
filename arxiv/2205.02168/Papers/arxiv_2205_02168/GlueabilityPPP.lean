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

public import Papers.arxiv_2205_02168.GlueabilityBase

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2205_02168.Intersection

/-!
# Glueability implies `PPP ⊆ PPADS` and `sodAltSeq` Bridge (Section 7.2)

Formalizes the `PPP ∩ Glueable ⊆ PPADS` reduction and `sodAltSeq` bridge from Section 7.2 of
Göös et al. (`arXiv:2205.02168`, `main.tex:1685-1720`):
- **Lemma `lem:PPP_and_glueable_implies_PPADS` (`lemma_ppp_glueable_implies_ppads`)**: if
  `R ∈ PPP^{dt}` and `R` is glueable, then `R ∈ PPADS^{dt}`.
- Active-bit encoding `sodAltSeq` of `SoD` (`main.tex:1707`) and its bidirectional `O(log n)`
  equivalence with `sodSeq`.
-/

namespace Papers.arxiv_2205_02168

open Cslib

public section

/-! ## Reindexing transport for decision trees and glueability -/

/-- Rename query variables in a decision tree along `f : ι → κ`. -/
@[expose] public def dtRenameVars {ι κ α : Type*} (f : ι → κ) :
    DecisionTree ι α → DecisionTree κ α
  | DecisionTree.leaf a => DecisionTree.leaf a
  | DecisionTree.node i l r => DecisionTree.node (f i) (dtRenameVars f l) (dtRenameVars f r)

public theorem eval_dtRenameVars {ι κ α : Type*} (f : ι → κ) (T : DecisionTree ι α)
    (x : κ → Bool) :
    (dtRenameVars f T).eval x = T.eval (x ∘ f) := by
  induction T with
  | leaf a => simp [dtRenameVars, DecisionTree.eval_leaf]
  | node i l r ihl ihr =>
    simp only [dtRenameVars, DecisionTree.eval_node, Function.comp_apply]
    cases x (f i) <;> simp [ihl, ihr]

public theorem depth_dtRenameVars {ι κ α : Type*} (f : ι → κ) (T : DecisionTree ι α) :
    (dtRenameVars f T).depth = T.depth := by
  induction T with
  | leaf a => simp [dtRenameVars, DecisionTree.depth_leaf]
  | node i l r ihl ihr => simp [dtRenameVars, DecisionTree.depth_node, ihl, ihr]

public theorem mem_dtPartialLeavesAux_dtRenameVars {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) :
    ∀ (T : DecisionTree ι α) (acc : PartialAssign ι) (q : PartialAssign κ) (a : α),
      (q, a) ∈ dtPartialLeavesAux (acc ∘ e.symm) (dtRenameVars e T) ↔
      (q ∘ e, a) ∈ dtPartialLeavesAux acc T
  | DecisionTree.leaf b, acc, q, a => by
    simp only [dtRenameVars, dtPartialLeavesAux, List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      refine ⟨?_, rfl⟩
      funext i; simp
    · rintro ⟨hq, rfl⟩
      refine ⟨?_, rfl⟩
      funext k
      have h := congrFun hq (e.symm k)
      simpa using h
  | DecisionTree.node i l r, acc, q, a => by
    simp only [dtRenameVars, dtPartialLeavesAux_node, Function.comp_apply,
      e.symm_apply_apply]
    have hupd : ∀ b : Bool,
        Function.update (acc ∘ e.symm) (e i) (some b) = (Function.update acc i (some b)) ∘ e.symm :=
      fun b => by
        funext k
        by_cases hk : k = e i
        · subst hk; simp
        · have hne : e.symm k ≠ i := fun h => hk (by rw [← h, e.apply_symm_apply])
          simp [Function.update, hk, hne]
    cases haci : acc i with
    | some c =>
      cases c with
      | false => exact mem_dtPartialLeavesAux_dtRenameVars e l acc q a
      | true => exact mem_dtPartialLeavesAux_dtRenameVars e r acc q a
    | none =>
      simp only [List.mem_append, hupd]
      rw [mem_dtPartialLeavesAux_dtRenameVars e l _ q a,
        mem_dtPartialLeavesAux_dtRenameVars e r _ q a]

/-- Transport `IsKGlueable` across an input-variable equivalence `e : κ ≃ ι`. -/
public theorem isKGlueable_reindex {ι κ O : Type*} [DecidableEq ι] [DecidableEq κ]
    (e : κ ≃ ι) (R : TotalSearchProblem ι O) (k : ℕ) (P : Set (PartialAssign κ))
    (C : PartialAssign ι → DecisionTree ι Unit)
    (hglue : IsKGlueable R k
      (⋃ p ∈ (fun q : PartialAssign κ => q ∘ e.symm) '' P, completionSet (C p) p)) :
    IsKGlueable (R.reindex e) k
      (⋃ p ∈ P, completionSet (dtRenameVars e.symm (C (p ∘ e.symm))) p) := by
  have hcomp_img : ∀ (q : PartialAssign κ),
      q ∈ (⋃ p ∈ P, completionSet (dtRenameVars e.symm (C (p ∘ e.symm))) p) →
      (q ∘ e.symm) ∈
        (⋃ p ∈ (fun r : PartialAssign κ => r ∘ e.symm) '' P, completionSet (C p) p) := by
    intro q hq
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hq ⊢
    rcases hq with ⟨p, hpP, r, u, hr, hcons, rfl⟩
    refine ⟨p ∘ e.symm, ⟨p, hpP, rfl⟩, r ∘ e.symm, u, ?_, ?_, ?_⟩
    · have hmem := (mem_dtPartialLeavesAux_dtRenameVars e.symm (C (p ∘ e.symm))
        (PartialAssign.empty ι) r u).mp hr
      simpa [dtPartialLeaves_eq_aux] using hmem
    · intro i b₁ b₂ h1 h2
      exact hcons (e.symm i) b₁ b₂ h1 h2
    · funext i; rfl
  have hwit_iff : ∀ (q : PartialAssign κ),
      q.Witnessing (R.reindex e) ↔ PartialAssign.Witnessing R (q ∘ e.symm) := by
    intro q
    constructor <;> rintro ⟨o, ho⟩ <;> refine ⟨o, fun x hx => ?_⟩
    · have h1 := ho (x ∘ e) (fun j b hj => by
        simpa [Function.comp_apply, e.symm_apply_apply] using hx (e j) b (by simpa using hj))
      have heq : (x ∘ e) ∘ e.symm = x := by funext i; simp
      simpa [TotalSearchProblem.reindex_rel, heq] using h1
    · exact ho (x ∘ e.symm) (fun i b hi => hx (e.symm i) b hi)
  intro q₁ hq₁ q₂ hq₂ hnw₁ hnw₂ hcons
  have hcons' : PartialAssign.Consistent (q₁ ∘ e.symm) (q₂ ∘ e.symm) :=
    fun i b₁ b₂ h1 h2 => hcons (e.symm i) b₁ b₂ h1 h2
  have hun : (q₁.union q₂) ∘ e.symm = PartialAssign.union (q₁ ∘ e.symm) (q₂ ∘ e.symm) := by
    funext i; rfl
  have hg := hglue (q₁ ∘ e.symm) (hcomp_img q₁ hq₁) (q₂ ∘ e.symm) (hcomp_img q₂ hq₂)
    (fun h => hnw₁ ((hwit_iff q₁).mpr h)) (fun h => hnw₂ ((hwit_iff q₂).mpr h)) hcons'
  refine ⟨fun hw => hg.1 (hun ▸ (hwit_iff (q₁.union q₂)).mp hw), fun T hT => ?_⟩
  have hT' : dtSolvesRestricted R (PartialAssign.union (q₁ ∘ e.symm) (q₂ ∘ e.symm))
      (dtRenameVars e T) := by
    intro x hx
    rw [eval_dtRenameVars]
    have hx' : (q₁.union q₂).Extends (x ∘ e) := fun j b hj => by
      have := hx (e j) b (by simpa [← hun] using hj)
      simpa using this
    have hrel := hT (x ∘ e) hx'
    have heq : (x ∘ e) ∘ e.symm = x := by funext i; simp
    simpa [TotalSearchProblem.reindex_rel, heq] using hrel
  have hgt := hg.2 (dtRenameVars e T) hT'
  rwa [depth_dtRenameVars] at hgt

public theorem size_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι)
    (p : PartialAssign κ) : PartialAssign.size (p ∘ e.symm) = p.size := by
  classical
  simp only [PartialAssign.size_eq_card]
  refine Finset.card_bij (fun i _ => e.symm i) ?_ ?_ ?_
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨_, hp⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
  · intro i₁ _ i₂ _ h; exact e.symm.injective h
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨_, hp⟩
    exact ⟨e j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hp⟩, e.symm_apply_apply j⟩

/-! ## Lemma `lem:PPP_and_glueable_implies_PPADS` (`main.tex:1685-1703`) -/

/-- Traverse `T`, outputting a witnessed solution at every witnessing leaf (depth `≤ T.depth`). -/
private noncomputable def dtWitnessAtLeafAux {ι O β : Type*} [DecidableEq ι]
    (R : TotalSearchProblem ι O) (fallback : O) (acc : PartialAssign ι) :
    DecisionTree ι β → DecisionTree ι O
  | DecisionTree.leaf _ =>
    let _ := Classical.propDecidable (acc.Witnessing R)
    if hw : acc.Witnessing R then DecisionTree.leaf (Classical.choose hw)
    else DecisionTree.leaf fallback
  | DecisionTree.node i l r =>
    match acc i with
    | some false => dtWitnessAtLeafAux R fallback acc l
    | some true => dtWitnessAtLeafAux R fallback acc r
    | none =>
      DecisionTree.node i
        (dtWitnessAtLeafAux R fallback (Function.update acc i (some false)) l)
        (dtWitnessAtLeafAux R fallback (Function.update acc i (some true)) r)

private theorem ppp_to_sol_complexity_arith
    {C_p e_p C_g e_g B m F_bit_comp k F_sol_depth sol_card : ℕ}
    (hB1 : 1 ≤ B)
    (hk_le : k ≤ (2 * (C_p + 1) ^ 2 + 1) * B ^ (2 * e_p + 1))
    (hFc : F_bit_comp ≤ C_p * B ^ e_p)
    (hlogm_le : Nat.clog 2 m ≤ F_bit_comp + 1)
    (hd_sol : F_sol_depth ≤ 2 * (k + C_g * k ^ e_g + 1) ^ 2)
    (hcard : sol_card = 2 * (m + 1) * finBits (m + 1)) :
    let C_k := 2 * (C_p + 1) ^ 2 + 1
    let e_k := 2 * e_p + 1
    let A_d := C_k + C_g * C_k ^ e_g
    let E_d := e_k * e_g + e_k
    let C_main := 4 * (A_d + 1) ^ 2 + 3 * C_p + 10
    let E_main := 2 * E_d + e_p + 1
    F_sol_depth + Nat.clog 2 sol_card ≤ C_main * B ^ E_main := by
  intro C_k e_k A_d E_d C_main E_main
  let d' := k + C_g * k ^ e_g
  have hB_pow1 : 1 ≤ B ^ E_main := Nat.one_le_pow _ _ hB1
  have hd'_B : d' ≤ A_d * B ^ E_d := by
    have hk_pow : k ^ e_g ≤ C_k ^ e_g * B ^ (e_k * e_g) := by
      calc k ^ e_g ≤ (C_k * B ^ e_k) ^ e_g := Nat.pow_le_pow_left hk_le e_g
        _ = C_k ^ e_g * (B ^ e_k) ^ e_g := mul_pow _ _ _
        _ = C_k ^ e_g * B ^ (e_k * e_g) := by rw [← pow_mul]
    have h1 : B ^ e_k ≤ B ^ E_d := Nat.pow_le_pow_right hB1 (by dsimp [E_d]; omega)
    have h2 : B ^ (e_k * e_g) ≤ B ^ E_d := Nat.pow_le_pow_right hB1 (by dsimp [E_d]; omega)
    have hm1 : k ≤ C_k * B ^ E_d := le_trans hk_le (Nat.mul_le_mul_left _ h1)
    have hm2 : C_g * k ^ e_g ≤ C_g * C_k ^ e_g * B ^ E_d := by
      calc C_g * k ^ e_g ≤ C_g * (C_k ^ e_g * B ^ (e_k * e_g)) :=
            Nat.mul_le_mul_left _ hk_pow
        _ = C_g * C_k ^ e_g * B ^ (e_k * e_g) := by ring
        _ ≤ C_g * C_k ^ e_g * B ^ E_d := Nat.mul_le_mul_left _ h2
    calc d' = k + C_g * k ^ e_g := rfl
      _ ≤ C_k * B ^ E_d + C_g * C_k ^ e_g * B ^ E_d := Nat.add_le_add hm1 hm2
      _ = A_d * B ^ E_d := by dsimp [A_d]; ring
  have hEd_sq : (d' + 1) ^ 2 ≤ (A_d + 1) ^ 2 * B ^ (2 * E_d) := by
    have h1 : d' + 1 ≤ (A_d + 1) * B ^ E_d := by
      have hBE : 1 ≤ B ^ E_d := Nat.one_le_pow E_d B hB1
      calc d' + 1 ≤ A_d * B ^ E_d + B ^ E_d := Nat.add_le_add hd'_B hBE
        _ = (A_d + 1) * B ^ E_d := by ring
    calc (d' + 1) ^ 2 ≤ ((A_d + 1) * B ^ E_d) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = (A_d + 1) ^ 2 * (B ^ E_d) ^ 2 := mul_pow _ _ _
      _ = (A_d + 1) ^ 2 * B ^ (2 * E_d) := by rw [← pow_mul, mul_comm E_d 2]
  have hclog_sol : Nat.clog 2 sol_card ≤ 3 * Nat.clog 2 m + 6 := by
    rw [hcard]
    have hm_le : m + 1 ≤ 2 * 2 ^ Nat.clog 2 m := by
      have := Nat.le_pow_clog (b := 2) (by decide) m
      have := Nat.two_pow_pos (Nat.clog 2 m)
      omega
    have hfb_le' : finBits (m + 1) ≤ m + 1 :=
      (Nat.clog_le_iff_le_pow (b := 2) (by decide)).mpr (le_of_lt Nat.lt_two_pow_self)
    have hprod : 2 * (m + 1) * finBits (m + 1) ≤ 2 ^ (3 * Nat.clog 2 m + 6) := by
      have h1 : 2 * (m + 1) * finBits (m + 1) ≤
          2 * (2 * 2 ^ Nat.clog 2 m) * (2 * 2 ^ Nat.clog 2 m) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm_le) (le_trans hfb_le' hm_le)
      have h2 : 2 * (2 * 2 ^ Nat.clog 2 m) * (2 * 2 ^ Nat.clog 2 m) =
          8 * 2 ^ (2 * Nat.clog 2 m) := by
        rw [two_mul (Nat.clog 2 m), pow_add]; ring
      have h3 : 8 * 2 ^ (2 * Nat.clog 2 m) ≤ 2 ^ (3 * Nat.clog 2 m + 6) := by
        have hp : 2 ^ (2 * Nat.clog 2 m) ≤ 2 ^ (3 * Nat.clog 2 m) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        calc 8 * 2 ^ (2 * Nat.clog 2 m) ≤ 64 * 2 ^ (3 * Nat.clog 2 m) :=
              Nat.mul_le_mul (by decide) hp
          _ = 2 ^ (3 * Nat.clog 2 m) * 2 ^ 6 := by ring
          _ = 2 ^ (3 * Nat.clog 2 m + 6) := (pow_add 2 _ 6).symm
      exact le_trans h1 (le_trans (le_of_eq h2) h3)
    exact (Nat.clog_le_iff_le_pow (by decide)).mpr hprod
  have hpow1 : B ^ (2 * E_d) ≤ B ^ E_main :=
    Nat.pow_le_pow_right hB1 (by dsimp [E_main]; omega)
  have hpow2 : B ^ e_p ≤ B ^ E_main :=
    Nat.pow_le_pow_right hB1 (by dsimp [E_main]; omega)
  have h1 : F_sol_depth ≤ 2 * (A_d + 1) ^ 2 * B ^ E_main :=
    calc F_sol_depth ≤ 2 * (d' + 1) ^ 2 := hd_sol
      _ ≤ 2 * ((A_d + 1) ^ 2 * B ^ (2 * E_d)) := Nat.mul_le_mul_left 2 hEd_sq
      _ = 2 * (A_d + 1) ^ 2 * B ^ (2 * E_d) := by ring
      _ ≤ 2 * (A_d + 1) ^ 2 * B ^ E_main := Nat.mul_le_mul_left _ hpow1
  have h2 : Nat.clog 2 sol_card ≤ (3 * C_p + 9) * B ^ E_main := by
    have hcm : Nat.clog 2 m ≤ C_p * B ^ E_main + 1 :=
      le_trans hlogm_le (Nat.add_le_add_right (le_trans hFc (Nat.mul_le_mul_left _ hpow2)) 1)
    calc Nat.clog 2 sol_card ≤ 3 * Nat.clog 2 m + 6 := hclog_sol
      _ ≤ 3 * (C_p * B ^ E_main + 1) + 6 := by omega
      _ = 3 * C_p * B ^ E_main + 9 := by ring
      _ ≤ 3 * C_p * B ^ E_main + 9 * B ^ E_main :=
            Nat.add_le_add_left (Nat.le_mul_of_pos_right 9 hB_pow1) _
      _ = (3 * C_p + 9) * B ^ E_main := by ring
  calc F_sol_depth + Nat.clog 2 sol_card
      ≤ 2 * (A_d + 1) ^ 2 * B ^ E_main + (3 * C_p + 9) * B ^ E_main := Nat.add_le_add h1 h2
    _ = (2 * (A_d + 1) ^ 2 + 3 * C_p + 9) * B ^ E_main := by ring
    _ ≤ C_main * B ^ E_main := Nat.mul_le_mul_right _ (by dsimp [C_main]; omega)

private theorem depth_dtWitnessAtLeafAux_le {ι O β : Type*} [DecidableEq ι]
    (R : TotalSearchProblem ι O) (fallback : O) :
    ∀ (T : DecisionTree ι β) (acc : PartialAssign ι),
      (dtWitnessAtLeafAux R fallback acc T).depth ≤ T.depth
  | DecisionTree.leaf _, acc => by
    unfold dtWitnessAtLeafAux
    split_ifs <;> simp [DecisionTree.depth_leaf]
  | DecisionTree.node i l r, acc => by
    unfold dtWitnessAtLeafAux
    rw [DecisionTree.depth_node]
    cases haci : acc i with
    | some c =>
      cases c with
      | false =>
        dsimp only
        have := depth_dtWitnessAtLeafAux_le R fallback l acc
        have := le_max_left l.depth r.depth; omega
      | true =>
        dsimp only
        have := depth_dtWitnessAtLeafAux_le R fallback r acc
        have := le_max_right l.depth r.depth; omega
    | none =>
      rw [DecisionTree.depth_node]
      have hl := depth_dtWitnessAtLeafAux_le R fallback l (Function.update acc i (some false))
      have hr := depth_dtWitnessAtLeafAux_le R fallback r (Function.update acc i (some true))
      omega

private theorem eval_dtWitnessAtLeafAux_rel {ι O β : Type*} [DecidableEq ι]
    (R : TotalSearchProblem ι O) (fallback : O) :
    ∀ (T : DecisionTree ι β) (acc : PartialAssign ι) (x : ι → Bool),
      acc.Extends x →
      (∀ p b, (p, b) ∈ dtPartialLeavesAux acc T → p.Extends x → p.Witnessing R) →
      R.rel x ((dtWitnessAtLeafAux R fallback acc T).eval x)
  | DecisionTree.leaf b, acc, x, hacc, hwit => by
    unfold dtWitnessAtLeafAux
    have hw : acc.Witnessing R := hwit acc b (by simp [dtPartialLeavesAux_leaf]) hacc
    rw [dite_eq_left hw, DecisionTree.eval_leaf]
    exact Classical.choose_spec hw x hacc
  | DecisionTree.node i l r, acc, x, hacc, hwit => by
    unfold dtWitnessAtLeafAux
    cases haci : acc i with
    | some c =>
      cases c with
      | false =>
        exact eval_dtWitnessAtLeafAux_rel R fallback l acc x hacc (fun p b hp =>
          hwit p b (by simpa [dtPartialLeavesAux_node, haci] using hp))
      | true =>
        exact eval_dtWitnessAtLeafAux_rel R fallback r acc x hacc (fun p b hp =>
          hwit p b (by simpa [dtPartialLeavesAux_node, haci] using hp))
    | none =>
      rw [DecisionTree.eval_node]
      cases hxi : x i with
      | false =>
        refine eval_dtWitnessAtLeafAux_rel R fallback l _ x (fun j b hj => ?_) (fun p b hp =>
          hwit p b (by simp only [dtPartialLeavesAux_node, haci, List.mem_append]; exact Or.inl hp))
        by_cases hji : j = i
        · subst hji; rw [Function.update_self] at hj; rw [← Option.some.inj hj, hxi]
        · rw [Function.update_of_ne hji] at hj; exact hacc j b hj
      | true =>
        refine eval_dtWitnessAtLeafAux_rel R fallback r _ x (fun j b hj => ?_) (fun p b hp =>
          hwit p b (by simp only [dtPartialLeavesAux_node, haci, List.mem_append]; exact Or.inr hp))
        by_cases hji : j = i
        · subst hji; rw [Function.update_self] at hj; rw [← Option.some.inj hj, hxi]
        · rw [Function.update_of_ne hji] at hj; exact hacc j b hj

/-- **Lemma `lem:PPP_and_glueable_implies_PPADS` (`main.tex:1685-1703`)**:
If `R ∈ PPP^{dt}` and `R` is glueable, then `R ∈ PPADS^{dt}`. -/
public theorem lemma_ppp_glueable_implies_ppads {R : QuerySearchProblemSeq}
    (hppp : PPPdt R) (hglue : IsGlueable R) : PPADSdt R := by
  classical
  rcases hppp with ⟨hTFNP, C_p, e_p, hcomp⟩
  rcases hglue with ⟨C_g, e_g, hfg⟩
  let C_k : ℕ := 2 * (C_p + 1) ^ 2 + 1
  let e_k : ℕ := 2 * e_p + 1
  obtain ⟨N₀, hN₀⟩ := hfg C_k e_k
  let A_d : ℕ := C_k + C_g * C_k ^ e_g
  let E_d : ℕ := e_k * e_g + e_k
  let C_main : ℕ := 4 * (A_d + 1) ^ 2 + 3 * C_p + 10
  let E_main : ℕ := 2 * E_d + e_p + 1
  let M₀ : ℕ := (Finset.range N₀).sup fun i => dtComplexity solSeq (R.problem i)
  refine ⟨hTFNP, C_main + M₀, E_main, fun n => ?_⟩
  set B := Nat.clog 2 (R.inputLen n + 2)
  have hB1 : 1 ≤ B := Nat.clog_pos (by decide) (by omega)
  have hB_pow1 : 1 ≤ B ^ E_main := Nat.one_le_pow _ _ hB1
  by_cases hn : n < N₀
  · have hle : dtComplexity solSeq (R.problem n) ≤ M₀ :=
      Finset.le_sup (f := fun i => dtComplexity solSeq (R.problem i)) (Finset.mem_range.mpr hn)
    have hmul : M₀ ≤ (C_main + M₀) * B ^ E_main := by nlinarith
    exact le_trans hle hmul
  · have hge : N₀ ≤ n := Nat.le_of_not_lt hn
    obtain ⟨m_idx, F_bit, hFc⟩ := exists_formulation_of_dtComplexity_le (hcomp n)
    let m : ℕ := m_idx + 2
    have hm : 2 ≤ m := by dsimp [m]; omega
    have : NeZero (m - 1) := ⟨by omega⟩
    let F_raw : Formulation (R.problem n) (pigeonProblem m hm) :=
      F_bit.comp ((pigeonProblem m hm).ofReindexFormulation
        (Fintype.equivFin (PigeonVar m)).symm)
    have hF_raw_d : F_raw.HasDepth (2 * F_bit.depth) := by
      have h1 : F_bit.HasDepth F_bit.depth := F_bit.depth_le_iff.mp le_rfl
      have h2 : ((pigeonProblem m hm).ofReindexFormulation
          (Fintype.equivFin (PigeonVar m)).symm).HasDepth 1 :=
        ⟨fun _ => by simp [TotalSearchProblem.ofReindexFormulation_f,
            DecisionTree.depth_node, DecisionTree.depth_leaf],
         fun _ => by simp [TotalSearchProblem.ofReindexFormulation_g, DecisionTree.depth_leaf]⟩
      simpa [Nat.one_mul, two_mul] using Formulation.comp_hasDepth h1 h2
    let F_ptr := ofPigeonFormulation hm F_raw
    have hF_ptr_d := ofPigeonFormulation_hasDepth hm F_raw hF_raw_d
    set d₀ := max (2 * F_bit.depth) (finBits (m - 1) * (2 * F_bit.depth))
    have hcard_pig : Fintype.card (Fin (pigeonSeq.inputLen m_idx)) = m * finBits (m - 1) := by
      simp [pigeonSeq_inputLen, m, Fintype.card_prod, Fintype.card_fin]
    have hFd_le : F_bit.depth ≤ F_bit.complexity := by
      simp only [Formulation.complexity_eq_add_depth]; omega
    have hfb_le : finBits (m - 1) ≤ F_bit.complexity := by
      by_cases hm2 : m = 2
      · simp [hm2, finBits_eq_clog]
      · have hfb_pos : 1 ≤ finBits (m - 1) := Nat.clog_pos (by decide) (by omega)
        have hle_card : m - 1 ≤ m * finBits (m - 1) :=
          le_trans (Nat.sub_le m 1) (Nat.le_mul_of_pos_right m hfb_pos)
        have h1 : finBits (m - 1) ≤ Nat.clog 2 (m * finBits (m - 1)) :=
          Nat.clog_mono_right 2 hle_card
        simp only [Formulation.complexity_eq_add_depth] at hFc ⊢
        rw [hcard_pig] at hFc ⊢
        omega
    have hlogm_le : Nat.clog 2 m ≤ F_bit.complexity + 1 := by
      by_cases hm2 : m = 2
      · rw [hm2]
        have : Nat.clog 2 2 = 1 := by decide
        omega
      · have hfb_pos : 1 ≤ finBits (m - 1) := Nat.clog_pos (by decide) (by omega)
        have hle_card : m ≤ m * finBits (m - 1) := Nat.le_mul_of_pos_right m hfb_pos
        have h1 : Nat.clog 2 m ≤ Nat.clog 2 (m * finBits (m - 1)) :=
          Nat.clog_mono_right 2 hle_card
        simp only [Formulation.complexity_eq_add_depth] at hFc ⊢
        rw [hcard_pig] at hFc ⊢; omega
    have hBk_le : B ^ e_p ≤ B ^ (2 * e_p) := Nat.pow_le_pow_right hB1 (by omega)
    have hB2k_le : B ^ (2 * e_p) ≤ B ^ e_k := Nat.pow_le_pow_right hB1 (by dsimp [e_k]; omega)
    have hB1_ek : 1 ≤ B ^ e_k := Nat.one_le_pow _ _ hB1
    have hd₀_le : d₀ ≤ 2 * (C_p + 1) ^ 2 * B ^ (2 * e_p) := by
      have h1 : F_bit.complexity ≤ (C_p + 1) * B ^ e_p := by nlinarith [Nat.one_le_pow e_p B hB1]
      have hsq : ((C_p + 1) * B ^ e_p) * ((C_p + 1) * B ^ e_p) =
          (C_p + 1) ^ 2 * B ^ (2 * e_p) := by
        rw [two_mul, pow_add, sq]; ring
      dsimp only [d₀]
      apply max_le
      · have : 2 * F_bit.depth ≤ 2 * ((C_p + 1) * B ^ e_p) := by omega
        have hc : C_p + 1 ≤ (C_p + 1) ^ 2 := by nlinarith
        nlinarith [Nat.mul_le_mul hc hBk_le]
      · calc finBits (m - 1) * (2 * F_bit.depth)
            ≤ ((C_p + 1) * B ^ e_p) * (2 * ((C_p + 1) * B ^ e_p)) :=
              Nat.mul_le_mul (le_trans hfb_le h1) (Nat.mul_le_mul_left 2 (le_trans hFd_le h1))
          _ = 2 * (((C_p + 1) * B ^ e_p) * ((C_p + 1) * B ^ e_p)) := by ring
          _ = 2 * (C_p + 1) ^ 2 * B ^ (2 * e_p) := by rw [hsq]; ring
    let k : ℕ := max d₀ B
    have hk_ge : B ≤ k := le_max_right _ _
    have hk_le : k ≤ C_k * B ^ e_k := by
      dsimp only [k, C_k]
      apply max_le
      · have h1 := Nat.mul_le_mul_left (2 * (C_p + 1) ^ 2) hB2k_le
        nlinarith
      · have hB_ek : B ≤ B ^ e_k := by
          simpa [pow_one] using Nat.pow_le_pow_right hB1 (show 1 ≤ e_k by dsimp [e_k]; omega)
        nlinarith
    let P : Set (PartialAssign (Fin (R.inputLen n))) :=
      { p | ∃ (i : Fin m) (h : Fin (m - 1)), (p, h) ∈ dtPartialLeaves (F_ptr.hole i) }
    have hP_sz : ∀ p ∈ P, p.size ≤ k := by
      rintro p ⟨i, h, hp⟩
      exact le_trans (dtPartialLeaves_size_le (F_ptr.hole i) hp)
        (le_trans (hF_ptr_d.1 i) (le_max_left _ _))
    obtain ⟨C, hC_d, hC_glue⟩ := hN₀ n hge k hk_ge hk_le P hP_sz
    -- Complete each pigeon tree `F_ptr.hole i` with `C`.
    let F' : PigeonPtrFormulation (R.problem n) m hm := {
      hole := fun i => dtCompleteLeaves C (F_ptr.hole i)
      sol := F_ptr.sol
      correct := fun x i₁ i₂ hne heq => by
        rw [eval_dtCompleteLeaves, eval_dtCompleteLeaves] at heq
        exact F_ptr.correct x i₁ i₂ hne heq
    }
    let d' : ℕ := k + C_g * k ^ e_g
    have hF'_hole_d : ∀ i, (F'.hole i).depth ≤ d' := fun i =>
      le_trans (depth_dtCompleteLeaves_le C (F_ptr.hole i) (C_g * k ^ e_g) fun p h hp =>
        hC_d p ⟨i, h, hp⟩) (Nat.add_le_add_right (le_trans (hF_ptr_d.1 i) (le_max_left _ _)) _)
    have hF'_sol_d : ∀ pair, (F'.sol pair).depth ≤ k := fun pair =>
      le_trans (hF_ptr_d.2 pair) (le_max_left _ _)
    have hF'_sub : { q | ∃ (i : Fin m) (h : Fin (m - 1)), (q, h) ∈ dtPartialLeaves (F'.hole i) } ⊆
        ⋃ p ∈ P, completionSet (C p) p := by
      rintro q ⟨i, h, hq⟩
      obtain ⟨p, hp, hcomp_q⟩ := dtPartialLeaves_dtCompleteLeaves_mem C (F_ptr.hole i) hq
      exact Set.mem_biUnion ⟨i, h, hp⟩ hcomp_q
    have hF'_glue : IsKGlueable (R.problem n) k
        { q | ∃ (i : Fin m) (h : Fin (m - 1)), (q, h) ∈ dtPartialLeaves (F'.hole i) } :=
      fun q₁ hq₁ q₂ hq₂ hnw₁ hnw₂ hcons =>
        hC_glue q₁ (hF'_sub hq₁) q₂ (hF'_sub hq₂) hnw₁ hnw₂ hcons
    -- For each hole `j : Fin (m - 1)`, build the pairwise-inconsistent finder `H_j`.
    have hH_ex : ∀ j : Fin (m - 1),
        ∃ T : DecisionTree (Fin (R.inputLen n)) (Option (Fin m)),
          T.depth ≤ d' * d' ∧
          ∀ x : Fin (R.inputLen n) → Bool,
            ∀ (i : Fin m) (q : PartialAssign (Fin (R.inputLen n))),
              (q, j) ∈ dtPartialLeaves (F'.hole i) → ¬ q.Witnessing (R.problem n) →
              q.Extends x → T.eval x = some i := by
      intro j
      let L_j : List (PartialAssign (Fin (R.inputLen n)) × Fin m) :=
        (List.finRange m).flatMap fun i =>
          ((dtPartialLeaves (F'.hole i)).filter fun pb =>
            decide (pb.2 = j ∧ ¬ pb.1.Witnessing (R.problem n))).map fun pb => (pb.1, i)
      have hmem_Lj : ∀ q i, (q, i) ∈ L_j ↔
          (q, j) ∈ dtPartialLeaves (F'.hole i) ∧ ¬ q.Witnessing (R.problem n) := by
        intro q i
        simp only [L_j, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
          List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
        constructor
        · rintro ⟨i', ⟨q', h'⟩, ⟨hq', rfl, hnw⟩, rfl, rfl⟩; exact ⟨hq', hnw⟩
        · rintro ⟨hq, hnw⟩; exact ⟨i, (q, j), ⟨hq, rfl, hnw⟩, rfl, rfl⟩
      obtain ⟨T, hTd, hTspec⟩ := exists_dt_find_pairwise_inconsistent d' L_j
        (fun q i hmem => by
          obtain ⟨hq, _⟩ := (hmem_Lj q i).mp hmem
          exact le_trans (dtPartialLeaves_size_le (F'.hole i) hq) (hF'_hole_d i))
        (fun q₁ i₁ q₂ i₂ h1 h2 hcons => by
          obtain ⟨hq₁, hnw₁⟩ := (hmem_Lj q₁ i₁).mp h1
          obtain ⟨hq₂, hnw₂⟩ := (hmem_Lj q₂ i₂).mp h2
          have := claim_inconsistent_same_hole F' hF'_sol_d hF'_glue hq₁ hq₂ hnw₁ hnw₂ hcons
          exact ⟨this.2, this.1⟩)
      exact ⟨T, hTd, fun x i q hq hnw hqx =>
        (hTspec x).1 q i ((hmem_Lj q i).mpr ⟨hq, hnw⟩) hqx⟩
    let H : Fin (m - 1) → DecisionTree (Fin (R.inputLen n)) (Option (Fin m)) :=
      fun j => Classical.choose (hH_ex j)
    let fallback : R.Output n := Classical.choose ((R.problem n).total fun _ => false)
    let F_rp : RPigeonPtrFormulation (R.problem n) m hm := {
      succ := F'.hole
      pred := H
      solColl := F'.sol
      solMis := fun i =>
        dtWitnessAtLeafAux (R.problem n) fallback (PartialAssign.empty _) (F'.hole i)
      correctColl := F'.correct
      correctMis := fun x i hmis => by
        refine eval_dtWitnessAtLeafAux_rel (R.problem n) fallback (F'.hole i)
          (PartialAssign.empty _) x (PartialAssign.extends_empty x) (fun q j hq hqx => ?_)
        by_contra hnw
        have hj_eq : (F'.hole i).eval x = j := dtPartialLeaves_eval (F'.hole i) hq x hqx
        apply hmis
        rw [hj_eq]
        exact (Classical.choose_spec (hH_ex j)).2 x i q hq hnw hqx
    }
    have hF_rp_d : F_rp.HasDepth ((d' + 1) ^ 2) := by
      have hd'_le : d' ≤ (d' + 1) ^ 2 := by nlinarith
      have hsq_le : d' * d' ≤ (d' + 1) ^ 2 := by nlinarith
      refine ⟨fun i => le_trans (hF'_hole_d i) hd'_le,
        fun j => le_trans (Classical.choose_spec (hH_ex j)).1 hsq_le,
        fun pair => le_trans (hF'_sol_d pair) (le_trans (by dsimp [d']; omega) hd'_le),
        fun i => le_trans (depth_dtWitnessAtLeafAux_le _ _ _ _)
          (le_trans (hF'_hole_d i) hd'_le)⟩
    let F_sol_ptr := rpigeonPtr_to_solPtr F_rp
    have hF_sol_ptr_d := rpigeonPtr_to_solPtr_hasDepth F_rp hF_rp_d
    let F_sol_bit : Formulation (R.problem n) (solSeq.problem m) :=
      F_sol_ptr.toSoLFormulation.comp
        ((solProblem (m + 1)).toReindexFormulation (Fintype.equivFin (LineVar (m + 1))).symm)
    have hF_sol_bit_d : F_sol_bit.HasDepth (2 * (d' + 1) ^ 2) := by
      have h1 := F_sol_ptr.toSoLFormulation_hasDepth hF_sol_ptr_d
      have h2 : ((solProblem (m + 1)).toReindexFormulation
          (Fintype.equivFin (LineVar (m + 1))).symm).HasDepth 1 :=
        ⟨fun _ => by simp [TotalSearchProblem.toReindexFormulation_f,
            DecisionTree.depth_node, DecisionTree.depth_leaf],
         fun _ => by simp [TotalSearchProblem.toReindexFormulation_g, DecisionTree.depth_leaf]⟩
      have hcomp : F_sol_bit.HasDepth (1 * (d' + 1) ^ 2 + (d' + 1) ^ 2) :=
        Formulation.comp_hasDepth h1 h2
      simpa [Nat.one_mul, two_mul] using hcomp
    -- Bound `F_sol_bit.complexity` polynomially in `B`.
    have hd_le : F_sol_bit.depth ≤ 2 * (d' + 1) ^ 2 := F_sol_bit.depth_le_iff.mpr hF_sol_bit_d
    have hcard_sol : Fintype.card (Fin (solSeq.inputLen m)) = 2 * (m + 1) * finBits (m + 1) := by
      rw [Fintype.card_fin]
      change Fintype.card (LineVar (m + 1)) = _
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      ring
    have hsum_le : F_sol_bit.depth + Nat.clog 2 (Fintype.card (Fin (solSeq.inputLen m))) ≤
        C_main * B ^ E_main :=
      ppp_to_sol_complexity_arith hB1 hk_le hFc hlogm_le hd_le hcard_sol
    have hcomp_sol : F_sol_bit.complexity ≤ C_main * B ^ E_main := by
      simp only [Formulation.complexity_eq_add_depth]
      omega
    exact le_trans (dtComplexity_le F_sol_bit)
      (le_trans hcomp_sol (Nat.mul_le_mul_right _ (Nat.le_add_right C_main M₀)))

/-! ## Active-bit `SoD` variant (`sodAltSeq`) and equivalence with `sodSeq` -/

/-- Input bit index for the active-bit variant `SoD'_n` (`main.tex:1707`):
`Sum.inl u` is the active bit `a_u ∈ Bool`; `Sum.inr (u, t)` is the `t`-th bit of `s_u ∈ Fin n`. -/
public abbrev SoDAltVar (n : ℕ) := (Fin n × Fin n) ⊕ ((Fin n × Fin n) × Fin (finBits n))

/-- Active bit `a_u` in `SoD'_n`. -/
@[expose] public def sodAltActive {n : ℕ} (x : SoDAltVar n → Bool) (u : Fin n × Fin n) : Bool :=
  x (Sum.inl u)

public theorem sodAltActive_eq_apply {n : ℕ} (x : SoDAltVar n → Bool) (u : Fin n × Fin n) :
    sodAltActive x u = x (Sum.inl u) := rfl

/-- Successor pointer `s_u ∈ Fin n` in `SoD'_n`. -/
@[expose] public def sodAltSucc {n : ℕ} [NeZero n] (x : SoDAltVar n → Bool)
    (u : Fin n × Fin n) : Fin n :=
  decodeFin n (fun t => x (Sum.inr (u, t)))

public theorem sodAltSucc_eq_decodeFin {n : ℕ} [NeZero n] (x : SoDAltVar n → Bool)
    (u : Fin n × Fin n) :
    sodAltSucc x u = decodeFin n (fun t => x (Sum.inr (u, t))) := rfl

/-- Solution relation for `SoD'_n` (`main.tex:1707`). -/
@[expose] public def sodAltRel {n : ℕ} [NeZero n] (x : SoDAltVar n → Bool)
    (u : Fin n × Fin n) : Prop :=
  (u.1.val = 0 ∧ u.2.val = 0 ∧ sodAltActive x u = false) ∨
  (u.1.val + 1 = n ∧ sodAltActive x u = true) ∨
  (∃ h : u.1.val + 1 < n, sodAltActive x u = true ∧
    sodAltActive x (⟨u.1.val + 1, h⟩, sodAltSucc x u) = false)

public theorem exists_sodAltRel {n : ℕ} [NeZero n] (x : SoDAltVar n → Bool) :
    ∃ u : Fin n × Fin n, sodAltRel x u := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let z : Fin n := ⟨0, hn⟩
  by_cases h0 : sodAltActive x (z, z) = true
  · suffices ∀ (d : ℕ) (i j : Fin n), i.val + d = n - 1 → sodAltActive x (i, j) = true →
        ∃ u, sodAltRel x u by
      exact this (n - 1) z z (by simp [z]) h0
    intro d
    induction d with
    | zero =>
      intro i j hi hact
      exact ⟨(i, j), Or.inr (Or.inl ⟨by dsimp; omega, hact⟩)⟩
    | succ d ih =>
      intro i j hi hact
      have hilt : i.val + 1 < n := by omega
      let k := sodAltSucc x (i, j)
      by_cases hk : sodAltActive x (⟨i.val + 1, hilt⟩, k) = true
      · exact ih ⟨i.val + 1, hilt⟩ k (by dsimp; omega) hk
      · exact ⟨(i, j), Or.inr (Or.inr ⟨hilt, hact, Bool.eq_false_iff.mpr hk⟩)⟩
  · exact ⟨(z, z), Or.inl ⟨rfl, rfl, Bool.eq_false_iff.mpr h0⟩⟩

/-- Active-bit variant `SoD'_n` of `SoD_n` (`main.tex:1707`). -/
@[expose] public def sodAltProblem (n : ℕ) [NeZero n] :
    TotalSearchProblem (SoDAltVar n) (Fin n × Fin n) where
  rel := sodAltRel
  total := exists_sodAltRel

public theorem sodAltProblem_rel (n : ℕ) [NeZero n] : (sodAltProblem n).rel = sodAltRel := rfl

/-- Canonical sequence `sodAltSeq` of active-bit `SoD` problems. -/
@[expose] public noncomputable def sodAltSeq : QuerySearchProblemSeq :=
  mkProblemSeq (fun n => sodAltProblem (n + 1))

public theorem sodAltSeq_inputLen (n : ℕ) :
    sodAltSeq.inputLen n = Fintype.card (SoDAltVar (n + 1)) := rfl

public theorem sodAltSeq_eq_mkProblemSeq :
    sodAltSeq = mkProblemSeq (fun n => sodAltProblem (n + 1)) := rfl

/-- Depth-`≤ ptrBits n` reduction `sodProblem n → sodAltProblem n`. -/
public def sodToSodAltFormulation (n : ℕ) [NeZero n] :
    Formulation (sodProblem n) (sodAltProblem n) where
  f
    | Sum.inl u =>
      (dtCombineBits fun t : Fin (ptrBits n) =>
        DecisionTree.node (u, t) (DecisionTree.leaf false) (DecisionTree.leaf true)).map
        fun bs => (decodeOpt n bs).isSome
    | Sum.inr (u, b) =>
      (dtCombineBits fun t : Fin (ptrBits n) =>
        DecisionTree.node (u, t) (DecisionTree.leaf false) (DecisionTree.leaf true)).map
        fun bs => bitOfNat (finBits n)
          ((decodeOpt n bs).getD ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩).val b
  g u := DecisionTree.leaf u
  correct x u hu := by
    have hev_a : ∀ v : Fin n × Fin n,
        sodAltActive (fun j => (match j with
          | Sum.inl w =>
            (dtCombineBits fun t : Fin (ptrBits n) =>
              DecisionTree.node (w, t) (DecisionTree.leaf false) (DecisionTree.leaf true)).map
              fun bs => (decodeOpt n bs).isSome
          | Sum.inr (w, b) =>
            (dtCombineBits fun t : Fin (ptrBits n) =>
              DecisionTree.node (w, t) (DecisionTree.leaf false) (DecisionTree.leaf true)).map
              fun bs => bitOfNat (finBits n)
                ((decodeOpt n bs).getD ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩).val b).eval x) v =
        (sodSucc x v).isSome := fun v => by
      simp only [sodAltActive, sodSucc_eq_decodeOpt]
      simp only [DecisionTree.eval_map, eval_dtCombineBits]
      congr 2; funext t
      simp only [DecisionTree.eval_node, DecisionTree.eval_leaf]
      cases x (v, t) <;> rfl
    have hev_s : ∀ (v : Fin n × Fin n) (k : Fin n),
        sodSucc x v = some k →
        sodAltSucc (fun j => (match j with
          | Sum.inl w =>
            (dtCombineBits fun t : Fin (ptrBits n) =>
              DecisionTree.node (w, t) (DecisionTree.leaf false) (DecisionTree.leaf true)).map
              fun bs => (decodeOpt n bs).isSome
          | Sum.inr (w, b) =>
            (dtCombineBits fun t : Fin (ptrBits n) =>
              DecisionTree.node (w, t) (DecisionTree.leaf false) (DecisionTree.leaf true)).map
              fun bs => bitOfNat (finBits n)
                ((decodeOpt n bs).getD ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩).val b).eval x) v =
        k := fun v k hk => by
      simp only [sodAltSucc, decodeFin_eq_dite]
      have hbits : (fun b : Fin (finBits n) =>
          ((dtCombineBits fun t : Fin (ptrBits n) =>
            DecisionTree.node (v, t) (DecisionTree.leaf false) (DecisionTree.leaf true)).map
            fun bs => bitOfNat (finBits n)
              ((decodeOpt n bs).getD ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩).val b).eval x) =
          fun b => bitOfNat (finBits n) k.val b := by
        funext b
        simp only [DecisionTree.eval_map, eval_dtCombineBits]
        have hfun : (fun t : Fin (ptrBits n) =>
            (DecisionTree.node (v, t) (DecisionTree.leaf false) (DecisionTree.leaf true)).eval x) =
            fun t => x (v, t) := by
          funext t; simp only [DecisionTree.eval_node, DecisionTree.eval_leaf]
          cases x (v, t) <;> rfl
        rw [hfun]
        change bitOfNat (finBits n) ((sodSucc x v).getD _).val b = _
        rw [hk]; rfl
      rw [hbits]
      have hlt : k.val < 2 ^ finBits n := lt_of_lt_of_le k.isLt (le_two_pow_finBits n)
      simp [decodeNat_bitOfNat hlt, k.isLt]
    simp only [sodProblem_rel, sodAltProblem, DecisionTree.eval_leaf] at hu ⊢
    simp only [sodRel_iff, sodActive_iff]
    rcases hu with ⟨h1, h2, hna⟩ | ⟨hl, ha⟩ | ⟨hlt, ha, hna⟩
    · rw [hev_a] at hna
      exact Or.inl ⟨h1, h2, by simp [hna]⟩
    · rw [hev_a] at ha
      exact Or.inr (Or.inl ⟨hl, by simp [ha]⟩)
    · rw [hev_a] at ha hna
      cases hsu : sodSucc x u with
      | none => simp [hsu] at ha
      | some k =>
        rw [hev_s u k hsu] at hna
        exact Or.inr (Or.inr ⟨hlt, k, rfl, by simp [hna]⟩)

public theorem sodToSodAltFormulation_hasDepth (n : ℕ) [NeZero n] :
    (sodToSodAltFormulation n).HasDepth (ptrBits n) := by
  refine ⟨fun j => ?_, fun _ => by simp [sodToSodAltFormulation, DecisionTree.depth_leaf]⟩
  cases j with
  | inl u =>
    simp only [sodToSodAltFormulation, DecisionTree.depth_map]
    refine le_trans (depth_dtCombineBits_le _ (d := 1) fun _ => by
      simp [DecisionTree.depth_node, DecisionTree.depth_leaf]) (by simp)
  | inr ub =>
    rcases ub with ⟨u, b⟩
    simp only [sodToSodAltFormulation, DecisionTree.depth_map]
    refine le_trans (depth_dtCombineBits_le _ (d := 1) fun _ => by
      simp [DecisionTree.depth_node, DecisionTree.depth_leaf]) (by simp)

/-- Depth-`≤ 1 + finBits n` reduction `sodAltProblem n → sodProblem n`. -/
public def sodAltToSodFormulation (n : ℕ) [NeZero n] :
    Formulation (sodAltProblem n) (sodProblem n) where
  f := fun (u, t) =>
    DecisionTree.node (Sum.inl u)
      (DecisionTree.leaf (encodeOpt n (ptrBits n) none t))
      ((dtCombineBits fun b : Fin (finBits n) =>
        DecisionTree.node (Sum.inr (u, b)) (DecisionTree.leaf false) (DecisionTree.leaf true)).map
        fun bs => encodeOpt n (ptrBits n) (some (decodeFin n bs)) t)
  g u := DecisionTree.leaf u
  correct x u hu := by
    have hev_s : ∀ v : Fin n × Fin n,
        sodSucc (fun p => (DecisionTree.node (Sum.inl p.1)
          (DecisionTree.leaf (encodeOpt n (ptrBits n) none p.2))
          ((dtCombineBits fun b : Fin (finBits n) =>
            DecisionTree.node (Sum.inr (p.1, b)) (DecisionTree.leaf false)
              (DecisionTree.leaf true)).map
            fun bs => encodeOpt n (ptrBits n) (some (decodeFin n bs)) p.2)).eval x) v =
        if sodAltActive x v = true then some (sodAltSucc x v) else none := fun v => by
      simp only [sodSucc_eq_decodeOpt]
      by_cases ha : sodAltActive x v = true
      · rw [ite_eq_left ha]
        have ha' : x (Sum.inl v) = true := ha
        dsimp only [sodAltSucc]
        have hbits : (fun t : Fin (ptrBits n) =>
            (DecisionTree.node (Sum.inl v)
              (DecisionTree.leaf (encodeOpt n (ptrBits n) none t))
              ((dtCombineBits fun b : Fin (finBits n) =>
                DecisionTree.node (Sum.inr (v, b)) (DecisionTree.leaf false)
                  (DecisionTree.leaf true)).map
                fun bs => encodeOpt n (ptrBits n) (some (decodeFin n bs)) t)).eval x) =
            fun t =>
              encodeOpt n (ptrBits n) (some (decodeFin n fun b => x (Sum.inr (v, b)))) t := by
          funext t
          simp only [DecisionTree.eval_node, ha', Bool.cond_true, DecisionTree.eval_map,
            eval_dtCombineBits]
          congr 3; funext b
          simp only [DecisionTree.eval_leaf]
          cases x (Sum.inr (v, b)) <;> rfl
        rw [hbits, decodeOpt_encodeOpt (lt_two_pow_ptrBits n)]
      · rw [ite_eq_right ha]
        have hfa : x (Sum.inl v) = false := Bool.eq_false_iff.mpr ha
        have hbits : (fun t : Fin (ptrBits n) =>
            (DecisionTree.node (Sum.inl v)
              (DecisionTree.leaf (encodeOpt n (ptrBits n) none t))
              ((dtCombineBits fun b : Fin (finBits n) =>
                DecisionTree.node (Sum.inr (v, b)) (DecisionTree.leaf false)
                  (DecisionTree.leaf true)).map
                fun bs => encodeOpt n (ptrBits n) (some (decodeFin n bs)) t)).eval x) =
            fun t => encodeOpt n (ptrBits n) none t := by
          funext t
          simp only [DecisionTree.eval_node, hfa, Bool.cond_false, DecisionTree.eval_leaf]
        rw [hbits, decodeOpt_encodeOpt (lt_two_pow_ptrBits n)]
    simp only [sodProblem_rel, sodAltProblem, DecisionTree.eval_leaf] at hu ⊢
    simp only [sodRel_iff, sodActive_iff] at hu
    unfold sodAltRel
    rcases hu with ⟨h1, h2, hna⟩ | ⟨hl, ha⟩ | ⟨hlt, k, hs, hna⟩
    · rw [hev_s] at hna
      cases h : sodAltActive x u with
      | false => exact Or.inl ⟨h1, h2, rfl⟩
      | true => simp [h] at hna
    · rw [hev_s] at ha
      cases h : sodAltActive x u with
      | true => exact Or.inr (Or.inl ⟨hl, rfl⟩)
      | false => simp [h] at ha
    · rw [hev_s] at hs hna
      cases h : sodAltActive x u with
      | false => simp [h] at hs
      | true =>
        simp only [h, ↓reduceIte, Option.some.injEq] at hs
        subst hs
        cases h2 : sodAltActive x (⟨u.1.val + 1, hlt⟩, sodAltSucc x u) with
        | false => exact Or.inr (Or.inr ⟨hlt, rfl, h2⟩)
        | true => simp [h2] at hna

public theorem sodAltToSodFormulation_hasDepth (n : ℕ) [NeZero n] :
    (sodAltToSodFormulation n).HasDepth (1 + finBits n) := by
  refine ⟨fun p => ?_, fun _ => by simp [sodAltToSodFormulation, DecisionTree.depth_leaf]⟩
  rcases p with ⟨u, t⟩
  simp only [sodAltToSodFormulation, DecisionTree.depth_node, DecisionTree.depth_leaf,
    DecisionTree.depth_map]
  have h1 := depth_dtCombineBits_le (fun b : Fin (finBits n) =>
    DecisionTree.node (Sum.inr (u, b) : SoDAltVar n)
      (DecisionTree.leaf false) (DecisionTree.leaf true))
    (d := 1) (fun _ => by simp [DecisionTree.depth_node, DecisionTree.depth_leaf])
  simp only [mul_one] at h1
  omega

/-- `sodAltSeq ∈ InTFNPdt`. -/
public theorem inTFNPdt_sodAltSeq : InTFNPdt sodAltSeq := by
  classical
  refine ⟨3, 1, fun n (u : Fin (n + 1) × Fin (n + 1)) => ?_⟩
  let N := n + 1
  let e : Fin (sodAltSeq.inputLen n) ≃ SoDAltVar N :=
    (Fintype.equivFin (SoDAltVar N)).symm
  let Traw : DecisionTree (SoDAltVar N) Bool :=
    if h00 : u.1.val = 0 ∧ u.2.val = 0 then
      DecisionTree.node (Sum.inl u) (DecisionTree.leaf true)
        (if hlt : u.1.val + 1 < N then
          (dtCombineBits fun t : Fin (finBits N) =>
            DecisionTree.node (Sum.inr (u, t)) (DecisionTree.leaf false)
              (DecisionTree.leaf true)).bind
            fun bs => DecisionTree.node (Sum.inl (⟨u.1.val + 1, hlt⟩, decodeFin N bs))
              (DecisionTree.leaf true) (DecisionTree.leaf false)
        else DecisionTree.leaf true)
    else if hlt : u.1.val + 1 < N then
      DecisionTree.node (Sum.inl u) (DecisionTree.leaf false)
        ((dtCombineBits fun t : Fin (finBits N) =>
          DecisionTree.node (Sum.inr (u, t)) (DecisionTree.leaf false)
            (DecisionTree.leaf true)).bind
          fun bs => DecisionTree.node (Sum.inl (⟨u.1.val + 1, hlt⟩, decodeFin N bs))
            (DecisionTree.leaf true) (DecisionTree.leaf false))
    else
      DecisionTree.node (Sum.inl u) (DecisionTree.leaf false) (DecisionTree.leaf true)
  refine ⟨dtRenameVars e.symm Traw, ?_, fun x => ?_⟩
  · rw [depth_dtRenameVars, pow_one]
    have hfb : finBits N ≤ Nat.clog 2 (sodAltSeq.inputLen n + 2) := by
      have hcard : N ≤ sodAltSeq.inputLen n + 2 := by
        have h1 : sodAltSeq.inputLen n = N * N + N * N * finBits N := by
          simp [sodAltSeq, mkProblemSeq_inputLen, N,
            Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
        nlinarith [show 1 ≤ N by omega]
      exact Nat.clog_mono_right 2 hcard
    have hB1 : 1 ≤ Nat.clog 2 (sodAltSeq.inputLen n + 2) := Nat.clog_pos (by decide) (by omega)
    have hstep_d : ∀ (hlt : u.1.val + 1 < N),
        ((dtCombineBits fun t : Fin (finBits N) =>
          DecisionTree.node (Sum.inr (u, t) : SoDAltVar N) (DecisionTree.leaf false)
            (DecisionTree.leaf true)).bind
          fun bs => DecisionTree.node
            (Sum.inl (⟨u.1.val + 1, hlt⟩, decodeFin N bs) : SoDAltVar N)
            (DecisionTree.leaf true) (DecisionTree.leaf false)).depth ≤ finBits N + 1 :=
      fun hlt => by
      refine le_trans (DecisionTree.depth_bind_le _ _ (d := 1) fun _ => by
        simp [DecisionTree.depth_node, DecisionTree.depth_leaf]) ?_
      have h1 := depth_dtCombineBits_le (fun t : Fin (finBits N) =>
        DecisionTree.node (Sum.inr (u, t) : SoDAltVar N)
          (DecisionTree.leaf false) (DecisionTree.leaf true))
        (d := 1) (fun _ => by simp [DecisionTree.depth_node, DecisionTree.depth_leaf])
      simp only [mul_one] at h1; omega
    dsimp only [Traw]
    by_cases h00 : u.1.val = 0 ∧ u.2.val = 0
    · rw [dite_eq_left h00]
      by_cases hlt : u.1.val + 1 < N
      · rw [dite_eq_left hlt]
        simp only [DecisionTree.depth_node, DecisionTree.depth_leaf]
        have := hstep_d hlt; omega
      · rw [dite_eq_right hlt]
        simp only [DecisionTree.depth_node, DecisionTree.depth_leaf]; omega
    · rw [dite_eq_right h00]
      by_cases hlt : u.1.val + 1 < N
      · rw [dite_eq_left hlt]
        simp only [DecisionTree.depth_node, DecisionTree.depth_leaf]
        have := hstep_d hlt; omega
      · rw [dite_eq_right hlt]
        simp only [DecisionTree.depth_node, DecisionTree.depth_leaf]; omega
  · rw [eval_dtRenameVars]
    change Traw.eval (x ∘ e.symm) = true ↔ sodAltRel (x ∘ e.symm) u
    set y := x ∘ e.symm
    have hbits : (dtCombineBits fun t : Fin (finBits N) =>
        DecisionTree.node (Sum.inr (u, t)) (DecisionTree.leaf false)
          (DecisionTree.leaf true)).eval y =
        fun t => y (Sum.inr (u, t)) := by
      rw [eval_dtCombineBits]; funext t
      simp only [DecisionTree.eval_node, DecisionTree.eval_leaf]
      cases y (Sum.inr (u, t)) <;> rfl
    dsimp only [Traw]
    unfold sodAltRel sodAltActive sodAltSucc
    by_cases h00 : u.1.val = 0 ∧ u.2.val = 0
    · rw [dite_eq_left h00]
      by_cases hlt : u.1.val + 1 < N
      · rw [dite_eq_left hlt]
        simp only [DecisionTree.eval_node, DecisionTree.eval_leaf, DecisionTree.eval_bind, hbits]
        cases hy : y (Sum.inl u) with
        | false => simp [h00]
        | true =>
          simp only [Bool.cond_true]
          cases h2 : y (Sum.inl (⟨u.1.val + 1, hlt⟩, decodeFin N fun t => y (Sum.inr (u, t)))) with
          | false =>
            simp only [Bool.cond_false, true_iff]
            exact Or.inr (Or.inr ⟨hlt, trivial, h2⟩)
          | true =>
            simp only [Bool.cond_true, Bool.false_eq_true, false_iff, not_or]
            refine ⟨fun h => Bool.noConfusion h.2.2, fun h => by omega, ?_⟩
            rintro ⟨hlt', _, h⟩
            have heq : (⟨u.1.val + 1, hlt'⟩ : Fin N) = ⟨u.1.val + 1, hlt⟩ := rfl
            rw [heq, h2] at h
            exact Bool.noConfusion h
      · rw [dite_eq_right hlt]
        have hlast : u.1.val + 1 = N := by have := u.1.isLt; omega
        simp only [DecisionTree.eval_node, DecisionTree.eval_leaf]
        cases hy : y (Sum.inl u) with
        | false => simp [h00]
        | true =>
          simp only [Bool.cond_true, true_iff]
          exact Or.inr (Or.inl ⟨hlast, trivial⟩)
    · rw [dite_eq_right h00]
      by_cases hlt : u.1.val + 1 < N
      · rw [dite_eq_left hlt]
        simp only [DecisionTree.eval_node, DecisionTree.eval_leaf, DecisionTree.eval_bind, hbits]
        cases hy : y (Sum.inl u) with
        | false =>
          simp only [Bool.cond_false, Bool.false_eq_true, false_iff, not_or]
          exact ⟨fun h => h00 ⟨h.1, h.2.1⟩, fun h => by simp at h, fun ⟨_, h, _⟩ => by simp at h⟩
        | true =>
          simp only [Bool.cond_true]
          cases h2 : y (Sum.inl (⟨u.1.val + 1, hlt⟩, decodeFin N fun t => y (Sum.inr (u, t)))) with
          | false =>
            simp only [Bool.cond_false, true_iff]
            exact Or.inr (Or.inr ⟨hlt, trivial, h2⟩)
          | true =>
            simp only [Bool.cond_true, Bool.false_eq_true, false_iff, not_or]
            refine ⟨fun h => Bool.noConfusion h.2.2, fun h => by omega, ?_⟩
            rintro ⟨hlt', _, h⟩
            have heq : (⟨u.1.val + 1, hlt'⟩ : Fin N) = ⟨u.1.val + 1, hlt⟩ := rfl
            rw [heq, h2] at h
            exact Bool.noConfusion h
      · rw [dite_eq_right hlt]
        simp only [DecisionTree.eval_node, DecisionTree.eval_leaf]
        have hlast : u.1.val + 1 = N := by have := u.1.isLt; omega
        cases hy : y (Sum.inl u) with
        | false =>
          simp only [Bool.cond_false, Bool.false_eq_true, false_iff, not_or]
          exact ⟨fun h => h00 ⟨h.1, h.2.1⟩, fun h => by simp at h, fun ⟨h, _, _⟩ => hlt h⟩
        | true =>
          simp only [Bool.cond_true, true_iff]
          exact Or.inr (Or.inl ⟨hlast, trivial⟩)

/-- `sodAltSeq ∈ PLS^{dt}`. -/
public theorem plsDt_sodAltSeq : PLSdt sodAltSeq := by
  classical
  refine ⟨inTFNPdt_sodAltSeq, 12, 1, fun n => ?_⟩
  let N := n + 1
  let F1 := (sodAltProblem N).ofReindexFormulation (Fintype.equivFin (SoDAltVar N)).symm
  let F2 := sodAltToSodFormulation N
  let F3 := (sodProblem N).toReindexFormulation (Fintype.equivFin (SoDVar N)).symm
  let F : Formulation (sodAltSeq.problem n) (sodSeq.problem n) := (F1.comp F2).comp F3
  have hF1 : F1.HasDepth 1 :=
    ⟨fun _ => by simp [F1, TotalSearchProblem.ofReindexFormulation_f,
        DecisionTree.depth_node, DecisionTree.depth_leaf],
     fun _ => by simp [F1, TotalSearchProblem.ofReindexFormulation_g, DecisionTree.depth_leaf]⟩
  have hF2 : F2.HasDepth (1 + finBits N) := sodAltToSodFormulation_hasDepth N
  have hF3 : F3.HasDepth 1 :=
    ⟨fun _ => by simp [F3, TotalSearchProblem.toReindexFormulation_f,
        DecisionTree.depth_node, DecisionTree.depth_leaf],
     fun _ => by simp [F3, TotalSearchProblem.toReindexFormulation_g, DecisionTree.depth_leaf]⟩
  have h12 : (F1.comp F2).HasDepth (2 + finBits N) := by
    have := Formulation.comp_hasDepth hF1 hF2
    exact ⟨fun j => le_trans (this.1 j) (by omega), fun o => le_trans (this.2 o) (by omega)⟩
  have hFd : F.HasDepth (4 + 2 * finBits N) := by
    have := Formulation.comp_hasDepth h12 hF3
    exact ⟨fun j => le_trans (this.1 j) (by omega), fun o => le_trans (this.2 o) (by omega)⟩
  have hB_ge_N : N ≤ sodAltSeq.inputLen n + 2 := by
    have hcard : sodAltSeq.inputLen n = N * N + N * N * finBits N := by
      simp [sodAltSeq, mkProblemSeq_inputLen, N,
        Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith [show 1 ≤ N by omega]
  set B := Nat.clog 2 (sodAltSeq.inputLen n + 2)
  have hB1 : 1 ≤ B := Nat.clog_pos (by decide) (by omega)
  have hfb_le : finBits N ≤ B := Nat.clog_mono_right 2 hB_ge_N
  have hclog_sod : Nat.clog 2 (Fintype.card (Fin (sodSeq.inputLen n))) ≤ 3 * B + 3 := by
    have hcard : Fintype.card (Fin (sodSeq.inputLen n)) = N * N * ptrBits N := by
      simp [sodSeq_inputLen, N, Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have hNle : N ≤ 2 ^ B := le_trans hB_ge_N (Nat.le_pow_clog (by decide) _)
    have hpble : ptrBits N ≤ 2 * 2 ^ B := by
      have : ptrBits N ≤ N + 1 :=
        (Nat.clog_le_iff_le_pow (by decide)).mpr (le_of_lt Nat.lt_two_pow_self)
      have := Nat.two_pow_pos B; omega
    have hle : N * N * ptrBits N ≤ 2 ^ (3 * B + 3) := by
      calc N * N * ptrBits N ≤ 2 ^ B * 2 ^ B * (2 * 2 ^ B) :=
            Nat.mul_le_mul (Nat.mul_le_mul hNle hNle) hpble
        _ = 2 * 2 ^ (3 * B) := by
            have : 2 ^ B * 2 ^ B * 2 ^ B = 2 ^ (3 * B) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            linarith [this]
        _ ≤ 2 ^ (3 * B + 3) := by rw [pow_add]; nlinarith [Nat.two_pow_pos (3 * B)]
    exact (Nat.clog_le_iff_le_pow (by decide)).mpr hle
  have hFc : F.complexity ≤ 12 * B ^ 1 := by
    have hdepth : F.depth ≤ 4 + 2 * finBits N := F.depth_le_iff.mpr hFd
    simp only [Formulation.complexity_eq_add_depth]
    rw [pow_one]; omega
  exact le_trans (dtComplexity_le F) hFc

/-- Transfer `PPADSdt sodAltSeq → PPADSdt sodSeq` via `sodToSodAltFormulation`. -/
public theorem ppadsDt_sodSeq_of_sodAltSeq (h : PPADSdt sodAltSeq) : PPADSdt sodSeq := by
  classical
  rcases h with ⟨_, C, k, hC⟩
  refine ⟨inTFNPdt_sodSeq, (8 * C + 8) * 4 ^ k, k + 1, fun n => ?_⟩
  let N := n + 1
  obtain ⟨m, F_alt, hF_alt⟩ := exists_formulation_of_dtComplexity_le (hC n)
  let F1 := (sodProblem N).ofReindexFormulation (Fintype.equivFin (SoDVar N)).symm
  let F2 := sodToSodAltFormulation N
  let F3 := (sodAltProblem N).toReindexFormulation (Fintype.equivFin (SoDAltVar N)).symm
  let Fbridge : Formulation (sodSeq.problem n) (sodAltSeq.problem n) := (F1.comp F2).comp F3
  have hF1 : F1.HasDepth 1 :=
    ⟨fun _ => by simp [F1, TotalSearchProblem.ofReindexFormulation_f,
        DecisionTree.depth_node, DecisionTree.depth_leaf],
     fun _ => by simp [F1, TotalSearchProblem.ofReindexFormulation_g, DecisionTree.depth_leaf]⟩
  have hF2 : F2.HasDepth (ptrBits N) := sodToSodAltFormulation_hasDepth N
  have hF3 : F3.HasDepth 1 :=
    ⟨fun _ => by simp [F3, TotalSearchProblem.toReindexFormulation_f,
        DecisionTree.depth_node, DecisionTree.depth_leaf],
     fun _ => by simp [F3, TotalSearchProblem.toReindexFormulation_g, DecisionTree.depth_leaf]⟩
  have h12 : (F1.comp F2).HasDepth (ptrBits N + 1) := by
    have := Formulation.comp_hasDepth hF1 hF2
    exact ⟨fun j => le_trans (this.1 j) (by omega), fun o => le_trans (this.2 o) (by omega)⟩
  have hbr : Fbridge.HasDepth (2 * (ptrBits N + 1)) := by
    have := Formulation.comp_hasDepth h12 hF3
    exact ⟨fun j => le_trans (this.1 j) (by omega), fun o => le_trans (this.2 o) (by omega)⟩
  let F : Formulation (sodSeq.problem n) (solSeq.problem m) := Fbridge.comp F_alt
  have hFd : F.HasDepth ((F_alt.depth + 1) * (2 * (ptrBits N + 1))) := by
    have h1 := Formulation.comp_hasDepth hbr (F_alt.depth_le_iff.mp le_rfl)
    have hm : F_alt.depth * (2 * (ptrBits N + 1)) + 2 * (ptrBits N + 1) =
        (F_alt.depth + 1) * (2 * (ptrBits N + 1)) := by ring
    exact hm ▸ h1
  set Bs := Nat.clog 2 (sodSeq.inputLen n + 2)
  set Ba := Nat.clog 2 (sodAltSeq.inputLen n + 2)
  have hBs1 : 1 ≤ Bs := Nat.clog_pos (by decide) (by omega)
  have hcard_s : sodSeq.inputLen n = N * N * ptrBits N := by
    simp [sodSeq_inputLen, N, Fintype.card_prod, Fintype.card_fin]
  have hcard_a : sodAltSeq.inputLen n = N * N + N * N * finBits N := by
    simp [sodAltSeq, mkProblemSeq_inputLen, N,
      Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hpb_ge1 : 1 ≤ ptrBits N := Nat.clog_pos (by decide) (by omega)
  have hfb_le_pb : finBits N ≤ ptrBits N := Nat.clog_mono_right 2 (by omega)
  have hBa_le : Ba ≤ 4 * Bs := by
    have hle : sodAltSeq.inputLen n + 2 ≤ 2 * (sodSeq.inputLen n + 2) := by
      rw [hcard_a, hcard_s]
      have : N * N ≤ N * N * ptrBits N := Nat.le_mul_of_pos_right _ hpb_ge1
      have : N * N * finBits N ≤ N * N * ptrBits N := Nat.mul_le_mul_left _ hfb_le_pb
      omega
    have hpow : 2 * (sodSeq.inputLen n + 2) ≤ 2 ^ (Bs + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide) _)
    have h1 : Ba ≤ Bs + 1 := (Nat.clog_le_iff_le_pow (by decide)).mpr (le_trans hle hpow)
    omega
  have hpb_le : ptrBits N + 1 ≤ 2 * Bs := by
    have hN1 : N + 1 ≤ sodSeq.inputLen n + 2 := by
      rw [hcard_s]
      have : N ≤ N * N := Nat.le_mul_self N
      have : N * N ≤ N * N * ptrBits N := Nat.le_mul_of_pos_right _ hpb_ge1
      omega
    have h1 : ptrBits N ≤ Bs := Nat.clog_mono_right 2 hN1
    omega
  have hBa_pow : Ba ^ k ≤ 4 ^ k * Bs ^ k := by
    calc Ba ^ k ≤ (4 * Bs) ^ k := Nat.pow_le_pow_left hBa_le k
      _ = 4 ^ k * Bs ^ k := mul_pow 4 Bs k
  have hFalt_Bs : F_alt.complexity ≤ C * 4 ^ k * Bs ^ k := by
    calc F_alt.complexity ≤ C * Ba ^ k := hF_alt
      _ ≤ C * (4 ^ k * Bs ^ k) := Nat.mul_le_mul_left C hBa_pow
      _ = C * 4 ^ k * Bs ^ k := by ring
  have hdepth : F.depth ≤ (F_alt.depth + 1) * (2 * (ptrBits N + 1)) := F.depth_le_iff.mpr hFd
  have hFd_le : F_alt.depth ≤ F_alt.complexity := by
    simp only [Formulation.complexity_eq_add_depth]; omega
  have hclog_le : Nat.clog 2 (Fintype.card (Fin (solSeq.inputLen m))) ≤ F_alt.complexity := by
    simp only [Formulation.complexity_eq_add_depth]; omega
  have h4k1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
  have hBsk1 : 1 ≤ Bs ^ k := Nat.one_le_pow k Bs hBs1
  have hBsk_le : Bs ^ k ≤ Bs ^ (k + 1) := Nat.pow_le_pow_right hBs1 (by omega)
  have hprod : (F_alt.depth + 1) * (2 * (ptrBits N + 1)) ≤
      (4 * C + 4) * 4 ^ k * Bs ^ (k + 1) := by
    have h1 : F_alt.depth + 1 ≤ (C + 1) * 4 ^ k * Bs ^ k := by
      have : 1 ≤ 4 ^ k * Bs ^ k := Nat.mul_pos h4k1 hBsk1
      nlinarith
    have h2 : 2 * (ptrBits N + 1) ≤ 4 * Bs := by omega
    calc (F_alt.depth + 1) * (2 * (ptrBits N + 1))
        ≤ ((C + 1) * 4 ^ k * Bs ^ k) * (4 * Bs) := Nat.mul_le_mul h1 h2
      _ = (4 * C + 4) * 4 ^ k * Bs ^ (k + 1) := by rw [pow_succ]; ring
  have hcomp : F.complexity ≤ (8 * C + 8) * 4 ^ k * Bs ^ (k + 1) := by
    simp only [Formulation.complexity_eq_add_depth]
    have hclog_Bs : Nat.clog 2 (Fintype.card (Fin (solSeq.inputLen m))) ≤
        C * 4 ^ k * Bs ^ (k + 1) :=
      le_trans (le_trans hclog_le hFalt_Bs) (Nat.mul_le_mul_left _ hBsk_le)
    nlinarith
  exact le_trans (dtComplexity_le F) hcomp


/-- Sequence a list of `Unit`-valued decision trees into a single tree. -/
@[expose] public def dtSeqUnit {ι : Type*} : List (DecisionTree ι Unit) → DecisionTree ι Unit
  | [] => DecisionTree.leaf ()
  | T :: Ts => T.bind fun _ => dtSeqUnit Ts

public theorem dtSeqUnit_nil {ι : Type*} :
    dtSeqUnit ([] : List (DecisionTree ι Unit)) = DecisionTree.leaf () := rfl

public theorem dtSeqUnit_cons {ι : Type*} (T : DecisionTree ι Unit)
    (Ts : List (DecisionTree ι Unit)) :
    dtSeqUnit (T :: Ts) = T.bind fun _ => dtSeqUnit Ts := rfl

public theorem depth_dtSeqUnit_le {ι : Type*} :
    ∀ (Ts : List (DecisionTree ι Unit)) (d : ℕ),
      (∀ T ∈ Ts, T.depth ≤ d) → (dtSeqUnit Ts).depth ≤ Ts.length * d
  | [], _, _ => by simp [dtSeqUnit, DecisionTree.depth_leaf]
  | T :: Ts, d, h => by
    simp only [dtSeqUnit, List.length_cons]
    refine le_trans (DecisionTree.depth_bind_le T _ (d := Ts.length * d) fun _ =>
      depth_dtSeqUnit_le Ts d fun U hU => h U (List.mem_cons_of_mem T hU)) ?_
    have hT := h T List.mem_cons_self
    have : (Ts.length + 1) * d = Ts.length * d + d := Nat.succ_mul Ts.length d
    omega


/-- Helper: `dtSeqUnit` leaf decomposition (every leaf of `dtSeqUnit Ts` passes through a leaf of
every `T ∈ Ts`, and every variable assigned in the final leaf was either already assigned in `acc`
or assigned by some `T ∈ Ts`). -/
public theorem dtPartialLeavesAux_seqUnit_step {ι : Type*} [DecidableEq ι]
    (T : DecisionTree ι Unit) (Ts : List (DecisionTree ι Unit)) (acc q : PartialAssign ι) :
    (q, ()) ∈ dtPartialLeavesAux acc (dtSeqUnit (T :: Ts)) →
    ∃ mid : PartialAssign ι,
      (mid, ()) ∈ dtPartialLeavesAux acc T ∧ (q, ()) ∈ dtPartialLeavesAux mid (dtSeqUnit Ts) := by
  have hbind : ∀ (U : DecisionTree ι Unit) (f : Unit → DecisionTree ι Unit)
      (a₀ q : PartialAssign ι),
      (q, ()) ∈ dtPartialLeavesAux a₀ (U.bind f) →
      ∃ mid, (mid, ()) ∈ dtPartialLeavesAux a₀ U ∧ (q, ()) ∈ dtPartialLeavesAux mid (f ()) := by
    intro U f
    induction U with
    | leaf u =>
      intro a₀ q hq
      cases u
      exact ⟨a₀, by simp [dtPartialLeavesAux_leaf],
        by simpa [DecisionTree.bind] using hq⟩
    | node i l r ihl ihr =>
      intro a₀ q hq
      simp only [DecisionTree.bind, dtPartialLeavesAux_node] at hq ⊢
      cases ha : a₀ i with
      | some c =>
        rw [ha] at hq
        cases c with
        | false => exact ihl a₀ q hq
        | true => exact ihr a₀ q hq
      | none =>
        rw [ha, List.mem_append] at hq
        rcases hq with hl | hr
        · obtain ⟨mid, h1, h2⟩ := ihl _ q hl; exact ⟨mid, List.mem_append.mpr (Or.inl h1), h2⟩
        · obtain ⟨mid, h1, h2⟩ := ihr _ q hr; exact ⟨mid, List.mem_append.mpr (Or.inr h1), h2⟩
  exact hbind T (fun _ => dtSeqUnit Ts) acc q


/-- Elementary exponential-beats-polynomial bound: `A * (⌈log₂ N⌉ + 1)^p < N` for large `N`. -/
public theorem exists_pow_gt_poly_log (A p : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, A * (Nat.clog 2 N + 1) ^ p < N := by
  have hlin : ∀ m ≥ 4, 2 * m + 3 < 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ k hk ihk => rw [pow_succ']; omega
  have hpow : ∀ (e C : ℕ), ∃ E₀ : ℕ, ∀ E ≥ E₀, C * (E + 2) ^ e < 2 ^ E := by
    intro e
    induction e with
    | zero =>
      intro C
      refine ⟨C + 2, fun E hE => ?_⟩
      simp only [pow_zero, mul_one]
      exact lt_of_lt_of_le (by omega) (le_of_lt Nat.lt_two_pow_self)
    | succ e ih =>
      intro C
      obtain ⟨E₁, hE₁⟩ := ih (C * 2 ^ e)
      refine ⟨max (2 * E₁ + 4) 10, fun E hE => ?_⟩
      let F := E / 2
      have hF_ge : E₁ ≤ F := by omega
      have hF4 : 4 ≤ F := by omega
      have hEF_ge : F ≤ E - F := by omega
      have h1 : C * 2 ^ e * (F + 2) ^ e < 2 ^ F := hE₁ F hF_ge
      have h2 : E + 2 ≤ 2 * (F + 2) := by omega
      have hleft : C * (E + 2) ^ e < 2 ^ F := by
        calc C * (E + 2) ^ e ≤ C * (2 * (F + 2)) ^ e :=
              Nat.mul_le_mul_left C (Nat.pow_le_pow_left h2 e)
          _ = C * (2 ^ e * (F + 2) ^ e) := by rw [mul_pow]
          _ = C * 2 ^ e * (F + 2) ^ e := by ring
          _ < 2 ^ F := h1
      have hright : E + 2 < 2 ^ (E - F) := by
        have hF_lt : 2 * F + 3 < 2 ^ F := hlin F hF4
        have hEF_le : 2 ^ F ≤ 2 ^ (E - F) := Nat.pow_le_pow_right (by decide) hEF_ge
        omega
      have hsplit : 2 ^ F * 2 ^ (E - F) = 2 ^ E := by rw [← pow_add]; congr 1; omega
      calc C * (E + 2) ^ (e + 1) = (C * (E + 2) ^ e) * (E + 2) := by rw [pow_succ]; ring
        _ ≤ 2 ^ F * (E + 2) := Nat.mul_le_mul_right _ (le_of_lt hleft)
        _ < 2 ^ F * 2 ^ (E - F) := Nat.mul_lt_mul_of_pos_left hright (Nat.two_pow_pos F)
        _ = 2 ^ E := hsplit
  obtain ⟨E₀, hE₀⟩ := hpow p A
  refine ⟨2 ^ (E₀ + 1), fun N hN => ?_⟩
  have hclog_ge : E₀ + 1 ≤ Nat.clog 2 N := by
    by_contra hlt
    have h1 : Nat.clog 2 N ≤ E₀ := by omega
    have h2 : N ≤ 2 ^ E₀ := (Nat.clog_le_iff_le_pow (by decide)).mp h1
    have h3 : 2 ^ E₀ < 2 ^ (E₀ + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self E₀)
    omega
  set E := Nat.clog 2 N - 1
  have hE_ge : E₀ ≤ E := by omega
  have hE_lt_N : 2 ^ E < N := by
    by_contra hge
    have hle : N ≤ 2 ^ E := by omega
    have hclog_le : Nat.clog 2 N ≤ E := (Nat.clog_le_iff_le_pow (by decide)).mpr hle
    omega
  have hEq : Nat.clog 2 N + 1 = E + 2 := by omega
  rw [hEq]
  exact lt_trans (hE₀ E hE_ge) hE_lt_N


end

end Papers.arxiv_2205_02168
