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

public import Papers.arxiv_2205_02168.GlueabilityUEOPL

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Active-Bit `EOPL*` Problem, `EOPL^{dt}` Membership, and Adversary Lower Bound (Section 7.3)

Formalizes the active-bit variant `EOPL*` (`eoplStarProblem`, `eoplStarSeq`) of `EOPL` from
Section 7.3 of Göös et al. (`arXiv:2205.02168`, `main.tex:1747-1791`):
- Definition and totality of `eoplStarProblem n` and `eoplStarSeq`.
- Depth-`O(log n)` reduction `eoplStarToEoplFormulation`, proving `EOPLdt eoplStarSeq`.
- Adversary invariant `EoPLStarAdvState` and depth lower bound `eoplStar_adversary_lb`, yielding
  `not_inFPdt_eoplStarSeq : ¬ InFPdt eoplStarSeq` as a direct corollary.
-/

namespace Papers.arxiv_2205_02168

open Cslib

public section

/-! ## Active-bit `EOPL*` variant (`main.tex:1747-1761`) -/

/-- Input bit index for `EOPL*_n`: `Sum.inl u` is the active bit `a_u ∈ Bool`;
`Sum.inr (false, u, t)` is bit `t` of `s_u ∈ Option (Fin n)`;
`Sum.inr (true, u, t)` is bit `t` of `p_u ∈ Option (Fin n)`. -/
public abbrev EoPLStarVar (n : ℕ) :=
  (Fin n × Fin n) ⊕ (Bool × (Fin n × Fin n) × Fin (ptrBits n))

/-- Active bit `a_u` in `EOPL*_n`. -/
@[expose] public def eoplStarActive {n : ℕ} (x : EoPLStarVar n → Bool)
    (u : Fin n × Fin n) : Bool :=
  x (Sum.inl u)

/-- Successor pointer `s_u ∈ Option (Fin n)` in `EOPL*_n`. -/
@[expose] public def eoplStarSucc {n : ℕ} (x : EoPLStarVar n → Bool)
    (u : Fin n × Fin n) : Option (Fin n) :=
  decodeOpt n (fun t => x (Sum.inr (false, u, t)))

public theorem eoplStarSucc_eq_decodeOpt {n : ℕ} (x : EoPLStarVar n → Bool)
    (u : Fin n × Fin n) :
    eoplStarSucc x u = decodeOpt n (fun t => x (Sum.inr (false, u, t))) := rfl

/-- Predecessor pointer `p_u ∈ Option (Fin n)` in `EOPL*_n`. -/
@[expose] public def eoplStarPred {n : ℕ} (x : EoPLStarVar n → Bool)
    (u : Fin n × Fin n) : Option (Fin n) :=
  decodeOpt n (fun t => x (Sum.inr (true, u, t)))

public theorem eoplStarPred_eq_decodeOpt {n : ℕ} (x : EoPLStarVar n → Bool)
    (u : Fin n × Fin n) :
    eoplStarPred x u = decodeOpt n (fun t => x (Sum.inr (true, u, t))) := rfl

/-- All 7 solution types of `EOPL*_n` (`main.tex:1750-1759`). -/
@[expose] public def eoplStarRel {n : ℕ} (x : EoPLStarVar n → Bool)
    (u : Fin n × Fin n) : Prop :=
  (u.1.val = 0 ∧ u.2.val = 0 ∧ eoplStarActive x u = false) ∨
  (u.1.val + 1 = n ∧ eoplStarActive x u = true) ∨
  (u.1.val + 1 < n ∧ eoplStarActive x u = true ∧ eoplStarSucc x u = none) ∨
  (∃ (h : u.1.val + 1 < n) (c : Fin n),
    eoplStarActive x u = true ∧ eoplStarSucc x u = some c ∧
    (eoplStarActive x (⟨u.1.val + 1, h⟩, c) = false ∨
      eoplStarPred x (⟨u.1.val + 1, h⟩, c) ≠ some u.2)) ∨
  (eoplStarActive x u = true ∧ (u.1.val ≠ 0 ∨ u.2.val ≠ 0) ∧
    (u.1.val = 0 ∨ eoplStarPred x u = none)) ∨
  (∃ (h : 0 < u.1.val) (c : Fin n),
    eoplStarActive x u = true ∧ eoplStarPred x u = some c ∧
    (eoplStarActive x (⟨u.1.val - 1, by omega⟩, c) = false ∨
      eoplStarSucc x (⟨u.1.val - 1, by omega⟩, c) ≠ some u.2)) ∨
  (eoplStarActive x u = false ∧ (eoplStarSucc x u ≠ none ∨ eoplStarPred x u ≠ none))

public theorem exists_eoplStarRel {n : ℕ} [NeZero n] (x : EoPLStarVar n → Bool) :
    ∃ u : Fin n × Fin n, eoplStarRel x u := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let z : Fin n := ⟨0, hn⟩
  by_cases h0 : eoplStarActive x (z, z) = true
  · suffices ∀ (d : ℕ) (i j : Fin n), i.val + d = n - 1 → eoplStarActive x (i, j) = true →
        ∃ u, eoplStarRel x u by
      exact this (n - 1) z z (by simp [z]) h0
    intro d
    induction d with
    | zero =>
      intro i j hi hact
      exact ⟨(i, j), Or.inr (Or.inl ⟨by dsimp; omega, hact⟩)⟩
    | succ d ih =>
      intro i j hi hact
      have hilt : i.val + 1 < n := by omega
      cases hs : eoplStarSucc x (i, j) with
      | none =>
        exact ⟨(i, j), Or.inr (Or.inr (Or.inl ⟨hilt, hact, hs⟩))⟩
      | some k =>
        by_cases hk : eoplStarActive x (⟨i.val + 1, hilt⟩, k) = true
        · exact ih ⟨i.val + 1, hilt⟩ k (by dsimp; omega) hk
        · exact ⟨(i, j), Or.inr (Or.inr (Or.inr (Or.inl
            ⟨hilt, k, hact, hs, Or.inl (Bool.eq_false_iff.mpr hk)⟩)))⟩
  · exact ⟨(z, z), Or.inl ⟨rfl, rfl, Bool.eq_false_iff.mpr h0⟩⟩

/-- Total search problem `EOPL*_n` (`n ≥ 1`). -/
@[expose] public def eoplStarProblem (n : ℕ) [NeZero n] :
    TotalSearchProblem (EoPLStarVar n) (Fin n × Fin n) where
  rel := eoplStarRel
  total := exists_eoplStarRel

/-- Canonical sequence `eoplStarSeq` (`n ↦ EOPL*_{n + 1}`). -/
@[expose] public noncomputable def eoplStarSeq : QuerySearchProblemSeq :=
  mkProblemSeq (fun n => eoplStarProblem (n + 1))

public theorem eoplStarSeq_inputLen (n : ℕ) :
    eoplStarSeq.inputLen n = Fintype.card (EoPLStarVar (n + 1)) := rfl

public theorem eoplStarSeq_eq_mkProblemSeq :
    eoplStarSeq = mkProblemSeq (fun n => eoplStarProblem (n + 1)) := rfl

/-! ## `eoplStarSeq ∈ EOPL^{dt}` via depth-`O(log n)` reduction to `EoPL_n` -/

/-- Depth-`≤ 1 + ptrBits n` reduction `eoplStarProblem n → eoplProblem n`. -/
public def eoplStarToEoplFormulation (n : ℕ) [NeZero n] :
    Formulation (eoplStarProblem n) (eoplProblem n) where
  f := fun (isPred, u, t) =>
    DecisionTree.node (Sum.inl u)
      (DecisionTree.leaf (encodeOpt n (ptrBits n) none t))
      (DecisionTree.node (Sum.inr (isPred, u, t))
        (DecisionTree.leaf false) (DecisionTree.leaf true))
  g u := DecisionTree.leaf u
  correct x u hu := by
    let y : GridVar n → Bool := fun (isPred, v, t) =>
      (DecisionTree.node (Sum.inl v)
        (DecisionTree.leaf (encodeOpt n (ptrBits n) none t))
        (DecisionTree.node (Sum.inr (isPred, v, t))
          (DecisionTree.leaf false) (DecisionTree.leaf true))).eval x
    have hsucc : ∀ v, gridSucc y v =
        if eoplStarActive x v = true then eoplStarSucc x v else none := fun v => by
      simp only [gridSucc_eq_decodeOpt]
      by_cases ha : eoplStarActive x v = true
      · rw [ite_eq_left ha]
        have ha' : x (Sum.inl v) = true := ha
        dsimp only [eoplStarSucc]
        congr 1; funext t
        simp only [y, DecisionTree.eval_node, ha', Bool.cond_true, DecisionTree.eval_leaf]
        cases x (Sum.inr (false, v, t)) <;> rfl
      · rw [ite_eq_right ha]
        have hfa : x (Sum.inl v) = false := Bool.eq_false_iff.mpr ha
        have hbits : (fun t => y (false, v, t)) = fun t => encodeOpt n (ptrBits n) none t := by
          funext t
          simp only [y, DecisionTree.eval_node, hfa, Bool.cond_false, DecisionTree.eval_leaf]
        rw [hbits, decodeOpt_encodeOpt (lt_two_pow_ptrBits n)]
    have hpred : ∀ v, gridPred y v =
        if eoplStarActive x v = true then eoplStarPred x v else none := fun v => by
      simp only [gridPred_eq_decodeOpt]
      by_cases ha : eoplStarActive x v = true
      · rw [ite_eq_left ha]
        have ha' : x (Sum.inl v) = true := ha
        dsimp only [eoplStarPred]
        congr 1; funext t
        simp only [y, DecisionTree.eval_node, ha', Bool.cond_true, DecisionTree.eval_leaf]
        cases x (Sum.inr (true, v, t)) <;> rfl
      · rw [ite_eq_right ha]
        have hfa : x (Sum.inl v) = false := Bool.eq_false_iff.mpr ha
        have hbits : (fun t => y (true, v, t)) = fun t => encodeOpt n (ptrBits n) none t := by
          funext t
          simp only [y, DecisionTree.eval_node, hfa, Bool.cond_false, DecisionTree.eval_leaf]
        rw [hbits, decodeOpt_encodeOpt (lt_two_pow_ptrBits n)]
    have hact_imp : ∀ v, gridActive y v → eoplStarActive x v = true := fun v ha => by
      simp only [gridActive_iff] at ha
      by_cases hlt : v.1.val + 1 < n
      · rw [dite_eq_left hlt] at ha
        rcases ha with ⟨k, hs, _⟩
        rw [hsucc] at hs
        cases h : eoplStarActive x v with
        | true => rfl
        | false => simp [h] at hs
      · rw [dite_eq_right hlt, hsucc] at ha
        cases h : eoplStarActive x v with
        | true => rfl
        | false => simp [h] at ha
    have hnot_act_rel : ∀ v, eoplStarActive x v = true → ¬ gridActive y v → eoplStarRel x v :=
      fun v ha hna => by
        by_cases hlt : v.1.val + 1 < n
        · cases hs : eoplStarSucc x v with
          | none => exact Or.inr (Or.inr (Or.inl ⟨hlt, ha, hs⟩))
          | some c =>
            refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hlt, c, ha, hs, ?_⟩)))
            by_cases hac : eoplStarActive x (⟨v.1.val + 1, hlt⟩, c) = true
            · right; intro hpc
              apply hna; simp only [gridActive_iff]; rw [dite_eq_left hlt]
              exact ⟨c, by rw [hsucc, ite_eq_left ha]; exact hs,
                by rw [hpred, ite_eq_left hac]; exact hpc⟩
            · exact Or.inl (Bool.eq_false_iff.mpr hac)
        · have hlast : v.1.val + 1 = n := by have := v.1.isLt; omega
          exact Or.inr (Or.inl ⟨hlast, ha⟩)
    change eoplRel y u at hu
    dsimp only [eoplStarProblem, DecisionTree.eval_leaf]
    rcases hu with (⟨h1, h2, hna⟩ | ⟨hlast, ha⟩ | ⟨hna, hpos, a, hp, _⟩) | ⟨hne00, ha, hnp⟩
    · cases hau : eoplStarActive x u with
      | false => exact Or.inl ⟨h1, h2, hau⟩
      | true => exact hnot_act_rel u hau hna
    · exact Or.inr (Or.inl ⟨hlast, hact_imp u ha⟩)
    · have hau : eoplStarActive x u = true := by
        rw [hpred] at hp
        cases h : eoplStarActive x u with
        | true => rfl
        | false => simp [h] at hp
      exact hnot_act_rel u hau hna
    · have hau : eoplStarActive x u = true := hact_imp u ha
      by_cases hu0 : u.1.val = 0
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hau, hne00, Or.inl hu0⟩))))
      · have hpos : 0 < u.1.val := Nat.pos_of_ne_zero hu0
        cases hp : eoplStarPred x u with
        | none => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hau, hne00, Or.inr hp⟩))))
        | some c =>
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpos, c, hau, hp, ?_⟩)))))
          by_cases hac : eoplStarActive x (⟨u.1.val - 1, by omega⟩, c) = true
          · right; intro hsc
            apply hnp
            exact ⟨hpos, c, by rw [hpred, ite_eq_left hau]; exact hp,
              by rw [hsucc, ite_eq_left hac]; exact hsc⟩
          · exact Or.inl (Bool.eq_false_iff.mpr hac)

public theorem eoplStarToEoplFormulation_hasDepth (n : ℕ) [NeZero n] :
    (eoplStarToEoplFormulation n).HasDepth 2 := by
  refine ⟨fun p => ?_, fun _ => by simp [eoplStarToEoplFormulation, DecisionTree.depth_leaf]⟩
  rcases p with ⟨isPred, u, t⟩
  simp [eoplStarToEoplFormulation, DecisionTree.depth_node, DecisionTree.depth_leaf]

/-- `eoplStarSeq ∈ InTFNPdt`. -/
public theorem inTFNPdt_eoplStarSeq : InTFNPdt eoplStarSeq := by
  classical
  refine ⟨8, 1, fun n (u : Fin (n + 1) × Fin (n + 1)) => ?_⟩
  let N := n + 1
  let e : Fin (eoplStarSeq.inputLen n) ≃ EoPLStarVar N :=
    (Fintype.equivFin (EoPLStarVar N)).symm
  -- Read `a_u`, `s_u`, `p_u`, and (if `a_u = true`) read `a, p` at `s_u` and `a, s` at `p_u`.
  let readOpt (isPred : Bool) (v : Fin N × Fin N) : DecisionTree (EoPLStarVar N) (Option (Fin N)) :=
    (dtCombineBits fun t : Fin (ptrBits N) =>
      DecisionTree.node (Sum.inr (isPred, v, t))
        (DecisionTree.leaf false) (DecisionTree.leaf true)).map (decodeOpt N)
  have hreadOpt_eval : ∀ isPred v (y : EoPLStarVar N → Bool),
      (readOpt isPred v).eval y =
        if isPred then eoplStarPred y v else eoplStarSucc y v := fun isPred v y => by
    unfold readOpt eoplStarPred eoplStarSucc
    rw [DecisionTree.eval_map, eval_dtCombineBits]
    have hfun : (fun t : Fin (ptrBits N) =>
        (DecisionTree.node (Sum.inr (isPred, v, t))
          (DecisionTree.leaf false) (DecisionTree.leaf true)).eval y) =
        fun t => y (Sum.inr (isPred, v, t)) := by
      funext t; simp only [DecisionTree.eval_node, DecisionTree.eval_leaf]
      cases y (Sum.inr (isPred, v, t)) <;> rfl
    rw [hfun]; cases isPred <;> rfl
  have hreadOpt_d : ∀ isPred v, (readOpt isPred v).depth ≤ ptrBits N := fun isPred v => by
    unfold readOpt; rw [DecisionTree.depth_map]
    refine le_trans (depth_dtCombineBits_le _ (d := 1) fun _ => by
      simp [DecisionTree.depth_node, DecisionTree.depth_leaf]) (by simp)
  let Traw : DecisionTree (EoPLStarVar N) Bool :=
    DecisionTree.node (Sum.inl u)
      ((readOpt false u).bind fun su =>
        (readOpt true u).map fun pu =>
          decide ((u.1.val = 0 ∧ u.2.val = 0) ∨ su ≠ none ∨ pu ≠ none))
      ((readOpt false u).bind fun su =>
        (readOpt true u).bind fun pu =>
          let t23 : Bool := decide (u.1.val + 1 = N ∨ (u.1.val + 1 < N ∧ su = none))
          let t5 : Bool := decide ((u.1.val ≠ 0 ∨ u.2.val ≠ 0) ∧ (u.1.val = 0 ∨ pu = none))
          (match su with
          | none => DecisionTree.leaf false
          | some c =>
            if hlt : u.1.val + 1 < N then
              DecisionTree.node (Sum.inl ((⟨u.1.val + 1, hlt⟩ : Fin N), c))
                (DecisionTree.leaf true)
                ((readOpt true (⟨u.1.val + 1, hlt⟩, c)).map fun pc => decide (pc ≠ some u.2))
            else DecisionTree.leaf false).bind fun t4 =>
            (match pu with
            | none => DecisionTree.leaf false
            | some c =>
              if hpos : 0 < u.1.val then
                DecisionTree.node (Sum.inl ((⟨u.1.val - 1, by omega⟩ : Fin N), c))
                  (DecisionTree.leaf true)
                  ((readOpt false (⟨u.1.val - 1, by omega⟩, c)).map fun sc =>
                    decide (sc ≠ some u.2))
              else DecisionTree.leaf false).map fun t6 =>
              t23 || t5 || t4 || t6)
  refine ⟨dtRenameVars e.symm Traw, ?_, fun x => ?_⟩
  · rw [depth_dtRenameVars, pow_one]
    have hpb_le : ptrBits N ≤ Nat.clog 2 (eoplStarSeq.inputLen n + 2) := by
      have hcard : eoplStarSeq.inputLen n = N * N + 2 * N * N * ptrBits N := by
        simp [eoplStarSeq, mkProblemSeq_inputLen, N,
          Fintype.card_sum, Fintype.card_prod,
          Fintype.card_bool, Fintype.card_fin]
        ring
      have hle : N + 1 ≤ eoplStarSeq.inputLen n + 2 := by
        rw [hcard]; nlinarith [show 1 ≤ N by omega]
      exact Nat.clog_mono_right 2 hle
    have hB1 : 1 ≤ Nat.clog 2 (eoplStarSeq.inputLen n + 2) := Nat.clog_pos (by decide) (by omega)
    dsimp only [Traw]
    rw [DecisionTree.depth_node]
    have hl : ((readOpt false u).bind fun su =>
        (readOpt true u).map fun pu =>
          decide ((u.1.val = 0 ∧ u.2.val = 0) ∨ su ≠ none ∨ pu ≠ none)).depth ≤ 2 * ptrBits N := by
      refine le_trans (DecisionTree.depth_bind_le _ _ (d := ptrBits N) fun _ => by
        rw [DecisionTree.depth_map]; exact hreadOpt_d true u) ?_
      have := hreadOpt_d false u; omega
    have hr : ((readOpt false u).bind fun su =>
        (readOpt true u).bind fun pu =>
          let t23 : Bool := decide (u.1.val + 1 = N ∨ (u.1.val + 1 < N ∧ su = none))
          let t5 : Bool := decide ((u.1.val ≠ 0 ∨ u.2.val ≠ 0) ∧ (u.1.val = 0 ∨ pu = none))
          (match su with
          | none => DecisionTree.leaf false
          | some c =>
            if hlt : u.1.val + 1 < N then
              DecisionTree.node (Sum.inl ((⟨u.1.val + 1, hlt⟩ : Fin N), c))
                (DecisionTree.leaf true)
                ((readOpt true (⟨u.1.val + 1, hlt⟩, c)).map fun pc => decide (pc ≠ some u.2))
            else DecisionTree.leaf false).bind fun t4 =>
            (match pu with
            | none => DecisionTree.leaf false
            | some c =>
              if hpos : 0 < u.1.val then
                DecisionTree.node (Sum.inl ((⟨u.1.val - 1, by omega⟩ : Fin N), c))
                  (DecisionTree.leaf true)
                  ((readOpt false (⟨u.1.val - 1, by omega⟩, c)).map fun sc =>
                    decide (sc ≠ some u.2))
              else DecisionTree.leaf false).map fun t6 =>
              t23 || t5 || t4 || t6).depth ≤ 4 * ptrBits N + 2 := by
      refine le_trans (DecisionTree.depth_bind_le _ _ (d := 3 * ptrBits N + 2) fun su => ?_)
        (by have := hreadOpt_d false u; omega)
      refine le_trans (DecisionTree.depth_bind_le _ _ (d := 2 * ptrBits N + 2) fun pu => ?_)
        (by have := hreadOpt_d true u; omega)
      refine le_trans (DecisionTree.depth_bind_le _ _ (d := ptrBits N + 1) fun _ => ?_) ?_
      · rw [DecisionTree.depth_map]
        cases pu with
        | none => simp [DecisionTree.depth_leaf]
        | some c =>
          split_ifs
          · rw [DecisionTree.depth_node, DecisionTree.depth_leaf, DecisionTree.depth_map]
            have := hreadOpt_d false (⟨u.1.val - 1, by omega⟩, c); omega
          · simp [DecisionTree.depth_leaf]
      · cases su with
        | none => simp only [DecisionTree.depth_leaf]; omega
        | some c =>
          split_ifs
          · rw [DecisionTree.depth_node, DecisionTree.depth_leaf, DecisionTree.depth_map]
            have := hreadOpt_d true (⟨u.1.val + 1, by omega⟩, c); omega
          · simp only [DecisionTree.depth_leaf]; omega
    dsimp only at hr
    omega
  · rw [eval_dtRenameVars]
    change Traw.eval (x ∘ e.symm) = true ↔ eoplStarRel (x ∘ e.symm) u
    set y := x ∘ e.symm
    dsimp only [Traw]
    rw [DecisionTree.eval_node]
    cases hau : y (Sum.inl u) with
    | false =>
      simp only [Bool.cond_false, DecisionTree.eval_bind, DecisionTree.eval_map, hreadOpt_eval,
        Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      unfold eoplStarRel eoplStarActive
      simp only [hau, Bool.false_eq_true, false_and, and_false, false_or, and_true,
        true_and, exists_false]
    | true =>
      simp only [Bool.cond_true, DecisionTree.eval_bind, DecisionTree.eval_map, hreadOpt_eval,
        Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
      unfold eoplStarRel eoplStarActive
      simp only [hau, Bool.true_eq_false, false_and, and_false, false_or, or_false, true_and,
        and_true]
      -- Simplify `t4` and `t6` subtrees directly.
      have ht4_iff : ((match eoplStarSucc y u with
          | none => DecisionTree.leaf false
          | some c =>
            if hlt : u.1.val + 1 < N then
              DecisionTree.node (Sum.inl ((⟨u.1.val + 1, hlt⟩ : Fin N), c)) (DecisionTree.leaf true)
                ((readOpt true (⟨u.1.val + 1, hlt⟩, c)).map fun pc => decide (pc ≠ some u.2))
            else DecisionTree.leaf false).eval y = true) ↔
          ∃ (h : u.1.val + 1 < N) (c : Fin N),
            eoplStarSucc y u = some c ∧
            (y (Sum.inl (⟨u.1.val + 1, h⟩, c)) = false ∨
              eoplStarPred y (⟨u.1.val + 1, h⟩, c) ≠ some u.2) := by
        cases hsu : eoplStarSucc y u with
        | none => simp [DecisionTree.eval_leaf]
        | some c =>
          dsimp only
          by_cases hlt : u.1.val + 1 < N
          · rw [dite_eq_left hlt, DecisionTree.eval_node]
            cases hac : y (Sum.inl (⟨u.1.val + 1, hlt⟩, c)) <;>
              simp [DecisionTree.eval_leaf, DecisionTree.eval_map, hreadOpt_eval, hlt, hac]
          · rw [dite_eq_right hlt, DecisionTree.eval_leaf]; simp [hlt]
      have ht6_iff : ((match eoplStarPred y u with
          | none => DecisionTree.leaf false
          | some c =>
            if hpos : 0 < u.1.val then
              DecisionTree.node (Sum.inl ((⟨u.1.val - 1, by omega⟩ : Fin N), c))
                (DecisionTree.leaf true)
                ((readOpt false (⟨u.1.val - 1, by omega⟩, c)).map fun sc =>
                  decide (sc ≠ some u.2))
            else DecisionTree.leaf false).eval y = true) ↔
          ∃ (h : 0 < u.1.val) (c : Fin N),
            eoplStarPred y u = some c ∧
            (y (Sum.inl (⟨u.1.val - 1, by omega⟩, c)) = false ∨
              eoplStarSucc y (⟨u.1.val - 1, by omega⟩, c) ≠ some u.2) := by
        cases hpu : eoplStarPred y u with
        | none => simp [DecisionTree.eval_leaf]
        | some c =>
          dsimp only
          by_cases hpos : 0 < u.1.val
          · rw [dite_eq_left hpos, DecisionTree.eval_node]
            cases hac : y (Sum.inl (⟨u.1.val - 1, by omega⟩, c)) <;>
              simp [DecisionTree.eval_leaf, DecisionTree.eval_map, hreadOpt_eval, hpos, hac]
          · rw [dite_eq_right hpos, DecisionTree.eval_leaf]; simp [hpos]
      rw [ht4_iff, ht6_iff]
      constructor
      · rintro ((((h | h) | h) | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · rintro (h | h | h | h | h)
        · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inr h

/-- `eoplStarSeq ∈ EOPL^{dt}`. -/
public theorem eoplDt_eoplStarSeq : EOPLdt eoplStarSeq := by
  classical
  refine ⟨inTFNPdt_eoplStarSeq, 12, 1, fun n => ?_⟩
  let N := n + 1
  let F1 := (eoplStarProblem N).ofReindexFormulation (Fintype.equivFin (EoPLStarVar N)).symm
  let F2 := eoplStarToEoplFormulation N
  let F3 := (eoplProblem N).toReindexFormulation (Fintype.equivFin (GridVar N)).symm
  let F : Formulation (eoplStarSeq.problem n) (eoplSeq.problem n) := (F1.comp F2).comp F3
  have hF1 : F1.HasDepth 1 :=
    ⟨fun _ => by simp [F1, TotalSearchProblem.ofReindexFormulation_f,
        DecisionTree.depth_node, DecisionTree.depth_leaf],
     fun _ => by simp [F1, TotalSearchProblem.ofReindexFormulation_g, DecisionTree.depth_leaf]⟩
  have hF2 : F2.HasDepth 2 := eoplStarToEoplFormulation_hasDepth N
  have hF3 : F3.HasDepth 1 :=
    ⟨fun _ => by simp [F3, TotalSearchProblem.toReindexFormulation_f,
        DecisionTree.depth_node, DecisionTree.depth_leaf],
     fun _ => by simp [F3, TotalSearchProblem.toReindexFormulation_g, DecisionTree.depth_leaf]⟩
  have h12 : (F1.comp F2).HasDepth 3 := by
    have := Formulation.comp_hasDepth hF1 hF2
    exact ⟨fun j => le_trans (this.1 j) (by omega), fun o => le_trans (this.2 o) (by omega)⟩
  have hFd : F.HasDepth 6 := by
    have := Formulation.comp_hasDepth h12 hF3
    exact ⟨fun j => le_trans (this.1 j) (by omega), fun o => le_trans (this.2 o) (by omega)⟩
  set B := Nat.clog 2 (eoplStarSeq.inputLen n + 2)
  have hB1 : 1 ≤ B := Nat.clog_pos (by decide) (by omega)
  have hclog_eopl : Nat.clog 2 (Fintype.card (Fin (eoplSeq.inputLen n))) ≤ B := by
    have hcard_e : Fintype.card (Fin (eoplSeq.inputLen n)) = 2 * N * N * ptrBits N := by
      simp [eoplSeq_inputLen, N, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      ring
    have hcard_s : eoplStarSeq.inputLen n = N * N + 2 * N * N * ptrBits N := by
      simp [eoplStarSeq, mkProblemSeq_inputLen, N,
        Fintype.card_sum, Fintype.card_prod,
        Fintype.card_bool, Fintype.card_fin]
      ring
    rw [hcard_e]
    exact Nat.clog_mono_right 2 (by omega)
  have hFc : F.complexity ≤ 12 * B ^ 1 := by
    have hdepth : F.depth ≤ 6 := F.depth_le_iff.mpr hFd
    simp only [Formulation.complexity_eq_add_depth]
    rw [pow_one]; omega
  exact le_trans (dtComplexity_le F) hFc

/-! ## Adversary state and depth lower bound for `EOPL*_N` -/

/-- Set of grid nodes touched by a partial assignment `p : PartialAssign (EoPLStarVar N)`. -/
public noncomputable def eoplStarTouched {N : ℕ} (p : PartialAssign (EoPLStarVar N)) :
    Finset (Fin N × Fin N) := by
  classical
  exact Finset.univ.filter fun u =>
    (p (Sum.inl u)).isSome ∨
    (∃ t : Fin (ptrBits N), (p (Sum.inr (false, u, t))).isSome) ∨
    (∃ t : Fin (ptrBits N), (p (Sum.inr (true, u, t))).isSome)

public theorem mem_eoplStarTouched {N : ℕ} (p : PartialAssign (EoPLStarVar N))
    (u : Fin N × Fin N) :
    u ∈ eoplStarTouched p ↔
      (p (Sum.inl u)).isSome ∨
      (∃ t : Fin (ptrBits N), (p (Sum.inr (false, u, t))).isSome) ∨
      (∃ t : Fin (ptrBits N), (p (Sum.inr (true, u, t))).isSome) := by
  classical
  simp [eoplStarTouched]

public theorem card_eoplStarTouched_le {N : ℕ} (p : PartialAssign (EoPLStarVar N)) :
    (eoplStarTouched p).card ≤ p.size := by
  classical
  let proj : EoPLStarVar N → Fin N × Fin N := fun
    | Sum.inl u => u
    | Sum.inr (_, u, _) => u
  have hsub : eoplStarTouched p ⊆ (Finset.univ.filter fun v => (p v).isSome).image proj := by
    intro u hu
    rw [eoplStarTouched, Finset.mem_filter] at hu
    rcases hu.2 with ha | ⟨t, hs⟩ | ⟨t, hp⟩
    · exact Finset.mem_image.mpr ⟨Sum.inl u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
    · exact Finset.mem_image.mpr
        ⟨Sum.inr (false, u, t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩
    · exact Finset.mem_image.mpr
        ⟨Sum.inr (true, u, t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

public theorem decodeOpt_all_false (N : ℕ) {k : ℕ} :
    decodeOpt N (fun _ : Fin k => false) = none := by
  simp only [decodeOpt_eq_dite, decodeNat_eq_sum]
  simp

/-- Adversary invariant for `(eoplStarProblem N ↾ r)` ensuring no depth-`≤ d` decision tree solves
it when `d + 2 ≤ rowLoCap`, `rowHiCap + d + 2 ≤ N`, and `(eoplStarTouched r).card + 2 * d + 2 < N`.
-/
public structure EoPLStarAdvState (N : ℕ) [NeZero N] (r : PartialAssign (EoPLStarVar N))
    (rowLoCap rowHiCap : ℕ) : Prop where
  zeroActive : r (Sum.inl (⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩,
    ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩)) = some true
  activeRowLt : ∀ u : Fin N × Fin N, r (Sum.inl u) = some true → u.1.val < rowHiCap
  lowPredAssigned : ∀ u : Fin N × Fin N,
    r (Sum.inl u) = some true → (u.1.val ≠ 0 ∨ u.2.val ≠ 0) → u.1.val < rowLoCap →
    ∀ t, (r (Sum.inr (true, u, t))).isSome
  succComplete : ∀ (u : Fin N × Fin N) (t₀ : Fin (ptrBits N)),
    (r (Sum.inr (false, u, t₀))).isSome →
    (r (Sum.inl u)).isSome ∧
    (r (Sum.inl u) = some false →
      (∀ t, (r (Sum.inr (false, u, t))).isSome) ∧
      (∀ x, r.Extends x → eoplStarSucc x u = none)) ∧
    (r (Sum.inl u) = some true →
      ∃ (h : u.1.val + 1 < N) (c : Fin N),
        (∀ t, (r (Sum.inr (false, u, t))).isSome) ∧
        (∀ x, r.Extends x → eoplStarSucc x u = some c) ∧
        r (Sum.inl (⟨u.1.val + 1, h⟩, c)) = some true ∧
        (∀ t, (r (Sum.inr (true, (⟨u.1.val + 1, h⟩, c), t))).isSome) ∧
        (∀ x, r.Extends x → eoplStarPred x (⟨u.1.val + 1, h⟩, c) = some u.2))
  predComplete : ∀ (u : Fin N × Fin N) (t₀ : Fin (ptrBits N)),
    (r (Sum.inr (true, u, t₀))).isSome →
    (r (Sum.inl u)).isSome ∧
    (r (Sum.inl u) = some false →
      (∀ t, (r (Sum.inr (true, u, t))).isSome) ∧
      (∀ x, r.Extends x → eoplStarPred x u = none)) ∧
    (r (Sum.inl u) = some true → (u.1.val ≠ 0 ∨ u.2.val ≠ 0) →
      ∃ (h : 0 < u.1.val) (c : Fin N),
        (∀ t, (r (Sum.inr (true, u, t))).isSome) ∧
        (∀ x, r.Extends x → eoplStarPred x u = some c) ∧
        r (Sum.inl (⟨u.1.val - 1, by omega⟩, c)) = some true ∧
        (∀ t, (r (Sum.inr (false, (⟨u.1.val - 1, by omega⟩, c), t))).isSome) ∧
        (∀ x, r.Extends x → eoplStarSucc x (⟨u.1.val - 1, by omega⟩, c) = some u.2))

private theorem exists_fresh_col {N : ℕ} (r : PartialAssign (EoPLStarVar N)) (row : Fin N)
    (hcard : (eoplStarTouched r).card < N) :
    ∃ c : Fin N, (row, c) ∉ eoplStarTouched r := by
  classical
  by_contra hall; push Not at hall
  let emb : Fin N → Fin N × Fin N := fun c => (row, c)
  have hinj : Function.Injective emb := fun a b h => congrArg Prod.snd h
  have hsub : Finset.univ.image emb ⊆ eoplStarTouched r := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨c, _, rfl⟩; exact hall c
  have hc : N ≤ (eoplStarTouched r).card := by
    calc N = (Finset.univ : Finset (Fin N)).card := by simp
      _ = (Finset.univ.image emb).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (eoplStarTouched r).card := Finset.card_le_card hsub
  omega

/-- Extend `r` by a single matched forward edge `u → (u.1 + 1, c)` onto a fresh column `c`. -/
private noncomputable def patchForward {N : ℕ} (r : PartialAssign (EoPLStarVar N))
    (u : Fin N × Fin N) (hlt : u.1.val + 1 < N) (c : Fin N) :
    PartialAssign (EoPLStarVar N) := by
  classical
  let nxt : Fin N × Fin N := (⟨u.1.val + 1, hlt⟩, c)
  exact fun w =>
    match w with
    | Sum.inl v => if v = nxt then some true else r w
    | Sum.inr (false, v, t) =>
      if v = u then some (encodeOpt N (ptrBits N) (some c) t) else r w
    | Sum.inr (true, v, t) =>
      if v = nxt then some (encodeOpt N (ptrBits N) (some u.2) t) else r w

/-- Extend `r` by a single matched backward edge `(u.1 - 1, c) → u` onto a fresh column `c`. -/
private noncomputable def patchBackward {N : ℕ} (r : PartialAssign (EoPLStarVar N))
    (u : Fin N × Fin N) (hpos : 0 < u.1.val) (c : Fin N) :
    PartialAssign (EoPLStarVar N) := by
  classical
  let prv : Fin N × Fin N := (⟨u.1.val - 1, by omega⟩, c)
  exact fun w =>
    match w with
    | Sum.inl v => if v = prv then some true else r w
    | Sum.inr (true, v, t) =>
      if v = u then some (encodeOpt N (ptrBits N) (some c) t) else r w
    | Sum.inr (false, v, t) =>
      if v = prv then some (encodeOpt N (ptrBits N) (some u.2) t) else r w

private theorem patchForward_advState {N : ℕ} [NeZero N] (r : PartialAssign (EoPLStarVar N))
    (rowLoCap rowHiCap : ℕ) (hst : EoPLStarAdvState N r rowLoCap rowHiCap)
    (u : Fin N × Fin N) (hau : r (Sum.inl u) = some true)
    (hno_s : ∀ t, r (Sum.inr (false, u, t)) = none)
    (hlt : u.1.val + 1 < N) (c : Fin N) (hfresh : (⟨u.1.val + 1, hlt⟩, c) ∉ eoplStarTouched r) :
    let r' := patchForward r u hlt c
    EoPLStarAdvState N r' rowLoCap (rowHiCap + 1) ∧
    (eoplStarTouched r').card ≤ (eoplStarTouched r).card + 2 ∧
    (∀ x, r'.Extends x → r.Extends x) := by
  classical
  intro r'
  let nxt : Fin N × Fin N := (⟨u.1.val + 1, hlt⟩, c)
  have hnxt_ne_u : nxt ≠ u := fun h => by
    have := congrArg (fun p : Fin N × Fin N => p.1.val) h; dsimp [nxt] at this; omega
  have hnxt_none_a : r (Sum.inl nxt) = none := by
    by_contra hne; apply hfresh
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Or.inl (Option.isSome_iff_ne_none.mpr hne)⟩
  have hnxt_none_s : ∀ t, r (Sum.inr (false, nxt, t)) = none := fun t => by
    by_contra hne; apply hfresh
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Or.inr (Or.inl ⟨t, Option.isSome_iff_ne_none.mpr hne⟩)⟩
  have hnxt_none_p : ∀ t, r (Sum.inr (true, nxt, t)) = none := fun t => by
    by_contra hne; apply hfresh
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Or.inr (Or.inr ⟨t, Option.isSome_iff_ne_none.mpr hne⟩)⟩
  have hxr_of : ∀ x, r'.Extends x → r.Extends x := fun x hx w b hw => hx w b (by
    cases w with
    | inl v =>
      by_cases hvn : v = nxt
      · subst hvn; rw [hnxt_none_a] at hw; cases hw
      · simp [r', patchForward, nxt, hvn, hw]
    | inr p =>
      rcases p with ⟨isPred, v, t⟩
      cases isPred with
      | false =>
        by_cases hvu : v = u
        · subst hvu; rw [hno_s t] at hw; cases hw
        · simp [r', patchForward, hvu, hw]
      | true =>
        by_cases hvn : v = nxt
        · subst hvn; rw [hnxt_none_p t] at hw; cases hw
        · simp [r', patchForward, nxt, hvn, hw])
  have hcard' : (eoplStarTouched r').card ≤ (eoplStarTouched r).card + 2 := by
    have hsub : eoplStarTouched r' ⊆ insert nxt (insert u (eoplStarTouched r)) := by
      intro w hw
      rw [eoplStarTouched, Finset.mem_filter] at hw
      by_cases hwn : w = nxt
      · subst hwn; exact Finset.mem_insert_self _ _
      · by_cases hwu : w = u
        · subst hwu; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩))
          simpa [r', patchForward, nxt, hwn, hwu] using hw.2
    exact le_trans (Finset.card_le_card hsub)
      (le_trans (Finset.card_insert_le _ _)
        (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
  have hsucc_u : ∀ x, r'.Extends x → eoplStarSucc x u = some c := fun x hx => by
    unfold eoplStarSucc
    have hbf : (fun t => x (Sum.inr (false, u, t))) =
        fun t => encodeOpt N (ptrBits N) (some c) t := funext fun t =>
      hx _ _ (by simp [r', patchForward])
    rw [hbf, decodeOpt_encodeOpt (lt_two_pow_ptrBits N)]
  have hpred_nxt : ∀ x, r'.Extends x → eoplStarPred x nxt = some u.2 := fun x hx => by
    unfold eoplStarPred
    have hbf : (fun t => x (Sum.inr (true, nxt, t))) =
        fun t => encodeOpt N (ptrBits N) (some u.2) t := funext fun t =>
      hx _ _ (by simp [r', patchForward, nxt])
    rw [hbf, decodeOpt_encodeOpt (lt_two_pow_ptrBits N)]
  have hst' : EoPLStarAdvState N r' rowLoCap (rowHiCap + 1) := {
    zeroActive := by
      have hne : (⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩,
          ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩) ≠ nxt := by
        intro h; have := congrArg (fun p : Fin N × Fin N => p.1.val) h
        dsimp [nxt] at this; omega
      dsimp only [r', patchForward]
      rw [ite_eq_right hne]
      exact hst.zeroActive
    activeRowLt := fun w hw => by
      by_cases hwn : w = nxt
      · subst hwn; have := hst.activeRowLt u hau; dsimp [nxt]; omega
      · have hw' : r (Sum.inl w) = some true := by simpa [r', patchForward, nxt, hwn] using hw
        have := hst.activeRowLt w hw'; omega
    lowPredAssigned := fun w hw hne00 hlow t => by
      by_cases hwn : w = nxt
      · subst hwn; simp [r', patchForward, nxt]
      · have hw' : r (Sum.inl w) = some true := by simpa [r', patchForward, nxt, hwn] using hw
        simpa [r', patchForward, nxt, hwn] using hst.lowPredAssigned w hw' hne00 hlow t
    succComplete := fun w t₀ ht₀ => by
      by_cases hwu : w = u
      · subst hwu
        refine ⟨by simp [r', patchForward, nxt, hnxt_ne_u.symm, hau],
          fun hf => by simp [r', patchForward, nxt, hnxt_ne_u.symm, hau] at hf,
          fun _ => ⟨hlt, c, fun t => by simp [r', patchForward], hsucc_u,
            by simp [r', patchForward], fun t => by simp [r', patchForward], hpred_nxt⟩⟩
      · have ht₀' : (r (Sum.inr (false, w, t₀))).isSome := by
          simpa [r', patchForward, hwu] using ht₀
        have hwn : w ≠ nxt := fun h => by
          subst h; rw [hnxt_none_s t₀] at ht₀'; cases ht₀'
        obtain ⟨h1, h2, h3⟩ := hst.succComplete w t₀ ht₀'
        refine ⟨by simpa [r', patchForward, nxt, hwn] using h1, fun hf => ?_, fun ht => ?_⟩
        · have hf' : r (Sum.inl w) = some false := by simpa [r', patchForward, nxt, hwn] using hf
          obtain ⟨hb, hn⟩ := h2 hf'
          exact ⟨fun t => by simpa [r', patchForward, hwu] using hb t,
            fun x hx => hn x (hxr_of x hx)⟩
        · have ht' : r (Sum.inl w) = some true := by simpa [r', patchForward, nxt, hwn] using ht
          obtain ⟨h, c', hb, hsc, ha', hbp, hpc⟩ := h3 ht'
          refine ⟨h, c', fun t => by simpa [r', patchForward, hwu] using hb t,
            fun x hx => hsc x (hxr_of x hx),
            by dsimp only [r', patchForward]; split_ifs <;> simp [ha'],
            fun t => by
              dsimp only [r', patchForward]; split_ifs <;> first | exact rfl | exact hbp t,
            fun x hx => hpc x (hxr_of x hx)⟩
    predComplete := fun w t₀ ht₀ => by
      by_cases hwn : w = nxt
      · subst hwn
        refine ⟨by simp [r', patchForward, nxt],
          fun hf => by simp [r', patchForward, nxt] at hf,
          fun _ _ => ?_⟩
        have hpos : 0 < nxt.1.val := by dsimp [nxt]; omega
        have hprev_eq : (⟨nxt.1.val - 1, by omega⟩, u.2) = u :=
          Prod.ext (Fin.ext (by dsimp [nxt])) rfl
        refine ⟨hpos, u.2, fun t => by simp [r', patchForward, nxt], hpred_nxt, ?_, ?_, ?_⟩
        · rw [hprev_eq]; simp [r', patchForward, nxt, hnxt_ne_u.symm, hau]
        · intro t; rw [hprev_eq]; simp [r', patchForward]
        · intro x hx; rw [hprev_eq]; exact hsucc_u x hx
      · have ht₀' : (r (Sum.inr (true, w, t₀))).isSome := by
          simpa [r', patchForward, nxt, hwn] using ht₀
        obtain ⟨h1, h2, h3⟩ := hst.predComplete w t₀ ht₀'
        refine ⟨by simpa [r', patchForward, nxt, hwn] using h1, fun hf => ?_, fun ht hne00 => ?_⟩
        · have hf' : r (Sum.inl w) = some false := by simpa [r', patchForward, nxt, hwn] using hf
          obtain ⟨hb, hn⟩ := h2 hf'
          exact ⟨fun t => by simpa [r', patchForward, nxt, hwn] using hb t,
            fun x hx => hn x (hxr_of x hx)⟩
        · have ht' : r (Sum.inl w) = some true := by simpa [r', patchForward, nxt, hwn] using ht
          obtain ⟨h, c', hb, hpc, ha', hbs, hsc⟩ := h3 ht' hne00
          refine ⟨h, c', fun t => by simpa [r', patchForward, nxt, hwn] using hb t,
            fun x hx => hpc x (hxr_of x hx),
            by dsimp only [r', patchForward]; split_ifs <;> simp [ha'],
            fun t => by
              dsimp only [r', patchForward]; split_ifs <;> first | exact rfl | exact hbs t,
            fun x hx => hsc x (hxr_of x hx)⟩
  }
  exact ⟨hst', hcard', hxr_of⟩

private theorem patchBackward_advState {N : ℕ} [NeZero N] (r : PartialAssign (EoPLStarVar N))
    (rowLoCap rowHiCap : ℕ) (hst : EoPLStarAdvState N r rowLoCap rowHiCap)
    (u : Fin N × Fin N) (hau : r (Sum.inl u) = some true)
    (hne00 : u.1.val ≠ 0 ∨ u.2.val ≠ 0)
    (hno_p : ∀ t, r (Sum.inr (true, u, t)) = none)
    (hpos : 0 < u.1.val) (c : Fin N)
    (hfresh : (⟨u.1.val - 1, by omega⟩, c) ∉ eoplStarTouched r) :
    let r' := patchBackward r u hpos c
    EoPLStarAdvState N r' (rowLoCap - 1) rowHiCap ∧
    (eoplStarTouched r').card ≤ (eoplStarTouched r).card + 2 ∧
    (∀ x, r'.Extends x → r.Extends x) := by
  classical
  intro r'
  let prv : Fin N × Fin N := (⟨u.1.val - 1, by omega⟩, c)
  have hprv_ne_u : prv ≠ u := fun h => by
    have := congrArg (fun p : Fin N × Fin N => p.1.val) h; dsimp [prv] at this; omega
  have hu_ge_lo : rowLoCap ≤ u.1.val := by
    by_contra hlt
    have := hst.lowPredAssigned u hau hne00 (by omega) ⟨0, Nat.clog_pos (by decide) (by
      have := Nat.pos_of_ne_zero (NeZero.ne N); omega)⟩
    rw [hno_p] at this; simp at this
  have hprv_none_a : r (Sum.inl prv) = none := by
    by_contra hne; apply hfresh
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Or.inl (Option.isSome_iff_ne_none.mpr hne)⟩
  have hprv_none_s : ∀ t, r (Sum.inr (false, prv, t)) = none := fun t => by
    by_contra hne; apply hfresh
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Or.inr (Or.inl ⟨t, Option.isSome_iff_ne_none.mpr hne⟩)⟩
  have hprv_none_p : ∀ t, r (Sum.inr (true, prv, t)) = none := fun t => by
    by_contra hne; apply hfresh
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Or.inr (Or.inr ⟨t, Option.isSome_iff_ne_none.mpr hne⟩)⟩
  have hxr_of : ∀ x, r'.Extends x → r.Extends x := fun x hx w b hw => hx w b (by
    cases w with
    | inl v =>
      by_cases hvp : v = prv
      · subst hvp; rw [hprv_none_a] at hw; cases hw
      · simp [r', patchBackward, prv, hvp, hw]
    | inr p =>
      rcases p with ⟨isPred, v, t⟩
      cases isPred with
      | true =>
        by_cases hvu : v = u
        · subst hvu; rw [hno_p t] at hw; cases hw
        · simp [r', patchBackward, hvu, hw]
      | false =>
        by_cases hvp : v = prv
        · subst hvp; rw [hprv_none_s t] at hw; cases hw
        · simp [r', patchBackward, prv, hvp, hw])
  have hcard' : (eoplStarTouched r').card ≤ (eoplStarTouched r).card + 2 := by
    have hsub : eoplStarTouched r' ⊆ insert prv (insert u (eoplStarTouched r)) := by
      intro w hw
      rw [eoplStarTouched, Finset.mem_filter] at hw
      by_cases hwp : w = prv
      · subst hwp; exact Finset.mem_insert_self _ _
      · by_cases hwu : w = u
        · subst hwu; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩))
          simpa [r', patchBackward, prv, hwp, hwu] using hw.2
    exact le_trans (Finset.card_le_card hsub)
      (le_trans (Finset.card_insert_le _ _)
        (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
  have hpred_u : ∀ x, r'.Extends x → eoplStarPred x u = some c := fun x hx => by
    unfold eoplStarPred
    have hbf : (fun t => x (Sum.inr (true, u, t))) =
        fun t => encodeOpt N (ptrBits N) (some c) t := funext fun t =>
      hx _ _ (by simp [r', patchBackward])
    rw [hbf, decodeOpt_encodeOpt (lt_two_pow_ptrBits N)]
  have hsucc_prv : ∀ x, r'.Extends x → eoplStarSucc x prv = some u.2 := fun x hx => by
    unfold eoplStarSucc
    have hbf : (fun t => x (Sum.inr (false, prv, t))) =
        fun t => encodeOpt N (ptrBits N) (some u.2) t := funext fun t =>
      hx _ _ (by simp [r', patchBackward, prv])
    rw [hbf, decodeOpt_encodeOpt (lt_two_pow_ptrBits N)]
  have hst' : EoPLStarAdvState N r' (rowLoCap - 1) rowHiCap := {
    zeroActive := by
      dsimp only [r', patchBackward]
      split_ifs
      · rfl
      · exact hst.zeroActive
    activeRowLt := fun w hw => by
      by_cases hwp : w = prv
      · subst hwp; have := hst.activeRowLt u hau; dsimp [prv]; omega
      · exact hst.activeRowLt w (by simpa [r', patchBackward, prv, hwp] using hw)
    lowPredAssigned := fun w hw hne hlow t => by
      by_cases hwp : w = prv
      · subst hwp; dsimp [prv] at hlow; omega
      · by_cases hwu : w = u
        · subst hwu; simp [r', patchBackward]
        · have hw' : r (Sum.inl w) = some true := by simpa [r', patchBackward, prv, hwp] using hw
          simpa [r', patchBackward, hwu] using hst.lowPredAssigned w hw' hne (by omega) t
    succComplete := fun w t₀ ht₀ => by
      by_cases hwp : w = prv
      · subst hwp
        refine ⟨by simp [r', patchBackward, prv],
          fun hf => by simp [r', patchBackward, prv] at hf,
          fun _ => ?_⟩
        have hlt : prv.1.val + 1 < N := by dsimp [prv]; have := u.1.isLt; omega
        have hnxt_eq : (⟨prv.1.val + 1, hlt⟩, u.2) = u :=
          Prod.ext (Fin.ext (by dsimp [prv]; omega)) rfl
        refine ⟨hlt, u.2, fun t => by simp [r', patchBackward, prv], hsucc_prv, ?_, ?_, ?_⟩
        · rw [hnxt_eq]; simp [r', patchBackward, prv, hprv_ne_u.symm, hau]
        · intro t; rw [hnxt_eq]; simp [r', patchBackward]
        · intro x hx; rw [hnxt_eq]; exact hpred_u x hx
      · have ht₀' : (r (Sum.inr (false, w, t₀))).isSome := by
          simpa [r', patchBackward, prv, hwp] using ht₀
        obtain ⟨h1, h2, h3⟩ := hst.succComplete w t₀ ht₀'
        refine ⟨by simpa [r', patchBackward, prv, hwp] using h1, fun hf => ?_, fun ht => ?_⟩
        · have hf' : r (Sum.inl w) = some false := by simpa [r', patchBackward, prv, hwp] using hf
          obtain ⟨hb, hn⟩ := h2 hf'
          exact ⟨fun t => by simpa [r', patchBackward, prv, hwp] using hb t,
            fun x hx => hn x (hxr_of x hx)⟩
        · have ht' : r (Sum.inl w) = some true := by simpa [r', patchBackward, prv, hwp] using ht
          obtain ⟨h, c', hb, hsc, ha', hbp, hpc⟩ := h3 ht'
          refine ⟨h, c', fun t => by simpa [r', patchBackward, prv, hwp] using hb t,
            fun x hx => hsc x (hxr_of x hx),
            by dsimp only [r', patchBackward]; split_ifs <;> simp [ha'],
            fun t => by
              dsimp only [r', patchBackward]; split_ifs <;> first | exact rfl | exact hbp t,
            fun x hx => hpc x (hxr_of x hx)⟩
    predComplete := fun w t₀ ht₀ => by
      by_cases hwu : w = u
      · subst hwu
        refine ⟨by simp [r', patchBackward, prv, hprv_ne_u.symm, hau],
          fun hf => by simp [r', patchBackward, prv, hprv_ne_u.symm, hau] at hf,
          fun _ _ => ⟨hpos, c, fun t => by simp [r', patchBackward], hpred_u,
            by simp [r', patchBackward], fun t => by simp [r', patchBackward], hsucc_prv⟩⟩
      · have ht₀' : (r (Sum.inr (true, w, t₀))).isSome := by
          simpa [r', patchBackward, hwu] using ht₀
        have hwp : w ≠ prv := fun h => by
          subst h; rw [hprv_none_p t₀] at ht₀'; cases ht₀'
        obtain ⟨h1, h2, h3⟩ := hst.predComplete w t₀ ht₀'
        refine ⟨by simpa [r', patchBackward, prv, hwp] using h1, fun hf => ?_, fun ht hne => ?_⟩
        · have hf' : r (Sum.inl w) = some false := by simpa [r', patchBackward, prv, hwp] using hf
          obtain ⟨hb, hn⟩ := h2 hf'
          exact ⟨fun t => by simpa [r', patchBackward, hwu] using hb t,
            fun x hx => hn x (hxr_of x hx)⟩
        · have ht' : r (Sum.inl w) = some true := by simpa [r', patchBackward, prv, hwp] using ht
          obtain ⟨h, c', hb, hpc, ha', hbs, hsc⟩ := h3 ht' hne
          refine ⟨h, c', fun t => by simpa [r', patchBackward, hwu] using hb t,
            fun x hx => hpc x (hxr_of x hx),
            by dsimp only [r', patchBackward]; split_ifs <;> simp [ha'],
            fun t => by
              dsimp only [r', patchBackward]; split_ifs <;> first | exact rfl | exact hbs t,
            fun x hx => hsc x (hxr_of x hx)⟩
  }
  exact ⟨hst', hcard', hxr_of⟩

/-- **Adversary depth lower bound for `EOPL*_N`**: no decision tree of depth `≤ d` can solve
`(eoplStarProblem N ↾ r)` when `EoPLStarAdvState N r rowLoCap rowHiCap` holds with room at both
ends and enough untouched columns. -/
public theorem eoplStar_adversary_lb {N : ℕ} [NeZero N] :
    ∀ (d : ℕ) (T : DecisionTree (EoPLStarVar N) (Fin N × Fin N))
      (r : PartialAssign (EoPLStarVar N)) (rowLoCap rowHiCap : ℕ),
      T.depth ≤ d →
      EoPLStarAdvState N r rowLoCap rowHiCap →
      (eoplStarTouched r).card + 2 * d + 4 < N →
      d + 2 ≤ rowLoCap →
      rowHiCap + d + 2 ≤ N →
      ¬ dtSolvesRestricted (eoplStarProblem N) r T
  | d, DecisionTree.leaf o, r, rowLoCap, rowHiCap, _, hst, hcard, hlo, hhi => by
    classical
    intro hsolve
    have hpb_pos : 0 < ptrBits N := Nat.clog_pos (by decide) (by
      have := Nat.pos_of_ne_zero (NeZero.ne N); omega)
    let t0 : Fin (ptrBits N) := ⟨0, hpb_pos⟩
    by_cases hao : r (Sum.inl o) = some true
    · -- `o` is active: ensure both `s_o` and (if `o ≠ (0, 0)`) `p_o` are matched in `r₂`.
      have ho_lt : o.1.val + 1 < N := by have := hst.activeRowLt o hao; omega
      -- Step A: patch forward edge if `s_o` is unassigned.
      have hstep1 : ∃ r₁ : PartialAssign (EoPLStarVar N),
          EoPLStarAdvState N r₁ rowLoCap (rowHiCap + 1) ∧
          (eoplStarTouched r₁).card ≤ (eoplStarTouched r).card + 2 ∧
          (∀ x, r₁.Extends x → r.Extends x) ∧
          r₁ (Sum.inl o) = some true ∧
          (r₁ (Sum.inr (false, o, t0))).isSome := by
        by_cases hso : ∃ t, (r (Sum.inr (false, o, t))).isSome
        · rcases hso with ⟨t, ht⟩
          obtain ⟨_, _, hsc⟩ := hst.succComplete o t ht
          obtain ⟨_, _, hbits, _, _, _, _⟩ := hsc hao
          exact ⟨r, {
            zeroActive := hst.zeroActive
            activeRowLt := fun w hw => Nat.lt_succ_of_lt (hst.activeRowLt w hw)
            lowPredAssigned := hst.lowPredAssigned
            succComplete := hst.succComplete
            predComplete := hst.predComplete
          }, Nat.le_add_right _ _, fun _ h => h, hao, hbits t0⟩
        · push Not at hso
          have hno_s : ∀ t, r (Sum.inr (false, o, t)) = none := fun t =>
            Option.not_isSome_iff_eq_none.mp (hso t)
          obtain ⟨c, hc_fresh⟩ := exists_fresh_col r ⟨o.1.val + 1, ho_lt⟩ (by omega)
          obtain ⟨hst1, hcard1, hxr1⟩ :=
            patchForward_advState r rowLoCap rowHiCap hst o hao hno_s ho_lt c hc_fresh
          have hne_o : o ≠ (⟨o.1.val + 1, ho_lt⟩, c) := fun h => by
            have := congrArg (fun p : Fin N × Fin N => p.1.val) h; dsimp at this; omega
          exact ⟨patchForward r o ho_lt c, hst1, hcard1, hxr1,
            by simp [patchForward, hne_o, hao], by simp [patchForward]⟩
      rcases hstep1 with ⟨r₁, hst1, hcard1, hxr1, hao1, hso1⟩
      -- Step B: if `o ≠ (0, 0)`, also patch backward edge if `p_o` is unassigned.
      have hstep2 : ∃ r₂ : PartialAssign (EoPLStarVar N),
          EoPLStarAdvState N r₂ (rowLoCap - 1) (rowHiCap + 1) ∧
          (∀ x, r₂.Extends x → r.Extends x) ∧
          r₂ (Sum.inl o) = some true ∧
          (r₂ (Sum.inr (false, o, t0))).isSome ∧
          ((o.1.val ≠ 0 ∨ o.2.val ≠ 0) → (r₂ (Sum.inr (true, o, t0))).isSome) := by
        by_cases hnz : o.1.val ≠ 0 ∨ o.2.val ≠ 0
        · by_cases hpo : ∃ t, (r₁ (Sum.inr (true, o, t))).isSome
          · rcases hpo with ⟨t, ht⟩
            obtain ⟨_, _, hpc⟩ := hst1.predComplete o t ht
            obtain ⟨_, _, hbits, _, _, _, _⟩ := hpc hao1 hnz
            exact ⟨r₁, {
              zeroActive := hst1.zeroActive
              activeRowLt := hst1.activeRowLt
              lowPredAssigned := fun w hw hwnz hlt =>
                hst1.lowPredAssigned w hw hwnz (by omega)
              succComplete := hst1.succComplete
              predComplete := hst1.predComplete
            }, hxr1, hao1, hso1, fun _ => hbits t0⟩
          · push Not at hpo
            have hno_p : ∀ t, r₁ (Sum.inr (true, o, t)) = none := fun t =>
              Option.not_isSome_iff_eq_none.mp (hpo t)
            have ho_pos : 0 < o.1.val := by
              by_contra h0; push Not at h0
              have := hst1.lowPredAssigned o hao1 hnz (by omega) t0
              simp [hno_p t0] at this
            obtain ⟨c, hc_fresh⟩ := exists_fresh_col r₁ ⟨o.1.val - 1, by omega⟩ (by omega)
            obtain ⟨hst2, _, hxr2⟩ :=
              patchBackward_advState r₁ rowLoCap (rowHiCap + 1) hst1 o hao1 hnz hno_p ho_pos c
                hc_fresh
            have hne_o : o ≠ (⟨o.1.val - 1, by omega⟩, c) := fun h => by
              have := congrArg (fun p : Fin N × Fin N => p.1.val) h; dsimp at this; omega
            refine ⟨patchBackward r₁ o ho_pos c, hst2, fun x hx => hxr1 x (hxr2 x hx),
              by simp [patchBackward, hne_o, hao1], ?_, fun _ => by simp [patchBackward]⟩
            simp [patchBackward, hne_o, hso1]
        · exact ⟨r₁, {
            zeroActive := hst1.zeroActive
            activeRowLt := hst1.activeRowLt
            lowPredAssigned := fun w hw hwnz hlt =>
              hst1.lowPredAssigned w hw hwnz (by omega)
            succComplete := hst1.succComplete
            predComplete := hst1.predComplete
          }, hxr1, hao1, hso1, fun h => (hnz h).elim⟩
      rcases hstep2 with ⟨r₂, hst2, hxr2, hao2, hso2, hpo2⟩
      -- Extend `r₂` by defaulting all unassigned bits to `false`.
      let x : EoPLStarVar N → Bool := fun v => (r₂ v).getD false
      have hxr2_x : r₂.Extends x := fun v b hv => by simp [x, hv]
      have hao_t : eoplStarActive x o = true := hxr2_x _ true hao2
      obtain ⟨_, _, hsc2⟩ := hst2.succComplete o t0 hso2
      obtain ⟨hsucc_lt, c_s, _, hsucc_eq, hnxt_act, _, hnxt_pred⟩ := hsc2 hao2
      have hrel := hsolve x (hxr2 x hxr2_x)
      dsimp only [eoplStarProblem, DecisionTree.eval_leaf] at hrel
      rcases hrel with ⟨_, _, ha0⟩ | ⟨hrow_end, _⟩ | ⟨_, _, hsn⟩ |
          ⟨hlt, c, _, hs_eq, hbad⟩ | ⟨_, hnz, hpn⟩ |
          ⟨hpos, c, _, hp_eq, hbad⟩ | ⟨hna, _⟩
      · rw [hao_t] at ha0; cases ha0
      · omega
      · rw [hsucc_eq x hxr2_x] at hsn; cases hsn
      · rw [hsucc_eq x hxr2_x] at hs_eq
        have hce : c = c_s := Option.some.inj hs_eq.symm
        subst hce
        have hn_eq : ((⟨o.1.val + 1, hlt⟩ : Fin N), c) = ((⟨o.1.val + 1, hsucc_lt⟩ : Fin N), c) :=
          rfl
        rcases hbad with hna' | hne'
        · have ht := hxr2_x _ true hnxt_act
          rw [hn_eq] at hna'
          change x _ = false at hna'
          rw [ht] at hna'; cases hna'
        · exact hne' (by rw [hn_eq]; exact hnxt_pred x hxr2_x)
      · obtain ⟨_, _, hpc2⟩ := hst2.predComplete o t0 (hpo2 hnz)
        obtain ⟨hpred_pos, c_p, _, hpred_eq, _, _, _⟩ := hpc2 hao2 hnz
        rcases hpn with h0 | hpn
        · omega
        · rw [hpred_eq x hxr2_x] at hpn; cases hpn
      · have hnz : o.1.val ≠ 0 ∨ o.2.val ≠ 0 := Or.inl (by omega)
        obtain ⟨_, _, hpc2⟩ := hst2.predComplete o t0 (hpo2 hnz)
        obtain ⟨_, c_p, _, hpred_eq, hprv_act, _, hprv_succ⟩ := hpc2 hao2 hnz
        rw [hpred_eq x hxr2_x] at hp_eq
        have hce : c = c_p := Option.some.inj hp_eq.symm
        subst hce
        rcases hbad with hna' | hne'
        · have ht := hxr2_x _ true hprv_act
          change x _ = false at hna'
          rw [ht] at hna'; cases hna'
        · exact hne' (hprv_succ x hxr2_x)
      · rw [hao_t] at hna; cases hna
    · -- `r (Sum.inl o) ≠ some true`: default all unassigned bits to `false`!
      let x : EoPLStarVar N → Bool := fun v => (r v).getD false
      have hxr : r.Extends x := fun v b hv => by simp [x, hv]
      have hao_f : x (Sum.inl o) = false := by
        cases h : r (Sum.inl o) with
        | none => simp [x, h]
        | some b =>
          cases b with
          | false => simp [x, h]
          | true => exact (hao h).elim
      have hso_none : eoplStarSucc x o = none := by
        by_cases hs : ∃ t, (r (Sum.inr (false, o, t))).isSome
        · rcases hs with ⟨t, ht⟩
          obtain ⟨ha_s, hfa, _⟩ := hst.succComplete o t ht
          have hrf : r (Sum.inl o) = some false := by
            cases h : r (Sum.inl o) with
            | none => simp [h] at ha_s
            | some b => cases b with | false => rfl | true => exact (hao h).elim
          exact (hfa hrf).2 x hxr
        · push Not at hs
          unfold eoplStarSucc
          have hbf : (fun t => x (Sum.inr (false, o, t))) = fun _ => false := by
            funext t
            cases hrt : r (Sum.inr (false, o, t)) with
            | none => simp [x, hrt]
            | some _ => exact (hs t (by simp [hrt])).elim
          rw [hbf]; exact decodeOpt_all_false N
      have hpo_none : eoplStarPred x o = none := by
        by_cases hp : ∃ t, (r (Sum.inr (true, o, t))).isSome
        · rcases hp with ⟨t, ht⟩
          obtain ⟨ha_s, hfa, _⟩ := hst.predComplete o t ht
          have hrf : r (Sum.inl o) = some false := by
            cases h : r (Sum.inl o) with
            | none => simp [h] at ha_s
            | some b => cases b with | false => rfl | true => exact (hao h).elim
          exact (hfa hrf).2 x hxr
        · push Not at hp
          unfold eoplStarPred
          have hbf : (fun t => x (Sum.inr (true, o, t))) = fun _ => false := by
            funext t
            cases hrt : r (Sum.inr (true, o, t)) with
            | none => simp [x, hrt]
            | some _ => exact (hp t (by simp [hrt])).elim
          rw [hbf]; exact decodeOpt_all_false N
      have hrel := hsolve x hxr
      dsimp only [eoplStarProblem, DecisionTree.eval_leaf] at hrel
      rcases hrel with ⟨h1, h2, _⟩ | ⟨_, ha⟩ | ⟨_, ha, _⟩ | ⟨_, _, ha, _⟩ |
          ⟨ha, _⟩ | ⟨_, _, ha, _⟩ | ⟨_, hne | hne⟩
      · have ho0 : o = (⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩,
            ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩) := Prod.ext (Fin.ext h1) (Fin.ext h2)
        rw [ho0] at hao_f
        have := hxr _ true hst.zeroActive
        rw [this] at hao_f; cases hao_f
      · simp [eoplStarActive, hao_f] at ha
      · simp [eoplStarActive, hao_f] at ha
      · simp [eoplStarActive, hao_f] at ha
      · simp [eoplStarActive, hao_f] at ha
      · simp [eoplStarActive, hao_f] at ha
      · exact hne hso_none
      · exact hne hpo_none
  | 0, DecisionTree.node _ _ _, _, _, _, hd, _, _, _, _ => by
    simp [DecisionTree.depth_node] at hd
  | d + 1, DecisionTree.node v l rtree, r, rowLoCap, rowHiCap, hd, hst, hcard, hlo, hhi => by
    classical
    intro hsolve
    rw [DecisionTree.depth_node] at hd
    have hdl : l.depth ≤ d := by omega
    have hdr : rtree.depth ≤ d := by omega
    cases hrv : r v with
    | some b =>
      cases b with
      | false =>
        refine eoplStar_adversary_lb d l r rowLoCap rowHiCap hdl hst (by omega) (by omega)
          (by omega) fun x hx => ?_
        have := hsolve x hx; rw [DecisionTree.eval_node, hx v false hrv] at this; exact this
      | true =>
        refine eoplStar_adversary_lb d rtree r rowLoCap rowHiCap hdr hst (by omega) (by omega)
          (by omega) fun x hx => ?_
        have := hsolve x hx; rw [DecisionTree.eval_node, hx v true hrv] at this; exact this
    | none =>
      -- Helper: set an untouched node `u` to `a_u = false, s_u = none, p_u = none`.
      have hkill_node : ∀ (u : Fin N × Fin N), r (Sum.inl u) = none →
          ∃ r' : PartialAssign (EoPLStarVar N),
            EoPLStarAdvState N r' rowLoCap rowHiCap ∧
            (eoplStarTouched r').card ≤ (eoplStarTouched r).card + 1 ∧
            (∀ x, r'.Extends x → r.Extends x) ∧
            r' (Sum.inl u) = some false ∧
            (∀ isPred t, r' (Sum.inr (isPred, u, t)) = some false) := by
        intro u hau
        have hno_s : ∀ t, r (Sum.inr (false, u, t)) = none := fun t => by
          by_contra hne
          have := (hst.succComplete u t (Option.isSome_iff_ne_none.mpr hne)).1
          simp [hau] at this
        have hno_p : ∀ t, r (Sum.inr (true, u, t)) = none := fun t => by
          by_contra hne
          have := (hst.predComplete u t (Option.isSome_iff_ne_none.mpr hne)).1
          simp [hau] at this
        let r' : PartialAssign (EoPLStarVar N) := fun w =>
          match w with
          | Sum.inl z => if z = u then some false else r w
          | Sum.inr (_, z, _) => if z = u then some false else r w
        have hu_ne0 : u ≠ (⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩,
            ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩) := fun h => by
          subst h; rw [hst.zeroActive] at hau; cases hau
        have hxr_of : ∀ x, r'.Extends x → r.Extends x := fun x hx w b hw => hx w b (by
          cases w with
          | inl z =>
            by_cases hzu : z = u
            · subst hzu; rw [hau] at hw; cases hw
            · simp [r', hzu, hw]
          | inr p =>
            rcases p with ⟨isPred, z, t⟩
            by_cases hzu : z = u
            · subst hzu; cases isPred
              · rw [hno_s t] at hw; cases hw
              · rw [hno_p t] at hw; cases hw
            · simp [r', hzu, hw])
        have hcard' : (eoplStarTouched r').card ≤ (eoplStarTouched r).card + 1 := by
          have hsub : eoplStarTouched r' ⊆ insert u (eoplStarTouched r) := by
            intro w hw
            rw [eoplStarTouched, Finset.mem_filter] at hw
            by_cases hwu : w = u
            · subst hwu; exact Finset.mem_insert_self _ _
            · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
              simpa [r', hwu] using hw.2
          exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
        refine ⟨r', {
          zeroActive := by
            dsimp only [r']
            rw [ite_eq_right hu_ne0.symm]
            exact hst.zeroActive
          activeRowLt := fun w hw => by
            by_cases hwu : w = u
            · subst hwu; simp [r'] at hw
            · exact hst.activeRowLt w (by simpa [r', hwu] using hw)
          lowPredAssigned := fun w hw hne hlow t => by
            have hwu : w ≠ u := fun h => by subst h; simp [r'] at hw
            simpa [r', hwu] using hst.lowPredAssigned w (by simpa [r', hwu] using hw) hne hlow t
          succComplete := fun w t₀ ht₀ => by
            by_cases hwu : w = u
            · subst hwu
              refine ⟨by simp [r'], fun _ => ⟨fun t => by simp [r'], fun x hx => ?_⟩,
                fun ht => by simp [r'] at ht⟩
              unfold eoplStarSucc
              have hbf : (fun t => x (Sum.inr (false, w, t))) = fun _ => false := funext fun t =>
                hx _ false (by simp [r'])
              rw [hbf]; exact decodeOpt_all_false N
            · have ht₀' : (r (Sum.inr (false, w, t₀))).isSome := by simpa [r', hwu] using ht₀
              obtain ⟨h1, h2, h3⟩ := hst.succComplete w t₀ ht₀'
              refine ⟨by simpa [r', hwu] using h1, fun hf => ?_, fun ht => ?_⟩
              · obtain ⟨hb, hn⟩ := h2 (by simpa [r', hwu] using hf)
                exact ⟨fun t => by simpa [r', hwu] using hb t, fun x hx => hn x (hxr_of x hx)⟩
              · obtain ⟨h, c', hb, hsc, ha', hbp, hpc⟩ := h3 (by simpa [r', hwu] using ht)
                have hne : (⟨w.1.val + 1, h⟩, c') ≠ u := fun heq => by
                  subst heq; rw [ha'] at hau; cases hau
                exact ⟨h, c', fun t => by simpa [r', hwu] using hb t,
                  fun x hx => hsc x (hxr_of x hx), by simp [r', hne, ha'],
                  fun t => by simpa [r', hne] using hbp t, fun x hx => hpc x (hxr_of x hx)⟩
          predComplete := fun w t₀ ht₀ => by
            by_cases hwu : w = u
            · subst hwu
              refine ⟨by simp [r'], fun _ => ⟨fun t => by simp [r'], fun x hx => ?_⟩,
                fun ht _ => by simp [r'] at ht⟩
              unfold eoplStarPred
              have hbf : (fun t => x (Sum.inr (true, w, t))) = fun _ => false := funext fun t =>
                hx _ false (by simp [r'])
              rw [hbf]; exact decodeOpt_all_false N
            · have ht₀' : (r (Sum.inr (true, w, t₀))).isSome := by simpa [r', hwu] using ht₀
              obtain ⟨h1, h2, h3⟩ := hst.predComplete w t₀ ht₀'
              refine ⟨by simpa [r', hwu] using h1, fun hf => ?_, fun ht hne00 => ?_⟩
              · obtain ⟨hb, hn⟩ := h2 (by simpa [r', hwu] using hf)
                exact ⟨fun t => by simpa [r', hwu] using hb t, fun x hx => hn x (hxr_of x hx)⟩
              · obtain ⟨h, c', hb, hpc, ha', hbs, hsc⟩ := h3 (by simpa [r', hwu] using ht) hne00
                have hne : (⟨w.1.val - 1, by omega⟩, c') ≠ u := fun heq => by
                  rw [heq] at ha'; rw [ha'] at hau; cases hau
                exact ⟨h, c', fun t => by simpa [r', hwu] using hb t,
                  fun x hx => hpc x (hxr_of x hx), by simp [r', hne, ha'],
                  fun t => by simpa [r', hne] using hbs t, fun x hx => hsc x (hxr_of x hx)⟩
        }, hcard', hxr_of, by simp [r'], fun _ _ => by simp [r']⟩
      cases v with
      | inl u =>
        obtain ⟨r', hst', hcard', hxr_of, hau', _⟩ := hkill_node u hrv
        refine eoplStar_adversary_lb d l r' rowLoCap rowHiCap hdl hst' (by omega) (by omega)
          (by omega) fun x hx => ?_
        have := hsolve x (hxr_of x hx)
        rw [DecisionTree.eval_node, hx (Sum.inl u) false hau'] at this; exact this
      | inr p =>
        rcases p with ⟨isPred, u, bit⟩
        cases hau : r (Sum.inl u) with
        | none =>
          obtain ⟨r', hst', hcard', hxr_of, _, hbits'⟩ := hkill_node u hau
          refine eoplStar_adversary_lb d l r' rowLoCap rowHiCap hdl hst' (by omega) (by omega)
            (by omega) fun x hx => ?_
          have := hsolve x (hxr_of x hx)
          rw [DecisionTree.eval_node, hx _ false (hbits' isPred bit)] at this; exact this
        | some ba =>
          cases ba with
          | false =>
            -- `a_u = some false` and `r (Sum.inr (isPred, u, bit)) = none`: no bit of this pointer
            -- is assigned yet; assign all `ptrBits N` bits of `(isPred, u)` to `false` (`none`)!
            have hno_ptr : ∀ t, r (Sum.inr (isPred, u, t)) = none := fun t => by
              by_contra hne
              cases isPred with
              | false =>
                have := ((hst.succComplete u t (Option.isSome_iff_ne_none.mpr hne)).2.1 hau).1 bit
                rw [hrv] at this; simp at this
              | true =>
                have := ((hst.predComplete u t (Option.isSome_iff_ne_none.mpr hne)).2.1 hau).1 bit
                rw [hrv] at this; simp at this
            let r' : PartialAssign (EoPLStarVar N) := fun w =>
              match w with
              | Sum.inr (ip, z, _) => if ip = isPred ∧ z = u then some false else r w
              | Sum.inl _ => r w
            have hxr_of : ∀ x, r'.Extends x → r.Extends x := fun x hx w b hw => hx w b (by
              cases w with
              | inl _ => exact hw
              | inr q =>
                rcases q with ⟨ip, z, t⟩
                by_cases h : ip = isPred ∧ z = u
                · rcases h with ⟨rfl, rfl⟩; rw [hno_ptr t] at hw; cases hw
                · simp [r', h, hw])
            have hcard' : (eoplStarTouched r').card ≤ (eoplStarTouched r).card + 1 := by
              have hsub : eoplStarTouched r' ⊆ insert u (eoplStarTouched r) := by
                intro w hw
                rw [eoplStarTouched, Finset.mem_filter] at hw
                by_cases hwu : w = u
                · subst hwu; exact Finset.mem_insert_self _ _
                · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
                  simpa [r', hwu] using hw.2
              exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
            have hst' : EoPLStarAdvState N r' rowLoCap rowHiCap := {
              zeroActive := hst.zeroActive
              activeRowLt := hst.activeRowLt
              lowPredAssigned := fun w hw hne hlow t => by
                have hwu : w ≠ u := fun h => by
                  subst h; dsimp only [r'] at hw; rw [hau] at hw; cases hw
                simpa [r', hwu] using hst.lowPredAssigned w hw hne hlow t
              succComplete := fun w t₀ ht₀ => by
                by_cases h : isPred = false ∧ w = u
                · rcases h with ⟨rfl, rfl⟩
                  refine ⟨by simp [r', hau], fun _ => ⟨fun t => by simp [r'], fun x hx => ?_⟩,
                    fun ht => by simp [r', hau] at ht⟩
                  unfold eoplStarSucc
                  have hbf : (fun t => x (Sum.inr (false, w, t))) = fun _ => false :=
                    funext fun t => hx _ false (by simp [r'])
                  rw [hbf]; exact decodeOpt_all_false N
                · have ht₀' : (r (Sum.inr (false, w, t₀))).isSome := by simpa [r', h] using ht₀
                  obtain ⟨h1, h2, h3⟩ := hst.succComplete w t₀ ht₀'
                  refine ⟨h1, fun hf => ?_, fun ht => ?_⟩
                  · obtain ⟨hb, hn⟩ := h2 hf
                    exact ⟨fun t => by simpa [r', h] using hb t, fun x hx => hn x (hxr_of x hx)⟩
                  · obtain ⟨hlt, c', hb, hsc, ha', hbp, hpc⟩ := h3 ht
                    refine ⟨hlt, c', fun t => by simpa [r', h] using hb t,
                      fun x hx => hsc x (hxr_of x hx), ha',
                      fun t => by dsimp only [r']; split_ifs <;> first | exact rfl | exact hbp t,
                      fun x hx => hpc x (hxr_of x hx)⟩
              predComplete := fun w t₀ ht₀ => by
                by_cases h : isPred = true ∧ w = u
                · rcases h with ⟨rfl, rfl⟩
                  refine ⟨by simp [r', hau], fun _ => ⟨fun t => by simp [r'], fun x hx => ?_⟩,
                    fun ht _ => by simp [r', hau] at ht⟩
                  unfold eoplStarPred
                  have hbf : (fun t => x (Sum.inr (true, w, t))) = fun _ => false := funext fun t =>
                    hx _ false (by simp [r'])
                  rw [hbf]; exact decodeOpt_all_false N
                · have ht₀' : (r (Sum.inr (true, w, t₀))).isSome := by simpa [r', h] using ht₀
                  obtain ⟨h1, h2, h3⟩ := hst.predComplete w t₀ ht₀'
                  refine ⟨h1, fun hf => ?_, fun ht hne => ?_⟩
                  · obtain ⟨hb, hn⟩ := h2 hf
                    exact ⟨fun t => by simpa [r', h] using hb t, fun x hx => hn x (hxr_of x hx)⟩
                  · obtain ⟨hpos, c', hb, hpc, ha', hbs, hsc⟩ := h3 ht hne
                    refine ⟨hpos, c', fun t => by simpa [r', h] using hb t,
                      fun x hx => hpc x (hxr_of x hx), ha',
                      fun t => by dsimp only [r']; split_ifs <;> first | exact rfl | exact hbs t,
                      fun x hx => hsc x (hxr_of x hx)⟩
            }
            refine eoplStar_adversary_lb d l r' rowLoCap rowHiCap hdl hst' (by omega) (by omega)
              (by omega) fun x hx => ?_
            have := hsolve x (hxr_of x hx)
            rw [DecisionTree.eval_node, hx _ false (by simp [r'])] at this; exact this
          | true =>
            -- `a_u = some true`!
            cases isPred with
            | false =>
              have hno_s : ∀ t, r (Sum.inr (false, u, t)) = none := fun t => by
                by_contra hne
                obtain ⟨_, _, hbits, _, _, _, _⟩ :=
                  (hst.succComplete u t (Option.isSome_iff_ne_none.mpr hne)).2.2 hau
                have := hbits bit; rw [hrv] at this; simp at this
              have hlt : u.1.val + 1 < N := by have := hst.activeRowLt u hau; omega
              obtain ⟨c, hc_fresh⟩ := exists_fresh_col r ⟨u.1.val + 1, hlt⟩ (by omega)
              obtain ⟨hst', hcard', hxr_of⟩ :=
                patchForward_advState r rowLoCap rowHiCap hst u hau hno_s hlt c hc_fresh
              cases hb : encodeOpt N (ptrBits N) (some c) bit with
              | false =>
                refine eoplStar_adversary_lb d l (patchForward r u hlt c) rowLoCap (rowHiCap + 1)
                  hdl hst' (by omega) (by omega) (by omega) fun x hx => ?_
                have := hsolve x (hxr_of x hx)
                rw [DecisionTree.eval_node, hx _ false (by simp [patchForward, hb])] at this
                exact this
              | true =>
                refine eoplStar_adversary_lb d rtree (patchForward r u hlt c) rowLoCap
                  (rowHiCap + 1) hdr hst' (by omega) (by omega) (by omega) fun x hx => ?_
                have := hsolve x (hxr_of x hx)
                rw [DecisionTree.eval_node, hx _ true (by simp [patchForward, hb])] at this
                exact this
            | true =>
              by_cases hu00 : u.1.val = 0 ∧ u.2.val = 0
              · -- `u = (0, 0)`: `p_{(0,0)}` does not affect `eoplStarRel`; set `p[bit] = 0`.
                let r' : PartialAssign (EoPLStarVar N) :=
                  Function.update r (Sum.inr (true, u, bit)) (some false)
                have hxr_of : ∀ x, r'.Extends x → r.Extends x := fun x hx w b hw => hx w b (by
                  have hne : w ≠ Sum.inr (true, u, bit) := fun h => by
                    subst h; rw [hrv] at hw; cases hw
                  simp [r', hne, hw])
                have hcard' : (eoplStarTouched r').card ≤ (eoplStarTouched r).card + 1 := by
                  have hsub : eoplStarTouched r' ⊆ insert u (eoplStarTouched r) := by
                    intro w hw
                    rw [eoplStarTouched, Finset.mem_filter] at hw
                    by_cases hwu : w = u
                    · subst hwu; exact Finset.mem_insert_self _ _
                    · refine Finset.mem_insert_of_mem
                        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
                      rcases hw.2 with ha | ⟨t, hs⟩ | ⟨t, hp⟩
                      · exact Or.inl (by simpa [r'] using ha)
                      · exact Or.inr (Or.inl ⟨t, by simpa [r'] using hs⟩)
                      · have hne : (true, w, t) ≠ (true, u, bit) := fun h => by
                          have := congrArg (fun q => q.2.1) h; exact hwu this
                        exact Or.inr (Or.inr ⟨t, by simpa [r', hne] using hp⟩)
                  exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
                have hst' : EoPLStarAdvState N r' rowLoCap rowHiCap := {
                  zeroActive := by
                    dsimp only [r']
                    rw [Function.update_of_ne (by intro h; cases h)]
                    exact hst.zeroActive
                  activeRowLt := fun w hw => hst.activeRowLt w (by simpa [r'] using hw)
                  lowPredAssigned := fun w hw hne hlow t => by
                    have hwu : w ≠ u := fun h => by subst h; rcases hne with h1 | h2 <;> omega
                    have hne' : (true, w, t) ≠ (true, u, bit) := fun h =>
                      hwu (congrArg (fun q => q.2.1) h)
                    simpa [r', hne'] using hst.lowPredAssigned w (by simpa [r'] using hw) hne hlow t
                  succComplete := fun w t₀ ht₀ => by
                    obtain ⟨h1, h2, h3⟩ := hst.succComplete w t₀ (by simpa [r'] using ht₀)
                    refine ⟨by simpa [r'] using h1, fun hf => ?_, fun ht => ?_⟩
                    · obtain ⟨hb, hn⟩ := h2 (by simpa [r'] using hf)
                      exact ⟨fun t => by simpa [r'] using hb t, fun x hx => hn x (hxr_of x hx)⟩
                    · obtain ⟨hlt, c', hb, hsc, ha', hbp, hpc⟩ := h3 (by simpa [r'] using ht)
                      refine ⟨hlt, c', fun t => by simpa [r'] using hb t,
                        fun x hx => hsc x (hxr_of x hx), by simpa [r'] using ha',
                        fun t => by
                          have hne : (⟨w.1.val + 1, hlt⟩, c') ≠ u := fun h => by
                            have := congrArg (fun q : Fin N × Fin N => q.1.val) h
                            dsimp at this; omega
                          have hne' : (true, (⟨w.1.val + 1, hlt⟩, c'), t) ≠ (true, u, bit) :=
                            fun h => hne (congrArg (fun q => q.2.1) h)
                          simpa [r', hne'] using hbp t,
                        fun x hx => hpc x (hxr_of x hx)⟩
                  predComplete := fun w t₀ ht₀ => by
                    by_cases hwu : w = u
                    · subst hwu
                      exact ⟨by simp [r', hau], fun hf => by simp [r', hau] at hf,
                        fun _ hne => by rcases hne with h1 | h2 <;> omega⟩
                    · have hne' : (true, w, t₀) ≠ (true, u, bit) := fun h =>
                        hwu (congrArg (fun q => q.2.1) h)
                      obtain ⟨h1, h2, h3⟩ := hst.predComplete w t₀ (by simpa [r', hne'] using ht₀)
                      refine ⟨by simpa [r'] using h1, fun hf => ?_, fun ht hne => ?_⟩
                      · obtain ⟨hb, hn⟩ := h2 (by simpa [r'] using hf)
                        exact ⟨fun t => by
                          have hne'' : (true, w, t) ≠ (true, u, bit) := fun h =>
                            hwu (congrArg (fun q => q.2.1) h)
                          simpa [r', hne''] using hb t, fun x hx => hn x (hxr_of x hx)⟩
                      · obtain ⟨hpos, c', hb, hpc, ha', hbs, hsc⟩ :=
                          h3 (by simpa [r'] using ht) hne
                        exact ⟨hpos, c', fun t => by
                          have hne'' : (true, w, t) ≠ (true, u, bit) := fun h =>
                            hwu (congrArg (fun q => q.2.1) h)
                          simpa [r', hne''] using hb t,
                          fun x hx => hpc x (hxr_of x hx), by simpa [r'] using ha',
                          fun t => by simpa [r'] using hbs t, fun x hx => hsc x (hxr_of x hx)⟩
                }
                refine eoplStar_adversary_lb d l r' rowLoCap rowHiCap hdl hst' (by omega)
                  (by omega) (by omega) fun x hx => ?_
                have := hsolve x (hxr_of x hx)
                rw [DecisionTree.eval_node, hx _ false (by simp [r'])] at this; exact this
              · -- `u ≠ (0, 0)`, `a_u = some true`: `p_u` is unassigned and `u.1 ≥ rowLoCap`.
                have hne00 : u.1.val ≠ 0 ∨ u.2.val ≠ 0 := by
                  by_cases h1 : u.1.val = 0
                  · exact Or.inr (fun h2 => hu00 ⟨h1, h2⟩)
                  · exact Or.inl h1
                have hno_p : ∀ t, r (Sum.inr (true, u, t)) = none := fun t => by
                  by_contra hne
                  obtain ⟨_, _, hbits, _, _, _, _⟩ :=
                    (hst.predComplete u t (Option.isSome_iff_ne_none.mpr hne)).2.2 hau hne00
                  have := hbits bit; rw [hrv] at this; simp at this
                have hpos : 0 < u.1.val := by
                  by_contra h0
                  have := hst.lowPredAssigned u hau hne00 (by omega) bit
                  rw [hrv] at this; simp at this
                obtain ⟨c, hc_fresh⟩ := exists_fresh_col r ⟨u.1.val - 1, by omega⟩ (by omega)
                obtain ⟨hst', hcard', hxr_of⟩ :=
                  patchBackward_advState r rowLoCap rowHiCap hst u hau hne00 hno_p hpos c hc_fresh
                cases hb : encodeOpt N (ptrBits N) (some c) bit with
                | false =>
                  refine eoplStar_adversary_lb d l (patchBackward r u hpos c) (rowLoCap - 1)
                    rowHiCap hdl hst' (by omega) (by omega) (by omega) fun x hx => ?_
                  have := hsolve x (hxr_of x hx)
                  rw [DecisionTree.eval_node, hx _ false (by simp [patchBackward, hb])] at this
                  exact this
                | true =>
                  refine eoplStar_adversary_lb d rtree (patchBackward r u hpos c) (rowLoCap - 1)
                    rowHiCap hdr hst' (by omega) (by omega) (by omega) fun x hx => ?_
                  have := hsolve x (hxr_of x hx)
                  rw [DecisionTree.eval_node, hx _ true (by simp [patchBackward, hb])] at this
                  exact this

end

end Papers.arxiv_2205_02168
