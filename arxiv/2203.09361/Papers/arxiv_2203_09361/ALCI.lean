module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Jörg Hoffmann, Alisa
   Kovtunova, Markus Krötzsch, Bernhard Nebel, Marcel Steinmetz, "Expressivity of Planning with
   Horn Description Logic Ontologies (Technical Report)", arXiv:2203.09361,
   https://arxiv.org/abs/2203.09361. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09361.ALCIModel
import Papers.arxiv_2203_09361.PDDLFOUpper
import Mathlib.Tactic.Linarith

/-!
# Non-Compilability of $\mathcal{ALCI}$ eKABs (Theorem 6, $\mathcal{ALCI}$ half)

This module proves completeness of the $\mathcal{ALCI}$ ATM reduction (`alciModel_not_bad`),
task well-formedness and plan equivalence (`mkALCIATMTask_wellFormed`, `mkALCIATMTask_plan_iff`),
polynomial encoding size (`alci_domain_enc_poly`), and `alci_no_poly_compilation`.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing Turing.MultiTapeTM

/-! ### Completeness: `alciModel` Avoids `alciBadUCQ` on Accepting Inputs -/

private theorem treePath_not_prefix {kT : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (w : List Bool) {D : ℕ} (hD : 0 < D)
    {k1 k2 : ATMCfgKey} {p1 p2 : List Bool} (hp1 : p1.length = D) (hp2 : p2.length = D)
    (hne : k1 ≠ k2 ∨ p1 ≠ p2) :
    let A := atmKeyPath atm w k1 ++ p1.map ALCIStep.bit
    let B := atmKeyPath atm w k2 ++ p2.map ALCIStep.bit
    A ≠ B ∧ (∀ r, A ++ r ≠ B) ∧ (∀ r, B ++ r ≠ A) := by
  intro A B
  have hNoPre : ∀ {ka kb : ATMCfgKey} {pa pb : List Bool},
      pa.length = D → pb.length = D → ka ≠ kb ∨ pa ≠ pb →
      ∀ r, (atmKeyPath atm w ka ++ pa.map ALCIStep.bit) ++ r ≠
        atmKeyPath atm w kb ++ pb.map ALCIStep.bit := by
    intro ka kb pa pb hpa hpb hne' r heq
    have hKeq : (atmKeyPath atm w ka).length = (atmKeyPath atm w kb).length := by
      by_contra hlen_ne
      rcases lt_or_gt_of_ne hlen_ne with hlt | hgt
      · have hmem : (atmKeyPath atm w kb)[(atmKeyPath atm w ka).length]'(by omega) ∈
            atmKeyPath atm w kb := List.getElem_mem _
        have hget : ((atmKeyPath atm w ka ++ pa.map ALCIStep.bit) ++ r)[
            (atmKeyPath atm w ka).length]? = some (.bit (pa[0]'(by omega))) := by
          rw [List.getElem?_append_left (by simp [hpa]; omega),
            List.getElem?_append_right (le_refl _)]
          simp [List.getElem?_eq_getElem (by omega : 0 < pa.length)]
        have hget2 : (atmKeyPath atm w kb ++ pb.map ALCIStep.bit)[(atmKeyPath atm w ka).length]? =
            some ((atmKeyPath atm w kb)[(atmKeyPath atm w ka).length]'hlt) := by
          rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
        have heq_el : (atmKeyPath atm w kb)[(atmKeyPath atm w ka).length]'hlt =
            .bit (pa[0]'(by omega)) := by
          have := congrArg (fun l => l[(atmKeyPath atm w ka).length]?) heq
          rw [hget, hget2] at this
          exact Option.some.inj this.symm
        exact atmKeyPath_no_bit atm w kb _ hmem (pa[0]'(by omega)) heq_el
      · have hmem : (atmKeyPath atm w ka)[(atmKeyPath atm w kb).length]'hgt ∈
            atmKeyPath atm w ka := List.getElem_mem _
        have hget : ((atmKeyPath atm w ka ++ pa.map ALCIStep.bit) ++ r)[
            (atmKeyPath atm w kb).length]? =
            some ((atmKeyPath atm w ka)[(atmKeyPath atm w kb).length]'hgt) := by
          rw [List.getElem?_append_left (by simp; omega),
            List.getElem?_append_left hgt, List.getElem?_eq_getElem hgt]
        have hget2 : (atmKeyPath atm w kb ++ pb.map ALCIStep.bit)[
            (atmKeyPath atm w kb).length]? = some (.bit (pb[0]'(by omega))) := by
          rw [List.getElem?_append_right (le_refl _)]
          simp [List.getElem?_eq_getElem (by omega : 0 < pb.length)]
        have heq_el : (atmKeyPath atm w ka)[(atmKeyPath atm w kb).length]'hgt =
            .bit (pb[0]'(by omega)) := by
          have := congrArg (fun l => l[(atmKeyPath atm w kb).length]?) heq
          rw [hget, hget2] at this
          exact Option.some.inj this
        exact atmKeyPath_no_bit atm w ka _ hmem (pb[0]'(by omega)) heq_el
    have hKeq2 : atmKeyPath atm w ka = atmKeyPath atm w kb := by
      have htake := congrArg (List.take (atmKeyPath atm w ka).length) heq
      rw [List.append_assoc, List.take_left, hKeq, List.take_left] at htake
      exact htake
    have hka : ka = kb := atmKeyPath_inj atm w hKeq2
    subst hka
    rw [List.append_assoc] at heq
    have htail := List.append_cancel_left heq
    have hrnil : r = [] := by
      have hlen := congrArg List.length htail
      simpa [hpa, hpb] using hlen
    subst hrnil
    simp only [List.append_nil] at htail
    have hpa_eq : pa = pb := by
      apply List.ext_getElem (by omega)
      intro i hi1 hi2
      have hgi := congrArg (fun l => l[i]?) htail
      simpa [List.getElem?_map, List.getElem?_eq_getElem hi1,
        List.getElem?_eq_getElem hi2] using hgi
    rcases hne' with h | h
    · exact h rfl
    · exact h hpa_eq
  refine ⟨fun h => hNoPre hp1 hp2 hne [] (by simpa using h),
    hNoPre hp1 hp2 hne,
    hNoPre hp2 hp1 (hne.imp Ne.symm Ne.symm)⟩

private theorem alciModel_not_mismatch {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) {B : ℕ} (hB : 2 ≤ B) (goalVal : Prop) (flip : Bool) :
    ¬ (alciMismatchCQ (B + tapeBitsOf kT + 1) flip).evalOW
        (alciModel atm eS w B goalVal) (fun _ => 0) := by
  set D := B + tapeBitsOf kT + 1
  set I := alciModel atm eS w B goalVal
  have hDpos : 0 < D := by omega
  rintro ⟨σ, -, ha⟩
  -- 1. Extract `k` and `k'` from bridge atoms `0 — 1 — 2 — 3 — 4`
  have hk_eq : ∃ k k', σ 0 = .main (.tree k []) ∧ σ 4 = .main (.tree k' []) ∧
      DLATMReach atm w k ∧ ATMNext atm w k k' := by
    have h01 := (alciModel_role_S atm eS w B goalVal _ _).mp
      (ha (.role alciS (.var 0) (.var 1)) (by simp [alciMismatchCQ_def]))
    have hm1 := ha (.concept alciCfgMid1 (.var 1)) (by simp [alciMismatchCQ_def])
    have h21 := (alciModel_role_S atm eS w B goalVal _ _).mp
      (ha (.role alciS (.var 2) (.var 1)) (by simp [alciMismatchCQ_def]))
    have hbr := ha (.concept alciCfgBridge (.var 2)) (by simp [alciMismatchCQ_def])
    have h23 := (alciModel_role_S atm eS w B goalVal _ _).mp
      (ha (.role alciS (.var 2) (.var 3)) (by simp [alciMismatchCQ_def]))
    have hm2 := ha (.concept alciCfgMid2 (.var 3)) (by simp [alciMismatchCQ_def])
    have h43 := (alciModel_role_S atm eS w B goalVal _ _).mp
      (ha (.role alciS (.var 4) (.var 3)) (by simp [alciMismatchCQ_def]))
    have h4c := ha (.concept dCfg (.var 4)) (by simp [alciMismatchCQ_def])
    have h0c := ha (.concept dCfg (.var 0)) (by simp [alciMismatchCQ_def])
    dsimp only [Term.evalOW_eq1, Term.evalOW_eq2] at h01 h21 h23 h43
    dsimp only [CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3, CQAtom.evalOW_eq4,
      Term.evalOW_eq1, Term.evalOW_eq2] at h0c h4c
    have hm1' : ∃ k1 k2, σ 1 = .midCfg1 k1 k2 ∧ DLATMReach atm w k1 ∧ ATMNext atm w k1 k2 := by
      simpa [I, alciModel_def, CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3,
        CQAtom.evalOW_eq4, Term.evalOW_eq1, Term.evalOW_eq2, atmGoalPred_def, conceptPred_def,
        alciCfgMid1_def, alciInitMid_def, cInitRoot_def, cId_def] using hm1
    obtain ⟨k1, k2, hσ1, hr1, hnext⟩ := hm1'
    rw [hσ1] at h01 h21
    have h0eq : σ 0 = .main (.tree k1 []) := by
      cases h0 : σ 0 with
      | main m =>
        rw [h0] at h01 h0c
        cases m with
        | tree k p => cases p with
          | nil => obtain ⟨_, rfl, _⟩ := h01; rfl
          | cons _ _ => exact False.elim h01
        | bridge _ _ =>
          simp [I, alciModel_def, atmGoalPred_def, conceptPred_def, dCfg_def, cInitRoot_def,
            cId_def] at h0c
        | _ => exact False.elim h01
      | _ => rw [h0] at h01; exact False.elim h01
    have hbr' : ∃ a b, σ 2 = .main (.bridge a b) ∧ DLATMReach atm w a ∧ ATMNext atm w a b := by
      simpa [I, alciModel_def, CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3,
        CQAtom.evalOW_eq4, Term.evalOW_eq1, Term.evalOW_eq2, atmGoalPred_def, conceptPred_def,
        alciCfgBridge_def, alciCfgMid1_def, alciInitMid_def, cInitRoot_def, cId_def] using hbr
    obtain ⟨a, b, hσ2, _, _⟩ := hbr'
    rw [hσ2] at h21 h23
    obtain ⟨_, ha1, hb2, _⟩ := h21
    rw [← ha1, ← hb2] at h23
    have hm2' : ∃ c d, σ 3 = .midCfg2 c d ∧ DLATMReach atm w c ∧ ATMNext atm w c d := by
      simpa [I, alciModel_def, CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3,
        CQAtom.evalOW_eq4, Term.evalOW_eq1, Term.evalOW_eq2, atmGoalPred_def, conceptPred_def,
        alciCfgMid2_def, alciCfgBridge_def, alciCfgMid1_def, alciInitMid_def, cInitRoot_def,
          cId_def] using hm2
    obtain ⟨c, d, hσ3, _, _⟩ := hm2'
    rw [hσ3] at h23 h43
    obtain ⟨_, hc1, hd2, _⟩ := h23
    rw [hc1, hd2] at h43
    have h4eq : σ 4 = .main (.tree k2 []) := by
      cases h4 : σ 4 with
      | main m =>
        rw [h4] at h43 h4c
        cases m with
        | tree k p => cases p with
          | nil => obtain ⟨_, _, rfl⟩ := h43; rfl
          | cons _ _ => exact False.elim h43
        | bridge _ _ =>
          simp [I, alciModel_def, atmGoalPred_def, conceptPred_def, dCfg_def, cInitRoot_def,
            cId_def] at h4c
        | _ => exact False.elim h43
      | _ => rw [h4] at h43; exact False.elim h43
    exact ⟨k1, k2, h0eq, h4eq, hr1, hnext⟩
  obtain ⟨k, k', hσ0, hσ4, hrk, hnext⟩ := hk_eq
  -- 2. Extract leaves `p1` under `k` and `p2` under `k'`
  have hChain : ∀ (vNode vMid : ℕ → ℕ) (k0 : ATMCfgKey),
      σ (vNode 0) = .main (.tree k0 []) →
      (∀ j < D, alciSEdge atm w D (σ (vNode j)) (σ (vMid j)) ∧
        I.interp (conceptPred (alciTreeMid j)) [σ (vMid j)] ∧
        alciSEdge atm w D (σ (vNode (j + 1))) (σ (vMid j)) ∧
        I.interp (conceptPred (dLevel (j + 1))) [σ (vNode (j + 1))]) →
      ∀ j ≤ D, ∃ p : List Bool, p.length = j ∧ σ (vNode j) = .main (.tree k0 p) := by
    intro vNode vMid k0 hv0 hstep j hj
    induction j with
    | zero => exact ⟨[], rfl, hv0⟩
    | succ j ih =>
      obtain ⟨p, hlen, hpj⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨he1, hmid, he2, hlv⟩ := hstep j hj
      have h34 := alciModel_tag_ge33 (c := alciTreeMid j) rfl (by omega) (by omega)
      have hneI : alciTreeMid j ≠ alciInitMid := by
        intro h; have := congrArg (· % 64) h
        rw [h34.2.2.2.1] at this; simp [alciInitMid_def, cId_def] at this
      have hm_eq : ∃ a b pm,
          (σ (vMid j) = .midTree (a, b) pm false ∨ σ (vMid j) = .midTree (a, b) pm true) ∧
          DLATMReach atm w (a, b) ∧ pm.length = j ∧ j ≤ B + tapeBitsOf kT := by
        simpa [I, alciModel_def, atmGoalPred_def, conceptPred_def, h34.1, h34.2.1, h34.2.2.1, hneI,
          h34.2.2.2.1, h34.2.2.2.2] using hmid
      obtain ⟨a, b, pm, hσm_or, _, hpmlen, _⟩ := hm_eq
      have hm_b : ∃ bb : Bool, σ (vMid j) = .midTree (a, b) pm bb :=
        hσm_or.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
      obtain ⟨bb, hσm⟩ := hm_b
      rw [hpj, hσm] at he1
      obtain ⟨_, rfl, _, hpm | hpm⟩ := he1
      · subst hpm
        obtain ⟨ky, py, hσy, _, _, hpylen⟩ := (alciModel_dLevel_iff atm eS w B goalVal _ _).mp hlv
        rw [hσy, hσm] at he2
        obtain ⟨_, rfl, _, rfl | rfl⟩ := he2
        · omega
        · exact ⟨p ++ [bb], by simp [hlen], hσy⟩
      · have : p.length = pm.length + 1 := by rw [hpm]; simp
        omega
  obtain ⟨p1, hp1len, hσx⟩ := hChain alciVarX alciMidX k (by simpa [alciVarX_def] using hσ0)
    (fun j hj => by
      have h1 := ha (.role alciS (.var (alciVarX j)) (.var (alciMidX j))) (by
        simp only [alciMismatchCQ_def, List.mem_append, List.mem_flatMap, List.mem_range]
        left; left; left; right; exact ⟨j, hj, by simp⟩)
      have h2 := ha (.concept (alciTreeMid j) (.var (alciMidX j))) (by
        simp only [alciMismatchCQ_def, List.mem_append, List.mem_flatMap, List.mem_range]
        left; left; left; right; exact ⟨j, hj, by simp⟩)
      have h3 := ha (.role alciS (.var (alciVarX (j + 1))) (.var (alciMidX j))) (by
        simp only [alciMismatchCQ_def, List.mem_append, List.mem_flatMap, List.mem_range]
        left; left; left; right; exact ⟨j, hj, by simp⟩)
      have h4 := ha (.concept (dLevel (j + 1)) (.var (alciVarX (j + 1)))) (by
        simp only [alciMismatchCQ_def, List.mem_append, List.mem_flatMap, List.mem_range]
        left; left; left; right; exact ⟨j, hj, by simp⟩)
      exact ⟨(alciModel_role_S atm eS w B goalVal _ _).mp h1, h2,
        (alciModel_role_S atm eS w B goalVal _ _).mp h3, h4⟩) D le_rfl
  obtain ⟨p2, hp2len, hσy⟩ := hChain (alciVarY D) (alciMidY D) k' (by
    simpa [alciVarY_def] using hσ4)
    (fun j hj => by
      have h1 := ha (.role alciS (.var (alciVarY D j)) (.var (alciMidY D j))) (by
        simp only [alciMismatchCQ_def, List.mem_append, List.mem_flatMap, List.mem_range]
        left; left; right; exact ⟨j, hj, by simp⟩)
      have h2 := ha (.concept (alciTreeMid j) (.var (alciMidY D j))) (by
        simp only [alciMismatchCQ_def, List.mem_append, List.mem_flatMap, List.mem_range]
        left; left; right; exact ⟨j, hj, by simp⟩)
      have h3 := ha (.role alciS (.var (alciVarY D (j + 1))) (.var (alciMidY D j))) (by
        simp only [alciMismatchCQ_def, List.mem_append, List.mem_flatMap, List.mem_range]
        left; left; right; exact ⟨j, hj, by simp⟩)
      have h4 := ha (.concept (dLevel (j + 1)) (.var (alciVarY D (j + 1)))) (by
        simp only [alciMismatchCQ_def, List.mem_append, List.mem_flatMap, List.mem_range]
        left; left; right; exact ⟨j, hj, by simp⟩)
      exact ⟨(alciModel_role_S atm eS w B goalVal _ _).mp h1, h2,
        (alciModel_role_S atm eS w B goalVal _ _).mp h3, h4⟩) D le_rfl
  -- 3. Distance bound along any segment of a V-chain
  have hSegDist : ∀ (idx : ℕ) (a b : ℕ) (ha_le : a ≤ b) (hb_le : b ≤ alciChainLen D),
      (∀ j < alciChainLen D,
        alciSEdge atm w D (σ (alciChainNode D idx j)) (σ (alciChainMid D idx j)) ∧
        alciSEdge atm w D (σ (alciChainNode D idx (j + 1))) (σ (alciChainMid D idx j))) →
      ∀ ma mb : ALCIMain, σ (alciChainNode D idx a) = .main ma →
        σ (alciChainNode D idx b) = .main mb →
        listDist (alciMainPath atm w ma) (alciMainPath atm w mb) ≤ b - a := by
    intro idx a b ha_le hb_le hch
    induction b generalizing a with
    | zero =>
      intro ma mb hma hmb
      have ha0 : a = 0 := by omega
      subst ha0; rw [hma] at hmb; cases hmb; simp [listDist_self]
    | succ b ih =>
      intro ma mb hma hmb
      by_cases hab : a = b + 1
      · subst hab; rw [hma] at hmb; cases hmb; simp [listDist_self]
      · have hle : a ≤ b := by omega
        obtain ⟨he1, he2⟩ := hch b (by omega)
        obtain ⟨mb0, hmb0⟩ := alciSEdge_main_left atm w D he1
        have hstep1 : listDist (alciMainPath atm w mb0) (alciMainPath atm w mb) ≤ 1 := by
          rw [hmb0] at he1; rw [hmb] at he2
          exact alciVStep_dist_le_one atm w D he1 he2
        have hprev := ih a hle (by omega) ma mb0 hma hmb0
        have htri := listDist_triangle (alciMainPath atm w ma) (alciMainPath atm w mb0)
          (alciMainPath atm w mb)
        omega
  -- Helper: `listDist (tree k p) (tail_i kt pt) ≤ 2` forces `kt = k ∧ pt = p`
  have hTailPin : ∀ (kt k0 : ATMCfgKey) (pt p0 : List Bool),
      p0.length = D → pt.length = D →
      (listDist (alciMainPath atm w (.tree k0 p0)) (alciMainPath atm w (.tail1 kt pt)) ≤ 2 ∨
       listDist (alciMainPath atm w (.tree k0 p0)) (alciMainPath atm w (.tail2 kt pt)) ≤ 2) →
      kt = k0 ∧ pt = p0 := by
    intro kt k0 pt p0 hp0 hpt hdist
    by_contra hne
    have hne' : k0 ≠ kt ∨ p0 ≠ pt := by
      by_cases hk : k0 = kt
      · right; intro hp; exact hne ⟨hk.symm, hp.symm⟩
      · left; exact hk
    obtain ⟨hAB, hnp1, hnp2⟩ := treePath_not_prefix atm w hDpos hp0 hpt hne'
    obtain ⟨hl1, hl2, hext⟩ := lcpLen_lt_of_ne_of_not_prefix
      (atmKeyPath atm w k0 ++ p0.map .bit) (atmKeyPath atm w kt ++ pt.map .bit) hAB hnp1 hnp2
    simp only [List.length_append, List.length_map] at hl1 hl2
    rcases hdist with hd | hd
    · simp only [alciMainPath_eq2, alciMainPath_eq4,
        listDist_def, hext [.t1], List.length_append, List.length_map,
        List.length_cons, List.length_nil] at hd
      omega
    · simp only [alciMainPath_eq2,
        alciMainPath_eq5, listDist_def, hext [.t1, .t2], List.length_append, List.length_map,
        List.length_cons, List.length_nil] at hd
      omega
  -- Helper: `listDist (tail2 k p1) (tail2 k' p2) = 2D + 6`
  have hTail2Dist : listDist (alciMainPath atm w (.tail2 k p1))
      (alciMainPath atm w (.tail2 k' p2)) = 2 * D + 6 := by
    have hnextP := atmKeyPath_next atm w hnext
    have hne_head : ALCIStep.bit (p1[0]'(by omega)) ≠ ALCIStep.cfgBridge k' := by intro h; cases h
    have hp1_cons : p1.map ALCIStep.bit = .bit (p1[0]'(by omega)) :: p1.tail.map ALCIStep.bit := by
      cases p1 with
      | nil => simp [D] at hp1len
      | cons b bs => rfl
    have hlcp : lcpLen (alciMainPath atm w (.tail2 k p1))
        (alciMainPath atm w (.tail2 k' p2)) = (atmKeyPath atm w k).length := by
      simp only [alciMainPath_eq5, hnextP, List.append_assoc, lcpLen_append_left, hp1_cons,
        List.cons_append, lcpLen_eq3, hne_head, ↓reduceIte, Nat.add_zero]
    rw [listDist_def, hlcp]
    simp only [alciMainPath_eq5, hnextP, List.length_append, List.length_map,
      List.length_cons, List.length_nil, hp1len, hp2len]
    omega
  -- 4. Prove `p1 = p2` bit-by-bit using Copy A and Copy B
  have hpeq : p1 = p2 := by
    apply List.ext_getElem (by omega)
    intro d hd1 hd2
    have hd : d < D := by omega
    have hget1 : p1.getD d false = p1[d]'hd1 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd1]
    have hget2 : p2.getD d false = p2[d]'hd2 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd2]
    rw [← hget1, ← hget2]
    -- Extract Copy A chain
    have hChA : ∀ j < alciChainLen D,
        alciSEdge atm w D (σ (alciChainNode D (2 * d) j)) (σ (alciChainMid D (2 * d) j)) ∧
        alciSEdge atm w D (σ (alciChainNode D (2 * d) (j + 1))) (σ (alciChainMid D (2 * d) j)) := by
      intro j hj
      have h1 := ha (.role alciS (.var (alciChainNode D (2 * d) j))
          (.var (alciChainMid D (2 * d) j))) (by
        simp only [alciMismatchCQ_def, List.mem_append, List.mem_flatMap, List.mem_range]
        right; exact ⟨d, hd, Or.inl (Or.inr ⟨j, hj, by simp⟩)⟩)
      have h2 := ha (.role alciS (.var (alciChainNode D (2 * d) (j + 1)))
          (.var (alciChainMid D (2 * d) j))) (by
        simp only [alciMismatchCQ_def, List.mem_append, List.mem_flatMap, List.mem_range]
        right; exact ⟨d, hd, Or.inl (Or.inr ⟨j, hj, by simp⟩)⟩)
      exact ⟨(alciModel_role_S atm eS w B goalVal _ _).mp h1,
        (alciModel_role_S atm eS w B goalVal _ _).mp h2⟩
    have hPA := (alciModel_marker_iff atm eS w B goalVal d _).1.mp
      (ha (.concept (alciPA d) (.var (alciChainNode D (2 * d) 2))) (by
        simp only [alciMismatchCQ_def, List.mem_append, List.mem_flatMap, List.mem_range]
        right; exact ⟨d, hd, Or.inl (Or.inl (by simp))⟩))
    have hQA := (alciModel_marker_iff atm eS w B goalVal d _).2.1.mp
      (ha (.concept (alciQA d) (.var (alciChainNode D (2 * d) (2 * D + 7)))) (by
        simp only [alciMismatchCQ_def, List.mem_append, List.mem_flatMap, List.mem_range]
        right; exact ⟨d, hd, Or.inl (Or.inl (by simp))⟩))
    -- Extract Copy B chain
    have hChB : ∀ j < alciChainLen D,
        alciSEdge atm w D (σ (alciChainNode D (2 * d + 1) j)) (σ (alciChainMid D (2 * d + 1) j)) ∧
        alciSEdge atm w D (σ (alciChainNode D (2 * d + 1) (j + 1))) (σ (alciChainMid D (2 * d +
          1) j)) := by
      intro j hj
      have h1 := ha (.role alciS (.var (alciChainNode D (2 * d + 1) j))
          (.var (alciChainMid D (2 * d + 1) j))) (by
        simp only [alciMismatchCQ_def, List.mem_append, List.mem_flatMap, List.mem_range]
        right; exact ⟨d, hd, Or.inr (Or.inr ⟨j, hj, by simp⟩)⟩)
      have h2 := ha (.role alciS (.var (alciChainNode D (2 * d + 1) (j + 1)))
          (.var (alciChainMid D (2 * d + 1) j))) (by
        simp only [alciMismatchCQ_def, List.mem_append, List.mem_flatMap, List.mem_range]
        right; exact ⟨d, hd, Or.inr (Or.inr ⟨j, hj, by simp⟩)⟩)
      exact ⟨(alciModel_role_S atm eS w B goalVal _ _).mp h1,
        (alciModel_role_S atm eS w B goalVal _ _).mp h2⟩
    have hPB := (alciModel_marker_iff atm eS w B goalVal d _).2.2.1.mp
      (ha (.concept (alciPB d) (.var (alciChainNode D (2 * d + 1) 2))) (by
        simp only [alciMismatchCQ_def, List.mem_append, List.mem_flatMap, List.mem_range]
        right; exact ⟨d, hd, Or.inr (Or.inl (by simp))⟩))
    have hQB := (alciModel_marker_iff atm eS w B goalVal d _).2.2.2.mp
      (ha (.concept (alciQB d) (.var (alciChainNode D (2 * d + 1) (2 * D + 7)))) (by
        simp only [alciMismatchCQ_def, List.mem_append, List.mem_flatMap, List.mem_range]
        right; exact ⟨d, hd, Or.inr (Or.inl (by simp))⟩))
    dsimp only [CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3, CQAtom.evalOW_eq4,
      Term.evalOW_eq1, Term.evalOW_eq2] at hPA hQA hPB hQB
    have hNo01 : ¬ (p1.getD d false = false ∧ p2.getD d false = true) := by
      rintro ⟨hp1f, hp2t⟩
      obtain ⟨kx, px, _, hpxlen, ⟨hwx, hpxt⟩ | ⟨hwx, _⟩⟩ := hPA
      · have hdist := hSegDist (2 * d) 0 2 (by omega) (by dsimp [alciChainLen_def]; omega) hChA
          (.tree k p1) (.tail1 kx px) (by simpa [alciChainNode_def] using hσx) hwx
        obtain ⟨hkx, hpx⟩ := hTailPin kx k px p1 hp1len hpxlen (Or.inl hdist)
        rw [hpx, hp1f] at hpxt; cases hpxt
      · have hdistx := hSegDist (2 * d) 0 2 (by omega) (by dsimp [alciChainLen_def]; omega) hChA
          (.tree k p1) (.tail2 kx px) (by simpa [alciChainNode_def] using hσx) hwx
        obtain ⟨hkx, hpx⟩ := hTailPin kx k px p1 hp1len hpxlen (Or.inr hdistx)
        rw [hkx, hpx] at hwx
        obtain ⟨ky, py, _, hpylen, ⟨hwy, _⟩ | ⟨hwy, hpyf⟩⟩ := hQA
        · have hdisty := hSegDist (2 * d) (2 * D + 7) (alciChainLen D)
            (by dsimp [alciChainLen_def]; omega) le_rfl hChA
            (.tail2 ky py) (.tree k' p2) hwy (by
              simpa [alciChainNode_def, alciChainLen_def] using hσy)
          rw [listDist_comm] at hdisty
          have hdisty2 : listDist (alciMainPath atm w (.tree k' p2))
              (alciMainPath atm w (.tail2 ky py)) ≤ 2 := by
            dsimp [alciChainLen_def] at hdisty; omega
          obtain ⟨hky, hpy⟩ := hTailPin ky k' py p2 hp2len hpylen (Or.inr hdisty2)
          rw [hky, hpy] at hwy
          have hmid := hSegDist (2 * d) 2 (2 * D + 7) (by omega) (by
            dsimp [alciChainLen_def]; omega)
            hChA (.tail2 k p1) (.tail2 k' p2) hwx hwy
          rw [hTail2Dist] at hmid; omega
        · have hdisty := hSegDist (2 * d) (2 * D + 7) (alciChainLen D)
            (by dsimp [alciChainLen_def]; omega) le_rfl hChA
            (.tail1 ky py) (.tree k' p2) hwy (by
              simpa [alciChainNode_def, alciChainLen_def] using hσy)
          rw [listDist_comm] at hdisty
          have hdisty2 : listDist (alciMainPath atm w (.tree k' p2))
              (alciMainPath atm w (.tail1 ky py)) ≤ 2 := by
            dsimp [alciChainLen_def] at hdisty; omega
          obtain ⟨hky, hpy⟩ := hTailPin ky k' py p2 hp2len hpylen (Or.inl hdisty2)
          rw [hpy, hp2t] at hpyf; cases hpyf
    have hNo10 : ¬ (p1.getD d false = true ∧ p2.getD d false = false) := by
      rintro ⟨hp1t, hp2f⟩
      obtain ⟨kx, px, _, hpxlen, ⟨hwx, _⟩ | ⟨hwx, hpxf⟩⟩ := hPB
      · have hdistx := hSegDist (2 * d + 1) 0 2 (by omega) (by dsimp [alciChainLen_def]; omega) hChB
          (.tree k p1) (.tail2 kx px) (by simpa [alciChainNode_def] using hσx) hwx
        obtain ⟨hkx, hpx⟩ := hTailPin kx k px p1 hp1len hpxlen (Or.inr hdistx)
        rw [hkx, hpx] at hwx
        obtain ⟨ky, py, _, hpylen, ⟨hwy, hpyt⟩ | ⟨hwy, _⟩⟩ := hQB
        · have hdisty := hSegDist (2 * d + 1) (2 * D + 7) (alciChainLen D)
            (by dsimp [alciChainLen_def]; omega) le_rfl hChB
            (.tail1 ky py) (.tree k' p2) hwy (by
              simpa [alciChainNode_def, alciChainLen_def] using hσy)
          rw [listDist_comm] at hdisty
          have hdisty2 : listDist (alciMainPath atm w (.tree k' p2))
              (alciMainPath atm w (.tail1 ky py)) ≤ 2 := by
            dsimp [alciChainLen_def] at hdisty; omega
          obtain ⟨hky, hpy⟩ := hTailPin ky k' py p2 hp2len hpylen (Or.inl hdisty2)
          rw [hpy, hp2f] at hpyt; cases hpyt
        · have hdisty := hSegDist (2 * d + 1) (2 * D + 7) (alciChainLen D)
            (by dsimp [alciChainLen_def]; omega) le_rfl hChB
            (.tail2 ky py) (.tree k' p2) hwy (by
              simpa [alciChainNode_def, alciChainLen_def] using hσy)
          rw [listDist_comm] at hdisty
          have hdisty2 : listDist (alciMainPath atm w (.tree k' p2))
              (alciMainPath atm w (.tail2 ky py)) ≤ 2 := by
            dsimp [alciChainLen_def] at hdisty; omega
          obtain ⟨hky, hpy⟩ := hTailPin ky k' py p2 hp2len hpylen (Or.inr hdisty2)
          rw [hky, hpy] at hwy
          have hmid := hSegDist (2 * d + 1) 2 (2 * D + 7) (by omega)
            (by dsimp [alciChainLen_def]; omega) hChB (.tail2 k p1) (.tail2 k' p2) hwx hwy
          rw [hTail2Dist] at hmid; omega
      · have hdist := hSegDist (2 * d + 1) 0 2 (by omega) (by dsimp [alciChainLen_def]; omega) hChB
          (.tree k p1) (.tail1 kx px) (by simpa [alciChainNode_def] using hσx) hwx
        obtain ⟨hkx, hpx⟩ := hTailPin kx k px p1 hp1len hpxlen (Or.inl hdist)
        rw [hpx, hp1t] at hpxf; cases hpxf
    cases h1 : p1.getD d false <;> cases h2 : p2.getD d false
    · rfl
    · exact absurd ⟨h1, h2⟩ hNo01
    · exact absurd ⟨h1, h2⟩ hNo10
    · rfl
  subst hpeq
  have heq := atmExpBit_eq_next_curBit atm w B hnext p1
  cases flip with
  | false =>
    have hExp := ha (.concept dExpBit (.var (alciVarX D))) (by simp [alciMismatchCQ_def])
    have hNCur := ha (.concept alciNotCurBit (.var (alciVarY D D))) (by simp [alciMismatchCQ_def])
    have hExp' : atmExpBit atm w B k p1 = true := by
      have h1 : DLATMReach atm w k ∧ p1.length ≤ D ∧ atmNodeConcept atm eS w B k p1 dExpBit := by
        simpa [I, alciModel_def, CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3,
          CQAtom.evalOW_eq4, Term.evalOW_eq1, Term.evalOW_eq2, atmGoalPred_def, conceptPred_def,
          hσx, dExpBit_def, cInitRoot_def, cId_def] using hExp
      simpa [atmNodeConcept_def, dExpBit_def, cId_def] using h1.2.2.2
    have hNCur' : cfgLeafBit (atmCfgOf atm w k'.1) B p1 = false := by
      have h1 : ∃ a b, k' = (a, b) ∧ DLATMReach atm w (a, b) ∧ p1.length = D ∧
          cfgLeafBit (atmCfgOf atm w a) B p1 = false := by
        simpa [I, alciModel_def, CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3,
          CQAtom.evalOW_eq4, Term.evalOW_eq1, Term.evalOW_eq2, atmGoalPred_def, conceptPred_def,
          hσy, alciNotCurBit_def, alciTail2_def, alciTailMid2_def, alciTail1_def, alciTailMid1_def,
            alciCfgMid2_def,
          alciCfgBridge_def, alciCfgMid1_def, alciInitMid_def, cInitRoot_def, cId_def] using hNCur
      obtain ⟨a, b, hk', _, _, hcb⟩ := h1; rw [hk']; exact hcb
    rw [hExp', hNCur'] at heq; cases heq
  | true =>
    have hNExp := ha (.concept alciNotExpBit (.var (alciVarX D))) (by simp [alciMismatchCQ_def])
    have hCur := ha (.concept dCurBit (.var (alciVarY D D))) (by simp [alciMismatchCQ_def])
    have hNExp' : atmExpBit atm w B k p1 = false := by
      have h1 : ∃ a b, k = (a, b) ∧ DLATMReach atm w (a, b) ∧ p1.length = D ∧
          atmExpBit atm w B (a, b) p1 = false := by
        simpa [I, alciModel_def, CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3,
          CQAtom.evalOW_eq4, Term.evalOW_eq1, Term.evalOW_eq2, atmGoalPred_def, conceptPred_def,
          hσx, alciNotExpBit_def, alciNotCurBit_def, alciTail2_def, alciTailMid2_def,
            alciTail1_def, alciTailMid1_def,
          alciCfgMid2_def, alciCfgBridge_def, alciCfgMid1_def, alciInitMid_def, cInitRoot_def,
            cId_def] using hNExp
      obtain ⟨a, b, hk', _, _, hcb⟩ := h1; rw [hk']; exact hcb
    have hCur' : cfgLeafBit (atmCfgOf atm w k'.1) B p1 = true := by
      have h1 : DLATMReach atm w k' ∧ p1.length ≤ D ∧ atmNodeConcept atm eS w B k' p1 dCurBit := by
        simpa [I, alciModel_def, CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3,
          CQAtom.evalOW_eq4, Term.evalOW_eq1, Term.evalOW_eq2, atmGoalPred_def, conceptPred_def,
          hσy, dCurBit_def, cInitRoot_def, cId_def] using hCur
      simpa [atmNodeConcept_def, dCurBit_def, cId_def] using h1.2.2.2
    rw [hNExp', hCur'] at heq; cases heq

private theorem alciModel_not_bad {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) {B : ℕ} (hB : 2 ≤ B) (hacc : atm.Accepts w) (goalVal : Prop) :
    ¬ (alciBadUCQ (B + tapeBitsOf kT + 1)).evalOW (alciModel atm eS w B goalVal) (fun _ => 0) := by
  set D := B + tapeBitsOf kT + 1
  rintro ⟨q, hq, hsat⟩
  simp only [alciBadUCQ_def, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact alciModel_not_mismatch atm eS w hB goalVal false hsat
  · exact alciModel_not_mismatch atm eS w hB goalVal true hsat
  · obtain ⟨σ, -, ha⟩ := hsat
    have hRej := ha (.concept dReject (.var 0)) (by simp [dlRejectCQ_def])
    cases h0 : σ 0 with
    | main m =>
      cases m with
      | tree k p =>
        have h1 : DLATMReach atm w k ∧ p.length ≤ D ∧ atmNodeConcept atm eS w B k p dReject := by
          simpa [alciModel_def, CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3,
            CQAtom.evalOW_eq4, Term.evalOW_eq1, Term.evalOW_eq2, atmGoalPred_def, conceptPred_def,
            h0,
            dReject_def, cInitRoot_def, cId_def] using hRej
        have ⟨_, hnone, hno1⟩ : p = [] ∧ (atmCfgOf atm w k.1).state = none ∧
            outStatus (atmCfgOf atm w k.1).output ≠ 1 := by
          simpa [atmNodeConcept_def, dReject_def, cId_def] using h1.2.2
        exact hno1 (atmReach_halted_output atm w hacc h1.1 hnone)
      | _ =>
        simp [alciModel_def, CQAtom.evalOW_eq3,
          Term.evalOW_eq1, atmGoalPred_def, conceptPred_def, h0,
          dReject_def, cInitRoot_def, cId_def] at hRej
    | _ =>
      simp [alciModel_def, CQAtom.evalOW_eq3, Term.evalOW_eq1, atmGoalPred_def, conceptPred_def, h0,
        dReject_def, cInitRoot_def, cId_def] at hRej

/-! ### Task Well-Formedness, Plan Equivalence, and Polynomial Domain Size -/

theorem mkALCIATMTask_wellFormed {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) {B S : ℕ} (hB : 2 ≤ B)
    (hS : atm.toPTM.toNTM.RunsInSpace w S) (hSB : S + 2 ≤ 2 ^ (B - 1)) :
    (mkALCIATMTask (compileATM atm eS) B w).WellFormed := by
  have hcons : Consistent (mkATMSROIQInit w)
      (mkALCIATMTBox (compileATM atm eS) w.length B).toTBox := by
    have hm := alciModel_satisfies_state_and_tbox atm eS w hB hS hSB False
    exact ⟨ALCINode, inferInstance, alciModel atm eS w B False, hm.1, hm.2⟩
  refine ⟨hcons, ?_, by simp [mkALCIATMTask_def], by simp [mkALCIATMTask_def, mkALCIATMDomain_def],
    by simp [mkALCIATMTask_def, atmGoalPred_def], ?_, ?_⟩
  · intro c hc
    simp only [mkALCIATMTask_def, mkATMSROIQInit_def, State.adom_def, List.foldr_cons,
      Finset.mem_union,
      List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty,
      or_false] at hc ⊢
    rcases hc with rfl | hrest
    · rfl
    · have hfold : ∀ (l : List GroundAtom) (x : ℕ),
          x ∈ l.foldr (fun a acc => a.args.toFinset ∪ acc) ∅ → ∃ a ∈ l, x ∈ a.args := by
        intro l x
        induction l with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.foldr_cons, Finset.mem_union, List.mem_toFinset]
          rintro (h | h)
          · exact ⟨hd, List.mem_cons_self, h⟩
          · obtain ⟨a, ha, hxa⟩ := ih h; exact ⟨a, List.mem_cons_of_mem _ ha, hxa⟩
      obtain ⟨a, ha, hca⟩ := hfold _ c hrest
      rcases List.mem_map.mp ha with ⟨m, _, rfl⟩
      simpa using hca
  · intro a ha
    simp only [mkALCIATMTask_def, mkATMSROIQInit_def, List.mem_cons, List.mem_map,
      List.mem_range] at ha
    rcases ha with rfl | ⟨m, hm, rfl⟩
    · refine ⟨?_, rfl⟩
      refine List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.mpr ?_))
      refine ⟨cInitRoot, List.mem_append_left _ (by
        simp only [atmDLConcepts_def, List.mem_append, List.mem_cons]
        left; left; left; left; left; left; left; left; left; left; left; left; left; left; left
        left; left; left; trivial), rfl⟩
    · have hlt3 : inputSymAt w m < 3 := by
        dsimp only [inputSymAt_def]; split_ifs <;> omega
      refine ⟨?_, rfl⟩
      refine List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.mpr ?_))
      refine ⟨cInSym m (inputSymAt w m), List.mem_append_left _ (by
        simp only [atmDLConcepts_def, List.mem_append, List.mem_flatMap, List.mem_map,
          List.mem_range]
        left; left; left; left; left; left; left; left; left; left; right
        exact ⟨m, hm, inputSymAt w m, hlt3, rfl⟩), rfl⟩
  · intro act hact
    simp only [mkALCIATMTask_def, mkALCIATMDomain_def, List.mem_singleton] at hact; subst hact
    refine ⟨by simp [alciAcceptAction_def, ECQ.freeVars_eq2, ECQ.freeVars_eq3], fun e he => ?_⟩
    simp only [alciAcceptAction_def, List.mem_singleton] at he; subst he
    refine ⟨by simp [ECQ.freeVars_eq1, ECQ.freeVars_eq3,
      Atom.vars_def], fun at_ hat => ?_, fun at_ hat => by simp at hat⟩
    simp only [List.mem_singleton] at hat; subst hat
    exact ⟨by simp [mkALCIATMTask_def,
      mkALCIATMDomain_def], by simp [atmGoalPred_def], by simp [Atom.consts_def],
      by simp [Atom.vars_def]⟩

theorem mkALCIATMTask_plan_iff {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) {B S t : ℕ} (hB : 2 ≤ B)
    (hS : atm.toPTM.toNTM.RunsInSpace w S) (hSB : S + 2 ≤ 2 ^ (B - 1))
    (hT : atm.toPTM.toNTM.RunsInTime w t) :
    let task := mkALCIATMTask (compileATM atm eS) B w
    (atm.Accepts w ↔ task.HasPlan) ∧
    (atm.Accepts w → ∃ π, task.IsPlan π ∧ π.length ≤ 1) := by
  intro task
  set D := B + tapeBitsOf kT + 1
  have hpre_iff : atm.Accepts w ↔
      ¬ EntailsUCQ (mkATMSROIQInit w)
        (mkALCIATMTBox (compileATM atm eS) w.length B).toTBox (fun _ => 0) (alciBadUCQ D) := by
    constructor
    · intro hacc hent
      have hm := alciModel_satisfies_state_and_tbox atm eS w hB hS hSB False
      exact alciModel_not_bad atm eS w hB hacc False
        (hent ALCINode inferInstance (alciModel atm eS w B False) hm.1 hm.2)
    · intro hnent
      by_contra hnacc
      apply hnent
      intro Δ hne I hinit htbox
      by_contra hnobad
      exact hnacc (alci_sound atm eS w hB hS hSB hT I hinit htbox hnobad)
  have hGoalNotInit : ⟨atmGoalPred, []⟩ ∉ mkATMSROIQInit w := by
    intro h
    simp only [mkATMSROIQInit_def, List.mem_cons, List.mem_map, List.mem_range] at h
    rcases h with h | ⟨_, _, h⟩
    · have := congrArg (fun a => a.pred.arity) h; simp [atmGoalPred_def, conceptPred_def] at this
    · have := congrArg (fun a => a.pred.arity) h; simp [atmGoalPred_def, conceptPred_def] at this
  have h1step : atm.Accepts w → ∃ π, task.IsPlan π ∧ π.length ≤ 1 := by
    intro hacc
    have hnent := hpre_iff.mp hacc
    let g : EKABGroundStep := ⟨alciAcceptAction D, []⟩
    refine ⟨[g], ⟨task.apply { a | a ∈ mkATMSROIQInit w } g, ⟨?_, rfl⟩, ?_⟩, le_rfl⟩
    · refine ⟨by simp [g, task, mkALCIATMTask_def, mkALCIATMDomain_def, compileATM_def, D], rfl,
        fun o ho => by simp [g] at ho, ?_, ?_⟩
      · change ¬ EntailsUCQSet { a | a ∈ mkATMSROIQInit w }
          (mkALCIATMTBox (compileATM atm eS) w.length B).toTBox
          (assignParams [] [] (fun _ => 0)) (alciBadUCQ D)
        have hfn : assignParams [] [] (fun _ => 0) = (fun _ => 0) := rfl
        rw [hfn, entailsUCQSet_list]; exact hnent
      · have hm := alciModel_satisfies_state_and_tbox atm eS w hB hS hSB True
        refine ⟨ALCINode, inferInstance, alciModel atm eS w B True, ?_, hm.2⟩
        intro a ha
        rcases ha with ⟨e, θ, ⟨he, _, _, _⟩, at_, hat, rfl⟩ | ⟨ha, _⟩
        · simp only [g, alciAcceptAction_def, List.mem_singleton] at he; subst he
          simp only [List.mem_singleton] at hat; subst hat
          simp [Atom.ground_def, alciModel_def]
        · exact hm.1 a ha
    · refine Or.inl ⟨⟨[], .not (.atom ⟨atmGoalPred, []⟩), [⟨atmGoalPred, []⟩], []⟩,
        assignParams [] [] (fun _ => 0), ⟨by simp [g, alciAcceptAction_def], by simp,
        fun _ _ => rfl, hGoalNotInit⟩, ⟨atmGoalPred, []⟩, by simp, rfl⟩
  refine ⟨⟨fun h => let ⟨π, hπ, _⟩ := h1step h; ⟨π, hπ⟩, ?_⟩, h1step⟩
  rintro ⟨π, s_end, hexec, hgoal⟩
  cases π with
  | nil => simp only [EKABTask.Executes_eq1] at hexec; subst hexec; exact absurd hgoal hGoalNotInit
  | cons g rest =>
    obtain ⟨happ, _⟩ := hexec
    have hgAct : g.action = alciAcceptAction D := by
      have := happ.1
      simp only [task, mkALCIATMTask_def, mkALCIATMDomain_def, compileATM_def,
        List.mem_singleton] at this
      exact this
    have hgArgs : g.args = [] := by
      have hlen := happ.2.1; rw [hgAct] at hlen; exact List.eq_nil_of_length_eq_zero hlen
    have hpre := happ.2.2.2.1
    rw [hgAct, hgArgs] at hpre
    have hfn : assignParams [] [] (fun _ => 0) = (fun _ => 0) := rfl
    simp only [alciAcceptAction_def, ECQ.evalSet_eq2, ECQ.evalSet_eq3,
      hfn, entailsUCQSet_list] at hpre
    exact hpre_iff.mpr hpre

private theorem length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (m : ℕ)
    (hm : ∀ x ∈ l, (f x).length ≤ m) : (l.flatMap f).length ≤ l.length * m := by
  induction l with
  | nil => simp
  | cons a r ih =>
    have h1 := hm a List.mem_cons_self
    have h2 := ih fun x hx => hm x (List.mem_cons_of_mem _ hx)
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; nlinarith

private theorem alci_encPreds_poly (tbl : ATMTable) (Bfn : ℕ → ℕ) (cB deg cMaxId : ℕ)
    (hcM : 1 ≤ cMaxId) (hB4 : ∀ n, 4 ≤ Bfn n)
    (hPow1 : ∀ n, n + 2 ≤ 2 * (n + 1) ^ deg)
    (hPowB : ∀ n, Bfn n + tapeBitsOf tbl.kT + 2 ≤ cB * (n + 1) ^ deg)
    (hMaxId : ∀ n, ∀ c ∈ (mkALCIATMTBox tbl n (Bfn n)).concepts,
      c ≤ cMaxId * (n + 1) ^ (2 * deg)) :
    ∃ c1, ∀ n,
      (encList encPredSym (mkALCIATMDomain tbl n (Bfn n)).preds).length ≤
      c1 * (n + 1) ^ (4 * deg) := by
  let cPredLen := 8 * (tbl.kT + 1) * (cB + 2) * (cB + 2) + tbl.numStates + tbl.rows.length + 60
  have hPredLen : ∀ n, (mkALCIATMDomain tbl n (Bfn n)).preds.length ≤
      cPredLen * (n + 1) ^ (2 * deg) := by
    intro n
    set P2 := (n + 1) ^ (2 * deg)
    have h1 : 1 ≤ (n + 1) ^ deg := Nat.one_le_pow _ _ (by omega)
    have h1sq : (n + 1) ^ deg ≤ P2 := Nat.pow_le_pow_right (by omega) (by omega)
    have hsq : (n + 1) ^ deg * (n + 1) ^ deg = P2 := by rw [← Nat.pow_add, ← two_mul]
    have hnb := hPow1 n; have hbb := hPowB n
    have hBsq : (Bfn n + 1) * (Bfn n + 1) ≤ cB * cB * P2 := by
      have hBn : Bfn n + 1 ≤ cB * (n + 1) ^ deg := by omega
      calc (Bfn n + 1) * (Bfn n + 1)
          ≤ (cB * (n + 1) ^ deg) * (cB * (n + 1) ^ deg) := Nat.mul_le_mul hBn hBn
        _ = cB * cB * ((n + 1) ^ deg * (n + 1) ^ deg) := by ring
        _ = cB * cB * P2 := by rw [hsq]
    have hkBsq : (tbl.kT + 1) * (Bfn n + 1) * (Bfn n + 1) ≤
        (tbl.kT + 1) * (cB + 2) * (cB + 2) * P2 := by
      have hc1 : cB * cB ≤ (cB + 2) * (cB + 2) := Nat.mul_le_mul (by omega) (by omega)
      calc (tbl.kT + 1) * (Bfn n + 1) * (Bfn n + 1)
          = (tbl.kT + 1) * ((Bfn n + 1) * (Bfn n + 1)) := by rw [Nat.mul_assoc]
        _ ≤ (tbl.kT + 1) * (cB * cB * P2) := Nat.mul_le_mul_left _ hBsq
        _ ≤ (tbl.kT + 1) * ((cB + 2) * (cB + 2) * P2) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc1)
        _ = (tbl.kT + 1) * (cB + 2) * (cB + 2) * P2 := by ring
    have hLenC : (atmDLConcepts tbl n (Bfn n)).length ≤
        (tbl.kT + 1) * (Bfn n + 1) * (Bfn n + 1) * 2 + (n + 2) * 4 +
        (Bfn n + tapeBitsOf tbl.kT + 2) * 2 + tbl.numStates + tbl.rows.length +
        12 * tbl.kT + 20 := by
      simp only [atmDLConcepts_def, List.length_append, List.length_cons, List.length_nil,
        List.length_map, List.length_range]
      have hf := @length_flatMap_le
      have h1a := hf (List.range (n + 2)) (fun m => (List.range 3).map fun s => cInSym m s) 3
        (by intro _ _; simp)
      have h1b := hf (List.range tbl.kT) (fun i => (List.range 3).map fun s => dReadSym i s) 3
        (by intro _ _; simp)
      have h1c := hf (List.range tbl.kT) (fun i => (List.range 3).map fun s => dWriteSym i s) 3
        (by intro _ _; simp)
      have h1d := hf (List.range tbl.kT) (fun i => (List.range 3).map fun mv => dMove i mv) 3
        (by intro _ _; simp)
      have h1e := hf (List.range tbl.kT)
        (fun i => (List.range (Bfn n)).map fun j => dWorkHead (Bfn n) i j) (Bfn n)
        (by intro _ _; simp)
      have h1f := hf (List.range tbl.kT)
        (fun i => (List.range (Bfn n)).map fun j => dNextWorkHead (Bfn n) i j) (Bfn n)
        (by intro _ _; simp)
      have h1g := hf (List.range tbl.kT)
        (fun i => (List.range (Bfn n + 1)).map fun d => dCarry (Bfn n) i d) (Bfn n + 1)
        (by intro _ _; simp)
      have h1h := hf (List.range tbl.kT)
        (fun i => (List.range (Bfn n + 1)).map fun d => dBorrow (Bfn n) i d) (Bfn n + 1)
        (by intro _ _; simp)
      have h1i := hf (List.range tbl.kT)
        (fun i => (List.range (Bfn n + 1)).map fun d => dHeadMatch (Bfn n) i d) (Bfn n + 1)
        (by intro _ _; simp)
      simp only [List.length_range] at h1a h1b h1c h1d h1e h1f h1g h1h h1i
      have hB5 : 5 * Bfn n ≤ 2 * ((Bfn n + 1) * (Bfn n + 1)) := by
        have h1 : 4 ≤ Bfn n := hB4 n
        have h2 : 5 * Bfn n ≤ 2 * (Bfn n + 1) * (Bfn n + 1) := by
          calc 5 * Bfn n ≤ 10 * (Bfn n + 1) := by omega
            _ = 2 * 5 * (Bfn n + 1) := by ring
            _ ≤ 2 * (Bfn n + 1) * (Bfn n + 1) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.mul_assoc] at h2; exact h2
      have hkt5 : tbl.kT * (5 * Bfn n) ≤ (tbl.kT + 1) * (Bfn n + 1) * (Bfn n + 1) * 2 := by
        calc tbl.kT * (5 * Bfn n)
            ≤ tbl.kT * (2 * ((Bfn n + 1) * (Bfn n + 1))) := Nat.mul_le_mul_left _ hB5
          _ ≤ (tbl.kT + 1) * (2 * ((Bfn n + 1) * (Bfn n + 1))) := Nat.mul_le_mul_right _ (by omega)
          _ = (tbl.kT + 1) * (Bfn n + 1) * (Bfn n + 1) * 2 := by ring
      have hSumB : tbl.kT * Bfn n + tbl.kT * Bfn n + tbl.kT * (Bfn n + 1) +
          tbl.kT * (Bfn n + 1) + tbl.kT * (Bfn n + 1) ≤
          (tbl.kT + 1) * (Bfn n + 1) * (Bfn n + 1) * 2 + 3 * tbl.kT := by
        have : tbl.kT * Bfn n + tbl.kT * Bfn n + tbl.kT * (Bfn n + 1) +
            tbl.kT * (Bfn n + 1) + tbl.kT * (Bfn n + 1) = tbl.kT * (5 * Bfn n) + 3 * tbl.kT := by
          ring
        omega
      have : tbl.kT * 3 + tbl.kT * 3 + tbl.kT * 3 = 9 * tbl.kT := by ring
      omega
    simp only [mkALCIATMDomain_def, mkALCIATMTBox_def, alciExtraConcepts_def, alciRoles_def,
      List.length_cons,
      List.length_append, List.length_map, List.length_range, List.length_nil]
    have h1_le : 1 ≤ P2 := Nat.one_le_pow _ _ (by omega)
    have hB2P : Bfn n + tapeBitsOf tbl.kT + 2 ≤ cB * P2 :=
      hbb.trans (Nat.mul_le_mul_left _ h1sq)
    have hN2P : n + 2 ≤ 2 * P2 := hnb.trans (Nat.mul_le_mul_left _ h1sq)
    have h4 : 4 ≤ (cB + 2) * (cB + 2) :=
      Nat.mul_le_mul (by omega : 2 ≤ cB + 2) (by omega : 2 ≤ cB + 2)
    have htk : 12 * tbl.kT ≤ 3 * (tbl.kT + 1) * (cB + 2) * (cB + 2) * P2 := by
      have h0 : 12 * tbl.kT ≤ (3 * (tbl.kT + 1)) * ((cB + 2) * (cB + 2)) :=
        (show 12 * tbl.kT ≤ 3 * (tbl.kT + 1) * 4 by omega).trans (Nat.mul_le_mul_left _ h4)
      have h0' : 12 * tbl.kT ≤ 3 * (tbl.kT + 1) * (cB + 2) * (cB + 2) := by
        simpa [Nat.mul_assoc] using h0
      exact h0'.trans (Nat.le_mul_of_pos_right _ (by omega))
    have hcb : 7 * cB * P2 ≤ 2 * (tbl.kT + 1) * (cB + 2) * (cB + 2) * P2 := by
      have h0 : 7 * cB ≤ 2 * ((cB + 2) * (cB + 2)) := by
        have : (cB + 2) * (cB + 2) = cB * cB + 4 * cB + 4 := by ring
        omega
      have h1' : 2 * ((cB + 2) * (cB + 2)) ≤ 2 * ((tbl.kT + 1) * ((cB + 2) * (cB + 2))) :=
        Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ (by omega))
      have h2' : 7 * cB ≤ 2 * (tbl.kT + 1) * (cB + 2) * (cB + 2) := by
        have := h0.trans h1'; simpa [Nat.mul_assoc] using this
      exact Nat.mul_le_mul_right P2 h2'
    have hst : tbl.numStates + tbl.rows.length ≤ (tbl.numStates + tbl.rows.length) * P2 :=
      Nat.le_mul_of_pos_right _ (by omega)
    set X := (tbl.kT + 1) * (cB + 2) * (cB + 2)
    have htkX : 12 * tbl.kT ≤ 3 * X * P2 := by
      have hXeq : 3 * X * P2 = 3 * (tbl.kT + 1) * (cB + 2) * (cB + 2) * P2 := by dsimp [X]; ring
      omega
    have hcbX : 7 * (cB * P2) ≤ 2 * X * P2 := by
      have hXeq : 2 * X * P2 = 2 * (tbl.kT + 1) * (cB + 2) * (cB + 2) * P2 := by dsimp [X]; ring
      have h7 : 7 * (cB * P2) = 7 * cB * P2 := by ring
      omega
    have hcp : cPredLen * P2 = 8 * X * P2 + (tbl.numStates + tbl.rows.length) * P2 + 60 * P2 := by
      dsimp only [cPredLen, X]; ring
    rw [hcp]; linarith
  refine ⟨cPredLen * (8 * cMaxId + 40), fun n => ?_⟩
  have h1 : 1 ≤ (n + 1) ^ (2 * deg) := Nat.one_le_pow _ _ (by omega)
  have hEach : ∀ p ∈ (mkALCIATMDomain tbl n (Bfn n)).preds,
      (encPredSym p).length ≤ (4 * cMaxId + 18) * (n + 1) ^ (2 * deg) := by
    intro p hp
    have hbase := length_encPredSym_le p
    have hcm1 : 1 ≤ cMaxId := hcM
    simp only [mkALCIATMDomain_def, List.mem_cons, List.mem_append, List.mem_map] at hp
    rcases hp with (rfl | ⟨c, hc, rfl⟩) | ⟨r, hr, rfl⟩
    · simp only [atmGoalPred_def] at hbase ⊢; nlinarith
    · have hcm := hMaxId n c hc; simp only [conceptPred_def] at hbase ⊢; nlinarith
    · simp only [mkALCIATMTBox_def, alciRoles_def, alciS_def, alciSInv_def, invRole_def, ↓reduceIte,
        List.mem_cons,
        List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> (simp only [rolePred_def] at hbase ⊢; nlinarith)
  have hL := length_encList_le encPredSym _ _ hEach
  have hPL := hPredLen n
  have hsq : (n + 1) ^ (2 * deg) * (n + 1) ^ (2 * deg) = (n + 1) ^ (4 * deg) := by
    rw [← Nat.pow_add]; ring_nf
  calc (encList encPredSym (mkALCIATMDomain tbl n (Bfn n)).preds).length
      ≤ (cPredLen * (n + 1) ^ (2 * deg)) * (2 * ((4 * cMaxId + 18) * (n + 1) ^ (2 * deg)) + 1) :=
        hL.trans (Nat.mul_le_mul_right _ hPL)
    _ ≤ (cPredLen * (n + 1) ^ (2 * deg)) * ((8 * cMaxId + 40) * (n + 1) ^ (2 * deg)) :=
        Nat.mul_le_mul_left _ (by nlinarith)
    _ = (cPredLen * (8 * cMaxId + 40)) * ((n + 1) ^ (2 * deg) * (n + 1) ^ (2 * deg)) := by ring
    _ = (cPredLen * (8 * cMaxId + 40)) * (n + 1) ^ (4 * deg) := by rw [hsq]

private theorem alci_encActs_poly (tbl : ATMTable) (Bfn : ℕ → ℕ) (cB deg : ℕ)
    (hD_le : ∀ n, Bfn n + tapeBitsOf tbl.kT + 1 ≤ cB * (n + 1) ^ deg) :
    ∃ c2, ∀ n,
      (encList encEKABAction (mkALCIATMDomain tbl n (Bfn n)).actions).length ≤
      c2 * (n + 1) ^ (4 * deg) := by
  have hCQ : ∃ cQ, ∀ D, 1 ≤ D → ∀ flip, (encCQ (alciMismatchCQ D flip)).length ≤ cQ * D ^ 4 := by
    refine ⟨10000000, fun D hD flip => ?_⟩
    set D2 := D * D
    let M := 64 * (D + 2) + 16 * D2 + 100 * D + 200
    have hhv : ∀ v ∈ (alciMismatchCQ D flip).exVars, v ≤ M := by
      intro v hv
      simp only [alciMismatchCQ_def, alciChainLen_def, List.mem_range] at hv
      have : 2 * D * (2 * (2 * D + 9)) = 8 * D2 + 36 * D := by dsimp [D2]; ring
      dsimp only [M]; omega
    have hha : ∀ a ∈ (alciMismatchCQ D flip).atoms, (encCQAtom a).length ≤ 16 * M + 60 := by
      intro a ha
      apply length_encCQAtom_le a M
      simp only [alciMismatchCQ_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap, List.mem_range] at ha
      rcases ha with ((((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
        ⟨j, hj, rfl | rfl | rfl | rfl⟩) | ⟨j, hj, rfl | rfl | rfl | rfl⟩) | hv) |
        ⟨d, hd, hcA | hcB⟩
      · dsimp only [dCfg_def, cId_def, M]; omega
      · dsimp only [alciS_def, M]; omega
      · dsimp only [alciCfgMid1_def, cId_def, M]; omega
      · dsimp only [alciS_def, M]; omega
      · dsimp only [alciCfgBridge_def, cId_def, M]; omega
      · dsimp only [alciS_def, M]; omega
      · dsimp only [alciCfgMid2_def, cId_def, M]; omega
      · dsimp only [alciS_def, M]; omega
      · dsimp only [dCfg_def, cId_def, M]; omega
      · refine ⟨by dsimp [alciS_def]; omega, ?_, ?_⟩
        · dsimp [alciVarX_def, M]; split_ifs <;> omega
        · dsimp [alciMidX_def, M]; omega
      · refine ⟨by dsimp [alciTreeMid_def, cId_def, M]; omega, ?_⟩
        dsimp [alciMidX_def, M]; omega
      · refine ⟨by dsimp [alciS_def]; omega, ?_, ?_⟩
        · dsimp [alciVarX_def, M]; omega
        · dsimp [alciMidX_def, M]; omega
      · refine ⟨by dsimp [dLevel_def, cId_def, M]; omega, ?_⟩
        dsimp [alciVarX_def, M]; omega
      · refine ⟨by dsimp [alciS_def]; omega, ?_, ?_⟩
        · dsimp [alciVarY_def, M]; split_ifs <;> omega
        · dsimp [alciMidY_def, M]; omega
      · refine ⟨by dsimp [alciTreeMid_def, cId_def, M]; omega, ?_⟩
        dsimp [alciMidY_def, M]; omega
      · refine ⟨by dsimp [alciS_def]; omega, ?_, ?_⟩
        · dsimp [alciVarY_def, M]; omega
        · dsimp [alciMidY_def, M]; omega
      · refine ⟨by dsimp [dLevel_def, cId_def, M]; omega, ?_⟩
        dsimp [alciVarY_def, M]; omega
      · cases flip <;>
          (simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
            or_false] at hv;
           rcases hv with rfl | rfl <;>
           (refine ⟨by dsimp [
             dExpBit_def, dCurBit_def, alciNotCurBit_def, alciNotExpBit_def, cId_def, M]; omega,
              ?_⟩;
            dsimp [alciVarX_def, alciVarY_def, M]; split_ifs <;> omega))
      · have hCN : ∀ idx j, idx < 2 * D → j ≤ alciChainLen D → alciChainNode D idx j ≤ M := by
          intro idx j hidx hjL
          have hblk : idx * (2 * (2 * D + 9)) ≤ 8 * D2 + 36 * D := by
            calc idx * (2 * (2 * D + 9)) ≤ 2 * D * (2 * (2 * D + 9)) :=
                  Nat.mul_le_mul_right _ (by omega)
              _ = 8 * D2 + 36 * D := by dsimp [D2]; ring
          dsimp only [alciChainNode_def, alciChainBlk_def, alciChainLen_def, alciVarX_def,
            alciVarY_def, M] at hjL ⊢
          by_cases h0 : j = 0
          · simp only [h0, ↓reduceIte]; split_ifs <;> omega
          · simp only [h0, ↓reduceIte]
            by_cases hL : j = 2 * D + 9
            · simp only [hL, ↓reduceIte]; split_ifs <;> omega
            · simp only [hL, ↓reduceIte]; omega
        have hdA : 2 * d * (2 * (2 * D + 9)) ≤ 8 * D2 + 36 * D := by
          calc 2 * d * (2 * (2 * D + 9)) ≤ 2 * D * (2 * (2 * D + 9)) :=
                Nat.mul_le_mul_right _ (by omega)
            _ = 8 * D2 + 36 * D := by dsimp [D2]; ring
        rcases hcA with (rfl | rfl) | ⟨j, hj, rfl | rfl⟩
        · exact ⟨by dsimp [alciPA_def, cId_def, M]; omega,
            hCN (2 * d) 2 (by omega) (by dsimp [alciChainLen_def]; omega)⟩
        · exact ⟨by dsimp [alciQA_def, cId_def, M]; omega,
            hCN (2 * d) (2 * D + 7) (by omega) (by dsimp [alciChainLen_def]; omega)⟩
        · refine ⟨by dsimp [alciS_def]; omega, hCN (2 * d) j (by omega) (by omega), ?_⟩
          dsimp [alciChainMid_def, alciChainBlk_def, alciChainLen_def, M] at hj ⊢; omega
        · refine ⟨by dsimp [alciS_def]; omega, hCN (2 * d) (j + 1) (by omega) (by omega), ?_⟩
          dsimp [alciChainMid_def, alciChainBlk_def, alciChainLen_def, M] at hj ⊢; omega
      · have hCN : ∀ idx j, idx < 2 * D → j ≤ alciChainLen D → alciChainNode D idx j ≤ M := by
          intro idx j hidx hjL
          have hblk : idx * (2 * (2 * D + 9)) ≤ 8 * D2 + 36 * D := by
            calc idx * (2 * (2 * D + 9)) ≤ 2 * D * (2 * (2 * D + 9)) :=
                  Nat.mul_le_mul_right _ (by omega)
              _ = 8 * D2 + 36 * D := by dsimp [D2]; ring
          dsimp only [alciChainNode_def, alciChainBlk_def, alciChainLen_def, alciVarX_def,
            alciVarY_def, M] at hjL ⊢
          by_cases h0 : j = 0
          · simp only [h0, ↓reduceIte]; split_ifs <;> omega
          · simp only [h0, ↓reduceIte]
            by_cases hL : j = 2 * D + 9
            · simp only [hL, ↓reduceIte]; split_ifs <;> omega
            · simp only [hL, ↓reduceIte]; omega
        have hdB : (2 * d + 1) * (2 * (2 * D + 9)) ≤ 8 * D2 + 40 * D + 18 := by
          calc (2 * d + 1) * (2 * (2 * D + 9)) ≤ (2 * D + 1) * (2 * (2 * D + 9)) :=
                Nat.mul_le_mul_right _ (by omega)
            _ = 8 * D2 + 40 * D + 18 := by dsimp [D2]; ring
        rcases hcB with (rfl | rfl) | ⟨j, hj, rfl | rfl⟩
        · exact ⟨by dsimp [alciPB_def, cId_def, M]; omega,
            hCN (2 * d + 1) 2 (by omega) (by dsimp [alciChainLen_def]; omega)⟩
        · exact ⟨by dsimp [alciQB_def, cId_def, M]; omega,
            hCN (2 * d + 1) (2 * D + 7) (by omega) (by dsimp [alciChainLen_def]; omega)⟩
        · refine ⟨by dsimp [alciS_def]; omega, hCN (2 * d + 1) j (by omega) (by omega), ?_⟩
          dsimp [alciChainMid_def, alciChainBlk_def, alciChainLen_def, M] at hj ⊢; omega
        · refine ⟨by dsimp [alciS_def]; omega, hCN (2 * d + 1) (j + 1) (by omega) (by omega), ?_⟩
          dsimp [alciChainMid_def, alciChainBlk_def, alciChainLen_def, M] at hj ⊢; omega
    have hlenQ := length_encCQ_le (alciMismatchCQ D flip) M hhv hha
    have hExLen : (alciMismatchCQ D flip).exVars.length ≤ 10 * D2 + 45 * D + 10 := by
      simp only [alciMismatchCQ_def, alciChainLen_def, List.length_range]
      have : 2 * D * (2 * (2 * D + 9)) = 8 * D2 + 36 * D := by dsimp [D2]; ring
      omega
    have hAtLen : (alciMismatchCQ D flip).atoms.length ≤ 10 * D2 + 55 * D + 20 := by
      simp only [alciMismatchCQ_def, List.length_append, List.length_cons, List.length_nil]
      have hf := @length_flatMap_le
      have h1 := hf (List.range D) (fun j =>
        [CQAtom.role alciS (.var (alciVarX j)) (.var (alciMidX j)),
         .concept (alciTreeMid j) (.var (alciMidX j)),
         .role alciS (.var (alciVarX (j + 1))) (.var (alciMidX j)),
         .concept (dLevel (j + 1)) (.var (alciVarX (j + 1)))]) 4 (by intro _ _; simp)
      have h2 := hf (List.range D) (fun j =>
        [CQAtom.role alciS (.var (alciVarY D j)) (.var (alciMidY D j)),
         .concept (alciTreeMid j) (.var (alciMidY D j)),
         .role alciS (.var (alciVarY D (j + 1))) (.var (alciMidY D j)),
         .concept (dLevel (j + 1)) (.var (alciVarY D (j + 1)))]) 4 (by intro _ _; simp)
      have hcp : ∀ idx pC qC,
          ([CQAtom.concept pC (.var (alciChainNode D idx 2)),
            .concept qC (.var (alciChainNode D idx (2 * D + 7)))] ++
           (List.range (alciChainLen D)).flatMap fun j =>
            [CQAtom.role alciS (.var (alciChainNode D idx j)) (.var (alciChainMid D idx j)),
             CQAtom.role alciS (.var (alciChainNode D idx (j +
               1))) (.var (alciChainMid D idx j))]).length
            ≤ 4 * D + 20 := by
        intro idx pC qC
        have hc := hf (List.range (alciChainLen D)) (fun j =>
          [CQAtom.role alciS (.var (alciChainNode D idx j)) (.var (alciChainMid D idx j)),
           CQAtom.role alciS (.var (alciChainNode D idx (j + 1)))
             (.var (alciChainMid D idx j))]) 2
          (by intro _ _; simp)
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_range,
          alciChainLen_def] at hc ⊢
        omega
      have h3 := hf (List.range D) (fun d =>
        ([CQAtom.concept (alciPA d) (.var (alciChainNode D (2 * d) 2)),
          .concept (alciQA d) (.var (alciChainNode D (2 * d) (2 * D + 7)))] ++
         (List.range (alciChainLen D)).flatMap fun j =>
          [CQAtom.role alciS (.var (alciChainNode D (2 * d) j)) (.var (alciChainMid D (2 * d) j)),
           .role alciS (.var (alciChainNode D (2 * d) (j +
             1))) (.var (alciChainMid D (2 * d) j))]) ++
        ([CQAtom.concept (alciPB d) (.var (alciChainNode D (2 * d + 1) 2)),
          .concept (alciQB d) (.var (alciChainNode D (2 * d + 1) (2 * D + 7)))] ++
         (List.range (alciChainLen D)).flatMap fun j =>
          [CQAtom.role alciS (.var (alciChainNode D (2 * d + 1) j)) (.var (alciChainMid D (2 * d +
            1) j)),
           CQAtom.role alciS (.var (alciChainNode D (2 * d + 1) (j + 1)))
             (.var (alciChainMid D (2 * d + 1) j))]))
        (8 * D + 40) (fun d _ => by
          rw [List.length_append]
          have ha1 := hcp (2 * d) (alciPA d) (alciQA d)
          have hb1 := hcp (2 * d + 1) (alciPB d) (alciQB d)
          omega)
      simp only [List.length_range] at h1 h2 h3
      have hvlen : (if flip then [CQAtom.concept alciNotExpBit (.var (alciVarX D)),
          .concept dCurBit (.var (alciVarY D D))]
        else [.concept dExpBit (.var (alciVarX D)),
              .concept alciNotCurBit (.var (alciVarY D D))]).length = 2 := by
        cases flip <;> rfl
      have : D * (8 * D + 40) = 8 * D2 + 40 * D := by dsimp [D2]; ring
      rw [hvlen]; omega
    have hD1 : D ≤ D2 := Nat.le_mul_self D
    have hMle : M ≤ 600 * D2 := by dsimp only [M]; omega
    have hEx2 : (alciMismatchCQ D flip).exVars.length ≤ 70 * D2 := by omega
    have hAt2 : (alciMismatchCQ D flip).atoms.length ≤ 90 * D2 := by omega
    have hD4 : D2 * D2 = D ^ 4 := by dsimp [D2]; ring
    have hD2 : D2 ≤ D ^ 4 := by
      rw [← hD4]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
    have hTerm1 : (alciMismatchCQ D flip).exVars.length * (4 * M + 9) ≤
        (70 * D2) * (4 * (600 * D2) + 9 * D2) :=
      Nat.mul_le_mul hEx2 (by omega)
    have hTerm2 : (alciMismatchCQ D flip).atoms.length * (32 * M + 121) ≤
        (90 * D2) * (32 * (600 * D2) + 121 * D2) :=
      Nat.mul_le_mul hAt2 (by omega)
    have hT1 : (70 * D2) * (4 * (600 * D2) + 9 * D2) = 168630 * D ^ 4 := by
      rw [← hD4]; ring
    have hT2 : (90 * D2) * (32 * (600 * D2) + 121 * D2) = 1738890 * D ^ 4 := by
      rw [← hD4]; ring
    omega
  obtain ⟨cQ, hcQ⟩ := hCQ
  let cEff := (encList encEKABEffect
    [⟨[], .not (.atom ⟨atmGoalPred, []⟩), [⟨atmGoalPred, []⟩], []⟩]).length
  let cRej := (encCQ dlRejectCQ).length
  refine ⟨64 * (cQ * cB ^ 4 + cRej + cEff + 100), fun n => ?_⟩
  set D := Bfn n + tapeBitsOf tbl.kT + 1
  have hD1 : 1 ≤ D := by omega
  have hD4 : D ^ 4 ≤ cB ^ 4 * (n + 1) ^ (4 * deg) := by
    calc D ^ 4 ≤ (cB * (n + 1) ^ deg) ^ 4 := Nat.pow_le_pow_left (hD_le n) 4
      _ = cB ^ 4 * ((n + 1) ^ deg) ^ 4 := Nat.mul_pow _ _ _
      _ = cB ^ 4 * (n + 1) ^ (4 * deg) := by rw [← Nat.pow_mul, mul_comm deg 4]
  have h1_le : 1 ≤ (n + 1) ^ (4 * deg) := Nat.one_le_pow _ _ (by omega)
  have hUCQ : (encUCQ (alciBadUCQ D)).length ≤ 6 * (cQ * D ^ 4 + cRej + 1) := by
    have hL := length_encList_le encCQ (alciBadUCQ D) (cQ * D ^ 4 + cRej) (fun q hq => by
      simp only [alciBadUCQ_def, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact (hcQ D hD1 false).trans (Nat.le_add_right _ _)
      · exact (hcQ D hD1 true).trans (Nat.le_add_right _ _)
      · exact Nat.le_add_left _ _)
    change (encList encCQ [alciMismatchCQ D false, alciMismatchCQ D true, dlRejectCQ]).length ≤ _
    simp only [alciBadUCQ_def, List.length_cons, List.length_nil] at hL; omega
  have hAct : (encEKABAction (alciAcceptAction D)).length ≤
      4 * (encUCQ (alciBadUCQ D)).length + cEff + 20 := by
    change (encPair (encList encNat) (encPair encECQ (encList encEKABEffect)) _).length ≤ _
    rw [length_encPair, length_encPair]
    have hnil : (encList encNat []).length = 0 := by simp [encList_nil]
    have hpre : (encECQ (.not (.ucq (alciBadUCQ D) []))).length =
        6 + (2 * (encUCQ (alciBadUCQ D)).length + 1 + 0) := by
      change (serializeECQ (.not (.ucq (alciBadUCQ D) []))).length = _
      simp only [serializeECQ_eq2, serializeECQ_eq3, List.length_cons]
      have hp := length_encPair (enc₁ := encUCQ) (enc₂ := encList encNat)
        (alciBadUCQ D, ([] : List ℕ))
      dsimp only at hp
      have h0 : (encList encNat []).length = 0 := by simp [encList_nil]
      omega
    dsimp only [alciAcceptAction_def, cEff]; omega
  have hActs : (encList encEKABAction (mkALCIATMDomain tbl n (Bfn n)).actions).length =
      2 * (encEKABAction (alciAcceptAction D)).length + 1 := by
    simp [mkALCIATMDomain_def, encList_cons, encList_nil, length_frame, D]
  have hcQD4 : cQ * D ^ 4 ≤ cQ * cB ^ 4 * (n + 1) ^ (4 * deg) := by
    calc cQ * D ^ 4 ≤ cQ * (cB ^ 4 * (n + 1) ^ (4 * deg)) := Nat.mul_le_mul_left _ hD4
      _ = cQ * cB ^ 4 * (n + 1) ^ (4 * deg) := by ring
  have hRest : (cRej + cEff + 100) ≤ (cRej + cEff + 100) * (n + 1) ^ (4 * deg) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hExp : 64 * (cQ * cB ^ 4 + cRej + cEff + 100) * (n + 1) ^ (4 * deg) =
      64 * (cQ * cB ^ 4 * (n + 1) ^ (4 * deg)) +
      64 * ((cRej + cEff + 100) * (n + 1) ^ (4 * deg)) := by ring
  rw [hActs, hExp]; omega

private theorem alci_encTBox_poly {tbl : ATMTable} (hval : tbl.Valid)
    (hNextQ : ∀ r ∈ tbl.rows, ∀ b : Bool, r.nextQ b ≤ tbl.numStates)
    (Bfn : ℕ → ℕ) (cB deg cMaxId : ℕ) (hcM : 1 ≤ cMaxId)
    (hPow1 : ∀ n, n + 2 ≤ 2 * (n + 1) ^ deg)
    (hPowB : ∀ n, Bfn n + tapeBitsOf tbl.kT + 2 ≤ cB * (n + 1) ^ deg)
    (hMaxId : ∀ n, ∀ c ∈ (mkALCIATMTBox tbl n (Bfn n)).concepts,
      c ≤ cMaxId * (n + 1) ^ (2 * deg)) :
    ∃ c3, ∀ n,
      (encList encFOFormula (mkALCIATMDomain tbl n (Bfn n)).tbox).length ≤
      c3 * (n + 1) ^ (4 * deg) := by
  obtain ⟨A_max, hA_max1, hA_max60⟩ : ∃ A_max,
      (tbl.kT + 2) * (3 * tapeBitsOf tbl.kT + 10) + 20 ≤ A_max ∧ 60 ≤ A_max :=
    ⟨max ((tbl.kT + 2) * (3 * tapeBitsOf tbl.kT + 10) + 20) 60, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨cF, hcF_gci, hcF_s, hcF_si⟩ : ∃ cF,
      4 ^ (A_max + 2) * (40 * (cMaxId + A_max + 2) + 120) ≤ cF ∧
      (encFOFormula (invRoleFO alciS)).length ≤ cF ∧
      (encFOFormula (invRoleFO alciSInv)).length ≤ cF :=
    ⟨4 ^ (A_max + 2) * (40 * (cMaxId + A_max + 2) + 120) +
      (encFOFormula (invRoleFO alciS)).length +
      (encFOFormula (invRoleFO alciSInv)).length,
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _),
      Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _),
      Nat.le_add_left _ _⟩
  have hEachFO : ∀ n, ∀ φ ∈ (mkALCIATMDomain tbl n (Bfn n)).tbox,
      (encFOFormula φ).length ≤ cF * (n + 1) ^ (2 * deg) := by
    intro n φ hφ
    have h1_le : 1 ≤ (n + 1) ^ (2 * deg) := Nat.one_le_pow _ _ (by omega)
    simp only [mkALCIATMDomain_def, ALCITBox.toTBox_def, List.mem_append, List.mem_map] at hφ
    rcases hφ with ⟨g, hg, rfl⟩ | ⟨r, hr, rfl⟩
    · have hwf := (mkALCIATMTBox_wellFormed hval hNextQ (n := n) (B := Bfn n)).2 g hg
      have hRle : ∀ r ∈ alciRoles, r ≤ cMaxId * (n + 1) ^ (2 * deg) := fun r hr => by
        simp only [alciRoles_def, alciS_def, alciSInv_def, invRole_def, List.mem_cons,
          List.not_mem_nil,
          or_false] at hr
        rcases hr with rfl | rfl
        · exact Nat.zero_le _
        · exact Nat.mul_pos hcM h1_le
      have hM1 : g.1.maxId ≤ cMaxId * (n + 1) ^ (2 * deg) :=
        DLConcept.maxId_le_of_uses (hMaxId n) hRle hwf.1 hwf.2.2.1
      have hM2 : g.2.maxId ≤ cMaxId * (n + 1) ^ (2 * deg) :=
        DLConcept.maxId_le_of_uses (hMaxId n) hRle hwf.2.1 hwf.2.2.2
      have hAst : max g.1.astSize g.2.astSize ≤ A_max := by
        simp only [mkALCIATMTBox_def, List.mem_append] at hg
        rcases hg with hg | hg
        · have hb := (atmDLGCIs_astSize_and_length (alciModBounds tbl n (Bfn n))).1 g hg
          omega
        · simp only [alciExtraGCIs_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_flatMap, List.mem_map, List.mem_range] at hg
          rcases hg with ((rfl | rfl | rfl | rfl) | ⟨_, _, _, _, rfl⟩) |
            ⟨_, _, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
            (simp only [alciVEx_def, alciVAll_def, DLConcept.imp_def, DLConcept.astSize_eq1,
              DLConcept.astSize_eq3, DLConcept.astSize_eq4,
              DLConcept.astSize_eq5, DLConcept.astSize_eq6, DLConcept.astSize_eq7,
              DLConcept.astSize_eq8]; omega)
      have hbase := length_encFOFormula_gci_le g
      have hp4 : 4 ^ (max g.1.astSize g.2.astSize + 2) ≤ 4 ^ (A_max + 2) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hMmax : max g.1.maxId g.2.maxId ≤ cMaxId * (n + 1) ^ (2 * deg) := max_le hM1 hM2
      have hinner : 40 * (max g.1.maxId g.2.maxId + max g.1.astSize g.2.astSize + 2) + 120 ≤
          (40 * (cMaxId + A_max + 2) + 120) * (n + 1) ^ (2 * deg) := by
        have hA : 40 * (A_max + 2) + 120 ≤ (40 * (A_max + 2) + 120) * (n + 1) ^ (2 * deg) :=
          Nat.le_mul_of_pos_right _ h1_le
        have hE : (40 * (cMaxId + A_max + 2) + 120) * (n + 1) ^ (2 * deg) =
            40 * (cMaxId * (n + 1) ^ (2 * deg)) +
            (40 * (A_max + 2) + 120) * (n + 1) ^ (2 * deg) := by ring
        omega
      calc (encFOFormula g.toFO).length
          ≤ 4 ^ (A_max + 2) * ((40 * (cMaxId + A_max + 2) + 120) * (n + 1) ^ (2 * deg)) :=
            hbase.trans (Nat.mul_le_mul hp4 hinner)
        _ = (4 ^ (A_max + 2) * (40 * (cMaxId + A_max + 2) + 120)) * (n + 1) ^ (2 * deg) := by
            rw [Nat.mul_assoc]
        _ ≤ cF * (n + 1) ^ (2 * deg) := Nat.mul_le_mul_right _ hcF_gci
    · simp only [mkALCIATMTBox_def, alciRoles_def, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hcF_s.trans (Nat.le_mul_of_pos_right _ h1_le)
      · exact hcF_si.trans (Nat.le_mul_of_pos_right _ h1_le)
  let cTLen := 45 * (tbl.kT + 1) * (cB + 2) * (cB + 2) + 40 + tbl.numStates * 6 +
    tbl.rows.length * (4 * tbl.kT + 4) + 100
  have hTLen : ∀ n, (mkALCIATMDomain tbl n (Bfn n)).tbox.length ≤
      cTLen * (n + 1) ^ (2 * deg) := by
    intro n
    set P2 := (n + 1) ^ (2 * deg)
    have h1 : 1 ≤ (n + 1) ^ deg := Nat.one_le_pow _ _ (by omega)
    have h1_2 : 1 ≤ P2 := Nat.one_le_pow _ _ (by omega)
    have hsq : (n + 1) ^ deg * (n + 1) ^ deg = P2 := by rw [← Nat.pow_add, ← two_mul]
    have hnb := hPow1 n; have hbb := hPowB n
    have hB2sq : (Bfn n + tapeBitsOf tbl.kT + 2) * (Bfn n + tapeBitsOf tbl.kT + 2) ≤
        cB * cB * P2 := by
      calc (Bfn n + tapeBitsOf tbl.kT + 2) * (Bfn n + tapeBitsOf tbl.kT + 2)
          ≤ (cB * (n + 1) ^ deg) * (cB * (n + 1) ^ deg) := Nat.mul_le_mul hbb hbb
        _ = cB * cB * ((n + 1) ^ deg * (n + 1) ^ deg) := by ring
        _ = cB * cB * P2 := by rw [hsq]
    have hATMlen := (atmDLGCIs_astSize_and_length (n := n) (alciModBounds tbl n (Bfn n))).2
    have hExtLen : (alciExtraGCIs n (Bfn n) (tapeBitsOf tbl.kT)).length ≤
        4 + 3 * (n + 2) + 8 * (Bfn n + tapeBitsOf tbl.kT + 1) := by
      simp only [alciExtraGCIs_def, List.length_append, List.length_cons, List.length_nil]
      have hf := @length_flatMap_le
      have h1 := hf (List.range (n + 2))
        (fun m => (List.range 3).map fun s =>
          (DLConcept.and (.atom cInitRoot) (.atom (cInSym m s)),
           alciVAll alciInitMid dCfg (.atom (cInSym m s)))) 3
        (by intro _ _; simp)
      have h2 := hf (List.range (Bfn n + tapeBitsOf tbl.kT + 1))
        (fun d =>
          [ (DLConcept.and (.atom (dLevel (Bfn n + tapeBitsOf tbl.kT + 1))) (.atom (dAddrBit d)),
              alciVAll alciTailMid1 alciTail1 (.atom (alciPA d))),
            (.and (.atom (dLevel (Bfn n + tapeBitsOf tbl.kT + 1))) (.neg (.atom (dAddrBit d))),
              alciVAll alciTailMid1 alciTail1
                (alciVAll alciTailMid2 alciTail2 (.atom (alciPA d)))),
            (.and (.atom (dLevel (Bfn n + tapeBitsOf tbl.kT + 1))) (.atom (dAddrBit d)),
              alciVAll alciTailMid1 alciTail1
                (alciVAll alciTailMid2 alciTail2 (.atom (alciQA d)))),
            (.and (.atom (dLevel (Bfn n + tapeBitsOf tbl.kT + 1))) (.neg (.atom (dAddrBit d))),
              alciVAll alciTailMid1 alciTail1 (.atom (alciQA d))),
            (.and (.atom (dLevel (Bfn n + tapeBitsOf tbl.kT + 1))) (.atom (dAddrBit d)),
              alciVAll alciTailMid1 alciTail1
                (alciVAll alciTailMid2 alciTail2 (.atom (alciPB d)))),
            (.and (.atom (dLevel (Bfn n + tapeBitsOf tbl.kT + 1))) (.neg (.atom (dAddrBit d))),
              alciVAll alciTailMid1 alciTail1 (.atom (alciPB d))),
            (.and (.atom (dLevel (Bfn n + tapeBitsOf tbl.kT + 1))) (.atom (dAddrBit d)),
              alciVAll alciTailMid1 alciTail1 (.atom (alciQB d))),
            (.and (.atom (dLevel (Bfn n + tapeBitsOf tbl.kT + 1))) (.neg (.atom (dAddrBit d))),
              alciVAll alciTailMid1 alciTail1
                (alciVAll alciTailMid2 alciTail2 (.atom (alciQB d)))) ]) 8
        (by intro _ _; simp)
      simp only [List.length_range] at h1 h2; omega
    simp only [mkALCIATMDomain_def, ALCITBox.toTBox_def, mkALCIATMTBox_def, alciRoles_def,
      List.length_append,
      List.length_map, List.length_cons, List.length_nil]
    have h1sq : (n + 1) ^ deg ≤ P2 := Nat.pow_le_pow_right (by omega) (by omega)
    have hB1 : Bfn n + tapeBitsOf tbl.kT + 2 ≤ cB * P2 :=
      hbb.trans (Nat.mul_le_mul_left _ h1sq)
    have hN1 : n + 2 ≤ 2 * P2 := hnb.trans (Nat.mul_le_mul_left _ h1sq)
    have hCsq : cB * cB ≤ (cB + 2) * (cB + 2) := Nat.mul_le_mul (by omega) (by omega)
    have h8C : 8 * cB ≤ 2 * ((cB + 2) * (cB + 2)) := by
      have : (cB + 2) * (cB + 2) = cB * cB + 4 * cB + 4 := by ring
      omega
    have hkBsq : (tbl.kT + 1) * ((Bfn n + tapeBitsOf tbl.kT + 2) *
        (Bfn n + tapeBitsOf tbl.kT + 2)) ≤ (tbl.kT + 1) * (cB + 2) * (cB + 2) * P2 := by
      calc (tbl.kT + 1) * ((Bfn n + tapeBitsOf tbl.kT + 2) * (Bfn n + tapeBitsOf tbl.kT + 2))
          ≤ (tbl.kT + 1) * (cB * cB * P2) := Nat.mul_le_mul_left _ hB2sq
        _ ≤ (tbl.kT + 1) * ((cB + 2) * (cB + 2) * P2) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hCsq)
        _ = (tbl.kT + 1) * (cB + 2) * (cB + 2) * P2 := by ring
    have h8B : 8 * (Bfn n + tapeBitsOf tbl.kT + 1) ≤
        2 * ((tbl.kT + 1) * (cB + 2) * (cB + 2) * P2) := by
      have h1' : 8 * (Bfn n + tapeBitsOf tbl.kT + 1) ≤ 8 * cB * P2 := by
        have := Nat.mul_le_mul_left 8 hB1; linarith
      have h2' : 8 * cB ≤ 2 * ((tbl.kT + 1) * ((cB + 2) * (cB + 2))) :=
        h8C.trans (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ (by omega)))
      have h3' : 8 * cB * P2 ≤ 2 * ((tbl.kT + 1) * (cB + 2) * (cB + 2) * P2) := by
        have := Nat.mul_le_mul_right P2 h2'
        have hE : 2 * ((tbl.kT + 1) * ((cB + 2) * (cB + 2))) * P2 =
            2 * ((tbl.kT + 1) * (cB + 2) * (cB + 2) * P2) := by ring
        omega
      exact h1'.trans h3'
    have hConst : tbl.numStates * 6 + tbl.rows.length * (4 * tbl.kT + 4) ≤
        (tbl.numStates * 6 + tbl.rows.length * (4 * tbl.kT + 4)) * P2 :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hBsq_le : (tbl.kT + 1) * (Bfn n + tapeBitsOf tbl.kT + 2) *
        (Bfn n + tapeBitsOf tbl.kT + 2) * 40 ≤
        40 * ((tbl.kT + 1) * (cB + 2) * (cB + 2) * P2) := by
      have := Nat.mul_le_mul_left 40 hkBsq; linarith
    set X := (tbl.kT + 1) * (cB + 2) * (cB + 2)
    have hcp : cTLen * P2 = 45 * X * P2 + 40 * P2 +
        (tbl.numStates * 6 + tbl.rows.length * (4 * tbl.kT + 4)) * P2 + 100 * P2 := by
      dsimp only [cTLen, X]; ring
    rw [hcp]; linarith
  refine ⟨cTLen * (2 * cF + 2), fun n => ?_⟩
  have hL := length_encList_le encFOFormula _ _ (hEachFO n)
  have hTL := hTLen n
  have h1 : 1 ≤ (n + 1) ^ (2 * deg) := Nat.one_le_pow _ _ (by omega)
  have hsq : (n + 1) ^ (2 * deg) * (n + 1) ^ (2 * deg) = (n + 1) ^ (4 * deg) := by
    rw [← Nat.pow_add]; ring_nf
  calc (encList encFOFormula (mkALCIATMDomain tbl n (Bfn n)).tbox).length
      ≤ (cTLen * (n + 1) ^ (2 * deg)) * (2 * (cF * (n + 1) ^ (2 * deg)) + 1) :=
        hL.trans (Nat.mul_le_mul_right _ hTL)
    _ ≤ (cTLen * (n + 1) ^ (2 * deg)) * ((2 * cF + 2) * (n + 1) ^ (2 * deg)) :=
        Nat.mul_le_mul_left _ (by nlinarith)
    _ = (cTLen * (2 * cF + 2)) * ((n + 1) ^ (2 * deg) * (n + 1) ^ (2 * deg)) := by ring
    _ = (cTLen * (2 * cF + 2)) * (n + 1) ^ (4 * deg) := by rw [hsq]

private theorem alci_domain_enc_poly {tbl : ATMTable} (hval : tbl.Valid)
    (hNextQ : ∀ r ∈ tbl.rows, ∀ b : Bool, r.nextQ b ≤ tbl.numStates) (k c₁ c₂ : ℕ) :
    let Bfn (n : ℕ) : ℕ := n ^ k + c₁ + c₂ + 4
    ∃ cΔ dΔ, ∀ n, (encEKABDomain (mkALCIATMDomain tbl n (Bfn n))).length ≤ cΔ * (n + 1) ^ dΔ := by
  intro Bfn
  have hB_poly : ∃ cB, ∀ n, Bfn n + tapeBitsOf tbl.kT + 2 ≤ cB * (n + 1) ^ k := by
    refine ⟨c₁ + c₂ + tapeBitsOf tbl.kT + 7, fun n => ?_⟩
    have h1 : 1 ≤ (n + 1) ^ k := Nat.one_le_pow _ _ (by omega)
    have h2 : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n) k
    dsimp only [Bfn]; nlinarith
  obtain ⟨cB, hcB⟩ := hB_poly
  let deg := max k 1
  have hPow1 : ∀ n, n + 2 ≤ 2 * (n + 1) ^ deg := fun n => by
    have : n + 1 ≤ (n + 1) ^ deg := Nat.le_self_pow (by omega : deg ≠ 0) (n + 1)
    omega
  have hPowB : ∀ n, Bfn n + tapeBitsOf tbl.kT + 2 ≤ cB * (n + 1) ^ deg := fun n =>
    (hcB n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
  have hD_le : ∀ n, Bfn n + tapeBitsOf tbl.kT + 1 ≤ cB * (n + 1) ^ deg := fun n => by
    have := hPowB n; omega
  let cIdBase := 64 * (tbl.kT + 1) + 64 * (tbl.numStates + 2) + 64 * (tbl.rows.length + 2) + 500
  let cMaxId := cIdBase + 256 * (tbl.kT + 1) * (cB + 2) * (cB + 2)
  have hMaxId : ∀ n, ∀ c ∈ (mkALCIATMTBox tbl n (Bfn n)).concepts,
      c ≤ cMaxId * (n + 1) ^ (2 * deg) := by
    intro n c hc
    have h1 : 1 ≤ (n + 1) ^ deg := Nat.one_le_pow _ _ (by omega)
    have h1sq : (n + 1) ^ deg ≤ (n + 1) ^ (2 * deg) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h1_le : 1 ≤ (n + 1) ^ (2 * deg) := Nat.one_le_pow _ _ (by omega)
    have hsq : (n + 1) ^ deg * (n + 1) ^ deg = (n + 1) ^ (2 * deg) := by
      rw [← Nat.pow_add, two_mul]
    simp only [mkALCIATMTBox_def, List.mem_append] at hc
    rcases hc with hc | hc
    · have hle := atmDLConcepts_le tbl n (Bfn n) c hc
      have hnb := hPow1 n; have hbb := hPowB n
      have hmult : (n + 2) ≤ 2 * (n + 1) ^ (2 * deg) := by omega
      have hB2 : (Bfn n + tapeBitsOf tbl.kT + 2) ≤ cB * (n + 1) ^ (2 * deg) := by nlinarith
      have hkB : tbl.kT * (Bfn n + 4) ≤ (tbl.kT + 1) * (cB + 2) * (n + 1) ^ (2 * deg) := by
        have hB4 : Bfn n + 4 ≤ (cB + 2) * (n + 1) ^ (2 * deg) := by nlinarith
        calc tbl.kT * (Bfn n + 4)
            ≤ (tbl.kT + 1) * ((cB + 2) * (n + 1) ^ (2 * deg)) :=
              Nat.mul_le_mul (Nat.le_succ _) hB4
          _ = (tbl.kT + 1) * (cB + 2) * (n + 1) ^ (2 * deg) := by rw [Nat.mul_assoc]
      have hcB_le : (tbl.kT + 1) * (cB + 2) ≤ (tbl.kT + 1) * (cB + 2) * (cB + 2) :=
        Nat.le_mul_of_pos_right _ (by omega)
      have hkB2 : tbl.kT * (Bfn n + 4) ≤
          (tbl.kT + 1) * (cB + 2) * (cB + 2) * (n + 1) ^ (2 * deg) :=
        hkB.trans (Nat.mul_le_mul_right _ hcB_le)
      dsimp only [cMaxId, cIdBase]
      nlinarith
    · simp only [alciExtraConcepts_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_range] at hc
      have hD2 : Bfn n + tapeBitsOf tbl.kT + 1 ≤ cB * (n + 1) ^ (2 * deg) := by
        have := hD_le n; nlinarith
      have hcB_le : cB ≤ (tbl.kT + 1) * (cB + 2) * (cB + 2) := by
        have h1' : cB ≤ (cB + 2) * (cB + 2) := by nlinarith
        exact h1'.trans (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega))
      rcases hc with (((((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
        ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩ <;>
        (simp only [
          alciInitMid_def, alciCfgMid1_def, alciCfgBridge_def, alciCfgMid2_def, alciTailMid1_def,
          alciTail1_def,
          alciTailMid2_def, alciTail2_def, alciNotCurBit_def, alciNotExpBit_def, alciTreeMid_def,
            alciPA_def, alciQA_def,
          alciPB_def, alciQB_def, cId_def, cMaxId, cIdBase]; nlinarith)
  have hcM : 1 ≤ cMaxId := by dsimp only [cMaxId, cIdBase]; omega
  obtain ⟨c1, hc1⟩ := alci_encPreds_poly tbl Bfn cB deg cMaxId hcM
    (fun n => by dsimp only [Bfn]; omega) hPow1 hPowB hMaxId
  obtain ⟨c2, hc2⟩ := alci_encActs_poly tbl Bfn cB deg hD_le
  obtain ⟨c3, hc3⟩ := alci_encTBox_poly hval hNextQ Bfn cB deg cMaxId hcM hPow1 hPowB hMaxId
  refine ⟨4 * c1 + 4 * c2 + 2 * c3 + 10, 4 * deg, fun n => ?_⟩
  have h1 : 1 ≤ (n + 1) ^ (4 * deg) := Nat.one_le_pow _ _ (by omega)
  have hlen : (encEKABDomain (mkALCIATMDomain tbl n (Bfn n))).length =
      2 * (encList encPredSym (mkALCIATMDomain tbl n (Bfn n)).preds).length + 1 +
      (2 * (encList encEKABAction (mkALCIATMDomain tbl n (Bfn n)).actions).length + 1 +
        (encList encFOFormula (mkALCIATMDomain tbl n (Bfn n)).tbox).length) := by
    change (encPair _ (encPair _ _) _).length = _
    rw [length_encPair, length_encPair]
  have hp1 := hc1 n; have hp2 := hc2 n; have hp3 := hc3 n
  nlinarith

/-! ### Theorem 6 ($\mathcal{ALCI}$ half) -/

/-- **Theorem 6 ($\mathcal{ALCI}$ half)**
(`no-compilation.tex`, `thm:sh-alci-no-polynomial-compilation`):
There is no polynomial compilation scheme from $\mathcal{ALCI}$ eKABs to PDDL with derived
predicates that preserves plan size polynomially (proved unconditionally via
`TwoEXP ⊈ EXP/poly`). -/
theorem alci_no_poly_compilation :
    ¬ ∃ f : CompilationScheme ALCIDomains, f.IsPolynomial ∧ f.PreservesPlanSizePoly := by
  obtain ⟨L, hL_TwoEXP, hL_not⟩ := TwoEXP_not_subset_EXPPoly
  have hL_aexp : L ∈ AEXPSPACE encBits := TwoEXP_eq_AEXPSPACE (enc := encBits) ▸ hL_TwoEXP
  obtain ⟨k, kT, State, hfin, atm, c₁, c₂, hdec⟩ := mem_AEXPSPACE_iff.mp hL_aexp
  have : Fintype State := Fintype.ofFinite State
  let numStates := Fintype.card State
  let eS : State ≃ Fin numStates := Fintype.equivFin State
  let tbl := compileATM atm eS
  let Bfn (n : ℕ) : ℕ := n ^ k + c₁ + c₂ + 4
  have hB2 : ∀ n, 2 ≤ Bfn n := fun n => by dsimp only [Bfn]; omega
  let Δ (n : ℕ) : EKABDomain := mkALCIATMDomain tbl n (Bfn n)
  have hΔ_poly :=
    alci_domain_enc_poly (compileATM_valid atm eS) (compileATM_nextQ_le atm eS) k c₁ c₂
  exact no_poly_compilation_of_uniform_reduction constStepPDDL_mem_EXP hL_not Δ
    (fun n => ⟨mkALCIATMTBox tbl n (Bfn n),
      mkALCIATMTBox_wellFormed (compileATM_valid atm eS) (compileATM_nextQ_le atm eS), rfl⟩)
    hΔ_poly (fun _ => [0]) (ComputableInPolyTime.const [0])
    mkATMSROIQInit poly_mkATMSROIQInit
    (fun _ => (⟨atmGoalPred, []⟩ : GroundAtom))
    (ComputableInPolyTime.const (⟨atmGoalPred, []⟩ : GroundAtom))
    (fun w => mkALCIATMTask_wellFormed atm eS w (hB2 w.length) (hdec.1 w).1
      (space_le_two_pow_depth k c₁ c₂ w.length))
    (fun w =>
      let ⟨_, ht⟩ := hdec.2 w
      ((hdec.1 w).2).trans
        (mkALCIATMTask_plan_iff atm eS w (hB2 w.length) (hdec.1 w).1
          (space_le_two_pow_depth k c₁ c₂ w.length) ht).1)
    (fun w hw =>
      let ⟨_, ht⟩ := hdec.2 w
      (mkALCIATMTask_plan_iff atm eS w (hB2 w.length) (hdec.1 w).1
        (space_le_two_pow_depth k c₁ c₂ w.length) ht).2 ((hdec.1 w).2.mp hw))

/-- **Theorem 6 (Full FO-Rule PDDL, $\mathcal{ALCI}$ half)**
(`preliminaries.tex:190`, `no-compilation.tex`, `thm:sh-alci-no-polynomial-compilation`):
There is no polynomial compilation scheme from $\mathcal{ALCI}$ eKABs to full FO-rule PDDL with
derived predicates (`CompilationSchemeFO`) that preserves plan size polynomially. -/
theorem alci_no_poly_compilation_fo :
    ¬ ∃ f : CompilationSchemeFO ALCIDomains, f.IsPolynomial ∧ f.PreservesPlanSizePoly := by
  obtain ⟨L, hL_TwoEXP, hL_not⟩ := TwoEXP_not_subset_EXPPoly
  have hL_aexp : L ∈ AEXPSPACE encBits := TwoEXP_eq_AEXPSPACE (enc := encBits) ▸ hL_TwoEXP
  obtain ⟨k, kT, State, hfin, atm, c₁, c₂, hdec⟩ := mem_AEXPSPACE_iff.mp hL_aexp
  have : Fintype State := Fintype.ofFinite State
  let numStates := Fintype.card State
  let eS : State ≃ Fin numStates := Fintype.equivFin State
  let tbl := compileATM atm eS
  let Bfn (n : ℕ) : ℕ := n ^ k + c₁ + c₂ + 4
  have hB2 : ∀ n, 2 ≤ Bfn n := fun n => by dsimp only [Bfn]; omega
  let Δ (n : ℕ) : EKABDomain := mkALCIATMDomain tbl n (Bfn n)
  have hΔ_poly :=
    alci_domain_enc_poly (compileATM_valid atm eS) (compileATM_nextQ_le atm eS) k c₁ c₂
  exact no_poly_compilation_of_uniform_reduction_fo constStepPDDLFO_mem_EXP hL_not Δ
    (fun n => ⟨mkALCIATMTBox tbl n (Bfn n),
      mkALCIATMTBox_wellFormed (compileATM_valid atm eS) (compileATM_nextQ_le atm eS), rfl⟩)
    hΔ_poly (fun _ => [0]) (ComputableInPolyTime.const [0])
    mkATMSROIQInit poly_mkATMSROIQInit
    (fun _ => (⟨atmGoalPred, []⟩ : GroundAtom))
    (ComputableInPolyTime.const (⟨atmGoalPred, []⟩ : GroundAtom))
    (fun w => mkALCIATMTask_wellFormed atm eS w (hB2 w.length) (hdec.1 w).1
      (space_le_two_pow_depth k c₁ c₂ w.length))
    (fun w =>
      let ⟨_, ht⟩ := hdec.2 w
      ((hdec.1 w).2).trans
        (mkALCIATMTask_plan_iff atm eS w (hB2 w.length) (hdec.1 w).1
          (space_le_two_pow_depth k c₁ c₂ w.length) ht).1)
    (fun w hw =>
      let ⟨_, ht⟩ := hdec.2 w
      (mkALCIATMTask_plan_iff atm eS w (hB2 w.length) (hdec.1 w).1
        (space_le_two_pow_depth k c₁ c₂ w.length) ht).2 ((hdec.1 w).2.mp hw))

end Papers.arxiv_2203_09361
