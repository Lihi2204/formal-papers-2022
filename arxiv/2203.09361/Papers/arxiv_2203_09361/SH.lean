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

public import Papers.arxiv_2203_09361.SHDef
public import Papers.arxiv_2203_09361.SHModel
import Papers.arxiv_2203_09361.PDDLFOUpper
import Mathlib.Tactic.Linarith

/-!
# Non-Compilability of $\mathcal{SH}$ eKABs (Theorem 6, $\mathcal{SH}$ half)

This module proves task well-formedness, plan equivalence, polynomial encoding size of the
resulting $\mathcal{SH}$ eKAB domains (`sh_domain_enc_poly`), and establishes unconditionally that
no polynomial compilation scheme from $\mathcal{SH}$ eKABs to PDDL with derived predicates preserves
plan size polynomially (`sh_no_poly_compilation`, Theorem 6 of `arXiv:2203.09361` for
$\mathcal{SH}$).
-/

public section

namespace Papers.arxiv_2203_09361

open Turing Turing.MultiTapeTM

/-! ### Task Well-Formedness, Plan Equivalence, and Polynomial Domain Size -/

theorem mkSHATMTask_wellFormed {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) {B S : ℕ} (hB : 2 ≤ B)
    (hS : atm.toPTM.toNTM.RunsInSpace w S) (hSB : S + 2 ≤ 2 ^ (B - 1)) :
    (mkSHATMTask (compileATM atm eS) B w).WellFormed := by
  have hcons : Consistent (mkATMSROIQInit w)
      (mkSHATMTBox (compileATM atm eS) w.length B).toTBox := by
    have hm := shModel_satisfies_state_and_tbox atm eS w hB hS hSB False
    exact ⟨SHNode, inferInstance, shModel atm eS w B False, hm.1, hm.2⟩
  refine ⟨hcons, ?_, by simp [mkSHATMTask_def], by simp [mkSHATMTask_def, mkSHATMDomain_def],
    by simp [mkSHATMTask_def, atmGoalPred_def], ?_, ?_⟩
  · intro c hc
    simp only [mkSHATMTask_def, mkATMSROIQInit_def, State.adom_def, List.foldr_cons,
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
    simp only [mkSHATMTask_def, mkATMSROIQInit_def, List.mem_cons, List.mem_map,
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
    simp only [mkSHATMTask_def, mkSHATMDomain_def, List.mem_singleton] at hact; subst hact
    refine ⟨by simp [shAcceptAction_def, ECQ.freeVars_eq2, ECQ.freeVars_eq3], fun e he => ?_⟩
    simp only [shAcceptAction_def, List.mem_singleton] at he; subst he
    refine ⟨by simp [ECQ.freeVars_eq1, ECQ.freeVars_eq3,
      Atom.vars_def], fun at_ hat => ?_, fun at_ hat => by simp at hat⟩
    simp only [List.mem_singleton] at hat; subst hat
    exact ⟨by simp [mkSHATMTask_def,
      mkSHATMDomain_def], by simp [atmGoalPred_def], by simp [Atom.consts_def],
      by simp [Atom.vars_def]⟩

theorem mkSHATMTask_plan_iff {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) {B S t : ℕ} (hB : 2 ≤ B)
    (hS : atm.toPTM.toNTM.RunsInSpace w S) (hSB : S + 2 ≤ 2 ^ (B - 1))
    (hT : atm.toPTM.toNTM.RunsInTime w t) :
    let task := mkSHATMTask (compileATM atm eS) B w
    (atm.Accepts w ↔ task.HasPlan) ∧
    (atm.Accepts w → ∃ π, task.IsPlan π ∧ π.length ≤ 1) := by
  intro task
  set D := B + tapeBitsOf kT + 1
  have hpre_iff : atm.Accepts w ↔
      ¬ EntailsUCQ (mkATMSROIQInit w)
        (mkSHATMTBox (compileATM atm eS) w.length B).toTBox (fun _ => 0) (shBadUCQ D) := by
    constructor
    · intro hacc hent
      have hm := shModel_satisfies_state_and_tbox atm eS w hB hS hSB False
      exact shModel_not_bad atm eS w hB hacc False
        (hent SHNode inferInstance (shModel atm eS w B False) hm.1 hm.2)
    · intro hnent
      by_contra hnacc
      apply hnent
      intro Δ hne I hinit htbox
      by_contra hnobad
      exact hnacc (sh_sound atm eS w hB hS hSB hT I hinit htbox hnobad)
  have hGoalNotInit : ⟨atmGoalPred, []⟩ ∉ mkATMSROIQInit w := by
    intro h
    simp only [mkATMSROIQInit_def, List.mem_cons, List.mem_map, List.mem_range] at h
    rcases h with h | ⟨_, _, h⟩
    · have := congrArg (fun a => a.pred.arity) h; simp [atmGoalPred_def, conceptPred_def] at this
    · have := congrArg (fun a => a.pred.arity) h; simp [atmGoalPred_def, conceptPred_def] at this
  have h1step : atm.Accepts w → ∃ π, task.IsPlan π ∧ π.length ≤ 1 := by
    intro hacc
    have hnent := hpre_iff.mp hacc
    let g : EKABGroundStep := ⟨shAcceptAction D, []⟩
    refine ⟨[g], ⟨task.apply { a | a ∈ mkATMSROIQInit w } g, ⟨?_, rfl⟩, ?_⟩, le_rfl⟩
    · refine ⟨by simp [g, task, mkSHATMTask_def, mkSHATMDomain_def, compileATM_def, D], rfl,
        fun o ho => by simp [g] at ho, ?_, ?_⟩
      · change ¬ EntailsUCQSet { a | a ∈ mkATMSROIQInit w }
          (mkSHATMTBox (compileATM atm eS) w.length B).toTBox
          (assignParams [] [] (fun _ => 0)) (shBadUCQ D)
        have hfn : assignParams [] [] (fun _ => 0) = (fun _ => 0) := rfl
        rw [hfn, entailsUCQSet_list]; exact hnent
      · have hm := shModel_satisfies_state_and_tbox atm eS w hB hS hSB True
        refine ⟨SHNode, inferInstance, shModel atm eS w B True, ?_, hm.2⟩
        intro a ha
        rcases ha with ⟨e, θ, ⟨he, _, _, _⟩, at_, hat, rfl⟩ | ⟨ha, _⟩
        · simp only [g, shAcceptAction_def, List.mem_singleton] at he; subst he
          simp only [List.mem_singleton] at hat; subst hat
          exact shModel_interp_goal atm eS w B True |>.mpr trivial
        · exact hm.1 a ha
    · refine Or.inl ⟨⟨[], .not (.atom ⟨atmGoalPred, []⟩), [⟨atmGoalPred, []⟩], []⟩,
        assignParams [] [] (fun _ => 0), ⟨by simp [g, shAcceptAction_def], by simp,
        fun _ _ => rfl, hGoalNotInit⟩, ⟨atmGoalPred, []⟩, by simp, rfl⟩
  refine ⟨⟨fun h => let ⟨π, hπ, _⟩ := h1step h; ⟨π, hπ⟩, ?_⟩, h1step⟩
  rintro ⟨π, s_end, hexec, hgoal⟩
  cases π with
  | nil => simp only [EKABTask.Executes_eq1] at hexec; subst hexec; exact absurd hgoal hGoalNotInit
  | cons g rest =>
    obtain ⟨happ, _⟩ := hexec
    have hgAct : g.action = shAcceptAction D := by
      have := happ.1
      simp only [task, mkSHATMTask_def, mkSHATMDomain_def, compileATM_def,
        List.mem_singleton] at this
      exact this
    have hgArgs : g.args = [] := by
      have hlen := happ.2.1; rw [hgAct] at hlen; exact List.eq_nil_of_length_eq_zero hlen
    have hpre := happ.2.2.2.1
    rw [hgAct, hgArgs] at hpre
    have hfn : assignParams [] [] (fun _ => 0) = (fun _ => 0) := rfl
    simp only [shAcceptAction_def, ECQ.evalSet_eq2, ECQ.evalSet_eq3,
      hfn, entailsUCQSet_list] at hpre
    exact hpre_iff.mpr hpre

private lemma sh_flatMap_length_le {α β : Type} (l : List α) (f : α → List β) (m : ℕ)
    (hm : ∀ x ∈ l, (f x).length ≤ m) : (l.flatMap f).length ≤ l.length * m := by
  induction l with
  | nil => simp
  | cons a r ih =>
    have h1 := hm a List.mem_cons_self
    have h2 := ih fun x hx => hm x (List.mem_cons_of_mem _ hx)
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; nlinarith

private theorem sh_encActs_poly (tbl : ATMTable) (Bfn : ℕ → ℕ) (cB deg : ℕ)
    (hD_le : ∀ n, Bfn n + tapeBitsOf tbl.kT + 1 ≤ cB * (n + 1) ^ deg) :
    ∃ c2, ∀ n,
      (encList encEKABAction (mkSHATMDomain tbl n (Bfn n)).actions).length ≤
      c2 * (n + 1) ^ (4 * deg) := by
  have hCQ : ∃ cQ, ∀ D, 1 ≤ D → ∀ flip, (encCQ (shMismatchCQ D flip)).length ≤ cQ * D ^ 4 := by
    refine ⟨1000000, fun D hD flip => ?_⟩
    set D2 := D * D
    let M := 64 * (D + 2) + 3 * D2 + 20 * D + 100
    have hhv : ∀ v ∈ (shMismatchCQ D flip).exVars, v ≤ M := by
      intro v hv; simp only [shMismatchCQ_def, List.mem_range] at hv
      have : D * (2 * D + 8) = 2 * D2 + 8 * D := by dsimp [D2]; ring
      dsimp only [M]; omega
    have hha : ∀ a ∈ (shMismatchCQ D flip).atoms, (encCQAtom a).length ≤ 16 * M + 60 := by
      intro a ha
      apply length_encCQAtom_le a M
      simp only [shMismatchCQ_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap, List.mem_map, List.mem_range] at ha
      rcases ha with ((((rfl | rfl | rfl | rfl | rfl) | ⟨j, hj, rfl | rfl⟩) |
        ⟨j, hj, rfl | rfl⟩) | hv) | ⟨d, hd, hb⟩
      · dsimp only [dCfg_def, cId_def, M]; omega
      · dsimp only [shR_def, M]; omega
      · dsimp only [shCfg0_def, cId_def, M]; omega
      · dsimp only [shR_def, M]; omega
      · dsimp only [dCfg_def, cId_def, M]; omega
      · refine ⟨by dsimp [shR_def]; omega, ?_, ?_⟩ <;>
          (dsimp [shVarX_def, M]; (try split_ifs); all_goals omega)
      · refine ⟨by dsimp [dLevel_def, cId_def, M]; omega, ?_⟩
        dsimp [shVarX_def, M]; omega
      · refine ⟨by dsimp [shR_def]; omega, ?_, ?_⟩ <;>
          (dsimp [shVarY_def, M]; (try split_ifs); all_goals omega)
      · refine ⟨by dsimp [dLevel_def, cId_def, M]; omega, ?_⟩
        dsimp [shVarY_def, M]; omega
      · cases flip <;>
          (simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
            or_false] at hv;
           rcases hv with rfl | rfl <;>
           (refine ⟨by dsimp [
             dExpBit_def, dCurBit_def, shNotCurBit_def, shNotExpBit_def, cId_def, M]; omega, ?_⟩;
            dsimp [shVarX_def, shVarY_def, M]; split_ifs; all_goals omega))
      · have hdD : d * (2 * D + 8) ≤ 2 * D2 + 8 * D := by
          calc d * (2 * D + 8) ≤ D * (2 * D + 8) := Nat.mul_le_mul_right _ (by omega)
            _ = 2 * D2 + 8 * D := by dsimp [D2]; ring
        rcases hb with ((rfl | rfl | rfl | rfl) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
        · refine ⟨by dsimp [shT_def]; omega, ?_, ?_⟩ <;>
            (dsimp [shVarX_def, shVarL_def, shBitBlk_def, M]; (try split_ifs); all_goals omega)
        · refine ⟨by dsimp [shP_def, cId_def, M]; omega, ?_⟩
          dsimp [shVarL_def, shBitBlk_def, M]; omega
        · refine ⟨by dsimp [shT_def]; omega, ?_, ?_⟩ <;>
            (dsimp [shVarY_def, shVarR_def, shBitBlk_def, M]; (try split_ifs); all_goals omega)
        · refine ⟨by dsimp [shQ_def, cId_def, M]; omega, ?_⟩
          dsimp [shVarR_def, shBitBlk_def, M]; omega
        · refine ⟨by dsimp [shR_def]; omega, ?_, ?_⟩ <;>
            (dsimp [shVarL_def, shBitBlk_def, M]; omega)
        · refine ⟨by dsimp [shR_def]; omega, ?_, ?_⟩ <;>
            (dsimp [shVarR_def, shBitBlk_def, M]; (try split_ifs); all_goals omega)
    have hlenQ := length_encCQ_le (shMismatchCQ D flip) M hhv hha
    have hExLen : (shMismatchCQ D flip).exVars.length ≤ 3 * D2 + 11 * D + 3 := by
      simp only [shMismatchCQ_def, List.length_range]
      have : D * (2 * D + 8) = 2 * D2 + 8 * D := by dsimp [D2]; ring
      omega
    have hAtLen : (shMismatchCQ D flip).atoms.length ≤ 3 * D2 + 15 * D + 10 := by
      simp only [shMismatchCQ_def, List.length_append, List.length_cons, List.length_nil]
      have h1 := sh_flatMap_length_le (List.range D) (fun j =>
        [CQAtom.role shR (.var (shVarX j)) (.var (shVarX (j + 1))),
         .concept (dLevel (j + 1)) (.var (shVarX (j + 1)))]) 2 (by intro _ _; simp)
      have h2 := sh_flatMap_length_le (List.range D) (fun j =>
        [CQAtom.role shR (.var (shVarY D j)) (.var (shVarY D (j + 1))),
         .concept (dLevel (j + 1)) (.var (shVarY D (j + 1)))]) 2 (by intro _ _; simp)
      have h3 := sh_flatMap_length_le (List.range D) (fun d =>
        [ CQAtom.role shT (.var (shVarX D)) (.var (shVarL D d (D + 2))),
          .concept (shP d) (.var (shVarL D d (D + 2))),
          .role shT (.var (shVarY D D)) (.var (shVarR D d (D + 4))),
          .concept (shQ d) (.var (shVarR D d (D + 4))) ] ++
        ((List.range (D + 2)).map fun j =>
          .role shR (.var (shVarL D d j)) (.var (shVarL D d (j + 1)))) ++
        ((List.range (D + 4)).map fun j =>
          .role shR (.var (shVarR D d j)) (.var (shVarR D d (j + 1)))))
        (2 * D + 10) (by intro _ _; simp; omega)
      simp only [List.length_range] at h1 h2 h3
      have hvlen : (if flip then [CQAtom.concept shNotExpBit (.var (shVarX D)),
          .concept dCurBit (.var (shVarY D D))]
        else [.concept dExpBit (.var (shVarX D)), .concept shNotCurBit (.var (shVarY D D))]).length
          = 2 := by cases flip <;> rfl
      have : D * (2 * D + 10) = 2 * D2 + 10 * D := by dsimp [D2]; ring
      rw [hvlen]; omega
    have hD1 : D ≤ D2 := Nat.le_mul_self D
    have hMle : M ≤ 400 * D2 := by dsimp only [M]; omega
    have hEx2 : (shMismatchCQ D flip).exVars.length ≤ 20 * D2 := by omega
    have hAt2 : (shMismatchCQ D flip).atoms.length ≤ 30 * D2 := by omega
    have hD4 : D2 * D2 = D ^ 4 := by dsimp [D2]; ring
    have hD2 : D2 ≤ D ^ 4 := by
      rw [← hD4]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
    have hTerm1 : (shMismatchCQ D flip).exVars.length * (4 * M + 9) ≤
        (20 * D2) * (4 * (400 * D2) + 9 * D2) :=
      Nat.mul_le_mul hEx2 (by omega)
    have hTerm2 : (shMismatchCQ D flip).atoms.length * (32 * M + 121) ≤
        (30 * D2) * (32 * (400 * D2) + 121 * D2) :=
      Nat.mul_le_mul hAt2 (by omega)
    have hT1 : (20 * D2) * (4 * (400 * D2) + 9 * D2) = 32180 * D ^ 4 := by
      rw [← hD4]; ring
    have hT2 : (30 * D2) * (32 * (400 * D2) + 121 * D2) = 387630 * D ^ 4 := by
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
  have hUCQ : (encUCQ (shBadUCQ D)).length ≤ 6 * (cQ * D ^ 4 + cRej + 1) := by
    have hL := length_encList_le encCQ (shBadUCQ D) (cQ * D ^ 4 + cRej) (fun q hq => by
      simp only [shBadUCQ_def, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact (hcQ D hD1 false).trans (Nat.le_add_right _ _)
      · exact (hcQ D hD1 true).trans (Nat.le_add_right _ _)
      · exact Nat.le_add_left _ _)
    change (encList encCQ [shMismatchCQ D false, shMismatchCQ D true, dlRejectCQ]).length ≤ _
    simp only [shBadUCQ_def, List.length_cons, List.length_nil] at hL; omega
  have hAct : (encEKABAction (shAcceptAction D)).length ≤
      4 * (encUCQ (shBadUCQ D)).length + cEff + 20 := by
    change (encPair (encList encNat) (encPair encECQ (encList encEKABEffect)) _).length ≤ _
    rw [length_encPair, length_encPair]
    have hnil : (encList encNat []).length = 0 := by simp [encList_nil]
    have hpre : (encECQ (.not (.ucq (shBadUCQ D) []))).length =
        6 + (2 * (encUCQ (shBadUCQ D)).length + 1 + 0) := by
      change (serializeECQ (.not (.ucq (shBadUCQ D) []))).length = _
      simp only [serializeECQ_eq2, serializeECQ_eq3, List.length_cons]
      have hp := length_encPair (enc₁ := encUCQ) (enc₂ := encList encNat)
        (shBadUCQ D, ([] : List ℕ))
      dsimp only at hp
      have h0 : (encList encNat []).length = 0 := by simp [encList_nil]
      omega
    dsimp only [shAcceptAction_def, cEff]; omega
  have hActs : (encList encEKABAction (mkSHATMDomain tbl n (Bfn n)).actions).length =
      2 * (encEKABAction (shAcceptAction D)).length + 1 := by
    simp [mkSHATMDomain_def, encList_cons, encList_nil, length_frame, D]
  have hcQD4 : cQ * D ^ 4 ≤ cQ * cB ^ 4 * (n + 1) ^ (4 * deg) := by
    calc cQ * D ^ 4 ≤ cQ * (cB ^ 4 * (n + 1) ^ (4 * deg)) := Nat.mul_le_mul_left _ hD4
      _ = cQ * cB ^ 4 * (n + 1) ^ (4 * deg) := by ring
  have hRest : (cRej + cEff + 100) ≤ (cRej + cEff + 100) * (n + 1) ^ (4 * deg) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hExp : 64 * (cQ * cB ^ 4 + cRej + cEff + 100) * (n + 1) ^ (4 * deg) =
      64 * (cQ * cB ^ 4 * (n + 1) ^ (4 * deg)) +
      64 * ((cRej + cEff + 100) * (n + 1) ^ (4 * deg)) := by ring
  rw [hActs, hExp]; omega

private theorem sh_encTBox_poly {tbl : ATMTable} (hval : tbl.Valid)
    (hNextQ : ∀ r ∈ tbl.rows, ∀ b : Bool, r.nextQ b ≤ tbl.numStates)
    (Bfn : ℕ → ℕ) (cB deg cMaxId : ℕ) (hcM : 1 ≤ cMaxId)
    (hPow1 : ∀ n, n + 2 ≤ 2 * (n + 1) ^ deg)
    (hPowB : ∀ n, Bfn n + tapeBitsOf tbl.kT + 2 ≤ cB * (n + 1) ^ deg)
    (hMaxId : ∀ n, ∀ c ∈ (mkSHATMTBox tbl n (Bfn n)).concepts, c ≤ cMaxId * (n + 1) ^ (2 * deg)) :
    ∃ c3, ∀ n,
      (encList encFOFormula (mkSHATMDomain tbl n (Bfn n)).tbox).length ≤
      c3 * (n + 1) ^ (4 * deg) := by
  obtain ⟨A_max, hA_max1, hA_max50⟩ : ∃ A_max,
      (tbl.kT + 2) * (3 * tapeBitsOf tbl.kT + 10) + 20 ≤ A_max ∧ 50 ≤ A_max :=
    ⟨max ((tbl.kT + 2) * (3 * tapeBitsOf tbl.kT + 10) + 20) 50, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨cF, hcF_gci, hcF_sub, hcF_ch⟩ : ∃ cF,
      4 ^ (A_max + 2) * (40 * (cMaxId + A_max + 2) + 120) ≤ cF ∧
      (encFOFormula (HornALCHOIQAxiom.roleSub shR shT).toFO).length ≤ cF ∧
      (encFOFormula (roleChainFO shT shT shT)).length ≤ cF :=
    ⟨4 ^ (A_max + 2) * (40 * (cMaxId + A_max + 2) + 120) +
      (encFOFormula (HornALCHOIQAxiom.roleSub shR shT).toFO).length +
      (encFOFormula (roleChainFO shT shT shT)).length,
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _),
      Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _),
      Nat.le_add_left _ _⟩
  have hEachFO : ∀ n, ∀ φ ∈ (mkSHATMDomain tbl n (Bfn n)).tbox,
      (encFOFormula φ).length ≤ cF * (n + 1) ^ (2 * deg) := by
    intro n φ hφ
    have h1_le : 1 ≤ (n + 1) ^ (2 * deg) := Nat.one_le_pow _ _ (by omega)
    simp only [mkSHATMDomain_def, SHTBox.toTBox_def, List.mem_append, List.mem_map] at hφ
    rcases hφ with (⟨g, hg, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨r, hr, rfl⟩
    · have hwf := (mkSHATMTBox_wellFormed hval hNextQ (n := n) (B := Bfn n)).1 g hg
      have hRle : ∀ r ∈ shRoles, r ≤ cMaxId * (n + 1) ^ (2 * deg) := fun r hr => by
        simp only [shRoles_def, shR_def, shT_def, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact Nat.zero_le _
        · exact hcM.trans (Nat.le_mul_of_pos_right _ h1_le)
      have hM1 : g.1.maxId ≤ cMaxId * (n + 1) ^ (2 * deg) :=
        DLConcept.maxId_le_of_uses (hMaxId n) hRle hwf.1 hwf.2.2.1
      have hM2 : g.2.maxId ≤ cMaxId * (n + 1) ^ (2 * deg) :=
        DLConcept.maxId_le_of_uses (hMaxId n) hRle hwf.2.1 hwf.2.2.2
      have hAst : max g.1.astSize g.2.astSize ≤ A_max := by
        simp only [mkSHATMTBox_def, List.mem_append] at hg
        rcases hg with hg | hg
        · have hb := (atmDLGCIs_astSize_and_length (shModBounds tbl n (Bfn n))).1 g hg
          omega
        · simp only [shExtraGCIs_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_flatMap, List.mem_map, List.mem_range] at hg
          rcases hg with ((rfl | rfl | rfl | rfl) | ⟨_, _, _, _, rfl⟩) |
            ⟨_, _, rfl | rfl | rfl | rfl⟩ <;>
            (simp only [DLConcept.imp_def,
              DLConcept.astSize_eq3, DLConcept.astSize_eq4, DLConcept.astSize_eq5,
              DLConcept.astSize_eq6, DLConcept.astSize_eq7, DLConcept.astSize_eq8]; omega)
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
    · simp only [mkSHATMTBox_def, List.mem_singleton] at hp; subst hp
      exact hcF_sub.trans (Nat.le_mul_of_pos_right _ h1_le)
    · simp only [mkSHATMTBox_def, List.mem_singleton] at hr; subst hr
      exact hcF_ch.trans (Nat.le_mul_of_pos_right _ h1_le)
  let cTLen := 45 * (tbl.kT + 1) * (cB + 2) * (cB + 2) + 40 + tbl.numStates * 6 +
    tbl.rows.length * (4 * tbl.kT + 4) + 100
  have hTLen : ∀ n, (mkSHATMDomain tbl n (Bfn n)).tbox.length ≤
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
    have hATMlen := (atmDLGCIs_astSize_and_length (n := n) (shModBounds tbl n (Bfn n))).2
    have hExtLen : (shExtraGCIs n (Bfn n) (tapeBitsOf tbl.kT)).length ≤
        4 + 3 * (n + 2) + 4 * (Bfn n + tapeBitsOf tbl.kT + 1) := by
      simp only [shExtraGCIs_def, List.length_append, List.length_cons, List.length_nil]
      have h1 := sh_flatMap_length_le (List.range (n + 2))
        (fun m => (List.range 3).map fun s =>
          (DLConcept.and (.atom cInitRoot) (.atom (cInSym m s)),
           DLConcept.forallR shR (.imp (.atom dCfg) (.atom (cInSym m s))))) 3
        (by intro _ _; simp)
      have h2 := sh_flatMap_length_le (List.range (Bfn n + tapeBitsOf tbl.kT + 1))
        (fun d =>
          [ (DLConcept.and (.atom (dLevel (Bfn n + tapeBitsOf tbl.kT + 1))) (.atom (dAddrBit d)),
             DLConcept.forallR shR (.imp (.atom shTail1) (.atom (shP d)))),
            (.and (.atom (dLevel (Bfn n + tapeBitsOf tbl.kT + 1))) (.neg (.atom (dAddrBit d))),
             .forallR shR (.imp (.atom shTail1)
               (.forallR shR (.imp (.atom shTail2) (.atom (shP d)))))),
            (.and (.atom (dLevel (Bfn n + tapeBitsOf tbl.kT + 1))) (.atom (dAddrBit d)),
             .forallR shR (.imp (.atom shTail1) (.atom (shQ d)))),
            (.and (.atom (dLevel (Bfn n + tapeBitsOf tbl.kT + 1))) (.neg (.atom (dAddrBit d))),
             .forallR shR (.imp (.atom shTail1)
               (.forallR shR (.imp (.atom shTail2) (.atom (shQ d)))))) ]) 4
        (by intro _ _; simp)
      simp only [List.length_range] at h1 h2; omega
    simp only [mkSHATMDomain_def, SHTBox.toTBox_def, mkSHATMTBox_def, List.length_append,
      List.length_map,
      List.length_cons, List.length_nil]
    have h1sq : (n + 1) ^ deg ≤ P2 := Nat.pow_le_pow_right (by omega) (by omega)
    have hB1 : Bfn n + tapeBitsOf tbl.kT + 2 ≤ cB * P2 :=
      hbb.trans (Nat.mul_le_mul_left _ h1sq)
    have hN1 : n + 2 ≤ 2 * P2 := hnb.trans (Nat.mul_le_mul_left _ h1sq)
    have hCsq : cB * cB ≤ (cB + 2) * (cB + 2) := Nat.mul_le_mul (by omega) (by omega)
    have h4C : 4 * cB ≤ (cB + 2) * (cB + 2) := by
      have : (cB + 2) * (cB + 2) = cB * cB + 4 * cB + 4 := by ring
      omega
    have hkBsq : (tbl.kT + 1) * ((Bfn n + tapeBitsOf tbl.kT + 2) *
        (Bfn n + tapeBitsOf tbl.kT + 2)) ≤ (tbl.kT + 1) * (cB + 2) * (cB + 2) * P2 := by
      calc (tbl.kT + 1) * ((Bfn n + tapeBitsOf tbl.kT + 2) * (Bfn n + tapeBitsOf tbl.kT + 2))
          ≤ (tbl.kT + 1) * (cB * cB * P2) := Nat.mul_le_mul_left _ hB2sq
        _ ≤ (tbl.kT + 1) * ((cB + 2) * (cB + 2) * P2) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hCsq)
        _ = (tbl.kT + 1) * (cB + 2) * (cB + 2) * P2 := by ring
    have h4B : 4 * (Bfn n + tapeBitsOf tbl.kT + 1) ≤ (tbl.kT + 1) * (cB + 2) * (cB + 2) * P2 := by
      have h1' : 4 * (Bfn n + tapeBitsOf tbl.kT + 1) ≤ 4 * cB * P2 := by
        have := Nat.mul_le_mul_left 4 hB1; linarith
      have h2' : 4 * cB ≤ (tbl.kT + 1) * (cB + 2) * (cB + 2) :=
        h4C.trans (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega))
      exact h1'.trans (Nat.mul_le_mul_right P2 h2')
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
  calc (encList encFOFormula (mkSHATMDomain tbl n (Bfn n)).tbox).length
      ≤ (cTLen * (n + 1) ^ (2 * deg)) * (2 * (cF * (n + 1) ^ (2 * deg)) + 1) :=
        hL.trans (Nat.mul_le_mul_right _ hTL)
    _ ≤ (cTLen * (n + 1) ^ (2 * deg)) * ((2 * cF + 2) * (n + 1) ^ (2 * deg)) :=
        Nat.mul_le_mul_left _ (by nlinarith)
    _ = (cTLen * (2 * cF + 2)) * ((n + 1) ^ (2 * deg) * (n + 1) ^ (2 * deg)) := by ring
    _ = (cTLen * (2 * cF + 2)) * (n + 1) ^ (4 * deg) := by rw [hsq]

private theorem sh_domain_enc_poly {tbl : ATMTable} (hval : tbl.Valid)
    (hNextQ : ∀ r ∈ tbl.rows, ∀ b : Bool, r.nextQ b ≤ tbl.numStates) (k c₁ c₂ : ℕ) :
    let Bfn (n : ℕ) : ℕ := n ^ k + c₁ + c₂ + 4
    ∃ cΔ dΔ, ∀ n, (encEKABDomain (mkSHATMDomain tbl n (Bfn n))).length ≤ cΔ * (n + 1) ^ dΔ := by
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
  have hMaxId : ∀ n, ∀ c ∈ (mkSHATMTBox tbl n (Bfn n)).concepts,
      c ≤ cMaxId * (n + 1) ^ (2 * deg) := by
    intro n c hc
    have h1 : 1 ≤ (n + 1) ^ deg := Nat.one_le_pow _ _ (by omega)
    have h1sq : (n + 1) ^ deg ≤ (n + 1) ^ (2 * deg) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h1_le : 1 ≤ (n + 1) ^ (2 * deg) := Nat.one_le_pow _ _ (by omega)
    have hsq : (n + 1) ^ deg * (n + 1) ^ deg = (n + 1) ^ (2 * deg) := by
      rw [← Nat.pow_add, two_mul]
    simp only [mkSHATMTBox_def, List.mem_append] at hc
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
    · simp only [shExtraConcepts_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_range] at hc
      have hD2 : Bfn n + tapeBitsOf tbl.kT + 1 ≤ cB * (n + 1) ^ (2 * deg) := by
        have := hD_le n; nlinarith
      have hcB_le : cB ≤ (tbl.kT + 1) * (cB + 2) * (cB + 2) := by
        have h1' : cB ≤ (cB + 2) * (cB + 2) := by nlinarith
        exact h1'.trans (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega))
      rcases hc with ((rfl | rfl | rfl | rfl | rfl) | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩ <;>
        (simp only [
          shCfg0_def, shTail1_def, shTail2_def, shNotCurBit_def, shNotExpBit_def, shP_def, shQ_def,
          cId_def,
          cMaxId, cIdBase]; nlinarith)
  let cPredLen := 6 * (tbl.kT + 1) * (cB + 2) * (cB + 2) + tbl.numStates + tbl.rows.length + 40
  have hPredLen : ∀ n, (mkSHATMDomain tbl n (Bfn n)).preds.length ≤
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
      have hfm : ∀ {α : Type} (l : List α) (f : α → List ℕ) (k : ℕ),
          (∀ x ∈ l, (f x).length ≤ k) → (l.flatMap f).length ≤ l.length * k :=
        fun l f k h => sh_flatMap_length_le l f k h
      have h1a := hfm (List.range (n + 2)) (fun m => (List.range 3).map fun s => cInSym m s) 3
        (by intro _ _; simp)
      have h1b := hfm (List.range tbl.kT) (fun i => (List.range 3).map fun s => dReadSym i s) 3
        (by intro _ _; simp)
      have h1c := hfm (List.range tbl.kT) (fun i => (List.range 3).map fun s => dWriteSym i s) 3
        (by intro _ _; simp)
      have h1d := hfm (List.range tbl.kT) (fun i => (List.range 3).map fun mv => dMove i mv) 3
        (by intro _ _; simp)
      have h1e := hfm (List.range tbl.kT)
        (fun i => (List.range (Bfn n)).map fun j => dWorkHead (Bfn n) i j) (Bfn n)
        (by intro _ _; simp)
      have h1f := hfm (List.range tbl.kT)
        (fun i => (List.range (Bfn n)).map fun j => dNextWorkHead (Bfn n) i j) (Bfn n)
        (by intro _ _; simp)
      have h1g := hfm (List.range tbl.kT)
        (fun i => (List.range (Bfn n + 1)).map fun d => dCarry (Bfn n) i d) (Bfn n + 1)
        (by intro _ _; simp)
      have h1h := hfm (List.range tbl.kT)
        (fun i => (List.range (Bfn n + 1)).map fun d => dBorrow (Bfn n) i d) (Bfn n + 1)
        (by intro _ _; simp)
      have h1i := hfm (List.range tbl.kT)
        (fun i => (List.range (Bfn n + 1)).map fun d => dHeadMatch (Bfn n) i d) (Bfn n + 1)
        (by intro _ _; simp)
      simp only [List.length_range] at h1a h1b h1c h1d h1e h1f h1g h1h h1i
      have h5B : 5 * Bfn n ≤ 2 * ((Bfn n + 1) * (Bfn n + 1)) := by
        have hsqB : 2 * ((Bfn n + 1) * (Bfn n + 1)) = 2 * (Bfn n * Bfn n) + 4 * Bfn n + 2 := by ring
        have hBB : Bfn n ≤ Bfn n * Bfn n := Nat.le_mul_self _
        omega
      have h5k : tbl.kT * Bfn n + tbl.kT * Bfn n + tbl.kT * (Bfn n + 1) +
          tbl.kT * (Bfn n + 1) + tbl.kT * (Bfn n + 1) ≤
          (tbl.kT + 1) * (Bfn n + 1) * (Bfn n + 1) * 2 + 3 * tbl.kT := by
        have h1' : tbl.kT * (5 * Bfn n) ≤ (tbl.kT + 1) * (2 * ((Bfn n + 1) * (Bfn n + 1))) :=
          Nat.mul_le_mul (Nat.le_succ _) h5B
        have h2' : (tbl.kT + 1) * (2 * ((Bfn n + 1) * (Bfn n + 1))) =
            (tbl.kT + 1) * (Bfn n + 1) * (Bfn n + 1) * 2 := by ring
        have h3' : tbl.kT * Bfn n + tbl.kT * Bfn n + tbl.kT * (Bfn n + 1) +
            tbl.kT * (Bfn n + 1) + tbl.kT * (Bfn n + 1) = tbl.kT * (5 * Bfn n) + 3 * tbl.kT := by
          ring
        omega
      have : tbl.kT * 3 + tbl.kT * 3 + tbl.kT * 3 = 9 * tbl.kT := by ring
      omega
    simp only [mkSHATMDomain_def, mkSHATMTBox_def, shExtraConcepts_def, shRoles_def,
      List.length_cons,
      List.length_append, List.length_map, List.length_range, List.length_nil]
    have h1_le : 1 ≤ P2 := Nat.one_le_pow _ _ (by omega)
    have hB2P : Bfn n + tapeBitsOf tbl.kT + 2 ≤ cB * P2 :=
      hbb.trans (Nat.mul_le_mul_left _ h1sq)
    have hN2P : n + 2 ≤ 2 * P2 := hnb.trans (Nat.mul_le_mul_left _ h1sq)
    have htk : 12 * tbl.kT ≤ 3 * (tbl.kT + 1) * (cB + 2) * (cB + 2) * P2 := by
      have h4 : 4 ≤ (cB + 2) * (cB + 2) :=
        Nat.mul_le_mul (by omega : 2 ≤ cB + 2) (by omega : 2 ≤ cB + 2)
      have h0 : 12 * tbl.kT ≤ 3 * (tbl.kT + 1) * (cB + 2) * (cB + 2) := by
        calc 12 * tbl.kT = 3 * tbl.kT * 4 := by ring
          _ ≤ 3 * (tbl.kT + 1) * 4 := Nat.mul_le_mul_right 4 (by omega)
          _ ≤ 3 * (tbl.kT + 1) * ((cB + 2) * (cB + 2)) := Nat.mul_le_mul_left _ h4
          _ = 3 * (tbl.kT + 1) * (cB + 2) * (cB + 2) := by ring
      exact h0.trans (Nat.le_mul_of_pos_right _ (by omega))
    have hcb : 4 * cB * P2 ≤ (tbl.kT + 1) * (cB + 2) * (cB + 2) * P2 := by
      have h0 : 4 * cB ≤ (cB + 2) * (cB + 2) := by
        have : (cB + 2) * (cB + 2) = cB * cB + 4 * cB + 4 := by ring
        omega
      have h1' : (cB + 2) * (cB + 2) ≤ (tbl.kT + 1) * (cB + 2) * (cB + 2) := by
        rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
      exact Nat.mul_le_mul_right P2 (h0.trans h1')
    have hst : tbl.numStates + tbl.rows.length ≤ (tbl.numStates + tbl.rows.length) * P2 :=
      Nat.le_mul_of_pos_right _ (by omega)
    set X := (tbl.kT + 1) * (cB + 2) * (cB + 2)
    have htkX : 12 * tbl.kT ≤ 3 * X * P2 := by
      have hXeq : 3 * X * P2 = 3 * (tbl.kT + 1) * (cB + 2) * (cB + 2) * P2 := by dsimp [X]; ring
      omega
    have hcp : cPredLen * P2 = 6 * X * P2 + (tbl.numStates + tbl.rows.length) * P2 + 40 * P2 := by
      dsimp only [cPredLen, X]; ring
    rw [hcp]; linarith
  have hEncPreds : ∃ c1, ∀ n,
      (encList encPredSym (mkSHATMDomain tbl n (Bfn n)).preds).length ≤
      c1 * (n + 1) ^ (4 * deg) := by
    refine ⟨cPredLen * (8 * cMaxId + 40), fun n => ?_⟩
    have h1 : 1 ≤ (n + 1) ^ (2 * deg) := Nat.one_le_pow _ _ (by omega)
    have hEach : ∀ p ∈ (mkSHATMDomain tbl n (Bfn n)).preds,
        (encPredSym p).length ≤ (4 * cMaxId + 18) * (n + 1) ^ (2 * deg) := by
      intro p hp
      have hbase := length_encPredSym_le p
      have hcm1 : 1 ≤ cMaxId := by dsimp only [cMaxId, cIdBase]; omega
      simp only [mkSHATMDomain_def, List.mem_cons, List.mem_append, List.mem_map] at hp
      rcases hp with (rfl | ⟨c, hc, rfl⟩) | ⟨r, hr, rfl⟩
      · simp only [atmGoalPred_def] at hbase ⊢; nlinarith
      · have hcm := hMaxId n c hc; simp only [conceptPred_def] at hbase ⊢; nlinarith
      · simp only [mkSHATMTBox_def, shRoles_def, shR_def, shT_def, List.mem_cons, List.not_mem_nil,
          or_false] at hr
        rcases hr with rfl | rfl <;> (simp only [rolePred_def] at hbase ⊢; nlinarith)
    have hL := length_encList_le encPredSym _ _ hEach
    have hPL := hPredLen n
    have hsq : (n + 1) ^ (2 * deg) * (n + 1) ^ (2 * deg) = (n + 1) ^ (4 * deg) := by
      rw [← Nat.pow_add]; ring_nf
    calc (encList encPredSym (mkSHATMDomain tbl n (Bfn n)).preds).length
        ≤ (cPredLen * (n + 1) ^ (2 * deg)) * (2 * ((4 * cMaxId + 18) * (n + 1) ^ (2 * deg)) + 1) :=
          hL.trans (Nat.mul_le_mul_right _ hPL)
      _ ≤ (cPredLen * (n + 1) ^ (2 * deg)) * ((8 * cMaxId + 40) * (n + 1) ^ (2 * deg)) :=
          Nat.mul_le_mul_left _ (by nlinarith)
      _ = (cPredLen * (8 * cMaxId + 40)) * ((n + 1) ^ (2 * deg) * (n + 1) ^ (2 * deg)) := by ring
      _ = (cPredLen * (8 * cMaxId + 40)) * (n + 1) ^ (4 * deg) := by rw [hsq]
  obtain ⟨c1, hc1⟩ := hEncPreds
  obtain ⟨c2, hc2⟩ := sh_encActs_poly tbl Bfn cB deg hD_le
  obtain ⟨c3, hc3⟩ := sh_encTBox_poly hval hNextQ Bfn cB deg cMaxId
    (by dsimp only [cMaxId, cIdBase]; omega) hPow1 hPowB hMaxId
  refine ⟨4 * c1 + 4 * c2 + 2 * c3 + 10, 4 * deg, fun n => ?_⟩
  have h1 : 1 ≤ (n + 1) ^ (4 * deg) := Nat.one_le_pow _ _ (by omega)
  have hlen : (encEKABDomain (mkSHATMDomain tbl n (Bfn n))).length =
      2 * (encList encPredSym (mkSHATMDomain tbl n (Bfn n)).preds).length + 1 +
      (2 * (encList encEKABAction (mkSHATMDomain tbl n (Bfn n)).actions).length + 1 +
        (encList encFOFormula (mkSHATMDomain tbl n (Bfn n)).tbox).length) := by
    change (encPair _ (encPair _ _) _).length = _
    rw [length_encPair, length_encPair]
  have hp1 := hc1 n; have hp2 := hc2 n; have hp3 := hc3 n
  nlinarith

/-! ### Theorem 6 ($\mathcal{SH}$ half) -/

/-- **Theorem 6 ($\mathcal{SH}$ half)**
(`no-compilation.tex`, `thm:sh-alci-no-polynomial-compilation`):
There is no polynomial compilation scheme from $\mathcal{SH}$ eKABs to PDDL with derived predicates
that preserves plan size polynomially (proved unconditionally via `TwoEXP ⊈ EXP/poly`). -/
theorem sh_no_poly_compilation :
    ¬ ∃ f : CompilationScheme SHDomains, f.IsPolynomial ∧ f.PreservesPlanSizePoly := by
  obtain ⟨L, hL_TwoEXP, hL_not⟩ := TwoEXP_not_subset_EXPPoly
  have hL_aexp : L ∈ AEXPSPACE encBits := TwoEXP_eq_AEXPSPACE (enc := encBits) ▸ hL_TwoEXP
  obtain ⟨k, kT, State, hfin, atm, c₁, c₂, hdec⟩ := mem_AEXPSPACE_iff.mp hL_aexp
  have : Fintype State := Fintype.ofFinite State
  let numStates := Fintype.card State
  let eS : State ≃ Fin numStates := Fintype.equivFin State
  let tbl := compileATM atm eS
  let Bfn (n : ℕ) : ℕ := n ^ k + c₁ + c₂ + 4
  have hB2 : ∀ n, 2 ≤ Bfn n := fun n => by dsimp only [Bfn]; omega
  let Δ (n : ℕ) : EKABDomain := mkSHATMDomain tbl n (Bfn n)
  have hΔ_poly := sh_domain_enc_poly (compileATM_valid atm eS) (compileATM_nextQ_le atm eS) k c₁ c₂
  exact no_poly_compilation_of_uniform_reduction constStepPDDL_mem_EXP hL_not Δ
    (fun n => ⟨mkSHATMTBox tbl n (Bfn n),
      mkSHATMTBox_wellFormed (compileATM_valid atm eS) (compileATM_nextQ_le atm eS), rfl⟩)
    hΔ_poly (fun _ => [0]) (ComputableInPolyTime.const [0])
    mkATMSROIQInit poly_mkATMSROIQInit
    (fun _ => (⟨atmGoalPred, []⟩ : GroundAtom))
    (ComputableInPolyTime.const (⟨atmGoalPred, []⟩ : GroundAtom))
    (fun w => mkSHATMTask_wellFormed atm eS w (hB2 w.length) (hdec.1 w).1
      (space_le_two_pow_depth k c₁ c₂ w.length))
    (fun w =>
      let ⟨_, ht⟩ := hdec.2 w
      ((hdec.1 w).2).trans
        (mkSHATMTask_plan_iff atm eS w (hB2 w.length) (hdec.1 w).1
          (space_le_two_pow_depth k c₁ c₂ w.length) ht).1)
    (fun w hw =>
      let ⟨_, ht⟩ := hdec.2 w
      (mkSHATMTask_plan_iff atm eS w (hB2 w.length) (hdec.1 w).1
        (space_le_two_pow_depth k c₁ c₂ w.length) ht).2 ((hdec.1 w).2.mp hw))

/-- **Theorem 6 (Full FO-Rule PDDL, $\mathcal{SH}$ half)**
(`preliminaries.tex:190`, `no-compilation.tex`, `thm:sh-alci-no-polynomial-compilation`):
There is no polynomial compilation scheme from $\mathcal{SH}$ eKABs to full FO-rule PDDL with
derived predicates (`CompilationSchemeFO`) that preserves plan size polynomially. -/
theorem sh_no_poly_compilation_fo :
    ¬ ∃ f : CompilationSchemeFO SHDomains, f.IsPolynomial ∧ f.PreservesPlanSizePoly := by
  obtain ⟨L, hL_TwoEXP, hL_not⟩ := TwoEXP_not_subset_EXPPoly
  have hL_aexp : L ∈ AEXPSPACE encBits := TwoEXP_eq_AEXPSPACE (enc := encBits) ▸ hL_TwoEXP
  obtain ⟨k, kT, State, hfin, atm, c₁, c₂, hdec⟩ := mem_AEXPSPACE_iff.mp hL_aexp
  have : Fintype State := Fintype.ofFinite State
  let numStates := Fintype.card State
  let eS : State ≃ Fin numStates := Fintype.equivFin State
  let tbl := compileATM atm eS
  let Bfn (n : ℕ) : ℕ := n ^ k + c₁ + c₂ + 4
  have hB2 : ∀ n, 2 ≤ Bfn n := fun n => by dsimp only [Bfn]; omega
  let Δ (n : ℕ) : EKABDomain := mkSHATMDomain tbl n (Bfn n)
  have hΔ_poly := sh_domain_enc_poly (compileATM_valid atm eS) (compileATM_nextQ_le atm eS) k c₁ c₂
  exact no_poly_compilation_of_uniform_reduction_fo constStepPDDLFO_mem_EXP hL_not Δ
    (fun n => ⟨mkSHATMTBox tbl n (Bfn n),
      mkSHATMTBox_wellFormed (compileATM_valid atm eS) (compileATM_nextQ_le atm eS), rfl⟩)
    hΔ_poly (fun _ => [0]) (ComputableInPolyTime.const [0])
    mkATMSROIQInit poly_mkATMSROIQInit
    (fun _ => (⟨atmGoalPred, []⟩ : GroundAtom))
    (ComputableInPolyTime.const (⟨atmGoalPred, []⟩ : GroundAtom))
    (fun w => mkSHATMTask_wellFormed atm eS w (hB2 w.length) (hdec.1 w).1
      (space_le_two_pow_depth k c₁ c₂ w.length))
    (fun w =>
      let ⟨_, ht⟩ := hdec.2 w
      ((hdec.1 w).2).trans
        (mkSHATMTask_plan_iff atm eS w (hB2 w.length) (hdec.1 w).1
          (space_le_two_pow_depth k c₁ c₂ w.length) ht).1)
    (fun w hw =>
      let ⟨_, ht⟩ := hdec.2 w
      (mkSHATMTask_plan_iff atm eS w (hB2 w.length) (hdec.1 w).1
        (space_le_two_pow_depth k c₁ c₂ w.length) ht).2 ((hdec.1 w).2.mp hw))

end Papers.arxiv_2203_09361
