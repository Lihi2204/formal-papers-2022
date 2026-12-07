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

public import Papers.arxiv_2203_09361.HornALCHOIQCompilationBase
public import Papers.arxiv_2203_09361.HornALCHOIQCompilationSize
public import Papers.arxiv_2203_09361.PDDLFONormSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial Compilation Schemes for Horn-ALCHOIQ eKABs (Theorem 2 Corollary)

This module proves that the trimmed generic compilation on `HornALCHOIQDomains` is polynomial
in bit-encoding length and preserves plan size exactly, both for stratified Datalog¬ PDDL
(`hornALCHOIQCompilationScheme`, `hornALCHOIQCompilation_isPolynomial`,
`hornALCHOIQCompilation_preservesPlanSizeExact`) and for full FO-rule PDDL
(`hornALCHOIQCompilationSchemeFO`, `hornALCHOIQCompilation_isPolynomialFO`,
`hornALCHOIQCompilation_preservesPlanSizeExactFO`).
-/

public section

namespace Papers.arxiv_2203_09361

open Turing.MultiTapeTM

private lemma encDatalogProgram_append_length (l₁ l₂ : DatalogProgram) :
    (encDatalogProgram (l₁ ++ l₂)).length =
      (encDatalogProgram l₁).length + (encDatalogProgram l₂).length :=
  encList_append_length encDatalogRule l₁ l₂

private lemma enc_nullary_pos_rule_length (h p : PredSym) :
    (encDatalogRule ⟨⟨h, []⟩, [⟨true, ⟨p, []⟩⟩]⟩).length =
      2 * (2 * (encPredSym h).length + 1) + 1 +
        (2 * (2 * 1 + 1 + (2 * (encPredSym p).length + 1)) + 1) := by
  have hnil_t : (encList encTerm []).length = 0 := by simp [encList_nil]
  have hnil_l : (encList encLiteral []).length = 0 := by simp [encList_nil]
  have hbool : (Turing.MultiTapeTM.encBool true).length = 1 := rfl
  have ha1 : (encAtom ⟨h, []⟩).length =
      2 * (encPredSym h).length + 1 + (encList encTerm []).length := by
    change (encPair encPredSym (encList encTerm) (h, [])).length = _; exact length_encPair _
  have ha2 : (encAtom ⟨p, []⟩).length =
      2 * (encPredSym p).length + 1 + (encList encTerm []).length := by
    change (encPair encPredSym (encList encTerm) (p, [])).length = _; exact length_encPair _
  have hl2 : (encLiteral ⟨true, ⟨p, []⟩⟩).length =
      2 * (Turing.MultiTapeTM.encBool true).length + 1 + (encAtom ⟨p, []⟩).length := by
    change (encPair Turing.MultiTapeTM.encBool encAtom _).length = _; exact length_encPair _
  have hl1 : (encList encLiteral [⟨true, ⟨p, []⟩⟩]).length =
      2 * (encLiteral ⟨true, ⟨p, []⟩⟩).length + 1 + (encList encLiteral []).length := by
    simp only [encList_cons, List.length_append, length_frame]
  have hr : (encDatalogRule ⟨⟨h, []⟩, [⟨true, ⟨p, []⟩⟩]⟩).length =
      2 * (encAtom ⟨h, []⟩).length + 1 + (encList encLiteral [⟨true, ⟨p, []⟩⟩]).length := by
    change (encPair encAtom (encList encLiteral) _).length = _; exact length_encPair _
  rw [hr, ha1, hl1, hl2, ha2, hnil_t, hnil_l, hbool]

private lemma encPDDLDomain_length (d : PDDLDomain) :
    (encPDDLDomain d).length =
      2 * (encList encPredSym d.basePreds).length + 1 +
      (2 * (encList encPredSym d.derPreds).length + 1 +
      (2 * (encList encPDDLAction d.actions).length + 1 +
      (2 * (encDatalogProgram d.rules).length + 1 +
      (2 * (encNat d.numStrata).length + 1 +
        (encList (encPair encPredSym encNat) d.strataTable).length)))) := by
  change (encPair (encList encPredSym)
    (encPair (encList encPredSym)
      (encPair (encList encPDDLAction)
        (encPair encDatalogProgram
          (encPair encNat (encList (encPair encPredSym encNat))))))
    (d.basePreds, (d.derPreds, (d.actions, (d.rules, (d.numStrata, d.strataTable)))))).length = _
  simp only [length_encPair]

private theorem hornALCHOIQ_compileDomainTrim_rules_poly (Δ : EKABDomain) (D : DomainRewriting Δ)
    (BΔ P_max : ℕ) (hBΔ1 : 1 ≤ BΔ) (hP1 : 1 ≤ P_max) (hBΔ_P : BΔ ≤ P_max)
    (hΔ_le : (encEKABDomain Δ).length ≤ BΔ)
    (hall_len : Δ.allUCQs.length ≤ 6 * BΔ)
    (hrewP_len : Δ.rewPreds.length ≤ 30 * BΔ)
    (hbot_P : (encDatalogProgram D.rwBot.prog).length ≤ P_max)
    (hucq_P : ∀ u (hu : u ∈ Δ.allUCQs), (encDatalogProgram (D.rwUCQ u hu).prog).length ≤ P_max)
    (hans_bot_P : (encPredSym D.rwBot.ansPred).length ≤ P_max)
    (hk_le : ∀ q fv, (encNat (ucqIndex Δ q fv)).length ≤ 6 * BΔ) :
    (encDatalogProgram (compileDomainTrim Δ D).rules).length ≤
      10 ^ 10 * BΔ ^ 2 * P_max ^ 3 := by
  have hP2_1 : 1 ≤ P_max ^ 2 := Nat.one_le_pow 2 P_max hP1
  have hP3_1 : 1 ≤ P_max ^ 3 := Nat.one_le_pow 3 P_max hP1
  have hP_le_P2 : P_max ≤ P_max ^ 2 := by nlinarith only [hP1]
  have hP2_le_P3 : P_max ^ 2 ≤ P_max ^ 3 := by nlinarith only [hP1, hP2_1]
  have hprog_bnd : ∀ (R : DatalogProgram) (k : ℕ),
      (encDatalogProgram R).length ≤ P_max → (encNat k).length ≤ 6 * BΔ →
      (encDatalogProgram (R.map (guardRule k))).length ≤ 1400 * P_max ^ 3 := by
    intro R k hRP hkB
    have hlen_R : R.length ≤ P_max := (len_le_encList encDatalogRule R).trans hRP
    have hmem : ∀ r ∈ R.map (guardRule k), (encDatalogRule r).length ≤ 680 * P_max ^ 2 := by
      intro gr hgr
      rw [List.mem_map] at hgr
      obtain ⟨r, hr, rfl⟩ := hgr
      have hrP : (encDatalogRule r).length ≤ P_max :=
        (enc_mem_le_encList encDatalogRule hr).trans hRP
      have hg := enc_vars_guardRule_le r k
      have hkP : (encNat k).length ≤ 6 * P_max := hkB.trans (Nat.mul_le_mul_left 6 hBΔ_P)
      have hk_r : (encNat k).length * (encDatalogRule r).length ≤ 6 * P_max ^ 2 := by
        calc (encNat k).length * (encDatalogRule r).length
            ≤ (6 * P_max) * P_max := Nat.mul_le_mul hkP hrP
          _ = 6 * P_max ^ 2 := by ring
      have hr2 : (encDatalogRule r).length ^ 2 ≤ P_max ^ 2 := Nat.pow_le_pow_left hrP 2
      nlinarith only [hg, hk_r, hr2, hrP, hP_le_P2, hP2_1]
    refine (encList_length_le encDatalogRule _ _ hmem).trans ?_
    rw [List.length_map]
    have hmul : R.length * (2 * (680 * P_max ^ 2) + 2) ≤ P_max * (1362 * P_max ^ 2) :=
      Nat.mul_le_mul hlen_R (by nlinarith only [hP2_1])
    nlinarith only [hmul, hP3_1]
  have hbot_dom_le : (encDatalogProgram (domRules 0 D.rwBot.prog.consts)).length ≤
      800 * P_max ^ 2 := by
    have hc1 : D.rwBot.prog.consts.card ≤ P_max := (card_consts_le_encProg _).trans hbot_P
    have hc2 : ∀ c ∈ D.rwBot.prog.consts, (encNat c).length ≤ P_max := fun c hc =>
      (encNat_const_le_encProg hc).trans hbot_P
    have hd := enc_domRules_le 0 D.rwBot.prog.consts 0 P_max P_max (by simp) hc1 hc2
    nlinarith only [hd, hP_le_P2, hP2_1]
  have hucq_dom_le : ∀ u (hu : u ∈ Δ.allUCQs),
      (encDatalogProgram (domRules (ucqIndex Δ u.1 u.2) (D.rwUCQ u hu).prog.consts)).length ≤
        800 * P_max ^ 2 := by
    intro u hu
    have hc1 : (D.rwUCQ u hu).prog.consts.card ≤ P_max :=
      (card_consts_le_encProg _).trans (hucq_P u hu)
    have hc2 : ∀ c ∈ (D.rwUCQ u hu).prog.consts, (encNat c).length ≤ P_max := fun c hc =>
      (encNat_const_le_encProg hc).trans (hucq_P u hu)
    have hd := enc_domRules_le (ucqIndex Δ u.1 u.2) (D.rwUCQ u hu).prog.consts (6 * BΔ) P_max
      P_max (hk_le u.1 u.2) hc1 hc2
    have hbp : P_max * (32 * (6 * BΔ) + 8 * P_max + 124) ≤ P_max * (200 * P_max + 124) :=
      Nat.mul_le_mul_left _ (by nlinarith only [hBΔ_P])
    have h192 : 32 * (6 * BΔ) ≤ 192 * P_max := by nlinarith only [hBΔ_P]
    nlinarith only [hd, hbp, h192, hP_le_P2, hP2_1]
  have hcopy_le : ∀ k, (encNat k).length ≤ 6 * BΔ →
      (encDatalogProgram (copyRulesTrim Δ k)).length ≤ 50000 * P_max ^ 2 := by
    intro k hkB
    have hc := enc_copyRulesTrim_le Δ k
    have hkP : (encNat k).length ≤ 6 * P_max := hkB.trans (Nat.mul_le_mul_left 6 hBΔ_P)
    have hrpP : Δ.rewPreds.length ≤ 30 * P_max := by nlinarith only [hrewP_len, hBΔ_P]
    have hΔP : (encEKABDomain Δ).length ≤ P_max := hΔ_le.trans hBΔ_P
    have hmul : Δ.rewPreds.length *
        (32 * (encNat k).length + 672 * (encEKABDomain Δ).length + 778) ≤
        (30 * P_max) * (864 * P_max + 778) :=
      Nat.mul_le_mul hrpP (by nlinarith only [hkP, hΔP])
    nlinarith only [hc, hmul, hP_le_P2, hP2_1]
  have hpbot_rule : (encDatalogRule
      ⟨⟨predPBot, []⟩, [⟨true, ⟨renameRewPred 0 D.rwBot.ansPred, []⟩⟩]⟩).length ≤
      120 * P_max := by
    have hren : (encPredSym (renameRewPred 0 D.rwBot.ansPred)).length ≤ 4 * P_max + 14 :=
      (encPredSym_renameRewPred_le 0 D.rwBot.ansPred).trans (by
        have : (encNat 0).length = 0 := rfl; omega)
    have hp0 : (encPredSym predPBot).length = 3 := by rw [encPredSym_length_eq]; decide
    have hlen := enc_nullary_pos_rule_length predPBot (renameRewPred 0 D.rwBot.ansPred)
    rw [hlen, hp0]
    omega
  have hrwBotProg : (encDatalogProgram
      (D.rwBot.prog.map (guardRule 0) ++ domRules 0 D.rwBot.prog.consts)).length ≤
      2200 * P_max ^ 3 := by
    have ha := encDatalogProgram_append_length
      (D.rwBot.prog.map (guardRule 0)) (domRules 0 D.rwBot.prog.consts)
    have hb := hprog_bnd D.rwBot.prog 0 hbot_P (by simp)
    nlinarith only [ha, hb, hbot_dom_le, hP2_le_P3]
  have hcopyBot : (encDatalogProgram (copyRulesTrim Δ 0)).length ≤ 50000 * P_max ^ 2 :=
    hcopy_le 0 (by simp)
  have hucq_each_prog : ∀ u (hu : u ∈ Δ.allUCQs),
      (encDatalogProgram
        (((D.rwUCQ u hu).prog.map (guardRule (ucqIndex Δ u.1 u.2)) ++
          domRules (ucqIndex Δ u.1 u.2) (D.rwUCQ u hu).prog.consts) ++
          copyRulesTrim Δ (ucqIndex Δ u.1 u.2))).length ≤ 53000 * P_max ^ 3 := by
    intro u hu
    set k := ucqIndex Δ u.1 u.2
    have ha1 := encDatalogProgram_append_length
      ((D.rwUCQ u hu).prog.map (guardRule k) ++ domRules k (D.rwUCQ u hu).prog.consts)
      (copyRulesTrim Δ k)
    have ha2 := encDatalogProgram_append_length
      ((D.rwUCQ u hu).prog.map (guardRule k)) (domRules k (D.rwUCQ u hu).prog.consts)
    have hb := hprog_bnd (D.rwUCQ u hu).prog k (hucq_P u hu) (hk_le u.1 u.2)
    have hc := hucq_dom_le u hu
    have hd := hcopy_le k (hk_le u.1 u.2)
    nlinarith only [ha1, ha2, hb, hc, hd, hP2_le_P3]
  have hucqProgs_le : (encDatalogProgram (Δ.allUCQs.attach.flatMap fun ⟨p, hp⟩ =>
      let k := ucqIndex Δ p.1 p.2
      ((D.rwUCQ p hp).prog.map (guardRule k) ++ domRules k (D.rwUCQ p hp).prog.consts) ++
        copyRulesTrim Δ k)).length ≤
      (6 * BΔ + 1) * (53000 * P_max ^ 3) := by
    have hfm : ∀ (l : List { x // x ∈ Δ.allUCQs }),
        (encDatalogProgram (l.flatMap fun ⟨p, hp⟩ =>
          let k := ucqIndex Δ p.1 p.2
          ((D.rwUCQ p hp).prog.map (guardRule k) ++ domRules k (D.rwUCQ p hp).prog.consts) ++
            copyRulesTrim Δ k)).length ≤ l.length * (53000 * P_max ^ 3) + 1 := by
      intro l
      induction l with
      | nil => simp [encDatalogProgram_def, encList_nil]
      | cons hd tl ih =>
        rw [List.flatMap_cons, encDatalogProgram_append_length]
        have hhd := hucq_each_prog hd.1 hd.2
        simp only [List.length_cons]
        nlinarith only [hhd, ih]
    have hmain := hfm Δ.allUCQs.attach
    rw [List.length_attach] at hmain
    have hmul : Δ.allUCQs.length * (53000 * P_max ^ 3) ≤ 6 * BΔ * (53000 * P_max ^ 3) :=
      Nat.mul_le_mul_right _ hall_len
    nlinarith only [hmain, hmul, hP3_1]
  have hr_def : (compileDomainTrim Δ D).rules =
      ((D.rwBot.prog.map (guardRule 0) ++ domRules 0 D.rwBot.prog.consts) ++
        copyRulesTrim Δ 0) ++
      (Δ.allUCQs.attach.flatMap fun ⟨p, hp⟩ =>
        let k := ucqIndex Δ p.1 p.2
        ((D.rwUCQ p hp).prog.map (guardRule k) ++ domRules k (D.rwUCQ p hp).prog.consts) ++
          copyRulesTrim Δ k) ++
      [⟨⟨predPBot, []⟩, [⟨true, ⟨renameRewPred 0 D.rwBot.ansPred, []⟩⟩]⟩] := rfl
  rw [hr_def]
  have ha1 := encDatalogProgram_append_length
    ((D.rwBot.prog.map (guardRule 0) ++ domRules 0 D.rwBot.prog.consts) ++ copyRulesTrim Δ 0 ++
      (Δ.allUCQs.attach.flatMap fun ⟨p, hp⟩ =>
        let k := ucqIndex Δ p.1 p.2
        ((D.rwUCQ p hp).prog.map (guardRule k) ++ domRules k (D.rwUCQ p hp).prog.consts) ++
          copyRulesTrim Δ k))
    [⟨⟨predPBot, []⟩, [⟨true, ⟨renameRewPred 0 D.rwBot.ansPred, []⟩⟩]⟩]
  have ha2 := encDatalogProgram_append_length
    ((D.rwBot.prog.map (guardRule 0) ++ domRules 0 D.rwBot.prog.consts) ++ copyRulesTrim Δ 0)
    (Δ.allUCQs.attach.flatMap fun ⟨p, hp⟩ =>
      let k := ucqIndex Δ p.1 p.2
      ((D.rwUCQ p hp).prog.map (guardRule k) ++ domRules k (D.rwUCQ p hp).prog.consts) ++
        copyRulesTrim Δ k)
  have ha3 := encDatalogProgram_append_length
    (D.rwBot.prog.map (guardRule 0) ++ domRules 0 D.rwBot.prog.consts) (copyRulesTrim Δ 0)
  have hsin : (encDatalogProgram
      [⟨⟨predPBot, []⟩, [⟨true, ⟨renameRewPred 0 D.rwBot.ansPred, []⟩⟩]⟩]).length ≤
      250 * P_max + 2 := by
    change (encList encDatalogRule
      [⟨⟨predPBot, []⟩, [⟨true, ⟨renameRewPred 0 D.rwBot.ansPred, []⟩⟩]⟩]).length ≤ _
    simp only [encList_cons, encList_nil, List.length_append, length_frame,
      List.length_nil]
    omega
  have hP1_le_P3 : P_max ≤ P_max ^ 3 := hP_le_P2.trans hP2_le_P3
  have hBΔ2_1 : 1 ≤ BΔ ^ 2 := Nat.one_le_pow 2 BΔ hBΔ1
  have hBΔ_le_BΔ2 : BΔ ≤ BΔ ^ 2 := by nlinarith only [hBΔ1]
  have hucq_b : (6 * BΔ + 1) * (53000 * P_max ^ 3) ≤ 371000 * BΔ ^ 2 * P_max ^ 3 := by
    have : 6 * BΔ + 1 ≤ 7 * BΔ ^ 2 := by nlinarith only [hBΔ1, hBΔ2_1, hBΔ_le_BΔ2]
    calc (6 * BΔ + 1) * (53000 * P_max ^ 3)
        ≤ (7 * BΔ ^ 2) * (53000 * P_max ^ 3) := Nat.mul_le_mul_right _ this
      _ = 371000 * BΔ ^ 2 * P_max ^ 3 := by ring
  have hbp3 : P_max ^ 3 ≤ BΔ ^ 2 * P_max ^ 3 := by nlinarith only [hBΔ2_1, hP3_1]
  have hbp_le : 2200 * P_max ^ 3 + 50000 * P_max ^ 2 + (6 * BΔ + 1) * (53000 * P_max ^ 3) +
      (250 * P_max + 2) ≤ 10 ^ 10 * BΔ ^ 2 * P_max ^ 3 := by
    nlinarith only [hucq_b, hbp3, hP1_le_P3, hP2_le_P3, hP3_1]
  rw [ha1, ha2, ha3]
  exact (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add hrwBotProg hcopyBot) hucqProgs_le) hsin).trans hbp_le

private theorem hornALCHOIQ_compileDomainTrim_poly (Δ : EKABDomain) (T : HornALCHOIQTBox)
    (hwf : T.WellFormed) (hT : Δ.tbox = T.toTBox)
    (hucq_sig : ∀ p ∈ Δ.allUCQs, p.1.OverTBox T)
    (hucq_free : ∀ p ∈ Δ.allUCQs, ∀ cq ∈ p.1, ∀ v,
      Term.var v ∈ cq.terms → v ∉ cq.exVars → v ∈ p.2) :
    let D := hornALCHOIQEKABDomainRewriting Δ T hwf hT hucq_sig hucq_free
    let BΔ := (encEKABDomain Δ).length + 1
    (encPDDLDomain (compileDomainTrim Δ D)).length + (encList encNat D.allConsts).length ≤
      10 ^ 467 * BΔ ^ 235 := by
  intro D BΔ
  have hBΔ1 : 1 ≤ BΔ := by omega
  have hpreds_le : (encList encPredSym Δ.preds).length ≤ BΔ := by
    change _ ≤ (encPair (encList encPredSym)
      (encPair (encList encEKABAction) (encList encFOFormula))
      (Δ.preds, (Δ.actions, Δ.tbox))).length + 1
    simp only [length_encPair]; omega
  have hacts_le : (encList encEKABAction Δ.actions).length ≤ BΔ := by
    change _ ≤ (encPair (encList encPredSym)
      (encPair (encList encEKABAction) (encList encFOFormula))
      (Δ.preds, (Δ.actions, Δ.tbox))).length + 1
    simp only [length_encPair]; omega
  have htbox_le : (encList encFOFormula Δ.tbox).length ≤ BΔ := by
    change _ ≤ (encPair (encList encPredSym)
      (encPair (encList encEKABAction) (encList encFOFormula))
      (Δ.preds, (Δ.actions, Δ.tbox))).length + 1
    simp only [length_encPair]; omega
  have hall_enc : (encList (encPair encUCQ (encList encNat)) Δ.allUCQs).length ≤ 6 * BΔ := by
    have := encEKABDomain_allUCQs_le Δ; omega
  have hall_len : Δ.allUCQs.length ≤ 6 * BΔ :=
    (len_le_encList _ Δ.allUCQs).trans hall_enc
  have hrewP_enc : (encList encPredSym Δ.rewPreds).length ≤ 30 * BΔ := by
    have hdom := encPredSym_domPred_le Δ
    rw [EKABDomain.rewPreds_def]
    simp only [encList_cons, List.length_append, length_frame]
    omega
  have hrewP_len : Δ.rewPreds.length ≤ 30 * BΔ :=
    (len_le_encList encPredSym Δ.rewPreds).trans hrewP_enc
  have hucq_each : ∀ u ∈ Δ.allUCQs,
      (encUCQ u.1).length + (encList encNat u.2).length ≤ 6 * BΔ := by
    intro u hu
    have h1 := enc_mem_le_encList (encPair encUCQ (encList encNat)) hu
    have h2 : (encPair encUCQ (encList encNat) u).length =
        2 * (encUCQ u.1).length + 1 + (encList encNat u.2).length := length_encPair _
    omega
  have hbot_S : (encList encFOFormula T.toTBox).length + (encUCQ botUCQ).length +
      (encList encNat []).length + (encList encPredSym Δ.rewPreds).length + 1 ≤ 62 * BΔ := by
    have hb : (encUCQ botUCQ).length ≤ 30 := by decide
    have hn : (encList encNat []).length = 0 := by simp [encList_nil]
    rw [← hT]; omega
  have hbot_prog : (encDatalogProgram D.rwBot.prog).length ≤ 10 ^ 71 * (62 * BΔ) ^ 45 := by
    have hp := hornALCHOIQProgFast_bitLength_poly T hwf botUCQ [] Δ.rewPreds
    dsimp only at hp
    rw [← hornALCHOIQProgFast_def] at hp
    rw [hornALCHOIQ_ekab_domainRewriting_rwBot_prog]
    exact hp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbot_S 45))
  have hucq_prog : ∀ u, ∀ hu : u ∈ Δ.allUCQs,
      (encDatalogProgram (D.rwUCQ u hu).prog).length ≤ 10 ^ 71 * (62 * BΔ) ^ 45 := by
    intro u hu
    have hp := hornALCHOIQProgFast_bitLength_poly T hwf u.1 u.2 Δ.rewPreds
    have hS : (encList encFOFormula T.toTBox).length + (encUCQ u.1).length +
        (encList encNat u.2).length + (encList encPredSym Δ.rewPreds).length + 1 ≤ 62 * BΔ := by
      have := hucq_each u hu; rw [← hT]; omega
    dsimp only at hp
    rw [← hornALCHOIQProgFast_def] at hp
    rw [hornALCHOIQ_ekab_domainRewriting_rwUCQ_prog]
    exact hp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS 45))
  set P_max := 10 ^ 152 * BΔ ^ 45
  have hP1 : 1 ≤ P_max :=
    Nat.mul_le_mul (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow 45 BΔ hBΔ1)
  have h500B_P : 500 * BΔ + 300 ≤ P_max := by
    have h800 : 500 * BΔ + 300 ≤ 800 * BΔ := by omega
    have h10 : 800 ≤ 10 ^ 152 :=
      (by decide : 800 ≤ 10 ^ 3).trans (Nat.pow_le_pow_right (by decide) (by decide))
    exact h800.trans (Nat.mul_le_mul h10 (Nat.le_self_pow (by decide) BΔ))
  have h62_45 : 10 ^ 71 * 62 ^ 45 ≤ 10 ^ 152 := by
    have h62_5 : 62 ^ 5 ≤ 10 ^ 9 := by decide
    have h62_45' : 62 ^ 45 ≤ (10 ^ 9) ^ 9 := by
      calc 62 ^ 45 = (62 ^ 5) ^ 9 := by rw [← pow_mul]
        _ ≤ (10 ^ 9) ^ 9 := Nat.pow_le_pow_left h62_5 9
    have h10_81 : (10 ^ 9) ^ 9 = 10 ^ 81 := by rw [← pow_mul]
    have h10_152 : 10 ^ 71 * 10 ^ 81 = 10 ^ 152 := by rw [← pow_add]
    exact (Nat.mul_le_mul_left _ (h62_45'.trans_eq h10_81)).trans_eq h10_152
  have hbot_P : (encDatalogProgram D.rwBot.prog).length ≤ P_max := by
    have hpow : (62 * BΔ) ^ 45 = 62 ^ 45 * BΔ ^ 45 := mul_pow 62 BΔ 45
    calc (encDatalogProgram D.rwBot.prog).length
        ≤ 10 ^ 71 * (62 * BΔ) ^ 45 := hbot_prog
      _ = (10 ^ 71 * 62 ^ 45) * BΔ ^ 45 := by rw [hpow, ← mul_assoc]
      _ ≤ 10 ^ 152 * BΔ ^ 45 := Nat.mul_le_mul_right _ h62_45
  have hucq_P : ∀ u (hu : u ∈ Δ.allUCQs),
      (encDatalogProgram (D.rwUCQ u hu).prog).length ≤ P_max := by
    intro u hu
    have hpow : (62 * BΔ) ^ 45 = 62 ^ 45 * BΔ ^ 45 := mul_pow 62 BΔ 45
    calc (encDatalogProgram (D.rwUCQ u hu).prog).length
        ≤ 10 ^ 71 * (62 * BΔ) ^ 45 := hucq_prog u hu
      _ = (10 ^ 71 * 62 ^ 45) * BΔ ^ 45 := by rw [hpow, ← mul_assoc]
      _ ≤ 10 ^ 152 * BΔ ^ 45 := Nat.mul_le_mul_right _ h62_45
  have hBΔ_P : BΔ ≤ P_max := by omega
  have hans_mem_prog : ∀ (T0 : HornALCHOIQTBox) (hw0 : T0.WellFormed) (uq0 : UCQ)
      (fv0 : List ℕ) (hqS0 : uq0.OverTBox T0)
      (hqF0 : ∀ cq ∈ uq0, ∀ v, Term.var v ∈ cq.terms → v ∉ cq.exVars → v ∈ fv0),
      (hornALCHOIQRewritingFast T0 hw0 uq0 fv0 Δ.rewPreds hqS0 hqF0).ansPred ∈
      (hornALCHOIQRewritingFast T0 hw0 uq0 fv0 Δ.rewPreds hqS0 hqF0).prog.preds := by
    intro T0 hw0 uq0 fv0 hqS0 hqF0
    let T' := T0.pruneForUCQs [uq0]
    let f' := rewFreshId T' Δ.rewPreds
    let r0 : DatalogRule :=
      ⟨⟨pAns f' fv0.length, fv0.map Term.var⟩,
       posLit (pBot f') [] ::
         fv0.map fun v =>
           posLit (pNamed f' T'.concepts.length) (indVec (.var v) T'.concepts.length)⟩
    have hr0 : r0 ∈ (hornALCHOIQRewritingFast T0 hw0 uq0 fv0 Δ.rewPreds hqS0 hqF0).prog := by
      rw [hornALCHOIQRewritingFast_prog, hornALCHOIQProgFast_def]
      simp only [hornALCHOIQProg_def, List.mem_append]
      left; right
      rw [rewFreshId_sigMax]
      exact List.mem_cons_self
    rw [hornALCHOIQRewritingFast_ansPred]
    exact pred_mem_prog_preds_of_head hr0
  have hans_bot_P : (encPredSym D.rwBot.ansPred).length ≤ P_max := by
    have hbp := hbot_P
    rw [hornALCHOIQ_ekab_domainRewriting_rwBot_ansPred]
    rw [hornALCHOIQ_ekab_domainRewriting_rwBot_prog] at hbp
    have hbot_sig : botUCQ.OverTBox T := fun cq hcq a ha => by
      simp only [botUCQ_def, List.mem_singleton] at hcq; subst hcq
      simp only [List.mem_singleton] at ha; subst ha; trivial
    have hbot_free : ∀ cq ∈ botUCQ, ∀ v, Term.var v ∈ cq.terms →
        v ∉ cq.exVars → v ∈ ([] : List ℕ) :=
      fun cq hcq v hv hnex => by
        simp only [botUCQ_def, List.mem_singleton] at hcq; subst hcq
        simp only [CQ.terms_def, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_dedup, List.mem_singleton, Term.var.injEq] at hv
        exact absurd (by simp [hv]) hnex
    have hans := hans_mem_prog T hwf botUCQ [] hbot_sig hbot_free
    rw [hornALCHOIQRewritingFast_ansPred T hwf botUCQ [] Δ.rewPreds hbot_sig hbot_free,
      hornALCHOIQRewritingFast_prog T hwf botUCQ [] Δ.rewPreds hbot_sig hbot_free] at hans
    simp only [List.length_nil] at hans
    exact (encPred_mem_preds_le_encProg hans).trans hbp
  have hans_ucq_P : ∀ u (hu : u ∈ Δ.allUCQs),
      (encPredSym (D.rwUCQ u hu).ansPred).length ≤ P_max := fun u hu => by
    have hup := hucq_P u hu
    rw [hornALCHOIQ_ekab_domainRewriting_rwUCQ_ansPred]
    rw [hornALCHOIQ_ekab_domainRewriting_rwUCQ_prog] at hup
    have hans := hans_mem_prog T hwf u.1 u.2 (hucq_sig u hu) (hucq_free u hu)
    rw [hornALCHOIQRewritingFast_ansPred, hornALCHOIQRewritingFast_prog] at hans
    exact (encPred_mem_preds_le_encProg hans).trans hup
  suffices hsum_gen : ∀ (P_max : ℕ), 1 ≤ P_max → 500 * BΔ + 300 ≤ P_max → BΔ ≤ P_max →
      (encDatalogProgram D.rwBot.prog).length ≤ P_max →
      (∀ u (hu : u ∈ Δ.allUCQs), (encDatalogProgram (D.rwUCQ u hu).prog).length ≤ P_max) →
      (encPredSym D.rwBot.ansPred).length ≤ P_max →
      (∀ u (hu : u ∈ Δ.allUCQs), (encPredSym (D.rwUCQ u hu).ansPred).length ≤ P_max) →
      (encPDDLDomain (compileDomainTrim Δ D)).length + (encList encNat D.allConsts).length ≤
        10 ^ 11 * BΔ ^ 3 * P_max ^ 3 by
    have hsum_P3 := hsum_gen P_max hP1 h500B_P hBΔ_P hbot_P hucq_P hans_bot_P hans_ucq_P
    have hpow_total : BΔ ^ 3 * P_max ^ 3 ≤ (10 ^ 152) ^ 3 * BΔ ^ 235 := by
      have hp3 : P_max ^ 3 = (10 ^ 152) ^ 3 * BΔ ^ 135 := by
        dsimp only [P_max]; rw [mul_pow, ← pow_mul, ← pow_mul]
      rw [hp3]
      have hpow_b : BΔ ^ 3 * BΔ ^ 135 ≤ BΔ ^ 235 := by
        rw [← pow_add]
        exact pow_le_pow_right₀ hBΔ1 (by decide)
      calc BΔ ^ 3 * ((10 ^ 152) ^ 3 * BΔ ^ 135)
          = (10 ^ 152) ^ 3 * (BΔ ^ 3 * BΔ ^ 135) := by rw [mul_left_comm]
        _ ≤ (10 ^ 152) ^ 3 * BΔ ^ 235 := Nat.mul_le_mul_left _ hpow_b
    have hconst : 10 ^ 11 * (10 ^ 152) ^ 3 ≤ 10 ^ 467 := by
      rw [← pow_mul, ← pow_add]
    calc (encPDDLDomain (compileDomainTrim Δ D)).length + (encList encNat D.allConsts).length
        ≤ 10 ^ 11 * (BΔ ^ 3 * P_max ^ 3) := by rw [← mul_assoc]; exact hsum_P3
      _ ≤ 10 ^ 11 * ((10 ^ 152) ^ 3 * BΔ ^ 235) := Nat.mul_le_mul_left _ hpow_total
      _ = (10 ^ 11 * (10 ^ 152) ^ 3) * BΔ ^ 235 := by rw [← mul_assoc]
      _ ≤ 10 ^ 467 * BΔ ^ 235 := Nat.mul_le_mul_right _ hconst
  clear P_max hP1 h500B_P hBΔ_P hbot_P hucq_P hans_bot_P hans_ucq_P
    hbot_S hbot_prog hucq_prog h62_45
  intro P_max hP1 h500B_P hBΔ_P hbot_P hucq_P hans_bot_P hans_ucq_P
  have hk_le : ∀ q fv, (encNat (ucqIndex Δ q fv)).length ≤ 6 * BΔ := by
    intro q fv
    have hzip_le : ∀ (m : List (UCQ × List ℕ)) (b k : ℕ) (z : UCQ × List ℕ),
        (k, z) ∈ (m.zipIdx b).map (fun ⟨p, t⟩ => (t, p)) → k + 1 ≤ b + m.length := by
      intro m; induction m with
      | nil => intro _ _ _ hm; cases hm
      | cons a t ihm =>
        intro b k z hm
        simp only [List.zipIdx_cons, List.map_cons, List.mem_cons, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, _⟩ | hm'
        · simp
        · have := ihm (b + 1) k z hm'; simp; omega
    have hidx_le : ucqIndex Δ q fv ≤ Δ.allUCQs.length := by
      rw [ucqIndex_def]
      cases hf : (indexedUCQs Δ).find? (fun entry => entry.2 == (q, fv)) with
      | none => simp
      | some e =>
        have hmem := List.mem_of_find?_eq_some hf
        have h := hzip_le Δ.allUCQs 1 e.1 e.2 hmem
        dsimp only
        omega
    exact (encNat_le_self _).trans (hidx_le.trans hall_len)
  have hansOf_P : ∀ u ∈ Δ.allUCQs, (encPredSym (ansPredOf D u.1 u.2)).length ≤ 10 * P_max := by
    intro ⟨q, fv⟩ hu
    dsimp only [ansPredOf_def]
    simp only [hu, ↓reduceDIte]
    have h1 := encPredSym_renameRewPred_le (ucqIndex Δ q fv) (D.rwUCQ (q, fv) hu).ansPred
    have h2 := hk_le q fv
    have h3 := hans_ucq_P (q, fv) hu
    omega
  -- 1. allConsts length bound
  have hallConsts_le : (encList encNat D.allConsts).length ≤ 50 * BΔ * P_max ^ 2 := by
    have hcb_card : D.rwBot.prog.consts.toList.length ≤ P_max := by
      rw [Finset.length_toList]; exact (card_consts_le_encProg _).trans hbot_P
    have hcu_card : ∀ u (hu : u ∈ Δ.allUCQs),
        (D.rwUCQ u hu).prog.consts.toList.length ≤ P_max := by
      intro u hu; rw [Finset.length_toList]; exact (card_consts_le_encProg _).trans (hucq_P u hu)
    have hlen_ac : D.allConsts.length ≤ (6 * BΔ + 1) * P_max := by
      rw [DomainRewriting.allConsts_def, List.length_append]
      have hfm : (Δ.allUCQs.attach.flatMap fun ⟨p, hp⟩ =>
          (D.rwUCQ p hp).prog.consts.toList).length ≤ Δ.allUCQs.length * P_max := by
        rw [List.length_flatMap]
        have hsum : ∀ (l : List { x // x ∈ Δ.allUCQs }),
            (l.map fun x => (D.rwUCQ x.1 x.2).prog.consts.toList.length).sum ≤
              l.length * P_max := by
          intro l
          induction l with
          | nil => simp
          | cons hd tl ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            nlinarith [hcu_card hd.1 hd.2]
        have h1 := hsum Δ.allUCQs.attach
        rw [List.length_attach] at h1
        exact h1
      nlinarith
    have hmem_ac : ∀ c ∈ D.allConsts, (encNat c).length ≤ P_max := by
      intro c hc
      simp only [DomainRewriting.allConsts_def, List.mem_append, List.mem_flatMap, List.mem_attach,
        true_and, Subtype.exists] at hc
      rcases hc with h | ⟨u, hu, hcu⟩
      · exact (encNat_const_le_encProg (Finset.mem_toList.mp h)).trans hbot_P
      · exact (encNat_const_le_encProg (Finset.mem_toList.mp hcu)).trans (hucq_P u hu)
    have henc := encList_length_le encNat D.allConsts P_max hmem_ac
    nlinarith
  -- 2. basePreds & derPreds & strataTable
  have hbase_le : (encList encPredSym (compileDomainTrim Δ D).basePreds).length ≤
      100 * BΔ ^ 2 := by
    have hbase_eq : (compileDomainTrim Δ D).basePreds =
        predS :: predOrig :: Δ.preds.map shiftBase := rfl
    rw [hbase_eq]
    have hpS : (encPredSym predS).length = 1 := by rw [encPredSym_length_eq]; decide
    have hpO : (encPredSym predOrig).length = 6 := by rw [encPredSym_length_eq]; decide
    have hmap : (encList encPredSym (Δ.preds.map shiftBase)).length ≤
        Δ.preds.length * (2 * (2 * BΔ + 7) + 2) + 1 := by
      apply (encList_length_le encPredSym _ (2 * BΔ + 7) fun q hq => by
        rw [List.mem_map] at hq; obtain ⟨p, hp, rfl⟩ := hq
        exact (encPredSym_shiftBase_le p).trans
          (by have := enc_mem_le_encList encPredSym hp; omega)).trans
      rw [List.length_map]
    have hpl : Δ.preds.length ≤ BΔ := (len_le_encList encPredSym Δ.preds).trans hpreds_le
    simp only [encList_cons, List.length_append, length_frame]
    nlinarith
  have hpred_mem_rewP : ∀ p ∈ Δ.rewPreds, (encPredSym p).length ≤ 30 * BΔ := fun p hp => by
    simp only [EKABDomain.rewPreds_def, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact (encPredSym_domPred_le Δ).trans (by omega)
    · exact (enc_mem_le_encList encPredSym hp).trans (by omega)
  have hder_table :
      (encList encPredSym (compileDomainTrim Δ D).derPreds).length ≤ 500 * BΔ * P_max ^ 2 ∧
      (encList (encPair encPredSym encNat) (compileDomainTrim Δ D).strataTable).length ≤
        1200 * BΔ * P_max ^ 2 := by
    have hcl_bot : ∀ p, (encNat (clampedStratum D.rwBot p)).length ≤ 3 := fun p => by
      have hle : clampedStratum D.rwBot p ≤ 5 := clampedStratum_le _ _
      exact (encNat_le_of_le hle).trans (by decide)
    have hcl_ucq : ∀ u (hu : u ∈ Δ.allUCQs) p,
        (encNat (clampedStratum (D.rwUCQ u hu) p)).length ≤ 3 := fun u hu p => by
      have hle : clampedStratum (D.rwUCQ u hu) p ≤ 5 := clampedStratum_le _ _
      exact (encNat_le_of_le hle).trans (by decide)
    have hmaxS : maxRewStrata D = 6 := by
      rw [maxRewStrata_def]
      have hbot5 : D.rwBot.strat.numStrata = 5 := rfl
      have hucq5 : ∀ (u : { x // x ∈ Δ.allUCQs }), (D.rwUCQ u.1 u.2).strat.numStrata = 5 :=
        fun _ => rfl
      rw [hbot5]
      induction Δ.allUCQs.attach with
      | nil => rfl
      | cons hd tl ih =>
        simp only [List.foldr_cons, hucq5 hd, ih, max_self]
    have hbotList_len : (D.rwBot.ansPred :: (D.rwBot.prog.preds.toList ++ Δ.rewPreds)).length ≤
        3 * P_max := by
      simp only [List.length_cons, List.length_append, Finset.length_toList]
      have h1 := (card_preds_le_encProg D.rwBot.prog).trans hbot_P
      omega
    have hbot_each : ∀ p ∈ D.rwBot.ansPred :: (D.rwBot.prog.preds.toList ++ Δ.rewPreds),
        (encPredSym (renameRewPred 0 p)).length ≤ 5 * P_max := by
      intro p hp
      have hp_sz : (encPredSym p).length ≤ P_max := by
        simp only [List.mem_cons, List.mem_append, Finset.mem_toList] at hp
        rcases hp with rfl | h1 | h2
        · exact hans_bot_P
        · exact (encPred_mem_preds_le_encProg h1).trans hbot_P
        · exact (hpred_mem_rewP p h2).trans (by have := h500B_P; omega)
      have hren := encPredSym_renameRewPred_le 0 p
      have h0 : (encNat 0).length = 0 := rfl
      omega
    have hucqList_len : ∀ u (hu : u ∈ Δ.allUCQs),
        ((D.rwUCQ u hu).ansPred :: ((D.rwUCQ u hu).prog.preds.toList ++ Δ.rewPreds)).length ≤
          3 * P_max := by
      intro u hu
      simp only [List.length_cons, List.length_append, Finset.length_toList]
      have h1 := (card_preds_le_encProg (D.rwUCQ u hu).prog).trans (hucq_P u hu)
      omega
    have hucq_each : ∀ u (hu : u ∈ Δ.allUCQs),
        ∀ p ∈ (D.rwUCQ u hu).ansPred :: ((D.rwUCQ u hu).prog.preds.toList ++ Δ.rewPreds),
        (encPredSym (renameRewPred (ucqIndex Δ u.1 u.2) p)).length ≤ 5 * P_max := by
      intro u hu p hp
      have hp_sz : (encPredSym p).length ≤ P_max := by
        simp only [List.mem_cons, List.mem_append, Finset.mem_toList] at hp
        rcases hp with rfl | h1 | h2
        · exact hans_ucq_P u hu
        · exact (encPred_mem_preds_le_encProg h1).trans (hucq_P u hu)
        · exact (hpred_mem_rewP p h2).trans (by have := h500B_P; omega)
      have hren := encPredSym_renameRewPred_le (ucqIndex Δ u.1 u.2) p
      have hk := hk_le u.1 u.2
      omega
    have hder_eq : (compileDomainTrim Δ D).derPreds = (compileDomain Δ D).derPreds := rfl
    have htab_eq : (compileDomainTrim Δ D).strataTable = (compileDomain Δ D).strataTable := rfl
    have hder_len : (compileDomainTrim Δ D).derPreds.length ≤
        (6 * BΔ + 1) * (3 * P_max + 2) + 1 := by
      rw [hder_eq, compileDomain_def]
      dsimp only
      rw [List.length_cons, List.length_append, List.length_cons, List.length_map,
        List.length_flatMap]
      have hsum : ∀ (l : List { x // x ∈ Δ.allUCQs }),
          (l.map fun x => (rwDomPred (ucqIndex Δ x.1.1 x.1.2) ::
            ((D.rwUCQ x.1 x.2).ansPred ::
              ((D.rwUCQ x.1 x.2).prog.preds.toList ++ Δ.rewPreds)).map
              (renameRewPred (ucqIndex Δ x.1.1 x.1.2))).length).sum ≤
          l.length * (3 * P_max + 1) := by
        intro l; induction l with
        | nil => simp
        | cons hd tl ih =>
          rw [List.map_cons, List.sum_cons, show (hd :: tl).length = tl.length + 1 from rfl,
            Nat.succ_mul]
          have hhd : (rwDomPred (ucqIndex Δ hd.1.1 hd.1.2) ::
              ((D.rwUCQ hd.1 hd.2).ansPred ::
                ((D.rwUCQ hd.1 hd.2).prog.preds.toList ++ Δ.rewPreds)).map
                (renameRewPred (ucqIndex Δ hd.1.1 hd.1.2))).length ≤ 3 * P_max + 1 := by
            have := hucqList_len hd.1 hd.2
            simp only [List.length_cons, List.length_map] at this ⊢
            omega
          omega
      have hs := hsum Δ.allUCQs.attach
      rw [List.length_attach] at hs
      have hbot : (D.rwBot.ansPred :: (D.rwBot.prog.preds.toList ++ Δ.rewPreds)).length ≤
          3 * P_max := hbotList_len
      nlinarith only [hs, hall_len, hbot, hBΔ1, hP1]
    have hder_mem : ∀ q ∈ (compileDomainTrim Δ D).derPreds,
        (encPredSym q).length ≤ 5 * P_max := by
      intro q hq
      rw [hder_eq, compileDomain_def] at hq
      dsimp only at hq
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_attach,
        true_and, Subtype.exists] at hq
      rcases hq with rfl | (rfl | ⟨p, hp, rfl⟩) | ⟨u, hu, rfl | ⟨p, hp, rfl⟩⟩
      · have hp1 : (encPredSym predPBot).length = 3 := by rw [encPredSym_length_eq]; decide
        omega
      · have hr0 := encPredSym_rwDomPred_le 0
        have hn0 : (encNat 0).length = 0 := rfl
        omega
      · exact hbot_each p
          (by simp only [List.mem_cons, List.mem_append, Finset.mem_toList] at hp ⊢; exact hp)
      · have hr0 := encPredSym_rwDomPred_le (ucqIndex Δ u.1 u.2)
        have hk := hk_le u.1 u.2
        omega
      · exact hucq_each u hu p
          (by simp only [List.mem_cons, List.mem_append, Finset.mem_toList] at hp ⊢; exact hp)
    have htab_len : (compileDomainTrim Δ D).strataTable.length =
        (compileDomainTrim Δ D).derPreds.length := by
      rw [hder_eq, htab_eq, compileDomain_def]
      dsimp only
      simp only [List.length_cons, List.length_append, List.length_map, List.length_flatMap]
    have htab_mem : ∀ e ∈ (compileDomainTrim Δ D).strataTable,
        (encPair encPredSym encNat e).length ≤ 10 * P_max + 10 := by
      intro e he
      rw [htab_eq, compileDomain_def] at he
      dsimp only at he
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_attach,
        true_and, Subtype.exists] at he
      rw [length_encPair]
      rcases he with rfl | (rfl | ⟨p, hp, rfl⟩) | ⟨u, hu, rfl | ⟨p, hp, rfl⟩⟩
      · have hp1 : (encPredSym predPBot).length = 3 := by rw [encPredSym_length_eq]; decide
        have hn : (encNat (maxRewStrata D)).length ≤ 3 := by rw [hmaxS]; decide
        dsimp only; omega
      · have hr0 := encPredSym_rwDomPred_le 0
        have hn0 : (encNat 0).length = 0 := rfl
        dsimp only; omega
      · have h1 := hbot_each p
          (by simp only [List.mem_cons, List.mem_append, Finset.mem_toList] at hp ⊢; exact hp)
        have h2 := hcl_bot p
        dsimp only; omega
      · have hr0 := encPredSym_rwDomPred_le (ucqIndex Δ u.1 u.2)
        have hk := hk_le u.1 u.2
        have hn0 : (encNat 0).length = 0 := rfl
        dsimp only; omega
      · have h1 := hucq_each u hu p
          (by simp only [List.mem_cons, List.mem_append, Finset.mem_toList] at hp ⊢; exact hp)
        have h2 := hcl_ucq u hu p
        dsimp only; omega
    have he_der := encList_length_le encPredSym _ (5 * P_max) hder_mem
    have he_tab := encList_length_le (encPair encPredSym encNat) _ (10 * P_max + 10) htab_mem
    have hder_len2 : (compileDomainTrim Δ D).derPreds.length ≤ 36 * BΔ * P_max := by
      nlinarith only [hder_len, hBΔ1, hP1]
    have hbp2 : 1 ≤ BΔ * P_max ^ 2 := Nat.mul_le_mul hBΔ1 (Nat.one_le_pow 2 P_max hP1)
    refine ⟨he_der.trans ?_, he_tab.trans ?_⟩
    · calc (compileDomainTrim Δ D).derPreds.length * (2 * (5 * P_max) + 2) + 1
          ≤ (36 * BΔ * P_max) * (12 * P_max) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul hder_len2 (by omega)) 1
        _ = 432 * (BΔ * P_max ^ 2) + 1 := by ring
        _ ≤ 500 * BΔ * P_max ^ 2 := by nlinarith only [hbp2]
    · have h22 : 2 * (10 * P_max + 10) + 2 ≤ 22 * P_max := by omega
      calc (compileDomainTrim Δ D).strataTable.length * (2 * (10 * P_max + 10) + 2) + 1
          ≤ (36 * BΔ * P_max) * (22 * P_max) + 1 := by
            rw [htab_len]
            exact Nat.add_le_add_right (Nat.mul_le_mul hder_len2 h22) 1
        _ = 792 * (BΔ * P_max ^ 2) + 1 := by ring
        _ ≤ 1200 * BΔ * P_max ^ 2 := by nlinarith only [hbp2]
  -- 3. actions
  have hacts_compiled : (encList encPDDLAction (compileDomainTrim Δ D).actions).length ≤
      50000 * P_max * BΔ ^ 3 := by
    have hact_eq : (compileDomainTrim Δ D).actions =
        initAction :: Δ.actions.map (compileAction (ansPredOf D)) := rfl
    rw [hact_eq]
    have hinit_le : (encPDDLAction initAction).length ≤ 100 := by decide
    have hmap_len : (encList encPDDLAction (Δ.actions.map (compileAction (ansPredOf D)))).length ≤
        Δ.actions.length * (2 * (400 * (10 * P_max) * BΔ ^ 2) + 2) + 1 := by
      apply (encList_length_le encPDDLAction _ (400 * (10 * P_max) * BΔ ^ 2) fun act hact => by
        rw [List.mem_map] at hact
        obtain ⟨a, ha, rfl⟩ := hact
        have hucq_a_pre :
            ∀ u ∈ a.pre.ucqs, (encPredSym (ansPredOf D u.1 u.2)).length ≤ 10 * P_max :=
          fun u hu => hansOf_P u (List.mem_flatMap.mpr ⟨a, ha, List.mem_append_left _ hu⟩)
        have hucq_a_eff : ∀ e ∈ a.effs, ∀ u ∈ e.cond.ucqs,
            (encPredSym (ansPredOf D u.1 u.2)).length ≤ 10 * P_max :=
          fun e he u hu => hansOf_P u (List.mem_flatMap.mpr ⟨a, ha,
            List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, hu⟩)⟩)
        have hm := (enc_mem_le_encList encEKABAction ha).trans (by omega :
          (encList encEKABAction Δ.actions).length ≤ BΔ)
        exact (enc_compileAction_le (ansPredOf D) (10 * P_max) (by omega) a hucq_a_pre
          hucq_a_eff).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 2))).trans
      rw [List.length_map]
    have hlen_a : Δ.actions.length ≤ BΔ :=
      (len_le_encList encEKABAction Δ.actions).trans hacts_le
    simp only [encList_cons, List.length_append, length_frame]
    have hBΔ2 : 1 ≤ BΔ ^ 2 := Nat.one_le_pow 2 BΔ hBΔ1
    have hpb2 : 1 ≤ P_max * BΔ ^ 2 := Nat.mul_le_mul hP1 hBΔ2
    have hmul : Δ.actions.length * (2 * (400 * (10 * P_max) * BΔ ^ 2) + 2) ≤
        BΔ * (8002 * (P_max * BΔ ^ 2)) :=
      Nat.mul_le_mul hlen_a (by nlinarith only [hpb2])
    have hpb3 : BΔ ≤ P_max * BΔ ^ 3 := by
      calc BΔ = 1 * BΔ := (one_mul BΔ).symm
        _ ≤ (P_max * BΔ ^ 2) * BΔ := Nat.mul_le_mul_right BΔ hpb2
        _ = P_max * BΔ ^ 3 := by ring
    nlinarith only [hinit_le, hmap_len, hmul, hpb3, hpb2, hBΔ1, hP1]
  -- 4. rules
  have hP2_1 : 1 ≤ P_max ^ 2 := Nat.one_le_pow 2 P_max hP1
  have hP3_1 : 1 ≤ P_max ^ 3 := Nat.one_le_pow 3 P_max hP1
  have hP_le_P2 : P_max ≤ P_max ^ 2 := by nlinarith only [hP1]
  have hP2_le_P3 : P_max ^ 2 ≤ P_max ^ 3 := by nlinarith only [hP1, hP2_1]
  have hrules_le : (encDatalogProgram (compileDomainTrim Δ D).rules).length ≤
      10 ^ 10 * BΔ ^ 2 * P_max ^ 3 :=
    hornALCHOIQ_compileDomainTrim_rules_poly Δ D BΔ P_max hBΔ1 hP1 hBΔ_P (by omega)
      hall_len hrewP_len hbot_P hucq_P hans_bot_P hk_le
  -- 5. Combine all fields of PDDLDomain and D.allConsts
  have hdom_len := encPDDLDomain_length (compileDomainTrim Δ D)
  have hnum_len : (encNat (compileDomainTrim Δ D).numStrata).length ≤ 3 := by
    have hns : (compileDomainTrim Δ D).numStrata = 7 := by
      have hmax6 : maxRewStrata D = 6 := by
        rw [maxRewStrata_def]
        have hbot5 : D.rwBot.strat.numStrata = 5 := rfl
        have hucq5 : ∀ (u : { x // x ∈ Δ.allUCQs }), (D.rwUCQ u.1 u.2).strat.numStrata = 5 :=
          fun _ => rfl
        rw [hbot5]
        induction Δ.allUCQs.attach with
        | nil => rfl
        | cons hd tl ih => simp only [List.foldr_cons, hucq5 hd, ih, max_self]
      change maxRewStrata D + 1 = 7
      omega
    rw [hns]; decide
  have hBΔ2 : BΔ ^ 2 ≤ BΔ ^ 3 := Nat.pow_le_pow_right hBΔ1 (by decide)
  have hP2 : P_max ^ 2 ≤ P_max ^ 3 := Nat.pow_le_pow_right hP1 (by decide)
  have hP13 : P_max ≤ P_max ^ 3 := Nat.le_self_pow (by decide) P_max
  have hBΔ3_1 : 1 ≤ BΔ ^ 3 := Nat.one_le_pow 3 BΔ hBΔ1
  have hBΔ_le_BΔ3 : BΔ ≤ BΔ ^ 3 := by nlinarith only [hBΔ1, hBΔ2]
  have h1 : BΔ ^ 2 ≤ BΔ ^ 3 * P_max ^ 3 := by nlinarith only [hBΔ2, hBΔ3_1, hP3_1]
  have h2 : BΔ * P_max ^ 2 ≤ BΔ ^ 3 * P_max ^ 3 := by nlinarith only [hBΔ_le_BΔ3, hP2]
  have h3 : P_max * BΔ ^ 3 ≤ BΔ ^ 3 * P_max ^ 3 := by nlinarith only [hP13, hBΔ3_1]
  have h4 : BΔ ^ 2 * P_max ^ 3 ≤ BΔ ^ 3 * P_max ^ 3 := by nlinarith only [hBΔ2, hP3_1]
  have h5 : 1 ≤ BΔ ^ 3 * P_max ^ 3 := by nlinarith only [hBΔ3_1, hP3_1]
  rw [hdom_len]
  nlinarith only [hallConsts_le, hbase_le, hder_table.1, hder_table.2, hacts_compiled,
    hrules_le, hnum_len, h1, h2, h3, h4, h5]

/-! ### Uniform Rewriting Choice & Compilation Schemes for Horn-ALCHOIQ -/

private noncomputable def hornALCHOIQ_rewOfMem (Δ : EKABDomain) (h : Δ ∈ HornALCHOIQDomains) :
    DomainRewriting Δ :=
  let T := Classical.choose h
  let hT := Classical.choose_spec h
  hornALCHOIQEKABDomainRewriting Δ T hT.1 hT.2.1
    (fun p hp => (hT.2.2 p hp).1) (fun p hp => (hT.2.2 p hp).2)

/-- **Theorem 2 Corollary (Stratified Datalog¬ PDDL)** (`polynomial-compilation.tex`):
The trimmed generic compilation defines a valid `CompilationScheme HornALCHOIQDomains`. -/
noncomputable def hornALCHOIQCompilationScheme : CompilationScheme HornALCHOIQDomains where
  fδ Δ := @dite _ (Δ ∈ HornALCHOIQDomains) (Classical.propDecidable _)
    (fun h => compileDomainTrim Δ (hornALCHOIQ_rewOfMem Δ h))
    (fun _ => ⟨[], [], [], [], 0, []⟩)
  fo Δ := @dite _ (Δ ∈ HornALCHOIQDomains) (Classical.propDecidable _)
    (fun h => (hornALCHOIQ_rewOfMem Δ h).allConsts) (fun _ => [])
  fi := compileInit
  fg := compileGoal
  wf_preserved task hwf hC := by
    simp only [hC, ↓reduceDIte]
    exact compileTaskTrim_wellFormed task (hornALCHOIQ_rewOfMem task.domain hC) hwf
  plan_iff task hwf hC := by
    simp only [hC, ↓reduceDIte]
    let T := Classical.choose hC
    let hT := Classical.choose_spec hC
    have hfull := (genericCompilationScheme (fun Δ h => hornALCHOIQ_rewOfMem Δ h)).plan_iff
      task hwf hC
    simp only [genericCompilationScheme_fδ _ hC, genericCompilationScheme_fo _ hC,
      genericCompilationScheme_fi, genericCompilationScheme_fg] at hfull
    refine hfull.trans ?_
    exact exists_congr fun π => (compileDomainTrim_isPlan_iff task T hT.1 hT.2.1
      (fun p hp => (hT.2.2 p hp).1) (fun p hp => (hT.2.2 p hp).2) π).symm
  fi_poly := computableInPolyTime_compileInit
  fg_poly := computableInPolyTime_compileGoal

/-- **Theorem 2 Corollary**: `hornALCHOIQCompilationScheme` is polynomial in bit-encoding length. -/
theorem hornALCHOIQCompilation_isPolynomial :
    hornALCHOIQCompilationScheme.IsPolynomial := by
  refine ⟨10 ^ 467, 235, fun Δ hC => ?_⟩
  simp only [hornALCHOIQCompilationScheme, hC, ↓reduceDIte]
  let T := Classical.choose hC
  let hT := Classical.choose_spec hC
  exact hornALCHOIQ_compileDomainTrim_poly Δ T hT.1 hT.2.1
    (fun p hp => (hT.2.2 p hp).1) (fun p hp => (hT.2.2 p hp).2)

/-- **Theorem 2 Corollary**: `hornALCHOIQCompilationScheme` preserves plan size **exactly**
(`|π'| = |π| + 1`). -/
theorem hornALCHOIQCompilation_preservesPlanSizeExact :
    hornALCHOIQCompilationScheme.PreservesPlanSizeExact := by
  obtain ⟨k, hk⟩ := genericCompilation_preservesPlanSizeExact (fun Δ h => hornALCHOIQ_rewOfMem Δ h)
  refine ⟨k, fun task hwf hC π hπ => ?_⟩
  simp only [CompilationScheme.compile_def, hornALCHOIQCompilationScheme, hC, ↓reduceDIte]
  let T := Classical.choose hC
  let hT := Classical.choose_spec hC
  obtain ⟨π', hπ', hlen⟩ := hk task hwf hC π hπ
  simp only [CompilationScheme.compile_def, genericCompilationScheme_fδ _ hC,
    genericCompilationScheme_fo _ hC, genericCompilationScheme_fi,
    genericCompilationScheme_fg] at hπ'
  refine ⟨π', ?_, hlen⟩
  exact (compileDomainTrim_isPlan_iff task T hT.1 hT.2.1
    (fun p hp => (hT.2.2 p hp).1) (fun p hp => (hT.2.2 p hp).2) π').mpr hπ'

/-- **Theorem 2 Corollary (Full FO-Rule PDDL)** (`preliminaries.tex:190`,
`polynomial-compilation.tex`): Normalizing `hornALCHOIQCompilationScheme` produces a valid
`CompilationSchemeFO HornALCHOIQDomains`. -/
noncomputable def hornALCHOIQCompilationSchemeFO : CompilationSchemeFO HornALCHOIQDomains where
  fδ Δ := @dite _ (Δ ∈ HornALCHOIQDomains) (Classical.propDecidable _)
    (fun h => normDatalogToFODomain (compileDomainTrim Δ (hornALCHOIQ_rewOfMem Δ h)))
    (fun _ => ⟨[], [], [], [], 0, []⟩)
  fo Δ := @dite _ (Δ ∈ HornALCHOIQDomains) (Classical.propDecidable _)
    (fun h => (hornALCHOIQ_rewOfMem Δ h).allConsts) (fun _ => [])
  fi := compileInit
  fg := compileGoal
  wf_preserved task hwf hC := by
    simp only [hC, ↓reduceDIte]
    let D := hornALCHOIQ_rewOfMem task.domain hC
    let pddlTask : PDDLTask := ⟨compileDomainTrim task.domain D, task.objs ++ D.allConsts,
      compileInit (task.objs, task.init), compileGoal (task.objs, task.goal)⟩
    have hwf_pddl : pddlTask.WellFormed := compileTaskTrim_wellFormed task D hwf
    exact ⟨normDatalogToFODomain_wellFormed _ hwf_pddl.1,
      normDatalogTaskToFOTask_consts_ok pddlTask hwf_pddl,
      hwf_pddl.2.2.1, hwf_pddl.2.2.2.1, hwf_pddl.2.2.2.2⟩
  plan_iff task hwf hC := by
    simp only [hC, ↓reduceDIte]
    let D := hornALCHOIQ_rewOfMem task.domain hC
    let pddlTask : PDDLTask := ⟨compileDomainTrim task.domain D, task.objs ++ D.allConsts,
      compileInit (task.objs, task.init), compileGoal (task.objs, task.goal)⟩
    have hwf_pddl : pddlTask.WellFormed := compileTaskTrim_wellFormed task D hwf
    have har := compileTaskTrim_norm_arities task D hwf
    have hnorm := normDatalogToFODomain_isPlan_iff pddlTask hwf_pddl har.1 har.2.1 har.2.2
    refine (hornALCHOIQCompilationScheme.plan_iff task hwf hC).trans ?_
    simpa only [hornALCHOIQCompilationScheme, hC, ↓reduceDIte] using hnorm.2.symm
  fi_poly := computableInPolyTime_compileInit
  fg_poly := computableInPolyTime_compileGoal

/-- **Theorem 2 Corollary (Full FO-Rule PDDL)**: `hornALCHOIQCompilationSchemeFO` is polynomial
in bit-encoding length. -/
theorem hornALCHOIQCompilation_isPolynomialFO :
    hornALCHOIQCompilationSchemeFO.IsPolynomial := by
  refine ⟨10 ^ 2345, 1175, fun Δ hC => ?_⟩
  simp only [hornALCHOIQCompilationSchemeFO, hC, ↓reduceDIte]
  let T := Classical.choose hC
  let hT := Classical.choose_spec hC
  let D := hornALCHOIQ_rewOfMem Δ hC
  have hbase := hornALCHOIQ_compileDomainTrim_poly Δ T hT.1 hT.2.1
    (fun p hp => (hT.2.2 p hp).1) (fun p hp => (hT.2.2 p hp).2)
  set BΔ := (encEKABDomain Δ).length + 1
  change (encPDDLDomain (compileDomainTrim Δ D)).length +
      (encList encNat D.allConsts).length ≤ 10 ^ 467 * BΔ ^ 235 at hbase
  have hBΔ1 : 1 ≤ BΔ := by omega
  have hB_pow : 1 ≤ BΔ ^ 235 := Nat.one_le_pow 235 BΔ hBΔ1
  have h1_pos : 1 ≤ 10 ^ 467 * BΔ ^ 235 :=
    Nat.mul_le_mul (Nat.succ_le_of_lt (pow_pos (by decide : 0 < 10) 467)) hB_pow
  have h0 : (encPDDLDomain (compileDomainTrim Δ D)).length ≤ 10 ^ 467 * BΔ ^ 235 :=
    le_trans (Nat.le_add_right _ _) hbase
  have h1 : (encPDDLDomain (compileDomainTrim Δ D)).length + 1 ≤
      2 * (10 ^ 467 * BΔ ^ 235) := by
    calc (encPDDLDomain (compileDomainTrim Δ D)).length + 1
        ≤ 10 ^ 467 * BΔ ^ 235 + 1 := Nat.add_le_add_right h0 1
      _ ≤ 10 ^ 467 * BΔ ^ 235 + 10 ^ 467 * BΔ ^ 235 := Nat.add_le_add_left h1_pos _
      _ = 2 * (10 ^ 467 * BΔ ^ 235) := (two_mul _).symm
  have hnorm := encPDDLFODomain_normDatalogToFODomain_le (compileDomainTrim Δ D)
  have hpow5 : ((encPDDLDomain (compileDomainTrim Δ D)).length + 1) ^ 5 ≤
      (2 * (10 ^ 467 * BΔ ^ 235)) ^ 5 := Nat.pow_le_pow_left h1 5
  have hmul : (2 * (10 ^ 467 * BΔ ^ 235)) ^ 5 = 32 * 10 ^ 2335 * BΔ ^ 1175 := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show (2 : ℕ) ^ 5 = 32 from rfl, ← mul_assoc]
  have hB_pow2 : BΔ ^ 235 ≤ BΔ ^ 1175 := pow_le_pow_right₀ hBΔ1 (by decide)
  have hconst : 10 ^ 8 * (32 * 10 ^ 2335) + 10 ^ 467 ≤ 10 ^ 2345 := by
    have ha : 10 ^ 8 * (32 * 10 ^ 2335) = 32 * 10 ^ 2343 := by
      rw [mul_left_comm, ← pow_add]
    have hb : (10 ^ 467 : ℕ) ≤ 10 ^ 2343 := pow_le_pow_right₀ (by decide) (by decide)
    have hc : 32 * 10 ^ 2343 + 10 ^ 2343 = 33 * 10 ^ 2343 := by
      rw [← Nat.add_one_mul]
    have hd : 33 * 10 ^ 2343 ≤ 10 ^ 2 * 10 ^ 2343 := Nat.mul_le_mul_right _ (by decide)
    have he : 10 ^ 2 * 10 ^ 2343 = 10 ^ 2345 := by rw [← pow_add]
    calc 10 ^ 8 * (32 * 10 ^ 2335) + 10 ^ 467
        ≤ 32 * 10 ^ 2343 + 10 ^ 2343 := Nat.add_le_add ha.le hb
      _ = 33 * 10 ^ 2343 := hc
      _ ≤ 10 ^ 2 * 10 ^ 2343 := hd
      _ = 10 ^ 2345 := he
  have h_all : (encList encNat D.allConsts).length ≤ 10 ^ 467 * BΔ ^ 1175 :=
    (le_trans (Nat.le_add_left _ _) hbase).trans (Nat.mul_le_mul_left _ hB_pow2)
  calc (encPDDLFODomain (normDatalogToFODomain (compileDomainTrim Δ D))).length +
          (encList encNat D.allConsts).length
      ≤ 10 ^ 8 * ((encPDDLDomain (compileDomainTrim Δ D)).length + 1) ^ 5 +
          10 ^ 467 * BΔ ^ 1175 := Nat.add_le_add hnorm h_all
    _ ≤ 10 ^ 8 * (32 * 10 ^ 2335 * BΔ ^ 1175) + 10 ^ 467 * BΔ ^ 1175 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ (hpow5.trans_eq hmul)) _
    _ = (10 ^ 8 * (32 * 10 ^ 2335) + 10 ^ 467) * BΔ ^ 1175 := by rw [← mul_assoc, ← add_mul]
    _ ≤ 10 ^ 2345 * BΔ ^ 1175 := Nat.mul_le_mul_right _ hconst

/-- **Theorem 2 Corollary (Full FO-Rule PDDL)**: `hornALCHOIQCompilationSchemeFO` preserves plan
size **exactly** (`|π'| = |π| + 1`). -/
theorem hornALCHOIQCompilation_preservesPlanSizeExactFO :
    hornALCHOIQCompilationSchemeFO.PreservesPlanSizeExact := by
  obtain ⟨k, hk⟩ := genericCompilation_preservesPlanSizeExact (fun Δ h => hornALCHOIQ_rewOfMem Δ h)
  refine ⟨k, fun task hwf hC π hπ => ?_⟩
  simp only [CompilationSchemeFO.compile_def, hornALCHOIQCompilationSchemeFO, hC, ↓reduceDIte]
  let D := hornALCHOIQ_rewOfMem task.domain hC
  let pddlTask : PDDLTask := ⟨compileDomainTrim task.domain D, task.objs ++ D.allConsts,
    compileInit (task.objs, task.init), compileGoal (task.objs, task.goal)⟩
  have hwf_pddl : pddlTask.WellFormed := compileTaskTrim_wellFormed task D hwf
  have har := compileTaskTrim_norm_arities task D hwf
  have hnorm := (normDatalogToFODomain_isPlan_iff pddlTask hwf_pddl har.1 har.2.1 har.2.2).1
  let T := Classical.choose hC
  let hT := Classical.choose_spec hC
  obtain ⟨π1, hπ1_full, hlen1⟩ := hk task hwf hC π hπ
  simp only [CompilationScheme.compile_def, genericCompilationScheme_fδ _ hC,
    genericCompilationScheme_fo _ hC, genericCompilationScheme_fi,
    genericCompilationScheme_fg] at hπ1_full
  have hπ1 : pddlTask.IsPlan π1 :=
    (compileDomainTrim_isPlan_iff task T hT.1 hT.2.1
      (fun p hp => (hT.2.2 p hp).1) (fun p hp => (hT.2.2 p hp).2) π1).mpr hπ1_full
  obtain ⟨π2, hπ2, hlen2⟩ := hnorm π1 hπ1
  exact ⟨π2, hπ2, by omega⟩

end Papers.arxiv_2203_09361
