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


public import Papers.arxiv_2203_09361.HornALCHOIQRewritingBitPrune
public import Papers.arxiv_2203_09361.PDDLFONorm
import Mathlib.Tactic.Linarith

/-!
# Bit-Encoding Polynomial Bound for `normDatalogToFODomain`

Proves `encPDDLFODomain_normDatalogToFODomain_le`, showing that signature/arity normalization of
any `PDDLDomain` into a `PDDLFODomain` increases bit-encoding length at most polynomially.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing.MultiTapeTM

/-! ### Polynomial Bit-Encoding Length Bound for `normDatalogToFODomain` -/

private theorem encFO_len (φ : FOFormula) :
    (encFOFormula φ).length = (serializeFO φ).length := rfl

private theorem ruleVarsList_eq (r : DatalogRule) :
    ruleVarsList r =
      eraseDupsEq (atomVarsList r.head ++ r.body.flatMap fun l => atomVarsList l.atom) :=
  rfl

private theorem encPDDLDomain_len (Δ : PDDLDomain) :
    (encPDDLDomain Δ).length =
      2 * (encList encPredSym Δ.basePreds).length + 1 +
      (2 * (encList encPredSym Δ.derPreds).length + 1 +
      (2 * (encList encPDDLAction Δ.actions).length + 1 +
      (2 * (encDatalogProgram Δ.rules).length + 1 +
      (2 * (encNat Δ.numStrata).length + 1 +
        (encList (encPair encPredSym encNat) Δ.strataTable).length)))) := by
  change (encPair (encList encPredSym)
    (encPair (encList encPredSym)
      (encPair (encList encPDDLAction)
        (encPair (encList encDatalogRule)
          (encPair encNat (encList (encPair encPredSym encNat))))))
    (Δ.basePreds, (Δ.derPreds, (Δ.actions, (Δ.rules, (Δ.numStrata, Δ.strataTable)))))).length = _
  simp only [length_encPair]; rfl

private theorem encPDDLFODomain_len (Δ : PDDLFODomain) :
    (encPDDLFODomain Δ).length =
      2 * (encList encPredSym Δ.basePreds).length + 1 +
      (2 * (encList encPredSym Δ.derPreds).length + 1 +
      (2 * (encList encPDDLAction Δ.actions).length + 1 +
      (2 * (encList encPDDLFORule Δ.rules).length + 1 +
      (2 * (encNat Δ.numStrata).length + 1 +
        (encList (encPair encPredSym encNat) Δ.strataTable).length)))) := by
  change (encPair (encList encPredSym)
    (encPair (encList encPredSym)
      (encPair (encList encPDDLAction)
        (encPair (encList encPDDLFORule)
          (encPair encNat (encList (encPair encPredSym encNat))))))
    (Δ.basePreds, (Δ.derPreds, (Δ.actions, (Δ.rules, (Δ.numStrata, Δ.strataTable)))))).length = _
  simp only [length_encPair]

private theorem encPDDLAction_len (a : PDDLAction) :
    (encPDDLAction a).length =
      2 * (encList encNat a.params).length + 1 +
      (2 * (encFOFormula a.pre).length + 1 + (encList encPDDLEffect a.effs).length) := by
  change (encPair (encList encNat) (encPair encFOFormula (encList encPDDLEffect))
    (a.params, (a.pre, a.effs))).length = _
  simp only [length_encPair]

private theorem encPDDLEffect_len (e : PDDLEffect) :
    (encPDDLEffect e).length =
      2 * (encList encNat e.vars).length + 1 +
      (2 * (encFOFormula e.cond).length + 1 +
      (2 * (encList encAtom e.add).length + 1 + (encList encAtom e.del).length)) := by
  change (encPair (encList encNat)
    (encPair encFOFormula (encPair (encList encAtom) (encList encAtom)))
    (e.vars, (e.cond, (e.add, e.del)))).length = _
  simp only [length_encPair]

private theorem encPDDLFORule_len (r : PDDLFORule) :
    (encPDDLFORule r).length =
      2 * (encPredSym r.headPred).length + 1 +
      (2 * (encList encNat r.headVars).length + 1 + (encFOFormula r.body).length) := by
  change (encPair encPredSym (encPair (encList encNat) encFOFormula)
    (r.headPred, (r.headVars, r.body))).length = _
  simp only [length_encPair]

private theorem encFOFormula_normFOFormula_of_le (M : ℕ) (known : List PredSym) (D : ℕ)
    (hpred : ∀ a : Atom, (encAtom a).length ≤ D →
      (encPredSym (normPredSym M known a.pred a.args.length)).length ≤ 12 * D + 15)
    (φ : FOFormula) (hφ : (encFOFormula φ).length ≤ D) :
    (encFOFormula (normFOFormula M known φ)).length ≤ (24 * D + 35) * (encFOFormula φ).length := by
  induction φ with
  | top => simp [normFOFormula_eq1, encFO_len, serializeFO_eq1]
  | bot => simp [normFOFormula_eq2, encFO_len, serializeFO_eq2]
  | atom a =>
    have ha_le : (encAtom a).length ≤ D := by
      rw [encFO_len, serializeFO_eq3] at hφ
      simp only [List.length_cons] at hφ; omega
    have hp := hpred a ha_le
    simp only [normFOFormula_eq3, encFO_len, serializeFO_eq3, List.length_cons]
    have ha1 : (encAtom a).length =
        2 * (encPredSym a.pred).length + 1 + (encList encTerm a.args).length := length_encPair _
    have ha2 : (encAtom ⟨normPredSym M known a.pred a.args.length, a.args⟩).length =
        2 * (encPredSym (normPredSym M known a.pred a.args.length)).length + 1 +
          (encList encTerm a.args).length := length_encPair _
    nlinarith
  | eq t₁ t₂ =>
    simp only [normFOFormula_eq4]
    have hpos : 1 ≤ (encFOFormula (.eq t₁ t₂)).length := by
      simp [encFO_len, serializeFO_eq4]
    nlinarith
  | not ψ ih =>
    have h1 : (encFOFormula ψ).length ≤ D := by
      rw [encFO_len, serializeFO_eq5] at hφ
      simp only [List.length_cons] at hφ; rw [encFO_len]; omega
    have ih' := ih h1
    simp only [normFOFormula_eq5, encFO_len, serializeFO_eq5, List.length_cons] at ih' ⊢
    nlinarith
  | and ψ₁ ψ₂ ih1 ih2 =>
    have hpair : (encFOFormula (.and ψ₁ ψ₂)).length =
        5 + 2 * (encFOFormula ψ₁).length + (encFOFormula ψ₂).length := by
      rw [encFO_len, serializeFO_eq6]
      simp only [List.length_cons, List.length_append, length_frame, encFO_len]; omega
    have h1 := ih1 (by omega)
    have h2 := ih2 (by omega)
    have hpair2 : (encFOFormula (normFOFormula M known (.and ψ₁ ψ₂))).length =
        5 + 2 * (encFOFormula (normFOFormula M known ψ₁)).length +
          (encFOFormula (normFOFormula M known ψ₂)).length := by
      change (serializeFO (.and _ _)).length = _
      rw [serializeFO_eq6]
      simp only [List.length_cons, List.length_append, length_frame, encFO_len]; omega
    nlinarith
  | or ψ₁ ψ₂ ih1 ih2 =>
    have hpair : (encFOFormula (.or ψ₁ ψ₂)).length =
        5 + 2 * (encFOFormula ψ₁).length + (encFOFormula ψ₂).length := by
      rw [encFO_len, serializeFO_eq7]
      simp only [List.length_cons, List.length_append, length_frame, encFO_len]; omega
    have h1 := ih1 (by omega)
    have h2 := ih2 (by omega)
    have hpair2 : (encFOFormula (normFOFormula M known (.or ψ₁ ψ₂))).length =
        5 + 2 * (encFOFormula (normFOFormula M known ψ₁)).length +
          (encFOFormula (normFOFormula M known ψ₂)).length := by
      change (serializeFO (.or _ _)).length = _
      rw [serializeFO_eq7]
      simp only [List.length_cons, List.length_append, length_frame, encFO_len]; omega
    nlinarith
  | ex v ψ ih =>
    have hpair : (encFOFormula (.ex v ψ)).length =
        5 + 2 * (encNat v).length + (encFOFormula ψ).length := by
      rw [encFO_len, serializeFO_eq8]
      simp only [List.length_cons, List.length_append, length_frame, encFO_len]; omega
    have h1 := ih (by omega)
    have hpair2 : (encFOFormula (normFOFormula M known (.ex v ψ))).length =
        5 + 2 * (encNat v).length + (encFOFormula (normFOFormula M known ψ)).length := by
      change (serializeFO (.ex v _)).length = _
      rw [serializeFO_eq8]
      simp only [List.length_cons, List.length_append, length_frame, encFO_len]; omega
    nlinarith
  | all v ψ ih =>
    have hpair : (encFOFormula (.all v ψ)).length =
        5 + 2 * (encNat v).length + (encFOFormula ψ).length := by
      rw [encFO_len, serializeFO_eq9]
      simp only [List.length_cons, List.length_append, length_frame, encFO_len]; omega
    have h1 := ih (by omega)
    have hpair2 : (encFOFormula (normFOFormula M known (.all v ψ))).length =
        5 + 2 * (encNat v).length + (encFOFormula (normFOFormula M known ψ)).length := by
      change (serializeFO (.all v _)).length = _
      rw [serializeFO_eq9]
      simp only [List.length_cons, List.length_append, length_frame, encFO_len]; omega
    nlinarith

private theorem length_encFO_bigAnd_bound (fs : List FOFormula) :
    (encFOFormula (FOFormula.bigAnd fs)).length ≤ 5 * (encList encFOFormula fs).length + 4 := by
  induction fs with
  | nil => simp [FOFormula.bigAnd_def, encFO_len, serializeFO_eq1]
  | cons f fs ih =>
    change (serializeFO (.and f (FOFormula.bigAnd fs))).length ≤ _
    rw [serializeFO_eq6]
    simp only [List.length_cons, List.length_append, length_frame, encList_cons]
    simp only [← encFO_len]
    omega

private theorem length_encFO_foldr_ex_bound (vs : List ℕ) (mat : FOFormula) :
    (encFOFormula (vs.foldr FOFormula.ex mat)).length ≤
      5 * (encList encNat vs).length + (encFOFormula mat).length := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    change (serializeFO (.ex v (vs.foldr FOFormula.ex mat))).length ≤ _
    rw [serializeFO_eq8]
    simp only [List.length_cons, List.length_append, length_frame, encList_cons]
    simp only [← encFO_len]
    omega

private theorem normAction_enc_le (M : ℕ) (known : List PredSym) (D : ℕ) (hD1 : 1 ≤ D)
    (hnorm_pred_atom : ∀ (a : Atom), (encAtom a).length ≤ D →
      (encPredSym (normPredSym M known a.pred a.args.length)).length ≤ 12 * D + 15)
    (a : PDDLAction) (ha_le : (encPDDLAction a).length ≤ D) :
    (encPDDLAction (normAction M known a)).length ≤ 380 * D ^ 3 := by
  have ha_eq := encPDDLAction_len a
  have hform_ok : ∀ (φ : FOFormula), (encFOFormula φ).length ≤ D →
      (encFOFormula (normFOFormula M known φ)).length ≤ 25 * D ^ 2 + 35 * D := fun φ hφ =>
    (encFOFormula_normFOFormula_of_le M known D hnorm_pred_atom φ hφ).trans (by nlinarith)
  have hpre := hform_ok a.pre (by omega)
  have hlen_e : a.effs.length ≤ D :=
    (len_le_encList encPDDLEffect a.effs).trans (by omega)
  have heff_mem : ∀ e ∈ a.effs,
      (encPDDLEffect ⟨e.vars, normFOFormula M known e.cond, e.add, e.del⟩).length ≤
        125 * D ^ 2 := by
    intro e he
    have hel := (enc_mem_le_encList encPDDLEffect he).trans
      (by omega : (encList encPDDLEffect a.effs).length ≤ D)
    have he_eq := encPDDLEffect_len e
    have hcond := hform_ok e.cond (by omega)
    have he_eq2 := encPDDLEffect_len ⟨e.vars, normFOFormula M known e.cond, e.add, e.del⟩
    dsimp only at he_eq2
    have hD2 : D ≤ D ^ 2 := Nat.le_self_pow (by decide) D
    have h1D2 : 1 ≤ D ^ 2 := by nlinarith
    omega
  let fEff : PDDLEffect → PDDLEffect := fun e =>
    ⟨e.vars, normFOFormula M known e.cond, e.add, e.del⟩
  have hmap_e_len : (a.effs.map fEff).length = a.effs.length := List.length_map _
  have heffs_pre : (encList encPDDLEffect (a.effs.map fEff)).length ≤
      (a.effs.map fEff).length * (2 * (125 * D ^ 2) + 2) + 1 :=
    encList_length_le encPDDLEffect (a.effs.map fEff) (125 * D ^ 2) fun e' he' => by
      rw [List.mem_map] at he'; obtain ⟨e, he, rfl⟩ := he'; exact heff_mem e he
  rw [hmap_e_len] at heffs_pre
  have heffs : (encList encPDDLEffect (a.effs.map fEff)).length ≤
      250 * D ^ 3 + 2 * D + 1 := by
    nlinarith
  have ha_eq2 := encPDDLAction_len (normAction M known a)
  rw [normAction_def] at ha_eq2
  have hD_pows : D ≤ D ^ 3 ∧ D ^ 2 ≤ D ^ 3 :=
    ⟨Nat.le_self_pow (by decide) D, Nat.pow_le_pow_right hD1 (by decide)⟩
  change (encPDDLAction ⟨a.params, normFOFormula M known a.pre, a.effs.map fEff⟩).length ≤ _
  rw [ha_eq2]
  nlinarith

private theorem shiftTerm_enc_le (D n : ℕ) (hn : (encNat n).length ≤ D) (t : Term) :
    (encTerm (shiftTerm n t)).length ≤ (encTerm t).length + D + 2 := by
  cases t with
  | const c => simp only [shiftTerm_eq2]; omega
  | var v =>
    change (false :: encNat (v + n)).length ≤ (false :: encNat v).length + D + 2
    simp only [List.length_cons]
    have hadd := encNat_add_le v n
    omega

private theorem mul_bound_nat_add_sq (a b D : ℕ) (h1 : a ≤ b * (2 * D + 2) + 1)
    (hb : b ≤ D) (hD1 : 1 ≤ D) : a ≤ 5 * D ^ 2 := by
  have h2 : b * (2 * D + 2) + 1 ≤ D * (2 * D + 2) + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ hb) 1
  have hD2 : D ≤ D ^ 2 := Nat.le_self_pow (by decide) D
  nlinarith only [h1, h2, hD1, hD2]

private theorem normDatalogRule_enc_le (M : ℕ) (known : List PredSym) (D : ℕ) (hD1 : 1 ≤ D)
    (hnorm_pred_atom : ∀ (a : Atom), (encAtom a).length ≤ D →
      (encPredSym (normPredSym M known a.pred a.args.length)).length ≤ 12 * D + 15)
    (r : DatalogRule) (hr_le : (encDatalogRule r).length ≤ D) :
    (encPDDLFORule (normDatalogRule M known r)).length ≤ 30000 * D ^ 4 := by
  have hr_eq : (encDatalogRule r).length =
      2 * (encAtom r.head).length + 1 + (encList encLiteral r.body).length := length_encPair _
  have hhd_atom_le : (encAtom r.head).length ≤ D := by omega
  have hbd_list_le : (encList encLiteral r.body).length ≤ D := by omega
  set n := r.head.args.length
  have hn_le : n ≤ D :=
    (len_le_encList encTerm r.head.args).trans (by
      have h1 : (encAtom r.head).length =
          2 * (encPredSym r.head.pred).length + 1 + (encList encTerm r.head.args).length :=
        length_encPair _
      omega)
  have hn_enc : (encNat n).length ≤ D := (encNat_le_self n).trans hn_le
  have hhd_pred : (encPredSym (normPredSym M known r.head.pred n)).length ≤ 12 * D + 15 :=
    hnorm_pred_atom r.head hhd_atom_le
  have hheadVars : (encList encNat (List.range n)).length ≤ 5 * D ^ 2 := by
    have hmem : ∀ x ∈ List.range n, (encNat x).length ≤ D := by
      intro x hx; rw [List.mem_range] at hx; exact (encNat_le_self x).trans (by omega)
    have hlen := encList_length_le encNat (List.range n) D hmem
    rw [List.length_range] at hlen
    exact mul_bound_nat_add_sq _ n D hlen hn_le hD1
  have heqs : (encList encFOFormula ((zipWithIdx r.head.args).map
      (fun p => FOFormula.eq (.var p.1) (shiftTerm n p.2)))).length ≤ 35 * D ^ 2 := by
    let fEq : ℕ × Term → FOFormula := fun p => FOFormula.eq (.var p.1) (shiftTerm n p.2)
    have heach_eq : ∀ p ∈ zipWithIdx r.head.args, (encFOFormula (fEq p)).length ≤ 6 * D + 10 := by
      intro p hp
      have hp' := mem_zipWithIdx hp
      have hp1 : (encNat p.1).length ≤ D := (encNat_le_self p.1).trans (by omega)
      have hp2_le : (encTerm p.2).length ≤ D :=
        (enc_mem_le_encList encTerm hp'.2).trans (by
          have h1 : (encAtom r.head).length =
              2 * (encPredSym r.head.pred).length + 1 + (encList encTerm r.head.args).length :=
            length_encPair _
          omega)
      have hsh := shiftTerm_enc_le D n hn_enc p.2
      dsimp only [fEq]
      rw [encFO_len, serializeFO_eq4]
      simp only [List.length_cons]
      have hpr : (encPair encTerm encTerm (.var p.1, shiftTerm n p.2)).length =
          2 * (encTerm (.var p.1)).length + 1 + (encTerm (shiftTerm n p.2)).length :=
        length_encPair _
      have hv1 := encTerm_length_le (.var p.1)
      dsimp only at hv1; omega
    have hlen_z : ((zipWithIdx r.head.args).map fEq).length ≤ D := by
      rw [List.length_map, zipWithIdx_def, List.length_zip, List.length_range, min_self]
      exact hn_le
    have h1 := encList_length_le encFOFormula ((zipWithIdx r.head.args).map fEq) (6 * D + 10)
      (fun f hf => by
        rw [List.mem_map] at hf; obtain ⟨p, hp, rfl⟩ := hf; exact heach_eq p hp)
    have hD2 : D ≤ D ^ 2 := Nat.le_self_pow (by decide) D
    have h1D2 : 1 ≤ D ^ 2 := by nlinarith only [hD1, hD2]
    nlinarith only [h1, hlen_z, hD2, h1D2]
  have hlits : (encList encFOFormula (r.body.map (fun l =>
      let a' : Atom := ⟨normPredSym M known l.atom.pred l.atom.args.length,
        l.atom.args.map (shiftTerm n)⟩
      if l.pos then FOFormula.atom a' else FOFormula.not (FOFormula.atom a')))).length ≤
      155 * D ^ 3 := by
    let fLit : Literal → FOFormula := fun l =>
      let a' : Atom := ⟨normPredSym M known l.atom.pred l.atom.args.length,
        l.atom.args.map (shiftTerm n)⟩
      if l.pos then FOFormula.atom a' else FOFormula.not (FOFormula.atom a')
    have hbd_len : r.body.length ≤ D :=
      (len_le_encList encLiteral r.body).trans hbd_list_le
    have heach_lit : ∀ l ∈ r.body, (encFOFormula (fLit l)).length ≤ 75 * D ^ 2 := by
      intro l hl
      have hlit_le : (encLiteral l).length ≤ D :=
        (enc_mem_le_encList encLiteral hl).trans hbd_list_le
      have hlit_eq : (encLiteral l).length =
          2 * (Turing.MultiTapeTM.encBool l.pos).length + 1 + (encAtom l.atom).length :=
        length_encPair _
      have ha_le : (encAtom l.atom).length ≤ D := by omega
      have hp_le := hnorm_pred_atom l.atom ha_le
      have hargs_le : (encList encTerm (l.atom.args.map (shiftTerm n))).length ≤ 12 * D ^ 2 := by
        have har_len : l.atom.args.length ≤ D :=
          (len_le_encList encTerm l.atom.args).trans (by
            have h1 : (encAtom l.atom).length =
                2 * (encPredSym l.atom.pred).length + 1 +
                (encList encTerm l.atom.args).length := length_encPair _
            omega)
        have ht_le : ∀ t ∈ l.atom.args.map (shiftTerm n),
            (encTerm t).length ≤ 2 * D + 2 := by
          intro t ht; rw [List.mem_map] at ht; obtain ⟨t0, ht0, rfl⟩ := ht
          have ht0_le : (encTerm t0).length ≤ D :=
            (enc_mem_le_encList encTerm ht0).trans (by
              have h1 : (encAtom l.atom).length =
                  2 * (encPredSym l.atom.pred).length + 1 +
                  (encList encTerm l.atom.args).length := length_encPair _
              omega)
          have := shiftTerm_enc_le D n hn_enc t0
          omega
        have h1 := encList_length_le encTerm (l.atom.args.map (shiftTerm n)) (2 * D + 2) ht_le
        rw [List.length_map] at h1
        have hD2 : D ≤ D ^ 2 := Nat.le_self_pow (by decide) D
        have h1D2 : 1 ≤ D ^ 2 := by nlinarith only [hD1, hD2]
        nlinarith only [h1, har_len, hD2, h1D2]
      have ha'_eq : (encAtom ⟨normPredSym M known l.atom.pred l.atom.args.length,
          l.atom.args.map (shiftTerm n)⟩).length =
          2 * (encPredSym (normPredSym M known l.atom.pred l.atom.args.length)).length + 1 +
            (encList encTerm (l.atom.args.map (shiftTerm n))).length := length_encPair _
      have hD2 : D ≤ D ^ 2 := Nat.le_self_pow (by decide) D
      have h1D2 : 1 ≤ D ^ 2 := by nlinarith only [hD1, hD2]
      dsimp only [fLit]
      cases l.pos
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [encFO_len, serializeFO_eq5, serializeFO_eq3]
        simp only [List.length_cons]
        nlinarith only [ha'_eq, hp_le, hargs_le, hD2, h1D2]
      · simp only [↓reduceIte]
        rw [encFO_len, serializeFO_eq3]
        simp only [List.length_cons]
        nlinarith only [ha'_eq, hp_le, hargs_le, hD2, h1D2]
    have h1 := encList_length_le encFOFormula (r.body.map fLit) (75 * D ^ 2) (fun f hf => by
      rw [List.mem_map] at hf; obtain ⟨l, hl, rfl⟩ := hf; exact heach_lit l hl)
    rw [List.length_map] at h1
    have hD3 : D ≤ D ^ 3 := Nat.le_self_pow (by decide) D
    have h1D3 : 1 ≤ D ^ 3 := by nlinarith only [hD1, hD3]
    nlinarith only [h1, hbd_len, hD3, h1D3]
  have hmat : (encFOFormula (FOFormula.bigAnd
      ((zipWithIdx r.head.args).map (fun p => FOFormula.eq (.var p.1) (shiftTerm n p.2)) ++
        r.body.map (fun l =>
          let a' : Atom := ⟨normPredSym M known l.atom.pred l.atom.args.length,
            l.atom.args.map (shiftTerm n)⟩
          if l.pos then FOFormula.atom a' else FOFormula.not (FOFormula.atom a'))))).length ≤
      1000 * D ^ 3 := by
    have h1 := length_encFO_bigAnd_bound
      ((zipWithIdx r.head.args).map (fun p => FOFormula.eq (.var p.1) (shiftTerm n p.2)) ++
        r.body.map (fun l =>
          let a' : Atom := ⟨normPredSym M known l.atom.pred l.atom.args.length,
            l.atom.args.map (shiftTerm n)⟩
          if l.pos then FOFormula.atom a' else FOFormula.not (FOFormula.atom a')))
    rw [encList_append, List.length_append] at h1
    have hD23 : D ^ 2 ≤ D ^ 3 := Nat.pow_le_pow_right hD1 (by decide)
    have h1D3 : 1 ≤ D ^ 3 := by nlinarith only [hD1, hD23]
    nlinarith only [h1, heqs, hlits, hD23, h1D3]
  have hvs : (encList encNat ((ruleVarsList r).map (· + n))).length ≤ 10 * D ^ 2 := by
    have hrv_len : (ruleVarsList r).length ≤ D := by
      have hat_len : ∀ a : Atom, (atomVarsList a).length ≤ a.args.length := fun a =>
        (length_eraseDupsEq_le _).trans (by
          rw [List.length_map]; exact List.length_filter_le _ _)
      have hbd_v : (r.body.flatMap fun l => atomVarsList l.atom).length ≤
          (encList encLiteral r.body).length := by
        have := flatMap_length_sum_le r.body (fun l => atomVarsList l.atom)
          (fun l => (encLiteral l).length) (fun l => by
            have h1 := hat_len l.atom
            have h2 := len_le_encList encTerm l.atom.args
            have h3 : (encAtom l.atom).length =
                2 * (encPredSym l.atom.pred).length + 1 +
                (encList encTerm l.atom.args).length := length_encPair _
            have h4 : (encLiteral l).length =
                2 * (Turing.MultiTapeTM.encBool l.pos).length + 1 +
                (encAtom l.atom).length := length_encPair _
            omega)
        exact this.trans (sum_lengths_le_encList encLiteral r.body)
      have hhd_v : (atomVarsList r.head).length ≤ (encAtom r.head).length := by
        have h1 := hat_len r.head
        have h2 := len_le_encList encTerm r.head.args
        have h3 : (encAtom r.head).length =
            2 * (encPredSym r.head.pred).length + 1 +
            (encList encTerm r.head.args).length := length_encPair _
        omega
      rw [ruleVarsList_eq]
      exact (length_eraseDupsEq_le _).trans (by rw [List.length_append]; omega)
    have hrv_mem : ∀ v ∈ ruleVarsList r, (encNat v).length ≤ D := by
      intro v hv
      rw [ruleVarsList_eq, mem_eraseDupsEq, List.mem_append, mem_atomVarsList] at hv
      rcases hv with hhd | hbd
      · have ht := (Atom.mem_vars_iff r.head v).mp hhd
        exact (encNat_le_encTerm_var v).trans ((encTerm_le_encAtom ht).trans hhd_atom_le)
      · rw [List.mem_flatMap] at hbd
        obtain ⟨l, hl, hvl⟩ := hbd
        rw [mem_atomVarsList] at hvl
        have ht := (Atom.mem_vars_iff l.atom v).mp hvl
        have ha := encTerm_le_encAtom ht
        have hlit : (encAtom l.atom).length ≤ (encLiteral l).length := by
          have h1 : (encLiteral l).length =
              2 * (Turing.MultiTapeTM.encBool l.pos).length + 1 +
              (encAtom l.atom).length := length_encPair _
          omega
        exact (encNat_le_encTerm_var v).trans (ha.trans (hlit.trans
          ((enc_mem_le_encList encLiteral hl).trans hbd_list_le)))
    have hmem_sh : ∀ x ∈ (ruleVarsList r).map (· + n), (encNat x).length ≤ D + 1 := by
      intro x hx; rw [List.mem_map] at hx; obtain ⟨v, hv, rfl⟩ := hx
      have := encNat_add_le v n
      have := hrv_mem v hv
      omega
    have h1 := encList_length_le encNat ((ruleVarsList r).map (· + n)) (D + 1) hmem_sh
    rw [List.length_map] at h1
    have h2 : (ruleVarsList r).length * (2 * (D + 1) + 2) + 1 ≤ D * (2 * (D + 1) + 2) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ hrv_len) 1
    have hD2 : D ≤ D ^ 2 := Nat.le_self_pow (by decide) D
    nlinarith only [h1, h2, hD1, hD2]
  have hbody : (encFOFormula (((ruleVarsList r).map (· + n)).foldr FOFormula.ex
      (FOFormula.bigAnd ((zipWithIdx r.head.args).map
        (fun p => FOFormula.eq (.var p.1) (shiftTerm n p.2)) ++
        r.body.map (fun l =>
          let a' : Atom := ⟨normPredSym M known l.atom.pred l.atom.args.length,
            l.atom.args.map (shiftTerm n)⟩
          if l.pos then FOFormula.atom a' else FOFormula.not (FOFormula.atom a')))))).length ≤
      1050 * D ^ 3 := by
    have h1 := length_encFO_foldr_ex_bound ((ruleVarsList r).map (· + n))
      (FOFormula.bigAnd ((zipWithIdx r.head.args).map
        (fun p => FOFormula.eq (.var p.1) (shiftTerm n p.2)) ++
        r.body.map (fun l =>
          let a' : Atom := ⟨normPredSym M known l.atom.pred l.atom.args.length,
            l.atom.args.map (shiftTerm n)⟩
          if l.pos then FOFormula.atom a' else FOFormula.not (FOFormula.atom a'))))
    have hD23 : D ^ 2 ≤ D ^ 3 := Nat.pow_le_pow_right hD1 (by decide)
    nlinarith only [h1, hvs, hmat, hD23]
  have hfr_eq := encPDDLFORule_len (normDatalogRule M known r)
  have hD_pows : D ≤ D ^ 4 ∧ D ^ 2 ≤ D ^ 4 ∧ D ^ 3 ≤ D ^ 4 :=
    ⟨Nat.le_self_pow (by decide) D, Nat.pow_le_pow_right hD1 (by decide),
     Nat.pow_le_pow_right hD1 (by decide)⟩
  change _ = 2 * (encPredSym (normPredSym M known r.head.pred n)).length + 1 +
      (2 * (encList encNat (List.range n)).length + 1 +
        (encFOFormula (((ruleVarsList r).map (· + n)).foldr FOFormula.ex _)).length) at hfr_eq
  nlinarith only [hfr_eq, hhd_pred, hheadVars, hbody, hD1, hD_pows]

/-- Normalization `normDatalogToFODomain` increases bit-encoding length at most polynomially
(`preliminaries.tex:190`). -/
theorem encPDDLFODomain_normDatalogToFODomain_le (Δ : PDDLDomain) :
    (encPDDLFODomain (normDatalogToFODomain Δ)).length ≤
      10 ^ 8 * ((encPDDLDomain Δ).length + 1) ^ 5 := by
  set D := (encPDDLDomain Δ).length + 1
  have hD1 : 1 ≤ D := by omega
  have hdom_eq := encPDDLDomain_len Δ
  have hbase_len : (encList encPredSym Δ.basePreds).length ≤ D := by omega
  have hder_len : (encList encPredSym Δ.derPreds).length ≤ D := by omega
  have hact_len : (encList encPDDLAction Δ.actions).length ≤ D := by omega
  have hrules_len : (encDatalogProgram Δ.rules).length ≤ D := by omega
  have hnum_len : (encNat Δ.numStrata).length ≤ D := by omega
  have htab_len : (encList (encPair encPredSym encNat) Δ.strataTable).length ≤ D := by omega
  set M := normFreshId Δ
  set known := Δ.basePreds ++ Δ.derPreds
  have hfold_id : ∀ (l : List PredSym), (encList encPredSym l).length ≤ D →
      (encNat (l.foldr (fun p acc => max p.id acc) 0)).length ≤ D := by
    intro l hl
    induction l with
    | nil => simp
    | cons p tl ih =>
      simp only [List.foldr_cons, encList_cons, List.length_append, length_frame] at hl ⊢
      have hp := encPredSym_length_eq p
      rcases le_total p.id (tl.foldr (fun q acc => max q.id acc) 0) with h | h
      · rw [max_eq_right h]; exact ih (by omega)
      · rw [max_eq_left h]; omega
  have hm_base : (encNat (Δ.basePreds.foldr (fun p acc => max p.id acc) 0)).length ≤ D :=
    hfold_id Δ.basePreds hbase_len
  have hm_der : (encNat (Δ.derPreds.foldr (fun p acc => max p.id acc) 0)).length ≤ D :=
    hfold_id Δ.derPreds hder_len
  have hm_tab : (encNat (Δ.strataTable.foldr (fun e acc => max e.1.id acc) 0)).length ≤ D := by
    clear hdom_eq
    generalize Δ.strataTable = l at htab_len
    induction l with
    | nil => simp
    | cons e tl ih =>
      simp only [List.foldr_cons, encList_cons, List.length_append, length_frame] at htab_len ⊢
      have he : (encPair encPredSym encNat e).length =
          2 * (encPredSym e.1).length + 1 + (encNat e.2).length := length_encPair _
      have hp := encPredSym_length_eq e.1
      rcases le_total e.1.id (tl.foldr (fun e' acc => max e'.1.id acc) 0) with h | h
      · rw [max_eq_right h]; exact ih (by omega)
      · rw [max_eq_left h]; omega
  have hm_rules : (encNat (Δ.rules.foldr (fun r acc =>
      max r.head.pred.id (r.body.foldr (fun l acc' => max l.atom.pred.id acc') acc)) 0)).length ≤
        D := by
    clear hdom_eq
    have hrules_c : (encList encDatalogRule Δ.rules).length ≤ D := hrules_len
    generalize Δ.rules = rs at hrules_c
    induction rs with
    | nil => simp
    | cons r tl ih =>
      simp only [List.foldr_cons, encList_cons, List.length_append, length_frame] at hrules_c ⊢
      have hr : (encDatalogRule r).length =
          2 * (encAtom r.head).length + 1 + (encList encLiteral r.body).length := length_encPair _
      have hhd_id : (encNat r.head.pred.id).length ≤ (encAtom r.head).length := by
        have h1 := encPredSym_le_encAtom r.head
        have h2 := encPredSym_length_eq r.head.pred
        omega
      have hbd_step : ∀ (bs : List Literal) (acc : ℕ),
          (encList encLiteral bs).length ≤ D → (encNat acc).length ≤ D →
          (encNat (bs.foldr (fun l acc' => max l.atom.pred.id acc') acc)).length ≤ D := by
        intro bs acc hbs hacc
        induction bs with
        | nil => exact hacc
        | cons l bs' ihb =>
          simp only [List.foldr_cons, encList_cons, List.length_append, length_frame] at hbs ⊢
          have hl : (encLiteral l).length =
              2 * (Turing.MultiTapeTM.encBool l.pos).length + 1 + (encAtom l.atom).length :=
            length_encPair _
          have hid : (encNat l.atom.pred.id).length ≤ (encAtom l.atom).length := by
            have h1 := encPredSym_le_encAtom l.atom
            have h2 := encPredSym_length_eq l.atom.pred
            omega
          rcases le_total l.atom.pred.id
            (bs'.foldr (fun l acc' => max l.atom.pred.id acc') acc) with h | h
          · rw [max_eq_right h]; exact ihb (by omega)
          · rw [max_eq_left h]; omega
      have hbd := hbd_step r.body (tl.foldr _ 0) (by omega) (ih (by omega))
      rcases le_total r.head.pred.id _ with h | h
      · rw [max_eq_right h]; exact hbd
      · rw [max_eq_left h]; omega
  have hM_enc : (encNat M).length ≤ D + 4 := by
    dsimp only [M]; rw [normFreshId_def]
    set s1 := Δ.basePreds.foldr (fun p acc => max p.id acc) 0
    set s2 := Δ.derPreds.foldr (fun p acc => max p.id acc) 0
    set s3 := Δ.rules.foldr (fun r acc =>
      max r.head.pred.id (r.body.foldr (fun l acc' => max l.atom.pred.id acc') acc)) 0
    set s4 := Δ.strataTable.foldr (fun e acc => max e.1.id acc) 0
    have ha1 := encNat_add_le s1 s2
    have ha2 := encNat_add_le (s1 + s2) s3
    have ha3 := encNat_add_le (s1 + s2 + s3) s4
    have ha4 := encNat_add_le (s1 + s2 + s3 + s4) 1
    have h1 : (encNat 1).length ≤ 1 := by decide
    omega
  have hnorm_pred : ∀ (p : PredSym) (ar : ℕ),
      (encPredSym p).length ≤ D → (encNat ar).length ≤ D →
      (encPredSym (normPredSym M known p ar)).length ≤ 12 * D + 15 := by
    intro p ar hp har
    rw [normPredSym_def]
    split_ifs
    · omega
    · rw [encPredSym_length_eq]
      dsimp only
      have hp0 := encPredSym_length_eq p
      have hp1 := encNat_pair_le p.id p.arity
      have hp2 := encNat_pair_le (Nat.pair p.id p.arity) ar
      have hadd := encNat_add_le M (Nat.pair (Nat.pair p.id p.arity) ar)
      omega
  have hnorm_pred_atom : ∀ (a : Atom), (encAtom a).length ≤ D →
      (encPredSym (normPredSym M known a.pred a.args.length)).length ≤ 12 * D + 15 := by
    intro a ha
    have h1 : (encAtom a).length =
        2 * (encPredSym a.pred).length + 1 + (encList encTerm a.args).length := length_encPair _
    have h2 : (encNat a.args.length).length ≤ D :=
      (encNat_le_self _).trans ((len_le_encList encTerm a.args).trans (by omega))
    exact hnorm_pred a.pred a.args.length (by omega) h2
  have hact_norm : (encList encPDDLAction (Δ.actions.map (normAction M known))).length ≤
      800 * D ^ 4 := by
    have hmap_len : (Δ.actions.map (normAction M known)).length ≤ D := by
      rw [List.length_map]; exact (len_le_encList encPDDLAction Δ.actions).trans hact_len
    have h1 := encList_length_le encPDDLAction (Δ.actions.map (normAction M known))
      (380 * D ^ 3) (fun a' ha' => by
        rw [List.mem_map] at ha'; obtain ⟨a, ha, rfl⟩ := ha'
        exact normAction_enc_le M known D hD1 hnorm_pred_atom a
          ((enc_mem_le_encList encPDDLAction ha).trans hact_len))
    have hD_pows : D ≤ D ^ 4 := Nat.le_self_pow (by decide) D
    nlinarith only [h1, hmap_len, hD_pows, hD1]
  have hrules_norm : (encList encPDDLFORule (Δ.rules.map (normDatalogRule M known))).length ≤
      10 ^ 6 * D ^ 5 := by
    have hlen_r : (Δ.rules.map (normDatalogRule M known)).length ≤ D := by
      rw [List.length_map]; exact (len_le_encList encDatalogRule Δ.rules).trans hrules_len
    have h1 := encList_length_le encPDDLFORule (Δ.rules.map (normDatalogRule M known))
      (30000 * D ^ 4) (fun r' hr' => by
        rw [List.mem_map] at hr'; obtain ⟨r, hr, rfl⟩ := hr'
        exact normDatalogRule_enc_le M known D hD1 hnorm_pred_atom r
          ((enc_mem_le_encList encDatalogRule hr).trans hrules_len))
    have hD_pows : D ≤ D ^ 5 := Nat.le_self_pow (by decide) D
    nlinarith only [h1, hlen_r, hD_pows, hD1]
  set extraRaw := Δ.rules.flatMap fun r =>
    let h := (normPredSym M known r.head.pred r.head.args.length, Δ.stratum r.head.pred)
    let bs := r.body.map fun l =>
      (normPredSym M known l.atom.pred l.atom.args.length, Δ.stratum l.atom.pred)
    (h :: bs).filter fun e => !(e.1 ∈ known)
  set extraEntries := eraseDupsEq extraRaw
  have hextra_len : extraEntries.length ≤ D ^ 2 := by
    have hfl : extraRaw.length ≤ D ^ 2 := by
      have hr_len : Δ.rules.length ≤ D :=
        (len_le_encList encDatalogRule Δ.rules).trans hrules_len
      have hr_each : ∀ r ∈ Δ.rules,
          (((normPredSym M known r.head.pred r.head.args.length, Δ.stratum r.head.pred) ::
            r.body.map fun l =>
              (normPredSym M known l.atom.pred l.atom.args.length,
                Δ.stratum l.atom.pred)).filter fun e => !(e.1 ∈ known)).length ≤ D := by
        intro r hr
        have hr_le : (encDatalogRule r).length ≤ D :=
          (enc_mem_le_encList encDatalogRule hr).trans hrules_len
        have hr_eq : (encDatalogRule r).length =
            2 * (encAtom r.head).length + 1 + (encList encLiteral r.body).length := length_encPair _
        have hbl := len_le_encList encLiteral r.body
        have hflt := List.length_filter_le (fun e : PredSym × ℕ => !(e.1 ∈ known))
          ((normPredSym M known r.head.pred r.head.args.length, Δ.stratum r.head.pred) ::
            r.body.map fun l =>
              (normPredSym M known l.atom.pred l.atom.args.length, Δ.stratum l.atom.pred))
        simp only [List.length_cons, List.length_map] at hflt
        omega
      have h1 := flatMap_length_sum_le Δ.rules _ (fun _ => D) hr_each
      have hfold : Δ.rules.foldr (fun _ acc => D + acc) 0 = Δ.rules.length * D := by
        clear hdom_eq
        generalize Δ.rules = rs; induction rs <;> simp [List.foldr_cons]; nlinarith
      rw [hfold] at h1
      exact h1.trans ((Nat.mul_le_mul_right D hr_len).trans_eq (sq D).symm)
    exact (length_eraseDupsEq_le extraRaw).trans hfl
  have hextra_mem : ∀ e ∈ extraEntries,
      (encPredSym e.1).length ≤ 12 * D + 15 ∧ (encNat e.2).length ≤ D := by
    intro e he
    rw [mem_eraseDupsEq, List.mem_flatMap] at he
    obtain ⟨r, hr, hre⟩ := he
    have hr_le : (encDatalogRule r).length ≤ D :=
      (enc_mem_le_encList encDatalogRule hr).trans hrules_len
    have hr_eq : (encDatalogRule r).length =
        2 * (encAtom r.head).length + 1 + (encList encLiteral r.body).length := length_encPair _
    have hstr_le : ∀ p : PredSym, (encNat (Δ.stratum p)).length ≤ D := by
      intro p
      dsimp only [PDDLDomain.stratum_def]
      cases hf : Δ.strataTable.find? (fun entry => entry.1 == p) with
      | none => simp
      | some e' =>
        have he'm := List.mem_of_find?_eq_some hf
        have h1 := enc_mem_le_encList (encPair encPredSym encNat) he'm
        have h2 : (encPair encPredSym encNat e').length =
            2 * (encPredSym e'.1).length + 1 + (encNat e'.2).length := length_encPair _
        rcases e' with ⟨fst, snd⟩
        dsimp only at h2 ⊢; omega
    rw [List.mem_filter] at hre
    rcases List.mem_cons.mp hre.1 with rfl | hbd
    · exact ⟨hnorm_pred_atom r.head (by omega), hstr_le r.head.pred⟩
    · rw [List.mem_map] at hbd; obtain ⟨l, hl, rfl⟩ := hbd
      have hlit_le : (encLiteral l).length ≤ D :=
        (enc_mem_le_encList encLiteral hl).trans (by omega)
      have hlit_eq : (encLiteral l).length =
          2 * (Turing.MultiTapeTM.encBool l.pos).length + 1 + (encAtom l.atom).length :=
        length_encPair _
      exact ⟨hnorm_pred_atom l.atom (by omega), hstr_le l.atom.pred⟩
  have hder_norm : (encList encPredSym (Δ.derPreds ++ extraEntries.map Prod.fst)).length ≤
      60 * D ^ 3 := by
    rw [encList_append, List.length_append]
    have hx : (encList encPredSym (extraEntries.map Prod.fst)).length ≤ 58 * D ^ 3 := by
      have h1 := encList_length_le encPredSym (extraEntries.map Prod.fst) (12 * D + 15)
        (fun p hp => by
          rw [List.mem_map] at hp; obtain ⟨e, he, rfl⟩ := hp; exact (hextra_mem e he).1)
      rw [List.length_map] at h1
      have hD_pows : D ^ 2 ≤ D ^ 3 := Nat.pow_le_pow_right hD1 (by decide)
      nlinarith only [h1, hextra_len, hD_pows, hD1]
    have hD_pows : D ≤ D ^ 3 := Nat.le_self_pow (by decide) D
    nlinarith only [hx, hder_len, hD_pows]
  have htab_norm : (encList (encPair encPredSym encNat) (Δ.strataTable ++ extraEntries)).length ≤
      125 * D ^ 3 := by
    rw [encList_append, List.length_append]
    have hx : (encList (encPair encPredSym encNat) extraEntries).length ≤ 120 * D ^ 3 := by
      have h1 := encList_length_le (encPair encPredSym encNat) extraEntries (26 * D + 31)
        (fun e he => by
          have := hextra_mem e he
          have hp : (encPair encPredSym encNat e).length =
              2 * (encPredSym e.1).length + 1 + (encNat e.2).length := length_encPair _
          omega)
      have hD_pows : D ^ 2 ≤ D ^ 3 := Nat.pow_le_pow_right hD1 (by decide)
      nlinarith only [h1, hextra_len, hD_pows, hD1]
    have hD_pows : D ≤ D ^ 3 := Nat.le_self_pow (by decide) D
    nlinarith only [hx, htab_len, hD_pows]
  have hfo_eq := encPDDLFODomain_len (normDatalogToFODomain Δ)
  change (encPDDLFODomain (normDatalogToFODomain Δ)).length =
      2 * (encList encPredSym Δ.basePreds).length + 1 +
      (2 * (encList encPredSym (Δ.derPreds ++ extraEntries.map Prod.fst)).length + 1 +
      (2 * (encList encPDDLAction (Δ.actions.map (normAction M known))).length + 1 +
      (2 * (encList encPDDLFORule (Δ.rules.map (normDatalogRule M known))).length + 1 +
      (2 * (encNat Δ.numStrata).length + 1 +
        (encList (encPair encPredSym encNat) (Δ.strataTable ++ extraEntries)).length)))) at hfo_eq
  have hD_pows1 : D ≤ D ^ 5 := Nat.le_self_pow (by decide) D
  have hD_pows3 : D ^ 3 ≤ D ^ 5 := Nat.pow_le_pow_right hD1 (by decide)
  have hD_pows4 : D ^ 4 ≤ D ^ 5 := Nat.pow_le_pow_right hD1 (by decide)
  have hD_pows0 : 1 ≤ D ^ 5 := Nat.pow_pos hD1
  nlinarith only [hfo_eq, hbase_len, hder_norm, hact_norm, hrules_norm, hnum_len, htab_norm,
    hD_pows1, hD_pows3, hD_pows4, hD_pows0]

end Papers.arxiv_2203_09361
