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

public import Papers.arxiv_2203_09361.HornSROIQUpperAut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Polynomial-Time Computability for Walk Summaries and `chainEdgeCheckB`

Proves `ComputableInPolyTime` for `downLoopB`, `subToRootB`, `rootToSubB`, `rootToRootB`,
and `chainEdgeCheckB` (with shared indexing helper `poly_quadIdx`).
-/

public section

namespace Papers.arxiv_2203_09361

open Turing.MultiTapeTM

/-! ### Small Indexing & Edge Helpers -/

theorem poly_epsEdge {γ : Type} {e : γ ↪ List Bool}
    {fA : γ → RoleNFA} {fp1 fp2 : γ → ℕ}
    (hA : ComputableInPolyTime fA e encRoleNFA)
    (hp1 : ComputableInPolyTime fp1 e encUnary)
    (hp2 : ComputableInPolyTime fp2 e encUnary) :
    ComputableInPolyTime (fun x => (fA x).edges.contains (fp1 x, none, fp2 x)) e encBool :=
  poly_list_contains (poly_nfa_edges.comp hA)
    (hp1.prod ((ComputableInPolyTime.const (encOut := encOption encNat) none).prod hp2))

theorem poly_triIdx {γ : Type} {e : γ ↪ List Bool}
    {fa fB fb fC fc : γ → ℕ}
    (ha : ComputableInPolyTime fa e encUnary) (hB : ComputableInPolyTime fB e encUnary)
    (hb : ComputableInPolyTime fb e encUnary) (hC : ComputableInPolyTime fC e encUnary)
    (hc : ComputableInPolyTime fc e encUnary) :
    ComputableInPolyTime (fun x => (fa x * fB x + fb x) * fC x + fc x) e encUnary :=
  ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' ha hB) hb) hC) hc

theorem poly_quadIdx {γ : Type} {e : γ ↪ List Bool}
    {fa fB fb fC fc fD fd : γ → ℕ}
    (ha : ComputableInPolyTime fa e encUnary) (hB : ComputableInPolyTime fB e encUnary)
    (hb : ComputableInPolyTime fb e encUnary) (hC : ComputableInPolyTime fC e encUnary)
    (hc : ComputableInPolyTime fc e encUnary) (hD : ComputableInPolyTime fD e encUnary)
    (hd : ComputableInPolyTime fd e encUnary) :
    ComputableInPolyTime (fun x => ((fa x * fB x + fb x) * fC x + fc x) * fD x + fd x)
      e encUnary :=
  ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (poly_triIdx ha hB hb hC hc) hD) hd

theorem poly_edgeDownB' {γ : Type} {e : γ ↪ List Bool}
    {fc : γ → AutCtx} {fA : γ → RoleNFA} {fR fp1 fp2 : γ → ℕ}
    (hc : ComputableInPolyTime fc e encAutCtx) (hA : ComputableInPolyTime fA e encRoleNFA)
    (hR : ComputableInPolyTime fR e encUnary) (hp1 : ComputableInPolyTime fp1 e encUnary)
    (hp2 : ComputableInPolyTime fp2 e encUnary) :
    ComputableInPolyTime (fun x => edgeDownB (fc x).1.1 (fA x) (fR x) (fp1 x) (fp2 x))
      e encBool :=
  poly_edgeDownB.comp (((poly_autT.comp hc).prod hA).prod (hR.prod (hp1.prod hp2)))

theorem poly_edgeUpB' {γ : Type} {e : γ ↪ List Bool}
    {fc : γ → AutCtx} {fA : γ → RoleNFA} {fR fp1 fp2 : γ → ℕ}
    (hc : ComputableInPolyTime fc e encAutCtx) (hA : ComputableInPolyTime fA e encRoleNFA)
    (hR : ComputableInPolyTime fR e encUnary) (hp1 : ComputableInPolyTime fp1 e encUnary)
    (hp2 : ComputableInPolyTime fp2 e encUnary) :
    ComputableInPolyTime (fun x => edgeUpB (fc x).1.1 (fc x).2.1 (fA x) (fR x) (fp1 x) (fp2 x))
      e encBool :=
  poly_edgeUpB.comp ((((poly_autT.comp hc).prod (poly_autInv.comp hc)).prod hA).prod
    (hR.prod (hp1.prod hp2)))

theorem poly_edgeNamedB' {γ : Type} {e : γ ↪ List Bool}
    {fc : γ → AutCtx} {fA : γ → RoleNFA} {fu1 fu2 fp1 fp2 : γ → ℕ}
    (hc : ComputableInPolyTime fc e encAutCtx) (hA : ComputableInPolyTime fA e encRoleNFA)
    (hu1 : ComputableInPolyTime fu1 e encUnary) (hu2 : ComputableInPolyTime fu2 e encUnary)
    (hp1 : ComputableInPolyTime fp1 e encUnary) (hp2 : ComputableInPolyTime fp2 e encUnary) :
    ComputableInPolyTime
      (fun x => edgeNamedB (fc x).1.1 (satU (fc x).1.2.1 (fc x).1.1.concepts.length (fc x).1.2.2)
        (fc x).2.2.1 (fA x) (fu1 x) (fu2 x) (fp1 x) (fp2 x)) e encBool :=
  poly_edgeNamedB.comp ((hc.prod hA).prod ((hu1.prod hu2).prod (hp1.prod hp2)))

theorem poly_edgeNamedToAnonB' {γ : Type} {e : γ ↪ List Bool}
    {fc : γ → AutCtx} {fA : γ → RoleNFA} {fu1 fY fp1 fp2 : γ → ℕ}
    (hc : ComputableInPolyTime fc e encAutCtx) (hA : ComputableInPolyTime fA e encRoleNFA)
    (hu1 : ComputableInPolyTime fu1 e encUnary) (hY : ComputableInPolyTime fY e encUnary)
    (hp1 : ComputableInPolyTime fp1 e encUnary) (hp2 : ComputableInPolyTime fp2 e encUnary) :
    ComputableInPolyTime
      (fun x => edgeNamedToAnonB (fc x).1.1 (fc x).1.2.1
        (satU (fc x).1.2.1 (fc x).1.1.concepts.length (fc x).1.2.2) (fc x).2.1 (fc x).2.2.1
        (fA x) (fu1 x) (fY x) (fp1 x) (fp2 x)) e encBool :=
  poly_edgeNamedToAnonB.comp ((hc.prod hA).prod ((hu1.prod hY).prod (hp1.prod hp2)))

theorem poly_mStepB' {γ : Type} {e : γ ↪ List Bool}
    {fc : γ → AutCtx} {fi1 fi2 : γ → ℕ}
    (hc : ComputableInPolyTime fc e encAutCtx)
    (hi1 : ComputableInPolyTime fi1 e encUnary) (hi2 : ComputableInPolyTime fi2 e encUnary) :
    ComputableInPolyTime
      (fun x => mStepB (fc x).1.1 (fc x).1.2.1 (fc x).1.2.2 (fc x).2.1 (fc x).2.2.1 (fc x).2.2.2
        (fi1 x) (fi2 x)) e encBool :=
  poly_mStepB.comp (hc.prod (hi1.prod hi2))

private theorem poly_mapRange_bits {α : Type} {eIn : α ↪ List Bool}
    {V0 : α → ℕ} {cell : (α × List Bool) × ℕ → Bool}
    (hV0 : ComputableInPolyTime V0 eIn encUnary)
    (hcell : ComputableInPolyTime cell (encPair (encPair eIn encBits) encUnary) encBool) :
    ComputableInPolyTime
      (fun q : α × List Bool => (List.range (V0 q.1)).map fun flat => cell (q, flat))
      (encPair eIn encBits) encBits :=
  ((bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.mapWith hcell ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (hV0.comp (ComputableInPolyTime.fst _ _))))).of_enc_eq
    fun _ => by congr 1

/-! ### `poly_downLoopB` -/

theorem poly_downLoopB :
    ComputableInPolyTime
      (fun p : AutCtx × RoleNFA =>
        downLoopB p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
      (encPair encAutCtx encRoleNFA) encBits := by
  let ePar := encPair encAutCtx encRoleNFA
  have hc0 : ComputableInPolyTime (fun p : AutCtx × RoleNFA => p.1) ePar encAutCtx :=
    ComputableInPolyTime.fst _ _
  have hA0 : ComputableInPolyTime (fun p : AutCtx × RoleNFA => p.2) ePar encRoleNFA :=
    ComputableInPolyTime.snd _ _
  have hq0 := poly_nfa_numStates.comp hA0
  have hV0 := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' (poly_autNumMS.comp hc0) hq0) hq0
  let eStep := encPair ePar encBits
  let eCell := encPair eStep encUnary
  have hcC : ComputableInPolyTime (fun q : ((AutCtx × RoleNFA) × List Bool) × ℕ => q.1.1.1)
      eCell encAutCtx :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _))
  have hAC : ComputableInPolyTime (fun q : ((AutCtx × RoleNFA) × List Bool) × ℕ => q.1.1.2)
      eCell encRoleNFA :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _))
  have hcurC : ComputableInPolyTime (fun q : ((AutCtx × RoleNFA) × List Bool) × ℕ => q.1.2)
      eCell encBits :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hcodeC : ComputableInPolyTime (fun q : ((AutCtx × RoleNFA) × List Bool) × ℕ => q.2)
      eCell encUnary := ComputableInPolyTime.snd _ _
  have hqC := poly_nfa_numStates.comp hAC
  have hqqC := ComputableInPolyTime.unary_mul' hqC hqC
  have hidxC := ComputableInPolyTime.unary_div' hcodeC hqqC
  have hp1C := ComputableInPolyTime.unary_div' (ComputableInPolyTime.unary_mod' hcodeC hqqC) hqC
  have hp2C := ComputableInPolyTime.unary_mod' hcodeC hqC
  -- Branch 3: transitivity over `pm`
  have hbr3 : ComputableInPolyTime
      (fun q : ((AutCtx × RoleNFA) × List Bool) × ℕ =>
        let qs := q.1.1.2.numStates
        let idx := q.2 / (qs * qs); let p₁ := (q.2 % (qs * qs)) / qs; let p₂ := q.2 % qs
        (List.range qs).any fun pm =>
          q.1.2.getD ((idx * qs + p₁) * qs + pm) false &&
          q.1.2.getD ((idx * qs + pm) * qs + p₂) false) eCell encBool := by
    let eQ := encPair eCell encUnary
    have hf := ComputableInPolyTime.fst eCell encUnary
    have hpm := ComputableInPolyTime.snd eCell encUnary
    have hcur := hcurC.comp hf; have hq := hqC.comp hf
    have hidx := hidxC.comp hf; have hp1 := hp1C.comp hf; have hp2 := hp2C.comp hf
    exact ComputableInPolyTime.anyWith
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bitsGetDWithInput hcur (poly_triIdx hidx hq hp1 hq hpm) false)
        (ComputableInPolyTime.bitsGetDWithInput hcur (poly_triIdx hidx hq hpm hq hp2) false))
      ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hqC)
  -- Branch 4: step to child `idx₂`, `q₁`, `q₂`
  have hbr4 : ComputableInPolyTime
      (fun q : ((AutCtx × RoleNFA) × List Bool) × ℕ =>
        let c := q.1.1.1; let A := q.1.1.2; let qs := A.numStates
        let numR := c.2.2.2.length; let twoM := satTwoM c.1.1.concepts.length c.1.2.2
        let twoN := satTwoN c.1.1.roles.length c.1.2.2; let M := numMS numR twoM twoN
        let idx := q.2 / (qs * qs); let p₁ := (q.2 % (qs * qs)) / qs; let p₂ := q.2 % qs
        (List.range M).any fun idx₂ =>
          mStepB c.1.1 c.1.2.1 c.1.2.2 c.2.1 c.2.2.1 c.2.2.2 idx idx₂ &&
          let R' := msRMask numR twoM twoN idx₂
          (List.range qs).any fun q₁ =>
            edgeDownB c.1.1 A R' p₁ q₁ &&
            (List.range qs).any fun q₂ =>
              q.1.2.getD ((idx₂ * qs + q₁) * qs + q₂) false &&
              edgeUpB c.1.1 c.2.1 A R' q₂ p₂) eCell encBool := by
    let eI2 := encPair eCell encUnary
    let eQ1 := encPair eI2 encUnary
    let eQ2 := encPair eQ1 encUnary
    have hq2 : ComputableInPolyTime
        (fun x : (((((AutCtx × RoleNFA) × List Bool) × ℕ) × ℕ) × ℕ) × ℕ =>
          let c := x.1.1.1.1.1.1; let A := x.1.1.1.1.1.2; let qs := A.numStates
          let R' := msRMask c.2.2.2.length (satTwoM c.1.1.concepts.length c.1.2.2)
            (satTwoN c.1.1.roles.length c.1.2.2) x.1.1.2
          let p₂ := x.1.1.1.2 % qs
          x.1.1.1.1.2.getD ((x.1.1.2 * qs + x.1.2) * qs + x.2) false &&
          edgeUpB c.1.1 c.2.1 A R' x.2 p₂) eQ2 encBool := by
      have hf2 := ComputableInPolyTime.fst eQ1 encUnary
      have hf1 := (ComputableInPolyTime.fst eI2 encUnary).comp hf2
      have hf0 := (ComputableInPolyTime.fst eCell encUnary).comp hf1
      have hc := hcC.comp hf0; have hA := hAC.comp hf0; have hcur := hcurC.comp hf0
      have hq := hqC.comp hf0; have hp2 := hp2C.comp hf0
      have hi2 := (ComputableInPolyTime.snd eCell encUnary).comp hf1
      have hq1 := (ComputableInPolyTime.snd eI2 encUnary).comp hf2
      have hq2v := ComputableInPolyTime.snd eQ1 encUnary
      have hR' := poly_msRMask (poly_autNumR.comp hc) (poly_autTwoM.comp hc)
        (poly_autTwoN.comp hc) hi2
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bitsGetDWithInput hcur (poly_triIdx hi2 hq hq1 hq hq2v) false)
        (poly_edgeUpB' hc hA hR' hq2v hp2)
    have hq1 : ComputableInPolyTime
        (fun x : ((((AutCtx × RoleNFA) × List Bool) × ℕ) × ℕ) × ℕ =>
          let c := x.1.1.1.1.1; let A := x.1.1.1.1.2; let qs := A.numStates
          let R' := msRMask c.2.2.2.length (satTwoM c.1.1.concepts.length c.1.2.2)
            (satTwoN c.1.1.roles.length c.1.2.2) x.1.2
          let p₁ := (x.1.1.2 % (qs * qs)) / qs; let p₂ := x.1.1.2 % qs
          edgeDownB c.1.1 A R' p₁ x.2 &&
          (List.range qs).any fun q₂ =>
            x.1.1.1.2.getD ((x.1.2 * qs + x.2) * qs + q₂) false &&
            edgeUpB c.1.1 c.2.1 A R' q₂ p₂) eQ1 encBool := by
      have hf1 := ComputableInPolyTime.fst eI2 encUnary
      have hf0 := (ComputableInPolyTime.fst eCell encUnary).comp hf1
      have hc := hcC.comp hf0; have hA := hAC.comp hf0; have hq := hqC.comp hf0
      have hp1 := hp1C.comp hf0
      have hi2 := (ComputableInPolyTime.snd eCell encUnary).comp hf1
      have hq1v := ComputableInPolyTime.snd eI2 encUnary
      have hR' := poly_msRMask (poly_autNumR.comp hc) (poly_autTwoM.comp hc)
        (poly_autTwoN.comp hc) hi2
      exact ComputableInPolyTime.bool_and' (poly_edgeDownB' hc hA hR' hp1 hq1v)
        (ComputableInPolyTime.anyWith hq2 ComputableInPolyTime.id'
          (ComputableInPolyTime.range.comp hq))
    have hi2 : ComputableInPolyTime
        (fun x : (((AutCtx × RoleNFA) × List Bool) × ℕ) × ℕ =>
          let c := x.1.1.1.1; let A := x.1.1.1.2; let qs := A.numStates
          let idx := x.1.2 / (qs * qs); let p₁ := (x.1.2 % (qs * qs)) / qs; let p₂ := x.1.2 % qs
          let R' := msRMask c.2.2.2.length (satTwoM c.1.1.concepts.length c.1.2.2)
            (satTwoN c.1.1.roles.length c.1.2.2) x.2
          mStepB c.1.1 c.1.2.1 c.1.2.2 c.2.1 c.2.2.1 c.2.2.2 idx x.2 &&
          (List.range qs).any fun q₁ =>
            edgeDownB c.1.1 A R' p₁ q₁ &&
            (List.range qs).any fun q₂ =>
              x.1.1.2.getD ((x.2 * qs + q₁) * qs + q₂) false &&
              edgeUpB c.1.1 c.2.1 A R' q₂ p₂) eI2 encBool := by
      have hf0 := ComputableInPolyTime.fst eCell encUnary
      have hc := hcC.comp hf0; have hq := hqC.comp hf0; have hidx := hidxC.comp hf0
      have hi2v := ComputableInPolyTime.snd eCell encUnary
      exact ComputableInPolyTime.bool_and' (poly_mStepB' hc hidx hi2v)
        (ComputableInPolyTime.anyWith hq1 ComputableInPolyTime.id'
          (ComputableInPolyTime.range.comp hq))
    exact ComputableInPolyTime.anyWith hi2 ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (poly_autNumMS.comp hcC))
  have hcell := ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_or' (ComputableInPolyTime.unary_beq hp1C hp2C)
        (poly_epsEdge hAC hp1C hp2C)) hbr3) hbr4
  have hstep : ComputableInPolyTime
      (fun q : (AutCtx × RoleNFA) × List Bool =>
        let c := q.1.1; let A := q.1.2; let qs := A.numStates
        let numR := c.2.2.2.length; let twoM := satTwoM c.1.1.concepts.length c.1.2.2
        let twoN := satTwoN c.1.1.roles.length c.1.2.2; let M := numMS numR twoM twoN
        let V := M * qs * qs
        (List.range V).map fun code =>
          let idx := code / (qs * qs); let p₁ := (code % (qs * qs)) / qs; let p₂ := code % qs
          (p₁ == p₂) || A.edges.contains (p₁, none, p₂) ||
          (List.range qs).any (fun pm =>
            q.2.getD ((idx * qs + p₁) * qs + pm) false &&
            q.2.getD ((idx * qs + pm) * qs + p₂) false) ||
          (List.range M).any (fun idx₂ =>
            mStepB c.1.1 c.1.2.1 c.1.2.2 c.2.1 c.2.2.1 c.2.2.2 idx idx₂ &&
            let R' := msRMask numR twoM twoN idx₂
            (List.range qs).any fun q₁ =>
              edgeDownB c.1.1 A R' p₁ q₁ &&
              (List.range qs).any fun q₂ =>
                q.2.getD ((idx₂ * qs + q₁) * qs + q₂) false &&
                edgeUpB c.1.1 c.2.1 A R' q₂ p₂)) eStep encBits :=
    poly_mapRange_bits hV0 hcell
  exact (poly_boolFixpoint ComputableInPolyTime.id' hV0 hstep).of_enc_eq fun _ => by congr 1

/-! ### `poly_subToRootB` -/

theorem poly_subToRootB :
    ComputableInPolyTime
      (fun p : (AutCtx × RoleNFA) × List Bool =>
        subToRootB p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2 p.1.2 p.2)
      (encPair (encPair encAutCtx encRoleNFA) encBits) encBits := by
  let ePar := encPair (encPair encAutCtx encRoleNFA) encBits
  have hc0 : ComputableInPolyTime (fun p : (AutCtx × RoleNFA) × List Bool => p.1.1)
      ePar encAutCtx := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hA0 : ComputableInPolyTime (fun p : (AutCtx × RoleNFA) × List Bool => p.1.2)
      ePar encRoleNFA := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hdl0 : ComputableInPolyTime (fun p : (AutCtx × RoleNFA) × List Bool => p.2)
      ePar encBits := ComputableInPolyTime.snd _ _
  have hq0 := poly_nfa_numStates.comp hA0
  have hV0 := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (poly_autNumMS.comp hc0) hq0) (poly_autNumR.comp hc0)) hq0
  let eStep := encPair ePar encBits
  let eCell := encPair eStep encUnary
  have hfP : ComputableInPolyTime
      (fun q : (((AutCtx × RoleNFA) × List Bool) × List Bool) × ℕ => q.1.1) eCell ePar :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hcC := hc0.comp hfP; have hAC := hA0.comp hfP; have hdlC := hdl0.comp hfP
  have hcurC : ComputableInPolyTime
      (fun q : (((AutCtx × RoleNFA) × List Bool) × List Bool) × ℕ => q.1.2) eCell encBits :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hcodeC : ComputableInPolyTime
      (fun q : (((AutCtx × RoleNFA) × List Bool) × List Bool) × ℕ => q.2) eCell encUnary :=
    ComputableInPolyTime.snd _ _
  have hqC := poly_nfa_numStates.comp hAC
  have hnumRC := poly_autNumR.comp hcC
  have hp2C := ComputableInPolyTime.unary_mod' hcodeC hqC
  have hc1C := ComputableInPolyTime.unary_div' hcodeC hqC
  have hr2C := ComputableInPolyTime.unary_mod' hc1C hnumRC
  have hc2C := ComputableInPolyTime.unary_div' hc1C hnumRC
  have hp1C := ComputableInPolyTime.unary_mod' hc2C hqC
  have hidxC := ComputableInPolyTime.unary_div' hc2C hqC
  -- Branch 1: `idx == r₂ && dl[...] `
  have hbr1 := ComputableInPolyTime.bool_and' (ComputableInPolyTime.unary_beq hidxC hr2C)
    (ComputableInPolyTime.bitsGetDWithInput hdlC (poly_triIdx hidxC hqC hp1C hqC hp2C) false)
  -- Branch 2: `numR ≤ idx && ∃ p', dl[...] && edgeNamedB ...`
  have hbr2 : ComputableInPolyTime
      (fun q : (((AutCtx × RoleNFA) × List Bool) × List Bool) × ℕ =>
        let c := q.1.1.1.1; let A := q.1.1.1.2; let qs := A.numStates
        let numR := c.2.2.2.length; let twoM := satTwoM c.1.1.concepts.length c.1.2.2
        let U := satU c.1.2.1 c.1.1.concepts.length c.1.2.2
        let p₂ := q.2 % qs; let c1 := q.2 / qs; let r₂ := c1 % numR
        let c2 := c1 / numR; let p₁ := c2 % qs; let idx := c2 / qs
        decide (numR ≤ idx) &&
        (List.range qs).any fun p' =>
          q.1.1.2.getD ((idx * qs + p₁) * qs + p') false &&
          edgeNamedB c.1.1 U c.2.2.1 A (c.1.2.1 + msYMask numR twoM idx)
            (c.2.2.2.getD r₂ 0) p' p₂) eCell encBool := by
    have hbody : ComputableInPolyTime
        (fun x : ((((AutCtx × RoleNFA) × List Bool) × List Bool) × ℕ) × ℕ =>
          let c := x.1.1.1.1.1; let A := x.1.1.1.1.2; let qs := A.numStates
          let numR := c.2.2.2.length; let twoM := satTwoM c.1.1.concepts.length c.1.2.2
          let U := satU c.1.2.1 c.1.1.concepts.length c.1.2.2
          let p₂ := x.1.2 % qs; let c1 := x.1.2 / qs; let r₂ := c1 % numR
          let c2 := c1 / numR; let p₁ := c2 % qs; let idx := c2 / qs
          x.1.1.1.2.getD ((idx * qs + p₁) * qs + x.2) false &&
          edgeNamedB c.1.1 U c.2.2.1 A (c.1.2.1 + msYMask numR twoM idx)
            (c.2.2.2.getD r₂ 0) x.2 p₂) (encPair eCell encUnary) encBool := by
      have hf := ComputableInPolyTime.fst eCell encUnary
      have hp' := ComputableInPolyTime.snd eCell encUnary
      have hc := hcC.comp hf; have hA := hAC.comp hf; have hdl := hdlC.comp hf
      have hq := hqC.comp hf; have hidx := hidxC.comp hf
      have hp1 := hp1C.comp hf; have hr2 := hr2C.comp hf; have hp2 := hp2C.comp hf
      have hu1 := ComputableInPolyTime.unary_add' (poly_autKO.comp hc)
        (poly_msYMask (poly_autNumR.comp hc) (poly_autTwoM.comp hc) hidx)
      have hu2 := ComputableInPolyTime.listGetDWithInput (poly_autRoots.comp hc) hr2 0
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bitsGetDWithInput hdl (poly_triIdx hidx hq hp1 hq hp') false)
        (poly_edgeNamedB' hc hA hu1 hu2 hp' hp2)
    exact ComputableInPolyTime.bool_and' (poly_unary_le' hnumRC hidxC)
      (ComputableInPolyTime.anyWith hbody ComputableInPolyTime.id'
        (ComputableInPolyTime.range.comp hqC))
  -- Branch 3: child `idx₂`, `p'`, `q₁`
  have hbr3 : ComputableInPolyTime
      (fun q : (((AutCtx × RoleNFA) × List Bool) × List Bool) × ℕ =>
        let c := q.1.1.1.1; let A := q.1.1.1.2; let qs := A.numStates
        let numR := c.2.2.2.length; let twoM := satTwoM c.1.1.concepts.length c.1.2.2
        let twoN := satTwoN c.1.1.roles.length c.1.2.2; let M := numMS numR twoM twoN
        let p₂ := q.2 % qs; let c1 := q.2 / qs; let r₂ := c1 % numR
        let c2 := c1 / numR; let p₁ := c2 % qs; let idx := c2 / qs
        (List.range M).any fun idx₂ =>
          mStepB c.1.1 c.1.2.1 c.1.2.2 c.2.1 c.2.2.1 c.2.2.2 idx idx₂ &&
          let R' := msRMask numR twoM twoN idx₂
          (List.range qs).any fun p' =>
            q.1.1.2.getD ((idx * qs + p₁) * qs + p') false &&
            (List.range qs).any fun q₁ =>
              edgeDownB c.1.1 A R' p' q₁ &&
              q.1.2.getD (((idx₂ * qs + q₁) * numR + r₂) * qs + p₂) false) eCell encBool := by
    let eI2 := encPair eCell encUnary
    let eP' := encPair eI2 encUnary
    let eQ1 := encPair eP' encUnary
    have hq1 : ComputableInPolyTime
        (fun x : ((((((AutCtx × RoleNFA) × List Bool) × List Bool) × ℕ) × ℕ) × ℕ) × ℕ =>
          let c := x.1.1.1.1.1.1.1; let A := x.1.1.1.1.1.1.2; let qs := A.numStates
          let numR := c.2.2.2.length
          let R' := msRMask numR
            (satTwoM c.1.1.concepts.length c.1.2.2) (satTwoN c.1.1.roles.length c.1.2.2) x.1.1.2
          let p₂ := x.1.1.1.2 % qs; let r₂ := (x.1.1.1.2 / qs) % numR
          edgeDownB c.1.1 A R' x.1.2 x.2 &&
          x.1.1.1.1.2.getD (((x.1.1.2 * qs + x.2) * numR + r₂) * qs + p₂) false) eQ1 encBool := by
      have hf2 := ComputableInPolyTime.fst eP' encUnary
      have hf1 := (ComputableInPolyTime.fst eI2 encUnary).comp hf2
      have hf0 := (ComputableInPolyTime.fst eCell encUnary).comp hf1
      have hc := hcC.comp hf0; have hA := hAC.comp hf0; have hcur := hcurC.comp hf0
      have hq := hqC.comp hf0; have hnumR := hnumRC.comp hf0
      have hr2 := hr2C.comp hf0; have hp2 := hp2C.comp hf0
      have hi2 := (ComputableInPolyTime.snd eCell encUnary).comp hf1
      have hp' := (ComputableInPolyTime.snd eI2 encUnary).comp hf2
      have hq1v := ComputableInPolyTime.snd eP' encUnary
      have hR' := poly_msRMask hnumR (poly_autTwoM.comp hc) (poly_autTwoN.comp hc) hi2
      exact ComputableInPolyTime.bool_and' (poly_edgeDownB' hc hA hR' hp' hq1v)
        (ComputableInPolyTime.bitsGetDWithInput hcur
          (poly_quadIdx hi2 hq hq1v hnumR hr2 hq hp2) false)
    have hp' : ComputableInPolyTime
        (fun x : (((((AutCtx × RoleNFA) × List Bool) × List Bool) × ℕ) × ℕ) × ℕ =>
          let c := x.1.1.1.1.1.1; let A := x.1.1.1.1.1.2; let qs := A.numStates
          let numR := c.2.2.2.length
          let R' := msRMask numR
            (satTwoM c.1.1.concepts.length c.1.2.2) (satTwoN c.1.1.roles.length c.1.2.2) x.1.2
          let p₂ := x.1.1.2 % qs; let c1 := x.1.1.2 / qs; let r₂ := c1 % numR
          let c2 := c1 / numR; let p₁ := c2 % qs; let idx := c2 / qs
          x.1.1.1.1.2.getD ((idx * qs + p₁) * qs + x.2) false &&
          (List.range qs).any fun q₁ =>
            edgeDownB c.1.1 A R' x.2 q₁ &&
            x.1.1.1.2.getD (((x.1.2 * qs + q₁) * numR + r₂) * qs + p₂) false) eP' encBool := by
      have hf1 := ComputableInPolyTime.fst eI2 encUnary
      have hf0 := (ComputableInPolyTime.fst eCell encUnary).comp hf1
      have hdl := hdlC.comp hf0; have hq := hqC.comp hf0
      have hidx := hidxC.comp hf0; have hp1 := hp1C.comp hf0
      have hp'v := ComputableInPolyTime.snd eI2 encUnary
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bitsGetDWithInput hdl (poly_triIdx hidx hq hp1 hq hp'v) false)
        (ComputableInPolyTime.anyWith hq1 ComputableInPolyTime.id'
          (ComputableInPolyTime.range.comp hq))
    have hi2 : ComputableInPolyTime
        (fun x : ((((AutCtx × RoleNFA) × List Bool) × List Bool) × ℕ) × ℕ =>
          let c := x.1.1.1.1.1; let A := x.1.1.1.1.2; let qs := A.numStates
          let numR := c.2.2.2.length
          let R' := msRMask numR
            (satTwoM c.1.1.concepts.length c.1.2.2) (satTwoN c.1.1.roles.length c.1.2.2) x.2
          let p₂ := x.1.2 % qs; let c1 := x.1.2 / qs; let r₂ := c1 % numR
          let c2 := c1 / numR; let p₁ := c2 % qs; let idx := c2 / qs
          mStepB c.1.1 c.1.2.1 c.1.2.2 c.2.1 c.2.2.1 c.2.2.2 idx x.2 &&
          (List.range qs).any fun p' =>
            x.1.1.1.2.getD ((idx * qs + p₁) * qs + p') false &&
            (List.range qs).any fun q₁ =>
              edgeDownB c.1.1 A R' p' q₁ &&
              x.1.1.2.getD (((x.2 * qs + q₁) * numR + r₂) * qs + p₂) false) eI2 encBool := by
      have hf0 := ComputableInPolyTime.fst eCell encUnary
      have hc := hcC.comp hf0; have hq := hqC.comp hf0; have hidx := hidxC.comp hf0
      have hi2v := ComputableInPolyTime.snd eCell encUnary
      exact ComputableInPolyTime.bool_and' (poly_mStepB' hc hidx hi2v)
        (ComputableInPolyTime.anyWith hp' ComputableInPolyTime.id'
          (ComputableInPolyTime.range.comp hq))
    exact ComputableInPolyTime.anyWith hi2 ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (poly_autNumMS.comp hcC))
  -- Branch 4: epsilon step at end
  have hbr4 : ComputableInPolyTime
      (fun q : (((AutCtx × RoleNFA) × List Bool) × List Bool) × ℕ =>
        let c := q.1.1.1.1; let A := q.1.1.1.2; let qs := A.numStates; let numR := c.2.2.2.length
        let p₂ := q.2 % qs; let c1 := q.2 / qs; let r₂ := c1 % numR
        let c2 := c1 / numR; let p₁ := c2 % qs; let idx := c2 / qs
        (List.range qs).any fun p' =>
          q.1.2.getD (((idx * qs + p₁) * numR + r₂) * qs + p') false &&
          A.edges.contains (p', none, p₂)) eCell encBool := by
    have hbody : ComputableInPolyTime
        (fun x : ((((AutCtx × RoleNFA) × List Bool) × List Bool) × ℕ) × ℕ =>
          let c := x.1.1.1.1.1; let A := x.1.1.1.1.2; let qs := A.numStates
          let numR := c.2.2.2.length
          let p₂ := x.1.2 % qs; let c1 := x.1.2 / qs; let r₂ := c1 % numR
          let c2 := c1 / numR; let p₁ := c2 % qs; let idx := c2 / qs
          x.1.1.2.getD (((idx * qs + p₁) * numR + r₂) * qs + x.2) false &&
          A.edges.contains (x.2, none, p₂)) (encPair eCell encUnary) encBool := by
      have hf := ComputableInPolyTime.fst eCell encUnary
      have hp' := ComputableInPolyTime.snd eCell encUnary
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bitsGetDWithInput (hcurC.comp hf)
          (poly_quadIdx (hidxC.comp hf) (hqC.comp hf) (hp1C.comp hf) (hnumRC.comp hf)
            (hr2C.comp hf) (hqC.comp hf) hp') false)
        (poly_epsEdge (hAC.comp hf) hp' (hp2C.comp hf))
    exact ComputableInPolyTime.anyWith hbody ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hqC)
  have hcell := ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_or' hbr1 hbr2) hbr3) hbr4
  have hstep : ComputableInPolyTime
      (fun q : ((AutCtx × RoleNFA) × List Bool) × List Bool =>
        let c := q.1.1.1; let A := q.1.1.2; let qs := A.numStates; let numR := c.2.2.2.length
        let twoM := satTwoM c.1.1.concepts.length c.1.2.2
        let twoN := satTwoN c.1.1.roles.length c.1.2.2
        let U := satU c.1.2.1 c.1.1.concepts.length c.1.2.2; let M := numMS numR twoM twoN
        let V := M * qs * numR * qs
        (List.range V).map fun code =>
          let p₂ := code % qs; let c1 := code / qs; let r₂ := c1 % numR
          let c2 := c1 / numR; let p₁ := c2 % qs; let idx := c2 / qs
          ((idx == r₂) && q.1.2.getD ((idx * qs + p₁) * qs + p₂) false) ||
          (decide (numR ≤ idx) &&
            (List.range qs).any fun p' =>
              q.1.2.getD ((idx * qs + p₁) * qs + p') false &&
              edgeNamedB c.1.1 U c.2.2.1 A (c.1.2.1 + msYMask numR twoM idx)
                (c.2.2.2.getD r₂ 0) p' p₂) ||
          ((List.range M).any fun idx₂ =>
            mStepB c.1.1 c.1.2.1 c.1.2.2 c.2.1 c.2.2.1 c.2.2.2 idx idx₂ &&
            let R' := msRMask numR twoM twoN idx₂
            (List.range qs).any fun p' =>
              q.1.2.getD ((idx * qs + p₁) * qs + p') false &&
              (List.range qs).any fun q₁ =>
                edgeDownB c.1.1 A R' p' q₁ &&
                q.2.getD (((idx₂ * qs + q₁) * numR + r₂) * qs + p₂) false) ||
          (List.range qs).any fun p' =>
            q.2.getD (((idx * qs + p₁) * numR + r₂) * qs + p') false &&
            A.edges.contains (p', none, p₂)) eStep encBits :=
    poly_mapRange_bits hV0 hcell
  exact (poly_boolFixpoint ComputableInPolyTime.id' hV0 hstep).of_enc_eq fun _ => by congr 1

/-! ### `poly_rootToSubB` -/

theorem poly_rootToSubB :
    ComputableInPolyTime
      (fun p : (AutCtx × RoleNFA) × List Bool =>
        rootToSubB p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2 p.1.2 p.2)
      (encPair (encPair encAutCtx encRoleNFA) encBits) encBits := by
  let ePar := encPair (encPair encAutCtx encRoleNFA) encBits
  have hc0 : ComputableInPolyTime (fun p : (AutCtx × RoleNFA) × List Bool => p.1.1)
      ePar encAutCtx := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hA0 : ComputableInPolyTime (fun p : (AutCtx × RoleNFA) × List Bool => p.1.2)
      ePar encRoleNFA := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hdl0 : ComputableInPolyTime (fun p : (AutCtx × RoleNFA) × List Bool => p.2)
      ePar encBits := ComputableInPolyTime.snd _ _
  have hq0 := poly_nfa_numStates.comp hA0
  have hV0 := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (poly_autNumR.comp hc0) hq0) (poly_autNumMS.comp hc0)) hq0
  let eStep := encPair ePar encBits
  let eCell := encPair eStep encUnary
  have hfP : ComputableInPolyTime
      (fun q : (((AutCtx × RoleNFA) × List Bool) × List Bool) × ℕ => q.1.1) eCell ePar :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hcC := hc0.comp hfP; have hAC := hA0.comp hfP; have hdlC := hdl0.comp hfP
  have hcurC : ComputableInPolyTime
      (fun q : (((AutCtx × RoleNFA) × List Bool) × List Bool) × ℕ => q.1.2) eCell encBits :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hcodeC : ComputableInPolyTime
      (fun q : (((AutCtx × RoleNFA) × List Bool) × List Bool) × ℕ => q.2) eCell encUnary :=
    ComputableInPolyTime.snd _ _
  have hqC := poly_nfa_numStates.comp hAC
  have hMC := poly_autNumMS.comp hcC
  have hnumRC := poly_autNumR.comp hcC
  have hp2C := ComputableInPolyTime.unary_mod' hcodeC hqC
  have hc1C := ComputableInPolyTime.unary_div' hcodeC hqC
  have hidxC := ComputableInPolyTime.unary_mod' hc1C hMC
  have hc2C := ComputableInPolyTime.unary_div' hc1C hMC
  have hp1C := ComputableInPolyTime.unary_mod' hc2C hqC
  have hr1C := ComputableInPolyTime.unary_div' hc2C hqC
  -- Branch 1: `idx == r₁ && dl[...]`
  have hbr1 := ComputableInPolyTime.bool_and' (ComputableInPolyTime.unary_beq hidxC hr1C)
    (ComputableInPolyTime.bitsGetDWithInput hdlC (poly_triIdx hidxC hqC hp1C hqC hp2C) false)
  -- Branch 2: epsilon step at start
  have hbr2 : ComputableInPolyTime
      (fun q : (((AutCtx × RoleNFA) × List Bool) × List Bool) × ℕ =>
        let c := q.1.1.1.1; let A := q.1.1.1.2; let qs := A.numStates
        let M := numMS c.2.2.2.length (satTwoM c.1.1.concepts.length c.1.2.2)
          (satTwoN c.1.1.roles.length c.1.2.2)
        let p₂ := q.2 % qs; let c1 := q.2 / qs; let idx := c1 % M
        let c2 := c1 / M; let p₁ := c2 % qs; let r₁ := c2 / qs
        (List.range qs).any fun p' =>
          A.edges.contains (p₁, none, p') &&
          q.1.2.getD (((r₁ * qs + p') * M + idx) * qs + p₂) false) eCell encBool := by
    have hbody : ComputableInPolyTime
        (fun x : ((((AutCtx × RoleNFA) × List Bool) × List Bool) × ℕ) × ℕ =>
          let c := x.1.1.1.1.1; let A := x.1.1.1.1.2; let qs := A.numStates
          let M := numMS c.2.2.2.length (satTwoM c.1.1.concepts.length c.1.2.2)
            (satTwoN c.1.1.roles.length c.1.2.2)
          let p₂ := x.1.2 % qs; let c1 := x.1.2 / qs; let idx := c1 % M
          let c2 := c1 / M; let p₁ := c2 % qs; let r₁ := c2 / qs
          A.edges.contains (p₁, none, x.2) &&
          x.1.1.2.getD (((r₁ * qs + x.2) * M + idx) * qs + p₂) false)
        (encPair eCell encUnary) encBool := by
      have hf := ComputableInPolyTime.fst eCell encUnary
      have hp' := ComputableInPolyTime.snd eCell encUnary
      exact ComputableInPolyTime.bool_and' (poly_epsEdge (hAC.comp hf) (hp1C.comp hf) hp')
        (ComputableInPolyTime.bitsGetDWithInput (hcurC.comp hf)
          (poly_quadIdx (hr1C.comp hf) (hqC.comp hf) hp' (hMC.comp hf) (hidxC.comp hf)
            (hqC.comp hf) (hp2C.comp hf)) false)
    exact ComputableInPolyTime.anyWith hbody ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hqC)
  -- Branch 3: named-to-anon step
  have hbr3 : ComputableInPolyTime
      (fun q : (((AutCtx × RoleNFA) × List Bool) × List Bool) × ℕ =>
        let c := q.1.1.1.1; let A := q.1.1.1.2; let qs := A.numStates
        let numR := c.2.2.2.length; let twoM := satTwoM c.1.1.concepts.length c.1.2.2
        let twoN := satTwoN c.1.1.roles.length c.1.2.2; let M := numMS numR twoM twoN
        let U := satU c.1.2.1 c.1.1.concepts.length c.1.2.2
        let p₂ := q.2 % qs; let c1 := q.2 / qs; let idx := c1 % M
        let c2 := c1 / M; let p₁ := c2 % qs; let r₁ := c2 / qs
        decide (numR ≤ idx) &&
        (List.range qs).any fun p' =>
          edgeNamedToAnonB c.1.1 c.1.2.1 U c.2.1 c.2.2.1 A (c.2.2.2.getD r₁ 0)
            (msYMask numR twoM idx) p₁ p' &&
          q.1.1.2.getD ((idx * qs + p') * qs + p₂) false) eCell encBool := by
    have hbody : ComputableInPolyTime
        (fun x : ((((AutCtx × RoleNFA) × List Bool) × List Bool) × ℕ) × ℕ =>
          let c := x.1.1.1.1.1; let A := x.1.1.1.1.2; let qs := A.numStates
          let numR := c.2.2.2.length; let twoM := satTwoM c.1.1.concepts.length c.1.2.2
          let twoN := satTwoN c.1.1.roles.length c.1.2.2; let M := numMS numR twoM twoN
          let U := satU c.1.2.1 c.1.1.concepts.length c.1.2.2
          let p₂ := x.1.2 % qs; let c1 := x.1.2 / qs; let idx := c1 % M
          let c2 := c1 / M; let p₁ := c2 % qs; let r₁ := c2 / qs
          edgeNamedToAnonB c.1.1 c.1.2.1 U c.2.1 c.2.2.1 A (c.2.2.2.getD r₁ 0)
            (msYMask numR twoM idx) p₁ x.2 &&
          x.1.1.1.2.getD ((idx * qs + x.2) * qs + p₂) false) (encPair eCell encUnary) encBool := by
      have hf := ComputableInPolyTime.fst eCell encUnary
      have hp' := ComputableInPolyTime.snd eCell encUnary
      have hc := hcC.comp hf; have hA := hAC.comp hf; have hdl := hdlC.comp hf
      have hq := hqC.comp hf; have hidx := hidxC.comp hf
      have hr1 := hr1C.comp hf; have hp1 := hp1C.comp hf; have hp2 := hp2C.comp hf
      have hu1 := ComputableInPolyTime.listGetDWithInput (poly_autRoots.comp hc) hr1 0
      have hY := poly_msYMask (poly_autNumR.comp hc) (poly_autTwoM.comp hc) hidx
      exact ComputableInPolyTime.bool_and' (poly_edgeNamedToAnonB' hc hA hu1 hY hp1 hp')
        (ComputableInPolyTime.bitsGetDWithInput hdl (poly_triIdx hidx hq hp' hq hp2) false)
    exact ComputableInPolyTime.bool_and' (poly_unary_le' hnumRC hidxC)
      (ComputableInPolyTime.anyWith hbody ComputableInPolyTime.id'
        (ComputableInPolyTime.range.comp hqC))
  -- Branch 4: child `idx₂`, `q₂`, `p'`
  have hbr4 : ComputableInPolyTime
      (fun q : (((AutCtx × RoleNFA) × List Bool) × List Bool) × ℕ =>
        let c := q.1.1.1.1; let A := q.1.1.1.2; let qs := A.numStates
        let numR := c.2.2.2.length; let twoM := satTwoM c.1.1.concepts.length c.1.2.2
        let twoN := satTwoN c.1.1.roles.length c.1.2.2; let M := numMS numR twoM twoN
        let p₂ := q.2 % qs; let c1 := q.2 / qs; let idx := c1 % M
        let c2 := c1 / M; let p₁ := c2 % qs; let r₁ := c2 / qs
        (List.range M).any fun idx₂ =>
          mStepB c.1.1 c.1.2.1 c.1.2.2 c.2.1 c.2.2.1 c.2.2.2 idx idx₂ &&
          let R' := msRMask numR twoM twoN idx₂
          (List.range qs).any fun q₂ =>
            q.1.2.getD (((r₁ * qs + p₁) * M + idx₂) * qs + q₂) false &&
            (List.range qs).any fun p' =>
              edgeUpB c.1.1 c.2.1 A R' q₂ p' &&
              q.1.1.2.getD ((idx * qs + p') * qs + p₂) false) eCell encBool := by
    let eI2 := encPair eCell encUnary
    let eQ2 := encPair eI2 encUnary
    let eP' := encPair eQ2 encUnary
    have hp' : ComputableInPolyTime
        (fun x : ((((((AutCtx × RoleNFA) × List Bool) × List Bool) × ℕ) × ℕ) × ℕ) × ℕ =>
          let c := x.1.1.1.1.1.1.1; let A := x.1.1.1.1.1.1.2; let qs := A.numStates
          let numR := c.2.2.2.length; let twoM := satTwoM c.1.1.concepts.length c.1.2.2
          let twoN := satTwoN c.1.1.roles.length c.1.2.2; let M := numMS numR twoM twoN
          let R' := msRMask numR twoM twoN x.1.1.2
          let p₂ := x.1.1.1.2 % qs; let idx := (x.1.1.1.2 / qs) % M
          edgeUpB c.1.1 c.2.1 A R' x.1.2 x.2 &&
          x.1.1.1.1.1.2.getD ((idx * qs + x.2) * qs + p₂) false) eP' encBool := by
      have hf2 := ComputableInPolyTime.fst eQ2 encUnary
      have hf1 := (ComputableInPolyTime.fst eI2 encUnary).comp hf2
      have hf0 := (ComputableInPolyTime.fst eCell encUnary).comp hf1
      have hc := hcC.comp hf0; have hA := hAC.comp hf0; have hdl := hdlC.comp hf0
      have hq := hqC.comp hf0; have hidx := hidxC.comp hf0; have hp2 := hp2C.comp hf0
      have hi2 := (ComputableInPolyTime.snd eCell encUnary).comp hf1
      have hq2 := (ComputableInPolyTime.snd eI2 encUnary).comp hf2
      have hp'v := ComputableInPolyTime.snd eQ2 encUnary
      have hR' := poly_msRMask (poly_autNumR.comp hc) (poly_autTwoM.comp hc)
        (poly_autTwoN.comp hc) hi2
      exact ComputableInPolyTime.bool_and' (poly_edgeUpB' hc hA hR' hq2 hp'v)
        (ComputableInPolyTime.bitsGetDWithInput hdl (poly_triIdx hidx hq hp'v hq hp2) false)
    have hq2 : ComputableInPolyTime
        (fun x : (((((AutCtx × RoleNFA) × List Bool) × List Bool) × ℕ) × ℕ) × ℕ =>
          let c := x.1.1.1.1.1.1; let A := x.1.1.1.1.1.2; let qs := A.numStates
          let numR := c.2.2.2.length; let twoM := satTwoM c.1.1.concepts.length c.1.2.2
          let twoN := satTwoN c.1.1.roles.length c.1.2.2; let M := numMS numR twoM twoN
          let R' := msRMask numR twoM twoN x.1.2
          let p₂ := x.1.1.2 % qs; let c1 := x.1.1.2 / qs; let idx := c1 % M
          let c2 := c1 / M; let p₁ := c2 % qs; let r₁ := c2 / qs
          x.1.1.1.2.getD (((r₁ * qs + p₁) * M + x.1.2) * qs + x.2) false &&
          (List.range qs).any fun p' =>
            edgeUpB c.1.1 c.2.1 A R' x.2 p' &&
            x.1.1.1.1.2.getD ((idx * qs + p') * qs + p₂) false) eQ2 encBool := by
      have hf1 := ComputableInPolyTime.fst eI2 encUnary
      have hf0 := (ComputableInPolyTime.fst eCell encUnary).comp hf1
      have hcur := hcurC.comp hf0; have hq := hqC.comp hf0; have hM := hMC.comp hf0
      have hr1 := hr1C.comp hf0; have hp1 := hp1C.comp hf0
      have hi2 := (ComputableInPolyTime.snd eCell encUnary).comp hf1
      have hq2v := ComputableInPolyTime.snd eI2 encUnary
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bitsGetDWithInput hcur
          (poly_quadIdx hr1 hq hp1 hM hi2 hq hq2v) false)
        (ComputableInPolyTime.anyWith hp' ComputableInPolyTime.id'
          (ComputableInPolyTime.range.comp hq))
    have hi2 : ComputableInPolyTime
        (fun x : ((((AutCtx × RoleNFA) × List Bool) × List Bool) × ℕ) × ℕ =>
          let c := x.1.1.1.1.1; let A := x.1.1.1.1.2; let qs := A.numStates
          let numR := c.2.2.2.length; let twoM := satTwoM c.1.1.concepts.length c.1.2.2
          let twoN := satTwoN c.1.1.roles.length c.1.2.2; let M := numMS numR twoM twoN
          let R' := msRMask numR twoM twoN x.2
          let p₂ := x.1.2 % qs; let c1 := x.1.2 / qs; let idx := c1 % M
          let c2 := c1 / M; let p₁ := c2 % qs; let r₁ := c2 / qs
          mStepB c.1.1 c.1.2.1 c.1.2.2 c.2.1 c.2.2.1 c.2.2.2 idx x.2 &&
          (List.range qs).any fun q₂ =>
            x.1.1.2.getD (((r₁ * qs + p₁) * M + x.2) * qs + q₂) false &&
            (List.range qs).any fun p' =>
              edgeUpB c.1.1 c.2.1 A R' q₂ p' &&
              x.1.1.1.2.getD ((idx * qs + p') * qs + p₂) false) eI2 encBool := by
      have hf0 := ComputableInPolyTime.fst eCell encUnary
      have hc := hcC.comp hf0; have hq := hqC.comp hf0; have hidx := hidxC.comp hf0
      have hi2v := ComputableInPolyTime.snd eCell encUnary
      exact ComputableInPolyTime.bool_and' (poly_mStepB' hc hidx hi2v)
        (ComputableInPolyTime.anyWith hq2 ComputableInPolyTime.id'
          (ComputableInPolyTime.range.comp hq))
    exact ComputableInPolyTime.anyWith hi2 ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hMC)
  have hcell := ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_or' hbr1 hbr2) hbr3) hbr4
  have hstep : ComputableInPolyTime
      (fun q : ((AutCtx × RoleNFA) × List Bool) × List Bool =>
        let c := q.1.1.1; let A := q.1.1.2; let qs := A.numStates; let numR := c.2.2.2.length
        let twoM := satTwoM c.1.1.concepts.length c.1.2.2
        let twoN := satTwoN c.1.1.roles.length c.1.2.2
        let U := satU c.1.2.1 c.1.1.concepts.length c.1.2.2; let M := numMS numR twoM twoN
        let V := numR * qs * M * qs
        (List.range V).map fun code =>
          let p₂ := code % qs; let c1 := code / qs; let idx := c1 % M
          let c2 := c1 / M; let p₁ := c2 % qs; let r₁ := c2 / qs
          ((idx == r₁) && q.1.2.getD ((idx * qs + p₁) * qs + p₂) false) ||
          ((List.range qs).any fun p' =>
            A.edges.contains (p₁, none, p') &&
            q.2.getD (((r₁ * qs + p') * M + idx) * qs + p₂) false) ||
          (decide (numR ≤ idx) &&
            (List.range qs).any fun p' =>
              edgeNamedToAnonB c.1.1 c.1.2.1 U c.2.1 c.2.2.1 A (c.2.2.2.getD r₁ 0)
                (msYMask numR twoM idx) p₁ p' &&
              q.1.2.getD ((idx * qs + p') * qs + p₂) false) ||
          (List.range M).any fun idx₂ =>
            mStepB c.1.1 c.1.2.1 c.1.2.2 c.2.1 c.2.2.1 c.2.2.2 idx idx₂ &&
            let R' := msRMask numR twoM twoN idx₂
            (List.range qs).any fun q₂ =>
              q.2.getD (((r₁ * qs + p₁) * M + idx₂) * qs + q₂) false &&
              (List.range qs).any fun p' =>
                edgeUpB c.1.1 c.2.1 A R' q₂ p' &&
                q.1.2.getD ((idx * qs + p') * qs + p₂) false) eStep encBits :=
    poly_mapRange_bits hV0 hcell
  exact (poly_boolFixpoint ComputableInPolyTime.id' hV0 hstep).of_enc_eq fun _ => by congr 1

/-! ### `poly_rootToRootB` -/

theorem poly_rootToRootB :
    ComputableInPolyTime
      (fun p : (AutCtx × RoleNFA) × ((List Bool × List Bool) × (List Bool × List Bool)) =>
        rootToRootB p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2 p.1.2
          p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair (encPair encAutCtx encRoleNFA)
        (encPair (encPair encBits encBits) (encPair encBits encBits))) encBits := by
  let ePar := encPair (encPair encAutCtx encRoleNFA)
    (encPair (encPair encBits encBits) (encPair encBits encBits))
  have hc0 : ComputableInPolyTime
      (fun p : (AutCtx × RoleNFA) × ((List Bool × List Bool) × (List Bool × List Bool)) => p.1.1)
      ePar encAutCtx := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hA0 : ComputableInPolyTime
      (fun p : (AutCtx × RoleNFA) × ((List Bool × List Bool) × (List Bool × List Bool)) => p.1.2)
      ePar encRoleNFA := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hdl0 : ComputableInPolyTime
      (fun p : (AutCtx × RoleNFA) × ((List Bool × List Bool) × (List Bool × List Bool)) => p.2.1.1)
      ePar encBits := (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hs2r0 : ComputableInPolyTime
      (fun p : (AutCtx × RoleNFA) × ((List Bool × List Bool) × (List Bool × List Bool)) => p.2.1.2)
      ePar encBits := (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hr2s0 : ComputableInPolyTime
      (fun p : (AutCtx × RoleNFA) × ((List Bool × List Bool) × (List Bool × List Bool)) => p.2.2.1)
      ePar encBits := (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hrch0 : ComputableInPolyTime
      (fun p : (AutCtx × RoleNFA) × ((List Bool × List Bool) × (List Bool × List Bool)) => p.2.2.2)
      ePar encBits := (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hq0 := poly_nfa_numStates.comp hA0
  have hV0 := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (poly_autNumR.comp hc0) hq0) (poly_autNumR.comp hc0)) hq0
  let eStep := encPair ePar encBits
  let eCell := encPair eStep encUnary
  have hfP := (ComputableInPolyTime.fst ePar encBits).comp (ComputableInPolyTime.fst eStep encUnary)
  have hcC := hc0.comp hfP; have hAC := hA0.comp hfP; have hdlC := hdl0.comp hfP
  have hs2rC := hs2r0.comp hfP; have hr2sC := hr2s0.comp hfP; have hrchC := hrch0.comp hfP
  have hcurC := (ComputableInPolyTime.snd ePar encBits).comp
    (ComputableInPolyTime.fst eStep encUnary)
  have hcodeC := ComputableInPolyTime.snd eStep encUnary
  have hqC := poly_nfa_numStates.comp hAC
  have hnumRC := poly_autNumR.comp hcC; have hMC := poly_autNumMS.comp hcC
  have hp2C := ComputableInPolyTime.unary_mod' hcodeC hqC
  have hc1C := ComputableInPolyTime.unary_div' hcodeC hqC
  have hr2C := ComputableInPolyTime.unary_mod' hc1C hnumRC
  have hc2C := ComputableInPolyTime.unary_div' hc1C hnumRC
  have hp1C := ComputableInPolyTime.unary_mod' hc2C hqC
  have hr1C := ComputableInPolyTime.unary_div' hc2C hqC
  have hbr1 := ComputableInPolyTime.bool_and' (ComputableInPolyTime.unary_beq hr1C hr2C)
    (ComputableInPolyTime.bitsGetDWithInput hdlC (poly_triIdx hr1C hqC hp1C hqC hp2C) false)
  have hbr2 := poly_edgeNamedB' hcC hAC
    (ComputableInPolyTime.listGetDWithInput (poly_autRoots.comp hcC) hr1C 0)
    (ComputableInPolyTime.listGetDWithInput (poly_autRoots.comp hcC) hr2C 0) hp1C hp2C
  -- Branch 3: down into child `idx₂`, then `s2r`
  have hbr3 : ComputableInPolyTime
      (fun q =>
        let c := q.1.1.1.1; let A := q.1.1.1.2; let qs := A.numStates; let numR := c.2.2.2.length
        let twoM := satTwoM c.1.1.concepts.length c.1.2.2
        let twoN := satTwoN c.1.1.roles.length c.1.2.2; let M := numMS numR twoM twoN
        let p₂ := q.2 % qs; let c1 := q.2 / qs; let r₂ := c1 % numR
        let c2 := c1 / numR; let p₁ := c2 % qs; let r₁ := c2 / qs
        (List.range M).any fun idx₂ =>
          mStepB c.1.1 c.1.2.1 c.1.2.2 c.2.1 c.2.2.1 c.2.2.2 r₁ idx₂ &&
          let R' := msRMask numR twoM twoN idx₂
          (List.range qs).any fun q' =>
            edgeDownB c.1.1 A R' p₁ q' &&
            q.1.1.2.1.2.getD (((idx₂ * qs + q') * numR + r₂) * qs + p₂) false) eCell encBool := by
    let eI2 := encPair eCell encUnary
    have hq' : ComputableInPolyTime
        (fun x =>
          let c := x.1.1.1.1.1.1; let A := x.1.1.1.1.1.2; let qs := A.numStates
          let numR := c.2.2.2.length
          let R' := msRMask numR
            (satTwoM c.1.1.concepts.length c.1.2.2) (satTwoN c.1.1.roles.length c.1.2.2) x.1.2
          let p₂ := x.1.1.2 % qs; let c1 := x.1.1.2 / qs; let r₂ := c1 % numR
          let p₁ := (c1 / numR) % qs
          edgeDownB c.1.1 A R' p₁ x.2 &&
          x.1.1.1.1.2.1.2.getD (((x.1.2 * qs + x.2) * numR + r₂) * qs + p₂) false)
        (encPair eI2 encUnary) encBool := by
      have hf1 := ComputableInPolyTime.fst eI2 encUnary
      have hf0 := (ComputableInPolyTime.fst eCell encUnary).comp hf1
      have hc := hcC.comp hf0; have hA := hAC.comp hf0; have hs2r := hs2rC.comp hf0
      have hq := hqC.comp hf0; have hnumR := hnumRC.comp hf0
      have hp1 := hp1C.comp hf0; have hr2 := hr2C.comp hf0; have hp2 := hp2C.comp hf0
      have hi2 := (ComputableInPolyTime.snd eCell encUnary).comp hf1
      have hq'v := ComputableInPolyTime.snd eI2 encUnary
      have hR' := poly_msRMask hnumR (poly_autTwoM.comp hc) (poly_autTwoN.comp hc) hi2
      exact ComputableInPolyTime.bool_and' (poly_edgeDownB' hc hA hR' hp1 hq'v)
        (ComputableInPolyTime.bitsGetDWithInput hs2r
          (poly_quadIdx hi2 hq hq'v hnumR hr2 hq hp2) false)
    have hi2 := ComputableInPolyTime.bool_and'
      (poly_mStepB' (hcC.comp (ComputableInPolyTime.fst eCell encUnary))
        (hr1C.comp (ComputableInPolyTime.fst eCell encUnary))
        (ComputableInPolyTime.snd eCell encUnary))
      (ComputableInPolyTime.anyWith hq' ComputableInPolyTime.id'
        (ComputableInPolyTime.range.comp (hqC.comp (ComputableInPolyTime.fst eCell encUnary))))
    exact ComputableInPolyTime.anyWith hi2 ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hMC)
  -- Branch 4: `r2s` into child `idx₂`, then up
  have hbr4 : ComputableInPolyTime
      (fun q =>
        let c := q.1.1.1.1; let A := q.1.1.1.2; let qs := A.numStates; let numR := c.2.2.2.length
        let twoM := satTwoM c.1.1.concepts.length c.1.2.2
        let twoN := satTwoN c.1.1.roles.length c.1.2.2; let M := numMS numR twoM twoN
        let p₂ := q.2 % qs; let c1 := q.2 / qs; let r₂ := c1 % numR
        let c2 := c1 / numR; let p₁ := c2 % qs; let r₁ := c2 / qs
        (List.range M).any fun idx₂ =>
          mStepB c.1.1 c.1.2.1 c.1.2.2 c.2.1 c.2.2.1 c.2.2.2 r₂ idx₂ &&
          let R' := msRMask numR twoM twoN idx₂
          (List.range qs).any fun q' =>
            q.1.1.2.2.1.getD (((r₁ * qs + p₁) * M + idx₂) * qs + q') false &&
            edgeUpB c.1.1 c.2.1 A R' q' p₂) eCell encBool := by
    let eI2 := encPair eCell encUnary
    have hq' : ComputableInPolyTime
        (fun x =>
          let c := x.1.1.1.1.1.1; let A := x.1.1.1.1.1.2; let qs := A.numStates
          let numR := c.2.2.2.length; let twoM := satTwoM c.1.1.concepts.length c.1.2.2
          let twoN := satTwoN c.1.1.roles.length c.1.2.2; let M := numMS numR twoM twoN
          let R' := msRMask numR twoM twoN x.1.2
          let p₂ := x.1.1.2 % qs; let c2 := (x.1.1.2 / qs) / numR
          let p₁ := c2 % qs; let r₁ := c2 / qs
          x.1.1.1.1.2.2.1.getD (((r₁ * qs + p₁) * M + x.1.2) * qs + x.2) false &&
          edgeUpB c.1.1 c.2.1 A R' x.2 p₂) (encPair eI2 encUnary) encBool := by
      have hf1 := ComputableInPolyTime.fst eI2 encUnary
      have hf0 := (ComputableInPolyTime.fst eCell encUnary).comp hf1
      have hc := hcC.comp hf0; have hA := hAC.comp hf0; have hr2s := hr2sC.comp hf0
      have hq := hqC.comp hf0; have hM := hMC.comp hf0
      have hr1 := hr1C.comp hf0; have hp1 := hp1C.comp hf0; have hp2 := hp2C.comp hf0
      have hi2 := (ComputableInPolyTime.snd eCell encUnary).comp hf1
      have hq'v := ComputableInPolyTime.snd eI2 encUnary
      have hR' := poly_msRMask (poly_autNumR.comp hc) (poly_autTwoM.comp hc)
        (poly_autTwoN.comp hc) hi2
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bitsGetDWithInput hr2s
          (poly_quadIdx hr1 hq hp1 hM hi2 hq hq'v) false)
        (poly_edgeUpB' hc hA hR' hq'v hp2)
    have hi2 := ComputableInPolyTime.bool_and'
      (poly_mStepB' (hcC.comp (ComputableInPolyTime.fst eCell encUnary))
        (hr2C.comp (ComputableInPolyTime.fst eCell encUnary))
        (ComputableInPolyTime.snd eCell encUnary))
      (ComputableInPolyTime.anyWith hq' ComputableInPolyTime.id'
        (ComputableInPolyTime.range.comp (hqC.comp (ComputableInPolyTime.fst eCell encUnary))))
    exact ComputableInPolyTime.anyWith hi2 ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hMC)
  -- Branch 5: `reach[idx] && ∃ p', r2s[...] && s2r[...]`
  have hbr5 : ComputableInPolyTime
      (fun q =>
        let c := q.1.1.1.1; let A := q.1.1.1.2; let qs := A.numStates; let numR := c.2.2.2.length
        let M := numMS numR (satTwoM c.1.1.concepts.length c.1.2.2)
          (satTwoN c.1.1.roles.length c.1.2.2)
        let p₂ := q.2 % qs; let c1 := q.2 / qs; let r₂ := c1 % numR
        let c2 := c1 / numR; let p₁ := c2 % qs; let r₁ := c2 / qs
        (List.range M).any fun idx =>
          q.1.1.2.2.2.getD idx false &&
          (List.range qs).any fun p' =>
            q.1.1.2.2.1.getD (((r₁ * qs + p₁) * M + idx) * qs + p') false &&
            q.1.1.2.1.2.getD (((idx * qs + p') * numR + r₂) * qs + p₂) false) eCell encBool := by
    let eI := encPair eCell encUnary
    have hp' : ComputableInPolyTime
        (fun x =>
          let c := x.1.1.1.1.1.1; let A := x.1.1.1.1.1.2; let qs := A.numStates
          let numR := c.2.2.2.length
          let M := numMS numR (satTwoM c.1.1.concepts.length c.1.2.2)
            (satTwoN c.1.1.roles.length c.1.2.2)
          let p₂ := x.1.1.2 % qs; let c1 := x.1.1.2 / qs; let r₂ := c1 % numR
          let c2 := c1 / numR; let p₁ := c2 % qs; let r₁ := c2 / qs
          x.1.1.1.1.2.2.1.getD (((r₁ * qs + p₁) * M + x.1.2) * qs + x.2) false &&
          x.1.1.1.1.2.1.2.getD (((x.1.2 * qs + x.2) * numR + r₂) * qs + p₂) false)
        (encPair eI encUnary) encBool := by
      have hf1 := ComputableInPolyTime.fst eI encUnary
      have hf0 := (ComputableInPolyTime.fst eCell encUnary).comp hf1
      have hq := hqC.comp hf0; have hM := hMC.comp hf0; have hnumR := hnumRC.comp hf0
      have hr1 := hr1C.comp hf0; have hp1 := hp1C.comp hf0
      have hr2 := hr2C.comp hf0; have hp2 := hp2C.comp hf0
      have hi := (ComputableInPolyTime.snd eCell encUnary).comp hf1
      have hp'v := ComputableInPolyTime.snd eI encUnary
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bitsGetDWithInput (hr2sC.comp hf0)
          (poly_quadIdx hr1 hq hp1 hM hi hq hp'v) false)
        (ComputableInPolyTime.bitsGetDWithInput (hs2rC.comp hf0)
          (poly_quadIdx hi hq hp'v hnumR hr2 hq hp2) false)
    have hi := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bitsGetDWithInput
        (hrchC.comp (ComputableInPolyTime.fst eCell encUnary))
        (ComputableInPolyTime.snd eCell encUnary) false)
      (ComputableInPolyTime.anyWith hp' ComputableInPolyTime.id'
        (ComputableInPolyTime.range.comp (hqC.comp (ComputableInPolyTime.fst eCell encUnary))))
    exact ComputableInPolyTime.anyWith hi ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hMC)
  -- Branch 6: transitivity over `(r', p')`
  have hbr6 : ComputableInPolyTime
      (fun q =>
        let c := q.1.1.1.1; let A := q.1.1.1.2; let qs := A.numStates; let numR := c.2.2.2.length
        let p₂ := q.2 % qs; let c1 := q.2 / qs; let r₂ := c1 % numR
        let c2 := c1 / numR; let p₁ := c2 % qs; let r₁ := c2 / qs
        (List.range numR).any fun r' =>
          (List.range qs).any fun p' =>
            q.1.2.getD (((r₁ * qs + p₁) * numR + r') * qs + p') false &&
            q.1.2.getD (((r' * qs + p') * numR + r₂) * qs + p₂) false) eCell encBool := by
    let eR' := encPair eCell encUnary
    have hp' : ComputableInPolyTime
        (fun x =>
          let c := x.1.1.1.1.1.1; let A := x.1.1.1.1.1.2; let qs := A.numStates
          let numR := c.2.2.2.length
          let p₂ := x.1.1.2 % qs; let c1 := x.1.1.2 / qs; let r₂ := c1 % numR
          let c2 := c1 / numR; let p₁ := c2 % qs; let r₁ := c2 / qs
          x.1.1.1.2.getD (((r₁ * qs + p₁) * numR + x.1.2) * qs + x.2) false &&
          x.1.1.1.2.getD (((x.1.2 * qs + x.2) * numR + r₂) * qs + p₂) false)
        (encPair eR' encUnary) encBool := by
      have hf1 := ComputableInPolyTime.fst eR' encUnary
      have hf0 := (ComputableInPolyTime.fst eCell encUnary).comp hf1
      have hcur := hcurC.comp hf0; have hq := hqC.comp hf0; have hnumR := hnumRC.comp hf0
      have hr1 := hr1C.comp hf0; have hp1 := hp1C.comp hf0
      have hr2 := hr2C.comp hf0; have hp2 := hp2C.comp hf0
      have hr' := (ComputableInPolyTime.snd eCell encUnary).comp hf1
      have hp'v := ComputableInPolyTime.snd eR' encUnary
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bitsGetDWithInput hcur
          (poly_quadIdx hr1 hq hp1 hnumR hr' hq hp'v) false)
        (ComputableInPolyTime.bitsGetDWithInput hcur
          (poly_quadIdx hr' hq hp'v hnumR hr2 hq hp2) false)
    have hr' := ComputableInPolyTime.anyWith hp' ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (hqC.comp (ComputableInPolyTime.fst eCell encUnary)))
    exact ComputableInPolyTime.anyWith hr' ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hnumRC)
  have hcell := ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bool_or'
          (ComputableInPolyTime.bool_or' hbr1 hbr2) hbr3) hbr4) hbr5) hbr6
  have hstep : ComputableInPolyTime
      (fun q : ((AutCtx × RoleNFA) × ((List Bool × List Bool) × (List Bool × List Bool))) ×
          List Bool =>
        let c := q.1.1.1; let A := q.1.1.2; let qs := A.numStates; let numR := c.2.2.2.length
        let twoM := satTwoM c.1.1.concepts.length c.1.2.2
        let twoN := satTwoN c.1.1.roles.length c.1.2.2
        let U := satU c.1.2.1 c.1.1.concepts.length c.1.2.2; let M := numMS numR twoM twoN
        let V := numR * qs * numR * qs
        (List.range V).map fun code =>
          let p₂ := code % qs; let c1 := code / qs; let r₂ := c1 % numR
          let c2 := c1 / numR; let p₁ := c2 % qs; let r₁ := c2 / qs
          ((r₁ == r₂) && q.1.2.1.1.getD ((r₁ * qs + p₁) * qs + p₂) false) ||
          edgeNamedB c.1.1 U c.2.2.1 A (c.2.2.2.getD r₁ 0) (c.2.2.2.getD r₂ 0) p₁ p₂ ||
          ((List.range M).any fun idx₂ =>
            mStepB c.1.1 c.1.2.1 c.1.2.2 c.2.1 c.2.2.1 c.2.2.2 r₁ idx₂ &&
            let R' := msRMask numR twoM twoN idx₂
            (List.range qs).any fun q' =>
              edgeDownB c.1.1 A R' p₁ q' &&
              q.1.2.1.2.getD (((idx₂ * qs + q') * numR + r₂) * qs + p₂) false) ||
          ((List.range M).any fun idx₂ =>
            mStepB c.1.1 c.1.2.1 c.1.2.2 c.2.1 c.2.2.1 c.2.2.2 r₂ idx₂ &&
            let R' := msRMask numR twoM twoN idx₂
            (List.range qs).any fun q' =>
              q.1.2.2.1.getD (((r₁ * qs + p₁) * M + idx₂) * qs + q') false &&
              edgeUpB c.1.1 c.2.1 A R' q' p₂) ||
          ((List.range M).any fun idx =>
            q.1.2.2.2.getD idx false &&
            (List.range qs).any fun p' =>
              q.1.2.2.1.getD (((r₁ * qs + p₁) * M + idx) * qs + p') false &&
              q.1.2.1.2.getD (((idx * qs + p') * numR + r₂) * qs + p₂) false) ||
          (List.range numR).any fun r' =>
            (List.range qs).any fun p' =>
              q.2.getD (((r₁ * qs + p₁) * numR + r') * qs + p') false &&
              q.2.getD (((r' * qs + p') * numR + r₂) * qs + p₂) false) eStep encBits :=
    poly_mapRange_bits hV0 hcell
  exact (poly_boolFixpoint ComputableInPolyTime.id' hV0 hstep).of_enc_eq fun _ => by congr 1

end Papers.arxiv_2203_09361
