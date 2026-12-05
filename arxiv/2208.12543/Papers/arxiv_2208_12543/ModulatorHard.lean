module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12543.ModulatorHardCore
import Papers.arxiv_2208_12543.WSATNNF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# `W[2d+1]`-Hardness of `BinCSP` Parameterized by Modulators to Depth-`d` Forests and Treedepth `d`

Formalizes Appendix A.1 (`Lemma lemma:w2d+1hard` and `Corollary cor:w2d+1hard-treedepth`) of
Bodlaender, Groenland, and Pilipczuk (`arXiv:2208.12543`):
for every `d ≥ 2`, `BinCSP` parameterized by the modulator size to a depth-`d` forest (and hence
also by the modulator size to treedepth `d`) is `W[2d+1]`-hard.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing.MultiTapeTM SimpleGraph

public section

/-! ### Polynomial-time computability of `flattenLevel` and `oddAntiToBinCSP` -/

private theorem computableInPolyTime_flattenLevel : ∀ (m : ℕ),
    ComputableInPolyTime
      (fun p : ℕ × List ((Bool × (ℕ × ℕ)) × PureNormFormula (2 * m + 2)) =>
        flattenLevel m p.1 p.2)
      (encPair encNat (encList (encPair (encPair encBool (encPair encNat encNat))
        (encPureNormFormula (2 * m + 2)))))
      (encList encForestRec)
  | 0 => by
    let encItem := encPair (encPair encBool (encPair encNat encNat)) (encPureNormFormula 2)
    let encIn := encPair encNat (encList encItem)
    have hL : ComputableInPolyTime
        (fun p : ℕ × List ((Bool × (ℕ × ℕ)) × PureNormFormula 2) => p.2)
        encIn (encList encItem) := ComputableInPolyTime.snd _ _
    refine ComputableInPolyTime.mapWithInput hL ?_
    let encY := encPair encIn encItem
    have hit : ComputableInPolyTime
        (fun y : (ℕ × List ((Bool × (ℕ × ℕ)) × PureNormFormula 2)) ×
          ((Bool × (ℕ × ℕ)) × PureNormFormula 2) => y.2) encY encItem :=
      ComputableInPolyTime.snd _ _
    have hrt : ComputableInPolyTime (fun y => y.2.1.1) encY encBool :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hit)
    have hpar : ComputableInPolyTime (fun y => y.2.1.2) encY (encPair encNat encNat) :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hit)
    have hpsi : ComputableInPolyTime (fun y => y.2.2) encY (encList (encList encNat)) :=
      (ComputableInPolyTime.snd _ _).comp hit
    have hlen : ComputableInPolyTime (fun y => y.2.2.length) encY encUnary :=
      (ComputableInPolyTime.length_list (encList encNat)).comp hpsi
    exact (((hrt.prod (ComputableInPolyTime.const (encOut := encBool) true)).prod hlen).prod
      (hpar.prod hpsi)).of_enc_eq fun _ => rfl
  | m + 1 => by
    let encPsi := encPureNormFormula (2 * m + 4)
    let encSub := encPureNormFormula (2 * m + 2)
    let encItem := encPair (encPair encBool (encPair encNat encNat)) encPsi
    let encChild := encPair (encPair encBool (encPair encNat encNat)) encSub
    let encIn := encPair encNat (encList encItem)
    have hbase : ComputableInPolyTime
        (fun p : ℕ × List ((Bool × (ℕ × ℕ)) × PureNormFormula (2 * m + 4)) => p.1)
        encIn encNat := ComputableInPolyTime.fst _ _
    have hL : ComputableInPolyTime
        (fun p : ℕ × List ((Bool × (ℕ × ℕ)) × PureNormFormula (2 * m + 4)) => p.2)
        encIn (encList encItem) := ComputableInPolyTime.snd _ _
    have hLlen : ComputableInPolyTime (fun p => p.2.length) encIn encUnary :=
      (ComputableInPolyTime.length_list encItem).comp hL
    have hrL := ComputableInPolyTime.range.comp hLlen
    have hcur : ComputableInPolyTime
        (fun p : ℕ × List ((Bool × (ℕ × ℕ)) × PureNormFormula (2 * m + 4)) =>
          p.2.map fun item => (((item.1.1, false), item.2.length), (item.1.2, [])))
        encIn (encList encForestRec) := by
      refine ComputableInPolyTime.mapWithInput hL ?_
      let encY := encPair encIn encItem
      have hit : ComputableInPolyTime (fun y : _ × _ => y.2) encY encItem :=
        ComputableInPolyTime.snd _ _
      have hrt : ComputableInPolyTime (fun y => y.2.1.1) encY encBool :=
        (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hit)
      have hpar : ComputableInPolyTime (fun y => y.2.1.2) encY (encPair encNat encNat) :=
        (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hit)
      have hpsi : ComputableInPolyTime (fun y => y.2.2) encY (encList (encList encSub)) :=
        (ComputableInPolyTime.snd _ _).comp hit
      have hlen : ComputableInPolyTime (fun y => y.2.2.length) encY encUnary :=
        (ComputableInPolyTime.length_list (encList encSub)).comp hpsi
      exact (((hrt.prod (ComputableInPolyTime.const (encOut := encBool) false)).prod hlen).prod
        (hpar.prod (ComputableInPolyTime.const (encOut := encList (encList encNat)) []))).of_enc_eq
        fun _ => rfl
    have hch : ComputableInPolyTime
        (fun p : ℕ × List ((Bool × (ℕ × ℕ)) × PureNormFormula (2 * m + 4)) =>
          flattenChildren m p.1 p.2)
        encIn (encList encChild) := by
      simp only [flattenChildren_eq]
      refine ComputableInPolyTime.flatMapWithInput hrL ?_
      let enc1 := encPair encIn encUnary
      have hp1 : ComputableInPolyTime (fun y : _ × ℕ => y.1) enc1 encIn :=
        ComputableInPolyTime.fst _ _
      have hidx1 : ComputableInPolyTime (fun y : _ × ℕ => y.2) enc1 encUnary :=
        ComputableInPolyTime.snd _ _
      have hit1 : ComputableInPolyTime
          (fun y : (ℕ × List ((Bool × (ℕ × ℕ)) × PureNormFormula (2 * m + 4))) × ℕ =>
            y.1.2.getD y.2 ((true, (0, 0)), [])) enc1 encItem :=
        ComputableInPolyTime.listGetDWithInput (fallback := ((true, (0, 0)), []))
          (hL.comp hp1) hidx1
      have hpsi1 : ComputableInPolyTime
          (fun y : (ℕ × List ((Bool × (ℕ × ℕ)) × PureNormFormula (2 * m + 4))) × ℕ =>
            (y.1.2.getD y.2 ((true, (0, 0)), [])).2) enc1 (encList (encList encSub)) :=
        (ComputableInPolyTime.snd _ _).comp hit1
      have hra := ComputableInPolyTime.range.comp
        ((ComputableInPolyTime.length_list (encList encSub)).comp hpsi1)
      refine ComputableInPolyTime.flatMapWithInput hra ?_
      let enc2 := encPair enc1 encUnary
      have hp2 : ComputableInPolyTime (fun z : _ × ℕ => z.1) enc2 enc1 :=
        ComputableInPolyTime.fst _ _
      have ha2 : ComputableInPolyTime (fun z : _ × ℕ => z.2) enc2 encUnary :=
        ComputableInPolyTime.snd _ _
      have hconj : ComputableInPolyTime
          (fun z : ((ℕ × List ((Bool × (ℕ × ℕ)) × PureNormFormula (2 * m + 4))) × ℕ) × ℕ =>
            (z.1.1.2.getD z.1.2 ((true, (0, 0)), [])).2.getD z.2 []) enc2 (encList encSub) :=
        ComputableInPolyTime.listGetDWithInput (fallback := []) (hpsi1.comp hp2) ha2
      refine ComputableInPolyTime.mapWithInput hconj ?_
      let enc3 := encPair enc2 encSub
      have h31 : ComputableInPolyTime (fun w : _ × PureNormFormula (2 * m + 2) => w.1) enc3 enc2 :=
        ComputableInPolyTime.fst _ _
      have hsub3 : ComputableInPolyTime (fun w : _ × PureNormFormula (2 * m + 2) => w.2)
          enc3 encSub := ComputableInPolyTime.snd _ _
      have hb3 : ComputableInPolyTime (fun w => w.1.1.1.1) enc3 encNat :=
        hbase.comp (hp1.comp (hp2.comp h31))
      have hidx3 : ComputableInPolyTime (fun w => w.1.1.2) enc3 encNat :=
        ComputableInPolyTime.unary_to_binary.comp (hidx1.comp (hp2.comp h31))
      have ha3 : ComputableInPolyTime (fun w => w.1.2) enc3 encNat :=
        ComputableInPolyTime.unary_to_binary.comp (ha2.comp h31)
      exact ((ComputableInPolyTime.const (encOut := encBool) false).prod
        ((ComputableInPolyTime.binary_add' hb3 hidx3).prod ha3)).prod hsub3
    have hbase' : ComputableInPolyTime (fun p => p.1 + p.2.length) encIn encNat :=
      ComputableInPolyTime.binary_add' hbase (ComputableInPolyTime.unary_to_binary.comp hLlen)
    have hrest := (computableInPolyTime_flattenLevel m).comp (hbase'.prod hch)
    exact (hcur.listAppend' hrest).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_oddAntiToBinCSP (m : ℕ) :
    ComputableInPolyTime (oddAntiToBinCSP m) (encPureNormSAT (2 * m + 3)) encBinCSP := by
  let encI := encPureNormSAT (2 * m + 3)
  let encSub := encPureNormFormula (2 * m + 2)
  have hn : ComputableInPolyTime PureNormSATInstance.numVars encI encUnary :=
    (ComputableInDegree.fst' (ComputableInDegree.of_eq
      (f := fun I : PureNormSATInstance (2 * m + 3) => (I.numVars, (I.formula, I.weight)))
      (fun _ => rfl))).computableInPolyTime
  have hf : ComputableInPolyTime PureNormSATInstance.formula encI (encList encSub) :=
    (ComputableInDegree.fst' (ComputableInDegree.snd' (ComputableInDegree.of_eq
      (f := fun I : PureNormSATInstance (2 * m + 3) => (I.numVars, (I.formula, I.weight)))
      (fun _ => rfl)))).computableInPolyTime
  have hwt : ComputableInPolyTime PureNormSATInstance.weight encI encNat :=
    (ComputableInDegree.snd' (ComputableInDegree.snd' (ComputableInDegree.of_eq
      (f := fun I : PureNormSATInstance (2 * m + 3) => (I.numVars, (I.formula, I.weight)))
      (fun _ => rfl)))).computableInPolyTime
  have hlt : ComputableInPolyTime
      (fun I : PureNormSATInstance (2 * m + 3) => decide (I.numVars < I.weight)) encI encBool :=
    ComputableInPolyTime.binary_lt' (ComputableInPolyTime.unary_to_binary.comp hn) hwt
  have hk : ComputableInPolyTime
      (fun I : PureNormSATInstance (2 * m + 3) => min I.numVars I.weight) encI encUnary :=
    ComputableInPolyTime.binary_min_unary' hn hwt
  have hkb : ComputableInPolyTime
      (fun I : PureNormSATInstance (2 * m + 3) => min I.numVars I.weight) encI encNat :=
    ComputableInPolyTime.unary_to_binary.comp hk
  let encItem := encPair (encPair encBool (encPair encNat encNat)) encSub
  have hinitL : ComputableInPolyTime
      (fun I : PureNormSATInstance (2 * m + 3) =>
        I.formula.map fun psi => ((true, (0, 0)), psi)) encI (encList encItem) := by
    refine ComputableInPolyTime.mapWithInput hf ?_
    exact (ComputableInPolyTime.const (encOut := encPair encBool (encPair encNat encNat))
      (true, (0, 0))).prod (ComputableInPolyTime.snd encI encSub)
  have hrecs : ComputableInPolyTime
      (fun I : PureNormSATInstance (2 * m + 3) =>
        flattenLevel m 0 (I.formula.map fun psi => ((true, (0, 0)), psi)))
      encI (encList encForestRec) :=
    (computableInPolyTime_flattenLevel m).comp
      ((ComputableInPolyTime.const (encOut := encNat) 0).prod hinitL)
  have hR : ComputableInPolyTime
      (fun I : PureNormSATInstance (2 * m + 3) =>
        (flattenLevel m 0 (I.formula.map fun psi => ((true, (0, 0)), psi))).length)
      encI encUnary := (ComputableInPolyTime.length_list encForestRec).comp hrecs
  have hrk := ComputableInPolyTime.range.comp hk
  have hrn := ComputableInPolyTime.range.comp hn
  have hrR := ComputableInPolyTime.range.comp hR
  have hrkR := ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_add' hk hR)
  have hverts : ComputableInPolyTime
      (fun I : PureNormSATInstance (2 * m + 3) =>
        List.range (min I.numVars I.weight +
          (flattenLevel m 0 (I.formula.map fun psi => ((true, (0, 0)), psi))).length))
      encI (encList encNat) :=
    (ComputableInPolyTime.mapWithInput (f := fun (_ : PureNormSATInstance (2 * m + 3)) (x : ℕ) => x)
      hrkR (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd encI encUnary))).of_enc_eq fun I =>
      congrArg (encList encNat) (by simp)
  have hcliqueEdges : ComputableInPolyTime
      (fun I : PureNormSATInstance (2 * m + 3) =>
        (List.range (min I.numVars I.weight)).flatMap fun w₁ =>
          ((List.range (min I.numVars I.weight)).filter (· != w₁)).map fun w₂ => (w₁, w₂))
      encI (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrk ?_
    have hfilt : ComputableInPolyTime
        (fun x : PureNormSATInstance (2 * m + 3) × ℕ =>
          (List.range (min x.1.numVars x.1.weight)).filter (· != x.2))
        (encPair encI encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrk.comp (ComputableInPolyTime.fst _ _)) ?_
      have hu := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd (encPair encI encUnary) encUnary)
      have hw := ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd encI encUnary).comp
          (ComputableInPolyTime.fst (encPair encI encUnary) encUnary))
      exact (poly_bool_not (poly_binary_beq hu hw)).of_enc_eq fun _ =>
        congrArg encBool (by simp [bne])
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    exact (ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd encI encUnary).comp
        (ComputableInPolyTime.fst (encPair encI encUnary) encUnary))).prod
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd (encPair encI encUnary) encUnary))
  have hnonRoot : ComputableInPolyTime
      (fun I : PureNormSATInstance (2 * m + 3) =>
        let recs := flattenLevel m 0 (I.formula.map fun psi => ((true, (0, 0)), psi))
        (List.range recs.length).filter fun idx => !(recs.getD idx defaultForestRec).1.1.1)
      encI (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput hrR ?_
    have hr := ComputableInPolyTime.listGetDWithInput (fallback := defaultForestRec)
      (hrecs.comp (ComputableInPolyTime.fst encI encUnary))
      (ComputableInPolyTime.snd encI encUnary)
    exact poly_bool_not ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hr)))
  have hleafIdx : ComputableInPolyTime
      (fun I : PureNormSATInstance (2 * m + 3) =>
        let recs := flattenLevel m 0 (I.formula.map fun psi => ((true, (0, 0)), psi))
        (List.range recs.length).filter fun idx => (recs.getD idx defaultForestRec).1.1.2)
      encI (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput hrR ?_
    have hr := ComputableInPolyTime.listGetDWithInput (fallback := defaultForestRec)
      (hrecs.comp (ComputableInPolyTime.fst encI encUnary))
      (ComputableInPolyTime.snd encI encUnary)
    exact (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hr))
  have hforestEdges : ComputableInPolyTime
      (fun I : PureNormSATInstance (2 * m + 3) =>
        let k := min I.numVars I.weight
        let recs := flattenLevel m 0 (I.formula.map fun psi => ((true, (0, 0)), psi))
        ((List.range recs.length).filter fun idx => !(recs.getD idx defaultForestRec).1.1.1).map
          fun idx => (k + (recs.getD idx defaultForestRec).2.1.1, k + idx))
      encI (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.mapWithInput hnonRoot ?_
    have hr := ComputableInPolyTime.listGetDWithInput (fallback := defaultForestRec)
      (hrecs.comp (ComputableInPolyTime.fst encI encUnary))
      (ComputableInPolyTime.snd encI encUnary)
    have hkb1 := hkb.comp (ComputableInPolyTime.fst encI encUnary)
    have hpidx := (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hr))
    have hidxb := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.snd encI encUnary)
    exact (ComputableInPolyTime.binary_add' hkb1 hpidx).prod
      (ComputableInPolyTime.binary_add' hkb1 hidxb)
  have hleafEdges : ComputableInPolyTime
      (fun I : PureNormSATInstance (2 * m + 3) =>
        let k := min I.numVars I.weight
        let recs := flattenLevel m 0 (I.formula.map fun psi => ((true, (0, 0)), psi))
        ((List.range recs.length).filter fun idx => (recs.getD idx defaultForestRec).1.1.2).flatMap
          fun idx => (List.range k).map fun w => (k + idx, w))
      encI (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hleafIdx ?_
    refine ComputableInPolyTime.mapWithInput (hrk.comp (ComputableInPolyTime.fst encI encUnary)) ?_
    let enc2 := encPair (encPair encI encUnary) encUnary
    have hkb2 := hkb.comp ((ComputableInPolyTime.fst encI encUnary).comp
      (ComputableInPolyTime.fst (encPair encI encUnary) encUnary))
    have hidx2 := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd encI encUnary).comp
        (ComputableInPolyTime.fst (encPair encI encUnary) encUnary))
    have hw2 := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.snd (encPair encI encUnary) encUnary)
    exact (ComputableInPolyTime.binary_add' hkb2 hidx2).prod hw2
  have hdomW : ComputableInPolyTime
      (fun I : PureNormSATInstance (2 * m + 3) =>
        (List.range (min I.numVars I.weight)).flatMap fun w =>
          (List.range I.numVars).map fun a => (w, a))
      encI (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrk ?_
    refine ComputableInPolyTime.mapWithInput (hrn.comp (ComputableInPolyTime.fst encI encUnary)) ?_
    exact (ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd encI encUnary).comp
        (ComputableInPolyTime.fst (encPair encI encUnary) encUnary))).prod
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd (encPair encI encUnary) encUnary))
  have hdomF : ComputableInPolyTime
      (fun I : PureNormSATInstance (2 * m + 3) =>
        let k := min I.numVars I.weight
        let recs := flattenLevel m 0 (I.formula.map fun psi => ((true, (0, 0)), psi))
        (List.range recs.length).flatMap fun idx =>
          let r := recs.getD idx defaultForestRec
          (if r.1.1.1 then [] else [(k + idx, 0)]) ++
          (List.range r.1.2).map fun b => (k + idx, b + 1))
      encI (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrR ?_
    let enc1 := encPair encI encUnary
    have hI1 : ComputableInPolyTime (fun x : _ × ℕ => x.1) enc1 encI :=
      ComputableInPolyTime.fst _ _
    have hidx1 : ComputableInPolyTime (fun x : _ × ℕ => x.2) enc1 encUnary :=
      ComputableInPolyTime.snd _ _
    have hr := ComputableInPolyTime.listGetDWithInput (fallback := defaultForestRec)
      (hrecs.comp hI1) hidx1
    have hrt := (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hr))
    have hnb := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hr)
    have hku := ComputableInPolyTime.binary_add' (hkb.comp hI1)
      (ComputableInPolyTime.unary_to_binary.comp hidx1)
    have hzero := ComputableInPolyTime.ite' hrt
      (ComputableInPolyTime.const (encOut := encList (encPair encNat encNat)) [])
      (ComputableInPolyTime.cons' (hku.prod (ComputableInPolyTime.const (encOut := encNat) 0))
        (ComputableInPolyTime.const (encOut := encList (encPair encNat encNat)) []))
    have hpos : ComputableInPolyTime
        (fun x : PureNormSATInstance (2 * m + 3) × ℕ =>
          let k := min x.1.numVars x.1.weight
          let r := (flattenLevel m 0 (x.1.formula.map fun psi => ((true, (0, 0)), psi))).getD x.2
            defaultForestRec
          (List.range r.1.2).map fun b => (k + x.2, b + 1))
        enc1 (encList (encPair encNat encNat)) := by
      refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hnb) ?_
      exact (hku.comp (ComputableInPolyTime.fst enc1 encUnary)).prod
        (ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd enc1 encUnary))
          (ComputableInPolyTime.const 1))
    exact hzero.listAppend' hpos
  have hconWW : ComputableInPolyTime
      (fun I : PureNormSATInstance (2 * m + 3) =>
        (List.range (min I.numVars I.weight)).flatMap fun w₁ =>
          ((List.range (min I.numVars I.weight)).filter (· != w₁)).flatMap fun w₂ =>
            (List.range I.numVars).flatMap fun a =>
              ((List.range I.numVars).filter (· != a)).map fun b => ((w₁, w₂), (a, b)))
      encI (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) := by
    refine ComputableInPolyTime.flatMapWithInput hrk ?_
    have hfiltW : ComputableInPolyTime
        (fun x : PureNormSATInstance (2 * m + 3) × ℕ =>
          (List.range (min x.1.numVars x.1.weight)).filter (· != x.2))
        (encPair encI encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrk.comp (ComputableInPolyTime.fst _ _)) ?_
      have hu := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd (encPair encI encUnary) encUnary)
      have hw := ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd encI encUnary).comp
          (ComputableInPolyTime.fst (encPair encI encUnary) encUnary))
      exact (poly_bool_not (poly_binary_beq hu hw)).of_enc_eq fun _ =>
        congrArg encBool (by simp [bne])
    refine ComputableInPolyTime.flatMapWithInput hfiltW ?_
    let enc2 := encPair (encPair encI encUnary) encUnary
    have hI2 : ComputableInPolyTime (fun x : _ × ℕ => x.1.1) enc2 encI :=
      (ComputableInPolyTime.fst encI encUnary).comp (ComputableInPolyTime.fst _ _)
    refine ComputableInPolyTime.flatMapWithInput (hrn.comp hI2) ?_
    let enc3 := encPair enc2 encUnary
    have hfiltB : ComputableInPolyTime
        (fun y : ((PureNormSATInstance (2 * m + 3) × ℕ) × ℕ) × ℕ =>
          (List.range y.1.1.1.numVars).filter (· != y.2))
        enc3 (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput
        (hrn.comp (hI2.comp (ComputableInPolyTime.fst enc2 encUnary))) ?_
      have hb := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd enc3 encUnary)
      have ha := ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd enc2 encUnary).comp (ComputableInPolyTime.fst enc3 encUnary))
      exact (poly_bool_not (poly_binary_beq hb ha)).of_enc_eq fun _ =>
        congrArg encBool (by simp [bne])
    refine ComputableInPolyTime.mapWithInput hfiltB ?_
    let enc4 := encPair enc3 encUnary
    have hw1 := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd encI encUnary).comp
        ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst enc3 encUnary))))
    have hw2 := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst enc3 encUnary)))
    have ha4 := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd enc2 encUnary).comp (ComputableInPolyTime.fst enc3 encUnary))
    have hb4 := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd enc3 encUnary)
    exact (hw1.prod hw2).prod (ha4.prod hb4)
  have hconFF : ComputableInPolyTime
      (fun I : PureNormSATInstance (2 * m + 3) =>
        let k := min I.numVars I.weight
        let recs := flattenLevel m 0 (I.formula.map fun psi => ((true, (0, 0)), psi))
        ((List.range recs.length).filter fun idx => !(recs.getD idx defaultForestRec).1.1.1).flatMap
          fun idx =>
            let r := recs.getD idx defaultForestRec
            let pidx := r.2.1.1
            let pbr := r.2.1.2
            let pr := recs.getD pidx defaultForestRec
            (List.range (pr.1.2 + 1)).flatMap fun pv =>
              ((List.range (r.1.2 + 1)).filter fun cv => pv != pbr + 1 || cv != 0).map fun cv =>
                ((k + pidx, k + idx), (pv, cv)))
      encI (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) := by
    refine ComputableInPolyTime.flatMapWithInput hnonRoot ?_
    let enc1 := encPair encI encUnary
    have hI1 : ComputableInPolyTime (fun x : _ × ℕ => x.1) enc1 encI :=
      ComputableInPolyTime.fst _ _
    have hidx1 : ComputableInPolyTime (fun x : _ × ℕ => x.2) enc1 encUnary :=
      ComputableInPolyTime.snd _ _
    have hr1 := ComputableInPolyTime.listGetDWithInput (fallback := defaultForestRec)
      (hrecs.comp hI1) hidx1
    have hpidx1 : ComputableInPolyTime (fun x =>
        ((flattenLevel m 0 (x.1.formula.map fun psi => ((true, (0, 0)), psi))).getD x.2
          defaultForestRec).2.1.1) enc1 encNat :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hr1))
    have hpr1 : ComputableInPolyTime
        (fun x : PureNormSATInstance (2 * m + 3) × ℕ =>
          let recs := flattenLevel m 0 (x.1.formula.map fun psi => ((true, (0, 0)), psi))
          recs.getD (recs.getD x.2 defaultForestRec).2.1.1 defaultForestRec)
        enc1 encForestRec :=
      ComputableInPolyTime.listGetDWithInput (fallback := defaultForestRec)
        (hrecs.comp hI1)
        (ComputableInPolyTime.binary_min_unary' (hR.comp hI1) hpidx1) |>.of_enc_eq fun x => by
          apply congrArg encForestRec
          dsimp only [Function.comp_apply]
          set recs := flattenLevel m 0 (x.1.formula.map fun psi => ((true, (0, 0)), psi))
          set p := (recs.getD x.2 defaultForestRec).2.1.1
          by_cases hlt : p < recs.length
          · rw [Nat.min_eq_right (le_of_lt hlt)]
          · rw [Nat.min_eq_left (Nat.le_of_not_lt hlt),
              List.getD_eq_default _ _ (le_refl _),
              List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
    have hpr_nb := ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hpr1))
      (ComputableInPolyTime.const (encOut := encUnary) 1)
    have hr_nb := ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hr1))
      (ComputableInPolyTime.const (encOut := encUnary) 1)
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hpr_nb) ?_
    let enc2 := encPair enc1 encUnary
    have h21 : ComputableInPolyTime (fun y : _ × ℕ => y.1) enc2 enc1 :=
      ComputableInPolyTime.fst _ _
    have hfiltCV : ComputableInPolyTime
        (fun y : (PureNormSATInstance (2 * m + 3) × ℕ) × ℕ =>
          let r := (flattenLevel m 0 (y.1.1.formula.map fun psi => ((true, (0, 0)), psi))).getD
            y.1.2 defaultForestRec
          (List.range (r.1.2 + 1)).filter fun cv => y.2 != r.2.1.2 + 1 || cv != 0)
        enc2 (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput
        ((ComputableInPolyTime.range.comp hr_nb).comp h21) ?_
      let enc3 := encPair enc2 encUnary
      have h32 : ComputableInPolyTime (fun z : _ × ℕ => z.1) enc3 enc2 :=
        ComputableInPolyTime.fst _ _
      have hpv := ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd enc1 encUnary).comp h32)
      have hcv := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd enc2 encUnary)
      have hpbr := (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (hr1.comp (h21.comp h32))))
      have hne1 := poly_bool_not (poly_binary_beq hpv
        (ComputableInPolyTime.binary_add' hpbr (ComputableInPolyTime.const 1)))
      have hne2 := poly_bool_not (poly_binary_beq hcv (ComputableInPolyTime.const 0))
      exact (poly_bool_or hne1 hne2).of_enc_eq fun _ => congrArg encBool (by simp [bne])
    refine ComputableInPolyTime.mapWithInput hfiltCV ?_
    let enc3 := encPair enc2 encUnary
    have h32 : ComputableInPolyTime (fun z : _ × ℕ => z.1) enc3 enc2 :=
      ComputableInPolyTime.fst _ _
    have hkb3 := hkb.comp (hI1.comp (h21.comp h32))
    have hpidx3 := hpidx1.comp (h21.comp h32)
    have hidx3 := ComputableInPolyTime.unary_to_binary.comp (hidx1.comp (h21.comp h32))
    have hpv3 := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd enc1 encUnary).comp h32)
    have hcv3 := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd enc2 encUnary)
    exact ((ComputableInPolyTime.binary_add' hkb3 hpidx3).prod
      (ComputableInPolyTime.binary_add' hkb3 hidx3)).prod (hpv3.prod hcv3)
  have hconLW : ComputableInPolyTime
      (fun I : PureNormSATInstance (2 * m + 3) =>
        let k := min I.numVars I.weight
        let n := I.numVars
        let recs := flattenLevel m 0 (I.formula.map fun psi => ((true, (0, 0)), psi))
        ((List.range recs.length).filter fun idx => (recs.getD idx defaultForestRec).1.1.2).flatMap
          fun idx =>
            let r := recs.getD idx defaultForestRec
            (List.range k).flatMap fun w =>
              ((List.range n).map fun a => ((k + idx, w), (0, a))) ++
              (List.range r.2.2.length).flatMap fun b =>
                ((List.range n).filter fun a => (r.2.2.getD b []).all (· != a)).map fun a =>
                  ((k + idx, w), (b + 1, a)))
      encI (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) := by
    refine ComputableInPolyTime.flatMapWithInput hleafIdx ?_
    refine ComputableInPolyTime.flatMapWithInput
      (hrk.comp (ComputableInPolyTime.fst encI encUnary)) ?_
    let enc2 := encPair (encPair encI encUnary) encUnary
    have hI2 : ComputableInPolyTime (fun x : _ × ℕ => x.1.1) enc2 encI :=
      (ComputableInPolyTime.fst encI encUnary).comp (ComputableInPolyTime.fst _ _)
    have hidx2 : ComputableInPolyTime (fun x : _ × ℕ => x.1.2) enc2 encUnary :=
      (ComputableInPolyTime.snd encI encUnary).comp (ComputableInPolyTime.fst _ _)
    have hw2 : ComputableInPolyTime (fun x : _ × ℕ => x.2) enc2 encUnary :=
      ComputableInPolyTime.snd _ _
    have hr2 := ComputableInPolyTime.listGetDWithInput (fallback := defaultForestRec)
      (hrecs.comp hI2) hidx2
    have hcls2 := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hr2)
    have hku2 := ComputableInPolyTime.binary_add' (hkb.comp hI2)
      (ComputableInPolyTime.unary_to_binary.comp hidx2)
    have hpart0 : ComputableInPolyTime
        (fun x : (PureNormSATInstance (2 * m + 3) × ℕ) × ℕ =>
          (List.range x.1.1.numVars).map fun a =>
            ((min x.1.1.numVars x.1.1.weight + x.1.2, x.2), (0, a)))
        enc2 (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) := by
      refine ComputableInPolyTime.mapWithInput (hrn.comp hI2) ?_
      exact ((hku2.comp (ComputableInPolyTime.fst enc2 encUnary)).prod
        (ComputableInPolyTime.unary_to_binary.comp
          (hw2.comp (ComputableInPolyTime.fst enc2 encUnary)))).prod
        ((ComputableInPolyTime.const (encOut := encNat) 0).prod
          (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd enc2 encUnary)))
    have hpart1 : ComputableInPolyTime
        (fun x : (PureNormSATInstance (2 * m + 3) × ℕ) × ℕ =>
          let k := min x.1.1.numVars x.1.1.weight
          let r := (flattenLevel m 0 (x.1.1.formula.map fun psi => ((true, (0, 0)), psi))).getD
            x.1.2 defaultForestRec
          (List.range r.2.2.length).flatMap fun b =>
            ((List.range x.1.1.numVars).filter fun a => (r.2.2.getD b []).all (· != a)).map
              fun a => ((k + x.1.2, x.2), (b + 1, a)))
        enc2 (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) := by
      refine ComputableInPolyTime.flatMapWithInput
        (ComputableInPolyTime.range.comp
          ((ComputableInPolyTime.length_list (encList encNat)).comp hcls2)) ?_
      let enc3 := encPair enc2 encUnary
      have h32 : ComputableInPolyTime (fun y : _ × ℕ => y.1) enc3 enc2 :=
        ComputableInPolyTime.fst _ _
      have hb3 : ComputableInPolyTime (fun y : _ × ℕ => y.2) enc3 encUnary :=
        ComputableInPolyTime.snd _ _
      have hfiltA : ComputableInPolyTime
          (fun y : ((PureNormSATInstance (2 * m + 3) × ℕ) × ℕ) × ℕ =>
            let r := (flattenLevel m 0 (y.1.1.1.formula.map fun psi => ((true, (0, 0)), psi))).getD
              y.1.1.2 defaultForestRec
            (List.range y.1.1.1.numVars).filter fun a => (r.2.2.getD y.2 []).all (· != a))
          enc3 (encList encUnary) := by
        refine ComputableInPolyTime.filterWithInput (hrn.comp (hI2.comp h32)) ?_
        let enc4 := encPair enc3 encUnary
        have hcl4 : ComputableInPolyTime
            (fun z : (((PureNormSATInstance (2 * m + 3) × ℕ) × ℕ) × ℕ) × ℕ =>
              let r := (flattenLevel m 0 (z.1.1.1.1.formula.map fun psi =>
                ((true, (0, 0)), psi))).getD z.1.1.1.2 defaultForestRec
              r.2.2.getD z.1.2 []) enc4 (encList encNat) :=
          ComputableInPolyTime.listGetDWithInput (fallback := [])
            (hcls2.comp (h32.comp (ComputableInPolyTime.fst enc3 encUnary)))
            (hb3.comp (ComputableInPolyTime.fst enc3 encUnary))
        refine computableInPolyTime_allWithInput hcl4 ?_
        have hx := ComputableInPolyTime.snd enc4 encNat
        have ha := ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.snd enc3 encUnary).comp (ComputableInPolyTime.fst enc4 encNat))
        exact (poly_bool_not (poly_binary_beq hx ha)).of_enc_eq fun _ =>
          congrArg encBool (by simp [bne])
      refine ComputableInPolyTime.mapWithInput hfiltA ?_
      let enc4 := encPair enc3 encUnary
      have h43 : ComputableInPolyTime (fun z : _ × ℕ => z.1) enc4 enc3 :=
        ComputableInPolyTime.fst _ _
      exact ((hku2.comp (h32.comp h43)).prod
        (ComputableInPolyTime.unary_to_binary.comp (hw2.comp (h32.comp h43)))).prod
        ((ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.unary_to_binary.comp (hb3.comp h43))
          (ComputableInPolyTime.const 1)).prod
          (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd enc3 encUnary)))
    exact hpart0.listAppend' hpart1
  have hgraph : ComputableInPolyTime
      (fun I : PureNormSATInstance (2 * m + 3) =>
        (⟨List.range (min I.numVars I.weight +
            (flattenLevel m 0 (I.formula.map fun psi => ((true, (0, 0)), psi))).length),
          ((List.range (min I.numVars I.weight)).flatMap fun w₁ =>
            ((List.range (min I.numVars I.weight)).filter (· != w₁)).map fun w₂ => (w₁, w₂)) ++
          (((List.range (flattenLevel m 0 (I.formula.map fun psi =>
              ((true, (0, 0)), psi))).length).filter fun idx =>
            !((flattenLevel m 0 (I.formula.map fun psi => ((true, (0, 0)), psi))).getD idx
              defaultForestRec).1.1.1).map fun idx =>
            (min I.numVars I.weight + ((flattenLevel m 0 (I.formula.map fun psi =>
              ((true, (0, 0)), psi))).getD idx defaultForestRec).2.1.1,
             min I.numVars I.weight + idx)) ++
          (((List.range (flattenLevel m 0 (I.formula.map fun psi =>
              ((true, (0, 0)), psi))).length).filter fun idx =>
            ((flattenLevel m 0 (I.formula.map fun psi => ((true, (0, 0)), psi))).getD idx
              defaultForestRec).1.1.2).flatMap fun idx =>
            (List.range (min I.numVars I.weight)).map fun w =>
              (min I.numVars I.weight + idx, w))⟩ : Cslib.Complexity.Graph))
      encI encGraph :=
    (hverts.prod ((hcliqueEdges.listAppend' hforestEdges).listAppend' hleafEdges)).of_enc_eq
      fun _ => rfl
  have hmain := computableInPolyTime_binCSPMk hgraph (hdomW.listAppend' hdomF)
    ((hconWW.listAppend' hconFF).listAppend' hconLW)
  exact (ComputableInPolyTime.ite' hlt
    (ComputableInPolyTime.const (encOut := encBinCSP) unsatBinCSP) hmain).of_enc_eq fun _ =>
    congrArg encBinCSP rfl

/-! ### Main hardness theorems (`lemma:w2d+1hard` and `cor:w2d+1hard-treedepth`) -/

/-- **Lemma `lemma:w2d+1hard`** (`arXiv:2208.12543` Appendix A.1):
for every `d ≥ 2`, `BinCSP` parameterized by the modulator size to a depth-`d` forest is
`W[2d+1]`-hard. -/
theorem lemma_w2d_plus_1_hard (d : ℕ) (hd : 2 ≤ d) :
    WHard (2 * d + 1) encBinCSP (fun I => graphModToDepthForest d I.graph) BinCSP := by
  have hd_eq : 2 * d + 1 = 2 * (d - 1) + 3 := by omega
  have hm_eq : (d - 1) + 1 = d := by omega
  rw [hd_eq]
  refine (WeightedAntiMonotoneNormSAT_wHard (by omega) ⟨d, by omega⟩).trans ?_
  refine FPTReducible.of_computableInPolyTime (computableInPolyTime_oddAntiToBinCSP (d - 1))
    (h := fun k => k + 1) ?_ (oddAntiToBinCSP_mem_iff (d - 1))
  intro I
  have hmod := oddAntiToBinCSP_mod_le (d - 1) I
  rwa [hm_eq] at hmod

/-- **Corollary `cor:w2d+1hard-treedepth`** (`arXiv:2208.12543` Appendix A.1):
for every `d ≥ 2`, `BinCSP` parameterized by the modulator size to treedepth `d` is
`W[2d+1]`-hard. -/
theorem cor_w2d_plus_1_hard_treedepth (d : ℕ) (hd : 2 ≤ d) :
    WHard (2 * d + 1) encBinCSP (fun I => graphModToTreedepth d I.graph) BinCSP := by
  refine (lemma_w2d_plus_1_hard d hd).trans ?_
  exact FPTReducible.of_computableInPolyTime (ComputableInPolyTime.id')
    (h := id) (fun I => modToTreedepthNum_le_modToDepthForestNum d I.graph.induced)
    (fun _ => Iff.rfl)

end

end Papers.arxiv_2208_12543
