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

public import Papers.arxiv_2208_12543.Defs
public import Papers.arxiv_2208_12543.GraphParams
public import Papers.arxiv_2208_12543.NormalizedSAT
public import Papers.arxiv_2208_12543.DowneyFellows
public import Papers.arxiv_2208_12543.ModulatorHard
public import Papers.arxiv_2208_12543.VertexCoverW3
public import Papers.arxiv_2208_12543.ModulatorMemCore
import Papers.arxiv_2208_12543.ModulatorFPT
import Papers.arxiv_2208_12543.WSATNNF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# `W[2d+1]`-Membership and Completeness for Modulator to Treedepth `d`

This module completes the polynomial-time computability proof of `binCSPToNormOdd` and proves
Appendix A.2 (`lemma:in`, `corollary:in2`) and Theorem 3 (`thm:oddW`) of `arXiv:2208.12543`.
-/

namespace Papers.arxiv_2208_12543

open Cslib.Complexity Turing.MultiTapeTM


section PolyModMem

private theorem computableInPolyTime_listSingleton {α : Type} {enc : α ↪ List Bool} :
    ComputableInPolyTime (fun x : α => [x]) enc (encList enc) :=
  ComputableInPolyTime.cons' ComputableInPolyTime.id'
    (ComputableInPolyTime.const (encOut := encList enc) [])

private theorem computableInPolyTime_padFrom1 : ∀ r : ℕ,
    ComputableInPolyTime (padFrom1 r) (encNormFormula 1) (encNormFormula (2 * r + 1))
  | 0 => ComputableInPolyTime.id'
  | r + 1 =>
    computableInPolyTime_listSingleton.comp
      (computableInPolyTime_listSingleton.comp (computableInPolyTime_padFrom1 r))

private theorem computableInPolyTime_padFrom3 : ∀ m : ℕ,
    ComputableInPolyTime (padFrom3 m) (encNormFormula 3) (encNormFormula (2 * (m + 1) + 1))
  | 0 => ComputableInPolyTime.id'
  | m + 1 =>
    computableInPolyTime_listSingleton.comp
      (computableInPolyTime_listSingleton.comp (computableInPolyTime_padFrom3 m))

private abbrev ModCtx :=
  (BinCSPInstance × List ℕ) × (List (ℕ × ℕ) × List (ℕ × ℕ))

private def encModCtx : ModCtx ↪ List Bool :=
  encPair (encPair encBinCSP (encList encNat))
    (encPair (encList (encPair encNat encNat)) (encList (encPair encNat encNat)))

private theorem computableInPolyTime_f5Single :
    ComputableInPolyTime
      (fun p : ModCtx × (ℕ × ℕ) => f5Single p.1.1.1 p.1.1.2 p.1.2.1 p.2.1 p.2.2)
      (encPair encModCtx (encPair encNat encNat)) (encNormFormula 1) := by
  let γ := ModCtx × (ℕ × ℕ)
  let enc0 : γ ↪ List Bool := encPair encModCtx (encPair encNat encNat)
  have hI0 : ComputableInPolyTime (fun p : γ => p.1.1.1) enc0 encBinCSP :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hG0 : ComputableInPolyTime (fun p : γ => p.1.1.1.graph) enc0 encGraph :=
    computableInPolyTime_binCSPGraph hI0
  have hW0 : ComputableInPolyTime (fun p : γ => p.1.1.2) enc0 (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hWlen0 : ComputableInPolyTime (fun p : γ => p.1.1.2.length) enc0 encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hW0
  have hE0 : ComputableInPolyTime (fun p : γ => p.1.2.1) enc0
      (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hM0 : ComputableInPolyTime (fun p : γ => p.1.2.1.length) enc0 encUnary :=
    (ComputableInPolyTime.length_list (encPair encNat encNat)).comp hE0
  have hrangeM : ComputableInPolyTime (fun p : γ => List.range p.1.2.1.length) enc0
      (encList encUnary) :=
    ComputableInPolyTime.range.comp hM0
  have hv0 : ComputableInPolyTime (fun p : γ => p.2.1) enc0 encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hc0 : ComputableInPolyTime (fun p : γ => p.2.2) enc0 encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hfilt : ComputableInPolyTime
      (fun p : γ => (List.range p.1.2.1.length).filter fun m =>
        let e := p.1.2.1.getD m (0, 0)
        let w := p.1.1.2.getD e.1 0
        isAdjB p.1.1.1.graph p.2.1 w && !allowsB p.1.1.1 p.2.1 w p.2.2 e.2)
      enc0 (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput hrangeM ?_
    let enc1 := encPair enc0 encUnary
    have hp1 : ComputableInPolyTime (fun y : γ × ℕ => y.1) enc1 enc0 :=
      ComputableInPolyTime.fst _ _
    have hm1 : ComputableInPolyTime (fun y : γ × ℕ => y.2) enc1 encUnary :=
      ComputableInPolyTime.snd _ _
    have he1 : ComputableInPolyTime (fun y : γ × ℕ => y.1.1.2.1.getD y.2 (0, 0))
        enc1 (encPair encNat encNat) :=
      ComputableInPolyTime.listGetDWithInput (fallback := (0, 0)) (hE0.comp hp1) hm1
    have hidxU : ComputableInPolyTime
        (fun y : γ × ℕ => min y.1.1.1.2.length (y.1.1.2.1.getD y.2 (0, 0)).1) enc1 encUnary :=
      ComputableInPolyTime.binary_min_unary' (hWlen0.comp hp1)
        ((ComputableInPolyTime.fst _ _).comp he1)
    have hw1 : ComputableInPolyTime
        (fun y : γ × ℕ => y.1.1.1.2.getD (y.1.1.2.1.getD y.2 (0, 0)).1 0) enc1 encNat :=
      (ComputableInPolyTime.listGetDWithInput (fallback := 0) (hW0.comp hp1) hidxU).of_enc_eq
        fun y => congrArg encNat <| by
          dsimp only [Function.comp_apply]
          by_cases hlt : (y.1.1.2.1.getD y.2 (0, 0)).1 < y.1.1.1.2.length
          · rw [Nat.min_eq_right hlt.le]
          · have hge : y.1.1.1.2.length ≤ (y.1.1.2.1.getD y.2 (0, 0)).1 := Nat.le_of_not_lt hlt
            rw [Nat.min_eq_left hge, List.getD_eq_default _ _ le_rfl,
              List.getD_eq_default _ _ hge]
    have hadj := computableInPolyTime_isAdjB.comp (((hG0.comp hp1).prod (hv0.comp hp1)).prod hw1)
    have hall := computableInPolyTime_allowsB.comp
      ((hI0.comp hp1).prod (((hv0.comp hp1).prod hw1).prod
        ((hc0.comp hp1).prod ((ComputableInPolyTime.snd _ _).comp he1))))
    exact poly_bool_and hadj (poly_bool_not hall)
  refine (ComputableInPolyTime.mapWithInput hfilt ?_).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)).prod
    (ComputableInPolyTime.const (encOut := encBool) false)

private theorem computableInPolyTime_compatAnc :
    ComputableInPolyTime
      (fun p : (BinCSPInstance × (ℕ × ℕ)) × List (ℕ × ℕ) =>
        compatAnc p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encBinCSP (encPair encNat encNat)) (encList (encPair encNat encNat)))
      encBool := by
  let γ := (BinCSPInstance × (ℕ × ℕ)) × List (ℕ × ℕ)
  let enc0 : γ ↪ List Bool :=
    encPair (encPair encBinCSP (encPair encNat encNat)) (encList (encPair encNat encNat))
  have hI0 : ComputableInPolyTime (fun p : γ => p.1.1) enc0 encBinCSP :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hG0 : ComputableInPolyTime (fun p : γ => p.1.1.graph) enc0 encGraph :=
    computableInPolyTime_binCSPGraph hI0
  have hy0 : ComputableInPolyTime (fun p : γ => p.1.2.1) enc0 encNat :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hcy0 : ComputableInPolyTime (fun p : γ => p.1.2.2) enc0 encNat :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hanc0 : ComputableInPolyTime (fun p : γ => p.2) enc0 (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.snd _ _
  refine (computableInPolyTime_allWithInput hanc0 ?_).of_enc_eq fun _ => rfl
  let enc1 := encPair enc0 (encPair encNat encNat)
  have hp1 : ComputableInPolyTime (fun q : γ × (ℕ × ℕ) => q.1) enc1 enc0 :=
    ComputableInPolyTime.fst _ _
  have ha1 : ComputableInPolyTime (fun q : γ × (ℕ × ℕ) => q.2.1) enc1 encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hca1 : ComputableInPolyTime (fun q : γ × (ℕ × ℕ) => q.2.2) enc1 encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hadj := computableInPolyTime_isAdjB.comp (((hG0.comp hp1).prod (hy0.comp hp1)).prod ha1)
  have hall := computableInPolyTime_allowsB.comp
    ((hI0.comp hp1).prod (((hy0.comp hp1).prod ha1).prod ((hcy0.comp hp1).prod hca1)))
  exact poly_bool_or (poly_bool_not hadj) hall

private theorem computableInPolyTime_f6Form : ∀ r : ℕ,
    ComputableInPolyTime
      (fun p : ModCtx × ((ℕ × ℕ) × List (ℕ × ℕ)) =>
        f6Form r p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2)
      (encPair encModCtx (encPair (encPair encNat encNat) (encList (encPair encNat encNat))))
      (encNormFormula (2 * r + 1))
  | 0 => by
    let γ := ModCtx × ((ℕ × ℕ) × List (ℕ × ℕ))
    let enc0 : γ ↪ List Bool :=
      encPair encModCtx (encPair (encPair encNat encNat) (encList (encPair encNat encNat)))
    have hctx : ComputableInPolyTime (fun p : γ => p.1) enc0 encModCtx :=
      ComputableInPolyTime.fst _ _
    have hvc : ComputableInPolyTime (fun p : γ => p.2.1) enc0 (encPair encNat encNat) :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    exact (computableInPolyTime_f5Single.comp (hctx.prod hvc)).of_enc_eq fun _ => rfl
  | r + 1 => by
    let γ := ModCtx × ((ℕ × ℕ) × List (ℕ × ℕ))
    let enc0 : γ ↪ List Bool :=
      encPair encModCtx (encPair (encPair encNat encNat) (encList (encPair encNat encNat)))
    have hctx : ComputableInPolyTime (fun p : γ => p.1) enc0 encModCtx :=
      ComputableInPolyTime.fst _ _
    have hI : ComputableInPolyTime (fun p : γ => p.1.1.1) enc0 encBinCSP :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hctx)
    have hD : ComputableInPolyTime (fun p : γ => p.1.1.1.domains) enc0
        (encList (encPair encNat encNat)) := computableInPolyTime_binCSPDomains hI
    have hP : ComputableInPolyTime (fun p : γ => p.1.2.2) enc0
        (encList (encPair encNat encNat)) :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hctx)
    have hvc : ComputableInPolyTime (fun p : γ => p.2.1) enc0 (encPair encNat encNat) :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hv : ComputableInPolyTime (fun p : γ => p.2.1.1) enc0 encNat :=
      (ComputableInPolyTime.fst _ _).comp hvc
    have hanc : ComputableInPolyTime (fun p : γ => p.2.2) enc0
        (encList (encPair encNat encNat)) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hf5 : ComputableInPolyTime
        (fun p : γ => padFrom1 (r + 1) (f5Single p.1.1.1 p.1.1.2 p.1.2.1 p.2.1.1 p.2.1.2))
        enc0 (encNormFormula (2 * (r + 1) + 1)) :=
      (computableInPolyTime_padFrom1 (r + 1)).comp
        (computableInPolyTime_f5Single.comp (hctx.prod hvc))
    have hchPairs : ComputableInPolyTime
        (fun p : γ => p.1.2.2.filter fun q => q.2 == p.2.1.1 && q.1 != p.2.1.1)
        enc0 (encList (encPair encNat encNat)) := by
      refine ComputableInPolyTime.filterWithInput hP ?_
      let enc1 := encPair enc0 (encPair encNat encNat)
      have hp1 : ComputableInPolyTime (fun z : γ × (ℕ × ℕ) => z.1) enc1 enc0 :=
        ComputableInPolyTime.fst _ _
      have hq1 : ComputableInPolyTime (fun z : γ × (ℕ × ℕ) => z.2.1) enc1 encNat :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
      have hq2 : ComputableInPolyTime (fun z : γ × (ℕ × ℕ) => z.2.2) enc1 encNat :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
      have hne : ComputableInPolyTime (fun z : γ × (ℕ × ℕ) => z.2.1 != z.1.2.1.1) enc1 encBool :=
        (poly_bool_not (poly_binary_beq hq1 (hv.comp hp1))).of_enc_eq fun _ =>
          congrArg encBool (by simp [bne])
      exact poly_bool_and (poly_binary_beq hq2 (hv.comp hp1)) hne
    have hchildren : ComputableInPolyTime
        (fun p : γ => (p.1.2.2.filter fun q => q.2 == p.2.1.1 && q.1 != p.2.1.1).map Prod.fst)
        enc0 (encList encNat) :=
      (ComputableInPolyTime.mapWithInput hchPairs
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))).of_enc_eq fun _ => rfl
    have hchildForms : ComputableInPolyTime
        (fun p : γ =>
          ((p.1.2.2.filter fun q => q.2 == p.2.1.1 && q.1 != p.2.1.1).map Prod.fst).map fun y =>
            (p.1.1.1.domains.filter fun d => d.1 == y && compatAnc p.1.1.1 y d.2 p.2.2).map fun d =>
              f6Form r p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 y d.2 ((y, d.2) :: p.2.2))
        enc0 (encNormFormula (2 * (r + 1) + 1)) := by
      refine ComputableInPolyTime.mapWithInput hchildren ?_
      let enc1 := encPair enc0 encNat
      have hp1 : ComputableInPolyTime (fun z : γ × ℕ => z.1) enc1 enc0 :=
        ComputableInPolyTime.fst _ _
      have hy1 : ComputableInPolyTime (fun z : γ × ℕ => z.2) enc1 encNat :=
        ComputableInPolyTime.snd _ _
      have hdomFilt : ComputableInPolyTime
          (fun z : γ × ℕ =>
            z.1.1.1.1.domains.filter fun d => d.1 == z.2 && compatAnc z.1.1.1.1 z.2 d.2 z.1.2.2)
          enc1 (encList (encPair encNat encNat)) := by
        refine ComputableInPolyTime.filterWithInput (hD.comp hp1) ?_
        let enc2 := encPair enc1 (encPair encNat encNat)
        have hz2 : ComputableInPolyTime (fun w : (γ × ℕ) × (ℕ × ℕ) => w.1) enc2 enc1 :=
          ComputableInPolyTime.fst _ _
        have hd1 : ComputableInPolyTime (fun w : (γ × ℕ) × (ℕ × ℕ) => w.2.1) enc2 encNat :=
          (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
        have hd2 : ComputableInPolyTime (fun w : (γ × ℕ) × (ℕ × ℕ) => w.2.2) enc2 encNat :=
          (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
        have hcomp := computableInPolyTime_compatAnc.comp
          ((((hI.comp hp1).comp hz2).prod ((hy1.comp hz2).prod hd2)).prod
            ((hanc.comp hp1).comp hz2))
        exact poly_bool_and (poly_binary_beq hd1 (hy1.comp hz2)) hcomp
      refine ComputableInPolyTime.mapWithInput hdomFilt ?_
      let enc2 := encPair enc1 (encPair encNat encNat)
      have hz2 : ComputableInPolyTime (fun w : (γ × ℕ) × (ℕ × ℕ) => w.1) enc2 enc1 :=
        ComputableInPolyTime.fst _ _
      have hy2 : ComputableInPolyTime (fun w : (γ × ℕ) × (ℕ × ℕ) => w.1.2) enc2 encNat :=
        hy1.comp hz2
      have hd2 : ComputableInPolyTime (fun w : (γ × ℕ) × (ℕ × ℕ) => w.2.2) enc2 encNat :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
      have hnewAnc : ComputableInPolyTime
          (fun w : (γ × ℕ) × (ℕ × ℕ) => (w.1.2, w.2.2) :: w.1.1.2.2)
          enc2 (encList (encPair encNat encNat)) :=
        ComputableInPolyTime.cons' (hy2.prod hd2) ((hanc.comp hp1).comp hz2)
      exact (computableInPolyTime_f6Form r).comp
        (((hctx.comp hp1).comp hz2).prod ((hy2.prod hd2).prod hnewAnc))
    exact (hf5.listAppend' hchildForms).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_binCSPToNormOdd (m : ℕ) :
    ComputableInPolyTime (binCSPToNormOdd m) encBinCSP (encNormSAT (2 * (m + 1) + 1)) := by
  have hI : ComputableInPolyTime (fun I : BinCSPInstance => I) encBinCSP encBinCSP :=
    ComputableInPolyTime.id'
  have hG : ComputableInPolyTime BinCSPInstance.graph encBinCSP encGraph :=
    computableInPolyTime_binCSPGraph hI
  have hD : ComputableInPolyTime BinCSPInstance.domains encBinCSP
      (encList (encPair encNat encNat)) := computableInPolyTime_binCSPDomains hI
  have hres : ComputableInPolyTime
      (fun I : BinCSPInstance => approxModTreedepth (m + 1) I.graph)
      encBinCSP (encPair (encList encNat) (encList (encPair encNat encNat))) :=
    (computableInPolyTime_approxModTreedepth (m + 1)).comp hG
  have hW : ComputableInPolyTime
      (fun I : BinCSPInstance => (approxModTreedepth (m + 1) I.graph).1)
      encBinCSP (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp hres
  have hP : ComputableInPolyTime
      (fun I : BinCSPInstance => (approxModTreedepth (m + 1) I.graph).2)
      encBinCSP (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.snd _ _).comp hres
  have hk : ComputableInPolyTime
      (fun I : BinCSPInstance => (approxModTreedepth (m + 1) I.graph).1.length)
      encBinCSP encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hW
  have hrangeK : ComputableInPolyTime
      (fun I : BinCSPInstance => List.range (approxModTreedepth (m + 1) I.graph).1.length)
      encBinCSP (encList encUnary) :=
    ComputableInPolyTime.range.comp hk
  -- `entries := vcEntries W I.domains`
  have hEntries : ComputableInPolyTime
      (fun I : BinCSPInstance =>
        vcEntries (approxModTreedepth (m + 1) I.graph).1 I.domains)
      encBinCSP (encList (encPair encNat encNat)) := by
    simp only [vcEntries_eq]
    refine ComputableInPolyTime.flatMapWithInput hrangeK ?_
    let enc1 := encPair encBinCSP encUnary
    have hI1 : ComputableInPolyTime (fun p : BinCSPInstance × ℕ => p.1) enc1 encBinCSP :=
      ComputableInPolyTime.fst _ _
    have hidx1 : ComputableInPolyTime (fun p : BinCSPInstance × ℕ => p.2) enc1 encUnary :=
      ComputableInPolyTime.snd _ _
    have hw1 : ComputableInPolyTime
        (fun p : BinCSPInstance × ℕ => (approxModTreedepth (m + 1) p.1.graph).1.getD p.2 0)
        enc1 encNat :=
      ComputableInPolyTime.listGetDWithInput (fallback := 0) (hW.comp hI1) hidx1
    have hfilt : ComputableInPolyTime
        (fun p : BinCSPInstance × ℕ => p.1.domains.filter fun d =>
          d.1 == (approxModTreedepth (m + 1) p.1.graph).1.getD p.2 0)
        enc1 (encList (encPair encNat encNat)) := by
      refine ComputableInPolyTime.filterWithInput (hD.comp hI1) ?_
      let enc2 := encPair enc1 (encPair encNat encNat)
      exact poly_binary_beq ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
        (hw1.comp (ComputableInPolyTime.fst _ _))
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    let enc2 := encPair enc1 (encPair encNat encNat)
    exact (ComputableInPolyTime.unary_to_binary.comp
      (hidx1.comp (ComputableInPolyTime.fst _ _))).prod
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hM : ComputableInPolyTime
      (fun I : BinCSPInstance =>
        (vcEntries (approxModTreedepth (m + 1) I.graph).1 I.domains).length)
      encBinCSP encUnary :=
    (ComputableInPolyTime.length_list (encPair encNat encNat)).comp hEntries
  have hrangeM : ComputableInPolyTime
      (fun I : BinCSPInstance =>
        List.range (vcEntries (approxModTreedepth (m + 1) I.graph).1 I.domains).length)
      encBinCSP (encList encUnary) :=
    ComputableInPolyTime.range.comp hM
  -- `modF1`
  have hF1 : ComputableInPolyTime
      (fun I : BinCSPInstance =>
        modF1 (approxModTreedepth (m + 1) I.graph).1
          (vcEntries (approxModTreedepth (m + 1) I.graph).1 I.domains))
      encBinCSP (encNormFormula 3) := by
    simp only [modF1_eq]
    refine ComputableInPolyTime.mapWithInput hrangeK ?_
    let enc1 := encPair encBinCSP encUnary
    have hI1 : ComputableInPolyTime (fun p : BinCSPInstance × ℕ => p.1) enc1 encBinCSP :=
      ComputableInPolyTime.fst _ _
    have hidx1 : ComputableInPolyTime (fun p : BinCSPInstance × ℕ => p.2) enc1 encUnary :=
      ComputableInPolyTime.snd _ _
    have hfilt : ComputableInPolyTime
        (fun p : BinCSPInstance × ℕ =>
          (List.range (vcEntries (approxModTreedepth (m + 1) p.1.graph).1
            p.1.domains).length).filter
            fun q =>
              ((vcEntries (approxModTreedepth (m + 1) p.1.graph).1 p.1.domains).getD q (0, 0)).1 ==
                p.2)
        enc1 (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrangeM.comp hI1) ?_
      let enc2 := encPair enc1 encUnary
      have he2 := ComputableInPolyTime.listGetDWithInput (fallback := (0, 0))
        ((hEntries.comp hI1).comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _)
      exact poly_binary_beq ((ComputableInPolyTime.fst _ _).comp he2)
        (ComputableInPolyTime.unary_to_binary.comp (hidx1.comp (ComputableInPolyTime.fst _ _)))
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    exact computableInPolyTime_listSingleton.comp
      ((ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)).prod
        (ComputableInPolyTime.const (encOut := encBool) true))
  -- `modF2`
  have hF2 : ComputableInPolyTime
      (fun I : BinCSPInstance =>
        modF2 I (approxModTreedepth (m + 1) I.graph).1
          (vcEntries (approxModTreedepth (m + 1) I.graph).1 I.domains))
      encBinCSP (encNormFormula 3) := by
    simp only [modF2_eq]
    refine ComputableInPolyTime.flatMapWithInput hrangeK ?_
    let enc1 := encPair encBinCSP encUnary
    have hI1 : ComputableInPolyTime (fun p : BinCSPInstance × ℕ => p.1) enc1 encBinCSP :=
      ComputableInPolyTime.fst _ _
    have hi1 : ComputableInPolyTime (fun p : BinCSPInstance × ℕ => p.2) enc1 encUnary :=
      ComputableInPolyTime.snd _ _
    have hwi1 : ComputableInPolyTime
        (fun p : BinCSPInstance × ℕ => (approxModTreedepth (m + 1) p.1.graph).1.getD p.2 0)
        enc1 encNat :=
      ComputableInPolyTime.listGetDWithInput (fallback := 0) (hW.comp hI1) hi1
    have hfiltJ : ComputableInPolyTime
        (fun p : BinCSPInstance × ℕ =>
          (List.range (approxModTreedepth (m + 1) p.1.graph).1.length).filter fun j =>
            isAdjB p.1.graph ((approxModTreedepth (m + 1) p.1.graph).1.getD p.2 0)
              ((approxModTreedepth (m + 1) p.1.graph).1.getD j 0))
        enc1 (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrangeK.comp hI1) ?_
      let enc2 := encPair enc1 encUnary
      have hp2 : ComputableInPolyTime (fun q : (BinCSPInstance × ℕ) × ℕ => q.1) enc2 enc1 :=
        ComputableInPolyTime.fst _ _
      have hj2 : ComputableInPolyTime (fun q : (BinCSPInstance × ℕ) × ℕ => q.2) enc2 encUnary :=
        ComputableInPolyTime.snd _ _
      have hwj2 := ComputableInPolyTime.listGetDWithInput (fallback := 0)
        ((hW.comp hI1).comp hp2) hj2
      exact computableInPolyTime_isAdjB.comp
        ((((hG.comp hI1).comp hp2).prod (hwi1.comp hp2)).prod hwj2)
    refine ComputableInPolyTime.mapWithInput hfiltJ ?_
    let enc2 := encPair enc1 encUnary
    have hp2 : ComputableInPolyTime (fun q : (BinCSPInstance × ℕ) × ℕ => q.1) enc2 enc1 :=
      ComputableInPolyTime.fst _ _
    have hI2 : ComputableInPolyTime (fun q : (BinCSPInstance × ℕ) × ℕ => q.1.1) enc2 encBinCSP :=
      hI1.comp hp2
    have hi2 : ComputableInPolyTime (fun q : (BinCSPInstance × ℕ) × ℕ => q.1.2) enc2 encUnary :=
      hi1.comp hp2
    have hj2 : ComputableInPolyTime (fun q : (BinCSPInstance × ℕ) × ℕ => q.2) enc2 encUnary :=
      ComputableInPolyTime.snd _ _
    have hwi2 := hwi1.comp hp2
    have hwj2 := ComputableInPolyTime.listGetDWithInput (fallback := 0) (hW.comp hI2) hj2
    have hfm1 : ComputableInPolyTime
        (fun q : (BinCSPInstance × ℕ) × ℕ =>
          (List.range (vcEntries (approxModTreedepth (m + 1) q.1.1.graph).1
              q.1.1.domains).length).filter fun m₁ =>
            ((vcEntries (approxModTreedepth (m + 1) q.1.1.graph).1 q.1.1.domains).getD
              m₁ (0, 0)).1 == q.1.2)
        enc2 (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrangeM.comp hI2) ?_
      let enc3 := encPair enc2 encUnary
      have he3 := ComputableInPolyTime.listGetDWithInput (fallback := (0, 0))
        ((hEntries.comp hI2).comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _)
      exact poly_binary_beq ((ComputableInPolyTime.fst _ _).comp he3)
        (ComputableInPolyTime.unary_to_binary.comp (hi2.comp (ComputableInPolyTime.fst _ _)))
    refine ComputableInPolyTime.flatMapWithInput hfm1 ?_
    let enc3 := encPair enc2 encUnary
    have hq3 : ComputableInPolyTime (fun r : ((BinCSPInstance × ℕ) × ℕ) × ℕ => r.1) enc3 enc2 :=
      ComputableInPolyTime.fst _ _
    have hm13 : ComputableInPolyTime (fun r : ((BinCSPInstance × ℕ) × ℕ) × ℕ => r.2)
        enc3 encUnary :=
      ComputableInPolyTime.snd _ _
    have he13 := ComputableInPolyTime.listGetDWithInput (fallback := (0, 0))
      ((hEntries.comp hI2).comp hq3) hm13
    have hfm2 : ComputableInPolyTime
        (fun r : ((BinCSPInstance × ℕ) × ℕ) × ℕ =>
          (List.range (vcEntries (approxModTreedepth (m + 1) r.1.1.1.graph).1
              r.1.1.1.domains).length).filter fun m₂ =>
            ((vcEntries (approxModTreedepth (m + 1) r.1.1.1.graph).1 r.1.1.1.domains).getD
              m₂ (0, 0)).1 == r.1.2 &&
            allowsB r.1.1.1
              ((approxModTreedepth (m + 1) r.1.1.1.graph).1.getD r.1.1.2 0)
              ((approxModTreedepth (m + 1) r.1.1.1.graph).1.getD r.1.2 0)
              ((vcEntries (approxModTreedepth (m + 1) r.1.1.1.graph).1 r.1.1.1.domains).getD
                r.2 (0, 0)).2
              ((vcEntries (approxModTreedepth (m + 1) r.1.1.1.graph).1 r.1.1.1.domains).getD
                m₂ (0, 0)).2)
        enc3 (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput ((hrangeM.comp hI2).comp hq3) ?_
      let enc4 := encPair enc3 encUnary
      have hr4 : ComputableInPolyTime (fun s : _ × ℕ => s.1) enc4 enc3 :=
        ComputableInPolyTime.fst _ _
      have hm24 : ComputableInPolyTime (fun s : _ × ℕ => s.2) enc4 encUnary :=
        ComputableInPolyTime.snd _ _
      have he24 := ComputableInPolyTime.listGetDWithInput (fallback := (0, 0))
        (((hEntries.comp hI2).comp hq3).comp hr4) hm24
      have hcond1 := poly_binary_beq ((ComputableInPolyTime.fst _ _).comp he24)
        (ComputableInPolyTime.unary_to_binary.comp ((hj2.comp hq3).comp hr4))
      have hcond2 := computableInPolyTime_allowsB.comp
        ((((hI2.comp hq3).comp hr4).prod
          ((((hwi2.comp hq3).comp hr4).prod ((hwj2.comp hq3).comp hr4)).prod
            (((ComputableInPolyTime.snd _ _).comp (he13.comp hr4)).prod
              ((ComputableInPolyTime.snd _ _).comp he24)))))
      exact poly_bool_and hcond1 hcond2
    refine ComputableInPolyTime.mapWithInput hfm2 ?_
    let enc4 := encPair enc3 encUnary
    have hlit1 : ComputableInPolyTime (fun s : (((BinCSPInstance × ℕ) × ℕ) × ℕ) × ℕ =>
        (s.1.2, true)) enc4 (encNormFormula 0) :=
      (ComputableInPolyTime.unary_to_binary.comp
        (hm13.comp (ComputableInPolyTime.fst _ _))).prod
        (ComputableInPolyTime.const (encOut := encBool) true)
    have hlit2 : ComputableInPolyTime (fun s : (((BinCSPInstance × ℕ) × ℕ) × ℕ) × ℕ =>
        (s.2, true)) enc4 (encNormFormula 0) :=
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)).prod
        (ComputableInPolyTime.const (encOut := encBool) true)
    exact ComputableInPolyTime.cons' hlit1 (computableInPolyTime_listSingleton.comp hlit2)
  -- `modF7`
  have hctx : ComputableInPolyTime
      (fun I : BinCSPInstance =>
        ((I, (approxModTreedepth (m + 1) I.graph).1),
          (vcEntries (approxModTreedepth (m + 1) I.graph).1 I.domains,
           (approxModTreedepth (m + 1) I.graph).2)))
      encBinCSP encModCtx :=
    (hI.prod hW).prod (hEntries.prod hP)
  have hF7 : ComputableInPolyTime
      (fun I : BinCSPInstance =>
        modF7 m I (approxModTreedepth (m + 1) I.graph).1
          (vcEntries (approxModTreedepth (m + 1) I.graph).1 I.domains)
          (approxModTreedepth (m + 1) I.graph).2)
      encBinCSP (encNormFormula (2 * (m + 1) + 1)) := by
    simp only [modF7_eq]
    have hrootPairs : ComputableInPolyTime
        (fun I : BinCSPInstance =>
          (approxModTreedepth (m + 1) I.graph).2.filter fun p => p.1 == p.2)
        encBinCSP (encList (encPair encNat encNat)) := by
      refine ComputableInPolyTime.filterWithInput hP ?_
      let enc1 := encPair encBinCSP (encPair encNat encNat)
      exact poly_binary_beq ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    have hroots : ComputableInPolyTime
        (fun I : BinCSPInstance =>
          ((approxModTreedepth (m + 1) I.graph).2.filter fun p => p.1 == p.2).map Prod.fst)
        encBinCSP (encList encNat) :=
      (ComputableInPolyTime.mapWithInput hrootPairs
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))).of_enc_eq fun _ => rfl
    refine ComputableInPolyTime.mapWithInput hroots ?_
    let enc1 := encPair encBinCSP encNat
    have hI1 : ComputableInPolyTime (fun p : BinCSPInstance × ℕ => p.1) enc1 encBinCSP :=
      ComputableInPolyTime.fst _ _
    have hr1 : ComputableInPolyTime (fun p : BinCSPInstance × ℕ => p.2) enc1 encNat :=
      ComputableInPolyTime.snd _ _
    have hdomFilt : ComputableInPolyTime
        (fun p : BinCSPInstance × ℕ => p.1.domains.filter fun d => d.1 == p.2)
        enc1 (encList (encPair encNat encNat)) := by
      refine ComputableInPolyTime.filterWithInput (hD.comp hI1) ?_
      let enc2 := encPair enc1 (encPair encNat encNat)
      exact poly_binary_beq ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
        (hr1.comp (ComputableInPolyTime.fst _ _))
    refine ComputableInPolyTime.mapWithInput hdomFilt ?_
    let enc2 := encPair enc1 (encPair encNat encNat)
    have hp2 : ComputableInPolyTime (fun q : (BinCSPInstance × ℕ) × (ℕ × ℕ) => q.1) enc2 enc1 :=
      ComputableInPolyTime.fst _ _
    have hr2 : ComputableInPolyTime (fun q : (BinCSPInstance × ℕ) × (ℕ × ℕ) => q.1.2) enc2 encNat :=
      hr1.comp hp2
    have hc2 : ComputableInPolyTime (fun q : (BinCSPInstance × ℕ) × (ℕ × ℕ) => q.2.2) enc2 encNat :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hpair2 := hr2.prod hc2
    exact (computableInPolyTime_f6Form m).comp
      (((hctx.comp hI1).comp hp2).prod
        (hpair2.prod (computableInPolyTime_listSingleton.comp hpair2)))
  have hform : ComputableInPolyTime
      (fun I : BinCSPInstance => (binCSPToNormOdd m I).formula)
      encBinCSP (encNormFormula (2 * (m + 1) + 1)) :=
    ((((computableInPolyTime_padFrom3 m).comp hF1).listAppend'
      ((computableInPolyTime_padFrom3 m).comp hF2)).listAppend' hF7).of_enc_eq fun _ =>
        congrArg (encNormFormula (2 * (m + 1) + 1)) rfl
  exact (hM.prod (hform.prod (ComputableInPolyTime.unary_to_binary.comp hk))).of_enc_eq fun _ => rfl

end PolyModMem

/-! ### Main membership and completeness theorems (`lemma:in`, `corollary:in2`, `thm:oddW`) -/

public section

/-- At depth `1`, modulator to a depth-`1` forest also coincides with the vertex cover number. -/
theorem graphModToDepthForest_one_eq_vertexCoverNum (G : Cslib.Complexity.Graph) :
    graphModToDepthForest 1 G = G.vertexCoverNum := by
  apply le_antisymm
  · rw [graphModToDepthForest_eq, modToDepthForestNum_le_iff]
    obtain ⟨S, hS_card, hS_vc⟩ := SimpleGraph.vertexCoverNum_exists (G := G.induced)
    refine ⟨S, ?_, ?_⟩
    · rw [Set.ncard_def, hS_card]
      exact le_rfl
    · refine ⟨⟨fun x => x, 1, fun _ => ⟨0, by decide, rfl⟩⟩, le_rfl, ?_⟩
      ext u v
      simp only [SimpleGraph.induce_adj, RootedForest.toSimpleGraph_adj]
      constructor
      · intro huv
        exfalso
        rcases hS_vc huv with hu | hv
        · exact u.2 hu
        · exact v.2 hv
      · rintro ⟨hne, h | h⟩
        · exact (hne h).elim
        · exact (hne h.symm).elim
  · rw [← graphModToTreedepth_one_eq_vertexCoverNum G]
    exact modToTreedepthNum_le_modToDepthForestNum 1 G.induced

/-- **Lemma `lemma:in`** (`arXiv:2208.12543` Appendix A.2):
for every `d ≥ 1`, `BinCSP` parameterized by the modulator size to treedepth `d` belongs to
`W[2d+1]`. -/
theorem lem_mod_treedepth_membership (d : ℕ) (hd : 1 ≤ d) :
    BinCSP ∈ W (2 * d + 1) encBinCSP (fun I => graphModToTreedepth d I.graph) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨t, ht⟩ := WeightedNormSAT_mem_W (2 * (m + 1) + 1)
  exact ⟨t, (FPTReducible.of_computableInPolyTime (computableInPolyTime_binCSPToNormOdd m)
    (h := fun k => tdObstructionBound (m + 1) * k)
    (binCSPToNormOdd_weight_le m) (binCSPToNormOdd_mem_iff m)).trans ht⟩

/-- **Corollary `corollary:in2`** (`arXiv:2208.12543` Appendix A.2):
for every `d ≥ 1`, `BinCSP` parameterized by the modulator size to a depth-`d` forest belongs to
`W[2d+1]`. -/
theorem cor_mod_depthForest_membership (d : ℕ) (hd : 1 ≤ d) :
    BinCSP ∈ W (2 * d + 1) encBinCSP (fun I => graphModToDepthForest d I.graph) := by
  obtain ⟨t, ht⟩ := lem_mod_treedepth_membership d hd
  exact ⟨t, (FPTReducible.of_computableInPolyTime ComputableInPolyTime.id' (h := id)
    (fun I : BinCSPInstance => modToTreedepthNum_le_modToDepthForestNum d I.graph.induced)
    (fun _ => Iff.rfl)).trans ht⟩

/-- **Theorem `thm:oddW` (treedepth modulator)** (`arXiv:2208.12543` Theorem 3):
for every integer `d ≥ 1`, `BinCSP` parameterized by the minimum size of a modulator to treedepth
at most `d` is `W[2d+1]`-complete. -/
theorem thm_oddW_treedepth (d : ℕ) (hd : 1 ≤ d) :
    WComplete (2 * d + 1) encBinCSP (fun I => graphModToTreedepth d I.graph) BinCSP := by
  refine ⟨lem_mod_treedepth_membership d hd, ?_⟩
  by_cases hd1 : d = 1
  · subst hd1
    refine lemma_w3hard.trans ?_
    exact FPTReducible.of_computableInPolyTime ComputableInPolyTime.id' (h := id)
      (fun I : BinCSPInstance => (graphModToTreedepth_one_eq_vertexCoverNum I.graph).le)
      (fun _ => Iff.rfl)
  · exact cor_w2d_plus_1_hard_treedepth d (by omega)

/-- **Theorem `thm:oddW` (depth-`d` forest modulator)** (`arXiv:2208.12543` Theorem 3):
for every integer `d ≥ 1`, `BinCSP` parameterized by the minimum size of a modulator to a forest
of depth at most `d` is `W[2d+1]`-complete. -/
theorem thm_oddW_depthForest (d : ℕ) (hd : 1 ≤ d) :
    WComplete (2 * d + 1) encBinCSP (fun I => graphModToDepthForest d I.graph) BinCSP := by
  refine ⟨cor_mod_depthForest_membership d hd, ?_⟩
  by_cases hd1 : d = 1
  · subst hd1
    refine lemma_w3hard.trans ?_
    exact FPTReducible.of_computableInPolyTime ComputableInPolyTime.id' (h := id)
      (fun I : BinCSPInstance => (graphModToDepthForest_one_eq_vertexCoverNum I.graph).le)
      (fun _ => Iff.rfl)
  · exact lemma_w2d_plus_1_hard d (by omega)

end

end Papers.arxiv_2208_12543
