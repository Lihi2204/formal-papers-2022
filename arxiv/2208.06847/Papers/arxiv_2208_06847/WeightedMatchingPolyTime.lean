module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor V. Fomin, Petr A. Golovach, Tanmay
   Inamdar, Nidhi Purohit, Saket Saurabh, "Exact Exponential Algorithms for Clustering
   Problems", arXiv:2208.06847, https://arxiv.org/abs/2208.06847. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06847.WeightedMatching
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import Papers.arxiv_2208_06847.WeightedMatchingDualPolyTime
import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Correctness
import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Complexity of Edmonds' Blossom Lifting & `edmondsMWPM`

Certifies `Turing.MultiTapeTM.ComputableInPolyTime` for the recursive blossom-lifting pass
(`liftMatching`), matching weight evaluation (`matchingWeight`), and top-level minimum-weight
perfect matching algorithm `edmondsMWPM`, building on `WeightedMatchingDualPolyTime.lean`.

## Main results

* `Papers.arxiv_2208_06847.computableInPolyTime_matchingWeight`
* `Papers.arxiv_2208_06847.computableInPolyTime_edmondsMWPM`
-/

public section

namespace Papers.arxiv_2208_06847

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Blossom Lifting & `edmondsMWPM` in Polynomial Time -/

private theorem computableInPolyTime_subBlossoms :
    ComputableInPolyTime (fun p : List (List ℕ × ℤ) × List ℕ ↦ subBlossoms p.1 p.2)
      (encPair encBlossoms (encList encNat)) encBlossoms :=
  (filterWithInput (fst _ _)
    (computableInPolyTime_isProperSubList.comp
      (((fst _ _).comp (snd _ _)).prod ((snd _ _).comp (fst _ _))))).of_enc_eq
    fun _ ↦ congrArg _ rfl

private theorem computableInPolyTime_blossomChildrenGraph :
    ComputableInPolyTime
      (fun p : (WeightedGraph × DualState) × List ℕ ↦
        blossomChildrenGraph p.1.1 p.1.2.y p.1.2.blossoms p.2)
      (encPair (encPair encWeightedGraph encDualState) (encList encNat)) encGraph := by
  let encGS := encPair encWeightedGraph encDualState
  let encIn := encPair encGS (encList encNat)
  have hG : ComputableInPolyTime (fun p : (WeightedGraph × DualState) × List ℕ ↦ p.1.1)
      encIn encWeightedGraph := (fst _ _).comp (fst _ _)
  have hst : ComputableInPolyTime (fun p : (WeightedGraph × DualState) × List ℕ ↦ p.1.2)
      encIn encDualState := (snd _ _).comp (fst _ _)
  have hy : ComputableInPolyTime (fun p : (WeightedGraph × DualState) × List ℕ ↦ p.1.2.y)
      encIn (encList encIntBin) := encDualState_y_polyTime hst
  have hbl : ComputableInPolyTime (fun p : (WeightedGraph × DualState) × List ℕ ↦ p.1.2.blossoms)
      encIn encBlossoms := encDualState_blossoms_polyTime hst
  have hB : ComputableInPolyTime (fun p : (WeightedGraph × DualState) × List ℕ ↦ p.2)
      encIn (encList encNat) := snd _ _
  have hsubs : ComputableInPolyTime
      (fun p : (WeightedGraph × DualState) × List ℕ ↦ subBlossoms p.1.2.blossoms p.2)
      encIn encBlossoms := computableInPolyTime_subBlossoms.comp (hbl.prod hB)
  have hverts : ComputableInPolyTime
      (fun p : (WeightedGraph × DualState) × List ℕ ↦
        (List.range p.1.1.numVerts).filter fun v ↦
          p.2.contains v && decide (repNode (subBlossoms p.1.2.blossoms p.2) v = v))
      encIn (encList encNat) :=
    filterWithInput (computableInPolyTime_rangeNat' (encWeightedGraph_numVerts_polyTime hG))
      (bool_and.comp ((contains (hB.comp (fst encIn encNat)) (snd encIn encNat)).prod
        (computableInPolyTime_beq
          (computableInPolyTime_repNode.comp
            ((hsubs.comp (fst encIn encNat)).prod (snd encIn encNat))) (snd encIn encNat))))
  have hedges : ComputableInPolyTime
      (fun p : (WeightedGraph × DualState) × List ℕ ↦
        p.2.flatMap fun u ↦
          (p.2.filter fun v ↦
            decide (repNode (subBlossoms p.1.2.blossoms p.2) u ≠
              repNode (subBlossoms p.1.2.blossoms p.2) v) &&
              isTightEdge p.1.1 p.1.2.y p.1.2.blossoms u v).map fun v ↦
                (repNode (subBlossoms p.1.2.blossoms p.2) u,
                  repNode (subBlossoms p.1.2.blossoms p.2) v))
      encIn (encList (encPair encNat encNat)) := by
    refine flatMapWithInput hB ?_
    let encU := encPair encIn encNat
    let encUV := encPair encU encNat
    have hsubs1 : ComputableInPolyTime
        (fun q : ((WeightedGraph × DualState) × List ℕ) × ℕ ↦
          subBlossoms q.1.1.2.blossoms q.1.2)
        encU encBlossoms := hsubs.comp (fst encIn encNat)
    have hru1 : ComputableInPolyTime
        (fun q : ((WeightedGraph × DualState) × List ℕ) × ℕ ↦
          repNode (subBlossoms q.1.1.2.blossoms q.1.2) q.2)
        encU encNat := computableInPolyTime_repNode.comp (hsubs1.prod (snd encIn encNat))
    have hcfg2 : ComputableInPolyTime
        (fun r : (((WeightedGraph × DualState) × List ℕ) × ℕ) × ℕ ↦
          ((r.1.1.1.1, r.1.1.1.2.y), r.1.1.1.2.blossoms))
        encUV encDualCfg :=
      (((hG.comp (fst encIn encNat)).comp (fst encU encNat)).prod
        ((hy.comp (fst encIn encNat)).comp (fst encU encNat))).prod
        ((hbl.comp (fst encIn encNat)).comp (fst encU encNat))
    have hfilt : ComputableInPolyTime
        (fun q : ((WeightedGraph × DualState) × List ℕ) × ℕ ↦
          q.1.2.filter fun v ↦
            decide (repNode (subBlossoms q.1.1.2.blossoms q.1.2) q.2 ≠
              repNode (subBlossoms q.1.1.2.blossoms q.1.2) v) &&
              isTightEdge q.1.1.1 q.1.1.2.y q.1.1.2.blossoms q.2 v)
        encU (encList encNat) :=
      filterWithInput (hB.comp (fst encIn encNat))
        (bool_and.comp
          ((computableInPolyTime_bne (hru1.comp (fst encU encNat))
            (computableInPolyTime_repNode.comp
              ((hsubs1.comp (fst encU encNat)).prod (snd encU encNat)))).prod
           (computableInPolyTime_isTightEdge.comp
             ((hcfg2.prod ((snd encIn encNat).comp (fst encU encNat))).prod (snd encU encNat)))))
    exact mapWithInput hfilt ((hru1.comp (fst encU encNat)).prod
      (computableInPolyTime_repNode.comp
        ((hsubs1.comp (fst encU encNat)).prod (snd encU encNat))))
  exact (encGraph_mk_polyTime hverts hedges).of_enc_eq fun _ ↦ congrArg _ rfl

private theorem computableInPolyTime_findTightEdgeBetweenSelf :
    ComputableInPolyTime
      (fun p : (WeightedGraph × DualState) × (ℕ × ℕ) ↦
        findTightEdgeBetween p.1.1 p.1.2.y p.1.2.blossoms p.1.2.blossoms p.2.1 p.2.2)
      (encPair (encPair encWeightedGraph encDualState) (encPair encNat encNat))
      (encPair encNat encNat) := by
  let encGS := encPair encWeightedGraph encDualState
  let encIn := encPair encGS (encPair encNat encNat)
  have hG : ComputableInPolyTime (fun p : (WeightedGraph × DualState) × (ℕ × ℕ) ↦ p.1.1)
      encIn encWeightedGraph := (fst _ _).comp (fst _ _)
  have hst : ComputableInPolyTime (fun p : (WeightedGraph × DualState) × (ℕ × ℕ) ↦ p.1.2)
      encIn encDualState := (snd _ _).comp (fst _ _)
  have hy : ComputableInPolyTime (fun p : (WeightedGraph × DualState) × (ℕ × ℕ) ↦ p.1.2.y)
      encIn (encList encIntBin) := encDualState_y_polyTime hst
  have hbl : ComputableInPolyTime (fun p : (WeightedGraph × DualState) × (ℕ × ℕ) ↦ p.1.2.blossoms)
      encIn encBlossoms := encDualState_blossoms_polyTime hst
  have hr1 : ComputableInPolyTime (fun p : (WeightedGraph × DualState) × (ℕ × ℕ) ↦ p.2.1)
      encIn encNat := (fst _ _).comp (snd _ _)
  have hr2 : ComputableInPolyTime (fun p : (WeightedGraph × DualState) × (ℕ × ℕ) ↦ p.2.2)
      encIn encNat := (snd _ _).comp (snd _ _)
  have hrng : ComputableInPolyTime
      (fun p : (WeightedGraph × DualState) × (ℕ × ℕ) ↦ List.range p.1.1.numVerts)
      encIn (encList encNat) :=
    computableInPolyTime_rangeNat' (encWeightedGraph_numVerts_polyTime hG)
  have hinner : ComputableInPolyTime
      (fun p : (WeightedGraph × DualState) × (ℕ × ℕ) ↦
        ((List.range p.1.1.numVerts).flatMap fun u ↦
          if decide (repNode p.1.2.blossoms u = p.2.1) then
            (List.range p.1.1.numVerts).flatMap fun v ↦
              if decide (repNode p.1.2.blossoms v = p.2.2) &&
                  isTightEdge p.1.1 p.1.2.y p.1.2.blossoms u v then [(u, v)] else []
          else []).headD (0, 0))
      encIn (encPair encNat encNat) := by
    refine listHeadDWithInput (flatMapWithInput hrng ?_) (const (0, 0))
    let encU := encPair encIn encNat
    have hru : ComputableInPolyTime
        (fun q : ((WeightedGraph × DualState) × (ℕ × ℕ)) × ℕ ↦ repNode q.1.1.2.blossoms q.2)
        encU encNat :=
      computableInPolyTime_repNode.comp ((hbl.comp (fst encIn encNat)).prod (snd encIn encNat))
    refine (computableInPolyTime_beq hru (hr1.comp (fst encIn encNat))).ite ?_ (const [])
    refine flatMapWithInput (hrng.comp (fst encIn encNat)) ?_
    let encUV := encPair encU encNat
    have hrv : ComputableInPolyTime
        (fun r : (((WeightedGraph × DualState) × (ℕ × ℕ)) × ℕ) × ℕ ↦
          repNode r.1.1.1.2.blossoms r.2)
        encUV encNat :=
      computableInPolyTime_repNode.comp
        (((hbl.comp (fst encIn encNat)).comp (fst encU encNat)).prod (snd encU encNat))
    have hcfg2 : ComputableInPolyTime
        (fun r : (((WeightedGraph × DualState) × (ℕ × ℕ)) × ℕ) × ℕ ↦
          ((r.1.1.1.1, r.1.1.1.2.y), r.1.1.1.2.blossoms))
        encUV encDualCfg :=
      (((hG.comp (fst encIn encNat)).comp (fst encU encNat)).prod
        ((hy.comp (fst encIn encNat)).comp (fst encU encNat))).prod
        ((hbl.comp (fst encIn encNat)).comp (fst encU encNat))
    have ht : ComputableInPolyTime
        (fun r : (((WeightedGraph × DualState) × (ℕ × ℕ)) × ℕ) × ℕ ↦
          isTightEdge r.1.1.1.1 r.1.1.1.2.y r.1.1.1.2.blossoms r.1.2 r.2)
        encUV encBool :=
      computableInPolyTime_isTightEdge.comp
        ((hcfg2.prod ((snd encIn encNat).comp (fst encU encNat))).prod (snd encU encNat))
    have hpair : ComputableInPolyTime
        (fun r : (((WeightedGraph × DualState) × (ℕ × ℕ)) × ℕ) × ℕ ↦ [(r.1.2, r.2)])
        encUV (encList (encPair encNat encNat)) :=
      computableInPolyTime_cons'
        (((snd encIn encNat).comp (fst encU encNat)).prod (snd encU encNat)) (const [])
    exact (bool_and.comp
      ((computableInPolyTime_beq hrv
        ((hr2.comp (fst encIn encNat)).comp (fst encU encNat))).prod ht)).ite hpair (const [])
  exact hinner.of_enc_eq fun _ ↦ congrArg _ rfl

private theorem computableInPolyTime_findTightEdgeInBlossom :
    ComputableInPolyTime
      (fun p : ((WeightedGraph × DualState) × List ℕ) × (ℕ × ℕ) ↦
        findTightEdgeInBlossom p.1.1.1 p.1.1.2.y p.1.1.2.blossoms p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encWeightedGraph encDualState) (encList encNat))
        (encPair encNat encNat))
      (encPair encNat encNat) := by
  let encGSB := encPair (encPair encWeightedGraph encDualState) (encList encNat)
  let encIn := encPair encGSB (encPair encNat encNat)
  have hG : ComputableInPolyTime
      (fun p : ((WeightedGraph × DualState) × List ℕ) × (ℕ × ℕ) ↦ p.1.1.1)
      encIn encWeightedGraph := (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hst : ComputableInPolyTime
      (fun p : ((WeightedGraph × DualState) × List ℕ) × (ℕ × ℕ) ↦ p.1.1.2)
      encIn encDualState := (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hy : ComputableInPolyTime
      (fun p : ((WeightedGraph × DualState) × List ℕ) × (ℕ × ℕ) ↦ p.1.1.2.y)
      encIn (encList encIntBin) := encDualState_y_polyTime hst
  have hbl : ComputableInPolyTime
      (fun p : ((WeightedGraph × DualState) × List ℕ) × (ℕ × ℕ) ↦ p.1.1.2.blossoms)
      encIn encBlossoms := encDualState_blossoms_polyTime hst
  have hB : ComputableInPolyTime
      (fun p : ((WeightedGraph × DualState) × List ℕ) × (ℕ × ℕ) ↦ p.1.2)
      encIn (encList encNat) := (snd _ _).comp (fst _ _)
  have hc1 : ComputableInPolyTime
      (fun p : ((WeightedGraph × DualState) × List ℕ) × (ℕ × ℕ) ↦ p.2.1)
      encIn encNat := (fst _ _).comp (snd _ _)
  have hc2 : ComputableInPolyTime
      (fun p : ((WeightedGraph × DualState) × List ℕ) × (ℕ × ℕ) ↦ p.2.2)
      encIn encNat := (snd _ _).comp (snd _ _)
  have hsubs : ComputableInPolyTime
      (fun p : ((WeightedGraph × DualState) × List ℕ) × (ℕ × ℕ) ↦
        subBlossoms p.1.1.2.blossoms p.1.2)
      encIn encBlossoms :=
    (computableInPolyTime_subBlossoms.comp (hbl.prod hB)).of_enc_eq fun _ ↦
      congrArg _ (by dsimp only [Function.comp_apply])
  have hinner : ComputableInPolyTime
      (fun p : ((WeightedGraph × DualState) × List ℕ) × (ℕ × ℕ) ↦
        (p.1.2.flatMap fun u ↦
          if decide (repNode (subBlossoms p.1.1.2.blossoms p.1.2) u = p.2.1) then
            p.1.2.flatMap fun v ↦
              if decide (repNode (subBlossoms p.1.1.2.blossoms p.1.2) v = p.2.2) &&
                  isTightEdge p.1.1.1 p.1.1.2.y p.1.1.2.blossoms u v then
                [(u, v)]
              else []
          else []).headD (0, 0))
      encIn (encPair encNat encNat) := by
    refine listHeadDWithInput (flatMapWithInput hB ?_) (const (0, 0))
    let encU := encPair encIn encNat
    have hru : ComputableInPolyTime
        (fun q : (((WeightedGraph × DualState) × List ℕ) × (ℕ × ℕ)) × ℕ ↦
          repNode (subBlossoms q.1.1.1.2.blossoms q.1.1.2) q.2)
        encU encNat :=
      (computableInPolyTime_repNode.comp
        ((hsubs.comp (fst encIn encNat)).prod (snd encIn encNat))).of_enc_eq fun _ ↦
        congrArg _ (by dsimp only [Function.comp_apply])
    have hcond1 : ComputableInPolyTime
        (fun q : (((WeightedGraph × DualState) × List ℕ) × (ℕ × ℕ)) × ℕ ↦
          decide (repNode (subBlossoms q.1.1.1.2.blossoms q.1.1.2) q.2 = q.1.2.1))
        encU encBool :=
      (computableInPolyTime_beq hru (hc1.comp (fst encIn encNat))).of_enc_eq fun _ ↦
        congrArg _ (by dsimp only [Function.comp_apply])
    refine hcond1.ite ?_ (const [])
    refine flatMapWithInput (hB.comp (fst encIn encNat)) ?_
    let encUV := encPair encU encNat
    have hrv : ComputableInPolyTime
        (fun r : ((((WeightedGraph × DualState) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ ↦
          repNode (subBlossoms r.1.1.1.1.2.blossoms r.1.1.1.2) r.2)
        encUV encNat :=
      (computableInPolyTime_repNode.comp
        (((hsubs.comp (fst encIn encNat)).comp (fst encU encNat)).prod (snd encU encNat))).of_enc_eq
        fun _ ↦ congrArg _ (by dsimp only [Function.comp_apply])
    have hcfg2 : ComputableInPolyTime
        (fun r : ((((WeightedGraph × DualState) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ ↦
          ((r.1.1.1.1.1, r.1.1.1.1.2.y), r.1.1.1.1.2.blossoms))
        encUV encDualCfg :=
      ((((hG.comp (fst encIn encNat)).comp (fst encU encNat)).prod
        ((hy.comp (fst encIn encNat)).comp (fst encU encNat))).prod
        ((hbl.comp (fst encIn encNat)).comp (fst encU encNat))).of_enc_eq fun _ ↦
        congrArg _ (by dsimp only [Function.comp_apply])
    have ht : ComputableInPolyTime
        (fun r : ((((WeightedGraph × DualState) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ ↦
          isTightEdge r.1.1.1.1.1 r.1.1.1.1.2.y r.1.1.1.1.2.blossoms r.1.2 r.2)
        encUV encBool :=
      (computableInPolyTime_isTightEdge.comp
        ((hcfg2.prod ((snd encIn encNat).comp (fst encU encNat))).prod (snd encU encNat))).of_enc_eq
        fun _ ↦ congrArg _ (by dsimp only [Function.comp_apply])
    have hpair : ComputableInPolyTime
        (fun r : ((((WeightedGraph × DualState) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ ↦ [(r.1.2, r.2)])
        encUV (encList (encPair encNat encNat)) :=
      (computableInPolyTime_cons'
        (((snd encIn encNat).comp (fst encU encNat)).prod (snd encU encNat)) (const [])).of_enc_eq
        fun _ ↦ congrArg _ (by dsimp only [Function.comp_apply])
    have hcond : ComputableInPolyTime
        (fun r : ((((WeightedGraph × DualState) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ ↦
          decide (repNode (subBlossoms r.1.1.1.1.2.blossoms r.1.1.1.2) r.2 = r.1.1.2.2) &&
            isTightEdge r.1.1.1.1.1 r.1.1.1.1.2.y r.1.1.1.1.2.blossoms r.1.2 r.2)
        encUV encBool :=
      (bool_and.comp
        ((computableInPolyTime_beq hrv
          ((hc2.comp (fst encIn encNat)).comp (fst encU encNat))).prod ht)).of_enc_eq fun _ ↦
        congrArg _ (by dsimp only [Function.comp_apply])
    exact hcond.ite hpair (const [])
  exact hinner.of_enc_eq fun _ ↦ congrArg _ rfl

private theorem computableInPolyTime_initLiftState :
    ComputableInPolyTime (fun p : WeightedGraph × DualState ↦ initLiftState p.1 p.2)
      (encPair encWeightedGraph encDualState) encLiftState := by
  let encIn := encPair encWeightedGraph encDualState
  have hG : ComputableInPolyTime (fun p : WeightedGraph × DualState ↦ p.1)
      encIn encWeightedGraph := fst _ _
  have hy : ComputableInPolyTime (fun p : WeightedGraph × DualState ↦ p.2.y)
      encIn (encList encIntBin) := encDualState_y_polyTime (snd encWeightedGraph encDualState)
  have hbl : ComputableInPolyTime (fun p : WeightedGraph × DualState ↦ p.2.blossoms)
      encIn encBlossoms := encDualState_blossoms_polyTime (snd encWeightedGraph encDualState)
  have hH : ComputableInPolyTime
      (fun p : WeightedGraph × DualState ↦ contractedTightGraph p.1 p.2.y p.2.blossoms)
      encIn encGraph :=
    (computableInPolyTime_contractedTightGraph.comp ((hG.prod hy).prod hbl)).of_enc_eq fun _ ↦
      congrArg _ (by dsimp only [Function.comp_apply])
  have hpm : ComputableInPolyTime
      (fun p : WeightedGraph × DualState ↦
        (contractedTightGraph p.1 p.2.y p.2.blossoms).perfectMatching.getD [])
      encIn (encList (encPair encNat encNat)) :=
    (optionGetDWithInput (Graph.computableInPolyTime_perfectMatching.comp hH) (const [])).of_enc_eq
      fun _ ↦ congrArg _ (by dsimp only [Function.comp_apply])
  have htop : ComputableInPolyTime
      (fun p : WeightedGraph × DualState ↦
        ((contractedTightGraph p.1 p.2.y p.2.blossoms).perfectMatching.getD []).map fun e ↦
          findTightEdgeBetween p.1 p.2.y p.2.blossoms p.2.blossoms e.1 e.2)
      encIn (encList (encPair encNat encNat)) :=
    mapWithInput hpm computableInPolyTime_findTightEdgeBetweenSelf
  exact (encLiftState_mk_polyTime hbl htop).of_enc_eq fun _ ↦ congrArg _ rfl

private theorem computableInPolyTime_liftStep :
    ComputableInPolyTime
      (fun p : (WeightedGraph × DualState) × LiftState ↦
        liftStep p.1.1 p.1.2.y p.1.2.blossoms p.2)
      (encPair (encPair encWeightedGraph encDualState) encLiftState) encLiftState := by
  let encGS := encPair encWeightedGraph encDualState
  let encIn := encPair encGS encLiftState
  have hGS : ComputableInPolyTime (fun p : (WeightedGraph × DualState) × LiftState ↦ p.1)
      encIn encGS := fst _ _
  have hbl : ComputableInPolyTime (fun p : (WeightedGraph × DualState) × LiftState ↦ p.1.2.blossoms)
      encIn encBlossoms := encDualState_blossoms_polyTime ((snd _ _).comp hGS)
  have hls : ComputableInPolyTime (fun p : (WeightedGraph × DualState) × LiftState ↦ p.2)
      encIn encLiftState := snd _ _
  have hrem : ComputableInPolyTime
      (fun p : (WeightedGraph × DualState) × LiftState ↦ p.2.remBlossoms)
      encIn encBlossoms := encLiftState_remBlossoms_polyTime hls
  have hedg : ComputableInPolyTime
      (fun p : (WeightedGraph × DualState) × LiftState ↦ p.2.edges)
      encIn (encList (encPair encNat encNat)) := encLiftState_edges_polyTime hls
  have hhd : ComputableInPolyTime
      (fun p : (WeightedGraph × DualState) × LiftState ↦
        (outermostBlossoms p.2.remBlossoms).head?)
      encIn (encOption encBlossomElem) :=
    (head? encBlossomElem).comp (computableInPolyTime_outermostBlossoms.comp hrem)
  let body : ((WeightedGraph × DualState) × LiftState) → (List ℕ × ℤ) → LiftState := fun p bz ↦
    let B := bz.1
    let rem' := p.2.remBlossoms.filter fun b ↦ decide (b.1 ≠ B)
    let uExit := (B.find? fun u ↦ p.2.edges.any fun e ↦ decide (e.1 = u ∨ e.2 = u)).getD 0
    let subs := subBlossoms p.1.2.blossoms B
    let cExit := repNode subs uExit
    let HB := blossomChildrenGraph p.1.1 p.1.2.y p.1.2.blossoms B
    let HBm : Graph := Graph.mk (HB.vertices.filter fun c ↦ decide (c ≠ cExit)) HB.edges
    let childMatch := HBm.perfectMatching.getD []
    let newEdges := childMatch.map fun e ↦
      findTightEdgeInBlossom p.1.1 p.1.2.y p.1.2.blossoms B e.1 e.2
    LiftState.mk rem' (p.2.edges ++ newEdges)
  have hbody : ComputableInPolyTime
      (fun q : ((WeightedGraph × DualState) × LiftState) × (List ℕ × ℤ) ↦ body q.1 q.2)
      (encPair encIn encBlossomElem) encLiftState := by
    let encQ := encPair encIn encBlossomElem
    have hB : ComputableInPolyTime
        (fun q : ((WeightedGraph × DualState) × LiftState) × (List ℕ × ℤ) ↦ q.2.1)
        encQ (encList encNat) :=
      (fst (encList encNat) encIntBin).comp (snd encIn encBlossomElem)
    have hrem' : ComputableInPolyTime
        (fun q : ((WeightedGraph × DualState) × LiftState) × (List ℕ × ℤ) ↦
          q.1.2.remBlossoms.filter fun b ↦ decide (b.1 ≠ q.2.1))
        encQ encBlossoms :=
      filterWithInput (hrem.comp (fst encIn encBlossomElem))
        (computableInPolyTime_bne
          ((fst (encList encNat) encIntBin).comp (snd encQ encBlossomElem))
          (hB.comp (fst encQ encBlossomElem)))
    have huExit : ComputableInPolyTime
        (fun q : ((WeightedGraph × DualState) × LiftState) × (List ℕ × ℤ) ↦
          (q.2.1.find? fun u ↦ q.1.2.edges.any fun e ↦ decide (e.1 = u ∨ e.2 = u)).getD 0)
        encQ encNat := by
      refine optionGetDWithInput (findWithInput hB ?_) (const 0)
      let encQU := encPair encQ encNat
      refine anyWithInput ((hedg.comp (fst encIn encBlossomElem)).comp (fst encQ encNat)) ?_
      have h1 := computableInPolyTime_beq
        ((fst encNat encNat).comp (snd encQU (encPair encNat encNat)))
        ((snd encQ encNat).comp (fst encQU (encPair encNat encNat)))
      have h2 := computableInPolyTime_beq
        ((snd encNat encNat).comp (snd encQU (encPair encNat encNat)))
        ((snd encQ encNat).comp (fst encQU (encPair encNat encNat)))
      exact (bool_or' h1 h2).of_enc_eq fun r ↦
        congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
    have hsubs : ComputableInPolyTime
        (fun q : ((WeightedGraph × DualState) × LiftState) × (List ℕ × ℤ) ↦
          subBlossoms q.1.1.2.blossoms q.2.1)
        encQ encBlossoms :=
      (computableInPolyTime_subBlossoms.comp
        ((hbl.comp (fst encIn encBlossomElem)).prod hB)).of_enc_eq fun _ ↦
        congrArg _ (by dsimp only [Function.comp_apply])
    have hcExit : ComputableInPolyTime
        (fun q : ((WeightedGraph × DualState) × LiftState) × (List ℕ × ℤ) ↦
          repNode (subBlossoms q.1.1.2.blossoms q.2.1)
            ((q.2.1.find? fun u ↦ q.1.2.edges.any fun e ↦ decide (e.1 = u ∨ e.2 = u)).getD 0))
        encQ encNat :=
      (computableInPolyTime_repNode.comp (hsubs.prod huExit)).of_enc_eq fun _ ↦
        congrArg _ (by dsimp only [Function.comp_apply])
    have hHB : ComputableInPolyTime
        (fun q : ((WeightedGraph × DualState) × LiftState) × (List ℕ × ℤ) ↦
          blossomChildrenGraph q.1.1.1 q.1.1.2.y q.1.1.2.blossoms q.2.1)
        encQ encGraph :=
      (computableInPolyTime_blossomChildrenGraph.comp
        ((hGS.comp (fst encIn encBlossomElem)).prod hB)).of_enc_eq fun _ ↦
        congrArg _ (by dsimp only [Function.comp_apply])
    have hHBmV : ComputableInPolyTime
        (fun q : ((WeightedGraph × DualState) × LiftState) × (List ℕ × ℤ) ↦
          (blossomChildrenGraph q.1.1.1 q.1.1.2.y q.1.1.2.blossoms q.2.1).vertices.filter fun c ↦
            decide (c ≠ repNode (subBlossoms q.1.1.2.blossoms q.2.1)
              ((q.2.1.find? fun u ↦ q.1.2.edges.any fun e ↦ decide (e.1 = u ∨ e.2 = u)).getD 0)))
        encQ (encList encNat) :=
      filterWithInput (encGraph_vertices_polyTime hHB)
        ((computableInPolyTime_bne (snd encQ encNat) (hcExit.comp (fst encQ encNat))).of_enc_eq
          fun _ ↦ congrArg _ (by dsimp only [Function.comp_apply]))
    have hHBm : ComputableInPolyTime
        (fun q : ((WeightedGraph × DualState) × LiftState) × (List ℕ × ℤ) ↦
          let HB := blossomChildrenGraph q.1.1.1 q.1.1.2.y q.1.1.2.blossoms q.2.1
          let uExit := (q.2.1.find? fun u ↦ q.1.2.edges.any fun e ↦
            decide (e.1 = u ∨ e.2 = u)).getD 0
          let cExit := repNode (subBlossoms q.1.1.2.blossoms q.2.1) uExit
          Graph.mk (HB.vertices.filter fun c ↦ decide (c ≠ cExit)) HB.edges)
        encQ encGraph := encGraph_mk_polyTime hHBmV (encGraph_edges_polyTime hHB)
    have hcm : ComputableInPolyTime
        (fun q : ((WeightedGraph × DualState) × LiftState) × (List ℕ × ℤ) ↦
          let HB := blossomChildrenGraph q.1.1.1 q.1.1.2.y q.1.1.2.blossoms q.2.1
          let uExit := (q.2.1.find? fun u ↦ q.1.2.edges.any fun e ↦
            decide (e.1 = u ∨ e.2 = u)).getD 0
          let cExit := repNode (subBlossoms q.1.1.2.blossoms q.2.1) uExit
          (Graph.mk (HB.vertices.filter fun c ↦ decide (c ≠ cExit)) HB.edges).perfectMatching.getD
            [])
        encQ (encList (encPair encNat encNat)) :=
      (optionGetDWithInput (Graph.computableInPolyTime_perfectMatching.comp hHBm)
        (const [])).of_enc_eq fun _ ↦ congrArg _ (by dsimp only [Function.comp_apply])
    have hnew : ComputableInPolyTime
        (fun q : ((WeightedGraph × DualState) × LiftState) × (List ℕ × ℤ) ↦
          let HB := blossomChildrenGraph q.1.1.1 q.1.1.2.y q.1.1.2.blossoms q.2.1
          let uExit := (q.2.1.find? fun u ↦ q.1.2.edges.any fun e ↦
            decide (e.1 = u ∨ e.2 = u)).getD 0
          let cExit := repNode (subBlossoms q.1.1.2.blossoms q.2.1) uExit
          let HBm : Graph := Graph.mk (HB.vertices.filter fun c ↦ decide (c ≠ cExit)) HB.edges
          (HBm.perfectMatching.getD []).map fun e ↦
            findTightEdgeInBlossom q.1.1.1 q.1.1.2.y q.1.1.2.blossoms q.2.1 e.1 e.2)
        encQ (encList (encPair encNat encNat)) :=
      mapWithInput hcm
        ((computableInPolyTime_findTightEdgeInBlossom.comp
          ((((hGS.comp (fst encIn encBlossomElem)).prod hB).comp
            (fst encQ (encPair encNat encNat))).prod (snd encQ (encPair encNat encNat)))).of_enc_eq
          fun _ ↦ congrArg _ (by dsimp only [Function.comp_apply]))
    exact (encLiftState_mk_polyTime hrem'
      ((listAppend (encPair encNat encNat)).comp
        ((hedg.comp (fst encIn encBlossomElem)).prod hnew))).of_enc_eq fun _ ↦
      congrArg _ (by dsimp only [Function.comp_apply, body])
  have helim : ComputableInPolyTime
      (fun p : (WeightedGraph × DualState) × LiftState ↦
        ((outermostBlossoms p.2.remBlossoms).head?).elim p.2 (body p))
      encIn encLiftState :=
    optionElimWithInput hhd hls hbody
  exact helim.of_enc_eq fun p ↦ congrArg encLiftState (by
    dsimp only [body]
    cases hhd : (outermostBlossoms p.2.remBlossoms).head? with
    | none => rw [liftStep_of_head?_none _ _ _ hhd]; rfl
    | some bz => rw [liftStep_of_head?_some _ _ _ hhd]; rfl)

private theorem length_perfectMatching_getD_le (H : Graph) :
    (H.perfectMatching.getD []).length ≤ H.vertices.length := by
  cases h : H.perfectMatching with
  | none => simp
  | some M =>
    have h1 := (H.perfectMatching_spec h).1
    have h2 := two_mul_length_maximumMatching H
    have h3 := H.toSimpleGraph.maxMatchedOn_le_card H.vertices.toFinset
    have h4 := H.vertices.toFinset_card_le
    dsimp only [Option.getD_some]; rw [h1]; omega

private theorem computableInPolyTime_liftMatching :
    ComputableInPolyTime (fun p : WeightedGraph × DualState ↦ liftMatching p.1 p.2)
      (encPair encWeightedGraph encDualState) (encList (encPair encNat encNat)) := by
  let encIn := encPair encWeightedGraph encDualState
  have hcnt : ComputableInPolyTime (fun p : WeightedGraph × DualState ↦ p.2.blossoms.length)
      encIn encUnary := (length_list _).comp (encDualState_blossoms_polyTime (snd _ _))
  let inv (p : WeightedGraph × DualState) (i : ℕ) (ls : LiftState) : Prop :=
    ls.remBlossoms.length ≤ p.2.blossoms.length ∧
    (∀ bz ∈ ls.remBlossoms, bz ∈ p.2.blossoms) ∧
    ls.edges.length ≤ (i + 1) * p.1.numVerts ∧
    ∀ e ∈ ls.edges,
      (encNat e.1).length ≤ (encIn p).length ∧ (encNat e.2).length ≤ (encIn p).length
  let sizeFn (p : WeightedGraph × DualState) : ℕ :=
    20 * ((encIn p).length + 1) ^ 3
  have hsz : PolyBounded (fun p : WeightedGraph × DualState ↦ (encIn p).length) sizeFn :=
    PolyBounded.of_forall_le 20 3 fun _ ↦ le_rfl
  have hiter := (iterateWith_spec
    (step := fun (p : WeightedGraph × DualState) ls ↦ liftStep p.1 p.2.y p.2.blossoms ls)
    id' hcnt computableInPolyTime_initLiftState computableInPolyTime_liftStep inv
    (fun p ↦ by
      have hG_le : (encWeightedGraph p.1).length ≤ (encIn p).length := by
        simp only [encIn, length_encPair]; omega
      have hN_le : p.1.numVerts ≤ (encIn p).length :=
        (numVerts_le_encWeightedGraph p.1).trans hG_le
      refine ⟨le_rfl, fun _ h ↦ h, ?_, ?_⟩
      · simp only [initLiftState_edges, List.length_map, zero_add, one_mul]
        exact (length_perfectMatching_getD_le _).trans
          ((List.length_filter_le _ _).trans (by simp))
      · intro e' he'
        rw [initLiftState_edges] at he'
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp he'
        have ⟨h1, h2⟩ := findTightEdgeBetween_le p.1 p.2.y p.2.blossoms p.2.blossoms e.1 e.2
        exact ⟨(length_encNat_le_self _).trans (h1.trans hN_le),
          (length_encNat_le_self _).trans (h2.trans hN_le)⟩)
    (fun p i ls _ hI ↦ by
      have hst_le : (encDualState p.2).length ≤ (encIn p).length := by
        simp only [encIn, length_encPair]; omega
      cases hhd : (outermostBlossoms ls.remBlossoms).head? with
      | none =>
        rw [liftStep_of_head?_none _ _ _ hhd]
        exact ⟨hI.1, hI.2.1, hI.2.2.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)), hI.2.2.2⟩
      | some bz =>
        rw [liftStep_of_head?_some _ _ _ hhd]; dsimp only
        have hbz_mem : bz ∈ p.2.blossoms := hI.2.1 bz (List.mem_filter.mp (List.mem_of_head? hhd)).1
        have hbz_enc : (encList encNat bz.1).length ≤ (encIn p).length := by
          have h1 : (encList encNat bz.1).length ≤
              (encPair (encList encNat) encIntBin bz).length := by
            rw [length_encPair]; omega
          have h2 := h1.trans (length_le_encList_of_mem _ hbz_mem)
          have h3 := length_encBlossoms_le_encDualState p.2
          exact (h2.trans h3).trans hst_le
        refine ⟨(List.length_filter_le _ _).trans hI.1,
          fun b hb ↦ hI.2.1 b (List.mem_filter.mp hb).1, ?_, ?_⟩
        · rw [List.length_append, List.length_map]
          have hnew_len :
              ((Graph.mk ((blossomChildrenGraph p.1 p.2.y p.2.blossoms bz.1).vertices.filter
                  fun c ↦ decide (c ≠ repNode (subBlossoms p.2.blossoms bz.1)
                    ((bz.1.find? fun u ↦ ls.edges.any fun e ↦ decide (e.1 = u ∨ e.2 = u)).getD 0)))
                (blossomChildrenGraph p.1 p.2.y p.2.blossoms bz.1).edges).perfectMatching.getD
                  []).length ≤ p.1.numVerts :=
            (length_perfectMatching_getD_le _).trans
              ((List.length_filter_le _ _).trans ((List.length_filter_le _ _).trans (by simp)))
          have := hI.2.2.1; nlinarith
        · intro e' he'
          rcases List.mem_append.mp he' with he1 | he2
          · exact hI.2.2.2 e' he1
          · obtain ⟨e, _, rfl⟩ := List.mem_map.mp he2
            rcases findTightEdgeInBlossom_zero_or_mem p.1 p.2.y p.2.blossoms bz.1 e.1 e.2 with
              h0 | ⟨hu, hv⟩
            · simp [h0]
            · exact ⟨(length_le_encList_of_mem encNat hu).trans hbz_enc,
                (length_le_encList_of_mem encNat hv).trans hbz_enc⟩)
    hsz fun p i ls hi hI ↦ by
      set L := (encIn p).length
      have hG_le : (encWeightedGraph p.1).length ≤ L := by
        simp only [L, encIn, length_encPair]; omega
      have hst_le : (encDualState p.2).length ≤ L := by
        simp only [L, encIn, length_encPair]; omega
      have hN_le : p.1.numVerts ≤ L := (numVerts_le_encWeightedGraph p.1).trans hG_le
      have hbl_enc_le : (encBlossoms p.2.blossoms).length ≤ L :=
        (length_encBlossoms_le_encDualState p.2).trans hst_le
      have hbl_len_le : p.2.blossoms.length ≤ L :=
        (length_le_length_encList _ p.2.blossoms).trans hbl_enc_le
      have hrem_enc : (encBlossoms ls.remBlossoms).length ≤ L * (2 * L + 1) :=
        (length_encList_le _ ls.remBlossoms fun bz hbz ↦
          (length_le_encList_of_mem _ (hI.2.1 bz hbz)).trans hbl_enc_le).trans
          (Nat.mul_le_mul_right _ (hI.1.trans hbl_len_le))
      have hed_enc : (encList (encPair encNat encNat) ls.edges).length ≤
          ((L + 1) * L) * (2 * (3 * L + 1) + 1) := by
        have h1 := length_encList_le (encPair encNat encNat) ls.edges (b := 3 * L + 1) fun e he ↦ by
          rw [length_encPair]; have := hI.2.2.2 e he; omega
        exact h1.trans (Nat.mul_le_mul_right _
          (hI.2.2.1.trans (Nat.mul_le_mul (Nat.add_le_add_right (hi.trans hbl_len_le) 1) hN_le)))
      have hls_eq : (encLiftState ls).length =
          2 * (encBlossoms ls.remBlossoms).length + 1 +
            (encList (encPair encNat encNat) ls.edges).length := by
        rw [encLiftState_apply, length_encPair]
      simp only [sizeFn]
      nlinarith).1
  exact (encLiftState_edges_polyTime hiter).of_enc_eq fun _ ↦ congrArg _ rfl

/-- Computing the total weight `matchingWeight G edges` is polynomial-time. -/
theorem computableInPolyTime_matchingWeight :
    ComputableInPolyTime (fun p : WeightedGraph × List (ℕ × ℕ) ↦ matchingWeight p.1 p.2)
      (encPair encWeightedGraph (encList (encPair encNat encNat))) encNat :=
  (binary_sum.comp (mapWithInput (snd _ _)
    (optionGetDWithInput
      (computableInPolyTime_wEdge' ((fst _ _).comp (fst _ _)) ((fst _ _).comp (snd _ _))
        ((snd _ _).comp (snd _ _)))
      (const 0)))).of_enc_eq fun _ ↦ congrArg _ rfl

/-- **Polynomial-Time Certificate for Edmonds' MWPM Algorithm**:
`edmondsMWPM` is computable in deterministic polynomial time on a Multi-Tape Turing Machine. -/
theorem computableInPolyTime_edmondsMWPM :
    ComputableInPolyTime edmondsMWPM encWeightedGraph
      (encOption (encList (encPair encNat encNat))) := by
  have hst := computableInPolyTime_runDualLoop
  have hdone1 := computableInPolyTime_beq (encDualState_done_polyTime hst) (const 1)
  have hlift := (optionSome _).comp (computableInPolyTime_liftMatching.comp (id'.prod hst))
  exact (computableInPolyTime_isValidBool.ite (hdone1.ite hlift (const none))
    (const none)).of_enc_eq fun _ ↦ congrArg _ rfl

end Papers.arxiv_2208_06847
