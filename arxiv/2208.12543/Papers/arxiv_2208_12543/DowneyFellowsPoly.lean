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

public import Papers.arxiv_2208_12543.DowneyFellowsNorm
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique.Bracket
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique.Graph
public import CslibFrontier.Foundations.Data.List.ListsUpTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ListsUpTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD

/-!
# Downey–Fellows Polynomial-Time Normalization and Bracket Machinery

This module proves:
1. Polynomial-time computability of `normalize s r` for fixed `(s, r)`.
2. Kleene 3-valued evaluation `dnfKleene` of `SmallDNF` leaves on `WCS.ToClique.know` brackets,
   with soundness, completeness via `WCS.ToClique.exists_cover`, and polynomial-time computability.
3. Generalized `B`-bounded bracket and index-list enumerations (`bracketsB`, `indexListsB`),
   along with the forward/backward bracket assignment decoder used by all three Downey–Fellows
   normalization reductions (`t ≥ 2`, odd `t ≥ 3` anti-monotone, even `t ≥ 4` monotone).
-/

namespace Papers.arxiv_2208_12543

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM
open Cslib.Complexity.WCS.ToClique

public section

/-! ### Polynomial-time computability of `normalize s r` -/

/-- Input tuple `((n, gates), (w, pol))` for `normalize`. -/
abbrev NormIn := (ℕ × List (Unbounded.Op × List ℕ)) × (ℕ × Bool)

/-- Binary encoding of `NormIn`. -/
abbrev encNormIn : NormIn ↪ List Bool :=
  encPair (encPair encUnary (encList (Circuit.encGate Unbounded.encOp))) (encPair encNat encBool)

theorem computableInPolyTime_dnfAnd :
    ComputableInPolyTime (fun p : SmallDNF × SmallDNF => dnfAnd p.1 p.2)
      (encPair encSmallDNF encSmallDNF) encSmallDNF := by
  simp only [dnfAnd_eq]
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.fst _ _) ?_
  refine ComputableInPolyTime.mapWithInput
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) ?_
  exact ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).listAppend'
    (ComputableInPolyTime.snd _ _)

theorem computableInPolyTime_andPi :
    ∀ (s : ℕ), ComputableInPolyTime (fun p : GenNorm s × GenNorm s => andPi p.1 p.2)
      (encPair (encGenNorm s) (encGenNorm s)) (encGenNorm s)
  | 0 => computableInPolyTime_dnfAnd
  | _ + 1 => ComputableInPolyTime.listAppend _

theorem computableInPolyTime_orSi :
    ∀ (s : ℕ), ComputableInPolyTime (fun p : GenNorm s × GenNorm s => orSi p.1 p.2)
      (encPair (encGenNorm s) (encGenNorm s)) (encGenNorm s)
  | 0 => ComputableInPolyTime.listAppend _
  | _ + 1 => ComputableInPolyTime.listAppend _

theorem computableInPolyTime_orPi :
    ∀ (s : ℕ), ComputableInPolyTime (fun p : GenNorm s × GenNorm s => orPi p.1 p.2)
      (encPair (encGenNorm s) (encGenNorm s)) (encGenNorm s)
  | 0 => ComputableInPolyTime.listAppend _
  | s + 1 => by
    change ComputableInPolyTime
      (fun p : List (GenNorm s) × List (GenNorm s) =>
        p.1.flatMap fun a => p.2.map fun b => orSi a b)
      (encPair (encList (encGenNorm s)) (encList (encGenNorm s))) (encList (encGenNorm s))
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.fst _ _) ?_
    refine ComputableInPolyTime.mapWithInput
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) ?_
    exact (computableInPolyTime_orSi s).comp
      (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))

theorem computableInPolyTime_andSi :
    ∀ (s : ℕ), ComputableInPolyTime (fun p : GenNorm s × GenNorm s => andSi p.1 p.2)
      (encPair (encGenNorm s) (encGenNorm s)) (encGenNorm s)
  | 0 => computableInPolyTime_dnfAnd
  | s + 1 => by
    change ComputableInPolyTime
      (fun p : List (GenNorm s) × List (GenNorm s) =>
        p.1.flatMap fun a => p.2.map fun b => andPi a b)
      (encPair (encList (encGenNorm s)) (encList (encGenNorm s))) (encList (encGenNorm s))
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.fst _ _) ?_
    refine ComputableInPolyTime.mapWithInput
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) ?_
    exact (computableInPolyTime_andPi s).comp
      (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))

theorem computableInPolyTime_lift :
    ∀ (s : ℕ),
      ComputableInPolyTime (liftPi (s := s)) (encGenNorm s) (encGenNorm (s + 1)) ∧
      ComputableInPolyTime (liftSi (s := s)) (encGenNorm s) (encGenNorm (s + 1))
  | 0 =>
    ⟨ComputableInPolyTime.cons' .id' (ComputableInPolyTime.const (encOut := encGenNorm 1) []),
     ComputableInPolyTime.cons' .id' (ComputableInPolyTime.const (encOut := encGenNorm 1) [])⟩
  | s + 1 => by
    have ⟨ihPi, ihSi⟩ := computableInPolyTime_lift s
    exact
      ⟨ComputableInPolyTime.mapWithInput .id' (ihSi.comp (ComputableInPolyTime.snd _ _)),
       ComputableInPolyTime.mapWithInput .id' (ihPi.comp (ComputableInPolyTime.snd _ _))⟩

theorem computableInPolyTime_liftFromZero :
    ∀ (s : ℕ), ComputableInPolyTime (liftFromZero s) encSmallDNF (encGenNorm s)
  | 0 => .id'
  | s + 1 => (computableInPolyTime_lift s).1.comp (computableInPolyTime_liftFromZero s)

theorem computableInPolyTime_orPiSi :
    ∀ (s : ℕ), ComputableInPolyTime (fun p : GenNorm s × GenNorm s => orPiSi p.1 p.2)
      (encPair (encGenNorm s) (encGenNorm s)) (encGenNorm (s + 1))
  | 0 =>
    ComputableInPolyTime.cons' (ComputableInPolyTime.listAppend _)
      (ComputableInPolyTime.const (encOut := encGenNorm 1) [])
  | s + 1 => by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.fst _ _) ?_
    exact (computableInPolyTime_orSi (s + 1)).comp
      (((computableInPolyTime_lift s).2.comp (ComputableInPolyTime.snd _ _)).prod
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))

theorem computableInPolyTime_andPiSi :
    ∀ (s : ℕ), ComputableInPolyTime (fun p : GenNorm s × GenNorm s => andPiSi p.1 p.2)
      (encPair (encGenNorm s) (encGenNorm s)) (encGenNorm (s + 1))
  | 0 =>
    ComputableInPolyTime.cons' computableInPolyTime_dnfAnd
      (ComputableInPolyTime.const (encOut := encGenNorm 1) [])
  | s + 1 => by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.snd _ _) ?_
    exact (computableInPolyTime_andPi (s + 1)).comp
      (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
        ((computableInPolyTime_lift s).1.comp (ComputableInPolyTime.snd _ _)))

theorem computableInPolyTime_cfToDf (s : ℕ) :
    ∀ (k : ℕ), ComputableInPolyTime (cfToDf (s := s) k) (encPairList s) (encPairList s)
  | 0 => ComputableInPolyTime.const (encOut := encPairList s) [(truePi, trueSi)]
  | k + 1 => by
    have ih := computableInPolyTime_cfToDf s k
    have hEq : cfToDf (s := s) (k + 1) = fun L =>
        if L.isEmpty then [(truePi, trueSi)]
        else
          let hd := L.headD (truePi, trueSi)
          let ds := cfToDf k L.tail
          ds.map (fun p => (andPi hd.1 p.1, p.2)) ++ ds.map (fun p => (p.1, andSi hd.2 p.2)) := by
      funext L; cases L <;> rfl
    rw [hEq]
    have hemp := ComputableInPolyTime.listIsEmpty' (encPair (encGenNorm s) (encGenNorm s))
    have hhd := ComputableInPolyTime.headD
      (encA := encPair (encGenNorm s) (encGenNorm s)) (encL := encPairList s) (truePi, trueSi)
    have hds := ih.comp (ComputableInPolyTime.listTail (encPair (encGenNorm s) (encGenNorm s)))
    have hleft : ComputableInPolyTime
        (fun L : PairList s =>
          (cfToDf k L.tail).map fun p => (andPi (L.headD (truePi, trueSi)).1 p.1, p.2))
        (encPairList s) (encPairList s) := by
      refine ComputableInPolyTime.mapWithInput hds ?_
      exact ((computableInPolyTime_andPi s).comp
        (((ComputableInPolyTime.fst _ _).comp (hhd.comp (ComputableInPolyTime.fst _ _))).prod
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))).prod
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    have hright : ComputableInPolyTime
        (fun L : PairList s =>
          (cfToDf k L.tail).map fun p => (p.1, andSi (L.headD (truePi, trueSi)).2 p.2))
        (encPairList s) (encPairList s) := by
      refine ComputableInPolyTime.mapWithInput hds ?_
      exact ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).prod
        ((computableInPolyTime_andSi s).comp
          (((ComputableInPolyTime.snd _ _).comp (hhd.comp (ComputableInPolyTime.fst _ _))).prod
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))))
    exact ComputableInPolyTime.ite' hemp
      (ComputableInPolyTime.const (encOut := encPairList s) [(truePi, trueSi)])
      (hleft.listAppend' hright)

theorem computableInPolyTime_dfToCf (s : ℕ) :
    ∀ (k : ℕ), ComputableInPolyTime (dfToCf (s := s) k) (encPairList s) (encPairList s)
  | 0 => ComputableInPolyTime.const (encOut := encPairList s) [(falsePi, falseSi)]
  | k + 1 => by
    have ih := computableInPolyTime_dfToCf s k
    have hEq : dfToCf (s := s) (k + 1) = fun L =>
        if L.isEmpty then [(falsePi, falseSi)]
        else
          let hd := L.headD (falsePi, falseSi)
          let cs := dfToCf k L.tail
          cs.map (fun p => (orPi hd.1 p.1, p.2)) ++ cs.map (fun p => (p.1, orSi hd.2 p.2)) := by
      funext L; cases L <;> rfl
    rw [hEq]
    have hemp := ComputableInPolyTime.listIsEmpty' (encPair (encGenNorm s) (encGenNorm s))
    have hhd := ComputableInPolyTime.headD
      (encA := encPair (encGenNorm s) (encGenNorm s)) (encL := encPairList s) (falsePi, falseSi)
    have hcs := ih.comp (ComputableInPolyTime.listTail (encPair (encGenNorm s) (encGenNorm s)))
    have hleft : ComputableInPolyTime
        (fun L : PairList s =>
          (dfToCf k L.tail).map fun p => (orPi (L.headD (falsePi, falseSi)).1 p.1, p.2))
        (encPairList s) (encPairList s) := by
      refine ComputableInPolyTime.mapWithInput hcs ?_
      exact ((computableInPolyTime_orPi s).comp
        (((ComputableInPolyTime.fst _ _).comp (hhd.comp (ComputableInPolyTime.fst _ _))).prod
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))).prod
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    have hright : ComputableInPolyTime
        (fun L : PairList s =>
          (dfToCf k L.tail).map fun p => (p.1, orSi (L.headD (falsePi, falseSi)).2 p.2))
        (encPairList s) (encPairList s) := by
      refine ComputableInPolyTime.mapWithInput hcs ?_
      exact ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).prod
        ((computableInPolyTime_orSi s).comp
          (((ComputableInPolyTime.snd _ _).comp (hhd.comp (ComputableInPolyTime.fst _ _))).prod
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))))
    exact ComputableInPolyTime.ite' hemp
      (ComputableInPolyTime.const (encOut := encPairList s) [(falsePi, falseSi)])
      (hleft.listAppend' hright)

private theorem computableInPolyTime_opToNat :
    ComputableInPolyTime Unbounded.Op.toNat Unbounded.encOp encUnary :=
  ComputableInPolyTime.of_enc_eq (f := id) .id' fun _ => rfl

private theorem computableInPolyTime_boolNot {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → Bool} (hf : ComputableInPolyTime f encIn encBool) :
    ComputableInPolyTime (fun a => !(f a)) encIn encBool :=
  (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool) (!·)).comp hf

private theorem computableInPolyTime_boolAnd {γ : Type} {encIn : γ ↪ List Bool}
    {f g : γ → Bool} (hf : ComputableInPolyTime f encIn encBool)
    (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun a => f a && g a) encIn encBool :=
  (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
    (fun p : Bool × Bool => p.1 && p.2)).comp (hf.prod hg)

private theorem computableInPolyTime_boolOr {γ : Type} {encIn : γ ↪ List Bool}
    {f g : γ → Bool} (hf : ComputableInPolyTime f encIn encBool)
    (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun a => f a || g a) encIn encBool :=
  (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
    (fun p : Bool × Bool => p.1 || p.2)).comp (hf.prod hg)

/-- **`normalize s r` is polynomial-time** for every fixed `(s, r)`. -/
theorem computableInPolyTime_normalize :
    ∀ (r s : ℕ),
      ComputableInPolyTime
        (fun p : NormIn => normalize s r p.1.1 p.1.2 p.2.1 p.2.2)
        encNormIn (encPair (encPairList s) (encPairList s))
  | 0, s => by
    have hn : ComputableInPolyTime (fun p : NormIn => p.1.1) encNormIn encUnary :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hw : ComputableInPolyTime (fun p : NormIn => p.2.1) encNormIn encNat :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hpol : ComputableInPolyTime (fun p : NormIn => p.2.2) encNormIn encBool :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hmin : ComputableInPolyTime (fun p : NormIn => min p.1.1 p.2.1) encNormIn encUnary :=
      ComputableInPolyTime.binary_min_unary' hn hw
    have hd : ComputableInPolyTime
        (fun p : NormIn => liftFromZero s [[(min p.1.1 p.2.1, p.2.2)]])
        encNormIn (encGenNorm s) :=
      (computableInPolyTime_liftFromZero s).comp
        (ComputableInPolyTime.cons'
          (ComputableInPolyTime.cons' (hmin.prod hpol)
            (ComputableInPolyTime.const (encOut := encList (encPair encUnary encBool)) []))
          (ComputableInPolyTime.const (encOut := encSmallDNF) []))
    exact (ComputableInPolyTime.cons'
          (hd.prod (ComputableInPolyTime.const (encOut := encGenNorm s) falseSi))
          (ComputableInPolyTime.const (encOut := encPairList s) [])).prod
      (ComputableInPolyTime.cons'
          (hd.prod (ComputableInPolyTime.const (encOut := encGenNorm s) trueSi))
          (ComputableInPolyTime.const (encOut := encPairList s) []))
  | r + 1, s => by
    have hn : ComputableInPolyTime (fun p : NormIn => p.1.1) encNormIn encUnary :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hnb : ComputableInPolyTime (fun p : NormIn => p.1.1) encNormIn encNat :=
      ComputableInPolyTime.unary_to_binary.comp hn
    have hgates : ComputableInPolyTime (fun p : NormIn => p.1.2) encNormIn
        (encList (Circuit.encGate Unbounded.encOp)) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hctx : ComputableInPolyTime (fun p : NormIn => p.1) encNormIn
        (encPair encUnary (encList (Circuit.encGate Unbounded.encOp))) :=
      ComputableInPolyTime.fst _ _
    have hw : ComputableInPolyTime (fun p : NormIn => p.2.1) encNormIn encNat :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hpol : ComputableInPolyTime (fun p : NormIn => p.2.2) encNormIn encBool :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hmin : ComputableInPolyTime (fun p : NormIn => min p.1.1 p.2.1) encNormIn encUnary :=
      ComputableInPolyTime.binary_min_unary' hn hw
    have hd : ComputableInPolyTime
        (fun p : NormIn => liftFromZero s [[(min p.1.1 p.2.1, p.2.2)]])
        encNormIn (encGenNorm s) :=
      (computableInPolyTime_liftFromZero s).comp
        (ComputableInPolyTime.cons'
          (ComputableInPolyTime.cons' (hmin.prod hpol)
            (ComputableInPolyTime.const (encOut := encList (encPair encUnary encBool)) []))
          (ComputableInPolyTime.const (encOut := encSmallDNF) []))
    have hbase : ComputableInPolyTime
        (fun p : NormIn =>
          ([(liftFromZero s [[(min p.1.1 p.2.1, p.2.2)]], falseSi)],
           [(liftFromZero s [[(min p.1.1 p.2.1, p.2.2)]], trueSi)]))
        encNormIn (encPair (encPairList s) (encPairList s)) :=
      (ComputableInPolyTime.cons'
          (hd.prod (ComputableInPolyTime.const (encOut := encGenNorm s) falseSi))
          (ComputableInPolyTime.const (encOut := encPairList s) [])).prod
        (ComputableInPolyTime.cons'
          (hd.prod (ComputableInPolyTime.const (encOut := encGenNorm s) trueSi))
          (ComputableInPolyTime.const (encOut := encPairList s) []))
    have hlt : ComputableInPolyTime (fun p : NormIn => decide (p.2.1 < p.1.1)) encNormIn encBool :=
      ComputableInPolyTime.binary_lt' hw hnb
    have hidx : ComputableInPolyTime (fun p : NormIn => p.2.1 - p.1.1) encNormIn encNat :=
      ComputableInPolyTime.binary_sub' hw hnb
    have hg : ComputableInPolyTime
        (fun p : NormIn => p.1.2.getD (p.2.1 - p.1.1) (Unbounded.Op.not, []))
        encNormIn (Circuit.encGate Unbounded.encOp) :=
      ComputableInPolyTime.listGetD_binary (encA := Circuit.encGate Unbounded.encOp)
        (encL := encList (Circuit.encGate Unbounded.encOp)) (Unbounded.Op.not, []) hgates hidx
    have hcode : ComputableInPolyTime
        (fun p : NormIn => (p.1.2.getD (p.2.1 - p.1.1) (Unbounded.Op.not, [])).1.toNat)
        encNormIn encUnary :=
      computableInPolyTime_opToNat.comp ((ComputableInPolyTime.fst _ _).comp hg)
    have hargs : ComputableInPolyTime
        (fun p : NormIn => (p.1.2.getD (p.2.1 - p.1.1) (Unbounded.Op.not, [])).2)
        encNormIn (encList encNat) :=
      (ComputableInPolyTime.snd _ _).comp hg
    have ha0 : ComputableInPolyTime
        (fun p : NormIn => (p.1.2.getD (p.2.1 - p.1.1) (Unbounded.Op.not, [])).2.getD 0 0)
        encNormIn encNat :=
      ComputableInPolyTime.listGetDWithInput (fallback := 0) hargs
        (ComputableInPolyTime.const (encOut := encUnary) 0)
    have ha1 : ComputableInPolyTime
        (fun p : NormIn => (p.1.2.getD (p.2.1 - p.1.1) (Unbounded.Op.not, [])).2.getD 1 0)
        encNormIn encNat :=
      ComputableInPolyTime.listGetDWithInput (fallback := 0) hargs
        (ComputableInPolyTime.const (encOut := encUnary) 1)
    have ihs := computableInPolyTime_normalize r s
    have hrecNot := ihs.comp (hctx.prod (ha0.prod (computableInPolyTime_boolNot hpol)))
    have hrec0 := ihs.comp (hctx.prod (ha0.prod hpol))
    have hrec1 := ihs.comp (hctx.prod (ha1.prod hpol))
    have hbinAnd : ComputableInPolyTime
        (fun p : NormIn =>
          let r1 := normalize s r p.1.1 p.1.2
            ((p.1.2.getD (p.2.1 - p.1.1) (Unbounded.Op.not, [])).2.getD 0 0) p.2.2
          let r2 := normalize s r p.1.1 p.1.2
            ((p.1.2.getD (p.2.1 - p.1.1) (Unbounded.Op.not, [])).2.getD 1 0) p.2.2
          (r1.1 ++ r2.1, cfToDf (2 * normCap r) (r1.1 ++ r2.1)))
        encNormIn (encPair (encPairList s) (encPairList s)) := by
      have hcf := ((ComputableInPolyTime.fst _ _).comp hrec0).listAppend'
        ((ComputableInPolyTime.fst _ _).comp hrec1)
      exact hcf.prod ((computableInPolyTime_cfToDf s (2 * normCap r)).comp hcf)
    have hbinOr : ComputableInPolyTime
        (fun p : NormIn =>
          let r1 := normalize s r p.1.1 p.1.2
            ((p.1.2.getD (p.2.1 - p.1.1) (Unbounded.Op.not, [])).2.getD 0 0) p.2.2
          let r2 := normalize s r p.1.1 p.1.2
            ((p.1.2.getD (p.2.1 - p.1.1) (Unbounded.Op.not, [])).2.getD 1 0) p.2.2
          (dfToCf (2 * normCap r) (r1.2 ++ r2.2), r1.2 ++ r2.2))
        encNormIn (encPair (encPairList s) (encPairList s)) := by
      have hdf := ((ComputableInPolyTime.snd _ _).comp hrec0).listAppend'
        ((ComputableInPolyTime.snd _ _).comp hrec1)
      exact ((computableInPolyTime_dfToCf s (2 * normCap r)).comp hdf).prod hdf
    have hconstT : ComputableInPolyTime
        (fun _ : NormIn => (([(truePi, falseSi)], [(truePi, trueSi)]) : PairList s × PairList s))
        encNormIn (encPair (encPairList s) (encPairList s)) :=
      ComputableInPolyTime.const _
    have hconstF : ComputableInPolyTime
        (fun _ : NormIn => (([(falsePi, falseSi)], [(falsePi, trueSi)]) : PairList s × PairList s))
        encNormIn (encPair (encPairList s) (encPairList s)) :=
      ComputableInPolyTime.const _
    have hlarge : ComputableInPolyTime
        (fun p : NormIn =>
          let g := p.1.2.getD (p.2.1 - p.1.1) (Unbounded.Op.not, [])
          match s with
          | 0 => ([(falsePi, falseSi)], [(falsePi, trueSi)])
          | s' + 1 =>
            if ((g.1.toNat % 2 == 1) && p.2.2) || ((g.1.toNat % 2 == 0) && !p.2.2) then
              let P : GenNorm (s' + 1) :=
                g.2.flatMap fun u =>
                  (normalize s' r p.1.1 p.1.2 u p.2.2).1.flatMap fun q => orPiSi q.1 q.2
              ([(P, falseSi)], [(P, trueSi)])
            else
              let Q : GenNorm (s' + 1) :=
                g.2.flatMap fun u =>
                  (normalize s' r p.1.1 p.1.2 u p.2.2).2.flatMap fun q => andPiSi q.1 q.2
              ([(falsePi, Q)], [(truePi, Q)]))
        encNormIn (encPair (encPairList s) (encPairList s)) := by
      cases s with
      | zero => exact hconstF
      | succ s' =>
        have ih' := computableInPolyTime_normalize r s'
        have hcode_bin : ComputableInPolyTime
            (fun p : NormIn => (p.1.2.getD (p.2.1 - p.1.1) (Unbounded.Op.not, [])).1.toNat)
            encNormIn encNat :=
          ComputableInPolyTime.unary_to_binary.comp hcode
        have hpar : ComputableInPolyTime
            (fun p : NormIn =>
              ((p.1.2.getD (p.2.1 - p.1.1) (Unbounded.Op.not, [])).1.toNat % 2 == 1))
            encNormIn encBool := by
          have hbit := ComputableInPolyTime.binary_lt'
            (ComputableInPolyTime.const (encOut := encNat) 0)
            (ComputableInPolyTime.binary_and' hcode_bin
              (ComputableInPolyTime.const (encOut := encNat) 1))
          exact hbit.of_enc_eq fun p => congrArg encBool <| by
            generalize (p.1.2.getD (p.2.1 - p.1.1) (Unbounded.Op.not, [])).1.toNat = m
            rw [Nat.and_one_is_mod]
            rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
        have hcond : ComputableInPolyTime
            (fun p : NormIn =>
              (((p.1.2.getD (p.2.1 - p.1.1) (Unbounded.Op.not, [])).1.toNat % 2 == 1) && p.2.2) ||
              (((p.1.2.getD (p.2.1 - p.1.1) (Unbounded.Op.not, [])).1.toNat % 2 == 0) && !p.2.2))
            encNormIn encBool := by
          have hpar0 : ComputableInPolyTime
              (fun p : NormIn =>
                ((p.1.2.getD (p.2.1 - p.1.1) (Unbounded.Op.not, [])).1.toNat % 2 == 0))
              encNormIn encBool :=
            (computableInPolyTime_boolNot hpar).of_enc_eq fun p => congrArg encBool <| by
              generalize (p.1.2.getD (p.2.1 - p.1.1) (Unbounded.Op.not, [])).1.toNat = m
              rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
          exact computableInPolyTime_boolOr (computableInPolyTime_boolAnd hpar hpol)
            (computableInPolyTime_boolAnd hpar0 (computableInPolyTime_boolNot hpol))
        have hP : ComputableInPolyTime
            (fun p : NormIn =>
              (p.1.2.getD (p.2.1 - p.1.1) (Unbounded.Op.not, [])).2.flatMap fun u =>
                (normalize s' r p.1.1 p.1.2 u p.2.2).1.flatMap fun q => orPiSi q.1 q.2)
            encNormIn (encGenNorm (s' + 1)) := by
          refine ComputableInPolyTime.flatMapWithInput hargs ?_
          have hsub_rec : ComputableInPolyTime
              (fun x : NormIn × ℕ => (normalize s' r x.1.1.1 x.1.1.2 x.2 x.1.2.2).1)
              (encPair encNormIn encNat) (encPairList s') :=
            (ComputableInPolyTime.fst _ _).comp (ih'.comp
              ((hctx.comp (ComputableInPolyTime.fst _ _)).prod
                ((ComputableInPolyTime.snd _ _).prod (hpol.comp (ComputableInPolyTime.fst _ _)))))
          exact ComputableInPolyTime.flatMapWithInput hsub_rec
            ((computableInPolyTime_orPiSi s').comp (ComputableInPolyTime.snd _ _))
        have hQ : ComputableInPolyTime
            (fun p : NormIn =>
              (p.1.2.getD (p.2.1 - p.1.1) (Unbounded.Op.not, [])).2.flatMap fun u =>
                (normalize s' r p.1.1 p.1.2 u p.2.2).2.flatMap fun q => andPiSi q.1 q.2)
            encNormIn (encGenNorm (s' + 1)) := by
          refine ComputableInPolyTime.flatMapWithInput hargs ?_
          have hsub_rec : ComputableInPolyTime
              (fun x : NormIn × ℕ => (normalize s' r x.1.1.1 x.1.1.2 x.2 x.1.2.2).2)
              (encPair encNormIn encNat) (encPairList s') :=
            (ComputableInPolyTime.snd _ _).comp (ih'.comp
              ((hctx.comp (ComputableInPolyTime.fst _ _)).prod
                ((ComputableInPolyTime.snd _ _).prod (hpol.comp (ComputableInPolyTime.fst _ _)))))
          exact ComputableInPolyTime.flatMapWithInput hsub_rec
            ((computableInPolyTime_andPiSi s').comp (ComputableInPolyTime.snd _ _))
        have hPpair : ComputableInPolyTime
            (fun p : NormIn =>
              let P := (p.1.2.getD (p.2.1 - p.1.1) (Unbounded.Op.not, [])).2.flatMap fun u =>
                (normalize s' r p.1.1 p.1.2 u p.2.2).1.flatMap fun q => orPiSi q.1 q.2
              ([(P, falseSi)], [(P, trueSi)]))
            encNormIn (encPair (encPairList (s' + 1)) (encPairList (s' + 1))) :=
          (ComputableInPolyTime.cons'
              (hP.prod (ComputableInPolyTime.const (encOut := encGenNorm (s' + 1)) falseSi))
              (ComputableInPolyTime.const (encOut := encPairList (s' + 1)) [])).prod
            (ComputableInPolyTime.cons'
              (hP.prod (ComputableInPolyTime.const (encOut := encGenNorm (s' + 1)) trueSi))
              (ComputableInPolyTime.const (encOut := encPairList (s' + 1)) []))
        have hQpair : ComputableInPolyTime
            (fun p : NormIn =>
              let Q := (p.1.2.getD (p.2.1 - p.1.1) (Unbounded.Op.not, [])).2.flatMap fun u =>
                (normalize s' r p.1.1 p.1.2 u p.2.2).2.flatMap fun q => andPiSi q.1 q.2
              ([(falsePi, Q)], [(truePi, Q)]))
            encNormIn (encPair (encPairList (s' + 1)) (encPairList (s' + 1))) :=
          (ComputableInPolyTime.cons'
              ((ComputableInPolyTime.const (encOut := encGenNorm (s' + 1)) falsePi).prod hQ)
              (ComputableInPolyTime.const (encOut := encPairList (s' + 1)) [])).prod
            (ComputableInPolyTime.cons'
              ((ComputableInPolyTime.const (encOut := encGenNorm (s' + 1)) truePi).prod hQ)
              (ComputableInPolyTime.const (encOut := encPairList (s' + 1)) []))
        exact ComputableInPolyTime.ite' hcond hPpair hQpair
    have heq0 := ComputableInPolyTime.unary_beq' hcode
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have heq1 := ComputableInPolyTime.unary_beq' hcode
      (ComputableInPolyTime.const (encOut := encUnary) 1)
    have heq2 := ComputableInPolyTime.unary_beq' hcode
      (ComputableInPolyTime.const (encOut := encUnary) 2)
    have heq34 := computableInPolyTime_boolOr
      (ComputableInPolyTime.unary_beq' hcode (ComputableInPolyTime.const (encOut := encUnary) 3))
      (ComputableInPolyTime.unary_beq' hcode (ComputableInPolyTime.const (encOut := encUnary) 4))
    have heq5 := ComputableInPolyTime.unary_beq' hcode
      (ComputableInPolyTime.const (encOut := encUnary) 5)
    have heq6 := ComputableInPolyTime.unary_beq' hcode
      (ComputableInPolyTime.const (encOut := encUnary) 6)
    have hcond5 := computableInPolyTime_boolOr
      (computableInPolyTime_boolAnd heq5 hpol)
      (computableInPolyTime_boolAnd heq6 (computableInPolyTime_boolNot hpol))
    have hcond6 := computableInPolyTime_boolOr
      (computableInPolyTime_boolAnd heq6 hpol)
      (computableInPolyTime_boolAnd heq5 (computableInPolyTime_boolNot hpol))
    have hfull := ComputableInPolyTime.ite' hlt hbase
      (ComputableInPolyTime.ite' heq0 hrecNot
        (ComputableInPolyTime.ite' heq1 (ComputableInPolyTime.ite' hpol hconstT hconstF)
          (ComputableInPolyTime.ite' heq2 (ComputableInPolyTime.ite' hpol hconstF hconstT)
            (ComputableInPolyTime.ite' heq34 hrec0
              (ComputableInPolyTime.ite' hcond5 hbinAnd
                (ComputableInPolyTime.ite' hcond6 hbinOr hlarge))))))
    refine hfull.of_enc_eq fun p => congrArg (encPair (encPairList s) (encPairList s)) ?_
    cases s with
    | zero =>
      by_cases hlt' : p.2.1 < p.1.1
      · simp [normalize_succ, hlt']
      · simp only [normalize_succ, hlt', ↓reduceIte]
        rfl
    | succ s' =>
      by_cases hlt' : p.2.1 < p.1.1
      · simp [normalize_succ, hlt']
      · simp only [normalize_succ, hlt', ↓reduceIte]
        rfl

/-! ### Kleene 3-valued evaluation of `SmallDNF` leaves on brackets -/

/-- Kleene evaluation of a literal `(v, pos)` from bracket `P` for weight `kk`. -/
@[expose] def litKleene (kk : ℕ) (P : List (ℕ × ℕ)) (lit : ℕ × Bool) : Option Bool :=
  match know kk P lit.1 with
  | none => none
  | some b => some (if lit.2 then b else !b)

/-- Kleene evaluation of a conjunction of literals. -/
@[expose] def termKleene (kk : ℕ) (P : List (ℕ × ℕ)) (term : List (ℕ × Bool)) : Option Bool :=
  if term.any (fun lit => litKleene kk P lit == some false) then some false
  else if term.all (fun lit => litKleene kk P lit == some true) then some true
  else none

/-- Kleene evaluation of a `SmallDNF`. -/
@[expose] def dnfKleene (kk : ℕ) (P : List (ℕ × ℕ)) (D : SmallDNF) : Option Bool :=
  if D.any (fun term => termKleene kk P term == some true) then some true
  else if D.all (fun term => termKleene kk P term == some false) then some false
  else none

/-- Indicator assignment of the `kk` positions `u 0, …, u (kk - 1)`. -/
@[expose] def selAssign (kk : ℕ) (u : ℕ → ℕ) : ℕ → Bool :=
  fun s => decide (∃ i < kk, u i = s)

theorem litKleene_sound {kk : ℕ} {u : ℕ → ℕ} (hu : StrictMonoOn u (Set.Iio kk))
    {P : List (ℕ × ℕ)} (hP : ∀ p ∈ P, p.1 < kk ∧ p.2 = u p.1) {lit : ℕ × Bool} {b : Bool}
    (h : litKleene kk P lit = some b) :
    b = (if lit.2 then selAssign kk u lit.1 else !(selAssign kk u lit.1)) := by
  unfold litKleene at h
  cases hk : know kk P lit.1 with
  | none => simp [hk] at h
  | some v =>
    rw [hk] at h
    injection h with hb
    subst hb
    have hv := know_sound hu hP hk
    simp [selAssign, hv]

theorem termKleene_sound {kk : ℕ} {u : ℕ → ℕ} (hu : StrictMonoOn u (Set.Iio kk))
    {P : List (ℕ × ℕ)} (hP : ∀ p ∈ P, p.1 < kk ∧ p.2 = u p.1) {term : List (ℕ × Bool)} {b : Bool}
    (h : termKleene kk P term = some b) :
    b = term.all (fun lit => if lit.2 then selAssign kk u lit.1 else !(selAssign kk u lit.1)) := by
  unfold termKleene at h
  split_ifs at h with h1 h2
  · injection h with hb; subst hb
    obtain ⟨lit, hlit, hval⟩ := List.any_eq_true.1 h1
    have hlit' := litKleene_sound hu hP (beq_iff_eq.1 hval)
    symm
    rw [List.all_eq_false]
    exact ⟨lit, hlit, by rw [← hlit']; decide⟩
  · injection h with hb; subst hb
    symm
    rw [List.all_eq_true]
    intro lit hlit
    have hval := List.all_eq_true.1 h2 lit hlit
    exact (litKleene_sound hu hP (beq_iff_eq.1 hval)).symm

theorem dnfKleene_sound {kk : ℕ} {u : ℕ → ℕ} (hu : StrictMonoOn u (Set.Iio kk))
    {P : List (ℕ × ℕ)} (hP : ∀ p ∈ P, p.1 < kk ∧ p.2 = u p.1) {D : SmallDNF} {b : Bool}
    (h : dnfKleene kk P D = some b) :
    b = evalDNF D (selAssign kk u) := by
  unfold dnfKleene at h
  split_ifs at h with h1 h2
  · injection h with hb; subst hb
    obtain ⟨term, hterm, hval⟩ := List.any_eq_true.1 h1
    have ht' := termKleene_sound hu hP (beq_iff_eq.1 hval)
    symm
    rw [evalDNF_eq, List.any_eq_true]
    exact ⟨term, hterm, ht'.symm⟩
  · injection h with hb; subst hb
    symm
    rw [evalDNF_eq, List.any_eq_false]
    intro term hterm
    have hval := List.all_eq_true.1 h2 term hterm
    have ht' := termKleene_sound hu hP (beq_iff_eq.1 hval)
    rw [← ht']; decide

theorem dnfKleene_eq_some_of_defined {kk : ℕ} {u : ℕ → ℕ} (hu : StrictMonoOn u (Set.Iio kk))
    {P : List (ℕ × ℕ)} (hP : ∀ p ∈ P, p.1 < kk ∧ p.2 = u p.1) {D : SmallDNF}
    (hdef : ∀ term ∈ D, ∀ lit ∈ term, know kk P lit.1 ≠ none) :
    dnfKleene kk P D = some (evalDNF D (selAssign kk u)) := by
  have hterm_ne : ∀ term ∈ D, termKleene kk P term ≠ none := by
    intro term hterm
    unfold termKleene
    split_ifs with h1 h2
    · simp
    · simp
    · exfalso
      rw [Bool.not_eq_true, List.all_eq_false] at h2
      obtain ⟨lit, hlit, hne⟩ := h2
      have hnd := hdef term hterm lit hlit
      cases hk : know kk P lit.1 with
      | none => exact hnd hk
      | some v =>
        have hlk : litKleene kk P lit = some (if lit.2 then v else !v) := by
          simp [litKleene, hk]
        cases hbv : (if lit.2 then v else !v)
        · rw [hbv] at hlk
          have : term.any (fun l => litKleene kk P l == some false) = true :=
            List.any_eq_true.2 ⟨lit, hlit, by simp [hlk]⟩
          exact h1 this
        · rw [hbv] at hlk
          simp [hlk] at hne
  have hdnf_ne : dnfKleene kk P D ≠ none := by
    unfold dnfKleene
    split_ifs with h1 h2
    · simp
    · simp
    · exfalso
      rw [Bool.not_eq_true, List.all_eq_false] at h2
      obtain ⟨term, hterm, hne⟩ := h2
      have hnt := hterm_ne term hterm
      cases htk : termKleene kk P term with
      | none => exact hnt htk
      | some b =>
        cases b
        · simp [htk] at hne
        · have : D.any (fun t => termKleene kk P t == some true) = true :=
            List.any_eq_true.2 ⟨term, hterm, by simp [htk]⟩
          exact h1 this
  cases hres : dnfKleene kk P D with
  | none => exact (hdnf_ne hres).elim
  | some b =>
    congr 1
    exact dnfKleene_sound hu hP hres

/-- The finset of variable indices occurring in `D : SmallDNF`. -/
def dnfVarSet (D : SmallDNF) : Finset ℕ :=
  (D.flatMap fun term => term.map Prod.fst).toFinset

theorem mem_dnfVarSet {D : SmallDNF} {term : List (ℕ × Bool)} {lit : ℕ × Bool}
    (ht : term ∈ D) (hl : lit ∈ term) : lit.1 ∈ dnfVarSet D := by
  simp only [dnfVarSet, List.mem_toFinset, List.mem_flatMap, List.mem_map]
  exact ⟨term, ht, lit, hl, rfl⟩

theorem card_dnfVarSet_le (D : SmallDNF) : (dnfVarSet D).card ≤ dnfSize D := by
  calc (dnfVarSet D).card ≤ (D.flatMap fun term => term.map Prod.fst).length :=
        List.toFinset_card_le _
    _ ≤ dnfSize D := by
        induction D with
        | nil => simp [dnfSize_eq]
        | cons t rest ih =>
          have h1 : dnfSize (t :: rest) = (t.length + 1) + dnfSize rest := rfl
          rw [List.flatMap_cons, List.length_append, List.length_map, h1]
          omega

/-! ### Generalized `B`-bounded brackets and index lists -/

/-- All brackets of length `≤ B` over `(j < kk, s < n)`. -/
@[expose] def bracketsB (B n kk : ℕ) : List (List (ℕ × ℕ)) :=
  (WCS.ToClique.pairs n kk).listsUpTo B

/-- All index lists of length `≤ B` over `j < kk`. -/
@[expose] def indexListsB (B kk : ℕ) : List (List ℕ) :=
  (List.range kk).listsUpTo B

theorem mem_bracketsB {B n kk : ℕ} {P : List (ℕ × ℕ)} :
    P ∈ bracketsB B n kk ↔ P.length ≤ B ∧ ∀ p ∈ P, p.1 < kk ∧ p.2 < n := by
  simp only [bracketsB, List.mem_listsUpTo, WCS.ToClique.mem_pairs]

theorem mem_indexListsB {B kk : ℕ} {C : List ℕ} :
    C ∈ indexListsB B kk ↔ C.length ≤ B ∧ ∀ j ∈ C, j < kk := by
  simp only [indexListsB, List.mem_listsUpTo, List.mem_range]

theorem nodup_indexListsB (B kk : ℕ) : (indexListsB B kk).Nodup :=
  List.nodup_listsUpTo List.nodup_range _

theorem length_indexListsB_le (B kk : ℕ) : (indexListsB B kk).length ≤ (kk + 1) ^ B := by
  have h := List.length_listsUpTo_le (List.range kk) B
  rwa [List.length_range] at h

/-- Every `SmallDNF` with `dnfSize ≤ B` is completely decided by some correct bracket of
length `≤ 2 * B`. -/
theorem exists_indexList_decides_dnf {B n kk : ℕ} {u : ℕ → ℕ} (hu : StrictMonoOn u (Set.Iio kk))
    (hu_lt : ∀ j < kk, u j < n) {D : SmallDNF} (hD : dnfSize D ≤ B) :
    ∃ C ∈ indexListsB (2 * B) kk,
      let P := C.map fun j => (j, u j)
      P ∈ bracketsB (2 * B) n kk ∧
      dnfKleene kk P D = some (evalDNF D (selAssign kk u)) := by
  obtain ⟨J, hJcard, hJlt, hJknow⟩ := exists_cover hu (dnfVarSet D)
  have hJle : J.card ≤ 2 * B :=
    hJcard.trans (Nat.mul_le_mul_left 2 ((card_dnfVarSet_le D).trans hD))
  let C : List ℕ := J.sort (· ≤ ·)
  have hCmem : ∀ j, j ∈ C ↔ j ∈ J := fun j => Finset.mem_sort _
  have hClen : C.length ≤ 2 * B := by simpa [C, Finset.length_sort] using hJle
  have hCin : C ∈ indexListsB (2 * B) kk :=
    mem_indexListsB.2 ⟨hClen, fun j hj => hJlt j ((hCmem j).1 hj)⟩
  let P : List (ℕ × ℕ) := C.map fun j => (j, u j)
  have hPin : P ∈ bracketsB (2 * B) n kk := by
    refine mem_bracketsB.2 ⟨by simpa [P] using hClen, fun p hp => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
    have hjk := hJlt j ((hCmem j).1 hj)
    exact ⟨hjk, hu_lt j hjk⟩
  have hPcorr : ∀ p ∈ P, p.1 < kk ∧ p.2 = u p.1 := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
    exact ⟨hJlt j ((hCmem j).1 hj), rfl⟩
  have hdef : ∀ term ∈ D, ∀ lit ∈ term, know kk P lit.1 ≠ none := by
    intro term hterm lit hlit
    apply hJknow P _ lit.1 (mem_dnfVarSet hterm hlit)
    intro j hj
    exact List.mem_map.2 ⟨j, (hCmem j).2 hj, rfl⟩
  exact ⟨C, hCin, hPin, dnfKleene_eq_some_of_defined hu hPcorr hdef⟩

/-! ### Decoding a consistent bracket family into a weight-`kk` bitstring -/

/-- Given a family assigning to every `C ∈ indexListsB B kk` (`B ≥ 1`) a bracket `pick C` in
`bracketsB B n kk` whose first coordinates equal `C`, such that all chosen brackets are pairwise
`consistent`, we recover a strictly increasing `u : ℕ → ℕ` on `< kk` with `u j < n` and
`pick C = C.map (fun j => (j, u j))` for all `C`. -/
theorem decode_consistent_brackets {B n kk : ℕ} (hB : 1 ≤ B)
    (pick : List ℕ → List (ℕ × ℕ))
    (hmem : ∀ C ∈ indexListsB B kk, pick C ∈ bracketsB B n kk ∧ (pick C).map Prod.fst = C)
    (hcons : ∀ C₁ ∈ indexListsB B kk, ∀ C₂ ∈ indexListsB B kk,
      consistent (pick C₁) (pick C₂) = true) :
    ∃ u : ℕ → ℕ, StrictMonoOn u (Set.Iio kk) ∧ (∀ j < kk, u j < n) ∧
      ∀ C ∈ indexListsB B kk, ∀ p ∈ pick C, p.1 < kk ∧ p.2 = u p.1 := by
  have hsing : ∀ j < kk, [j] ∈ indexListsB B kk := fun j hj =>
    mem_indexListsB.2 ⟨by simpa using hB, by simpa using hj⟩
  let u : ℕ → ℕ := fun j => ((pick [j]).headD (j, 0)).2
  have hsing_eq : ∀ j < kk, pick [j] = [(j, u j)] := by
    intro j hj
    have hmap := (hmem [j] (hsing j hj)).2
    cases hp : pick [j] with
    | nil => simp [hp] at hmap
    | cons p rest =>
      rw [hp] at hmap
      simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at hmap
      obtain ⟨rfl, rfl⟩ := hmap
      simp [u, hp]
  have hu_lt : ∀ j < kk, u j < n := by
    intro j hj
    have h := (mem_bracketsB.1 (hmem [j] (hsing j hj)).1).2 (j, u j) (by rw [hsing_eq j hj]; simp)
    exact h.2
  have hu_mono : StrictMonoOn u (Set.Iio kk) := by
    intro i hi j hj hij
    have hci := hcons [i] (hsing i hi) [j] (hsing j hj)
    rw [hsing_eq i hi, hsing_eq j hj, consistent_iff] at hci
    have hok := pairOk_iff (i, u i) (j, u j) |>.1 (hci _ List.mem_cons_self _ List.mem_cons_self)
    exact hok.2.1 hij
  refine ⟨u, hu_mono, hu_lt, fun C hC p hp => ?_⟩
  have hp_br := (mem_bracketsB.1 (hmem C hC).1).2 p hp
  have hci := hcons C hC [p.1] (hsing p.1 hp_br.1)
  rw [hsing_eq p.1 hp_br.1, consistent_iff] at hci
  have hok := pairOk_iff p (p.1, u p.1) |>.1 (hci p hp _ List.mem_cons_self)
  exact ⟨hp_br.1, hok.1.1 rfl⟩

/-- Extract a strictly increasing enumeration `u : ℕ → ℕ` of the `1`-positions of `x : BitString n`
with `weight x = kk`. -/
theorem exists_strictMono_of_weight {n kk : ℕ} (x : Cslib.BitString n)
    (hx : Cslib.BitString.weight x = kk) :
    ∃ u : ℕ → ℕ, StrictMonoOn u (Set.Iio kk) ∧ (∀ j < kk, u j < n) ∧
      ∀ s (hs : s < n), selAssign kk u s = x ⟨s, hs⟩ := by
  let S : Finset ℕ := (Finset.univ.filter fun i : Fin n => x i = true).map
    ⟨Fin.val, Fin.val_injective⟩
  have hScard : S.card = kk := by
    rw [Finset.card_map]
    simpa [Cslib.BitString.weight] using hx
  let L : List ℕ := S.sort (· ≤ ·)
  have hLlen : L.length = kk := by simpa [L, Finset.length_sort] using hScard
  have hLlt : L.Pairwise (· < ·) :=
    ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2
  let u : ℕ → ℕ := fun j => L.getD j 0
  have hu_mono : StrictMonoOn u (Set.Iio kk) := by
    intro i hi j hj hij
    have hi' : i < L.length := by rw [hLlen]; exact hi
    have hj' : j < L.length := by rw [hLlen]; exact hj
    simp only [u, List.getD_eq_getElem, hi', hj']
    exact List.pairwise_iff_getElem.1 hLlt i j hi' hj' hij
  have hu_mem : ∀ j < kk, u j ∈ S := by
    intro j hj
    have hj' : j < L.length := by rw [hLlen]; exact hj
    have hmemL : L[j] ∈ L := List.getElem_mem hj'
    simp only [u, List.getD_eq_getElem, hj']
    exact (Finset.mem_sort (· ≤ ·)).1 hmemL
  have hu_lt : ∀ j < kk, u j < n := by
    intro j hj
    obtain ⟨i, _, hi⟩ := Finset.mem_map.1 (hu_mem j hj)
    rw [← hi]; exact i.isLt
  refine ⟨u, hu_mono, hu_lt, fun s hs => ?_⟩
  rw [Bool.eq_iff_iff]
  simp only [selAssign, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨i, hi, heq⟩ := Finset.mem_map.1 (hu_mem j hj)
    have hxi : x i = true := (Finset.mem_filter.1 hi).2
    have hfin : (⟨u j, hs⟩ : Fin n) = i := Fin.ext heq.symm
    rw [hfin]; exact hxi
  · intro hxs
    have hsS : s ∈ S :=
      Finset.mem_map.2 ⟨⟨s, hs⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxs⟩, rfl⟩
    have hsL : s ∈ L := (Finset.mem_sort _).2 hsS
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.1 hsL
    refine ⟨j, by omega, ?_⟩
    simp [u, hj, hget]

/-- Build a `BitString n` of `weight = kk` from `u : ℕ → ℕ` strictly increasing on `< kk`
with `u j < n`. -/
theorem exists_bitString_of_strictMono {n kk : ℕ} {u : ℕ → ℕ}
    (hu : StrictMonoOn u (Set.Iio kk)) (hu_lt : ∀ j < kk, u j < n) :
    ∃ x : Cslib.BitString n, Cslib.BitString.weight x = kk ∧
      ∀ s < n, bitAssign x s = selAssign kk u s := by
  let x : Cslib.BitString n := fun i => selAssign kk u i.val
  have hwt : Cslib.BitString.weight x = kk := by
    rw [Cslib.BitString.weight]
    have hbij : (Finset.univ.filter fun i : Fin n => x i = true) =
        (Finset.range kk).attach.image fun j => ⟨u j.1, hu_lt j.1 (Finset.mem_range.1 j.2)⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, x, selAssign, decide_eq_true_eq, Fin.ext_iff]
      constructor
      · rintro ⟨j, hj, hji⟩
        exact ⟨⟨j, Finset.mem_range.2 hj⟩, hji⟩
      · rintro ⟨⟨j, hj⟩, hji⟩
        exact ⟨j, Finset.mem_range.1 hj, hji⟩
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have hval : u a.1 = u b.1 := congrArg Fin.val hab
      have ha : a.1 < kk := Finset.mem_range.1 a.2
      have hb : b.1 < kk := Finset.mem_range.1 b.2
      exact Subtype.ext (hu.injOn ha hb hval)
  exact ⟨x, hwt, fun s hs => by simp [bitAssign_eq, hs, x]⟩

/-! ### Polynomial-time computability of `dnfKleene`, `bracketsB`, `indexListsB` -/

section PolyBracket

variable {γ : Type} {encIn : γ ↪ List Bool}

attribute [local fun_prop] computableInPolyTime_know computableInPolyTime_consistent

theorem computableInPolyTime_litKleene {kk : γ → ℕ} {P : γ → List (ℕ × ℕ)} {lit : γ → ℕ × Bool}
    (hkk : ComputableInPolyTime kk encIn encUnary)
    (hP : ComputableInPolyTime P encIn (encList (encPair encUnary encUnary)))
    (hlit : ComputableInPolyTime lit encIn (encPair encUnary encBool)) :
    ComputableInPolyTime (fun a => litKleene (kk a) (P a) (lit a)) encIn (encOption encBool) := by
  have hk := computableInPolyTime_know hkk hP ((ComputableInPolyTime.fst _ _).comp hlit)
  have hpos := (ComputableInPolyTime.snd _ _).comp hlit
  have hf : ComputableInPolyTime
      (fun p : Option Bool × Bool =>
        match p.1 with
        | none => none
        | some b => some (if p.2 then b else !b))
      (encPair (encOption encBool) encBool) (encOption encBool) :=
    ComputableInPolyTime.of_finite _
  exact hf.comp (hk.prod hpos)

theorem computableInPolyTime_termKleene {kk : γ → ℕ} {P : γ → List (ℕ × ℕ)}
    {term : γ → List (ℕ × Bool)}
    (hkk : ComputableInPolyTime kk encIn encUnary)
    (hP : ComputableInPolyTime P encIn (encList (encPair encUnary encUnary)))
    (ht : ComputableInPolyTime term encIn (encList (encPair encUnary encBool))) :
    ComputableInPolyTime (fun a => termKleene (kk a) (P a) (term a)) encIn (encOption encBool) := by
  have hstep := computableInPolyTime_litKleene
    (hkk.comp (ComputableInPolyTime.fst _ _))
    (hP.comp (ComputableInPolyTime.fst _ _))
    (ComputableInPolyTime.snd _ _)
  have hisF : ComputableInPolyTime (fun o : Option Bool => o == some false)
      (encOption encBool) encBool := ComputableInPolyTime.of_finite _
  have hisT : ComputableInPolyTime (fun o : Option Bool => o == some true)
      (encOption encBool) encBool := ComputableInPolyTime.of_finite _
  have hany : ComputableInPolyTime
      (fun a => (term a).any fun lit => litKleene (kk a) (P a) lit == some false) encIn encBool :=
    ComputableInPolyTime.anyWithInput ht
      ((hisF.comp hstep).of_enc_eq fun _ => rfl)
  have hall : ComputableInPolyTime
      (fun a => (term a).all fun lit => litKleene (kk a) (P a) lit == some true) encIn encBool :=
    ComputableInPolyTime.allWith
      (test := fun p : γ × (ℕ × Bool) => litKleene (kk p.1) (P p.1) p.2 == some true)
      ((hisT.comp hstep).of_enc_eq fun _ => rfl) .id' ht
  exact ComputableInPolyTime.ite' hany
    (ComputableInPolyTime.const (encOut := encOption encBool) (some false))
    (ComputableInPolyTime.ite' hall
      (ComputableInPolyTime.const (encOut := encOption encBool) (some true))
      (ComputableInPolyTime.const (encOut := encOption encBool) none))

theorem computableInPolyTime_dnfKleene {kk : γ → ℕ} {P : γ → List (ℕ × ℕ)} {D : γ → SmallDNF}
    (hkk : ComputableInPolyTime kk encIn encUnary)
    (hP : ComputableInPolyTime P encIn (encList (encPair encUnary encUnary)))
    (hD : ComputableInPolyTime D encIn encSmallDNF) :
    ComputableInPolyTime (fun a => dnfKleene (kk a) (P a) (D a)) encIn (encOption encBool) := by
  have hstep := computableInPolyTime_termKleene
    (hkk.comp (ComputableInPolyTime.fst _ _))
    (hP.comp (ComputableInPolyTime.fst _ _))
    (ComputableInPolyTime.snd _ _)
  have hisT : ComputableInPolyTime (fun o : Option Bool => o == some true)
      (encOption encBool) encBool := ComputableInPolyTime.of_finite _
  have hisF : ComputableInPolyTime (fun o : Option Bool => o == some false)
      (encOption encBool) encBool := ComputableInPolyTime.of_finite _
  have hany : ComputableInPolyTime
      (fun a => (D a).any fun term => termKleene (kk a) (P a) term == some true) encIn encBool :=
    ComputableInPolyTime.anyWithInput hD
      ((hisT.comp hstep).of_enc_eq fun _ => rfl)
  have hall : ComputableInPolyTime
      (fun a => (D a).all fun term => termKleene (kk a) (P a) term == some false) encIn encBool :=
    ComputableInPolyTime.allWith
      (test := fun p : γ × List (ℕ × Bool) => termKleene (kk p.1) (P p.1) p.2 == some false)
      ((hisF.comp hstep).of_enc_eq fun _ => rfl) .id' hD
  exact ComputableInPolyTime.ite' hany
    (ComputableInPolyTime.const (encOut := encOption encBool) (some true))
    (ComputableInPolyTime.ite' hall
      (ComputableInPolyTime.const (encOut := encOption encBool) (some false))
      (ComputableInPolyTime.const (encOut := encOption encBool) none))

theorem computableInPolyTime_bracketsB (B : ℕ) {n kk : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hkk : ComputableInPolyTime kk encIn encUnary) :
    ComputableInPolyTime (fun a => bracketsB B (n a) (kk a)) encIn
      (encList (encList (encPair encUnary encUnary))) := by
  have hpairs : ComputableInPolyTime (fun a => WCS.ToClique.pairs (n a) (kk a)) encIn
      (encList (encPair encUnary encUnary)) := by
    unfold WCS.ToClique.pairs; fun_prop
  exact ComputableInPolyTime.listsUpTo hpairs B

theorem computableInPolyTime_indexListsB (B : ℕ) {kk : γ → ℕ}
    (hkk : ComputableInPolyTime kk encIn encUnary) :
    ComputableInPolyTime (fun a => indexListsB B (kk a)) encIn (encList (encList encUnary)) :=
  ComputableInPolyTime.listsUpTo (by fun_prop) B

end PolyBracket

end

end Papers.arxiv_2208_12543
