module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Claire Mathieu, Hang
   Zhou, "Unsplittable Euclidean Capacitated Vehicle Routing: A $(2+\epsilon)$-Approximation
   Algorithm", arXiv:2209.05520, https://arxiv.org/abs/2209.05520. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05520.QuadtreeDPComplete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arora–Asano Bounded-Tours PTAS (`lem:Arora-modified`) and Euclidean TSP PTAS

Assembles the deterministic shift-enumeration outer loop around `runShiftDP` and `extractRootSol`,
proving polynomial-time computability (`Turing.MultiTapeTM.ComputableInPolyTime`) and exact
`(1 + ε)`-approximation guarantees under standard Lean axioms:

- `algAroraAsano`: deterministic Arora–Asano bounded-tours CVRP PTAS looping over all
  `(a, b) ∈ [0, L)²` quadtree grid shifts.
- `computableInPolyTime_algAroraAsano`: polynomial-time Turing computability for every fixed
  `(K, M_eps, r0, c_m, c_prec)`.
- `arora_asano_bounded_tours`: `(1 + ε)`-approximation for any `≤ K`-tour CVRP instance with
  demands integer multiples of `1 / (2n)`.
- `lem_arora_modified`: **Lemma 10 (`lem:Arora-modified`, `main.tex:633-636`)** for `≤ 2 * Γ`
  tours and demands integer multiples of `1 / (2n)`.
- `euclidean_tsp_ptas`: Euclidean TSP / single-tour (`totalDemand ≤ 1`) PTAS (`K = 1`), used in
  `alg:manytours` (`main.tex:460`) and `alg:main` (`main.tex:435`).
-/

public section

namespace Papers.arxiv_2209_05520

open Turing.MultiTapeTM

/-! ### Deterministic Shift-Enumeration Outer Loop (`algAroraAsano`) -/

private abbrev ShiftCfg :=
  ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × List ((ℕ × ℕ) × (ℕ × ℕ)))

/-- Evaluates the Arora–Asano DP for a single quadtree shift `(a, b)`. -/
private def evalAroraShift (K rSide : ℕ) (cfg : ShiftCfg) (sh : ℕ × ℕ) :
    Option (ℕ × CVRPSolution) :=
  let depCell := (cfg.2.1.1 + sh.1, cfg.2.1.2 + sh.2)
  let shifted := cfg.2.2.map fun it => ((it.1.1 + sh.1, it.1.2 + sh.2), it.2)
  extractRootSol K (runShiftDP K rSide cfg.1.1.1 cfg.1.1.2 cfg.1.2.1 cfg.1.2.2 depCell shifted)

private def mkBaseItem (M_eps : ℕ) (x : RatCVRPInput) (i : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let ti := x.2.getD i ((0, 0), 0)
  (snapPoint M_eps x ti.1, (i, snapDemand x.2.length ti.2))

private def mkShiftNums (K M_eps r0 c_m c_prec n : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let h := gridLogL M_eps n
  let L := gridL M_eps n
  let k_m := (c_m * (h + 1)).size
  let m0 := 2 ^ k_m
  let rSide := r0 + 4
  let prec := c_prec * (K * 4 * L * L * (2 * rSide + 1) + 1)
  ((prec, L), (m0, 2 * n))

private def mkShiftPairs (L : ℕ) (a : ℕ) : List (ℕ × ℕ) :=
  (List.range L).map fun b => (a, b)

private def mkAllShifts (L : ℕ) : List (ℕ × ℕ) :=
  (List.range L).flatMap (mkShiftPairs L)

private def optToSingleton {α : Type} : Option α → List α
  | none => []
  | some p => [p]

private def pickMinCand (n : ℕ) (cands : List (ℕ × CVRPSolution)) : CVRPSolution :=
  match cands with
  | [] => singletonSol n
  | hd :: tl => (argminBy Prod.fst (fun a b => decide (a < b)) hd tl).2

private def mkShiftCfg (K M_eps r0 c_m c_prec : ℕ) (x : RatCVRPInput) : ShiftCfg :=
  let n := x.2.length
  let depPt := snapPoint M_eps x x.1
  let baseItems := (List.range n).map (mkBaseItem M_eps x)
  (mkShiftNums K M_eps r0 c_m c_prec n, (depPt, baseItems))

private def aroraMainBranch (K M_eps r0 c_m c_prec : ℕ) (x : RatCVRPInput) : CVRPSolution :=
  let n := x.2.length
  let L := gridL M_eps n
  let rSide := r0 + 4
  let cfg := mkShiftCfg K M_eps r0 c_m c_prec x
  let shifts := mkAllShifts L
  let cands := (shifts.map (evalAroraShift K rSide cfg)).flatMap optToSingleton
  pickMinCand n cands

/-- Deterministic Arora–Asano bounded-tours CVRP PTAS for fixed tour bound `K` and accuracy
constants `(M_eps, r0, c_m, c_prec)`. -/
def algAroraAsano (K M_eps r0 c_m c_prec : ℕ) (x : RatCVRPInput) : CVRPSolution :=
  let n := x.2.length
  if n = 0 then []
  else if ratBoxSpan x = 0 then
    if K = 1 then [List.range n] else singletonSol n
  else
    aroraMainBranch K M_eps r0 c_m c_prec x

/-! ### Polynomial-Time Computability (`computableInPolyTime_algAroraAsano`) -/

private theorem two_pow_size_le_two_mul_succ (t : ℕ) : 2 ^ t.size ≤ 2 * (t + 1) := by
  cases t with
  | zero => simp
  | succ m =>
    have hpos : 0 < (m + 1).size := Nat.size_pos.mpr (Nat.succ_pos m)
    have hlo : 2 ^ ((m + 1).size - 1) ≤ m + 1 := Nat.lt_size.mp (by omega)
    have h2 : 2 ^ (m + 1).size = 2 * 2 ^ ((m + 1).size - 1) := by
      have heq : (m + 1).size = ((m + 1).size - 1) + 1 := by omega
      conv_lhs => rw [heq, pow_succ, Nat.mul_comm]
    omega

private theorem computableInPolyTime_evalAroraShift (K rSide : ℕ) :
    ComputableInPolyTime
      (fun q : ShiftCfg × (ℕ × ℕ) => evalAroraShift K rSide q.1 q.2)
      (encPair
        (encPair (encPair (encPair encNat encUnary) (encPair encUnary encUnary))
          (encPair (encPair encNat encNat)
            (encList (encPair (encPair encNat encNat) (encPair encNat encNat)))))
        (encPair encNat encNat))
      (encOption (encPair encNat (encList (encList encNat)))) := by
  let encItem := encPair (encPair encNat encNat) (encPair encNat encNat)
  let encCfg := encPair (encPair (encPair encNat encUnary) (encPair encUnary encUnary))
    (encPair (encPair encNat encNat) (encList encItem))
  let encIn := encPair encCfg (encPair encNat encNat)
  have hpar : ComputableInPolyTime (fun q : ShiftCfg × (ℕ × ℕ) => q.1.1)
      encIn (encPair (encPair encNat encUnary) (encPair encUnary encUnary)) := by fun_prop
  have hdx := ComputableInPolyTime.binary_add'
    (by fun_prop : ComputableInPolyTime (fun q : ShiftCfg × (ℕ × ℕ) => q.1.2.1.1) encIn encNat)
    (by fun_prop : ComputableInPolyTime (fun q : ShiftCfg × (ℕ × ℕ) => q.2.1) encIn encNat)
  have hdy := ComputableInPolyTime.binary_add'
    (by fun_prop : ComputableInPolyTime (fun q : ShiftCfg × (ℕ × ℕ) => q.1.2.1.2) encIn encNat)
    (by fun_prop : ComputableInPolyTime (fun q : ShiftCfg × (ℕ × ℕ) => q.2.2) encIn encNat)
  have hdep := hdx.prod hdy
  have hbase : ComputableInPolyTime (fun q : ShiftCfg × (ℕ × ℕ) => q.1.2.2)
      encIn (encList encItem) := by fun_prop
  let shiftIt : (ShiftCfg × (ℕ × ℕ)) → ((ℕ × ℕ) × (ℕ × ℕ)) → ((ℕ × ℕ) × (ℕ × ℕ)) :=
    fun q it => ((it.1.1 + q.2.1, it.1.2 + q.2.2), it.2)
  have hshift_body : ComputableInPolyTime
      (fun r : (ShiftCfg × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => shiftIt r.1 r.2)
      (encPair encIn encItem) encItem := by
    let encR := encPair encIn encItem
    have hx := ComputableInPolyTime.binary_add'
      (by fun_prop : ComputableInPolyTime
        (fun r : (ShiftCfg × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => r.2.1.1) encR encNat)
      (by fun_prop : ComputableInPolyTime
        (fun r : (ShiftCfg × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => r.1.2.1) encR encNat)
    have hy := ComputableInPolyTime.binary_add'
      (by fun_prop : ComputableInPolyTime
        (fun r : (ShiftCfg × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => r.2.1.2) encR encNat)
      (by fun_prop : ComputableInPolyTime
        (fun r : (ShiftCfg × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => r.1.2.2) encR encNat)
    have hrest : ComputableInPolyTime
        (fun r : (ShiftCfg × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => r.2.2)
        encR (encPair encNat encNat) := by fun_prop
    exact (hx.prod hy).prod hrest
  have hshifted := ComputableInPolyTime.mapWithInput (f := shiftIt) hbase hshift_body
  have hdp := (computableInPolyTime_runShiftDP K rSide).comp (hpar.prod (hdep.prod hshifted))
  exact computableInPolyTime_congr ((computableInPolyTime_extractRootSol K).comp hdp) fun _ => rfl

private theorem computableInPolyTime_mkBaseItems (M_eps : ℕ) :
    ComputableInPolyTime
      (fun x : RatCVRPInput => (List.range x.2.length).map (mkBaseItem M_eps x))
      encCVRPInput (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) := by
  let encItem := encPair (encPair encNat encNat) (encPair encNat encNat)
  let encQ := encPair encCVRPInput encUnary
  have hnU : ComputableInPolyTime (fun x : RatCVRPInput => x.2.length) encCVRPInput encUnary :=
    (ComputableInPolyTime.length encTerminal).comp
      (ComputableInPolyTime.snd encRatPoint (encList encTerminal))
  have hnB : ComputableInPolyTime (fun x : RatCVRPInput => x.2.length) encCVRPInput encNat :=
    ComputableInPolyTime.unary_to_binary.comp hnU
  have hrngN : ComputableInPolyTime (fun x : RatCVRPInput => List.range x.2.length)
      encCVRPInput (encList encUnary) := ComputableInPolyTime.range.comp hnU
  have hX : ComputableInPolyTime (fun q : RatCVRPInput × ℕ => q.1) encQ encCVRPInput :=
    ComputableInPolyTime.fst encCVRPInput encUnary
  have hiU : ComputableInPolyTime (fun q : RatCVRPInput × ℕ => q.2) encQ encUnary :=
    ComputableInPolyTime.snd encCVRPInput encUnary
  have hiB : ComputableInPolyTime (fun q : RatCVRPInput × ℕ => q.2) encQ encNat :=
    ComputableInPolyTime.unary_to_binary.comp hiU
  have hterms : ComputableInPolyTime (fun q : RatCVRPInput × ℕ => q.1.2)
      encQ (encList encTerminal) :=
    (ComputableInPolyTime.snd encRatPoint (encList encTerminal)).comp hX
  have hti : ComputableInPolyTime (fun q : RatCVRPInput × ℕ => q.1.2.getD q.2 ((0, 0), 0))
      encQ encTerminal :=
    ComputableInPolyTime.listGetD_binary (encA := encTerminal) (encL := encList encTerminal)
      ((0, 0), (0 : ℚ)) hterms hiB
  have hpt := (computableInPolyTime_snapPoint M_eps).comp
    (hX.prod ((ComputableInPolyTime.fst encRatPoint encRat).comp hti))
  have hdem := computableInPolyTime_snapDemand.comp
    ((hnB.comp hX).prod ((ComputableInPolyTime.snd encRatPoint encRat).comp hti))
  have hbody : ComputableInPolyTime
      (fun q : RatCVRPInput × ℕ => mkBaseItem M_eps q.1 q.2) encQ encItem :=
    computableInPolyTime_congr (hpt.prod (hiB.prod hdem)) fun _ => rfl
  exact ComputableInPolyTime.mapWithInput (f := mkBaseItem M_eps) hrngN hbody

private theorem computableInPolyTime_mkShiftNums (K M_eps r0 c_m c_prec : ℕ) :
    ComputableInPolyTime (mkShiftNums K M_eps r0 c_m c_prec)
      encUnary (encPair (encPair encNat encUnary) (encPair encUnary encUnary)) := by
  have hhU : ComputableInPolyTime (fun n : ℕ => gridLogL M_eps n) encUnary encUnary :=
    computableInPolyTime_gridLogL M_eps
  have hLU : ComputableInPolyTime (fun n : ℕ => gridL M_eps n) encUnary encUnary :=
    computableInPolyTime_gridL_unary M_eps
  have hLB : ComputableInPolyTime (fun n : ℕ => gridL M_eps n) encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp hLU
  have hcmh : ComputableInPolyTime (fun n : ℕ => c_m * (gridLogL M_eps n + 1)) encUnary encNat :=
    ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.const (encIn := encUnary) (encOut := encNat) c_m)
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.unary_to_binary.comp hhU)
        (ComputableInPolyTime.const (encIn := encUnary) (encOut := encNat) 1))
  have hkmU : ComputableInPolyTime (fun n : ℕ => (c_m * (gridLogL M_eps n + 1)).size)
      encUnary encUnary := ComputableInPolyTime.binary_size.comp hcmh
  have hm0U : ComputableInPolyTime (fun n : ℕ => 2 ^ (c_m * (gridLogL M_eps n + 1)).size)
      encUnary encUnary := by
    have hm0B : ComputableInPolyTime (fun n : ℕ => 2 ^ (c_m * (gridLogL M_eps n + 1)).size)
        encUnary encNat :=
      computableInPolyTime_congr (ComputableInPolyTime.binary_two_pow.comp hkmU) fun _ => rfl
    have hbdU : ComputableInPolyTime
        (fun n : ℕ => 2 * (c_m * (gridLogL M_eps n + 1) + 1)) encUnary encUnary :=
      ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.const (encIn := encUnary) (encOut := encUnary) 2)
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul'
            (ComputableInPolyTime.const (encIn := encUnary) (encOut := encUnary) c_m)
            (ComputableInPolyTime.unary_add' hhU
              (ComputableInPolyTime.const (encIn := encUnary) (encOut := encUnary) 1)))
          (ComputableInPolyTime.const (encIn := encUnary) (encOut := encUnary) 1))
    exact computableInPolyTime_nat_to_unary_of_le hm0B hbdU
      fun _ => two_pow_size_le_two_mul_succ _
  have hmaxDU : ComputableInPolyTime (fun n : ℕ => 2 * n) encUnary encUnary :=
    computableInPolyTime_congr
      (ComputableInPolyTime.unary_add' ComputableInPolyTime.id' ComputableInPolyTime.id')
      fun n => by omega
  have hprecB : ComputableInPolyTime
      (fun n : ℕ =>
        c_prec * (K * 4 * gridL M_eps n * gridL M_eps n * (2 * (r0 + 4) + 1) + 1))
      encUnary encNat :=
    ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.const (encIn := encUnary) (encOut := encNat) c_prec)
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul'
          (ComputableInPolyTime.binary_mul'
            (ComputableInPolyTime.binary_mul'
              (ComputableInPolyTime.const (encIn := encUnary) (encOut := encNat) (K * 4)) hLB)
            hLB)
          (ComputableInPolyTime.const (encIn := encUnary) (encOut := encNat) (2 * (r0 + 4) + 1)))
        (ComputableInPolyTime.const (encIn := encUnary) (encOut := encNat) 1))
  exact computableInPolyTime_congr ((hprecB.prod hLU).prod (hm0U.prod hmaxDU)) fun _ => rfl

private theorem computableInPolyTime_mkShiftCfg (K M_eps r0 c_m c_prec : ℕ) :
    ComputableInPolyTime (mkShiftCfg K M_eps r0 c_m c_prec)
      encCVRPInput
      (encPair (encPair (encPair encNat encUnary) (encPair encUnary encUnary))
        (encPair (encPair encNat encNat)
          (encList (encPair (encPair encNat encNat) (encPair encNat encNat))))) := by
  have hnU : ComputableInPolyTime (fun x : RatCVRPInput => x.2.length) encCVRPInput encUnary :=
    computableInPolyTime_congr
      ((ComputableInPolyTime.length encTerminal).comp
        (ComputableInPolyTime.snd encRatPoint (encList encTerminal)))
      fun _ => rfl
  have hnums := (computableInPolyTime_mkShiftNums K M_eps r0 c_m c_prec).comp hnU
  have hdepPt : ComputableInPolyTime (fun x : RatCVRPInput => snapPoint M_eps x x.1)
      encCVRPInput (encPair encNat encNat) :=
    computableInPolyTime_congr
      ((computableInPolyTime_snapPoint M_eps).comp
        ((ComputableInPolyTime.id' (encIn := encCVRPInput)).prod
          (ComputableInPolyTime.fst encRatPoint (encList encTerminal))))
      fun _ => rfl
  have hbase := computableInPolyTime_mkBaseItems M_eps
  exact computableInPolyTime_congr (hnums.prod (hdepPt.prod hbase)) fun _ => rfl

private theorem computableInPolyTime_mkAllShifts :
    ComputableInPolyTime mkAllShifts encUnary (encList (encPair encNat encNat)) := by
  have hrngL_bin : ComputableInPolyTime
      (fun L : ℕ => List.range L) encUnary (encList encNat) :=
    computableInPolyTime_congr
      ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
        ComputableInPolyTime.range)
      fun _ => by simp
  have hrow : ComputableInPolyTime
      (fun q : ℕ × ℕ => mkShiftPairs q.1 q.2)
      (encPair encUnary encNat) (encList (encPair encNat encNat)) := by
    let encQ := encPair encUnary encNat
    have hr := hrngL_bin.comp (ComputableInPolyTime.fst encUnary encNat)
    have hpair : ComputableInPolyTime
        (fun r : (ℕ × ℕ) × ℕ => (r.1.2, r.2))
        (encPair encQ encNat) (encPair encNat encNat) := by fun_prop
    exact ComputableInPolyTime.mapWithInput (f := fun (q : ℕ × ℕ) (b : ℕ) => (q.2, b)) hr hpair
  exact computableInPolyTime_congr
    (ComputableInPolyTime.flatMapWithInput (f := mkShiftPairs) hrngL_bin hrow) fun _ => rfl

private theorem computableInPolyTime_pickMinCand :
    ComputableInPolyTime
      (fun q : RatCVRPInput × List (ℕ × CVRPSolution) => pickMinCand q.1.2.length q.2)
      (encPair encCVRPInput (encList (encPair encNat encCVRPSolution))) encCVRPSolution := by
  let encCand := encPair encNat encCVRPSolution
  let encQ := encPair encCVRPInput (encList encCand)
  have hnU : ComputableInPolyTime (fun x : RatCVRPInput => x.2.length) encCVRPInput encUnary :=
    (ComputableInPolyTime.length encTerminal).comp
      (ComputableInPolyTime.snd encRatPoint (encList encTerminal))
  have hrngN : ComputableInPolyTime (fun x : RatCVRPInput => List.range x.2.length)
      encCVRPInput (encList encUnary) := ComputableInPolyTime.range.comp hnU
  have hsingSol : ComputableInPolyTime (fun x : RatCVRPInput => singletonSol x.2.length)
      encCVRPInput encCVRPSolution := by
    have hr := (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp hrngN
    have hwrap : ComputableInPolyTime (fun i : ℕ => [i]) encNat (encList encNat) :=
      ComputableInPolyTime.cons' ComputableInPolyTime.id' (ComputableInPolyTime.const [])
    exact computableInPolyTime_congr ((ComputableInPolyTime.map hwrap).comp hr) fun x => by
      simp [singletonSol_eq]
  have hhd := (ComputableInPolyTime.head? encCand).comp
    (ComputableInPolyTime.snd encCVRPInput (encList encCand))
  have htl := (ComputableInPolyTime.listTail encCand).comp
    (ComputableInPolyTime.snd encCVRPInput (encList encCand))
  let encQH := encPair encQ encCand
  have hbest := computableInPolyTime_argminBy
    (score := fun (_ : (RatCVRPInput × List (ℕ × CVRPSolution)) × (ℕ × CVRPSolution))
      (e : ℕ × CVRPSolution) => e.1)
    (lt := fun a b => decide (a < b))
    (htl.comp (ComputableInPolyTime.fst encQ encCand))
    (ComputableInPolyTime.snd encQ encCand)
    ((ComputableInPolyTime.fst encNat encCVRPSolution).comp
      (ComputableInPolyTime.snd encQH encCand))
    ComputableInPolyTime.binary_lt
  have hbody : ComputableInPolyTime
      (fun r : (RatCVRPInput × List (ℕ × CVRPSolution)) × (ℕ × CVRPSolution) =>
        (argminBy Prod.fst (fun a b => decide (a < b)) r.2 r.1.2.tail).2)
      encQH encCVRPSolution :=
    (ComputableInPolyTime.snd encNat encCVRPSolution).comp hbest
  exact computableInPolyTime_congr
    (ComputableInPolyTime.optionElimWithInput
      (body := fun (q : RatCVRPInput × List (ℕ × CVRPSolution)) (hd : ℕ × CVRPSolution) =>
        (argminBy Prod.fst (fun a b => decide (a < b)) hd q.2.tail).2)
      hhd
      (hsingSol.comp (ComputableInPolyTime.fst encCVRPInput (encList encCand)))
      hbody)
    fun q => by
      rcases q with ⟨x, l⟩
      cases l <;> rfl

private theorem computableInPolyTime_aroraMainBranch (K M_eps r0 c_m c_prec : ℕ) :
    ComputableInPolyTime (aroraMainBranch K M_eps r0 c_m c_prec)
      encCVRPInput encCVRPSolution := by
  let encCand := encPair encNat encCVRPSolution
  have hnU : ComputableInPolyTime (fun x : RatCVRPInput => x.2.length) encCVRPInput encUnary :=
    (ComputableInPolyTime.length encTerminal).comp
      (ComputableInPolyTime.snd encRatPoint (encList encTerminal))
  have hLU : ComputableInPolyTime (fun x : RatCVRPInput => gridL M_eps x.2.length)
      encCVRPInput encUnary := (computableInPolyTime_gridL_unary M_eps).comp hnU
  have hcfg := computableInPolyTime_mkShiftCfg K M_eps r0 c_m c_prec
  have hshifts := computableInPolyTime_mkAllShifts.comp hLU
  have heval_body := (computableInPolyTime_evalAroraShift K (r0 + 4)).comp
    ((hcfg.comp (ComputableInPolyTime.fst encCVRPInput (encPair encNat encNat))).prod
      (ComputableInPolyTime.snd encCVRPInput (encPair encNat encNat)))
  have heval_list := ComputableInPolyTime.mapWithInput
    (f := fun (x : RatCVRPInput) (sh : ℕ × ℕ) =>
      evalAroraShift K (r0 + 4) (mkShiftCfg K M_eps r0 c_m c_prec x) sh)
    hshifts heval_body
  have hoptSing : ComputableInPolyTime
      (optToSingleton (α := ℕ × CVRPSolution))
      (encOption encCand) (encList encCand) :=
    computableInPolyTime_congr
      (ComputableInPolyTime.optionElimWithInput
        (body := fun (_ : Option (ℕ × CVRPSolution)) (p : ℕ × CVRPSolution) => [p])
        ComputableInPolyTime.id'
        (ComputableInPolyTime.const [])
        (ComputableInPolyTime.cons' (ComputableInPolyTime.snd (encOption encCand) encCand)
          (ComputableInPolyTime.const [])))
      fun o => by cases o <;> rfl
  have hcands := ComputableInPolyTime.flatMapWithInput
    (f := fun (_ : RatCVRPInput) (o : Option (ℕ × CVRPSolution)) => optToSingleton o)
    heval_list (hoptSing.comp (ComputableInPolyTime.snd encCVRPInput (encOption encCand)))
  exact computableInPolyTime_congr
    (computableInPolyTime_pickMinCand.comp (ComputableInPolyTime.id'.prod hcands))
    fun _ => rfl

theorem computableInPolyTime_algAroraAsano (K M_eps r0 c_m c_prec : ℕ) :
    ComputableInPolyTime (algAroraAsano K M_eps r0 c_m c_prec)
      encCVRPInput encCVRPSolution := by
  have hnU : ComputableInPolyTime (fun x : RatCVRPInput => x.2.length) encCVRPInput encUnary :=
    (ComputableInPolyTime.length encTerminal).comp
      (ComputableInPolyTime.snd encRatPoint (encList encTerminal))
  have hnB : ComputableInPolyTime (fun x : RatCVRPInput => x.2.length) encCVRPInput encNat :=
    ComputableInPolyTime.unary_to_binary.comp hnU
  have hrngN : ComputableInPolyTime (fun x : RatCVRPInput => List.range x.2.length)
      encCVRPInput (encList encUnary) := ComputableInPolyTime.range.comp hnU
  have hsingSol : ComputableInPolyTime (fun x : RatCVRPInput => singletonSol x.2.length)
      encCVRPInput encCVRPSolution := by
    have hr := (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp hrngN
    have hwrap : ComputableInPolyTime (fun i : ℕ => [i]) encNat (encList encNat) :=
      ComputableInPolyTime.cons' ComputableInPolyTime.id' (ComputableInPolyTime.const [])
    exact computableInPolyTime_congr ((ComputableInPolyTime.map hwrap).comp hr) fun x => by
      simp [singletonSol_eq]
  have hrangeSol : ComputableInPolyTime (fun x : RatCVRPInput => [List.range x.2.length])
      encCVRPInput encCVRPSolution := by
    have hr := (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp hrngN
    exact computableInPolyTime_congr
      (ComputableInPolyTime.cons' hr (ComputableInPolyTime.const [])) fun _ => by simp
  have hzeroB : ComputableInPolyTime (fun x : RatCVRPInput => decide (ratBoxSpan x = 0))
      encCVRPInput encBool :=
    ComputableInPolyTime.decide_eq' computableInPolyTime_ratBoxSpan
      (ComputableInPolyTime.const (0 : ℚ))
  have hn0 : ComputableInPolyTime (fun x : RatCVRPInput => decide (x.2.length = 0))
      encCVRPInput encBool :=
    ComputableInPolyTime.decide_eq' hnB (ComputableInPolyTime.const 0)
  have hspanZero : ComputableInPolyTime
      (fun x : RatCVRPInput => if K = 1 then [List.range x.2.length] else singletonSol x.2.length)
      encCVRPInput encCVRPSolution := by
    by_cases hK1 : K = 1
    · exact computableInPolyTime_congr hrangeSol fun x => by simp [hK1]
    · exact computableInPolyTime_congr hsingSol fun x => by simp [hK1]
  exact computableInPolyTime_congr
    (hn0.ite (ComputableInPolyTime.const [])
      (hzeroB.ite hspanZero (computableInPolyTime_aroraMainBranch K M_eps r0 c_m c_prec)))
    fun x => by
      unfold algAroraAsano
      by_cases h1 : x.2.length = 0
      · simp [h1]
      · by_cases h2 : ratBoxSpan x = 0 <;> simp [h1, h2]

private theorem arora_round_bd_arith {δ : ℝ} (hδ0 : 0 < δ) {c_prec E B m0 : ℕ}
    (hcp : 6 / δ ≤ (c_prec : ℝ)) (hEB : E ≤ B) (hB_pos : 0 < B) (hm0 : 0 < m0) :
    (E : ℝ) / (((c_prec * B : ℕ) : ℝ) * (2 * (m0 : ℝ))) ≤ δ / 6 := by
  have hcp_pos : (0 : ℝ) < (c_prec : ℝ) := lt_of_lt_of_le (by positivity) hcp
  have hBR_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
  have hm0R_pos : (0 : ℝ) < (m0 : ℝ) := by exact_mod_cast hm0
  have hprec_eq : ((c_prec * B : ℕ) : ℝ) = (c_prec : ℝ) * (B : ℝ) := Nat.cast_mul _ _
  rw [hprec_eq]
  have hden_pos : (0 : ℝ) < (c_prec : ℝ) * (B : ℝ) * (2 * (m0 : ℝ)) := by positivity
  rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 6)]
  rw [div_le_iff₀ hδ0] at hcp
  have hER : (E : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr hEB
  have hm1 : (1 : ℝ) ≤ 2 * (m0 : ℝ) := by
    have : (1 : ℝ) ≤ (m0 : ℝ) := by exact_mod_cast hm0
    linarith
  calc (E : ℝ) * 6
      ≤ (B : ℝ) * 6 := mul_le_mul_of_nonneg_right hER (by norm_num)
    _ ≤ (B : ℝ) * ((c_prec : ℝ) * δ) := mul_le_mul_of_nonneg_left hcp hBR_pos.le
    _ = δ * ((c_prec : ℝ) * (B : ℝ)) * 1 := by ring
    _ ≤ δ * ((c_prec : ℝ) * (B : ℝ)) * (2 * (m0 : ℝ)) :=
        mul_le_mul_of_nonneg_left hm1 (by positivity)
    _ = δ * ((c_prec : ℝ) * (B : ℝ) * (2 * (m0 : ℝ))) := by ring

private theorem arora_combine_grid_arith {prec m0 : ℕ} (hprec : 0 < prec) (hm0 : 0 < m0)
    {δ G_best G_opt W_sum E_sum bestN natN0 : ℝ}
    (hcostS : (prec : ℝ) * (2 * (m0 : ℝ) * G_best) ≤ bestN)
    (hbest_le : bestN ≤ natN0)
    (hnat0 : natN0 ≤ (prec : ℝ) * W_sum + E_sum)
    (hws_bd : W_sum ≤ 2 * (m0 : ℝ) * ((1 + δ / 4) * G_opt))
    (hround : E_sum / ((prec : ℝ) * (2 * (m0 : ℝ))) ≤ δ / 6) :
    G_best ≤ (1 + δ / 4) * G_opt + δ / 6 := by
  have hprecR : (0 : ℝ) < (prec : ℝ) := by exact_mod_cast hprec
  have hm0R : (0 : ℝ) < (m0 : ℝ) := by exact_mod_cast hm0
  have hden : (0 : ℝ) < (prec : ℝ) * (2 * (m0 : ℝ)) := by positivity
  have hcomb : (prec : ℝ) * (2 * (m0 : ℝ)) * G_best ≤
      (prec : ℝ) * (2 * (m0 : ℝ)) * ((1 + δ / 4) * G_opt) + E_sum := by
    have h1 : (prec : ℝ) * W_sum ≤ (prec : ℝ) * (2 * (m0 : ℝ) * ((1 + δ / 4) * G_opt)) :=
      mul_le_mul_of_nonneg_left hws_bd hprecR.le
    have h2 : (prec : ℝ) * (2 * (m0 : ℝ)) * G_best ≤ bestN := by rw [mul_assoc]; exact hcostS
    have h3 : (prec : ℝ) * (2 * (m0 : ℝ) * ((1 + δ / 4) * G_opt)) =
        (prec : ℝ) * (2 * (m0 : ℝ)) * ((1 + δ / 4) * G_opt) := by ring
    linarith
  have hdiv := (div_le_div_iff_of_pos_right hden).mpr hcomb
  rw [mul_div_cancel_left₀ _ hden.ne', add_div, mul_div_cancel_left₀ _ hden.ne'] at hdiv
  linarith

private theorem arora_finish_approx {ε δ M_epsR B cellSize optVal costS G_best G_opt : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδε : δ ≤ ε) (hM_pos : 0 < M_epsR) (hM_ge : 48 / δ ≤ M_epsR)
    (hB_pos : 0 < B) (hB_le : B ≤ optVal) (hcs_pos : 0 < cellSize) (hcs_le : cellSize ≤ optVal)
    (hopt_nn : 0 ≤ optVal)
    (hgrid : G_best ≤ (1 + δ / 4) * G_opt + δ / 6)
    (hsnap_S : |costS - cellSize * G_best| ≤ (8 / M_epsR) * B)
    (hsnap_OPT : |optVal - cellSize * G_opt| ≤ (8 / M_epsR) * B) :
    costS ≤ (1 + ε) * optVal := by
  have hsnap_fac : 8 / M_epsR ≤ δ / 6 := by
    rw [div_le_div_iff₀ hM_pos (by norm_num : (0 : ℝ) < 6)]
    rw [div_le_iff₀ hδ0] at hM_ge
    linarith
  have h2 : (8 / M_epsR) * B ≤ (δ / 6) * optVal :=
    mul_le_mul hsnap_fac hB_le hB_pos.le (by positivity)
  have hsnap_S' : costS ≤ cellSize * G_best + (δ / 6) * optVal := by
    linarith [(abs_le.mp hsnap_S).2]
  have hsnap_OPT' : cellSize * G_opt ≤ (1 + δ / 6) * optVal := by
    linarith [(abs_le.mp hsnap_OPT).1]
  have hcs_grid : cellSize * G_best ≤ (1 + δ / 4) * (cellSize * G_opt) + (δ / 6) * optVal := by
    have h1 := mul_le_mul_of_nonneg_left hgrid hcs_pos.le
    have h3 : cellSize * (δ / 6) ≤ (δ / 6) * optVal := by
      have := mul_le_mul_of_nonneg_right hcs_le (show (0 : ℝ) ≤ δ / 6 by positivity)
      linarith
    linarith
  have hδ_sq : δ ^ 2 ≤ δ := by nlinarith
  have hprod : (1 + δ / 4) * (1 + δ / 6) + δ / 3 ≤ 1 + ε := by nlinarith
  calc costS
      ≤ cellSize * G_best + (δ / 6) * optVal := hsnap_S'
    _ ≤ (1 + δ / 4) * (cellSize * G_opt) + (δ / 3) * optVal := by linarith
    _ ≤ (1 + δ / 4) * ((1 + δ / 6) * optVal) + (δ / 3) * optVal := by
        have := mul_le_mul_of_nonneg_left hsnap_OPT' (show (0 : ℝ) ≤ 1 + δ / 4 by positivity)
        linarith
    _ = ((1 + δ / 4) * (1 + δ / 6) + δ / 3) * optVal := by ring
    _ ≤ (1 + ε) * optVal := mul_le_mul_of_nonneg_right hprod hopt_nn

private theorem arora_patch_fac_le {δ : ℝ} (hδ0 : 0 < δ) {r0 c_m h m0 : ℕ}
    (hr1 : 96 / δ ≤ ((r0 - 1 : ℕ) : ℝ)) (hcm_ge : 12 / δ ≤ (c_m : ℝ))
    (hm0_pos : 0 < m0) (hgt : c_m * (h + 1) < m0) :
    1 + Real.sqrt 2 * (8 / ((r0 - 1 : ℕ) : ℝ) + ((h + 1 : ℕ) : ℝ) / (m0 : ℝ)) ≤ 1 + δ / 4 := by
  have hm0R_pos : (0 : ℝ) < (m0 : ℝ) := by exact_mod_cast hm0_pos
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hr0_bd : Real.sqrt 2 * (8 / ((r0 - 1 : ℕ) : ℝ)) ≤ δ / 8 := by
    have hr1_pos : (0 : ℝ) < ((r0 - 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) < 96 / δ := by positivity
      linarith
    have hdiv : 8 / ((r0 - 1 : ℕ) : ℝ) ≤ δ / 12 := by
      rw [div_le_div_iff₀ hr1_pos (by norm_num : (0 : ℝ) < 12)]
      rw [div_le_iff₀ hδ0] at hr1
      linarith
    have h2 : Real.sqrt 2 * (8 / ((r0 - 1 : ℕ) : ℝ)) ≤ (3 / 2) * (δ / 12) :=
      mul_le_mul hsqrt2 hdiv (by positivity) (by norm_num)
    linarith
  have hm0_bd : Real.sqrt 2 * (((h + 1 : ℕ) : ℝ) / (m0 : ℝ)) ≤ δ / 8 := by
    have hgtR : (c_m : ℝ) * ((h + 1 : ℕ) : ℝ) ≤ (m0 : ℝ) := by exact_mod_cast hgt.le
    have hdiv : ((h + 1 : ℕ) : ℝ) / (m0 : ℝ) ≤ δ / 12 := by
      rw [div_le_div_iff₀ hm0R_pos (by norm_num : (0 : ℝ) < 12)]
      rw [div_le_iff₀ hδ0] at hcm_ge
      have hh1_nn : (0 : ℝ) ≤ ((h + 1 : ℕ) : ℝ) := by positivity
      nlinarith
    have h2 : Real.sqrt 2 * (((h + 1 : ℕ) : ℝ) / (m0 : ℝ)) ≤ (3 / 2) * (δ / 12) :=
      mul_le_mul hsqrt2 hdiv (by positivity) (by norm_num)
    linarith
  have := mul_add (Real.sqrt 2) (8 / ((r0 - 1 : ℕ) : ℝ)) (((h + 1 : ℕ) : ℝ) / (m0 : ℝ))
  linarith

/-! ### Approximation Analysis (`lem_arora_modified` & `euclidean_tsp_ptas`) -/

private theorem arora_asano_main_case {K M_eps r0 c_m c_prec : ℕ}
    {ε δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδε : δ ≤ ε)
    (hM_ge1 : 1 ≤ M_eps) (hM_ge : 48 / δ ≤ (M_eps : ℝ))
    (hr0_ge3 : 3 ≤ r0) (hr1_ge : 96 / δ ≤ ((r0 - 1 : ℕ) : ℝ))
    (hcm_ge : 12 / δ ≤ (c_m : ℝ)) (hcp_ge1 : 1 ≤ c_prec) (hcp_ge : 6 / δ ≤ (c_prec : ℝ))
    (x : RatCVRPInput) (hx : x.ValidNonneg)
    (hn_pos : 0 < x.2.length) (hB_pos : 0 < ratBoxSpan x)
    (hmult : 0 < x.2.length →
      ∀ p ∈ x.2, ∃ m : ℕ, p.2 = (m : ℚ) / ((2 * x.2.length : ℕ) : ℚ))
    {OPT : CVRPSolution} (hOPT : IsOptimal (x.toInstance hx) OPT) (hOPT_len : OPT.length ≤ K) :
    Feasible (x.toInstance hx) (algAroraAsano K M_eps r0 c_m c_prec x) ∧
      (K = 1 → (algAroraAsano K M_eps r0 c_m c_prec x).length ≤ 1) ∧
      solCost (x.toInstance hx) (algAroraAsano K M_eps r0 c_m c_prec x) ≤
        (1 + ε) * opt (x.toInstance hx) := by
  set I := x.toInstance hx
  set n := x.2.length
  have hn0 : n ≠ 0 := hn_pos.ne'
  have hB0 : ratBoxSpan x ≠ 0 := hB_pos.ne'
  have hBR_pos : (0 : ℝ) < (ratBoxSpan x : ℝ) := by exact_mod_cast hB_pos
  have hM_pos : (0 : ℝ) < (M_eps : ℝ) := by exact_mod_cast hM_ge1
  set h := gridLogL M_eps n
  set L := gridL M_eps n
  have hL_eq : L = 2 ^ h := rfl
  obtain ⟨hL_gt, _, hh_ge2⟩ := gridL_spec M_eps n
  set k_m := (c_m * (h + 1)).size
  set m0 := 2 ^ k_m
  set rSide := r0 + 4
  set prec := c_prec * (K * 4 * L * L * (2 * rSide + 1) + 1)
  have hprec_pos : 0 < prec := Nat.mul_pos hcp_ge1 (Nat.succ_pos _)
  have hm0_pos : 0 < m0 := Nat.one_le_two_pow
  set maxDem := 2 * n
  set depPt := snapPoint M_eps x x.1
  let termPt : ℕ → ℕ × ℕ := fun i => snapPoint M_eps x (x.2.getD i ((0, 0), 0)).1
  let demMap : ℕ → ℕ := fun i => snapDemand n (x.2.getD i ((0, 0), 0)).2
  -- Demand discretization exactness: `demMap i = 2*n * I.demandNat i` for `i < n`.
  have hdem_exact : ∀ i < n, ((demMap i : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) = I.demandNat i := by
    intro i hi
    have hti : x.2.getD i ((0, 0), 0) = x.2[i]'hi := getD_of_lt _ _ hi
    obtain ⟨m, hm⟩ := hmult hn_pos (x.2[i]'hi) (List.getElem_mem hi)
    have h2n_pos : 0 < 2 * n := by omega
    have h2nQ : ((2 * n : ℕ) : ℚ) ≠ 0 := by exact_mod_cast h2n_pos.ne'
    have hdm : demMap i = m := by
      dsimp only [demMap]; rw [hti, hm]
      rw [snapDemand_eq]
      rw [div_mul_cancel₀ _ h2nQ, ratFloorNat_natCast]
    rw [hdm, I.demandNat_of_lt hi]
    change ((m : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) = ((x.2[i]'hi).2 : ℝ)
    rw [hm]; dsimp only [maxDem]; push_cast; rfl
  have htourDem_iff : ∀ t : List ℕ, (∀ i ∈ t, i < n) →
      ((t.map demMap).sum ≤ maxDem ↔ tourDemand I t ≤ 1) := by
    intro t ht
    have h2nR : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
    have hsum_eq : (((t.map demMap).sum : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) = tourDemand I t := by
      have hsum_div : ∀ (l : List ℝ) (c : ℝ), l.sum / c = (l.map fun r => r / c).sum := by
        intro l c; induction l with | nil => simp | cons a as ih => simp [add_div, ih]
      rw [tourDemand_eq, Nat.cast_list_sum, hsum_div, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun i hi => ?_
      simp only [Function.comp_apply]
      exact hdem_exact i (ht i hi)
    rw [← hsum_eq, div_le_one h2nR]
    exact_mod_cast Iff.rfl
  -- Snapped point bounds `< 2 ^ h`
  have hdep_lt : depPt.1 < 2 ^ h ∧ depPt.2 < 2 ^ h := by
    obtain ⟨h1, h2⟩ := snapPoint_le M_eps x x.1
    change depPt.1 ≤ M_eps * n at h1
    change depPt.2 ≤ M_eps * n at h2
    have hL_gt' : M_eps * n + 2 < 2 ^ h := hL_gt
    exact ⟨by omega, by omega⟩
  have hterm_lt : ∀ i, (termPt i).1 < 2 ^ h ∧ (termPt i).2 < 2 ^ h := fun i => by
    obtain ⟨h1, h2⟩ := snapPoint_le M_eps x (x.2.getD i ((0, 0), 0)).1
    change (termPt i).1 ≤ M_eps * n at h1
    change (termPt i).2 ≤ M_eps * n at h2
    have hL_gt' : M_eps * n + 2 < 2 ^ h := hL_gt
    exact ⟨by omega, by omega⟩
  have hOPT_dem : ∀ t ∈ OPT, (t.map demMap).sum ≤ maxDem := fun t ht =>
    (htourDem_iff t (fun i hi => hOPT.1.mem_lt ht hi)).mpr (hOPT.1.cap t ht)
  -- Apply `exists_good_shift_treeWitnesses` to `OPT`.
  obtain ⟨a0, b0, ws, ha0, hb0, hws_len, hws_spec, hws_cost⟩ :=
    exists_good_shift_treeWitnesses (h := h) (k_m := k_m) (r0 := r0) (maxDem := maxDem)
      hr0_ge3 depPt hdep_lt termPt demMap OPT (fun _ _ j _ => hterm_lt j) hOPT_dem
  -- Build shifted items and apply `extractRootSol_complete` at `(a0, b0)`.
  set baseItems := (List.range n).map (mkBaseItem M_eps x)
  let cfg : ShiftCfg := (((prec, L), (m0, maxDem)), (depPt, baseItems))
  let shifts : List (ℕ × ℕ) :=
    (List.range L).flatMap fun a => (List.range L).map fun b => (a, b)
  let cands : List (ℕ × CVRPSolution) :=
    (shifts.map (evalAroraShift K rSide cfg)).flatMap optToSingleton
  have hbase_idx : baseItems.map (fun it => it.2.1) = List.range n := by
    simp only [baseItems, List.map_map]
    refine List.ext_getElem (by simp) fun i h1 h2 => by simp [mkBaseItem]
  have hshift_spec : ∀ a b : ℕ, a < 2 ^ h → b < 2 ^ h →
      let shItems := baseItems.map fun it => ((it.1.1 + a, it.1.2 + b), it.2)
      (∀ it ∈ shItems, it.1 = ((termPt it.2.1).1 + a, (termPt it.2.1).2 + b)) ∧
      (∀ it ∈ shItems, it.1.1 < 2 * 2 ^ h ∧ it.1.2 < 2 * 2 ^ h) ∧
      (∀ it ∈ shItems, it.2.2 = demMap it.2.1) ∧
      shItems.map (fun it => it.2.1) = List.range n := by
    intro a b ha hb shItems
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro it hit
      obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hit
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb0
      rfl
    · intro it hit
      obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hit
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb0
      have := hterm_lt i; dsimp [mkBaseItem, termPt] at this ⊢; omega
    · intro it hit
      obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hit
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb0
      rfl
    · dsimp only [shItems]; rw [List.map_map]; exact hbase_idx
  -- Completeness at `(a0, b0)`
  obtain ⟨hsh_pt0, hsh_in0, hsh_dem0, hsh_idx0⟩ := hshift_spec a0 b0 ha0 hb0
  let ptMap0 : Option ℕ → ℕ × ℕ :=
    fun o => o.elim (depPt.1 + a0, depPt.2 + b0) (fun j => ((termPt j).1 + a0, (termPt j).2 + b0))
  have hws_cov : ((ws.map Prod.fst).flatten.filterMap id).Perm
      ((baseItems.map fun it => ((it.1.1 + a0, it.1.2 + b0), it.2)).map fun it => it.2.1) := by
    rw [hsh_idx0]
    have hgen : ∀ (k : ℕ) (L1 : List (List (Option ℕ) × ℝ × ℕ)) (L2 : List (List ℕ)),
        L1.length = k → L2.length = k →
        (∀ i (hi1 : i < L1.length) (hi2 : i < L2.length),
          (L1[i]'hi1).1.Perm (none :: (L2[i]'hi2).map some)) →
        ((L1.map Prod.fst).flatten.filterMap id).Perm L2.flatten := by
      intro k; induction k with
      | zero =>
        intro L1 L2 h1 h2 _
        cases L1 with | cons _ _ => simp at h1 | nil =>
        cases L2 with | cons _ _ => simp at h2 | nil => simp
      | succ k ih =>
        intro L1 L2 h1 h2 hp
        cases L1 with | nil => simp at h1 | cons x xs =>
        cases L2 with | nil => simp at h2 | cons t ts =>
        have h0 := hp 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        simp only [List.getElem_cons_zero] at h0
        have hfm0 : (x.1.filterMap id).Perm t := by
          have := h0.filterMap id
          have hms : ((none :: t.map some).filterMap id) = t := by
            clear this h0; induction t with | nil => simp | cons _ _ _ => simp
          rwa [hms] at this
        have hrest := ih xs ts (by simpa using h1) (by simpa using h2) fun i hi1 hi2 => by
          simpa using hp (i + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi2)
        simp only [List.map_cons, List.flatten_cons, List.filterMap_append]
        exact hfm0.append hrest
    exact (hgen OPT.length ws OPT hws_len rfl fun i hi1 hi2 =>
      (hws_spec i (by omega) hi1).1).trans hOPT.1.covers_exact
  have hws_wit : ∀ (i : ℕ) (hi : i < ws.length),
      none ∈ (ws[i]'hi).1 ∧
      ColorTreeWitness m0 rSide maxDem ptMap0 demMap (rootDBox (2 ^ h))
        (((1, true), []), (((ws[i]'hi).1.filterMap id).map demMap).sum)
        (ws[i]'hi).1 (ws[i]'hi).2.1 (ws[i]'hi).2.2 := by
    intro i hi
    obtain ⟨hperm_i, hw_i⟩ := hws_spec i (by omega) hi
    have hnone : none ∈ (ws[i]'hi).1 := hperm_i.mem_iff.mpr List.mem_cons_self
    have hfm_perm : ((ws[i]'hi).1.filterMap id).Perm (OPT[i]'(by omega)) := by
      have := hperm_i.filterMap id
      have hms : ((none :: (OPT[i]'(by omega)).map some).filterMap id) = OPT[i]'(by omega) := by
        clear this hperm_i; induction OPT[i]'(by omega) with | nil => simp | cons _ _ _ => simp
      rwa [hms] at this
    have hdem_eq : (((ws[i]'hi).1.filterMap id).map demMap).sum =
        ((OPT[i]'(by omega)).map demMap).sum := (hfm_perm.map demMap).sum_eq
    rw [hdem_eq]
    exact ⟨hnone, hw_i⟩
  obtain ⟨natCost0, S0, hext0, hnat0_le⟩ := extractRootSol_complete (K := K) (rSide := rSide)
    (prec := prec) (m0 := m0) (maxDem := maxDem) (h := h) hprec_pos (ptMap := ptMap0)
    (demMap := demMap) rfl (by dsimp only [ptMap0, Option.elim]; exact ⟨by omega, by omega⟩)
    (fun it hit => (hsh_pt0 it hit).symm) hsh_in0 hsh_dem0 (by omega) hws_wit hws_cov
  -- `(natCost0, S0)` lies in `cands`.
  have hsh0_mem : (a0, b0) ∈ shifts :=
    List.mem_flatMap.mpr ⟨a0, List.mem_range.mpr ha0,
      List.mem_map.mpr ⟨b0, List.mem_range.mpr hb0, rfl⟩⟩
  have hcand0_mem : (natCost0, S0) ∈ cands := by
    refine List.mem_flatMap.mpr ⟨some (natCost0, S0), ?_, by simp [optToSingleton]⟩
    exact List.mem_map.mpr ⟨(a0, b0), hsh0_mem, hext0⟩
  -- Unpack `algAroraAsano` result on `cands = hd :: tl`.
  have halg_eq : algAroraAsano K M_eps r0 c_m c_prec x = pickMinCand n cands := by
    unfold algAroraAsano aroraMainBranch mkShiftCfg mkShiftNums mkAllShifts mkShiftPairs
    simp only [n, hn0, ↓reduceIte, hB0, cands, shifts, cfg, baseItems, depPt, maxDem, prec, rSide,
      m0, k_m, L, h]
  cases hc : cands with
  | nil => rw [hc] at hcand0_mem; simp at hcand0_mem
  | cons hd tl =>
    rw [halg_eq, hc]
    dsimp only [pickMinCand]
    set best := argminBy Prod.fst (fun a b => decide (a < b)) hd tl
    have hbest_mem : best ∈ cands := by
      rw [hc]
      rcases argminBy_mem (Prod.fst : ℕ × CVRPSolution → ℕ) (fun a b => decide (a < b)) hd tl
        with h1 | h2
      · change best = hd at h1; rw [h1]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem hd h2
    have hbest_le0 : best.1 ≤ natCost0 := by
      have harg := argminBy_le_init_and_mem (Prod.fst : ℕ × CVRPSolution → ℕ) hd tl
      rw [hc] at hcand0_mem
      rcases List.mem_cons.mp hcand0_mem with rfl | htl
      · exact harg.1
      · exact harg.2 _ htl
    -- Soundness of `best`: trace back to its shift `(a*, b*) ∈ shifts`.
    obtain ⟨optV, hopt_mem, hopt_sing⟩ := List.mem_flatMap.mp hbest_mem
    cases optV with
    | none => simp [optToSingleton] at hopt_sing
    | some p =>
      simp only [optToSingleton, List.mem_singleton] at hopt_sing
      subst hopt_sing
      obtain ⟨sh, hsh_mem, hext_best⟩ := List.mem_map.mp hopt_mem
      obtain ⟨aS, haS_r, hsh_b⟩ := List.mem_flatMap.mp hsh_mem
      obtain ⟨bS, hbS_r, rfl⟩ := List.mem_map.mp hsh_b
      have haS : aS < 2 ^ h := List.mem_range.mp haS_r
      have hbS : bS < 2 ^ h := List.mem_range.mp hbS_r
      obtain ⟨hsh_ptS, hsh_inS, hsh_demS, hsh_idxS⟩ := hshift_spec aS bS haS hbS
      obtain ⟨hlenS, hneS, hcovS, hdemS, hcostS⟩ :=
        extractRootSol_sound hprec_pos hsh_ptS hsh_inS hsh_demS hext_best
      rw [hsh_idxS] at hcovS
      have hfeasS : Feasible I best.2 := by
        refine ⟨hneS, hcovS, fun t ht => ?_⟩
        exact (htourDem_iff t (fun i hi =>
          List.mem_range.mp (hcovS.subset (List.mem_flatten.mpr ⟨t, ht, hi⟩)))).mp (hdemS t ht)
      have hlenS' : best.2.length ≤ K := hlenS
      refine ⟨hfeasS, fun hK1 => by omega, ?_⟩
      -- Final approximation arithmetic!
      set cellSize : ℝ := (ratBoxSpan x : ℝ) / ((M_eps * n : ℕ) : ℝ)
      have hcs_pos : 0 < cellSize := by
        have hMn : (0 : ℝ) < ((M_eps * n : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_pos (by omega : 0 < M_eps) hn_pos
        exact div_pos hBR_pos hMn
      have hB_le_opt : (ratBoxSpan x : ℝ) ≤ opt I := ratBoxSpan_le_opt x hx
      have hcs_le_opt : cellSize ≤ opt I := by
        have h1 : (1 : ℝ) ≤ ((M_eps * n : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ M_eps * n by nlinarith)
        calc cellSize = (ratBoxSpan x : ℝ) / ((M_eps * n : ℕ) : ℝ) := rfl
          _ ≤ (ratBoxSpan x : ℝ) / 1 := div_le_div_of_nonneg_left hBR_pos.le one_pos h1
          _ = (ratBoxSpan x : ℝ) := div_one _
          _ ≤ opt I := hB_le_opt
      have hgrid_eq : ∀ S : CVRPSolution, (∀ t ∈ S, ∀ i ∈ t, i < n) →
          (S.map fun t => tourCostPoints (natPtToPlane depPt)
            ((t.map termPt).map natPtToPlane)).sum = gridSolCost M_eps x S := fun S hS => by
        rw [gridSolCost_eq]; congr 1
        refine List.map_congr_left fun t ht => ?_
        rw [gridTourCost_eq, List.map_map]; congr 1
        refine List.map_congr_left fun i hi => ?_
        have hlt : i < n := hS t ht i hi
        simp only [Function.comp_apply, termPt, getD_of_lt _ _ hlt]
      have hcostS_clean : (prec : ℝ) * (2 * (m0 : ℝ) * gridSolCost M_eps x best.2) ≤
          (best.1 : ℝ) := by
        have hc0 : (prec : ℝ) * (2 * (m0 : ℝ) *
            (best.2.map fun t => tourCostPoints (natPtToPlane depPt)
              ((t.map termPt).map natPtToPlane)).sum) ≤ (best.1 : ℝ) := hcostS
        rwa [hgrid_eq best.2 fun t ht i hi => hfeasS.mem_lt ht hi] at hc0
      rw [hgrid_eq OPT fun t ht i hi => hOPT.1.mem_lt ht hi] at hws_cost
      -- 1. Bound edge count `∑ edges ≤ K * 4 * L^2 * (2 * rSide + 1)`.
      have hedges_le : (ws.map fun w => w.2.2).sum ≤ K * 4 * L * L * (2 * rSide + 1) := by
        have hroot_v : (rootDBox (2 ^ h)).Valid := DBox.valid_root h
        have heach : ∀ i (hi : i < ws.length),
            (ws[i]'hi).2.2 ≤ 4 * L * L * (2 * rSide + 1) := fun i hi => by
          have he := (hws_wit i hi).2.edgeCount_le hroot_v
          simp only [rootDBox_eq] at he
          have : 2 * 2 ^ h * (2 * 2 ^ h) * (2 * rSide + 1) = 4 * L * L * (2 * rSide + 1) := by
            rw [hL_eq]; ring
          omega
        have hsum_le : (ws.map fun w => w.2.2).sum ≤ ws.length * (4 * L * L * (2 * rSide + 1)) := by
          have h1 : (ws.map fun w => w.2.2).sum ≤
              (ws.map fun _ => 4 * L * L * (2 * rSide + 1)).sum := by
            refine List.sum_le_sum fun w hw => ?_
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
            exact heach i hi
          simpa [List.sum_replicate, smul_eq_mul] using h1
        calc (ws.map fun w => w.2.2).sum
            ≤ ws.length * (4 * L * L * (2 * rSide + 1)) := hsum_le
          _ ≤ K * (4 * L * L * (2 * rSide + 1)) := Nat.mul_le_mul_right _ (by omega)
          _ = K * 4 * L * L * (2 * rSide + 1) := by ring
      -- 2. Bound `Real.sqrt 2 * (8 / (r0 - 1) + (h + 1) / m0) ≤ δ / 4`.
      have hpatch_fac :
          1 + Real.sqrt 2 * (8 / ((r0 - 1 : ℕ) : ℝ) + ((h + 1 : ℕ) : ℝ) / (m0 : ℝ)) ≤
            1 + δ / 4 :=
        arora_patch_fac_le hδ0 hr1_ge hcm_ge hm0_pos (Nat.lt_size_self (c_m * (h + 1)))
      -- 3 & 4. Combine DP soundness, completeness, and rounding error in grid units.
      have hE_cast : (ws.map fun w => (w.2.2 : ℝ)).sum =
          (((ws.map fun w => w.2.2).sum : ℕ) : ℝ) := by
        rw [Nat.cast_list_sum, List.map_map]; rfl
      have hround_bd : (ws.map fun w => (w.2.2 : ℝ)).sum / ((prec : ℝ) * (2 * (m0 : ℝ))) ≤
          δ / 6 := by
        rw [hE_cast]
        exact arora_round_bd_arith hδ0 hcp_ge (hedges_le.trans (Nat.le_succ _))
          (Nat.succ_pos _) hm0_pos
      have hws_bd : (ws.map fun w => w.2.1).sum ≤
          2 * (m0 : ℝ) * ((1 + δ / 4) * gridSolCost M_eps x OPT) := by
        have h1 := mul_le_mul_of_nonneg_right hpatch_fac (gridSolCost_nonneg M_eps x OPT)
        have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two (Nat.cast_nonneg m0))
        exact hws_cost.trans (by rw [mul_assoc]; exact h2)
      have hgrid_bound : gridSolCost M_eps x best.2 ≤
          (1 + δ / 4) * gridSolCost M_eps x OPT + δ / 6 :=
        arora_combine_grid_arith hprec_pos hm0_pos
          hcostS_clean (Nat.cast_le.mpr hbest_le0) hnat0_le hws_bd hround_bd
      -- 5. Combine grid snapping errors (`≤ δ / 6 * opt I` each side) + `19/24 < 1`.
      have hsnap_S := abs_solCost_sub_gridSolCost_le hM_ge1 x hx hn_pos hB_pos hfeasS
      have hsnap_OPT := abs_solCost_sub_gridSolCost_le hM_ge1 x hx hn_pos hB_pos hOPT.1
      rw [hOPT.2] at hsnap_OPT
      exact arora_finish_approx hδ0 hδ1 hδε hM_pos hM_ge hBR_pos hB_le_opt hcs_pos hcs_le_opt
        (opt_nonneg I) hgrid_bound hsnap_S hsnap_OPT

/-- Exact feasibility and `(1 + ε)`-approximation guarantee of `algAroraAsano` on any instance with
an optimal solution of at most `K` tours and demands integer multiples of `1 / (2n)`. -/
theorem arora_asano_bounded_tours {K : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ alg : RatCVRPInput → CVRPSolution,
      ComputableInPolyTime alg encCVRPInput encCVRPSolution ∧
      ∀ (x : RatCVRPInput) (hx : x.ValidNonneg),
        (0 < x.2.length →
          ∀ p ∈ x.2, ∃ m : ℕ, p.2 = (m : ℚ) / ((2 * x.2.length : ℕ) : ℚ)) →
        (∃ OPT : CVRPSolution, IsOptimal (x.toInstance hx) OPT ∧ OPT.length ≤ K) →
        Feasible (x.toInstance hx) (alg x) ∧
          (K = 1 → (alg x).length ≤ 1) ∧
          solCost (x.toInstance hx) (alg x) ≤ (1 + ε) * opt (x.toInstance hx) := by
  set δ : ℝ := min ε 1
  have hδ0 : 0 < δ := lt_min hε one_pos
  have hδ1 : δ ≤ 1 := min_le_right ε 1
  have hδε : δ ≤ ε := min_le_left ε 1
  let M_eps : ℕ := Nat.ceil (48 / δ) + 1
  let r0 : ℕ := Nat.ceil (96 / δ) + 3
  let c_m : ℕ := Nat.ceil (12 / δ) + 1
  let c_prec : ℕ := Nat.ceil (6 / δ) + 1
  refine ⟨algAroraAsano K M_eps r0 c_m c_prec,
    computableInPolyTime_algAroraAsano K M_eps r0 c_m c_prec, ?_⟩
  intro x hx hmult ⟨OPT, hOPT, hOPT_len⟩
  set I := x.toInstance hx
  set n := x.2.length
  by_cases hn0 : n = 0
  · have halg : algAroraAsano K M_eps r0 c_m c_prec x = [] := by
      unfold algAroraAsano; simp [n, hn0]
    rw [halg]
    have hIn : I.n = 0 := hn0
    refine ⟨⟨(fun _ h => nomatch h), ?_, (fun _ h => nomatch h)⟩, fun _ => by simp, ?_⟩
    · change ([] : List ℕ).Perm (List.range I.n); rw [hIn]; simp
    · rw [solCost_nil]; exact mul_nonneg (by linarith) (opt_nonneg I)
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  by_cases hB0 : ratBoxSpan x = 0
  · have hall_eq : ∀ p ∈ x.1 :: x.2.map Prod.fst, p = x.1 :=
      fun p hp => ratBoxSpan_eq_zero_imp x hB0 hp
    have hpos_eq : ∀ i < I.n, I.posNat i = I.depot := by
      intro i hi
      rw [I.posNat_of_lt hi]
      change ratPointToPlane (x.2.get ⟨i, hi⟩).1 = ratPointToPlane x.1
      rw [hall_eq _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.get_mem x.2 ⟨i, hi⟩)))]
    have hconst0 : ∀ (O : Plane) (l : List Plane), (∀ p ∈ l, p = O) → tourCostPoints O l = 0 := by
      intro O l
      induction l with
      | nil => intro _; simp
      | cons a as ih =>
        intro h
        have ha : a = O := h a List.mem_cons_self
        cases as with
        | nil => simp [tourCostPoints_singleton, ha]
        | cons b bs =>
          have h1 := ih (fun p hp => h p (List.mem_cons_of_mem a hp))
          simp only [tourCostPoints_cons, walkCostPoints_cons, ha, dist_self, zero_add] at h1 ⊢
          exact h1
    have htour0 : ∀ t : List ℕ, (∀ i ∈ t, i < I.n) → tourCost I t = 0 := fun t ht => by
      rw [tourCost_eq]
      exact hconst0 I.depot (t.map I.posNat) fun p hp => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp; exact hpos_eq i (ht i hi)
    have hsol0 : ∀ S : CVRPSolution, (∀ t ∈ S, ∀ i ∈ t, i < I.n) → solCost I S = 0 := by
      intro S hS
      rw [solCost_eq]
      induction S with
      | nil => simp
      | cons t ts ih =>
        simp [htour0 t (hS t List.mem_cons_self),
          ih fun u hu => hS u (List.mem_cons_of_mem t hu)]
    have halg : algAroraAsano K M_eps r0 c_m c_prec x =
        if K = 1 then [List.range n] else singletonSol n := by
      unfold algAroraAsano; simp [n, hn0, hB0]
    have hIn : I.n = n := rfl
    by_cases hK1 : K = 1
    · have halg' : algAroraAsano K M_eps r0 c_m c_prec x = [List.range n] := by
        rw [halg]; simp [hK1]
      rw [halg']
      have hY1 : I.totalDemand ≤ 1 := by
        have h1 := totalDemand_le_length hOPT.1
        have h2 : (OPT.length : ℝ) ≤ 1 := by exact_mod_cast (hK1 ▸ hOPT_len)
        linarith
      have hfeas : Feasible I [List.range n] := by
        refine ⟨fun t ht => by
            simp only [List.mem_singleton] at ht; subst ht
            exact List.ne_nil_of_length_pos (by simpa),
          ?_,
          fun t ht => by
            simp only [List.mem_singleton] at ht; subst ht
            rw [← hIn, tourDemand_eq, sum_map_demandNat_range I]; exact hY1⟩
        rw [hIn]; simp
      refine ⟨hfeas, fun _ => le_rfl, ?_⟩
      rw [hsol0 _ fun t ht i hi => hfeas.mem_lt ht hi]
      exact mul_nonneg (by linarith) (opt_nonneg I)
    · have halg' : algAroraAsano K M_eps r0 c_m c_prec x = singletonSol n := by
        rw [halg]; simp [hK1]
      rw [halg']
      have hfeas : Feasible I (singletonSol n) := hIn ▸ feasible_singletonSol I
      refine ⟨hfeas, fun h => absurd h hK1, ?_⟩
      rw [hsol0 _ fun t ht i hi => hfeas.mem_lt ht hi]
      exact mul_nonneg (by linarith) (opt_nonneg I)
  have hB_pos : 0 < ratBoxSpan x := lt_of_le_of_ne (ratBoxSpan_nonneg x) (Ne.symm hB0)
  have hM_ge : 48 / δ ≤ (M_eps : ℝ) :=
    (Nat.le_ceil (48 / δ)).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have hr1_ge : 96 / δ ≤ ((r0 - 1 : ℕ) : ℝ) :=
    (Nat.le_ceil (96 / δ)).trans (Nat.cast_le.mpr (by dsimp only [r0]; omega))
  have hcm_ge : 12 / δ ≤ (c_m : ℝ) :=
    (Nat.le_ceil (12 / δ)).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have hcp_ge : 6 / δ ≤ (c_prec : ℝ) :=
    (Nat.le_ceil (6 / δ)).trans (Nat.cast_le.mpr (Nat.le_succ _))
  exact arora_asano_main_case hδ0 hδ1 hδε (by omega) hM_ge (by omega) hr1_ge hcm_ge
    (by omega) hcp_ge x hx hn_pos hB_pos hmult hOPT hOPT_len

/-- **Lemma 10 (`lem:Arora-modified`, `main.tex:633-636`)**: for every `ε > 0`, there is a
polynomial-time `(1 + ε)`-approximation algorithm for unsplittable Euclidean CVRP when an optimal
solution uses at most `2 * Γ` tours and every demand is an integer multiple of `1 / (2n)`. -/
theorem lem_arora_modified {ε : ℝ} (hε : 0 < ε) :
    ∃ alg : RatCVRPInput → CVRPSolution,
      IsPolyTimeApprox
        (fun x =>
          (∀ hx : x.ValidNonneg,
            ∃ OPT : CVRPSolution, IsOptimal (x.toInstance hx) OPT ∧
              (OPT.length : ℝ) ≤ 2 * gammaThreshold ε) ∧
          (0 < x.2.length →
            ∀ p ∈ x.2, ∃ m : ℕ, p.2 = (m : ℚ) / ((2 * x.2.length : ℕ) : ℚ)))
        (1 + ε) alg := by
  let K : ℕ := max 1 (Nat.floor (2 * gammaThreshold ε))
  obtain ⟨alg, hpoly, hspec⟩ := arora_asano_bounded_tours (K := K) hε
  refine ⟨alg, hpoly, fun x hx ⟨hOPT_ex, hmult⟩ => ?_⟩
  obtain ⟨OPT, hOPT, hlenR⟩ := hOPT_ex hx
  have hlenK : OPT.length ≤ K := by
    have hfl : OPT.length ≤ Nat.floor (2 * gammaThreshold ε) := Nat.le_floor hlenR
    exact hfl.trans (le_max_right 1 _)
  obtain ⟨hfeas, _, hcost⟩ := hspec x hx hmult ⟨OPT, hOPT, hlenK⟩
  exact ⟨hfeas, hcost⟩

/-- Zeroes all terminal demands of a rational CVRP input (used for the `K = 1` Euclidean TSP
PTAS). -/
@[expose] def zeroDemandInput (x : RatCVRPInput) : RatCVRPInput :=
  (x.1, x.2.map fun p => (p.1, 0))

theorem zeroDemandInput_eq (x : RatCVRPInput) :
    zeroDemandInput x = (x.1, x.2.map fun p => (p.1, 0)) := rfl

private theorem computableInPolyTime_zeroDemandInput :
    ComputableInPolyTime zeroDemandInput encCVRPInput encCVRPInput := by
  have hdep := ComputableInPolyTime.fst encRatPoint (encList encTerminal)
  have hterms := ComputableInPolyTime.snd encRatPoint (encList encTerminal)
  have hzero : ComputableInPolyTime (fun p : RatPoint × ℚ => (p.1, (0 : ℚ)))
      encTerminal encTerminal :=
    (ComputableInPolyTime.fst encRatPoint encRat).prod (ComputableInPolyTime.const (0 : ℚ))
  exact computableInPolyTime_congr (hdep.prod ((ComputableInPolyTime.map hzero).comp hterms))
    fun _ => rfl

/-- **Euclidean TSP / Single-Tour PTAS** (Arora 1998; Mitchell 1999; cited in `main.tex:435,460`):
for every `ε > 0`, there is a deterministic polynomial-time `(1 + ε)`-approximation algorithm for
every rational CVRP instance with `totalDemand ≤ 1`, returning a feasible solution of at most `1`
tour. -/
theorem euclidean_tsp_ptas {ε : ℝ} (hε : 0 < ε) :
    ∃ alg : RatCVRPInput → CVRPSolution,
      ComputableInPolyTime alg encCVRPInput encCVRPSolution ∧
      ∀ (x : RatCVRPInput) (hx : x.ValidNonneg),
        (x.toInstance hx).totalDemand ≤ 1 →
        Feasible (x.toInstance hx) (alg x) ∧
          (alg x).length ≤ 1 ∧
          solCost (x.toInstance hx) (alg x) ≤ (1 + ε) * opt (x.toInstance hx) := by
  obtain ⟨alg0, hpoly0, hspec0⟩ := arora_asano_bounded_tours (K := 1) hε
  refine ⟨fun x => alg0 (zeroDemandInput x), hpoly0.comp computableInPolyTime_zeroDemandInput, ?_⟩
  intro x hx hY1
  set x0 := zeroDemandInput x
  have hx0 : x0.ValidNonneg := by
    intro p hp; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp; exact ⟨le_rfl, zero_le_one⟩
  set I := x.toInstance hx
  set I0 := x0.toInstance hx0
  have hlen : I0.n = I.n := List.length_map _
  have hpos_eq : ∀ i < I.n, I0.posNat i = I.posNat i := by
    intro i hi
    have hi0 : i < I0.n := hlen ▸ hi
    rw [I0.posNat_of_lt hi0, I.posNat_of_lt hi]
    change ratPointToPlane (x0.2[i]'hi0).1 = ratPointToPlane (x.2[i]'hi).1
    simp only [x0, zeroDemandInput, List.getElem_map]; rfl
  have hcost_eq : ∀ S : CVRPSolution, (∀ t ∈ S, ∀ i ∈ t, i < I.n) →
      solCost I0 S = solCost I S := fun S hS => by
    rw [solCost_eq, solCost_eq]; congr 1
    refine List.map_congr_left fun t ht => ?_
    rw [tourCost_eq, tourCost_eq]
    change tourCostPoints I.depot (t.map I0.posNat) = tourCostPoints I.depot (t.map I.posNat)
    congr 1; exact List.map_congr_left fun i hi => hpos_eq i (hS t ht i hi)
  have hdem0 : ∀ t : List ℕ, (∀ i ∈ t, i < I.n) → tourDemand I0 t = 0 := fun t ht => by
    rw [tourDemand_eq]
    have hall0 : ∀ i ∈ t, I0.demandNat i = 0 := fun i hi => by
      have hi0 : i < I0.n := hlen ▸ ht i hi
      rw [I0.demandNat_of_lt hi0]
      change ((x0.2[i]'hi0).2 : ℝ) = 0
      have hq : (x0.2[i]'hi0).2 = 0 := by simp [x0, zeroDemandInput]
      rw [hq]; simp
    clear ht hY1
    induction t with
    | nil => simp
    | cons a as ih =>
      simp [hall0 a List.mem_cons_self, ih fun j hj => hall0 j (List.mem_cons_of_mem a hj)]
  have hfeas_iff : ∀ S : CVRPSolution, Feasible I S → Feasible I0 S := fun S hS =>
    ⟨hS.nonempty_tours, hlen.symm ▸ hS.covers_exact,
      fun t ht => by rw [hdem0 t fun i hi => hS.mem_lt ht hi]; exact zero_le_one⟩
  have hfeas_back : ∀ S : CVRPSolution, Feasible I0 S → Feasible I S := fun S hS => by
    have hcov : S.flatten.Perm (List.range I.n) := hlen ▸ hS.covers_exact
    refine ⟨hS.nonempty_tours, hcov, fun t ht => ?_⟩
    have hsub : tourDemand I t ≤ (S.map (tourDemand I)).sum :=
      List.single_le_sum (fun r hr => by
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hr; exact tourDemand_nonneg I u)
        (tourDemand I t) (List.mem_map_of_mem ht)
    have htot : (S.map (tourDemand I)).sum = I.totalDemand := by
      have hfl : ∀ L : List (List ℕ),
          (L.flatten.map I.demandNat).sum = (L.map (tourDemand I)).sum := by
        intro L
        induction L with
        | nil => simp
        | cons u us ih =>
          simp only [List.flatten_cons, List.map_append, List.sum_append, List.map_cons,
            List.sum_cons, tourDemand_eq, ih]
      rw [← hfl S, (hcov.map I.demandNat).sum_eq, sum_map_demandNat_range I]
    linarith
  have hopt_le : opt I0 ≤ opt I := by
    obtain ⟨S, hS, hEq⟩ := exists_optimal I
    rw [← hEq, ← hcost_eq S fun t ht i hi => hS.mem_lt ht hi]
    exact opt_le_solCost (hfeas_iff S hS)
  -- Construct a `≤ 1`-tour optimal solution to `I0` by concatenating all tours of an optimal one.
  have hOPT0_ex : ∃ OPT0 : CVRPSolution, IsOptimal I0 OPT0 ∧ OPT0.length ≤ 1 := by
    obtain ⟨S, hS, hEq⟩ := exists_optimal I0
    by_cases hflat : S.flatten = []
    · have hS0 : S = [] := by
        cases S with
        | nil => rfl
        | cons t ts =>
          have hne := hS.nonempty_tours t List.mem_cons_self
          simp [hne] at hflat
      exact ⟨[], ⟨hS0 ▸ hS, hS0 ▸ hEq⟩, by simp⟩
    · have hfeas1 : Feasible I0 [S.flatten] :=
        ⟨fun t ht => by simp only [List.mem_singleton] at ht; subst ht; exact hflat,
          by simpa using hS.covers_exact,
          fun t ht => by
            simp only [List.mem_singleton] at ht; subst ht
            rw [hdem0 S.flatten fun i hi => by
              have hlt0 : i < I0.n := List.mem_range.mp (hS.covers_exact.subset hi)
              omega]
            exact zero_le_one⟩
      have hcost1 : solCost I0 [S.flatten] ≤ solCost I0 S := by
        simp only [solCost_cons, solCost_nil, add_zero]
        have hcat : ∀ L : List (List ℕ), tourCost I0 L.flatten ≤ solCost I0 L := by
          intro L; induction L with
          | nil => simp [tourCost_nil]
          | cons u us ih =>
            rw [List.flatten_cons, solCost_cons, tourCost_eq, List.map_append]
            have h1 := tourCostPoints_append_le I0.depot
              (u.map I0.posNat) (us.flatten.map I0.posNat)
            rw [← tourCost_eq, ← tourCost_eq] at h1
            linarith
        exact hcat S
      exact ⟨[S.flatten], ⟨hfeas1, le_antisymm (hcost1.trans hEq.le) (opt_le_solCost hfeas1)⟩,
        le_rfl⟩
  have hmult0 : 0 < x0.2.length →
      ∀ p ∈ x0.2, ∃ m : ℕ, p.2 = (m : ℚ) / ((2 * x0.2.length : ℕ) : ℚ) := fun _ p hp => by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨0, by simp⟩
  obtain ⟨hfeas0, hlen0, hcost0⟩ := hspec0 x0 hx0 hmult0 hOPT0_ex
  have hfeas_out : Feasible I (alg0 x0) := hfeas_back _ hfeas0
  refine ⟨hfeas_out, hlen0 rfl, ?_⟩
  rw [← hcost_eq (alg0 x0) fun t ht i hi => hfeas_out.mem_lt ht hi]
  exact hcost0.trans (mul_le_mul_of_nonneg_left hopt_le (by linarith))

end Papers.arxiv_2209_05520
