module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Balaji, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "Identity Testing for Radical Expressions", arXiv:2202.07961,
   https://arxiv.org/abs/2202.07961. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Encoding.Evaluation
public import CslibFrontier.Computability.Circuit.Encoding.PolyTime
public import CslibFrontier.Computability.Complexity.Problems.ModularSquareRoot
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_2202_07961.GaloisRadical

import CslibFrontier.Computability.Complexity.Problems.Primes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ChineseRemainder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Jacobi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.EncLen
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Polynomial-Time Modular Algorithms for RIT and 2-RIT (`arXiv:2202.07961`)

This module implements and certifies polynomial-time algorithms needed for the complexity bounds of
Sections 3–4 and Appendix D.1 of N. Balaji, K. Nosan, M. Shirmohammadi, and J. Worrell, *"Identity
Testing for Radical Expressions"* (`arXiv:2202.07961`):

- **Modular arithmetic circuit evaluation**: `evalArithCircuitMod`, agreement with `circuitEval` in
  `ZMod p` (`evalArithCircuitMod_zmod`), and polynomial-time computability
  (`computableInPolyTime_evalArithCircuitMod`).
- **Multi-modulus Chinese Remainder recombination**: `crtList`, correctness (`crtList_spec`), and
  polynomial-time computability (`computableInPolyTime_crtList`).
- **Pocklington's algorithm (`app_pocklington.tex`, `eq:pocklington`)**: `pocklingtonSqrtMod`,
  correctness for primes `p ≡ 5 (mod 8)` (`pocklingtonSqrtMod_sq`), and polynomial-time
  computability (`computableInPolyTime_pocklingtonSqrtMod`).
- **Discrepancy witness and repaired `2-RIT` arithmetic progression**:
  - `not_isSquare_two_of_mod_eight_eq_five`: compiling witness that `x² - 2` has no root in `𝔽_p`
    whenever `p ≡ 5 (mod 8)` (contradicting the remark at `corp.tex:131`).
  - `twoRITProgression`: repaired progression `p ≡ 1 (mod 8)`, `p ≡ 1 (mod a_i)` for odd `a_i`,
    and `p ≡ r (mod q*)` for the least odd prime `q* ∉ {a₁, ..., a_k}` and least quadratic
    non-residue `r` mod `q*`, which makes `2` and all `a_i` quadratic residues mod `p`, supplies a
    deterministic quadratic non-residue `q*` mod `p` for
    `Cslib.Complexity.ModularSquareRoot.sqrtMod`, and runs in deterministic polynomial time
    (`computableInPolyTime_twoRITProgression`).

All declarations live in `namespace Papers.arxiv_2202_07961` under standard Lean axioms.
-/

public section

open Cslib Cslib.Circuits Cslib.Complexity Turing.MultiTapeTM
open scoped NumberField

namespace Papers.arxiv_2202_07961

/-! ### 1. Integer reduction modulo `p` and modular arithmetic circuit evaluation -/

/-- Canonical unsigned residue of an integer `c : ℤ` modulo `p : ℕ`: returns `0` if `p = 0`, and
otherwise the unique representative in `[0, p)` congruent to `c` modulo `p`. -/
def intModNat (c : ℤ) (p : ℕ) : ℕ :=
  if p = 0 then 0
  else if c < 0 then
    let r := (-c).toNat % p
    if r = 0 then 0 else p - r
  else c.toNat % p

/-- `intModNat c p < p` whenever `0 < p`. -/
theorem intModNat_lt (c : ℤ) {p : ℕ} (hp : 0 < p) : intModNat c p < p := by
  unfold intModNat
  simp only [hp.ne', ↓reduceIte]
  by_cases hneg : c < 0
  · simp only [hneg, ↓reduceIte]
    by_cases hr : (-c).toNat % p = 0
    · simp only [hr, ↓reduceIte]; exact hp
    · simp only [hr, ↓reduceIte]
      have hpos : 0 < (-c).toNat % p := Nat.pos_of_ne_zero hr
      omega
  · simp only [hneg, ↓reduceIte]
    exact Nat.mod_lt _ hp

/-- `intModNat c p ≤ p` for all `c : ℤ` and `p : ℕ`. -/
theorem intModNat_le (c : ℤ) (p : ℕ) : intModNat c p ≤ p := by
  by_cases hp : p = 0
  · simp [intModNat, hp]
  · exact (intModNat_lt c (Nat.pos_of_ne_zero hp)).le

/-- `intModNat c p` casts to `(c : ZMod p)` for every `0 < p`. -/
theorem intModNat_zmod (c : ℤ) {p : ℕ} (hp : 0 < p) :
    ((intModNat c p : ℕ) : ZMod p) = (c : ZMod p) := by
  unfold intModNat
  simp only [hp.ne', ↓reduceIte]
  by_cases hneg : c < 0
  · simp only [hneg, ↓reduceIte]
    by_cases hr : (-c).toNat % p = 0
    · simp only [hr, ↓reduceIte]
      have hpos : (0 : ℤ) ≤ -c := by omega
      have hdvd : (p : ℤ) ∣ -c := by
        have h1 : p ∣ (-c).toNat := Nat.dvd_of_mod_eq_zero hr
        have h2 : ((-c).toNat : ℤ) = -c := Int.toNat_of_nonneg hpos
        exact h2 ▸ Int.natCast_dvd_natCast.mpr h1
      have h0 : ((-c : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (-c) p).mpr hdvd
      push_cast at h0 ⊢
      exact (neg_eq_zero.mp h0).symm
    · simp only [hr, ↓reduceIte]
      have hpos : (0 : ℤ) ≤ -c := by omega
      have hlt : (-c).toNat % p < p := Nat.mod_lt _ hp
      rw [Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
      have h2 : ((-c).toNat : ℤ) = -c := Int.toNat_of_nonneg hpos
      have h3 : (((-c).toNat : ℕ) : ZMod p) = ((-c : ℤ) : ZMod p) := by
        rw [← Int.cast_natCast, h2]
      rw [h3, Int.cast_neg, neg_neg]
  · simp only [hneg, ↓reduceIte]
    have hnn : 0 ≤ c := by omega
    rw [ZMod.natCast_mod, ← Int.cast_natCast, Int.toNat_of_nonneg hnn]

/-- `intModNat` is computable in polynomial time on `(encIntBin, encNat)`. -/
theorem computableInPolyTime_intModNat :
    ComputableInPolyTime (fun x : ℤ × ℕ => intModNat x.1 x.2)
      (encPair encIntBin encNat) encNat := by
  let enc := encPair encIntBin encNat
  have hc : ComputableInPolyTime (fun x : ℤ × ℕ => x.1) enc encIntBin :=
    ComputableInPolyTime.fst encIntBin encNat
  have hp : ComputableInPolyTime (fun x : ℤ × ℕ => x.2) enc encNat :=
    ComputableInPolyTime.snd encIntBin encNat
  have hneg_toNat : ComputableInPolyTime (fun x : ℤ × ℕ => (-x.1).toNat) enc encNat :=
    ComputableInPolyTime.intBin_toNat.comp (ComputableInPolyTime.intBin_neg.comp hc)
  have hr : ComputableInPolyTime (fun x : ℤ × ℕ => (-x.1).toNat % x.2) enc encNat :=
    ComputableInPolyTime.binary_mod' hneg_toNat hp
  have hpos_mod : ComputableInPolyTime (fun x : ℤ × ℕ => x.1.toNat % x.2) enc encNat :=
    ComputableInPolyTime.binary_mod' (ComputableInPolyTime.intBin_toNat.comp hc) hp
  unfold intModNat
  exact ComputableInPolyTime.ite_decide (ComputableInPolyTime.decide_eq' hp (.const 0))
    (.const 0)
    (ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.intBin_lt' hc (.const 0))
      (ComputableInPolyTime.ite_decide (ComputableInPolyTime.decide_eq' hr (.const 0))
        (.const 0) (ComputableInPolyTime.binary_sub' hp hr))
      hpos_mod)

/-- Evaluate a single serialized arithmetic gate modulo `p` given the earlier wire values. -/
def evalArithGateMod (p : ℕ) (vals : List ℕ) (gate : ArithOp ℤ × List ℕ) : ℕ :=
  if p = 0 then 0
  else match gate.1 with
  | .add => (vals.getD (gate.2.getD 0 0) 0 + vals.getD (gate.2.getD 1 0) 0) % p
  | .mul => (vals.getD (gate.2.getD 0 0) 0 * vals.getD (gate.2.getD 1 0) 0) % p
  | .const c => intModNat c p

/-- `evalArithGateMod p vals g ≤ p`. -/
theorem evalArithGateMod_le (p : ℕ) (vals : List ℕ) (g : ArithOp ℤ × List ℕ) :
    evalArithGateMod p vals g ≤ p := by
  unfold evalArithGateMod
  by_cases hp : p = 0
  · simp [hp]
  · simp only [hp, ↓reduceIte]
    cases g.1 with
    | add => exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hp)).le
    | mul => exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hp)).le
    | const c => exact intModNat_le c p

/-- Evaluate a serialized gate list modulo `p` starting from initial input values `xs`. -/
def evalArithCodeMod (p : ℕ) (xs : List ℕ) (gates : List (ArithOp ℤ × List ℕ)) : List ℕ :=
  gates.foldl (fun vals g => vals ++ [evalArithGateMod p vals g]) (xs.map (· % p))

/-- Evaluate a single-output integer algebraic circuit modulo `p` on input list `xs`. -/
def evalArithCircuitMod (p : ℕ) (c : Σ k, AlgebraicCircuit k) (xs : List ℕ) : ℕ :=
  (evalArithCodeMod p xs c.2.code.1).getD (c.2.code.2.getD 0 0) 0

/-- Relating `evalArithCodeMod` to `Cslib.Circuits.evalCode` over `ZMod p` for well-typed gate
lists. -/
private lemma map_evalArithCodeMod_zmod {p : ℕ} (hp : 0 < p) (xs : List ℕ)
    (gates : List (ArithOp ℤ × List ℕ))
    (hvalid : ∀ g ∈ gates, g.2.length = (arithSignature ℤ).Arity g.1) :
    (evalArithCodeMod p xs gates).map (fun n : ℕ => (n : ZMod p)) =
      evalCode (arithInterpretationWith ℤ (Int.cast : ℤ → ZMod p)) 0
        (xs.map fun n : ℕ => (n : ZMod p)) gates := by
  induction gates using List.reverseRecOn with
  | nil =>
      simp [evalArithCodeMod, evalCode, List.map_map, Function.comp_def, ZMod.natCast_mod]
  | append_singleton gates g ih =>
      have hv_prev : ∀ g' ∈ gates, g'.2.length = (arithSignature ℤ).Arity g'.1 :=
        fun g' hg' => hvalid g' (List.mem_append_left _ hg')
      have hv_g : g.2.length = (arithSignature ℤ).Arity g.1 :=
        hvalid g (List.mem_append_right _ (List.mem_singleton_self g))
      unfold evalArithCodeMod
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append, List.map_singleton]
      change (evalArithCodeMod p xs gates).map (fun n : ℕ => (n : ZMod p)) ++
          [(evalArithGateMod p (evalArithCodeMod p xs gates) g : ZMod p)] = _
      rw [evalCode_append_singleton, ← ih hv_prev]
      congr 1
      have hget : ∀ i : ℕ,
          ((evalArithCodeMod p xs gates).getD i 0 : ZMod p) =
            ((evalArithCodeMod p xs gates).map (fun n : ℕ => (n : ZMod p))).getD i 0 := by
        intro i
        by_cases hi : i < (evalArithCodeMod p xs gates).length
        · simp [List.getD_eq_getElem?_getD, hi]
        · have hle : (evalArithCodeMod p xs gates).length ≤ i := Nat.le_of_not_lt hi
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hle)]
      rcases g with ⟨op, args⟩
      dsimp only at hv_g
      cases op with
      | add =>
          have hlen : args.length = 2 := hv_g
          have h0 : 0 < args.length := by omega
          have h1 : 1 < args.length := by omega
          simp only [evalArithGateMod, hp.ne', ↓reduceIte, arithInterpretationWith,
            ZMod.natCast_mod, Nat.cast_add]
          rw [hget, hget]
          simp [List.getD_eq_getElem?_getD, h0, h1]
      | mul =>
          have hlen : args.length = 2 := hv_g
          have h0 : 0 < args.length := by omega
          have h1 : 1 < args.length := by omega
          simp only [evalArithGateMod, hp.ne', ↓reduceIte, arithInterpretationWith,
            ZMod.natCast_mod, Nat.cast_mul]
          rw [hget, hget]
          simp [List.getD_eq_getElem?_getD, h0, h1]
      | const c =>
          simp [evalArithGateMod, hp.ne', arithInterpretationWith, intModNat_zmod c hp]

/-- **Correctness of modular circuit evaluation**: for `0 < p` and any `x : Fin k → ℕ`,
`evalArithCircuitMod p ⟨k, C⟩ (List.ofFn x)` casts to `circuitEval C (fun i => (x i : ZMod p))`
in `ZMod p`. -/
theorem evalArithCircuitMod_zmod {p : ℕ} (hp : 0 < p) {k : ℕ} (C : AlgebraicCircuit k)
    (x : Fin k → ℕ) :
    ((evalArithCircuitMod p ⟨k, C⟩ (List.ofFn x) : ℕ) : ZMod p) =
      circuitEval C (fun i => (x i : ZMod p)) := by
  have hvalid : ∀ g ∈ C.code.1, g.2.length = (arithSignature ℤ).Arity g.1 := by
    have his := (Circuit.isSome_ofCode_iff (σ := arithSignature ℤ) (n := k) (m := 1)
      (code := C.code)).mp (by simp)
    intro g hg
    rcases List.getElem_of_mem hg with ⟨j, hj, rfl⟩
    exact (his.1.getElem j hj).1
  have hmap := map_evalArithCodeMod_zmod hp (List.ofFn x) C.code.1 hvalid
  have hxs : (List.ofFn x).map (fun n : ℕ => (n : ZMod p)) =
      List.ofFn (fun i : Fin k => (x i : ZMod p)) := by
    simp [List.map_ofFn, Function.comp_def]
  rw [hxs] at hmap
  have hout : C.code.2.getD 0 0 = (C.outputs 0).toNat := by
    simp [Circuit.code, List.getD_eq_getElem?_getD]
  unfold evalArithCircuitMod
  rw [circuitEval_eq_eval, hout, Circuit.eval_eq_getD C _ (0 : ZMod p) _ 0, ← hmap]
  by_cases hi : (C.outputs 0).toNat < (evalArithCodeMod p (List.ofFn x) C.code.1).length
  · simp [List.getD_eq_getElem?_getD, hi]
  · have hle : (evalArithCodeMod p (List.ofFn x) C.code.1).length ≤ (C.outputs 0).toNat :=
      Nat.le_of_not_lt hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]

/-- Helper: extracting the opcode tag and constant payload from `ArithOp ℤ` in polynomial time. -/
private lemma computableInPolyTime_arithOp_isConst :
    ComputableInPolyTime (fun op : ArithOp ℤ => match op with | .const _ => true | _ => false)
      encArithOpInt encBool := by
  have hbits : ComputableInPolyTime (fun op : ArithOp ℤ => encArithOpInt op)
      encArithOpInt encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hhead := ComputableInPolyTime.bitsHeadDWithInput hbits (.const false)
  convert hhead using 1
  funext op
  cases op <;> simp

private lemma computableInPolyTime_arithOp_isAdd :
    ComputableInPolyTime (fun op : ArithOp ℤ => match op with | .add => true | _ => false)
      encArithOpInt encBool := by
  have hbits : ComputableInPolyTime (fun op : ArithOp ℤ => encArithOpInt op)
      encArithOpInt encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have heq := ComputableInPolyTime.decide_eq' hbits (.const [false, false])
  convert heq using 1
  funext op
  cases op <;> simp

private lemma computableInPolyTime_arithOp_constVal :
    ComputableInPolyTime (fun op : ArithOp ℤ => match op with | .const c => c | _ => 0)
      encArithOpInt encIntBin := by
  have hbits : ComputableInPolyTime (fun op : ArithOp ℤ => encArithOpInt op)
      encArithOpInt encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have htail : ComputableInPolyTime (fun op : ArithOp ℤ => (encArithOpInt op).tail)
      encArithOpInt encBits :=
    ComputableInPolyTime.bitsTail.comp hbits
  have hcond : ComputableInPolyTime
      (fun op : ArithOp ℤ =>
        if (match op with | .const _ => true | _ => false) = true then
          (encArithOpInt op).tail
        else encIntBin 0)
      encArithOpInt encBits :=
    ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' computableInPolyTime_arithOp_isConst (.const true))
      htail (.const (encIntBin 0))
  refine ComputableInPolyTime.of_enc_eq hcond ?_
  intro op
  cases op <;> simp

/-- `evalArithGateMod` is computable in polynomial time. -/
private lemma computableInPolyTime_evalArithGateMod :
    ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × (ArithOp ℤ × List ℕ) => evalArithGateMod x.1.1 x.1.2 x.2)
      (encPair (encPair encNat (encList encNat)) (Circuit.encGate encArithOpInt))
      encNat := by
  let enc := encPair (encPair encNat (encList encNat)) (Circuit.encGate encArithOpInt)
  have hp : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × (ArithOp ℤ × List ℕ) => x.1.1) enc encNat :=
    (ComputableInPolyTime.fst encNat (encList encNat)).comp (ComputableInPolyTime.fst _ _)
  have hvals : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × (ArithOp ℤ × List ℕ) => x.1.2) enc (encList encNat) :=
    (ComputableInPolyTime.snd encNat (encList encNat)).comp (ComputableInPolyTime.fst _ _)
  have hop : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × (ArithOp ℤ × List ℕ) => x.2.1) enc encArithOpInt :=
    (ComputableInPolyTime.fst encArithOpInt (encList encNat)).comp (ComputableInPolyTime.snd _ _)
  have hargs : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × (ArithOp ℤ × List ℕ) => x.2.2) enc (encList encNat) :=
    (ComputableInPolyTime.snd encArithOpInt (encList encNat)).comp (ComputableInPolyTime.snd _ _)
  have hidx0 : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × (ArithOp ℤ × List ℕ) => x.2.2.getD 0 0) enc encNat :=
    ComputableInPolyTime.listGetDWithInput hargs (.const 0) 0
  have hidx1 : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × (ArithOp ℤ × List ℕ) => x.2.2.getD 1 0) enc encNat :=
    ComputableInPolyTime.listGetDWithInput hargs (.const 1) 0
  have hv0 : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × (ArithOp ℤ × List ℕ) => x.1.2.getD (x.2.2.getD 0 0) 0) enc encNat :=
    ComputableInPolyTime.listGetD_binary 0 hvals hidx0
  have hv1 : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × (ArithOp ℤ × List ℕ) => x.1.2.getD (x.2.2.getD 1 0) 0) enc encNat :=
    ComputableInPolyTime.listGetD_binary 0 hvals hidx1
  have hadd := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hv0 hv1) hp
  have hmul := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hv0 hv1) hp
  have hconst := computableInPolyTime_intModNat.comp
    ((computableInPolyTime_arithOp_constVal.comp hop).prod hp)
  have hisConst := computableInPolyTime_arithOp_isConst.comp hop
  have hisAdd := computableInPolyTime_arithOp_isAdd.comp hop
  have hcomb := ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.decide_eq' hp (.const 0))
    (.const 0)
    (ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' hisConst (.const true))
      hconst
      (ComputableInPolyTime.ite_decide
        (ComputableInPolyTime.decide_eq' hisAdd (.const true))
        hadd hmul))
  convert hcomb using 1
  funext ⟨⟨p, vals⟩, ⟨op, args⟩⟩
  unfold evalArithGateMod
  by_cases hp0 : p = 0
  · simp [hp0]
  · simp only [hp0, ↓reduceIte]
    cases op <;> rfl

/-- `evalArithCodeMod` is computable in polynomial time on serialized gate lists. -/
private lemma computableInPolyTime_evalArithCodeMod :
    ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × List (ArithOp ℤ × List ℕ) => evalArithCodeMod x.1.1 x.1.2 x.2)
      (encPair (encPair encNat (encList encNat)) (encList (Circuit.encGate encArithOpInt)))
      (encList encNat) := by
  let enc := encPair (encPair encNat (encList encNat)) (encList (Circuit.encGate encArithOpInt))
  have hp : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × List (ArithOp ℤ × List ℕ) => x.1.1) enc encNat :=
    (ComputableInPolyTime.fst encNat (encList encNat)).comp (ComputableInPolyTime.fst _ _)
  have hxs : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × List (ArithOp ℤ × List ℕ) => x.1.2) enc (encList encNat) :=
    (ComputableInPolyTime.snd encNat (encList encNat)).comp (ComputableInPolyTime.fst _ _)
  have hgates : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × List (ArithOp ℤ × List ℕ) => x.2)
      enc (encList (Circuit.encGate encArithOpInt)) :=
    ComputableInPolyTime.snd _ _
  have hinit : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × List (ArithOp ℤ × List ℕ) => x.1.2.map (· % x.1.1))
      enc (encList encNat) :=
    ComputableInPolyTime.mapWith
      (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.snd encNat encNat)
        (ComputableInPolyTime.fst encNat encNat))
      hp hxs
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × (ArithOp ℤ × List ℕ) => q.1.2 ++ [evalArithGateMod q.1.1 q.1.2 q.2])
      (encPair (encPair encNat (encList encNat)) (Circuit.encGate encArithOpInt))
      (encList encNat) := by
    have hvals :=
      (ComputableInPolyTime.snd encNat (encList encNat)).comp
        (ComputableInPolyTime.fst (encPair encNat (encList encNat)) (Circuit.encGate encArithOpInt))
    have hsing : ComputableInPolyTime
        (fun q : (ℕ × List ℕ) × (ArithOp ℤ × List ℕ) => [evalArithGateMod q.1.1 q.1.2 q.2])
        (encPair (encPair encNat (encList encNat)) (Circuit.encGate encArithOpInt))
        (encList encNat) :=
      (ComputableInPolyTime.cons encNat).comp
        (computableInPolyTime_evalArithGateMod.prod (.const []))
    exact ComputableInPolyTime.listAppend' hvals hsing
  unfold evalArithCodeMod
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := Circuit.encGate encArithOpInt)
    (step := fun p state g => state ++ [evalArithGateMod p state g])
    hp hgates hinit hstep
    (growth := fun x => 2 * (encNat x.1.1).length + 2) ?_ ?_
  · exact ((PolyBounded.const 2).mul hp.polyBounded_length).add (PolyBounded.const 2)
  · intro x state g _
    rw [encList_append, List.length_append]
    have hlen_val : (encNat (evalArithGateMod x.1.1 state g)).length ≤ (encNat x.1.1).length := by
      rw [length_encNat_eq_size, length_encNat_eq_size]
      exact Nat.size_le_size (evalArithGateMod_le x.1.1 state g)
    have hsing_len : (encList encNat [evalArithGateMod x.1.1 state g]).length ≤
        2 * (encNat x.1.1).length + 2 := by
      enc_len
    omega

/-- Evaluating a serialized gate list modulo `p` and selecting output wire `0` is computable in
polynomial time on `(p, xs)` and `Circuit.encCode`. -/
private lemma computableInPolyTime_evalArithCodeOut :
    ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × (List (ArithOp ℤ × List ℕ) × List ℕ) =>
        (evalArithCodeMod x.1.1 x.1.2 x.2.1).getD (x.2.2.getD 0 0) 0)
      (encPair (encPair encNat (encList encNat)) (Circuit.encCode encArithOpInt))
      encNat := by
  let enc := encPair (encPair encNat (encList encNat)) (Circuit.encCode encArithOpInt)
  have hpxs : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × (List (ArithOp ℤ × List ℕ) × List ℕ) => x.1)
      enc (encPair encNat (encList encNat)) :=
    ComputableInPolyTime.fst _ _
  have hgates : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × (List (ArithOp ℤ × List ℕ) × List ℕ) => x.2.1)
      enc (encList (Circuit.encGate encArithOpInt)) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have houts : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × (List (ArithOp ℤ × List ℕ) × List ℕ) => x.2.2)
      enc (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hfold : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × (List (ArithOp ℤ × List ℕ) × List ℕ) =>
        evalArithCodeMod x.1.1 x.1.2 x.2.1)
      enc (encList encNat) :=
    computableInPolyTime_evalArithCodeMod.comp (hpxs.prod hgates)
  have houtIdx : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × (List (ArithOp ℤ × List ℕ) × List ℕ) => x.2.2.getD 0 0)
      enc encNat :=
    ComputableInPolyTime.listGetDWithInput houts (.const 0) 0
  exact ComputableInPolyTime.listGetD_binary 0 hfold houtIdx

/-- Raw-code version of modular circuit evaluation on `(p, ((k, code), xs))`. -/
private lemma computableInPolyTime_evalArithCircuitMod_raw :
    ComputableInPolyTime
      (fun x : ℕ × (ℕ × (List (ArithOp ℤ × List ℕ) × List ℕ)) × List ℕ =>
        (evalArithCodeMod x.1 x.2.2 x.2.1.2.1).getD (x.2.1.2.2.getD 0 0) 0)
      (encPair encNat
        (encPair (encPair encUnary (Circuit.encCode encArithOpInt)) (encList encNat)))
      encNat := by
  let enc := encPair encNat
    (encPair (encPair encUnary (Circuit.encCode encArithOpInt)) (encList encNat))
  have hp : ComputableInPolyTime
      (fun x : ℕ × (ℕ × (List (ArithOp ℤ × List ℕ) × List ℕ)) × List ℕ => x.1) enc encNat :=
    ComputableInPolyTime.fst _ _
  have hcode : ComputableInPolyTime
      (fun x : ℕ × (ℕ × (List (ArithOp ℤ × List ℕ) × List ℕ)) × List ℕ => x.2.1.2)
      enc (Circuit.encCode encArithOpInt) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hxs : ComputableInPolyTime
      (fun x : ℕ × (ℕ × (List (ArithOp ℤ × List ℕ) × List ℕ)) × List ℕ => x.2.2)
      enc (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  exact computableInPolyTime_evalArithCodeOut.comp ((hp.prod hxs).prod hcode)

/-- **Polynomial-time modular circuit evaluation**: evaluating `evalArithCircuitMod p c xs` is
computable in polynomial time in the binary lengths of `p`, `c`, and `xs`. -/
theorem computableInPolyTime_evalArithCircuitMod :
    ComputableInPolyTime
      (fun x : ℕ × (Σ k, AlgebraicCircuit k) × List ℕ => evalArithCircuitMod x.1 x.2.1 x.2.2)
      (encPair encNat (encPair encAlgebraicCircuit (encList encNat)))
      encNat := by
  let enc := encPair encNat (encPair encAlgebraicCircuit (encList encNat))
  let encRaw := encPair encNat
    (encPair (encPair encUnary (Circuit.encCode encArithOpInt)) (encList encNat))
  let toRaw : ℕ × (Σ k, AlgebraicCircuit k) × List ℕ →
      ℕ × (ℕ × (List (ArithOp ℤ × List ℕ) × List ℕ)) × List ℕ :=
    fun x => (x.1, (x.2.1.1, x.2.1.2.code), x.2.2)
  have henc_eq : ∀ x, enc x = encRaw (toRaw x) := fun x => by
    simp only [enc, encRaw, toRaw, encPair_apply, encAlgebraicCircuit_eq, Circuit.encCircuit_apply]
  have htoRaw : ComputableInPolyTime toRaw enc encRaw :=
    ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun x => (henc_eq x).symm
  exact ComputableInPolyTime.of_enc_eq
    (computableInPolyTime_evalArithCircuitMod_raw.comp htoRaw)
    fun _ => by simp [evalArithCircuitMod, toRaw]

/-! ### 2. Multi-modulus Chinese Remainder recombination (`crtList`) -/

/-- Recombine a list of congruence pairs `(r, m)` into a single `(acc, M)` with `acc < M` and
`acc ≡ r (mod m)` for pairwise coprime positive moduli `m`. -/
def crtList (pairs : List (ℕ × ℕ)) : ℕ × ℕ :=
  pairs.foldl
    (fun st p =>
      if p.2 = 0 then st
      else (Cslib.crtCombine st.2 p.2 st.1 (p.1 % p.2) (BinaryGcd.modInv st.2 p.2), st.2 * p.2))
    (0, 1)

/-- Correctness of `crtList`: for pairwise coprime positive moduli, `(crtList pairs).2` is the
product of the moduli, `(crtList pairs).1 < (crtList pairs).2`, and `(crtList pairs).1 ≡ r [MOD m]`
for every `(r, m) ∈ pairs`. -/
theorem crtList_spec (pairs : List (ℕ × ℕ))
    (hpos : ∀ p ∈ pairs, 0 < p.2)
    (hcop : pairs.Pairwise fun p q => Nat.Coprime p.2 q.2) :
    (crtList pairs).2 = (pairs.map Prod.snd).prod ∧
    (crtList pairs).1 < (crtList pairs).2 ∧
    ∀ p ∈ pairs, (crtList pairs).1 ≡ p.1 [MOD p.2] := by
  induction pairs using List.reverseRecOn with
  | nil =>
      simp [crtList]
  | append_singleton pairs q ih =>
      have hpos_prev : ∀ p ∈ pairs, 0 < p.2 := fun p hp => hpos p (List.mem_append_left _ hp)
      have hpos_q : 0 < q.2 := hpos q (List.mem_append_right _ (List.mem_singleton_self q))
      have hcop_split := List.pairwise_append.mp hcop
      have hcop_prev : pairs.Pairwise fun p₁ p₂ => Nat.Coprime p₁.2 p₂.2 := hcop_split.1
      have hcop_q : ∀ p ∈ pairs, Nat.Coprime p.2 q.2 :=
        fun p hp => hcop_split.2.2 p hp q (List.mem_singleton_self q)
      obtain ⟨hmod, hlt, hcong⟩ := ih hpos_prev hcop_prev
      have hcop_prod : Nat.Coprime (crtList pairs).2 q.2 := by
        rw [hmod]
        suffices ∀ l : List (ℕ × ℕ), (∀ p ∈ l, Nat.Coprime p.2 q.2) →
            Nat.Coprime (l.map Prod.snd).prod q.2 from this pairs hcop_q
        intro l
        induction l with
        | nil => intro _; simp
        | cons a tl ihtl =>
            intro h
            simp only [List.map_cons, List.prod_cons]
            exact (h a (List.mem_cons_self ..)).mul_left
              (ihtl fun p hp => h p (List.mem_cons_of_mem _ hp))
      have hinv : ((BinaryGcd.modInv (crtList pairs).2 q.2 : ℕ) : ZMod q.2) * (crtList pairs).2 =
        1 := by
        have h1 := BinaryGcd.mul_modInv_modEq_one hpos_q hcop_prod
        have h2 : (((crtList pairs).2 * BinaryGcd.modInv (crtList pairs).2 q.2 : ℕ) : ZMod q.2) =
          1 := by
          simpa [Nat.ModEq] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1
        push_cast at h2
        rw [mul_comm]
        exact h2
      have hstep : crtList (pairs ++ [q]) =
          (Cslib.crtCombine (crtList pairs).2 q.2 (crtList pairs).1 (q.1 % q.2)
            (BinaryGcd.modInv (crtList pairs).2 q.2), (crtList pairs).2 * q.2) := by
        unfold crtList
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, hpos_q.ne', ↓reduceIte]
      rw [hstep]
      refine ⟨by simp [hmod], Cslib.crtCombine_lt hlt hpos_q _ _, ?_⟩
      intro p hp
      rcases List.mem_append.mp hp with hp_prev | hp_q
      · have hdvd : p.2 ∣ (crtList pairs).2 := by
          rw [hmod]
          exact List.dvd_prod (List.mem_map.mpr ⟨p, hp_prev, rfl⟩)
        exact ((Cslib.crtCombine_modEq_left ..).of_dvd hdvd).trans (hcong p hp_prev)
      · rw [List.mem_singleton.mp hp_q]
        exact (Cslib.crtCombine_modEq_right hpos_q hinv _ _).trans (Nat.mod_modEq q.1 q.2)

/-- `crtList` is computable in polynomial time on binary-encoded lists of pairs. -/
theorem computableInPolyTime_crtList :
    ComputableInPolyTime crtList (encList (encPair encNat encNat)) (encPair encNat encNat) := by
  let step : (ℕ × ℕ) → (ℕ × ℕ) → (ℕ × ℕ) := fun st p =>
    if p.2 = 0 then st
    else (Cslib.crtCombine st.2 p.2 st.1 (p.1 % p.2) (BinaryGcd.modInv st.2 p.2), st.2 * p.2)
  have hstep : ComputableInPolyTime (fun x : (ℕ × ℕ) × (ℕ × ℕ) => step x.1 x.2)
      (encPair (encPair encNat encNat) (encPair encNat encNat))
      (encPair encNat encNat) := by
    let enc := encPair (encPair encNat encNat) (encPair encNat encNat)
    have hst1 : ComputableInPolyTime (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.1) enc encNat := by fun_prop
    have hst2 : ComputableInPolyTime (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.2) enc encNat := by fun_prop
    have hp1 : ComputableInPolyTime (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.2.1) enc encNat := by fun_prop
    have hp2 : ComputableInPolyTime (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.2.2) enc encNat := by fun_prop
    have hinv := ComputableInPolyTime.binary_modInv' hst2 hp2
    have hcomb := ComputableInPolyTime.crtCombine' hst2 hp2 hst1
      (ComputableInPolyTime.binary_mod' hp1 hp2) hinv
    have hmul := ComputableInPolyTime.binary_mul' hst2 hp2
    exact ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' hp2 (.const 0))
      (ComputableInPolyTime.fst _ _)
      (hcomb.prod hmul)
  -- Invariant: acc < mod ∧ mod ≤ ∏_{p ∈ consumed} max 1 p.2
  have hinv_len : ∀ (l : List (ℕ × ℕ)),
      ((l.map fun p : ℕ × ℕ => max 1 p.2).prod).size ≤
        (encList (encPair encNat encNat) l).length + 1 := by
    intro l
    induction l with
    | nil => simp [Nat.size]
    | cons a tl ih =>
        have hmul_sz : ∀ x y : ℕ, (x * y).size ≤ x.size + y.size := fun x y => by
          by_cases hx : x = 0
          · simp [hx]
          by_cases hy : y = 0
          · simp [hy]
          rw [Nat.size_le]
          calc x * y < 2 ^ x.size * 2 ^ y.size :=
                Nat.mul_lt_mul'' (Nat.lt_size_self x) (Nat.lt_size_self y)
            _ = 2 ^ (x.size + y.size) := (pow_add 2 _ _).symm
        have ha_sz : (max 1 a.2).size ≤ (encNat a.2).length + 1 := by
          by_cases ha0 : a.2 = 0
          · simp [ha0, Nat.size]
          · rw [max_eq_right (Nat.pos_of_ne_zero ha0)]
            have h1 : a.2.size ≤ (encNat a.2).length := by
              rw [length_encNat_eq_size]
            omega
        have hcons_len : (encNat a.2).length + 1 + (encList (encPair encNat encNat) tl).length ≤
            (encList (encPair encNat encNat) (a :: tl)).length := by
          enc_len
        have hstep1 := hmul_sz (max 1 a.2) ((tl.map fun p : ℕ × ℕ => max 1 p.2).prod)
        simp only [List.map_cons, List.prod_cons]
        omega
  unfold crtList
  refine (ComputableInPolyTime.foldl_spec
    (list := id) (init := fun _ => (0, 1)) (step := step)
    ComputableInPolyTime.id' (.const (0, 1)) hstep
    (invariant := fun _ consumed st =>
      st.1 < st.2 ∧ st.2 ≤ (consumed.map fun p : ℕ × ℕ => max 1 p.2).prod)
    (fun _ => ⟨by omega, by simp⟩)
    (fun _ consumed st q _ ⟨hst1, hst2⟩ => by
      dsimp only [step]
      split_ifs with hq0
      · refine ⟨hst1, hst2.trans ?_⟩
        simp [hq0]
      · have hqpos : 0 < q.2 := Nat.pos_of_ne_zero hq0
        refine ⟨Cslib.crtCombine_lt hst1 hqpos _ _, ?_⟩
        simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
          max_eq_right (Nat.succ_le_of_lt hqpos)]
        exact Nat.mul_le_mul_right q.2 hst2)
    (size := fun l => 6 * (encList (encPair encNat encNat) l).length + 16)
    (PolyBounded.of_forall_le 16 1 fun l => by simp only [pow_one]; omega)
    (fun l consumed st hpref ⟨hst1, hst2⟩ => by
      have hprod_le : (consumed.map fun p : ℕ × ℕ => max 1 p.2).prod ≤
          (l.map fun p : ℕ × ℕ => max 1 p.2).prod := by
        rcases hpref with ⟨rest, rfl⟩
        simp only [List.map_append, List.prod_append]
        have hpos_rest : 1 ≤ (rest.map fun p : ℕ × ℕ => max 1 p.2).prod := by
          induction rest with
          | nil => simp
          | cons b tl ihtl =>
              simp only [List.map_cons, List.prod_cons]
              exact Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 b.2)) ihtl
        exact Nat.le_mul_of_pos_right _ hpos_rest
      have hst2_sz : st.2.size ≤ (encList (encPair encNat encNat) l).length + 1 :=
        (Nat.size_le_size (hst2.trans hprod_le)).trans (hinv_len l)
      have hst1_sz : st.1.size ≤ st.2.size := Nat.size_le_size hst1.le
      have h1 : (encNat st.1).length = st.1.size := length_encNat_eq_size st.1
      have h2 : (encNat st.2).length = st.2.size := length_encNat_eq_size st.2
      enc_len)).1

/-! ### 3. Pocklington's algorithm for `p ≡ 5 (mod 8)` (`app_pocklington.tex`, `eq:pocklington`) -/

/-- **Pocklington's square-root algorithm (`app_pocklington.tex`, `eq:pocklington`)** for primes
`p = 8m + 5`: given `p` and `a`, computes a square root of `a` modulo `p` deterministically. -/
def pocklingtonSqrtMod (p a : ℕ) : ℕ :=
  let m := (p - 5) / 8
  if powMod p a (2 * m + 1) = 1 % p then
    powMod p a (m + 1)
  else
    let y := powMod p (4 * a) (m + 1)
    if y % 2 = 0 then y / 2 else (p + y) / 2

/-- **Correctness of Pocklington's algorithm (`app_pocklington.tex`)**: for every prime
`p ≡ 5 (mod 8)` and every `a : ℕ` that is a quadratic residue modulo `p`,
`(pocklingtonSqrtMod p a : ZMod p) ^ 2 = a`. -/
theorem pocklingtonSqrtMod_sq {p a : ℕ} (hp : p.Prime) (hp8 : p % 8 = 5)
    (hsq : IsSquare (a : ZMod p)) :
    ((pocklingtonSqrtMod p a : ℕ) : ZMod p) ^ 2 = (a : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : 0 < p := hp.pos
  have hp_ne : p ≠ 0 := hp.ne_zero
  have hp_eq : p = 8 * ((p - 5) / 8) + 5 := by omega
  set m := (p - 5) / 8
  have hp_odd : p ≠ 2 := by omega
  by_cases ha0 : (a : ZMod p) = 0
  · have hpow0 : ∀ e : ℕ, 0 < e → ((powMod p a e : ℕ) : ZMod p) = 0 := by
      intro e he
      rw [powMod_of_ne_zero hp_ne, ZMod.natCast_mod, Nat.cast_pow, ha0, zero_pow he.ne']
    have hpow40 : ((powMod p (4 * a) (m + 1) : ℕ) : ZMod p) = 0 := by
      rw [powMod_of_ne_zero hp_ne, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_mul, ha0, mul_zero,
        zero_pow (Nat.succ_ne_zero m)]
    have hy0 : powMod p (4 * a) (m + 1) = 0 := by
      have hlt : powMod p (4 * a) (m + 1) < p := by
        rw [powMod_of_ne_zero hp_ne]; exact Nat.mod_lt _ hp_pos
      have hdvd : p ∣ powMod p (4 * a) (m + 1) := (ZMod.natCast_eq_zero_iff _ _).mp hpow40
      exact Nat.eq_zero_of_dvd_of_lt hdvd hlt
    unfold pocklingtonSqrtMod
    dsimp only
    split_ifs with h1 h2
    · rw [hpow0 (m + 1) (Nat.succ_pos m), zero_pow (by omega), ha0]
    · rw [hy0]; simp [ha0]
    · rw [hy0] at h2; simp at h2
  · rcases hsq with ⟨r, hr⟩
    have hr_ne : r ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hr; exact ha0 hr
    -- Fermat's little theorem: a^(4m + 2) = r^(8m + 4) = r^(p - 1) = 1 in ZMod p.
    have hfermat : (a : ZMod p) ^ (4 * m + 2) = 1 := by
      have hsq_r : (a : ZMod p) = r ^ 2 := by rw [hr, sq]
      rw [hsq_r, ← pow_mul, show 2 * (4 * m + 2) = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hr_ne
    have hsq_one : ((a : ZMod p) ^ (2 * m + 1)) ^ 2 = 1 := by
      rw [← pow_mul, show (2 * m + 1) * 2 = 4 * m + 2 by omega, hfermat]
    unfold pocklingtonSqrtMod
    dsimp only
    split_ifs with h1 h2
    · -- Case 1: a^(2m+1) ≡ 1 (mod p).
      have ha1 : (a : ZMod p) ^ (2 * m + 1) = 1 := by
        have hcast := congrArg (fun n : ℕ => (n : ZMod p)) h1
        rw [powMod_of_ne_zero hp_ne, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_pow,
          Nat.cast_one] at hcast
        exact hcast
      rw [powMod_of_ne_zero hp_ne, ZMod.natCast_mod, Nat.cast_pow, ← pow_mul,
        show (m + 1) * 2 = (2 * m + 1) + 1 by omega, pow_succ, ha1, one_mul]
    · -- Case 2a: a^(2m+1) ≡ -1 (mod p) and y = (4a)^(m+1) mod p is even.
      have ha_neg : (a : ZMod p) ^ (2 * m + 1) = -1 := by
        rcases sq_eq_one_iff.mp hsq_one with hpos1 | hneg1
        · exfalso; apply h1
          have hlt1 : powMod p a (2 * m + 1) < p := by
            rw [powMod_of_ne_zero hp_ne]; exact Nat.mod_lt _ hp_pos
          have hlt2 : 1 % p < p := Nat.mod_lt 1 hp_pos
          have heqZ : ((powMod p a (2 * m + 1) : ℕ) : ZMod p) = ((1 % p : ℕ) : ZMod p) := by
            rw [powMod_of_ne_zero hp_ne, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_pow, hpos1,
              Nat.cast_one]
          exact Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ _).mp heqZ) hlt1 hlt2
        · exact hneg1
      have h2_nr : (2 : ZMod p) ^ (4 * m + 2) = -1 := by
        have hnsq : ¬ IsSquare (2 : ZMod p) := by
          rw [ZMod.exists_sq_eq_two_iff hp_odd]; omega
        have heuler := legendreSym.eq_pow p (2 : ℤ)
        have hleg : legendreSym p 2 = -1 := by
          have hne0 : ((2 : ℤ) : ZMod p) ≠ 0 := by
            intro h0
            have h20 : (2 : ZMod p) = 0 := by simpa using h0
            exact hp_odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
              ((ZMod.natCast_eq_zero_iff 2 p).mp h20))
          rcases legendreSym.eq_one_or_neg_one p hne0 with hleg1 | hlegm1
          · exact absurd (by simpa using (legendreSym.eq_one_iff p hne0).mp hleg1) hnsq
          · exact hlegm1
        rw [hleg] at heuler
        simpa [show p / 2 = 4 * m + 2 by omega] using heuler.symm
      have h4_neg : (4 : ZMod p) ^ (2 * m + 1) = -1 := by
        rw [show (4 : ZMod p) = 2 ^ 2 by norm_num, ← pow_mul,
          show 2 * (2 * m + 1) = 4 * m + 2 by omega, h2_nr]
      set y := powMod p (4 * a) (m + 1)
      have hy_sq : (y : ZMod p) ^ 2 = 4 * (a : ZMod p) := by
        dsimp only [y]
        rw [powMod_of_ne_zero hp_ne, ZMod.natCast_mod, Nat.cast_pow, ← pow_mul,
          show (m + 1) * 2 = (2 * m + 1) + 1 by omega, pow_succ, Nat.cast_mul, Nat.cast_ofNat,
          mul_pow, h4_neg, ha_neg, neg_one_mul, neg_neg, one_mul]
      have h2mul : (2 : ZMod p) * ((y / 2 : ℕ) : ZMod p) = (y : ZMod p) := by
        rw [← Nat.cast_ofNat, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h2)]
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h0; exact hp_odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          ((ZMod.natCast_eq_zero_iff 2 p).mp h0))
      have h4eq : (4 : ZMod p) * (((y / 2 : ℕ) : ZMod p) ^ 2) = 4 * (a : ZMod p) := by
        calc (4 : ZMod p) * (((y / 2 : ℕ) : ZMod p) ^ 2)
            = ((2 : ZMod p) * ((y / 2 : ℕ) : ZMod p)) ^ 2 := by ring
          _ = (y : ZMod p) ^ 2 := by rw [h2mul]
          _ = 4 * (a : ZMod p) := hy_sq
      have h4ne : (4 : ZMod p) ≠ 0 := by
        have : (4 : ZMod p) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2ne h2ne
      exact mul_left_cancel₀ h4ne h4eq
    · -- Case 2b: a^(2m+1) ≡ -1 (mod p) and y is odd, so p + y is even.
      have ha_neg : (a : ZMod p) ^ (2 * m + 1) = -1 := by
        rcases sq_eq_one_iff.mp hsq_one with hpos1 | hneg1
        · exfalso; apply h1
          have hlt1 : powMod p a (2 * m + 1) < p := by
            rw [powMod_of_ne_zero hp_ne]; exact Nat.mod_lt _ hp_pos
          have hlt2 : 1 % p < p := Nat.mod_lt 1 hp_pos
          have heqZ : ((powMod p a (2 * m + 1) : ℕ) : ZMod p) = ((1 % p : ℕ) : ZMod p) := by
            rw [powMod_of_ne_zero hp_ne, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_pow, hpos1,
              Nat.cast_one]
          exact Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ _).mp heqZ) hlt1 hlt2
        · exact hneg1
      have h2_nr : (2 : ZMod p) ^ (4 * m + 2) = -1 := by
        have hnsq : ¬ IsSquare (2 : ZMod p) := by
          rw [ZMod.exists_sq_eq_two_iff hp_odd]; omega
        have heuler := legendreSym.eq_pow p (2 : ℤ)
        have hleg : legendreSym p 2 = -1 := by
          have hne0 : ((2 : ℤ) : ZMod p) ≠ 0 := by
            intro h0
            have h20 : (2 : ZMod p) = 0 := by simpa using h0
            exact hp_odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
              ((ZMod.natCast_eq_zero_iff 2 p).mp h20))
          rcases legendreSym.eq_one_or_neg_one p hne0 with hleg1 | hlegm1
          · exact absurd (by simpa using (legendreSym.eq_one_iff p hne0).mp hleg1) hnsq
          · exact hlegm1
        rw [hleg] at heuler
        simpa [show p / 2 = 4 * m + 2 by omega] using heuler.symm
      have h4_neg : (4 : ZMod p) ^ (2 * m + 1) = -1 := by
        rw [show (4 : ZMod p) = 2 ^ 2 by norm_num, ← pow_mul,
          show 2 * (2 * m + 1) = 4 * m + 2 by omega, h2_nr]
      set y := powMod p (4 * a) (m + 1)
      have hy_sq : (y : ZMod p) ^ 2 = 4 * (a : ZMod p) := by
        dsimp only [y]
        rw [powMod_of_ne_zero hp_ne, ZMod.natCast_mod, Nat.cast_pow, ← pow_mul,
          show (m + 1) * 2 = (2 * m + 1) + 1 by omega, pow_succ, Nat.cast_mul, Nat.cast_ofNat,
          mul_pow, h4_neg, ha_neg, neg_one_mul, neg_neg, one_mul]
      have hpy_even : 2 ∣ p + y := by omega
      have h2mul : (2 : ZMod p) * (((p + y) / 2 : ℕ) : ZMod p) = (y : ZMod p) := by
        rw [← Nat.cast_ofNat, ← Nat.cast_mul, Nat.mul_div_cancel' hpy_even, Nat.cast_add,
          ZMod.natCast_self, zero_add]
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h0; exact hp_odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          ((ZMod.natCast_eq_zero_iff 2 p).mp h0))
      have h4eq : (4 : ZMod p) * ((((p + y) / 2 : ℕ) : ZMod p) ^ 2) = 4 * (a : ZMod p) := by
        calc (4 : ZMod p) * ((((p + y) / 2 : ℕ) : ZMod p) ^ 2)
            = ((2 : ZMod p) * (((p + y) / 2 : ℕ) : ZMod p)) ^ 2 := by ring
          _ = (y : ZMod p) ^ 2 := by rw [h2mul]
          _ = 4 * (a : ZMod p) := hy_sq
      have h4ne : (4 : ZMod p) ≠ 0 := by
        have : (4 : ZMod p) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2ne h2ne
      exact mul_left_cancel₀ h4ne h4eq

/-- `pocklingtonSqrtMod` is computable in polynomial time on binary naturals. -/
theorem computableInPolyTime_pocklingtonSqrtMod :
    ComputableInPolyTime (fun x : ℕ × ℕ => pocklingtonSqrtMod x.1 x.2)
      (encPair encNat encNat) encNat := by
  let enc := encPair encNat encNat
  have hp : ComputableInPolyTime (fun x : ℕ × ℕ => x.1) enc encNat := by fun_prop
  have ha : ComputableInPolyTime (fun x : ℕ × ℕ => x.2) enc encNat := by fun_prop
  have hm : ComputableInPolyTime (fun x : ℕ × ℕ => (x.1 - 5) / 8) enc encNat :=
    ComputableInPolyTime.binary_div' (ComputableInPolyTime.binary_sub' hp (.const 5)) (.const 8)
  have hm1 : ComputableInPolyTime (fun x : ℕ × ℕ => (x.1 - 5) / 8 + 1) enc encNat :=
    ComputableInPolyTime.binary_add' hm (.const 1)
  have h2m1 : ComputableInPolyTime (fun x : ℕ × ℕ => 2 * ((x.1 - 5) / 8) + 1) enc encNat :=
    ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' (.const 2) hm) (.const 1)
  have hpow1 := computableInPolyTime_powMod hp ha h2m1
  have hpow2 := computableInPolyTime_powMod hp ha hm1
  have hy := computableInPolyTime_powMod hp (ComputableInPolyTime.binary_mul' (.const 4) ha) hm1
  unfold pocklingtonSqrtMod
  exact ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.decide_eq' hpow1 (ComputableInPolyTime.binary_mod' (.const 1) hp))
    hpow2
    (ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.binary_mod' hy (.const 2)) (.const 0))
      (ComputableInPolyTime.binary_div' hy (.const 2))
      (ComputableInPolyTime.binary_div' (ComputableInPolyTime.binary_add' hp hy) (.const 2)))

/-! ### 4. Source discrepancy witness (`corp.tex:131`) and repaired `2-RIT` progression -/

/-- **Counterexample witness (`corp.tex:131`)**: for every prime `p ≡ 5 (mod 8)`, `2` is a
quadratic non-residue modulo `p` (so `x² - 2 = 0` has NO root in `𝔽_p`), contradicting the remark
at `corp.tex:131` claiming `b ≡ 4 (mod 8)` ensures `x² - 2` splits in `𝔽_p`. -/
theorem not_isSquare_two_of_mod_eight_eq_five {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 5) :
    ¬ IsSquare (2 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [ZMod.exists_sq_eq_two_iff (by omega)]
  omega

/-- Elementary polynomial upper bound on the least odd prime absent from a list of length `k`:
among `3 ≤ q ≤ 16 * (k + 2)^2`, there are at least `k + 1` odd primes, so at least one lies
outside any list of length `k`. -/
theorem exists_odd_prime_notMem_le (L : List ℕ) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ≤ 16 * (L.length + 2) ^ 2 ∧ q ∉ L := by
  let k := L.length
  let N := 16 * (k + 2) ^ 2
  have hN4 : 4 ≤ N := by
    dsimp only [N]
    calc 4 ≤ 16 * 2 ^ 2 := by norm_num
      _ ≤ 16 * (k + 2) ^ 2 := by gcongr; omega
  -- Chebyshev's bound: π(N) ≥ N * log 2 / log N ≥ k + 2.
  have hpi : k + 2 ≤ Nat.primeCounting N := by
    have hge := Chebyshev.pi_ge_of_four_le hN4
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hsqrtN : Real.sqrt (N : ℝ) = 4 * ((k : ℝ) + 2) := by
      have hcast : (N : ℝ) = (4 * ((k : ℝ) + 2)) ^ 2 := by
        dsimp only [N]; push_cast; ring
      rw [hcast, Real.sqrt_sq (by positivity)]
    have hlogN_le : Real.log (N : ℝ) ≤ 8 * ((k : ℝ) + 2) := by
      have hsq : Real.log (N : ℝ) = 2 * Real.log (Real.sqrt (N : ℝ)) := by
        rw [Real.log_sqrt hN_pos.le]; ring
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hN_pos)
      rw [hsq, hsqrtN]
      rw [hsqrtN] at h1
      linarith
    have hreal : ((k + 2 : ℕ) : ℝ) ≤ (Nat.primeCounting N : ℝ) := by
      refine le_trans ?_ hge
      rw [le_div_iff₀ hlogN_pos]
      have hcastN : (N : ℝ) = 16 * ((k : ℝ) + 2) ^ 2 := by dsimp only [N]; push_cast; ring
      have hk2_pos : (0 : ℝ) ≤ (k : ℝ) + 2 := by positivity
      calc ((k + 2 : ℕ) : ℝ) * Real.log (N : ℝ)
          ≤ ((k : ℝ) + 2) * (8 * ((k : ℝ) + 2)) := by
            push_cast
            exact mul_le_mul_of_nonneg_left hlogN_le hk2_pos
        _ = 16 * ((k : ℝ) + 2) ^ 2 * (1 / 2) := by ring
        _ ≤ (N : ℝ) * Real.log 2 := by
            rw [← hcastN]
            exact mul_le_mul_of_nonneg_left hlog2 hN_pos.le
    exact_mod_cast hreal
  -- Count odd primes in Icc 3 N: at least π(N) - 1 ≥ k + 1 > L.toFinset.card.
  let oddPrimes : Finset ℕ := (Finset.Icc 3 N).filter Nat.Prime
  have hcard : k + 1 ≤ oddPrimes.card := by
    have hall : (Nat.primesLE N).card = Nat.primeCounting N := Nat.primesLE_card_eq_primeCounting N
    have hsub : Nat.primesLE N ⊆ insert 2 oddPrimes := by
      intro p hp
      have hp_prime := Nat.prime_of_mem_primesLE hp
      have hp_le := Nat.le_of_mem_primesLE hp
      by_cases hp2 : p = 2
      · exact Finset.mem_insert.mpr (Or.inl hp2)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by have := hp_prime.two_le; omega, hp_le⟩, hp_prime⟩))
    have hle := Finset.card_le_card hsub
    have hins := Finset.card_insert_le 2 oddPrimes
    omega
  have hlt : L.toFinset.card < oddPrimes.card := by
    have hL : L.toFinset.card ≤ k := List.toFinset_card_le L
    omega
  obtain ⟨q, hq_mem, hq_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rcases Finset.mem_filter.mp hq_mem with ⟨hq_icc, hq_prime⟩
  rcases Finset.mem_Icc.mp hq_icc with ⟨hq3, hqN⟩
  exact ⟨q, hq_prime, hq3, hqN, by simpa using hq_not⟩

/-- Deterministic primality test by trial division up to `n`, used only on small polynomial-size
candidates `q ≤ 16 * (k + 2)^2` (so its unary loop takes time polynomial in `k`). -/
def isPrimeSmall (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range n).all fun d => decide (d < 2 ∨ n % d ≠ 0)

/-- `isPrimeSmall n = true ↔ n.Prime`. -/
theorem isPrimeSmall_eq_true_iff (n : ℕ) : isPrimeSmall n = true ↔ n.Prime := by
  unfold isPrimeSmall
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hn2, hall⟩
    rw [Nat.prime_def_lt]
    refine ⟨hn2, fun m hm hdvd => ?_⟩
    have hm0 : m ≠ 0 := fun h0 => by subst h0; simp at hdvd; omega
    rcases hall m hm with hm2 | hmod
    · omega
    · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) hmod
  · intro hp
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases hd2 : d < 2
    · exact Or.inl hd2
    · right
      intro hmod
      have hdvd := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
      · omega
      · exact absurd rfl hd.ne

/-- Least odd prime `q* ∈ [3, 16 * (L.length + 2)^2]` not appearing in `L`. -/
def leastExcludedOddPrime (L : List ℕ) : ℕ :=
  ((List.range (16 * (L.length + 2) ^ 2 + 1)).find? fun q =>
    decide (3 ≤ q) && isPrimeSmall q && !L.contains q).getD 3

/-- Specification of `leastExcludedOddPrime L`: it is an odd prime `≥ 3`, bounded by
`16 * (L.length + 2)^2`, and not in `L`. -/
theorem leastExcludedOddPrime_spec (L : List ℕ) :
    (leastExcludedOddPrime L).Prime ∧ 3 ≤ leastExcludedOddPrime L ∧
    leastExcludedOddPrime L ≤ 16 * (L.length + 2) ^ 2 ∧ leastExcludedOddPrime L ∉ L := by
  obtain ⟨q₀, hq₀_p, hq₀_3, hq₀_le, hq₀_not⟩ := exists_odd_prime_notMem_le L
  let pred : ℕ → Bool := fun q => decide (3 ≤ q) && isPrimeSmall q && !L.contains q
  have hpred_q₀ : pred q₀ = true := by
    simp [pred, hq₀_3, (isPrimeSmall_eq_true_iff q₀).mpr hq₀_p, hq₀_not]
  have hsome : ((List.range (16 * (L.length + 2) ^ 2 + 1)).find? pred).isSome := by
    rw [List.find?_isSome]
    exact ⟨q₀, List.mem_range.mpr (by omega), hpred_q₀⟩
  rcases Option.isSome_iff_exists.mp hsome with ⟨q, hq⟩
  have hval : leastExcludedOddPrime L = q := by
    unfold leastExcludedOddPrime
    change ((List.range (16 * (L.length + 2) ^ 2 + 1)).find? pred).getD 3 = q
    rw [hq]; rfl
  have hmem := List.mem_of_find?_eq_some hq
  have hsat := List.find?_some hq
  rw [hval]
  simp only [pred, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    decide_eq_true_eq, isPrimeSmall_eq_true_iff] at hsat
  exact ⟨hsat.1.2, hsat.1.1, by have := List.mem_range.mp hmem; omega,
    fun hmem' => hsat.2 (List.contains_iff_mem.mpr hmem')⟩

/-- Least quadratic non-residue `r ∈ {1, ..., q - 1}` modulo an odd prime `q`, found using
the Jacobi symbol `jacobiSym r q = -1`. -/
def leastQuadNonRes (q : ℕ) : ℕ :=
  ((List.range q).find? fun r : ℕ => decide (1 ≤ r) && decide (jacobiSym (r : ℤ) q = -1)).getD 1

/-- Specification of `leastQuadNonRes q`: for any odd prime `q ≥ 3`, `1 ≤ r < q` and
`legendreSym q r = -1` (hence `r` is coprime to `q`). -/
theorem leastQuadNonRes_spec {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) :
    1 ≤ leastQuadNonRes q ∧ leastQuadNonRes q < q ∧
    (let _ : Fact q.Prime := ⟨hq⟩; legendreSym q (leastQuadNonRes q : ℤ) = -1) := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare (F := ZMod q) (by
    rw [ZMod.ringChar_zmod_n]; omega)
  have hu_ne0 : u ≠ 0 := by
    rintro rfl; exact hu ⟨0, by simp⟩
  have hr₀_pos : 1 ≤ u.val := Nat.pos_of_ne_zero fun h0 => hu_ne0 (by
    rw [← ZMod.natCast_zmod_val u, h0, Nat.cast_zero])
  have hr₀_lt : u.val < q := ZMod.val_lt u
  have hjac_u : jacobiSym (u.val : ℤ) q = -1 := by
    have hcast : ((u.val : ℤ) : ZMod q) = u := by simp
    exact ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr (by rwa [hcast])
  let pred : ℕ → Bool := fun r => decide (1 ≤ r) && decide (jacobiSym (r : ℤ) q = -1)
  have hsome : ((List.range q).find? pred).isSome := by
    rw [List.find?_isSome]
    exact ⟨u.val, List.mem_range.mpr hr₀_lt, by
      dsimp only [pred]
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨hr₀_pos, hjac_u⟩⟩
  rcases Option.isSome_iff_exists.mp hsome with ⟨r, hr⟩
  have hval : leastQuadNonRes q = r := by
    unfold leastQuadNonRes
    change ((List.range q).find? pred).getD 1 = r
    rw [hr]; rfl
  have hmem := List.mem_of_find?_eq_some hr
  have hsat := List.find?_some hr
  rw [hval]
  simp only [pred, Bool.and_eq_true, decide_eq_true_eq] at hsat
  refine ⟨hsat.1, List.mem_range.mp hmem, ?_⟩
  have hnsq : ¬ IsSquare ((r : ℤ) : ZMod q) :=
    ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp hsat.2
  have hr_ne0 : ((r : ℤ) : ZMod q) ≠ 0 := fun h0 => hnsq ⟨0, by rw [h0, mul_zero]⟩
  rcases legendreSym.eq_one_or_neg_one q hr_ne0 with h1 | hm1
  · exact absurd ((legendreSym.eq_one_iff q hr_ne0).mp h1) hnsq
  · exact hm1

/-- Deduplicate the odd elements (`a ≠ 2`) of a prime list while preserving order. -/
def oddDistinct (L : List ℕ) : List ℕ :=
  L.foldl (fun acc x => if x = 2 ∨ acc.contains x then acc else acc ++ [x]) []

/-- Specification of `oddDistinct`: every element is in `L` and `≠ 2`, every element of `L` with
`x ≠ 2` is in `oddDistinct L`, and `oddDistinct L` has no duplicates. -/
theorem oddDistinct_spec (L : List ℕ) :
    (∀ x, x ∈ oddDistinct L ↔ x ∈ L ∧ x ≠ 2) ∧ (oddDistinct L).Nodup ∧
    (oddDistinct L).length ≤ L.length := by
  suffices h : ∀ acc : List ℕ, acc.Nodup → (∀ x ∈ acc, x ≠ 2) →
      let res := L.foldl (fun acc x => if x = 2 ∨ acc.contains x then acc else acc ++ [x]) acc
      (∀ x, x ∈ res ↔ x ∈ acc ∨ (x ∈ L ∧ x ≠ 2)) ∧ res.Nodup ∧
      res.length ≤ acc.length + L.length by
    simpa [oddDistinct] using h [] List.nodup_nil (fun _ h => absurd h List.not_mem_nil)
  induction L with
  | nil =>
      intro acc hnd hne2
      simp [hnd]
  | cons a tl ih =>
      intro acc hnd hne2
      dsimp only [List.foldl_cons]
      split_ifs with hcond
      · obtain ⟨hmem, hnd', hlen⟩ := ih acc hnd hne2
        refine ⟨fun x => ?_, hnd', by rw [List.length_cons]; omega⟩
        rw [hmem]
        rcases hcond with rfl | hcont
        · simp only [List.mem_cons]; tauto
        · have ha : a ∈ acc := List.contains_iff_mem.mp hcont
          simp only [List.mem_cons]
          constructor
          · rintro (hx | ⟨hx, hx2⟩)
            · exact Or.inl hx
            · exact Or.inr ⟨Or.inr hx, hx2⟩
          · rintro (hx | ⟨rfl | hx, hx2⟩)
            · exact Or.inl hx
            · exact Or.inl ha
            · exact Or.inr ⟨hx, hx2⟩
      · push Not at hcond
        have ha_not : a ∉ acc := by simpa [List.contains_iff_mem] using hcond.2
        have hnd_next : (acc ++ [a]).Nodup := by
          rw [List.nodup_append]
          refine ⟨hnd, List.nodup_singleton a, fun x hx y hy => ?_⟩
          rw [List.mem_singleton.mp hy]
          rintro rfl
          exact ha_not hx
        have hne2_next : ∀ x ∈ acc ++ [a], x ≠ 2 := by
          intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact hne2 x h1
          · rw [List.mem_singleton.mp h2]; exact hcond.1
        obtain ⟨hmem, hnd', hlen⟩ := ih (acc ++ [a]) hnd_next hne2_next
        refine ⟨fun x => ?_, hnd', ?_⟩
        · rw [hmem]
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ((hx | rfl) | ⟨hx, hx2⟩)
            · exact Or.inl hx
            · exact Or.inr ⟨Or.inl rfl, hcond.1⟩
            · exact Or.inr ⟨Or.inr hx, hx2⟩
          · rintro (hx | ⟨rfl | hx, hx2⟩)
            · exact Or.inl (Or.inl hx)
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr ⟨hx, hx2⟩
        · rw [List.length_append, List.length_singleton] at hlen
          rw [List.length_cons]
          omega

/-- **Repaired `2-RIT` arithmetic progression**: given a list `L` of prime radicands, returns
`(residue, modulus, nonRes)` where:
- `nonRes = q*` is the least odd prime `≥ 3` not in `L`,
- `modulus = 8 * q* * ∏_{a ∈ oddDistinct L} a`,
- `residue < modulus` satisfies `residue ≡ 1 (mod 8)`, `residue ≡ r (mod q*)` (for a quadratic
  non-residue `r` mod `q*`), and `residue ≡ 1 (mod a)` for every odd `a ∈ L`. -/
def twoRITProgression (L : List ℕ) : (ℕ × ℕ) × ℕ :=
  let q := leastExcludedOddPrime L
  let r := leastQuadNonRes q
  let oddL := oddDistinct L
  let pairs : List (ℕ × ℕ) := (1, 8) :: (r, q) :: oddL.map (fun a => (1, a))
  (crtList pairs, q)

/-- Full number-theoretic specification of `twoRITProgression L`:
1. `q*` is an odd prime `3 ≤ q* ≤ 16 * (L.length + 2)^2` not in `L`.
2. `modulus = 8 * q* * (oddDistinct L).prod`, `residue < modulus`, and
   `Nat.Coprime residue modulus`.
3. For every prime `p ≡ residue [MOD modulus]`:
   - `p % 8 = 1` (hence `IsSquare (2 : ZMod p)` and `p % 4 = 1`),
   - for every `a ∈ L`, `¬ p ∣ a` and `IsSquare (a : ZMod p)`,
   - `(q* : ZMod p) ^ (p / 2) = -1` (deterministic quadratic non-residue for `sqrtMod`),
   - hence `((ModularSquareRoot.sqrtMod p a q* : ℕ) : ZMod p) ^ 2 = a` for EVERY `a ∈ L`
     (including `a = 2`!). -/
theorem twoRITProgression_spec {L : List ℕ} (hL : ∀ a ∈ L, a.Prime) :
    let res := twoRITProgression L
    let b := res.1.1
    let M := res.1.2
    let q := res.2
    q.Prime ∧ 3 ≤ q ∧ q ≤ 16 * (L.length + 2) ^ 2 ∧ q ∉ L ∧
    M = 8 * q * (oddDistinct L).prod ∧ b < M ∧ Nat.Coprime b M ∧
    ∀ p : ℕ, p.Prime → p ≡ b [MOD M] →
      p % 8 = 1 ∧
      (q : ZMod p) ^ (p / 2) = -1 ∧
      (∀ a ∈ L, ¬ p ∣ a ∧ IsSquare (a : ZMod p) ∧
        ((ModularSquareRoot.sqrtMod p a q : ℕ) : ZMod p) ^ 2 = (a : ZMod p)) := by
  dsimp only [twoRITProgression]
  set q := leastExcludedOddPrime L
  set r := leastQuadNonRes q
  set oddL := oddDistinct L
  set pairs : List (ℕ × ℕ) := (1, 8) :: (r, q) :: oddL.map (fun a => (1, a))
  obtain ⟨hq_p, hq3, hq_le, hq_not⟩ := leastExcludedOddPrime_spec L
  obtain ⟨hr1, hr_lt, hr_leg⟩ := leastQuadNonRes_spec hq_p hq3
  obtain ⟨hodd_mem, hodd_nd, _⟩ := oddDistinct_spec L
  change q ∉ L at hq_not
  change r < q at hr_lt
  have hodd_prime : ∀ a ∈ oddL, a.Prime ∧ a ≠ 2 := fun a ha =>
    ⟨hL a ((hodd_mem a).mp ha).1, ((hodd_mem a).mp ha).2⟩
  have hpairs_pos : ∀ x ∈ pairs, 0 < x.2 := by
    intro x hx
    simp only [pairs, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | rfl | ⟨a, ha, rfl⟩
    · omega
    · exact hq_p.pos
    · exact (hodd_prime a ha).1.pos
  have hpairs_cop : pairs.Pairwise fun x y => Nat.Coprime x.2 y.2 := by
    simp only [pairs, List.pairwise_cons, List.mem_cons, List.mem_map]
    refine ⟨?_, ?_, ?_⟩
    · rintro y (rfl | ⟨a, ha, rfl⟩)
      · exact (Nat.coprime_two_left.mpr (hq_p.odd_of_ne_two (by omega))).pow_left 3
      · exact (Nat.coprime_two_left.mpr
          ((hodd_prime a ha).1.odd_of_ne_two (hodd_prime a ha).2)).pow_left 3
    · rintro y ⟨a, ha, rfl⟩
      have hne : q ≠ a := fun h => hq_not (by rw [h]; exact ((hodd_mem a).mp ha).1)
      exact (Nat.coprime_primes hq_p (hodd_prime a ha).1).mpr hne
    · rw [List.pairwise_map]
      exact hodd_nd.imp_of_mem fun {a b} ha hb hab =>
        (Nat.coprime_primes (hodd_prime a ha).1 (hodd_prime b hb).1).mpr hab
  obtain ⟨hM, hb_lt, hb_cong⟩ := crtList_spec pairs hpairs_pos hpairs_cop
  have hM_eq : (crtList pairs).2 = 8 * q * oddL.prod := by
    rw [hM]
    simp only [pairs, List.map_cons, List.prod_cons, List.map_map, Function.comp_def, List.map_id',
      mul_assoc]
  have hcop_modEq : ∀ {x y m : ℕ}, x ≡ y [MOD m] → Nat.Coprime y m → Nat.Coprime x m := by
    intro x y m hxy hy
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hxy, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hy
  have hb_cop : Nat.Coprime (crtList pairs).1 (crtList pairs).2 := by
    rw [hM_eq]
    have h8 : Nat.Coprime (crtList pairs).1 8 :=
      hcop_modEq (hb_cong (1, 8) (by simp [pairs])) (Nat.coprime_one_left 8)
    have hq_c : Nat.Coprime (crtList pairs).1 q := by
      have hc := hb_cong (r, q) (by simp [pairs])
      have hr_cop : Nat.Coprime r q := (hq_p.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt hr1 hr_lt)).symm
      exact hcop_modEq hc hr_cop
    have hodd_c : Nat.Coprime (crtList pairs).1 oddL.prod := by
      have hall : ∀ a ∈ oddL, Nat.Coprime (crtList pairs).1 a := fun a ha =>
        hcop_modEq (hb_cong (1, a) (by simp [pairs, ha])) (Nat.coprime_one_left a)
      suffices ∀ l : List ℕ, (∀ a ∈ l, Nat.Coprime (crtList pairs).1 a) →
          Nat.Coprime (crtList pairs).1 l.prod from this oddL hall
      intro l
      induction l with
      | nil => intro _; simp
      | cons a tl ihtl =>
          intro h
          simp only [List.prod_cons]
          exact (h a (List.mem_cons_self ..)).mul_right
            (ihtl fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact (h8.mul_right hq_c).mul_right hodd_c
  refine ⟨hq_p, hq3, hq_le, hq_not, hM_eq, hb_lt, hb_cop, ?_⟩
  intro p hp hp_mod
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq_p⟩
  have hp8 : p % 8 = 1 := by
    have hd8 : 8 ∣ (crtList pairs).2 := by rw [hM_eq]; exact ⟨q * oddL.prod, by ring⟩
    have hc := (hp_mod.of_dvd hd8).trans (hb_cong (1, 8) (by simp [pairs]))
    simpa [Nat.ModEq] using hc
  have hp4 : p % 4 = 1 := by omega
  have hp_ne2 : p ≠ 2 := by omega
  have hp_mod_q : p ≡ r [MOD q] := by
    have hdq : q ∣ (crtList pairs).2 := by rw [hM_eq]; exact ⟨8 * oddL.prod, by ring⟩
    exact (hp_mod.of_dvd hdq).trans (hb_cong (r, q) (by simp [pairs]))
  have hq_leg_p : legendreSym p (q : ℤ) = -1 := by
    rw [← legendreSym.quadratic_reciprocity_one_mod_four hp4 (by omega : q ≠ 2)]
    rw [legendreSym.mod q (p : ℤ), show (p : ℤ) % (q : ℤ) = ((p % q : ℕ) : ℤ) by omega]
    have hmod_eq : (p % q : ℕ) = r := by
      rw [← Nat.mod_eq_of_lt hr_lt]; exact hp_mod_q
    rw [hmod_eq]
    exact hr_leg
  have hq_euler : (q : ZMod p) ^ (p / 2) = -1 := by
    have he := legendreSym.eq_pow p (q : ℤ)
    rw [hq_leg_p] at he
    simpa using he.symm
  refine ⟨hp8, hq_euler, fun a ha => ?_⟩
  by_cases ha2 : a = 2
  · subst ha2
    have hndvd : ¬ p ∣ 2 := fun h => hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    have hsq2 : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff hp_ne2).mpr (Or.inl hp8)
    exact ⟨hndvd, hsq2, ModularSquareRoot.sqrtMod_sq hp hsq2 (Or.inr hq_euler)⟩
  · have ha_odd : a ∈ oddL := (hodd_mem a).mpr ⟨ha, ha2⟩
    have ha_prime : a.Prime := hL a ha
    have : Fact a.Prime := ⟨ha_prime⟩
    have hda : a ∣ (crtList pairs).2 := by
      rw [hM_eq]
      exact dvd_mul_of_dvd_right (List.dvd_prod ha_odd) _
    have hp_mod_a : p ≡ 1 [MOD a] :=
      (hp_mod.of_dvd hda).trans (hb_cong (1, a) (by simp [pairs, ha_odd]))
    have hndvd : ¬ p ∣ a := by
      intro hd
      have hpa : p = a := (Nat.prime_dvd_prime_iff_eq hp ha_prime).mp hd
      subst hpa
      have h01 : 0 = 1 % p := by simpa [Nat.ModEq] using hp_mod_a
      rw [Nat.mod_eq_of_lt hp.one_lt] at h01
      omega
    have ha_leg_p : legendreSym p (a : ℤ) = 1 := by
      rw [← legendreSym.quadratic_reciprocity_one_mod_four hp4 ha2]
      have hmod1 : (p : ℤ) % (a : ℤ) = 1 := by
        have h1 : p % a = 1 := by rw [← Nat.mod_eq_of_lt ha_prime.one_lt]; exact hp_mod_a
        omega
      rw [legendreSym.mod a (p : ℤ), hmod1, legendreSym.at_one]
    have ha_ne0 : ((a : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have hpa : p = a := (Nat.prime_dvd_prime_iff_eq hp ha_prime).mp hd
      exact hndvd (hpa ▸ dvd_refl p)
    have hsq_a : IsSquare (a : ZMod p) := by
      simpa using (legendreSym.eq_one_iff p ha_ne0).mp ha_leg_p
    exact ⟨hndvd, hsq_a, ModularSquareRoot.sqrtMod_sq hp hsq_a (Or.inr hq_euler)⟩

/-- `isPrimeSmall` is computable in polynomial time on unary naturals. -/
private lemma computableInPolyTime_isPrimeSmall :
    ComputableInPolyTime isPrimeSmall encUnary encBool := by
  have hge2 : ComputableInPolyTime (fun n : ℕ => decide (2 ≤ n)) encUnary encBool := by fun_prop
  have hrange : ComputableInPolyTime List.range encUnary (encList encUnary) := by fun_prop
  have htest : ComputableInPolyTime
      (fun p : ℕ × ℕ => decide (p.2 < 2 ∨ p.1 % p.2 ≠ 0))
      (encPair encUnary encUnary) encBool := by
    have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst _ _)
    have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
    have hlt2 : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 < 2))
        (encPair encUnary encUnary) encBool := by fun_prop
    have hmod0 : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 % p.2 = 0))
        (encPair encUnary encUnary) encBool :=
      ComputableInPolyTime.decide_eq' (ComputableInPolyTime.binary_mod' h1 h2) (.const 0)
    have hcomb := ComputableInPolyTime.bool_or' hlt2
      (ComputableInPolyTime.bool_not.comp hmod0)
    convert hcomb using 1
    funext ⟨n, d⟩; cases h1 : decide (d < 2) <;> cases h2 : decide (n % d = 0) <;> simp_all
  have hall : ComputableInPolyTime
      (fun n : ℕ => (List.range n).all fun d => decide (d < 2 ∨ n % d ≠ 0))
      encUnary encBool := by
    have hneg := ComputableInPolyTime.findWith
      (ComputableInPolyTime.bool_not.comp htest) ComputableInPolyTime.id' hrange
    have hres := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.optionIsSome hneg)
    convert hres using 1
    funext n
    dsimp only [Function.comp_def]
    cases hfind : (List.range n).find? (fun d => !decide (d < 2 ∨ n % d ≠ 0)) with
    | none =>
        have hall' := List.find?_eq_none.mp hfind
        have hall_true : ((List.range n).all fun d => decide (d < 2 ∨ n % d ≠ 0)) = true := by
          rw [List.all_eq_true]
          intro d hd
          have hnd := hall' d hd
          cases hdec : decide (d < 2 ∨ n % d ≠ 0)
          · exfalso; rw [hdec] at hnd; exact hnd rfl
          · rfl
        rw [hall_true]; rfl
    | some d =>
        have hmem := List.mem_of_find?_eq_some hfind
        have hsat := List.find?_some hfind
        have hall_false : ((List.range n).all fun d => decide (d < 2 ∨ n % d ≠ 0)) = false := by
          rw [Bool.eq_false_iff]
          intro h
          rw [List.all_eq_true] at h
          have hd_true := h d hmem
          rw [hd_true] at hsat
          exact Bool.noConfusion hsat
        rw [hall_false]; rfl
  unfold isPrimeSmall
  exact ComputableInPolyTime.bool_and' hge2 hall

/-- Membership test `L.contains x` is computable in polynomial time on
`(encList encNat, encNat)`. -/
private lemma computableInPolyTime_listContainsNat :
    ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.contains p.2)
      (encPair (encList encNat) encNat) encBool := by
  have hf := ComputableInPolyTime.findWith
    (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd encNat encNat)
      (ComputableInPolyTime.fst encNat encNat))
    (ComputableInPolyTime.snd (encList encNat) encNat)
    (ComputableInPolyTime.fst (encList encNat) encNat)
  have hsome := ComputableInPolyTime.optionIsSome hf
  convert hsome using 1
  funext ⟨L, x⟩
  dsimp only
  cases h : (L.find? (fun y => decide (y = x))).isSome with
  | true =>
      rcases List.find?_isSome.mp h with ⟨y, hy, heq⟩
      rw [decide_eq_true_eq] at heq
      subst heq
      exact List.contains_iff_mem.mpr hy
  | false =>
      rw [Bool.eq_false_iff]
      intro hmem
      rw [List.contains_iff_mem] at hmem
      have htrue : (L.find? (fun y => decide (y = x))).isSome = true :=
        List.find?_isSome.mpr ⟨x, hmem, by simp⟩
      rw [htrue] at h
      exact Bool.noConfusion h

/-- `leastExcludedOddPrime` is computable in polynomial time with unary output. -/
private lemma computableInPolyTime_leastExcludedOddPrime_unary :
    ComputableInPolyTime leastExcludedOddPrime (encList encNat) encUnary := by
  have hlen : ComputableInPolyTime (fun L : List ℕ => L.length) (encList encNat) encUnary := by
    fun_prop
  have hbound : ComputableInPolyTime
      (fun L : List ℕ => 16 * (L.length + 2) ^ 2 + 1) (encList encNat) encUnary := by
    have hl2 := ComputableInPolyTime.unary_add' hlen (.const 2)
    have hsq := ComputableInPolyTime.unary_mul' hl2 hl2
    have h16 := ComputableInPolyTime.unary_mul' (.const 16) hsq
    have h1 := ComputableInPolyTime.unary_add' h16 (.const 1)
    convert h1 using 1; funext L; ring
  have hrange := ComputableInPolyTime.unary_range' hbound
  have htest : ComputableInPolyTime
      (fun p : List ℕ × ℕ => decide (3 ≤ p.2) && isPrimeSmall p.2 && !p.1.contains p.2)
      (encPair (encList encNat) encUnary) encBool := by
    have hge3 : ComputableInPolyTime (fun p : List ℕ × ℕ => decide (3 ≤ p.2))
        (encPair (encList encNat) encUnary) encBool := by fun_prop
    have hpr := computableInPolyTime_isPrimeSmall.comp
      (ComputableInPolyTime.snd (encList encNat) encUnary)
    have hq_bin : ComputableInPolyTime (fun p : List ℕ × ℕ => p.2)
        (encPair (encList encNat) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
    have hcont := computableInPolyTime_listContainsNat.comp
      ((ComputableInPolyTime.fst (encList encNat) encUnary).prod hq_bin)
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' hge3 hpr)
      (ComputableInPolyTime.bool_not.comp hcont)
  have hfind := ComputableInPolyTime.findWith htest ComputableInPolyTime.id' hrange
  unfold leastExcludedOddPrime
  exact ComputableInPolyTime.optionGetDWithInput hfind (.const 3)

/-- `leastQuadNonRes` is computable in polynomial time from unary `q` to binary `r`. -/
private lemma computableInPolyTime_leastQuadNonRes :
    ComputableInPolyTime leastQuadNonRes encUnary encNat := by
  have hrange : ComputableInPolyTime List.range encUnary (encList encUnary) := by fun_prop
  have htest : ComputableInPolyTime
      (fun p : ℕ × ℕ => decide (1 ≤ p.2) && decide (jacobiSym (p.2 : ℤ) p.1 = -1))
      (encPair encUnary encUnary) encBool := by
    have hge1 : ComputableInPolyTime (fun p : ℕ × ℕ => decide (1 ≤ p.2))
        (encPair encUnary encUnary) encBool := by fun_prop
    have hq := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.fst encUnary encUnary)
    have hr := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.snd encUnary encUnary)
    have hjac := ComputableInPolyTime.binary_jacobiSym' hr hq
    have heq := ComputableInPolyTime.decide_eq' hjac (.const (-1))
    exact ComputableInPolyTime.bool_and' hge1 heq
  have hfind := ComputableInPolyTime.findWith htest ComputableInPolyTime.id' hrange
  have hres_u := ComputableInPolyTime.optionGetDWithInput hfind (.const 1)
  exact ComputableInPolyTime.unary_to_binary.comp hres_u

/-- `oddDistinct` is computable in polynomial time on `encList encNat`. -/
private lemma computableInPolyTime_oddDistinct :
    ComputableInPolyTime oddDistinct (encList encNat) (encList encNat) := by
  let step : List ℕ → ℕ → List ℕ :=
    fun acc x => if x = 2 ∨ acc.contains x then acc else acc ++ [x]
  have hstep : ComputableInPolyTime (fun p : List ℕ × ℕ => step p.1 p.2)
      (encPair (encList encNat) encNat) (encList encNat) := by
    have hacc := ComputableInPolyTime.fst (encList encNat) encNat
    have hx := ComputableInPolyTime.snd (encList encNat) encNat
    have heq2 := ComputableInPolyTime.decide_eq' hx (.const 2)
    have hcond := ComputableInPolyTime.bool_or' heq2 computableInPolyTime_listContainsNat
    have happ := ComputableInPolyTime.listAppend' hacc
      ((ComputableInPolyTime.cons encNat).comp (hx.prod (.const [])))
    have hcomb := ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' hcond (.const true)) hacc happ
    convert hcomb using 1
    funext ⟨acc, x⟩
    dsimp only [step]
    by_cases h1 : x = 2
    · simp [h1]
    · cases h2 : acc.contains x
      · simp [h1]
      · simp [h1]
  unfold oddDistinct
  refine (ComputableInPolyTime.foldl_spec
    (list := id) (init := fun _ => []) (step := step)
    ComputableInPolyTime.id' (.const []) hstep
    (invariant := fun _ consumed acc =>
      (encList encNat acc).length ≤ (encList encNat consumed).length)
    (fun _ => by simp)
    (fun _ consumed acc x _ hinv => by
      dsimp only [step]
      rw [encList_append, List.length_append]
      split_ifs
      · omega
      · rw [encList_append, List.length_append]
        omega)
    (size := fun L => (encList encNat L).length)
    PolyBounded.self
    (fun L consumed acc hpref hinv => by
      rcases hpref with ⟨rest, rfl⟩
      rw [encList_append, List.length_append]
      omega)).1

/-- `twoRITProgression` is computable in polynomial time on `encList encNat`. -/
theorem computableInPolyTime_twoRITProgression :
    ComputableInPolyTime twoRITProgression (encList encNat)
      (encPair (encPair encNat encNat) encNat) := by
  have hq_unary := computableInPolyTime_leastExcludedOddPrime_unary
  have hq_bin : ComputableInPolyTime leastExcludedOddPrime (encList encNat) encNat :=
    ComputableInPolyTime.unary_to_binary.comp hq_unary
  have hr_bin : ComputableInPolyTime (fun L => leastQuadNonRes (leastExcludedOddPrime L))
      (encList encNat) encNat := computableInPolyTime_leastQuadNonRes.comp hq_unary
  have hmap : ComputableInPolyTime (fun L : List ℕ => (oddDistinct L).map (fun a => (1, a)))
      (encList encNat) (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.mapWith
      ((ComputableInPolyTime.const (1 : ℕ)).prod (ComputableInPolyTime.snd encNat encNat))
      (.const 0) computableInPolyTime_oddDistinct
  have hc1 := (ComputableInPolyTime.cons (encPair encNat encNat)).comp
    ((hr_bin.prod hq_bin).prod hmap)
  have hpairs := (ComputableInPolyTime.cons (encPair encNat encNat)).comp
    ((ComputableInPolyTime.const (1, 8)).prod hc1)
  unfold twoRITProgression
  exact (computableInPolyTime_crtList.comp hpairs).prod hq_bin

end Papers.arxiv_2202_07961

end
