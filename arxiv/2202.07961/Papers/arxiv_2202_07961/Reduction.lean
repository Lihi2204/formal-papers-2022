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

public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2202_07961.FactorRefinement

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.EncLen

/-!
# Appendix A: Polynomial-Time Reduction of RIT to Coprime Irreducible Radicals (`arXiv:2202.07961`)

This module formalizes the circuit-substitution reduction of Appendix A (`appendix_reduction.tex`)
of N. Balaji, K. Nosan, M. Shirmohammadi, and J. Worrell, *"Identity Testing for Radical
Expressions"* (`arXiv:2202.07961`), reducing any `RITInstance` to an equivalent `RITInstance`
satisfying `CoprimeRITSpec` (positive pairwise coprime radicands with `X ^ d_i - a_i` irreducible
over `ℚ`), building on `FactorRefinement.lean`:

- **Repeated-squaring power subcircuit** (`powCircuitCode`, `powCircuitCode_spec`).
- **Serialized Appendix A reduction** (`ritReductionRaw`, `ritReductionRaw_spec`).
- **Typed `RITInstance` reduction** (`ritReduction`, `ritReduction_coprime`, `ritReduction_iff`).

All declarations live in `namespace Papers.arxiv_2202_07961` under standard Lean axioms.
-/

public section

open Cslib Cslib.Circuits Cslib.Complexity Turing.MultiTapeTM Polynomial
open scoped NumberField

namespace Papers.arxiv_2202_07961

/-! ### 1. Repeated-squaring power subcircuit (`powCircuitCode`) -/

/-- Append repeated-squaring multiplication gates to compute `wire ^ exp` given an existing wire
index `baseWire` and a wire `oneWire` holding `1`. Returns `(newGates, resultWire)`. -/
@[expose] def powCircuitCode (nextWire oneWire baseWire exp : ℕ) :
    List (ArithOp ℤ × List ℕ) × ℕ :=
  let bits := exp.bits
  let st := bits.foldl
    (fun (acc : List (ArithOp ℤ × List ℕ) × ℕ × ℕ × ℕ) (b : Bool) =>
      let gates := acc.1
      let nw := acc.2.1
      let resW := acc.2.2.1
      let sqW := acc.2.2.2
      if b then
        let gMul : ArithOp ℤ × List ℕ := (.mul, [resW, sqW])
        let resW' := nw
        let gSq : ArithOp ℤ × List ℕ := (.mul, [sqW, sqW])
        let sqW' := nw + 1
        (gates ++ [gMul, gSq], nw + 2, resW', sqW')
      else
        let gSq : ArithOp ℤ × List ℕ := (.mul, [sqW, sqW])
        let sqW' := nw
        (gates ++ [gSq], nw + 1, resW, sqW'))
    ([], nextWire, oneWire, baseWire)
  (st.1, st.2.2.1)

private lemma isCodeFrom_singleton {σ : Signature} {n k : ℕ} {g : σ.Op × List ℕ} :
    Program.IsCodeFrom σ n k [g] ↔ g.2.length = σ.Arity g.1 ∧ ∀ i ∈ g.2, i < n + k := by
  rw [Program.isCodeFrom_cons]
  exact and_iff_left (Program.isCodeFrom_nil _)

/-- Interpret a little-endian bit list as a natural number (inverse of `Nat.bits`). -/
private def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * bitsToNat bs

private lemma bitsToNat_bits (n : ℕ) : bitsToNat n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => simp [bitsToNat]
  | bit b n ih =>
      by_cases h : b = false ∧ n = 0
      · rcases h with ⟨rfl, rfl⟩; simp [bitsToNat]
      · rw [Nat.bits_append_bit n b (fun hn => by cases b <;> simp_all)]
        simp only [bitsToNat, ih, Nat.bit]
        cases b
        · simp
        · simp; ring

/-- Correctness of `powCircuitCode`: appending its gates evaluates `resultWire` to `baseVal ^ exp`
in any commutative ring `R`, and preserves well-formedness `Program.IsCodeFrom`. -/
private lemma powCircuitCode_spec {R : Type*} [CommRing R] (n nextWire oneWire baseWire exp : ℕ)
    (hnext : n ≤ nextWire) (hone : oneWire < nextWire) (hbase : baseWire < nextWire)
    (vals : List R) (hlen : vals.length = nextWire)
    (hv1 : vals.getD oneWire 0 = 1) :
    let res := powCircuitCode nextWire oneWire baseWire exp
    Program.IsCodeFrom (arithSignature ℤ) n (nextWire - n) res.1 ∧
    res.2 < nextWire + res.1.length ∧
    res.1.length ≤ 2 * exp.bits.length ∧
    (evalCode (arithInterpretationWith ℤ (Int.cast : ℤ → R)) 0 vals res.1).getD res.2 0 =
      (vals.getD baseWire 0) ^ exp := by
  let I := arithInterpretationWith ℤ (Int.cast : ℤ → R)
  let step : (List (ArithOp ℤ × List ℕ) × ℕ × ℕ × ℕ) → Bool →
      (List (ArithOp ℤ × List ℕ) × ℕ × ℕ × ℕ) := fun acc b =>
    let gates := acc.1; let nw := acc.2.1; let resW := acc.2.2.1; let sqW := acc.2.2.2
    if b then
      (gates ++ [(.mul, [resW, sqW]), (.mul, [sqW, sqW])], nw + 2, nw, nw + 1)
    else
      (gates ++ [(.mul, [sqW, sqW])], nw + 1, resW, nw)
  suffices hbits : ∀ (bs : List Bool),
      let st := bs.foldl step ([], nextWire, oneWire, baseWire)
      st.2.1 = nextWire + st.1.length ∧
      Program.IsCodeFrom (arithSignature ℤ) n (nextWire - n) st.1 ∧
      st.2.2.1 < st.2.1 ∧ st.2.2.2 < st.2.1 ∧
      st.1.length ≤ 2 * bs.length ∧
      (evalCode I 0 vals st.1).getD st.2.2.1 0 = (vals.getD baseWire 0) ^ (bitsToNat bs) ∧
      (evalCode I 0 vals st.1).getD st.2.2.2 0 = (vals.getD baseWire 0) ^ (2 ^ bs.length) by
    have h := hbits exp.bits
    rw [bitsToNat_bits] at h
    unfold powCircuitCode
    dsimp only
    exact ⟨h.2.1, by rw [← h.1]; exact h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  intro bs
  induction bs using List.reverseRecOn with
  | nil =>
      refine ⟨by simp, Program.isCodeFrom_nil _, hone, hbase, by simp, ?_, ?_⟩
      · rw [List.foldl_nil, evalCode_nil, hv1]; simp [bitsToNat]
      · rw [List.foldl_nil, evalCode_nil]; simp
  | append_singleton bs b ih =>
      obtain ⟨hnw, his, hres_lt, hsq_lt, hlen_le, hres_val, hsq_val⟩ := ih
      set st := bs.foldl step ([], nextWire, oneWire, baseWire)
      have hfold : (bs ++ [b]).foldl step ([], nextWire, oneWire, baseWire) = step st b := by
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hfold]
      have hlen_ev : (evalCode I 0 vals st.1).length = st.2.1 := by
        rw [length_evalCode, hlen, hnw]
      have hnw_eq : n + (nextWire - n + st.1.length) = st.2.1 := by omega
      have hofbits : bitsToNat (bs ++ [b]) = bitsToNat bs + b.toNat * 2 ^ bs.length := by
        clear hnw his hres_lt hsq_lt hlen_le hres_val hsq_val hfold hlen_ev hnw_eq st
        induction bs with
        | nil => cases b <;> simp [bitsToNat]
        | cons a tl iht =>
            simp only [List.cons_append, bitsToNat, iht, List.length_cons, pow_succ]
            cases a <;> cases b <;> simp <;> ring
      cases b with
      | false =>
          dsimp only [step]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hgate_ok : Program.IsCodeFrom (arithSignature ℤ) n (nextWire - n)
              (st.1 ++ [(.mul, [st.2.2.2, st.2.2.2])]) := by
            rw [Program.isCodeFrom_append]
            refine ⟨his, ?_⟩
            rw [isCodeFrom_singleton]
            refine ⟨rfl, fun w hw => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl <;> omega
          have hev_sq :
              (evalCode I 0 vals (st.1 ++ [(.mul, [st.2.2.2, st.2.2.2])])).getD st.2.1 0 =
              (vals.getD baseWire 0) ^ (2 ^ (bs ++ [false]).length) := by
            rw [evalCode_append_singleton, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by rw [hlen_ev]), hlen_ev, Nat.sub_self]
            simp only [List.getElem?_cons_zero, Option.getD_some, I, arithInterpretationWith,
              Fin.val_zero, Fin.val_one, List.getElem?_cons_succ, Option.elim_some,
              List.length_append, List.length_singleton, pow_succ]
            change (evalCode I 0 vals st.1).getD st.2.2.2 0 *
                (evalCode I 0 vals st.1).getD st.2.2.2 0 = _
            rw [hsq_val, ← pow_add, mul_two]
          have hev_res :
              (evalCode I 0 vals (st.1 ++ [(.mul, [st.2.2.2, st.2.2.2])])).getD st.2.2.1 0 =
              (vals.getD baseWire 0) ^ (bitsToNat (bs ++ [false])) := by
            rw [evalCode_append_singleton, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by rw [hlen_ev]; exact hres_lt),
              ← List.getD_eq_getElem?_getD, hres_val, hofbits]
            simp
          exact ⟨by simp [hnw]; omega, hgate_ok, by omega, by omega, by simp; omega,
            hev_res, hev_sq⟩
      | true =>
          dsimp only [step]
          simp only [↓reduceIte]
          have hsplit : st.1 ++ [(.mul, [st.2.2.1, st.2.2.2]), (.mul, [st.2.2.2, st.2.2.2])] =
              (st.1 ++ [(.mul, [st.2.2.1, st.2.2.2])]) ++ [(.mul, [st.2.2.2, st.2.2.2])] := by
            simp
          have hgate1 : Program.IsCodeFrom (arithSignature ℤ) n (nextWire - n)
              (st.1 ++ [(.mul, [st.2.2.1, st.2.2.2])]) := by
            rw [Program.isCodeFrom_append]
            refine ⟨his, ?_⟩
            rw [isCodeFrom_singleton]
            refine ⟨rfl, fun w hw => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl <;> omega
          have hgate2 : Program.IsCodeFrom (arithSignature ℤ) n (nextWire - n)
              (st.1 ++ [(.mul, [st.2.2.1, st.2.2.2]), (.mul, [st.2.2.2, st.2.2.2])]) := by
            rw [hsplit, Program.isCodeFrom_append]
            refine ⟨hgate1, ?_⟩
            rw [isCodeFrom_singleton]
            refine ⟨rfl, fun w hw => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl <;> (simp; omega)
          have hlen1 : (evalCode I 0 vals (st.1 ++ [(.mul, [st.2.2.1, st.2.2.2])])).length =
              st.2.1 + 1 := by
            rw [length_evalCode, hlen]; simp [hnw]; omega
          have hev_mul : (evalCode I 0 vals (st.1 ++ [(.mul, [st.2.2.1,
            st.2.2.2])])).getD st.2.1 0 =
              (vals.getD baseWire 0) ^ (bitsToNat (bs ++ [true])) := by
            rw [evalCode_append_singleton, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by rw [hlen_ev]), hlen_ev, Nat.sub_self]
            simp only [List.getElem?_cons_zero, Option.getD_some, I, arithInterpretationWith,
              Fin.val_zero, Fin.val_one, List.getElem?_cons_succ, Option.elim_some]
            change (evalCode I 0 vals st.1).getD st.2.2.1 0 *
                (evalCode I 0 vals st.1).getD st.2.2.2 0 = _
            rw [hres_val, hsq_val, hofbits, Bool.toNat_true, one_mul, pow_add]
          have hev_res :
              (evalCode I 0 vals
                (st.1 ++ [(.mul, [st.2.2.1, st.2.2.2]), (.mul, [st.2.2.2, st.2.2.2])])).getD
                  st.2.1 0 =
              (vals.getD baseWire 0) ^ (bitsToNat (bs ++ [true])) := by
            rw [hsplit, evalCode_append_singleton, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by rw [hlen1]; omega), ← List.getD_eq_getElem?_getD]
            exact hev_mul
          have hev_sq :
              (evalCode I 0 vals
                (st.1 ++ [(.mul, [st.2.2.1, st.2.2.2]), (.mul, [st.2.2.2, st.2.2.2])])).getD
                  (st.2.1 + 1) 0 =
              (vals.getD baseWire 0) ^ (2 ^ (bs ++ [true]).length) := by
            rw [hsplit, evalCode_append_singleton, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by rw [hlen1]), hlen1, Nat.sub_self]
            have hsq_prev :
                (evalCode I 0 vals (st.1 ++ [(.mul, [st.2.2.1, st.2.2.2])])).getD st.2.2.2 0 =
                (vals.getD baseWire 0) ^ (2 ^ bs.length) := by
              rw [evalCode_append_singleton, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by rw [hlen_ev]; exact hsq_lt),
                ← List.getD_eq_getElem?_getD, hsq_val]
            simp only [List.getElem?_cons_zero, Option.getD_some, I, arithInterpretationWith,
              Fin.val_zero, Fin.val_one, List.getElem?_cons_succ, Option.elim_some,
              List.length_append, List.length_singleton, pow_succ]
            change (evalCode I 0 vals (st.1 ++ [(.mul, [st.2.2.1, st.2.2.2])])).getD st.2.2.2 0 *
                (evalCode I 0 vals (st.1 ++ [(.mul, [st.2.2.1, st.2.2.2])])).getD st.2.2.2 0 = _
            rw [hsq_prev, ← pow_add, mul_two]
          exact ⟨by simp [hnw]; omega, hgate2, by omega, by omega, by simp; omega,
            hev_res, hev_sq⟩

/-! ### 2. Serialized Appendix A reduction (`ritReductionRaw`) and `ritReduction` -/

/-- Serialized Appendix A reduction operating on raw circuit data
`((k, (gates, outs)), (aList, dList))`:
1. Computes `B := factorRefinement aList`, then `(n_j, g_j) := extractPerfectPower m_j`.
2. For each `j < ℓ`, computes `t_j := lcm_i (d_i / gcd(d_i, e_{ij}))` where
   `e_{ij} = v_{m_j}(a_i) * g_j`.
3. Builds a prefix subcircuit computing each original input `x_i = a_i^(1/d_i)` as a product of an
   integer constant `K_i = ∏ n_j^(e_{ij} / d_i)` and repeated-squaring powers
   `y_j^((e_{ij} % d_i) * t_j / d_i)`.
4. Appends the gates of `C` with input wires remapped to the `x_i` wires and gate wires shifted. -/
@[expose] def ritReductionRaw
    (raw : (ℕ × (List (ArithOp ℤ × List ℕ) × List ℕ)) × (List ℕ × List ℕ)) :
    (ℕ × (List (ArithOp ℤ × List ℕ) × List ℕ)) × (List ℕ × List ℕ) :=
  let k := raw.1.1
  let origGates := raw.1.2.1
  let origOuts := raw.1.2.2
  let aList := raw.2.1
  let dList := raw.2.2
  let B := factorRefinement aList
  let ngList := B.map extractPerfectPower
  let nList := ngList.map Prod.fst
  let gList := ngList.map Prod.snd
  let ell := B.length
  let adList := aList.zip dList
  let tList : List ℕ :=
    (B.zip gList).map fun mg =>
      adList.foldl (fun acc ad =>
        if ad.1 < 2 ∨ ad.2 = 0 then acc
        else
          let eij := natValuation ad.1 mg.1 * mg.2
          let denom := ad.2 / Nat.gcd ad.2 eij
          Nat.lcm acc denom) 1
  let initGates : List (ArithOp ℤ × List ℕ) := [(.const 0, []), (.const 1, [])]
  let zeroWire := ell
  let oneWire := ell + 1
  let built : List (ArithOp ℤ × List ℕ) × List ℕ :=
    adList.foldl (fun (st : List (ArithOp ℤ × List ℕ) × List ℕ) (ad : ℕ × ℕ) =>
      let gates := st.1
      let xWires := st.2
      if ad.1 = 0 then
        (gates, xWires ++ [zeroWire])
      else if ad.1 = 1 ∨ ad.2 = 0 then
        (gates, xWires ++ [oneWire])
      else
        let initK : ℕ :=
          ((B.zip ngList).foldl (fun acc bng =>
            let eij := natValuation ad.1 bng.1 * bng.2.2
            acc * cappedPow ad.1 bng.2.1 (eij / ad.2)) 1)
        let kWire := ell + gates.length
        let gates1 := gates ++ [(.const (initK : ℤ), [])]
        let res :=
          (((B.zip gList).zip tList).zipIdx).foldl
            (fun (acc : List (ArithOp ℤ × List ℕ) × ℕ) (item : ((ℕ × ℕ) × ℕ) × ℕ) =>
              let curGates := acc.1
              let curWire := acc.2
              let m_j := item.1.1.1
              let g_j := item.1.1.2
              let t_j := item.1.2
              let j := item.2
              let eij := natValuation ad.1 m_j * g_j
              let remij := (eij % ad.2) * t_j / ad.2
              if remij = 0 then
                (curGates, curWire)
              else
                let nw := ell + curGates.length
                let pRes := powCircuitCode nw oneWire j remij
                let mulW := nw + pRes.1.length
                (curGates ++ pRes.1 ++ [(.mul, [curWire, pRes.2])], mulW))
            (gates1, kWire)
        (res.1, xWires ++ [res.2]))
      (initGates, [])
  let prefixGates := built.1
  let xWires := built.2
  let offset := ell + prefixGates.length
  let remapWire (w : ℕ) : ℕ :=
    if w < k then xWires.getD w zeroWire else offset + (w - k)
  let shiftedGates := origGates.map fun g => (g.1, g.2.map remapWire)
  let newGates := prefixGates ++ shiftedGates
  let newOuts := origOuts.map remapWire
  ((ell, (newGates, newOuts)), (nList, tList))

/-- Helper: `ritReductionRaw` produces well-formed circuit codes, positive pairwise coprime
radicands with irreducible binomials, and preserves circuit evaluation on real radicals. -/
theorem ritReductionRaw_spec (inst : RITInstance) :
    let raw := ((inst.numVars, inst.circuit.code),
      (List.ofFn inst.radicands, List.ofFn fun i => (inst.exponents i : ℕ)))
    let out := ritReductionRaw raw
    (Circuit.ofCode (σ := arithSignature ℤ) out.1.1 1 out.1.2).isSome ∧
    out.2.1.length = out.1.1 ∧ out.2.2.length = out.1.1 ∧
    (∀ n ∈ out.2.1, 0 < n) ∧ (∀ t ∈ out.2.2, 0 < t) ∧
    out.2.1.Pairwise Nat.Coprime ∧
    (∀ (j : Fin out.1.1),
      Irreducible (Polynomial.X ^ out.2.2.getD j.val 1 -
        Polynomial.C (out.2.1.getD j.val 1 : ℚ))) ∧
    ∀ C' : AlgebraicCircuit out.1.1,
      Circuit.ofCode (σ := arithSignature ℤ) out.1.1 1 out.1.2 = some C' →
      circuitEval C' (fun j => realRadical (out.2.2.getD j.val 1) (out.2.1.getD j.val 1)) =
        circuitEval inst.circuit
          (fun i => realRadical (inst.exponents i : ℕ) (inst.radicands i)) := by
  dsimp only [ritReductionRaw]
  set k := inst.numVars
  set aList := List.ofFn inst.radicands
  set dList := List.ofFn fun i => (inst.exponents i : ℕ)
  set B := factorRefinement aList
  set ngList := B.map extractPerfectPower
  set nList := ngList.map Prod.fst
  set gList := ngList.map Prod.snd
  set ell := B.length
  set adList := aList.zip dList
  have hB_spec := factorRefinement_spec aList
  have hB_ge2 : ∀ m ∈ B, 2 ≤ m := hB_spec.1
  have hB_cop : B.Pairwise Nat.Coprime := hB_spec.2.1
  have hB_span : ∀ a ∈ aList, 2 ≤ a → InMulSpan B a := hB_spec.2.2.2
  have hnList_len : nList.length = ell := by simp [nList, ngList, ell]
  have hgList_len : gList.length = ell := by simp [gList, ngList, ell]
  have hng_j : ∀ j (hj : j < ell),
      let m := B[j]
      let n := nList[j]'(by omega)
      let g := gList[j]'(by omega)
      2 ≤ n ∧ 1 ≤ g ∧ n ^ g = m ∧
      (∀ t : ℕ, 1 ≤ t → Irreducible (Polynomial.X ^ t - Polynomial.C (n : ℚ))) := by
    intro j hj
    have hm2 : 2 ≤ B[j] := hB_ge2 B[j] (List.getElem_mem hj)
    have hs := extractPerfectPower_spec hm2
    simp only [nList, gList, ngList, List.getElem_map]
    exact ⟨hs.1, hs.2.1, hs.2.2.2.1, hs.2.2.2.2.2⟩
  set tList : List ℕ :=
    (B.zip gList).map fun mg =>
      adList.foldl (fun acc ad =>
        if ad.1 < 2 ∨ ad.2 = 0 then acc
        else Nat.lcm acc (ad.2 / Nat.gcd ad.2 (natValuation ad.1 mg.1 * mg.2))) 1
  have htList_len : tList.length = ell := by simp [tList, ell, hgList_len]
  have htList_pos : ∀ t ∈ tList, 0 < t := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨mg, _, rfl⟩
    suffices h : ∀ (l : List (ℕ × ℕ)) (acc : ℕ), 0 < acc →
        0 < l.foldl (fun a ad =>
          if ad.1 < 2 ∨ ad.2 = 0 then a
          else Nat.lcm a (ad.2 / Nat.gcd ad.2 (natValuation ad.1 mg.1 * mg.2))) acc by
      exact h adList 1 zero_lt_one
    intro l
    induction l with
    | nil => intro acc ha; exact ha
    | cons ad tl ih =>
        intro acc ha
        simp only [List.foldl_cons]
        split_ifs with hc
        · exact ih acc ha
        · push Not at hc
          have hdpos : 0 < ad.2 := Nat.pos_of_ne_zero hc.2
          have hqpos : 0 < ad.2 / Nat.gcd ad.2 (natValuation ad.1 mg.1 * mg.2) :=
            Nat.div_pos (Nat.gcd_le_left _ hdpos) (Nat.gcd_pos_of_pos_left _ hdpos)
          exact ih _ (Nat.lcm_pos ha hqpos)
  have htList_dvd : ∀ j (hj : j < ell) (ad : ℕ × ℕ), ad ∈ adList → 2 ≤ ad.1 → 0 < ad.2 →
      let eij := natValuation ad.1 B[j] * (gList[j]'(by omega))
      (ad.2 / Nat.gcd ad.2 eij) ∣ tList[j]'(by omega) := by
    intro j hj ad had ha2 hdpos
    have hget_t : tList[j]'(by omega) =
        adList.foldl (fun acc p =>
          if p.1 < 2 ∨ p.2 = 0 then acc
          else Nat.lcm acc
            (p.2 / Nat.gcd p.2 (natValuation p.1 B[j] * (gList[j]'(by omega))))) 1 := by
      simp [tList, List.getElem_map, List.getElem_zip]
    rw [hget_t]
    suffices h : ∀ (l : List (ℕ × ℕ)) (acc : ℕ),
        acc ∣ l.foldl (fun a p =>
          if p.1 < 2 ∨ p.2 = 0 then a
          else Nat.lcm a
            (p.2 / Nat.gcd p.2 (natValuation p.1 B[j] * (gList[j]'(by omega))))) acc ∧
        ∀ p ∈ l, 2 ≤ p.1 → 0 < p.2 →
          (p.2 / Nat.gcd p.2 (natValuation p.1 B[j] * (gList[j]'(by omega)))) ∣
            l.foldl (fun a q =>
              if q.1 < 2 ∨ q.2 = 0 then a
              else Nat.lcm a
                (q.2 / Nat.gcd q.2 (natValuation q.1 B[j] * (gList[j]'(by omega))))) acc by
      exact (h adList 1).2 ad had ha2 hdpos
    intro l
    induction l with
    | nil => intro acc; exact ⟨dvd_refl _, fun _ hp => by simp at hp⟩
    | cons q tl ih =>
        intro acc
        simp only [List.foldl_cons]
        split_ifs with hc
        · obtain ⟨hd1, hd2⟩ := ih acc
          refine ⟨hd1, fun p hp hp1 hp2 => ?_⟩
          rcases List.mem_cons.mp hp with rfl | htl
          · omega
          · exact hd2 p htl hp1 hp2
        · obtain ⟨hd1, hd2⟩ := ih (Nat.lcm acc
            (q.2 / Nat.gcd q.2 (natValuation q.1 B[j] * (gList[j]'(by omega)))))
          refine ⟨dvd_trans (Nat.dvd_lcm_left _ _) hd1, fun p hp hp1 hp2 => ?_⟩
          rcases List.mem_cons.mp hp with rfl | htl
          · exact dvd_trans (Nat.dvd_lcm_right _ _) hd1
          · exact hd2 p htl hp1 hp2
  have hn_pos : ∀ n ∈ nList, 0 < n := by
    intro n hn
    rcases List.mem_iff_getElem.mp hn with ⟨j, hj, rfl⟩
    have := (hng_j j (by omega)).1
    omega
  have hn_cop : nList.Pairwise Nat.Coprime := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < ell := by omega
    have hj' : j < ell := by omega
    have hcop_B : Nat.Coprime B[i] B[j] :=
      (List.pairwise_iff_getElem.mp hB_cop) i j hi' hj' hij
    have hdi : nList[i] ∣ B[i] := by
      have hs := hng_j i hi'
      exact hs.2.2.1 ▸ dvd_pow_self _ (by have := hs.2.1; omega)
    have hdj : nList[j] ∣ B[j] := by
      have hs := hng_j j hj'
      exact hs.2.2.1 ▸ dvd_pow_self _ (by have := hs.2.1; omega)
    exact (hcop_B.coprime_dvd_left hdi).coprime_dvd_right hdj
  have hirr_all : ∀ j : Fin ell,
      Irreducible (Polynomial.X ^ tList[j.val]'(by omega) -
        Polynomial.C (nList[j.val]'(by omega) : ℚ)) := fun j =>
    (hng_j j.val j.isLt).2.2.2 _ (htList_pos _ (List.getElem_mem (by omega)))
  let yVec : Fin ell → ℝ := fun j => realRadical (tList.getD j.val 1) (nList.getD j.val 1)
  let I := arithInterpretationWith ℤ (Int.cast : ℤ → ℝ)
  let initVals : List ℝ := List.ofFn yVec
  have hinitVals_len : initVals.length = ell := by simp [initVals]
  let initGates : List (ArithOp ℤ × List ℕ) := [(.const 0, []), (.const 1, [])]
  have hinitGates_ok : Program.IsCodeFrom (arithSignature ℤ) ell 0 initGates := by
    have h1 : Program.IsCodeFrom (arithSignature ℤ) ell 0 [(.const (0 : ℤ), [])] :=
      isCodeFrom_singleton.mpr ⟨rfl, fun _ h => by simp at h⟩
    have h2 : Program.IsCodeFrom (arithSignature ℤ) ell 1 [(.const (1 : ℤ), [])] :=
      isCodeFrom_singleton.mpr ⟨rfl, fun _ h => by simp at h⟩
    exact (Program.isCodeFrom_append 0 _ _).mpr ⟨h1, h2⟩
  have hinit_ev0 : (evalCode I 0 initVals initGates).getD ell 0 = 0 := by
    simp [initGates, evalCode, evalCodeStep, I, arithInterpretationWith,
      List.getD_eq_getElem?_getD, hinitVals_len]
  have hinit_ev1 : (evalCode I 0 initVals initGates).getD (ell + 1) 0 = 1 := by
    simp [initGates, evalCode, evalCodeStep, I, arithInterpretationWith,
      List.getD_eq_getElem?_getD, hinitVals_len]
  let outerStep : (List (ArithOp ℤ × List ℕ) × List ℕ) → (ℕ × ℕ) →
      (List (ArithOp ℤ × List ℕ) × List ℕ) := fun st ad =>
    let gates := st.1; let xWires := st.2
    if ad.1 = 0 then (gates, xWires ++ [ell])
    else if ad.1 = 1 ∨ ad.2 = 0 then (gates, xWires ++ [ell + 1])
    else
      let initK : ℕ :=
        (B.zip ngList).foldl (fun acc bng =>
          let eij := natValuation ad.1 bng.1 * bng.2.2
          acc * cappedPow ad.1 bng.2.1 (eij / ad.2)) 1
      let kWire := ell + gates.length
      let gates1 := gates ++ [(.const (initK : ℤ), [])]
      let res :=
        (((B.zip gList).zip tList).zipIdx).foldl
          (fun (acc : List (ArithOp ℤ × List ℕ) × ℕ) (item : ((ℕ × ℕ) × ℕ) × ℕ) =>
            let curGates := acc.1; let curWire := acc.2
            let m_j := item.1.1.1; let g_j := item.1.1.2; let t_j := item.1.2; let j := item.2
            let eij := natValuation ad.1 m_j * g_j
            let remij := (eij % ad.2) * t_j / ad.2
            if remij = 0 then (curGates, curWire)
            else
              let nw := ell + curGates.length
              let pRes := powCircuitCode nw (ell + 1) j remij
              (curGates ++ pRes.1 ++ [(.mul, [curWire, pRes.2])], nw + pRes.1.length))
          (gates1, kWire)
      (res.1, xWires ++ [res.2])
  have hbuilt_inv : ∀ (l : List (ℕ × ℕ)),
      (∀ ad ∈ l, ad ∈ adList) → (∀ ad ∈ l, 0 < ad.2) →
      let st := l.foldl outerStep (initGates, [])
      Program.IsCodeFrom (arithSignature ℤ) ell 0 st.1 ∧
      2 ≤ st.1.length ∧
      st.2.length = l.length ∧
      (∀ w ∈ st.2, w < ell + st.1.length) ∧
      (evalCode I 0 initVals st.1).getD ell 0 = 0 ∧
      (evalCode I 0 initVals st.1).getD (ell + 1) 0 = 1 ∧
      (∀ j (hj : j < ell), (evalCode I 0 initVals st.1).getD j 0 = yVec ⟨j, hj⟩) ∧
      (∀ i (hi : i < l.length),
        (evalCode I 0 initVals st.1).getD (st.2.getD i ell) 0 = realRadical l[i].2 l[i].1) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
        intro _ _
        refine ⟨hinitGates_ok, by simp [initGates], rfl, fun _ h => by simp at h,
          hinit_ev0, hinit_ev1, ?_, fun _ hi => by simp at hi⟩
        intro j hj
        rw [getD_evalCode_of_lt _ _ _ _ (by rw [hinitVals_len]; exact hj)]
        simp [initVals, List.getD_eq_getElem?_getD, hj]
    | append_singleton l ad ih =>
        intro hmem_all hpos_all
        have hmem_l : ∀ p ∈ l, p ∈ adList := fun p hp => hmem_all p (List.mem_append_left _ hp)
        have hpos_l : ∀ p ∈ l, 0 < p.2 := fun p hp => hpos_all p (List.mem_append_left _ hp)
        have had_mem : ad ∈ adList :=
          hmem_all ad (List.mem_append_right _ (List.mem_singleton_self ad))
        have had_pos : 0 < ad.2 :=
          hpos_all ad (List.mem_append_right _ (List.mem_singleton_self ad))
        obtain ⟨hok, hlen2, hxlen, hxw_lt, hev0, hev1, hevy, hevx⟩ := ih hmem_l hpos_l
        set st := l.foldl outerStep (initGates, [])
        have hfold : (l ++ [ad]).foldl outerStep (initGates, []) = outerStep st ad := by
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hfold]
        dsimp only [outerStep]
        by_cases ha0 : ad.1 = 0
        · simp only [ha0, ↓reduceIte]
          refine ⟨hok, hlen2, by simp [hxlen], ?_, hev0, hev1, hevy, ?_⟩
          · intro w hw
            rcases List.mem_append.mp hw with h1 | h2
            · exact hxw_lt w h1
            · rw [List.mem_singleton.mp h2]; omega
          · intro i hi
            simp only [List.length_append, List.length_singleton] at hi
            by_cases hil : i < l.length
            · have hget : (st.2 ++ [ell]).getD i ell = st.2.getD i ell := by
                rw [List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by omega : i < st.2.length),
                  ← List.getD_eq_getElem?_getD]
              rw [hget, List.getElem_append_left hil]
              exact hevx i hil
            · have hi_eq : i = l.length := by omega
              subst hi_eq
              have hget : (st.2 ++ [ell]).getD l.length ell = ell := by
                rw [List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (by omega : st.2.length ≤ l.length),
                  hxlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
              rw [hget, List.getElem_append_right (le_refl l.length)]
              simp only [Nat.sub_self, List.getElem_singleton, hev0, ha0]
              rw [realRadical_eq_rpow, Nat.cast_zero,
                Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr had_pos.ne'))]
        · simp only [ha0, ↓reduceIte]
          by_cases ha1 : ad.1 = 1 ∨ ad.2 = 0
          · simp only [ha1, ↓reduceIte]
            have ha1' : ad.1 = 1 := ha1.resolve_right had_pos.ne'
            refine ⟨hok, hlen2, by simp [hxlen], ?_, hev0, hev1, hevy, ?_⟩
            · intro w hw
              rcases List.mem_append.mp hw with h1 | h2
              · exact hxw_lt w h1
              · rw [List.mem_singleton.mp h2]; omega
            · intro i hi
              simp only [List.length_append, List.length_singleton] at hi
              by_cases hil : i < l.length
              · have hget : (st.2 ++ [ell + 1]).getD i ell = st.2.getD i ell := by
                  rw [List.getD_eq_getElem?_getD,
                    List.getElem?_append_left (by omega : i < st.2.length),
                    ← List.getD_eq_getElem?_getD]
                rw [hget, List.getElem_append_left hil]
                exact hevx i hil
              · have hi_eq : i = l.length := by omega
                subst hi_eq
                have hget : (st.2 ++ [ell + 1]).getD l.length ell = ell + 1 := by
                  rw [List.getD_eq_getElem?_getD,
                    List.getElem?_append_right (by omega : st.2.length ≤ l.length),
                    hxlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
                rw [hget, hev1, List.getElem_append_right (le_refl l.length)]
                simp [ha1', realRadical_eq_rpow]
          · simp only [ha1, ↓reduceIte]
            have ha2 : 2 ≤ ad.1 := by omega
            have had_in_aList : ad.1 ∈ aList := (List.of_mem_zip had_mem).1
            have ha_fac_B : ad.1 = (B.map fun m => m ^ natValuation ad.1 m).prod :=
              eq_prod_pow_natValuation hB_ge2 hB_cop (hB_span ad.1 had_in_aList ha2)
            have ha_fac_n : ad.1 = ∏ j : Fin ell,
                (nList[j.val]'(by omega)) ^
                  (natValuation ad.1 B[j.val] * (gList[j.val]'(by omega))) := by
              conv_lhs => rw [ha_fac_B]
              rw [← List.prod_ofFn]
              congr 1
              apply List.ext_getElem (by simp [ell])
              intro j h1 h2
              simp only [List.getElem_map, List.getElem_ofFn]
              rw [mul_comm, pow_mul, (hng_j j (by simpa [ell] using h1)).2.2.1]
            set initK : ℕ := (B.zip ngList).foldl (fun acc bng =>
              let eij := natValuation ad.1 bng.1 * bng.2.2
              acc * cappedPow ad.1 bng.2.1 (eij / ad.2)) 1
            have hinitK_eq : initK = ∏ j : Fin ell,
                (nList[j.val]'(by omega)) ^
                  ((natValuation ad.1 B[j.val] * (gList[j.val]'(by omega))) / ad.2) := by
              have hle_j : ∀ j : Fin ell,
                  (nList[j.val]'(by omega)) ^
                    ((natValuation ad.1 B[j.val] * (gList[j.val]'(by omega))) / ad.2) ≤ ad.1 := by
                intro j
                have hdiv_le : (natValuation ad.1 B[j.val] * (gList[j.val]'(by omega))) / ad.2 ≤
                    natValuation ad.1 B[j.val] * (gList[j.val]'(by omega)) := Nat.div_le_self _ _
                have hn1 : 1 ≤ nList[j.val]'(by omega) := by have := (hng_j j.val j.isLt).1; omega
                calc (nList[j.val]'(by omega)) ^
                      ((natValuation ad.1 B[j.val] * (gList[j.val]'(by omega))) / ad.2)
                    ≤ (nList[j.val]'(by omega)) ^
                        (natValuation ad.1 B[j.val] * (gList[j.val]'(by omega))) :=
                      Nat.pow_le_pow_right hn1 hdiv_le
                  _ ≤ ∏ u : Fin ell, (nList[u.val]'(by omega)) ^
                        (natValuation ad.1 B[u.val] * (gList[u.val]'(by omega))) := by
                      refine Nat.le_of_dvd (by rw [← ha_fac_n]; omega) ?_
                      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
                  _ = ad.1 := ha_fac_n.symm
              have hfold_prod : ∀ (r : ℕ) (hr : r ≤ ell),
                  ((B.zip ngList).take r).foldl (fun acc bng =>
                    let eij := natValuation ad.1 bng.1 * bng.2.2
                    acc * cappedPow ad.1 bng.2.1 (eij / ad.2)) 1 =
                  ∏ j : Fin r, (nList[j.val]'(by omega)) ^
                    ((natValuation ad.1 (B[j.val]'(by omega)) * (gList[j.val]'(by omega))) / ad.2)
                      := by
                intro r
                induction r with
                | zero => intro _; simp
                | succ r ihr =>
                    intro hr
                    have hlen_zip : (B.zip ngList).length = ell := by simp [ell, ngList]
                    rw [List.take_succ_eq_append_getElem (by omega : r < (B.zip ngList).length),
                      List.foldl_append, List.foldl_cons, List.foldl_nil,
                      ihr (Nat.le_of_succ_le hr), Fin.prod_univ_castSucc]
                    have hget : (B.zip ngList)[r]'(by rw [hlen_zip]; omega) =
                        (B[r]'(by omega), (nList[r]'(by omega), gList[r]'(by omega))) := by
                      simp [List.getElem_zip, nList, gList, ngList]
                    rw [hget]
                    dsimp only
                    have hnr : 1 ≤ nList[r]'(by omega) := le_trans (by decide) (hng_j r hr).1
                    rw [cappedPow_eq_of_pow_le hnr (hle_j ⟨r, hr⟩)]
                    rfl
              have htake : (B.zip ngList).take ell = B.zip ngList := by
                rw [List.take_of_length_le]; simp [ell, ngList]
              simpa [initK, htake] using hfold_prod ell le_rfl
            let kWire := ell + st.1.length
            let gates1 := st.1 ++ [(.const (initK : ℤ), [])]
            have hgates1_ok : Program.IsCodeFrom (arithSignature ℤ) ell 0 gates1 := by
              rw [Program.isCodeFrom_append]
              exact ⟨hok, isCodeFrom_singleton.mpr ⟨rfl, fun _ h => by simp at h⟩⟩
            have hlen_ev_st : (evalCode I 0 initVals st.1).length = ell + st.1.length := by
              rw [length_evalCode, hinitVals_len]
            have hgates1_ev_k : (evalCode I 0 initVals gates1).getD kWire 0 = (initK : ℝ) := by
              rw [evalCode_append_singleton, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by rw [hlen_ev_st]), hlen_ev_st, Nat.sub_self]
              simp [I]
            let items := (((B.zip gList).zip tList).zipIdx)
            have hitems_len : items.length = ell := by simp [items, ell, hgList_len, htList_len]
            let innerStep : (List (ArithOp ℤ × List ℕ) × ℕ) → (((ℕ × ℕ) × ℕ) × ℕ) →
                (List (ArithOp ℤ × List ℕ) × ℕ) := fun acc item =>
              let curGates := acc.1; let curWire := acc.2
              let m_j := item.1.1.1; let g_j := item.1.1.2; let t_j := item.1.2; let j := item.2
              let eij := natValuation ad.1 m_j * g_j
              let remij := (eij % ad.2) * t_j / ad.2
              if remij = 0 then (curGates, curWire)
              else
                let nw := ell + curGates.length
                let pRes := powCircuitCode nw (ell + 1) j remij
                (curGates ++ pRes.1 ++ [(.mul, [curWire, pRes.2])], nw + pRes.1.length)
            have hinner_inv : ∀ (r : ℕ) (hr : r ≤ ell),
                let acc := (items.take r).foldl innerStep (gates1, kWire)
                Program.IsCodeFrom (arithSignature ℤ) ell 0 acc.1 ∧
                gates1 <+: acc.1 ∧
                acc.2 < ell + acc.1.length ∧
                (evalCode I 0 initVals acc.1).getD acc.2 0 =
                  (initK : ℝ) * ∏ j : Fin r,
                    (yVec ⟨j.val, lt_of_lt_of_le j.isLt hr⟩) ^
                      (((natValuation ad.1 (B[j.val]'(by omega)) *
                        (gList[j.val]'(by omega))) % ad.2) *
                        (tList[j.val]'(by omega)) / ad.2) := by
              intro r
              induction r with
              | zero =>
                  intro _
                  refine ⟨hgates1_ok, List.prefix_refl _, by simp [gates1, kWire], ?_⟩
                  simpa using hgates1_ev_k
              | succ r ihr =>
                  intro hr
                  obtain ⟨hok_r, hpref_r, hw_lt_r, hev_r⟩ := ihr (Nat.le_of_succ_le hr)
                  set acc := (items.take r).foldl innerStep (gates1, kWire)
                  rw [List.take_succ_eq_append_getElem (by omega : r < items.length),
                    List.foldl_append, List.foldl_cons, List.foldl_nil]
                  have hitem_r : items[r]'(by omega) =
                      (((B[r]'(by omega), gList[r]'(by omega)), tList[r]'(by omega)), r) := by
                    simp [items, List.getElem_zipIdx, List.getElem_zip]
                  rw [hitem_r]
                  dsimp only [innerStep]
                  set eir := natValuation ad.1 (B[r]'(by omega)) * (gList[r]'(by omega))
                  set remir := (eir % ad.2) * (tList[r]'(by omega)) / ad.2
                  rw [Fin.prod_univ_castSucc]
                  split_ifs with hrem0
                  · refine ⟨hok_r, hpref_r, hw_lt_r, ?_⟩
                    simp only [Fin.val_castSucc, Fin.val_last]
                    rw [hev_r]
                    have hpow0 : (yVec ⟨r, hr⟩) ^ remir = 1 := by rw [hrem0, pow_zero]
                    change _ = (initK : ℝ) * ((∏ i : Fin r, _) * (yVec ⟨r, hr⟩) ^ remir)
                    rw [hpow0, mul_one]
                  · set nw := ell + acc.1.length
                    set pRes := powCircuitCode nw (ell + 1) r remir
                    have hlen_acc : (evalCode I 0 initVals acc.1).length = nw := by
                      rw [length_evalCode, hinitVals_len]
                    have hpref_st : st.1 <+: acc.1 :=
                      (List.prefix_append st.1 [(.const (initK : ℤ), [])]).trans hpref_r
                    rcases hpref_st with ⟨rest, hrest⟩
                    have hev_acc_1 : (evalCode I 0 initVals acc.1).getD (ell + 1) 0 = 1 := by
                      rw [← hrest, evalCode_append,
                        getD_evalCode_of_lt _ _ _ _ (by rw [hlen_ev_st]; omega)]
                      exact hev1
                    have hev_acc_r : (evalCode I 0 initVals acc.1).getD r 0 = yVec ⟨r, hr⟩ := by
                      rw [← hrest, evalCode_append,
                        getD_evalCode_of_lt _ _ _ _ (by rw [hlen_ev_st]; omega)]
                      exact hevy r hr
                    have hpSpec := powCircuitCode_spec (R := ℝ) ell nw (ell + 1) r remir
                      (by omega) (by have := hpref_r.length_le; simp [gates1] at this; omega)
                      (by omega) (evalCode I 0 initVals acc.1) hlen_acc hev_acc_1
                    have hpSpec_lt : pRes.2 < nw + pRes.1.length := hpSpec.2.1
                    have hok_p : Program.IsCodeFrom (arithSignature ℤ) ell 0 (acc.1 ++ pRes.1) := by
                      rw [Program.isCodeFrom_append]
                      refine ⟨hok_r, ?_⟩
                      have hsub : nw - ell = acc.1.length := by omega
                      simpa [hsub] using hpSpec.1
                    have hok_mul : Program.IsCodeFrom (arithSignature ℤ) ell 0
                        (acc.1 ++ pRes.1 ++ [(.mul, [acc.2, pRes.2])]) := by
                      rw [Program.isCodeFrom_append]
                      refine ⟨hok_p, isCodeFrom_singleton.mpr ⟨rfl, fun w hw => ?_⟩⟩
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                      rcases hw with rfl | rfl
                      · simp; omega
                      · simp only [zero_add, List.length_append]
                        omega
                    have hpref_new : gates1 <+: acc.1 ++ pRes.1 ++ [(.mul, [acc.2, pRes.2])] :=
                      hpref_r.trans ((List.prefix_append _ _).trans (List.prefix_append _ _))
                    have hlen_p : (evalCode I 0 initVals (acc.1 ++ pRes.1)).length =
                        nw + pRes.1.length := by
                      rw [length_evalCode, hinitVals_len, List.length_append]; omega
                    have hev_p_cur : (evalCode I 0 initVals (acc.1 ++ pRes.1)).getD acc.2 0 =
                        (evalCode I 0 initVals acc.1).getD acc.2 0 := by
                      rw [evalCode_append,
                        getD_evalCode_of_lt _ _ _ _ (by rw [hlen_acc]; exact hw_lt_r)]
                    have hev_p_pow : (evalCode I 0 initVals (acc.1 ++ pRes.1)).getD pRes.2 0 =
                        (yVec ⟨r, hr⟩) ^ remir := by
                      rw [evalCode_append, hpSpec.2.2.2, hev_acc_r]
                    have hev_final :
                        (evalCode I 0 initVals (acc.1 ++ pRes.1 ++ [(.mul, [acc.2, pRes.2])])).getD
                          (nw + pRes.1.length) 0 =
                        ((initK : ℝ) * ∏ j : Fin r,
                          (yVec ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hr)⟩) ^
                            (((natValuation ad.1 (B[j.val]'(by omega)) *
                              (gList[j.val]'(by omega))) % ad.2) *
                              (tList[j.val]'(by omega)) / ad.2)) * (yVec ⟨r, hr⟩) ^ remir := by
                      rw [evalCode_append_singleton, List.getD_eq_getElem?_getD,
                        List.getElem?_append_right (by rw [hlen_p]), hlen_p, Nat.sub_self]
                      simp only [List.getElem?_cons_zero, Option.getD_some, I,
                        arithInterpretationWith, Fin.val_zero, Fin.val_one, List.getElem?_cons_succ,
                        Option.elim_some]
                      change (evalCode I 0 initVals (acc.1 ++ pRes.1)).getD acc.2 0 *
                          (evalCode I 0 initVals (acc.1 ++ pRes.1)).getD pRes.2 0 = _
                      rw [hev_p_cur, hev_p_pow, hev_r]
                    have hlt_new : nw + pRes.1.length <
                        ell + (acc.1 ++ pRes.1 ++ [((ArithOp.mul : ArithOp ℤ),
                          [acc.2, pRes.2])]).length := by
                      simp only [nw, List.length_append, List.length_singleton]; omega
                    refine ⟨hok_mul, hpref_new, hlt_new, ?_⟩
                    rw [hev_final, mul_assoc]
                    simp only [Fin.val_castSucc, Fin.val_last]
                    rfl
            obtain ⟨hok_end, hpref_end, hw_lt_end, hev_end⟩ := hinner_inv ell le_rfl
            have htake_all : items.take ell = items := by rw [List.take_of_length_le]; omega
            rw [htake_all] at hok_end hpref_end hw_lt_end hev_end
            set res := items.foldl innerStep (gates1, kWire)
            have hpref_st_end : st.1 <+: res.1 :=
              (List.prefix_append st.1 [(.const (initK : ℤ), [])]).trans hpref_end
            rcases hpref_st_end with ⟨rest, hrest⟩
            have hval_eq_rad :
                (evalCode I 0 initVals res.1).getD res.2 0 = realRadical ad.2 ad.1 := by
              rw [hev_end]
              have hnnL : 0 ≤ (initK : ℝ) * ∏ j : Fin ell, (yVec j) ^
                  (((natValuation ad.1 B[j.val] * (gList[j.val]'(by omega))) % ad.2) *
                    (tList[j.val]'(by omega)) / ad.2) :=
                mul_nonneg (Nat.cast_nonneg _)
                  (Finset.prod_nonneg fun j _ => pow_nonneg (realRadical_nonneg _ _) _)
              refine (pow_left_inj₀ hnnL (realRadical_nonneg _ _) had_pos.ne').mp ?_
              rw [realRadical_pow had_pos, mul_pow, ← Nat.cast_pow, hinitK_eq, ← Finset.prod_pow,
                ← Finset.prod_pow, Nat.cast_prod, ← Finset.prod_mul_distrib]
              conv_rhs => rw [ha_fac_n, Nat.cast_prod]
              refine Finset.prod_congr rfl fun j _ => ?_
              set eij := natValuation ad.1 B[j.val] * (gList[j.val]'(by omega))
              set tj := tList[j.val]'(by omega)
              set nj := nList[j.val]'(by omega)
              have htj_pos : 0 < tj := htList_pos _ (List.getElem_mem (by omega))
              have hdiv_exact : ad.2 ∣ (eij % ad.2) * tj := by
                have hd1 := htList_dvd j.val j.isLt ad had_mem ha2 had_pos
                have hd_eij : ad.2 ∣ eij * tj := by
                  have hmul_g := mul_dvd_mul_left (Nat.gcd ad.2 eij) hd1
                  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at hmul_g
                  exact dvd_trans hmul_g (mul_dvd_mul_right (Nat.gcd_dvd_right _ _) tj)
                have hsplit_e : eij = ad.2 * (eij / ad.2) + eij % ad.2 :=
                  (Nat.div_add_mod eij ad.2).symm
                have hadd : ad.2 ∣ ad.2 * (eij / ad.2) * tj + (eij % ad.2) * tj := by
                  rwa [← add_mul, ← hsplit_e]
                exact (Nat.dvd_add_right ⟨(eij / ad.2) * tj, by ring⟩).mp hadd
              have hy_eq : yVec j = realRadical tj nj := by
                simp [yVec, tj, nj, List.getD_eq_getElem?_getD, htList_len, hnList_len]
              rw [hy_eq, ← pow_mul (realRadical tj nj), Nat.div_mul_cancel hdiv_exact,
                mul_comm (eij % ad.2) tj, pow_mul, realRadical_pow htj_pos, ← Nat.cast_pow,
                ← Nat.cast_mul, ← pow_mul, ← pow_add,
                mul_comm (eij / ad.2) ad.2, Nat.div_add_mod]
            have hlen_st_res : st.1.length ≤ res.1.length := by
              rw [← hrest, List.length_append]; omega
            refine ⟨hok_end, by omega,
              by simp [hxlen], ?_, ?_, ?_, ?_, ?_⟩
            · intro w hw
              rcases List.mem_append.mp hw with h1 | h2
              · exact lt_of_lt_of_le (hxw_lt w h1) (by omega)
              · rw [List.mem_singleton.mp h2]; exact hw_lt_end
            · rw [← hrest, evalCode_append,
                getD_evalCode_of_lt _ _ _ _ (by rw [hlen_ev_st]; omega)]
              exact hev0
            · rw [← hrest, evalCode_append,
                getD_evalCode_of_lt _ _ _ _ (by rw [hlen_ev_st]; omega)]
              exact hev1
            · intro j hj
              rw [← hrest, evalCode_append,
                getD_evalCode_of_lt _ _ _ _ (by rw [hlen_ev_st]; omega)]
              exact hevy j hj
            · intro i hi
              simp only [List.length_append, List.length_singleton] at hi
              by_cases hil : i < l.length
              · have hget : (st.2 ++ [res.2]).getD i ell = st.2.getD i ell := by
                  rw [List.getD_eq_getElem?_getD,
                    List.getElem?_append_left (by omega : i < st.2.length),
                    ← List.getD_eq_getElem?_getD]
                rw [hget, List.getElem_append_left hil]
                have hget_eq : st.2.getD i ell = st.2[i]'(by omega) := by
                  simp [List.getD_eq_getElem?_getD, show i < st.2.length by omega]
                rw [← hrest, evalCode_append, getD_evalCode_of_lt _ _ _ _ (by
                  rw [hlen_ev_st, hget_eq]; exact hxw_lt _ (List.getElem_mem (by omega)))]
                exact hevx i hil
              · have hi_eq : i = l.length := by omega
                subst hi_eq
                have hget : (st.2 ++ [res.2]).getD l.length ell = res.2 := by
                  rw [List.getD_eq_getElem?_getD,
                    List.getElem?_append_right (by omega : st.2.length ≤ l.length),
                    hxlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
                rw [hget, List.getElem_append_right (le_refl l.length)]
                simp only [Nat.sub_self, List.getElem_singleton]
                exact hval_eq_rad
  have hadList_len : adList.length = k := by simp [adList, aList, dList, k]
  have hadList_pos : ∀ p ∈ adList, 0 < p.2 := by
    intro p hp
    rcases List.mem_iff_getElem.mp hp with ⟨i, hi, rfl⟩
    have hi' : i < k := by omega
    simp only [adList, List.getElem_zip, dList, List.getElem_ofFn]
    exact (inst.exponents ⟨i, hi'⟩).pos
  obtain ⟨hpref_ok, hpref_len2, hxlen, hxw_lt, hpref_ev0, _, _, hpref_evx⟩ :=
    hbuilt_inv adList (fun _ h => h) hadList_pos
  set built := adList.foldl outerStep (initGates, [])
  set prefixGates := built.1
  set xWires := built.2
  set offset := ell + prefixGates.length
  let remapWire (w : ℕ) : ℕ := if w < k then xWires.getD w ell else offset + (w - k)
  let shiftedGates := inst.circuit.code.1.map fun g => (g.1, g.2.map remapWire)
  let newGates := prefixGates ++ shiftedGates
  let newOuts := inst.circuit.code.2.map remapWire
  have horig_is := (Circuit.isSome_ofCode_iff (σ := arithSignature ℤ) (n := k) (m := 1)
    (code := inst.circuit.code)).mp (by simp)
  have hshift_ok : Program.IsCodeFrom (arithSignature ℤ) ell prefixGates.length shiftedGates := by
    refine Program.isCodeFrom_of_getElem fun j hj => ?_
    have hj' : j < inst.circuit.code.1.length := by simpa [shiftedGates] using hj
    obtain ⟨har, hlt⟩ := horig_is.1.getElem j hj'
    simp only [shiftedGates, List.getElem_map, List.length_map]
    refine ⟨har, fun w hw => ?_⟩
    rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
    have hu_lt : u < k + j := by simpa using hlt u hu
    dsimp only [remapWire]
    split_ifs with huk
    · have hu_x : u < xWires.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_x, Option.getD_some]
      exact lt_of_lt_of_le (hxw_lt _ (List.getElem_mem hu_x)) (by omega)
    · omega
  have hnew_ok : Program.IsCodeFrom (arithSignature ℤ) ell 0 newGates :=
    (Program.isCodeFrom_append 0 _ _).mpr ⟨hpref_ok, by simpa using hshift_ok⟩
  have houts_len : newOuts.length = 1 := by simp [newOuts, horig_is.2.1]
  have houts_lt : ∀ w ∈ newOuts, w < ell + newGates.length := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
    have hu_lt : u < k + inst.circuit.code.1.length := horig_is.2.2 u hu
    dsimp only [remapWire]
    split_ifs with huk
    · have hu_x : u < xWires.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_x, Option.getD_some]
      exact lt_of_lt_of_le (hxw_lt _ (List.getElem_mem hu_x)) (by simp [newGates]; omega)
    · simp [newGates, shiftedGates, offset]; omega
  have hisSome : (Circuit.ofCode (σ := arithSignature ℤ) ell 1 (newGates, newOuts)).isSome :=
    (Circuit.isSome_ofCode_iff (σ := arithSignature ℤ) (n := ell) (m := 1)
      (code := (newGates, newOuts))).mpr ⟨hnew_ok, houts_len, houts_lt⟩
  refine ⟨hisSome, hnList_len, htList_len, hn_pos, htList_pos, hn_cop, fun j => by
    simpa [List.getD_eq_getElem?_getD, hnList_len, htList_len, j.isLt] using hirr_all j, ?_⟩
  intro C' hC'
  have hC'_code : C'.code = (newGates, newOuts) := Circuit.code_of_ofCode_eq_some hC'
  let xVec : Fin k → ℝ := fun i => realRadical (inst.exponents i : ℕ) (inst.radicands i)
  have hlen_pref : (evalCode I 0 initVals prefixGates).length = offset := by
    rw [length_evalCode, hinitVals_len]
  have hgate_agree : ∀ (m : ℕ) (hm : m ≤ inst.circuit.code.1.length),
      let evNew := evalCode I 0 initVals (prefixGates ++ shiftedGates.take m)
      let evOrig := evalCode I 0 (List.ofFn xVec) (inst.circuit.code.1.take m)
      evNew.length = offset + m ∧
      (∀ w < k + m, evNew.getD (remapWire w) 0 = evOrig.getD w 0) := by
    intro m
    induction m with
    | zero =>
        intro _
        refine ⟨by simp [hlen_pref], fun w hw => ?_⟩
        have hwk : w < k := by omega
        dsimp only
        simp only [List.take_zero, List.append_nil, remapWire, hwk, ↓reduceIte]
        rw [hpref_evx w (by omega), evalCode_nil]
        simp [adList, aList, dList, xVec, List.getElem_zip, hwk, List.getD_eq_getElem?_getD]
    | succ m ihm =>
        intro hm
        obtain ⟨hlen_m, hget_m⟩ := ihm (Nat.le_of_succ_le hm)
        set evNew := evalCode I 0 initVals (prefixGates ++ shiftedGates.take m)
        set evOrig := evalCode I 0 (List.ofFn xVec) (inst.circuit.code.1.take m)
        have hlen_orig : evOrig.length = k + m := by
          rw [length_evalCode, List.length_ofFn, List.length_take,
            Nat.min_eq_left (Nat.le_of_succ_le hm)]
        set g := inst.circuit.code.1[m]'(by omega)
        have htake_s : shiftedGates.take (m + 1) =
            shiftedGates.take m ++ [(g.1, g.2.map remapWire)] := by
          rw [List.take_succ_eq_append_getElem (by simpa [shiftedGates] using hm)]
          simp [shiftedGates, g]
        have htake_o : inst.circuit.code.1.take (m + 1) = inst.circuit.code.1.take m ++ [g] :=
          List.take_succ_eq_append_getElem hm
        rw [htake_s, ← List.append_assoc, evalCode_append_singleton, htake_o,
          evalCode_append_singleton]
        obtain ⟨har, hlt⟩ := horig_is.1.getElem m hm
        have hval_eq : I g.1 (fun a => (g.2.map remapWire)[a.val]?.elim 0 (evNew.getD · 0)) =
            I g.1 (fun a => g.2[a.val]?.elim 0 (evOrig.getD · 0)) := by
          congr 1; funext a
          have ha : a.val < g.2.length := by rw [har]; exact a.isLt
          have hlt_u : g.2[a.val] < k + m := by simpa using hlt _ (List.getElem_mem ha)
          simp only [List.getElem?_map, List.getElem?_eq_getElem ha, Option.map_some,
            Option.elim_some]
          exact hget_m _ hlt_u
        refine ⟨by change (evNew ++ [_]).length = offset + (m + 1)
                   rw [List.length_append, List.length_singleton, hlen_m]; omega,
          fun w hw => ?_⟩
        change (evNew ++ [I g.1 (fun a => (g.2.map remapWire)[a.val]?.elim 0
            (evNew.getD · 0))]).getD (remapWire w) 0 =
          (evOrig ++ [I g.1 (fun a => g.2[a.val]?.elim 0 (evOrig.getD · 0))]).getD w 0
        by_cases hwm : w < k + m
        · have hrw_lt : remapWire w < evNew.length := by
            rw [hlen_m]; dsimp only [remapWire]
            split_ifs with hwk
            · have hwx : w < xWires.length := by omega
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hwx, Option.getD_some]
              exact lt_of_lt_of_le (hxw_lt _ (List.getElem_mem hwx)) (by omega)
            · omega
          conv_lhs =>
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hrw_lt,
              ← List.getD_eq_getElem?_getD]
          conv_rhs =>
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by rw [hlen_orig]; exact hwm),
              ← List.getD_eq_getElem?_getD]
          exact hget_m w hwm
        · have hw_eq : w = k + m := by omega
          subst hw_eq
          have hrw : remapWire (k + m) = offset + m := by
            dsimp only [remapWire]; simp [show ¬ k + m < k by omega]
          rw [hrw]
          conv_lhs =>
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen_m]),
              hlen_m, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          conv_rhs =>
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen_orig]),
              hlen_orig, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          exact hval_eq
  have hfull := hgate_agree inst.circuit.code.1.length le_rfl
  have htake1 : shiftedGates.take inst.circuit.code.1.length = shiftedGates := by
    rw [List.take_of_length_le]; simp [shiftedGates]
  have htake2 : inst.circuit.code.1.take inst.circuit.code.1.length = inst.circuit.code.1 :=
    List.take_length
  rw [htake1, htake2] at hfull
  rw [circuitEval_eq_eval, circuitEval_eq_eval, Circuit.eval_eq_getD C' I 0 yVec 0,
    Circuit.eval_eq_getD inst.circuit I 0 xVec 0]
  have hout_orig_lt : (inst.circuit.outputs 0).toNat < k + inst.circuit.code.1.length := by
    have hlt := Wire.toNat_lt (inst.circuit.outputs 0)
    have hlen : inst.circuit.code.1.length = inst.circuit.size := Circuit.length_code_fst _
    dsimp only [k]
    omega
  have hout_new : (C'.outputs 0).toNat = remapWire (inst.circuit.outputs 0).toNat := by
    have h2 : C'.code.2 = newOuts := congrArg Prod.snd hC'_code
    have h0 := congrArg (fun l : List ℕ => l.getD 0 0) h2
    simp only [Circuit.code, newOuts, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_ofFn] at h0
    simpa using h0
  have hC'_gates : C'.code.1 = newGates := congrArg Prod.fst hC'_code
  rw [hC'_gates, hout_new]
  exact hfull.2 _ hout_orig_lt

/-- **Appendix A reduction (`ritReduction`)**: maps any `RITInstance` to an equivalent
`RITInstance` satisfying `CoprimeRITSpec`. -/
def ritReduction (inst : RITInstance) : RITInstance :=
  let raw := ((inst.numVars, inst.circuit.code),
    (List.ofFn inst.radicands, List.ofFn fun i => (inst.exponents i : ℕ)))
  let out := ritReductionRaw raw
  have hspec := ritReductionRaw_spec inst
  let C' : AlgebraicCircuit out.1.1 :=
    (Circuit.ofCode (σ := arithSignature ℤ) out.1.1 1 out.1.2).get hspec.1
  { numVars := out.1.1
    circuit := C'
    radicands := fun j => out.2.1[j.val]'(by
      have hlen : out.2.1.length = out.1.1 := hspec.2.1; omega)
    exponents := fun j =>
      ⟨out.2.2[j.val]'(by have hlen : out.2.2.length = out.1.1 := hspec.2.2.1; omega),
        hspec.2.2.2.2.1 _ (List.getElem_mem _)⟩ }

/-- `ritReduction inst` always satisfies `CoprimeRITSpec`. -/
theorem ritReduction_coprime (inst : RITInstance) : CoprimeRITSpec (ritReduction inst) := by
  have hspec := ritReductionRaw_spec inst
  dsimp only at hspec
  rw [coprimeRITSpec_iff]
  unfold ritReduction
  dsimp only
  refine ⟨fun i => hspec.2.2.2.1 _ (List.getElem_mem _), ?_, fun i => by
    have h1 : i.val < (ritReductionRaw ((inst.numVars, inst.circuit.code),
        (List.ofFn inst.radicands, List.ofFn fun i => (inst.exponents i : ℕ)))).2.1.length := by
      have := hspec.2.1; omega
    have h2 : i.val < (ritReductionRaw ((inst.numVars, inst.circuit.code),
        (List.ofFn inst.radicands, List.ofFn fun i => (inst.exponents i : ℕ)))).2.2.length := by
      have := hspec.2.2.1; omega
    simpa [List.getD_eq_getElem?_getD, h1, h2] using hspec.2.2.2.2.2.2.1 i⟩
  intro i j hij
  have hpair := List.pairwise_iff_getElem.mp hspec.2.2.2.2.2.1
  have hlen1 := hspec.2.1
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact hpair i.val j.val (by omega) (by omega) hlt
  · exact (hpair j.val i.val (by omega) (by omega) hgt).symm

/-- `ritReduction` preserves membership in `ritLanguage`. -/
theorem ritReduction_iff (inst : RITInstance) :
    ritReduction inst ∈ ritLanguage ↔ inst ∈ ritLanguage := by
  have hspec := ritReductionRaw_spec inst
  dsimp only at hspec
  set raw := ((inst.numVars, inst.circuit.code),
    (List.ofFn inst.radicands, List.ofFn fun i => (inst.exponents i : ℕ)))
  set out := ritReductionRaw raw
  have hget : Circuit.ofCode (σ := arithSignature ℤ) out.1.1 1 out.1.2 =
      some ((Circuit.ofCode (σ := arithSignature ℤ) out.1.1 1 out.1.2).get hspec.1) :=
    Option.eq_some_of_isSome hspec.1
  have hev := hspec.2.2.2.2.2.2.2 _ hget
  have hval :
      circuitEval (ritReduction inst).circuit
        (fun i => realRadical ((ritReduction inst).exponents i : ℕ)
          ((ritReduction inst).radicands i)) =
      circuitEval inst.circuit
        (fun i => realRadical (inst.exponents i : ℕ) (inst.radicands i)) := by
    have hargs : (fun i : Fin out.1.1 =>
        realRadical ((ritReduction inst).exponents i : ℕ) ((ritReduction inst).radicands i)) =
        (fun j : Fin out.1.1 => realRadical (out.2.2.getD j.val 1) (out.2.1.getD j.val 1)) := by
      funext j
      have h1 : j.val < out.2.1.length := by have := hspec.2.1; omega
      have h2 : j.val < out.2.2.length := by have := hspec.2.2.1; omega
      change realRadical (out.2.2[j.val]'h2) (out.2.1[j.val]'h1) = _
      simp [List.getD_eq_getElem?_getD, h1, h2]
    change circuitEval ((Circuit.ofCode (σ := arithSignature ℤ) out.1.1 1 out.1.2).get hspec.1)
      (fun i : Fin out.1.1 =>
        realRadical ((ritReduction inst).exponents i : ℕ) ((ritReduction inst).radicands i)) = _
    rw [hargs, hev]
  simp only [mem_ritLanguage_iff, hval]

/-- The raw serialization of `ritReduction inst` equals `ritReductionRaw` applied to the raw
serialization of `inst`. -/
theorem ritReduction_toRaw (inst : RITInstance) :
    (((ritReduction inst).numVars, (ritReduction inst).circuit.code),
      (List.ofFn (ritReduction inst).radicands,
        List.ofFn fun i => ((ritReduction inst).exponents i : ℕ))) =
    ritReductionRaw
      ((inst.numVars, inst.circuit.code),
        (List.ofFn inst.radicands, List.ofFn fun i => (inst.exponents i : ℕ))) := by
  have hspec := ritReductionRaw_spec inst
  set out := ritReductionRaw
    ((inst.numVars, inst.circuit.code),
      (List.ofFn inst.radicands, List.ofFn fun i => (inst.exponents i : ℕ)))
  have hC'_code : (ritReduction inst).circuit.code = out.1.2 :=
    Circuit.code_of_ofCode_eq_some (Option.eq_some_of_isSome hspec.1)
  have hrad_eq : List.ofFn (ritReduction inst).radicands = out.2.1 := by
    apply List.ext_getElem (by simp only [ritReduction, List.length_ofFn]; exact hspec.2.1.symm)
    intro j hj _
    simp only [ritReduction, List.getElem_ofFn, out]
  have hexp_eq : List.ofFn (fun i => ((ritReduction inst).exponents i : ℕ)) = out.2.2 := by
    apply List.ext_getElem (by simp only [ritReduction, List.length_ofFn]; exact hspec.2.2.1.symm)
    intro j hj _
    simp only [ritReduction, List.getElem_ofFn, out]
    rfl
  exact Prod.ext (Prod.ext rfl hC'_code) (Prod.ext hrad_eq hexp_eq)

end Papers.arxiv_2202_07961

end
