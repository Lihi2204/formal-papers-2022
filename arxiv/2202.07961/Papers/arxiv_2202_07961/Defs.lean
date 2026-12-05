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

public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Encoding.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Core Definitions for Radical Identity Testing (`arXiv:2202.07961`)

This module defines the canonical mathematical objects for our formalization of
N. Balaji, K. Nosan, M. Shirmohammadi, and J. Worrell, *"Identity Testing for Radical
Expressions"* (`arXiv:2202.07961`, Sections 2–4 and Appendices A–D):

- Algebraic circuits over `ℤ` built directly on `Cslib.Circuits.Circuit (arithSignature ℤ)`,
  their polynomial semantics (`circuitPoly`), ring evaluations (`circuitEval`), inductive degree
  (`circuitDegree`), and canonical binary encoding (`encAlgebraicCircuit`).
- Real radicals `realRadical d a = a ^ (1 / d)`, their complex embeddings `radicalComplex d a`,
  the splitting field `radicalSplittingField d a` inside `ℂ`, and the real radical subfield
  `realRadicalField d a` inside `ℝ`.
- The decision problems `RIT` (`ritLanguage`), `2-RIT` (`twoRITLanguage`), and `Bounded-RIT`
  (`boundedRITLanguage`), together with their binary encodings (`encRITInstance`,
  `encTwoRITInstance`, `encBoundedRITInstance`) and the coprime/irreducible normal form
  predicate `CoprimeRITSpec`.
- Prime-counting functions `splitPrimeCount K x` ($\pi_1(x)$) and `primesInAPCount n a x`
  ($\pi_{n,a}(x)$), and the Dedekind-zeta Extended Riemann Hypothesis predicate
  `DedekindRiemannHypothesis`.

All definitions live inside `namespace Papers.arxiv_2202_07961` under standard Lean axioms.
-/

public section

open Cslib.Circuits Turing.MultiTapeTM Polynomial
open scoped NumberField

namespace Papers.arxiv_2202_07961

/-! ### 1. Algebraic circuits over `ℤ` and their binary encoding -/

/-- An algebraic circuit with `k` inputs and one output over the integer arithmetic basis
(`+`, `×`, and integer constants), matching Section 2 of `arXiv:2202.07961`. -/
abbrev AlgebraicCircuit (k : ℕ) : Type :=
  Circuit (arithSignature ℤ) k 1

/-- Canonical binary encoding of an operation in `ArithOp ℤ`:
`add ↦ [false, false]`, `mul ↦ [false, true]`, `const c ↦ true :: encIntBin c`. -/
@[expose] def encArithOpInt : ArithOp ℤ ↪ List Bool where
  toFun
    | .add => [false, false]
    | .mul => [false, true]
    | .const c => true :: encIntBin c
  inj' a b h := by
    cases a <;> cases b
    · rfl
    · simp at h
    · simp at h
    · simp at h
    · rfl
    · simp at h
    · simp at h
    · simp at h
    · exact congrArg ArithOp.const (encIntBin.injective (List.cons.inj h).2)

@[simp]
theorem encArithOpInt_add : encArithOpInt .add = [false, false] := by rfl

@[simp]
theorem encArithOpInt_mul : encArithOpInt .mul = [false, true] := by rfl

@[simp]
theorem encArithOpInt_const (c : ℤ) : encArithOpInt (.const c) = true :: encIntBin c := by rfl

/-- Canonical binary encoding of a single-output integer algebraic circuit paired with its input
arity `k` (in unary, followed by the gate list and output wire). -/
@[expose] def encAlgebraicCircuit : (Σ k : ℕ, AlgebraicCircuit k) ↪ List Bool :=
  Circuit.encCircuit encArithOpInt 1

/-- Explicit formula for `encAlgebraicCircuit` via `Circuit.encCircuit`. -/
theorem encAlgebraicCircuit_eq (x : Σ k : ℕ, AlgebraicCircuit k) :
    encAlgebraicCircuit x = Circuit.encCircuit encArithOpInt 1 x :=
  rfl

/-- Evaluate an integer algebraic circuit in any commutative ring `R` on inputs `x : Fin k → R`. -/
@[expose] def circuitEval {R : Type*} [CommRing R] {k : ℕ} (C : AlgebraicCircuit k)
    (x : Fin k → R) : R :=
  C.eval (arithInterpretationWith ℤ (Int.cast : ℤ → R)) x 0

/-- Evaluating `circuitEval C x` agrees with `Circuit.eval` under the canonical `ℤ`-algebra
interpretation. -/
theorem circuitEval_eq_eval {R : Type*} [CommRing R] {k : ℕ} (C : AlgebraicCircuit k)
    (x : Fin k → R) :
    circuitEval C x = C.eval (arithInterpretationWith ℤ (Int.cast : ℤ → R)) x 0 :=
  rfl

/-- Evaluating `circuitEval C x` computes the trace value of `C.outputs 0` in `C.program`. -/
theorem circuitEval_eq_program_eval {R : Type*} [CommRing R] {k : ℕ} (C : AlgebraicCircuit k)
    (x : Fin k → R) :
    circuitEval C x =
      C.program.trace (arithInterpretationWith ℤ (Int.cast : ℤ → R)) x (C.outputs 0) :=
  rfl

/-- The formal `k`-variate integer polynomial computed by an algebraic circuit `C`. -/
noncomputable def circuitPoly {k : ℕ} (C : AlgebraicCircuit k) : MvPolynomial (Fin k) ℤ :=
  C.eval (arithInterpretationWith ℤ (MvPolynomial.C : ℤ → MvPolynomial (Fin k) ℤ))
    MvPolynomial.X 0

/-- Evaluating the formal polynomial `circuitPoly C` via `Int.castRingHom R` agrees with
evaluating the circuit `C` directly in `R`. -/
theorem eval₂_circuitPoly {R : Type*} [CommRing R] {k : ℕ}
    (C : AlgebraicCircuit k) (x : Fin k → R) :
    MvPolynomial.eval₂ (Int.castRingHom R) x (circuitPoly C) = circuitEval C x := by
  let h : Homomorphism
      (arithInterpretationWith ℤ (MvPolynomial.C : ℤ → MvPolynomial (Fin k) ℤ))
      (arithInterpretationWith ℤ (Int.cast : ℤ → R)) :=
    ⟨MvPolynomial.eval₂ (Int.castRingHom R) x, fun op args => by
      cases op with
      | add => simp [arithInterpretationWith]
      | mul => simp [arithInterpretationWith]
      | const c =>
          change MvPolynomial.eval₂ (Int.castRingHom R) x (MvPolynomial.C c) = (c : R)
          rw [MvPolynomial.eval₂_C]
          simp⟩
  have hX : MvPolynomial.eval₂ (Int.castRingHom R) x ∘ MvPolynomial.X = x := by
    funext i; simp
  have heq := congrFun (C.map_eval h MvPolynomial.X) 0
  simpa [circuitPoly, circuitEval, h, hX] using heq

/-- Over `ℤ`, evaluating `circuitPoly C` agrees with `circuitEval C`. -/
theorem eval_circuitPoly_int {k : ℕ} (C : AlgebraicCircuit k) (x : Fin k → ℤ) :
    MvPolynomial.eval x (circuitPoly C) = circuitEval C x := by
  have hid : Int.castRingHom ℤ = RingHom.id ℤ := RingHom.ext_int _ _
  have h := eval₂_circuitPoly (R := ℤ) C x
  rw [hid] at h
  exact h

/-- Ring homomorphisms commute with `circuitEval`. -/
theorem map_circuitEval {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {k : ℕ}
    (C : AlgebraicCircuit k) (x : Fin k → R) :
    φ (circuitEval C x) = circuitEval C (φ ∘ x) := by
  let h : Homomorphism
      (arithInterpretationWith ℤ (Int.cast : ℤ → R))
      (arithInterpretationWith ℤ (Int.cast : ℤ → S)) :=
    ⟨φ, fun op args => by cases op <;> simp [arithInterpretationWith]⟩
  simpa [circuitEval, h] using congrFun (C.map_eval h x) 0

/-- Inductive degree of every wire in an arithmetic program: inputs have degree `1`,
constants have degree `0`, additions take the maximum, and multiplications take the sum. -/
def programWireDegree {k : ℕ} : {m : ℕ} → Program (arithSignature ℤ) k m → Wire k m → ℕ
  | _, .empty, .input _ => 1
  | _, .gate p ⟨op, wires⟩, w =>
      match w with
      | .input _ => 1
      | .gate j =>
          Fin.lastCases
            (match op, wires with
            | .add, ws => max (programWireDegree p (ws 0)) (programWireDegree p (ws 1))
            | .mul, ws => programWireDegree p (ws 0) + programWireDegree p (ws 1)
            | .const _, _ => 0)
            (fun j' => programWireDegree p (.gate j'))
            j

/-- The inductive degree of an algebraic circuit `C` (`overview.tex`, Section 2). -/
def circuitDegree {k : ℕ} (C : AlgebraicCircuit k) : ℕ :=
  programWireDegree C.program (C.outputs 0)

/-- Maximum magnitude `c.natAbs` of constants appearing in an arithmetic program. -/
@[expose] def programConstMax {k : ℕ} : {m : ℕ} → Program (arithSignature ℤ) k m → ℕ
  | _, .empty => 1
  | _, .gate p line =>
      match line.op with
      | .const c => max (programConstMax p) c.natAbs
      | _ => programConstMax p

/-- An empty arithmetic program has constant bound `1`. -/
@[simp]
theorem programConstMax_empty {k : ℕ} :
    programConstMax (Program.empty : Program (arithSignature ℤ) k 0) = 1 :=
  rfl

/-- Constant bound recurrence when appending a gate to an arithmetic program. -/
theorem programConstMax_gate {k m : ℕ} (p : Program (arithSignature ℤ) k m)
    (line : Line (arithSignature ℤ) k m) :
    programConstMax (Program.gate p line) =
      match line.op with
      | .const c => max (programConstMax p) c.natAbs
      | _ => programConstMax p :=
  rfl

/-- Maximum magnitude of constants appearing in an algebraic circuit (at least `1`). -/
@[expose] def circuitConstMax {k : ℕ} (C : AlgebraicCircuit k) : ℕ :=
  programConstMax C.program

/-- Every program constant bound is at least `1`. -/
theorem one_le_programConstMax {k m : ℕ} (p : Program (arithSignature ℤ) k m) :
    1 ≤ programConstMax p := by
  induction p with
  | empty => exact le_rfl
  | gate p line ih =>
      unfold programConstMax
      cases line.op <;> simp [ih]

/-- Every circuit constant bound is at least `1`. -/
theorem one_le_circuitConstMax {k : ℕ} (C : AlgebraicCircuit k) : 1 ≤ circuitConstMax C :=
  one_le_programConstMax C.program

/-! ### 2. Real radicals and radical splitting fields -/

/-- The nonnegative real `d`-th root `a ^ (1 / d)` of a natural number `a`. -/
@[expose] noncomputable def realRadical (d a : ℕ) : ℝ :=
  (a : ℝ) ^ ((d : ℝ)⁻¹)

/-- Explicit real-power characterization of `realRadical d a`. -/
theorem realRadical_eq_rpow (d a : ℕ) : realRadical d a = (a : ℝ) ^ ((d : ℝ)⁻¹) :=
  rfl

/-- `realRadical 1 a = a`. -/
@[simp]
theorem realRadical_one (a : ℕ) : realRadical 1 a = (a : ℝ) := by
  simp [realRadical]

/-- `realRadical d a` is nonnegative. -/
theorem realRadical_nonneg (d a : ℕ) : 0 ≤ realRadical d a :=
  Real.rpow_nonneg (Nat.cast_nonneg a) _

/-- `realRadical d a` is strictly positive whenever `a > 0`. -/
theorem realRadical_pos (d : ℕ) {a : ℕ} (ha : 0 < a) : 0 < realRadical d a :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr ha) _

/-- Raising `realRadical d a` to the `d`-th power recovers `a` for `d > 0`. -/
theorem realRadical_pow {d : ℕ} (hd : 0 < d) (a : ℕ) :
    (realRadical d a) ^ d = (a : ℝ) := by
  unfold realRadical
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg a)]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [inv_mul_cancel₀ hd0, Real.rpow_one]

/-- `realRadical 2 a = Real.sqrt a`. -/
theorem realRadical_two (a : ℕ) : realRadical 2 a = Real.sqrt a := by
  simp [realRadical, Real.sqrt_eq_rpow]

/-- `realRadical d a ≤ a` for `1 ≤ d` and `1 ≤ a`. -/
theorem realRadical_le_self {d a : ℕ} (hd : 1 ≤ d) (ha : 1 ≤ a) :
    realRadical d a ≤ (a : ℝ) := by
  unfold realRadical
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hinv : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  calc (a : ℝ) ^ ((d : ℝ)⁻¹) ≤ (a : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha1 hinv
    _ = (a : ℝ) := Real.rpow_one _

/-- Complex embedding of `realRadical d a`. -/
@[expose] noncomputable def radicalComplex (d a : ℕ) : ℂ :=
  (realRadical d a : ℂ)

/-- Explicit coercion characterization of `radicalComplex d a`. -/
theorem radicalComplex_eq_ofReal (d a : ℕ) : radicalComplex d a = (realRadical d a : ℂ) :=
  rfl

/-- Raising `radicalComplex d a` to the `d`-th power recovers `a` in `ℂ` for `d > 0`. -/
theorem radicalComplex_pow {d : ℕ} (hd : 0 < d) (a : ℕ) :
    (radicalComplex d a) ^ d = (a : ℂ) := by
  unfold radicalComplex
  exact_mod_cast realRadical_pow hd a

/-- Least common multiple `d = lcm(d₁, ..., d_k)` of the radical exponents. -/
@[expose] def radicalLcm {k : ℕ} (d : Fin k → ℕ) : ℕ :=
  Finset.univ.lcm d

/-- Each exponent divides `radicalLcm d`. -/
theorem dvd_radicalLcm {k : ℕ} (d : Fin k → ℕ) (i : Fin k) : d i ∣ radicalLcm d :=
  Finset.dvd_lcm (Finset.mem_univ i)

/-- `radicalLcm d` is positive when every exponent is positive. -/
theorem radicalLcm_pos {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 0 < d i) : 0 < radicalLcm d := by
  unfold radicalLcm
  exact Nat.pos_of_ne_zero fun h0 => by
    rw [Finset.lcm_eq_zero_iff] at h0
    rcases h0 with ⟨i, _, hi⟩
    exact (hd i).ne' hi

/-- `radicalLcm d` divides the product `∏ i, d i`. -/
theorem radicalLcm_dvd_prod {k : ℕ} (d : Fin k → ℕ) : radicalLcm d ∣ ∏ i : Fin k, d i :=
  Finset.lcm_dvd fun i _ => Finset.dvd_prod_of_mem d (Finset.mem_univ i)

/-- `radicalLcm d ≤ ∏ i, d i` when every exponent is positive. -/
theorem radicalLcm_le_prod {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 0 < d i) :
    radicalLcm d ≤ ∏ i : Fin k, d i :=
  Nat.le_of_dvd (Finset.prod_pos fun i _ => hd i) (radicalLcm_dvd_prod d)

/-- The canonical primitive `n`-th complex root of unity `ζ_n = exp(2πi / n)`. -/
@[expose] noncomputable def primitiveRootOfUnityC (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

/-- `primitiveRootOfUnityC n` is a primitive `n`-th root of unity in `ℂ` for `n ≠ 0`. -/
theorem isPrimitiveRoot_primitiveRootOfUnityC {n : ℕ} (hn : n ≠ 0) :
    IsPrimitiveRoot (primitiveRootOfUnityC n) n :=
  Complex.isPrimitiveRoot_exp n hn

/-- The product polynomial `∏ i, (X ^ d_i - a_i)` over `ℚ`. -/
@[expose] noncomputable def radicalProdPoly {k : ℕ} (d a : Fin k → ℕ) : Polynomial ℚ :=
  ∏ i : Fin k, (Polynomial.X ^ d i - Polynomial.C (a i : ℚ))

/-- The monic integer product polynomial `∏ i, (X ^ d_i - a_i)` over `ℤ`. -/
@[expose] noncomputable def radicalProdIntPoly {k : ℕ} (d a : Fin k → ℕ) : Polynomial ℤ :=
  ∏ i : Fin k, (Polynomial.X ^ d i - Polynomial.C (a i : ℤ))

/-- The real subfield `ℚ(a₁^(1/d₁), ..., a_k^(1/d_k)) ⊆ ℝ`. -/
@[expose] noncomputable def realRadicalField {k : ℕ} (d a : Fin k → ℕ) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ (Set.range fun i : Fin k => realRadical (d i) (a i))

/-- Explicit adjunction characterization of `realRadicalField d a`. -/
theorem realRadicalField_eq_adjoin {k : ℕ} (d a : Fin k → ℕ) :
    realRadicalField d a =
      IntermediateField.adjoin ℚ (Set.range fun i : Fin k => realRadical (d i) (a i)) :=
  rfl

/-- The splitting field `K = ℚ(a₁^(1/d₁), ..., a_k^(1/d_k), ζ_d) ⊆ ℂ` of
`∏ i, (X ^ d_i - a_i)`, where `d = lcm(d₁, ..., d_k)`. -/
@[expose] noncomputable def radicalSplittingField {k : ℕ} (d a : Fin k → ℕ) :
    IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ
    (Set.range (fun i : Fin k => radicalComplex (d i) (a i)) ∪
      {primitiveRootOfUnityC (radicalLcm d)})

/-! ### 3. RIT, 2-RIT, and Bounded-RIT instances, encodings, and languages -/

/-- An instance of the Radical Identity Testing (`RIT`) problem (`overview.tex`, Section 2.1):
an algebraic circuit `C` over `k` variables, radicands `a_i : ℕ`, and positive exponents
`d_i : ℕ+`, all represented in binary. -/
@[ext]
structure RITInstance where
  /-- Number of radical inputs `k`. -/
  numVars : ℕ
  /-- Algebraic circuit representing `f(x₁, ..., x_k) ∈ ℤ[x₁, ..., x_k]`. -/
  circuit : AlgebraicCircuit numVars
  /-- Nonnegative integer radicands `a₁, ..., a_k`. -/
  radicands : Fin numVars → ℕ
  /-- Positive integer radical exponents `d₁, ..., d_k`. -/
  exponents : Fin numVars → ℕ+

/-- Canonical binary encoding of an `RITInstance`: the encoded circuit paired with the binary
lists of radicands and exponents. -/
@[expose] def encRITInstance : RITInstance ↪ List Bool where
  toFun inst :=
    encPair encAlgebraicCircuit (encPair (encList encNat) (encList encNat))
      (⟨inst.numVars, inst.circuit⟩,
        (List.ofFn inst.radicands, List.ofFn fun i => (inst.exponents i : ℕ)))
  inj' a b h := by
    have h1 := Prod.mk.inj ((encPair encAlgebraicCircuit
      (encPair (encList encNat) (encList encNat))).injective h)
    have hcirc : (⟨a.numVars, a.circuit⟩ : Σ k, AlgebraicCircuit k) = ⟨b.numVars, b.circuit⟩ := h1.1
    have hlists := Prod.mk.inj h1.2
    have hrad : List.ofFn a.radicands = List.ofFn b.radicands := hlists.1
    have hexp : List.ofFn (fun i => (a.exponents i : ℕ)) =
        List.ofFn (fun i => (b.exponents i : ℕ)) := hlists.2
    cases a with
    | mk k₁ C₁ r₁ e₁ =>
      cases b with
      | mk k₂ C₂ r₂ e₂ =>
        dsimp only at hcirc hrad hexp
        rcases Sigma.mk.inj_iff.mp hcirc with ⟨rfl, hC⟩
        have hC' : C₁ = C₂ := eq_of_heq hC
        subst hC'
        have hr : r₁ = r₂ := List.ofFn_injective hrad
        have he : e₁ = e₂ := by
          have he' : (fun i => (e₁ i : ℕ)) = (fun i => (e₂ i : ℕ)) := List.ofFn_injective hexp
          funext i
          exact PNat.eq (congrFun he' i)
        subst hr he
        rfl

/-- Explicit pair-encoding formula for `encRITInstance inst`. -/
theorem encRITInstance_eq (inst : RITInstance) :
    encRITInstance inst =
      encPair encAlgebraicCircuit (encPair (encList encNat) (encList encNat))
        (⟨inst.numVars, inst.circuit⟩,
          (List.ofFn inst.radicands, List.ofFn fun i => (inst.exponents i : ℕ))) :=
  rfl

/-- Size parameter of an `RITInstance` as in `overview.tex` and `conp.tex`: maximum of
`numVars`, `circuit.size`, constant bit-length, and the bit-lengths of all radicands and
exponents. -/
@[expose] def ritSize (inst : RITInstance) : ℕ :=
  max (max inst.numVars inst.circuit.size)
    (max (Nat.size (circuitConstMax inst.circuit))
      (max (Finset.univ.sup fun i => Nat.size (inst.radicands i))
        (Finset.univ.sup fun i => Nat.size (inst.exponents i : ℕ))))

/-- Explicit maximum formula for `ritSize inst`. -/
theorem ritSize_eq_max (inst : RITInstance) :
    ritSize inst =
      max (max inst.numVars inst.circuit.size)
        (max (Nat.size (circuitConstMax inst.circuit))
          (max (Finset.univ.sup fun i => Nat.size (inst.radicands i))
            (Finset.univ.sup fun i => Nat.size (inst.exponents i : ℕ)))) :=
  rfl

/-- The Radical Identity Testing (`RIT`) decision problem: does
`f(a₁^(1/d₁), ..., a_k^(1/d_k)) = 0` in `ℝ`? -/
@[expose] def ritLanguage : Set RITInstance :=
  {inst | circuitEval inst.circuit
    (fun i => realRadical (inst.exponents i : ℕ) (inst.radicands i)) = 0}

/-- Membership characterization for `ritLanguage`. -/
theorem mem_ritLanguage_iff (inst : RITInstance) :
    inst ∈ ritLanguage ↔
      circuitEval inst.circuit
        (fun i => realRadical (inst.exponents i : ℕ) (inst.radicands i)) = 0 :=
  Iff.rfl

/-- Normal-form predicate for RIT instances (`conp.tex`, Section 3): positive pairwise coprime
radicands whose binomial polynomials `X ^ d_i - a_i` are irreducible over `ℚ`. -/
@[expose] def CoprimeRITSpec (inst : RITInstance) : Prop :=
  (∀ i, 0 < inst.radicands i) ∧
  Pairwise (fun i j => Nat.Coprime (inst.radicands i) (inst.radicands j)) ∧
  ∀ i, Irreducible (Polynomial.X ^ (inst.exponents i : ℕ) - Polynomial.C (inst.radicands i : ℚ))

/-- Componentwise characterization of `CoprimeRITSpec inst`. -/
theorem coprimeRITSpec_iff (inst : RITInstance) :
    CoprimeRITSpec inst ↔
      (∀ i, 0 < inst.radicands i) ∧
      Pairwise (fun i j => Nat.Coprime (inst.radicands i) (inst.radicands j)) ∧
      ∀ i, Irreducible
        (Polynomial.X ^ (inst.exponents i : ℕ) - Polynomial.C (inst.radicands i : ℚ)) :=
  Iff.rfl

/-- An instance of the `2-RIT` problem (`overview.tex`, Section 2.1; `corp.tex`, Section 4):
an algebraic circuit evaluated on square roots of rational primes `a₁, ..., a_k`. -/
@[ext]
structure TwoRITInstance where
  /-- Number of prime square-root inputs `k`. -/
  numVars : ℕ
  /-- Algebraic circuit representing `f(x₁, ..., x_k) ∈ ℤ[x₁, ..., x_k]`. -/
  circuit : AlgebraicCircuit numVars
  /-- Rational prime radicands `a₁, ..., a_k`. -/
  primes : Fin numVars → ℕ
  /-- Proof that every radicand is a rational prime. -/
  isPrime : ∀ i, (primes i).Prime

/-- Canonical binary encoding of a `TwoRITInstance`: the encoded circuit paired with the binary
list of prime radicands. -/
@[expose] def encTwoRITInstance : TwoRITInstance ↪ List Bool where
  toFun inst :=
    encPair encAlgebraicCircuit (encList encNat)
      (⟨inst.numVars, inst.circuit⟩, List.ofFn inst.primes)
  inj' a b h := by
    have h1 := Prod.mk.inj ((encPair encAlgebraicCircuit (encList encNat)).injective h)
    have hcirc : (⟨a.numVars, a.circuit⟩ : Σ k, AlgebraicCircuit k) = ⟨b.numVars, b.circuit⟩ := h1.1
    have hp : List.ofFn a.primes = List.ofFn b.primes := h1.2
    cases a with
    | mk k₁ C₁ p₁ hp₁ =>
      cases b with
      | mk k₂ C₂ p₂ hp₂ =>
        dsimp only at hcirc hp
        rcases Sigma.mk.inj_iff.mp hcirc with ⟨rfl, hC⟩
        have hC' : C₁ = C₂ := eq_of_heq hC
        subst hC'
        have hp' : p₁ = p₂ := List.ofFn_injective hp
        subst hp'
        rfl

/-- Forgetful embedding of a `TwoRITInstance` as an `RITInstance` with all exponents equal to
`2`. -/
@[expose] def TwoRITInstance.toRITInstance (inst : TwoRITInstance) : RITInstance where
  numVars := inst.numVars
  circuit := inst.circuit
  radicands := inst.primes
  exponents := fun _ => ⟨2, by omega⟩

/-- Number of variables of `inst.toRITInstance`. -/
theorem TwoRITInstance.toRITInstance_numVars (inst : TwoRITInstance) :
    inst.toRITInstance.numVars = inst.numVars :=
  rfl

/-- Underlying circuit of `inst.toRITInstance`. -/
theorem TwoRITInstance.toRITInstance_circuit (inst : TwoRITInstance) :
    inst.toRITInstance.circuit = inst.circuit :=
  rfl

/-- Radicands of `inst.toRITInstance`. -/
theorem TwoRITInstance.toRITInstance_radicands (inst : TwoRITInstance) :
    inst.toRITInstance.radicands = inst.primes :=
  rfl

/-- Exponents of `inst.toRITInstance`. -/
theorem TwoRITInstance.toRITInstance_exponents (inst : TwoRITInstance) :
    inst.toRITInstance.exponents = fun _ => ⟨2, by omega⟩ :=
  rfl

/-- Explicit size formula for `inst.toRITInstance`. -/
theorem ritSize_toRITInstance (inst : TwoRITInstance) :
    ritSize inst.toRITInstance =
      max (max inst.numVars inst.circuit.size)
        (max (Nat.size (circuitConstMax inst.circuit))
          (max (Finset.univ.sup fun i => Nat.size (inst.primes i))
            (Finset.univ.sup fun _ : Fin inst.numVars => Nat.size (2 : ℕ)))) :=
  rfl

/-- The `2-RIT` decision problem: does `f(√a₁, ..., √a_k) = 0` in `ℝ`? -/
@[expose] def twoRITLanguage : Set TwoRITInstance :=
  {inst | circuitEval inst.circuit (fun i => Real.sqrt (inst.primes i)) = 0}

/-- `twoRITLanguage` agrees with `ritLanguage` along `TwoRITInstance.toRITInstance`. -/
theorem mem_twoRITLanguage_iff (inst : TwoRITInstance) :
    inst ∈ twoRITLanguage ↔ inst.toRITInstance ∈ ritLanguage := by
  simp only [twoRITLanguage, ritLanguage, TwoRITInstance.toRITInstance, Set.mem_ofPred_eq,
    PNat.mk_coe, realRadical_two]

/-- An instance of the `Bounded-RIT` problem (`overview.tex`, Section 2.1): an `RITInstance`
equipped with a unary upper bound on the circuit degree. -/
@[ext]
structure BoundedRITInstance extends RITInstance where
  /-- Unary upper bound on the inductive degree of the circuit. -/
  degBound : ℕ
  /-- Validity of the degree bound. -/
  degree_le : circuitDegree circuit ≤ degBound

/-- Canonical encoding of a `BoundedRITInstance`, encoding `degBound` in unary. -/
@[expose] def encBoundedRITInstance : BoundedRITInstance ↪ List Bool where
  toFun inst := encPair encRITInstance encUnary (inst.toRITInstance, inst.degBound)
  inj' a b h := by
    have h1 := Prod.mk.inj ((encPair encRITInstance encUnary).injective h)
    have hr := h1.1
    have hd := h1.2
    cases a; cases b
    dsimp only at hr hd
    subst hr hd
    rfl

/-- The `Bounded-RIT` decision problem. -/
@[expose] def boundedRITLanguage : Set BoundedRITInstance :=
  {inst | inst.toRITInstance ∈ ritLanguage}

/-! ### 4. Prime counting and the Extended Riemann Hypothesis -/

/-- A rational prime `p` splits completely in the number field `K` if there are `[K : ℚ]`
prime ideals of `𝓞 K` lying above `p ℤ`. -/
@[expose] def SplitsCompletelyIn (K : Type*) [Field K] [NumberField K] (p : ℕ) : Prop :=
  p.Prime ∧ (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)).ncard = Module.finrank ℚ K

/-- `π₁(x)`: the number of rational primes `p ≤ x` that split completely in `𝓞 K`
(`conp.tex`, Section 3.2). -/
@[expose] noncomputable def splitPrimeCount (K : Type*) [Field K] [NumberField K] (x : ℝ) : ℕ :=
  (@Finset.filter ℕ (SplitsCompletelyIn K) (Classical.decPred _) (Finset.Icc 1 ⌊x⌋₊)).card

/-- Cardinality characterization of `splitPrimeCount K x` for any decidability instance on
`SplitsCompletelyIn K`. -/
theorem splitPrimeCount_eq_card (K : Type*) [Field K] [NumberField K] (x : ℝ)
    [DecidablePred (SplitsCompletelyIn K)] :
    splitPrimeCount K x = ((Finset.Icc 1 ⌊x⌋₊).filter (SplitsCompletelyIn K)).card := by
  unfold splitPrimeCount
  congr 1
  ext p
  simp

/-- `π_{n,a}(x)`: the number of rational primes `p < x` congruent to `a` modulo `n`
(`corp.tex`, Theorem `th:prime_density`). -/
@[expose] noncomputable def primesInAPCount (n a : ℕ) (x : ℝ) : ℕ :=
  ((Finset.range (Nat.ceil x)).filter fun p => p.Prime ∧ p ≡ a [MOD n]).card

/-- Cardinality characterization of `primesInAPCount n a x`. -/
theorem primesInAPCount_eq_card (n a : ℕ) (x : ℝ) :
    primesInAPCount n a x =
      ((Finset.range (Nat.ceil x)).filter fun p => p.Prime ∧ p ≡ a [MOD n]).card :=
  rfl

/-- Membership characterization for `primesInAPCount`: a prime `p` is counted iff
`(p : ℝ) < x` and `p ≡ a [MOD n]`. -/
theorem primesInAPCount_eq_card_filter_lt (n a : ℕ) {x : ℝ} (_hx : 0 ≤ x) :
    primesInAPCount n a x =
      ((Finset.range (Nat.ceil x)).filter
        fun p : ℕ => p.Prime ∧ (p : ℝ) < x ∧ p ≡ a [MOD n]).card := by
  unfold primesInAPCount
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]
  tauto

/-- The Extended Riemann Hypothesis (Dedekind-zeta GRH) for a number field `K`:
every zero of the meromorphically continued Dedekind zeta function `ζ_K(s)` in the open
critical strip `0 < Re(s) < 1` lies on the critical line `Re(s) = 1 / 2`. -/
@[expose] def DedekindRiemannHypothesis (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → TauCeti.LFunctions.dedekindZetaC K s = 0 → s.re = 1 / 2

end Papers.arxiv_2202_07961

end
