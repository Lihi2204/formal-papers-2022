module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Ezra and Ron D. Rothblum, "Small
   Circuits Imply Efficient Arthur-Merlin Protocols", lipics-itcs-2022-67, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.67. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.ModGates
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Papers.lipics_itcs_2022_67.InnerProductHIP

import CslibFrontier.Computability.Circuit.Boolean.Smolensky.Gates
import CslibFrontier.Computability.Circuit.Program
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# AM[2] Communication Complexity for Sparse Polynomials and AC⁰(⊕) (Theorem 7 & Corollary 8)

This module formalizes Section 2.3 of *Small Circuits Imply Efficient Arthur-Merlin Protocols*
(`lipics-itcs-2022-67`, DOI: `10.4230/LIPIcs.ITCS.2022.67`):

- **Sparse polynomials over `GF(2)`** (`SparsePoly`, `SparsePoly.eval`): polynomials in `(x, y)`
  with `N` monomials, viewed as `IP₂(u(x), v(y))` on `N`-bit locally computed vectors.
- **Theorem 7 (`theorem7_am2cc_sparse_poly_with_error`, `theorem7_am2cc_sparse_poly`)**: given a
  size-`S` `DNF ∘ T` circuit approximating `IP₂` on `N`-bit inputs with agreement `5 / 6 + ε`, any
  `N`-sparse polynomial `P(x, y)` admits an `AM[2]-CC` protocol with communication
  `O(log(S / ε) / ε²)`.
- **Randomized Razborov–Smolensky polynomials (`smolenskyPoly`, `smolenskyPoly_mem_lowDegree`,
  `smolenskyPoly_error_le`)**: over `ZMod 2`, any `AC⁰(⊕)` circuit of size `S` and depth `d`
  induces a uniform distribution over polynomials of degree at most `ℓ ^ d` that agrees with the
  circuit at every fixed input with probability at least `1 - S / 2 ^ ℓ`.
- **Corollary 8 (`corollary8_am2cc_ac0_parity_exact`, `corollary8_am2cc_ac0_parity`)**: combining
  randomized Razborov–Smolensky with Theorem 7 at error `1 / 6` yields an `AM[2]-CC` protocol for
  every `AC⁰(⊕)` circuit of size `S` and depth `d`.
-/

public section

namespace Papers.lipics_itcs_2022_67

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Finset

/-! ### Sparse Polynomials over `GF(2)` and Theorem 7 -/

/-- A polynomial over `GF(2)` in `2n` variables `(x, y)` represented as a sum of `N` monomials,
where the `i`-th monomial has coefficient `coeff i`, `x`-support `leftVars i`, and `y`-support
`rightVars i`. -/
structure SparsePoly (n N : ℕ) where
  /-- Boolean coefficient of each monomial. -/
  coeff : Fin N → Bool
  /-- Variables of `x` appearing in each monomial. -/
  leftVars : Fin N → Finset (Fin n)
  /-- Variables of `y` appearing in each monomial. -/
  rightVars : Fin N → Finset (Fin n)

/-- Evaluate an `N`-sparse polynomial on `(x, y) ∈ {0, 1}^n × {0, 1}^n` over `GF(2)`. -/
def SparsePoly.eval {n N : ℕ} (P : SparsePoly n N) (x y : BitString n) : Bool :=
  ∑ i : Fin N, P.coeff i * (∏ j ∈ P.leftVars i, x j) * (∏ j ∈ P.rightVars i, y j)

/-- Alice's locally computed `N`-bit monomial vector `u_i(x) = coeff i · ∏_{j ∈ leftVars i} x_j`. -/
def SparsePoly.aliceVec {n N : ℕ} (P : SparsePoly n N) (x : BitString n) : BitString N :=
  fun i ↦ P.coeff i * ∏ j ∈ P.leftVars i, x j

/-- Bob's locally computed `N`-bit monomial vector `v_i(y) = ∏_{j ∈ rightVars i} y_j`. -/
def SparsePoly.bobVec {n N : ℕ} (P : SparsePoly n N) (y : BitString n) : BitString N :=
  fun i ↦ ∏ j ∈ P.rightVars i, y j

/-- `P.eval x y` equals the `N`-bit inner product `IP₂(P.aliceVec x, P.bobVec y)`. -/
theorem SparsePoly.eval_eq_ip2 {n N : ℕ} (P : SparsePoly n N) (x y : BitString n) :
    P.eval x y = ip2 (P.aliceVec x) (P.bobVec y) := by
  rfl

/-- Pull back an `AM[2]-CC` protocol along local preprocessing functions `(f, g)`. -/
def AM2CC.pullback {X Y X' Y' : Type*} (Q : AM2CC X' Y') (f : X → X') (g : Y → Y') :
    AM2CC X Y where
  randBits := Q.randBits
  commBits := Q.commBits
  aliceDecide x r π := Q.aliceDecide (f x) r π
  bobDecide y r π := Q.bobDecide (g y) r π

theorem AM2CC.pullback_acceptProb {X Y X' Y' : Type*} (Q : AM2CC X' Y')
    (f : X → X') (g : Y → Y') (x : X) (y : Y) :
    (Q.pullback f g).acceptProb x y = Q.acceptProb (f x) (g y) := by
  rfl

/-- **Parametric Theorem 7 (`AM[2]-CC` for `N`-sparse polynomials with target error `δ`)**:
given a size-`S` circuit `C = DNF ∘ T` approximating `N`-bit `IP₂` on a `5 / 6 + ε` fraction of
inputs, any `N`-sparse polynomial `P` and target bit `b` admit an `AM[2]-CC` protocol deciding
`{(x, y) | P.eval x y = b}` with error `δ`, randomness
`≤ Nat.clog 2 ⌈((2 * N + 2 : ℕ) : ℝ) / (δ ^ 2 / 2)⌉₊`, and communication
`≤ (⌈(32 / 9) * log(2 / δ) / ε²⌉₊ + 1) * (3 * (Nat.clog 2 C.size + 1) +
6 * Nat.clog 2 ⌈(C.size : ℝ) / (ε / 2)⌉₊)`. -/
theorem theorem7_am2cc_sparse_poly_with_error {n N n' : ℕ} (C : DNFCompLinear (N + N) n')
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (happrox : C.ApproximatesIP2 (5 / 6 + ε)) (P : SparsePoly n N) (b : Bool) :
    ∃ Q : AM2CC (BitString n) (BitString n),
      Q.randBits ≤ Nat.clog 2 ⌈((2 * N + 2 : ℕ) : ℝ) / (δ ^ 2 / 2)⌉₊ ∧
      Q.commBits ≤
        (⌈(32 / 9 : ℝ) * Real.log (2 / δ) / ε ^ 2⌉₊ + 1) *
          (3 * (Nat.clog 2 C.size + 1) + 6 * Nat.clog 2 ⌈(C.size : ℝ) / (ε / 2)⌉₊) ∧
      Q.DecidesWithError δ {p : BitString n × BitString n | P.eval p.1 p.2 = b} := by
  obtain ⟨H, hr, hp, hq, hdec⟩ := lemma5_am2hip_langIP_with_error C hε hδ0 hδ1 happrox
  let H' : AM2HIP Unit n' := H.fixStmt b
  let Q₀ : AM2CC (BitString N) (BitString N) := H'.toAM2CC C.linear
  refine ⟨Q₀.pullback P.aliceVec P.bobVec, by rw [AM2CC.pullback, H'.toAM2CC_randBits]; exact hr,
    ?_, fun x y ↦ ?_⟩
  · change Q₀.commBits ≤ _
    rw [H'.toAM2CC_commBits]
    change H.proofBits + 2 * H.queryCount ≤ _
    linarith
  · rw [AM2CC.pullback_acceptProb]
    have hQ₀ : Q₀.DecidesWithError δ {p : BitString N × BitString N | ip2 p.1 p.2 = b} :=
      H'.toAM2CC_decidesWithError C.linear fun u p ↦ by
        cases u
        simpa [H', AM2HIP.fixStmt_acceptProb, mem_langIP] using hdec b p
    simpa [SparsePoly.eval_eq_ip2] using hQ₀ (P.aliceVec x) (P.bobVec y)

/-- **Theorem 7 (`AM[2]-CC` for `N`-sparse polynomials at standard error `1 / 3`)**: given a
size-`S` circuit `C = DNF ∘ T` approximating `N`-bit `IP₂` on a `5 / 6 + ε` fraction of inputs,
every `N`-sparse polynomial `P(x, y)` and target bit `b` admit an `AM[2]-CC` protocol deciding
`{(x, y) | P.eval x y = b}` with randomness `≤ Nat.clog 2 (C.size + 2) + 6` and communication
`≤ (⌈7 / ε²⌉₊ + 1) * (3 * (Nat.clog 2 C.size + 1) + 6 * Nat.clog 2 ⌈(C.size : ℝ) / (ε / 2)⌉₊)`.
-/
theorem theorem7_am2cc_sparse_poly {n N n' : ℕ} (C : DNFCompLinear (N + N) n')
    {ε : ℝ} (hε : 0 < ε) (happrox : C.ApproximatesIP2 (5 / 6 + ε))
    (P : SparsePoly n N) (b : Bool) :
    ∃ Q : AM2CC (BitString n) (BitString n),
      Q.randBits ≤ Nat.clog 2 (C.size + 2) + 6 ∧
      Q.commBits ≤
        (⌈(7 : ℝ) / ε ^ 2⌉₊ + 1) *
          (3 * (Nat.clog 2 C.size + 1) + 6 * Nat.clog 2 ⌈(C.size : ℝ) / (ε / 2)⌉₊) ∧
      Q.Decides {p : BitString n × BitString n | P.eval p.1 p.2 = b} := by
  obtain ⟨Q₀, hr, hc, hdec⟩ := corollary6_am2cc_langIP C hε happrox b
  refine ⟨Q₀.pullback P.aliceVec P.bobVec, hr, hc, fun x y ↦ ?_⟩
  rw [AM2CC.pullback_acceptProb]
  simpa [SparsePoly.eval_eq_ip2] using hdec (P.aliceVec x) (P.bobVec y)

/-! ### Randomized Razborov–Smolensky Polynomials over `ZMod 2` -/

/-- Sample space of random gate choices for a randomized Razborov–Smolensky approximation of an
`AC⁰(⊕)` circuit `C` with accuracy parameter `ℓ`: for each gate `k`, a tuple of `ℓ` subsets of its
input wires. -/
abbrev SmolenskySample {m g : ℕ} (P : Program Unbounded.extSignature m g) (ℓ : ℕ) : Type :=
  ∀ k : Fin g, Fin ℓ → Finset (Fin (Unbounded.extSignature.Arity (P.lines k).op))

/-- Randomized gate approximator over `ZMod 2` for a single operation of `AC⁰(⊕)`. -/
def randGateApprox (ℓ : ℕ) (op : Unbounded.extSignature.Op)
    (T : Fin ℓ → Finset (Fin (Unbounded.extSignature.Arity op)))
    (u : Fin (Unbounded.extSignature.Arity op) → ZMod 2) : ZMod 2 :=
  match op with
  | .ac .not => 1 - u 0
  | .ac (.or _) => Smolensky.orApprox 2 T u
  | .ac (.and _) => Smolensky.andApprox 2 T u
  | .gate _ => Smolensky.modApprox 2 u

private theorem randGateApprox_comp_mem {m ℓ D : ℕ} (hℓ : 1 ≤ ℓ) (op : Unbounded.extSignature.Op)
    (T : Fin ℓ → Finset (Fin (Unbounded.extSignature.Arity op)))
    {v : Fin (Unbounded.extSignature.Arity op) → BitString m → ZMod 2}
    (hv : ∀ a, v a ∈ lowDegree (ZMod 2) (Fin m) D) :
    (fun x ↦ randGateApprox ℓ op T fun a ↦ v a x) ∈ lowDegree (ZMod 2) (Fin m) (ℓ * D) := by
  cases op with
  | ac op =>
    cases op with
    | not =>
      exact lowDegree_mono (Nat.le_mul_of_pos_left D hℓ) (one_sub_mem_lowDegree (hv 0))
    | or _ =>
      simpa [randGateApprox] using Smolensky.orApprox_comp_mem (R := ZMod 2) 2 T hv
    | and _ =>
      simpa [randGateApprox] using Smolensky.andApprox_comp_mem (R := ZMod 2) 2 T hv
  | gate _ =>
    exact lowDegree_mono (Nat.le_mul_of_pos_left D hℓ)
      (by simpa [randGateApprox] using Smolensky.modApprox_comp_mem (R := ZMod 2) 2 hv)

private theorem card_randGateApprox_wrong_mul_le {ℓ : ℕ} (op : Unbounded.extSignature.Op)
    (u : Fin (Unbounded.extSignature.Arity op) → Bool) :
    #(univ.filter fun T : Fin ℓ → Finset (Fin (Unbounded.extSignature.Arity op)) ↦
        randGateApprox ℓ op T (fun a ↦ bitVal (ZMod 2) (u a)) ≠
          bitVal (ZMod 2) (Unbounded.extInterpretation (modGate 2) op u)) * 2 ^ ℓ ≤
      (2 ^ Unbounded.extSignature.Arity op) ^ ℓ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  cases op with
  | ac op =>
    cases op with
    | not =>
      simp [randGateApprox, Unbounded.extInterpretation, Unbounded.interpretation, bitVal_not]
    | or k =>
      exact Smolensky.card_orApprox_wrong_mul_le (R := ZMod 2) (p := 2) (ℓ := ℓ) u
    | and k =>
      have h := Smolensky.card_orApprox_wrong_mul_le (R := ZMod 2) (p := 2) (ℓ := ℓ)
        (fun j : Fin k ↦ !u j)
      have heq :
          (univ.filter fun T : Fin ℓ → Finset (Fin k) ↦
            randGateApprox ℓ (.ac (.and k)) T (fun a ↦ bitVal (ZMod 2) (u a)) ≠
              bitVal (ZMod 2) (Unbounded.extInterpretation (modGate 2) (.ac (.and k)) u)) =
          (univ.filter fun T : Fin ℓ → Finset (Fin k) ↦
            Smolensky.orApprox 2 T (fun a ↦ bitVal (ZMod 2) (!u a)) ≠
              bitVal (ZMod 2) (decide (∃ j : Fin k, (!u j) = true))) := by
        refine Finset.filter_congr fun T _ ↦ ?_
        have hd : decide (∀ j : Fin k, u j = true) = !decide (∃ j : Fin k, (!u j) = true) := by
          rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_true_iff, decide_eq_false_iff_not,
            not_exists]
          simp
        simp only [randGateApprox, Smolensky.andApprox, Unbounded.extInterpretation,
          Unbounded.interpretation, hd, bitVal_not, ne_eq, sub_right_inj]
      have h' :
          #(univ.filter fun T : Fin ℓ → Finset (Fin k) ↦
            Smolensky.orApprox 2 T (fun a ↦ bitVal (ZMod 2) (!u a)) ≠
              bitVal (ZMod 2) (decide (∃ j : Fin k, (!u j) = true))) * 2 ^ ℓ ≤
            (2 ^ k) ^ ℓ := h
      change #(univ.filter fun T : Fin ℓ → Finset (Fin k) ↦
          randGateApprox ℓ (.ac (.and k)) T (fun a ↦ bitVal (ZMod 2) (u a)) ≠
            bitVal (ZMod 2) (Unbounded.extInterpretation (modGate 2) (.ac (.and k)) u)) * 2 ^ ℓ ≤
          (2 ^ k) ^ ℓ
      rw [heq]
      exact h'
  | gate k =>
    have hmod : Smolensky.modApprox (R := ZMod 2) 2 (fun a ↦ bitVal (ZMod 2) (u a)) =
        bitVal (ZMod 2) (modGate 2 k u) := by
      have hsum : ∑ i : Fin k, bitVal (ZMod 2) (u i) =
          (#(univ.filter fun i : Fin k ↦ u i = true) : ZMod 2) := by
        rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by cases u i <;> simp [bitVal]
      have hnat := Smolensky.natCast_pow_eq_bitVal (R := ZMod 2) (p := 2)
        #(univ.filter fun i : Fin k ↦ u i = true)
      simpa [Smolensky.modApprox, hsum, modGate] using hnat
    simp [randGateApprox, Unbounded.extInterpretation, hmod]

/-- Wire-by-wire evaluation of the randomized Razborov–Smolensky polynomial on `P` for sample `ω`.
-/
def randWirePoly {m g : ℕ} (P : Program Unbounded.extSignature m g) (ℓ : ℕ)
    (ω : SmolenskySample P ℓ) : Wire m g → BitString m → ZMod 2
  | .input i => fun x ↦ bitVal (ZMod 2) (x i)
  | .gate k => fun x ↦
      randGateApprox ℓ (P.lines k).op (ω k) fun a ↦
        match _h : (P.lines k).wires a with
        | .input i => bitVal (ZMod 2) (x i)
        | .gate j => randWirePoly P ℓ ω (.gate j) x
termination_by w => match w with | .input _ => 0 | .gate k => k.val + 1
decreasing_by exact Nat.succ_lt_succ (P.lt_of_lines_wires_eq_gate k a j _h)

private theorem randWirePoly_gate {m g : ℕ} (P : Program Unbounded.extSignature m g) (ℓ : ℕ)
    (ω : SmolenskySample P ℓ) (k : Fin g) (x : BitString m) :
    randWirePoly P ℓ ω (.gate k) x =
      randGateApprox ℓ (P.lines k).op (ω k) fun a ↦ randWirePoly P ℓ ω ((P.lines k).wires a) x := by
  rw [randWirePoly]
  dsimp only
  congr 1
  funext a
  cases h : (P.lines k).wires a with
  | input i => rw [randWirePoly]
  | gate j => rfl

/-- Every wire polynomial in `randWirePoly` has degree at most `ℓ ^ (P.wireDepths w)`. -/
theorem randWirePoly_mem_lowDegree {m g : ℕ} (P : Program Unbounded.extSignature m g) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (ω : SmolenskySample P ℓ) (w : Wire m g) :
    randWirePoly P ℓ ω w ∈ lowDegree (ZMod 2) (Fin m) (ℓ ^ P.wireDepths w) := by
  refine P.wire_induction (P := fun w ↦
    randWirePoly P ℓ ω w ∈ lowDegree (ZMod 2) (Fin m) (ℓ ^ P.wireDepths w))
    (fun i ↦ ?_) (fun k ih ↦ ?_) w
  · simp only [Program.wireDepths_input, pow_zero, randWirePoly]
    exact bitVal_mem_lowDegree i
  · have hfun : randWirePoly P ℓ ω (.gate k) =
        fun x ↦ randGateApprox ℓ (P.lines k).op (ω k)
          fun a ↦ randWirePoly P ℓ ω ((P.lines k).wires a) x :=
      funext fun x ↦ randWirePoly_gate P ℓ ω k x
    rw [hfun, Program.wireDepths_gateWire]
    have hpos := P.depths_pos k
    have hdeg := randGateApprox_comp_mem hℓ (P.lines k).op (ω k) (D := ℓ ^ (P.depths k - 1))
      fun a ↦ lowDegree_mono
        (Nat.pow_le_pow_right hℓ (by have := P.wireDepths_lines_lt k a; omega)) (ih a)
    rw [show P.depths k = (P.depths k - 1) + 1 by omega, pow_succ']
    exact hdeg

/-- The randomized Razborov–Smolensky output polynomial for an `AC⁰(⊕)` circuit `C`. -/
def smolenskyPoly {m : ℕ} (C : Circuit Unbounded.extSignature m 1) (ℓ : ℕ)
    (ω : SmolenskySample C.program ℓ) : BitString m → ZMod 2 :=
  randWirePoly C.program ℓ ω (C.outputs 0)

theorem smolenskyPoly_mem_lowDegree {m : ℕ} (C : Circuit Unbounded.extSignature m 1) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (ω : SmolenskySample C.program ℓ) :
    smolenskyPoly C ℓ ω ∈ lowDegree (ZMod 2) (Fin m) (ℓ ^ C.depth) :=
  lowDegree_mono (Nat.pow_le_pow_right hℓ (C.outputDepths_le_depth 0))
    (randWirePoly_mem_lowDegree C.program hℓ ω (C.outputs 0))

/-- **Pointwise error bound for randomized Razborov–Smolensky**: for every fixed input `x`, the
fraction of samples `ω` on which `smolenskyPoly C ℓ ω x` disagrees with `C.eval` is at most
`C.size / 2 ^ ℓ`. -/
theorem smolenskyPoly_error_le {m : ℕ} (C : Circuit Unbounded.extSignature m 1) (ℓ : ℕ)
    (x : BitString m) :
    #(univ.filter fun ω : SmolenskySample C.program ℓ ↦
        smolenskyPoly C ℓ ω x ≠
          bitVal (ZMod 2) (C.eval (Unbounded.extInterpretation (modGate 2)) x 0)) * 2 ^ ℓ ≤
      C.size * Fintype.card (SmolenskySample C.program ℓ) := by
  classical
  let trueVal (w : Wire m C.size) : Bool :=
    C.program.trace (Unbounded.extInterpretation (modGate 2)) x w
  let gateBad (k : Fin C.size) : Finset (SmolenskySample C.program ℓ) :=
    univ.filter fun ω ↦
      randGateApprox ℓ (C.program.lines k).op (ω k)
        (fun a ↦ bitVal (ZMod 2) (trueVal ((C.program.lines k).wires a))) ≠
      bitVal (ZMod 2) (Unbounded.extInterpretation (modGate 2) (C.program.lines k).op
        (fun a ↦ trueVal ((C.program.lines k).wires a)))
  have hexact {ω : SmolenskySample C.program ℓ} (hgood : ∀ k, ω ∉ gateBad k)
      (w : Wire m C.size) :
      randWirePoly C.program ℓ ω w x = bitVal (ZMod 2) (trueVal w) := by
    refine C.program.wire_induction (P := fun w ↦
      randWirePoly C.program ℓ ω w x = bitVal (ZMod 2) (trueVal w))
      (fun i ↦ by simp [randWirePoly, trueVal]) (fun k ih ↦ ?_) w
    rw [randWirePoly_gate]
    have hk := hgood k
    simp only [gateBad, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
    have htr : trueVal (.gate k) =
        Unbounded.extInterpretation (modGate 2) (C.program.lines k).op
          (fun a ↦ trueVal ((C.program.lines k).wires a)) :=
      C.program.trace_gate (Unbounded.extInterpretation (modGate 2)) x k
    rw [htr, ← hk]
    congr 1
    funext a
    exact ih a
  have hsub : (univ.filter fun ω : SmolenskySample C.program ℓ ↦
      smolenskyPoly C ℓ ω x ≠
        bitVal (ZMod 2) (C.eval (Unbounded.extInterpretation (modGate 2)) x 0)) ⊆
      univ.biUnion gateBad := by
    intro ω hω
    by_contra hno
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hno
    exact (Finset.mem_filter.mp hω).2 (hexact hno (C.outputs 0))
  have hcard_gate (k : Fin C.size) :
      #(gateBad k) * 2 ^ ℓ ≤ Fintype.card (SmolenskySample C.program ℓ) := by
    let α : Fin C.size → Type := fun j ↦
      Fin ℓ → Finset (Fin (Unbounded.extSignature.Arity (C.program.lines j).op))
    let badK : Finset (α k) := univ.filter fun T ↦
      randGateApprox ℓ (C.program.lines k).op T
        (fun a ↦ bitVal (ZMod 2) (trueVal ((C.program.lines k).wires a))) ≠
      bitVal (ZMod 2) (Unbounded.extInterpretation (modGate 2) (C.program.lines k).op
        (fun a ↦ trueVal ((C.program.lines k).wires a)))
    let S : ∀ j : Fin C.size, Finset (α j) := fun j ↦
      if h : j = k then h ▸ badK else univ
    have hgate_eq : gateBad k = Fintype.piFinset S := by
      apply Finset.ext
      intro ω
      simp only [gateBad, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro h j
        dsimp only [S]
        split_ifs with hj
        · subst hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        · exact Finset.mem_univ _
      · intro h
        have hk := h k
        dsimp only [S] at hk
        simp only [↓reduceDIte, badK, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact hk
    have hcard_pi : #(gateBad k) =
        #badK * ∏ j ∈ (univ : Finset (Fin C.size)).erase k, Fintype.card (α j) := by
      rw [hgate_eq, Fintype.card_piFinset, ← Finset.mul_prod_erase univ _ (Finset.mem_univ k)]
      congr 1
      · simp [S]
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hne : j ≠ k := (Finset.mem_erase.mp hj).1
        simp [S, hne]
    have hcard_tot : Fintype.card (SmolenskySample C.program ℓ) =
        Fintype.card (α k) * ∏ j ∈ (univ : Finset (Fin C.size)).erase k, Fintype.card (α j) := by
      rw [Fintype.card_pi, ← Finset.mul_prod_erase univ _ (Finset.mem_univ k)]
    have hbadK_le : #badK * 2 ^ ℓ ≤ Fintype.card (α k) := by
      have h := card_randGateApprox_wrong_mul_le (ℓ := ℓ) (C.program.lines k).op
        (fun a ↦ trueVal ((C.program.lines k).wires a))
      have hcard_ak :
          Fintype.card (α k) = (2 ^ Unbounded.extSignature.Arity (C.program.lines k).op) ^ ℓ := by
        simp [α, Fintype.card_finset, Fintype.card_fin]
      rw [hcard_ak]
      exact h
    rw [hcard_pi, hcard_tot]
    calc #badK * (∏ j ∈ univ.erase k, Fintype.card (α j)) * 2 ^ ℓ
        = (#badK * 2 ^ ℓ) * ∏ j ∈ univ.erase k, Fintype.card (α j) := by ring
      _ ≤ Fintype.card (α k) * ∏ j ∈ univ.erase k, Fintype.card (α j) := by gcongr
  calc #(univ.filter fun ω : SmolenskySample C.program ℓ ↦
          smolenskyPoly C ℓ ω x ≠
            bitVal (ZMod 2) (C.eval (Unbounded.extInterpretation (modGate 2)) x 0)) * 2 ^ ℓ
      ≤ #(univ.biUnion gateBad) * 2 ^ ℓ := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (∑ k, #(gateBad k)) * 2 ^ ℓ := Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ k, #(gateBad k) * 2 ^ ℓ := Finset.sum_mul ..
    _ ≤ ∑ _k : Fin C.size, Fintype.card (SmolenskySample C.program ℓ) :=
        Finset.sum_le_sum fun k _ ↦ hcard_gate k
    _ = C.size * Fintype.card (SmolenskySample C.program ℓ) := by simp

/-! ### Converting Low-Degree Polynomials over `ZMod 2` to Sparse Polynomials -/

/-- Number of multilinear monomials of degree at most `D` on `2n` variables. -/
def numMonomials (n D : ℕ) : ℕ :=
  #{S : Finset (Fin (n + n)) | #S ≤ D}

theorem numMonomials_le_pow (n D : ℕ) : numMonomials n D ≤ (2 * n + 1) ^ D := by
  have h := Cslib.BitString.card_filter_card_le_le_pow (ι := Fin (n + n)) D
  simpa [numMonomials, Fintype.card_fin, two_mul] using h

/-- Every function in `lowDegree (ZMod 2) (Fin (n + n)) D` is represented by a `numMonomials n D`-
sparse polynomial over `GF(2)`. -/
theorem exists_sparsePoly_of_mem_lowDegree {n D : ℕ} {Q : BitString (n + n) → ZMod 2}
    (hQ : Q ∈ lowDegree (ZMod 2) (Fin (n + n)) D) :
    ∃ P : SparsePoly n (numMonomials n D),
      ∀ x y : BitString n, P.eval x y = bitEquiv (Q (Fin.append x y)) := by
  classical
  let M : Finset (Finset (Fin (n + n))) := univ.filter fun S : Finset (Fin (n + n)) ↦ #S ≤ D
  have hMcard : Fintype.card M = numMonomials n D := by
    rw [Fintype.card_coe]; rfl
  let enum : Fin (numMonomials n D) ≃ M := (Fintype.equivFinOfCardEq hMcard).symm
  -- Express `Q` as a `ZMod 2`-linear combination of monomials in `M`.
  have hspan : Q ∈ Submodule.span (ZMod 2) (Set.range fun i : Fin (numMonomials n D) ↦
      monomial (ZMod 2) (enum i).1) := by
    have hsub : (monomial (ZMod 2) '' {S : Finset (Fin (n + n)) | #S ≤ D}) ⊆
        Set.range (fun i : Fin (numMonomials n D) ↦ monomial (ZMod 2) (enum i).1) := by
      rintro _ ⟨S, hS, rfl⟩
      have hSm : S ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩
      exact ⟨enum.symm ⟨S, hSm⟩, by simp⟩
    exact Submodule.span_mono hsub hQ
  rw [Submodule.mem_span_range_iff_exists_fun] at hspan
  obtain ⟨c, hc⟩ := hspan
  let leftS (i : Fin (numMonomials n D)) : Finset (Fin n) :=
    univ.filter fun a : Fin n ↦ Fin.castAdd n a ∈ (enum i).1
  let rightS (i : Fin (numMonomials n D)) : Finset (Fin n) :=
    univ.filter fun b : Fin n ↦ Fin.natAdd n b ∈ (enum i).1
  refine ⟨⟨fun i ↦ bitEquiv (c i), leftS, rightS⟩, fun x y ↦ ?_⟩
  have hQxy : Q (Fin.append x y) =
      ∑ i : Fin (numMonomials n D), c i * monomial (ZMod 2) (enum i).1 (Fin.append x y) := by
    rw [← hc]
    simp [Finset.sum_apply, smul_eq_mul]
  rw [hQxy, map_sum, SparsePoly.eval]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, mul_assoc]
  congr 1
  have hmon : bitEquiv (monomial (ZMod 2) (enum i).1 (Fin.append x y)) =
      (∏ j ∈ leftS i, x j) * (∏ j ∈ rightS i, y j) := by
    have hL : (∏ j ∈ leftS i, x j) = if ∀ a ∈ leftS i, x a = true then true else false := by
      by_cases h : ∀ a ∈ leftS i, x a = true
      · rw [ite_eq_left h]
        exact Finset.prod_eq_one fun a ha ↦ h a ha
      · rw [ite_eq_right h]
        push Not at h
        obtain ⟨a, ha, hfa⟩ := h
        have hfalse : x a = false := Bool.eq_false_iff.mpr hfa
        exact Finset.prod_eq_zero ha hfalse
    have hR : (∏ j ∈ rightS i, y j) = if ∀ b ∈ rightS i, y b = true then true else false := by
      by_cases h : ∀ b ∈ rightS i, y b = true
      · rw [ite_eq_left h]
        exact Finset.prod_eq_one fun b hb ↦ h b hb
      · rw [ite_eq_right h]
        push Not at h
        obtain ⟨b, hb, hfb⟩ := h
        have hfalse : y b = false := Bool.eq_false_iff.mpr hfb
        exact Finset.prod_eq_zero hb hfalse
    rw [monomial_apply, hL, hR]
    have hiff : (∀ k ∈ (enum i).1, Fin.append x y k = true) ↔
        (∀ a ∈ leftS i, x a = true) ∧ (∀ b ∈ rightS i, y b = true) := by
      constructor
      · intro hall
        exact ⟨fun a ha ↦ by simpa only [Fin.append_left] using hall _ (Finset.mem_filter.mp ha).2,
          fun b hb ↦ by simpa only [Fin.append_right] using hall _ (Finset.mem_filter.mp hb).2⟩
      · rintro ⟨h1, h2⟩ k hk
        refine Fin.addCases (fun a ha ↦ ?_) (fun b hb ↦ ?_) k hk
        · simpa only [Fin.append_left] using h1 a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
        · simpa only [Fin.append_right] using h2 b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
    by_cases h1 : ∀ a ∈ leftS i, x a = true <;> by_cases h2 : ∀ b ∈ rightS i, y b = true
    · have h12 : ∀ k ∈ (enum i).1, Fin.append x y k = true := hiff.mpr ⟨h1, h2⟩
      rw [ite_eq_left h12, ite_eq_left h1, ite_eq_left h2]; rfl
    · have h12 : ¬∀ k ∈ (enum i).1, Fin.append x y k = true := fun h ↦ h2 (hiff.mp h).2
      rw [ite_eq_right h12, ite_eq_left h1, ite_eq_right h2]; rfl
    · have h12 : ¬∀ k ∈ (enum i).1, Fin.append x y k = true := fun h ↦ h1 (hiff.mp h).1
      rw [ite_eq_right h12, ite_eq_right h1, ite_eq_left h2]; rfl
    · have h12 : ¬∀ k ∈ (enum i).1, Fin.append x y k = true := fun h ↦ h1 (hiff.mp h).1
      rw [ite_eq_right h12, ite_eq_right h1, ite_eq_right h2]; rfl
  exact hmon.symm

/-! ### Corollary 8: AM[2]-CC for `AC⁰(⊕)` Circuits -/

/-- **Corollary 8 (Exact Finite Form)**: given an `AC⁰(⊕)` circuit `C` on `2n` inputs, let
`ℓ = max 1 (Nat.clog 2 (6 * C.size))` and `N = numMonomials n (ℓ ^ C.depth) ≤ (2n + 1)^(ℓ ^ d)`.
If for some `K ≥ N` there exists a size-`S₀` `DNF ∘ T` circuit `C_ip` approximating `K`-bit `IP₂`
on a `5 / 6 + ε` fraction of inputs, then `C` admits an `AM[2]-CC` protocol with communication
`≤ (⌈9 / ε²⌉₊ + 1) * (3 * (Nat.clog 2 C_ip.size + 1) +
  6 * Nat.clog 2 ⌈(C_ip.size : ℝ) / (ε / 2)⌉₊)`. -/
theorem corollary8_am2cc_ac0_parity_exact {n K n' : ℕ}
    (C : Circuit Unbounded.extSignature (n + n) 1)
    (hK : numMonomials n ((max 1 (Nat.clog 2 (6 * C.size))) ^ C.depth) ≤ K)
    (C_ip : DNFCompLinear (K + K) n') {ε : ℝ} (hε : 0 < ε)
    (happrox : C_ip.ApproximatesIP2 (5 / 6 + ε)) (b : Bool) :
    ∃ Q : AM2CC (BitString n) (BitString n),
      Q.commBits ≤
        (⌈(9 : ℝ) / ε ^ 2⌉₊ + 1) *
          (3 * (Nat.clog 2 C_ip.size + 1) + 6 * Nat.clog 2 ⌈(C_ip.size : ℝ) / (ε / 2)⌉₊) ∧
      Q.Decides {p : BitString n × BitString n |
        C.eval (Unbounded.extInterpretation (modGate 2)) (Fin.append p.1 p.2) 0 = b} := by
  classical
  let ℓ : ℕ := max 1 (Nat.clog 2 (6 * C.size))
  have hℓ : 1 ≤ ℓ := le_max_left 1 _
  let D : ℕ := ℓ ^ C.depth
  let N : ℕ := numMonomials n D
  -- Obtain an `AM[2]-HIP` for `K`-bit `L_IP` with error `1 / 6`, then pad down to `N ≤ K`.
  obtain ⟨H, _hr, hp, hq, hdecK⟩ := lemma5_am2hip_langIP_with_error C_ip hε
    (by norm_num : (0 : ℝ) < 1 / 6) (by norm_num : (1 / 6 : ℝ) < 1 / 2) happrox
  have hdecN := am2hip_langIP_pad hK C_ip.linear H hdecK
  let T_N : LinearCode (N + N) n' := C_ip.linear.comp (padPairLinearMap hK)
  let Q_ip : AM2CC (BitString N) (BitString N) := (H.fixStmt b).toAM2CC T_N
  have hQ_ip : Q_ip.DecidesWithError (1 / 6) {p : BitString N × BitString N | ip2 p.1 p.2 = b} :=
    (H.fixStmt b).toAM2CC_decidesWithError T_N fun u p ↦ by
      cases u
      simpa [T_N, AM2HIP.fixStmt_acceptProb, mem_langIP] using hdecN b p
  -- Represent each randomized Razborov–Smolensky polynomial as an `N`-sparse polynomial.
  let polyOf (ω : SmolenskySample C.program ℓ) : SparsePoly n N :=
    (exists_sparsePoly_of_mem_lowDegree (smolenskyPoly_mem_lowDegree C hℓ ω)).choose
  have hpolyOf (ω : SmolenskySample C.program ℓ) (x y : BitString n) :
      (polyOf ω).eval x y = bitEquiv (smolenskyPoly C ℓ ω (Fin.append x y)) :=
    (exists_sparsePoly_of_mem_lowDegree (smolenskyPoly_mem_lowDegree C hℓ ω)).choose_spec x y
  -- Identify `SmolenskySample C.program ℓ` with `BitString r_smol`.
  let r_smol : ℕ := ∑ k : Fin C.size, Unbounded.extSignature.Arity (C.program.lines k).op * ℓ
  have hcard_smol : Fintype.card (SmolenskySample C.program ℓ) = 2 ^ r_smol := by
    rw [Fintype.card_pi]
    have hterm (k : Fin C.size) :
        Fintype.card (Fin ℓ → Finset (Fin (Unbounded.extSignature.Arity (C.program.lines k).op))) =
          2 ^ (Unbounded.extSignature.Arity (C.program.lines k).op * ℓ) := by
      simp [Fintype.card_finset, Fintype.card_fin, pow_mul]
    simp only [hterm]
    exact Finset.prod_pow_eq_pow_sum ..
  let eSmol : BitString r_smol ≃ SmolenskySample C.program ℓ :=
    ((Fintype.equivFin (BitString r_smol)).trans
      (finCongr (by simp [Fintype.card_bool, Fintype.card_fin]))).trans
      ((Fintype.equivFinOfCardEq hcard_smol).symm)
  -- Combined `AM[2]-CC` protocol: Arthur sends `(r₁, r₂)` giving `ω = eSmol r₁` and `Q_ip` coins.
  let Q : AM2CC (BitString n) (BitString n) :=
    { randBits := r_smol + Q_ip.randBits
      commBits := Q_ip.commBits
      aliceDecide := fun x r π ↦
        Q_ip.aliceDecide ((polyOf (eSmol (fstBits r))).aliceVec x) (sndBits r) π
      bobDecide := fun y r π ↦
        Q_ip.bobDecide ((polyOf (eSmol (fstBits r))).bobVec y) (sndBits r) π }
  -- Bound communication using `(32 / 9) * Real.log 12 ≤ 9`.
  have hlog12 : (32 / 9 : ℝ) * Real.log (2 / (1 / 6 : ℝ)) ≤ 9 := by
    have h12 : (2 : ℝ) / (1 / 6 : ℝ) = 12 := by norm_num
    rw [h12]
    have hle : Real.log 12 ≤ 81 / 32 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 81 / 32 by norm_num) 7
      have hnum : (12 : ℝ) ≤ ∑ i ∈ Finset.range 7, (81 / 32 : ℝ) ^ i / i.factorial := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      linarith
    linarith
  have hm_le : ⌈(32 / 9 : ℝ) * Real.log (2 / (1 / 6 : ℝ)) / ε ^ 2⌉₊ ≤ ⌈(9 : ℝ) / ε ^ 2⌉₊ :=
    Nat.ceil_mono (by gcongr)
  refine ⟨Q, ?_, fun x y ↦ ?_⟩
  · change Q_ip.commBits ≤ _
    rw [(H.fixStmt b).toAM2CC_commBits]
    change H.proofBits + 2 * H.queryCount ≤ _
    have hp' : H.proofBits ≤ (⌈(9 : ℝ) / ε ^ 2⌉₊ + 1) * (3 * (Nat.clog 2 C_ip.size + 1)) :=
      hp.trans (by gcongr)
    have hq' : H.queryCount ≤
        (⌈(9 : ℝ) / ε ^ 2⌉₊ + 1) * (3 * Nat.clog 2 ⌈(C_ip.size : ℝ) / (ε / 2)⌉₊) :=
      hq.trans (by gcongr)
    linarith
  · -- Compute `Q.acceptProb x y` as the average over `ω : SmolenskySample C.program ℓ` of
    -- `Q_ip.acceptProb ((polyOf ω).aliceVec x) ((polyOf ω).bobVec y)`.
    have hacc_avg : Q.acceptProb x y =
        (∑ ω : SmolenskySample C.program ℓ,
          Q_ip.acceptProb ((polyOf ω).aliceVec x) ((polyOf ω).bobVec y)) / (2 ^ r_smol : ℝ) := by
      have hcard_split :
          ((univ.filter fun r : BitString (r_smol + Q_ip.randBits) ↦
              ∃ π : BitString Q_ip.commBits, Q.accepts x y r π = true).card : ℝ) =
          ∑ ω : SmolenskySample C.program ℓ,
            ((univ.filter fun r₂ : BitString Q_ip.randBits ↦
              ∃ π : BitString Q_ip.commBits,
                Q_ip.accepts ((polyOf ω).aliceVec x) ((polyOf ω).bobVec y) r₂ π = true).card
              : ℝ) := by
        have hnat :
            (univ.filter fun r : BitString (r_smol + Q_ip.randBits) ↦
                ∃ π : BitString Q_ip.commBits, Q.accepts x y r π = true).card =
            ∑ r₁ : BitString r_smol,
              (univ.filter fun r₂ : BitString Q_ip.randBits ↦
                ∃ π : BitString Q_ip.commBits,
                  Q_ip.accepts ((polyOf (eSmol r₁)).aliceVec x)
                    ((polyOf (eSmol r₁)).bobVec y) r₂ π = true).card := by
          rw [Finset.card_filter]
          simp_rw [Finset.card_filter]
          rw [← Fintype.sum_prod_type']
          refine Fintype.sum_equiv (Fin.appendEquiv r_smol Q_ip.randBits).symm _ _ fun r ↦ ?_
          have hr1 : fstBits r = ((Fin.appendEquiv r_smol Q_ip.randBits).symm r).1 := rfl
          have hr2 : sndBits r = ((Fin.appendEquiv r_smol Q_ip.randBits).symm r).2 := rfl
          simp only [Q, AM2CC.accepts_eq, hr1, hr2]
          congr 1
        rw [hnat, Nat.cast_sum]
        exact Fintype.sum_equiv eSmol _ _ fun _ ↦ rfl
      rw [AM2CC.acceptProb_eq]
      simp_rw [AM2CC.acceptProb_eq]
      change ((univ.filter fun r : BitString (r_smol + Q_ip.randBits) ↦
          ∃ π : BitString Q_ip.commBits, Q.accepts x y r π = true).card : ℝ) /
          (2 ^ (r_smol + Q_ip.randBits) : ℝ) = _
      rw [hcard_split, pow_add, div_mul_eq_div_div_swap, Finset.sum_div]
    -- Bound the fraction of `ω` where `polyOf ω` disagrees with `C.eval`.
    let z : BitString (n + n) := Fin.append x y
    let badSmol : Finset (SmolenskySample C.program ℓ) :=
      univ.filter fun ω ↦ (polyOf ω).eval x y ≠ C.eval (Unbounded.extInterpretation (modGate 2)) z 0
    have hbad_le : (badSmol.card : ℝ) / (2 ^ r_smol : ℝ) ≤ 1 / 6 := by
      have hcard_eq : badSmol.card =
          #(univ.filter fun ω : SmolenskySample C.program ℓ ↦
            smolenskyPoly C ℓ ω z ≠
              bitVal (ZMod 2) (C.eval (Unbounded.extInterpretation (modGate 2)) z 0)) := by
        congr 1
        refine Finset.filter_congr fun ω _ ↦ ?_
        rw [hpolyOf ω x y]
        have hbv : bitEquiv (bitVal (ZMod 2)
            (C.eval (Unbounded.extInterpretation (modGate 2)) z 0)) =
            C.eval (Unbounded.extInterpretation (modGate 2)) z 0 := by
          cases C.eval (Unbounded.extInterpretation (modGate 2)) z 0 <;> rfl
        exact ⟨fun h heq ↦ h (by rw [heq, hbv]), fun h heq ↦ h (bitEquiv.injective (by rwa [hbv]))⟩
      have herr := smolenskyPoly_error_le C ℓ z
      rw [← hcard_eq, hcard_smol] at herr
      have h6S : 6 * C.size ≤ 2 ^ ℓ :=
        (Nat.le_pow_clog one_lt_two (6 * C.size)).trans
          (Nat.pow_le_pow_right (by norm_num) (le_max_right 1 _))
      have hmul6 : badSmol.card * 6 ≤ 2 ^ r_smol := by
        have h1 : badSmol.card * (6 * C.size) ≤ C.size * 2 ^ r_smol :=
          (Nat.mul_le_mul_left _ h6S).trans herr
        rcases Nat.eq_zero_or_pos C.size with hs0 | hspos
        · have hb0 : badSmol.card = 0 := by
            have : badSmol.card * 2 ^ ℓ = 0 := Nat.eq_zero_of_le_zero (by simpa [hs0] using herr)
            exact (Nat.mul_eq_zero.mp this).resolve_right (by positivity)
          simp [hb0]
        · exact Nat.le_of_mul_le_mul_right
            (by linarith : badSmol.card * 6 * C.size ≤ 2 ^ r_smol * C.size) hspos
      rw [div_le_iff₀ (by positivity)]
      have hmul6R : (badSmol.card : ℝ) * 6 ≤ (2 ^ r_smol : ℝ) := by exact_mod_cast hmul6
      linarith
    have hprob_bounds (ω : SmolenskySample C.program ℓ) :
        0 ≤ Q_ip.acceptProb ((polyOf ω).aliceVec x) ((polyOf ω).bobVec y) ∧
        Q_ip.acceptProb ((polyOf ω).aliceVec x) ((polyOf ω).bobVec y) ≤ 1 := by
      rw [AM2CC.acceptProb_eq]
      refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq
        (by simp [Finset.card_univ, Fintype.card_bool, Fintype.card_fin])
    have hpos_smol : (0 : ℝ) < 2 ^ r_smol := by positivity
    have hgood_card :
        ((univ.filter fun ω : SmolenskySample C.program ℓ ↦ ω ∉ badSmol).card : ℝ) +
        (badSmol.card : ℝ) = (2 ^ r_smol : ℝ) := by
      have hnat := card_filter_add_card_filter_not
        (s := (univ : Finset (SmolenskySample C.program ℓ))) (fun ω ↦ ω ∈ badSmol)
      have hfilt : (univ.filter fun ω : SmolenskySample C.program ℓ ↦ ω ∈ badSmol) = badSmol := by
        ext ω; simp
      rw [hfilt] at hnat
      have hcard_u : (univ : Finset (SmolenskySample C.program ℓ)).card = 2 ^ r_smol := by
        simpa [Finset.card_univ] using hcard_smol
      rw [hcard_u] at hnat
      exact_mod_cast (by rw [add_comm]; exact hnat)
    rw [hacc_avg]
    constructor
    · intro hmem
      have hfx : C.eval (Unbounded.extInterpretation (modGate 2)) z 0 = b := hmem
      have hsum_ge :
          ((univ.filter fun ω : SmolenskySample C.program ℓ ↦ ω ∉ badSmol).card : ℝ) * (5 / 6) ≤
          ∑ ω : SmolenskySample C.program ℓ,
            Q_ip.acceptProb ((polyOf ω).aliceVec x) ((polyOf ω).bobVec y) := by
        calc ((univ.filter fun ω : SmolenskySample C.program ℓ ↦ ω ∉ badSmol).card : ℝ) * (5 / 6)
            = ∑ _ω ∈ univ.filter fun ω : SmolenskySample C.program ℓ ↦ ω ∉ badSmol,
                (5 / 6 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ ω ∈ univ.filter fun ω : SmolenskySample C.program ℓ ↦ ω ∉ badSmol,
                Q_ip.acceptProb ((polyOf ω).aliceVec x) ((polyOf ω).bobVec y) := by
              refine Finset.sum_le_sum fun ω hω ↦ ?_
              have hgood : (polyOf ω).eval x y = b := by
                have := (Finset.mem_filter.mp hω).2
                simp only [badSmol, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
                exact this.trans hfx
              have h1 := (hQ_ip ((polyOf ω).aliceVec x) ((polyOf ω).bobVec y)).1
                (by simpa [SparsePoly.eval_eq_ip2] using hgood)
              linarith
          _ ≤ ∑ ω : SmolenskySample C.program ℓ,
                Q_ip.acceptProb ((polyOf ω).aliceVec x) ((polyOf ω).bobVec y) :=
              Finset.sum_le_univ_sum_of_nonneg fun ω ↦ (hprob_bounds ω).1
      rw [le_div_iff₀ hpos_smol]
      rw [div_le_iff₀ hpos_smol] at hbad_le
      linarith
    · intro hnmem
      have hfx : C.eval (Unbounded.extInterpretation (modGate 2)) z 0 ≠ b := hnmem
      have hsum_le :
          ∑ ω : SmolenskySample C.program ℓ,
            Q_ip.acceptProb ((polyOf ω).aliceVec x) ((polyOf ω).bobVec y) ≤
          ((univ.filter fun ω : SmolenskySample C.program ℓ ↦ ω ∉ badSmol).card : ℝ) * (1 / 6) +
          (badSmol.card : ℝ) := by
        have hpt (ω : SmolenskySample C.program ℓ) :
            Q_ip.acceptProb ((polyOf ω).aliceVec x) ((polyOf ω).bobVec y) ≤
              (if ω ∉ badSmol then (1 / 6 : ℝ) else 0) + (if ω ∈ badSmol then (1 : ℝ) else 0) := by
          by_cases h : ω ∈ badSmol
          · simp only [h, not_true_eq_false, ↓reduceIte, zero_add]
            exact (hprob_bounds ω).2
          · simp only [h, not_false_eq_true, ↓reduceIte, add_zero]
            have hgood : (polyOf ω).eval x y ≠ b := by
              simp only [badSmol, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h
              exact h.symm ▸ hfx
            exact (hQ_ip ((polyOf ω).aliceVec x) ((polyOf ω).bobVec y)).2
              (by simpa [SparsePoly.eval_eq_ip2] using hgood)
        calc ∑ ω : SmolenskySample C.program ℓ,
              Q_ip.acceptProb ((polyOf ω).aliceVec x) ((polyOf ω).bobVec y)
            ≤ ∑ ω : SmolenskySample C.program ℓ,
                ((if ω ∉ badSmol then (1 / 6 : ℝ) else 0) + (if ω ∈ badSmol then (1 : ℝ) else 0)) :=
              Finset.sum_le_sum fun ω _ ↦ hpt ω
          _ = ((univ.filter fun ω : SmolenskySample C.program ℓ ↦ ω ∉ badSmol).card : ℝ) * (1 / 6) +
              (badSmol.card : ℝ) := by
              simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, smul_zero,
                add_zero, nsmul_eq_mul, mul_one]
              congr 1
              exact_mod_cast congrArg Finset.card
                (by ext ω; simp : (univ.filter fun ω : SmolenskySample C.program ℓ ↦ ω ∈ badSmol) =
                  badSmol)
      rw [div_le_iff₀ hpos_smol]
      rw [div_le_iff₀ hpos_smol] at hbad_le
      linarith

/-- **Corollary 8 (Family Form for `AC⁰(⊕)`)**: suppose that for every `k` there exists a linear
code `T_k : {0,1}^{2k} → {0,1}^{ℓ(k)}` and a `DNF ∘ T_k` circuit `C_ip k` of size `S₀ (2 * k)`
computing `IP₂` on at least a `5 / 6 + ε` fraction of `k`-bit inputs. Then for any `AC⁰(⊕)` circuit
`C` on `2n` inputs of size `S = C.size` and depth `d = C.depth`, letting
`K = (2 * n + 1) ^ ((max 1 (Nat.clog 2 (6 * S))) ^ d)`, there exists an `AM[2]-CC` protocol for `C`
with communication at most `(⌈9 / ε²⌉₊ + 1) * (3 * (Nat.clog 2 (S₀ (2 * K)) + 1) +
6 * Nat.clog 2 ⌈(S₀ (2 * K) : ℝ) / (ε / 2)⌉₊)`. -/
theorem corollary8_am2cc_ac0_parity (S₀ ℓ_code : ℕ → ℕ) {ε : ℝ} (hε : 0 < ε)
    (hHyp : ∀ k, ∃ C_ip : DNFCompLinear (k + k) (ℓ_code k),
      C_ip.size = S₀ (2 * k) ∧ C_ip.ApproximatesIP2 (5 / 6 + ε))
    {n : ℕ} (C : Circuit Unbounded.extSignature (n + n) 1) (b : Bool) :
    let K : ℕ := (2 * n + 1) ^ ((max 1 (Nat.clog 2 (6 * C.size))) ^ C.depth)
    ∃ Q : AM2CC (BitString n) (BitString n),
      Q.commBits ≤
        (⌈(9 : ℝ) / ε ^ 2⌉₊ + 1) *
          (3 * (Nat.clog 2 (S₀ (2 * K)) + 1) +
            6 * Nat.clog 2 ⌈(S₀ (2 * K) : ℝ) / (ε / 2)⌉₊) ∧
      Q.Decides {p : BitString n × BitString n |
        C.eval (Unbounded.extInterpretation (modGate 2)) (Fin.append p.1 p.2) 0 = b} := by
  intro K
  obtain ⟨C_ip, hsz, happrox⟩ := hHyp K
  have hK : numMonomials n ((max 1 (Nat.clog 2 (6 * C.size))) ^ C.depth) ≤ K :=
    numMonomials_le_pow n _
  obtain ⟨Q, hcomm, hdec⟩ := corollary8_am2cc_ac0_parity_exact C hK C_ip hε happrox b
  rw [hsz] at hcomm
  exact ⟨Q, hcomm, hdec⟩

end Papers.lipics_itcs_2022_67
