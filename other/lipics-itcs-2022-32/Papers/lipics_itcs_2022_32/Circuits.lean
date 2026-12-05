module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Bund, Christoph Lenzen, and Moti
   Medina, "Small Hazard-Free Transducers", lipics-itcs-2022-32, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.32. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Composition
public import CslibFrontier.Computability.Circuit.Monotone.Basic
public import CslibFrontier.Computability.Circuit.Parallel
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Log
public import Papers.lipics_itcs_2022_32.Kleene
import Cslib.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.MapOp
import CslibFrontier.Computability.Circuit.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Hazard-Free Circuit Primitives: OR-Trees, Multiplexers, and Matrix Multiplication

This module constructs the hazard-free circuit building blocks used in Section 3.3 of
Bund, Lenzen, and Medina ("Small Hazard-Free Transducers", LIPIcs ITCS 2022,
DOI: 10.4230/LIPIcs.ITCS.2022.32):

- Balanced monotone OR-trees (`orTreeCircuit`): exact size `m - 1` and depth `≤ Nat.clog 2 m`
  for `m ≥ 1`, computing Kleene disjunction `Finset.univ.sup`.
- Hazard-free 1-bit multiplexer (`mux1Circuit`, 6 gates, depth 3) and `ℓ`-input `b`-bit
  multiplexer (`muxCircuit`, Definition 12 & Corollary 13: size `≤ 6 * 2^ℓ * b`, depth `≤ 3 * ℓ`).
- Hazard-free Boolean matrix multiplication (`boolMatMul`, `kleeneMatMul`, `matMulCircuit`,
  Corollary 14: size `(2 * β - 1) * α * γ`, depth `≤ Nat.clog 2 β + 1`), associativity
  (Observation 15), monotone resolutions (`monotoneRes`, Definition 17), and the monotone
  resolution characterization (Lemma 18).
-/

public section

namespace Papers.lipics_itcs_2022_32

open Cslib.Logic.Kleene
open Cslib.Circuits

/-! ### Helper Bounds on `Nat.clog` and `Circuit.parallel` -/

/-- Depth of `Circuit.parallel c d` is at most `max c.depth d.depth`. -/
theorem depth_parallel_le {σ : Signature} {n m p q : ℕ}
    (c : Circuit σ n m) (d : Circuit σ p q) :
    (c.parallel d).depth ≤ max c.depth d.depth := by
  unfold Circuit.parallel
  refine (Circuit.depth_append_le _ _).trans ?_
  have hc : (c.comp (Circuit.wiring σ (Fin.castAdd p))).depth ≤ c.depth := by
    simpa [Circuit.depth_wiring] using
      Circuit.depth_comp_le c (Circuit.wiring σ (Fin.castAdd p))
  have hd : (d.comp (Circuit.wiring σ (Fin.natAdd n))).depth ≤ d.depth := by
    simpa [Circuit.depth_wiring] using
      Circuit.depth_comp_le d (Circuit.wiring σ (Fin.natAdd n))
  exact max_le_max hc hd

/-- Halving reduces `Nat.clog 2` by at least 1 for `m ≥ 2`. -/
theorem clog_div_two_add_one_le {m : ℕ} (hm : 2 ≤ m) :
    Nat.clog 2 ((m + 1) / 2) + 1 ≤ Nat.clog 2 m := by
  set d := Nat.clog 2 m
  have hd : 1 ≤ d := by
    have h0 : 1 < m := by omega
    exact Nat.clog_pos (by omega) h0
  have hm_le : m ≤ 2 ^ d := Nat.le_pow_clog (by omega) m
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [show d = d - 1 + 1 by omega, pow_succ, mul_comm]
  have hhalf : (m + 1) / 2 ≤ 2 ^ (d - 1) := by omega
  have hclog : Nat.clog 2 ((m + 1) / 2) ≤ d - 1 :=
    (Nat.clog_le_iff_le_pow (by omega)).mpr hhalf
  omega

/-- Cast a circuit along input and output dimension equalities without changing size or depth. -/
def castCircuit {σ : Signature} {n₁ m₁ n₂ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (c : Circuit σ n₁ m₁) : Circuit σ n₂ m₂ :=
  (Circuit.wiring σ (Fin.cast hm.symm)).comp
    (c.comp (Circuit.wiring σ (Fin.cast hn)))

/-- Casting preserves circuit size. -/
@[simp]
theorem size_castCircuit {σ : Signature} {n₁ m₁ n₂ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (c : Circuit σ n₁ m₁) : (castCircuit hn hm c).size = c.size := by
  simp [castCircuit]

/-- Casting does not increase circuit depth. -/
theorem depth_castCircuit_le {σ : Signature} {n₁ m₁ n₂ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (c : Circuit σ n₁ m₁) : (castCircuit hn hm c).depth ≤ c.depth := by
  unfold castCircuit
  have h1 := Circuit.depth_comp_le (Circuit.wiring σ (Fin.cast hm.symm))
    (c.comp (Circuit.wiring σ (Fin.cast hn)))
  have h2 := Circuit.depth_comp_le c (Circuit.wiring σ (Fin.cast hn))
  rw [Circuit.depth_wiring] at h1 h2
  omega

/-- Evaluating `castCircuit` transports inputs and outputs along the casts. -/
@[simp]
theorem eval_castCircuit {σ : Signature} {U : Type*} {n₁ m₁ n₂ m₂ : ℕ}
    (hn : n₁ = n₂) (hm : m₁ = m₂) (c : Circuit σ n₁ m₁) (I : Interpretation σ U)
    (x : Fin n₂ → U) (j : Fin m₂) :
    (castCircuit hn hm c).eval I x j = c.eval I (x ∘ Fin.cast hn) (Fin.cast hm.symm j) := by
  simp [castCircuit, Function.comp_apply]

/-! ### Balanced Monotone OR-Trees -/

/-- A balanced monotone OR-tree on `m` inputs. For `m ≥ 1`, it uses `m - 1` OR gates and has
depth at most `Nat.clog 2 m`. -/
def orTreeMonotone : (m : ℕ) → Circuit Monotone.signature m 1
  | 0 => Circuit.oneGate (.const false) Fin.elim0
  | 1 => Circuit.wiring Monotone.signature (fun _ ↦ 0)
  | m + 2 =>
    let n := m + 2
    let m₁ := n / 2
    let m₂ := n - m₁
    have hm₁ : m₁ < n := Nat.div_lt_self (by omega) (by omega)
    have hm₂ : m₂ < n := by omega
    have hsum : m₁ + m₂ = n := Nat.add_sub_of_le (Nat.div_le_self n 2)
    let comb : Circuit Monotone.signature (1 + 1) 1 := Circuit.oneGate .or ![0, 1]
    comb.comp (castCircuit hsum rfl ((orTreeMonotone m₁).parallel (orTreeMonotone m₂)))

/-- Size of `orTreeMonotone m` is `m - 1` for `m ≥ 1`. -/
theorem size_orTreeMonotone {m : ℕ} (hm : 1 ≤ m) : (orTreeMonotone m).size = m - 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => omega
    | 1 => simp [orTreeMonotone]
    | k + 2 =>
      let m₁ := (k + 2) / 2
      let m₂ := (k + 2) - m₁
      have hm₁_pos : 1 ≤ m₁ := by omega
      have hm₂_pos : 1 ≤ m₂ := by omega
      have hm₁_lt : m₁ < k + 2 := Nat.div_lt_self (by omega) (by omega)
      have hm₂_lt : m₂ < k + 2 := by omega
      have ih₁ := ih m₁ hm₁_lt hm₁_pos
      have ih₂ := ih m₂ hm₂_lt hm₂_pos
      unfold orTreeMonotone
      simp only [Circuit.size_comp, size_castCircuit, Circuit.size_parallel, Circuit.size_oneGate]
      rw [ih₁, ih₂]
      omega

/-- Depth of `orTreeMonotone m` is at most `Nat.clog 2 m` for `m ≥ 1`. -/
theorem depth_orTreeMonotone_le {m : ℕ} (hm : 1 ≤ m) :
    (orTreeMonotone m).depth ≤ Nat.clog 2 m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => omega
    | 1 => simp [orTreeMonotone]
    | k + 2 =>
      let m₁ := (k + 2) / 2
      let m₂ := (k + 2) - m₁
      have hm₁_pos : 1 ≤ m₁ := by omega
      have hm₂_pos : 1 ≤ m₂ := by omega
      have hm₁_lt : m₁ < k + 2 := Nat.div_lt_self (by omega) (by omega)
      have hm₂_lt : m₂ < k + 2 := by omega
      have ih₁ := ih m₁ hm₁_lt hm₁_pos
      have ih₂ := ih m₂ hm₂_lt hm₂_pos
      unfold orTreeMonotone
      refine (Circuit.depth_comp_le _ _).trans ?_
      rw [Circuit.depth_oneGate]
      have hstep := clog_div_two_add_one_le (m := k + 2) (by omega)
      have hclog1 : Nat.clog 2 m₁ ≤ Nat.clog 2 (((k + 2) + 1) / 2) :=
        Nat.clog_mono_right 2 (by omega)
      have hclog2 : Nat.clog 2 m₂ ≤ Nat.clog 2 (((k + 2) + 1) / 2) :=
        Nat.clog_mono_right 2 (by omega)
      have hmax : max (orTreeMonotone m₁).depth (orTreeMonotone m₂).depth ≤
          Nat.clog 2 (((k + 2) + 1) / 2) :=
        max_le (ih₁.trans hclog1) (ih₂.trans hclog2)
      refine (Nat.add_le_add_left ((depth_castCircuit_le _ _ _).trans
        ((depth_parallel_le _ _).trans hmax)) 1).trans ?_
      omega

/-- Kleene evaluation of `orTreeMonotone m` computes `Finset.univ.sup x`. -/
theorem eval_orTreeMonotone_kleene (m : ℕ) (x : TernaryString m) :
    (orTreeMonotone m).eval monotoneKleeneInterp x 0 = Finset.univ.sup x := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 =>
      simp only [orTreeMonotone, Circuit.eval_oneGate, monotoneKleeneInterp_const,
        Finset.univ_eq_empty, Finset.sup_empty]
      rfl
    | 1 =>
      simp only [orTreeMonotone, Circuit.eval_wiring, Function.comp_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sup_singleton]
    | k + 2 =>
      let m₁ := (k + 2) / 2
      let m₂ := (k + 2) - m₁
      have hm₁_lt : m₁ < k + 2 := Nat.div_lt_self (by omega) (by omega)
      have hm₂_lt : m₂ < k + 2 := by omega
      have hsum : m₁ + m₂ = k + 2 := Nat.add_sub_of_le (Nat.div_le_self (k + 2) 2)
      have ih₁ := ih m₁ hm₁_lt (x ∘ Fin.cast hsum ∘ Fin.castAdd m₂)
      have ih₂ := ih m₂ hm₂_lt (x ∘ Fin.cast hsum ∘ Fin.natAdd m₁)
      have heval : (orTreeMonotone (k + 2)).eval monotoneKleeneInterp x 0 =
          ((orTreeMonotone m₁).eval monotoneKleeneInterp
            (x ∘ Fin.cast hsum ∘ Fin.castAdd m₂) 0) ⊔
          ((orTreeMonotone m₂).eval monotoneKleeneInterp
            (x ∘ Fin.cast hsum ∘ Fin.natAdd m₁) 0) := by
        conv_lhs => unfold orTreeMonotone
        have h0 : (0 : Fin (1 + 1)) = Fin.castAdd 1 0 := rfl
        have h1 : (1 : Fin (1 + 1)) = Fin.natAdd 1 0 := rfl
        simp only [Circuit.eval_comp, Circuit.eval_oneGate, monotoneKleeneInterp_or,
          eval_castCircuit, Circuit.eval_parallel, Function.comp_assoc, Fin.cast_refl, id_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [h0, h1, Fin.append_left, Fin.append_right]
      rw [heval, ih₁, ih₂]
      apply le_antisymm
      · refine sup_le (Finset.sup_le fun i _ ↦ ?_) (Finset.sup_le fun j _ ↦ ?_)
        · exact Finset.le_sup (f := x) (Finset.mem_univ (Fin.cast hsum (Fin.castAdd m₂ i)))
        · exact Finset.le_sup (f := x) (Finset.mem_univ (Fin.cast hsum (Fin.natAdd m₁ j)))
      · refine Finset.sup_le fun i _ ↦ ?_
        by_cases hi : i.val < m₁
        · refine le_sup_of_le_left ?_
          have heq : Fin.cast hsum (Fin.castAdd m₂ ⟨i.val, hi⟩) = i := Fin.ext rfl
          have hle := Finset.le_sup (f := x ∘ Fin.cast hsum ∘ Fin.castAdd m₂)
            (Finset.mem_univ ⟨i.val, hi⟩)
          rwa [Function.comp_apply, Function.comp_apply, heq] at hle
        · refine le_sup_of_le_right ?_
          have hj : i.val - m₁ < m₂ := by omega
          have heq : Fin.cast hsum (Fin.natAdd m₁ ⟨i.val - m₁, hj⟩) = i :=
            Fin.ext (by simp; omega)
          have hle := Finset.le_sup (f := x ∘ Fin.cast hsum ∘ Fin.natAdd m₁)
            (Finset.mem_univ ⟨i.val - m₁, hj⟩)
          rwa [Function.comp_apply, Function.comp_apply, heq] at hle

/-- Balanced OR-tree in the De Morgan basis `Boolean.signature`. -/
def orTreeCircuit (m : ℕ) : Circuit Boolean.signature m 1 :=
  (orTreeMonotone m).mapOp Monotone.toDeMorgan

/-- Size of `orTreeCircuit m` is `m - 1` for `m ≥ 1`. -/
theorem size_orTreeCircuit {m : ℕ} (hm : 1 ≤ m) : (orTreeCircuit m).size = m - 1 := by
  simpa [orTreeCircuit] using size_orTreeMonotone hm

/-- Depth of `orTreeCircuit m` is at most `Nat.clog 2 m` for `m ≥ 1`. -/
theorem depth_orTreeCircuit_le {m : ℕ} (hm : 1 ≤ m) :
    (orTreeCircuit m).depth ≤ Nat.clog 2 m := by
  simpa [orTreeCircuit, Circuit.depth_mapOp] using depth_orTreeMonotone_le hm

/-- Kleene evaluation of `orTreeCircuit m` computes `Finset.univ.sup x`. -/
theorem eval_orTreeCircuit_kleene (m : ℕ) (x : TernaryString m) :
    (orTreeCircuit m).eval kleeneInterpretation x 0 = Finset.univ.sup x := by
  rw [orTreeCircuit, eval_mapOp_toDeMorgan_kleene]
  exact eval_orTreeMonotone_kleene m x

/-! ### Hazard-Free 1-Bit and `ℓ`-Input Multiplexers (Definition 12 & Corollary 13) -/

/-- Exact Kleene semantics of a hazard-free 1-bit multiplexer on `(a, b, s)`:
`((b ⊓ s) ⊔ (a ⊓ b)) ⊔ (a ⊓ sᶜ)`. -/
def mux1Op (a b s : KleeneVal) : KleeneVal :=
  ((b ⊓ s) ⊔ (a ⊓ b)) ⊔ (a ⊓ sᶜ)

@[simp]
theorem mux1Op_false (a b : KleeneVal) : mux1Op a b .false = a := by
  cases a <;> cases b <;> decide

@[simp]
theorem mux1Op_true (a b : KleeneVal) : mux1Op a b .true = b := by
  cases a <;> cases b <;> decide

@[simp]
theorem mux1Op_unknown (a b : KleeneVal) : mux1Op a b .unknown = superpose a b := by
  cases a <;> cases b <;> simp [mux1Op]

/-- Hazard-free 1-bit multiplexer circuit on 3 inputs `(a, b, s)` (6 gates, depth 3), computing
`((b ∧ s) ∨ (a ∧ b)) ∨ (a ∧ ¬s)`. -/
def mux1Circuit : Circuit Boolean.signature 3 1 :=
  let p0 : Program Boolean.signature 3 0 := .empty
  let p1 : Program Boolean.signature 3 1 := p0.gate ⟨.not, ![.input 2]⟩
  let p2 : Program Boolean.signature 3 2 := p1.gate ⟨.and, ![.input 1, .input 2]⟩
  let p3 : Program Boolean.signature 3 3 := p2.gate ⟨.and, ![.input 0, .input 1]⟩
  let p4 : Program Boolean.signature 3 4 := p3.gate ⟨.and, ![.input 0, .gate 0]⟩
  let p5 : Program Boolean.signature 3 5 := p4.gate ⟨.or, ![.gate 1, .gate 2]⟩
  let p6 : Program Boolean.signature 3 6 := p5.gate ⟨.or, ![.gate 4, .gate 3]⟩
  ⟨p6, fun _ ↦ .gate 5⟩

/-- `mux1Circuit` has 6 gates. -/
@[simp]
theorem size_mux1Circuit : mux1Circuit.size = 6 := by rfl

/-- `mux1Circuit` has depth 3. -/
theorem depth_mux1Circuit : mux1Circuit.depth = 3 := by decide

/-- Kleene evaluation of `mux1Circuit` equals `mux1Op (x 0) (x 1) (x 2)`. -/
@[simp]
theorem eval_mux1Circuit_kleene (x : TernaryString 3) :
    mux1Circuit.eval kleeneInterpretation x 0 = mux1Op (x 0) (x 1) (x 2) := by
  let p0 : Program Boolean.signature 3 0 := .empty
  let p1 : Program Boolean.signature 3 1 := p0.gate ⟨.not, ![.input 2]⟩
  let p2 : Program Boolean.signature 3 2 := p1.gate ⟨.and, ![.input 1, .input 2]⟩
  let p3 : Program Boolean.signature 3 3 := p2.gate ⟨.and, ![.input 0, .input 1]⟩
  let p4 : Program Boolean.signature 3 4 := p3.gate ⟨.and, ![.input 0, .gate 0]⟩
  let p5 : Program Boolean.signature 3 5 := p4.gate ⟨.or, ![.gate 1, .gate 2]⟩
  let p6 : Program Boolean.signature 3 6 := p5.gate ⟨.or, ![.gate 4, .gate 3]⟩
  have h1 : p1.eval kleeneInterpretation x 0 = (x 2)ᶜ := by
    change p1.eval kleeneInterpretation x (Fin.last 0) = _
    rw [Program.eval_gate_last]
    change kleeneInterpretation .not _ = _
    rw [kleeneInterpretation_not]
    rfl
  have h2 : p2.eval kleeneInterpretation x 1 = x 1 ⊓ x 2 := by
    change p2.eval kleeneInterpretation x (Fin.last 1) = _
    rw [Program.eval_gate_last]
    change kleeneInterpretation .and _ = _
    rw [kleeneInterpretation_and]
    rfl
  have h3 : p3.eval kleeneInterpretation x 2 = x 0 ⊓ x 1 := by
    change p3.eval kleeneInterpretation x (Fin.last 2) = _
    rw [Program.eval_gate_last]
    change kleeneInterpretation .and _ = _
    rw [kleeneInterpretation_and]
    rfl
  have h4 : p4.eval kleeneInterpretation x 3 = x 0 ⊓ (x 2)ᶜ := by
    change p4.eval kleeneInterpretation x (Fin.last 3) = _
    rw [Program.eval_gate_last]
    change kleeneInterpretation .and _ = _
    rw [kleeneInterpretation_and]
    change x 0 ⊓ p3.eval kleeneInterpretation x (Fin.castSucc (Fin.castSucc 0)) = _
    rw [Program.eval_gate_castSucc, Program.eval_gate_castSucc, h1]
  have h5 : p5.eval kleeneInterpretation x 4 = (x 1 ⊓ x 2) ⊔ (x 0 ⊓ x 1) := by
    change p5.eval kleeneInterpretation x (Fin.last 4) = _
    rw [Program.eval_gate_last]
    change kleeneInterpretation .or _ = _
    rw [kleeneInterpretation_or]
    change p4.eval kleeneInterpretation x (Fin.castSucc (Fin.castSucc 1)) ⊔
      p4.eval kleeneInterpretation x (Fin.castSucc 2) = _
    rw [Program.eval_gate_castSucc, Program.eval_gate_castSucc, h2,
      Program.eval_gate_castSucc, h3]
  change p6.eval kleeneInterpretation x (Fin.last 5) = _
  rw [Program.eval_gate_last]
  change kleeneInterpretation .or _ = _
  rw [kleeneInterpretation_or]
  change p5.eval kleeneInterpretation x 4 ⊔
    p5.eval kleeneInterpretation x (Fin.castSucc 3) = _
  rw [h5, Program.eval_gate_castSucc, h4]
  rfl

/-- Standard binary decoding `⟨s⟩ : BitString ℓ → Fin (2 ^ ℓ)` (Definition 12), recursively
putting `s (Fin.last ℓ)` as the most significant bit. -/
def decodeBin : {ℓ : ℕ} → Cslib.BitString ℓ → Fin (2 ^ ℓ)
  | 0, _ => ⟨0, by decide⟩
  | ℓ + 1, s =>
    let lo := decodeBin (s ∘ Fin.castSucc)
    if s (Fin.last ℓ) then
      ⟨2 ^ ℓ + lo.val, by have := lo.isLt; rw [pow_succ, mul_comm]; omega⟩
    else
      ⟨lo.val, by have := lo.isLt; rw [pow_succ, mul_comm]; omega⟩

/-- `decodeBin` is injective. -/
theorem decodeBin_injective {ℓ : ℕ} : Function.Injective (decodeBin (ℓ := ℓ)) := by
  induction ℓ with
  | zero =>
    intro s₁ s₂ _
    funext i
    exact i.elim0
  | succ ℓ ih =>
    intro s₁ s₂ h
    have hval := congrArg Fin.val h
    simp only [decodeBin] at hval
    have hlo₁ := (decodeBin (s₁ ∘ Fin.castSucc)).isLt
    have hlo₂ := (decodeBin (s₂ ∘ Fin.castSucc)).isLt
    have hlast : s₁ (Fin.last ℓ) = s₂ (Fin.last ℓ) := by
      cases hs₁ : s₁ (Fin.last ℓ) <;> cases hs₂ : s₂ (Fin.last ℓ) <;>
        simp [hs₁, hs₂] at hval ⊢ <;> omega
    have hlo_eq : decodeBin (s₁ ∘ Fin.castSucc) = decodeBin (s₂ ∘ Fin.castSucc) := by
      apply Fin.ext
      cases hs : s₁ (Fin.last ℓ) <;> simp [hs, ← hlast] at hval <;> omega
    have hinit := ih hlo_eq
    funext i
    refine Fin.lastCases hlast (fun j ↦ congrFun hinit j) i

/-- `decodeBin` is a bijection `BitString ℓ ≃ Fin (2 ^ ℓ)`. -/
theorem decodeBin_bijective {ℓ : ℕ} : Function.Bijective (decodeBin (ℓ := ℓ)) :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨decodeBin_injective, by simp [Cslib.BitString]⟩

/-- **Definition 12 (`MUX_ℓ` for 1-bit inputs)**: selects `x (decodeBin s)` from `2^ℓ` bits. -/
def mux1BitFn (ℓ : ℕ) (xs : Cslib.BitString (2 ^ ℓ + ℓ)) : Cslib.BitString 1 :=
  fun _ ↦ xs (Fin.castAdd ℓ (decodeBin (xs ∘ Fin.natAdd (2 ^ ℓ))))

/-- **Definition 12 (`MUX_ℓ` for `b`-bit inputs)**: selects the `b`-bit block at index `⟨s⟩`. -/
def muxFn (ℓ b : ℕ) (xs : Cslib.BitString (2 ^ ℓ * b + ℓ)) : Cslib.BitString b :=
  fun r ↦ xs (Fin.castAdd ℓ (finProdFinEquiv (decodeBin (xs ∘ Fin.natAdd (2 ^ ℓ * b)), r)))

/-- Hazard-free `ℓ`-select-bit 1-bit multiplexer circuit (`MUX_ℓ` with `b = 1`). -/
def mux1BitCircuit : (ℓ : ℕ) → Circuit Boolean.signature (2 ^ ℓ + ℓ) 1
  | 0 => Circuit.wiring Boolean.signature (fun _ ↦ ⟨0, by decide⟩)
  | ℓ + 1 =>
    let half := 2 ^ ℓ
    have htwo : 2 ^ (ℓ + 1) = half + half := by rw [pow_succ, mul_two]
    let wireLo : Fin (half + ℓ) → Fin (2 ^ (ℓ + 1) + (ℓ + 1)) :=
      Fin.addCases
        (fun i ↦ Fin.castAdd (ℓ + 1) (Fin.cast htwo.symm (Fin.castAdd half i)))
        (fun j ↦ Fin.natAdd (2 ^ (ℓ + 1)) j.castSucc)
    let wireHi : Fin (half + ℓ) → Fin (2 ^ (ℓ + 1) + (ℓ + 1)) :=
      Fin.addCases
        (fun i ↦ Fin.castAdd (ℓ + 1) (Fin.cast htwo.symm (Fin.natAdd half i)))
        (fun j ↦ Fin.natAdd (2 ^ (ℓ + 1)) j.castSucc)
    let cLo := (mux1BitCircuit ℓ).comp (Circuit.wiring Boolean.signature wireLo)
    let cHi := (mux1BitCircuit ℓ).comp (Circuit.wiring Boolean.signature wireHi)
    let cSel : Circuit Boolean.signature (2 ^ (ℓ + 1) + (ℓ + 1)) 1 :=
      Circuit.wiring Boolean.signature (fun _ ↦ Fin.natAdd (2 ^ (ℓ + 1)) (Fin.last ℓ))
    mux1Circuit.comp ((cLo.append cHi).append cSel)

/-- Exact size of `mux1BitCircuit ℓ`: `6 * (2 ^ ℓ - 1)`. -/
theorem size_mux1BitCircuit (ℓ : ℕ) : (mux1BitCircuit ℓ).size = 6 * (2 ^ ℓ - 1) := by
  induction ℓ with
  | zero => simp [mux1BitCircuit]
  | succ ℓ ih =>
    have hpow : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
    unfold mux1BitCircuit
    simp only [Circuit.size_comp, Circuit.size_append, Circuit.size_wiring, size_mux1Circuit, ih]
    rw [pow_succ]
    omega

/-- Depth of `mux1BitCircuit ℓ` is at most `3 * ℓ`. -/
theorem depth_mux1BitCircuit_le (ℓ : ℕ) : (mux1BitCircuit ℓ).depth ≤ 3 * ℓ := by
  induction ℓ with
  | zero => simp [mux1BitCircuit]
  | succ ℓ ih =>
    unfold mux1BitCircuit
    refine (Circuit.depth_comp_le _ _).trans ?_
    rw [depth_mux1Circuit]
    have hstep : ∀ a : ℕ, a ≤ 3 * ℓ → 3 + a ≤ 3 * (ℓ + 1) := fun a ha ↦ by omega
    refine hstep _ ?_
    refine (Circuit.depth_append_le _ _).trans (max_le ?_ (by rw [Circuit.depth_wiring]; omega))
    refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
    · refine (Circuit.depth_comp_le _ _).trans ?_
      rw [Circuit.depth_wiring]
      omega
    · refine (Circuit.depth_comp_le _ _).trans ?_
      rw [Circuit.depth_wiring]
      omega

/-- Splitting `res s` on `Fin (ℓ + 1)` by the last bit: when `s (Fin.last ℓ) = Value.ofBool b`,
`res s` is the image of `res (s ∘ Fin.castSucc)` under `Fin.snoc · b`. -/
private theorem res_succ_of_ofBool {ℓ : ℕ} (s : TernaryString (ℓ + 1)) (b : Bool)
    (hb : s (Fin.last ℓ) = Value.ofBool b) :
    res s = (res (s ∘ Fin.castSucc)).image (fun t ↦ Fin.snoc t b) := by
  ext y
  simp only [mem_res_iff_infoLE, Finset.mem_image]
  constructor
  · intro hy
    refine ⟨y ∘ Fin.castSucc, fun i ↦ hy i.castSucc, ?_⟩
    funext i
    refine Fin.lastCases ?_ (fun j ↦ by simp) i
    have hlast := hy (Fin.last ℓ)
    rw [hb, Value.ofBool_infoLE_iff, Value.ofBool_inj] at hlast
    simp [hlast]
  · rintro ⟨t, ht, rfl⟩ i
    refine Fin.lastCases ?_ (fun j ↦ by simpa using ht j) i
    simp [hb, Value.InfoLE.refl]

/-- Splitting `res s` on `Fin (ℓ + 1)` when `s (Fin.last ℓ) = .unknown`: it is the union of
the `false`-extension and `true`-extension of `res (s ∘ Fin.castSucc)`. -/
private theorem res_succ_of_unknown {ℓ : ℕ} (s : TernaryString (ℓ + 1))
    (hu : s (Fin.last ℓ) = .unknown) :
    res s = (res (s ∘ Fin.castSucc)).image (fun t ↦ Fin.snoc t false) ∪
      (res (s ∘ Fin.castSucc)).image (fun t ↦ Fin.snoc t true) := by
  ext y
  simp only [mem_res_iff_infoLE, Finset.mem_union, Finset.mem_image]
  constructor
  · intro hy
    cases hlast : y (Fin.last ℓ)
    · left
      refine ⟨y ∘ Fin.castSucc, fun i ↦ hy i.castSucc, ?_⟩
      funext i
      refine Fin.lastCases (by simp [hlast]) (fun j ↦ by simp) i
    · right
      refine ⟨y ∘ Fin.castSucc, fun i ↦ hy i.castSucc, ?_⟩
      funext i
      refine Fin.lastCases (by simp [hlast]) (fun j ↦ by simp) i
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) i
    · refine Fin.lastCases (by rw [hu]; exact Value.unknown_infoLE _)
        (fun j ↦ by simpa using ht j) i
    · refine Fin.lastCases (by rw [hu]; exact Value.unknown_infoLE _)
        (fun j ↦ by simpa using ht j) i

/-- Kleene evaluation of `mux1BitCircuit ℓ` on arbitrary ternary data `d` and select `s`:
it equals `*_{s' ∈ res s} d (decodeBin s')`. -/
theorem eval_mux1BitCircuit_kleene (ℓ : ℕ) (d : TernaryString (2 ^ ℓ)) (s : TernaryString ℓ) :
    (mux1BitCircuit ℓ).eval kleeneInterpretation (Fin.append d s) 0 =
      superposeFamily (res s) (fun s' ↦ d (decodeBin s')) := by
  induction ℓ with
  | zero =>
    have hs : res s = {Fin.elim0} := by
      ext y
      simp only [mem_res_iff_infoLE, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun i ↦ i.elim0, fun _ i ↦ i.elim0⟩
    rw [hs, superposeFamily_singleton]
    rfl
  | succ ℓ ih =>
    have htwo : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by rw [pow_succ, mul_two]
    let dLo : TernaryString (2 ^ ℓ) := fun i ↦ d (Fin.cast htwo.symm (Fin.castAdd (2 ^ ℓ) i))
    let dHi : TernaryString (2 ^ ℓ) := fun i ↦ d (Fin.cast htwo.symm (Fin.natAdd (2 ^ ℓ) i))
    let sLo : TernaryString ℓ := s ∘ Fin.castSucc
    have hLo : (mux1BitCircuit ℓ).eval kleeneInterpretation (Fin.append dLo sLo) 0 =
        superposeFamily (res sLo) (fun t ↦ dLo (decodeBin t)) := ih dLo sLo
    have hHi : (mux1BitCircuit ℓ).eval kleeneInterpretation (Fin.append dHi sLo) 0 =
        superposeFamily (res sLo) (fun t ↦ dHi (decodeBin t)) := ih dHi sLo
    have heval : (mux1BitCircuit (ℓ + 1)).eval kleeneInterpretation (Fin.append d s) 0 =
        mux1Op ((mux1BitCircuit ℓ).eval kleeneInterpretation (Fin.append dLo sLo) 0)
          ((mux1BitCircuit ℓ).eval kleeneInterpretation (Fin.append dHi sLo) 0)
          (s (Fin.last ℓ)) := by
      conv_lhs => unfold mux1BitCircuit
      rw [Circuit.eval_comp, eval_mux1Circuit_kleene]
      simp only [Circuit.eval_append, Circuit.eval_comp, Circuit.eval_wiring]
      have h0 : (0 : Fin ((1 + 1) + 1)) = Fin.castAdd 1 (Fin.castAdd 1 0) := rfl
      have h1 : (1 : Fin ((1 + 1) + 1)) = Fin.castAdd 1 (Fin.natAdd 1 0) := rfl
      have h2 : (2 : Fin ((1 + 1) + 1)) = Fin.natAdd (1 + 1) 0 := rfl
      congr 1
      · rw [h0, Fin.append_left, Fin.append_left]
        congr 1
        funext i
        refine Fin.addCases (fun a ↦ by simp [dLo]) (fun b ↦ by simp [sLo]) i
      · rw [h1, Fin.append_left, Fin.append_right]
        congr 1
        funext i
        refine Fin.addCases (fun a ↦ by simp [dHi]) (fun b ↦ by simp [sLo]) i
      · rw [h2, Fin.append_right]
        simp only [Function.comp_apply, Fin.append_right]
    rw [heval, hLo, hHi]
    have hdec_false (t : Cslib.BitString ℓ) :
        d (decodeBin (Fin.snoc t false)) = dLo (decodeBin t) := by
      have hcast : Fin.snoc t false ∘ Fin.castSucc = t := by funext j; simp
      apply congrArg d
      apply Fin.ext
      simp [decodeBin, hcast]
    have hdec_true (t : Cslib.BitString ℓ) :
        d (decodeBin (Fin.snoc t true)) = dHi (decodeBin t) := by
      have hcast : Fin.snoc t true ∘ Fin.castSucc = t := by funext j; simp
      apply congrArg d
      apply Fin.ext
      simp [decodeBin, hcast, add_comm]
    cases hs : s (Fin.last ℓ) with
    | false =>
      rw [mux1Op_false, res_succ_of_ofBool s false hs,
        superposeFamily_image (res_nonempty sLo)]
      exact superposeFamily_congr fun t _ ↦ (hdec_false t).symm
    | true =>
      rw [mux1Op_true, res_succ_of_ofBool s true hs,
        superposeFamily_image (res_nonempty sLo)]
      exact superposeFamily_congr fun t _ ↦ (hdec_true t).symm
    | unknown =>
      rw [mux1Op_unknown, res_succ_of_unknown s hs,
        superposeFamily_union ((res_nonempty sLo).image _) ((res_nonempty sLo).image _),
        superposeFamily_image (res_nonempty sLo), superposeFamily_image (res_nonempty sLo)]
      congr 1
      · exact superposeFamily_congr fun t _ ↦ (hdec_false t).symm
      · exact superposeFamily_congr fun t _ ↦ (hdec_true t).symm

/-- Superposing `ofBool (y i)` over `y ∈ res x` recovers `x i`. -/
theorem superposeFamily_res_coord {n : ℕ} (x : TernaryString n) (i : Fin n) :
    superposeFamily (res x) (fun y ↦ Value.ofBool (y i)) = x i := by
  cases hx : x i with
  | true =>
    rw [superposeFamily_eq_true_iff (res_nonempty x)]
    intro y hy
    have hi := mem_res_iff_infoLE.mp hy i
    rw [hx, Value.true_infoLE_iff] at hi
    exact hi
  | false =>
    rw [superposeFamily_eq_false_iff (res_nonempty x)]
    intro y hy
    have hi := mem_res_iff_infoLE.mp hy i
    rw [hx, Value.false_infoLE_iff] at hi
    exact hi
  | unknown =>
    rw [superposeFamily_eq_unknown_iff (res_nonempty x)]
    refine ⟨⟨resolveWith false x, resolveWith_mem_res false x, ?_⟩,
      ⟨resolveWith true x, resolveWith_mem_res true x, ?_⟩⟩
    · rw [resolveWith_apply, hx]; decide
    · rw [resolveWith_apply, hx]; decide

/-- Splitting `res (Fin.append u v)` as the image of `res u ×ˢ res v` under `Fin.append`. -/
theorem res_append {n₁ n₂ : ℕ} (u : TernaryString n₁) (v : TernaryString n₂) :
    res (Fin.append u v) = (res u ×ˢ res v).image (fun p ↦ Fin.append p.1 p.2) := by
  ext y
  simp only [mem_res_iff_infoLE, Finset.mem_image, Finset.mem_product]
  constructor
  · intro hy
    refine ⟨(y ∘ Fin.castAdd n₂, y ∘ Fin.natAdd n₁),
      ⟨fun i ↦ by simpa using hy (Fin.castAdd n₂ i),
       fun j ↦ by simpa using hy (Fin.natAdd n₁ j)⟩, ?_⟩
    funext i
    refine Fin.addCases (fun a ↦ by simp) (fun b ↦ by simp) i
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ i
    refine Fin.addCases (fun j ↦ by simpa using ha j) (fun j ↦ by simpa using hb j) i

/-- `mux1BitCircuit ℓ` is fully hazard-free for `mux1BitFn ℓ`. -/
theorem mux1BitCircuit_isHazardFree (ℓ : ℕ) :
    IsHazardFree (mux1BitCircuit ℓ) (mux1BitFn ℓ) := by
  rw [isHazardFree_iff]
  intro xs
  let d : TernaryString (2 ^ ℓ) := xs ∘ Fin.castAdd ℓ
  let s : TernaryString ℓ := xs ∘ Fin.natAdd (2 ^ ℓ)
  have hxs : xs = Fin.append d s := by
    funext i
    refine Fin.addCases (fun a ↦ by simp [d]) (fun b ↦ by simp [s]) i
  rw [hxs]
  funext j
  fin_cases j
  change (mux1BitCircuit ℓ).eval kleeneInterpretation (Fin.append d s) 0 =
    hazardFreeExt (mux1BitFn ℓ) (Fin.append d s) 0
  rw [eval_mux1BitCircuit_kleene, hazardFreeExt_apply]
  rw [res_append, superposeFamily_image ((res_nonempty d).product (res_nonempty s)),
    superposeFamily_product (res_nonempty d) (res_nonempty s)
      (f := fun a b ↦ Value.ofBool (mux1BitFn ℓ (Fin.append a b) 0))]
  have hswap : superposeFamily (res d) (fun a ↦ superposeFamily (res s)
      (fun b ↦ Value.ofBool (mux1BitFn ℓ (Fin.append a b) 0))) =
      superposeFamily (res s) (fun b ↦ superposeFamily (res d)
        (fun a ↦ Value.ofBool (a (decodeBin b)))) := by
    rw [← superposeFamily_product (res_nonempty d) (res_nonempty s)
        (f := fun a b ↦ Value.ofBool (mux1BitFn ℓ (Fin.append a b) 0)),
      ← superposeFamily_product (res_nonempty s) (res_nonempty d)
        (f := fun b a ↦ Value.ofBool (a (decodeBin b)))]
    apply superposeFamily_eq_of_image_eq ((res_nonempty d).product (res_nonempty s))
      ((res_nonempty s).product (res_nonempty d))
    ext v
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
      exact ⟨b, a, ⟨hb, ha⟩, by simp [mux1BitFn, Function.comp_def]⟩
    · rintro ⟨b, a, ⟨hb, ha⟩, rfl⟩
      exact ⟨a, b, ⟨ha, hb⟩, by simp [mux1BitFn, Function.comp_def]⟩
  rw [hswap]
  exact superposeFamily_congr fun b _ ↦ (superposeFamily_res_coord d (decodeBin b)).symm

/-- Hazard-free `ℓ`-input, `b`-bit multiplexer circuit (`MUX_ℓ`, Corollary 13), obtained by `b`
parallel copies of `mux1BitCircuit ℓ` sharing the `ℓ` select wires. -/
def muxCircuit (ℓ b : ℕ) : Circuit Boolean.signature (2 ^ ℓ * b + ℓ) b :=
  Circuit.pi fun r : Fin b ↦
    (mux1BitCircuit ℓ).comp (Circuit.wiring Boolean.signature (Fin.addCases
      (fun i : Fin (2 ^ ℓ) ↦ Fin.castAdd ℓ (finProdFinEquiv (i, r)))
      (fun j : Fin ℓ ↦ Fin.natAdd (2 ^ ℓ * b) j)))

/-- Exact size of `muxCircuit ℓ b`: `6 * (2 ^ ℓ - 1) * b`. -/
theorem size_muxCircuit (ℓ b : ℕ) : (muxCircuit ℓ b).size = 6 * (2 ^ ℓ - 1) * b := by
  simp only [muxCircuit, Circuit.size_pi, Circuit.size_comp, Circuit.size_wiring, Nat.zero_add,
    size_mux1BitCircuit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Depth of `muxCircuit ℓ b` is at most `3 * ℓ`. -/
theorem depth_muxCircuit_le (ℓ b : ℕ) : (muxCircuit ℓ b).depth ≤ 3 * ℓ := by
  unfold muxCircuit
  refine Circuit.depth_pi_le _ fun r ↦ ?_
  refine (Circuit.depth_comp_le _ _).trans ?_
  rw [Circuit.depth_wiring, Nat.add_zero]
  exact depth_mux1BitCircuit_le ℓ

/-- **Corollary 13 (Hazard-Free `MUX_ℓ`)**: For all `ℓ, b > 0`, `muxCircuit ℓ b` is a hazard-free
circuit implementing `muxFn ℓ b` with size `≤ 6 * 2 ^ ℓ * b` and depth `≤ 3 * ℓ`. -/
theorem corollary_13 (ℓ b : ℕ) :
    IsHazardFree (muxCircuit ℓ b) (muxFn ℓ b) ∧
      (muxCircuit ℓ b).size ≤ 6 * 2 ^ ℓ * b ∧
      (muxCircuit ℓ b).depth ≤ 3 * ℓ := by
  refine ⟨?_, ?_, depth_muxCircuit_le ℓ b⟩
  · rw [isHazardFree_iff]
    intro xs
    let d : Fin (2 ^ ℓ) → Fin b → KleeneVal :=
      fun i r ↦ xs (Fin.castAdd ℓ (finProdFinEquiv (i, r)))
    let s : TernaryString ℓ := xs ∘ Fin.natAdd (2 ^ ℓ * b)
    funext r
    have hcomp : (muxCircuit ℓ b).eval kleeneInterpretation xs r =
        (mux1BitCircuit ℓ).eval kleeneInterpretation (Fin.append (fun i ↦ d i r) s) 0 := by
      simp only [muxCircuit, Circuit.eval_pi, Circuit.eval_comp, Circuit.eval_wiring]
      congr 1
      funext k
      refine Fin.addCases (fun i ↦ by simp [d]) (fun j ↦ by simp [s]) k
    rw [hcomp, eval_mux1BitCircuit_kleene, hazardFreeExt_apply]
    let u : TernaryString (2 ^ ℓ * b) := xs ∘ Fin.castAdd ℓ
    have hxs : xs = Fin.append u s := by
      funext k
      refine Fin.addCases (fun i ↦ by simp [u]) (fun j ↦ by simp [s]) k
    rw [hxs, res_append,
      superposeFamily_image ((res_nonempty u).product (res_nonempty s)),
      superposeFamily_product (res_nonempty u) (res_nonempty s)
        (f := fun a b' ↦ Value.ofBool (muxFn ℓ b (Fin.append a b') r))]
    have hswap : superposeFamily (res u)
        (fun a ↦ superposeFamily (res s)
          (fun b' ↦ Value.ofBool (muxFn ℓ b (Fin.append a b') r))) =
        superposeFamily (res s) (fun b' ↦ superposeFamily (res u)
          (fun a ↦ Value.ofBool (a (finProdFinEquiv (decodeBin b', r))))) := by
      rw [← superposeFamily_product (res_nonempty u) (res_nonempty s)
          (f := fun a b' ↦ Value.ofBool (muxFn ℓ b (Fin.append a b') r)),
        ← superposeFamily_product (res_nonempty s) (res_nonempty u)
          (f := fun b' a ↦ Value.ofBool (a (finProdFinEquiv (decodeBin b', r))))]
      apply superposeFamily_eq_of_image_eq ((res_nonempty u).product (res_nonempty s))
        ((res_nonempty s).product (res_nonempty u))
      ext v
      simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨a, b', ⟨ha, hb'⟩, rfl⟩
        exact ⟨b', a, ⟨hb', ha⟩, by simp [muxFn, Function.comp_def]⟩
      · rintro ⟨b', a, ⟨hb', ha⟩, rfl⟩
        exact ⟨a, b', ⟨ha, hb'⟩, by simp [muxFn, Function.comp_def]⟩
    rw [hswap]
    exact superposeFamily_congr fun b' _ ↦
      (superposeFamily_res_coord (xs ∘ Fin.castAdd ℓ) (finProdFinEquiv (decodeBin b', r))).symm
  · rw [size_muxCircuit]
    exact Nat.mul_le_mul_right b (Nat.mul_le_mul_left 6 (Nat.sub_le _ _))

/-! ### Hazard-Free Matrix Multiplication (Corollary 14, Observation 15, Def 17, Lemma 18) -/

/-- Boolean matrix multiplication over `(Bool, ||, &&)`. -/
def boolMatMul {α β γ : ℕ} (A : Matrix (Fin α) (Fin β) Bool)
    (B : Matrix (Fin β) (Fin γ) Bool) : Matrix (Fin α) (Fin γ) Bool :=
  fun i k ↦ decide (∃ j : Fin β, A i j = true ∧ B j k = true)

/-- Characterization of `(boolMatMul A B) i k = true`. -/
theorem boolMatMul_eq_true_iff {α β γ : ℕ} (A : Matrix (Fin α) (Fin β) Bool)
    (B : Matrix (Fin β) (Fin γ) Bool) (i : Fin α) (k : Fin γ) :
    boolMatMul A B i k = true ↔ ∃ j : Fin β, A i j = true ∧ B j k = true := by
  simp [boolMatMul]

/-- Characterization of `(boolMatMul A B) i k = false`. -/
theorem boolMatMul_eq_false_iff {α β γ : ℕ} (A : Matrix (Fin α) (Fin β) Bool)
    (B : Matrix (Fin β) (Fin γ) Bool) (i : Fin α) (k : Fin γ) :
    boolMatMul A B i k = false ↔ ∀ j : Fin β, A i j = false ∨ B j k = false := by
  simp only [boolMatMul, decide_eq_false_iff_not, not_exists, not_and]
  constructor
  · intro h j
    cases ha : A i j
    · exact Or.inl rfl
    · right
      cases hb : B j k
      · rfl
      · exact absurd hb (h j ha)
  · intro h j ha hb
    rcases h j with h1 | h2
    · rw [ha] at h1; cases h1
    · rw [hb] at h2; cases h2

/-- Kleene (hazard-free) matrix multiplication `A ·_u B` over `(KleeneVal, ⊔, ⊓)`. -/
def kleeneMatMul {α β γ : ℕ} (A : Matrix (Fin α) (Fin β) KleeneVal)
    (B : Matrix (Fin β) (Fin γ) KleeneVal) : Matrix (Fin α) (Fin γ) KleeneVal :=
  fun i k ↦ Finset.univ.sup fun j : Fin β ↦ A i j ⊓ B j k

/-- Entrywise formula for `kleeneMatMul`. -/
theorem kleeneMatMul_apply {α β γ : ℕ} (A : Matrix (Fin α) (Fin β) KleeneVal)
    (B : Matrix (Fin β) (Fin γ) KleeneVal) (i : Fin α) (k : Fin γ) :
    kleeneMatMul A B i k = Finset.univ.sup fun j : Fin β ↦ A i j ⊓ B j k := by rfl

/-- Left distributivity of `⊓` over `Finset.sup` in `KleeneVal`. -/
private theorem inf_finset_sup_left {ι : Type*} (s : Finset ι) (f : ι → KleeneVal)
    (c : KleeneVal) :
    c ⊓ s.sup f = s.sup (fun i ↦ c ⊓ f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Value.bot_eq_false]
  | insert a s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, inf_sup_left, ih]

/-- Right distributivity of `⊓` over `Finset.sup` in `KleeneVal`. -/
private theorem inf_finset_sup_right {ι : Type*} (s : Finset ι) (f : ι → KleeneVal)
    (c : KleeneVal) :
    s.sup f ⊓ c = s.sup (fun i ↦ f i ⊓ c) := by
  rw [inf_comm, inf_finset_sup_left]
  exact Finset.sup_congr rfl fun i _ ↦ inf_comm _ _

/-- **Observation 15 (`·_u` is associative)**: For all ternary matrices `A, B, C` of compatible
dimensions, `(A ·_u B) ·_u C = A ·_u (B ·_u C)`. -/
theorem observation_15 {α β γ δ : ℕ}
    (A : Matrix (Fin α) (Fin β) KleeneVal)
    (B : Matrix (Fin β) (Fin γ) KleeneVal)
    (C : Matrix (Fin γ) (Fin δ) KleeneVal) :
    kleeneMatMul (kleeneMatMul A B) C = kleeneMatMul A (kleeneMatMul B C) := by
  ext i l
  simp only [kleeneMatMul_apply, inf_finset_sup_right, inf_finset_sup_left]
  rw [Finset.sup_comm]
  exact Finset.sup_congr rfl fun j _ ↦ Finset.sup_congr rfl fun k _ ↦ inf_assoc _ _ _

/-- Pack a matrix `Fin α → Fin β → U` into a flat vector `Fin (α * β) → U`. -/
def packMatrix {U : Type*} {α β : ℕ} (M : Matrix (Fin α) (Fin β) U) : Fin (α * β) → U :=
  fun p ↦ M (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

/-- Pointwise evaluation of `packMatrix`. -/
@[simp]
theorem packMatrix_apply {U : Type*} {α β : ℕ} (M : Matrix (Fin α) (Fin β) U) (p : Fin (α * β)) :
    packMatrix M p = M (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := by rfl

/-- Unpack a flat vector `Fin (α * β) → U` into a matrix `Fin α → Fin β → U`. -/
def unpackMatrix {U : Type*} {α β : ℕ} (v : Fin (α * β) → U) : Matrix (Fin α) (Fin β) U :=
  fun i j ↦ v (finProdFinEquiv (i, j))

/-- Pointwise evaluation of `unpackMatrix`. -/
@[simp]
theorem unpackMatrix_apply {U : Type*} {α β : ℕ} (v : Fin (α * β) → U) (i : Fin α) (j : Fin β) :
    unpackMatrix v i j = v (finProdFinEquiv (i, j)) := by rfl

/-- Unpacking a packed matrix recovers the original matrix. -/
@[simp]
theorem unpackMatrix_packMatrix {U : Type*} {α β : ℕ} (M : Matrix (Fin α) (Fin β) U) :
    unpackMatrix (packMatrix M) = M := by
  ext i j
  simp [unpackMatrix, packMatrix]

/-- Packing an unpacked matrix vector recovers the original vector. -/
@[simp]
theorem packMatrix_unpackMatrix {U : Type*} {α β : ℕ} (v : Fin (α * β) → U) :
    packMatrix (unpackMatrix v) = v := by
  funext p
  simp only [packMatrix, unpackMatrix, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Flat Boolean matrix multiplication function `B^(α*β + β*γ) → B^(α*γ)`. -/
def boolMatMulFn (α β γ : ℕ) (xy : Cslib.BitString (α * β + β * γ)) : Cslib.BitString (α * γ) :=
  packMatrix (boolMatMul (unpackMatrix (xy ∘ Fin.castAdd (β * γ)))
    (unpackMatrix (xy ∘ Fin.natAdd (α * β))))

/-- Monotone circuit for one entry `(i, k)` of `α × β` times `β × γ` Boolean matrix product. -/
private def matMulEntryMonotone (α β γ : ℕ) (i : Fin α) (k : Fin γ) :
    Circuit Monotone.signature (α * β + β * γ) 1 :=
  let andLayer : Circuit Monotone.signature (α * β + β * γ) β :=
    Circuit.pi fun j : Fin β ↦
      Circuit.oneGate .and ![Fin.castAdd (β * γ) (finProdFinEquiv (i, j)),
        Fin.natAdd (α * β) (finProdFinEquiv (j, k))]
  (orTreeMonotone β).comp andLayer

/-- Monotone circuit for Boolean matrix multiplication (`α × β` by `β × γ`). -/
def matMulMonotone (α β γ : ℕ) : Circuit Monotone.signature (α * β + β * γ) (α * γ) :=
  Circuit.pi fun p : Fin (α * γ) ↦
    matMulEntryMonotone α β γ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

/-- Hazard-free De Morgan circuit for Boolean matrix multiplication (Corollary 14). -/
def matMulCircuit (α β γ : ℕ) : Circuit Boolean.signature (α * β + β * γ) (α * γ) :=
  (matMulMonotone α β γ).mapOp Monotone.toDeMorgan

/-- Exact size of `matMulCircuit α β γ` for `β ≥ 1`: `(2 * β - 1) * α * γ`. -/
theorem size_matMulCircuit {α β γ : ℕ} (hβ : 1 ≤ β) :
    (matMulCircuit α β γ).size = (2 * β - 1) * α * γ := by
  have hentry (i : Fin α) (k : Fin γ) : (matMulEntryMonotone α β γ i k).size = 2 * β - 1 := by
    simp only [matMulEntryMonotone, Circuit.size_comp, Circuit.size_pi, Circuit.size_oneGate,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      size_orTreeMonotone hβ]
    omega
  simp only [matMulCircuit, Circuit.size_mapOp, matMulMonotone, Circuit.size_pi, hentry,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Depth of `matMulCircuit α β γ` is at most `Nat.clog 2 β + 1` for `β ≥ 1`. -/
theorem depth_matMulCircuit_le {α β γ : ℕ} (hβ : 1 ≤ β) :
    (matMulCircuit α β γ).depth ≤ Nat.clog 2 β + 1 := by
  rw [matMulCircuit, Circuit.depth_mapOp]
  refine Circuit.depth_pi_le _ fun p ↦ ?_
  unfold matMulEntryMonotone
  refine (Circuit.depth_comp_le _ _).trans ?_
  have h2 := depth_orTreeMonotone_le hβ
  have h3 : (Circuit.pi fun j : Fin β ↦
      Circuit.oneGate (σ := Monotone.signature) .and
        ![Fin.castAdd (β * γ) (finProdFinEquiv ((finProdFinEquiv.symm p).1, j)),
          Fin.natAdd (α * β) (finProdFinEquiv (j, (finProdFinEquiv.symm p).2))]).depth ≤ 1 :=
    Circuit.depth_pi_le _ fun _ ↦ by rw [Circuit.depth_oneGate]
  omega

/-- Kleene evaluation of `matMulCircuit α β γ` computes `kleeneMatMul`. -/
theorem eval_matMulCircuit_kleene {α β γ : ℕ}
    (A : Matrix (Fin α) (Fin β) KleeneVal) (B : Matrix (Fin β) (Fin γ) KleeneVal) :
    (matMulCircuit α β γ).eval kleeneInterpretation (Fin.append (packMatrix A) (packMatrix B)) =
      packMatrix (kleeneMatMul A B) := by
  funext p
  rw [matMulCircuit, eval_mapOp_toDeMorgan_kleene]
  simp only [matMulMonotone, Circuit.eval_pi, matMulEntryMonotone, Circuit.eval_comp,
    eval_orTreeMonotone_kleene, Circuit.eval_oneGate, monotoneKleeneInterp_and, packMatrix,
    kleeneMatMul_apply]
  refine Finset.sup_congr rfl fun j _ ↦ ?_
  simp [Fin.append_left, Fin.append_right, packMatrix]

/-- On Boolean matrices embedded into `KleeneVal`, `kleeneMatMul` agrees with `boolMatMul`. -/
theorem kleeneMatMul_ofBool {α β γ : ℕ} (A : Matrix (Fin α) (Fin β) Bool)
    (B : Matrix (Fin β) (Fin γ) Bool) (i : Fin α) (k : Fin γ) :
    kleeneMatMul (A.map Value.ofBool) (B.map Value.ofBool) i k =
      Value.ofBool (boolMatMul A B i k) := by
  rw [kleeneMatMul_apply]
  simp only [Matrix.map_apply]
  cases h : boolMatMul A B i k
  · have hno := (boolMatMul_eq_false_iff A B i k).mp h
    change (Finset.univ.sup _ : KleeneVal) = ⊥
    rw [Finset.sup_eq_bot_iff]
    intro j _
    rw [Value.bot_eq_false]
    rcases hno j with ha | hb
    · simp [ha]
    · simp [hb]
  · obtain ⟨j, ha, hb⟩ := (boolMatMul_eq_true_iff A B i k).mp h
    change (Finset.univ.sup _ : KleeneVal) = ⊤
    exact top_unique (by
      calc (⊤ : KleeneVal) = Value.ofBool (A i j) ⊓ Value.ofBool (B j k) := by simp [ha, hb]
        _ ≤ _ := Finset.le_sup (f := fun j : Fin β ↦ Value.ofBool (A i j) ⊓ Value.ofBool (B j k))
            (Finset.mem_univ j))

/-- Boolean evaluation of `matMulMonotone α β γ` equals `boolMatMulFn α β γ`. -/
theorem eval_matMulMonotone_bool {α β γ : ℕ} (xy : Cslib.BitString (α * β + β * γ)) :
    (matMulMonotone α β γ).eval Monotone.interpretation xy = boolMatMulFn α β γ xy := by
  funext p
  let A : Matrix (Fin α) (Fin β) Bool := unpackMatrix (xy ∘ Fin.castAdd (β * γ))
  let B : Matrix (Fin β) (Fin γ) Bool := unpackMatrix (xy ∘ Fin.natAdd (α * β))
  have hkleene := eval_matMulCircuit_kleene (A.map Value.ofBool) (B.map Value.ofBool)
  have happ : Fin.append (packMatrix (A.map Value.ofBool))
      (packMatrix (B.map Value.ofBool)) = ofBoolVec xy := by
    funext q
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) q
    · simp only [Fin.append_left, packMatrix, Matrix.map_apply, A, unpackMatrix,
        Function.comp_apply, Prod.mk.eta, Equiv.apply_symm_apply, ofBoolVec_apply]
    · simp only [Fin.append_right, packMatrix, Matrix.map_apply, B, unpackMatrix,
        Function.comp_apply, Prod.mk.eta, Equiv.apply_symm_apply, ofBoolVec_apply]
  rw [happ, matMulCircuit, eval_mapOp_toDeMorgan_kleene] at hkleene
  have hp := congrFun hkleene p
  have hmap : (matMulMonotone α β γ).eval monotoneKleeneInterp (ofBoolVec xy) p =
      Value.ofBool ((matMulMonotone α β γ).eval Monotone.interpretation xy p) := by
    have : Monotone.toDeMorgan.Preserves Monotone.interpretation Boolean.interpretation :=
      inferInstance
    have h1 := eval_kleene_ofBoolVec ((matMulMonotone α β γ).mapOp Monotone.toDeMorgan) xy
    rw [eval_mapOp_toDeMorgan_kleene] at h1
    have h2 := (matMulMonotone α β γ).eval_mapOp (φ := Monotone.toDeMorgan)
      (I := Monotone.interpretation) (J := Boolean.interpretation) xy
    rw [h2] at h1
    simpa [ofBoolVec_apply] using congrFun h1 p
  rw [hmap] at hp
  apply Value.ofBool_injective
  rw [hp]
  exact kleeneMatMul_ofBool A B (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

/-- **Corollary 14 (Hazard-Free Matrix Multiplication)**: For `β ≥ 1`, `matMulCircuit α β γ` is a
hazard-free circuit of size `(2 * β - 1) * α * γ` and depth `≤ Nat.clog 2 β + 1` computing
`boolMatMulFn α β γ` (and its Kleene evaluation is `kleeneMatMul`). -/
theorem corollary_14 {α β γ : ℕ} (hβ : 1 ≤ β) :
    IsHazardFree (matMulCircuit α β γ) (boolMatMulFn α β γ) ∧
      (matMulCircuit α β γ).size = (2 * β - 1) * α * γ ∧
      (matMulCircuit α β γ).depth ≤ Nat.clog 2 β + 1 := by
  refine ⟨?_, size_matMulCircuit hβ, depth_matMulCircuit_le hβ⟩
  have hhf := monotone_circuit_isHazardFree (matMulMonotone α β γ)
  have hfun : (matMulMonotone α β γ).eval Monotone.interpretation = boolMatMulFn α β γ :=
    funext eval_matMulMonotone_bool
  rwa [hfun] at hhf

/-- **Definition 17 (Monotone Resolution)**: For `A ∈ T^(α × β)` and `b ∈ B`, `monotoneRes b A`
replaces every `u` entry of `A` with `b`. -/
def monotoneRes {α β : ℕ} (b : Bool) (A : Matrix (Fin α) (Fin β) KleeneVal) :
    Matrix (Fin α) (Fin β) Bool :=
  fun i j ↦ match A i j with
    | .true => true
    | .false => false
    | .unknown => b

/-- `monotoneRes false A i j = true ↔ A i j = .true`. -/
theorem monotoneRes_false_eq_true_iff {α β : ℕ} (A : Matrix (Fin α) (Fin β) KleeneVal)
    (i : Fin α) (j : Fin β) :
    monotoneRes false A i j = true ↔ A i j = .true := by
  unfold monotoneRes
  cases A i j <;> decide

/-- `monotoneRes true A i j = false ↔ A i j = .false`. -/
theorem monotoneRes_true_eq_false_iff {α β : ℕ} (A : Matrix (Fin α) (Fin β) KleeneVal)
    (i : Fin α) (j : Fin β) :
    monotoneRes true A i j = false ↔ A i j = .false := by
  unfold monotoneRes
  cases A i j <;> decide

/-- `monotoneRes false A i j = false ↔ A i j ≠ .true`. -/
theorem monotoneRes_false_eq_false_iff {α β : ℕ} (A : Matrix (Fin α) (Fin β) KleeneVal)
    (i : Fin α) (j : Fin β) :
    monotoneRes false A i j = false ↔ A i j ≠ .true := by
  unfold monotoneRes
  cases A i j <;> decide

/-- `monotoneRes true A i j = true ↔ A i j ≠ .false`. -/
theorem monotoneRes_true_eq_true_iff {α β : ℕ} (A : Matrix (Fin α) (Fin β) KleeneVal)
    (i : Fin α) (j : Fin β) :
    monotoneRes true A i j = true ↔ A i j ≠ .false := by
  unfold monotoneRes
  cases A i j <;> decide

/-- `kleeneMatMul G F i j = .true` iff
`boolMatMul (monotoneRes false G) (monotoneRes false F) i j = true`. -/
theorem kleeneMatMul_eq_true_iff {α β γ : ℕ}
    (G : Matrix (Fin α) (Fin β) KleeneVal) (F : Matrix (Fin β) (Fin γ) KleeneVal)
    (i : Fin α) (j : Fin γ) :
    kleeneMatMul G F i j = .true ↔
      boolMatMul (monotoneRes false G) (monotoneRes false F) i j = true := by
  rw [kleeneMatMul_apply, boolMatMul_eq_true_iff]
  constructor
  · intro h
    by_contra hno
    push Not at hno
    have hle : (Finset.univ.sup fun k : Fin β ↦ G i k ⊓ F k j) ≤ .unknown := by
      refine Finset.sup_le fun k _ ↦ ?_
      have hk : ¬(G i k = .true ∧ F k j = .true) := fun ⟨hg, hf⟩ ↦ by
        have h1 := (monotoneRes_false_eq_true_iff G i k).mpr hg
        have h2 := (monotoneRes_false_eq_true_iff F k j).mpr hf
        exact hno k h1 h2
      cases hg : G i k <;> cases hf : F k j
      · exact absurd ⟨hg, hf⟩ hk
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
    rw [h] at hle
    exact absurd hle (by decide)
  · rintro ⟨k, hg, hf⟩
    have hg' := (monotoneRes_false_eq_true_iff G i k).mp hg
    have hf' := (monotoneRes_false_eq_true_iff F k j).mp hf
    rw [← Value.top_eq_true]
    exact top_unique (by
      calc (⊤ : KleeneVal) = G i k ⊓ F k j := by simp [hg', hf']
        _ ≤ _ := Finset.le_sup (f := fun k : Fin β ↦ G i k ⊓ F k j) (Finset.mem_univ k))

/-- `kleeneMatMul G F i j = .false` iff
`boolMatMul (monotoneRes true G) (monotoneRes true F) i j = false`. -/
theorem kleeneMatMul_eq_false_iff {α β γ : ℕ}
    (G : Matrix (Fin α) (Fin β) KleeneVal) (F : Matrix (Fin β) (Fin γ) KleeneVal)
    (i : Fin α) (j : Fin γ) :
    kleeneMatMul G F i j = .false ↔
      boolMatMul (monotoneRes true G) (monotoneRes true F) i j = false := by
  rw [kleeneMatMul_apply, ← Value.bot_eq_false, Finset.sup_eq_bot_iff, boolMatMul_eq_false_iff]
  refine forall_congr' fun k ↦ ?_
  simp only [Finset.mem_univ, true_implies, Value.bot_eq_false,
    monotoneRes_true_eq_false_iff]
  cases G i k <;> cases F k j <;> decide

/-- **Lemma 18 (Monotone Resolution Characterization)**:
`(G ·_u F)_{i,j} = u ↔ (G^(0) · F^(0))_{i,j} = 0 ∧ (G^(1) · F^(1))_{i,j} = 1`. -/
theorem lemma_18 {α β γ : ℕ}
    (G : Matrix (Fin α) (Fin β) KleeneVal) (F : Matrix (Fin β) (Fin γ) KleeneVal)
    (i : Fin α) (j : Fin γ) :
    kleeneMatMul G F i j = .unknown ↔
      boolMatMul (monotoneRes false G) (monotoneRes false F) i j = false ∧
      boolMatMul (monotoneRes true G) (monotoneRes true F) i j = true := by
  have ht := kleeneMatMul_eq_true_iff G F i j
  have hf := kleeneMatMul_eq_false_iff G F i j
  cases h : kleeneMatMul G F i j with
  | unknown =>
    simp only [true_iff]
    constructor
    · cases h0 : boolMatMul (monotoneRes false G) (monotoneRes false F) i j
      · rfl
      · exact absurd (ht.mpr h0) (by rw [h]; decide)
    · cases h1 : boolMatMul (monotoneRes true G) (monotoneRes true F) i j
      · exact absurd (hf.mpr h1) (by rw [h]; decide)
      · rfl
  | true =>
    have h0 := ht.mp h
    simp [h0]
  | false =>
    have h1 := hf.mp h
    simp [h1]

end Papers.lipics_itcs_2022_32

