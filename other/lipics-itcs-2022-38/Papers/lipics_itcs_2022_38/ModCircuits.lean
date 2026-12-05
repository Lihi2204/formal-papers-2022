module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brynmor Chapman and R. Ryan Williams,
   "Smaller ACC0 Circuits for Symmetric Functions", lipics-itcs-2022-38, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.38. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Basic
public import CslibFrontier.Computability.Circuit.Boolean.ModGates
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Choose.Basic

/-!
# Modular Circuits, Linearization, and Lucas' Theorem

This module establishes the modular circuit primitives and preliminary results from Section 2
of *Smaller ACC0 Circuits for Symmetric Functions*:

* Pure modular circuit signatures (`ModGateOp`, `modSignature`) with `0`/`1` constant wires,
  plus divisibility-testing (`modZeroInterpretation`) and non-divisibility-testing
  (`modInterpretation`) semantics, and `extGateCost` for `Unbounded.extSignature`.
* **Proposition 9** (`proposition9_mod_mul_simulation`): simulating a `MOD_m` gate by a `MOD_{mn}`
  gate via wire repetition (wrapping `Cslib.Circuits.Boolean.modGate_mul_right`).
* **Proposition 10** (`proposition10_linearization_dvd`, `proposition10_linearization_not_dvd`,
  `proposition10_and_of_mod_circuit`): representing an AND of `k` `MOD_b` gates by a
  `MOD_a ∘ MOD_b` circuit of at most `b ^ k + 1` gates with output linear sum always `0` or `1`
  modulo `a`, whenever `gcd(a, b) = 1`.
* **Theorem 11** (`theorem11_lucas_prime_pow`): Lucas' theorem for `C(n, p ^ i) mod p`.
* **Lemma 12** (`lemma12_esymm_prime_pow`): evaluating `e_{p^i}` on binary vectors modulo `p`.
-/

public section

namespace Papers.lipics_itcs_2022_38

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Pure Modular Circuit Signature and Semantics -/

/-- A modular gate operation with modulus `modulus`, `arity` wire inputs, and `constOnes`
constant-`1` inputs (following the standard convention that gates allow `0`/`1` constants). -/
structure ModGateOp where
  /-- The modulus of the gate. -/
  modulus : ℕ
  /-- The number of wire inputs to the gate. -/
  arity : ℕ
  /-- The number of constant-`1` inputs to the gate. -/
  constOnes : ℕ
  deriving DecidableEq

/-- The signature of unbounded fan-in modular gates with constant-`1` shifts. -/
abbrev modSignature : Signature :=
  ⟨ModGateOp, ModGateOp.arity⟩

/-- Divisibility semantics for `MOD_m` gates: outputs `true` iff the sum of inputs (plus
`constOnes`) is divisible by `modulus`. -/
@[expose] def modZeroInterpretation : Interpretation modSignature Bool :=
  fun op x => decide ((BitString.weight x + op.constOnes) % op.modulus = 0)

/-- Non-divisibility semantics for `MOD_m` gates (matching `Cslib.Circuits.Boolean.modGate`):
outputs `true` iff the sum of inputs (plus `constOnes`) is not divisible by `modulus`. -/
@[expose] def modInterpretation : Interpretation modSignature Bool :=
  fun op x => decide ((BitString.weight x + op.constOnes) % op.modulus ≠ 0)

/-- Every gate in a modular program uses modulus `m`. -/
@[expose] def UsesModulus {n g : ℕ} (p : Program modSignature n g) (m : ℕ) : Prop :=
  ∀ j : Fin g, (p.lines j).op.modulus = m

/-- Every gate in a modular program uses a modulus dividing `m`. -/
@[expose] def UsesModulusDvd {n g : ℕ} (p : Program modSignature n g) (m : ℕ) : Prop :=
  ∀ j : Fin g, 0 < (p.lines j).op.modulus ∧ (p.lines j).op.modulus ∣ m

/-- The gate-depth cost on `Unbounded.extSignature` in which negations are free (standard AC⁰/ACC⁰
depth convention, matching `Unbounded.andOrCost`). -/
@[expose] def extGateCost : Unbounded.ExtOp → ℕ
  | .ac .not => 0
  | _ => 1

/-- Exact-majority (`EMAJ`) function with target `T`: outputs `true` iff `weight x = T`. -/
@[expose] def emaj (n T : ℕ) (x : BitString n) : Bool :=
  decide (BitString.weight x = T)

/-- Exact-majority is a symmetric Boolean function. -/
theorem isSymmetric_emaj (n T : ℕ) : BooleanFunction.IsSymmetric (emaj n T) := by
  intro x y hxy
  simp [emaj, hxy]

/-- Evaluating a circuit at output `i` traces its `i`-th output wire. -/
theorem circuit_eval_apply {σ : Signature} {U : Type*} {n m : ℕ} (c : Circuit σ n m)
    (I : Interpretation σ U) (x : Fin n → U) (i : Fin m) :
    c.eval I x i = c.program.trace I x (c.outputs i) := rfl
theorem modInterpretation_apply (op : ModGateOp) (x : Fin op.arity → Bool) :
    modInterpretation op x = decide ((BitString.weight x + op.constOnes) % op.modulus ≠ 0) := rfl
@[simp] theorem extGateCost_not : extGateCost (.ac .not) = 0 := rfl
@[simp] theorem extGateCost_and (ar : ℕ) : extGateCost (.ac (.and ar)) = 1 := rfl
@[simp] theorem extGateCost_or (ar : ℕ) : extGateCost (.ac (.or ar)) = 1 := rfl
@[simp] theorem extGateCost_gate (ar : ℕ) : extGateCost (.gate ar) = 1 := rfl
theorem emaj_eq (n T : ℕ) (x : BitString n) : emaj n T x = decide (BitString.weight x = T) := rfl

/-! ### Proposition 9: Divisibility Simulation of `MOD_m` by `MOD_{m * k}` -/

/-- **Proposition 9**: For all positive `m, k`, a `MOD_m` gate of fan-in `t` is simulated by a
`MOD_{m * k}` gate of fan-in `t * k` by repeating each input wire `k` times. -/
theorem proposition9_mod_mul_simulation (m t : ℕ) {k : ℕ} (hk : 0 < k) (x : Fin t → Bool) :
    modGate (m * k) (t * k) (fun j => x (finProdFinEquiv.symm j).1) = modGate m t x :=
  modGate_mul_right m t hk x

/-- Divisibility-semantics version of Proposition 9 (also supporting constant-`1` shifts). -/
theorem proposition9_modZero_mul_simulation (m t c : ℕ) {k : ℕ} (hk : 0 < k) (x : Fin t → Bool) :
    modZeroInterpretation ⟨m * k, t * k, c * k⟩ (fun j => x (finProdFinEquiv.symm j).1) =
      modZeroInterpretation ⟨m, t, c⟩ x := by
  simp only [modZeroInterpretation, weight_comp_finProdFinEquiv_fst, ← Nat.add_mul,
    Nat.mul_mod_mul_right, mul_eq_zero, hk.ne', or_false]

/-- Any `ModGateOp` with positive modulus `d ∣ m` can be replaced by a single `ModGateOp` of
modulus `m` with the same output, multiplying arity by `m / d`. -/
@[expose] def liftModLine {n g : ℕ} (m : ℕ) (l : Line modSignature n g) :
    Line modSignature n g :=
  let k := m / l.op.modulus
  ⟨⟨m, l.op.arity * k, l.op.constOnes * k⟩, fun j => l.wires (finProdFinEquiv.symm j).1⟩

/-- Lift every gate of a modular program whose moduli divide `m` to modulus `m`, preserving gate
count, depth, and semantics. -/
@[expose] def liftModProgram {n : ℕ} (m : ℕ) :
    {g : ℕ} → Program modSignature n g → Program modSignature n g
  | _, .empty => .empty
  | _, .gate p l => .gate (liftModProgram m p) (liftModLine m l)

theorem usesModulus_liftModProgram {n g : ℕ} (m : ℕ) (p : Program modSignature n g) :
    UsesModulus (liftModProgram m p) m := by
  induction p with
  | empty => intro j; exact j.elim0
  | gate p l ih =>
    intro j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp [liftModProgram, liftModLine]
    · simpa [liftModProgram] using ih j'

theorem wireDepths_liftModProgram {n g : ℕ} {m : ℕ} (hm : 0 < m)
    (p : Program modSignature n g) (hp : UsesModulusDvd p m) :
    ∀ w : Wire n g, (liftModProgram m p).wireDepths w = p.wireDepths w := by
  induction p with
  | empty => intro w; cases w with | input _ => rfl | gate j => exact j.elim0
  | gate p l ih =>
    have hp' : UsesModulusDvd p m := fun j => by simpa using hp j.castSucc
    have hl : 0 < l.op.modulus ∧ l.op.modulus ∣ m := by simpa using hp (Fin.last _)
    have hk : 0 < m / l.op.modulus := Nat.div_pos (Nat.le_of_dvd hm hl.2) hl.1
    have ih' := ih hp'
    intro w
    cases w with
    | input _ => rfl
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [liftModProgram, Program.wireDepths_gateWire, Program.depths_gate_last]
        apply le_antisymm
        · set d := l.depth p.wireDepths - 1
          have hd : l.depth p.wireDepths = d + 1 :=
            (Nat.sub_add_cancel (Line.depth_pos l p.wireDepths)).symm
          rw [hd, Line.depth_le_add_one_iff]
          intro a
          simp only [liftModLine, ih']
          exact (Line.depth_le_add_one_iff l p.wireDepths).1 (le_of_eq hd) _
        · set d := (liftModLine m l).depth (liftModProgram m p).wireDepths - 1
          have hd : (liftModLine m l).depth (liftModProgram m p).wireDepths = d + 1 :=
            (Nat.sub_add_cancel (Line.depth_pos _ _)).symm
          rw [hd, Line.depth_le_add_one_iff]
          intro a
          have h0 : Fin (m / l.op.modulus) := ⟨0, hk⟩
          have := (Line.depth_le_add_one_iff (liftModLine m l)
            (liftModProgram m p).wireDepths).1 (le_of_eq hd) (finProdFinEquiv (a, h0))
          simpa [liftModLine, ih'] using this
      · simpa [liftModProgram] using ih' (.gate j')

theorem trace_liftModProgram_modZero {n g : ℕ} {m : ℕ} (hm : 0 < m)
    (p : Program modSignature n g) (hp : UsesModulusDvd p m) (x : Fin n → Bool) :
    ∀ w : Wire n g,
      (liftModProgram m p).trace modZeroInterpretation x w =
        p.trace modZeroInterpretation x w := by
  induction p with
  | empty => intro w; cases w with | input _ => rfl | gate j => exact j.elim0
  | gate p l ih =>
    have hp' : UsesModulusDvd p m := fun j => by simpa using hp j.castSucc
    have hl : 0 < l.op.modulus ∧ l.op.modulus ∣ m := by simpa using hp (Fin.last _)
    have hk : 0 < m / l.op.modulus := Nat.div_pos (Nat.le_of_dvd hm hl.2) hl.1
    have hmul : l.op.modulus * (m / l.op.modulus) = m := Nat.mul_div_cancel' hl.2
    have ih' := ih hp'
    intro w
    cases w with
    | input _ => rfl
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [liftModProgram, Program.trace_gateWire, Program.gateFunction,
          Program.eval_gate_last, Line.eval, liftModLine]
        have hfun : (Wire.elim x ((liftModProgram m p).eval modZeroInterpretation x) ∘
              fun j : Fin (l.op.arity * (m / l.op.modulus)) =>
                l.wires (finProdFinEquiv.symm j).1) =
            (fun a => (Wire.elim x (p.eval modZeroInterpretation x) ∘ l.wires)
              (finProdFinEquiv.symm a).1) := funext fun a => ih' _
        rw [hfun]
        simp only [modZeroInterpretation, weight_comp_finProdFinEquiv_fst, ← Nat.add_mul]
        conv_lhs => rw [← hmul, Nat.mul_div_cancel_left _ hl.1, Nat.mul_mod_mul_right]
        simp [hk.ne']
      · exact (Program.trace_gate_castSucc _ _ _ _ (.gate j')).trans
          ((ih' (.gate j')).trans (Program.trace_gate_castSucc _ _ _ _ (.gate j')).symm)

theorem trace_liftModProgram_mod {n g : ℕ} {m : ℕ} (hm : 0 < m)
    (p : Program modSignature n g) (hp : UsesModulusDvd p m) (x : Fin n → Bool) :
    ∀ w : Wire n g,
      (liftModProgram m p).trace modInterpretation x w =
        p.trace modInterpretation x w := by
  induction p with
  | empty => intro w; cases w with | input _ => rfl | gate j => exact j.elim0
  | gate p l ih =>
    have hp' : UsesModulusDvd p m := fun j => by simpa using hp j.castSucc
    have hl : 0 < l.op.modulus ∧ l.op.modulus ∣ m := by simpa using hp (Fin.last _)
    have hk : 0 < m / l.op.modulus := Nat.div_pos (Nat.le_of_dvd hm hl.2) hl.1
    have hmul : l.op.modulus * (m / l.op.modulus) = m := Nat.mul_div_cancel' hl.2
    have ih' := ih hp'
    intro w
    cases w with
    | input _ => rfl
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [liftModProgram, Program.trace_gateWire, Program.gateFunction,
          Program.eval_gate_last, Line.eval, liftModLine]
        have hfun : (Wire.elim x ((liftModProgram m p).eval modInterpretation x) ∘
              fun j : Fin (l.op.arity * (m / l.op.modulus)) =>
                l.wires (finProdFinEquiv.symm j).1) =
            (fun a => (Wire.elim x (p.eval modInterpretation x) ∘ l.wires)
              (finProdFinEquiv.symm a).1) := funext fun a => ih' _
        rw [hfun]
        simp only [modInterpretation, weight_comp_finProdFinEquiv_fst, ← Nat.add_mul]
        conv_lhs => rw [← hmul, Nat.mul_div_cancel_left _ hl.1, Nat.mul_mod_mul_right]
        simp [hk.ne']
      · exact (Program.trace_gate_castSucc _ _ _ _ (.gate j')).trans
          ((ih' (.gate j')).trans (Program.trace_gate_castSucc _ _ _ _ (.gate j')).symm)

/-! ### Proposition 10: Linearization of AND of `MOD_b` Gates -/

section Linearization

private lemma dvd_zmod_pow_iff {p e : ℕ} [NeZero (p ^ e)] (he : 1 ≤ e) (y : ZMod (p ^ e)) :
    (p : ZMod (p ^ e)) ∣ y ↔ p ∣ y.val := by
  constructor
  · rintro ⟨w, hw⟩
    have : (p * w.val : ℕ) % p ^ e = y.val := by
      rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, ← hw]
    rw [← this]
    exact (Nat.dvd_mod_iff (dvd_pow_self p (by omega))).2 (dvd_mul_right p _)
  · rintro ⟨q, hq⟩
    exact ⟨(q : ZMod (p ^ e)), by rw [← ZMod.natCast_zmod_val y, hq, Nat.cast_mul]⟩

private lemma card_mul_pow_eq_zero {p m v : ℕ} [NeZero (p ^ m)] (hp : p.Prime) (hv : v ≤ m) :
    #{y : ZMod (p ^ m) | (p ^ v : ℕ) * y = 0} = p ^ v := by
  have hpe : p ^ m = p ^ v * p ^ (m - v) := by rw [← pow_add, Nat.add_sub_of_le hv]
  have hdvd_fn : ∀ y : ZMod (p ^ m), (p ^ v : ℕ) * y = 0 → p ^ (m - v) ∣ y.val := by
    intro y hy'
    have hd : p ^ m ∣ p ^ v * y.val := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]; exact hy'
    have hd' : p ^ v * p ^ (m - v) ∣ p ^ v * y.val := hpe ▸ hd
    exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos v)).1 hd'
  have hbij : #{y : ZMod (p ^ m) | (p ^ v : ℕ) * y = 0} = Fintype.card (Fin (p ^ v)) := by
    refine Finset.card_bij
      (fun y _ => ⟨y.val / p ^ (m - v), ?_⟩)
      (fun _ _ => mem_univ _)
      (fun y₁ hy₁ y₂ hy₂ heq => ?_)
      (fun a _ => ⟨((a.val * p ^ (m - v) : ℕ) : ZMod (p ^ m)), ?_, ?_⟩)
    · have hylt : y.val < p ^ (m - v) * p ^ v := by
        rw [Nat.mul_comm, ← hpe]; exact ZMod.val_lt y
      exact Nat.div_lt_of_lt_mul hylt
    · have h1 := hdvd_fn y₁ (mem_filter.1 hy₁).2
      have h2 := hdvd_fn y₂ (mem_filter.1 hy₂).2
      have hq : y₁.val / p ^ (m - v) = y₂.val / p ^ (m - v) := congrArg Fin.val heq
      exact ZMod.val_injective _ (by rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, hq])
    · simp only [mem_filter, mem_univ, true_and]
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, hpe]
      exact ⟨a.val, by ring⟩
    · ext
      dsimp only
      have hlt : a.val * p ^ (m - v) < p ^ m := by
        calc a.val * p ^ (m - v) < p ^ v * p ^ (m - v) :=
              Nat.mul_lt_mul_of_pos_right a.isLt (pow_pos hp.pos _)
          _ = p ^ m := hpe.symm
      rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel _ (pow_pos hp.pos _)]
  simpa using hbij

/-- Cardinality of the kernel of `c ↦ ∑ j, c j * z j` on `Fin k → ZMod (p ^ e)`: equals
`p ^ (e * k)` when `z = 0`, and `p ^ (k - 1)` times the count over `p`-divisible vectors
otherwise. -/
private lemma card_dot_eq_zero_prime_pow {p e k : ℕ} [NeZero (p ^ e)]
    (hp : p.Prime) (he : 1 ≤ e) (_hk : 1 ≤ k) (z : Fin k → ZMod (p ^ e))
    [DecidablePred fun c : Fin k → ZMod (p ^ e) =>
      (∀ j, (p : ZMod (p ^ e)) ∣ c j) ∧ ∑ j, c j * z j = 0] :
    #{c : Fin k → ZMod (p ^ e) | ∑ j, c j * z j = 0} =
      if z = 0 then p ^ (e * k)
      else p ^ (k - 1) *
        #{c : Fin k → ZMod (p ^ e) | (∀ j, (p : ZMod (p ^ e)) ∣ c j) ∧ ∑ j, c j * z j = 0} := by
  classical
  split_ifs with hz
  · subst hz
    simp [ZMod.card, pow_mul]
  · have hex : ∃ j : Fin k, z j ≠ 0 := by
      by_contra h; push Not at h; exact hz (funext h)
    let valNat : Fin k → ℕ := fun j => (z j).val
    let S : Finset (Fin k) := univ.filter fun j => z j ≠ 0
    have hS : S.Nonempty := by
      obtain ⟨j, hj⟩ := hex; exact ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩⟩
    obtain ⟨j₀, hj₀S, hj₀min⟩ := S.exists_min_image (fun j => (valNat j).factorization p) hS
    have hj₀ : z j₀ ≠ 0 := (mem_filter.1 hj₀S).2
    have hval0 : valNat j₀ ≠ 0 := fun h => hj₀ ((ZMod.val_eq_zero _).1 h)
    set v := (valNat j₀).factorization p
    have hv_lt : v < e := by
      by_contra hge
      have hdvd : p ^ e ∣ valNat j₀ :=
        (Nat.pow_dvd_pow p (Nat.le_of_not_lt hge)).trans (Nat.ordProj_dvd (valNat j₀) p)
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hval0) hdvd
      have hlt := ZMod.val_lt (z j₀)
      exact not_lt_of_ge hle hlt
    have hdiv_all : ∀ j, ∃ r : ZMod (p ^ e), z j = (p ^ v : ℕ) * r := by
      intro j
      by_cases hj : z j = 0
      · exact ⟨0, by simp [hj]⟩
      · have hle : v ≤ (valNat j).factorization p := hj₀min j (mem_filter.2 ⟨mem_univ _, hj⟩)
        have hdvd : p ^ v ∣ valNat j :=
          (Nat.pow_dvd_pow p hle).trans (Nat.ordProj_dvd (valNat j) p)
        obtain ⟨q, hq⟩ := hdvd
        refine ⟨(q : ZMod (p ^ e)), ?_⟩
        rw [← ZMod.natCast_zmod_val (z j)]
        change (valNat j : ZMod (p ^ e)) = _
        rw [hq, Nat.cast_mul]
    have hunit : ∃ u : (ZMod (p ^ e))ˣ, z j₀ = (p ^ v : ℕ) * (u : ZMod (p ^ e)) := by
      obtain ⟨q, hq⟩ := Nat.ordProj_dvd (valNat j₀) p
      have hcop : Nat.Coprime q (p ^ e) := by
        apply Nat.Coprime.pow_right
        rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
        intro hpq
        have hdvd' : p ^ (v + 1) ∣ valNat j₀ := by
          rw [hq, pow_succ]; exact mul_dvd_mul_left _ hpq
        have hle := (hp.pow_dvd_iff_le_factorization hval0).1 hdvd'
        omega
      refine ⟨ZMod.unitOfCoprime q hcop, ?_⟩
      rw [ZMod.coe_unitOfCoprime, ← ZMod.natCast_zmod_val (z j₀)]
      change (valNat j₀ : ZMod (p ^ e)) = _
      rw [hq, Nat.cast_mul]
    obtain ⟨u, hu⟩ := hunit
    choose r hr using hdiv_all
    have hmul_zero : ∀ (t : ZMod (p ^ e)),
        #{x : ZMod (p ^ e) | (p ^ v : ℕ) * (x * (u : ZMod (p ^ e)) + t) = 0} = p ^ v := by
      intro t
      let f : ZMod (p ^ e) ≃ ZMod (p ^ e) :=
        { toFun := fun x => x * (u : ZMod (p ^ e)) + t
          invFun := fun y => (y - t) * ((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e))
          left_inv := fun x => by simp [mul_assoc]
          right_inv := fun y => by simp [mul_assoc] }
      have hcard : #{x : ZMod (p ^ e) | (p ^ v : ℕ) * (x * (u : ZMod (p ^ e)) + t) = 0} =
          #{y : ZMod (p ^ e) | (p ^ v : ℕ) * y = 0} := by
        refine Finset.card_bij (fun x _ => f x) (fun x hx => ?_) (fun _ _ _ _ h => f.injective h)
          (fun y hy => ⟨f.symm y, ?_, f.apply_symm_apply y⟩)
        · simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx
        · simp only [mem_filter, mem_univ, true_and] at hy ⊢; simpa [f] using hy
      rw [hcard]
      exact card_mul_pow_eq_zero hp hv_lt.le
    let restType := {j : Fin k // j ≠ j₀} → ZMod (p ^ e)
    have hcard_ne : Fintype.card {j : Fin k // j ≠ j₀} = k - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
    have hcard_rest : Fintype.card restType = (p ^ e) ^ (k - 1) := by
      rw [Fintype.card_fun, ZMod.card, hcard_ne]
    have hLHS : #{c : Fin k → ZMod (p ^ e) | ∑ j, c j * z j = 0} =
        (p ^ e) ^ (k - 1) * p ^ v := by
      let proj : (Fin k → ZMod (p ^ e)) → restType := fun c j => c j.1
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
        (g := proj) (t := univ) (fun _ _ => mem_univ _)]
      have hfib : ∀ (c' : restType),
          ∑ c ∈ (univ.filter fun c : Fin k → ZMod (p ^ e) => ∑ j, c j * z j = 0)
            with proj c = c', (1 : ℕ) = p ^ v := by
        intro c'
        rw [← Finset.card_eq_sum_ones]
        have heq_card : #(Finset.filter (fun c => proj c = c')
            (univ.filter fun c : Fin k → ZMod (p ^ e) => ∑ j, c j * z j = 0)) =
            #{x : ZMod (p ^ e) | (p ^ v : ℕ) *
              (x * (u : ZMod (p ^ e)) + ∑ j : {j : Fin k // j ≠ j₀}, c' j * r j.1) = 0} := by
          refine Finset.card_bij (fun c _ => c j₀) (fun c hc => ?_) (fun c₁ hc₁ c₂ hc₂ h0 => ?_)
            (fun x hx => ⟨fun j => if h : j = j₀ then x else c' ⟨j, h⟩, ?_, by simp⟩)
          · simp only [mem_filter, mem_univ, true_and] at hc ⊢
            rcases hc with ⟨hsum, hproj⟩
            have hsplit : ∑ j : Fin k, c j * z j =
                c j₀ * z j₀ + ∑ j ∈ univ.erase j₀, c j * z j :=
              (Finset.add_sum_erase univ (fun j => c j * z j) (mem_univ j₀)).symm
            rw [hsplit, hu] at hsum
            have hsum_rest : ∑ j ∈ univ.erase j₀, c j * z j =
                (p ^ v : ℕ) * ∑ j : {j : Fin k // j ≠ j₀}, c' j * r j.1 := by
              rw [Finset.mul_sum,
                Finset.sum_subtype (p := fun j => j ≠ j₀) (univ.erase j₀) (fun j => by simp)]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hc'j : c j.1 = c' j := congrFun hproj j
              rw [hc'j, hr j.1]; ring
            rw [hsum_rest] at hsum
            convert hsum using 1; ring
          · simp only [mem_filter, mem_univ, true_and] at hc₁ hc₂
            funext j
            by_cases hj : j = j₀
            · subst hj; exact h0
            · exact (congrFun hc₁.2 ⟨j, hj⟩).trans (congrFun hc₂.2 ⟨j, hj⟩).symm
          · simp only [mem_filter, mem_univ, true_and] at hx ⊢
            refine ⟨?_, funext fun j => by simp [proj, j.2]⟩
            rw [← Finset.add_sum_erase univ _ (mem_univ j₀)]
            simp only [↓reduceDIte, hu]
            have hsum_rest : ∑ j ∈ univ.erase j₀,
                (if h : j = j₀ then x else c' ⟨j, h⟩) * z j =
                (p ^ v : ℕ) * ∑ j : {j : Fin k // j ≠ j₀}, c' j * r j.1 := by
              rw [Finset.mul_sum,
                Finset.sum_subtype (p := fun j => j ≠ j₀) (univ.erase j₀) (fun j => by simp)]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [j.2, ↓reduceDIte, hr j.1]; ring
            rw [hsum_rest]
            convert hx using 1; ring
        rw [heq_card]
        exact hmul_zero _
      simp [hfib, hcard_rest]
    have : NeZero (p ^ (e - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have hmul_zero_p : ∀ (t : ZMod (p ^ e)),
        #{x : Fin (p ^ (e - 1)) |
          (p ^ (v + 1) : ℕ) * ((x.val : ZMod (p ^ e)) * (u : ZMod (p ^ e)) + t) = 0} = p ^ v := by
      intro t
      have hiff : ∀ x : ZMod (p ^ (e - 1)),
          (p ^ (v + 1) : ℕ) * (((x.val : ℕ) : ZMod (p ^ e)) * (u : ZMod (p ^ e)) + t) = 0 ↔
          (p ^ v : ℕ) * (x * ((u : ZMod (p ^ e)).val : ZMod (p ^ (e - 1))) +
            (t.val : ZMod (p ^ (e - 1)))) = 0 := by
        intro x
        set A : ℕ := x.val * (u : ZMod (p ^ e)).val + t.val
        have hLHS_eq : (p ^ (v + 1) : ℕ) *
            (((x.val : ℕ) : ZMod (p ^ e)) * (u : ZMod (p ^ e)) + t) =
            ((p ^ (v + 1) * A : ℕ) : ZMod (p ^ e)) := by
          simp only [A, Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val]
        have hRHS_eq : (p ^ v : ℕ) * (x * ((u : ZMod (p ^ e)).val : ZMod (p ^ (e - 1))) +
            (t.val : ZMod (p ^ (e - 1)))) = ((p ^ v * A : ℕ) : ZMod (p ^ (e - 1))) := by
          simp only [A, Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val]
        rw [hLHS_eq, hRHS_eq, ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff]
        have hpe : p ^ e = p * p ^ (e - 1) := by rw [← pow_succ', Nat.sub_add_cancel he]
        rw [hpe, pow_succ', mul_assoc]
        exact Nat.mul_dvd_mul_iff_left hp.pos
      have hu_cop : Nat.Coprime (u : ZMod (p ^ e)).val (p ^ (e - 1)) := by
        have hcop_e : Nat.Coprime (u : ZMod (p ^ e)).val (p ^ e) := by
          rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact u.isUnit
        exact Nat.Coprime.coprime_dvd_right (Nat.pow_dvd_pow p (Nat.sub_le e 1)) hcop_e
      let u' : (ZMod (p ^ (e - 1)))ˣ := ZMod.unitOfCoprime _ hu_cop
      have hbij1 : #{x : Fin (p ^ (e - 1)) |
          (p ^ (v + 1) : ℕ) * ((x.val : ZMod (p ^ e)) * (u : ZMod (p ^ e)) + t) = 0} =
          #{x : ZMod (p ^ (e - 1)) |
            (p ^ v : ℕ) * (x * (u' : ZMod (p ^ (e - 1))) + (t.val : ZMod (p ^ (e - 1)))) = 0} := by
        refine Finset.card_bij (fun x _ => (x.val : ZMod (p ^ (e - 1)))) (fun x hx => ?_)
          (fun x₁ _ x₂ _ h => ?_) (fun y hy => ⟨⟨y.val, ZMod.val_lt y⟩, ?_, ?_⟩)
        · simp only [mem_filter, mem_univ, true_and] at hx ⊢
          rw [ZMod.coe_unitOfCoprime, ← hiff, ZMod.val_natCast_of_lt x.isLt]; exact hx
        · ext
          have h1 := congrArg ZMod.val h
          rwa [ZMod.val_natCast_of_lt x₁.isLt, ZMod.val_natCast_of_lt x₂.isLt] at h1
        · simp only [mem_filter, mem_univ, true_and] at hy ⊢
          rw [ZMod.coe_unitOfCoprime] at hy
          exact (hiff y).2 hy
        · exact ZMod.natCast_zmod_val y
      rw [hbij1]
      let t' : ZMod (p ^ (e - 1)) := (t.val : ZMod (p ^ (e - 1)))
      let f' : ZMod (p ^ (e - 1)) ≃ ZMod (p ^ (e - 1)) :=
        { toFun := fun x => x * (u' : ZMod (p ^ (e - 1))) + t'
          invFun := fun y => (y - t') * ((u'⁻¹ : (ZMod (p ^ (e - 1)))ˣ) : ZMod (p ^ (e - 1)))
          left_inv := fun x => by simp [mul_assoc]
          right_inv := fun y => by simp [mul_assoc] }
      have hcard' : #{x : ZMod (p ^ (e - 1)) | (p ^ v : ℕ) * (f' x) = 0} =
          #{y : ZMod (p ^ (e - 1)) | (p ^ v : ℕ) * y = 0} := by
        refine Finset.card_bij (fun x _ => f' x) (fun x hx => ?_) (fun _ _ _ _ h => f'.injective h)
          (fun y hy => ⟨f'.symm y, ?_, f'.apply_symm_apply y⟩)
        · simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx
        · simp only [mem_filter, mem_univ, true_and] at hy ⊢; simpa using hy
      change #{x : ZMod (p ^ (e - 1)) | (p ^ v : ℕ) * f' x = 0} = p ^ v
      rw [hcard']
      exact card_mul_pow_eq_zero hp (by omega)
    have hRHS_bij :
        #{c : Fin k → ZMod (p ^ e) | (∀ j, (p : ZMod (p ^ e)) ∣ c j) ∧ ∑ j, c j * z j = 0} =
        #{c' : Fin k → Fin (p ^ (e - 1)) |
          ∑ j, (p : ZMod (p ^ e)) * (c' j).val * z j = 0} := by
      refine Finset.card_bij
        (fun c _ j => ⟨(c j).val / p, ?_⟩)
        (fun c hc => ?_)
        (fun c₁ hc₁ c₂ hc₂ heq => ?_)
        (fun c' hc' => ⟨fun j => ((p * (c' j).val : ℕ) : ZMod (p ^ e)), ?_, ?_⟩)
      · have hlt : (c j).val < p * p ^ (e - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel he]; exact ZMod.val_lt (c j)
        exact Nat.div_lt_of_lt_mul hlt
      · simp only [mem_filter, mem_univ, true_and] at hc ⊢
        rcases hc with ⟨hd, hsum⟩
        convert hsum using 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hdj : p ∣ (c j).val := (dvd_zmod_pow_iff he (c j)).1 (hd j)
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hdj, ZMod.natCast_zmod_val]
      · simp only [mem_filter, mem_univ, true_and] at hc₁ hc₂
        funext j
        have h1 : p ∣ (c₁ j).val := (dvd_zmod_pow_iff he (c₁ j)).1 (hc₁.1 j)
        have h2 : p ∣ (c₂ j).val := (dvd_zmod_pow_iff he (c₂ j)).1 (hc₂.1 j)
        have hq : (c₁ j).val / p = (c₂ j).val / p := congrArg (fun f => (f j).val) heq
        exact ZMod.val_injective _ (by rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, hq])
      · simp only [mem_filter, mem_univ, true_and] at hc' ⊢
        refine ⟨fun j => ⟨((c' j).val : ZMod (p ^ e)), by rw [Nat.cast_mul]⟩, ?_⟩
        convert hc' using 1
        refine Finset.sum_congr rfl fun j _ => by rw [Nat.cast_mul]
      · funext j; ext; dsimp only
        have hlt : p * (c' j).val < p ^ e := by
          calc p * (c' j).val < p * p ^ (e - 1) := Nat.mul_lt_mul_of_pos_left (c' j).isLt hp.pos
            _ = p ^ e := by rw [← pow_succ', Nat.sub_add_cancel he]
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel_left _ hp.pos]
    let restTypeP := {j : Fin k // j ≠ j₀} → Fin (p ^ (e - 1))
    have hcard_restP : Fintype.card restTypeP = (p ^ (e - 1)) ^ (k - 1) := by
      rw [Fintype.card_fun, Fintype.card_fin, hcard_ne]
    have hRHS : #{c' : Fin k → Fin (p ^ (e - 1)) |
        ∑ j, (p : ZMod (p ^ e)) * (c' j).val * z j = 0} =
        (p ^ (e - 1)) ^ (k - 1) * p ^ v := by
      let projP : (Fin k → Fin (p ^ (e - 1))) → restTypeP := fun c j => c j.1
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
        (g := projP) (t := univ) (fun _ _ => mem_univ _)]
      have hfib : ∀ (c' : restTypeP),
          ∑ c ∈ (univ.filter fun c : Fin k → Fin (p ^ (e - 1)) =>
              ∑ j, (p : ZMod (p ^ e)) * (c j).val * z j = 0)
            with projP c = c', (1 : ℕ) = p ^ v := by
        intro c'
        rw [← Finset.card_eq_sum_ones]
        have heq_card : #(Finset.filter (fun c => projP c = c')
            (univ.filter fun c : Fin k → Fin (p ^ (e - 1)) =>
              ∑ j, (p : ZMod (p ^ e)) * (c j).val * z j = 0)) =
            #{x : Fin (p ^ (e - 1)) | (p ^ (v + 1) : ℕ) *
              ((x.val : ZMod (p ^ e)) * (u : ZMod (p ^ e)) +
                ∑ j : {j : Fin k // j ≠ j₀}, ((c' j).val : ZMod (p ^ e)) * r j.1) = 0} := by
          refine Finset.card_bij (fun c _ => c j₀) (fun c hc => ?_) (fun c₁ hc₁ c₂ hc₂ h0 => ?_)
            (fun x hx => ⟨fun j => if h : j = j₀ then x else c' ⟨j, h⟩, ?_, by simp⟩)
          · simp only [mem_filter, mem_univ, true_and] at hc ⊢
            rcases hc with ⟨hsum, hproj⟩
            rw [← Finset.add_sum_erase univ _ (mem_univ j₀), hu] at hsum
            have hsum_rest : ∑ j ∈ univ.erase j₀, (p : ZMod (p ^ e)) * (c j).val * z j =
                (p ^ (v + 1) : ℕ) *
                  ∑ j : {j : Fin k // j ≠ j₀}, ((c' j).val : ZMod (p ^ e)) * r j.1 := by
              rw [Finset.mul_sum,
                Finset.sum_subtype (p := fun j => j ≠ j₀) (univ.erase j₀) (fun j => by simp)]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hc'j : c j.1 = c' j := congrFun hproj j
              rw [hc'j, hr j.1, pow_succ, Nat.cast_mul]; ring
            rw [hsum_rest] at hsum
            convert hsum using 1; rw [pow_succ, Nat.cast_mul]; ring
          · simp only [mem_filter, mem_univ, true_and] at hc₁ hc₂
            funext j
            by_cases hj : j = j₀
            · subst hj; exact h0
            · exact (congrFun hc₁.2 ⟨j, hj⟩).trans (congrFun hc₂.2 ⟨j, hj⟩).symm
          · simp only [mem_filter, mem_univ, true_and] at hx ⊢
            refine ⟨?_, funext fun j => by simp [projP, j.2]⟩
            rw [← Finset.add_sum_erase univ _ (mem_univ j₀)]
            simp only [↓reduceDIte, hu]
            have hsum_rest : ∑ j ∈ univ.erase j₀, (p : ZMod (p ^ e)) *
                ((if h : j = j₀ then x else c' ⟨j, h⟩).val : ZMod (p ^ e)) * z j =
                (p ^ (v + 1) : ℕ) *
                  ∑ j : {j : Fin k // j ≠ j₀}, ((c' j).val : ZMod (p ^ e)) * r j.1 := by
              rw [Finset.mul_sum,
                Finset.sum_subtype (p := fun j => j ≠ j₀) (univ.erase j₀) (fun j => by simp)]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [j.2, ↓reduceDIte, hr j.1, pow_succ, Nat.cast_mul]; ring
            rw [hsum_rest]
            convert hx using 1; rw [pow_succ, Nat.cast_mul]; ring
        rw [heq_card]
        exact hmul_zero_p _
      simp [hfib, hcard_restP]
    rw [hLHS, hRHS_bij, hRHS, ← mul_assoc, ← mul_pow]
    congr 2
    rw [← pow_succ', Nat.sub_add_cancel he]

/-- Existence of a subgroup of order `p - 1` in `(ZMod (p ^ e))ˣ` whose non-identity elements are
not congruent to `1` modulo `p`. -/
private lemma exists_teichmuller_subgroup {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    ∃ H : Subgroup (ZMod (p ^ e))ˣ,
      Nat.card H = p - 1 ∧
      ∀ h ∈ H, h ≠ 1 → IsUnit ((h : ZMod (p ^ e)) - 1) := by
  classical
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨⊥, by simp, fun h hh hne => (hne (Subgroup.mem_bot.1 hh)).elim⟩
  · have : IsCyclic (ZMod (p ^ e))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 e
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod (p ^ e))ˣ)
    have hcard_units : Fintype.card (ZMod (p ^ e))ˣ = p ^ (e - 1) * (p - 1) := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp he]
    have hord_g : orderOf g = p ^ (e - 1) * (p - 1) := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_units]
    set h₀ : (ZMod (p ^ e))ˣ := g ^ (p ^ (e - 1))
    have hord_h₀ : orderOf h₀ = p - 1 := by
      rw [orderOf_pow, hord_g, mul_comm (p ^ (e - 1)), Nat.gcd_mul_left_left,
        Nat.mul_div_cancel _ (pow_pos hp.pos _)]
    refine ⟨Subgroup.zpowers h₀, ?_, ?_⟩
    · rw [Nat.card_zpowers, hord_h₀]
    · intro h hh hne
      have hne_mod_p :
          ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (h : ZMod (p ^ e)) ≠ 1 := by
        intro heq1
        let φ : (ZMod (p ^ e))ˣ →* (ZMod p)ˣ :=
          Units.map (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)).toMonoidHom
        have hker : h ∈ φ.ker := by rw [MonoidHom.mem_ker]; ext; exact heq1
        have hord_dvd1 : orderOf h ∣ p - 1 := by
          have : orderOf h ∣ Fintype.card (Subgroup.zpowers h₀) := by
            rw [← Subgroup.orderOf_mk _ hh]; exact orderOf_dvd_card
          rwa [← Nat.card_eq_fintype_card, Nat.card_zpowers, hord_h₀] at this
        have hord_dvd2 : orderOf h ∣ p ^ (e - 1) := by
          have hsurj : Function.Surjective φ := by
            intro y
            have : Fact p.Prime := ⟨hp⟩
            have hcop : Nat.Coprime (y : ZMod p).val (p ^ e) := by
              apply Nat.Coprime.pow_right
              rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
              intro hd
              exact Units.ne_zero y (by
                rw [← ZMod.natCast_zmod_val (y : ZMod p), ZMod.natCast_eq_zero_iff]; exact hd)
            refine ⟨ZMod.unitOfCoprime (y : ZMod p).val hcop, ?_⟩
            ext; simp [φ, ZMod.coe_unitOfCoprime]
          have hcard_ker : Fintype.card φ.ker * Fintype.card (ZMod p)ˣ =
              Fintype.card (ZMod (p ^ e))ˣ := by
            have hidx_mul := Subgroup.card_mul_index φ.ker
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hidx_mul
            have hidx : φ.ker.index = Fintype.card (ZMod p)ˣ := by
              rw [Subgroup.index_eq_card,
                Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv,
                Nat.card_eq_fintype_card]
            simpa [hidx] using hidx_mul
          have hcard_zp : Fintype.card (ZMod p)ˣ = p - 1 := by
            rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
          have hker_eq : Fintype.card φ.ker = p ^ (e - 1) := by
            rw [hcard_zp, hcard_units] at hcard_ker
            exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.one_lt) hcard_ker
          have : orderOf h ∣ Fintype.card φ.ker := by
            rw [← Subgroup.orderOf_mk _ hker]; exact orderOf_dvd_card
          rwa [hker_eq] at this
        have hcop : Nat.Coprime (p - 1) (p ^ (e - 1)) := by
          apply Nat.Coprime.pow_right
          rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
          intro hd
          have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hd
          have hp2' := hp.two_le
          omega
        exact hne (orderOf_eq_one_iff.1
          (Nat.dvd_one.1 (hcop.gcd_eq_one ▸ Nat.dvd_gcd hord_dvd1 hord_dvd2)))
      rw [← ZMod.natCast_zmod_val ((h : ZMod (p ^ e)) - 1), ZMod.isUnit_iff_coprime]
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hd
      apply hne_mod_p
      have h0 : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
          ((h : ZMod (p ^ e)) - 1) = 0 := by
        rw [← ZMod.natCast_zmod_val ((h : ZMod (p ^ e)) - 1), map_natCast,
          ZMod.natCast_eq_zero_iff]
        exact hd
      rw [map_sub, map_one, sub_eq_zero] at h0
      exact h0

/-- Prime-power linearization over `ℤ`: for a prime power `p ^ e` (`e ≥ 1`), there exist
integer coefficients `coeff : (Fin k → ZMod (p ^ e)) → ℤ` such that for all `z`,
`∑ c, coeff c * 1[c · z = 0] = p ^ (e * k) * 1[z = 0]`. -/
private lemma exists_prime_pow_linearization_int {p e k : ℕ} [NeZero (p ^ e)]
    (hp : p.Prime) (he : 1 ≤ e) :
    ∃ coeff : (Fin k → ZMod (p ^ e)) → ℤ,
      ∀ z : Fin k → ZMod (p ^ e),
        ∑ c, coeff c * (if ∑ j, c j * z j = 0 then (1 : ℤ) else 0) =
          (p ^ (e * k) : ℤ) * (if z = 0 then 1 else 0) := by
  classical
  by_cases hk : k = 0
  · subst hk
    refine ⟨fun _ => 1, fun z => ?_⟩
    have hz : z = 0 := funext fun j => j.elim0
    simp [hz]
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
  obtain ⟨H, hHcard, hHfree⟩ := exists_teichmuller_subgroup hp he
  let act : H → (Fin k → ZMod (p ^ e)) → (Fin k → ZMod (p ^ e)) :=
    fun h c j => ((h : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) * c j
  have hact_mul : ∀ h₁ h₂ c, act (h₁ * h₂) c = act h₁ (act h₂ c) := by
    intro h₁ h₂ c; funext j; simp [act, mul_assoc]
  have hact_one : ∀ c, act 1 c = c := fun c => funext fun j => by simp [act]
  have hact_inj : ∀ h : H, Function.Injective (act h) := by
    intro h c₁ c₂ heq
    simpa [← hact_mul, hact_one] using congrArg (act h⁻¹) heq
  have hact_free : ∀ c : Fin k → ZMod (p ^ e), c ≠ 0 → ∀ h : H, act h c = c → h = 1 := by
    intro c hc h heq
    by_contra hne
    apply hc; funext j
    have hj : (((h : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) - 1) * c j = 0 := by
      have := congrFun heq j; dsimp [act] at this; linear_combination this
    exact (hHfree h.1 h.2 (fun h1 => hne (Subtype.ext h1))).mul_right_eq_zero.1 hj
  let orb (c : Fin k → ZMod (p ^ e)) : Finset (Fin k → ZMod (p ^ e)) :=
    univ.image (fun h : H => act h c)
  have hmem_orb_self : ∀ c, c ∈ orb c := fun c => mem_image.2 ⟨1, mem_univ _, hact_one c⟩
  have horb_eq : ∀ c₁ c₂, c₂ ∈ orb c₁ → orb c₂ = orb c₁ := by
    intro c₁ c₂ hmem
    obtain ⟨h₀, _, rfl⟩ := mem_image.1 hmem
    ext x; simp only [orb, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨h * h₀, hact_mul h h₀ c₁⟩
    · rintro ⟨h, rfl⟩; exact ⟨h * h₀⁻¹, by rw [← hact_mul, mul_assoc, inv_mul_cancel, mul_one]⟩
  have hcard_orb : ∀ c, c ≠ 0 → #(orb c) = p - 1 := by
    intro c hc
    rw [Finset.card_image_of_injective _ (fun h₁ h₂ heq => by
      have h1 : act (h₂⁻¹ * h₁) c = c := by
        rw [hact_mul, heq, ← hact_mul, inv_mul_cancel, hact_one]
      exact (inv_mul_eq_one.1 (hact_free c hc _ h1)).symm), card_univ, ← Nat.card_eq_fintype_card,
      hHcard]
  let R : Setoid (Fin k → ZMod (p ^ e)) :=
    ⟨fun c₁ c₂ => c₂ ∈ orb c₁,
      ⟨hmem_orb_self,
        fun h => by rw [horb_eq _ _ h]; exact hmem_orb_self _,
        fun h1 h2 => by rw [← horb_eq _ _ h1]; exact h2⟩⟩
  let reps : Finset (Fin k → ZMod (p ^ e)) :=
    univ.filter fun c => c ≠ 0 ∧ @Quotient.out _ R (Quotient.mk R c) = c
  have hsum_reps : ∀ (P : (Fin k → ZMod (p ^ e)) → Prop) [DecidablePred P],
      (∀ h : H, ∀ c, P (act h c) ↔ P c) →
      ((p - 1 : ℕ) : ℤ) * (∑ c ∈ reps, if P c then (1 : ℤ) else 0) =
        ∑ c ∈ univ.erase 0, if P c then (1 : ℤ) else 0 := by
    intro P _ hPinv
    let q : (Fin k → ZMod (p ^ e)) → (Fin k → ZMod (p ^ e)) :=
      fun c => @Quotient.out _ R (Quotient.mk R c)
    have hq_mem : ∀ c ∈ univ.erase 0, q c ∈ reps := by
      intro c hc
      have hc0 : c ≠ 0 := (mem_erase.1 hc).1
      have heq : R.r c (q c) := Quotient.exact (Quotient.out_eq (Quotient.mk R c)).symm
      have hq0 : q c ≠ 0 := by
        intro h0
        obtain ⟨h, _, hh⟩ := mem_image.1 heq
        exact hc0 (hact_inj h ((hh.trans h0).trans (by funext j; simp [act])))
      refine mem_filter.2 ⟨mem_univ _, hq0, ?_⟩
      simp only [q]; rw [Quotient.out_eq]
    rw [← Finset.sum_fiberwise_of_maps_to (g := q) hq_mem, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_ne : r ≠ 0 := (mem_filter.1 hr).2.1
    have hr_out : q r = r := (mem_filter.1 hr).2.2
    have hfib_eq : (univ.erase 0).filter (fun c => q c = r) = orb r := by
      ext c; simp only [mem_filter, mem_erase, mem_univ, and_true]
      constructor
      · rintro ⟨_, hqc⟩
        have hmk : Quotient.mk R c = Quotient.mk R r := by
          rw [← Quotient.out_eq (Quotient.mk R c)]
          exact congrArg (Quotient.mk R) hqc
        exact Quotient.exact hmk.symm
      · intro hc_orb
        have hc0 : c ≠ 0 := by
          intro h0; subst h0
          obtain ⟨h, _, hh⟩ := mem_image.1 hc_orb
          exact hr_ne (hact_inj h (hh.trans (by funext j; simp [act])))
        refine ⟨hc0, ?_⟩
        have hmk : Quotient.mk R c = Quotient.mk R r := Quotient.sound (R.symm hc_orb)
        simp only [q, hmk]; exact hr_out
    rw [hfib_eq]
    have hconst : ∀ c ∈ orb r, (if P c then (1 : ℤ) else 0) = if P r then 1 else 0 := by
      intro c hc; obtain ⟨h, _, rfl⟩ := mem_image.1 hc; simp [hPinv h r]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard_orb r hr_ne, nsmul_eq_mul]
  have hdvd_geom : (p - 1) ∣ (p ^ (k - 1) - 1) := Nat.sub_one_dvd_pow_sub_one p (k - 1)
  let c0 : ℤ := -((p ^ (k - 1) - 1) / (p - 1) : ℕ)
  let coeff0 : (Fin k → ZMod (p ^ e)) → ℤ := fun c =>
    if c = 0 then c0
    else if c ∈ reps then (1 : ℤ) -
      (if ∀ j, (p : ZMod (p ^ e)) ∣ c j then (p ^ (k - 1) : ℤ) else 0)
    else 0
  refine ⟨fun c => (p : ℤ) * coeff0 c, fun z => ?_⟩
  have hscale : ∑ c, (p : ℤ) * coeff0 c * (if ∑ j, c j * z j = 0 then (1 : ℤ) else 0) =
      (p : ℤ) * ∑ c, coeff0 c * (if ∑ j, c j * z j = 0 then (1 : ℤ) else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
  dsimp only
  rw [hscale]
  have hkey : ((p - 1 : ℕ) : ℤ) *
      ∑ c, coeff0 c * (if ∑ j, c j * z j = 0 then (1 : ℤ) else 0) =
      ((p - 1 : ℕ) : ℤ) * ((p ^ (e * k - 1) : ℕ) : ℤ) * (if z = 0 then 1 else 0) := by
    rw [← Finset.add_sum_erase univ _ (mem_univ (0 : Fin k → ZMod (p ^ e)))]
    have h0 : coeff0 0 * (if ∑ j, (0 : Fin k → ZMod (p ^ e)) j * z j = 0 then (1 : ℤ) else 0) =
        c0 := by simp [coeff0]
    rw [h0, mul_add]
    have hc0_mul : ((p - 1 : ℕ) : ℤ) * c0 = -((p ^ (k - 1) - 1 : ℕ) : ℤ) := by
      simp only [c0, mul_neg, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd_geom]
    rw [hc0_mul]
    have hreps_sub : reps ⊆ univ.erase 0 := fun c hc =>
      mem_erase.2 ⟨(mem_filter.1 hc).2.1, mem_univ _⟩
    have hsum_erase : ∑ c ∈ univ.erase 0, coeff0 c * (if ∑ j, c j * z j = 0 then (1 : ℤ) else 0) =
        (∑ c ∈ reps, if ∑ j, c j * z j = 0 then (1 : ℤ) else 0) -
        (p ^ (k - 1) : ℤ) *
          ∑ c ∈ reps, if (∀ j, (p : ZMod (p ^ e)) ∣ c j) ∧ ∑ j, c j * z j = 0
            then (1 : ℤ) else 0 := by
      rw [← Finset.sum_subset hreps_sub (fun c hc hnot => by
        simp [coeff0, (mem_erase.1 hc).1, hnot])]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c hc => ?_
      simp only [coeff0, (mem_filter.1 hc).2.1, ↓reduceIte, hc]
      by_cases h1 : ∑ j, c j * z j = 0 <;> by_cases h2 : ∀ j, (p : ZMod (p ^ e)) ∣ c j <;>
        simp [h1, h2]
    rw [hsum_erase, mul_sub, ← mul_assoc, mul_comm ((p - 1 : ℕ) : ℤ) (p ^ (k - 1) : ℤ), mul_assoc]
    have hinv1 : ∀ h : H, ∀ c, (∑ j, act h c j * z j = 0) ↔ (∑ j, c j * z j = 0) := by
      intro h c
      have hmul : ∑ j, act h c j * z j =
          ((h : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) * ∑ j, c j * z j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp [act, mul_assoc]
      rw [hmul]; exact (Units.isUnit (h : (ZMod (p ^ e))ˣ)).mul_right_eq_zero
    have hinv2 : ∀ h : H, ∀ c,
        ((∀ j, (p : ZMod (p ^ e)) ∣ act h c j) ∧ ∑ j, act h c j * z j = 0) ↔
        ((∀ j, (p : ZMod (p ^ e)) ∣ c j) ∧ ∑ j, c j * z j = 0) := by
      intro h c
      refine and_congr (forall_congr' fun j => ?_) (hinv1 h c)
      constructor
      · rintro ⟨w, hw⟩
        refine ⟨(((h : (ZMod (p ^ e))ˣ)⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) * w, ?_⟩
        have h1 := congrArg (fun t =>
          (((h : (ZMod (p ^ e))ˣ)⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) * t) hw
        dsimp [act] at h1; rw [← mul_assoc, Units.inv_mul, one_mul] at h1; rw [h1]; ring
      · rintro ⟨w, hw⟩
        exact ⟨((h : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) * w, by dsimp [act]; rw [hw]; ring⟩
    rw [hsum_reps _ hinv1, hsum_reps _ hinv2]
    have hA : (∑ c ∈ (univ : Finset (Fin k → ZMod (p ^ e))).erase 0,
        if ∑ j, c j * z j = 0 then (1 : ℤ) else 0) =
        (#{c : Fin k → ZMod (p ^ e) | ∑ j, c j * z j = 0} : ℤ) - 1 := by
      have hfull := (Finset.add_sum_erase univ
        (fun c : Fin k → ZMod (p ^ e) => if ∑ j, c j * z j = 0 then (1 : ℤ) else 0)
        (mem_univ 0)).symm
      have hcard_eq : (∑ c : Fin k → ZMod (p ^ e), if ∑ j, c j * z j = 0 then (1 : ℤ) else 0) =
          (#{c : Fin k → ZMod (p ^ e) | ∑ j, c j * z j = 0} : ℤ) := by simp [Finset.sum_boole]
      simp only [Pi.zero_apply, zero_mul, sum_const_zero, ↓reduceIte] at hfull; linarith
    have hB : (∑ c ∈ (univ : Finset (Fin k → ZMod (p ^ e))).erase 0,
        if (∀ j, (p : ZMod (p ^ e)) ∣ c j) ∧ ∑ j, c j * z j = 0 then (1 : ℤ) else 0) =
        (#{c : Fin k → ZMod (p ^ e) |
          (∀ j, (p : ZMod (p ^ e)) ∣ c j) ∧ ∑ j, c j * z j = 0} : ℤ) - 1 := by
      have hfull := (Finset.add_sum_erase univ
        (fun c : Fin k → ZMod (p ^ e) =>
          if (∀ j, (p : ZMod (p ^ e)) ∣ c j) ∧ ∑ j, c j * z j = 0 then (1 : ℤ) else 0)
        (mem_univ 0)).symm
      have hcard_eq : (∑ c : Fin k → ZMod (p ^ e),
          if (∀ j, (p : ZMod (p ^ e)) ∣ c j) ∧ ∑ j, c j * z j = 0 then (1 : ℤ) else 0) =
          (#{c : Fin k → ZMod (p ^ e) |
            (∀ j, (p : ZMod (p ^ e)) ∣ c j) ∧ ∑ j, c j * z j = 0} : ℤ) := by
        simp [Finset.sum_boole]
      simp only [Pi.zero_apply, dvd_zero, implies_true, zero_mul, sum_const_zero, and_self,
        ↓reduceIte] at hfull; linarith
    rw [hA, hB, card_dot_eq_zero_prime_pow hp he hk1 z]
    have hcast_sub : ((p ^ (k - 1) - 1 : ℕ) : ℤ) = (p ^ (k - 1) : ℤ) - 1 :=
      Nat.cast_sub (Nat.one_le_pow _ _ hp.pos)
    split_ifs with hz
    · have hB0 : #{c : Fin k → ZMod (p ^ e) |
          (∀ j, (p : ZMod (p ^ e)) ∣ c j) ∧ ∑ j, c j * z j = 0} = p ^ ((e - 1) * k) := by
        subst hz
        simp only [Pi.zero_apply, mul_zero, sum_const_zero, and_true]
        have hbij : #{c : Fin k → ZMod (p ^ e) | ∀ j, (p : ZMod (p ^ e)) ∣ c j} =
            Fintype.card (Fin k → Fin (p ^ (e - 1))) := by
          refine Finset.card_bij
            (fun c _ j => ⟨(c j).val / p, Nat.div_lt_of_lt_mul (by
              rw [← pow_succ', Nat.sub_add_cancel he]; exact ZMod.val_lt (c j))⟩)
            (fun _ _ => mem_univ _)
            (fun c₁ hc₁ c₂ hc₂ heq => by
              funext j
              have h1 := (dvd_zmod_pow_iff he (c₁ j)).1 ((mem_filter.1 hc₁).2 j)
              have h2 := (dvd_zmod_pow_iff he (c₂ j)).1 ((mem_filter.1 hc₂).2 j)
              have hq : (c₁ j).val / p = (c₂ j).val / p := congrArg (fun f => (f j).val) heq
              exact ZMod.val_injective _ (by
                rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, hq]))
            (fun c' _ => ⟨fun j => ((p * (c' j).val : ℕ) : ZMod (p ^ e)),
              mem_filter.2 ⟨mem_univ _, fun j => ⟨((c' j).val : ZMod (p ^ e)), by
                dsimp only; rw [Nat.cast_mul]⟩⟩,
              by
                funext j; ext
                have hlt : p * (c' j).val < p ^ e := by
                  calc p * (c' j).val < p * p ^ (e - 1) :=
                        Nat.mul_lt_mul_of_pos_left (c' j).isLt hp.pos
                    _ = p ^ e := by rw [← pow_succ', Nat.sub_add_cancel he]
                dsimp only
                rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel_left _ hp.pos]⟩)
        rw [hbij, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
      rw [hB0, hcast_sub]
      have hexp1 : e * k = (e * k - 1) + 1 := by
        have : 1 ≤ e * k := Nat.mul_pos he hk1; omega
      have hexp2 : (k - 1) + (e - 1) * k = e * k - 1 := by
        have h1 : (e - 1) * k + k = e * k := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel he]
        omega
      push_cast
      have hp_sub : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := Nat.cast_sub hp.one_lt.le
      rw [hp_sub, mul_one]
      have heq1 : (p : ℤ) ^ (e * k) = (p : ℤ) * (p : ℤ) ^ (e * k - 1) := by
        conv_lhs => rw [hexp1, pow_succ']
      have heq2 : (p : ℤ) ^ (k - 1) * (p : ℤ) ^ ((e - 1) * k) = (p : ℤ) ^ (e * k - 1) := by
        rw [← pow_add, hexp2]
      linarith
    · rw [hcast_sub]; push_cast; ring
  have hp1_ne : ((p - 1 : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.sub_pos_of_lt hp.one_lt).ne'
  have hsum_eq : ∑ c, coeff0 c * (if ∑ j, c j * z j = 0 then (1 : ℤ) else 0) =
      ((p ^ (e * k - 1) : ℕ) : ℤ) * (if z = 0 then 1 else 0) := by
    apply mul_left_cancel₀ hp1_ne
    simpa [mul_assoc] using hkey
  rw [hsum_eq]
  have hexp : e * k = (e * k - 1) + 1 := by
    have : 1 ≤ e * k := Nat.mul_pos he hk1; omega
  push_cast
  rw [← mul_assoc, ← pow_succ', ← hexp]

/-- Composite linearization over `ℤ`: for every `b ≥ 1` and `k : ℕ`, there exist integer
coefficients `coeff : (Fin k → ZMod b) → ℤ` and an exponent `E` (with `b ^ k` dividing `b ^ E`,
in fact `E = k`!) such that for every `z : Fin k → ZMod b`:
`∑ c, coeff c * 1[c · z = 0] = b ^ k * 1[z = 0]`. -/
theorem exists_linearization_int {b : ℕ} [NeZero b] (k : ℕ) :
    ∃ coeff : (Fin k → ZMod b) → ℤ,
      ∀ z : Fin k → ZMod b,
        ∑ c, coeff c * (if ∑ j, c j * z j = 0 then (1 : ℤ) else 0) =
          (b ^ k : ℤ) * (if z = 0 then 1 else 0) := by
  classical
  -- Strong induction on `b` via prime-power factorization `b = p ^ e * b'`, `Coprime (p ^ e) b'`.
  revert ‹NeZero b›
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro _
    have hb : 1 ≤ b := NeZero.pos b
    by_cases hb1 : b = 1
    · subst hb1
      refine ⟨fun _ => 1, fun z => ?_⟩
      have hz : z = 0 := funext fun j => Subsingleton.elim _ _
      simp [hz]
    have hb_gt : 1 < b := by omega
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hb1
    set e := b.factorization p
    have he : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpdvd
    have hpe_dvd : p ^ e ∣ b := Nat.ordProj_dvd b p
    set b' := b / p ^ e
    have hb_eq : p ^ e * b' = b := Nat.mul_div_cancel' hpe_dvd
    have hb'_pos : 1 ≤ b' := Nat.div_pos (Nat.le_of_dvd (by omega) hpe_dvd) (pow_pos hp.pos e)
    have hcop : Nat.Coprime (p ^ e) b' := by
      have := Nat.coprime_ordCompl hp (show b ≠ 0 by omega)
      simpa [b', e] using this.pow_left e
    have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
    obtain ⟨coeff₁, hcoeff₁⟩ := exists_prime_pow_linearization_int (p := p) (e := e) (k := k) hp he
    by_cases hb'1 : b' = 1
    · have hbe : p ^ e = b := by rw [← hb_eq, hb'1, mul_one]
      let eR : ZMod b ≃+* ZMod (p ^ e) := ZMod.ringEquivCongr hbe.symm
      let eV : (Fin k → ZMod b) ≃ (Fin k → ZMod (p ^ e)) :=
        Equiv.piCongrRight fun _ => eR.toEquiv
      refine ⟨fun c => coeff₁ (eV c), fun z => ?_⟩
      have hdot : ∀ c : Fin k → ZMod b,
          (∑ j, c j * z j = 0) ↔ (∑ j, eV c j * eV z j = 0) := by
        intro c; rw [← eR.map_eq_zero_iff, map_sum]
        simp [eV, map_mul]
      have hzero : (z = 0) ↔ (eV z = 0) := by
        constructor
        · intro hz; subst hz; funext j; simp [eV]
        · intro hz; funext j; apply eR.injective; simpa [eV] using congrFun hz j
      have hsum : ∑ c : Fin k → ZMod b, coeff₁ (eV c) *
            (if ∑ j, c j * z j = 0 then (1 : ℤ) else 0) =
          ∑ c' : Fin k → ZMod (p ^ e), coeff₁ c' *
            (if ∑ j, c' j * eV z j = 0 then (1 : ℤ) else 0) := by
        rw [← Equiv.sum_comp eV.symm]
        refine Finset.sum_congr rfl fun c' _ => ?_
        have hd := hdot (eV.symm c')
        simp only [Equiv.apply_symm_apply] at hd
        simp [hd]
      rw [hsum, hcoeff₁]
      have hpow : (p : ℤ) ^ (e * k) = (b : ℤ) ^ k := by
        rw [← hbe, pow_mul, Nat.cast_pow]
      rw [hpow]
      by_cases hz : z = 0
      · have hez : eV z = 0 := hzero.1 hz
        rw [hez, hz]; simp
      · have hez : eV z ≠ 0 := fun h => hz (hzero.2 h)
        simp only [hez, hz, ↓reduceIte]
    have hb'_lt : b' < b := by
      have h1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
      calc b' = 1 * b' := (one_mul b').symm
        _ < p ^ e * b' := Nat.mul_lt_mul_of_pos_right h1 hb'_pos
        _ = b := hb_eq
    have : NeZero b' := ⟨by omega⟩
    obtain ⟨coeff₂, hcoeff₂⟩ := ih b' hb'_lt
    let crt : ZMod b ≃+* ZMod (p ^ e) × ZMod b' :=
      (ZMod.ringEquivCongr hb_eq.symm).trans (ZMod.chineseRemainder hcop)
    let splitVec : (Fin k → ZMod b) ≃ (Fin k → ZMod (p ^ e)) × (Fin k → ZMod b') :=
      { toFun := fun v => (fun j => (crt (v j)).1, fun j => (crt (v j)).2)
        invFun := fun p j => crt.symm (p.1 j, p.2 j)
        left_inv := fun v => funext fun j => by simp
        right_inv := fun p => Prod.ext (funext fun j => by simp) (funext fun j => by simp) }
    refine ⟨fun c => coeff₁ (splitVec c).1 * coeff₂ (splitVec c).2, fun z => ?_⟩
    have hdot : ∀ c : Fin k → ZMod b,
        (∑ j, c j * z j = 0) ↔
        (∑ j, (splitVec c).1 j * (splitVec z).1 j = 0) ∧
          (∑ j, (splitVec c).2 j * (splitVec z).2 j = 0) := by
      intro c
      rw [← crt.map_eq_zero_iff, map_sum]
      simp only [map_mul, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.fst_mul, Prod.snd_mul,
        Prod.fst_zero, Prod.snd_zero, splitVec, Equiv.coe_fn_mk]
    have hzero : (z = 0) ↔ ((splitVec z).1 = 0 ∧ (splitVec z).2 = 0) := by
      constructor
      · intro hz; subst hz; exact ⟨funext fun _ => by simp [splitVec],
          funext fun _ => by simp [splitVec]⟩
      · rintro ⟨h1, h2⟩
        funext j; apply crt.injective
        exact Prod.ext (by simpa [splitVec] using congrFun h1 j)
          (by simpa [splitVec] using congrFun h2 j)
    have hsum_eq : ∑ c : Fin k → ZMod b, coeff₁ (splitVec c).1 * coeff₂ (splitVec c).2 *
        (if ∑ j, c j * z j = 0 then (1 : ℤ) else 0) =
        (∑ c₁ : Fin k → ZMod (p ^ e), coeff₁ c₁ *
          (if ∑ j, c₁ j * (splitVec z).1 j = 0 then (1 : ℤ) else 0)) *
        (∑ c₂ : Fin k → ZMod b', coeff₂ c₂ *
          (if ∑ j, c₂ j * (splitVec z).2 j = 0 then (1 : ℤ) else 0)) := by
      rw [Finset.sum_mul_sum, ← Equiv.sum_comp splitVec.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
      have h12 := hdot (splitVec.symm (c₁, c₂))
      simp only [Equiv.apply_symm_apply] at h12
      by_cases ha : ∑ j, c₁ j * (splitVec z).1 j = 0 <;>
        by_cases hb' : ∑ j, c₂ j * (splitVec z).2 j = 0 <;>
        simp [h12, ha, hb']
    dsimp only
    rw [hsum_eq, hcoeff₁, hcoeff₂]
    have hmul_pow : (b ^ k : ℤ) = ((p ^ e) ^ k : ℤ) * (b' ^ k : ℤ) := by
      rw [← hb_eq]; push_cast; ring
    rw [hmul_pow, pow_mul]
    by_cases h1 : (splitVec z).1 = 0 <;> by_cases h2 : (splitVec z).2 = 0 <;>
      simp [h1, h2, hzero]

/-- **Proposition 10 (algebraic form, divisibility semantics)**: For fixed `a, b ≥ 2` with
`gcd(a, b) = 1` and any `k : ℕ`, there exist weights `w : (Fin k → Fin b) → Fin a` and a constant
shift `w₀ : Fin a` such that for every `z : Fin k → ℕ`, the weighted sum
`w₀ + ∑ c, w c * 1[b ∣ ∑ j, c j * z j]` is congruent modulo `a` to `1[∀ j, b ∣ z j]` (in
particular, always `0` or `1` modulo `a`). -/
theorem proposition10_linearization_dvd {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hcop : Nat.Coprime a b) (k : ℕ) :
    ∃ (w₀ : Fin a) (w : (Fin k → Fin b) → Fin a),
      ∀ z : Fin k → ℕ,
        ((w₀.val + ∑ c : Fin k → Fin b,
          (w c).val * (if (∑ j, (c j).val * z j) % b = 0 then 1 else 0)) : ℕ) % a =
          if ∀ j, z j % b = 0 then 1 else 0 := by
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  obtain ⟨coeff, hcoeff⟩ := exists_linearization_int (b := b) k
  have hcop_pow : Nat.Coprime (b ^ k) a := hcop.symm.pow_left k
  let invBk : ZMod a := ((ZMod.unitOfCoprime (b ^ k) hcop_pow)⁻¹ : (ZMod a)ˣ)
  have hinv : invBk * ((b ^ k : ℕ) : ZMod a) = 1 := by
    change ((ZMod.unitOfCoprime (b ^ k) hcop_pow)⁻¹ : (ZMod a)ˣ) *
      ((ZMod.unitOfCoprime (b ^ k) hcop_pow : (ZMod a)ˣ) : ZMod a) = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  let finEquivZMod : Fin b ≃ ZMod b :=
    { toFun := fun i => (i.val : ZMod b)
      invFun := fun x => ⟨x.val, x.val_lt⟩
      left_inv := fun i => by ext; exact ZMod.val_natCast_of_lt i.isLt
      right_inv := fun x => ZMod.natCast_zmod_val x }
  let finToZMod : (Fin k → Fin b) ≃ (Fin k → ZMod b) :=
    Equiv.piCongrRight fun _ => finEquivZMod
  let w : (Fin k → Fin b) → Fin a :=
    fun c => ⟨(invBk * (coeff (finToZMod c) : ZMod a)).val, ZMod.val_lt _⟩
  refine ⟨⟨0, by omega⟩, w, fun z => ?_⟩
  let z' : Fin k → ZMod b := fun j => (z j : ZMod b)
  have hz_iff : (z' = 0) ↔ ∀ j, z j % b = 0 := by
    simp only [funext_iff, Pi.zero_apply, z', ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  have hdot_iff : ∀ c : Fin k → Fin b,
      ((∑ j, (c j).val * z j) % b = 0) ↔ (∑ j, finToZMod c j * z' j = 0) := by
    intro c
    rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff (∑ j, (c j).val * z j) b,
      Nat.cast_sum]
    refine iff_of_eq (congrArg (· = 0) (Finset.sum_congr rfl fun j _ => ?_))
    rw [Nat.cast_mul]; rfl
  have hcast : ((0 + ∑ c : Fin k → Fin b,
      (w c).val * (if (∑ j, (c j).val * z j) % b = 0 then 1 else 0) : ℕ) : ZMod a) =
      ((if ∀ j, z j % b = 0 then 1 else 0 : ℕ) : ZMod a) := by
    rw [zero_add, Nat.cast_sum]
    have hstep : ∑ c : Fin k → Fin b,
        (((w c).val * (if (∑ j, (c j).val * z j) % b = 0 then 1 else 0) : ℕ) : ZMod a) =
        invBk * (((∑ c : Fin k → ZMod b,
          coeff c * (if ∑ j, c j * z' j = 0 then (1 : ℤ) else 0)) : ℤ) : ZMod a) := by
      rw [Int.cast_sum, Finset.mul_sum, ← Equiv.sum_comp finToZMod]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [w, Nat.cast_mul, ZMod.natCast_zmod_val, Int.cast_mul, hdot_iff c]
      by_cases h : ∑ j, finToZMod c j * z' j = 0 <;> simp [h]
    rw [hstep, hcoeff z']
    rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← Nat.cast_pow, ← mul_assoc, hinv, one_mul]
    split_ifs with h1 h2 h2
    · simp
    · exact (h2 (hz_iff.1 h1)).elim
    · exact (h1 (hz_iff.2 h2)).elim
    · simp
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (by split_ifs <;> omega)] at hval
  exact hval

/-- **Proposition 10 (general Boolean combination / non-divisibility semantics)**: For fixed
`a, b ≥ 2` with `gcd(a, b) = 1` and any Boolean target `target : Fin k → Bool`, there exist
`w₀ : Fin a` and `w : (Fin k → Fin b) → Fin a` such that for all `z : Fin k → ℕ`, the linear sum
`w₀ + ∑ c, w c * 1[b ∤ ∑ j, c j * z j]` is congruent modulo `a` to
`1[∀ j, decide (z j % b ≠ 0) = target j]`. In particular, setting `target = fun _ => true` gives
the AND of `k` `modGate b` gates. -/
theorem proposition10_linearization_not_dvd {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hcop : Nat.Coprime a b) (k : ℕ) (target : Fin k → Bool) :
    ∃ (w₀ : Fin a) (w : (Fin k → Fin b) → Fin a),
      ∀ z : Fin k → ℕ,
        ((w₀.val + ∑ c : Fin k → Fin b,
          (w c).val * (if (∑ j, (c j).val * z j) % b ≠ 0 then 1 else 0)) : ℕ) % a =
          if ∀ j, decide (z j % b ≠ 0) = target j then 1 else 0 := by
  classical
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  have hsub : ∀ S : Finset (Fin k),
      ∃ (u₀ : ZMod a) (u : (Fin k → Fin b) → ZMod a),
        ∀ z : Fin k → ℕ,
          u₀ + ∑ c : Fin k → Fin b,
            u c * (if (∑ j, (c j).val * z j) % b = 0 then (1 : ZMod a) else 0) =
            if ∀ j ∈ S, z j % b = 0 then 1 else 0 := by
    intro S
    let eS : Fin #S ≃ {j : Fin k // j ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    obtain ⟨w₀S, wS, hwS⟩ := proposition10_linearization_dvd ha hb hcop #S
    let liftC : (Fin #S → Fin b) → (Fin k → Fin b) := fun c j =>
      if h : j ∈ S then c (eS.symm ⟨j, h⟩) else ⟨0, by omega⟩
    let u : (Fin k → Fin b) → ZMod a := fun c =>
      ∑ cS : Fin #S → Fin b with liftC cS = c, ((wS cS).val : ZMod a)
    refine ⟨(w₀S.val : ZMod a), u, fun z => ?_⟩
    have hsum_u : ∑ c : Fin k → Fin b,
        u c * (if (∑ j, (c j).val * z j) % b = 0 then (1 : ZMod a) else 0) =
        ∑ cS : Fin #S → Fin b,
          ((wS cS).val : ZMod a) *
            (if (∑ i : Fin #S, (cS i).val * z (eS i).1) % b = 0 then 1 else 0) := by
      simp only [u, Finset.sum_filter, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun cS _ => ?_
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
      congr 2
      have hdot : ∑ j : Fin k, (liftC cS j).val * z j =
          ∑ i : Fin #S, (cS i).val * z (eS i).1 := by
        rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by simp [liftC, hj])]
        rw [← Finset.sum_attach S]
        change ∑ x : {j : Fin k // j ∈ S}, (liftC cS x.1).val * z x.1 = _
        rw [← Equiv.sum_comp eS]
        refine Finset.sum_congr rfl fun i _ => by simp [liftC, (eS i).2]
      rw [hdot]
    rw [hsum_u]
    have hspec := hwS (fun i => z (eS i).1)
    have hmod_cast : ((w₀S.val : ZMod a) + ∑ cS : Fin #S → Fin b,
        ((wS cS).val : ZMod a) *
          (if (∑ i : Fin #S, (cS i).val * z (eS i).1) % b = 0 then 1 else 0)) =
        (((w₀S.val + ∑ cS : Fin #S → Fin b,
          (wS cS).val *
            (if (∑ i : Fin #S, (cS i).val * z (eS i).1) % b = 0 then 1 else 0)) : ℕ) :
          ZMod a) := by
      push_cast; rfl
    rw [hmod_cast, ← ZMod.natCast_mod, hspec]
    have hiff : (∀ i : Fin #S, z (eS i).1 % b = 0) ↔ (∀ j ∈ S, z j % b = 0) := by
      constructor
      · intro h j hj; simpa using h (eS.symm ⟨j, hj⟩)
      · intro h i; exact h (eS i).1 (eS i).2
    split_ifs with h1 h2 h2
    · simp
    · exact (h2 (hiff.1 h1)).elim
    · exact (h1 (hiff.2 h2)).elim
    · simp
  choose u₀ u hu using hsub
  let A : Finset (Fin k) := univ.filter fun j => target j = false
  let B : Finset (Fin k) := univ.filter fun j => target j = true
  have hAB_univ : A ∪ B = univ := by
    ext j; simp only [A, B, mem_union, mem_filter, mem_univ, true_and, iff_true]
    cases target j <;> simp
  let v₀ : ZMod a := ∑ T ∈ B.powerset, ((-1 : ZMod a) ^ #T) * u₀ (A ∪ T)
  let v : (Fin k → Fin b) → ZMod a := fun c =>
    ∑ T ∈ B.powerset, ((-1 : ZMod a) ^ #T) * u (A ∪ T) c
  have hv_eval : ∀ z : Fin k → ℕ,
      v₀ + ∑ c : Fin k → Fin b,
        v c * (if (∑ j, (c j).val * z j) % b = 0 then (1 : ZMod a) else 0) =
        if ∀ j, decide (z j % b ≠ 0) = target j then 1 else 0 := by
    intro z
    have h1 : v₀ + ∑ c : Fin k → Fin b,
        v c * (if (∑ j, (c j).val * z j) % b = 0 then (1 : ZMod a) else 0) =
        ∑ T ∈ B.powerset, ((-1 : ZMod a) ^ #T) *
          (if ∀ j ∈ A ∪ T, z j % b = 0 then (1 : ZMod a) else 0) := by
      simp only [v₀, v, Finset.sum_mul]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [← hu (A ∪ T) z, mul_add, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun c _ => by ring
    rw [h1]
    by_cases hA : ∀ j ∈ A, z j % b = 0
    · have hprod : ∑ T ∈ B.powerset, ((-1 : ZMod a) ^ #T) *
          (if ∀ j ∈ A ∪ T, z j % b = 0 then (1 : ZMod a) else 0) =
          ∏ j ∈ B, (1 - (if z j % b = 0 then (1 : ZMod a) else 0)) := by
        rw [Finset.prod_sub]
        refine Finset.sum_congr rfl fun T _ => ?_
        have hprod_ind : ∏ j ∈ T, (if z j % b = 0 then (1 : ZMod a) else 0) =
            if ∀ j ∈ T, z j % b = 0 then (1 : ZMod a) else 0 := by
          split_ifs with h
          · exact Finset.prod_eq_one fun j hj => by simp [h j hj]
          · push Not at h; obtain ⟨j, hj, hne⟩ := h
            exact Finset.prod_eq_zero hj (by simp [hne])
        have hiff_AT : (∀ j ∈ A ∪ T, z j % b = 0) ↔ (∀ j ∈ T, z j % b = 0) :=
          ⟨fun h j hj => h j (mem_union_right _ hj),
            fun h j hj => (mem_union.1 hj).elim (hA j) (h j)⟩
        rw [Finset.prod_const_one, mul_one, hprod_ind]
        congr 1; split_ifs with h1 h2 h2
        · rfl
        · exact (h2 (hiff_AT.1 h1)).elim
        · exact (h1 (hiff_AT.2 h2)).elim
        · rfl
      rw [hprod]
      by_cases hB : ∀ j ∈ B, z j % b ≠ 0
      · have hall : ∀ j, decide (z j % b ≠ 0) = target j := by
          intro j
          rcases mem_union.1 (hAB_univ.symm ▸ mem_univ j) with hjA | hjB
          · rw [(mem_filter.1 hjA).2]; simp [hA j hjA]
          · rw [(mem_filter.1 hjB).2]; simp [hB j hjB]
        trans (1 : ZMod a)
        · exact Finset.prod_eq_one fun j hj => by simp [hB j hj]
        · symm; split_ifs; rfl
      · have hnot : ¬ ∀ j, decide (z j % b ≠ 0) = target j := by
          intro hall; apply hB; intro j hjB
          have := hall j; rw [(mem_filter.1 hjB).2] at this; simpa using this
        trans (0 : ZMod a)
        · push Not at hB; obtain ⟨j, hjB, hj0⟩ := hB
          exact Finset.prod_eq_zero hjB (by simp [hj0])
        · symm; split_ifs; rfl
    · have hnot : ¬ ∀ j, decide (z j % b ≠ 0) = target j := by
        intro hall; apply hA; intro j hjA
        have := hall j; rw [(mem_filter.1 hjA).2] at this; simpa using this
      trans (0 : ZMod a)
      · refine Finset.sum_eq_zero fun T _ => ?_
        have hneAT : ¬ ∀ j ∈ A ∪ T, z j % b = 0 :=
          fun h' => hA fun j hj => h' j (mem_union_left _ hj)
        split_ifs; ring
      · symm; split_ifs; rfl
  let w₀Z : ZMod a := v₀ + ∑ c : Fin k → Fin b, v c
  let wZ : (Fin k → Fin b) → ZMod a := fun c => -v c
  refine ⟨⟨w₀Z.val, ZMod.val_lt _⟩, fun c => ⟨(wZ c).val, ZMod.val_lt _⟩, fun z => ?_⟩
  have hcast : ((w₀Z.val + ∑ c : Fin k → Fin b,
      (wZ c).val * (if (∑ j, (c j).val * z j) % b ≠ 0 then 1 else 0) : ℕ) : ZMod a) =
      ((if ∀ j, decide (z j % b ≠ 0) = target j then 1 else 0 : ℕ) : ZMod a) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_sum]
    have hstep : w₀Z + ∑ c : Fin k → Fin b,
        (((wZ c).val * (if (∑ j, (c j).val * z j) % b ≠ 0 then 1 else 0) : ℕ) : ZMod a) =
        v₀ + ∑ c : Fin k → Fin b,
          v c * (if (∑ j, (c j).val * z j) % b = 0 then (1 : ZMod a) else 0) := by
      simp only [w₀Z, wZ, add_assoc]
      congr 1; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
      by_cases h : (∑ j, (c j).val * z j) % b = 0 <;> simp [h]
    rw [hstep, hv_eval z]
    split_ifs <;> simp
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (by split_ifs <;> omega)] at hval
  exact hval

/-- Helper building the bottom layer of `b ^ k` `MOD_b` gates for Proposition 10. -/
private noncomputable def prop10BuildBot {b k n : ℕ} (arity : Fin k → ℕ)
    (inputs : (j : Fin k) → Fin (arity j) → Fin n) (shifts : Fin k → ℕ)
    (eC : Fin (b ^ k) ≃ (Fin k → Fin b)) :
    (m : ℕ) → (hm : m ≤ b ^ k) → Program modSignature n m
  | 0, _ => .empty
  | m + 1, hm =>
    let c := eC ⟨m, hm⟩
    let totalArity := ∑ j : Fin k, (c j).val * arity j
    let totalShift := ∑ j : Fin k, (c j).val * shifts j
    let idxEquiv : Fin totalArity ≃ Σ j : Fin k, Fin (c j).val × Fin (arity j) :=
      (Fintype.equivFinOfCardEq (by
        simp [totalArity, Fintype.card_sigma, Fintype.card_prod])).symm
    Program.gate (prop10BuildBot arity inputs shifts eC m (Nat.le_of_succ_le hm))
      ⟨⟨b, totalArity, totalShift⟩,
        fun pos => .input (inputs (idxEquiv pos).1 (idxEquiv pos).2.2)⟩

/-- **Proposition 10 (circuit form)**: Every AND of `k` `MOD_b` gates (each taking arbitrary
fan-in `t_j` inputs) can be represented by a depth-2 `MOD_a ∘ MOD_b` circuit of at most `b ^ k + 1`
gates whose output gate has modulus `a`, all bottom gates have modulus `b`, and whose output gate's
input sum is always `0` or `1` modulo `a` (specifically `1` iff all `k` `MOD_b` gates output
`true`). -/
theorem proposition10_and_of_mod_circuit {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hcop : Nat.Coprime a b) (k : ℕ) (n : ℕ) (arity : Fin k → ℕ)
    (inputs : (j : Fin k) → Fin (arity j) → Fin n) (shifts : Fin k → ℕ) :
    ∃ (C : Circuit modSignature n 1) (hsz : C.size = b ^ k + 1),
      C.depth ≤ 2 ∧
      (∀ g : Fin C.size,
        if g.val < b ^ k then (C.program.lines g).op.modulus = b
        else (C.program.lines g).op.modulus = a) ∧
      (∀ x : Fin n → Bool,
        C.eval modInterpretation x 0 =
          decide (∀ j : Fin k,
            modZeroInterpretation ⟨b, arity j, shifts j⟩ (fun i => x (inputs j i)) = true)) ∧
      (∀ x : Fin n → Bool,
        let outLine := C.program.lines ⟨b ^ k, hsz ▸ Nat.lt_succ_self _⟩
        let outSum :=
          BitString.weight (fun i => C.program.trace modInterpretation x (outLine.wires i))
            + outLine.op.constOnes
        outSum % a = if ∀ j : Fin k,
            modZeroInterpretation ⟨b, arity j, shifts j⟩ (fun i => x (inputs j i)) = true
          then 1 else 0) := by
  obtain ⟨w₀, w, hw⟩ := proposition10_linearization_not_dvd ha hb hcop k (fun _ => false)
  let eC : Fin (b ^ k) ≃ (Fin k → Fin b) := (Fintype.equivFinOfCardEq (by simp)).symm
  let buildBot := prop10BuildBot arity inputs shifts eC
  have hbot_line : ∀ (m : ℕ) (hm : m ≤ b ^ k) (g : Fin m),
      ((buildBot m hm).lines g).op.modulus = b := by
    intro m hm
    induction m with
    | zero => intro g; exact g.elim0
    | succ m ih =>
      intro g
      refine Fin.lastCases (by simp [buildBot, prop10BuildBot]) (fun g' => ?_) g
      simpa [buildBot, prop10BuildBot] using ih (Nat.le_of_succ_le hm) g'
  have hbot_depth : ∀ (m : ℕ) (hm : m ≤ b ^ k), (buildBot m hm).depth ≤ 1 := by
    intro m hm
    induction m with
    | zero => simp [buildBot, prop10BuildBot]
    | succ m ih =>
      simp only [buildBot, prop10BuildBot, Program.depth_gate, max_le_iff]
      refine ⟨ih (Nat.le_of_succ_le hm), (Line.depth_le_add_one_iff _ _).2 fun _ => by simp⟩
  have hbot_eval : ∀ (m : ℕ) (hm : m ≤ b ^ k) (x : Fin n → Bool) (g : Fin m),
      (buildBot m hm).eval modInterpretation x g =
        decide ((∑ j : Fin k, (eC ⟨g.val, lt_of_lt_of_le g.isLt hm⟩ j).val *
          (BitString.weight (fun i => x (inputs j i)) + shifts j)) % b ≠ 0) := by
    intro m hm x
    induction m with
    | zero => intro g; exact g.elim0
    | succ m ih =>
      intro g
      refine Fin.lastCases ?_ (fun g' => ?_) g
      · simp only [buildBot, prop10BuildBot, Program.eval_gate_last]
        let eqv : (Σ j : Fin k, Fin (eC ⟨m, hm⟩ j).val × Fin (arity j)) ≃
            Fin (∑ j : Fin k, (eC ⟨m, hm⟩ j).val * arity j) :=
          Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_prod])
        change decide ((BitString.weight (fun pos => x (inputs (eqv.symm pos).1 (eqv.symm pos).2.2))
          + ∑ j : Fin k, (eC ⟨m, hm⟩ j).val * shifts j) % b ≠ 0) = _
        have hwt : BitString.weight (fun pos => x (inputs (eqv.symm pos).1 (eqv.symm pos).2.2)) =
            ∑ j : Fin k, (eC ⟨m, hm⟩ j).val * BitString.weight (fun i => x (inputs j i)) := by
          rw [BitString.weight_eq_sum_toNat]
          rw [Equiv.sum_comp eqv.symm
            (fun p : Σ j : Fin k, Fin (eC ⟨m, hm⟩ j).val × Fin (arity j) =>
              (x (inputs p.1 p.2.2)).toNat), Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Fintype.sum_prod_type]
          dsimp only
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, BitString.weight_eq_sum_toNat]
        rw [hwt, ← Finset.sum_add_distrib]
        congr 3; refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Fin.val_last]; ring
      · simp only [buildBot, prop10BuildBot, Program.eval_gate_castSucc]
        exact ih (Nat.le_of_succ_le hm) g'
  let topArity := ∑ idx : Fin (b ^ k), (w (eC idx)).val
  let topEquiv : Fin topArity ≃ Σ idx : Fin (b ^ k), Fin (w (eC idx)).val :=
    (Fintype.equivFinOfCardEq (by simp [topArity, Fintype.card_sigma])).symm
  let topLine : Line modSignature n (b ^ k) :=
    ⟨⟨a, topArity, w₀.val⟩, fun pos => .gate (topEquiv pos).1⟩
  let fullProg : Program modSignature n (b ^ k + 1) :=
    Program.gate (buildBot (b ^ k) le_rfl) topLine
  have hsum_all : ∀ x : Fin n → Bool,
      BitString.weight (fun i =>
        fullProg.trace modInterpretation x ((fullProg.lines ⟨b ^ k, Nat.lt_succ_self _⟩).wires i))
      + (fullProg.lines ⟨b ^ k, Nat.lt_succ_self _⟩).op.constOnes =
      w₀.val + ∑ c : Fin k → Fin b,
        (w c).val * (if (∑ j, (c j).val *
          (BitString.weight (fun i => x (inputs j i)) + shifts j)) % b ≠ 0 then 1 else 0) := by
    intro x
    have hline : fullProg.lines (Fin.last (b ^ k)) = topLine.mapWires Wire.castSucc :=
      Program.lines_gate_last (buildBot (b ^ k) le_rfl) topLine
    change BitString.weight (fun i =>
        fullProg.trace modInterpretation x ((fullProg.lines (Fin.last (b ^ k))).wires i)) +
      (fullProg.lines (Fin.last (b ^ k))).op.constOnes = _
    rw [hline]
    change BitString.weight (fun pos : Fin topArity =>
        fullProg.trace modInterpretation x (Wire.gate (topEquiv pos).1.castSucc)) + w₀.val = _
    rw [add_comm, BitString.weight_eq_sum_toNat]
    congr 1
    rw [Equiv.sum_comp topEquiv (fun p : Σ idx : Fin (b ^ k), Fin (w (eC idx)).val =>
      (fullProg.trace modInterpretation x (Wire.gate p.1.castSucc)).toNat)]
    rw [Fintype.sum_sigma, ← Equiv.sum_comp eC.symm]
    refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    simp only [Equiv.apply_symm_apply]
    congr 1
    have htr : fullProg.trace modInterpretation x (Wire.gate (eC.symm c).castSucc) =
        (buildBot (b ^ k) le_rfl).eval modInterpretation x (eC.symm c) :=
      Program.trace_gate_castSucc (buildBot (b ^ k) le_rfl) topLine modInterpretation x
        (Wire.gate (eC.symm c))
    rw [htr, hbot_eval (b ^ k) le_rfl x (eC.symm c)]
    simp only [Fin.eta, Equiv.apply_symm_apply]
    by_cases h : (∑ j, (c j).val *
        (BitString.weight (fun i => x (inputs j i)) + shifts j)) % b ≠ 0 <;> simp [h]
  have hiff_all : ∀ x : Fin n → Bool,
      (∀ j : Fin k,
        decide ((BitString.weight (fun i => x (inputs j i)) + shifts j) % b ≠ 0) = false) ↔
      (∀ j : Fin k, modZeroInterpretation ⟨b, arity j, shifts j⟩
        (fun i => x (inputs j i)) = true) := fun _ => by simp [modZeroInterpretation]
  refine ⟨⟨fullProg, fun _ => .gate (Fin.last (b ^ k))⟩, rfl, ?_, ?_, ?_, ?_⟩
  · refine (Circuit.depth_le_program_depth _).trans ?_
    rw [Program.depth_gate, max_le_iff]
    refine ⟨(hbot_depth (b ^ k) le_rfl).trans (by omega), (Line.depth_le_add_one_iff _ _).2 ?_⟩
    intro pos
    exact (Program.wireDepths_le_depth _ _).trans (hbot_depth (b ^ k) le_rfl)
  · intro g
    refine Fin.lastCases (by simp [fullProg, topLine]) (fun g' => ?_) g
    simp only [Fin.val_castSucc, g'.isLt, ↓reduceIte]
    simpa [fullProg] using hbot_line (b ^ k) le_rfl g'
  · intro x
    have hmod := hw (fun j => BitString.weight (fun i => x (inputs j i)) + shifts j)
    have hev : Circuit.eval ⟨fullProg, fun (_ : Fin 1) => .gate (Fin.last (b ^ k))⟩
        modInterpretation x 0 =
        decide ((BitString.weight (fun i =>
          fullProg.trace modInterpretation x ((fullProg.lines ⟨b ^ k, Nat.lt_succ_self _⟩).wires i))
          + (fullProg.lines ⟨b ^ k, Nat.lt_succ_self _⟩).op.constOnes) % a ≠ 0) := by
      have hlast : (⟨b ^ k, Nat.lt_succ_self _⟩ : Fin (b ^ k + 1)) = Fin.last (b ^ k) := rfl
      rw [hlast]
      dsimp only [fullProg]
      rw [Program.lines_gate_last]
      simp only [circuit_eval_apply, Program.trace_gateWire, Program.gateFunction,
        Program.eval_gate_last, Line.mapWires, modInterpretation, Line.eval, topLine]
      congr 1; congr 1; congr 1; congr 1; congr 1; funext i
      exact (Program.trace_gate_castSucc _ _ _ _ (Wire.gate (topEquiv i).1)).symm
    rw [hev, hsum_all x, hmod]
    split_ifs with h1
    · simp [(hiff_all x).1 h1]
    · simp [mt (hiff_all x).2 h1]
  · intro x
    dsimp only
    rw [hsum_all x, hw (fun j => BitString.weight (fun i => x (inputs j i)) + shifts j)]
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 ((hiff_all x).1 h1)).elim
    · exact (h1 ((hiff_all x).2 h2)).elim
    · rfl

end Linearization

/-! ### Theorem 11 (Lucas' Theorem) and Lemma 12 (Elementary Symmetric Polynomials mod `p`) -/

/-- **Theorem 11 (Lucas' Theorem for prime powers)**: For any prime `p` and natural numbers `n, i`,
`C(n, p ^ i) % p` equals the `i`-th base-`p` digit `(n / p ^ i) % p` of `n`. -/
theorem theorem11_lucas_prime_pow {p : ℕ} (hp : p.Prime) (n i : ℕ) :
    n.choose (p ^ i) % p = (n / p ^ i) % p := by
  have : Fact p.Prime := ⟨hp⟩
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p := p) (n := n) (k := p ^ (i + 1))
    rw [Nat.ModEq] at hmod
    have hp_dvd : p ^ (i + 1) % p = 0 := by rw [pow_succ]; simp
    have hp_div : p ^ (i + 1) / p = p ^ i := by
      rw [pow_succ]; exact Nat.mul_div_cancel _ hp.pos
    rw [hp_dvd, Nat.choose_zero_right, one_mul, hp_div] at hmod
    rw [hmod, ih (n / p), Nat.div_div_eq_div_mul, ← pow_succ']

/-- Evaluating the `k`-th elementary symmetric polynomial on a binary vector `x : Fin n → Bool`
yields `C(weight x, k)` in any commutative ring `R`. -/
theorem eval_esymm_bool {R : Type*} [CommRing R] {n : ℕ} (k : ℕ) (x : BitString n) :
    MvPolynomial.eval (fun j => ((x j).toNat : R)) (MvPolynomial.esymm (Fin n) R k) =
      ((BitString.weight x).choose k : R) := by
  rw [MvPolynomial.esymm_eq_sum_subtype, map_sum]
  let S : Finset (Fin n) := univ.filter fun j => x j = true
  have hwt : BitString.weight x = #S := rfl
  rw [hwt, ← Finset.card_powersetCard, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  have hterm : ∀ t : {s : Finset (Fin n) // #s = k},
      (MvPolynomial.eval (fun j => ((x j).toNat : R))) (∏ j ∈ t.1, MvPolynomial.X j) =
        if t.1 ⊆ S then 1 else 0 := by
    intro t; rw [map_prod]
    by_cases hsub : t.1 ⊆ S
    · simp only [hsub, ↓reduceIte]
      exact Finset.prod_eq_one fun j hj => by simp [(mem_filter.1 (hsub hj)).2]
    · simp only [hsub, ↓reduceIte]
      obtain ⟨j, hjt, hjS⟩ := Finset.not_subset.1 hsub
      have hx : x j = false := by
        have : x j ≠ true := fun h => hjS (mem_filter.2 ⟨mem_univ _, h⟩)
        cases hx' : x j <;> simp_all
      exact Finset.prod_eq_zero hjt (by simp [hx])
  simp_rw [hterm]; rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun t _ => t.1) (fun t ht => ?_) (fun _ _ _ _ h => Subtype.ext h)
    (fun s hs => ⟨⟨s, (mem_powersetCard.1 hs).2⟩, ?_, rfl⟩) (fun _ _ => rfl)
  · exact mem_powersetCard.2 ⟨(mem_filter.1 ht).2, t.2⟩
  · exact mem_filter.2 ⟨mem_univ _, (mem_powersetCard.1 hs).1⟩

/-- **Lemma 12**: For a prime `p`, natural numbers `n, i`, and binary vector `x : Fin n → Bool`,
`e_{p^i}(x) ≡ (weight x / p ^ i) % p (mod p)`. -/
theorem lemma12_esymm_prime_pow {p : ℕ} (hp : p.Prime) (n i : ℕ) (x : BitString n) :
    MvPolynomial.eval (fun j => ((x j).toNat : ZMod p))
      (MvPolynomial.esymm (Fin n) (ZMod p) (p ^ i)) =
      (((BitString.weight x / p ^ i) % p : ℕ) : ZMod p) := by
  rw [eval_esymm_bool, ← ZMod.natCast_mod, theorem11_lucas_prime_pow hp]

end Papers.lipics_itcs_2022_38
