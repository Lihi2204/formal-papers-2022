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


public import Papers.lipics_itcs_2022_38.ACC0Symmetric
public import Papers.lipics_itcs_2022_38.MurogaLtf
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# Linear Threshold Functions and Bounded-Fan-In TC⁰ Simulation (Corollaries 5 and 6)

This module proves Corollaries 5 and 6 of *Smaller ACC0 Circuits for Symmetric Functions*:

* **Corollary 5** (`corollary5_ac0_ltf`): for every good modulus `m` with `r = #Q` prime factors
  and every depth `d ≥ 4` with `d % 3 = 1`, every `n`-variable LTF (`n ≥ 1`) is computed by an
  `AC⁰[m]` circuit of `extGateCost`-depth `≤ d + 2` and size
  `exp(O_{m, d}(n ^ (3 / ((r + 3) * (d - 1) - 3)) * log (n + 2)))`.
* **Corollary 6** (`corollary6_tc0_bounded_fanin_simulation`): for every good modulus `m` with
  `r = #Q` prime factors and every depth `d ≥ 4` with `d % 3 = 1`, every depth-`e` `TC⁰` circuit
  (`majGate`) of size `S` and maximum gate fan-in `≤ s` (`1 ≤ s`) is simulated by an `AC⁰[m]`
  circuit of `extGateCost`-depth `≤ d * e` and size
  `S * exp(O_{m, d}(s ^ (3 / ((r + 3) * (d - 1) - 3)) * log (s + 2)))`.
-/

public section

namespace Papers.lipics_itcs_2022_38

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Part 4: Corollary 5 — Depth-`(d + 2)` `AC⁰[m]` Circuits for LTFs -/

/-- Analytic helper: `(log (n + 2)) ^ 2 ≤ (3 / E) * n ^ E * log (n + 2)` for
`n ≥ 1`, `0 < E ≤ 1`. -/
private theorem log_sq_le_rpow_mul_log {n : ℕ} (hn : 1 ≤ n) {E : ℝ} (hE0 : 0 < E) (hE1 : E ≤ 1) :
    (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2 ≤ (3 / E) * (n : ℝ) ^ E * Real.log ((n + 2 : ℕ) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log ((n + 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n + 2 by omega))
  have hlog_le : Real.log ((n + 2 : ℕ) : ℝ) ≤ (3 / E) * (n : ℝ) ^ E := by
    have h1 : E * Real.log ((n + 2 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ E := by
      have hpow_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) ^ E := Real.rpow_pos_of_pos hn2_pos E
      have hlog_pow : Real.log (((n + 2 : ℕ) : ℝ) ^ E) = E * Real.log ((n + 2 : ℕ) : ℝ) :=
        Real.log_rpow hn2_pos E
      rw [← hlog_pow]
      linarith [Real.log_le_sub_one_of_pos hpow_pos]
    have h2 : ((n + 2 : ℕ) : ℝ) ^ E ≤ 3 * (n : ℝ) ^ E := by
      have hle : ((n + 2 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by
        exact_mod_cast (show n + 2 ≤ 3 * n by omega)
      have h3E : (3 : ℝ) ^ E ≤ 3 := by
        calc (3 : ℝ) ^ E ≤ (3 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hE1
          _ = 3 := Real.rpow_one 3
      calc ((n + 2 : ℕ) : ℝ) ^ E
          ≤ (3 * (n : ℝ)) ^ E := Real.rpow_le_rpow hn2_pos.le hle hE0.le
        _ = (3 : ℝ) ^ E * (n : ℝ) ^ E := Real.mul_rpow (by norm_num) hn_pos.le
        _ ≤ 3 * (n : ℝ) ^ E := by gcongr
    have h3 : E * Real.log ((n + 2 : ℕ) : ℝ) ≤ 3 * (n : ℝ) ^ E := h1.trans h2
    calc Real.log ((n + 2 : ℕ) : ℝ)
        = (E * Real.log ((n + 2 : ℕ) : ℝ)) / E := by field_simp
      _ ≤ (3 * (n : ℝ) ^ E) / E := div_le_div_of_nonneg_right h3 hE0.le
      _ = (3 / E) * (n : ℝ) ^ E := by ring
  calc (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2
      = Real.log ((n + 2 : ℕ) : ℝ) * Real.log ((n + 2 : ℕ) : ℝ) := sq _
    _ ≤ ((3 / E) * (n : ℝ) ^ E) * Real.log ((n + 2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hlog_le hlog_nn

/-- Helper for Corollary 5: builds an `OR`-rooted depth-`≤ d` `AC⁰[m]` circuit for a single
bit-slice literal `pol ⊕ testBit (∑ i ∈ A, (y x i).toNat) jval`. -/
private theorem corollary5_lit_circuit {m d n : ℕ} (hd4 : 4 ≤ d) (hn : 1 ≤ n)
    {C4 E : ℝ} (hC4_pos : 0 < C4) (hE_pos : 0 < E)
    (hT4 : ∀ (k : ℕ), 1 ≤ k → ∀ (f : BitString k → Bool), BooleanFunction.IsSymmetric f →
      ∃ (gMid : ℕ) (Pmid : Program Unbounded.extSignature k gMid)
        (topOrLine : Line Unbounded.extSignature k gMid),
        (∃ ar, topOrLine.op = .ac (.or ar)) ∧
        ((gMid + 1 : ℕ) : ℝ) ≤ Real.exp (C4 * (k : ℝ) ^ E * Real.log ((k + 2 : ℕ) : ℝ)) ∧
        (Program.gate Pmid topOrLine).wireDepthsWith extGateCost (.gate (Fin.last gMid)) ≤ d ∧
        ∀ z : BitString k,
          (Program.gate Pmid topOrLine).trace (Unbounded.extInterpretation (modGate m)) z
            (.gate (Fin.last gMid)) = f z)
    (neg : Fin n → Bool) (A : Finset (Fin n)) (jval : ℕ) (pol : Bool) :
    ∃ (gBase : ℕ) (Pbase : Program Unbounded.extSignature n gBase)
      (orLine : Line Unbounded.extSignature n gBase),
      (∃ ar, orLine.op = .ac (.or ar)) ∧
      ((gBase + 1 : ℕ) : ℝ) ≤
        ((n + 3 : ℕ) : ℝ) + Real.exp (C4 * ((n : ℝ) ^ E * Real.log ((n + 2 : ℕ) : ℝ))) ∧
      (Program.gate Pbase orLine).wireDepthsWith extGateCost (.gate (Fin.last gBase)) ≤ d ∧
      ∀ x : BitString n,
        (Program.gate Pbase orLine).trace (Unbounded.extInterpretation (modGate m)) x
          (.gate (Fin.last gBase)) =
          (let b := Nat.testBit (∑ i ∈ A, (if neg i then !x i else x i).toNat) jval
           if pol then !b else b) := by
  let F : ℝ := (n : ℝ) ^ E * Real.log ((n + 2 : ℕ) : ℝ)
  let k := #A
  by_cases hk0 : k = 0
  · have hA : A = ∅ := Finset.card_eq_zero.1 hk0
    have hs0 : ∀ x : BitString n,
        Nat.testBit (∑ i ∈ A, (if neg i then !x i else x i).toNat) jval = false := fun x => by
      simp [hA]
    cases pol
    · refine ⟨0, Program.empty, ⟨.ac (.or 0), Fin.elim0⟩, ⟨0, rfl⟩, ?_, ?_, fun x => ?_⟩
      · have h1 : ((0 + 1 : ℕ) : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ n + 3 by omega)
        linarith [Real.exp_pos (C4 * F)]
      · rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last]
        refine (line_depthWith_le _ _ 0 fun i => i.elim0).trans (by simp; omega)
      · rw [Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last]
        simp [Line.eval, Unbounded.extInterpretation_ac, Unbounded.interpretation_or, hs0]
    · let P0 : Program Unbounded.extSignature n 1 :=
        Program.gate Program.empty ⟨.ac .not, fun _ => Wire.input ⟨0, hn⟩⟩
      let ol : Line Unbounded.extSignature n 1 :=
        ⟨.ac (.or 2), fun t => if t.val = 0 then Wire.input ⟨0, hn⟩ else Wire.gate (Fin.last 0)⟩
      refine ⟨1, P0, ol, ⟨2, rfl⟩, ?_, ?_, fun x => ?_⟩
      · have h2 : ((1 + 1 : ℕ) : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by
          exact_mod_cast (show 2 ≤ n + 3 by omega)
        linarith [Real.exp_pos (C4 * F)]
      · rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last]
        refine (line_depthWith_le _ _ 0 fun t => ?_).trans (by simp [ol]; omega)
        dsimp only [ol]
        split_ifs
        · simp [Program.wireDepthsWith_input]
        · rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last]
          refine (line_depthWith_le _ _ 0 fun _ => ?_).trans (by simp)
          simp [Program.wireDepthsWith_input]
      · rw [Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last]
        simp only [ol, Line.eval, Unbounded.extInterpretation_ac, Unbounded.interpretation_or,
          hs0, Bool.not_false, ↓reduceIte, decide_eq_true_eq]
        by_cases hx0 : x ⟨0, hn⟩ = true
        · exact ⟨⟨0, by decide⟩, by simp [hx0]⟩
        · refine ⟨⟨1, by decide⟩, ?_⟩
          have hx0f : x ⟨0, hn⟩ = false := Bool.eq_false_iff.2 hx0
          change P0.trace (Unbounded.extInterpretation (modGate m)) x (.gate (Fin.last 0)) = true
          rw [Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last]
          simp [Line.eval, Unbounded.extInterpretation_ac, Unbounded.interpretation_not, hx0f]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hk_le : k ≤ n := (Finset.card_le_univ _).trans_eq (by simp)
    let eA : Fin k ≃ {i : Fin n // i ∈ A} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
    let f_sym : BitString k → Bool := fun z =>
      if pol then !(Nat.testBit (BitString.weight z) jval)
      else Nat.testBit (BitString.weight z) jval
    have hf_sym : BooleanFunction.IsSymmetric f_sym := fun _ _ hxy => by simp [f_sym, hxy]
    obtain ⟨gK, PK, olK, horK, hszK, hdepK, hevK⟩ := hT4 k hk1 f_sym hf_sym
    let Pneg := negLayerExt n
    let inMap : Fin k → Wire n n := fun t =>
      let i := (eA t).1
      if neg i then Wire.gate i else Wire.input i
    have hinMap_dep : ∀ t, Pneg.wireDepthsWith extGateCost (inMap t) ≤ 0 := fun t => by
      dsimp only [inMap]
      split_ifs
      · exact (negLayerExt_wireDepth n _).le
      · simp [Program.wireDepthsWith_input]
    let Psub : Program Unbounded.extSignature n (n + gK) := substExtProgram Pneg inMap PK
    let olSub : Line Unbounded.extSignature n (n + gK) :=
      ⟨olK.op, fun a => substExtWire inMap (olK.wires a)⟩
    refine ⟨n + gK, Psub, olSub, horK, ?_, ?_, fun x => ?_⟩
    · have hkF : (k : ℝ) ^ E * Real.log ((k + 2 : ℕ) : ℝ) ≤ F := by
        dsimp only [F]
        have hk_r : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le
        have hk2_r : ((k + 2 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
          exact_mod_cast (show k + 2 ≤ n + 2 by omega)
        have h1 : (k : ℝ) ^ E ≤ (n : ℝ) ^ E := Real.rpow_le_rpow (by positivity) hk_r hE_pos.le
        have h2 : Real.log ((k + 2 : ℕ) : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) hk2_r
        have h3 : 0 ≤ Real.log ((k + 2 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ k + 2 by omega))
        exact mul_le_mul h1 h2 h3 (by positivity)
      calc ((n + gK + 1 : ℕ) : ℝ)
          = (n : ℝ) + ((gK + 1 : ℕ) : ℝ) := by push_cast; ring
        _ ≤ ((n + 3 : ℕ) : ℝ) + Real.exp (C4 * (k : ℝ) ^ E * Real.log ((k + 2 : ℕ) : ℝ)) := by
            have : (n : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ n + 3 by omega)
            linarith
        _ ≤ ((n + 3 : ℕ) : ℝ) + Real.exp (C4 * F) := by
            have hexp : C4 * (k : ℝ) ^ E * Real.log ((k + 2 : ℕ) : ℝ) ≤ C4 * F := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hkF hC4_pos.le
            linarith [Real.exp_le_exp.2 hexp]
    · have hsub_eq : Program.gate Psub olSub =
          substExtProgram Pneg inMap (Program.gate PK olK) := rfl
      rw [hsub_eq]
      have hlast : (Wire.gate (Fin.last (n + gK)) : Wire n (n + (gK + 1))) =
          substExtWire inMap (.gate (Fin.last gK)) := by
        rw [substExtWire_gate]; congr 1
      rw [hlast]
      exact (substExtProgram_wireDepth Pneg inMap 0 hinMap_dep (Program.gate PK olK)
        (.gate (Fin.last gK))).trans (by simpa using hdepK)
    · have hsub_eq : Program.gate Psub olSub =
          substExtProgram Pneg inMap (Program.gate PK olK) := rfl
      rw [hsub_eq]
      have hlast : (Wire.gate (Fin.last (n + gK)) : Wire n (n + (gK + 1))) =
          substExtWire inMap (.gate (Fin.last gK)) := by
        rw [substExtWire_gate]; congr 1
      rw [hlast, substExtProgram_trace Pneg inMap (modGate m) x (Program.gate PK olK)
        (.gate (Fin.last gK)), hevK]
      have hin_eval : ∀ t : Fin k,
          Pneg.trace (Unbounded.extInterpretation (modGate m)) x (inMap t) =
            if neg (eA t).1 then !x (eA t).1 else x (eA t).1 := fun t => by
        dsimp only [inMap]
        split_ifs with hneg
        · exact negLayerExt_trace n (modGate m) x (eA t).1
        · rfl
      have hwt_eq : BitString.weight (fun t =>
          Pneg.trace (Unbounded.extInterpretation (modGate m)) x (inMap t)) =
            ∑ i ∈ A, (if neg i then !x i else x i).toNat := by
        simp_rw [hin_eval]
        rw [BitString.weight_eq_sum_toNat, ← Finset.sum_coe_sort A]
        exact Equiv.sum_comp eA (fun i : {i : Fin n // i ∈ A} =>
          (if neg i.1 then !x i.1 else x i.1).toNat)
      simp [f_sym, hwt_eq]

/-- Analytic size bound helper for Corollary 5. -/
private theorem corollary5_size_bound {n L r wBlk M gAll gClauses : ℕ} {C4 E : ℝ}
    (hn : 1 ≤ n) (hC4_pos : 0 < C4) (hE_pos : 0 < E) (hE_le1 : E ≤ 1)
    (hL_poly : L ≤ (2 * n + 3) ^ 2 + 2)
    (hr_eq : r = max 1 (Nat.clog 2 (n + 1)))
    (hwBlk_eq : wBlk = max 1 (Nat.clog 2 (r + 2)))
    (hM_eq : M = (L + r) / wBlk + 1)
    (hgClauses : gClauses = (M + 1) * 2 ^ (2 * wBlk * r))
    (hgAll : (gAll : ℝ) ≤ ((L * r * 2 : ℕ) : ℝ) *
      (((n + 3 : ℕ) : ℝ) + Real.exp (C4 * ((n : ℝ) ^ E * Real.log ((n + 2 : ℕ) : ℝ))))) :
    ((gAll + gClauses + (M + 2) + 1 : ℕ) : ℝ) ≤
      Real.exp ((C4 + 350 / E + 40) * (n : ℝ) ^ E * Real.log ((n + 2 : ℕ) : ℝ)) := by
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_ge1 : (1 : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) := by
    have h3 : (3 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ n + 2 by omega)
    have he : Real.exp 1 ≤ ((n + 2 : ℕ) : ℝ) := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((n + 2 : ℕ) : ℝ) := Real.log_le_log (Real.exp_pos 1) he
  have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ E := Real.one_le_rpow hn_ge1 hE_pos.le
  let F : ℝ := (n : ℝ) ^ E * Real.log ((n + 2 : ℕ) : ℝ)
  have hF_ge1 : 1 ≤ F := one_le_mul_of_one_le_of_one_le hrpow_ge1 hlog_ge1
  have hF_nn : 0 ≤ F := by linarith
  have hr_le : (r : ℝ) ≤ 2 * Real.log ((n + 2 : ℕ) : ℝ) + 2 := by
    have hclog_le : (Nat.clog 2 (n + 1) : ℝ) ≤ 2 * Real.log ((n + 2 : ℕ) : ℝ) + 1 := by
      by_cases hn1 : n = 1
      · subst hn1
        have hclog2 : Nat.clog 2 (1 + 1) = 1 := by decide
        rw [hclog2]; simp only [Nat.cast_one]; linarith
      · have hc1 : 1 ≤ Nat.clog 2 (n + 1) := Nat.clog_pos (by decide) (by omega)
        have hpow : 2 ^ (Nat.clog 2 (n + 1) - 1) < n + 1 := by
          by_contra hle; push Not at hle
          have := Nat.clog_le_of_le_pow hle; omega
        have hpow_r : (2 : ℝ) ^ (Nat.clog 2 (n + 1) - 1) ≤ ((n + 2 : ℕ) : ℝ) := by
          exact_mod_cast (show 2 ^ (Nat.clog 2 (n + 1) - 1) ≤ n + 2 by omega)
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hlog_pow : ((Nat.clog 2 (n + 1) - 1 : ℕ) : ℝ) * Real.log 2 ≤
            Real.log ((n + 2 : ℕ) : ℝ) := by
          have h1 : Real.log ((2 : ℝ) ^ (Nat.clog 2 (n + 1) - 1)) ≤
              Real.log ((n + 2 : ℕ) : ℝ) := Real.log_le_log (by positivity) hpow_r
          rwa [Real.log_pow] at h1
        have hhalf : ((Nat.clog 2 (n + 1) - 1 : ℕ) : ℝ) * (1 / 2) ≤
            ((Nat.clog 2 (n + 1) - 1 : ℕ) : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
        have hsub : ((Nat.clog 2 (n + 1) : ℕ) : ℝ) - 1 =
            ((Nat.clog 2 (n + 1) - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub hc1]; simp
        linarith
    rw [hr_eq, Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (by linarith)
  have hwBlk_le : (wBlk : ℝ) ≤ (r : ℝ) + 2 := by
    have h1 : Nat.clog 2 (r + 2) ≤ r + 2 := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
    rw [hwBlk_eq]
    exact_mod_cast (max_le (by omega) h1)
  have h2wr_le : (2 * wBlk * r : ℝ) ≤ 100 * (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2 := by
    have hr4 : (r : ℝ) ≤ 4 * Real.log ((n + 2 : ℕ) : ℝ) := by linarith
    have hw6 : (wBlk : ℝ) ≤ 6 * Real.log ((n + 2 : ℕ) : ℝ) := by linarith
    calc (2 * wBlk * r : ℝ) ≤ 2 * (6 * Real.log ((n + 2 : ℕ) : ℝ)) *
          (4 * Real.log ((n + 2 : ℕ) : ℝ)) := by
          gcongr
      _ = 48 * (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2 := by ring
      _ ≤ 100 * (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2 := by
          have : 0 ≤ (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2 := sq_nonneg _
          linarith
  have hr_n : r ≤ n + 1 := by
    have : Nat.clog 2 (n + 1) ≤ n + 1 := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
    omega
  have hlog_le_F : Real.log ((n + 2 : ℕ) : ℝ) ≤ F :=
    le_mul_of_one_le_left (by positivity) hrpow_ge1
  have hM_exp : ((M + 1 : ℕ) : ℝ) ≤ Real.exp (10 * F) := by
    have hM_le : M + 1 ≤ 20 * (n + 2) ^ 2 := by
      have hdiv : (L + r) / wBlk ≤ L + r := Nat.div_le_self _ _
      rw [hM_eq]; nlinarith [hL_poly]
    have hn2_ge3 : (3 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ n + 2 by omega)
    have h20 : (20 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ 3 := by
      calc (20 : ℝ) ≤ 3 ^ 3 := by norm_num
        _ ≤ ((n + 2 : ℕ) : ℝ) ^ 3 := by gcongr
    have h1 : ((M + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ (5 : ℕ) := by
      calc ((M + 1 : ℕ) : ℝ) ≤ 20 * ((n + 2 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hM_le
        _ ≤ ((n + 2 : ℕ) : ℝ) ^ 3 * ((n + 2 : ℕ) : ℝ) ^ 2 := by gcongr
        _ = ((n + 2 : ℕ) : ℝ) ^ (5 : ℕ) := by ring
    calc ((M + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ (5 : ℕ) := h1
      _ = Real.exp (5 * Real.log ((n + 2 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]; congr 1; ring
      _ ≤ Real.exp (10 * F) := Real.exp_le_exp.2 (by linarith)
  have hgClauses_le : (gClauses : ℝ) ≤ Real.exp ((100 / E * 3 + 10) * F) := by
    have h2pow_exp : ((2 ^ (2 * wBlk * r) : ℕ) : ℝ) ≤ Real.exp ((100 / E * 3) * F) := by
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hlsq := log_sq_le_rpow_mul_log hn hE_pos hE_le1
      calc ((2 ^ (2 * wBlk * r) : ℕ) : ℝ)
          = (2 : ℝ) ^ (2 * wBlk * r) := by push_cast; rfl
        _ = Real.exp (((2 * wBlk * r : ℕ) : ℝ) * Real.log 2) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
        _ ≤ Real.exp (((2 * wBlk * r : ℕ) : ℝ) * 1) := Real.exp_le_exp.2 (by gcongr)
        _ ≤ Real.exp (100 * (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2) := by
            rw [mul_one]
            exact Real.exp_le_exp.2 (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using h2wr_le)
        _ ≤ Real.exp ((100 / E * 3) * F) := Real.exp_le_exp.2 (by
            dsimp only [F]
            calc 100 * (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2
                ≤ 100 * ((3 / E) * (n : ℝ) ^ E * Real.log ((n + 2 : ℕ) : ℝ)) := by gcongr
              _ = (100 / E * 3) * ((n : ℝ) ^ E * Real.log ((n + 2 : ℕ) : ℝ)) := by ring)
    rw [hgClauses, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc ((M + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * wBlk * r)
        ≤ Real.exp (10 * F) * Real.exp ((100 / E * 3) * F) :=
          mul_le_mul hM_exp (by simpa using h2pow_exp) (by positivity) (by positivity)
      _ = Real.exp ((100 / E * 3 + 10) * F) := by rw [← Real.exp_add]; congr 1; ring
  have hgAll_le : (gAll : ℝ) ≤ Real.exp ((C4 + 10) * F) := by
    have hcardLit : L * r * 2 ≤ (n + 2) ^ 6 := by
      have hL10 : L ≤ 10 * (n + 2) ^ 2 := by nlinarith [hL_poly]
      have h20 : 20 ≤ (n + 2) ^ 3 := by nlinarith
      calc L * r * 2 ≤ (10 * (n + 2) ^ 2) * (n + 2) * 2 := by nlinarith
        _ = 20 * (n + 2) ^ 3 := by ring
        _ ≤ (n + 2) ^ 3 * (n + 2) ^ 3 := Nat.mul_le_mul_right _ h20
        _ = (n + 2) ^ 6 := by ring
    have heach : ((n + 3 : ℕ) : ℝ) + Real.exp (C4 * F) ≤ Real.exp ((C4 + 4) * F) := by
      have hn3 : ((n + 3 : ℕ) : ℝ) ≤ Real.exp (2 * F) := by
        have hsq : ((n + 3 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ (2 : ℕ) := by
          exact_mod_cast (show n + 3 ≤ (n + 2) ^ 2 by nlinarith)
        calc ((n + 3 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ (2 : ℕ) := hsq
          _ = Real.exp (2 * Real.log ((n + 2 : ℕ) : ℝ)) := by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]; congr 1; ring
          _ ≤ Real.exp (2 * F) := Real.exp_le_exp.2 (by linarith)
      have h2exp : (2 : ℝ) ≤ Real.exp (2 * F) := by linarith [Real.add_one_le_exp (2 * F)]
      calc ((n + 3 : ℕ) : ℝ) + Real.exp (C4 * F)
          ≤ Real.exp (2 * F) + Real.exp (C4 * F) := by linarith
        _ ≤ Real.exp ((C4 + 2) * F) + Real.exp ((C4 + 2) * F) :=
            add_le_add (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hF_nn))
              (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hF_nn))
        _ = 2 * Real.exp ((C4 + 2) * F) := by ring
        _ ≤ Real.exp (2 * F) * Real.exp ((C4 + 2) * F) := by gcongr
        _ = Real.exp ((C4 + 4) * F) := by rw [← Real.exp_add]; congr 1; ring
    calc (gAll : ℝ)
        ≤ ((L * r * 2 : ℕ) : ℝ) * (((n + 3 : ℕ) : ℝ) + Real.exp (C4 * F)) := hgAll
      _ ≤ ((n + 2 : ℕ) : ℝ) ^ (6 : ℕ) * Real.exp ((C4 + 4) * F) :=
          mul_le_mul (by exact_mod_cast hcardLit) heach (by positivity) (by positivity)
      _ = Real.exp (6 * Real.log ((n + 2 : ℕ) : ℝ)) * Real.exp ((C4 + 4) * F) := by
          congr 1; rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]; congr 1; ring
      _ ≤ Real.exp (6 * F) * Real.exp ((C4 + 4) * F) := by gcongr
      _ = Real.exp ((C4 + 10) * F) := by rw [← Real.exp_add]; congr 1; ring
  have hM2_le : ((M + 2 + 1 : ℕ) : ℝ) ≤ Real.exp (12 * F) := by
    have hM1 : 1 ≤ M := by rw [hM_eq]; exact Nat.le_add_left 1 _
    have h2m : M + 2 + 1 ≤ 2 * (M + 1) := by omega
    have h2e : (2 : ℝ) ≤ Real.exp (2 * F) := by linarith [Real.add_one_le_exp (2 * F)]
    calc ((M + 2 + 1 : ℕ) : ℝ) ≤ 2 * ((M + 1 : ℕ) : ℝ) := by exact_mod_cast h2m
      _ ≤ Real.exp (2 * F) * Real.exp (10 * F) :=
          mul_le_mul h2e hM_exp (by positivity) (by positivity)
      _ = Real.exp (12 * F) := by rw [← Real.exp_add]; congr 1; ring
  have h3e : (3 : ℝ) ≤ Real.exp (2 * F) := by linarith [Real.add_one_le_exp (2 * F)]
  have hmid_pos : (0 : ℝ) < 100 / E * 3 := by positivity
  let B : ℝ := C4 + 100 / E * 3 + 12
  calc ((gAll + gClauses + (M + 2) + 1 : ℕ) : ℝ)
      = (gAll : ℝ) + (gClauses : ℝ) + ((M + 2 + 1 : ℕ) : ℝ) := by push_cast; ring
    _ ≤ Real.exp ((C4 + 10) * F) + Real.exp ((100 / E * 3 + 10) * F) + Real.exp (12 * F) := by
        linarith
    _ ≤ Real.exp (B * F) + Real.exp (B * F) + Real.exp (B * F) := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith) hF_nn)
        · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith) hF_nn)
        · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith) hF_nn)
    _ = 3 * Real.exp (B * F) := by ring
    _ ≤ Real.exp (2 * F) * Real.exp (B * F) := by gcongr
    _ = Real.exp ((B + 2) * F) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp ((C4 + 350 / E + 40) * (n : ℝ) ^ E * Real.log ((n + 2 : ℕ) : ℝ)) := by
        refine Real.exp_le_exp.2 ?_
        have hle : B + 2 ≤ C4 + 350 / E + 40 := by
          have h50 : (0 : ℝ) ≤ 50 / E := by positivity
          have hsum : 100 / E * 3 + 50 / E = 350 / E := by ring
          dsimp only [B]; linarith
        calc (B + 2) * F ≤ (C4 + 350 / E + 40) * F := mul_le_mul_of_nonneg_right hle hF_nn
          _ = (C4 + 350 / E + 40) * (n : ℝ) ^ E * Real.log ((n + 2 : ℕ) : ℝ) := by
              dsimp only [F]; ring

/-- **Corollary 5**: For every good modulus `m` with prime-factor set `Q` (`r = #Q ≥ 1`) and every
depth `d ≥ 4` with `d % 3 = 1`, there is a constant `C > 0` (depending only on `m, Q, d`) such that
for all `n ≥ 1` and every `n`-variable Linear Threshold Function `ltfEval w t`, there is an
`AC⁰[m]` circuit of `extGateCost`-depth `≤ d + 2` and size
`≤ exp(C * n ^ (3 / ((r + 3) * (d - 1) - 3)) * log (n + 2))` computing `ltfEval w t`. -/
theorem corollary5_ac0_ltf {m : ℕ} {Q : Finset ℕ} (hgood : IsGoodModulus m Q)
    {d : ℕ} (hd4 : 4 ≤ d) (hmod : d % 3 = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (w : Fin n → ℝ) (t : ℝ),
      ∃ Ckt : Circuit Unbounded.extSignature n 1,
        (Ckt.size : ℝ) ≤
          Real.exp (C * (n : ℝ) ^ ((3 : ℝ) / (((#Q + 3) * (d - 1) - 3 : ℕ) : ℝ)) *
            Real.log ((n + 2 : ℕ) : ℝ)) ∧
        Ckt.depthWith extGateCost ≤ d + 2 ∧
        Ckt.Computes (Unbounded.extInterpretation (modGate m)) (fun x _ => ltfEval w t x) := by
  obtain ⟨C4, hC4_pos, hT4⟩ := theorem4_ac0_good_modulus_symmetric_orRoot hgood hd4 hmod
  let rQ : ℕ := #Q
  have hrQ1 : 1 ≤ rQ := Finset.Nonempty.card_pos hgood.1
  let E : ℝ := (3 : ℝ) / (((rQ + 3) * (d - 1) - 3 : ℕ) : ℝ)
  have h43 : 4 * 3 ≤ (rQ + 3) * (d - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hdenom_pos : 0 < (rQ + 3) * (d - 1) - 3 := by omega
  have hE_pos : 0 < E := by
    have : (0 : ℝ) < (((rQ + 3) * (d - 1) - 3 : ℕ) : ℝ) := by exact_mod_cast hdenom_pos
    positivity
  have hE_le1 : E ≤ 1 := by
    dsimp only [E]
    have hge : 3 ≤ (rQ + 3) * (d - 1) - 3 := by omega
    rw [div_le_one (by exact_mod_cast hdenom_pos)]
    exact_mod_cast hge
  let Ctot : ℝ := C4 + 350 / E + 40
  refine ⟨Ctot, by positivity, fun n hn w t => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_ge1 : (1 : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) := by
    have h3 : (3 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ n + 2 by omega)
    have he : Real.exp 1 ≤ ((n + 2 : ℕ) : ℝ) := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((n + 2 : ℕ) : ℝ) := Real.log_le_log (Real.exp_pos 1) he
  have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ E := Real.one_le_rpow hn_ge1 hE_pos.le
  let F : ℝ := (n : ℝ) ^ E * Real.log ((n + 2 : ℕ) : ℝ)
  have hF_ge1 : 1 ≤ F := one_le_mul_of_one_le_of_one_le hrpow_ge1 hlog_ge1
  -- Step 1: Apply Muroga's integer-weight theorem.
  obtain ⟨w', t', hw'_bd, ht'_bd, hltf_int⟩ := exists_int_weights_of_ltfEval w t
  -- Step 2: Flip negative weights so all weights are nonnegative `W : Fin n → ℕ`.
  let neg : Fin n → Bool := fun i => decide (w' i < 0)
  let W : Fin n → ℕ := fun i => (w' i).natAbs
  let T_int : ℤ := t' + ∑ i : Fin n, if w' i < 0 then (W i : ℤ) else 0
  let y (x : BitString n) : BitString n := fun i => if neg i then !x i else x i
  have hltf_nonneg : ∀ x : BitString n,
      ltfEval w t x = decide (T_int ≤ ((∑ i : Fin n, W i * (y x i).toNat : ℕ) : ℤ)) := by
    intro x
    rw [hltf_int x, decide_eq_decide]
    have hsum_eq : (∑ i : Fin n, w' i * ((x i).toNat : ℤ)) +
        (∑ i : Fin n, if w' i < 0 then (W i : ℤ) else 0) =
        ((∑ i : Fin n, W i * (y x i).toNat : ℕ) : ℤ) := by
      rw [← Finset.sum_add_distrib, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [W, y, neg]
      by_cases hneg : w' i < 0
      · have hw_eq : w' i = -((w' i).natAbs : ℤ) := by omega
        simp only [hneg, decide_true, ↓reduceIte]
        rw [hw_eq]; cases x i <;> simp
      · have hw_eq : w' i = ((w' i).natAbs : ℤ) := by omega
        simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [hw_eq]; cases x i <;> simp
    dsimp only [T_int]; omega
  -- Handle trivial constant cases `T_int ≤ 0` or `∑ W i < T_int`.
  by_cases hT_le0 : T_int ≤ 0
  · let Ctrue : Circuit Unbounded.extSignature n 1 :=
      { size := 1, program := Program.gate Program.empty ⟨.ac (.and 0), Fin.elim0⟩,
        outputs := fun _ => Wire.gate (Fin.last 0) }
    refine ⟨Ctrue, ?_, ?_, fun x => ?_⟩
    · simp only [Ctrue, Nat.cast_one]
      exact Real.one_le_exp (by positivity)
    · rw [Circuit.depthWith_le_iff]; intro _
      simp only [Ctrue, Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last]
      exact (line_depthWith_le _ _ 0 fun i => i.elim0).trans (by simp)
    · funext _
      dsimp only; rw [hltf_nonneg x]
      have hge : T_int ≤ ((∑ i : Fin n, W i * (y x i).toNat : ℕ) : ℤ) :=
        hT_le0.trans (Int.natCast_nonneg _)
      simp only [Ctrue, circuit_eval_apply, Program.trace_gateWire,
        Program.gateFunction]
      rw [Program.eval_gate_last]
      simp [Line.eval, Unbounded.extInterpretation_ac, Unbounded.interpretation_and]
      simpa [Nat.cast_sum, Nat.cast_mul] using hge
  · push Not at hT_le0
    by_cases hT_gt : ((∑ i : Fin n, W i : ℕ) : ℤ) < T_int
    · let Cfalse : Circuit Unbounded.extSignature n 1 :=
        { size := 1, program := Program.gate Program.empty ⟨.ac (.or 0), Fin.elim0⟩,
          outputs := fun _ => Wire.gate (Fin.last 0) }
      refine ⟨Cfalse, ?_, ?_, fun x => ?_⟩
      · simp only [Cfalse, Nat.cast_one]
        exact Real.one_le_exp (by positivity)
      · rw [Circuit.depthWith_le_iff]; intro _
        simp only [Cfalse, Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last]
        exact (line_depthWith_le _ _ 0 fun i => i.elim0).trans (by simp)
      · funext _
        dsimp only; rw [hltf_nonneg x]
        have hle : ∑ i : Fin n, W i * (y x i).toNat ≤ ∑ i : Fin n, W i :=
          Finset.sum_le_sum fun i _ => by cases y x i <;> simp
        have hlt : ((∑ i : Fin n, W i * (y x i).toNat : ℕ) : ℤ) < T_int := by omega
        simp only [Cfalse, circuit_eval_apply, Program.trace_gateWire,
          Program.gateFunction]
        rw [Program.eval_gate_last]
        simp [Line.eval, Unbounded.extInterpretation_ac, Unbounded.interpretation_or]
        simpa [Nat.cast_sum, Nat.cast_mul] using hlt
    · push Not at hT_gt
      -- Main nontrivial case: `1 ≤ T ≤ ∑ i, W i`.
      let T : ℕ := T_int.toNat
      have hT_eq : (T : ℤ) = T_int := Int.toNat_of_nonneg hT_le0.le
      have hT_pos : 1 ≤ T := by omega
      have hT_le_sum : T ≤ ∑ i : Fin n, W i := by omega
      -- Bit length `L` with `W i < 2 ^ L` for all `i`, and polynomial bound `L ≤ (2*n+3)^2 + 2`.
      let L : ℕ := Nat.clog 2 (2 * Nat.factorial (2 * n + 2) + 1) + 1
      have hW_lt : ∀ i : Fin n, W i < 2 ^ L := by
        intro i
        have hi_z : ((W i : ℕ) : ℤ) ≤ 2 * ((Nat.factorial (2 * n + 2) : ℕ) : ℤ) := by
          dsimp only [W]; rw [Int.natCast_natAbs]; exact hw'_bd i
        have hi : W i ≤ 2 * Nat.factorial (2 * n + 2) := by exact_mod_cast hi_z
        have h1 : 2 * Nat.factorial (2 * n + 2) + 1 ≤ 2 ^ (L - 1) :=
          Nat.le_pow_clog (by decide) _
        have h2 : 2 ^ (L - 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hL_poly : L ≤ (2 * n + 3) ^ 2 + 2 := by
        have hfact : 2 * Nat.factorial (2 * n + 2) + 1 ≤ 2 ^ ((2 * n + 3) ^ 2) := by
          have h1 : Nat.factorial (2 * n + 2) ≤ (2 * n + 2) ^ (2 * n + 2) :=
            Nat.factorial_le_pow _
          have h2 : 2 * n + 2 ≤ 2 ^ (2 * n + 2) := Nat.lt_two_pow_self.le
          have h3 : Nat.factorial (2 * n + 2) ≤ (2 ^ (2 * n + 2)) ^ (2 * n + 2) :=
            h1.trans (Nat.pow_le_pow_left h2 _)
          rw [← pow_mul] at h3
          have h4 : (2 * n + 2) * (2 * n + 2) + 2 ≤ (2 * n + 3) ^ 2 := by nlinarith
          have h5 : 2 * Nat.factorial (2 * n + 2) + 1 ≤ 2 ^ ((2 * n + 2) * (2 * n + 2) + 2) := by
            have : 2 ^ ((2 * n + 2) * (2 * n + 2) + 2) =
                4 * 2 ^ ((2 * n + 2) * (2 * n + 2)) := by
              rw [pow_add]; ring
            have hpos : 1 ≤ 2 ^ ((2 * n + 2) * (2 * n + 2)) := Nat.one_le_two_pow
            omega
          exact h5.trans (Nat.pow_le_pow_right (by omega) h4)
        have hclog : Nat.clog 2 (2 * Nat.factorial (2 * n + 2) + 1) ≤ (2 * n + 3) ^ 2 :=
          Nat.clog_le_of_le_pow hfact
        omega
      -- Bit-slice count width `r`, radix block width `wBlk`, radix `R`, block count `M`.
      let r : ℕ := max 1 (Nat.clog 2 (n + 1))
      have hr1 : 1 ≤ r := le_max_left _ _
      have hn_lt_2r : n < 2 ^ r := by
        have h1 : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by decide) _
        have h2 : 2 ^ Nat.clog 2 (n + 1) ≤ 2 ^ r :=
          Nat.pow_le_pow_right (by omega) (le_max_right _ _)
        omega
      let wBlk : ℕ := max 1 (Nat.clog 2 (r + 2))
      have hwBlk1 : 1 ≤ wBlk := le_max_left _ _
      let R : ℕ := 2 ^ wBlk
      have hR_ge : r + 2 ≤ R := by
        have h1 : r + 2 ≤ 2 ^ Nat.clog 2 (r + 2) := Nat.le_pow_clog (by decide) _
        exact h1.trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
      have hR2 : 2 ≤ R := by omega
      let M : ℕ := (L + r) / wBlk + 1
      have hLr_le_Mw : L + r ≤ M * wBlk := by
        have h1 := Nat.div_add_mod (L + r) wBlk
        have h2 : (L + r) % wBlk < wBlk := Nat.mod_lt _ (by omega)
        dsimp only [M]; nlinarith
      -- Bound `T < R ^ (M + 1)`.
      have hsumW_lt : ∑ i : Fin n, W i < R ^ (M + 1) := by
        have h1 : ∑ i : Fin n, W i ≤ n * 2 ^ L := by
          calc ∑ i : Fin n, W i ≤ ∑ _i : Fin n, 2 ^ L :=
                Finset.sum_le_sum fun i _ => (hW_lt i).le
            _ = n * 2 ^ L := by simp
        have h2 : n * 2 ^ L < 2 ^ (L + r) := by
          rw [pow_add 2 L r, mul_comm (2 ^ L)]
          exact Nat.mul_lt_mul_of_pos_right hn_lt_2r (by positivity)
        have h3 : 2 ^ (L + r) ≤ R ^ M := by
          dsimp only [R]; rw [← pow_mul, mul_comm wBlk M]
          exact Nat.pow_le_pow_right (by omega) hLr_le_Mw
        have h4 : R ^ M < R ^ (M + 1) := by
          have hlt := Nat.mul_lt_mul_of_pos_right (show 1 < R by omega)
            (Nat.pow_pos (show 0 < R by omega) (n := M))
          simpa [pow_succ, mul_comm] using hlt
        omega
      have hT_lt_RM1 : T < R ^ (M + 1) := lt_of_le_of_lt hT_le_sum hsumW_lt
      let Z : ℕ := R ^ (M + 1) - T
      have hZ_lt : Z < R ^ (M + 1) := by omega
      let zDig (k : Fin (M + 1)) : ℕ := (Z / R ^ k.val) % R
      have hz_sum : ∑ k : Fin (M + 1), zDig k * R ^ k.val = Z :=
        sum_baseR_digits hR2 hZ_lt
      -- Bit-slice subsets `A_b` and symmetric bits `sBit b j x`.
      let Aset (b : Fin L) : Finset (Fin n) :=
        Finset.univ.filter fun i => Nat.testBit (W i) b.val
      let sCnt (b : Fin L) (x : BitString n) : ℕ := ∑ i ∈ Aset b, (y x i).toNat
      have hsCnt_lt : ∀ b x, sCnt b x < 2 ^ r := fun b x => by
        have h1 : sCnt b x ≤ #(Aset b) := by
          calc ∑ i ∈ Aset b, (y x i).toNat ≤ ∑ _i ∈ Aset b, (1 : ℕ) :=
                Finset.sum_le_sum fun i _ => by cases y x i <;> simp
            _ = #(Aset b) := by simp
        have h2 : #(Aset b) ≤ n := (Finset.card_le_univ _).trans_eq (by simp)
        omega
      let sBit (b : Fin L) (j : Fin r) (x : BitString n) : Bool := Nat.testBit (sCnt b x) j.val
      let bitExt (b : ℕ) (j : Fin r) (x : BitString n) : Bool :=
        if hb : b < L then sBit ⟨b, hb⟩ j x else false
      let tCol (p : ℕ) (x : BitString n) : ℕ :=
        ∑ j : Fin r, if j.val ≤ p then (bitExt (p - j.val) j x).toNat else 0
      -- Verify `∑_{p < (M + 1) * wBlk} tCol p x * 2^p = ∑ i, W i * (y x i).toNat`.
      have htCol_sum : ∀ x : BitString n,
          ∑ p ∈ Finset.range ((M + 1) * wBlk), tCol p x * 2 ^ p =
            ∑ i : Fin n, W i * (y x i).toNat := by
        intro x
        have h1 : ∑ i : Fin n, W i * (y x i).toNat = ∑ b : Fin L, sCnt b x * 2 ^ b.val := by
          calc ∑ i : Fin n, W i * (y x i).toNat
              = ∑ i : Fin n, (∑ b : Fin L, (Nat.testBit (W i) b.val).toNat * 2 ^ b.val) *
                  (y x i).toNat := by
                refine Finset.sum_congr rfl fun i _ => by rw [sum_testBit_mul_two_pow (hW_lt i)]
            _ = ∑ b : Fin L, (∑ i : Fin n,
                  (Nat.testBit (W i) b.val).toNat * (y x i).toNat) * 2 ^ b.val := by
                simp_rw [Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun b _ =>
                  Finset.sum_congr rfl fun i _ => by ring
            _ = ∑ b : Fin L, sCnt b x * 2 ^ b.val := by
                refine Finset.sum_congr rfl fun b _ => ?_
                congr 1
                dsimp only [sCnt, Aset]
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun i _ => ?_
                cases Nat.testBit (W i) b.val <;> simp
        rw [h1]
        have h2 : ∑ b : Fin L, sCnt b x * 2 ^ b.val =
            ∑ b : Fin L, ∑ j : Fin r, (sBit b j x).toNat * 2 ^ (b.val + j.val) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← sum_testBit_mul_two_pow (hsCnt_lt b x), Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [pow_add]; dsimp only [sBit]; ring
        rw [h2]
        have hbound : L + r ≤ (M + 1) * wBlk := hLr_le_Mw.trans (by nlinarith)
        calc ∑ p ∈ Finset.range ((M + 1) * wBlk), tCol p x * 2 ^ p
            = ∑ p ∈ Finset.range ((M + 1) * wBlk), ∑ j : Fin r,
                (if j.val ≤ p then (bitExt (p - j.val) j x).toNat else 0) * 2 ^ p := by
              refine Finset.sum_congr rfl fun p _ => Finset.sum_mul _ _ _
          _ = ∑ j : Fin r, ∑ p ∈ Finset.range ((M + 1) * wBlk),
                (if j.val ≤ p then (bitExt (p - j.val) j x).toNat else 0) * 2 ^ p :=
              Finset.sum_comm
          _ = ∑ j : Fin r, ∑ b : Fin L, (sBit b j x).toNat * 2 ^ (b.val + j.val) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              let img : Finset ℕ := (Finset.univ : Finset (Fin L)).image (fun b => b.val + j.val)
              have himg_sub : img ⊆ Finset.range ((M + 1) * wBlk) := by
                intro p hp
                obtain ⟨b, _, rfl⟩ := mem_image.1 hp
                exact mem_range.2 (by omega)
              rw [← Finset.sum_subset himg_sub]
              · rw [Finset.sum_image (fun a _ b _ hab => Fin.ext (by omega))]
                refine Finset.sum_congr rfl fun b _ => ?_
                have hge : j.val ≤ b.val + j.val := by omega
                simp [hge, bitExt, b.isLt]
              · intro p _ hp_nmem
                by_cases hjp : j.val ≤ p
                · have hgeL : ¬ (p - j.val < L) := fun hlt =>
                    hp_nmem (mem_image.2 ⟨⟨p - j.val, hlt⟩, mem_univ _, by dsimp only; omega⟩)
                  simp [hjp, bitExt, hgeL]
                · simp [hjp]
          _ = ∑ b : Fin L, ∑ j : Fin r, (sBit b j x).toNat * 2 ^ (b.val + j.val) :=
              Finset.sum_comm
      -- Define block values `U_k`, low/high parts `L_k, H_k`, carry-free digits `D_k, D_top`.
      let Ublk (k : Fin (M + 1)) (x : BitString n) : ℕ :=
        zDig k + ∑ q : Fin wBlk, tCol (k.val * wBlk + q.val) x * 2 ^ q.val
      have hUblk_lt : ∀ k x, Ublk k x < (r + 1) * R := by
        intro k x
        have hz_lt : zDig k ≤ R - 1 := by
          have := Nat.mod_lt (Z / R ^ k.val) (show 0 < R by omega)
          dsimp only [zDig]; omega
        have ht_le : ∀ p, tCol p x ≤ r := fun p => by
          calc tCol p x ≤ ∑ _j : Fin r, (1 : ℕ) := Finset.sum_le_sum fun j _ => by
                split_ifs
                · cases bitExt (p - j.val) j x <;> simp
                · simp
            _ = r := by simp
        have hsum_q : ∑ q : Fin wBlk, tCol (k.val * wBlk + q.val) x * 2 ^ q.val ≤
            r * (R - 1) := by
          calc ∑ q : Fin wBlk, tCol (k.val * wBlk + q.val) x * 2 ^ q.val
              ≤ ∑ q : Fin wBlk, r * 2 ^ q.val :=
                Finset.sum_le_sum fun q _ => Nat.mul_le_mul_right _ (ht_le _)
            _ = r * ∑ q : Fin wBlk, 2 ^ q.val := (Finset.mul_sum _ _ _).symm
            _ = r * (R - 1) := by
                congr 1
                have hgeom : ∑ q : Fin wBlk, 2 ^ q.val = 2 ^ wBlk - 1 := by
                  have := Nat.geomSum_eq (by decide : 2 ≤ 2) wBlk
                  simpa [Fin.sum_univ_eq_sum_range] using this
                exact hgeom
        dsimp only [Ublk]
        have : (R - 1) + r * (R - 1) = (r + 1) * (R - 1) := by ring
        have hlt2 : (r + 1) * (R - 1) < (r + 1) * R :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
      let Ldig (k : Fin (M + 1)) (x : BitString n) : ℕ := Ublk k x % R
      let Hdig (k : Fin (M + 1)) (x : BitString n) : ℕ := Ublk k x / R
      have hHdig_le : ∀ k x, Hdig k x ≤ r := fun k x => by
        have := hUblk_lt k x
        exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 this)
      let Ddig (k : Fin (M + 1)) (x : BitString n) : ℕ :=
        Ldig k x + if hk : k.val = 0 then 0 else Hdig ⟨k.val - 1, by omega⟩ x
      let Dtop (x : BitString n) : ℕ := Hdig (Fin.last M) x
      have hDdig_le : ∀ k x, Ddig k x ≤ 2 * R - 2 := fun k x => by
        have hL : Ldig k x ≤ R - 1 := by
          have := Nat.mod_lt (Ublk k x) (show 0 < R by omega)
          dsimp only [Ldig]; omega
        have hH : (if hk : k.val = 0 then 0 else Hdig ⟨k.val - 1, by omega⟩ x) ≤ R - 2 := by
          split_ifs
          · omega
          · exact (hHdig_le _ x).trans (by omega)
        dsimp only [Ddig]; omega
      -- Telescoping sum: `∑ Ddig k x * R^k + Dtop x * R^(M+1) = Z + ∑ i, W i * (y x i).toNat`.
      have htelescope : ∀ x : BitString n,
          (∑ k : Fin (M + 1), Ddig k x * R ^ k.val) + Dtop x * R ^ (M + 1) =
            Z + ∑ i : Fin n, W i * (y x i).toNat := by
        intro x
        have hU_sum : ∑ k : Fin (M + 1), Ublk k x * R ^ k.val =
            Z + ∑ i : Fin n, W i * (y x i).toNat := by
          dsimp only [Ublk]
          simp_rw [add_mul]
          rw [Finset.sum_add_distrib, hz_sum, ← htCol_sum x]
          congr 1
          have hblock : ∑ k : Fin (M + 1),
              (∑ q : Fin wBlk, tCol (k.val * wBlk + q.val) x * 2 ^ q.val) * R ^ k.val =
              ∑ k : Fin (M + 1), ∑ q : Fin wBlk,
                tCol (k.val * wBlk + q.val) x * 2 ^ (k.val * wBlk + q.val) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ => ?_
            dsimp only [R]; rw [← pow_mul, pow_add]; ring
          rw [hblock]
          let e : Fin (M + 1) × Fin wBlk ≃ Fin ((M + 1) * wBlk) := finProdFinEquiv
          rw [← Fintype.sum_prod_type', ← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp e]
          refine Finset.sum_congr rfl fun p _ => ?_
          have hidx : (e p).val = p.1.val * wBlk + p.2.val := by
            simp [e, finProdFinEquiv]; ring
          rw [hidx]
        rw [← hU_sum]
        have hsplit : ∑ k : Fin (M + 1), Ublk k x * R ^ k.val =
            (∑ k : Fin (M + 1), Ldig k x * R ^ k.val) +
              (∑ k : Fin (M + 1), Hdig k x * R ^ (k.val + 1)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hdm : Ublk k x = Ldig k x + R * Hdig k x := by
            have := Nat.div_add_mod (Ublk k x) R
            dsimp only [Ldig, Hdig]; omega
          rw [hdm, add_mul, pow_succ]; ring
        rw [hsplit]
        have hD_split : ∑ k : Fin (M + 1), Ddig k x * R ^ k.val =
            (∑ k : Fin (M + 1), Ldig k x * R ^ k.val) +
              ∑ k : Fin (M + 1), (if hk : k.val = 0 then 0 else
                Hdig ⟨k.val - 1, by omega⟩ x) * R ^ k.val := by
          dsimp only [Ddig]
          simp_rw [add_mul]
          exact Finset.sum_add_distrib
        rw [hD_split, add_assoc]
        congr 1
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, ↓reduceDIte, zero_mul, zero_add, Fin.val_succ,
          Nat.succ_ne_zero, Nat.add_sub_cancel, Dtop]
        symm
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        congr 1
      -- Combine with `baseR_carry_lookahead`:
      have hltf_cl : ∀ x : BitString n,
          ltfEval w t x = decide (1 ≤ Dtop x ∨
            ∃ b : Fin (M + 1), R ≤ Ddig b x ∧ ∀ k : Fin (M + 1), b < k → R - 1 ≤ Ddig k x) := by
        intro x
        rw [hltf_nonneg x, ← hT_eq, decide_eq_decide, Int.ofNat_le]
        have hiff : T ≤ ∑ i : Fin n, W i * (y x i).toNat ↔
            R ^ (M + 1) ≤ (∑ k : Fin (M + 1), Ddig k x * R ^ k.val) + Dtop x * R ^ (M + 1) := by
          rw [htelescope x]; dsimp only [Z]; omega
        rw [hiff, baseR_carry_lookahead hR2 (fun k => Ddig k x) (fun k => hDdig_le k x) (Dtop x)]
      -- Step 3: Build `OR`-rooted depth-`d` `AC⁰[m]` circuits for each literal `(b, j, pol)`.
      let LitKey := Fin L × Fin r × Bool
      let litEval (lk : LitKey) (x : BitString n) : Bool :=
        if lk.2.2 then !(sBit lk.1 lk.2.1 x) else sBit lk.1 lk.2.1 x
      -- Build an `OR`-rooted depth-`d` circuit on `n` inputs for each `lk : LitKey`.
      have hlit_ckt : ∀ lk : LitKey,
          ∃ (gBase : ℕ) (Pbase : Program Unbounded.extSignature n gBase)
            (orLine : Line Unbounded.extSignature n gBase),
            (∃ ar, orLine.op = .ac (.or ar)) ∧
            ((gBase + 1 : ℕ) : ℝ) ≤
              ((n + 3 : ℕ) : ℝ) + Real.exp (C4 * F) ∧
            (Program.gate Pbase orLine).wireDepthsWith extGateCost (.gate (Fin.last gBase)) ≤ d ∧
            ∀ x : BitString n,
              (Program.gate Pbase orLine).trace (Unbounded.extInterpretation (modGate m)) x
                (.gate (Fin.last gBase)) = litEval lk x := fun lk =>
        corollary5_lit_circuit hd4 hn hC4_pos hE_pos hT4 neg (Aset lk.1) lk.2.1.val lk.2.2
      -- Concatenate all `Pbase` programs across `lk : LitKey` (WITHOUT their `orLine` roots!).
      choose gLit PLit orLit horLit hszLit hdepLit hevLit using hlit_ckt
      let eLit : Fin (Fintype.card LitKey) ≃ LitKey := (Fintype.equivFinOfCardEq rfl).symm
      let gAll : ℕ := ∑ i : Fin (Fintype.card LitKey), gLit (eLit i)
      obtain ⟨Pall, embLit0, hall_tr0, hall_dep0⟩ :=
        exists_concatExtPrograms (fun i => gLit (eLit i)) (fun i => PLit (eLit i))
      let embLit (lk : LitKey) (w : Wire n (gLit lk)) : Wire n gAll :=
        embLit0 (eLit.symm lk) (cast (by rw [Equiv.apply_symm_apply]) w)
      have hall_tr : ∀ (extra : (ar : ℕ) → BooleanFunction ar) (x : BitString n)
          (lk : LitKey) (w : Wire n (gLit lk)),
          Pall.trace (Unbounded.extInterpretation extra) x (embLit lk w) =
            (PLit lk).trace (Unbounded.extInterpretation extra) x w := by
        intro extra x lk w
        dsimp only [embLit]
        rw [hall_tr0]
        have hcast : ∀ (lk' : LitKey) (h : lk' = lk)
            (heq : Wire n (gLit lk) = Wire n (gLit lk')),
            (PLit lk').trace (Unbounded.extInterpretation extra) x (cast heq w) =
              (PLit lk).trace (Unbounded.extInterpretation extra) x w := by
          rintro _ rfl _; rfl
        exact hcast _ (Equiv.apply_symm_apply eLit lk) _
      have hall_dep : ∀ (lk : LitKey) (w : Wire n (gLit lk)),
          Pall.wireDepthsWith extGateCost (embLit lk w) =
            (PLit lk).wireDepthsWith extGateCost w := by
        intro lk w
        dsimp only [embLit]
        rw [hall_dep0]
        have hcast : ∀ (lk' : LitKey) (h : lk' = lk)
            (heq : Wire n (gLit lk) = Wire n (gLit lk')),
            (PLit lk').wireDepthsWith extGateCost (cast heq w) =
              (PLit lk).wireDepthsWith extGateCost w := by
          rintro _ rfl _; rfl
        exact hcast _ (Equiv.apply_symm_apply eLit lk) _
      -- Helper: for any clause (list/finset of `LitKey`s), build a single merged `OR` line of
      -- depth `≤ d` over `Pall`!
      let mergedOrLine (cands : Finset LitKey) : Line Unbounded.extSignature n gAll :=
        let WireKey := Σ lk : {lk : LitKey // lk ∈ cands},
          Fin (Unbounded.extSignature.Arity (orLit lk.1).op)
        let ar := Fintype.card WireKey
        let e : Fin ar ≃ WireKey := (Fintype.equivFinOfCardEq rfl).symm
        ⟨.ac (.or ar), fun a =>
          embLit (e a).1.1 ((orLit (e a).1.1).wires (e a).2)⟩
      have hmerged_dep : ∀ cands : Finset LitKey,
          (mergedOrLine cands).depthWith extGateCost (Pall.wireDepthsWith extGateCost) ≤ d := by
        intro cands
        refine (line_depthWith_le _ _ (d - 1) fun a => ?_).trans
          (by simp [mergedOrLine]; omega)
        dsimp only [mergedOrLine]
        rw [hall_dep]
        let WireKey := Σ lk : {lk : LitKey // lk ∈ cands},
          Fin (Unbounded.extSignature.Arity (orLit lk.1).op)
        let e : Fin (Fintype.card WireKey) ≃ WireKey := (Fintype.equivFinOfCardEq rfl).symm
        set lk := (e a).1.1
        set u := (e a).2
        have hdep_lk := hdepLit lk
        obtain ⟨ar0, har0⟩ := horLit lk
        have hcost : extGateCost (orLit lk).op = 1 := by rw [har0]; rfl
        rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last,
          Line.depthWith_eq_sup, hcost] at hdep_lk
        have hle : (PLit lk).wireDepthsWith extGateCost ((orLit lk).wires u) ≤
            Finset.univ.sup fun u' => (PLit lk).wireDepthsWith extGateCost ((orLit lk).wires u') :=
          Finset.le_sup
            (f := fun u' => (PLit lk).wireDepthsWith extGateCost ((orLit lk).wires u')) (mem_univ u)
        have hle' : (PLit lk).wireDepthsWith extGateCost ((orLit lk).wires u) + 1 ≤ d :=
          (Nat.add_le_add_right hle 1).trans hdep_lk
        change (PLit lk).wireDepthsWith extGateCost ((orLit lk).wires u) ≤ d - 1
        omega
      have hor_eval : ∀ {g : ℕ} (P : Program Unbounded.extSignature n g)
          (l : Line Unbounded.extSignature n g) {ar : ℕ} (_hl : l.op = .ac (.or ar))
          (x : BitString n),
          (Program.gate P l).trace (Unbounded.extInterpretation (modGate m)) x
              (.gate (Fin.last g)) = true ↔
            ∃ u : Fin (Unbounded.extSignature.Arity l.op),
              P.trace (Unbounded.extInterpretation (modGate m)) x (l.wires u) = true := by
        intro g P l ar hl x
        cases l with
        | mk op wires =>
          dsimp only at hl; subst hl
          rw [Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last, Line.eval]
          simp [Unbounded.extInterpretation_ac, Unbounded.interpretation_or, Program.trace]
      have hmerged_eval : ∀ (cands : Finset LitKey) (x : BitString n),
          (mergedOrLine cands).eval (Unbounded.extInterpretation (modGate m)) x
            (Pall.eval (Unbounded.extInterpretation (modGate m)) x) =
          decide (∃ lk ∈ cands, litEval lk x = true) := by
        intro cands x
        simp only [mergedOrLine, Line.eval, Unbounded.extInterpretation_ac,
          Unbounded.interpretation_or]
        rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
        let WireKey := Σ lk : {lk : LitKey // lk ∈ cands},
          Fin (Unbounded.extSignature.Arity (orLit lk.1).op)
        let e : Fin (Fintype.card WireKey) ≃ WireKey := (Fintype.equivFinOfCardEq rfl).symm
        constructor
        · rintro ⟨a, ha⟩
          set lk := (e a).1.1
          set hlk := (e a).1.2
          set u := (e a).2
          have htr : (PLit lk).trace (Unbounded.extInterpretation (modGate m)) x
              ((orLit lk).wires u) = true :=
            (hall_tr (modGate m) x lk ((orLit lk).wires u)).symm.trans ha
          refine ⟨lk, hlk, ?_⟩
          obtain ⟨ar0, har0⟩ := horLit lk
          rw [← hevLit lk x, hor_eval (PLit lk) (orLit lk) har0 x]
          exact ⟨u, htr⟩
        · rintro ⟨lk, hlk, htrue⟩
          obtain ⟨ar0, har0⟩ := horLit lk
          rw [← hevLit lk x, hor_eval (PLit lk) (orLit lk) har0 x] at htrue
          obtain ⟨u, hu⟩ := htrue
          refine ⟨e.symm ⟨⟨lk, hlk⟩, u⟩, ?_⟩
          have hgoal : ∀ w : WireKey, w = ⟨⟨lk, hlk⟩, u⟩ →
              Pall.trace (Unbounded.extInterpretation (modGate m)) x
                (embLit w.1.1 ((orLit w.1.1).wires w.2)) = true := by
            rintro _ rfl
            exact (hall_tr (modGate m) x lk ((orLit lk).wires u)).trans hu
          exact hgoal _ (Equiv.apply_symm_apply e ⟨⟨lk, hlk⟩, u⟩)
      -- Step 4: Express each local digit predicate as a CNF over `LocalIdx := Bool × Fin wBlk × Fin
      -- r`.
      let LocalIdx := Bool × Fin wBlk × Fin r
      let localBitVal (k : Fin (M + 1)) (idx : LocalIdx) (x : BitString n) : Bool :=
        let blk : ℕ := if idx.1 then k.val else k.val - 1
        let p : ℕ := blk * wBlk + idx.2.1.val
        if (!idx.1 && k.val = 0) then false
        else if idx.2.2.val ≤ p then bitExt (p - idx.2.2.val) idx.2.2 x else false
      -- Reconstruct `Ddig k x` from any truth assignment `v : LocalIdx → Bool`!
      let evalUFrom (kval : ℕ) (sel : Bool) (v : LocalIdx → Bool) : ℕ :=
        (if hk : kval < M + 1 then zDig ⟨kval, hk⟩ else 0) +
          ∑ q : Fin wBlk, (∑ j : Fin r, (v (sel, q, j)).toNat) * 2 ^ q.val
      let evalDFrom (k : Fin (M + 1)) (v : LocalIdx → Bool) : ℕ :=
        (evalUFrom k.val true v) % R +
          if k.val = 0 then 0 else (evalUFrom (k.val - 1) false v) / R
      have hevalU_true : ∀ k x, evalUFrom k.val true (fun idx => localBitVal k idx x) =
        Ublk k x := by
        intro k x
        dsimp only [evalUFrom, Ublk]
        simp only [k.isLt, ↓reduceDIte]
        congr 1
        refine Finset.sum_congr rfl fun q _ => ?_
        congr 1
        dsimp only [tCol, localBitVal]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> rfl
      have hevalU_false : ∀ (k : Fin (M + 1)) (hk : k.val ≠ 0) (x : BitString n),
          evalUFrom (k.val - 1) false (fun idx => localBitVal k idx x) =
            Ublk ⟨k.val - 1, by omega⟩ x := by
        intro k hk x
        dsimp only [evalUFrom, Ublk]
        have hlt : k.val - 1 < M + 1 := by omega
        simp only [hlt, ↓reduceDIte]
        congr 1
        refine Finset.sum_congr rfl fun q _ => ?_
        congr 1
        dsimp only [tCol, localBitVal]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hcond : (!false && decide (k.val = 0)) = false := by simp [hk]
        simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq, hk, ↓reduceIte,
          Bool.false_eq_true]
        split_ifs <;> rfl
      have hevalD_eq : ∀ k x, evalDFrom k (fun idx => localBitVal k idx x) = Ddig k x := by
        intro k x
        dsimp only [evalDFrom, Ddig, Ldig, Hdig]
        rw [hevalU_true k x]
        split_ifs with hk
        · rfl
        · rw [hevalU_false k hk x]
      have hevalDtop_eq : ∀ x,
          (evalUFrom M true (fun idx => localBitVal (Fin.last M) idx x)) / R = Dtop x := fun x => by
        dsimp only [Dtop, Hdig]
        have := hevalU_true (Fin.last M) x
        simpa using congrArg (· / R) this
      -- Clause for `(k, a)` asserting `∃ idx, localBitVal k idx x ≠ a idx`.
      -- Note: if for some `idx`, `localBitVal k idx` is structurally constant `false` and `a idx =
      -- true`,
      -- the clause is automatically satisfied (not needed!). So we filter to nontrivial clauses!
      let activeIdx (k : Fin (M + 1)) (idx : LocalIdx) : Prop :=
        (idx.1 = true ∨ k.val ≠ 0) ∧
          idx.2.2.val ≤ (if idx.1 then k.val else k.val - 1) * wBlk + idx.2.1.val ∧
          (if idx.1 then k.val else k.val - 1) * wBlk + idx.2.1.val - idx.2.2.val < L
      let clauseLits (k : Fin (M + 1)) (a : LocalIdx → Bool) : Finset LitKey :=
        (Finset.univ.filter fun idx : LocalIdx => activeIdx k idx).attach.image fun idx =>
          let hact := (mem_filter.1 idx.2).2
          let blk := if idx.1.1 then k.val else k.val - 1
          let p := blk * wBlk + idx.1.2.1.val
          (⟨p - idx.1.2.2.val, hact.2.2⟩, idx.1.2.2, a idx.1)
      have hclause_eval : ∀ (k : Fin (M + 1)) (a : LocalIdx → Bool)
          (hvalid : ∀ idx, ¬ activeIdx k idx → a idx = false) (x : BitString n),
          (∃ lk ∈ clauseLits k a, litEval lk x = true) ↔
            (fun idx => localBitVal k idx x) ≠ a := by
        intro k a hvalid x
        have hloc_active : ∀ idx,
            localBitVal k idx x =
              if h : activeIdx k idx then
                sBit ⟨(if idx.1 then k.val else k.val - 1) * wBlk + idx.2.1.val - idx.2.2.val,
                  h.2.2⟩ idx.2.2 x
              else false := by
          intro idx
          have hcond_iff :
              (!idx.1 && decide (k.val = 0)) = false ↔ (idx.1 = true ∨ k.val ≠ 0) := by
            cases idx.1 <;> simp
          by_cases hact : activeIdx k idx
          · simp only [hact, ↓reduceDIte]
            dsimp only [localBitVal, bitExt]
            have hc : (!idx.1 && decide (k.val = 0)) = false := hcond_iff.2 hact.1
            simp only [hc, Bool.false_eq_true, ↓reduceIte, hact.2.1, hact.2.2, ↓reduceDIte]
          · simp only [hact, ↓reduceDIte]
            dsimp only [localBitVal, bitExt]
            by_cases hc : (!idx.1 && decide (k.val = 0)) = true
            · exact ite_eq_left hc
            · have h1 : idx.1 = true ∨ k.val ≠ 0 := hcond_iff.1 (Bool.eq_false_iff.2 hc)
              by_cases hle :
                  idx.2.2.val ≤ (if idx.1 then k.val else k.val - 1) * wBlk + idx.2.1.val
              · have hlt : ¬ ((if idx.1 then k.val else k.val - 1) * wBlk + idx.2.1.val -
                    idx.2.2.val < L) := fun h => hact ⟨h1, hle, h⟩
                rw [ite_eq_right hc, ite_eq_left hle]
                simp only [hlt, ↓reduceDIte]
              · exact (ite_eq_right hc).trans (ite_eq_right hle)
        constructor
        · rintro ⟨lk, hlk, htrue⟩ heq
          simp only [clauseLits, mem_image, mem_attach, true_and, Subtype.exists] at hlk
          obtain ⟨idx, hidx_mem, rfl⟩ := hlk
          have hact := (mem_filter.1 hidx_mem).2
          have hval : localBitVal k idx x = a idx := congrFun heq idx
          rw [hloc_active idx] at hval
          simp only [hact, ↓reduceDIte] at hval
          dsimp only [litEval] at htrue
          change (if a idx then !_ else _) = true at htrue
          rw [hval] at htrue
          cases ha : a idx <;> simp [ha] at htrue
        · intro hne
          have hex : ∃ idx, localBitVal k idx x ≠ a idx := by
            by_contra hall; push Not at hall; exact hne (funext hall)
          obtain ⟨idx, hidx⟩ := hex
          have hact : activeIdx k idx := by
            by_contra hnact
            have h1 := hloc_active idx
            simp only [hnact, ↓reduceDIte] at h1
            exact hidx (h1.trans (hvalid idx hnact).symm)
          refine ⟨(⟨(if idx.1 then k.val else k.val - 1) * wBlk + idx.2.1.val - idx.2.2.val,
              hact.2.2⟩, idx.2.2, a idx), ?_, ?_⟩
          · simp only [clauseLits, mem_image, mem_attach, true_and, Subtype.exists]
            exact ⟨idx, mem_filter.2 ⟨mem_univ idx, hact⟩, rfl⟩
          · have h1 := hloc_active idx
            simp only [hact, ↓reduceDIte] at h1
            have hval : sBit ⟨(if idx.1 then k.val else k.val - 1) * wBlk + idx.2.1.val -
                idx.2.2.val, hact.2.2⟩ idx.2.2 x ≠ a idx := by rwa [← h1]
            dsimp only [litEval]
            generalize sBit ⟨(if idx.1 then k.val else k.val - 1) * wBlk + idx.2.1.val -
              idx.2.2.val, hact.2.2⟩ idx.2.2 x = sv at hval ⊢
            cases ha : a idx <;> cases sv <;> simp [ha] at hval ⊢
      -- Build the single depth-`≤ d` clause layer over ALL `(k, a)` pairs!
      let ClauseIdx := Fin (M + 1) × (LocalIdx → Bool)
      let gClauses : ℕ := Fintype.card ClauseIdx
      let eCl : Fin gClauses ≃ ClauseIdx := (Fintype.equivFinOfCardEq rfl).symm
      let Pclauses : Program Unbounded.extSignature n (gAll + gClauses) :=
        addExtLayer Pall (fun c => mergedOrLine (clauseLits (eCl c).1 (eCl c).2)) gClauses le_rfl
      have hPcl_dep : ∀ c : Fin gClauses,
          Pclauses.wireDepthsWith extGateCost (.gate (Fin.natAdd gAll c)) ≤ d := by
        intro c
        rw [addExtLayer_wireDepthsWith_new]
        exact hmerged_dep _
      have hPcl_eval : ∀ (k : Fin (M + 1)) (a : LocalIdx → Bool) (x : BitString n),
          Pclauses.trace (Unbounded.extInterpretation (modGate m)) x
              (.gate (Fin.natAdd gAll (eCl.symm (k, a)))) =
            decide (∃ lk ∈ clauseLits k a, litEval lk x = true) := by
        intro k a x
        rw [addExtLayer_trace_new]
        have hpair : eCl (eCl.symm (k, a)) = (k, a) := Equiv.apply_symm_apply eCl (k, a)
        rw [hpair]
        exact hmerged_eval (clauseLits k a) x
      -- Step 5: Build the `M + 2` `AND` gates at depth `≤ d + 1`!
      let validAsgn (k : Fin (M + 1)) (a : LocalIdx → Bool) : Prop :=
        ∀ idx, ¬ activeIdx k idx → a idx = false
      let badTop : Finset ClauseIdx :=
        Finset.univ.filter fun ca =>
          ca.1 = Fin.last M ∧ validAsgn (Fin.last M) ca.2 ∧
            ¬ (1 ≤ (evalUFrom M true ca.2) / R)
      let badBranch (b : Fin (M + 1)) : Finset ClauseIdx :=
        Finset.univ.filter fun ca =>
          validAsgn ca.1 ca.2 ∧
            ((ca.1 = b ∧ ¬ (R ≤ evalDFrom b ca.2)) ∨
             (b < ca.1 ∧ ¬ (R - 1 ≤ evalDFrom ca.1 ca.2)))
      let andLineOf (S : Finset ClauseIdx) : Line Unbounded.extSignature n (gAll + gClauses) :=
        let eS : Fin #S ≃ {ca : ClauseIdx // ca ∈ S} :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
        ⟨.ac (.and #S), fun idx => Wire.gate (Fin.natAdd gAll (eCl.symm (eS idx).1))⟩
      let branchLines : Fin (M + 2) → Line Unbounded.extSignature n (gAll + gClauses) :=
        Fin.lastCases (andLineOf badTop) (fun b => andLineOf (badBranch b))
      let Pand : Program Unbounded.extSignature n (gAll + gClauses + (M + 2)) :=
        addExtLayer Pclauses branchLines (M + 2) le_rfl
      let topOr : Line Unbounded.extSignature n (gAll + gClauses + (M + 2)) :=
        ⟨.ac (.or (M + 2)), fun idx => Wire.gate (Fin.natAdd (gAll + gClauses) idx)⟩
      let Ckt : Circuit Unbounded.extSignature n 1 :=
        { size := gAll + gClauses + (M + 2) + 1, program := Program.gate Pand topOr,
          outputs := fun _ => Wire.gate (Fin.last _) }
      refine ⟨Ckt, ?_, ?_, fun x => ?_⟩
      · -- Size bound: `gAll + gClauses + (M + 2) + 1 ≤ exp(Ctot * F)`.
        have hgClauses : gClauses = (M + 1) * 2 ^ (2 * wBlk * r) := by
          dsimp only [gClauses, ClauseIdx, LocalIdx]
          rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
            Fintype.card_fin]
          ring_nf
        have hgAll : (gAll : ℝ) ≤ ((L * r * 2 : ℕ) : ℝ) *
            (((n + 3 : ℕ) : ℝ) + Real.exp (C4 * ((n : ℝ) ^ E * Real.log ((n + 2 : ℕ) : ℝ)))) := by
          have hcardLit : Fintype.card LitKey = L * r * 2 := by
            dsimp only [LitKey]
            rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
              Fintype.card_bool]; ring
          have hsum_eq : gAll = ∑ lk : LitKey, gLit lk := by
            dsimp only [gAll]; exact Equiv.sum_comp eLit gLit
          rw [hsum_eq, Nat.cast_sum]
          calc ∑ lk : LitKey, (gLit lk : ℝ)
              ≤ ∑ _lk : LitKey, (((n + 3 : ℕ) : ℝ) + Real.exp (C4 * F)) :=
                Finset.sum_le_sum fun lk _ => by
                  have h1 := hszLit lk
                  have h2 : (gLit lk : ℝ) ≤ ((gLit lk + 1 : ℕ) : ℝ) := by
                    exact_mod_cast Nat.le_succ _
                  linarith
            _ = (Fintype.card LitKey : ℝ) * (((n + 3 : ℕ) : ℝ) + Real.exp (C4 * F)) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            _ = ((L * r * 2 : ℕ) : ℝ) * (((n + 3 : ℕ) : ℝ) +
                  Real.exp (C4 * ((n : ℝ) ^ E * Real.log ((n + 2 : ℕ) : ℝ)))) := by
                rw [hcardLit]
        exact corollary5_size_bound hn hC4_pos hE_pos hE_le1 hL_poly rfl rfl rfl hgClauses hgAll
      · -- Depth bound: `≤ d + 2`.
        rw [Circuit.depthWith_le_iff]; intro _
        simp only [Ckt, Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last]
        refine (line_depthWith_le _ _ (d + 1) fun idx => ?_).trans
          (by simp [topOr])
        dsimp only [topOr, Pand]
        rw [addExtLayer_wireDepthsWith_new]
        refine Fin.lastCases ?_ (fun b => ?_) idx
        · simp only [branchLines, Fin.eta, Fin.lastCases_last]
          refine (line_depthWith_le _ _ d fun a => ?_).trans
            (by simp [andLineOf])
          exact hPcl_dep _
        · simp only [branchLines, Fin.eta, Fin.lastCases_castSucc]
          refine (line_depthWith_le _ _ d fun a => ?_).trans
            (by simp [andLineOf])
          exact hPcl_dep _
      · -- Correctness: `Ckt.eval ... x 0 = ltfEval w t x`.
        funext _
        dsimp only
        rw [hltf_cl x]
        simp only [Ckt, circuit_eval_apply, Program.trace_gateWire,
          Program.gateFunction, Program.eval_gate_last, Line.eval, topOr,
          Unbounded.extInterpretation_ac, Unbounded.interpretation_or]
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
        have hand_eval : ∀ S : Finset ClauseIdx,
            (andLineOf S).eval (Unbounded.extInterpretation (modGate m)) x
              (Pclauses.eval (Unbounded.extInterpretation (modGate m)) x) = true ↔
              ∀ ca ∈ S, ∃ lk ∈ clauseLits ca.1 ca.2, litEval lk x = true := by
          intro S
          simp only [andLineOf, Line.eval, Unbounded.extInterpretation_ac,
            Unbounded.interpretation_and, decide_eq_true_iff]
          let eS : Fin #S ≃ {ca : ClauseIdx // ca ∈ S} :=
            (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
          constructor
          · intro hall ca hca
            have h1 := hall (eS.symm ⟨ca, hca⟩)
            change Pclauses.trace (Unbounded.extInterpretation (modGate m)) x
              (.gate (Fin.natAdd gAll (eCl.symm (eS (eS.symm ⟨ca, hca⟩)).1))) = true at h1
            rw [Equiv.apply_symm_apply, hPcl_eval, decide_eq_true_iff] at h1
            exact h1
          · intro hall idx
            change Pclauses.trace (Unbounded.extInterpretation (modGate m)) x
              (.gate (Fin.natAdd gAll (eCl.symm (eS idx).1))) = true
            rw [hPcl_eval, decide_eq_true_iff]
            exact hall (eS idx).1 (eS idx).2
        have hloc_valid : ∀ k, validAsgn k (fun idx => localBitVal k idx x) := by
          intro k idx hnact
          have hcond_iff :
              (!idx.1 && decide (k.val = 0)) = false ↔ (idx.1 = true ∨ k.val ≠ 0) := by
            cases idx.1 <;> simp
          dsimp only [localBitVal, bitExt]
          by_cases hc : (!idx.1 && decide (k.val = 0)) = true
          · exact ite_eq_left hc
          · have h1 : idx.1 = true ∨ k.val ≠ 0 := hcond_iff.1 (Bool.eq_false_iff.2 hc)
            by_cases hle :
                idx.2.2.val ≤ (if idx.1 then k.val else k.val - 1) * wBlk + idx.2.1.val
            · have hlt : ¬ ((if idx.1 then k.val else k.val - 1) * wBlk + idx.2.1.val -
                  idx.2.2.val < L) := fun h => hnact ⟨h1, hle, h⟩
              rw [ite_eq_right hc, ite_eq_left hle]
              simp only [hlt, ↓reduceDIte]
            · exact (ite_eq_right hc).trans (ite_eq_right hle)
        have htop_iff : (andLineOf badTop).eval (Unbounded.extInterpretation (modGate m)) x
            (Pclauses.eval (Unbounded.extInterpretation (modGate m)) x) = true ↔
            1 ≤ Dtop x := by
          rw [hand_eval]
          constructor
          · intro hall
            by_contra hlt
            have hmem : (Fin.last M, fun idx => localBitVal (Fin.last M) idx x) ∈ badTop := by
              refine mem_filter.2 ⟨mem_univ _, rfl, hloc_valid (Fin.last M), ?_⟩
              rwa [hevalDtop_eq x]
            have hcl := hall _ hmem
            rw [hclause_eval (Fin.last M) _ (hloc_valid (Fin.last M)) x] at hcl
            exact hcl rfl
          · intro h1 ca hca
            obtain ⟨_, hca1, hval, hnot⟩ := mem_filter.1 hca
            rw [hclause_eval ca.1 ca.2 (hca1 ▸ hval) x]
            intro heq
            apply hnot
            rw [← hevalDtop_eq x] at h1
            have h2 : ca.2 = fun idx => localBitVal (Fin.last M) idx x := by
              rw [← heq, hca1]
            rwa [h2]
        have hbr_iff : ∀ b : Fin (M + 1),
            (andLineOf (badBranch b)).eval (Unbounded.extInterpretation (modGate m)) x
              (Pclauses.eval (Unbounded.extInterpretation (modGate m)) x) = true ↔
            R ≤ Ddig b x ∧ ∀ k : Fin (M + 1), b < k → R - 1 ≤ Ddig k x := by
          intro b
          rw [hand_eval]
          constructor
          · intro hall
            refine ⟨?_, fun k hk => ?_⟩
            · by_contra hnot
              have hmem : (b, fun idx => localBitVal b idx x) ∈ badBranch b := by
                refine mem_filter.2 ⟨mem_univ _, hloc_valid b, Or.inl ⟨rfl, ?_⟩⟩
                rwa [hevalD_eq b x]
              have hcl := hall _ hmem
              rw [hclause_eval b _ (hloc_valid b) x] at hcl
              exact hcl rfl
            · by_contra hnot
              have hmem : (k, fun idx => localBitVal k idx x) ∈ badBranch b := by
                refine mem_filter.2 ⟨mem_univ _, hloc_valid k, Or.inr ⟨hk, ?_⟩⟩
                rwa [hevalD_eq k x]
              have hcl := hall _ hmem
              rw [hclause_eval k _ (hloc_valid k) x] at hcl
              exact hcl rfl
          · rintro ⟨hb, hgt⟩ ca hca
            obtain ⟨_, hval, hdisj⟩ := mem_filter.1 hca
            rw [hclause_eval ca.1 ca.2 hval x]
            intro heq
            rcases hdisj with ⟨rfl, hnot⟩ | ⟨hlt, hnot⟩
            · apply hnot
              rw [← heq, hevalD_eq ca.1 x]; exact hb
            · apply hnot
              rw [← heq, hevalD_eq ca.1 x]; exact hgt ca.1 hlt
        constructor
        · rintro ⟨idx, hidx⟩
          change Pand.trace (Unbounded.extInterpretation (modGate m)) x
            (.gate (Fin.natAdd (gAll + gClauses) idx)) = true at hidx
          rw [addExtLayer_trace_new] at hidx
          refine Fin.lastCases ?_ (fun b => ?_) idx hidx
          · intro h; simp only [branchLines, Fin.eta, Fin.lastCases_last] at h
            exact Or.inl (htop_iff.1 h)
          · intro h; simp only [branchLines, Fin.eta, Fin.lastCases_castSucc] at h
            exact Or.inr ⟨b, (hbr_iff b).1 h⟩
        · rintro (h1 | ⟨b, hb⟩)
          · refine ⟨Fin.last (M + 1), ?_⟩
            change Pand.trace (Unbounded.extInterpretation (modGate m)) x
              (.gate (Fin.natAdd (gAll + gClauses) (Fin.last (M + 1)))) = true
            rw [addExtLayer_trace_new]
            simp only [branchLines, Fin.eta, Fin.lastCases_last]
            exact htop_iff.2 h1
          · refine ⟨b.castSucc, ?_⟩
            change Pand.trace (Unbounded.extInterpretation (modGate m)) x
              (.gate (Fin.natAdd (gAll + gClauses) b.castSucc)) = true
            rw [addExtLayer_trace_new]
            simp only [branchLines, Fin.eta, Fin.lastCases_castSucc]
            exact (hbr_iff b).2 hb

/-! ### Part 5: Corollary 6 — Bounded-Fan-In `TC⁰` Simulation by `AC⁰[m]` -/

/-- Unbounded-fan-in `MAJORITY` gate: `true` iff at least half of the inputs are `true`
(`ar ≤ 2 * BitString.weight x`). -/
@[expose] def majGate (ar : ℕ) : BooleanFunction ar :=
  fun x => decide (ar ≤ 2 * BitString.weight x)

/-- Maximum gate fan-in (arity) of a `Program Unbounded.extSignature n g`. -/
@[expose] def maxFaninExt : ∀ {n g : ℕ}, Program Unbounded.extSignature n g → ℕ
  | _, _, .empty => 0
  | _, _, .gate p line => max (maxFaninExt p) (Unbounded.extSignature.Arity line.op)

/-- **Corollary 6**: For every good modulus `m` with prime-factor set `Q` (`r = #Q ≥ 1`) and every
depth `d ≥ 4` with `d % 3 = 1`, there is a constant `C > 0` (depending only on `m, Q, d`) such
that every `TC⁰` circuit `Ckt` (`majGate`) on `n` inputs of `extGateCost`-depth `≤ e` and maximum
gate fan-in `≤ s` (`1 ≤ s`) is simulated by an `AC⁰[m]` circuit `Ckt'` of `extGateCost`-depth
`≤ d * e` and size
`≤ Ckt.size * exp(C * s ^ (3 / ((r + 3) * (d - 1) - 3)) * log (s + 2))`. -/
theorem corollary6_tc0_bounded_fanin_simulation {m : ℕ} {Q : Finset ℕ}
    (hgood : IsGoodModulus m Q) {d : ℕ} (hd4 : 4 ≤ d) (hmod : d % 3 = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n e s : ℕ} (_hs : 1 ≤ s) (Ckt : Circuit Unbounded.extSignature n 1),
      Ckt.depthWith extGateCost ≤ e →
      maxFaninExt Ckt.program ≤ s →
      ∃ Ckt' : Circuit Unbounded.extSignature n 1,
        (Ckt'.size : ℝ) ≤ (Ckt.size : ℝ) *
          Real.exp (C * (s : ℝ) ^ ((3 : ℝ) / (((#Q + 3) * (d - 1) - 3 : ℕ) : ℝ)) *
            Real.log ((s + 2 : ℕ) : ℝ)) ∧
        Ckt'.depthWith extGateCost ≤ d * e ∧
        ∀ x : BitString n,
          Ckt'.eval (Unbounded.extInterpretation (modGate m)) x =
            Ckt.eval (Unbounded.extInterpretation majGate) x := by
  obtain ⟨C4, hC4_pos, hT4⟩ := theorem4_ac0_good_modulus_symmetric hgood hd4 hmod
  let rQ : ℕ := #Q
  have hrQ1 : 1 ≤ rQ := Finset.Nonempty.card_pos hgood.1
  let E : ℝ := (3 : ℝ) / (((rQ + 3) * (d - 1) - 3 : ℕ) : ℝ)
  have h43 : 4 * 3 ≤ (rQ + 3) * (d - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hdenom_pos : 0 < (rQ + 3) * (d - 1) - 3 := by omega
  have hE_pos : 0 < E := by
    have : (0 : ℝ) < (((rQ + 3) * (d - 1) - 3 : ℕ) : ℝ) := by exact_mod_cast hdenom_pos
    positivity
  refine ⟨C4 + 1, by positivity, fun {n e s} hs Ckt hdep hfan => ?_⟩
  let Smax : ℕ := Nat.ceil (Real.exp (C4 * (s : ℝ) ^ E * Real.log ((s + 2 : ℕ) : ℝ)))
  have hSmax_ge : Real.exp (C4 * (s : ℝ) ^ E * Real.log ((s + 2 : ℕ) : ℝ)) ≤ (Smax : ℝ) :=
    Nat.le_ceil _
  have hSmax_ge1 : 1 ≤ Smax := by
    have hlog_nn : 0 ≤ Real.log ((s + 2 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ s + 2 by omega))
    have : (1 : ℝ) ≤ (Smax : ℝ) := (Real.one_le_exp (by positivity)).trans hSmax_ge
    exact_mod_cast this
  have hSmax_le : (Smax : ℝ) ≤
      Real.exp ((C4 + 1) * (s : ℝ) ^ E * Real.log ((s + 2 : ℕ) : ℝ)) := by
    have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hrpow_ge1 : (1 : ℝ) ≤ (s : ℝ) ^ E := Real.one_le_rpow hs_ge1 hE_pos.le
    have hlog_ge1 : (1 : ℝ) ≤ Real.log ((s + 2 : ℕ) : ℝ) := by
      have h3 : (3 : ℝ) ≤ ((s + 2 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ s + 2 by omega)
      have he : Real.exp 1 ≤ ((s + 2 : ℕ) : ℝ) := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log ((s + 2 : ℕ) : ℝ) := Real.log_le_log (Real.exp_pos 1) he
    have hF1 : 1 ≤ (s : ℝ) ^ E * Real.log ((s + 2 : ℕ) : ℝ) :=
      one_le_mul_of_one_le_of_one_le hrpow_ge1 hlog_ge1
    have h1 : (1 : ℝ) ≤ Real.exp (C4 * (s : ℝ) ^ E * Real.log ((s + 2 : ℕ) : ℝ)) :=
      Real.one_le_exp (by positivity)
    have h2 : (2 : ℝ) ≤ Real.exp ((s : ℝ) ^ E * Real.log ((s + 2 : ℕ) : ℝ)) := by
      linarith [Real.add_one_le_exp ((s : ℝ) ^ E * Real.log ((s + 2 : ℕ) : ℝ))]
    calc (Smax : ℝ)
        ≤ Real.exp (C4 * (s : ℝ) ^ E * Real.log ((s + 2 : ℕ) : ℝ)) + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ 2 * Real.exp (C4 * (s : ℝ) ^ E * Real.log ((s + 2 : ℕ) : ℝ)) := by linarith
      _ ≤ Real.exp ((s : ℝ) ^ E * Real.log ((s + 2 : ℕ) : ℝ)) *
            Real.exp (C4 * (s : ℝ) ^ E * Real.log ((s + 2 : ℕ) : ℝ)) := by gcongr
      _ = Real.exp ((C4 + 1) * (s : ℝ) ^ E * Real.log ((s + 2 : ℕ) : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
  -- Helper: any single gate `op` of arity `≤ s` has an `AC⁰[m]` circuit of size `≤ Smax` and
  -- depth `≤ d * extGateCost op`.
  have hgate_sim : ∀ (op : Unbounded.ExtOp), Unbounded.extSignature.Arity op ≤ s →
      ∃ Cg : Circuit Unbounded.extSignature (Unbounded.extSignature.Arity op) 1,
        Cg.size ≤ Smax ∧
        Cg.depthWith extGateCost ≤ d * extGateCost op ∧
        Cg.Computes (Unbounded.extInterpretation (modGate m))
          (fun z _ => Unbounded.extInterpretation majGate op z) := by
    intro op har_le
    cases op with
    | ac acOp =>
      let Cg : Circuit Unbounded.extSignature acOp.arity 1 :=
        { size := 1,
          program := Program.gate Program.empty ⟨.ac acOp, Wire.input⟩,
          outputs := fun _ => Wire.gate (Fin.last 0) }
      refine ⟨Cg, hSmax_ge1, ?_, fun z => ?_⟩
      · rw [Circuit.depthWith_le_iff]; intro _
        simp only [Cg, Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last]
        refine (line_depthWith_le _ _ 0 fun _ => ?_).trans ?_
        · simp [Program.wireDepthsWith_input]
        · cases acOp <;> simp <;> omega
      · funext _
        simp only [Cg, circuit_eval_apply, Program.trace_gateWire,
          Program.gateFunction]
        rw [Program.eval_gate_last]
        simp [Line.eval, Unbounded.extInterpretation_ac]
        congr 1
    | gate ar =>
      by_cases har0 : ar = 0
      · subst har0
        let Cg : Circuit Unbounded.extSignature 0 1 :=
          { size := 1,
            program := Program.gate Program.empty ⟨.ac (.and 0), Fin.elim0⟩,
            outputs := fun _ => Wire.gate (Fin.last 0) }
        refine ⟨Cg, hSmax_ge1, ?_, fun z => ?_⟩
        · rw [Circuit.depthWith_le_iff]; intro _
          simp only [Cg, Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last]
          exact (line_depthWith_le _ _ 0 fun a => a.elim0).trans (by simp; omega)
        · funext _
          simp only [Cg, circuit_eval_apply, Program.trace_gateWire,
            Program.gateFunction]
          rw [Program.eval_gate_last]
          simp [Line.eval, Unbounded.extInterpretation_ac, Unbounded.interpretation_and,
            Unbounded.extInterpretation_gate, majGate]
      · have har1 : 1 ≤ ar := Nat.pos_of_ne_zero har0
        have hmaj_sym : BooleanFunction.IsSymmetric (majGate ar) :=
          fun _ _ hxy => by simp [majGate, hxy]
        obtain ⟨Cg, hCgsz, hCgdep, hCgcomp⟩ := hT4 ar har1 (majGate ar) hmaj_sym
        have hsz_le : Cg.size ≤ Smax := by
          have har_s : ar ≤ s := har_le
          have hle_exp : (Cg.size : ℝ) ≤ (Smax : ℝ) := by
            have har_r : (ar : ℝ) ≤ (s : ℝ) := by exact_mod_cast har_s
            have har2_r : ((ar + 2 : ℕ) : ℝ) ≤ ((s + 2 : ℕ) : ℝ) := by
              exact_mod_cast (show ar + 2 ≤ s + 2 by omega)
            have h1 : (ar : ℝ) ^ E ≤ (s : ℝ) ^ E :=
              Real.rpow_le_rpow (by positivity) har_r hE_pos.le
            have h2 : Real.log ((ar + 2 : ℕ) : ℝ) ≤ Real.log ((s + 2 : ℕ) : ℝ) :=
              Real.log_le_log (by positivity) har2_r
            have h3 : 0 ≤ Real.log ((ar + 2 : ℕ) : ℝ) :=
              Real.log_nonneg (by exact_mod_cast (show 1 ≤ ar + 2 by omega))
            have hprod : C4 * (ar : ℝ) ^ E * Real.log ((ar + 2 : ℕ) : ℝ) ≤
                C4 * (s : ℝ) ^ E * Real.log ((s + 2 : ℕ) : ℝ) := by
              rw [mul_assoc, mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 h3 (by positivity)) hC4_pos.le
            exact (hCgsz.trans (Real.exp_le_exp.2 hprod)).trans hSmax_ge
          exact_mod_cast hle_exp
        refine ⟨Cg, hsz_le, by simpa using hCgdep, fun z => ?_⟩
        funext i
        simpa [Unbounded.extInterpretation_gate] using congrFun (hCgcomp z) i
  -- Induct on `P : Program Unbounded.extSignature n g`.
  have hsim_prog : ∀ {g : ℕ} (P : Program Unbounded.extSignature n g),
      maxFaninExt P ≤ s →
      ∃ (g' : ℕ) (P' : Program Unbounded.extSignature n g')
        (wMap : Wire n g → Wire n g'),
        g' ≤ g * Smax ∧
        (∀ w, P'.wireDepthsWith extGateCost (wMap w) ≤ d * P.wireDepthsWith extGateCost w) ∧
        ∀ x w, P'.trace (Unbounded.extInterpretation (modGate m)) x (wMap w) =
          P.trace (Unbounded.extInterpretation majGate) x w := by
    intro g P
    induction P with
    | empty =>
      intro _
      refine ⟨0, Program.empty, id, by simp, fun w => by cases w with
        | input i => simp [Program.wireDepthsWith_input]
        | gate j => exact j.elim0, fun x w => by cases w with
        | input i => rfl
        | gate j => exact j.elim0⟩
    | @gate g0 q line ih =>
      intro hfan_g
      dsimp only [maxFaninExt] at hfan_g
      obtain ⟨g', P', wMap, hg', hdep', htr'⟩ := ih (le_trans (le_max_left _ _) hfan_g)
      obtain ⟨Cg, hCgsz, hCgdep, hCgcomp⟩ := hgate_sim line.op (le_trans (le_max_right _ _) hfan_g)
      let inMap : Fin (Unbounded.extSignature.Arity line.op) → Wire n g' :=
        fun a => wMap (line.wires a)
      let P'' : Program Unbounded.extSignature n (g' + Cg.size) :=
        substExtProgram P' inMap Cg.program
      let wMap' : Wire n (g0 + 1) → Wire n (g' + Cg.size)
        | .input i => (wMap (.input i)).castAdd Cg.size
        | .gate j => Fin.lastCases (substExtWire inMap (Cg.outputs 0))
            (fun j' => (wMap (.gate j')).castAdd Cg.size) j
      refine ⟨g' + Cg.size, P'', wMap', by nlinarith, fun w => ?_, fun x w => ?_⟩
      · cases w with
        | input i =>
          dsimp only [wMap']
          rw [substExtProgram_wireDepth_old, Program.wireDepthsWith_input]
          exact (hdep' (.input i)).trans (by simp [Program.wireDepthsWith_input])
        | gate j =>
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp only [wMap', Fin.lastCases_last]
            let D0 := d * Finset.univ.sup fun a => q.wireDepthsWith extGateCost (line.wires a)
            have hin_dep : ∀ a, P'.wireDepthsWith extGateCost (inMap a) ≤ D0 := fun a => by
              refine (hdep' (line.wires a)).trans ?_
              exact Nat.mul_le_mul_left d (Finset.le_sup
                (f := fun a' => q.wireDepthsWith extGateCost (line.wires a')) (mem_univ a))
            have h1 := substExtProgram_wireDepth P' inMap D0 hin_dep Cg.program (Cg.outputs 0)
            have h2 : Cg.program.wireDepthsWith extGateCost (Cg.outputs 0) ≤
                d * extGateCost line.op :=
              (Cg.wireDepthsWith_outputs_le_depthWith extGateCost 0).trans hCgdep
            rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last,
              Line.depthWith_eq_sup, mul_add]
            exact h1.trans (Nat.add_le_add_left h2 D0)
          · simp only [wMap', Fin.lastCases_castSucc]
            rw [substExtProgram_wireDepth_old]
            have hcs : (Wire.gate j'.castSucc : Wire n (g0 + 1)) = (Wire.gate j').castSucc := rfl
            rw [hcs, Program.wireDepthsWith_gate_castSucc]
            exact hdep' (.gate j')
      · cases w with
        | input i =>
          dsimp only [wMap']
          rw [substExtProgram_trace_old]
          exact htr' x (.input i)
        | gate j =>
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp only [wMap', Fin.lastCases_last]
            rw [substExtProgram_trace]
            have hev := congrFun (hCgcomp (fun a =>
              P'.trace (Unbounded.extInterpretation (modGate m)) x (inMap a))) 0
            dsimp only at hev
            change Cg.eval (Unbounded.extInterpretation (modGate m)) _ 0 = _
            rw [hev, Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last,
              Line.eval]
            congr 1; funext a
            exact htr' x (line.wires a)
          · simp only [wMap', Fin.lastCases_castSucc]
            rw [substExtProgram_trace_old]
            have hcs : (Wire.gate j'.castSucc : Wire n (g0 + 1)) = (Wire.gate j').castSucc := rfl
            rw [hcs, Program.trace_gate_castSucc]
            exact htr' x (.gate j')
  obtain ⟨g', P', wMap, hg', hdep', htr'⟩ := hsim_prog Ckt.program hfan
  refine ⟨{ size := g', program := P', outputs := fun i => wMap (Ckt.outputs i) },
    ?_, ?_, fun x => ?_⟩
  · calc (g' : ℝ) ≤ ((Ckt.size * Smax : ℕ) : ℝ) := by exact_mod_cast hg'
      _ = (Ckt.size : ℝ) * (Smax : ℝ) := by push_cast; ring
      _ ≤ (Ckt.size : ℝ) *
            Real.exp ((C4 + 1) * (s : ℝ) ^ E * Real.log ((s + 2 : ℕ) : ℝ)) := by gcongr
  · rw [Circuit.depthWith_le_iff]; intro i
    exact (hdep' (Ckt.outputs i)).trans (Nat.mul_le_mul_left d
      ((Ckt.wireDepthsWith_outputs_le_depthWith extGateCost i).trans hdep))
  · funext i
    exact htr' x (Ckt.outputs i)

end Papers.lipics_itcs_2022_38
