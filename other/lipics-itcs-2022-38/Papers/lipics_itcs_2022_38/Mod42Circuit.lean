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

public import Papers.lipics_itcs_2022_38.ArithmeticToACC0
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# AC⁰[42] Circuits for Modular Divisibility (Theorem 22)

This module proves **Theorem 22** (`theorem22_ac0_42_mod_m`) from Section 4 of
*Smaller ACC0 Circuits for Symmetric Functions*: for `6 ∣ d`, `α ∈ (0, 1]`, and
`m = 2^s * 3^t * 7^u` with `s = ⌈3α log₂ n / 7⌉`, `t = ⌈2α log₃ n / 7⌉`, `u = ⌈2α log₇ n / 7⌉`,
there is an `AND`-rooted `AC⁰[42]` circuit of `extGateCost`-depth `≤ d + 1` and size
`exp(O_d(n^{6α/(7d)} * log (n + 2)))` testing divisibility by `m`.
-/

public section

namespace Papers.lipics_itcs_2022_38

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Theorem 22: `AC⁰[42]` Circuits for `MOD_m` (`m = 2^s 3^t 7^u`) -/

/-- **Theorem 22**: Let `d ≥ 6` be a multiple of `6` and `α ∈ (0, 1]`. For every `n ≥ 1`, setting
`s := ⌈3α log₂ n / 7⌉`, `t := ⌈2α log₃ n / 7⌉`, `u := ⌈2α log₇ n / 7⌉`, and
`m := 2 ^ s * 3 ^ t * 7 ^ u`, there is an `AC⁰[42]` circuit of `extGateCost`-depth `≤ d + 1`
with an `AND` gate at the output and size `≤ exp(C * n ^ (6α / (7d)) * log (n + 2))` computing
divisibility by `m` (`decide (BitString.weight x % m = 0)`). -/
theorem theorem22_ac0_42_mod_m {d : ℕ} (hd6 : 6 ≤ d) (hdvd : 6 ∣ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ), 0 < α → α ≤ 1 → ∀ (n : ℕ), 1 ≤ n →
      let s := Nat.ceil (3 * α * Real.logb 2 (n : ℝ) / 7)
      let t := Nat.ceil (2 * α * Real.logb 3 (n : ℝ) / 7)
      let u := Nat.ceil (2 * α * Real.logb 7 (n : ℝ) / 7)
      let m := 2 ^ s * 3 ^ t * 7 ^ u
      ∃ (gBase : ℕ) (base : Program Unbounded.extSignature n gBase)
        (andLine : Line Unbounded.extSignature n gBase),
        (∃ ar, andLine.op = .ac (.and ar)) ∧
        ((gBase + 1 : ℕ) : ℝ) ≤
          Real.exp (C * (n : ℝ) ^ (6 * α / (7 * (d : ℝ))) * Real.log ((n + 2 : ℕ) : ℝ)) ∧
        ({ size := gBase + 1, program := Program.gate base andLine,
           outputs := fun _ : Fin 1 => Wire.gate (Fin.last gBase) } :
          Circuit Unbounded.extSignature n 1).depthWith extGateCost ≤ d + 1 ∧
        ({ size := gBase + 1, program := Program.gate base andLine,
           outputs := fun _ : Fin 1 => Wire.gate (Fin.last gBase) } :
          Circuit Unbounded.extSignature n 1).Computes
          (Unbounded.extInterpretation (modGate 42))
          (fun x _ => decide (BitString.weight x % m = 0)) := by
  obtain ⟨C2, hC2_pos, hL13_2⟩ :=
    lemma13_esymm_arithmetic_circuit 2 Nat.prime_two (d / 2) (by omega)
  obtain ⟨C3, hC3_pos, hL13_3⟩ :=
    lemma13_esymm_arithmetic_circuit 3 Nat.prime_three (d / 3) (by omega)
  obtain ⟨C7, hC7_pos, hL13_7⟩ :=
    lemma13_esymm_arithmetic_circuit 7 (by decide) (d / 3) (by omega)
  let Cmax := max C2 (max C3 C7)
  have hCmax_pos : 0 < Cmax := lt_of_lt_of_le hC2_pos (le_max_left _ _)
  -- Choose `C := Cmax + 42 * d + 95` (depends only on `d`!).
  let CdigBound : ℝ := Cmax + 42 * (d : ℝ) + 85
  have hCdig_pos : 0 < CdigBound := by positivity
  refine ⟨CdigBound + 10, by positivity, fun α hα_pos hα_le n hn => ?_⟩
  let s := Nat.ceil (3 * α * Real.logb 2 (n : ℝ) / 7)
  let t := Nat.ceil (2 * α * Real.logb 3 (n : ℝ) / 7)
  let u := Nat.ceil (2 * α * Real.logb 7 (n : ℝ) / 7)
  let m := 2 ^ s * 3 ^ t * 7 ^ u
  let interp42 := Unbounded.extInterpretation (modGate 42)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_ge1 : (1 : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) := by
    have h3 : (3 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ n + 2 by omega)
    have he : Real.exp 1 ≤ ((n + 2 : ℕ) : ℝ) := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((n + 2 : ℕ) : ℝ) := Real.log_le_log (Real.exp_pos 1) he
  have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (6 * α / (7 * (d : ℝ))) :=
    Real.one_le_rpow hn_ge1 (by positivity)
  let F : ℝ := (n : ℝ) ^ (6 * α / (7 * (d : ℝ))) * Real.log ((n + 2 : ℕ) : ℝ)
  have hF_ge1 : (1 : ℝ) ≤ F := one_le_mul_of_one_le_of_one_le hrpow_ge1 hlog_ge1
  have hlin_to_exp : ∀ (A : ℝ), (0 : ℝ) ≤ A → A ≤ Real.exp (A * F) := by
    intro A hA
    have h1 : A ≤ A * F := le_mul_of_one_le_right hA hF_ge1
    have h2 : A * F ≤ Real.exp (A * F) := by linarith [Real.add_one_le_exp (A * F)]
    exact h1.trans h2
  -- Build one `AC⁰[42]` circuit of depth `≤ d` for each digit index in `Fin (s + t + u)`.
  have hdigit : ∀ idx : Fin (s + t + u),
      ∃ (Ckt : Circuit Unbounded.extSignature n 1),
        (Ckt.size : ℝ) ≤ Real.exp (CdigBound * F) ∧
        Ckt.depthWith extGateCost ≤ d ∧
        ∀ x : BitString n, Ckt.eval interp42 x 0 =
          if h1 : idx.val < s then
            decide ((BitString.weight x / 2 ^ idx.val) % 2 = 0)
          else if h2 : idx.val < s + t then
            decide ((BitString.weight x / 3 ^ (idx.val - s)) % 3 = 0)
          else
            decide ((BitString.weight x / 7 ^ (idx.val - s - t)) % 7 = 0) := by
    have h1_le_exp : (1 : ℝ) ≤ Real.exp (Cmax * F) := Real.one_le_exp (by positivity)
    have hcomb_bound : ∀ (sz CarSz : ℕ), sz ≤ 42 * CarSz + 42 * d + 43 →
        (CarSz : ℝ) ≤ Real.exp (Cmax * F) → (sz : ℝ) ≤ Real.exp (CdigBound * F) := by
      intro sz CarSz hsz_nat hCar_exp
      have hcoef_le : (42 * (d : ℝ) + 85) ≤ Real.exp ((42 * (d : ℝ) + 85) * F) :=
        hlin_to_exp (42 * (d : ℝ) + 85) (by positivity)
      calc (sz : ℝ) ≤ 42 * (CarSz : ℝ) + (42 * (d : ℝ) + 43) := by exact_mod_cast hsz_nat
        _ ≤ (42 * (d : ℝ) + 85) * Real.exp (Cmax * F) := by nlinarith
        _ ≤ Real.exp ((42 * (d : ℝ) + 85) * F) * Real.exp (Cmax * F) := by gcongr
        _ = Real.exp (CdigBound * F) := by
            rw [← Real.exp_add]; congr 1; dsimp only [CdigBound]; ring
    intro idx
    by_cases h1 : idx.val < s
    · -- Base-2 digit `a = idx.val < s`: Lemma 13 (`p = 2, h = d/2`) +
      -- `arith_to_ac0mod_two (mult := 21)`.
      let a := idx.val
      obtain ⟨Car, hszAr, hevAr⟩ := hL13_2 n (2 ^ a)
      obtain ⟨C', hsz', hdep', hcomp'⟩ :=
        arith_to_ac0mod_two (mult := 21) hn (by omega) (by omega) Car
      -- Negate the output wire (cost `0` in `extGateCost`) so `true` iff `e_{2^a} = 0 mod 2`.
      let Pneg := Program.gate C'.program ⟨.ac .not, fun _ => C'.outputs 0⟩
      let Cneg : Circuit Unbounded.extSignature n 1 :=
        { size := C'.size + 1, program := Pneg, outputs := fun _ => Wire.gate (Fin.last C'.size) }
      refine ⟨Cneg, ?_, ?_, fun x => ?_⟩
      · -- Size bound for `p = 2`.
        have h2a_le : ((2 ^ a : ℕ) : ℝ) ≤ (n : ℝ) ^ (3 * α / 7) := by
          have ha_lt : (a : ℝ) < 3 * α * Real.logb 2 (n : ℝ) / 7 := (Nat.lt_ceil).1 h1
          have h1' : (2 : ℝ) ^ (a : ℝ) ≤ (2 : ℝ) ^ (3 * α * Real.logb 2 (n : ℝ) / 7) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) ha_lt.le
          have h2' : (2 : ℝ) ^ (3 * α * Real.logb 2 (n : ℝ) / 7) = (n : ℝ) ^ (3 * α / 7) := by
            have hmul : 3 * α * Real.logb 2 (n : ℝ) / 7 = Real.logb 2 (n : ℝ) * (3 * α / 7) := by
              ring
            rw [hmul, Real.rpow_mul (by norm_num),
              Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
          push_cast
          rw [← Real.rpow_natCast]
          exact h1'.trans_eq h2'
        have hrpow2 : ((max (2 ^ a) 1 : ℕ) : ℝ) ^ (1 / ((d / 2 : ℕ) : ℝ)) ≤
            (n : ℝ) ^ (6 * α / (7 * (d : ℝ))) := by
          have hmax : max (2 ^ a) 1 = 2 ^ a := max_eq_left (Nat.one_le_pow a 2 (by omega))
          rw [hmax]
          have hd2 : ((d / 2 : ℕ) : ℝ) = (d : ℝ) / 2 := by
            obtain ⟨q, rfl⟩ := hdvd
            have hq : 6 * q / 2 = 3 * q := by omega
            rw [hq]; push_cast; ring
          rw [hd2]
          calc ((2 ^ a : ℕ) : ℝ) ^ (1 / ((d : ℝ) / 2))
              ≤ ((n : ℝ) ^ (3 * α / 7)) ^ (1 / ((d : ℝ) / 2)) :=
                Real.rpow_le_rpow (by positivity) h2a_le (by positivity)
            _ = (n : ℝ) ^ ((3 * α / 7) * (1 / ((d : ℝ) / 2))) :=
                (Real.rpow_mul (by positivity) _ _).symm
            _ = (n : ℝ) ^ (6 * α / (7 * (d : ℝ))) := by congr 1; field_simp; ring
        have hCar_exp : (Car.size : ℝ) ≤ Real.exp (Cmax * F) := by
          refine hszAr.trans ?_
          rw [Real.rpow_def_of_pos (by positivity)]
          refine Real.exp_le_exp.2 ?_
          have hC2_le : C2 ≤ Cmax := le_max_left _ _
          have hmul : C2 * ((max (2 ^ a) 1 : ℕ) : ℝ) ^ (1 / ((d / 2 : ℕ) : ℝ)) ≤
              Cmax * (n : ℝ) ^ (6 * α / (7 * (d : ℝ))) :=
            mul_le_mul hC2_le hrpow2 (by positivity) hCmax_pos.le
          calc Real.log ((n + 2 : ℕ) : ℝ) *
                (C2 * ((max (2 ^ a) 1 : ℕ) : ℝ) ^ (1 / ((d / 2 : ℕ) : ℝ)))
              = (C2 * ((max (2 ^ a) 1 : ℕ) : ℝ) ^ (1 / ((d / 2 : ℕ) : ℝ))) *
                Real.log ((n + 2 : ℕ) : ℝ) := mul_comm _ _
            _ ≤ Cmax * F := by dsimp only [F]; rw [← mul_assoc]; gcongr
        exact hcomb_bound Cneg.size Car.size (by simp only [Cneg]; omega) hCar_exp
      · -- Depth bound: `≤ 2 * (d / 2) = d`.
        rw [Circuit.depthWith_le_iff]
        intro _
        simp only [Cneg, Pneg, Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last]
        refine (line_depthWith_le _ _ d fun _ => ?_).trans (by simp)
        have hd2 : 2 * (d / 2) = d := by obtain ⟨q, rfl⟩ := hdvd; omega
        exact (C'.wireDepthsWith_outputs_le_depthWith extGateCost 0).trans (hdep'.trans hd2.le)
      · -- Correctness via `lemma12_esymm_prime_pow`.
        simp only [h1, ↓reduceDIte, Cneg, circuit_eval_apply, Pneg, interp42,
          Function.comp_apply,
          Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last, Line.eval,
          Unbounded.extInterpretation_ac, Unbounded.interpretation_not]
        have hc := congrFun (hcomp' x) 0
        have htr : Wire.elim x (C'.program.eval interp42 x) (C'.outputs 0) =
            C'.eval interp42 x 0 := rfl
        rw [htr, show C'.eval interp42 x 0 = decide (Car.evalBool x ≠ 0) from hc]
        rw [AltArithCircuit.evalBool_eq, hevAr, lemma12_esymm_prime_pow Nat.prime_two n a x]
        rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, not_not,
          decide_eq_true_iff, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod]
    · by_cases h2 : idx.val < s + t
      · -- Base-3 digit `b = idx.val - s < t`: Lemma 13 (`p = 3, h = d/3`) + Lemma 20 (`mult = 7`).
        let b := idx.val - s
        have hb_lt : b < t := by omega
        obtain ⟨Car, hszAr, hevAr⟩ := hL13_3 n (3 ^ b)
        obtain ⟨C', hsz', hdep', hcomp'⟩ :=
          lemma20_arithmetic_to_ac0mod_scaled Nat.prime_three hn (by omega) (by omega : 0 < 7) Car
        let Pneg := Program.gate C'.program ⟨.ac .not, fun _ => C'.outputs 0⟩
        let Cneg : Circuit Unbounded.extSignature n 1 :=
          { size := C'.size + 1, program := Pneg, outputs := fun _ => Wire.gate (Fin.last C'.size) }
        refine ⟨Cneg, ?_, ?_, fun x => ?_⟩
        · have h3b_le : ((3 ^ b : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * α / 7) := by
            have hb_lt' : (b : ℝ) < 2 * α * Real.logb 3 (n : ℝ) / 7 := (Nat.lt_ceil).1 hb_lt
            have h1' : (3 : ℝ) ^ (b : ℝ) ≤ (3 : ℝ) ^ (2 * α * Real.logb 3 (n : ℝ) / 7) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hb_lt'.le
            have h2' : (3 : ℝ) ^ (2 * α * Real.logb 3 (n : ℝ) / 7) = (n : ℝ) ^ (2 * α / 7) := by
              have hmul : 2 * α * Real.logb 3 (n : ℝ) / 7 = Real.logb 3 (n : ℝ) * (2 * α / 7) := by
                ring
              rw [hmul, Real.rpow_mul (by norm_num),
                Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
            push_cast
            rw [← Real.rpow_natCast]
            exact h1'.trans_eq h2'
          have hrpow3 : ((max (3 ^ b) 1 : ℕ) : ℝ) ^ (1 / ((d / 3 : ℕ) : ℝ)) ≤
              (n : ℝ) ^ (6 * α / (7 * (d : ℝ))) := by
            have hmax : max (3 ^ b) 1 = 3 ^ b := max_eq_left (Nat.one_le_pow b 3 (by omega))
            rw [hmax]
            have hd3 : ((d / 3 : ℕ) : ℝ) = (d : ℝ) / 3 := by
              obtain ⟨q, rfl⟩ := hdvd
              have hq : 6 * q / 3 = 2 * q := by omega
              rw [hq]; push_cast; ring
            rw [hd3]
            calc ((3 ^ b : ℕ) : ℝ) ^ (1 / ((d : ℝ) / 3))
                ≤ ((n : ℝ) ^ (2 * α / 7)) ^ (1 / ((d : ℝ) / 3)) :=
                  Real.rpow_le_rpow (by positivity) h3b_le (by positivity)
              _ = (n : ℝ) ^ ((2 * α / 7) * (1 / ((d : ℝ) / 3))) :=
                  (Real.rpow_mul (by positivity) _ _).symm
              _ = (n : ℝ) ^ (6 * α / (7 * (d : ℝ))) := by congr 1; field_simp; ring
          have hCar_exp : (Car.size : ℝ) ≤ Real.exp (Cmax * F) := by
            refine hszAr.trans ?_
            rw [Real.rpow_def_of_pos (by positivity)]
            refine Real.exp_le_exp.2 ?_
            have hC3_le : C3 ≤ Cmax := le_trans (le_max_left _ _) (le_max_right _ _)
            have hmul : C3 * ((max (3 ^ b) 1 : ℕ) : ℝ) ^ (1 / ((d / 3 : ℕ) : ℝ)) ≤
                Cmax * (n : ℝ) ^ (6 * α / (7 * (d : ℝ))) :=
              mul_le_mul hC3_le hrpow3 (by positivity) hCmax_pos.le
            calc Real.log ((n + 2 : ℕ) : ℝ) *
                  (C3 * ((max (3 ^ b) 1 : ℕ) : ℝ) ^ (1 / ((d / 3 : ℕ) : ℝ)))
                = (C3 * ((max (3 ^ b) 1 : ℕ) : ℝ) ^ (1 / ((d / 3 : ℕ) : ℝ))) *
                  Real.log ((n + 2 : ℕ) : ℝ) := mul_comm _ _
              _ ≤ Cmax * F := by dsimp only [F]; rw [← mul_assoc]; gcongr
          exact hcomb_bound Cneg.size Car.size (by simp only [Cneg]; omega) hCar_exp
        · rw [Circuit.depthWith_le_iff]
          intro _
          simp only [Cneg, Pneg, Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last]
          refine (line_depthWith_le _ _ d fun _ => ?_).trans (by simp)
          have hd3 : 3 * (d / 3) - 1 ≤ d := by omega
          exact (C'.wireDepthsWith_outputs_le_depthWith extGateCost 0).trans (hdep'.trans hd3)
        · simp only [h1, h2, ↓reduceDIte, Cneg, circuit_eval_apply, Pneg, interp42,
            Function.comp_apply,
            Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last, Line.eval,
            Unbounded.extInterpretation_ac, Unbounded.interpretation_not]
          have hc := congrFun (hcomp' x) 0
          have htr : Wire.elim x (C'.program.eval interp42 x) (C'.outputs 0) =
              C'.eval interp42 x 0 := rfl
          rw [htr, show C'.eval interp42 x 0 = decide (Car.evalBool x ≠ 0) from hc]
          rw [AltArithCircuit.evalBool_eq, hevAr, lemma12_esymm_prime_pow Nat.prime_three n b x]
          rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, not_not,
            decide_eq_true_iff, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod]
      · -- Base-7 digit `c = idx.val - s - t < u`: Lemma 13 (`p = 7, h = d/3`) +
        -- Lemma 20 (`mult = 1`).
        let c := idx.val - s - t
        have hc_lt : c < u := by omega
        obtain ⟨Car, hszAr, hevAr⟩ := hL13_7 n (7 ^ c)
        obtain ⟨C', hsz', hdep', hcomp'⟩ :=
          lemma20_arithmetic_to_ac0mod_scaled (by decide : Nat.Prime 7) hn (by omega)
            Nat.one_pos Car
        let Pneg := Program.gate C'.program ⟨.ac .not, fun _ => C'.outputs 0⟩
        let Cneg : Circuit Unbounded.extSignature n 1 :=
          { size := C'.size + 1, program := Pneg, outputs := fun _ => Wire.gate (Fin.last C'.size) }
        refine ⟨Cneg, ?_, ?_, fun x => ?_⟩
        · have h7c_le : ((7 ^ c : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * α / 7) := by
            have hc_lt' : (c : ℝ) < 2 * α * Real.logb 7 (n : ℝ) / 7 := (Nat.lt_ceil).1 hc_lt
            have h1' : (7 : ℝ) ^ (c : ℝ) ≤ (7 : ℝ) ^ (2 * α * Real.logb 7 (n : ℝ) / 7) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hc_lt'.le
            have h2' : (7 : ℝ) ^ (2 * α * Real.logb 7 (n : ℝ) / 7) = (n : ℝ) ^ (2 * α / 7) := by
              have hmul : 2 * α * Real.logb 7 (n : ℝ) / 7 = Real.logb 7 (n : ℝ) * (2 * α / 7) := by
                ring
              rw [hmul, Real.rpow_mul (by norm_num),
                Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
            push_cast
            rw [← Real.rpow_natCast]
            exact h1'.trans_eq h2'
          have hrpow7 : ((max (7 ^ c) 1 : ℕ) : ℝ) ^ (1 / ((d / 3 : ℕ) : ℝ)) ≤
              (n : ℝ) ^ (6 * α / (7 * (d : ℝ))) := by
            have hmax : max (7 ^ c) 1 = 7 ^ c := max_eq_left (Nat.one_le_pow c 7 (by omega))
            rw [hmax]
            have hd3 : ((d / 3 : ℕ) : ℝ) = (d : ℝ) / 3 := by
              obtain ⟨q, rfl⟩ := hdvd
              have hq : 6 * q / 3 = 2 * q := by omega
              rw [hq]; push_cast; ring
            rw [hd3]
            calc ((7 ^ c : ℕ) : ℝ) ^ (1 / ((d : ℝ) / 3))
                ≤ ((n : ℝ) ^ (2 * α / 7)) ^ (1 / ((d : ℝ) / 3)) :=
                  Real.rpow_le_rpow (by positivity) h7c_le (by positivity)
              _ = (n : ℝ) ^ ((2 * α / 7) * (1 / ((d : ℝ) / 3))) :=
                  (Real.rpow_mul (by positivity) _ _).symm
              _ = (n : ℝ) ^ (6 * α / (7 * (d : ℝ))) := by congr 1; field_simp; ring
          have hCar_exp : (Car.size : ℝ) ≤ Real.exp (Cmax * F) := by
            refine hszAr.trans ?_
            rw [Real.rpow_def_of_pos (by positivity)]
            refine Real.exp_le_exp.2 ?_
            have hC7_le : C7 ≤ Cmax := le_trans (le_max_right _ _) (le_max_right _ _)
            have hmul : C7 * ((max (7 ^ c) 1 : ℕ) : ℝ) ^ (1 / ((d / 3 : ℕ) : ℝ)) ≤
                Cmax * (n : ℝ) ^ (6 * α / (7 * (d : ℝ))) :=
              mul_le_mul hC7_le hrpow7 (by positivity) hCmax_pos.le
            calc Real.log ((n + 2 : ℕ) : ℝ) *
                  (C7 * ((max (7 ^ c) 1 : ℕ) : ℝ) ^ (1 / ((d / 3 : ℕ) : ℝ)))
                = (C7 * ((max (7 ^ c) 1 : ℕ) : ℝ) ^ (1 / ((d / 3 : ℕ) : ℝ))) *
                  Real.log ((n + 2 : ℕ) : ℝ) := mul_comm _ _
              _ ≤ Cmax * F := by dsimp only [F]; rw [← mul_assoc]; gcongr
          exact hcomb_bound Cneg.size Car.size (by simp only [Cneg]; omega) hCar_exp
        · rw [Circuit.depthWith_le_iff]
          intro _
          simp only [Cneg, Pneg, Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last]
          refine (line_depthWith_le _ _ d fun _ => ?_).trans (by simp)
          have hd3 : 3 * (d / 3) - 1 ≤ d := by omega
          exact (C'.wireDepthsWith_outputs_le_depthWith extGateCost 0).trans (hdep'.trans hd3)
        · simp only [h1, h2, ↓reduceDIte, Cneg, circuit_eval_apply, Pneg, interp42,
            Function.comp_apply,
            Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last, Line.eval,
            Unbounded.extInterpretation_ac, Unbounded.interpretation_not]
          have hc := congrFun (hcomp' x) 0
          have htr : Wire.elim x (C'.program.eval interp42 x) (C'.outputs 0) =
              C'.eval interp42 x 0 := rfl
          rw [htr, show C'.eval interp42 x 0 = decide (Car.evalBool x ≠ 0) from hc]
          rw [AltArithCircuit.evalBool_eq, hevAr,
            lemma12_esymm_prime_pow (by decide : Nat.Prime 7) n c x]
          rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, not_not,
            decide_eq_true_iff, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod]
  -- Concatenate all `s + t + u` digit circuits and add a single top `AND` gate!
  choose Cdig hCdig_sz hCdig_dep hCdig_ev using hdigit
  obtain ⟨Pcat, emb, hcat_tr, hcat_dep⟩ :=
    exists_concatExtPrograms (fun idx => (Cdig idx).size) (fun idx => (Cdig idx).program)
  let andLine : Line Unbounded.extSignature n (∑ idx : Fin (s + t + u), (Cdig idx).size) :=
    ⟨.ac (.and (s + t + u)), fun idx => emb idx ((Cdig idx).outputs 0)⟩
  refine ⟨∑ idx, (Cdig idx).size, Pcat, andLine, ⟨s + t + u, rfl⟩, ?_, ?_, fun x => ?_⟩
  · -- Total size bound: `(∑ idx, (Cdig idx).size + 1) ≤ (s + t + u + 1) * exp(CdigBound * F)`.
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog_n_le : Real.log (n : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) :=
      Real.log_le_log hn_pos (by exact_mod_cast (show n ≤ n + 2 by omega))
    have hlog_n_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
    have hlogb_le : ∀ b : ℝ, 2 ≤ b → Real.logb b (n : ℝ) ≤ 2 * Real.log ((n + 2 : ℕ) : ℝ) := by
      intro b hb
      have hlb : (1 / 2 : ℝ) ≤ Real.log b := hlog2_ge.trans (Real.log_le_log (by norm_num) hb)
      rw [Real.logb]
      calc Real.log (n : ℝ) / Real.log b ≤ Real.log (n : ℝ) / (1 / 2) :=
            div_le_div_of_nonneg_left hlog_n_nn (by norm_num) hlb
        _ = 2 * Real.log (n : ℝ) := by ring
        _ ≤ 2 * Real.log ((n + 2 : ℕ) : ℝ) := by linarith
    have hs_le : (s : ℝ) ≤ 2 * Real.log ((n + 2 : ℕ) : ℝ) + 1 := by
      have h3 : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) hn_ge1
      have h1 : (s : ℝ) < 3 * α * Real.logb 2 (n : ℝ) / 7 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2 := hlogb_le 2 (by norm_num)
      nlinarith
    have ht_le : (t : ℝ) ≤ 2 * Real.log ((n + 2 : ℕ) : ℝ) + 1 := by
      have h3 : 0 ≤ Real.logb 3 (n : ℝ) := Real.logb_nonneg (by norm_num) hn_ge1
      have h1 : (t : ℝ) < 2 * α * Real.logb 3 (n : ℝ) / 7 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2 := hlogb_le 3 (by norm_num)
      nlinarith
    have hu_le : (u : ℝ) ≤ 2 * Real.log ((n + 2 : ℕ) : ℝ) + 1 := by
      have h3 : 0 ≤ Real.logb 7 (n : ℝ) := Real.logb_nonneg (by norm_num) hn_ge1
      have h1 : (u : ℝ) < 2 * α * Real.logb 7 (n : ℝ) / 7 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2 := hlogb_le 7 (by norm_num)
      nlinarith
    have hstu_le : ((s + t + u + 1 : ℕ) : ℝ) ≤ Real.exp (10 * F) := by
      have hlog_le_F : Real.log ((n + 2 : ℕ) : ℝ) ≤ F :=
        le_mul_of_one_le_left (by positivity) hrpow_ge1
      have h1 : ((s + t + u + 1 : ℕ) : ℝ) ≤ 10 * F := by
        push_cast
        linarith
      linarith [Real.add_one_le_exp (10 * F)]
    have hsum_le : ((∑ idx : Fin (s + t + u), (Cdig idx).size : ℕ) : ℝ) ≤
        ((s + t + u : ℕ) : ℝ) * Real.exp (CdigBound * F) := by
      rw [Nat.cast_sum]
      calc ∑ idx : Fin (s + t + u), ((Cdig idx).size : ℝ)
          ≤ ∑ _idx : Fin (s + t + u), Real.exp (CdigBound * F) :=
            Finset.sum_le_sum fun idx _ => hCdig_sz idx
        _ = ((s + t + u : ℕ) : ℝ) * Real.exp (CdigBound * F) := by simp
    have h1_le_expD : (1 : ℝ) ≤ Real.exp (CdigBound * F) := Real.one_le_exp (by positivity)
    calc ((∑ idx : Fin (s + t + u), (Cdig idx).size + 1 : ℕ) : ℝ)
        = ((∑ idx : Fin (s + t + u), (Cdig idx).size : ℕ) : ℝ) + 1 := by push_cast; ring
      _ ≤ ((s + t + u : ℕ) : ℝ) * Real.exp (CdigBound * F) + Real.exp (CdigBound * F) := by
          linarith
      _ = ((s + t + u + 1 : ℕ) : ℝ) * Real.exp (CdigBound * F) := by push_cast; ring
      _ ≤ Real.exp (10 * F) * Real.exp (CdigBound * F) := by gcongr
      _ = Real.exp ((CdigBound + 10) * (n : ℝ) ^ (6 * α / (7 * (d : ℝ))) *
            Real.log ((n + 2 : ℕ) : ℝ)) := by
          rw [← Real.exp_add]; congr 1; dsimp only [F]; ring
  · -- Depth bound: `≤ d + 1`.
    rw [Circuit.depthWith_le_iff]
    intro _
    simp only [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last]
    refine (line_depthWith_le _ _ d fun idx => ?_).trans (by simp [andLine])
    rw [hcat_dep]
    exact ((Cdig idx).wireDepthsWith_outputs_le_depthWith extGateCost 0).trans (hCdig_dep idx)
  · -- Correctness: CRT + `prime_pow_dvd_iff_digits_zero` on `2^s, 3^t, 7^u`.
    funext _
    simp only [circuit_eval_apply, Program.trace_gateWire, Program.gateFunction,
      Program.eval_gate_last, Line.eval, Unbounded.extInterpretation_ac,
      Unbounded.interpretation_and, andLine]
    change decide (∀ idx : Fin (s + t + u),
        Pcat.trace interp42 x (emb idx ((Cdig idx).outputs 0)) = true) = _
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    have htr : ∀ idx : Fin (s + t + u),
        Pcat.trace interp42 x (emb idx ((Cdig idx).outputs 0)) = (Cdig idx).eval interp42 x 0 :=
      fun idx => hcat_tr _ x idx _
    simp only [htr, hCdig_ev]
    rw [← Nat.dvd_iff_mod_eq_zero]
    have hcrt : m ∣ BitString.weight x ↔
        2 ^ s ∣ BitString.weight x ∧ 3 ^ t ∣ BitString.weight x ∧ 7 ^ u ∣ BitString.weight x := by
      have hc23 : Nat.Coprime (2 ^ s) (3 ^ t) := (by decide : Nat.Coprime 2 3).pow s t
      have hc27 : Nat.Coprime (2 ^ s) (7 ^ u) := (by decide : Nat.Coprime 2 7).pow s u
      have hc37 : Nat.Coprime (3 ^ t) (7 ^ u) := (by decide : Nat.Coprime 3 7).pow t u
      have hc23_7 : Nat.Coprime (2 ^ s * 3 ^ t) (7 ^ u) := hc27.mul_left hc37
      dsimp only [m]
      constructor
      · intro h
        have h23 : 2 ^ s * 3 ^ t ∣ BitString.weight x := dvd_of_mul_right_dvd h
        exact ⟨dvd_of_mul_right_dvd h23, dvd_of_mul_left_dvd h23, dvd_of_mul_left_dvd h⟩
      · rintro ⟨h2, h3, h7⟩
        exact hc23_7.mul_dvd_of_dvd_of_dvd (hc23.mul_dvd_of_dvd_of_dvd h2 h3) h7
    rw [hcrt, prime_pow_dvd_iff_digits_zero Nat.prime_two,
      prime_pow_dvd_iff_digits_zero Nat.prime_three,
      prime_pow_dvd_iff_digits_zero (by decide : Nat.Prime 7)]
    constructor
    · intro hall
      refine ⟨fun a ha => ?_, fun b hb => ?_, fun c hc => ?_⟩
      · have h := hall ⟨a, by omega⟩
        simp only [ha, ↓reduceDIte, decide_eq_true_iff] at h; exact h
      · have h := hall ⟨s + b, by omega⟩
        have hns : ¬ (s + b < s) := by omega
        have hlt : s + b < s + t := by omega
        simp only [hns, hlt, ↓reduceDIte, Nat.add_sub_cancel_left, decide_eq_true_iff] at h; exact h
      · have h := hall ⟨s + t + c, by omega⟩
        have hns : ¬ (s + t + c < s) := by omega
        have hnt : ¬ (s + t + c < s + t) := by omega
        simp only [hns, hnt, ↓reduceDIte, decide_eq_true_iff] at h
        have hsub : s + t + c - s - t = c := by omega
        rw [hsub] at h; exact h
    · rintro ⟨h2, h3, h7⟩ idx
      by_cases ha : idx.val < s
      · simp only [ha, ↓reduceDIte, decide_eq_true_iff]; exact h2 idx.val ha
      · by_cases hb : idx.val < s + t
        · simp only [ha, hb, ↓reduceDIte, decide_eq_true_iff]; exact h3 (idx.val - s) (by omega)
        · simp only [ha, hb, ↓reduceDIte, decide_eq_true_iff]
          exact h7 (idx.val - s - t) (by omega)

end Papers.lipics_itcs_2022_38
