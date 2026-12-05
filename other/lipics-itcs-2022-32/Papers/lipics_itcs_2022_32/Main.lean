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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.lipics_itcs_2022_32.OutputReadout
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems: Theorem 27, Corollaries 8 and 9, and Concrete Witnesses

This module proves the headline theorems of Bund, Lenzen, and Medina
("Small Hazard-Free Transducers", LIPIcs ITCS 2022, DOI: 10.4230/LIPIcs.ITCS.2022.32):

- **Theorem 27 (`theorem_27`)**: For any finite-state transducer `T : MealyMachine S (B^ℓ) (B^m)`
  (`ℓ, m, n ≥ 1`) and any `k : ℕ`, there exists a `k`-bit hazard-free De Morgan circuit computing
  `τ_{T, n}` of size `≤ 48 * ((κ^3 + (2^ℓ / ℓ) * κ^2 + 2^ℓ * κ * λ) * n)` and depth
  `≤ 48 * (log₂ κ * log₂ n + ℓ)`, where `κ = |P_{2^k}(S)|` and `λ = min m (2^(|S| * 2^ℓ))`.
- **Theorem 27 Small-Preimage Refinement (`theorem_27_small_preimage`)**: When
  `max_{σ, j} |A_{σ, j}| ≤ 2^k`, the size bound improves to
  `≤ 48 * ((κ^3 + (2^ℓ / ℓ) * κ^2 + 2^ℓ * λ) * n)`.
- **Corollary 8 (`corollary_8`)**: Fully hazard-free transducer circuits of size
  `≤ 48 * ((2^(3*|S|) + 2^(2*|S| + ℓ) / ℓ + 2^ℓ * λ) * n)` and depth
  `≤ 48 * (|S| * log₂ n + ℓ)`.
- **Corollary 9 (`corollary_9`)**: Explicit `|S|^(O(2^k))` size bound and
  `O(2^k * log₂ |S| * log₂ n + ℓ)` depth bound when `2^k < |S|`.
- **Joint Non-Vacuity Witnesses**: Concrete Section 3 shift-transducer witness (verifying
  `0u10 ↦ 00u1` hazard-freely) and a 3-state witness exercising `corollary_9`.
-/

public section

namespace Papers.lipics_itcs_2022_32

open Cslib.Logic.Kleene
open Cslib.Circuits

/-! ### Logarithmic Arithmetic Helpers -/

/-- For every natural number `m ≥ 2`, `1 ≤ Real.logb 2 m`. -/
private theorem one_le_logb_two {m : ℕ} (hm : 2 ≤ m) : 1 ≤ Real.logb 2 (m : ℝ) := by
  have h1 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  rw [← h1]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hm)

/-- For every natural number `m ≥ 1`, `0 ≤ Real.logb 2 m`. -/
private theorem logb_two_nonneg {m : ℕ} (hm : 1 ≤ m) : 0 ≤ Real.logb 2 (m : ℝ) :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast hm)

/-- For every natural number `m ≥ 2`, `(Nat.clog 2 m : ℝ) ≤ 2 * Real.logb 2 m`. -/
private theorem clog_two_le_two_mul_logb {m : ℕ} (hm : 2 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ 2 * Real.logb 2 (m : ℝ) := by
  set c := Nat.clog 2 m
  have hc1 : 1 ≤ c := by
    by_contra h
    push Not at h
    have hc0 : c = 0 := by omega
    have hle : m ≤ 2 ^ c := Nat.le_pow_clog (by omega) m
    rw [hc0] at hle
    omega
  have hpow_lt : 2 ^ (c - 1) < m := by
    by_contra h
    push Not at h
    have hle : c ≤ c - 1 := (Nat.clog_le_iff_le_pow (by omega)).mpr h
    omega
  have hpow_lt_real : ((2 : ℝ) ^ (c - 1)) < (m : ℝ) := by exact_mod_cast hpow_lt
  have hlog_lt : ((c - 1 : ℕ) : ℝ) < Real.logb 2 (m : ℝ) := by
    have heq : Real.logb 2 ((2 : ℝ) ^ (c - 1)) = ((c - 1 : ℕ) : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    rw [← heq]
    exact Real.logb_lt_logb (by norm_num) (by positivity) hpow_lt_real
  have hcast : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
    rw [Nat.cast_sub hc1, Nat.cast_one]
  have hlog1 : 1 ≤ Real.logb 2 (m : ℝ) := one_le_logb_two hm
  linarith

/-- Helper: converts the `ℕ`-level depth bound of `assembleTransducer` into the `ℝ`-level
`48 * (log₂ κ * log₂ n + ℓ)` bound for `κ ≥ 2`, `n ≥ 2`, `ℓ ≥ 1`. -/
private theorem depth_real_bound {κ n ℓ d : ℕ} (hκ : 2 ≤ κ) (hn : 2 ≤ n) (hℓ : 1 ≤ ℓ)
    (hd : d ≤ 2 * Nat.clog 2 n * (Nat.clog 2 κ + 1) + 2 * Nat.clog 2 κ + 6 * ℓ + 3) :
    (d : ℝ) ≤ 48 * (Real.logb 2 (κ : ℝ) * Real.logb 2 (n : ℝ) + (ℓ : ℝ)) := by
  have hd_r : (d : ℝ) ≤
      2 * (Nat.clog 2 n : ℝ) * ((Nat.clog 2 κ : ℝ) + 1) +
        2 * (Nat.clog 2 κ : ℝ) + 6 * (ℓ : ℝ) + 3 := by
    exact_mod_cast hd
  have hlogκ1 : 1 ≤ Real.logb 2 (κ : ℝ) := one_le_logb_two hκ
  have hlogn1 : 1 ≤ Real.logb 2 (n : ℝ) := one_le_logb_two hn
  have hclogκ : (Nat.clog 2 κ : ℝ) ≤ 2 * Real.logb 2 (κ : ℝ) := clog_two_le_two_mul_logb hκ
  have hclogn : (Nat.clog 2 n : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := clog_two_le_two_mul_logb hn
  have hℓ_r : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hprod : 2 * (Nat.clog 2 n : ℝ) * ((Nat.clog 2 κ : ℝ) + 1) ≤
      12 * (Real.logb 2 (κ : ℝ) * Real.logb 2 (n : ℝ)) := by
    have ha : 0 ≤ (Nat.clog 2 n : ℝ) := by positivity
    have hb : (Nat.clog 2 κ : ℝ) + 1 ≤ 3 * Real.logb 2 (κ : ℝ) := by linarith
    nlinarith
  have hκ_prod : Real.logb 2 (κ : ℝ) ≤ Real.logb 2 (κ : ℝ) * Real.logb 2 (n : ℝ) := by
    nlinarith
  have h1_prod : 1 ≤ Real.logb 2 (κ : ℝ) * Real.logb 2 (n : ℝ) := by nlinarith
  linarith

/-! ### Main Theorems: Theorem 27, Corollary 8, and Corollary 9 -/

/-- **Theorem 27 (Small `k`-Bit Hazard-Free Transducers)**: For any finite-state transducer
`T : MealyMachine S (B^ℓ) (B^m)` (`ℓ, m, n ≥ 1`) and any `k : ℕ`, writing
`κ = |P_{2^k}(S)|` and `λ = min m (2^(|S| * 2^ℓ))`, there exists a `k`-bit hazard-free De Morgan
circuit `c` computing `τ_{T, n}` of size
`O((κ^3 + (2^ℓ / ℓ) * κ^2 + 2^ℓ * κ * λ) * n)` (explicitly with constant `48`) and depth
`O(log₂ κ * log₂ n + ℓ)` (explicitly with constant `48`). -/
theorem theorem_27 {S : Type*} [Fintype S] {k ℓ m n : ℕ}
    (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (T : MealyMachine S (Cslib.BitString ℓ) (Cslib.BitString m)) :
    let κ : ℕ := Fintype.card (BoundedPowerset S (2 ^ k))
    let lam : ℕ := min m (2 ^ (Fintype.card S * 2 ^ ℓ))
    ∃ c : Circuit Boolean.signature (n * ℓ) (n * m),
      IsKBitHazardFree c (T.transcriptionBits n) k ∧
      (c.size : ℝ) ≤
        48 * (((κ : ℝ) ^ 3 + (2 ^ ℓ : ℝ) / (ℓ : ℝ) * (κ : ℝ) ^ 2 +
          (2 ^ ℓ : ℝ) * (κ : ℝ) * (lam : ℝ)) * (n : ℝ)) ∧
      (c.depth : ℝ) ≤ 48 * (Real.logb 2 (κ : ℝ) * Real.logb 2 (n : ℝ) + (ℓ : ℝ)) := by
  classical
  intro κ lam
  have hκ2 : 2 ≤ κ := two_le_card_boundedPowerset T.s₀ (Nat.one_le_two_pow (n := k))
  have hκ1 : 1 ≤ κ := by omega
  by_cases hn1 : n = 1
  · subst hn1
    obtain ⟨hhf, hsz, hd⟩ := transducerCircuitOne_spec T
    refine ⟨transducerCircuitOne T, ?_, ?_, ?_⟩
    · rw [isKBitHazardFree_iff]
      intro x _
      exact (isHazardFree_iff _ _).mp hhf x
    · have hsz_r : ((transducerCircuitOne T).size : ℝ) ≤ 8 * (2 ^ ℓ : ℝ) * (lam : ℝ) := by
        exact_mod_cast hsz
      have hκ_pos : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ1
      set B : ℝ := (2 ^ ℓ : ℝ) / (ℓ : ℝ) * (κ : ℝ) ^ 2
      have hB : 0 ≤ B := by positivity
      have hterm1 : (0 : ℝ) ≤ (κ : ℝ) ^ 3 := by positivity
      have hterm3 : (2 ^ ℓ : ℝ) * (lam : ℝ) ≤ (2 ^ ℓ : ℝ) * (κ : ℝ) * (lam : ℝ) := by
        nlinarith [show (0 : ℝ) ≤ (2 ^ ℓ : ℝ) * (lam : ℝ) by positivity]
      simp only [Nat.cast_one, mul_one]
      linarith
    · have hd_r : ((transducerCircuitOne T).depth : ℝ) ≤ 3 * (ℓ : ℝ) + 1 := by exact_mod_cast hd
      have hℓ_r : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      simp only [Nat.cast_one, Real.logb_one, mul_zero, zero_add]
      linarith
  · have hn2 : 2 ≤ n := by omega
    let e : BoundedPowerset S (2 ^ k) ≃ Fin κ := Fintype.equivFin _
    let s4 := step4SingleCircuit T e
    let circ := assembleTransducer T e n s4
    obtain ⟨hs4_ev, hs4_sz, hs4_d⟩ := step4SingleCircuit_spec hκ1 T e
    obtain ⟨hsz_st, hd_st⟩ := statesCircuit_size_depth (n := n) hℓ hκ2 T e
    refine ⟨circ, ?_, ?_, ?_⟩
    · rw [isKBitHazardFree_iff]
      intro x hx
      funext p
      set r := (finProdFinEquiv.symm p).1
      set j := (finProdFinEquiv.symm p).2
      have hp : p = finProdFinEquiv (r, j) := by
        rw [← finProdFinEquiv.apply_symm_apply p]
      rw [hp, assembleTransducer_eval, hs4_ev]
      let S' : Finset S :=
        (res x).image (fun y ↦ T.stateAt (unpackBlocks y) r.val (Nat.le_of_lt r.isLt))
      have hS'_ne : S'.Nonempty := (res_nonempty x).image _
      have hS'_card : S'.card ≤ 2 ^ k := by
        calc S'.card ≤ (res x).card := Finset.card_image_le
          _ = 2 ^ unknownCount x := card_res x
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hx
      have hvec : ∀ B : BoundedPowerset S (2 ^ k),
          unpackBlocks ((statesCircuit T e n).eval kleeneInterpretation x) r (e B) =
            superposeFamily S' (fun s ↦ Value.ofBool (stateVec (2 ^ k) s B ())) := by
        intro B
        rw [statesCircuit_eval hℓ hκ1 T e x hx r B]
        exact (superposeFamily_image (res_nonempty x)
          (fun y ↦ T.stateAt (unpackBlocks y) r.val (Nat.le_of_lt r.isLt))
          (fun s ↦ Value.ofBool (stateVec (2 ^ k) s B ()))).symm
      have hrew : superposeFamily (res (unpackBlocks x r))
            (fun τ ↦ (preimageCover T k τ j).sup
              (fun B ↦ unpackBlocks ((statesCircuit T e n).eval kleeneInterpretation x) r (e B))) =
          superposeFamily (res (unpackBlocks x r))
            (fun τ ↦ (preimageCover T k τ j).sup
              (fun B ↦ superposeFamily S' (fun s ↦ Value.ofBool (stateVec (2 ^ k) s B ())))) := by
        refine superposeFamily_congr fun τ _ ↦ Finset.sup_congr rfl fun B _ ↦ hvec B
      rw [hrew, ← lemma_26 T j hS'_ne (res_nonempty (unpackBlocks x r)) hS'_card]
      exact superpose_state_symbol_eq_transcription T x r j
    · rw [show circ.size = n * s4.size + (statesCircuit T e n).size from
        size_assembleTransducer T e s4]
      push_cast
      have hs4_r : (s4.size : ℝ) ≤ 7 * (2 ^ ℓ : ℝ) * (κ : ℝ) * (lam : ℝ) := by
        exact_mod_cast hs4_sz
      have hns4 : (n : ℝ) * (s4.size : ℝ) ≤
          7 * (2 ^ ℓ : ℝ) * (κ : ℝ) * (lam : ℝ) * (n : ℝ) := by
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
      set B : ℝ := (2 ^ ℓ : ℝ) / (ℓ : ℝ) * (κ : ℝ) ^ 2
      have hst' : ((statesCircuit T e n).size : ℝ) ≤ (48 * B + 6 * (κ : ℝ) ^ 3) * (n : ℝ) := by
        have hB : 48 * (2 ^ ℓ : ℝ) / (ℓ : ℝ) * (κ : ℝ) ^ 2 = 48 * B := by
          dsimp only [B]; ring
        rwa [hB] at hsz_st
      have hterm1 : (0 : ℝ) ≤ (κ : ℝ) ^ 3 * (n : ℝ) := by positivity
      have hterm3 : (0 : ℝ) ≤ (2 ^ ℓ : ℝ) * (κ : ℝ) * (lam : ℝ) * (n : ℝ) := by positivity
      have hmul_eq : (48 * B + 6 * (κ : ℝ) ^ 3) * (n : ℝ) =
          48 * (B * (n : ℝ)) + 6 * ((κ : ℝ) ^ 3 * (n : ℝ)) := by ring
      have hrhs_eq : 48 * (((κ : ℝ) ^ 3 + B + (2 ^ ℓ : ℝ) * (κ : ℝ) * (lam : ℝ)) * (n : ℝ)) =
          48 * ((κ : ℝ) ^ 3 * (n : ℝ)) + 48 * (B * (n : ℝ)) +
            48 * ((2 ^ ℓ : ℝ) * (κ : ℝ) * (lam : ℝ) * (n : ℝ)) := by ring
      linarith
    · have hd_nat : circ.depth ≤
          2 * Nat.clog 2 n * (Nat.clog 2 κ + 1) + 2 * Nat.clog 2 κ + 6 * ℓ + 3 := by
        have h1 : circ.depth ≤ s4.depth + (statesCircuit T e n).depth :=
          depth_assembleTransducer_le T e (n := n) s4
        have h2 : s4.depth ≤ 3 * ℓ + Nat.clog 2 κ := hs4_d
        omega
      exact depth_real_bound hκ2 hn2 hℓ hd_nat

/-- **Theorem 27 (Small-Preimage Refinement)**: When `|A_{σ, j}| ≤ 2^k` for every symbol `σ` and
output bit `j`, Step 4 requires no OR-trees and the size bound improves to
`48 * ((κ^3 + (2^ℓ / ℓ) * κ^2 + 2^ℓ * λ) * n)` (dropping the factor of `κ` on `2^ℓ * λ`). -/
theorem theorem_27_small_preimage {S : Type*} [Fintype S] {k ℓ m n : ℕ}
    (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (T : MealyMachine S (Cslib.BitString ℓ) (Cslib.BitString m))
    (hsmall : ∀ σ j, (outputPreimage T σ j).card ≤ 2 ^ k) :
    let κ : ℕ := Fintype.card (BoundedPowerset S (2 ^ k))
    let lam : ℕ := min m (2 ^ (Fintype.card S * 2 ^ ℓ))
    ∃ c : Circuit Boolean.signature (n * ℓ) (n * m),
      IsKBitHazardFree c (T.transcriptionBits n) k ∧
      (c.size : ℝ) ≤
        48 * (((κ : ℝ) ^ 3 + (2 ^ ℓ : ℝ) / (ℓ : ℝ) * (κ : ℝ) ^ 2 +
          (2 ^ ℓ : ℝ) * (lam : ℝ)) * (n : ℝ)) ∧
      (c.depth : ℝ) ≤ 48 * (Real.logb 2 (κ : ℝ) * Real.logb 2 (n : ℝ) + (ℓ : ℝ)) := by
  classical
  intro κ lam
  have hκ2 : 2 ≤ κ := two_le_card_boundedPowerset T.s₀ (Nat.one_le_two_pow (n := k))
  have hκ1 : 1 ≤ κ := by omega
  by_cases hn1 : n = 1
  · subst hn1
    obtain ⟨hhf, hsz, hd⟩ := transducerCircuitOne_spec T
    refine ⟨transducerCircuitOne T, ?_, ?_, ?_⟩
    · rw [isKBitHazardFree_iff]
      intro x _
      exact (isHazardFree_iff _ _).mp hhf x
    · have hsz_r : ((transducerCircuitOne T).size : ℝ) ≤ 8 * (2 ^ ℓ : ℝ) * (lam : ℝ) := by
        exact_mod_cast hsz
      set B : ℝ := (2 ^ ℓ : ℝ) / (ℓ : ℝ) * (κ : ℝ) ^ 2
      have hB : 0 ≤ B := by positivity
      have hterm1 : (0 : ℝ) ≤ (κ : ℝ) ^ 3 := by positivity
      have hterm3 : (0 : ℝ) ≤ (2 ^ ℓ : ℝ) * (lam : ℝ) := by positivity
      simp only [Nat.cast_one, mul_one]
      linarith
    · have hd_r : ((transducerCircuitOne T).depth : ℝ) ≤ 3 * (ℓ : ℝ) + 1 := by exact_mod_cast hd
      have hℓ_r : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      simp only [Nat.cast_one, Real.logb_one, mul_zero, zero_add]
      linarith
  · have hn2 : 2 ≤ n := by omega
    let e : BoundedPowerset S (2 ^ k) ≃ Fin κ := Fintype.equivFin _
    let s4 := step4SingleCircuitSmall T e hsmall
    let circ := assembleTransducer T e n s4
    obtain ⟨hs4_ev, hs4_sz, hs4_d⟩ := step4SingleCircuitSmall_spec T e hsmall
    obtain ⟨hsz_st, hd_st⟩ := statesCircuit_size_depth (n := n) hℓ hκ2 T e
    refine ⟨circ, ?_, ?_, ?_⟩
    · rw [isKBitHazardFree_iff]
      intro x hx
      funext p
      set r := (finProdFinEquiv.symm p).1
      set j := (finProdFinEquiv.symm p).2
      have hp : p = finProdFinEquiv (r, j) := by
        rw [← finProdFinEquiv.apply_symm_apply p]
      rw [hp, assembleTransducer_eval, hs4_ev]
      let S' : Finset S :=
        (res x).image (fun y ↦ T.stateAt (unpackBlocks y) r.val (Nat.le_of_lt r.isLt))
      have hS'_ne : S'.Nonempty := (res_nonempty x).image _
      have hvec : ∀ B : BoundedPowerset S (2 ^ k),
          unpackBlocks ((statesCircuit T e n).eval kleeneInterpretation x) r (e B) =
            superposeFamily S' (fun s ↦ Value.ofBool (stateVec (2 ^ k) s B ())) := by
        intro B
        rw [statesCircuit_eval hℓ hκ1 T e x hx r B]
        exact (superposeFamily_image (res_nonempty x)
          (fun y ↦ T.stateAt (unpackBlocks y) r.val (Nat.le_of_lt r.isLt))
          (fun s ↦ Value.ofBool (stateVec (2 ^ k) s B ()))).symm
      have hrew : superposeFamily (res (unpackBlocks x r))
            (fun τ ↦ unpackBlocks ((statesCircuit T e n).eval kleeneInterpretation x) r
              (e ⟨outputPreimage T τ j, hsmall τ j⟩)) =
          superposeFamily (res (unpackBlocks x r))
            (fun τ ↦ superposeFamily S' (fun s ↦
              Value.ofBool (stateVec (2 ^ k) s ⟨outputPreimage T τ j, hsmall τ j⟩ ()))) :=
        superposeFamily_congr fun τ _ ↦ hvec _
      rw [hrew, ← lemma_24 T j hS'_ne (res_nonempty (unpackBlocks x r)) (fun τ ↦ hsmall τ j)]
      exact superpose_state_symbol_eq_transcription T x r j
    · rw [show circ.size = n * s4.size + (statesCircuit T e n).size from
        size_assembleTransducer T e s4]
      push_cast
      have hs4_r : (s4.size : ℝ) ≤ 6 * (2 ^ ℓ : ℝ) * (lam : ℝ) := by exact_mod_cast hs4_sz
      have hns4 : (n : ℝ) * (s4.size : ℝ) ≤ 6 * (2 ^ ℓ : ℝ) * (lam : ℝ) * (n : ℝ) := by
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
      set B : ℝ := (2 ^ ℓ : ℝ) / (ℓ : ℝ) * (κ : ℝ) ^ 2
      have hst' : ((statesCircuit T e n).size : ℝ) ≤ (48 * B + 6 * (κ : ℝ) ^ 3) * (n : ℝ) := by
        have hB : 48 * (2 ^ ℓ : ℝ) / (ℓ : ℝ) * (κ : ℝ) ^ 2 = 48 * B := by
          dsimp only [B]; ring
        rwa [hB] at hsz_st
      have hterm1 : (0 : ℝ) ≤ (κ : ℝ) ^ 3 * (n : ℝ) := by positivity
      have hterm3 : (0 : ℝ) ≤ (2 ^ ℓ : ℝ) * (lam : ℝ) * (n : ℝ) := by positivity
      have hmul_eq : (48 * B + 6 * (κ : ℝ) ^ 3) * (n : ℝ) =
          48 * (B * (n : ℝ)) + 6 * ((κ : ℝ) ^ 3 * (n : ℝ)) := by ring
      have hrhs_eq : 48 * (((κ : ℝ) ^ 3 + B + (2 ^ ℓ : ℝ) * (lam : ℝ)) * (n : ℝ)) =
          48 * ((κ : ℝ) ^ 3 * (n : ℝ)) + 48 * (B * (n : ℝ)) +
            48 * ((2 ^ ℓ : ℝ) * (lam : ℝ) * (n : ℝ)) := by ring
      linarith
    · have hd_nat : circ.depth ≤
          2 * Nat.clog 2 n * (Nat.clog 2 κ + 1) + 2 * Nat.clog 2 κ + 6 * ℓ + 3 := by
        have h1 : circ.depth ≤ s4.depth + (statesCircuit T e n).depth :=
          depth_assembleTransducer_le T e (n := n) s4
        have h2 : s4.depth ≤ 3 * ℓ := hs4_d
        omega
      exact depth_real_bound hκ2 hn2 hℓ hd_nat

/-- **Corollary 8 (Fully Hazard-Free Transducers)**: For any finite-state transducer
`T : MealyMachine S (B^ℓ) (B^m)` (`ℓ, m, n ≥ 1`), writing `λ = min m (2^(|S| * 2^ℓ))`, there exists
a fully hazard-free De Morgan circuit computing `τ_{T, n}` of size
`O((2^(3*|S|) + 2^(2*|S| + ℓ) / ℓ + 2^ℓ * λ) * n)` (explicitly with constant `48`) and depth
`O(|S| * log₂ n + ℓ)` (explicitly with constant `48`). -/
theorem corollary_8 {S : Type*} [Fintype S] {ℓ m n : ℕ}
    (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (T : MealyMachine S (Cslib.BitString ℓ) (Cslib.BitString m)) :
    let lam : ℕ := min m (2 ^ (Fintype.card S * 2 ^ ℓ))
    ∃ c : Circuit Boolean.signature (n * ℓ) (n * m),
      IsHazardFree c (T.transcriptionBits n) ∧
      (c.size : ℝ) ≤
        48 * (((2 ^ (3 * Fintype.card S) : ℝ) +
          (2 ^ (2 * Fintype.card S + ℓ) : ℝ) / (ℓ : ℝ) +
          (2 ^ ℓ : ℝ) * (lam : ℝ)) * (n : ℝ)) ∧
      (c.depth : ℝ) ≤ 48 * ((Fintype.card S : ℝ) * Real.logb 2 (n : ℝ) + (ℓ : ℝ)) := by
  intro lam
  let k' : ℕ := max (n * ℓ) (Fintype.card S)
  have hS_le : Fintype.card S ≤ 2 ^ k' :=
    (le_max_right (n * ℓ) (Fintype.card S)).trans (Nat.lt_two_pow_self.le)
  have hsmall : ∀ σ j, (outputPreimage T σ j).card ≤ 2 ^ k' :=
    fun σ j ↦ (Finset.card_le_univ _).trans hS_le
  obtain ⟨c, hkhf, hsz, hd⟩ := theorem_27_small_preimage (k := k') hℓ hm hn T hsmall
  have hκ_eq : Fintype.card (BoundedPowerset S (2 ^ k')) = 2 ^ Fintype.card S :=
    card_boundedPowerset_eq_two_pow S hS_le
  refine ⟨c, ?_, ?_, ?_⟩
  · rw [isHazardFree_iff]
    intro x
    have hux : unknownCount x ≤ k' := by
      calc unknownCount x ≤ n * ℓ := by
            rw [unknownCount_def]
            exact (Finset.card_filter_le _ _).trans (by simp)
        _ ≤ k' := le_max_left _ _
    exact (isKBitHazardFree_iff _ _ _).mp hkhf x hux
  · have hκ_r : ((Fintype.card (BoundedPowerset S (2 ^ k')) : ℕ) : ℝ) =
        (2 : ℝ) ^ Fintype.card S := by
      rw [hκ_eq]
      push_cast
      rfl
    rw [hκ_r] at hsz
    have hpow3 : ((2 : ℝ) ^ Fintype.card S) ^ 3 = (2 : ℝ) ^ (3 * Fintype.card S) := by
      rw [← pow_mul, mul_comm]
    have hpow2 : (2 : ℝ) ^ ℓ / (ℓ : ℝ) * ((2 : ℝ) ^ Fintype.card S) ^ 2 =
        (2 : ℝ) ^ (2 * Fintype.card S + ℓ) / (ℓ : ℝ) := by
      rw [← pow_mul, mul_comm (Fintype.card S) 2, pow_add]
      ring
    rw [hpow3, hpow2] at hsz
    exact hsz
  · have hκ_r : ((Fintype.card (BoundedPowerset S (2 ^ k')) : ℕ) : ℝ) =
        (2 : ℝ) ^ Fintype.card S := by
      rw [hκ_eq]
      push_cast
      rfl
    rw [hκ_r, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hd
    exact hd

/-- **Corollary 9 (Small `k`-Bit Hazard-Free Transducers with `2^k < |S|`)**: For any finite-state
transducer `T : MealyMachine S (B^ℓ) (B^m)` (`ℓ, m, n ≥ 1`) and `k : ℕ` with `2^k < |S|`, writing
`λ = min m (2^(|S| * 2^ℓ))`, there exists a `k`-bit hazard-free De Morgan circuit computing
`τ_{T, n}` of size
`O((|S|^(3 * 2^k) + (2^ℓ / ℓ) * |S|^(2 * 2^k) + 2^ℓ * |S|^(2^k) * λ) * n)` (explicitly with
constant `384`) and depth `O(2^k * log₂ |S| * log₂ n + ℓ)` (explicitly with constant `96`). -/
theorem corollary_9 {S : Type*} [Fintype S] {k ℓ m n : ℕ}
    (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 2 ^ k < Fintype.card S)
    (T : MealyMachine S (Cslib.BitString ℓ) (Cslib.BitString m)) :
    let lam : ℕ := min m (2 ^ (Fintype.card S * 2 ^ ℓ))
    ∃ c : Circuit Boolean.signature (n * ℓ) (n * m),
      IsKBitHazardFree c (T.transcriptionBits n) k ∧
      (c.size : ℝ) ≤
        384 * ((((Fintype.card S : ℝ) ^ (3 * 2 ^ k) +
          (2 ^ ℓ : ℝ) / (ℓ : ℝ) * (Fintype.card S : ℝ) ^ (2 * 2 ^ k) +
          (2 ^ ℓ : ℝ) * (Fintype.card S : ℝ) ^ (2 ^ k) * (lam : ℝ)) * (n : ℝ))) ∧
      (c.depth : ℝ) ≤
        96 * (((2 ^ k : ℝ) * Real.logb 2 (Fintype.card S : ℝ) * Real.logb 2 (n : ℝ) +
          (ℓ : ℝ))) := by
  intro lam
  obtain ⟨c, hkhf, hsz, hd⟩ := theorem_27 (k := k) hℓ hm hn T
  have hS2 : 2 ≤ Fintype.card S := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  set κ := Fintype.card (BoundedPowerset S (2 ^ k))
  have hκ_le : κ ≤ 2 * (Fintype.card S) ^ (2 ^ k) :=
    card_boundedPowerset_le_two_mul_pow S hS2 (2 ^ k)
  have hκ_r : (κ : ℝ) ≤ 2 * (Fintype.card S : ℝ) ^ (2 ^ k) := by exact_mod_cast hκ_le
  have hκ_nn : (0 : ℝ) ≤ (κ : ℝ) := by positivity
  refine ⟨c, hkhf, ?_, ?_⟩
  · have hκ3 : (κ : ℝ) ^ 3 ≤ 8 * (Fintype.card S : ℝ) ^ (3 * 2 ^ k) := by
      calc (κ : ℝ) ^ 3 ≤ (2 * (Fintype.card S : ℝ) ^ (2 ^ k)) ^ 3 :=
            pow_le_pow_left₀ hκ_nn hκ_r 3
        _ = 8 * ((Fintype.card S : ℝ) ^ (2 ^ k)) ^ 3 := by ring
        _ = 8 * (Fintype.card S : ℝ) ^ (3 * 2 ^ k) := by rw [← pow_mul, mul_comm (2 ^ k) 3]
    have hκ2 : (κ : ℝ) ^ 2 ≤ 4 * (Fintype.card S : ℝ) ^ (2 * 2 ^ k) := by
      calc (κ : ℝ) ^ 2 ≤ (2 * (Fintype.card S : ℝ) ^ (2 ^ k)) ^ 2 :=
            pow_le_pow_left₀ hκ_nn hκ_r 2
        _ = 4 * ((Fintype.card S : ℝ) ^ (2 ^ k)) ^ 2 := by ring
        _ = 4 * (Fintype.card S : ℝ) ^ (2 * 2 ^ k) := by rw [← pow_mul, mul_comm (2 ^ k) 2]
    have h1 : (2 ^ ℓ : ℝ) / (ℓ : ℝ) * (κ : ℝ) ^ 2 ≤
        4 * ((2 ^ ℓ : ℝ) / (ℓ : ℝ) * (Fintype.card S : ℝ) ^ (2 * 2 ^ k)) := by
      have hpos : (0 : ℝ) ≤ (2 ^ ℓ : ℝ) / (ℓ : ℝ) := by positivity
      nlinarith
    have h2 : (2 ^ ℓ : ℝ) * (κ : ℝ) * (lam : ℝ) ≤
        2 * ((2 ^ ℓ : ℝ) * (Fintype.card S : ℝ) ^ (2 ^ k) * (lam : ℝ)) := by
      have hpos : (0 : ℝ) ≤ (2 ^ ℓ : ℝ) * (lam : ℝ) := by positivity
      nlinarith
    have hsum : (κ : ℝ) ^ 3 + (2 ^ ℓ : ℝ) / (ℓ : ℝ) * (κ : ℝ) ^ 2 +
          (2 ^ ℓ : ℝ) * (κ : ℝ) * (lam : ℝ) ≤
        8 * ((Fintype.card S : ℝ) ^ (3 * 2 ^ k) +
          (2 ^ ℓ : ℝ) / (ℓ : ℝ) * (Fintype.card S : ℝ) ^ (2 * 2 ^ k) +
          (2 ^ ℓ : ℝ) * (Fintype.card S : ℝ) ^ (2 ^ k) * (lam : ℝ)) := by
      have hp1 : (0 : ℝ) ≤ (2 ^ ℓ : ℝ) / (ℓ : ℝ) * (Fintype.card S : ℝ) ^ (2 * 2 ^ k) := by
        positivity
      have hp2 : (0 : ℝ) ≤ (2 ^ ℓ : ℝ) * (Fintype.card S : ℝ) ^ (2 ^ k) * (lam : ℝ) := by
        positivity
      linarith
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    calc (c.size : ℝ)
        ≤ 48 * (((κ : ℝ) ^ 3 + (2 ^ ℓ : ℝ) / (ℓ : ℝ) * (κ : ℝ) ^ 2 +
            (2 ^ ℓ : ℝ) * (κ : ℝ) * (lam : ℝ)) * (n : ℝ)) := hsz
      _ ≤ 48 * ((8 * ((Fintype.card S : ℝ) ^ (3 * 2 ^ k) +
            (2 ^ ℓ : ℝ) / (ℓ : ℝ) * (Fintype.card S : ℝ) ^ (2 * 2 ^ k) +
            (2 ^ ℓ : ℝ) * (Fintype.card S : ℝ) ^ (2 ^ k) * (lam : ℝ))) * (n : ℝ)) := by
          nlinarith
      _ = 384 * ((((Fintype.card S : ℝ) ^ (3 * 2 ^ k) +
            (2 ^ ℓ : ℝ) / (ℓ : ℝ) * (Fintype.card S : ℝ) ^ (2 * 2 ^ k) +
            (2 ^ ℓ : ℝ) * (Fintype.card S : ℝ) ^ (2 ^ k) * (lam : ℝ)) * (n : ℝ))) := by ring
  · have hκ_pos : (0 : ℝ) < (κ : ℝ) := by
      have : 1 ≤ κ := one_le_card_boundedPowerset S (2 ^ k)
      exact_mod_cast this
    have hlog_le : Real.logb 2 (κ : ℝ) ≤ 2 * (2 ^ k : ℝ) * Real.logb 2 (Fintype.card S : ℝ) := by
      have hlog1 : Real.logb 2 (κ : ℝ) ≤
          Real.logb 2 (2 * (Fintype.card S : ℝ) ^ (2 ^ k)) :=
        Real.logb_le_logb_of_le (by norm_num) hκ_pos hκ_r
      have hS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := by
        exact_mod_cast (by omega : 0 < Fintype.card S)
      have hmul : Real.logb 2 (2 * (Fintype.card S : ℝ) ^ (2 ^ k)) =
          1 + (2 ^ k : ℝ) * Real.logb 2 (Fintype.card S : ℝ) := by
        rw [Real.logb_mul (by norm_num) (pow_ne_zero _ (ne_of_gt hS_pos)),
          Real.logb_self_eq_one (by norm_num), Real.logb_pow]
        push_cast
        rfl
      have hlogS : 1 ≤ Real.logb 2 (Fintype.card S : ℝ) := one_le_logb_two hS2
      have h2k : (1 : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast Nat.one_le_two_pow (n := k)
      nlinarith
    have hlogn_nn : 0 ≤ Real.logb 2 (n : ℝ) := logb_two_nonneg hn
    have hℓ_nn : (0 : ℝ) ≤ (ℓ : ℝ) := by positivity
    calc (c.depth : ℝ)
        ≤ 48 * (Real.logb 2 (κ : ℝ) * Real.logb 2 (n : ℝ) + (ℓ : ℝ)) := hd
      _ ≤ 48 * ((2 * (2 ^ k : ℝ) * Real.logb 2 (Fintype.card S : ℝ)) *
            Real.logb 2 (n : ℝ) + (ℓ : ℝ)) := by nlinarith
      _ ≤ 96 * (((2 ^ k : ℝ) * Real.logb 2 (Fintype.card S : ℝ) * Real.logb 2 (n : ℝ) +
            (ℓ : ℝ))) := by linarith

/-! ### Joint Non-Vacuity Witnesses (Section 3 Shift Transducer & 3-State Transducer) -/

/-- **Section 3 Example (1-Bit Right-Shift Transducer)**: A 2-state Mealy machine with `s₀ = false`
that outputs its previous input bit and shifts each incoming bit into its state (`0u10 ↦ 00u1`). -/
def shiftTransducer : MealyMachine Bool (Cslib.BitString 1) (Cslib.BitString 1) where
  s₀ := false
  trans _ σ := σ 0
  out s _ := fun _ ↦ s

/-- Concrete joint non-vacuity witness for `corollary_8`: produces a fully hazard-free circuit for
the 4-step shift transducer whose Kleene evaluation maps the ternary input `0 u 1 0` to `0 0 u 1`
without introducing spurious hazards. -/
theorem shiftTransducer_witness :
    ∃ c : Circuit Boolean.signature (4 * 1) (4 * 1),
      IsHazardFree c (shiftTransducer.transcriptionBits 4) ∧
      c.eval kleeneInterpretation ![.false, .unknown, .true, .false] =
        ![.false, .false, .unknown, .true] := by
  obtain ⟨c, hhf, _, _⟩ := corollary_8 (ℓ := 1) (m := 1) (n := 4) le_rfl le_rfl (by omega)
    shiftTransducer
  refine ⟨c, hhf, ?_⟩
  set x : TernaryString (4 * 1) := ![.false, .unknown, .true, .false]
  rw [(isHazardFree_iff _ _).mp hhf x]
  funext i
  rw [hazardFreeExt_apply]
  have hres : res x =
      {![false, false, true, false], ![false, true, true, false]} := by
    ext y
    simp only [mem_res_iff_infoLE, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hy
      have h0 : y 0 = false := by
        have h := hy 0
        change Value.InfoLE Value.false (Value.ofBool (y 0)) at h
        exact Value.ofBool_injective (Value.false_infoLE_iff.mp h)
      have h2 : y 2 = true := by
        have h := hy 2
        change Value.InfoLE Value.true (Value.ofBool (y 2)) at h
        exact Value.ofBool_injective (Value.true_infoLE_iff.mp h)
      have h3 : y 3 = false := by
        have h := hy 3
        change Value.InfoLE Value.false (Value.ofBool (y 3)) at h
        exact Value.ofBool_injective (Value.false_infoLE_iff.mp h)
      cases hy1 : y 1
      · left; funext t; fin_cases t <;> simp [h0, hy1, h2, h3]
      · right; funext t; fin_cases t <;> simp [h0, hy1, h2, h3]
    · rintro (rfl | rfl) <;> intro t <;> fin_cases t <;> decide
  rw [hres]
  have hval : ∀ y : Cslib.BitString 4, ∀ r : Fin 4,
      shiftTransducer.transcriptionBits 4 y (finProdFinEquiv (r, (0 : Fin 1))) =
        match r with
        | ⟨0, _⟩ => false
        | ⟨1, _⟩ => y 0
        | ⟨2, _⟩ => y 1
        | ⟨3, _⟩ => y 2 := by
    intro y r
    rw [MealyMachine.transcriptionBits_apply]
    fin_cases r <;>
      simp [shiftTransducer, MealyMachine.stateAt_zero, MealyMachine.stateAt_succ,
        unpackBlocks_apply, finProdFinEquiv]
  have hfin : ∀ r : Fin 4, finProdFinEquiv (r, (0 : Fin 1)) = r := by
    intro r
    fin_cases r <;> decide
  rw [superposeFamily_insert (Finset.singleton_nonempty _), superposeFamily_singleton,
    ← hfin i, hval, hval, hfin i]
  fin_cases i <;> simp

/-- Joint non-vacuity witness for `corollary_9` (and `theorem_27`): a 3-state counter transducer
modulo `3` satisfies `2 ^ 1 < |Fin 3|` and admits a `1`-bit hazard-free circuit satisfying the
explicit size and depth bounds of `corollary_9`. -/
theorem mod3Transducer_corollary_9_witness :
    let T : MealyMachine (Fin 3) (Cslib.BitString 1) (Cslib.BitString 1) :=
      { s₀ := 0
        trans := fun s σ ↦ if σ 0 then ⟨(s.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ else s
        out := fun s _ _ ↦ decide (s = 0) }
    ∃ c : Circuit Boolean.signature (4 * 1) (4 * 1),
      IsKBitHazardFree c (T.transcriptionBits 4) 1 ∧
      (c.size : ℝ) ≤ 384 * (((3 : ℝ) ^ 6 + 2 * (3 : ℝ) ^ 4 + 2 * (3 : ℝ) ^ 2 * 1) * 4) ∧
      (c.depth : ℝ) ≤ 96 * (2 * Real.logb 2 3 * Real.logb 2 4 + 1) := by
  intro T
  have hk : 2 ^ 1 < Fintype.card (Fin 3) := by decide
  obtain ⟨c, hkhf, hsz, hd⟩ := corollary_9 (k := 1) (ℓ := 1) (m := 1) (n := 4)
    le_rfl le_rfl (by omega) hk T
  refine ⟨c, hkhf, ?_, ?_⟩
  · simpa [Fintype.card_fin] using hsz
  · simpa [Fintype.card_fin] using hd

end Papers.lipics_itcs_2022_32
