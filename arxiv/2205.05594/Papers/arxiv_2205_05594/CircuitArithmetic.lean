module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivo Maffei, A. W. Roscoe, "Delay Encryption
   by Cubing", arXiv:2205.05594, https://arxiv.org/abs/2205.05594. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Computability.Circuit.Boolean.CarryLookahead
public import CslibFrontier.Computability.Circuit.Boolean.CarrySave.Reduce
public import CslibFrontier.Computability.Circuit.Boolean.Modular.Multiply
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2205_05594.CircuitCombinators
import CslibFrontier.Computability.Circuit.Boolean.Simps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Delay Encryption by Cubing: Fan-In-2 Arithmetic Circuits (Section 4.5 Propositions 1–3)

This module formalizes Propositions 1–3 of Section 4.5 of Ivo Maffei and A. W. Roscoe,
*Delay Encryption by Cubing* (`arXiv:2205.05594`, `main.tex`,
lines 788–796): exact addition, exact iterated addition via a width-growing carry-save tree,
and exact multiplication, all with fan-in-2 Boolean circuits (`Cslib.Circuits.Circuit
Cslib.Circuits.Boolean.signature`).

## Main definitions

* `Papers.arxiv_2205_05594.exactAddCircuit`: exact `(n + 1)`-bit adder for two `n`-bit numbers.
* `Papers.arxiv_2205_05594.iteratedAddCircuit`: exact iterated adder for `k` `n`-bit numbers
  using a width-growing binary carry-save tree finished by carry-lookahead addition.
* `Papers.arxiv_2205_05594.exactMulCircuit`: exact `2 * n`-bit multiplier for two `n`-bit numbers.

## Main results

* `Papers.arxiv_2205_05594.prop_addition_circuit`: Section 4.5 Proposition 1 (`main.tex:788-790`),
  depth `O(log n)` and size `O(n^2)`.
* `Papers.arxiv_2205_05594.prop_iterated_addition_circuit`: Section 4.5 Proposition 2
  (`main.tex:791-793`), depth `O(log n + log k)` and size `O(n * k + n^2)`.
* `Papers.arxiv_2205_05594.prop_multiplication_circuit`: Section 4.5 Proposition 3
  (`main.tex:794-796`), depth `O(log n)` and size `O(n^2)`.
-/

public section

namespace Papers.arxiv_2205_05594

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Proposition 1 (`main.tex:788-790`): Exact Addition Circuit -/

/-- Exact `(n + 1)`-bit adder for two `n`-bit numbers using `CslibFrontier`'s carry-lookahead
adder (`carryLookahead n` with carry-in `false`). -/
def exactAddCircuit (n : ℕ) : Circuit signature (n + n) (n + 1) :=
  (carryLookahead n).comp
    ((Circuit.id signature (n + n)).append (Circuit.oneGate (.const false) Fin.elim0))

/-- `exactAddCircuit n` computes the exact integer sum `bsVal x + bsVal y`. -/
theorem bsVal_eval_exactAddCircuit (n : ℕ) (x y : BitString n) :
    bsVal ((exactAddCircuit n).eval interpretation (Fin.append x y)) = bsVal x + bsVal y := by
  unfold exactAddCircuit
  rw [bsVal_eq, bsVal_eq, bsVal_eq, Circuit.eval_comp, Circuit.eval_append]
  have hid : (Circuit.id signature (n + n)).eval interpretation (Fin.append x y) =
      Fin.append x y := by
    simp [Circuit.id, Circuit.eval_wiring]
  have hconst : (Circuit.oneGate (.const false) Fin.elim0 : Circuit signature (n + n) 1).eval
      interpretation (Fin.append x y) = fun _ => false := by
    funext i; simp [Circuit.eval_oneGate, interpretation_const]
  rw [hid, hconst, val_eval_carryLookahead]
  simp

theorem size_exactAddCircuit_le (n : ℕ) :
    (exactAddCircuit n).size ≤ 20 * (n + 1) ^ 2 + 1 := by
  have h := size_carryLookahead_le n
  simp [exactAddCircuit]
  omega

theorem depth_exactAddCircuit_le (n : ℕ) :
    (exactAddCircuit n).depth ≤ 8 + 2 * Nat.clog 2 (n + 1) := by
  have h := depth_carryLookahead_le n
  have hcomp : (exactAddCircuit n).depth ≤ (carryLookahead n).depth +
      ((Circuit.id signature (n + n)).append (Circuit.oneGate (.const false) Fin.elim0)).depth :=
    Circuit.depth_comp_le _ _
  have happ : ((Circuit.id signature (n + n)).append
      (Circuit.oneGate (.const false) Fin.elim0)).depth ≤ 1 := by
    have h1 := Circuit.depth_append_le (Circuit.id signature (n + n))
      (Circuit.oneGate (.const false) Fin.elim0)
    have hid : (Circuit.id signature (n + n)).depth = 0 := Circuit.depth_wiring id
    have hc : (Circuit.oneGate (.const false) Fin.elim0 : Circuit signature (n + n) 1).depth = 1 :=
      Circuit.depth_oneGate _ _
    rw [hid, hc] at h1
    omega
  omega

/-- **Section 4.5 Proposition 1 (`main.tex:788-790`)**:
For every `n ≥ 2`, there is a fan-in-2 Boolean circuit computing the exact sum `x + y` of two
`n`-bit numbers with depth `O(log n)` and size `O(n^2)`. -/
theorem prop_addition_circuit :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ C : Circuit signature (n + n) (n + 1),
        C.FanInAtMost 2 ∧
        (∀ x y : BitString n, bsVal (C.eval interpretation (Fin.append x y)) = bsVal x + bsVal y) ∧
        (C.depth : ℝ) ≤ C₁ * Real.logb 2 n ∧
        (C.size : ℝ) ≤ C₂ * (n : ℝ) ^ 2 := by
  refine ⟨12, 81, by norm_num, by norm_num, fun n hn => ?_⟩
  refine ⟨exactAddCircuit n, Circuit.fanInAtMost_two _, bsVal_eval_exactAddCircuit n, ?_, ?_⟩
  · have hd : ((exactAddCircuit n).depth : ℝ) ≤ 8 + 2 * (Nat.clog 2 (n + 1) : ℝ) := by
      exact_mod_cast depth_exactAddCircuit_le n
    have hlog := clog_add_one_le_two_logb hn
    have h1le : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hmono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h2n
      rwa [Real.logb_self_eq_one (by norm_num)] at hmono
    linarith
  · have hs : ((exactAddCircuit n).size : ℝ) ≤ 20 * ((n : ℝ) + 1) ^ 2 + 1 := by
      exact_mod_cast size_exactAddCircuit_le n
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith

/-! ### Proposition 2 (`main.tex:791-793`): Exact Iterated Addition Circuit -/

/-- Exact non-overflowing carry-save 3-to-2 identity: whenever `bsVal x + bsVal y + bsVal z < 2^w`,
`bsVal (csaSum x y z) + bsVal (csaCarry x y z) = bsVal x + bsVal y + bsVal z`. -/
theorem csa3to2_exact {w : ℕ} (x y z : BitString w)
    (hlt : bsVal x + bsVal y + bsVal z < 2 ^ w) :
    bsVal (csaSum x y z) + bsVal (csaCarry x y z) = bsVal x + bsVal y + bsVal z := by
  have hle : bsVal (csaSum x y z) + bsVal (csaCarry x y z) ≤ bsVal x + bsVal y + bsVal z := by
    simp only [bsVal_eq_sum]
    have hcarry_le : ∑ i : Fin w, (csaCarry x y z i).toNat * 2 ^ i.val ≤
        ∑ i : Fin w, 2 * (maj3 (x i) (y i) (z i)).toNat * 2 ^ i.val := by
      cases w with
      | zero => simp
      | succ m =>
        rw [Fin.sum_univ_succ]
        have h0 : (csaCarry x y z 0).toNat * 2 ^ (0 : Fin (m + 1)).val = 0 := by
          simp [csaCarry]
        rw [h0, zero_add, Fin.sum_univ_castSucc]
        refine (le_of_eq ?_).trans (Nat.le_add_right _ _)
        refine Finset.sum_congr rfl fun i _ => ?_
        have hpos : 0 < i.succ.val := Nat.succ_pos i.val
        have hcsa : csaCarry x y z i.succ = maj3 (x i.castSucc) (y i.castSucc) (z i.castSucc) := by
          unfold csaCarry
          simp only [hpos, ↓reduceDIte]
          rfl
        rw [hcsa, Fin.val_succ, Fin.val_castSucc, pow_succ']
        ring
    have hsum : ∑ i : Fin w, (csaSum x y z i).toNat * 2 ^ i.val +
        ∑ i : Fin w, 2 * (maj3 (x i) (y i) (z i)).toNat * 2 ^ i.val =
        ∑ i : Fin w, (x i).toNat * 2 ^ i.val +
        ∑ i : Fin w, (y i).toNat * 2 ^ i.val +
        ∑ i : Fin w, (z i).toNat * 2 ^ i.val := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hbit := toNat_xor_add_two_mul_toNat_maj3 (x i) (y i) (z i)
      simp only [csaSum]
      have : ((x i ^^ y i) ^^ z i).toNat * 2 ^ i.val +
          2 * (maj3 (x i) (y i) (z i)).toNat * 2 ^ i.val =
          (((x i ^^ y i) ^^ z i).toNat + 2 * (maj3 (x i) (y i) (z i)).toNat) * 2 ^ i.val := by ring
      rw [this, hbit]
      ring
    omega
  have hmod := val_csaSum_add_val_csaCarry_mod x y z
  simp only [bsVal_eq] at hle hlt ⊢
  rw [← Nat.mod_eq_of_lt (hle.trans_lt hlt), hmod, Nat.mod_eq_of_lt hlt]

/-- Exact non-overflowing carry-save 4-to-2 identity: whenever `pairVal p₁ + pairVal p₂ < 2 ^ w`,
`pairVal ((csa4to2 w).eval interpretation (Fin.append p₁ p₂)) = pairVal p₁ + pairVal p₂`. -/
theorem pairVal_eval_csa4to2_exact {w : ℕ} (p₁ p₂ : BitString (w + w))
    (hlt : pairVal p₁ + pairVal p₂ < 2 ^ w) :
    pairVal ((csa4to2 w).eval interpretation (Fin.append p₁ p₂)) = pairVal p₁ + pairVal p₂ := by
  have hle : pairVal ((csa4to2 w).eval interpretation (Fin.append p₁ p₂)) ≤
      pairVal p₁ + pairVal p₂ := by
    have ha₁ : bsVal (BitString.fstBits p₁) + bsVal (BitString.sndBits p₁) = pairVal p₁ := by
      simp [pairVal, bsVal_eq]
    have ha₂ : bsVal (BitString.fstBits p₂) + bsVal (BitString.sndBits p₂) = pairVal p₂ := by
      simp [pairVal, bsVal_eq]
    have hlt1 : bsVal (BitString.fstBits p₁) + bsVal (BitString.sndBits p₁) +
        bsVal (BitString.fstBits p₂) < 2 ^ w := by omega
    have hstep1 := csa3to2_exact (BitString.fstBits p₁) (BitString.sndBits p₁)
      (BitString.fstBits p₂) hlt1
    have hlt2 : bsVal (BitString.sndBits p₂) +
        bsVal (csaSum (BitString.fstBits p₁) (BitString.sndBits p₁) (BitString.fstBits p₂)) +
        bsVal (csaCarry (BitString.fstBits p₁) (BitString.sndBits p₁) (BitString.fstBits p₂)) <
        2 ^ w := by omega
    have hstep2 := csa3to2_exact (BitString.sndBits p₂)
      (csaSum (BitString.fstBits p₁) (BitString.sndBits p₁) (BitString.fstBits p₂))
      (csaCarry (BitString.fstBits p₁) (BitString.sndBits p₁) (BitString.fstBits p₂)) hlt2
    have h1 : (Fin.append p₁ p₂ ∘ csa4to2FirstIn w) =
        Fin.append (BitString.fstBits p₁)
          (Fin.append (BitString.sndBits p₁) (BitString.fstBits p₂)) := by
      funext i
      refine Fin.addCases ?_ ?_ i
      · intro j
        change Fin.append p₁ p₂ (csa4to2FirstIn w (Fin.castAdd (w + w) j)) =
          Fin.append (BitString.fstBits p₁) _ (Fin.castAdd (w + w) j)
        rw [Fin.append_left]
        unfold csa4to2FirstIn
        rw [Fin.append_left]
        change Fin.append p₁ p₂ (Fin.castAdd (w + w) (Fin.castAdd w j)) = p₁ (Fin.castAdd w j)
        rw [Fin.append_left]
      · intro j
        refine Fin.addCases ?_ ?_ j
        · intro k
          change Fin.append p₁ p₂ (csa4to2FirstIn w (Fin.natAdd w (Fin.castAdd w k))) =
            Fin.append _ (Fin.append (BitString.sndBits p₁) _) (Fin.natAdd w (Fin.castAdd w k))
          rw [Fin.append_right, Fin.append_left]
          unfold csa4to2FirstIn
          rw [Fin.append_right, Fin.append_left]
          change Fin.append p₁ p₂ (Fin.castAdd (w + w) (Fin.natAdd w k)) = p₁ (Fin.natAdd w k)
          rw [Fin.append_left]
        · intro k
          change Fin.append p₁ p₂ (csa4to2FirstIn w (Fin.natAdd w (Fin.natAdd w k))) =
            Fin.append _ (Fin.append _ (BitString.fstBits p₂)) (Fin.natAdd w (Fin.natAdd w k))
          rw [Fin.append_right, Fin.append_right]
          unfold csa4to2FirstIn
          rw [Fin.append_right, Fin.append_right]
          change Fin.append p₁ p₂ (Fin.natAdd (w + w) (Fin.castAdd w k)) = p₂ (Fin.castAdd w k)
          rw [Fin.append_right]
    have h2 : (Fin.append p₁ p₂ ∘ Fin.natAdd (w + w) ∘ Fin.natAdd w) = BitString.sndBits p₂ := by
      funext i
      change Fin.append p₁ p₂ (Fin.natAdd (w + w) (Fin.natAdd w i)) = p₂ (Fin.natAdd w i)
      rw [Fin.append_right]
    have heval : pairVal ((csa4to2 w).eval interpretation (Fin.append p₁ p₂)) =
        bsVal (csaSum (BitString.sndBits p₂)
          (csaSum (BitString.fstBits p₁) (BitString.sndBits p₁) (BitString.fstBits p₂))
          (csaCarry (BitString.fstBits p₁) (BitString.sndBits p₁) (BitString.fstBits p₂))) +
        bsVal (csaCarry (BitString.sndBits p₂)
          (csaSum (BitString.fstBits p₁) (BitString.sndBits p₁) (BitString.fstBits p₂))
          (csaCarry (BitString.fstBits p₁) (BitString.sndBits p₁) (BitString.fstBits p₂))) := by
      simp only [csa4to2, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_wiring,
        eval_csa3to2, pairVal_append, bsVal_eq, h1, h2,
        BitString.fstBits_append, BitString.sndBits_append]
    rw [heval, hstep2]
    omega
  have hmod := pairVal_eval_csa4to2_mod p₁ p₂
  rw [← Nat.mod_eq_of_lt (hle.trans_lt hlt), hmod, Nat.mod_eq_of_lt hlt]

/-- Zero-extend both components of a carry-save pair from width `w` to width `w + 1` using one
shared constant false gate. -/
def extendPairCircuit (w : ℕ) : Circuit signature (w + w) ((w + 1) + (w + 1)) :=
  (Circuit.wiring signature fun i : Fin ((w + 1) + (w + 1)) =>
      Fin.addCases
        (fun j : Fin (w + 1) =>
          if hj : j.val < w then Fin.castAdd 1 (Fin.castAdd w ⟨j.val, hj⟩)
          else Fin.natAdd (w + w) (0 : Fin 1))
        (fun j : Fin (w + 1) =>
          if hj : j.val < w then Fin.castAdd 1 (Fin.natAdd w ⟨j.val, hj⟩)
          else Fin.natAdd (w + w) (0 : Fin 1))
        i).comp
    ((Circuit.id signature (w + w)).append (Circuit.oneGate (.const false) Fin.elim0))

theorem pairVal_eval_extendPairCircuit (w : ℕ) (p : BitString (w + w)) :
    pairVal ((extendPairCircuit w).eval interpretation p) = pairVal p := by
  have hfst : BitString.fstBits ((extendPairCircuit w).eval interpretation p) =
      BitString.zeroExtend (d' := w + 1) (BitString.fstBits p) := by
    funext j
    change ((extendPairCircuit w).eval interpretation p) (Fin.castAdd (w + 1) j) =
      BitString.zeroExtend (d' := w + 1) (BitString.fstBits p) j
    simp only [extendPairCircuit, Circuit.eval_comp, Circuit.eval_wiring,
      Circuit.eval_append, Circuit.id, Function.comp_apply, Fin.addCases_left,
      BitString.zeroExtend]
    by_cases hj : j.val < w
    · simp only [hj, ↓reduceDIte, Fin.append_left]
      rfl
    · simp only [hj, ↓reduceDIte, Fin.append_right, Circuit.eval_oneGate, interpretation_const]
  have hsnd : BitString.sndBits ((extendPairCircuit w).eval interpretation p) =
      BitString.zeroExtend (d' := w + 1) (BitString.sndBits p) := by
    funext j
    change ((extendPairCircuit w).eval interpretation p) (Fin.natAdd (w + 1) j) =
      BitString.zeroExtend (d' := w + 1) (BitString.sndBits p) j
    simp only [extendPairCircuit, Circuit.eval_comp, Circuit.eval_wiring,
      Circuit.eval_append, Circuit.id, Function.comp_apply, Fin.addCases_right,
      BitString.zeroExtend]
    by_cases hj : j.val < w
    · simp only [hj, ↓reduceDIte, Fin.append_left]
      rfl
    · simp only [hj, ↓reduceDIte, Fin.append_right, Circuit.eval_oneGate, interpretation_const]
  unfold pairVal
  rw [hfst, hsnd]
  simpa [bsVal_eq] using congrArg₂ (· + ·) (bsVal_zeroExtend (Nat.le_succ w) (BitString.fstBits p))
    (bsVal_zeroExtend (Nat.le_succ w) (BitString.sndBits p))

theorem size_extendPairCircuit (w : ℕ) : (extendPairCircuit w).size = 1 := by
  simp [extendPairCircuit]

theorem depth_extendPairCircuit_le (w : ℕ) : (extendPairCircuit w).depth ≤ 1 := by
  circuit_bound [extendPairCircuit]

/-- Split a sum over `Fin (2 ^ (r + 1))` into its lower and upper halves of size `2 ^ r`. -/
private lemma sum_fin_pow_succ {α : Type*} [AddCommMonoid α] (r : ℕ)
    (f : Fin (2 ^ (r + 1)) → α) :
    ∑ i : Fin (2 ^ (r + 1)), f i =
      (∑ i : Fin (2 ^ r), f ⟨i.val, by have := i.isLt; rw [pow_succ']; omega⟩) +
      (∑ i : Fin (2 ^ r), f ⟨i.val + 2 ^ r, by have := i.isLt; rw [pow_succ']; omega⟩) := by
  let g : ℕ → α := fun k => if hk : k < 2 ^ (r + 1) then f ⟨k, hk⟩ else 0
  have hL : ∑ i : Fin (2 ^ (r + 1)), f i = ∑ k ∈ Finset.range (2 ^ (r + 1)), g k := by
    rw [← Fin.sum_univ_eq_sum_range g (2 ^ (r + 1))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [g, i.isLt]
  have h1 : ∑ i : Fin (2 ^ r), f ⟨i.val, by have := i.isLt; rw [pow_succ']; omega⟩ =
      ∑ k ∈ Finset.range (2 ^ r), g k := by
    rw [← Fin.sum_univ_eq_sum_range g (2 ^ r)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hk : i.val < 2 ^ (r + 1) := by have := i.isLt; rw [pow_succ']; omega
    simp [g, hk]
  have h2 : ∑ i : Fin (2 ^ r), f ⟨i.val + 2 ^ r, by have := i.isLt; rw [pow_succ']; omega⟩ =
      ∑ k ∈ Finset.range (2 ^ r), g (2 ^ r + k) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => g (2 ^ r + k)) (2 ^ r)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hk : 2 ^ r + i.val < 2 ^ (r + 1) := by have := i.isLt; rw [pow_succ']; omega
    simp only [g, hk, ↓reduceDIte]
    congr 1; exact Fin.ext (Nat.add_comm _ _)
  rw [hL, h1, h2]
  have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ', two_mul]
  rw [hpow, Finset.sum_range_add]

/-- Width-growing binary carry-save reduction tree combining `2 ^ r` carry-save pair circuits
of width `w` into a single carry-save pair circuit of width `w + r`. -/
def csaTree (n : ℕ) : (r w : ℕ) → (Fin (2 ^ r) → Circuit signature n (w + w)) →
    Circuit signature n ((w + r) + (w + r))
  | 0, w, cs => cs ⟨0, by norm_num⟩
  | r + 1, w, cs =>
    let leftTree := csaTree n r w (fun i => cs ⟨i.val, by have := i.isLt; rw [pow_succ']; omega⟩)
    let rightTree := csaTree n r w (fun i => cs ⟨i.val + 2 ^ r, by
      have := i.isLt; rw [pow_succ']; omega⟩)
    (csa4to2 (w + r + 1)).comp
      (((extendPairCircuit (w + r)).comp leftTree).append
        ((extendPairCircuit (w + r)).comp rightTree))

theorem pairVal_eval_csaTree {n r w : ℕ} (cs : Fin (2 ^ r) → Circuit signature n (w + w))
    (x : BitString n) (hlt : ∀ i, pairVal ((cs i).eval interpretation x) < 2 ^ w) :
    pairVal ((csaTree n r w cs).eval interpretation x) =
      ∑ i : Fin (2 ^ r), pairVal ((cs i).eval interpretation x) := by
  induction r with
  | zero =>
    simp [csaTree]
  | succ r ih =>
    set csL : Fin (2 ^ r) → Circuit signature n (w + w) :=
      fun i => cs ⟨i.val, by have := i.isLt; rw [pow_succ']; omega⟩
    set csR : Fin (2 ^ r) → Circuit signature n (w + w) :=
      fun i => cs ⟨i.val + 2 ^ r, by have := i.isLt; rw [pow_succ']; omega⟩
    have ihL := ih csL (fun i => hlt _)
    have ihR := ih csR (fun i => hlt _)
    have hL_lt : pairVal ((csaTree n r w csL).eval interpretation x) < 2 ^ (w + r) := by
      rw [ihL]
      calc ∑ i : Fin (2 ^ r), pairVal ((csL i).eval interpretation x)
          < ∑ _i : Fin (2 ^ r), 2 ^ w :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hlt _)
        _ = 2 ^ r * 2 ^ w := by simp
        _ = 2 ^ (w + r) := by rw [pow_add, mul_comm]
    have hR_lt : pairVal ((csaTree n r w csR).eval interpretation x) < 2 ^ (w + r) := by
      rw [ihR]
      calc ∑ i : Fin (2 ^ r), pairVal ((csR i).eval interpretation x)
          < ∑ _i : Fin (2 ^ r), 2 ^ w :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hlt _)
        _ = 2 ^ r * 2 ^ w := by simp
        _ = 2 ^ (w + r) := by rw [pow_add, mul_comm]
    have hsum_lt :
        pairVal (((extendPairCircuit (w + r)).comp (csaTree n r w csL)).eval interpretation x) +
        pairVal (((extendPairCircuit (w + r)).comp (csaTree n r w csR)).eval interpretation x) <
        2 ^ (w + r + 1) := by
      rw [Circuit.eval_comp, Circuit.eval_comp, pairVal_eval_extendPairCircuit,
        pairVal_eval_extendPairCircuit, pow_succ']
      omega
    have hstep : pairVal ((csaTree n (r + 1) w cs).eval interpretation x) =
        pairVal ((csaTree n r w csL).eval interpretation x) +
        pairVal ((csaTree n r w csR).eval interpretation x) := by
      change pairVal (((csa4to2 (w + r + 1)).comp
        (((extendPairCircuit (w + r)).comp (csaTree n r w csL)).append
          ((extendPairCircuit (w + r)).comp (csaTree n r w csR)))).eval interpretation x) = _
      rw [Circuit.eval_comp, Circuit.eval_append, pairVal_eval_csa4to2_exact _ _ hsum_lt,
        Circuit.eval_comp, Circuit.eval_comp, pairVal_eval_extendPairCircuit,
        pairVal_eval_extendPairCircuit]
    rw [hstep, ihL, ihR]
    exact (sum_fin_pow_succ r (fun i => pairVal ((cs i).eval interpretation x))).symm

/-- Exact linear-in-`2^r * w` size bound for `csaTree`:
`size + 40 * (w + r) + 82 ≤ (∑ i, (cs i).size) + (40 * w + 82) * 2 ^ r`. -/
theorem size_csaTree_le {n r w : ℕ} (cs : Fin (2 ^ r) → Circuit signature n (w + w)) :
    (csaTree n r w cs).size + 40 * (w + r) + 82 ≤
      (∑ i : Fin (2 ^ r), (cs i).size) + (40 * w + 82) * 2 ^ r := by
  induction r with
  | zero =>
    have hsum : ∑ i : Fin (2 ^ 0), (cs i).size = (cs ⟨0, by norm_num⟩).size := by simp
    simp only [csaTree, pow_zero, Nat.add_zero, mul_one, hsum]
    omega
  | succ r ih =>
    set csL : Fin (2 ^ r) → Circuit signature n (w + w) :=
      fun i => cs ⟨i.val, by have := i.isLt; rw [pow_succ']; omega⟩
    set csR : Fin (2 ^ r) → Circuit signature n (w + w) :=
      fun i => cs ⟨i.val + 2 ^ r, by have := i.isLt; rw [pow_succ']; omega⟩
    have ihL := ih csL
    have ihR := ih csR
    have hcsa : (csa4to2 (w + r + 1)).size ≤ 40 * (w + r + 1) := size_csa4to2_le _
    have hsize : (csaTree n (r + 1) w cs).size =
        (csa4to2 (w + r + 1)).size + ((csaTree n r w csL).size + 1) +
          ((csaTree n r w csR).size + 1) := by
      change ((csa4to2 (w + r + 1)).comp
        (((extendPairCircuit (w + r)).comp (csaTree n r w csL)).append
          ((extendPairCircuit (w + r)).comp (csaTree n r w csR)))).size = _
      rw [Circuit.size_comp, Circuit.size_append, Circuit.size_comp, Circuit.size_comp,
        size_extendPairCircuit]
      ring
    have hsum : ∑ i : Fin (2 ^ (r + 1)), (cs i).size =
        ∑ i : Fin (2 ^ r), (csL i).size + ∑ i : Fin (2 ^ r), (csR i).size :=
      sum_fin_pow_succ r (fun i => (cs i).size)
    have hpow : (40 * w + 82) * 2 ^ (r + 1) = 2 * ((40 * w + 82) * 2 ^ r) := by
      rw [pow_succ']; ring
    rw [hsize, hsum, hpow]
    omega

/-- Depth bound for `csaTree`: at most `D + 13 * r`. -/
theorem depth_csaTree_le {n r w D : ℕ} (cs : Fin (2 ^ r) → Circuit signature n (w + w))
    (hD : ∀ i, (cs i).depth ≤ D) :
    (csaTree n r w cs).depth ≤ D + 13 * r := by
  induction r with
  | zero => simpa [csaTree] using hD ⟨0, by norm_num⟩
  | succ r ih =>
    set csL : Fin (2 ^ r) → Circuit signature n (w + w) :=
      fun i => cs ⟨i.val, by have := i.isLt; rw [pow_succ']; omega⟩
    set csR : Fin (2 ^ r) → Circuit signature n (w + w) :=
      fun i => cs ⟨i.val + 2 ^ r, by have := i.isLt; rw [pow_succ']; omega⟩
    have ihL := ih csL (fun i => hD _)
    have ihR := ih csR (fun i => hD _)
    have h1 := Circuit.depth_comp_le (csa4to2 (w + r + 1))
      (((extendPairCircuit (w + r)).comp (csaTree n r w csL)).append
        ((extendPairCircuit (w + r)).comp (csaTree n r w csR)))
    have h2 := Circuit.depth_append_le
      ((extendPairCircuit (w + r)).comp (csaTree n r w csL))
      ((extendPairCircuit (w + r)).comp (csaTree n r w csR))
    have hL := Circuit.depth_comp_le (extendPairCircuit (w + r)) (csaTree n r w csL)
    have hR := Circuit.depth_comp_le (extendPairCircuit (w + r)) (csaTree n r w csR)
    have hext := depth_extendPairCircuit_le (w + r)
    have hcsa := depth_csa4to2_le (w + r + 1)
    change ((csa4to2 (w + r + 1)).comp
      (((extendPairCircuit (w + r)).comp (csaTree n r w csL)).append
        ((extendPairCircuit (w + r)).comp (csaTree n r w csR)))).depth ≤ _
    omega

/-- Leaf carry-save pair circuit for operand `i` of `iteratedAddCircuit k n`. -/
private def iterAddLeaf (k n : ℕ) (i : Fin (2 ^ Nat.clog 2 k)) :
    Circuit signature (k * n) (n + n) :=
  if hi : i.val < k then
    pairWithZero (sliceCircuit (k * n) (i.val * n) n (by
      have : (i.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n hi
      linarith))
  else
    zeroPairCircuit (k * n) n

/-- Exact iterated addition circuit summing `k` `n`-bit numbers (concatenated as a `k * n`-bit
input) into `n + Nat.clog 2 k` output bits. For `k = 1`, returns a pure identity wiring. -/
def iteratedAddCircuit (k n : ℕ) : Circuit signature (k * n) (n + Nat.clog 2 k) :=
  if hk : k = 1 then
    Circuit.wiring signature fun i : Fin (n + Nat.clog 2 k) =>
      ⟨i.val, by
        subst hk
        have hclog : Nat.clog 2 1 = 0 := by simp
        have hi := i.isLt
        omega⟩
  else
    let r := Nat.clog 2 k
    (carryLookaheadAdd (n + r)).comp (csaTree (k * n) r n (iterAddLeaf k n))

/-- Pack a tuple `xs : Fin k → BitString n` into a single `BitString (k * n)`. -/
def packWords {k n : ℕ} (xs : Fin k → BitString n) : BitString (k * n) :=
  fun j =>
    if hn : 0 < n then
      xs ⟨j.val / n, (Nat.div_lt_iff_lt_mul hn).mpr j.isLt⟩ ⟨j.val % n, Nat.mod_lt _ hn⟩
    else False.elim (by have := j.isLt; simp [Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hn)] at this)

/-- Coordinate access for `packWords xs`. -/
theorem packWords_apply {k n : ℕ} (xs : Fin k → BitString n) (j : Fin (k * n)) (hn : 0 < n) :
    packWords xs j =
      xs ⟨j.val / n, (Nat.div_lt_iff_lt_mul hn).mpr j.isLt⟩ ⟨j.val % n, Nat.mod_lt _ hn⟩ := by
  unfold packWords
  simp only [hn, ↓reduceDIte]

/-- Block-offset coordinate access for `packWords xs`. -/
theorem packWords_apply_add {k n : ℕ} (xs : Fin k → BitString n) (i : Fin k) (r : Fin n)
    (h : i.val * n + r.val < k * n) :
    packWords xs ⟨i.val * n + r.val, h⟩ = xs i r := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 r)
  rw [packWords_apply xs _ hn]
  have hdiv : (i.val * n + r.val) / n = i.val := by
    rw [Nat.mul_comm i.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
  have hmod : (i.val * n + r.val) % n = r.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  congr 1
  · exact Fin.ext hdiv
  · exact Fin.ext hmod

/-- Slicing `packWords xs` at `[i * n, i * n + n)` recovers `xs i`. -/
theorem eval_slice_packWords {k n : ℕ} (xs : Fin k → BitString n) (i : Fin k)
    (h : i.val * n + n ≤ k * n) :
    (sliceCircuit (k * n) (i.val * n) n h).eval interpretation (packWords xs) = xs i := by
  funext j
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 j)
  rw [eval_sliceCircuit]
  simp only [packWords, hn, ↓reduceDIte]
  have hdiv : (i.val * n + j.val) / n = i.val := by
    rw [Nat.mul_comm i.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (i.val * n + j.val) % n = j.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  congr 1
  · exact Fin.ext hdiv
  · exact Fin.ext hmod

/-- Exact correctness of `iteratedAddCircuit k n` for `k ≥ 1`: computes
`∑ i : Fin k, bsVal (xs i)`. -/
theorem bsVal_eval_iteratedAddCircuit {k n : ℕ} (hk : 1 ≤ k) (xs : Fin k → BitString n) :
    bsVal ((iteratedAddCircuit k n).eval interpretation (packWords xs)) =
      ∑ i : Fin k, bsVal (xs i) := by
  by_cases hk1 : k = 1
  · subst hk1
    simp only [iteratedAddCircuit, ↓reduceDIte, Circuit.eval_wiring, Fin.sum_univ_one]
    have hclog : Nat.clog 2 1 = 0 := by simp
    have hfun : (packWords xs ∘ fun i : Fin (n + Nat.clog 2 1) =>
        (⟨i.val, by have hi := i.isLt; omega⟩ : Fin (1 * n))) =
        fun i : Fin (n + Nat.clog 2 1) =>
          xs 0 ⟨i.val, by have hi := i.isLt; omega⟩ := by
      funext i
      have hilt : i.val < n := by have hi := i.isLt; omega
      have hn : 0 < n := by omega
      simp only [Function.comp_apply, packWords, hn, ↓reduceDIte]
      congr 1
      · exact Fin.ext (Nat.div_eq_of_lt hilt)
      · exact Fin.ext (Nat.mod_eq_of_lt hilt)
    rw [hfun]
    simp only [bsVal_eq_sum]
    refine Finset.sum_bij (fun i _ => ⟨i.val, by have hi := i.isLt; omega⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (congrArg Fin.val h))
      (fun j _ => ⟨⟨j.val, by have hj := j.isLt; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  · simp only [iteratedAddCircuit, hk1, ↓reduceDIte]
    set r := Nat.clog 2 k
    have hleaf_val : ∀ i : Fin (2 ^ r),
        pairVal ((iterAddLeaf k n i).eval interpretation (packWords xs)) =
          if hi : i.val < k then bsVal (xs ⟨i.val, hi⟩) else 0 := by
      intro i
      by_cases hi : i.val < k
      · simp only [iterAddLeaf, hi, ↓reduceDIte, pairVal_eval_pairWithZero]
        have hslice := eval_slice_packWords xs ⟨i.val, hi⟩ (by
          have : (i.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n hi
          linarith)
        rw [hslice]
      · simp only [iterAddLeaf, hi, ↓reduceDIte, eval_zeroPairCircuit, pairVal]
        have h1 : BitString.fstBits (fun _ : Fin (n + n) => false) = fun _ => false := rfl
        have h2 : BitString.sndBits (fun _ : Fin (n + n) => false) = fun _ => false := rfl
        rw [h1, h2]
        simp [BitString.val_equivFin_false]
    have hleaf_lt : ∀ i : Fin (2 ^ r),
        pairVal ((iterAddLeaf k n i).eval interpretation (packWords xs)) < 2 ^ n := by
      intro i
      rw [hleaf_val i]
      by_cases hi : i.val < k
      · simp only [hi, ↓reduceDIte]; exact (BitString.equivFin n _).isLt
      · simp only [hi, ↓reduceDIte]; exact Nat.two_pow_pos n
    rw [Circuit.eval_comp, bsVal_eq, val_eval_carryLookaheadAdd_pair,
      pairVal_eval_csaTree (iterAddLeaf k n) (packWords xs) hleaf_lt]
    have hsum_eq : ∑ i : Fin (2 ^ r),
        pairVal ((iterAddLeaf k n i).eval interpretation (packWords xs)) =
        ∑ i : Fin k, bsVal (xs i) := by
      simp_rw [hleaf_val]
      have hkle : k ≤ 2 ^ r := Nat.le_pow_clog (by omega) k
      rw [Fin.sum_univ_eq_sum_range (fun m => if hi : m < k then bsVal (xs ⟨m, hi⟩) else 0) (2 ^ r)]
      rw [← Finset.sum_subset (Finset.range_mono hkle)]
      · rw [← Fin.sum_univ_eq_sum_range (fun m => if hi : m < k then bsVal (xs ⟨m, hi⟩) else 0) k]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [i.isLt]
      · intro m _ hmnot
        have hge : ¬ (m < k) := by simpa [Finset.mem_range] using hmnot
        simp [hge]
    rw [hsum_eq]
    have hlt_total : ∑ i : Fin k, bsVal (xs i) < 2 ^ (n + r) := by
      calc ∑ i : Fin k, bsVal (xs i)
          < ∑ _i : Fin k, 2 ^ n :=
            Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp
              (by omega))) (fun i _ => (BitString.equivFin n _).isLt)
        _ = k * 2 ^ n := by simp
        _ ≤ 2 ^ r * 2 ^ n := Nat.mul_le_mul_right _ (Nat.le_pow_clog (by omega) k)
        _ = 2 ^ (n + r) := by rw [pow_add, mul_comm]
    exact Nat.mod_eq_of_lt hlt_total

theorem size_iteratedAddCircuit_le {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (iteratedAddCircuit k n).size ≤ 500 * (n * k + n ^ 2) := by
  by_cases hk1 : k = 1
  · simp [iteratedAddCircuit, hk1]
  · simp only [iteratedAddCircuit, hk1, ↓reduceDIte]
    set r := Nat.clog 2 k
    have h2r_lt : 2 ^ r < 2 * k := by
      have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (by
        intro h0
        have := Nat.le_pow_clog (by omega : 1 < 2) k
        change k ≤ 2 ^ r at this
        rw [h0] at this; omega)
      have hpred : 2 ^ (r - 1) < k := by
        by_contra hle
        have hclog : r ≤ r - 1 := Nat.clog_le_of_le_pow (Nat.le_of_not_lt hle)
        omega
      have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hr1, pow_succ']
      omega
    have hleaf_size : ∀ i : Fin (2 ^ r), (iterAddLeaf k n i).size = 1 := by
      intro i
      by_cases hi : i.val < k <;>
        simp [iterAddLeaf, hi, size_pairWithZero, size_sliceCircuit, size_zeroPairCircuit]
    have htree := size_csaTree_le (iterAddLeaf k n)
    have hsum_leaf : (∑ i : Fin (2 ^ r), (iterAddLeaf k n i).size) = 2 ^ r := by
      simp_rw [hleaf_size]
      simp
    have hcla := size_carryLookaheadAdd_le (n + r)
    have hr_sq : r ^ 2 ≤ 4 * k := clog_sq_le_four_mul k
    have hr_le : r ≤ k := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
    have hsq_bound : (n + r + 1) ^ 2 ≤ 12 * (n * k + n ^ 2) := by
      have h1 : 1 ≤ n ^ 2 := by
        calc 1 = 1 * 1 := rfl
          _ ≤ n * n := Nat.mul_le_mul hn hn
          _ = n ^ 2 := (sq n).symm
      have h2 : n ≤ n ^ 2 := by
        calc n = n * 1 := (mul_one n).symm
          _ ≤ n * n := Nat.mul_le_mul_left n hn
          _ = n ^ 2 := (sq n).symm
      have h3 : k ≤ n * k := Nat.le_mul_of_pos_left k hn
      have hnr : n * r ≤ n * k := Nat.mul_le_mul_left n hr_le
      have hr1 : r ≤ n * k := hr_le.trans h3
      have hr2 : r ^ 2 ≤ 4 * (n * k) := hr_sq.trans (Nat.mul_le_mul_left 4 h3)
      have hexp : (n + r + 1) ^ 2 = n ^ 2 + 2 * (n * r) + 2 * n + r ^ 2 + 2 * r + 1 := by ring
      omega
    have hcomp : ((carryLookaheadAdd (n + r)).comp (csaTree (k * n) r n (iterAddLeaf k n))).size =
        (csaTree (k * n) r n (iterAddLeaf k n)).size + (carryLookaheadAdd (n + r)).size :=
      Circuit.size_comp _ _
    change ((carryLookaheadAdd (n + r)).comp (csaTree (k * n) r n (iterAddLeaf k n))).size ≤ _
    rw [hcomp]
    have htree_le : (csaTree (k * n) r n (iterAddLeaf k n)).size ≤ 246 * (n * k) := by
      have hle1 : (csaTree (k * n) r n (iterAddLeaf k n)).size ≤ (40 * n + 83) * 2 ^ r := by
        change (csaTree (k * n) r n (iterAddLeaf k n)).size + 40 * (n + r) + 82 ≤
          (∑ i : Fin (2 ^ r), (iterAddLeaf k n i).size) + (40 * n + 82) * 2 ^ r at htree
        rw [hsum_leaf] at htree
        have : 2 ^ r + (40 * n + 82) * 2 ^ r = (40 * n + 83) * 2 ^ r := by ring
        omega
      have hle2 : (40 * n + 83) * 2 ^ r ≤ (40 * n + 83) * (2 * k) :=
        Nat.mul_le_mul_left _ h2r_lt.le
      have hk_le : k ≤ n * k := Nat.le_mul_of_pos_left k hn
      have hle3 : (40 * n + 83) * (2 * k) = 80 * (n * k) + 166 * k := by ring
      omega
    have hcla_le : (carryLookaheadAdd (n + r)).size ≤ 21 * (12 * (n * k + n ^ 2)) :=
      hcla.trans (Nat.mul_le_mul_left 21 hsq_bound)
    omega

theorem depth_iteratedAddCircuit_le {k n : ℕ} :
    (iteratedAddCircuit k n).depth ≤
      (if k = 1 then 0 else 9 + 2 * Nat.clog 2 (n + Nat.clog 2 k + 1) + 13 * Nat.clog 2 k) := by
  by_cases hk1 : k = 1
  · simp [iteratedAddCircuit, hk1]
  · simp only [iteratedAddCircuit, hk1, ↓reduceDIte, ↓reduceIte]
    set r := Nat.clog 2 k
    have hleaf_d : ∀ i : Fin (2 ^ r), (iterAddLeaf k n i).depth ≤ 1 := by
      intro i
      by_cases hi : i.val < k
      · simp only [iterAddLeaf, hi, ↓reduceDIte]
        have := depth_pairWithZero_le (sliceCircuit (k * n) (i.val * n) n (by
          have : (i.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n hi; linarith))
        simpa [depth_sliceCircuit] using this
      · simp only [iterAddLeaf, hi, ↓reduceDIte]
        exact depth_zeroPairCircuit_le
    have htree := depth_csaTree_le (iterAddLeaf k n) hleaf_d
    change (csaTree (k * n) r n (iterAddLeaf k n)).depth ≤ _ at htree
    have hcla := depth_carryLookaheadAdd_le (n + r)
    have hcomp := Circuit.depth_comp_le (carryLookaheadAdd (n + r))
      (csaTree (k * n) r n (iterAddLeaf k n))
    change ((carryLookaheadAdd (n + r)).comp (csaTree (k * n) r n (iterAddLeaf k n))).depth ≤
      9 + 2 * Nat.clog 2 (n + r + 1) + 13 * r
    omega

/-- **Section 4.5 Proposition 2 (`main.tex:791-793`)**:
For all `n ≥ 1` and `k ≥ 1`, there is a fan-in-2 Boolean circuit computing the exact sum
`∑ i : Fin k, x_i` of `k` `n`-bit numbers with depth `O(log n + log k)` and size
`O(n * k + n^2)`. -/
theorem prop_iterated_addition_circuit :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      ∃ C : Circuit signature (k * n) (n + Nat.clog 2 k),
        C.FanInAtMost 2 ∧
        (∀ xs : Fin k → BitString n,
          bsVal (C.eval interpretation (packWords xs)) = ∑ i : Fin k, bsVal (xs i)) ∧
        (C.depth : ℝ) ≤ C₁ * (Real.logb 2 n + Real.logb 2 k) ∧
        (C.size : ℝ) ≤ C₂ * ((n : ℝ) * (k : ℝ) + (n : ℝ) ^ 2) := by
  refine ⟨45, 500, by norm_num, by norm_num, fun n k hn hk => ?_⟩
  refine ⟨iteratedAddCircuit k n, Circuit.fanInAtMost_two _,
    bsVal_eval_iteratedAddCircuit hk, ?_, ?_⟩
  · have hd := depth_iteratedAddCircuit_le (k := k) (n := n)
    by_cases hk1 : k = 1
    · subst hk1
      simp only [↓reduceIte, Nat.le_zero] at hd
      rw [hd]
      have hlogn : 0 ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
      simp only [Nat.cast_zero, Nat.cast_one, Real.logb_one, add_zero]
      linarith
    · simp only [hk1, ↓reduceIte] at hd
      have hk2 : 2 ≤ k := by omega
      have h1k : (1 : ℝ) ≤ Real.logb 2 (k : ℝ) := by
        have hmono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num)
          (show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk2)
        rwa [Real.logb_self_eq_one (by norm_num)] at hmono
      have hlogn_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
      have hclog_k : (Nat.clog 2 k : ℝ) ≤ 2 * Real.logb 2 (k : ℝ) := by
        have hle : Nat.clog 2 k ≤ Nat.clog 2 (k + 1) := Nat.clog_mono_right 2 (Nat.le_succ k)
        exact (by exact_mod_cast hle : (Nat.clog 2 k : ℝ) ≤ _).trans (clog_add_one_le_two_logb hk2)
      have hclog_sum : (Nat.clog 2 (n + Nat.clog 2 k + 1) : ℝ) ≤
          1 + 2 * (Real.logb 2 (n : ℝ) + Real.logb 2 (k : ℝ)) := by
        have hnk : n + Nat.clog 2 k + 1 ≤ 2 * n * k := by
          have hr : Nat.clog 2 k ≤ k := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
          nlinarith
        have h1 : Nat.clog 2 (n + Nat.clog 2 k + 1) ≤ Nat.clog 2 (2 * n * k) :=
          Nat.clog_mono_right 2 hnk
        have h2 : Nat.clog 2 (2 * n * k) ≤ Nat.clog 2 (n * k) + 1 := by
          rw [show 2 * n * k = 2 * (n * k) by ring]
          apply Nat.clog_le_of_le_pow
          rw [pow_succ']
          exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by omega) (n * k))
        have hnk2 : 2 ≤ n * k := by nlinarith
        have h3 : (Nat.clog 2 (n * k) : ℝ) ≤ 2 * Real.logb 2 ((n * k : ℕ) : ℝ) := by
          have hle : Nat.clog 2 (n * k) ≤ Nat.clog 2 (n * k + 1) :=
            Nat.clog_mono_right 2 (Nat.le_succ _)
          exact (by exact_mod_cast hle : (Nat.clog 2 (n * k) : ℝ) ≤ _).trans
            (clog_add_one_le_two_logb hnk2)
        have hmul : Real.logb 2 ((n * k : ℕ) : ℝ) = Real.logb 2 (n : ℝ) + Real.logb 2 (k : ℝ) := by
          rw [Nat.cast_mul, Real.logb_mul (by exact_mod_cast (by omega : n ≠ 0))
            (by exact_mod_cast (by omega : k ≠ 0))]
        have hcast : (Nat.clog 2 (n + Nat.clog 2 k + 1) : ℝ) ≤ (Nat.clog 2 (n * k) : ℝ) + 1 := by
          exact_mod_cast (h1.trans h2)
        linarith
      have hdR : ((iteratedAddCircuit k n).depth : ℝ) ≤
          9 + 2 * (Nat.clog 2 (n + Nat.clog 2 k + 1) : ℝ) + 13 * (Nat.clog 2 k : ℝ) := by
        exact_mod_cast hd
      linarith
  · exact_mod_cast size_iteratedAddCircuit_le hk hn

/-! ### Proposition 3 (`main.tex:794-796`): Exact Multiplication Circuit -/

/-- Exact `2 * n`-bit multiplier for two `n`-bit numbers, obtained by zero-extending both inputs
to `2 * n` bits and applying `CslibFrontier`'s `Modular.multiply (2 * n)`. -/
def exactMulCircuit (n : ℕ) : Circuit signature (n + n) (2 * n) :=
  (Modular.multiply (2 * n)).comp
    (((zeroExtendCircuit n (2 * n)).comp (sliceCircuit (n + n) 0 n (by omega))).append
      ((zeroExtendCircuit n (2 * n)).comp (sliceCircuit (n + n) n n (by omega))))

theorem bsVal_eval_exactMulCircuit (n : ℕ) (x y : BitString n) :
    bsVal ((exactMulCircuit n).eval interpretation (Fin.append x y)) = bsVal x * bsVal y := by
  unfold exactMulCircuit
  rw [Circuit.eval_comp, Circuit.eval_append, Circuit.eval_comp, Circuit.eval_comp]
  have hx : (sliceCircuit (n + n) 0 n (by omega)).eval interpretation (Fin.append x y) = x := by
    funext i
    rw [eval_sliceCircuit]
    simpa [Nat.zero_add] using fin_append_left_val x y i.isLt
  have hy : (sliceCircuit (n + n) n n (by omega)).eval interpretation (Fin.append x y) = y := by
    funext i
    rw [eval_sliceCircuit]
    exact fin_append_right_val x y i.isLt
  rw [hx, hy, bsVal_eq, Modular.val_eval_multiply]
  have hzx := bsVal_eval_zeroExtendCircuit (by omega : n ≤ 2 * n) x
  have hzy := bsVal_eval_zeroExtendCircuit (by omega : n ≤ 2 * n) y
  simp only [bsVal_eq] at hzx hzy ⊢
  rw [hzx, hzy]
  have hlt : bsVal x * bsVal y < 2 ^ (2 * n) := by
    have h1 : bsVal x < 2 ^ n := (BitString.equivFin n x).isLt
    have h2 : bsVal y < 2 ^ n := (BitString.equivFin n y).isLt
    calc bsVal x * bsVal y < 2 ^ n * 2 ^ n := Nat.mul_lt_mul'' h1 h2
      _ = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
  exact Nat.mod_eq_of_lt hlt

theorem size_exactMulCircuit_le (n : ℕ) :
    (exactMulCircuit n).size ≤ 63 * (2 * n + 1) ^ 2 + 2 := by
  have hm := Modular.size_multiply_le (2 * n)
  simp [exactMulCircuit, size_zeroExtendCircuit, size_sliceCircuit]
  omega

theorem depth_exactMulCircuit_le (n : ℕ) :
    (exactMulCircuit n).depth ≤ 10 + 14 * Nat.clog 2 (2 * n + 1) := by
  unfold exactMulCircuit
  have hm := Modular.depth_multiply_le (2 * n)
  have h1 := Circuit.depth_comp_le (Modular.multiply (2 * n))
    (((zeroExtendCircuit n (2 * n)).comp (sliceCircuit (n + n) 0 n (by omega))).append
      ((zeroExtendCircuit n (2 * n)).comp (sliceCircuit (n + n) n n (by omega))))
  have h2 := Circuit.depth_append_le
    ((zeroExtendCircuit n (2 * n)).comp (sliceCircuit (n + n) 0 n (by omega)))
    ((zeroExtendCircuit n (2 * n)).comp (sliceCircuit (n + n) n n (by omega)))
  have hL := (Circuit.depth_comp_le (zeroExtendCircuit n (2 * n))
    (sliceCircuit (n + n) 0 n (by omega))).trans (by
      simpa [depth_sliceCircuit] using depth_zeroExtendCircuit_le n (2 * n))
  have hR := (Circuit.depth_comp_le (zeroExtendCircuit n (2 * n))
    (sliceCircuit (n + n) n n (by omega))).trans (by
      simpa [depth_sliceCircuit] using depth_zeroExtendCircuit_le n (2 * n))
  omega

/-- **Section 4.5 Proposition 3 (`main.tex:794-796`)**:
For every `n ≥ 2`, there is a fan-in-2 Boolean circuit computing the exact product `x * y` of two
`n`-bit numbers with depth `O(log n)` and size `O(n^2)`. -/
theorem prop_multiplication_circuit :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ C : Circuit signature (n + n) (2 * n),
        C.FanInAtMost 2 ∧
        (∀ x y : BitString n, bsVal (C.eval interpretation (Fin.append x y)) = bsVal x * bsVal y) ∧
        (C.depth : ℝ) ≤ C₁ * Real.logb 2 n ∧
        (C.size : ℝ) ≤ C₂ * (n : ℝ) ^ 2 := by
  refine ⟨52, 400, by norm_num, by norm_num, fun n hn => ?_⟩
  refine ⟨exactMulCircuit n, Circuit.fanInAtMost_two _, bsVal_eval_exactMulCircuit n, ?_, ?_⟩
  · have hd : ((exactMulCircuit n).depth : ℝ) ≤ 10 + 14 * (Nat.clog 2 (2 * n + 1) : ℝ) := by
      exact_mod_cast depth_exactMulCircuit_le n
    have h1le : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have hmono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num)
        (show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn)
      rwa [Real.logb_self_eq_one (by norm_num)] at hmono
    have hclog2 : Nat.clog 2 (2 * n + 1) ≤ Nat.clog 2 (n + 1) + 1 := by
      apply Nat.clog_le_of_le_pow
      rw [pow_succ']
      have := Nat.le_pow_clog (by omega : 1 < 2) (n + 1)
      omega
    have hclogR : (Nat.clog 2 (2 * n + 1) : ℝ) ≤ 1 + 2 * Real.logb 2 (n : ℝ) := by
      have h1 : (Nat.clog 2 (2 * n + 1) : ℝ) ≤ (Nat.clog 2 (n + 1) : ℝ) + 1 := by
        exact_mod_cast hclog2
      have h2 := clog_add_one_le_two_logb hn
      linarith
    linarith
  · have hs : ((exactMulCircuit n).size : ℝ) ≤ 63 * (2 * (n : ℝ) + 1) ^ 2 + 2 := by
      exact_mod_cast size_exactMulCircuit_le n
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith

end Papers.arxiv_2205_05594
