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
public import CslibFrontier.Computability.Circuit.Boolean.Comparison
public import CslibFrontier.Computability.Circuit.Boolean.WordConstant
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Circuit.Balanced
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Delay Encryption by Cubing: Fan-In-2 Boolean Circuit Combinators

Reusable bounded-fan-in (`FanInAtMost 2`) Boolean circuit combinators over `Cslib`'s De Morgan
basis (`Cslib.Circuits.Boolean.signature`) supporting the formalization of Section 4.5 of
Ivo Maffei and A. W. Roscoe, *Delay Encryption by Cubing* (`arXiv:2205.05594`,
`main.tex`, lines 780–805).

## Main definitions

* `Papers.arxiv_2205_05594.bsVal`, `natToBits`: natural-number interpretation and binary
  encoding of `BitString w`.
* `Papers.arxiv_2205_05594.sliceCircuit`, `zeroExtendCircuit`, `shiftLeftCircuit`,
  `scaleBitByConstCircuit`: low-depth wiring/constant-scaling combinators.
* `Papers.arxiv_2205_05594.notWordCircuit`, `andBitWordCircuit`, `orWordCircuit`,
  `balancedOr`, `balancedWordOr`: bitwise logic and balanced reduction trees.
* `Papers.arxiv_2205_05594.subCmpCircuit`, `condSubCircuit`: `O(log w)`-depth subtractor,
  comparator, and conditional subtractor built on `CslibFrontier`'s carry-lookahead adder.
* `Papers.arxiv_2205_05594.decoderCircuit`, `lutCircuit`: `O(b)`-depth binary decoder tree
  and truth-table lookup circuit realizing any function `BitString b → BitString w`, together with
  projection lemmas `bsVal_eq`, `bsVal_false`, `bsVal_eq_sum`, `interpretation_const`,
  `interpretation_not`, `interpretation_and`, and `interpretation_or`.
-/

public section

namespace Papers.arxiv_2205_05594

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### BitString Value & Encoding Helpers -/

/-- Natural-number value of a `BitString w` (least significant bit first). -/
abbrev bsVal {w : ℕ} (x : BitString w) : ℕ :=
  (BitString.equivFin w x : ℕ)

/-- Definitional projection of `bsVal` to `BitString.equivFin`. -/
theorem bsVal_eq {w : ℕ} (x : BitString w) : bsVal x = (BitString.equivFin w x : ℕ) := rfl

/-- The value of the all-false `BitString w` is `0`. -/
theorem bsVal_false (w : ℕ) : bsVal (fun _ : Fin w => false) = 0 :=
  BitString.val_equivFin_false w

/-- Weighted-sum expansion of `bsVal x`. -/
theorem bsVal_eq_sum {w : ℕ} (x : BitString w) :
    bsVal x = ∑ i : Fin w, (x i).toNat * 2 ^ i.val :=
  BitString.val_equivFin_eq_sum x

/-- Semantic projection of `Cslib.Circuits.Boolean.interpretation` on constant gates. -/
theorem interpretation_const (b : Bool) (v : Fin 0 → Bool) :
    interpretation (Op.const b) v = b := rfl

/-- Semantic projection of `Cslib.Circuits.Boolean.interpretation` on NOT gates. -/
theorem interpretation_not (v : Fin 1 → Bool) :
    interpretation Op.not v = !(v 0) := rfl

/-- Semantic projection of `Cslib.Circuits.Boolean.interpretation` on AND gates. -/
theorem interpretation_and (v : Fin 2 → Bool) :
    interpretation Op.and v = (v 0 && v 1) := rfl

/-- Semantic projection of `Cslib.Circuits.Boolean.interpretation` on OR gates. -/
theorem interpretation_or (v : Fin 2 → Bool) :
    interpretation Op.or v = (v 0 || v 1) := rfl

/-- Encode a natural number `a` into a `BitString w` representing `a % 2 ^ w`. -/
def natToBits (w a : ℕ) : BitString w :=
  fun i => a.testBit i.val

/-- Bit `i` of `natToBits w a` is `a.testBit i.val`. -/
theorem natToBits_apply (w a : ℕ) (i : Fin w) : natToBits w a i = a.testBit i.val := by
  unfold natToBits
  rfl

/-- The value of `natToBits w a` is `a % 2 ^ w`. -/
theorem bsVal_natToBits (w a : ℕ) : bsVal (natToBits w a) = a % 2 ^ w := by
  induction w generalizing a with
  | zero =>
    have hlt : bsVal (natToBits 0 a) < 1 := by
      simp
    simp only [pow_zero, Nat.mod_one]
    omega
  | succ w ih =>
    have hcons : natToBits (w + 1) a =
        Fin.cons (a.testBit 0) (natToBits w (a / 2)) := by
      funext i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j
        simp [natToBits, Nat.testBit_div_two]
    rw [bsVal, hcons, BitString.val_equivFin_cons]
    have hih := ih (a / 2)
    simp only [bsVal] at hih
    rw [hih, Nat.testBit_zero]
    have hmod : a % 2 ^ (w + 1) = a % 2 + 2 * ((a / 2) % 2 ^ w) := by
      rw [pow_succ']
      have hdm := Nat.div_add_mod (a % (2 * 2 ^ w)) 2
      rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod] at hdm
      omega
    rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
    · simp [h0, hmod]
    · simp [h1, hmod]

/-- If `a < 2 ^ w`, then `bsVal (natToBits w a) = a`. -/
theorem bsVal_natToBits_of_lt {w a : ℕ} (ha : a < 2 ^ w) :
    bsVal (natToBits w a) = a := by
  rw [bsVal_natToBits, Nat.mod_eq_of_lt ha]

/-- Bit `i` of `bsVal x` recovers `x i`. -/
theorem testBit_bsVal {w : ℕ} (x : BitString w) (i : Fin w) :
    (bsVal x).testBit i.val = x i := by
  have heq : natToBits w (bsVal x) = x := by
    apply (BitString.equivFin w).injective
    ext
    exact bsVal_natToBits_of_lt (BitString.equivFin w x).isLt
  exact congrFun heq i

/-- Compositional depth upper-bound helper. -/
theorem depth_comp_le_add {n m p dg df : ℕ} {g : Circuit signature m p}
    {f : Circuit signature n m} (hg : g.depth ≤ dg) (hf : f.depth ≤ df) :
    (g.comp f).depth ≤ dg + df :=
  (Circuit.depth_comp_le g f).trans (Nat.add_le_add hg hf)

/-- Parallel-append depth upper-bound helper. -/
theorem depth_append_le_max {n m p df dg : ℕ} {f : Circuit signature n m}
    {g : Circuit signature n p} (hf : f.depth ≤ df) (hg : g.depth ≤ dg) :
    (f.append g).depth ≤ max df dg :=
  (Circuit.depth_append_le f g).trans (max_le_max hf hg)

/-- Zero-extending a `BitString n` to width `m ≥ n` preserves its natural-number value. -/
theorem bsVal_zeroExtend {n m : ℕ} (h : n ≤ m) (x : BitString n) :
    bsVal (BitString.zeroExtend (d' := m) x) = bsVal x := by
  simp only [bsVal, BitString.val_equivFin_eq_sum]
  rw [← Finset.sum_subset (s₁ := (Finset.univ : Finset (Fin n)).map
    ⟨Fin.castLE h, Fin.castLE_injective h⟩) (Finset.subset_univ _)]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [BitString.zeroExtend, i.isLt]
  · intro j _ hj
    have hge : ¬ (j.val < n) := by
      intro hlt
      apply hj
      exact Finset.mem_map.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    simp [BitString.zeroExtend, hge]

/-- Value of a contiguous slice `i ↦ x (lo + i)` of `x : BitString n`. -/
theorem bsVal_slice {n lo len : ℕ} (h : lo + len ≤ n) (x : BitString n) :
    bsVal (fun i : Fin len => x ⟨lo + i.val, by omega⟩) =
      (bsVal x / 2 ^ lo) % 2 ^ len := by
  have hbit : ∀ j : Fin n, (bsVal x).testBit j.val = x j := by
    intro j
    have hlt : bsVal x < 2 ^ n := (BitString.equivFin n x).isLt
    have heq : natToBits n (bsVal x) = x := by
      apply (BitString.equivFin n).injective
      ext
      exact bsVal_natToBits_of_lt hlt
    exact congrFun heq j
  have hslice : (fun i : Fin len => x ⟨lo + i.val, by omega⟩) =
      natToBits len (bsVal x / 2 ^ lo) := by
    funext i
    simp only [natToBits, Nat.testBit_div_two_pow, ← hbit ⟨lo + i.val, by omega⟩, Nat.add_comm]
  rw [hslice, bsVal_natToBits]

/-- Value of bitwise negation `i ↦ !(x i)` of a `BitString w`. -/
theorem bsVal_not {w : ℕ} (x : BitString w) :
    bsVal (fun i : Fin w => !(x i)) = 2 ^ w - 1 - bsVal x := by
  have hsum : bsVal x + bsVal (fun i : Fin w => !(x i)) = 2 ^ w - 1 := by
    simp only [bsVal, BitString.val_equivFin_eq_sum]
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ i : Fin w,
        (x i).toNat * 2 ^ i.val + (!(x i)).toNat * 2 ^ i.val = 2 ^ i.val := by
      intro i
      cases x i <;> simp
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun k => 2 ^ k)]
    have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, 2 ^ k + 1 = 2 ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, pow_succ']
        linarith
    have := hgeom w
    omega
  omega

/-- Value of prepending `s` false bits (left shift by `s`). -/
theorem bsVal_shiftLeft {n s : ℕ} (x : BitString n) :
    bsVal (fun i : Fin (n + s) => if _ : s ≤ i.val then x ⟨i.val - s, by omega⟩ else false) =
      bsVal x * 2 ^ s := by
  simp only [bsVal, BitString.val_equivFin_eq_sum]
  rw [Finset.sum_mul]
  let f : Fin n ↪ Fin (n + s) := ⟨fun i => ⟨i.val + s, by omega⟩,
    fun _ _ h => Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))⟩
  rw [← Finset.sum_subset (s₁ := (Finset.univ : Finset (Fin n)).map f) (Finset.subset_univ _)]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : s ≤ i.val + s := Nat.le_add_left s i.val
    change (if _ : s ≤ i.val + s then x ⟨i.val + s - s, by omega⟩ else false).toNat *
      2 ^ (i.val + s) = (x i).toNat * 2 ^ i.val * 2 ^ s
    simp only [hs, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta, pow_add, mul_assoc]
  · intro j _ hj
    have hlt : ¬ (s ≤ j.val) := by
      intro hs
      apply hj
      refine Finset.mem_map.mpr ⟨⟨j.val - s, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      change (j.val - s) + s = j.val
      omega
    simp [hlt]

/-- Helper for indexing into `Fin.append` on the left by numeric coordinate. -/
theorem fin_append_left_val {a b : ℕ} {α : Type*} (u : Fin a → α) (v : Fin b → α)
    {k : ℕ} (hk : k < a) :
    Fin.append u v ⟨k, by omega⟩ = u ⟨k, hk⟩ := by
  have hidx : (⟨k, by omega⟩ : Fin (a + b)) = Fin.castAdd b ⟨k, hk⟩ := rfl
  rw [hidx, Fin.append_left]

/-- Helper for indexing into `Fin.append` on the right by numeric coordinate. -/
theorem fin_append_right_val {a b : ℕ} {α : Type*} (u : Fin a → α) (v : Fin b → α)
    {k : ℕ} (hk : k < b) :
    Fin.append u v ⟨a + k, by omega⟩ = v ⟨k, hk⟩ := by
  have hidx : (⟨a + k, by omega⟩ : Fin (a + b)) = Fin.natAdd a ⟨k, hk⟩ := Fin.ext (by simp)
  rw [hidx, Fin.append_right]

/-- Auxiliary bound: `Nat.clog 2 (n + 1) ≤ 2 * Real.logb 2 n` for `n ≥ 2`. -/
theorem clog_add_one_le_two_logb {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 (n + 1) : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
  have hclog_le : Nat.clog 2 (n + 1) ≤ Nat.log 2 n + 1 :=
    Nat.clog_le_of_le_pow (Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by omega) n))
  have hlog_le : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 n) := by positivity
    have hmono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hpow
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hmono
  have h1le : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hmono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h2n
    rwa [Real.logb_self_eq_one (by norm_num)] at hmono
  have hcast : (Nat.clog 2 (n + 1) : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast hclog_le
  linarith

/-- Auxiliary quadratic bound on `Nat.clog 2 k`: `(Nat.clog 2 k) ^ 2 ≤ 4 * k` for all `k`. -/
theorem clog_sq_le_four_mul (k : ℕ) : (Nat.clog 2 k) ^ 2 ≤ 4 * k := by
  by_cases hr : Nat.clog 2 k = 0
  · simp [hr]
  · set r := Nat.clog 2 k
    have hpow_lt : 2 ^ (r - 1) < k := by
      by_contra hle
      have hle' : k ≤ 2 ^ (r - 1) := Nat.le_of_not_lt hle
      have hclog : r ≤ r - 1 := Nat.clog_le_of_le_pow hle'
      omega
    have haux : ∀ m : ℕ, 1 ≤ m → m ^ 2 ≤ 4 * 2 ^ (m - 1) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => norm_num
        | succ m' =>
          cases m' with
          | zero => norm_num
          | succ m'' =>
            cases m'' with
            | zero => norm_num
            | succ m''' =>
              have hih := ih (by omega)
              have hp : 2 ^ (m''' + 3) = 2 * 2 ^ (m''' + 2) := pow_succ' 2 (m''' + 2)
              have h1 : 2 * (m''' + 3) + 1 ≤ (m''' + 3) ^ 2 := by nlinarith
              change (m''' + 4) ^ 2 ≤ 4 * 2 ^ (m''' + 3)
              rw [hp]
              have hih' : (m''' + 3) ^ 2 ≤ 4 * 2 ^ (m''' + 2) := by simpa using hih
              nlinarith
    have h1 := haux r (by omega)
    omega

/-! ### Core Low-Depth Circuit Combinators -/

/-- Pure-wiring slice circuit extracting bits `[lo, lo + len)` from an `n`-bit word. -/
def sliceCircuit (n lo len : ℕ) (h : lo + len ≤ n) : Circuit signature n len :=
  Circuit.wiring signature fun i : Fin len => ⟨lo + i.val, by omega⟩

theorem eval_sliceCircuit {n lo len : ℕ} (h : lo + len ≤ n) (x : BitString n) :
    (sliceCircuit n lo len h).eval interpretation x =
      fun i : Fin len => x ⟨lo + i.val, by omega⟩ := by
  simp [sliceCircuit, Circuit.eval_wiring, Function.comp_def]

theorem bsVal_eval_sliceCircuit {n lo len : ℕ} (h : lo + len ≤ n) (x : BitString n) :
    bsVal ((sliceCircuit n lo len h).eval interpretation x) =
      (bsVal x / 2 ^ lo) % 2 ^ len := by
  rw [eval_sliceCircuit, bsVal_slice h]

theorem size_sliceCircuit {n lo len : ℕ} (h : lo + len ≤ n) :
    (sliceCircuit n lo len h).size = 0 := by
  simp [sliceCircuit, Circuit.size_wiring]

theorem depth_sliceCircuit {n lo len : ℕ} (h : lo + len ≤ n) :
    (sliceCircuit n lo len h).depth = 0 := by
  simp [sliceCircuit, Circuit.depth_wiring]

/-- Zero-extension circuit padding an `n`-bit word to `m` bits using one shared false gate. -/
def zeroExtendCircuit (n m : ℕ) : Circuit signature n m :=
  (Circuit.wiring signature fun i : Fin m =>
      if hi : i.val < n then Fin.castAdd 1 ⟨i.val, hi⟩ else Fin.natAdd n (0 : Fin 1)).comp
    ((Circuit.id signature n).append (Circuit.oneGate (.const false) Fin.elim0))

theorem eval_zeroExtendCircuit {n m : ℕ} (x : BitString n) :
    (zeroExtendCircuit n m).eval interpretation x = BitString.zeroExtend (d' := m) x := by
  funext i
  simp only [zeroExtendCircuit, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append,
    Circuit.id, Function.comp_apply, BitString.zeroExtend]
  by_cases hi : i.val < n
  · simp only [hi, ↓reduceDIte, Fin.append_left]
    rfl
  · simp only [hi, ↓reduceDIte, Fin.append_right, Circuit.eval_oneGate, interpretation_const]

theorem bsVal_eval_zeroExtendCircuit {n m : ℕ} (h : n ≤ m) (x : BitString n) :
    bsVal ((zeroExtendCircuit n m).eval interpretation x) = bsVal x := by
  rw [eval_zeroExtendCircuit, bsVal_zeroExtend h]

theorem size_zeroExtendCircuit (n m : ℕ) :
    (zeroExtendCircuit n m).size = 1 := by
  simp [zeroExtendCircuit]

theorem depth_zeroExtendCircuit_le (n m : ℕ) :
    (zeroExtendCircuit n m).depth ≤ 1 := by
  circuit_bound [zeroExtendCircuit]

/-- Left-shift circuit multiplying an `n`-bit word by `2 ^ s` into `n + s` bits using one false
gate. -/
def shiftLeftCircuit (n s : ℕ) : Circuit signature n (n + s) :=
  (Circuit.wiring signature fun i : Fin (n + s) =>
      if hi : s ≤ i.val then Fin.castAdd 1 ⟨i.val - s, by omega⟩ else Fin.natAdd n (0 : Fin 1)).comp
    ((Circuit.id signature n).append (Circuit.oneGate (.const false) Fin.elim0))

theorem eval_shiftLeftCircuit (n s : ℕ) (x : BitString n) :
    (shiftLeftCircuit n s).eval interpretation x =
      fun i : Fin (n + s) => if _ : s ≤ i.val then x ⟨i.val - s, by omega⟩ else false := by
  funext i
  simp only [shiftLeftCircuit, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append,
    Circuit.id, Function.comp_apply]
  by_cases hi : s ≤ i.val
  · simp only [hi, ↓reduceDIte, Fin.append_left]
    rfl
  · simp only [hi, ↓reduceDIte, Fin.append_right, Circuit.eval_oneGate, interpretation_const]

theorem bsVal_eval_shiftLeftCircuit (n s : ℕ) (x : BitString n) :
    bsVal ((shiftLeftCircuit n s).eval interpretation x) = bsVal x * 2 ^ s := by
  rw [eval_shiftLeftCircuit, bsVal_shiftLeft]

theorem size_shiftLeftCircuit (n s : ℕ) : (shiftLeftCircuit n s).size = 1 := by
  simp [shiftLeftCircuit]

theorem depth_shiftLeftCircuit_le (n s : ℕ) : (shiftLeftCircuit n s).depth ≤ 1 := by
  circuit_bound [shiftLeftCircuit]

/-- Scale a single input bit `bit : Fin n` by a hardwired `w`-bit constant `c`: outputs
`if x bit then natToBits w c else 0` using just 1 constant gate. -/
def scaleBitByConstCircuit (n w : ℕ) (bit : Fin n) (c : ℕ) : Circuit signature n w :=
  (Circuit.wiring signature fun j : Fin w =>
      if c.testBit j.val then Fin.castAdd 1 bit else Fin.natAdd n (0 : Fin 1)).comp
    ((Circuit.id signature n).append (Circuit.oneGate (.const false) Fin.elim0))

theorem eval_scaleBitByConstCircuit (n w : ℕ) (bit : Fin n) (c : ℕ) (x : BitString n) :
    (scaleBitByConstCircuit n w bit c).eval interpretation x =
      if x bit then natToBits w c else fun _ => false := by
  funext j
  simp only [scaleBitByConstCircuit, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append,
    Circuit.id, Function.comp_apply]
  cases hc : c.testBit j.val
  · simp only [Bool.false_eq_true, ↓reduceIte, Fin.append_right, Circuit.eval_oneGate,
      interpretation_const]
    cases x bit <;> simp [natToBits, hc]
  · simp only [↓reduceIte, Fin.append_left]
    cases hx : x bit <;> simp [hx, natToBits, hc]

theorem bsVal_eval_scaleBitByConstCircuit (n w : ℕ) (bit : Fin n) (c : ℕ) (x : BitString n) :
    bsVal ((scaleBitByConstCircuit n w bit c).eval interpretation x) =
      if x bit then c % 2 ^ w else 0 := by
  rw [eval_scaleBitByConstCircuit]
  cases x bit
  · simp [bsVal, BitString.val_equivFin_false]
  · simp [bsVal_natToBits]

theorem size_scaleBitByConstCircuit (n w : ℕ) (bit : Fin n) (c : ℕ) :
    (scaleBitByConstCircuit n w bit c).size = 1 := by
  simp [scaleBitByConstCircuit]

theorem depth_scaleBitByConstCircuit_le (n w : ℕ) (bit : Fin n) (c : ℕ) :
    (scaleBitByConstCircuit n w bit c).depth ≤ 1 := by
  circuit_bound [scaleBitByConstCircuit]

/-- Bitwise NOT circuit on `w`-bit words. -/
def notWordCircuit (w : ℕ) : Circuit signature w w :=
  Circuit.pi fun i : Fin w => Circuit.oneGate .not (fun _ => i)

theorem eval_notWordCircuit (w : ℕ) (x : BitString w) :
    (notWordCircuit w).eval interpretation x = fun i : Fin w => !(x i) := by
  funext i
  simp [notWordCircuit, Circuit.eval_pi, Circuit.eval_oneGate, interpretation_not]

theorem size_notWordCircuit (w : ℕ) : (notWordCircuit w).size = w := by
  simp [notWordCircuit, Circuit.size_pi]

theorem depth_notWordCircuit_le (w : ℕ) : (notWordCircuit w).depth ≤ 1 :=
  Circuit.depth_pi_le _ fun _ => by simp

/-- Bitwise AND of a 1-bit control flag with a `w`-bit word: outputs `if c then a else 0`. -/
def andBitWordCircuit (w : ℕ) : Circuit signature (1 + w) w :=
  Circuit.pi fun i : Fin w =>
    Circuit.oneGate .and ![Fin.castAdd w (0 : Fin 1), Fin.natAdd 1 i]

theorem eval_andBitWordCircuit (w : ℕ) (c : Bool) (a : BitString w) :
    (andBitWordCircuit w).eval interpretation (Fin.append (fun _ : Fin 1 => c) a) =
      if c then a else fun _ => false := by
  funext i
  simp only [andBitWordCircuit, Circuit.eval_pi, Circuit.eval_oneGate, interpretation_and]
  change (Fin.append (fun _ : Fin 1 => c) a (Fin.castAdd w (0 : Fin 1)) &&
    Fin.append (fun _ : Fin 1 => c) a (Fin.natAdd 1 i)) = _
  rw [Fin.append_left, Fin.append_right]
  cases c <;> simp

theorem size_andBitWordCircuit (w : ℕ) : (andBitWordCircuit w).size = w := by
  simp [andBitWordCircuit, Circuit.size_pi]

theorem depth_andBitWordCircuit_le (w : ℕ) : (andBitWordCircuit w).depth ≤ 1 :=
  Circuit.depth_pi_le _ fun _ => by simp

/-- Bitwise OR of two `w`-bit words. -/
def orWordCircuit (w : ℕ) : Circuit signature (w + w) w :=
  Circuit.pi fun i : Fin w =>
    Circuit.oneGate .or ![Fin.castAdd w i, Fin.natAdd w i]

theorem eval_orWordCircuit (w : ℕ) (a b : BitString w) :
    (orWordCircuit w).eval interpretation (Fin.append a b) = fun i => a i || b i := by
  funext i
  simp only [orWordCircuit, Circuit.eval_pi, Circuit.eval_oneGate, interpretation_or]
  change (Fin.append a b (Fin.castAdd w i) || Fin.append a b (Fin.natAdd w i)) = _
  rw [Fin.append_left, Fin.append_right]

theorem size_orWordCircuit (w : ℕ) : (orWordCircuit w).size = w := by
  simp [orWordCircuit, Circuit.size_pi]

theorem depth_orWordCircuit_le (w : ℕ) : (orWordCircuit w).depth ≤ 1 :=
  Circuit.depth_pi_le _ fun _ => by simp

/-- Single-bit binary OR gate circuit. -/
def orGateCircuit : Circuit signature (1 + 1) 1 :=
  Circuit.oneGate .or ![Fin.castAdd 1 (0 : Fin 1), Fin.natAdd 1 (0 : Fin 1)]

/-- Single-bit binary AND gate circuit. -/
def andGateCircuit : Circuit signature (1 + 1) 1 :=
  Circuit.oneGate .and ![Fin.castAdd 1 (0 : Fin 1), Fin.natAdd 1 (0 : Fin 1)]

/-- Balanced OR tree over a list of 1-bit circuits. -/
def balancedOr (n : ℕ) (cs : List (Circuit signature n 1)) : Circuit signature n 1 :=
  Circuit.balanced orGateCircuit (Circuit.oneGate (.const false) Fin.elim0) cs

theorem eval_balancedOr {n : ℕ} (cs : List (Circuit signature n 1)) (x : BitString n) :
    (balancedOr n cs).eval interpretation x 0 =
      cs.any (fun C => C.eval interpretation x 0) := by
  unfold balancedOr
  rw [Circuit.eval_balanced]
  refine List.balancedFold_induction
    (p := fun l (v : BitString 1) => v 0 = l.any (fun C => C.eval interpretation x 0))
    ?_ ?_ ?_ cs
  · simp [Circuit.eval_oneGate, interpretation_const]
  · intro C; simp
  · intro l₁ l₂ u v _ _ hu hv
    simp only [orGateCircuit, Circuit.eval_oneGate, interpretation_or]
    change (Fin.append u v (Fin.castAdd 1 (0 : Fin 1)) ||
      Fin.append u v (Fin.natAdd 1 (0 : Fin 1))) = _
    rw [Fin.append_left, Fin.append_right, hu, hv, List.any_append]

theorem size_balancedOr_le {n : ℕ} (cs : List (Circuit signature n 1)) :
    (balancedOr n cs).size ≤ 1 + (cs.map Circuit.size).sum + cs.length := by
  have h := Circuit.size_balanced_le orGateCircuit
    (Circuit.oneGate (.const false) Fin.elim0 : Circuit signature n 1) cs
  simpa [balancedOr, orGateCircuit] using h

theorem depth_balancedOr_le {n : ℕ} (cs : List (Circuit signature n 1)) {D : ℕ}
    (hD : ∀ C ∈ cs, C.depth ≤ D) :
    (balancedOr n cs).depth ≤ max D 1 + Nat.clog 2 cs.length := by
  have h := Circuit.depth_balanced_le_max orGateCircuit
    (Circuit.oneGate (.const false) Fin.elim0 : Circuit signature n 1) hD
  have hor : orGateCircuit.depth = 1 := by simp [orGateCircuit]
  have hu : (Circuit.oneGate (.const false) Fin.elim0 : Circuit signature n 1).depth = 1 := by simp
  rw [hor, hu, one_mul] at h
  exact h

/-- Balanced bitwise OR tree over a list of `w`-bit circuits. -/
def balancedWordOr (n w : ℕ) (cs : List (Circuit signature n w)) : Circuit signature n w :=
  Circuit.balanced (orWordCircuit w) (wordConstCircuit n (fun _ => false)) cs

theorem eval_balancedWordOr {n w : ℕ} (cs : List (Circuit signature n w)) (x : BitString n)
    (j : Fin w) :
    (balancedWordOr n w cs).eval interpretation x j =
      cs.any (fun C => C.eval interpretation x j) := by
  unfold balancedWordOr
  rw [Circuit.eval_balanced]
  refine List.balancedFold_induction
    (p := fun l (v : BitString w) => v j = l.any (fun C => C.eval interpretation x j))
    ?_ ?_ ?_ cs
  · simp
  · intro C; simp
  · intro l₁ l₂ u v _ _ hu hv
    rw [eval_orWordCircuit]
    dsimp only
    rw [hu, hv, List.any_append]

theorem size_balancedWordOr_le {n w : ℕ} (cs : List (Circuit signature n w)) :
    (balancedWordOr n w cs).size ≤ 2 + (cs.map Circuit.size).sum + cs.length * w := by
  have h := Circuit.size_balanced_le (orWordCircuit w)
    (wordConstCircuit n (fun _ => false)) cs
  simpa [balancedWordOr, size_orWordCircuit] using h

theorem depth_balancedWordOr_le {n w : ℕ} (cs : List (Circuit signature n w)) {D : ℕ}
    (hD : ∀ C ∈ cs, C.depth ≤ D) :
    (balancedWordOr n w cs).depth ≤ max D 1 + Nat.clog 2 cs.length := by
  have h := Circuit.depth_balanced_le_max (orWordCircuit w)
    (wordConstCircuit n (fun _ => false)) hD
  have hor : (orWordCircuit w).depth ≤ 1 := depth_orWordCircuit_le w
  have hu : (wordConstCircuit n (fun _ : Fin w => false)).depth ≤ 1 :=
    depth_wordConstCircuit_le n _
  have h1 : (orWordCircuit w).depth * Nat.clog 2 cs.length ≤ Nat.clog 2 cs.length := by
    simpa using Nat.mul_le_mul_right (Nat.clog 2 cs.length) hor
  have h2 : max D (wordConstCircuit n (fun _ : Fin w => false)).depth ≤ max D 1 :=
    max_le_max_left D hu
  exact h.trans (Nat.add_le_add h2 h1)

/-! ### Low-Depth Subtractor/Comparator and Lookup Table Circuits -/

/-- Combined `O(log w)`-depth subtractor and comparator on two `w`-bit numbers `(a, b)`:
computes `a + (~b) + 1 = 2^w + a - b` in `w + 1` bits. Bit `w` is `decide (bsVal b ≤ bsVal a)`
and the low `w` bits equal `(2^w + bsVal a - bsVal b) % 2^w` (i.e. `bsVal a - bsVal b` when
`bsVal b ≤ bsVal a`). -/
def subCmpCircuit (w : ℕ) : Circuit signature (w + w) (w + 1) :=
  (carryLookahead w).comp
    ((((sliceCircuit (w + w) 0 w (by omega)).append
        ((notWordCircuit w).comp (sliceCircuit (w + w) w w (by omega)))).append
      (Circuit.oneGate (.const true) Fin.elim0)))

theorem bsVal_eval_subCmpCircuit (w : ℕ) (a b : BitString w) :
    bsVal ((subCmpCircuit w).eval interpretation (Fin.append a b)) =
      2 ^ w + bsVal a - bsVal b := by
  unfold subCmpCircuit
  rw [Circuit.eval_comp, Circuit.eval_append, Circuit.eval_append, Circuit.eval_comp]
  have ha : (sliceCircuit (w + w) 0 w (by omega)).eval interpretation (Fin.append a b) = a := by
    funext i
    rw [eval_sliceCircuit]
    simpa [Nat.zero_add] using fin_append_left_val a b i.isLt
  have hb : (sliceCircuit (w + w) w w (by omega)).eval interpretation (Fin.append a b) = b := by
    funext i
    rw [eval_sliceCircuit]
    exact fin_append_right_val a b i.isLt
  have ht : (Circuit.oneGate (.const true) Fin.elim0 : Circuit signature (w + w) 1).eval
      interpretation (Fin.append a b) = fun _ => true := by
    funext i; simp [Circuit.eval_oneGate, interpretation_const]
  rw [ha, hb, ht, eval_notWordCircuit, bsVal, val_eval_carryLookahead]
  have hnot := bsVal_not b
  simp only [bsVal] at hnot ⊢
  rw [hnot]
  have hblt : (BitString.equivFin w b : ℕ) < 2 ^ w := (BitString.equivFin w b).isLt
  simp only [Bool.toNat_true]
  omega

/-- The MSB (bit `w`) of `subCmpCircuit w` is `decide (bsVal b ≤ bsVal a)`. -/
theorem msb_eval_subCmpCircuit (w : ℕ) (a b : BitString w) :
    (subCmpCircuit w).eval interpretation (Fin.append a b) (Fin.last w) =
      decide (bsVal b ≤ bsVal a) := by
  set out := (subCmpCircuit w).eval interpretation (Fin.append a b)
  have hval : bsVal out = 2 ^ w + bsVal a - bsVal b := bsVal_eval_subCmpCircuit w a b
  have hsplit : bsVal out = bsVal (Fin.init out) + (out (Fin.last w)).toNat * 2 ^ w :=
    BitString.val_equivFin_succ out
  have hinit_lt : bsVal (Fin.init out) < 2 ^ w := (BitString.equivFin w _).isLt
  have halt : bsVal a < 2 ^ w := (BitString.equivFin w a).isLt
  have hblt : bsVal b < 2 ^ w := (BitString.equivFin w b).isLt
  cases hmsb : out (Fin.last w)
  · simp only [hmsb, Bool.toNat_false, zero_mul, add_zero] at hsplit
    have hlt : bsVal a < bsVal b := by omega
    simp [not_le.mpr hlt]
  · simp only [hmsb, Bool.toNat_true, one_mul] at hsplit
    have hle : bsVal b ≤ bsVal a := by omega
    simp [hle]

/-- The low `w` bits of `subCmpCircuit w` equal `bsVal a - bsVal b` whenever `bsVal b ≤ bsVal a`. -/
theorem low_eval_subCmpCircuit_of_le (w : ℕ) (a b : BitString w) (hle : bsVal b ≤ bsVal a) :
    bsVal (Fin.init ((subCmpCircuit w).eval interpretation (Fin.append a b))) =
      bsVal a - bsVal b := by
  set out := (subCmpCircuit w).eval interpretation (Fin.append a b)
  have hval : bsVal out = 2 ^ w + bsVal a - bsVal b := bsVal_eval_subCmpCircuit w a b
  have hsplit : bsVal out = bsVal (Fin.init out) + (out (Fin.last w)).toNat * 2 ^ w :=
    BitString.val_equivFin_succ out
  have hmsb : out (Fin.last w) = true := by
    have hm := msb_eval_subCmpCircuit w a b
    simpa [out, hle] using hm
  rw [hmsb, Bool.toNat_true, one_mul] at hsplit
  have hsub : 2 ^ w + bsVal a - bsVal b = 2 ^ w + (bsVal a - bsVal b) := Nat.add_sub_assoc hle _
  omega

theorem size_subCmpCircuit_le (w : ℕ) :
    (subCmpCircuit w).size ≤ 20 * (w + 1) ^ 2 + w + 1 := by
  have h := size_carryLookahead_le w
  simp [subCmpCircuit, size_notWordCircuit, size_sliceCircuit]
  omega

theorem depth_subCmpCircuit_le (w : ℕ) :
    (subCmpCircuit w).depth ≤ 8 + 2 * Nat.clog 2 (w + 1) := by
  unfold subCmpCircuit
  have h := depth_carryLookahead_le w
  have h1 := Circuit.depth_comp_le (carryLookahead w)
    ((((sliceCircuit (w + w) 0 w (by omega)).append
        ((notWordCircuit w).comp (sliceCircuit (w + w) w w (by omega)))).append
      (Circuit.oneGate (.const true) Fin.elim0)))
  have h2 := Circuit.depth_append_le
    ((sliceCircuit (w + w) 0 w (by omega)).append
      ((notWordCircuit w).comp (sliceCircuit (w + w) w w (by omega))))
    (Circuit.oneGate (.const true) Fin.elim0)
  have h3 := Circuit.depth_append_le (sliceCircuit (w + w) 0 w (by omega))
    ((notWordCircuit w).comp (sliceCircuit (w + w) w w (by omega)))
  have h4 := (Circuit.depth_comp_le (notWordCircuit w) (sliceCircuit (w + w) w w (by omega))).trans
    (by simpa [depth_sliceCircuit] using depth_notWordCircuit_le w)
  have hs0 : (sliceCircuit (w + w) 0 w (by omega)).depth = 0 := depth_sliceCircuit _
  have ht : (Circuit.oneGate (.const true) Fin.elim0 : Circuit signature (w + w) 1).depth = 1 :=
    Circuit.depth_oneGate _ _
  omega

/-- Conditional subtraction circuit: given two `w`-bit numbers `(a, b)`, outputs
`if bsVal b ≤ bsVal a then bsVal a - bsVal b else bsVal a` in depth `O(log w)` and size
`O(w^2)`. -/
def condSubCircuit (w : ℕ) : Circuit signature (w + w) w :=
  ((muxCircuit w).comp
    ((sliceCircuit (w + w + (w + 1)) (w + w + w) 1 (by omega)).append
      ((sliceCircuit (w + w + (w + 1)) (w + w) w (by omega)).append
        (sliceCircuit (w + w + (w + 1)) 0 w (by omega))))).comp
    ((Circuit.id signature (w + w)).append (subCmpCircuit w))

theorem bsVal_eval_condSubCircuit (w : ℕ) (a b : BitString w) :
    bsVal ((condSubCircuit w).eval interpretation (Fin.append a b)) =
      if bsVal b ≤ bsVal a then bsVal a - bsVal b else bsVal a := by
  unfold condSubCircuit
  rw [Circuit.eval_comp, Circuit.eval_comp, Circuit.eval_append,
    Circuit.eval_append, Circuit.eval_append]
  have hid : (Circuit.id signature (w + w)).eval interpretation (Fin.append a b) =
      Fin.append a b := by
    simp [Circuit.id, Circuit.eval_wiring]
  rw [hid]
  set subOut := (subCmpCircuit w).eval interpretation (Fin.append a b)
  have hflag : (sliceCircuit (w + w + (w + 1)) (w + w + w) 1 (by omega)).eval interpretation
      (Fin.append (Fin.append a b) subOut) = fun _ => decide (bsVal b ≤ bsVal a) := by
    funext i
    fin_cases i
    rw [eval_sliceCircuit]
    dsimp only
    have hidx : (⟨w + w + w + 0, by omega⟩ : Fin (w + w + (w + 1))) =
        Fin.natAdd (w + w) (Fin.last w) := Fin.ext (by simp [Fin.last])
    rw [hidx, Fin.append_right]
    exact msb_eval_subCmpCircuit w a b
  have hdiff : (sliceCircuit (w + w + (w + 1)) (w + w) w (by omega)).eval interpretation
      (Fin.append (Fin.append a b) subOut) = Fin.init subOut := by
    funext i
    rw [eval_sliceCircuit]
    dsimp only
    have hidx : (⟨w + w + i.val, by omega⟩ : Fin (w + w + (w + 1))) =
        Fin.natAdd (w + w) i.castSucc := Fin.ext (by simp)
    rw [hidx, Fin.append_right]
    rfl
  have ha : (sliceCircuit (w + w + (w + 1)) 0 w (by omega)).eval interpretation
      (Fin.append (Fin.append a b) subOut) = a := by
    funext i
    rw [eval_sliceCircuit]
    dsimp only
    have hidx : (⟨0 + i.val, by omega⟩ : Fin (w + w + (w + 1))) =
        Fin.castAdd (w + 1) (Fin.castAdd w i) := Fin.ext (by simp)
    rw [hidx, Fin.append_left, Fin.append_left]
  rw [hflag, hdiff, ha, eval_muxCircuit]
  by_cases hle : bsVal b ≤ bsVal a
  · simp only [hle, decide_true, ↓reduceIte]
    exact low_eval_subCmpCircuit_of_le w a b hle
  · simp [hle]

theorem size_condSubCircuit_le (w : ℕ) :
    (condSubCircuit w).size ≤ 20 * (w + 1) ^ 2 + 4 * w + 2 := by
  have hsub := size_subCmpCircuit_le w
  simp [condSubCircuit, size_muxCircuit, size_sliceCircuit]
  omega

theorem depth_condSubCircuit_le (w : ℕ) :
    (condSubCircuit w).depth ≤ 11 + 2 * Nat.clog 2 (w + 1) := by
  have hsub := depth_subCmpCircuit_le w
  have hmux := depth_muxCircuit_le w
  have h1 := Circuit.depth_comp_le
    ((muxCircuit w).comp
      ((sliceCircuit (w + w + (w + 1)) (w + w + w) 1 (by omega)).append
        ((sliceCircuit (w + w + (w + 1)) (w + w) w (by omega)).append
          (sliceCircuit (w + w + (w + 1)) 0 w (by omega)))))
    ((Circuit.id signature (w + w)).append (subCmpCircuit w))
  have h2 := Circuit.depth_comp_le (muxCircuit w)
    ((sliceCircuit (w + w + (w + 1)) (w + w + w) 1 (by omega)).append
      ((sliceCircuit (w + w + (w + 1)) (w + w) w (by omega)).append
        (sliceCircuit (w + w + (w + 1)) 0 w (by omega))))
  have h3 := Circuit.depth_append_le (Circuit.id signature (w + w)) (subCmpCircuit w)
  have hwire : ((sliceCircuit (w + w + (w + 1)) (w + w + w) 1 (by omega)).append
      ((sliceCircuit (w + w + (w + 1)) (w + w) w (by omega)).append
        (sliceCircuit (w + w + (w + 1)) 0 w (by omega)))).depth = 0 := by
    have ha := Circuit.depth_append_le (sliceCircuit (w + w + (w + 1)) (w + w + w) 1 (by omega))
      ((sliceCircuit (w + w + (w + 1)) (w + w) w (by omega)).append
        (sliceCircuit (w + w + (w + 1)) 0 w (by omega)))
    have hb := Circuit.depth_append_le (sliceCircuit (w + w + (w + 1)) (w + w) w (by omega))
      (sliceCircuit (w + w + (w + 1)) 0 w (by omega))
    rw [depth_sliceCircuit, depth_sliceCircuit] at hb
    rw [depth_sliceCircuit] at ha
    omega
  have hid : (Circuit.id signature (w + w)).depth = 0 := Circuit.depth_wiring id
  rw [hid] at h3
  unfold condSubCircuit
  omega

/-- Binary decoder tree circuit on `b` input bits producing `2 ^ b` one-hot indicator outputs
`j ↦ decide (bsVal x = j.val)`. Depth `≤ 2 * b + 1`, size `≤ 4 * 2 ^ b`. -/
def decoderCircuit : (b : ℕ) → Circuit signature b (2 ^ b)
  | 0 => Circuit.oneGate (.const true) Fin.elim0
  | b + 1 =>
    let stage1 : Circuit signature (b + 1) (2 + 2 ^ b) :=
      ((sliceCircuit (b + 1) b 1 (by omega)).append
        (Circuit.oneGate .not (fun _ => Fin.last b))).append
      ((decoderCircuit b).comp (sliceCircuit (b + 1) 0 b (by omega)))
    let stage2 : Circuit signature (2 + 2 ^ b) (2 ^ (b + 1)) :=
      Circuit.pi fun j : Fin (2 ^ (b + 1)) =>
        if hj : j.val < 2 ^ b then
          Circuit.oneGate .and ![⟨1, by omega⟩, Fin.natAdd 2 ⟨j.val, hj⟩]
        else
          Circuit.oneGate .and ![⟨0, by omega⟩, Fin.natAdd 2 ⟨j.val - 2 ^ b, by
            have hlt : j.val < 2 * 2 ^ b := by simpa [pow_succ'] using j.isLt
            omega⟩]
    stage2.comp stage1

theorem eval_decoderCircuit (b : ℕ) (x : BitString b) (j : Fin (2 ^ b)) :
    (decoderCircuit b).eval interpretation x j = decide (bsVal x = j.val) := by
  induction b with
  | zero =>
    fin_cases j
    have hx : bsVal x = 0 := Nat.lt_one_iff.mp (BitString.equivFin 0 x).isLt
    rw [hx]
    simp [decoderCircuit, Circuit.eval_oneGate, interpretation_const]
  | succ b ih =>
    simp only [decoderCircuit, Circuit.eval_comp, Circuit.eval_pi, Circuit.eval_append]
    have hinit : (sliceCircuit (b + 1) 0 b (by omega)).eval interpretation x = Fin.init x := by
      funext i
      rw [eval_sliceCircuit]
      dsimp only [Fin.init]
      congr 1
      exact Fin.ext (by simp)
    have hsplit : bsVal x = bsVal (Fin.init x) + (x (Fin.last b)).toNat * 2 ^ b :=
      BitString.val_equivFin_succ x
    have hinit_lt : bsVal (Fin.init x) < 2 ^ b := (BitString.equivFin b _).isLt
    set w1 : BitString (2 + 2 ^ b) := Fin.append (Fin.append
      ((sliceCircuit (b + 1) b 1 (by omega)).eval interpretation x)
      ((Circuit.oneGate Op.not (fun _ => Fin.last b) : Circuit signature (b + 1) 1).eval
        interpretation x))
      ((decoderCircuit b).eval interpretation ((sliceCircuit (b + 1) 0 b (by omega)).eval
        interpretation x))
    have h0 : w1 ⟨0, by omega⟩ = x (Fin.last b) := by
      have hidx : (⟨0, by omega⟩ : Fin (2 + 2 ^ b)) =
          Fin.castAdd (2 ^ b) (Fin.castAdd 1 (0 : Fin 1)) := rfl
      rw [hidx]; simp only [w1, Fin.append_left]
      rw [eval_sliceCircuit]; simp [Fin.last]
    have h1 : w1 ⟨1, by omega⟩ = !(x (Fin.last b)) := by
      have hidx : (⟨1, by omega⟩ : Fin (2 + 2 ^ b)) =
          Fin.castAdd (2 ^ b) (Fin.natAdd 1 (0 : Fin 1)) := Fin.ext (by simp)
      rw [hidx]; simp only [w1, Fin.append_left, Fin.append_right]
      simp [Circuit.eval_oneGate, interpretation_not]
    have hdec : ∀ k : Fin (2 ^ b), w1 (Fin.natAdd 2 k) = decide (bsVal (Fin.init x) = k.val) := by
      intro k
      simp only [w1, Fin.append_right, hinit, ih]
    by_cases hj : j.val < 2 ^ b
    · simp only [hj, ↓reduceDIte, Circuit.eval_oneGate, interpretation_and,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      change (w1 ⟨1, by omega⟩ && w1 (Fin.natAdd 2 ⟨j.val, hj⟩)) = _
      rw [h1, hdec]
      cases hmsb : x (Fin.last b)
      · simp only [hmsb, Bool.toNat_false, zero_mul, add_zero] at hsplit
        simp [hsplit]
      · simp only [hmsb, Bool.toNat_true, one_mul] at hsplit
        simp [show bsVal x ≠ j.val by omega]
    · simp only [hj, ↓reduceDIte, Circuit.eval_oneGate, interpretation_and,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      change (w1 ⟨0, by omega⟩ && w1 (Fin.natAdd 2 ⟨j.val - 2 ^ b, by
        have hlt : j.val < 2 * 2 ^ b := by simpa [pow_succ'] using j.isLt
        omega⟩)) = _
      rw [h0, hdec]
      cases hmsb : x (Fin.last b)
      · simp only [hmsb, Bool.toNat_false, zero_mul, add_zero] at hsplit
        simp [show bsVal x ≠ j.val by omega]
      · simp only [hmsb, Bool.toNat_true, one_mul] at hsplit
        have heq : (bsVal (Fin.init x) = j.val - 2 ^ b) ↔ bsVal x = j.val := by omega
        simp [heq]

theorem size_decoderCircuit_le (b : ℕ) : (decoderCircuit b).size ≤ 4 * 2 ^ b := by
  induction b with
  | zero => simp [decoderCircuit]
  | succ b ih =>
    have hstage2 : (Circuit.pi (fun j : Fin (2 ^ (b + 1)) =>
        if hj : j.val < 2 ^ b then
          Circuit.oneGate Op.and ![⟨1, by omega⟩, Fin.natAdd 2 ⟨j.val, hj⟩]
        else
          Circuit.oneGate Op.and ![⟨0, by omega⟩, Fin.natAdd 2 ⟨j.val - 2 ^ b, by
            have hlt : j.val < 2 * 2 ^ b := by simpa [pow_succ'] using j.isLt
            omega⟩]) :
        Circuit signature (2 + 2 ^ b) (2 ^ (b + 1))).size = 2 ^ (b + 1) := by
      rw [Circuit.size_pi]
      have : ∀ j : Fin (2 ^ (b + 1)),
          (if hj : j.val < 2 ^ b then
            (Circuit.oneGate Op.and ![⟨1, by omega⟩, Fin.natAdd 2 ⟨j.val, hj⟩] :
              Circuit signature (2 + 2 ^ b) 1)
          else
            Circuit.oneGate Op.and ![⟨0, by omega⟩, Fin.natAdd 2 ⟨j.val - 2 ^ b, by
              have hlt : j.val < 2 * 2 ^ b := by simpa [pow_succ'] using j.isLt
              omega⟩]).size = 1 := by
        intro j; by_cases hj : j.val < 2 ^ b <;> simp [hj]
      simp_rw [this]
      simp
    have hsz : (decoderCircuit (b + 1)).size = 2 ^ (b + 1) + 1 + (decoderCircuit b).size := by
      change ((Circuit.pi (fun j : Fin (2 ^ (b + 1)) =>
        if hj : j.val < 2 ^ b then
          Circuit.oneGate Op.and ![⟨1, by omega⟩, Fin.natAdd 2 ⟨j.val, hj⟩]
        else
          Circuit.oneGate Op.and ![⟨0, by omega⟩, Fin.natAdd 2 ⟨j.val - 2 ^ b, by
            have hlt : j.val < 2 * 2 ^ b := by simpa [pow_succ'] using j.isLt
            omega⟩])).comp
        (((sliceCircuit (b + 1) b 1 (by omega)).append
          (Circuit.oneGate Op.not (fun _ => Fin.last b))).append
          ((decoderCircuit b).comp (sliceCircuit (b + 1) 0 b (by omega))))).size = _
      rw [Circuit.size_comp, hstage2, Circuit.size_append, Circuit.size_append, Circuit.size_comp,
        size_sliceCircuit, size_sliceCircuit, Circuit.size_oneGate]
      omega
    rw [hsz, pow_succ']
    have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    omega

theorem depth_decoderCircuit_le (b : ℕ) : (decoderCircuit b).depth ≤ 2 * b + 1 := by
  induction b with
  | zero => simp [decoderCircuit]
  | succ b ih =>
    have hstage2 : (Circuit.pi (fun j : Fin (2 ^ (b + 1)) =>
        if hj : j.val < 2 ^ b then
          Circuit.oneGate Op.and ![⟨1, by omega⟩, Fin.natAdd 2 ⟨j.val, hj⟩]
        else
          Circuit.oneGate Op.and ![⟨0, by omega⟩, Fin.natAdd 2 ⟨j.val - 2 ^ b, by
            have hlt : j.val < 2 * 2 ^ b := by simpa [pow_succ'] using j.isLt
            omega⟩]) :
        Circuit signature (2 + 2 ^ b) (2 ^ (b + 1))).depth ≤ 1 := by
      refine Circuit.depth_pi_le _ fun j => ?_
      by_cases hj : j.val < 2 ^ b <;> simp [hj]
    have hcomp := Circuit.depth_comp_le
      (Circuit.pi (fun j : Fin (2 ^ (b + 1)) =>
        if hj : j.val < 2 ^ b then
          Circuit.oneGate Op.and ![⟨1, by omega⟩, Fin.natAdd 2 ⟨j.val, hj⟩]
        else
          Circuit.oneGate Op.and ![⟨0, by omega⟩, Fin.natAdd 2 ⟨j.val - 2 ^ b, by
            have hlt : j.val < 2 * 2 ^ b := by simpa [pow_succ'] using j.isLt
            omega⟩]))
      (((sliceCircuit (b + 1) b 1 (by omega)).append
        (Circuit.oneGate Op.not (fun _ => Fin.last b))).append
        ((decoderCircuit b).comp (sliceCircuit (b + 1) 0 b (by omega))))
    have happ1 := Circuit.depth_append_le
      ((sliceCircuit (b + 1) b 1 (by omega)).append
        (Circuit.oneGate Op.not (fun _ => Fin.last b)))
      ((decoderCircuit b).comp (sliceCircuit (b + 1) 0 b (by omega)))
    have happ2 := Circuit.depth_append_le
      (sliceCircuit (b + 1) b 1 (by omega))
      (Circuit.oneGate Op.not (fun _ => Fin.last b))
    have hdec : ((decoderCircuit b).comp (sliceCircuit (b + 1) 0 b (by omega))).depth ≤
        2 * b + 1 :=
      (Circuit.depth_comp_le (decoderCircuit b) (sliceCircuit (b + 1) 0 b (by omega))).trans
        (by rw [depth_sliceCircuit]; omega)
    have hs1 : (sliceCircuit (b + 1) b 1 (by omega)).depth = 0 := depth_sliceCircuit _
    have hnot : (Circuit.oneGate Op.not (fun _ => Fin.last b) : Circuit signature (b + 1) 1).depth =
        1 := Circuit.depth_oneGate _ _
    change ((Circuit.pi (fun j : Fin (2 ^ (b + 1)) =>
      if hj : j.val < 2 ^ b then
        Circuit.oneGate Op.and ![⟨1, by omega⟩, Fin.natAdd 2 ⟨j.val, hj⟩]
      else
        Circuit.oneGate Op.and ![⟨0, by omega⟩, Fin.natAdd 2 ⟨j.val - 2 ^ b, by
          have hlt : j.val < 2 * 2 ^ b := by simpa [pow_succ'] using j.isLt
          omega⟩])).comp
      (((sliceCircuit (b + 1) b 1 (by omega)).append
        (Circuit.oneGate Op.not (fun _ => Fin.last b))).append
        ((decoderCircuit b).comp (sliceCircuit (b + 1) 0 b (by omega))))).depth ≤ _
    omega

/-- Lookup-table circuit realizing ANY function `f : BitString b → BitString w` via
`decoderCircuit b` followed by `w` balanced OR trees over active entries.
Depth `≤ 3 * b + 2`, size `≤ (w + 4) * 2 ^ b + w`. -/
def lutCircuit (b w : ℕ) (f : BitString b → BitString w) : Circuit signature b w :=
  let outLayer : Circuit signature (2 ^ b) w :=
    Circuit.pi fun outBit : Fin w =>
      balancedOr (2 ^ b)
        ((List.finRange (2 ^ b)).filterMap fun v =>
          if f ((BitString.equivFin b).symm v) outBit then
            some (Circuit.wiring signature fun _ : Fin 1 => v)
          else none)
  outLayer.comp (decoderCircuit b)

theorem eval_lutCircuit (b w : ℕ) (f : BitString b → BitString w) (x : BitString b) :
    (lutCircuit b w f).eval interpretation x = f x := by
  funext outBit
  simp only [lutCircuit, Circuit.eval_comp, Circuit.eval_pi, eval_balancedOr]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · rintro ⟨C, hC, htrue⟩
    rw [List.mem_filterMap] at hC
    rcases hC with ⟨v, _, hv⟩
    by_cases hf : f ((BitString.equivFin b).symm v) outBit = true
    · simp only [hf, ↓reduceIte, Option.some.injEq] at hv
      subst hv
      simp only [Circuit.eval_wiring, Function.comp_apply, eval_decoderCircuit,
        decide_eq_true_eq] at htrue
      have hx : BitString.equivFin b x = v := Fin.ext htrue
      simpa [← hx] using hf
    · simp only [hf, ↓reduceIte, reduceCtorEq] at hv
  · intro hfx
    set v := BitString.equivFin b x
    refine ⟨Circuit.wiring signature (fun _ : Fin 1 => v), ?_, ?_⟩
    · rw [List.mem_filterMap]
      refine ⟨v, List.mem_finRange v, ?_⟩
      simp [v, hfx]
    · simp [Circuit.eval_wiring, eval_decoderCircuit, v, bsVal]

theorem size_lutCircuit_le (b w : ℕ) (f : BitString b → BitString w) :
    (lutCircuit b w f).size ≤ (w + 4) * 2 ^ b + w := by
  unfold lutCircuit
  rw [Circuit.size_comp, Circuit.size_pi]
  have hdec := size_decoderCircuit_le b
  have hbit : ∀ outBit : Fin w,
      (balancedOr (2 ^ b) ((List.finRange (2 ^ b)).filterMap fun v =>
        if f ((BitString.equivFin b).symm v) outBit then
          some (Circuit.wiring signature fun _ : Fin 1 => v)
        else none)).size ≤ 1 + 2 ^ b := by
    intro outBit
    set l := (List.finRange (2 ^ b)).filterMap fun v =>
      if f ((BitString.equivFin b).symm v) outBit then
        some (Circuit.wiring signature fun _ : Fin 1 => v)
      else none
    have h1 := size_balancedOr_le l
    have hsum0 : (l.map Circuit.size).sum = 0 := by
      have hall : ∀ C ∈ l, C.size = 0 := by
        intro C hC
        rw [List.mem_filterMap] at hC
        rcases hC with ⟨v, _, hv⟩
        by_cases hf : f ((BitString.equivFin b).symm v) outBit = true
        · simp only [hf, ↓reduceIte, Option.some.injEq] at hv; subst hv; rfl
        · simp only [hf, ↓reduceIte, reduceCtorEq] at hv
      rw [List.sum_eq_zero_iff]
      intro s hs
      rcases List.mem_map.mp hs with ⟨C, hC, rfl⟩
      exact hall C hC
    have hlen : l.length ≤ 2 ^ b := by
      have hle := List.length_filterMap_le
        (fun v : Fin (2 ^ b) =>
          if f ((BitString.equivFin b).symm v) outBit then
            some (Circuit.wiring signature fun _ : Fin 1 => v)
          else none)
        (List.finRange (2 ^ b))
      simpa using hle
    omega
  have hsum_w : (∑ outBit : Fin w,
      (balancedOr (2 ^ b) ((List.finRange (2 ^ b)).filterMap fun v =>
        if f ((BitString.equivFin b).symm v) outBit then
          some (Circuit.wiring signature fun _ : Fin 1 => v)
        else none)).size) ≤ w * (1 + 2 ^ b) := by
    calc _ ≤ ∑ _outBit : Fin w, (1 + 2 ^ b) := Finset.sum_le_sum fun i _ => hbit i
      _ = w * (1 + 2 ^ b) := by simp
  nlinarith

theorem depth_lutCircuit_le (b w : ℕ) (f : BitString b → BitString w) :
    (lutCircuit b w f).depth ≤ 3 * b + 2 := by
  unfold lutCircuit
  dsimp only
  have hcomp := Circuit.depth_comp_le
    (Circuit.pi fun outBit : Fin w =>
      balancedOr (2 ^ b)
        ((List.finRange (2 ^ b)).filterMap fun v =>
          if f ((BitString.equivFin b).symm v) outBit then
            some (Circuit.wiring signature fun _ : Fin 1 => v)
          else none))
    (decoderCircuit b)
  have hdec := depth_decoderCircuit_le b
  have hout : (Circuit.pi fun outBit : Fin w =>
      balancedOr (2 ^ b) ((List.finRange (2 ^ b)).filterMap fun v =>
        if f ((BitString.equivFin b).symm v) outBit then
          some (Circuit.wiring signature fun _ : Fin 1 => v)
        else none)).depth ≤ 1 + b := by
    refine Circuit.depth_pi_le _ fun outBit => ?_
    set l := (List.finRange (2 ^ b)).filterMap fun v =>
      if f ((BitString.equivFin b).symm v) outBit then
        some (Circuit.wiring signature fun _ : Fin 1 => v)
      else none
    have hD : ∀ C ∈ l, C.depth ≤ 0 := by
      intro C hC
      rw [List.mem_filterMap] at hC
      rcases hC with ⟨v, _, hv⟩
      by_cases hf : f ((BitString.equivFin b).symm v) outBit = true
      · simp only [hf, ↓reduceIte, Option.some.injEq] at hv; subst hv; simp
      · simp only [hf, ↓reduceIte, reduceCtorEq] at hv
    have hb := depth_balancedOr_le l hD
    have hlen : l.length ≤ 2 ^ b := by
      simpa using List.length_filterMap_le
        (fun v : Fin (2 ^ b) =>
          if f ((BitString.equivFin b).symm v) outBit then
            some (Circuit.wiring signature fun _ : Fin 1 => v)
          else none)
        (List.finRange (2 ^ b))
    have hclog : Nat.clog 2 l.length ≤ b := Nat.clog_le_of_le_pow hlen
    omega
  omega

end Papers.arxiv_2205_05594
