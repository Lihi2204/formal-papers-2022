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
public import CslibFrontier.Computability.Circuit.Boolean.Comparison
public import CslibFrontier.Computability.Circuit.Boolean.Modular.Multiply
public import CslibFrontier.Computability.Circuit.Boolean.WordConstant
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Papers.arxiv_2205_05594.Algorithms
public import Papers.arxiv_2205_05594.CircuitArithmetic
public import Papers.arxiv_2205_05594.CircuitCombinators
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Delay Encryption by Cubing: Barrett Reduction and MSB Normalization Circuits

Fan-in-2 Boolean circuits for variable-modulus and constant-modulus Barrett reduction, plus
`O(log n)`-depth MSB normalization and one-hot right-shifting, supporting Section 4.5 of
Ivo Maffei and A. W. Roscoe, *Delay Encryption by Cubing* (`arXiv:2205.05594`,
`main.tex`, lines 797–805).

## Main definitions

* `Papers.arxiv_2205_05594.barrettReduceCircuit`: `O(log(m + w))`-depth, `O((m + w)^2)`-size
  fan-in-2 Barrett reduction circuit computing `a % b` given `(a, b, ⌊2^(m+1) / b⌋)`.
* `Papers.arxiv_2205_05594.barrettConstCircuit`: constant-modulus specialization `a ↦ a % p`.
* `Papers.arxiv_2205_05594.msbOneHotCircuit`, `normalizeCircuit`, `shiftRightByMsbCircuit`:
  `O(log n)`-depth MSB normalization `m ↦ (m * 2^(n - 1 - ⌊log₂ m⌋), one-hot ⌊log₂ m⌋)` and
  companion right-shifter.
-/

public section

namespace Papers.arxiv_2205_05594

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### General Width-Conversion Helper -/

/-- For arbitrary widths `n, m`, `zeroExtendCircuit n m` computes `bsVal x % 2 ^ m` (zero-extending
when `n ≤ m` and truncating to the low `m` bits when `m < n`). -/
theorem bsVal_eval_zeroExtendCircuit_mod (n m : ℕ) (x : BitString n) :
    bsVal ((zeroExtendCircuit n m).eval interpretation x) = bsVal x % 2 ^ m := by
  by_cases h : n ≤ m
  · rw [bsVal_eval_zeroExtendCircuit h]
    exact (Nat.mod_eq_of_lt ((BitString.equivFin n x).isLt.trans_le
      (Nat.pow_le_pow_right (by omega) h))).symm
  · have hm : m ≤ n := by omega
    have heq : (zeroExtendCircuit n m).eval interpretation x =
        fun i : Fin m => x ⟨0 + i.val, by omega⟩ := by
      funext i
      rw [eval_zeroExtendCircuit]
      have hilt : i.val < n := lt_of_lt_of_le i.isLt hm
      simp [BitString.zeroExtend, hilt]
    rw [heq, bsVal_slice (by omega)]
    simp

/-! ### Barrett Modular Reduction Circuit -/

/-- Fan-in-2 Barrett modular reduction circuit taking `(a : BitString m, b : BitString w,
q : BitString (m + 2))` and outputting `a % b` in `w` bits whenever `0 < bsVal b` and
`bsVal q = 2 ^ (m + 1) / bsVal b`. -/
def barrettReduceCircuit (m w : ℕ) : Circuit signature (m + w + (m + 2)) w :=
  let W := m + w + (m + 2)
  let aWire := sliceCircuit W 0 m (by omega)
  let bWire := sliceCircuit W m w (by omega)
  let qWire := sliceCircuit W (m + w) (m + 2) (by omega)
  let prod1 := (exactMulCircuit (m + 2)).comp
    (((zeroExtendCircuit m (m + 2)).comp aWire).append qWire)
  let uCirc := (sliceCircuit (2 * (m + 2)) (m + 1) m (by omega)).comp prod1
  let uLow := (zeroExtendCircuit m (w + 1)).comp uCirc
  let bExt := (zeroExtendCircuit w (w + 1)).comp bWire
  let ubLow := (Modular.multiply (w + 1)).comp (uLow.append bExt)
  let aLow := (zeroExtendCircuit m (w + 1)).comp aWire
  let rBits := (sliceCircuit (w + 2) 0 (w + 1) (by omega)).comp
    ((subCmpCircuit (w + 1)).comp (aLow.append ubLow))
  let outExt := (condSubCircuit (w + 1)).comp (rBits.append bExt)
  (sliceCircuit (w + 1) 0 w (by omega)).comp outExt

/-- Correctness of `barrettReduceCircuit m w`: computes exact `bsVal a % bsVal b` whenever
`0 < bsVal b` and `bsVal q = 2 ^ (m + 1) / bsVal b`. -/
theorem bsVal_eval_barrettReduceCircuit {m w : ℕ} (a : BitString m) (b : BitString w)
    (q : BitString (m + 2)) (hb : 0 < bsVal b) (hq : bsVal q = 2 ^ (m + 1) / bsVal b) :
    bsVal ((barrettReduceCircuit m w).eval interpretation (Fin.append (Fin.append a b) q)) =
      bsVal a % bsVal b := by
  set W := m + w + (m + 2)
  set inp : BitString W := Fin.append (Fin.append a b) q
  have haW : (sliceCircuit W 0 m (by omega)).eval interpretation inp = a := by
    funext i; rw [eval_sliceCircuit]; dsimp only
    simp only [Nat.zero_add]
    exact (fin_append_left_val _ _ (by omega : i.val < m + w)).trans
      (fin_append_left_val _ _ i.isLt)
  have hbW : (sliceCircuit W m w (by omega)).eval interpretation inp = b := by
    funext i; rw [eval_sliceCircuit]
    change Fin.append (Fin.append a b) q ⟨m + i.val, by omega⟩ = b i
    rw [fin_append_left_val _ _ (by omega : m + i.val < m + w), fin_append_right_val _ _ i.isLt]
  have hqW : (sliceCircuit W (m + w) (m + 2) (by omega)).eval interpretation inp = q := by
    funext i; rw [eval_sliceCircuit]
    change Fin.append (Fin.append a b) q ⟨(m + w) + i.val, by omega⟩ = q i
    exact fin_append_right_val _ _ i.isLt
  have ha_lt : bsVal a < 2 ^ m := (BitString.equivFin m a).isLt
  have hb_lt : bsVal b < 2 ^ w := (BitString.equivFin w b).isLt
  have hspec := barrettRaw_spec (m := m) hb ha_lt
  set u := (bsVal a * (2 ^ (m + 1) / bsVal b)) / 2 ^ (m + 1)
  have hu_lt : u < 2 ^ m := by
    have : u * 1 ≤ u * bsVal b := Nat.mul_le_mul_left u hb
    omega
  set uCirc : Circuit signature W m :=
    (sliceCircuit (2 * (m + 2)) (m + 1) m (by omega)).comp
      ((exactMulCircuit (m + 2)).comp
        (((zeroExtendCircuit m (m + 2)).comp (sliceCircuit W 0 m (by omega))).append
          (sliceCircuit W (m + w) (m + 2) (by omega))))
  have huCirc : bsVal (uCirc.eval interpretation inp) = u := by
    simp only [uCirc, Circuit.eval_comp, Circuit.eval_append, haW, hqW,
      bsVal_eval_sliceCircuit, bsVal_eval_exactMulCircuit,
      bsVal_eval_zeroExtendCircuit (by omega : m ≤ m + 2), hq]
    exact Nat.mod_eq_of_lt hu_lt
  set ubLow : Circuit signature W (w + 1) :=
    (Modular.multiply (w + 1)).comp
      (((zeroExtendCircuit m (w + 1)).comp uCirc).append
        ((zeroExtendCircuit w (w + 1)).comp (sliceCircuit W m w (by omega))))
  have hubLow : bsVal (ubLow.eval interpretation inp) = (u * bsVal b) % 2 ^ (w + 1) := by
    simp only [ubLow, Circuit.eval_comp, Circuit.eval_append, hbW]
    rw [bsVal_eq, Modular.val_eval_multiply]
    have h1 := bsVal_eval_zeroExtendCircuit_mod m (w + 1) (uCirc.eval interpretation inp)
    have h2 := bsVal_eval_zeroExtendCircuit (by omega : w ≤ w + 1) b
    simp only [bsVal_eq] at h1 h2 huCirc ⊢
    rw [h1, huCirc, h2, Nat.mod_mul_mod]
  set rBits : Circuit signature W (w + 1) :=
    (sliceCircuit (w + 2) 0 (w + 1) (by omega)).comp
      ((subCmpCircuit (w + 1)).comp
        (((zeroExtendCircuit m (w + 1)).comp (sliceCircuit W 0 m (by omega))).append ubLow))
  have hrBits : bsVal (rBits.eval interpretation inp) = barrettRaw m (bsVal a) (bsVal b) := by
    simp only [rBits, Circuit.eval_comp, Circuit.eval_append, haW,
      bsVal_eval_sliceCircuit, pow_zero, Nat.div_one, bsVal_eval_subCmpCircuit,
      bsVal_eval_zeroExtendCircuit_mod, hubLow]
    set M := 2 ^ (w + 1)
    set r := barrettRaw m (bsVal a) (bsVal b)
    have hr_def : r = bsVal a - u * bsVal b := barrettRaw_eq m (bsVal a) (bsVal b)
    have hr_lt : r < M := by
      have h2b : r < 2 * bsVal b := hspec.2.1
      have hM : M = 2 * 2 ^ w := pow_succ' 2 w
      omega
    have ha_eq : bsVal a = u * bsVal b + r := by omega
    have hmod_a : bsVal a % M = ((u * bsVal b) % M + r) % M := by
      rw [ha_eq, Nat.add_mod, Nat.mod_eq_of_lt hr_lt]
    have hlt1 : (u * bsVal b) % M < M := Nat.mod_lt _ (Nat.two_pow_pos (w + 1))
    by_cases hsum : (u * bsVal b) % M + r < M
    · rw [Nat.mod_eq_of_lt hsum] at hmod_a
      rw [hmod_a]
      have : M + ((u * bsVal b) % M + r) - (u * bsVal b) % M = M + r := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hr_lt]
    · have hmod_sub : ((u * bsVal b) % M + r) % M = (u * bsVal b) % M + r - M := by
        rw [Nat.mod_eq_sub_mod (by omega : M ≤ (u * bsVal b) % M + r)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod_sub] at hmod_a
      rw [hmod_a]
      have : M + ((u * bsVal b) % M + r - M) - (u * bsVal b) % M = r := by omega
      rw [this, Nat.mod_eq_of_lt hr_lt]
  have hcirc : barrettReduceCircuit m w =
      (sliceCircuit (w + 1) 0 w (by omega)).comp
        ((condSubCircuit (w + 1)).comp
          (rBits.append ((zeroExtendCircuit w (w + 1)).comp (sliceCircuit W m w (by omega))))) :=
    rfl
  rw [hcirc]
  simp only [Circuit.eval_comp, Circuit.eval_append, hbW, bsVal_eval_sliceCircuit, pow_zero,
    Nat.div_one, bsVal_eval_condSubCircuit, hrBits,
    bsVal_eval_zeroExtendCircuit (by omega : w ≤ w + 1)]
  have hred : (if bsVal b ≤ barrettRaw m (bsVal a) (bsVal b) then
      barrettRaw m (bsVal a) (bsVal b) - bsVal b else barrettRaw m (bsVal a) (bsVal b)) =
      bsVal a % bsVal b := by
    rw [← barrettReduce_eq]
    exact barrettReduce_eq_mod hb ha_lt
  rw [hred]
  exact Nat.mod_eq_of_lt ((Nat.mod_lt _ hb).trans hb_lt)

theorem size_barrettReduceCircuit_le (m w : ℕ) :
    (barrettReduceCircuit m w).size ≤ 260 * (m + 3) ^ 2 + 115 * (w + 2) ^ 2 := by
  unfold barrettReduceCircuit
  dsimp only
  simp only [Circuit.size_comp, Circuit.size_append, size_sliceCircuit, size_zeroExtendCircuit]
  have h1 := size_exactMulCircuit_le (m + 2)
  have h2 := Modular.size_multiply_le (w + 1)
  have h3 := size_subCmpCircuit_le (w + 1)
  have h4 := size_condSubCircuit_le (w + 1)
  have he1 : 63 * (2 * (m + 2) + 1) ^ 2 = 252 * (m + 2) ^ 2 + 252 * (m + 2) + 63 := by ring
  have he2 : (m + 3) ^ 2 = (m + 2) ^ 2 + 2 * (m + 2) + 1 := by ring
  have he3 : (w + 2) ^ 2 = w ^ 2 + 4 * w + 4 := by ring
  have hsq : 1 ≤ (w + 2) ^ 2 := by nlinarith
  have hw_le : w ≤ (w + 2) ^ 2 := by nlinarith
  have hm_le : m + 2 ≤ (m + 2) ^ 2 := by nlinarith
  nlinarith

theorem depth_barrettReduceCircuit_le (m w : ℕ) :
    (barrettReduceCircuit m w).depth ≤
      42 + 14 * Nat.clog 2 (2 * m + 5) + 18 * Nat.clog 2 (w + 2) := by
  unfold barrettReduceCircuit
  dsimp only
  have hm1 : (exactMulCircuit (m + 2)).depth ≤ 10 + 14 * Nat.clog 2 (2 * m + 5) := by
    simpa [show 2 * (m + 2) + 1 = 2 * m + 5 by ring] using depth_exactMulCircuit_le (m + 2)
  have hm2 : (Modular.multiply (w + 1)).depth ≤ 9 + 14 * Nat.clog 2 (w + 2) :=
    Modular.depth_multiply_le (w + 1)
  have hsub : (subCmpCircuit (w + 1)).depth ≤ 8 + 2 * Nat.clog 2 (w + 2) :=
    depth_subCmpCircuit_le (w + 1)
  have hcsub : (condSubCircuit (w + 1)).depth ≤ 11 + 2 * Nat.clog 2 (w + 2) :=
    depth_condSubCircuit_le (w + 1)
  have hze1 := depth_zeroExtendCircuit_le m (m + 2)
  have hze2 := depth_zeroExtendCircuit_le m (w + 1)
  have hze3 := depth_zeroExtendCircuit_le w (w + 1)
  have hds {a lo len : ℕ} {h : lo + len ≤ a} : (sliceCircuit a lo len h).depth ≤ 0 :=
    (depth_sliceCircuit h).le
  refine (depth_comp_le_add hds
    (depth_comp_le_add hcsub
      (depth_append_le_max
        (depth_comp_le_add hds
          (depth_comp_le_add hsub
            (depth_append_le_max
              (depth_comp_le_add hze2 hds)
              (depth_comp_le_add hm2
                (depth_append_le_max
                  (depth_comp_le_add hze2
                    (depth_comp_le_add hds
                      (depth_comp_le_add hm1
                        (depth_append_le_max (depth_comp_le_add hze1 hds) hds))))
                  (depth_comp_le_add hze3 hds))))))
        (depth_comp_le_add hze3 hds)))).trans (by omega)

/-- Constant-modulus Barrett reduction circuit computing `a ↦ a % p` for hardwired `0 < p < 2^w`. -/
def barrettConstCircuit (m w p : ℕ) : Circuit signature m w :=
  (barrettReduceCircuit m w).comp
    (((Circuit.id signature m).append (wordConstCircuit m (natToBits w p))).append
      (wordConstCircuit m (natToBits (m + 2) (2 ^ (m + 1) / p))))

theorem bsVal_eval_barrettConstCircuit {m w p : ℕ} (hp : 0 < p) (hpw : p < 2 ^ w)
    (a : BitString m) :
    bsVal ((barrettConstCircuit m w p).eval interpretation a) = bsVal a % p := by
  unfold barrettConstCircuit
  rw [Circuit.eval_comp, Circuit.eval_append, Circuit.eval_append]
  have hid : (Circuit.id signature m).eval interpretation a = a := by
    simp [Circuit.id, Circuit.eval_wiring]
  rw [hid, eval_wordConstCircuit, eval_wordConstCircuit]
  have hbp : bsVal (natToBits w p) = p := bsVal_natToBits_of_lt hpw
  have hqlt : 2 ^ (m + 1) / p < 2 ^ (m + 2) := by
    calc 2 ^ (m + 1) / p ≤ 2 ^ (m + 1) := Nat.div_le_self _ _
      _ < 2 ^ (m + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hqp : bsVal (natToBits (m + 2) (2 ^ (m + 1) / p)) = 2 ^ (m + 1) / p :=
    bsVal_natToBits_of_lt hqlt
  have hres := bsVal_eval_barrettReduceCircuit a (natToBits w p)
    (natToBits (m + 2) (2 ^ (m + 1) / p)) (by omega) (by rw [hbp, hqp])
  rwa [hbp] at hres

theorem size_barrettConstCircuit_le (m w p : ℕ) :
    (barrettConstCircuit m w p).size ≤ 260 * (m + 3) ^ 2 + 115 * (w + 2) ^ 2 + 4 := by
  unfold barrettConstCircuit
  rw [Circuit.size_comp, Circuit.size_append, Circuit.size_append,
    size_wordConstCircuit, size_wordConstCircuit]
  have h1 := size_barrettReduceCircuit_le m w
  have hid : (Circuit.id signature m).size = 0 := Circuit.size_wiring id
  omega

theorem depth_barrettConstCircuit_le (m w p : ℕ) :
    (barrettConstCircuit m w p).depth ≤
      43 + 14 * Nat.clog 2 (2 * m + 5) + 18 * Nat.clog 2 (w + 2) := by
  unfold barrettConstCircuit
  have hid : (Circuit.id signature m).depth ≤ 0 := (Circuit.depth_wiring id).le
  have h := depth_comp_le_add (depth_barrettReduceCircuit_le m w)
    (depth_append_le_max
      (depth_append_le_max hid (depth_wordConstCircuit_le m (natToBits w p)))
      (depth_wordConstCircuit_le m (natToBits (m + 2) (2 ^ (m + 1) / p))))
  omega

/-! ### MSB Normalization and One-Hot Right Shift Circuits -/

/-- Helper circuit taking `Fin.append m isMsb` and shifting `m` left by a fixed amount `s`
into `n` bits (truncating above `n` bits, using 1 false gate). -/
private def fixedShiftLeftIn (n s : ℕ) : Circuit signature (n + n) n :=
  (Circuit.wiring signature fun i : Fin n =>
      if hi : s ≤ i.val then Fin.castAdd 1 (Fin.castAdd n ⟨i.val - s, by omega⟩)
      else Fin.natAdd (n + n) (0 : Fin 1)).comp
    ((Circuit.id signature (n + n)).append (Circuit.oneGate (.const false) Fin.elim0))

private lemma eval_fixedShiftLeftIn (n s : ℕ) (m isMsb : BitString n) :
    (fixedShiftLeftIn n s).eval interpretation (Fin.append m isMsb) =
      fun i : Fin n => if _ : s ≤ i.val then m ⟨i.val - s, by omega⟩ else false := by
  funext i
  simp only [fixedShiftLeftIn, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append,
    Circuit.id, Function.comp_apply]
  by_cases hi : s ≤ i.val
  · simp only [hi, ↓reduceDIte, Fin.append_left]
    rw [Function.comp_apply, id_eq, Fin.append_left]
  · simp only [hi, ↓reduceDIte, Fin.append_right, Circuit.eval_oneGate, interpretation_const]

private lemma size_fixedShiftLeftIn (n s : ℕ) : (fixedShiftLeftIn n s).size = 1 := by
  simp [fixedShiftLeftIn]

private lemma depth_fixedShiftLeftIn_le (n s : ℕ) : (fixedShiftLeftIn n s).depth ≤ 1 := by
  circuit_bound [fixedShiftLeftIn]

/-- Helper circuit outputting the one-hot MSB indicator `isMsb : BitString n` of `m : BitString n`:
for `0 < bsVal m`, `isMsb i = decide (i.val = Nat.log 2 (bsVal m))`. -/
def msbOneHotCircuit (n : ℕ) : Circuit signature n n :=
  Circuit.pi fun i : Fin n =>
    let hasAbove := balancedOr n ((List.finRange n).filterMap fun j =>
      if i.val < j.val then some (Circuit.wiring signature fun _ : Fin 1 => j) else none)
    (Circuit.oneGate Op.and ![Fin.castAdd 1 (0 : Fin 1), Fin.natAdd 1 (0 : Fin 1)]).comp
      ((sliceCircuit n i.val 1 (by omega)).append
        ((Circuit.oneGate Op.not (fun _ => (0 : Fin 1))).comp hasAbove))

theorem eval_msbOneHotCircuit {n : ℕ} (m : BitString n) (hm : 0 < bsVal m) (i : Fin n) :
    (msbOneHotCircuit n).eval interpretation m i = decide (i.val = Nat.log 2 (bsVal m)) := by
  set d := Nat.log 2 (bsVal m)
  have hd_lt : d < n :=
    (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr (BitString.equivFin n m).isLt
  have hmd : m ⟨d, hd_lt⟩ = true := by
    rw [← testBit_bsVal m ⟨d, hd_lt⟩]
    have hge : 2 ^ d ≤ bsVal m := Nat.pow_log_le_self 2 (by omega)
    have hlt : bsVal m < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by omega) (bsVal m)
    have hdiv : bsVal m / 2 ^ d = 1 := by
      have h1 : 1 ≤ bsVal m / 2 ^ d := (Nat.le_div_iff_mul_le (Nat.two_pow_pos d)).mpr (by simpa)
      have h2 : bsVal m / 2 ^ d < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).mpr
        (by simpa [pow_succ'] using hlt)
      omega
    rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
    rfl
  have hm_above : ∀ j : Fin n, d < j.val → m j = false := by
    intro j hj
    rw [← testBit_bsVal m j]
    have hlt : bsVal m < 2 ^ j.val := by
      have h1 : bsVal m < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by omega) (bsVal m)
      have h2 : 2 ^ (d + 1) ≤ 2 ^ j.val := Nat.pow_le_pow_right (by omega) hj
      exact h1.trans_le h2
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]
    rfl
  simp only [msbOneHotCircuit, Circuit.eval_pi, Circuit.eval_comp, Circuit.eval_append,
    Circuit.eval_oneGate, interpretation_and, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  change (((sliceCircuit n i.val 1 (by omega)).eval interpretation m 0) &&
    !((balancedOr n ((List.finRange n).filterMap fun j =>
      if i.val < j.val then some (Circuit.wiring signature fun _ : Fin 1 => j) else none)).eval
      interpretation m 0)) = decide (i.val = d)
  have hmi : (sliceCircuit n i.val 1 (by omega)).eval interpretation m 0 = m i := by
    rw [eval_sliceCircuit]; simp
  rw [hmi, eval_balancedOr]
  have hany : (((List.finRange n).filterMap fun j =>
      if i.val < j.val then some (Circuit.wiring signature fun _ : Fin 1 => j) else none).any
      fun C => C.eval interpretation m 0) = decide (i.val < d) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨C, hC, hmC⟩
      rw [List.mem_filterMap] at hC
      rcases hC with ⟨j, _, hj⟩
      by_cases hij : i.val < j.val
      · simp only [hij, ↓reduceIte, Option.some.injEq] at hj
        subst hj
        simp only [Circuit.eval_wiring, Function.comp_apply] at hmC
        by_contra hge
        have hdj : d < j.val := by omega
        have := hm_above j hdj
        simp [this] at hmC
      · simp only [hij, ↓reduceIte, reduceCtorEq] at hj
    · intro hid
      refine ⟨Circuit.wiring signature (fun _ : Fin 1 => ⟨d, hd_lt⟩), ?_, ?_⟩
      · rw [List.mem_filterMap]
        exact ⟨⟨d, hd_lt⟩, List.mem_finRange _, by simp [hid]⟩
      · simp [Circuit.eval_wiring, hmd]
  rw [hany]
  by_cases hid : i.val = d
  · have hmi_t : m i = true := by
      have : i = ⟨d, hd_lt⟩ := Fin.ext hid
      rw [this, hmd]
    simp [hid, hmi_t]
  · by_cases hlt : i.val < d
    · simp [hid, hlt]
    · have hgt : d < i.val := by omega
      simp [hid, hm_above i hgt]

theorem size_msbOneHotCircuit_le (n : ℕ) :
    (msbOneHotCircuit n).size ≤ n * (n + 3) := by
  unfold msbOneHotCircuit
  rw [Circuit.size_pi]
  have hterm : ∀ i : Fin n,
      (((Circuit.oneGate Op.and ![Fin.castAdd 1 (0 : Fin 1), Fin.natAdd 1 (0 : Fin 1)]).comp
        ((sliceCircuit n i.val 1 (by omega)).append
          ((Circuit.oneGate Op.not (fun _ => (0 : Fin 1))).comp
            (balancedOr n ((List.finRange n).filterMap fun j =>
              if i.val < j.val then some (Circuit.wiring signature fun _ : Fin 1 => j)
              else none))))) : Circuit signature n 1).size ≤ n + 3 := by
    intro i
    simp only [Circuit.size_comp, Circuit.size_append, Circuit.size_oneGate, size_sliceCircuit]
    set l := (List.finRange n).filterMap fun j =>
      if i.val < j.val then some (Circuit.wiring signature fun _ : Fin 1 => j) else none
    have hb := size_balancedOr_le l
    have hsum0 : (l.map Circuit.size).sum = 0 := by
      rw [List.sum_eq_zero_iff]
      intro s hs
      rcases List.mem_map.mp hs with ⟨C, hC, rfl⟩
      rw [List.mem_filterMap] at hC
      rcases hC with ⟨j, _, hj⟩
      by_cases hij : i.val < j.val
      · simp only [hij, ↓reduceIte, Option.some.injEq] at hj; subst hj; rfl
      · simp only [hij, ↓reduceIte, reduceCtorEq] at hj
    have hlen : l.length ≤ n :=
      (List.length_filterMap_le _ _).trans (by simp)
    omega
  calc _ ≤ ∑ _i : Fin n, (n + 3) := Finset.sum_le_sum fun i _ => hterm i
    _ = n * (n + 3) := by simp

theorem depth_msbOneHotCircuit_le (n : ℕ) :
    (msbOneHotCircuit n).depth ≤ 3 + Nat.clog 2 n := by
  unfold msbOneHotCircuit
  refine Circuit.depth_pi_le _ fun i => ?_
  dsimp only
  set l := (List.finRange n).filterMap fun j =>
    if i.val < j.val then some (Circuit.wiring signature fun _ : Fin 1 => j) else none
  have hD : ∀ C ∈ l, C.depth ≤ 0 := by
    intro C hC
    rw [List.mem_filterMap] at hC
    rcases hC with ⟨j, _, hj⟩
    by_cases hij : i.val < j.val
    · simp only [hij, ↓reduceIte, Option.some.injEq] at hj; subst hj; simp
    · simp only [hij, ↓reduceIte, reduceCtorEq] at hj
  have hb := depth_balancedOr_le l hD
  have hlen : l.length ≤ n := (List.length_filterMap_le _ _).trans (by simp)
  have hclog : Nat.clog 2 l.length ≤ Nat.clog 2 n := Nat.clog_mono_right 2 hlen
  refine (depth_comp_le_add
    (by simp : (Circuit.oneGate Op.and ![Fin.castAdd 1 (0 : Fin 1), Fin.natAdd 1 (0 : Fin 1)] :
      Circuit signature (1 + 1) 1).depth ≤ 1)
    (depth_append_le_max (depth_sliceCircuit (by omega)).le
      (depth_comp_le_add
        (by simp : (Circuit.oneGate Op.not (fun _ => (0 : Fin 1)) :
          Circuit signature 1 1).depth ≤ 1)
        hb))).trans (by omega)

/-- MSB normalization circuit taking an `n`-bit number `m` and outputting `Fin.append m' isMsb`
where `m' = m * 2 ^ (n - 1 - Nat.log 2 m) ∈ [2 ^ (n - 1), 2 ^ n)` and `isMsb` is one-hot at
`Nat.log 2 m`. -/
def normalizeCircuit (n : ℕ) : Circuit signature n (n + n) :=
  let mWithMsb := (Circuit.id signature n).append (msbOneHotCircuit n)
  let shiftCirc : Circuit signature (n + n) n :=
    balancedWordOr (n + n) n ((List.finRange n).map fun d =>
      (andBitWordCircuit n).comp
        ((sliceCircuit (n + n) (n + d.val) 1 (by omega)).append
          (fixedShiftLeftIn n (n - 1 - d.val))))
  (shiftCirc.append (sliceCircuit (n + n) n n (by omega))).comp mWithMsb

theorem eval_normalizeCircuit {n : ℕ} (m : BitString n) (hm : 0 < bsVal m) :
    let out := (normalizeCircuit n).eval interpretation m
    let d := Nat.log 2 (bsVal m)
    bsVal (BitString.fstBits out) = bsVal m * 2 ^ (n - 1 - d) ∧
    2 ^ (n - 1) ≤ bsVal (BitString.fstBits out) ∧
    (∀ i : Fin n, BitString.sndBits out i = decide (i.val = d)) := by
  dsimp only
  set d := Nat.log 2 (bsVal m)
  have hd_lt : d < n :=
    (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr (BitString.equivFin n m).isLt
  have hid : (Circuit.id signature n).eval interpretation m = m := by
    simp [Circuit.id, Circuit.eval_wiring]
  set isMsb := (msbOneHotCircuit n).eval interpretation m
  have hisMsb : ∀ i : Fin n, isMsb i = decide (i.val = d) := eval_msbOneHotCircuit m hm
  have hsnd : BitString.sndBits ((normalizeCircuit n).eval interpretation m) = isMsb := by
    funext i
    unfold normalizeCircuit
    dsimp only
    rw [Circuit.eval_comp, Circuit.eval_append, Circuit.eval_append, hid,
      BitString.sndBits_append, eval_sliceCircuit]
    exact fin_append_right_val m isMsb i.isLt
  have hfst_bits : BitString.fstBits ((normalizeCircuit n).eval interpretation m) =
      fun j : Fin n => if _ : n - 1 - d ≤ j.val then m ⟨j.val - (n - 1 - d), by omega⟩
        else false := by
    funext j
    unfold normalizeCircuit
    dsimp only
    rw [Circuit.eval_comp, Circuit.eval_append, Circuit.eval_append, hid,
      BitString.fstBits_append, eval_balancedWordOr]
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true]
    constructor
    · rintro ⟨C, hC, htrue⟩
      rw [List.mem_map] at hC
      rcases hC with ⟨k, _, rfl⟩
      rw [Circuit.eval_comp, Circuit.eval_append] at htrue
      have hflag : (sliceCircuit (n + n) (n + k.val) 1 (by omega)).eval interpretation
          (Fin.append m isMsb) = fun _ => isMsb k := by
        funext a; fin_cases a; rw [eval_sliceCircuit]
        simpa [Nat.add_zero] using fin_append_right_val m isMsb k.isLt
      rw [hflag, eval_fixedShiftLeftIn, eval_andBitWordCircuit, hisMsb k] at htrue
      by_cases hkd : k.val = d
      · simp only [hkd, decide_true, ↓reduceIte] at htrue
        exact htrue
      · simp [hkd] at htrue
    · intro htrue
      refine ⟨(andBitWordCircuit n).comp
        ((sliceCircuit (n + n) (n + d) 1 (by omega)).append
          (fixedShiftLeftIn n (n - 1 - d))), ?_, ?_⟩
      · rw [List.mem_map]
        exact ⟨⟨d, hd_lt⟩, List.mem_finRange _, rfl⟩
      · rw [Circuit.eval_comp, Circuit.eval_append]
        have hflag : (sliceCircuit (n + n) (n + d) 1 (by omega)).eval interpretation
            (Fin.append m isMsb) = fun _ => true := by
          funext a; fin_cases a; rw [eval_sliceCircuit]
          have h1 := fin_append_right_val m isMsb hd_lt
          simpa [Nat.add_zero, hisMsb ⟨d, hd_lt⟩] using h1
        rw [hflag, eval_fixedShiftLeftIn, eval_andBitWordCircuit]
        simpa using htrue
  have hval : bsVal (BitString.fstBits ((normalizeCircuit n).eval interpretation m)) =
      bsVal m * 2 ^ (n - 1 - d) := by
    rw [hfst_bits]
    set s := n - 1 - d
    have hm_lt : bsVal m < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by omega) (bsVal m)
    have hprod_lt : bsVal m * 2 ^ s < 2 ^ n := by
      calc bsVal m * 2 ^ s < 2 ^ (d + 1) * 2 ^ s := Nat.mul_lt_mul_of_pos_right hm_lt
            (Nat.two_pow_pos s)
        _ = 2 ^ (d + 1 + s) := (pow_add 2 (d + 1) s).symm
        _ = 2 ^ n := by congr 1; omega
    have hfull := bsVal_shiftLeft (n := n) (s := s) m
    have hslice := bsVal_slice (n := n + s) (lo := 0) (len := n) (by omega)
      (fun i : Fin (n + s) => if _ : s ≤ i.val then m ⟨i.val - s, by omega⟩ else false)
    rw [hfull, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hprod_lt] at hslice
    have hfun : (fun j : Fin n => if _ : n - 1 - d ≤ j.val then m ⟨j.val - (n - 1 - d), by omega⟩
        else false) = (fun i : Fin n => if _ : s ≤ (0 + i.val) then
          m ⟨(0 + i.val) - s, by omega⟩ else false) := by
      funext i; simp only [Nat.zero_add, s]
    rw [hfun]
    exact hslice
  refine ⟨hval, ?_, fun i => by rw [hsnd, hisMsb]⟩
  rw [hval]
  have hge : 2 ^ d ≤ bsVal m := Nat.pow_log_le_self 2 (by omega)
  calc 2 ^ (n - 1) = 2 ^ (d + (n - 1 - d)) := by congr 1; omega
    _ = 2 ^ d * 2 ^ (n - 1 - d) := pow_add 2 d (n - 1 - d)
    _ ≤ bsVal m * 2 ^ (n - 1 - d) := Nat.mul_le_mul_right _ hge

theorem size_normalizeCircuit_le (n : ℕ) :
    (normalizeCircuit n).size ≤ 3 * n ^ 2 + 4 * n + 2 := by
  unfold normalizeCircuit
  dsimp only
  rw [Circuit.size_comp, Circuit.size_append, Circuit.size_append, size_sliceCircuit]
  have hid : (Circuit.id signature n).size = 0 := Circuit.size_wiring id
  have hmsb := size_msbOneHotCircuit_le n
  set cs := (List.finRange n).map fun d =>
    (andBitWordCircuit n).comp
      ((sliceCircuit (n + n) (n + d.val) 1 (by omega)).append
        (fixedShiftLeftIn n (n - 1 - d.val)))
  have hbor := size_balancedWordOr_le cs
  have hlen : cs.length = n := by simp [cs]
  have hsum : (cs.map Circuit.size).sum = n * (n + 1) := by
    have hmap : cs.map Circuit.size = List.replicate n (n + 1) := by
      simp only [cs, List.map_map]
      have hf : (Circuit.size ∘ fun d : Fin n =>
          (andBitWordCircuit n).comp
            ((sliceCircuit (n + n) (n + d.val) 1 (by omega)).append
              (fixedShiftLeftIn n (n - 1 - d.val)))) = fun _ => n + 1 := by
        funext d
        simp [Circuit.size_comp, Circuit.size_append, size_andBitWordCircuit, size_sliceCircuit,
          size_fixedShiftLeftIn, Nat.add_comm]
      rw [hf, List.map_const', List.length_finRange]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  rw [hlen, hsum] at hbor
  have : n * (n + 1) + n * n = 2 * n ^ 2 + n := by ring
  have : n * (n + 3) = n ^ 2 + 3 * n := by ring
  omega

theorem depth_normalizeCircuit_le (n : ℕ) :
    (normalizeCircuit n).depth ≤ 6 + 2 * Nat.clog 2 n := by
  unfold normalizeCircuit
  dsimp only
  set cs := (List.finRange n).map fun d =>
    (andBitWordCircuit n).comp
      ((sliceCircuit (n + n) (n + d.val) 1 (by omega)).append
        (fixedShiftLeftIn n (n - 1 - d.val)))
  have hD : ∀ C ∈ cs, C.depth ≤ 2 := by
    intro C hC
    rw [List.mem_map] at hC
    rcases hC with ⟨d, _, rfl⟩
    refine (depth_comp_le_add (depth_andBitWordCircuit_le n)
      (depth_append_le_max (depth_sliceCircuit (by omega)).le
        (depth_fixedShiftLeftIn_le n (n - 1 - d.val)))).trans (by omega)
  have hbor := depth_balancedWordOr_le cs hD
  have hlen : cs.length = n := by simp [cs]
  rw [hlen] at hbor
  refine (depth_comp_le_add
    (depth_append_le_max hbor (depth_sliceCircuit (by omega)).le)
    (depth_append_le_max (Circuit.depth_wiring id).le (depth_msbOneHotCircuit_le n))).trans
    (by omega)

/-- Helper circuit taking `Fin.append x isMsb : BitString (W + n)` and shifting `x` right by `d`. -/
private def fixedShiftRightIn (W n d : ℕ) : Circuit signature (W + n) W :=
  (Circuit.wiring signature fun i : Fin W =>
      if hi : i.val + d < W then Fin.castAdd 1 (Fin.castAdd n ⟨i.val + d, hi⟩)
      else Fin.natAdd (W + n) (0 : Fin 1)).comp
    ((Circuit.id signature (W + n)).append (Circuit.oneGate (.const false) Fin.elim0))

private lemma eval_fixedShiftRightIn (W n d : ℕ) (x : BitString W) (isMsb : BitString n) :
    (fixedShiftRightIn W n d).eval interpretation (Fin.append x isMsb) =
      fun i : Fin W => if hi : i.val + d < W then x ⟨i.val + d, hi⟩ else false := by
  funext i
  simp only [fixedShiftRightIn, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append,
    Circuit.id, Function.comp_apply]
  by_cases hi : i.val + d < W
  · simp only [hi, ↓reduceDIte, Fin.append_left]
    rw [Function.comp_apply, id_eq, Fin.append_left]
  · simp only [hi, ↓reduceDIte, Fin.append_right, Circuit.eval_oneGate, interpretation_const]

private lemma size_fixedShiftRightIn (W n d : ℕ) : (fixedShiftRightIn W n d).size = 1 := by
  simp [fixedShiftRightIn]

private lemma depth_fixedShiftRightIn_le (W n d : ℕ) : (fixedShiftRightIn W n d).depth ≤ 1 := by
  circuit_bound [fixedShiftRightIn]

/-- Right-shift circuit controlled by a one-hot `isMsb : BitString n`: given `Fin.append x isMsb`
with `isMsb j = decide (j.val = d₀.val)`, outputs `bsVal x / 2 ^ d₀.val`. -/
def shiftRightByMsbCircuit (W n : ℕ) : Circuit signature (W + n) W :=
  balancedWordOr (W + n) W ((List.finRange n).map fun d =>
    (andBitWordCircuit W).comp
      ((sliceCircuit (W + n) (W + d.val) 1 (by omega)).append (fixedShiftRightIn W n d.val)))

theorem bsVal_eval_shiftRightByMsbCircuit {W n : ℕ} (x : BitString W) (isMsb : BitString n)
    (d₀ : Fin n) (his : ∀ j : Fin n, isMsb j = decide (j.val = d₀.val)) :
    bsVal ((shiftRightByMsbCircuit W n).eval interpretation (Fin.append x isMsb)) =
      bsVal x / 2 ^ d₀.val := by
  have hbits : (shiftRightByMsbCircuit W n).eval interpretation (Fin.append x isMsb) =
      natToBits W (bsVal x / 2 ^ d₀.val) := by
    funext i
    unfold shiftRightByMsbCircuit
    rw [eval_balancedWordOr]
    have htest : natToBits W (bsVal x / 2 ^ d₀.val) i =
        if hi : i.val + d₀.val < W then x ⟨i.val + d₀.val, hi⟩ else false := by
      rw [natToBits_apply, Nat.testBit_div_two_pow]
      by_cases hi : i.val + d₀.val < W
      · simp only [hi, ↓reduceDIte]
        exact testBit_bsVal x ⟨i.val + d₀.val, hi⟩
      · simp only [hi, ↓reduceDIte]
        have hlt : bsVal x < 2 ^ (i.val + d₀.val) :=
          (BitString.equivFin W x).isLt.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]
        rfl
    rw [htest]
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true]
    constructor
    · rintro ⟨C, hC, htrue⟩
      rw [List.mem_map] at hC
      rcases hC with ⟨k, _, rfl⟩
      rw [Circuit.eval_comp, Circuit.eval_append] at htrue
      have hflag : (sliceCircuit (W + n) (W + k.val) 1 (by omega)).eval interpretation
          (Fin.append x isMsb) = fun _ => isMsb k := by
        funext a; fin_cases a; rw [eval_sliceCircuit]
        simpa [Nat.add_zero] using fin_append_right_val x isMsb k.isLt
      rw [hflag, eval_fixedShiftRightIn, eval_andBitWordCircuit, his k] at htrue
      by_cases hk : k.val = d₀.val
      · simp only [hk, decide_true, ↓reduceIte] at htrue
        exact htrue
      · simp [hk] at htrue
    · intro htrue
      refine ⟨(andBitWordCircuit W).comp
        ((sliceCircuit (W + n) (W + d₀.val) 1 (by omega)).append
          (fixedShiftRightIn W n d₀.val)), ?_, ?_⟩
      · rw [List.mem_map]
        exact ⟨d₀, List.mem_finRange _, rfl⟩
      · rw [Circuit.eval_comp, Circuit.eval_append]
        have hflag : (sliceCircuit (W + n) (W + d₀.val) 1 (by omega)).eval interpretation
            (Fin.append x isMsb) = fun _ => true := by
          funext a; fin_cases a; rw [eval_sliceCircuit]
          simpa [Nat.add_zero, his d₀] using fin_append_right_val x isMsb d₀.isLt
        rw [hflag, eval_fixedShiftRightIn, eval_andBitWordCircuit]
        simpa using htrue
  rw [hbits, bsVal_natToBits]
  exact Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt (BitString.equivFin W x).isLt)

theorem size_shiftRightByMsbCircuit_le (W n : ℕ) :
    (shiftRightByMsbCircuit W n).size ≤ 2 + n * (2 * W + 1) := by
  unfold shiftRightByMsbCircuit
  set cs := (List.finRange n).map fun d =>
    (andBitWordCircuit W).comp
      ((sliceCircuit (W + n) (W + d.val) 1 (by omega)).append (fixedShiftRightIn W n d.val))
  have hbor := size_balancedWordOr_le cs
  have hlen : cs.length = n := by simp [cs]
  have hsum : (cs.map Circuit.size).sum = n * (W + 1) := by
    have hmap : cs.map Circuit.size = List.replicate n (W + 1) := by
      simp only [cs, List.map_map]
      have hf : (Circuit.size ∘ fun d : Fin n =>
          (andBitWordCircuit W).comp
            ((sliceCircuit (W + n) (W + d.val) 1 (by omega)).append
              (fixedShiftRightIn W n d.val))) = fun _ => W + 1 := by
        funext d
        simp [Circuit.size_comp, Circuit.size_append, size_andBitWordCircuit, size_sliceCircuit,
          size_fixedShiftRightIn, Nat.add_comm]
      rw [hf, List.map_const', List.length_finRange]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  rw [hlen, hsum] at hbor
  have : n * (W + 1) + n * W = n * (2 * W + 1) := by ring
  omega

theorem depth_shiftRightByMsbCircuit_le (W n : ℕ) :
    (shiftRightByMsbCircuit W n).depth ≤ 2 + Nat.clog 2 n := by
  unfold shiftRightByMsbCircuit
  set cs := (List.finRange n).map fun d =>
    (andBitWordCircuit W).comp
      ((sliceCircuit (W + n) (W + d.val) 1 (by omega)).append (fixedShiftRightIn W n d.val))
  have hD : ∀ C ∈ cs, C.depth ≤ 2 := by
    intro C hC
    rw [List.mem_map] at hC
    rcases hC with ⟨d, _, rfl⟩
    refine (depth_comp_le_add (depth_andBitWordCircuit_le W)
      (depth_append_le_max (depth_sliceCircuit (by omega)).le
        (depth_fixedShiftRightIn_le W n d.val))).trans (by omega)
  have hbor := depth_balancedWordOr_le cs hD
  have hlen : cs.length = n := by simp [cs]
  rw [hlen] at hbor
  omega

end Papers.arxiv_2205_05594
