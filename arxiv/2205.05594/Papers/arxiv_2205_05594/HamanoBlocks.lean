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
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Papers.arxiv_2205_05594.BarrettCircuit
public import Papers.arxiv_2205_05594.BeameCRT
public import Papers.arxiv_2205_05594.CRTReconCircuit
public import Papers.arxiv_2205_05594.CircuitArithmetic
public import Papers.arxiv_2205_05594.CircuitCombinators
import CslibFrontier.Computability.Circuit.Boolean.Comparison
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.WordConstant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Delay Encryption by Cubing: Hamano Parallel Blocks, Rounds, and Product Tree

Building-block circuits supporting Theorem `\label{th:circpow}` (Hamano et al. modular
exponentiation, Section 4.5) of Ivo Maffei and A. W. Roscoe, *Delay Encryption by Cubing*
(`arXiv:2205.05594`, `main.tex`, lines 803–828):
* reciprocal slicing (`bsVal_slice_recip`) and `1 mod m` circuit (`idValCircuit`),
* parallel Okabe–Barrett block (`hamanoBlockCircuit`),
* sequential `R`-round table builder (`hamanoRoundsCircuit`),
* balanced binary-tree modular product (`modMulTreeCircuit`).
-/

public section

namespace Papers.arxiv_2205_05594

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Part 1: Reciprocal Slicing and Identity-Mod-`m` Helper -/

/-- Slicing `⌊2^(Lmax + 1) / m⌋` (in `Lmax + 2` bits) at bit offset `Lmax - L` of length `L + 2`
yields exact `⌊2^(L + 1) / m⌋` whenever `L ≤ Lmax` and `0 < m`. -/
theorem bsVal_slice_recip {L Lmax m : ℕ} (hL : L ≤ Lmax)
    (qMax : BitString (Lmax + 2)) (hq : bsVal qMax = 2 ^ (Lmax + 1) / m) :
    bsVal ((sliceCircuit (Lmax + 2) (Lmax - L) (L + 2) (by omega)).eval interpretation qMax) =
      2 ^ (L + 1) / m := by
  rw [bsVal_eval_sliceCircuit, hq, Nat.div_div_eq_div_mul]
  have hpow : 2 ^ (Lmax + 1) = 2 ^ (L + 1) * 2 ^ (Lmax - L) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos (Lmax - L))]
  have hlt : 2 ^ (L + 1) / m < 2 ^ (L + 2) := by
    calc 2 ^ (L + 1) / m ≤ 2 ^ (L + 1) := Nat.div_le_self _ _
      _ < 2 ^ (L + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
  exact Nat.mod_eq_of_lt hlt

/-- Circuit computing `1 % bsVal m` in `n` bits (i.e. `1` when `2 ≤ bsVal m` and `0` when
`bsVal m = 1`) for `2 ≤ n`. -/
def idValCircuit (n : ℕ) : Circuit signature n n :=
  let cmp := (subCmpCircuit n).comp
    ((Circuit.id signature n).append (wordConstCircuit n (natToBits n 2)))
  let flag := (sliceCircuit (n + 1) n 1 (by omega)).comp cmp
  (muxCircuit n).comp
    (flag.append
      ((wordConstCircuit n (natToBits n 1)).append (wordConstCircuit n (natToBits n 0))))

theorem bsVal_eval_idValCircuit {n : ℕ} (hn : 2 ≤ n) (m : BitString n) (hm : 0 < bsVal m) :
    bsVal ((idValCircuit n).eval interpretation m) = 1 % bsVal m := by
  unfold idValCircuit
  dsimp only
  rw [Circuit.eval_comp, Circuit.eval_append, Circuit.eval_append, Circuit.eval_comp,
    Circuit.eval_comp, Circuit.eval_append, eval_wordConstCircuit, eval_wordConstCircuit,
    eval_wordConstCircuit]
  have hid : (Circuit.id signature n).eval interpretation m = m := by
    simp [Circuit.id, Circuit.eval_wiring]
  rw [hid]
  have h2lt : 2 < 2 ^ n := lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2)
    (Nat.pow_le_pow_right (by omega) hn)
  have h1lt : 1 < 2 ^ n := by omega
  have h0lt : 0 < 2 ^ n := by omega
  have hflag : (sliceCircuit (n + 1) n 1 (by omega)).eval interpretation
      ((subCmpCircuit n).eval interpretation (Fin.append m (natToBits n 2))) =
      fun _ => decide (2 ≤ bsVal m) := by
    funext i; fin_cases i
    rw [eval_sliceCircuit]
    dsimp only
    have hidx : (⟨n + 0, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp [Fin.last])
    rw [hidx, msb_eval_subCmpCircuit, bsVal_natToBits_of_lt h2lt]
  rw [hflag, eval_muxCircuit]
  by_cases h2 : 2 ≤ bsVal m
  · simp only [h2, decide_true, ↓reduceIte, bsVal_natToBits_of_lt h1lt]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · have hm1 : bsVal m = 1 := by omega
    simp [hm1, bsVal_natToBits_of_lt h0lt]

theorem size_idValCircuit_le (n : ℕ) :
    (idValCircuit n).size ≤ 20 * (n + 1) ^ 2 + 4 * n + 8 := by
  unfold idValCircuit
  dsimp only
  simp only [Circuit.size_comp, Circuit.size_append, size_sliceCircuit, size_wordConstCircuit,
    size_muxCircuit]
  have hid : (Circuit.id signature n).size = 0 := Circuit.size_wiring id
  have hsub := size_subCmpCircuit_le n
  omega

theorem depth_idValCircuit_le (n : ℕ) :
    (idValCircuit n).depth ≤ 12 + 2 * Nat.clog 2 (n + 1) := by
  unfold idValCircuit
  dsimp only
  have hid : (Circuit.id signature n).depth ≤ 0 := (Circuit.depth_wiring id).le
  have hds : (sliceCircuit (n + 1) n 1 (by omega)).depth ≤ 0 := (depth_sliceCircuit _).le
  refine (depth_comp_le_add (depth_muxCircuit_le n)
    (depth_append_le_max
      (depth_comp_le_add hds
        (depth_comp_le_add (depth_subCmpCircuit_le n)
          (depth_append_le_max hid (depth_wordConstCircuit_le n _))))
      (depth_append_le_max (depth_wordConstCircuit_le n _)
        (depth_wordConstCircuit_le n _)))).trans (by omega)

/-! ### Part 2: Parallel Hamano–Okabe–Barrett Block Circuit -/

/-- One parallel Hamano block: given `(cur, m, qMax)` where `qMax = ⌊2^(n*2^k + 1) / m⌋`,
computes `k + 1` packed `n`-bit words `ws j = cur^(2^j) mod m` for `0 ≤ j ≤ k` in parallel.
Word `j = 0` is `cur` itself (`0` gates); words `1 ≤ j ≤ k` run `okabePowCircuit n (2^j)` followed
by `barrettReduceCircuit (n * 2^j) n` using a zero-gate slice of `qMax`. -/
def hamanoBlockCircuit (n k : ℕ) :
    Circuit signature (n + n + (n * 2 ^ k + 2)) ((k + 1) * n) :=
  let Lmax := n * 2 ^ k
  let W := n + n + (Lmax + 2)
  let curWire := sliceCircuit W 0 n (by omega)
  let mWire := sliceCircuit W n n (by omega)
  let qMaxWire := sliceCircuit W (n + n) (Lmax + 2) (by omega)
  concatCircuits (k + 1) fun j : Fin (k + 1) =>
    if hj : j.val = 0 then
      curWire
    else
      let L := n * 2 ^ j.val
      have hL : L ≤ Lmax :=
        Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp j.isLt))
      let qSlice := (sliceCircuit (Lmax + 2) (Lmax - L) (L + 2) (by omega)).comp qMaxWire
      (barrettReduceCircuit L n).comp
        ((((okabePowCircuit n (2 ^ j.val)).comp curWire).append mWire).append qSlice)

theorem eval_hamanoBlockCircuit {n k : ℕ} (cur m : BitString n)
    (qMax : BitString (n * 2 ^ k + 2)) (hm : 0 < bsVal m) (hcur : bsVal cur < bsVal m)
    (hq : bsVal qMax = 2 ^ (n * 2 ^ k + 1) / bsVal m) :
    ∃ ws : Fin (k + 1) → BitString n,
      (hamanoBlockCircuit n k).eval interpretation (Fin.append (Fin.append cur m) qMax) =
        packWords ws ∧
      ∀ j : Fin (k + 1), bsVal (ws j) = bsVal cur ^ (2 ^ j.val) % bsVal m := by
  have hcurW : (sliceCircuit (n + n + (n * 2 ^ k + 2)) 0 n (by omega)).eval interpretation
      (Fin.append (Fin.append cur m) qMax) = cur := by
    funext i; rw [eval_sliceCircuit]; dsimp only
    simp only [Nat.zero_add]
    exact (fin_append_left_val _ _ (by omega : i.val < n + n)).trans
      (fin_append_left_val _ _ i.isLt)
  have hmW : (sliceCircuit (n + n + (n * 2 ^ k + 2)) n n (by omega)).eval interpretation
      (Fin.append (Fin.append cur m) qMax) = m := by
    funext i; rw [eval_sliceCircuit]
    change Fin.append (Fin.append cur m) qMax ⟨n + i.val, by omega⟩ = m i
    rw [fin_append_left_val _ _ (by omega : n + i.val < n + n), fin_append_right_val _ _ i.isLt]
  have hqW : (sliceCircuit (n + n + (n * 2 ^ k + 2)) (n + n) (n * 2 ^ k + 2) (by omega)).eval
      interpretation (Fin.append (Fin.append cur m) qMax) = qMax := by
    funext i; rw [eval_sliceCircuit]
    change Fin.append (Fin.append cur m) qMax ⟨(n + n) + i.val, by omega⟩ = qMax i
    exact fin_append_right_val _ _ i.isLt
  unfold hamanoBlockCircuit
  dsimp only
  rw [eval_concatCircuits]
  refine ⟨_, rfl, fun j => ?_⟩
  by_cases hj : j.val = 0
  · simp only [hj, ↓reduceDIte, pow_zero, pow_one]
    rw [hcurW]
    exact (Nat.mod_eq_of_lt hcur).symm
  · simp only [hj, ↓reduceDIte, Circuit.eval_comp, Circuit.eval_append, hcurW, hmW, hqW]
    have hL : n * 2 ^ j.val ≤ n * 2 ^ k :=
      Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp j.isLt))
    have hqs := bsVal_slice_recip hL qMax hq
    rw [bsVal_eval_barrettReduceCircuit _ m _ hm hqs,
      bsVal_eval_okabePowCircuit Nat.one_le_two_pow cur]

private lemma sum_four_pow_le (k : ℕ) : (∑ j : Fin (k + 1), 4 ^ j.val) ≤ 2 * 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast : (Fin.last (k + 1) : Fin (k + 2)).val = k + 1 := rfl
    have hcast : ∀ j : Fin (k + 1), (j.castSucc : Fin (k + 2)).val = j.val := fun _ => rfl
    simp only [hlast, hcast, pow_succ']
    omega

theorem size_hamanoBlockCircuit_le {n k : ℕ} (hn : 16 ≤ n) :
    (hamanoBlockCircuit n k).size ≤ 140000000000000 * n ^ 2 * 4 ^ k := by
  unfold hamanoBlockCircuit
  dsimp only
  rw [size_concatCircuits]
  have hterm : ∀ j : Fin (k + 1),
      (if hj : j.val = 0 then sliceCircuit (n + n + (n * 2 ^ k + 2)) 0 n (by omega)
       else
         let L := n * 2 ^ j.val
         have hL : L ≤ n * 2 ^ k :=
           Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp j.isLt))
         (barrettReduceCircuit L n).comp
           ((((okabePowCircuit n (2 ^ j.val)).comp
               (sliceCircuit (n + n + (n * 2 ^ k + 2)) 0 n (by omega))).append
             (sliceCircuit (n + n + (n * 2 ^ k + 2)) n n (by omega))).append
             ((sliceCircuit (n * 2 ^ k + 2) (n * 2 ^ k - L) (L + 2) (by omega)).comp
               (sliceCircuit (n + n + (n * 2 ^ k + 2)) (n + n) (n * 2 ^ k + 2) (by omega))))).size ≤
      70000000000000 * n ^ 2 * 4 ^ j.val := by
    intro j
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceDIte, size_sliceCircuit]
      exact Nat.zero_le _
    · simp only [hj, ↓reduceDIte, Circuit.size_comp, Circuit.size_append, size_sliceCircuit]
      set L := n * 2 ^ j.val
      have h2j : 2 ≤ 2 ^ j.val := by
        have : 1 ≤ j.val := by omega
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ j.val := Nat.pow_le_pow_right (by omega) this
      have hL32 : 32 ≤ L := by
        calc 32 = 16 * 2 := by norm_num
          _ ≤ n * 2 ^ j.val := Nat.mul_le_mul hn h2j
      have hnL : n ≤ L := Nat.le_mul_of_pos_right n (Nat.two_pow_pos _)
      have hok : (okabePowCircuit n (2 ^ j.val)).size ≤ 150000 * (primeCutoff L) ^ 2 :=
        size_okabePowCircuit_le (n := n) (E := 2 ^ j.val) Nat.one_le_two_pow
      have hbar := size_barrettReduceCircuit_le L n
      have hB_le : primeCutoff L ≤ 20000 * L := by
        rw [primeCutoff_eq]; omega
      have hB_sq : (primeCutoff L) ^ 2 ≤ 400000000 * L ^ 2 := by
        calc (primeCutoff L) ^ 2 ≤ (20000 * L) ^ 2 := Nat.pow_le_pow_left hB_le 2
          _ = 400000000 * L ^ 2 := by ring
      have hL3 : (L + 3) ^ 2 ≤ 4 * L ^ 2 := by
        calc (L + 3) ^ 2 ≤ (2 * L) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ = 4 * L ^ 2 := by ring
      have hn2 : (n + 2) ^ 2 ≤ 4 * L ^ 2 := by
        calc (n + 2) ^ 2 ≤ (2 * L) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ = 4 * L ^ 2 := by ring
      have hLsq : L ^ 2 = n ^ 2 * 4 ^ j.val := by
        change (n * 2 ^ j.val) ^ 2 = n ^ 2 * 4 ^ j.val
        rw [mul_pow, ← pow_mul, mul_comm j.val 2, pow_mul]
        norm_num
      calc 0 + (okabePowCircuit n (2 ^ j.val)).size + 0 + (0 + 0) +
            (barrettReduceCircuit L n).size
          ≤ 150000 * (400000000 * L ^ 2) + (260 * (4 * L ^ 2) + 115 * (4 * L ^ 2)) := by omega
        _ ≤ 70000000000000 * L ^ 2 := by omega
        _ = 70000000000000 * n ^ 2 * 4 ^ j.val := by rw [hLsq]; ring
  calc _ ≤ ∑ j : Fin (k + 1), (70000000000000 * n ^ 2 * 4 ^ j.val) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = 70000000000000 * n ^ 2 * ∑ j : Fin (k + 1), 4 ^ j.val := by rw [Finset.mul_sum]
    _ ≤ 70000000000000 * n ^ 2 * (2 * 4 ^ k) :=
        Nat.mul_le_mul_left _ (sum_four_pow_le k)
    _ = 140000000000000 * n ^ 2 * 4 ^ k := by ring

theorem depth_hamanoBlockCircuit_le (n k : ℕ) :
    (hamanoBlockCircuit n k).depth ≤
      162 + 116 * Nat.clog 2 (26 * primeCutoff (n * 2 ^ k) + 4) := by
  unfold hamanoBlockCircuit
  dsimp only
  set Lmax := n * 2 ^ k
  set C := Nat.clog 2 (26 * primeCutoff Lmax + 4)
  refine depth_concatCircuits_le (k + 1) _ fun j => ?_
  by_cases hj : j.val = 0
  · simp only [hj, ↓reduceDIte, depth_sliceCircuit]
    exact Nat.zero_le _
  · simp only [hj, ↓reduceDIte]
    set L := n * 2 ^ j.val
    have hL : L ≤ Lmax :=
      Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp j.isLt))
    have hnL : n ≤ Lmax := Nat.le_mul_of_pos_right n (Nat.two_pow_pos _)
    have hpcL : primeCutoff L ≤ primeCutoff Lmax := by
      rw [primeCutoff_eq, primeCutoff_eq]; omega
    have hC1 : Nat.clog 2 (26 * primeCutoff L + 4) ≤ C := Nat.clog_mono_right 2 (by omega)
    have hC2 : Nat.clog 2 (2 * L + 5) ≤ C :=
      Nat.clog_mono_right 2 (by rw [primeCutoff_eq]; omega)
    have hC3 : Nat.clog 2 (n + 2) ≤ C :=
      Nat.clog_mono_right 2 (by rw [primeCutoff_eq]; omega)
    have hds {a lo len : ℕ} {h : lo + len ≤ a} : (sliceCircuit a lo len h).depth ≤ 0 :=
      (depth_sliceCircuit h).le
    have hok : (okabePowCircuit n (2 ^ j.val)).depth ≤
        120 + 84 * Nat.clog 2 (26 * primeCutoff L + 4) :=
      depth_okabePowCircuit_le (n := n) (E := 2 ^ j.val) Nat.one_le_two_pow
    have hbar := depth_barrettReduceCircuit_le L n
    refine (depth_comp_le_add hbar
      (depth_append_le_max
        (depth_append_le_max (depth_comp_le_add hok hds) hds)
        (depth_comp_le_add hds hds))).trans (by omega)

/-! ### Part 3: Sequential `R`-Round Table Construction -/

/-- `R` sequential rounds of `hamanoBlockCircuit n k`: takes `(x0, m, qMax)` of width
`W = n + n + (n * 2^k + 2)` and outputs `(state_R, table_R)` of width `W + (k * n) * R`, where
`table_R` holds `R * k` `n`-bit words `x^(2^t) mod m` for `0 ≤ t < R * k`. -/
def hamanoRoundsCircuit (n k : ℕ) :
    (R : ℕ) → Circuit signature (n + n + (n * 2 ^ k + 2))
      ((n + n + (n * 2 ^ k + 2)) + (k * n) * R)
  | 0 => Circuit.id signature (n + n + (n * 2 ^ k + 2))
  | R + 1 =>
    let W := n + n + (n * 2 ^ k + 2)
    let prevW := W + (k * n) * R
    let M := prevW + (k + 1) * n
    have hkn : (k + 1) * n = k * n + n := by ring
    let step := (Circuit.id signature prevW).append
      ((hamanoBlockCircuit n k).comp (sliceCircuit prevW 0 W (by omega)))
    let newCur := sliceCircuit M (prevW + k * n) n (by omega)
    let mSlice := sliceCircuit M n n (by omega)
    let qSlice := sliceCircuit M (n + n) (n * 2 ^ k + 2) (by omega)
    let oldTbl := sliceCircuit M W ((k * n) * R) (by omega)
    let newBlk := sliceCircuit M prevW (k * n) (by omega)
    let repack : Circuit signature M (W + (k * n) * (R + 1)) :=
      ((newCur.append mSlice).append qSlice).append (oldTbl.append newBlk)
    (repack.comp step).comp (hamanoRoundsCircuit n k R)

theorem eval_hamanoRoundsCircuit {n k : ℕ} (R : ℕ) (x x0 m : BitString n)
    (qMax : BitString (n * 2 ^ k + 2)) (hm : 0 < bsVal m)
    (hx0 : bsVal x0 = bsVal x % bsVal m)
    (hq : bsVal qMax = 2 ^ (n * 2 ^ k + 1) / bsVal m) :
    ∃ (cur : BitString n) (tbl : BitString ((k * n) * R)),
      (hamanoRoundsCircuit n k R).eval interpretation (Fin.append (Fin.append x0 m) qMax) =
        Fin.append (Fin.append (Fin.append cur m) qMax) tbl ∧
      bsVal cur = bsVal x ^ (2 ^ (R * k)) % bsVal m ∧
      ∀ t : ℕ, (ht : t < R * k) →
        bsVal (fun i : Fin n => tbl ⟨t * n + i.val, by
          have h1 : (t + 1) * n ≤ R * k * n := Nat.mul_le_mul_right n ht
          have h2 : R * k * n = (k * n) * R := by ring
          have h3 : (t + 1) * n = t * n + n := by ring
          omega⟩) = bsVal x ^ (2 ^ t) % bsVal m := by
  induction R with
  | zero =>
    refine ⟨x0, Fin.elim0, ?_, by simpa using hx0, fun t ht => by omega⟩
    funext j
    have hj : j.val < n + n + (n * 2 ^ k + 2) := j.isLt
    simp only [hamanoRoundsCircuit, Circuit.id, Circuit.eval_wiring]
    exact (fin_append_left_val _ _ hj).symm
  | succ R ih =>
    rcases ih with ⟨curR, tblR, hprev, hcurR, htblR⟩
    set W := n + n + (n * 2 ^ k + 2)
    set prevW := W + (k * n) * R
    set M := prevW + (k + 1) * n
    have hkn : (k + 1) * n = k * n + n := by ring
    have hcurR_lt : bsVal curR < bsVal m := by rw [hcurR]; exact Nat.mod_lt _ hm
    obtain ⟨ws, hblk, hws⟩ := eval_hamanoBlockCircuit curR m qMax hm hcurR_lt hq
    set stateR : BitString W := Fin.append (Fin.append curR m) qMax
    set prevOut : BitString prevW := Fin.append stateR tblR
    set mid : BitString M := Fin.append prevOut (packWords ws)
    have hslice_state : (sliceCircuit prevW 0 W (by omega)).eval interpretation prevOut =
        stateR := by
      funext i; rw [eval_sliceCircuit]; dsimp only
      simpa [Nat.zero_add] using fin_append_left_val stateR tblR i.isLt
    have hstep : ((Circuit.id signature prevW).append
        ((hamanoBlockCircuit n k).comp (sliceCircuit prevW 0 W (by omega)))).eval
        interpretation prevOut = mid := by
      rw [Circuit.eval_append, Circuit.eval_comp, hslice_state, hblk]
      have hid : (Circuit.id signature prevW).eval interpretation prevOut = prevOut := by
        simp [Circuit.id, Circuit.eval_wiring]
      rw [hid]
    have hnewCur : (sliceCircuit M (prevW + k * n) n (by omega)).eval interpretation mid =
        ws (Fin.last k) := by
      funext i
      have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
      rw [eval_sliceCircuit]
      change Fin.append prevOut (packWords ws) ⟨prevW + k * n + i.val, by omega⟩ = _
      have hsub : prevW + k * n + i.val = prevW + (k * n + i.val) := by omega
      rw [show (⟨prevW + k * n + i.val, by omega⟩ : Fin M) =
        ⟨prevW + (k * n + i.val), by omega⟩ from Fin.ext hsub]
      rw [fin_append_right_val prevOut (packWords ws) (by omega), packWords_apply ws _ hn0]
      have hdiv : (k * n + i.val) / n = k := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
      have hmod : (k * n + i.val) % n = i.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
      have hidx : (⟨(k * n + i.val) / n,
          (Nat.div_lt_iff_lt_mul hn0).mpr (by omega)⟩ : Fin (k + 1)) =
          Fin.last k := Fin.ext hdiv
      have hbit : (⟨(k * n + i.val) % n, Nat.mod_lt _ hn0⟩ : Fin n) = i := Fin.ext hmod
      rw [hidx, hbit]
    have hmSlice : (sliceCircuit M n n (by omega)).eval interpretation mid = m := by
      funext i; rw [eval_sliceCircuit]
      change Fin.append prevOut (packWords ws) ⟨n + i.val, by omega⟩ = m i
      rw [fin_append_left_val _ _ (by omega : n + i.val < prevW)]
      simp only [prevOut, stateR]
      rw [fin_append_left_val _ _ (by omega : n + i.val < W),
        fin_append_left_val _ _ (by omega : n + i.val < n + n),
        fin_append_right_val _ _ i.isLt]
    have hqSlice : (sliceCircuit M (n + n) (n * 2 ^ k + 2) (by omega)).eval interpretation mid =
        qMax := by
      funext i; rw [eval_sliceCircuit]
      change Fin.append prevOut (packWords ws) ⟨(n + n) + i.val, by omega⟩ = qMax i
      rw [fin_append_left_val _ _ (by omega : (n + n) + i.val < prevW)]
      simp only [prevOut, stateR]
      rw [fin_append_left_val _ _ (by omega : (n + n) + i.val < W),
        fin_append_right_val _ _ i.isLt]
    have holdTbl : (sliceCircuit M W ((k * n) * R) (by omega)).eval interpretation mid = tblR := by
      funext i; rw [eval_sliceCircuit]
      change Fin.append prevOut (packWords ws) ⟨W + i.val, by omega⟩ = tblR i
      rw [fin_append_left_val _ _ (by omega : W + i.val < prevW)]
      simp only [prevOut]
      rw [fin_append_right_val _ _ i.isLt]
    set newBlk : BitString (k * n) :=
      (sliceCircuit M prevW (k * n) (by omega)).eval interpretation mid
    have hnewBlk_val : ∀ (j : Fin k) (i : Fin n),
        newBlk ⟨j.val * n + i.val, by
          have h1 : (j.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n j.isLt
          have h2 : (j.val + 1) * n = j.val * n + n := by ring
          omega⟩ = ws j.castSucc i := by
      intro j i
      have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
      have hjlt : j.val * n + i.val < k * n := by
        have h1 : (j.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n j.isLt
        have h2 : (j.val + 1) * n = j.val * n + n := by ring
        omega
      simp only [newBlk, eval_sliceCircuit]
      change Fin.append prevOut (packWords ws) ⟨prevW + (j.val * n + i.val), by omega⟩ = _
      rw [fin_append_right_val prevOut (packWords ws) (by omega), packWords_apply ws _ hn0]
      have hdiv : (j.val * n + i.val) / n = j.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
      have hmod : (j.val * n + i.val) % n = i.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
      have hidx : (⟨(j.val * n + i.val) / n,
          (Nat.div_lt_iff_lt_mul hn0).mpr (by omega)⟩ : Fin (k + 1)) = j.castSucc := Fin.ext hdiv
      have hbit : (⟨(j.val * n + i.val) % n, Nat.mod_lt _ hn0⟩ : Fin n) = i := Fin.ext hmod
      rw [hidx, hbit]
    refine ⟨ws (Fin.last k), Fin.append tblR newBlk, ?_, ?_, ?_⟩
    · simp only [hamanoRoundsCircuit, Circuit.eval_comp, hprev]
      dsimp only [W, prevW, M] at hstep hnewCur hmSlice hqSlice holdTbl newBlk ⊢
      rw [hstep]
      simp only [Circuit.eval_append, hnewCur, hmSlice, hqSlice, holdTbl, newBlk]
      rfl
    · rw [hws (Fin.last k)]
      change bsVal curR ^ (2 ^ k) % bsVal m = _
      rw [hcurR, ← Nat.pow_mod, ← pow_mul, ← pow_add]
      congr 2; ring
    · intro t ht
      have hknR : (k * n) * (R + 1) = (k * n) * R + k * n := by ring
      by_cases htR : t < R * k
      · have hfun : (fun i : Fin n => (Fin.append tblR newBlk) ⟨t * n + i.val, by
            have h1 : (t + 1) * n ≤ (R + 1) * k * n := Nat.mul_le_mul_right n ht
            have h2 : (R + 1) * k * n = (k * n) * (R + 1) := by ring
            have h3 : (t + 1) * n = t * n + n := by ring
            omega⟩) =
            (fun i : Fin n => tblR ⟨t * n + i.val, by
              have h1 : (t + 1) * n ≤ R * k * n := Nat.mul_le_mul_right n htR
              have h2 : R * k * n = (k * n) * R := by ring
              have h3 : (t + 1) * n = t * n + n := by ring
              omega⟩) := by
          funext i
          exact fin_append_left_val tblR newBlk (by
            have h1 : (t + 1) * n ≤ R * k * n := Nat.mul_le_mul_right n htR
            have h2 : R * k * n = (k * n) * R := by ring
            have h3 : (t + 1) * n = t * n + n := by ring
            omega)
        rw [hfun]
        exact htblR t htR
      · have hRk : (R + 1) * k = R * k + k := by ring
        set j : Fin k := ⟨t - R * k, by omega⟩
        have hfun : (fun i : Fin n => (Fin.append tblR newBlk) ⟨t * n + i.val, by
            have h1 : (t + 1) * n ≤ (R + 1) * k * n := Nat.mul_le_mul_right n ht
            have h2 : (R + 1) * k * n = (k * n) * (R + 1) := by ring
            have h3 : (t + 1) * n = t * n + n := by ring
            omega⟩) = ws j.castSucc := by
          funext i
          have hpos : t * n + i.val = (k * n) * R + (j.val * n + i.val) := by
            have ht_eq : t = R * k + j.val := by simp only [j]; omega
            calc t * n + i.val = (R * k + j.val) * n + i.val := by rw [ht_eq]
              _ = (k * n) * R + (j.val * n + i.val) := by ring
          have hltj : j.val * n + i.val < k * n := by
            have h1 : (j.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n j.isLt
            have h2 : (j.val + 1) * n = j.val * n + n := by ring
            omega
          rw [show (⟨t * n + i.val, by
              have h1 : (t + 1) * n ≤ (R + 1) * k * n := Nat.mul_le_mul_right n ht
              have h2 : (R + 1) * k * n = (k * n) * (R + 1) := by ring
              have h3 : (t + 1) * n = t * n + n := by ring
              omega⟩ : Fin ((k * n) * R + k * n)) =
              ⟨(k * n) * R + (j.val * n + i.val), by omega⟩ from Fin.ext hpos]
          rw [fin_append_right_val tblR newBlk hltj]
          exact hnewBlk_val j i
        rw [hfun, hws j.castSucc]
        change bsVal curR ^ (2 ^ j.val) % bsVal m = _
        rw [hcurR, ← Nat.pow_mod, ← pow_mul, ← pow_add]
        have ht_eq : R * k + j.val = t := by simp only [j]; omega
        rw [ht_eq]

theorem size_hamanoRoundsCircuit (n k R : ℕ) :
    (hamanoRoundsCircuit n k R).size = R * (hamanoBlockCircuit n k).size := by
  induction R with
  | zero =>
    simp [hamanoRoundsCircuit, Circuit.id]
  | succ R ih =>
    simp only [hamanoRoundsCircuit, Circuit.size_comp, Circuit.size_append, size_sliceCircuit, ih]
    have hid : (Circuit.id signature ((n + n + (n * 2 ^ k + 2)) + (k * n) * R)).size = 0 :=
      Circuit.size_wiring id
    rw [hid]
    ring

theorem depth_hamanoRoundsCircuit_le (n k R : ℕ) :
    (hamanoRoundsCircuit n k R).depth ≤ R * (hamanoBlockCircuit n k).depth := by
  induction R with
  | zero =>
    simp [hamanoRoundsCircuit, Circuit.id]
  | succ R ih =>
    unfold hamanoRoundsCircuit
    dsimp only
    have hds {a lo len : ℕ} {h : lo + len ≤ a} : (sliceCircuit a lo len h).depth ≤ 0 :=
      (depth_sliceCircuit h).le
    have hid : (Circuit.id signature ((n + n + (n * 2 ^ k + 2)) + (k * n) * R)).depth ≤ 0 :=
      (Circuit.depth_wiring id).le
    have hstep_d : (((Circuit.id signature ((n + n + (n * 2 ^ k + 2)) + (k * n) * R)).append
        ((hamanoBlockCircuit n k).comp
          (sliceCircuit ((n + n + (n * 2 ^ k + 2)) + (k * n) * R) 0
            (n + n + (n * 2 ^ k + 2)) (by omega))))).depth ≤
        (hamanoBlockCircuit n k).depth :=
      (depth_append_le_max hid (depth_comp_le_add le_rfl hds)).trans (by omega)
    have hmul : (R + 1) * (hamanoBlockCircuit n k).depth =
        R * (hamanoBlockCircuit n k).depth + (hamanoBlockCircuit n k).depth := by ring
    refine (depth_comp_le_add
      (depth_comp_le_add
        (depth_append_le_max (depth_append_le_max (depth_append_le_max hds hds) hds)
          (depth_append_le_max hds hds))
        hstep_d)
      ih).trans (by omega)

/-! ### Part 4: Balanced Binary-Tree Modular Product Circuit -/

/-- Balanced binary-tree modular product circuit: given `m : BitString n`,
`q2n : BitString (2 * n + 2)`, and `2 ^ d` packed `n`-bit factors `fs`, computes
`(∏ i : Fin (2 ^ d), bsVal (fs i)) % bsVal m` in depth `O(d * log n)` and size `O(2^d * n^2)`. -/
def modMulTreeCircuit (n : ℕ) :
    (d : ℕ) → Circuit signature ((n + (2 * n + 2)) + 2 ^ d * n) n
  | 0 =>
    let S := n + (2 * n + 2)
    sliceCircuit (S + 2 ^ 0 * n) S n (by simp)
  | d + 1 =>
    let S := n + (2 * n + 2)
    let W := S + 2 ^ (d + 1) * n
    have hhalf : 2 ^ (d + 1) * n = 2 ^ d * n + 2 ^ d * n := by rw [pow_succ]; ring
    let ctxWire := sliceCircuit W 0 S (by omega)
    let leftIn := ctxWire.append (sliceCircuit W S (2 ^ d * n) (by omega))
    let rightIn := ctxWire.append (sliceCircuit W (S + 2 ^ d * n) (2 ^ d * n) (by omega))
    let leftRes := (modMulTreeCircuit n d).comp leftIn
    let rightRes := (modMulTreeCircuit n d).comp rightIn
    let prod := (exactMulCircuit n).comp (leftRes.append rightRes)
    let mWire := sliceCircuit W 0 n (by omega)
    let qWire := sliceCircuit W n (2 * n + 2) (by omega)
    (barrettReduceCircuit (2 * n) n).comp ((prod.append mWire).append qWire)

theorem bsVal_eval_modMulTreeCircuit {n : ℕ} (d : ℕ) (m : BitString n)
    (q2n : BitString (2 * n + 2)) (fs : Fin (2 ^ d) → BitString n)
    (hm : 0 < bsVal m) (hq : bsVal q2n = 2 ^ (2 * n + 1) / bsVal m)
    (hfs : ∀ i : Fin (2 ^ d), bsVal (fs i) < bsVal m) :
    bsVal ((modMulTreeCircuit n d).eval interpretation
      (Fin.append (Fin.append m q2n) (packWords fs))) =
      (∏ i : Fin (2 ^ d), bsVal (fs i)) % bsVal m := by
  induction d with
  | zero =>
    have hword : (modMulTreeCircuit n 0).eval interpretation
        (Fin.append (Fin.append m q2n) (packWords fs)) = fs 0 := by
      funext i
      have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
      simp only [modMulTreeCircuit, eval_sliceCircuit]
      change Fin.append (Fin.append m q2n) (packWords fs)
        ⟨(n + (2 * n + 2)) + i.val, by simp⟩ = fs 0 i
      rw [fin_append_right_val _ (packWords fs) (by simp), packWords_apply fs _ hn0]
      have hdiv : i.val / n = 0 := Nat.div_eq_of_lt i.isLt
      have hmod : i.val % n = i.val := Nat.mod_eq_of_lt i.isLt
      have hidx : (⟨i.val / n, (Nat.div_lt_iff_lt_mul hn0).mpr (by simp)⟩ : Fin (2 ^ 0)) =
          0 := Fin.ext hdiv
      have hbit : (⟨i.val % n, Nat.mod_lt _ hn0⟩ : Fin n) = i := Fin.ext hmod
      rw [hidx, hbit]
    rw [hword]
    have hprod : (∏ i : Fin (2 ^ 0), bsVal (fs i)) = bsVal (fs 0) :=
      Fin.prod_univ_one (fun i : Fin 1 => bsVal (fs i))
    rw [hprod]
    exact (Nat.mod_eq_of_lt (hfs 0)).symm
  | succ d ih =>
    set S := n + (2 * n + 2)
    set W := S + 2 ^ (d + 1) * n
    have hhalf : 2 ^ (d + 1) * n = 2 ^ d * n + 2 ^ d * n := by rw [pow_succ]; ring
    set ctx : BitString S := Fin.append m q2n
    set inp : BitString W := Fin.append ctx (packWords fs)
    set fsL : Fin (2 ^ d) → BitString n := fun i => fs ⟨i.val, by rw [pow_succ]; omega⟩
    set fsR : Fin (2 ^ d) → BitString n :=
      fun i => fs ⟨2 ^ d + i.val, by rw [pow_succ]; omega⟩
    have hctxW : (sliceCircuit W 0 S (by omega)).eval interpretation inp = ctx := by
      funext i; rw [eval_sliceCircuit]; dsimp only
      simpa [Nat.zero_add] using fin_append_left_val ctx (packWords fs) i.isLt
    have hmW : (sliceCircuit W 0 n (by omega)).eval interpretation inp = m := by
      funext i; rw [eval_sliceCircuit]; dsimp only
      simp only [Nat.zero_add]
      exact (fin_append_left_val ctx (packWords fs) (by omega)).trans
        (fin_append_left_val m q2n i.isLt)
    have hqW : (sliceCircuit W n (2 * n + 2) (by omega)).eval interpretation inp = q2n := by
      funext i; rw [eval_sliceCircuit]
      change Fin.append ctx (packWords fs) ⟨n + i.val, by omega⟩ = q2n i
      rw [fin_append_left_val ctx (packWords fs) (by omega : n + i.val < S)]
      simp only [ctx]
      exact fin_append_right_val m q2n i.isLt
    have hLslice : (sliceCircuit W S (2 ^ d * n) (by omega)).eval interpretation inp =
        packWords fsL := by
      funext j
      have hn0 : 0 < n := by
        by_contra h0; push Not at h0
        have : n = 0 := by omega
        subst this; exact absurd j.isLt (by simp)
      rw [eval_sliceCircuit]
      change Fin.append ctx (packWords fs) ⟨S + j.val, by omega⟩ = packWords fsL j
      rw [fin_append_right_val ctx (packWords fs) (by omega), packWords_apply fs _ hn0,
        packWords_apply fsL _ hn0]
    have hRslice : (sliceCircuit W (S + 2 ^ d * n) (2 ^ d * n) (by omega)).eval interpretation inp =
        packWords fsR := by
      funext j
      have hn0 : 0 < n := by
        by_contra h0; push Not at h0
        have : n = 0 := by omega
        subst this; exact absurd j.isLt (by simp)
      rw [eval_sliceCircuit]
      dsimp only [inp]
      have hpos : S + 2 ^ d * n + j.val = S + (2 ^ d * n + j.val) := by omega
      rw [show (⟨S + 2 ^ d * n + j.val, by omega⟩ : Fin W) =
        ⟨S + (2 ^ d * n + j.val), by omega⟩ from Fin.ext hpos]
      rw [fin_append_right_val ctx (packWords fs) (by omega), packWords_apply fs _ hn0,
        packWords_apply fsR _ hn0]
      have hdiv : (2 ^ d * n + j.val) / n = 2 ^ d + j.val / n := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn0, Nat.add_comm]
      have hmod : (2 ^ d * n + j.val) % n = j.val % n := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right]
      have hidx : (⟨(2 ^ d * n + j.val) / n, (Nat.div_lt_iff_lt_mul hn0).mpr (by omega)⟩ :
          Fin (2 ^ (d + 1))) = ⟨2 ^ d + j.val / n, by
            have := (Nat.div_lt_iff_lt_mul hn0).mpr j.isLt; rw [pow_succ]; omega⟩ := Fin.ext hdiv
      have hbit : (⟨(2 ^ d * n + j.val) % n, Nat.mod_lt _ hn0⟩ : Fin n) =
          ⟨j.val % n, Nat.mod_lt _ hn0⟩ := Fin.ext hmod
      rw [hidx, hbit]
    unfold modMulTreeCircuit
    dsimp only
    dsimp only [S, W] at hctxW hmW hqW hLslice hRslice
    simp only [Circuit.eval_comp, Circuit.eval_append, hctxW, hLslice, hRslice, hmW, hqW]
    rw [bsVal_eval_barrettReduceCircuit _ m q2n hm hq, bsVal_eval_exactMulCircuit,
      ih fsL (fun i => hfs _), ih fsR (fun i => hfs _), Nat.mul_mod_mod, Nat.mod_mul_mod]
    congr 1
    have hprod_split : (∏ i : Fin (2 ^ (d + 1)), bsVal (fs i)) =
        (∏ i : Fin (2 ^ d), bsVal (fsL i)) * (∏ i : Fin (2 ^ d), bsVal (fsR i)) := by
      have hcast : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      let e : Fin (2 ^ d + 2 ^ d) ≃ Fin (2 ^ (d + 1)) := finCongr hcast.symm
      rw [← Equiv.prod_comp e, Fin.prod_univ_add]
      rfl
    exact hprod_split.symm

theorem size_modMulTreeCircuit_le (n d : ℕ) :
    (modMulTreeCircuit n d).size ≤
      2 ^ d * ((barrettReduceCircuit (2 * n) n).size + (exactMulCircuit n).size) := by
  have hexact : (modMulTreeCircuit n d).size =
      (2 ^ d - 1) * ((barrettReduceCircuit (2 * n) n).size + (exactMulCircuit n).size) := by
    induction d with
    | zero =>
      simp [modMulTreeCircuit, size_sliceCircuit]
    | succ d ih =>
      unfold modMulTreeCircuit
      dsimp only
      simp only [Circuit.size_comp, Circuit.size_append, size_sliceCircuit, ih]
      set S := (barrettReduceCircuit (2 * n) n).size + (exactMulCircuit n).size
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have h2 : 2 ^ (d + 1) - 1 = 2 * (2 ^ d - 1) + 1 := by rw [pow_succ']; omega
      rw [h2]
      have hS : (barrettReduceCircuit (2 * n) n).size + (exactMulCircuit n).size = S := rfl
      linarith
  rw [hexact]
  exact Nat.mul_le_mul_right _ (Nat.sub_le _ 1)

theorem depth_modMulTreeCircuit_le (n d : ℕ) :
    (modMulTreeCircuit n d).depth ≤
      d * ((barrettReduceCircuit (2 * n) n).depth + (exactMulCircuit n).depth) := by
  induction d with
  | zero =>
    simp [modMulTreeCircuit, depth_sliceCircuit]
  | succ d ih =>
    unfold modMulTreeCircuit
    dsimp only
    have hds {a lo len : ℕ} {h : lo + len ≤ a} : (sliceCircuit a lo len h).depth ≤ 0 :=
      (depth_sliceCircuit h).le
    have hmul : (d + 1) * ((barrettReduceCircuit (2 * n) n).depth + (exactMulCircuit n).depth) =
        d * ((barrettReduceCircuit (2 * n) n).depth + (exactMulCircuit n).depth) +
        (barrettReduceCircuit (2 * n) n).depth + (exactMulCircuit n).depth := by ring
    refine (depth_comp_le_add le_rfl
      (depth_append_le_max
        (depth_append_le_max
          (depth_comp_le_add le_rfl
            (depth_append_le_max
              (depth_comp_le_add ih (depth_append_le_max hds hds))
              (depth_comp_le_add ih (depth_append_le_max hds hds))))
          hds)
        hds)).trans (by omega)

end Papers.arxiv_2205_05594
