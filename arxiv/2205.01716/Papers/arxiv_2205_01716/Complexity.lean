module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Friederich, Matthew Graham, Anirban
   Ghosh, Brian Hicks, Ronald Shevchenko, "Experiments with Unit Disk Cover Algorithms for
   Covering Massive Pointsets", arXiv:2205.01716, https://arxiv.org/abs/2205.01716. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01716.Defs
public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Probability.HashFamily.MultiplyShift
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ChainedHash
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected Time, Extra Space, WordRAM, and Worst-Case Matrix Complexity of `FastCover`

Formalizes the complexity claims of Theorem 1 (`main.tex:386-388, 424`) and
the known-bounding-box worst-case matrix remark (`main.tex:441`) from Friederich, Graham, Ghosh,
Hicks, and Shevchenko (`arXiv:2205.01716`).

## Main definitions

- `DynHashTable`, `dynEmpty`, `dynQuery`, `dynInsertNew`, `dynDelete`, `dynSpace`: a concrete
  dynamically doubling chained hash table using Dietzfelbinger's multiply-shift universal hash
  family (`Cslib.Probability.multiplyShift`), instrumented with `Cslib.Algorithms.Lean.TimeM`.
- `DynHashInv`: deterministic seed-independent load/capacity and bucket representation invariant.
- `fastCoverDynRun`: Algorithm 6 (`FastCover`) executed on `DynHashTable` without advance
  knowledge of the cover size `s`.
- `fastCoverDictOps`: Algorithm 6's deterministic oblivious operation trace over
  `Cslib.DataStructure.Dictionary.spec`.
- `MatrixState`, `fastCoverMatrixRun`: Algorithm 6 executed on a `width × height` grid matrix
  from arbitrary uninitialized memory via Aho–Hopcroft–Ullman constant-time tracking when the
  bounding box is known in advance (`main.tex:441`).

## Main results

- `sum_dynQuery_time_le`, `expect_dynQuery_time_le`: every lookup (and deletion) takes at most `4`
  expected steps under a uniform multiply-shift seed.
- `fastCoverDynRun_correct`, `fastCoverDynRun_space_le`, `fastCoverDynRun_expected_time_le`:
  `FastCover` with dynamic doubling hashing computes the exact cover in `≤ 3 * s + 1 = O(s)` extra
  space (for every seed) and `≤ 4 * n + 7 * s ≤ 11 * n = O(n)` expected time (`main.tex:387, 424`).
- `fastCover_wordRAM_expected_time_space`: direct WordRAM instantiation via
  `Cslib.DataStructure.Dictionary.WordRAM.ChainedHash.seq_expected_amortized`, achieving
  `≤ 16 + 73 * (n + s) ≤ 16 + 146 * n` expected WordRAM instructions in `≤ 5 * s + 8` words.
- `fastCoverMatrixRun_correct_and_time`: with a known cell bounding box and arbitrary
  uninitialized matrix/back-pointer memory, `FastCover` runs in `≤ 1 + 2 * n + 2 * s ≤ 1 + 4 * n`
  worst-case deterministic time (`main.tex:441`).
-/

public section

namespace Papers.arxiv_2205_01716

open Cslib.Algorithms.Lean
open Cslib.Probability
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary.WordRAM
open Cslib.WordRAM

/-! ### Dynamically Doubling Chained Hash Table (`Cslib.Probability.multiplyShift`) -/

/-- Bucket index in `Fin (2 ^ M)` produced by the multiply-shift hash function
`Cslib.Probability.multiplyShift w₀ M b k`. -/
def hashBucket {w₀ M : ℕ} (hM : M ≤ w₀) (b : Fin (2 ^ (w₀ - 1))) (k : Fin (2 ^ w₀)) :
    Fin (2 ^ M) :=
  ⟨multiplyShift w₀ M b k, ChainedHash.multiplyShift_lt_two_pow hM b k⟩

/-- Equality of `hashBucket` indices is equivalent to equality of `multiplyShift` outputs. -/
theorem hashBucket_eq_iff {w₀ M : ℕ} (hM : M ≤ w₀) (b : Fin (2 ^ (w₀ - 1)))
    (x k : Fin (2 ^ w₀)) :
    hashBucket hM b x = hashBucket hM b k ↔ multiplyShift w₀ M b x = multiplyShift w₀ M b k := by
  simp [hashBucket]

/-- A dynamically resizing chained hash table storing distinct keys from `Fin (2 ^ w₀)` across
`2 ^ logCap` linked-list buckets. -/
@[ext]
structure DynHashTable (w₀ : ℕ) where
  /-- Base-2 logarithm of the current number of buckets. -/
  logCap : ℕ
  /-- The bucket count does not exceed the key universe size `2 ^ w₀`. -/
  hlogCap : logCap ≤ w₀
  /-- Current number of stored distinct keys. -/
  size : ℕ
  /-- Peak number of stored distinct keys attained so far. -/
  peakSize : ℕ
  /-- Bucket chains indexed by `Fin (2 ^ logCap)`. -/
  buckets : Fin (2 ^ logCap) → List (Fin (2 ^ w₀))

/-- Extra space (bucket array headers plus stored key entries) used by `tbl`. -/
def dynSpace {w₀ : ℕ} (tbl : DynHashTable w₀) : ℕ :=
  2 ^ tbl.logCap + tbl.size

/-- Initial empty dynamic hash table with `2 ^ 0 = 1` bucket. -/
def dynEmpty (w₀ : ℕ) : DynHashTable w₀ where
  logCap := 0
  hlogCap := Nat.zero_le w₀
  size := 0
  peakSize := 0
  buckets := fun _ ↦ []

/-- Query whether key `k` is stored in `tbl`, charging `1` step for hashing plus `chain.length`
steps to scan its bucket. -/
def dynQuery {w₀ : ℕ} (b : Fin (2 ^ (w₀ - 1))) (tbl : DynHashTable w₀) (k : Fin (2 ^ w₀)) :
    TimeM ℕ Bool :=
  let chain := tbl.buckets (hashBucket tbl.hlogCap b k)
  ⟨decide (k ∈ chain), 1 + chain.length⟩

/-- Rebuild `tbl` into a table of `2 ^ (tbl.logCap + 1)` buckets, charging
`2 ^ (tbl.logCap + 1) + tbl.size` steps for initializing the new array and reinserting all keys. -/
def dynRehash {w₀ : ℕ} (b : Fin (2 ^ (w₀ - 1))) (tbl : DynHashTable w₀)
    (hnext : tbl.logCap + 1 ≤ w₀) : TimeM ℕ (DynHashTable w₀) :=
  let allKeys : List (Fin (2 ^ w₀)) := (List.finRange (2 ^ tbl.logCap)).flatMap tbl.buckets
  let newBuckets : Fin (2 ^ (tbl.logCap + 1)) → List (Fin (2 ^ w₀)) :=
    allKeys.foldl (fun bk x ↦
      let idx := hashBucket hnext b x
      Function.update bk idx (x :: bk idx)) (fun _ ↦ [])
  ⟨⟨tbl.logCap + 1, hnext, tbl.size, tbl.peakSize, newBuckets⟩,
    2 ^ (tbl.logCap + 1) + tbl.size⟩

/-- Insert a key `k` not currently present in `tbl`, doubling the bucket array whenever
`tbl.size = 2 ^ tbl.logCap` and `tbl.logCap + 1 ≤ w₀`. -/
def dynInsertNew {w₀ : ℕ} (b : Fin (2 ^ (w₀ - 1))) (tbl : DynHashTable w₀) (k : Fin (2 ^ w₀)) :
    TimeM ℕ (DynHashTable w₀) :=
  if h : tbl.size = 2 ^ tbl.logCap ∧ tbl.logCap + 1 ≤ w₀ then
    let reh := dynRehash b tbl h.2
    let tbl' := reh.ret
    let idx := hashBucket tbl'.hlogCap b k
    let newTbl : DynHashTable w₀ :=
      { logCap := tbl'.logCap
        hlogCap := tbl'.hlogCap
        size := tbl'.size + 1
        peakSize := max tbl'.peakSize (tbl'.size + 1)
        buckets := Function.update tbl'.buckets idx (k :: tbl'.buckets idx) }
    ⟨newTbl, reh.time + 1⟩
  else
    let idx := hashBucket tbl.hlogCap b k
    let newTbl : DynHashTable w₀ :=
      { logCap := tbl.logCap
        hlogCap := tbl.hlogCap
        size := tbl.size + 1
        peakSize := max tbl.peakSize (tbl.size + 1)
        buckets := Function.update tbl.buckets idx (k :: tbl.buckets idx) }
    ⟨newTbl, 1⟩

/-- Delete key `k` from `tbl` if present, charging `1 + chain.length` steps to locate and splice
out `k` from its bucket. -/
def dynDelete {w₀ : ℕ} (b : Fin (2 ^ (w₀ - 1))) (tbl : DynHashTable w₀) (k : Fin (2 ^ w₀)) :
    TimeM ℕ (DynHashTable w₀) :=
  let idx := hashBucket tbl.hlogCap b k
  let chain := tbl.buckets idx
  if k ∈ chain then
    let newTbl : DynHashTable w₀ :=
      { logCap := tbl.logCap
        hlogCap := tbl.hlogCap
        size := tbl.size - 1
        peakSize := tbl.peakSize
        buckets := Function.update tbl.buckets idx (chain.erase k) }
    ⟨newTbl, 1 + chain.length⟩
  else
    ⟨tbl, 1 + chain.length⟩

/-- Deterministic capacity exponent `logCap` as a function of peak distinct-key count `peak`:
`0` for `peak ≤ 1`, and the unique `M` with `2 ^ (M - 1) < peak ≤ 2 ^ M` for `peak ≥ 2`. -/
def logCapOfPeak (peak : ℕ) : ℕ :=
  Nat.clog 2 peak

/-- Capacity `2 ^ logCapOfPeak peak` is at least `peak`. -/
theorem pow_logCapOfPeak_ge (peak : ℕ) : peak ≤ 2 ^ logCapOfPeak peak := by
  dsimp only [logCapOfPeak]
  exact Nat.le_pow_clog (by norm_num) peak

/-- Capacity `2 ^ logCapOfPeak peak` is strictly less than `2 * peak` for `peak ≥ 1`. -/
theorem pow_logCapOfPeak_le_two_mul (peak : ℕ) (hp : 1 ≤ peak) :
    2 ^ logCapOfPeak peak < 2 * peak := by
  dsimp only [logCapOfPeak]
  by_cases h1 : peak = 1
  · subst h1
    norm_num
  · have hlt : 1 < peak := by omega
    have hpos : 0 < Nat.clog 2 peak := Nat.clog_pos (by norm_num) hlt
    have hpred : 2 ^ (Nat.clog 2 peak - 1) < peak :=
      (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (Nat.sub_lt hpos Nat.zero_lt_one)
    have hpow : 2 ^ Nat.clog 2 peak = 2 * 2 ^ (Nat.clog 2 peak - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ, mul_comm]
    omega

/-- Base case: `logCapOfPeak 0 = 0`. -/
theorem logCapOfPeak_zero : logCapOfPeak 0 = 0 := by
  simp [logCapOfPeak]

/-- Recurrence for `logCapOfPeak (peak + 1)`. -/
theorem logCapOfPeak_succ_eq {peak M : ℕ} (hM : logCapOfPeak peak = M) :
    logCapOfPeak (peak + 1) = if peak = 2 ^ M then M + 1 else M := by
  split_ifs with heq
  · dsimp only [logCapOfPeak] at hM ⊢
    rw [heq]
    have h1 : Nat.clog 2 (2 ^ M + 1) ≤ M + 1 := by
      rw [Nat.clog_le_iff_le_pow (by norm_num), pow_succ]
      have : 1 ≤ 2 ^ M := Nat.one_le_two_pow
      omega
    have h2 : M < Nat.clog 2 (2 ^ M + 1) := by
      rw [Nat.lt_clog_iff_pow_lt (by norm_num)]
      omega
    omega
  · have hle : peak ≤ 2 ^ M := hM ▸ pow_logCapOfPeak_ge peak
    have hlt : peak + 1 ≤ 2 ^ M := by omega
    have hupper : Nat.clog 2 (peak + 1) ≤ M :=
      (Nat.clog_le_iff_le_pow (by norm_num)).mpr hlt
    have hlower : M ≤ Nat.clog 2 (peak + 1) := by
      rw [← hM]
      exact Nat.clog_mono_right 2 (Nat.le_succ peak)
    exact le_antisymm hupper hlower

/-- Representation invariant relating a `DynHashTable w₀` under seed `b` to an abstract finite
key set `S` and peak cardinality `peak`. -/
structure DynHashInv {w₀ : ℕ} (b : Fin (2 ^ (w₀ - 1))) (S : Finset (Fin (2 ^ w₀)))
    (peak : ℕ) (tbl : DynHashTable w₀) : Prop where
  size_eq : tbl.size = S.card
  peak_eq : tbl.peakSize = peak
  card_le_peak : S.card ≤ peak
  logCap_eq : tbl.logCap = logCapOfPeak peak
  buckets_nodup : ∀ idx : Fin (2 ^ tbl.logCap), (tbl.buckets idx).Nodup
  mem_buckets_iff : ∀ idx : Fin (2 ^ tbl.logCap), ∀ x : Fin (2 ^ w₀),
    x ∈ tbl.buckets idx ↔ x ∈ S ∧ hashBucket tbl.hlogCap b x = idx

/-- The empty table satisfies `DynHashInv` for `S = ∅`, `peak = 0`. -/
theorem dynHashInv_empty {w₀ : ℕ} (b : Fin (2 ^ (w₀ - 1))) :
    DynHashInv b ∅ 0 (dynEmpty w₀) where
  size_eq := rfl
  peak_eq := rfl
  card_le_peak := le_rfl
  logCap_eq := logCapOfPeak_zero.symm
  buckets_nodup := fun _ ↦ List.nodup_nil
  mem_buckets_iff := fun _ _ ↦ by simp [dynEmpty]

/-- Extra space bound: any table satisfying `DynHashInv b S peak tbl` uses at most
`3 * peak + 1` space (`2 ^ logCap + size`). -/
theorem dynSpace_le_of_inv {w₀ : ℕ} {b : Fin (2 ^ (w₀ - 1))} {S : Finset (Fin (2 ^ w₀))}
    {peak : ℕ} {tbl : DynHashTable w₀} (hinv : DynHashInv b S peak tbl) :
    dynSpace tbl ≤ 3 * peak + 1 := by
  dsimp only [dynSpace]
  rw [hinv.size_eq, hinv.logCap_eq]
  have hcard : S.card ≤ peak := hinv.card_le_peak
  by_cases hp : peak = 0
  · subst hp
    simp only [logCapOfPeak_zero, pow_zero]
    omega
  · have hcap := pow_logCapOfPeak_le_two_mul peak (by omega)
    omega

/-- Exact query correctness under `DynHashInv`. -/
theorem dynQuery_ret {w₀ : ℕ} {b : Fin (2 ^ (w₀ - 1))} {S : Finset (Fin (2 ^ w₀))}
    {peak : ℕ} {tbl : DynHashTable w₀} (hinv : DynHashInv b S peak tbl) (k : Fin (2 ^ w₀)) :
    (dynQuery b tbl k).ret = decide (k ∈ S) := by
  simp only [dynQuery, hinv.mem_buckets_iff, and_true]

/-- Bucket chain length equals the exact number of colliding stored keys. -/
theorem dynQuery_time_eq_card_filter {w₀ : ℕ} {b : Fin (2 ^ (w₀ - 1))}
    {S : Finset (Fin (2 ^ w₀))} {peak : ℕ} {tbl : DynHashTable w₀}
    (hinv : DynHashInv b S peak tbl) (k : Fin (2 ^ w₀)) :
    (dynQuery b tbl k).time =
      1 + (S.filter (fun x ↦ multiplyShift w₀ tbl.logCap b x =
        multiplyShift w₀ tbl.logCap b k)).card := by
  dsimp only [dynQuery]
  congr 1
  let idx := hashBucket tbl.hlogCap b k
  rw [← List.toFinset_card_of_nodup (hinv.buckets_nodup idx)]
  congr 1
  ext x
  rw [List.mem_toFinset, hinv.mem_buckets_iff, Finset.mem_filter]
  simp only [idx, hashBucket, Fin.mk.injEq]

/-- Sum of lookup costs over all `2 ^ (w₀ - 1)` multiply-shift seeds is at most
`4 * 2 ^ (w₀ - 1)` (i.e., expected lookup time `≤ 4`). -/
theorem sum_dynQuery_time_le {w₀ : ℕ} (hw₀ : 0 < w₀) {S : Finset (Fin (2 ^ w₀))} {peak : ℕ}
    (tblOf : Fin (2 ^ (w₀ - 1)) → DynHashTable w₀)
    (hinv : ∀ b, DynHashInv b S peak (tblOf b)) (k : Fin (2 ^ w₀)) :
    ∑ b : Fin (2 ^ (w₀ - 1)), (dynQuery b (tblOf b) k).time ≤ 4 * 2 ^ (w₀ - 1) := by
  set M := logCapOfPeak peak
  have hMle : M ≤ w₀ := by
    have b0 : Fin (2 ^ (w₀ - 1)) := ⟨0, Nat.two_pow_pos _⟩
    have := (hinv b0).logCap_eq
    have := (tblOf b0).hlogCap
    omega
  have hcard_le : S.card ≤ 2 ^ M := by
    have b0 : Fin (2 ^ (w₀ - 1)) := ⟨0, Nat.two_pow_pos _⟩
    exact (hinv b0).card_le_peak.trans (pow_logCapOfPeak_ge peak)
  have hterm : ∀ b : Fin (2 ^ (w₀ - 1)),
      (dynQuery b (tblOf b) k).time =
        1 + (S.filter (fun x ↦ multiplyShift w₀ M b x = multiplyShift w₀ M b k)).card := by
    intro b
    rw [dynQuery_time_eq_card_filter (hinv b) k, (hinv b).logCap_eq]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]
  have hswap :
      ∑ b : Fin (2 ^ (w₀ - 1)),
        (S.filter (fun x ↦ multiplyShift w₀ M b x = multiplyShift w₀ M b k)).card =
      ∑ x ∈ S,
        ((Finset.univ : Finset (Fin (2 ^ (w₀ - 1)))).filter
          (fun b ↦ multiplyShift w₀ M b x = multiplyShift w₀ M b k)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  have hsplit :
      ∑ x ∈ S,
        ((Finset.univ : Finset (Fin (2 ^ (w₀ - 1)))).filter
          (fun b ↦ multiplyShift w₀ M b x = multiplyShift w₀ M b k)).card ≤
      2 ^ (w₀ - 1) + S.card * 2 ^ (w₀ - M) := by
    calc ∑ x ∈ S,
          ((Finset.univ : Finset (Fin (2 ^ (w₀ - 1)))).filter
            (fun b ↦ multiplyShift w₀ M b x = multiplyShift w₀ M b k)).card
        ≤ ∑ x ∈ S, ((if x = k then 2 ^ (w₀ - 1) else 0) + 2 ^ (w₀ - M)) := by
          refine Finset.sum_le_sum (fun x _ ↦ ?_)
          by_cases hxk : x = k
          · subst hxk
            simp only [↓reduceIte]
            exact le_trans ((Finset.card_filter_le _ _).trans (by simp)) (Nat.le_add_right _ _)
          · simp only [hxk, ↓reduceIte, zero_add]
            exact card_filter_multiplyShift_eq_le hw₀ hMle hxk
      _ = (∑ x ∈ S, if x = k then 2 ^ (w₀ - 1) else 0) + ∑ _x ∈ S, 2 ^ (w₀ - M) :=
          Finset.sum_add_distrib
      _ ≤ 2 ^ (w₀ - 1) + S.card * 2 ^ (w₀ - M) := by
          rw [Finset.sum_const, smul_eq_mul]
          refine Nat.add_le_add_right ?_ _
          rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · exact Nat.zero_le _
  have hpow : S.card * 2 ^ (w₀ - M) ≤ 2 * 2 ^ (w₀ - 1) := by
    calc S.card * 2 ^ (w₀ - M)
        ≤ 2 ^ M * 2 ^ (w₀ - M) := Nat.mul_le_mul_right _ hcard_le
      _ = 2 ^ w₀ := by rw [← pow_add, Nat.add_sub_cancel' hMle]
      _ = 2 * 2 ^ (w₀ - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hw₀, pow_succ, mul_comm]
  linarith

/-- Expected lookup time under the uniform multiply-shift seed distribution is at most `4`. -/
theorem expect_dynQuery_time_le {w₀ : ℕ} (hw₀ : 0 < w₀) {S : Finset (Fin (2 ^ w₀))} {peak : ℕ}
    (tblOf : Fin (2 ^ (w₀ - 1)) → DynHashTable w₀)
    (hinv : ∀ b, DynHashInv b S peak (tblOf b)) (k : Fin (2 ^ w₀)) :
    (∑ b : Fin (2 ^ (w₀ - 1)),
      ((PMF.uniformOfFintype (Fin (2 ^ (w₀ - 1))) b).toReal) *
        ((dynQuery b (tblOf b) k).time : ℝ)) ≤ 4 := by
  have hpos : (0 : ℝ) < (2 ^ (w₀ - 1) : ℕ) := by positivity
  have hpmf : ∀ b : Fin (2 ^ (w₀ - 1)),
      (PMF.uniformOfFintype (Fin (2 ^ (w₀ - 1))) b).toReal = ((2 ^ (w₀ - 1) : ℕ) : ℝ)⁻¹ := by
    intro b
    simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
  simp_rw [hpmf, ← Finset.mul_sum]
  have hsum : (∑ b : Fin (2 ^ (w₀ - 1)), ((dynQuery b (tblOf b) k).time : ℝ)) ≤
      4 * ((2 ^ (w₀ - 1) : ℕ) : ℝ) := by
    exact_mod_cast sum_dynQuery_time_le hw₀ tblOf hinv k
  calc ((2 ^ (w₀ - 1) : ℕ) : ℝ)⁻¹ *
        ∑ b : Fin (2 ^ (w₀ - 1)), ((dynQuery b (tblOf b) k).time : ℝ)
      ≤ ((2 ^ (w₀ - 1) : ℕ) : ℝ)⁻¹ * (4 * ((2 ^ (w₀ - 1) : ℕ) : ℝ)) := by gcongr
    _ = 4 := by field_simp [ne_of_gt hpos]

private lemma dynRehash_spec {w₀ : ℕ} {b : Fin (2 ^ (w₀ - 1))} {S : Finset (Fin (2 ^ w₀))}
    {peak : ℕ} {tbl : DynHashTable w₀} (hinv : DynHashInv b S peak tbl)
    (hnext : tbl.logCap + 1 ≤ w₀) :
    let r := dynRehash b tbl hnext
    r.ret.logCap = tbl.logCap + 1 ∧
    r.ret.size = tbl.size ∧
    r.ret.peakSize = tbl.peakSize ∧
    r.time = 2 ^ (tbl.logCap + 1) + tbl.size ∧
    (∀ idx : Fin (2 ^ r.ret.logCap), (r.ret.buckets idx).Nodup) ∧
    (∀ idx : Fin (2 ^ r.ret.logCap), ∀ x : Fin (2 ^ w₀),
      x ∈ r.ret.buckets idx ↔ x ∈ S ∧ hashBucket r.ret.hlogCap b x = idx) := by
  dsimp only [dynRehash]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  let allKeys : List (Fin (2 ^ w₀)) := (List.finRange (2 ^ tbl.logCap)).flatMap tbl.buckets
  have hall_nodup : allKeys.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun idx _ ↦ hinv.buckets_nodup idx, ?_⟩
    exact (List.nodup_finRange _).imp_of_mem (fun {i j} _ _ hij ↦ by
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro x hxi hxj
      have h1 := ((hinv.mem_buckets_iff i x).mp hxi).2
      have h2 := ((hinv.mem_buckets_iff j x).mp hxj).2
      exact hij (h1.symm.trans h2))
  have hall_mem : ∀ x, x ∈ allKeys ↔ x ∈ S := by
    intro x
    simp only [allKeys, List.mem_flatMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨idx, hidx⟩
      exact ((hinv.mem_buckets_iff idx x).mp hidx).1
    · intro hxS
      exact ⟨hashBucket tbl.hlogCap b x, (hinv.mem_buckets_iff _ x).mpr ⟨hxS, rfl⟩⟩
  suffices hfold : ∀ (L : List (Fin (2 ^ w₀)))
      (bk : Fin (2 ^ (tbl.logCap + 1)) → List (Fin (2 ^ w₀))),
      L.Nodup →
      (∀ idx, (bk idx).Nodup) →
      (∀ idx x, x ∈ bk idx → hashBucket hnext b x = idx) →
      (∀ x ∈ L, ∀ idx, x ∉ bk idx) →
      let bk' := L.foldl (fun bk x ↦
        let idx := hashBucket hnext b x
        Function.update bk idx (x :: bk idx)) bk
      (∀ idx, (bk' idx).Nodup) ∧
      (∀ idx x, x ∈ bk' idx ↔ (x ∈ bk idx ∨ (x ∈ L ∧ hashBucket hnext b x = idx))) by
    have h0 := hfold allKeys (fun _ ↦ []) hall_nodup (fun _ ↦ List.nodup_nil)
      (fun _ _ h ↦ absurd h List.not_mem_nil) (fun _ _ _ h ↦ List.not_mem_nil h)
    refine ⟨h0.1, fun idx x ↦ ?_⟩
    rw [h0.2 idx x, hall_mem]
    simp
  intro L
  induction L with
  | nil =>
    intro bk _ hnd _ _
    exact ⟨hnd, fun idx x ↦ by simp⟩
  | cons y ys ih =>
    intro bk hndL hndB hhash hdisj
    rw [List.nodup_cons] at hndL
    let bk₁ := Function.update bk (hashBucket hnext b y) (y :: bk (hashBucket hnext b y))
    have hnd1 : ∀ idx, (bk₁ idx).Nodup := by
      intro idx
      dsimp only [bk₁]
      by_cases hi : idx = hashBucket hnext b y
      · subst hi
        rw [Function.update_self, List.nodup_cons]
        exact ⟨hdisj y List.mem_cons_self _, hndB _⟩
      · rw [Function.update_of_ne hi]
        exact hndB idx
    have hhash1 : ∀ idx x, x ∈ bk₁ idx → hashBucket hnext b x = idx := by
      intro idx x hx
      dsimp only [bk₁] at hx
      by_cases hi : idx = hashBucket hnext b y
      · subst hi
        rw [Function.update_self] at hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · rfl
        · exact hhash _ x hx'
      · rw [Function.update_of_ne hi] at hx
        exact hhash idx x hx
    have hdisj1 : ∀ x ∈ ys, ∀ idx, x ∉ bk₁ idx := by
      intro x hx idx hmem
      dsimp only [bk₁] at hmem
      by_cases hi : idx = hashBucket hnext b y
      · subst hi
        rw [Function.update_self] at hmem
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hndL.1 hx
        · exact hdisj x (List.mem_cons_of_mem _ hx) _ hmem'
      · rw [Function.update_of_ne hi] at hmem
        exact hdisj x (List.mem_cons_of_mem _ hx) idx hmem
    have hrec := ih bk₁ hndL.2 hnd1 hhash1 hdisj1
    refine ⟨hrec.1, fun idx x ↦ ?_⟩
    rw [List.foldl_cons, hrec.2 idx x]
    dsimp only [bk₁]
    by_cases hi : idx = hashBucket hnext b y
    · subst hi
      rw [Function.update_self, List.mem_cons, List.mem_cons]
      constructor
      · rintro ((rfl | hbk) | ⟨hys, hh⟩)
        · exact Or.inr ⟨Or.inl rfl, rfl⟩
        · exact Or.inl hbk
        · exact Or.inr ⟨Or.inr hys, hh⟩
      · rintro (hbk | ⟨rfl | hys, hh⟩)
        · exact Or.inl (Or.inr hbk)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨hys, hh⟩
    · rw [Function.update_of_ne hi, List.mem_cons]
      constructor
      · rintro (hbk | ⟨hys, hh⟩)
        · exact Or.inl hbk
        · exact Or.inr ⟨Or.inr hys, hh⟩
      · rintro (hbk | ⟨rfl | hys, hh⟩)
        · exact Or.inl hbk
        · exact absurd hh.symm hi
        · exact Or.inr ⟨hys, hh⟩

/-- Exact rehash potential `3 * (2 ^ logCap - 1)` accounting for every table doubling. -/
def rehashPotential (logCap : ℕ) : ℕ :=
  3 * (2 ^ logCap - 1)

/-- Step identity for `rehashPotential` upon doubling bucket capacity. -/
theorem rehashPotential_succ (logCap : ℕ) :
    rehashPotential (logCap + 1) = rehashPotential logCap + 3 * 2 ^ logCap := by
  dsimp only [rehashPotential]
  have hpos : 1 ≤ 2 ^ logCap := Nat.one_le_two_pow
  have hpow : 2 ^ (logCap + 1) = 2 * 2 ^ logCap := by rw [pow_succ, mul_comm]
  omega

/-- The initial rehash potential at peak size `0` is `0`. -/
@[simp]
theorem rehashPotential_logCapOfPeak_zero : rehashPotential (logCapOfPeak 0) = 0 := by
  simp [rehashPotential, logCapOfPeak_zero]

/-- The cumulative doubling rehash potential is bounded linearly by `6 * peak`. -/
theorem rehashPotential_logCapOfPeak_le (peak : ℕ) :
    rehashPotential (logCapOfPeak peak) ≤ 6 * peak := by
  dsimp only [rehashPotential]
  by_cases hp : peak = 0
  · rw [hp]; simp [logCapOfPeak_zero]
  · have := pow_logCapOfPeak_le_two_mul peak (by omega)
    omega

/-- Inserting a new key preserves `DynHashInv`, updates `peak` to `max peak (S.card + 1)`, and
pays `1 + (rehashPotential newLogCap - rehashPotential oldLogCap)`. -/
theorem dynInsertNew_spec {w₀ : ℕ} {b : Fin (2 ^ (w₀ - 1))} {S : Finset (Fin (2 ^ w₀))}
    {peak : ℕ} {tbl : DynHashTable w₀} (hinv : DynHashInv b S peak tbl)
    {k : Fin (2 ^ w₀)} (hk : k ∉ S) :
    let res := dynInsertNew b tbl k
    DynHashInv b (insert k S) (max peak (S.card + 1)) res.ret ∧
    res.time + rehashPotential tbl.logCap = 1 + rehashPotential res.ret.logCap := by
  have hSlt : S.card < 2 ^ w₀ := by
    have hss : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ S, fun h ↦ hk (h ▸ Finset.mem_univ k)⟩
    have := Finset.card_lt_card hss
    simpa using this
  have hcard_ins : (insert k S).card = S.card + 1 := Finset.card_insert_of_notMem hk
  dsimp only [dynInsertNew]
  split_ifs with hcond
  · rcases hcond with ⟨hfull, hnext⟩
    have hreh := dynRehash_spec hinv hnext
    rcases hreh with ⟨hlog, hsz, hpk, htime, hnd, hmem⟩
    have hpeak_eq : peak = 2 ^ tbl.logCap := by
      have h1 : S.card ≤ peak := hinv.card_le_peak
      have h2 : peak ≤ 2 ^ tbl.logCap := hinv.logCap_eq ▸ pow_logCapOfPeak_ge peak
      have h3 : tbl.size = S.card := hinv.size_eq
      omega
    have hmax_eq : max peak (S.card + 1) = peak + 1 := by
      have := hinv.size_eq
      omega
    have hnew_log : tbl.logCap + 1 = logCapOfPeak (max peak (S.card + 1)) := by
      rw [hmax_eq, logCapOfPeak_succ_eq hinv.logCap_eq.symm]
      simp only [hpeak_eq, ↓reduceIte]
    constructor
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hsz, hinv.size_eq, hcard_ins]
      · simp [hpk, hinv.peak_eq, hsz, hinv.size_eq]
      · rw [hcard_ins]; exact le_max_right _ _
      · simpa [hlog] using hnew_log
      · intro idx
        dsimp only
        by_cases hi : idx = hashBucket (dynRehash b tbl hnext).ret.hlogCap b k
        · subst hi
          rw [Function.update_self, List.nodup_cons]
          exact ⟨fun hcontra ↦ hk ((hmem _ k).mp hcontra).1, hnd _⟩
        · rw [Function.update_of_ne hi]
          exact hnd idx
      · intro idx x
        dsimp only
        by_cases hi : idx = hashBucket (dynRehash b tbl hnext).ret.hlogCap b k
        · subst hi
          rw [Function.update_self, List.mem_cons, Finset.mem_insert, hmem]
          constructor
          · rintro (rfl | ⟨hxS, hbx⟩)
            · exact ⟨Or.inl rfl, rfl⟩
            · exact ⟨Or.inr hxS, hbx⟩
          · rintro ⟨rfl | hxS, hbx⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxS, hbx⟩
        · rw [Function.update_of_ne hi, Finset.mem_insert, hmem]
          constructor
          · rintro ⟨hxS, hbx⟩
            exact ⟨Or.inr hxS, hbx⟩
          · rintro ⟨rfl | hxS, hbx⟩
            · exact absurd hbx.symm hi
            · exact ⟨hxS, hbx⟩
    · simp only [htime, hfull, hlog, rehashPotential]
      have hpos : 1 ≤ 2 ^ tbl.logCap := Nat.one_le_two_pow
      have hpow : 2 ^ (tbl.logCap + 1) = 2 * 2 ^ tbl.logCap := by rw [pow_succ, mul_comm]
      omega
  · have hnotfull : tbl.size < 2 ^ tbl.logCap := by
      have hle : tbl.size ≤ 2 ^ tbl.logCap := by
        rw [hinv.size_eq, hinv.logCap_eq]
        exact hinv.card_le_peak.trans (pow_logCapOfPeak_ge peak)
      by_contra hge
      have heq : tbl.size = 2 ^ tbl.logCap := by omega
      have hlt_pow : 2 ^ tbl.logCap < 2 ^ w₀ := by rw [← heq, hinv.size_eq]; exact hSlt
      have hlt_exp : tbl.logCap < w₀ :=
        (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt_pow
      exact hcond ⟨heq, hlt_exp⟩
    have hnew_log : tbl.logCap = logCapOfPeak (max peak (S.card + 1)) := by
      by_cases hgt : peak < S.card + 1
      · have hps : peak = S.card := by have := hinv.card_le_peak; omega
        have hmax : max peak (S.card + 1) = peak + 1 := by omega
        have hne : peak ≠ 2 ^ tbl.logCap := by have := hinv.size_eq; omega
        rw [hmax, logCapOfPeak_succ_eq hinv.logCap_eq.symm]
        simp only [hne, ↓reduceIte]
      · have hmax : max peak (S.card + 1) = peak := by omega
        rw [hmax, hinv.logCap_eq]
    constructor
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hinv.size_eq, hcard_ins]
      · simp [hinv.peak_eq, hinv.size_eq]
      · rw [hcard_ins]; exact le_max_right _ _
      · exact hnew_log
      · intro idx
        dsimp only
        by_cases hi : idx = hashBucket tbl.hlogCap b k
        · subst hi
          rw [Function.update_self, List.nodup_cons]
          exact ⟨fun hcontra ↦ hk ((hinv.mem_buckets_iff _ k).mp hcontra).1, hinv.buckets_nodup _⟩
        · rw [Function.update_of_ne hi]
          exact hinv.buckets_nodup idx
      · intro idx x
        dsimp only
        by_cases hi : idx = hashBucket tbl.hlogCap b k
        · subst hi
          rw [Function.update_self, List.mem_cons, Finset.mem_insert, hinv.mem_buckets_iff]
          constructor
          · rintro (rfl | ⟨hxS, hbx⟩)
            · exact ⟨Or.inl rfl, rfl⟩
            · exact ⟨Or.inr hxS, hbx⟩
          · rintro ⟨rfl | hxS, hbx⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxS, hbx⟩
        · rw [Function.update_of_ne hi, Finset.mem_insert, hinv.mem_buckets_iff]
          constructor
          · rintro ⟨hxS, hbx⟩
            exact ⟨Or.inr hxS, hbx⟩
          · rintro ⟨rfl | hxS, hbx⟩
            · exact absurd hbx.symm hi
            · exact ⟨hxS, hbx⟩
    · simp

/-- Deleting key `k` preserves `DynHashInv` (updating `S` to `S.erase k` without changing `peak`
or `logCap`) and takes the same time as `dynQuery b tbl k`. -/
theorem dynDelete_spec {w₀ : ℕ} {b : Fin (2 ^ (w₀ - 1))} {S : Finset (Fin (2 ^ w₀))}
    {peak : ℕ} {tbl : DynHashTable w₀} (hinv : DynHashInv b S peak tbl) (k : Fin (2 ^ w₀)) :
    let res := dynDelete b tbl k
    DynHashInv b (S.erase k) peak res.ret ∧
    res.time = (dynQuery b tbl k).time := by
  dsimp only [dynDelete, dynQuery]
  split_ifs with hmem
  · have hkS : k ∈ S := ((hinv.mem_buckets_iff _ k).mp hmem).1
    refine ⟨?_, rfl⟩
    refine ⟨?_, hinv.peak_eq, (Finset.card_erase_le).trans hinv.card_le_peak,
      hinv.logCap_eq, ?_, ?_⟩
    · simp [hinv.size_eq, Finset.card_erase_of_mem hkS]
    · intro idx
      dsimp only
      by_cases hi : idx = hashBucket tbl.hlogCap b k
      · subst hi
        rw [Function.update_self]
        exact (hinv.buckets_nodup _).erase k
      · rw [Function.update_of_ne hi]
        exact hinv.buckets_nodup idx
    · intro idx x
      dsimp only
      by_cases hi : idx = hashBucket tbl.hlogCap b k
      · subst hi
        rw [Function.update_self, (hinv.buckets_nodup _).mem_erase_iff,
          hinv.mem_buckets_iff, Finset.mem_erase]
        tauto
      · rw [Function.update_of_ne hi, hinv.mem_buckets_iff, Finset.mem_erase]
        constructor
        · rintro ⟨hxS, hbx⟩
          exact ⟨⟨fun hxk ↦ hi (hbx.symm.trans (by rw [hxk])), hxS⟩, hbx⟩
        · rintro ⟨⟨_, hxS⟩, hbx⟩
          exact ⟨hxS, hbx⟩
  · have hkS : k ∉ S := fun h ↦ hmem ((hinv.mem_buckets_iff _ k).mpr ⟨h, rfl⟩)
    rw [Finset.erase_eq_of_notMem hkS]
    exact ⟨hinv, rfl⟩

/-! ### Algorithm 6 (`FastCover`) on `DynHashTable`: `O(n)` Expected Time & `O(s)` Extra Space -/

/-- One point-processing step of Algorithm 6 (`FastCover`, `main.tex:373-379`) backed by
`DynHashTable w₀`, metered in `TimeM ℕ`. -/
noncomputable def fastCoverDynStep {w₀ : ℕ} (enc : ℤ × ℤ → Fin (2 ^ w₀))
    (b : Fin (2 ^ (w₀ - 1))) (st : DynHashTable w₀ × List Point2) (p : Point2) :
    TimeM ℕ (DynHashTable w₀ × List Point2) :=
  let c := gridCell p
  let k := enc c
  let q := dynQuery b st.1 k
  if q.ret then
    ⟨st, q.time⟩
  else
    let ins := dynInsertNew b st.1 k
    ⟨(ins.ret, gridDiskCenter c :: st.2), q.time + ins.time⟩

/-- Execute Algorithm 6 (`FastCover`) over input list `P` using the dynamic doubling chained hash
table `DynHashTable w₀` with multiply-shift seed `b`. -/
noncomputable def fastCoverDynRun {w₀ : ℕ} (enc : ℤ × ℤ → Fin (2 ^ w₀))
    (b : Fin (2 ^ (w₀ - 1))) (P : List Point2) :
    TimeM ℕ (DynHashTable w₀ × List Point2) :=
  P.foldl (fun m p ↦ m >>= fun st ↦ fastCoverDynStep enc b st p) (pure (dynEmpty w₀, []))

private lemma fastCoverDynRun_inv {w₀ : ℕ} (hw₀ : 0 < w₀) (enc : ℤ × ℤ → Fin (2 ^ w₀))
    (P : List Point2) (hinj : Set.InjOn enc (fastCoverCells P.toFinset)) :
    ∀ (S0 : Finset (ℤ × ℤ)) (L0 : List Point2)
      (tblOf : Fin (2 ^ (w₀ - 1)) → DynHashTable w₀),
      (∀ c ∈ fastCoverCells P.toFinset, ∀ c' ∈ S0, enc c = enc c' → c = c') →
      Set.InjOn enc S0 →
      L0.Nodup →
      L0.toFinset = S0.image gridDiskCenter →
      (∀ b, DynHashInv b (S0.image enc) S0.card (tblOf b)) →
      let runOf := fun b ↦
        P.foldl (fun m p ↦ m >>= fun st ↦ fastCoverDynStep enc b st p) (pure (tblOf b, L0))
      (∀ b,
        let Sfinal := S0 ∪ fastCoverCells P.toFinset
        DynHashInv b (Sfinal.image enc) Sfinal.card (runOf b).ret.1 ∧
        (runOf b).ret.2.Nodup ∧
        (runOf b).ret.2.toFinset = Sfinal.image gridDiskCenter) ∧
      (∑ b : Fin (2 ^ (w₀ - 1)), (runOf b).time) +
          2 ^ (w₀ - 1) * rehashPotential (logCapOfPeak S0.card) ≤
        2 ^ (w₀ - 1) *
          (4 * P.length + ((S0 ∪ fastCoverCells P.toFinset).card - S0.card) +
            rehashPotential (logCapOfPeak (S0 ∪ fastCoverCells P.toFinset).card)) := by
  induction P with
  | nil =>
    intro S0 L0 tblOf _ _ hnd hL0 hinv
    refine ⟨fun b ↦ ?_, ?_⟩
    · simp only [List.foldl_nil, TimeM.ret_pure, List.toFinset_nil, fastCoverCells_empty,
        Finset.union_empty]
      exact ⟨hinv b, hnd, hL0⟩
    · simp only [List.foldl_nil, TimeM.time_pure, List.length_nil, List.toFinset_nil,
        fastCoverCells_empty, Finset.union_empty, Nat.sub_self, mul_zero, zero_add,
        Finset.sum_const_zero]
      exact le_rfl
  | cons p ps ih =>
    intro S0 L0 tblOf hcross hinjS0 hnd hL0 hinv
    have hps_sub : fastCoverCells ps.toFinset ⊆ fastCoverCells (p :: ps).toFinset := by
      intro c hc
      rw [List.toFinset_cons, fastCoverCells_insert]
      exact Finset.mem_insert_of_mem hc
    have hp_mem : gridCell p ∈ fastCoverCells (p :: ps).toFinset := by
      rw [List.toFinset_cons, fastCoverCells_insert]
      exact Finset.mem_insert_self _ _
    have hinj_ps : Set.InjOn enc (fastCoverCells ps.toFinset) := hinj.mono hps_sub
    have hfold_eq : ∀ b,
        (p :: ps).foldl (fun m q ↦ m >>= fun st ↦ fastCoverDynStep enc b st q)
          (pure (tblOf b, L0)) =
        let st1 := fastCoverDynStep enc b (tblOf b, L0) p
        let rest := ps.foldl (fun m q ↦ m >>= fun st ↦ fastCoverDynStep enc b st q) (pure st1.ret)
        ⟨rest.ret, st1.time + rest.time⟩ := by
      intro b
      simp only [List.foldl_cons, pure_bind]
      suffices hshift : ∀ (L : List Point2) (m : TimeM ℕ (DynHashTable w₀ × List Point2)),
          L.foldl (fun acc q ↦ acc >>= fun st ↦ fastCoverDynStep enc b st q) m =
          let rest := L.foldl (fun acc q ↦ acc >>= fun st ↦ fastCoverDynStep enc b st q)
            (pure m.ret)
          ⟨rest.ret, m.time + rest.time⟩ by
        exact hshift ps (fastCoverDynStep enc b (tblOf b, L0) p)
      intro L
      induction L with
      | nil =>
        intro m
        cases m
        simp
      | cons q qs ihL =>
        intro m
        simp only [List.foldl_cons]
        rw [ihL (m >>= fun st ↦ fastCoverDynStep enc b st q),
          ihL ((pure m.ret : TimeM ℕ _) >>= fun st ↦ fastCoverDynStep enc b st q)]
        simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure, zero_add]
        ext <;> simp [Nat.add_assoc]
    have hq_time : ∑ b : Fin (2 ^ (w₀ - 1)), (dynQuery b (tblOf b) (enc (gridCell p))).time ≤
        4 * 2 ^ (w₀ - 1) :=
      sum_dynQuery_time_le hw₀ tblOf hinv (enc (gridCell p))
    have hmem_iff : enc (gridCell p) ∈ S0.image enc ↔ gridCell p ∈ S0 := by
      constructor
      · intro h
        rcases Finset.mem_image.mp h with ⟨c', hc', heq⟩
        have := hcross (gridCell p) hp_mem c' hc' heq.symm
        rwa [this]
      · intro h
        exact Finset.mem_image_of_mem enc h
    have hunion_eq : S0 ∪ fastCoverCells (p :: ps).toFinset =
        insert (gridCell p) S0 ∪ fastCoverCells ps.toFinset := by
      rw [List.toFinset_cons, fastCoverCells_insert]
      ext c
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    by_cases hpS0 : gridCell p ∈ S0
    · have hstep_eq : ∀ b,
          fastCoverDynStep enc b (tblOf b, L0) p =
            ⟨(tblOf b, L0), (dynQuery b (tblOf b) (enc (gridCell p))).time⟩ := by
        intro b
        dsimp only [fastCoverDynStep]
        have hret : (dynQuery b (tblOf b) (enc (gridCell p))).ret = true := by
          rw [dynQuery_ret (hinv b), decide_eq_true_iff, hmem_iff]
          exact hpS0
        simp [hret]
      have hrec := ih hinj_ps S0 L0 tblOf
        (fun c hc c' hc' heq ↦ hcross c (hps_sub hc) c' hc' heq) hinjS0 hnd hL0 hinv
      have hS_eq : S0 ∪ fastCoverCells (p :: ps).toFinset = S0 ∪ fastCoverCells ps.toFinset := by
        rw [hunion_eq, Finset.insert_eq_of_mem hpS0]
      refine ⟨fun b ↦ ?_, ?_⟩
      · dsimp only
        rw [hfold_eq b, hstep_eq b, hS_eq]
        exact hrec.1 b
      · have hsum_eq :
            (∑ b : Fin (2 ^ (w₀ - 1)),
              ((p :: ps).foldl (fun m q ↦ m >>= fun st ↦ fastCoverDynStep enc b st q)
                (pure (tblOf b, L0))).time) =
            (∑ b : Fin (2 ^ (w₀ - 1)), (dynQuery b (tblOf b) (enc (gridCell p))).time) +
            (∑ b : Fin (2 ^ (w₀ - 1)),
              (ps.foldl (fun m q ↦ m >>= fun st ↦ fastCoverDynStep enc b st q)
                (pure (tblOf b, L0))).time) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun b _ ↦ ?_)
          rw [hfold_eq b, hstep_eq b]
        rw [hsum_eq, hS_eq, List.length_cons]
        have hrec_time := hrec.2
        linarith
    · have hnotmem : enc (gridCell p) ∉ S0.image enc := fun h ↦ hpS0 (hmem_iff.mp h)
      let S1 : Finset (ℤ × ℤ) := insert (gridCell p) S0
      let L1 : List Point2 := gridDiskCenter (gridCell p) :: L0
      let tbl1 : Fin (2 ^ (w₀ - 1)) → DynHashTable w₀ :=
        fun b ↦ (dynInsertNew b (tblOf b) (enc (gridCell p))).ret
      have hinjS1 : Set.InjOn enc S1 := by
        intro c₁ hc₁ c₂ hc₂ heq
        simp only [S1, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hc₁ hc₂
        rcases hc₁ with rfl | hc₁ <;> rcases hc₂ with rfl | hc₂
        · rfl
        · exact hcross (gridCell p) hp_mem c₂ hc₂ heq
        · exact (hcross (gridCell p) hp_mem c₁ hc₁ heq.symm).symm
        · exact hinjS0 hc₁ hc₂ heq
      have hcross1 : ∀ c ∈ fastCoverCells ps.toFinset, ∀ c' ∈ S1, enc c = enc c' → c = c' := by
        intro c hc c' hc' heq
        rcases Finset.mem_insert.mp hc' with rfl | hc'
        · exact hinj (hps_sub hc) hp_mem heq
        · exact hcross c (hps_sub hc) c' hc' heq
      have hnd1 : L1.Nodup := by
        rw [List.nodup_cons]
        refine ⟨fun hcontra ↦ hpS0 ?_, hnd⟩
        have hmemL : gridDiskCenter (gridCell p) ∈ L0.toFinset := List.mem_toFinset.mpr hcontra
        rw [hL0] at hmemL
        rcases Finset.mem_image.mp hmemL with ⟨c, hc, hceq⟩
        rwa [gridDiskCenter_injective hceq] at hc
      have hL1 : L1.toFinset = S1.image gridDiskCenter := by
        rw [List.toFinset_cons, hL0, Finset.image_insert]
      have hcardS1 : S1.card = S0.card + 1 := Finset.card_insert_of_notMem hpS0
      have hcard_img : (S0.image enc).card = S0.card := Finset.card_image_of_injOn hinjS0
      have hinv1 : ∀ b, DynHashInv b (S1.image enc) S1.card (tbl1 b) := by
        intro b
        have hins := (dynInsertNew_spec (hinv b) hnotmem).1
        rw [hcard_img] at hins
        have hmax : max S0.card (S0.card + 1) = S0.card + 1 := by omega
        rw [hmax, ← hcardS1] at hins
        simpa only [S1, Finset.image_insert] using hins
      have hins_time : ∀ b,
          (dynInsertNew b (tblOf b) (enc (gridCell p))).time +
            rehashPotential (logCapOfPeak S0.card) =
          1 + rehashPotential (logCapOfPeak S1.card) := by
        intro b
        have ht := (dynInsertNew_spec (hinv b) hnotmem).2
        rw [(hinv b).logCap_eq, (hinv1 b).logCap_eq] at ht
        exact ht
      have hstep_eq : ∀ b,
          fastCoverDynStep enc b (tblOf b, L0) p =
            ⟨(tbl1 b, L1),
              (dynQuery b (tblOf b) (enc (gridCell p))).time +
                (dynInsertNew b (tblOf b) (enc (gridCell p))).time⟩ := by
        intro b
        dsimp only [fastCoverDynStep, tbl1, L1]
        have hret : (dynQuery b (tblOf b) (enc (gridCell p))).ret = false := by
          rw [dynQuery_ret (hinv b), decide_eq_false_iff_not]
          exact hnotmem
        simp [hret]
      have hrec := ih hinj_ps S1 L1 tbl1 hcross1 hinjS1 hnd1 hL1 hinv1
      refine ⟨fun b ↦ ?_, ?_⟩
      · dsimp only
        rw [hfold_eq b, hstep_eq b, hunion_eq]
        exact hrec.1 b
      · have hsum_eq :
            (∑ b : Fin (2 ^ (w₀ - 1)),
              ((p :: ps).foldl (fun m q ↦ m >>= fun st ↦ fastCoverDynStep enc b st q)
                (pure (tblOf b, L0))).time) =
            (∑ b : Fin (2 ^ (w₀ - 1)), (dynQuery b (tblOf b) (enc (gridCell p))).time) +
            (∑ b : Fin (2 ^ (w₀ - 1)), (dynInsertNew b (tblOf b) (enc (gridCell p))).time) +
            (∑ b : Fin (2 ^ (w₀ - 1)),
              (ps.foldl (fun m q ↦ m >>= fun st ↦ fastCoverDynStep enc b st q)
                (pure (tbl1 b, L1))).time) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun b _ ↦ ?_)
          rw [hfold_eq b, hstep_eq b]
        have hsum_ins :
            (∑ b : Fin (2 ^ (w₀ - 1)), (dynInsertNew b (tblOf b) (enc (gridCell p))).time) +
              2 ^ (w₀ - 1) * rehashPotential (logCapOfPeak S0.card) =
            2 ^ (w₀ - 1) * (1 + rehashPotential (logCapOfPeak S1.card)) := by
          have h1 :
              ∑ b : Fin (2 ^ (w₀ - 1)),
                ((dynInsertNew b (tblOf b) (enc (gridCell p))).time +
                  rehashPotential (logCapOfPeak S0.card)) =
              ∑ _b : Fin (2 ^ (w₀ - 1)), (1 + rehashPotential (logCapOfPeak S1.card)) :=
            Finset.sum_congr rfl (fun b _ ↦ hins_time b)
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul] at h1
          rw [← mul_add] at h1
          exact h1
        have hcard_le_final : S1.card ≤ (S1 ∪ fastCoverCells ps.toFinset).card :=
          Finset.card_le_card Finset.subset_union_left
        have hsub_eq : 1 + ((S1 ∪ fastCoverCells ps.toFinset).card - S1.card) =
            (S1 ∪ fastCoverCells ps.toFinset).card - S0.card := by omega
        rw [hsum_eq, hunion_eq, List.length_cons]
        have hrec_time := hrec.2
        have hmul_sub : 2 ^ (w₀ - 1) *
            (1 + ((S1 ∪ fastCoverCells ps.toFinset).card - S1.card)) =
            2 ^ (w₀ - 1) * ((S1 ∪ fastCoverCells ps.toFinset).card - S0.card) := by
          rw [hsub_eq]
        linarith

/-- Correctness of `fastCoverDynRun`: for every seed `b`, it outputs a duplicate-free list equal
to `fastCover P.toFinset` of exact length `(fastCover P.toFinset).card`. -/
theorem fastCoverDynRun_correct {w₀ : ℕ} (hw₀ : 0 < w₀) (enc : ℤ × ℤ → Fin (2 ^ w₀))
    (P : List Point2) (hinj : Set.InjOn enc (fastCoverCells P.toFinset))
    (b : Fin (2 ^ (w₀ - 1))) :
    let centers := (fastCoverDynRun enc b P).ret.2
    centers.Nodup ∧
    centers.toFinset = fastCover P.toFinset ∧
    centers.length = (fastCover P.toFinset).card := by
  have h := (fastCoverDynRun_inv hw₀ enc P hinj ∅ [] (fun _ ↦ dynEmpty w₀)
    (fun _ _ _ hc ↦ absurd hc (Finset.notMem_empty _)) (by simp)
    List.nodup_nil (by simp) (fun b ↦ by simpa using dynHashInv_empty b)).1 b
  simp only [Finset.empty_union] at h
  have hto : (fastCoverDynRun enc b P).ret.2.toFinset = fastCover P.toFinset := by
    ext q
    rw [mem_fastCover_iff]
    simpa [fastCoverDynRun] using congrArg (fun S ↦ q ∈ S) h.2.2
  have hnd : (fastCoverDynRun enc b P).ret.2.Nodup := h.2.1
  refine ⟨hnd, hto, ?_⟩
  rw [← List.toFinset_card_of_nodup hnd, hto]

/-- **Theorem 1 (`O(s)` Extra Space, `main.tex:387, 424`)**: without knowing `s` in advance,
`FastCover` backed by `DynHashTable` uses at most `3 * s + 1` extra space for every seed `b`,
where `s = (fastCover P.toFinset).card`. -/
theorem fastCoverDynRun_space_le {w₀ : ℕ} (hw₀ : 0 < w₀) (enc : ℤ × ℤ → Fin (2 ^ w₀))
    (P : List Point2) (hinj : Set.InjOn enc (fastCoverCells P.toFinset))
    (b : Fin (2 ^ (w₀ - 1))) :
    dynSpace (fastCoverDynRun enc b P).ret.1 ≤ 3 * (fastCover P.toFinset).card + 1 := by
  have h := (fastCoverDynRun_inv hw₀ enc P hinj ∅ [] (fun _ ↦ dynEmpty w₀)
    (fun _ _ _ hc ↦ absurd hc (Finset.notMem_empty _)) (by simp)
    List.nodup_nil (by simp) (fun b ↦ by simpa using dynHashInv_empty b)).1 b
  simp only [Finset.empty_union] at h
  rw [fastCover_card_eq_cells_card]
  exact dynSpace_le_of_inv h.1

/-- **Theorem 1 (`O(n)` Expected Time, `main.tex:387, 424`)**: under a uniform multiply-shift
seed, the expected running time of `fastCoverDynRun` on `P` is at most
`4 * P.length + 7 * s ≤ 11 * P.length`, where `s = (fastCover P.toFinset).card`. -/
theorem fastCoverDynRun_expected_time_le {w₀ : ℕ} (hw₀ : 0 < w₀) (enc : ℤ × ℤ → Fin (2 ^ w₀))
    (P : List Point2) (hinj : Set.InjOn enc (fastCoverCells P.toFinset)) :
    (∑ b : Fin (2 ^ (w₀ - 1)),
      ((PMF.uniformOfFintype (Fin (2 ^ (w₀ - 1))) b).toReal) *
        ((fastCoverDynRun enc b P).time : ℝ)) ≤
      4 * (P.length : ℝ) + 7 * ((fastCover P.toFinset).card : ℝ) ∧
    (∑ b : Fin (2 ^ (w₀ - 1)),
      ((PMF.uniformOfFintype (Fin (2 ^ (w₀ - 1))) b).toReal) *
        ((fastCoverDynRun enc b P).time : ℝ)) ≤ 11 * (P.length : ℝ) := by
  have h := (fastCoverDynRun_inv hw₀ enc P hinj ∅ [] (fun _ ↦ dynEmpty w₀)
    (fun _ _ _ hc ↦ absurd hc (Finset.notMem_empty _)) (by simp)
    List.nodup_nil (by simp) (fun b ↦ by simpa using dynHashInv_empty b)).2
  simp only [Finset.empty_union, Finset.card_empty, logCapOfPeak_zero, rehashPotential,
    pow_zero, Nat.sub_self, mul_zero, add_zero, Nat.sub_zero] at h
  set s := (fastCoverCells P.toFinset).card
  have hreh : 3 * (2 ^ logCapOfPeak s - 1) ≤ 6 * s := by
    by_cases hs : s = 0
    · rw [hs]; simp [logCapOfPeak_zero]
    · have := pow_logCapOfPeak_le_two_mul s (by omega)
      omega
  have hnat : ∑ b : Fin (2 ^ (w₀ - 1)), (fastCoverDynRun enc b P).time ≤
      2 ^ (w₀ - 1) * (4 * P.length + 7 * s) := by
    calc ∑ b : Fin (2 ^ (w₀ - 1)), (fastCoverDynRun enc b P).time
        ≤ 2 ^ (w₀ - 1) * (4 * P.length + s + 3 * (2 ^ logCapOfPeak s - 1)) := h
      _ ≤ 2 ^ (w₀ - 1) * (4 * P.length + 7 * s) := Nat.mul_le_mul_left _ (by omega)
  have hpos : (0 : ℝ) < (2 ^ (w₀ - 1) : ℕ) := by positivity
  have hpmf : ∀ b : Fin (2 ^ (w₀ - 1)),
      (PMF.uniformOfFintype (Fin (2 ^ (w₀ - 1))) b).toReal = ((2 ^ (w₀ - 1) : ℕ) : ℝ)⁻¹ := by
    intro b
    simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
  have hreal : (∑ b : Fin (2 ^ (w₀ - 1)), ((fastCoverDynRun enc b P).time : ℝ)) ≤
      ((2 ^ (w₀ - 1) : ℕ) : ℝ) * (4 * (P.length : ℝ) + 7 * (s : ℝ)) := by
    exact_mod_cast hnat
  have hbound1 :
      (∑ b : Fin (2 ^ (w₀ - 1)),
        ((PMF.uniformOfFintype (Fin (2 ^ (w₀ - 1))) b).toReal) *
          ((fastCoverDynRun enc b P).time : ℝ)) ≤
        4 * (P.length : ℝ) + 7 * ((fastCover P.toFinset).card : ℝ) := by
    simp_rw [hpmf, ← Finset.mul_sum]
    rw [fastCover_card_eq_cells_card]
    calc ((2 ^ (w₀ - 1) : ℕ) : ℝ)⁻¹ *
          ∑ b : Fin (2 ^ (w₀ - 1)), ((fastCoverDynRun enc b P).time : ℝ)
        ≤ ((2 ^ (w₀ - 1) : ℕ) : ℝ)⁻¹ *
            (((2 ^ (w₀ - 1) : ℕ) : ℝ) * (4 * (P.length : ℝ) + 7 * (s : ℝ))) := by gcongr
      _ = 4 * (P.length : ℝ) + 7 * (s : ℝ) := by field_simp [ne_of_gt hpos]
  have hs_le_n : (fastCover P.toFinset).card ≤ P.length := by
    calc (fastCover P.toFinset).card ≤ P.toFinset.card := fastCover_card_le_card P.toFinset
      _ ≤ P.length := List.toFinset_card_le P
  have hs_le_n_real : ((fastCover P.toFinset).card : ℝ) ≤ (P.length : ℝ) := by
    exact_mod_cast hs_le_n
  exact ⟨hbound1, by linarith⟩

/-- Every finite pointset `P` admits a concrete word width `w₀ > 0` and an injective cell-key
encoding `enc : ℤ × ℤ → Fin (2 ^ w₀)` on `fastCoverCells P.toFinset`. -/
theorem exists_cellEncoding (P : List Point2) :
    ∃ (w₀ : ℕ) (enc : ℤ × ℤ → Fin (2 ^ w₀)),
      0 < w₀ ∧ Set.InjOn enc (fastCoverCells P.toFinset) := by
  let encNat : ℤ × ℤ → ℕ := fun c ↦ Nat.pair (Equiv.intEquivNat c.1) (Equiv.intEquivNat c.2)
  have hencNat_inj : Function.Injective encNat := by
    intro a b hab
    have hp := congrArg Nat.unpair hab
    simp only [encNat, Nat.unpair_pair, Prod.mk.injEq] at hp
    exact Prod.ext (Equiv.intEquivNat.injective hp.1) (Equiv.intEquivNat.injective hp.2)
  let M := (fastCoverCells P.toFinset).sup encNat
  let w₀ := max 1 (Nat.clog 2 (M + 1))
  have hw₀ : 0 < w₀ := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hMlt : M < 2 ^ w₀ := by
    have h1 : M + 1 ≤ 2 ^ Nat.clog 2 (M + 1) := Nat.le_pow_clog (by norm_num) (M + 1)
    have h2 : 2 ^ Nat.clog 2 (M + 1) ≤ 2 ^ w₀ :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    omega
  let enc : ℤ × ℤ → Fin (2 ^ w₀) := fun c ↦
    if h : encNat c < 2 ^ w₀ then ⟨encNat c, h⟩ else ⟨0, Nat.two_pow_pos w₀⟩
  refine ⟨w₀, enc, hw₀, ?_⟩
  intro c₁ hc₁ c₂ hc₂ heq
  have h1 : encNat c₁ < 2 ^ w₀ := Nat.lt_of_le_of_lt (Finset.le_sup (f := encNat) hc₁) hMlt
  have h2 : encNat c₂ < 2 ^ w₀ := Nat.lt_of_le_of_lt (Finset.le_sup (f := encNat) hc₂) hMlt
  simp only [enc, h1, h2, ↓reduceDIte] at heq
  exact hencNat_inj (Fin.mk.inj heq)

/-! ### Direct WordRAM Instantiation (`CslibFrontier` `ChainedHash`) -/

/-- Deterministic oblivious dictionary operation sequence generated by Algorithm 6 (`FastCover`,
`main.tex:373-379`): one `.query` per point and one `.insert` per newly occupied grid cell. -/
noncomputable def fastCoverDictOpsStep {U : ℕ} (enc : ℤ × ℤ → Fin U)
    (st : Finset (Fin U) × List (Dictionary.Op U)) (p : Point2) :
    Finset (Fin U) × List (Dictionary.Op U) :=
  let k := enc (gridCell p)
  if k ∈ st.1 then
    (st.1, st.2 ++ [.query k])
  else
    (insert k st.1, st.2 ++ [.query k, .insert k 0])

/-- The full oblivious dictionary operation sequence produced by Algorithm 6 on input `P`. -/
noncomputable def fastCoverDictOps {U : ℕ} (enc : ℤ × ℤ → Fin U) (P : List Point2) :
    List (Dictionary.Op U) :=
  (P.foldl (fastCoverDictOpsStep enc) (∅, [])).2

private lemma fastCoverDictOps_props {U n_max : ℕ} (enc : ℤ × ℤ → Fin U) (P : List Point2) :
    ∀ (s : Dictionary.State U) (ops0 : List (Dictionary.Op U)),
      ((Dictionary.dom s) ∪ (fastCoverCells P.toFinset).image enc).card ≤ n_max →
      let res := P.foldl (fastCoverDictOpsStep enc) (Dictionary.dom s, ops0)
      let added := res.2.drop ops0.length
      res.1 = Dictionary.dom s ∪ (fastCoverCells P.toFinset).image enc ∧
      res.2 = ops0 ++ added ∧
      added.length = P.length + (res.1.card - (Dictionary.dom s).card) ∧
      (Dictionary.spec U 1 n_max).ValidHistory s added ∧
      Dictionary.dom ((Dictionary.spec U 1 n_max).run s added).1 = res.1 := by
  induction P with
  | nil =>
    intro s ops0 _
    simp
  | cons p ps ih =>
    intro s ops0 hcap
    let k := enc (gridCell p)
    have hunion : Dictionary.dom s ∪ (fastCoverCells (p :: ps).toFinset).image enc =
        insert k (Dictionary.dom s) ∪ (fastCoverCells ps.toFinset).image enc := by
      rw [List.toFinset_cons, fastCoverCells_insert, Finset.image_insert]
      ext x
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    by_cases hk : k ∈ Dictionary.dom s
    · have hstep : fastCoverDictOpsStep enc (Dictionary.dom s, ops0) p =
          (Dictionary.dom s, ops0 ++ [.query k]) := by
        simp [fastCoverDictOpsStep, k, hk]
      have hcap' : (Dictionary.dom s ∪ (fastCoverCells ps.toFinset).image enc).card ≤ n_max := by
        rwa [hunion, Finset.insert_eq_of_mem hk] at hcap
      have hrec := ih s (ops0 ++ [.query k]) hcap'
      rcases hrec with ⟨h1, h2, hlen, hvh, hdom⟩
      have hfold : (p :: ps).foldl (fastCoverDictOpsStep enc) (Dictionary.dom s, ops0) =
          ps.foldl (fastCoverDictOpsStep enc) (Dictionary.dom s, ops0 ++ [.query k]) := by
        rw [List.foldl_cons, hstep]
      rw [hfold]
      set res := ps.foldl (fastCoverDictOpsStep enc) (Dictionary.dom s, ops0 ++ [.query k])
      set tail := res.2.drop (ops0 ++ [Dictionary.Op.query k]).length
      have hdrop : res.2.drop ops0.length = .query k :: tail := by
        rw [h2, List.append_assoc, List.drop_left]
        rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [h1, hunion, Finset.insert_eq_of_mem hk]
      · rw [hdrop, h2, List.append_assoc]; rfl
      · rw [hdrop, List.length_cons, hlen, List.length_cons]
        omega
      · rw [hdrop]
        exact ⟨trivial, hvh⟩
      · rw [hdrop]
        simpa [Cslib.DataStructure.StateTransitionSpec.run] using hdom
    · let s₁ : Dictionary.State U := Function.update s k (some 0)
      have hdom1 : Dictionary.dom s₁ = insert k (Dictionary.dom s) := Dictionary.dom_insert s k 0
      have hstep : fastCoverDictOpsStep enc (Dictionary.dom s, ops0) p =
          (Dictionary.dom s₁, ops0 ++ [.query k, .insert k 0]) := by
        simp [fastCoverDictOpsStep, k, hk, hdom1]
      have hcap' : (Dictionary.dom s₁ ∪ (fastCoverCells ps.toFinset).image enc).card ≤ n_max := by
        rw [hdom1, ← hunion]
        exact hcap
      have hlt_nmax : (Dictionary.dom s).card < n_max := by
        have hlt1 : (Dictionary.dom s).card < (insert k (Dictionary.dom s)).card := by
          rw [Finset.card_insert_of_notMem hk]; omega
        have hle2 : (insert k (Dictionary.dom s)).card ≤ n_max := by
          calc (insert k (Dictionary.dom s)).card
              ≤ (Dictionary.dom s₁ ∪ (fastCoverCells ps.toFinset).image enc).card := by
                rw [hdom1]; exact Finset.card_le_card Finset.subset_union_left
            _ ≤ n_max := hcap'
        omega
      have hrec := ih s₁ (ops0 ++ [.query k, .insert k 0]) hcap'
      rcases hrec with ⟨h1, h2, hlen, hvh, hdom⟩
      have hfold : (p :: ps).foldl (fastCoverDictOpsStep enc) (Dictionary.dom s, ops0) =
          ps.foldl (fastCoverDictOpsStep enc)
            (Dictionary.dom s₁, ops0 ++ [.query k, .insert k 0]) := by
        rw [List.foldl_cons, hstep]
      rw [hfold]
      set res := ps.foldl (fastCoverDictOpsStep enc)
        (Dictionary.dom s₁, ops0 ++ [.query k, .insert k 0])
      set tail := res.2.drop (ops0 ++ [Dictionary.Op.query k, Dictionary.Op.insert k 0]).length
      have hdrop : res.2.drop ops0.length = .query k :: .insert k 0 :: tail := by
        rw [h2, List.append_assoc, List.drop_left]
        rfl
      have hcard_s1 : (Dictionary.dom s₁).card = (Dictionary.dom s).card + 1 := by
        rw [hdom1, Finset.card_insert_of_notMem hk]
      have hcard_le : (Dictionary.dom s₁).card ≤ res.1.card := by
        rw [h1]
        exact Finset.card_le_card Finset.subset_union_left
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [h1, hdom1, ← hunion]
      · rw [hdrop, h2, List.append_assoc]; rfl
      · rw [hdrop, List.length_cons, List.length_cons, hlen, List.length_cons]
        omega
      · rw [hdrop]
        exact ⟨trivial, ⟨⟨Or.inl hlt_nmax, Nat.zero_lt_one⟩, hvh⟩⟩
      · rw [hdrop]
        simpa [Cslib.DataStructure.StateTransitionSpec.run, s₁] using hdom

/-- **WordRAM Machine-Level Complexity of `FastCover` (`main.tex:387, 424`)**: executing Algorithm
6's oblivious dictionary operation trace on `CslibFrontier`'s verified randomized chained hash
table (`ChainedHash.impl`) uses `≤ 5 * s + 8 = O(s)` WordRAM words of space and
`≤ 16 + 73 * (n + s) ≤ 16 + 146 * n = O(n)` expected WordRAM instructions, ending in a state
representing the exact `FastCover` cell set. -/
theorem fastCover_wordRAM_expected_time_space
    {U w base : ℕ} (enc : ℤ × ℤ → Fin U) (P : List Point2)
    (hinj : Set.InjOn enc (fastCoverCells P.toFinset))
    (hw : 2 * ChainedHash.hashBits U (fastCover P.toFinset).card ≤ w)
    (hS : Fits w (base + ChainedHash.space (fastCover P.toFinset).card))
    (hV : Fits w 1)
    {x : Data ChainedHash.rHash}
    (hx : x.Bounded w) (hfr : x.regs ChainedHash.Reg.frontierReg = base)
    (hz : ∀ a ∈ (Block.mk base
      (ChainedHash.space (fastCover P.toFinset).card)).footprint, x.mem a = 0) :
    let s := (fastCover P.toFinset).card
    let ops := fastCoverDictOps enc P
    let C := ChainedHash.impl U 1 s w base hw hS hV
    ChainedHash.space s ≤ 5 * s + 8 ∧
    Dictionary.dom ((Dictionary.spec U 1 s).run (Dictionary.empty U) ops).1 =
      (fastCoverCells P.toFinset).image enc ∧
    ∃ (ν₀ ν_final : PMF (C.Seed × Data ChainedHash.rHash))
      (T_ops : ENNReal),
      ExecCodeDist w (ChainedHash.subroutineCode U s).initFresh
        x (ν₀.map Prod.snd) C.initTime ∧
      C.ExecStepsOfFn (Dictionary.empty U) ops ν₀ ν_final T_ops ∧
      (∀ θ, (ν_final.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw θ) ∧
      (∀ p ∈ ν_final.support,
        C.rep p.1 ((Dictionary.spec U 1 s).run (Dictionary.empty U) ops).1 p.2) ∧
      C.initTime + T_ops ≤ 16 + ((73 * (P.length + s) : ℕ) : ENNReal) ∧
      C.initTime + T_ops ≤ 16 + ((146 * P.length : ℕ) : ENNReal) := by
  intro s ops C
  have hs_eq : ((fastCoverCells P.toFinset).image enc).card = s := by
    rw [Finset.card_image_of_injOn hinj, ← fastCover_card_eq_cells_card]
  have hprops := fastCoverDictOps_props (n_max := s) enc P (Dictionary.empty U) [] (by
    rw [Dictionary.dom_empty, Finset.empty_union, hs_eq])
  simp only [Dictionary.dom_empty, Finset.empty_union, List.length_nil, List.drop_zero,
    List.nil_append, Finset.card_empty, Nat.sub_zero] at hprops
  rcases hprops with ⟨h1, _, hlen, hvh, hdom⟩
  have hlen' : ops.length = P.length + s := by
    change (P.foldl (fastCoverDictOpsStep enc) (∅, [])).2.length = P.length + s
    rw [hlen, h1, hs_eq]
  have hdom' : Dictionary.dom ((Dictionary.spec U 1 s).run (Dictionary.empty U) ops).1 =
      (fastCoverCells P.toFinset).image enc := by
    change Dictionary.dom ((Dictionary.spec U 1 s).run (Dictionary.empty U)
      (P.foldl (fastCoverDictOpsStep enc) (∅, [])).2).1 = _
    rw [hdom, h1]
  have hvh' : (Dictionary.spec U 1 s).ValidHistory (Dictionary.empty U) ops := by
    change (Dictionary.spec U 1 s).ValidHistory (Dictionary.empty U)
      (P.foldl (fastCoverDictOpsStep enc) (∅, [])).2
    exact hvh
  obtain ⟨ν₀, ν_final, T_ops, hinit, hsteps, hseed, hrep, hbound⟩ :=
    ChainedHash.seq_expected_amortized U 1 s w base hw hS hV ops hx hfr hz hvh'
  have hs_le_n : s ≤ P.length := by
    calc s ≤ P.toFinset.card := fastCover_card_le_card P.toFinset
      _ ≤ P.length := List.toFinset_card_le P
  have hbound1 : C.initTime + T_ops ≤ 16 + ((73 * (P.length + s) : ℕ) : ENNReal) := by
    simpa [ChainedHash.chargeVal, hlen'] using hbound
  have hbound2 : C.initTime + T_ops ≤ 16 + ((146 * P.length : ℕ) : ENNReal) := by
    refine hbound1.trans (add_le_add le_rfl ?_)
    exact Nat.cast_le.mpr (by omega)
  exact ⟨ChainedHash.space_le s, hdom', ν₀, ν_final, T_ops, hinit, hsteps, hseed, hrep,
    hbound1, hbound2⟩

/-! ### Remark (`main.tex:441`): Worst-Case `O(n)` Time via a Known Bounding-Box Matrix -/

/-- A known bounding box `[iMin, iMin + width) × [jMin, jMin + height)` of grid-cell indices
covering every point in `P`. -/
structure CellBox (P : List Point2) where
  /-- Minimum horizontal cell index. -/
  iMin : ℤ
  /-- Minimum vertical cell index. -/
  jMin : ℤ
  /-- Number of horizontal cell columns. -/
  width : ℕ
  /-- Number of vertical cell rows. -/
  height : ℕ
  /-- Horizontal cell containment for every point in `P`. -/
  hx : ∀ p ∈ P, iMin ≤ (gridCell p).1 ∧ (gridCell p).1 < iMin + width
  /-- Vertical cell containment for every point in `P`. -/
  hy : ∀ p ∈ P, jMin ≤ (gridCell p).2 ∧ (gridCell p).2 < jMin + height

/-- Map an integer cell `(i, j)` inside `box` to its matrix coordinate
`(Fin width × Fin height)`. -/
def cellToMatrixIdx {P : List Point2} (box : CellBox P) (c : ℤ × ℤ) :
    Option (Fin box.width × Fin box.height) :=
  if h : box.iMin ≤ c.1 ∧ c.1 < box.iMin + box.width ∧
      box.jMin ≤ c.2 ∧ c.2 < box.jMin + box.height then
    some (⟨(c.1 - box.iMin).toNat, by omega⟩, ⟨(c.2 - box.jMin).toNat, by omega⟩)
  else none

/-- State of matrix-backed `FastCover` using Aho–Hopcroft–Ullman constant-time tracking over
arbitrary uninitialized `width × height` matrix memory (`main.tex:441`). -/
structure MatrixState {P : List Point2} (box : CellBox P) where
  /-- `width × height` stamp matrix mapping cell coordinates to indices in `back`. -/
  stamp : Fin box.width × Fin box.height → ℕ
  /-- Auxiliary back-pointer array verifying whether `stamp idx` is valid (not stale garbage). -/
  back : ℕ → Fin box.width × Fin box.height
  /-- Number of initialized entries (distinct occupied cells) recorded so far. -/
  count : ℕ
  /-- Accumulated list of placed grid-disk centers. -/
  centers : List Point2

/-- Single deterministic step of matrix-backed `FastCover` (`main.tex:441`), costing `1` read of
`stamp idx`, `+ 1` read of `back k` when `k < st.count`, and `+ 2` writes (`stamp` and `back`)
when inserting a newly occupied cell. -/
noncomputable def fastCoverMatrixStep {P : List Point2} (box : CellBox P)
    (st : MatrixState box) (p : Point2) : TimeM ℕ (MatrixState box) :=
  let c := gridCell p
  match cellToMatrixIdx box c with
  | none => ⟨st, 1⟩
  | some idx =>
    let k := st.stamp idx
    if k < st.count then
      if st.back k == idx then
        ⟨st, 2⟩
      else
        let st' : MatrixState box :=
          { stamp := Function.update st.stamp idx st.count
            back := Function.update st.back st.count idx
            count := st.count + 1
            centers := gridDiskCenter c :: st.centers }
        ⟨st', 4⟩
    else
      let st' : MatrixState box :=
        { stamp := Function.update st.stamp idx st.count
          back := Function.update st.back st.count idx
          count := st.count + 1
          centers := gridDiskCenter c :: st.centers }
      ⟨st', 3⟩

/-- Matrix-backed deterministic `FastCover` (`main.tex:441`) starting from arbitrary uninitialized
`width × height` matrix `initStamp` and back-pointer array `initBack`, paying `1` step to
initialize `count := 0` and running in worst-case `O(n)` deterministic time. -/
noncomputable def fastCoverMatrixRun {P : List Point2} (box : CellBox P)
    (initStamp : Fin box.width × Fin box.height → ℕ)
    (initBack : ℕ → Fin box.width × Fin box.height) :
    TimeM ℕ (MatrixState box) :=
  P.foldl (fun m p ↦ m >>= fun st ↦ fastCoverMatrixStep box st p)
    ⟨{ stamp := initStamp, back := initBack, count := 0, centers := [] }, 1⟩

/-- **Remark (`main.tex:441`, Worst-Case `O(n)` Matrix Implementation)**: when a grid bounding box
is known in advance, `FastCover` runs deterministically from arbitrary uninitialized
`width × height` matrix memory in worst-case time
`≤ 1 + 2 * P.length + 2 * (fastCover P.toFinset).card ≤ 1 + 4 * P.length`, producing the exact
duplicate-free cover `fastCover P.toFinset`. -/
theorem fastCoverMatrixRun_correct_and_time {P : List Point2} (box : CellBox P)
    (initStamp : Fin box.width × Fin box.height → ℕ)
    (initBack : ℕ → Fin box.width × Fin box.height) :
    let res := fastCoverMatrixRun box initStamp initBack
    res.ret.centers.Nodup ∧
    res.ret.centers.toFinset = fastCover P.toFinset ∧
    res.ret.count = (fastCover P.toFinset).card ∧
    res.time ≤ 1 + 2 * P.length + 2 * (fastCover P.toFinset).card ∧
    res.time ≤ 1 + 4 * P.length := by
  have hidx_some : ∀ p ∈ P, ∃ idx, cellToMatrixIdx box (gridCell p) = some idx := fun p hp ↦ by
    have hx := box.hx p hp
    have hy := box.hy p hp
    refine ⟨(⟨((gridCell p).1 - box.iMin).toNat, by omega⟩,
      ⟨((gridCell p).2 - box.jMin).toNat, by omega⟩), ?_⟩
    simp only [cellToMatrixIdx, hx.1, hx.2, hy.1, hy.2, and_self, ↓reduceDIte]
  have hidx_inj : ∀ c₁ c₂ idx,
      cellToMatrixIdx box c₁ = some idx → cellToMatrixIdx box c₂ = some idx → c₁ = c₂ := by
    intro c₁ c₂ idx h1 h2
    dsimp only [cellToMatrixIdx] at h1 h2
    split_ifs at h1 with hc1
    split_ifs at h2 with hc2
    have hpair := Option.some.inj (h1.trans h2.symm)
    simp only [Prod.mk.injEq, Fin.mk.injEq] at hpair
    exact Prod.ext (by omega) (by omega)
  have hshift : ∀ (L : List Point2) (m : TimeM ℕ (MatrixState box)),
      L.foldl (fun acc q ↦ acc >>= fun s ↦ fastCoverMatrixStep box s q) m =
      let rest := L.foldl (fun acc q ↦ acc >>= fun s ↦ fastCoverMatrixStep box s q)
        (pure m.ret)
      ⟨rest.ret, m.time + rest.time⟩ := by
    intro L
    induction L with
    | nil => intro m; cases m; simp
    | cons q qs ihL =>
      intro m
      simp only [List.foldl_cons]
      rw [ihL (m >>= fun s ↦ fastCoverMatrixStep box s q),
        ihL ((pure m.ret : TimeM ℕ _) >>= fun s ↦ fastCoverMatrixStep box s q)]
      simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure, zero_add]
      ext <;> simp [Nat.add_assoc]
  suffices hgen : ∀ (L : List Point2) (S0 : Finset (ℤ × ℤ)) (st : MatrixState box),
      (∀ p ∈ L, p ∈ P) →
      (∀ c ∈ S0, ∃ idx, cellToMatrixIdx box c = some idx) →
      st.count = S0.card →
      (∀ k < st.count, ∃ c ∈ S0, cellToMatrixIdx box c = some (st.back k) ∧
        st.stamp (st.back k) = k) →
      (∀ c ∈ S0, ∃ idx, cellToMatrixIdx box c = some idx ∧
        st.stamp idx < st.count ∧ st.back (st.stamp idx) = idx) →
      st.centers.Nodup →
      st.centers.toFinset = S0.image gridDiskCenter →
      let res := L.foldl (fun m p ↦ m >>= fun s ↦ fastCoverMatrixStep box s p) (pure st)
      let Sf := S0 ∪ fastCoverCells L.toFinset
      res.ret.centers.Nodup ∧
      res.ret.centers.toFinset = Sf.image gridDiskCenter ∧
      res.ret.count = Sf.card ∧
      res.time ≤ 2 * L.length + 2 * (Sf.card - S0.card) by
    let st0 : MatrixState box :=
      { stamp := initStamp, back := initBack, count := 0, centers := [] }
    have h0 := hgen P ∅ st0 (fun _ h ↦ h)
      (fun _ h ↦ absurd h (Finset.notMem_empty _))
      rfl (fun _ hk ↦ absurd hk (Nat.not_lt_zero _))
      (fun _ h ↦ absurd h (Finset.notMem_empty _))
      List.nodup_nil (by simp [st0])
    simp only [Finset.empty_union, Finset.card_empty, Nat.sub_zero] at h0
    have hsplit := hshift P ⟨st0, 1⟩
    change fastCoverMatrixRun box initStamp initBack =
      ⟨(P.foldl (fun acc q ↦ acc >>= fun s ↦ fastCoverMatrixStep box s q) (pure st0)).ret,
       1 + (P.foldl (fun acc q ↦ acc >>= fun s ↦ fastCoverMatrixStep box s q) (pure st0)).time⟩
      at hsplit
    have hs_le : (fastCoverCells P.toFinset).card ≤ P.length :=
      (fastCoverCells_card_le_card P.toFinset).trans (List.toFinset_card_le P)
    rw [hsplit]
    refine ⟨h0.1, ?_, ?_, ?_, ?_⟩
    · ext q; rw [mem_fastCover_iff]; simpa using congrArg (fun S ↦ q ∈ S) h0.2.1
    · rw [fastCover_card_eq_cells_card]; exact h0.2.2.1
    · rw [fastCover_card_eq_cells_card]; dsimp only; omega
    · dsimp only; omega
  intro L
  induction L with
  | nil => intro S0 st _ _ hcnt _ _ hnd hL0; simp [hnd, hL0, hcnt]
  | cons p ps ih =>
    intro S0 st hsub hS0box hcnt hback hmem hnd hL0
    have hpP : p ∈ P := hsub p List.mem_cons_self
    obtain ⟨idx, hidx⟩ := hidx_some p hpP
    have hfold : (p :: ps).foldl (fun m q ↦ m >>= fun s ↦ fastCoverMatrixStep box s q)
        (pure st) =
        let st1 := fastCoverMatrixStep box st p
        let rest := ps.foldl (fun m q ↦ m >>= fun s ↦ fastCoverMatrixStep box s q)
          (pure st1.ret)
        ⟨rest.ret, st1.time + rest.time⟩ := by
      simp only [List.foldl_cons, pure_bind]
      exact hshift ps (fastCoverMatrixStep box st p)
    have hunion : S0 ∪ fastCoverCells (p :: ps).toFinset =
        insert (gridCell p) S0 ∪ fastCoverCells ps.toFinset := by
      rw [List.toFinset_cons, fastCoverCells_insert]
      ext c; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have hmat_iff : (st.stamp idx < st.count ∧ st.back (st.stamp idx) = idx) ↔
        gridCell p ∈ S0 := by
      constructor
      · rintro ⟨hk, hbk⟩
        obtain ⟨c, hcS0, hcidx, _⟩ := hback (st.stamp idx) hk
        rw [hbk] at hcidx
        rwa [hidx_inj c (gridCell p) idx hcidx hidx] at hcS0
      · intro hpS0
        obtain ⟨idx', hidx', hlt, hbk⟩ := hmem (gridCell p) hpS0
        have heq : idx' = idx := Option.some.inj (hidx'.symm.trans hidx)
        rw [heq] at hlt hbk; exact ⟨hlt, hbk⟩
    by_cases hpS0 : gridCell p ∈ S0
    · obtain ⟨hlt, hbk⟩ := hmat_iff.mpr hpS0
      have hstep : fastCoverMatrixStep box st p = ⟨st, 2⟩ := by
        simp [fastCoverMatrixStep, hidx, hlt, hbk]
      have hrec := ih S0 st (fun q hq ↦ hsub q (List.mem_cons_of_mem _ hq))
        hS0box hcnt hback hmem hnd hL0
      rw [hfold, hstep, hunion, Finset.insert_eq_of_mem hpS0]
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_⟩
      dsimp only; have htime_rec := hrec.2.2.2; rw [List.length_cons]; omega
    · have hnot : ¬ (st.stamp idx < st.count ∧ st.back (st.stamp idx) = idx) :=
        fun h ↦ hpS0 (hmat_iff.mp h)
      let st1 : MatrixState box :=
        { stamp := Function.update st.stamp idx st.count
          back := Function.update st.back st.count idx
          count := st.count + 1
          centers := gridDiskCenter (gridCell p) :: st.centers }
      have hstep_ret : (fastCoverMatrixStep box st p).ret = st1 ∧
          (fastCoverMatrixStep box st p).time ≤ 4 := by
        dsimp only [fastCoverMatrixStep]; rw [hidx]; dsimp only
        by_cases hk : st.stamp idx < st.count
        · have hbeq : (st.back (st.stamp idx) == idx) = false :=
            beq_false_of_ne (fun h ↦ hnot ⟨hk, h⟩)
          simp [hk, hbeq, st1]
        · simp [hk, st1]
      let S1 := insert (gridCell p) S0
      have hS1box : ∀ c ∈ S1, ∃ idx', cellToMatrixIdx box c = some idx' := by
        intro c hc; rcases Finset.mem_insert.mp hc with rfl | hc'
        · exact ⟨idx, hidx⟩
        · exact hS0box c hc'
      have hcnt1 : st1.count = S1.card := by
        dsimp only [st1, S1]; rw [Finset.card_insert_of_notMem hpS0, hcnt]
      have hback1 : ∀ k < st1.count, ∃ c ∈ S1, cellToMatrixIdx box c = some (st1.back k) ∧
          st1.stamp (st1.back k) = k := by
        intro k hk; dsimp only [st1] at hk ⊢
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk_lt | rfl
        · obtain ⟨c, hcS0, hcidx, hcstamp⟩ := hback k hk_lt
          have hne_idx : st.back k ≠ idx := fun heq ↦ by
            rw [heq] at hcstamp; exact hnot ⟨hcstamp.symm ▸ hk_lt, hcstamp.symm ▸ heq⟩
          refine ⟨c, Finset.mem_insert_of_mem hcS0, ?_, ?_⟩
          · rw [Function.update_of_ne (Nat.ne_of_lt hk_lt)]; exact hcidx
          · rw [Function.update_of_ne (Nat.ne_of_lt hk_lt), Function.update_of_ne hne_idx]
            exact hcstamp
        · refine ⟨gridCell p, Finset.mem_insert_self _ _, ?_, ?_⟩
          · rw [Function.update_self]; exact hidx
          · rw [Function.update_self, Function.update_self]
      have hmem1 : ∀ c ∈ S1, ∃ idx', cellToMatrixIdx box c = some idx' ∧
          st1.stamp idx' < st1.count ∧ st1.back (st1.stamp idx') = idx' := by
        intro c hc; rcases Finset.mem_insert.mp hc with rfl | hcS0
        · refine ⟨idx, hidx, ?_⟩
          dsimp only [st1]; rw [Function.update_self, Function.update_self]
          exact ⟨Nat.lt_succ_self _, rfl⟩
        · obtain ⟨idx', hidx', hlt', hbk'⟩ := hmem c hcS0
          have hne_idx : idx' ≠ idx := fun heq ↦ by
            subst heq; exact hpS0 (by rwa [hidx_inj (gridCell p) c idx' hidx hidx'])
          refine ⟨idx', hidx', ?_⟩
          dsimp only [st1]
          rw [Function.update_of_ne hne_idx, Function.update_of_ne (Nat.ne_of_lt hlt')]
          exact ⟨Nat.lt_succ_of_lt hlt', hbk'⟩
      have hnd1 : st1.centers.Nodup := by
        dsimp only [st1]; rw [List.nodup_cons]
        refine ⟨fun hcontra ↦ hpS0 ?_, hnd⟩
        have hmemL : gridDiskCenter (gridCell p) ∈ st.centers.toFinset :=
          List.mem_toFinset.mpr hcontra
        rw [hL0] at hmemL
        rcases Finset.mem_image.mp hmemL with ⟨c, hc, hceq⟩
        rwa [gridDiskCenter_injective hceq] at hc
      have hL1 : st1.centers.toFinset = S1.image gridDiskCenter := by
        dsimp only [st1, S1]; rw [List.toFinset_cons, hL0, Finset.image_insert]
      have hrec := ih S1 st1 (fun q hq ↦ hsub q (List.mem_cons_of_mem _ hq))
        hS1box hcnt1 hback1 hmem1 hnd1 hL1
      rw [hfold]; dsimp only; rw [hstep_ret.1, hunion]
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_⟩
      have hcardS1 : (insert (gridCell p) S0).card = S0.card + 1 :=
        Finset.card_insert_of_notMem hpS0
      have hcard_le : (insert (gridCell p) S0).card ≤
          (insert (gridCell p) S0 ∪ fastCoverCells ps.toFinset).card :=
        Finset.card_le_card Finset.subset_union_left
      have htime_rec := hrec.2.2.2; dsimp only [S1] at htime_rec
      have hstep_le : (fastCoverMatrixStep box st p).time ≤ 4 := hstep_ret.2
      rw [List.length_cons]; omega

attribute [nolint defsWithUnderscore]
  hashBucket DynHashTable.logCap DynHashTable.size DynHashTable.peakSize
  DynHashTable.buckets dynSpace dynEmpty dynQuery dynRehash dynInsertNew
  dynDelete logCapOfPeak rehashPotential fastCoverDynStep fastCoverDynRun
  fastCoverDictOpsStep fastCoverDictOps CellBox.iMin CellBox.jMin
  CellBox.width CellBox.height cellToMatrixIdx MatrixState.stamp
  MatrixState.back MatrixState.count MatrixState.centers fastCoverMatrixStep
  fastCoverMatrixRun

end Papers.arxiv_2205_01716
