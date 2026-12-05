module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remy Scholler, Jean-Francois Couchot,
   Oumaima Alaoui-Ismaili, Denis Renaud, Eric Ballot, "In-stream Probabilistic Cardinality
   Estimation for Bloom Filters", arXiv:2210.15630, https://arxiv.org/abs/2210.15630. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bloom Filter Basics, Streaming Counter Invariants, and Literature Estimators

This module formalizes Section 2.1 (Bloom filter structure, insertion, membership check, and
deterministic invariants) and Section 2.2 (Swamidass–Baldi and Papapetrou cardinality estimators
and their first-order asymptotic equivalence) of Scholler, Couchot, Alaoui-Ismaili, Renaud, and
Ballot, *In-stream Probabilistic Cardinality Estimation for Bloom Filters* (`arXiv:2210.15630`),
together with the deterministic counter invariants used in Sections 3.1, 3.2, and 4.3.

## Main definitions

- `Papers.arxiv_2210_15630.BloomFilter`: bit array of length `m` equipped with `k` hash functions
  into `Fin m`, with `empty`, `insert`, `check`, `bitCount`, and `insertList`.
- `Papers.arxiv_2210_15630.CountingBloomFilter`: a Bloom filter paired with the incremental
  counter `s` incremented whenever a membership query returns `false`, with `step`,
  `processStream`, and `processBatchThenStream`.
- `Papers.arxiv_2210_15630.swamidassEstimator` and
  `Papers.arxiv_2210_15630.papapetrouEstimator`: the literature estimators of Equations
  `\eqref{UniqueSwamidass}` and `\eqref{UniquePapapetrou}`.

## Main results

- `no_false_negatives`: any inserted element checks `true` (Section 2.1, `main.tex:129`).
- `counter_le_distinct_card`: the streaming counter `s` never exceeds the number of distinct
  elements in the stream (Sections 2.2 & 3.1, `main.tex:195,223`).
- `counter_le_bitCount`: every counter increment sets at least one new bit, so `s ≤ B ≤ m`.
- `first_element_increments_counter`: starting from an empty filter (`s = 0`) with `k ≥ 1`, the
  first element always checks `false` and advances `s` to `1` (`main.tex:249`).
- `swamidassEstimator_div_papapetrouEstimator_tendsto_one`: first-order asymptotic equivalence of
  the Swamidass–Baldi and Papapetrou estimators as `m → ∞` (Section 2.2, `main.tex:209`).
-/

public section

namespace Papers.arxiv_2210_15630

/-! ### Section 2.1: Bloom Filter Data Structure -/

/-- A Bloom filter over a universe `E` with `m` bits and `k` hash functions `Fin k → E → Fin m`
(Section 2.1, `main.tex:113-129`). -/
@[ext]
structure BloomFilter (E : Type*) (m k : ℕ) where
  /-- The `k` hash functions mapping universe elements to bit positions in `Fin m`. -/
  hashes : Fin k → E → Fin m
  /-- The array of `m` bits (`false` represents `0`, `true` represents `1`). -/
  bits : Fin m → Bool

namespace BloomFilter

variable {E : Type*} {m k : ℕ}

/-- The empty Bloom filter with all `m` bits initialized to `0` (`false`). -/
def empty (hashes : Fin k → E → Fin m) : BloomFilter E m k where
  hashes := hashes
  bits := fun _ ↦ false

@[simp]
theorem empty_hashes (hashes : Fin k → E → Fin m) : (empty hashes).hashes = hashes := by
  rfl

@[simp]
theorem empty_bits (hashes : Fin k → E → Fin m) (j : Fin m) : (empty hashes).bits j = false := by
  rfl

/-- The set of bit positions currently set to `1` (`true`) in the Bloom filter. -/
def activeBits (bf : BloomFilter E m k) : Finset (Fin m) :=
  Finset.univ.filter fun j ↦ bf.bits j = true

/-- The number `B` of bits set to `1` (`true`) in the Bloom filter (Table 1, `main.tex:91`). -/
def bitCount (bf : BloomFilter E m k) : ℕ :=
  bf.activeBits.card

/-- Semantic characterization of `bitCount` as the cardinality of `activeBits`. -/
theorem bitCount_eq_card_activeBits (bf : BloomFilter E m k) :
    bf.bitCount = bf.activeBits.card := by
  rfl

/-- Membership check: returns `true` ("yes") if and only if every hash position `f_i(x)` is set
to `1` (`true`) (Section 2.1, `main.tex:129`). -/
def check (bf : BloomFilter E m k) (x : E) : Bool :=
  decide (∀ i : Fin k, bf.bits (bf.hashes i x) = true)

/-- Insert an element `x` by setting all positions `f_i(x)` (`i : Fin k`) to `1` (`true`)
(Section 2.1, `main.tex:129`). -/
def insert (bf : BloomFilter E m k) (x : E) : BloomFilter E m k where
  hashes := bf.hashes
  bits := fun j ↦ bf.bits j || decide (∃ i : Fin k, bf.hashes i x = j)

@[simp]
theorem insert_hashes (bf : BloomFilter E m k) (x : E) : (bf.insert x).hashes = bf.hashes := by
  rfl

@[simp]
theorem insert_bits (bf : BloomFilter E m k) (x : E) (j : Fin m) :
    (bf.insert x).bits j = (bf.bits j || decide (∃ i : Fin k, bf.hashes i x = j)) := by
  rfl

/-- Insert a finite list of elements sequentially from left to right. -/
def insertList (bf : BloomFilter E m k) (xs : List E) : BloomFilter E m k :=
  xs.foldl insert bf

@[simp]
theorem insertList_nil (bf : BloomFilter E m k) : bf.insertList [] = bf := by
  rfl

@[simp]
theorem insertList_cons (bf : BloomFilter E m k) (x : E) (xs : List E) :
    bf.insertList (x :: xs) = (bf.insert x).insertList xs := by
  rfl

/-- An index lies in `activeBits` iff its bit is `true`. -/
@[simp]
theorem mem_activeBits {bf : BloomFilter E m k} {j : Fin m} :
    j ∈ bf.activeBits ↔ bf.bits j = true := by
  simp [activeBits]

/-- `check` returns `true` iff every hash position of `x` is set to `true`. -/
theorem check_eq_true_iff (bf : BloomFilter E m k) (x : E) :
    bf.check x = true ↔ ∀ i : Fin k, bf.bits (bf.hashes i x) = true := by
  simp [check]

/-- `check` returns `false` iff some hash position of `x` is `false`. -/
theorem check_eq_false_iff (bf : BloomFilter E m k) (x : E) :
    bf.check x = false ↔ ∃ i : Fin k, bf.bits (bf.hashes i x) = false := by
  rw [← Bool.not_eq_true, check_eq_true_iff]
  push Not
  simp

/-- The empty Bloom filter has no active bits. -/
@[simp]
theorem activeBits_empty (hashes : Fin k → E → Fin m) : (empty hashes).activeBits = ∅ := by
  ext j
  simp

/-- The empty Bloom filter has `bitCount = 0`. -/
@[simp]
theorem bitCount_empty (hashes : Fin k → E → Fin m) : (empty hashes).bitCount = 0 := by
  simp [bitCount]

/-- When `k ≥ 1`, every element checks `false` against an empty Bloom filter. -/
theorem check_empty_eq_false (hashes : Fin k → E → Fin m) (hk : 0 < k) (x : E) :
    (empty hashes).check x = false := by
  rw [check_eq_false_iff]
  exact ⟨⟨0, hk⟩, rfl⟩

/-- Inserting an element only sets bits from `false` to `true` (never clears bits). -/
theorem bits_mono_insert (bf : BloomFilter E m k) (x : E) (j : Fin m)
    (hj : bf.bits j = true) : (bf.insert x).bits j = true := by
  simp [hj]

/-- Active bits only grow upon insertion. -/
theorem activeBits_subset_insert (bf : BloomFilter E m k) (x : E) :
    bf.activeBits ⊆ (bf.insert x).activeBits := by
  intro j hj
  rw [mem_activeBits] at hj ⊢
  exact bf.bits_mono_insert x j hj

/-- The bit count `B` is monotone under insertion. -/
theorem bitCount_le_insert (bf : BloomFilter E m k) (x : E) :
    bf.bitCount ≤ (bf.insert x).bitCount :=
  Finset.card_le_card (bf.activeBits_subset_insert x)

/-- The bit count `B` never exceeds the filter size `m`. -/
theorem bitCount_le_size (bf : BloomFilter E m k) : bf.bitCount ≤ m := by
  calc
    bf.bitCount = bf.activeBits.card := rfl
    _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = m := Fintype.card_fin m

/-- After inserting `x`, every hash position of `x` is set to `true`. -/
theorem bits_insert_hash (bf : BloomFilter E m k) (x : E) (i : Fin k) :
    (bf.insert x).bits (bf.hashes i x) = true := by
  simp only [insert_bits, Bool.or_eq_true, decide_eq_true_eq]
  exact Or.inr ⟨i, rfl⟩

/-- Immediately after inserting `x`, checking `x` returns `true`. -/
theorem check_insert_self (bf : BloomFilter E m k) (x : E) :
    (bf.insert x).check x = true := by
  rw [check_eq_true_iff]
  intro i
  exact bf.bits_insert_hash x i

/-- Positive membership checks are preserved under arbitrary subsequent insertions. -/
theorem check_mono_insert (bf : BloomFilter E m k) (x y : E) (h : bf.check y = true) :
    (bf.insert x).check y = true := by
  rw [check_eq_true_iff] at h ⊢
  intro i
  exact bf.bits_mono_insert x (bf.hashes i y) (h i)

/-- Inserting a negative-check element strictly increases the active bit count `B`
(Section 3.1, `main.tex:223`). -/
theorem bitCount_lt_insert_of_check_eq_false (bf : BloomFilter E m k) (x : E)
    (hx : bf.check x = false) : bf.bitCount < (bf.insert x).bitCount := by
  rw [check_eq_false_iff] at hx
  obtain ⟨i, hi⟩ := hx
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (bf.activeBits_subset_insert x)]
  refine ⟨bf.hashes i x, ?_, ?_⟩
  · rw [mem_activeBits]
    exact bf.bits_insert_hash x i
  · rw [mem_activeBits]
    simp [hi]

/-- Inserting a list preserves the hash family. -/
@[simp]
theorem hashes_insertList (bf : BloomFilter E m k) (xs : List E) :
    (bf.insertList xs).hashes = bf.hashes := by
  induction xs generalizing bf with
  | nil => rfl
  | cons x xs ih => exact (ih (bf.insert x)).trans (bf.insert_hashes x)

/-- Inserting a list of elements preserves any already-positive check. -/
theorem check_mono_insertList (bf : BloomFilter E m k) (xs : List E) (y : E)
    (h : bf.check y = true) : (bf.insertList xs).check y = true := by
  induction xs generalizing bf with
  | nil => exact h
  | cons x xs ih => exact ih (bf.insert x) (bf.check_mono_insert x y h)

/-- **No false negatives** (Section 2.1, `main.tex:129`): every element in an inserted list `xs`
checks `true` in `bf.insertList xs`. -/
theorem no_false_negatives (bf : BloomFilter E m k) (xs : List E) {x : E} (hx : x ∈ xs) :
    (bf.insertList xs).check x = true := by
  induction xs generalizing bf with
  | nil => cases hx
  | cons a rest ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hrest
    · exact (bf.insert x).check_mono_insertList rest x (bf.check_insert_self x)
    · exact ih (bf.insert a) hrest

/-- Inserting an element that already checks `true` leaves the Bloom filter unchanged. -/
theorem insert_eq_self_of_check_eq_true (bf : BloomFilter E m k) (x : E)
    (h : bf.check x = true) : bf.insert x = bf := by
  rw [check_eq_true_iff] at h
  ext j
  · rfl
  · simp only [insert_bits]
    by_cases hj : bf.bits j = true
    · simp [hj]
    · simp only [Bool.not_eq_true] at hj
      simp only [hj, Bool.false_or, decide_eq_false_iff_not, not_exists]
      intro i hi
      rw [← hi] at hj
      have := h i
      simp [hj] at this

end BloomFilter

/-! ### Streaming Counter and Deterministic Bounds (Sections 2.2, 3.1, 4.3) -/

/-- A Bloom filter paired with the incremental counter `s` (filling state) that counts how many
stream elements checked negative and modified the filter structure (Table 1 & Section 3.1,
`main.tex:89-90,223`). -/
@[ext]
structure CountingBloomFilter (E : Type*) (m k : ℕ) where
  /-- The underlying Bloom filter `BF(m, k, s)`. -/
  filter : BloomFilter E m k
  /-- The incremental counter `s` (filling state). -/
  counter : ℕ

namespace CountingBloomFilter

variable {E : Type*} {m k : ℕ}

/-- Initialize an empty counting Bloom filter `BF(m, k, 0)`. -/
def empty (hashes : Fin k → E → Fin m) : CountingBloomFilter E m k where
  filter := BloomFilter.empty hashes
  counter := 0

@[simp]
theorem empty_filter (hashes : Fin k → E → Fin m) :
    (empty hashes).filter = BloomFilter.empty hashes := by
  rfl

@[simp]
theorem empty_counter (hashes : Fin k → E → Fin m) : (empty hashes).counter = 0 := by
  rfl

/-- Process one streaming element `x`: if `check x = false`, insert `x` and increment `counter`;
otherwise leave both the filter and `counter` unchanged (Section 3.1, `main.tex:223`). -/
def step (cbf : CountingBloomFilter E m k) (x : E) : CountingBloomFilter E m k :=
  if cbf.filter.check x then
    cbf
  else
    ⟨cbf.filter.insert x, cbf.counter + 1⟩

/-- If `x` checks positive, `step` leaves the counting Bloom filter unchanged. -/
theorem step_of_check_eq_true {cbf : CountingBloomFilter E m k} {x : E}
    (hx : cbf.filter.check x = true) : cbf.step x = cbf := by
  simp [step, hx]

/-- If `x` checks negative, `step` inserts `x` and increments `counter` by `1`. -/
theorem step_of_check_eq_false {cbf : CountingBloomFilter E m k} {x : E}
    (hx : cbf.filter.check x = false) :
    cbf.step x = ⟨cbf.filter.insert x, cbf.counter + 1⟩ := by
  simp [step, hx]

/-- Process a stream of elements one by one from left to right. -/
def processStream (cbf : CountingBloomFilter E m k) (xs : List E) : CountingBloomFilter E m k :=
  xs.foldl step cbf

@[simp]
theorem processStream_nil (cbf : CountingBloomFilter E m k) : cbf.processStream [] = cbf := by
  rfl

@[simp]
theorem processStream_cons (cbf : CountingBloomFilter E m k) (x : E) (xs : List E) :
    cbf.processStream (x :: xs) = (cbf.step x).processStream xs := by
  rfl

/-- Process an initial batch of elements inserted all at once into an empty filter (counting unique
elements without false-positive loss) followed by one-by-one streaming (Section 4.3,
`main.tex:577-583`). -/
def processBatchThenStream [DecidableEq E] (hashes : Fin k → E → Fin m)
    (batch stream : List E) : CountingBloomFilter E m k :=
  let init : CountingBloomFilter E m k :=
    ⟨(BloomFilter.empty hashes).insertList batch, batch.toFinset.card⟩
  init.processStream stream

/-- A single streaming step preserves all previously positive checks. -/
theorem check_mono_step (cbf : CountingBloomFilter E m k) (x y : E)
    (h : cbf.filter.check y = true) : (cbf.step x).filter.check y = true := by
  unfold step
  split_ifs with hx
  · exact h
  · exact cbf.filter.check_mono_insert x y h

/-- After processing `x`, checking `x` always returns `true`. -/
theorem check_step_self (cbf : CountingBloomFilter E m k) (x : E) :
    (cbf.step x).filter.check x = true := by
  unfold step
  split_ifs with hx
  · exact hx
  · exact cbf.filter.check_insert_self x

/-- Processing a stream preserves previously positive checks. -/
theorem check_mono_processStream (cbf : CountingBloomFilter E m k) (xs : List E) (y : E)
    (h : cbf.filter.check y = true) : (cbf.processStream xs).filter.check y = true := by
  induction xs generalizing cbf with
  | nil => exact h
  | cons x xs ih => exact ih (cbf.step x) (cbf.check_mono_step x y h)

/-- **No false negatives for streaming filters**: every element seen in `xs` checks `true`. -/
theorem no_false_negatives_stream (cbf : CountingBloomFilter E m k) (xs : List E) {x : E}
    (hx : x ∈ xs) : (cbf.processStream xs).filter.check x = true := by
  induction xs generalizing cbf with
  | nil => cases hx
  | cons a rest ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hrest
    · exact (cbf.step x).check_mono_processStream rest x (cbf.check_step_self x)
    · exact ih (cbf.step a) hrest

/-- Starting from an empty filter (`s = 0`) with `k ≥ 1`, the first element always increments `s`
from `0` to `1` with zero false-positive error (`X_0 = 0, S_1 = 0`, `main.tex:249`). -/
theorem first_element_increments_counter (hashes : Fin k → E → Fin m) (hk : 0 < k) (x : E) :
    ((empty hashes).step x).counter = 1 := by
  simp [step, BloomFilter.check_empty_eq_false hashes hk x]

/-- Each counter increment strictly increases `bitCount`, preserving `counter ≤ bitCount`. -/
theorem counter_le_bitCount_step (cbf : CountingBloomFilter E m k) (x : E)
    (h : cbf.counter ≤ cbf.filter.bitCount) :
    (cbf.step x).counter ≤ (cbf.step x).filter.bitCount := by
  unfold step
  split_ifs with hx
  · exact h
  · simp only [Bool.not_eq_true] at hx
    have hlt := cbf.filter.bitCount_lt_insert_of_check_eq_false x hx
    dsimp only
    omega

/-- After processing any stream from an empty filter, `counter ≤ bitCount ≤ m`
(Section 3.1, `main.tex:223`). -/
theorem counter_le_bitCount (hashes : Fin k → E → Fin m) (xs : List E) :
    ((empty hashes).processStream xs).counter ≤
      ((empty hashes).processStream xs).filter.bitCount := by
  have haux : ∀ (cbf : CountingBloomFilter E m k) (ys : List E),
      cbf.counter ≤ cbf.filter.bitCount →
      (cbf.processStream ys).counter ≤ (cbf.processStream ys).filter.bitCount := by
    intro cbf ys
    induction ys generalizing cbf with
    | nil => exact id
    | cons y ys ih => exact fun h ↦ ih (cbf.step y) (cbf.counter_le_bitCount_step y h)
  exact haux (empty hashes) xs (by simp)

/-- Therefore the counter `s` never exceeds the filter bit-array size `m`. -/
theorem counter_le_size (hashes : Fin k → E → Fin m) (xs : List E) :
    ((empty hashes).processStream xs).counter ≤ m :=
  (counter_le_bitCount hashes xs).trans ((empty hashes).processStream xs).filter.bitCount_le_size

private theorem processStream_seen_bound [DecidableEq E]
    (cbf : CountingBloomFilter E m k) (seen : Finset E) (xs : List E)
    (hseen : ∀ y ∈ seen, cbf.filter.check y = true)
    (hcnt : cbf.counter ≤ seen.card) :
    (cbf.processStream xs).counter ≤ (seen ∪ xs.toFinset).card := by
  induction xs generalizing cbf seen with
  | nil => simpa [processStream_nil] using hcnt
  | cons a rest ih =>
    have hnext_seen : ∀ y ∈ insert a seen, (cbf.step a).filter.check y = true := by
      intro y hy
      simp only [Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · exact cbf.check_step_self y
      · exact cbf.check_mono_step a y (hseen y hy)
    have hnext_cnt : (cbf.step a).counter ≤ (insert a seen).card := by
      by_cases hamem : a ∈ seen
      · have hchk : cbf.filter.check a = true := hseen a hamem
        rw [Finset.insert_eq_of_mem hamem]
        simpa [step, hchk] using hcnt
      · rw [Finset.card_insert_of_notMem hamem]
        unfold step
        split_ifs
        · omega
        · dsimp only
          omega
    have hEq : insert a seen ∪ rest.toFinset = seen ∪ (a :: rest).toFinset := by
      ext y
      simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
      tauto
    rw [processStream_cons, ← hEq]
    exact ih (cbf.step a) (insert a seen) hnext_seen hnext_cnt

/-- **Counter never exceeds exact cardinality** (`s ≤ n_s`, Abstract & Sections 2.2, 3.1,
`main.tex:46,66,195,223`): when streaming a list `xs` into an initially empty Bloom filter, the
incremental counter `s` is always bounded above by the exact number of distinct elements
`xs.toFinset.card`. -/
theorem counter_le_distinct_card [DecidableEq E] (hashes : Fin k → E → Fin m) (xs : List E) :
    ((empty hashes).processStream xs).counter ≤ xs.toFinset.card := by
  have h := processStream_seen_bound (empty hashes) ∅ xs (by simp) (by simp)
  simpa using h

/-- Under the private batch-initialization variant (Section 4.3, `main.tex:579`), inserting an
initial batch of unique elements into an empty filter and then streaming `stream` keeps the counter
bounded by the exact total cardinality `(batch ++ stream).toFinset.card`. -/
theorem batchThenStream_counter_le_distinct_card [DecidableEq E]
    (hashes : Fin k → E → Fin m) (batch stream : List E) :
    (processBatchThenStream hashes batch stream).counter ≤ (batch ++ stream).toFinset.card := by
  unfold processBatchThenStream
  dsimp only
  have hseen : ∀ y ∈ batch.toFinset, ((BloomFilter.empty hashes).insertList batch).check y = true :=
    fun y hy ↦ (BloomFilter.empty hashes).no_false_negatives batch (List.mem_toFinset.mp hy)
  have h := processStream_seen_bound
    ⟨(BloomFilter.empty hashes).insertList batch, batch.toFinset.card⟩ batch.toFinset stream
    hseen le_rfl
  have hEq : batch.toFinset ∪ stream.toFinset = (batch ++ stream).toFinset := by
    ext y
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_append]
  rw [← hEq]
  exact h

end CountingBloomFilter

/-! ### Section 2.2: Literature Cardinality Estimators -/

/-- The Swamidass–Baldi (2007) Bloom-filter cardinality estimator
`n̂ = -(m / k) * ln(1 - B / m)` (Equation `\eqref{UniqueSwamidass}`, `main.tex:198`). -/
noncomputable def swamidassEstimator (m k B : ℝ) : ℝ :=
  -(m / k) * Real.log (1 - B / m)

/-- The Papapetrou et al. (2010) maximum-likelihood Bloom-filter cardinality estimator
`n̂ = ln(1 - B / m) / (k * ln(1 - 1 / m))` (Equation `\eqref{UniquePapapetrou}`, `main.tex:205`). -/
noncomputable def papapetrouEstimator (m k B : ℝ) : ℝ :=
  Real.log (1 - B / m) / (k * Real.log (1 - 1 / m))

/-- `swamidassEstimator` inverts the exponential bit-fill model `B = m * (1 - exp(-k n / m))`. -/
theorem swamidassEstimator_inv_approxBitFill {m k n : ℝ} (hm : m ≠ 0) (hk : k ≠ 0) :
    swamidassEstimator m k (m * (1 - Real.exp (-(k * n / m)))) = n := by
  unfold swamidassEstimator
  have hsub : 1 - m * (1 - Real.exp (-(k * n / m))) / m = Real.exp (-(k * n / m)) := by
    field_simp [hm]
    ring
  rw [hsub, Real.log_exp]
  field_simp [hm, hk]

/-- `papapetrouEstimator` inverts the exact expected bit-fill model
`B = m * (1 - (1 - 1 / m) ^ (k n))`. -/
theorem papapetrouEstimator_inv_exactBitFill {m k n : ℝ} (hm : 1 < m) (hk : k ≠ 0) :
    papapetrouEstimator m k (m * (1 - (1 - 1 / m) ^ (k * n))) = n := by
  unfold papapetrouEstimator
  have hm0 : m ≠ 0 := by linarith
  have hbase_pos : 0 < 1 - 1 / m := by
    rw [sub_pos, div_lt_one (by linarith)]
    exact hm
  have hbase_lt : 1 - 1 / m < 1 := by
    have : 0 < 1 / m := div_pos zero_lt_one (by linarith)
    linarith
  have hlog_ne : Real.log (1 - 1 / m) ≠ 0 :=
    ne_of_lt (Real.log_neg hbase_pos hbase_lt)
  have hsub : 1 - m * (1 - (1 - 1 / m) ^ (k * n)) / m = (1 - 1 / m) ^ (k * n) := by
    field_simp [hm0]
    ring
  rw [hsub, Real.log_rpow hbase_pos]
  set L : ℝ := Real.log (1 - 1 / m)
  calc
    k * n * L / (k * L) = n * (k / k) * (L / L) := by ring
    _ = n := by rw [div_self hk, div_self hlog_ne]; ring

/-- Exact ratio between the Swamidass–Baldi and Papapetrou estimators:
`n̂_SB / n̂_Pap = -m * ln(1 - 1 / m)` whenever `0 < B < m` and `m > 1, k > 0`. -/
theorem swamidassEstimator_div_papapetrouEstimator {m k B : ℝ}
    (hm : 1 < m) (hk : 0 < k) (hB0 : 0 < B) (hBm : B < m) :
    swamidassEstimator m k B / papapetrouEstimator m k B = -m * Real.log (1 - 1 / m) := by
  unfold swamidassEstimator papapetrouEstimator
  have hm_pos : 0 < m := by linarith
  have h1 : 0 < 1 - B / m := by
    rw [sub_pos, div_lt_one hm_pos]
    exact hBm
  have h2 : 1 - B / m < 1 := by
    have : 0 < B / m := div_pos hB0 hm_pos
    linarith
  have hlogB_ne : Real.log (1 - B / m) ≠ 0 := ne_of_lt (Real.log_neg h1 h2)
  have hbase_pos : 0 < 1 - 1 / m := by
    rw [sub_pos, div_lt_one hm_pos]
    exact hm
  have hbase_lt : 1 - 1 / m < 1 := by
    have : 0 < 1 / m := div_pos zero_lt_one hm_pos
    linarith
  have hlogm_ne : Real.log (1 - 1 / m) ≠ 0 := ne_of_lt (Real.log_neg hbase_pos hbase_lt)
  have hk_ne : k ≠ 0 := hk.ne'
  set L₁ : ℝ := Real.log (1 - B / m)
  set L₂ : ℝ := Real.log (1 - 1 / m)
  calc
    -(m / k) * L₁ / (L₁ / (k * L₂)) = -(m / k) * L₁ * (k * L₂) / L₁ := by
      rw [div_div_eq_mul_div]
    _ = (-m * L₂) * (L₁ / L₁) * (k / k) := by ring
    _ = -m * L₂ := by rw [div_self hlogB_ne, div_self hk_ne]; ring

/-- For `m > 1`, `k > 0`, and `0 ≤ B < m`, the Papapetrou estimator is always at most the
Swamidass–Baldi estimator (`n̂_Pap ≤ n̂_SB`), because `ln(1 - 1 / m) ≤ -1 / m < 0`. -/
theorem papapetrouEstimator_le_swamidassEstimator {m k B : ℝ}
    (hm : 1 < m) (hk : 0 < k) (hB0 : 0 ≤ B) (hBm : B < m) :
    papapetrouEstimator m k B ≤ swamidassEstimator m k B := by
  unfold papapetrouEstimator swamidassEstimator
  have hm_pos : 0 < m := by linarith
  have hbase_pos : 0 < 1 - 1 / m := by
    rw [sub_pos, div_lt_one hm_pos]
    exact hm
  have hbase_lt : 1 - 1 / m < 1 := by
    have : 0 < 1 / m := div_pos zero_lt_one hm_pos
    linarith
  have hlogm_le : Real.log (1 - 1 / m) ≤ -(1 / m) := by
    have h := Real.log_le_sub_one_of_pos hbase_pos
    linarith
  have hlogm_neg : Real.log (1 - 1 / m) < 0 := Real.log_neg hbase_pos hbase_lt
  have hB1_pos : 0 < 1 - B / m := by
    rw [sub_pos, div_lt_one hm_pos]
    exact hBm
  have hB1_le : 1 - B / m ≤ 1 := by
    have : 0 ≤ B / m := div_nonneg hB0 hm_pos.le
    linarith
  have hlogB_nonpos : Real.log (1 - B / m) ≤ 0 := Real.log_nonpos hB1_pos.le hB1_le
  have hneg_logB : 0 ≤ -Real.log (1 - B / m) := by linarith
  have hneg_logm : 1 / m ≤ -Real.log (1 - 1 / m) := by linarith
  have hinv : 1 / (-Real.log (1 - 1 / m)) ≤ m := by
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left hneg_logm hm_pos.le
    have hmul : m * (1 / m) = 1 := mul_one_div_cancel hm_pos.ne'
    linarith
  have hrewrite1 :
      Real.log (1 - B / m) / (k * Real.log (1 - 1 / m)) =
        (-Real.log (1 - B / m) / k) * (1 / (-Real.log (1 - 1 / m))) := by
    have hk_ne : k ≠ 0 := hk.ne'
    have hlm_ne : Real.log (1 - 1 / m) ≠ 0 := hlogm_neg.ne
    field_simp [hk_ne, hlm_ne]
  have hrewrite2 :
      -(m / k) * Real.log (1 - B / m) = (-Real.log (1 - B / m) / k) * m := by
    ring
  rw [hrewrite1, hrewrite2]
  exact mul_le_mul_of_nonneg_left hinv (div_nonneg hneg_logB hk.le)

/-- First-order asymptotic equivalence of the Swamidass–Baldi and Papapetrou estimators as
`m → ∞` (Section 2.2, `main.tex:209`): `-m * ln(1 - 1 / m) → 1` as `m → ∞`. -/
theorem neg_mul_log_one_sub_inv_tendsto_one :
    Filter.Tendsto (fun m : ℝ ↦ -m * Real.log (1 - 1 / m)) Filter.atTop (nhds 1) := by
  have hderiv : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) 1 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) + x) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
    simpa using h1.log (by norm_num : (1 : ℝ) + 0 ≠ 0)
  have hslope : Filter.Tendsto (fun x : ℝ ↦ Real.log (1 + x) / x) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have h := hderiv.tendsto_slope_zero
    simpa [slope_def_field, div_eq_inv_mul] using h
  have hneg_inv :
      Filter.Tendsto (fun m : ℝ ↦ -(1 / m)) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Filter.Tendsto (fun m : ℝ ↦ (1 : ℝ) / m) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop Filter.tendsto_id
      simpa using h0.neg
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with m hm
      simp [Set.mem_compl_iff, ne_of_gt hm]
  have hcomp := hslope.comp hneg_inv
  refine hcomp.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with m hm
  have hm_ne : m ≠ 0 := hm.ne'
  simp only [Function.comp_apply]
  have hsub : (1 : ℝ) + -(1 / m) = 1 - 1 / m := by ring
  rw [hsub]
  field_simp [hm_ne]

/-- Consequently, for any fixed `k > 0` and bit-fill fraction `α ∈ (0, 1)`, the ratio
`swamidassEstimator m k (α * m) / papapetrouEstimator m k (α * m)` tends to `1` as `m → ∞`
(Section 2.2, `main.tex:209`). -/
theorem swamidassEstimator_div_papapetrouEstimator_tendsto_one
    {k α : ℝ} (hk : 0 < k) (hα0 : 0 < α) (hα1 : α < 1) :
    Filter.Tendsto
      (fun m : ℝ ↦ swamidassEstimator m k (α * m) / papapetrouEstimator m k (α * m))
      Filter.atTop (nhds 1) := by
  refine neg_mul_log_one_sub_inv_tendsto_one.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with m hm
  have hm_pos : 0 < m := by linarith
  have hB0 : 0 < α * m := mul_pos hα0 hm_pos
  have hBm : α * m < m := by nlinarith
  exact (swamidassEstimator_div_papapetrouEstimator hm hk hB0 hBm).symm

end Papers.arxiv_2210_15630
