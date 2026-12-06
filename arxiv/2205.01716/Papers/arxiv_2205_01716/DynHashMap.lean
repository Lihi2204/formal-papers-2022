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
public import Papers.arxiv_2205_01716.Approximation
public import Papers.arxiv_2205_01716.Complexity
public import Papers.arxiv_2205_01716.Heuristics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Dynamic Doubling Multiply-Shift Hash Map and 1-Neighborhood Cell Encoding

Defines `cellSetNeighborhood` and the dynamically resizing chained hash map `DynHashMap`
(using Dietzfelbinger multiply-shift hashing) supporting `O(1)` expected lookup, update,
deletion, amortized insertion, and `O(s)` bucket enumeration for `FastCover++` (`main.tex:540`).
-/

public section

namespace Papers.arxiv_2205_01716

open Cslib.Algorithms.Lean
open Cslib.Probability

/-! ### 1-Neighborhood Cell Encoding -/

/-- The 1-neighborhood of a finite set of grid cells `S`, consisting of every cell `(k, ℓ)` within
Chebyshev distance `1` (`|i - k| ≤ 1` and `|j - ℓ| ≤ 1`) of some cell `(i, j) ∈ S`. -/
def cellSetNeighborhood (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  S.biUnion cellNeighborhood

/-- Membership characterization for `cellSetNeighborhood`. -/
theorem mem_cellSetNeighborhood_iff {S : Finset (ℤ × ℤ)} {d : ℤ × ℤ} :
    d ∈ cellSetNeighborhood S ↔ ∃ c ∈ S, d ∈ cellNeighborhood c :=
  Finset.mem_biUnion

/-- Monotonicity of `cellSetNeighborhood` under subset inclusion. -/
theorem cellSetNeighborhood_mono {S T : Finset (ℤ × ℤ)} (h : S ⊆ T) :
    cellSetNeighborhood S ⊆ cellSetNeighborhood T :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

private lemma mem_cellNeighborhood_self (c : ℤ × ℤ) : c ∈ cellNeighborhood c := by
  rw [mem_cellNeighborhood_iff]
  simp

/-- Every cell of `S` belongs to `cellSetNeighborhood S`. -/
theorem mem_cellSetNeighborhood_self {S : Finset (ℤ × ℤ)} {c : ℤ × ℤ} (hc : c ∈ S) :
    c ∈ cellSetNeighborhood S :=
  Finset.mem_biUnion.mpr ⟨c, hc, mem_cellNeighborhood_self c⟩

/-- Every cardinal neighbor of `c ∈ S` belongs to `cellSetNeighborhood S`. -/
theorem cardinal_mem_cellSetNeighborhood {S : Finset (ℤ × ℤ)} {c : ℤ × ℤ} (hc : c ∈ S) :
    (c.1 + 1, c.2) ∈ cellSetNeighborhood S ∧
    (c.1 - 1, c.2) ∈ cellSetNeighborhood S ∧
    (c.1, c.2 + 1) ∈ cellSetNeighborhood S ∧
    (c.1, c.2 - 1) ∈ cellSetNeighborhood S := by
  refine ⟨Finset.mem_biUnion.mpr ⟨c, hc, ?_⟩, Finset.mem_biUnion.mpr ⟨c, hc, ?_⟩,
    Finset.mem_biUnion.mpr ⟨c, hc, ?_⟩, Finset.mem_biUnion.mpr ⟨c, hc, ?_⟩⟩ <;>
  · rw [mem_cellNeighborhood_iff]
    dsimp only
    simp only [abs_le]
    omega

/-- Every cell in `adjacentCells c` for `c ∈ S` belongs to `cellSetNeighborhood S`. -/
theorem adjacentCells_mem_cellSetNeighborhood {S : Finset (ℤ × ℤ)} {c d : ℤ × ℤ}
    (hc : c ∈ S) (hd : d ∈ adjacentCells c) : d ∈ cellSetNeighborhood S := by
  refine Finset.mem_biUnion.mpr ⟨c, hc, ?_⟩
  rw [mem_cellNeighborhood_iff]
  exact ((mem_adjacentCells_iff c d).mp hd).2

/-- Every finite pointset `P` admits a word width `w₀ > 0` and an encoding
`enc : ℤ × ℤ → Fin (2 ^ w₀)` injective on the 1-neighborhood of `fastCoverCells P.toFinset`. -/
theorem exists_cellEncoding_neighborhood (P : List Point2) :
    ∃ (w₀ : ℕ) (enc : ℤ × ℤ → Fin (2 ^ w₀)),
      0 < w₀ ∧ Set.InjOn enc (cellSetNeighborhood (fastCoverCells P.toFinset)) := by
  classical
  let N := cellSetNeighborhood (fastCoverCells P.toFinset)
  let e : N ≃ Fin N.card := Finset.equivFin N
  let w₀ := max 1 N.card
  have hw₀ : 0 < w₀ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 N.card)
  have hlt : N.card < 2 ^ w₀ :=
    lt_of_le_of_lt (le_max_right 1 N.card) Nat.lt_two_pow_self
  let enc : ℤ × ℤ → Fin (2 ^ w₀) := fun c ↦
    if hc : c ∈ N then Fin.castLE hlt.le (e ⟨c, hc⟩) else ⟨0, Nat.two_pow_pos _⟩
  refine ⟨w₀, enc, hw₀, ?_⟩
  intro c₁ hc₁ c₂ hc₂ heq
  have h₁ : c₁ ∈ N := hc₁
  have h₂ : c₂ ∈ N := hc₂
  dsimp only [enc] at heq
  split_ifs at heq
  simp only [Fin.ext_iff, Fin.val_castLE] at heq
  exact congrArg Subtype.val (e.injective (Fin.ext heq))

/-! ### Dynamically Doubling Multiply-Shift Hash Map (`DynHashMap`) -/

/-- Dynamically resizing chained hash map storing `(key, value)` pairs with keys in `Fin (2 ^ w₀)`
across `2 ^ logCap` linked-list buckets. -/
@[ext]
structure DynHashMap (w₀ : ℕ) (Val : Type*) where
  /-- Base-2 logarithm of the current number of buckets. -/
  logCap : ℕ
  /-- The bucket count does not exceed `2 ^ w₀`. -/
  hlogCap : logCap ≤ w₀
  /-- Current number of stored distinct keys. -/
  size : ℕ
  /-- Peak number of stored distinct keys attained so far. -/
  peakSize : ℕ
  /-- Bucket chains indexed by `Fin (2 ^ logCap)`. -/
  buckets : Fin (2 ^ logCap) → List (Fin (2 ^ w₀) × Val)

/-- Extra space (bucket array headers plus stored key-value entries) used by `tbl`. -/
def dynMapSpace {w₀ : ℕ} {Val : Type*} (tbl : DynHashMap w₀ Val) : ℕ :=
  2 ^ tbl.logCap + tbl.size

/-- Initial empty dynamic hash map with `2 ^ 0 = 1` bucket. -/
def dynMapEmpty (w₀ : ℕ) (Val : Type*) : DynHashMap w₀ Val where
  logCap := 0
  hlogCap := Nat.zero_le w₀
  size := 0
  peakSize := 0
  buckets := fun _ ↦ []

/-- Look up key `k` in `tbl`, charging `1` step for hashing plus `chain.length` steps to scan
its bucket, and returning `Option Val`. -/
def dynMapLookup {w₀ : ℕ} {Val : Type*} (b : Fin (2 ^ (w₀ - 1))) (tbl : DynHashMap w₀ Val)
    (k : Fin (2 ^ w₀)) : TimeM ℕ (Option Val) :=
  let chain := tbl.buckets (hashBucket tbl.hlogCap b k)
  ⟨(chain.find? (fun e ↦ e.1 == k)).map Prod.snd, 1 + chain.length⟩

/-- Rebuild `tbl` into a table of `2 ^ (tbl.logCap + 1)` buckets, charging
`2 ^ (tbl.logCap + 1) + tbl.size` steps. -/
def dynMapRehash {w₀ : ℕ} {Val : Type*} (b : Fin (2 ^ (w₀ - 1))) (tbl : DynHashMap w₀ Val)
    (hnext : tbl.logCap + 1 ≤ w₀) : TimeM ℕ (DynHashMap w₀ Val) :=
  let allEntries : List (Fin (2 ^ w₀) × Val) :=
    (List.finRange (2 ^ tbl.logCap)).flatMap tbl.buckets
  let newBuckets : Fin (2 ^ (tbl.logCap + 1)) → List (Fin (2 ^ w₀) × Val) :=
    allEntries.foldl (fun bk e ↦
      let idx := hashBucket hnext b e.1
      Function.update bk idx (e :: bk idx)) (fun _ ↦ [])
  ⟨⟨tbl.logCap + 1, hnext, tbl.size, tbl.peakSize, newBuckets⟩,
    2 ^ (tbl.logCap + 1) + tbl.size⟩

/-- Insert `(k, v)` for a key `k` not currently present in `tbl`, doubling the bucket array
whenever `tbl.size = 2 ^ tbl.logCap` and `tbl.logCap + 1 ≤ w₀`. -/
def dynMapInsertNew {w₀ : ℕ} {Val : Type*} (b : Fin (2 ^ (w₀ - 1))) (tbl : DynHashMap w₀ Val)
    (k : Fin (2 ^ w₀)) (v : Val) : TimeM ℕ (DynHashMap w₀ Val) :=
  if h : tbl.size = 2 ^ tbl.logCap ∧ tbl.logCap + 1 ≤ w₀ then
    let reh := dynMapRehash b tbl h.2
    let tbl' := reh.ret
    let idx := hashBucket tbl'.hlogCap b k
    let newTbl : DynHashMap w₀ Val :=
      { logCap := tbl'.logCap
        hlogCap := tbl'.hlogCap
        size := tbl'.size + 1
        peakSize := max tbl'.peakSize (tbl'.size + 1)
        buckets := Function.update tbl'.buckets idx ((k, v) :: tbl'.buckets idx) }
    ⟨newTbl, reh.time + 1⟩
  else
    let idx := hashBucket tbl.hlogCap b k
    let newTbl : DynHashMap w₀ Val :=
      { logCap := tbl.logCap
        hlogCap := tbl.hlogCap
        size := tbl.size + 1
        peakSize := max tbl.peakSize (tbl.size + 1)
        buckets := Function.update tbl.buckets idx ((k, v) :: tbl.buckets idx) }
    ⟨newTbl, 1⟩

/-- Update the value associated with an existing key `k` in `tbl`, charging `1 + chain.length`
steps to locate and rewrite the entry in its bucket. -/
def dynMapUpdateExisting {w₀ : ℕ} {Val : Type*} (b : Fin (2 ^ (w₀ - 1)))
    (tbl : DynHashMap w₀ Val) (k : Fin (2 ^ w₀)) (v : Val) : TimeM ℕ (DynHashMap w₀ Val) :=
  let idx := hashBucket tbl.hlogCap b k
  let chain := tbl.buckets idx
  let newChain := chain.map (fun e ↦ if e.1 == k then (k, v) else e)
  ⟨{ logCap := tbl.logCap
     hlogCap := tbl.hlogCap
     size := tbl.size
     peakSize := tbl.peakSize
     buckets := Function.update tbl.buckets idx newChain }, 1 + chain.length⟩

/-- Delete key `k` from `tbl` if present, charging `1 + chain.length` steps. -/
def dynMapDelete {w₀ : ℕ} {Val : Type*} (b : Fin (2 ^ (w₀ - 1))) (tbl : DynHashMap w₀ Val)
    (k : Fin (2 ^ w₀)) : TimeM ℕ (DynHashMap w₀ Val) :=
  let idx := hashBucket tbl.hlogCap b k
  let chain := tbl.buckets idx
  if chain.any (fun e ↦ e.1 == k) then
    let newChain := chain.filter (fun e ↦ e.1 != k)
    ⟨{ logCap := tbl.logCap
       hlogCap := tbl.hlogCap
       size := tbl.size - 1
       peakSize := tbl.peakSize
       buckets := Function.update tbl.buckets idx newChain }, 1 + chain.length⟩
  else
    ⟨tbl, 1 + chain.length⟩

/-- Traverse all hash buckets of `tbl` to enumerate every stored `(key, value)` entry, charging
`2 ^ tbl.logCap + tbl.size` steps. -/
def dynMapEntries {w₀ : ℕ} {Val : Type*} (tbl : DynHashMap w₀ Val) :
    TimeM ℕ (List (Fin (2 ^ w₀) × Val)) :=
  ⟨(List.finRange (2 ^ tbl.logCap)).flatMap tbl.buckets, 2 ^ tbl.logCap + tbl.size⟩

/-- Representation invariant relating a `DynHashMap w₀ Val` under seed `b` to an abstract key
set `S`, partial value map `valOf`, and peak cardinality `peak`. -/
structure DynHashMapInv {w₀ : ℕ} {Val : Type*} (b : Fin (2 ^ (w₀ - 1)))
    (S : Finset (Fin (2 ^ w₀))) (valOf : Fin (2 ^ w₀) → Option Val)
    (peak : ℕ) (tbl : DynHashMap w₀ Val) : Prop where
  size_eq : tbl.size = S.card
  peak_eq : tbl.peakSize = peak
  card_le_peak : S.card ≤ peak
  logCap_eq : tbl.logCap = logCapOfPeak peak
  dom_eq : ∀ k, k ∈ S ↔ (valOf k).isSome
  buckets_nodup : ∀ idx : Fin (2 ^ tbl.logCap), ((tbl.buckets idx).map Prod.fst).Nodup
  mem_buckets_iff : ∀ idx : Fin (2 ^ tbl.logCap), ∀ k : Fin (2 ^ w₀), ∀ v : Val,
    (k, v) ∈ tbl.buckets idx ↔ valOf k = some v ∧ hashBucket tbl.hlogCap b k = idx

/-- The empty hash map satisfies `DynHashMapInv` for `S = ∅`, `fun _ ↦ none`, `peak = 0`. -/
theorem dynHashMapInv_empty {w₀ : ℕ} {Val : Type*} (b : Fin (2 ^ (w₀ - 1))) :
    DynHashMapInv b ∅ (fun _ ↦ none) 0 (dynMapEmpty w₀ Val) where
  size_eq := rfl
  peak_eq := rfl
  card_le_peak := le_rfl
  logCap_eq := logCapOfPeak_zero.symm
  dom_eq _ := by simp
  buckets_nodup _ := by simp [dynMapEmpty]
  mem_buckets_iff _ _ _ := by simp [dynMapEmpty]

/-- Extra space bound: any map satisfying `DynHashMapInv b S valOf peak tbl` uses at most
`3 * peak + 1` space (`2 ^ logCap + size`). -/
theorem dynMapSpace_le_of_inv {w₀ : ℕ} {Val : Type*} {b : Fin (2 ^ (w₀ - 1))}
    {S : Finset (Fin (2 ^ w₀))} {valOf : Fin (2 ^ w₀) → Option Val}
    {peak : ℕ} {tbl : DynHashMap w₀ Val} (hinv : DynHashMapInv b S valOf peak tbl) :
    dynMapSpace tbl ≤ 3 * peak + 1 := by
  dsimp only [dynMapSpace]
  rw [hinv.size_eq, hinv.logCap_eq]
  have h1 : S.card ≤ peak := hinv.card_le_peak
  by_cases hp : peak = 0
  · subst hp
    simp [logCapOfPeak_zero] at h1 ⊢
    omega
  · have h2 : 2 ^ logCapOfPeak peak < 2 * peak := pow_logCapOfPeak_le_two_mul peak (by omega)
    omega

/-- Exact lookup correctness under `DynHashMapInv`. -/
theorem dynMapLookup_ret {w₀ : ℕ} {Val : Type*} {b : Fin (2 ^ (w₀ - 1))}
    {S : Finset (Fin (2 ^ w₀))} {valOf : Fin (2 ^ w₀) → Option Val}
    {peak : ℕ} {tbl : DynHashMap w₀ Val} (hinv : DynHashMapInv b S valOf peak tbl)
    (k : Fin (2 ^ w₀)) :
    (dynMapLookup b tbl k).ret = valOf k := by
  dsimp only [dynMapLookup]
  let idx := hashBucket tbl.hlogCap b k
  let chain := tbl.buckets idx
  cases hval : valOf k with
  | none =>
    cases hfind : chain.find? (fun e ↦ e.1 == k) with
    | none => rfl
    | some e =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hbeq : (e.1 == k) = true :=
        List.find?_some (p := fun x : Fin (2 ^ w₀) × Val ↦ x.1 == k) hfind
      have heq : e.1 = k := beq_iff_eq.mp hbeq
      have hmem' : (k, e.2) ∈ chain := heq ▸ hmem
      have hsome := ((hinv.mem_buckets_iff idx k e.2).mp hmem').1
      rw [hval] at hsome
      cases hsome
  | some v =>
    have hmem : (k, v) ∈ chain := (hinv.mem_buckets_iff idx k v).mpr ⟨hval, rfl⟩
    cases hfind : chain.find? (fun e ↦ e.1 == k) with
    | none =>
      exfalso
      have hnot := List.find?_eq_none.mp hfind (k, v) hmem
      simp at hnot
    | some e =>
      have hmem_e := List.mem_of_find?_eq_some hfind
      have hbeq : (e.1 == k) = true :=
        List.find?_some (p := fun x : Fin (2 ^ w₀) × Val ↦ x.1 == k) hfind
      have heq : e.1 = k := beq_iff_eq.mp hbeq
      have hmem' : (k, e.2) ∈ chain := heq ▸ hmem_e
      have hsome := ((hinv.mem_buckets_iff idx k e.2).mp hmem').1
      rw [hval] at hsome
      simp [Option.some.inj hsome]

/-- Seed-indexed chain length upper bound `1 + #{x ∈ S | multiplyShift w₀ M b x =
multiplyShift w₀ M b k}` used to bound lookup and deletion costs even when the active key set is a
seed-dependent subset of a fixed initial key set `S`. -/
def chainBound (w₀ M : ℕ) (b : Fin (2 ^ (w₀ - 1))) (S : Finset (Fin (2 ^ w₀)))
    (k : Fin (2 ^ w₀)) : ℕ :=
  1 + (S.filter (fun x ↦ multiplyShift w₀ M b x = multiplyShift w₀ M b k)).card

private lemma dynMapLookup_time_eq_card_filter {w₀ : ℕ} {Val : Type*} {b : Fin (2 ^ (w₀ - 1))}
    {S : Finset (Fin (2 ^ w₀))} {valOf : Fin (2 ^ w₀) → Option Val}
    {peak : ℕ} {tbl : DynHashMap w₀ Val} (hinv : DynHashMapInv b S valOf peak tbl)
    (k : Fin (2 ^ w₀)) :
    (dynMapLookup b tbl k).time =
      chainBound w₀ tbl.logCap b S k := by
  dsimp only [dynMapLookup, chainBound]
  congr 1
  let idx := hashBucket tbl.hlogCap b k
  let keys := (tbl.buckets idx).map Prod.fst
  have hlen : (tbl.buckets idx).length = keys.length := (List.length_map Prod.fst).symm
  have hnd : keys.Nodup := hinv.buckets_nodup idx
  have hset : keys.toFinset = S.filter (fun x ↦ multiplyShift w₀ tbl.logCap b x =
      multiplyShift w₀ tbl.logCap b k) := by
    ext x
    simp only [keys, List.mem_toFinset, List.mem_map, Prod.exists, Finset.mem_filter]
    constructor
    · rintro ⟨a, v, hmem, rfl⟩
      have h1 := (hinv.mem_buckets_iff idx a v).mp hmem
      have hxS : a ∈ S := (hinv.dom_eq a).mpr (by simp [h1.1])
      have hidx : multiplyShift w₀ tbl.logCap b a = multiplyShift w₀ tbl.logCap b k :=
        (hashBucket_eq_iff tbl.hlogCap b a k).mp h1.2
      exact ⟨hxS, hidx⟩
    · rintro ⟨hxS, hidx⟩
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((hinv.dom_eq x).mp hxS)
      have hbx : hashBucket tbl.hlogCap b x = idx :=
        (hashBucket_eq_iff tbl.hlogCap b x k).mpr hidx
      exact ⟨x, v, (hinv.mem_buckets_iff idx x v).mpr ⟨hv, hbx⟩, rfl⟩
  rw [hlen, ← List.toFinset_card_of_nodup hnd, hset]

/-- Specification lemma for `dynMapLookup_time_le_chainBound`. -/
theorem dynMapLookup_time_le_chainBound {w₀ : ℕ} {Val : Type*} {b : Fin (2 ^ (w₀ - 1))}
    {S S_sup : Finset (Fin (2 ^ w₀))} {valOf : Fin (2 ^ w₀) → Option Val}
    {peak : ℕ} {tbl : DynHashMap w₀ Val} (hinv : DynHashMapInv b S valOf peak tbl)
    (hsub : S ⊆ S_sup) {M : ℕ} (hM : tbl.logCap = M) (k : Fin (2 ^ w₀)) :
    (dynMapLookup b tbl k).time ≤ chainBound w₀ M b S_sup k := by
  rw [dynMapLookup_time_eq_card_filter hinv k, hM]
  dsimp only [chainBound]
  gcongr

/-- Specification lemma for `sum_chainBound_le`. -/
theorem sum_chainBound_le {w₀ : ℕ} (hw₀ : 0 < w₀) {M : ℕ} (hMle : M ≤ w₀)
    {S : Finset (Fin (2 ^ w₀))} (hcard_le : S.card ≤ 2 ^ M) (k : Fin (2 ^ w₀)) :
    ∑ b : Fin (2 ^ (w₀ - 1)), chainBound w₀ M b S k ≤ 4 * 2 ^ (w₀ - 1) := by
  simp only [chainBound, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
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

/-- Specification lemma for `sum_dynMapLookup_time_le`. -/
theorem sum_dynMapLookup_time_le {w₀ : ℕ} {Val : Type*} (hw₀ : 0 < w₀)
    {S : Finset (Fin (2 ^ w₀))} {valOf : Fin (2 ^ w₀) → Option Val} {peak : ℕ}
    (tblOf : Fin (2 ^ (w₀ - 1)) → DynHashMap w₀ Val)
    (hinv : ∀ b, DynHashMapInv b S valOf peak (tblOf b)) (k : Fin (2 ^ w₀)) :
    ∑ b : Fin (2 ^ (w₀ - 1)), (dynMapLookup b (tblOf b) k).time ≤ 4 * 2 ^ (w₀ - 1) := by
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
      (dynMapLookup b (tblOf b) k).time = chainBound w₀ M b S k := fun b ↦ by
    rw [dynMapLookup_time_eq_card_filter (hinv b) k, (hinv b).logCap_eq]
  simp_rw [hterm]
  exact sum_chainBound_le hw₀ hMle hcard_le k

private lemma dynMapRehash_spec {w₀ : ℕ} {Val : Type*} {b : Fin (2 ^ (w₀ - 1))}
    {S : Finset (Fin (2 ^ w₀))} {valOf : Fin (2 ^ w₀) → Option Val}
    {peak : ℕ} {tbl : DynHashMap w₀ Val} (hinv : DynHashMapInv b S valOf peak tbl)
    (hnext : tbl.logCap + 1 ≤ w₀) :
    let r := dynMapRehash b tbl hnext
    r.ret.logCap = tbl.logCap + 1 ∧
    r.ret.size = tbl.size ∧
    r.ret.peakSize = tbl.peakSize ∧
    r.time = 2 ^ (tbl.logCap + 1) + tbl.size ∧
    (∀ idx : Fin (2 ^ r.ret.logCap), ((r.ret.buckets idx).map Prod.fst).Nodup) ∧
    (∀ idx : Fin (2 ^ r.ret.logCap), ∀ k : Fin (2 ^ w₀), ∀ v : Val,
      (k, v) ∈ r.ret.buckets idx ↔ valOf k = some v ∧ hashBucket r.ret.hlogCap b k = idx) := by
  dsimp only [dynMapRehash]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  let allEntries : List (Fin (2 ^ w₀) × Val) :=
    (List.finRange (2 ^ tbl.logCap)).flatMap tbl.buckets
  have hall_nodup : (allEntries.map Prod.fst).Nodup := by
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun idx _ ↦ hinv.buckets_nodup idx, ?_⟩
    exact (List.nodup_finRange _).imp_of_mem (fun {i j} _ _ hij ↦ by
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro x hxi hxj
      simp only [List.mem_map, Prod.exists] at hxi hxj
      rcases hxi with ⟨x1, v1, h1, rfl⟩
      rcases hxj with ⟨x2, v2, h2, h2eq⟩
      have h1' := ((hinv.mem_buckets_iff i x1 v1).mp h1).2
      have h2' := ((hinv.mem_buckets_iff j x2 v2).mp h2).2
      rw [h2eq] at h2'
      exact hij (h1'.symm.trans h2'))
  have hall_mem : ∀ k v, (k, v) ∈ allEntries ↔ valOf k = some v := by
    intro k v
    simp only [allEntries, List.mem_flatMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨idx, hidx⟩
      exact ((hinv.mem_buckets_iff idx k v).mp hidx).1
    · intro hv
      exact ⟨hashBucket tbl.hlogCap b k, (hinv.mem_buckets_iff _ k v).mpr ⟨hv, rfl⟩⟩
  suffices hfold : ∀ (L : List (Fin (2 ^ w₀) × Val))
      (bk : Fin (2 ^ (tbl.logCap + 1)) → List (Fin (2 ^ w₀) × Val)),
      (L.map Prod.fst).Nodup →
      (∀ idx, ((bk idx).map Prod.fst).Nodup) →
      (∀ idx k v, (k, v) ∈ bk idx → hashBucket hnext b k = idx) →
      (∀ e ∈ L, ∀ idx v', (e.1, v') ∉ bk idx) →
      let bk' := L.foldl (fun bk e ↦
        let idx := hashBucket hnext b e.1
        Function.update bk idx (e :: bk idx)) bk
      (∀ idx, ((bk' idx).map Prod.fst).Nodup) ∧
      (∀ idx k v, (k, v) ∈ bk' idx ↔
        ((k, v) ∈ bk idx ∨ ((k, v) ∈ L ∧ hashBucket hnext b k = idx))) by
    have h0 := hfold allEntries (fun _ ↦ []) hall_nodup (fun _ ↦ List.nodup_nil)
      (fun _ _ _ h ↦ absurd h List.not_mem_nil) (fun _ _ _ _ h ↦ List.not_mem_nil h)
    refine ⟨h0.1, fun idx k v ↦ ?_⟩
    rw [h0.2 idx k v, hall_mem]
    simp
  intro L
  induction L with
  | nil =>
    intro bk _ hnd _ _
    exact ⟨hnd, fun idx k v ↦ by simp⟩
  | cons e es ih =>
    intro bk hndL hndB hhash hdisj
    rw [List.map_cons, List.nodup_cons] at hndL
    let bk₁ := Function.update bk (hashBucket hnext b e.1) (e :: bk (hashBucket hnext b e.1))
    have hnd1 : ∀ idx, ((bk₁ idx).map Prod.fst).Nodup := by
      intro idx
      dsimp only [bk₁]
      by_cases hi : idx = hashBucket hnext b e.1
      · subst hi
        rw [Function.update_self, List.map_cons, List.nodup_cons]
        refine ⟨?_, hndB _⟩
        intro hmem
        simp only [List.mem_map, Prod.exists] at hmem
        rcases hmem with ⟨k', v', hkv, hkeq⟩
        rw [hkeq] at hkv
        exact hdisj e List.mem_cons_self _ v' hkv
      · rw [Function.update_of_ne hi]
        exact hndB idx
    have hhash1 : ∀ idx k v, (k, v) ∈ bk₁ idx → hashBucket hnext b k = idx := by
      intro idx k v hmem
      dsimp only [bk₁] at hmem
      by_cases hi : idx = hashBucket hnext b e.1
      · subst hi
        rw [Function.update_self] at hmem
        rcases List.mem_cons.mp hmem with hkv | hmem'
        · have hk : k = e.1 := congrArg Prod.fst hkv
          rw [hk]
        · exact hhash _ k v hmem'
      · rw [Function.update_of_ne hi] at hmem
        exact hhash idx k v hmem
    have hdisj1 : ∀ e' ∈ es, ∀ idx v', (e'.1, v') ∉ bk₁ idx := by
      intro e' he' idx v' hmem
      dsimp only [bk₁] at hmem
      by_cases hi : idx = hashBucket hnext b e.1
      · subst hi
        rw [Function.update_self] at hmem
        rcases List.mem_cons.mp hmem with heq | hmem'
        · have hf : e'.1 = e.1 := by simpa using congrArg Prod.fst heq
          exact hndL.1 (hf ▸ List.mem_map_of_mem he')
        · exact hdisj e' (List.mem_cons_of_mem _ he') _ v' hmem'
      · rw [Function.update_of_ne hi] at hmem
        exact hdisj e' (List.mem_cons_of_mem _ he') idx v' hmem
    have hrec := ih bk₁ hndL.2 hnd1 hhash1 hdisj1
    refine ⟨hrec.1, fun idx k v ↦ ?_⟩
    rw [List.foldl_cons, hrec.2 idx k v]
    dsimp only [bk₁]
    by_cases hi : idx = hashBucket hnext b e.1
    · subst hi
      rw [Function.update_self, List.mem_cons, List.mem_cons]
      have he_eq : (k, v) = e ↔ e = (k, v) := eq_comm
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

/-- Specification lemma for `dynMapInsertNew_spec`. -/
theorem dynMapInsertNew_spec {w₀ : ℕ} {Val : Type*} {b : Fin (2 ^ (w₀ - 1))}
    {S : Finset (Fin (2 ^ w₀))} {valOf : Fin (2 ^ w₀) → Option Val}
    {peak : ℕ} {tbl : DynHashMap w₀ Val} (hinv : DynHashMapInv b S valOf peak tbl)
    {k : Fin (2 ^ w₀)} (hk : k ∉ S) (v : Val) :
    let res := dynMapInsertNew b tbl k v
    DynHashMapInv b (insert k S) (Function.update valOf k (some v))
      (max peak (S.card + 1)) res.ret ∧
    res.time + rehashPotential tbl.logCap = 1 + rehashPotential res.ret.logCap := by
  classical
  have hk_none : valOf k = none := by
    have := mt (hinv.dom_eq k).mpr hk
    exact Option.not_isSome_iff_eq_none.mp this
  have hSlt : S.card < 2 ^ w₀ := by
    have hss : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ S, fun h ↦ hk (h ▸ Finset.mem_univ k)⟩
    simpa using Finset.card_lt_card hss
  have hcard_ins : (insert k S).card = S.card + 1 := Finset.card_insert_of_notMem hk
  have hdom_ins : ∀ x, x ∈ insert k S ↔ (Function.update valOf k (some v) x).isSome := by
    intro x
    by_cases hx : x = k
    · subst hx; simp
    · simp [hx, hinv.dom_eq x]
  dsimp only [dynMapInsertNew]
  split_ifs with hcond
  · rcases hcond with ⟨hfull, hnext⟩
    have hreh := dynMapRehash_spec hinv hnext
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
    · refine ⟨?_, ?_, ?_, ?_, hdom_ins, ?_, ?_⟩
      · simp [hsz, hinv.size_eq, hcard_ins]
      · simp [hpk, hinv.peak_eq, hsz, hinv.size_eq]
      · rw [hcard_ins]; exact le_max_right _ _
      · simpa [hlog] using hnew_log
      · intro idx
        dsimp only
        by_cases hi : idx = hashBucket (dynMapRehash b tbl hnext).ret.hlogCap b k
        · subst hi
          rw [Function.update_self, List.map_cons, List.nodup_cons]
          refine ⟨?_, hnd _⟩
          intro hcontra
          simp only [List.mem_map, Prod.exists] at hcontra
          rcases hcontra with ⟨a, w, haw, haeq⟩
          rw [haeq] at haw
          have hsome := ((hmem _ k w).mp haw).1
          rw [hk_none] at hsome
          cases hsome
        · rw [Function.update_of_ne hi]
          exact hnd idx
      · intro idx x w
        dsimp only
        by_cases hi : idx = hashBucket (dynMapRehash b tbl hnext).ret.hlogCap b k
        · subst hi
          rw [Function.update_self, List.mem_cons, hmem]
          by_cases hxk : x = k
          · subst hxk
            simp only [Function.update_self, Prod.mk.injEq, true_and, hk_none,
              Option.some.injEq, and_true]
            exact ⟨fun h ↦ h.elim Eq.symm (fun h' ↦ by simp at h'), fun h ↦ Or.inl h.symm⟩
          · simp only [Prod.mk.injEq, hxk, false_and, false_or, Function.update_of_ne hxk]
        · rw [Function.update_of_ne hi, hmem]
          by_cases hxk : x = k
          · subst hxk
            simp only [hk_none, Function.update_self]
            exact ⟨fun h ↦ False.elim (by cases h.1), fun h ↦ absurd h.2.symm hi⟩
          · simp only [Function.update_of_ne hxk]
    · dsimp only
      rw [htime, hlog, hfull, rehashPotential_succ]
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
    · refine ⟨?_, ?_, ?_, ?_, hdom_ins, ?_, ?_⟩
      · simp [hinv.size_eq, hcard_ins]
      · simp [hinv.peak_eq, hinv.size_eq]
      · rw [hcard_ins]; exact le_max_right _ _
      · exact hnew_log
      · intro idx
        dsimp only
        by_cases hi : idx = hashBucket tbl.hlogCap b k
        · subst hi
          rw [Function.update_self, List.map_cons, List.nodup_cons]
          refine ⟨?_, hinv.buckets_nodup _⟩
          intro hcontra
          simp only [List.mem_map, Prod.exists] at hcontra
          rcases hcontra with ⟨a, w, haw, haeq⟩
          rw [haeq] at haw
          have hsome := ((hinv.mem_buckets_iff _ k w).mp haw).1
          rw [hk_none] at hsome
          cases hsome
        · rw [Function.update_of_ne hi]
          exact hinv.buckets_nodup idx
      · intro idx x w
        dsimp only
        by_cases hi : idx = hashBucket tbl.hlogCap b k
        · subst hi
          rw [Function.update_self, List.mem_cons, hinv.mem_buckets_iff]
          by_cases hxk : x = k
          · subst hxk
            simp only [Function.update_self, Prod.mk.injEq, true_and, hk_none,
              Option.some.injEq, and_true]
            exact ⟨fun h ↦ h.elim Eq.symm (fun h' ↦ by simp at h'), fun h ↦ Or.inl h.symm⟩
          · simp only [Prod.mk.injEq, hxk, false_and, false_or, Function.update_of_ne hxk]
        · rw [Function.update_of_ne hi, hinv.mem_buckets_iff]
          by_cases hxk : x = k
          · subst hxk
            simp only [hk_none, Function.update_self]
            exact ⟨fun h ↦ False.elim (by cases h.1), fun h ↦ absurd h.2.symm hi⟩
          · simp only [Function.update_of_ne hxk]
    · simp

/-- Specification lemma for `dynMapUpdateExisting_spec`. -/
theorem dynMapUpdateExisting_spec {w₀ : ℕ} {Val : Type*} {b : Fin (2 ^ (w₀ - 1))}
    {S : Finset (Fin (2 ^ w₀))} {valOf : Fin (2 ^ w₀) → Option Val}
    {peak : ℕ} {tbl : DynHashMap w₀ Val} (hinv : DynHashMapInv b S valOf peak tbl)
    {k : Fin (2 ^ w₀)} (hk : k ∈ S) (v : Val) :
    let res := dynMapUpdateExisting b tbl k v
    DynHashMapInv b S (Function.update valOf k (some v)) peak res.ret ∧
    res.time = (dynMapLookup b tbl k).time := by
  classical
  dsimp only [dynMapUpdateExisting, dynMapLookup]
  refine ⟨?_, rfl⟩
  have hdom_upd : ∀ x, x ∈ S ↔ (Function.update valOf k (some v) x).isSome := by
    intro x
    by_cases hx : x = k
    · subst hx; simp [hk]
    · simp [hx, hinv.dom_eq x]
  refine ⟨hinv.size_eq, hinv.peak_eq, hinv.card_le_peak, hinv.logCap_eq, hdom_upd, ?_, ?_⟩
  · intro idx
    dsimp only
    by_cases hi : idx = hashBucket tbl.hlogCap b k
    · subst hi
      rw [Function.update_self]
      have hmap : ((tbl.buckets (hashBucket tbl.hlogCap b k)).map
            (fun e ↦ if e.1 == k then (k, v) else e)).map Prod.fst =
          (tbl.buckets (hashBucket tbl.hlogCap b k)).map Prod.fst := by
        rw [List.map_map]
        refine List.map_congr_left (fun e _ ↦ ?_)
        by_cases h : e.1 = k <;> simp [h]
      rw [hmap]
      exact hinv.buckets_nodup _
    · rw [Function.update_of_ne hi]
      exact hinv.buckets_nodup idx
  · intro idx x w
    dsimp only
    by_cases hi : idx = hashBucket tbl.hlogCap b k
    · subst hi
      rw [Function.update_self, List.mem_map]
      by_cases hxk : x = k
      · subst hxk
        simp only [Function.update_self, Option.some.injEq, and_true]
        constructor
        · rintro ⟨e, _, heq⟩
          by_cases he : e.1 = x
          · simp only [he, beq_self_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
            exact heq.2
          · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at heq
            exact absurd (congrArg Prod.fst heq) he
        · intro hw
          subst hw
          obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp ((hinv.dom_eq x).mp hk)
          refine ⟨(x, v0), (hinv.mem_buckets_iff _ x v0).mpr ⟨hv0, rfl⟩, ?_⟩
          simp
      · rw [Function.update_of_ne hxk]
        constructor
        · rintro ⟨e, he, heq⟩
          by_cases h1 : e.1 = k
          · simp only [h1, beq_self_eq_true, ↓reduceIte] at heq
            exact absurd (congrArg Prod.fst heq) (Ne.symm hxk)
          · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte] at heq
            rw [heq] at he
            exact (hinv.mem_buckets_iff _ x w).mp he
        · intro hxw
          exact ⟨(x, w), (hinv.mem_buckets_iff _ x w).mpr hxw, by simp [beq_false_of_ne hxk]⟩
    · rw [Function.update_of_ne hi, hinv.mem_buckets_iff]
      by_cases hxk : x = k
      · subst hxk
        simp only [Function.update_self]
        exact ⟨fun h ↦ absurd h.2.symm hi, fun h ↦ absurd h.2.symm hi⟩
      · rw [Function.update_of_ne hxk]

/-- Deleting a key preserves the table's `logCap`. -/
theorem dynMapDelete_logCap {w₀ : ℕ} {Val : Type*} (b : Fin (2 ^ (w₀ - 1)))
    (tbl : DynHashMap w₀ Val) (k : Fin (2 ^ w₀)) :
    (dynMapDelete b tbl k).ret.logCap = tbl.logCap := by
  dsimp only [dynMapDelete]
  by_cases hmem : (tbl.buckets (hashBucket tbl.hlogCap b k)).any (fun e ↦ e.1 == k)
  · simp [hmem]
  · simp [hmem]

/-- Specification lemma for `dynMapDelete_spec`. -/
theorem dynMapDelete_spec {w₀ : ℕ} {Val : Type*} {b : Fin (2 ^ (w₀ - 1))}
    {S : Finset (Fin (2 ^ w₀))} {valOf : Fin (2 ^ w₀) → Option Val}
    {peak : ℕ} {tbl : DynHashMap w₀ Val} (hinv : DynHashMapInv b S valOf peak tbl)
    (k : Fin (2 ^ w₀)) :
    let res := dynMapDelete b tbl k
    DynHashMapInv b (S.erase k) (Function.update valOf k none) peak res.ret ∧
    res.time = (dynMapLookup b tbl k).time := by
  classical
  dsimp only [dynMapDelete, dynMapLookup]
  have hdom_del : ∀ x, x ∈ S.erase k ↔ (Function.update valOf k none x).isSome := by
    intro x
    by_cases hx : x = k
    · subst hx; simp
    · simp [hx, hinv.dom_eq x]
  split_ifs with hmem
  · obtain ⟨e0, he0, he0k⟩ := List.any_eq_true.mp hmem
    have hk_eq : e0.1 = k := beq_iff_eq.mp he0k
    have hmem0 : (k, e0.2) ∈ tbl.buckets (hashBucket tbl.hlogCap b k) := hk_eq ▸ he0
    have hkv : valOf k = some e0.2 := ((hinv.mem_buckets_iff _ k e0.2).mp hmem0).1
    have hkS : k ∈ S := (hinv.dom_eq k).mpr (by simp [hkv])
    refine ⟨?_, rfl⟩
    refine ⟨?_, hinv.peak_eq, Finset.card_erase_le.trans hinv.card_le_peak,
      hinv.logCap_eq, hdom_del, ?_, ?_⟩
    · simp [hinv.size_eq, Finset.card_erase_of_mem hkS]
    · intro idx
      dsimp only
      by_cases hi : idx = hashBucket tbl.hlogCap b k
      · subst hi
        rw [Function.update_self]
        have hmap_flt : ((tbl.buckets (hashBucket tbl.hlogCap b k)).filter
              (fun e ↦ e.1 != k)).map Prod.fst =
            ((tbl.buckets (hashBucket tbl.hlogCap b k)).map Prod.fst).filter (fun x ↦ x != k) := by
          induction tbl.buckets (hashBucket tbl.hlogCap b k) with
          | nil => simp
          | cons e es ih =>
            by_cases h : e.1 != k <;> simp [h, ih]
        rw [hmap_flt]
        exact (hinv.buckets_nodup _).filter _
      · rw [Function.update_of_ne hi]
        exact hinv.buckets_nodup idx
    · intro idx x w
      dsimp only
      by_cases hi : idx = hashBucket tbl.hlogCap b k
      · subst hi
        rw [Function.update_self, List.mem_filter, hinv.mem_buckets_iff]
        by_cases hxk : x = k
        · subst hxk; simp
        · simp [bne_iff_ne, hxk]
      · rw [Function.update_of_ne hi, hinv.mem_buckets_iff]
        by_cases hxk : x = k
        · subst hxk
          simp only [Function.update_self]
          exact ⟨fun h ↦ absurd h.2.symm hi, fun h ↦ absurd h.2.symm hi⟩
        · rw [Function.update_of_ne hxk]
  · have hkS : k ∉ S := by
      intro hkS
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((hinv.dom_eq k).mp hkS)
      have hmem' : (k, v) ∈ tbl.buckets (hashBucket tbl.hlogCap b k) :=
        (hinv.mem_buckets_iff _ k v).mpr ⟨hv, rfl⟩
      exact hmem (List.any_eq_true.mpr ⟨(k, v), hmem', by simp⟩)
    have hk_none : valOf k = none :=
      Option.not_isSome_iff_eq_none.mp (mt (hinv.dom_eq k).mpr hkS)
    have hupd_eq : Function.update valOf k none = valOf := by
      ext x
      by_cases hx : x = k
      · subst hx; simp [hk_none]
      · simp [Function.update_of_ne hx]
    rw [Finset.erase_eq_of_notMem hkS, hupd_eq]
    exact ⟨hinv, rfl⟩

/-- Specification lemma for `dynMapEntries_spec`. -/
theorem dynMapEntries_spec {w₀ : ℕ} {Val : Type*} {b : Fin (2 ^ (w₀ - 1))}
    {S : Finset (Fin (2 ^ w₀))} {valOf : Fin (2 ^ w₀) → Option Val}
    {peak : ℕ} {tbl : DynHashMap w₀ Val} (hinv : DynHashMapInv b S valOf peak tbl) :
    let res := dynMapEntries tbl
    (res.ret.map Prod.fst).Nodup ∧
    (∀ e ∈ res.ret, e.1 ∈ S ∧ valOf e.1 = some e.2) ∧
    (∀ k ∈ S, ∃ v, valOf k = some v ∧ (k, v) ∈ res.ret) ∧
    res.time = 2 ^ tbl.logCap + tbl.size := by
  dsimp only [dynMapEntries]
  refine ⟨?_, ?_, ?_, rfl⟩
  · rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun idx _ ↦ hinv.buckets_nodup idx, ?_⟩
    exact (List.nodup_finRange _).imp_of_mem (fun {i j} _ _ hij ↦ by
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro x hxi hxj
      simp only [List.mem_map, Prod.exists] at hxi hxj
      rcases hxi with ⟨x1, v1, h1, rfl⟩
      rcases hxj with ⟨x2, v2, h2, h2eq⟩
      have h1' := ((hinv.mem_buckets_iff i x1 v1).mp h1).2
      have h2' := ((hinv.mem_buckets_iff j x2 v2).mp h2).2
      rw [h2eq] at h2'
      exact hij (h1'.symm.trans h2'))
  · intro e he
    simp only [List.mem_flatMap, List.mem_finRange, true_and] at he
    rcases he with ⟨idx, hidx⟩
    have hv := ((hinv.mem_buckets_iff idx e.1 e.2).mp hidx).1
    exact ⟨(hinv.dom_eq e.1).mpr (by simp [hv]), hv⟩
  · intro k hk
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((hinv.dom_eq k).mp hk)
    refine ⟨v, hv, ?_⟩
    simp only [List.mem_flatMap, List.mem_finRange, true_and]
    exact ⟨hashBucket tbl.hlogCap b k, (hinv.mem_buckets_iff _ k v).mpr ⟨hv, rfl⟩⟩

/-- Scanning the empty hash map returns `[]`. -/
theorem dynMapEntries_empty_ret (w₀ : ℕ) (Val : Type*) :
    (dynMapEntries (dynMapEmpty w₀ Val)).ret = [] := by
  simp [dynMapEntries, dynMapEmpty]

/-- Scanning the empty hash map takes `1` step (for its `2 ^ 0 = 1` empty bucket). -/
theorem dynMapEntries_empty_time (w₀ : ℕ) (Val : Type*) :
    (dynMapEntries (dynMapEmpty w₀ Val)).time = 1 := by
  simp [dynMapEntries, dynMapEmpty]

/-- Splitting lemma for monadic `TimeM ℕ` folds starting from an arbitrary accumulator state. -/
theorem foldl_timeM_split {α β : Type*} (step : α → β → TimeM ℕ α) (L : List β)
    (m : TimeM ℕ α) :
    L.foldl (fun acc x ↦ acc >>= fun st ↦ step st x) m =
    let rest := L.foldl (fun acc x ↦ acc >>= fun st ↦ step st x) (pure m.ret)
    ⟨rest.ret, m.time + rest.time⟩ := by
  induction L generalizing m with
  | nil =>
    cases m
    simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (m >>= fun st ↦ step st x), ih ((pure m.ret : TimeM ℕ α) >>= fun st ↦ step st x)]
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure, zero_add]
    ext <;> simp [Nat.add_assoc]

/-- Abstract partial key-value map encoded by an active cell set `cells` and `boxOf`. -/
noncomputable def stateValOf {w₀ : ℕ} (enc : ℤ × ℤ → Fin (2 ^ w₀))
    (cells : Finset (ℤ × ℤ)) (boxOf : ℤ × ℤ → Option BoundingBox)
    (k : Fin (2 ^ w₀)) : Option ((ℤ × ℤ) × BoundingBox) := by
  classical
  exact if h : ∃ c ∈ cells, enc c = k then
    let c := Classical.choose h
    (boxOf c).map (c, ·)
  else none

/-- Evaluation of `stateValOf` at an active cell under injectivity on `cells`. -/
theorem stateValOf_eq_some_of_mem {w₀ : ℕ} (enc : ℤ × ℤ → Fin (2 ^ w₀))
    (cells : Finset (ℤ × ℤ)) (boxOf : ℤ × ℤ → Option BoundingBox)
    (hinj : Set.InjOn enc cells) {c : ℤ × ℤ} (hc : c ∈ cells) :
    stateValOf enc cells boxOf (enc c) = (boxOf c).map (c, ·) := by
  classical
  dsimp only [stateValOf]
  split_ifs with h
  · have hspec := Classical.choose_spec h
    have hceq : Classical.choose h = c := hinj hspec.1 hc hspec.2
    rw [hceq]
  · exact absurd ⟨c, hc, rfl⟩ h

/-- Evaluation of `stateValOf` at a key with no preimage in `cells`. -/
theorem stateValOf_eq_none_of_not_exists {w₀ : ℕ} (enc : ℤ × ℤ → Fin (2 ^ w₀))
    (cells : Finset (ℤ × ℤ)) (boxOf : ℤ × ℤ → Option BoundingBox)
    {k : Fin (2 ^ w₀)} (hnot : ∀ c ∈ cells, enc c ≠ k) :
    stateValOf enc cells boxOf k = none := by
  classical
  dsimp only [stateValOf]
  split_ifs with h
  · rcases h with ⟨c, hc, rfl⟩
    exact absurd rfl (hnot c hc)
  · rfl

/-- Updating `boxOf` on an existing active cell corresponds to `Function.update` on `stateValOf`. -/
theorem stateValOf_update {w₀ : ℕ} (enc : ℤ × ℤ → Fin (2 ^ w₀))
    (cells : Finset (ℤ × ℤ)) (boxOf : ℤ × ℤ → Option BoundingBox)
    (hinj : Set.InjOn enc cells) {c : ℤ × ℤ} (hc : c ∈ cells) (B : BoundingBox) :
    stateValOf enc cells (Function.update boxOf c (some B)) =
      Function.update (stateValOf enc cells boxOf) (enc c) (some (c, B)) := by
  ext k
  by_cases hk : k = enc c
  · subst hk
    rw [Function.update_self, stateValOf_eq_some_of_mem enc cells _ hinj hc]
    simp
  · rw [Function.update_of_ne hk]
    by_cases hex : ∃ c' ∈ cells, enc c' = k
    · rcases hex with ⟨c', hc', rfl⟩
      have hc'c : c' ≠ c := fun h ↦ hk (congrArg enc h)
      rw [stateValOf_eq_some_of_mem enc cells _ hinj hc',
        stateValOf_eq_some_of_mem enc cells _ hinj hc', Function.update_of_ne hc'c]
    · push Not at hex
      rw [stateValOf_eq_none_of_not_exists enc cells _ hex,
        stateValOf_eq_none_of_not_exists enc cells _ hex]

/-- Inserting a new cell with bounding box corresponds to `Function.update` on `stateValOf`. -/
theorem stateValOf_insert {w₀ : ℕ} (enc : ℤ × ℤ → Fin (2 ^ w₀))
    (cells : Finset (ℤ × ℤ)) (boxOf : ℤ × ℤ → Option BoundingBox)
    {c : ℤ × ℤ} (hinj : Set.InjOn enc (insert c cells : Finset (ℤ × ℤ)))
    (hc : c ∉ cells) (B : BoundingBox) :
    stateValOf enc (insert c cells) (Function.update boxOf c (some B)) =
      Function.update (stateValOf enc cells boxOf) (enc c) (some (c, B)) := by
  ext k
  by_cases hk : k = enc c
  · subst hk
    rw [Function.update_self,
      stateValOf_eq_some_of_mem enc (insert c cells) _ hinj (Finset.mem_insert_self _ _)]
    simp
  · rw [Function.update_of_ne hk]
    by_cases hex : ∃ c' ∈ cells, enc c' = k
    · rcases hex with ⟨c', hc', rfl⟩
      have hc'c : c' ≠ c := fun h ↦ hk (congrArg enc h)
      have hinj_sub : Set.InjOn enc cells := hinj.mono (by simp)
      rw [stateValOf_eq_some_of_mem enc (insert c cells) _ hinj (Finset.mem_insert_of_mem hc'),
        stateValOf_eq_some_of_mem enc cells _ hinj_sub hc',
        Function.update_of_ne hc'c]
    · push Not at hex
      have hex' : ∀ c' ∈ insert c cells, enc c' ≠ k := by
        intro c' hc'
        rcases Finset.mem_insert.mp hc' with rfl | hc'
        · exact Ne.symm hk
        · exact hex c' hc'
      rw [stateValOf_eq_none_of_not_exists enc (insert c cells) _ hex',
        stateValOf_eq_none_of_not_exists enc cells _ hex]

attribute [nolint defsWithUnderscore]
  cellSetNeighborhood DynHashMap.logCap DynHashMap.size DynHashMap.peakSize
  DynHashMap.buckets dynMapSpace dynMapEmpty dynMapLookup dynMapRehash
  dynMapInsertNew dynMapUpdateExisting dynMapDelete dynMapEntries chainBound
  stateValOf

end Papers.arxiv_2205_01716
