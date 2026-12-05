module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alif Ahmed, Farzana Ahmed Siddique, Kevin
   Skadron, "GraphTango: A Hybrid Representation Format for Efficient Streaming Graph Updates
   and Analysis", arXiv:2212.11935, https://arxiv.org/abs/2212.11935. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# GraphTango Thresholds, Vertex Classification, and Cache-Line Partition Alignment

This module formalizes the threshold formulas, degree-based vertex classification, and
cache-line-aligned vertex partitioning from Alif Ahmed, Farzana Ahmed Siddique, and Kevin Skadron,
*GraphTango: A Hybrid Representation Format for Efficient Streaming Graph Updates and Analysis*
(`arXiv:2212.11935`, Sections 3, 5.3, 5.4, and 6.1, `main.tex:270-290, 448-464, 499`).

## Main definitions

* `Papers.arxiv_2212_11935.thresholdTH0`: the low-degree inline-edge threshold
  `TH₀ = ⌊(CACHE_LINE_SIZE - sizeof(deg)) / sizeof(e)⌋` (`main.tex:273`).
* `Papers.arxiv_2212_11935.strictNextPow2`: the smallest power of two strictly exceeding a
  threshold, used for the `Type1 → Type2` initial adjacency-list capacity (`main.tex:318`).
* `Papers.arxiv_2212_11935.thresholdTH1`: the medium-to-high-degree rule-of-thumb threshold
  `TH₁ = 2 ^ ⌈log₂ (3 * edgesPerCacheLine)⌉` (Equation `eq:th1`, `main.tex:460`).
* `Papers.arxiv_2212_11935.VertexType` and `vertexTypeOf`: three-tier vertex classification
  (`type1`, `type2`, `type3`) determined by vertex degree against `TH₀` and `TH₁`
  (`main.tex:272-289`).
* `Papers.arxiv_2212_11935.partitionOf` and `cacheLineOf`: chunked vertex partition index and
  cache-line index (`main.tex:450-453`).

## Main results

* `thresholdTH0_fits_cacheLine` and `thresholdTH0_maximal`: `TH₀` is the exact maximum number of
  edges fitting alongside the degree field inside a single cache line.
* `thresholdTH0_unweighted_64`, `thresholdTH0_weighted_64`, `thresholdTH1_unweighted_64`:
  concrete parameter verifications for 64-byte cache lines (`TH₀ = 7`, `TH₀ = 3`, `TH₁ = 32`,
  `main.tex:275, 499`).
* `thresholdTH1_bounds` and `thresholdTH0_lt_thresholdTH1`: `3 * E ≤ TH₁ < 6 * E` and `TH₀ < TH₁`
  whenever at least one edge fits in a cache line.
* `no_false_sharing_iff_dvd`: two vertices in distinct partitions never share a cache line if and
  only if the number of elements per cache line divides the partition size (`main.tex:452`).
-/

public section

namespace Papers.arxiv_2212_11935

/-- The low-degree inline-edge capacity threshold
`TH₀ = ⌊(cacheLineSize - degSize) / edgeSize⌋` (`main.tex:273`). -/
def thresholdTH0 (cacheLineSize degSize edgeSize : ℕ) : ℕ :=
  (cacheLineSize - degSize) / edgeSize

/-- The smallest power of two strictly greater than `n`, matching the `Type1 → Type2` initial
adjacency-list capacity `nextPow2(TH₀)` (`main.tex:318`) so that `TH₀ + 1` edges fit. -/
def strictNextPow2 (n : ℕ) : ℕ :=
  2 ^ Nat.clog 2 (n + 1)

/-- The rule-of-thumb medium-to-high-degree threshold
`TH₁ = 2 ^ ⌈log₂ (3 * edgesPerCacheLine)⌉` (Equation `eq:th1`, `main.tex:460`). -/
def thresholdTH1 (edgesPerCacheLine : ℕ) : ℕ :=
  2 ^ Nat.clog 2 (3 * edgesPerCacheLine)

/-- The three GraphTango vertex storage formats (`main.tex:272-289`):
* `type1`: low-degree vertices (`deg ≤ TH₀`) with edges stored inline in metadata;
* `type2`: medium-degree vertices (`TH₀ < deg ≤ TH₁`) stored in a contiguous adjacency list;
* `type3`: high-degree vertices (`deg > TH₁`) stored in an adjacency list plus a hash table. -/
inductive VertexType where
  /-- Low-degree vertex (`deg ≤ TH₀`): edges stored inline in the cache-line metadata. -/
  | type1
  /-- Medium-degree vertex (`TH₀ < deg ≤ TH₁`): edges stored in a dynamic adjacency list. -/
  | type2
  /-- High-degree vertex (`deg > TH₁`): adjacency list paired with an open-addressed hash table. -/
  | type3
  deriving DecidableEq, Repr

/-- Classify a vertex into `type1`, `type2`, or `type3` from its current degree `deg` and
thresholds `th0`, `th1` (`main.tex:272-289`). -/
def vertexTypeOf (th0 th1 deg : ℕ) : VertexType :=
  if deg ≤ th0 then .type1
  else if deg ≤ th1 then .type2
  else .type3

/-- Chunked partition index of vertex `v` for fixed partition size `partSize` (`main.tex:450`). -/
def partitionOf (partSize v : ℕ) : ℕ :=
  v / partSize

/-- Cache-line index of vertex `v` when `elemsPerLine` array entries occupy one cache line
(`main.tex:452`). -/
def cacheLineOf (elemsPerLine v : ℕ) : ℕ :=
  v / elemsPerLine

/-! ### Threshold `TH₀` properties -/

/-- `TH₀` edges together with the `deg` metadata field fit inside a single cache line
(`main.tex:272-275`). -/
theorem thresholdTH0_fits_cacheLine {cacheLineSize degSize edgeSize : ℕ}
    (hdeg : degSize ≤ cacheLineSize) :
    edgeSize * thresholdTH0 cacheLineSize degSize edgeSize + degSize ≤ cacheLineSize := by
  have hmul : edgeSize * ((cacheLineSize - degSize) / edgeSize) ≤ cacheLineSize - degSize :=
    Nat.mul_div_le (cacheLineSize - degSize) edgeSize
  dsimp only [thresholdTH0]
  omega

/-- `TH₀` is maximal: storing `TH₀ + 1` edges alongside the `deg` field strictly overflows one
cache line (`main.tex:273`). -/
theorem thresholdTH0_maximal {cacheLineSize degSize edgeSize : ℕ}
    (hedge : 0 < edgeSize) (hdeg : degSize ≤ cacheLineSize) :
    cacheLineSize < edgeSize * (thresholdTH0 cacheLineSize degSize edgeSize + 1) + degSize := by
  have hlt : cacheLineSize - degSize <
      edgeSize * ((cacheLineSize - degSize) / edgeSize + 1) := by
    have hmod := Nat.mod_lt (cacheLineSize - degSize) hedge
    have hdiv := Nat.div_add_mod (cacheLineSize - degSize) edgeSize
    linarith
  dsimp only [thresholdTH0]
  omega

/-- Every count of edges fitting alongside `deg` inside one cache line is bounded by `TH₀`. -/
theorem le_thresholdTH0_iff {cacheLineSize degSize edgeSize k : ℕ}
    (hedge : 0 < edgeSize) (hdeg : degSize ≤ cacheLineSize) :
    k ≤ thresholdTH0 cacheLineSize degSize edgeSize ↔
      edgeSize * k + degSize ≤ cacheLineSize := by
  dsimp only [thresholdTH0]
  constructor
  · intro hk
    have h1 := Nat.mul_le_mul_left edgeSize hk
    have h2 := Nat.mul_div_le (cacheLineSize - degSize) edgeSize
    omega
  · intro hfit
    exact (Nat.le_div_iff_mul_le hedge).mpr (by rw [Nat.mul_comm]; omega)

/-- Concrete unweighted 64-byte cache-line threshold (`main.tex:275, 499`): with 8-byte `deg` and
8-byte edges, `TH₀ = 7`. -/
theorem thresholdTH0_unweighted_64 : thresholdTH0 64 8 8 = 7 := by
  decide

/-- Concrete weighted 64-byte cache-line threshold (`main.tex:499`): with 8-byte `deg` and
16-byte `(dst, prop)` edges, `TH₀ = 3`. -/
theorem thresholdTH0_weighted_64 : thresholdTH0 64 8 16 = 3 := by
  decide

/-! ### `strictNextPow2` and `TH₁` properties -/

/-- `strictNextPow2 n` is always strictly greater than `n` (so `n + 1` edges fit). -/
theorem lt_strictNextPow2 (n : ℕ) : n < strictNextPow2 n := by
  have hle : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) :=
    Nat.le_pow_clog (by decide : 1 < 2) (n + 1)
  dsimp only [strictNextPow2]
  omega

/-- `strictNextPow2 n` is always positive. -/
theorem strictNextPow2_pos (n : ℕ) : 0 < strictNextPow2 n :=
  Nat.lt_of_le_of_lt (Nat.zero_le n) (lt_strictNextPow2 n)

/-- For `n ≥ 1`, `strictNextPow2 n` is at most `2 * n`. -/
theorem strictNextPow2_le_two_mul {n : ℕ} (hn : 1 ≤ n) : strictNextPow2 n ≤ 2 * n := by
  dsimp only [strictNextPow2]
  have hpos : 0 < Nat.clog 2 (n + 1) := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hlt : 2 ^ (Nat.clog 2 (n + 1) - 1) < n + 1 :=
    Nat.pow_pred_clog_lt_self 2 (by omega)
  have hpow : 2 ^ Nat.clog 2 (n + 1) = 2 * 2 ^ (Nat.clog 2 (n + 1) - 1) := by
    cases h : Nat.clog 2 (n + 1) with
    | zero => omega
    | succ k => simp [Nat.pow_succ, Nat.mul_comm]
  omega

/-- `strictNextPow2 7 = 8` for unweighted 64-byte graphs (`main.tex:318`). -/
theorem strictNextPow2_seven : strictNextPow2 7 = 8 := by
  decide

/-- `strictNextPow2 3 = 4` for weighted 64-byte graphs (`main.tex:318`). -/
theorem strictNextPow2_three : strictNextPow2 3 = 4 := by
  decide

/-- Equation `eq:th1` (`main.tex:460`) always produces a power of two at least
`3 * edgesPerCacheLine`. -/
theorem three_mul_le_thresholdTH1 (edgesPerCacheLine : ℕ) :
    3 * edgesPerCacheLine ≤ thresholdTH1 edgesPerCacheLine :=
  Nat.le_pow_clog (by decide : 1 < 2) (3 * edgesPerCacheLine)

/-- For `edgesPerCacheLine ≥ 1`, Equation `eq:th1` satisfies
`3 * edgesPerCacheLine ≤ TH₁ < 6 * edgesPerCacheLine` (`main.tex:460-463`). -/
theorem thresholdTH1_bounds {edgesPerCacheLine : ℕ} (hE : 1 ≤ edgesPerCacheLine) :
    3 * edgesPerCacheLine ≤ thresholdTH1 edgesPerCacheLine ∧
      thresholdTH1 edgesPerCacheLine < 6 * edgesPerCacheLine := by
  refine ⟨three_mul_le_thresholdTH1 edgesPerCacheLine, ?_⟩
  dsimp only [thresholdTH1]
  have hpos : 0 < Nat.clog 2 (3 * edgesPerCacheLine) :=
    Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hlt : 2 ^ (Nat.clog 2 (3 * edgesPerCacheLine) - 1) < 3 * edgesPerCacheLine :=
    Nat.pow_pred_clog_lt_self 2 (by omega)
  have hpow : 2 ^ Nat.clog 2 (3 * edgesPerCacheLine) =
      2 * 2 ^ (Nat.clog 2 (3 * edgesPerCacheLine) - 1) := by
    cases h : Nat.clog 2 (3 * edgesPerCacheLine) with
    | zero => omega
    | succ k => simp [Nat.pow_succ, Nat.mul_comm]
  omega

/-- Concrete unweighted 64-byte `TH₁` value (`main.tex:499`): with 8 edges per 64-byte cache line,
Equation `eq:th1` yields `TH₁ = 2 ^ ⌈log₂ 24⌉ = 32`. -/
theorem thresholdTH1_unweighted_64 : thresholdTH1 8 = 32 := by
  decide

/-- Concrete weighted 64-byte `TH₁` value: with 4 16-byte edges per 64-byte cache line,
Equation `eq:th1` yields `TH₁ = 2 ^ ⌈log₂ 12⌉ = 16`. -/
theorem thresholdTH1_weighted_64 : thresholdTH1 4 = 16 := by
  decide

/-- Whenever a cache line holds at least one edge (`edgeSize ≤ cacheLineSize`, `0 < edgeSize`),
the inline threshold `TH₀` is strictly smaller than `TH₁` and `strictNextPow2 TH₀ ≤ TH₁`. -/
theorem strictNextPow2_thresholdTH0_le_thresholdTH1 {cacheLineSize degSize edgeSize : ℕ}
    (hedge : 0 < edgeSize) (hfit : edgeSize ≤ cacheLineSize) :
    strictNextPow2 (thresholdTH0 cacheLineSize degSize edgeSize) ≤
      thresholdTH1 (cacheLineSize / edgeSize) := by
  have hE : 1 ≤ cacheLineSize / edgeSize :=
    (Nat.le_div_iff_mul_le hedge).mpr (by omega)
  have hth0_le : thresholdTH0 cacheLineSize degSize edgeSize ≤ cacheLineSize / edgeSize :=
    Nat.div_le_div_right (Nat.sub_le cacheLineSize degSize)
  have hle : thresholdTH0 cacheLineSize degSize edgeSize + 1 ≤
      3 * (cacheLineSize / edgeSize) := by
    omega
  dsimp only [strictNextPow2, thresholdTH1]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.clog_mono_right 2 hle)

/-- Under the same cache-line fit condition, `TH₀ < TH₁`. -/
theorem thresholdTH0_lt_thresholdTH1 {cacheLineSize degSize edgeSize : ℕ}
    (hedge : 0 < edgeSize) (hfit : edgeSize ≤ cacheLineSize) :
    thresholdTH0 cacheLineSize degSize edgeSize <
      thresholdTH1 (cacheLineSize / edgeSize) :=
  lt_of_lt_of_le (lt_strictNextPow2 _)
    (strictNextPow2_thresholdTH0_le_thresholdTH1 hedge hfit)

/-! ### Vertex type classification -/

/-- A vertex is classified as `type1` iff `deg ≤ th0` (`main.tex:272`). -/
@[simp]
theorem vertexTypeOf_eq_type1_iff (th0 th1 deg : ℕ) :
    vertexTypeOf th0 th1 deg = .type1 ↔ deg ≤ th0 := by
  unfold vertexTypeOf
  split_ifs <;> simp_all

/-- A vertex is classified as `type2` iff `th0 < deg` and `deg ≤ th1` (`main.tex:277`). -/
theorem vertexTypeOf_eq_type2_iff (th0 th1 deg : ℕ) :
    vertexTypeOf th0 th1 deg = .type2 ↔ th0 < deg ∧ deg ≤ th1 := by
  unfold vertexTypeOf
  split_ifs <;> simp_all

/-- A vertex is classified as `type3` iff `th0 < deg` and `th1 < deg` (simply `th1 < deg` when
`th0 ≤ th1`, `main.tex:287`). -/
theorem vertexTypeOf_eq_type3_iff {th0 th1 deg : ℕ} (hth : th0 ≤ th1) :
    vertexTypeOf th0 th1 deg = .type3 ↔ th1 < deg := by
  unfold vertexTypeOf
  split_ifs with h1 h2
  · simp; omega
  · simp; omega
  · simp; omega

/-- Every degree falls into exactly one of `type1`, `type2`, or `type3` when `th0 ≤ th1`. -/
theorem vertexTypeOf_trichotomy {th0 th1 : ℕ} (hth : th0 ≤ th1) (deg : ℕ) :
    (deg ≤ th0 ∧ vertexTypeOf th0 th1 deg = .type1) ∨
    (th0 < deg ∧ deg ≤ th1 ∧ vertexTypeOf th0 th1 deg = .type2) ∨
    (th1 < deg ∧ vertexTypeOf th0 th1 deg = .type3) := by
  by_cases h1 : deg ≤ th0
  · exact Or.inl ⟨h1, (vertexTypeOf_eq_type1_iff th0 th1 deg).mpr h1⟩
  · by_cases h2 : deg ≤ th1
    · exact Or.inr (Or.inl ⟨by omega, h2,
        (vertexTypeOf_eq_type2_iff th0 th1 deg).mpr ⟨by omega, h2⟩⟩)
    · exact Or.inr (Or.inr ⟨by omega,
        (vertexTypeOf_eq_type3_iff hth).mpr (by omega)⟩)

/-! ### Partition alignment and false-sharing freedom (`main.tex:448-453`) -/

/-- **Zero False Sharing (`main.tex:452`)**: if `elemsPerLine ∣ partSize`, then any two vertices
assigned to distinct partitions reside on distinct cache lines. -/
theorem no_false_sharing_of_dvd {elemsPerLine partSize u v : ℕ}
    (hdvd : elemsPerLine ∣ partSize)
    (hpart : partitionOf partSize u ≠ partitionOf partSize v) :
    cacheLineOf elemsPerLine u ≠ cacheLineOf elemsPerLine v := by
  rcases hdvd with ⟨k, rfl⟩
  intro hline
  apply hpart
  dsimp only [partitionOf, cacheLineOf] at hline ⊢
  rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  exact congrArg (· / k) hline

/-- **Sharpness of Divisibility for False Sharing**: if `0 < elemsPerLine`, `0 < partSize`, and
`¬ (elemsPerLine ∣ partSize)`, then the boundary vertices `partSize - 1` and `partSize` belong to
distinct partitions yet share the exact same cache line. -/
theorem exists_false_sharing_of_not_dvd {elemsPerLine partSize : ℕ}
    (hL : 0 < elemsPerLine) (hP : 0 < partSize) (hndvd : ¬ elemsPerLine ∣ partSize) :
    ∃ u v : ℕ, partitionOf partSize u ≠ partitionOf partSize v ∧
      cacheLineOf elemsPerLine u = cacheLineOf elemsPerLine v := by
  refine ⟨partSize - 1, partSize, ?_, ?_⟩
  · dsimp only [partitionOf]
    rw [Nat.div_eq_of_lt (by omega : partSize - 1 < partSize), Nat.div_self hP]
    exact Nat.zero_ne_one
  · dsimp only [cacheLineOf]
    have hrem : 0 < partSize % elemsPerLine := by
      have h0 : partSize % elemsPerLine ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
      omega
    have hdiv := Nat.div_add_mod partSize elemsPerLine
    have hmod_lt := Nat.mod_lt partSize hL
    have heq : partSize - 1 = elemsPerLine * (partSize / elemsPerLine) +
        (partSize % elemsPerLine - 1) := by
      omega
    rw [heq, Nat.mul_add_div hL, Nat.div_eq_of_lt (by omega : partSize % elemsPerLine - 1 <
      elemsPerLine), Nat.add_zero]

/-- Complete characterization of false-sharing freedom for chunked vertex partitioning
(`main.tex:452`): distinct partitions never share a cache line iff `elemsPerLine ∣ partSize`. -/
theorem no_false_sharing_iff_dvd {elemsPerLine partSize : ℕ}
    (hL : 0 < elemsPerLine) (hP : 0 < partSize) :
    (∀ u v : ℕ, partitionOf partSize u ≠ partitionOf partSize v →
      cacheLineOf elemsPerLine u ≠ cacheLineOf elemsPerLine v) ↔
      elemsPerLine ∣ partSize := by
  constructor
  · intro h
    by_contra hndvd
    obtain ⟨u, v, hp, hl⟩ := exists_false_sharing_of_not_dvd hL hP hndvd
    exact h u v hp hl
  · intro hdvd u v hp
    exact no_false_sharing_of_dvd hdvd hp

/-- Paper configuration witness (`main.tex:452`): with 8 elements per 64-byte cache line and
partition size 512, distinct partitions never experience false sharing. -/
theorem paper_partition_no_false_sharing (u v : ℕ)
    (hpart : partitionOf 512 u ≠ partitionOf 512 v) :
    cacheLineOf 8 u ≠ cacheLineOf 8 v :=
  no_false_sharing_of_dvd ⟨64, rfl⟩ hpart

/-- Non-degenerate joint witness on the paper's default 64-byte unweighted parameters
(`TH₀ = 7`, `nextPow2(TH₀) = 8`, `TH₁ = 32`, `partSize = 512`). -/
theorem paper_thresholds_witness :
    thresholdTH0 64 8 8 = 7 ∧
    strictNextPow2 (thresholdTH0 64 8 8) = 8 ∧
    thresholdTH1 8 = 32 ∧
    vertexTypeOf 7 32 5 = .type1 ∧
    vertexTypeOf 7 32 16 = .type2 ∧
    vertexTypeOf 7 32 64 = .type3 ∧
    cacheLineOf 8 511 ≠ cacheLineOf 8 512 := by
  refine ⟨thresholdTH0_unweighted_64, by decide, thresholdTH1_unweighted_64,
    by decide, by decide, by decide, ?_⟩
  exact paper_partition_no_false_sharing 511 512 (by decide)

end Papers.arxiv_2212_11935
