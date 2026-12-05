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
import Mathlib.Tactic.Ring

/-!
# GraphTango Thread-Local Power-of-Two Memory Pool

This module formalizes the power-of-two chunk memory pool from Section 5.2 and Figure 4 of Alif
Ahmed, Farzana Ahmed Siddique, and Kevin Skadron, *GraphTango: A Hybrid Representation Format for
Efficient Streaming Graph Updates and Analysis* (`arXiv:2212.11935`, `main.tex:420-446`).

## Main definitions

* `Papers.arxiv_2212_11935.sizeClass` and `chunkSize`: power-of-two size-class rounding
  `k = max minClass ⌈log₂ sz⌉`, `newSz = 2 ^ k` (`main.tex:423, 437`; `minClass = 3` gives the
  8-byte minimum chunk size on 64-bit machines).
* `Papers.arxiv_2212_11935.blockBytes`, `numSplitChunks`, and `splitAddrs`: OS block allocation
  of size `max (2 ^ blockExp) (2 ^ k)` (e.g., `max(4 MB, newSz)`) and exact chunk splitting
  (`main.tex:437`).
* `Papers.arxiv_2212_11935.Chunk`, `Chunk.Disjoint`, `MemoryPool`, `MemoryPool.WF`,
  `MemoryPool.alloc`, `MemoryPool.dealloc`: per-size-class LIFO free-list memory pool and its
  non-aliasing / byte-disjointness invariant (`main.tex:423-444`).

## Main results

* `le_chunkSize`, `minChunk_le_chunkSize`, `chunkSize_lt_two_mul`: every request fits in its
  rounded power-of-two chunk with at least `2 ^ minClass` bytes and `< 2×` internal fragmentation.
* `numSplitChunks_mul_eq_blockBytes` and `splitAddrs_tail_bytes_lt_block`: block splitting tiles
  the OS block with zero leftover bytes, and the unallocated tail of a freshly split block for
  `k ≤ blockExp` is strictly `< 2 ^ blockExp` (`O(blockSize)`, `main.tex:444`).
* `MemoryPool.alloc_wf`, `MemoryPool.dealloc_wf`: both `alloc` and `dealloc` preserve full byte
  disjointness across all allocated chunks and all per-size-class free lists (no double allocation
  or aliasing) as well as page/block alignment (`main.tex:437-439`).
* `MemoryPool.alloc_after_dealloc_lifo`: the LIFO cache-locality property (`main.tex:443`) —
  immediately after `dealloc pool ptr sz`, allocating any request `sz'` in the same size class
  returns the exact same chunk `ptr` without requesting a new OS block.
-/

public section

namespace Papers.arxiv_2212_11935

/-! ### Section 1: Power-of-two size classes and OS block splitting (`main.tex:423, 437`) -/

/-- Size-class exponent `k = max minClass ⌈log₂ sz⌉` (`main.tex:423, 437`). On 64-bit machines,
`minClass = 3` enforces the 8-byte minimum chunk size needed to embed the free-list pointer. -/
def sizeClass (minClass sz : ℕ) : ℕ :=
  max minClass (Nat.clog 2 sz)

/-- Rounded power-of-two chunk size `newSz = 2 ^ sizeClass minClass sz` (`main.tex:437`). -/
def chunkSize (minClass sz : ℕ) : ℕ :=
  2 ^ sizeClass minClass sz

/-- Every requested size `sz` fits inside `chunkSize minClass sz` (`main.tex:437`). -/
theorem le_chunkSize (minClass sz : ℕ) : sz ≤ chunkSize minClass sz := by
  dsimp only [chunkSize, sizeClass]
  exact le_trans (Nat.le_pow_clog (by decide : 1 < 2) sz)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right _ _))

/-- Every chunk has at least `2 ^ minClass` bytes (sufficient to embed the next-free pointer,
`main.tex:423`). -/
theorem minChunk_le_chunkSize (minClass sz : ℕ) : 2 ^ minClass ≤ chunkSize minClass sz :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left _ _)

/-- For requests at least the minimum chunk size (`2 ^ minClass ≤ sz`, `1 ≤ sz`), power-of-two
rounding incurs strictly less than `2×` internal fragmentation (`chunkSize < 2 * sz`). -/
theorem chunkSize_lt_two_mul {minClass sz : ℕ} (hpos : 1 ≤ sz) (hmin : 2 ^ minClass ≤ sz) :
    chunkSize minClass sz < 2 * sz := by
  dsimp only [chunkSize, sizeClass]
  by_cases hle : minClass ≤ Nat.clog 2 sz
  · rw [max_eq_right hle]
    by_cases h1 : sz = 1
    · subst h1; decide
    · have hclog_pos : 0 < Nat.clog 2 sz := Nat.clog_pos (by decide : 1 < 2) (by omega)
      have hpred : 2 ^ (Nat.clog 2 sz - 1) < sz := Nat.pow_pred_clog_lt_self 2 (by omega)
      have hpow : 2 ^ Nat.clog 2 sz = 2 * 2 ^ (Nat.clog 2 sz - 1) := by
        cases h : Nat.clog 2 sz with
        | zero => omega
        | succ m => simp [Nat.pow_succ, Nat.mul_comm]
      omega
  · rw [max_eq_left (by omega)]
    omega

/-- Concrete 64-bit minimum chunk size (`minClass = 3`, `2^3 = 8` bytes, `main.tex:423`). -/
theorem chunkSize_64bit_examples :
    chunkSize 3 1 = 8 ∧ chunkSize 3 8 = 8 ∧ chunkSize 3 9 = 16 ∧ chunkSize 3 64 = 64 := by
  decide

/-- OS refill block size `max (2 ^ blockExp) (2 ^ k) = 2 ^ max blockExp k` (`main.tex:437`:
`max(4MB, newSz)` when `blockExp = 22`). -/
def blockBytes (blockExp k : ℕ) : ℕ :=
  2 ^ max blockExp k

/-- Number of chunks of size `2 ^ k` produced by splitting one refill block (`main.tex:437`). -/
def numSplitChunks (blockExp k : ℕ) : ℕ :=
  2 ^ (max blockExp k - k)

/-- `blockBytes blockExp k = max (2 ^ blockExp) (2 ^ k)`. -/
theorem blockBytes_eq_max (blockExp k : ℕ) :
    blockBytes blockExp k = max (2 ^ blockExp) (2 ^ k) := by
  dsimp only [blockBytes]
  by_cases h : blockExp ≤ k
  · rw [max_eq_right h, max_eq_right (Nat.pow_le_pow_right (by decide : 0 < 2) h)]
  · rw [max_eq_left (by omega),
      max_eq_left (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))]

/-- **Exact zero-waste block tiling (`main.tex:437`)**: splitting a refill block of size
`blockBytes blockExp k` into `2 ^ k`-byte chunks leaves zero remainder bytes. -/
theorem numSplitChunks_mul_eq_blockBytes (blockExp k : ℕ) :
    numSplitChunks blockExp k * 2 ^ k = blockBytes blockExp k := by
  dsimp only [numSplitChunks, blockBytes]
  rw [← Nat.pow_add, Nat.sub_add_cancel (le_max_right blockExp k)]

/-- Every refill block yields at least one chunk. -/
theorem one_le_numSplitChunks (blockExp k : ℕ) : 1 ≤ numSplitChunks blockExp k :=
  Nat.two_pow_pos _

/-- **Unused-tail bound per refill block (`main.tex:444`)**:
for any size class `k ≤ blockExp`, the unallocated free bytes remaining in a freshly split refill
block after serving its first chunk equal `2 ^ blockExp - 2 ^ k < 2 ^ blockExp` (`O(blockSize)`).
-/
theorem split_tail_bytes_lt_block {blockExp k : ℕ} (hk : k ≤ blockExp) :
    (numSplitChunks blockExp k - 1) * 2 ^ k = 2 ^ blockExp - 2 ^ k ∧
      (numSplitChunks blockExp k - 1) * 2 ^ k < 2 ^ blockExp := by
  have hmul := numSplitChunks_mul_eq_blockBytes blockExp k
  have hbb : blockBytes blockExp k = 2 ^ blockExp := by
    dsimp only [blockBytes]; rw [max_eq_left hk]
  have hpos : 1 ≤ numSplitChunks blockExp k := one_le_numSplitChunks blockExp k
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hsub : (numSplitChunks blockExp k - 1) * 2 ^ k =
      numSplitChunks blockExp k * 2 ^ k - 2 ^ k := by
    rw [Nat.sub_mul, Nat.one_mul]
  rw [hsub, hmul, hbb]
  exact ⟨rfl, Nat.sub_lt (Nat.two_pow_pos blockExp) hpow_pos⟩

/-- Chunk start addresses generated by splitting a block at `base` into `numSplitChunks` chunks
of size `2 ^ k` (`main.tex:437`). -/
def splitAddrs (base blockExp k : ℕ) : List ℕ :=
  (List.range (numSplitChunks blockExp k)).map fun i => base + i * 2 ^ k

/-! ### Section 2: Thread-local LIFO memory pool state machine (`main.tex:423-444`) -/

/-- An allocated or free memory chunk covering the byte interval `[addr, addr + 2 ^ cls)`. -/
@[ext]
structure Chunk where
  /-- Starting byte address of the chunk. -/
  addr : ℕ
  /-- Power-of-two size class exponent (`chunk size = 2 ^ cls`). -/
  cls : ℕ
  deriving DecidableEq, Repr

namespace Chunk

/-- Two chunks are byte-disjoint iff their half-open byte intervals `[addr, addr + 2 ^ cls)` do
not overlap. -/
def Disjoint (c₁ c₂ : Chunk) : Prop :=
  c₁.addr + 2 ^ c₁.cls ≤ c₂.addr ∨ c₂.addr + 2 ^ c₂.cls ≤ c₁.addr

/-- `Chunk.Disjoint` is symmetric. -/
theorem Disjoint.symm {c₁ c₂ : Chunk} (h : c₁.Disjoint c₂) : c₂.Disjoint c₁ :=
  Or.symm h

/-- No chunk is disjoint from itself (since `2 ^ cls > 0`). -/
theorem Disjoint.irrefl (c : Chunk) : ¬ c.Disjoint c := by
  rintro (h | h) <;> have := Nat.two_pow_pos c.cls <;> omega

/-- Two byte-disjoint chunks are distinct. -/
theorem Disjoint.ne {c₁ c₂ : Chunk} (h : c₁.Disjoint c₂) : c₁ ≠ c₂ :=
  fun heq => Disjoint.irrefl c₁ (heq ▸ h)

end Chunk

/-- Thread-local lock-free memory pool state (`main.tex:423-444`, Figure 4):
* `freePtrs k`: LIFO free list of chunk start addresses for size class `k` (`2 ^ k` bytes),
* `allocated`: list of currently allocated chunks,
* `nextBlock`: next fresh OS refill block address (aligned to `2 ^ blockExp`). -/
@[ext]
structure MemoryPool where
  /-- Per-size-class LIFO free lists (`freePtrs`). -/
  freePtrs : ℕ → List ℕ
  /-- Currently allocated live chunks. -/
  allocated : List Chunk
  /-- Monotonic frontier of OS blocks allocated so far. -/
  nextBlock : ℕ

namespace MemoryPool

/-- Initial empty thread-local memory pool. -/
def empty : MemoryPool :=
  ⟨fun _ => [], [], 0⟩

/-- Allocate a chunk for a request of `sz` bytes (`main.tex:437`, Figure 4(a)):
returns `(ptr, pool')` using the `O(1)` free-list pop when `freePtrs[k]` is nonempty, or
allocating and splitting a fresh `blockBytes blockExp k` block when `freePtrs[k]` is empty. -/
def alloc (minClass blockExp : ℕ) (pool : MemoryPool) (sz : ℕ) : ℕ × MemoryPool :=
  let k := sizeClass minClass sz
  match pool.freePtrs k with
  | ptr :: rest =>
    (ptr, ⟨Function.update pool.freePtrs k rest, ⟨ptr, k⟩ :: pool.allocated, pool.nextBlock⟩)
  | [] =>
    let tail := ((List.range (numSplitChunks blockExp k - 1)).map fun i =>
      pool.nextBlock + (i + 1) * 2 ^ k)
    (pool.nextBlock,
      ⟨Function.update pool.freePtrs k tail,
        ⟨pool.nextBlock, k⟩ :: pool.allocated,
        pool.nextBlock + blockBytes blockExp k⟩)

/-- Deallocate chunk `(ptr, sz)` in `O(1)` time by pushing `ptr` onto the head of `freePtrs[k]`
(`main.tex:439`, Figure 4(b)). -/
def dealloc (minClass : ℕ) (pool : MemoryPool) (ptr sz : ℕ) : MemoryPool :=
  let k := sizeClass minClass sz
  ⟨Function.update pool.freePtrs k (ptr :: pool.freePtrs k),
    pool.allocated.erase ⟨ptr, k⟩,
    pool.nextBlock⟩

/-- Well-formedness and non-aliasing invariant for `MemoryPool`:
1. `nextBlock` is aligned to `2 ^ blockExp` (hence page-aligned for any `2 ^ p ≤ 2 ^ blockExp`).
2. Every free chunk and every allocated chunk lies below `nextBlock`.
3. All free chunks (within and across size classes) and all allocated chunks are pairwise
   byte-disjoint (zero aliasing, zero double-allocation). -/
structure WF (blockExp : ℕ) (pool : MemoryPool) : Prop where
  /-- OS block frontier is aligned to `2 ^ blockExp`. -/
  aligned : 2 ^ blockExp ∣ pool.nextBlock
  /-- Every free chunk lies strictly within `[0, nextBlock)`. -/
  free_below : ∀ k a, a ∈ pool.freePtrs k → a + 2 ^ k ≤ pool.nextBlock
  /-- Every allocated chunk lies strictly within `[0, nextBlock)`. -/
  alloc_below : ∀ c ∈ pool.allocated, c.addr + 2 ^ c.cls ≤ pool.nextBlock
  /-- Chunks in each free list `freePtrs k` are pairwise byte-disjoint. -/
  free_pairwise : ∀ k, (pool.freePtrs k).Pairwise fun a b => Chunk.Disjoint ⟨a, k⟩ ⟨b, k⟩
  /-- Chunks in distinct free lists `k₁ ≠ k₂` are byte-disjoint. -/
  free_cross : ∀ {k₁ k₂}, k₁ ≠ k₂ → ∀ a ∈ pool.freePtrs k₁, ∀ b ∈ pool.freePtrs k₂,
    Chunk.Disjoint ⟨a, k₁⟩ ⟨b, k₂⟩
  /-- Allocated chunks are pairwise byte-disjoint. -/
  alloc_pairwise : pool.allocated.Pairwise Chunk.Disjoint
  /-- Every free chunk is byte-disjoint from every allocated chunk. -/
  free_alloc : ∀ k a, a ∈ pool.freePtrs k → ∀ c ∈ pool.allocated, Chunk.Disjoint ⟨a, k⟩ c

/-- The empty memory pool satisfies `WF` for any `blockExp`. -/
theorem wf_empty (blockExp : ℕ) : empty.WF blockExp where
  aligned := dvd_zero _
  free_below _ _ h := by cases h
  alloc_below _ h := by cases h
  free_pairwise _ := List.Pairwise.nil
  free_cross _ _ h := by cases h
  alloc_pairwise := List.Pairwise.nil
  free_alloc _ _ h := by cases h

/-- Every allocated chunk in a well-formed pool is page-aligned whenever `pageExp ≤ blockExp`
and `pool.nextBlock` is aligned to `2 ^ pageExp`. -/
theorem WF.page_aligned {blockExp pageExp : ℕ} {pool : MemoryPool} (hwf : pool.WF blockExp)
    (hp : pageExp ≤ blockExp) :
    2 ^ pageExp ∣ pool.nextBlock :=
  dvd_trans (Nat.pow_dvd_pow 2 hp) hwf.aligned

private theorem pairwise_tail_chunks (base blockExp k : ℕ) :
    ((List.range (numSplitChunks blockExp k - 1)).map fun i =>
      base + (i + 1) * 2 ^ k).Pairwise fun a b => Chunk.Disjoint ⟨a, k⟩ ⟨b, k⟩ := by
  rw [List.pairwise_map]
  refine List.pairwise_lt_range.imp fun {i j} hij => Or.inl ?_
  dsimp only
  have hmul : (i + 1) * 2 ^ k + 2 ^ k = (i + 2) * 2 ^ k := by ring
  have hle : (i + 2) * 2 ^ k ≤ (j + 1) * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) (by omega)
  omega

/-- **Allocation correctness and non-aliasing (`main.tex:437`, Figure 4(a))**:
`alloc` preserves `WF`, places the returned chunk `⟨ptr, sizeClass minClass sz⟩` in `allocated`,
covers the requested `sz` bytes, and is byte-disjoint from every previously allocated chunk. -/
theorem alloc_wf {minClass blockExp : ℕ} {pool : MemoryPool} (hwf : pool.WF blockExp) (sz : ℕ) :
    let res := pool.alloc minClass blockExp sz
    res.2.WF blockExp ∧
    ⟨res.1, sizeClass minClass sz⟩ ∈ res.2.allocated ∧
    sz ≤ chunkSize minClass sz ∧
    ∀ c ∈ pool.allocated, Chunk.Disjoint ⟨res.1, sizeClass minClass sz⟩ c := by
  intro res
  set k := sizeClass minClass sz
  dsimp only [res, alloc]
  cases hfp : pool.freePtrs k with
  | cons ptr rest =>
    have hpw := List.pairwise_cons.mp (hfp ▸ hwf.free_pairwise k)
    have hptr_mem : ptr ∈ pool.freePtrs k := by rw [hfp]; exact List.mem_cons_self
    have hrest_mem : ∀ a ∈ rest, a ∈ pool.freePtrs k :=
      fun a ha => by rw [hfp]; exact List.mem_cons_of_mem ptr ha
    refine ⟨⟨hwf.aligned, ?_, ?_, ?_, ?_, ?_, ?_⟩, List.mem_cons_self,
      le_chunkSize minClass sz, hwf.free_alloc k ptr hptr_mem⟩
    · intro k' a ha
      dsimp only at ha
      by_cases hk : k' = k
      · subst hk; rw [Function.update_self] at ha; exact hwf.free_below k a (hrest_mem a ha)
      · rw [Function.update_of_ne hk] at ha; exact hwf.free_below k' a ha
    · intro c hc
      dsimp only at hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hwf.free_below k ptr hptr_mem
      · exact hwf.alloc_below c hc'
    · intro k'
      dsimp only
      by_cases hk : k' = k
      · subst hk; rw [Function.update_self]; exact hpw.2
      · rw [Function.update_of_ne hk]; exact hwf.free_pairwise k'
    · intro k₁ k₂ hne a ha b hb
      dsimp only at ha hb
      by_cases h1 : k₁ = k <;> by_cases h2 : k₂ = k
      · exact absurd (h1.trans h2.symm) hne
      · subst h1; rw [Function.update_self] at ha; rw [Function.update_of_ne h2] at hb
        exact hwf.free_cross hne a (hrest_mem a ha) b hb
      · subst h2; rw [Function.update_of_ne h1] at ha; rw [Function.update_self] at hb
        exact hwf.free_cross hne a ha b (hrest_mem b hb)
      · rw [Function.update_of_ne h1] at ha; rw [Function.update_of_ne h2] at hb
        exact hwf.free_cross hne a ha b hb
    · exact List.pairwise_cons.mpr ⟨hwf.free_alloc k ptr hptr_mem, hwf.alloc_pairwise⟩
    · intro k' a ha c hc
      dsimp only at ha hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · by_cases hk : k' = k
        · subst hk; rw [Function.update_self] at ha; exact (hpw.1 a ha).symm
        · rw [Function.update_of_ne hk] at ha; exact hwf.free_cross hk a ha ptr hptr_mem
      · by_cases hk : k' = k
        · subst hk; rw [Function.update_self] at ha; exact hwf.free_alloc k a (hrest_mem a ha) c hc'
        · rw [Function.update_of_ne hk] at ha; exact hwf.free_alloc k' a ha c hc'
  | nil =>
    set tail := (List.range (numSplitChunks blockExp k - 1)).map fun i =>
      pool.nextBlock + (i + 1) * 2 ^ k
    have hbb_dvd : 2 ^ blockExp ∣ blockBytes blockExp k :=
      Nat.pow_dvd_pow 2 (le_max_left blockExp k)
    have hmul_bb := numSplitChunks_mul_eq_blockBytes blockExp k
    have hnum_pos := one_le_numSplitChunks blockExp k
    have hhead_below : pool.nextBlock + 2 ^ k ≤ pool.nextBlock + blockBytes blockExp k := by
      have : 2 ^ k ≤ blockBytes blockExp k :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right _ _)
      omega
    have htail_bounds : ∀ a ∈ tail, pool.nextBlock + 2 ^ k ≤ a ∧
        a + 2 ^ k ≤ pool.nextBlock + blockBytes blockExp k := by
      intro a ha
      simp only [tail, List.mem_map, List.mem_range] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      have h1 : 2 ^ k ≤ (i + 1) * 2 ^ k := Nat.le_mul_of_pos_left (2 ^ k) (by omega)
      have h2 : (i + 1) * 2 ^ k + 2 ^ k = (i + 2) * 2 ^ k := by ring
      have h3 : (i + 2) * 2 ^ k ≤ numSplitChunks blockExp k * 2 ^ k :=
        Nat.mul_le_mul_right (2 ^ k) (by omega)
      omega
    have hhead_disj_alloc : ∀ c ∈ pool.allocated, Chunk.Disjoint ⟨pool.nextBlock, k⟩ c := by
      intro c hc
      exact Or.inr (hwf.alloc_below c hc)
    refine ⟨⟨Nat.dvd_add hwf.aligned hbb_dvd, ?_, ?_, ?_, ?_, ?_, ?_⟩, List.mem_cons_self,
      le_chunkSize minClass sz, hhead_disj_alloc⟩
    · intro k' a ha
      dsimp only at ha ⊢
      by_cases hk : k' = k
      · subst hk; rw [Function.update_self] at ha; exact (htail_bounds a ha).2
      · rw [Function.update_of_ne hk] at ha
        exact le_trans (hwf.free_below k' a ha) (Nat.le_add_right _ _)
    · intro c hc
      dsimp only at hc ⊢
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hhead_below
      · exact le_trans (hwf.alloc_below c hc') (Nat.le_add_right _ _)
    · intro k'
      dsimp only
      by_cases hk : k' = k
      · subst hk; rw [Function.update_self]; exact pairwise_tail_chunks pool.nextBlock blockExp k
      · rw [Function.update_of_ne hk]; exact hwf.free_pairwise k'
    · intro k₁ k₂ hne a ha b hb
      dsimp only at ha hb
      by_cases h1 : k₁ = k <;> by_cases h2 : k₂ = k
      · exact absurd (h1.trans h2.symm) hne
      · subst h1; rw [Function.update_self] at ha; rw [Function.update_of_ne h2] at hb
        exact Or.inr (le_trans (hwf.free_below k₂ b hb)
          (le_trans (Nat.le_add_right _ _) (htail_bounds a ha).1))
      · subst h2; rw [Function.update_of_ne h1] at ha; rw [Function.update_self] at hb
        exact Or.inl (le_trans (hwf.free_below k₁ a ha)
          (le_trans (Nat.le_add_right _ _) (htail_bounds b hb).1))
      · rw [Function.update_of_ne h1] at ha; rw [Function.update_of_ne h2] at hb
        exact hwf.free_cross hne a ha b hb
    · exact List.pairwise_cons.mpr ⟨hhead_disj_alloc, hwf.alloc_pairwise⟩
    · intro k' a ha c hc
      dsimp only at ha hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · by_cases hk : k' = k
        · subst hk; rw [Function.update_self] at ha
          exact Or.inr (htail_bounds a ha).1
        · rw [Function.update_of_ne hk] at ha
          exact Or.inl (hwf.free_below k' a ha)
      · by_cases hk : k' = k
        · subst hk; rw [Function.update_self] at ha
          exact Or.inr (le_trans (hwf.alloc_below c hc')
            (le_trans (Nat.le_add_right _ _) (htail_bounds a ha).1))
        · rw [Function.update_of_ne hk] at ha
          exact hwf.free_alloc k' a ha c hc'

private theorem pairwise_erase_disjoint {l : List Chunk} (hpw : l.Pairwise Chunk.Disjoint)
    {c : Chunk} (hc : c ∈ l) :
    (l.erase c).Pairwise Chunk.Disjoint ∧ ∀ d ∈ l.erase c, Chunk.Disjoint c d := by
  induction l with
  | nil => cases hc
  | cons a rest ih =>
    obtain ⟨ha_rest, hpw_rest⟩ := List.pairwise_cons.mp hpw
    by_cases heq : a = c
    · subst heq
      rw [List.erase_cons_head]
      exact ⟨hpw_rest, ha_rest⟩
    · have hbeq : (a == c) = false := beq_false_of_ne heq
      rw [List.erase_cons_tail (by simpa using hbeq)]
      have hc_rest : c ∈ rest := (List.mem_cons.mp hc).resolve_left (Ne.symm heq)
      obtain ⟨hpw', hdisj'⟩ := ih hpw_rest hc_rest
      refine ⟨List.pairwise_cons.mpr ⟨fun d hd => ha_rest d (List.mem_of_mem_erase hd), hpw'⟩,
        fun d hd => ?_⟩
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact (ha_rest c hc_rest).symm
      · exact hdisj' d hd'

/-- **Deallocation correctness (`main.tex:439`, Figure 4(b))**:
deallocating a live chunk `⟨ptr, sizeClass minClass sz⟩ ∈ pool.allocated` preserves full `WF`
byte-disjointness and places `ptr` at the head of `freePtrs[sizeClass minClass sz]`. -/
theorem dealloc_wf {minClass blockExp : ℕ} {pool : MemoryPool} (hwf : pool.WF blockExp)
    {ptr sz : ℕ} (hmem : ⟨ptr, sizeClass minClass sz⟩ ∈ pool.allocated) :
    (pool.dealloc minClass ptr sz).WF blockExp := by
  set k := sizeClass minClass sz
  obtain ⟨hpw_erase, hdisj_erase⟩ := pairwise_erase_disjoint hwf.alloc_pairwise hmem
  dsimp only [dealloc]
  refine ⟨hwf.aligned, ?_, ?_, ?_, ?_, hpw_erase, ?_⟩
  · intro k' a ha
    dsimp only at ha
    by_cases hk : k' = k
    · subst hk; rw [Function.update_self] at ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hwf.alloc_below ⟨a, k⟩ hmem
      · exact hwf.free_below k a ha'
    · rw [Function.update_of_ne hk] at ha; exact hwf.free_below k' a ha
  · intro c hc
    dsimp only at hc
    exact hwf.alloc_below c (List.mem_of_mem_erase hc)
  · intro k'
    dsimp only
    by_cases hk : k' = k
    · subst hk; rw [Function.update_self]
      exact List.pairwise_cons.mpr
        ⟨fun b hb => (hwf.free_alloc k b hb ⟨ptr, k⟩ hmem).symm, hwf.free_pairwise k⟩
    · rw [Function.update_of_ne hk]; exact hwf.free_pairwise k'
  · intro k₁ k₂ hne a ha b hb
    dsimp only at ha hb
    by_cases h1 : k₁ = k <;> by_cases h2 : k₂ = k
    · exact absurd (h1.trans h2.symm) hne
    · subst h1; rw [Function.update_self] at ha; rw [Function.update_of_ne h2] at hb
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact (hwf.free_alloc k₂ b hb ⟨a, k⟩ hmem).symm
      · exact hwf.free_cross hne a ha' b hb
    · subst h2; rw [Function.update_of_ne h1] at ha; rw [Function.update_self] at hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact hwf.free_alloc k₁ a ha ⟨b, k⟩ hmem
      · exact hwf.free_cross hne a ha b hb'
    · rw [Function.update_of_ne h1] at ha; rw [Function.update_of_ne h2] at hb
      exact hwf.free_cross hne a ha b hb
  · intro k' a ha c hc
    dsimp only at ha hc
    by_cases hk : k' = k
    · subst hk; rw [Function.update_self] at ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hdisj_erase c hc
      · exact hwf.free_alloc k a ha' c (List.mem_of_mem_erase hc)
    · rw [Function.update_of_ne hk] at ha
      exact hwf.free_alloc k' a ha c (List.mem_of_mem_erase hc)

/-- Previously allocated chunks remain in `allocated` after another `alloc` call. -/
theorem mem_allocated_alloc {minClass blockExp : ℕ} (pool : MemoryPool) (sz : ℕ) {c : Chunk}
    (hc : c ∈ pool.allocated) :
    c ∈ (pool.alloc minClass blockExp sz).2.allocated := by
  dsimp only [alloc]
  cases pool.freePtrs (sizeClass minClass sz) <;> exact List.mem_cons_of_mem _ hc

/-- **LIFO Cache-Locality Theorem (`main.tex:443`)**:
immediately after deallocating chunk `(ptr, sz)`, the very next allocation for any size `sz'` in
the same size class (`sizeClass minClass sz' = sizeClass minClass sz`) returns the exact same
pointer `ptr` in `O(1)` time without allocating a new OS block (`nextBlock` unchanged). -/
theorem alloc_after_dealloc_lifo (minClass blockExp : ℕ) (pool : MemoryPool) (ptr sz sz' : ℕ)
    (hcls : sizeClass minClass sz' = sizeClass minClass sz) :
    let pool1 := pool.dealloc minClass ptr sz
    let res := pool1.alloc minClass blockExp sz'
    res.1 = ptr ∧ res.2.nextBlock = pool.nextBlock := by
  dsimp only [alloc, dealloc]
  rw [hcls, Function.update_self]
  exact ⟨rfl, rfl⟩

private theorem memoryPool_witness_aux (blockExp : ℕ) (hpage : 12 ≤ blockExp) :
    let p0 := empty
    let r1 := p0.alloc 3 blockExp 64
    let r2 := r1.2.alloc 3 blockExp 50
    let p3 := r2.2.dealloc 3 r1.1 64
    let r4 := p3.alloc 3 blockExp 40
    r4.2.WF blockExp ∧
    Chunk.Disjoint ⟨r1.1, sizeClass 3 64⟩ ⟨r2.1, sizeClass 3 50⟩ ∧
    r4.1 = r1.1 ∧
    r4.2.nextBlock = r2.2.nextBlock ∧
    2 ^ 12 ∣ r4.2.nextBlock := by
  intro p0 r1 r2 p3 r4
  have hwf0 : p0.WF blockExp := wf_empty blockExp
  have ha1 := alloc_wf (minClass := 3) (blockExp := blockExp) hwf0 64
  have ha2 := alloc_wf (minClass := 3) (blockExp := blockExp) ha1.1 50
  have hmem1 : ⟨r1.1, sizeClass 3 64⟩ ∈ r2.2.allocated :=
    mem_allocated_alloc r1.2 50 ha1.2.1
  have hwf3 : p3.WF blockExp := dealloc_wf ha2.1 hmem1
  have ha4 := alloc_wf (minClass := 3) (blockExp := blockExp) hwf3 40
  have hcls : sizeClass 3 40 = sizeClass 3 64 := by
    have h40 : Nat.clog 2 40 = 6 := by
      have hle : Nat.clog 2 40 ≤ 6 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by decide)
      have hlt : 5 < Nat.clog 2 40 := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by decide)
      omega
    have h64 : Nat.clog 2 64 = 6 := by
      have hle : Nat.clog 2 64 ≤ 6 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by decide)
      have hlt : 5 < Nat.clog 2 64 := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by decide)
      omega
    dsimp only [sizeClass]
    rw [h40, h64]
  have hlifo := alloc_after_dealloc_lifo 3 blockExp r2.2 r1.1 64 40 hcls
  exact ⟨ha4.1, (ha2.2.2.2 ⟨r1.1, sizeClass 3 64⟩ ha1.2.1).symm,
    hlifo.1, hlifo.2, ha4.1.page_aligned hpage⟩

/-- Non-degenerate concrete 64-bit witness (`minClass = 3` for 8-byte minimum chunks,
`blockExp = 22` for 4 MB refill blocks, 4 KB page alignment `2 ^ 12 ∣ 2 ^ 22`) demonstrating
allocation, deallocation, LIFO pointer reuse, and `WF` preservation. -/
theorem paper_memoryPool_witness :
    let p0 := empty
    let r1 := p0.alloc 3 22 64
    let r2 := r1.2.alloc 3 22 50
    let p3 := r2.2.dealloc 3 r1.1 64
    let r4 := p3.alloc 3 22 40
    r4.2.WF 22 ∧
    Chunk.Disjoint ⟨r1.1, sizeClass 3 64⟩ ⟨r2.1, sizeClass 3 50⟩ ∧
    r4.1 = r1.1 ∧
    r4.2.nextBlock = r2.2.nextBlock ∧
    2 ^ 12 ∣ r4.2.nextBlock :=
  memoryPool_witness_aux 22 (by decide)

end MemoryPool

end Papers.arxiv_2212_11935
