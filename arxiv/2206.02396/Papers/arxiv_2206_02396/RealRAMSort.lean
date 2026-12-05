module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.RealRAMLib

/-!
# Iterative `O(N log N)` Real-RAM Merge Sort of Index Permutations

This module implements and verifies a reusable pure algebraic Real-RAM (`Stmt false`) bottom-up
merge sort `mergeSortPermProg` that sorts the indices `0, ..., N - 1` by real keys stored in a
read-only array bank `keyBank`, writing a sorted permutation `π : Equiv.Perm (Fin N)` into
`permBank` using `tmpBank` as linear-size scratch space in `O(N log N)` steps and `O(N)` space.

## Main definitions

* `Papers.arxiv_2206_02396.mergeSortPermProg`: pure Real-RAM (`Stmt false`) iterative bottom-up
  merge sort over high index registers `regN 20..28`, preserving `regN 0..20`, all real registers
  `regR`, and all real arrays `arrR`.

## Main results

* `Papers.arxiv_2206_02396.exec_mergeSortPermProg`: exact permutation correctness, key-sortedness,
  `O(N (log₂ N + 1))` step bound, `O(N)` peak-space bound, and full frame preservation.
-/

public section

namespace Papers.arxiv_2206_02396

/-! ## Slice Permutation & Sortedness Utilities -/

/-- The list `[a lo, a (lo + 1), ..., a (hi - 1)]`. -/
@[expose] def arraySlice (a : ℕ → ℕ) (lo hi : ℕ) : List ℕ :=
  (List.range (hi - lo)).map fun k ↦ a (lo + k)

/-- Sortedness of indices `a[lo..hi-1]` with respect to real keys `key`. -/
@[expose] def SliceSorted (key : ℕ → ℝ) (a : ℕ → ℕ) (lo hi : ℕ) : Prop :=
  ∀ p q, lo ≤ p → p ≤ q → q < hi → key (a p) ≤ key (a q)

/-- Membership in `arraySlice a lo hi` characterizes values `a r` for `lo ≤ r < hi`. -/
theorem mem_arraySlice_iff {a : ℕ → ℕ} {lo hi x : ℕ} :
    x ∈ arraySlice a lo hi ↔ ∃ r, lo ≤ r ∧ r < hi ∧ a r = x := by
  simp only [arraySlice, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨lo + k, Nat.le_add_right _ _, by omega, rfl⟩
  · rintro ⟨r, h1, h2, rfl⟩
    exact ⟨r - lo, by omega, by congr 1; omega⟩

/-- Empty slice when `hi ≤ lo`. -/
theorem arraySlice_empty (a : ℕ → ℕ) {lo hi : ℕ} (h : hi ≤ lo) :
    arraySlice a lo hi = [] := by
  simp [arraySlice, Nat.sub_eq_zero_of_le h]

private theorem arraySlice_cons (a : ℕ → ℕ) {lo hi : ℕ} (h : lo < hi) :
    arraySlice a lo hi = a lo :: arraySlice a (lo + 1) hi := by
  unfold arraySlice
  have hsub : hi - lo = (hi - (lo + 1)) + 1 := by omega
  rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.add_zero]
  congr 1
  refine List.map_congr_left fun k _ ↦ ?_
  simp only [Function.comp_apply]
  congr 1
  omega

private theorem arraySlice_snoc (a : ℕ → ℕ) {lo hi : ℕ} (h : lo ≤ hi) :
    arraySlice a lo (hi + 1) = arraySlice a lo hi ++ [a hi] := by
  unfold arraySlice
  have hsub : hi + 1 - lo = (hi - lo) + 1 := by omega
  rw [hsub, List.range_succ, List.map_append, List.map_singleton]
  have hadd : lo + (hi - lo) = hi := by omega
  rw [hadd]

/-- Splitting an array slice at an intermediate index `lo ≤ mid ≤ hi`. -/
theorem arraySlice_append (a : ℕ → ℕ) {lo mid hi : ℕ} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    arraySlice a lo mid ++ arraySlice a mid hi = arraySlice a lo hi := by
  induction hi with
  | zero =>
    have : lo = 0 := by omega
    have : mid = 0 := by omega
    subst_vars; simp [arraySlice]
  | succ hi ih =>
    by_cases hm : mid = hi + 1
    · subst hm; simp [arraySlice_empty a (le_refl _)]
    · rw [arraySlice_snoc a (by omega), ← List.append_assoc, ih (by omega),
        arraySlice_snoc a (by omega)]

/-- Congruence for `arraySlice` when two arrays agree on `[lo, hi)`. -/
theorem arraySlice_congr {a b : ℕ → ℕ} {lo hi : ℕ}
    (h : ∀ k, lo ≤ k → k < hi → a k = b k) :
    arraySlice a lo hi = arraySlice b lo hi := by
  unfold arraySlice
  refine List.map_congr_left fun k hk ↦ ?_
  rw [List.mem_range] at hk
  exact h (lo + k) (by omega) (by omega)

private theorem arraySlice_range_id {a : ℕ → ℕ} {N : ℕ} (h : ∀ k, k < N → a k = k) :
    arraySlice a 0 N = List.range N := by
  unfold arraySlice
  simp only [Nat.sub_zero, Nat.zero_add]
  conv_rhs => rw [← List.map_id (List.range N)]
  refine List.map_congr_left fun k hk ↦ ?_
  rw [List.mem_range] at hk
  exact h k hk

private theorem perm_of_arraySlice_perm_range {a : ℕ → ℕ} {N : ℕ}
    (hp : (arraySlice a 0 N).Perm (List.range N)) :
    ∃ π : Equiv.Perm (Fin N), ∀ i : Fin N, a i.val = (π i).val := by
  have hlt : ∀ i : Fin N, a i.val < N := by
    intro i
    have hmem : a i.val ∈ arraySlice a 0 N := by
      unfold arraySlice
      exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr (by omega), by simp⟩
    exact List.mem_range.mp (hp.subset hmem)
  let f : Fin N → Fin N := fun i ↦ ⟨a i.val, hlt i⟩
  have hnd : (arraySlice a 0 N).Nodup := hp.symm.nodup_iff.mp List.nodup_range
  have hinj : Function.Injective f := by
    intro i j hij
    have hval : a i.val = a j.val := congrArg Fin.val hij
    have hlen : (arraySlice a 0 N).length = N := by simp [arraySlice]
    have hgi : (arraySlice a 0 N)[i.val]'(by omega) = a i.val := by simp [arraySlice]
    have hgj : (arraySlice a 0 N)[j.val]'(by omega) = a j.val := by simp [arraySlice]
    have heq : (⟨i.val, by omega⟩ : Fin (arraySlice a 0 N).length) = ⟨j.val, by omega⟩ :=
      (List.nodup_iff_injective_getElem.mp hnd) (by simpa [hgi, hgj] using hval)
    exact Fin.ext (congrArg (fun x : Fin (arraySlice a 0 N).length ↦ x.val) heq)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), fun _ ↦ rfl⟩

/-! ## Pure Real-RAM (`Stmt false`) Iterative Bottom-Up Merge Sort -/

/-- Initialize `arrN permBank[k] := k` for `k = 0..N-1` (`N = regN 20`). -/
@[expose] def initPermStmt (permBank : Fin 16) : Stmt false :=
  Stmt.forRange 28 (.const 0) (.reg 20) (.storeN permBank (.reg 28) (.reg 28))

/-- Copy `arrN tmpBank[k]` into `arrN permBank[k]` for `k = 0..N-1`. -/
@[expose] def copyBackStmt (permBank tmpBank : Fin 16) : Stmt false :=
  Stmt.forRange 28 (.const 0) (.reg 20)
    (.storeN permBank (.reg 28) (.load tmpBank (.reg 28)))

/-- Merge sorted runs `perm[left..mid-1]` and `perm[mid..right-1]` into `tmp[left..right-1]`.
Uses `regN 22 = left`, `23 = mid`, `24 = right`, `25 = i`, `26 = j`, `27 = out`. -/
@[expose] def mergeBlockStmt (keyBank permBank tmpBank : Fin 16) : Stmt false :=
  .seq (.setN 25 (.reg 22))
    (.seq (.setN 26 (.reg 23))
      (.seq (.setN 27 (.reg 22))
        (.seq
          (.whileLoop (.band (.nlt (.reg 25) (.reg 23)) (.nlt (.reg 26) (.reg 24)))
            (.ite (.rle (.load keyBank (.load permBank (.reg 25)))
                        (.load keyBank (.load permBank (.reg 26))))
              (seqList [
                .storeN tmpBank (.reg 27) (.load permBank (.reg 25)),
                .setN 25 (.add (.reg 25) (.const 1)),
                .setN 27 (.add (.reg 27) (.const 1))
              ])
              (seqList [
                .storeN tmpBank (.reg 27) (.load permBank (.reg 26)),
                .setN 26 (.add (.reg 26) (.const 1)),
                .setN 27 (.add (.reg 27) (.const 1))
              ])))
          (.seq
            (.whileLoop (.nlt (.reg 25) (.reg 23))
              (seqList [
                .storeN tmpBank (.reg 27) (.load permBank (.reg 25)),
                .setN 25 (.add (.reg 25) (.const 1)),
                .setN 27 (.add (.reg 27) (.const 1))
              ]))
            (.whileLoop (.nlt (.reg 26) (.reg 24))
              (seqList [
                .storeN tmpBank (.reg 27) (.load permBank (.reg 26)),
                .setN 26 (.add (.reg 26) (.const 1)),
                .setN 27 (.add (.reg 27) (.const 1))
              ]))))))

/-- One bottom-up pass merging all adjacent runs of size `width = regN 21`. -/
@[expose] def mergePassStmt (keyBank permBank tmpBank : Fin 16) : Stmt false :=
  .seq (.setN 22 (.const 0))
    (.seq
      (.whileLoop (.nlt (.reg 22) (.reg 20))
        (.seq
          (seqList [
            .setN 23 (.add (.reg 22) (.reg 21)),
            Stmt.ifThen (.nlt (.reg 20) (.reg 23)) (.setN 23 (.reg 20)),
            .setN 24 (.add (.reg 22) (.mul (.const 2) (.reg 21))),
            Stmt.ifThen (.nlt (.reg 20) (.reg 24)) (.setN 24 (.reg 20))
          ])
          (.seq (mergeBlockStmt keyBank permBank tmpBank)
            (.setN 22 (.add (.reg 22) (.mul (.const 2) (.reg 21)))))))
      (copyBackStmt permBank tmpBank))

/-- Pure Real-RAM (`Stmt false`) iterative bottom-up merge sort sorting `0..N-1` (`N = regN 20`)
by read-only real keys `arrR keyBank`, writing a sorted permutation into `arrN permBank` using
`arrN tmpBank` as scratch space. Preserves `regN 0..20`, all `regR`, and all `arrR`. -/
@[expose] def mergeSortPermProg (keyBank permBank tmpBank : Fin 16) : Stmt false :=
  .seq (initPermStmt permBank)
    (.seq (.setN 21 (.const 1))
      (.whileLoop (.nlt (.reg 21) (.reg 20))
        (.seq (mergePassStmt keyBank permBank tmpBank)
          (.setN 21 (.mul (.const 2) (.reg 21))))))

/-! ## Verification of Merge Sort Subroutines -/

/-- Exact Hoare lemma for `initPermStmt`. -/
private theorem exec_initPermStmt (permBank : Fin 16) (σ₀ : RealRAMState) :
    let N := σ₀.regN 20
    ∃ σ' t, Exec (initPermStmt permBank) σ₀ σ' t ∧
      (∀ k, k < N → σ'.arrN permBank k = k) ∧
      (∀ r : Fin 32, r ≠ 28 → σ'.regN r = σ₀.regN r) ∧
      σ'.regR = σ₀.regR ∧ σ'.arrR = σ₀.arrR ∧ σ'.highR = σ₀.highR ∧
      (∀ id : Fin 16, id ≠ permBank → σ'.arrN id = σ₀.arrN id ∧ σ'.highN id = σ₀.highN id) ∧
      σ'.highN permBank ≤ max (σ₀.highN permBank) N ∧
      t ≤ 15 * N + 10 := by
  intro N
  let Inv : ℕ → RealRAMState → Prop := fun k σ ↦
    (∀ j, j < k → σ.arrN permBank j = j) ∧
    (∀ r : Fin 32, r ≠ 28 → σ.regN r = σ₀.regN r) ∧
    σ.regR = σ₀.regR ∧ σ.arrR = σ₀.arrR ∧ σ.highR = σ₀.highR ∧
    (∀ id : Fin 16, id ≠ permBank → σ.arrN id = σ₀.arrN id ∧ σ.highN id = σ₀.highN id) ∧
    σ.highN permBank ≤ max (σ₀.highN permBank) k
  obtain ⟨σ', t, he, hInv, _, ht⟩ :=
    exec_forRange (b := false) (r := 28) (lo := .const 0) (hi := .reg 20)
      (body := .storeN permBank (.reg 28) (.reg 28)) Inv 5 σ₀
      (Nat.zero_le N) (by simp [evalN])
      ⟨fun _ hj ↦ by simp [evalN] at hj, fun r hr ↦ by simp [hr], rfl, rfl, rfl,
        fun _ _ ↦ ⟨rfl, rfl⟩, by simp [evalN]⟩
      (fun k σ _ hk hr _ hI ↦ by
        obtain ⟨harr, hregN, hregR, harrR, hhighR, hother, hhighP⟩ := hI
        let σ₁ := σ.writeArrN permBank k k
        have he1 : Exec (b := false) (.storeN permBank (.reg 28) (.reg 28)) σ σ₁ 3 := by
          have h1 : evalN (.reg 28) σ = k := hr
          dsimp only [σ₁]; rw [← h1]; exact .storeN _ _ _ _
        refine ⟨σ₁, 3, he1, by decide, by simp [σ₁, hr],
          by simp [evalN, σ₁, hregN 20 (by decide)],
          by simp [evalN, σ₁, hregN 20 (by decide)],
          ⟨?_, fun r hr' ↦ by simp [σ₁, hr', hregN r hr'], hregR, harrR, hhighR, ?_, ?_⟩⟩
        · intro j hj
          by_cases hjk : j = k
          · subst hjk; simp [σ₁]
          · simp only [σ₁, RealRAMState.writeRegN_arrN,
              RealRAMState.writeArrN_arrN_ne_idx _ _ hjk]
            exact harr j (by omega)
        · intro id hid
          simp only [σ₁, RealRAMState.writeRegN_arrN, RealRAMState.writeRegN_highN,
            RealRAMState.writeArrN_arrN_ne_id _ hid, RealRAMState.writeArrN_highN_ne _ hid]
          exact hother id hid
        · simp only [σ₁, RealRAMState.writeRegN_highN, RealRAMState.writeArrN_highN_self]; omega)
  obtain ⟨harr, hregN, hregR, harrR, hhighR, hother, hhighP⟩ := hInv
  refine ⟨σ', t, he, harr, hregN, hregR, harrR, hhighR, hother, hhighP, ?_⟩
  have h1 : costN (.const 0) = 1 := rfl
  have h2 : costN (.reg 20) = 1 := rfl
  rw [h1, h2] at ht
  simp only [evalN] at ht
  dsimp only [N]
  omega

/-- Exact Hoare lemma for `copyBackStmt`. -/
private theorem exec_copyBackStmt (permBank tmpBank : Fin 16) (hne : permBank ≠ tmpBank)
    (σ₀ : RealRAMState) :
    let N := σ₀.regN 20
    ∃ σ' t, Exec (copyBackStmt permBank tmpBank) σ₀ σ' t ∧
      (∀ k, k < N → σ'.arrN permBank k = σ₀.arrN tmpBank k) ∧
      (∀ r : Fin 32, r ≠ 28 → σ'.regN r = σ₀.regN r) ∧
      σ'.regR = σ₀.regR ∧ σ'.arrR = σ₀.arrR ∧ σ'.highR = σ₀.highR ∧
      (∀ id : Fin 16, id ≠ permBank → σ'.arrN id = σ₀.arrN id ∧ σ'.highN id = σ₀.highN id) ∧
      σ'.highN permBank ≤ max (σ₀.highN permBank) N ∧
      t ≤ 15 * N + 10 := by
  intro N
  let Inv : ℕ → RealRAMState → Prop := fun k σ ↦
    (∀ j, j < k → σ.arrN permBank j = σ₀.arrN tmpBank j) ∧
    (∀ r : Fin 32, r ≠ 28 → σ.regN r = σ₀.regN r) ∧
    σ.regR = σ₀.regR ∧ σ.arrR = σ₀.arrR ∧ σ.highR = σ₀.highR ∧
    (∀ id : Fin 16, id ≠ permBank → σ.arrN id = σ₀.arrN id ∧ σ.highN id = σ₀.highN id) ∧
    σ.highN permBank ≤ max (σ₀.highN permBank) k
  obtain ⟨σ', t, he, hInv, _, ht⟩ :=
    exec_forRange (b := false) (r := 28) (lo := .const 0) (hi := .reg 20)
      (body := .storeN permBank (.reg 28) (.load tmpBank (.reg 28))) Inv 6 σ₀
      (Nat.zero_le N) (by simp [evalN])
      ⟨fun _ hj ↦ by simp [evalN] at hj, fun r hr ↦ by simp [hr], rfl, rfl, rfl,
        fun _ _ ↦ ⟨rfl, rfl⟩, by simp [evalN]⟩
      (fun k σ _ hk hr _ hI ↦ by
        obtain ⟨harr, hregN, hregR, harrR, hhighR, hother, hhighP⟩ := hI
        let v := σ₀.arrN tmpBank k
        let σ₁ := σ.writeArrN permBank k v
        have htmp : σ.arrN tmpBank k = v := by rw [(hother tmpBank hne.symm).1]
        have he1 : Exec (b := false) (.storeN permBank (.reg 28) (.load tmpBank (.reg 28)))
            σ σ₁ 4 := by
          have h1 : evalN (.reg 28) σ = k := hr
          have h2 : evalN (.load tmpBank (.reg 28)) σ = v := by simp [evalN, hr, htmp]
          dsimp only [σ₁]; rw [← h1, ← h2]; exact .storeN _ _ _ _
        refine ⟨σ₁, 4, he1, by decide, by simp [σ₁, hr],
          by simp [evalN, σ₁, hregN 20 (by decide)],
          by simp [evalN, σ₁, hregN 20 (by decide)],
          ⟨?_, fun r hr' ↦ by simp [σ₁, hr', hregN r hr'], hregR, harrR, hhighR, ?_, ?_⟩⟩
        · intro j hj
          by_cases hjk : j = k
          · subst hjk; simp [σ₁, v]
          · simp only [σ₁, RealRAMState.writeRegN_arrN,
              RealRAMState.writeArrN_arrN_ne_idx _ _ hjk]
            exact harr j (by omega)
        · intro id hid
          simp only [σ₁, RealRAMState.writeRegN_arrN, RealRAMState.writeRegN_highN,
            RealRAMState.writeArrN_arrN_ne_id _ hid, RealRAMState.writeArrN_highN_ne _ hid]
          exact hother id hid
        · simp only [σ₁, RealRAMState.writeRegN_highN, RealRAMState.writeArrN_highN_self]; omega)
  obtain ⟨harr, hregN, hregR, harrR, hhighR, hother, hhighP⟩ := hInv
  refine ⟨σ', t, he, harr, hregN, hregR, harrR, hhighR, hother, hhighP, ?_⟩
  have h1 : costN (.const 0) = 1 := rfl
  have h2 : costN (.reg 20) = 1 := rfl
  rw [h1, h2] at ht
  simp only [evalN] at ht
  dsimp only [N]
  omega

/-- Helper: one-step copy of `permBank[idxReg]` to `tmpBank[27]` incrementing `idxReg` and `27`. -/
private theorem exec_mergeStep (permBank tmpBank : Fin 16) (idxReg : Fin 32)
    (hne_reg : idxReg ≠ 27) (σ : RealRAMState) :
    let idx := σ.regN idxReg
    let out := σ.regN 27
    let v := σ.arrN permBank idx
    let σ' := ((σ.writeArrN tmpBank out v).writeRegN idxReg (idx + 1)).writeRegN 27 (out + 1)
    Exec (b := false) (seqList [
      .storeN tmpBank (.reg 27) (.load permBank (.reg idxReg)),
      .setN idxReg (.add (.reg idxReg) (.const 1)),
      .setN 27 (.add (.reg 27) (.const 1))]) σ σ' 12 := by
  intro idx out v σ'
  let s1 := σ.writeArrN tmpBank out v
  let s2 := s1.writeRegN idxReg (idx + 1)
  have e1 : Exec (b := false) (.storeN tmpBank (.reg 27) (.load permBank (.reg idxReg)))
      σ s1 4 := by
    have h1 : evalN (.reg 27) σ = out := rfl
    have h2 : evalN (.load permBank (.reg idxReg)) σ = v := rfl
    dsimp only [s1]; rw [← h1, ← h2]; exact .storeN _ _ _ _
  have e2 : Exec (b := false) (.setN idxReg (.add (.reg idxReg) (.const 1))) s1 s2 4 := by
    have h1 : evalN (.add (.reg idxReg) (.const 1)) s1 = idx + 1 := by simp [evalN, s1, idx]
    dsimp only [s2]; rw [← h1]; exact .setN _ _ _
  have e3 : Exec (b := false) (.setN 27 (.add (.reg 27) (.const 1))) s2 σ' 4 := by
    have h1 : evalN (.add (.reg 27) (.const 1)) s2 = out + 1 := by
      simp [evalN, s2, s1, hne_reg.symm, out]
    dsimp only [σ']; rw [← h1]; exact .setN _ _ _
  exact .seq e1 (.seq e2 e3)

/-- Exact Hoare rule for `mergeBlockStmt`: merges sorted runs `perm[left..mid-1]` and
`perm[mid..right-1]` into `tmp[left..right-1]` in `≤ 35 * (right - left) + 45` steps. -/
private theorem exec_mergeBlockStmt (keyBank permBank tmpBank : Fin 16) (hne : permBank ≠ tmpBank)
    (σ₀ : RealRAMState)
    (hlm : σ₀.regN 22 ≤ σ₀.regN 23) (hmr : σ₀.regN 23 ≤ σ₀.regN 24)
    (hsort1 : SliceSorted (σ₀.arrR keyBank) (σ₀.arrN permBank) (σ₀.regN 22) (σ₀.regN 23))
    (hsort2 : SliceSorted (σ₀.arrR keyBank) (σ₀.arrN permBank) (σ₀.regN 23) (σ₀.regN 24)) :
    let left := σ₀.regN 22
    let right := σ₀.regN 24
    ∃ σ' t, Exec (mergeBlockStmt keyBank permBank tmpBank) σ₀ σ' t ∧
      SliceSorted (σ₀.arrR keyBank) (σ'.arrN tmpBank) left right ∧
      (arraySlice (σ'.arrN tmpBank) left right).Perm (arraySlice (σ₀.arrN permBank) left right) ∧
      (∀ k, k < left ∨ right ≤ k → σ'.arrN tmpBank k = σ₀.arrN tmpBank k) ∧
      (∀ r : Fin 32, r.val ≤ 24 → σ'.regN r = σ₀.regN r) ∧
      σ'.regR = σ₀.regR ∧ σ'.arrR = σ₀.arrR ∧ σ'.highR = σ₀.highR ∧
      (∀ id : Fin 16, id ≠ tmpBank → σ'.arrN id = σ₀.arrN id ∧ σ'.highN id = σ₀.highN id) ∧
      σ'.highN tmpBank ≤ max (σ₀.highN tmpBank) right ∧
      t ≤ 35 * (right - left) + 50 := by
  intro left right
  let mid := σ₀.regN 23
  let key := σ₀.arrR keyBank
  let perm := σ₀.arrN permBank
  -- Shared invariant across all three merge loops!
  let LoopInv : RealRAMState → Prop := fun σ ↦
    let i := σ.regN 25
    let j := σ.regN 26
    let out := σ.regN 27
    left ≤ i ∧ i ≤ mid ∧ mid ≤ j ∧ j ≤ right ∧
    out = left + (i - left) + (j - mid) ∧
    SliceSorted key (σ.arrN tmpBank) left out ∧
    (∀ p, left ≤ p → p < out →
      (i < mid → key (σ.arrN tmpBank p) ≤ key (perm i)) ∧
      (j < right → key (σ.arrN tmpBank p) ≤ key (perm j))) ∧
    (arraySlice (σ.arrN tmpBank) left out ++ arraySlice perm i mid ++ arraySlice perm j right).Perm
      (arraySlice perm left right) ∧
    (∀ k, k < left ∨ out ≤ k → σ.arrN tmpBank k = σ₀.arrN tmpBank k) ∧
    (∀ r : Fin 32, r.val ≤ 24 → σ.regN r = σ₀.regN r) ∧
    σ.regR = σ₀.regR ∧ σ.arrR = σ₀.arrR ∧ σ.highR = σ₀.highR ∧
    (∀ id : Fin 16, id ≠ tmpBank → σ.arrN id = σ₀.arrN id ∧ σ.highN id = σ₀.highN id) ∧
    σ.highN tmpBank ≤ max (σ₀.highN tmpBank) out
  -- Initialization: `i := left; j := mid; out := left`.
  let σ₁ := ((σ₀.writeRegN 25 left).writeRegN 26 mid).writeRegN 27 left
  have e_init1 : Exec (b := false) (.setN 25 (.reg 22)) σ₀ (σ₀.writeRegN 25 left) 2 := .setN _ _ _
  have e_init2 : Exec (b := false) (.setN 26 (.reg 23)) (σ₀.writeRegN 25 left)
      ((σ₀.writeRegN 25 left).writeRegN 26 mid) 2 := by
    have hv : evalN (.reg 23) (σ₀.writeRegN 25 left) = mid := by simp [evalN, mid]
    rw [← hv]; exact .setN _ _ _
  have e_init3 : Exec (b := false) (.setN 27 (.reg 22))
      ((σ₀.writeRegN 25 left).writeRegN 26 mid) σ₁ 2 := by
    have hv : evalN (.reg 22) ((σ₀.writeRegN 25 left).writeRegN 26 mid) = left := by
      simp [evalN, left]
    dsimp only [σ₁]; rw [← hv]; exact .setN _ _ _
  have hInv₁ : LoopInv σ₁ := by
    refine ⟨le_refl _, hlm, le_refl _, hmr, by simp [σ₁],
      fun p q hp hpq hq ↦ by simp [σ₁] at hq; omega,
      fun p hp hq ↦ by simp [σ₁] at hq; omega, ?_, fun _ _ ↦ rfl, fun r hr ↦ ?_,
      rfl, rfl, rfl, fun _ _ ↦ ⟨rfl, rfl⟩, by simp [σ₁]⟩
    · simp only [σ₁, RealRAMState.writeRegN_regN_self,
        RealRAMState.writeRegN_regN_ne _ (by decide : (25 : Fin 32) ≠ 27),
        RealRAMState.writeRegN_regN_ne _ (by decide : (25 : Fin 32) ≠ 26),
        RealRAMState.writeRegN_regN_ne _ (by decide : (26 : Fin 32) ≠ 27),
        arraySlice_empty _ (le_refl left), List.nil_append]
      rw [arraySlice_append perm hlm hmr]
    · have h1 : r ≠ 27 := fun h ↦ by subst h; omega
      have h2 : r ≠ 26 := fun h ↦ by subst h; omega
      have h3 : r ≠ 25 := fun h ↦ by subst h; omega
      simp [σ₁, h1, h2, h3]
  -- Helper step preservation for taking from left (`25`) or right (`26`):
  have hstep_left : ∀ σ, LoopInv σ → σ.regN 25 < mid →
      (σ.regN 26 < right → key (perm (σ.regN 25)) ≤ key (perm (σ.regN 26))) →
      let idx := σ.regN 25
      let out := σ.regN 27
      let σ' := ((σ.writeArrN tmpBank out (perm idx)).writeRegN 25 (idx + 1)).writeRegN 27 (out + 1)
      LoopInv σ' := by
    intro σ hI hi hle idx out σ'
    obtain ⟨hli, him, hmj, hjr, hout, hso, hub, hpm, hout_eq, hregN, hregR, harrR, hhighR, hoth,
      hhighT⟩ := hI
    have htmp_eq : ∀ k, k < out → σ'.arrN tmpBank k = σ.arrN tmpBank k := fun k hk ↦ by
      simp [σ', RealRAMState.writeArrN_arrN_ne_idx _ _ (by omega : k ≠ out)]
    have htmp_out : σ'.arrN tmpBank out = perm idx := by simp [σ']
    have hslice_snoc : arraySlice (σ'.arrN tmpBank) left (out + 1) =
        arraySlice (σ.arrN tmpBank) left out ++ [perm idx] := by
      rw [arraySlice_snoc _ (by omega), htmp_out,
        arraySlice_congr fun k _ hk2 ↦ htmp_eq k hk2]
    refine ⟨by simp [σ']; omega, by simp [σ']; omega, by simp [σ']; omega, by simp [σ']; omega,
      by simp [σ']; omega, ?_, ?_, ?_, ?_, ?_, hregR, harrR, hhighR, ?_, ?_⟩
    · intro p q hp hpq hq
      simp only [σ', RealRAMState.writeRegN_regN_self] at hq
      by_cases hq' : q < out
      · rw [htmp_eq p (by omega), htmp_eq q hq']; exact hso p q hp hpq hq'
      · have hqeq : q = out := by omega
        subst hqeq; rw [htmp_out]
        by_cases hp' : p < out
        · rw [htmp_eq p hp']; exact (hub p hp hp').1 hi
        · have hpeq : p = out := by omega
          subst hpeq; rw [htmp_out]
    · intro p hp hq
      simp only [σ', RealRAMState.writeRegN_regN_self,
        RealRAMState.writeRegN_regN_ne _ (by decide : (25 : Fin 32) ≠ 27),
        RealRAMState.writeRegN_regN_ne _ (by decide : (26 : Fin 32) ≠ 27),
        RealRAMState.writeRegN_regN_ne _ (by decide : (26 : Fin 32) ≠ 25)] at hq ⊢
      by_cases hp' : p < out
      · rw [htmp_eq p hp']
        exact ⟨fun hi' ↦ ((hub p hp hp').1 hi).trans (hsort1 idx (idx + 1) hli (by omega) hi'),
          fun hj' ↦ (hub p hp hp').2 hj'⟩
      · have hpeq : p = out := by omega
        subst hpeq; rw [htmp_out]
        exact ⟨fun hi' ↦ hsort1 idx (idx + 1) hli (by omega) hi', hle⟩
    · simp only [σ', RealRAMState.writeRegN_regN_self,
        RealRAMState.writeRegN_regN_ne _ (by decide : (25 : Fin 32) ≠ 27),
        RealRAMState.writeRegN_regN_ne _ (by decide : (26 : Fin 32) ≠ 27),
        RealRAMState.writeRegN_regN_ne _ (by decide : (26 : Fin 32) ≠ 25),
        RealRAMState.writeArrN_regN]
      have hcons := arraySlice_cons perm hi
      rw [hcons] at hpm
      have hsw : (arraySlice (σ.arrN tmpBank) left out ++ [perm idx]) ++
          arraySlice perm (idx + 1) mid ++ arraySlice perm (σ.regN 26) right =
          arraySlice (σ.arrN tmpBank) left out ++ (perm idx :: arraySlice perm (idx + 1) mid) ++
          arraySlice perm (σ.regN 26) right := by simp [List.append_assoc]
      dsimp only [idx, out] at hslice_snoc hsw ⊢
      rw [hslice_snoc, hsw]
      exact hpm
    · intro k hk
      simp only [σ', RealRAMState.writeRegN_regN_self] at hk
      have hne_k : k ≠ out := by omega
      simp only [σ', RealRAMState.writeRegN_arrN, RealRAMState.writeArrN_arrN_ne_idx _ _ hne_k]
      exact hout_eq k (by omega)
    · intro r hr
      have h1 : r ≠ 27 := fun h ↦ by subst h; omega
      have h2 : r ≠ 25 := fun h ↦ by subst h; omega
      simp only [σ', RealRAMState.writeRegN_regN_ne _ h1, RealRAMState.writeRegN_regN_ne _ h2,
        RealRAMState.writeArrN_regN]
      exact hregN r hr
    · intro id hid
      simp only [σ', RealRAMState.writeRegN_arrN, RealRAMState.writeRegN_highN,
        RealRAMState.writeArrN_arrN_ne_id _ hid, RealRAMState.writeArrN_highN_ne _ hid]
      exact hoth id hid
    · simp only [σ', RealRAMState.writeRegN_highN, RealRAMState.writeArrN_highN_self,
        RealRAMState.writeRegN_regN_self]
      omega
  have hstep_right : ∀ σ, LoopInv σ → σ.regN 26 < right →
      (σ.regN 25 < mid → key (perm (σ.regN 26)) ≤ key (perm (σ.regN 25))) →
      let idx := σ.regN 26
      let out := σ.regN 27
      let σ' := ((σ.writeArrN tmpBank out (perm idx)).writeRegN 26 (idx + 1)).writeRegN 27 (out + 1)
      LoopInv σ' := by
    intro σ hI hj hle idx out σ'
    obtain ⟨hli, him, hmj, hjr, hout, hso, hub, hpm, hout_eq, hregN, hregR, harrR, hhighR, hoth,
      hhighT⟩ := hI
    have htmp_eq : ∀ k, k < out → σ'.arrN tmpBank k = σ.arrN tmpBank k := fun k hk ↦ by
      simp [σ', RealRAMState.writeArrN_arrN_ne_idx _ _ (by omega : k ≠ out)]
    have htmp_out : σ'.arrN tmpBank out = perm idx := by simp [σ']
    have hslice_snoc : arraySlice (σ'.arrN tmpBank) left (out + 1) =
        arraySlice (σ.arrN tmpBank) left out ++ [perm idx] := by
      rw [arraySlice_snoc _ (by omega), htmp_out,
        arraySlice_congr fun k _ hk2 ↦ htmp_eq k hk2]
    refine ⟨by simp [σ']; omega, by simp [σ']; omega, by simp [σ']; omega, by simp [σ']; omega,
      by simp [σ']; omega, ?_, ?_, ?_, ?_, ?_, hregR, harrR, hhighR, ?_, ?_⟩
    · intro p q hp hpq hq
      simp only [σ', RealRAMState.writeRegN_regN_self] at hq
      by_cases hq' : q < out
      · rw [htmp_eq p (by omega), htmp_eq q hq']; exact hso p q hp hpq hq'
      · have hqeq : q = out := by omega
        subst hqeq; rw [htmp_out]
        by_cases hp' : p < out
        · rw [htmp_eq p hp']; exact (hub p hp hp').2 hj
        · have hpeq : p = out := by omega
          subst hpeq; rw [htmp_out]
    · intro p hp hq
      simp only [σ', RealRAMState.writeRegN_regN_self,
        RealRAMState.writeRegN_regN_ne _ (by decide : (25 : Fin 32) ≠ 27),
        RealRAMState.writeRegN_regN_ne _ (by decide : (25 : Fin 32) ≠ 26),
        RealRAMState.writeRegN_regN_ne _ (by decide : (26 : Fin 32) ≠ 27)] at hq ⊢
      by_cases hp' : p < out
      · rw [htmp_eq p hp']
        exact ⟨fun hi' ↦ (hub p hp hp').1 hi',
          fun hj' ↦ ((hub p hp hp').2 hj).trans (hsort2 idx (idx + 1) hmj (by omega) hj')⟩
      · have hpeq : p = out := by omega
        subst hpeq; rw [htmp_out]
        exact ⟨hle, fun hj' ↦ hsort2 idx (idx + 1) hmj (by omega) hj'⟩
    · simp only [σ', RealRAMState.writeRegN_regN_self,
        RealRAMState.writeRegN_regN_ne _ (by decide : (25 : Fin 32) ≠ 27),
        RealRAMState.writeRegN_regN_ne _ (by decide : (25 : Fin 32) ≠ 26),
        RealRAMState.writeRegN_regN_ne _ (by decide : (26 : Fin 32) ≠ 27)]
      have hcons := arraySlice_cons perm hj
      rw [hcons] at hpm
      have hs : arraySlice (σ'.arrN tmpBank) left (out + 1) =
          arraySlice (σ.arrN tmpBank) left out ++ [perm idx] := hslice_snoc
      have hmove : List.Perm
          ((arraySlice (σ.arrN tmpBank) left out ++ [perm idx]) ++
            arraySlice perm (σ.regN 25) mid ++ arraySlice perm (idx + 1) right)
          (arraySlice (σ.arrN tmpBank) left out ++ arraySlice perm (σ.regN 25) mid ++
            (perm idx :: arraySlice perm (idx + 1) right)) := by
        simp only [List.append_assoc, List.singleton_append]
        exact List.Perm.append_left _ List.perm_middle.symm
      rw [hslice_snoc]
      exact hmove.trans hpm
    · intro k hk
      simp only [σ', RealRAMState.writeRegN_regN_self] at hk
      have hne_k : k ≠ out := by omega
      simp only [σ', RealRAMState.writeRegN_arrN, RealRAMState.writeArrN_arrN_ne_idx _ _ hne_k]
      exact hout_eq k (by omega)
    · intro r hr
      have h1 : r ≠ 27 := fun h ↦ by subst h; omega
      have h2 : r ≠ 26 := fun h ↦ by subst h; omega
      simp only [σ', RealRAMState.writeRegN_regN_ne _ h1, RealRAMState.writeRegN_regN_ne _ h2,
        RealRAMState.writeArrN_regN]
      exact hregN r hr
    · intro id hid
      simp only [σ', RealRAMState.writeRegN_arrN, RealRAMState.writeRegN_highN,
        RealRAMState.writeArrN_arrN_ne_id _ hid, RealRAMState.writeArrN_highN_ne _ hid]
      exact hoth id hid
    · simp only [σ', RealRAMState.writeRegN_highN, RealRAMState.writeArrN_highN_self,
        RealRAMState.writeRegN_regN_self]
      omega
  -- Loop 1: main two-pointer merge (`i < mid ∧ j < right`).
  let c1 : BExpr := .band (.nlt (.reg 25) (.reg 23)) (.nlt (.reg 26) (.reg 24))
  let body1 : Stmt false :=
    .ite (.rle (.load keyBank (.load permBank (.reg 25)))
               (.load keyBank (.load permBank (.reg 26))))
      (seqList [.storeN tmpBank (.reg 27) (.load permBank (.reg 25)),
        .setN 25 (.add (.reg 25) (.const 1)), .setN 27 (.add (.reg 27) (.const 1))])
      (seqList [.storeN tmpBank (.reg 27) (.load permBank (.reg 26)),
        .setN 26 (.add (.reg 26) (.const 1)), .setN 27 (.add (.reg 27) (.const 1))])
  obtain ⟨σ₂, t₁, he₁, hInv₂, hc₁_f, ht₁⟩ :=
    exec_while_potential (c := c1) (body := body1) LoopInv
      (fun σ ↦ right - σ.regN 27) (fun σ ↦ 35 * (right - σ.regN 27))
      (fun σ hI hct ↦ by
        have h23 : σ.regN 23 = mid := hI.2.2.2.2.2.2.2.2.2.1 23 (by decide)
        have h24 : σ.regN 24 = right := hI.2.2.2.2.2.2.2.2.2.1 24 (by decide)
        have hperm : σ.arrN permBank = perm := (hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1 permBank hne).1
        have harrR : σ.arrR = σ₀.arrR := hI.2.2.2.2.2.2.2.2.2.2.2.1
        have hlt : σ.regN 25 < mid ∧ σ.regN 26 < right := by
          simp only [c1, evalB_band, evalB_nlt, evalN, h23, h24, Bool.and_eq_true,
            decide_eq_true_eq] at hct
          exact hct
        have hout_lt : σ.regN 27 < right := by
          have := hI.2.2.2.2.1; have := hI.1; have := hI.2.1; have := hI.2.2.1; omega
        by_cases hcmp : key (perm (σ.regN 25)) ≤ key (perm (σ.regN 26))
        · have hc : evalB (.rle (.load keyBank (.load permBank (.reg 25)))
              (.load keyBank (.load permBank (.reg 26)))) σ = true := by
            simp [evalR, evalN, harrR, hperm, key, hcmp]
          have hst := exec_mergeStep permBank tmpBank 25 (by decide) σ
          rw [hperm] at hst
          refine ⟨_, _, .iteTrue hc hst, hstep_left σ hI hlt.1 (fun _ ↦ hcmp), ?_, ?_⟩
          · simp only [RealRAMState.writeRegN_regN_self]; omega
          · have h1 : costB c1 = 7 := rfl
            have h2 : costB (.rle (.load keyBank (.load permBank (.reg 25)))
              (.load keyBank (.load permBank (.reg 26)))) = 7 := rfl
            simp only [RealRAMState.writeRegN_regN_self]
            omega
        · have hc : evalB (.rle (.load keyBank (.load permBank (.reg 25)))
              (.load keyBank (.load permBank (.reg 26)))) σ = false := by
            simp [evalR, evalN, harrR, hperm, key, hcmp]
          have hle_r : key (perm (σ.regN 26)) ≤ key (perm (σ.regN 25)) := (not_le.mp hcmp).le
          have hst := exec_mergeStep permBank tmpBank 26 (by decide) σ
          rw [hperm] at hst
          refine ⟨_, _, .iteFalse hc hst, hstep_right σ hI hlt.2 (fun _ ↦ hle_r), ?_, ?_⟩
          · simp only [RealRAMState.writeRegN_regN_self]; omega
          · have h1 : costB c1 = 7 := rfl
            have h2 : costB (.rle (.load keyBank (.load permBank (.reg 25)))
              (.load keyBank (.load permBank (.reg 26)))) = 7 := rfl
            simp only [RealRAMState.writeRegN_regN_self]
            omega)
      σ₁ hInv₁
  -- At exit of Loop 1: either `i = mid` or `j = right`!
  have hexit1 : σ₂.regN 25 = mid ∨ σ₂.regN 26 = right := by
    have h23 : σ₂.regN 23 = mid := hInv₂.2.2.2.2.2.2.2.2.2.1 23 (by decide)
    have h24 : σ₂.regN 24 = right := hInv₂.2.2.2.2.2.2.2.2.2.1 24 (by decide)
    simp only [c1, evalB_band, evalB_nlt, evalN, h23, h24, Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at hc₁_f
    rcases hc₁_f with h1 | h2
    · exact Or.inl (by have := hInv₂.2.1; omega)
    · exact Or.inr (by have := hInv₂.2.2.2.1; omega)
  -- Loop 2: drain remaining left run (`i < mid`), preserving `σ.regN 25 = mid ∨ σ.regN 26 = right`.
  let LoopInv2 : RealRAMState → Prop := fun σ ↦ LoopInv σ ∧ (σ.regN 25 = mid ∨ σ.regN 26 = right)
  obtain ⟨σ₃, t₂, he₂, hInv₃, hc₂_f, ht₂⟩ :=
    exec_while_potential (c := .nlt (.reg 25) (.reg 23))
      (body := seqList [.storeN tmpBank (.reg 27) (.load permBank (.reg 25)),
        .setN 25 (.add (.reg 25) (.const 1)), .setN 27 (.add (.reg 27) (.const 1))])
      LoopInv2 (fun σ ↦ right - σ.regN 27) (fun σ ↦ 35 * (right - σ.regN 27))
      (fun σ ⟨hI, hor⟩ hct ↦ by
        have h23 : σ.regN 23 = mid := hI.2.2.2.2.2.2.2.2.2.1 23 (by decide)
        have hi : σ.regN 25 < mid := by simpa [evalN, h23] using hct
        have hj : σ.regN 26 = right := hor.resolve_left (by omega)
        have hperm : σ.arrN permBank = perm := (hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1 permBank hne).1
        have hout_lt : σ.regN 27 < right := by
          have := hI.2.2.2.2.1; have := hI.1; have := hI.2.2.1; omega
        have hst := exec_mergeStep permBank tmpBank 25 (by decide) σ
        rw [hperm] at hst
        refine ⟨_, 12, hst, ⟨hstep_left σ hI hi (fun hlt ↦ by omega), Or.inr (by simp [hj])⟩,
          by simp; omega, ?_⟩
        have hc : costB (.nlt (.reg 25) (.reg 23)) = 3 := rfl
        simp only [RealRAMState.writeRegN_regN_self]
        omega)
      σ₂ ⟨hInv₂, hexit1⟩
  have hi_mid₃ : σ₃.regN 25 = mid := by
    have h23 : σ₃.regN 23 = mid := hInv₃.1.2.2.2.2.2.2.2.2.2.1 23 (by decide)
    have hnot : ¬ σ₃.regN 25 < mid := by simpa [evalN, h23] using hc₂_f
    have := hInv₃.1.2.1; omega
  -- Loop 3: drain remaining right run (`j < right`), preserving `σ.regN 25 = mid`.
  let LoopInv3 : RealRAMState → Prop := fun σ ↦ LoopInv σ ∧ σ.regN 25 = mid
  obtain ⟨σ₄, t₃, he₃, hInv₄, hc₃_f, ht₃⟩ :=
    exec_while_potential (c := .nlt (.reg 26) (.reg 24))
      (body := seqList [.storeN tmpBank (.reg 27) (.load permBank (.reg 26)),
        .setN 26 (.add (.reg 26) (.const 1)), .setN 27 (.add (.reg 27) (.const 1))])
      LoopInv3 (fun σ ↦ right - σ.regN 27) (fun σ ↦ 35 * (right - σ.regN 27))
      (fun σ ⟨hI, him⟩ hct ↦ by
        have h24 : σ.regN 24 = right := hI.2.2.2.2.2.2.2.2.2.1 24 (by decide)
        have hj : σ.regN 26 < right := by simpa [evalN, h24] using hct
        have hperm : σ.arrN permBank = perm := (hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1 permBank hne).1
        have hout_lt : σ.regN 27 < right := by
          have := hI.2.2.2.2.1; have := hI.1; have := hI.2.2.1; omega
        have hst := exec_mergeStep permBank tmpBank 26 (by decide) σ
        rw [hperm] at hst
        refine ⟨_, 12, hst, ⟨hstep_right σ hI hj (fun hlt ↦ by omega), by simp [him]⟩,
          by simp; omega, ?_⟩
        have hc : costB (.nlt (.reg 26) (.reg 24)) = 3 := rfl
        simp only [RealRAMState.writeRegN_regN_self]
        omega)
      σ₃ ⟨hInv₃.1, hi_mid₃⟩
  have hj_right₄ : σ₄.regN 26 = right := by
    have h24 : σ₄.regN 24 = right := hInv₄.1.2.2.2.2.2.2.2.2.2.1 24 (by decide)
    have hnot : ¬ σ₄.regN 26 < right := by simpa [evalN, h24] using hc₃_f
    have := hInv₄.1.2.2.2.1; omega
  have hout₄ : σ₄.regN 27 = right := by
    have := hInv₄.1.2.2.2.2.1; have := hInv₄.2; omega
  have he_all : Exec (mergeBlockStmt keyBank permBank tmpBank) σ₀ σ₄
      (2 + (2 + (2 + (t₁ + (t₂ + t₃))))) :=
    .seq e_init1 (.seq e_init2 (.seq e_init3 (.seq he₁ (.seq he₂ he₃))))
  obtain ⟨_, _, _, _, _, hso₄, _, hpm₄, hout_eq₄, hregN₄, hregR₄, harrR₄, hhighR₄, hoth₄,
    hhighT₄⟩ := hInv₄.1
  rw [hout₄, hInv₄.2, hj_right₄, arraySlice_empty perm (le_refl mid),
    arraySlice_empty perm (le_refl right), List.append_nil, List.append_nil] at hpm₄
  rw [hout₄] at hso₄ hout_eq₄ hhighT₄
  refine ⟨σ₄, _, he_all, hso₄, hpm₄, hout_eq₄, hregN₄, hregR₄, harrR₄, hhighR₄, hoth₄, hhighT₄, ?_⟩
  have hΦ₁ : right - σ₁.regN 27 = right - left := by simp [σ₁]
  have hc1 : costB c1 = 7 := rfl
  have hc2 : costB (.nlt (.reg 25) (.reg 23)) = 3 := rfl
  have hc3 : costB (.nlt (.reg 26) (.reg 24)) = 3 := rfl
  omega

/-- Exact Hoare rule for one doubling pass `mergePassStmt`: if every `width`-block of `permBank`
is sorted (`width ≥ 1`), then after `mergePassStmt` every `2 * width`-block of `permBank` is
sorted and is a permutation of the same `2 * width`-block before the pass (and the global slice
`0..N-1` is a permutation of its initial contents). -/
theorem exec_mergePassStmt (keyBank permBank tmpBank : Fin 16) (hne : permBank ≠ tmpBank)
    (σ₀ : RealRAMState) (hw : 1 ≤ σ₀.regN 21)
    (hblocks : ∀ q, SliceSorted (σ₀.arrR keyBank) (σ₀.arrN permBank)
      (min (q * σ₀.regN 21) (σ₀.regN 20)) (min ((q + 1) * σ₀.regN 21) (σ₀.regN 20))) :
    let N := σ₀.regN 20
    let w := σ₀.regN 21
    ∃ σ' t, Exec (mergePassStmt keyBank permBank tmpBank) σ₀ σ' t ∧
      (∀ q, SliceSorted (σ₀.arrR keyBank) (σ'.arrN permBank)
        (min (q * (2 * w)) N) (min ((q + 1) * (2 * w)) N)) ∧
      (∀ q, (arraySlice (σ'.arrN permBank) (min (q * (2 * w)) N) (min ((q + 1) * (2 * w)) N)).Perm
        (arraySlice (σ₀.arrN permBank) (min (q * (2 * w)) N) (min ((q + 1) * (2 * w)) N))) ∧
      (arraySlice (σ'.arrN permBank) 0 N).Perm (arraySlice (σ₀.arrN permBank) 0 N) ∧
      (∀ r : Fin 32, r.val ≤ 21 → σ'.regN r = σ₀.regN r) ∧
      σ'.regR = σ₀.regR ∧ σ'.arrR = σ₀.arrR ∧ σ'.highR = σ₀.highR ∧
      (∀ id : Fin 16, id ≠ permBank → id ≠ tmpBank →
        σ'.arrN id = σ₀.arrN id ∧ σ'.highN id = σ₀.highN id) ∧
      σ'.highN permBank ≤ max (σ₀.highN permBank) N ∧
      σ'.highN tmpBank ≤ max (σ₀.highN tmpBank) N ∧
      t ≤ 220 * N + 40 := by
  intro N w
  let key := σ₀.arrR keyBank
  let perm0 := σ₀.arrN permBank
  -- Invariant of the block-merging loop over `left = 2 * w * q`:
  let PassInv : RealRAMState → Prop := fun σ ↦
    ∃ q : ℕ, σ.regN 22 = q * (2 * w) ∧
    (∀ r < q, SliceSorted key (σ.arrN tmpBank) (min (r * (2 * w)) N) (min ((r + 1) * (2 * w)) N)) ∧
    (∀ r < q,
      (arraySlice (σ.arrN tmpBank) (min (r * (2 * w)) N) (min ((r + 1) * (2 * w)) N)).Perm
        (arraySlice perm0 (min (r * (2 * w)) N) (min ((r + 1) * (2 * w)) N))) ∧
    (arraySlice (σ.arrN tmpBank) 0 (min (q * (2 * w)) N)).Perm
      (arraySlice perm0 0 (min (q * (2 * w)) N)) ∧
    (∀ r : Fin 32, r.val ≤ 21 → σ.regN r = σ₀.regN r) ∧
    σ.regR = σ₀.regR ∧ σ.arrR = σ₀.arrR ∧ σ.highR = σ₀.highR ∧
    (∀ id : Fin 16, id ≠ tmpBank → σ.arrN id = σ₀.arrN id ∧ σ.highN id = σ₀.highN id) ∧
    σ.highN tmpBank ≤ max (σ₀.highN tmpBank) (min (q * (2 * w)) N)
  let σ₁ := σ₀.writeRegN 22 0
  have he_init : Exec (b := false) (.setN 22 (.const 0)) σ₀ σ₁ 2 := .setN _ _ _
  have hInv₁ : PassInv σ₁ :=
    ⟨0, by simp [σ₁], fun _ hr ↦ by omega, fun _ hr ↦ by omega, by simp [arraySlice_empty],
      fun r hr ↦ by
        have : r ≠ 22 := fun h ↦ by subst h; omega
        simp [σ₁, this], rfl, rfl, rfl, fun _ _ ↦ ⟨rfl, rfl⟩, by simp [σ₁]⟩
  let loopBody : Stmt false :=
    .seq
      (seqList [
        .setN 23 (.add (.reg 22) (.reg 21)),
        Stmt.ifThen (.nlt (.reg 20) (.reg 23)) (.setN 23 (.reg 20)),
        .setN 24 (.add (.reg 22) (.mul (.const 2) (.reg 21))),
        Stmt.ifThen (.nlt (.reg 20) (.reg 24)) (.setN 24 (.reg 20))
      ])
      (.seq (mergeBlockStmt keyBank permBank tmpBank)
        (.setN 22 (.add (.reg 22) (.mul (.const 2) (.reg 21)))))
  obtain ⟨σ₂, t₁, he₁, hInv₂, hc₁_f, ht₁⟩ :=
    exec_while_potential (c := .nlt (.reg 22) (.reg 20)) (body := loopBody) PassInv
      (fun σ ↦ N - σ.regN 22) (fun σ ↦ 200 * (N - σ.regN 22))
      (fun σ hI hct ↦ by
        obtain ⟨q, hq, hso, hblpm, hpm, hregN, hregR, harrR, hhighR, hoth, hhighT⟩ := hI
        have hN : σ.regN 20 = N := hregN 20 (by decide)
        have hw' : σ.regN 21 = w := hregN 21 (by decide)
        have hlt : σ.regN 22 < N := by simpa [evalN, hN] using hct
        let left := q * (2 * w)
        let mid := min (left + w) N
        let right := min (left + 2 * w) N
        -- Step A: compute `regN 23 := mid`, `regN 24 := right` in `≤ 25` steps.
        let σa := (σ.writeRegN 23 mid).writeRegN 24 right
        have he_bounds : ∃ tb, Exec (b := false)
            (seqList [
              .setN 23 (.add (.reg 22) (.reg 21)),
              Stmt.ifThen (.nlt (.reg 20) (.reg 23)) (.setN 23 (.reg 20)),
              .setN 24 (.add (.reg 22) (.mul (.const 2) (.reg 21))),
              Stmt.ifThen (.nlt (.reg 20) (.reg 24)) (.setN 24 (.reg 20))]) σ σa tb ∧
            tb ≤ 28 := by
          let s1 := σ.writeRegN 23 (left + w)
          have e1 : Exec (b := false) (.setN 23 (.add (.reg 22) (.reg 21))) σ s1 4 := by
            have hv : evalN (.add (.reg 22) (.reg 21)) σ = left + w := by
              simp [evalN, hq, hw', left]
            dsimp only [s1]; rw [← hv]; exact .setN _ _ _
          have he2 : ∃ t2, Exec (b := false)
              (Stmt.ifThen (.nlt (.reg 20) (.reg 23)) (.setN 23 (.reg 20))) s1
              (σ.writeRegN 23 mid) t2 ∧ t2 ≤ 7 := by
            by_cases hlt1 : N < left + w
            · have hc : evalB (.nlt (.reg 20) (.reg 23)) s1 = true := by
                simp [evalN, s1, hN, hlt1]
              have es : Exec (b := false) (.setN 23 (.reg 20)) s1 (σ.writeRegN 23 mid) 2 := by
                have hv : evalN (.reg 20) s1 = mid := by
                  simp [evalN, s1, hN, mid, min_eq_right hlt1.le]
                have hwr : s1.writeRegN 23 mid = σ.writeRegN 23 mid := by
                  ext r <;> by_cases hr : r = 23 <;> simp [s1, hr]
                rw [← hwr, ← hv]; exact .setN _ _ _
              exact ⟨_, .iteTrue hc es, by decide⟩
            · have hc : evalB (.nlt (.reg 20) (.reg 23)) s1 = false := by
                simp [evalN, s1, hN, hlt1]
              have hEq : s1 = σ.writeRegN 23 mid := by
                simp [s1, mid, min_eq_left (not_lt.mp hlt1)]
              exact ⟨_, by rw [← hEq]; exact .iteFalse hc (.skip s1), by decide⟩
          obtain ⟨t2, e2, ht2⟩ := he2
          let s2 := σ.writeRegN 23 mid
          let s3 := s2.writeRegN 24 (left + 2 * w)
          have e3 : Exec (b := false)
              (.setN 24 (.add (.reg 22) (.mul (.const 2) (.reg 21)))) s2 s3 6 := by
            have hv : evalN (.add (.reg 22) (.mul (.const 2) (.reg 21))) s2 = left + 2 * w := by
              simp [evalN, s2, hq, hw', left]
            dsimp only [s3]; rw [← hv]; exact .setN _ _ _
          have he4 : ∃ t4, Exec (b := false)
              (Stmt.ifThen (.nlt (.reg 20) (.reg 24)) (.setN 24 (.reg 20))) s3 σa t4 ∧ t4 ≤ 7 := by
            by_cases hlt2 : N < left + 2 * w
            · have hc : evalB (.nlt (.reg 20) (.reg 24)) s3 = true := by
                simp [evalN, s3, s2, hN, hlt2]
              have es : Exec (b := false) (.setN 24 (.reg 20)) s3 σa 2 := by
                have hv : evalN (.reg 20) s3 = right := by
                  simp [evalN, s3, s2, hN, right, min_eq_right hlt2.le]
                have hwr : s3.writeRegN 24 right = σa := by
                  ext r <;> by_cases hr : r = 24 <;> simp [s3, s2, σa, hr]
                rw [← hwr, ← hv]; exact .setN _ _ _
              exact ⟨_, .iteTrue hc es, by decide⟩
            · have hc : evalB (.nlt (.reg 20) (.reg 24)) s3 = false := by
                simp [evalN, s3, s2, hN, hlt2]
              have hEq : s3 = σa := by
                simp [s3, s2, σa, right, min_eq_left (not_lt.mp hlt2)]
              exact ⟨_, by rw [← hEq]; exact .iteFalse hc (.skip s3), by decide⟩
          obtain ⟨t4, e4, ht4⟩ := he4
          exact ⟨4 + (t2 + (6 + t4)), .seq e1 (.seq e2 (.seq e3 e4)), by omega⟩
        obtain ⟨tb, heb, htb⟩ := he_bounds
        have ha22 : σa.regN 22 = left := by simp [σa, hq, left]
        have ha23 : σa.regN 23 = mid := by simp [σa]
        have ha24 : σa.regN 24 = right := by simp [σa]
        have hperm_a : σa.arrN permBank = perm0 := by
          simp only [σa, RealRAMState.writeRegN_arrN]; exact (hoth permBank hne).1
        have hkey_a : σa.arrR keyBank = key := by
          simp only [σa, RealRAMState.writeRegN_arrR, harrR]; rfl
        have hsort1 : SliceSorted (σa.arrR keyBank) (σa.arrN permBank) (σa.regN 22) (σa.regN 23)
          := by
          rw [hkey_a, hperm_a, ha22, ha23]
          have h1 := hblocks (2 * q)
          have heq1 : min (2 * q * w) N = left := by
            have : 2 * q * w = left := by dsimp [left]; ring
            rw [this]; exact min_eq_left (by omega)
          have heq2 : min ((2 * q + 1) * w) N = mid := by
            have : (2 * q + 1) * w = left + w := by dsimp [left]; ring
            rw [this]
          simpa [heq1, heq2, key, perm0, N, w] using h1
        have hsort2 : SliceSorted (σa.arrR keyBank) (σa.arrN permBank) (σa.regN 23) (σa.regN 24)
          := by
          rw [hkey_a, hperm_a, ha23, ha24]
          have h2 := hblocks (2 * q + 1)
          have heq1 : min ((2 * q + 1) * w) N = mid := by
            have : (2 * q + 1) * w = left + w := by dsimp [left]; ring
            rw [this]
          have heq2 : min ((2 * q + 1 + 1) * w) N = right := by
            have : (2 * q + 1 + 1) * w = left + 2 * w := by dsimp [left]; ring
            rw [this]
          simpa [heq1, heq2, key, perm0, N, w] using h2
        obtain ⟨σb, tm, hem, hso_b, hpm_b, hout_b, hregN_b, hregR_b, harrR_b, hhighR_b, hoth_b,
          hhighT_b, htm⟩ :=
          exec_mergeBlockStmt keyBank permBank tmpBank hne σa
            (by rw [ha22, ha23]; exact le_min (by omega) (by omega))
            (by rw [ha23, ha24]; exact min_le_min_right N (by omega))
            hsort1 hsort2
        let σc := σb.writeRegN 22 ((q + 1) * (2 * w))
        have he_inc : Exec (b := false)
            (.setN 22 (.add (.reg 22) (.mul (.const 2) (.reg 21)))) σb σc 6 := by
          have hv : evalN (.add (.reg 22) (.mul (.const 2) (.reg 21))) σb = (q + 1) * (2 * w) := by
            have h22b : σb.regN 22 = left := by rw [hregN_b 22 (by decide), ha22]
            have h21b : σb.regN 21 = w := by rw [hregN_b 21 (by decide)]; simp [σa, hw']
            simp only [evalN, h22b, h21b, left]; ring
          dsimp only [σc]; rw [← hv]; exact .setN _ _ _
        have hright_eq : right = min ((q + 1) * (2 * w)) N := by
          have : left + 2 * w = (q + 1) * (2 * w) := by dsimp [left]; ring
          simp [right, this]
        have hleft_eq : left = min (q * (2 * w)) N := (min_eq_left (by omega)).symm
        have hPass_c : PassInv σc := by
          refine ⟨q + 1, by simp [σc], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro r hr
            by_cases hrq : r < q
            · have hle_l : min ((r + 1) * (2 * w)) N ≤ left := by
                have : (r + 1) * (2 * w) ≤ q * (2 * w) := Nat.mul_le_mul_right _ hrq
                exact (min_le_left _ _).trans this
              intro p1 p2 hp1 hp12 hp2
              have h1 : σc.arrN tmpBank p1 = σ.arrN tmpBank p1 := by
                simp only [σc, RealRAMState.writeRegN_arrN]
                exact hout_b p1 (Or.inl (by rw [ha22]; omega))
              have h2 : σc.arrN tmpBank p2 = σ.arrN tmpBank p2 := by
                simp only [σc, RealRAMState.writeRegN_arrN]
                exact hout_b p2 (Or.inl (by rw [ha22]; omega))
              rw [h1, h2]; exact hso r hrq p1 p2 hp1 hp12 hp2
            · have hreq : r = q := by omega
              subst hreq
              simpa [σc, hkey_a, ha22, ha24, hleft_eq, hright_eq] using hso_b
          · intro r hr
            by_cases hrq : r < q
            · have hle_l : min ((r + 1) * (2 * w)) N ≤ left := by
                have : (r + 1) * (2 * w) ≤ q * (2 * w) := Nat.mul_le_mul_right _ hrq
                exact (min_le_left _ _).trans this
              have hcongr : arraySlice (σc.arrN tmpBank) (min (r * (2 * w)) N)
                  (min ((r + 1) * (2 * w)) N) =
                  arraySlice (σ.arrN tmpBank) (min (r * (2 * w)) N) (min ((r + 1) * (2 * w)) N) :=
                arraySlice_congr fun k _ hk ↦ by
                  simp only [σc, RealRAMState.writeRegN_arrN]
                  exact hout_b k (Or.inl (by rw [ha22]; omega))
              rw [hcongr]; exact hblpm r hrq
            · have hreq : r = q := by omega
              subst hreq
              simpa [σc, hperm_a, ha22, ha24, hleft_eq, hright_eq] using hpm_b
          · rw [← hright_eq]
            have h1 : arraySlice (σc.arrN tmpBank) 0 right =
                arraySlice (σc.arrN tmpBank) 0 left ++ arraySlice (σc.arrN tmpBank) left right :=
              (arraySlice_append _ (Nat.zero_le left) (by omega)).symm
            have h2 : arraySlice perm0 0 right =
                arraySlice perm0 0 left ++ arraySlice perm0 left right :=
              (arraySlice_append _ (Nat.zero_le left) (by omega)).symm
            have hpref : arraySlice (σc.arrN tmpBank) 0 left = arraySlice (σ.arrN tmpBank) 0 left :=
              arraySlice_congr fun k _ hk ↦ by
                simp only [σc, RealRAMState.writeRegN_arrN]
                exact hout_b k (Or.inl (by rw [ha22]; exact hk))
            rw [h1, h2, hpref]
            refine List.Perm.append (by simpa [hleft_eq] using hpm) ?_
            simpa [σc, hperm_a, ha22, ha24] using hpm_b
          · intro r hr
            have hne22 : r ≠ 22 := fun h ↦ by subst h; omega
            have hne23 : r ≠ 23 := fun h ↦ by subst h; omega
            have hne24 : r ≠ 24 := fun h ↦ by subst h; omega
            simp only [σc, RealRAMState.writeRegN_regN_ne _ hne22]
            rw [hregN_b r (by omega)]
            simp only [σa, RealRAMState.writeRegN_regN_ne _ hne24,
              RealRAMState.writeRegN_regN_ne _ hne23]
            exact hregN r hr
          · rw [RealRAMState.writeRegN_regR, hregR_b]; exact hregR
          · rw [RealRAMState.writeRegN_arrR, harrR_b]; exact harrR
          · rw [RealRAMState.writeRegN_highR, hhighR_b]; exact hhighR
          · intro id hid
            simp only [σc, RealRAMState.writeRegN_arrN, RealRAMState.writeRegN_highN]
            obtain ⟨h1, h2⟩ := hoth_b id hid
            rw [h1, h2]; exact hoth id hid
          · simp only [σc, RealRAMState.writeRegN_highN]
            rw [← hright_eq]
            have h1 : σa.highN tmpBank = σ.highN tmpBank := rfl
            rw [ha24, h1] at hhighT_b
            have : min (q * (2 * w)) N ≤ right := by rw [← hleft_eq]; omega
            omega
        have hdrop : N - σc.regN 22 < N - σ.regN 22 := by
          have : (q + 1) * (2 * w) = left + 2 * w := by dsimp [left]; ring
          simp only [σc, RealRAMState.writeRegN_regN_self, this, hq]
          change N - (left + 2 * w) < N - left
          omega
        have hstep_b : 1 + costB (.nlt (.reg 22) (.reg 20)) + (tb + (tm + 6)) +
            200 * (N - σc.regN 22) ≤ 200 * (N - σ.regN 22) := by
          have hc : costB (.nlt (.reg 22) (.reg 20)) = 3 := rfl
          have hdiff : (N - σ.regN 22) - (N - σc.regN 22) = right - left := by
            have : (q + 1) * (2 * w) = left + 2 * w := by dsimp [left]; ring
            simp only [σc, RealRAMState.writeRegN_regN_self, this, hq]
            change (N - left) - (N - (left + 2 * w)) = min (left + 2 * w) N - left
            omega
          have hpos : 1 ≤ right - left := by dsimp [right]; omega
          rw [ha22, ha24] at htm
          omega
        exact ⟨σc, tb + (tm + 6), .seq heb (.seq hem he_inc), hPass_c, hdrop, hstep_b⟩)
      σ₁ hInv₁
  -- Exit of block loop: `N ≤ σ₂.regN 22 = q * (2 * w)`, so `min (q * (2 * w)) N = N`!
  obtain ⟨q, hq, hso₂, hblpm₂, hpm₂, hregN₂, hregR₂, harrR₂, hhighR₂, hoth₂, hhighT₂⟩ := hInv₂
  have hN₂ : σ₂.regN 20 = N := hregN₂ 20 (by decide)
  have hgeN : N ≤ q * (2 * w) := by
    have : ¬ σ₂.regN 22 < N := by simpa [evalN, hN₂] using hc₁_f
    omega
  have hminN : min (q * (2 * w)) N = N := min_eq_right hgeN
  -- Copy `tmpBank[0..N-1]` back into `permBank[0..N-1]`.
  obtain ⟨σ₃, t₂, he₂, hcp, hregN₃, hregR₃, harrR₃, hhighR₃, hoth₃, hhighP₃, ht₂⟩ :=
    exec_copyBackStmt permBank tmpBank hne σ₂
  rw [hN₂] at hcp hhighP₃ ht₂
  refine ⟨σ₃, 2 + (t₁ + t₂), .seq he_init (.seq he₁ he₂), ?_, ?_, ?_, ?_,
    hregR₃.trans hregR₂, harrR₃.trans harrR₂, hhighR₃.trans hhighR₂, ?_, ?_, ?_, ?_⟩
  · intro r p1 p2 hp1 hp12 hp2
    have hp1N : p1 < N := (hp12.trans_lt hp2).trans_le (min_le_right _ _)
    have hp2N : p2 < N := hp2.trans_le (min_le_right _ _)
    rw [hcp p1 hp1N, hcp p2 hp2N]
    by_cases hrq : r < q
    · exact hso₂ r hrq p1 p2 hp1 hp12 hp2
    · have : N ≤ r * (2 * w) := hgeN.trans (Nat.mul_le_mul_right _ (by omega))
      have hmin1 : min (r * (2 * w)) N = N := min_eq_right this
      omega
  · intro r
    by_cases hrq : r < q
    · have hsl : arraySlice (σ₃.arrN permBank) (min (r * (2 * w)) N) (min ((r + 1) * (2 * w)) N) =
          arraySlice (σ₂.arrN tmpBank) (min (r * (2 * w)) N) (min ((r + 1) * (2 * w)) N) :=
        arraySlice_congr fun k _ hk ↦ hcp k (hk.trans_le (min_le_right _ _))
      rw [hsl]; exact hblpm₂ r hrq
    · have hge1 : N ≤ r * (2 * w) := hgeN.trans (Nat.mul_le_mul_right _ (by omega))
      have hge2 : N ≤ (r + 1) * (2 * w) := hge1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
      rw [min_eq_right hge1, min_eq_right hge2, arraySlice_empty _ (le_refl _),
        arraySlice_empty _ (le_refl _)]
  · have hslice : arraySlice (σ₃.arrN permBank) 0 N = arraySlice (σ₂.arrN tmpBank) 0 N :=
      arraySlice_congr fun k _ hk ↦ hcp k hk
    rw [hslice]
    rwa [hminN] at hpm₂
  · intro r hr
    have hne28 : r ≠ 28 := fun h ↦ by subst h; omega
    rw [hregN₃ r hne28]; exact hregN₂ r hr
  · intro id hp' ht'
    obtain ⟨h1, h2⟩ := hoth₃ id hp'
    rw [h1, h2]; exact hoth₂ id ht'
  · have : σ₂.highN permBank = σ₀.highN permBank := (hoth₂ permBank hne).2
    rwa [this] at hhighP₃
  · have : σ₃.highN tmpBank = σ₂.highN tmpBank := (hoth₃ tmpBank hne.symm).2
    rw [this]; rwa [hminN] at hhighT₂
  · have hc : costB (.nlt (.reg 22) (.reg 20)) = 3 := rfl
    have hΦ : N - σ₁.regN 22 = N := by simp [σ₁]
    omega

/-- **Exact `O(N log N)` Real-RAM Merge Sort (`mergeSortPermProg`)**: sorts `0..N-1` (`N = regN 20`)
by read-only real keys `arrR keyBank` into `arrN permBank` using `arrN tmpBank` as scratch space,
preserving `regN 0..20`, all `regR`, and all `arrR`. -/
theorem exec_mergeSortPermProg (keyBank permBank tmpBank : Fin 16) (hne : permBank ≠ tmpBank)
    (σ₀ : RealRAMState) :
    let N := σ₀.regN 20
    ∃ σ' t, Exec (mergeSortPermProg keyBank permBank tmpBank) σ₀ σ' t ∧
      (∃ π : Equiv.Perm (Fin N), ∀ i : Fin N, σ'.arrN permBank i.val = (π i).val) ∧
      (∀ i j : Fin N, i ≤ j →
        σ₀.arrR keyBank (σ'.arrN permBank i.val) ≤ σ₀.arrR keyBank (σ'.arrN permBank j.val)) ∧
      (∀ r : Fin 32, r.val ≤ 20 → σ'.regN r = σ₀.regN r) ∧
      σ'.regR = σ₀.regR ∧ σ'.arrR = σ₀.arrR ∧ σ'.highR = σ₀.highR ∧
      (∀ id : Fin 16, id ≠ permBank → id ≠ tmpBank →
        σ'.arrN id = σ₀.arrN id ∧ σ'.highN id = σ₀.highN id) ∧
      σ'.highN permBank ≤ max (σ₀.highN permBank) N ∧
      σ'.highN tmpBank ≤ max (σ₀.highN tmpBank) N ∧
      t ≤ 250 * N * (Nat.clog 2 N + 1) + 60 := by
  intro N
  let key := σ₀.arrR keyBank
  -- Step 1: initialize `permBank[k] := k` for `k < N`.
  obtain ⟨σ₁, t₁, he₁, hinit, hregN₁, hregR₁, harrR₁, hhighR₁, hoth₁, hhighP₁, ht₁⟩ :=
    exec_initPermStmt permBank σ₀
  -- Step 2: `regN 21 := 1`.
  let σ₂ := σ₁.writeRegN 21 1
  have he₂ : Exec (b := false) (.setN 21 (.const 1)) σ₁ σ₂ 2 := .setN _ _ _
  -- Outer doubling loop invariant: after `d` rounds, `regN 21 = 2 ^ d` and every `2 ^ d`-block is
  -- sorted, with `d ≤ Nat.clog 2 N`.
  let OuterInv : RealRAMState → Prop := fun σ ↦
    ∃ d : ℕ, d ≤ Nat.clog 2 N ∧ σ.regN 21 = 2 ^ d ∧
    (∀ q, SliceSorted key (σ.arrN permBank) (min (q * 2 ^ d) N) (min ((q + 1) * 2 ^ d) N)) ∧
    (arraySlice (σ.arrN permBank) 0 N).Perm (List.range N) ∧
    (∀ r : Fin 32, r.val ≤ 20 → σ.regN r = σ₀.regN r) ∧
    σ.regR = σ₀.regR ∧ σ.arrR = σ₀.arrR ∧ σ.highR = σ₀.highR ∧
    (∀ id : Fin 16, id ≠ permBank → id ≠ tmpBank →
      σ.arrN id = σ₀.arrN id ∧ σ.highN id = σ₀.highN id) ∧
    σ.highN permBank ≤ max (σ₀.highN permBank) N ∧
    σ.highN tmpBank ≤ max (σ₀.highN tmpBank) N
  have hInv₂ : OuterInv σ₂ := by
    refine ⟨0, Nat.zero_le _, by simp [σ₂], ?_, ?_, ?_, hregR₁, harrR₁, hhighR₁, ?_, ?_, ?_⟩
    · intro q p1 p2 hp1 hp12 hp2
      simp only [pow_zero, mul_one] at hp1 hp2
      have : p1 = p2 := by omega
      subst this; exact le_refl _
    · rw [show σ₂.arrN permBank = σ₁.arrN permBank from rfl, arraySlice_range_id hinit]
    · intro r hr
      have h21 : r ≠ 21 := fun h ↦ by subst h; omega
      have h28 : r ≠ 28 := fun h ↦ by subst h; omega
      simp only [σ₂, RealRAMState.writeRegN_regN_ne _ h21]
      exact hregN₁ r h28
    · intro id hp' _; exact hoth₁ id hp'
    · exact hhighP₁
    · rw [show σ₂.highN tmpBank = σ₁.highN tmpBank from rfl, (hoth₁ tmpBank hne.symm).2]
      exact le_max_left _ _
  -- Prove the outer `while` loop by induction on `k = Nat.clog 2 N - d`!
  have houter : ∀ (k : ℕ) (σ : RealRAMState), OuterInv σ →
      (∀ d, σ.regN 21 = 2 ^ d → Nat.clog 2 N - d ≤ k) →
      ∃ σ' t, Exec (.whileLoop (.nlt (.reg 21) (.reg 20))
        (.seq (mergePassStmt keyBank permBank tmpBank) (.setN 21 (.mul (.const 2) (.reg 21)))))
        σ σ' t ∧
        OuterInv σ' ∧ N ≤ σ'.regN 21 ∧
        t ≤ (220 * N + 50) * k + 4 := by
    intro k
    induction k with
    | zero =>
      intro σ hI hrem
      have hI_saved := hI
      obtain ⟨d, hd, hw, _, _, hregN, _⟩ := hI
      have hd_eq : d = Nat.clog 2 N := by have := hrem d hw; omega
      have hgeN : N ≤ 2 ^ d := by rw [hd_eq]; exact Nat.le_pow_clog (by decide) N
      have hcf : evalB (.nlt (.reg 21) (.reg 20)) σ = false := by
        simp [evalN, hw, hregN 20 (by decide), N, not_lt.mpr hgeN]
      exact ⟨σ, 4, .whileFalse hcf, hI_saved, by omega, by omega⟩
    | succ k ih =>
      intro σ hI hrem
      have hI_saved := hI
      obtain ⟨d, hd, hw, hbl, hpm, hregN, hregR, harrR, hhighR, hoth, hhighP, hhighT⟩ := hI
      have hN : σ.regN 20 = N := hregN 20 (by decide)
      by_cases hlt : 2 ^ d < N
      · have hct : evalB (.nlt (.reg 21) (.reg 20)) σ = true := by
          simp [evalN, hw, hN, hlt]
        have hd_lt : d < Nat.clog 2 N := by
          by_contra hge; push Not at hge
          have : N ≤ 2 ^ d := (Nat.le_pow_clog (by decide) N).trans
            (Nat.pow_le_pow_right (by decide) hge)
          omega
        obtain ⟨σa, tp, hep, hbl_a, _, hpm_a, hregN_a, hregR_a, harrR_a, hhighR_a, hoth_a,
          hhighP_a, hhighT_a, htp⟩ :=
          exec_mergePassStmt keyBank permBank tmpBank hne σ
            (by rw [hw]; exact Nat.one_le_two_pow)
            (by simpa [harrR, hN, hw, key] using hbl)
        let σb := σa.writeRegN 21 (2 ^ (d + 1))
        have he_dbl : Exec (b := false) (.setN 21 (.mul (.const 2) (.reg 21))) σa σb 4 := by
          have hv : evalN (.mul (.const 2) (.reg 21)) σa = 2 ^ (d + 1) := by
            rw [evalN, evalN, evalN, hregN_a 21 (by decide), hw, pow_succ']
          dsimp only [σb]; rw [← hv]; exact .setN _ _ _
        have hInv_b : OuterInv σb := by
          refine ⟨d + 1, by omega, by simp [σb], ?_, ?_, ?_,
            hregR_a.trans hregR, harrR_a.trans harrR, hhighR_a.trans hhighR, ?_, ?_, ?_⟩
          · intro q
            have : 2 * 2 ^ d = 2 ^ (d + 1) := by rw [pow_succ']
            simpa [σb, harrR, hN, hw, this, key] using hbl_a q
          · simp only [σb, RealRAMState.writeRegN_arrN]
            have hpm_a' : (arraySlice (σa.arrN permBank) 0 N).Perm
                (arraySlice (σ.arrN permBank) 0 N) := by simpa [hN] using hpm_a
            exact hpm_a'.trans hpm
          · intro r hr
            have h21 : r ≠ 21 := fun h ↦ by subst h; omega
            simp only [σb, RealRAMState.writeRegN_regN_ne _ h21]
            rw [hregN_a r (by omega)]; exact hregN r hr
          · intro id hp' ht'
            simp only [σb, RealRAMState.writeRegN_arrN, RealRAMState.writeRegN_highN]
            obtain ⟨h1, h2⟩ := hoth_a id hp' ht'
            rw [h1, h2]; exact hoth id hp' ht'
          · simp only [σb, RealRAMState.writeRegN_highN]; rw [hN] at hhighP_a; omega
          · simp only [σb, RealRAMState.writeRegN_highN]; rw [hN] at hhighT_a; omega
        obtain ⟨σ', tr, her, hInv', hge', htr⟩ := ih σb hInv_b (fun d' hd' ↦ by
          have h2 : 2 ^ d' = 2 ^ (d + 1) := by simpa [σb] using hd'.symm
          have heq : d' = d + 1 := Nat.pow_right_injective (by decide : 1 < 2) h2
          have := hrem d hw; omega)
        have hcost : 1 + costB (.nlt (.reg 21) (.reg 20)) = 4 := rfl
        refine ⟨σ', _, .whileTrue hct (.seq hep he_dbl) her, hInv', hge', ?_⟩
        rw [hN] at htp
        have hmul : (220 * N + 50) * (k + 1) = (220 * N + 50) * k + (220 * N + 50) := by ring
        omega
      · have hcf : evalB (.nlt (.reg 21) (.reg 20)) σ = false := by
          simp [evalN, hw, hN, hlt]
        exact ⟨σ, 4, .whileFalse hcf, hI_saved, by omega, by omega⟩
  obtain ⟨σ₃, t₃, he₃, hInv₃, hgeN, ht₃⟩ :=
    houter (Nat.clog 2 N) σ₂ hInv₂ (fun _ _ ↦ Nat.sub_le _ _)
  obtain ⟨d, _, hw₃, hbl₃, hpm₃, hregN₃, hregR₃, harrR₃, hhighR₃, hoth₃, hhighP₃, hhighT₃⟩ := hInv₃
  have hge_pow : N ≤ 2 ^ d := by omega
  refine ⟨σ₃, t₁ + (2 + t₃), .seq he₁ (.seq he₂ he₃), perm_of_arraySlice_perm_range hpm₃, ?_,
    hregN₃, hregR₃, harrR₃, hhighR₃, hoth₃, hhighP₃, hhighT₃, ?_⟩
  · intro i j hij
    have h0 := hbl₃ 0
    simp only [Nat.zero_mul, Nat.zero_add, one_mul, min_eq_left (Nat.zero_le N),
      min_eq_right hge_pow] at h0
    exact h0 i.val j.val (Nat.zero_le _) hij j.isLt
  · have hmul : (220 * N + 50) * Nat.clog 2 N ≤ 220 * N * Nat.clog 2 N + 50 * Nat.clog 2 N := by
      ring_nf; exact le_refl _
    have hlog_le : Nat.clog 2 N ≤ N := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
    have hexpand : 250 * N * (Nat.clog 2 N + 1) = 250 * N * Nat.clog 2 N + 250 * N := by ring
    nlinarith

end Papers.arxiv_2206_02396
