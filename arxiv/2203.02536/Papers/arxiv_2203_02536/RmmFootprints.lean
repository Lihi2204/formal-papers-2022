module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley Smith, Aidan Goldfarb, Chen Ding,
   "Beyond Time Complexity: Data Movement Complexity Analysis for Matrix Multiplication",
   arXiv:2203.02536, https://arxiv.org/abs/2203.02536. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02536.RmmDefs
public import Papers.arxiv_2203_02536.TraceReuse
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# RMM Call Footprints, `rmmAddLoop` Splits, and Lemma 1 (Symmetry)

This module proves the exact address footprints of `rmmCall k path ar ac br bc` (Definition 2
realized on the trace), exact row-major splits of `rmmAddLoop`, and Lemma 1 (symmetry of the four
child-addition groups) from Wesley Smith, Aidan Goldfarb, and Chen Ding,
*Beyond Time Complexity: Data Movement Complexity Analysis for Matrix Multiplication*
(`arXiv:2203.02536`, `main.tex` lines 323–347).

## Main definitions

* `rmmShift`: injective address relabeling relating `rmmCall k path ar ac br bc` to `rmmTrace k`.
* `rmmBlockA`, `rmmBlockB`, `rmmOutSetOff`, `rmmOutSet`, `rmmTempSet`: exact address footprints.
* `addLoopPre`, `addLoopSuf`: exact prefix/suffix splits of `rmmAddLoop` around iteration `(i, j)`.

## Main results

* `rmmTempSet_card` and `rmmCall_toFinset_card`: Definition 2 (`def:tempcount`) realized on the
  exact RMM trace (`(rmmTempSet k path).card = tempCount (2^k)` and total call footprint
  `rmmDataSize (2^k)`).
* `rmm_add_symmetry`: Lemma 1 (`lemma:sym`, `main.tex:341-346`).
-/

public section

namespace Papers.arxiv_2203_02536

/-! ### Part 1: RMM Relabeling Invariance and Exact Call Footprints -/

section RmmFootprints

/-- Injective address shift mapping root `rmmTrace k` onto `rmmCall k path ar ac br bc`. -/
@[expose] def rmmShift (path : List (Fin 8)) (ar ac br bc : ℕ) : RmmAddr → RmmAddr
  | RmmAddr.A i j => RmmAddr.A (ar + i) (ac + j)
  | RmmAddr.B i j => RmmAddr.B (br + i) (bc + j)
  | RmmAddr.T p i j => RmmAddr.T (path ++ p) i j

@[simp] theorem rmmShift_A (path : List (Fin 8)) (ar ac br bc i j : ℕ) :
    rmmShift path ar ac br bc (RmmAddr.A i j) = RmmAddr.A (ar + i) (ac + j) := rfl

@[simp] theorem rmmShift_B (path : List (Fin 8)) (ar ac br bc i j : ℕ) :
    rmmShift path ar ac br bc (RmmAddr.B i j) = RmmAddr.B (br + i) (bc + j) := rfl

@[simp] theorem rmmShift_T (path : List (Fin 8)) (ar ac br bc : ℕ) (p : List (Fin 8)) (i j : ℕ) :
    rmmShift path ar ac br bc (RmmAddr.T p i j) = RmmAddr.T (path ++ p) i j := rfl

theorem rmmShift_injective (path : List (Fin 8)) (ar ac br bc : ℕ) :
    Function.Injective (rmmShift path ar ac br bc) := by
  intro x y h
  cases x <;> cases y <;> simp only [rmmShift, reduceCtorEq, RmmAddr.A.injEq, RmmAddr.B.injEq,
    RmmAddr.T.injEq, Nat.add_left_cancel_iff, List.append_cancel_left_eq] at h ⊢ <;> exact h

theorem rmmAddLoop_map_rmmShift (path p1 p2 pC : List (Fin 8)) (ar ac br bc cr cc h : ℕ) :
    (rmmAddLoop p1 p2 pC cr cc h).map (rmmShift path ar ac br bc) =
      rmmAddLoop (path ++ p1) (path ++ p2) (path ++ pC) cr cc h := by
  have hid := rmmAddLoop_map id (path ++ p1) (path ++ p2) (path ++ pC) cr cc h
  rw [List.map_id] at hid
  rw [rmmAddLoop_map, hid]
  simp [rmmShift]

theorem rmmCall_eq_map_rmmTrace (k : ℕ) (path : List (Fin 8)) (ar ac br bc : ℕ) :
    rmmCall k path ar ac br bc = (rmmTrace k).map (rmmShift path ar ac br bc) := by
  induction k generalizing path ar ac br bc with
  | zero =>
    rw [rmmCall_zero, rmmTrace_zero]
    simp [rmmShift]
  | succ k ih =>
    have hcomp : ∀ (q : List (Fin 8)) (da1 da2 db1 db2 : ℕ),
        (rmmTrace k).map (rmmShift (path ++ q) (ar + da1) (ac + da2)
          (br + db1) (bc + db2)) =
        ((rmmTrace k).map (rmmShift q da1 da2 db1 db2)).map
          (rmmShift path ar ac br bc) := by
      intro q da1 da2 db1 db2
      rw [List.map_map]
      apply List.map_congr_left
      intro x _
      cases x <;> simp [rmmShift, Nat.add_assoc, List.append_assoc]
    rw [rmmCall_succ, rmmTrace_succ]
    simp only [List.map_append]
    rw [ih (path ++ [0]), ih (path ++ [1]), ih (path ++ [2]), ih (path ++ [3]),
      ih (path ++ [4]), ih (path ++ [5]), ih (path ++ [6]), ih (path ++ [7]),
      ih [0], ih [1], ih [2], ih [3], ih [4], ih [5], ih [6], ih [7]]
    simp only [rmmAddLoop_map_rmmShift, List.append_nil]
    have h0 := hcomp [0] 0 0 0 0
    have h1 := hcomp [1] 0 (2 ^ k) (2 ^ k) 0
    have h2 := hcomp [2] 0 0 0 (2 ^ k)
    have h3 := hcomp [3] 0 (2 ^ k) (2 ^ k) (2 ^ k)
    have h4 := hcomp [4] (2 ^ k) 0 0 0
    have h5 := hcomp [5] (2 ^ k) (2 ^ k) (2 ^ k) 0
    have h6 := hcomp [6] (2 ^ k) 0 0 (2 ^ k)
    have h7 := hcomp [7] (2 ^ k) (2 ^ k) (2 ^ k) (2 ^ k)
    simp only [Nat.add_zero] at h0 h1 h2 h3 h4 h5 h6 h7
    rw [h0, h1, h2, h3, h4, h5, h6, h7]

theorem rmmCall_reuseDistMultiset_eq (k : ℕ) (path : List (Fin 8)) (ar ac br bc : ℕ) :
    reuseDistMultiset (rmmCall k path ar ac br bc) = reuseDistMultiset (rmmTrace k) := by
  rw [rmmCall_eq_map_rmmTrace, reuseDistMultiset_map_injective (rmmShift_injective ..)]

/-- Finset of input-`A` addresses in the `n × n` block starting at `(ar, ac)`. -/
@[expose] def rmmBlockA (ar ac n : ℕ) : Finset RmmAddr :=
  (Finset.range n ×ˢ Finset.range n).image fun p ↦ RmmAddr.A (ar + p.1) (ac + p.2)

/-- Finset of input-`B` addresses in the `n × n` block starting at `(br, bc)`. -/
@[expose] def rmmBlockB (br bc n : ℕ) : Finset RmmAddr :=
  (Finset.range n ×ˢ Finset.range n).image fun p ↦ RmmAddr.B (br + p.1) (bc + p.2)

/-- Finset of output temporary addresses `T path (cr + i) (cc + j)` for `i, j < n`. -/
@[expose] def rmmOutSetOff (path : List (Fin 8)) (cr cc n : ℕ) : Finset RmmAddr :=
  (Finset.range n ×ˢ Finset.range n).image fun p ↦ RmmAddr.T path (cr + p.1) (cc + p.2)

/-- Finset of output temporary addresses `T path i j` for `i, j < n`. -/
@[expose] def rmmOutSet (path : List (Fin 8)) (n : ℕ) : Finset RmmAddr :=
  rmmOutSetOff path 0 0 n

/-- Complete finset of temporary addresses allocated inside an `L(2^k)` call at `path`. -/
@[expose] def rmmTempSet : ℕ → List (Fin 8) → Finset RmmAddr
  | 0, path => rmmOutSet path 1
  | k + 1, path =>
    rmmOutSet path (2 ^ (k + 1)) ∪
      Finset.univ.biUnion fun c : Fin 8 ↦ rmmTempSet k (path ++ [c])

theorem mem_rmmBlockA {ar ac n : ℕ} {x : RmmAddr} :
    x ∈ rmmBlockA ar ac n ↔ ∃ i < n, ∃ j < n, x = RmmAddr.A (ar + i) (ac + j) := by
  simp only [rmmBlockA, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩; exact ⟨i, hi, j, hj, rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩; exact ⟨i, j, ⟨hi, hj⟩, rfl⟩

theorem mem_rmmBlockB {br bc n : ℕ} {x : RmmAddr} :
    x ∈ rmmBlockB br bc n ↔ ∃ i < n, ∃ j < n, x = RmmAddr.B (br + i) (bc + j) := by
  simp only [rmmBlockB, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩; exact ⟨i, hi, j, hj, rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩; exact ⟨i, j, ⟨hi, hj⟩, rfl⟩

theorem mem_rmmOutSetOff {path : List (Fin 8)} {cr cc n : ℕ} {x : RmmAddr} :
    x ∈ rmmOutSetOff path cr cc n ↔ ∃ i < n, ∃ j < n, x = RmmAddr.T path (cr + i) (cc + j) := by
  simp only [rmmOutSetOff, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩; exact ⟨i, hi, j, hj, rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩; exact ⟨i, j, ⟨hi, hj⟩, rfl⟩

theorem mem_rmmOutSet {path : List (Fin 8)} {n : ℕ} {x : RmmAddr} :
    x ∈ rmmOutSet path n ↔ ∃ i < n, ∃ j < n, x = RmmAddr.T path i j := by
  simp [rmmOutSet, mem_rmmOutSetOff]

theorem rmmBlockA_one (ar ac : ℕ) : rmmBlockA ar ac 1 = {RmmAddr.A ar ac} := by
  ext x; simp [mem_rmmBlockA]

theorem rmmBlockB_one (br bc : ℕ) : rmmBlockB br bc 1 = {RmmAddr.B br bc} := by
  ext x; simp [mem_rmmBlockB]

theorem rmmOutSet_one (path : List (Fin 8)) : rmmOutSet path 1 = {RmmAddr.T path 0 0} := by
  ext x; simp [mem_rmmOutSet]

theorem rmmBlockA_val (ar ac n : ℕ) :
    (rmmBlockA ar ac n).val =
      (Finset.range n ×ˢ Finset.range n).val.map fun p ↦ RmmAddr.A (ar + p.1) (ac + p.2) := by
  unfold rmmBlockA
  exact Finset.image_val_of_injOn fun ⟨r₁, c₁⟩ _ ⟨r₂, c₂⟩ _ hEq ↦ by
    simp only [RmmAddr.A.injEq, Nat.add_left_cancel_iff] at hEq
    exact Prod.ext hEq.1 hEq.2

theorem rmmBlockB_val (br bc n : ℕ) :
    (rmmBlockB br bc n).val =
      (Finset.range n ×ˢ Finset.range n).val.map fun p ↦ RmmAddr.B (br + p.1) (bc + p.2) := by
  unfold rmmBlockB
  exact Finset.image_val_of_injOn fun ⟨r₁, c₁⟩ _ ⟨r₂, c₂⟩ _ hEq ↦ by
    simp only [RmmAddr.B.injEq, Nat.add_left_cancel_iff] at hEq
    exact Prod.ext hEq.1 hEq.2

theorem rmmOutSet_val (path : List (Fin 8)) (n : ℕ) :
    (rmmOutSet path n).val =
      (Finset.range n ×ˢ Finset.range n).val.map fun p ↦ RmmAddr.T path p.1 p.2 := by
  unfold rmmOutSet rmmOutSetOff
  simpa only [Nat.zero_add] using Finset.image_val_of_injOn
    (f := fun p : ℕ × ℕ ↦ RmmAddr.T path (0 + p.1) (0 + p.2))
    (s := Finset.range n ×ˢ Finset.range n) fun ⟨r₁, c₁⟩ _ ⟨r₂, c₂⟩ _ hEq ↦ by
      simp only [RmmAddr.T.injEq, Nat.zero_add] at hEq
      exact Prod.ext hEq.2.1 hEq.2.2

theorem rmmBlockA_card (ar ac n : ℕ) : (rmmBlockA ar ac n).card = n ^ 2 := by
  unfold rmmBlockA
  rw [Finset.card_image_of_injective]
  · simp [sq]
  · intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    simp only [RmmAddr.A.injEq, Nat.add_left_cancel_iff] at h
    exact Prod.ext h.1 h.2

theorem rmmBlockB_card (br bc n : ℕ) : (rmmBlockB br bc n).card = n ^ 2 := by
  unfold rmmBlockB
  rw [Finset.card_image_of_injective]
  · simp [sq]
  · intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    simp only [RmmAddr.B.injEq, Nat.add_left_cancel_iff] at h
    exact Prod.ext h.1 h.2

theorem rmmOutSetOff_card (path : List (Fin 8)) (cr cc n : ℕ) :
    (rmmOutSetOff path cr cc n).card = n ^ 2 := by
  unfold rmmOutSetOff
  rw [Finset.card_image_of_injective]
  · simp [sq]
  · intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    simp only [RmmAddr.T.injEq, Nat.add_left_cancel_iff] at h
    exact Prod.ext h.2.1 h.2.2

theorem rmmOutSet_card (path : List (Fin 8)) (n : ℕ) : (rmmOutSet path n).card = n ^ 2 :=
  rmmOutSetOff_card path 0 0 n

theorem rmmBlockA_quadrants (ar ac h : ℕ) :
    rmmBlockA ar ac (2 * h) =
      rmmBlockA ar ac h ∪ rmmBlockA ar (ac + h) h ∪
      rmmBlockA (ar + h) ac h ∪ rmmBlockA (ar + h) (ac + h) h := by
  ext x
  simp only [Finset.mem_union, mem_rmmBlockA]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    by_cases hi' : i < h <;> by_cases hj' : j < h
    · left; left; left; exact ⟨i, hi', j, hj', rfl⟩
    · left; left; right; exact ⟨i, hi', j - h, by omega, by congr 1; omega⟩
    · left; right; exact ⟨i - h, by omega, j, hj', by congr 1; omega⟩
    · right; exact ⟨i - h, by omega, j - h, by omega, by congr 1 <;> omega⟩
  · rintro (((⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩) |
      ⟨i, hi, j, hj, rfl⟩) | ⟨i, hi, j, hj, rfl⟩)
    · exact ⟨i, by omega, j, by omega, rfl⟩
    · exact ⟨i, by omega, h + j, by omega, by congr 1; omega⟩
    · exact ⟨h + i, by omega, j, by omega, by congr 1; omega⟩
    · exact ⟨h + i, by omega, h + j, by omega, by congr 1 <;> omega⟩

theorem rmmBlockB_quadrants (br bc h : ℕ) :
    rmmBlockB br bc (2 * h) =
      rmmBlockB br bc h ∪ rmmBlockB br (bc + h) h ∪
      rmmBlockB (br + h) bc h ∪ rmmBlockB (br + h) (bc + h) h := by
  ext x
  simp only [Finset.mem_union, mem_rmmBlockB]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    by_cases hi' : i < h <;> by_cases hj' : j < h
    · left; left; left; exact ⟨i, hi', j, hj', rfl⟩
    · left; left; right; exact ⟨i, hi', j - h, by omega, by congr 1; omega⟩
    · left; right; exact ⟨i - h, by omega, j, hj', by congr 1; omega⟩
    · right; exact ⟨i - h, by omega, j - h, by omega, by congr 1 <;> omega⟩
  · rintro (((⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩) |
      ⟨i, hi, j, hj, rfl⟩) | ⟨i, hi, j, hj, rfl⟩)
    · exact ⟨i, by omega, j, by omega, rfl⟩
    · exact ⟨i, by omega, h + j, by omega, by congr 1; omega⟩
    · exact ⟨h + i, by omega, j, by omega, by congr 1; omega⟩
    · exact ⟨h + i, by omega, h + j, by omega, by congr 1 <;> omega⟩

theorem rmmOutSet_quadrants (path : List (Fin 8)) (h : ℕ) :
    rmmOutSet path (2 * h) =
      rmmOutSetOff path 0 0 h ∪ rmmOutSetOff path 0 h h ∪
      rmmOutSetOff path h 0 h ∪ rmmOutSetOff path h h h := by
  ext x
  simp only [Finset.mem_union, mem_rmmOutSet, mem_rmmOutSetOff]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    by_cases hi' : i < h <;> by_cases hj' : j < h
    · left; left; left; exact ⟨i, hi', j, hj', by simp⟩
    · left; left; right; exact ⟨i, hi', j - h, by omega, by congr 1 <;> omega⟩
    · left; right; exact ⟨i - h, by omega, j, hj', by congr 1 <;> omega⟩
    · right; exact ⟨i - h, by omega, j - h, by omega, by congr 1 <;> omega⟩
  · rintro (((⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩) |
      ⟨i, hi, j, hj, rfl⟩) | ⟨i, hi, j, hj, rfl⟩)
    · exact ⟨i, by omega, j, by omega, by simp⟩
    · exact ⟨i, by omega, h + j, by omega, by simp⟩
    · exact ⟨h + i, by omega, j, by omega, by simp⟩
    · exact ⟨h + i, by omega, h + j, by omega, by simp⟩

theorem mem_rmmTempSet_prefix {k : ℕ} {path : List (Fin 8)} {x : RmmAddr}
    (hx : x ∈ rmmTempSet k path) :
    ∃ q i j, x = RmmAddr.T (path ++ q) i j := by
  induction k generalizing path with
  | zero =>
    rcases mem_rmmOutSet.mp hx with ⟨i, _, j, _, rfl⟩
    exact ⟨[], i, j, by simp⟩
  | succ k ih =>
    simp only [rmmTempSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
    rcases hx with hout | ⟨c, hc⟩
    · rcases mem_rmmOutSet.mp hout with ⟨i, _, j, _, rfl⟩
      exact ⟨[], i, j, by simp⟩
    · rcases ih hc with ⟨q, i, j, rfl⟩
      exact ⟨c :: q, i, j, by simp [List.append_assoc]⟩

theorem mem_rmmTempSet_child_ne_root {k : ℕ} {path : List (Fin 8)} {c : Fin 8} {x : RmmAddr}
    (hx : x ∈ rmmTempSet k (path ++ [c])) :
    ∃ q i j, x = RmmAddr.T (path ++ c :: q) i j := by
  rcases mem_rmmTempSet_prefix hx with ⟨q, i, j, rfl⟩
  exact ⟨q, i, j, by simp [List.append_assoc]⟩

theorem rmmOutSet_subset_rmmTempSet (k : ℕ) (path : List (Fin 8)) :
    rmmOutSet path (2 ^ k) ⊆ rmmTempSet k path := by
  cases k with
  | zero => simp [rmmTempSet]
  | succ m => intro x hx; simp [rmmTempSet, hx]

theorem rmmTempSet_disjoint_siblings {k₁ k₂ : ℕ} {path : List (Fin 8)} {c₁ c₂ : Fin 8}
    (hne : c₁ ≠ c₂) :
    Disjoint (rmmTempSet k₁ (path ++ [c₁])) (rmmTempSet k₂ (path ++ [c₂])) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases mem_rmmTempSet_child_ne_root hx₁ with ⟨_, _, _, rfl⟩
  rcases mem_rmmTempSet_child_ne_root hx₂ with ⟨_, _, _, hEq⟩
  simp only [RmmAddr.T.injEq, List.append_cancel_left_eq, List.cons.injEq] at hEq
  exact hne hEq.1.1

theorem rmmOutSet_disjoint_child_tempSet {k : ℕ} {path : List (Fin 8)} {n : ℕ} {c : Fin 8} :
    Disjoint (rmmOutSet path n) (rmmTempSet k (path ++ [c])) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases mem_rmmOutSet.mp hx₁ with ⟨_, _, _, _, rfl⟩
  rcases mem_rmmTempSet_child_ne_root hx₂ with ⟨_, _, _, hEq⟩
  simp only [RmmAddr.T.injEq] at hEq
  have hlen := congrArg List.length hEq.1
  simp at hlen

/-- **Definition 2 realized on the exact trace (`def:tempcount`, `main.tex:323-329`)**:
an `L(2^k)` RMM call allocates exactly `tempCount (2^k) = (2^k)^2 * (2 * 2^k - 1)` distinct
temporary scalar elements. -/
theorem rmmTempSet_card (k : ℕ) (path : List (Fin 8)) :
    (rmmTempSet k path).card = tempCount (2 ^ k) := by
  induction k generalizing path with
  | zero =>
    simp [rmmTempSet, rmmOutSet_card, tempCount_one]
  | succ k ih =>
    unfold rmmTempSet
    have hdisj_root : Disjoint (rmmOutSet path (2 ^ (k + 1)))
        (Finset.univ.biUnion fun c : Fin 8 ↦ rmmTempSet k (path ++ [c])) := by
      rw [Finset.disjoint_biUnion_right]
      intro c _
      exact rmmOutSet_disjoint_child_tempSet
    have hdisj_ch : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 8)) : Set (Fin 8))
        fun c ↦ rmmTempSet k (path ++ [c]) := by
      intro c₁ _ c₂ _ hne
      exact rmmTempSet_disjoint_siblings hne
    rw [Finset.card_union_of_disjoint hdisj_root, Finset.card_biUnion hdisj_ch, rmmOutSet_card]
    simp only [ih, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [h2, tempCount_two_mul Nat.one_le_two_pow]
    ring

theorem rmmAddLoop_toFinset (p1 p2 pC : List (Fin 8)) (cr cc h : ℕ) :
    (rmmAddLoop p1 p2 pC cr cc h).toFinset =
      rmmOutSet p1 h ∪ rmmOutSet p2 h ∪ rmmOutSetOff pC cr cc h := by
  ext x
  simp only [List.mem_toFinset, mem_rmmAddLoop, Finset.mem_union, mem_rmmOutSet, mem_rmmOutSetOff]
  constructor
  · rintro ⟨i, hi, j, hj, rfl | rfl | rfl⟩
    · left; left; exact ⟨i, hi, j, hj, rfl⟩
    · left; right; exact ⟨i, hi, j, hj, rfl⟩
    · right; exact ⟨i, hi, j, hj, rfl⟩
  · rintro ((⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩) | ⟨i, hi, j, hj, rfl⟩)
    · exact ⟨i, hi, j, hj, Or.inl rfl⟩
    · exact ⟨i, hi, j, hj, Or.inr (Or.inl rfl)⟩
    · exact ⟨i, hi, j, hj, Or.inr (Or.inr rfl)⟩

/-- Exact address footprint of an `L(2^k)` RMM call (`rmmBlockA ∪ rmmBlockB ∪ rmmTempSet`). -/
theorem rmmCall_toFinset_eq (k : ℕ) (path : List (Fin 8)) (ar ac br bc : ℕ) :
    (rmmCall k path ar ac br bc).toFinset =
      rmmBlockA ar ac (2 ^ k) ∪ rmmBlockB br bc (2 ^ k) ∪ rmmTempSet k path := by
  induction k generalizing path ar ac br bc with
  | zero =>
    rw [rmmCall_zero]
    ext x
    simp [rmmTempSet, mem_rmmBlockA, mem_rmmBlockB, mem_rmmOutSet]
  | succ k ih =>
    have hQ : ∀ (c₁ c₂ : Fin 8) (ar1 ac1 br1 bc1 ar2 ac2 br2 bc2 cr cc : ℕ),
        (rmmCall k (path ++ [c₁]) ar1 ac1 br1 bc1 ++
          rmmCall k (path ++ [c₂]) ar2 ac2 br2 bc2 ++
          rmmAddLoop (path ++ [c₁]) (path ++ [c₂]) path cr cc (2 ^ k)).toFinset =
        (rmmBlockA ar1 ac1 (2 ^ k) ∪ rmmBlockA ar2 ac2 (2 ^ k)) ∪
        (rmmBlockB br1 bc1 (2 ^ k) ∪ rmmBlockB br2 bc2 (2 ^ k)) ∪
        (rmmTempSet k (path ++ [c₁]) ∪ rmmTempSet k (path ++ [c₂])) ∪
        rmmOutSetOff path cr cc (2 ^ k) := by
      intro c₁ c₂ ar1 ac1 br1 bc1 ar2 ac2 br2 bc2 cr cc
      simp only [List.toFinset_append, ih, rmmAddLoop_toFinset]
      have hsub1 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k (path ++ [c₁]))
      have hsub2 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k (path ++ [c₂]))
      calc _ = (rmmBlockA ar1 ac1 (2 ^ k) ∪ rmmBlockA ar2 ac2 (2 ^ k)) ∪
            (rmmBlockB br1 bc1 (2 ^ k) ∪ rmmBlockB br2 bc2 (2 ^ k)) ∪
            ((rmmTempSet k (path ++ [c₁]) ∪ rmmOutSet (path ++ [c₁]) (2 ^ k)) ∪
              (rmmTempSet k (path ++ [c₂]) ∪ rmmOutSet (path ++ [c₂]) (2 ^ k))) ∪
            rmmOutSetOff path cr cc (2 ^ k) := by ac_rfl
        _ = _ := by rw [hsub1, hsub2]
    have hsplit : rmmCall (k + 1) path ar ac br bc =
        (rmmCall k (path ++ [0]) ar ac br bc ++ rmmCall k (path ++ [1]) ar (ac + 2 ^ k)
          (br + 2 ^ k) bc ++ rmmAddLoop (path ++ [0]) (path ++ [1]) path 0 0 (2 ^ k)) ++
        (rmmCall k (path ++ [2]) ar ac br (bc + 2 ^ k) ++ rmmCall k (path ++ [3]) ar (ac + 2 ^ k)
          (br + 2 ^ k) (bc + 2 ^ k) ++
          rmmAddLoop (path ++ [2]) (path ++ [3]) path 0 (2 ^ k) (2 ^ k)) ++
        (rmmCall k (path ++ [4]) (ar + 2 ^ k) ac br bc ++
          rmmCall k (path ++ [5]) (ar + 2 ^ k) (ac + 2 ^ k) (br + 2 ^ k) bc ++
          rmmAddLoop (path ++ [4]) (path ++ [5]) path (2 ^ k) 0 (2 ^ k)) ++
        (rmmCall k (path ++ [6]) (ar + 2 ^ k) ac br (bc + 2 ^ k) ++
          rmmCall k (path ++ [7]) (ar + 2 ^ k) (ac + 2 ^ k) (br + 2 ^ k) (bc + 2 ^ k) ++
          rmmAddLoop (path ++ [6]) (path ++ [7]) path (2 ^ k) (2 ^ k) (2 ^ k)) := by
      rw [rmmCall_succ]
      simp only [List.append_assoc]
    rw [hsplit, List.toFinset_append, List.toFinset_append, List.toFinset_append,
      hQ 0 1, hQ 2 3, hQ 4 5, hQ 6 7]
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hA : ((rmmBlockA ar ac (2 ^ k) ∪ rmmBlockA ar (ac + 2 ^ k) (2 ^ k)) ∪
        (rmmBlockA ar ac (2 ^ k) ∪ rmmBlockA ar (ac + 2 ^ k) (2 ^ k)) ∪
        (rmmBlockA (ar + 2 ^ k) ac (2 ^ k) ∪ rmmBlockA (ar + 2 ^ k) (ac + 2 ^ k) (2 ^ k)) ∪
        (rmmBlockA (ar + 2 ^ k) ac (2 ^ k) ∪ rmmBlockA (ar + 2 ^ k) (ac + 2 ^ k) (2 ^ k))) =
        rmmBlockA ar ac (2 ^ (k + 1)) := by
      have hidem : ∀ X Y : Finset RmmAddr, X ∪ X ∪ Y ∪ Y = X ∪ Y := fun X Y ↦ by
        calc X ∪ X ∪ Y ∪ Y = (X ∪ X) ∪ (Y ∪ Y) := by ac_rfl
          _ = X ∪ Y := by rw [Finset.union_idempotent, Finset.union_idempotent]
      rw [hidem, h2, rmmBlockA_quadrants]
      ac_rfl
    have hB : ((rmmBlockB br bc (2 ^ k) ∪ rmmBlockB (br + 2 ^ k) bc (2 ^ k)) ∪
        (rmmBlockB br (bc + 2 ^ k) (2 ^ k) ∪ rmmBlockB (br + 2 ^ k) (bc + 2 ^ k) (2 ^ k)) ∪
        (rmmBlockB br bc (2 ^ k) ∪ rmmBlockB (br + 2 ^ k) bc (2 ^ k)) ∪
        (rmmBlockB br (bc + 2 ^ k) (2 ^ k) ∪ rmmBlockB (br + 2 ^ k) (bc + 2 ^ k) (2 ^ k))) =
        rmmBlockB br bc (2 ^ (k + 1)) := by
      rw [h2, rmmBlockB_quadrants]
      have hidem : ∀ X Y : Finset RmmAddr, X ∪ Y ∪ X ∪ Y = X ∪ Y := fun X Y ↦ by
        calc X ∪ Y ∪ X ∪ Y = (X ∪ X) ∪ (Y ∪ Y) := by ac_rfl
          _ = X ∪ Y := by rw [Finset.union_idempotent, Finset.union_idempotent]
      rw [hidem]; ac_rfl
    have hO : rmmOutSetOff path 0 0 (2 ^ k) ∪ rmmOutSetOff path 0 (2 ^ k) (2 ^ k) ∪
        rmmOutSetOff path (2 ^ k) 0 (2 ^ k) ∪ rmmOutSetOff path (2 ^ k) (2 ^ k) (2 ^ k) =
        rmmOutSet path (2 ^ (k + 1)) := by
      rw [h2, rmmOutSet_quadrants]
    have hT : (rmmTempSet k (path ++ [0]) ∪ rmmTempSet k (path ++ [1])) ∪
        (rmmTempSet k (path ++ [2]) ∪ rmmTempSet k (path ++ [3])) ∪
        (rmmTempSet k (path ++ [4]) ∪ rmmTempSet k (path ++ [5])) ∪
        (rmmTempSet k (path ++ [6]) ∪ rmmTempSet k (path ++ [7])) =
        Finset.univ.biUnion fun c : Fin 8 ↦ rmmTempSet k (path ++ [c]) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ((((h | h) | (h | h)) | (h | h)) | (h | h))
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
        · exact ⟨2, h⟩
        · exact ⟨3, h⟩
        · exact ⟨4, h⟩
        · exact ⟨5, h⟩
        · exact ⟨6, h⟩
        · exact ⟨7, h⟩
      · rintro ⟨c, hc⟩
        fin_cases c
        · exact Or.inl (Or.inl (Or.inl (Or.inl hc)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
        · exact Or.inl (Or.inl (Or.inr (Or.inl hc)))
        · exact Or.inl (Or.inl (Or.inr (Or.inr hc)))
        · exact Or.inl (Or.inr (Or.inl hc))
        · exact Or.inl (Or.inr (Or.inr hc))
        · exact Or.inr (Or.inl hc)
        · exact Or.inr (Or.inr hc)
    calc _ = ((rmmBlockA ar ac (2 ^ k) ∪ rmmBlockA ar (ac + 2 ^ k) (2 ^ k)) ∪
          (rmmBlockA ar ac (2 ^ k) ∪ rmmBlockA ar (ac + 2 ^ k) (2 ^ k)) ∪
          (rmmBlockA (ar + 2 ^ k) ac (2 ^ k) ∪ rmmBlockA (ar + 2 ^ k) (ac + 2 ^ k) (2 ^ k)) ∪
          (rmmBlockA (ar + 2 ^ k) ac (2 ^ k) ∪ rmmBlockA (ar + 2 ^ k) (ac + 2 ^ k) (2 ^ k))) ∪
        ((rmmBlockB br bc (2 ^ k) ∪ rmmBlockB (br + 2 ^ k) bc (2 ^ k)) ∪
          (rmmBlockB br (bc + 2 ^ k) (2 ^ k) ∪ rmmBlockB (br + 2 ^ k) (bc + 2 ^ k) (2 ^ k)) ∪
          (rmmBlockB br bc (2 ^ k) ∪ rmmBlockB (br + 2 ^ k) bc (2 ^ k)) ∪
          (rmmBlockB br (bc + 2 ^ k) (2 ^ k) ∪ rmmBlockB (br + 2 ^ k) (bc + 2 ^ k) (2 ^ k))) ∪
        ((rmmTempSet k (path ++ [0]) ∪ rmmTempSet k (path ++ [1])) ∪
          (rmmTempSet k (path ++ [2]) ∪ rmmTempSet k (path ++ [3])) ∪
          (rmmTempSet k (path ++ [4]) ∪ rmmTempSet k (path ++ [5])) ∪
          (rmmTempSet k (path ++ [6]) ∪ rmmTempSet k (path ++ [7]))) ∪
        (rmmOutSetOff path 0 0 (2 ^ k) ∪ rmmOutSetOff path 0 (2 ^ k) (2 ^ k) ∪
          rmmOutSetOff path (2 ^ k) 0 (2 ^ k) ∪ rmmOutSetOff path (2 ^ k) (2 ^ k) (2 ^ k)) := by
          ac_rfl
      _ = rmmBlockA ar ac (2 ^ (k + 1)) ∪ rmmBlockB br bc (2 ^ (k + 1)) ∪
          rmmTempSet (k + 1) path := by
        rw [hA, hB, hO, hT]
        change _ = rmmBlockA ar ac (2 ^ (k + 1)) ∪ rmmBlockB br bc (2 ^ (k + 1)) ∪
          (rmmOutSet path (2 ^ (k + 1)) ∪ Finset.univ.biUnion fun c : Fin 8 ↦
            rmmTempSet k (path ++ [c]))
        ac_rfl

theorem rmmBlockA_disjoint_B {ar ac br bc n m : ℕ} :
    Disjoint (rmmBlockA ar ac n) (rmmBlockB br bc m) := by
  rw [Finset.disjoint_left]
  intro x hA hB
  rcases mem_rmmBlockA.mp hA with ⟨_, _, _, _, rfl⟩
  rcases mem_rmmBlockB.mp hB with ⟨_, _, _, _, h⟩
  exact RmmAddr.noConfusion h

theorem rmmBlockA_disjoint_tempSet {ar ac n k : ℕ} {path : List (Fin 8)} :
    Disjoint (rmmBlockA ar ac n) (rmmTempSet k path) := by
  rw [Finset.disjoint_left]
  intro x hA hT
  rcases mem_rmmBlockA.mp hA with ⟨_, _, _, _, rfl⟩
  rcases mem_rmmTempSet_prefix hT with ⟨_, _, _, h⟩
  exact RmmAddr.noConfusion h

theorem rmmBlockB_disjoint_tempSet {br bc n k : ℕ} {path : List (Fin 8)} :
    Disjoint (rmmBlockB br bc n) (rmmTempSet k path) := by
  rw [Finset.disjoint_left]
  intro x hB hT
  rcases mem_rmmBlockB.mp hB with ⟨_, _, _, _, rfl⟩
  rcases mem_rmmTempSet_prefix hT with ⟨_, _, _, h⟩
  exact RmmAddr.noConfusion h

/-- Total number of distinct data items touched in an `L(2^k)` RMM call equals
`D_{2^k} = T_{2^k} + 2 * (2^k)^2`. -/
theorem rmmCall_toFinset_card (k : ℕ) (path : List (Fin 8)) (ar ac br bc : ℕ) :
    (rmmCall k path ar ac br bc).toFinset.card = rmmDataSize (2 ^ k) := by
  rw [rmmCall_toFinset_eq]
  have h1 : Disjoint (rmmBlockA ar ac (2 ^ k) ∪ rmmBlockB br bc (2 ^ k)) (rmmTempSet k path) :=
    Finset.disjoint_union_left.mpr ⟨rmmBlockA_disjoint_tempSet, rmmBlockB_disjoint_tempSet⟩
  rw [Finset.card_union_of_disjoint h1, Finset.card_union_of_disjoint rmmBlockA_disjoint_B,
    rmmBlockA_card, rmmBlockB_card, rmmTempSet_card,
    rmmDataSize_eq Nat.one_le_two_pow, tempCount_eq_sub Nat.one_le_two_pow]
  have hle : (2 ^ k) ^ 2 ≤ 2 * (2 ^ k) ^ 3 := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    nlinarith
  zify [hle]
  ring

end RmmFootprints

/-! ### Part 2: `rmmAddLoop` Decomposition and Lemma 1 (Symmetry) -/

section RmmAddAndSymmetry

theorem rmmAddLoop_nodup {p1 p2 pC : List (Fin 8)} (h12 : p1 ≠ p2) (h1C : p1 ≠ pC)
    (h2C : p2 ≠ pC) (cr cc h : ℕ) :
    (rmmAddLoop p1 p2 pC cr cc h).Nodup :=
  rmmAddLoop_nodup_of_ne h12 h1C h2C cr cc h

/-- Row-major prefix of `rmmAddLoop` strictly before iteration `(i, j)`. -/
def addLoopPre (p1 p2 pC : List (Fin 8)) (cr cc h i j : ℕ) : List RmmAddr :=
  (List.range i).flatMap (fun r ↦ (List.range h).flatMap fun c ↦
    [RmmAddr.T p1 r c, RmmAddr.T p2 r c, RmmAddr.T pC (cr + r) (cc + c)]) ++
  (List.range j).flatMap fun c ↦
    [RmmAddr.T p1 i c, RmmAddr.T p2 i c, RmmAddr.T pC (cr + i) (cc + c)]

/-- Row-major suffix of `rmmAddLoop` strictly after iteration `(i, j)`. -/
def addLoopSuf (p1 p2 pC : List (Fin 8)) (cr cc h i j : ℕ) : List RmmAddr :=
  (List.range (h - j - 1)).flatMap (fun d ↦
    [RmmAddr.T p1 i (j + 1 + d), RmmAddr.T p2 i (j + 1 + d),
     RmmAddr.T pC (cr + i) (cc + (j + 1 + d))]) ++
  (List.range (h - i - 1)).flatMap fun d ↦
    (List.range h).flatMap fun c ↦
      [RmmAddr.T p1 (i + 1 + d) c, RmmAddr.T p2 (i + 1 + d) c,
       RmmAddr.T pC (cr + (i + 1 + d)) (cc + c)]

theorem rmmAddLoop_split (p1 p2 pC : List (Fin 8)) (cr cc : ℕ) {h i j : ℕ}
    (hi : i < h) (hj : j < h) :
    rmmAddLoop p1 p2 pC cr cc h =
      addLoopPre p1 p2 pC cr cc h i j ++
      [RmmAddr.T p1 i j, RmmAddr.T p2 i j, RmmAddr.T pC (cr + i) (cc + j)] ++
      addLoopSuf p1 p2 pC cr cc h i j :=
  rmmAddLoop_split_at p1 p2 pC cr cc hi hj

theorem mem_addLoopPre {p1 p2 pC : List (Fin 8)} {cr cc h i j : ℕ} {x : RmmAddr} :
    x ∈ addLoopPre p1 p2 pC cr cc h i j ↔
      ∃ r c, ((r < i ∧ c < h) ∨ (r = i ∧ c < j)) ∧
        (x = RmmAddr.T p1 r c ∨ x = RmmAddr.T p2 r c ∨ x = RmmAddr.T pC (cr + r) (cc + c)) := by
  simp only [addLoopPre, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro (⟨r, hr, c, hc, hx⟩ | ⟨c, hc, hx⟩)
    · exact ⟨r, c, Or.inl ⟨hr, hc⟩, hx⟩
    · exact ⟨i, c, Or.inr ⟨rfl, hc⟩, hx⟩
  · rintro ⟨r, c, ⟨hr, hc⟩ | ⟨rfl, hc⟩, hx⟩
    · exact Or.inl ⟨r, hr, c, hc, hx⟩
    · exact Or.inr ⟨c, hc, hx⟩

theorem mem_addLoopSuf {p1 p2 pC : List (Fin 8)} {cr cc h i j : ℕ} {x : RmmAddr}
    (hi : i < h) (hj : j < h) :
    x ∈ addLoopSuf p1 p2 pC cr cc h i j ↔
      ∃ r c, ((r = i ∧ j < c ∧ c < h) ∨ (i < r ∧ r < h ∧ c < h)) ∧
        (x = RmmAddr.T p1 r c ∨ x = RmmAddr.T p2 r c ∨ x = RmmAddr.T pC (cr + r) (cc + c)) := by
  simp only [addLoopSuf, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro (⟨d, hd, hx⟩ | ⟨d, hd, c, hc, hx⟩)
    · exact ⟨i, j + 1 + d, Or.inl ⟨rfl, by omega, by omega⟩, hx⟩
    · exact ⟨i + 1 + d, c, Or.inr ⟨by omega, by omega, hc⟩, hx⟩
  · rintro ⟨r, c, ⟨rfl, hjc, hch⟩ | ⟨hir, hrh, hch⟩, hx⟩
    · refine Or.inl ⟨c - j - 1, by omega, ?_⟩
      have hceq : j + 1 + (c - j - 1) = c := by omega
      simpa [hceq] using hx
    · refine Or.inr ⟨r - i - 1, by omega, c, hch, ?_⟩
      have hreq : i + 1 + (r - i - 1) = r := by omega
      simpa [hreq] using hx

theorem prefixBeforeFirst_addLoop_T1 {p1 p2 pC : List (Fin 8)}
    (h12 : p1 ≠ p2) (h1C : p1 ≠ pC) {cr cc h i j : ℕ} (hi : i < h) (hj : j < h) :
    prefixBeforeFirst (rmmAddLoop p1 p2 pC cr cc h) (RmmAddr.T p1 i j) =
      addLoopPre p1 p2 pC cr cc h i j := by
  rw [rmmAddLoop_split p1 p2 pC cr cc hi hj]
  have h1 : addLoopPre p1 p2 pC cr cc h i j ++
      [RmmAddr.T p1 i j, RmmAddr.T p2 i j, RmmAddr.T pC (cr + i) (cc + j)] ++
      addLoopSuf p1 p2 pC cr cc h i j =
      addLoopPre p1 p2 pC cr cc h i j ++
      RmmAddr.T p1 i j :: ([RmmAddr.T p2 i j, RmmAddr.T pC (cr + i) (cc + j)] ++
        addLoopSuf p1 p2 pC cr cc h i j) := by simp [List.append_assoc]
  rw [h1]
  apply prefixBeforeFirst_eq_of_split
  rw [mem_addLoopPre]
  rintro ⟨r, c, hord, heq | heq | heq⟩
  · simp only [RmmAddr.T.injEq] at heq; omega
  · simp only [RmmAddr.T.injEq] at heq; exact h12 heq.1
  · simp only [RmmAddr.T.injEq] at heq; exact h1C heq.1

theorem prefixBeforeFirst_addLoop_T2 {p1 p2 pC : List (Fin 8)}
    (h12 : p1 ≠ p2) (h2C : p2 ≠ pC) {cr cc h i j : ℕ} (hi : i < h) (hj : j < h) :
    prefixBeforeFirst (rmmAddLoop p1 p2 pC cr cc h) (RmmAddr.T p2 i j) =
      addLoopPre p1 p2 pC cr cc h i j ++ [RmmAddr.T p1 i j] := by
  rw [rmmAddLoop_split p1 p2 pC cr cc hi hj]
  have h1 : addLoopPre p1 p2 pC cr cc h i j ++
      [RmmAddr.T p1 i j, RmmAddr.T p2 i j, RmmAddr.T pC (cr + i) (cc + j)] ++
      addLoopSuf p1 p2 pC cr cc h i j =
      (addLoopPre p1 p2 pC cr cc h i j ++ [RmmAddr.T p1 i j]) ++
      RmmAddr.T p2 i j :: ([RmmAddr.T pC (cr + i) (cc + j)] ++
        addLoopSuf p1 p2 pC cr cc h i j) := by simp [List.append_assoc]
  rw [h1]
  apply prefixBeforeFirst_eq_of_split
  simp only [List.mem_append, List.mem_singleton, mem_addLoopPre, not_or]
  refine ⟨?_, fun h' ↦ h12 (RmmAddr.T.injEq .. |>.mp h' |>.1.symm)⟩
  rintro ⟨r, c, hord, heq | heq | heq⟩
  · simp only [RmmAddr.T.injEq] at heq; exact h12 heq.1.symm
  · simp only [RmmAddr.T.injEq] at heq; omega
  · simp only [RmmAddr.T.injEq] at heq; exact h2C heq.1

theorem suffixFromLast_addLoop_TC {p1 p2 pC : List (Fin 8)}
    (h1C : p1 ≠ pC) (h2C : p2 ≠ pC) {cr cc h i j : ℕ} (hi : i < h) (hj : j < h) :
    suffixFromLast (rmmAddLoop p1 p2 pC cr cc h) (RmmAddr.T pC (cr + i) (cc + j)) =
      addLoopSuf p1 p2 pC cr cc h i j := by
  rw [rmmAddLoop_split p1 p2 pC cr cc hi hj]
  have h1 : addLoopPre p1 p2 pC cr cc h i j ++
      [RmmAddr.T p1 i j, RmmAddr.T p2 i j, RmmAddr.T pC (cr + i) (cc + j)] ++
      addLoopSuf p1 p2 pC cr cc h i j =
      (addLoopPre p1 p2 pC cr cc h i j ++ [RmmAddr.T p1 i j, RmmAddr.T p2 i j]) ++
      RmmAddr.T pC (cr + i) (cc + j) :: addLoopSuf p1 p2 pC cr cc h i j := by
    simp [List.append_assoc]
  rw [h1]
  apply suffixFromLast_eq_of_split
  rw [mem_addLoopSuf hi hj]
  rintro ⟨r, c, hord, heq | heq | heq⟩
  · simp only [RmmAddr.T.injEq] at heq; exact h1C heq.1.symm
  · simp only [RmmAddr.T.injEq] at heq; exact h2C heq.1.symm
  · simp only [RmmAddr.T.injEq, Nat.add_left_cancel_iff] at heq; omega

/-- **Lemma 1 (`lemma:sym`, `main.tex:341-346`)**: all four child-addition groups
`(C_{2r} ++ C_{2r+1}, Add_{2r,2r+1})` incur the exact same temporary reuse-distance multiset,
equal to that of the canonical top-left group `(C0 ++ C1, Add01)`. -/
theorem rmm_add_symmetry (k : ℕ) (path : List (Fin 8)) {c₁ c₂ : Fin 8} (hc : c₁ ≠ c₂)
    (ar ac br bc cr cc : ℕ) :
    crossReuseMultiset
        (rmmCall k (path ++ [c₁]) ar ac br bc ++
          rmmCall k (path ++ [c₂]) ar (ac + 2 ^ k) (br + 2 ^ k) bc)
        (rmmAddLoop (path ++ [c₁]) (path ++ [c₂]) path cr cc (2 ^ k)) =
      crossReuseMultiset
        (rmmCall k [0] 0 0 0 0 ++ rmmCall k [1] 0 (2 ^ k) (2 ^ k) 0)
        (rmmAddLoop [0] [1] [] 0 0 (2 ^ k)) := by
  let swap : Fin 8 ≃ Fin 8 :=
    (Equiv.swap (0 : Fin 8) c₁).trans
      (Equiv.swap ((Equiv.swap (0 : Fin 8) c₁) 1) c₂)
  have hswap0 : swap 0 = c₁ := by
    dsimp only [swap, Equiv.trans_apply]
    rw [Equiv.swap_apply_left]
    have hne1 : (Equiv.swap (0 : Fin 8) c₁) 1 ≠ c₁ := by
      intro hEq
      have h10 : (1 : Fin 8) = 0 := (Equiv.swap (0 : Fin 8) c₁).injective (by simp [hEq])
      exact absurd h10 (by decide)
    exact Equiv.swap_apply_of_ne_of_ne hne1.symm hc
  have hswap1 : swap 1 = c₂ := by
    dsimp only [swap, Equiv.trans_apply]
    exact Equiv.swap_apply_left _ _
  let g : RmmAddr → RmmAddr := fun
    | RmmAddr.A i j => RmmAddr.A (ar + i) (ac + j)
    | RmmAddr.B i j => RmmAddr.B (br + i) (bc + j)
    | RmmAddr.T [] i j => RmmAddr.T path (cr + i) (cc + j)
    | RmmAddr.T (d :: q) i j => RmmAddr.T (path ++ swap d :: q) i j
  have hg_inj : Function.Injective g := by
    intro x y hxy
    cases x with
    | A ix jx =>
      cases y with
      | A iy jy =>
        simp only [g, RmmAddr.A.injEq, Nat.add_left_cancel_iff] at hxy; rw [hxy.1, hxy.2]
      | B _ _ => simp [g] at hxy
      | T py _ _ => cases py <;> simp [g] at hxy
    | B ix jx =>
      cases y with
      | A _ _ => simp [g] at hxy
      | B iy jy =>
        simp only [g, RmmAddr.B.injEq, Nat.add_left_cancel_iff] at hxy; rw [hxy.1, hxy.2]
      | T py _ _ => cases py <;> simp [g] at hxy
    | T px ix jx =>
      cases px with
      | nil =>
        cases y with
        | A _ _ => simp [g] at hxy
        | B _ _ => simp [g] at hxy
        | T py iy jy =>
          cases py with
          | nil =>
            simp only [g, RmmAddr.T.injEq, Nat.add_left_cancel_iff] at hxy
            rw [hxy.2.1, hxy.2.2]
          | cons d q =>
            simp only [g, RmmAddr.T.injEq] at hxy
            have hlen := congrArg List.length hxy.1; simp at hlen
      | cons dx qx =>
        cases y with
        | A _ _ => simp [g] at hxy
        | B _ _ => simp [g] at hxy
        | T py iy jy =>
          cases py with
          | nil =>
            simp only [g, RmmAddr.T.injEq] at hxy
            have hlen := congrArg List.length hxy.1; simp at hlen
          | cons dy qy =>
            simp only [g, RmmAddr.T.injEq, List.append_cancel_left_eq, List.cons.injEq] at hxy
            rw [swap.injective hxy.1.1, hxy.1.2, hxy.2.1, hxy.2.2]
  have hC1 : rmmCall k (path ++ [c₁]) ar ac br bc = (rmmCall k [0] 0 0 0 0).map g := by
    rw [rmmCall_eq_map_rmmTrace k (path ++ [c₁]), rmmCall_eq_map_rmmTrace k [0], List.map_map]
    apply List.map_congr_left
    intro x _
    cases x <;> simp [rmmShift, g, hswap0, List.append_assoc]
  have hC2 : rmmCall k (path ++ [c₂]) ar (ac + 2 ^ k) (br + 2 ^ k) bc =
      (rmmCall k [1] 0 (2 ^ k) (2 ^ k) 0).map g := by
    rw [rmmCall_eq_map_rmmTrace k (path ++ [c₂]), rmmCall_eq_map_rmmTrace k [1], List.map_map]
    apply List.map_congr_left
    intro x _
    cases x <;> simp [rmmShift, g, hswap1, List.append_assoc, Nat.add_assoc]
  have hAdd : rmmAddLoop (path ++ [c₁]) (path ++ [c₂]) path cr cc (2 ^ k) =
      (rmmAddLoop [0] [1] [] 0 0 (2 ^ k)).map g := by
    have hid := rmmAddLoop_map id (path ++ [c₁]) (path ++ [c₂]) path cr cc (2 ^ k)
    rw [List.map_id] at hid
    rw [rmmAddLoop_map, hid]
    simp [g, hswap0, hswap1]
  rw [hC1, hC2, hAdd, ← List.map_append, crossReuseMultiset_map_injective hg_inj]

end RmmAddAndSymmetry

end Papers.arxiv_2203_02536
