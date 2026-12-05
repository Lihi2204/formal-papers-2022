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

public import Papers.arxiv_2203_02536.TraceReuse
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strassen's Algorithm Definitions, Lemma 9, and Trace Footprint Infrastructure

This module defines the explicit memory access trace of `2^k × 2^k` Strassen's algorithm without
temporary reuse (`strassenTrace k`) and proves **Lemma 9** of `arXiv:2203.02536`
(`main.tex` lines 790–815), together with shared trace-composition
DMD bounds and Theorem 6's symbolic constants.

## Main definitions

* `strassenTempCount`: exact count `TS_{2^k} = (17/3)*(7^k - 4^k)` of distinct temporary entries.
* `StrassenAddr`, `strassenCall`, `strassenTrace`: explicit 7-product recursive Strassen trace.
* `paperStrassenConst`, `strassenM16LowerConst`: leading constants for Theorem 6's symbolic sum
  and post-call `M₁..M₆` lower bound.

## Main results

* `three_mul_strassenTempCount`, `strassen_tempCount_sum_eq`, `strassenTrace_temp_card`: **Lemma 9**
  both symbolically and on the explicit trace `strassenTrace k`.
* `paperStrassenConst_lt_6_51`, `strassenM16LowerConst_gt_6_51`: exact numerical verification of
  Theorem 6's `6.51` constant and the `> 7.19` lower bound from `M₁..M₆`.
* `traceDmd_append_inter_le`, `list_dmd_le_length_mul_sqrt`: universal DMD composition upper
  bounds reused across `StrassenDmd` and `StrassenReuse`.
-/

public section

namespace Papers.arxiv_2203_02536

section StrassenDefs

/-- Exact number of unique temporary entries allocated by a `2^k × 2^k` Strassen execution without
temporary reuse: `TS(0) = 0`, `TS(k + 1) = 7 * TS(k) + 17 * (2^k)^2`. -/
@[expose] def strassenTempCount : ℕ → ℕ
  | 0 => 0
  | k + 1 => 7 * strassenTempCount k + 17 * (2 ^ k) ^ 2

/-- Closed form for `strassenTempCount k`: `3 * strassenTempCount k = 17 * (7^k - 4^k)`. -/
theorem three_mul_strassenTempCount (k : ℕ) :
    3 * strassenTempCount k = 17 * (7 ^ k - 4 ^ k) := by
  induction k with
  | zero => simp [strassenTempCount]
  | succ k ih =>
    unfold strassenTempCount
    have h4le7 : 4 ^ k ≤ 7 ^ k := Nat.pow_le_pow_left (by omega) k
    have h4le7' : 4 ^ (k + 1) ≤ 7 ^ (k + 1) := Nat.pow_le_pow_left (by omega) (k + 1)
    have h4eq : (2 ^ k) ^ 2 = 4 ^ k := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]; congr 1; ring
    rw [Nat.mul_add, show 3 * (7 * strassenTempCount k) = 7 * (3 * strassenTempCount k) by ring,
      ih, h4eq]
    zify [h4le7, h4le7']
    push_cast [pow_succ]; ring

/-- Real-valued closed form for `strassenTempCount k`. -/
theorem strassenTempCount_cast_real (k : ℕ) :
    (strassenTempCount k : ℝ) = (17 / 3 : ℝ) * ((7 : ℝ) ^ k - (4 : ℝ) ^ k) := by
  have h := three_mul_strassenTempCount k
  have h4le7 : 4 ^ k ≤ 7 ^ k := Nat.pow_le_pow_left (by omega) k
  have hR : (3 : ℝ) * (strassenTempCount k : ℝ) = 17 * ((7 : ℝ) ^ k - (4 : ℝ) ^ k) := by
    have hZ : (3 : ℤ) * (strassenTempCount k : ℤ) = 17 * ((7 : ℤ) ^ k - (4 : ℤ) ^ k) := by
      zify [h4le7] at h; exact_mod_cast h
    exact_mod_cast hZ
  linarith

/-- **Lemma 9 (`main.tex:799-804`)**: exact closed form for the level-by-level sum of unique
temporaries in `2^k × 2^k` Strassen's algorithm:
`∑_{i=1}^k (17/4) * (2^i)^2 * 7^(k - i) = (17/3) * (7^k - 4^k)`. -/
theorem strassen_tempCount_sum_eq (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, (17 / 4 : ℝ) * ((2 ^ i : ℕ) : ℝ) ^ 2 * (7 : ℝ) ^ (k - i) =
      (17 / 3 : ℝ) * ((7 : ℝ) ^ k - (4 : ℝ) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hlow :
        ∑ i ∈ Finset.Icc 1 k, (17 / 4 : ℝ) * ((2 ^ i : ℕ) : ℝ) ^ 2 * (7 : ℝ) ^ (k + 1 - i) =
        7 * ∑ i ∈ Finset.Icc 1 k, (17 / 4 : ℝ) * ((2 ^ i : ℕ) : ℝ) ^ 2 * (7 : ℝ) ^ (k - i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
      have hsub : k + 1 - i = (k - i) + 1 := by omega
      rw [hsub, pow_succ]; ring
    rw [hlow, ih, Nat.sub_self, pow_zero, mul_one]
    have h2 : ((2 ^ (k + 1) : ℕ) : ℝ) ^ 2 = 4 * (4 : ℝ) ^ k := by
      push_cast
      rw [pow_succ (2 : ℝ) k, mul_pow, show ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      ring
    rw [h2, pow_succ (7 : ℝ), pow_succ (4 : ℝ)]; ring

/-- Memory address type for naive Strassen's algorithm without temporary reuse: inputs `A`, `B`,
root output `Out`, and 17 per-node temporary matrices `Temp path tag r c` (`tag 0..6` store the
7 recursive products `M₁..M₇`; `tag 7..16` store the 10 pre-addition matrices `S₁..S₁₀`). -/
inductive StrassenAddr where
  | A (r c : ℕ) : StrassenAddr
  | B (r c : ℕ) : StrassenAddr
  | Out (r c : ℕ) : StrassenAddr
  | Temp (path : List (Fin 7)) (tag : Fin 17) (r c : ℕ) : StrassenAddr
  deriving DecidableEq

/-- Predicate selecting internal Strassen temporary addresses (`Temp`). -/
@[expose] def isStrassenTemp : StrassenAddr → Bool
  | StrassenAddr.Temp _ _ _ _ => true
  | _ => false

/-- Row-major 2-operand matrix addition/subtraction loop writing into `out`. -/
@[expose] def strassenAdd2 (f₁ f₂ out : ℕ → ℕ → StrassenAddr) (h : ℕ) : List StrassenAddr :=
  (List.range h).flatMap fun i ↦
    (List.range h).flatMap fun j ↦ [f₁ i j, f₂ i j, out i j]

/-- Row-major 4-operand matrix addition/subtraction loop writing into `out`. -/
@[expose] def strassenAdd4 (f₁ f₂ f₃ f₄ out : ℕ → ℕ → StrassenAddr) (h : ℕ) :
    List StrassenAddr :=
  (List.range h).flatMap fun i ↦
    (List.range h).flatMap fun j ↦ [f₁ i j, f₂ i j, f₃ i j, f₄ i j, out i j]

/-- Recursive memory access trace of `2^k × 2^k` Strassen's algorithm without temporary reuse
(`main.tex:791-798`), allocating 17 fresh `(2^(k-1)) × (2^(k-1))` temporary matrices per call. -/
@[expose] def strassenCall : ℕ → List (Fin 7) →
    (ℕ → ℕ → StrassenAddr) → (ℕ → ℕ → StrassenAddr) → (ℕ → ℕ → StrassenAddr) →
    List StrassenAddr
  | 0, _, inA, inB, out => [inA 0 0, inB 0 0, out 0 0]
  | k + 1, path, inA, inB, out =>
    let h := 2 ^ k
    let A11 := fun i j ↦ inA i j
    let A12 := fun i j ↦ inA i (j + h)
    let A21 := fun i j ↦ inA (i + h) j
    let A22 := fun i j ↦ inA (i + h) (j + h)
    let B11 := fun i j ↦ inB i j
    let B12 := fun i j ↦ inB i (j + h)
    let B21 := fun i j ↦ inB (i + h) j
    let B22 := fun i j ↦ inB (i + h) (j + h)
    let C11 := fun i j ↦ out i j
    let C12 := fun i j ↦ out i (j + h)
    let C21 := fun i j ↦ out (i + h) j
    let C22 := fun i j ↦ out (i + h) (j + h)
    let M (q : Fin 7) := fun i j ↦ StrassenAddr.Temp path ⟨q.1, by omega⟩ i j
    let S (t : Fin 10) := fun i j ↦ StrassenAddr.Temp path ⟨7 + t.1, by omega⟩ i j
    strassenAdd2 A11 A22 (S 0) h ++ strassenAdd2 B11 B22 (S 1) h ++
      strassenCall k (path ++ [0]) (S 0) (S 1) (M 0) ++
    strassenAdd2 A21 A22 (S 2) h ++
      strassenCall k (path ++ [1]) (S 2) B11 (M 1) ++
    strassenAdd2 B12 B22 (S 3) h ++
      strassenCall k (path ++ [2]) A11 (S 3) (M 2) ++
    strassenAdd2 B21 B11 (S 4) h ++
      strassenCall k (path ++ [3]) A22 (S 4) (M 3) ++
    strassenAdd2 A11 A12 (S 5) h ++
      strassenCall k (path ++ [4]) (S 5) B22 (M 4) ++
    strassenAdd2 A21 A11 (S 6) h ++ strassenAdd2 B11 B12 (S 7) h ++
      strassenCall k (path ++ [5]) (S 6) (S 7) (M 5) ++
    strassenAdd2 A12 A22 (S 8) h ++ strassenAdd2 B21 B22 (S 9) h ++
      strassenCall k (path ++ [6]) (S 8) (S 9) (M 6) ++
    strassenAdd4 (M 0) (M 3) (M 4) (M 6) C11 h ++
    strassenAdd2 (M 2) (M 4) C12 h ++
    strassenAdd2 (M 1) (M 3) C21 h ++
    strassenAdd4 (M 0) (M 1) (M 2) (M 5) C22 h

/-- Top-level `2^k × 2^k` Strassen access trace without temporary reuse. -/
@[expose] def strassenTrace (k : ℕ) : List StrassenAddr :=
  strassenCall k [] StrassenAddr.A StrassenAddr.B StrassenAddr.Out

/-- Finset of all addresses produced by an `n × n` matrix accessor `f`. -/
@[expose] def strassenMatSet {α : Type} [DecidableEq α] (f : ℕ → ℕ → α) (n : ℕ) : Finset α :=
  (Finset.range n ×ˢ Finset.range n).image fun p ↦ f p.1 p.2

theorem mem_strassenMatSet {α : Type} [DecidableEq α] {f : ℕ → ℕ → α} {n : ℕ} {x : α} :
    x ∈ strassenMatSet f n ↔ ∃ i < n, ∃ j < n, f i j = x := by
  simp only [strassenMatSet, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩; exact ⟨i, hi, j, hj, rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩; exact ⟨i, j, ⟨hi, hj⟩, rfl⟩

theorem card_strassenMatSet_of_injective {α : Type} [DecidableEq α] {f : ℕ → ℕ → α} (n : ℕ)
    (hinj : ∀ i₁ j₁ i₂ j₂, f i₁ j₁ = f i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂) :
    (strassenMatSet f n).card = n ^ 2 := by
  unfold strassenMatSet
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_product, Finset.card_range, sq]
  · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hEq
    rcases hinj a₁ b₁ a₂ b₂ hEq with ⟨rfl, rfl⟩; rfl

theorem strassenAdd2_length (f₁ f₂ out : ℕ → ℕ → StrassenAddr) (h : ℕ) :
    (strassenAdd2 f₁ f₂ out h).length = 3 * h ^ 2 := by
  unfold strassenAdd2
  simp [List.length_flatMap, List.map_const', List.sum_replicate, sq]; ring

theorem strassenAdd4_length (f₁ f₂ f₃ f₄ out : ℕ → ℕ → StrassenAddr) (h : ℕ) :
    (strassenAdd4 f₁ f₂ f₃ f₄ out h).length = 5 * h ^ 2 := by
  unfold strassenAdd4
  simp [List.length_flatMap, List.map_const', List.sum_replicate, sq]; ring

/-- Finset of all internal temporary addresses allocated inside a `2^k × 2^k` Strassen call at
`path`. -/
def strassenTempSet : ℕ → List (Fin 7) → Finset StrassenAddr
  | 0, _ => ∅
  | k + 1, path =>
    ((Finset.univ : Finset (Fin 17)).biUnion fun tag ↦
      strassenMatSet (fun i j ↦ StrassenAddr.Temp path tag i j) (2 ^ k)) ∪
    ((Finset.univ : Finset (Fin 7)).biUnion fun q ↦ strassenTempSet k (path ++ [q]))

theorem mem_strassenTempSet_prefix {k : ℕ} {path : List (Fin 7)} {x : StrassenAddr}
    (hx : x ∈ strassenTempSet k path) :
    ∃ (w : List (Fin 7)) (tag : Fin 17) (r c : ℕ),
      x = StrassenAddr.Temp (path ++ w) tag r c := by
  induction k generalizing path with
  | zero => simp [strassenTempSet] at hx
  | succ k ih =>
    simp only [strassenTempSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      strassenMatSet, Finset.mem_image] at hx
    rcases hx with ⟨tag, p, _, rfl⟩ | ⟨q, hq⟩
    · exact ⟨[], tag, p.1, p.2, by simp⟩
    · rcases ih hq with ⟨w, tag, r, c, rfl⟩
      exact ⟨q :: w, tag, r, c, by simp [List.append_assoc]⟩

theorem strassenTempSet_disjoint_siblings {k : ℕ} {path : List (Fin 7)}
    {q₁ q₂ : Fin 7} (hne : q₁ ≠ q₂) :
    Disjoint (strassenTempSet k (path ++ [q₁])) (strassenTempSet k (path ++ [q₂])) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rcases mem_strassenTempSet_prefix hx1 with ⟨w₁, _, _, _, rfl⟩
  rcases mem_strassenTempSet_prefix hx2 with ⟨w₂, _, _, _, hEq⟩
  simp only [StrassenAddr.Temp.injEq, List.append_assoc, List.append_cancel_left_eq,
    List.cons_append, List.cons.injEq] at hEq
  exact hne hEq.1.1

theorem strassenTempSet_card (k : ℕ) (path : List (Fin 7)) :
    (strassenTempSet k path).card = strassenTempCount k := by
  induction k generalizing path with
  | zero => simp [strassenTempSet, strassenTempCount]
  | succ k ih =>
    unfold strassenTempSet strassenTempCount
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin 17)).biUnion fun tag ↦
          strassenMatSet (fun i j ↦ StrassenAddr.Temp path tag i j) (2 ^ k))
        ((Finset.univ : Finset (Fin 7)).biUnion fun q ↦ strassenTempSet k (path ++ [q])) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, strassenMatSet,
        Finset.mem_image] at hx1
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx2
      rcases hx1 with ⟨_, _, _, rfl⟩
      rcases hx2 with ⟨q, hq⟩
      rcases mem_strassenTempSet_prefix hq with ⟨w, _, _, _, hEq⟩
      simp only [StrassenAddr.Temp.injEq] at hEq
      have := congrArg List.length hEq.1; simp at this
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_biUnion, Finset.card_biUnion]
    · have h1 : ∑ tag : Fin 17,
          (strassenMatSet (fun i j ↦ StrassenAddr.Temp path tag i j) (2 ^ k)).card =
          17 * (2 ^ k) ^ 2 := by
        have htag : ∀ tag : Fin 17,
            (strassenMatSet (fun i j ↦ StrassenAddr.Temp path tag i j) (2 ^ k)).card =
              (2 ^ k) ^ 2 := by
          intro tag; unfold strassenMatSet
          rw [Finset.card_image_of_injective]
          · simp [sq]
          · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hEq
            simp only [StrassenAddr.Temp.injEq] at hEq
            exact Prod.ext hEq.2.2.1 hEq.2.2.2
        simp [htag]
      have h2 : ∑ q : Fin 7, (strassenTempSet k (path ++ [q])).card = 7 * strassenTempCount k := by
        simp [ih]
      rw [h1, h2]; ring
    · intro q₁ _ q₂ _ hne; exact strassenTempSet_disjoint_siblings hne
    · intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [strassenMatSet, Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, hEq⟩
      simp only [StrassenAddr.Temp.injEq] at hEq; exact hne hEq.2.1.symm

theorem strassenMatSet_quadrants {α : Type} [DecidableEq α] (f : ℕ → ℕ → α) (h : ℕ) :
    strassenMatSet (fun i j ↦ f i j) h ∪ strassenMatSet (fun i j ↦ f i (j + h)) h ∪
    strassenMatSet (fun i j ↦ f (i + h) j) h ∪ strassenMatSet (fun i j ↦ f (i + h) (j + h)) h =
      strassenMatSet f (2 * h) := by
  ext x
  simp only [Finset.mem_union, strassenMatSet, Finset.mem_image, Finset.mem_product,
    Finset.mem_range]
  constructor
  · rintro (((⟨⟨r, c⟩, ⟨hr, hc⟩, rfl⟩ | ⟨⟨r, c⟩, ⟨hr, hc⟩, rfl⟩) |
        ⟨⟨r, c⟩, ⟨hr, hc⟩, rfl⟩) | ⟨⟨r, c⟩, ⟨hr, hc⟩, rfl⟩)
    · exact ⟨(r, c), ⟨by omega, by omega⟩, rfl⟩
    · exact ⟨(r, c + h), ⟨by omega, by omega⟩, rfl⟩
    · exact ⟨(r + h, c), ⟨by omega, by omega⟩, rfl⟩
    · exact ⟨(r + h, c + h), ⟨by omega, by omega⟩, rfl⟩
  · rintro ⟨⟨r, c⟩, ⟨hr, hc⟩, rfl⟩
    by_cases h1 : r < h <;> by_cases h2 : c < h
    · left; left; left; exact ⟨(r, c), ⟨h1, h2⟩, rfl⟩
    · left; left; right; exact ⟨(r, c - h), ⟨h1, by omega⟩, by congr 1; omega⟩
    · left; right; exact ⟨(r - h, c), ⟨by omega, h2⟩, by congr 1; omega⟩
    · right; exact ⟨(r - h, c - h), ⟨by omega, by omega⟩, by congr 1 <;> omega⟩

theorem strassenMatSet_card_le {α : Type} [DecidableEq α] (f : ℕ → ℕ → α) (n : ℕ) :
    (strassenMatSet f n).card ≤ n ^ 2 := by
  unfold strassenMatSet
  calc _ ≤ (Finset.range n ×ˢ Finset.range n).card := Finset.card_image_le
    _ = n ^ 2 := by simp [sq]

theorem strassenAdd2_toFinset (f₁ f₂ out : ℕ → ℕ → StrassenAddr) (h : ℕ) :
    (strassenAdd2 f₁ f₂ out h).toFinset =
      strassenMatSet f₁ h ∪ strassenMatSet f₂ h ∪ strassenMatSet out h := by
  ext x
  simp only [strassenAdd2, List.mem_toFinset, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, Finset.mem_union, strassenMatSet, Finset.mem_image,
    Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, j, hj, rfl | rfl | rfl⟩
    · left; left; exact ⟨(i, j), ⟨hi, hj⟩, rfl⟩
    · left; right; exact ⟨(i, j), ⟨hi, hj⟩, rfl⟩
    · right; exact ⟨(i, j), ⟨hi, hj⟩, rfl⟩
  · rintro ((⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩ | ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩) | ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩)
    · exact ⟨i, hi, j, hj, Or.inl rfl⟩
    · exact ⟨i, hi, j, hj, Or.inr (Or.inl rfl)⟩
    · exact ⟨i, hi, j, hj, Or.inr (Or.inr rfl)⟩

theorem strassenAdd4_toFinset (f₁ f₂ f₃ f₄ out : ℕ → ℕ → StrassenAddr) (h : ℕ) :
    (strassenAdd4 f₁ f₂ f₃ f₄ out h).toFinset =
      strassenMatSet f₁ h ∪ strassenMatSet f₂ h ∪ strassenMatSet f₃ h ∪ strassenMatSet f₄ h ∪
        strassenMatSet out h := by
  ext x
  simp only [strassenAdd4, List.mem_toFinset, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, Finset.mem_union, strassenMatSet, Finset.mem_image,
    Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, j, hj, rfl | rfl | rfl | rfl | rfl⟩
    · left; left; left; left; exact ⟨(i, j), ⟨hi, hj⟩, rfl⟩
    · left; left; left; right; exact ⟨(i, j), ⟨hi, hj⟩, rfl⟩
    · left; left; right; exact ⟨(i, j), ⟨hi, hj⟩, rfl⟩
    · left; right; exact ⟨(i, j), ⟨hi, hj⟩, rfl⟩
    · right; exact ⟨(i, j), ⟨hi, hj⟩, rfl⟩
  · rintro ((((⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩ | ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩) |
        ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩) | ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩) | ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩)
    · exact ⟨i, hi, j, hj, Or.inl rfl⟩
    · exact ⟨i, hi, j, hj, Or.inr (Or.inl rfl)⟩
    · exact ⟨i, hi, j, hj, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨i, hi, j, hj, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
    · exact ⟨i, hi, j, hj, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩

private theorem biUnion_fin7 {α : Type} [DecidableEq α] (f : Fin 7 → Finset α) :
    (Finset.univ : Finset (Fin 7)).biUnion f =
      f 0 ∪ f 1 ∪ f 2 ∪ f 3 ∪ f 4 ∪ f 5 ∪ f 6 := by
  ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨q, hq⟩; fin_cases q <;> tauto
  · intro hx
    repeat rcases hx with hx | hx
    · exact ⟨0, hx⟩
    · exact ⟨1, hx⟩
    · exact ⟨2, hx⟩
    · exact ⟨3, hx⟩
    · exact ⟨4, hx⟩
    · exact ⟨5, hx⟩
    · exact ⟨6, hx⟩

private theorem biUnion_fin17 {α : Type} [DecidableEq α] (f : Fin 17 → Finset α) :
    (Finset.univ : Finset (Fin 17)).biUnion f =
      (f 0 ∪ f 1 ∪ f 2 ∪ f 3 ∪ f 4 ∪ f 5 ∪ f 6) ∪
      (f 7 ∪ f 8 ∪ f 9 ∪ f 10 ∪ f 11 ∪ f 12 ∪ f 13 ∪ f 14 ∪ f 15 ∪ f 16) := by
  ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨tag, htag⟩; fin_cases tag <;> tauto
  · rintro (h | h)
    · rcases h with (((((h | h) | h) | h) | h) | h) | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
      · exact ⟨4, h⟩
      · exact ⟨5, h⟩
      · exact ⟨6, h⟩
    · rcases h with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
      · exact ⟨7, h⟩
      · exact ⟨8, h⟩
      · exact ⟨9, h⟩
      · exact ⟨10, h⟩
      · exact ⟨11, h⟩
      · exact ⟨12, h⟩
      · exact ⟨13, h⟩
      · exact ⟨14, h⟩
      · exact ⟨15, h⟩
      · exact ⟨16, h⟩

private theorem biUnion_fin17_strassen {α : Type} [DecidableEq α] (f : Fin 17 → Finset α) :
    (Finset.univ : Finset (Fin 17)).biUnion f =
      (f ⟨(0 : Fin 7).1, by omega⟩ ∪ f ⟨(1 : Fin 7).1, by omega⟩ ∪
       f ⟨(2 : Fin 7).1, by omega⟩ ∪ f ⟨(3 : Fin 7).1, by omega⟩ ∪
       f ⟨(4 : Fin 7).1, by omega⟩ ∪ f ⟨(5 : Fin 7).1, by omega⟩ ∪
       f ⟨(6 : Fin 7).1, by omega⟩) ∪
      (f ⟨7 + (0 : Fin 10).1, by omega⟩ ∪ f ⟨7 + (1 : Fin 10).1, by omega⟩ ∪
       f ⟨7 + (2 : Fin 10).1, by omega⟩ ∪ f ⟨7 + (3 : Fin 10).1, by omega⟩ ∪
       f ⟨7 + (4 : Fin 10).1, by omega⟩ ∪ f ⟨7 + (5 : Fin 10).1, by omega⟩ ∪
       f ⟨7 + (6 : Fin 10).1, by omega⟩ ∪ f ⟨7 + (7 : Fin 10).1, by omega⟩ ∪
       f ⟨7 + (8 : Fin 10).1, by omega⟩ ∪ f ⟨7 + (9 : Fin 10).1, by omega⟩) := by
  rw [biUnion_fin17]; rfl

private theorem strassen_union_step {α : Type} [DecidableEq α]
    (a11 a12 a21 a22 b11 b12 b21 b22 c11 c12 c21 c22 : Finset α)
    (m : Fin 7 → Finset α) (s : Fin 10 → Finset α) (t : Fin 7 → Finset α) :
    (a11 ∪ a22 ∪ s 0) ∪ (b11 ∪ b22 ∪ s 1) ∪ (s 0 ∪ s 1 ∪ m 0 ∪ t 0) ∪
    (a21 ∪ a22 ∪ s 2) ∪ (s 2 ∪ b11 ∪ m 1 ∪ t 1) ∪
    (b12 ∪ b22 ∪ s 3) ∪ (a11 ∪ s 3 ∪ m 2 ∪ t 2) ∪
    (b21 ∪ b11 ∪ s 4) ∪ (a22 ∪ s 4 ∪ m 3 ∪ t 3) ∪
    (a11 ∪ a12 ∪ s 5) ∪ (s 5 ∪ b22 ∪ m 4 ∪ t 4) ∪
    (a21 ∪ a11 ∪ s 6) ∪ (b11 ∪ b12 ∪ s 7) ∪ (s 6 ∪ s 7 ∪ m 5 ∪ t 5) ∪
    (a12 ∪ a22 ∪ s 8) ∪ (b21 ∪ b22 ∪ s 9) ∪ (s 8 ∪ s 9 ∪ m 6 ∪ t 6) ∪
    (m 0 ∪ m 3 ∪ m 4 ∪ m 6 ∪ c11) ∪ (m 2 ∪ m 4 ∪ c12) ∪
    (m 1 ∪ m 3 ∪ c21) ∪ (m 0 ∪ m 1 ∪ m 2 ∪ m 5 ∪ c22) =
    (a11 ∪ a12 ∪ a21 ∪ a22) ∪ (b11 ∪ b12 ∪ b21 ∪ b22) ∪ (c11 ∪ c12 ∪ c21 ∪ c22) ∪
    ((m 0 ∪ m 1 ∪ m 2 ∪ m 3 ∪ m 4 ∪ m 5 ∪ m 6) ∪
     (s 0 ∪ s 1 ∪ s 2 ∪ s 3 ∪ s 4 ∪ s 5 ∪ s 6 ∪ s 7 ∪ s 8 ∪ s 9) ∪
     (t 0 ∪ t 1 ∪ t 2 ∪ t 3 ∪ t 4 ∪ t 5 ∪ t 6)) := by
  apply Finset.Subset.antisymm
  · simp only [Finset.union_subset_iff]
    repeat' apply And.intro
    all_goals intro x hx
    all_goals simp only [Finset.mem_union, hx, true_or, or_true]
  · simp only [Finset.union_subset_iff]
    repeat' apply And.intro
    all_goals intro x hx
    all_goals simp only [Finset.mem_union, hx, true_or, or_true]

private theorem strassenCall_succ_toFinset (k : ℕ) (path : List (Fin 7))
    (inA inB out : ℕ → ℕ → StrassenAddr)
    (ih : ∀ (p : List (Fin 7)) (fA fB fO : ℕ → ℕ → StrassenAddr),
      (strassenCall k p fA fB fO).toFinset =
        strassenMatSet fA (2 ^ k) ∪ strassenMatSet fB (2 ^ k) ∪ strassenMatSet fO (2 ^ k) ∪
          strassenTempSet k p) :
    (strassenCall (k + 1) path inA inB out).toFinset =
      strassenMatSet inA (2 ^ (k + 1)) ∪ strassenMatSet inB (2 ^ (k + 1)) ∪
        strassenMatSet out (2 ^ (k + 1)) ∪ strassenTempSet (k + 1) path := by
  let h := 2 ^ k
  let A11 := fun i j ↦ inA i j
  let A12 := fun i j ↦ inA i (j + h)
  let A21 := fun i j ↦ inA (i + h) j
  let A22 := fun i j ↦ inA (i + h) (j + h)
  let B11 := fun i j ↦ inB i j
  let B12 := fun i j ↦ inB i (j + h)
  let B21 := fun i j ↦ inB (i + h) j
  let B22 := fun i j ↦ inB (i + h) (j + h)
  let C11 := fun i j ↦ out i j
  let C12 := fun i j ↦ out i (j + h)
  let C21 := fun i j ↦ out (i + h) j
  let C22 := fun i j ↦ out (i + h) (j + h)
  let M (q : Fin 7) := fun i j ↦ StrassenAddr.Temp path ⟨q.1, by omega⟩ i j
  let S (t : Fin 10) := fun i j ↦ StrassenAddr.Temp path ⟨7 + t.1, by omega⟩ i j
  have hL : (strassenCall (k + 1) path inA inB out).toFinset =
      (strassenMatSet A11 h ∪ strassenMatSet A22 h ∪ strassenMatSet (S 0) h) ∪
      (strassenMatSet B11 h ∪ strassenMatSet B22 h ∪ strassenMatSet (S 1) h) ∪
      (strassenMatSet (S 0) h ∪ strassenMatSet (S 1) h ∪ strassenMatSet (M 0) h ∪
        strassenTempSet k (path ++ [0])) ∪
      (strassenMatSet A21 h ∪ strassenMatSet A22 h ∪ strassenMatSet (S 2) h) ∪
      (strassenMatSet (S 2) h ∪ strassenMatSet B11 h ∪ strassenMatSet (M 1) h ∪
        strassenTempSet k (path ++ [1])) ∪
      (strassenMatSet B12 h ∪ strassenMatSet B22 h ∪ strassenMatSet (S 3) h) ∪
      (strassenMatSet A11 h ∪ strassenMatSet (S 3) h ∪ strassenMatSet (M 2) h ∪
        strassenTempSet k (path ++ [2])) ∪
      (strassenMatSet B21 h ∪ strassenMatSet B11 h ∪ strassenMatSet (S 4) h) ∪
      (strassenMatSet A22 h ∪ strassenMatSet (S 4) h ∪ strassenMatSet (M 3) h ∪
        strassenTempSet k (path ++ [3])) ∪
      (strassenMatSet A11 h ∪ strassenMatSet A12 h ∪ strassenMatSet (S 5) h) ∪
      (strassenMatSet (S 5) h ∪ strassenMatSet B22 h ∪ strassenMatSet (M 4) h ∪
        strassenTempSet k (path ++ [4])) ∪
      (strassenMatSet A21 h ∪ strassenMatSet A11 h ∪ strassenMatSet (S 6) h) ∪
      (strassenMatSet B11 h ∪ strassenMatSet B12 h ∪ strassenMatSet (S 7) h) ∪
      (strassenMatSet (S 6) h ∪ strassenMatSet (S 7) h ∪ strassenMatSet (M 5) h ∪
        strassenTempSet k (path ++ [5])) ∪
      (strassenMatSet A12 h ∪ strassenMatSet A22 h ∪ strassenMatSet (S 8) h) ∪
      (strassenMatSet B21 h ∪ strassenMatSet B22 h ∪ strassenMatSet (S 9) h) ∪
      (strassenMatSet (S 8) h ∪ strassenMatSet (S 9) h ∪ strassenMatSet (M 6) h ∪
        strassenTempSet k (path ++ [6])) ∪
      (strassenMatSet (M 0) h ∪ strassenMatSet (M 3) h ∪ strassenMatSet (M 4) h ∪
        strassenMatSet (M 6) h ∪ strassenMatSet C11 h) ∪
      (strassenMatSet (M 2) h ∪ strassenMatSet (M 4) h ∪ strassenMatSet C12 h) ∪
      (strassenMatSet (M 1) h ∪ strassenMatSet (M 3) h ∪ strassenMatSet C21 h) ∪
      (strassenMatSet (M 0) h ∪ strassenMatSet (M 1) h ∪ strassenMatSet (M 2) h ∪
        strassenMatSet (M 5) h ∪ strassenMatSet C22 h) := by
    have hdef : strassenCall (k + 1) path inA inB out =
        strassenAdd2 A11 A22 (S 0) h ++ strassenAdd2 B11 B22 (S 1) h ++
          strassenCall k (path ++ [0]) (S 0) (S 1) (M 0) ++
        strassenAdd2 A21 A22 (S 2) h ++
          strassenCall k (path ++ [1]) (S 2) B11 (M 1) ++
        strassenAdd2 B12 B22 (S 3) h ++
          strassenCall k (path ++ [2]) A11 (S 3) (M 2) ++
        strassenAdd2 B21 B11 (S 4) h ++
          strassenCall k (path ++ [3]) A22 (S 4) (M 3) ++
        strassenAdd2 A11 A12 (S 5) h ++
          strassenCall k (path ++ [4]) (S 5) B22 (M 4) ++
        strassenAdd2 A21 A11 (S 6) h ++ strassenAdd2 B11 B12 (S 7) h ++
          strassenCall k (path ++ [5]) (S 6) (S 7) (M 5) ++
        strassenAdd2 A12 A22 (S 8) h ++ strassenAdd2 B21 B22 (S 9) h ++
          strassenCall k (path ++ [6]) (S 8) (S 9) (M 6) ++
        strassenAdd4 (M 0) (M 3) (M 4) (M 6) C11 h ++
        strassenAdd2 (M 2) (M 4) C12 h ++
        strassenAdd2 (M 1) (M 3) C21 h ++
        strassenAdd4 (M 0) (M 1) (M 2) (M 5) C22 h := rfl
    rw [hdef]
    simp only [List.toFinset_append, ih, strassenAdd2_toFinset, strassenAdd4_toFinset]
    rfl
  have hR : strassenMatSet inA (2 ^ (k + 1)) ∪ strassenMatSet inB (2 ^ (k + 1)) ∪
        strassenMatSet out (2 ^ (k + 1)) ∪ strassenTempSet (k + 1) path =
      (strassenMatSet A11 h ∪ strassenMatSet A12 h ∪ strassenMatSet A21 h ∪ strassenMatSet A22 h) ∪
      (strassenMatSet B11 h ∪ strassenMatSet B12 h ∪ strassenMatSet B21 h ∪ strassenMatSet B22 h) ∪
      (strassenMatSet C11 h ∪ strassenMatSet C12 h ∪ strassenMatSet C21 h ∪ strassenMatSet C22 h) ∪
      ((strassenMatSet (M 0) h ∪ strassenMatSet (M 1) h ∪ strassenMatSet (M 2) h ∪
        strassenMatSet (M 3) h ∪ strassenMatSet (M 4) h ∪ strassenMatSet (M 5) h ∪
        strassenMatSet (M 6) h) ∪
       (strassenMatSet (S 0) h ∪ strassenMatSet (S 1) h ∪ strassenMatSet (S 2) h ∪
        strassenMatSet (S 3) h ∪ strassenMatSet (S 4) h ∪ strassenMatSet (S 5) h ∪
        strassenMatSet (S 6) h ∪ strassenMatSet (S 7) h ∪ strassenMatSet (S 8) h ∪
        strassenMatSet (S 9) h) ∪
       (strassenTempSet k (path ++ [0]) ∪ strassenTempSet k (path ++ [1]) ∪
        strassenTempSet k (path ++ [2]) ∪ strassenTempSet k (path ++ [3]) ∪
        strassenTempSet k (path ++ [4]) ∪ strassenTempSet k (path ++ [5]) ∪
        strassenTempSet k (path ++ [6]))) := by
    have h2 : 2 ^ (k + 1) = 2 * h := by dsimp only [h]; ring
    rw [h2, ← strassenMatSet_quadrants inA, ← strassenMatSet_quadrants inB,
      ← strassenMatSet_quadrants out]
    conv_lhs => rw [strassenTempSet]
    rw [biUnion_fin17_strassen, biUnion_fin7]
  rw [hL, hR]
  exact strassen_union_step
    (strassenMatSet A11 h) (strassenMatSet A12 h) (strassenMatSet A21 h) (strassenMatSet A22 h)
    (strassenMatSet B11 h) (strassenMatSet B12 h) (strassenMatSet B21 h) (strassenMatSet B22 h)
    (strassenMatSet C11 h) (strassenMatSet C12 h) (strassenMatSet C21 h) (strassenMatSet C22 h)
    (fun q ↦ strassenMatSet (M q) h) (fun t ↦ strassenMatSet (S t) h)
    (fun q ↦ strassenTempSet k (path ++ [q]))

theorem strassenCall_toFinset_eq (k : ℕ) (path : List (Fin 7))
    (inA inB out : ℕ → ℕ → StrassenAddr) :
    (strassenCall k path inA inB out).toFinset =
      strassenMatSet inA (2 ^ k) ∪ strassenMatSet inB (2 ^ k) ∪ strassenMatSet out (2 ^ k) ∪
        strassenTempSet k path := by
  induction k generalizing path inA inB out with
  | zero =>
    change [inA 0 0, inB 0 0, out 0 0].toFinset =
      strassenMatSet inA 1 ∪ strassenMatSet inB 1 ∪ strassenMatSet out 1 ∪ ∅
    have hmat : ∀ f : ℕ → ℕ → StrassenAddr, strassenMatSet f 1 = {f 0 0} := fun f ↦ by
      ext y; simp [strassenMatSet]
    rw [hmat, hmat, hmat, Finset.union_empty]
    ext y; simp
  | succ k ih => exact strassenCall_succ_toFinset k path inA inB out ih

/-- **Lemma 9 on the explicit trace `strassenTrace k`**: the number of distinct internal temporary
addresses touched by `strassenTrace k` is `strassenTempCount k = (17/3) * (7^k - 4^k)`. -/
theorem strassenTrace_temp_card (k : ℕ) :
    ((strassenTrace k).toFinset.filter (fun x ↦ isStrassenTemp x = true)).card =
      strassenTempCount k := by
  have hfilt : (strassenTrace k).toFinset.filter (fun x ↦ isStrassenTemp x = true) =
      strassenTempSet k [] := by
    unfold strassenTrace
    rw [strassenCall_toFinset_eq]
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨(((hA | hB) | hO) | hT), his⟩
      · simp only [strassenMatSet, Finset.mem_image] at hA; rcases hA with ⟨_, _, rfl⟩
        simp [isStrassenTemp] at his
      · simp only [strassenMatSet, Finset.mem_image] at hB; rcases hB with ⟨_, _, rfl⟩
        simp [isStrassenTemp] at his
      · simp only [strassenMatSet, Finset.mem_image] at hO; rcases hO with ⟨_, _, rfl⟩
        simp [isStrassenTemp] at his
      · exact hT
    · intro hT
      rcases mem_strassenTempSet_prefix hT with ⟨_, _, _, _, hEq⟩
      exact ⟨Or.inr hT, by rw [hEq]; rfl⟩
  rw [hfilt, strassenTempSet_card]

/-- Condition that a matrix accessor `f` produces no temporary address in the subtree of `path`. -/
@[expose] def strassenNoSubTemp (path : List (Fin 7)) (f : ℕ → ℕ → StrassenAddr) : Prop :=
  ∀ i j p' tag r c, f i j = StrassenAddr.Temp p' tag r c → ¬ (path <+: p')

theorem strassenNoSubTemp_child_of_parent {path : List (Fin 7)} {f : ℕ → ℕ → StrassenAddr}
    (hf : strassenNoSubTemp path f) (q : Fin 7) (dr dc : ℕ) :
    strassenNoSubTemp (path ++ [q]) (fun i j ↦ f (i + dr) (j + dc)) := by
  intro i j p' tag r c hEq hpre
  exact hf (i + dr) (j + dc) p' tag r c hEq (List.prefix_append path [q] |>.trans hpre)

theorem strassenNoSubTemp_child_tag (path : List (Fin 7)) (q : Fin 7) (tag : Fin 17) :
    strassenNoSubTemp (path ++ [q]) (fun i j ↦ StrassenAddr.Temp path tag i j) := by
  intro _ _ _ _ _ _ hEq hpre
  simp only [StrassenAddr.Temp.injEq] at hEq
  rw [← hEq.1] at hpre
  have hlen := List.IsPrefix.length_le hpre
  simp at hlen

theorem not_mem_strassenCall_of_ne {k : ℕ} {path : List (Fin 7)} {tag : Fin 17} {r c : ℕ}
    {inA inB out : ℕ → ℕ → StrassenAddr} {q : Fin 7}
    (hA : ∀ i j, inA i j ≠ StrassenAddr.Temp path tag r c)
    (hB : ∀ i j, inB i j ≠ StrassenAddr.Temp path tag r c)
    (hO : ∀ i j, out i j ≠ StrassenAddr.Temp path tag r c) :
    StrassenAddr.Temp path tag r c ∉ strassenCall k (path ++ [q]) inA inB out := by
  intro hmem
  rw [← List.mem_toFinset, strassenCall_toFinset_eq] at hmem
  simp only [Finset.mem_union] at hmem
  rcases hmem with ((h1 | h1) | h1) | hT
  · simp only [strassenMatSet, Finset.mem_image] at h1; rcases h1 with ⟨p, _, hEq⟩
    exact hA p.1 p.2 hEq
  · simp only [strassenMatSet, Finset.mem_image] at h1; rcases h1 with ⟨p, _, hEq⟩
    exact hB p.1 p.2 hEq
  · simp only [strassenMatSet, Finset.mem_image] at h1; rcases h1 with ⟨p, _, hEq⟩
    exact hO p.1 p.2 hEq
  · rcases mem_strassenTempSet_prefix hT with ⟨w, _, _, _, hEq⟩
    simp only [StrassenAddr.Temp.injEq] at hEq
    have := congrArg List.length hEq.1; simp at this

theorem not_mem_strassenAdd2_of_ne {f₁ f₂ out : ℕ → ℕ → StrassenAddr} {h : ℕ} {x : StrassenAddr}
    (h1 : ∀ i j, f₁ i j ≠ x) (h2 : ∀ i j, f₂ i j ≠ x) (h3 : ∀ i j, out i j ≠ x) :
    x ∉ strassenAdd2 f₁ f₂ out h := by
  intro hm
  rw [← List.mem_toFinset, strassenAdd2_toFinset] at hm
  simp only [Finset.mem_union, strassenMatSet, Finset.mem_image] at hm
  rcases hm with (⟨p, _, hEq⟩ | ⟨p, _, hEq⟩) | ⟨p, _, hEq⟩
  · exact h1 p.1 p.2 hEq
  · exact h2 p.1 p.2 hEq
  · exact h3 p.1 p.2 hEq

/-- Paper's `main.tex:811` leading constant `4√34 / (4√7 - 7) ≈ 6.50957 < 6.51`. -/
noncomputable def paperStrassenConst : ℝ :=
  4 * Real.sqrt 34 / (4 * Real.sqrt 7 - 7)

/-- Verification of the paper's `main.tex:811-816` symbolic constant:
`paperStrassenConst < 6.51`. -/
theorem paperStrassenConst_lt_6_51 : paperStrassenConst < (6.51 : ℝ) := by
  unfold paperStrassenConst
  have hs7_lo : (2.64575 : ℝ) < Real.sqrt 7 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs34_hi : Real.sqrt 34 < (5.83096 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hden : 0 < 4 * Real.sqrt 7 - 7 := by linarith
  rw [div_lt_iff₀ hden]; linarith

/-- Lower-bound constant from just the 6 post-call reads of `M₁..M₆` in `strassenTrace`:
`(∑_{m=1}^6 √m) * √(17/3) / (4√7 - 7) ≈ 7.1964 > 6.51`. -/
@[expose] noncomputable def strassenM16LowerConst : ℝ :=
  (1 + Real.sqrt 2 + Real.sqrt 3 + 2 + Real.sqrt 5 + Real.sqrt 6) *
    Real.sqrt (17 / 3) / (4 * Real.sqrt 7 - 7)

theorem strassenM16LowerConst_mul_denom :
    strassenM16LowerConst * (4 * Real.sqrt 7 - 7) =
      (1 + Real.sqrt 2 + Real.sqrt 3 + 2 + Real.sqrt 5 + Real.sqrt 6) * Real.sqrt (17 / 3) := by
  unfold strassenM16LowerConst
  have hs7_lo : (2.6 : ℝ) < Real.sqrt 7 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hden : 4 * Real.sqrt 7 - 7 ≠ 0 := by linarith
  exact div_mul_cancel₀ _ hden

/-- The `M₁..M₆` lower-bound constant strictly exceeds Theorem 6's claimed `6.51`. -/
theorem strassenM16LowerConst_gt_6_51 : (6.51 : ℝ) < strassenM16LowerConst := by
  unfold strassenM16LowerConst
  have hs2 : (1.4142 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3 : (1.7320 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs5 : (2.2360 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs6 : (2.4494 : ℝ) < Real.sqrt 6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs7 : Real.sqrt 7 < (2.6458 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs7_lo : (2.6457 : ℝ) < Real.sqrt 7 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs173 : (2.3804 : ℝ) < Real.sqrt (17 / 3) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hden : 0 < 4 * Real.sqrt 7 - 7 := by linarith
  rw [lt_div_iff₀ hden]
  have hsum : (10.8316 : ℝ) < 1 + Real.sqrt 2 + Real.sqrt 3 + 2 + Real.sqrt 5 + Real.sqrt 6 := by
    linarith
  nlinarith

/-- Exact power identity `(2^k)^(2 + log₂(7)/2) = 4^k * (√7)^k`. -/
theorem strassen_rpow_eq (k : ℕ) :
    ((2 ^ k : ℕ) : ℝ) ^ (2 + Real.log 7 / Real.log 2 / 2) =
      (4 : ℝ) ^ k * (Real.sqrt 7) ^ k := by
  have h1 : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h2pow : (2 : ℝ) ^ (Real.log 7 / Real.log 2) = 7 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [mul_div_cancel₀ _ hlog2, Real.exp_log (by norm_num)]
  rw [h1, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    show (k : ℝ) * (2 + Real.log 7 / Real.log 2 / 2) =
      (k : ℝ) * 2 + (Real.log 7 / Real.log 2) * ((k : ℝ) / 2) by ring,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  · rw [mul_comm (k : ℝ) 2, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_ofNat,
      Real.rpow_natCast]; norm_num
  · rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), h2pow, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast _ k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 7)]
    congr 1; ring

/-- Universal intersection-tight append bound for `traceDmd`. -/
theorem traceDmd_append_inter_le {α : Type} [DecidableEq α] (tr₁ tr₂ : List α) :
    traceDmd (tr₁ ++ tr₂) ≤
      traceDmd tr₁ + traceDmd tr₂ +
        ((tr₁.toFinset ∩ tr₂.toFinset).card : ℝ) * Real.sqrt ((tr₁ ++ tr₂).toFinset.card : ℝ) := by
  rw [traceDmd_append]
  have hcr : dmd (crossReuseMultiset tr₁ tr₂) ≤
      ((tr₁.toFinset ∩ tr₂.toFinset).card : ℝ) * Real.sqrt ((tr₁ ++ tr₂).toFinset.card : ℝ) := by
    rw [dmd_crossReuseMultiset]
    calc ∑ x ∈ tr₁.toFinset ∩ tr₂.toFinset,
          Real.sqrt ((insert x ((suffixFromLast tr₁ x).toFinset ∪
            (prefixBeforeFirst tr₂ x).toFinset)).card : ℝ)
        ≤ ∑ _x ∈ tr₁.toFinset ∩ tr₂.toFinset, Real.sqrt ((tr₁ ++ tr₂).toFinset.card : ℝ) := by
          apply Finset.sum_le_sum; intro x hx
          apply Real.sqrt_le_sqrt
          exact_mod_cast Finset.card_le_card (by
            intro y hy
            rw [List.toFinset_append, Finset.mem_union]
            rw [Finset.mem_insert, Finset.mem_union] at hy
            rcases hy with rfl | (h1 | h2)
            · exact Or.inl (Finset.mem_inter.mp hx).1
            · exact Or.inl (by
                rw [List.mem_toFinset] at h1 ⊢
                rcases suffixFromLast_spec (List.mem_toFinset.mp (Finset.mem_inter.mp hx).1) with
                  ⟨pre, htr1, _⟩
                rw [htr1]; simp [h1])
            · exact Or.inr (by
                rw [List.mem_toFinset] at h2 ⊢
                rcases prefixBeforeFirst_spec (List.mem_toFinset.mp (Finset.mem_inter.mp hx).2)
                  with ⟨suf, htr2, _⟩
                rw [htr2]; simp [h2]))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  linarith

/-- Universal length-times-sqrt-footprint bound for `traceDmd`. -/
theorem list_dmd_le_length_mul_sqrt {α : Type} [DecidableEq α] (tr : List α) :
    traceDmd tr ≤ (tr.length : ℝ) * Real.sqrt (tr.toFinset.card : ℝ) := by
  rw [traceDmd_eq_sum_range]
  calc ∑ t ∈ Finset.range tr.length, _
      ≤ ∑ _t ∈ Finset.range tr.length, Real.sqrt (tr.toFinset.card : ℝ) := by
        apply Finset.sum_le_sum; intro t _
        cases hp : prevAccess tr t with
        | none => exact Real.sqrt_nonneg _
        | some s =>
          apply Real.sqrt_le_sqrt
          exact_mod_cast Finset.card_le_card (by
            intro x hx; rw [List.mem_toFinset] at hx ⊢
            exact List.mem_of_mem_drop (List.mem_of_mem_take hx))
    _ = (tr.length : ℝ) * Real.sqrt (tr.toFinset.card : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end StrassenDefs

end Papers.arxiv_2203_02536
