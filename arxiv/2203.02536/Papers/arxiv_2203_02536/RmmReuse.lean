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

public import Papers.arxiv_2203_02536.RmmDmd
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 5: Recursive Matrix Multiplication with Temporary Reuse

This module formalizes **Theorem 5** of `arXiv:2203.02536`
(`main.tex` lines 743–789): RMM with per-depth reusable temporary
buffers (`free()` after each addition group).

## Main definitions

* `RmmReuseAddr`, `rmmReuseCall`, `rmmReuseTrace`: explicit `2^k × 2^k` RMM access trace with
  two reusable temporary slots per recursion depth.

## Main results

* `rmmReuseTrace_temp_card`: exact temporary+output footprint `(5N^2 - 2)/3 < 2N^2`.
* `line747_missing_n_sq_discrepancy`: documents the missing `+ N^2` in `main.tex:747`.
* `rmmReuseCall_dmd_le`, `rmmReuseTrace_dmd_le`: exact `O(N^3 log N)` DMD upper bound
  (`≤ (22*k + 18) * (2^k)^3`).
* `theorem5_rmm_reuse_dmd_upper_bound`: **Theorem 5** (`< 11.85 * N^{10/3}` eventually).
-/

public section

namespace Papers.arxiv_2203_02536

open Filter

/-! ### Part 2: Theorem 5 (RMM with Temporary Reuse) -/

section Theorem5

/-- Memory address type for RMM with temporary buffer reuse (`main.tex:743-772`):
input matrices `A`, `B`, root output matrix `Out`, and two reusable `2^d × 2^d` temporary buffers
per recursion depth `d` (`Tmp d slot r c`, freed after each addition group). -/
inductive RmmReuseAddr where
  | A (r c : ℕ) : RmmReuseAddr
  | B (r c : ℕ) : RmmReuseAddr
  | Out (r c : ℕ) : RmmReuseAddr
  | Tmp (depth : ℕ) (slot : Fin 2) (r c : ℕ) : RmmReuseAddr
  deriving DecidableEq

/-- Predicate selecting temporary + output addresses (all non-input addresses). -/
@[expose] def isReuseTemp : RmmReuseAddr → Bool
  | RmmReuseAddr.Out _ _ => true
  | RmmReuseAddr.Tmp _ _ _ _ => true
  | _ => false

/-- Output destination address for an `rmmReuseCall`: root `Out` when `out = none`, or reusable
slot `Tmp d s` when `out = some (d, s)`. -/
@[expose] def rmmReuseDest (out : Option (ℕ × Fin 2)) (r c : ℕ) : RmmReuseAddr :=
  match out with
  | none => RmmReuseAddr.Out r c
  | some (d, s) => RmmReuseAddr.Tmp d s r c

/-- Row-major addition loop reading reusable slots `(d, 0)` and `(d, 1)` and writing into `out` at
offset `(cr, cc)`. -/
@[expose] def rmmReuseAddLoop (d : ℕ) (out : Option (ℕ × Fin 2)) (cr cc h : ℕ) :
    List RmmReuseAddr :=
  (List.range h).flatMap fun i ↦
    (List.range h).flatMap fun j ↦
      [RmmReuseAddr.Tmp d 0 i j, RmmReuseAddr.Tmp d 1 i j,
       rmmReuseDest out (cr + i) (cc + j)]

/-- Recursive memory access trace of `2^k × 2^k` RMM with per-depth temporary reuse (`free()`
twice after each addition group, `main.tex:745-749`). -/
@[expose] def rmmReuseCall : ℕ → Option (ℕ × Fin 2) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List RmmReuseAddr
  | 0, out, or_, oc, ar, ac, br, bc =>
    [RmmReuseAddr.A ar ac, RmmReuseAddr.B br bc, rmmReuseDest out or_ oc]
  | k + 1, out, or_, oc, ar, ac, br, bc =>
    let h := 2 ^ k
    rmmReuseCall k (some (k, 0)) 0 0 ar ac br bc ++
    rmmReuseCall k (some (k, 1)) 0 0 ar (ac + h) (br + h) bc ++
    rmmReuseAddLoop k out or_ oc h ++
    rmmReuseCall k (some (k, 0)) 0 0 ar ac br (bc + h) ++
    rmmReuseCall k (some (k, 1)) 0 0 ar (ac + h) (br + h) (bc + h) ++
    rmmReuseAddLoop k out or_ (oc + h) h ++
    rmmReuseCall k (some (k, 0)) 0 0 (ar + h) ac br bc ++
    rmmReuseCall k (some (k, 1)) 0 0 (ar + h) (ac + h) (br + h) bc ++
    rmmReuseAddLoop k out (or_ + h) oc h ++
    rmmReuseCall k (some (k, 0)) 0 0 (ar + h) ac br (bc + h) ++
    rmmReuseCall k (some (k, 1)) 0 0 (ar + h) (ac + h) (br + h) (bc + h) ++
    rmmReuseAddLoop k out (or_ + h) (oc + h) h

/-- Top-level `2^k × 2^k` RMM access trace with temporary reuse. -/
@[expose] def rmmReuseTrace (k : ℕ) : List RmmReuseAddr :=
  rmmReuseCall k none 0 0 0 0 0 0

private def reuseBlockA (ar ac n : ℕ) : Finset RmmReuseAddr :=
  (Finset.range n ×ˢ Finset.range n).image fun p ↦ RmmReuseAddr.A (ar + p.1) (ac + p.2)

private def reuseBlockB (br bc n : ℕ) : Finset RmmReuseAddr :=
  (Finset.range n ×ˢ Finset.range n).image fun p ↦ RmmReuseAddr.B (br + p.1) (bc + p.2)

private def reuseBlockDest (out : Option (ℕ × Fin 2)) (or_ oc n : ℕ) : Finset RmmReuseAddr :=
  (Finset.range n ×ˢ Finset.range n).image fun p ↦ rmmReuseDest out (or_ + p.1) (oc + p.2)

private def reuseArena (k : ℕ) : Finset RmmReuseAddr :=
  (Finset.range k).biUnion fun d ↦
    reuseBlockDest (some (d, 0)) 0 0 (2 ^ d) ∪ reuseBlockDest (some (d, 1)) 0 0 (2 ^ d)

private theorem reuseBlockDest_card (out : Option (ℕ × Fin 2)) (or_ oc n : ℕ) :
    (reuseBlockDest out or_ oc n).card = n ^ 2 := by
  unfold reuseBlockDest
  rw [Finset.card_image_of_injective]
  · simp [sq]
  · intro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ hEq
    cases out with
    | none =>
      simp only [rmmReuseDest, RmmReuseAddr.Out.injEq, Nat.add_left_cancel_iff] at hEq
      exact Prod.ext hEq.1 hEq.2
    | some ds =>
      simp only [rmmReuseDest, RmmReuseAddr.Tmp.injEq, Nat.add_left_cancel_iff] at hEq
      exact Prod.ext hEq.2.2.1 hEq.2.2.2

private theorem reuseBlockA_card (ar ac n : ℕ) : (reuseBlockA ar ac n).card = n ^ 2 := by
  unfold reuseBlockA
  rw [Finset.card_image_of_injective]
  · simp [sq]
  · intro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ hEq
    simp only [RmmReuseAddr.A.injEq, Nat.add_left_cancel_iff] at hEq
    exact Prod.ext hEq.1 hEq.2

private theorem reuseBlockB_card (br bc n : ℕ) : (reuseBlockB br bc n).card = n ^ 2 := by
  unfold reuseBlockB
  rw [Finset.card_image_of_injective]
  · simp [sq]
  · intro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ hEq
    simp only [RmmReuseAddr.B.injEq, Nat.add_left_cancel_iff] at hEq
    exact Prod.ext hEq.1 hEq.2

private theorem reuseArena_card (k : ℕ) :
    3 * (reuseArena k).card = 2 * ((2 ^ k) ^ 2 - 1) := by
  induction k with
  | zero => simp [reuseArena]
  | succ k ih =>
    unfold reuseArena at ih ⊢
    rw [Finset.range_add_one, Finset.biUnion_insert]
    have hdisj : Disjoint
        (reuseBlockDest (some (k, 0)) 0 0 (2 ^ k) ∪ reuseBlockDest (some (k, 1)) 0 0 (2 ^ k))
        ((Finset.range k).biUnion fun d ↦
          reuseBlockDest (some (d, 0)) 0 0 (2 ^ d) ∪ reuseBlockDest (some (d, 1)) 0 0 (2 ^ d)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_union, reuseBlockDest,
        Finset.mem_image, rmmReuseDest] at hx1 hx2
      rcases hx2 with ⟨d, hdk, (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩)⟩ <;>
        rcases hx1 with (⟨_, _, hEq⟩ | ⟨_, _, hEq⟩) <;>
        (simp only [RmmReuseAddr.Tmp.injEq] at hEq; omega)
    have hd01 : Disjoint (reuseBlockDest (some (k, 0)) 0 0 (2 ^ k))
        (reuseBlockDest (some (k, 1)) 0 0 (2 ^ k)) := by
      rw [Finset.disjoint_left]
      intro x h0 h1
      simp only [reuseBlockDest, Finset.mem_image, rmmReuseDest] at h0 h1
      rcases h0 with ⟨_, _, rfl⟩; rcases h1 with ⟨_, _, hEq⟩
      simp only [RmmReuseAddr.Tmp.injEq] at hEq; exact absurd hEq.2.1 (by decide)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hd01,
      reuseBlockDest_card, reuseBlockDest_card, Nat.mul_add, ih]
    have h1 : 1 ≤ (2 ^ k) ^ 2 := Nat.one_le_pow 2 _ Nat.one_le_two_pow
    have h2 : 1 ≤ (2 ^ (k + 1)) ^ 2 := Nat.one_le_pow 2 _ Nat.one_le_two_pow
    zify [h1, h2]
    rw [pow_succ (2 : ℤ) k]; ring

private theorem rmmReuseAddLoop_toFinset (d : ℕ) (out : Option (ℕ × Fin 2)) (cr cc h : ℕ) :
    (rmmReuseAddLoop d out cr cc h).toFinset =
      reuseBlockDest (some (d, 0)) 0 0 h ∪ reuseBlockDest (some (d, 1)) 0 0 h ∪
        reuseBlockDest out cr cc h := by
  ext x
  simp only [rmmReuseAddLoop, List.mem_toFinset, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, Finset.mem_union, reuseBlockDest, Finset.mem_image,
    Finset.mem_product, Finset.mem_range, rmmReuseDest]
  constructor
  · rintro ⟨i, hi, j, hj, rfl | rfl | rfl⟩
    · left; left; exact ⟨(i, j), ⟨hi, hj⟩, by simp⟩
    · left; right; exact ⟨(i, j), ⟨hi, hj⟩, by simp⟩
    · right; exact ⟨(i, j), ⟨hi, hj⟩, rfl⟩
  · rintro ((⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩ | ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩) | ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩)
    · exact ⟨i, hi, j, hj, Or.inl (by simp)⟩
    · exact ⟨i, hi, j, hj, Or.inr (Or.inl (by simp))⟩
    · exact ⟨i, hi, j, hj, Or.inr (Or.inr rfl)⟩

private theorem rmmReuse_union_step {α : Type*} [DecidableEq α]
    (A11 A12 A21 A22 B11 B12 B21 B22 D11 D12 D21 D22 T0 T1 Ar : Finset α) :
    (A11 ∪ B11 ∪ T0 ∪ Ar) ∪ (A12 ∪ B21 ∪ T1 ∪ Ar) ∪ (T0 ∪ T1 ∪ D11) ∪
    (A11 ∪ B12 ∪ T0 ∪ Ar) ∪ (A12 ∪ B22 ∪ T1 ∪ Ar) ∪ (T0 ∪ T1 ∪ D12) ∪
    (A21 ∪ B11 ∪ T0 ∪ Ar) ∪ (A22 ∪ B21 ∪ T1 ∪ Ar) ∪ (T0 ∪ T1 ∪ D21) ∪
    (A21 ∪ B12 ∪ T0 ∪ Ar) ∪ (A22 ∪ B22 ∪ T1 ∪ Ar) ∪ (T0 ∪ T1 ∪ D22) =
    (A11 ∪ A12 ∪ A21 ∪ A22) ∪ (B11 ∪ B12 ∪ B21 ∪ B22) ∪ (D11 ∪ D12 ∪ D21 ∪ D22) ∪
      (T0 ∪ T1 ∪ Ar) := by
  ext x; simp only [Finset.mem_union]
  constructor
  · rintro ((((((((((((((h | h) | h) | h) | (((h | h) | h) | h)) | ((h | h) | h)) |
      (((h | h) | h) | h)) | (((h | h) | h) | h)) | ((h | h) | h)) | (((h | h) | h) | h)) |
      (((h | h) | h) | h)) | ((h | h) | h)) | (((h | h) | h) | h)) | (((h | h) | h) | h)) |
      ((h | h) | h))
    all_goals first
      | exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
      | exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
      | exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
      | exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      | exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl h)))))
      | exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))
      | exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h))))
      | exact Or.inl (Or.inl (Or.inr (Or.inr h)))
      | exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl h))))
      | exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))
      | exact Or.inl (Or.inr (Or.inl (Or.inr h)))
      | exact Or.inl (Or.inr (Or.inr h))
      | exact Or.inr (Or.inl (Or.inl h))
      | exact Or.inr (Or.inl (Or.inr h))
      | exact Or.inr (Or.inr h)
  · rintro ((((((h | h) | h) | h) | (((h | h) | h) | h)) | (((h | h) | h) | h)) |
      ((h | h) | h))
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
        Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl h
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
        Or.inl <| Or.inl <| Or.inr <| Or.inl <| Or.inl <| Or.inl h
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr <| Or.inl <| Or.inl <|
        Or.inl h
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr <| Or.inl <| Or.inl <| Or.inl h
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
        Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr h
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
        Or.inr <| Or.inl <| Or.inl <| Or.inr h
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
        Or.inl <| Or.inl <| Or.inr <| Or.inl <| Or.inl <| Or.inr h
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr <|
        Or.inl <| Or.inl <| Or.inr h
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
        Or.inl <| Or.inr <| Or.inr h
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr <| Or.inr h
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inr <| Or.inr h
    · exact Or.inr <| Or.inr h
    · exact Or.inr <| Or.inl <| Or.inl h
    · exact Or.inr <| Or.inl <| Or.inr h
    · exact Or.inl <| Or.inr <| Or.inr h

private theorem rmmReuseCall_toFinset_eq (k : ℕ) (out : Option (ℕ × Fin 2))
    (or_ oc ar ac br bc : ℕ) :
    (rmmReuseCall k out or_ oc ar ac br bc).toFinset =
      reuseBlockA ar ac (2 ^ k) ∪ reuseBlockB br bc (2 ^ k) ∪
        reuseBlockDest out or_ oc (2 ^ k) ∪ reuseArena k := by
  induction k generalizing out or_ oc ar ac br bc with
  | zero =>
    ext x
    simp [rmmReuseCall, reuseBlockA, reuseBlockB, reuseBlockDest, reuseArena]
  | succ k ih =>
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hqA : reuseBlockA ar ac (2 ^ k) ∪ reuseBlockA ar (ac + 2 ^ k) (2 ^ k) ∪
        reuseBlockA (ar + 2 ^ k) ac (2 ^ k) ∪ reuseBlockA (ar + 2 ^ k) (ac + 2 ^ k) (2 ^ k) =
        reuseBlockA ar ac (2 ^ (k + 1)) := by
      ext x
      simp only [Finset.mem_union, reuseBlockA, Finset.mem_image, Finset.mem_product,
        Finset.mem_range, h2]
      constructor
      · rintro (((⟨⟨r, c⟩, ⟨hr, hc⟩, rfl⟩ | ⟨⟨r, c⟩, ⟨hr, hc⟩, rfl⟩) |
            ⟨⟨r, c⟩, ⟨hr, hc⟩, rfl⟩) | ⟨⟨r, c⟩, ⟨hr, hc⟩, rfl⟩)
        · exact ⟨(r, c), ⟨by omega, by omega⟩, rfl⟩
        · exact ⟨(r, 2 ^ k + c), ⟨by omega, by omega⟩, by congr 1; omega⟩
        · exact ⟨(2 ^ k + r, c), ⟨by omega, by omega⟩, by congr 1; omega⟩
        · exact ⟨(2 ^ k + r, 2 ^ k + c), ⟨by omega, by omega⟩, by congr 1 <;> omega⟩
      · rintro ⟨⟨r, c⟩, ⟨hr, hc⟩, rfl⟩
        by_cases h1 : r < 2 ^ k <;> by_cases h2' : c < 2 ^ k
        · left; left; left; exact ⟨(r, c), ⟨h1, h2'⟩, rfl⟩
        · left; left; right; exact ⟨(r, c - 2 ^ k), ⟨h1, by omega⟩, by congr 1; omega⟩
        · left; right; exact ⟨(r - 2 ^ k, c), ⟨by omega, h2'⟩, by congr 1; omega⟩
        · right; exact ⟨(r - 2 ^ k, c - 2 ^ k), ⟨by omega, by omega⟩, by congr 1 <;> omega⟩
    have hqB : reuseBlockB br bc (2 ^ k) ∪ reuseBlockB br (bc + 2 ^ k) (2 ^ k) ∪
        reuseBlockB (br + 2 ^ k) bc (2 ^ k) ∪ reuseBlockB (br + 2 ^ k) (bc + 2 ^ k) (2 ^ k) =
        reuseBlockB br bc (2 ^ (k + 1)) := by
      ext x
      simp only [Finset.mem_union, reuseBlockB, Finset.mem_image, Finset.mem_product,
        Finset.mem_range, h2]
      constructor
      · rintro (((⟨⟨r, c⟩, ⟨hr, hc⟩, rfl⟩ | ⟨⟨r, c⟩, ⟨hr, hc⟩, rfl⟩) |
            ⟨⟨r, c⟩, ⟨hr, hc⟩, rfl⟩) | ⟨⟨r, c⟩, ⟨hr, hc⟩, rfl⟩)
        · exact ⟨(r, c), ⟨by omega, by omega⟩, rfl⟩
        · exact ⟨(r, 2 ^ k + c), ⟨by omega, by omega⟩, by congr 1; omega⟩
        · exact ⟨(2 ^ k + r, c), ⟨by omega, by omega⟩, by congr 1; omega⟩
        · exact ⟨(2 ^ k + r, 2 ^ k + c), ⟨by omega, by omega⟩, by congr 1 <;> omega⟩
      · rintro ⟨⟨r, c⟩, ⟨hr, hc⟩, rfl⟩
        by_cases h1 : r < 2 ^ k <;> by_cases h2' : c < 2 ^ k
        · left; left; left; exact ⟨(r, c), ⟨h1, h2'⟩, rfl⟩
        · left; left; right; exact ⟨(r, c - 2 ^ k), ⟨h1, by omega⟩, by congr 1; omega⟩
        · left; right; exact ⟨(r - 2 ^ k, c), ⟨by omega, h2'⟩, by congr 1; omega⟩
        · right; exact ⟨(r - 2 ^ k, c - 2 ^ k), ⟨by omega, by omega⟩, by congr 1 <;> omega⟩
    have hqD : reuseBlockDest out or_ oc (2 ^ k) ∪ reuseBlockDest out or_ (oc + 2 ^ k) (2 ^ k) ∪
        reuseBlockDest out (or_ + 2 ^ k) oc (2 ^ k) ∪
        reuseBlockDest out (or_ + 2 ^ k) (oc + 2 ^ k) (2 ^ k) =
        reuseBlockDest out or_ oc (2 ^ (k + 1)) := by
      ext x
      simp only [Finset.mem_union, reuseBlockDest, Finset.mem_image, Finset.mem_product,
        Finset.mem_range, h2]
      constructor
      · rintro (((⟨⟨r, c⟩, ⟨hr, hc⟩, rfl⟩ | ⟨⟨r, c⟩, ⟨hr, hc⟩, rfl⟩) |
            ⟨⟨r, c⟩, ⟨hr, hc⟩, rfl⟩) | ⟨⟨r, c⟩, ⟨hr, hc⟩, rfl⟩)
        · exact ⟨(r, c), ⟨by omega, by omega⟩, rfl⟩
        · exact ⟨(r, 2 ^ k + c), ⟨by omega, by omega⟩, by rw [Nat.add_assoc]⟩
        · exact ⟨(2 ^ k + r, c), ⟨by omega, by omega⟩, by rw [Nat.add_assoc]⟩
        · exact ⟨(2 ^ k + r, 2 ^ k + c), ⟨by omega, by omega⟩, by rw [Nat.add_assoc, Nat.add_assoc]⟩
      · rintro ⟨⟨r, c⟩, ⟨hr, hc⟩, rfl⟩
        by_cases h1 : r < 2 ^ k <;> by_cases h2' : c < 2 ^ k
        · left; left; left; exact ⟨(r, c), ⟨h1, h2'⟩, rfl⟩
        · left; left; right; exact ⟨(r, c - 2 ^ k), ⟨h1, by omega⟩, by
            have : oc + 2 ^ k + (c - 2 ^ k) = oc + c := by omega
            rw [this]⟩
        · left; right; exact ⟨(r - 2 ^ k, c), ⟨by omega, h2'⟩, by
            have : or_ + 2 ^ k + (r - 2 ^ k) = or_ + r := by omega
            rw [this]⟩
        · right; exact ⟨(r - 2 ^ k, c - 2 ^ k), ⟨by omega, by omega⟩, by
            have h1' : or_ + 2 ^ k + (r - 2 ^ k) = or_ + r := by omega
            have h2'' : oc + 2 ^ k + (c - 2 ^ k) = oc + c := by omega
            rw [h1', h2'']⟩
    have hA_succ : reuseArena (k + 1) =
        reuseBlockDest (some (k, 0)) 0 0 (2 ^ k) ∪ reuseBlockDest (some (k, 1)) 0 0 (2 ^ k) ∪
          reuseArena k := by
      unfold reuseArena; rw [Finset.range_add_one, Finset.biUnion_insert]
    simp only [rmmReuseCall, List.toFinset_append, ih, rmmReuseAddLoop_toFinset]
    rw [← hqA, ← hqB, ← hqD, hA_succ]
    exact rmmReuse_union_step ..

/-- Exact temporary footprint of `rmmReuseTrace k`:
`3 * (#temporaries) = 5 * (2^k)^2 - 2` and `#temporaries < 2 * (2^k)^2` (`main.tex:747-748`). -/
theorem rmmReuseTrace_temp_card (k : ℕ) :
    3 * ((rmmReuseTrace k).toFinset.filter (fun x ↦ isReuseTemp x = true)).card =
      5 * (2 ^ k) ^ 2 - 2 ∧
    ((rmmReuseTrace k).toFinset.filter (fun x ↦ isReuseTemp x = true)).card < 2 * (2 ^ k) ^ 2 := by
  have hfilt : (rmmReuseTrace k).toFinset.filter (fun x ↦ isReuseTemp x = true) =
      reuseBlockDest none 0 0 (2 ^ k) ∪ reuseArena k := by
    unfold rmmReuseTrace
    rw [rmmReuseCall_toFinset_eq]
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨(((hA | hB) | hO) | hAr), hT⟩
      · simp only [reuseBlockA, Finset.mem_image] at hA
        rcases hA with ⟨_, _, rfl⟩; simp [isReuseTemp] at hT
      · simp only [reuseBlockB, Finset.mem_image] at hB
        rcases hB with ⟨_, _, rfl⟩; simp [isReuseTemp] at hT
      · exact Or.inl hO
      · exact Or.inr hAr
    · rintro (hO | hAr)
      · refine ⟨Or.inl (Or.inr hO), ?_⟩
        simp only [reuseBlockDest, Finset.mem_image, rmmReuseDest] at hO
        rcases hO with ⟨_, _, rfl⟩; rfl
      · refine ⟨Or.inr hAr, ?_⟩
        simp only [reuseArena, Finset.mem_biUnion, Finset.mem_union, reuseBlockDest,
          Finset.mem_image, rmmReuseDest] at hAr
        rcases hAr with ⟨_, _, (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩)⟩ <;> rfl
  have hdisj : Disjoint (reuseBlockDest none 0 0 (2 ^ k)) (reuseArena k) := by
    rw [Finset.disjoint_left]
    intro x hO hAr
    simp only [reuseBlockDest, Finset.mem_image, rmmReuseDest] at hO
    simp only [reuseArena, Finset.mem_biUnion, Finset.mem_union, reuseBlockDest,
      Finset.mem_image, rmmReuseDest] at hAr
    rcases hO with ⟨_, _, rfl⟩
    rcases hAr with ⟨_, _, (⟨_, _, hEq⟩ | ⟨_, _, hEq⟩)⟩ <;> exact RmmReuseAddr.noConfusion hEq
  rw [hfilt, Finset.card_union_of_disjoint hdisj, reuseBlockDest_card]
  have ha := reuseArena_card k
  have h1 : 1 ≤ (2 ^ k) ^ 2 := Nat.one_le_pow 2 _ Nat.one_le_two_pow
  constructor <;> omega

/-- Explicit witness for the missing `+ N^2` in the middle equality of `main.tex:747`:
at `N = 2` (`k = 1`), `N^2 + ∑_{i<1} 2*(2^i)^2 = 6 ≠ 2 = (2/3)*(N^2 - 1)`, while `< 2 * N^2 = 8`
holds. -/
theorem line747_missing_n_sq_discrepancy :
    ((rmmReuseTrace 1).toFinset.filter (fun x ↦ isReuseTemp x = true)).card = 6 ∧
    2 * ((2 ^ 1) ^ 2 - 1) / 3 = 2 ∧ (6 : ℕ) < 2 * (2 ^ 1) ^ 2 := by
  have h := (rmmReuseTrace_temp_card 1).1
  norm_num at h
  exact ⟨by omega, by norm_num, by norm_num⟩

private theorem rmmReuseCall_toFinset_card_le (k : ℕ) (out : Option (ℕ × Fin 2))
    (or_ oc ar ac br bc : ℕ) :
    (rmmReuseCall k out or_ oc ar ac br bc).toFinset.card ≤ 4 * (2 ^ k) ^ 2 := by
  rw [rmmReuseCall_toFinset_eq]
  have ha := reuseArena_card k
  calc _ ≤ (reuseBlockA ar ac (2 ^ k)).card + (reuseBlockB br bc (2 ^ k)).card +
        (reuseBlockDest out or_ oc (2 ^ k)).card + (reuseArena k).card := by
        have h1 := Finset.card_union_le
          (reuseBlockA ar ac (2 ^ k) ∪ reuseBlockB br bc (2 ^ k) ∪
            reuseBlockDest out or_ oc (2 ^ k)) (reuseArena k)
        have h2 := Finset.card_union_le
          (reuseBlockA ar ac (2 ^ k) ∪ reuseBlockB br bc (2 ^ k))
          (reuseBlockDest out or_ oc (2 ^ k))
        have h3 := Finset.card_union_le (reuseBlockA ar ac (2 ^ k)) (reuseBlockB br bc (2 ^ k))
        omega
    _ = 3 * (2 ^ k) ^ 2 + (reuseArena k).card := by
        rw [reuseBlockA_card, reuseBlockB_card, reuseBlockDest_card]; ring
    _ ≤ 4 * (2 ^ k) ^ 2 := by omega

/-- Universal trace-append upper bound for Data Movement Distance:
`traceDmd (tr₁ ++ tr₂) ≤
  traceDmd tr₁ + traceDmd tr₂ + tr₂.toFinset.card * √((tr₁ ++ tr₂).toFinset.card)`. -/
theorem traceDmd_append_le {α : Type} [DecidableEq α] (tr₁ tr₂ : List α) :
    traceDmd (tr₁ ++ tr₂) ≤
      traceDmd tr₁ + traceDmd tr₂ +
        (tr₂.toFinset.card : ℝ) * Real.sqrt ((tr₁ ++ tr₂).toFinset.card : ℝ) := by
  rw [traceDmd_append]
  have hcr : dmd (crossReuseMultiset tr₁ tr₂) ≤
      (tr₂.toFinset.card : ℝ) * Real.sqrt ((tr₁ ++ tr₂).toFinset.card : ℝ) := by
    rw [dmd_crossReuseMultiset]
    calc ∑ x ∈ tr₁.toFinset ∩ tr₂.toFinset,
          Real.sqrt ((insert x ((suffixFromLast tr₁ x).toFinset ∪
            (prefixBeforeFirst tr₂ x).toFinset)).card : ℝ)
        ≤ ∑ _x ∈ tr₁.toFinset ∩ tr₂.toFinset, Real.sqrt ((tr₁ ++ tr₂).toFinset.card : ℝ) := by
          apply Finset.sum_le_sum
          intro x hx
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
      _ = ((tr₁.toFinset ∩ tr₂.toFinset).card : ℝ) * Real.sqrt ((tr₁ ++ tr₂).toFinset.card : ℝ)
        := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (tr₂.toFinset.card : ℝ) * Real.sqrt ((tr₁ ++ tr₂).toFinset.card : ℝ) := by
          gcongr
          exact Finset.inter_subset_right
  linarith

private theorem rmmReuseAddLoop_card_le (d : ℕ) (out : Option (ℕ × Fin 2)) (cr cc h : ℕ) :
    (rmmReuseAddLoop d out cr cc h).toFinset.card ≤ 3 * h ^ 2 := by
  rw [rmmReuseAddLoop_toFinset]
  have h1 := Finset.card_union_le
    (reuseBlockDest (some (d, 0)) 0 0 h ∪ reuseBlockDest (some (d, 1)) 0 0 h)
    (reuseBlockDest out cr cc h)
  have h2 := Finset.card_union_le
    (reuseBlockDest (some (d, 0)) 0 0 h) (reuseBlockDest (some (d, 1)) 0 0 h)
  rw [reuseBlockDest_card] at h1
  rw [reuseBlockDest_card, reuseBlockDest_card] at h2
  omega

private theorem rmmReuseAddLoop_dmd_le (d : ℕ) (out : Option (ℕ × Fin 2)) (cr cc h : ℕ) :
    traceDmd (rmmReuseAddLoop d out cr cc h) ≤ 3 * (h : ℝ) ^ 2 * Real.sqrt (3 * (h : ℝ) ^ 2) := by
  rw [traceDmd_eq_sum_range]
  have hlen : (rmmReuseAddLoop d out cr cc h).length = 3 * h ^ 2 := by
    unfold rmmReuseAddLoop
    simp [List.length_flatMap, List.map_const', List.sum_replicate, sq]
    ring
  calc ∑ t ∈ Finset.range (rmmReuseAddLoop d out cr cc h).length, _
      ≤ ∑ _t ∈ Finset.range (rmmReuseAddLoop d out cr cc h).length,
          Real.sqrt (3 * (h : ℝ) ^ 2) := by
        apply Finset.sum_le_sum; intro t _
        cases hp : prevAccess (rmmReuseAddLoop d out cr cc h) t with
        | none => exact Real.sqrt_nonneg _
        | some s =>
          apply Real.sqrt_le_sqrt
          have hsub : (((rmmReuseAddLoop d out cr cc h).drop s).take (t - s + 1)).toFinset ⊆
              (rmmReuseAddLoop d out cr cc h).toFinset := by
            intro x hx
            rw [List.mem_toFinset] at hx ⊢
            exact List.mem_of_mem_drop (List.mem_of_mem_take hx)
          exact_mod_cast (Finset.card_le_card hsub).trans (rmmReuseAddLoop_card_le d out cr cc h)
    _ = 3 * (h : ℝ) ^ 2 * Real.sqrt (3 * (h : ℝ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, hlen, nsmul_eq_mul]; push_cast; ring

/-- Exact `O(N^3 log N)` DMD upper bound for `rmmReuseCall k`:
`traceDmd (rmmReuseCall k ...) ≤ 200 * k * (2^k)^3`. -/
theorem rmmReuseCall_dmd_le (k : ℕ) (out : Option (ℕ × Fin 2)) (or_ oc ar ac br bc : ℕ) :
    traceDmd (rmmReuseCall k out or_ oc ar ac br bc) ≤
      200 * (k : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ 3 := by
  induction k generalizing out or_ oc ar ac br bc with
  | zero =>
    have hnodup : (rmmReuseCall 0 out or_ oc ar ac br bc).Nodup := by
      unfold rmmReuseCall
      cases out <;> simp [rmmReuseDest, List.nodup_cons]
    rw [traceDmd_of_nodup hnodup]
    simp
  | succ k ih =>
    set h := 2 ^ k
    let C0 := rmmReuseCall k (some (k, 0)) 0 0 ar ac br bc
    let C1 := rmmReuseCall k (some (k, 1)) 0 0 ar (ac + h) (br + h) bc
    let A0 := rmmReuseAddLoop k out or_ oc h
    let C2 := rmmReuseCall k (some (k, 0)) 0 0 ar ac br (bc + h)
    let C3 := rmmReuseCall k (some (k, 1)) 0 0 ar (ac + h) (br + h) (bc + h)
    let A1 := rmmReuseAddLoop k out or_ (oc + h) h
    let C4 := rmmReuseCall k (some (k, 0)) 0 0 (ar + h) ac br bc
    let C5 := rmmReuseCall k (some (k, 1)) 0 0 (ar + h) (ac + h) (br + h) bc
    let A2 := rmmReuseAddLoop k out (or_ + h) oc h
    let C6 := rmmReuseCall k (some (k, 0)) 0 0 (ar + h) ac br (bc + h)
    let C7 := rmmReuseCall k (some (k, 1)) 0 0 (ar + h) (ac + h) (br + h) (bc + h)
    let A3 := rmmReuseAddLoop k out (or_ + h) (oc + h) h
    let blocks : List (List RmmReuseAddr) :=
      [C0, C1, A0, C2, C3, A1, C4, C5, A2, C6, C7, A3]
    have hflat : rmmReuseCall (k + 1) out or_ oc ar ac br bc = blocks.flatten := by
      have hdef : rmmReuseCall (k + 1) out or_ oc ar ac br bc =
          C0 ++ C1 ++ A0 ++ C2 ++ C3 ++ A1 ++ C4 ++ C5 ++ A2 ++ C6 ++ C7 ++ A3 := rfl
      rw [hdef]
      simp only [blocks, List.flatten_cons, List.flatten_nil, List.append_assoc, List.append_nil]
    have hF_le : (rmmReuseCall (k + 1) out or_ oc ar ac br bc).toFinset.card ≤ 16 * h ^ 2 := by
      have := rmmReuseCall_toFinset_card_le (k + 1) out or_ oc ar ac br bc
      have h2 : (2 ^ (k + 1)) ^ 2 = 4 * h ^ 2 := by dsimp only [h]; ring
      omega
    have hsqrt_sub : ∀ (P : List RmmReuseAddr),
        P.toFinset ⊆ (rmmReuseCall (k + 1) out or_ oc ar ac br bc).toFinset →
        Real.sqrt (P.toFinset.card : ℝ) ≤ 4 * (h : ℝ) := fun P hsub ↦ by
      rw [Real.sqrt_le_left (by positivity)]
      have hle : P.toFinset.card ≤ 16 * h ^ 2 := (Finset.card_le_card hsub).trans hF_le
      have hleR : (P.toFinset.card : ℝ) ≤ 16 * (h : ℝ) ^ 2 := by exact_mod_cast hle
      nlinarith only [hleR]
    have hflatten_le : ∀ (ls : List (List RmmReuseAddr)),
        ls.flatten.toFinset ⊆ (rmmReuseCall (k + 1) out or_ oc ar ac br bc).toFinset →
        traceDmd ls.flatten ≤
          (ls.map fun b ↦ traceDmd b + (b.toFinset.card : ℝ) * (4 * (h : ℝ))).sum := by
      intro ls
      induction ls with
      | nil =>
        intro _
        rw [List.flatten_nil, traceDmd_nil]; simp
      | cons b rest ihr =>
        intro hsub
        simp only [List.flatten_cons, List.map_cons, List.sum_cons] at hsub ⊢
        have h2 := hsqrt_sub (b ++ rest.flatten) hsub
        have hsub_r : rest.flatten.toFinset ⊆
            (rmmReuseCall (k + 1) out or_ oc ar ac br bc).toFinset := by
          rw [List.toFinset_append] at hsub; exact Finset.subset_union_right.trans hsub
        have h3 := ihr hsub_r
        have hinter : ((b.toFinset ∩ rest.flatten.toFinset).card : ℝ) ≤ (b.toFinset.card : ℝ) := by
          exact_mod_cast Finset.card_le_card
            (Finset.inter_subset_left (s₁ := b.toFinset) (s₂ := rest.flatten.toFinset))
        have hcr' : dmd (crossReuseMultiset b rest.flatten) ≤
            (b.toFinset.card : ℝ) * (4 * (h : ℝ)) := by
          rw [dmd_crossReuseMultiset]
          calc ∑ x ∈ b.toFinset ∩ rest.flatten.toFinset,
                Real.sqrt ((insert x ((suffixFromLast b x).toFinset ∪
                  (prefixBeforeFirst rest.flatten x).toFinset)).card : ℝ)
              ≤ ∑ _x ∈ b.toFinset ∩ rest.flatten.toFinset,
                  Real.sqrt ((b ++ rest.flatten).toFinset.card : ℝ) := by
                apply Finset.sum_le_sum; intro x hx
                apply Real.sqrt_le_sqrt
                exact_mod_cast Finset.card_le_card (by
                  intro y hy
                  rw [List.toFinset_append, Finset.mem_union]
                  rw [Finset.mem_insert, Finset.mem_union] at hy
                  rcases hy with rfl | (hy1 | hy2)
                  · exact Or.inl (Finset.mem_inter.mp hx).1
                  · exact Or.inl (by
                      rw [List.mem_toFinset] at hy1 ⊢
                      rcases suffixFromLast_spec
                        (List.mem_toFinset.mp (Finset.mem_inter.mp hx).1) with ⟨pre, htr1, _⟩
                      rw [htr1]; simp [hy1])
                  · exact Or.inr (by
                      rw [List.mem_toFinset] at hy2 ⊢
                      rcases prefixBeforeFirst_spec
                        (List.mem_toFinset.mp (Finset.mem_inter.mp hx).2) with ⟨suf, htr2, _⟩
                      rw [htr2]; simp [hy2]))
            _ = ((b.toFinset ∩ rest.flatten.toFinset).card : ℝ) *
                  Real.sqrt ((b ++ rest.flatten).toFinset.card : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (b.toFinset.card : ℝ) * (4 * (h : ℝ)) :=
                mul_le_mul hinter h2 (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
        have happ := traceDmd_append b rest.flatten
        linarith only [happ, h3, hcr']
    have hA_le : ∀ (cr cc : ℕ), traceDmd (rmmReuseAddLoop k out cr cc h) ≤ 6 * (h : ℝ) ^ 3 :=
      fun cr cc ↦ by
        have h1 := rmmReuseAddLoop_dmd_le k out cr cc h
        have h2 : Real.sqrt (3 * (h : ℝ) ^ 2) ≤ 2 * (h : ℝ) := by
          rw [Real.sqrt_le_left (by positivity)]
          have hsq : 0 ≤ (h : ℝ) ^ 2 := sq_nonneg _
          linarith only [hsq]
        have h3 : 3 * (h : ℝ) ^ 2 * Real.sqrt (3 * (h : ℝ) ^ 2) ≤
            3 * (h : ℝ) ^ 2 * (2 * (h : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        linarith only [h1, h3]
    have hC_blk : ∀ (out' : Option (ℕ × Fin 2)) (or' oc' ar' ac' br' bc' : ℕ),
        traceDmd (rmmReuseCall k out' or' oc' ar' ac' br' bc') +
          ((rmmReuseCall k out' or' oc' ar' ac' br' bc').toFinset.card : ℝ) * (4 * (h : ℝ)) ≤
        (200 * (k : ℝ) + 16) * (h : ℝ) ^ 3 := fun out' or' oc' ar' ac' br' bc' ↦ by
      have h1 : traceDmd (rmmReuseCall k out' or' oc' ar' ac' br' bc') ≤
          200 * (k : ℝ) * (h : ℝ) ^ 3 := ih out' or' oc' ar' ac' br' bc'
      have h2 : ((rmmReuseCall k out' or' oc' ar' ac' br' bc').toFinset.card : ℝ) ≤
          4 * (h : ℝ) ^ 2 := by
        exact_mod_cast rmmReuseCall_toFinset_card_le k out' or' oc' ar' ac' br' bc'
      have h3 : ((rmmReuseCall k out' or' oc' ar' ac' br' bc').toFinset.card : ℝ) * (4 * (h : ℝ)) ≤
          4 * (h : ℝ) ^ 2 * (4 * (h : ℝ)) := mul_le_mul_of_nonneg_right h2 (by positivity)
      linarith only [h1, h3]
    have hA_blk : ∀ (cr cc : ℕ),
        traceDmd (rmmReuseAddLoop k out cr cc h) +
          ((rmmReuseAddLoop k out cr cc h).toFinset.card : ℝ) * (4 * (h : ℝ)) ≤
        18 * (h : ℝ) ^ 3 := fun cr cc ↦ by
      have h1 := hA_le cr cc
      have h2 : ((rmmReuseAddLoop k out cr cc h).toFinset.card : ℝ) ≤ 3 * (h : ℝ) ^ 2 := by
        exact_mod_cast rmmReuseAddLoop_card_le k out cr cc h
      have h3 : ((rmmReuseAddLoop k out cr cc h).toFinset.card : ℝ) * (4 * (h : ℝ)) ≤
          3 * (h : ℝ) ^ 2 * (4 * (h : ℝ)) := mul_le_mul_of_nonneg_right h2 (by positivity)
      linarith only [h1, h3]
    have hsum := hflatten_le blocks (by rw [← hflat])
    rw [hflat]
    simp only [blocks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
    have h2N : ((2 ^ (k + 1) : ℕ) : ℝ) ^ 3 = 8 * (h : ℝ) ^ 3 := by
      dsimp only [h]; push_cast; rw [pow_succ]; ring
    rw [h2N]
    push_cast
    have hh3_nn : (0 : ℝ) ≤ (h : ℝ) ^ 3 := by positivity
    linarith only [hsum, hh3_nn,
      hC_blk (some (k, 0)) 0 0 ar ac br bc,
      hC_blk (some (k, 1)) 0 0 ar (ac + h) (br + h) bc,
      hA_blk or_ oc,
      hC_blk (some (k, 0)) 0 0 ar ac br (bc + h),
      hC_blk (some (k, 1)) 0 0 ar (ac + h) (br + h) (bc + h),
      hA_blk or_ (oc + h),
      hC_blk (some (k, 0)) 0 0 (ar + h) ac br bc,
      hC_blk (some (k, 1)) 0 0 (ar + h) (ac + h) (br + h) bc,
      hA_blk (or_ + h) oc,
      hC_blk (some (k, 0)) 0 0 (ar + h) ac br (bc + h),
      hC_blk (some (k, 1)) 0 0 (ar + h) (ac + h) (br + h) (bc + h),
      hA_blk (or_ + h) (oc + h)]

/-- Corollary: `traceDmd (rmmReuseTrace k) ≤ 200 * k * (2^k)^3` (`O(N^3 log N)`). -/
theorem rmmReuseTrace_dmd_le (k : ℕ) :
    traceDmd (rmmReuseTrace k) ≤ 200 * (k : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ 3 :=
  rmmReuseCall_dmd_le k none 0 0 0 0 0 0

private theorem nat_add_one_div_pow_tendsto_zero {r : ℝ} (hr : 1 < r) :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / r ^ k) atTop (nhds 0) := by
  have hinv_pos : 0 < r⁻¹ := inv_pos.mpr (by linarith)
  have hinv_lt : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) * (r⁻¹) ^ k) atTop (nhds 0) :=
    tendsto_self_mul_const_pow_of_lt_one hinv_pos.le hinv_lt
  have h2 : Tendsto (fun k : ℕ ↦ (r⁻¹) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hinv_pos.le hinv_lt
  have h3 := h1.add h2
  simp only [add_zero] at h3
  refine h3.congr (fun k ↦ ?_)
  rw [inv_pow, ← div_eq_mul_inv, ← one_div, ← add_div]

/-- **Theorem 5 (RMM with Temporary Reuse DMD Upper Bound, `main.tex:767-772`)**:
`traceDmd (rmmReuseTrace k) < 11.85 * (2^k)^(10/3)` holds for all sufficiently large `k`. -/
theorem theorem5_rmm_reuse_dmd_upper_bound :
    ∀ᶠ k : ℕ in atTop, traceDmd (rmmReuseTrace k) < 11.85 * ((2 ^ k : ℕ) : ℝ) ^ (10 / 3 : ℝ) := by
  have hr : (1 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ) :=
    Real.one_lt_rpow (by norm_num) (by norm_num)
  have hlim := nat_add_one_div_pow_tendsto_zero hr
  have hev : ∀ᶠ k : ℕ in atTop,
      ((k : ℝ) + 1) / ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ k < (11.85 / 200 : ℝ) :=
    hlim.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hev] with k hk
  have hle := rmmReuseTrace_dmd_le k
  have hden_pos : 0 < ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ k := by positivity
  have hk' : (k : ℝ) + 1 < (11.85 / 200 : ℝ) * ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ k :=
    (div_lt_iff₀ hden_pos).mp hk
  have hN3_pos : 0 < ((2 ^ k : ℕ) : ℝ) ^ 3 := by positivity
  have hrpow : ((2 ^ k : ℕ) : ℝ) ^ (10 / 3 : ℝ) =
      ((2 ^ k : ℕ) : ℝ) ^ 3 * ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ k := by
    have h1 : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
    rw [h1, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (k : ℝ) * (10 / 3 : ℝ) = (k : ℝ) * 3 + (1 / 3 : ℝ) * (k : ℝ) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    · rw [mul_comm (k : ℝ) 3, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_natCast, Real.rpow_ofNat, Real.rpow_natCast, ← pow_mul, mul_comm, pow_mul]
    · rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  rw [hrpow]
  nlinarith

end Theorem5

end Papers.arxiv_2203_02536
