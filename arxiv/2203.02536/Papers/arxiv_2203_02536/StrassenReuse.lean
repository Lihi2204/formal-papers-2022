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

public import Papers.arxiv_2203_02536.NaiveMM
public import Papers.arxiv_2203_02536.RmmReuse
public import Papers.arxiv_2203_02536.StrassenDmd
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 7 (Strassen with Temporary Reuse) and Section 5.6 Asymptotic Comparisons

This module formalizes **Theorem 7** (`main.tex` lines 823–856)
and the **Section 5.6 Summary** asymptotic comparisons (`main.tex` lines 857–865) of
`arXiv:2203.02536`.

## Main definitions

* `StrassenReuseAddr`, `strassenReuseCall`, `strassenReuseTrace`: explicit memory access trace
  of `2^k × 2^k` Strassen's algorithm with per-depth 3-slot temporary reuse (Huss-Lederman style).

## Main results

* `strassenReuseTrace_temp_card`: exact temporary footprint `4^k - 1 < N^2` (`main.tex:824`).
* `strassenReuseCall_dmd_le`, `strassenReuseTrace_dmd_le`: exact `O(N^3)` DMD upper bound
  (`≤ 600 * (2^k)^3`).
* `theorem7_strassen_reuse_dmd_upper_bound`: **Theorem 7** (`< 15.36 * N^{3.23}` eventually).
* `theorem7_paper_crossover_gt_323`: documents that the paper's `main.tex:829` capped symbolic
  sum has crossover exponent `log₂ 7 + 4 / log₂ 7 - 1 > 3.23`.
* `rmm_dmd_isLittleO_naive`, `rmmReuse_dmd_isLittleO_rmm`, `strassen_dmd_isLittleO_rmm`,
  `strassenReuse_dmd_isLittleO_strassen`, `strassen_rmm_dmd_gap_lt_time_gap`: Section 5.6
  asymptotic DMD hierarchy and exponent-gap comparison.
-/

public section

namespace Papers.arxiv_2203_02536

open Filter Asymptotics
open scoped Asymptotics

section StrassenReuse

/-- Memory address type for Strassen's algorithm with temporary reuse (`main.tex:824-856`,
Huss-Lederman style): inputs `A`, `B`, root output `Out`, and 3 reusable `2^d × 2^d` scratch
buffers `Tmp d slot r c` per recursion depth `d`, totaling `4^k - 1 < N^2` temporaries. -/
inductive StrassenReuseAddr where
  | A (r c : ℕ) : StrassenReuseAddr
  | B (r c : ℕ) : StrassenReuseAddr
  | Out (r c : ℕ) : StrassenReuseAddr
  | Tmp (depth : ℕ) (slot : Fin 3) (r c : ℕ) : StrassenReuseAddr
  deriving DecidableEq

/-- Predicate selecting reusable scratch addresses (`Tmp`). -/
@[expose] def isStrassenReuseTemp : StrassenReuseAddr → Bool
  | StrassenReuseAddr.Tmp _ _ _ _ => true
  | _ => false

/-- Row-major 2-operand matrix addition/subtraction loop over `StrassenReuseAddr`. -/
@[expose] def sReuseAdd2 (f₁ f₂ out : ℕ → ℕ → StrassenReuseAddr) (h : ℕ) :
    List StrassenReuseAddr :=
  (List.range h).flatMap fun i ↦
    (List.range h).flatMap fun j ↦ [f₁ i j, f₂ i j, out i j]

/-- Row-major in-place accumulation loop `out[i, j] += src[i, j]`
(`read out, read src, write out`). -/
@[expose] def sReuseAccum (src out : ℕ → ℕ → StrassenReuseAddr) (h : ℕ) :
    List StrassenReuseAddr :=
  (List.range h).flatMap fun i ↦
    (List.range h).flatMap fun j ↦ [out i j, src i j, out i j]

/-- Recursive memory access trace of `2^k × 2^k` Strassen with per-depth 3-slot temporary reuse
(Huss-Lederman style, `main.tex:824`). -/
@[expose] def strassenReuseCall : ℕ →
    (ℕ → ℕ → StrassenReuseAddr) → (ℕ → ℕ → StrassenReuseAddr) → (ℕ → ℕ → StrassenReuseAddr) →
    List StrassenReuseAddr
  | 0, inA, inB, out => [inA 0 0, inB 0 0, out 0 0]
  | k + 1, inA, inB, out =>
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
    let T0 := fun i j ↦ StrassenReuseAddr.Tmp k 0 i j
    let T1 := fun i j ↦ StrassenReuseAddr.Tmp k 1 i j
    let T2 := fun i j ↦ StrassenReuseAddr.Tmp k 2 i j
    -- M1 = (A11 + A22)(B11 + B22) -> C11, C22
    sReuseAdd2 A11 A22 T0 h ++ sReuseAdd2 B11 B22 T1 h ++
      strassenReuseCall k T0 T1 T2 ++ sReuseAccum T2 C11 h ++ sReuseAccum T2 C22 h ++
    -- M2 = (A21 + A22) B11 -> C21, C22
    sReuseAdd2 A21 A22 T0 h ++ strassenReuseCall k T0 B11 T2 ++
      sReuseAccum T2 C21 h ++ sReuseAccum T2 C22 h ++
    -- M3 = A11 (B12 - B22) -> C12, C22
    sReuseAdd2 B12 B22 T1 h ++ strassenReuseCall k A11 T1 T2 ++
      sReuseAccum T2 C12 h ++ sReuseAccum T2 C22 h ++
    -- M4 = A22 (B21 - B11) -> C11, C21
    sReuseAdd2 B21 B11 T1 h ++ strassenReuseCall k A22 T1 T2 ++
      sReuseAccum T2 C11 h ++ sReuseAccum T2 C21 h ++
    -- M5 = (A11 + A12) B22 -> C11, C12
    sReuseAdd2 A11 A12 T0 h ++ strassenReuseCall k T0 B22 T2 ++
      sReuseAccum T2 C11 h ++ sReuseAccum T2 C12 h ++
    -- M6 = (A21 - A11)(B11 + B12) -> C22
    sReuseAdd2 A21 A11 T0 h ++ sReuseAdd2 B11 B12 T1 h ++
      strassenReuseCall k T0 T1 T2 ++ sReuseAccum T2 C22 h ++
    -- M7 = (A12 - A22)(B21 + B22) -> C11
    sReuseAdd2 A12 A22 T0 h ++ sReuseAdd2 B21 B22 T1 h ++
      strassenReuseCall k T0 T1 T2 ++ sReuseAccum T2 C11 h

/-- Top-level `2^k × 2^k` Strassen access trace with temporary reuse. -/
@[expose] def strassenReuseTrace (k : ℕ) : List StrassenReuseAddr :=
  strassenReuseCall k StrassenReuseAddr.A StrassenReuseAddr.B StrassenReuseAddr.Out

private def sReuseArena (k : ℕ) : Finset StrassenReuseAddr :=
  (Finset.range k).biUnion fun d ↦
    (Finset.univ : Finset (Fin 3)).biUnion fun s ↦
      strassenMatSet (fun i j ↦ StrassenReuseAddr.Tmp d s i j) (2 ^ d)

private theorem sReuseArena_card (k : ℕ) :
    (sReuseArena k).card = 4 ^ k - 1 := by
  induction k with
  | zero => simp [sReuseArena]
  | succ k ih =>
    unfold sReuseArena at ih ⊢
    rw [Finset.range_add_one, Finset.biUnion_insert]
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin 3)).biUnion fun s ↦
          strassenMatSet (fun i j ↦ StrassenReuseAddr.Tmp k s i j) (2 ^ k))
        ((Finset.range k).biUnion fun d ↦
          (Finset.univ : Finset (Fin 3)).biUnion fun s ↦
            strassenMatSet (fun i j ↦ StrassenReuseAddr.Tmp d s i j) (2 ^ d)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range,
        mem_strassenMatSet] at hx1 hx2
      rcases hx1 with ⟨_, _, _, _, _, rfl⟩; rcases hx2 with ⟨d, hdk, _, _, _, _, _, hEq⟩
      simp only [StrassenReuseAddr.Tmp.injEq] at hEq; omega
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_biUnion, ih]
    · have hs : ∀ s : Fin 3,
          (strassenMatSet (fun i j ↦ StrassenReuseAddr.Tmp k s i j) (2 ^ k)).card = 4 ^ k :=
        fun s ↦ by
          rw [card_strassenMatSet_of_injective _ (fun _ _ _ _ hEq ↦ by
            simp only [StrassenReuseAddr.Tmp.injEq] at hEq; exact ⟨hEq.2.2.1, hEq.2.2.2⟩)]
          rw [sq, ← mul_pow]; norm_num
      simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
      rw [pow_succ]; omega
    · intro s₁ _ s₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x h1 h2
      rcases mem_strassenMatSet.mp h1 with ⟨_, _, _, _, rfl⟩
      rcases mem_strassenMatSet.mp h2 with ⟨_, _, _, _, hEq⟩
      simp only [StrassenReuseAddr.Tmp.injEq] at hEq; exact hne hEq.2.1.symm

private theorem sReuseAdd2_toFinset (f₁ f₂ out : ℕ → ℕ → StrassenReuseAddr) (h : ℕ) :
    (sReuseAdd2 f₁ f₂ out h).toFinset =
      strassenMatSet f₁ h ∪ strassenMatSet f₂ h ∪ strassenMatSet out h := by
  ext x
  simp only [sReuseAdd2, List.mem_toFinset, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, Finset.mem_union, mem_strassenMatSet]
  constructor
  · rintro ⟨i, hi, j, hj, rfl | rfl | rfl⟩
    · left; left; exact ⟨i, hi, j, hj, rfl⟩
    · left; right; exact ⟨i, hi, j, hj, rfl⟩
    · right; exact ⟨i, hi, j, hj, rfl⟩
  · rintro ((⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩) | ⟨i, hi, j, hj, rfl⟩)
    · exact ⟨i, hi, j, hj, Or.inl rfl⟩
    · exact ⟨i, hi, j, hj, Or.inr (Or.inl rfl)⟩
    · exact ⟨i, hi, j, hj, Or.inr (Or.inr rfl)⟩

private theorem sReuseAccum_toFinset (src out : ℕ → ℕ → StrassenReuseAddr) (h : ℕ) :
    (sReuseAccum src out h).toFinset = strassenMatSet src h ∪ strassenMatSet out h := by
  ext x
  simp only [sReuseAccum, List.mem_toFinset, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, Finset.mem_union, mem_strassenMatSet]
  constructor
  · rintro ⟨i, hi, j, hj, rfl | rfl | rfl⟩
    · right; exact ⟨i, hi, j, hj, rfl⟩
    · left; exact ⟨i, hi, j, hj, rfl⟩
    · right; exact ⟨i, hi, j, hj, rfl⟩
  · rintro (⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩)
    · exact ⟨i, hi, j, hj, Or.inr (Or.inl rfl)⟩
    · exact ⟨i, hi, j, hj, Or.inl rfl⟩

private theorem sReuse_union_step {α : Type*} [DecidableEq α]
    (A11 A12 A21 A22 B11 B12 B21 B22 C11 C12 C21 C22 T0 T1 T2 Ar : Finset α) :
    (A11 ∪ A22 ∪ T0) ∪ (B11 ∪ B22 ∪ T1) ∪ (T0 ∪ T1 ∪ T2 ∪ Ar) ∪ (T2 ∪ C11) ∪ (T2 ∪ C22) ∪
    (A21 ∪ A22 ∪ T0) ∪ (T0 ∪ B11 ∪ T2 ∪ Ar) ∪ (T2 ∪ C21) ∪ (T2 ∪ C22) ∪
    (B12 ∪ B22 ∪ T1) ∪ (A11 ∪ T1 ∪ T2 ∪ Ar) ∪ (T2 ∪ C12) ∪ (T2 ∪ C22) ∪
    (B21 ∪ B11 ∪ T1) ∪ (A22 ∪ T1 ∪ T2 ∪ Ar) ∪ (T2 ∪ C11) ∪ (T2 ∪ C21) ∪
    (A11 ∪ A12 ∪ T0) ∪ (T0 ∪ B22 ∪ T2 ∪ Ar) ∪ (T2 ∪ C11) ∪ (T2 ∪ C12) ∪
    (A21 ∪ A11 ∪ T0) ∪ (B11 ∪ B12 ∪ T1) ∪ (T0 ∪ T1 ∪ T2 ∪ Ar) ∪ (T2 ∪ C22) ∪
    (A12 ∪ A22 ∪ T0) ∪ (B21 ∪ B22 ∪ T1) ∪ (T0 ∪ T1 ∪ T2 ∪ Ar) ∪ (T2 ∪ C11) =
    (A11 ∪ A12 ∪ A21 ∪ A22) ∪ (B11 ∪ B12 ∪ B21 ∪ B22) ∪ (C11 ∪ C12 ∪ C21 ∪ C22) ∪
      (T0 ∪ T1 ∪ T2 ∪ Ar) := by
  set R := (A11 ∪ A12 ∪ A21 ∪ A22) ∪ (B11 ∪ B12 ∪ B21 ∪ B22) ∪ (C11 ∪ C12 ∪ C21 ∪ C22) ∪
    (T0 ∪ T1 ∪ T2 ∪ Ar)
  apply Finset.Subset.antisymm
  · have hA11 : A11 ⊆ R := fun x hx ↦ by
      simp only [R, Finset.mem_union]
      exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl hx
    have hA12 : A12 ⊆ R := fun x hx ↦ by
      simp only [R, Finset.mem_union]
      exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr hx
    have hA21 : A21 ⊆ R := fun x hx ↦ by
      simp only [R, Finset.mem_union]
      exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr hx
    have hA22 : A22 ⊆ R := fun x hx ↦ by
      simp only [R, Finset.mem_union]
      exact Or.inl <| Or.inl <| Or.inl <| Or.inr hx
    have hB11 : B11 ⊆ R := fun x hx ↦ by
      simp only [R, Finset.mem_union]
      exact Or.inl <| Or.inl <| Or.inr <| Or.inl <| Or.inl <| Or.inl hx
    have hB12 : B12 ⊆ R := fun x hx ↦ by
      simp only [R, Finset.mem_union]
      exact Or.inl <| Or.inl <| Or.inr <| Or.inl <| Or.inl <| Or.inr hx
    have hB21 : B21 ⊆ R := fun x hx ↦ by
      simp only [R, Finset.mem_union]
      exact Or.inl <| Or.inl <| Or.inr <| Or.inl <| Or.inr hx
    have hB22 : B22 ⊆ R := fun x hx ↦ by
      simp only [R, Finset.mem_union]
      exact Or.inl <| Or.inl <| Or.inr <| Or.inr hx
    have hC11 : C11 ⊆ R := fun x hx ↦ by
      simp only [R, Finset.mem_union]
      exact Or.inl <| Or.inr <| Or.inl <| Or.inl <| Or.inl hx
    have hC12 : C12 ⊆ R := fun x hx ↦ by
      simp only [R, Finset.mem_union]
      exact Or.inl <| Or.inr <| Or.inl <| Or.inl <| Or.inr hx
    have hC21 : C21 ⊆ R := fun x hx ↦ by
      simp only [R, Finset.mem_union]
      exact Or.inl <| Or.inr <| Or.inl <| Or.inr hx
    have hC22 : C22 ⊆ R := fun x hx ↦ by
      simp only [R, Finset.mem_union]
      exact Or.inl <| Or.inr <| Or.inr hx
    have hT0 : T0 ⊆ R := fun x hx ↦ by
      simp only [R, Finset.mem_union]
      exact Or.inr <| Or.inl <| Or.inl <| Or.inl hx
    have hT1 : T1 ⊆ R := fun x hx ↦ by
      simp only [R, Finset.mem_union]
      exact Or.inr <| Or.inl <| Or.inl <| Or.inr hx
    have hT2 : T2 ⊆ R := fun x hx ↦ by
      simp only [R, Finset.mem_union]
      exact Or.inr <| Or.inl <| Or.inr hx
    have hAr : Ar ⊆ R := fun x hx ↦ by
      simp only [R, Finset.mem_union]
      exact Or.inr <| Or.inr hx
    simp only [Finset.union_subset_iff, hA11, hA12, hA21, hA22, hB11, hB12, hB21, hB22,
      hC11, hC12, hC21, hC22, hT0, hT1, hT2, hAr, and_self]
  · intro x hx
    simp only [R, Finset.mem_union] at hx ⊢
    rcases hx with ((((((h | h) | h) | h) | (((h | h) | h) | h)) | (((h | h) | h) | h)) |
      (((h | h) | h) | h))
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
        Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
        Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
        Or.inl <| Or.inl <| Or.inl <| Or.inl h
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inr <| Or.inl <| Or.inl h
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr <|
        Or.inl <| Or.inl h
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inr <| Or.inl <| Or.inr h
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr <| Or.inl <|
        Or.inl h
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr <| Or.inl <|
        Or.inr h
    · exact Or.inl <| Or.inl <| Or.inr <| Or.inl <| Or.inl h
    · exact Or.inl <| Or.inl <| Or.inr <| Or.inl <| Or.inr h
    · exact Or.inr <| Or.inr h
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
        Or.inr <| Or.inr h
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
        Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr <| Or.inr h
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr <| Or.inr h
    · exact Or.inl <| Or.inr <| Or.inl <| Or.inl <| Or.inl h
    · exact Or.inl <| Or.inr <| Or.inl <| Or.inl <| Or.inr h
    · exact Or.inl <| Or.inr <| Or.inl <| Or.inr h
    · exact Or.inl <| Or.inr <| Or.inr h

private theorem sReuseArena_succ (k : ℕ) :
    sReuseArena (k + 1) =
      strassenMatSet (fun i j ↦ StrassenReuseAddr.Tmp k 0 i j) (2 ^ k) ∪
      strassenMatSet (fun i j ↦ StrassenReuseAddr.Tmp k 1 i j) (2 ^ k) ∪
      strassenMatSet (fun i j ↦ StrassenReuseAddr.Tmp k 2 i j) (2 ^ k) ∪ sReuseArena k := by
  unfold sReuseArena; rw [Finset.range_add_one, Finset.biUnion_insert]
  ext x; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨s, hs⟩ | hAr)
    · fin_cases s
      · exact Or.inl (Or.inl (Or.inl hs))
      · exact Or.inl (Or.inl (Or.inr hs))
      · exact Or.inl (Or.inr hs)
    · exact Or.inr hAr
  · rintro (((h0 | h1) | h2') | hAr)
    · exact Or.inl ⟨0, h0⟩
    · exact Or.inl ⟨1, h1⟩
    · exact Or.inl ⟨2, h2'⟩
    · exact Or.inr hAr

private theorem strassenReuseCall_toFinset_eq (k : ℕ)
    (inA inB out : ℕ → ℕ → StrassenReuseAddr) :
    (strassenReuseCall k inA inB out).toFinset =
      strassenMatSet inA (2 ^ k) ∪ strassenMatSet inB (2 ^ k) ∪ strassenMatSet out (2 ^ k) ∪
        sReuseArena k := by
  induction k generalizing inA inB out with
  | zero =>
    have h0 : strassenReuseCall 0 inA inB out = [inA 0 0, inB 0 0, out 0 0] := rfl
    rw [h0]
    ext x
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_union,
      mem_strassenMatSet, pow_zero, Nat.lt_one_iff, sReuseArena, Finset.range_zero,
      Finset.biUnion_empty, Finset.notMem_empty, or_false]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact Or.inl (Or.inl ⟨0, rfl, 0, rfl, rfl⟩)
      · exact Or.inl (Or.inr ⟨0, rfl, 0, rfl, rfl⟩)
      · exact Or.inr ⟨0, rfl, 0, rfl, rfl⟩
    · rintro ((⟨_, rfl, _, rfl, rfl⟩ | ⟨_, rfl, _, rfl, rfl⟩) | ⟨_, rfl, _, rfl, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  | succ k ih =>
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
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
    let T0 := fun i j ↦ StrassenReuseAddr.Tmp k 0 i j
    let T1 := fun i j ↦ StrassenReuseAddr.Tmp k 1 i j
    let T2 := fun i j ↦ StrassenReuseAddr.Tmp k 2 i j
    have hdef : strassenReuseCall (k + 1) inA inB out =
        sReuseAdd2 A11 A22 T0 h ++ sReuseAdd2 B11 B22 T1 h ++
          strassenReuseCall k T0 T1 T2 ++ sReuseAccum T2 C11 h ++ sReuseAccum T2 C22 h ++
        sReuseAdd2 A21 A22 T0 h ++ strassenReuseCall k T0 B11 T2 ++
          sReuseAccum T2 C21 h ++ sReuseAccum T2 C22 h ++
        sReuseAdd2 B12 B22 T1 h ++ strassenReuseCall k A11 T1 T2 ++
          sReuseAccum T2 C12 h ++ sReuseAccum T2 C22 h ++
        sReuseAdd2 B21 B11 T1 h ++ strassenReuseCall k A22 T1 T2 ++
          sReuseAccum T2 C11 h ++ sReuseAccum T2 C21 h ++
        sReuseAdd2 A11 A12 T0 h ++ strassenReuseCall k T0 B22 T2 ++
          sReuseAccum T2 C11 h ++ sReuseAccum T2 C12 h ++
        sReuseAdd2 A21 A11 T0 h ++ sReuseAdd2 B11 B12 T1 h ++
          strassenReuseCall k T0 T1 T2 ++ sReuseAccum T2 C22 h ++
        sReuseAdd2 A12 A22 T0 h ++ sReuseAdd2 B21 B22 T1 h ++
          strassenReuseCall k T0 T1 T2 ++ sReuseAccum T2 C11 h := rfl
    rw [hdef]
    simp only [List.toFinset_append, ih, sReuseAdd2_toFinset, sReuseAccum_toFinset]
    rw [h2, ← strassenMatSet_quadrants inA, ← strassenMatSet_quadrants inB,
      ← strassenMatSet_quadrants out, sReuseArena_succ]
    exact sReuse_union_step ..

/-- Exact temporary footprint of `strassenReuseTrace k`: `4^k - 1 < (2^k)^2` (`main.tex:824`). -/
theorem strassenReuseTrace_temp_card (k : ℕ) :
    ((strassenReuseTrace k).toFinset.filter (fun x ↦ isStrassenReuseTemp x = true)).card =
      4 ^ k - 1 ∧
    ((strassenReuseTrace k).toFinset.filter (fun x ↦ isStrassenReuseTemp x = true)).card <
      (2 ^ k) ^ 2 := by
  have hfilt : (strassenReuseTrace k).toFinset.filter (fun x ↦ isStrassenReuseTemp x = true) =
      sReuseArena k := by
    unfold strassenReuseTrace
    rw [strassenReuseCall_toFinset_eq]
    ext x; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨(((hA | hB) | hO) | hAr), hT⟩
      · rcases mem_strassenMatSet.mp hA with ⟨_, _, _, _, rfl⟩
        simp [isStrassenReuseTemp] at hT
      · rcases mem_strassenMatSet.mp hB with ⟨_, _, _, _, rfl⟩
        simp [isStrassenReuseTemp] at hT
      · rcases mem_strassenMatSet.mp hO with ⟨_, _, _, _, rfl⟩
        simp [isStrassenReuseTemp] at hT
      · exact hAr
    · intro hAr
      refine ⟨Or.inr hAr, ?_⟩
      simp only [sReuseArena, Finset.mem_biUnion, Finset.mem_univ, true_and,
        mem_strassenMatSet] at hAr
      rcases hAr with ⟨_, _, _, _, _, _, _, rfl⟩; rfl
  rw [hfilt, sReuseArena_card]
  have h4eq : (2 ^ k) ^ 2 = 4 ^ k := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]; congr 1; ring
  have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
  omega

private theorem strassenReuseCall_card_le (k : ℕ) (inA inB out : ℕ → ℕ → StrassenReuseAddr) :
    (strassenReuseCall k inA inB out).toFinset.card ≤ 4 * (2 ^ k) ^ 2 := by
  rw [strassenReuseCall_toFinset_eq]
  have h1 := Finset.card_union_le
    (strassenMatSet inA (2 ^ k) ∪ strassenMatSet inB (2 ^ k) ∪ strassenMatSet out (2 ^ k))
    (sReuseArena k)
  have h2 := Finset.card_union_le
    (strassenMatSet inA (2 ^ k) ∪ strassenMatSet inB (2 ^ k)) (strassenMatSet out (2 ^ k))
  have h3 := Finset.card_union_le (strassenMatSet inA (2 ^ k)) (strassenMatSet inB (2 ^ k))
  have := strassenMatSet_card_le inA (2 ^ k); have := strassenMatSet_card_le inB (2 ^ k)
  have := strassenMatSet_card_le out (2 ^ k); have := sReuseArena_card k
  have h4eq : (2 ^ k) ^ 2 = 4 ^ k := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]; congr 1; ring
  omega

/-- Exact `O(N^3)` DMD upper bound for `strassenReuseCall k`:
`traceDmd (strassenReuseCall k ...) ≤ 600 * (2^k)^3`. -/
theorem strassenReuseCall_dmd_le (k : ℕ) (inA inB out : ℕ → ℕ → StrassenReuseAddr) :
    traceDmd (strassenReuseCall k inA inB out) ≤ 600 * ((2 ^ k : ℕ) : ℝ) ^ 3 := by
  induction k generalizing inA inB out with
  | zero =>
    have h1 := list_dmd_le_length_mul_sqrt (strassenReuseCall 0 inA inB out)
    have hlen : (strassenReuseCall 0 inA inB out).length = 3 := rfl
    have hcard : (strassenReuseCall 0 inA inB out).toFinset.card ≤ 3 :=
      (List.toFinset_card_le _).trans (by rw [hlen])
    have hsq : Real.sqrt ((strassenReuseCall 0 inA inB out).toFinset.card : ℝ) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have : ((strassenReuseCall 0 inA inB out).toFinset.card : ℝ) ≤ 3 := by exact_mod_cast hcard
      linarith
    rw [hlen] at h1
    push_cast at h1
    simp only [pow_zero, Nat.cast_one, one_pow, mul_one]
    linarith only [h1, hsq]
  | succ k ih =>
    set h := 2 ^ k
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
    let T0 := fun i j ↦ StrassenReuseAddr.Tmp k 0 i j
    let T1 := fun i j ↦ StrassenReuseAddr.Tmp k 1 i j
    let T2 := fun i j ↦ StrassenReuseAddr.Tmp k 2 i j
    have hF_le : (strassenReuseCall (k + 1) inA inB out).toFinset.card ≤ 16 * h ^ 2 := by
      have := strassenReuseCall_card_le (k + 1) inA inB out
      have h2 : (2 ^ (k + 1)) ^ 2 = 4 * h ^ 2 := by dsimp only [h]; ring
      omega
    have hsqrt_sub : ∀ (P : List StrassenReuseAddr),
        P.toFinset ⊆ (strassenReuseCall (k + 1) inA inB out).toFinset →
        Real.sqrt (P.toFinset.card : ℝ) ≤ 4 * (h : ℝ) := fun P hsub ↦ by
      rw [Real.sqrt_le_left (by positivity)]
      have hle : (P.toFinset.card : ℝ) ≤ 16 * (h : ℝ) ^ 2 := by
        exact_mod_cast (Finset.card_le_card hsub).trans hF_le
      linarith only [hle]
    have hadd2_card : ∀ f₁ f₂ out', (sReuseAdd2 f₁ f₂ out' h).toFinset.card ≤ 3 * h ^ 2 := by
      intro f₁ f₂ out'; rw [sReuseAdd2_toFinset]
      have h1 := Finset.card_union_le (strassenMatSet f₁ h ∪ strassenMatSet f₂ h)
        (strassenMatSet out' h)
      have h2 := Finset.card_union_le (strassenMatSet f₁ h) (strassenMatSet f₂ h)
      have := strassenMatSet_card_le f₁ h; have := strassenMatSet_card_le f₂ h
      have := strassenMatSet_card_le out' h
      omega
    have hacc_card : ∀ src out', (sReuseAccum src out' h).toFinset.card ≤ 2 * h ^ 2 := by
      intro src out'; rw [sReuseAccum_toFinset]
      have h1 := Finset.card_union_le (strassenMatSet src h) (strassenMatSet out' h)
      have := strassenMatSet_card_le src h; have := strassenMatSet_card_le out' h
      omega
    have hadd2_dmd : ∀ f₁ f₂ out', traceDmd (sReuseAdd2 f₁ f₂ out' h) ≤ 6 * (h : ℝ) ^ 3 :=
      fun f₁ f₂ out' ↦ by
        have h1 := list_dmd_le_length_mul_sqrt (sReuseAdd2 f₁ f₂ out' h)
        have hlen : (sReuseAdd2 f₁ f₂ out' h).length = 3 * h ^ 2 := by
          unfold sReuseAdd2
          simp [List.length_flatMap, List.map_const', List.sum_replicate, sq]; ring
        have hsq : Real.sqrt ((sReuseAdd2 f₁ f₂ out' h).toFinset.card : ℝ) ≤ 2 * (h : ℝ) := by
          rw [Real.sqrt_le_left (by positivity)]
          have hle : ((sReuseAdd2 f₁ f₂ out' h).toFinset.card : ℝ) ≤ 3 * (h : ℝ) ^ 2 := by
            exact_mod_cast hadd2_card f₁ f₂ out'
          have hsq0 : 0 ≤ (h : ℝ) ^ 2 := sq_nonneg _
          linarith only [hle, hsq0]
        rw [hlen] at h1; push_cast at h1
        have hm := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 3 * (h : ℝ) ^ 2 by positivity)
        linarith only [h1, hm]
    have hacc_dmd : ∀ src out', traceDmd (sReuseAccum src out' h) ≤ 6 * (h : ℝ) ^ 3 :=
      fun src out' ↦ by
        have h1 := list_dmd_le_length_mul_sqrt (sReuseAccum src out' h)
        have hlen : (sReuseAccum src out' h).length = 3 * h ^ 2 := by
          unfold sReuseAccum
          simp [List.length_flatMap, List.map_const', List.sum_replicate, sq]; ring
        have hsq : Real.sqrt ((sReuseAccum src out' h).toFinset.card : ℝ) ≤ 2 * (h : ℝ) := by
          rw [Real.sqrt_le_left (by positivity)]
          have hle : ((sReuseAccum src out' h).toFinset.card : ℝ) ≤ 2 * (h : ℝ) ^ 2 := by
            exact_mod_cast hacc_card src out'
          have hsq0 : 0 ≤ (h : ℝ) ^ 2 := sq_nonneg _
          linarith only [hle, hsq0]
        rw [hlen] at h1; push_cast at h1
        have hm := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 3 * (h : ℝ) ^ 2 by positivity)
        linarith only [h1, hm]
    let blocks : List (List StrassenReuseAddr) :=
      [sReuseAdd2 A11 A22 T0 h, sReuseAdd2 B11 B22 T1 h, strassenReuseCall k T0 T1 T2,
       sReuseAccum T2 C11 h, sReuseAccum T2 C22 h,
       sReuseAdd2 A21 A22 T0 h, strassenReuseCall k T0 B11 T2,
       sReuseAccum T2 C21 h, sReuseAccum T2 C22 h,
       sReuseAdd2 B12 B22 T1 h, strassenReuseCall k A11 T1 T2,
       sReuseAccum T2 C12 h, sReuseAccum T2 C22 h,
       sReuseAdd2 B21 B11 T1 h, strassenReuseCall k A22 T1 T2,
       sReuseAccum T2 C11 h, sReuseAccum T2 C21 h,
       sReuseAdd2 A11 A12 T0 h, strassenReuseCall k T0 B22 T2,
       sReuseAccum T2 C11 h, sReuseAccum T2 C12 h,
       sReuseAdd2 A21 A11 T0 h, sReuseAdd2 B11 B12 T1 h, strassenReuseCall k T0 T1 T2,
       sReuseAccum T2 C22 h,
       sReuseAdd2 A12 A22 T0 h, sReuseAdd2 B21 B22 T1 h, strassenReuseCall k T0 T1 T2,
       sReuseAccum T2 C11 h]
    have hflat : strassenReuseCall (k + 1) inA inB out = blocks.flatten := by
      have hdef : strassenReuseCall (k + 1) inA inB out =
          sReuseAdd2 A11 A22 T0 h ++ sReuseAdd2 B11 B22 T1 h ++
            strassenReuseCall k T0 T1 T2 ++ sReuseAccum T2 C11 h ++ sReuseAccum T2 C22 h ++
          sReuseAdd2 A21 A22 T0 h ++ strassenReuseCall k T0 B11 T2 ++
            sReuseAccum T2 C21 h ++ sReuseAccum T2 C22 h ++
          sReuseAdd2 B12 B22 T1 h ++ strassenReuseCall k A11 T1 T2 ++
            sReuseAccum T2 C12 h ++ sReuseAccum T2 C22 h ++
          sReuseAdd2 B21 B11 T1 h ++ strassenReuseCall k A22 T1 T2 ++
            sReuseAccum T2 C11 h ++ sReuseAccum T2 C21 h ++
          sReuseAdd2 A11 A12 T0 h ++ strassenReuseCall k T0 B22 T2 ++
            sReuseAccum T2 C11 h ++ sReuseAccum T2 C12 h ++
          sReuseAdd2 A21 A11 T0 h ++ sReuseAdd2 B11 B12 T1 h ++
            strassenReuseCall k T0 T1 T2 ++ sReuseAccum T2 C22 h ++
          sReuseAdd2 A12 A22 T0 h ++ sReuseAdd2 B21 B22 T1 h ++
            strassenReuseCall k T0 T1 T2 ++ sReuseAccum T2 C11 h := rfl
      rw [hdef]
      simp only [blocks, List.flatten_cons, List.flatten_nil, List.append_assoc, List.append_nil]
    have hflatten_le : ∀ (ls : List (List StrassenReuseAddr)),
        ls.flatten.toFinset ⊆ (strassenReuseCall (k + 1) inA inB out).toFinset →
        traceDmd ls.flatten ≤
          (ls.map fun b ↦ traceDmd b + (b.toFinset.card : ℝ) * (4 * (h : ℝ))).sum := by
      intro ls
      induction ls with
      | nil =>
        intro _; rw [List.flatten_nil, traceDmd_nil]; simp
      | cons b rest ihr =>
        intro hsub
        simp only [List.flatten_cons, List.map_cons, List.sum_cons] at hsub ⊢
        have h1 := traceDmd_append_inter_le b rest.flatten
        have h2 := hsqrt_sub (b ++ rest.flatten) hsub
        have hsub_r : rest.flatten.toFinset ⊆
            (strassenReuseCall (k + 1) inA inB out).toFinset := by
          rw [List.toFinset_append] at hsub; exact Finset.subset_union_right.trans hsub
        have h3 := ihr hsub_r
        have hinter : ((b.toFinset ∩ rest.flatten.toFinset).card : ℝ) ≤ (b.toFinset.card : ℝ) := by
          exact_mod_cast Finset.card_le_card
            (Finset.inter_subset_left (s₁ := b.toFinset) (s₂ := rest.flatten.toFinset))
        have hcr : ((b.toFinset ∩ rest.flatten.toFinset).card : ℝ) *
            Real.sqrt ((b ++ rest.flatten).toFinset.card : ℝ) ≤
            (b.toFinset.card : ℝ) * (4 * (h : ℝ)) :=
          mul_le_mul hinter h2 (Real.sqrt_nonneg _) (by positivity)
        linarith only [h1, h3, hcr]
    have hrec_blk : ∀ (fA fB fO : ℕ → ℕ → StrassenReuseAddr),
        traceDmd (strassenReuseCall k fA fB fO) +
          ((strassenReuseCall k fA fB fO).toFinset.card : ℝ) * (4 * (h : ℝ)) ≤
        616 * (h : ℝ) ^ 3 := fun fA fB fO ↦ by
      have h1 : traceDmd (strassenReuseCall k fA fB fO) ≤ 600 * (h : ℝ) ^ 3 := ih fA fB fO
      have h2 : ((strassenReuseCall k fA fB fO).toFinset.card : ℝ) ≤ 4 * (h : ℝ) ^ 2 := by
        exact_mod_cast strassenReuseCall_card_le k fA fB fO
      have h3 : ((strassenReuseCall k fA fB fO).toFinset.card : ℝ) * (4 * (h : ℝ)) ≤
          4 * (h : ℝ) ^ 2 * (4 * (h : ℝ)) := mul_le_mul_of_nonneg_right h2 (by positivity)
      linarith only [h1, h3]
    have hadd2_blk : ∀ f₁ f₂ out',
        traceDmd (sReuseAdd2 f₁ f₂ out' h) +
          ((sReuseAdd2 f₁ f₂ out' h).toFinset.card : ℝ) * (4 * (h : ℝ)) ≤
        18 * (h : ℝ) ^ 3 := fun f₁ f₂ out' ↦ by
      have h1 := hadd2_dmd f₁ f₂ out'
      have h2 : ((sReuseAdd2 f₁ f₂ out' h).toFinset.card : ℝ) ≤ 3 * (h : ℝ) ^ 2 := by
        exact_mod_cast hadd2_card f₁ f₂ out'
      have h3 : ((sReuseAdd2 f₁ f₂ out' h).toFinset.card : ℝ) * (4 * (h : ℝ)) ≤
          3 * (h : ℝ) ^ 2 * (4 * (h : ℝ)) := mul_le_mul_of_nonneg_right h2 (by positivity)
      linarith only [h1, h3]
    have hacc_blk : ∀ src out',
        traceDmd (sReuseAccum src out' h) +
          ((sReuseAccum src out' h).toFinset.card : ℝ) * (4 * (h : ℝ)) ≤
        14 * (h : ℝ) ^ 3 := fun src out' ↦ by
      have h1 := hacc_dmd src out'
      have h2 : ((sReuseAccum src out' h).toFinset.card : ℝ) ≤ 2 * (h : ℝ) ^ 2 := by
        exact_mod_cast hacc_card src out'
      have h3 : ((sReuseAccum src out' h).toFinset.card : ℝ) * (4 * (h : ℝ)) ≤
          2 * (h : ℝ) ^ 2 * (4 * (h : ℝ)) := mul_le_mul_of_nonneg_right h2 (by positivity)
      linarith only [h1, h3]
    have hsum := hflatten_le blocks (by rw [← hflat])
    rw [hflat]
    simp only [blocks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
    have h2pow : ((2 ^ (k + 1) : ℕ) : ℝ) ^ 3 = 8 * (h : ℝ) ^ 3 := by
      dsimp only [h]; push_cast; rw [pow_succ]; ring
    rw [h2pow]
    linarith only [hsum, hadd2_blk A11 A22 T0, hadd2_blk B11 B22 T1, hrec_blk T0 T1 T2,
      hacc_blk T2 C11, hacc_blk T2 C22,
      hadd2_blk A21 A22 T0, hrec_blk T0 B11 T2, hacc_blk T2 C21, hacc_blk T2 C22,
      hadd2_blk B12 B22 T1, hrec_blk A11 T1 T2, hacc_blk T2 C12, hacc_blk T2 C22,
      hadd2_blk B21 B11 T1, hrec_blk A22 T1 T2, hacc_blk T2 C11, hacc_blk T2 C21,
      hadd2_blk A11 A12 T0, hrec_blk T0 B22 T2, hacc_blk T2 C11, hacc_blk T2 C12,
      hadd2_blk A21 A11 T0, hadd2_blk B11 B12 T1, hrec_blk T0 T1 T2, hacc_blk T2 C22,
      hadd2_blk A12 A22 T0, hadd2_blk B21 B22 T1, hrec_blk T0 T1 T2, hacc_blk T2 C11,
      show (0 : ℝ) ≤ (h : ℝ) ^ 3 by positivity]

/-- Top-level `O(N^3)` DMD upper bound for `strassenReuseTrace k`. -/
theorem strassenReuseTrace_dmd_le (k : ℕ) :
    traceDmd (strassenReuseTrace k) ≤ 600 * ((2 ^ k : ℕ) : ℝ) ^ 3 :=
  strassenReuseCall_dmd_le k StrassenReuseAddr.A StrassenReuseAddr.B StrassenReuseAddr.Out

/-- **Theorem 7 (`main.tex:851-856`)**: `strassenReuseTrace k` satisfies the paper's claimed
asymptotic upper bound `< 15.36 * N^{3.23}` for all sufficiently large `k`. -/
theorem theorem7_strassen_reuse_dmd_upper_bound :
    ∀ᶠ k : ℕ in atTop,
      traceDmd (strassenReuseTrace k) < 15.36 * ((2 ^ k : ℕ) : ℝ) ^ (3.23 : ℝ) := by
  have hb_gt : (1 : ℝ) < (2 : ℝ) ^ (0.23 : ℝ) :=
    Real.one_lt_rpow (by norm_num) (by norm_num)
  have hlim : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ (0.23 : ℝ)) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hb_gt
  have hev : ∀ᶠ k : ℕ in atTop, (600 / 15.36 : ℝ) < ((2 : ℝ) ^ (0.23 : ℝ)) ^ k :=
    hlim.eventually (eventually_gt_atTop _)
  filter_upwards [hev] with k hk
  have hle := strassenReuseTrace_dmd_le k
  have h2pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hrpow : ((2 ^ k : ℕ) : ℝ) ^ (3.23 : ℝ) =
      ((2 ^ k : ℕ) : ℝ) ^ 3 * ((2 : ℝ) ^ (0.23 : ℝ)) ^ k := by
    rw [show (3.23 : ℝ) = (3 : ℝ) + 0.23 by norm_num, Real.rpow_add h2pos, Real.rpow_ofNat]
    congr 1
    push_cast
    rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
      mul_comm (k : ℝ) (0.23 : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
  rw [hrpow]
  have h1 : 600 < 15.36 * ((2 : ℝ) ^ (0.23 : ℝ)) ^ k := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 15.36)] at hk; linarith
  have h3pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) ^ 3 := by positivity
  nlinarith

/-- Note on the paper's `main.tex:829` symbolic sum crossover exponent:
`ω + 4 / ω - 1 ≈ 3.232184 > 3.23` where `ω = log₂ 7` (the paper rounds down to `3.23` in
Theorem 7, while `strassenReuseTrace k` actually satisfies `O(N^3) < 15.36 * N^{3.23}`). -/
theorem theorem7_paper_crossover_gt_323 :
    let ω : ℝ := Real.log 7 / Real.log 2
    (3.23 : ℝ) < ω + 4 / ω - 1 := by
  intro ω
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : ((2 : ℝ) ^ (87 : ℕ)) < ((7 : ℝ) ^ (31 : ℕ)) := by norm_num
  have hlog : Real.log ((2 : ℝ) ^ (87 : ℕ)) < Real.log ((7 : ℝ) ^ (31 : ℕ)) :=
    Real.log_lt_log (by positivity) hpow
  simp only [Real.log_pow] at hlog
  have hω_gt : (87 / 31 : ℝ) < ω := by
    dsimp only [ω]
    rw [div_lt_div_iff₀ (by norm_num) hlog2]
    norm_num at hlog ⊢; linarith
  have hω_pos : 0 < ω := by linarith
  have hmono : (87 / 31 : ℝ) + 4 / (87 / 31 : ℝ) - 1 < ω + 4 / ω - 1 := by
    have hdiff : (ω + 4 / ω - 1) - ((87 / 31 : ℝ) + 4 / (87 / 31 : ℝ) - 1) =
        (ω - 87 / 31) * (ω * (87 / 31) - 4) / (ω * (87 / 31)) := by
      field_simp; ring
    have hnum_pos : 0 < (ω - 87 / 31) * (ω * (87 / 31) - 4) := by nlinarith
    have hden_pos : 0 < ω * (87 / 31) := by positivity
    linarith [div_pos hnum_pos hden_pos]
  linarith [show (3.23 : ℝ) < (87 / 31 : ℝ) + 4 / (87 / 31 : ℝ) - 1 by norm_num]

end StrassenReuse

/-! ### Section 5.6 Summary: Asymptotic DMD Comparisons Across Matrix Multiplication Variants -/

section Section56Comparisons

private theorem rmm_dmd_bounds_eventually :
    ∀ᶠ k : ℕ in atTop,
      8 * (8 * Real.sqrt 2) ^ k ≤ traceDmd (rmmTrace k) ∧
      traceDmd (rmmTrace k) ≤ 9 * (8 * Real.sqrt 2) ^ k := by
  have hEq := rmm_traceDmd_isEquivalent
  have hC := rmmDmdConst_bounds
  have h001 := (Asymptotics.isLittleO_iff.mp hEq) (by norm_num : (0 : ℝ) < 1 / 100)
  filter_upwards [h001] with k hk
  have hrpow : ((2 ^ k : ℕ) : ℝ) ^ (7 / 2 : ℝ) = (8 * Real.sqrt 2) ^ k := by
    have h1 : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
    rw [h1, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
      show (k : ℝ) * (7 / 2 : ℝ) = (7 / 2 : ℝ) * (k : ℝ) by ring,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
    congr 1
    rw [show (7 / 2 : ℝ) = (3 : ℝ) + (1 / 2 : ℝ) by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_ofNat, ← Real.sqrt_eq_rpow]
    norm_num
  have hCpos : 0 < rmmDmdConst := by linarith [hC.1]
  simp only [Pi.sub_apply] at hk
  rw [hrpow, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ rmmDmdConst * (8 * Real.sqrt 2) ^ k),
    abs_le] at hk
  have hpos : (0 : ℝ) ≤ (8 * Real.sqrt 2) ^ k := by positivity
  constructor <;> nlinarith

/-- **Section 5.6 Comparison 1**: RMM (`Θ(N^{3.5})`) has strictly smaller asymptotic DMD than
Naive MM (`Θ(N^4)`), even though both have `Θ(N^3)` time complexity (`main.tex:861`). -/
theorem rmm_dmd_isLittleO_naive :
    (fun k : ℕ ↦ traceDmd (rmmTrace k)) =o[atTop]
      (fun k : ℕ ↦ traceDmd (naiveMMTraceAB (2 ^ k))) := by
  have ht2 : Tendsto (fun k : ℕ ↦ 2 ^ k) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ hn.trans Nat.lt_two_pow_self.le⟩
  have hNaive := naiveMM_traceDmd_isEquivalent.comp_tendsto ht2
  have hN_half := (Asymptotics.isLittleO_iff.mp hNaive) (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hr : (8 * Real.sqrt 2 / 16 : ℝ) < 1 := by
    rw [div_lt_one (by norm_num)]
    have : Real.sqrt 2 < (1.5 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hlim : Tendsto (fun k : ℕ ↦ (8 * Real.sqrt 2 / 16 : ℝ) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr
  have hev := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < c / 18 by positivity))
  filter_upwards [rmm_dmd_bounds_eventually, hN_half, hev] with k hR hN hk
  rw [Real.norm_of_nonneg (show 0 ≤ traceDmd _ from dmd_nonneg _),
    Real.norm_of_nonneg (show 0 ≤ traceDmd _ from dmd_nonneg _)]
  have h16 : ((2 ^ k : ℕ) : ℝ) ^ 4 = (16 : ℝ) ^ k := by
    push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  simp only [Function.comp_apply, Pi.sub_apply] at hN
  rw [h16, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 16 ^ k),
    abs_le] at hN
  have h16pos : (0 : ℝ) < (16 : ℝ) ^ k := by positivity
  rw [div_pow, div_lt_iff₀ h16pos] at hk
  nlinarith [hR.2, hN.1]

/-- **Section 5.6 Comparison 2**: Adding temporary reuse strictly reduces RMM's asymptotic DMD
(`O(N^3 log N) = o(N^{3.5})`, `main.tex:861-862`). -/
theorem rmmReuse_dmd_isLittleO_rmm :
    (fun k : ℕ ↦ traceDmd (rmmReuseTrace k)) =o[atTop]
      (fun k : ℕ ↦ traceDmd (rmmTrace k)) := by
  have hk_le : ∀ k : ℕ, (k : ℝ) ≤ 4 * (5 / 4 : ℝ) ^ k := by
    intro k; induction k with
    | zero => norm_num
    | succ k ih =>
      have h1 : (1 : ℝ) ≤ (5 / 4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      push_cast; rw [pow_succ]; linarith
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hr : (5 / (4 * Real.sqrt 2) : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]
    have : (1.4 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hlim : Tendsto (fun k : ℕ ↦ (5 / (4 * Real.sqrt 2) : ℝ) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr
  have hev := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < c / 100 by positivity))
  filter_upwards [rmm_dmd_bounds_eventually, hev] with k hR hk
  rw [Real.norm_of_nonneg (show 0 ≤ traceDmd _ from dmd_nonneg _),
    Real.norm_of_nonneg (show 0 ≤ traceDmd _ from dmd_nonneg _)]
  have hU := rmmReuseTrace_dmd_le k
  have h8 : ((2 ^ k : ℕ) : ℝ) ^ 3 = (8 : ℝ) ^ k := by
    push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h8] at hU
  have hlin : 200 * (k : ℝ) ≤ 800 * (5 / 4 : ℝ) ^ k := by linarith [hk_le k]
  have hprod : (5 / 4 : ℝ) ^ k * (8 : ℝ) ^ k =
    (5 / (4 * Real.sqrt 2)) ^ k * (8 * Real.sqrt 2) ^ k := by
    rw [← mul_pow, ← mul_pow]; congr 1
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp
  have hpos : (0 : ℝ) ≤ (8 * Real.sqrt 2) ^ k := by positivity
  have hstep : traceDmd (rmmReuseTrace k) ≤
      800 * (5 / (4 * Real.sqrt 2)) ^ k * (8 * Real.sqrt 2) ^ k := by
    calc traceDmd (rmmReuseTrace k) ≤ 200 * (k : ℝ) * (8 : ℝ) ^ k := hU
      _ ≤ (800 * (5 / 4 : ℝ) ^ k) * (8 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hlin (by positivity)
      _ = 800 * ((5 / 4 : ℝ) ^ k * (8 : ℝ) ^ k) := by ring
      _ = 800 * (5 / (4 * Real.sqrt 2)) ^ k * (8 * Real.sqrt 2) ^ k := by rw [hprod]; ring
  nlinarith [hR.1]

/-- **Section 5.6 Comparison 3**: Strassen without reuse (`O(N^{2 + log₂(7)/2})`) has strictly
smaller asymptotic DMD than RMM without reuse (`Θ(N^{3.5})`). -/
theorem strassen_dmd_isLittleO_rmm :
    (fun k : ℕ ↦ traceDmd (strassenTrace k)) =o[atTop]
      (fun k : ℕ ↦ traceDmd (rmmTrace k)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hr : (4 * Real.sqrt 7 / (8 * Real.sqrt 2) : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]
    have h7 : Real.sqrt 7 < (2.65 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h2 : (1.41 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hlim : Tendsto (fun k : ℕ ↦ (4 * Real.sqrt 7 / (8 * Real.sqrt 2) : ℝ) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr
  have hev := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < c / 63 by positivity))
  filter_upwards [rmm_dmd_bounds_eventually, hev] with k hR hk
  rw [Real.norm_of_nonneg (show 0 ≤ traceDmd _ from dmd_nonneg _),
    Real.norm_of_nonneg (show 0 ≤ traceDmd _ from dmd_nonneg _)]
  have hS := strassenTrace_dmd_le k
  rw [strassen_rpow_eq, ← mul_pow] at hS
  have hden : (0 : ℝ) < (8 * Real.sqrt 2) ^ k := by positivity
  rw [div_pow, div_lt_iff₀ hden] at hk
  nlinarith [hR.1]

/-- **Section 5.6 Comparison 4**: Adding temporary reuse strictly reduces Strassen's asymptotic
DMD (`O(N^3) = o(N^{2 + log₂(7)/2})`, `main.tex:861-862`). -/
theorem strassenReuse_dmd_isLittleO_strassen :
    (fun k : ℕ ↦ traceDmd (strassenReuseTrace k)) =o[atTop]
      (fun k : ℕ ↦ traceDmd (strassenTrace k)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hr : (8 / (4 * Real.sqrt 7) : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]
    have : (2.6 : ℝ) < Real.sqrt 7 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hlim : Tendsto (fun k : ℕ ↦ (8 / (4 * Real.sqrt 7) : ℝ) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr
  have hev := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < c / 93 by positivity))
  filter_upwards [theorem6_strassen_eventually_gt_6_51, hev] with k hS hk
  rw [Real.norm_of_nonneg (show 0 ≤ traceDmd _ from dmd_nonneg _),
    Real.norm_of_nonneg (show 0 ≤ traceDmd _ from dmd_nonneg _)]
  have hSR := strassenReuseTrace_dmd_le k
  have h8 : ((2 ^ k : ℕ) : ℝ) ^ 3 = (8 : ℝ) ^ k := by
    push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h8] at hSR
  rw [strassen_rpow_eq, ← mul_pow] at hS
  have hden : (0 : ℝ) < (4 * Real.sqrt 7) ^ k := by positivity
  rw [div_pow, div_lt_iff₀ hden] at hk
  nlinarith

/-- **Section 5.6 Observation 3 (`main.tex:863`)**: the DMD exponent gap between RMM (`3.5`) and
Strassen (`2 + log₂(7)/2`) is strictly half of the time-complexity exponent gap (`3 - log₂ 7`). -/
theorem strassen_rmm_dmd_gap_lt_time_gap :
    let ω : ℝ := Real.log 7 / Real.log 2
    (3.5 - (2 + ω / 2) = (3 - ω) / 2) ∧ (3.5 - (2 + ω / 2) < 3 - ω) := by
  intro ω
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hω_lt3 : ω < 3 := by
    dsimp only [ω]
    rw [div_lt_iff₀ hlog2]
    have hpow : (7 : ℝ) < (2 : ℝ) ^ (3 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by norm_num) hpow
    simp only [Real.log_pow] at hlog
    norm_num at hlog ⊢; linarith
  exact ⟨by ring, by linarith⟩

end Section56Comparisons

end Papers.arxiv_2203_02536
