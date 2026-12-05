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

public import Papers.arxiv_2203_02536.StrassenDefs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 6: Strassen's Algorithm DMD Lower Bound, Refutation, and Repaired Upper Bound

This module proves **Theorem 6** of `arXiv:2203.02536` (`main.tex`
lines 805–821):

* `theorem6_strassen_literal_6_51_false`: public disproof of the paper's literal
  `< 6.51 * N^{2 + log₂(7)/2}` upper bound on `strassenTrace k` (the post-call reads of `M₁..M₆`
  alone contribute `> 7.19 * N^{2 + log₂(7)/2}`).
* `strassenCall_dmd_le`, `strassenTrace_dmd_le`: sound repaired `O(N^{2 + log₂(7)/2})` upper bound
  on `strassenTrace k` (`≤ 500 * (2^k)^{2 + log₂(7)/2}`).
-/

public section

namespace Papers.arxiv_2203_02536

open Filter

section StrassenNaive

/-- Recursive lower bound on `traceDmd (strassenCall k ...)` from the 6 post-call reads of
`M₁..M₆` alone. -/
private theorem strassenCall_dmd_ge (k : ℕ) (path : List (Fin 7))
    (inA inB out : ℕ → ℕ → StrassenAddr)
    (hA : strassenNoSubTemp path inA) (hB : strassenNoSubTemp path inB)
      (hO : strassenNoSubTemp path out) :
    (1 + Real.sqrt 2 + Real.sqrt 3 + 2 + Real.sqrt 5 + Real.sqrt 6) *
      ∑ j ∈ Finset.range k,
        (7 : ℝ) ^ (k - 1 - j) * (4 : ℝ) ^ j * Real.sqrt (strassenTempCount j : ℝ) ≤
      traceDmd (strassenCall k path inA inB out) := by
  induction k generalizing path inA inB out with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
    exact dmd_nonneg _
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
    let M (q : Fin 7) := fun i j ↦ StrassenAddr.Temp path ⟨q.1, by omega⟩ i j
    let S (t : Fin 10) := fun i j ↦ StrassenAddr.Temp path ⟨7 + t.1, by omega⟩ i j
    let P0 := strassenAdd2 A11 A22 (S 0) h ++ strassenAdd2 B11 B22 (S 1) h
    let C0 := strassenCall k (path ++ [0]) (S 0) (S 1) (M 0)
    let P1 := strassenAdd2 A21 A22 (S 2) h
    let C1 := strassenCall k (path ++ [1]) (S 2) B11 (M 1)
    let P2 := strassenAdd2 B12 B22 (S 3) h
    let C2 := strassenCall k (path ++ [2]) A11 (S 3) (M 2)
    let P3 := strassenAdd2 B21 B11 (S 4) h
    let C3 := strassenCall k (path ++ [3]) A22 (S 4) (M 3)
    let P4 := strassenAdd2 A11 A12 (S 5) h
    let C4 := strassenCall k (path ++ [4]) (S 5) B22 (M 4)
    let P5 := strassenAdd2 A21 A11 (S 6) h ++ strassenAdd2 B11 B12 (S 7) h
    let C5 := strassenCall k (path ++ [5]) (S 6) (S 7) (M 5)
    let P6 := strassenAdd2 A12 A22 (S 8) h ++ strassenAdd2 B21 B22 (S 9) h
    let C6 := strassenCall k (path ++ [6]) (S 8) (S 9) (M 6)
    let Pre := P0 ++ C0 ++ P1 ++ C1 ++ P2 ++ C2 ++ P3 ++ C3 ++ P4 ++ C4 ++ P5 ++ C5 ++ P6 ++ C6
    let Post := strassenAdd4 (M 0) (M 3) (M 4) (M 6) C11 h ++
      strassenAdd2 (M 2) (M 4) C12 h ++ strassenAdd2 (M 1) (M 3) C21 h ++
      strassenAdd4 (M 0) (M 1) (M 2) (M 5) C22 h
    have hsplit : strassenCall (k + 1) path inA inB out = Pre ++ Post := by
      have hdef : strassenCall (k + 1) path inA inB out =
          strassenAdd2 A11 A22 (S 0) h ++ strassenAdd2 B11 B22 (S 1) h ++ C0 ++
          P1 ++ C1 ++ P2 ++ C2 ++ P3 ++ C3 ++ P4 ++ C4 ++
          strassenAdd2 A21 A11 (S 6) h ++ strassenAdd2 B11 B12 (S 7) h ++ C5 ++
          strassenAdd2 A12 A22 (S 8) h ++ strassenAdd2 B21 B22 (S 9) h ++ C6 ++
          strassenAdd4 (M 0) (M 3) (M 4) (M 6) C11 h ++
          strassenAdd2 (M 2) (M 4) C12 h ++
          strassenAdd2 (M 1) (M 3) C21 h ++
          strassenAdd4 (M 0) (M 1) (M 2) (M 5) C22 h := rfl
      rw [hdef]
      dsimp only [Pre, Post, P0, P5, P6]
      simp only [List.append_assoc]
    have hge_app : ∀ (u v : List StrassenAddr), traceDmd u + traceDmd v ≤ traceDmd (u ++ v) := by
      intro u v; rw [traceDmd_append]
      linarith [dmd_nonneg (crossReuseMultiset u v)]
    have hPre_ge :
        traceDmd C0 + traceDmd C1 + traceDmd C2 + traceDmd C3 + traceDmd C4 + traceDmd C5 +
          traceDmd C6 ≤ traceDmd Pre := by
      have hnn : ∀ (u : List StrassenAddr), 0 ≤ traceDmd u := fun u ↦ dmd_nonneg _
      have step : ∀ (u p c : List StrassenAddr),
          traceDmd u + traceDmd c ≤ traceDmd (u ++ p ++ c) := fun u p c ↦ by
        have h1 := hge_app (u ++ p) c
        have h2 := hge_app u p
        have h3 := hnn p
        linarith only [h1, h2, h3]
      have s0 : traceDmd C0 ≤ traceDmd (P0 ++ C0) := by linarith only [hge_app P0 C0, hnn P0]
      have s1 := step (P0 ++ C0) P1 C1
      have s2 := step (P0 ++ C0 ++ P1 ++ C1) P2 C2
      have s3 := step (P0 ++ C0 ++ P1 ++ C1 ++ P2 ++ C2) P3 C3
      have s4 := step (P0 ++ C0 ++ P1 ++ C1 ++ P2 ++ C2 ++ P3 ++ C3) P4 C4
      have s5 := step (P0 ++ C0 ++ P1 ++ C1 ++ P2 ++ C2 ++ P3 ++ C3 ++ P4 ++ C4) P5 C5
      have s6 := step (P0 ++ C0 ++ P1 ++ C1 ++ P2 ++ C2 ++ P3 ++ C3 ++ P4 ++ C4 ++ P5 ++ C5) P6 C6
      dsimp only [Pre]
      linarith only [s0, s1, s2, s3, s4, s5, s6]
    have hnoA : ∀ (q : Fin 7) (dr dc : ℕ), strassenNoSubTemp (path ++ [q]) (fun i j ↦ inA (i +
      dr) (j + dc)) :=
      fun q dr dc ↦ strassenNoSubTemp_child_of_parent hA q dr dc
    have hnoB : ∀ (q : Fin 7) (dr dc : ℕ), strassenNoSubTemp (path ++ [q]) (fun i j ↦ inB (i +
      dr) (j + dc)) :=
      fun q dr dc ↦ strassenNoSubTemp_child_of_parent hB q dr dc
    have hc0 := ih (path ++ [0]) (S 0) (S 1) (M 0)
      (strassenNoSubTemp_child_tag path 0 _) (strassenNoSubTemp_child_tag path 0 _)
        (strassenNoSubTemp_child_tag path 0 _)
    have hc1 := ih (path ++ [1]) (S 2) B11 (M 1)
      (strassenNoSubTemp_child_tag path 1 _) (by simpa [B11] using hnoB 1 0 0)
        (strassenNoSubTemp_child_tag path 1 _)
    have hc2 := ih (path ++ [2]) A11 (S 3) (M 2)
      (by simpa [A11] using hnoA 2 0 0) (strassenNoSubTemp_child_tag path 2 _)
        (strassenNoSubTemp_child_tag path 2 _)
    have hc3 := ih (path ++ [3]) A22 (S 4) (M 3)
      (by simpa [A22] using hnoA 3 h h) (strassenNoSubTemp_child_tag path 3 _)
        (strassenNoSubTemp_child_tag path 3 _)
    have hc4 := ih (path ++ [4]) (S 5) B22 (M 4)
      (strassenNoSubTemp_child_tag path 4 _) (by simpa [B22] using hnoB 4 h h)
        (strassenNoSubTemp_child_tag path 4 _)
    have hc5 := ih (path ++ [5]) (S 6) (S 7) (M 5)
      (strassenNoSubTemp_child_tag path 5 _) (strassenNoSubTemp_child_tag path 5 _)
        (strassenNoSubTemp_child_tag path 5 _)
    have hc6 := ih (path ++ [6]) (S 8) (S 9) (M 6)
      (strassenNoSubTemp_child_tag path 6 _) (strassenNoSubTemp_child_tag path 6 _)
        (strassenNoSubTemp_child_tag path 6 _)
    -- Helper: none of parent's A, B, or S_t equals M_q
    have hA_ne_M : ∀ (q : Fin 7) (r c i j : ℕ), inA i j ≠ M q r c := fun q r c i j hEq ↦
      hA i j path ⟨q.1, by omega⟩ r c hEq (List.prefix_refl path)
    have hB_ne_M : ∀ (q : Fin 7) (r c i j : ℕ), inB i j ≠ M q r c := fun q r c i j hEq ↦
      hB i j path ⟨q.1, by omega⟩ r c hEq (List.prefix_refl path)
    have hS_ne_M : ∀ (q : Fin 7) (t : Fin 10) (r c i j : ℕ), S t i j ≠ M q r c :=
      fun q t r c i j hEq ↦ by
        simp only [S, M, StrassenAddr.Temp.injEq, Fin.mk.injEq] at hEq; omega
    have hM_ne_M : ∀ {q₁ q₂ : Fin 7}, q₁ ≠ q₂ → ∀ r c i j, M q₁ i j ≠ M q₂ r c :=
      fun hne r c i j hEq ↦ by
        simp only [M, StrassenAddr.Temp.injEq, Fin.mk.injEq] at hEq
        exact hne (Fin.ext hEq.2.1)
    -- Lower bound on crossReuseMultiset Pre Post from M_0..M_5
    have hM_set_card : ∀ (q : Fin 7), (strassenMatSet (M q) h).card = 4 ^ k := fun q ↦ by
      rw [card_strassenMatSet_of_injective _ (fun _ _ _ _ hEq ↦ by
        simp only [M, StrassenAddr.Temp.injEq] at hEq; exact ⟨hEq.2.2.1, hEq.2.2.2⟩)]
      change (2 ^ k) ^ 2 = 4 ^ k
      rw [sq, ← mul_pow]; norm_num
    have hM_disj : ∀ {q₁ q₂ : Fin 7}, q₁ ≠ q₂ →
      Disjoint (strassenMatSet (M q₁) h) (strassenMatSet (M q₂) h) :=
      fun hne ↦ Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        rcases mem_strassenMatSet.mp h1 with ⟨r₁, _, c₁, _, rfl⟩
        rcases mem_strassenMatSet.mp h2 with ⟨r₂, _, c₂, _, hEq⟩
        exact hM_ne_M hne r₂ c₂ r₁ c₁ hEq.symm
    have hsub_disj_card : ∀ (m : ℕ) (qs : Finset (Fin 7)), qs.card = m →
        (qs.biUnion fun q ↦ strassenTempSet k (path ++ [q])).card = m * strassenTempCount k := by
      intro m qs hcard
      rw [Finset.card_biUnion (fun q₁ _ q₂ _ hne ↦ strassenTempSet_disjoint_siblings hne)]
      simp [strassenTempSet_card, hcard]
    -- Helper: if `x ∈ M q` is absent from tail `T`, then `T.toFinset ⊆ (suffixFromLast (U ++ T)
    -- x).toFinset`
    have hsuf_contains : ∀ (U T : List StrassenAddr) (x : StrassenAddr),
        x ∉ T → T.toFinset ⊆ (suffixFromLast (U ++ T) x).toFinset := fun U T x hxT ↦ by
      rw [suffixFromLast_append_of_notMem_right hxT, List.toFinset_append]
      exact Finset.subset_union_right
    have hM_not_P : ∀ (q : Fin 7) (r c : ℕ),
        M q r c ∉ P1 ∧ M q r c ∉ P2 ∧ M q r c ∉ P3 ∧ M q r c ∉ P4 ∧ M q r c ∉ P5 ∧
          M q r c ∉ P6 := fun q r c ↦ by
      refine ⟨not_mem_strassenAdd2_of_ne (fun i j ↦ hA_ne_M q r c _ _)
          (fun i j ↦ hA_ne_M q r c _ _) (fun i j ↦ hS_ne_M q 2 r c i j),
        not_mem_strassenAdd2_of_ne (fun i j ↦ hB_ne_M q r c _ _)
          (fun i j ↦ hB_ne_M q r c _ _) (fun i j ↦ hS_ne_M q 3 r c i j),
        not_mem_strassenAdd2_of_ne (fun i j ↦ hB_ne_M q r c _ _)
          (fun i j ↦ hB_ne_M q r c _ _) (fun i j ↦ hS_ne_M q 4 r c i j),
        not_mem_strassenAdd2_of_ne (fun i j ↦ hA_ne_M q r c _ _)
          (fun i j ↦ hA_ne_M q r c _ _) (fun i j ↦ hS_ne_M q 5 r c i j), ?_, ?_⟩
      · simp only [P5, List.mem_append, not_or]
        exact ⟨not_mem_strassenAdd2_of_ne (fun i j ↦ hA_ne_M q r c _ _)
            (fun i j ↦ hA_ne_M q r c _ _) (fun i j ↦ hS_ne_M q 6 r c i j),
          not_mem_strassenAdd2_of_ne (fun i j ↦ hB_ne_M q r c _ _)
            (fun i j ↦ hB_ne_M q r c _ _) (fun i j ↦ hS_ne_M q 7 r c i j)⟩
      · simp only [P6, List.mem_append, not_or]
        exact ⟨not_mem_strassenAdd2_of_ne (fun i j ↦ hA_ne_M q r c _ _)
            (fun i j ↦ hA_ne_M q r c _ _) (fun i j ↦ hS_ne_M q 8 r c i j),
          not_mem_strassenAdd2_of_ne (fun i j ↦ hB_ne_M q r c _ _)
            (fun i j ↦ hB_ne_M q r c _ _) (fun i j ↦ hS_ne_M q 9 r c i j)⟩
    have hM_not_C : ∀ {q₁ q₂ : Fin 7}, q₁ ≠ q₂ → ∀ r c,
        M q₁ r c ∉ (match q₂ with
          | 0 => C0 | 1 => C1 | 2 => C2 | 3 => C3 | 4 => C4 | 5 => C5 | 6 => C6) := by
      intro q₁ q₂ hne r c
      fin_cases q₂
      · exact not_mem_strassenCall_of_ne (fun i j ↦ hS_ne_M q₁ 0 r c i j)
          (fun i j ↦ hS_ne_M q₁ 1 r c i j) (fun i j ↦ hM_ne_M hne.symm r c i j)
      · exact not_mem_strassenCall_of_ne (fun i j ↦ hS_ne_M q₁ 2 r c i j)
          (fun i j ↦ hB_ne_M q₁ r c _ _) (fun i j ↦ hM_ne_M hne.symm r c i j)
      · exact not_mem_strassenCall_of_ne (fun i j ↦ hA_ne_M q₁ r c _ _)
          (fun i j ↦ hS_ne_M q₁ 3 r c i j) (fun i j ↦ hM_ne_M hne.symm r c i j)
      · exact not_mem_strassenCall_of_ne (fun i j ↦ hA_ne_M q₁ r c _ _)
          (fun i j ↦ hS_ne_M q₁ 4 r c i j) (fun i j ↦ hM_ne_M hne.symm r c i j)
      · exact not_mem_strassenCall_of_ne (fun i j ↦ hS_ne_M q₁ 5 r c i j)
          (fun i j ↦ hB_ne_M q₁ r c _ _) (fun i j ↦ hM_ne_M hne.symm r c i j)
      · exact not_mem_strassenCall_of_ne (fun i j ↦ hS_ne_M q₁ 6 r c i j)
          (fun i j ↦ hS_ne_M q₁ 7 r c i j) (fun i j ↦ hM_ne_M hne.symm r c i j)
      · exact not_mem_strassenCall_of_ne (fun i j ↦ hS_ne_M q₁ 8 r c i j)
          (fun i j ↦ hS_ne_M q₁ 9 r c i j) (fun i j ↦ hM_ne_M hne.symm r c i j)
    -- Lower bound on dmd (crossReuseMultiset Pre Post)
    have hcross_ge :
        (1 + Real.sqrt 2 + Real.sqrt 3 + 2 + Real.sqrt 5 + Real.sqrt 6) *
          (4 : ℝ) ^ k * Real.sqrt (strassenTempCount k : ℝ) ≤
        dmd (crossReuseMultiset Pre Post) := by
      rw [dmd_crossReuseMultiset]
      let U := strassenMatSet (M 0) h ∪ strassenMatSet (M 1) h ∪ strassenMatSet (M 2) h ∪
        strassenMatSet (M 3) h ∪ strassenMatSet (M 4) h ∪ strassenMatSet (M 5) h
      have hU_sub : U ⊆ Pre.toFinset ∩ Post.toFinset := by
        intro x hx
        rw [Finset.mem_inter]
        have hC_in : ∀ (q : Fin 7) (fA fB : ℕ → ℕ → StrassenAddr),
            strassenMatSet (M q) h ⊆ (strassenCall k (path ++ [q]) fA fB (M q)).toFinset :=
          fun q fA fB ↦ by
            dsimp only [h]; rw [strassenCall_toFinset_eq]
            exact Finset.subset_union_right.trans Finset.subset_union_left
        have hPre_in : ∀ q : Fin 7, strassenMatSet (M q) h ⊆ Pre.toFinset := fun q ↦ by
          dsimp only [Pre]
          simp only [List.toFinset_append]
          fin_cases q
          · exact (hC_in 0 _ _).trans fun y hy ↦ by
              simp only [Finset.mem_union]
              exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
                Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr hy
          · exact (hC_in 1 _ _).trans fun y hy ↦ by
              simp only [Finset.mem_union]
              exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
                Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr hy
          · exact (hC_in 2 _ _).trans fun y hy ↦ by
              simp only [Finset.mem_union]
              exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
                Or.inl <| Or.inl <| Or.inr hy
          · exact (hC_in 3 _ _).trans fun y hy ↦ by
              simp only [Finset.mem_union]
              exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr hy
          · exact (hC_in 4 _ _).trans fun y hy ↦ by
              simp only [Finset.mem_union]
              exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr hy
          · exact (hC_in 5 _ _).trans fun y hy ↦ by
              simp only [Finset.mem_union]
              exact Or.inl <| Or.inl <| Or.inr hy
          · exact (hC_in 6 _ _).trans fun y hy ↦ by
              simp only [Finset.mem_union]; exact Or.inr hy
        have hPost_in : U ⊆ Post.toFinset := by
          dsimp only [U, Post]
          simp only [List.toFinset_append, strassenAdd4_toFinset, strassenAdd2_toFinset]
          intro y hy; simp only [Finset.mem_union] at hy ⊢
          rcases hy with ((((h0 | h1) | h2) | h3) | h4) | h5
          · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl h0
          · exact Or.inl <| Or.inr <| Or.inl <| Or.inl h1
          · exact Or.inl <| Or.inl <| Or.inr <| Or.inl <| Or.inl h2
          · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr h3
          · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr h4
          · exact Or.inr <| Or.inl <| Or.inr h5
        refine ⟨?_, hPost_in hx⟩
        dsimp only [U] at hx; simp only [Finset.mem_union] at hx
        rcases hx with ((((h0 | h1) | h2) | h3) | h4) | h5
        · exact hPre_in 0 h0
        · exact hPre_in 1 h1
        · exact hPre_in 2 h2
        · exact hPre_in 3 h3
        · exact hPre_in 4 h4
        · exact hPre_in 5 h5
      have hsum_sub :
          ∑ x ∈ U, Real.sqrt ((insert x ((suffixFromLast Pre x).toFinset ∪
            (prefixBeforeFirst Post x).toFinset)).card : ℝ) ≤
          ∑ x ∈ Pre.toFinset ∩ Post.toFinset,
            Real.sqrt ((insert x ((suffixFromLast Pre x).toFinset ∪
            (prefixBeforeFirst Post x).toFinset)).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hU_sub (fun _ _ _ ↦ Real.sqrt_nonneg _)
      have hU_sum :
          ∑ x ∈ U, Real.sqrt ((insert x ((suffixFromLast Pre x).toFinset ∪
            (prefixBeforeFirst Post x).toFinset)).card : ℝ) =
          (∑ x ∈ strassenMatSet (M 0) h, Real.sqrt ((insert x ((suffixFromLast Pre x).toFinset ∪
            (prefixBeforeFirst Post x).toFinset)).card : ℝ)) +
          (∑ x ∈ strassenMatSet (M 1) h, Real.sqrt ((insert x ((suffixFromLast Pre x).toFinset ∪
            (prefixBeforeFirst Post x).toFinset)).card : ℝ)) +
          (∑ x ∈ strassenMatSet (M 2) h, Real.sqrt ((insert x ((suffixFromLast Pre x).toFinset ∪
            (prefixBeforeFirst Post x).toFinset)).card : ℝ)) +
          (∑ x ∈ strassenMatSet (M 3) h, Real.sqrt ((insert x ((suffixFromLast Pre x).toFinset ∪
            (prefixBeforeFirst Post x).toFinset)).card : ℝ)) +
          (∑ x ∈ strassenMatSet (M 4) h, Real.sqrt ((insert x ((suffixFromLast Pre x).toFinset ∪
            (prefixBeforeFirst Post x).toFinset)).card : ℝ)) +
          (∑ x ∈ strassenMatSet (M 5) h, Real.sqrt ((insert x ((suffixFromLast Pre x).toFinset ∪
            (prefixBeforeFirst Post x).toFinset)).card : ℝ)) := by
        dsimp only [U]
        repeat rw [Finset.sum_union (by
          try simp only [Finset.disjoint_union_left]
          repeat (first | refine ⟨?_, ?_⟩ | exact hM_disj (by decide)))]
      have hblock_ge : ∀ (q : Fin 7) (m : ℕ) (qs : Finset (Fin 7)),
          qs.card = m →
          (∀ x ∈ strassenMatSet (M q) h,
            (qs.biUnion fun r ↦ strassenTempSet k (path ++ [r])) ⊆
              (suffixFromLast Pre x).toFinset) →
          Real.sqrt (m : ℝ) * (4 : ℝ) ^ k * Real.sqrt (strassenTempCount k : ℝ) ≤
            ∑ x ∈ strassenMatSet (M q) h, Real.sqrt ((insert x ((suffixFromLast Pre x).toFinset ∪
              (prefixBeforeFirst Post x).toFinset)).card : ℝ) := by
        intro q m qs hcard hsub
        calc Real.sqrt (m : ℝ) * (4 : ℝ) ^ k * Real.sqrt (strassenTempCount k : ℝ)
            = ∑ _x ∈ strassenMatSet (M q) h, Real.sqrt ((m * strassenTempCount k : ℕ) : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, hM_set_card q, Nat.cast_mul,
                Real.sqrt_mul (Nat.cast_nonneg _)]; push_cast; ring
          _ ≤ ∑ x ∈ strassenMatSet (M q) h, Real.sqrt ((insert x ((suffixFromLast Pre x).toFinset ∪
                (prefixBeforeFirst Post x).toFinset)).card : ℝ) := by
              apply Finset.sum_le_sum; intro x hx
              apply Real.sqrt_le_sqrt
              rw [← hsub_disj_card m qs hcard]
              exact_mod_cast Finset.card_le_card ((hsub x hx).trans
                (Finset.subset_union_left.trans (Finset.subset_insert x _)))
      have hC_sub_temp : ∀ (q : Fin 7),
          strassenTempSet k (path ++ [q]) ⊆
            (match q with
              | 0 => C0 | 1 => C1 | 2 => C2 | 3 => C3 | 4 => C4 | 5 => C5 | 6 => C6).toFinset := by
        intro q; fin_cases q <;>
          (dsimp only [C0, C1, C2, C3, C4, C5, C6]; rw [strassenCall_toFinset_eq];
            exact Finset.subset_union_right)
      have hb0 := hblock_ge 0 6 {1, 2, 3, 4, 5, 6} (by decide) (fun x hx ↦ by
        rcases mem_strassenMatSet.mp hx with ⟨r, _, c, _, rfl⟩
        have hP := hM_not_P 0 r c
        have hPre_eq : Pre = (P0 ++ C0) ++ (P1 ++ C1 ++ P2 ++ C2 ++ P3 ++ C3 ++ P4 ++ C4 ++
            P5 ++ C5 ++ P6 ++ C6) := by dsimp only [Pre]; simp only [List.append_assoc]
        rw [hPre_eq]
        refine Finset.Subset.trans ?_ (hsuf_contains _ _ _ (by
          simp only [List.mem_append, not_or]
          exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hP.1, hM_not_C (q₂ := 1) (by decide) r c⟩, hP.2.1⟩,
            hM_not_C (q₂ := 2) (by decide) r c⟩, hP.2.2.1⟩,
            hM_not_C (q₂ := 3) (by decide) r c⟩, hP.2.2.2.1⟩,
            hM_not_C (q₂ := 4) (by decide) r c⟩, hP.2.2.2.2.1⟩,
            hM_not_C (q₂ := 5) (by decide) r c⟩, hP.2.2.2.2.2⟩,
            hM_not_C (q₂ := 6) (by decide) r c⟩))
        intro y hy
        simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hy
        simp only [List.toFinset_append, Finset.mem_union]
        rcases hy with ⟨q, rfl | rfl | rfl | rfl | rfl | rfl, hyq⟩
        · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
            Or.inl <| Or.inl <| Or.inr (hC_sub_temp 1 hyq)
        · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
            Or.inr (hC_sub_temp 2 hyq)
        · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
            Or.inr (hC_sub_temp 3 hyq)
        · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr (hC_sub_temp 4 hyq)
        · exact Or.inl <| Or.inl <| Or.inr (hC_sub_temp 5 hyq)
        · exact Or.inr (hC_sub_temp 6 hyq))
      have hb1 := hblock_ge 1 5 {2, 3, 4, 5, 6} (by decide) (fun x hx ↦ by
        rcases mem_strassenMatSet.mp hx with ⟨r, _, c, _, rfl⟩
        have hP := hM_not_P 1 r c
        have hPre_eq : Pre = (P0 ++ C0 ++ P1 ++ C1) ++ (P2 ++ C2 ++ P3 ++ C3 ++ P4 ++ C4 ++
            P5 ++ C5 ++ P6 ++ C6) := by dsimp only [Pre]; simp only [List.append_assoc]
        rw [hPre_eq]
        refine Finset.Subset.trans ?_ (hsuf_contains _ _ _ (by
          simp only [List.mem_append, not_or]
          exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hP.2.1, hM_not_C (q₂ := 2) (by decide) r c⟩, hP.2.2.1⟩,
            hM_not_C (q₂ := 3) (by decide) r c⟩, hP.2.2.2.1⟩,
            hM_not_C (q₂ := 4) (by decide) r c⟩, hP.2.2.2.2.1⟩,
            hM_not_C (q₂ := 5) (by decide) r c⟩, hP.2.2.2.2.2⟩,
            hM_not_C (q₂ := 6) (by decide) r c⟩))
        intro y hy
        simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hy
        simp only [List.toFinset_append, Finset.mem_union]
        rcases hy with ⟨q, rfl | rfl | rfl | rfl | rfl, hyq⟩
        · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
            Or.inr (hC_sub_temp 2 hyq)
        · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
            Or.inr (hC_sub_temp 3 hyq)
        · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr (hC_sub_temp 4 hyq)
        · exact Or.inl <| Or.inl <| Or.inr (hC_sub_temp 5 hyq)
        · exact Or.inr (hC_sub_temp 6 hyq))
      have hb2 := hblock_ge 2 4 {3, 4, 5, 6} (by decide) (fun x hx ↦ by
        rcases mem_strassenMatSet.mp hx with ⟨r, _, c, _, rfl⟩
        have hP := hM_not_P 2 r c
        have hPre_eq : Pre = (P0 ++ C0 ++ P1 ++ C1 ++ P2 ++ C2) ++
            (P3 ++ C3 ++ P4 ++ C4 ++ P5 ++ C5 ++ P6 ++ C6) := by
          dsimp only [Pre]; simp only [List.append_assoc]
        rw [hPre_eq]
        refine Finset.Subset.trans ?_ (hsuf_contains _ _ _ (by
          simp only [List.mem_append, not_or]
          exact ⟨⟨⟨⟨⟨⟨⟨hP.2.2.1, hM_not_C (q₂ := 3) (by decide) r c⟩, hP.2.2.2.1⟩,
            hM_not_C (q₂ := 4) (by decide) r c⟩, hP.2.2.2.2.1⟩,
            hM_not_C (q₂ := 5) (by decide) r c⟩, hP.2.2.2.2.2⟩,
            hM_not_C (q₂ := 6) (by decide) r c⟩))
        intro y hy
        simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hy
        simp only [List.toFinset_append, Finset.mem_union]
        rcases hy with ⟨q, rfl | rfl | rfl | rfl, hyq⟩
        · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
            Or.inr (hC_sub_temp 3 hyq)
        · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr (hC_sub_temp 4 hyq)
        · exact Or.inl <| Or.inl <| Or.inr (hC_sub_temp 5 hyq)
        · exact Or.inr (hC_sub_temp 6 hyq))
      have hb3 := hblock_ge 3 3 {4, 5, 6} (by decide) (fun x hx ↦ by
        rcases mem_strassenMatSet.mp hx with ⟨r, _, c, _, rfl⟩
        have hP := hM_not_P 3 r c
        have hPre_eq : Pre = (P0 ++ C0 ++ P1 ++ C1 ++ P2 ++ C2 ++ P3 ++ C3) ++
            (P4 ++ C4 ++ P5 ++ C5 ++ P6 ++ C6) := by
          dsimp only [Pre]; simp only [List.append_assoc]
        rw [hPre_eq]
        refine Finset.Subset.trans ?_ (hsuf_contains _ _ _ (by
          simp only [List.mem_append, not_or]
          exact ⟨⟨⟨⟨⟨hP.2.2.2.1, hM_not_C (q₂ := 4) (by decide) r c⟩, hP.2.2.2.2.1⟩,
            hM_not_C (q₂ := 5) (by decide) r c⟩, hP.2.2.2.2.2⟩,
            hM_not_C (q₂ := 6) (by decide) r c⟩))
        intro y hy
        simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hy
        simp only [List.toFinset_append, Finset.mem_union]
        rcases hy with ⟨q, rfl | rfl | rfl, hyq⟩
        · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr (hC_sub_temp 4 hyq)
        · exact Or.inl <| Or.inl <| Or.inr (hC_sub_temp 5 hyq)
        · exact Or.inr (hC_sub_temp 6 hyq))
      have hb4 := hblock_ge 4 2 {5, 6} (by decide) (fun x hx ↦ by
        rcases mem_strassenMatSet.mp hx with ⟨r, _, c, _, rfl⟩
        have hP := hM_not_P 4 r c
        have hPre_eq : Pre = (P0 ++ C0 ++ P1 ++ C1 ++ P2 ++ C2 ++ P3 ++ C3 ++ P4 ++ C4) ++
            (P5 ++ C5 ++ P6 ++ C6) := by dsimp only [Pre]; simp only [List.append_assoc]
        rw [hPre_eq]
        refine Finset.Subset.trans ?_ (hsuf_contains _ _ _ (by
          simp only [List.mem_append, not_or]
          exact ⟨⟨⟨hP.2.2.2.2.1, hM_not_C (q₂ := 5) (by decide) r c⟩, hP.2.2.2.2.2⟩,
            hM_not_C (q₂ := 6) (by decide) r c⟩))
        intro y hy
        simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hy
        simp only [List.toFinset_append, Finset.mem_union]
        rcases hy with ⟨q, rfl | rfl, hyq⟩
        · exact Or.inl <| Or.inl <| Or.inr (hC_sub_temp 5 hyq)
        · exact Or.inr (hC_sub_temp 6 hyq))
      have hb5 := hblock_ge 5 1 {6} (by decide) (fun x hx ↦ by
        rcases mem_strassenMatSet.mp hx with ⟨r, _, c, _, rfl⟩
        have hP := hM_not_P 5 r c
        have hPre_eq : Pre = (P0 ++ C0 ++ P1 ++ C1 ++ P2 ++ C2 ++ P3 ++ C3 ++ P4 ++ C4 ++
            P5 ++ C5) ++ (P6 ++ C6) := by dsimp only [Pre]; simp only [List.append_assoc]
        rw [hPre_eq]
        refine Finset.Subset.trans ?_ (hsuf_contains _ _ _ (by
          simp only [List.mem_append, not_or]
          exact ⟨hP.2.2.2.2.2, hM_not_C (q₂ := 6) (by decide) r c⟩))
        intro y hy
        simp only [Finset.mem_biUnion, Finset.mem_singleton] at hy
        simp only [List.toFinset_append, Finset.mem_union]
        rcases hy with ⟨q, rfl, hyq⟩
        exact Or.inr (hC_sub_temp 6 hyq))
      have hs4 : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hs1 : Real.sqrt (1 : ℝ) = 1 := Real.sqrt_one
      simp only [Nat.cast_ofNat, Nat.cast_one] at hb0 hb1 hb2 hb3 hb4 hb5
      rw [hs4] at hb2; rw [hs1] at hb5
      linarith only [hsum_sub, hU_sum, hb0, hb1, hb2, hb3, hb4, hb5]
    -- Combine 7 * IH + hcross_ge
    rw [hsplit]
    have happ_full : traceDmd Pre + dmd (crossReuseMultiset Pre Post) ≤ traceDmd (Pre ++ Post) := by
      rw [traceDmd_append Pre Post]
      have hpost_nn : 0 ≤ traceDmd Post := traceDmd_nonneg Post
      linarith only [hpost_nn]
    rw [Finset.sum_range_succ]
    have hlow :
        ∑ j ∈ Finset.range k, (7 : ℝ) ^ (k + 1 - 1 - j) * (4 : ℝ) ^ j *
          Real.sqrt (strassenTempCount j : ℝ) =
        7 * ∑ j ∈ Finset.range k, (7 : ℝ) ^ (k - 1 - j) * (4 : ℝ) ^ j *
          Real.sqrt (strassenTempCount j : ℝ) := by
      cases k with
      | zero => simp
      | succ m =>
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hjm : j < m + 1 := Finset.mem_range.mp hj
        have hsub : m + 1 + 1 - 1 - j = (m + 1 - 1 - j) + 1 := by omega
        rw [hsub, pow_succ]; ring
    rw [hlow, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    change _ ≤ traceDmd C0 at hc0
    change _ ≤ traceDmd C1 at hc1
    change _ ≤ traceDmd C2 at hc2
    change _ ≤ traceDmd C3 at hc3
    change _ ≤ traceDmd C4 at hc4
    change _ ≤ traceDmd C5 at hc5
    change _ ≤ traceDmd C6 at hc6
    linarith only [happ_full, hPre_ge, hcross_ge, hc0, hc1, hc2, hc3, hc4, hc5, hc6]


/-- **Eventually strict lower bound exceeding Theorem 6's `6.51` constant (`main.tex:816`)**:
on `strassenTrace k`, `6.51 * (2^k)^(2 + log₂(7)/2) < traceDmd (strassenTrace k)` holds for all
sufficiently large `k` (the post-call reads of `M₁..M₆` alone contribute `> 7.19 * N^{2 +
  log₂(7)/2}`). -/
theorem theorem6_strassen_eventually_gt_6_51 :
    ∀ᶠ k : ℕ in atTop,
      6.51 * ((2 ^ k : ℕ) : ℝ) ^ (2 + Real.log 7 / Real.log 2 / 2) <
        traceDmd (strassenTrace k) := by
  let α : ℝ := 1 + Real.sqrt 2 + Real.sqrt 3 + 2 + Real.sqrt 5 + Real.sqrt 6
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hM_gt := strassenM16LowerConst_gt_6_51
  have hr_lt : Real.sqrt 7 / 4 < 1 := by
    rw [div_lt_one (by norm_num), Real.sqrt_lt' (by norm_num)]; norm_num
  have h47_lt : (4 / 7 : ℝ) < 1 := by norm_num
  -- For `j ≥ 4`, `7^j - 4^j ≥ (9/10) * 7^j` (actually `1 - (4/7)^j ≥ 1 - (4/7)^4 > 0.89`,
  -- for `j ≥ 8`, `1 - (4/7)^8 > 0.988`, so `√(TS_j) ≥ √(0.988 * 17/3) * (√7)^j`).
  -- Even cleaner: for ALL `j : ℕ`, `√(7^j - 4^j) ≥ (√7)^j - (2)^j` since
  -- `(√7)^j - 2^j ≤ √(7^j - 4^j)` whenever `2^j ≤ (√7)^j`!
  -- Wait: check `(√a - √b)^2 = a + b - 2√(ab) ≤ a - b` iff `2b ≤ 2√(ab)` iff `b ≤ a`!!
  have hsqrt_sub : ∀ j : ℕ, (Real.sqrt 7) ^ j - (2 : ℝ) ^ j ≤
    Real.sqrt ((7 : ℝ) ^ j - (4 : ℝ) ^ j) :=
    fun j ↦ by
      have h2le : (2 : ℝ) ^ j ≤ (Real.sqrt 7) ^ j := by
        apply pow_le_pow_left₀ (by norm_num)
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      rw [Real.le_sqrt (by linarith) (by
        have : (4 : ℝ) ^ j ≤ (7 : ℝ) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
        linarith)]
      have hsq7 : ((Real.sqrt 7) ^ j) ^ 2 = (7 : ℝ) ^ j := by
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
      have hsq2 : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ j by positivity]
  -- Compute exact lower bound for every `k ≥ 1`
  have hbase : ∀ k : ℕ, 1 ≤ k →
      strassenM16LowerConst * ((4 : ℝ) ^ k * (Real.sqrt 7) ^ k) -
        (α * Real.sqrt (17 / 3) * (2 / (4 * Real.sqrt 7 - 7) + 1) * (8 : ℝ) ^ k) ≤
      traceDmd (strassenTrace k) := by
    intro k hk
    have hge := strassenCall_dmd_ge k [] StrassenAddr.A StrassenAddr.B StrassenAddr.Out
      (fun _ _ _ _ _ _ h ↦ StrassenAddr.noConfusion h)
      (fun _ _ _ _ _ _ h ↦ StrassenAddr.noConfusion h)
      (fun _ _ _ _ _ _ h ↦ StrassenAddr.noConfusion h)
    have hterm : ∀ j ∈ Finset.range k,
        Real.sqrt (17 / 3) * ((7 : ℝ) ^ (k - 1 - j) * (4 : ℝ) ^ j * (Real.sqrt 7) ^ j -
          (7 : ℝ) ^ (k - 1 - j) * (8 : ℝ) ^ j) ≤
        (7 : ℝ) ^ (k - 1 - j) * (4 : ℝ) ^ j * Real.sqrt (strassenTempCount j : ℝ) := by
      intro j _
      rw [strassenTempCount_cast_real, Real.sqrt_mul (by norm_num)]
      have h8 : (4 : ℝ) ^ j * (2 : ℝ) ^ j = (8 : ℝ) ^ j := by rw [← mul_pow]; norm_num
      have h1 := hsqrt_sub j
      have hnn : 0 ≤ (7 : ℝ) ^ (k - 1 - j) * (4 : ℝ) ^ j * Real.sqrt (17 / 3) := by positivity
      calc Real.sqrt (17 / 3) * ((7 : ℝ) ^ (k - 1 - j) * (4 : ℝ) ^ j * (Real.sqrt 7) ^ j -
              (7 : ℝ) ^ (k - 1 - j) * (8 : ℝ) ^ j)
          = (7 : ℝ) ^ (k - 1 - j) * (4 : ℝ) ^ j * Real.sqrt (17 / 3) *
              ((Real.sqrt 7) ^ j - (2 : ℝ) ^ j) := by rw [← h8]; ring
        _ ≤ (7 : ℝ) ^ (k - 1 - j) * (4 : ℝ) ^ j * Real.sqrt (17 / 3) *
              Real.sqrt ((7 : ℝ) ^ j - (4 : ℝ) ^ j) :=
            mul_le_mul_of_nonneg_left h1 hnn
        _ = _ := by ring
    have hsum1 : ∑ j ∈ Finset.range k, (7 : ℝ) ^ (k - 1 - j) * (4 : ℝ) ^ j * (Real.sqrt 7) ^ j =
        ((4 : ℝ) ^ k * (Real.sqrt 7) ^ k - (7 : ℝ) ^ k) / (4 * Real.sqrt 7 - 7) := by
      have hd : 4 * Real.sqrt 7 - 7 ≠ 0 := by
        have : (2.6 : ℝ) < Real.sqrt 7 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        linarith
      rw [eq_div_iff hd, Finset.sum_mul]
      have htel : ∀ j ∈ Finset.range k,
          (7 : ℝ) ^ (k - 1 - j) * (4 : ℝ) ^ j * (Real.sqrt 7) ^ j * (4 * Real.sqrt 7 - 7) =
          (7 : ℝ) ^ (k - 1 - j) * (4 * Real.sqrt 7) ^ (j + 1) -
            (7 : ℝ) ^ (k - j) * (4 * Real.sqrt 7) ^ j := by
        intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        have hsub : k - j = (k - 1 - j) + 1 := by omega
        rw [hsub, pow_succ (7 : ℝ), pow_succ (4 * Real.sqrt 7), mul_pow]; ring
      rw [Finset.sum_congr rfl htel]
      have hidx : ∀ n, 1 ≤ n →
          ∑ j ∈ Finset.range n,
            ((7 : ℝ) ^ (n - 1 - j) * (4 * Real.sqrt 7) ^ (j + 1) -
              (7 : ℝ) ^ (n - j) * (4 * Real.sqrt 7) ^ j) =
          (4 * Real.sqrt 7) ^ n - (7 : ℝ) ^ n := by
        intro n hn
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ]
          have hlow :
              ∑ j ∈ Finset.range (m + 1),
                ((7 : ℝ) ^ (m + 1 + 1 - 1 - j) * (4 * Real.sqrt 7) ^ (j + 1) -
                  (7 : ℝ) ^ (m + 1 + 1 - j) * (4 * Real.sqrt 7) ^ j) =
              7 * ∑ j ∈ Finset.range (m + 1),
                ((7 : ℝ) ^ (m + 1 - 1 - j) * (4 * Real.sqrt 7) ^ (j + 1) -
                  (7 : ℝ) ^ (m + 1 - j) * (4 * Real.sqrt 7) ^ j) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj
            have hjm : j < m + 1 := Finset.mem_range.mp hj
            have h1 : m + 1 + 1 - 1 - j = (m + 1 - 1 - j) + 1 := by omega
            have h2 : m + 1 + 1 - j = (m + 1 - j) + 1 := by omega
            rw [h1, h2, pow_succ (7 : ℝ), pow_succ (7 : ℝ)]; ring
          rw [hlow, ihm (by omega)]
          have h1 : m + 1 + 1 - 1 - (m + 1) = 0 := by omega
          have h2 : m + 1 + 1 - (m + 1) = 1 := by omega
          rw [h1, h2, pow_zero, pow_one, one_mul, pow_succ (7 : ℝ)]; ring
      rw [hidx k hk, mul_pow]
    have hsum2 : ∑ j ∈ Finset.range k, (7 : ℝ) ^ (k - 1 - j) * (8 : ℝ) ^ j ≤ (8 : ℝ) ^ k := by
      have htel : ∀ j ∈ Finset.range k,
          (7 : ℝ) ^ (k - 1 - j) * (8 : ℝ) ^ j =
            (7 : ℝ) ^ (k - 1 - j) * (8 : ℝ) ^ (j + 1) - (7 : ℝ) ^ (k - j) * (8 : ℝ) ^ j := by
        intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        have hsub : k - j = (k - 1 - j) + 1 := by omega
        rw [hsub, pow_succ (7 : ℝ), pow_succ (8 : ℝ)]; ring
      rw [Finset.sum_congr rfl htel]
      have hidx : ∀ n, 1 ≤ n →
          ∑ j ∈ Finset.range n,
            ((7 : ℝ) ^ (n - 1 - j) * (8 : ℝ) ^ (j + 1) - (7 : ℝ) ^ (n - j) * (8 : ℝ) ^ j) =
          (8 : ℝ) ^ n - (7 : ℝ) ^ n := by
        intro n hn
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ]
          have hlow :
              ∑ j ∈ Finset.range (m + 1),
                ((7 : ℝ) ^ (m + 1 + 1 - 1 - j) * (8 : ℝ) ^ (j + 1) -
                  (7 : ℝ) ^ (m + 1 + 1 - j) * (8 : ℝ) ^ j) =
              7 * ∑ j ∈ Finset.range (m + 1),
                ((7 : ℝ) ^ (m + 1 - 1 - j) * (8 : ℝ) ^ (j + 1) -
                  (7 : ℝ) ^ (m + 1 - j) * (8 : ℝ) ^ j) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj
            have hjm : j < m + 1 := Finset.mem_range.mp hj
            have h1 : m + 1 + 1 - 1 - j = (m + 1 - 1 - j) + 1 := by omega
            have h2 : m + 1 + 1 - j = (m + 1 - j) + 1 := by omega
            rw [h1, h2, pow_succ (7 : ℝ), pow_succ (7 : ℝ)]; ring
          rw [hlow, ihm (by omega)]
          have h1 : m + 1 + 1 - 1 - (m + 1) = 0 := by omega
          have h2 : m + 1 + 1 - (m + 1) = 1 := by omega
          rw [h1, h2, pow_zero, pow_one, one_mul, pow_succ (7 : ℝ)]; ring
      rw [hidx k hk]
      linarith [show (0 : ℝ) ≤ (7 : ℝ) ^ k by positivity]
    have hsum_ge :
        Real.sqrt (17 / 3) * (((4 : ℝ) ^ k * (Real.sqrt 7) ^ k - (7 : ℝ) ^ k) /
            (4 * Real.sqrt 7 - 7) - (8 : ℝ) ^ k) ≤
        ∑ j ∈ Finset.range k, (7 : ℝ) ^ (k - 1 - j) * (4 : ℝ) ^ j *
          Real.sqrt (strassenTempCount j : ℝ) := by
      calc _ ≤ Real.sqrt (17 / 3) *
            ((∑ j ∈ Finset.range k, (7 : ℝ) ^ (k - 1 - j) * (4 : ℝ) ^ j * (Real.sqrt 7) ^ j) -
             (∑ j ∈ Finset.range k, (7 : ℝ) ^ (k - 1 - j) * (8 : ℝ) ^ j)) := by
            rw [hsum1]; gcongr
        _ = ∑ j ∈ Finset.range k,
              Real.sqrt (17 / 3) * ((7 : ℝ) ^ (k - 1 - j) * (4 : ℝ) ^ j * (Real.sqrt 7) ^ j -
                (7 : ℝ) ^ (k - 1 - j) * (8 : ℝ) ^ j) := by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum hterm
    have h7le8 : (7 : ℝ) ^ k ≤ (8 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have hden_pos : 0 < 4 * Real.sqrt 7 - 7 := by
      have : (2.6 : ℝ) < Real.sqrt 7 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    have h1 : α * (Real.sqrt (17 / 3) *
          (((4 : ℝ) ^ k * (Real.sqrt 7) ^ k - (7 : ℝ) ^ k) / (4 * Real.sqrt 7 - 7) - (8 : ℝ) ^ k)) ≤
        traceDmd (strassenTrace k) :=
      (mul_le_mul_of_nonneg_left hsum_ge hα_pos.le).trans hge
    have h2 : strassenM16LowerConst * ((4 : ℝ) ^ k * (Real.sqrt 7) ^ k) -
          α * Real.sqrt (17 / 3) * (2 / (4 * Real.sqrt 7 - 7) + 1) * (8 : ℝ) ^ k ≤
        α * (Real.sqrt (17 / 3) *
          (((4 : ℝ) ^ k * (Real.sqrt 7) ^ k - (7 : ℝ) ^ k) / (4 * Real.sqrt 7 - 7) -
            (8 : ℝ) ^ k)) := by
      have hdiv : (7 : ℝ) ^ k / (4 * Real.sqrt 7 - 7) ≤
        2 / (4 * Real.sqrt 7 - 7) * (8 : ℝ) ^ k := by
        rw [div_mul_eq_mul_div]; apply div_le_div_of_nonneg_right _ hden_pos.le
        linarith [show (0 : ℝ) ≤ (8 : ℝ) ^ k by positivity]
      have heq : strassenM16LowerConst * ((4 : ℝ) ^ k * (Real.sqrt 7) ^ k) -
            α * (Real.sqrt (17 / 3) *
              (((4 : ℝ) ^ k * (Real.sqrt 7) ^ k - (7 : ℝ) ^ k) / (4 * Real.sqrt 7 - 7) -
                (8 : ℝ) ^ k)) =
          α * Real.sqrt (17 / 3) * ((7 : ℝ) ^ k / (4 * Real.sqrt 7 - 7) + (8 : ℝ) ^ k) := by
        have hmul : strassenM16LowerConst * (4 * Real.sqrt 7 - 7) = α * Real.sqrt (17 / 3) :=
          strassenM16LowerConst_mul_denom
        have hval : strassenM16LowerConst = α * Real.sqrt (17 / 3) / (4 * Real.sqrt 7 - 7) :=
          eq_div_of_mul_eq hden_pos.ne' hmul
        rw [hval]; ring
      have hnn : 0 ≤ α * Real.sqrt (17 / 3) := by positivity
      have h3 := mul_le_mul_of_nonneg_left (show (7 : ℝ) ^ k / (4 * Real.sqrt 7 - 7) + (8 : ℝ) ^ k ≤
          (2 / (4 * Real.sqrt 7 - 7) + 1) * (8 : ℝ) ^ k by linarith) hnn
      linarith
    linarith
  -- Now `(8 / (4 * √7))^k → 0` since `8 < 4 * √7` (`64 < 112`)!
  let K : ℝ := α * Real.sqrt (17 / 3) * (2 / (4 * Real.sqrt 7 - 7) + 1)
  have hK_pos : 0 < K := by
    dsimp only [K]
    have : 0 < 4 * Real.sqrt 7 - 7 := by
      have : (2.6 : ℝ) < Real.sqrt 7 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    positivity
  have hratio : (8 : ℝ) / (4 * Real.sqrt 7) < 1 := by
    rw [div_lt_one (by positivity)]
    have : (2 : ℝ) < Real.sqrt 7 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hlim : Tendsto (fun k : ℕ ↦ ((8 : ℝ) / (4 * Real.sqrt 7)) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio
  have hev : ∀ᶠ k : ℕ in atTop,
      ((8 : ℝ) / (4 * Real.sqrt 7)) ^ k < (strassenM16LowerConst - 6.51) / K :=
    hlim.eventually (gt_mem_nhds (div_pos (by linarith) hK_pos))
  filter_upwards [hev, eventually_ge_atTop 1] with k hk hk1
  rw [strassen_rpow_eq]
  have hge := hbase k hk1
  have hden_pos : 0 < (4 : ℝ) ^ k * (Real.sqrt 7) ^ k := by positivity
  have hk' : K * (8 : ℝ) ^ k < (strassenM16LowerConst -
    6.51) * ((4 : ℝ) ^ k * (Real.sqrt 7) ^ k) := by
    have hpow : ((8 : ℝ) / (4 * Real.sqrt 7)) ^ k =
      (8 : ℝ) ^ k / ((4 : ℝ) ^ k * (Real.sqrt 7) ^ k) := by
      rw [div_pow, mul_pow]
    rw [hpow, div_lt_div_iff₀ hden_pos hK_pos] at hk
    linarith
  dsimp only [K] at hk'
  linarith

/-- **Public disproof of Theorem 6's literal `< 6.51` upper bound (`main.tex:816`)**:
on `strassenTrace k`, it is false that `traceDmd (strassenTrace k) < 6.51 * (2^k)^(2 + log₂(7)/2)`
holds eventually, because `theorem6_strassen_eventually_gt_6_51` proves the reverse inequality. -/
theorem theorem6_strassen_literal_6_51_false :
    ¬ (∀ᶠ k : ℕ in atTop,
      traceDmd (strassenTrace k) <
        6.51 * ((2 ^ k : ℕ) : ℝ) ^ (2 + Real.log 7 / Real.log 2 / 2)) := by
  intro hlt
  rcases (hlt.and theorem6_strassen_eventually_gt_6_51).exists with ⟨k, h1, h2⟩
  linarith


private theorem strassenCall_card_le (k : ℕ) (path : List (Fin 7))
    (inA inB out : ℕ → ℕ → StrassenAddr) :
    (strassenCall k path inA inB out).toFinset.card ≤ 9 * 7 ^ k := by
  rw [strassenCall_toFinset_eq]
  have h1 := Finset.card_union_le
    (strassenMatSet inA (2 ^ k) ∪ strassenMatSet inB (2 ^ k) ∪ strassenMatSet out (2 ^ k))
      (strassenTempSet k path)
  have h2 := Finset.card_union_le (strassenMatSet inA (2 ^ k) ∪ strassenMatSet inB (2 ^ k))
    (strassenMatSet out (2 ^ k))
  have h3 := Finset.card_union_le (strassenMatSet inA (2 ^ k)) (strassenMatSet inB (2 ^ k))
  have hA := strassenMatSet_card_le inA (2 ^ k)
  have hB := strassenMatSet_card_le inB (2 ^ k)
  have hO := strassenMatSet_card_le out (2 ^ k)
  have hT := strassenTempSet_card k path
  have h3T := three_mul_strassenTempCount k
  have h4eq : (2 ^ k) ^ 2 = 4 ^ k := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]; congr 1; ring
  have h4le7 : 4 ^ k ≤ 7 ^ k := Nat.pow_le_pow_left (by omega) k
  omega

private theorem strassenAdd2_card_le (f₁ f₂ out : ℕ → ℕ → StrassenAddr) (h : ℕ) :
    (strassenAdd2 f₁ f₂ out h).toFinset.card ≤ 3 * h ^ 2 := by
  rw [strassenAdd2_toFinset]
  have h1 := Finset.card_union_le (strassenMatSet f₁ h ∪ strassenMatSet f₂ h) (strassenMatSet out h)
  have h2 := Finset.card_union_le (strassenMatSet f₁ h) (strassenMatSet f₂ h)
  have := strassenMatSet_card_le f₁ h; have := strassenMatSet_card_le f₂ h; have :=
    strassenMatSet_card_le out h
  omega

private theorem strassenAdd4_card_le (f₁ f₂ f₃ f₄ out : ℕ → ℕ → StrassenAddr) (h : ℕ) :
    (strassenAdd4 f₁ f₂ f₃ f₄ out h).toFinset.card ≤ 5 * h ^ 2 := by
  rw [strassenAdd4_toFinset]
  have h1 := Finset.card_union_le
    (strassenMatSet f₁ h ∪ strassenMatSet f₂ h ∪ strassenMatSet f₃ h ∪ strassenMatSet f₄ h)
    (strassenMatSet out h)
  have h2 := Finset.card_union_le (strassenMatSet f₁ h ∪ strassenMatSet f₂ h ∪ strassenMatSet f₃ h)
    (strassenMatSet f₄ h)
  have h3 := Finset.card_union_le (strassenMatSet f₁ h ∪ strassenMatSet f₂ h) (strassenMatSet f₃ h)
  have h4 := Finset.card_union_le (strassenMatSet f₁ h) (strassenMatSet f₂ h)
  have := strassenMatSet_card_le f₁ h; have := strassenMatSet_card_le f₂ h; have :=
    strassenMatSet_card_le f₃ h
  have := strassenMatSet_card_le f₄ h; have := strassenMatSet_card_le out h
  omega


/-- **Theorem 6 (Sound Repaired Upper Bound)**:
`traceDmd (strassenCall k ...) ≤ 500 * ((2^k : ℕ) : ℝ) ^ (2 + log₂(7)/2)` whenever `inA, inB, out`
do not alias internal sub-temporaries of `path`. -/
theorem strassenCall_dmd_le (k : ℕ) (path : List (Fin 7))
    (inA inB out : ℕ → ℕ → StrassenAddr)
    (hA : strassenNoSubTemp path inA) (hB : strassenNoSubTemp path inB)
      (hO : strassenNoSubTemp path out) :
    traceDmd (strassenCall k path inA inB out) ≤
      500 * ((4 : ℝ) ^ k * (Real.sqrt 7) ^ k) := by
  induction k generalizing path inA inB out with
  | zero =>
    have h1 := list_dmd_le_length_mul_sqrt (strassenCall 0 path inA inB out)
    have hlen : (strassenCall 0 path inA inB out).length = 3 := rfl
    have hcard : (strassenCall 0 path inA inB out).toFinset.card ≤ 3 :=
      (List.toFinset_card_le _).trans (by rw [hlen])
    have hsq : Real.sqrt ((strassenCall 0 path inA inB out).toFinset.card : ℝ) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have : ((strassenCall 0 path inA inB out).toFinset.card : ℝ) ≤ 3 := by exact_mod_cast hcard
      linarith
    rw [hlen] at h1
    push_cast at h1
    simp only [pow_zero, mul_one]; linarith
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
    let M (q : Fin 7) := fun i j ↦ StrassenAddr.Temp path ⟨q.1, by omega⟩ i j
    let S (t : Fin 10) := fun i j ↦ StrassenAddr.Temp path ⟨7 + t.1, by omega⟩ i j
    let L0 := strassenAdd2 A11 A22 (S 0) h
    let L1 := strassenAdd2 B11 B22 (S 1) h
    let C0 := strassenCall k (path ++ [0]) (S 0) (S 1) (M 0)
    let L2 := strassenAdd2 A21 A22 (S 2) h
    let C1 := strassenCall k (path ++ [1]) (S 2) B11 (M 1)
    let L3 := strassenAdd2 B12 B22 (S 3) h
    let C2 := strassenCall k (path ++ [2]) A11 (S 3) (M 2)
    let L4 := strassenAdd2 B21 B11 (S 4) h
    let C3 := strassenCall k (path ++ [3]) A22 (S 4) (M 3)
    let L5 := strassenAdd2 A11 A12 (S 5) h
    let C4 := strassenCall k (path ++ [4]) (S 5) B22 (M 4)
    let L6 := strassenAdd2 A21 A11 (S 6) h
    let L7 := strassenAdd2 B11 B12 (S 7) h
    let C5 := strassenCall k (path ++ [5]) (S 6) (S 7) (M 5)
    let L8 := strassenAdd2 A12 A22 (S 8) h
    let L9 := strassenAdd2 B21 B22 (S 9) h
    let C6 := strassenCall k (path ++ [6]) (S 8) (S 9) (M 6)
    let O0 := strassenAdd4 (M 0) (M 3) (M 4) (M 6) C11 h
    let O1 := strassenAdd2 (M 2) (M 4) C12 h
    let O2 := strassenAdd2 (M 1) (M 3) C21 h
    let O3 := strassenAdd4 (M 0) (M 1) (M 2) (M 5) C22 h
    have hfull : strassenCall (k + 1) path inA inB out =
        L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++
        L6 ++ L7 ++ C5 ++ L8 ++ L9 ++ C6 ++ O0 ++ O1 ++ O2 ++ O3 := rfl
    have hF_le : (strassenCall (k + 1) path inA inB out).toFinset.card ≤ 63 * 7 ^ k := by
      have := strassenCall_card_le (k + 1) path inA inB out
      rw [pow_succ] at this; omega
    have hsqrt_sub : ∀ (P : List StrassenAddr),
        P.toFinset ⊆ (strassenCall (k + 1) path inA inB out).toFinset →
        Real.sqrt (P.toFinset.card : ℝ) ≤ 8 * (Real.sqrt 7) ^ k := fun P hsub ↦ by
      rw [Real.sqrt_le_left (by positivity)]
      have hle : (P.toFinset.card : ℝ) ≤ 63 * (7 : ℝ) ^ k := by
        exact_mod_cast (Finset.card_le_card hsub).trans hF_le
      have hsq7 : (8 * (Real.sqrt 7) ^ k) ^ 2 = 64 * (7 : ℝ) ^ k := by
        rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (by norm_num)]; ring
      rw [hsq7]
      have h7nn : (0 : ℝ) ≤ (7 : ℝ) ^ k := by positivity
      linarith only [hle, h7nn]
    have h4eq : (h : ℝ) ^ 2 = (4 : ℝ) ^ k := by
      change ((2 ^ k : ℕ) : ℝ) ^ 2 = (4 : ℝ) ^ k
      rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm, pow_mul]; norm_num
    have hstep_card : ∀ (P Q : List StrassenAddr) (c : ℕ),
        (P ++ Q).toFinset ⊆ (strassenCall (k + 1) path inA inB out).toFinset →
        (P.toFinset ∩ Q.toFinset).card ≤ c * h ^ 2 →
        traceDmd (P ++ Q) ≤
          traceDmd P + traceDmd Q + 8 * (c : ℝ) * (4 : ℝ) ^ k * (Real.sqrt 7) ^ k :=
      fun P Q c hsub hinter ↦ by
        have h1 := traceDmd_append_inter_le P Q
        have h2 := hsqrt_sub (P ++ Q) hsub
        have h3 : ((P.toFinset ∩ Q.toFinset).card : ℝ) ≤ (c : ℝ) * (4 : ℝ) ^ k := by
          rw [← h4eq]; exact_mod_cast hinter
        have h4 : ((P.toFinset ∩ Q.toFinset).card : ℝ) * Real.sqrt ((P ++ Q).toFinset.card : ℝ) ≤
            ((c : ℝ) * (4 : ℝ) ^ k) * (8 * (Real.sqrt 7) ^ k) :=
          mul_le_mul h3 h2 (Real.sqrt_nonneg _) (by positivity)
        linarith only [h1, h4]
    have hadd2_dmd : ∀ f₁ f₂ out',
        traceDmd (strassenAdd2 f₁ f₂ out' h) ≤ 6 * (4 : ℝ) ^ k * (Real.sqrt 7) ^ k :=
          fun f₁ f₂ out' ↦ by
      have h1 := list_dmd_le_length_mul_sqrt (strassenAdd2 f₁ f₂ out' h)
      have hlen : (strassenAdd2 f₁ f₂ out' h).length = 3 * h ^ 2 := strassenAdd2_length f₁ f₂ out' h
      have hc := strassenAdd2_card_le f₁ f₂ out' h
      have hsq : Real.sqrt ((strassenAdd2 f₁ f₂ out' h).toFinset.card : ℝ) ≤
        2 * (Real.sqrt 7) ^ k := by
        rw [Real.sqrt_le_left (by positivity)]
        have hle : ((strassenAdd2 f₁ f₂ out' h).toFinset.card : ℝ) ≤ 3 * (4 : ℝ) ^ k := by
          rw [← h4eq]; exact_mod_cast hc
        have h4le7 : (4 : ℝ) ^ k ≤ (7 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
        have hsq7 : (2 * (Real.sqrt 7) ^ k) ^ 2 = 4 * (7 : ℝ) ^ k := by
          rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (by norm_num)]; ring
        rw [hsq7]
        have h4nn : (0 : ℝ) ≤ (4 : ℝ) ^ k := by positivity
        linarith only [hle, h4le7, h4nn]
      rw [hlen] at h1
      have hlenR : ((3 * h ^ 2 : ℕ) : ℝ) = 3 * (4 : ℝ) ^ k := by rw [← h4eq]; push_cast; ring
      rw [hlenR] at h1
      have h4nn : (0 : ℝ) ≤ (4 : ℝ) ^ k := by positivity
      have hm := mul_le_mul_of_nonneg_left hsq
        (show (0 : ℝ) ≤ 3 * (4 : ℝ) ^ k by linarith only [h4nn])
      linarith only [h1, hm]
    have hadd4_dmd : ∀ f₁ f₂ f₃ f₄ out',
        traceDmd (strassenAdd4 f₁ f₂ f₃ f₄ out' h) ≤ 15 * (4 : ℝ) ^ k * (Real.sqrt 7) ^ k :=
      fun f₁ f₂ f₃ f₄ out' ↦ by
        have h1 := list_dmd_le_length_mul_sqrt (strassenAdd4 f₁ f₂ f₃ f₄ out' h)
        have hlen : (strassenAdd4 f₁ f₂ f₃ f₄ out' h).length = 5 * h ^ 2 :=
          strassenAdd4_length f₁ f₂ f₃ f₄ out' h
        have hc := strassenAdd4_card_le f₁ f₂ f₃ f₄ out' h
        have hsq : Real.sqrt ((strassenAdd4 f₁ f₂ f₃ f₄ out' h).toFinset.card : ℝ) ≤
            3 * (Real.sqrt 7) ^ k := by
          rw [Real.sqrt_le_left (by positivity)]
          have hle : ((strassenAdd4 f₁ f₂ f₃ f₄ out' h).toFinset.card : ℝ) ≤ 5 * (4 : ℝ) ^ k := by
            rw [← h4eq]; exact_mod_cast hc
          have h4le7 : (4 : ℝ) ^ k ≤ (7 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
          have hsq7 : (3 * (Real.sqrt 7) ^ k) ^ 2 = 9 * (7 : ℝ) ^ k := by
            rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (by norm_num)]; ring
          rw [hsq7]
          have h4nn : (0 : ℝ) ≤ (4 : ℝ) ^ k := by positivity
          linarith only [hle, h4le7, h4nn]
        rw [hlen] at h1
        have hlenR : ((5 * h ^ 2 : ℕ) : ℝ) = 5 * (4 : ℝ) ^ k := by rw [← h4eq]; push_cast; ring
        rw [hlenR] at h1
        have h4nn : (0 : ℝ) ≤ (4 : ℝ) ^ k := by positivity
        have hm := mul_le_mul_of_nonneg_left hsq
          (show (0 : ℝ) ≤ 5 * (4 : ℝ) ^ k by linarith only [h4nn])
        linarith only [h1, hm]
    -- Helper: intersection of any prefix `P` (not touching `M q` or `path ++ [q]`) with `C_q` has
    -- card ≤ 2*h^2
    have hcall_inter : ∀ (P : List StrassenAddr) (q : Fin 7) (fA fB : ℕ → ℕ → StrassenAddr),
        (∀ x ∈ P.toFinset, x ∉ strassenMatSet (M q) h ∧ x ∉ strassenTempSet k (path ++ [q])) →
        (P.toFinset ∩ (strassenCall k (path ++ [q]) fA fB (M q)).toFinset).card ≤ 2 * h ^ 2 := by
      intro P q fA fB hPdisj
      have hsub : P.toFinset ∩ (strassenCall k (path ++ [q]) fA fB (M q)).toFinset ⊆
          strassenMatSet fA h ∪ strassenMatSet fB h := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxP, hxC⟩
        rw [strassenCall_toFinset_eq] at hxC
        simp only [Finset.mem_union] at hxC ⊢
        rcases hxC with ((h1 | h1) | h1) | h1
        · exact Or.inl h1
        · exact Or.inr h1
        · exact absurd h1 (hPdisj x hxP).1
        · exact absurd h1 (hPdisj x hxP).2
      exact (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (by
          have := strassenMatSet_card_le fA h; have := strassenMatSet_card_le fB h; omega))
    -- Disjointness check for prefix before call `q`: every element in `L_j` or `C_r (r < q)` is
    -- outside `M q` and `subTemp (path ++ [q])`
    have hdisj_add2 : ∀ (q : Fin 7) (f₁ f₂ f₃ : ℕ → ℕ → StrassenAddr),
        strassenNoSubTemp (path ++ [q]) f₁ → strassenNoSubTemp (path ++ [q]) f₂ →
          strassenNoSubTemp (path ++ [q]) f₃ →
        (∀ i j r c, f₁ i j ≠ M q r c) → (∀ i j r c, f₂ i j ≠ M q r c) →
        (∀ i j r c, f₃ i j ≠ M q r c) →
        ∀ x ∈ (strassenAdd2 f₁ f₂ f₃ h).toFinset,
          x ∉ strassenMatSet (M q) h ∧ x ∉ strassenTempSet k (path ++ [q]) := by
      intro q f₁ f₂ f₃ hn1 hn2 hn3 hne1 hne2 hne3 x hx
      rw [strassenAdd2_toFinset] at hx
      simp only [Finset.mem_union, mem_strassenMatSet] at hx
      constructor
      · intro hM; rcases mem_strassenMatSet.mp hM with ⟨r, _, c, _, rfl⟩
        rcases hx with (⟨i, _, j, _, hEq⟩ | ⟨i, _, j, _, hEq⟩) | ⟨i, _, j, _, hEq⟩
        · exact hne1 i j r c hEq
        · exact hne2 i j r c hEq
        · exact hne3 i j r c hEq
      · intro hT; rcases mem_strassenTempSet_prefix hT with ⟨w, tag, r, c, rfl⟩
        rcases hx with (⟨i, _, j, _, hEq⟩ | ⟨i, _, j, _, hEq⟩) | ⟨i, _, j, _, hEq⟩
        · exact hn1 i j _ tag r c hEq (List.prefix_append _ _)
        · exact hn2 i j _ tag r c hEq (List.prefix_append _ _)
        · exact hn3 i j _ tag r c hEq (List.prefix_append _ _)
    have hdisj_call : ∀ {r q : Fin 7}, r ≠ q → ∀ (fA fB : ℕ → ℕ → StrassenAddr),
        strassenNoSubTemp (path ++ [q]) fA → strassenNoSubTemp (path ++ [q]) fB →
        (∀ i j a b, fA i j ≠ M q a b) → (∀ i j a b, fB i j ≠ M q a b) →
        ∀ x ∈ (strassenCall k (path ++ [r]) fA fB (M r)).toFinset,
          x ∉ strassenMatSet (M q) h ∧ x ∉ strassenTempSet k (path ++ [q]) := by
      intro r q hne fA fB hnA hnB hneA hneB x hx
      rw [strassenCall_toFinset_eq] at hx
      simp only [Finset.mem_union] at hx
      constructor
      · intro hM; rcases mem_strassenMatSet.mp hM with ⟨a, _, b, _, rfl⟩
        rcases hx with ((h1 | h1) | h1) | h1
        · rcases mem_strassenMatSet.mp h1 with ⟨i, _, j, _, hEq⟩
          exact hneA i j a b hEq
        · rcases mem_strassenMatSet.mp h1 with ⟨i, _, j, _, hEq⟩
          exact hneB i j a b hEq
        · rcases mem_strassenMatSet.mp h1 with ⟨i, _, j, _, hEq⟩
          simp only [M, StrassenAddr.Temp.injEq, Fin.mk.injEq] at hEq; exact hne (Fin.ext hEq.2.1)
        · rcases mem_strassenTempSet_prefix h1 with ⟨w, _, _, _, hEq⟩
          simp only [M, StrassenAddr.Temp.injEq] at hEq
          have := congrArg List.length hEq.1; simp at this
      · intro hT; rcases mem_strassenTempSet_prefix hT with ⟨w, tag, a, b, rfl⟩
        rcases hx with ((h1 | h1) | h1) | h1
        · rcases mem_strassenMatSet.mp h1 with ⟨i, _, j, _, hEq⟩
          exact hnA i j _ tag a b hEq (List.prefix_append _ _)
        · rcases mem_strassenMatSet.mp h1 with ⟨i, _, j, _, hEq⟩
          exact hnB i j _ tag a b hEq (List.prefix_append _ _)
        · rcases mem_strassenMatSet.mp h1 with ⟨i, _, j, _, hEq⟩
          exact strassenNoSubTemp_child_tag path q _ i j _ tag a b hEq (List.prefix_append _ _)
        · exact Finset.disjoint_left.mp (strassenTempSet_disjoint_siblings hne) h1 hT
    -- Helper properties for parent inputs and S_t
    have hA_ne : ∀ (q : Fin 7) (dr dc i j a b : ℕ), inA (i + dr) (j + dc) ≠ M q a b :=
      fun q dr dc i j a b hEq ↦ hA _ _ path _ a b hEq (List.prefix_refl path)
    have hB_ne : ∀ (q : Fin 7) (dr dc i j a b : ℕ), inB (i + dr) (j + dc) ≠ M q a b :=
      fun q dr dc i j a b hEq ↦ hB _ _ path _ a b hEq (List.prefix_refl path)
    have hS_ne : ∀ (q : Fin 7) (t : Fin 10) (i j a b : ℕ), S t i j ≠ M q a b :=
      fun q t i j a b hEq ↦ by simp only [S, M, StrassenAddr.Temp.injEq, Fin.mk.injEq] at hEq; omega
    have hnoA : ∀ (q : Fin 7) (dr dc : ℕ), strassenNoSubTemp (path ++ [q]) (fun i j ↦ inA (i +
      dr) (j + dc)) :=
      fun q dr dc ↦ strassenNoSubTemp_child_of_parent hA q dr dc
    have hnoB : ∀ (q : Fin 7) (dr dc : ℕ), strassenNoSubTemp (path ++ [q]) (fun i j ↦ inB (i +
      dr) (j + dc)) :=
      fun q dr dc ↦ strassenNoSubTemp_child_of_parent hB q dr dc
    have hpref : ∀ (P R : List StrassenAddr),
        strassenCall (k + 1) path inA inB out = P ++ R →
        P.toFinset ⊆ (strassenCall (k + 1) path inA inB out).toFinset :=
      fun P R hEq ↦ by rw [hEq, List.toFinset_append]; exact Finset.subset_union_left
    have hstep_add2 : ∀ (P : List StrassenAddr) (f₁ f₂ out' : ℕ → ℕ → StrassenAddr),
        (P ++ strassenAdd2 f₁ f₂ out' h).toFinset ⊆ (strassenCall (k +
          1) path inA inB out).toFinset →
        traceDmd (P ++ strassenAdd2 f₁ f₂ out' h) ≤
          traceDmd P + 30 * (4 : ℝ) ^ k * (Real.sqrt 7) ^ k := fun P f₁ f₂ out' hsub ↦ by
      have h1 := hstep_card P (strassenAdd2 f₁ f₂ out' h) 3 hsub
        ((Finset.card_le_card Finset.inter_subset_right).trans (strassenAdd2_card_le f₁ f₂ out' h))
      have h2 := hadd2_dmd f₁ f₂ out'
      push_cast at h1; linarith only [h1, h2]
    have hstep_add4 : ∀ (P : List StrassenAddr) (f₁ f₂ f₃ f₄ out' : ℕ → ℕ → StrassenAddr),
        (P ++ strassenAdd4 f₁ f₂ f₃ f₄ out' h).toFinset ⊆
          (strassenCall (k + 1) path inA inB out).toFinset →
        traceDmd (P ++ strassenAdd4 f₁ f₂ f₃ f₄ out' h) ≤
          traceDmd P + 55 * (4 : ℝ) ^ k * (Real.sqrt 7) ^ k :=
      fun P f₁ f₂ f₃ f₄ out' hsub ↦ by
        have h1 := hstep_card P (strassenAdd4 f₁ f₂ f₃ f₄ out' h) 5 hsub
          ((Finset.card_le_card Finset.inter_subset_right).trans
            (strassenAdd4_card_le f₁ f₂ f₃ f₄ out' h))
        have h2 := hadd4_dmd f₁ f₂ f₃ f₄ out'
        push_cast at h1; linarith only [h1, h2]
    -- Chain all 21 blocks!
    -- Total constant across 21 blocks:
    --   7 recursive calls: 7 * (500 * 4^k * √7^k) + 7 * 16 * 4^k * √7^k = (3500 + 112) * 4^k * √7^k
    --   12 add2 blocks (L0..L9, O1, O2): L0 is 6, remaining 11 are ≤ 30 each => 6 + 330 = 336
    --   2 add4 blocks (O0, O3): 2 * 55 = 110
    --   Grand total: (3500 + 112 + 336 + 110) = 4058 * 4^k * √7^k
    --   Compare with RHS: 500 * 4^(k+1) * (√7)^(k+1) = 2000 * √7 * 4^k * √7^k > 5291 * 4^k * √7^k!!
    have hstep_rec : ∀ (P : List StrassenAddr) (q : Fin 7) (fA fB : ℕ → ℕ → StrassenAddr),
        (P ++ strassenCall k (path ++ [q]) fA fB (M q)).toFinset ⊆
          (strassenCall (k + 1) path inA inB out).toFinset →
        strassenNoSubTemp (path ++ [q]) fA → strassenNoSubTemp (path ++ [q]) fB →
        (∀ x ∈ P.toFinset, x ∉ strassenMatSet (M q) h ∧ x ∉ strassenTempSet k (path ++ [q])) →
        traceDmd (P ++ strassenCall k (path ++ [q]) fA fB (M q)) ≤
          traceDmd P + 516 * (4 : ℝ) ^ k * (Real.sqrt 7) ^ k := fun P q fA fB hsub hnA hnB hPd ↦ by
      have h1 := hstep_card P (strassenCall k (path ++ [q]) fA fB (M q)) 2 hsub
        (hcall_inter P q fA fB hPd)
      have h2 := ih (path ++ [q]) fA fB (M q) hnA hnB (strassenNoSubTemp_child_tag path q _)
      push_cast at h1; linarith only [h1, h2]
    have hsub_all : ∀ (U V : List StrassenAddr) (q : Fin 7),
        (∀ x ∈ U.toFinset, x ∉ strassenMatSet (M q) h ∧ x ∉ strassenTempSet k (path ++ [q])) →
        (∀ x ∈ V.toFinset, x ∉ strassenMatSet (M q) h ∧ x ∉ strassenTempSet k (path ++ [q])) →
        ∀ x ∈ (U ++ V).toFinset, x ∉ strassenMatSet (M q) h ∧ x ∉ strassenTempSet k (path ++ [q]) :=
      fun U V q hU hV x hx ↦ by
        rw [List.toFinset_append, Finset.mem_union] at hx
        exact hx.elim (hU x) (hV x)
    have hL_ok : ∀ (q : Fin 7),
        (∀ x ∈ L0.toFinset, x ∉ strassenMatSet (M q) h ∧ x ∉ strassenTempSet k (path ++ [q])) ∧
        (∀ x ∈ L1.toFinset, x ∉ strassenMatSet (M q) h ∧ x ∉ strassenTempSet k (path ++ [q])) ∧
        (∀ x ∈ L2.toFinset, x ∉ strassenMatSet (M q) h ∧ x ∉ strassenTempSet k (path ++ [q])) ∧
        (∀ x ∈ L3.toFinset, x ∉ strassenMatSet (M q) h ∧ x ∉ strassenTempSet k (path ++ [q])) ∧
        (∀ x ∈ L4.toFinset, x ∉ strassenMatSet (M q) h ∧ x ∉ strassenTempSet k (path ++ [q])) ∧
        (∀ x ∈ L5.toFinset, x ∉ strassenMatSet (M q) h ∧ x ∉ strassenTempSet k (path ++ [q])) ∧
        (∀ x ∈ L6.toFinset, x ∉ strassenMatSet (M q) h ∧ x ∉ strassenTempSet k (path ++ [q])) ∧
        (∀ x ∈ L7.toFinset, x ∉ strassenMatSet (M q) h ∧ x ∉ strassenTempSet k (path ++ [q])) ∧
        (∀ x ∈ L8.toFinset, x ∉ strassenMatSet (M q) h ∧ x ∉ strassenTempSet k (path ++ [q])) ∧
        (∀ x ∈ L9.toFinset, x ∉ strassenMatSet (M q) h ∧ x ∉ strassenTempSet k (path ++ [q])) :=
          fun q ↦
      ⟨hdisj_add2 q A11 A22 (S 0) (by simpa [A11] using hnoA q 0 0)
        (by simpa [A22] using hnoA q h h)
          (strassenNoSubTemp_child_tag path q _) (fun _ _ ↦ hA_ne q 0 0 _ _)
            (fun _ _ ↦ hA_ne q h h _ _)
          (hS_ne q 0),
       hdisj_add2 q B11 B22 (S 1) (by simpa [B11] using hnoB q 0 0)
         (by simpa [B22] using hnoB q h h)
          (strassenNoSubTemp_child_tag path q _) (fun _ _ ↦ hB_ne q 0 0 _ _)
            (fun _ _ ↦ hB_ne q h h _ _)
          (hS_ne q 1),
       hdisj_add2 q A21 A22 (S 2) (by simpa [A21] using hnoA q h 0)
         (by simpa [A22] using hnoA q h h)
          (strassenNoSubTemp_child_tag path q _) (fun _ _ ↦ hA_ne q h 0 _ _)
            (fun _ _ ↦ hA_ne q h h _ _)
          (hS_ne q 2),
       hdisj_add2 q B12 B22 (S 3) (by simpa [B12] using hnoB q 0 h)
         (by simpa [B22] using hnoB q h h)
          (strassenNoSubTemp_child_tag path q _) (fun _ _ ↦ hB_ne q 0 h _ _)
            (fun _ _ ↦ hB_ne q h h _ _)
          (hS_ne q 3),
       hdisj_add2 q B21 B11 (S 4) (by simpa [B21] using hnoB q h 0)
         (by simpa [B11] using hnoB q 0 0)
          (strassenNoSubTemp_child_tag path q _) (fun _ _ ↦ hB_ne q h 0 _ _)
            (fun _ _ ↦ hB_ne q 0 0 _ _)
          (hS_ne q 4),
       hdisj_add2 q A11 A12 (S 5) (by simpa [A11] using hnoA q 0 0)
         (by simpa [A12] using hnoA q 0 h)
          (strassenNoSubTemp_child_tag path q _) (fun _ _ ↦ hA_ne q 0 0 _ _)
            (fun _ _ ↦ hA_ne q 0 h _ _)
          (hS_ne q 5),
       hdisj_add2 q A21 A11 (S 6) (by simpa [A21] using hnoA q h 0)
         (by simpa [A11] using hnoA q 0 0)
          (strassenNoSubTemp_child_tag path q _) (fun _ _ ↦ hA_ne q h 0 _ _)
            (fun _ _ ↦ hA_ne q 0 0 _ _)
          (hS_ne q 6),
       hdisj_add2 q B11 B12 (S 7) (by simpa [B11] using hnoB q 0 0)
         (by simpa [B12] using hnoB q 0 h)
          (strassenNoSubTemp_child_tag path q _) (fun _ _ ↦ hB_ne q 0 0 _ _)
            (fun _ _ ↦ hB_ne q 0 h _ _)
          (hS_ne q 7),
       hdisj_add2 q A12 A22 (S 8) (by simpa [A12] using hnoA q 0 h)
         (by simpa [A22] using hnoA q h h)
          (strassenNoSubTemp_child_tag path q _) (fun _ _ ↦ hA_ne q 0 h _ _)
            (fun _ _ ↦ hA_ne q h h _ _)
          (hS_ne q 8),
       hdisj_add2 q B21 B22 (S 9) (by simpa [B21] using hnoB q h 0)
         (by simpa [B22] using hnoB q h h)
          (strassenNoSubTemp_child_tag path q _) (fun _ _ ↦ hB_ne q h 0 _ _)
            (fun _ _ ↦ hB_ne q h h _ _)
          (hS_ne q 9)⟩
    have hC0_ok : ∀ q : Fin 7, (0 : Fin 7) ≠ q →
        ∀ x ∈ C0.toFinset, x ∉ strassenMatSet (M q) h ∧ x ∉ strassenTempSet k (path ++ [q]) :=
          fun q hne ↦
      hdisj_call hne (S 0) (S 1) (strassenNoSubTemp_child_tag path q _)
        (strassenNoSubTemp_child_tag path q _)
        (hS_ne q 0) (hS_ne q 1)
    have hC1_ok : ∀ q : Fin 7, (1 : Fin 7) ≠ q →
        ∀ x ∈ C1.toFinset, x ∉ strassenMatSet (M q) h ∧ x ∉ strassenTempSet k (path ++ [q]) :=
          fun q hne ↦
      hdisj_call hne (S 2) B11 (strassenNoSubTemp_child_tag path q _)
        (by simpa [B11] using hnoB q 0 0)
        (hS_ne q 2) (fun _ _ ↦ hB_ne q 0 0 _ _)
    have hC2_ok : ∀ q : Fin 7, (2 : Fin 7) ≠ q →
        ∀ x ∈ C2.toFinset, x ∉ strassenMatSet (M q) h ∧ x ∉ strassenTempSet k (path ++ [q]) :=
          fun q hne ↦
      hdisj_call hne A11 (S 3) (by simpa [A11] using hnoA q 0 0)
        (strassenNoSubTemp_child_tag path q _)
        (fun _ _ ↦ hA_ne q 0 0 _ _) (hS_ne q 3)
    have hC3_ok : ∀ q : Fin 7, (3 : Fin 7) ≠ q →
        ∀ x ∈ C3.toFinset, x ∉ strassenMatSet (M q) h ∧ x ∉ strassenTempSet k (path ++ [q]) :=
          fun q hne ↦
      hdisj_call hne A22 (S 4) (by simpa [A22] using hnoA q h h)
        (strassenNoSubTemp_child_tag path q _)
        (fun _ _ ↦ hA_ne q h h _ _) (hS_ne q 4)
    have hC4_ok : ∀ q : Fin 7, (4 : Fin 7) ≠ q →
        ∀ x ∈ C4.toFinset, x ∉ strassenMatSet (M q) h ∧ x ∉ strassenTempSet k (path ++ [q]) :=
          fun q hne ↦
      hdisj_call hne (S 5) B22 (strassenNoSubTemp_child_tag path q _)
        (by simpa [B22] using hnoB q h h)
        (hS_ne q 5) (fun _ _ ↦ hB_ne q h h _ _)
    have hC5_ok : ∀ q : Fin 7, (5 : Fin 7) ≠ q →
        ∀ x ∈ C5.toFinset, x ∉ strassenMatSet (M q) h ∧ x ∉ strassenTempSet k (path ++ [q]) :=
          fun q hne ↦
      hdisj_call hne (S 6) (S 7) (strassenNoSubTemp_child_tag path q _)
        (strassenNoSubTemp_child_tag path q _)
        (hS_ne q 6) (hS_ne q 7)
    rw [hfull]
    have t0 : traceDmd L0 ≤ 6 * (4 : ℝ) ^ k * (Real.sqrt 7) ^ k := hadd2_dmd A11 A22 (S 0)
    have t1 : traceDmd (L0 ++ L1) ≤ traceDmd L0 + 30 * (4 : ℝ) ^ k * (Real.sqrt 7) ^ k :=
      hstep_add2 L0 B11 B22 (S 1) (hpref (L0 ++ L1) (C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++
        C4 ++ L6 ++ L7 ++ C5 ++ L8 ++ L9 ++ C6 ++ O0 ++ O1 ++ O2 ++ O3)
        (by rw [hfull]; simp only [List.append_assoc]))
    have t2 : traceDmd (L0 ++ L1 ++ C0) ≤
        traceDmd (L0 ++ L1) + 516 * (4 : ℝ) ^ k * (Real.sqrt 7) ^ k :=
      hstep_rec (L0 ++ L1) 0 (S 0) (S 1)
        (hpref (L0 ++ L1 ++ C0) (L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5 ++
          L8 ++ L9 ++ C6 ++ O0 ++ O1 ++ O2 ++ O3) (by rw [hfull]; simp only [List.append_assoc]))
        (strassenNoSubTemp_child_tag path 0 _) (strassenNoSubTemp_child_tag path 0 _)
        (hsub_all _ _ 0 (hL_ok 0).1 (hL_ok 0).2.1)
    have t3 : traceDmd (L0 ++ L1 ++ C0 ++ L2) ≤
        traceDmd (L0 ++ L1 ++ C0) + 30 * (4 : ℝ) ^ k * (Real.sqrt 7) ^ k :=
      hstep_add2 (L0 ++ L1 ++ C0) A21 A22 (S 2)
        (hpref (L0 ++ L1 ++ C0 ++ L2) (C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5 ++
          L8 ++ L9 ++ C6 ++ O0 ++ O1 ++ O2 ++ O3) (by rw [hfull]; simp only [List.append_assoc]))
    have t4 : traceDmd (L0 ++ L1 ++ C0 ++ L2 ++ C1) ≤
        traceDmd (L0 ++ L1 ++ C0 ++ L2) + 516 * (4 : ℝ) ^ k * (Real.sqrt 7) ^ k :=
      hstep_rec (L0 ++ L1 ++ C0 ++ L2) 1 (S 2) B11
        (hpref (L0 ++ L1 ++ C0 ++ L2 ++ C1) (L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5 ++
          L8 ++ L9 ++ C6 ++ O0 ++ O1 ++ O2 ++ O3) (by rw [hfull]; simp only [List.append_assoc]))
        (strassenNoSubTemp_child_tag path 1 _) (by simpa [B11] using hnoB 1 0 0)
        (hsub_all _ _ 1 (hsub_all _ _ 1 (hsub_all _ _ 1 (hL_ok 1).1 (hL_ok 1).2.1)
          (hC0_ok 1 (by decide))) (hL_ok 1).2.2.1)
    have t5 : traceDmd (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3) ≤
        traceDmd (L0 ++ L1 ++ C0 ++ L2 ++ C1) + 30 * (4 : ℝ) ^ k * (Real.sqrt 7) ^ k :=
      hstep_add2 (L0 ++ L1 ++ C0 ++ L2 ++ C1) B12 B22 (S 3)
        (hpref (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3) (C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5 ++
          L8 ++ L9 ++ C6 ++ O0 ++ O1 ++ O2 ++ O3) (by rw [hfull]; simp only [List.append_assoc]))
    have t6 : traceDmd (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2) ≤
        traceDmd (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3) + 516 * (4 : ℝ) ^ k * (Real.sqrt 7) ^ k :=
      hstep_rec (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3) 2 A11 (S 3)
        (hpref (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2) (L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5 ++
          L8 ++ L9 ++ C6 ++ O0 ++ O1 ++ O2 ++ O3) (by rw [hfull]; simp only [List.append_assoc]))
        (by simpa [A11] using hnoA 2 0 0) (strassenNoSubTemp_child_tag path 2 _)
        (hsub_all _ _ 2 (hsub_all _ _ 2 (hsub_all _ _ 2 (hsub_all _ _ 2 (hsub_all _ _ 2
          (hL_ok 2).1 (hL_ok 2).2.1) (hC0_ok 2 (by decide))) (hL_ok 2).2.2.1)
          (hC1_ok 2 (by decide))) (hL_ok 2).2.2.2.1)
    have t7 : traceDmd (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4) ≤
        traceDmd (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2) + 30 * (4 : ℝ) ^ k * (Real.sqrt 7) ^ k :=
      hstep_add2 (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2) B21 B11 (S 4)
        (hpref (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4) (C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5 ++
          L8 ++ L9 ++ C6 ++ O0 ++ O1 ++ O2 ++ O3) (by rw [hfull]; simp only [List.append_assoc]))
    have t8 : traceDmd (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3) ≤
        traceDmd (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4) +
          516 * (4 : ℝ) ^ k * (Real.sqrt 7) ^ k :=
      hstep_rec (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4) 3 A22 (S 4)
        (hpref (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3)
          (L5 ++ C4 ++ L6 ++ L7 ++ C5 ++ L8 ++ L9 ++ C6 ++ O0 ++ O1 ++ O2 ++ O3)
          (by rw [hfull]; simp only [List.append_assoc]))
        (by simpa [A22] using hnoA 3 h h) (strassenNoSubTemp_child_tag path 3 _)
        (hsub_all _ _ 3 (hsub_all _ _ 3 (hsub_all _ _ 3 (hsub_all _ _ 3 (hsub_all _ _ 3
          (hsub_all _ _ 3 (hsub_all _ _ 3 (hL_ok 3).1 (hL_ok 3).2.1) (hC0_ok 3 (by decide)))
          (hL_ok 3).2.2.1) (hC1_ok 3 (by decide))) (hL_ok 3).2.2.2.1) (hC2_ok 3 (by decide)))
          (hL_ok 3).2.2.2.2.1)
    have t9 : traceDmd (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5) ≤
        traceDmd (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3) +
          30 * (4 : ℝ) ^ k * (Real.sqrt 7) ^ k :=
      hstep_add2 (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3) A11 A12 (S 5)
        (hpref (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5)
          (C4 ++ L6 ++ L7 ++ C5 ++ L8 ++ L9 ++ C6 ++ O0 ++ O1 ++ O2 ++ O3)
          (by rw [hfull]; simp only [List.append_assoc]))
    have t10 : traceDmd (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4) ≤
        traceDmd (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5) +
          516 * (4 : ℝ) ^ k * (Real.sqrt 7) ^ k :=
      hstep_rec (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5) 4 (S 5) B22
        (hpref (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4)
          (L6 ++ L7 ++ C5 ++ L8 ++ L9 ++ C6 ++ O0 ++ O1 ++ O2 ++ O3)
          (by rw [hfull]; simp only [List.append_assoc]))
        (strassenNoSubTemp_child_tag path 4 _) (by simpa [B22] using hnoB 4 h h)
        (hsub_all _ _ 4 (hsub_all _ _ 4 (hsub_all _ _ 4 (hsub_all _ _ 4 (hsub_all _ _ 4
          (hsub_all _ _ 4 (hsub_all _ _ 4 (hsub_all _ _ 4 (hsub_all _ _ 4
          (hL_ok 4).1 (hL_ok 4).2.1) (hC0_ok 4 (by decide))) (hL_ok 4).2.2.1)
          (hC1_ok 4 (by decide))) (hL_ok 4).2.2.2.1) (hC2_ok 4 (by decide)))
          (hL_ok 4).2.2.2.2.1) (hC3_ok 4 (by decide))) (hL_ok 4).2.2.2.2.2.1)
    have t11 : traceDmd (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6) ≤
        traceDmd (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4) +
          30 * (4 : ℝ) ^ k * (Real.sqrt 7) ^ k :=
      hstep_add2 (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4)
        A21 A11 (S 6) (hpref (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6)
          (L7 ++ C5 ++ L8 ++ L9 ++ C6 ++ O0 ++ O1 ++ O2 ++ O3)
          (by rw [hfull]; simp only [List.append_assoc]))
    have t12 : traceDmd
        (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7) ≤
        traceDmd (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6) +
          30 * (4 : ℝ) ^ k * (Real.sqrt 7) ^ k :=
      hstep_add2 (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6)
        B11 B12 (S 7) (hpref
          (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7)
          (C5 ++ L8 ++ L9 ++ C6 ++ O0 ++ O1 ++ O2 ++ O3)
          (by rw [hfull]; simp only [List.append_assoc]))
    have t13 : traceDmd
        (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5) ≤
        traceDmd (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7) +
          516 * (4 : ℝ) ^ k * (Real.sqrt 7) ^ k :=
      hstep_rec
        (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7) 5 (S 6) (S 7)
        (hpref (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5)
          (L8 ++ L9 ++ C6 ++ O0 ++ O1 ++ O2 ++ O3) (by rw [hfull]; simp only [List.append_assoc]))
        (strassenNoSubTemp_child_tag path 5 _) (strassenNoSubTemp_child_tag path 5 _)
        (hsub_all _ _ 5 (hsub_all _ _ 5 (hsub_all _ _ 5 (hsub_all _ _ 5 (hsub_all _ _ 5
          (hsub_all _ _ 5 (hsub_all _ _ 5 (hsub_all _ _ 5 (hsub_all _ _ 5 (hsub_all _ _ 5
          (hsub_all _ _ 5 (hsub_all _ _ 5 (hL_ok 5).1 (hL_ok 5).2.1) (hC0_ok 5 (by decide)))
          (hL_ok 5).2.2.1) (hC1_ok 5 (by decide))) (hL_ok 5).2.2.2.1) (hC2_ok 5 (by decide)))
          (hL_ok 5).2.2.2.2.1) (hC3_ok 5 (by decide))) (hL_ok 5).2.2.2.2.2.1)
          (hC4_ok 5 (by decide))) (hL_ok 5).2.2.2.2.2.2.1) (hL_ok 5).2.2.2.2.2.2.2.1)
    have t14 : traceDmd
        (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5 ++ L8) ≤
        traceDmd
          (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5) +
          30 * (4 : ℝ) ^ k * (Real.sqrt 7) ^ k :=
      hstep_add2
        (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5)
        A12 A22 (S 8) (hpref
          (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5 ++ L8)
          (L9 ++ C6 ++ O0 ++ O1 ++ O2 ++ O3) (by rw [hfull]; simp only [List.append_assoc]))
    have t15 : traceDmd
        (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5 ++
          L8 ++ L9) ≤
        traceDmd
          (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5 ++ L8) +
          30 * (4 : ℝ) ^ k * (Real.sqrt 7) ^ k :=
      hstep_add2
        (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5 ++ L8)
        B21 B22 (S 9) (hpref
          (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5 ++
            L8 ++ L9)
          (C6 ++ O0 ++ O1 ++ O2 ++ O3) (by rw [hfull]; simp only [List.append_assoc]))
    have t16 : traceDmd
        (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5 ++
          L8 ++ L9 ++ C6) ≤
        traceDmd
          (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5 ++
            L8 ++ L9) +
          516 * (4 : ℝ) ^ k * (Real.sqrt 7) ^ k :=
      hstep_rec
        (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5 ++
          L8 ++ L9) 6 (S 8) (S 9)
        (hpref
          (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5 ++
            L8 ++ L9 ++ C6)
          (O0 ++ O1 ++ O2 ++ O3) (by rw [hfull]; simp only [List.append_assoc]))
        (strassenNoSubTemp_child_tag path 6 _) (strassenNoSubTemp_child_tag path 6 _)
        (hsub_all _ _ 6 (hsub_all _ _ 6 (hsub_all _ _ 6 (hsub_all _ _ 6 (hsub_all _ _ 6
          (hsub_all _ _ 6 (hsub_all _ _ 6 (hsub_all _ _ 6 (hsub_all _ _ 6 (hsub_all _ _ 6
          (hsub_all _ _ 6 (hsub_all _ _ 6 (hsub_all _ _ 6 (hsub_all _ _ 6 (hsub_all _ _ 6
          (hL_ok 6).1 (hL_ok 6).2.1) (hC0_ok 6 (by decide))) (hL_ok 6).2.2.1)
          (hC1_ok 6 (by decide))) (hL_ok 6).2.2.2.1) (hC2_ok 6 (by decide)))
          (hL_ok 6).2.2.2.2.1) (hC3_ok 6 (by decide))) (hL_ok 6).2.2.2.2.2.1)
          (hC4_ok 6 (by decide))) (hL_ok 6).2.2.2.2.2.2.1) (hL_ok 6).2.2.2.2.2.2.2.1)
          (hC5_ok 6 (by decide))) (hL_ok 6).2.2.2.2.2.2.2.2.1) (hL_ok 6).2.2.2.2.2.2.2.2.2)
    have t17 : traceDmd
        (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5 ++
          L8 ++ L9 ++ C6 ++ O0) ≤
        traceDmd
          (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5 ++
            L8 ++ L9 ++ C6) +
          55 * (4 : ℝ) ^ k * (Real.sqrt 7) ^ k :=
      hstep_add4
        (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5 ++
          L8 ++ L9 ++ C6) (M 0) (M 3) (M 4) (M 6) C11
        (hpref
          (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5 ++
            L8 ++ L9 ++ C6 ++ O0)
          (O1 ++ O2 ++ O3) (by rw [hfull]; simp only [List.append_assoc]))
    have t18 : traceDmd
        (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5 ++
          L8 ++ L9 ++ C6 ++ O0 ++ O1) ≤
        traceDmd
          (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5 ++
            L8 ++ L9 ++ C6 ++ O0) +
          30 * (4 : ℝ) ^ k * (Real.sqrt 7) ^ k :=
      hstep_add2
        (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5 ++
          L8 ++ L9 ++ C6 ++ O0) (M 2) (M 4) C12
        (hpref
          (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5 ++
            L8 ++ L9 ++ C6 ++ O0 ++ O1)
          (O2 ++ O3) (by rw [hfull]; simp only [List.append_assoc]))
    have t19 : traceDmd
        (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5 ++
          L8 ++ L9 ++ C6 ++ O0 ++ O1 ++ O2) ≤
        traceDmd
          (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5 ++
            L8 ++ L9 ++ C6 ++ O0 ++ O1) +
          30 * (4 : ℝ) ^ k * (Real.sqrt 7) ^ k :=
      hstep_add2
        (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5 ++
          L8 ++ L9 ++ C6 ++ O0 ++ O1) (M 1) (M 3) C21
        (hpref
          (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5 ++
            L8 ++ L9 ++ C6 ++ O0 ++ O1 ++ O2)
          O3 hfull)
    have t20 : traceDmd
        (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5 ++
          L8 ++ L9 ++ C6 ++ O0 ++ O1 ++ O2 ++ O3) ≤
        traceDmd
          (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5 ++
            L8 ++ L9 ++ C6 ++ O0 ++ O1 ++ O2) +
          55 * (4 : ℝ) ^ k * (Real.sqrt 7) ^ k :=
      hstep_add4
        (L0 ++ L1 ++ C0 ++ L2 ++ C1 ++ L3 ++ C2 ++ L4 ++ C3 ++ L5 ++ C4 ++ L6 ++ L7 ++ C5 ++
          L8 ++ L9 ++ C6 ++ O0 ++ O1 ++ O2) (M 0) (M 1) (M 2) (M 5) C22
        (by rw [← hfull])
    have hs7 : (2.6 : ℝ) < Real.sqrt 7 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hnn : (0 : ℝ) ≤ (4 : ℝ) ^ k * (Real.sqrt 7) ^ k := by positivity
    rw [pow_succ (4 : ℝ), pow_succ (Real.sqrt 7)]
    have hscale : 4058 * ((4 : ℝ) ^ k * (Real.sqrt 7) ^ k) ≤
        500 * ((4 : ℝ) ^ k * 4 * ((Real.sqrt 7) ^ k * Real.sqrt 7)) := by
      have h1 : (4058 : ℝ) ≤ 2000 * Real.sqrt 7 := by linarith only [hs7]
      calc 4058 * ((4 : ℝ) ^ k * (Real.sqrt 7) ^ k)
          ≤ (2000 * Real.sqrt 7) * ((4 : ℝ) ^ k * (Real.sqrt 7) ^ k) :=
            mul_le_mul_of_nonneg_right h1 hnn
        _ = 500 * ((4 : ℝ) ^ k * 4 * ((Real.sqrt 7) ^ k * Real.sqrt 7)) := by ring
    linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17,
      t18, t19, t20, hscale]

/-- **Theorem 6 (Sound Repaired `O(N^{2 + log₂(7)/2})` Upper Bound on `strassenTrace k`)**:
`traceDmd (strassenTrace k) ≤ 500 * (2^k)^(2 + log₂(7)/2)` for all `k : ℕ`. -/
theorem strassenTrace_dmd_le (k : ℕ) :
    traceDmd (strassenTrace k) ≤
      500 * ((2 ^ k : ℕ) : ℝ) ^ (2 + Real.log 7 / Real.log 2 / 2) := by
  rw [strassen_rpow_eq]
  exact strassenCall_dmd_le k [] StrassenAddr.A StrassenAddr.B StrassenAddr.Out
    (fun _ _ _ _ _ _ h ↦ StrassenAddr.noConfusion h)
    (fun _ _ _ _ _ _ h ↦ StrassenAddr.noConfusion h)
    (fun _ _ _ _ _ _ h ↦ StrassenAddr.noConfusion h)

end StrassenNaive

end Papers.arxiv_2203_02536
