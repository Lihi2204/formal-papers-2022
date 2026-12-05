module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Hammer, Zbyněk Křivka, "Practical
   Aspects of Membership Problem of Watson-Crick Context-free Grammars", arXiv:2209.03655,
   https://arxiv.org/abs/2209.03655, DOI: https://doi.org/10.4204/EPTCS.367.7. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03655.WKCYK
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# WK-CYK Complexity Bounds and Non-Vacuity Witnesses

Exact operation-count complexity bounds for WK-CYK (Section 3 Remarks 1–2, `main.tex:107-115`)
and a concrete non-vacuity witness for a non-trivial WK-CNF grammar (`{aⁿ bⁿ | n ≥ 1}`).

## Main definitions

* `computeSetSplitCount`, `cellCallCount`, `setsConstructionCallCount`, `wkCYKMainRuleChecks`:
  exact work-count measures for WK-CYK (`main.tex:115`).
* `originalOuterIters`, `tightOuterIters`: outer `(y, β)` loop iteration counts (`main.tex:111`).
* `wkCNFSampleAnBn`: concrete WK-CNF grammar for `{aⁿ bⁿ | n ≥ 1}`.

## Main results

* `tightOuterIters_lt_original`: the tightened `β` loop strictly reduces outer `(y, β)`
  iterations for every `n ≥ 1` (`main.tex:111`).
* `computeSetSplitCount_le`, `setsConstructionCallCount_le`, `wkCYKMainRuleChecks_le`: `O(n²)`
  splits per `ComputeSet`, `O(n⁴)` `ComputeSet` calls, and `O(n⁶ · R)` total rule evaluations
  (`main.tex:115`).
* `wkCYK_nonvacuity_witness`: concrete acceptance and rejection witness via `wkCYK`.
-/

public section

namespace Papers.arxiv_2209_03655

/-- Exact number of binary split pairs `(L, R)` scanned by `computeSet` on cell `(α, β)`. -/
@[expose] def computeSetSplitCount (α β : ℕ) : ℕ :=
  if α = 0 then β - 1
  else if β = 0 then α - 1
  else 2 + (α - 1) * (β - 1) + 2 * (α - 1) + 2 * (β - 1)

/-- Number of `ComputeSet` calls made by `SetsConstruction` for a single `(α, β)` pair on input
length `n`. -/
@[expose] def cellCallCount (n α β : ℕ) : ℕ :=
  if α = 0 then n + 1 - β
  else if β = 0 then n + 1 - α
  else (n + 1 - α) * (n + 1 - β)

/-- Total number of `ComputeSet` calls made by the tightened `SetsConstruction` on input length
`n` (`main.tex:115, 437-455`). -/
@[expose] def setsConstructionCallCount (n : ℕ) : ℕ :=
  ∑ y ∈ Finset.Icc 2 (2 * n),
    ∑ β ∈ Finset.Icc (y - n) (min n y), cellCallCount n (y - β) β

/-- Total number of rule evaluations in the main loop of WK-CYK on input length `n` and `R` rules
(`main.tex:115`). -/
@[expose] def wkCYKMainRuleChecks (n R : ℕ) : ℕ :=
  ∑ y ∈ Finset.Icc 2 (2 * n),
    ∑ β ∈ Finset.Icc (y - n) (min n y),
      cellCallCount n (y - β) β * computeSetSplitCount (y - β) β * R

/-- Number of outer `(y, β)` iterations in the original `SetsConstruction` (`main.tex:437-438`). -/
@[expose] def originalOuterIters (n : ℕ) : ℕ :=
  ∑ _y ∈ Finset.Icc 2 (2 * n), (n + 1)

/-- Number of outer `(y, β)` iterations in the tightened `SetsConstruction` (`main.tex:111`). -/
@[expose] def tightOuterIters (n : ℕ) : ℕ :=
  ∑ y ∈ Finset.Icc 2 (2 * n), (min n y + 1 - (y - n))

/-- **Section 3 Remark 2 (`main.tex:115`)**: `ComputeSet` examines `O(n²)` split pairs, bounded
explicitly by `(n + 1)²` for all `α, β ≤ n`. -/
theorem computeSetSplitCount_le {n α β : ℕ} (hα : α ≤ n) (hβ : β ≤ n) :
    computeSetSplitCount α β ≤ (n + 1) ^ 2 := by
  unfold computeSetSplitCount
  split_ifs with h1 h2
  · have : β - 1 ≤ n := by omega
    nlinarith
  · have : α - 1 ≤ n := by omega
    nlinarith
  · have hα1 : 1 ≤ α := Nat.pos_of_ne_zero h1
    have hβ1 : 1 ≤ β := Nat.pos_of_ne_zero h2
    zify [hα1, hβ1]
    nlinarith

/-- Each `(α, β)` pair generates at most `(n + 1)²` calls to `ComputeSet`. -/
theorem cellCallCount_le (n α β : ℕ) : cellCallCount n α β ≤ (n + 1) ^ 2 := by
  unfold cellCallCount
  split_ifs <;> nlinarith [Nat.sub_le (n + 1) α, Nat.sub_le (n + 1) β]

/-- **Section 3 Remark 1 efficiency gain (`main.tex:111`)**: the tightened `β` loop executes
strictly fewer outer `(y, β)` iterations than the original `0 ≤ β ≤ n` loop for every `n ≥ 1`. -/
theorem tightOuterIters_lt_original {n : ℕ} (hn : 1 ≤ n) :
    tightOuterIters n < originalOuterIters n := by
  unfold tightOuterIters originalOuterIters
  apply Finset.sum_lt_sum
  · intro y hy
    simp only [Finset.mem_Icc] at hy
    omega
  · refine ⟨2 * n, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
    omega

/-- Number of outer `(y, β)` iterations in the tightened loop is bounded by `(n + 1)²`. -/
theorem tightOuterIters_le (n : ℕ) : tightOuterIters n ≤ (n + 1) ^ 2 := by
  have hcard : ∀ y ∈ Finset.Icc 2 (2 * n),
      min n y + 1 - (y - n) = (Finset.Icc (y - n) (min n y)).card := by
    intro y hy
    simp only [Finset.mem_Icc] at hy
    rw [Nat.card_Icc]
  have hsum : tightOuterIters n =
      ∑ y ∈ Finset.Icc 2 (2 * n), (Finset.Icc (y - n) (min n y)).card :=
    Finset.sum_congr rfl hcard
  rw [hsum]
  let S := (Finset.Icc 2 (2 * n)).sigma (fun y => Finset.Icc (y - n) (min n y))
  have hS : ∑ y ∈ Finset.Icc 2 (2 * n), (Finset.Icc (y - n) (min n y)).card = S.card :=
    (Finset.card_sigma _ _).symm
  rw [hS]
  let f : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.1 - p.2, p.2)
  have hinj : Set.InjOn f S := by
    rintro ⟨y₁, β₁⟩ h₁ ⟨y₂, β₂⟩ h₂ heq
    simp only [Finset.mem_coe, S, Finset.mem_sigma, Finset.mem_Icc] at h₁ h₂
    simp only [f, Prod.mk.injEq] at heq
    have hy : y₁ = y₂ := by omega
    subst hy
    have hβ : β₁ = β₂ := heq.2
    subst hβ
    rfl
  have hsub : S.image f ⊆ Finset.Icc 0 n ×ˢ Finset.Icc 0 n := by
    intro q hq
    obtain ⟨⟨y, β⟩, hp, rfl⟩ := Finset.mem_image.mp hq
    simp only [S, Finset.mem_sigma, Finset.mem_Icc] at hp
    simp only [f, Finset.mem_product, Finset.mem_Icc]
    omega
  calc
    S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 0 n ×ˢ Finset.Icc 0 n).card := Finset.card_le_card hsub
    _ = (n + 1) ^ 2 := by simp [Finset.card_product, Nat.card_Icc, sq]

/-- **Section 3 Remark 2 (`main.tex:115`)**: `SetsConstruction` invokes `ComputeSet` at most
`(n + 1)⁴` times (`O(n⁴)`). -/
theorem setsConstructionCallCount_le (n : ℕ) :
    setsConstructionCallCount n ≤ (n + 1) ^ 4 := by
  unfold setsConstructionCallCount
  calc
    ∑ y ∈ Finset.Icc 2 (2 * n), ∑ β ∈ Finset.Icc (y - n) (min n y), cellCallCount n (y - β) β
        ≤ ∑ y ∈ Finset.Icc 2 (2 * n), ∑ _β ∈ Finset.Icc (y - n) (min n y), (n + 1) ^ 2 := by
          apply Finset.sum_le_sum
          intro y _
          apply Finset.sum_le_sum
          intro β _
          exact cellCallCount_le n (y - β) β
    _ = tightOuterIters n * (n + 1) ^ 2 := by
          unfold tightOuterIters
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro y hy
          simp only [Finset.mem_Icc] at hy
          rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.card_Icc]
    _ ≤ (n + 1) ^ 2 * (n + 1) ^ 2 := Nat.mul_le_mul_right _ (tightOuterIters_le n)
    _ = (n + 1) ^ 4 := by ring

/-- **Section 3 Remark 2 (`main.tex:115`)**: total rule evaluations across the main loop of WK-CYK
are bounded by `(n + 1)⁶ · R`, formalizing the `O(n⁶ × R)` complexity bound. -/
theorem wkCYKMainRuleChecks_le (n R : ℕ) :
    wkCYKMainRuleChecks n R ≤ (n + 1) ^ 6 * R := by
  unfold wkCYKMainRuleChecks
  calc
    ∑ y ∈ Finset.Icc 2 (2 * n),
        ∑ β ∈ Finset.Icc (y - n) (min n y),
          cellCallCount n (y - β) β * computeSetSplitCount (y - β) β * R
        ≤ ∑ y ∈ Finset.Icc 2 (2 * n),
            ∑ β ∈ Finset.Icc (y - n) (min n y),
              cellCallCount n (y - β) β * ((n + 1) ^ 2 * R) := by
          apply Finset.sum_le_sum
          intro y hy
          apply Finset.sum_le_sum
          intro β hβ
          simp only [Finset.mem_Icc] at hy hβ
          rw [Nat.mul_assoc]
          exact Nat.mul_le_mul_left _
            (Nat.mul_le_mul_right R (computeSetSplitCount_le (by omega) (by omega)))
    _ = setsConstructionCallCount n * ((n + 1) ^ 2 * R) := by
          unfold setsConstructionCallCount
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.sum_mul]
    _ ≤ (n + 1) ^ 4 * ((n + 1) ^ 2 * R) :=
          Nat.mul_le_mul_right _ (setsConstructionCallCount_le n)
    _ = (n + 1) ^ 6 * R := by ring

/-! ### Non-vacuity witness for WK-CNF and WK-CYK -/

/-- Concrete WK-CNF grammar for the language `{aⁿ bⁿ | n ≥ 1}` (WK-CNF form of Appendix B
Grammar 6, `main.tex:547-556`), with non-terminals `0 = S, 1 = A, 2 = B, 3 = U_a, 4 = U_b,
5 = L_a, 6 = L_b, 7 = P_{b,a}`. -/
abbrev wkCNFSampleAnBn : WKCNFGrammar Char where
  NT := Fin 8
  initial := 0
  rules :=
    [ .upper 3 'a', .upper 4 'b', .lower 5 'a', .lower 6 'b',
      .node 7 4 5,
      .lower 2 'b', .node 2 6 2,
      .node 1 7 1, .node 1 7 2,
      .node 0 3 0, .node 0 3 1 ]
  nilRule := false
  initial_notMem_output := by simp

/-- Non-vacuity theorem: `wkCNFSampleAnBn` accepts `ab` and `aabb` and rejects `aa` and `ba`,
exercising both `wkCYK` (via `wkCYK_eq_true_iff`) and direct WK-CNF derivations. -/
theorem wkCYK_nonvacuity_witness :
    ['a', 'b'] ∈ wkCNFSampleAnBn.toWKCFG.language ∧
    ['a', 'a', 'b', 'b'] ∈ wkCNFSampleAnBn.toWKCFG.language ∧
    ['a', 'a'] ∉ wkCNFSampleAnBn.toWKCFG.language ∧
    ['b', 'a'] ∉ wkCNFSampleAnBn.toWKCFG.language := by
  have h3 : wkCNFSampleAnBn.toWKCFG.DerivesDS [.nonterminal 3] (['a'], []) :=
    (WKCNFGrammar.derivesDS_iff_of_ne_nil (G := wkCNFSampleAnBn) (Or.inl (by simp))).mpr
      (Or.inl ⟨'a', rfl, rfl, by simp⟩)
  have h4 : wkCNFSampleAnBn.toWKCFG.DerivesDS [.nonterminal 4] (['b'], []) :=
    (WKCNFGrammar.derivesDS_iff_of_ne_nil (G := wkCNFSampleAnBn) (Or.inl (by simp))).mpr
      (Or.inl ⟨'b', rfl, rfl, by simp⟩)
  have h5 : wkCNFSampleAnBn.toWKCFG.DerivesDS [.nonterminal 5] ([], ['a']) :=
    (WKCNFGrammar.derivesDS_iff_of_ne_nil (G := wkCNFSampleAnBn) (Or.inr (by simp))).mpr
      (Or.inr (Or.inl ⟨'a', rfl, rfl, by simp⟩))
  have h6 : wkCNFSampleAnBn.toWKCFG.DerivesDS [.nonterminal 6] ([], ['b']) :=
    (WKCNFGrammar.derivesDS_iff_of_ne_nil (G := wkCNFSampleAnBn) (Or.inr (by simp))).mpr
      (Or.inr (Or.inl ⟨'b', rfl, rfl, by simp⟩))
  have h7 : wkCNFSampleAnBn.toWKCFG.DerivesDS [.nonterminal 7] (['b'], ['a']) :=
    (WKCNFGrammar.derivesDS_iff_of_ne_nil (G := wkCNFSampleAnBn) (Or.inl (by simp))).mpr
      (Or.inr (Or.inr ⟨4, 5, ['b'], [], [], ['a'], by simp,
        Or.inl (by simp), Or.inr (by simp), rfl, rfl, h4, h5⟩))
  have h2_1 : wkCNFSampleAnBn.toWKCFG.DerivesDS [.nonterminal 2] ([], ['b']) :=
    (WKCNFGrammar.derivesDS_iff_of_ne_nil (G := wkCNFSampleAnBn) (Or.inr (by simp))).mpr
      (Or.inr (Or.inl ⟨'b', rfl, rfl, by simp⟩))
  have h2_2 : wkCNFSampleAnBn.toWKCFG.DerivesDS [.nonterminal 2] ([], ['b', 'b']) :=
    (WKCNFGrammar.derivesDS_iff_of_ne_nil (G := wkCNFSampleAnBn) (Or.inr (by simp))).mpr
      (Or.inr (Or.inr ⟨6, 2, [], [], ['b'], ['b'], by simp,
        Or.inr (by simp), Or.inr (by simp), rfl, rfl, h6, h2_1⟩))
  have h1_1 : wkCNFSampleAnBn.toWKCFG.DerivesDS [.nonterminal 1] (['b'], ['a', 'b', 'b']) :=
    (WKCNFGrammar.derivesDS_iff_of_ne_nil (G := wkCNFSampleAnBn) (Or.inl (by simp))).mpr
      (Or.inr (Or.inr ⟨7, 2, ['b'], [], ['a'], ['b', 'b'], by simp,
        Or.inl (by simp), Or.inr (by simp), rfl, rfl, h7, h2_2⟩))
  have h1_2 :
      wkCNFSampleAnBn.toWKCFG.DerivesDS [.nonterminal 1] (['b', 'b'], ['a', 'a', 'b', 'b']) :=
    (WKCNFGrammar.derivesDS_iff_of_ne_nil (G := wkCNFSampleAnBn) (Or.inl (by simp))).mpr
      (Or.inr (Or.inr ⟨7, 1, ['b'], ['b'], ['a'], ['a', 'b', 'b'], by simp,
        Or.inl (by simp), Or.inl (by simp), rfl, rfl, h7, h1_1⟩))
  have h0_1 :
      wkCNFSampleAnBn.toWKCFG.DerivesDS [.nonterminal 0] (['a', 'b', 'b'], ['a', 'a', 'b', 'b']) :=
    (WKCNFGrammar.derivesDS_iff_of_ne_nil (G := wkCNFSampleAnBn) (Or.inl (by simp))).mpr
      (Or.inr (Or.inr ⟨3, 1, ['a'], ['b', 'b'], [], ['a', 'a', 'b', 'b'], by simp,
        Or.inl (by simp), Or.inl (by simp), rfl, rfl, h3, h1_2⟩))
  have h0_2 :
      wkCNFSampleAnBn.toWKCFG.DerivesDS [.nonterminal 0]
        (['a', 'a', 'b', 'b'], ['a', 'a', 'b', 'b']) :=
    (WKCNFGrammar.derivesDS_iff_of_ne_nil (G := wkCNFSampleAnBn) (Or.inl (by simp))).mpr
      (Or.inr (Or.inr ⟨3, 0, ['a'], ['a', 'b', 'b'], [], ['a', 'a', 'b', 'b'], by simp,
        Or.inl (by simp), Or.inl (by simp), rfl, rfl, h3, h0_1⟩))
  refine ⟨(wkCYK_eq_true_iff wkCNFSampleAnBn ['a', 'b']).mp rfl,
    (WKCFG.mem_language_of_rho_eq (G := wkCNFSampleAnBn.toWKCFG) rfl).mpr h0_2, ?_, ?_⟩
  · intro h
    exact Bool.false_ne_true ((wkCYK_eq_true_iff wkCNFSampleAnBn ['a', 'a']).mpr h)
  · intro h
    exact Bool.false_ne_true ((wkCYK_eq_true_iff wkCNFSampleAnBn ['b', 'a']).mpr h)

end Papers.arxiv_2209_03655
