module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Counting edges according
   to edge-type in $t$-ary trees", arXiv:2205.13374 (v1), https://arxiv.org/abs/2205.13374.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_13374.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Ternary Tree Lattice-Path Representation and Figure 1 Bijection

Formalization of the Figure 1 lattice-path representation (*"Ternary tree represented as a lattice
path"*) in Section 2 (*"Wave or particle aka lattice path or tree"*) of Helmut Prodinger,
*"Counting edges according to edge-type in $t$-ary trees"* (`arXiv:2205.13374v1`).

## Main declarations

- `Papers.arxiv_2205_13374.TernaryLatticePath.prefixSum_nonneg`,
  `Papers.arxiv_2205_13374.TernaryLatticePath.intCast_prefixHeight`,
  `Papers.arxiv_2205_13374.TernaryLatticePath.intCast_prefixHeight_succ`,
  `Papers.arxiv_2205_13374.TernaryLatticePath.toReversedLukasiewicz`: prefix-height API and
  time-reversal map onto `LukasiewiczPath` when steps $\le 1$.
- `Papers.arxiv_2205_13374.redStepLeft_add_middle_add_right`,
  `Papers.arxiv_2205_13374.ternaryPathSteps_prefix_and_total`,
  `Papers.arxiv_2205_13374.ternaryToPath`,
  `Papers.arxiv_2205_13374.ternaryToPath_step_mem`,
  `Papers.arxiv_2205_13374.ternaryToPath_heights_of_figure1`: Figure 1 lattice-path encoding,
  step alphabet `{-2, 1}`, and exact shifted heights `(1, 2, 0)` of the left, middle, and right
  subtrees (`main.tex` lines 97–120).
- `Papers.arxiv_2205_13374.IsTernaryStepPath`,
  `Papers.arxiv_2205_13374.ternaryToPath_injective`,
  `Papers.arxiv_2205_13374.ternaryToPath_surjective`,
  `Papers.arxiv_2205_13374.ternaryTreeEquivTernaryPath`: Figure 1 bijection between ternary
  trees with `n` internal nodes and 3-Dyck lattice paths of length `3 * n` with steps in `{-2, 1}`.

## Formalization Notes

None.
-/

public section

open Finset Combinatorics Combinatorics.TAryTree

namespace Papers.arxiv_2205_13374

/-! ### Prefix sums, heights, and reversal to `LukasiewiczPath` -/

private def finPrefixSum {m : ℕ} (f : Fin m → ℤ) (k : ℕ) : ℤ :=
  ∑ i : Fin m, if (i : ℕ) < k then f i else 0

private theorem finPrefixSum_zero {m : ℕ} (f : Fin m → ℤ) : finPrefixSum f 0 = 0 := by
  simp [finPrefixSum]

private theorem finPrefixSum_succ {m : ℕ} (f : Fin m → ℤ) {k : ℕ} (hk : k < m) :
    finPrefixSum f (k + 1) = finPrefixSum f k + f ⟨k, hk⟩ := by
  have h1 := Finset.add_sum_erase Finset.univ
    (fun i : Fin m ↦ if (i : ℕ) < k + 1 then f i else 0) (Finset.mem_univ ⟨k, hk⟩)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun i : Fin m ↦ if (i : ℕ) < k then f i else 0) (Finset.mem_univ ⟨k, hk⟩)
  simp only [finPrefixSum, Nat.lt_succ_self, lt_irrefl, ↓reduceIte, zero_add] at h1 h2 ⊢
  rw [← h1, ← h2, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hne : (i : ℕ) ≠ k := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
  by_cases hlt : (i : ℕ) < k
  · rw [ite_eq_left (by omega), ite_eq_left hlt]
  · rw [ite_eq_right (by omega), ite_eq_right hlt]

private theorem finPrefixSum_of_le {m : ℕ} (f : Fin m → ℤ) {k : ℕ} (hk : m ≤ k) :
    finPrefixSum f k = ∑ i : Fin m, f i :=
  Finset.sum_congr rfl fun i _ ↦ ite_eq_left (lt_of_lt_of_le i.isLt hk)

namespace TernaryLatticePath

variable {ℓ : ℕ}

/-- The integer prefix sum of `p` after `k` steps is always nonnegative. -/
theorem prefixSum_nonneg (p : TernaryLatticePath ℓ) (k : ℕ) :
    0 ≤ ∑ i : Fin ℓ, if (i : ℕ) < k then p.steps i else 0 := by
  by_cases hk : k ≤ ℓ
  · exact p.prefix_nonneg k hk
  · change 0 ≤ finPrefixSum p.steps k
    rw [finPrefixSum_of_le p.steps (le_of_not_ge hk), p.final_zero]

/-- The `ℤ`-cast of `p.prefixHeight k` equals the raw integer prefix sum. -/
theorem intCast_prefixHeight (p : TernaryLatticePath ℓ) (k : ℕ) :
    (p.prefixHeight k : ℤ) = ∑ i : Fin ℓ, if (i : ℕ) < k then p.steps i else 0 :=
  Int.toNat_of_nonneg (p.prefixSum_nonneg k)

/-- Step recurrence for `prefixHeight`: `h(k + 1) = h(k) + s_k` for `k < ℓ`. -/
theorem intCast_prefixHeight_succ (p : TernaryLatticePath ℓ) {k : ℕ} (hk : k < ℓ) :
    (p.prefixHeight (k + 1) : ℤ) = (p.prefixHeight k : ℤ) + p.steps ⟨k, hk⟩ := by
  rw [intCast_prefixHeight, intCast_prefixHeight]
  exact finPrefixSum_succ p.steps hk

/-- At `k = 0`, `prefixHeight` is `0`. -/
@[simp]
theorem prefixHeight_zero (p : TernaryLatticePath ℓ) : p.prefixHeight 0 = 0 := by
  rw [TernaryLatticePath.prefixHeight_def]; simp

/-- At the endpoint `k = ℓ`, `prefixHeight` returns to `0`. -/
@[simp]
theorem prefixHeight_self (p : TernaryLatticePath ℓ) : p.prefixHeight ℓ = 0 := by
  change (finPrefixSum p.steps ℓ).toNat = 0
  rw [finPrefixSum_of_le p.steps le_rfl, p.final_zero]
  rfl

private def revEquiv (ℓ : ℕ) : Fin ℓ ≃ Fin ℓ where
  toFun i := ⟨ℓ - 1 - i.1, by omega⟩
  invFun i := ⟨ℓ - 1 - i.1, by omega⟩
  left_inv i := by ext; dsimp; omega
  right_inv i := by ext; dsimp; omega

/-- Time-reversal and sign-negation sends any `TernaryLatticePath ℓ` with steps in `{-2, 1}` to a
standard `LukasiewiczPath ℓ` (with steps in `{-1, 2} ⊆ ℤ_{\ge -1}`). -/
@[expose] def toReversedLukasiewicz (p : TernaryLatticePath ℓ)
    (hstep_le : ∀ i : Fin ℓ, p.steps i ≤ 1) : LukasiewiczPath ℓ where
  steps i := -p.steps ⟨ℓ - 1 - i.1, by omega⟩
  step_ge i := by
    have h := hstep_le ⟨ℓ - 1 - i.1, by omega⟩
    omega
  prefix_nonneg k hk := by
    have hsum_eq :
        (∑ i : Fin ℓ, if (i : ℕ) < k then -p.steps (revEquiv ℓ i) else 0) =
          -(∑ j : Fin ℓ, if ℓ - k ≤ (j : ℕ) then p.steps j else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (revEquiv ℓ) _ _ fun i ↦ ?_
      dsimp only [revEquiv, Equiv.coe_fn_mk]
      by_cases hi : (i : ℕ) < k
      · rw [ite_eq_left hi, ite_eq_left (by omega)]
      · rw [ite_eq_right hi, ite_eq_right (by omega), neg_zero]
    have hcomp :
        (∑ j : Fin ℓ, if (j : ℕ) < ℓ - k then p.steps j else 0) +
          (∑ j : Fin ℓ, if ℓ - k ≤ (j : ℕ) then p.steps j else 0) =
            ∑ j : Fin ℓ, p.steps j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : (j : ℕ) < ℓ - k
      · rw [ite_eq_left hj, ite_eq_right (by omega), add_zero]
      · rw [ite_eq_right hj, ite_eq_left (by omega), zero_add]
    have hpref := p.prefix_nonneg (ℓ - k) (by omega)
    have hfin := p.final_zero
    dsimp only [revEquiv, Equiv.coe_fn_mk] at hsum_eq
    omega
  final_zero := by
    rw [Finset.sum_neg_distrib, neg_eq_zero]
    exact (Fintype.sum_equiv (revEquiv ℓ) (fun i ↦ p.steps (revEquiv ℓ i)) p.steps
      (fun _ ↦ rfl)).trans p.final_zero

end TernaryLatticePath

/-! ### Figure 1 red transition steps, subtree lookups, and tree-to-path encoding -/

/-- The three red transition steps sum to `0`: `(+1) + (+1) + (-2) = 0`. -/
theorem redStepLeft_add_middle_add_right :
    redStepLeft + redStepMiddle + redStepRight = 0 := rfl

private theorem ternaryPathSteps_range (tr : TAryTree 3) (i : Fin (3 * tr.numNodes)) :
    ternaryPathSteps tr i ∈ ({-2, 1} : Finset ℤ) := by
  induction tr with
  | nil => exact Fin.elim0 i
  | node cs ih =>
    rw [ternaryPathSteps_node]
    dsimp only
    split_ifs
    · decide
    · exact ih 0 _
    · decide
    · exact ih 1 _
    · decide
    · exact ih 2 _

private theorem ternaryPathSteps_node_zero (cs : Fin 3 → TAryTree 3)
    (h : 0 < 3 * (TAryTree.node cs).numNodes) :
    ternaryPathSteps (.node cs) ⟨0, h⟩ = redStepLeft := by
  rw [ternaryPathSteps_node]
  dsimp only
  rw [dite_eq_left rfl]

private theorem ternaryPathSteps_node_left (cs : Fin 3 → TAryTree 3)
    (j : Fin (3 * (cs 0).numNodes)) (h : 1 + j.1 < 3 * (TAryTree.node cs).numNodes) :
    ternaryPathSteps (.node cs) ⟨1 + j.1, h⟩ = ternaryPathSteps (cs 0) j := by
  rw [ternaryPathSteps_node]
  dsimp only
  rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  congr 1; ext; dsimp; omega

private theorem ternaryPathSteps_node_mid_step (cs : Fin 3 → TAryTree 3)
    (h : 1 + 3 * (cs 0).numNodes < 3 * (TAryTree.node cs).numNodes) :
    ternaryPathSteps (.node cs) ⟨1 + 3 * (cs 0).numNodes, h⟩ = redStepMiddle := by
  rw [ternaryPathSteps_node]
  dsimp only
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left rfl]

private theorem ternaryPathSteps_node_mid (cs : Fin 3 → TAryTree 3)
    (j : Fin (3 * (cs 1).numNodes))
    (h : 2 + 3 * (cs 0).numNodes + j.1 < 3 * (TAryTree.node cs).numNodes) :
    ternaryPathSteps (.node cs) ⟨2 + 3 * (cs 0).numNodes + j.1, h⟩ =
      ternaryPathSteps (cs 1) j := by
  rw [ternaryPathSteps_node]
  dsimp only
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_left (by omega)]
  congr 1; ext; dsimp; omega

private theorem ternaryPathSteps_node_right_step (cs : Fin 3 → TAryTree 3)
    (h : 2 + 3 * (cs 0).numNodes + 3 * (cs 1).numNodes < 3 * (TAryTree.node cs).numNodes) :
    ternaryPathSteps (.node cs) ⟨2 + 3 * (cs 0).numNodes + 3 * (cs 1).numNodes, h⟩ =
      redStepRight := by
  rw [ternaryPathSteps_node]
  dsimp only
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_left rfl]

private theorem ternaryPathSteps_node_right (cs : Fin 3 → TAryTree 3)
    (j : Fin (3 * (cs 2).numNodes))
    (h : 3 + 3 * (cs 0).numNodes + 3 * (cs 1).numNodes + j.1 <
      3 * (TAryTree.node cs).numNodes) :
    ternaryPathSteps (.node cs) ⟨3 + 3 * (cs 0).numNodes + 3 * (cs 1).numNodes + j.1, h⟩ =
      ternaryPathSteps (cs 2) j := by
  rw [ternaryPathSteps_node]
  dsimp only
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega)]
  congr 1; ext; dsimp; omega

/-- Prefix nonnegativity and zero total height change of `ternaryPathSteps`. -/
theorem ternaryPathSteps_prefix_and_total (tr : TAryTree 3) :
    (∀ k ≤ 3 * tr.numNodes,
      0 ≤ ∑ i : Fin (3 * tr.numNodes), if (i : ℕ) < k then ternaryPathSteps tr i else 0) ∧
    (∑ i : Fin (3 * tr.numNodes), ternaryPathSteps tr i) = 0 := by
  induction tr with
  | nil =>
    have hzero : ∀ f : Fin (3 * (TAryTree.nil : TAryTree 3).numNodes) → ℤ,
        ∑ i : Fin (3 * (TAryTree.nil : TAryTree 3).numNodes), f i = 0 := fun f ↦
      Finset.sum_eq_zero fun i _ ↦ Fin.elim0 (i.cast (by simp [numNodes_nil]))
    exact ⟨fun k _ ↦
        le_of_eq (hzero fun i ↦ if (i : ℕ) < k then ternaryPathSteps .nil i else 0).symm,
      hzero _⟩
  | node cs ih =>
    let f := ternaryPathSteps (.node cs)
    let f₀ := ternaryPathSteps (cs 0)
    let f₁ := ternaryPathSteps (cs 1)
    let f₂ := ternaryPathSteps (cs 2)
    let l0 := 3 * (cs 0).numNodes
    let l1 := 3 * (cs 1).numNodes
    let l2 := 3 * (cs 2).numNodes
    have hN : 3 * (TAryTree.node cs).numNodes = 3 + l0 + l1 + l2 := by
      simp only [numNodes_node, Fin.sum_univ_three, l0, l1, l2]
      omega
    have h1 : finPrefixSum f 1 = 1 := by
      rw [finPrefixSum_succ f (by omega), finPrefixSum_zero]
      dsimp only [f]
      rw [ternaryPathSteps_node_zero]
      rfl
    have hL : ∀ r ≤ l0, finPrefixSum f (1 + r) = 1 + finPrefixSum f₀ r := by
      intro r hr
      induction r with
      | zero => rw [Nat.add_zero, h1, finPrefixSum_zero, add_zero]
      | succ r ihr =>
        rw [show 1 + (r + 1) = (1 + r) + 1 by omega, finPrefixSum_succ f (by omega),
          ihr (by omega), finPrefixSum_succ f₀ (by omega)]
        dsimp only [f, f₀]
        rw [ternaryPathSteps_node_left cs ⟨r, by omega⟩ _]
        ring
    have hM0 : finPrefixSum f (2 + l0) = 2 := by
      rw [show 2 + l0 = (1 + l0) + 1 by omega, finPrefixSum_succ f (by omega),
        hL l0 le_rfl, finPrefixSum_of_le f₀ le_rfl, (ih 0).2]
      dsimp only [f, l0]
      rw [ternaryPathSteps_node_mid_step]
      rfl
    have hM : ∀ r ≤ l1, finPrefixSum f (2 + l0 + r) = 2 + finPrefixSum f₁ r := by
      intro r hr
      induction r with
      | zero => rw [Nat.add_zero, hM0, finPrefixSum_zero, add_zero]
      | succ r ihr =>
        rw [show 2 + l0 + (r + 1) = (2 + l0 + r) + 1 by omega, finPrefixSum_succ f (by omega),
          ihr (by omega), finPrefixSum_succ f₁ (by omega)]
        dsimp only [f, f₁, l0]
        rw [ternaryPathSteps_node_mid cs ⟨r, by omega⟩ _]
        ring
    have hR0 : finPrefixSum f (3 + l0 + l1) = 0 := by
      rw [show 3 + l0 + l1 = (2 + l0 + l1) + 1 by omega, finPrefixSum_succ f (by omega),
        hM l1 le_rfl, finPrefixSum_of_le f₁ le_rfl, (ih 1).2]
      dsimp only [f, l0, l1]
      rw [ternaryPathSteps_node_right_step]
      rfl
    have hR : ∀ r ≤ l2, finPrefixSum f (3 + l0 + l1 + r) = finPrefixSum f₂ r := by
      intro r hr
      induction r with
      | zero => rw [Nat.add_zero, hR0, finPrefixSum_zero]
      | succ r ihr =>
        rw [show 3 + l0 + l1 + (r + 1) = (3 + l0 + l1 + r) + 1 by omega,
          finPrefixSum_succ f (by omega), ihr (by omega), finPrefixSum_succ f₂ (by omega)]
        dsimp only [f, f₂, l0, l1]
        rw [ternaryPathSteps_node_right cs ⟨r, by omega⟩ _]
    change (∀ k ≤ 3 * (TAryTree.node cs).numNodes, 0 ≤ finPrefixSum f k) ∧ (∑ i, f i) = 0
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · by_cases hk0 : k = 0
      · rw [hk0, finPrefixSum_zero]
      · by_cases hk1 : k ≤ 1 + l0
        · rw [show k = 1 + (k - 1) by omega, hL (k - 1) (by omega)]
          have := (ih 0).1 (k - 1) (by omega)
          change 0 ≤ finPrefixSum f₀ (k - 1) at this
          omega
        · by_cases hk2 : k ≤ 2 + l0 + l1
          · rw [show k = 2 + l0 + (k - (2 + l0)) by omega, hM (k - (2 + l0)) (by omega)]
            have := (ih 1).1 (k - (2 + l0)) (by omega)
            change 0 ≤ finPrefixSum f₁ (k - (2 + l0)) at this
            omega
          · rw [show k = 3 + l0 + l1 + (k - (3 + l0 + l1)) by omega,
              hR (k - (3 + l0 + l1)) (by omega)]
            exact (ih 2).1 (k - (3 + l0 + l1)) (by omega)
    · rw [← finPrefixSum_of_le f le_rfl,
        show finPrefixSum f (3 * (TAryTree.node cs).numNodes) =
          finPrefixSum f (3 + l0 + l1 + l2) from congrArg (finPrefixSum f) hN,
        hR l2 le_rfl, finPrefixSum_of_le f₂ le_rfl, (ih 2).2]

/-- **Figure 1 lattice-path representation of a ternary tree** (`main.tex` lines 97–122):
maps every ternary tree `tr : TAryTree 3` to a `TernaryLatticePath (3 * tr.numNodes)` whose steps
lie in `{-2, 1}` via the three red transitions `redStepLeft = +1`, `redStepMiddle = +1`,
`redStepRight = -2`. -/
@[expose] def ternaryToPath (tr : TAryTree 3) : TernaryLatticePath (3 * tr.numNodes) where
  steps := ternaryPathSteps tr
  step_ge i := by
    have h := ternaryPathSteps_range tr i
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h <;> rw [h]
    decide
  prefix_nonneg := (ternaryPathSteps_prefix_and_total tr).1
  final_zero := (ternaryPathSteps_prefix_and_total tr).2

/-- Every step of `ternaryToPath tr` belongs to `{-2, 1}`. -/
theorem ternaryToPath_step_mem (tr : TAryTree 3) (i : Fin (3 * tr.numNodes)) :
    (ternaryToPath tr).steps i ∈ ({-2, 1} : Finset ℤ) :=
  ternaryPathSteps_range tr i

/-! ### Shifted prefix heights and injectivity -/

private theorem ternaryToPath_prefixSum_left (cs : Fin 3 → TAryTree 3)
    {k : ℕ} (hk : k ≤ 3 * (cs 0).numNodes) :
    finPrefixSum (ternaryPathSteps (.node cs)) (1 + k) =
      1 + finPrefixSum (ternaryPathSteps (cs 0)) k := by
  induction k with
  | zero =>
    rw [Nat.add_zero, finPrefixSum_succ _ (by simp only [numNodes_node]; omega), finPrefixSum_zero,
      finPrefixSum_zero, ternaryPathSteps_node_zero]
    rfl
  | succ r ih =>
    rw [show 1 + (r + 1) = (1 + r) + 1 by omega,
      finPrefixSum_succ _ (by simp [numNodes_node, Fin.sum_univ_three]; omega),
      ih (by omega), ternaryPathSteps_node_left cs ⟨r, by omega⟩ _,
      finPrefixSum_succ _ (by omega)]
    ring

private theorem ternaryToPath_prefixSum_mid (cs : Fin 3 → TAryTree 3)
    {k : ℕ} (hk : k ≤ 3 * (cs 1).numNodes) :
    finPrefixSum (ternaryPathSteps (.node cs)) (2 + 3 * (cs 0).numNodes + k) =
      2 + finPrefixSum (ternaryPathSteps (cs 1)) k := by
  induction k with
  | zero =>
    rw [Nat.add_zero, show 2 + 3 * (cs 0).numNodes = (1 + 3 * (cs 0).numNodes) + 1 by omega,
      finPrefixSum_succ _ (by simp [numNodes_node, Fin.sum_univ_three]; omega),
      ternaryToPath_prefixSum_left cs le_rfl, finPrefixSum_of_le _ le_rfl,
      (ternaryPathSteps_prefix_and_total (cs 0)).2, ternaryPathSteps_node_mid_step,
      finPrefixSum_zero]
    rfl
  | succ r ih =>
    rw [show 2 + 3 * (cs 0).numNodes + (r + 1) = (2 + 3 * (cs 0).numNodes + r) + 1 by omega,
      finPrefixSum_succ _ (by simp [numNodes_node, Fin.sum_univ_three]; omega),
      ih (by omega), ternaryPathSteps_node_mid cs ⟨r, by omega⟩ _,
      finPrefixSum_succ _ (by omega)]
    ring

/-- **Figure 1 subtree-level height shifts (`1`, `2`, `0`):**
exact prefix heights at the red-step boundaries `(1, 1 + 3|T_L|, 2 + 3|T_L|, 2 + 3|T_L| + 3|T_M|,
3 + 3|T_L| + 3|T_M|)` (`main.tex` lines 98–120). -/
theorem ternaryToPath_heights_of_figure1 (cs : Fin 3 → TAryTree 3) :
    (ternaryToPath (.node cs)).prefixHeight 1 = 1 ∧
    (ternaryToPath (.node cs)).prefixHeight (1 + 3 * (cs 0).numNodes) = 1 ∧
    (ternaryToPath (.node cs)).prefixHeight (2 + 3 * (cs 0).numNodes) = 2 ∧
    (ternaryToPath (.node cs)).prefixHeight
      (2 + 3 * (cs 0).numNodes + 3 * (cs 1).numNodes) = 2 ∧
    (ternaryToPath (.node cs)).prefixHeight
      (3 + 3 * (cs 0).numNodes + 3 * (cs 1).numNodes) = 0 := by
  change (finPrefixSum (ternaryPathSteps (.node cs)) 1).toNat = 1 ∧
    (finPrefixSum (ternaryPathSteps (.node cs)) (1 + 3 * (cs 0).numNodes)).toNat = 1 ∧
    (finPrefixSum (ternaryPathSteps (.node cs)) (2 + 3 * (cs 0).numNodes)).toNat = 2 ∧
    (finPrefixSum (ternaryPathSteps (.node cs))
      (2 + 3 * (cs 0).numNodes + 3 * (cs 1).numNodes)).toNat = 2 ∧
    (finPrefixSum (ternaryPathSteps (.node cs))
      (3 + 3 * (cs 0).numNodes + 3 * (cs 1).numNodes)).toNat = 0
  have h1 := ternaryToPath_prefixSum_left cs (k := 0) (Nat.zero_le _)
  rw [Nat.add_zero, finPrefixSum_zero] at h1
  have hL := ternaryToPath_prefixSum_left cs le_rfl
  rw [finPrefixSum_of_le _ le_rfl, (ternaryPathSteps_prefix_and_total (cs 0)).2] at hL
  have hM0 := ternaryToPath_prefixSum_mid cs (k := 0) (Nat.zero_le _)
  rw [Nat.add_zero, finPrefixSum_zero] at hM0
  have hM := ternaryToPath_prefixSum_mid cs le_rfl
  rw [finPrefixSum_of_le _ le_rfl, (ternaryPathSteps_prefix_and_total (cs 1)).2] at hM
  have hR : finPrefixSum (ternaryPathSteps (.node cs))
      (3 + 3 * (cs 0).numNodes + 3 * (cs 1).numNodes) = 0 := by
    rw [show 3 + 3 * (cs 0).numNodes + 3 * (cs 1).numNodes =
        (2 + 3 * (cs 0).numNodes + 3 * (cs 1).numNodes) + 1 by omega,
      finPrefixSum_succ _ (by simp [numNodes_node, Fin.sum_univ_three]; omega),
      hM, ternaryPathSteps_node_right_step]
    rfl
  rw [h1, hL, hM0, hM, hR]
  decide

private theorem ternaryToPath_prefixHeight_bounds (cs : Fin 3 → TAryTree 3) :
    (∀ m, 0 < m → m < 3 + 3 * (cs 0).numNodes + 3 * (cs 1).numNodes →
      1 ≤ (ternaryToPath (.node cs)).prefixHeight m) ∧
    (∀ m, 1 + 3 * (cs 0).numNodes < m → m < 3 + 3 * (cs 0).numNodes + 3 * (cs 1).numNodes →
      2 ≤ (ternaryToPath (.node cs)).prefixHeight m) := by
  have hmid : ∀ m, 1 + 3 * (cs 0).numNodes < m →
      m < 3 + 3 * (cs 0).numNodes + 3 * (cs 1).numNodes →
      2 ≤ (ternaryToPath (.node cs)).prefixHeight m := by
    intro m hm1 hm2
    have h := ternaryToPath_prefixSum_mid cs (k := m - (2 + 3 * (cs 0).numNodes)) (by omega)
    rw [show 2 + 3 * (cs 0).numNodes + (m - (2 + 3 * (cs 0).numNodes)) = m by omega] at h
    have hnn := (ternaryPathSteps_prefix_and_total (cs 1)).1
      (m - (2 + 3 * (cs 0).numNodes)) (by omega)
    change 0 ≤ finPrefixSum (ternaryPathSteps (cs 1)) _ at hnn
    change 2 ≤ (finPrefixSum (ternaryPathSteps (.node cs)) m).toNat
    omega
  refine ⟨fun m hm1 hm2 ↦ ?_, hmid⟩
  by_cases hle : m ≤ 1 + 3 * (cs 0).numNodes
  · have h := ternaryToPath_prefixSum_left cs (k := m - 1) (by omega)
    rw [show 1 + (m - 1) = m by omega] at h
    have hnn := (ternaryPathSteps_prefix_and_total (cs 0)).1 (m - 1) (by omega)
    change 0 ≤ finPrefixSum (ternaryPathSteps (cs 0)) _ at hnn
    change 1 ≤ (finPrefixSum (ternaryPathSteps (.node cs)) m).toNat
    omega
  · have := hmid m (by omega) hm2
    omega

private theorem ternaryToPath_left_middle_numNodes_eq {n : ℕ} {cs₁ cs₂ : Fin 3 → TAryTree 3}
    (hn₁ : (TAryTree.node cs₁).numNodes = n) (hn₂ : (TAryTree.node cs₂).numNodes = n)
    (heq : (ternaryToPath (.node cs₁)).cast (congrArg (3 * ·) hn₁) =
           (ternaryToPath (.node cs₂)).cast (congrArg (3 * ·) hn₂)) :
    (cs₁ 0).numNodes = (cs₂ 0).numNodes ∧ (cs₁ 1).numNodes = (cs₂ 1).numNodes := by
  have hcast_h : ∀ (tr₁ tr₂ : TAryTree 3) (h₁ : tr₁.numNodes = n) (h₂ : tr₂.numNodes = n),
      (ternaryToPath tr₁).cast (congrArg (3 * ·) h₁) =
        (ternaryToPath tr₂).cast (congrArg (3 * ·) h₂) →
      ∀ m, (ternaryToPath tr₁).prefixHeight m = (ternaryToPath tr₂).prefixHeight m := by
    intro tr₁ tr₂ h₁ h₂ h m
    let e : Fin (3 * n) ≃ Fin (3 * tr₁.numNodes) := finCongr (congrArg (3 * ·) h₁.symm)
    let e₂ : Fin (3 * n) ≃ Fin (3 * tr₂.numNodes) := finCongr (congrArg (3 * ·) h₂.symm)
    have hsum :
        (∑ i : Fin (3 * tr₁.numNodes), if (i : ℕ) < m then ternaryPathSteps tr₁ i else 0) =
          ∑ i : Fin (3 * tr₂.numNodes), if (i : ℕ) < m then ternaryPathSteps tr₂ i else 0 := by
      rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), ← Fintype.sum_equiv e₂ _ _ (fun _ ↦ rfl)]
      have h0 := congrArg (fun p : TernaryLatticePath (3 * n) ↦
        ∑ i : Fin (3 * n), if (i : ℕ) < m then p.steps i else 0) h
      simpa [e, e₂, ternaryToPath] using h0
    simp only [TernaryLatticePath.prefixHeight_def, ternaryToPath, hsum]
  have hh := hcast_h (.node cs₁) (.node cs₂) hn₁ hn₂ heq
  have hsum_le : ∀ (a b : Fin 3 → TAryTree 3),
      (∀ m, (ternaryToPath (.node a)).prefixHeight m = (ternaryToPath (.node b)).prefixHeight m) →
      (b 0).numNodes + (b 1).numNodes ≤ (a 0).numNodes + (a 1).numNodes := by
    intro a b hab
    by_contra hlt; push Not at hlt
    have h0 := (ternaryToPath_heights_of_figure1 a).2.2.2.2
    rw [hab] at h0
    have h1 := (ternaryToPath_prefixHeight_bounds b).1
      (3 + 3 * (a 0).numNodes + 3 * (a 1).numNodes) (by omega) (by omega)
    omega
  have h01 : (cs₁ 0).numNodes + (cs₁ 1).numNodes = (cs₂ 0).numNodes + (cs₂ 1).numNodes :=
    Nat.le_antisymm (hsum_le cs₂ cs₁ fun m ↦ (hh m).symm) (hsum_le cs₁ cs₂ hh)
  have h0_le : ∀ (a b : Fin 3 → TAryTree 3),
      (a 0).numNodes + (a 1).numNodes = (b 0).numNodes + (b 1).numNodes →
      (∀ m, (ternaryToPath (.node a)).prefixHeight m = (ternaryToPath (.node b)).prefixHeight m) →
      (a 0).numNodes ≤ (b 0).numNodes := by
    intro a b hab01 hab
    by_contra hlt; push Not at hlt
    have hL := (ternaryToPath_heights_of_figure1 a).2.1
    rw [hab] at hL
    have h2 := (ternaryToPath_prefixHeight_bounds b).2
      (1 + 3 * (a 0).numNodes) (by omega) (by omega)
    omega
  have h0_eq : (cs₁ 0).numNodes = (cs₂ 0).numNodes :=
    Nat.le_antisymm (h0_le cs₁ cs₂ h01 hh) (h0_le cs₂ cs₁ h01.symm fun m ↦ (hh m).symm)
  exact ⟨h0_eq, by omega⟩

/-- **Injectivity of the Figure 1 lattice-path encoding:**
distinct ternary trees with `n` internal nodes produce distinct lattice paths of length `3n`. -/
theorem ternaryToPath_injective {n : ℕ} {tr₁ tr₂ : TAryTree 3}
    (hn₁ : tr₁.numNodes = n) (hn₂ : tr₂.numNodes = n)
    (heq : (ternaryToPath tr₁).cast (congrArg (3 * ·) hn₁) =
           (ternaryToPath tr₂).cast (congrArg (3 * ·) hn₂)) : tr₁ = tr₂ := by
  induction tr₁ generalizing n tr₂ with
  | nil => cases tr₂ with | nil => rfl | node cs₂ => simp at hn₁ hn₂; omega
  | node cs₁ ih =>
    cases tr₂ with
    | nil => simp at hn₁ hn₂; omega
    | node cs₂ =>
      obtain ⟨hlen0, hlen1⟩ := ternaryToPath_left_middle_numNodes_eq hn₁ hn₂ heq
      have hlen2 : (cs₁ 2).numNodes = (cs₂ 2).numNodes := by
        simp only [numNodes_node, Fin.sum_univ_three] at hn₁ hn₂; omega
      congr 1; ext i; fin_cases i
      · refine ih 0 rfl hlen0.symm ?_; ext j
        have hstep := congrArg (fun p : TernaryLatticePath (3 * n) ↦
          p.steps ⟨1 + j.1, by simp only [numNodes_node, Fin.sum_univ_three] at hn₁ hn₂; omega⟩) heq
        simp only [TernaryLatticePath.cast_steps, Fin.cast_mk, ternaryToPath] at hstep
        have hstep2 := ternaryPathSteps_node_left cs₂ (j.cast (congrArg (3 * ·) hlen0))
          (by simp only [numNodes_node, Fin.sum_univ_three] at hn₁ hn₂; omega)
        simp only [Fin.val_cast] at hstep2
        rw [ternaryPathSteps_node_left cs₁ j _, hstep2] at hstep; exact hstep
      · refine ih 1 rfl hlen1.symm ?_; ext j
        have hstep := congrArg (fun p : TernaryLatticePath (3 * n) ↦
          p.steps ⟨2 + 3 * (cs₁ 0).numNodes + j.1, by
            simp only [numNodes_node, Fin.sum_univ_three] at hn₁ hn₂; omega⟩) heq
        simp only [TernaryLatticePath.cast_steps, Fin.cast_mk, ternaryToPath] at hstep
        have hstep2 := ternaryPathSteps_node_mid cs₂ (j.cast (congrArg (3 * ·) hlen1))
          (by simp only [numNodes_node, Fin.sum_univ_three] at hn₁ hn₂; omega)
        simp only [Fin.val_cast] at hstep2
        have hidx₂ :
            (⟨2 + 3 * (cs₁ 0).numNodes + j.1, by
              simp only [numNodes_node, Fin.sum_univ_three] at hn₁ hn₂; omega⟩ :
                Fin (3 * (TAryTree.node cs₂).numNodes)) =
              ⟨2 + 3 * (cs₂ 0).numNodes + j.1, by
                simp only [numNodes_node, Fin.sum_univ_three] at hn₁ hn₂; omega⟩ := by
          ext; dsimp; omega
        rw [hidx₂, ternaryPathSteps_node_mid cs₁ j _, hstep2] at hstep; exact hstep
      · refine ih 2 rfl hlen2.symm ?_; ext j
        have hstep := congrArg (fun p : TernaryLatticePath (3 * n) ↦
          p.steps ⟨3 + 3 * (cs₁ 0).numNodes + 3 * (cs₁ 1).numNodes + j.1, by
            simp only [numNodes_node, Fin.sum_univ_three] at hn₁ hn₂; omega⟩) heq
        simp only [TernaryLatticePath.cast_steps, Fin.cast_mk, ternaryToPath] at hstep
        have hstep2 := ternaryPathSteps_node_right cs₂ (j.cast (congrArg (3 * ·) hlen2))
          (by simp only [numNodes_node, Fin.sum_univ_three] at hn₁ hn₂; omega)
        simp only [Fin.val_cast] at hstep2
        have hidx₂ :
            (⟨3 + 3 * (cs₁ 0).numNodes + 3 * (cs₁ 1).numNodes + j.1, by
              simp only [numNodes_node, Fin.sum_univ_three] at hn₁ hn₂; omega⟩ :
                Fin (3 * (TAryTree.node cs₂).numNodes)) =
              ⟨3 + 3 * (cs₂ 0).numNodes + 3 * (cs₂ 1).numNodes + j.1, by
                simp only [numNodes_node, Fin.sum_univ_three] at hn₁ hn₂; omega⟩ := by
          ext; dsimp; omega
        rw [hidx₂, ternaryPathSteps_node_right cs₁ j _, hstep2] at hstep; exact hstep

/-! ### Figure 1 surjectivity and full equivalence `ternaryTreeEquivTernaryPath` -/

/-- Predicate characterizing 3-Dyck lattice paths whose steps all lie in `{-2, 1}` (`main.tex`
Figure 1, lines 97–120). -/
@[expose] def IsTernaryStepPath {ℓ : ℕ} (p : TernaryLatticePath ℓ) : Prop :=
  ∀ i : Fin ℓ, p.steps i ∈ ({-2, 1} : Finset ℤ)

@[simp]
theorem isTernaryStepPath_iff {ℓ : ℕ} (p : TernaryLatticePath ℓ) :
    IsTernaryStepPath p ↔ ∀ i : Fin ℓ, p.steps i ∈ ({-2, 1} : Finset ℤ) :=
  Iff.rfl

private theorem prefixHeight_mod_three_of_step_mem {ℓ : ℕ} (p : TernaryLatticePath ℓ)
    (hp : ∀ i : Fin ℓ, p.steps i ∈ ({-2, 1} : Finset ℤ)) {k : ℕ} (hk : k ≤ ℓ) :
    p.prefixHeight k % 3 = k % 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k < ℓ := by omega
    have hstep := hp ⟨k, hlt⟩
    have hsucc := p.intCast_prefixHeight_succ hlt
    have hk_mod := ih (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hstep
    rcases hstep with h1 | h2 <;> omega

private theorem sum_ite_lt_eq_sum_fin {len k : ℕ} (hk : k ≤ len) (f : Fin len → ℤ) :
    (∑ j : Fin len, if j.1 < k then f j else 0) = ∑ j : Fin k, f ⟨j.1, by omega⟩ := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij
    (fun (j : Fin len) hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin k))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
    (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private theorem sum_slice_eq_sub_prefixHeight {ℓ : ℕ} (p : TernaryLatticePath ℓ)
    {a k : ℕ} (hak : a + k ≤ ℓ) :
    (∑ j : Fin k, p.steps ⟨a + j.1, by omega⟩) =
      (p.prefixHeight (a + k) : ℤ) - (p.prefixHeight a : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    dsimp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (by omega), show a + (k + 1) = (a + k) + 1 by omega,
      p.intCast_prefixHeight_succ (k := a + k) (by omega)]
    ring

private def slicePath {ℓ : ℕ} (p : TernaryLatticePath ℓ) (a len h₀ : ℕ)
    (ha : a + len ≤ ℓ) (hh_start : p.prefixHeight a = h₀)
    (hh_end : p.prefixHeight (a + len) = h₀)
    (hh_ge : ∀ k ≤ len, h₀ ≤ p.prefixHeight (a + k)) : TernaryLatticePath len where
  steps j := p.steps ⟨a + j.1, by omega⟩
  step_ge j := p.step_ge ⟨a + j.1, by omega⟩
  prefix_nonneg k hk := by
    rw [sum_ite_lt_eq_sum_fin hk, sum_slice_eq_sub_prefixHeight p (by omega)]
    have hge := hh_ge k hk; omega
  final_zero := by
    rw [sum_slice_eq_sub_prefixHeight p ha, hh_start, hh_end, sub_self]

/-- **Surjectivity of the Figure 1 lattice-path encoding:**
every 3-Dyck lattice path `p` of length `3 * n` with steps in `{-2, 1}` arises as `ternaryToPath tr`
for a ternary tree `tr` with `n` internal nodes. -/
theorem ternaryToPath_surjective {n : ℕ} (p : TernaryLatticePath (3 * n))
    (hp : ∀ i : Fin (3 * n), p.steps i ∈ ({-2, 1} : Finset ℤ)) :
    ∃ tr : TAryTree 3, ∃ hn : tr.numNodes = n,
      (ternaryToPath tr).cast (congrArg (3 * ·) hn) = p := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact ⟨.nil, rfl, by ext i; exact Fin.elim0 i⟩
    | succ m =>
      let N := 3 * (m + 1)
      have h0_mem := hp ⟨0, by omega⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0_mem
      have hsucc0 := p.intCast_prefixHeight_succ (k := 0) (by omega)
      simp only [TernaryLatticePath.prefixHeight_zero, Nat.cast_zero, zero_add] at hsucc0
      have hs0 : p.steps ⟨0, by omega⟩ = 1 := by rcases h0_mem with h1 | h2 <;> omega
      have hh1 : p.prefixHeight 1 = 1 := by omega
      let S₁ : Finset ℕ := (Finset.Icc 1 N).filter fun j ↦ p.prefixHeight j = 0
      have hN_mem : N ∈ S₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, p.prefixHeight_self⟩
      let j₁ := S₁.min' ⟨N, hN_mem⟩
      have hj₁_mem := Finset.mem_filter.mp (S₁.min'_mem ⟨N, hN_mem⟩)
      have hj₁_bounds := Finset.mem_Icc.mp hj₁_mem.1
      have hj₁_zero : p.prefixHeight j₁ = 0 := hj₁_mem.2
      have hj₁_pos : ∀ k, 1 ≤ k → k < j₁ → 1 ≤ p.prefixHeight k := by
        intro k hk1 hkj
        have hne : p.prefixHeight k ≠ 0 := fun hz ↦ by
          have hle := S₁.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, by omega⟩, hz⟩)
          omega
        omega
      have hj₁_gt_one : 1 < j₁ := by
        by_contra hle
        have heq1 : j₁ = 1 := by omega
        rw [heq1, hh1] at hj₁_zero; omega
      have hj₁_pred_pos : 1 ≤ p.prefixHeight (j₁ - 1) := hj₁_pos (j₁ - 1) (by omega) (by omega)
      have hj₁_step_mem := hp ⟨j₁ - 1, by omega⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj₁_step_mem
      have hsucc_j₁ := p.intCast_prefixHeight_succ (k := j₁ - 1) (by omega)
      rw [show j₁ - 1 + 1 = j₁ by omega, hj₁_zero] at hsucc_j₁
      have hs_j₁ : p.steps ⟨j₁ - 1, by omega⟩ = -2 := by
        rcases hj₁_step_mem with h1 | h2 <;> omega
      have hh_j₁_pred : p.prefixHeight (j₁ - 1) = 2 := by omega
      let S₀ : Finset ℕ := (Finset.Icc 1 (j₁ - 1)).filter fun j ↦ p.prefixHeight j = 1
      have h1_mem_S₀ : 1 ∈ S₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hh1⟩
      let j₀ := S₀.max' ⟨1, h1_mem_S₀⟩
      have hj₀_mem := Finset.mem_filter.mp (S₀.max'_mem ⟨1, h1_mem_S₀⟩)
      have hj₀_bounds := Finset.mem_Icc.mp hj₀_mem.1
      have hj₀_one : p.prefixHeight j₀ = 1 := hj₀_mem.2
      have hj₀_lt : j₀ < j₁ - 1 := by
        by_contra hge
        have heq : j₀ = j₁ - 1 := by omega
        rw [heq, hh_j₁_pred] at hj₀_one; omega
      have hj₀_succ_not_one : p.prefixHeight (j₀ + 1) ≠ 1 := fun h1 ↦ by
        have hle := S₀.le_max' (j₀ + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h1⟩)
        omega
      have hj₀_step_mem := hp ⟨j₀, by omega⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj₀_step_mem
      have hsucc_j₀ := p.intCast_prefixHeight_succ (k := j₀) (by omega)
      rw [hj₀_one] at hsucc_j₀
      have hs_j₀ : p.steps ⟨j₀, by omega⟩ = 1 := by rcases hj₀_step_mem with h1 | h2 <;> omega
      have hh_j₀_succ : p.prefixHeight (j₀ + 1) = 2 := by omega
      have hmid_ge_two : ∀ k, j₀ + 1 ≤ k → k ≤ j₁ - 1 → 2 ≤ p.prefixHeight k := by
        intro k hk1 hk2
        have hge1 := hj₁_pos k (by omega) (by omega)
        have hne1 : p.prefixHeight k ≠ 1 := fun h1 ↦ by
          have hle := S₀.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hk2⟩, h1⟩)
          omega
        omega
      have hmod_j₀ := prefixHeight_mod_three_of_step_mem p hp (k := j₀) (by omega)
      rw [hj₀_one] at hmod_j₀
      have hmod_j₁ := prefixHeight_mod_three_of_step_mem p hp (k := j₁ - 1) (by omega)
      rw [hh_j₁_pred] at hmod_j₁
      let n₀ := (j₀ - 1) / 3
      let n₁ := (j₁ - 1 - (2 + 3 * n₀)) / 3
      let n₂ := m - (n₀ + n₁)
      have hj₀_eq : j₀ = 1 + 3 * n₀ := by omega
      have hj₁_eq : j₁ = 3 + 3 * n₀ + 3 * n₁ := by omega
      have hsum_n : 1 + n₀ + n₁ + n₂ = m + 1 := by omega
      let p₀ := slicePath p 1 (3 * n₀) 1 (by omega) hh1
        (by rw [show 1 + 3 * n₀ = j₀ by omega]; exact hj₀_one)
        (fun k hk ↦ by
          by_cases hk0 : k = 0
          · have hbase : 1 ≤ p.prefixHeight (1 + 0) := by simpa using le_of_eq hh1.symm
            rwa [hk0]
          · exact hj₁_pos (1 + k) (by omega) (by omega))
      let p₁ := slicePath p (2 + 3 * n₀) (3 * n₁) 2 (by omega)
        (by rw [show 2 + 3 * n₀ = j₀ + 1 by omega]; exact hh_j₀_succ)
        (by rw [show 2 + 3 * n₀ + 3 * n₁ = j₁ - 1 by omega]; exact hh_j₁_pred)
        (fun k hk ↦ hmid_ge_two (2 + 3 * n₀ + k) (by omega) (by omega))
      let p₂ := slicePath p (3 + 3 * n₀ + 3 * n₁) (3 * n₂) 0 (by omega)
        (by rw [show 3 + 3 * n₀ + 3 * n₁ = j₁ by omega]; exact hj₁_zero)
        (by rw [show 3 + 3 * n₀ + 3 * n₁ + 3 * n₂ = N by omega]; exact p.prefixHeight_self)
        (fun _ _ ↦ Nat.zero_le _)
      obtain ⟨tr₀, hn₀, htr₀⟩ := ih n₀ (by omega) p₀ fun j ↦ hp ⟨1 + j.1, by omega⟩
      obtain ⟨tr₁, hn₁, htr₁⟩ := ih n₁ (by omega) p₁ fun j ↦ hp ⟨2 + 3 * n₀ + j.1, by omega⟩
      obtain ⟨tr₂, hn₂, htr₂⟩ := ih n₂ (by omega) p₂
        fun j ↦ hp ⟨3 + 3 * n₀ + 3 * n₁ + j.1, by omega⟩
      let cs : Fin 3 → TAryTree 3 := ![tr₀, tr₁, tr₂]
      have hcs0 : cs 0 = tr₀ := rfl
      have hcs1 : cs 1 = tr₁ := rfl
      have hcs2 : cs 2 = tr₂ := rfl
      have hcn0 : (cs 0).numNodes = n₀ := hn₀
      have hcn1 : (cs 1).numNodes = n₁ := hn₁
      have hcn2 : (cs 2).numNodes = n₂ := hn₂
      let tr : TAryTree 3 := .node cs
      have hn : tr.numNodes = m + 1 := by
        simp only [tr, numNodes_node, Fin.sum_univ_three, hcn0, hcn1, hcn2]; omega
      have hnode : (TAryTree.node cs).numNodes = m + 1 := hn
      refine ⟨tr, hn, ?_⟩
      ext i
      simp only [TernaryLatticePath.cast_steps, Fin.cast, ternaryToPath]
      dsimp only [tr]
      by_cases hi0 : i.1 = 0
      · have hidx : (⟨i.1, by omega⟩ : Fin (3 * (TAryTree.node cs).numNodes)) =
            ⟨0, by omega⟩ := by ext; exact hi0
        have hpidx : i = ⟨0, by omega⟩ := by ext; exact hi0
        rw [hidx, ternaryPathSteps_node_zero]
        exact ((congrArg p.steps hpidx).trans hs0).symm
      · by_cases hi1 : i.1 < 1 + 3 * n₀
        · let j : Fin (3 * (cs 0).numNodes) := ⟨i.1 - 1, by omega⟩
          have hstep0 := congrArg (fun q : TernaryLatticePath (3 * n₀) ↦
            q.steps (j.cast (congrArg (3 * ·) hn₀))) htr₀
          simp only [TernaryLatticePath.cast_steps, Fin.cast, ternaryToPath, p₀,
            slicePath] at hstep0
          have hidx : (⟨i.1, by omega⟩ : Fin (3 * (TAryTree.node cs).numNodes)) =
              ⟨1 + j.1, by omega⟩ := by ext; dsimp [j]; omega
          have hpidx : i = ⟨1 + j.1, by omega⟩ := by ext; dsimp [j]; omega
          rw [hidx, ternaryPathSteps_node_left]
          exact hstep0.trans (congrArg p.steps hpidx.symm)
        · by_cases hi2 : i.1 = 1 + 3 * n₀
          · have hidx : (⟨i.1, by omega⟩ : Fin (3 * (TAryTree.node cs).numNodes)) =
                ⟨1 + 3 * (cs 0).numNodes, by omega⟩ := by ext; dsimp; omega
            have hpidx : i = ⟨j₀, by omega⟩ := by ext; dsimp; omega
            rw [hidx, ternaryPathSteps_node_mid_step]
            exact ((congrArg p.steps hpidx).trans hs_j₀).symm
          · by_cases hi3 : i.1 < 2 + 3 * n₀ + 3 * n₁
            · let j : Fin (3 * (cs 1).numNodes) := ⟨i.1 - (2 + 3 * n₀), by omega⟩
              have hstep1 := congrArg (fun q : TernaryLatticePath (3 * n₁) ↦
                q.steps (j.cast (congrArg (3 * ·) hn₁))) htr₁
              simp only [TernaryLatticePath.cast_steps, Fin.cast, ternaryToPath, p₁,
                slicePath] at hstep1
              have hidx : (⟨i.1, by omega⟩ : Fin (3 * (TAryTree.node cs).numNodes)) =
                  ⟨2 + 3 * (cs 0).numNodes + j.1, by omega⟩ := by ext; dsimp [j]; omega
              have hpidx : i = ⟨2 + 3 * n₀ + j.1, by omega⟩ := by ext; dsimp [j]; omega
              rw [hidx, ternaryPathSteps_node_mid]
              exact hstep1.trans (congrArg p.steps hpidx.symm)
            · by_cases hi4 : i.1 = 2 + 3 * n₀ + 3 * n₁
              · have hidx : (⟨i.1, by omega⟩ : Fin (3 * (TAryTree.node cs).numNodes)) =
                    ⟨2 + 3 * (cs 0).numNodes + 3 * (cs 1).numNodes, by omega⟩ := by
                  ext; dsimp; omega
                have hpidx : i = ⟨j₁ - 1, by omega⟩ := by ext; dsimp; omega
                rw [hidx, ternaryPathSteps_node_right_step]
                exact ((congrArg p.steps hpidx).trans hs_j₁).symm
              · let j : Fin (3 * (cs 2).numNodes) := ⟨i.1 - (3 + 3 * n₀ + 3 * n₁), by omega⟩
                have hstep2 := congrArg (fun q : TernaryLatticePath (3 * n₂) ↦
                  q.steps (j.cast (congrArg (3 * ·) hn₂))) htr₂
                simp only [TernaryLatticePath.cast_steps, Fin.cast, ternaryToPath, p₂,
                  slicePath] at hstep2
                have hidx : (⟨i.1, by omega⟩ : Fin (3 * (TAryTree.node cs).numNodes)) =
                    ⟨3 + 3 * (cs 0).numNodes + 3 * (cs 1).numNodes + j.1, by omega⟩ := by
                  ext; dsimp [j]; omega
                have hpidx : i = ⟨3 + 3 * n₀ + 3 * n₁ + j.1, by omega⟩ := by
                  ext; dsimp [j]; omega
                rw [hidx, ternaryPathSteps_node_right]
                exact hstep2.trans (congrArg p.steps hpidx.symm)

/-- **Figure 1 bijection (`main.tex` lines 97–120):**
for every `n : ℕ`, `ternaryToPath` induces an explicit equivalence between ternary trees with `n`
internal nodes and 3-Dyck lattice paths of length `3 * n` with steps in `{-2, 1}`. -/
noncomputable def ternaryTreeEquivTernaryPath (n : ℕ) :
    { tr : TAryTree 3 // tr.numNodes = n } ≃
      { p : TernaryLatticePath (3 * n) // ∀ i : Fin (3 * n), p.steps i ∈ ({-2, 1} : Finset ℤ) } :=
  Equiv.ofBijective
    (fun tr ↦ ⟨(ternaryToPath tr.1).cast (congrArg (3 * ·) tr.2), fun i ↦ by
      simp only [TernaryLatticePath.cast_steps]
      exact ternaryToPath_step_mem tr.1 _⟩)
    ⟨fun tr₁ tr₂ h ↦ Subtype.ext (ternaryToPath_injective tr₁.2 tr₂.2 (congrArg Subtype.val h)),
     fun p ↦ by
      obtain ⟨tr, hn, htr⟩ := ternaryToPath_surjective p.1 p.2
      exact ⟨⟨tr, hn⟩, Subtype.ext htr⟩⟩

end Papers.arxiv_2205_13374
