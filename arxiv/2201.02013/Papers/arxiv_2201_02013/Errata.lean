module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wentu Song, Kui Cai, and Tuan Thanh Nguyen, "List-decodable Codes for Single-deletion
Single-substitution with List-size Two", arXiv:2201.02013 (v1), https://arxiv.org/abs/2201.02013.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.InformationTheory.Coding.VarshamovTenengolts

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Source Discrepancy Witnesses and Repaired Statements for arXiv:2201.02013v1

This module commits compiling counterexamples on genuine binary word carriers and proves the sharp
repaired statements for the two statement discrepancies in Wentu Song, Kui Cai, and Tuan Thanh
Nguyen, *List-decodable Codes for Single-deletion Single-substitution with List-size Two*
(`arXiv:2201.02013v1`); see also `README.md#formalization-notes`:

1. **Lemma 2 (Section IV, `arXiv:2201.02013v1`, lines 403–412)**: sets the initial cutpoint
   to $p_0 = 1$ (in $1$-based indexing) and requires constant sign of $u_i(x, x')$ on
   $[p_{j-1} + 1, p_j]$, thereby omitting $u_1(x, x') = \mathrm{wt}(x) - \mathrm{wt}(x')$. On
   non-constant length-$6$ words (`![1, 1, 0, 0, 0, 1]` and `![0, 0, 0, 1, 1, 0]`), both
   $f_1 = 9$ and $f_2 = 25$ match and $u_i$ has constant sign on $[2, 4]$ ($\le 0$) and on
   $[5, 6]$ ($\ge 0$), yet $u_1 = 1 \neq 0$ and $x \neq x'$. Repairing $p_0 = 0$ (starting the
   first block at the initial coordinate) restores $u_i = 0$ for all $i$ and $x = x'$.
2. **Strict syndrome-difference sum bound at $j = 1$ (`arXiv:2201.02013v1`, lines 567, 719, 869,
   1016, 1096)**: writes $\sum_{i=1}^n M i^{j-1} < M n^j$ (with $M \in \{1, 2\}$), which is an
   equality $M n = M n^1$ at $j = 1$. Since $u_1 = \mathrm{wt}(x) - \mathrm{wt}(x') = 0$, omitting
   the $i = 1$ summand yields the sharp strict inequality $\lvert f_j(x) - f_j(x') \rvert < M n^j$
   for every $j \ge 1$ and $n \ge 1$.

## Main declarations

* `Papers.arxiv_2201_02013.lemma2_p0_one_counterexample`: concrete length-$6$ non-constant
  counterexample to Lemma 2 when $p_0 = 1$ ($1$-indexed).
* `Papers.arxiv_2201_02013.lemma2_repaired`: sharp two-block sign-vanishing theorem with $p_0 = 0$.
* `Papers.arxiv_2201_02013.sum_bound_j_one_counterexample`: exact equality
  $\sum_{i=1}^n M i^{1-1} = M n^1$ refuting the strict inequality over all $n$ summands at $j = 1$.
* `Papers.arxiv_2201_02013.sum_bound_repaired_of_u0_zero`: sharp strict inequality
  $\bigl\lvert \sum_{i=0}^{n-1} u_i (i + 1)^{j - 1} \bigr\rvert < M n^j$ whenever $u_0 = 0$ and
  $\lvert u_i \rvert \le M$ with $M \ge 1$ and $n \ge 1$.

## Source correspondence

* Compiled TeX source of `arXiv:2201.02013v1`
  (`List-decodable_Codes_for_Single-deletion_Single-substitution_with_List-size_Two_-_Full.tex`):
  * Lemma 2 (Section IV, lines 403–412): `Papers.arxiv_2201_02013.lemma2_p0_one_counterexample`,
    `Papers.arxiv_2201_02013.lemma2_repaired`.
  * Strict sum inequality at $j = 1$ (lines 567, 719, 869, 1016, 1096):
    `Papers.arxiv_2201_02013.sum_bound_j_one_counterexample`,
    `Papers.arxiv_2201_02013.sum_bound_repaired_of_u0_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2201_02013

open TauCeti

/-- Counterexample to Lemma 2 (`\label{PT-sgn-eq}` of `arXiv:2201.02013v1`, lines 403–412) with
$p_0 = 1$ ($1$-indexed): the non-constant words $x = (1, 1, 0, 0, 0, 1)$ and
$x' = (0, 0, 0, 1, 1, 0)$ satisfy $f_1(x) = f_1(x')$ and $f_2(x) = f_2(x')$, and with
$p_1 = 4$ ($1$-indexed) satisfy $u_i(x, x') \le 0$ on $i \in [2, 4]$ and $u_i(x, x') \ge 0$ on
$i \in [5, 6]$, yet $u_1(x, x') = 1 \neq 0$ and $x \neq x'$. -/
theorem lemma2_p0_one_counterexample :
    let x : Fin 6 → ZMod 2 := ![1, 1, 0, 0, 0, 1]
    let x' : Fin 6 → ZMod 2 := ![0, 0, 0, 1, 1, 0]
    x ≠ Function.const _ 0 ∧ x ≠ Function.const _ 1 ∧
      x' ≠ Function.const _ 0 ∧ x' ≠ Function.const _ 1 ∧
      vtSyndrome 1 x = vtSyndrome 1 x' ∧
      vtSyndrome 2 x = vtSyndrome 2 x' ∧
      (∀ i : Fin 6, 1 ≤ i.val → i.val < 4 → tailWeightDiff x x' i ≤ 0) ∧
      (∀ i : Fin 6, 4 ≤ i.val → 0 ≤ tailWeightDiff x x' i) ∧
      tailWeightDiff x x' 0 ≠ 0 ∧ x ≠ x' := by
  intro x x'
  obtain ⟨hf1, hf2, hb1, hb2, hu0, hne⟩ := signBlocks_p0_zero_sharpness_witness
  refine ⟨?_, ?_, ?_, ?_, hf1, hf2, hb1, hb2, ?_, hne⟩
  · intro h
    have h0 : x 0 = 0 := congrFun h 0
    revert h0
    decide
  · intro h
    have h2 : x 2 = 1 := congrFun h 2
    revert h2
    decide
  · intro h
    have h3 : x' 3 = 0 := congrFun h 3
    revert h3
    decide
  · intro h
    have h0 : x' 0 = 1 := congrFun h 0
    revert h0
    decide
  · rw [hu0]
    decide

/-- Sharp repaired form of Lemma 2 (`\label{PT-sgn-eq}` for $m = 1$) with initial cutpoint
$p_0 = 0$ ($1$-indexed), i.e., including index $0$ ($1$-indexed index $1$) in the first
constant-sign block. -/
theorem lemma2_repaired {n : ℕ} {x x' : Fin n → ZMod 2}
    (hf1 : vtSyndrome 1 x = vtSyndrome 1 x')
    (hf2 : vtSyndrome 2 x = vtSyndrome 2 x')
    (p₁ : ℕ) (hp₁ : p₁ ≤ n)
    (hb1 : (∀ i : Fin n, i.val < p₁ → 0 ≤ tailWeightDiff x x' i) ∨
      (∀ i : Fin n, i.val < p₁ → tailWeightDiff x x' i ≤ 0))
    (hb2 : (∀ i : Fin n, p₁ ≤ i.val → 0 ≤ tailWeightDiff x x' i) ∨
      (∀ i : Fin n, p₁ ≤ i.val → tailWeightDiff x x' i ≤ 0)) :
    x = x' :=
  eq_of_vtSyndrome_eq_of_two_signBlocks hf1 hf2 p₁ hp₁ hb1 hb2

/-- Counterexample to the strict inequality $\sum_{i=1}^n M i^{j-1} < M n^j$ at $j = 1$
(`arXiv:2201.02013v1`, lines 567, 719, 869, 1016, 1096): at $j = 1$, both sides equal $M n$. -/
theorem sum_bound_j_one_counterexample (n M : ℕ) :
    ∑ i : Fin n, M * (i.val + 1) ^ (1 - 1) = M * n ^ 1 := by
  simp [mul_comm]

/-- Sharp repaired strict inequality for Cases (i)–(vi) (`arXiv:2201.02013v1`, lines 567, 719,
869, 1016, 1096): omitting the $i = 0$ ($1$-indexed $i = 1$) summand via $u_0 = 0$ gives
$\bigl\lvert \sum_{i=0}^{n-1} u_i (i + 1)^{j - 1} \bigr\rvert < M n^j$ for every $n \ge 1$,
$j \ge 1$, and $M \ge 1$. -/
theorem sum_bound_repaired_of_u0_zero {n : ℕ} (hn : 0 < n) {j : ℕ} (hj : 1 ≤ j)
    {M : ℕ} (hM : 1 ≤ M) {u : Fin n → ℤ}
    (hu0 : u ⟨0, hn⟩ = 0) (hub : ∀ i : Fin n, |u i| ≤ (M : ℤ)) :
    |∑ i : Fin n, u i * ((i.val + 1 : ℤ) ^ (j - 1))| < (M : ℤ) * (n : ℤ) ^ j := by
  let i₀ : Fin n := ⟨0, hn⟩
  let g : Fin n → ℤ := fun i ↦ if i = i₀ then 0 else (M : ℤ) * ((i.val + 1 : ℤ) ^ (j - 1))
  have hterm : ∀ i : Fin n, |u i * ((i.val + 1 : ℤ) ^ (j - 1))| ≤ g i := by
    intro i
    dsimp only [g]
    split_ifs with hi
    · rw [hi, hu0, zero_mul, abs_zero]
    · rw [abs_mul]
      have hpos : (0 : ℤ) ≤ (i.val + 1 : ℤ) ^ (j - 1) := by positivity
      rw [abs_of_nonneg hpos]
      exact mul_le_mul_of_nonneg_right (hub i) hpos
  have hsum_abs : |∑ i : Fin n, u i * ((i.val + 1 : ℤ) ^ (j - 1))| ≤ ∑ i : Fin n, g i :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm i)
  have hg_add :
      (∑ i : Fin n, g i) + (M : ℤ) = ∑ i : Fin n, (M : ℤ) * ((i.val + 1 : ℤ) ^ (j - 1)) := by
    have hpt : ∀ i : Fin n,
        g i + (if i = i₀ then (M : ℤ) else 0) = (M : ℤ) * ((i.val + 1 : ℤ) ^ (j - 1)) := by
      intro i
      dsimp only [g]
      split_ifs with hi
      · rw [hi]
        simp [i₀]
      · ring
    have hsum_eq : (∑ i : Fin n, (g i + if i = i₀ then (M : ℤ) else 0)) =
        ∑ i : Fin n, (M : ℤ) * ((i.val + 1 : ℤ) ^ (j - 1)) :=
      Finset.sum_congr rfl fun i _ ↦ hpt i
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      at hsum_eq
    exact hsum_eq
  have hfull : (∑ i : Fin n, (M : ℤ) * ((i.val + 1 : ℤ) ^ (j - 1))) ≤ (M : ℤ) * (n : ℤ) ^ j := by
    have hj_eq : (j - 1) + 1 = j := Nat.sub_add_cancel hj
    calc (∑ i : Fin n, (M : ℤ) * ((i.val + 1 : ℤ) ^ (j - 1)))
      _ ≤ ∑ _ : Fin n, (M : ℤ) * ((n : ℤ) ^ (j - 1)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi_le : (0 : ℤ) ≤ (i.val + 1 : ℤ) := by positivity
          have hi_n : (i.val + 1 : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr i.isLt
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi_le hi_n (j - 1))
            (Int.natCast_nonneg M)
      _ = (n : ℤ) * ((M : ℤ) * ((n : ℤ) ^ (j - 1))) := by simp
      _ = (M : ℤ) * ((n : ℤ) ^ (j - 1) * (n : ℤ)) := by ring
      _ = (M : ℤ) * (n : ℤ) ^ j := by rw [← pow_succ, hj_eq]
  have hM_pos : (0 : ℤ) < (M : ℤ) := by omega
  linarith

end Papers.arxiv_2201_02013
