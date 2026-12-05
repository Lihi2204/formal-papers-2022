module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Ghodousian, Sara Zal, "A fast
   algorithm for the linear programming problem constrained with the Weighted power mean-Fuzzy
   Relational Equalities (WPM-FRE)", arXiv:2207.06378 (v1), https://arxiv.org/abs/2207.06378.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06378.FeasibleRegion
public import Mathlib.Order.Filter.Extr

/-!
# Matrix Simplification Rules and Linear Optimization over WPM-FRE Systems

This module formalizes the matrix simplification operations and linear programming resolution
results from Sections 4–5 of Amin Ghodousian and Sara Zal, *A fast algorithm for the linear
programming problem constrained with the Weighted power mean-Fuzzy Relational Equalities
(WPM-FRE)* (`arXiv:2207.06378v1`).

## Main declarations

- `Papers.arxiv_2207_06378.IsEquivOp`, `Papers.arxiv_2207_06378.resetEntry`: equivalence
  operations preserving the feasible region $S(A, b)$ and single-entry zeroing (Definition 7).
- `Papers.arxiv_2207_06378.corollary3_resetEntry_of_nonempty`,
  `Papers.arxiv_2207_06378.corollary3_unrepaired_counterexample`,
  `Papers.arxiv_2207_06378.corollary3_nondegenerate_witness`: zeroing an entry with
  $\varphi(a_{i j_0}, x_{j_0}) < b_i$ for all $x \in S(A, b)$ under $S(A, b) \ne \emptyset$,
  together with a $1 \times 2$ counterexample when $S(A, b) = \emptyset$ and a non-degenerate
  positive witness (Corollary 3).
- `Papers.arxiv_2207_06378.lemma4_first_simplification`: zeroing entries in $J^\infty(i)$
  (Lemma 4).
- `Papers.arxiv_2207_06378.lemma5_second_simplification`: zeroing dominated active entries in
  $J(k)$ (Lemma 5).
- `Papers.arxiv_2207_06378.linearObj`, `Papers.arxiv_2207_06378.negCostObj`,
  `Papers.arxiv_2207_06378.posCostObj`: linear objective $c^T x$ and its negative/positive
  cost subproblem objectives $Z_1(x)$ and $Z_2(x)$.
- `Papers.arxiv_2207_06378.matMaxSol_isMin_negCostObj`,
  `Papers.arxiv_2207_06378.exists_choiceMinSol_isMin_posCostObj`: feasibility and
  optimality of $\overline{X}$ for subproblem $Z_1$, and existence of a feasible cell minimum
  $\underline{X}(e^*)$ optimal for subproblem $Z_2$.
- `Papers.arxiv_2207_06378.optSol`, `Papers.arxiv_2207_06378.theorem6_optSol_lower_bound`,
  `Papers.arxiv_2207_06378.corollary4_optSol_optimal`,
  `Papers.arxiv_2207_06378.exists_optSol_optimal`: combined candidate solution $x^*$, lower
  bound $c^T x^* \le c^T x$, and global optimality in $S(A, b)$ (Theorem 6, Corollary 4).

## Source correspondence

- Section 4, Definition 7 (`main.tex:218`): `IsEquivOp`, `resetEntry`.
- Section 4, Corollary 3 (`main.tex:222`): `corollary3_resetEntry_of_nonempty`,
  `corollary3_unrepaired_counterexample`, `corollary3_nondegenerate_witness`.
- Section 4, Lemma 4 (`main.tex:226`): `lemma4_first_simplification`.
- Section 4, Lemma 5 (`main.tex:232`): `lemma5_second_simplification`.
- Section 5, Subproblems $Z_1$ and $Z_2$ (`main.tex:240`): `linearObj`, `negCostObj`,
  `posCostObj`, `matMaxSol_isMin_negCostObj`, `exists_choiceMinSol_isMin_posCostObj`.
- Section 5, Theorem 6 (`main.tex:244`): `optSol`, `theorem6_optSol_lower_bound`.
- Section 5, Corollary 4 (`main.tex:252`): `corollary4_optSol_optimal`, `exists_optSol_optimal`.

## Formalization Notes

1. In `arXiv:2207.06378v1` (Section 4, Corollary 3, `main.tex:222`), the statement that
   $\varphi(a_{i j_0}, x_{j_0}) < b_i$ for all $x \in S(A, b)$ implies that resetting $a_{i j_0}$
   to $0$ is an equivalence operation omits the standing feasibility hypothesis
   $S(A, b) \ne \emptyset$: when $S(A, b) = \emptyset$, the strict inequality holds vacuously,
   whereas resetting $a_{i j_0}$ to $0$ can yield a nonempty feasible set $S(A', b) \ne \emptyset$.
   `corollary3_resetEntry_of_nonempty` assumes `(feasibleSet w p A b).Nonempty`, and
   `corollary3_unrepaired_counterexample` exhibits the $1 \times 2$ counterexample ($w = 1/2$,
   $p = 1$, $A = [1\;\; 1/2]$, $b = [1/4]$, $i = 0$, $j_0 = 0$).
2. In `arXiv:2207.06378v1` (Section 5, Corollary 4, `main.tex:252`), the phrase
   "$x^*$ as defined in Theorem 5" is a numbering typo for Theorem 6 (`main.tex:244`).
-/

public section

namespace Papers.arxiv_2207_06378

open unitInterval

section SimplificationRules

/-- **Definition 7 (`main.tex:218`)**: replacing the fuzzy relation matrix $A$ by $A'$ is an
equivalence operation if $S(A', b) = S(A, b)$. -/
def IsEquivOp {m n : ℕ} (w p : ℝ) (A A' : Matrix (Fin m) (Fin n) unitInterval)
    (b : Fin m → unitInterval) : Prop :=
  feasibleSet w p A' b = feasibleSet w p A b

/-- Unapplied definitional equation for `IsEquivOp`. -/
lemma isEquivOp_def {m n : ℕ} (w p : ℝ) :
    IsEquivOp (m := m) (n := n) w p =
      fun A A' b ↦ feasibleSet w p A' b = feasibleSet w p A b := by
  unfold IsEquivOp; rfl

/-- Characterization of `IsEquivOp`. -/
@[simp, grind =]
lemma isEquivOp_iff {m n : ℕ} (w p : ℝ) (A A' : Matrix (Fin m) (Fin n) unitInterval)
    (b : Fin m → unitInterval) :
    IsEquivOp w p A A' b ↔ feasibleSet w p A' b = feasibleSet w p A b := by
  unfold IsEquivOp; rfl

/-- Resetting the `(i, j₀)`-entry of $A$ to $0$. -/
def resetEntry {m n : ℕ} (A : Matrix (Fin m) (Fin n) unitInterval) (i : Fin m)
    (j₀ : Fin n) : Matrix (Fin m) (Fin n) unitInterval :=
  Matrix.updateRow A i (Function.update (A i) j₀ 0)

/-- Unapplied definitional equation for `resetEntry`. -/
lemma resetEntry_def {m n : ℕ} :
    resetEntry (m := m) (n := n) =
      fun A i j₀ ↦ Matrix.updateRow A i (Function.update (A i) j₀ 0) := by
  unfold resetEntry; rfl

/-- Evaluation of `resetEntry A i j₀` at `(i, j₀)`. -/
@[simp, grind =]
lemma resetEntry_apply_same {m n : ℕ} (A : Matrix (Fin m) (Fin n) unitInterval) (i : Fin m)
    (j₀ : Fin n) :
    resetEntry A i j₀ i j₀ = 0 := by
  simp [resetEntry]

/-- Evaluation of `resetEntry A i j₀` on rows `r ≠ i`. -/
@[simp, grind =]
lemma resetEntry_apply_ne_row {m n : ℕ} (A : Matrix (Fin m) (Fin n) unitInterval) {i r : Fin m}
    (hr : r ≠ i) (j₀ j : Fin n) :
    resetEntry A i j₀ r j = A r j := by
  simp [resetEntry, hr]

/-- Evaluation of `resetEntry A i j₀` on columns `j ≠ j₀`. -/
@[simp, grind =]
lemma resetEntry_apply_ne_col {m n : ℕ} (A : Matrix (Fin m) (Fin n) unitInterval) (i : Fin m)
    {j₀ j : Fin n} (hj : j ≠ j₀) :
    resetEntry A i j₀ i j = A i j := by
  simp [resetEntry, hj]

/-- Row evaluation of `resetEntry A i j₀` at row `i`. -/
@[simp, grind =]
lemma resetEntry_row_same {m n : ℕ} (A : Matrix (Fin m) (Fin n) unitInterval) (i : Fin m)
    (j₀ : Fin n) :
    resetEntry A i j₀ i = Function.update (A i) j₀ 0 := by
  simp [resetEntry]

/-- Row evaluation of `resetEntry A i j₀` at a row `r ≠ i`. -/
@[simp, grind =]
lemma resetEntry_row_ne {m n : ℕ} (A : Matrix (Fin m) (Fin n) unitInterval) {i r : Fin m}
    (hr : r ≠ i) (j₀ : Fin n) :
    resetEntry A i j₀ r = A r := by
  simp [resetEntry, hr]

private lemma isEquivOp_resetEntry_of_mem_lt {m n : ℕ} [NeZero n] {w p : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    {A : Matrix (Fin m) (Fin n) unitInterval} {b : Fin m → unitInterval}
    {i : Fin m} {j₀ : Fin n}
    (hltA : ∀ x ∈ feasibleSet w p A b, wpm w p (A i j₀) (x j₀) < b i)
    (hltA' : ∀ x ∈ feasibleSet w p (resetEntry A i j₀) b, wpm w p (A i j₀) (x j₀) < b i) :
    IsEquivOp w p A (resetEntry A i j₀) b := by
  rw [isEquivOp_iff]
  ext x
  rw [mem_feasibleSet_iff, mem_feasibleSet_iff, funext_iff, funext_iff]
  simp only [matWpmComp_apply]
  constructor
  · intro hx r
    have hx_mem : x ∈ feasibleSet w p (resetEntry A i j₀) b := by
      rw [mem_feasibleSet_iff, funext_iff]
      intro q
      simpa only [matWpmComp_apply] using hx q
    by_cases hr : r = i
    · subst hr
      have hrow := hx r
      rw [rowWpmComp_eq_iff] at hrow ⊢
      rcases hrow with ⟨hle_all, j₁, hj₁_eq⟩
      have hlt_j₀ : wpm w p (A r j₀) (x j₀) < b r := hltA' x hx_mem
      have hj₁_ne : j₁ ≠ j₀ := by
        intro h_eq
        subst h_eq
        rw [resetEntry_apply_same] at hj₁_eq
        have hmono : wpm w p 0 (x j₁) ≤ wpm w p (A r j₁) (x j₁) :=
          wpm_mono_left hw0 hw1 hp (A r j₁).2.1 (x j₁)
        rw [hj₁_eq] at hmono
        exact not_lt_of_ge hmono hlt_j₀
      refine ⟨?_, j₁, ?_⟩
      · intro j
        by_cases hj : j = j₀
        · subst hj
          exact hlt_j₀.le
        · have h_entry := hle_all j
          rwa [resetEntry_apply_ne_col A r hj] at h_entry
      · rwa [resetEntry_apply_ne_col A r hj₁_ne] at hj₁_eq
    · have hrow := hx r
      rwa [resetEntry_row_ne A hr j₀] at hrow
  · intro hx r
    have hx_mem : x ∈ feasibleSet w p A b := by
      rw [mem_feasibleSet_iff, funext_iff]
      intro q
      simpa only [matWpmComp_apply] using hx q
    by_cases hr : r = i
    · subst hr
      have hrow := hx r
      rw [rowWpmComp_eq_iff] at hrow ⊢
      rcases hrow with ⟨hle_all, j₁, hj₁_eq⟩
      have hlt_j₀ : wpm w p (A r j₀) (x j₀) < b r := hltA x hx_mem
      have hj₁_ne : j₁ ≠ j₀ := by
        intro h_eq
        subst h_eq
        exact hlt_j₀.ne hj₁_eq
      refine ⟨?_, j₁, ?_⟩
      · intro j
        by_cases hj : j = j₀
        · subst hj
          rw [resetEntry_apply_same]
          exact (wpm_mono_left hw0 hw1 hp (A r j).2.1 (x j)).trans (hle_all j)
        · rw [resetEntry_apply_ne_col A r hj]
          exact hle_all j
      · rw [resetEntry_apply_ne_col A r hj₁_ne]
        exact hj₁_eq
    · rw [resetEntry_row_ne A hr j₀]
      exact hx r

/-- **Corollary 3 (`main.tex:222`, repaired feasibility hypothesis)**: when
$S(A, b) \ne \emptyset$, if $\varphi(a_{i j_0}, x_{j_0}) < b_i$ for every $x \in S(A, b)$,
then resetting $a_{i j_0}$ to $0$ is an equivalence operation. -/
theorem corollary3_resetEntry_of_nonempty {m n : ℕ} [NeZero n] {w p : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    {A : Matrix (Fin m) (Fin n) unitInterval} {b : Fin m → unitInterval}
    (hne : (feasibleSet w p A b).Nonempty)
    {i : Fin m} {j₀ : Fin n}
    (hlt : ∀ x ∈ feasibleSet w p A b, wpm w p (A i j₀) (x j₀) < b i) :
    IsEquivOp w p A (resetEntry A i j₀) b := by
  refine isEquivOp_resetEntry_of_mem_lt hw0 hw1 hp hlt ?_
  have hmax_mem : matMaxSol w p A b ∈ feasibleSet w p A b :=
    (corollary2_feasibleSet_nonempty_iff hw0 hw1 hp A b).mp hne
  have hrows : ∀ r : Fin m, (rowFeasibleSet w p (A r) (b r)).Nonempty := by
    intro r
    rcases hne with ⟨y, hy⟩
    rw [feasibleSet_eq_iInter, Set.mem_iInter] at hy
    exact ⟨y, hy r⟩
  rcases (rowFeasibleSet_nonempty_iff_idxSet hw0 hw1 hp (A i) (b i)).mp (hrows i) with ⟨hU, _⟩
  have hj₀U : j₀ ∉ rowUpperIdxSet w p (A i) (b i) := by
    rw [hU]
    exact Finset.notMem_empty j₀
  intro x hx'
  by_cases hj₀A : j₀ ∈ rowActiveIdxSet w p (A i) (b i)
  · have hbr := (mem_rowActiveIdxSet_iff_le_and_branch w p (A i) (b i) j₀).mp hj₀A
    have hmax_lt : matMaxSol w p A b j₀ < solveCoord w p (A i j₀) (b i) :=
      (wpm_lt_iff_lt_solveCoord hw0 hw1 hp hbr.1 hbr.2 _).mp (hlt _ hmax_mem)
    have hex_r : ∃ r : Fin m, rowMaxSol w p (A r) (b r) j₀ < solveCoord w p (A i j₀) (b i) := by
      by_contra! hall
      have hle_mat : Pi.single j₀ (solveCoord w p (A i j₀) (b i)) ≤ matMaxSol w p A b := by
        rw [le_matMaxSol_iff]
        intro r j
        by_cases hj : j = j₀
        · subst hj
          rw [Pi.single_eq_same]
          exact hall r
        · rw [Pi.single_eq_of_ne hj]
          exact (rowMaxSol w p (A r) (b r) j).2.1
      have hcoord := hle_mat j₀
      rw [Pi.single_eq_same] at hcoord
      exact not_lt_of_ge hcoord hmax_lt
    rcases hex_r with ⟨r, hr_lt⟩
    have hri : r ≠ i := by
      intro h_eq
      subst h_eq
      rw [rowMaxSol_apply_of_mem w p (A r) (b r) hj₀A] at hr_lt
      exact lt_irrefl _ hr_lt
    have hxr : x ∈ rowFeasibleSet w p (A r) (b r) := by
      rw [mem_feasibleSet_iff, funext_iff] at hx'
      have hrow := hx' r
      simpa only [matWpmComp_apply, resetEntry_row_ne A hri j₀, mem_rowFeasibleSet_iff] using hrow
    have hle_r : x ≤ rowMaxSol w p (A r) (b r) :=
      (theorem2_isGreatest_rowMaxSol hw0 hw1 hp (hrows r)).2 hxr
    have hxj₀_lt : x j₀ < solveCoord w p (A i j₀) (b i) :=
      lt_of_le_of_lt (hle_r j₀) hr_lt
    exact (wpm_lt_iff_lt_solveCoord hw0 hw1 hp hbr.1 hbr.2 (x j₀)).mpr hxj₀_lt
  · have hj₀I : j₀ ∈ rowInftyIdxSet w p (A i) (b i) := by
      by_contra hnotI
      exact hj₀A ((mem_rowActiveIdxSet_iff w p (A i) (b i) j₀).mpr ⟨hj₀U, hnotI⟩)
    rw [mem_rowInftyIdxSet_iff] at hj₀I
    exact lemma2_lt_of_lt_threshold hw0 hw1 hp hj₀I.1 hj₀I.2 (x j₀)

/-- Counterexample showing that Corollary 3 (`main.tex:222`) fails without assuming
$S(A, b) \ne \emptyset$: for $m = 1$, $n = 2$, $w = 1/2$, $p = 1$, $A = [1\;\; 1/2]$, and
$b = [1/4]$, $S(A, b) = \emptyset$ so $\varphi(a_{0,0}, x_0) < b_0$ holds vacuously for all
$x \in S(A, b)$, yet resetting $a_{0,0}$ to $0$ yields $(0, 0) \in S(A', b) \ne \emptyset$. -/
theorem corollary3_unrepaired_counterexample :
    let w : ℝ := 1 / 2
    let p : ℝ := 1
    let A : Matrix (Fin 1) (Fin 2) unitInterval :=
      !![⟨1, by norm_num⟩, ⟨1 / 2, by norm_num⟩]
    let b : Fin 1 → unitInterval := ![⟨1 / 4, by norm_num⟩]
    0 < w ∧ w < 1 ∧ 0 < p ∧
      (∀ x ∈ feasibleSet w p A b, wpm w p (A 0 0) (x 0) < b 0) ∧
      ¬ IsEquivOp w p A (resetEntry A 0 0) b := by
  intro w p A b
  have hw0 : 0 < w := by norm_num [w]
  have hw1 : w < 1 := by norm_num [w]
  have hp : 0 < p := by norm_num [p]
  have hemp : feasibleSet w p A b = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have hgt : (b 0 : ℝ) / w ^ (1 / p) < (A 0 0 : ℝ) := by norm_num [w, p, A, b]
    have hrow_emp := lemma1_empty_of_gt_div_rpow (a := A 0) (b := b 0) hw0 hw1 hp hgt
    rw [feasibleSet_eq_iInter, Set.mem_iInter] at hx
    have hx0 := hx 0
    rw [hrow_emp] at hx0
    exact Set.notMem_empty x hx0
  have h0_mem : (0 : Fin 2 → unitInterval) ∈ feasibleSet w p (resetEntry A 0 0) b := by
    rw [mem_feasibleSet_iff, funext_iff]
    intro i
    rw [Subsingleton.elim i 0]
    simp only [matWpmComp_apply]
    rw [rowWpmComp_eq_iff]
    refine ⟨?_, 1, ?_⟩
    · intro j
      rcases eq_or_ne j 0 with rfl | hj
      · rw [resetEntry_apply_same, Pi.zero_apply, ← Subtype.coe_le_coe,
          wpm_zero_right hw0 hw1 hp]
        norm_num [w, p, b]
      · rw [resetEntry_apply_ne_col A 0 hj, Pi.zero_apply, ← Subtype.coe_le_coe,
          wpm_zero_right hw0 hw1 hp]
        have hj1 : j = 1 := by
          fin_cases j
          · exact absurd rfl hj
          · rfl
        subst hj1
        norm_num [w, p, A, b]
    · rw [resetEntry_apply_ne_col A 0 (by decide), Pi.zero_apply, ← Subtype.coe_inj,
        wpm_zero_right hw0 hw1 hp]
      norm_num [w, p, A, b]
  refine ⟨hw0, hw1, hp, ?_, ?_⟩
  · intro x hx
    rw [hemp] at hx
    exact False.elim (Set.notMem_empty x hx)
  · rw [isEquivOp_iff, hemp]
    intro heq
    rw [heq] at h0_mem
    exact Set.notMem_empty _ h0_mem

/-- Non-degenerate positive witness for Corollary 3 (`corollary3_resetEntry_of_nonempty`):
for $m = 1$, $n = 2$, $w = 1/2$, $p = 1$, $A = [1/4\;\; 1]$, and $b = [3/4]$, we have
$a_{0,0} = 1/4 \ne 0$, $(0, 1/2) \in S(A, b) \ne \emptyset$, and $\varphi(a_{0,0}, x_0) < b_0$
for every $x \in S(A, b)$, so resetting $a_{0,0}$ to $0$ is an equivalence operation. -/
theorem corollary3_nondegenerate_witness :
    let w : ℝ := 1 / 2
    let p : ℝ := 1
    let A : Matrix (Fin 1) (Fin 2) unitInterval :=
      !![⟨1 / 4, by norm_num⟩, ⟨1, by norm_num⟩]
    let b : Fin 1 → unitInterval := ![⟨3 / 4, by norm_num⟩]
    0 < w ∧ w < 1 ∧ 0 < p ∧ A 0 0 ≠ 0 ∧
      (feasibleSet w p A b).Nonempty ∧
      (∀ x ∈ feasibleSet w p A b, wpm w p (A 0 0) (x 0) < b 0) ∧
      IsEquivOp w p A (resetEntry A 0 0) b := by
  intro w p A b
  have hw0 : 0 < w := by norm_num [w]
  have hw1 : w < 1 := by norm_num [w]
  have hp : 0 < p := by norm_num [p]
  have hp1 : p = 1 := rfl
  have ha00 : A 0 0 ≠ 0 := by
    intro h0
    have hval := congrArg Subtype.val h0
    norm_num [A] at hval
  let x₀ : Fin 2 → unitInterval := ![0, ⟨1 / 2, by norm_num⟩]
  have hx₀_mem : x₀ ∈ feasibleSet w p A b := by
    rw [mem_feasibleSet_iff, funext_iff]
    intro i
    rw [Subsingleton.elim i 0, matWpmComp_apply, rowWpmComp_eq_iff]
    refine ⟨?_, 1, ?_⟩
    · intro j
      fin_cases j
      · rw [← Subtype.coe_le_coe, wpm_val hw0 hw1 hp]
        simp only [hp1, Real.rpow_one, one_div, inv_one]
        norm_num [w, A, b, x₀]
      · rw [← Subtype.coe_le_coe, wpm_val hw0 hw1 hp]
        simp only [hp1, Real.rpow_one, one_div, inv_one]
        norm_num [w, A, b, x₀]
    · rw [← Subtype.coe_inj, wpm_val hw0 hw1 hp]
      simp only [hp1, Real.rpow_one, one_div, inv_one]
      norm_num [w, A, b, x₀]
  have hne : (feasibleSet w p A b).Nonempty := ⟨x₀, hx₀_mem⟩
  have hbp : 1 - w ≤ (b 0 : ℝ) ^ p := by
    simp only [hp1, Real.rpow_one]
    norm_num [w, b]
  have hlt_thresh : (A 0 0 : ℝ) < (((b 0 : ℝ) ^ p + w - 1) / w) ^ (1 / p) := by
    simp only [hp1, Real.rpow_one, one_div, inv_one]
    norm_num [w, A, b]
  have hlt : ∀ x ∈ feasibleSet w p A b, wpm w p (A 0 0) (x 0) < b 0 := fun x _ ↦
    lemma2_lt_of_lt_threshold hw0 hw1 hp hbp hlt_thresh (x 0)
  exact ⟨hw0, hw1, hp, ha00, hne, hlt,
    corollary3_resetEntry_of_nonempty hw0 hw1 hp hne hlt⟩

/-- **Lemma 4 (first simplification, `main.tex:226`)**: if $j_0 \in J^\infty(i)$, then resetting
$a_{i j_0}$ to $0$ is an equivalence operation. -/
theorem lemma4_first_simplification {m n : ℕ} [NeZero n] {w p : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    {A : Matrix (Fin m) (Fin n) unitInterval} {b : Fin m → unitInterval}
    {i : Fin m} {j₀ : Fin n}
    (hj₀ : j₀ ∈ rowInftyIdxSet w p (A i) (b i)) :
    IsEquivOp w p A (resetEntry A i j₀) b := by
  rw [mem_rowInftyIdxSet_iff] at hj₀
  have hlt_all : ∀ y : unitInterval, wpm w p (A i j₀) y < b i :=
    lemma2_lt_of_lt_threshold hw0 hw1 hp hj₀.1 hj₀.2
  exact isEquivOp_resetEntry_of_mem_lt hw0 hw1 hp
    (fun x _ ↦ hlt_all (x j₀)) (fun x _ ↦ hlt_all (x j₀))

/-- **Lemma 5 (second simplification, `main.tex:232`)**: if $j_0 \in J(k) \cap J(i)$ with
$i \ne k$ and $b_i^p - b_k^p < w (a_{i j_0}^p - a_{k j_0}^p)$, then resetting $a_{k j_0}$ to $0$
is an equivalence operation. -/
theorem lemma5_second_simplification {m n : ℕ} [NeZero n] {w p : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    {A : Matrix (Fin m) (Fin n) unitInterval} {b : Fin m → unitInterval}
    {i k : Fin m} {j₀ : Fin n}
    (hk : j₀ ∈ rowActiveIdxSet w p (A k) (b k))
    (hik : i ≠ k)
    (hi : j₀ ∈ rowActiveIdxSet w p (A i) (b i))
    (hineq : (b i : ℝ) ^ p - (b k : ℝ) ^ p < w * ((A i j₀ : ℝ) ^ p - (A k j₀ : ℝ) ^ p)) :
    IsEquivOp w p A (resetEntry A k j₀) b := by
  have hbr_i := (mem_rowActiveIdxSet_iff_le_and_branch w p (A i) (b i) j₀).mp hi
  have hbr_k := (mem_rowActiveIdxSet_iff_le_and_branch w p (A k) (b k) j₀).mp hk
  have hsol_lt : solveCoord w p (A i j₀) (b i) < solveCoord w p (A k j₀) (b k) := by
    rw [← Subtype.coe_lt_coe, solveCoord_val hw0 hw1 hp hbr_i.1 hbr_i.2,
      solveCoord_val hw0 hw1 hp hbr_k.1 hbr_k.2]
    have h1w_pos : 0 < 1 - w := sub_pos.mpr hw1
    have h1p_pos : 0 < 1 / p := one_div_pos.mpr hp
    have hbase_nonneg :
        0 ≤ ((b i : ℝ) ^ p - w * (A i j₀ : ℝ) ^ p) / (1 - w) := by
      have hval := solveCoord_val hw0 hw1 hp hbr_i.1 hbr_i.2
      have hnonneg := (solveCoord w p (A i j₀) (b i)).2.1
      rw [hval] at hnonneg
      have hrpow := Real.rpow_nonneg hnonneg p
      have hw_rpow_pos : 0 < w ^ (1 / p) := Real.rpow_pos_of_pos hw0 (1 / p)
      have ha_mul : w ^ (1 / p) * (A i j₀ : ℝ) ≤ (b i : ℝ) := by
        have := (le_div_iff₀ hw_rpow_pos).mp hbr_i.1
        linarith
      have hwa_le : w * (A i j₀ : ℝ) ^ p ≤ (b i : ℝ) ^ p := by
        have h1 := Real.rpow_le_rpow (mul_nonneg hw_rpow_pos.le (A i j₀).2.1) ha_mul hp.le
        rw [Real.mul_rpow hw_rpow_pos.le (A i j₀).2.1, ← Real.rpow_mul hw0.le,
          one_div_mul_cancel hp.ne', Real.rpow_one] at h1
        exact h1
      exact div_nonneg (sub_nonneg.mpr hwa_le) h1w_pos.le
    have hnum_lt :
        (b i : ℝ) ^ p - w * (A i j₀ : ℝ) ^ p < (b k : ℝ) ^ p - w * (A k j₀ : ℝ) ^ p := by
      linarith
    exact Real.rpow_lt_rpow hbase_nonneg (div_lt_div_of_pos_right hnum_lt h1w_pos) h1p_pos
  have hrow_lt : ∀ x : Fin n → unitInterval,
      rowWpmComp w p (A i) x = b i → wpm w p (A k j₀) (x j₀) < b k := by
    intro x hrow_i
    have hle_bi : wpm w p (A i j₀) (x j₀) ≤ b i :=
      hrow_i ▸ le_rowWpmComp w p (A i) x j₀
    have hle_sol_i : x j₀ ≤ solveCoord w p (A i j₀) (b i) :=
      (wpm_le_iff_le_solveCoord hw0 hw1 hp hbr_i.1 hbr_i.2 (x j₀)).mp hle_bi
    exact (wpm_lt_iff_lt_solveCoord hw0 hw1 hp hbr_k.1 hbr_k.2 (x j₀)).mpr
      (lt_of_le_of_lt hle_sol_i hsol_lt)
  refine isEquivOp_resetEntry_of_mem_lt hw0 hw1 hp ?_ ?_
  · intro x hx
    rw [mem_feasibleSet_iff, funext_iff] at hx
    have hrow_i := hx i
    rw [matWpmComp_apply] at hrow_i
    exact hrow_lt x hrow_i
  · intro x hx'
    rw [mem_feasibleSet_iff, funext_iff] at hx'
    have hrow_i := hx' i
    rw [matWpmComp_apply, resetEntry_row_ne A hik j₀] at hrow_i
    exact hrow_lt x hrow_i

end SimplificationRules

section Optimization

/-- Linear objective function $c^T x = \sum_{j \in J} c_j x_j$ on $[0, 1]^n$. -/
def linearObj {n : ℕ} (c : Fin n → ℝ) (x : Fin n → unitInterval) : ℝ :=
  ∑ j : Fin n, c j * (x j : ℝ)

/-- Unapplied definitional equation for `linearObj`. -/
lemma linearObj_def {n : ℕ} :
    linearObj (n := n) = fun c x ↦ ∑ j : Fin n, c j * (x j : ℝ) := by
  unfold linearObj; rfl

/-- Evaluation of `linearObj`. -/
@[simp, grind =]
lemma linearObj_apply {n : ℕ} (c : Fin n → ℝ) (x : Fin n → unitInterval) :
    linearObj c x = ∑ j : Fin n, c j * (x j : ℝ) := by
  unfold linearObj; rfl

/-- Negative-part objective $Z_1(x) = \sum_{j \in J} c_j^- x_j$ where $c_j^- = \min(c_j, 0)$. -/
def negCostObj {n : ℕ} (c : Fin n → ℝ) (x : Fin n → unitInterval) : ℝ :=
  ∑ j : Fin n, min (c j) 0 * (x j : ℝ)

/-- Unapplied definitional equation for `negCostObj`. -/
lemma negCostObj_def {n : ℕ} :
    negCostObj (n := n) = fun c x ↦ ∑ j : Fin n, min (c j) 0 * (x j : ℝ) := by
  unfold negCostObj; rfl

/-- Evaluation of `negCostObj`. -/
@[simp, grind =]
lemma negCostObj_apply {n : ℕ} (c : Fin n → ℝ) (x : Fin n → unitInterval) :
    negCostObj c x = ∑ j : Fin n, min (c j) 0 * (x j : ℝ) := by
  unfold negCostObj; rfl

/-- Positive-part objective $Z_2(x) = \sum_{j \in J} c_j^+ x_j$ where $c_j^+ = \max(c_j, 0)$. -/
def posCostObj {n : ℕ} (c : Fin n → ℝ) (x : Fin n → unitInterval) : ℝ :=
  ∑ j : Fin n, max (c j) 0 * (x j : ℝ)

/-- Unapplied definitional equation for `posCostObj`. -/
lemma posCostObj_def {n : ℕ} :
    posCostObj (n := n) = fun c x ↦ ∑ j : Fin n, max (c j) 0 * (x j : ℝ) := by
  unfold posCostObj; rfl

/-- Evaluation of `posCostObj`. -/
@[simp, grind =]
lemma posCostObj_apply {n : ℕ} (c : Fin n → ℝ) (x : Fin n → unitInterval) :
    posCostObj c x = ∑ j : Fin n, max (c j) 0 * (x j : ℝ) := by
  unfold posCostObj; rfl

/-- Decomposition $c^T x = Z_1(x) + Z_2(x)$. -/
lemma linearObj_eq_negCostObj_add_posCostObj {n : ℕ} (c : Fin n → ℝ)
    (x : Fin n → unitInterval) :
    linearObj c x = negCostObj c x + posCostObj c x := by
  simp only [linearObj_apply, negCostObj_apply, posCostObj_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc c j * (x j : ℝ) = (min (c j) 0 + max (c j) 0) * (x j : ℝ) := by
        rw [min_add_max, add_zero]
    _ = min (c j) 0 * (x j : ℝ) + max (c j) 0 * (x j : ℝ) := add_mul _ _ _

/-- **Subproblem $Z_1$ optimality (`main.tex:240`)**: when $S(A, b) \ne \emptyset$, $\overline{X}$
belongs to $S(A, b)$ and minimizes $Z_1(x) = \sum_{j \in J} c_j^- x_j$ over $S(A, b)$. -/
theorem matMaxSol_isMin_negCostObj {m n : ℕ} [NeZero n] {w p : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    {A : Matrix (Fin m) (Fin n) unitInterval} {b : Fin m → unitInterval}
    (c : Fin n → ℝ) (hne : (feasibleSet w p A b).Nonempty) :
    matMaxSol w p A b ∈ feasibleSet w p A b ∧
      IsMinOn (negCostObj c) (feasibleSet w p A b) (matMaxSol w p A b) := by
  refine ⟨(corollary2_feasibleSet_nonempty_iff hw0 hw1 hp A b).mp hne, ?_⟩
  have hrows : ∀ i : Fin m, (rowFeasibleSet w p (A i) (b i)).Nonempty := by
    intro i
    rcases hne with ⟨y, hy⟩
    rw [feasibleSet_eq_iInter, Set.mem_iInter] at hy
    exact ⟨y, hy i⟩
  intro x hx
  have hle_max : x ≤ matMaxSol w p A b := by
    rw [le_matMaxSol_iff]
    intro i
    rw [feasibleSet_eq_iInter, Set.mem_iInter] at hx
    exact (theorem2_isGreatest_rowMaxSol hw0 hw1 hp (hrows i)).2 (hx i)
  simp only [negCostObj_apply]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact mul_le_mul_of_nonpos_left (Subtype.coe_le_coe.mpr (hle_max j)) (min_le_right (c j) 0)

/-- **Subproblem $Z_2$ optimality (`main.tex:240`)**: when $S(A, b) \ne \emptyset$, there exists
an active index selection $e^* \in E$ such that $\underline{X}(e^*) \in S(A, b)$ and
$\underline{X}(e^*)$ minimizes $Z_2(x) = \sum_{j \in J} c_j^+ x_j$ over $S(A, b)$. -/
theorem exists_choiceMinSol_isMin_posCostObj {m n : ℕ} [NeZero n] {w p : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    {A : Matrix (Fin m) (Fin n) unitInterval} {b : Fin m → unitInterval}
    (c : Fin n → ℝ) (hne : (feasibleSet w p A b).Nonempty) :
    ∃ eStar ∈ activeChoiceSet w p A b,
      choiceMinSol w p A b eStar ∈ feasibleSet w p A b ∧
      IsMinOn (posCostObj c) (feasibleSet w p A b) (choiceMinSol w p A b eStar) := by
  classical
  have hrows : ∀ i : Fin m, (rowFeasibleSet w p (A i) (b i)).Nonempty := by
    intro i
    rcases hne with ⟨y, hy⟩
    rw [feasibleSet_eq_iInter, Set.mem_iInter] at hy
    exact ⟨y, hy i⟩
  have hmax_mem : matMaxSol w p A b ∈ feasibleSet w p A b :=
    (corollary2_feasibleSet_nonempty_iff hw0 hw1 hp A b).mp hne
  let validChoices : Finset (Fin m → Fin n) :=
    (activeChoiceFinset w p A b).filter fun e ↦ choiceMinSol w p A b e ≤ matMaxSol w p A b
  have hvalid_ne : validChoices.Nonempty := by
    have hmax_u := hmax_mem
    rw [theorem5_feasibleSet_eq_iUnion hw0 hw1 hp hrows, Set.mem_iUnion] at hmax_u
    rcases hmax_u with ⟨e₀, he₀⟩
    rw [Set.mem_iUnion, Set.mem_Icc] at he₀
    rcases he₀ with ⟨he₀_act, hmin_le, _⟩
    refine ⟨e₀, Finset.mem_filter.mpr ⟨?_, hmin_le⟩⟩
    exact (mem_activeChoiceFinset_iff w p A b e₀).mpr
      ((mem_activeChoiceSet_iff w p A b e₀).mp he₀_act)
  rcases Finset.exists_min_image validChoices
    (fun e ↦ posCostObj c (choiceMinSol w p A b e)) hvalid_ne with ⟨eStar, heStar_mem, heStar_min⟩
  rcases Finset.mem_filter.mp heStar_mem with ⟨heStar_fin, heStar_le⟩
  have heStar_act : eStar ∈ activeChoiceSet w p A b :=
    (mem_activeChoiceSet_iff w p A b eStar).mpr
      ((mem_activeChoiceFinset_iff w p A b eStar).mp heStar_fin)
  have hchoice_mem : choiceMinSol w p A b eStar ∈ feasibleSet w p A b := by
    rw [theorem5_feasibleSet_eq_iUnion hw0 hw1 hp hrows, Set.mem_iUnion]
    exact ⟨eStar, Set.mem_iUnion.mpr ⟨heStar_act, Set.mem_Icc.mpr ⟨le_rfl, heStar_le⟩⟩⟩
  refine ⟨eStar, heStar_act, hchoice_mem, ?_⟩
  intro x hx
  have hxu := hx
  rw [theorem5_feasibleSet_eq_iUnion hw0 hw1 hp hrows, Set.mem_iUnion] at hxu
  rcases hxu with ⟨e, he⟩
  rw [Set.mem_iUnion, Set.mem_Icc] at he
  rcases he with ⟨he_act, hmin_le_x, hx_le_max⟩
  have he_valid : e ∈ validChoices :=
    Finset.mem_filter.mpr ⟨(mem_activeChoiceFinset_iff w p A b e).mpr
      ((mem_activeChoiceSet_iff w p A b e).mp he_act), hmin_le_x.trans hx_le_max⟩
  have hle_e : posCostObj c (choiceMinSol w p A b eStar) ≤
      posCostObj c (choiceMinSol w p A b e) := heStar_min e he_valid
  have hle_x : posCostObj c (choiceMinSol w p A b e) ≤ posCostObj c x := by
    simp only [posCostObj_apply]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.mpr (hmin_le_x j)) (le_max_right (c j) 0)
  exact hle_e.trans hle_x

/-- **Theorem 6 (`main.tex:244`)**: combined candidate solution $x^*$ taking $\overline{X}_j$ when
$c_j < 0$ and $\underline{X}(e^*)_j$ when $c_j \ge 0$. -/
noncomputable def optSol {m n : ℕ} (w p : ℝ) (A : Matrix (Fin m) (Fin n) unitInterval)
    (b : Fin m → unitInterval) (c : Fin n → ℝ) (eStar : Fin m → Fin n) :
    Fin n → unitInterval := by
  classical
  exact fun j ↦ if c j < 0 then matMaxSol w p A b j else choiceMinSol w p A b eStar j

/-- Unapplied definitional equation for `optSol`. -/
lemma optSol_def {m n : ℕ} (w p : ℝ) :
    optSol (m := m) (n := n) w p = fun A b c eStar ↦ by
      classical
      exact fun j ↦ if c j < 0 then matMaxSol w p A b j else choiceMinSol w p A b eStar j := by
  unfold optSol; rfl

/-- Coordinate evaluation of `optSol` when `c j < 0`. -/
@[simp, grind =]
lemma optSol_apply_of_neg {m n : ℕ} (w p : ℝ) (A : Matrix (Fin m) (Fin n) unitInterval)
    (b : Fin m → unitInterval) (c : Fin n → ℝ) (eStar : Fin m → Fin n)
    {j : Fin n} (hc : c j < 0) :
    optSol w p A b c eStar j = matMaxSol w p A b j := by
  classical
  simp [optSol, hc]

/-- Coordinate evaluation of `optSol` when `0 ≤ c j`. -/
@[simp, grind =]
lemma optSol_apply_of_nonneg {m n : ℕ} (w p : ℝ) (A : Matrix (Fin m) (Fin n) unitInterval)
    (b : Fin m → unitInterval) (c : Fin n → ℝ) (eStar : Fin m → Fin n)
    {j : Fin n} (hc : 0 ≤ c j) :
    optSol w p A b c eStar j = choiceMinSol w p A b eStar j := by
  classical
  simp [optSol, not_lt.mpr hc]

/-- Objective decomposition $c^T x^* = Z_1(\overline{X}) + Z_2(\underline{X}(e^*))$. -/
lemma linearObj_optSol_eq {m n : ℕ} (w p : ℝ) (A : Matrix (Fin m) (Fin n) unitInterval)
    (b : Fin m → unitInterval) (c : Fin n → ℝ) (eStar : Fin m → Fin n) :
    linearObj c (optSol w p A b c eStar) =
      negCostObj c (matMaxSol w p A b) + posCostObj c (choiceMinSol w p A b eStar) := by
  simp only [linearObj_apply, negCostObj_apply, posCostObj_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hc : c j < 0
  · rw [optSol_apply_of_neg w p A b c eStar hc, min_eq_left hc.le, max_eq_right hc.le]
    ring
  · have hc0 : 0 ≤ c j := le_of_not_gt hc
    rw [optSol_apply_of_nonneg w p A b c eStar hc0, min_eq_right hc0, max_eq_left hc0]
    ring

/-- **Theorem 6 (`main.tex:244`)**: if $\overline{X}$ and $\underline{X}(e^*)$ minimize $Z_1$
and $Z_2$ over $S(A, b)$ respectively, then $c^T x^* \le c^T x$ for every $x \in S(A, b)$. -/
theorem theorem6_optSol_lower_bound {m n : ℕ} {w p : ℝ}
    {A : Matrix (Fin m) (Fin n) unitInterval} {b : Fin m → unitInterval}
    {c : Fin n → ℝ} {eStar : Fin m → Fin n}
    (hZ1 : IsMinOn (negCostObj c) (feasibleSet w p A b) (matMaxSol w p A b))
    (hZ2 : IsMinOn (posCostObj c) (feasibleSet w p A b) (choiceMinSol w p A b eStar)) :
    ∀ x ∈ feasibleSet w p A b, linearObj c (optSol w p A b c eStar) ≤ linearObj c x := by
  intro x hx
  rw [linearObj_optSol_eq, linearObj_eq_negCostObj_add_posCostObj]
  exact add_le_add (hZ1 hx) (hZ2 hx)

/-- **Corollary 4 (`main.tex:252`)**: when $S(A, b) \ne \emptyset$ and $e^* \in E$ yields a
feasible $Z_2$-minimizer $\underline{X}(e^*) \in S(A, b)$, the combined vector $x^*$ is feasible
and globally optimal for Problem (1). -/
theorem corollary4_optSol_optimal {m n : ℕ} [NeZero n] {w p : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    {A : Matrix (Fin m) (Fin n) unitInterval} {b : Fin m → unitInterval}
    {c : Fin n → ℝ} {eStar : Fin m → Fin n}
    (hne : (feasibleSet w p A b).Nonempty)
    (heStar : eStar ∈ activeChoiceSet w p A b)
    (hmin_mem : choiceMinSol w p A b eStar ∈ feasibleSet w p A b)
    (hZ2 : IsMinOn (posCostObj c) (feasibleSet w p A b) (choiceMinSol w p A b eStar)) :
    optSol w p A b c eStar ∈ feasibleSet w p A b ∧
      IsMinOn (linearObj c) (feasibleSet w p A b) (optSol w p A b c eStar) := by
  have hrows : ∀ i : Fin m, (rowFeasibleSet w p (A i) (b i)).Nonempty := by
    intro i
    rcases hne with ⟨y, hy⟩
    rw [feasibleSet_eq_iInter, Set.mem_iInter] at hy
    exact ⟨y, hy i⟩
  have hchoice_le_max : choiceMinSol w p A b eStar ≤ matMaxSol w p A b := by
    rw [le_matMaxSol_iff]
    intro i
    rw [feasibleSet_eq_iInter, Set.mem_iInter] at hmin_mem
    exact (theorem2_isGreatest_rowMaxSol hw0 hw1 hp (hrows i)).2 (hmin_mem i)
  have hmem : optSol w p A b c eStar ∈ feasibleSet w p A b := by
    rw [theorem5_feasibleSet_eq_iUnion hw0 hw1 hp hrows, Set.mem_iUnion]
    refine ⟨eStar, Set.mem_iUnion.mpr ⟨heStar, Set.mem_Icc.mpr ⟨?_, ?_⟩⟩⟩
    · intro j
      by_cases hc : c j < 0
      · rw [optSol_apply_of_neg w p A b c eStar hc]
        exact hchoice_le_max j
      · rw [optSol_apply_of_nonneg w p A b c eStar (le_of_not_gt hc)]
    · intro j
      by_cases hc : c j < 0
      · rw [optSol_apply_of_neg w p A b c eStar hc]
      · rw [optSol_apply_of_nonneg w p A b c eStar (le_of_not_gt hc)]
        exact hchoice_le_max j
  have hZ1 := (matMaxSol_isMin_negCostObj hw0 hw1 hp c hne).2
  exact ⟨hmem, theorem6_optSol_lower_bound hZ1 hZ2⟩

/-- Existence of an active index selection $e^* \in E$ for which the combined vector $x^*$ is
a global optimal solution of Problem (1) whenever $S(A, b) \ne \emptyset$. -/
theorem exists_optSol_optimal {m n : ℕ} [NeZero n] {w p : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    {A : Matrix (Fin m) (Fin n) unitInterval} {b : Fin m → unitInterval}
    (c : Fin n → ℝ) (hne : (feasibleSet w p A b).Nonempty) :
    ∃ eStar ∈ activeChoiceSet w p A b,
      optSol w p A b c eStar ∈ feasibleSet w p A b ∧
      IsMinOn (linearObj c) (feasibleSet w p A b) (optSol w p A b c eStar) := by
  rcases exists_choiceMinSol_isMin_posCostObj hw0 hw1 hp c hne with ⟨eStar, heStar, hmem, hZ2⟩
  exact ⟨eStar, heStar, corollary4_optSol_optimal hw0 hw1 hp hne heStar hmem hZ2⟩

end Optimization

end Papers.arxiv_2207_06378
