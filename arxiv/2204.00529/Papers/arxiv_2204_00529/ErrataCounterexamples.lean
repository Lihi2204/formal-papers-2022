module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tu Anh-Nguyen, César A. Uribe, "On
   Distributed Exact Sparse Linear Regression over Networks", arXiv:2204.00529 (v1),
   https://arxiv.org/abs/2204.00529. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Papers.arxiv_2204_00529.ProblemFormulation

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Counterexamples to Discrepant Claims in Sections 1 and 2

Constructs explicit, self-contained counterexamples on genuine canonical carriers satisfying all
standing assumptions of Tu Anh-Nguyen and César A. Uribe, *On Distributed Exact Sparse Linear
Regression over Networks* (`arXiv:2204.00529v1`), refuting three overclaimed statements in the
preprint:

1. **Strict Lagrangian duality gap** (`lemma1_and_thm1_duality_gap_counterexample`): a 2-agent
   connected network on $K_2$ ($N = 2, p = 2, k = 1, \gamma = \frac{1}{2}, M = 100$) satisfying
   $M \ge \sqrt{\frac{\gamma}{2}\sum_{i=1}^N \|Y^i\|_2^2}$ where $z_{\mathrm{QIP}} = 90$ while
   $\phi(y) \le \frac{1079}{12} < 90$ for every dual multiplier $y \in \mathbb{R}^{2 \times 2}$.
2. **Non-differentiability of the dual function** (`prop1_non_differentiable_kink_counterexample`):
   a 2-agent connected network on $K_2$ ($N = 2, p = 2, k = 1, \gamma = 1, M = 100$) where at
   $y = 0$, two distinct inner minimizers with different sparsity patterns yield distinct
   Laplacian images $L v^1$, creating a kink at which $\phi$ is not Fréchet differentiable.
3. **Missing $\gamma$ factor in the local outer-approximation gradient**
   (`prop3_gamma_factor_counterexample`): a 1-feature instance ($p = 1, \gamma = 2, \bar{X} = 1,
   \bar{Y} = [1], d = 0$) where $c(s) = \frac{1}{2(1 + 2s)}$ has derivative $-1$ at $s = 0$,
   whereas $-\frac{1}{2}\alpha(0)^T K_1 \alpha(0) = -\frac{1}{2} \ne -1$.

## Main declarations

* `Papers.arxiv_2204_00529.dualityGapGraph`, `Papers.arxiv_2204_00529.dualityGapX`,
  `Papers.arxiv_2204_00529.dualityGapY`: 2-agent connected regression instance exhibiting a
  strict Lagrangian duality gap.
* `Papers.arxiv_2204_00529.lemma1_and_thm1_duality_gap_counterexample`: proof that all standing
  assumptions hold, $z_{\mathrm{QIP}} = 90$, and $\phi(y) \le \frac{1079}{12} < z_{\mathrm{QIP}}$
  for all $y$.
* `Papers.arxiv_2204_00529.kinkGraph`, `Papers.arxiv_2204_00529.kinkX`,
  `Papers.arxiv_2204_00529.kinkY`: symmetric 2-agent connected instance with non-unique inner
  minimizer at $y = 0$.
* `Papers.arxiv_2204_00529.prop1_non_differentiable_kink_counterexample`: proof that $\phi$ is not
  differentiable at $y = 0$.
* `Papers.arxiv_2204_00529.localOuterObj`, `Papers.arxiv_2204_00529.localOuterAlpha`,
  `Papers.arxiv_2204_00529.localOuterClaimedGrad`: local outer-approximation objective, adjoint
  vector, and claimed gradient formula.
* `Papers.arxiv_2204_00529.prop3_gamma_factor_counterexample`: disproof of the unscaled gradient
  formula for $\gamma = 2$.

## Source correspondence

* `root.tex`, Lemma `\ref{lemma: zero gap}` (lines 193–204) and
  Theorem `\ref{thm: main}` (lines 299–315): `lemma1_and_thm1_duality_gap_counterexample`.
* `root.tex`, Proposition `\ref{prop_grad}` (lines 245–260):
  `prop1_non_differentiable_kink_counterexample`.
* `root.tex`, Proposition `\ref{prop: derivative of cs}`
  (lines 464–471): `prop3_gamma_factor_counterexample`.

## Formalization Notes

Documents and disproves the three statement discrepancies above (`arXiv:2204.00529v1`). See
`README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix SimpleGraph Topology

namespace Papers.arxiv_2204_00529

/-! ### Shared Helpers for Two-Agent Complete Network Instances -/

section TwoAgentHelpers

private lemma complete_fin2_connected : (⊤ : SimpleGraph (Fin 2)).Connected := by
  refine ⟨fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    exact SimpleGraph.Reachable.refl i
  · exact SimpleGraph.Adj.reachable hij

private lemma complete_fin2_lapMatrix_entries :
    ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ) 0 0 = 1 ∧
      ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ) 0 1 = -1 ∧
      ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ) 1 0 = -1 ∧
      ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ) 1 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]

private lemma complete_fin2_lapMatrix_mulVec (v : Fin 2 → ℝ) :
    ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ *ᵥ v) 0 = v 0 - v 1 ∧
      ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ *ᵥ v) 1 = -(v 0 - v 1) := by
  obtain ⟨h00, h01, h10, h11⟩ := complete_fin2_lapMatrix_entries
  constructor
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01]
    ring
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10, h11]
    ring

private lemma eq_zero_or_eq_zero_of_l0Norm_le_one {u : Fin 2 → ℝ} (hu : l0Norm u ≤ 1) :
    u 0 = 0 ∨ u 1 = 0 := by
  by_contra h
  push Not at h
  have hsub : ({0, 1} : Finset (Fin 2)) ⊆ Finset.univ.filter fun j : Fin 2 ↦ u j ≠ 0 := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hj with rfl | rfl
    · exact h.1
    · exact h.2
  have hcard : ({0, 1} : Finset (Fin 2)).card ≤ l0Norm u := Finset.card_le_card hsub
  have hpair : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  omega

private lemma fin2_zero_mem_sparsity : (![0, 0] : Fin 2 → ℝ) ∈ sparsityPatternSet 2 1 := by
  rw [mem_sparsityPatternSet_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · fin_cases j <;> simp
  · simp [Fin.sum_univ_two]

private lemma fin2_e0_mem_sparsity : (![1, 0] : Fin 2 → ℝ) ∈ sparsityPatternSet 2 1 := by
  rw [mem_sparsityPatternSet_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · fin_cases j <;> simp
  · simp [Fin.sum_univ_two]

private lemma fin2_e1_mem_sparsity : (![0, 1] : Fin 2 → ℝ) ∈ sparsityPatternSet 2 1 := by
  rw [mem_sparsityPatternSet_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · fin_cases j <;> simp
  · simp [Fin.sum_univ_two]

end TwoAgentHelpers

/-! ### Counterexample 1: Strict Lagrangian Duality Gap -/

section DualityGapCounterexample

/-- Complete graph on 2 agents for the strict duality gap counterexample. -/
def dualityGapGraph : SimpleGraph (Fin 2) := ⊤

lemma dualityGapGraph_def : dualityGapGraph = (⊤ : SimpleGraph (Fin 2)) :=
  rfl

/-- Decidable adjacency instance for `dualityGapGraph`. -/
instance instDecidableRelDualityGapGraphAdj : DecidableRel dualityGapGraph.Adj :=
  inferInstanceAs (DecidableRel (⊤ : SimpleGraph (Fin 2)).Adj)

/-- Local design matrices $X^0 = \mathrm{diag}(1, 0)$ and $X^1 = \mathrm{diag}(0, 1)$. -/
def dualityGapX : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.of fun r c : Fin 2 ↦ if r = 0 ∧ c = 0 then 1 else 0
  | 1 => Matrix.of fun r c : Fin 2 ↦ if r = 1 ∧ c = 1 then 1 else 0

/-- Local observation vectors $Y^0 = (10, 0)^T$ and $Y^1 = (0, 10)^T$. -/
def dualityGapY : Fin 2 → Fin 2 → ℝ
  | 0 => ![10, 0]
  | 1 => ![0, 10]

/-- Optimal consensus primal regressor $\hat{w}^0 = \hat{w}^1 = (2, 0)^T$. -/
def dualityGapPrimalW : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![2, 0]

/-- Optimal consensus primal sparsity pattern $\hat{s}^0 = \hat{s}^1 = (1, 0)^T$. -/
def dualityGapPrimalS : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![1, 0]

/-- The 2-agent network `dualityGapGraph` is connected. -/
theorem dualityGapGraph_connected : dualityGapGraph.Connected :=
  complete_fin2_connected

/-- The big-M parameter $M = 100$ satisfies the paper's bound
$M \ge \sqrt{\frac{\gamma}{2}\sum_{i=1}^N \|Y^i\|_2^2}$ for $\gamma = \frac{1}{2}$. -/
theorem dualityGap_bigM_bound :
    Real.sqrt (((1 / 2 : ℝ) / 2) *
      ∑ i : Fin 2, ∑ r : Fin 2, dualityGapY i r ^ 2) ≤ 100 := by
  have hsum : ∑ i : Fin 2, ∑ r : Fin 2, dualityGapY i r ^ 2 = 200 := by
    simp [Fin.sum_univ_two, dualityGapY]
    norm_num
  rw [hsum, Real.sqrt_le_iff]
  norm_num

/-- `(dualityGapPrimalW, dualityGapPrimalS)` is feasible for the distributed big-M QIP with
$M = 100$ and $k = 1$. -/
theorem dualityGapPrimal_isQipFeasible :
    IsQipFeasible dualityGapGraph 100 1 dualityGapPrimalW dualityGapPrimalS := by
  rw [isQipFeasible_iff]
  refine ⟨(lapMatrix_mulVec_featureVec_eq_zero_iff dualityGapGraph_connected _).2
    fun _ _ ↦ rfl, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [dualityGapPrimalW, dualityGapPrimalS] <;> norm_num
  · intro _
    exact fin2_e0_mem_sparsity

/-- The primal objective at `dualityGapPrimalW` equals $90$. -/
theorem qipObj_dualityGapPrimalW :
    qipObj dualityGapX dualityGapY (1 / 2) dualityGapPrimalW = 90 := by
  rw [qipObj_def]
  simp [Fin.sum_univ_two, dualityGapX, dualityGapY, dualityGapPrimalW, Matrix.mulVec, dotProduct]
  norm_num

/-- The optimal primal value $z_{\mathrm{QIP}}$ of the 2-agent instance equals $90$. -/
theorem dualityGap_qipOptVal :
    qipOptVal dualityGapGraph dualityGapX dualityGapY (1 / 2) 100 1 = 90 := by
  apply le_antisymm
  · calc
      qipOptVal dualityGapGraph dualityGapX dualityGapY (1 / 2) 100 1 ≤
          qipObj dualityGapX dualityGapY (1 / 2) dualityGapPrimalW :=
        qipOptVal_le_of_feasible (by norm_num) dualityGapPrimal_isQipFeasible
      _ = 90 := qipObj_dualityGapPrimalW
  · refine le_qipOptVal_of_forall (by norm_num) fun w s hfeas ↦ ?_
    have hcons : w 1 = w 0 :=
      (lapMatrix_mulVec_featureVec_eq_zero_iff dualityGapGraph_connected w).1 hfeas.1 1 0
    have hw_eq : w = fun _ ↦ w 0 := by
      ext i j
      fin_cases i
      · rfl
      · exact congrFun hcons j
    have hsp : l0Norm (w 0) ≤ 1 := l0Norm_le_of_mem_bigMBox hfeas.2.2 hfeas.2.1 0
    rw [hw_eq, qipObj_const, centralizedObj_def]
    have hobj : (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ r : Fin 2,
        (dualityGapY i r - (dualityGapX i *ᵥ w 0) r) ^ 2 +
        (1 / (1 / 2 : ℝ)) * ∑ j : Fin 2, w 0 j ^ 2 =
        (5 / 2 : ℝ) * (w 0 0 - 2) ^ 2 + (5 / 2 : ℝ) * (w 0 1 - 2) ^ 2 + 80 := by
      simp [Fin.sum_univ_two, dualityGapX, dualityGapY, Matrix.mulVec, dotProduct]
      ring
    rw [hobj]
    rcases eq_zero_or_eq_zero_of_l0Norm_le_one hsp with h0 | h1
    · rw [h0]
      nlinarith [sq_nonneg (w 0 1 - 2)]
    · rw [h1]
      nlinarith [sq_nonneg (w 0 0 - 2)]

private lemma dualityGap_lapMatrix_apply (v : Fin 2 → ℝ) :
    (dualityGapGraph.lapMatrix ℝ *ᵥ v) 0 = v 0 - v 1 ∧
      (dualityGapGraph.lapMatrix ℝ *ᵥ v) 1 = -(v 0 - v 1) := by
  obtain ⟨h00, h01, h10, h11⟩ := complete_fin2_lapMatrix_entries
  constructor
  · change ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ *ᵥ v) 0 = v 0 - v 1
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01]
    ring
  · change ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ *ᵥ v) 1 = -(v 0 - v 1)
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10, h11]
    ring

private lemma dualityGap_lagrangian_eval (w y : Fin 2 → Fin 2 → ℝ) :
    lagrangian dualityGapGraph dualityGapX dualityGapY (1 / 2) w y =
      ((1 / 2 : ℝ) * (10 - w 0 0) ^ 2 + w 0 0 ^ 2 +
          (dualityGapGraph.lapMatrix ℝ *ᵥ y 0) 0 * w 0 0) +
        (w 0 1 ^ 2 + (dualityGapGraph.lapMatrix ℝ *ᵥ y 1) 0 * w 0 1) +
        (w 1 0 ^ 2 - (dualityGapGraph.lapMatrix ℝ *ᵥ y 0) 0 * w 1 0) +
        ((1 / 2 : ℝ) * (10 - w 1 1) ^ 2 + w 1 1 ^ 2 -
          (dualityGapGraph.lapMatrix ℝ *ᵥ y 1) 0 * w 1 1) := by
  have hLy0 := dualityGap_lapMatrix_apply (y 0)
  have hLy1 := dualityGap_lapMatrix_apply (y 1)
  have hLw0 := dualityGap_lapMatrix_apply (featureVec w 0)
  have hLw1 := dualityGap_lapMatrix_apply (featureVec w 1)
  rw [lagrangian_def, qipObj_def]
  simp only [Fin.sum_univ_two, dotProduct, hLy0.1, hLy1.1, hLw0.1, hLw0.2, hLw1.1, hLw1.2,
    featureVec_apply]
  simp only [dualityGapX, dualityGapY, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Fin.isValue, zero_ne_one, and_self, ↓reduceIte, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, one_ne_zero, and_false, false_and]
  ring

private lemma dualityGap_subproblem_mem (w₀ w₁ s₀ s₁ : Fin 2 → ℝ)
    (hs₀ : s₀ ∈ sparsityPatternSet 2 1) (hs₁ : s₁ ∈ sparsityPatternSet 2 1)
    (hw₀ : ∀ j : Fin 2, -100 * s₀ j ≤ w₀ j ∧ w₀ j ≤ 100 * s₀ j)
    (hw₁ : ∀ j : Fin 2, -100 * s₁ j ≤ w₁ j ∧ w₁ j ≤ 100 * s₁ j) :
    ((fun i : Fin 2 ↦ if i = 0 then w₀ else w₁),
      (fun i : Fin 2 ↦ if i = 0 then s₀ else s₁)) ∈ dualSubproblemSet 100 1 := by
  rw [mem_dualSubproblemSet_iff]
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i
    · exact hs₀
    · exact hs₁
  · fin_cases i
    · exact hw₀ j
    · exact hw₁ j

private lemma dualityGap_inBox_quadratic_bound (a d : ℝ) :
    let u₁ := (a - 10) ^ 2 / 6
    let v₁ := d ^ 2 / 4
    let u₂ := a ^ 2 / 4
    let v₂ := (d + 10) ^ 2 / 6
    (121 / 12 : ℝ) ≤ u₁ + u₂ ∨ (121 / 12 : ℝ) ≤ v₁ + v₂ ∨ (121 / 12 : ℝ) ≤ u₁ + v₂ := by
  dsimp only
  by_cases ha : 9 / 2 ≤ a
  · left
    nlinarith [sq_nonneg (a - 9 / 2)]
  · by_cases hd : d ≤ -9 / 2
    · right; left
      nlinarith [sq_nonneg (d + 9 / 2)]
    · right; right
      nlinarith [sq_nonneg (a - 9 / 2), sq_nonneg (d + 9 / 2)]

private lemma dualityGap_dualFunc_le_pair (y : Fin 2 → Fin 2 → ℝ) (w₀ w₁ s₀ s₁ : Fin 2 → ℝ)
    (hs₀ : s₀ ∈ sparsityPatternSet 2 1) (hs₁ : s₁ ∈ sparsityPatternSet 2 1)
    (hw₀ : ∀ j : Fin 2, -100 * s₀ j ≤ w₀ j ∧ w₀ j ≤ 100 * s₀ j)
    (hw₁ : ∀ j : Fin 2, -100 * s₁ j ≤ w₁ j ∧ w₁ j ≤ 100 * s₁ j) :
    dualFunc dualityGapGraph dualityGapX dualityGapY (1 / 2) 100 1 y ≤
      ((1 / 2 : ℝ) * (10 - w₀ 0) ^ 2 + w₀ 0 ^ 2 +
          (dualityGapGraph.lapMatrix ℝ *ᵥ y 0) 0 * w₀ 0) +
        (w₀ 1 ^ 2 + (dualityGapGraph.lapMatrix ℝ *ᵥ y 1) 0 * w₀ 1) +
        (w₁ 0 ^ 2 - (dualityGapGraph.lapMatrix ℝ *ᵥ y 0) 0 * w₁ 0) +
        ((1 / 2 : ℝ) * (10 - w₁ 1) ^ 2 + w₁ 1 ^ 2 -
          (dualityGapGraph.lapMatrix ℝ *ᵥ y 1) 0 * w₁ 1) := by
  have hmem := dualityGap_subproblem_mem w₀ w₁ s₀ s₁ hs₀ hs₁ hw₀ hw₁
  have hle := dualFunc_le_lagrangian dualityGapGraph dualityGapX dualityGapY (1 / 2) 100 1 hmem y
  have heval := dualityGap_lagrangian_eval (fun i : Fin 2 ↦ if i = 0 then w₀ else w₁) y
  simp only [↓reduceIte, one_ne_zero] at heval
  linarith

/-- For every dual multiplier $y \in \mathbb{R}^{2 \times 2}$, the dual function satisfies
$\phi(y) \le \frac{1079}{12} < 90 = z_{\mathrm{QIP}}$. -/
theorem dualityGap_dualFunc_le (y : Fin 2 → Fin 2 → ℝ) :
    dualFunc dualityGapGraph dualityGapX dualityGapY (1 / 2) 100 1 y ≤ 1079 / 12 := by
  set a : ℝ := (dualityGapGraph.lapMatrix ℝ *ᵥ y 0) 0
  set d : ℝ := (dualityGapGraph.lapMatrix ℝ *ᵥ y 1) 0
  have hzero : ∀ j : Fin 2,
      -100 * (![0, 0] : Fin 2 → ℝ) j ≤ (![0, 0] : Fin 2 → ℝ) j ∧
      (![0, 0] : Fin 2 → ℝ) j ≤ 100 * (![0, 0] : Fin 2 → ℝ) j := by
    intro j; fin_cases j <;> simp
  by_cases hout : a < -200 ∨ 200 < a ∨ d < -200 ∨ 200 < d
  · rcases hout with ha1 | ha2 | hd1 | hd2
    · have hle := dualityGap_dualFunc_le_pair y ![100, 0] ![0, 0] ![1, 0] ![0, 0]
        fin2_e0_mem_sparsity fin2_zero_mem_sparsity
        (fun j ↦ by fin_cases j <;> simp) hzero
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle
      linarith
    · have hle := dualityGap_dualFunc_le_pair y ![-100, 0] ![0, 0] ![1, 0] ![0, 0]
        fin2_e0_mem_sparsity fin2_zero_mem_sparsity
        (fun j ↦ by fin_cases j <;> simp) hzero
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle
      linarith
    · have hle := dualityGap_dualFunc_le_pair y ![0, 100] ![0, 0] ![0, 1] ![0, 0]
        fin2_e1_mem_sparsity fin2_zero_mem_sparsity
        (fun j ↦ by fin_cases j <;> simp) hzero
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle
      linarith
    · have hle := dualityGap_dualFunc_le_pair y ![0, -100] ![0, 0] ![0, 1] ![0, 0]
        fin2_e1_mem_sparsity fin2_zero_mem_sparsity
        (fun j ↦ by fin_cases j <;> simp) hzero
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle
      linarith
  · push Not at hout
    obtain ⟨ha_lo, ha_hi, hd_lo, hd_hi⟩ := hout
    have hbox00 : ∀ j : Fin 2, -100 * (![1, 0] : Fin 2 → ℝ) j ≤ (![(10 - a) / 3, 0] : Fin 2 → ℝ) j ∧
        (![(10 - a) / 3, 0] : Fin 2 → ℝ) j ≤ 100 * (![1, 0] : Fin 2 → ℝ) j := by
      intro j; fin_cases j <;> simp; constructor <;> linarith
    have hbox01 : ∀ j : Fin 2, -100 * (![0, 1] : Fin 2 → ℝ) j ≤ (![0, -d / 2] : Fin 2 → ℝ) j ∧
        (![0, -d / 2] : Fin 2 → ℝ) j ≤ 100 * (![0, 1] : Fin 2 → ℝ) j := by
      intro j; fin_cases j <;> simp; constructor <;> linarith
    have hbox10 : ∀ j : Fin 2, -100 * (![1, 0] : Fin 2 → ℝ) j ≤ (![a / 2, 0] : Fin 2 → ℝ) j ∧
        (![a / 2, 0] : Fin 2 → ℝ) j ≤ 100 * (![1, 0] : Fin 2 → ℝ) j := by
      intro j; fin_cases j <;> simp; constructor <;> linarith
    have hbox11 : ∀ j : Fin 2,
        -100 * (![0, 1] : Fin 2 → ℝ) j ≤ (![0, (10 + d) / 3] : Fin 2 → ℝ) j ∧
        (![0, (10 + d) / 3] : Fin 2 → ℝ) j ≤ 100 * (![0, 1] : Fin 2 → ℝ) j := by
      intro j; fin_cases j <;> simp; constructor <;> linarith
    have h_u1_u2 : dualFunc dualityGapGraph dualityGapX dualityGapY (1 / 2) 100 1 y ≤
        100 - ((a - 10) ^ 2 / 6 + a ^ 2 / 4) := by
      have hle := dualityGap_dualFunc_le_pair y ![(10 - a) / 3, 0] ![a / 2, 0] ![1, 0] ![1, 0]
        fin2_e0_mem_sparsity fin2_e0_mem_sparsity hbox00 hbox10
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle
      linarith [show ((1 / 2 : ℝ) * (10 - (10 - a) / 3) ^ 2 + ((10 - a) / 3) ^ 2 +
        a * ((10 - a) / 3)) + (0 ^ 2 + d * 0) + ((a / 2) ^ 2 - a * (a / 2)) +
        ((1 / 2 : ℝ) * (10 - 0) ^ 2 + 0 ^ 2 - d * 0) =
        100 - ((a - 10) ^ 2 / 6 + a ^ 2 / 4) by ring]
    have h_v1_v2 : dualFunc dualityGapGraph dualityGapX dualityGapY (1 / 2) 100 1 y ≤
        100 - (d ^ 2 / 4 + (d + 10) ^ 2 / 6) := by
      have hle := dualityGap_dualFunc_le_pair y ![0, -d / 2] ![0, (10 + d) / 3] ![0, 1] ![0, 1]
        fin2_e1_mem_sparsity fin2_e1_mem_sparsity hbox01 hbox11
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle
      linarith [show ((1 / 2 : ℝ) * (10 - 0) ^ 2 + 0 ^ 2 + a * 0) +
        ((-d / 2) ^ 2 + d * (-d / 2)) + (0 ^ 2 - a * 0) +
        ((1 / 2 : ℝ) * (10 - (10 + d) / 3) ^ 2 + ((10 + d) / 3) ^ 2 - d * ((10 + d) / 3)) =
        100 - (d ^ 2 / 4 + (d + 10) ^ 2 / 6) by ring]
    have h_u1_v2 : dualFunc dualityGapGraph dualityGapX dualityGapY (1 / 2) 100 1 y ≤
        100 - ((a - 10) ^ 2 / 6 + (d + 10) ^ 2 / 6) := by
      have hle :=
        dualityGap_dualFunc_le_pair y ![(10 - a) / 3, 0] ![0, (10 + d) / 3] ![1, 0] ![0, 1]
          fin2_e0_mem_sparsity fin2_e1_mem_sparsity hbox00 hbox11
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle
      linarith [show ((1 / 2 : ℝ) * (10 - (10 - a) / 3) ^ 2 + ((10 - a) / 3) ^ 2 +
        a * ((10 - a) / 3)) + (0 ^ 2 + d * 0) + (0 ^ 2 - a * 0) +
        ((1 / 2 : ℝ) * (10 - (10 + d) / 3) ^ 2 + ((10 + d) / 3) ^ 2 - d * ((10 + d) / 3)) =
        100 - ((a - 10) ^ 2 / 6 + (d + 10) ^ 2 / 6) by ring]
    rcases dualityGap_inBox_quadratic_bound a d with h1 | h2 | h3 <;> linarith

/-- Counterexample refuting Lemma `\ref{lemma: zero gap}` and Theorem `\ref{thm: main}` of
`arXiv:2204.00529v1`: on the connected network `dualityGapGraph` with $\gamma = \frac{1}{2}$ and
$M = 100 \ge \sqrt{\frac{\gamma}{2}\sum_{i=1}^N \|Y^i\|_2^2}$, we have $z_{\mathrm{QIP}} = 90$
while $\phi(y) \le \frac{1079}{12} < 90$ for all $y$, so strong duality fails. -/
theorem lemma1_and_thm1_duality_gap_counterexample :
    dualityGapGraph.Connected ∧
      (0 : ℝ) < 1 / 2 ∧
      Real.sqrt (((1 / 2 : ℝ) / 2) *
        ∑ i : Fin 2, ∑ r : Fin 2, dualityGapY i r ^ 2) ≤ 100 ∧
      qipOptVal dualityGapGraph dualityGapX dualityGapY (1 / 2) 100 1 = 90 ∧
      (∀ y : Fin 2 → Fin 2 → ℝ,
        dualFunc dualityGapGraph dualityGapX dualityGapY (1 / 2) 100 1 y ≤ 1079 / 12) ∧
      ¬ ∃ y : Fin 2 → Fin 2 → ℝ,
        dualFunc dualityGapGraph dualityGapX dualityGapY (1 / 2) 100 1 y =
          qipOptVal dualityGapGraph dualityGapX dualityGapY (1 / 2) 100 1 := by
  refine ⟨dualityGapGraph_connected, by norm_num, dualityGap_bigM_bound,
    dualityGap_qipOptVal, dualityGap_dualFunc_le, ?_⟩
  rintro ⟨y, hy⟩
  have hle := dualityGap_dualFunc_le y
  rw [hy, dualityGap_qipOptVal] at hle
  norm_num at hle

end DualityGapCounterexample

/-! ### Counterexample 2: Non-Differentiability Kink of the Dual Function -/

section NonDifferentiableKinkCounterexample

/-- Complete graph on 2 agents for the dual non-differentiability counterexample. -/
def kinkGraph : SimpleGraph (Fin 2) := ⊤

lemma kinkGraph_def : kinkGraph = (⊤ : SimpleGraph (Fin 2)) :=
  rfl

/-- Decidable adjacency instance for `kinkGraph`. -/
instance instDecidableRelKinkGraphAdj : DecidableRel kinkGraph.Adj :=
  inferInstanceAs (DecidableRel (⊤ : SimpleGraph (Fin 2)).Adj)

/-- Local design matrices $X^0 = X^1 = I_2$. -/
def kinkX : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1

/-- Local observation vectors $Y^0 = (1, 1)^T$ and $Y^1 = (0, 0)^T$. -/
def kinkY : Fin 2 → Fin 2 → ℝ
  | 0 => ![1, 1]
  | 1 => ![0, 0]

/-- One-dimensional dual direction $y(t)$ with $y^0(t) = (t, 0)^T$ and $y^1(t) = (0, 0)^T$. -/
def kinkRay (t : ℝ) : Fin 2 → Fin 2 → ℝ :=
  fun j i ↦ if j = 0 ∧ i = 0 then t else 0

/-- First inner minimizer at $y = 0$, selecting feature $0$ for agent $0$. -/
def kinkW₁ : Fin 2 → Fin 2 → ℝ := fun i ↦ if i = 0 then ![1 / 2, 0] else ![0, 0]

/-- Sparsity pattern for `kinkW₁`. -/
def kinkS₁ : Fin 2 → Fin 2 → ℝ := fun i ↦ if i = 0 then ![1, 0] else ![0, 0]

/-- Second inner minimizer at $y = 0$, selecting feature $1$ for agent $0$. -/
def kinkW₂ : Fin 2 → Fin 2 → ℝ := fun i ↦ if i = 0 then ![0, 1 / 2] else ![0, 0]

/-- Sparsity pattern for `kinkW₂`. -/
def kinkS₂ : Fin 2 → Fin 2 → ℝ := fun i ↦ if i = 0 then ![0, 1] else ![0, 0]

private lemma kink_lapMatrix_apply (v : Fin 2 → ℝ) :
    (kinkGraph.lapMatrix ℝ *ᵥ v) 0 = v 0 - v 1 ∧
      (kinkGraph.lapMatrix ℝ *ᵥ v) 1 = -(v 0 - v 1) :=
  dualityGap_lapMatrix_apply v

private lemma kink_lagrangian_ray (w : Fin 2 → Fin 2 → ℝ) (t : ℝ) :
    lagrangian kinkGraph kinkX kinkY 1 w (kinkRay t) =
      (w 0 0 ^ 2 + (t - 1) * w 0 0 + 1 / 2) +
        (w 0 1 ^ 2 - w 0 1 + 1 / 2) +
        (w 1 0 ^ 2 - t * w 1 0) +
        w 1 1 ^ 2 := by
  have hLw0 := kink_lapMatrix_apply (featureVec w 0)
  have hLw1 := kink_lapMatrix_apply (featureVec w 1)
  rw [lagrangian_def, qipObj_def]
  simp only [Fin.sum_univ_two, dotProduct, hLw0.1, hLw0.2, hLw1.1, hLw1.2, featureVec_apply]
  simp only [kinkX, kinkY, kinkRay, Matrix.one_mulVec, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, and_self, ↓reduceIte]
  norm_num
  ring

private lemma kink_dualFunc_ray_neg {t : ℝ} (ht0 : -1 ≤ t) (ht1 : t ≤ 0) :
    dualFunc kinkGraph kinkX kinkY 1 100 1 (kinkRay t) = 3 / 4 + t / 2 - t ^ 2 / 2 := by
  apply le_antisymm
  · have hmem := dualityGap_subproblem_mem ![(1 - t) / 2, 0] ![t / 2, 0] ![1, 0] ![1, 0]
      fin2_e0_mem_sparsity fin2_e0_mem_sparsity
      (fun j ↦ by fin_cases j <;> simp; constructor <;> linarith)
      (fun j ↦ by fin_cases j <;> simp; constructor <;> linarith)
    have hle := dualFunc_le_lagrangian kinkGraph kinkX kinkY 1 100 1 hmem (kinkRay t)
    have heval := kink_lagrangian_ray
      (fun i : Fin 2 ↦ if i = 0 then ![(1 - t) / 2, 0] else ![t / 2, 0]) t
    simp only [↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_ne_zero] at heval
    linarith [show (((1 - t) / 2) ^ 2 + (t - 1) * ((1 - t) / 2) + 1 / 2) +
      (0 ^ 2 - 0 + 1 / 2) + ((t / 2) ^ 2 - t * (t / 2)) + 0 ^ 2 =
      3 / 4 + t / 2 - t ^ 2 / 2 by ring]
  · refine le_csInf ((nonempty_dualSubproblemSet 2 2 (by norm_num) 1).image _) ?_
    rintro _ ⟨⟨w, s⟩, hmem, rfl⟩
    dsimp only at hmem ⊢
    rw [mem_dualSubproblemSet_iff] at hmem
    have hs0 := eq_zero_or_eq_zero_of_l0Norm_le_one (l0Norm_le_of_mem_bigMBox hmem.1 hmem.2 0)
    have hs1 := eq_zero_or_eq_zero_of_l0Norm_le_one (l0Norm_le_of_mem_bigMBox hmem.1 hmem.2 1)
    dsimp only at hs0 hs1
    rw [kink_lagrangian_ray]
    rcases hs0 with hw0 | hw0 <;> rcases hs1 with hw1 | hw1 <;>
      · rw [hw0, hw1]
        nlinarith [sq_nonneg t, sq_nonneg (w 0 0 - (1 - t) / 2),
          sq_nonneg (w 0 1 - 1 / 2), sq_nonneg (w 1 0 - t / 2), sq_nonneg (w 1 1)]

private lemma kink_dualFunc_ray_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dualFunc kinkGraph kinkX kinkY 1 100 1 (kinkRay t) = 3 / 4 - t ^ 2 / 4 := by
  apply le_antisymm
  · have hmem := dualityGap_subproblem_mem ![0, 1 / 2] ![t / 2, 0] ![0, 1] ![1, 0]
      fin2_e1_mem_sparsity fin2_e0_mem_sparsity
      (fun j ↦ by fin_cases j <;> simp; norm_num)
      (fun j ↦ by fin_cases j <;> simp; constructor <;> linarith)
    have hle := dualFunc_le_lagrangian kinkGraph kinkX kinkY 1 100 1 hmem (kinkRay t)
    have heval := kink_lagrangian_ray
      (fun i : Fin 2 ↦ if i = 0 then ![0, 1 / 2] else ![t / 2, 0]) t
    simp only [↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_ne_zero] at heval
    linarith [show (0 ^ 2 + (t - 1) * 0 + 1 / 2) + ((1 / 2 : ℝ) ^ 2 - 1 / 2 + 1 / 2) +
      ((t / 2) ^ 2 - t * (t / 2)) + 0 ^ 2 = 3 / 4 - t ^ 2 / 4 by ring]
  · refine le_csInf ((nonempty_dualSubproblemSet 2 2 (by norm_num) 1).image _) ?_
    rintro _ ⟨⟨w, s⟩, hmem, rfl⟩
    dsimp only at hmem ⊢
    rw [mem_dualSubproblemSet_iff] at hmem
    have hs0 := eq_zero_or_eq_zero_of_l0Norm_le_one (l0Norm_le_of_mem_bigMBox hmem.1 hmem.2 0)
    have hs1 := eq_zero_or_eq_zero_of_l0Norm_le_one (l0Norm_le_of_mem_bigMBox hmem.1 hmem.2 1)
    dsimp only at hs0 hs1
    rw [kink_lagrangian_ray]
    rcases hs0 with hw0 | hw0 <;> rcases hs1 with hw1 | hw1 <;>
      · rw [hw0, hw1]
        nlinarith [sq_nonneg t, sq_nonneg (w 0 0 - (1 - t) / 2),
          sq_nonneg (w 0 1 - 1 / 2), sq_nonneg (w 1 0 - t / 2), sq_nonneg (w 1 1)]

/-- Counterexample refuting Proposition `\ref{prop_grad}` of `arXiv:2204.00529v1`: at $y = 0$,
both `(kinkW₁, kinkS₁)` and `(kinkW₂, kinkS₂)` attain $\phi(0) = \frac{3}{4}$ with distinct
sparsity patterns `kinkS₁ ≠ kinkS₂` and distinct Laplacian images $L v^1$, and $\phi$ is not
Fréchet differentiable at $y = 0$. -/
theorem prop1_non_differentiable_kink_counterexample :
    kinkGraph.Connected ∧
      (0 : ℝ) < 1 ∧
      Real.sqrt (((1 : ℝ) / 2) * ∑ i : Fin 2, ∑ r : Fin 2, kinkY i r ^ 2) ≤ 100 ∧
      (kinkW₁, kinkS₁) ∈ dualSubproblemSet 100 1 ∧
      lagrangian kinkGraph kinkX kinkY 1 kinkW₁ 0 =
        dualFunc kinkGraph kinkX kinkY 1 100 1 0 ∧
      (kinkW₂, kinkS₂) ∈ dualSubproblemSet 100 1 ∧
      lagrangian kinkGraph kinkX kinkY 1 kinkW₂ 0 =
        dualFunc kinkGraph kinkX kinkY 1 100 1 0 ∧
      kinkS₁ ≠ kinkS₂ ∧
      kinkGraph.lapMatrix ℝ *ᵥ featureVec kinkW₁ 0 ≠
        kinkGraph.lapMatrix ℝ *ᵥ featureVec kinkW₂ 0 ∧
      ¬ DifferentiableAt ℝ (dualFunc kinkGraph kinkX kinkY 1 100 1) 0 := by
  have hray0 : kinkRay 0 = 0 := by
    ext j i
    simp [kinkRay]
  have hval0 : dualFunc kinkGraph kinkX kinkY 1 100 1 0 = 3 / 4 := by
    rw [← hray0, kink_dualFunc_ray_nonneg le_rfl zero_le_one]
    norm_num
  have hbigM : Real.sqrt (((1 : ℝ) / 2) * ∑ i : Fin 2, ∑ r : Fin 2, kinkY i r ^ 2) ≤ 100 := by
    have hsum : ∑ i : Fin 2, ∑ r : Fin 2, kinkY i r ^ 2 = 2 := by
      simp [Fin.sum_univ_two, kinkY]
      norm_num
    rw [hsum, Real.sqrt_le_iff]
    norm_num
  have hmem1 := dualityGap_subproblem_mem ![1 / 2, 0] ![0, 0] ![1, 0] ![0, 0]
    fin2_e0_mem_sparsity fin2_zero_mem_sparsity
    (fun j ↦ by fin_cases j <;> simp; norm_num)
    (fun j ↦ by fin_cases j <;> simp)
  have hmem2 := dualityGap_subproblem_mem ![0, 1 / 2] ![0, 0] ![0, 1] ![0, 0]
    fin2_e1_mem_sparsity fin2_zero_mem_sparsity
    (fun j ↦ by fin_cases j <;> simp; norm_num)
    (fun j ↦ by fin_cases j <;> simp)
  have hlag1 : lagrangian kinkGraph kinkX kinkY 1 kinkW₁ 0 =
      dualFunc kinkGraph kinkX kinkY 1 100 1 0 := by
    rw [hval0, ← hray0, kink_lagrangian_ray]
    simp only [kinkW₁, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_ne_zero]
    norm_num
  have hlag2 : lagrangian kinkGraph kinkX kinkY 1 kinkW₂ 0 =
      dualFunc kinkGraph kinkX kinkY 1 100 1 0 := by
    rw [hval0, ← hray0, kink_lagrangian_ray]
    simp only [kinkW₂, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_ne_zero]
    norm_num
  have hs_ne : kinkS₁ ≠ kinkS₂ := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [kinkS₁, kinkS₂] at h00
  have hL_ne : kinkGraph.lapMatrix ℝ *ᵥ featureVec kinkW₁ 0 ≠
      kinkGraph.lapMatrix ℝ *ᵥ featureVec kinkW₂ 0 := by
    intro h
    have h0 := congrFun h 0
    have hL1 := kink_lapMatrix_apply (featureVec kinkW₁ 0)
    have hL2 := kink_lapMatrix_apply (featureVec kinkW₂ 0)
    rw [hL1.1, hL2.1] at h0
    simp [kinkW₁, kinkW₂] at h0
  refine ⟨complete_fin2_connected, zero_lt_one, hbigM, hmem1, hlag1, hmem2, hlag2,
    hs_ne, hL_ne, fun hd ↦ ?_⟩
  have hray_diff : DifferentiableAt ℝ kinkRay 0 := by
    rw [differentiableAt_pi]
    intro j
    rw [differentiableAt_pi]
    intro i
    by_cases hji : j = 0 ∧ i = 0
    · simp only [kinkRay, hji, and_self, ↓reduceIte]
      fun_prop
    · simp only [kinkRay, hji, ↓reduceIte]
      fun_prop
  have hd_ray0 : DifferentiableAt ℝ (dualFunc kinkGraph kinkX kinkY 1 100 1) (kinkRay 0) :=
    hray0.symm ▸ hd
  have hg_diff : DifferentiableAt ℝ
      (fun t ↦ dualFunc kinkGraph kinkX kinkY 1 100 1 (kinkRay t)) 0 :=
    hd_ray0.comp (0 : ℝ) hray_diff
  let g₁ : ℝ → ℝ := fun t ↦ 3 / 4 + t / 2 - t ^ 2 / 2
  let g₂ : ℝ → ℝ := fun t ↦ 3 / 4 - t ^ 2 / 4
  have hmin1 : IsLocalMin
      (fun t ↦ g₁ t - dualFunc kinkGraph kinkX kinkY 1 100 1 (kinkRay t)) 0 := by
    refine Filter.Eventually.mono (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1)) fun t ht ↦ ?_
    dsimp only [g₁]
    rw [hray0, hval0]
    by_cases ht0 : t ≤ 0
    · rw [kink_dualFunc_ray_neg ht.1 ht0]
      norm_num
    · push Not at ht0
      rw [kink_dualFunc_ray_nonneg ht0.le ht.2]
      nlinarith [ht.2]
  have hmin2 : IsLocalMin
      (fun t ↦ g₂ t - dualFunc kinkGraph kinkX kinkY 1 100 1 (kinkRay t)) 0 := by
    refine Filter.Eventually.mono (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1)) fun t ht ↦ ?_
    dsimp only [g₂]
    rw [hray0, hval0]
    by_cases ht0 : t ≤ 0
    · rw [kink_dualFunc_ray_neg ht.1 ht0]
      nlinarith [ht.1]
    · push Not at ht0
      rw [kink_dualFunc_ray_nonneg ht0.le ht.2]
      norm_num
  have hd1 : HasDerivAt g₁ (1 / 2) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (3 / 4 : ℝ) + t / 2) (0 + 1 / 2) 0 :=
      (hasDerivAt_const (0 : ℝ) (3 / 4 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).div_const 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) ((2 * (0 : ℝ) ^ 1) / 2) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).div_const 2
    convert h1.sub h2 using 1
    norm_num
  have hd2 : HasDerivAt g₂ 0 0 := by
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 4) ((2 * (0 : ℝ) ^ 1) / 4) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).div_const 4
    convert (hasDerivAt_const (0 : ℝ) (3 / 4 : ℝ)).sub h2 using 1
    norm_num
  have heq1 := hmin1.hasDerivAt_eq_zero (hd1.sub hg_diff.hasDerivAt)
  have heq2 := hmin2.hasDerivAt_eq_zero (hd2.sub hg_diff.hasDerivAt)
  linarith

end NonDifferentiableKinkCounterexample

/-! ### Counterexample 3: Missing Regularization Factor $\gamma$ in Local Gradient -/

section LocalGradientGammaCounterexample

/-- Rank-one outer product $K_i = \bar{X}_i \bar{X}_i^T$ formed from the $i$-th column of
$\bar{X} \in \mathbb{R}^{p \times p}$. -/
def localOuterRankOne {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun r c ↦ Xbar r i * Xbar c i

lemma localOuterRankOne_def {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) :
    localOuterRankOne Xbar i = Matrix.of fun r c ↦ Xbar r i * Xbar c i :=
  rfl

/-- Regularized Gram matrix $I + \gamma \sum_{i=1}^p s_i K_i$ appearing in the Woodbury
reformulation of the local subproblem. -/
def localOuterMatrix {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ) (γ : ℝ)
    (s : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  1 + γ • ∑ i : Fin p, s i • localOuterRankOne Xbar i

lemma localOuterMatrix_def {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ) (γ : ℝ)
    (s : Fin p → ℝ) :
    localOuterMatrix Xbar γ s = 1 + γ • ∑ i : Fin p, s i • localOuterRankOne Xbar i :=
  rfl

/-- Smooth convex objective $c(s)$ from Proposition `\ref{prop: derivative of cs}`. -/
def localOuterObj {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar d : Fin p → ℝ)
    (γ : ℝ) (s : Fin p → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct (Ybar - d) ((localOuterMatrix Xbar γ s)⁻¹ *ᵥ (Ybar - d)) -
    (1 / 2 : ℝ) * dotProduct d d + dotProduct Ybar d

lemma localOuterObj_def {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar d : Fin p → ℝ)
    (γ : ℝ) (s : Fin p → ℝ) :
    localOuterObj Xbar Ybar d γ s =
      (1 / 2 : ℝ) * dotProduct (Ybar - d) ((localOuterMatrix Xbar γ s)⁻¹ *ᵥ (Ybar - d)) -
        (1 / 2 : ℝ) * dotProduct d d + dotProduct Ybar d :=
  rfl

/-- Adjoint vector $\alpha(s) = (I + \gamma \sum_{i=1}^p s_i K_i)^{-1}(\bar{Y} - d)$. -/
def localOuterAlpha {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar d : Fin p → ℝ)
    (γ : ℝ) (s : Fin p → ℝ) : Fin p → ℝ :=
  (localOuterMatrix Xbar γ s)⁻¹ *ᵥ (Ybar - d)

lemma localOuterAlpha_def {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar d : Fin p → ℝ)
    (γ : ℝ) (s : Fin p → ℝ) :
    localOuterAlpha Xbar Ybar d γ s = (localOuterMatrix Xbar γ s)⁻¹ *ᵥ (Ybar - d) :=
  rfl

/-- The paper's claimed gradient formula $-\frac{1}{2}\alpha(s)^T K_i \alpha(s)$ in
Proposition `\ref{prop: derivative of cs}`, which omits the factor $\gamma$. -/
def localOuterClaimedGrad {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar d : Fin p → ℝ)
    (γ : ℝ) (s : Fin p → ℝ) (i : Fin p) : ℝ :=
  -(1 / 2 : ℝ) *
    dotProduct (localOuterAlpha Xbar Ybar d γ s)
      (localOuterRankOne Xbar i *ᵥ localOuterAlpha Xbar Ybar d γ s)

lemma localOuterClaimedGrad_def {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar d : Fin p → ℝ)
    (γ : ℝ) (s : Fin p → ℝ) (i : Fin p) :
    localOuterClaimedGrad Xbar Ybar d γ s i =
      -(1 / 2 : ℝ) *
        dotProduct (localOuterAlpha Xbar Ybar d γ s)
          (localOuterRankOne Xbar i *ᵥ localOuterAlpha Xbar Ybar d γ s) :=
  rfl

private lemma localOuterMatrix_one_dim_inv {s : ℝ} (hs : 1 + 2 * s ≠ 0) :
    (localOuterMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) 2 (fun _ ↦ s))⁻¹ =
      (1 + 2 * s)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hmat : localOuterMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) 2 (fun _ ↦ s) =
      (1 + 2 * s) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext r c
    fin_cases r; fin_cases c
    simp [localOuterMatrix, localOuterRankOne]
  rw [hmat]
  refine Matrix.inv_eq_left_inv ?_
  ext r c
  fin_cases r; fin_cases c
  simp [Matrix.mul_apply, inv_mul_cancel₀ hs]

private lemma localOuterObj_one_dim_eq {s : ℝ} (hs : 1 + 2 * s ≠ 0) :
    localOuterObj (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1] 0 2 (fun _ ↦ s) =
      (1 / 2 : ℝ) * (1 + 2 * s)⁻¹ := by
  rw [localOuterObj, localOuterMatrix_one_dim_inv hs]
  simp [Matrix.mulVec, dotProduct]

/-- Counterexample refuting Proposition `\ref{prop: derivative of cs}` of `arXiv:2204.00529v1`:
for $p = 1, \gamma = 2, \bar{X} = 1, \bar{Y} = (1), d = (0)$, the objective
$c(s) = \frac{1}{2}(1 + 2s)^{-1}$ has true derivative $-1$ at $s = 0$, whereas the paper's
formula $-\frac{1}{2}\alpha(0)^T K_0 \alpha(0)$ evaluates to $-\frac{1}{2} \ne -1$. -/
theorem prop3_gamma_factor_counterexample :
    HasDerivAt (fun s : ℝ ↦ localOuterObj (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1] 0 2 (fun _ ↦ s))
      (-1) 0 ∧
      HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (1 + 2 * s)⁻¹) (-1) 0 ∧
      localOuterClaimedGrad (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1] 0 2 0 0 = -1 / 2 ∧
      (-1 : ℝ) ≠ -1 / 2 := by
  have hderiv_closed : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (1 + 2 * s)⁻¹) (-1) 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + 2 * s) (0 + 2 * 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ))
    rw [zero_add, mul_one] at hlin
    have hinv : HasDerivAt (fun s : ℝ ↦ (1 + 2 * s)⁻¹) (-2 / (1 + 2 * (0 : ℝ)) ^ 2) 0 :=
      hlin.inv (by norm_num)
    have hmul := hinv.const_mul (1 / 2 : ℝ)
    convert hmul using 1
    norm_num
  have hev : (fun s : ℝ ↦ localOuterObj (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1] 0 2 (fun _ ↦ s)) =ᶠ[𝓝 0]
      (fun s : ℝ ↦ (1 / 2 : ℝ) * (1 + 2 * s)⁻¹) := by
    refine Filter.Eventually.mono (Ioo_mem_nhds (by norm_num : (-1 / 4 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1 / 4)) fun s hs ↦ ?_
    exact localOuterObj_one_dim_eq (by linarith [hs.1])
  have hclaimed : localOuterClaimedGrad (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1] 0 2 0 0 = -1 / 2 := by
    have h0 : (0 : Fin 1 → ℝ) = fun _ ↦ (0 : ℝ) := rfl
    rw [localOuterClaimedGrad, localOuterAlpha, h0,
      localOuterMatrix_one_dim_inv (by norm_num)]
    simp [localOuterRankOne, Matrix.mulVec, dotProduct]
    norm_num
  exact ⟨hderiv_closed.congr_of_eventuallyEq hev, hderiv_closed, hclaimed, by norm_num⟩

end LocalGradientGammaCounterexample

end Papers.arxiv_2204_00529
