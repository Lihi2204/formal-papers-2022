module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerlind Plonka, Yannick Riebe, Yurii
   Kolomoitsev, "Spline Representation and Redundancies of One-Dimensional ReLU Neural Network
   Models", arXiv:2207.14609, https://arxiv.org/abs/2207.14609. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14609.DeepRepresentation
public import Papers.arxiv_2207_14609.ThreeLayerKnots
public import Papers.arxiv_2207_14609.TwoLayerBreakpoints

/-!
# Concrete Numerical Examples and Joint Intended-Domain Non-Vacuity

Formalizes all four concrete numerical examples in Plonka, Riebe, and Kolomoitsev
(`arXiv:2207.14609`) plus joint intended-domain non-vacuity witnesses:

1. **Example 3.6, Scaling Remark, Example 3.13, Remark 3.15(1)**:
   `example36Eval` in $\mathcal{Y}_{3,3}$ with $15$ knots and `\label{xrel}` on $I = \{1, 2\}$.
2. **Example 3.17**: `example317Eval` in $\mathcal{Y}_{3,2}$ on $\{1, \dots, 9\}$.
3. **Example 4.4**: `example44Eval` in $\mathcal{Y}_{2,2,2}$ ($15$ knots).
4. **Joint non-vacuity**: witnesses for `exists_threeHiddenSpace_of_prescribed_breakpoints` on
   $(1, 2, 3)$ and for `SourceReLUNetwork ![2, 2, 2]` (`m = 3`).

## Main declarations

* `Papers.arxiv_2207_14609.example36Eval`, `Papers.arxiv_2207_14609.example36Eval_eq_normEval`,
  `Papers.arxiv_2207_14609.example36Eval_eq_signNormEval`,
  `Papers.arxiv_2207_14609.example36_slopes_knots_weights`,
  `Papers.arxiv_2207_14609.ncard_activeBreakpointSet_example36Eval`,
  `Papers.arxiv_2207_14609.example313_knot_dependency`
* `Papers.arxiv_2207_14609.example317Eval`,
  `Papers.arxiv_2207_14609.example317Eval_closed_form_and_zeros`,
  `Papers.arxiv_2207_14609.activeBreakpointSet_example317Eval`
* `Papers.arxiv_2207_14609.example44Sub1`, `Papers.arxiv_2207_14609.example44Sub2`,
  `Papers.arxiv_2207_14609.example44Eval`,
  `Papers.arxiv_2207_14609.example44Sub_splines_and_values`,
  `Papers.arxiv_2207_14609.example44Eval_eq_cplSplineEval`,
  `Papers.arxiv_2207_14609.activeBreakpointSet_example44Eval`
* `Papers.arxiv_2207_14609.exists_threeHiddenSpace_1_2_3_fourteen_knots`,
  `Papers.arxiv_2207_14609.zeroSourceThreeLayerNet`,
  `Papers.arxiv_2207_14609.example44SourceNet`,
  `Papers.arxiv_2207_14609.sourceReLUNetwork_three_layer_nonvacuity`

## Source correspondence

* `Relu_spline.tex`, lines 548–601, 785–801, 838–841, 885–947, 1269–1329 (`arXiv:2207.14609`).

## Formalization Notes

* In the remark after `\label{ex1}` (`Relu_spline.tex`, line 598), $(1, 1, 1)\,\mathbf{D}^{-1}$
  appears instead of $(1, 1, 1)\,\mathbf{D} = (1, 1/2, 1/2)$
  (`example36_remark_inv_diag_ne_at_zero`).
-/

public section

namespace Papers.arxiv_2207_14609

open FreeKnotSpline Matrix

/-! ### Internal Evaluation and Monotonicity Helpers -/

private lemma forall_fin_succ {n : ℕ} {P : Fin (n + 1) → Prop} :
    (∀ i : Fin (n + 1), P i) ↔ P 0 ∧ ∀ i : Fin n, P i.succ :=
  ⟨fun h ↦ ⟨h 0, fun i ↦ h i.succ⟩, fun ⟨h0, hs⟩ i ↦ Fin.cases h0 hs i⟩

private lemma strictMono_of_lt_succ {n : ℕ} {v : Fin (n + 1) → ℝ}
    (h : ∀ k : Fin n, v k.castSucc < v k.succ) : StrictMono v := by
  have aux : ∀ m (hm : m < n + 1) (i : Fin (n + 1)), i.val < m → v i < v ⟨m, hm⟩ := by
    intro m; induction m with
    | zero => intro _ _ hi; omega
    | succ m ih =>
      intro hm i hi; rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with heq | hlt
      · exact (show i = (⟨m, by omega⟩ : Fin n).castSucc by ext; simp [heq]) ▸ h ⟨m, by omega⟩
      · exact lt_trans (ih (by omega) i hlt) (h ⟨m, by omega⟩)
  exact fun i j hij ↦ aux j.val j.isLt i hij

private lemma activeBreakpointSet_of_cplSplineEval {N : ℕ} (q₁ q₀ : ℝ) {x α : Fin N → ℝ}
    (hx : StrictMono x) (hα : ∀ k : Fin N, α k ≠ 0) :
    activeBreakpointSet (cplSplineEval q₁ q₀ x α) = Set.range x ∧
      Set.ncard (activeBreakpointSet (cplSplineEval q₁ q₀ x α)) = N := by
  have hset : activeBreakpointSet (cplSplineEval q₁ q₀ x α) = Set.range x := by
    rw [activeBreakpointSet_cplSplineEval q₁ q₀ hx.injective α,
      show {k : Fin N | α k ≠ 0} = Set.univ by ext k; simp [hα k], Set.image_univ]
  exact ⟨hset, by rw [hset, Set.ncard_range_of_injective hx.injective, Nat.card_fin]⟩

private lemma relu_neg_add (a t : ℝ) : relu (-1 * t + a) = -t + a + relu (t - a) := by
  have h := relu_affine_decomp (-1) a t; simp only [show (-1 : ℝ) < 0 by norm_num, ↓reduceIte] at h
  rw [h, show |(-1 : ℝ)| = 1 by norm_num, one_mul, show t + a / (-1 : ℝ) = t - a by ring]; ring

/-! ### Example 3.6, Scaling Remark, and Example 3.13 -/

/-- Second-layer weight matrix $\mathbf{A}^{(2)} \in \mathbb{R}^{3 \times 3}$ of `example36Eval`. -/
noncomputable def example36A2 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-2, 2, -3], ![-1, 1, -3 / 2], ![1, -2, 5 / 2]]

theorem example36A2_def :
    example36A2 = Matrix.of ![![-2, 2, -3], ![-1, 1, -3 / 2], ![1, -2, 5 / 2]] := by rfl

/-- Zero-source-channel two-hidden-layer network $f_3 \in \mathcal{Y}_{3,3}$. -/
noncomputable def example36Eval : ℝ → ℝ :=
  twoHiddenEval 0 0 ![1, -1, -1] ![-1, 2, 3] example36A2 ![1, 1, 1] 0 ![9 / 2, 11 / 5, -33 / 10]

theorem example36Eval_def : example36Eval = twoHiddenEval 0 0 ![1, -1, -1] ![-1, 2, 3] example36A2
    ![1, 1, 1] 0 ![9 / 2, 11 / 5, -33 / 10] := by rfl

/-- Ordered $15$-knot vector of `example36Eval` (including $x_{3,2} = 32 / 15$). -/
noncomputable def example36Knots : Fin 15 → ℝ := ![2 / 5, 1 / 2, 3 / 5, 1, 7 / 5, 3 / 2, 8 / 5, 2,
  32 / 15, 5 / 2, 13 / 5, 3, 16 / 5, 13 / 4, 43 / 10]

theorem example36Knots_def : example36Knots = ![2 / 5, 1 / 2, 3 / 5, 1, 7 / 5, 3 / 2, 8 / 5, 2,
    32 / 15, 5 / 2, 13 / 5, 3, 16 / 5, 13 / 4, 43 / 10] := by rfl

/-- Truncated-power spline weights corresponding to `example36Knots`. -/
noncomputable def example36Weights : Fin 15 → ℝ :=
  ![1 / 2, 1, 1 / 2, -3, 1 / 2, 1, 1 / 2, -2, 3 / 2, 1, 1 / 2, -9 / 2, 1, 2, 1]

theorem example36Weights_def : example36Weights =
    ![1 / 2, 1, 1 / 2, -3, 1 / 2, 1, 1 / 2, -2, 3 / 2, 1, 1 / 2, -9 / 2, 1, 2, 1] := by rfl

/-- Membership of `example36Eval` in $\mathcal{Y}_{3,3}$ with non-degenerate first layer. -/
theorem example36Eval_mem_twoHiddenSpace :
    example36Eval ∈ twoHiddenSpace 3 3 ∧ FirstLayerNonDegenerate ![1, -1, -1] ![-1, 2, 3] := by
  refine ⟨mem_twoHiddenSpace_iff.mpr ⟨0, 0, ![1, -1, -1], ![-1, 2, 3], example36A2, ![1, 1, 1], 0,
    ![9 / 2, 11 / 5, -33 / 10], example36Eval_def⟩, firstLayerNonDegenerate_iff.mpr ⟨fun k ↦ by
      fin_cases k <;> norm_num, fun i j hij ↦ ?_⟩⟩
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij

/-- First-layer normalization of `example36Eval` with $\mathbf{x} = (1, 2, 3)^T$. -/
theorem example36Eval_eq_normEval :
    example36Eval = twoHiddenNormEval 0 0 ![1, 2, 3] example36A2 ![1, 1, 1] ![1, 1 / 2, -1 / 2]
      ![-1 / 2, -3 / 10, 1 / 5] := by
  ext t; rw [example36Eval_def, twoHiddenEval_apply, twoHiddenNormEval_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, example36A2_def, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.zero_apply, zero_mul, add_zero, zero_add,
    one_mul]
  rw [show t + -1 = t - 1 by ring, relu_neg_add 2 t, relu_neg_add 3 t]
  congr 1; · congr 1; ring
  · congr 1 <;> (congr 1; ring)

/-- Positive diagonal rescaling $\mathbf{D} = \mathrm{diag}(1, 1/2, 1/2)$ of `example36Eval` to
sign-normalized $\tilde{\mathbf{c}}^{(2)} = (1, 1, -1)^T$ with output $(1, 1/2, 1/2)$. -/
theorem example36Eval_eq_signNormEval :
    IsSignVector ![1, 1, -1] ∧
      example36Eval = twoHiddenNormEval 0 0 ![1, 2, 3]
        (Matrix.of ![![-2, 2, -3], ![-2, 2, -3], ![2, -4, 5]])
        ![1, 1 / 2, 1 / 2] ![1, 1, -1] ![-1 / 2, -3 / 5, 2 / 5] := by
  refine ⟨isSignVector_iff.mpr fun j ↦ by fin_cases j <;> norm_num, ?_⟩
  rw [example36Eval_eq_normEval]; ext t; rw [twoHiddenNormEval_apply, twoHiddenNormEval_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, example36A2_def, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, zero_mul, add_zero, zero_add, one_mul]
  rw [← relu_mul_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    ← relu_mul_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  congr 1; · congr 1 <;> (congr 1; ring)

/-- At $t = 0$, using $(1, 1, 1)\,\mathbf{D}^{-1} = (1, 2, 2)$ in place of $(1, 1/2, 1/2)$ gives
$4/5 \neq 1/5 = f_3(0)$. -/
theorem example36_remark_inv_diag_ne_at_zero :
    example36Eval 0 = 1 / 5 ∧
      twoHiddenNormEval 0 0 ![1, 2, 3] (Matrix.of ![![-2, 2, -3], ![-2, 2, -3], ![2, -4, 5]])
        ![1, 2, 2] ![1, 1, -1] ![-1 / 2, -3 / 5, 2 / 5] 0 = 4 / 5 ∧
      twoHiddenNormEval 0 0 ![1, 2, 3] (Matrix.of ![![-2, 2, -3], ![-2, 2, -3], ![2, -4, 5]])
        ![1, 2, 2] ![1, 1, -1] ![-1 / 2, -3 / 5, 2 / 5] 0 ≠ example36Eval 0 := by
  have h0 : example36Eval 0 = 1 / 5 := by
    rw [example36Eval_eq_normEval, twoHiddenNormEval_apply]; simp only [Fin.sum_univ_succ,
      Fin.sum_univ_zero, example36A2_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_succ, relu_eq_max_zero]; norm_num
  have hinv : twoHiddenNormEval 0 0 ![1, 2, 3]
      (Matrix.of ![![-2, 2, -3], ![-2, 2, -3], ![2, -4, 5]])
      ![1, 2, 2] ![1, 1, -1] ![-1 / 2, -3 / 5, 2 / 5] 0 = 4 / 5 := by
    rw [twoHiddenNormEval_apply]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_succ, relu_eq_max_zero]; norm_num
  exact ⟨h0, hinv, by rw [h0, hinv]; norm_num⟩

private lemma strictMono_example36X : StrictMono (![1, 2, 3] : Fin 3 → ℝ) :=
  strictMono_of_lt_succ fun k ↦ by fin_cases k <;> norm_num

/-- Exact cell slopes $\mu_{j,\nu}$, second-level knots $x_{j,\nu}$, and spline weights $\alpha_k$
and $\alpha_{j,\nu}$ of `example36Eval`. -/
theorem example36_slopes_knots_weights :
    (∀ j : Fin 3, ∀ ν : Fin 4,
      splineSlope (![1, 1 / 2, -1 / 2] j) (example36A2 j) ν =
        Matrix.of ![![1, -1, 1, -2], ![1 / 2, -1 / 2, 1 / 2, -1],
          ![-1 / 2, 1 / 2, -3 / 2, 1]] j ν) ∧
    (∀ j : Fin 3, ∀ ν : Fin 4,
      twoHiddenZeroKnot ![1, 2, 3] example36A2 ![1, 1 / 2, -1 / 2] ![-1 / 2, -3 / 10, 1 / 5] j ν =
        Matrix.of ![![1 / 2, 3 / 2, 5 / 2, 13 / 4], ![3 / 5, 7 / 5, 13 / 5, 16 / 5],
          ![2 / 5, 8 / 5, 32 / 15, 43 / 10]] j ν) ∧
    twoHiddenSplineAlpha1 ![1, 2, 3] example36A2 ![1, 1, 1] ![1, 1 / 2, -1 / 2]
      ![-1 / 2, -3 / 10, 1 / 5] = ![-3, -2, -9 / 2] ∧
    (∀ j : Fin 3, ∀ ν : Fin 4,
      twoHiddenSplineAlpha2 ![1, 2, 3] example36A2 ![1, 1, 1] ![1, 1 / 2, -1 / 2]
        ![-1 / 2, -3 / 10, 1 / 5] j ν =
        Matrix.of ![![1, 1, 1, 2], ![1 / 2, 1 / 2, 1 / 2, 1], ![1 / 2, 1 / 2, 3 / 2, 1]] j ν) := by
  have hμ : ∀ j : Fin 3, ∀ ν : Fin 4, splineSlope (![1, 1 / 2, -1 / 2] j) (example36A2 j) ν =
      Matrix.of ![![1, -1, 1, -2], ![1 / 2, -1 / 2, 1 / 2, -1],
        ![-1 / 2, 1 / 2, -3 / 2, 1]] j ν := by
    simp only [splineSlope_def, Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero,
      forall_fin_succ, IsEmpty.forall_iff, and_true, example36A2_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ]; norm_num
  have hknot : ∀ j : Fin 3, ∀ ν : Fin 4,
      twoHiddenZeroKnot ![1, 2, 3] example36A2 ![1, 1 / 2, -1 / 2] ![-1 / 2, -3 / 10, 1 / 5] j ν =
        Matrix.of ![![1 / 2, 3 / 2, 5 / 2, 13 / 4], ![3 / 5, 7 / 5, 13 / 5, 16 / 5],
          ![2 / 5, 8 / 5, 32 / 15, 43 / 10]] j ν := by
    simp_rw [twoHiddenZeroKnot_def, reluCompZeroKnot_def, hμ]; simp only [splineIntercept_def,
      Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero, forall_fin_succ, IsEmpty.forall_iff,
      and_true, example36A2_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ]; norm_num
  refine ⟨hμ, hknot, ?_, ?_⟩
  · ext k; revert k; simp only [twoHiddenSplineAlpha1_def, reluCompOldWeight_def,
      cplSplineEval_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, forall_fin_succ,
      IsEmpty.forall_iff, and_true, example36A2_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_succ, relu_eq_max_zero]; norm_num
  · classical
    simp_rw [twoHiddenSplineAlpha2_def, reluCompNewWeight_def, ← twoHiddenZeroKnot_def, hknot, hμ]
    simp only [Set.indicator_apply, mem_knotCell_iff, forall_fin_succ, IsEmpty.forall_iff, and_true,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ]
    norm_num

/-- Exact sorted $15$-knot CPL spline representation of `example36Eval`. -/
theorem example36Eval_eq_cplSplineEval :
    StrictMono example36Knots ∧
      (∀ k : Fin 15, example36Weights k ≠ 0) ∧
      example36Eval = cplSplineEval (-1 / 2) (1 / 5) example36Knots example36Weights := by
  have hx15 : StrictMono example36Knots := strictMono_of_lt_succ <| by
    simp only [forall_fin_succ, IsEmpty.forall_iff, and_true, example36Knots_def, Fin.castSucc_zero,
      Fin.castSucc_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]; norm_num
  have hw15 : ∀ k : Fin 15, example36Weights k ≠ 0 := by
    simp only [forall_fin_succ, IsEmpty.forall_iff, and_true, example36Weights_def,
      Matrix.cons_val_zero, Matrix.cons_val_succ]; norm_num
  refine ⟨hx15, hw15, ?_⟩; obtain ⟨_, hknot, hα₁, hα₂⟩ := example36_slopes_knots_weights; ext t
  rw [example36Eval_eq_normEval,
    (twoHiddenNormEval_eq_mo2 0 0 strictMono_example36X example36A2 ![1, 1, 1]
      ![1, 1 / 2, -1 / 2] ![-1 / 2, -3 / 10, 1 / 5]).1 t, hα₁, cplSplineEval_apply,
    twoHiddenSplineQ1_def, twoHiddenSplineQ0_def]
  simp_rw [hα₂, hknot]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, reluCompIntercept_def,
    example36Knots_def, example36Weights_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_succ, relu_eq_max_zero, add_zero]; norm_num; ring

/-- `example36Eval` achieves all $(3 + 1)(3 + 1) - 1 = 15$ active breakpoints. -/
theorem ncard_activeBreakpointSet_example36Eval :
    activeBreakpointSet example36Eval = Set.range example36Knots ∧
      Set.ncard (activeBreakpointSet example36Eval) = 15 := by
  obtain ⟨hx15, hw15, heq⟩ := example36Eval_eq_cplSplineEval
  rw [heq]; exact activeBreakpointSet_of_cplSplineEval (-1 / 2) (1 / 5) hx15 hw15

/-- Induced source-channel formula, knot-dependency relation on
$I = \{1, 2\} \subset \mathrm{Fin}\,3$, and last-knot formula. -/
theorem example313_knot_dependency (j : Fin 3) :
    let x : Fin 3 → ℝ := ![1, 2, 3]
    let x₂ := twoHiddenZeroKnot x example36A2 ![1, 1 / 2, -1 / 2] ![-1 / 2, -3 / 10, 1 / 5]
    (![1, 1 / 2, -1 / 2] : Fin 3 → ℝ) j = -example36A2 j 1 - example36A2 j 2 ∧
    (∑ k ∈ ({1, 2} : Finset (Fin 3)), knotSlopeProd x x₂ j k.castSucc =
      1 + ∑ k ∈ ({1, 2} : Finset (Fin 3)), knotSlopeProd x x₂ j k.succ) ∧
    x₂ j 3 = x 2 - ((x 0 - x₂ j 0) * (x 1 - x₂ j 1) * (x 2 - x₂ j 2)) /
      ((x 1 - x₂ j 2) * (x₂ j 1 - x₂ j 0)) := by
  intro x x₂; obtain ⟨_, hknot, _, hα₂⟩ := example36_slopes_knots_weights
  have hc : (![1, 1 / 2, -1 / 2] : Fin 3 → ℝ) j = -example36A2 j 1 - example36A2 j 2 := by
    fin_cases j <;> norm_num [example36A2_def]
  have hα_ne : ∀ j' : Fin 3, ∀ ν : Fin 4, twoHiddenSplineAlpha2 x example36A2 ![1, 1, 1]
      ![1, 1 / 2, -1 / 2] ![-1 / 2, -3 / 10, 1 / 5] j' ν ≠ 0 := by
    simp_rw [x, hα₂]; simp only [forall_fin_succ, IsEmpty.forall_iff, and_true, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_succ]; norm_num
  have hcell : ∀ ν : Fin 4, x₂ j ν ∈ knotCell x ν := fun ν ↦
    (twoHiddenNormEval_eq_mo2 0 0 strictMono_example36X example36A2 ![1, 1, 1]
      ![1, 1 / 2, -1 / 2] ![-1 / 2, -3 / 10, 1 / 5]).2 j ν (hα_ne j ν)
  have hlast : ∀ j' : Fin 3, x₂ j' 3 = x 2 - ((x 0 - x₂ j' 0) * (x 1 - x₂ j' 1) *
      (x 2 - x₂ j' 2)) / ((x 1 - x₂ j' 2) * (x₂ j' 1 - x₂ j' 0)) := by
    simp_rw [x₂, x, hknot]; simp only [show (2 : Fin 3) = Fin.succ (Fin.succ 0) from rfl,
      show (3 : Fin 4) = Fin.succ (Fin.succ (Fin.succ 0)) from rfl,
      show (1 : Fin 3) = Fin.succ 0 from rfl, show (1 : Fin 4) = Fin.succ 0 from rfl,
      show (2 : Fin 4) = Fin.succ (Fin.succ 0) from rfl, forall_fin_succ, IsEmpty.forall_iff,
      and_true, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]; norm_num
  exact ⟨hc, (xrel_fin3_pair_iff_last_knot hcell).mpr (hlast j), hlast j⟩

/-! ### Example 3.17 -/

/-- Zero-source-channel network $f_3 \in \mathcal{Y}_{3,2}$ realizing $\{1, \dots, 9\}$. -/
noncomputable def example317Eval : ℝ → ℝ :=
  twoHiddenNormEval 0 0 ![1, 4, 7] (Matrix.of ![![-1, 3, -6], ![1, -3 / 2, 3 / 4]]) ![1, 1] 0
    ![1, -2]
theorem example317Eval_def : example317Eval = twoHiddenNormEval 0 0 ![1, 4, 7]
    (Matrix.of ![![-1, 3, -6], ![1, -3 / 2, 3 / 4]]) ![1, 1] 0 ![1, -2] := by rfl

/-- Membership of `example317Eval` in $\mathcal{Y}_{3,2}$. -/
theorem example317Eval_mem_twoHiddenSpace : example317Eval ∈ twoHiddenSpace 3 2 := by
  rw [example317Eval_def, twoHiddenNormEval_def]
  exact mem_twoHiddenSpace_iff.mpr ⟨0, 0, _, _, _, _, 0, _, rfl⟩

/-- Closed-form ReLU expression of `example317Eval` and exact zero sets $\{2, 5, 8\}$ and
$\{3, 6, 9\}$ of its two inner shallow subnetworks. -/
theorem example317Eval_closed_form_and_zeros :
    (∀ t : ℝ, example317Eval t =
      relu (-relu (t - 1) + 3 * relu (t - 4) - 6 * relu (t - 7) + 1) +
        relu (relu (t - 1) - (3 / 2) * relu (t - 4) + (3 / 4) * relu (t - 7) - 2)) ∧
    {t : ℝ | -relu (t - 1) + 3 * relu (t - 4) - 6 * relu (t - 7) + 1 = 0} = {2, 5, 8} ∧
    {t : ℝ | relu (t - 1) - (3 / 2) * relu (t - 4) + (3 / 4) * relu (t - 7) - 2 = 0} =
      {3, 6, 9} := by
  have hzero3 (a₁ a₂ a₃ b z₁ z₂ z₃ : ℝ)
      (hc0 : b ≠ 0) (hc1 : a₁ ≠ 0 ∧ -a₁ + b + a₁ * z₁ = 0 ∧ 1 < z₁ ∧ z₁ < 4)
      (hc2 : a₁ + a₂ ≠ 0 ∧ -a₁ - 4 * a₂ + b + (a₁ + a₂) * z₂ = 0 ∧ 4 < z₂ ∧ z₂ < 7)
      (hc3 : a₁ + a₂ + a₃ ≠ 0 ∧ -a₁ - 4 * a₂ - 7 * a₃ + b + (a₁ + a₂ + a₃) * z₃ = 0 ∧ 7 < z₃)
      (t : ℝ) :
      a₁ * relu (t - 1) + a₂ * relu (t - 4) + a₃ * relu (t - 7) + b = 0 ↔
        t ∈ ({z₁, z₂, z₃} : Set ℝ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases le_total t 1 with h1 | h1
    · rw [relu_of_nonpos (by linarith), relu_of_nonpos (by linarith), relu_of_nonpos (by linarith)]
      exact ⟨fun h ↦ absurd (by linarith : b = 0) hc0, fun h ↦ by
        rcases h with rfl | rfl | rfl <;> linarith [hc1.2.2.1, hc2.2.2.1, hc3.2.2]⟩
    · rcases le_total t 4 with h4 | h4
      · rw [relu_of_nonneg (by linarith), relu_of_nonpos (by linarith),
          relu_of_nonpos (by linarith)]
        exact ⟨fun h ↦ Or.inl (mul_left_cancel₀ hc1.1 (by linarith [hc1.2.1])), fun h ↦ by
          rcases h with rfl | rfl | rfl <;> linarith [hc1.2.1, hc2.2.2.1, hc3.2.2]⟩
      · rcases le_total t 7 with h7 | h7
        · rw [relu_of_nonneg (by linarith), relu_of_nonneg (by linarith),
            relu_of_nonpos (by linarith)]
          exact ⟨fun h ↦ Or.inr (Or.inl (mul_left_cancel₀ hc2.1 (by linarith [hc2.2.1]))),
            fun h ↦ by rcases h with rfl | rfl | rfl <;> linarith [hc1.2.2.2, hc2.2.1, hc3.2.2]⟩
        · rw [relu_of_nonneg (by linarith), relu_of_nonneg (by linarith),
            relu_of_nonneg (by linarith)]
          exact ⟨fun h ↦ Or.inr (Or.inr (mul_left_cancel₀ hc3.1 (by linarith [hc3.2.1]))),
            fun h ↦ by rcases h with rfl | rfl | rfl <;> linarith [hc1.2.2.2, hc2.2.2.2, hc3.2.1]⟩
  refine ⟨fun t ↦ ?_, ?_, ?_⟩
  · rw [example317Eval_def, twoHiddenNormEval_apply]; simp only [Fin.sum_univ_succ,
      Fin.sum_univ_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.zero_apply,
      zero_mul, add_zero, zero_add, one_mul]; congr 1 <;> (congr 1; ring)
  · ext t; rw [Set.mem_ofPred_eq, show -relu (t - 1) + 3 * relu (t - 4) - 6 * relu (t - 7) + 1 =
      -1 * relu (t - 1) + 3 * relu (t - 4) + -6 * relu (t - 7) + 1 by ring]
    exact hzero3 (-1) 3 (-6) 1 2 5 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) t
  · ext t; rw [Set.mem_ofPred_eq, show relu (t - 1) - (3 / 2) * relu (t - 4) +
      (3 / 4) * relu (t - 7) - 2 = 1 * relu (t - 1) + (-3 / 2) * relu (t - 4) +
      (3 / 4) * relu (t - 7) + -2 by ring]
    exact hzero3 1 (-3 / 2) (3 / 4) (-2) 3 6 9 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) t

/-- Active breakpoint set $\{1, 2, 3, 4, 5, 6, 7, 8, 9\}$ and cardinality $9 = n_1 n_2 + n_1$ of
`example317Eval`. -/
theorem activeBreakpointSet_example317Eval :
    activeBreakpointSet example317Eval = {1, 2, 3, 4, 5, 6, 7, 8, 9} ∧
      Set.ncard (activeBreakpointSet example317Eval) = 9 := by
  classical
  let ξ9 : Fin 9 → ℝ := ![1, 2, 3, 4, 5, 6, 7, 8, 9]
  let α9 : Fin 9 → ℝ := ![-1, 1, 1, -3 / 2, 2, 1 / 2, -6, 4, 1 / 4]
  have hx3 : StrictMono (![1, 4, 7] : Fin 3 → ℝ) :=
    strictMono_of_lt_succ fun k ↦ by fin_cases k <;> norm_num
  have hξ9 : StrictMono ξ9 := strictMono_of_lt_succ <| by
    simp only [forall_fin_succ, IsEmpty.forall_iff, and_true, ξ9, Fin.castSucc_zero,
      Fin.castSucc_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]; norm_num
  have hα9 : ∀ k : Fin 9, α9 k ≠ 0 := by
    simp only [forall_fin_succ, IsEmpty.forall_iff, and_true, α9, Matrix.cons_val_zero,
      Matrix.cons_val_succ]; norm_num
  let B₂ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![-1, 3, -6], ![1, -3 / 2, 3 / 4]]
  have hμ : ∀ j : Fin 2, ∀ ν : Fin 4, splineSlope ((0 : Fin 2 → ℝ) j) (B₂ j) ν =
      Matrix.of ![![0, -1, 2, -4], ![0, 1, -1 / 2, 1 / 4]] j ν := by
    simp only [splineSlope_def, Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero,
      forall_fin_succ, IsEmpty.forall_iff, and_true, B₂, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Pi.zero_apply, Fin.val_zero, Fin.val_succ]; norm_num
  have hknot : ∀ j : Fin 2, ∀ ν : Fin 4, twoHiddenZeroKnot ![1, 4, 7] B₂ 0 ![1, -2] j ν =
      Matrix.of ![![0, 2, 5, 8], ![0, 3, 6, 9]] j ν := by
    simp_rw [twoHiddenZeroKnot_def, reluCompZeroKnot_def, hμ]; simp only [splineIntercept_def,
      Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero, forall_fin_succ, IsEmpty.forall_iff,
      and_true, B₂, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero,
      Fin.val_succ]; norm_num
  have hα₁ : twoHiddenSplineAlpha1 ![1, 4, 7] B₂ ![1, 1] 0 ![1, -2] = ![-1, -3 / 2, -6] := by
    ext k; revert k; simp only [twoHiddenSplineAlpha1_def, reluCompOldWeight_def,
      cplSplineEval_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, forall_fin_succ,
      IsEmpty.forall_iff, and_true, B₂, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Pi.zero_apply, relu_eq_max_zero]; norm_num
  have hα₂ : ∀ j : Fin 2, ∀ ν : Fin 4, twoHiddenSplineAlpha2 ![1, 4, 7] B₂ ![1, 1] 0 ![1, -2] j ν =
      Matrix.of ![![0, 1, 2, 4], ![0, 1, 1 / 2, 1 / 4]] j ν := by
    simp_rw [twoHiddenSplineAlpha2_def, reluCompNewWeight_def, ← twoHiddenZeroKnot_def, hknot, hμ]
    simp only [Set.indicator_apply, mem_knotCell_iff, forall_fin_succ, IsEmpty.forall_iff, and_true,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ]
    norm_num
  have heq : example317Eval = cplSplineEval 0 1 ξ9 α9 := by
    ext t; rw [example317Eval_def,
      (twoHiddenNormEval_eq_mo2 0 0 hx3 B₂ ![1, 1] 0 ![1, -2]).1 t, hα₁, cplSplineEval_apply,
      twoHiddenSplineQ1_def, twoHiddenSplineQ0_def]
    simp_rw [hα₂, hknot]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, reluCompIntercept_def,
      ξ9, α9, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.zero_apply,
      relu_eq_max_zero, neg_zero, add_zero]; norm_num; ring
  obtain ⟨hrange, hcard⟩ := activeBreakpointSet_of_cplSplineEval 0 1 hξ9 hα9
  rw [heq]; refine ⟨hrange.trans ?_, hcard⟩
  ext z; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ by subst hk; fin_cases k <;> norm_num [ξ9],
    by rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl); exacts
      [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩, ⟨8, rfl⟩]⟩

/-! ### Example 4.4 and Relaxation of the Logarithmic Width Condition -/

/-- First third-layer pre-activation subnetwork $f_{3,1} \in \mathcal{Y}_{2,2}$. -/
noncomputable def example44Sub1 : ℝ → ℝ := twoHiddenNormEval 7 (-37) ![9, 12]
  (Matrix.of ![![-7, 18], ![5 / 2, -9 / 4]]) ![-3, 6] ![1, -1] ![-3, 6]
theorem example44Sub1_def : example44Sub1 = twoHiddenNormEval 7 (-37) ![9, 12]
    (Matrix.of ![![-7, 18], ![5 / 2, -9 / 4]]) ![-3, 6] ![1, -1] ![-3, 6] := by rfl

/-- Second third-layer pre-activation subnetwork $f_{3,2} \in \mathcal{Y}_{2,2}$. -/
noncomputable def example44Sub2 : ℝ → ℝ := twoHiddenNormEval (-7 / 4) (13 / 2) ![9, 12]
  (Matrix.of ![![-7, 18], ![5 / 2, -9 / 4]]) ![3 / 2, -3 / 4] ![1, -1] ![-3, 6]
theorem example44Sub2_def : example44Sub2 = twoHiddenNormEval (-7 / 4) (13 / 2) ![9, 12]
    (Matrix.of ![![-7, 18], ![5 / 2, -9 / 4]]) ![3 / 2, -3 / 4] ![1, -1] ![-3, 6] := by rfl

/-- Three-hidden-layer network $f_4 \in \mathcal{Y}_{2,2,2}$. -/
noncomputable def example44Eval : ℝ → ℝ := threeHiddenEval 0 0 ![1, 1] ![-9, -12]
  (Matrix.of ![![-7, 18], ![5 / 2, -9 / 4]]) ![1, -1] ![-3, 6]
  (Matrix.of ![![-3, 6], ![3 / 2, -3 / 4]]) ![-1, 1] ![7, -7 / 4] ![-37, 13 / 2]
theorem example44Eval_def : example44Eval = threeHiddenEval 0 0 ![1, 1] ![-9, -12]
    (Matrix.of ![![-7, 18], ![5 / 2, -9 / 4]]) ![1, -1] ![-3, 6]
    (Matrix.of ![![-3, 6], ![3 / 2, -3 / 4]]) ![-1, 1] ![7, -7 / 4] ![-37, 13 / 2] := by rfl

/-- Ordered $15$-knot vector $(1, 2, \dots, 14, 431 / 29)$ of `example44Eval`. -/
noncomputable def example44Knots : Fin 15 → ℝ :=
  ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 431 / 29]
theorem example44Knots_def :
    example44Knots = ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 431 / 29] := by rfl

/-- Truncated-power spline weights $\boldsymbol{\alpha} \in \mathbb{R}^{15}$ of `example44Eval`. -/
noncomputable def example44Weights : Fin 15 → ℝ :=
  ![-1, 1, 3, -2, 1 / 2, -3 / 4, -4, 1 / 4, -21, 18, -9, 27 / 2, 36, 47 / 4, -29]
theorem example44Weights_def : example44Weights =
    ![-1, 1, 3, -2, 1 / 2, -3 / 4, -4, 1 / 4, -21, 18, -9, 27 / 2, 36, 47 / 4, -29] := by rfl

/-- Exact 8-knot CPL spline representations of $f_{3,1}$ and $f_{3,2}$ and their values at
$\{3, 6, 9, 10, 11, 12, 13, 14\}$. -/
theorem example44Sub_splines_and_values :
    let ξ8 : Fin 8 → ℝ := ![3, 6, 9, 10, 11, 12, 13, 14]
    example44Sub1 = cplSplineEval 1 (-1) ξ8 ![-3, 6, 21, -18, 9, -27 / 2, -36, 9 / 2] ∧
    example44Sub2 =
      cplSplineEval (-1) 2 ξ8 ![3 / 2, -3 / 4, -21 / 2, 9, -9 / 8, 27 / 16, 18, -9 / 16] ∧
    (∀ i : Fin 8, example44Sub1 (ξ8 i) = ![2, -4, 8, 33, 40, 56, 117 / 2, 25] i) ∧
    (∀ i : Fin 8,
      example44Sub2 (ξ8 i) = ![-1, 1 / 2, -1 / 4, -11, -51 / 4, -125 / 8, -269 / 16, 0] i) := by
  classical
  intro ξ8; let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-7, 18], ![5 / 2, -9 / 4]]
  have hx2 : StrictMono (![9, 12] : Fin 2 → ℝ) :=
    strictMono_of_lt_succ fun k ↦ by fin_cases k; norm_num
  have hμ : ∀ j : Fin 2, ∀ ν : Fin 3, splineSlope (![1, -1] j) (A₂ j) ν =
      Matrix.of ![![1, -6, 12], ![-1, 3 / 2, -3 / 4]] j ν := by
    simp only [splineSlope_def, Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero,
      forall_fin_succ, IsEmpty.forall_iff, and_true, A₂, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ]; norm_num
  have hknot : ∀ j : Fin 2, ∀ ν : Fin 3, twoHiddenZeroKnot ![9, 12] A₂ ![1, -1] ![-3, 6] j ν =
      Matrix.of ![![3, 10, 13], ![6, 11, 14]] j ν := by
    simp_rw [twoHiddenZeroKnot_def, reluCompZeroKnot_def, hμ]; simp only [splineIntercept_def,
      Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero, forall_fin_succ, IsEmpty.forall_iff,
      and_true, A₂, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero,
      Fin.val_succ]; norm_num
  have hnew : ∀ j : Fin 2, ∀ ν : Fin 3,
      reluCompNewWeight (![1, -1] j) (![-3, 6] j) ![9, 12] (A₂ j) ν =
        Matrix.of ![![1, 6, 12], ![1, 3 / 2, 3 / 4]] j ν := by
    simp_rw [reluCompNewWeight_def, ← twoHiddenZeroKnot_def, hknot, hμ]; simp only [
      Set.indicator_apply, mem_knotCell_iff, forall_fin_succ, IsEmpty.forall_iff, and_true,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ]
    norm_num
  have hold : ∀ j : Fin 2, ∀ k : Fin 2,
      reluCompOldWeight (![1, -1] j) (![-3, 6] j) ![9, 12] (A₂ j) k =
        Matrix.of ![![-7, 0], ![0, -9 / 4]] j k := by
    simp only [reluCompOldWeight_def, cplSplineEval_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      forall_fin_succ, IsEmpty.forall_iff, and_true, A₂, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_succ, relu_eq_max_zero]; norm_num
  have hsub1 :
      example44Sub1 = cplSplineEval 1 (-1) ξ8 ![-3, 6, 21, -18, 9, -27 / 2, -36, 9 / 2] := by
    ext t; rw [example44Sub1_def,
      (twoHiddenNormEval_eq_mo2 7 (-37) hx2 A₂ ![-3, 6] ![1, -1] ![-3, 6]).1 t,
      twoHiddenSplineQ1_def, twoHiddenSplineQ0_def, cplSplineEval_apply]
    simp_rw [twoHiddenSplineAlpha1_def, twoHiddenSplineAlpha2_def, hnew, hold, hknot]
    simp only [reluCompIntercept_def, Fin.sum_univ_succ, Fin.sum_univ_zero, ξ8, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_succ, relu_eq_max_zero, add_zero]; norm_num; ring
  have hsub2 : example44Sub2 =
      cplSplineEval (-1) 2 ξ8 ![3 / 2, -3 / 4, -21 / 2, 9, -9 / 8, 27 / 16, 18, -9 / 16] := by
    ext t; rw [example44Sub2_def,
      (twoHiddenNormEval_eq_mo2 (-7 / 4) (13 / 2) hx2 A₂ ![3 / 2, -3 / 4] ![1, -1] ![-3, 6]).1 t,
      twoHiddenSplineQ1_def, twoHiddenSplineQ0_def, cplSplineEval_apply]
    simp_rw [twoHiddenSplineAlpha1_def, twoHiddenSplineAlpha2_def, hnew, hold, hknot]
    simp only [reluCompIntercept_def, Fin.sum_univ_succ, Fin.sum_univ_zero, ξ8, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_succ, relu_eq_max_zero, add_zero]; norm_num; ring
  refine ⟨hsub1, hsub2, ?_, ?_⟩
  · simp only [hsub1, cplSplineEval_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, forall_fin_succ,
      IsEmpty.forall_iff, and_true, ξ8, Matrix.cons_val_zero, Matrix.cons_val_succ,
      relu_eq_max_zero, add_zero]; norm_num
  · simp only [hsub2, cplSplineEval_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, forall_fin_succ,
      IsEmpty.forall_iff, and_true, ξ8, Matrix.cons_val_zero, Matrix.cons_val_succ,
      relu_eq_max_zero, add_zero]; norm_num

/-- Exact $15$-knot CPL spline representation of `example44Eval`:
$f_4(t) = -t + 2 + \sum_{j=1}^{14} \alpha_j \sigma(t - j) - 29\,\sigma(t - 431 / 29)$. -/
theorem example44Eval_eq_cplSplineEval :
    example44Eval ∈ threeHiddenSpace 2 2 2 ∧
      (∀ t : ℝ, example44Eval t = -relu (example44Sub1 t) + relu (example44Sub2 t)) ∧
      StrictMono example44Knots ∧ (∀ k : Fin 15, example44Weights k ≠ 0) ∧
      example44Eval = cplSplineEval (-1) 2 example44Knots example44Weights := by
  classical
  have hmem : example44Eval ∈ threeHiddenSpace 2 2 2 :=
    mem_threeHiddenSpace_iff.mpr ⟨0, 0, _, _, _, _, _, _, _, _, _, example44Eval_def⟩
  have hdecomp : ∀ t : ℝ, example44Eval t = -relu (example44Sub1 t) + relu (example44Sub2 t) := by
    intro t; rw [example44Eval_def, threeHiddenEval_apply, example44Sub1_def, example44Sub2_def,
      twoHiddenNormEval_apply, twoHiddenNormEval_apply]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_succ, zero_mul, add_zero, zero_add, one_mul, neg_one_mul]
    rw [show t + -9 = t - 9 by ring, show t + -12 = t - 12 by ring]
    congr 1; · congr 2; ring
    · congr 1; ring
  have hx15 : StrictMono example44Knots := strictMono_of_lt_succ <| by
    simp only [forall_fin_succ, IsEmpty.forall_iff, and_true, example44Knots_def, Fin.castSucc_zero,
      Fin.castSucc_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]; norm_num
  have hw15 : ∀ k : Fin 15, example44Weights k ≠ 0 := by
    simp only [forall_fin_succ, IsEmpty.forall_iff, and_true, example44Weights_def,
      Matrix.cons_val_zero, Matrix.cons_val_succ]; norm_num
  obtain ⟨hsub1, hsub2, _, _⟩ := example44Sub_splines_and_values
  let ξ8 : Fin 8 → ℝ := ![3, 6, 9, 10, 11, 12, 13, 14]
  let α_mat : Matrix (Fin 2) (Fin 8) ℝ := Matrix.of ![![-3, 6, 21, -18, 9, -27 / 2, -36, 9 / 2],
    ![3 / 2, -3 / 4, -21 / 2, 9, -9 / 8, 27 / 16, 18, -9 / 16]]
  have hξ8 : StrictMono ξ8 := strictMono_of_lt_succ <| by
    simp only [forall_fin_succ, IsEmpty.forall_iff, and_true, ξ8, Fin.castSucc_zero,
      Fin.castSucc_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]; norm_num
  have hμ8 : ∀ j : Fin 2, ∀ ν : Fin 9, splineSlope (![1, -1] j) (α_mat j) ν =
      Matrix.of ![![1, -2, 4, 25, 7, 16, 5 / 2, -67 / 2, -29],
        ![-1, 1 / 2, -1 / 4, -43 / 4, -7 / 4, -23 / 8, -19 / 16, 269 / 16, 65 / 4]] j ν := by
    simp only [splineSlope_def, Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero,
      forall_fin_succ, IsEmpty.forall_iff, and_true, α_mat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ]; norm_num
  have hη8 : ∀ j : Fin 2, ∀ ν : Fin 9, splineIntercept (![-1, 2] j) ξ8 (α_mat j) ν =
      Matrix.of ![![-1, 8, -28, -217, -37, -136, 26, 494, 431],
        ![2, -5 / 2, 2, 193 / 2, 13 / 2, 151 / 8, -11 / 8, -1883 / 8, -455 / 2]] j ν := by
    simp only [splineIntercept_def, Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero,
      forall_fin_succ, IsEmpty.forall_iff, and_true, ξ8, α_mat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ]; norm_num
  have hknot8 : ∀ j : Fin 2, ∀ ν : Fin 9, twoHiddenZeroKnot ξ8 α_mat ![1, -1] ![-1, 2] j ν =
      Matrix.of ![![1, 4, 7, 217 / 25, 37 / 7, 17 / 2, -52 / 5, 988 / 67, 431 / 29],
        ![2, 5, 8, 386 / 43, 26 / 7, 151 / 23, -22 / 19, 14, 14]] j ν := by
    simp_rw [twoHiddenZeroKnot_def, reluCompZeroKnot_def, hμ8, hη8]; simp only [forall_fin_succ,
      IsEmpty.forall_iff, and_true, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
  have hα₁_8 : twoHiddenSplineAlpha1 ξ8 α_mat ![-1, 1] ![1, -1] ![-1, 2] =
      ![3, -3 / 4, -21, 18, -9, 27 / 2, 36, 47 / 4] := by
    ext ℓ; revert ℓ; simp_rw [twoHiddenSplineAlpha1_def, reluCompOldWeight_def, hμ8]
    simp only [cplSplineEval_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, forall_fin_succ,
      IsEmpty.forall_iff, and_true, ξ8, α_mat, Fin.castSucc_zero, Fin.castSucc_succ,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, relu_eq_max_zero]; norm_num
  have hα₂_8 : ∀ j : Fin 2, ∀ ν : Fin 9,
      twoHiddenSplineAlpha2 ξ8 α_mat ![-1, 1] ![1, -1] ![-1, 2] j ν =
        Matrix.of ![![-1, -2, -4, 0, 0, 0, 0, 0, -29],
          ![1, 1 / 2, 1 / 4, 0, 0, 0, 0, 0, 0]] j ν := by
    simp_rw [twoHiddenSplineAlpha2_def, reluCompNewWeight_def, ← twoHiddenZeroKnot_def, hknot8,
      hμ8]
    simp only [Set.indicator_apply, mem_knotCell_iff, forall_fin_succ, IsEmpty.forall_iff, and_true,
      ξ8, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ]
    norm_num
  refine ⟨hmem, hdecomp, hx15, hw15, ?_⟩; ext t
  have hstep := (deepSplineStep_eq_corLL 0 0 ![-1, 1] hξ8 ![1, -1] ![-1, 2] α_mat).1 t
  have hlhs : example44Eval t = 0 * t + 0 + ∑ j : Fin 2, ![-1, 1] j *
      relu (cplSplineEval (![1, -1] j) (![-1, 2] j) ξ8 (α_mat j) t) := by
    rw [hdecomp t, hsub1, hsub2]; simp only [Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, α_mat, ξ8]; norm_num
  rw [hlhs, hstep, twoHiddenSplineQ1_def, twoHiddenSplineQ0_def, hα₁_8, cplSplineEval_apply]
  simp_rw [hα₂_8, hknot8]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, reluCompIntercept_def,
    ξ8, example44Knots_def, example44Weights_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_succ, relu_eq_max_zero, add_zero]; norm_num; ring

/-- `example44Eval` has all $14$ prescribed integer knots $\{1, \dots, 14\}$ plus $431 / 29$
(`Set.ncard = 15`), while $n_3 = 2 < 3 = \log_2(2 + (2 + 1) \cdot 2)$. -/
theorem activeBreakpointSet_example44Eval :
    activeBreakpointSet example44Eval = Set.range example44Knots ∧
      Set.range (fun k : Fin 14 ↦ (k.val + 1 : ℝ)) ⊆ activeBreakpointSet example44Eval ∧
      (431 / 29 : ℝ) ∈ activeBreakpointSet example44Eval ∧
      Set.ncard (activeBreakpointSet example44Eval) = 15 ∧
      Real.logb 2 (2 + (2 + 1) * 2 : ℝ) = 3 ∧
      (2 : ℝ) < Real.logb 2 (2 + (2 + 1) * 2 : ℝ) := by
  obtain ⟨_, _, hx15, hw15, heq⟩ := example44Eval_eq_cplSplineEval
  obtain ⟨hrange, hcard⟩ := activeBreakpointSet_of_cplSplineEval (-1) 2 hx15 hw15
  have hset : activeBreakpointSet example44Eval = Set.range example44Knots := heq ▸ hrange
  have hlog : Real.logb 2 (2 + (2 + 1) * 2 : ℝ) = 3 := by
    rw [show (2 + (2 + 1) * 2 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]; norm_num
  have h14 : ∀ k : Fin 14, example44Knots k.castSucc = (k.val + 1 : ℝ) := by
    simp only [forall_fin_succ, IsEmpty.forall_iff, and_true, example44Knots_def, Fin.castSucc_zero,
      Fin.castSucc_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
      Nat.cast_add, Nat.cast_one, Nat.cast_zero]; norm_num
  exact ⟨hset, fun z ⟨k, hk⟩ ↦ hk ▸ hset ▸ ⟨k.castSucc, h14 k⟩,
    hset ▸ ⟨Fin.last 14, by simp [example44Knots_def]⟩, heq ▸ hcard, hlog, by linarith⟩

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

/-- Joint intended-domain instantiation of `exists_threeHiddenSpace_of_prescribed_breakpoints` on
$(n_1, n_2, n_3) = (1, 2, 3)$ with $\log_2 5 \le 3$ and $N = 14$ knots $\{1, \dots, 14\}$. -/
theorem exists_threeHiddenSpace_1_2_3_fourteen_knots :
    Real.logb 2 ((1 : ℕ) + ((1 : ℕ) + 1) * (2 : ℕ) : ℝ) ≤ (3 : ℕ) ∧
      ∃ f₄ ∈ threeHiddenSpace 1 2 3, TauCeti.IsPiecewiseAffineOn f₄ Set.univ ∧
        Set.range (fun k : Fin 14 ↦ (k.val + 1 : ℝ)) ⊆ activeBreakpointSet f₄ ∧
        14 ≤ Set.ncard (activeBreakpointSet f₄) ∧
        Set.ncard (activeBreakpointSet f₄) ≤ 23 := by
  have hlog : Real.logb 2 ((1 : ℕ) + ((1 : ℕ) + 1) * (2 : ℕ) : ℝ) ≤ (3 : ℕ) := by
    calc Real.logb 2 ((1 : ℕ) + ((1 : ℕ) + 1) * (2 : ℕ) : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ (3 : ℕ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
      _ = 3 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]; norm_num
  let x14 : Fin (2 * 3 + 1 * 2 + 1 + 2 + 3) → ℝ := fun k ↦ (k.val + 1 : ℝ)
  have hx14 : StrictMono x14 := fun i j hij ↦ by
    change (i.val : ℝ) + 1 < (j.val : ℝ) + 1
    exact_mod_cast Nat.add_lt_add_right (show i.val < j.val from hij) 1
  obtain ⟨f₄, hf₄_mem, hsub⟩ :=
    exists_threeHiddenSpace_of_prescribed_breakpoints le_rfl le_rfl hlog hx14
  have hf₄_deep : f₄ ∈ deepSpace ![1, 2, 3] := by rwa [deepSpace_three]
  obtain ⟨hpwa, hmax⟩ :=
    isPiecewiseAffineOn_and_breakpoints_of_mem_deepSpace (by decide : 1 ≤ 3) hf₄_deep
  have hfin : (activeBreakpointSet f₄).Finite :=
    (natCard_activeBreakpointSet_le_of_mem_cplSplineSpace
      (deepSpace_subset_cplSplineSpace (by decide : 1 ≤ 3) ![1, 2, 3] hf₄_deep)).1
  have h14 : 14 ≤ Set.ncard (activeBreakpointSet f₄) :=
    (by rw [Set.ncard_range_of_injective hx14.injective, Nat.card_fin] :
      Set.ncard (Set.range x14) = 14) ▸ Set.ncard_le_ncard hsub hfin
  exact ⟨hlog, f₄, hf₄_mem, hpwa, hsub, h14, (by decide : maxSplineKnots ![1, 2, 3] = 23) ▸ hmax⟩

private lemma eval_net222 (net : SourceReLUNetwork ![2, 2, 2]) (c₄ b₄ : ℝ) (A₁ b₁ : Fin 2 → ℝ)
    (A₂ : Matrix (Fin 2) (Fin 2) ℝ) (c₂ b₂ : Fin 2 → ℝ) (A₃ : Matrix (Fin 2) (Fin 2) ℝ)
    (A₄ c₃ b₃ : Fin 2 → ℝ)
    (hw0 : ∀ r : Fin 2, net.weight 0 (r.cast (netWidth_hidden ![2, 2, 2] 0).symm)
      ((0 : Fin 1).cast (netWidth_zero ![2, 2, 2]).symm) = A₁ r)
    (hb0 : ∀ r : Fin 2, net.bias 0 (r.cast (netWidth_hidden ![2, 2, 2] 0).symm) = b₁ r)
    (hw1 : ∀ (j : Fin (![2, 2, 2] 1)) (k : Fin (![2, 2, 2] 0)), net.weight (0 : Fin 3).succ
      (j.cast (netWidth_hidden ![2, 2, 2] 1).symm)
      (k.cast (netWidth_hidden ![2, 2, 2] 0).symm) = A₂ j k)
    (hs0 : ∀ j : Fin 2, net.source 0 (j.cast (netWidth_hidden ![2, 2, 2] 1).symm) = c₂ j)
    (hb1 : ∀ j : Fin 2, net.bias (0 : Fin 3).succ (j.cast (netWidth_hidden ![2, 2, 2] 1).symm) =
      b₂ j)
    (hw2 : ∀ (r : Fin (![2, 2, 2] 2)) (j : Fin (![2, 2, 2] 1)), net.weight (1 : Fin 3).succ
      (r.cast (netWidth_hidden ![2, 2, 2] 2).symm)
      (j.cast (netWidth_hidden ![2, 2, 2] 1).symm) = A₃ r j)
    (hs1 : ∀ r : Fin 2, net.source 1 (r.cast (netWidth_hidden ![2, 2, 2] 2).symm) = c₃ r)
    (hb2 : ∀ r : Fin 2, net.bias (1 : Fin 3).succ (r.cast (netWidth_hidden ![2, 2, 2] 2).symm) =
      b₃ r)
    (hw3 : ∀ r : Fin (![2, 2, 2] 2), net.weight (2 : Fin 3).succ
      ((0 : Fin 1).cast (netWidth_last ![2, 2, 2]).symm)
      (r.cast (netWidth_hidden ![2, 2, 2] 2).symm) = A₄ r)
    (hs2 : net.source 2 ((0 : Fin 1).cast (netWidth_last ![2, 2, 2]).symm) = c₄)
    (hb3 : net.bias (2 : Fin 3).succ ((0 : Fin 1).cast (netWidth_last ![2, 2, 2]).symm) = b₄) :
    net.eval = threeHiddenEval c₄ b₄ A₁ b₁ A₂ c₂ b₂ A₃ A₄ c₃ b₃ := by
  let z₄ : Fin (netWidth ![2, 2, 2] (Fin.last 4)) := (0 : Fin 1).cast (netWidth_last _).symm
  ext t; rw [SourceReLUNetwork.eval_def, threeHiddenEval_apply]
  change net.preActivation t (2 : Fin 3).succ.succ z₄ = _; rw [net.preActivation_succ_succ_apply]
  have hp1 : ∀ k : Fin 2, net.preActivation t (0 : Fin 4).succ (k.cast (netWidth_hidden _ 0).symm)
      = A₁ k * t + b₁ k := fun k ↦ by rw [net.preActivation_first_apply, hw0, hb0]
  have hp2 : ∀ j : Fin 2, net.preActivation t (0 : Fin 3).succ.succ
      (j.cast (netWidth_hidden _ 1).symm) = (∑ k : Fin 2, A₂ j k * relu (A₁ k * t + b₁ k)) +
        c₂ j * t + b₂ j := fun j ↦ by
    rw [net.preActivation_succ_succ_apply, hs0, hb1]; congr 2
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hw1 j k]; exact congrArg (A₂ j k * relu ·) (hp1 k)
  have hp3 : ∀ r : Fin 2, net.preActivation t (1 : Fin 3).succ.succ
      (r.cast (netWidth_hidden _ 2).symm) = (∑ j : Fin 2, A₃ r j * relu ((∑ k : Fin 2,
        A₂ j k * relu (A₁ k * t + b₁ k)) + c₂ j * t + b₂ j)) + c₃ r * t + b₃ r := fun r ↦ by
    rw [net.preActivation_succ_succ_apply, hs1, hb2]; congr 2
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hw2 r j]; exact congrArg (A₃ r j * relu ·) (hp2 j)
  have hsum : (∑ r : Fin (![2, 2, 2] 2), net.weight (2 : Fin 3).succ z₄
      (r.cast (netWidth_hidden _ 2).symm) * relu (net.preActivation t (2 : Fin 3).castSucc.succ
        (r.cast (netWidth_hidden _ 2).symm))) = ∑ r : Fin 2, A₄ r * relu ((∑ j : Fin 2,
      A₃ r j * relu ((∑ k : Fin 2, A₂ j k * relu (A₁ k * t + b₁ k)) + c₂ j * t + b₂ j)) +
        c₃ r * t + b₃ r) := Finset.sum_congr rfl fun r _ ↦ by
    rw [hw3 r]; exact congrArg (A₄ r * relu ·) (hp3 r)
  rw [hs2, hb3, hsum]; ring

/-- Explicit zero-source-channel three-hidden-layer network in `SourceReLUNetwork ![2, 2, 2]`
($m = 3$) realizing a three-knot CPL spline. -/
noncomputable def zeroSourceThreeLayerNet : SourceReLUNetwork ![2, 2, 2] where
  weight i := match i with
    | ⟨0, _⟩ => Matrix.of fun r _ ↦ (![1, 1] : Fin 2 → ℝ) (r.cast (netWidth_hidden _ 0))
    | ⟨1, _⟩ => Matrix.of fun r c ↦ (Matrix.of ![![1, -1], ![1, -1]])
        (r.cast (netWidth_hidden _ 1)) (c.cast (netWidth_hidden _ 0))
    | ⟨2, _⟩ => Matrix.of fun r c ↦ (Matrix.of ![![1, -2], ![1, 1]])
        (r.cast (netWidth_hidden _ 2)) (c.cast (netWidth_hidden _ 1))
    | ⟨3, _⟩ => Matrix.of fun _ c ↦ (![1, 1] : Fin 2 → ℝ) (c.cast (netWidth_hidden _ 2))
  bias i := match i with
    | ⟨0, _⟩ => fun r ↦ (![0, -2] : Fin 2 → ℝ) (r.cast (netWidth_hidden _ 0))
    | ⟨1, _⟩ => fun r ↦ (![0, -1] : Fin 2 → ℝ) (r.cast (netWidth_hidden _ 1))
    | ⟨2, _⟩ => fun _ ↦ 0 | ⟨3, _⟩ => fun _ ↦ 0
  source := 0

theorem zeroSourceThreeLayerNet_def : zeroSourceThreeLayerNet =
    ⟨zeroSourceThreeLayerNet.weight, zeroSourceThreeLayerNet.bias, 0⟩ := by rfl

theorem zeroSourceThreeLayerNet_source_def : zeroSourceThreeLayerNet.source = 0 := by rfl

/-- Explicit nonzero-source-channel three-hidden-layer network in `SourceReLUNetwork ![2, 2, 2]`
($m = 3$) realizing `example44Eval` with $15$ active breakpoints. -/
noncomputable def example44SourceNet : SourceReLUNetwork ![2, 2, 2] where
  weight i := match i with
    | ⟨0, _⟩ => Matrix.of fun r _ ↦ (![1, 1] : Fin 2 → ℝ) (r.cast (netWidth_hidden _ 0))
    | ⟨1, _⟩ => Matrix.of fun r c ↦ (Matrix.of ![![-7, 18], ![5 / 2, -9 / 4]])
        (r.cast (netWidth_hidden _ 1)) (c.cast (netWidth_hidden _ 0))
    | ⟨2, _⟩ => Matrix.of fun r c ↦ (Matrix.of ![![-3, 6], ![3 / 2, -3 / 4]])
        (r.cast (netWidth_hidden _ 2)) (c.cast (netWidth_hidden _ 1))
    | ⟨3, _⟩ => Matrix.of fun _ c ↦ (![-1, 1] : Fin 2 → ℝ) (c.cast (netWidth_hidden _ 2))
  bias i := match i with
    | ⟨0, _⟩ => fun r ↦ (![-9, -12] : Fin 2 → ℝ) (r.cast (netWidth_hidden _ 0))
    | ⟨1, _⟩ => fun r ↦ (![-3, 6] : Fin 2 → ℝ) (r.cast (netWidth_hidden _ 1))
    | ⟨2, _⟩ => fun r ↦ (![-37, 13 / 2] : Fin 2 → ℝ) (r.cast (netWidth_hidden _ 2))
    | ⟨3, _⟩ => fun _ ↦ 0
  source j := match j with
    | ⟨0, _⟩ => fun r ↦ (![1, -1] : Fin 2 → ℝ) (r.cast (netWidth_hidden _ 1))
    | ⟨1, _⟩ => fun r ↦ (![7, -7 / 4] : Fin 2 → ℝ) (r.cast (netWidth_hidden _ 2))
    | ⟨2, _⟩ => fun _ ↦ 0

theorem example44SourceNet_source_def : example44SourceNet.source = fun j ↦ match j with
    | ⟨0, _⟩ => fun r ↦ (![1, -1] : Fin 2 → ℝ) (r.cast (netWidth_hidden _ 1))
    | ⟨1, _⟩ => fun r ↦ (![7, -7 / 4] : Fin 2 → ℝ) (r.cast (netWidth_hidden _ 2))
    | ⟨2, _⟩ => fun _ ↦ 0 := by rfl

/-- Joint non-vacuity verification on `SourceReLUNetwork ![2, 2, 2]` ($m = 3$): verifies
`SourceReLUNetwork.eval_zeroSource_eq_mlpRealize`, `deepSpace_subset_cplSplineSpace`, and
`deepSpace_eq_normalizedDeepSpace` on both `zeroSourceThreeLayerNet` ($3$ active breakpoints) and
`example44SourceNet` ($15$ active breakpoints). -/
theorem sourceReLUNetwork_three_layer_nonvacuity :
    zeroSourceThreeLayerNet.source = 0 ∧
      (∀ t : ℝ, zeroSourceThreeLayerNet.eval t = (reluMLPSpec ![2, 2, 2]).realize
        (fun i ↦ (zeroSourceThreeLayerNet.weight i, zeroSourceThreeLayerNet.bias i))
        (fun _ ↦ t) ((0 : Fin 1).cast (netWidth_last ![2, 2, 2]).symm)) ∧
      zeroSourceThreeLayerNet.eval ∈ cplSplineSpace (maxSplineKnots ![2, 2, 2]) ∧
      TauCeti.IsPiecewiseAffineOn zeroSourceThreeLayerNet.eval Set.univ ∧
      Set.ncard (activeBreakpointSet zeroSourceThreeLayerNet.eval) = 3 ∧
      (∃ netNorm : SourceReLUNetwork ![2, 2, 2],
        netNorm.IsNormalized ∧ netNorm.eval = zeroSourceThreeLayerNet.eval) ∧
      example44SourceNet.source ≠ 0 ∧ example44SourceNet.eval = example44Eval ∧
      example44SourceNet.eval ∈ cplSplineSpace (maxSplineKnots ![2, 2, 2]) ∧
      Set.ncard (activeBreakpointSet example44SourceNet.eval) = 15 ∧
      (∃ netNorm : SourceReLUNetwork ![2, 2, 2],
        netNorm.IsNormalized ∧ netNorm.eval = example44SourceNet.eval) := by
  have hsrc0 : zeroSourceThreeLayerNet.source = 0 := rfl
  have hmlp : ∀ t : ℝ, zeroSourceThreeLayerNet.eval t = (reluMLPSpec ![2, 2, 2]).realize
      (fun i ↦ (zeroSourceThreeLayerNet.weight i, zeroSourceThreeLayerNet.bias i))
      (fun _ ↦ t) ((0 : Fin 1).cast (netWidth_last ![2, 2, 2]).symm) :=
    zeroSourceThreeLayerNet.eval_zeroSource_eq_mlpRealize (by decide : 1 ≤ 3) hsrc0
  have hmem_z : zeroSourceThreeLayerNet.eval ∈ deepSpace ![2, 2, 2] :=
    mem_deepSpace_iff.mpr ⟨zeroSourceThreeLayerNet, rfl⟩
  have heval_z : zeroSourceThreeLayerNet.eval = cplSplineEval 0 0 ![0, 1, 2] ![2, -1, -1] := by
    have hraw : zeroSourceThreeLayerNet.eval = threeHiddenEval 0 0 ![1, 1] ![0, -2]
        (Matrix.of ![![1, -1], ![1, -1]]) 0 ![0, -1]
        (Matrix.of ![![1, -2], ![1, 1]]) ![1, 1] 0 ![0, 0] :=
      eval_net222 zeroSourceThreeLayerNet 0 0 ![1, 1] ![0, -2] (Matrix.of ![![1, -1], ![1, -1]])
        0 ![0, -1] (Matrix.of ![![1, -2], ![1, 1]]) ![1, 1] 0 ![0, 0] (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
        (fun r ↦ by fin_cases r <;> rfl) (fun _ ↦ rfl) rfl rfl
    rw [hraw]; ext t; rw [threeHiddenEval_apply, cplSplineEval_apply]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Pi.zero_apply, zero_mul, add_zero, zero_add, one_mul, neg_one_mul,
      sub_zero]; rw [show t + -2 = t - 2 by ring]
    rcases le_total t 0 with h0 | h0
    · rw [relu_of_nonpos h0, relu_of_nonpos (by linarith : t - 1 ≤ 0),
        relu_of_nonpos (by linarith : t - 2 ≤ 0)]; norm_num [relu_eq_max_zero]
    · rcases le_total t 1 with h1 | h1
      · rw [relu_of_nonneg h0, relu_of_nonpos (by linarith : t - 1 ≤ 0),
          relu_of_nonpos (by linarith : t - 2 ≤ 0), neg_zero, add_zero, relu_of_nonneg h0,
          relu_of_nonpos (by linarith : t + -1 ≤ 0), mul_zero, add_zero, relu_of_nonneg h0]; ring
      · rcases le_total t 2 with h2 | h2
        · rw [relu_of_nonneg h0, relu_of_nonneg (by linarith : 0 ≤ t - 1),
            relu_of_nonpos (by linarith : t - 2 ≤ 0), neg_zero, add_zero, relu_of_nonneg h0,
            relu_of_nonneg (by linarith : 0 ≤ t + -1),
            relu_of_nonneg (by linarith : 0 ≤ t + -2 * (t + -1)),
            relu_of_nonneg (by linarith : 0 ≤ t + (t + -1))]; ring
        · rw [relu_of_nonneg h0, relu_of_nonneg (by linarith : 0 ≤ t - 1),
            relu_of_nonneg (by linarith : 0 ≤ t - 2), show t + -(t - 2) = 2 by ring]
          norm_num [relu_eq_max_zero]; ring
  have hcard_z : Set.ncard (activeBreakpointSet zeroSourceThreeLayerNet.eval) = 3 := by
    rw [heval_z]; exact (activeBreakpointSet_of_cplSplineEval 0 0
      (strictMono_of_lt_succ fun k ↦ by fin_cases k <;> norm_num)
      (fun k ↦ by fin_cases k <;> norm_num)).2
  have hsrc44_ne : example44SourceNet.source ≠ 0 := fun h ↦ by
    have h00 : example44SourceNet.source 0
        ((0 : Fin 2).cast (netWidth_hidden ![2, 2, 2] 0).symm) = 0 := by rw [h]; rfl
    change (1 : ℝ) = 0 at h00; norm_num at h00
  have heval44 : example44SourceNet.eval = example44Eval := by
    rw [example44Eval_def]; exact eval_net222 example44SourceNet 0 0 ![1, 1] ![-9, -12]
      (Matrix.of ![![-7, 18], ![5 / 2, -9 / 4]]) ![1, -1] ![-3, 6]
      (Matrix.of ![![-3, 6], ![3 / 2, -3 / 4]]) ![-1, 1] ![7, -7 / 4] ![-37, 13 / 2] (fun _ ↦ rfl)
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl
  have hmem44 : example44SourceNet.eval ∈ deepSpace ![2, 2, 2] :=
    mem_deepSpace_iff.mpr ⟨example44SourceNet, rfl⟩
  exact ⟨hsrc0, hmlp, deepSpace_subset_cplSplineSpace (by decide : 1 ≤ 3) ![2, 2, 2] hmem_z,
    (isPiecewiseAffineOn_and_breakpoints_of_mem_deepSpace (by decide : 1 ≤ 3) hmem_z).1,
    hcard_z, (Set.ext_iff.mp (deepSpace_eq_normalizedDeepSpace (by decide : 1 ≤ 3) ![2, 2, 2]) _).mp
      hmem_z, hsrc44_ne, heval44,
    deepSpace_subset_cplSplineSpace (by decide : 1 ≤ 3) ![2, 2, 2] hmem44,
    by rw [heval44]; exact activeBreakpointSet_example44Eval.2.2.2.1,
    (Set.ext_iff.mp (deepSpace_eq_normalizedDeepSpace (by decide : 1 ≤ 3) ![2, 2, 2]) _).mp
      hmem44⟩

end Papers.arxiv_2207_14609
