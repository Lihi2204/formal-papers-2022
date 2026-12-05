module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andres Gomez, Weijun Xie, "A note on
   quadratic constraints with indicator variables: Convex hull description and perspective
   relaxation", arXiv:2209.01433, https://arxiv.org/abs/2209.01433. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01433.RobustCounterpart

/-!
# Section 6 Portfolio Uncertainty Comparisons and Budgeted-Uncertainty LP

Formalizes Section 6 of Gómez and Xie (`arXiv:2209.01433`), covering the portfolio simplex,
ellipsoidal uncertainty SOCP reformulation, budgeted uncertainty LP duality discrepancy and repair,
and explicit counterexamples for the printed budgeted-uncertainty LP objective.

## Main declarations

- **Portfolio simplex**:
  `portfolioSimplex`, `convex_portfolioSimplex`, `inner_nonneg_of_mem_portfolioSimplex`,
  `abs_eq_self_of_mem_portfolioSimplex`.
- **Ellipsoidal uncertainty SOCP**:
  `ellipsoidUncertaintyInnerSet`, `discreteUncertainty_mem_ellipsoidUncertainty`,
  `isGreatest_ellipsoidUncertaintyInnerSet`.
- **Budgeted uncertainty LP reformulation (discrepancy and repair)**:
  `budgetedUncertaintyInnerSet`, `discreteUncertainty_mem_budgetedUncertainty`,
  `budgetedLPFeasibleSet`, `budgetedLPObjCorrected`, `budgetedLPObjPrinted`,
  `budgetedUncertainty_fiber_eq_correctedLP`, `budgetedUncertainty_eq_correctedLP`,
  `budgetedLP_printed_counterexample`, `budgetedLP_printed_underestimation_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2209.01433`):
  Section 6 (`\S\ref{sec:computations}`, lines 392–439; budgeted-uncertainty LP display at
  `main.tex:406-410`).

## Formalization notes

- **Discrepancy and repair in the Section 6 budgeted-uncertainty LP**
  (`main.tex:406-410`, `arXiv:2209.01433`): the printed LP dual
  objective writes $\tilde{\bm{a}}'\bm{y} + b \mu + \sum_{i=1}^n t_i$ (`budgetedLPObjPrinted`),
  using $b$ rather than the cardinality budget $k$ as the coefficient of the dual threshold
  variable $\mu$. Replacing $b \mu$ with $k \mu$ (`budgetedLPObjCorrected`) yields the exact LP
  dual of the inner maximization over `budgetedUncertaintyInnerSet d b k`, established at the
  fixed-$\bm{y}$ fiber level in `budgetedUncertainty_fiber_eq_correctedLP` and at the outer
  optimization level in `budgetedUncertainty_eq_correctedLP`. Moreover,
  `budgetedLP_printed_counterexample` ($b = 4, k = 1$) and
  `budgetedLP_printed_underestimation_counterexample` ($b = 1, k = 2$) verify on the $n = 2$
  portfolio simplex that the printed $b \mu$ objective can both strictly overestimate and strictly
  underestimate the true budgeted-uncertainty problem.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2209_01433

open scoped InnerProductSpace BigOperators

/-! ### Portfolio simplex -/

/-- The portfolio simplex $Y = \{\bm{y} \in \mathbb{R}^n : \bm{y} \ge 0,\; \sum_i y_i = 1\}$. -/
def portfolioSimplex (n : ℕ) : Set (Euc n) :=
  {y | (∀ i : Fin n, 0 ≤ y i) ∧ ∑ i : Fin n, y i = 1}

lemma portfolioSimplex_def (n : ℕ) :
    portfolioSimplex n = {y : Euc n | (∀ i : Fin n, 0 ≤ y i) ∧ ∑ i : Fin n, y i = 1} := by rfl

@[simp, grind =]
lemma mem_portfolioSimplex_iff {n : ℕ} {y : Euc n} :
    y ∈ portfolioSimplex n ↔ (∀ i : Fin n, 0 ≤ y i) ∧ ∑ i : Fin n, y i = 1 := by rfl

/-- Convexity of the portfolio simplex. -/
theorem convex_portfolioSimplex (n : ℕ) : Convex ℝ (portfolioSimplex n) := by
  intro x hx y hy a b ha hb hab
  rw [mem_portfolioSimplex_iff] at hx hy ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2, hy.2]
  linarith

/-- If $\tilde{\bm{a}} \ge 0$ entrywise, then $\tilde{\bm{a}}'\bm{y} \ge 0$ for every $\bm{y}$ in
the portfolio simplex. -/
theorem inner_nonneg_of_mem_portfolioSimplex {n : ℕ} {aTilde y : Euc n}
    (ha : ∀ i : Fin n, 0 ≤ aTilde i) (hy : y ∈ portfolioSimplex n) :
    0 ≤ ⟪aTilde, y⟫_ℝ := by
  rw [inner_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) ((mem_portfolioSimplex_iff.mp hy).1 i)

/-- On the portfolio simplex, $|y_i| = y_i$ for every coordinate $i$. -/
theorem abs_eq_self_of_mem_portfolioSimplex {n : ℕ} {y : Euc n}
    (hy : y ∈ portfolioSimplex n) (i : Fin n) : |y i| = y i :=
  abs_of_nonneg ((mem_portfolioSimplex_iff.mp hy).1 i)

/-! ### Ellipsoidal uncertainty -/

/-- Ellipsoidal uncertainty inner set $\{\bm{x} \in \mathbb{R}^n : \sum_i (d_i x_i)^2 \le b\}$. -/
def ellipsoidUncertaintyInnerSet {n : ℕ} (d : Euc n) (b : ℝ) : Set (Euc n) :=
  {x | ∑ i : Fin n, (d i * x i) ^ 2 ≤ b}

lemma ellipsoidUncertaintyInnerSet_def {n : ℕ} (d : Euc n) (b : ℝ) :
    ellipsoidUncertaintyInnerSet d b = {x : Euc n | ∑ i : Fin n, (d i * x i) ^ 2 ≤ b} := by rfl

@[simp, grind =]
lemma mem_ellipsoidUncertaintyInnerSet_iff {n : ℕ} {d : Euc n} {b : ℝ} {x : Euc n} :
    x ∈ ellipsoidUncertaintyInnerSet d b ↔ ∑ i : Fin n, (d i * x i) ^ 2 ≤ b := by rfl

/-- Conservative inclusion: every perturbation $\bm{a} - \tilde{\bm{a}}$ from
`discreteUncertaintySet` lies in `ellipsoidUncertaintyInnerSet d b`. -/
theorem discreteUncertainty_mem_ellipsoidUncertainty {n : ℕ} {aTilde d a : Euc n} {b : ℝ} {k : ℕ}
    (ha : a ∈ discreteUncertaintySet aTilde d b k) :
    a - aTilde ∈ ellipsoidUncertaintyInnerSet d b := by
  rcases mem_discreteUncertaintySet_iff.mp ha with ⟨x, -, -, rfl, hquad, -, -⟩
  rw [mem_ellipsoidUncertaintyInnerSet_iff]
  simpa [add_sub_cancel_left] using hquad

/-- Closed-form maximum of $\bm{x}'\bm{y}$ over the ellipsoidal uncertainty set:
$\max_{\sum_i (d_i x_i)^2 \le b} \bm{x}'\bm{y} = \sqrt{b} \sqrt{\sum_i (y_i / d_i)^2}$. -/
theorem isGreatest_ellipsoidUncertaintyInnerSet {n : ℕ} {d y : Euc n} {b : ℝ}
    (hd : ∀ i : Fin n, d i ≠ 0) (hb : 0 ≤ b) :
    IsGreatest ((fun x : Euc n ↦ ⟪x, y⟫_ℝ) '' ellipsoidUncertaintyInnerSet d b)
      (Real.sqrt b * Real.sqrt (∑ i : Fin n, (y i / d i) ^ 2)) := by
  set S : ℝ := ∑ i : Fin n, (y i / d i) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨?_, ?_⟩
  · by_cases hS0 : S = 0
    · refine ⟨0, ?_, ?_⟩
      · rw [mem_ellipsoidUncertaintyInnerSet_iff]
        simpa using hb
      · simp [hS0]
    · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
      let c : ℝ := Real.sqrt (b / S)
      let xStar : Euc n := WithLp.toLp 2 (fun i : Fin n ↦ c * (y i / (d i) ^ 2))
      refine ⟨xStar, ?_, ?_⟩
      · rw [mem_ellipsoidUncertaintyInnerSet_iff]
        have hterm : ∀ i : Fin n, (d i * xStar i) ^ 2 = (b / S) * (y i / d i) ^ 2 := by
          intro i
          change (d i * (c * (y i / (d i) ^ 2))) ^ 2 = _
          have hc2 : c ^ 2 = b / S := Real.sq_sqrt (div_nonneg hb hS_nn)
          calc (d i * (c * (y i / (d i) ^ 2))) ^ 2
              = c ^ 2 * (y i / d i) ^ 2 := by field_simp [hd i]
            _ = (b / S) * (y i / d i) ^ 2 := by rw [hc2]
        simp_rw [hterm, ← Finset.mul_sum]
        exact (div_mul_cancel₀ b hS0).le
      · dsimp only
        rw [inner_eq_sum]
        have hterm : ∀ i : Fin n, xStar i * y i = c * (y i / d i) ^ 2 := by
          intro i
          change (c * (y i / (d i) ^ 2)) * y i = _
          field_simp [hd i]
        simp_rw [hterm, ← Finset.mul_sum]
        calc c * S = Real.sqrt (b / S) * Real.sqrt (S ^ 2) := by rw [Real.sqrt_sq hS_nn]
          _ = Real.sqrt ((b / S) * S ^ 2) := (Real.sqrt_mul (div_nonneg hb hS_nn) _).symm
          _ = Real.sqrt (b * S) := by
              congr 1
              field_simp [hS0]
          _ = Real.sqrt b * Real.sqrt S := Real.sqrt_mul hb S
  · rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [mem_ellipsoidUncertaintyInnerSet_iff] at hx
    have hinner : ⟪x, y⟫_ℝ = ∑ i : Fin n, (d i * x i) * (y i / d i) := by
      rw [inner_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp [hd i]
    rw [hinner]
    calc ∑ i : Fin n, (d i * x i) * (y i / d i)
        ≤ ∑ i : Fin n, |d i * x i| * |y i / d i| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← abs_mul]
          exact le_abs_self _
      _ ≤ Real.sqrt (∑ i : Fin n, |d i * x i| ^ 2) *
            Real.sqrt (∑ i : Fin n, |y i / d i| ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
      _ = Real.sqrt (∑ i : Fin n, (d i * x i) ^ 2) * Real.sqrt S := by
          simp_rw [sq_abs]
          rfl
      _ ≤ Real.sqrt b * Real.sqrt S := by gcongr

/-! ### Budgeted uncertainty, LP duality repair, and counterexamples -/

/-- Budgeted uncertainty inner set:
$\{(\bm{x}, \bm{z}) \in \mathbb{R}^n \times \{0, 1\}^n : |x_i| \le \sqrt{b}/d_i,\;
\sum_i z_i \le k,\; \bm{x} \circ (\mathbf{e} - \bm{z}) = 0\}$. -/
def budgetedUncertaintyInnerSet {n : ℕ} (d : Euc n) (b : ℝ) (k : ℕ) : Set (Euc n × Euc n) :=
  {p | p.2 ∈ binaryCube n ∧ (∀ i : Fin n, |p.1 i| ≤ Real.sqrt b / d i) ∧
    ∑ i : Fin n, p.2 i ≤ (k : ℝ) ∧ hadamardProd p.1 (onesVec n - p.2) = 0}

lemma budgetedUncertaintyInnerSet_def {n : ℕ} (d : Euc n) (b : ℝ) (k : ℕ) :
    budgetedUncertaintyInnerSet d b k =
      {p : Euc n × Euc n | p.2 ∈ binaryCube n ∧ (∀ i : Fin n, |p.1 i| ≤ Real.sqrt b / d i) ∧
        ∑ i : Fin n, p.2 i ≤ (k : ℝ) ∧ hadamardProd p.1 (onesVec n - p.2) = 0} := by rfl

@[simp, grind =]
lemma mem_budgetedUncertaintyInnerSet_iff {n : ℕ} {d : Euc n} {b : ℝ} {k : ℕ} {x z : Euc n} :
    (x, z) ∈ budgetedUncertaintyInnerSet d b k ↔
      z ∈ binaryCube n ∧ (∀ i : Fin n, |x i| ≤ Real.sqrt b / d i) ∧
        ∑ i : Fin n, z i ≤ (k : ℝ) ∧ hadamardProd x (onesVec n - z) = 0 := by rfl

/-- Conservative inclusion: for $b \ge 0$ and $d_i > 0$, every witness $(\bm{x}, \bm{z})$ of
`discreteUncertaintySet` lies in `budgetedUncertaintyInnerSet d b k`. -/
theorem discreteUncertainty_mem_budgetedUncertainty {n : ℕ} {d x z : Euc n} {b : ℝ} {k : ℕ}
    (hd : ∀ i : Fin n, 0 < d i) (hz : z ∈ binaryCube n)
    (hquad : ∑ i : Fin n, (d i * x i) ^ 2 ≤ b)
    (hkz : ∑ i : Fin n, |z i| ≤ (k : ℝ))
    (hcomp : hadamardProd x (onesVec n - z) = 0) :
    (x, z) ∈ budgetedUncertaintyInnerSet d b k := by
  rw [mem_budgetedUncertaintyInnerSet_iff]
  refine ⟨hz, fun i ↦ ?_, ?_, hcomp⟩
  · have hterm : (d i * x i) ^ 2 ≤ b :=
      (Finset.single_le_sum (f := fun j : Fin n ↦ (d j * x j) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hquad
    have habs : |d i * x i| ≤ Real.sqrt b := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hterm
    rw [abs_mul, abs_of_pos (hd i)] at habs
    exact (le_div_iff₀' (hd i)).mpr habs
  · have heq : ∑ i : Fin n, z i = ∑ i : Fin n, |z i| :=
      Finset.sum_congr rfl fun i _ ↦ (binary_coord_props hz i).2.2.1.symm
    rw [heq]
    exact hkz

/-- Feasible region of the budgeted-uncertainty LP dual:
$\{(\bm{y}, \bm{t}, \mu) \in Y \times \mathbb{R}_+^n \times \mathbb{R}_+ :
(\sqrt{b} / d_i)|y_i| \le \mu + t_i \;\forall i\}$. -/
def budgetedLPFeasibleSet {n : ℕ} (Y : Set (Euc n)) (d : Euc n) (b : ℝ) :
    Set (Euc n × Euc n × ℝ) :=
  {q | q.1 ∈ Y ∧ (∀ i : Fin n, 0 ≤ q.2.1 i) ∧ 0 ≤ q.2.2 ∧
    ∀ i : Fin n, (Real.sqrt b / d i) * |q.1 i| ≤ q.2.2 + q.2.1 i}

lemma budgetedLPFeasibleSet_def {n : ℕ} (Y : Set (Euc n)) (d : Euc n) (b : ℝ) :
    budgetedLPFeasibleSet Y d b =
      {q : Euc n × Euc n × ℝ | q.1 ∈ Y ∧ (∀ i : Fin n, 0 ≤ q.2.1 i) ∧ 0 ≤ q.2.2 ∧
        ∀ i : Fin n, (Real.sqrt b / d i) * |q.1 i| ≤ q.2.2 + q.2.1 i} := by rfl

@[simp, grind =]
lemma mem_budgetedLPFeasibleSet_iff {n : ℕ} {Y : Set (Euc n)} {d y t : Euc n} {b mu : ℝ} :
    (y, t, mu) ∈ budgetedLPFeasibleSet Y d b ↔
      y ∈ Y ∧ (∀ i : Fin n, 0 ≤ t i) ∧ 0 ≤ mu ∧
        ∀ i : Fin n, (Real.sqrt b / d i) * |y i| ≤ mu + t i := by rfl

/-- Corrected LP objective $\tilde{\bm{a}}'\bm{y} + k \mu + \sum_{i=1}^n t_i$ for budgeted
uncertainty (repairing the printed coefficient $b \mu$ in `main.tex:406-410`). -/
noncomputable def budgetedLPObjCorrected {n : ℕ} (aTilde : Euc n) (k : ℕ)
    (q : Euc n × Euc n × ℝ) : ℝ :=
  ⟪aTilde, q.1⟫_ℝ + (k : ℝ) * q.2.2 + ∑ i : Fin n, q.2.1 i

lemma budgetedLPObjCorrected_def {n : ℕ} (aTilde : Euc n) (k : ℕ) (q : Euc n × Euc n × ℝ) :
    budgetedLPObjCorrected aTilde k q =
      ⟪aTilde, q.1⟫_ℝ + (k : ℝ) * q.2.2 + ∑ i : Fin n, q.2.1 i := by rfl

@[simp, grind =]
lemma budgetedLPObjCorrected_apply {n : ℕ} (aTilde : Euc n) (k : ℕ) (y t : Euc n) (mu : ℝ) :
    budgetedLPObjCorrected aTilde k (y, t, mu) =
      ⟪aTilde, y⟫_ℝ + (k : ℝ) * mu + ∑ i : Fin n, t i := by rfl

/-- Printed LP objective $\tilde{\bm{a}}'\bm{y} + b \mu + \sum_{i=1}^n t_i$ appearing in
`main.tex:406-410` (which uses $b$ instead of $k$). -/
noncomputable def budgetedLPObjPrinted {n : ℕ} (aTilde : Euc n) (b : ℝ)
    (q : Euc n × Euc n × ℝ) : ℝ :=
  ⟪aTilde, q.1⟫_ℝ + b * q.2.2 + ∑ i : Fin n, q.2.1 i

lemma budgetedLPObjPrinted_def {n : ℕ} (aTilde : Euc n) (b : ℝ) (q : Euc n × Euc n × ℝ) :
    budgetedLPObjPrinted aTilde b q =
      ⟪aTilde, q.1⟫_ℝ + b * q.2.2 + ∑ i : Fin n, q.2.1 i := by rfl

@[simp, grind =]
lemma budgetedLPObjPrinted_apply {n : ℕ} (aTilde : Euc n) (b : ℝ) (y t : Euc n) (mu : ℝ) :
    budgetedLPObjPrinted aTilde b (y, t, mu) =
      ⟪aTilde, y⟫_ℝ + b * mu + ∑ i : Fin n, t i := by rfl

private lemma budgeted_fiber_both_attain {n : ℕ} {d y : Euc n} {b : ℝ}
    (hd : ∀ i : Fin n, 0 < d i) (_hb : 0 ≤ b) (k : ℕ) :
    ∃ val : ℝ,
      IsGreatest ((fun p : Euc n × Euc n ↦ ⟪p.1, y⟫_ℝ) '' budgetedUncertaintyInnerSet d b k) val ∧
      IsLeast
        ((fun q : Euc n × Euc n × ℝ ↦ (k : ℝ) * q.2.2 + ∑ i : Fin n, q.2.1 i) ''
          {q ∈ budgetedLPFeasibleSet Set.univ d b | q.1 = y})
        val := by
  let v : Fin n → ℝ := fun i ↦ (Real.sqrt b / d i) * |y i|
  have hv_nn : ∀ i : Fin n, 0 ≤ v i := fun i ↦
    mul_nonneg (div_nonneg (Real.sqrt_nonneg b) (hd i).le) (abs_nonneg _)
  obtain ⟨σ, hσ⟩ := exists_antitone_perm v
  set I : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < k
  set S : Finset (Fin n) := I.image σ
  set topV : ℝ := ∑ i ∈ I, v (σ i)
  have hdual := threshold_dual_eq_topK hv_nn hσ k
  set muStar : ℝ := if h : k < n then v (σ ⟨k, h⟩) else 0
  let zStar : Euc n := WithLp.toLp 2 (fun i : Fin n ↦ if i ∈ S then (1 : ℝ) else 0)
  let xStar : Euc n := WithLp.toLp 2 (fun i : Fin n ↦
    if i ∈ S then (if 0 ≤ y i then Real.sqrt b / d i else -(Real.sqrt b / d i)) else 0)
  have hzStar_bin : zStar ∈ binaryCube n := by
    rw [mem_binaryCube_iff]
    intro i
    change (if i ∈ S then (1 : ℝ) else 0) = 0 ∨ (if i ∈ S then (1 : ℝ) else 0) = 1
    split_ifs <;> simp
  have hzStar_sum : ∑ i : Fin n, zStar i ≤ (k : ℝ) := by
    have h1 : ∑ i : Fin n, zStar i = (S.card : ℝ) := by
      change ∑ i : Fin n, (if i ∈ S then (1 : ℝ) else 0) = (S.card : ℝ)
      simp
    rw [h1, Finset.card_image_of_injective _ σ.injective, card_filter_lt]
    exact_mod_cast Nat.min_le_left k n
  have hxzStar_mem : (xStar, zStar) ∈ budgetedUncertaintyInnerSet d b k := by
    rw [mem_budgetedUncertaintyInnerSet_iff]
    refine ⟨hzStar_bin, fun i ↦ ?_, hzStar_sum, ?_⟩
    · change |if i ∈ S then (if 0 ≤ y i then Real.sqrt b / d i else -(Real.sqrt b / d i))
        else 0| ≤ Real.sqrt b / d i
      have hnn : 0 ≤ Real.sqrt b / d i := div_nonneg (Real.sqrt_nonneg b) (hd i).le
      split_ifs
      · rw [abs_of_nonneg hnn]
      · rw [abs_neg, abs_of_nonneg hnn]
      · simpa using hnn
    · rw [hadamardProd_eq_zero_iff]
      intro i
      rw [PiLp.sub_apply, onesVec_apply]
      change (if i ∈ S then (if 0 ≤ y i then Real.sqrt b / d i else -(Real.sqrt b / d i))
        else 0) * (1 - (if i ∈ S then (1 : ℝ) else 0)) = 0
      split_ifs <;> ring
  have hxzStar_obj : ⟪xStar, y⟫_ℝ = topV := by
    rw [inner_eq_sum]
    have hterm : ∀ i : Fin n, xStar i * y i = if i ∈ S then v i else 0 := by
      intro i
      change (if i ∈ S then (if 0 ≤ y i then Real.sqrt b / d i else -(Real.sqrt b / d i))
        else 0) * y i = _
      split_ifs with hi hyi
      · dsimp only [v]; rw [abs_of_nonneg hyi]
      · dsimp only [v]; rw [abs_of_neg (not_le.mp hyi)]; ring
      · ring
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    exact Finset.sum_image fun _ _ _ _ h ↦ σ.injective h
  let tStar : Euc n := WithLp.toLp 2 (fun i : Fin n ↦ max 0 (v i - muStar))
  have htmu_mem : (y, tStar, muStar) ∈ budgetedLPFeasibleSet Set.univ d b := by
    rw [mem_budgetedLPFeasibleSet_iff]
    refine ⟨Set.mem_univ _, fun i ↦ le_max_left _ _, hdual.1, fun i ↦ ?_⟩
    change v i ≤ muStar + max 0 (v i - muStar)
    linarith [le_max_right (0 : ℝ) (v i - muStar)]
  have htmu_obj : (k : ℝ) * muStar + ∑ i : Fin n, tStar i = topV := by
    have h1 : (k : ℝ) * muStar + ∑ i : Fin n, tStar i =
        muStar * (k : ℝ) + ∑ i : Fin n, max 0 (v i - muStar) := by
      change (k : ℝ) * muStar + ∑ i : Fin n, max 0 (v i - muStar) = _
      ring
    rw [h1]
    exact hdual.2
  refine ⟨topV, ⟨⟨(xStar, zStar), hxzStar_mem, hxzStar_obj⟩, ?_⟩,
    ⟨⟨(y, tStar, muStar), ⟨htmu_mem, rfl⟩, htmu_obj⟩, ?_⟩⟩
  · rintro _ ⟨⟨x, z⟩, hmem, rfl⟩
    rcases mem_budgetedUncertaintyInnerSet_iff.mp hmem with ⟨hz_bin, hbox, hkz, hcomp⟩
    have hle1 : ⟪x, y⟫_ℝ ≤ ∑ i : Fin n, z i * v i := by
      rw [inner_eq_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rcases mem_binaryCube_iff.mp hz_bin i with hzi0 | hzi1
      · have hxi : x i = 0 := by
          have hc : x i * (1 - z i) = 0 := by
            simpa [onesVec_apply] using hadamardProd_eq_zero_iff.mp hcomp i
          rw [hzi0] at hc
          linarith
        simp [hxi, hzi0]
      · rw [hzi1, one_mul]
        calc x i * y i ≤ |x i * y i| := le_abs_self _
          _ = |x i| * |y i| := abs_mul _ _
          _ ≤ (Real.sqrt b / d i) * |y i| := mul_le_mul_of_nonneg_right (hbox i) (abs_nonneg _)
    have hle2 := sum_mul_le_threshold_dual v (binaryCube_subset_unitCube n hz_bin) hkz hdual.1
    rw [hdual.2] at hle2
    exact hle1.trans hle2
  · rintro _ ⟨⟨y', t, mu⟩, ⟨hfeas, rfl⟩, rfl⟩
    rcases mem_budgetedLPFeasibleSet_iff.mp hfeas with ⟨-, ht, hmu, hconstr⟩
    have hterm : ∀ i : Fin n, max 0 (v i - mu) ≤ t i := fun i ↦
      max_le (ht i) (by linarith [hconstr i])
    have h1 : ∑ i : Fin n, zStar i * v i = topV := by
      have h2 : ∑ i : Fin n, zStar i * v i = ∑ j ∈ S, v j := by
        change ∑ i : Fin n, (if i ∈ S then (1 : ℝ) else 0) * v i = _
        simp
      rw [h2]
      exact Finset.sum_image fun _ _ _ _ h ↦ σ.injective h
    have h2 := sum_mul_le_threshold_dual v (binaryCube_subset_unitCube n hzStar_bin) hzStar_sum hmu
    rw [h1] at h2
    have h3 : ∑ i : Fin n, max 0 (v i - mu) ≤ ∑ i : Fin n, t i :=
      Finset.sum_le_sum fun i _ ↦ hterm i
    linarith

/-- Fixed-$\bm{y}$ LP duality repair for budgeted uncertainty: for $d_i > 0$, $b \ge 0$, and any
$k$, the inner maximization over `budgetedUncertaintyInnerSet d b k` equals the inner minimization
of the corrected LP objective $k \mu + \sum_i t_i$. -/
theorem budgetedUncertainty_fiber_eq_correctedLP {n : ℕ} {d y : Euc n} {b : ℝ}
    (hd : ∀ i : Fin n, 0 < d i) (hb : 0 ≤ b) (k : ℕ) (v : ℝ) :
    IsGreatest ((fun p : Euc n × Euc n ↦ ⟪p.1, y⟫_ℝ) '' budgetedUncertaintyInnerSet d b k) v ↔
      IsLeast
        ((fun q : Euc n × Euc n × ℝ ↦ (k : ℝ) * q.2.2 + ∑ i : Fin n, q.2.1 i) ''
          {q ∈ budgetedLPFeasibleSet Set.univ d b | q.1 = y})
        v := by
  obtain ⟨val, hmax, hmin⟩ := budgeted_fiber_both_attain (b := b) (y := y) hd hb k
  constructor
  · intro hv
    rw [hv.unique hmax]
    exact hmin
  · intro hv
    rw [hv.unique hmin]
    exact hmax

/-- Outer equivalence (discrepancy and repair) between the budgeted-uncertainty robust problem and
the corrected linear program `budgetedLPObjCorrected` (with $k \mu$ in place of the printed $b \mu$
in `main.tex:406-410`), for $d_i > 0$ and $b \ge 0$. -/
theorem budgetedUncertainty_eq_correctedLP {n : ℕ} (Y : Set (Euc n)) {aTilde d : Euc n} {b : ℝ}
    (hd : ∀ i : Fin n, 0 < d i) (hb : 0 ≤ b) (k : ℕ) (ξ : ℝ) :
    IsLeast
      ((fun y : Euc n ↦
        ⟪aTilde, y⟫_ℝ +
          sSup ((fun p : Euc n × Euc n ↦ ⟪p.1, y⟫_ℝ) '' budgetedUncertaintyInnerSet d b k)) '' Y)
      ξ ↔
      IsLeast (budgetedLPObjCorrected aTilde k '' budgetedLPFeasibleSet Y d b) ξ := by
  have hfiber_lb : ∀ (y t : Euc n) (mu : ℝ),
      (y, t, mu) ∈ budgetedLPFeasibleSet Set.univ d b →
      ⟪aTilde, y⟫_ℝ +
        sSup ((fun p : Euc n × Euc n ↦ ⟪p.1, y⟫_ℝ) '' budgetedUncertaintyInnerSet d b k) ≤
        budgetedLPObjCorrected aTilde k (y, t, mu) := by
    intro y t mu hfeas
    obtain ⟨val, hmax, hmin⟩ := budgeted_fiber_both_attain (b := b) (y := y) hd hb k
    rw [hmax.csSup_eq, budgetedLPObjCorrected_apply]
    have hle := hmin.2 ⟨(y, t, mu), ⟨hfeas, rfl⟩, rfl⟩
    dsimp only at hle
    linarith
  have hlb_eq :
      lowerBounds
        ((fun y : Euc n ↦
          ⟪aTilde, y⟫_ℝ +
            sSup ((fun p : Euc n × Euc n ↦ ⟪p.1, y⟫_ℝ) ''
              budgetedUncertaintyInnerSet d b k)) '' Y) =
      lowerBounds (budgetedLPObjCorrected aTilde k '' budgetedLPFeasibleSet Y d b) := by
    ext m
    constructor
    · intro hm
      rintro _ ⟨⟨y, t, mu⟩, hfeas, rfl⟩
      rcases mem_budgetedLPFeasibleSet_iff.mp hfeas with ⟨hyY, ht, hmu, hconstr⟩
      exact (hm ⟨y, hyY, rfl⟩).trans
        (hfiber_lb y t mu (mem_budgetedLPFeasibleSet_iff.mpr ⟨Set.mem_univ _, ht, hmu, hconstr⟩))
    · intro hm
      rintro _ ⟨y, hyY, rfl⟩
      obtain ⟨val, hmax, hmin⟩ := budgeted_fiber_both_attain (b := b) (y := y) hd hb k
      obtain ⟨⟨y', t, mu⟩, ⟨hfeas, rfl⟩, hobj⟩ := hmin.1
      rcases mem_budgetedLPFeasibleSet_iff.mp hfeas with ⟨-, ht, hmu, hconstr⟩
      have hm_le := hm ⟨(y', t, mu),
        mem_budgetedLPFeasibleSet_iff.mpr ⟨hyY, ht, hmu, hconstr⟩, rfl⟩
      dsimp only
      rw [hmax.csSup_eq]
      rw [budgetedLPObjCorrected_apply] at hm_le
      dsimp only at hobj
      linarith
  constructor
  · rintro ⟨⟨y, hyY, rfl⟩, hmin⟩
    obtain ⟨val, hmax, hmin_f⟩ := budgeted_fiber_both_attain (b := b) (y := y) hd hb k
    obtain ⟨⟨y', t, mu⟩, ⟨hfeas, rfl⟩, hobj⟩ := hmin_f.1
    rcases mem_budgetedLPFeasibleSet_iff.mp hfeas with ⟨-, ht, hmu, hconstr⟩
    refine ⟨⟨(y', t, mu), mem_budgetedLPFeasibleSet_iff.mpr ⟨hyY, ht, hmu, hconstr⟩, ?_⟩, ?_⟩
    · dsimp only
      rw [budgetedLPObjCorrected_apply, hmax.csSup_eq]
      dsimp only at hobj
      linarith
    · rw [← hlb_eq]
      exact hmin
  · rintro ⟨⟨⟨y, t, mu⟩, hfeas, rfl⟩, hmin⟩
    rcases mem_budgetedLPFeasibleSet_iff.mp hfeas with ⟨hyY, ht, hmu, hconstr⟩
    have hmin_b : budgetedLPObjCorrected aTilde k (y, t, mu) ∈
        lowerBounds
          ((fun y : Euc n ↦
            ⟪aTilde, y⟫_ℝ +
              sSup ((fun p : Euc n × Euc n ↦ ⟪p.1, y⟫_ℝ) '' budgetedUncertaintyInnerSet d b k)) ''
            Y) := by
      rw [hlb_eq]
      exact hmin
    have hle1 := hmin_b ⟨y, hyY, rfl⟩
    have hle2 := hfiber_lb y t mu
      (mem_budgetedLPFeasibleSet_iff.mpr ⟨Set.mem_univ _, ht, hmu, hconstr⟩)
    exact ⟨⟨y, hyY, le_antisymm hle2 hle1⟩, hmin_b⟩

/-- Formalization note counterexample for the printed budgeted-uncertainty LP
(`main.tex:406-410`): on $n = 2$,
$Y = \mathrm{portfolioSimplex}\; 2$, $\tilde{\bm{a}} = 0$, $\bm{d} = \mathbf{e}$, $b = 4$,
$k = 1$, all standing and Section 6 hypotheses hold, the true budgeted-uncertainty problem and the
corrected LP (`budgetedLPObjCorrected`, $k \mu + \sum t_i$) both have optimal value $1$, whereas
the printed LP (`budgetedLPObjPrinted`, $b \mu + \sum t_i$) has optimal value $2 \neq 1$. -/
theorem budgetedLP_printed_counterexample :
    let Y := portfolioSimplex 2
    let aTilde : Euc 2 := 0
    let d : Euc 2 := onesVec 2
    let b : ℝ := 4
    let k : ℕ := 1
    (0 < b ∧ 0 < k ∧ (∀ i : Fin 2, 0 < d i) ∧ (∀ i : Fin 2, 0 ≤ aTilde i)) ∧
    IsLeast
      ((fun y : Euc 2 ↦
        ⟪aTilde, y⟫_ℝ +
          sSup ((fun p : Euc 2 × Euc 2 ↦ ⟪p.1, y⟫_ℝ) '' budgetedUncertaintyInnerSet d b k)) '' Y)
      1 ∧
    IsLeast (budgetedLPObjCorrected aTilde k '' budgetedLPFeasibleSet Y d b) 1 ∧
    IsLeast (budgetedLPObjPrinted aTilde b '' budgetedLPFeasibleSet Y d b) 2 ∧
    (2 : ℝ) ≠ 1 := by
  intro Y aTilde d b k
  have hd : ∀ i : Fin 2, 0 < d i := fun _ ↦ by simp [d]
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let yHalf : Euc 2 := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
  have hyHalf : yHalf ∈ Y := by
    rw [mem_portfolioSimplex_iff]
    refine ⟨fun _ ↦ by change (0 : ℝ) ≤ 1 / 2; norm_num, ?_⟩
    rw [Fin.sum_univ_two]
    change (1 / 2 : ℝ) + 1 / 2 = 1
    norm_num
  have hcorr : IsLeast (budgetedLPObjCorrected aTilde k '' budgetedLPFeasibleSet Y d b) 1 := by
    refine ⟨⟨(yHalf, 0, 1), ?_, ?_⟩, ?_⟩
    · rw [mem_budgetedLPFeasibleSet_iff]
      refine ⟨hyHalf, fun _ ↦ le_rfl, by norm_num, fun i ↦ ?_⟩
      simp only [d, onesVec_apply, PiLp.zero_apply]
      change (Real.sqrt 4 / 1) * |(1 / 2 : ℝ)| ≤ 1 + 0
      rw [hsqrt4]
      norm_num
    · rw [budgetedLPObjCorrected_apply]
      simp [aTilde, k]
    · rintro _ ⟨⟨y, t, mu⟩, hfeas, rfl⟩
      rcases mem_budgetedLPFeasibleSet_iff.mp hfeas with ⟨hyY, ht, hmu, hconstr⟩
      rcases mem_portfolioSimplex_iff.mp hyY with ⟨hy_nn, hy_sum⟩
      rw [Fin.sum_univ_two] at hy_sum
      have hc0 := hconstr 0
      have hc1 := hconstr 1
      simp only [d, onesVec_apply, div_one, b, hsqrt4, abs_of_nonneg (hy_nn 0),
        abs_of_nonneg (hy_nn 1)] at hc0 hc1
      rw [budgetedLPObjCorrected_apply, inner_zero_left, zero_add, Fin.sum_univ_two]
      have ht0 := ht 0
      have ht1 := ht 1
      dsimp only [k]
      norm_num
      linarith
  have htrue :
      IsLeast
        ((fun y : Euc 2 ↦
          ⟪aTilde, y⟫_ℝ +
            sSup ((fun p : Euc 2 × Euc 2 ↦ ⟪p.1, y⟫_ℝ) '' budgetedUncertaintyInnerSet d b k)) '' Y)
        1 :=
    (budgetedUncertainty_eq_correctedLP Y hd (by norm_num [b]) k 1).mpr hcorr
  have hprint : IsLeast (budgetedLPObjPrinted aTilde b '' budgetedLPFeasibleSet Y d b) 2 := by
    let tOne : Euc 2 := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
    refine ⟨⟨(yHalf, tOne, 0), ?_, ?_⟩, ?_⟩
    · rw [mem_budgetedLPFeasibleSet_iff]
      refine ⟨hyHalf, fun _ ↦ by change (0 : ℝ) ≤ 1; norm_num, le_rfl, fun i ↦ ?_⟩
      simp only [d, onesVec_apply]
      change (Real.sqrt 4 / 1) * |(1 / 2 : ℝ)| ≤ 0 + 1
      rw [hsqrt4]
      norm_num
    · rw [budgetedLPObjPrinted_apply, inner_zero_left, zero_add, Fin.sum_univ_two]
      change b * 0 + (1 + 1) = 2
      ring
    · rintro _ ⟨⟨y, t, mu⟩, hfeas, rfl⟩
      rcases mem_budgetedLPFeasibleSet_iff.mp hfeas with ⟨hyY, -, hmu, hconstr⟩
      rcases mem_portfolioSimplex_iff.mp hyY with ⟨hy_nn, hy_sum⟩
      rw [Fin.sum_univ_two] at hy_sum
      have hc0 := hconstr 0
      have hc1 := hconstr 1
      simp only [d, onesVec_apply, div_one, b, hsqrt4, abs_of_nonneg (hy_nn 0),
        abs_of_nonneg (hy_nn 1)] at hc0 hc1
      rw [budgetedLPObjPrinted_apply, inner_zero_left, zero_add, Fin.sum_univ_two]
      dsimp only [b]
      linarith
  exact ⟨⟨by norm_num [b], by norm_num [k], hd, fun _ ↦ by simp [aTilde]⟩,
    htrue, hcorr, hprint, by norm_num⟩

/-- Companion underestimation counterexample for the printed budgeted-uncertainty LP
(`main.tex:406-410`): when $b = 1 < 2 = k$ on $n = 2$,
$Y = \mathrm{portfolioSimplex}\; 2$, $\tilde{\bm{a}} = 0$, $\bm{d} = \mathbf{e}$, the true
budgeted-uncertainty problem and corrected LP have optimal value $1$, whereas the printed LP
(`budgetedLPObjPrinted`, $b \mu + \sum t_i$) attains $1/2 < 1$ and therefore fails to be a
conservative approximation. -/
theorem budgetedLP_printed_underestimation_counterexample :
    let Y := portfolioSimplex 2
    let aTilde : Euc 2 := 0
    let d : Euc 2 := onesVec 2
    let b : ℝ := 1
    let k : ℕ := 2
    (0 < b ∧ 0 < k ∧ (∀ i : Fin 2, 0 < d i) ∧ (∀ i : Fin 2, 0 ≤ aTilde i)) ∧
    IsLeast
      ((fun y : Euc 2 ↦
        ⟪aTilde, y⟫_ℝ +
          sSup ((fun p : Euc 2 × Euc 2 ↦ ⟪p.1, y⟫_ℝ) '' budgetedUncertaintyInnerSet d b k)) '' Y)
      1 ∧
    IsLeast (budgetedLPObjCorrected aTilde k '' budgetedLPFeasibleSet Y d b) 1 ∧
    IsLeast (budgetedLPObjPrinted aTilde b '' budgetedLPFeasibleSet Y d b) (1 / 2) ∧
    (1 / 2 : ℝ) < 1 := by
  intro Y aTilde d b k
  have hd : ∀ i : Fin 2, 0 < d i := fun _ ↦ by simp [d]
  let yHalf : Euc 2 := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
  have hyHalf : yHalf ∈ Y := by
    rw [mem_portfolioSimplex_iff]
    refine ⟨fun _ ↦ by change (0 : ℝ) ≤ 1 / 2; norm_num, ?_⟩
    rw [Fin.sum_univ_two]
    change (1 / 2 : ℝ) + 1 / 2 = 1
    norm_num
  have hcorr : IsLeast (budgetedLPObjCorrected aTilde k '' budgetedLPFeasibleSet Y d b) 1 := by
    refine ⟨⟨(yHalf, 0, 1 / 2), ?_, ?_⟩, ?_⟩
    · rw [mem_budgetedLPFeasibleSet_iff]
      refine ⟨hyHalf, fun _ ↦ le_rfl, by norm_num, fun i ↦ ?_⟩
      simp only [d, onesVec_apply, PiLp.zero_apply]
      change (Real.sqrt 1 / 1) * |(1 / 2 : ℝ)| ≤ 1 / 2 + 0
      norm_num
    · rw [budgetedLPObjCorrected_apply]
      simp [aTilde, k]
    · rintro _ ⟨⟨y, t, mu⟩, hfeas, rfl⟩
      rcases mem_budgetedLPFeasibleSet_iff.mp hfeas with ⟨hyY, -, -, hconstr⟩
      rcases mem_portfolioSimplex_iff.mp hyY with ⟨hy_nn, hy_sum⟩
      rw [Fin.sum_univ_two] at hy_sum
      have hc0 := hconstr 0
      have hc1 := hconstr 1
      simp only [d, onesVec_apply, div_one, b, Real.sqrt_one, one_mul,
        abs_of_nonneg (hy_nn 0), abs_of_nonneg (hy_nn 1)] at hc0 hc1
      rw [budgetedLPObjCorrected_apply, inner_zero_left, zero_add, Fin.sum_univ_two]
      dsimp only [k]
      norm_num
      linarith
  have htrue :
      IsLeast
        ((fun y : Euc 2 ↦
          ⟪aTilde, y⟫_ℝ +
            sSup ((fun p : Euc 2 × Euc 2 ↦ ⟪p.1, y⟫_ℝ) '' budgetedUncertaintyInnerSet d b k)) '' Y)
        1 :=
    (budgetedUncertainty_eq_correctedLP Y hd (by norm_num [b]) k 1).mpr hcorr
  have hprint : IsLeast (budgetedLPObjPrinted aTilde b '' budgetedLPFeasibleSet Y d b) (1 / 2) := by
    refine ⟨⟨(yHalf, 0, 1 / 2), ?_, ?_⟩, ?_⟩
    · rw [mem_budgetedLPFeasibleSet_iff]
      refine ⟨hyHalf, fun _ ↦ le_rfl, by norm_num, fun i ↦ ?_⟩
      simp only [d, onesVec_apply, PiLp.zero_apply]
      change (Real.sqrt 1 / 1) * |(1 / 2 : ℝ)| ≤ 1 / 2 + 0
      norm_num
    · rw [budgetedLPObjPrinted_apply]
      simp [aTilde, b]
    · rintro _ ⟨⟨y, t, mu⟩, hfeas, rfl⟩
      rcases mem_budgetedLPFeasibleSet_iff.mp hfeas with ⟨hyY, ht, -, hconstr⟩
      rcases mem_portfolioSimplex_iff.mp hyY with ⟨hy_nn, hy_sum⟩
      rw [Fin.sum_univ_two] at hy_sum
      have hc0 := hconstr 0
      have hc1 := hconstr 1
      simp only [d, onesVec_apply, div_one, b, Real.sqrt_one, one_mul,
        abs_of_nonneg (hy_nn 0), abs_of_nonneg (hy_nn 1)] at hc0 hc1
      rw [budgetedLPObjPrinted_apply, inner_zero_left, zero_add, Fin.sum_univ_two]
      have ht0 := ht 0
      have ht1 := ht 1
      dsimp only [b]
      linarith
  exact ⟨⟨by norm_num [b], by norm_num [k], hd, fun _ ↦ by simp [aTilde]⟩,
    htrue, hcorr, hprint, by norm_num⟩

end Papers.arxiv_2209_01433
