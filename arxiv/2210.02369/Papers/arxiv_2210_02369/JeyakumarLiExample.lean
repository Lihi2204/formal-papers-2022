module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Flores-Bazán, Y. García, A. Pérez, "On a
   class of robust nonconvex quadratic optimization problems", arXiv:2210.02369 (v1),
   https://arxiv.org/abs/2210.02369. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2210_02369.OneSidedOptimality

/-!
# The Jeyakumar--Li Gap Example in Dimension $n \ge 5$

This module formalizes Section 4.2 (Example 7, lines 659--776) of
F. Flores-Bazán, Y. García, and A. Pérez, *On a class of robust nonconvex quadratic optimization
problems* (`arXiv:2210.02369v1`), under standard Lean axioms:

1. **Problem data and equivalent three-constraint characterization**:
   for $A = I_n$, $B_1 = B_2 = 2 I_n$, $a = b_1 = b_2 = s = (1, \dots, 1)$, $\mu_1 = \delta_1 = -1$,
   and $\mu_2 = \delta_2 = \beta = 1$, we define `onesVec`, `exObj`, `exParamG`, `exFeasibleSet`,
   `exOptPt` ($\overline{x} = -\frac{1}{\sqrt{2n}} s$), and `exGamma`
   ($\gamma = \sqrt{n / 2} - 1 / 4$), prove the completed-square identity `exObj_eq_half_norm_sq`
   and parameterized constraint formula `exParamG_eq`, establish equivalence between robust
   feasibility on $[-1, 1]^2$ and the three inequalities $\|x\|^2 - 1 / 2 \le 0$,
   $\sum_i x_i - 1 / 2 \le 0$, and $\|x\|^2 + \sum_i x_i - 1 / 2 \le 0$
   (`ex_isOneSidedFeasible_iff`), and prove convexity and compactness of the feasible set $C$
   (`convex_exFeasibleSet`, `isCompact_exFeasibleSet`).
2. **Unique global optimality, Euclidean projection, Slater regularity, and KKT verification**:
   for $n \ge 1$, we prove $\gamma = -f(\overline{x})$ (`exGamma_eq_neg_exObj`), the exact
   quadratic objective gap decomposition `exObj_sub_exObj_exOptPt`, unique global optimality of
   $\overline{x}$ (`exOptPt_isOneSidedOptimal`, `exOptPt_isUniqueOptimal`), the nearest-point
   projection property of $\overline{x}$ to $-s$ on $C$ in `EuclideanSpace ℝ (Fin n)`
   (`exOptPt_isNearestPoint`), strict one-sided Slater regularity at $x_0 = 0$
   (`ex_hasOneSidedSlater`), and explicit KKT certificate verification instantiating the one-sided
   robust optimality characterization at $\lambda = \frac{1}{2}\sqrt{n / 2} - \frac{1}{4} > 0$,
   $\mu = 1$, and $\delta = -1$ (`exOptPt_kkt_certificate`).
3. **Homogenized corner matrices, positive-definite pencil combination, and image convexity**:
   we compute explicit block representations for `exH0`--`exH4`, prove that
   $-2 H_0 + (-2 - 2\gamma) H_1 + H_2 = \mathrm{diag}(2 I_n, 2)$ is positive definite
   (`ex_posDef_combo`, `ex_posDef_combo_posDef`), and establish for $n \ge 5$ convexity of the
   three-matrix homogeneous quadratic image of $(H_0, H_1, H_2)$ (`ex_convex_triple_range`),
   convexity of the five-matrix homogeneous quadratic image (`ex_convex_five_range`,
   `ex_convex_cornerHMap_range`), and convexity of both $\Omega_\mu^\beta$ and $\Omega_W^\beta$
   (`ex_convex_omegaMuBeta`, `ex_convex_omegaWBeta`).
4. **Refutation of the Jeyakumar--Li implication and formalization note checks**:
   we prove infeasibility of the strict homogenized one-sided system
   (`ex_not_exists_homogOneSidedStrict`), compute the Jeyakumar--Li matrices $W_1$, $W_2$, and
   $W_1 + \mu W_2$ (`ex_jeyakumarW1_eq`, `ex_jeyakumarW2_eq`, `ex_jeyakumarPencil_eq`), and prove
   that for $n \ge 5$ the vector $y_0 = (-s, 1) \in \mathbb{R}^{n+1}$ satisfies
   $\frac{1}{2} y_0^\top H_0 y_0 = -n / 2 + \gamma < 0$ and
   $\frac{1}{2} y_0^\top (W_1 + \mu W_2) y_0 = -1 < 0$ for all $\mu \in [-1, 1]$
   (`ex_jeyakumarPencil_admits_solution`), refuting the p. 221 assertion of Jeyakumar and Li (2013).
   See `README.md` (`## Formalization Notes`) for notes on the two minor typographical slips in
   Section 4.2 verified by `errata_ex100_H3_H4_bottomRight` and `errata_ex100_line754_factor_two`.

## Main declarations

- `Papers.arxiv_2210_02369.onesVec`, `Papers.arxiv_2210_02369.exObj`,
  `Papers.arxiv_2210_02369.exParamG`, `Papers.arxiv_2210_02369.exFeasibleSet`,
  `Papers.arxiv_2210_02369.exOptPt`, `Papers.arxiv_2210_02369.exGamma`: problem data, feasible
  set, candidate solution, and negated optimal value for Section 4.2.
- `Papers.arxiv_2210_02369.exObj_eq_half_norm_sq`, `Papers.arxiv_2210_02369.exParamG_eq`,
  `Papers.arxiv_2210_02369.ex_isOneSidedFeasible_iff`,
  `Papers.arxiv_2210_02369.convex_exFeasibleSet`,
  `Papers.arxiv_2210_02369.isCompact_exFeasibleSet`: completed-square formula, three-inequality
  reformulation, convexity, and compactness of the feasible set $C$.
- `Papers.arxiv_2210_02369.exGamma_eq_neg_exObj`,
  `Papers.arxiv_2210_02369.exObj_sub_exObj_exOptPt`,
  `Papers.arxiv_2210_02369.exOptPt_isOneSidedOptimal`,
  `Papers.arxiv_2210_02369.exOptPt_isUniqueOptimal`,
  `Papers.arxiv_2210_02369.exOptPt_isNearestPoint`,
  `Papers.arxiv_2210_02369.ex_hasOneSidedSlater`,
  `Papers.arxiv_2210_02369.exOptPt_kkt_certificate`: unique global optimality, Euclidean
  projection characterization, Slater regularity, and KKT optimality certificate.
- `Papers.arxiv_2210_02369.exH0`, `Papers.arxiv_2210_02369.exH1`,
  `Papers.arxiv_2210_02369.exH2`, `Papers.arxiv_2210_02369.exH3`,
  `Papers.arxiv_2210_02369.exH4`, `Papers.arxiv_2210_02369.ex_posDef_combo`,
  `Papers.arxiv_2210_02369.ex_posDef_combo_posDef`,
  `Papers.arxiv_2210_02369.ex_convex_triple_range`,
  `Papers.arxiv_2210_02369.ex_convex_five_range`,
  `Papers.arxiv_2210_02369.ex_convex_omegaMuBeta`,
  `Papers.arxiv_2210_02369.ex_convex_omegaWBeta`: homogenized matrices, positive-definite pencil
  combination, and quadratic image convexity in dimension $n \ge 5$.
- `Papers.arxiv_2210_02369.ex_not_exists_homogOneSidedStrict`,
  `Papers.arxiv_2210_02369.ex_jeyakumarW1_eq`, `Papers.arxiv_2210_02369.ex_jeyakumarW2_eq`,
  `Papers.arxiv_2210_02369.ex_jeyakumarPencil_eq`,
  `Papers.arxiv_2210_02369.ex_jeyakumarPencil_admits_solution`,
  `Papers.arxiv_2210_02369.errata_ex100_H3_H4_bottomRight`,
  `Papers.arxiv_2210_02369.errata_ex100_line754_factor_two`: refutation of the Jeyakumar--Li
  implication at $y_0 = (-s, 1)$ and verification of the two typographical slips in Section 4.2.

## Source correspondence

- Section 4.2, Example 7, problem data and three-constraint equivalence
  (lines 659--682): `onesVec`, `exObj`, `exParamG`, `exFeasibleSet`, `exObj_eq_half_norm_sq`,
  `exParamG_eq`, `ex_isOneSidedFeasible_iff`, `convex_exFeasibleSet`, `isCompact_exFeasibleSet`.
- Section 4.2, unique global solution, Euclidean projection of $-s$ onto $C$, and Slater point
  $x_0 = 0$ (lines 682--685 and 717): `exOptPt`, `exGamma`, `exGamma_eq_neg_exObj`,
  `exObj_sub_exObj_exOptPt`, `exOptPt_isOneSidedOptimal`, `exOptPt_isUniqueOptimal`,
  `exOptPt_isNearestPoint`, `ex_hasOneSidedSlater`, `exOptPt_kkt_certificate`.
- Section 4.2, matrices $H_0, \dots, H_4$, positive-definite combination, triple range convexity,
  and five-matrix range / epigraph convexity (lines 686--716 and 766--772): `exH0`--`exH4`,
  `ex_posDef_combo`, `ex_posDef_combo_posDef`, `ex_convex_triple_range`, `ex_convex_five_range`,
  `ex_convex_cornerHMap_range`, `ex_convex_omegaMuBeta`, `ex_convex_omegaWBeta`.
- Section 4.2, homogeneous system infeasibility, matrices $W_1, W_2$, and refutation at $(-s, 1)$
  (lines 717--763): `ex_not_exists_homogOneSidedStrict`, `ex_jeyakumarW1_eq`,
  `ex_jeyakumarW2_eq`, `ex_jeyakumarPencil_eq`, `ex_jeyakumarPencil_admits_solution`.
-/

public section

noncomputable section

open Set
open scoped Matrix Pointwise

namespace Papers.arxiv_2210_02369

/-! ### Section 4.2 Example Data and Equivalent Three-Constraint Characterization -/

section ExampleDataAndFeasibility

variable {n : ℕ}

/-- The all-ones vector $s = (1, \dots, 1) \in \mathbb{R}^n$. -/
def onesVec (n : ℕ) : Fin n → ℝ := fun _ ↦ 1

/-- Definitional expansion of `onesVec`. -/
lemma onesVec_def (n : ℕ) : onesVec n = fun _ ↦ 1 := by rfl

/-- Coordinatewise evaluation of `onesVec`. -/
@[simp, grind =]
lemma onesVec_apply (n : ℕ) (i : Fin n) : onesVec n i = 1 := by rfl

private lemma onesVec_dotProduct (x : Fin n → ℝ) : onesVec n ⬝ᵥ x = ∑ i : Fin n, x i := by
  simp [dotProduct]

private lemma dotProduct_onesVec (x : Fin n → ℝ) : x ⬝ᵥ onesVec n = ∑ i : Fin n, x i := by
  simp [dotProduct]

private lemma onesVec_dotProduct_self (n : ℕ) : onesVec n ⬝ᵥ onesVec n = (n : ℝ) := by
  simp [dotProduct]

private lemma dotProduct_self_eq_norm_sq_toLp (x : Fin n → ℝ) :
    x ⬝ᵥ x = ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

/-- The quadratic objective function $f(x) = \frac{1}{2} x^\top I_n x + s^\top x$ of the
Jeyakumar--Li counterexample. -/
def exObj (x : Fin n → ℝ) : ℝ :=
  quadObj (1 : Matrix (Fin n) (Fin n) ℝ) (onesVec n) x

/-- Definitional expansion of `exObj`. -/
lemma exObj_def :
    (exObj : (Fin n → ℝ) → ℝ) = quadObj (1 : Matrix (Fin n) (Fin n) ℝ) (onesVec n) := by rfl

/-- Pointwise evaluation formula for `exObj`. -/
@[simp, grind =]
lemma exObj_apply (x : Fin n → ℝ) :
    exObj x = quadObj (1 : Matrix (Fin n) (Fin n) ℝ) (onesVec n) x := by rfl

/-- Explicit coordinate expansion $f(x) = \frac{1}{2} (x \cdot x) + \sum_i x_i$. -/
theorem exObj_eq (x : Fin n → ℝ) :
    exObj x = (1 / 2 : ℝ) * (x ⬝ᵥ x) + ∑ i : Fin n, x i := by
  rw [exObj_apply, quadObj_apply, Matrix.one_mulVec, onesVec_dotProduct]

/-- Completed-square Euclidean norm representation
`quadObj 1 (onesVec n) x = (1 / 2) * ‖WithLp.toLp 2 (x + onesVec n)‖ ^ 2 - n / 2`. -/
theorem exObj_eq_half_norm_sq (x : Fin n → ℝ) :
    quadObj (1 : Matrix (Fin n) (Fin n) ℝ) (onesVec n) x =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (x + onesVec n)‖ ^ 2 - (n : ℝ) / 2 := by
  rw [← dotProduct_self_eq_norm_sq_toLp (x + onesVec n), quadObj_apply, Matrix.one_mulVec]
  simp only [add_dotProduct, dotProduct_add]
  rw [onesVec_dotProduct, dotProduct_onesVec, onesVec_dotProduct_self]
  ring

/-- The parameterized constraint function
$g(x, \mu, \delta) = \frac{1}{2} x^\top (2 I_n + 2\mu I_n) x + (s + \delta s)^\top x - 1$. -/
def exParamG (μ δ : ℝ) (x : Fin n → ℝ) : ℝ :=
  paramConstraint ((2 : ℝ) • 1) ((2 : ℝ) • 1) (onesVec n) (onesVec n) μ δ x - 1

/-- Definitional expansion of `exParamG`. -/
lemma exParamG_def (μ δ : ℝ) :
    (exParamG μ δ : (Fin n → ℝ) → ℝ) =
      fun x ↦ paramConstraint ((2 : ℝ) • 1) ((2 : ℝ) • 1) (onesVec n) (onesVec n) μ δ x - 1 := by
  rfl

/-- Pointwise evaluation formula for `exParamG`. -/
@[simp, grind =]
lemma exParamG_apply (μ δ : ℝ) (x : Fin n → ℝ) :
    exParamG μ δ x =
      paramConstraint ((2 : ℝ) • 1) ((2 : ℝ) • 1) (onesVec n) (onesVec n) μ δ x - 1 := by rfl

/-- Explicit expansion $g(x, \mu, \delta) = (1 + \mu) (x \cdot x) + (1 + \delta) \sum_i x_i - 1$. -/
theorem exParamG_eq (μ δ : ℝ) (x : Fin n → ℝ) :
    exParamG μ δ x = (1 + μ) * (x ⬝ᵥ x) + (1 + δ) * (∑ i : Fin n, x i) - 1 := by
  rw [exParamG_apply, paramConstraint_expand]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    onesVec_dotProduct]
  ring

/-- The feasible set $C \subseteq \mathbb{R}^n$ of the Jeyakumar--Li counterexample. -/
def exFeasibleSet (n : ℕ) : Set (Fin n → ℝ) :=
  oneSidedFeasibleSet ((2 : ℝ) • 1) ((2 : ℝ) • 1) (onesVec n) (onesVec n) 1 (-1) 1 (-1) 1

/-- Definitional expansion of `exFeasibleSet`. -/
lemma exFeasibleSet_def (n : ℕ) :
    exFeasibleSet n =
      oneSidedFeasibleSet ((2 : ℝ) • 1) ((2 : ℝ) • 1) (onesVec n) (onesVec n) 1 (-1) 1 (-1) 1 := by
  rfl

/-- Membership characterization for `exFeasibleSet`. -/
@[simp, grind =]
lemma mem_exFeasibleSet_iff {x : Fin n → ℝ} :
    x ∈ exFeasibleSet n ↔
      IsOneSidedFeasible ((2 : ℝ) • 1) ((2 : ℝ) • 1) (onesVec n) (onesVec n) 1 (-1) 1 (-1) 1 x := by
  rw [exFeasibleSet_def, mem_oneSidedFeasibleSet_iff]

/-- **Equivalence with the three-constraint system**: a vector `x : Fin n → ℝ` is one-sided robust
feasible for `(2 • 1, 2 • 1, onesVec n, onesVec n)` on `[-1, 1] × [-1, 1]` with bound `β = 1` if
and only if it satisfies `x ⬝ᵥ x - 1 / 2 ≤ 0`, `(∑ i, x i) - 1 / 2 ≤ 0`, and
`x ⬝ᵥ x + (∑ i, x i) - 1 / 2 ≤ 0`. -/
theorem ex_isOneSidedFeasible_iff {x : Fin n → ℝ} :
    IsOneSidedFeasible ((2 : ℝ) • 1) ((2 : ℝ) • 1) (onesVec n) (onesVec n) 1 (-1) 1 (-1) 1 x ↔
      x ⬝ᵥ x - 1 / 2 ≤ 0 ∧ (∑ i : Fin n, x i) - 1 / 2 ≤ 0 ∧
        x ⬝ᵥ x + (∑ i : Fin n, x i) - 1 / 2 ≤ 0 := by
  have hparam : ∀ μ δ : ℝ,
      paramConstraint ((2 : ℝ) • 1) ((2 : ℝ) • 1) (onesVec n) (onesVec n) μ δ x ≤ 1 ↔
        (1 + μ) * (x ⬝ᵥ x) + (1 + δ) * (∑ i : Fin n, x i) - 1 ≤ 0 := fun μ δ ↦ by
    rw [← sub_nonpos, ← exParamG_apply, exParamG_eq]
  rw [isOneSidedFeasible_iff]
  constructor
  · intro h
    have h1 := (hparam 1 (-1)).mp (h 1 ⟨by norm_num, le_rfl⟩ (-1) ⟨le_rfl, by norm_num⟩)
    have h2 := (hparam (-1) 1).mp (h (-1) ⟨le_rfl, by norm_num⟩ 1 ⟨by norm_num, le_rfl⟩)
    have h3 := (hparam 1 1).mp (h 1 ⟨by norm_num, le_rfl⟩ 1 ⟨by norm_num, le_rfl⟩)
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hc1, hc2, hc3⟩ μ ⟨hμ1, hμ2⟩ δ ⟨hδ1, hδ2⟩
    rw [hparam]
    have hx_nn : 0 ≤ x ⬝ᵥ x := dotProduct_self_star_nonneg x
    have h1μ_nn : 0 ≤ 1 + μ := by linarith
    have h1δ_nn : 0 ≤ 1 + δ := by linarith
    by_cases hs : 0 ≤ ∑ i : Fin n, x i
    · have hle1 : (1 + μ) * (x ⬝ᵥ x) ≤ 2 * (x ⬝ᵥ x) := by nlinarith
      have hle2 : (1 + δ) * (∑ i : Fin n, x i) ≤ 2 * (∑ i : Fin n, x i) := by nlinarith
      linarith
    · have hle1 : (1 + μ) * (x ⬝ᵥ x) ≤ 2 * (x ⬝ᵥ x) := by nlinarith
      have hle2 : (1 + δ) * (∑ i : Fin n, x i) ≤ 0 := by nlinarith
      linarith

/-- Reformulation of `exFeasibleSet` via the three scalar inequalities. -/
theorem mem_exFeasibleSet_iff_three_constraints {x : Fin n → ℝ} :
    x ∈ exFeasibleSet n ↔
      x ⬝ᵥ x - 1 / 2 ≤ 0 ∧ (∑ i : Fin n, x i) - 1 / 2 ≤ 0 ∧
        x ⬝ᵥ x + (∑ i : Fin n, x i) - 1 / 2 ≤ 0 := by
  rw [mem_exFeasibleSet_iff, ex_isOneSidedFeasible_iff]

/-- **Convexity of the feasible set $C$**: `exFeasibleSet n` is convex in `Fin n → ℝ`. -/
theorem convex_exFeasibleSet (n : ℕ) : Convex ℝ (exFeasibleSet n) := by
  intro x hx y hy a b ha hb hab
  rw [mem_exFeasibleSet_iff] at hx hy ⊢
  rw [isOneSidedFeasible_iff] at hx hy ⊢
  intro μ hμ δ hδ
  have hx_le := hx μ hμ δ hδ
  have hy_le := hy μ hμ δ hδ
  have h1μ_nn : 0 ≤ 1 + μ := by linarith [hμ.1]
  have hexp : ∀ z : Fin n → ℝ,
      paramConstraint ((2 : ℝ) • 1) ((2 : ℝ) • 1) (onesVec n) (onesVec n) μ δ z =
        (1 + μ) * (z ⬝ᵥ z) + (1 + δ) * (∑ i : Fin n, z i) := fun z ↦ by
    have h := exParamG_eq μ δ z
    rw [exParamG_apply] at h
    linarith
  rw [hexp] at hx_le hy_le ⊢
  have hdiff_nn : 0 ≤ (x - y) ⬝ᵥ (x - y) := dotProduct_self_star_nonneg (x - y)
  have hquad_defect :
      a * (x ⬝ᵥ x) + b * (y ⬝ᵥ y) - (a • x + b • y) ⬝ᵥ (a • x + b • y) =
        a * b * ((x - y) ⬝ᵥ (x - y)) := by
    obtain rfl : b = 1 - a := by linarith
    simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm y x]
    ring
  have hquad_le : (a • x + b • y) ⬝ᵥ (a • x + b • y) ≤ a * (x ⬝ᵥ x) + b * (y ⬝ᵥ y) := by
    have hprod : 0 ≤ a * b * ((x - y) ⬝ᵥ (x - y)) := mul_nonneg (mul_nonneg ha hb) hdiff_nn
    linarith
  have hlin_eq : (∑ i : Fin n, (a • x + b • y) i) =
      a * (∑ i : Fin n, x i) + b * (∑ i : Fin n, y i) := by
    simp [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcomb :
      (1 + μ) * ((a • x + b • y) ⬝ᵥ (a • x + b • y)) +
          (1 + δ) * (∑ i : Fin n, (a • x + b • y) i) ≤
        a * ((1 + μ) * (x ⬝ᵥ x) + (1 + δ) * (∑ i : Fin n, x i)) +
          b * ((1 + μ) * (y ⬝ᵥ y) + (1 + δ) * (∑ i : Fin n, y i)) := by
    rw [hlin_eq]
    nlinarith
  nlinarith

/-- **Compactness of the feasible set $C$**: `exFeasibleSet n` is compact in `Fin n → ℝ` (and hence
also in `EuclideanSpace ℝ (Fin n)`). -/
theorem isCompact_exFeasibleSet (n : ℕ) : IsCompact (exFeasibleSet n) := by
  have hclosed : IsClosed (exFeasibleSet n) := by
    have h_eq : exFeasibleSet n =
        ⋂ μ ∈ Set.Icc (-1 : ℝ) 1, ⋂ δ ∈ Set.Icc (-1 : ℝ) 1,
          {x : Fin n → ℝ | exParamG μ δ x ≤ 0} := by
      ext x
      simp only [mem_exFeasibleSet_iff, isOneSidedFeasible_iff, mem_iInter, mem_ofPred_eq,
        exParamG_apply, sub_nonpos]
    rw [h_eq]
    refine isClosed_biInter fun μ _ ↦ isClosed_biInter fun δ _ ↦ ?_
    have hcont : Continuous (fun x : Fin n → ℝ ↦ exParamG μ δ x) := by
      simp_rw [exParamG_eq, dotProduct]
      fun_prop
    exact isClosed_le hcont continuous_const
  have hsub : exFeasibleSet n ⊆ Metric.closedBall (0 : Fin n → ℝ) 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hc1 := (mem_exFeasibleSet_iff_three_constraints.mp hx).1
    have hxi_sq : x i ^ 2 ≤ x ⬝ᵥ x := by
      have hle := Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)
      simpa [dotProduct, sq] using hle
    have hsq_le_one : x i ^ 2 ≤ 1 := by linarith
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  exact (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset hclosed hsub

/-- Compactness of the image of `exFeasibleSet n` in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_toLp_exFeasibleSet (n : ℕ) :
    IsCompact ((WithLp.toLp 2) '' exFeasibleSet n) :=
  (isCompact_exFeasibleSet n).image (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ))

/-- Convexity of the image of `exFeasibleSet n` in `EuclideanSpace ℝ (Fin n)`. -/
theorem convex_toLp_exFeasibleSet (n : ℕ) :
    Convex ℝ ((WithLp.toLp 2) '' exFeasibleSet n) :=
  (convex_exFeasibleSet n).linear_image (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap

end ExampleDataAndFeasibility

/-! ### Unique Global Optimality, Projection Property, Slater Regularity, and KKT Verification -/

section OptimalityAndProjection

variable {n : ℕ}

/-- The candidate optimal solution $\overline{x} = -\frac{1}{\sqrt{2n}} s \in \mathbb{R}^n$. -/
def exOptPt (n : ℕ) : Fin n → ℝ :=
  -(1 / Real.sqrt (2 * (n : ℝ))) • onesVec n

/-- Definitional expansion of `exOptPt`. -/
lemma exOptPt_def (n : ℕ) :
    exOptPt n = -(1 / Real.sqrt (2 * (n : ℝ))) • onesVec n := by rfl

/-- Coordinatewise evaluation of `exOptPt`. -/
@[simp, grind =]
lemma exOptPt_apply (n : ℕ) (i : Fin n) :
    exOptPt n i = -(1 / Real.sqrt (2 * (n : ℝ))) := by
  simp [exOptPt_def]

/-- The negated optimal value $\gamma = \sqrt{n / 2} - 1 / 4$. -/
def exGamma (n : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) / 2) - 1 / 4

/-- Definitional expansion of `exGamma`. -/
lemma exGamma_def (n : ℕ) :
    exGamma n = Real.sqrt ((n : ℝ) / 2) - 1 / 4 := by rfl

private lemma two_mul_nat_pos {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < 2 * (n : ℝ) := by
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  linarith

private lemma nat_div_two_pos {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < (n : ℝ) / 2 := by
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  linarith

private lemma inv_sqrt_two_mul_nat_eq {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / Real.sqrt (2 * (n : ℝ)) = Real.sqrt ((n : ℝ) / 2) := by
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := two_mul_nat_pos hn
  have hsqrt_ne : Real.sqrt (2 * (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr h2n_pos).ne'
  apply (div_eq_iff hsqrt_ne).mpr
  rw [← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg n) (by norm_num))]
  have hprod : (n : ℝ) / 2 * (2 * (n : ℝ)) = (n : ℝ) ^ 2 := by ring
  rw [hprod, Real.sqrt_sq (Nat.cast_nonneg n)]

private lemma exOptPt_dotProduct_self {n : ℕ} (hn : 1 ≤ n) :
    exOptPt n ⬝ᵥ exOptPt n = 1 / 2 := by
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := two_mul_nat_pos hn
  have hsq : Real.sqrt (2 * (n : ℝ)) ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt h2n_pos.le
  have hne : (n : ℝ) ≠ 0 := by linarith
  simp only [exOptPt_def, smul_dotProduct, dotProduct_smul, onesVec_dotProduct_self, smul_eq_mul]
  have hsqrt_ne : Real.sqrt (2 * (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr h2n_pos).ne'
  field_simp [hsqrt_ne, hne]
  linear_combination -hsq

private lemma sum_exOptPt {n : ℕ} (hn : 1 ≤ n) :
    (∑ i : Fin n, exOptPt n i) = -Real.sqrt ((n : ℝ) / 2) := by
  simp only [exOptPt_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← inv_sqrt_two_mul_nat_eq hn]
  ring

private lemma sqrt_nat_div_two_gt_half {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) < Real.sqrt ((n : ℝ) / 2) := by
  have hle : (1 / 2 : ℝ) ≤ (n : ℝ) / 2 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have hlt : (1 / 2 : ℝ) ^ 2 < (n : ℝ) / 2 := by linarith
  exact (Real.lt_sqrt (by norm_num)).mpr hlt

/-- For `1 ≤ n`, `exOptPt n` is one-sided robust feasible for the Jeyakumar--Li counterexample. -/
theorem exOptPt_isOneSidedFeasible {n : ℕ} (hn : 1 ≤ n) :
    IsOneSidedFeasible ((2 : ℝ) • 1) ((2 : ℝ) • 1) (onesVec n) (onesVec n) 1 (-1) 1 (-1) 1
      (exOptPt n) := by
  rw [ex_isOneSidedFeasible_iff, exOptPt_dotProduct_self hn, sum_exOptPt hn]
  have hpos : (0 : ℝ) < Real.sqrt ((n : ℝ) / 2) := Real.sqrt_pos.mpr (nat_div_two_pos hn)
  exact ⟨by norm_num, by linarith, by linarith⟩

/-- Membership of `exOptPt n` in `exFeasibleSet n` when `1 ≤ n`. -/
theorem exOptPt_mem_exFeasibleSet {n : ℕ} (hn : 1 ≤ n) :
    exOptPt n ∈ exFeasibleSet n :=
  mem_exFeasibleSet_iff.mpr (exOptPt_isOneSidedFeasible hn)

/-- Exact evaluation of `-quadObj 1 (onesVec n) (exOptPt n)`: for `1 ≤ n`,
`exGamma n = -quadObj 1 (onesVec n) (exOptPt n)`. -/
theorem exGamma_eq_neg_exObj {n : ℕ} (hn : 1 ≤ n) :
    exGamma n = -quadObj (1 : Matrix (Fin n) (Fin n) ℝ) (onesVec n) (exOptPt n) := by
  rw [exGamma_def, ← exObj_apply, exObj_eq, exOptPt_dotProduct_self hn, sum_exOptPt hn]
  ring

/-- **Exact quadratic objective gap identity**: for `1 ≤ n` and every `x : Fin n → ℝ`,
`quadObj 1 (onesVec n) x - quadObj 1 (onesVec n) (exOptPt n)` decomposes as
`√(n / 2) * ‖x - exOptPt n‖² + (√(n / 2) - 1 / 2) * (1 / 2 - ‖x‖²)`. -/
theorem exObj_sub_exObj_exOptPt {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    quadObj (1 : Matrix (Fin n) (Fin n) ℝ) (onesVec n) x -
        quadObj (1 : Matrix (Fin n) (Fin n) ℝ) (onesVec n) (exOptPt n) =
      Real.sqrt ((n : ℝ) / 2) * ((x - exOptPt n) ⬝ᵥ (x - exOptPt n)) +
        (Real.sqrt ((n : ℝ) / 2) - 1 / 2) * (1 / 2 - x ⬝ᵥ x) := by
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := two_mul_nat_pos hn
  have hsqrt_ne : Real.sqrt (2 * (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr h2n_pos).ne'
  have hprod : Real.sqrt ((n : ℝ) / 2) * (Real.sqrt (2 * (n : ℝ)))⁻¹ = 1 / 2 := by
    have hmul : Real.sqrt ((n : ℝ) / 2) * Real.sqrt (2 * (n : ℝ)) = (n : ℝ) := by
      have hdiv := inv_sqrt_two_mul_nat_eq hn
      exact ((div_eq_iff hsqrt_ne).mp hdiv).symm
    have hsq : Real.sqrt (2 * (n : ℝ)) ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt h2n_pos.le
    have hn_ne : (n : ℝ) ≠ 0 := by linarith
    calc
      Real.sqrt ((n : ℝ) / 2) * (Real.sqrt (2 * (n : ℝ)))⁻¹ =
          (Real.sqrt ((n : ℝ) / 2) * Real.sqrt (2 * (n : ℝ))) /
            (Real.sqrt (2 * (n : ℝ)) ^ 2) := by
        field_simp [hsqrt_ne]
      _ = (n : ℝ) / (2 * (n : ℝ)) := by rw [hmul, hsq]
      _ = 1 / 2 := by field_simp [hn_ne]
  have hcross : x ⬝ᵥ exOptPt n = -(Real.sqrt (2 * (n : ℝ)))⁻¹ * (∑ i : Fin n, x i) := by
    simp [exOptPt_def, dotProduct_smul, dotProduct_onesVec]
  have hdiff : (x - exOptPt n) ⬝ᵥ (x - exOptPt n) =
      x ⬝ᵥ x + 2 * (Real.sqrt (2 * (n : ℝ)))⁻¹ * (∑ i : Fin n, x i) + 1 / 2 := by
    simp only [sub_dotProduct, dotProduct_sub]
    rw [dotProduct_comm (exOptPt n) x, hcross, exOptPt_dotProduct_self hn]
    ring
  rw [← exObj_apply, ← exObj_apply, exObj_eq x, exObj_eq (exOptPt n),
    exOptPt_dotProduct_self hn, sum_exOptPt hn, hdiff]
  linear_combination -2 * (∑ i : Fin n, x i) * hprod

/-- **Global robust optimality of `exOptPt n`**: for `1 ≤ n`, `exOptPt n` is a global robust
optimal solution of the Jeyakumar--Li one-sided problem. -/
theorem exOptPt_isOneSidedOptimal {n : ℕ} (hn : 1 ≤ n) :
    IsOneSidedOptimal (1 : Matrix (Fin n) (Fin n) ℝ) ((2 : ℝ) • 1) ((2 : ℝ) • 1)
      (onesVec n) (onesVec n) (onesVec n) 1 (-1) 1 (-1) 1 (exOptPt n) := by
  rw [isOneSidedOptimal_iff]
  refine ⟨exOptPt_isOneSidedFeasible hn, fun x hx ↦ ?_⟩
  have hc1 := (ex_isOneSidedFeasible_iff.mp hx).1
  have hgap := exObj_sub_exObj_exOptPt hn x
  have hsqrt_pos : (0 : ℝ) < Real.sqrt ((n : ℝ) / 2) := Real.sqrt_pos.mpr (nat_div_two_pos hn)
  have hsqrt_half : (0 : ℝ) ≤ Real.sqrt ((n : ℝ) / 2) - 1 / 2 := by
    linarith [sqrt_nat_div_two_gt_half hn]
  have hnorm_nn : 0 ≤ (x - exOptPt n) ⬝ᵥ (x - exOptPt n) :=
    dotProduct_self_star_nonneg (x - exOptPt n)
  have h1 : 0 ≤ Real.sqrt ((n : ℝ) / 2) * ((x - exOptPt n) ⬝ᵥ (x - exOptPt n)) :=
    mul_nonneg hsqrt_pos.le hnorm_nn
  have h2 : 0 ≤ (Real.sqrt ((n : ℝ) / 2) - 1 / 2) * (1 / 2 - x ⬝ᵥ x) :=
    mul_nonneg hsqrt_half (by linarith)
  linarith

/-- **Unique global robust optimality of `exOptPt n`**: for `1 ≤ n`, `exOptPt n` is feasible and
strictly dominates every other feasible vector `x ≠ exOptPt n`. -/
theorem exOptPt_isUniqueOptimal {n : ℕ} (hn : 1 ≤ n) :
    IsOneSidedFeasible ((2 : ℝ) • 1) ((2 : ℝ) • 1) (onesVec n) (onesVec n) 1 (-1) 1 (-1) 1
        (exOptPt n) ∧
      ∀ x : Fin n → ℝ,
        IsOneSidedFeasible ((2 : ℝ) • 1) ((2 : ℝ) • 1) (onesVec n) (onesVec n) 1 (-1) 1 (-1) 1 x →
          x ≠ exOptPt n →
            quadObj (1 : Matrix (Fin n) (Fin n) ℝ) (onesVec n) (exOptPt n) <
              quadObj (1 : Matrix (Fin n) (Fin n) ℝ) (onesVec n) x := by
  refine ⟨exOptPt_isOneSidedFeasible hn, fun x hx hne ↦ ?_⟩
  have hc1 := (ex_isOneSidedFeasible_iff.mp hx).1
  have hgap := exObj_sub_exObj_exOptPt hn x
  have hsqrt_pos : (0 : ℝ) < Real.sqrt ((n : ℝ) / 2) := Real.sqrt_pos.mpr (nat_div_two_pos hn)
  have hsqrt_half : (0 : ℝ) ≤ Real.sqrt ((n : ℝ) / 2) - 1 / 2 := by
    linarith [sqrt_nat_div_two_gt_half hn]
  have hsub_ne : x - exOptPt n ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨i, hi⟩ : ∃ i : Fin n, (x - exOptPt n) i ≠ 0 := Function.ne_iff.mp hsub_ne
  have hnorm_pos : 0 < (x - exOptPt n) ⬝ᵥ (x - exOptPt n) :=
    lt_of_lt_of_le (mul_self_pos.mpr hi)
      (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg ((x - exOptPt n) j)) (Finset.mem_univ i))
  have h1 : 0 < Real.sqrt ((n : ℝ) / 2) * ((x - exOptPt n) ⬝ᵥ (x - exOptPt n)) :=
    mul_pos hsqrt_pos hnorm_pos
  have h2 : 0 ≤ (Real.sqrt ((n : ℝ) / 2) - 1 / 2) * (1 / 2 - x ⬝ᵥ x) :=
    mul_nonneg hsqrt_half (by linarith)
  linarith

/-- **Euclidean nearest-point (projection) characterization of `exOptPt n`**: for `1 ≤ n`,
`WithLp.toLp 2 (exOptPt n)` is the unique Euclidean nearest point in `exFeasibleSet n` to
`WithLp.toLp 2 (-onesVec n)`, with strict distance inequality for every `x ∈ exFeasibleSet n`
satisfying `x ≠ exOptPt n`. -/
theorem exOptPt_isNearestPoint {n : ℕ} (hn : 1 ≤ n) :
    exOptPt n ∈ exFeasibleSet n ∧
      (∀ x ∈ exFeasibleSet n,
        dist (WithLp.toLp 2 (exOptPt n)) (WithLp.toLp 2 (-onesVec n)) ≤
          dist (WithLp.toLp 2 x) (WithLp.toLp 2 (-onesVec n))) ∧
      (∀ x ∈ exFeasibleSet n, x ≠ exOptPt n →
        dist (WithLp.toLp 2 (exOptPt n)) (WithLp.toLp 2 (-onesVec n)) <
          dist (WithLp.toLp 2 x) (WithLp.toLp 2 (-onesVec n))) := by
  have hdist_sq : ∀ z : Fin n → ℝ,
      dist (WithLp.toLp 2 z) (WithLp.toLp 2 (-onesVec n)) ^ 2 =
        2 * quadObj (1 : Matrix (Fin n) (Fin n) ℝ) (onesVec n) z + (n : ℝ) := fun z ↦ by
    have hnorm : dist (WithLp.toLp 2 z) (WithLp.toLp 2 (-onesVec n)) =
        ‖WithLp.toLp 2 (z + onesVec n)‖ := by
      rw [dist_eq_norm, ← WithLp.toLp_sub, sub_neg_eq_add]
    rw [hnorm]
    linarith [exObj_eq_half_norm_sq z]
  refine ⟨exOptPt_mem_exFeasibleSet hn, fun x hx ↦ ?_, fun x hx hne ↦ ?_⟩
  · have hobj := (isOneSidedOptimal_iff.mp (exOptPt_isOneSidedOptimal hn)).2 x
      (mem_exFeasibleSet_iff.mp hx)
    have hsq_le :
        dist (WithLp.toLp 2 (exOptPt n)) (WithLp.toLp 2 (-onesVec n)) ^ 2 ≤
          dist (WithLp.toLp 2 x) (WithLp.toLp 2 (-onesVec n)) ^ 2 := by
      rw [hdist_sq, hdist_sq]
      linarith
    exact le_of_sq_le_sq hsq_le dist_nonneg
  · have hobj := (exOptPt_isUniqueOptimal hn).2 x (mem_exFeasibleSet_iff.mp hx) hne
    have hsq_lt :
        dist (WithLp.toLp 2 (exOptPt n)) (WithLp.toLp 2 (-onesVec n)) ^ 2 <
          dist (WithLp.toLp 2 x) (WithLp.toLp 2 (-onesVec n)) ^ 2 := by
      rw [hdist_sq, hdist_sq]
      linarith
    nlinarith [(dist_nonneg : 0 ≤ dist (WithLp.toLp 2 (exOptPt n)) (WithLp.toLp 2 (-onesVec n))),
      (dist_nonneg : 0 ≤ dist (WithLp.toLp 2 x) (WithLp.toLp 2 (-onesVec n)))]

/-- **Strict one-sided Slater regularity at $x_0 = 0$**: for all $\mu, \delta \in [-1, 1]$,
$g(0, \mu, \delta) = -1 < 0$, hence `HasOneSidedSlater` holds for every dimension `n : ℕ`. -/
theorem ex_hasOneSidedSlater (n : ℕ) :
    HasOneSidedSlater ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
      ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) (onesVec n) (onesVec n) 1 (-1) 1 (-1) 1 := by
  refine hasOneSidedSlater_iff.mpr ⟨0, fun μ _ δ _ ↦ ?_⟩
  rw [paramConstraint_zero]
  norm_num

private lemma posDef_smul_one {n : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.smul c), fun x hx ↦ ?_⟩
  simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  obtain ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ 0 := Function.ne_iff.mp hx
  have hxi : 0 < x i * x i := mul_self_pos.mpr hi
  have hx_pos : 0 < x ⬝ᵥ x :=
    lt_of_lt_of_le hxi
      (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i))
  exact mul_pos hc hx_pos

/-- **Explicit KKT optimality certificate for `exOptPt n`**: for `1 ≤ n`, the multiplier
`lam = Real.sqrt ((n : ℝ) / 2) / 2 - 1 / 4 > 0` and active worst-case parameters `μ = 1 ∈ [-1, 1]`,
`δ = -1 ∈ [-1, 1]` satisfy all KKT conditions of `oneSided_robust_optimality_iff` at `exOptPt n`. -/
theorem exOptPt_kkt_certificate {n : ℕ} (hn : 1 ≤ n) :
    let lam : ℝ := Real.sqrt ((n : ℝ) / 2) / 2 - 1 / 4
    0 < lam ∧ (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧ (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧
      ((1 : Matrix (Fin n) (Fin n) ℝ) +
          lam • (((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) +
            (1 : ℝ) • ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)))) *ᵥ exOptPt n =
        -(onesVec n + lam • (onesVec n + (-1 : ℝ) • onesVec n)) ∧
      lam * (paramConstraint ((2 : ℝ) • 1) ((2 : ℝ) • 1) (onesVec n) (onesVec n)
          1 (-1) (exOptPt n) - 1) = 0 ∧
      ((1 : Matrix (Fin n) (Fin n) ℝ) +
          lam • (((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) +
            (1 : ℝ) • ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)))).PosDef ∧
      ((1 : Matrix (Fin n) (Fin n) ℝ) +
          lam • (((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) +
            (1 : ℝ) • ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)))).PosSemidef := by
  intro lam
  have hgt : (1 / 2 : ℝ) < Real.sqrt ((n : ℝ) / 2) := sqrt_nat_div_two_gt_half hn
  have hlam_pos : 0 < lam := by dsimp [lam]; linarith
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := two_mul_nat_pos hn
  have hsqrt_ne : Real.sqrt (2 * (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr h2n_pos).ne'
  have hprod : (1 + 4 * lam) * (1 / Real.sqrt (2 * (n : ℝ))) = 1 := by
    have hcoef : 1 + 4 * lam = 2 * Real.sqrt ((n : ℝ) / 2) := by dsimp [lam]; ring
    rw [hcoef, ← inv_sqrt_two_mul_nat_eq hn]
    have hsq : Real.sqrt (2 * (n : ℝ)) ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt h2n_pos.le
    have hn_ne : (n : ℝ) ≠ 0 := by linarith
    have hmul : 2 * ((n : ℝ) / Real.sqrt (2 * (n : ℝ))) * (1 / Real.sqrt (2 * (n : ℝ))) =
        2 * (n : ℝ) / (Real.sqrt (2 * (n : ℝ)) ^ 2) := by
      field_simp [hsqrt_ne]
    rw [hmul, hsq, div_self h2n_pos.ne']
  have hQ_eq :
      (1 : Matrix (Fin n) (Fin n) ℝ) +
          lam • (((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) +
            (1 : ℝ) • ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) =
        (1 + 4 * lam) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hstat :
      ((1 : Matrix (Fin n) (Fin n) ℝ) +
          lam • (((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) +
            (1 : ℝ) • ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)))) *ᵥ exOptPt n =
        -(onesVec n + lam • (onesVec n + (-1 : ℝ) • onesVec n)) := by
    rw [hQ_eq]
    ext i
    simp only [exOptPt_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, Pi.neg_apply,
      Pi.add_apply, onesVec_apply, smul_eq_mul]
    linear_combination -hprod
  have hcomp :
      lam * (paramConstraint ((2 : ℝ) • 1) ((2 : ℝ) • 1) (onesVec n) (onesVec n)
          1 (-1) (exOptPt n) - 1) = 0 := by
    rw [← exParamG_apply, exParamG_eq, exOptPt_dotProduct_self hn]
    ring
  have hpd :
      ((1 : Matrix (Fin n) (Fin n) ℝ) +
          lam • (((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) +
            (1 : ℝ) • ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)))).PosDef := by
    rw [hQ_eq]
    exact posDef_smul_one (by linarith)
  exact ⟨hlam_pos, ⟨by norm_num, le_rfl⟩, ⟨le_rfl, by norm_num⟩, hstat, hcomp, hpd,
    hpd.posSemidef⟩

end OptimalityAndProjection

/-! ### Homogenized Matrices $H_0, \dots, H_4$, Positive-Definite Pencil, and Image Convexity -/

section HomogenizedMatricesAndConvexity

variable {n : ℕ}

/-- The homogenized objective matrix
$H_0 = \begin{pmatrix} I_n & s \\ s^\top & 2\gamma \end{pmatrix}$ of the Jeyakumar--Li
counterexample. -/
def exH0 (n : ℕ) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  homogObjMatrix (1 : Matrix (Fin n) (Fin n) ℝ) (onesVec n) (exGamma n)

/-- Definitional expansion of `exH0`. -/
lemma exH0_def (n : ℕ) :
    exH0 n = homogObjMatrix (1 : Matrix (Fin n) (Fin n) ℝ) (onesVec n) (exGamma n) := by rfl

/-- Explicit `Matrix.homogQuadMatrix` representation of `exH0`. -/
theorem exH0_eq_homogQuadMatrix (n : ℕ) :
    exH0 n = Matrix.homogQuadMatrix (1 : Matrix (Fin n) (Fin n) ℝ) (onesVec n)
      (2 * exGamma n) := by
  rw [exH0_def, homogObjMatrix_def]

/-- The first homogenized corner matrix $H_1 = H_{1, 1_\beta}$ of the Jeyakumar--Li
counterexample. -/
def exH1 (n : ℕ) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  cornerH1 ((2 : ℝ) • 1) ((2 : ℝ) • 1) (onesVec n) (onesVec n) (-1) (-1) 1

/-- Definitional expansion of `exH1`. -/
lemma exH1_def (n : ℕ) :
    exH1 n = cornerH1 ((2 : ℝ) • 1) ((2 : ℝ) • 1) (onesVec n) (onesVec n) (-1) (-1) 1 := by rfl

/-- Explicit block representation $H_1 = \begin{pmatrix} 0 & 0 \\ 0^\top & -2 \end{pmatrix}$. -/
theorem exH1_eq_homogQuadMatrix (n : ℕ) :
    exH1 n = Matrix.homogQuadMatrix (0 : Matrix (Fin n) (Fin n) ℝ) (0 : Fin n → ℝ) (-2) := by
  rw [exH1_def, cornerH1_eq_homogQuadMatrix]
  congr 1
  · ext i j; simp
  · ext i; simp
  · norm_num

/-- The second homogenized corner matrix $H_2 = H_{2, 2_\beta}$ of the Jeyakumar--Li
counterexample. -/
def exH2 (n : ℕ) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  cornerH2 ((2 : ℝ) • 1) ((2 : ℝ) • 1) (onesVec n) (onesVec n) 1 1 1

/-- Definitional expansion of `exH2`. -/
lemma exH2_def (n : ℕ) :
    exH2 n = cornerH2 ((2 : ℝ) • 1) ((2 : ℝ) • 1) (onesVec n) (onesVec n) 1 1 1 := by rfl

/-- Explicit block representation
$H_2 = \begin{pmatrix} 4 I_n & 2 s \\ 2 s^\top & -2 \end{pmatrix}$. -/
theorem exH2_eq_homogQuadMatrix (n : ℕ) :
    exH2 n = Matrix.homogQuadMatrix ((4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
      ((2 : ℝ) • onesVec n) (-2) := by
  rw [exH2_def, cornerH2_eq_homogQuadMatrix]
  congr 1
  · ext i j; simp; ring
  · ext i; simp; ring
  · norm_num

/-- The third homogenized corner matrix $H_3 = H_{1, 2_\beta}$ of the Jeyakumar--Li
counterexample. -/
def exH3 (n : ℕ) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  cornerH3 ((2 : ℝ) • 1) ((2 : ℝ) • 1) (onesVec n) (onesVec n) (-1) 1 1

/-- Definitional expansion of `exH3`. -/
lemma exH3_def (n : ℕ) :
    exH3 n = cornerH3 ((2 : ℝ) • 1) ((2 : ℝ) • 1) (onesVec n) (onesVec n) (-1) 1 1 := by rfl

/-- Explicit block representation
$H_3 = \begin{pmatrix} 0 & 2 s \\ 2 s^\top & -2 \end{pmatrix}$. -/
theorem exH3_eq_homogQuadMatrix (n : ℕ) :
    exH3 n = Matrix.homogQuadMatrix (0 : Matrix (Fin n) (Fin n) ℝ)
      ((2 : ℝ) • onesVec n) (-2) := by
  rw [exH3_def, cornerH3_eq_homogQuadMatrix]
  congr 1
  · ext i j; simp
  · ext i; simp; ring
  · norm_num

/-- The fourth homogenized corner matrix $H_4 = H_{2, 1_\beta}$ of the Jeyakumar--Li
counterexample. -/
def exH4 (n : ℕ) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  cornerH4 ((2 : ℝ) • 1) ((2 : ℝ) • 1) (onesVec n) (onesVec n) 1 (-1) 1

/-- Definitional expansion of `exH4`. -/
lemma exH4_def (n : ℕ) :
    exH4 n = cornerH4 ((2 : ℝ) • 1) ((2 : ℝ) • 1) (onesVec n) (onesVec n) 1 (-1) 1 := by rfl

/-- Explicit block representation
$H_4 = \begin{pmatrix} 4 I_n & 0 \\ 0^\top & -2 \end{pmatrix}$. -/
theorem exH4_eq_homogQuadMatrix (n : ℕ) :
    exH4 n = Matrix.homogQuadMatrix ((4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
      (0 : Fin n → ℝ) (-2) := by
  rw [exH4_def, cornerH4_eq_homogQuadMatrix]
  congr 1
  · ext i j; simp; ring
  · ext i; simp
  · norm_num

/-- **Positive-definite pencil identity**:
`-2 • exH0 n + (-2 - 2 * exGamma n) • exH1 n + exH2 n = Matrix.homogQuadMatrix (2 • 1) 0 2`. -/
theorem ex_posDef_combo (n : ℕ) :
    (-2 : ℝ) • exH0 n + (-2 - 2 * exGamma n) • exH1 n + exH2 n =
      Matrix.homogQuadMatrix ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) (0 : Fin n → ℝ) 2 := by
  rw [exH0_eq_homogQuadMatrix, exH1_eq_homogQuadMatrix, exH2_eq_homogQuadMatrix,
    ← Matrix.homogQuadMatrix_smul, ← Matrix.homogQuadMatrix_smul,
    ← Matrix.homogQuadMatrix_add, ← Matrix.homogQuadMatrix_add]
  congr 1
  · ext i j; simp; ring
  · ext i; simp
  · ring

/-- **Positive definiteness of `-2 H₀ + (-2 - 2γ) H₁ + H₂`**: for every `n : ℕ`, the linear
combination `(-2 : ℝ) • exH0 n + (-2 - 2 * exGamma n) • exH1 n + exH2 n` is positive definite on
`Fin n ⊕ Unit → ℝ`. -/
theorem ex_posDef_combo_posDef (n : ℕ) :
    ((-2 : ℝ) • exH0 n + (-2 - 2 * exGamma n) • exH1 n + exH2 n).PosDef := by
  rw [ex_posDef_combo, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr
    ((Matrix.isSymm_one.smul (2 : ℝ)).homogQuadMatrix 0 2), fun y hy ↦ ?_⟩
  simp only [star_trivial]
  let x : Fin n → ℝ := y ∘ Sum.inl
  let t : ℝ := y (Sum.inr ())
  have hy_eq : y = x ⊕ᵥ fun _ : Unit ↦ t := by ext (i | ⟨⟩) <;> rfl
  rw [hy_eq, Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, zero_dotProduct, smul_eq_mul,
    mul_zero, add_zero]
  obtain ⟨k, hk⟩ : ∃ k : Fin n ⊕ Unit, y k ≠ 0 := Function.ne_iff.mp hy
  rcases k with i | ⟨⟩
  · have hxi : 0 < x i * x i := mul_self_pos.mpr hk
    have hx_pos : 0 < x ⬝ᵥ x :=
      lt_of_lt_of_le hxi
        (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i))
    have ht_nn : 0 ≤ t ^ 2 := sq_nonneg t
    linarith
  · have ht_pos : 0 < t ^ 2 := sq_pos_of_ne_zero hk
    have hx_nn : 0 ≤ x ⬝ᵥ x := dotProduct_self_star_nonneg x
    linarith

/-- **Convexity of the three-matrix homogeneous quadratic image `(H₀, H₁, H₂)`**: when `3 ≤ n`
(and in particular when `5 ≤ n`), the joint range
`Set.range fun y ↦ ![y ⬝ᵥ exH0 n *ᵥ y, y ⬝ᵥ exH1 n *ᵥ y, y ⬝ᵥ exH2 n *ᵥ y]` is convex in
`Fin 3 → ℝ`. -/
theorem ex_convex_triple_range_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    Convex ℝ (Set.range fun y : Fin n ⊕ Unit → ℝ ↦
      ![y ⬝ᵥ exH0 n *ᵥ y, y ⬝ᵥ exH1 n *ᵥ y, y ⬝ᵥ exH2 n *ᵥ y]) := by
  have hmap :
      (fun y : Fin n ⊕ Unit → ℝ ↦ ![y ⬝ᵥ exH0 n *ᵥ y, y ⬝ᵥ exH1 n *ᵥ y, y ⬝ᵥ exH2 n *ᵥ y]) =
        liftedQuadMap
          ![(1 : Matrix (Fin n) (Fin n) ℝ), 0, (4 : ℝ) • 1]
          ![onesVec n, 0, (2 : ℝ) • onesVec n]
          ![exGamma n, -1, -1] := by
    have hneg : (2 : ℝ) * (-1) = -2 := by norm_num
    ext y j
    fin_cases j <;>
      simp [liftedQuadMap_apply, liftedQuadComp_apply, blockMatrix_def, exH0_eq_homogQuadMatrix,
        exH1_eq_homogQuadMatrix, exH2_eq_homogQuadMatrix, hneg]
  rw [hmap]
  refine convex_range_liftedQuadMap_of_posDef_smul (m := 2) hn _ _ _ ![0, 4] Matrix.PosDef.one
    (fun i ↦ ?_)
  fin_cases i <;> simp

/-- **Convexity of the three-matrix homogeneous quadratic image `(H₀, H₁, H₂)` for `5 ≤ n`**:
specialization of `ex_convex_triple_range_of_three_le` to the dimension regime `5 ≤ n`. -/
theorem ex_convex_triple_range {n : ℕ} (hn : 5 ≤ n) :
    Convex ℝ (Set.range fun y : Fin n ⊕ Unit → ℝ ↦
      ![y ⬝ᵥ exH0 n *ᵥ y, y ⬝ᵥ exH1 n *ᵥ y, y ⬝ᵥ exH2 n *ᵥ y]) :=
  ex_convex_triple_range_of_three_le (by omega)

/-- **Convexity of the five-matrix homogeneous quadratic image (`omegaMuBetaMap`) for `5 ≤ n`**:
for `5 ≤ n`, the joint range of `omegaMuBetaMap` for the Jeyakumar--Li counterexample data is
convex in `Fin 5 → ℝ`. -/
theorem ex_convex_five_range {n : ℕ} (hn : 5 ≤ n) :
    Convex ℝ (Set.range (omegaMuBetaMap (1 : Matrix (Fin n) (Fin n) ℝ) ((2 : ℝ) • 1) ((2 : ℝ) • 1)
      (onesVec n) (onesVec n) (onesVec n) (exGamma n) 1 (-1) 1 (-1) 1)) :=
  convex_range_omegaMuBetaMap_of_posDef_smul hn Matrix.PosDef.one rfl rfl
    (onesVec n) (onesVec n) (onesVec n) (exGamma n) 1 (-1) 1 (-1) 1

/-- **Convexity of the `(H₀, H₁, H₂, H₃, H₄)`-ordered homogeneous quadratic image for `5 ≤ n`**. -/
theorem ex_convex_cornerHMap_range {n : ℕ} (hn : 5 ≤ n) :
    Convex ℝ (Set.range fun y : Fin n ⊕ Unit → ℝ ↦
      ![y ⬝ᵥ exH0 n *ᵥ y, y ⬝ᵥ exH1 n *ᵥ y, y ⬝ᵥ exH2 n *ᵥ y,
        y ⬝ᵥ exH3 n *ᵥ y, y ⬝ᵥ exH4 n *ᵥ y]) := by
  have heq :
      (fun y : Fin n ⊕ Unit → ℝ ↦
          ![y ⬝ᵥ exH0 n *ᵥ y, y ⬝ᵥ exH1 n *ᵥ y, y ⬝ᵥ exH2 n *ᵥ y,
            y ⬝ᵥ exH3 n *ᵥ y, y ⬝ᵥ exH4 n *ᵥ y]) =
        cornerHMap (1 : Matrix (Fin n) (Fin n) ℝ) ((2 : ℝ) • 1) ((2 : ℝ) • 1)
          (onesVec n) (onesVec n) (onesVec n) (exGamma n) 1 (-1) 1 (-1) 1 := by
    ext y j
    fin_cases j <;>
      simp [cornerHMap_apply, exH0_def, exH1_def, exH2_def, exH3_def, exH4_def]
  rw [heq, ← convex_range_omegaMuBetaMap_iff_convex_range_cornerHMap]
  exact ex_convex_five_range hn

/-- **Convexity of $\Omega_\mu^\beta$ for `5 ≤ n`** in the Jeyakumar--Li counterexample. -/
theorem ex_convex_omegaMuBeta {n : ℕ} (hn : 5 ≤ n) :
    Convex ℝ (omegaMuBeta (1 : Matrix (Fin n) (Fin n) ℝ) ((2 : ℝ) • 1) ((2 : ℝ) • 1)
      (onesVec n) (onesVec n) (onesVec n) (exGamma n) 1 (-1) 1 (-1) 1) :=
  convex_omegaMuBeta_of_posDef_smul hn Matrix.PosDef.one rfl rfl
    (onesVec n) (onesVec n) (onesVec n) (exGamma n) 1 (-1) 1 (-1) 1

/-- **Convexity of $\Omega_W^\beta$ for `5 ≤ n`** in the Jeyakumar--Li counterexample. -/
theorem ex_convex_omegaWBeta {n : ℕ} (hn : 5 ≤ n) :
    Convex ℝ (omegaWBeta (1 : Matrix (Fin n) (Fin n) ℝ) ((2 : ℝ) • 1) ((2 : ℝ) • 1)
      (onesVec n) (onesVec n) (onesVec n) (exGamma n) 1 (-1) 1 (-1) 1) :=
  convex_omegaWBeta_of_posDef_smul hn Matrix.PosDef.one rfl rfl
    (onesVec n) (onesVec n) (onesVec n) (exGamma n) 1 (by norm_num) (-1) 1

/-- Instantiation of the necessary and sufficient global optimality characterization
(`oneSided_robust_optimality_iff`) on `exOptPt n` for `5 ≤ n`. -/
theorem exOptPt_optimality_iff_kkt {n : ℕ} (hn : 5 ≤ n) :
    IsOneSidedOptimal (1 : Matrix (Fin n) (Fin n) ℝ) ((2 : ℝ) • 1) ((2 : ℝ) • 1)
        (onesVec n) (onesVec n) (onesVec n) 1 (-1) 1 (-1) 1 (exOptPt n) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ ∃ μ ∈ Set.Icc (-1 : ℝ) 1, ∃ δ ∈ Set.Icc (-1 : ℝ) 1,
        ((1 : Matrix (Fin n) (Fin n) ℝ) +
            lam • (((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) +
              μ • ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)))) *ᵥ exOptPt n =
          -(onesVec n + lam • (onesVec n + δ • onesVec n)) ∧
        lam * (paramConstraint ((2 : ℝ) • 1) ((2 : ℝ) • 1) (onesVec n) (onesVec n)
            μ δ (exOptPt n) - 1) = 0 ∧
        ((1 : Matrix (Fin n) (Fin n) ℝ) +
            lam • (((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) +
              μ • ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)))).PosSemidef := by
  have hn1 : 1 ≤ n := by omega
  have hΩ :
      Convex ℝ (omegaWBeta (1 : Matrix (Fin n) (Fin n) ℝ) ((2 : ℝ) • 1) ((2 : ℝ) • 1)
        (onesVec n) (onesVec n) (onesVec n)
        (-quadObj (1 : Matrix (Fin n) (Fin n) ℝ) (onesVec n) (exOptPt n))
        1 (-1) 1 (-1) 1) := by
    rw [← exGamma_eq_neg_exObj hn1]
    exact ex_convex_omegaWBeta hn
  exact oneSided_robust_optimality_iff Matrix.isSymm_one (Matrix.isSymm_one.smul 2)
    (Matrix.isSymm_one.smul 2) (by norm_num) (by norm_num)
    (exOptPt_isOneSidedFeasible hn1) hΩ (ex_hasOneSidedSlater n)

end HomogenizedMatricesAndConvexity

/-! ### Refutation of Jeyakumar--Li's Implication at $y_0 = (-s, 1)$ and Errata Checks -/

section JeyakumarLiRefutationAndErrata

variable {n : ℕ}

/-- **Infeasibility of the strict homogenized one-sided system**: for `1 ≤ n` (and in particular
`5 ≤ n`), the strict homogenized system with $\gamma = \sqrt{n / 2} - 1 / 4$ has no solution
`(x, t) : (Fin n → ℝ) × ℝ`. -/
theorem ex_not_exists_homogOneSidedStrict {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ (x : Fin n → ℝ) (t : ℝ),
      (1 / 2 : ℝ) * (x ⬝ᵥ (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) +
          t * (onesVec n ⬝ᵥ x) + exGamma n * t ^ 2 < 0 ∧
        ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ δ ∈ Set.Icc (-1 : ℝ) 1,
          (1 / 2 : ℝ) *
              (x ⬝ᵥ (((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) +
                μ • ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) *ᵥ x) +
            t * ((onesVec n + δ • onesVec n) ⬝ᵥ x) - 1 * t ^ 2 < 0 := by
  rw [exGamma_eq_neg_exObj hn]
  exact not_exists_homogOneSidedStrict_of_isOneSidedOptimal (by norm_num) (by norm_num)
    (exOptPt_isOneSidedOptimal hn)

/-- Explicit formula for the Jeyakumar--Li nominal matrix $W_1$:
`W₁ = Matrix.homogQuadMatrix (2 • 1) (onesVec n) (-2)`. -/
theorem ex_jeyakumarW1_eq (n : ℕ) :
    jeyakumarW1 ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) (onesVec n) (onesVec n)
        (-1) 1 (-1) 1 1 =
      Matrix.homogQuadMatrix ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) (onesVec n) (-2) := by
  rw [jeyakumarW1_def]
  congr 1
  · ext i; simp
  · norm_num

/-- Explicit formula for the Jeyakumar--Li perturbation matrix $W_2$:
`W₂ = Matrix.homogQuadMatrix (2 • 1) (onesVec n) 0`. -/
theorem ex_jeyakumarW2_eq (n : ℕ) :
    jeyakumarW2 ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) (onesVec n) (-1) 1 (-1) 1 =
      Matrix.homogQuadMatrix ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) (onesVec n) 0 := by
  rw [jeyakumarW2_def]
  congr 1
  ext i
  simp

/-- Explicit block representation of the Jeyakumar--Li affine pencil $W_1 + \mu W_2$:
`W₁ + μ • W₂ = Matrix.homogQuadMatrix ((2 * (1 + μ)) • 1) ((1 + μ) • onesVec n) (-2)`. -/
theorem ex_jeyakumarPencil_eq (n : ℕ) (μ : ℝ) :
    jeyakumarW1 ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) (onesVec n) (onesVec n)
        (-1) 1 (-1) 1 1 +
      μ • jeyakumarW2 ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) (onesVec n) (-1) 1 (-1) 1 =
      Matrix.homogQuadMatrix ((2 * (1 + μ)) • (1 : Matrix (Fin n) (Fin n) ℝ))
        ((1 + μ) • onesVec n) (-2) := by
  rw [ex_jeyakumarW1_eq, ex_jeyakumarW2_eq, ← Matrix.homogQuadMatrix_smul,
    ← Matrix.homogQuadMatrix_add]
  congr 1
  · ext i j; simp; ring
  · ext i; simp
  · ring

/-- **Refutation of the Jeyakumar--Li homogenized pencil implication at $y_0 = (-s, 1)$**: for
`5 ≤ n`, although the strict homogenized system of the one-sided problem has no solution, the
vector `y₀ = (-onesVec n) ⊕ᵥ fun _ : Unit ↦ 1` satisfies both
`(1 / 2) * (y₀ ⬝ᵥ exH0 n *ᵥ y₀) = -(n : ℝ) / 2 + Real.sqrt ((n : ℝ) / 2) - 1 / 4 < 0` and
`(1 / 2) * (y₀ ⬝ᵥ (W₁ + μ • W₂) *ᵥ y₀) = -1 < 0` for every `μ ∈ [-1, 1]` (and indeed every
`μ : ℝ`). -/
theorem ex_jeyakumarPencil_admits_solution {n : ℕ} (hn : 5 ≤ n) :
    let y₀ : Fin n ⊕ Unit → ℝ := (-onesVec n) ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)
    let W₁ := jeyakumarW1 ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) (onesVec n) (onesVec n)
      (-1) 1 (-1) 1 1
    let W₂ := jeyakumarW2 ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) (onesVec n) (-1) 1 (-1) 1
    (1 / 2 : ℝ) * (y₀ ⬝ᵥ exH0 n *ᵥ y₀) =
        -(n : ℝ) / 2 + Real.sqrt ((n : ℝ) / 2) - 1 / 4 ∧
      (1 / 2 : ℝ) * (y₀ ⬝ᵥ exH0 n *ᵥ y₀) < 0 ∧
      (∀ μ ∈ Set.Icc (-1 : ℝ) 1,
        (1 / 2 : ℝ) * (y₀ ⬝ᵥ (W₁ + μ • W₂) *ᵥ y₀) = -1 ∧
          (1 / 2 : ℝ) * (y₀ ⬝ᵥ (W₁ + μ • W₂) *ᵥ y₀) < 0) := by
  intro y₀ W₁ W₂
  have hH0_val :
      (1 / 2 : ℝ) * (y₀ ⬝ᵥ exH0 n *ᵥ y₀) =
        -(n : ℝ) / 2 + Real.sqrt ((n : ℝ) / 2) - 1 / 4 := by
    dsimp [y₀]
    rw [exH0_def, half_sumElim_dotProduct_homogObjMatrix_mulVec, exGamma_def]
    simp only [Matrix.mulVec_neg, Matrix.one_mulVec, neg_dotProduct, dotProduct_neg,
      onesVec_dotProduct_self]
    ring
  have hH0_neg : (1 / 2 : ℝ) * (y₀ ⬝ᵥ exH0 n *ᵥ y₀) < 0 := by
    rw [hH0_val]
    have hn5 : (5 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    have hndiv_nn : (0 : ℝ) ≤ (n : ℝ) / 2 := by linarith
    have hsq_lt : (n : ℝ) / 2 < ((n : ℝ) / 2 + 1 / 4) ^ 2 := by nlinarith
    have hsqrt_lt : Real.sqrt ((n : ℝ) / 2) < (n : ℝ) / 2 + 1 / 4 := by
      have hpos : (0 : ℝ) ≤ (n : ℝ) / 2 + 1 / 4 := by linarith
      nlinarith [Real.sq_sqrt hndiv_nn, Real.sqrt_nonneg ((n : ℝ) / 2)]
    linarith
  refine ⟨hH0_val, hH0_neg, fun μ _ ↦ ?_⟩
  have hW_val : (1 / 2 : ℝ) * (y₀ ⬝ᵥ (W₁ + μ • W₂) *ᵥ y₀) = -1 := by
    dsimp [y₀, W₁, W₂]
    rw [ex_jeyakumarPencil_eq, Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec]
    simp only [Matrix.smul_mulVec, Matrix.mulVec_neg, Matrix.one_mulVec, dotProduct_neg,
      dotProduct_smul, neg_dotProduct, smul_dotProduct, onesVec_dotProduct_self, smul_eq_mul]
    ring
  exact ⟨hW_val, by linarith⟩

/-- **Sign verification for the lower-right entries of `H₃` and `H₄`**: for every `n : ℕ` (with
$\beta = 1$), the lower-right entries of `exH3 n` and `exH4 n` equal `-2` rather than `2 * 1 = 2`,
and for arbitrary matrices, vectors, and nonzero bound `β ≠ 0`, `cornerH3` and `cornerH4` have
lower-right entry `-2 * β ≠ 2 * β`. -/
theorem errata_ex100_H3_H4_bottomRight (n : ℕ) :
    exH3 n (Sum.inr ()) (Sum.inr ()) = -2 ∧
      exH3 n (Sum.inr ()) (Sum.inr ()) ≠ 2 * (1 : ℝ) ∧
      exH4 n (Sum.inr ()) (Sum.inr ()) = -2 ∧
      exH4 n (Sum.inr ()) (Sum.inr ()) ≠ 2 * (1 : ℝ) ∧
      ∀ (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ) (μ₁ μ₂ δ₁ δ₂ β : ℝ),
        β ≠ 0 →
          cornerH3 B₁ B₂ b₁ b₂ μ₁ δ₂ β (Sum.inr ()) (Sum.inr ()) = -2 * β ∧
          cornerH3 B₁ B₂ b₁ b₂ μ₁ δ₂ β (Sum.inr ()) (Sum.inr ()) ≠ 2 * β ∧
          cornerH4 B₁ B₂ b₁ b₂ μ₂ δ₁ β (Sum.inr ()) (Sum.inr ()) = -2 * β ∧
          cornerH4 B₁ B₂ b₁ b₂ μ₂ δ₁ β (Sum.inr ()) (Sum.inr ()) ≠ 2 * β := by
  have h3 : exH3 n (Sum.inr ()) (Sum.inr ()) = -2 := by
    rw [exH3_eq_homogQuadMatrix, Matrix.homogQuadMatrix_inr_inr]
  have h4 : exH4 n (Sum.inr ()) (Sum.inr ()) = -2 := by
    rw [exH4_eq_homogQuadMatrix, Matrix.homogQuadMatrix_inr_inr]
  refine ⟨h3, by rw [h3]; norm_num, h4, by rw [h4]; norm_num,
    fun B₁ B₂ b₁ b₂ μ₁ μ₂ δ₁ δ₂ β hβ ↦ ?_⟩
  have hc3 : cornerH3 B₁ B₂ b₁ b₂ μ₁ δ₂ β (Sum.inr ()) (Sum.inr ()) = -2 * β := by
    rw [cornerH3_eq_homogQuadMatrix, Matrix.homogQuadMatrix_inr_inr]
  have hc4 : cornerH4 B₁ B₂ b₁ b₂ μ₂ δ₁ β (Sum.inr ()) (Sum.inr ()) = -2 * β := by
    rw [cornerH4_eq_homogQuadMatrix, Matrix.homogQuadMatrix_inr_inr]
  refine ⟨hc3, fun heq ↦ hβ ?_, hc4, fun heq ↦ hβ ?_⟩
  · rw [hc3] at heq; linarith
  · rw [hc4] at heq; linarith

/-- **Discrepancy between `(1 / 2) * (-n + 2 * exGamma n)` and omitting the factor of `2` on
`exGamma n`**: for every `n : ℕ` with `1 ≤ n`,
`(1 / 2) * (-n + 2 * exGamma n) - (1 / 2) * (-n + √(n / 2) - 1 / 4) = exGamma n / 2 > 0`, so the
two expressions are unequal for every `n ≥ 1` (including every `n ≥ 5`). -/
theorem errata_ex100_line754_factor_two {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * (-(n : ℝ) + 2 * exGamma n) -
        (1 / 2 : ℝ) * (-(n : ℝ) + Real.sqrt ((n : ℝ) / 2) - 1 / 4) =
      exGamma n / 2 ∧
      0 < exGamma n / 2 ∧
      (1 / 2 : ℝ) * (-(n : ℝ) + 2 * exGamma n) ≠
        (1 / 2 : ℝ) * (-(n : ℝ) + Real.sqrt ((n : ℝ) / 2) - 1 / 4) := by
  have hdiff :
      (1 / 2 : ℝ) * (-(n : ℝ) + 2 * exGamma n) -
          (1 / 2 : ℝ) * (-(n : ℝ) + Real.sqrt ((n : ℝ) / 2) - 1 / 4) =
        exGamma n / 2 := by
    rw [exGamma_def]
    ring
  have hgt : (1 / 2 : ℝ) < Real.sqrt ((n : ℝ) / 2) := sqrt_nat_div_two_gt_half hn
  have hpos : 0 < exGamma n / 2 := by
    rw [exGamma_def]
    linarith
  exact ⟨hdiff, hpos, fun heq ↦ by linarith⟩

end JeyakumarLiRefutationAndErrata

end Papers.arxiv_2210_02369
