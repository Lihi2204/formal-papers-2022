module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ole Løseth Elvetun, Bjørn Fredrik Nielsen,
   "Box constraints and weighted sparsity regularization for identifying sources in elliptic
   PDEs", arXiv:2206.06069, https://arxiv.org/abs/2206.06069. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ole Løseth Elvetun and Bjørn Fredrik Nielsen,
"Box constraints and weighted sparsity regularization for identifying sources in elliptic PDEs",
arXiv:2206.06069 (v1), https://arxiv.org/abs/2206.06069. Original paper copyright (c) 2022 Ole
Løseth Elvetun and Bjørn Fredrik Nielsen, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06069.DualCertificates

/-!
# Regularized Weighted Sparsity Recovery under Box Constraints

Projected regularized weighted-$\ell^1$ minimization, coercive attainment on extended boxes,
quantitative norm and off-support error estimates under $\gamma$-margin dual certificates, and
regularized constant-strength source identification for Ole Løseth Elvetun and Bjørn Fredrik
Nielsen, *Box constraints and weighted sparsity regularization for identifying sources in elliptic
PDEs* (`arXiv:2206.06069v2`, Subsection 2.4), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_06069.projRegObj`,
  `Papers.arxiv_2206_06069.projRegObj_pinv_toEuclideanLin`,
  `Papers.arxiv_2206_06069.IsProjRegMin`, `Papers.arxiv_2206_06069.exists_isProjRegMin`:
  projected weighted-$\ell^1$ objective and coercive attainment over
  `BoxProjection.extendedBox 0 (fun _ ↦ s)` for $\alpha > 0$ and $s \ge 0$.
* `Papers.arxiv_2206_06069.regRecoveryConst`,
  `Papers.arxiv_2206_06069.sparseRegRecoveryConst`,
  `Papers.arxiv_2206_06069.abs_diagWeightedL1_sub_and_compl_le_of_nonneg_margin`,
  `Papers.arxiv_2206_06069.abs_diagWeightedL1_sub_and_compl_le_of_compl_nonempty`:
  $O(\sqrt{\alpha} / (1 - \gamma))$ norm and off-support bounds for $\gamma \in [0, 1)$ on
  arbitrary supports and for signed $\gamma < 1$ when $(\mathrm{supp}(\mathbf{x}^*))^c \neq
  \emptyset$.
* `Papers.arxiv_2206_06069.constStrengthSubConst`,
  `Papers.arxiv_2206_06069.margin_pos_and_compl_nonempty_of_mem_boxFeasibleBoundSet`,
  `Papers.arxiv_2206_06069.diagWeightedL1_ge_of_isProjRegMin_constSource_lt`,
  `Papers.arxiv_2206_06069.constStrength_reg_bounds_of_compl_nonempty`,
  `Papers.arxiv_2206_06069.constStrength_reg_bounds_of_nonneg_margin`: automatic $\gamma > 0$ and
  $\mathcal{J}^c \neq \emptyset$ on $[0, k) \cap S_+$, sub-threshold lower bound, and combined
  constant-strength recovery bounds.

## Source correspondence

* Subsection 2.4 (, , ,
   in `arXiv:2206.06069v2`): `Papers.arxiv_2206_06069.projRegObj`,
  `Papers.arxiv_2206_06069.projRegObj_eq`,
  `Papers.arxiv_2206_06069.projRegObj_pinv_toEuclideanLin`,
  `Papers.arxiv_2206_06069.IsProjRegMin`, `Papers.arxiv_2206_06069.exists_isProjRegMin`.
* Subsection 2.4 (, –, ,
   in `arXiv:2206.06069v2`):
  `Papers.arxiv_2206_06069.IsProjRegMin.diagWeightedL1_le_of_toEuclideanLin_eq`,
  `Papers.arxiv_2206_06069.IsProjRegMin.norm_pinvProj_sub_sq_le_of_toEuclideanLin_eq`,
  `Papers.arxiv_2206_06069.regRecoveryConst`,
  `Papers.arxiv_2206_06069.sparseRegRecoveryConst`,
  `Papers.arxiv_2206_06069.abs_diagWeightedL1_sub_and_compl_le_of_nonneg_margin`,
  `Papers.arxiv_2206_06069.abs_diagWeightedL1_sub_and_compl_le_of_compl_nonempty`.
* Subsection 2.4 (, , , –
  in `arXiv:2206.06069v2`): `Papers.arxiv_2206_06069.constStrengthSubConst`,
  `Papers.arxiv_2206_06069.margin_pos_and_compl_nonempty_of_mem_boxFeasibleBoundSet`,
  `Papers.arxiv_2206_06069.diagWeightedL1_ge_of_isProjRegMin_constSource_lt`,
  `Papers.arxiv_2206_06069.constStrength_reg_bounds_of_compl_nonempty`,
  `Papers.arxiv_2206_06069.constStrength_reg_bounds_of_nonneg_margin`.

## Formalization Notes

* **Full-support negative-margin discrepancy in  and
  (`arXiv:2206.06069v2`, Subsection 2.4)**: Multiplying $\sum_{i \in \mathcal{J}^c} y_i w_i \le
  \|\mathsf{W}\mathbf{x}^*\|_1 - \sum_{j \in \mathcal{J}} y_j w_j$ by $-\gamma$ requires either
  $\gamma \ge 0$
  (`Papers.arxiv_2206_06069.abs_diagWeightedL1_sub_and_compl_le_of_nonneg_margin`) or
  $\mathcal{J}^c \neq \emptyset$
  (`Papers.arxiv_2206_06069.abs_diagWeightedL1_sub_and_compl_le_of_compl_nonempty`).
* **Signed versus nonnegative feasible bound set in  (`arXiv:2206.06069v1`,
  Subsection 2.4)**: For $s \in [0, k) \cap S_+$
  (`Papers.arxiv_2206_06069.boxFeasibleBoundSet`), $\gamma > 0$ and $\mathcal{J}^c \neq
  \emptyset$ hold automatically
  (`Papers.arxiv_2206_06069.margin_pos_and_compl_nonempty_of_mem_boxFeasibleBoundSet`,
  `Papers.arxiv_2206_06069.diagWeightedL1_ge_of_isProjRegMin_constSource_lt`), whereas the
  signed bound set $S$ (`Papers.arxiv_2206_06069.paperFeasibleBoundSet`) omits the lower box
  constraint $\mathbf{x} \ge 0$.
-/

public section

namespace Papers.arxiv_2206_06069

open Function Matrix BoxProjection Optimization
open scoped ComplexOrder InnerProductSpace Matrix

private lemma inner_pinvProj_eq_sum {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : ∀ i, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0)
    (v d : EuclideanSpace ℝ n) :
    ⟪(pinvProj A).toEuclideanLin v, d⟫_ℝ =
      ∑ i, v i * (colProjWeight A i * ⟪normProjCol A i, d⟫_ℝ) := by
  have hv : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  rw [sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, real_inner_smul_left, inner_pinvProj_single_eq (hA i) d]

private lemma diagWeightedL1_constSource {n : Type*} [Fintype n] [DecidableEq n]
    (w : n → ℝ) {k : ℝ} (hk : 0 ≤ k) (J : Finset n) :
    diagWeightedL1 w (constSource k J) = k * ∑ j ∈ J, w j := by
  rw [diagWeightedL1_def, Finset.mul_sum, ← Finset.sum_subset J.subset_univ]
  · exact Finset.sum_congr rfl fun j hj ↦ by
      simp only [constSource_apply, hj, ↓reduceIte, abs_of_nonneg hk, mul_comm]
  · intro i _ hi
    simp [constSource_apply, hi]

private lemma abs_inner_le_sqrt_two_mul {n : Type*} [Fintype n]
    {τ : EuclideanSpace ℝ n} (d : EuclideanSpace ℝ n) {B : ℝ} (hτ : ‖τ‖ ^ 2 ≤ 2 * B) :
    |⟪τ, d⟫_ℝ| ≤ Real.sqrt 2 * Real.sqrt B * ‖d‖ := by
  have hnorm : ‖τ‖ ≤ Real.sqrt 2 * Real.sqrt B := by
    rw [← Real.sqrt_mul zero_le_two]
    exact Real.le_sqrt_of_sq_le hτ
  exact (abs_real_inner_le_norm τ d).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg d))

private lemma dual_cert_weightedL1_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : ∀ i, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0)
    {J : Set n} {xStar y d : EuclideanSpace ℝ n} {γ : ℝ}
    (hxStar : ∀ i, 0 ≤ xStar i) (hsupp : support xStar ⊆ J)
    (hy : ∀ i, 0 ≤ y i) (hd : IsMarginDualCert A J d γ) :
    diagWeightedL1 (colProjWeight A) xStar +
        ⟪(pinvProj A).toEuclideanLin y - (pinvProj A).toEuclideanLin xStar, d⟫_ℝ ≤
      diagWeightedL1Set (colProjWeight A) J y + γ * diagWeightedL1Set (colProjWeight A) Jᶜ y := by
  classical
  have hdiff :
      ⟪(pinvProj A).toEuclideanLin y, d⟫_ℝ =
        ⟪(pinvProj A).toEuclideanLin xStar, d⟫_ℝ +
          ⟪(pinvProj A).toEuclideanLin y - (pinvProj A).toEuclideanLin xStar, d⟫_ℝ := by
    rw [inner_sub_left]
    ring
  have hx_inner :
      ⟪(pinvProj A).toEuclideanLin xStar, d⟫_ℝ = diagWeightedL1 (colProjWeight A) xStar := by
    rw [inner_pinvProj_eq_sum hA xStar d, diagWeightedL1_of_nonneg (colProjWeight A) hxStar]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ J
    · rw [hd.eq_one hi, mul_one]
    · rw [notMem_support.mp fun hmem ↦ hi (hsupp hmem), zero_mul, zero_mul]
  have hy_inner :
      ⟪(pinvProj A).toEuclideanLin y, d⟫_ℝ ≤
        diagWeightedL1Set (colProjWeight A) J y +
          γ * diagWeightedL1Set (colProjWeight A) Jᶜ y := by
    rw [inner_pinvProj_eq_sum hA y d, diagWeightedL1Set_of_nonneg (colProjWeight A) J hy,
      diagWeightedL1Set_of_nonneg (colProjWeight A) Jᶜ hy, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i ∈ J
    · simp [Set.indicator, hi, hd.eq_one hi]
    · have hic : i ∈ Jᶜ := hi
      simp only [Set.indicator, hi, ↓reduceIte, Set.mem_compl_iff, not_false_eq_true, zero_add]
      exact ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left (hd.lt_margin hic).le
        (mul_nonneg (hy i) (colProjWeight_nonneg A i)))).trans_eq (mul_comm _ _)
  linarith

/-! ### 1. Projected regularized weighted-$\ell^1$ program -/

section ProjRegProgram

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Projected weighted-$\ell^1$ objective $\frac{1}{2}\|\mathsf{P}\mathbf{x} -
\mathbf{b}^\dagger\|_2^2 + \alpha \|\mathsf{W}\mathbf{x}\|_1$ on `EuclideanSpace ℝ n`. -/
noncomputable def projRegObj [DecidableEq n] (A : Matrix m n ℝ) (bDag : EuclideanSpace ℝ n)
    (α : ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  boxWeightedLassoObj (colProjWeight A) (pinvProj A) bDag α x

theorem projRegObj_def [DecidableEq n] (A : Matrix m n ℝ) (bDag : EuclideanSpace ℝ n)
    (α : ℝ) (x : EuclideanSpace ℝ n) :
    projRegObj A bDag α x = boxWeightedLassoObj (colProjWeight A) (pinvProj A) bDag α x := by
  rfl

/-- Explicit sum decomposition of `projRegObj`. -/
theorem projRegObj_eq [DecidableEq n] (A : Matrix m n ℝ) (bDag : EuclideanSpace ℝ n)
    (α : ℝ) (x : EuclideanSpace ℝ n) :
    projRegObj A bDag α x = (1 / 2 : ℝ) * ‖(pinvProj A).toEuclideanLin x - bDag‖ ^ 2 +
      α * diagWeightedL1 (colProjWeight A) x := by
  rw [projRegObj_def, boxWeightedLassoObj_def, toLpLin_apply]

/-- For exact noiseless data $\mathbf{b} = \mathsf{A}\mathbf{x}^*$, $\mathsf{A}^\dagger \mathbf{b}$
in `projRegObj` coincides with $\mathsf{P}\mathbf{x}^*$. -/
@[simp, grind =] theorem projRegObj_pinv_toEuclideanLin [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (xStar : EuclideanSpace ℝ n) (α : ℝ) (x : EuclideanSpace ℝ n) :
    projRegObj A (A.pinv.toEuclideanLin (A.toEuclideanLin xStar)) α x =
      projRegObj A ((pinvProj A).toEuclideanLin xStar) α x := by
  rw [← pinvProj_toEuclideanLin_eq_of_eq rfl]

/-- Optimality predicate for a minimizer $\mathbf{y} \in [0, s]^n$ of $\frac{1}{2}\|\mathsf{P}
\mathbf{x} - \mathsf{P}\mathbf{x}^*\|_2^2 + \alpha \|\mathsf{W}\mathbf{x}\|_1$ on
`extendedBox 0 (fun _ ↦ s)`. -/
def IsProjRegMin [DecidableEq n] (A : Matrix m n ℝ) (xStar : EuclideanSpace ℝ n) (α : ℝ)
    (s : EReal) (y : EuclideanSpace ℝ n) : Prop :=
  IsBoxWeightedLassoMin (colProjWeight A) (pinvProj A) ((pinvProj A).toEuclideanLin xStar) α s y

theorem isProjRegMin_def [DecidableEq n] (A : Matrix m n ℝ) (xStar : EuclideanSpace ℝ n) (α : ℝ)
    (s : EReal) (y : EuclideanSpace ℝ n) :
    IsProjRegMin A xStar α s y = IsBoxWeightedLassoMin (colProjWeight A) (pinvProj A)
      ((pinvProj A).toEuclideanLin xStar) α s y := by
  rfl

section IsProjRegMinAPI

variable [DecidableEq n] {A : Matrix m n ℝ} {xStar y x z : EuclideanSpace ℝ n} {α : ℝ} {s : EReal}

@[simp, grind =] theorem isProjRegMin_iff :
    IsProjRegMin A xStar α s y ↔
      y ∈ extendedBox 0 (fun _ ↦ s) ∧
        ∀ x ∈ extendedBox 0 (fun _ ↦ s),
          projRegObj A ((pinvProj A).toEuclideanLin xStar) α y ≤
            projRegObj A ((pinvProj A).toEuclideanLin xStar) α x := by
  simp_rw [isProjRegMin_def, projRegObj_def]
  exact isBoxWeightedLassoMin_iff

theorem IsProjRegMin.mem_extendedBox (h : IsProjRegMin A xStar α s y) :
    y ∈ extendedBox 0 (fun _ ↦ s) := by
  rw [isProjRegMin_def] at h
  exact IsBoxWeightedLassoMin.mem_extendedBox h

theorem IsProjRegMin.nonneg (h : IsProjRegMin A xStar α s y) (i : n) : 0 ≤ y i := by
  rw [isProjRegMin_def] at h
  exact IsBoxWeightedLassoMin.nonneg h i

theorem IsProjRegMin.le_bound (h : IsProjRegMin A xStar α s y) (i : n) : (y i : EReal) ≤ s := by
  rw [isProjRegMin_def] at h
  exact IsBoxWeightedLassoMin.le_bound h i

theorem IsProjRegMin.le (hy : IsProjRegMin A xStar α s y)
    (hx : x ∈ extendedBox 0 (fun _ ↦ s)) :
    projRegObj A ((pinvProj A).toEuclideanLin xStar) α y ≤
      projRegObj A ((pinvProj A).toEuclideanLin xStar) α x := by
  rw [isProjRegMin_def] at hy
  rw [projRegObj_def, projRegObj_def]
  exact IsBoxWeightedLassoMin.le hy hx

/-- Comparing a projected regularized minimizer `y` at $\alpha > 0$ against
`z ∈ extendedBox 0 (fun _ ↦ s)` with $\mathsf{A}\mathbf{z} = \mathsf{A}\mathbf{x}^*$ yields
$\|\mathsf{W}\mathbf{y}\|_1 \le \|\mathsf{W}\mathbf{z}\|_1$. -/
theorem IsProjRegMin.diagWeightedL1_le_of_toEuclideanLin_eq (hα : 0 < α)
    (hy : IsProjRegMin A xStar α s y) (hz : z ∈ extendedBox 0 (fun _ ↦ s))
    (hAz : A.toEuclideanLin z = A.toEuclideanLin xStar) :
    diagWeightedL1 (colProjWeight A) y ≤ diagWeightedL1 (colProjWeight A) z := by
  rw [isProjRegMin_def] at hy
  have hPz : WithLp.toLp 2 (pinvProj A *ᵥ z.ofLp) = (pinvProj A).toEuclideanLin xStar := by
    rw [← toLpLin_apply]
    exact toEuclideanLin_eq_iff_pinvProj_toEuclideanLin_eq.mp hAz
  exact IsBoxWeightedLassoMin.diagWeightedL1_le_of_eq hα hy hz hPz

/-- Comparing a projected regularized minimizer `y` at $\alpha > 0$ against
`z ∈ extendedBox 0 (fun _ ↦ s)` with $\mathsf{A}\mathbf{z} = \mathsf{A}\mathbf{x}^*$ yields
$\|\mathsf{P}\mathbf{y} - \mathsf{P}\mathbf{x}^*\|_2^2 \le 2 \alpha \|\mathsf{W}\mathbf{z}\|_1$. -/
theorem IsProjRegMin.norm_pinvProj_sub_sq_le_of_toEuclideanLin_eq (hα : 0 < α)
    (hy : IsProjRegMin A xStar α s y) (hz : z ∈ extendedBox 0 (fun _ ↦ s))
    (hAz : A.toEuclideanLin z = A.toEuclideanLin xStar) :
    ‖(pinvProj A).toEuclideanLin y - (pinvProj A).toEuclideanLin xStar‖ ^ 2 ≤
      2 * α * diagWeightedL1 (colProjWeight A) z := by
  rw [isProjRegMin_def] at hy
  have hPz : WithLp.toLp 2 (pinvProj A *ᵥ z.ofLp) = (pinvProj A).toEuclideanLin xStar := by
    rw [← toLpLin_apply]
    exact toEuclideanLin_eq_iff_pinvProj_toEuclideanLin_eq.mp hAz
  simpa only [toLpLin_apply] using
    IsBoxWeightedLassoMin.norm_sub_sq_le_of_eq (colProjWeight_nonneg A) hα hy hz hPz

end IsProjRegMinAPI

/-- **Coercive attainment for the projected regularized weighted-$\ell^1$ program.** Whenever
$\mathbf{e}_i \notin \mathcal{N}(\mathsf{A})$ for all $i$, $\alpha > 0$, and $s \ge 0$, there
exists `y` satisfying `IsProjRegMin A xStar α s y`. -/
theorem exists_isProjRegMin [DecidableEq n] {A : Matrix m n ℝ}
    (hA : ∀ i, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0)
    (xStar : EuclideanSpace ℝ n) {α : ℝ} (hα : 0 < α) {s : EReal} (hs : (0 : EReal) ≤ s) :
    ∃ y, IsProjRegMin A xStar α s y := by
  simp_rw [isProjRegMin_def]
  exact exists_isBoxWeightedLassoMin (fun i ↦ colProjWeight_pos_of_ne_zero (hA i))
    (pinvProj A) ((pinvProj A).toEuclideanLin xStar) hα hs

end ProjRegProgram

/-! ### 2. Quantitative norm and off-support recovery under $\gamma$-margin certificates -/

section RegRecovery

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Regularized recovery prefactor $c_0 = \sqrt{2}\,\|\mathbf{d}\|_2
\sqrt{\|\mathsf{W}\mathbf{x}^*\|_1}$ (independent of $\alpha$, $\gamma$, and $s$). -/
noncomputable def regRecoveryConst (A : Matrix m n ℝ) (xStar d : EuclideanSpace ℝ n) : ℝ :=
  Real.sqrt 2 * ‖d‖ * Real.sqrt (diagWeightedL1 (colProjWeight A) xStar)

theorem regRecoveryConst_def (A : Matrix m n ℝ) (xStar d : EuclideanSpace ℝ n) :
    regRecoveryConst A xStar d =
      Real.sqrt 2 * ‖d‖ * Real.sqrt (diagWeightedL1 (colProjWeight A) xStar) := by
  rfl

/-- Nonnegativity of `regRecoveryConst`. -/
theorem regRecoveryConst_nonneg (A : Matrix m n ℝ) (xStar d : EuclideanSpace ℝ n) :
    0 ≤ regRecoveryConst A xStar d := by
  rw [regRecoveryConst_def]
  positivity

/-- Signed-margin sparse regularized recovery prefactor
$c = \sqrt{2}\,\|\mathbf{d}\|_2 \sqrt{\|\mathsf{W}\mathbf{x}^*\|_1}\,(1 + \|\mathbf{d}\|_2)$
(independent of $\alpha$, $\gamma$, and $s$). -/
noncomputable def sparseRegRecoveryConst (A : Matrix m n ℝ) (xStar d : EuclideanSpace ℝ n) : ℝ :=
  regRecoveryConst A xStar d * (1 + ‖d‖)

theorem sparseRegRecoveryConst_def (A : Matrix m n ℝ) (xStar d : EuclideanSpace ℝ n) :
    sparseRegRecoveryConst A xStar d = regRecoveryConst A xStar d * (1 + ‖d‖) := by
  rfl

/-- Nonnegativity of `sparseRegRecoveryConst`. -/
theorem sparseRegRecoveryConst_nonneg (A : Matrix m n ℝ) (xStar d : EuclideanSpace ℝ n) :
    0 ≤ sparseRegRecoveryConst A xStar d := by
  rw [sparseRegRecoveryConst_def]
  exact mul_nonneg (regRecoveryConst_nonneg A xStar d) (by positivity)

private lemma abs_inner_pinvProj_sub_le_regRecoveryConst {A : Matrix m n ℝ}
    {xStar y : EuclideanSpace ℝ n} (d : EuclideanSpace ℝ n) {α : ℝ} {s : EReal}
    (hxStar : ∀ i, 0 ≤ xStar i) (hα : 0 < α) (hs : (‖xStar.ofLp‖ : EReal) ≤ s)
    (hy : IsProjRegMin A xStar α s y) :
    |⟪(pinvProj A).toEuclideanLin y - (pinvProj A).toEuclideanLin xStar, d⟫_ℝ| ≤
      regRecoveryConst A xStar d * Real.sqrt α := by
  have hsq := hy.norm_pinvProj_sub_sq_le_of_toEuclideanLin_eq hα
    (mem_extendedBox_zero_const_of_nonneg_of_norm_le hxStar hs) rfl
  calc |⟪(pinvProj A).toEuclideanLin y - (pinvProj A).toEuclideanLin xStar, d⟫_ℝ|
      ≤ Real.sqrt 2 * Real.sqrt (α * diagWeightedL1 (colProjWeight A) xStar) * ‖d‖ :=
        abs_inner_le_sqrt_two_mul d (by simpa only [mul_assoc] using hsq)
    _ = regRecoveryConst A xStar d * Real.sqrt α := by
        rw [Real.sqrt_mul hα.le, regRecoveryConst_def]; ring

/-- **Regularized weighted-$\ell^1$ norm and off-support recovery for nonnegative margins
$\gamma \in [0, 1)$.** For $\mathbf{x}^* \ge 0$, $\mathbf{e}_i \notin \mathcal{N}(\mathsf{A})$,
$\alpha > 0$, and $s \ge \|\mathbf{x}^*\|_\infty$, every projected regularized minimizer
$\mathbf{y}$ satisfies $|\|\mathsf{W}\mathbf{y}\|_1 - \|\mathsf{W}\mathbf{x}^*\|_1| \le c_0
\sqrt{\alpha} / (1 - \gamma)$ and $\|\mathsf{W}\mathbf{y}\|_{1, \mathcal{J}^c} \le c_0
\sqrt{\alpha} / (1 - \gamma)$ with $c_0 = \mathrm{regRecoveryConst}(\mathsf{A}, \mathbf{x}^*,
\mathbf{d})$. -/
theorem abs_diagWeightedL1_sub_and_compl_le_of_nonneg_margin {A : Matrix m n ℝ}
    (hA : ∀ i, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0)
    {xStar d y : EuclideanSpace ℝ n} {γ α : ℝ} {s : EReal} (hxStar : ∀ i, 0 ≤ xStar i)
    (hd : IsMarginDualCert A (support xStar) d γ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hα : 0 < α) (hs : (‖xStar.ofLp‖ : EReal) ≤ s) (hy : IsProjRegMin A xStar α s y) :
    |diagWeightedL1 (colProjWeight A) y - diagWeightedL1 (colProjWeight A) xStar| ≤
        regRecoveryConst A xStar d * (Real.sqrt α / (1 - γ)) ∧
      diagWeightedL1Set (colProjWeight A) (support xStar)ᶜ y ≤
        regRecoveryConst A xStar d * (Real.sqrt α / (1 - γ)) := by
  set w := colProjWeight A
  set J := support xStar
  have hWy_le := hy.diagWeightedL1_le_of_toEuclideanLin_eq hα
    (mem_extendedBox_zero_const_of_nonneg_of_norm_le hxStar hs) rfl
  have hsplit := diagWeightedL1Set_add_compl w J y
  have hJc_nonneg := diagWeightedL1Set_nonneg (colProjWeight_nonneg A) Jᶜ y
  have hdual := dual_cert_weightedL1_le hA hxStar Set.Subset.rfl hy.nonneg hd
  have herr_low := (abs_le.mp (abs_inner_pinvProj_sub_le_regRecoveryConst d hxStar hα hs hy)).1
  have hγ_compl : γ * diagWeightedL1Set w Jᶜ y ≤
      γ * (diagWeightedL1 w xStar - diagWeightedL1Set w J y) :=
    mul_le_mul_of_nonneg_left (by linarith) hγ0
  have hWJ_gap : diagWeightedL1 w xStar - diagWeightedL1Set w J y ≤
      regRecoveryConst A xStar d * (Real.sqrt α / (1 - γ)) := by
    rw [← mul_div_assoc, le_div_iff₀ (sub_pos.mpr hγ1)]
    linarith
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩

/-- **Regularized weighted-$\ell^1$ norm and off-support recovery for arbitrary signed margins
$\gamma < 1$ on proper supports.** When $(\mathrm{supp}(\mathbf{x}^*))^c \neq \emptyset$,
$\mathbf{x}^* \ge 0$, $\mathbf{e}_i \notin \mathcal{N}(\mathsf{A})$, $\alpha > 0$, and
$s \ge \|\mathbf{x}^*\|_\infty$, every projected regularized minimizer $\mathbf{y}$ satisfies both
bounds with $c = \mathrm{sparseRegRecoveryConst}(\mathsf{A}, \mathbf{x}^*, \mathbf{d})$ without
requiring $\gamma \ge 0$. -/
theorem abs_diagWeightedL1_sub_and_compl_le_of_compl_nonempty {A : Matrix m n ℝ}
    (hA : ∀ i, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0)
    {xStar d y : EuclideanSpace ℝ n} {γ α : ℝ} {s : EReal}
    (hxStar : ∀ i, 0 ≤ xStar i) (hcompl : (support xStar)ᶜ.Nonempty)
    (hd : IsMarginDualCert A (support xStar) d γ) (hγ1 : γ < 1)
    (hα : 0 < α) (hs : (‖xStar.ofLp‖ : EReal) ≤ s) (hy : IsProjRegMin A xStar α s y) :
    |diagWeightedL1 (colProjWeight A) y - diagWeightedL1 (colProjWeight A) xStar| ≤
        sparseRegRecoveryConst A xStar d * (Real.sqrt α / (1 - γ)) ∧
      diagWeightedL1Set (colProjWeight A) (support xStar)ᶜ y ≤
        sparseRegRecoveryConst A xStar d * (Real.sqrt α / (1 - γ)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  set w := colProjWeight A
  set J := support xStar
  rcases le_or_gt 0 γ with hγ0 | hγneg
  · obtain ⟨h1, h2⟩ :=
      abs_diagWeightedL1_sub_and_compl_le_of_nonneg_margin hA hxStar hd hγ0 hγ1 hα hs hy
    have hscale : regRecoveryConst A xStar d * (Real.sqrt α / (1 - γ)) ≤
        sparseRegRecoveryConst A xStar d * (Real.sqrt α / (1 - γ)) := by
      rw [sparseRegRecoveryConst_def, mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
        (div_nonneg (Real.sqrt_nonneg α) h1γ.le) (le_add_of_nonneg_right (norm_nonneg d)))
        (regRecoveryConst_nonneg A xStar d)
    exact ⟨h1.trans hscale, h2.trans hscale⟩
  · have hWy_le := hy.diagWeightedL1_le_of_toEuclideanLin_eq hα
      (mem_extendedBox_zero_const_of_nonneg_of_norm_le hxStar hs) rfl
    have hsplit := diagWeightedL1Set_add_compl w J y
    have hJc_nonneg := diagWeightedL1Set_nonneg (colProjWeight_nonneg A) Jᶜ y
    have hdual := dual_cert_weightedL1_le hA hxStar Set.Subset.rfl hy.nonneg hd
    have herr_low := (abs_le.mp (abs_inner_pinvProj_sub_le_regRecoveryConst d hxStar hα hs hy)).1
    have hγ_nonpos := mul_nonpos_of_nonpos_of_nonneg hγneg.le hJc_nonneg
    obtain ⟨i₀, hi₀⟩ := hcompl
    have hi₀_lt : ⟪normProjCol A i₀, d⟫_ℝ < γ := hd.lt_margin hi₀
    have hi₀_cs : -⟪normProjCol A i₀, d⟫_ℝ ≤ ‖d‖ := (neg_le_abs _).trans
      ((abs_real_inner_le_norm _ _).trans_eq (by rw [norm_normProjCol (hA i₀), one_mul]))
    have hone_le : 1 ≤ (1 + ‖d‖) / (1 - γ) := (le_div_iff₀ h1γ).mpr (by linarith)
    have herr_le : regRecoveryConst A xStar d * Real.sqrt α ≤
        sparseRegRecoveryConst A xStar d * (Real.sqrt α / (1 - γ)) :=
      (le_mul_of_one_le_right (mul_nonneg (regRecoveryConst_nonneg A xStar d) (Real.sqrt_nonneg α))
        hone_le).trans_eq (by rw [sparseRegRecoveryConst_def]; ring)
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩

end RegRecovery

/-! ### 3. Regularized constant-strength source identification -/

section ConstStrengthReg

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Sub-threshold constant-strength error prefactor
$C = \sqrt{2}\,\sqrt{\|\mathsf{W}\mathbf{1}\|_1}\,\|\mathbf{d}\|_2$ (independent of $\gamma$, $s$,
and $\alpha$). -/
noncomputable def constStrengthSubConst (A : Matrix m n ℝ) (d : EuclideanSpace ℝ n) : ℝ :=
  Real.sqrt 2 * Real.sqrt (diagWeightedL1 (colProjWeight A) (WithLp.toLp 2 fun _ ↦ 1)) * ‖d‖

theorem constStrengthSubConst_def (A : Matrix m n ℝ) (d : EuclideanSpace ℝ n) :
    constStrengthSubConst A d = Real.sqrt 2 *
      Real.sqrt (diagWeightedL1 (colProjWeight A) (WithLp.toLp 2 fun _ ↦ 1)) * ‖d‖ := by
  rfl

/-- Nonnegativity of `constStrengthSubConst`. -/
theorem constStrengthSubConst_nonneg (A : Matrix m n ℝ) (d : EuclideanSpace ℝ n) :
    0 ≤ constStrengthSubConst A d := by
  rw [constStrengthSubConst_def]
  positivity

/-- **Automatic margin positivity and complement nonemptiness on $[0, k) \cap S_+$.** Whenever no
basis vector lies in $\mathcal{N}(\mathsf{A})$, $\mathcal{J} \neq \emptyset$,
`IsMarginDualCert A (J : Set n) d γ` holds, and $s \in [0, k) \cap
\mathrm{boxFeasibleBoundSet}(\mathsf{A}, k, \mathcal{J})$, both $\gamma > 0$ and $\mathcal{J}^c
\neq \emptyset$ hold automatically. -/
theorem margin_pos_and_compl_nonempty_of_mem_boxFeasibleBoundSet {A : Matrix m n ℝ}
    (hA : ∀ i, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0)
    {k γ s : ℝ} {J : Finset n} {d : EuclideanSpace ℝ n}
    (hJ : J.Nonempty) (hd : IsMarginDualCert A (J : Set n) d γ)
    (hs : s ∈ Set.Ico 0 k ∩ boxFeasibleBoundSet A k J) :
    0 < γ ∧ ((J : Set n)ᶜ).Nonempty := by
  obtain ⟨⟨_, hsk⟩, hs_feas⟩ := hs
  obtain ⟨z, hz0, hzs, hAz⟩ := mem_boxFeasibleBoundSet_iff.mp hs_feas
  have hinner := congrArg (fun u : EuclideanSpace ℝ n ↦ ⟪u, d⟫_ℝ)
    (toEuclideanLin_eq_iff_pinvProj_toEuclideanLin_eq.mp hAz)
  rw [inner_pinvProj_eq_sum hA z d, inner_pinvProj_eq_sum hA (constSource k J) d] at hinner
  have hrhs : ∑ i, constSource k J i * (colProjWeight A i * ⟪normProjCol A i, d⟫_ℝ) =
      ∑ j ∈ J, k * colProjWeight A j := by
    rw [← Finset.sum_subset J.subset_univ]
    · exact Finset.sum_congr rfl fun j hj ↦ by
        simp only [constSource_apply, hj, ↓reduceIte, hd.eq_one hj, mul_one]
    · intro i _ hi
      simp [constSource_apply, hi]
  have hlhs_split := (Finset.sum_add_sum_compl J
    (fun i ↦ z i * (colProjWeight A i * ⟪normProjCol A i, d⟫_ℝ))).symm
  have hlhs_J : ∑ j ∈ J, z j * (colProjWeight A j * ⟪normProjCol A j, d⟫_ℝ) =
      ∑ j ∈ J, z j * colProjWeight A j :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hd.eq_one hj, mul_one]
  have hsub : ∑ j ∈ J, k * colProjWeight A j - ∑ j ∈ J, z j * colProjWeight A j =
      ∑ j ∈ J, (k - z j) * colProjWeight A j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (sub_mul k (z j) _).symm
  obtain ⟨j₀, hj₀⟩ := hJ
  have hrhs_pos : 0 < ∑ j ∈ J, (k - z j) * colProjWeight A j :=
    Finset.sum_pos' (fun j _ ↦ mul_nonneg (by linarith [hzs j]) (colProjWeight_nonneg A j))
      ⟨j₀, hj₀, mul_pos (by linarith [hzs j₀]) (colProjWeight_pos_of_ne_zero (hA j₀))⟩
  have hex : ∃ i₀ ∈ Jᶜ, 0 < z i₀ * (colProjWeight A i₀ * ⟪normProjCol A i₀, d⟫_ℝ) := by
    by_contra hall
    push Not at hall
    linarith [Finset.sum_nonpos hall]
  obtain ⟨i₀, hi₀, hi₀_pos⟩ := hex
  have hi₀_compl : i₀ ∈ (J : Set n)ᶜ := Finset.mem_compl.mp hi₀
  have hinner_pos : 0 < ⟪normProjCol A i₀, d⟫_ℝ := by
    by_contra hnp
    push Not at hnp
    linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hz0 i₀) (colProjWeight_nonneg A i₀)) hnp]
  exact ⟨hinner_pos.trans (hd.lt_margin hi₀_compl), ⟨i₀, hi₀_compl⟩⟩

/-- **Sub-threshold regularized weighted-$\ell^1$ lower bound for constant-strength sources.** For
$k > 0$, $\mathcal{J} \neq \emptyset$, $\gamma < 1$, $\alpha > 0$, and $s \in [0, k) \cap
\mathrm{boxFeasibleBoundSet}(\mathsf{A}, k, \mathcal{J})$, any projected regularized minimizer
$\mathbf{y}$ satisfies $\|\mathsf{W}\mathbf{y}\|_1 \ge (1 + \frac{(1 - \gamma)(k - s)}{k \gamma})
\|\mathsf{W}\mathbf{x}^*\|_1 - C \frac{1}{\gamma} \sqrt{s} \sqrt{\alpha}$ with
$C = \mathrm{constStrengthSubConst}(\mathsf{A}, \mathbf{d})$ without assuming $\gamma > 0$. -/
theorem diagWeightedL1_ge_of_isProjRegMin_constSource_lt {A : Matrix m n ℝ}
    (hA : ∀ i, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0)
    {k γ α s : ℝ} {J : Finset n} {d y : EuclideanSpace ℝ n}
    (hk : 0 < k) (hJ : J.Nonempty) (hd : IsMarginDualCert A (J : Set n) d γ)
    (hγ1 : γ < 1) (hα : 0 < α) (hs : s ∈ Set.Ico 0 k ∩ boxFeasibleBoundSet A k J)
    (hy : IsProjRegMin A (constSource k J) α (s : EReal) y) :
    (1 + (1 - γ) * (k - s) / (k * γ)) * diagWeightedL1 (colProjWeight A) (constSource k J) -
      constStrengthSubConst A d * (1 / γ) * Real.sqrt s * Real.sqrt α ≤
      diagWeightedL1 (colProjWeight A) y := by
  have hγ0 := (margin_pos_and_compl_nonempty_of_mem_boxFeasibleBoundSet hA hJ hd hs).1
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  obtain ⟨⟨hs0, _⟩, hs_feas⟩ := hs
  obtain ⟨z, hz0, hzs, hAz⟩ := mem_boxFeasibleBoundSet_iff.mp hs_feas
  set w := colProjWeight A
  set xStar := constSource k J
  let ones : EuclideanSpace ℝ n := WithLp.toLp 2 fun _ ↦ 1
  have hWz_le : diagWeightedL1 w z ≤ s * diagWeightedL1 w ones := by
    rw [diagWeightedL1_def, diagWeightedL1_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [abs_of_nonneg (hz0 i), show |ones i| = 1 by simp [ones], mul_one, mul_comm s (w i)]
    exact mul_le_mul_of_nonneg_left (hzs i) (colProjWeight_nonneg A i)
  have hτ_sq : ‖(pinvProj A).toEuclideanLin y - (pinvProj A).toEuclideanLin xStar‖ ^ 2 ≤
      2 * (α * (s * diagWeightedL1 w ones)) :=
    (hy.norm_pinvProj_sub_sq_le_of_toEuclideanLin_eq hα
      (mem_extendedBox_zero_coe_iff.mpr ⟨hz0, hzs⟩) hAz).trans
      ((mul_le_mul_of_nonneg_left hWz_le (by positivity)).trans_eq (by ring))
  have hcs : |⟪(pinvProj A).toEuclideanLin y - (pinvProj A).toEuclideanLin xStar, d⟫_ℝ| ≤
      constStrengthSubConst A d * Real.sqrt s * Real.sqrt α :=
    (abs_inner_le_sqrt_two_mul d hτ_sq).trans_eq (by
      rw [Real.sqrt_mul hα.le, Real.sqrt_mul hs0, constStrengthSubConst_def]; ring)
  have hinner_low := (abs_le.mp hcs).1
  have hdual := dual_cert_weightedL1_le hA (constSource_nonneg hk.le J)
    (support_constSource hk.ne' J).le hy.nonneg hd
  have hsplit := diagWeightedL1Set_add_compl w (J : Set n) y
  obtain ⟨hy0, hys⟩ := mem_extendedBox_zero_coe_iff.mp hy.mem_extendedBox
  have hWJ_le : k * diagWeightedL1Set w (J : Set n) y ≤ s * diagWeightedL1 w xStar := by
    rw [diagWeightedL1Set_coe_finset, diagWeightedL1_constSource w hk.le J, ← mul_assoc,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [abs_of_nonneg (hy0 j)]
    exact (by ring : k * (w j * y j) = (k * w j) * y j).trans_le
      ((mul_le_mul_of_nonneg_left (hys j)
        (mul_nonneg hk.le (colProjWeight_nonneg A j))).trans_eq (by ring))
  set τd := ⟪(pinvProj A).toEuclideanLin y - (pinvProj A).toEuclideanLin xStar, d⟫_ℝ
  have hkγ_pos : 0 < k * γ := mul_pos hk hγ0
  have hICR13 : diagWeightedL1 w xStar + (1 - γ) * diagWeightedL1Set w (J : Set n)ᶜ y + τd ≤
      diagWeightedL1 w y := by
    linarith
  have hICR12_scaled : (k - s) * diagWeightedL1 w xStar + k * τd ≤
      k * (γ * diagWeightedL1Set w (J : Set n)ᶜ y) := by
    nlinarith [mul_le_mul_of_nonneg_left hdual hk.le]
  have hmul_kγ : (k * γ + (1 - γ) * (k - s)) * diagWeightedL1 w xStar + k * τd ≤
      (k * γ) * diagWeightedL1 w y := by
    nlinarith [mul_le_mul_of_nonneg_left hICR13 hkγ_pos.le,
      mul_le_mul_of_nonneg_left hICR12_scaled h1γ.le]
  refine le_of_mul_le_mul_left ?_ hkγ_pos
  have h1 : (k * γ) * (1 + (1 - γ) * (k - s) / (k * γ)) = k * γ + (1 - γ) * (k - s) := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ hkγ_pos.ne']
  have h2 : (k * γ) * (constStrengthSubConst A d * (1 / γ) * Real.sqrt s * Real.sqrt α) =
      k * (constStrengthSubConst A d * Real.sqrt s * Real.sqrt α) := by
    rw [show (k * γ) * (constStrengthSubConst A d * (1 / γ) * Real.sqrt s * Real.sqrt α) =
      k * (γ * (1 / γ)) * (constStrengthSubConst A d * Real.sqrt s * Real.sqrt α) by ring,
      mul_one_div_cancel hγ0.ne', mul_one]
  exact ((by rw [mul_sub, ← mul_assoc, h1, h2] :
      (k * γ) * ((1 + (1 - γ) * (k - s) / (k * γ)) * diagWeightedL1 w xStar -
        constStrengthSubConst A d * (1 / γ) * Real.sqrt s * Real.sqrt α) =
        (k * γ + (1 - γ) * (k - s)) * diagWeightedL1 w xStar -
          k * (constStrengthSubConst A d * Real.sqrt s * Real.sqrt α)).trans_le
    (by nlinarith [mul_le_mul_of_nonneg_left hinner_low hk.le])).trans hmul_kγ

/-- **Combined regularized constant-strength bounds on proper supports.** When $k > 0$,
$\mathcal{J} \neq \emptyset$, $\mathcal{J}^c \neq \emptyset$, $\gamma < 1$, and $\alpha > 0$,
projected regularized minimizers for $\mathbf{x}^* = k \sum_{j \in \mathcal{J}} \mathbf{e}_j$
simultaneously obey the sub-threshold lower bound on $[0, k) \cap S_+$ and the super-threshold
$O(\sqrt{\alpha} / (1 - \gamma))$ bound for all $s \ge k$. -/
theorem constStrength_reg_bounds_of_compl_nonempty {A : Matrix m n ℝ}
    (hA : ∀ i, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0)
    {k γ α : ℝ} {J : Finset n} {d : EuclideanSpace ℝ n}
    (hk : 0 < k) (hJ : J.Nonempty) (hcompl : ((J : Set n)ᶜ).Nonempty)
    (hd : IsMarginDualCert A (J : Set n) d γ) (hγ1 : γ < 1) (hα : 0 < α) :
    (∀ (s : ℝ) (y : EuclideanSpace ℝ n), s ∈ Set.Ico 0 k ∩ boxFeasibleBoundSet A k J →
        IsProjRegMin A (constSource k J) α (s : EReal) y →
        (1 + (1 - γ) * (k - s) / (k * γ)) *
            diagWeightedL1 (colProjWeight A) (constSource k J) -
          constStrengthSubConst A d * (1 / γ) * Real.sqrt s * Real.sqrt α ≤
          diagWeightedL1 (colProjWeight A) y) ∧
      (∀ (s : EReal) (y : EuclideanSpace ℝ n), (k : EReal) ≤ s →
        IsProjRegMin A (constSource k J) α s y →
        |diagWeightedL1 (colProjWeight A) y -
            diagWeightedL1 (colProjWeight A) (constSource k J)| ≤
          sparseRegRecoveryConst A (constSource k J) d * (Real.sqrt α / (1 - γ))) := by
  refine ⟨fun s y hs hy ↦
    diagWeightedL1_ge_of_isProjRegMin_constSource_lt hA hk hJ hd hγ1 hα hs hy, fun s y hs hy ↦ ?_⟩
  have hsupp : support (constSource k J) = (J : Set n) := support_constSource hk.ne' J
  have hnorm : (‖(constSource k J).ofLp‖ : EReal) ≤ s := by
    rwa [norm_ofLp_constSource hk.le hJ]
  exact (abs_diagWeightedL1_sub_and_compl_le_of_compl_nonempty hA (constSource_nonneg hk.le J)
    (hsupp.symm ▸ hcompl) (hsupp.symm ▸ hd) hγ1 hα hnorm hy).1

/-- **Combined regularized constant-strength bounds for nonnegative margins $\gamma \in [0, 1)$.**
When $k > 0$, $\mathcal{J} \neq \emptyset$, $0 \le \gamma < 1$, and $\alpha > 0$, projected
regularized minimizers for $\mathbf{x}^* = k \sum_{j \in \mathcal{J}} \mathbf{e}_j$ simultaneously
obey the sub-threshold lower bound on $[0, k) \cap S_+$ and the super-threshold
$O(\sqrt{\alpha} / (1 - \gamma))$ bound for all $s \ge k$. -/
theorem constStrength_reg_bounds_of_nonneg_margin {A : Matrix m n ℝ}
    (hA : ∀ i, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0)
    {k γ α : ℝ} {J : Finset n} {d : EuclideanSpace ℝ n} (hk : 0 < k) (hJ : J.Nonempty)
    (hd : IsMarginDualCert A (J : Set n) d γ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hα : 0 < α) :
    (∀ (s : ℝ) (y : EuclideanSpace ℝ n), s ∈ Set.Ico 0 k ∩ boxFeasibleBoundSet A k J →
        IsProjRegMin A (constSource k J) α (s : EReal) y →
        (1 + (1 - γ) * (k - s) / (k * γ)) *
            diagWeightedL1 (colProjWeight A) (constSource k J) -
          constStrengthSubConst A d * (1 / γ) * Real.sqrt s * Real.sqrt α ≤
          diagWeightedL1 (colProjWeight A) y) ∧
      (∀ (s : EReal) (y : EuclideanSpace ℝ n), (k : EReal) ≤ s →
        IsProjRegMin A (constSource k J) α s y →
        |diagWeightedL1 (colProjWeight A) y -
            diagWeightedL1 (colProjWeight A) (constSource k J)| ≤
          regRecoveryConst A (constSource k J) d * (Real.sqrt α / (1 - γ))) := by
  refine ⟨fun s y hs hy ↦
    diagWeightedL1_ge_of_isProjRegMin_constSource_lt hA hk hJ hd hγ1 hα hs hy, fun s y hs hy ↦ ?_⟩
  have hsupp : support (constSource k J) = (J : Set n) := support_constSource hk.ne' J
  have hnorm : (‖(constSource k J).ofLp‖ : EReal) ≤ s := by
    rwa [norm_ofLp_constSource hk.le hJ]
  exact (abs_diagWeightedL1_sub_and_compl_le_of_nonneg_margin hA (constSource_nonneg hk.le J)
    (hsupp.symm ▸ hd) hγ0 hγ1 hα hnorm hy).1

end ConstStrengthReg

end Papers.arxiv_2206_06069
