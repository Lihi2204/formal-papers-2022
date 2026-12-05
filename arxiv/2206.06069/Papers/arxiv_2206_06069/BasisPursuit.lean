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

public import PaperLib.Optimization.SparseSphere.Basic
public import Papers.arxiv_2206_06069.DualCertificates

/-!
# Box-Constrained Weighted Basis Pursuit and Exact Source Recovery

Exact support containment, restricted-injectivity uniqueness, $\ell^0$-minimization equivalence,
constant-strength source and magnitude recovery, signed-versus-nonnegative bound-set separation,
and dual-certified support-hull containment for Ole Løseth Elvetun and Bjørn Fredrik Nielsen,
*Box constraints and weighted sparsity regularization for identifying sources in elliptic PDEs*
(`arXiv:2206.06069v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_06069.support_subset_and_isBoxBasisPursuitSol_of_supportDualCert`,
  `Papers.arxiv_2206_06069.isBoxBasisPursuitSol_self_of_supportDualCert`,
  `Papers.arxiv_2206_06069.support_subset_of_isBoxBasisPursuitSol`: optimality of
  $\mathbf{x}^* \ge 0$ and support inclusion $\mathrm{supp}(\mathbf{y}) \subseteq
  \mathrm{supp}(\mathbf{x}^*)$ for all solutions of box-constrained column-projection-weighted
  basis pursuit under a support dual certificate.
* `Papers.arxiv_2206_06069.isBoxBasisPursuitSol_iff_eq_of_injOn`: unique recovery of
  $\mathbf{x}^*$ when $\mathsf{A}$ is injective on the support-restricted extended box
  `BoxProjection.extendedBox 0 (fun _ ↦ s)`.
* `Papers.arxiv_2206_06069.IsNonnegL0Min`, `Papers.arxiv_2206_06069.IsBoxL0Min`,
  `Papers.arxiv_2206_06069.exists_isNonnegL0Min_of_exists_nonneg_eq`,
  `Papers.arxiv_2206_06069.isBoxL0Min_and_support_eq_of_isBoxBasisPursuitSol`: attainment of
  `EuclideanSpace.l0Norm` minimization on the nonnegative orthant and equivalence with
  box-constrained $\ell^0$ minimization with unique support
  $\mathrm{supp}(\mathbf{y}) = \mathrm{supp}(\widetilde{\mathbf{x}}^*)$.
* `Papers.arxiv_2206_06069.isBoxBasisPursuitSol_constSource_iff_eq`: unique recovery of
  constant-strength sources $\mathbf{x}^* = k \sum_{j \in \mathcal{J}} \mathbf{e}_j$ under exact
  upper bound $s = k > 0$.
* `Papers.arxiv_2206_06069.constStrengthValue`,
  `Papers.arxiv_2206_06069.antitoneOn_constStrengthValue`,
  `Papers.arxiv_2206_06069.constStrengthValue_gt_of_mem_boxFeasibleBoundSet`,
  `Papers.arxiv_2206_06069.constStrengthValue_eq_of_ge`,
  `Papers.arxiv_2206_06069.constStrength_identification_on_boxFeasibleBoundSet`: monotonicity and
  exact plateau threshold characterization of the optimal value function on
  `Papers.arxiv_2206_06069.boxFeasibleBoundSet`.
* `Papers.arxiv_2206_06069.signedBoundCounterexampleMatrix`,
  `Papers.arxiv_2206_06069.exists_mem_paperFeasibleBoundSet_not_boxFeasible`: explicit
  $1 \times 3$ matrix showing that `Papers.arxiv_2206_06069.paperFeasibleBoundSet` can contain
  bounds $s \in [0, k)$ where the nonnegative box feasible set is empty.
* `Papers.arxiv_2206_06069.support_subset_ext_of_supportDualCert`,
  `Papers.arxiv_2206_06069.dualCertSupportHull`,
  `Papers.arxiv_2206_06069.subset_dualCertSupportHull`,
  `Papers.arxiv_2206_06069.support_subset_dualCertSupportHull`: support containment in certified
  supersets and intersectional support-hull inclusion.

## Source correspondence

* Subsection 2.2 (, –,
  in `arXiv:2206.06069v1`): `support_subset_and_isBoxBasisPursuitSol_of_supportDualCert`,
  `isBoxBasisPursuitSol_self_of_supportDualCert`, `support_subset_of_isBoxBasisPursuitSol`,
  `isBoxBasisPursuitSol_iff_eq_of_injOn`.
* Subsection 2.2:
  `EuclideanSpace.l0Norm`, `IsNonnegL0Min`, `IsBoxL0Min`,
  `exists_isNonnegL0Min_of_exists_nonneg_eq`, `isBoxL0Min_and_support_eq_of_isBoxBasisPursuitSol`.
* Subsection 2.2 (, , , ,
  , –):
  `isBoxBasisPursuitSol_constSource_iff_eq`, `constStrengthValue`,
  `exists_sol_and_constStrengthValue_eq`, `antitoneOn_constStrengthValue`,
  `constStrengthValue_gt_of_mem_boxFeasibleBoundSet`, `constStrengthValue_eq_of_ge`,
  `constStrength_identification_on_boxFeasibleBoundSet`, `signedBoundCounterexampleMatrix`,
  `exists_mem_paperFeasibleBoundSet_not_boxFeasible`.
* Subsection 2.2 support hull (–):
  `support_subset_ext_of_supportDualCert`, `dualCertSupportHull`, `subset_dualCertSupportHull`,
  `support_subset_dualCertSupportHull`.

## Formalization Notes

* **Signed versus nonnegative bound set in  and
  (`arXiv:2206.06069v1`, Subsection 2.2)**: Equation  defines the domain $S$ of the
  optimal value function $g(s)$ using the signed bound $\|\mathbf{x}\|_\infty \le s$
  (`Papers.arxiv_2206_06069.paperFeasibleBoundSet`), whereas $g(s)$ minimizes
  $\|\mathsf{W}\mathbf{x}\|_1$ over the nonnegative box $0 \le \mathbf{x} \le s$
  (`Papers.arxiv_2206_06069.boxFeasibleBoundSet`). For $\mathsf{A} = [1\;\;-1\;\;-1]$,
  $\mathcal{J} = \{0\}$, and $k = 1$, every hypothesis of  holds and
  $s = 1/2 \in [0, 1)$ belongs to `Papers.arxiv_2206_06069.paperFeasibleBoundSet` (via
  $\mathbf{x} = (1/2, -1/2, 0)$), yet the nonnegative box feasible set at $s = 1/2$ is empty
  (`Papers.arxiv_2206_06069.exists_mem_paperFeasibleBoundSet_not_boxFeasible`). Restricting the
  domain to `Papers.arxiv_2206_06069.boxFeasibleBoundSet` makes the value-function
  characterization unconditional
  (`Papers.arxiv_2206_06069.constStrength_identification_on_boxFeasibleBoundSet`).
-/

public section

namespace Papers.arxiv_2206_06069

open Function Matrix BoxProjection Optimization
open scoped ComplexOrder InnerProductSpace Matrix

private lemma toLp_mulVec_eq_toEuclideanLin {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    WithLp.toLp 2 (A *ᵥ x.ofLp) = A.toEuclideanLin x := by
  simp [Matrix.toLpLin_apply]

/-! ### 1. Support containment and exact optimality under dual certificates -/

section SupportContainment
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

private lemma inner_pinvProj_eq_sum_weight {A : Matrix m n ℝ}
    (hA : ∀ i, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0) (v c : EuclideanSpace ℝ n) :
    ⟪(pinvProj A).toEuclideanLin v, c⟫_ℝ =
      ∑ i, v i * (colProjWeight A i * ⟪normProjCol A i, c⟫_ℝ) := by
  rw [inner_pinvProj_left, PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, RCLike.conj_to_real]
  rw [pinvProj_toEuclideanLin_apply, inner_pinvProj_single_eq (hA i) c, mul_comm]

private lemma sub_diagWeightedL1_eq_sum_of_support_subset {A : Matrix m n ℝ}
    (hA : ∀ i, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0)
    {xStar y : EuclideanSpace ℝ n} (hxStar : ∀ i, 0 ≤ xStar i) (hy : ∀ i, 0 ≤ y i)
    (hAy : A.toEuclideanLin y = A.toEuclideanLin xStar) {J' : Set n} (hJ' : support xStar ⊆ J')
    {c : EuclideanSpace ℝ n} (hc : IsSupportDualCert A J' c) :
    diagWeightedL1 (colProjWeight A) y - diagWeightedL1 (colProjWeight A) xStar =
      ∑ i, y i * colProjWeight A i * (1 - ⟪normProjCol A i, c⟫_ℝ) := by
  have hPy : (pinvProj A).toEuclideanLin y = (pinvProj A).toEuclideanLin xStar :=
    toEuclideanLin_eq_iff_pinvProj_toEuclideanLin_eq.mp hAy
  have hx_inner : ⟪(pinvProj A).toEuclideanLin xStar, c⟫_ℝ =
      diagWeightedL1 (colProjWeight A) xStar := by
    rw [inner_pinvProj_eq_sum_weight hA xStar c, diagWeightedL1_of_nonneg (colProjWeight A) hxStar]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : xStar i = 0
    · simp [hi]
    · rw [hc.eq_one (hJ' (mem_support.mpr hi)), mul_one]
  rw [diagWeightedL1_of_nonneg (colProjWeight A) hy, ← hx_inner, ← hPy,
    inner_pinvProj_eq_sum_weight hA y c, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma diagWeightedL1_le_and_support_subset_of_ext_dualCert {A : Matrix m n ℝ}
    (hA : ∀ i, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0)
    {xStar : EuclideanSpace ℝ n} (hxStar : ∀ i, 0 ≤ xStar i) {J' : Set n}
    (hJ' : support xStar ⊆ J') {c : EuclideanSpace ℝ n} (hc : IsSupportDualCert A J' c)
    {y : EuclideanSpace ℝ n} (hy : ∀ i, 0 ≤ y i)
    (hAy : A.toEuclideanLin y = A.toEuclideanLin xStar) :
    diagWeightedL1 (colProjWeight A) xStar ≤ diagWeightedL1 (colProjWeight A) y ∧
      (diagWeightedL1 (colProjWeight A) y ≤ diagWeightedL1 (colProjWeight A) xStar →
        support y ⊆ J') := by
  have hdiff := sub_diagWeightedL1_eq_sum_of_support_subset hA hxStar hy hAy hJ' hc
  have hterm_nonneg : ∀ i, 0 ≤ y i * colProjWeight A i * (1 - ⟪normProjCol A i, c⟫_ℝ) := fun i ↦ by
    by_cases hi : i ∈ J'
    · rw [hc.eq_one hi, sub_self, mul_zero]
    · exact mul_nonneg (mul_nonneg (hy i) (colProjWeight_nonneg A i))
        (sub_nonneg.mpr (hc.lt_one hi).le)
  have hsum_nonneg : 0 ≤ ∑ i, y i * colProjWeight A i * (1 - ⟪normProjCol A i, c⟫_ℝ) :=
    Finset.sum_nonneg fun i _ ↦ hterm_nonneg i
  refine ⟨by linarith, fun hle i hi_supp ↦ ?_⟩
  by_contra hiJ'
  have hsum_zero : ∑ k, y k * colProjWeight A k * (1 - ⟪normProjCol A k, c⟫_ℝ) = 0 :=
    le_antisymm (by linarith) hsum_nonneg
  have hi_zero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_nonneg k).mp hsum_zero i
    (Finset.mem_univ i)
  exact (mul_pos (mul_pos ((hy i).lt_of_ne' (mem_support.mp hi_supp))
    (colProjWeight_pos_of_ne_zero (hA i))) (sub_pos.mpr (hc.lt_one hiJ'))).ne' hi_zero

/-- **Optimality and support containment for box-constrained weighted basis pursuit.** When no
standard basis vector lies in $\mathcal{N}(\mathsf{A})$, $\mathbf{x}^* \ge 0$ admits a support dual
certificate `c`, and $\|\mathbf{x}^*\|_\infty \le s$, $\mathbf{x}^*$ solves the box-constrained
weighted basis pursuit problem and every optimal solution $\mathbf{y}$ satisfies
$\mathrm{supp}(\mathbf{y}) \subseteq \mathrm{supp}(\mathbf{x}^*)$. -/
theorem support_subset_and_isBoxBasisPursuitSol_of_supportDualCert {A : Matrix m n ℝ}
    (hA : ∀ i, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0)
    {xStar : EuclideanSpace ℝ n} (hxStar : ∀ i, 0 ≤ xStar i)
    {c : EuclideanSpace ℝ n} (hc : IsSupportDualCert A (support xStar) c)
    {s : EReal} (hs : (‖xStar.ofLp‖ : EReal) ≤ s) :
    IsBoxBasisPursuitSol (colProjWeight A) A (A.toEuclideanLin xStar) s xStar ∧
      ∀ y, IsBoxBasisPursuitSol (colProjWeight A) A (A.toEuclideanLin xStar) s y →
        support y ⊆ support xStar := by
  have hx_feas : IsBoxBasisPursuitFeasible A (A.toEuclideanLin xStar) s xStar :=
    isBoxBasisPursuitFeasible_iff.mpr
      ⟨mem_extendedBox_zero_const_of_nonneg_of_norm_le hxStar hs,
        toLp_mulVec_eq_toEuclideanLin A xStar⟩
  have hx_sol : IsBoxBasisPursuitSol (colProjWeight A) A (A.toEuclideanLin xStar) s xStar :=
    isBoxBasisPursuitSol_iff.mpr ⟨hx_feas, fun x hx ↦
      (diagWeightedL1_le_and_support_subset_of_ext_dualCert hA hxStar Set.Subset.rfl hc
        hx.nonneg ((toLp_mulVec_eq_toEuclideanLin A x).symm.trans hx.toEuclideanLin_eq)).1⟩
  exact ⟨hx_sol, fun y hy ↦
    (diagWeightedL1_le_and_support_subset_of_ext_dualCert hA hxStar Set.Subset.rfl hc
      hy.feasible.nonneg
      ((toLp_mulVec_eq_toEuclideanLin A y).symm.trans hy.feasible.toEuclideanLin_eq)).2
      (hy.le hx_feas)⟩

/-- Under a support dual certificate for $\mathbf{x}^* \ge 0$ and $\|\mathbf{x}^*\|_\infty \le s$,
$\mathbf{x}^*$ solves box-constrained column-projection-weighted basis pursuit. -/
theorem isBoxBasisPursuitSol_self_of_supportDualCert {A : Matrix m n ℝ}
    (hA : ∀ i, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0)
    {xStar : EuclideanSpace ℝ n} (hxStar : ∀ i, 0 ≤ xStar i)
    {c : EuclideanSpace ℝ n} (hc : IsSupportDualCert A (support xStar) c)
    {s : EReal} (hs : (‖xStar.ofLp‖ : EReal) ≤ s) :
    IsBoxBasisPursuitSol (colProjWeight A) A (A.toEuclideanLin xStar) s xStar := by
  exact (support_subset_and_isBoxBasisPursuitSol_of_supportDualCert hA hxStar hc hs).1

/-- Under a support dual certificate for $\mathbf{x}^* \ge 0$ and $\|\mathbf{x}^*\|_\infty \le s$,
every solution $\mathbf{y}$ of box-constrained column-projection-weighted basis pursuit satisfies
$\mathrm{supp}(\mathbf{y}) \subseteq \mathrm{supp}(\mathbf{x}^*)$. -/
theorem support_subset_of_isBoxBasisPursuitSol {A : Matrix m n ℝ}
    (hA : ∀ i, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0)
    {xStar : EuclideanSpace ℝ n} (hxStar : ∀ i, 0 ≤ xStar i)
    {c : EuclideanSpace ℝ n} (hc : IsSupportDualCert A (support xStar) c)
    {s : EReal} (hs : (‖xStar.ofLp‖ : EReal) ≤ s) {y : EuclideanSpace ℝ n}
    (hy : IsBoxBasisPursuitSol (colProjWeight A) A (A.toEuclideanLin xStar) s y) :
    support y ⊆ support xStar := by
  exact (support_subset_and_isBoxBasisPursuitSol_of_supportDualCert hA hxStar hc hs).2 y hy

/-! ### 2. Uniqueness under restricted injectivity -/

/-- **Uniqueness under support-box restricted injectivity.** If $\mathbf{x}^* \ge 0$ admits a
support dual certificate, $\|\mathbf{x}^*\|_\infty \le s$, and $\mathsf{A}$ is injective on
$\{\mathbf{z} \mid \mathrm{supp}(\mathbf{z}) \subseteq \mathrm{supp}(\mathbf{x}^*) \text{ and }
0 \le \mathbf{z} \le s\}$, then $\mathbf{x}^*$ is the unique box-constrained weighted basis pursuit
solution. -/
theorem isBoxBasisPursuitSol_iff_eq_of_injOn {A : Matrix m n ℝ}
    (hA : ∀ i, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0)
    {xStar : EuclideanSpace ℝ n} (hxStar : ∀ i, 0 ≤ xStar i)
    {c : EuclideanSpace ℝ n} (hc : IsSupportDualCert A (support xStar) c)
    {s : EReal} (hs : (‖xStar.ofLp‖ : EReal) ≤ s)
    (hinj : Set.InjOn A.toEuclideanLin
      {z : EuclideanSpace ℝ n | support z ⊆ support xStar ∧ z ∈ extendedBox 0 (fun _ ↦ s)})
    {y : EuclideanSpace ℝ n} :
    IsBoxBasisPursuitSol (colProjWeight A) A (A.toEuclideanLin xStar) s y ↔ y = xStar := by
  refine ⟨fun hy ↦ hinj ⟨support_subset_of_isBoxBasisPursuitSol hA hxStar hc hs hy,
      hy.feasible.mem_extendedBox⟩
      ⟨Set.Subset.rfl, mem_extendedBox_zero_const_of_nonneg_of_norm_le hxStar hs⟩
      ((toLp_mulVec_eq_toEuclideanLin A y).symm.trans hy.feasible.toEuclideanLin_eq),
    fun h ↦ h ▸ isBoxBasisPursuitSol_self_of_supportDualCert hA hxStar hc hs⟩

end SupportContainment

/-! ### 3. $\ell^0$-minimization equivalence and support uniqueness -/

section L0Minimization

private lemma l0Norm_mono_of_support_subset {n : Type*} [Fintype n]
    {u v : EuclideanSpace ℝ n} (h : support u ⊆ support v) : u.l0Norm ≤ v.l0Norm := by
  classical
  rw [EuclideanSpace.l0Norm_def, EuclideanSpace.l0Norm_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, mem_support.mp (h (mem_support.mpr hi.2))⟩

private lemma support_eq_of_subset_of_l0Norm_le {n : Type*} [Fintype n]
    {u v : EuclideanSpace ℝ n} (hsub : support u ⊆ support v) (hle : v.l0Norm ≤ u.l0Norm) :
    support u = support v := by
  classical
  have hfin : Finset.univ.filter (fun i ↦ u i ≠ 0) ⊆ Finset.univ.filter (fun i ↦ v i ≠ 0) := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, mem_support.mp (hsub (mem_support.mpr hi.2))⟩
  rw [EuclideanSpace.l0Norm_def, EuclideanSpace.l0Norm_def] at hle
  have heq := Finset.eq_of_subset_of_card_le hfin hle
  ext i
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, mem_support] using
    Finset.ext_iff.mp heq i

/-- Optimality predicate for nonnegative $\ell^0$ minimization
$\min_{\mathbf{x} \ge 0} \|\mathbf{x}\|_0$ subject to $\mathsf{A}\mathbf{x} = \mathbf{b}$. -/
def IsNonnegL0Min {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) : Prop :=
  IsBoxBasisPursuitFeasible A b ⊤ x ∧
    ∀ z, IsBoxBasisPursuitFeasible A b ⊤ z → x.l0Norm ≤ z.l0Norm

theorem isNonnegL0Min_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    IsNonnegL0Min A b x = (IsBoxBasisPursuitFeasible A b ⊤ x ∧
      ∀ z, IsBoxBasisPursuitFeasible A b ⊤ z → x.l0Norm ≤ z.l0Norm) := by rfl

@[simp, grind =] theorem isNonnegL0Min_iff {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n} :
    IsNonnegL0Min A b x ↔ IsBoxBasisPursuitFeasible A b ⊤ x ∧
      ∀ z, IsBoxBasisPursuitFeasible A b ⊤ z → x.l0Norm ≤ z.l0Norm := by rfl

/-- Optimality predicate for box-constrained $\ell^0$ minimization
$\min_{0 \le \mathbf{x} \le s} \|\mathbf{x}\|_0$ subject to $\mathsf{A}\mathbf{x} = \mathbf{b}$. -/
def IsBoxL0Min {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (s : EReal) (x : EuclideanSpace ℝ n) : Prop :=
  IsBoxBasisPursuitFeasible A b s x ∧
    ∀ z, IsBoxBasisPursuitFeasible A b s z → x.l0Norm ≤ z.l0Norm

theorem isBoxL0Min_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (s : EReal) (x : EuclideanSpace ℝ n) :
    IsBoxL0Min A b s x = (IsBoxBasisPursuitFeasible A b s x ∧
      ∀ z, IsBoxBasisPursuitFeasible A b s z → x.l0Norm ≤ z.l0Norm) := by rfl

@[simp, grind =] theorem isBoxL0Min_iff {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {s : EReal} {x : EuclideanSpace ℝ n} :
    IsBoxL0Min A b s x ↔ IsBoxBasisPursuitFeasible A b s x ∧
      ∀ z, IsBoxBasisPursuitFeasible A b s z → x.l0Norm ≤ z.l0Norm := by rfl

/-- Every vector $\mathbf{b} \in \{\mathsf{A}\mathbf{z} \mid \mathbf{z} \ge 0\}$ admits a
nonnegative $\ell^0$-minimal solution $\widetilde{\mathbf{x}}^*$. -/
theorem exists_isNonnegL0Min_of_exists_nonneg_eq {m n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    (h : ∃ z : EuclideanSpace ℝ n, (∀ i, 0 ≤ z i) ∧ A.toEuclideanLin z = b) :
    ∃ xTildeStar, IsNonnegL0Min A b xTildeStar := by
  classical
  obtain ⟨z₀, hz₀_nonneg, hz₀_eq⟩ := h
  have hz₀_feas : IsBoxBasisPursuitFeasible A b ⊤ z₀ :=
    isBoxBasisPursuitFeasible_iff.mpr
      ⟨extendedBox_zero_top.symm ▸ hz₀_nonneg, (toLp_mulVec_eq_toEuclideanLin A z₀).trans hz₀_eq⟩
  have hex : ∃ k : ℕ, ∃ x, IsBoxBasisPursuitFeasible A b ⊤ x ∧ x.l0Norm = k :=
    ⟨z₀.l0Norm, z₀, hz₀_feas, rfl⟩
  obtain ⟨xTildeStar, hx_feas, hxk⟩ := Nat.find_spec hex
  exact ⟨xTildeStar, hx_feas, fun z hz ↦ hxk ▸ Nat.find_min' hex ⟨z, hz, rfl⟩⟩

/-- **$\ell^0$-minimization equivalence and support uniqueness.** If $\widetilde{\mathbf{x}}^*$
minimizes $\|\mathbf{x}\|_0$ over $\{\mathbf{x} \ge 0 \mid \mathsf{A}\mathbf{x} = \mathbf{b}\}$,
admits a support dual certificate, and satisfies $\|\widetilde{\mathbf{x}}^*\|_\infty \le s$, then
every solution $\mathbf{y}$ of box-constrained weighted basis pursuit at bound $s$ also minimizes
$\|\mathbf{x}\|_0$ over $\{0 \le \mathbf{x} \le s \mid \mathsf{A}\mathbf{x} = \mathbf{b}\}$ and has
$\mathrm{supp}(\mathbf{y}) = \mathrm{supp}(\widetilde{\mathbf{x}}^*)$. -/
theorem isBoxL0Min_and_support_eq_of_isBoxBasisPursuitSol
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {A : Matrix m n ℝ}
    (hA : ∀ i, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0)
    {b : EuclideanSpace ℝ m} {xTildeStar : EuclideanSpace ℝ n} (hx0 : IsNonnegL0Min A b xTildeStar)
    {c : EuclideanSpace ℝ n} (hc : IsSupportDualCert A (support xTildeStar) c)
    {s : EReal} (hs : (‖xTildeStar.ofLp‖ : EReal) ≤ s) {y : EuclideanSpace ℝ n}
    (hy : IsBoxBasisPursuitSol (colProjWeight A) A b s y) :
    IsBoxL0Min A b s y ∧ support y = support xTildeStar := by
  have hb : A.toEuclideanLin xTildeStar = b :=
    (toLp_mulVec_eq_toEuclideanLin A xTildeStar).symm.trans hx0.1.toEuclideanLin_eq
  have hy_sol : IsBoxBasisPursuitSol (colProjWeight A) A (A.toEuclideanLin xTildeStar) s y := by
    rwa [hb]
  have hsub : support y ⊆ support xTildeStar :=
    support_subset_of_isBoxBasisPursuitSol hA hx0.1.nonneg hc hs hy_sol
  have hy_le : y.l0Norm ≤ xTildeStar.l0Norm := l0Norm_mono_of_support_subset hsub
  have hx_le : xTildeStar.l0Norm ≤ y.l0Norm := hx0.2 y (hy.feasible.mono_bound le_top)
  exact ⟨⟨hy.feasible, fun z hz ↦ hy_le.trans (hx0.2 z (hz.mono_bound le_top))⟩,
    support_eq_of_subset_of_l0Norm_le hsub hx_le⟩

end L0Minimization

/-! ### 4. Exact recovery of constant-strength sources -/

section ConstantStrengthRecovery
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **Exact recovery of constant-strength sources under exact upper box bound.** When no standard
basis vector lies in $\mathcal{N}(\mathsf{A})$, $k > 0$, and $\mathcal{J}$ admits a support dual
certificate, $\mathbf{x}^* = k \sum_{j \in \mathcal{J}} \mathbf{e}_j$ is the unique solution of
box-constrained weighted basis pursuit at upper bound $s = k$. -/
theorem isBoxBasisPursuitSol_constSource_iff_eq {A : Matrix m n ℝ}
    (hA : ∀ i, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0) {k : ℝ} (hk : 0 < k)
    {J : Finset n} {c : EuclideanSpace ℝ n} (hc : IsSupportDualCert A (J : Set n) c)
    {y : EuclideanSpace ℝ n} :
    IsBoxBasisPursuitSol (colProjWeight A) A (A.toEuclideanLin (constSource k J))
      (k : EReal) y ↔ y = constSource k J := by
  have hsupp : support (constSource k J) = (J : Set n) := support_constSource hk.ne' J
  have hc' : IsSupportDualCert A (support (constSource k J)) c := by rwa [hsupp]
  have hnorm : (‖(constSource k J).ofLp‖ : EReal) ≤ (k : EReal) :=
    EReal.coe_le_coe_iff.mpr (norm_ofLp_constSource_le hk.le J)
  have hx_sol : IsBoxBasisPursuitSol (colProjWeight A) A
      (A.toEuclideanLin (constSource k J)) (k : EReal) (constSource k J) :=
    isBoxBasisPursuitSol_self_of_supportDualCert hA (constSource_nonneg hk.le J) hc' hnorm
  refine ⟨fun hy ↦ ?_, fun h ↦ h ▸ hx_sol⟩
  have hy_supp : support y ⊆ (J : Set n) :=
    hsupp ▸ support_subset_of_isBoxBasisPursuitSol hA (constSource_nonneg hk.le J) hc' hnorm hy
  obtain ⟨hy0, hyk⟩ := mem_extendedBox_zero_coe_iff.mp hy.feasible.mem_extendedBox
  have heq_l1 := hy.diagWeightedL1_eq_of_sol hx_sol
  rw [diagWeightedL1_eq_diagWeightedL1Set_of_support_subset _ hy_supp,
    diagWeightedL1_eq_diagWeightedL1Set_of_support_subset _ (by rw [hsupp]),
    diagWeightedL1Set_coe_finset, diagWeightedL1Set_coe_finset] at heq_l1
  have hsum_zero : ∑ j ∈ J, colProjWeight A j * (k - y j) = 0 := by
    have hdiff : (∑ j ∈ J, colProjWeight A j * |constSource k J j|) -
        ∑ j ∈ J, colProjWeight A j * |y j| = 0 := sub_eq_zero.mpr heq_l1.symm
    rw [← Finset.sum_sub_distrib] at hdiff
    refine Eq.trans (Finset.sum_congr rfl fun j hj ↦ ?_) hdiff
    simp only [constSource_apply, hj, ↓reduceIte, abs_of_pos hk, abs_of_nonneg (hy0 j), mul_sub]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_nonneg (colProjWeight_nonneg A j) (sub_nonneg.mpr (hyk j))).mp hsum_zero
  ext i; by_cases hi : i ∈ J
  · have hki : k - y i = 0 :=
      (mul_eq_zero.mp (hall i hi)).resolve_left (colProjWeight_pos_of_ne_zero (hA i)).ne'
    simp only [constSource_apply, hi, ↓reduceIte]; linarith
  · simp only [notMem_support.mp fun hmem ↦ hi (hy_supp hmem), constSource_apply, hi, ↓reduceIte]

end ConstantStrengthRecovery

/-! ### 5. Identifying constant source strength and the signed-bound counterexample -/

section ConstantStrengthIdentification

private lemma mem_boxFeasibleBoundSet_iff_exists_feasible {m n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {k : ℝ} {J : Finset n} {s : ℝ} :
    s ∈ boxFeasibleBoundSet A k J ↔
      ∃ x, IsBoxBasisPursuitFeasible A (A.toEuclideanLin (constSource k J)) (s : EReal) x := by
  simp only [mem_boxFeasibleBoundSet_iff, isBoxBasisPursuitFeasible_iff,
    mem_extendedBox_zero_coe_iff, toLp_mulVec_eq_toEuclideanLin, and_assoc]

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Optimal value function $g(s) = \inf \{\|\mathsf{W}\mathbf{x}\|_1 \mid 0 \le \mathbf{x} \le s
\text{ and } \mathsf{A}\mathbf{x} = \mathsf{A}(k \sum_{j \in \mathcal{J}} \mathbf{e}_j)\}$ for
recovering an unknown constant source strength $k$. -/
noncomputable def constStrengthValue (A : Matrix m n ℝ) (k : ℝ) (J : Finset n) (s : ℝ) : ℝ :=
  sInf (diagWeightedL1 (colProjWeight A) ''
    {x | IsBoxBasisPursuitFeasible A (A.toEuclideanLin (constSource k J)) (s : EReal) x})

theorem constStrengthValue_def (A : Matrix m n ℝ) (k : ℝ) (J : Finset n) (s : ℝ) :
    constStrengthValue A k J s = sInf (diagWeightedL1 (colProjWeight A) ''
      {x | IsBoxBasisPursuitFeasible A (A.toEuclideanLin (constSource k J))
        (s : EReal) x}) := by rfl

/-- For every feasible bound $s \in \text{boxFeasibleBoundSet}$, the infimum defining
`constStrengthValue A k J s` is attained by an optimal box-constrained basis pursuit solution. -/
theorem exists_sol_and_constStrengthValue_eq {A : Matrix m n ℝ} {k : ℝ} {J : Finset n} {s : ℝ}
    (hs : s ∈ boxFeasibleBoundSet A k J) :
    ∃ y, IsBoxBasisPursuitSol (colProjWeight A) A (A.toEuclideanLin (constSource k J))
      (s : EReal) y ∧ constStrengthValue A k J s = diagWeightedL1 (colProjWeight A) y := by
  obtain ⟨y, hy⟩ := exists_isBoxBasisPursuitSol_of_feasible (colProjWeight_nonneg A)
    (mem_boxFeasibleBoundSet_iff_exists_feasible.mp hs)
  rw [constStrengthValue_def]
  exact ⟨y, hy, hy.eq_sInf.symm⟩

/-- The optimal value function `constStrengthValue A k J` is non-increasing on
`boxFeasibleBoundSet A k J`. -/
theorem antitoneOn_constStrengthValue (A : Matrix m n ℝ) (k : ℝ) (J : Finset n) :
    AntitoneOn (constStrengthValue A k J) (boxFeasibleBoundSet A k J) := by
  intro s₁ hs₁ s₂ hs₂ hs
  obtain ⟨y₁, hy₁, hval₁⟩ := exists_sol_and_constStrengthValue_eq hs₁
  obtain ⟨y₂, hy₂, hval₂⟩ := exists_sol_and_constStrengthValue_eq hs₂
  rw [hval₁, hval₂]; exact hy₂.le (hy₁.feasible.mono_bound (EReal.coe_le_coe_iff.mpr hs))

/-- On `Set.Ico 0 k ∩ boxFeasibleBoundSet A k J` for a nonempty support $\mathcal{J}$ with $k > 0$
and a support dual certificate, `constStrengthValue A k J s` strictly exceeds
$\|\mathsf{W}\mathbf{x}^*\|_1$. -/
theorem constStrengthValue_gt_of_mem_boxFeasibleBoundSet {A : Matrix m n ℝ}
    (hA : ∀ i, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0) {k : ℝ} (hk : 0 < k)
    {J : Finset n} (hJ : J.Nonempty) {c : EuclideanSpace ℝ n}
    (hc : IsSupportDualCert A (J : Set n) c) {s : ℝ}
    (hs : s ∈ Set.Ico 0 k ∩ boxFeasibleBoundSet A k J) :
    diagWeightedL1 (colProjWeight A) (constSource k J) < constStrengthValue A k J s := by
  obtain ⟨y, hy, hval⟩ := exists_sol_and_constStrengthValue_eq hs.2; rw [hval]
  have hy_feas_k : IsBoxBasisPursuitFeasible A (A.toEuclideanLin (constSource k J))
      (k : EReal) y := hy.feasible.mono_bound (EReal.coe_le_coe_iff.mpr hs.1.2.le)
  have hx_sol_k : IsBoxBasisPursuitSol (colProjWeight A) A
      (A.toEuclideanLin (constSource k J)) (k : EReal) (constSource k J) :=
    (isBoxBasisPursuitSol_constSource_iff_eq hA hk hc).mpr rfl
  refine (hx_sol_k.le hy_feas_k).lt_of_ne fun heq ↦ ?_
  have hy_eq : y = constSource k J := (isBoxBasisPursuitSol_constSource_iff_eq hA hk hc).mp
    (isBoxBasisPursuitSol_iff.mpr ⟨hy_feas_k, fun x hx ↦ heq ▸ hx_sol_k.le hx⟩)
  obtain ⟨j, hj⟩ := hJ
  have hyj_le : y j ≤ s := (mem_extendedBox_zero_coe_iff.mp hy.feasible.mem_extendedBox).2 j
  simp only [hy_eq, constSource_apply, hj, ↓reduceIte] at hyj_le; linarith [hs.1.2]

/-- For $s \ge k > 0$ under a support dual certificate on $\mathcal{J}$, $s$ belongs to
`boxFeasibleBoundSet A k J` and `constStrengthValue A k J s` equals
$\|\mathsf{W}\mathbf{x}^*\|_1$. -/
theorem constStrengthValue_eq_of_ge {A : Matrix m n ℝ}
    (hA : ∀ i, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0) {k : ℝ} (hk : 0 < k)
    {J : Finset n} {c : EuclideanSpace ℝ n} (hc : IsSupportDualCert A (J : Set n) c)
    {s : ℝ} (hs : k ≤ s) :
    s ∈ boxFeasibleBoundSet A k J ∧
      constStrengthValue A k J s = diagWeightedL1 (colProjWeight A) (constSource k J) := by
  have hc' : IsSupportDualCert A (support (constSource k J)) c := by
    rwa [support_constSource hk.ne' J]
  have hnorm : (‖(constSource k J).ofLp‖ : EReal) ≤ (s : EReal) :=
    EReal.coe_le_coe_iff.mpr ((norm_ofLp_constSource_le hk.le J).trans hs)
  have hx_sol := isBoxBasisPursuitSol_self_of_supportDualCert hA (constSource_nonneg hk.le J) hc'
    hnorm
  rw [constStrengthValue_def]
  exact ⟨mem_boxFeasibleBoundSet_of_ge hk.le hs A J, hx_sol.eq_sInf.symm⟩

/-- **Constant source strength identification on `boxFeasibleBoundSet`.** When no standard basis
vector lies in $\mathcal{N}(\mathsf{A})$, $k > 0$, $\mathcal{J}$ is nonempty, and $\mathcal{J}$
admits a support dual certificate, `constStrengthValue A k J` is non-increasing on
`boxFeasibleBoundSet A k J`, strictly exceeds $\|\mathsf{W}\mathbf{x}^*\|_1$ on
`Set.Ico 0 k ∩ boxFeasibleBoundSet A k J`, and equals $\|\mathsf{W}\mathbf{x}^*\|_1$ for all
$s \ge k$. -/
theorem constStrength_identification_on_boxFeasibleBoundSet {A : Matrix m n ℝ}
    (hA : ∀ i, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0) {k : ℝ} (hk : 0 < k)
    {J : Finset n} (hJ : J.Nonempty) {c : EuclideanSpace ℝ n}
    (hc : IsSupportDualCert A (J : Set n) c) :
    AntitoneOn (constStrengthValue A k J) (boxFeasibleBoundSet A k J) ∧
      (∀ s ∈ Set.Ico 0 k ∩ boxFeasibleBoundSet A k J,
        diagWeightedL1 (colProjWeight A) (constSource k J) < constStrengthValue A k J s) ∧
      ∀ s, k ≤ s → s ∈ boxFeasibleBoundSet A k J ∧
        constStrengthValue A k J s = diagWeightedL1 (colProjWeight A) (constSource k J) := by
  exact ⟨antitoneOn_constStrengthValue A k J,
    fun _ hs ↦ constStrengthValue_gt_of_mem_boxFeasibleBoundSet hA hk hJ hc hs,
    fun _ hs ↦ constStrengthValue_eq_of_ge hA hk hc hs⟩

end ConstantStrengthIdentification

section SignedBoundCounterexample

/-- Explicit $1 \times 3$ forward matrix $\mathsf{A} = [1\;\;-1\;\;-1]$ separating the signed bound
set `paperFeasibleBoundSet` from the nonnegative box bound set `boxFeasibleBoundSet`. -/
def signedBoundCounterexampleMatrix : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![(1 : ℝ), -1, -1]]

theorem signedBoundCounterexampleMatrix_def :
    signedBoundCounterexampleMatrix = Matrix.of ![![(1 : ℝ), -1, -1]] := by rfl

private lemma signedBoundCounterexampleMatrix_mul_transpose :
    signedBoundCounterexampleMatrix * signedBoundCounterexampleMatrixᵀ =
      (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; fin_cases i; fin_cases j
  norm_num [signedBoundCounterexampleMatrix_def, Matrix.mul_apply, Fin.sum_univ_three]

private lemma signedBoundCounterexampleMatrix_pinv :
    signedBoundCounterexampleMatrix.pinv = (1 / 3 : ℝ) • signedBoundCounterexampleMatrixᵀ := by
  let A := signedBoundCounterexampleMatrix
  let G : Matrix (Fin 3) (Fin 1) ℝ := (1 / 3 : ℝ) • Aᵀ
  have hAG : A * G = 1 := by
    dsimp [G]; rw [Matrix.mul_smul, signedBoundCounterexampleMatrix_mul_transpose, smul_smul]
    norm_num
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ((isMoorePenroseInverse_def A G).mpr
    ⟨by rw [hAG, Matrix.one_mul], by rw [Matrix.mul_assoc, hAG, Matrix.mul_one],
      by rw [hAG]; exact isHermitian_one, ?_⟩)
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  dsimp [G]; rw [smul_mul, transpose_smul, transpose_mul, transpose_transpose]

private lemma signedBoundCounterexampleMatrix_pinvProj_single (i : Fin 3) :
    (pinvProj signedBoundCounterexampleMatrix).toEuclideanLin (EuclideanSpace.single i 1) =
      (if i = 0 then (1 / 3 : ℝ) else (-1 / 3 : ℝ)) • WithLp.toLp 2 ![(1 : ℝ), -1, -1] := by
  ext k; rw [pinvProj_def, signedBoundCounterexampleMatrix_pinv]
  fin_cases i <;> fin_cases k <;>
    norm_num [signedBoundCounterexampleMatrix_def, Matrix.toLpLin_apply, Matrix.mul_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_one]

private lemma norm_signedBoundVec :
    ‖(WithLp.toLp 2 ![(1 : ℝ), -1, -1] : EuclideanSpace ℝ (Fin 3))‖ = Real.sqrt 3 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num

private lemma signedBoundCounterexampleMatrix_normProjCol (i : Fin 3) :
    normProjCol signedBoundCounterexampleMatrix i =
      (if i = 0 then (1 : ℝ) else (-1 : ℝ)) •
        ((Real.sqrt 3)⁻¹ • WithLp.toLp 2 ![(1 : ℝ), -1, -1]) := by
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hdiv : Real.sqrt 3 * (1 / 3 : ℝ) = (Real.sqrt 3)⁻¹ :=
    mul_left_cancel₀ hsqrt.ne' (by rw [← mul_assoc, hsq, mul_inv_cancel₀ hsqrt.ne']; norm_num)
  have hw : colProjWeight signedBoundCounterexampleMatrix i = (Real.sqrt 3)⁻¹ := by
    rw [colProjWeight_def, signedBoundCounterexampleMatrix_pinvProj_single, norm_smul,
      norm_signedBoundVec, Real.norm_eq_abs]
    have habs : |if i = 0 then (1 / 3 : ℝ) else -1 / 3| = 1 / 3 := by split_ifs <;> norm_num
    rw [habs, mul_comm, hdiv]
  rw [normProjCol_def, hw, inv_inv, signedBoundCounterexampleMatrix_pinvProj_single,
    smul_smul, smul_smul]; congr 1
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte, one_mul]; exact hdiv
  · simp only [hi, ↓reduceIte, neg_one_mul, show (-1 / 3 : ℝ) = -(1 / 3) by norm_num, mul_neg, hdiv]

/-- **Counterexample separating `paperFeasibleBoundSet` from `boxFeasibleBoundSet`.** For
$\mathsf{A} = [1\;\;-1\;\;-1] \in \mathbb{R}^{1 \times 3}$, $\mathcal{N}(\mathsf{A})$ is nontrivial,
no standard basis vector lies in $\mathcal{N}(\mathsf{A})$, and $\mathcal{J} = \{0\}$ admits an
explicit support dual certificate, yet $s = 1/2$ lies in $[0, 1) \cap
\text{paperFeasibleBoundSet}$ while `boxFeasibleBoundSet` and the box-constrained basis pursuit
feasible set at $s = 1/2$ are empty. -/
theorem exists_mem_paperFeasibleBoundSet_not_boxFeasible :
    let A := signedBoundCounterexampleMatrix
    (∃ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 ∧ A.toEuclideanLin v = 0) ∧
      (∀ i : Fin 3, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0) ∧
      IsSupportDualCert A ({0} : Set (Fin 3))
        ((Real.sqrt 3)⁻¹ • WithLp.toLp 2 ![(1 : ℝ), -1, -1]) ∧
      (1 / 2 : ℝ) ∈ Set.Ico 0 1 ∩ paperFeasibleBoundSet A 1 {0} ∧
      (1 / 2 : ℝ) ∉ boxFeasibleBoundSet A 1 {0} ∧
      {x | IsBoxBasisPursuitFeasible A (A.toEuclideanLin (constSource 1 {0}))
        ((1 / 2 : ℝ) : EReal) x} = ∅ := by
  intro A
  let c : EuclideanSpace ℝ (Fin 3) := (Real.sqrt 3)⁻¹ • WithLp.toLp 2 ![(1 : ℝ), -1, -1]
  have hc_inner : ⟪c, c⟫_ℝ = 1 := by
    have hsqrt : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [real_inner_self_eq_norm_sq, norm_smul, norm_signedBoundVec, Real.norm_eq_abs,
      abs_inv, abs_of_pos (Real.sqrt_pos.mpr (by norm_num)), inv_mul_cancel₀ hsqrt, one_pow]
  have hno_box : ∀ x : EuclideanSpace ℝ (Fin 3), (∀ i, 0 ≤ x i) → (∀ i, x i ≤ 1 / 2) →
      A.toEuclideanLin x ≠ A.toEuclideanLin (constSource 1 {0}) := fun x hx0 hxs hAx ↦ by
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) hAx
    simp only [A, signedBoundCounterexampleMatrix_def, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, constSource_apply] at h0
    norm_num at h0; linarith [hxs 0, hx0 1, hx0 2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨WithLp.toLp 2 ![(1 : ℝ), 1, 0],
      fun h0 ↦ by
        have h := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) h0; norm_num at h, ?_⟩
    ext r; fin_cases r
    norm_num [A, signedBoundCounterexampleMatrix_def, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three]
  · intro i h0; have h := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) h0
    fin_cases i <;>
      norm_num [A, signedBoundCounterexampleMatrix_def, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three] at h
  · rw [isSupportDualCert_iff]; refine ⟨fun j hj ↦ ?_, fun i hi ↦ ?_⟩
    · rw [Set.mem_singleton_iff.mp hj, signedBoundCounterexampleMatrix_normProjCol]
      simp only [↓reduceIte, one_smul]; exact hc_inner
    · have hi0 : i ≠ 0 := by simpa using hi
      rw [signedBoundCounterexampleMatrix_normProjCol]
      simp only [hi0, ↓reduceIte, neg_one_smul, inner_neg_left]; linarith [sq_nonneg ‖c‖]
  · refine ⟨by norm_num, mem_paperFeasibleBoundSet_iff.mpr
      ⟨WithLp.toLp 2 ![(1 / 2 : ℝ), -1 / 2, 0], ?_, ?_⟩⟩
    · refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_; fin_cases i <;> norm_num
    · ext r; fin_cases r
      simp only [A, signedBoundCounterexampleMatrix_def, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three, constSource_apply]; norm_num
  · rw [mem_boxFeasibleBoundSet_iff]; rintro ⟨x, hx0, hxs, hAx⟩; exact hno_box x hx0 hxs hAx
  · ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro hx
    obtain ⟨⟨hx0, hxs⟩, hAx⟩ :=
      (isBoxBasisPursuitFeasible_iff.mp hx).imp mem_extendedBox_zero_coe_iff.mp
        fun h ↦ (toLp_mulVec_eq_toEuclideanLin A x).symm.trans h
    exact hno_box x hx0 hxs hAx

end SignedBoundCounterexample

/-! ### 6. Certified supersets and dual-certified support hull -/

section SupportHull
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **Support containment in certified supersets.** If $\mathcal{J}' \supseteq
\mathrm{supp}(\mathbf{x}^*)$ admits a support dual certificate, $\mathbf{x}^* \ge 0$, and
$\|\mathbf{x}^*\|_\infty \le s$, then every box-constrained weighted basis pursuit solution
$\mathbf{y}$ satisfies $\mathrm{supp}(\mathbf{y}) \subseteq \mathcal{J}'$. -/
theorem support_subset_ext_of_supportDualCert {A : Matrix m n ℝ}
    (hA : ∀ i, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0)
    {xStar : EuclideanSpace ℝ n} (hxStar : ∀ i, 0 ≤ xStar i) {J' : Set n}
    (hJ' : support xStar ⊆ J') {c : EuclideanSpace ℝ n} (hc : IsSupportDualCert A J' c)
    {s : EReal} (hs : (‖xStar.ofLp‖ : EReal) ≤ s) {y : EuclideanSpace ℝ n}
    (hy : IsBoxBasisPursuitSol (colProjWeight A) A (A.toEuclideanLin xStar) s y) :
    support y ⊆ J' := by
  have hx_feas : IsBoxBasisPursuitFeasible A (A.toEuclideanLin xStar) s xStar :=
    isBoxBasisPursuitFeasible_iff.mpr
      ⟨mem_extendedBox_zero_const_of_nonneg_of_norm_le hxStar hs,
        toLp_mulVec_eq_toEuclideanLin A xStar⟩
  exact (diagWeightedL1_le_and_support_subset_of_ext_dualCert hA hxStar hJ' hc
    hy.feasible.nonneg
    ((toLp_mulVec_eq_toEuclideanLin A y).symm.trans hy.feasible.toEuclideanLin_eq)).2
    (hy.le hx_feas)

/-- Dual-certified support hull $\overline{\mathcal{J}} = \bigcap \{\mathcal{J}' \supseteq
\mathcal{J} \mid \exists \mathbf{c},\, \mathrm{IsSupportDualCert}\;\mathsf{A}\;\mathcal{J}'\;
\mathbf{c}\}$. -/
def dualCertSupportHull (A : Matrix m n ℝ) (J : Set n) : Set n :=
  ⋂ (J' : Set n) (_ : J ⊆ J' ∧ ∃ c, IsSupportDualCert A J' c), J'

theorem dualCertSupportHull_def (A : Matrix m n ℝ) (J : Set n) :
    dualCertSupportHull A J =
      ⋂ (J' : Set n) (_ : J ⊆ J' ∧ ∃ c, IsSupportDualCert A J' c), J' := by rfl

@[simp, grind =] theorem mem_dualCertSupportHull_iff {A : Matrix m n ℝ} {J : Set n} {i : n} :
    i ∈ dualCertSupportHull A J ↔
      ∀ J' : Set n, J ⊆ J' ∧ (∃ c, IsSupportDualCert A J' c) → i ∈ J' := by
  simp [dualCertSupportHull]

/-- Every index set `J` is contained in `dualCertSupportHull A J`. -/
theorem subset_dualCertSupportHull (A : Matrix m n ℝ) (J : Set n) :
    J ⊆ dualCertSupportHull A J := by
  intro _ hi
  exact mem_dualCertSupportHull_iff.mpr fun _ hJ' ↦ hJ'.1 hi

/-- Every solution $\mathbf{y}$ of box-constrained weighted basis pursuit for $\mathbf{x}^* \ge 0$
with $\|\mathbf{x}^*\|_\infty \le s$ has support in `dualCertSupportHull A (support xStar)`. -/
theorem support_subset_dualCertSupportHull {A : Matrix m n ℝ}
    (hA : ∀ i, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0)
    {xStar : EuclideanSpace ℝ n} (hxStar : ∀ i, 0 ≤ xStar i)
    {s : EReal} (hs : (‖xStar.ofLp‖ : EReal) ≤ s) {y : EuclideanSpace ℝ n}
    (hy : IsBoxBasisPursuitSol (colProjWeight A) A (A.toEuclideanLin xStar) s y) :
    support y ⊆ dualCertSupportHull A (support xStar) := by
  rw [dualCertSupportHull_def]
  exact Set.subset_iInter₂_iff.mpr fun _ ⟨hJ', _, hc⟩ ↦
    support_subset_ext_of_supportDualCert hA hxStar hJ' hc hs hy

end SupportHull

end Papers.arxiv_2206_06069
