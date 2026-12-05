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

public import Papers.arxiv_2206_06069.BasisPursuit
public import Papers.arxiv_2206_06069.RegularizedRecovery

/-!
# Regularized Hypothesis-Sharpness Counterexamples and Joint Non-Vacuity

Full-support negative-margin counterexample, regularized signed-bound counterexample, and a
rank-deficient $2 \times 4$ forward operator simultaneously inhabiting all structural and
dual-certificate hypotheses and instantiating the single-source, basis-pursuit, and regularized
recovery theorems of Ole Løseth Elvetun and Bjørn Fredrik Nielsen, *Box constraints and weighted
sparsity regularization for identifying sources in elliptic PDEs* (`arXiv:2206.06069v1`), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_06069.fullSupportCounterexampleMatrix`,
  `Papers.arxiv_2206_06069.exists_full_support_neg_margin_counterexample`: $1 \times 2$
  full-support counterexample refuting a uniform $c \sqrt{\alpha} / (1 - \gamma)$ bound as
  $\gamma \to -\infty$ when $(\mathrm{supp}(\mathbf{x}^*))^c = \emptyset$.
* `Papers.arxiv_2206_06069.exists_mem_paperFeasibleBoundSet_refutes_reg_lower_bound`: $1 \times 3$
  counterexample on `signedBoundCounterexampleMatrix` refuting the sub-threshold regularized lower
  bound when `boxFeasibleBoundSet` is replaced by `paperFeasibleBoundSet`.
* `Papers.arxiv_2206_06069.intendedDomainMatrix`,
  `Papers.arxiv_2206_06069.intendedDomain_joint_nonvacuity`,
  `Papers.arxiv_2206_06069.intendedDomain_end_to_end_recovery`: $2 \times 4$ rank-deficient
  forward matrix jointly inhabiting all structural and dual-certificate hypotheses and instantiating
  the single-source, basis-pursuit, plateau-identification, and regularized recovery theorems.

## Source correspondence

* Subsection 2.4 (, , ,
  in `arXiv:2206.06069v1`): `fullSupportCounterexampleMatrix`,
  `exists_full_support_neg_margin_counterexample`,
  `exists_mem_paperFeasibleBoundSet_refutes_reg_lower_bound`, `intendedDomainMatrix`,
  `intendedDomain_joint_nonvacuity`, `intendedDomain_end_to_end_recovery`.

## Formalization Notes

* **Full-support negative-margin discrepancy in  and
  (`arXiv:2206.06069v1`, Subsection 2.4)**: When $\mathcal{J}$ is the full index set,
  $(\mathrm{supp}(\mathbf{x}^*))^c = \emptyset$ makes  vacuous for every $\gamma < 1$,
  so sending $\gamma \to -\infty$ refutes  and
  (`exists_full_support_neg_margin_counterexample`).
* **Signed versus nonnegative feasible bound set in  (`arXiv:2206.06069v1`,
  Subsection 2.4)**: Replacing `boxFeasibleBoundSet` with the signed bound set
  `paperFeasibleBoundSet` from  refutes  as $\alpha \to 0^+$
  (`exists_mem_paperFeasibleBoundSet_refutes_reg_lower_bound`).
-/

public section

namespace Papers.arxiv_2206_06069

open Function Matrix BoxProjection Optimization
open scoped ComplexOrder InnerProductSpace Matrix

private lemma pinv_eq_inv_smul_transpose {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {A : Matrix m n ℝ} {c : ℝ} (hc : c ≠ 0) (hAAt : A * Aᵀ = c • (1 : Matrix m m ℝ)) :
    A.pinv = c⁻¹ • Aᵀ := by
  rw [pinv_eq_iff_isMoorePenroseInverse, isMoorePenroseInverse_def]
  have hAG : A * (c⁻¹ • Aᵀ) = (1 : Matrix m m ℝ) := by
    rw [Matrix.mul_smul, hAAt, smul_smul, inv_mul_cancel₀ hc, one_smul]
  refine ⟨by rw [hAG, Matrix.one_mul], by rw [Matrix.mul_assoc, hAG, Matrix.mul_one],
    by rw [hAG]; exact isHermitian_one, ?_⟩
  rw [Matrix.smul_mul, IsHermitian, conjTranspose_smul, star_trivial,
    conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]

private lemma pinvProj_eq_inv_smul_transpose_mul {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] {A : Matrix m n ℝ} {c : ℝ} (hc : c ≠ 0)
    (hAAt : A * Aᵀ = c • (1 : Matrix m m ℝ)) : pinvProj A = c⁻¹ • (Aᵀ * A) := by
  rw [pinvProj_def, pinv_eq_inv_smul_transpose hc hAAt, Matrix.smul_mul]

private lemma diagWeightedL1_constSource_local {n : Type*} [Fintype n] [DecidableEq n]
    (w : n → ℝ) {k : ℝ} (hk : 0 ≤ k) (J : Finset n) :
    diagWeightedL1 w (constSource k J) = k * ∑ j ∈ J, w j := by
  rw [diagWeightedL1_def, Finset.mul_sum, ← Finset.sum_subset J.subset_univ]
  · exact Finset.sum_congr rfl fun j hj ↦ by
      simp only [constSource_apply, hj, ↓reduceIte, abs_of_nonneg hk, mul_comm]
  · intro i _ hi; simp [constSource_apply, hi]

/-! ### 1. Full-support negative-margin counterexample -/

section FullSupportCounterexample

/-- Rank-deficient $1 \times 2$ forward matrix $\mathsf{A} = [1\;\;1]$ exhibiting the full-support
negative-margin failure when $\mathcal{J}^c = \emptyset$. -/
def fullSupportCounterexampleMatrix : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1]]

theorem fullSupportCounterexampleMatrix_def :
    fullSupportCounterexampleMatrix = Matrix.of ![![(1 : ℝ), 1]] := by rfl

private lemma pinvProj_fullSupportCounterexampleMatrix_apply
    (v : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    (pinvProj fullSupportCounterexampleMatrix).toEuclideanLin v k = (1 / 2 : ℝ) * (v 0 + v 1) := by
  have hAAt : fullSupportCounterexampleMatrix * fullSupportCounterexampleMatrixᵀ =
      (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext r s; fin_cases r; fin_cases s
    simp [fullSupportCounterexampleMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  rw [pinvProj_eq_inv_smul_transpose_mul two_ne_zero hAAt]
  fin_cases k <;>
    simp [fullSupportCounterexampleMatrix_def, toLpLin_apply, dotProduct, Fin.sum_univ_two]

private lemma colProjWeight_fullSupportCounterexampleMatrix (i : Fin 2) :
    colProjWeight fullSupportCounterexampleMatrix i = (Real.sqrt 2)⁻¹ := by
  have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)
  have hsq : colProjWeight fullSupportCounterexampleMatrix i ^ 2 = ((Real.sqrt 2)⁻¹) ^ 2 := by
    rw [colProjWeight_def, ← pinvProj_single_apply_self,
      pinvProj_fullSupportCounterexampleMatrix_apply, inv_pow, Real.sq_sqrt zero_le_two]
    fin_cases i <;> simp
  nlinarith [colProjWeight_nonneg fullSupportCounterexampleMatrix i]

/-- **Full-support negative-margin counterexample.** For $\mathsf{A} = [1\;\;1]$, $\mathbf{x}^* =
(1, 1)$, and $\mathbf{d} = \frac{1}{\sqrt{2}}(1, 1)$, $\mathcal{N}(\mathsf{A})$ is nontrivial, no
basis vector lies in $\mathcal{N}(\mathsf{A})$, and `IsMarginDualCert` holds for *every*
$\gamma < 1$; yet for every $c \in \mathbb{R}$, there exist $\alpha > 0$, $s \ge
\|\mathbf{x}^*\|_\infty$, $\gamma < 1$, and a minimizer $\mathbf{y}$ with
$|\|\mathsf{W}\mathbf{y}\|_1 - \|\mathsf{W}\mathbf{x}^*\|_1| > c \sqrt{\alpha} / (1 - \gamma)$. -/
theorem exists_full_support_neg_margin_counterexample :
    let A := fullSupportCounterexampleMatrix
    let xStar : EuclideanSpace ℝ (Fin 2) := constSource 1 Finset.univ
    let d : EuclideanSpace ℝ (Fin 2) := (Real.sqrt 2)⁻¹ • WithLp.toLp 2 ![1, 1]
    (∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ A.toEuclideanLin v = 0) ∧
      (∀ i : Fin 2, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0) ∧
      (∀ i : Fin 2, 0 ≤ xStar i) ∧ (∀ γ < 1, IsMarginDualCert A (support xStar) d γ) ∧
      ∀ c : ℝ, ∃ (α : ℝ) (s : EReal) (γ : ℝ) (y : EuclideanSpace ℝ (Fin 2)),
        0 < α ∧ (‖xStar.ofLp‖ : EReal) ≤ s ∧ γ < 1 ∧ IsProjRegMin A xStar α s y ∧
          c * (Real.sqrt α / (1 - γ)) <
            |diagWeightedL1 (colProjWeight A) y - diagWeightedL1 (colProjWeight A) xStar| := by
  intro A xStar d
  have hcol (i : Fin 2) : (A.toEuclideanLin (EuclideanSpace.single i 1)) 0 = 1 := by
    fin_cases i <;> simp [A, fullSupportCounterexampleMatrix_def, toLpLin_apply]
  have hA (i : Fin 2) : A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0 := fun h0 ↦ by
    have h1 := hcol i; rw [h0] at h1; simp at h1
  have hnull : ∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ A.toEuclideanLin v = 0 :=
    ⟨WithLp.toLp 2 ![1, -1],
      fun hv ↦ by simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hv,
      by ext r; fin_cases r; simp [A, fullSupportCounterexampleMatrix_def, toLpLin_apply]⟩
  have hsupp : support xStar = (Set.univ : Set (Fin 2)) := by
    simpa only [Finset.coe_univ] using support_constSource (n := Fin 2) one_ne_zero Finset.univ
  have hcert (γ : ℝ) : IsMarginDualCert A (support xStar) d γ := by
    rw [hsupp, isMarginDualCert_iff]
    refine ⟨fun j _ ↦ ?_, fun i hi ↦ False.elim (by simp at hi)⟩
    rw [normProjCol_def, colProjWeight_fullSupportCounterexampleMatrix, inv_inv,
      real_inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two,
      pinvProj_fullSupportCounterexampleMatrix_apply _ 0,
      pinvProj_fullSupportCounterexampleMatrix_apply _ 1]
    have hsq2 := inv_mul_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne'
    fin_cases j <;> simp [d] <;> nlinarith [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)]
  refine ⟨hnull, hA, constSource_nonneg zero_le_one Finset.univ, fun γ _ ↦ hcert γ, fun c ↦ ?_⟩
  have hα : (0 : ℝ) < 1 / 4 := by norm_num
  have hs_norm : (‖xStar.ofLp‖ : EReal) ≤ ((1 : ℝ) : EReal) := by
    rw [norm_ofLp_constSource zero_le_one Finset.univ_nonempty]
  obtain ⟨y, hy⟩ := exists_isProjRegMin hA xStar hα (by norm_num : (0 : EReal) ≤ ((1 : ℝ) : EReal))
  have hgap_ne : diagWeightedL1 (colProjWeight A) y ≠
      diagWeightedL1 (colProjWeight A) xStar := by
    intro heq
    obtain ⟨hy0, hy1⟩ := mem_extendedBox_zero_coe_iff.mp hy.mem_extendedBox
    have hsqrt_pos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)
    have hWy : diagWeightedL1 (colProjWeight A) y = (Real.sqrt 2)⁻¹ * (y 0 + y 1) := by
      rw [diagWeightedL1_def, Fin.sum_univ_two, colProjWeight_fullSupportCounterexampleMatrix 0,
        colProjWeight_fullSupportCounterexampleMatrix 1, abs_of_nonneg (hy0 0),
        abs_of_nonneg (hy0 1)]; ring
    have hWx : diagWeightedL1 (colProjWeight A) xStar = (Real.sqrt 2)⁻¹ * 2 := by
      rw [diagWeightedL1_constSource_local _ zero_le_one, Fin.sum_univ_two,
        colProjWeight_fullSupportCounterexampleMatrix 0,
        colProjWeight_fullSupportCounterexampleMatrix 1]; ring
    have hsum2 : y 0 + y 1 = 2 := mul_left_cancel₀ hsqrt_pos.ne' (by linarith)
    have hy_eq : y = xStar := by
      ext k; fin_cases k <;> simp [xStar, constSource_apply] <;> linarith [hy1 0, hy1 1]
    let xTest : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 / 4 : ℝ), 3 / 4]
    have hxTest : xTest ∈ extendedBox 0 (fun _ ↦ ((1 : ℝ) : EReal)) :=
      mem_extendedBox_zero_coe_iff.mpr
        ⟨fun k ↦ by fin_cases k <;> simp [xTest] <;> norm_num,
          fun k ↦ by fin_cases k <;> simp [xTest] <;> norm_num⟩
    have hmin_le := hy.le hxTest
    rw [hy_eq, projRegObj_eq, projRegObj_eq, sub_self, norm_zero] at hmin_le
    have hres : ‖(pinvProj A).toEuclideanLin xTest - (pinvProj A).toEuclideanLin xStar‖ ^ 2 =
        1 / 8 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, PiLp.sub_apply,
        pinvProj_fullSupportCounterexampleMatrix_apply xTest 0,
        pinvProj_fullSupportCounterexampleMatrix_apply xTest 1,
        pinvProj_fullSupportCounterexampleMatrix_apply xStar 0,
        pinvProj_fullSupportCounterexampleMatrix_apply xStar 1]
      simp [xTest, xStar, constSource_apply, Real.norm_eq_abs, sq_abs]; norm_num
    have hWtest : diagWeightedL1 (colProjWeight A) xTest = (Real.sqrt 2)⁻¹ * (3 / 2) := by
      rw [diagWeightedL1_def, Fin.sum_univ_two, colProjWeight_fullSupportCounterexampleMatrix 0,
        colProjWeight_fullSupportCounterexampleMatrix 1]; simp [xTest]; norm_num; ring
    rw [hres, hWtest, hWx] at hmin_le
    have hmul := mul_le_mul_of_nonneg_right (by linarith : (Real.sqrt 2)⁻¹ ≤ 1 / 2)
      (Real.sqrt_nonneg 2)
    rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne'] at hmul
    nlinarith [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  set gap := |diagWeightedL1 (colProjWeight A) y - diagWeightedL1 (colProjWeight A) xStar|
  have hgap_pos : 0 < gap := abs_pos.mpr (sub_ne_zero.mpr hgap_ne)
  let M : ℝ := max c 0 + 1
  have hM_pos : 0 < M := by positivity
  let γ : ℝ := 1 - M / gap
  refine ⟨1 / 4, ((1 : ℝ) : EReal), γ, y, hα, hs_norm,
    sub_lt_self 1 (div_pos hM_pos hgap_pos), hy, ?_⟩
  rw [show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    show 1 - γ = M / gap by ring, ← mul_div_assoc]
  exact (div_lt_div_of_pos_right (by linarith [le_max_left c 0, le_max_right c 0])
    (div_pos hM_pos hgap_pos)).trans_eq (div_div_cancel₀ hM_pos.ne')

end FullSupportCounterexample

/-! ### 2. Signed-bound counterexample to the regularized sub-threshold lower bound -/

section SignedBoundRegCounterexample

private lemma pinvProj_signedBoundCounterexampleMatrix_apply (v : EuclideanSpace ℝ (Fin 3)) :
    (pinvProj signedBoundCounterexampleMatrix).toEuclideanLin v =
      ((1 / 3 : ℝ) * (v 0 - v 1 - v 2)) • WithLp.toLp 2 ![(1 : ℝ), -1, -1] := by
  have hAAt : signedBoundCounterexampleMatrix * signedBoundCounterexampleMatrixᵀ =
      (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext r s; fin_cases r; fin_cases s
    simp [signedBoundCounterexampleMatrix_def, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  rw [pinvProj_eq_inv_smul_transpose_mul (by norm_num : (3 : ℝ) ≠ 0) hAAt]
  ext k; fin_cases k <;>
    simp [signedBoundCounterexampleMatrix_def, toLpLin_apply, dotProduct,
      Fin.sum_univ_three] <;> ring

private lemma colProjWeight_signedBoundCounterexampleMatrix (i : Fin 3) :
    colProjWeight signedBoundCounterexampleMatrix i = (Real.sqrt 3)⁻¹ := by
  have hsq : colProjWeight signedBoundCounterexampleMatrix i ^ 2 = ((Real.sqrt 3)⁻¹) ^ 2 := by
    rw [colProjWeight_def, ← pinvProj_single_apply_self,
      pinvProj_signedBoundCounterexampleMatrix_apply, inv_pow, Real.sq_sqrt (by norm_num)]
    fin_cases i <;> simp
  have hpos : (0 : ℝ) < (Real.sqrt 3)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  nlinarith [colProjWeight_nonneg signedBoundCounterexampleMatrix i]

/-- **Signed-bound counterexample to the sub-threshold regularized lower bound.** On
$\mathsf{A} = [1\;\;{-1}\;\;{-1}]$ with $k = 1$, $\mathcal{J} = \{0\}$, $\mathbf{d} =
\frac{1}{\sqrt{3}}(1, -1, -1)$, $\gamma = 1 / 2$, and $s = 1 / 2 \in [0, k) \cap
\mathrm{paperFeasibleBoundSet}(\mathsf{A}, k, \mathcal{J})$, for *every* $C \in \mathbb{R}$ there
exist $\alpha > 0$ and a projected regularized minimizer $\mathbf{y}$ strictly violating
$(1 + \frac{(1 - \gamma)(k - s)}{k \gamma})\|\mathsf{W}\mathbf{x}^*\|_1 - C \frac{1}{\gamma}
\sqrt{s} \sqrt{\alpha}$. -/
theorem exists_mem_paperFeasibleBoundSet_refutes_reg_lower_bound :
    let A := signedBoundCounterexampleMatrix
    ∃ (d : EuclideanSpace ℝ (Fin 3)) (k : ℝ) (J : Finset (Fin 3)) (γ s : ℝ),
      (∃ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 ∧ A.toEuclideanLin v = 0) ∧
        (∀ i : Fin 3, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0) ∧
        0 < k ∧ J.Nonempty ∧ 0 < γ ∧ γ < 1 ∧ IsMarginDualCert A (J : Set (Fin 3)) d γ ∧
        s ∈ Set.Ico 0 k ∩ paperFeasibleBoundSet A k J ∧
        ∀ C : ℝ, ∃ (α : ℝ) (y : EuclideanSpace ℝ (Fin 3)),
          0 < α ∧ IsProjRegMin A (constSource k J) α (s : EReal) y ∧
            diagWeightedL1 (colProjWeight A) y <
              (1 + (1 - γ) * (k - s) / (k * γ)) *
                  diagWeightedL1 (colProjWeight A) (constSource k J) -
                C * (1 / γ) * Real.sqrt s * Real.sqrt α := by
  intro A
  let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 : ℝ), -1, -1]
  let d : EuclideanSpace ℝ (Fin 3) := (Real.sqrt 3)⁻¹ • u
  let J : Finset (Fin 3) := {0}
  have h3_pos : (0 : ℝ) < 3 := by norm_num
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr h3_pos
  have hu_norm_sq : ‖u‖ ^ 2 = 3 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [u]; norm_num
  have hnull : ∃ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 ∧ A.toEuclideanLin v = 0 :=
    ⟨WithLp.toLp 2 ![1, 1, 0],
      fun hv ↦ by simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) hv,
      by ext r; fin_cases r; simp [A, signedBoundCounterexampleMatrix_def, toLpLin_apply]⟩
  have hA (i : Fin 3) : A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) h0
    fin_cases i <;> simp [A, signedBoundCounterexampleMatrix_def, toLpLin_apply] at h1
  have hinner_col (i : Fin 3) : ⟪normProjCol A i, d⟫_ℝ = u i := by
    rw [normProjCol_def, colProjWeight_signedBoundCounterexampleMatrix, inv_inv,
      pinvProj_signedBoundCounterexampleMatrix_apply, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, PiLp.inner_apply, Fin.sum_univ_three]
    fin_cases i <;> simp [u] <;> nlinarith [Real.sq_sqrt h3_pos.le, inv_mul_cancel₀ hsqrt3_pos.ne']
  have hcert : IsMarginDualCert A (J : Set (Fin 3)) d (1 / 2) := by
    rw [isMarginDualCert_iff]; refine ⟨fun j hj ↦ ?_, fun i hi ↦ ?_⟩
    · obtain rfl : j = 0 := by simpa [J] using hj
      rw [hinner_col 0]; rfl
    · have hi0 : i ≠ 0 := by simpa [J] using hi
      rw [hinner_col i]; fin_cases i
      · exact False.elim (hi0 rfl)
      · simp [u]; norm_num
      · simp [u]; norm_num
  have hs_mem : (1 / 2 : ℝ) ∈ Set.Ico 0 1 ∩ paperFeasibleBoundSet A 1 J := by
    refine ⟨⟨by norm_num, by norm_num⟩, mem_paperFeasibleBoundSet_iff.mpr ?_⟩
    let z : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(0 : ℝ), -1 / 2, -1 / 2]
    refine ⟨z, (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by fin_cases i <;> simp [z], ?_⟩
    ext r; fin_cases r
    simp [A, z, J, signedBoundCounterexampleMatrix_def, constSource_apply, toLpLin_apply,
      dotProduct]; norm_num
  refine ⟨d, 1, J, 1 / 2, 1 / 2, hnull, hA, zero_lt_one, Finset.singleton_nonempty 0,
    by norm_num, by norm_num, hcert, hs_mem, fun C ↦ ?_⟩
  let M : ℝ := max C 0 + 1; have hM_pos : 0 < M := by positivity
  let α : ℝ := (1 / (4 * M * Real.sqrt 3)) ^ 2
  have hα_pos : 0 < α := sq_pos_of_pos (div_pos zero_lt_one (by positivity))
  obtain ⟨y, hy⟩ := exists_isProjRegMin hA (constSource 1 J) hα_pos
    (EReal.coe_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
  obtain ⟨hy0, hys⟩ := mem_extendedBox_zero_coe_iff.mp hy.mem_extendedBox
  let y' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![y 0, 0, 0]
  have hy'_mem : y' ∈ extendedBox 0 (fun _ ↦ ((1 / 2 : ℝ) : EReal)) :=
    mem_extendedBox_zero_coe_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> simp [y', hy0 0],
        fun i ↦ by fin_cases i <;> [exact hys 0; simp [y']; simp [y']]⟩
  have hres_diff (x : EuclideanSpace ℝ (Fin 3)) :
      ‖(pinvProj A).toEuclideanLin x - (pinvProj A).toEuclideanLin (constSource 1 J)‖ ^ 2 =
        (1 / 3 : ℝ) * (x 0 - x 1 - x 2 - 1) ^ 2 := by
    have hsub : (pinvProj A).toEuclideanLin x - (pinvProj A).toEuclideanLin (constSource 1 J) =
        ((1 / 3 : ℝ) * (x 0 - x 1 - x 2 - 1)) • u := by
      rw [pinvProj_signedBoundCounterexampleMatrix_apply x,
        pinvProj_signedBoundCounterexampleMatrix_apply (constSource 1 J), ← sub_smul]
      congr 1; simp [J, constSource_apply]; ring
    rw [hsub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hu_norm_sq]; ring
  have hy'0 : y' 0 = y 0 := rfl; have hy'1 : y' 1 = 0 := rfl; have hy'2 : y' 2 = 0 := rfl
  have hres_le :
      ‖(pinvProj A).toEuclideanLin y' - (pinvProj A).toEuclideanLin (constSource 1 J)‖ ^ 2 ≤
        ‖(pinvProj A).toEuclideanLin y - (pinvProj A).toEuclideanLin (constSource 1 J)‖ ^ 2 := by
    rw [hres_diff y', hres_diff y, hy'0, hy'1, hy'2]; nlinarith [hys 0, hy0 1, hy0 2]
  have hmin_le := hy.le hy'_mem; rw [projRegObj_eq, projRegObj_eq] at hmin_le
  have hWy_le_y' : diagWeightedL1 (colProjWeight A) y ≤ diagWeightedL1 (colProjWeight A) y' :=
    le_of_mul_le_mul_left (by linarith) hα_pos
  have hWy'_le : diagWeightedL1 (colProjWeight A) y' ≤ (1 / 2 : ℝ) * (Real.sqrt 3)⁻¹ := by
    rw [diagWeightedL1_def, Fin.sum_univ_three, colProjWeight_signedBoundCounterexampleMatrix 0,
      colProjWeight_signedBoundCounterexampleMatrix 1,
      colProjWeight_signedBoundCounterexampleMatrix 2,
      hy'0, hy'1, hy'2, abs_of_nonneg (hy0 0), abs_zero, mul_zero, add_zero, add_zero]
    linarith [mul_le_mul_of_nonneg_left (hys 0) (inv_nonneg.mpr hsqrt3_pos.le)]
  have hWx : diagWeightedL1 (colProjWeight A) (constSource 1 J) = (Real.sqrt 3)⁻¹ := by
    rw [diagWeightedL1_constSource_local _ zero_le_one J, Finset.sum_singleton,
      colProjWeight_signedBoundCounterexampleMatrix 0, one_mul]
  have hsqrt_half_le : Real.sqrt (1 / 2 : ℝ) ≤ 1 := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)
  have hsqrt_α : Real.sqrt α = 1 / (4 * M * Real.sqrt 3) :=
    Real.sqrt_sq (div_pos zero_lt_one (by positivity)).le
  have herr_lt : C * (1 / (1 / 2 : ℝ)) * Real.sqrt (1 / 2 : ℝ) * Real.sqrt α <
      (Real.sqrt 3)⁻¹ := by
    have hle1 : C * (1 / (1 / 2 : ℝ)) * Real.sqrt (1 / 2 : ℝ) * Real.sqrt α ≤
        M * (1 / (1 / 2 : ℝ)) * Real.sqrt (1 / 2 : ℝ) * Real.sqrt α :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith [le_max_left C 0]) (by norm_num))
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have hle2 : M * (1 / (1 / 2 : ℝ)) * Real.sqrt (1 / 2 : ℝ) * Real.sqrt α ≤
        (1 / 2 : ℝ) * (Real.sqrt 3)⁻¹ := by
      rw [hsqrt_α, show (1 / (1 / 2 : ℝ)) = 2 by norm_num]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_half_le (by positivity))
        (div_pos zero_lt_one (by positivity)).le).trans_eq
          (by field_simp [hM_pos.ne', hsqrt3_pos.ne']; ring)
    linarith [inv_pos.mpr hsqrt3_pos]
  refine ⟨α, y, hα_pos, hy, ?_⟩
  rw [hWx, show (1 + (1 - (1 / 2 : ℝ)) * (1 - 1 / 2) / (1 * (1 / 2))) = 3 / 2 by norm_num]
  linarith [hWy_le_y'.trans hWy'_le]

end SignedBoundRegCounterexample

/-! ### 3. Rank-deficient $2 \times 4$ intended-domain witness and end-to-end recovery -/

section IntendedDomainWitness

/-- Rank-deficient $2 \times 4$ forward matrix
$\mathsf{A} = \begin{bmatrix} 2 & 1 & 1 & 0 \\ 0 & 1 & -1 & 2 \end{bmatrix}$ simultaneously
inhabiting the rank-deficient, pairwise-independent, $\gamma$-margin dual-certificate, and
sub-threshold and super-threshold box-feasible regimes. -/
def intendedDomainMatrix : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![(2 : ℝ), 1, 1, 0], ![0, 1, -1, 2]]

theorem intendedDomainMatrix_def :
    intendedDomainMatrix = Matrix.of ![![(2 : ℝ), 1, 1, 0], ![0, 1, -1, 2]] := by rfl

private lemma pinvProj_intendedDomainMatrix :
    pinvProj intendedDomainMatrix = (6 : ℝ)⁻¹ • (intendedDomainMatrixᵀ * intendedDomainMatrix) :=
  pinvProj_eq_inv_smul_transpose_mul (by norm_num)
    (by ext r s; fin_cases r <;> fin_cases s <;>
          simp [intendedDomainMatrix_def, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num)

private lemma linearIndependent_fin2_of_det_ne_zero {u v : EuclideanSpace ℝ (Fin 2)}
    (hdet : u 0 * v 1 - u 1 * v 0 ≠ 0) : LinearIndependent ℝ ![u, v] := by
  rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
  have h0 : g 0 * u 0 + g 1 * v 0 = 0 := by
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using
      congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hg
  have h1 : g 0 * u 1 + g 1 * v 1 = 0 := by
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using
      congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hg
  have hg0 : g 0 = 0 := mul_left_cancel₀ hdet (by linear_combination v 1 * h0 - v 0 * h1)
  have hg1 : g 1 = 0 := mul_left_cancel₀ hdet (by linear_combination -u 1 * h0 + u 0 * h1)
  intro k; fin_cases k <;> [exact hg0; exact hg1]

private lemma colProjWeight_intendedDomainMatrix_sq (i : Fin 4) :
    colProjWeight intendedDomainMatrix i ^ 2 = if i = 0 ∨ i = 3 then 2 / 3 else 1 / 3 := by
  rw [colProjWeight_def, ← pinvProj_single_apply_self, pinvProj_intendedDomainMatrix]
  fin_cases i <;>
    simp [intendedDomainMatrix_def, toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    norm_num

/-- **Joint non-vacuity of the rank-deficient regularized recovery regime.** On the $2 \times 4$
matrix `intendedDomainMatrix` with $k = 1$, $\mathcal{J} = \{0\}$, $\mathbf{c} =
\frac{1}{\sqrt{6}}(2, 1, 1, 0)$, and $\gamma = 3 / 4$, $\mathcal{N}(\mathsf{A})$ has dimension at
least $2$, no basis vector lies in $\mathcal{N}(\mathsf{A})$, all columns are pairwise linearly
independent, $\mathbf{c}$ satisfies both `IsSupportDualCert` and `IsMarginDualCert` with
$\gamma = 3 / 4 \in (0, 1)$, and both $s = 2 / 3 \in [0, 1) \cap S_+$ and $s = 1 \in S_+$ hold. -/
theorem intendedDomain_joint_nonvacuity :
    let A := intendedDomainMatrix; let J : Finset (Fin 4) := {0}
    let c : EuclideanSpace ℝ (Fin 4) := (Real.sqrt 6)⁻¹ • WithLp.toLp 2 ![2, 1, 1, 0]
    let γ : ℝ := 3 / 4
    (∃ v₁ v₂ : EuclideanSpace ℝ (Fin 4),
        LinearIndependent ℝ ![v₁, v₂] ∧ A.toEuclideanLin v₁ = 0 ∧ A.toEuclideanLin v₂ = 0) ∧
      (∀ i : Fin 4, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0) ∧
      (Pairwise fun i j : Fin 4 ↦ LinearIndependent ℝ
        ![A.toEuclideanLin (EuclideanSpace.single i 1),
          A.toEuclideanLin (EuclideanSpace.single j 1)]) ∧
      (0 < γ ∧ γ < 1 ∧ IsSupportDualCert A (J : Set (Fin 4)) c ∧
        IsMarginDualCert A (J : Set (Fin 4)) c γ) ∧
      ((2 / 3 : ℝ) ∈ Set.Ico 0 1 ∩ boxFeasibleBoundSet A 1 J ∧
        (1 : ℝ) ∈ boxFeasibleBoundSet A 1 J) := by
  intro A J c γ
  have hnull : ∃ v₁ v₂ : EuclideanSpace ℝ (Fin 4),
      LinearIndependent ℝ ![v₁, v₂] ∧ A.toEuclideanLin v₁ = 0 ∧ A.toEuclideanLin v₂ = 0 := by
    let v₁ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, -2, 0, 1]
    let v₂ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 0, -2, -1]
    refine ⟨v₁, v₂, Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_,
      by ext r; fin_cases r <;> simp [A, v₁, intendedDomainMatrix_def, toLpLin_apply],
      by ext r; fin_cases r <;> simp [A, v₂, intendedDomainMatrix_def, toLpLin_apply]⟩
    rw [Fin.sum_univ_two] at hg
    have hg0 : g 0 = 0 := by
      simpa [v₁, v₂] using congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 1) hg
    have hg1 : g 1 = 0 := by
      simpa [v₁, v₂] using congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 2) hg
    intro k; fin_cases k <;> [exact hg0; exact hg1]
  have hA (i : Fin 4) : A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0
    have h01 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h0
    fin_cases i <;> simp [A, intendedDomainMatrix_def, toLpLin_apply] at h00 h01
  have hpair : Pairwise fun i j : Fin 4 ↦ LinearIndependent ℝ
      ![A.toEuclideanLin (EuclideanSpace.single i 1),
        A.toEuclideanLin (EuclideanSpace.single j 1)] := fun i j hij ↦
    linearIndependent_fin2_of_det_ne_zero (by
      fin_cases i <;> fin_cases j <;> simp_all [A, intendedDomainMatrix_def, toLpLin_apply]
      norm_num)
  have hPc : (pinvProj A).toEuclideanLin c = c := by
    rw [pinvProj_intendedDomainMatrix]; ext k; fin_cases k <;>
      simp [c, intendedDomainMatrix_def, toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] <;> ring
  have hinner_col (i : Fin 4) : ⟪normProjCol A i, c⟫_ℝ = (colProjWeight A i)⁻¹ * c i := by
    rw [normProjCol_def, real_inner_smul_left, ← pinvProj_toEuclideanLin_apply A c i, hPc]
  have hw (i : Fin 4) :
      colProjWeight A i = Real.sqrt (if i = 0 ∨ i = 3 then 2 / 3 else 1 / 3) := by
    rw [← Real.sqrt_sq (colProjWeight_nonneg A i), colProjWeight_intendedDomainMatrix_sq i]
  have hprod0 : Real.sqrt (2 / 3 : ℝ) * Real.sqrt 6 = 2 := by
    rw [← Real.sqrt_mul (by norm_num), show (2 / 3 : ℝ) * 6 = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two]
  have hprod1 : Real.sqrt (1 / 3 : ℝ) * Real.sqrt 6 = Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by norm_num), show (1 / 3 : ℝ) * 6 = 2 by norm_num]
  have hinv_sqrt2_lt : (Real.sqrt 2)⁻¹ < 3 / 4 := by
    rw [inv_lt_iff_one_lt_mul₀ (Real.sqrt_pos.mpr zero_lt_two)]
    nlinarith [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hmargin : IsMarginDualCert A (J : Set (Fin 4)) c γ := by
    rw [isMarginDualCert_iff]; refine ⟨fun j hj ↦ ?_, fun i hi ↦ ?_⟩
    · obtain rfl : j = 0 := by simpa [J] using hj
      rw [hinner_col 0, show colProjWeight A 0 = Real.sqrt (2 / 3) by simpa using hw 0,
        show c 0 = (Real.sqrt 6)⁻¹ * 2 from rfl, show (Real.sqrt (2 / 3 : ℝ))⁻¹ *
          ((Real.sqrt 6)⁻¹ * 2) = (Real.sqrt (2 / 3 : ℝ) * Real.sqrt 6)⁻¹ * 2 by
            rw [mul_inv, mul_assoc], hprod0]; norm_num
    · have hi0 : i ≠ 0 := by simpa [J] using hi
      fin_cases i
      · exact False.elim (hi0 rfl)
      · change ⟪normProjCol A 1, c⟫_ℝ < γ
        rw [hinner_col 1, show colProjWeight A 1 = Real.sqrt (1 / 3) by
            simpa [show ¬ ((1 : Fin 4) = 0 ∨ (1 : Fin 4) = 3) by decide] using hw 1,
          show c 1 = (Real.sqrt 6)⁻¹ by simp [c], ← mul_inv, hprod1]; exact hinv_sqrt2_lt
      · change ⟪normProjCol A 2, c⟫_ℝ < γ
        rw [hinner_col 2, show colProjWeight A 2 = Real.sqrt (1 / 3) by
            simpa [show ¬ ((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 3) by decide] using hw 2,
          show c 2 = (Real.sqrt 6)⁻¹ by simp [c], ← mul_inv, hprod1]; exact hinv_sqrt2_lt
      · change ⟪normProjCol A 3, c⟫_ℝ < γ; rw [hinner_col 3]; simp [c, γ]
  let z : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![(1 / 3 : ℝ), 2 / 3, 2 / 3, 0]
  have hsub_feas : (2 / 3 : ℝ) ∈ Set.Ico 0 1 ∩ boxFeasibleBoundSet A 1 J :=
    ⟨⟨by norm_num, by norm_num⟩, mem_boxFeasibleBoundSet_iff.mpr
      ⟨z, fun i ↦ by fin_cases i <;> simp [z] <;> norm_num,
        fun i ↦ by fin_cases i <;> simp [z] <;> norm_num,
        by ext r; fin_cases r <;>
             simp [A, z, J, intendedDomainMatrix_def, constSource_apply, toLpLin_apply,
               dotProduct]; norm_num⟩⟩
  exact ⟨hnull, hA, hpair, ⟨by norm_num, by norm_num,
    hmargin.isSupportDualCert (by norm_num), hmargin⟩,
    hsub_feas, mem_boxFeasibleBoundSet_of_ge zero_le_one le_rfl A J⟩

/-- **End-to-end instantiation of the single-source, basis-pursuit, plateau-identification, and
regularized recovery theorems on `intendedDomainMatrix`.** -/
theorem intendedDomain_end_to_end_recovery :
    let A := intendedDomainMatrix; let J : Finset (Fin 4) := {0}
    let c : EuclideanSpace ℝ (Fin 4) := (Real.sqrt 6)⁻¹ • WithLp.toLp 2 ![2, 1, 1, 0]
    let γ : ℝ := 3 / 4
    (∀ i j : Fin 4, i ≠ j →
      |((colProjDiag A)⁻¹.toEuclideanLin
          ((pinvProj A).toEuclideanLin (EuclideanSpace.single j 1))) i| <
        |((colProjDiag A)⁻¹.toEuclideanLin
          ((pinvProj A).toEuclideanLin (EuclideanSpace.single j 1))) j|) ∧
    (∀ y : EuclideanSpace ℝ (Fin 4),
      IsBoxBasisPursuitSol (colProjWeight A) A (A.toEuclideanLin (constSource 1 J)) 1 y ↔
        y = constSource 1 J) ∧
    (diagWeightedL1 (colProjWeight A) (constSource 1 J) < constStrengthValue A 1 J (2 / 3) ∧
      constStrengthValue A 1 J 1 = diagWeightedL1 (colProjWeight A) (constSource 1 J)) ∧
    (∀ α > 0,
      (∃ ySub, IsProjRegMin A (constSource 1 J) α ((2 / 3 : ℝ) : EReal) ySub ∧
        (1 + (1 - γ) * (1 - 2 / 3) / (1 * γ)) *
            diagWeightedL1 (colProjWeight A) (constSource 1 J) -
          constStrengthSubConst A c * (1 / γ) * Real.sqrt (2 / 3) * Real.sqrt α ≤
          diagWeightedL1 (colProjWeight A) ySub) ∧
      (∃ ySup, IsProjRegMin A (constSource 1 J) α ⊤ ySup ∧
        |diagWeightedL1 (colProjWeight A) ySup -
            diagWeightedL1 (colProjWeight A) (constSource 1 J)| ≤
          regRecoveryConst A (constSource 1 J) c * (Real.sqrt α / (1 - γ)))) := by
  intro A J c γ
  obtain ⟨_, hA, hpair, ⟨hγ0, hγ1, hc, hmargin⟩, hsub_feas, _⟩ := intendedDomain_joint_nonvacuity
  have hJ : J.Nonempty := Finset.singleton_nonempty 0
  obtain ⟨_, hgt, heq⟩ := constStrength_identification_on_boxFeasibleBoundSet hA zero_lt_one hJ hc
  refine ⟨fun i j hij ↦ (abs_inv_colProjDiag_pinvProj_single_lt_iff hA i j).mpr (hpair hij),
    fun y ↦ isBoxBasisPursuitSol_constSource_iff_eq hA zero_lt_one hc,
    ⟨hgt (2 / 3) hsub_feas, (heq 1 le_rfl).2⟩, fun α hα ↦ ?_⟩
  obtain ⟨hreg_sub, hreg_sup⟩ :=
    constStrength_reg_bounds_of_nonneg_margin hA zero_lt_one hJ hmargin hγ0.le hγ1 hα
  obtain ⟨ySub, hySub⟩ := exists_isProjRegMin hA (constSource 1 J) hα
    (EReal.coe_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2 / 3))
  obtain ⟨ySup, hySup⟩ := exists_isProjRegMin hA (constSource 1 J) hα le_top
  exact ⟨⟨ySub, hySub, hreg_sub (2 / 3) ySub hsub_feas hySub⟩,
    ⟨ySup, hySup, hreg_sup ⊤ ySup le_top hySup⟩⟩

end IntendedDomainWitness

end Papers.arxiv_2206_06069
