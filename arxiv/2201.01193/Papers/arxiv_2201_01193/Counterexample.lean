module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Linders, "On an eigenvalue property
   of Summation-By-Parts operators", arXiv:2201.01193v1, https://arxiv.org/abs/2201.01193v1.
   Original paper copyright (c) 2022 Viktor Linders, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01193.Defs

/-!
# Counterexample to Sufficiency of Nullspace Consistency for the Eigenvalue Property

Complete formalization of the explicit six-node counterexample and Theorem 1 from Section 2 of
V. Linders, *On an eigenvalue property of Summation-By-Parts operators* (`arXiv:2201.01193`),
establishing that nullspace consistency ($\ker(D_+) = \mathrm{span}\{\mathbf{1}\}$, equivalently
invertibility of the inflow-penalized operator $\tilde{D}_+ = D_+ + H^{-1} \mathbf{p}_0
\mathbf{p}_0^\top$) is strictly weaker than the SBP eigenvalue property ($\mathrm{Re}(\lambda) > 0$
for every eigenvalue $\lambda$ of $\tilde{D}_+$).

1. **Explicit six-point classical SBP operator (`n = 5`, `q = 1`, `[-5/2, 5/2]`)**:
   the $6 \times 6$ differentiation matrix `counterexampleDPlus` via `Matrix.of`, uniform six-node
   grid `counterexampleGrid`, trapezoidal norm weights `counterexampleWeights`, diagonal norm matrix
   `counterexampleH`, bundled operator `counterexampleSBP`, and unbundled pair witness
   `isSBPOperatorPair_counterexampleDPlus`.
2. **Nullspace consistency and invertibility of $\tilde{D}_+$**:
   direct linear-system proof of `isNullspaceConsistent_counterexampleSBP`
   ($\ker(D_+) = \mathrm{span}\{\mathbf{1}\}$) and consequent invertibility
   `isUnit_tildeDPlus_counterexampleSBP` via Lemma 1
   (`SBPOperator.isUnit_tildeDPlus_iff_isNullspaceConsistent`), together with the explicit formula
   for `counterexampleH⁻¹` and `counterexampleSBP.tildeDPlus`.
3. **Purely imaginary eigenpairs $(\pm i / \sqrt{5}, \mathbf{w}_\pm)$ and refutation of the
   eigenvalue property**:
   `counterexampleEigenvalPos`, `counterexampleEigenvalNeg`, `counterexampleEigenvecPos`,
   `counterexampleEigenvecNeg`, complex eigenpair verifications
   `isComplexEigenpair_counterexample_pos` and `isComplexEigenpair_counterexample_neg`, vanishing
   real parts `re_counterexampleEigenvalPos` and `re_counterexampleEigenvalNeg`, and
   `not_hasEigenvalueProperty_counterexampleSBP`.
4. **Main existence and concrete separation theorems**:
   `counterexampleSBP_nullspaceConsistent_and_not_hasEigenvalueProperty` and Theorem 1
   (`exists_nullspaceConsistent_not_hasEigenvalueProperty`).

## Main declarations

- `Papers.arxiv_2201_01193` (explicit $6 \times 6$ counterexample data):
  `counterexampleDPlus`, `counterexampleDPlus_def`, `counterexampleGrid`, `counterexampleGrid_def`,
  `counterexampleWeights`, `counterexampleWeights_def`, `counterexampleH`, `counterexampleH_def`,
  `counterexampleSBP`, `isSBPOperatorPair_counterexampleDPlus`, `inv_counterexampleH`,
  `tildeDPlus_counterexampleSBP`.
- `Papers.arxiv_2201_01193` (nullspace consistency, imaginary eigenpairs, Theorem 1):
  `isNullspaceConsistent_counterexampleSBP`, `isUnit_tildeDPlus_counterexampleSBP`,
  `counterexampleEigenvalPos`, `counterexampleEigenvalPos_def`,
  `counterexampleEigenvalNeg`, `counterexampleEigenvalNeg_def`,
  `counterexampleEigenvecPos`, `counterexampleEigenvecPos_def`,
  `counterexampleEigenvecNeg`, `counterexampleEigenvecNeg_def`,
  `re_counterexampleEigenvalPos`, `re_counterexampleEigenvalNeg`,
  `isComplexEigenpair_counterexample_pos`, `isComplexEigenpair_counterexample_neg`,
  `not_hasEigenvalueProperty_counterexampleSBP`,
  `counterexampleSBP_nullspaceConsistent_and_not_hasEigenvalueProperty`,
  `exists_nullspaceConsistent_not_hasEigenvalueProperty`.

## Source correspondence

- `SBPeig.tex` (`\label{sec:SBP}`, Section 2, Theorem 1,
  lines 170–200):
  - Explicit $6 \times 6$ SBP operator $D_+$, grid $\mathbf{x}$, and diagonal norm $H$
    (lines 177–190): `counterexampleDPlus`, `counterexampleGrid`, `counterexampleWeights`,
    `counterexampleH`, `counterexampleSBP`, `isSBPOperatorPair_counterexampleDPlus`,
    `inv_counterexampleH`, `tildeDPlus_counterexampleSBP`.
  - Invertibility of $\tilde{D}_+$ and nullspace consistency of $D_+$ (lines 189–190, invoking
    `\label{lemma:nullspace_consistency}`): `isNullspaceConsistent_counterexampleSBP`,
    `isUnit_tildeDPlus_counterexampleSBP`.
  - `\label{eq:example_eigenvalues}` (purely imaginary eigenpairs
    $\lambda_\pm = \pm i / \sqrt{5}$ and $\mathbf{w}_\pm$, lines 191–198):
    `counterexampleEigenvalPos`, `counterexampleEigenvalNeg`, `counterexampleEigenvecPos`,
    `counterexampleEigenvecNeg`, `re_counterexampleEigenvalPos`, `re_counterexampleEigenvalNeg`,
    `isComplexEigenpair_counterexample_pos`, `isComplexEigenpair_counterexample_neg`,
    `not_hasEigenvalueProperty_counterexampleSBP`.
  - Theorem 1 (lines 170–172):
    `counterexampleSBP_nullspaceConsistent_and_not_hasEigenvalueProperty`,
    `exists_nullspaceConsistent_not_hasEigenvalueProperty`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2201_01193

/-! ### 1. Explicit Six-Node Classical SBP Counterexample (`n = 5`, `q = 1`) -/

section CounterexampleOperator

/-- Explicit $6 \times 6$ classical first-order Summation-By-Parts differentiation matrix $D_+$
on the six-node uniform grid $\mathbf{x} = (-5, -3, -1, 1, 3, 5)^\top / 2$ whose inflow-penalized
operator $\tilde{D}_+$ is invertible yet admits purely imaginary eigenvalues $\pm i / \sqrt{5}$. -/
noncomputable def counterexampleDPlus : Matrix (Fin 6) (Fin 6) ℝ :=
  (1 / 5 : ℝ) • Matrix.of
    ![![-5,  4,  2,  0, -2,  1],
      ![-2,  0,  1,  0,  2, -1],
      ![-1, -1,  0,  2,  0,  0],
      ![ 0,  0, -2,  0,  1,  1],
      ![ 1, -2,  0, -1,  0,  2],
      ![-1,  2,  0, -2, -4,  5]]

theorem counterexampleDPlus_def :
    counterexampleDPlus =
      (1 / 5 : ℝ) • Matrix.of
        ![![-5,  4,  2,  0, -2,  1],
          ![-2,  0,  1,  0,  2, -1],
          ![-1, -1,  0,  2,  0,  0],
          ![ 0,  0, -2,  0,  1,  1],
          ![ 1, -2,  0, -1,  0,  2],
          ![-1,  2,  0, -2, -4,  5]] := rfl

/-- Six-node uniform coordinate vector $\mathbf{x} = (-5/2, -3/2, -1/2, 1/2, 3/2, 5/2)^\top$ on
$[-5/2, 5/2]$. -/
noncomputable def counterexampleGrid : Fin 6 → ℝ :=
  ![(-5 / 2 : ℝ), -3 / 2, -1 / 2, 1 / 2, 3 / 2, 5 / 2]

theorem counterexampleGrid_def :
    counterexampleGrid = ![(-5 / 2 : ℝ), -3 / 2, -1 / 2, 1 / 2, 3 / 2, 5 / 2] := rfl

/-- Six-node trapezoidal quadrature weight vector $(1/2, 1, 1, 1, 1, 1/2)^\top$. -/
noncomputable def counterexampleWeights : Fin 6 → ℝ :=
  ![(1 / 2 : ℝ), 1, 1, 1, 1, 1 / 2]

theorem counterexampleWeights_def :
    counterexampleWeights = ![(1 / 2 : ℝ), 1, 1, 1, 1, 1 / 2] := rfl

/-- Diagonal symmetric positive definite norm matrix $H = \mathrm{diag}(1/2, 1, 1, 1, 1, 1/2)$ for
`counterexampleDPlus`. -/
noncomputable def counterexampleH : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal counterexampleWeights

theorem counterexampleH_def :
    counterexampleH = Matrix.diagonal counterexampleWeights := rfl

private theorem sum_fin_six {M : Type*} [AddCommMonoid M] (f : Fin 6 → M) :
    (∑ i : Fin 6, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]
  rfl

private theorem single_one_dotProduct {m : ℕ} (k : Fin m) (v : Fin m → ℝ) :
    (Pi.single k (1 : ℝ) : Fin m → ℝ) ⬝ᵥ v = v k := by
  rw [dotProduct, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    rw [Pi.single_eq_of_ne hjk, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ k) hmem

private theorem mulVec_counterexampleDPlus_one :
    counterexampleDPlus *ᵥ (1 : Fin 6 → ℝ) = 0 := by
  ext i
  rw [counterexampleDPlus_def, Matrix.smul_mulVec, Pi.smul_apply, Pi.zero_apply, Matrix.mulVec,
    dotProduct, sum_fin_six]
  fin_cases i <;> norm_num

private theorem mulVec_counterexampleDPlus_grid :
    counterexampleDPlus *ᵥ counterexampleGrid = 1 := by
  ext i
  rw [counterexampleDPlus_def, counterexampleGrid_def, Matrix.smul_mulVec, Pi.smul_apply,
    Pi.one_apply, Matrix.mulVec, dotProduct, sum_fin_six]
  fin_cases i <;> norm_num

private theorem mulVec_counterexampleDPlus_pow (k : ℕ) (hk : k + 1 ≤ 1) :
    counterexampleDPlus *ᵥ (counterexampleGrid ^ (k + 1)) =
      ((k + 1 : ℕ) : ℝ) • (counterexampleGrid ^ k) := by
  have hk0 : k = 0 := by omega
  subst hk0
  simpa using mulVec_counterexampleDPlus_grid

private theorem counterexampleWeights_pos (i : Fin 6) : 0 < counterexampleWeights i := by
  rw [counterexampleWeights_def]
  fin_cases i <;> norm_num

private theorem posDef_counterexampleH : counterexampleH.PosDef := by
  rw [counterexampleH_def]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.diagonal_transpose counterexampleWeights))
    fun u hu ↦ ?_
  have hstar : star u = u := rfl
  rw [hstar, dotProduct]
  simp_rw [Matrix.mulVec_diagonal]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 6, u i₀ ≠ 0 := Function.ne_iff.mp hu
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · rw [show u i * (counterexampleWeights i * u i) = counterexampleWeights i * (u i * u i) by ring]
    exact mul_nonneg (counterexampleWeights_pos i).le (mul_self_nonneg (u i))
  · rw [show u i₀ * (counterexampleWeights i₀ * u i₀) =
        counterexampleWeights i₀ * (u i₀ * u i₀) by ring]
    exact mul_pos (counterexampleWeights_pos i₀) (mul_self_pos.mpr hi₀)

private theorem sbp_counterexampleDPlus :
    counterexampleH * counterexampleDPlus + counterexampleDPlusᵀ * counterexampleH =
      -Matrix.vecMulVec (Pi.single 0 1) (Pi.single 0 1) +
        Matrix.vecMulVec (Pi.single 5 1) (Pi.single 5 1) := by
  rw [counterexampleH_def]
  ext i j
  simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply,
    Matrix.neg_apply, Matrix.vecMulVec_apply, counterexampleWeights_def, counterexampleDPlus_def,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Pi.single_apply]
  fin_cases i <;> fin_cases j <;> norm_num

private theorem counterexampleGrid_apply_eq (i : Fin 6) :
    counterexampleGrid i = (i : ℝ) - 5 / 2 := by
  rw [counterexampleGrid_def]
  fin_cases i <;> norm_num

private theorem strictMono_counterexampleGrid : StrictMono counterexampleGrid := by
  intro i j hij
  rw [counterexampleGrid_apply_eq, counterexampleGrid_apply_eq]
  have hlt : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  linarith

/-- Bundled classical first-order six-node SBP operator on $[-5/2, 5/2]$ with
$D_+ = D_- = \text{`counterexampleDPlus`}$, $H = \mathrm{diag}(1/2, 1, 1, 1, 1, 1/2)$, $S = 0$,
$\mathbf{p}_0 = \mathbf{e}_0$, $\mathbf{p}_5 = \mathbf{e}_5$, and
$\mathbf{x} = (-5/2, -3/2, -1/2, 1/2, 3/2, 5/2)^\top$. -/
noncomputable def counterexampleSBP : SBPOperator 5 1 (-5 / 2) (5 / 2) where
  DPlus := counterexampleDPlus
  DMinus := counterexampleDPlus
  H := counterexampleH
  S := 0
  p₀ := Pi.single 0 1
  pₙ := Pi.single 5 1
  x := counterexampleGrid
  lt_endpoints := by norm_num
  one_le_order := le_rfl
  mulVec_DPlus_one := by exact mulVec_counterexampleDPlus_one
  mulVec_DPlus_pow := by exact mulVec_counterexampleDPlus_pow
  mulVec_DMinus_one := by exact mulVec_counterexampleDPlus_one
  mulVec_DMinus_pow := by exact mulVec_counterexampleDPlus_pow
  dotProduct_p₀_pow := fun j _ ↦ by
    rw [single_one_dotProduct, Pi.pow_apply, counterexampleGrid_def]
    norm_num
  dotProduct_pₙ_pow := fun j _ ↦ by
    rw [single_one_dotProduct, Pi.pow_apply, counterexampleGrid_def]
    norm_num
  posDef_H := by exact posDef_counterexampleH
  posSemidef_S := Matrix.PosSemidef.zero
  sbp_DPlus := by rw [sbp_counterexampleDPlus, add_zero]
  sbp_DMinus := by exact sbp_counterexampleDPlus
  injective_x := by exact strictMono_counterexampleGrid.injective

@[simp]
theorem counterexampleSBP_DPlus : counterexampleSBP.DPlus = counterexampleDPlus := rfl

@[simp]
theorem counterexampleSBP_DMinus : counterexampleSBP.DMinus = counterexampleDPlus := rfl

@[simp]
theorem counterexampleSBP_H : counterexampleSBP.H = counterexampleH := rfl

@[simp]
theorem counterexampleSBP_S : counterexampleSBP.S = 0 := rfl

@[simp]
theorem counterexampleSBP_p₀ : counterexampleSBP.p₀ = Pi.single 0 1 := rfl

@[simp]
theorem counterexampleSBP_pₙ : counterexampleSBP.pₙ = Pi.single 5 1 := rfl

@[simp]
theorem counterexampleSBP_x : counterexampleSBP.x = counterexampleGrid := rfl

/-- Unbundled SBP-pair witness: `(counterexampleDPlus, counterexampleDPlus)` forms a first-order
Summation-By-Parts operator pair on `[-5 / 2, 5 / 2]`. -/
theorem isSBPOperatorPair_counterexampleDPlus :
    IsSBPOperatorPair 1 (-5 / 2) (5 / 2) counterexampleDPlus counterexampleDPlus :=
  counterexampleSBP.isSBPOperatorPair

/-- Explicit inverse $H^{-1} = \mathrm{diag}(2, 1, 1, 1, 1, 2)$ of the diagonal norm matrix
`counterexampleH`. -/
theorem inv_counterexampleH :
    counterexampleH⁻¹ = Matrix.diagonal ![(2 : ℝ), 1, 1, 1, 1, 2] := by
  refine Matrix.inv_eq_left_inv ?_
  rw [counterexampleH_def, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply, counterexampleWeights_def]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Explicit $6 \times 6$ representation of the inflow-penalized operator
$\tilde{D}_+ = D_+ + H^{-1} \mathbf{p}_0 \mathbf{p}_0^\top$ of `counterexampleSBP`. -/
theorem tildeDPlus_counterexampleSBP :
    counterexampleSBP.tildeDPlus =
      (1 / 5 : ℝ) • Matrix.of
        ![![ 5,  4,  2,  0, -2,  1],
          ![-2,  0,  1,  0,  2, -1],
          ![-1, -1,  0,  2,  0,  0],
          ![ 0,  0, -2,  0,  1,  1],
          ![ 1, -2,  0, -1,  0,  2],
          ![-1,  2,  0, -2, -4,  5]] := by
  rw [SBPOperator.tildeDPlus_def, counterexampleSBP_DPlus, counterexampleSBP_H,
    counterexampleSBP_p₀, inv_counterexampleH, counterexampleDPlus_def]
  ext i j
  simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.vecMulVec_apply, Pi.single_apply]
  fin_cases i <;> fin_cases j <;> norm_num

end CounterexampleOperator

/-! ### 2. Nullspace Consistency and Invertibility of $\tilde{D}_+$ -/

section NullspaceConsistency

private theorem eq_smul_one_of_mulVec_counterexampleDPlus_eq_zero (v : Fin 6 → ℝ)
    (hv : counterexampleDPlus *ᵥ v = 0) :
    ∃ c : ℝ, v = c • (1 : Fin 6 → ℝ) := by
  rw [counterexampleDPlus_def, Matrix.smul_mulVec] at hv
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  have h2 := congrFun hv 2
  have h3 := congrFun hv 3
  have h4 := congrFun hv 4
  simp only [Pi.smul_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, sum_fin_six,
    smul_eq_mul] at h0 h1 h2 h3 h4
  norm_num at h0 h1 h2 h3 h4
  have hv1 : v 1 = v 0 := by linarith
  have hv2 : v 2 = v 0 := by linarith
  have hv3 : v 3 = v 0 := by linarith
  have hv4 : v 4 = v 0 := by linarith
  have hv5 : v 5 = v 0 := by linarith
  refine ⟨v 0, ?_⟩
  ext i
  fin_cases i <;> simp [hv1, hv2, hv3, hv4, hv5]

/-- The six-node counterexample SBP operator is nullspace consistent:
$\ker(D_+) = \mathrm{span}\{\mathbf{1}\}$. -/
theorem isNullspaceConsistent_counterexampleSBP : counterexampleSBP.IsNullspaceConsistent := by
  rw [SBPOperator.isNullspaceConsistent_iff_eq_smul_one_of_mulVec_eq_zero, counterexampleSBP_DPlus]
  exact eq_smul_one_of_mulVec_counterexampleDPlus_eq_zero

/-- The penalty-modified operator $\tilde{D}_+ = D_+ + H^{-1} \mathbf{p}_0 \mathbf{p}_0^\top$ of
`counterexampleSBP` is invertible. -/
theorem isUnit_tildeDPlus_counterexampleSBP : IsUnit counterexampleSBP.tildeDPlus :=
  counterexampleSBP.isUnit_tildeDPlus_iff_isNullspaceConsistent.mpr
    isNullspaceConsistent_counterexampleSBP

end NullspaceConsistency

/-! ### 3. Purely Imaginary Eigenpairs $(\pm i / \sqrt{5}, \mathbf{w}_\pm)$ -/

section ImaginaryEigenpairs

/-- Positive purely imaginary eigenvalue $\lambda_+ = i / \sqrt{5}$ of
`counterexampleSBP.tildeDPlus`. -/
noncomputable def counterexampleEigenvalPos : ℂ :=
  Complex.I / (Real.sqrt 5 : ℂ)

theorem counterexampleEigenvalPos_def :
    counterexampleEigenvalPos = Complex.I / (Real.sqrt 5 : ℂ) := rfl

/-- Negative purely imaginary eigenvalue $\lambda_- = -i / \sqrt{5}$ of
`counterexampleSBP.tildeDPlus`. -/
noncomputable def counterexampleEigenvalNeg : ℂ :=
  -Complex.I / (Real.sqrt 5 : ℂ)

theorem counterexampleEigenvalNeg_def :
    counterexampleEigenvalNeg = -Complex.I / (Real.sqrt 5 : ℂ) := rfl

/-- Complex eigenvector
$\mathbf{w}_+ = (0, 1, -3, 3, -1, 0)^\top + i \sqrt{5} (0, 1, -1, -1, 1, 0)^\top$ of
`counterexampleSBP.tildeDPlus` associated with $\lambda_+ = i / \sqrt{5}$. -/
noncomputable def counterexampleEigenvecPos : Fin 6 → ℂ :=
  ![0, 1, -3, 3, -1, 0] + (Complex.I * (Real.sqrt 5 : ℂ)) • ![0, 1, -1, -1, 1, 0]

theorem counterexampleEigenvecPos_def :
    counterexampleEigenvecPos =
      ![0, 1, -3, 3, -1, 0] + (Complex.I * (Real.sqrt 5 : ℂ)) • ![0, 1, -1, -1, 1, 0] := rfl

/-- Complex eigenvector
$\mathbf{w}_- = (0, 1, -3, 3, -1, 0)^\top - i \sqrt{5} (0, 1, -1, -1, 1, 0)^\top$ of
`counterexampleSBP.tildeDPlus` associated with $\lambda_- = -i / \sqrt{5}$. -/
noncomputable def counterexampleEigenvecNeg : Fin 6 → ℂ :=
  ![0, 1, -3, 3, -1, 0] - (Complex.I * (Real.sqrt 5 : ℂ)) • ![0, 1, -1, -1, 1, 0]

theorem counterexampleEigenvecNeg_def :
    counterexampleEigenvecNeg =
      ![0, 1, -3, 3, -1, 0] - (Complex.I * (Real.sqrt 5 : ℂ)) • ![0, 1, -1, -1, 1, 0] := rfl

/-- The eigenvalue $\lambda_+ = i / \sqrt{5}$ has zero real part. -/
@[simp]
theorem re_counterexampleEigenvalPos : counterexampleEigenvalPos.re = 0 := by
  rw [counterexampleEigenvalPos_def, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re,
    Complex.I_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self]

/-- The eigenvalue $\lambda_- = -i / \sqrt{5}$ has zero real part. -/
@[simp]
theorem re_counterexampleEigenvalNeg : counterexampleEigenvalNeg.re = 0 := by
  rw [counterexampleEigenvalNeg_def, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re,
    Complex.neg_re, Complex.I_re, Complex.ofReal_im, neg_zero, zero_mul, mul_zero, sub_self]

private def realPartVec : Fin 6 → ℝ :=
  ![0, 1, -3, 3, -1, 0]

private def imagPartVec : Fin 6 → ℝ :=
  ![0, 1, -1, -1, 1, 0]

private theorem mulVec_tildeDPlus_realPartVec :
    counterexampleSBP.tildeDPlus *ᵥ realPartVec = -imagPartVec := by
  rw [SBPOperator.mulVec_tildeDPlus, counterexampleSBP_DPlus, counterexampleSBP_p₀,
    single_one_dotProduct]
  have h0 : realPartVec 0 = 0 := rfl
  rw [h0, zero_smul, add_zero]
  ext i
  rw [counterexampleDPlus_def, Matrix.smul_mulVec, Pi.smul_apply, Pi.neg_apply, Matrix.mulVec,
    dotProduct, sum_fin_six]
  fin_cases i <;> norm_num [realPartVec, imagPartVec]

private theorem mulVec_tildeDPlus_imagPartVec :
    counterexampleSBP.tildeDPlus *ᵥ imagPartVec = (1 / 5 : ℝ) • realPartVec := by
  rw [SBPOperator.mulVec_tildeDPlus, counterexampleSBP_DPlus, counterexampleSBP_p₀,
    single_one_dotProduct]
  have h0 : imagPartVec 0 = 0 := rfl
  rw [h0, zero_smul, add_zero]
  ext i
  rw [counterexampleDPlus_def, Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply, Matrix.mulVec,
    dotProduct, sum_fin_six]
  fin_cases i <;> norm_num [realPartVec, imagPartVec]

private theorem map_algebraMap_mulVec {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) :
    M.map (algebraMap ℝ ℂ) *ᵥ (fun i ↦ (u i : ℂ)) = fun i ↦ ((M *ᵥ u) i : ℂ) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]

private theorem ofReal_realPartVec :
    (fun i : Fin 6 ↦ (realPartVec i : ℂ)) = ![0, 1, -3, 3, -1, 0] := by
  ext i
  fin_cases i <;> simp [realPartVec]

private theorem ofReal_imagPartVec :
    (fun i : Fin 6 ↦ (imagPartVec i : ℂ)) = ![0, 1, -1, -1, 1, 0] := by
  ext i
  fin_cases i <;> simp [imagPartVec]

private theorem counterexampleEigenvecPos_ne_zero : counterexampleEigenvecPos ≠ 0 := by
  intro h0
  have h1 := congrArg Complex.re (congrFun h0 1)
  simp [counterexampleEigenvecPos_def] at h1

/-- $(\lambda_+, \mathbf{w}_+) = (i / \sqrt{5}, \mathbf{w}_+)$ is a complex eigenpair of
`counterexampleSBP.tildeDPlus`. -/
theorem isComplexEigenpair_counterexample_pos :
    IsComplexEigenpair counterexampleSBP.tildeDPlus
      counterexampleEigenvalPos counterexampleEigenvecPos := by
  rw [isComplexEigenpair_iff]
  refine ⟨counterexampleEigenvecPos_ne_zero, ?_⟩
  rw [counterexampleEigenvecPos_def, ← ofReal_realPartVec, ← ofReal_imagPartVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, map_algebraMap_mulVec, map_algebraMap_mulVec,
    mulVec_tildeDPlus_realPartVec, mulVec_tildeDPlus_imagPartVec]
  set s : ℂ := (Real.sqrt 5 : ℂ)
  have hs_real_ne : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr hs_real_ne
  have hs_sq : s ^ 2 = 5 := by
    dsimp only [s]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  have hs_inv : s * (1 / 5 : ℂ) = 1 / s := by
    field_simp [hs_ne]
    linear_combination hs_sq
  have hI_cancel : (Complex.I / s) * (Complex.I * s) = -1 := by
    field_simp [hs_ne]
    exact Complex.I_sq
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Complex.ofReal_neg,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    counterexampleEigenvalPos_def]
  calc
    -(imagPartVec i : ℂ) + Complex.I * s * (1 / 5 * (realPartVec i : ℂ))
      = -(imagPartVec i : ℂ) + Complex.I * (s * (1 / 5 : ℂ)) * (realPartVec i : ℂ) := by ring
    _ = -1 * (imagPartVec i : ℂ) + Complex.I * (1 / s) * (realPartVec i : ℂ) := by
      rw [hs_inv]
      ring
    _ = ((Complex.I / s) * (Complex.I * s)) * (imagPartVec i : ℂ) +
          (Complex.I / s) * (realPartVec i : ℂ) := by
      rw [hI_cancel]
      ring
    _ = Complex.I / s *
          ((realPartVec i : ℂ) + Complex.I * s * (imagPartVec i : ℂ)) := by ring

private theorem star_counterexampleEigenvalPos :
    star counterexampleEigenvalPos = counterexampleEigenvalNeg := by
  rw [counterexampleEigenvalPos_def, counterexampleEigenvalNeg_def, star_div₀]
  change (starRingEnd ℂ) Complex.I / (starRingEnd ℂ) (Real.sqrt 5 : ℂ) =
    -Complex.I / (Real.sqrt 5 : ℂ)
  rw [Complex.conj_I, Complex.conj_ofReal]

private theorem star_counterexampleEigenvecPos :
    star counterexampleEigenvecPos = counterexampleEigenvecNeg := by
  have hstar_I : star (Complex.I : ℂ) = -Complex.I := Complex.conj_I
  have hstar_ofReal : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal
  rw [counterexampleEigenvecPos_def, counterexampleEigenvecNeg_def, ← ofReal_realPartVec,
    ← ofReal_imagPartVec]
  ext i
  simp only [Pi.star_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, star_add,
    star_mul']
  rw [hstar_ofReal, hstar_ofReal, hstar_ofReal, hstar_I]
  ring

/-- $(\lambda_-, \mathbf{w}_-) = (-i / \sqrt{5}, \mathbf{w}_-)$ is a complex eigenpair of
`counterexampleSBP.tildeDPlus`, obtained by complex conjugation of
`isComplexEigenpair_counterexample_pos`. -/
theorem isComplexEigenpair_counterexample_neg :
    IsComplexEigenpair counterexampleSBP.tildeDPlus
      counterexampleEigenvalNeg counterexampleEigenvecNeg := by
  have h := isComplexEigenpair_counterexample_pos.conj
  rwa [star_counterexampleEigenvalPos, star_counterexampleEigenvecPos] at h

/-- The six-node counterexample SBP operator does not satisfy the SBP eigenvalue property, as
`counterexampleSBP.tildeDPlus` possesses the purely imaginary eigenvalue $\lambda_+ = i / \sqrt{5}$
with $\mathrm{Re}(\lambda_+) = 0 \ngtr 0$. -/
theorem not_hasEigenvalueProperty_counterexampleSBP :
    ¬ counterexampleSBP.HasEigenvalueProperty := by
  rw [SBPOperator.hasEigenvalueProperty_iff]
  intro h
  have hpos := h counterexampleEigenvalPos counterexampleEigenvecPos
    isComplexEigenpair_counterexample_pos
  rw [re_counterexampleEigenvalPos] at hpos
  exact lt_irrefl 0 hpos

end ImaginaryEigenpairs

/-! ### 4. Separation of Nullspace Consistency and the Eigenvalue Property -/

section MainTheorem

/-- Fixed-parameter (`n = 5`, `q = 1`, `[a, b] = [-5/2, 5/2]`) witness that `counterexampleSBP`
is nullspace consistent yet lacks the SBP eigenvalue property. -/
theorem counterexampleSBP_nullspaceConsistent_and_not_hasEigenvalueProperty :
    counterexampleSBP.IsNullspaceConsistent ∧ ¬ counterexampleSBP.HasEigenvalueProperty :=
  ⟨isNullspaceConsistent_counterexampleSBP, not_hasEigenvalueProperty_counterexampleSBP⟩

/-- There exist nullspace consistent Summation-By-Parts operators that do not satisfy the
eigenvalue property. -/
theorem exists_nullspaceConsistent_not_hasEigenvalueProperty :
    ∃ (n q : ℕ) (a b : ℝ) (op : SBPOperator n q a b),
      op.IsNullspaceConsistent ∧ ¬ op.HasEigenvalueProperty :=
  ⟨5, 1, -5 / 2, 5 / 2, counterexampleSBP,
    isNullspaceConsistent_counterexampleSBP, not_hasEigenvalueProperty_counterexampleSBP⟩

end MainTheorem

end Papers.arxiv_2201_01193
