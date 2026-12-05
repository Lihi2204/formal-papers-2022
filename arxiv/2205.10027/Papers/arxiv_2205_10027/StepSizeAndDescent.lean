module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gal Shalom, Eran Treister, Irad Yavneh,
   "pISTA: Preconditioned Iterative Soft Thresholding Algorithm for Graphical Lasso",
   arXiv:2205.10027, https://arxiv.org/abs/2205.10027, DOI: https://doi.org/10.1137/22m1496128.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricEquivalence
public import Papers.arxiv_2205_10027.FixedPoint

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Positive-Definite Step Sizes, Gradient Lipschitzness, and Sufficient Descent

Formalizes positive-definiteness step-size guarantees for the linesearch condition
(`\ref{t_cond_pd}`, `ex_article.tex` lines 322–328) and the first part of Section 5.3
(`\ref{sec:analysis_min}`, up to `\ref{lemma4.1}`, `ex_article.tex` lines 539–645) of Shalom,
Treister, and Yavneh (`arXiv:2205.10027` v2):

1. **Frobenius–operator norm submultiplicativity** (used in `\ref{lemma:lipsithc_function_f}`,
   `ex_article.tex` line 550): `frobenius_mul_le_l2_opNorm_mul_frobenius` and
   `frobenius_mul_le_frobenius_mul_l2_opNorm`.
2. **Positive definiteness for small step sizes** (supporting `\ref{t_cond_pd}` and the uniform
   step-size lower bound in `\ref{lemma4.1}`): `subgradCube`, `pistaStepBoundSq` ($\eta$),
   `frobenius_sq_pistaExactDir_le`, `exists_posDef_step_bound`,
   `exists_posDef_step_bounded_below`, and uniform box-stability
   `exists_uniform_loewnerBox_step_bound`.
3. **Lipschitz gradient and quadratic descent upper bound** (`\ref{lemma:lipsithc_function_f}` and
   Eq. `\ref{eq:Taylor_bound}`, `ex_article.tex` lines 539–555):
   `lipschitz_glassoGrad_on_loewnerBox` and `glassoSmooth_le_quadratic_on_loewnerBox`.
4. **Sufficient objective decrease** (`\ref{lemma4.1}`, Eq. `\ref{eq4.1}`, `ex_article.tex` lines
   558–645): `precondDirObj_descent_lower_bound`,
   `glassoObj_sub_pistaStep_ge_of_mem_loewnerBox`,
   `glassoObj_sub_pistaStep_ge_norm_sq_of_mem_loewnerBox`, and
   `glassoObj_sub_pistaStep_ge_of_enlarged_loewnerBox`. The proof uses global minimality of
   `D_t^*` for `precondDirObj S α A t` ($P(\Delta; t)$, `ex_article.tex` lines 602–645) directly.

## Main declarations

- `Papers.arxiv_2205_10027.frobenius_mul_le_l2_opNorm_mul_frobenius`.
- `Papers.arxiv_2205_10027.subgradCube`, `Papers.arxiv_2205_10027.pistaStepBoundSq`.
- `Papers.arxiv_2205_10027.exists_posDef_step_bound`,
  `Papers.arxiv_2205_10027.exists_posDef_step_bounded_below`,
  `Papers.arxiv_2205_10027.exists_uniform_loewnerBox_step_bound`.
- `Papers.arxiv_2205_10027.lipschitz_glassoGrad_on_loewnerBox`,
  `Papers.arxiv_2205_10027.glassoSmooth_le_quadratic_on_loewnerBox`.
- `Papers.arxiv_2205_10027.precondDirObj_descent_lower_bound`,
  `Papers.arxiv_2205_10027.glassoObj_sub_pistaStep_ge_of_mem_loewnerBox`,
  `Papers.arxiv_2205_10027.glassoObj_sub_pistaStep_ge_norm_sq_of_mem_loewnerBox`,
  `Papers.arxiv_2205_10027.glassoObj_sub_pistaStep_ge_of_enlarged_loewnerBox`.

## Source correspondence

- `ex_article.tex`:
  - Section 4.3.2, Eq. `\ref{t_cond_pd}` (lines 322–328): `pistaStepBoundSq`,
    `exists_posDef_step_bound`, `exists_posDef_step_bounded_below`,
    `exists_uniform_loewnerBox_step_bound`.
  - Section 5.3, `\ref{lemma:lipsithc_function_f}` and Eq. `\ref{eq:Taylor_bound}` (lines
    539–555): `frobenius_mul_le_l2_opNorm_mul_frobenius`, `lipschitz_glassoGrad_on_loewnerBox`,
    `glassoSmooth_le_quadratic_on_loewnerBox`.
  - Section 5.3, `\ref{lemma4.1}` and Eq. `\ref{eq4.1}` (lines 558–645):
    `precondDirObj_descent_lower_bound`, `glassoObj_sub_pistaStep_ge_of_mem_loewnerBox`,
    `glassoObj_sub_pistaStep_ge_norm_sq_of_mem_loewnerBox`.
- Standard Lean axioms only.
-/

public section

noncomputable section

open Filter Matrix Set Topology
open scoped InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2205_10027

/-! ### 1. Frobenius–Operator Norm Submultiplicativity -/

section NormBounds

open scoped Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma frobenius_norm_sq_eq_sum_col_norm_sq (B : Matrix n n ℝ) :
    ‖B‖ ^ 2 = ∑ j : n, ‖(WithLp.toLp 2 (fun i : n ↦ B i j) : EuclideanSpace ℝ n)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change B i j * B i j = ‖B i j‖ ^ 2
  rw [Real.norm_eq_abs, sq_abs, sq]

private lemma frobenius_norm_transpose (B : Matrix n n ℝ) : ‖Bᵀ‖ = ‖B‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ rfl

private lemma l2_opNorm_nonneg (A : Matrix n n ℝ) :
    0 ≤ @Norm.norm (Matrix n n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A := by
  have hop : @Norm.norm (Matrix n n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := by
    let _ := Matrix.instL2OpNormedAddCommGroup (m := n) (n := n) (𝕜 := ℝ)
    exact (Matrix.l2_opNorm_toEuclideanCLM A).symm
  rw [hop]
  exact norm_nonneg _

/-- Column-wise Frobenius–operator norm submultiplicativity: for any square real matrices `A` and
`B`, `‖A * B‖_F ≤ ‖A‖_2 * ‖B‖_F`. -/
theorem frobenius_mul_le_l2_opNorm_mul_frobenius (A B : Matrix n n ℝ) :
    ‖A * B‖ ≤ @Norm.norm (Matrix n n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A * ‖B‖ := by
  have hop : @Norm.norm (Matrix n n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := by
    let _ := Matrix.instL2OpNormedAddCommGroup (m := n) (n := n) (𝕜 := ℝ)
    exact (Matrix.l2_opNorm_toEuclideanCLM A).symm
  rw [hop]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, frobenius_norm_sq_eq_sum_col_norm_sq (A * B),
    frobenius_norm_sq_eq_sum_col_norm_sq B, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let b : EuclideanSpace ℝ n := WithLp.toLp 2 (fun i : n ↦ B i j)
  have hcol : (WithLp.toLp 2 (fun i : n ↦ (A * B) i j) : EuclideanSpace ℝ n) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) A b := by
    ext i
    rw [Matrix.toEuclideanCLM_apply_apply]
    change (A * B) i j = ∑ k : n, A i k * B k j
    rw [Matrix.mul_apply]
  rw [hcol]
  have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A b‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖b‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hle
  rwa [mul_pow] at hsq

/-- Right-multiplication Frobenius–operator norm submultiplicativity for symmetric `A`:
`‖B * A‖_F ≤ ‖B‖_F * ‖A‖_2`. -/
theorem frobenius_mul_le_frobenius_mul_l2_opNorm {A : Matrix n n ℝ} (hA : A.IsSymm)
    (B : Matrix n n ℝ) :
    ‖B * A‖ ≤ ‖B‖ * @Norm.norm (Matrix n n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A := by
  calc ‖B * A‖ = ‖(B * A)ᵀ‖ := (frobenius_norm_transpose _).symm
    _ = ‖A * Bᵀ‖ := by rw [transpose_mul, hA.eq]
    _ ≤ @Norm.norm (Matrix n n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A * ‖Bᵀ‖ :=
        frobenius_mul_le_l2_opNorm_mul_frobenius A Bᵀ
    _ = ‖B‖ * @Norm.norm (Matrix n n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A := by
        rw [frobenius_norm_transpose, mul_comm]

/-- For a real Hermitian matrix `B` on a nonempty finite index type,
`|λ_min(B)| ≤ ‖B‖_F`. -/
theorem abs_minEigenvalue_le_frobenius [Nonempty n] {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    |hB.minEigenvalue| ≤ ‖B‖ := by
  have h1 : |hB.minEigenvalue| ≤
      @Norm.norm (Matrix n n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm B := by
    let _ := Matrix.instL2OpNormedAddCommGroup (m := n) (n := n) (𝕜 := ℝ)
    rw [hB.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue]
    exact le_max_left _ _
  exact h1.trans (Matrix.l2_opNorm_le_frobenius B)

/-- For a real Hermitian matrix `B` on a nonempty finite index type,
`|λ_max(B)| ≤ ‖B‖_F`. -/
theorem abs_maxEigenvalue_le_frobenius [Nonempty n] {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    |hB.maxEigenvalue| ≤ ‖B‖ := by
  have h1 : |hB.maxEigenvalue| ≤
      @Norm.norm (Matrix n n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm B := by
    let _ := Matrix.instL2OpNormedAddCommGroup (m := n) (n := n) (𝕜 := ℝ)
    rw [hB.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue]
    exact le_max_right _ _
  exact h1.trans (Matrix.l2_opNorm_le_frobenius B)

end NormBounds

/-! ### 2. Entrywise Subgradient Cube -/

section SubgradCube

variable {n : Type*}

/-- Entrywise unit cube `[-1, 1]^{n × n}` of admissible $\ell_1$ subgradient matrices. -/
def subgradCube : Set (Matrix n n ℝ) :=
  {G : Matrix n n ℝ | ∀ i j : n, G i j ∈ Set.Icc (-1 : ℝ) 1}

/-- Unfolded definition of `subgradCube`. -/
theorem subgradCube_def :
    (subgradCube : Set (Matrix n n ℝ)) =
      {G : Matrix n n ℝ | ∀ i j : n, G i j ∈ Set.Icc (-1 : ℝ) 1} := by rfl

/-- Membership characterization for `subgradCube`. -/
@[simp, grind =]
theorem mem_subgradCube_iff {G : Matrix n n ℝ} :
    G ∈ subgradCube ↔ ∀ i j : n, G i j ∈ Set.Icc (-1 : ℝ) 1 := by rfl

/-- `0` lies in `subgradCube`, so `subgradCube` is nonempty. -/
theorem nonempty_subgradCube : (subgradCube : Set (Matrix n n ℝ)).Nonempty :=
  ⟨0, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩

/-- Every matrix in `l1SubdiffSet A D` lies in `subgradCube`. -/
theorem mem_subgradCube_of_mem_l1SubdiffSet {A D G : Matrix n n ℝ} (hG : G ∈ l1SubdiffSet A D) :
    G ∈ subgradCube := by
  intro i j
  obtain ⟨hne, h0⟩ := (mem_l1SubdiffSet_iff.mp hG) i j
  by_cases h : A i j + D i j = 0
  · exact h0 h
  · rw [hne h]
    rcases lt_or_gt_of_ne h with hlt | hgt
    · rw [Real.sign_of_neg hlt]; exact ⟨le_rfl, by norm_num⟩
    · rw [Real.sign_of_pos hgt]; exact ⟨by norm_num, le_rfl⟩

/-- `subgradCube` is compact in `Matrix n n ℝ`. -/
theorem isCompact_subgradCube : IsCompact (subgradCube : Set (Matrix n n ℝ)) := by
  have heq : (subgradCube : Set (Matrix n n ℝ)) =
      Set.pi Set.univ fun _ : n ↦ Set.pi Set.univ fun _ : n ↦ Set.Icc (-1 : ℝ) 1 := by
    ext G
    exact ⟨fun h i _ j _ ↦ h i j, fun h i j ↦ h i trivial j trivial⟩
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc

end SubgradCube

/-! ### 3. Positive Definiteness of Exact pISTA Steps (`t_cond_pd`) -/

section PositiveDefiniteSteps

open scoped Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Worst-case squared Frobenius norm of the masked preconditioned subgradient term over
`subgradCube`:
$$\eta = \sup_{\mathcal{G} \in [-1, 1]^{n \times n}}
  \|A (g \odot \mathcal{M}_A) A + \alpha A (\mathcal{G} \odot \mathcal{M}_A) A\|_F^2.$$ -/
def pistaStepBoundSq (S A : Matrix n n ℝ) (α : ℝ) : ℝ :=
  sSup ((fun G : Matrix n n ℝ ↦
    ‖A * (glassoGrad S A ⊙ freeMask S A α) * A +
      α • (A * (G ⊙ freeMask S A α) * A)‖ ^ 2) '' subgradCube)

/-- Unfolded definition of `pistaStepBoundSq`. -/
theorem pistaStepBoundSq_def (S A : Matrix n n ℝ) (α : ℝ) :
    pistaStepBoundSq S A α =
      sSup ((fun G : Matrix n n ℝ ↦
        ‖A * (glassoGrad S A ⊙ freeMask S A α) * A +
          α • (A * (G ⊙ freeMask S A α) * A)‖ ^ 2) '' subgradCube) := by rfl

private lemma continuous_pistaStepNormSq (S A : Matrix n n ℝ) (α : ℝ) :
    Continuous (fun G : Matrix n n ℝ ↦
      ‖A * (glassoGrad S A ⊙ freeMask S A α) * A +
        α • (A * (G ⊙ freeMask S A α) * A)‖ ^ 2) := by
  have hhad : Continuous (fun G : Matrix n n ℝ ↦ G ⊙ freeMask S A α) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      ((continuous_apply j).comp (continuous_apply i)).mul continuous_const
  have hmul : Continuous (fun G : Matrix n n ℝ ↦ A * (G ⊙ freeMask S A α) * A) :=
    (continuous_const.matrix_mul hhad).matrix_mul continuous_const
  have hsmul : Continuous (fun G : Matrix n n ℝ ↦ α • (A * (G ⊙ freeMask S A α) * A)) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      continuous_const.mul ((continuous_apply j).comp ((continuous_apply i).comp hmul))
  have hsum : Continuous (fun G : Matrix n n ℝ ↦
      A * (glassoGrad S A ⊙ freeMask S A α) * A +
        α • (A * (G ⊙ freeMask S A α) * A)) :=
    continuous_const.add hsmul
  have hnorm_sq : ∀ X : Matrix n n ℝ, ‖X‖ ^ 2 = ∑ i : n, ∑ j : n, X i j ^ 2 := fun X ↦ by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (X i j)).symm
  simp_rw [hnorm_sq]
  have hcont_sum : ∀ (s : Finset n) (f : n → Matrix n n ℝ → ℝ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun G ↦ ∑ i ∈ s, f i G) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro f _; simpa only [Finset.sum_empty] using continuous_const
    · intro a s' ha ih f hf
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s')).add
        (ih f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  exact hcont_sum Finset.univ _ fun i _ ↦ hcont_sum Finset.univ _ fun j _ ↦
    (((continuous_apply j).comp ((continuous_apply i).comp hsum))).pow 2

/-- For every `G ∈ subgradCube`, the squared Frobenius norm of the subproblem gradient term is
bounded above by `pistaStepBoundSq S A α`. -/
theorem frobenius_sq_le_pistaStepBoundSq (S A : Matrix n n ℝ) (α : ℝ) {G : Matrix n n ℝ}
    (hG : G ∈ subgradCube) :
    ‖A * (glassoGrad S A ⊙ freeMask S A α) * A +
      α • (A * (G ⊙ freeMask S A α) * A)‖ ^ 2 ≤ pistaStepBoundSq S A α := by
  rw [pistaStepBoundSq_def]
  have hcomp : IsCompact ((fun G : Matrix n n ℝ ↦
      ‖A * (glassoGrad S A ⊙ freeMask S A α) * A +
        α • (A * (G ⊙ freeMask S A α) * A)‖ ^ 2) '' subgradCube) :=
    isCompact_subgradCube.image (continuous_pistaStepNormSq S A α)
  exact le_csSup hcomp.bddAbove (Set.mem_image_of_mem _ hG)

/-- `pistaStepBoundSq S A α` is always nonnegative. -/
theorem pistaStepBoundSq_nonneg (S A : Matrix n n ℝ) (α : ℝ) :
    0 ≤ pistaStepBoundSq S A α := by
  have h0 : (0 : Matrix n n ℝ) ∈ subgradCube := fun _ _ ↦ ⟨by norm_num, by norm_num⟩
  exact le_trans (sq_nonneg _) (frobenius_sq_le_pistaStepBoundSq S A α h0)

/-- Squared Frobenius norm bound on the masked and unmasked exact pISTA direction:
`‖M ⊙ D_t^*‖_F^2 ≤ ‖D_t^*‖_F^2 ≤ t^2 * pistaStepBoundSq S A α`. -/
theorem frobenius_sq_pistaExactDir_le {S A : Matrix n n ℝ} (hA : A.PosDef) {α t : ℝ} (hα : 0 < α)
    (ht : 0 < t) :
    ‖freeMask S A α ⊙ pistaExactDir S A α t‖ ^ 2 ≤ ‖pistaExactDir S A α t‖ ^ 2 ∧
      ‖pistaExactDir S A α t‖ ^ 2 ≤ t ^ 2 * pistaStepBoundSq S A α := by
  refine ⟨?_, ?_⟩
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (frobenius_norm_hadamard_freeMask_le S A α _)
  · obtain ⟨hG, hres⟩ := pistaExactSubgrad_spec (S := S) hA hα ht
    set D := pistaExactDir S A α t
    set G := pistaExactSubgrad S A α t
    have hD_eq : D = (-t) • (A * (glassoGrad S A ⊙ freeMask S A α) * A +
        α • (A * (G ⊙ freeMask S A α) * A)) := by
      rw [pistaResidual_def, add_assoc] at hres
      have h1 : (1 / t) • D = -(A * (glassoGrad S A ⊙ freeMask S A α) * A +
          α • (A * (G ⊙ freeMask S A α) * A)) := eq_neg_of_add_eq_zero_left hres
      calc D = t • ((1 / t) • D) := by rw [smul_smul, mul_one_div_cancel ht.ne', one_smul]
        _ = t • -(A * (glassoGrad S A ⊙ freeMask S A α) * A +
              α • (A * (G ⊙ freeMask S A α) * A)) := by rw [h1]
        _ = (-t) • (A * (glassoGrad S A ⊙ freeMask S A α) * A +
              α • (A * (G ⊙ freeMask S A α) * A)) := by rw [smul_neg, neg_smul]
    rw [hD_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (frobenius_sq_le_pistaStepBoundSq S A α (mem_subgradCube_of_mem_l1SubdiffSet hG))
      (sq_nonneg t)

/-- Frobenius norm bound on the masked and unmasked exact pISTA direction:
`‖M ⊙ D_t^*‖_F ≤ ‖D_t^*‖_F ≤ t * √η`. -/
theorem frobenius_pistaExactDir_le {S A : Matrix n n ℝ} (hA : A.PosDef) {α t : ℝ} (hα : 0 < α)
    (ht : 0 < t) :
    ‖freeMask S A α ⊙ pistaExactDir S A α t‖ ≤ ‖pistaExactDir S A α t‖ ∧
      ‖pistaExactDir S A α t‖ ≤ t * Real.sqrt (pistaStepBoundSq S A α) := by
  obtain ⟨h1, h2⟩ := frobenius_sq_pistaExactDir_le hA hα ht
  refine ⟨frobenius_norm_hadamard_freeMask_le S A α _, ?_⟩
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ht.le (Real.sqrt_nonneg _))).mp ?_
  rwa [mul_pow, Real.sq_sqrt (pistaStepBoundSq_nonneg S A α)]

/-- Positive definiteness for small step sizes: for every symmetric `S`, positive-definite `A`,
and `0 < α`, there exists `t₀ > 0` such that for all `0 < t < t₀`, `A + M_A ⊙ D_t^*` is positive
definite. -/
theorem exists_posDef_step_bound {S A : Matrix n n ℝ} (hS : S.IsSymm) (hA : A.PosDef)
    {α : ℝ} (hα : 0 < α) :
    ∃ t₀ : ℝ, 0 < t₀ ∧
      ∀ t : ℝ, 0 < t → t < t₀ → (A + freeMask S A α ⊙ pistaExactDir S A α t).PosDef := by
  by_cases hn : Nonempty n
  · have hAsymm : A.IsSymm := isHermitian_iff_isSymm.mp hA.isHermitian
    by_cases hη : pistaStepBoundSq S A α = 0
    · refine ⟨1, zero_lt_one, fun t ht _ ↦ ?_⟩
      have hD_le := (frobenius_pistaExactDir_le (S := S) hA hα ht).2
      rw [hη, Real.sqrt_zero, mul_zero] at hD_le
      have hD0 : pistaExactDir S A α t = 0 := norm_le_zero_iff.mp hD_le
      simpa only [hD0, hadamard_zero, add_zero] using hA
    · have hη_pos : 0 < pistaStepBoundSq S A α :=
        lt_of_le_of_ne (pistaStepBoundSq_nonneg S A α) (Ne.symm hη)
      have hsqrt_pos : 0 < Real.sqrt (pistaStepBoundSq S A α) := Real.sqrt_pos.mpr hη_pos
      refine ⟨hA.isHermitian.minEigenvalue / Real.sqrt (pistaStepBoundSq S A α),
        div_pos hA.minEigenvalue_pos hsqrt_pos, fun t ht ht_lt ↦ ?_⟩
      set E := freeMask S A α ⊙ pistaExactDir S A α t
      have hEsymm : E.IsSymm := by
        rw [IsSymm, transpose_hadamard, (isSymm_freeMask hS hAsymm α).eq,
          (isSymm_pistaExactDir hS hA hα ht).eq]
      have hEh : E.IsHermitian := isHermitian_iff_isSymm.mpr hEsymm
      have hEnorm : ‖E‖ ≤ t * Real.sqrt (pistaStepBoundSq S A α) :=
        (frobenius_pistaExactDir_le (S := S) hA hα ht).1.trans
          (frobenius_pistaExactDir_le (S := S) hA hα ht).2
      have hmin_abs : |hEh.minEigenvalue| ≤ ‖E‖ := abs_minEigenvalue_le_frobenius hEh
      have ht_mul : t * Real.sqrt (pistaStepBoundSq S A α) < hA.isHermitian.minEigenvalue :=
        (lt_div_iff₀ hsqrt_pos).mp ht_lt
      have hneg_lt : -hA.isHermitian.minEigenvalue < hEh.minEigenvalue := by
        linarith [neg_abs_le hEh.minEigenvalue]
      have hweyl := hA.isHermitian.le_minEigenvalue_add hEh
      rw [(hA.isHermitian.add hEh).posDef_iff_minEigenvalue_pos]
      linarith
  · have : IsEmpty n := not_nonempty_iff.mp hn
    refine ⟨1, zero_lt_one, fun t _ _ ↦ ?_⟩
    rw [Subsingleton.elim (A + freeMask S A α ⊙ pistaExactDir S A α t) A]
    exact hA

/-- Positive definiteness on a step-size interval bounded away from zero: there exists `t₀ > 0`
such that `0 < t₀ / 2` and every `t ∈ [t₀ / 2, t₀)` keeps `A + M_A ⊙ D_t^*` positive definite. -/
theorem exists_posDef_step_bounded_below {S A : Matrix n n ℝ} (hS : S.IsSymm) (hA : A.PosDef)
    {α : ℝ} (hα : 0 < α) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ 0 < t₀ / 2 ∧
      ∀ t : ℝ, t₀ / 2 ≤ t → t < t₀ → (A + freeMask S A α ⊙ pistaExactDir S A α t).PosDef := by
  obtain ⟨t₀, ht₀, hpd⟩ := exists_posDef_step_bound hS hA hα
  exact ⟨t₀, ht₀, half_pos ht₀, fun t ht_ge ht_lt ↦
    hpd t (lt_of_lt_of_le (half_pos ht₀) ht_ge) ht_lt⟩

private lemma minEigenvalue_ge_of_mem_loewnerBox [Nonempty n] {β γ : ℝ} (hβ : 0 < β)
    {X : Matrix n n ℝ} (hX : X ∈ loewnerBox β γ) :
    β ≤ (posDef_of_mem_loewnerBox hβ hX).isHermitian.minEigenvalue := by
  have hXpd : X.PosDef := posDef_of_mem_loewnerBox hβ hX
  obtain ⟨i₀, hi₀⟩ := (hXpd.isHermitian.isLeast_range_eigenvalues_minEigenvalue).1
  rw [← hi₀]
  let v := hXpd.isHermitian.eigenvectorBasis i₀
  have hv_norm : ‖(v : EuclideanSpace ℝ n)‖ = 1 :=
    hXpd.isHermitian.eigenvectorBasis.orthonormal.1 i₀
  have hpsd := (Matrix.le_iff.mp (mem_loewnerBox_iff.mp hX).1).re_dotProduct_nonneg
    (fun k ↦ v k)
  have hmul : X *ᵥ (fun k ↦ v k) = hXpd.isHermitian.eigenvalues i₀ • (fun k ↦ v k) :=
    hXpd.isHermitian.mulVec_eigenvectorBasis i₀
  have hv_dot : (fun k ↦ v k) ⬝ᵥ (fun k ↦ v k) = 1 := by
    have h1 : ‖(v : EuclideanSpace ℝ n)‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1
    have h2 : ∑ k : n, v k * v k = 1 := by
      convert h1 using 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, sq]
    exact h2
  have hdiff : (fun k ↦ v k) ⬝ᵥ ((X - β • (1 : Matrix n n ℝ)) *ᵥ (fun k ↦ v k)) =
      hXpd.isHermitian.eigenvalues i₀ - β := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hmul,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hv_dot, mul_one, mul_one]
  simp only [RCLike.re_to_real, star_trivial] at hpsd
  linarith

private lemma maxEigenvalue_le_of_mem_loewnerBox [Nonempty n] {β γ : ℝ} (hβ : 0 < β)
    {X : Matrix n n ℝ} (hX : X ∈ loewnerBox β γ) :
    (posDef_of_mem_loewnerBox hβ hX).isHermitian.maxEigenvalue ≤ γ := by
  have hXpd : X.PosDef := posDef_of_mem_loewnerBox hβ hX
  obtain ⟨i₀, hi₀⟩ := (hXpd.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue).1
  rw [← hi₀]
  let v := hXpd.isHermitian.eigenvectorBasis i₀
  have hv_norm : ‖(v : EuclideanSpace ℝ n)‖ = 1 :=
    hXpd.isHermitian.eigenvectorBasis.orthonormal.1 i₀
  have hpsd := (Matrix.le_iff.mp (mem_loewnerBox_iff.mp hX).2).re_dotProduct_nonneg
    (fun k ↦ v k)
  have hmul : X *ᵥ (fun k ↦ v k) = hXpd.isHermitian.eigenvalues i₀ • (fun k ↦ v k) :=
    hXpd.isHermitian.mulVec_eigenvectorBasis i₀
  have hv_dot : (fun k ↦ v k) ⬝ᵥ (fun k ↦ v k) = 1 := by
    have h1 : ‖(v : EuclideanSpace ℝ n)‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1
    have h2 : ∑ k : n, v k * v k = 1 := by
      convert h1 using 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, sq]
    exact h2
  have hdiff : (fun k ↦ v k) ⬝ᵥ ((γ • (1 : Matrix n n ℝ) - X) *ᵥ (fun k ↦ v k)) =
      γ - hXpd.isHermitian.eigenvalues i₀ := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hmul,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hv_dot, mul_one, mul_one]
  simp only [RCLike.re_to_real, star_trivial] at hpsd
  linarith

private lemma l2_opNorm_inv_le_of_mem_loewnerBox {β γ : ℝ} (hβ : 0 < β) {X : Matrix n n ℝ}
    (hX : X ∈ loewnerBox β γ) :
    @Norm.norm (Matrix n n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm X⁻¹ ≤ β⁻¹ := by
  by_cases hn : Nonempty n
  · have hXpd : X.PosDef := posDef_of_mem_loewnerBox hβ hX
    have hmin_ge : β ≤ hXpd.isHermitian.minEigenvalue := minEigenvalue_ge_of_mem_loewnerBox hβ hX
    let _ := Matrix.instL2OpNormedAddCommGroup (m := n) (n := n) (𝕜 := ℝ)
    rw [hXpd.l2_opNorm_inv_eq_inv_minEigenvalue]
    exact inv_anti₀ hβ hmin_ge
  · have : IsEmpty n := not_nonempty_iff.mp hn
    have hX0 : X⁻¹ = 0 := Subsingleton.elim _ 0
    have hop : @Norm.norm (Matrix n n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm X⁻¹ =
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) X⁻¹‖ := by
      let _ := Matrix.instL2OpNormedAddCommGroup (m := n) (n := n) (𝕜 := ℝ)
      exact (Matrix.l2_opNorm_toEuclideanCLM X⁻¹).symm
    rw [hop, hX0, map_zero, norm_zero]
    exact (inv_pos.mpr hβ).le

/-- Uniform Frobenius bound on `pistaStepBoundSq` and uniform enlarged-box stability over any
positive Loewner box `loewnerBox β γ`: there exists `t_box > 0` such that for every
`A ∈ loewnerBox β γ` and every `0 < t < t_box`, the step `A + M_A ⊙ D_t^*` lies in
`loewnerBox (β / 2) (2 * γ)` (and in particular is positive definite). -/
theorem exists_uniform_loewnerBox_step_bound {S : Matrix n n ℝ} (hS : S.IsSymm) {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hβγ : β ≤ γ) :
    ∃ t_box : ℝ, 0 < t_box ∧
      ∀ A ∈ loewnerBox β γ, ∀ t : ℝ, 0 < t → t < t_box →
        A + freeMask S A α ⊙ pistaExactDir S A α t ∈ loewnerBox (β / 2) (2 * γ) := by
  by_cases hn : Nonempty n
  · let C_g : ℝ := ‖S‖ + (Fintype.card n : ℝ) * β⁻¹ + α * (Fintype.card n : ℝ)
    let M_η : ℝ := γ ^ 2 * C_g + 1
    have hCg_nonneg : 0 ≤ C_g := by positivity
    have hM_pos : 0 < M_η := by positivity
    refine ⟨β / (2 * M_η), div_pos hβ (by positivity), fun A hA t ht ht_lt ↦ ?_⟩
    have hApd : A.PosDef := posDef_of_mem_loewnerBox hβ hA
    have hAsymm : A.IsSymm := isSymm_of_mem_loewnerBox hA
    have hA_op : @Norm.norm (Matrix n n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A ≤ γ := by
      let _ := Matrix.instL2OpNormedAddCommGroup (m := n) (n := n) (𝕜 := ℝ)
      rw [hApd.posSemidef.l2_opNorm_eq_maxEigenvalue]
      exact maxEigenvalue_le_of_mem_loewnerBox hβ hA
    have hAinv_frob : ‖A⁻¹‖ ≤ (Fintype.card n : ℝ) * β⁻¹ := by
      have hAinv_op := l2_opNorm_inv_le_of_mem_loewnerBox hβ hA
      have h1 : ‖A⁻¹‖ ^ 2 ≤ ((Fintype.card n : ℝ) * β⁻¹) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
        have hentry : ∀ i j : n, A⁻¹ i j * A⁻¹ i j ≤ β⁻¹ ^ 2 := fun i j ↦ by
          have habs : |A⁻¹ i j| ≤ β⁻¹ := by
            have hle : ‖A⁻¹ i j‖ ≤
                @Norm.norm (Matrix n n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A⁻¹ := by
              let _ := Matrix.instL2OpNormedAddCommGroup (m := n) (n := n) (𝕜 := ℝ)
              exact Matrix.norm_apply_le_l2_opNorm A⁻¹ i j
            rw [Real.norm_eq_abs] at hle
            exact hle.trans hAinv_op
          have hsq := (sq_le_sq₀ (abs_nonneg _) (inv_pos.mpr hβ).le).mpr habs
          rwa [sq_abs, sq] at hsq
        calc ∑ i : n, ∑ j : n, A⁻¹ i j * A⁻¹ i j
            ≤ ∑ _i : n, ∑ _j : n, β⁻¹ ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
          _ = ((Fintype.card n : ℝ) * β⁻¹) ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              ring
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h1
    have hG_frob : ∀ G : Matrix n n ℝ, G ∈ subgradCube → ‖G‖ ≤ (Fintype.card n : ℝ) := by
      intro G hG
      have h1 : ‖G‖ ^ 2 ≤ (Fintype.card n : ℝ) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
        have hentry : ∀ i j : n, G i j * G i j ≤ 1 := fun i j ↦ by
          have habs : |G i j| ≤ 1 := abs_le.mpr (hG i j)
          have hsq := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr habs
          rw [sq_abs, sq, one_pow] at hsq
          exact hsq
        calc ∑ i : n, ∑ j : n, G i j * G i j
            ≤ ∑ _i : n, ∑ _j : n, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
          _ = (Fintype.card n : ℝ) ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
              ring
      exact (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp h1
    have hbound_dir : ‖freeMask S A α ⊙ pistaExactDir S A α t‖ ≤ t * M_η := by
      obtain ⟨hG, hres⟩ := pistaExactSubgrad_spec (S := S) hApd hα ht
      set D := pistaExactDir S A α t
      set G := pistaExactSubgrad S A α t
      have hD_eq : D = (-t) • (A * ((glassoGrad S A + α • G) ⊙ freeMask S A α) * A) := by
        rw [pistaResidual_def, add_assoc] at hres
        have h1 : (1 / t) • D = -(A * ((glassoGrad S A + α • G) ⊙ freeMask S A α) * A) := by
          have hrew : A * (glassoGrad S A ⊙ freeMask S A α) * A +
              α • (A * (G ⊙ freeMask S A α) * A) =
              A * ((glassoGrad S A + α • G) ⊙ freeMask S A α) * A := by
            rw [add_hadamard, smul_hadamard, Matrix.mul_add, Matrix.add_mul,
              mul_smul_comm, smul_mul_assoc]
          rw [← hrew]
          exact eq_neg_of_add_eq_zero_left hres
        calc D = t • ((1 / t) • D) := by rw [smul_smul, mul_one_div_cancel ht.ne', one_smul]
          _ = (-t) • (A * ((glassoGrad S A + α • G) ⊙ freeMask S A α) * A) := by
                rw [h1, smul_neg, neg_smul]
      have hmask_le : ‖(glassoGrad S A + α • G) ⊙ freeMask S A α‖ ≤ C_g := by
        have hsym : (glassoGrad S A + α • G) ⊙ freeMask S A α =
            freeMask S A α ⊙ (glassoGrad S A + α • G) := by
          ext i j; simp only [hadamard_apply, mul_comm]
        rw [hsym]
        have hG_le := hG_frob G (mem_subgradCube_of_mem_l1SubdiffSet hG)
        have hgrad_le : ‖glassoGrad S A‖ ≤ ‖S‖ + ‖A⁻¹‖ := by
          rw [glassoGrad_def]; exact norm_sub_le S A⁻¹
        have hsmul_le : ‖α • G‖ ≤ α * (Fintype.card n : ℝ) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα]
          exact mul_le_mul_of_nonneg_left hG_le hα.le
        have h1 := frobenius_norm_hadamard_freeMask_le S A α (glassoGrad S A + α • G)
        have h2 := norm_add_le (glassoGrad S A) (α • G)
        dsimp [C_g]
        linarith
      have hprod_le : ‖A * ((glassoGrad S A + α • G) ⊙ freeMask S A α) * A‖ ≤ γ ^ 2 * C_g := by
        have hγ_nonneg : 0 ≤ γ := le_trans hβ.le hβγ
        have hstep1 := frobenius_mul_le_frobenius_mul_l2_opNorm hAsymm
          (A * ((glassoGrad S A + α • G) ⊙ freeMask S A α))
        have hstep2 := frobenius_mul_le_l2_opNorm_mul_frobenius A
          ((glassoGrad S A + α • G) ⊙ freeMask S A α)
        have hop_nonneg := l2_opNorm_nonneg A
        have hstep3 : ‖A * ((glassoGrad S A + α • G) ⊙ freeMask S A α)‖ ≤ γ * C_g :=
          hstep2.trans (mul_le_mul hA_op hmask_le (norm_nonneg _) hγ_nonneg)
        have hstep4 : ‖A * ((glassoGrad S A + α • G) ⊙ freeMask S A α) * A‖ ≤ (γ * C_g) * γ :=
          hstep1.trans (mul_le_mul hstep3 hA_op hop_nonneg (mul_nonneg hγ_nonneg hCg_nonneg))
        linarith
      calc ‖freeMask S A α ⊙ D‖ ≤ ‖D‖ := frobenius_norm_hadamard_freeMask_le S A α D
        _ = t * ‖A * ((glassoGrad S A + α • G) ⊙ freeMask S A α) * A‖ := by
              rw [hD_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht]
        _ ≤ t * (γ ^ 2 * C_g) := mul_le_mul_of_nonneg_left hprod_le ht.le
        _ ≤ t * M_η := by dsimp [M_η]; nlinarith
    have hE_lt : ‖freeMask S A α ⊙ pistaExactDir S A α t‖ < β / 2 := by
      have htM : t * M_η < β / 2 := by
        have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * M_η)).mp ht_lt
        linarith
      exact lt_of_le_of_lt hbound_dir htM
    set E := freeMask S A α ⊙ pistaExactDir S A α t
    have hEsymm : E.IsSymm := by
      rw [IsSymm, transpose_hadamard, (isSymm_freeMask hS hAsymm α).eq,
        (isSymm_pistaExactDir hS hApd hα ht).eq]
    have hEh : E.IsHermitian := isHermitian_iff_isSymm.mpr hEsymm
    have hE_min : -(β / 2) ≤ hEh.minEigenvalue := by
      have := abs_minEigenvalue_le_frobenius hEh
      linarith [neg_abs_le hEh.minEigenvalue]
    have hE_max : hEh.maxEigenvalue ≤ β / 2 := by
      have := abs_maxEigenvalue_le_frobenius hEh
      linarith [le_abs_self hEh.maxEigenvalue]
    have hE_lo : (-(β / 2)) • (1 : Matrix n n ℝ) ≤ E := by
      have h1 : (-(β / 2)) • (1 : Matrix n n ℝ) ≤ hEh.minEigenvalue • (1 : Matrix n n ℝ) := by
        rw [Matrix.le_iff, ← sub_smul]
        exact PosSemidef.one.smul (by linarith)
      have h2 : hEh.minEigenvalue • (1 : Matrix n n ℝ) ≤ E := by
        have h_herm : (hEh.minEigenvalue • (1 : Matrix n n ℝ)).IsHermitian := by
          rw [isHermitian_iff_isSymm, IsSymm, transpose_smul, transpose_one]
        rw [le_iff_forall_inner_toEuclideanLin_le h_herm hEh]
        intro x
        have hlow := hEh.minEigenvalue_mul_norm_sq_le_re_inner x
        simp only [RCLike.re_to_real] at hlow
        have hdiag : ⟪x, (hEh.minEigenvalue • (1 : Matrix n n ℝ)).toEuclideanLin x⟫_ℝ =
            hEh.minEigenvalue * ‖x‖ ^ 2 := by
          rw [map_smul, LinearMap.smul_apply, inner_smul_right,
            show (1 : Matrix n n ℝ).toEuclideanLin x = x by simp [toEuclideanLin, toLpLin_one],
            real_inner_self_eq_norm_sq]
        rwa [hdiag]
      exact h1.trans h2
    have hE_hi : E ≤ (β / 2) • (1 : Matrix n n ℝ) := by
      have h1 : E ≤ hEh.maxEigenvalue • (1 : Matrix n n ℝ) := by
        have h_herm : (hEh.maxEigenvalue • (1 : Matrix n n ℝ)).IsHermitian := by
          rw [isHermitian_iff_isSymm, IsSymm, transpose_smul, transpose_one]
        rw [le_iff_forall_inner_toEuclideanLin_le hEh h_herm]
        intro x
        have hup := hEh.re_inner_le_maxEigenvalue_mul_norm_sq x
        simp only [RCLike.re_to_real] at hup
        have hdiag : ⟪x, (hEh.maxEigenvalue • (1 : Matrix n n ℝ)).toEuclideanLin x⟫_ℝ =
            hEh.maxEigenvalue * ‖x‖ ^ 2 := by
          rw [map_smul, LinearMap.smul_apply, inner_smul_right,
            show (1 : Matrix n n ℝ).toEuclideanLin x = x by simp [toEuclideanLin, toLpLin_one],
            real_inner_self_eq_norm_sq]
        rwa [hdiag]
      have h2 : hEh.maxEigenvalue • (1 : Matrix n n ℝ) ≤ (β / 2) • (1 : Matrix n n ℝ) := by
        rw [Matrix.le_iff, ← sub_smul]
        exact PosSemidef.one.smul (by linarith)
      exact h1.trans h2
    obtain ⟨hA_lo, hA_hi⟩ := mem_loewnerBox_iff.mp hA
    rw [mem_loewnerBox_iff]
    refine ⟨?_, ?_⟩
    · have hadd : β • (1 : Matrix n n ℝ) + (-(β / 2)) • (1 : Matrix n n ℝ) ≤ A + E :=
        add_le_add hA_lo hE_lo
      have hsmul : β • (1 : Matrix n n ℝ) + (-(β / 2)) • (1 : Matrix n n ℝ) =
          (β / 2) • (1 : Matrix n n ℝ) := by
        rw [← add_smul]; congr 1; ring
      rwa [hsmul] at hadd
    · have hadd : A + E ≤ γ • (1 : Matrix n n ℝ) + (β / 2) • (1 : Matrix n n ℝ) :=
        add_le_add hA_hi hE_hi
      have hsmul : γ • (1 : Matrix n n ℝ) + (β / 2) • (1 : Matrix n n ℝ) ≤
          (2 * γ) • (1 : Matrix n n ℝ) := by
        rw [← add_smul, Matrix.le_iff, ← sub_smul]
        exact PosSemidef.one.smul (by linarith)
      exact hadd.trans hsmul
  · have : IsEmpty n := not_nonempty_iff.mp hn
    refine ⟨1, zero_lt_one, fun A _ t _ _ ↦ ?_⟩
    rw [mem_loewnerBox_iff, Matrix.le_iff, Matrix.le_iff]
    refine ⟨?_, ?_⟩ <;> rw [Subsingleton.elim (_ - _) 0] <;> exact PosSemidef.zero

end PositiveDefiniteSteps

/-! ### 4. Lipschitz Gradient (`lemma:lipsithc_function_f`, `eq:Taylor_bound`) -/

section LipschitzGradient

open scoped Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Gradient Lipschitz continuity on a positive Loewner box: for `0 < β` and
`X, Y ∈ loewnerBox β γ`, `‖∇f(X) - ∇f(Y)‖_F ≤ (1 / β^2) * ‖X - Y‖_F`. -/
theorem lipschitz_glassoGrad_on_loewnerBox (S : Matrix n n ℝ) {β γ : ℝ} (hβ : 0 < β)
    {X Y : Matrix n n ℝ} (hX : X ∈ loewnerBox β γ) (hY : Y ∈ loewnerBox β γ) :
    ‖glassoGrad S X - glassoGrad S Y‖ ≤ (1 / β ^ 2) * ‖X - Y‖ := by
  have hXpd : X.PosDef := posDef_of_mem_loewnerBox hβ hX
  have hYpd : Y.PosDef := posDef_of_mem_loewnerBox hβ hY
  have hXsymm : X.IsSymm := isSymm_of_mem_loewnerBox hX
  have hXinv_symm : X⁻¹.IsSymm := by rw [IsSymm, transpose_nonsing_inv, hXsymm.eq]
  have hgrad_sub : glassoGrad S X - glassoGrad S Y = Y⁻¹ * (X - Y) * X⁻¹ := by
    rw [glassoGrad_def, glassoGrad_def, sub_sub_sub_cancel_left]
    exact Matrix.inv_sub_inv_eq hXpd.isUnit hYpd.isUnit
  have hY_op := l2_opNorm_inv_le_of_mem_loewnerBox hβ hY
  have hX_op := l2_opNorm_inv_le_of_mem_loewnerBox hβ hX
  have hX_op_nonneg := l2_opNorm_nonneg X⁻¹
  have h1 := frobenius_mul_le_frobenius_mul_l2_opNorm hXinv_symm (Y⁻¹ * (X - Y))
  have h2 := frobenius_mul_le_l2_opNorm_mul_frobenius Y⁻¹ (X - Y)
  have h3 : ‖Y⁻¹ * (X - Y)‖ ≤ β⁻¹ * ‖X - Y‖ :=
    h2.trans (mul_le_mul_of_nonneg_right hY_op (norm_nonneg _))
  have h4 : ‖Y⁻¹ * (X - Y) * X⁻¹‖ ≤ (β⁻¹ * ‖X - Y‖) * β⁻¹ :=
    h1.trans (mul_le_mul h3 hX_op hX_op_nonneg (mul_nonneg (inv_pos.mpr hβ).le (norm_nonneg _)))
  rw [hgrad_sub]
  have hconst : (β⁻¹ * ‖X - Y‖) * β⁻¹ = (1 / β ^ 2) * ‖X - Y‖ := by field_simp
  linarith

/-- Quadratic descent upper bound for the smooth Graphical Lasso objective on a positive Loewner
box: for any `S`, `0 < β`, and `X, Y ∈ loewnerBox β γ`,
$$f(Y) \le f(X) + \langle \nabla f(X), Y - X \rangle_F + \frac{1}{2 \beta^2}
  \langle Y - X, Y - X \rangle_F.$$ -/
theorem glassoSmooth_le_quadratic_on_loewnerBox (S : Matrix n n ℝ) {β γ : ℝ}
    (hβ : 0 < β) {X Y : Matrix n n ℝ} (hX : X ∈ loewnerBox β γ) (hY : Y ∈ loewnerBox β γ) :
    glassoSmooth S Y ≤
      glassoSmooth S X + ⟪glassoGrad S X, Y - X⟫_ℝ + (1 / (2 * β ^ 2)) * ⟪Y - X, Y - X⟫_ℝ := by
  let γ_seg : ℝ → Matrix n n ℝ := fun u ↦ (1 - u) • X + u • Y
  let φ : ℝ → ℝ := fun u ↦ glassoSmooth S (γ_seg u)
  let ψ : ℝ → ℝ := fun u ↦ ⟪glassoGrad S (γ_seg u), Y - X⟫_ℝ
  have hseg_mem : ∀ u ∈ Set.Icc (0 : ℝ) 1, γ_seg u ∈ loewnerBox β γ := fun u ⟨hu0, hu1⟩ ↦
    convex_loewnerBox β γ hX hY (by linarith) hu0 (by ring)
  have hYX_symm : (Y - X).IsSymm :=
    (isSymm_of_mem_loewnerBox hY).sub (isSymm_of_mem_loewnerBox hX)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (ψ u) u := fun u hu ↦ by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hpd : (γ_seg u).PosDef := posDef_of_mem_loewnerBox hβ (hseg_mem u hu)
    have hlog := (Matrix.hasDerivAt_log_det_segment_at (A := X) (B := Y) hpd).neg
    have htr_eq : (fun s : ℝ ↦ (S * γ_seg s).trace) =
        fun s : ℝ ↦ (S * X).trace + s * (S * (Y - X)).trace := by
      ext s
      have hseg_eq : γ_seg s = X + s • (Y - X) := by
        dsimp [γ_seg]; rw [sub_smul, one_smul, smul_sub]; abel
      rw [hseg_eq, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul]
    have htr : HasDerivAt (fun s : ℝ ↦ (S * γ_seg s).trace) (S * (Y - X)).trace u := by
      rw [htr_eq]
      have h1 : HasDerivAt (fun s : ℝ ↦ (S * X).trace + s * (S * (Y - X)).trace)
          (1 * (S * (Y - X)).trace) u :=
        ((hasDerivAt_id u).mul_const (S * (Y - X)).trace).const_add (S * X).trace
      rwa [one_mul] at h1
    have hadd := hlog.add htr
    have hval : -(((γ_seg u)⁻¹ * (Y - X)).trace) + (S * (Y - X)).trace = ψ u := by
      have hinner : ψ u = (glassoGrad S (γ_seg u) * (Y - X)).trace := by
        dsimp [ψ]
        rw [frobenius_real_inner_eq_sum_mul, Matrix.trace]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.diag_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hij : (Y - X) i j = (Y - X) j i := by
          simpa [transpose_apply] using congrFun (congrFun hYX_symm.eq j) i
        rw [hij]
      rw [hinner, glassoGrad_def, Matrix.sub_mul, trace_sub]
      ring
    have hφ_eq : φ = (-fun s : ℝ ↦ Real.log ((1 - s) • X + s • Y).det) +
        fun s : ℝ ↦ (S * γ_seg s).trace := by
      ext s
      simp only [φ, glassoSmooth_def, Pi.add_apply, Pi.neg_apply]
      rfl
    rw [hφ_eq, ← hval]
    exact hadd
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) := by
    rw [Metric.continuousOn_iff]
    intro u hu ε hε
    let L : ℝ := 1 / β ^ 2
    have hL : 0 < L := by positivity
    refine ⟨ε / (L * ‖Y - X‖ ^ 2 + 1), div_pos hε (by positivity), fun v hv hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hsub_val : ψ v - ψ u = ⟪glassoGrad S (γ_seg v) - glassoGrad S (γ_seg u), Y - X⟫_ℝ := by
      dsimp [ψ]; rw [inner_sub_left]
    have hcs : |ψ v - ψ u| ≤ ‖glassoGrad S (γ_seg v) - glassoGrad S (γ_seg u)‖ * ‖Y - X‖ := by
      rw [hsub_val]; exact abs_real_inner_le_norm _ _
    have hlip := lipschitz_glassoGrad_on_loewnerBox S hβ (hseg_mem v hv) (hseg_mem u hu)
    have hseg_diff : γ_seg v - γ_seg u = (v - u) • (Y - X) := by
      dsimp [γ_seg]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hseg_diff, norm_smul, Real.norm_eq_abs] at hlip
    have h1 : |ψ v - ψ u| ≤ |v - u| * (L * ‖Y - X‖ ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_right hlip (norm_nonneg (Y - X))
      have hring : (1 / β ^ 2) * (|v - u| * ‖Y - X‖) * ‖Y - X‖ = |v - u| * (L * ‖Y - X‖ ^ 2) := by
        dsimp [L]; ring
      linarith
    have hlt : |v - u| * (L * ‖Y - X‖ ^ 2 + 1) < ε :=
      (lt_div_iff₀ (by positivity : 0 < L * ‖Y - X‖ ^ 2 + 1)).mp hdist
    have h2 : |v - u| * (L * ‖Y - X‖ ^ 2) ≤ |v - u| * (L * ‖Y - X‖ ^ 2 + 1) := by
      have := abs_nonneg (v - u)
      nlinarith
    exact lt_of_le_of_lt (h1.trans h2) hlt
  have hint_ψ : IntervalIntegrable ψ MeasureTheory.volume 0 1 :=
    hψ_cont.intervalIntegrable_of_Icc (by norm_num)
  have hftc : ∫ u in (0 : ℝ)..1, ψ u = φ 1 - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ψ
  have hφ0 : φ 0 = glassoSmooth S X := by dsimp [φ, γ_seg]; simp
  have hφ1 : φ 1 = glassoSmooth S Y := by dsimp [φ, γ_seg]; simp
  have hbd_int : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ψ u ≤ ⟪glassoGrad S X, Y - X⟫_ℝ + u * ((1 / β ^ 2) * ‖Y - X‖ ^ 2) := fun u hu ↦ by
    have hsplit : ψ u - ⟪glassoGrad S X, Y - X⟫_ℝ =
        ⟪glassoGrad S (γ_seg u) - glassoGrad S X, Y - X⟫_ℝ := by
      dsimp [ψ]; rw [inner_sub_left]
    have hcs : ⟪glassoGrad S (γ_seg u) - glassoGrad S X, Y - X⟫_ℝ ≤
        ‖glassoGrad S (γ_seg u) - glassoGrad S X‖ * ‖Y - X‖ :=
      real_inner_le_norm _ _
    have hlip := lipschitz_glassoGrad_on_loewnerBox S hβ (hseg_mem u hu) hX
    have hsub : γ_seg u - X = u • (Y - X) := by
      dsimp [γ_seg]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1] at hlip
    have hmul := mul_le_mul_of_nonneg_right hlip (norm_nonneg (Y - X))
    have hring : (1 / β ^ 2) * (u * ‖Y - X‖) * ‖Y - X‖ = u * ((1 / β ^ 2) * ‖Y - X‖ ^ 2) := by
      ring
    linarith
  let rhs : ℝ → ℝ := fun u ↦ ⟪glassoGrad S X, Y - X⟫_ℝ + u * ((1 / β ^ 2) * ‖Y - X‖ ^ 2)
  have hint_rhs : IntervalIntegrable rhs MeasureTheory.volume 0 1 :=
    (continuous_const.add (continuous_id.mul continuous_const)).intervalIntegrable 0 1
  have hmono : ∫ u in (0 : ℝ)..1, ψ u ≤ ∫ u in (0 : ℝ)..1, rhs u :=
    intervalIntegral.integral_mono_on (by norm_num) hint_ψ hint_rhs hbd_int
  have hrhs_val : ∫ u in (0 : ℝ)..1, rhs u =
      ⟪glassoGrad S X, Y - X⟫_ℝ + (1 / (2 * β ^ 2)) * ‖Y - X‖ ^ 2 := by
    have hanti : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s * ⟪glassoGrad S X, Y - X⟫_ℝ +
          (s ^ 2 / 2) * ((1 / β ^ 2) * ‖Y - X‖ ^ 2)) (rhs u) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s * ⟪glassoGrad S X, Y - X⟫_ℝ)
          (1 * ⟪glassoGrad S X, Y - X⟫_ℝ) u :=
        (hasDerivAt_id u).mul_const _
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) ((2 * u ^ (2 - 1)) / 2) u :=
        (hasDerivAt_pow 2 u).div_const 2
      have h3 := h1.add (h2.mul_const ((1 / β ^ 2) * ‖Y - X‖ ^ 2))
      convert h3 using 1
      dsimp [rhs]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti hint_rhs]
    ring
  rw [hftc, hφ0, hφ1, hrhs_val] at hmono
  rw [real_inner_self_eq_norm_sq]
  linarith

end LipschitzGradient

/-! ### 5. Sufficient Decrease in Objective (`lemma4.1`) -/

section SufficientDecrease

open scoped Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Subproblem descent inequality: for `A.PosDef`, `0 < α`, `0 < t`, and
`D = pistaExactDir S A α t`, global minimality of `D` for `precondDirObj S α A t` compared against
`0` yields
`α * ‖A‖₁ - (⟨g, M ⊙ D⟩ + α * ‖A + M ⊙ D‖₁) ≥ (1 / (2 * t)) * ⟨D, A⁻¹ D A⁻¹⟩`. -/
theorem precondDirObj_descent_lower_bound (S : Matrix n n ℝ) {A : Matrix n n ℝ} (hA : A.PosDef)
    {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    (1 / (2 * t)) * ⟪pistaExactDir S A α t, A⁻¹ * pistaExactDir S A α t * A⁻¹⟫_ℝ ≤
      α * A.entryL1Norm -
        (⟪glassoGrad S A, freeMask S A α ⊙ pistaExactDir S A α t⟫_ℝ +
          α * (A + freeMask S A α ⊙ pistaExactDir S A α t).entryL1Norm) := by
  have hmin : IsMinOn (precondDirObj S α A t) Set.univ (pistaExactDir S A α t) :=
    (isPistaDir_iff_isMinOn_precondDirObj hA hα ht _).mp (pistaExactDir_spec hA hα ht)
  have hle : precondDirObj S α A t (pistaExactDir S A α t) ≤ precondDirObj S α A t 0 :=
    hmin (Set.mem_univ 0)
  rw [precondDirObj_def, precondDirObj_def, hadamard_zero, inner_zero_right, Matrix.mul_zero,
    Matrix.zero_mul, inner_zero_left, mul_zero, add_zero, add_zero, add_zero] at hle
  linarith

/-- Sufficient decrease of the Graphical Lasso objective in terms of the full exact direction:
if `0 < α`, `0 < β`, `0 < t`, and both `A` and `A' = A + M_A ⊙ D_t^*` lie in `loewnerBox β γ`,
then
$$F(A) - F(A') \ge \left(\frac{1}{2 t \gamma^2} - \frac{1}{2 \beta^2}\right) \|D_t^*\|_F^2.$$ -/
theorem glassoObj_sub_pistaStep_ge_of_mem_loewnerBox (S : Matrix n n ℝ)
    {α β γ t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t) {A : Matrix n n ℝ}
    (hA : A ∈ loewnerBox β γ)
    (hA' : A + freeMask S A α ⊙ pistaExactDir S A α t ∈ loewnerBox β γ) :
    (1 / (2 * t * γ ^ 2) - 1 / (2 * β ^ 2)) * ‖pistaExactDir S A α t‖ ^ 2 ≤
      glassoObj S α A - glassoObj S α (A + freeMask S A α ⊙ pistaExactDir S A α t) := by
  set D := pistaExactDir S A α t
  set E := freeMask S A α ⊙ D
  have hApd : A.PosDef := posDef_of_mem_loewnerBox hβ hA
  have hlip := glassoSmooth_le_quadratic_on_loewnerBox S hβ hA hA'
  have hsub : A + E - A = E := add_sub_cancel_left A E
  rw [hsub, real_inner_self_eq_norm_sq] at hlip
  have hdesc := precondDirObj_descent_lower_bound S hApd hα ht
  have hquad := (inner_inv_sandwich_bounds_of_mem_loewnerBox hβ hA D).1
  have hmask : ‖E‖ ^ 2 ≤ ‖D‖ ^ 2 := (frobenius_sq_pistaExactDir_le hApd hα ht).1
  have hcoeff_nonneg : 0 ≤ 1 / (2 * β ^ 2) := by positivity
  have hquad_mul : (1 / (2 * t * γ ^ 2)) * ‖D‖ ^ 2 ≤
      (1 / (2 * t)) * ⟪D, A⁻¹ * D * A⁻¹⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hquad (by positivity : (0 : ℝ) ≤ 1 / (2 * t))
    have hring : (1 / (2 * t)) * (γ⁻¹ ^ 2 * ‖D‖ ^ 2) = (1 / (2 * t * γ ^ 2)) * ‖D‖ ^ 2 := by
      ring
    linarith
  have hmask_mul : (1 / (2 * β ^ 2)) * ‖E‖ ^ 2 ≤ (1 / (2 * β ^ 2)) * ‖D‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hmask hcoeff_nonneg
  rw [glassoObj_def, glassoObj_def]
  linarith

/-- Sufficient decrease in terms of the squared step increment: if `0 < α`, `0 < β`, `0 < γ`,
`0 < t < (β / γ) ^ 2`, and both `A` and `A' = A + M_A ⊙ D_t^*` lie in `loewnerBox β γ`, then
`L = 1 / (2 * t * γ ^ 2) - 1 / (2 * β ^ 2)` is strictly positive and satisfies
`L * ‖A - A'‖_F^2 ≤ F(A) - F(A')`. -/
theorem glassoObj_sub_pistaStep_ge_norm_sq_of_mem_loewnerBox (S : Matrix n n ℝ)
    {α β γ t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (ht : 0 < t)
    (ht_lt : t < (β / γ) ^ 2) {A : Matrix n n ℝ} (hA : A ∈ loewnerBox β γ)
    (hA' : A + freeMask S A α ⊙ pistaExactDir S A α t ∈ loewnerBox β γ) :
    0 < 1 / (2 * t * γ ^ 2) - 1 / (2 * β ^ 2) ∧
      (1 / (2 * t * γ ^ 2) - 1 / (2 * β ^ 2)) *
          ‖A - (A + freeMask S A α ⊙ pistaExactDir S A α t)‖ ^ 2 ≤
        glassoObj S α A - glassoObj S α (A + freeMask S A α ⊙ pistaExactDir S A α t) := by
  have hL_pos : 0 < 1 / (2 * t * γ ^ 2) - 1 / (2 * β ^ 2) := by
    rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hmul : t * γ ^ 2 < β ^ 2 := by
      rw [div_pow] at ht_lt
      exact (lt_div_iff₀ (sq_pos_of_pos hγ)).mp ht_lt
    nlinarith
  refine ⟨hL_pos, ?_⟩
  have hmain := glassoObj_sub_pistaStep_ge_of_mem_loewnerBox S hα hβ ht hA hA'
  have hApd : A.PosDef := posDef_of_mem_loewnerBox hβ hA
  have hnorm_eq : ‖A - (A + freeMask S A α ⊙ pistaExactDir S A α t)‖ =
      ‖freeMask S A α ⊙ pistaExactDir S A α t‖ := by
    rw [sub_add_cancel_left, norm_neg]
  rw [hnorm_eq]
  have hmask : ‖freeMask S A α ⊙ pistaExactDir S A α t‖ ^ 2 ≤ ‖pistaExactDir S A α t‖ ^ 2 :=
    (frobenius_sq_pistaExactDir_le hApd hα ht).1
  exact (mul_le_mul_of_nonneg_left hmask hL_pos.le).trans hmain

/-- Enlarged-box sufficient decrease: if `0 < α`, `0 < β ≤ γ`, `0 < t < (β / (2 * γ)) ^ 2`,
`A ∈ loewnerBox β γ`, and `A' = A + M_A ⊙ D_t^* ∈ loewnerBox (β / 2) (2 * γ)`, then
`1 / (2 * t * γ ^ 2) - 2 / β ^ 2 > 0` and
`(1 / (2 * t * γ ^ 2) - 2 / β ^ 2) * ‖D_t^*‖_F^2 ≤ F(A) - F(A')`. -/
theorem glassoObj_sub_pistaStep_ge_of_enlarged_loewnerBox (S : Matrix n n ℝ)
    {α β γ t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβγ : β ≤ γ) (ht : 0 < t)
    (ht_lt : t < (β / (2 * γ)) ^ 2) {A : Matrix n n ℝ} (hA : A ∈ loewnerBox β γ)
    (hA' : A + freeMask S A α ⊙ pistaExactDir S A α t ∈ loewnerBox (β / 2) (2 * γ)) :
    0 < 1 / (2 * t * γ ^ 2) - 2 / β ^ 2 ∧
      (1 / (2 * t * γ ^ 2) - 2 / β ^ 2) * ‖pistaExactDir S A α t‖ ^ 2 ≤
        glassoObj S α A - glassoObj S α (A + freeMask S A α ⊙ pistaExactDir S A α t) := by
  have hγ : 0 < γ := lt_of_lt_of_le hβ hβγ
  have hL_pos : 0 < 1 / (2 * t * γ ^ 2) - 2 / β ^ 2 := by
    rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hmul : t * (2 * γ) ^ 2 < β ^ 2 := by
      rw [div_pow] at ht_lt
      exact (lt_div_iff₀ (sq_pos_of_pos (by positivity : (0 : ℝ) < 2 * γ))).mp ht_lt
    nlinarith
  refine ⟨hL_pos, ?_⟩
  have hA_enlarged : A ∈ loewnerBox (β / 2) (2 * γ) := by
    obtain ⟨hlo, hhi⟩ := mem_loewnerBox_iff.mp hA
    rw [mem_loewnerBox_iff]
    refine ⟨?_, ?_⟩
    · refine le_trans ?_ hlo
      rw [Matrix.le_iff, ← sub_smul]
      exact PosSemidef.one.smul (by linarith)
    · refine hhi.trans ?_
      rw [Matrix.le_iff, ← sub_smul]
      exact PosSemidef.one.smul (by linarith)
  set D := pistaExactDir S A α t
  set E := freeMask S A α ⊙ D
  have hApd : A.PosDef := posDef_of_mem_loewnerBox hβ hA
  have hlip := glassoSmooth_le_quadratic_on_loewnerBox S (half_pos hβ) hA_enlarged hA'
  have hsub : A + E - A = E := add_sub_cancel_left A E
  rw [hsub, real_inner_self_eq_norm_sq] at hlip
  have hdesc := precondDirObj_descent_lower_bound S hApd hα ht
  have hquad := (inner_inv_sandwich_bounds_of_mem_loewnerBox hβ hA D).1
  have hmask : ‖E‖ ^ 2 ≤ ‖D‖ ^ 2 := (frobenius_sq_pistaExactDir_le hApd hα ht).1
  have hconst_eq : 1 / (2 * (β / 2) ^ 2) = 2 / β ^ 2 := by field_simp
  rw [hconst_eq] at hlip
  have hquad_mul : (1 / (2 * t * γ ^ 2)) * ‖D‖ ^ 2 ≤
      (1 / (2 * t)) * ⟪D, A⁻¹ * D * A⁻¹⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hquad (by positivity : (0 : ℝ) ≤ 1 / (2 * t))
    have hring : (1 / (2 * t)) * (γ⁻¹ ^ 2 * ‖D‖ ^ 2) = (1 / (2 * t * γ ^ 2)) * ‖D‖ ^ 2 := by
      ring
    linarith
  have hmask_mul : (2 / β ^ 2) * ‖E‖ ^ 2 ≤ (2 / β ^ 2) * ‖D‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hmask (by positivity)
  rw [glassoObj_def, glassoObj_def]
  linarith

end SufficientDecrease

end Papers.arxiv_2205_10027
