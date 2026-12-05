module

/-
Source paper attribution (adapted work):
- Title: The perturbation bound of the extended vertical linear complementarity problem
- Authors: Shiliang Wu, Wen Li, Hehui Wang
- Source: https://arxiv.org/abs/2210.01268 (arXiv:2210.01268v1)
- Copyright: Copyright © 2022 Shiliang Wu, Wen Li, Hehui Wang. Retained by the authors.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer: Provided without warranty under CC BY 4.0 Section 5.
- Modification notice: AI-generated Lean 4 formalization adapted from the arXiv preprint.
- Non-endorsement: The authors and licensors do not endorse this adaptation.
-/

public import Papers.arxiv_2210_01268.AlphaEstimation
public import Papers.arxiv_2210_01268.SDDEstimation

/-!
# Numerical Examples and Perturbation Scaling Bounds (Section 5)

This module formalizes the random perturbation scaling inequalities and the three numerical
benchmark examples from Section 5 of Wu, Li, and Wang (`arXiv:2210.01268v1`):

* `Papers.arxiv_2210_01268.perturbation_matLpNorm_top_le`,
  `Papers.arxiv_2210_01268.perturbation_vecLpNorm_top_le`,
  `Papers.arxiv_2210_01268.perturbation_entrywise_abs_le`,
  `Papers.arxiv_2210_01268.normalized_perturbation_matLpNorm_top_le`, and
  `Papers.arxiv_2210_01268.normalized_perturbation_vecLpNorm_top_le`:
  $\ell_\infty$ operator-norm and entrywise scaling bounds for random perturbations of
  $\mathrm{EVLCP}(\mathbf{M}, \mathbf{q})$.
* `Papers.arxiv_2210_01268.example_5_1_verification`: Example 5.1 ($2 \times 2$ EVLCP from Qi and
  Liao / Ebiefung), verifying that $M_0$ and $M_1$ are $H_+$-matrices ($M_1$ is not strictly row
  diagonally dominant), $x = (9/4, 2)^T$ is a solution,
  $W = \max_{0 \le i \le 1} \{\Lambda_i^{-1} |C_i|\} =
  \begin{bmatrix} 0 & 1 \\ 4/5 & 0 \end{bmatrix}$
  has $\rho(W) < 1$ (so $\mathbf{M}$ has the row $\mathcal{W}$-property by Lemma 3.3), and
  computing $\gamma_0$, $\gamma_1$, $\|\gamma_0\|_\infty = 8/3$, and $\|\gamma_1\|_\infty = 15/4$.
* `Papers.arxiv_2210_01268.example_5_2_verification`: Example 5.2 ($3 \times 3$ EVLCP from Zhang,
  Chen, and Xiu), verifying that $M_0$ and $M_1$ are strictly row diagonally dominant with positive
  diagonals and $\delta_0 = \delta_1 = 4$, $x = (1, 1, 1)^T$ is a solution, while
  $\rho(\max_{0 \le i \le 1} \{\Lambda_i^{-1} |C_i|\}) = 3/2 > 1$.
* `Papers.arxiv_2210_01268.example_5_3_verification`: Example 5.3 (2D Hamilton–Jacobi–Bellman
  central finite-difference discretization on $(0, 2) \times (0, 1)$), proving for arbitrary grid
  dimensions $(n_x + 1) \times (n_y + 1)$ that $M_0$ and $M_1$ are strictly row diagonally dominant
  nonsingular $M$-matrices (hence $H_+$-matrices) with row-dominance margins $\ge 20$ and $\ge 10$
  and computable perturbation bounds $\delta_0 \le 1/20$ and $\delta_1 \le 1/10$.
-/

public section

namespace Papers.arxiv_2210_01268

open Matrix
open scoped ENNReal NNReal BigOperators

/-! ### Section 5 Preliminaries: Perturbation Scaling Inequalities -/

section PerturbationScaling

variable {ι : Type*} [Fintype ι]

/-- For a matrix perturbation $\tilde{M}_i = M_i + \eta \Delta M_i$ with $\eta \ge 0$ and
$(\Delta M_i)_{st} \in [0, 1]$, the $\ell_\infty$ operator norm satisfies
$\|\tilde{M}_i - M_i\|_\infty \le |\iota| \eta$. -/
theorem perturbation_matLpNorm_top_le {k : ℕ}
    (M ΔM : Fin (k + 1) → Matrix ι ι ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hΔM : ∀ i s t, ΔM i s t ∈ Set.Icc (0 : ℝ) 1) (i : Fin (k + 1)) :
    matLpNorm ⊤ ((M i + η • ΔM i) - M i) ≤ (Fintype.card ι : ℝ) * η := by
  rw [add_sub_cancel_left, matLpNorm_smul, abs_of_nonneg hη, mul_comm (Fintype.card ι : ℝ) η]
  refine mul_le_mul_of_nonneg_left ?_ hη
  rw [matLpNorm_top_eq_linftyOpNorm, Matrix.linftyOpNorm_def]
  have hsup : (Finset.univ.sup fun s : ι ↦ ∑ t : ι, ‖ΔM i s t‖₊) ≤ (Fintype.card ι : ℝ≥0) := by
    refine Finset.sup_le fun s _ ↦ ?_
    calc
      ∑ t : ι, ‖ΔM i s t‖₊ ≤ ∑ _t : ι, (1 : ℝ≥0) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs,
          abs_of_nonneg (hΔM i s t).1]
        exact (hΔM i s t).2
      _ = (Fintype.card ι : ℝ≥0) := by simp
  exact_mod_cast hsup

/-- For a vector perturbation $\tilde{q}_i = q_i + \eta \Delta q_i$ with $\eta \ge 0$ and
$(\Delta q_i)_s \in [0, 1]$, the $\ell_\infty$ norm satisfies
$\|\tilde{q}_i - q_i\|_\infty \le \eta$. -/
theorem perturbation_vecLpNorm_top_le {k : ℕ}
    (q Δq : Fin (k + 1) → (ι → ℝ)) (η : ℝ) (hη : 0 ≤ η)
    (hΔq : ∀ i s, Δq i s ∈ Set.Icc (0 : ℝ) 1) (i : Fin (k + 1)) :
    vecLpNorm ⊤ ((q i + η • Δq i) - q i) ≤ η := by
  rw [add_sub_cancel_left, vecLpNorm_smul, abs_of_nonneg hη, vecLpNorm_top]
  have hnorm : ‖Δq i‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro s
    rw [Real.norm_eq_abs, abs_of_nonneg (hΔq i s).1]
    exact (hΔq i s).2
  nlinarith

omit [Fintype ι] in
/-- Entrywise perturbation bounds $|\tilde{M}_i - M_i| \le \eta |M_i|$ and
$|\tilde{q}_i - q_i| \le \eta |(-q_i)_+|$ when $(\Delta M_i)_{st}, (\Delta q_i)_s \in [0, 1]$ and
the baseline entries satisfy $|(M_i)_{st}| \ge 1$ and $|((-q_i)_+)_s| \ge 1$. -/
theorem perturbation_entrywise_abs_le {k : ℕ}
    (M ΔM : Fin (k + 1) → Matrix ι ι ℝ) (q Δq : Fin (k + 1) → (ι → ℝ))
    (η : ℝ) (hη : 0 ≤ η)
    (hΔM : ∀ i s t, ΔM i s t ∈ Set.Icc (0 : ℝ) 1)
    (hΔq : ∀ i s, Δq i s ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin (k + 1))
    (hM : ∀ s t, 1 ≤ |M i s t|)
    (hq : ∀ s, 1 ≤ |vecPosPart (-q i) s|) :
    (∀ s t, |((M i + η • ΔM i) - M i) s t| ≤ η * |M i s t|) ∧
      ∀ s, |((q i + η • Δq i) - q i) s| ≤ η * |vecPosPart (-q i) s| := by
  rw [add_sub_cancel_left, add_sub_cancel_left]
  refine ⟨fun s t ↦ ?_, fun s ↦ ?_⟩
  · rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hη,
      abs_of_nonneg (hΔM i s t).1]
    exact mul_le_mul_of_nonneg_left ((hΔM i s t).2.trans (hM s t)) hη
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hη,
      abs_of_nonneg (hΔq i s).1]
    exact mul_le_mul_of_nonneg_left ((hΔq i s).2.trans (hq s)) hη

/-- Normalized random matrix perturbation bound (`Perturbation_bounds_of_EVLCP.tex:1150-1159`):
for $\Delta M_i = \frac{\epsilon \|M_i\|_\infty}{\|S_i\|_\infty} S_i$ with $\epsilon \ge 0$,
$\|\Delta M_i\|_\infty \le \epsilon \|M_i\|_\infty$. -/
theorem normalized_perturbation_matLpNorm_top_le
    (M S : Matrix ι ι ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    matLpNorm ⊤ ((ε * matLpNorm ⊤ M / matLpNorm ⊤ S) • S) ≤ ε * matLpNorm ⊤ M := by
  rw [matLpNorm_smul]
  have hM : 0 ≤ matLpNorm ⊤ M := matLpNorm_nonneg ⊤ M
  have hS : 0 ≤ matLpNorm ⊤ S := matLpNorm_nonneg ⊤ S
  rcases eq_or_lt_of_le hS with hS0 | hS_pos
  · rw [← hS0, div_zero, abs_zero, zero_mul]
    exact mul_nonneg hε hM
  · rw [abs_of_nonneg (div_nonneg (mul_nonneg hε hM) hS_pos.le),
      div_mul_cancel₀ _ hS_pos.ne']

/-- Normalized random vector perturbation bound (`Perturbation_bounds_of_EVLCP.tex:1150-1159`):
for $\Delta q_i = \frac{\epsilon \|q_i\|_\infty}{\|t_i\|_\infty} t_i$ with $\epsilon \ge 0$,
$\|\Delta q_i\|_\infty \le \epsilon \|q_i\|_\infty$. -/
theorem normalized_perturbation_vecLpNorm_top_le
    (q t : ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    vecLpNorm ⊤ ((ε * vecLpNorm ⊤ q / vecLpNorm ⊤ t) • t) ≤ ε * vecLpNorm ⊤ q := by
  rw [vecLpNorm_smul]
  have hq : 0 ≤ vecLpNorm ⊤ q := vecLpNorm_nonneg ⊤ q
  have ht : 0 ≤ vecLpNorm ⊤ t := vecLpNorm_nonneg ⊤ t
  rcases eq_or_lt_of_le ht with ht0 | ht_pos
  · rw [← ht0, div_zero, abs_zero, zero_mul]
    exact mul_nonneg hε hq
  · rw [abs_of_nonneg (div_nonneg (mul_nonneg hε hq) ht_pos.le),
      div_mul_cancel₀ _ ht_pos.ne']

end PerturbationScaling

/-! ### Section 5.1: Example 5.1 -/

section Example51

/-- The first $2 \times 2$ matrix $M_0 = \begin{bmatrix} 3 & -2 \\ -4 & 5 \end{bmatrix}$ of
Example 5.1 (`Perturbation_bounds_of_EVLCP.tex:1166-1173`). -/
def example51M0 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![3, -2; -4, 5]

theorem example51M0_def : example51M0 = !![(3 : ℝ), -2; -4, 5] := by rfl

/-- The second $2 \times 2$ matrix $M_1 = \begin{bmatrix} 4 & -4 \\ -1 & 2 \end{bmatrix}$ of
Example 5.1 (`Perturbation_bounds_of_EVLCP.tex:1166-1173`). -/
def example51M1 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![4, -4; -1, 2]

theorem example51M1_def : example51M1 = !![(4 : ℝ), -4; -1, 2] := by rfl

/-- The block matrix $\mathbf{M} = (M_0, M_1)$ of Example 5.1. -/
def example51M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![example51M0, example51M1]

theorem example51M_def : example51M = ![example51M0, example51M1] := by rfl

/-- The constant vector tuple $\mathbf{q} = (q_0, q_1)$ with $q_0 = q_1 = (-1, -1)^T$ of
Example 5.1. -/
def example51Q : Fin 2 → (Fin 2 → ℝ) :=
  fun _ ↦ ![-1, -1]

theorem example51Q_def : example51Q = fun _ ↦ ![(-1 : ℝ), -1] := by rfl

/-- The exact solution $x = (9/4, 2)^T = (2.25, 2)^T$ of Example 5.1
(`Perturbation_bounds_of_EVLCP.tex:1177`). -/
noncomputable def example51Sol : Fin 2 → ℝ :=
  ![9 / 4, 2]

theorem example51Sol_def : example51Sol = ![(9 / 4 : ℝ), 2] := by rfl

private lemma example51_diag_pos (i : Fin 2) (s : Fin 2) : 0 < example51M i s s := by
  fin_cases i <;> fin_cases s <;> norm_num [example51M_def, example51M0_def, example51M1_def]

private lemma example51_maxNormalizedOffDiag :
    maxNormalizedOffDiag example51M = !![0, 1; 4 / 5, 0] := by
  ext s t
  fin_cases s <;> fin_cases t
  · simp
  · rw [maxNormalizedOffDiag_apply_ne example51_diag_pos (by decide)]
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := rfl
    norm_num [huniv, example51M_def, example51M0_def, example51M1_def]
  · rw [maxNormalizedOffDiag_apply_ne example51_diag_pos (by decide)]
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := rfl
    norm_num [huniv, example51M_def, example51M0_def, example51M1_def]
  · simp

private lemma example51_inv_one_sub_maxNormalizedOffDiag :
    (1 - maxNormalizedOffDiag example51M)⁻¹ = !![5, 5; 4, 5] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [example51_maxNormalizedOffDiag]
  ext s t
  fin_cases s <;> fin_cases t <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply]

private lemma example51_gammaMatrix_zero :
    gammaMatrix example51M 0 = !![5 / 3, 1; 4 / 3, 1] := by
  rw [gammaMatrix_def, example51_inv_one_sub_maxNormalizedOffDiag,
    inv_diagPart_eq_diagonal_inv (fun s ↦ (example51_diag_pos 0 s).ne')]
  ext s t
  fin_cases s <;> fin_cases t <;>
    norm_num [Matrix.mul_diagonal, example51M_def, example51M0_def]

private lemma example51_gammaMatrix_one :
    gammaMatrix example51M 1 = !![5 / 4, 5 / 2; 1, 5 / 2] := by
  rw [gammaMatrix_def, example51_inv_one_sub_maxNormalizedOffDiag,
    inv_diagPart_eq_diagonal_inv (fun s ↦ (example51_diag_pos 1 s).ne')]
  ext s t
  fin_cases s <;> fin_cases t <;>
    norm_num [Matrix.mul_diagonal, example51M_def, example51M1_def]

/-- **Verification of Example 5.1** (`Perturbation_bounds_of_EVLCP.tex:1162-1222`):
1. $M_0$ and $M_1$ are $H_+$-matrices, while $M_1$ is not strictly row diagonally dominant;
2. $x = (9/4, 2)^T$ solves $\mathrm{EVLCP}(\mathbf{M}, \mathbf{q})$;
3. $W = \max_{0 \le i \le 1} \{\Lambda_i^{-1} |C_i|\} =
   \begin{bmatrix} 0 & 1 \\ 4/5 & 0 \end{bmatrix}$;
4. $\rho(W) < 1$ and $\mathbf{M}$ has the row $\mathcal{W}$-property;
5. $\gamma_0 = \begin{bmatrix} 5/3 & 1 \\ 4/3 & 1 \end{bmatrix}$ and
   $\gamma_1 = \begin{bmatrix} 5/4 & 5/2 \\ 1 & 5/2 \end{bmatrix}$;
6. $\|\gamma_0\|_\infty = 8/3$, $\|\gamma_1\|_\infty = 15/4$,
   $(\alpha_0(\mathbf{M}))_\infty \le 8/3$, and $(\alpha_1(\mathbf{M}))_\infty \le 15/4$. -/
theorem example_5_1_verification :
    IsHPlusMatrix example51M0 ∧ IsHPlusMatrix example51M1 ∧
      ¬ example51M1.IsStrictlyRowDiagDominant ∧
      IsEVLCPSolution example51M example51Q example51Sol ∧
      maxNormalizedOffDiag example51M = !![0, 1; 4 / 5, 0] ∧
      perronRoot (maxNormalizedOffDiag example51M) < 1 ∧
      HasRowWProperty example51M ∧
      gammaMatrix example51M 0 = !![5 / 3, 1; 4 / 3, 1] ∧
      gammaMatrix example51M 1 = !![5 / 4, 5 / 2; 1, 5 / 2] ∧
      matLpNorm ⊤ (gammaMatrix example51M 0) = 8 / 3 ∧
      matLpNorm ⊤ (gammaMatrix example51M 1) = 15 / 4 ∧
      alphaInftyConst example51M 0 ≤ 8 / 3 ∧
      alphaInftyConst example51M 1 ≤ 15 / 4 := by
  have hhp0 : IsHPlusMatrix example51M0 := by
    rw [isHPlusMatrix_iff, Matrix.isHMatrix_finTwo_iff]
    refine ⟨⟨by norm_num [example51M0_def], by norm_num [example51M0_def]⟩,
      example51_diag_pos 0⟩
  have hhp1 : IsHPlusMatrix example51M1 := by
    rw [isHPlusMatrix_iff, Matrix.isHMatrix_finTwo_iff]
    refine ⟨⟨by norm_num [example51M1_def], by norm_num [example51M1_def]⟩,
      example51_diag_pos 1⟩
  have hnot_sdd1 : ¬ example51M1.IsStrictlyRowDiagDominant := fun h ↦ by
    have h0 := (Matrix.isStrictlyRowDiagDominant_iff_comparisonMatrix_mulVec_pos.mp h) 0
    norm_num [mulVec, dotProduct, Fin.sum_univ_two, example51M1_def] at h0
  have hsol : IsEVLCPSolution example51M example51Q example51Sol := by
    rw [isEVLCPSolution_iff]
    refine ⟨fun i s ↦ ?_, fun s ↦ ?_⟩
    · fin_cases i <;> fin_cases s <;>
        norm_num [mulVec, dotProduct, Fin.sum_univ_two, example51M_def,
          example51M0_def, example51M1_def, example51Q_def, example51Sol_def]
    · fin_cases s
      · exact ⟨1, by
          norm_num [mulVec, dotProduct, Fin.sum_univ_two, example51M_def,
            example51M1_def, example51Q_def, example51Sol_def]⟩
      · exact ⟨0, by
          norm_num [mulVec, dotProduct, Fin.sum_univ_two, example51M_def,
            example51M0_def, example51Q_def, example51Sol_def]⟩
  have hρ : perronRoot (maxNormalizedOffDiag example51M) < 1 := by
    refine Matrix.perronRoot_lt_of_exists_pos_mulVec_lt
      (maxNormalizedOffDiag_isEntrywiseNonneg example51_diag_pos)
      zero_lt_one (w := ![(10 : ℝ), 9])
      (fun s ↦ by fin_cases s <;> norm_num)
      (fun s ↦ ?_)
    rw [example51_maxNormalizedOffDiag]
    fin_cases s <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]
  have hW : HasRowWProperty example51M := lemma_3_3 example51_diag_pos hρ
  have hnorm0 : matLpNorm ⊤ (gammaMatrix example51M 0) = 8 / 3 := by
    rw [matLpNorm_top_eq_linftyOpNorm, Matrix.linftyOpNorm_def, example51_gammaMatrix_zero]
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := rfl
    rw [huniv, Finset.sup_insert, Finset.sup_singleton]
    push_cast
    simp only [Real.norm_eq_abs]
    norm_num
  have hnorm1 : matLpNorm ⊤ (gammaMatrix example51M 1) = 15 / 4 := by
    rw [matLpNorm_top_eq_linftyOpNorm, Matrix.linftyOpNorm_def, example51_gammaMatrix_one]
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := rfl
    rw [huniv, Finset.sup_insert, Finset.sup_singleton]
    push_cast
    simp only [Real.norm_eq_abs]
    norm_num
  have halpha0 : alphaInftyConst example51M 0 ≤ 8 / 3 :=
    (theorem_3_4_infty example51_diag_pos hρ 0).trans_eq hnorm0
  have halpha1 : alphaInftyConst example51M 1 ≤ 15 / 4 :=
    (theorem_3_4_infty example51_diag_pos hρ 1).trans_eq hnorm1
  exact ⟨hhp0, hhp1, hnot_sdd1, hsol, example51_maxNormalizedOffDiag, hρ, hW,
    example51_gammaMatrix_zero, example51_gammaMatrix_one, hnorm0, hnorm1, halpha0, halpha1⟩

end Example51

/-! ### Section 5.2: Example 5.2 -/

section Example52

/-- The first $3 \times 3$ matrix
$M_0 = \begin{bmatrix} 1 & 3/4 & 0 \\ 3/4 & 1 & 0 \\ 0 & 3/4 & 1 \end{bmatrix}$ of Example 5.2
(`Perturbation_bounds_of_EVLCP.tex:1228-1238`). -/
noncomputable def example52M0 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 3 / 4, 0;
     3 / 4, 1, 0;
     0, 3 / 4, 1]

theorem example52M0_def :
    example52M0 = !![(1 : ℝ), 3 / 4, 0; 3 / 4, 1, 0; 0, 3 / 4, 1] := by rfl

/-- The second $3 \times 3$ matrix
$M_1 = \begin{bmatrix} 1 & 0 & 3/4 \\ 0 & 1 & 3/4 \\ 3/4 & 0 & 1 \end{bmatrix}$ of Example 5.2
(`Perturbation_bounds_of_EVLCP.tex:1228-1238`). -/
noncomputable def example52M1 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 3 / 4;
     0, 1, 3 / 4;
     3 / 4, 0, 1]

theorem example52M1_def :
    example52M1 = !![(1 : ℝ), 0, 3 / 4; 0, 1, 3 / 4; 3 / 4, 0, 1] := by rfl

/-- The block matrix $\mathbf{M} = (M_0, M_1)$ of Example 5.2. -/
noncomputable def example52M : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![example52M0, example52M1]

theorem example52M_def : example52M = ![example52M0, example52M1] := by rfl

/-- The constant vector tuple $\mathbf{q} = (q_0, q_1)$ with
$q_0 = q_1 = (-7/4, -7/4, -7/4)^T$ of Example 5.2
(`Perturbation_bounds_of_EVLCP.tex:1241-1243`). -/
noncomputable def example52Q : Fin 2 → (Fin 3 → ℝ) :=
  fun _ ↦ ![-7 / 4, -7 / 4, -7 / 4]

theorem example52Q_def :
    example52Q = fun _ ↦ ![(-7 / 4 : ℝ), -7 / 4, -7 / 4] := by rfl

/-- The exact solution $x = (1, 1, 1)^T$ of Example 5.2
(`Perturbation_bounds_of_EVLCP.tex:1242-1243`). -/
def example52Sol : Fin 3 → ℝ :=
  ![1, 1, 1]

theorem example52Sol_def : example52Sol = ![(1 : ℝ), 1, 1] := by rfl

private lemma example52_diag_pos (i : Fin 2) (s : Fin 3) : 0 < example52M i s s := by
  fin_cases i <;> fin_cases s <;> norm_num [example52M_def, example52M0_def, example52M1_def]

private lemma example52_comparison_mulVec_ones (i : Fin 2) (s : Fin 3) :
    ((example52M i).comparisonMatrix *ᵥ onesVec (Fin 3)) s = 1 / 4 := by
  fin_cases i <;> fin_cases s <;>
    norm_num [mulVec, dotProduct, Fin.sum_univ_three, onesVec_apply,
      example52M_def, example52M0_def, example52M1_def]

private lemma example52_maxNormalizedOffDiag :
    maxNormalizedOffDiag example52M =
      !![(0 : ℝ), 3 / 4, 3 / 4;
         3 / 4, 0, 3 / 4;
         3 / 4, 3 / 4, 0] := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := rfl
  ext s t
  fin_cases s <;> fin_cases t
  · simp
  · rw [maxNormalizedOffDiag_apply_ne example52_diag_pos (by decide)]
    norm_num [huniv, example52M_def, example52M0_def, example52M1_def]
  · rw [maxNormalizedOffDiag_apply_ne example52_diag_pos (by decide)]
    norm_num [huniv, example52M_def, example52M0_def, example52M1_def]
  · rw [maxNormalizedOffDiag_apply_ne example52_diag_pos (by decide)]
    norm_num [huniv, example52M_def, example52M0_def, example52M1_def]
  · simp
  · rw [maxNormalizedOffDiag_apply_ne example52_diag_pos (by decide)]
    norm_num [huniv, example52M_def, example52M0_def, example52M1_def]
  · rw [maxNormalizedOffDiag_apply_ne example52_diag_pos (by decide)]
    norm_num [huniv, example52M_def, example52M0_def, example52M1_def]
  · rw [maxNormalizedOffDiag_apply_ne example52_diag_pos (by decide)]
    norm_num [huniv, example52M_def, example52M0_def, example52M1_def]
  · simp

/-- **Verification of Example 5.2** (`Perturbation_bounds_of_EVLCP.tex:1226-1279`):
1. $M_0$ and $M_1$ are strictly row diagonally dominant with positive diagonal entries;
2. $x = (1, 1, 1)^T$ solves $\mathrm{EVLCP}(\mathbf{M}, \mathbf{q})$;
3. $\delta_0 = 4$ and $\delta_1 = 4$;
4. $W = \max_{0 \le i \le 1} \{\Lambda_i^{-1} |C_i|\}$ has $0$ on the diagonal and $3/4$ on every
   off-diagonal entry, and $\rho(W) = 3/2 > 1$ (so Case 1 does not apply while Case 2 applies). -/
theorem example_5_2_verification :
    example52M0.IsStrictlyRowDiagDominant ∧ example52M1.IsStrictlyRowDiagDominant ∧
      (∀ i s, 0 < example52M i s s) ∧
      IsEVLCPSolution example52M example52Q example52Sol ∧
      deltaConst example52M 0 = 4 ∧ deltaConst example52M 1 = 4 ∧
      maxNormalizedOffDiag example52M =
        !![(0 : ℝ), 3 / 4, 3 / 4; 3 / 4, 0, 3 / 4; 3 / 4, 3 / 4, 0] ∧
      perronRoot (maxNormalizedOffDiag example52M) = 3 / 2 ∧
      1 < perronRoot (maxNormalizedOffDiag example52M) := by
  have hsdd0 : example52M0.IsStrictlyRowDiagDominant := by
    rw [Matrix.isStrictlyRowDiagDominant_iff_comparisonMatrix_mulVec_pos, ← onesVec_def]
    intro s
    have h := example52_comparison_mulVec_ones 0 s
    rw [example52M_def] at h
    simpa using (show (0 : ℝ) < 1 / 4 by norm_num).trans_eq h.symm
  have hsdd1 : example52M1.IsStrictlyRowDiagDominant := by
    rw [Matrix.isStrictlyRowDiagDominant_iff_comparisonMatrix_mulVec_pos, ← onesVec_def]
    intro s
    have h := example52_comparison_mulVec_ones 1 s
    rw [example52M_def] at h
    simpa using (show (0 : ℝ) < 1 / 4 by norm_num).trans_eq h.symm
  have hsol : IsEVLCPSolution example52M example52Q example52Sol := by
    rw [isEVLCPSolution_iff]
    refine ⟨fun i s ↦ ?_, fun s ↦ ⟨0, ?_⟩⟩
    · fin_cases i <;> fin_cases s <;>
        norm_num [mulVec, dotProduct, Fin.sum_univ_three, example52M_def,
          example52M0_def, example52M1_def, example52Q_def, example52Sol_def]
    · fin_cases s <;>
        norm_num [mulVec, dotProduct, Fin.sum_univ_three, example52M_def,
          example52M0_def, example52Q_def, example52Sol_def]
  have hdelta : ∀ i : Fin 2, deltaConst example52M i = 4 := fun i ↦ by
    rw [deltaConst_def]
    have hinf : Finset.univ.inf' Finset.univ_nonempty
        (fun s ↦ ((example52M i).comparisonMatrix *ᵥ onesVec (Fin 3)) s) = 1 / 4 := by
      simp_rw [example52_comparison_mulVec_ones i]
      exact Finset.inf'_const Finset.univ_nonempty (1 / 4 : ℝ)
    rw [hinf]
    norm_num
  have hρ_eq : perronRoot (maxNormalizedOffDiag example52M) = 3 / 2 := by
    have hnn := maxNormalizedOffDiag_isEntrywiseNonneg example52_diag_pos
    have heig : maxNormalizedOffDiag example52M *ᵥ onesVec (Fin 3) =
        (3 / 2 : ℝ) • onesVec (Fin 3) := by
      rw [example52_maxNormalizedOffDiag]
      ext s
      fin_cases s <;> norm_num [mulVec, dotProduct, Fin.sum_univ_three, onesVec_apply]
    rw [Matrix.perronRoot_def,
      Matrix.spectralRadius_eq_of_mulVec_eq_smul (fun s t ↦ hnn s t)
        (fun s ↦ by rw [onesVec_apply]; exact zero_lt_one) heig,
      ENNReal.toReal_ofReal (by norm_num)]
  exact ⟨hsdd0, hsdd1, example52_diag_pos, hsol, hdelta 0, hdelta 1,
    example52_maxNormalizedOffDiag, hρ_eq, by linarith⟩

end Example52

/-! ### Section 5.3: Example 5.3 (2D Hamilton–Jacobi–Bellman Discretization) -/

section Example53

/-- Horizontal mesh step size $h_x = \frac{2}{n_x + 2}$ on $(0, 2)$. -/
noncomputable def example53Hx (nx : ℕ) : ℝ :=
  2 / (nx + 2 : ℝ)

theorem example53Hx_def (nx : ℕ) : example53Hx nx = 2 / (nx + 2 : ℝ) := by rfl

theorem example53Hx_pos (nx : ℕ) : 0 < example53Hx nx := by
  rw [example53Hx_def]
  positivity

/-- Vertical mesh step size $h_y = \frac{1}{n_y + 2}$ on $(0, 1)$. -/
noncomputable def example53Hy (ny : ℕ) : ℝ :=
  1 / (ny + 2 : ℝ)

theorem example53Hy_def (ny : ℕ) : example53Hy ny = 1 / (ny + 2 : ℝ) := by rfl

theorem example53Hy_pos (ny : ℕ) : 0 < example53Hy ny := by
  rw [example53Hy_def]
  positivity

/-- The 2D central finite-difference discretization matrix of the elliptic operator
$-(a_1 u_{xx} + a_2 u_{yy} - b u)$ on an $(n_x + 1) \times (n_y + 1)$ interior grid of
$\Gamma = (0, 2) \times (0, 1)$ with homogeneous Dirichlet boundary conditions
(`Perturbation_bounds_of_EVLCP.tex:1284-1307`). -/
noncomputable def example53HJBMatrix (nx ny : ℕ) (a1 a2 b : ℝ) :
    Matrix (Fin (nx + 1) × Fin (ny + 1)) (Fin (nx + 1) × Fin (ny + 1)) ℝ :=
  let hx := example53Hx nx
  let hy := example53Hy ny
  Matrix.of fun i j ↦
    if i = j then
      2 * a1 / hx ^ 2 + 2 * a2 / hy ^ 2 + b
    else if (i.1.val + 1 = j.1.val ∨ j.1.val + 1 = i.1.val) ∧ i.2 = j.2 then
      -a1 / hx ^ 2
    else if i.1 = j.1 ∧ (i.2.val + 1 = j.2.val ∨ j.2.val + 1 = i.2.val) then
      -a2 / hy ^ 2
    else
      0

theorem example53HJBMatrix_apply (nx ny : ℕ) (a1 a2 b : ℝ)
    (i j : Fin (nx + 1) × Fin (ny + 1)) :
    example53HJBMatrix nx ny a1 a2 b i j =
      if i = j then
        2 * a1 / (example53Hx nx) ^ 2 + 2 * a2 / (example53Hy ny) ^ 2 + b
      else if (i.1.val + 1 = j.1.val ∨ j.1.val + 1 = i.1.val) ∧ i.2 = j.2 then
        -a1 / (example53Hx nx) ^ 2
      else if i.1 = j.1 ∧ (i.2.val + 1 = j.2.val ∨ j.2.val + 1 = i.2.val) then
        -a2 / (example53Hy ny) ^ 2
      else
        0 := by rfl

/-- The two-matrix block family $\mathbf{M} = (M_0, M_1)$ for Example 5.3 with parameters
$(0.002, 0.001, 20)$ for $L_0$ and $(0.001, 0.001, 10)$ for $L_1$
(`Perturbation_bounds_of_EVLCP.tex:1297-1305`). -/
noncomputable def example53M (nx ny : ℕ) :
    Fin 2 → Matrix (Fin (nx + 1) × Fin (ny + 1)) (Fin (nx + 1) × Fin (ny + 1)) ℝ :=
  ![example53HJBMatrix nx ny (2 / 1000) (1 / 1000) 20,
    example53HJBMatrix nx ny (1 / 1000) (1 / 1000) 10]

theorem example53M_def (nx ny : ℕ) :
    example53M nx ny =
      ![example53HJBMatrix nx ny (2 / 1000) (1 / 1000) 20,
        example53HJBMatrix nx ny (1 / 1000) (1 / 1000) 10] := by rfl

private lemma sum_fin_ite_val_eq_le {m : ℕ} (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ j : Fin m, (if k = j.val then c else 0) ≤ c := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun j : Fin m ↦ k = j.val).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun u hu v hv ↦ Fin.ext ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    omega
  have hcard_r : ((Finset.univ.filter fun j : Fin m ↦ k = j.val).card : ℝ) ≤ 1 := by
    exact_mod_cast hcard
  nlinarith

private lemma sum_fin_adj_le {m : ℕ} (i : Fin m) {c : ℝ} (hc : 0 ≤ c) :
    ∑ j : Fin m, (if i.val + 1 = j.val ∨ j.val + 1 = i.val then c else 0) ≤ 2 * c := by
  have hpoint : ∀ j : Fin m,
      (if i.val + 1 = j.val ∨ j.val + 1 = i.val then c else 0) ≤
        (if i.val + 1 = j.val then c else 0) + (if i.val - 1 = j.val then c else 0) := by
    intro j
    by_cases h1 : i.val + 1 = j.val
    · simp only [h1, true_or, ↓reduceIte, le_add_iff_nonneg_right]
      split_ifs <;> linarith
    · by_cases h2 : j.val + 1 = i.val
      · have h2' : i.val - 1 = j.val := by omega
        simp [h1, h2, h2']
      · by_cases h3 : i.val - 1 = j.val <;> simp [h1, h2, h3, hc]
  calc
    ∑ j : Fin m, (if i.val + 1 = j.val ∨ j.val + 1 = i.val then c else 0)
      ≤ ∑ j : Fin m, ((if i.val + 1 = j.val then c else 0) +
          (if i.val - 1 = j.val then c else 0)) := Finset.sum_le_sum fun j _ ↦ hpoint j
    _ = (∑ j : Fin m, (if i.val + 1 = j.val then c else 0)) +
          ∑ j : Fin m, (if i.val - 1 = j.val then c else 0) := Finset.sum_add_distrib
    _ ≤ c + c := add_le_add (sum_fin_ite_val_eq_le (i.val + 1) hc)
          (sum_fin_ite_val_eq_le (i.val - 1) hc)
    _ = 2 * c := by ring

private lemma example53HJBMatrix_diag_pos (nx ny : ℕ) {a1 a2 b : ℝ}
    (ha1 : 0 < a1) (ha2 : 0 < a2) (hb : 0 < b)
    (s : Fin (nx + 1) × Fin (ny + 1)) :
    0 < example53HJBMatrix nx ny a1 a2 b s s := by
  rw [example53HJBMatrix_apply]
  simp only [↓reduceIte]
  have hx := example53Hx_pos nx
  have hy := example53Hy_pos ny
  positivity

private lemma example53HJBMatrix_offDiag_nonpos (nx ny : ℕ) {a1 a2 b : ℝ}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    {s t : Fin (nx + 1) × Fin (ny + 1)} (hst : s ≠ t) :
    example53HJBMatrix nx ny a1 a2 b s t ≤ 0 := by
  rw [example53HJBMatrix_apply]
  simp only [hst, ↓reduceIte]
  have hx := example53Hx_pos nx
  have hy := example53Hy_pos ny
  split_ifs
  · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha1) (sq_nonneg _)
  · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha2) (sq_nonneg _)
  · exact le_rfl

private lemma example53HJBMatrix_isZMatrix (nx ny : ℕ) {a1 a2 b : ℝ}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) :
    (example53HJBMatrix nx ny a1 a2 b).IsZMatrix := by
  rw [Matrix.isZMatrix_def]
  exact fun _ _ hst ↦ example53HJBMatrix_offDiag_nonpos nx ny ha1 ha2 hst

private lemma example53HJBMatrix_comparison_mulVec_ones_ge (nx ny : ℕ) {a1 a2 b : ℝ}
    (ha1 : 0 < a1) (ha2 : 0 < a2) (hb : 0 < b)
    (s : Fin (nx + 1) × Fin (ny + 1)) :
    b ≤ ((example53HJBMatrix nx ny a1 a2 b).comparisonMatrix *ᵥ
      onesVec (Fin (nx + 1) × Fin (ny + 1))) s := by
  set A := example53HJBMatrix nx ny a1 a2 b
  set cx : ℝ := a1 / (example53Hx nx) ^ 2
  set cy : ℝ := a2 / (example53Hy ny) ^ 2
  have hcx : 0 ≤ cx := by
    have hx := example53Hx_pos nx
    positivity
  have hcy : 0 ≤ cy := by
    have hy := example53Hy_pos ny
    positivity
  have hZ : A.IsZMatrix := example53HJBMatrix_isZMatrix nx ny ha1.le ha2.le
  have hdiag : ∀ r, 0 ≤ A r r :=
    fun r ↦ (example53HJBMatrix_diag_pos nx ny ha1 ha2 hb r).le
  rw [Matrix.comparisonMatrix_eq_self_of_isZMatrix hZ hdiag, mulVec, dotProduct]
  simp only [onesVec_apply, mul_one]
  rw [← Finset.add_sum_erase Finset.univ (fun t ↦ A s t) (Finset.mem_univ s)]
  have hss : A s s = 2 * cx + 2 * cy + b := by
    dsimp [A, cx, cy]
    rw [example53HJBMatrix_apply]
    simp only [↓reduceIte]
    ring
  have hoff_ge : ∀ t : Fin (nx + 1) × Fin (ny + 1),
      -((if (s.1.val + 1 = t.1.val ∨ t.1.val + 1 = s.1.val) ∧ s.2 = t.2 then cx else 0) +
        (if s.1 = t.1 ∧ (s.2.val + 1 = t.2.val ∨ t.2.val + 1 = s.2.val) then cy else 0)) ≤
      (if t = s then 0 else A s t) := by
    intro t
    by_cases hts : t = s
    · subst t
      simp
    · have hst : s ≠ t := Ne.symm hts
      simp only [hts, ↓reduceIte]
      dsimp [A]
      rw [example53HJBMatrix_apply]
      simp only [hst, ↓reduceIte]
      by_cases hh : (s.1.val + 1 = t.1.val ∨ t.1.val + 1 = s.1.val) ∧ s.2 = t.2
      · simp [hh, cx, neg_div]
      · by_cases hv : s.1 = t.1 ∧ (s.2.val + 1 = t.2.val ∨ t.2.val + 1 = s.2.val)
        · simp [hv, cy, neg_div]
        · simp [hh, hv]
  have hsum_er : ∑ t ∈ Finset.univ.erase s, A s t =
      ∑ t : Fin (nx + 1) × Fin (ny + 1), (if t = s then 0 else A s t) := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun t ↦ if t = s then 0 else A s t) (Finset.mem_univ s)]
    simp only [↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    simp [(Finset.mem_erase.mp ht).1]
  have hsum_horiz :
      ∑ t : Fin (nx + 1) × Fin (ny + 1),
        (if (s.1.val + 1 = t.1.val ∨ t.1.val + 1 = s.1.val) ∧ s.2 = t.2 then cx else 0) ≤
      2 * cx := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ t1 : Fin (nx + 1),
        (∑ t2 : Fin (ny + 1),
          if (s.1.val + 1 = t1.val ∨ t1.val + 1 = s.1.val) ∧ s.2 = t2 then cx else 0) =
        if s.1.val + 1 = t1.val ∨ t1.val + 1 = s.1.val then cx else 0 := by
      intro t1
      by_cases h1 : s.1.val + 1 = t1.val ∨ t1.val + 1 = s.1.val <;> simp [h1]
    simp_rw [hinner]
    exact sum_fin_adj_le s.1 hcx
  have hsum_vert :
      ∑ t : Fin (nx + 1) × Fin (ny + 1),
        (if s.1 = t.1 ∧ (s.2.val + 1 = t.2.val ∨ t.2.val + 1 = s.2.val) then cy else 0) ≤
      2 * cy := by
    rw [Fintype.sum_prod_type_right]
    have hinner : ∀ t2 : Fin (ny + 1),
        (∑ t1 : Fin (nx + 1),
          if s.1 = t1 ∧ (s.2.val + 1 = t2.val ∨ t2.val + 1 = s.2.val) then cy else 0) =
        if s.2.val + 1 = t2.val ∨ t2.val + 1 = s.2.val then cy else 0 := by
      intro t2
      by_cases h2 : s.2.val + 1 = t2.val ∨ t2.val + 1 = s.2.val <;> simp [h2]
    simp_rw [hinner]
    exact sum_fin_adj_le s.2 hcy
  have hsum_le :
      -(2 * cx + 2 * cy) ≤ ∑ t ∈ Finset.univ.erase s, A s t := by
    rw [hsum_er]
    calc
      -(2 * cx + 2 * cy)
        ≤ -((∑ t : Fin (nx + 1) × Fin (ny + 1),
              if (s.1.val + 1 = t.1.val ∨ t.1.val + 1 = s.1.val) ∧ s.2 = t.2 then cx else 0) +
            ∑ t : Fin (nx + 1) × Fin (ny + 1),
              if s.1 = t.1 ∧ (s.2.val + 1 = t.2.val ∨ t.2.val + 1 = s.2.val) then cy else 0) :=
          neg_le_neg (add_le_add hsum_horiz hsum_vert)
      _ = ∑ t : Fin (nx + 1) × Fin (ny + 1),
            -((if (s.1.val + 1 = t.1.val ∨ t.1.val + 1 = s.1.val) ∧ s.2 = t.2 then cx else 0) +
              (if s.1 = t.1 ∧ (s.2.val + 1 = t.2.val ∨ t.2.val + 1 = s.2.val) then cy else 0)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      _ ≤ ∑ t : Fin (nx + 1) × Fin (ny + 1), (if t = s then 0 else A s t) :=
          Finset.sum_le_sum fun t _ ↦ hoff_ge t
  linarith

/-- **Verification of Example 5.3** (`Perturbation_bounds_of_EVLCP.tex:1284-1430`): for any
interior finite-difference grid dimensions $(n_x + 1) \times (n_y + 1)$,
1. $M_0$ and $M_1$ have strictly positive diagonal entries and nonpositive off-diagonal entries;
2. for every grid node $s$, $(\langle M_0 \rangle e)_s \ge 20$ and
   $(\langle M_1 \rangle e)_s \ge 10$;
3. $M_0$ and $M_1$ are strictly row diagonally dominant, nonsingular $M$-matrices, and
   $H_+$-matrices, with $\delta_0 \le 1/20$ and $\delta_1 \le 1/10$;
4. $\rho(\max_{0 \le i \le 1} \{\Lambda_i^{-1} |C_i|\}) \le
   \|\max_{0 \le i \le 1} \{\Lambda_i^{-1} |C_i|\}\|_\infty$ and $\mathbf{M} = (M_0, M_1)$ has the
   row $\mathcal{W}$-property. -/
theorem example_5_3_verification (nx ny : ℕ) :
    (∀ i s, 0 < example53M nx ny i s s) ∧
      (∀ i {s t}, s ≠ t → example53M nx ny i s t ≤ 0) ∧
      (∀ s, 20 ≤ ((example53M nx ny 0).comparisonMatrix *ᵥ
        onesVec (Fin (nx + 1) × Fin (ny + 1))) s) ∧
      (∀ s, 10 ≤ ((example53M nx ny 1).comparisonMatrix *ᵥ
        onesVec (Fin (nx + 1) × Fin (ny + 1))) s) ∧
      (example53M nx ny 0).IsStrictlyRowDiagDominant ∧
      (example53M nx ny 1).IsStrictlyRowDiagDominant ∧
      (example53M nx ny 0).IsNonsingularMMatrix ∧
      (example53M nx ny 1).IsNonsingularMMatrix ∧
      IsHPlusMatrix (example53M nx ny 0) ∧
      IsHPlusMatrix (example53M nx ny 1) ∧
      deltaConst (example53M nx ny) 0 ≤ 1 / 20 ∧
      deltaConst (example53M nx ny) 1 ≤ 1 / 10 ∧
      perronRoot (maxNormalizedOffDiag (example53M nx ny)) ≤
        matLpNorm ⊤ (maxNormalizedOffDiag (example53M nx ny)) ∧
      HasRowWProperty (example53M nx ny) := by
  have hdiag : ∀ i s, 0 < example53M nx ny i s s := fun i s ↦ by
    fin_cases i
    · exact example53HJBMatrix_diag_pos nx ny (by norm_num) (by norm_num) (by norm_num) s
    · exact example53HJBMatrix_diag_pos nx ny (by norm_num) (by norm_num) (by norm_num) s
  have hoff : ∀ i {s t}, s ≠ t → example53M nx ny i s t ≤ 0 := fun i s t hst ↦ by
    fin_cases i
    · exact example53HJBMatrix_offDiag_nonpos nx ny (by norm_num) (by norm_num) hst
    · exact example53HJBMatrix_offDiag_nonpos nx ny (by norm_num) (by norm_num) hst
  have hmargin0 : ∀ s, 20 ≤ ((example53M nx ny 0).comparisonMatrix *ᵥ
      onesVec (Fin (nx + 1) × Fin (ny + 1))) s := fun s ↦
    example53HJBMatrix_comparison_mulVec_ones_ge nx ny (by norm_num) (by norm_num) (by norm_num) s
  have hmargin1 : ∀ s, 10 ≤ ((example53M nx ny 1).comparisonMatrix *ᵥ
      onesVec (Fin (nx + 1) × Fin (ny + 1))) s := fun s ↦
    example53HJBMatrix_comparison_mulVec_ones_ge nx ny (by norm_num) (by norm_num) (by norm_num) s
  have hsdd0 : (example53M nx ny 0).IsStrictlyRowDiagDominant := by
    rw [Matrix.isStrictlyRowDiagDominant_iff_comparisonMatrix_mulVec_pos, ← onesVec_def]
    intro s
    exact lt_of_lt_of_le (by norm_num) (hmargin0 s)
  have hsdd1 : (example53M nx ny 1).IsStrictlyRowDiagDominant := by
    rw [Matrix.isStrictlyRowDiagDominant_iff_comparisonMatrix_mulVec_pos, ← onesVec_def]
    intro s
    exact lt_of_lt_of_le (by norm_num) (hmargin1 s)
  have hZ0 : (example53M nx ny 0).IsZMatrix :=
    example53HJBMatrix_isZMatrix nx ny (by norm_num) (by norm_num)
  have hZ1 : (example53M nx ny 1).IsZMatrix :=
    example53HJBMatrix_isZMatrix nx ny (by norm_num) (by norm_num)
  have hM0 : (example53M nx ny 0).IsNonsingularMMatrix :=
    (Matrix.isHMatrix_iff_isNonsingularMMatrix_of_isZMatrix hZ0
      (fun s ↦ (hdiag 0 s).le)).mp hsdd0.isHMatrix
  have hM1 : (example53M nx ny 1).IsNonsingularMMatrix :=
    (Matrix.isHMatrix_iff_isNonsingularMMatrix_of_isZMatrix hZ1
      (fun s ↦ (hdiag 1 s).le)).mp hsdd1.isHMatrix
  have hhp0 : IsHPlusMatrix (example53M nx ny 0) :=
    isHPlusMatrix_iff.mpr ⟨hsdd0.isHMatrix, hdiag 0⟩
  have hhp1 : IsHPlusMatrix (example53M nx ny 1) :=
    isHPlusMatrix_iff.mpr ⟨hsdd1.isHMatrix, hdiag 1⟩
  have hdelta0 : deltaConst (example53M nx ny) 0 ≤ 1 / 20 := by
    rw [deltaConst_def, one_div]
    have hle : (20 : ℝ) ≤ Finset.univ.inf' Finset.univ_nonempty
        (fun s ↦ ((example53M nx ny 0).comparisonMatrix *ᵥ
          onesVec (Fin (nx + 1) × Fin (ny + 1))) s) :=
      (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun s _ ↦ hmargin0 s
    exact inv_anti₀ (by norm_num) hle
  have hdelta1 : deltaConst (example53M nx ny) 1 ≤ 1 / 10 := by
    rw [deltaConst_def, one_div]
    have hle : (10 : ℝ) ≤ Finset.univ.inf' Finset.univ_nonempty
        (fun s ↦ ((example53M nx ny 1).comparisonMatrix *ᵥ
          onesVec (Fin (nx + 1) × Fin (ny + 1))) s) :=
      (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun s _ ↦ hmargin1 s
    exact inv_anti₀ (by norm_num) hle
  have hρ_le : perronRoot (maxNormalizedOffDiag (example53M nx ny)) ≤
      matLpNorm ⊤ (maxNormalizedOffDiag (example53M nx ny)) :=
    perronRoot_maxNormalizedOffDiag_le_matLpNorm_top hdiag
  have hW : HasRowWProperty (example53M nx ny) :=
    hasRowWProperty_of_isStrictlyRowDiagDominant (fun i ↦ by fin_cases i <;> assumption)
      (fun i j s ↦ mul_pos (hdiag i s) (hdiag j s))
  exact ⟨hdiag, hoff, hmargin0, hmargin1, hsdd0, hsdd1, hM0, hM1, hhp0, hhp1,
    hdelta0, hdelta1, hρ_le, hW⟩

end Example53

end Papers.arxiv_2210_01268
