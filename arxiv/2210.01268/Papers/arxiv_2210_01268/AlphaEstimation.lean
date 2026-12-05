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

public import Papers.arxiv_2210_01268.Defs

/-!
# Estimations of $\alpha_i(\mathbf{M})$ and $\tilde{\alpha}_i(\mathbf{M})$: Case 1 (Section 3.2.1)

This module formalizes Case 1 (positive diagonal entries) of the computable upper bounds for the
EVLCP and VLCP perturbation quantities $\alpha_i(\mathbf{M})$ and $\tilde{\alpha}_i(\mathbf{M})$
from Section 3.2.1 of Wu, Li, and Wang (`arXiv:2210.01268v1`):

* `Papers.arxiv_2210_01268.lemma_3_3`: if each $M_i$ has positive diagonal entries and
  $\rho(\max_{0 \le i \le k} \{\Lambda_i^{-1} |C_i|\}) < 1$, then $\mathbf{M}$ has the row
  $\mathcal{W}$-property.
* `Papers.arxiv_2210_01268.remark_3_3_counterexample` and
  `Papers.arxiv_2210_01268.remark_3_4`: the $2 \times 2$ counterexample of Remarks 3.3 and 3.4
  where $M_0$ and $M_1$ are symmetric positive definite, $H_+$-matrices, and irreducibly diagonally
  dominant, yet $\hat{D}_0 M_0 + \hat{D}_1 M_1$ is singular and $\mathbf{M}$ fails the row
  $\mathcal{W}$-property.
* `Papers.arxiv_2210_01268.theorem_3_4`: under the assumptions of Lemma 3.3,
  $\alpha_\ell(\mathbf{M}) \le \|\gamma_\ell\|_p$ where
  $\gamma_\ell = (I - \max_{0 \le i \le k} \{\Lambda_i^{-1} |C_i|\})^{-1} \Lambda_\ell^{-1}$.
* `Papers.arxiv_2210_01268.corollary_3_1`: specialization of Lemma 3.3 and Theorem 3.4 to
  $\mathrm{VLCP}(\mathbf{M}, \mathbf{q})$, yielding $\tilde{\alpha}_\ell(\mathbf{M}) \le
  \tilde{\gamma}_\ell$.
* `Papers.arxiv_2210_01268.remark_3_5`: for $k = 1$ and an $H_+$-matrix $A$, Corollary 3.1(ii)
  reduces to $\beta_p(A) \le \|\langle A \rangle^{-1}\|_p$ (Theorem 2.5 of Chen and Xiang).
-/

public section

namespace Papers.arxiv_2210_01268

open Matrix
open scoped ENNReal NNReal BigOperators

/-! ### Section 3.2.1: Case 1 — Matrices with Positive Diagonals -/

section Case1

variable {ι : Type*} [Fintype ι]

/-- For any entrywise nonnegative matrix $W$, its Perron root is bounded above by its
$\ell_\infty$ operator norm $\|W\|_\infty$. -/
theorem perronRoot_le_matLpNorm_top [Nonempty ι] {W : Matrix ι ι ℝ}
    (hW : W.IsEntrywiseNonneg) :
    perronRoot W ≤ matLpNorm ⊤ W := by
  have h1 : perronRoot W ≤ collatzQuotient W (onesVec ι) :=
    Matrix.perronRoot_le_collatzQuotient hW (fun s ↦ by rw [onesVec_apply]; exact zero_lt_one)
  refine h1.trans ?_
  rw [collatzQuotient_def, matLpNorm_top_eq_linftyOpNorm, Finset.sup'_le_iff]
  intro s _
  rw [onesVec_apply, div_one, Matrix.linftyOpNorm_def]
  have hrow : (W *ᵥ onesVec ι) s = ∑ t : ι, ‖W s t‖ := by
    simp only [mulVec, dotProduct, onesVec_apply, mul_one, Real.norm_eq_abs]
    refine Finset.sum_congr rfl fun t _ ↦ (abs_of_nonneg (hW s t)).symm
  rw [hrow]
  have hle : (∑ t : ι, ‖W s t‖₊) ≤ Finset.univ.sup (fun i : ι ↦ ∑ j : ι, ‖W i j‖₊) :=
    Finset.le_sup (f := fun i : ι ↦ ∑ j : ι, ‖W i j‖₊) (Finset.mem_univ s)
  simpa [NNReal.coe_sum] using NNReal.coe_le_coe.mpr hle

variable [DecidableEq ι]

theorem inv_diagPart_eq_diagonal_inv {A : Matrix ι ι ℝ} (hd : ∀ s, A s s ≠ 0) :
    (diagPart A)⁻¹ = Matrix.diagonal (fun s ↦ (A s s)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [diagPart_def, diagonal_mul_diagonal]
  ext s t
  by_cases hst : s = t
  · subst hst; simp [mul_inv_cancel₀ (hd s)]
  · simp [hst]

theorem inv_diagPart_mul_entrywiseAbs_offDiagNegPart_eq_entrywiseAbs_jacobiIter
    {A : Matrix ι ι ℝ} (hd : ∀ s, 0 < A s s) :
    (diagPart A)⁻¹ * (offDiagNegPart A).entrywiseAbs = A.jacobiIter.entrywiseAbs := by
  rw [inv_diagPart_eq_diagonal_inv (fun s ↦ (hd s).ne')]
  ext s t
  by_cases hst : s = t
  · subst hst
    simp [Matrix.entrywiseAbs_apply]
  · rw [Matrix.diagonal_mul, Matrix.entrywiseAbs_apply, offDiagNegPart_apply_ne A hst,
      Matrix.entrywiseAbs_jacobiIter_apply_ne A hst]
    simp [Real.norm_eq_abs, abs_of_pos (hd s), div_eq_inv_mul]

@[simp]
theorem maxNormalizedOffDiag_apply_self {k : ℕ}
    (M : Fin (k + 1) → Matrix ι ι ℝ) (s : ι) :
    maxNormalizedOffDiag M s s = 0 := by
  rw [maxNormalizedOffDiag_def, entrywiseMaxMatrix_apply]
  simp [diagPart_def, Matrix.inv_diagonal, Matrix.entrywiseAbs_apply]

theorem maxNormalizedOffDiag_apply_ne {k : ℕ}
    {M : Fin (k + 1) → Matrix ι ι ℝ} (hdiag : ∀ i s, 0 < M i s s) {s t : ι} (hst : s ≠ t) :
    maxNormalizedOffDiag M s t =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |M i s t| / M i s s) := by
  rw [maxNormalizedOffDiag_def, entrywiseMaxMatrix_apply]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
  rw [inv_diagPart_mul_entrywiseAbs_offDiagNegPart_eq_entrywiseAbs_jacobiIter (hdiag i),
    Matrix.entrywiseAbs_jacobiIter_apply_ne (M i) hst, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (hdiag i s)]

theorem maxNormalizedOffDiag_nonneg {k : ℕ}
    {M : Fin (k + 1) → Matrix ι ι ℝ} (hdiag : ∀ i s, 0 < M i s s) (s t : ι) :
    0 ≤ maxNormalizedOffDiag M s t := by
  by_cases hst : s = t
  · subst hst; simp
  · rw [maxNormalizedOffDiag_apply_ne hdiag hst]
    exact le_trans (div_nonneg (abs_nonneg _) (hdiag 0 s).le)
      (Finset.le_sup' (fun i : Fin (k + 1) ↦ |M i s t| / M i s s) (Finset.mem_univ 0))

theorem maxNormalizedOffDiag_isEntrywiseNonneg {k : ℕ}
    {M : Fin (k + 1) → Matrix ι ι ℝ} (hdiag : ∀ i s, 0 < M i s s) :
    (maxNormalizedOffDiag M).IsEntrywiseNonneg :=
  fun s t ↦ maxNormalizedOffDiag_nonneg hdiag s t

/-- Equation (5.1) upper bound: $\rho(\max_{0 \le i \le k} \{\Lambda_i^{-1} |C_i|\}) \le
\|\max_{0 \le i \le k} \{\Lambda_i^{-1} |C_i|\}\|_\infty$. -/
theorem perronRoot_maxNormalizedOffDiag_le_matLpNorm_top [Nonempty ι] {k : ℕ}
    {M : Fin (k + 1) → Matrix ι ι ℝ} (hdiag : ∀ i s, 0 < M i s s) :
    perronRoot (maxNormalizedOffDiag M) ≤ matLpNorm ⊤ (maxNormalizedOffDiag M) :=
  perronRoot_le_matLpNorm_top (maxNormalizedOffDiag_isEntrywiseNonneg hdiag)

/-- Every diagonal entry of $S_{\mathbf{M}}(D)$ is strictly positive when all $M_i$ have positive
diagonal entries and $D \in \mathcal{D}$. -/
theorem weightedSumMatrix_diag_pos {k : ℕ} {M : Fin (k + 1) → Matrix ι ι ℝ}
    (hdiag : ∀ i s, 0 < M i s s) {D : Fin (k + 1) → Matrix ι ι ℝ}
    (hD : D ∈ diagPartitionSet ι k) (s : ι) :
    0 < weightedSumMatrix M D s s := by
  obtain ⟨d, hd, rfl⟩ := mem_diagPartitionSet_iff_exists_weights.mp hD
  rw [mem_weightSimplexSet_iff] at hd
  rw [weightedSumMatrix_diagOfWeights_apply]
  let mmin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (k + 1) ↦ M i s s)
  have hmmin : 0 < mmin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hdiag i s
  calc
    0 < mmin := hmmin
    _ = (∑ i : Fin (k + 1), d i s) * mmin := by rw [hd.2 s, one_mul]
    _ = ∑ i : Fin (k + 1), d i s * mmin := Finset.sum_mul _ _ _
    _ ≤ ∑ i : Fin (k + 1), d i s * M i s s := Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left
        (Finset.inf'_le (fun j : Fin (k + 1) ↦ M j s s) (Finset.mem_univ i))
        (hd.1 i s).1

/-- Entrywise bound $|V^{-1} U| \le \max_{0 \le i \le k} \{\Lambda_i^{-1} |C_i|\}$ from the proof of
Lemma 3.3 (`Perturbation_bounds_of_EVLCP.tex:664-667`). -/
theorem entrywiseAbs_jacobiIter_weightedSumMatrix_le_maxNormalizedOffDiag {k : ℕ}
    {M : Fin (k + 1) → Matrix ι ι ℝ} (hdiag : ∀ i s, 0 < M i s s)
    {D : Fin (k + 1) → Matrix ι ι ℝ} (hD : D ∈ diagPartitionSet ι k) (s t : ι) :
    (weightedSumMatrix M D).jacobiIter.entrywiseAbs s t ≤ maxNormalizedOffDiag M s t := by
  obtain ⟨d, hd, rfl⟩ := mem_diagPartitionSet_iff_exists_weights.mp hD
  by_cases hst : s = t
  · subst hst
    rw [Matrix.entrywiseAbs_jacobiIter_apply_self (weightedSumMatrix M (diagOfWeights d)) s,
      maxNormalizedOffDiag_apply_self]
  · rw [Matrix.entrywiseAbs_jacobiIter_apply_ne (weightedSumMatrix M (diagOfWeights d)) hst,
      maxNormalizedOffDiag_apply_ne hdiag hst]
    have hss : 0 < weightedSumMatrix M (diagOfWeights d) s s :=
      weightedSumMatrix_diag_pos hdiag (diagOfWeights_mem_diagPartitionSet hd) s
    rw [mem_weightSimplexSet_iff] at hd
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hss,
      weightedSumMatrix_diagOfWeights_apply, weightedSumMatrix_diagOfWeights_apply]
    exact lemma_2_3_abs (fun i ↦ hdiag i s) (fun i ↦ hd.1 i s) (hd.2 s)

/-- Spectral radius comparison $\rho(V^{-1} |U|) \le \rho(\max_{0 \le i \le k} \{\Lambda_i^{-1}
|C_i|\})$ from the proof of Lemma 3.3 (`Perturbation_bounds_of_EVLCP.tex:669-672`). -/
theorem perronRoot_jacobiIter_weightedSumMatrix_le {k : ℕ}
    {M : Fin (k + 1) → Matrix ι ι ℝ} (hdiag : ∀ i s, 0 < M i s s)
    {D : Fin (k + 1) → Matrix ι ι ℝ} (hD : D ∈ diagPartitionSet ι k) :
    perronRoot (weightedSumMatrix M D).jacobiIter.entrywiseAbs ≤
      perronRoot (maxNormalizedOffDiag M) :=
  Matrix.perronRoot_le_of_entrywise_le
    (Matrix.entrywiseAbs_isEntrywiseNonneg _)
    (entrywiseAbs_jacobiIter_weightedSumMatrix_le_maxNormalizedOffDiag hdiag hD)

/-- Under the hypotheses of Lemma 3.3, $S_{\mathbf{M}}(D)$ is an $H_+$-matrix for every
$D \in \mathcal{D}$. -/
theorem isHPlusMatrix_weightedSumMatrix_of_perronRoot_lt_one {k : ℕ}
    {M : Fin (k + 1) → Matrix ι ι ℝ} (hdiag : ∀ i s, 0 < M i s s)
    (hρ : perronRoot (maxNormalizedOffDiag M) < 1)
    {D : Fin (k + 1) → Matrix ι ι ℝ} (hD : D ∈ diagPartitionSet ι k) :
    IsHPlusMatrix (weightedSumMatrix M D) := by
  rw [isHPlusMatrix_iff, Matrix.isHMatrix_iff_diag_ne_zero_and_perronRoot_jacobiIter_lt_one]
  refine ⟨⟨fun s ↦ (weightedSumMatrix_diag_pos hdiag hD s).ne',
    (perronRoot_jacobiIter_weightedSumMatrix_le hdiag hD).trans_lt hρ⟩,
    weightedSumMatrix_diag_pos hdiag hD⟩

/-- **Lemma 3.3** (`Perturbation_bounds_of_EVLCP.tex:650-657`): if all diagonal
entries of the matrices $M_i$ in $\mathbf{M} = (M_0, \dots, M_k)$ are positive and
$\rho(\max_{0 \le i \le k} \{\Lambda_i^{-1} |C_i|\}) < 1$, then $\mathbf{M}$ has the row
$\mathcal{W}$-property. -/
theorem lemma_3_3 {k : ℕ} {M : Fin (k + 1) → Matrix ι ι ℝ}
    (hdiag : ∀ i s, 0 < M i s s) (hρ : perronRoot (maxNormalizedOffDiag M) < 1) :
    HasRowWProperty M := by
  rw [lemma_2_2]
  intro D hD
  exact (isHPlusMatrix_iff.mp
    (isHPlusMatrix_weightedSumMatrix_of_perronRoot_lt_one hdiag hρ hD)).1.isUnit

/-! ### Remarks 3.3 and 3.4: Counterexample Without Spectral Radius Condition -/

/-- The first $2 \times 2$ matrix $M_0 = \begin{bmatrix} 2 & 1 \\ 1 & 1 \end{bmatrix}$ from
Remark 3.3 (`Perturbation_bounds_of_EVLCP.tex:684-691`). -/
def remark33M0 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2, 1; 1, 1]

theorem remark33M0_def : remark33M0 = !![(2 : ℝ), 1; 1, 1] := by rfl

/-- The second $2 \times 2$ matrix $M_1 = \begin{bmatrix} 1 & 1 \\ 1 & 2 \end{bmatrix}$ from
Remark 3.3 (`Perturbation_bounds_of_EVLCP.tex:684-691`). -/
def remark33M1 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 1; 1, 2]

theorem remark33M1_def : remark33M1 = !![(1 : ℝ), 1; 1, 2] := by rfl

/-- The block matrix $\mathbf{M} = (M_0, M_1)$ from Remark 3.3. -/
def remark33M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![remark33M0, remark33M1]

theorem remark33M_def : remark33M = ![remark33M0, remark33M1] := by rfl

/-- The diagonal matrix $\hat{D}_0 = \mathrm{diag}(0, 1)$ from Remark 3.3
(`Perturbation_bounds_of_EVLCP.tex:694-700`). -/
def remark33D0 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![0, 1]

theorem remark33D0_def : remark33D0 = Matrix.diagonal ![(0 : ℝ), 1] := by rfl

/-- The diagonal matrix $\hat{D}_1 = \mathrm{diag}(1, 0)$ from Remark 3.3
(`Perturbation_bounds_of_EVLCP.tex:694-700`). -/
def remark33D1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, 0]

theorem remark33D1_def : remark33D1 = Matrix.diagonal ![(1 : ℝ), 0] := by rfl

/-- The diagonal partition pair $\hat{D} = (\hat{D}_0, \hat{D}_1) \in \mathcal{D}$ from
Remark 3.3. -/
def remark33D : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![remark33D0, remark33D1]

theorem remark33D_def : remark33D = ![remark33D0, remark33D1] := by rfl

private lemma fin_two_proper_nonempty_eq {s : Finset (Fin 2)} (hs : s.Nonempty)
    (hs_ne : s ≠ Finset.univ) : s = {0} ∨ s = {1} := by
  have hcard : s.card < 2 := by simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hs_ne)
  have hpos : 0 < s.card := Finset.card_pos.mpr hs
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (by omega : s.card = 1)
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **Remark 3.3** (`Perturbation_bounds_of_EVLCP.tex:677-708`): both $M_0$ and $M_1$ are
symmetric positive definite matrices, $H_+$-matrices, and irreducibly diagonally dominant
matrices, yet for $\hat{D} = (\hat{D}_0, \hat{D}_1) \in \mathcal{D}$,
$\hat{D}_0 M_0 + \hat{D}_1 M_1 = \begin{bmatrix} 1 & 1 \\ 1 & 1 \end{bmatrix}$ is singular, so
condition (3.12) in Lemma 3.3 cannot be omitted and $\mathbf{M} = (M_0, M_1)$ does not have the
row $\mathcal{W}$-property. -/
theorem remark_3_3_counterexample :
    remark33M0.PosDef ∧ remark33M1.PosDef ∧
      IsHPlusMatrix remark33M0 ∧ IsHPlusMatrix remark33M1 ∧
      IsIrreducibleDiagDominant remark33M0 ∧ IsIrreducibleDiagDominant remark33M1 ∧
      remark33D ∈ diagPartitionSet (Fin 2) 1 ∧
      weightedSumMatrix remark33M remark33D = !![1, 1; 1, 1] ∧
      (weightedSumMatrix remark33M remark33D).det = 0 ∧
      ¬ IsUnit (weightedSumMatrix remark33M remark33D) ∧
      ¬ HasRowWProperty remark33M := by
  have hH0 : remark33M0.IsHermitian :=
    Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [remark33M0_def]
  have hH1 : remark33M1.IsHermitian :=
    Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [remark33M1_def]
  have hdiag0 : ∀ i : Fin 2, 0 ≤ RCLike.re (remark33M0 i i) := fun i ↦ by
    fin_cases i <;> norm_num [remark33M0_def]
  have hdiag1 : ∀ i : Fin 2, 0 ≤ RCLike.re (remark33M1 i i) := fun i ↦ by
    fin_cases i <;> norm_num [remark33M1_def]
  have hdom0 : remark33M0.IsRowDiagDominant := fun i ↦ by
    fin_cases i <;> simp [Matrix.offDiagRowSum_def, Fin.sum_univ_two, remark33M0_def]
  have hdom1 : remark33M1.IsRowDiagDominant := fun i ↦ by
    fin_cases i <;> simp [Matrix.offDiagRowSum_def, Fin.sum_univ_two, remark33M1_def]
  have hstrict0 : remark33M0.offDiagRowSum 0 < ‖remark33M0 0 0‖ := by
    simp [Matrix.offDiagRowSum_def, Fin.sum_univ_two, remark33M0_def]
  have hstrict1 : remark33M1.offDiagRowSum 1 < ‖remark33M1 1 1‖ := by
    simp [Matrix.offDiagRowSum_def, Fin.sum_univ_two, remark33M1_def]
  have h01_0 : remark33M0.OffDiagAdj 0 1 := by simp [remark33M0_def]
  have h10_0 : remark33M0.OffDiagAdj 1 0 := by simp [remark33M0_def]
  have hconn0 : ∀ i j : Fin 2, Relation.ReflTransGen remark33M0.OffDiagAdj i j := fun i j ↦ by
    fin_cases i <;> fin_cases j
    exacts [.refl, .single h01_0, .single h10_0, .refl]
  have h01_1 : remark33M1.OffDiagAdj 0 1 := by simp [remark33M1_def]
  have h10_1 : remark33M1.OffDiagAdj 1 0 := by simp [remark33M1_def]
  have hconn1 : ∀ i j : Fin 2, Relation.ReflTransGen remark33M1.OffDiagAdj i j := fun i j ↦ by
    fin_cases i <;> fin_cases j
    exacts [.refl, .single h01_1, .single h10_1, .refl]
  have hpd0 : remark33M0.PosDef :=
    hH0.posDef_of_isRowDiagDominant_of_stronglyConnected hdiag0 hdom0 hconn0 (Or.inr ⟨0, hstrict0⟩)
  have hpd1 : remark33M1.PosDef :=
    hH1.posDef_of_isRowDiagDominant_of_stronglyConnected hdiag1 hdom1 hconn1 (Or.inr ⟨1, hstrict1⟩)
  have hhp0 : IsHPlusMatrix remark33M0 := by
    rw [isHPlusMatrix_iff, Matrix.isHMatrix_finTwo_iff]
    refine ⟨⟨by norm_num [remark33M0_def], by norm_num [remark33M0_def]⟩, fun s ↦ ?_⟩
    fin_cases s <;> norm_num [remark33M0_def]
  have hhp1 : IsHPlusMatrix remark33M1 := by
    rw [isHPlusMatrix_iff, Matrix.isHMatrix_finTwo_iff]
    refine ⟨⟨by norm_num [remark33M1_def], by norm_num [remark33M1_def]⟩, fun s ↦ ?_⟩
    fin_cases s <;> norm_num [remark33M1_def]
  have hbirr0 : remark33M0.IsBlockIrreducible := by
    refine ⟨inferInstance, fun ⟨s, hs, hs_ne, hzero⟩ ↦ ?_⟩
    rcases fin_two_proper_nonempty_eq hs hs_ne with rfl | rfl
    · have := hzero 1 (by decide) 0 (by decide); norm_num [remark33M0_def] at this
    · have := hzero 0 (by decide) 1 (by decide); norm_num [remark33M0_def] at this
  have hbirr1 : remark33M1.IsBlockIrreducible := by
    refine ⟨inferInstance, fun ⟨s, hs, hs_ne, hzero⟩ ↦ ?_⟩
    rcases fin_two_proper_nonempty_eq hs hs_ne with rfl | rfl
    · have := hzero 1 (by decide) 0 (by decide); norm_num [remark33M1_def] at this
    · have := hzero 0 (by decide) 1 (by decide); norm_num [remark33M1_def] at this
  have hidd0 : IsIrreducibleDiagDominant remark33M0 :=
    (isIrreducibleDiagDominant_def remark33M0).mpr ⟨hbirr0, hdom0, ⟨0, hstrict0⟩⟩
  have hidd1 : IsIrreducibleDiagDominant remark33M1 :=
    (isIrreducibleDiagDominant_def remark33M1).mpr ⟨hbirr1, hdom1, ⟨1, hstrict1⟩⟩
  have hD_mem : remark33D ∈ diagPartitionSet (Fin 2) 1 := by
    rw [diagPartitionSet_def]
    refine ⟨⟨![![0, 1], ![1, 0]], fun i s ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · fin_cases i <;> fin_cases s <;> norm_num
    · fin_cases i <;> rfl
    · ext s t; fin_cases s <;> fin_cases t <;>
        simp [Fin.sum_univ_two, remark33D_def, remark33D0_def, remark33D1_def]
  have hS_eq : weightedSumMatrix remark33M remark33D = !![1, 1; 1, 1] := by
    ext s t
    fin_cases s <;> fin_cases t <;>
      simp [Fin.sum_univ_two, remark33M_def, remark33M0_def,
        remark33M1_def, remark33D_def, remark33D0_def, remark33D1_def]
  have hdet : (weightedSumMatrix remark33M remark33D).det = 0 := by
    rw [hS_eq, Matrix.det_fin_two]; norm_num
  have hnot_unit : ¬ IsUnit (weightedSumMatrix remark33M remark33D) := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]
    exact not_isUnit_zero
  have hnot_W : ¬ HasRowWProperty remark33M :=
    fun hW ↦ hnot_unit ((lemma_2_2 remark33M).mp hW remark33D hD_mem)
  exact ⟨hpd0, hpd1, hhp0, hhp1, hidd0, hidd1, hD_mem, hS_eq, hdet, hnot_unit, hnot_W⟩

/-- **Remark 3.4** (`Perturbation_bounds_of_EVLCP.tex:710-719`): for the $H_+$-matrices $M_0$ and
$M_1$ of Remark 3.3, there exists a diagonal weight vector $d = (1, 0)^T \in [0, 1]^2$ with
$D = \mathrm{diag}(d)$ such that $(I - D) M_0 + D M_1$ is singular (non-invertible), showing that
the Chen–Xiang quantity $\max_{d \in [0, 1]^n} \|((I - D) M_0 + D M_1)^{-1} D\|_p$ from Theorems
2.5 and 2.7 of `\cite{Chen07}` does not extend to $\mathrm{EVLCP}(\mathbf{M}, \mathbf{q})$ without
condition (3.12). -/
theorem remark_3_4 :
    ∃ d : Fin 2 → ℝ,
      (∀ s, d s ∈ Set.Icc (0 : ℝ) 1) ∧
      (1 - Matrix.diagonal d) * remark33M0 + Matrix.diagonal d * remark33M1 =
        weightedSumMatrix remark33M remark33D ∧
      ((1 - Matrix.diagonal d) * remark33M0 + Matrix.diagonal d * remark33M1).det = 0 ∧
      ¬ IsUnit ((1 - Matrix.diagonal d) * remark33M0 + Matrix.diagonal d * remark33M1) ∧
      ¬ HasRowWProperty remark33M := by
  have h33 := remark_3_3_counterexample
  have heq : (1 - Matrix.diagonal ![(1 : ℝ), 0]) * remark33M0 +
      Matrix.diagonal ![(1 : ℝ), 0] * remark33M1 =
      weightedSumMatrix remark33M remark33D := by
    have hD0 : (1 : Matrix (Fin 2) (Fin 2) ℝ) - Matrix.diagonal ![(1 : ℝ), 0] = remark33D0 := by
      ext s t; fin_cases s <;> fin_cases t <;> simp [remark33D0_def]
    rw [hD0, ← remark33D1_def, weightedSumMatrix_def, Fin.sum_univ_two, remark33M_def,
      remark33D_def]
    rfl
  exact ⟨![1, 0], fun s ↦ by fin_cases s <;> norm_num, heq,
    heq ▸ h33.2.2.2.2.2.2.2.2.1, heq ▸ h33.2.2.2.2.2.2.2.2.2.1,
    h33.2.2.2.2.2.2.2.2.2.2⟩

/-! ### Theorem 3.4, Corollary 3.1, and Remark 3.5 -/

/-- Monotonicity of Neumann inverses: if $0 \le J \le W$ entrywise and $\rho(W) < 1$, then
$0 \le (I - J)^{-1} \le (I - W)^{-1}$ entrywise. -/
theorem inv_one_sub_le_inv_one_sub_of_entrywise_le {J W : Matrix ι ι ℝ}
    (hJ : J.IsEntrywiseNonneg) (hW : W.IsEntrywiseNonneg)
    (hJW : ∀ s t, J s t ≤ W s t) (hρW : perronRoot W < 1) :
    (1 - J)⁻¹.IsEntrywiseNonneg ∧ (1 - W)⁻¹.IsEntrywiseNonneg ∧
      ∀ s t, (1 - J)⁻¹ s t ≤ (1 - W)⁻¹ s t := by
  have hρJ : perronRoot J < 1 := (Matrix.perronRoot_le_of_entrywise_le hJ hJW).trans_lt hρW
  have hJ1 : IsUnit ((1 : ℝ) • (1 : Matrix ι ι ℝ) - J) ∧
      ((1 : ℝ) • (1 : Matrix ι ι ℝ) - J)⁻¹.IsEntrywiseNonneg :=
    ((Matrix.tfae_perronRoot_lt hJ zero_lt_one).out 1 3).mp hρJ
  have hW1 : IsUnit ((1 : ℝ) • (1 : Matrix ι ι ℝ) - W) ∧
      ((1 : ℝ) • (1 : Matrix ι ι ℝ) - W)⁻¹.IsEntrywiseNonneg :=
    ((Matrix.tfae_perronRoot_lt hW zero_lt_one).out 1 3).mp hρW
  rw [one_smul] at hJ1 hW1
  refine ⟨hJ1.2, hW1.2, fun s t ↦ ?_⟩
  have hdetJ : IsUnit (1 - J).det := (Matrix.isUnit_iff_isUnit_det _).mp hJ1.1
  have hdetW : IsUnit (1 - W).det := (Matrix.isUnit_iff_isUnit_det _).mp hW1.1
  have hdiff : (1 - W)⁻¹ - (1 - J)⁻¹ = (1 - J)⁻¹ * (W - J) * (1 - W)⁻¹ := by
    calc
      (1 - W)⁻¹ - (1 - J)⁻¹
        = (1 - W)⁻¹ - ((1 - J)⁻¹ * (1 - W)) * (1 - W)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetW, mul_one]
      _ = (1 - (1 - J)⁻¹ * (1 - W)) * (1 - W)⁻¹ := by
          rw [sub_mul, one_mul]
      _ = ((1 - J)⁻¹ * (1 - J) - (1 - J)⁻¹ * (1 - W)) * (1 - W)⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hdetJ]
      _ = (1 - J)⁻¹ * ((1 - J) - (1 - W)) * (1 - W)⁻¹ := by
          rw [← mul_sub]
      _ = (1 - J)⁻¹ * (W - J) * (1 - W)⁻¹ := by
          congr 2
          ext a b
          simp [sub_sub_sub_cancel_left]
  suffices h0 : 0 ≤ ((1 - W)⁻¹ - (1 - J)⁻¹) s t by
    simpa [Matrix.sub_apply] using h0
  rw [hdiff, Matrix.mul_apply]
  refine Finset.sum_nonneg fun b _ ↦ mul_nonneg ?_ (hW1.2 b t)
  rw [Matrix.mul_apply]
  refine Finset.sum_nonneg fun a _ ↦
    mul_nonneg (hJ1.2 s a) (sub_nonneg.mpr (hJW a b))

/-- Under the assumptions of Lemma 3.3, $\gamma_\ell$ is entrywise nonnegative. -/
theorem gammaMatrix_nonneg {k : ℕ} {M : Fin (k + 1) → Matrix ι ι ℝ}
    (hdiag : ∀ i s, 0 < M i s s) (hρ : perronRoot (maxNormalizedOffDiag M) < 1)
    (l : Fin (k + 1)) (s t : ι) :
    0 ≤ gammaMatrix M l s t := by
  have hW : ((1 : ℝ) • (1 : Matrix ι ι ℝ) - maxNormalizedOffDiag M)⁻¹.IsEntrywiseNonneg :=
    Matrix.inv_smul_one_sub_isEntrywiseNonneg_of_perronRoot_lt
      (maxNormalizedOffDiag_isEntrywiseNonneg hdiag) hρ
  rw [one_smul] at hW
  rw [gammaMatrix_def, inv_diagPart_eq_diagonal_inv (fun r ↦ (hdiag l r).ne'),
    Matrix.mul_diagonal]
  exact mul_nonneg (hW s t) (inv_nonneg.mpr (hdiag l t).le)

/-- Entrywise comparison $|(S_{\mathbf{M}}(D)^{-1} D_\ell)_{st}| \le (\gamma_\ell)_{st}$ from the
proof of Theorem 3.4 (`Perturbation_bounds_of_EVLCP.tex:743-760`). -/
theorem abs_weightedSumMatrix_inv_mul_le_gammaMatrix {k : ℕ}
    {M : Fin (k + 1) → Matrix ι ι ℝ} (hdiag : ∀ i s, 0 < M i s s)
    (hρ : perronRoot (maxNormalizedOffDiag M) < 1)
    {D : Fin (k + 1) → Matrix ι ι ℝ} (hD : D ∈ diagPartitionSet ι k)
    (l : Fin (k + 1)) (s t : ι) :
    |((weightedSumMatrix M D)⁻¹ * D l) s t| ≤ gammaMatrix M l s t := by
  obtain ⟨d, hd, rfl⟩ := mem_diagPartitionSet_iff_exists_weights.mp hD
  have hD' : diagOfWeights d ∈ diagPartitionSet ι k := diagOfWeights_mem_diagPartitionSet hd
  rw [mem_weightSimplexSet_iff] at hd
  have hS_pos : ∀ r, 0 < weightedSumMatrix M (diagOfWeights d) r r :=
    weightedSumMatrix_diag_pos hdiag hD'
  have hS_H : (weightedSumMatrix M (diagOfWeights d)).IsHMatrix :=
    (isHPlusMatrix_iff.mp (isHPlusMatrix_weightedSumMatrix_of_perronRoot_lt_one hdiag hρ hD')).1
  have hJW_inv := inv_one_sub_le_inv_one_sub_of_entrywise_le
    (Matrix.entrywiseAbs_isEntrywiseNonneg _)
    (maxNormalizedOffDiag_isEntrywiseNonneg hdiag)
    (entrywiseAbs_jacobiIter_weightedSumMatrix_le_maxNormalizedOffDiag hdiag hD') hρ
  have hρJ : perronRoot (weightedSumMatrix M (diagOfWeights d)).jacobiIter.entrywiseAbs < 1 :=
    (perronRoot_jacobiIter_weightedSumMatrix_le hdiag hD').trans_lt hρ
  have huJ : IsUnit (1 - (weightedSumMatrix M (diagOfWeights d)).jacobiIter.entrywiseAbs) := by
    have h1 :
        IsUnit ((1 : ℝ) • (1 : Matrix ι ι ℝ) -
            (weightedSumMatrix M (diagOfWeights d)).jacobiIter.entrywiseAbs) ∧
          ((1 : ℝ) • (1 : Matrix ι ι ℝ) -
            (weightedSumMatrix M (diagOfWeights d)).jacobiIter.entrywiseAbs)⁻¹.IsEntrywiseNonneg :=
      ((Matrix.tfae_perronRoot_lt (Matrix.entrywiseAbs_isEntrywiseNonneg _)
        zero_lt_one).out 1 3).mp hρJ
    have hu := h1.1
    rwa [one_smul] at hu
  have hdetJ :
      IsUnit (1 - (weightedSumMatrix M (diagOfWeights d)).jacobiIter.entrywiseAbs).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp huJ
  have hcomp_inv : (weightedSumMatrix M (diagOfWeights d)).comparisonMatrix⁻¹ =
      (1 - (weightedSumMatrix M (diagOfWeights d)).jacobiIter.entrywiseAbs)⁻¹ *
        Matrix.diagonal (fun r ↦ (weightedSumMatrix M (diagOfWeights d) r r)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.comparisonMatrix_eq_diag_mul_one_sub_entrywiseAbs_jacobiIter
      (fun r ↦ (hS_pos r).ne')]
    have hassoc :
        (Matrix.diagonal (fun r ↦ ‖weightedSumMatrix M (diagOfWeights d) r r‖) *
          (1 - (weightedSumMatrix M (diagOfWeights d)).jacobiIter.entrywiseAbs)) *
        ((1 - (weightedSumMatrix M (diagOfWeights d)).jacobiIter.entrywiseAbs)⁻¹ *
          Matrix.diagonal (fun r ↦ (weightedSumMatrix M (diagOfWeights d) r r)⁻¹)) =
        Matrix.diagonal (fun r ↦ ‖weightedSumMatrix M (diagOfWeights d) r r‖) *
          ((1 - (weightedSumMatrix M (diagOfWeights d)).jacobiIter.entrywiseAbs) *
            (1 - (weightedSumMatrix M (diagOfWeights d)).jacobiIter.entrywiseAbs)⁻¹) *
          Matrix.diagonal (fun r ↦ (weightedSumMatrix M (diagOfWeights d) r r)⁻¹) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.mul_nonsing_inv _ hdetJ, mul_one, Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Real.norm_eq_abs,
        abs_of_pos (hS_pos a), mul_inv_cancel₀ (hS_pos a).ne']
    · simp [hab]
  have hstep1 : |((weightedSumMatrix M (diagOfWeights d))⁻¹ * diagOfWeights d l) s t| ≤
      (weightedSumMatrix M (diagOfWeights d)).comparisonMatrix⁻¹ s t * d l t := by
    rw [diagOfWeights_apply, Matrix.mul_diagonal, abs_mul, abs_of_nonneg (hd.1 l t).1]
    have hle : |(weightedSumMatrix M (diagOfWeights d))⁻¹ s t| ≤
        (weightedSumMatrix M (diagOfWeights d)).comparisonMatrix⁻¹ s t := by
      simpa [Real.norm_eq_abs] using hS_H.norm_inv_apply_le s t
    exact mul_le_mul_of_nonneg_right hle (hd.1 l t).1
  have hstep2 : (weightedSumMatrix M (diagOfWeights d)).comparisonMatrix⁻¹ s t * d l t =
      (1 - (weightedSumMatrix M (diagOfWeights d)).jacobiIter.entrywiseAbs)⁻¹ s t *
        (d l t / weightedSumMatrix M (diagOfWeights d) t t) := by
    rw [hcomp_inv, Matrix.mul_diagonal, mul_assoc, div_eq_inv_mul]
  have hstep3 : d l t / weightedSumMatrix M (diagOfWeights d) t t ≤ (M l t t)⁻¹ := by
    have hle : d l t * M l t t ≤ weightedSumMatrix M (diagOfWeights d) t t := by
      rw [weightedSumMatrix_diagOfWeights_apply]
      exact Finset.single_le_sum (fun i _ ↦ mul_nonneg (hd.1 i t).1 (hdiag i t).le)
        (Finset.mem_univ l)
    rw [div_le_iff₀ (hS_pos t)]
    have hpos_l : 0 < M l t t := hdiag l t
    have hmul : (M l t t)⁻¹ * (d l t * M l t t) ≤
        (M l t t)⁻¹ * weightedSumMatrix M (diagOfWeights d) t t :=
      mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos_l.le)
    have hcancel : (M l t t)⁻¹ * (d l t * M l t t) = d l t := by
      rw [mul_comm (d l t), ← mul_assoc, inv_mul_cancel₀ hpos_l.ne', one_mul]
    rwa [hcancel] at hmul
  have hgamma : gammaMatrix M l s t = (1 - maxNormalizedOffDiag M)⁻¹ s t * (M l t t)⁻¹ := by
    rw [gammaMatrix_def, inv_diagPart_eq_diagonal_inv (fun r ↦ (hdiag l r).ne'),
      Matrix.mul_diagonal]
  rw [hgamma]
  exact (hstep1.trans_eq hstep2).trans
    (mul_le_mul (hJW_inv.2.2 s t) hstep3
      (div_nonneg (hd.1 l t).1 (hS_pos t).le) (hJW_inv.2.1 s t))

/-- Operator $p$-norm bound $\|S_{\mathbf{M}}(D)^{-1} D_\ell\|_p \le \|\gamma_\ell\|_p$ for each
$D \in \mathcal{D}$. -/
theorem matLpNorm_weightedSumMatrix_inv_mul_le_gammaMatrix
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ} {M : Fin (k + 1) → Matrix ι ι ℝ}
    (hdiag : ∀ i s, 0 < M i s s) (hρ : perronRoot (maxNormalizedOffDiag M) < 1)
    {D : Fin (k + 1) → Matrix ι ι ℝ} (hD : D ∈ diagPartitionSet ι k) (l : Fin (k + 1)) :
    matLpNorm p ((weightedSumMatrix M D)⁻¹ * D l) ≤ matLpNorm p (gammaMatrix M l) :=
  matLpNorm_le_of_entrywise_le p
    (abs_weightedSumMatrix_inv_mul_le_gammaMatrix hdiag hρ hD l)

/-- **Theorem 3.4** (`Perturbation_bounds_of_EVLCP.tex:723-735`): under the
assumptions of Lemma 3.3, for every $\ell \in \{0, 1, \dots, k\}$,
$\alpha_\ell(\mathbf{M}) \le \|\gamma_\ell\|_p$, where
$\gamma_\ell = (I - \max_{0 \le i \le k} \{\Lambda_i^{-1} |C_i|\})^{-1} \Lambda_\ell^{-1}$. -/
theorem theorem_3_4 (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ}
    {M : Fin (k + 1) → Matrix ι ι ℝ} (hdiag : ∀ i s, 0 < M i s s)
    (hρ : perronRoot (maxNormalizedOffDiag M) < 1) (l : Fin (k + 1)) :
    alphaConst p M l ≤ matLpNorm p (gammaMatrix M l) := by
  rw [alphaConst_def]
  refine csSup_le ((diagPartitionSet_nonempty k).image _) ?_
  rintro _ ⟨D, hD, rfl⟩
  exact matLpNorm_weightedSumMatrix_inv_mul_le_gammaMatrix p hdiag hρ hD l

/-- Special case of Theorem 3.4 at $p = \infty$:
$(\alpha_\ell(\mathbf{M}))_\infty \le \|\gamma_\ell\|_\infty$. -/
theorem theorem_3_4_infty {k : ℕ} {M : Fin (k + 1) → Matrix ι ι ℝ}
    (hdiag : ∀ i s, 0 < M i s s) (hρ : perronRoot (maxNormalizedOffDiag M) < 1)
    (l : Fin (k + 1)) :
    alphaInftyConst M l ≤ matLpNorm ⊤ (gammaMatrix M l) := by
  rw [alphaInftyConst_def]
  exact theorem_3_4 ⊤ hdiag hρ l

omit [Fintype ι] in
/-- For the VLCP block matrix $\mathbf{M}^v = (I, M_1, \dots, M_{k+1})$, every block has positive
diagonal entries whenever $M_1, \dots, M_{k+1}$ have positive diagonal entries. -/
theorem vlcpBlockMatrix_diag_pos {k : ℕ} {M : Fin k → Matrix ι ι ℝ}
    (hdiag : ∀ i s, 0 < M i s s) (j : Fin (k + 1)) (s : ι) :
    0 < vlcpBlockMatrix M j s s := by
  refine Fin.cases ?_ ?_ j
  · simp
  · intro i
    simpa using hdiag i s

/-- Because block $0$ of $\mathrm{vlcpBlockMatrix}\ M$ is the identity matrix $I$ (whose
off-diagonal part $C_0$ vanishes), the entrywise maximum
$\max_{0 \le i \le k} \{\Lambda_i^{-1} |C_i|\}$ over $(I, M_1, \dots, M_k)$ coincides with
$\max_{1 \le i \le k} \{\Lambda_i^{-1} |C_i|\}$. -/
theorem maxNormalizedOffDiag_vlcpBlockMatrix {k : ℕ}
    {M : Fin (k + 1) → Matrix ι ι ℝ} (hdiag : ∀ i s, 0 < M i s s) :
    maxNormalizedOffDiag (vlcpBlockMatrix M) = maxNormalizedOffDiag M := by
  have hdiag_v : ∀ j s, 0 < vlcpBlockMatrix M j s s := vlcpBlockMatrix_diag_pos hdiag
  ext s t
  by_cases hst : s = t
  · subst hst; simp
  · rw [maxNormalizedOffDiag_apply_ne hdiag_v hst, maxNormalizedOffDiag_apply_ne hdiag hst]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro j _
      refine Fin.cases ?_ ?_ j
      · rw [vlcpBlockMatrix_zero, Matrix.one_apply_ne hst, abs_zero, zero_div]
        exact le_trans (div_nonneg (abs_nonneg _) (hdiag 0 s).le)
          (Finset.le_sup' (fun i : Fin (k + 1) ↦ |M i s t| / M i s s) (Finset.mem_univ 0))
      · intro i
        rw [vlcpBlockMatrix_succ]
        exact Finset.le_sup' (fun r : Fin (k + 1) ↦ |M r s t| / M r s s)
          (Finset.mem_univ i)
    · rw [Finset.sup'_le_iff]
      intro i _
      have hle := Finset.le_sup'
        (fun j : Fin (k + 2) ↦ |vlcpBlockMatrix M j s t| / vlcpBlockMatrix M j s s)
        (Finset.mem_univ i.succ)
      rwa [vlcpBlockMatrix_succ] at hle

/-- For $1 \le \ell \le k$, the comparison matrix $\gamma_\ell$ of $(I, M_1, \dots, M_k)$ equals
$\gamma_\ell$ of $(M_1, \dots, M_k)$. -/
theorem gammaMatrix_vlcpBlockMatrix_succ {k : ℕ}
    {M : Fin (k + 1) → Matrix ι ι ℝ} (hdiag : ∀ i s, 0 < M i s s) (l : Fin (k + 1)) :
    gammaMatrix (vlcpBlockMatrix M) l.succ = gammaMatrix M l := by
  rw [gammaMatrix_def, gammaMatrix_def, maxNormalizedOffDiag_vlcpBlockMatrix hdiag,
    vlcpBlockMatrix_succ]

/-- **Corollary 3.1** (`Perturbation_bounds_of_EVLCP.tex:774-796`): let all diagonal entries of
$M_1, \dots, M_{k+1}$ be positive and
$\rho(\max_{1 \le i \le k+1} \{\Lambda_i^{-1} |C_i|\}) < 1$. Then:
1. $\mathbf{M} = (I, M_1, \dots, M_{k+1})$ has the row $\mathcal{W}$-property;
2. for every $\ell$, $\tilde{\alpha}_\ell(\mathbf{M}) \le \tilde{\gamma}_\ell$. -/
theorem corollary_3_1 (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ}
    {M : Fin (k + 1) → Matrix ι ι ℝ} (hdiag : ∀ i s, 0 < M i s s)
    (hρ : perronRoot (maxNormalizedOffDiag M) < 1) :
    HasRowWProperty (vlcpBlockMatrix M) ∧
      ∀ l : Fin (k + 1), tildeAlphaConst p M l ≤ tildeGammaConst p M l := by
  have hdiag_v : ∀ j s, 0 < vlcpBlockMatrix M j s s := vlcpBlockMatrix_diag_pos hdiag
  have hρ_v : perronRoot (maxNormalizedOffDiag (vlcpBlockMatrix M)) < 1 := by
    rwa [maxNormalizedOffDiag_vlcpBlockMatrix hdiag]
  refine ⟨lemma_3_3 hdiag_v hρ_v, fun l ↦ ?_⟩
  rw [tildeAlphaConst_def, tildeGammaConst_def, ← gammaMatrix_vlcpBlockMatrix_succ hdiag l]
  exact theorem_3_4 p hdiag_v hρ_v l.succ

/-- Special case of Corollary 3.1(ii) at $p = \infty$:
$(\tilde{\alpha}_\ell(\mathbf{M}))_\infty \le \tilde{\gamma}_\ell$. -/
theorem corollary_3_1_infty {k : ℕ} {M : Fin (k + 1) → Matrix ι ι ℝ}
    (hdiag : ∀ i s, 0 < M i s s) (hρ : perronRoot (maxNormalizedOffDiag M) < 1)
    (l : Fin (k + 1)) :
    tildeAlphaInftyConst M l ≤ tildeGammaConst ⊤ M l := by
  rw [tildeAlphaInftyConst_def]
  exact (corollary_3_1 ⊤ hdiag hρ).2 l

/-- For $k = 1$, the Chen–Xiang constant $\beta_p(A)$ coincides with
$\tilde{\alpha}_1((I, A)) = \alpha_1((I, A))$. -/
theorem betaConst_eq_tildeAlphaConst_fin_one (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : Matrix ι ι ℝ) :
    betaConst p A = tildeAlphaConst p (fun _ : Fin 1 ↦ A) 0 := by
  rw [betaConst_def, tildeAlphaConst_def, alphaConst_def]
  congr 1
  ext r
  constructor
  · rintro ⟨d, hd, rfl⟩
    let w : Fin 2 → (ι → ℝ) := ![fun s ↦ 1 - d s, d]
    have hw : w ∈ weightSimplexSet ι 1 := by
      rw [mem_weightSimplexSet_iff]
      refine ⟨fun i s ↦ ?_, fun s ↦ ?_⟩
      · refine Fin.cases ?_ ?_ i
        · exact ⟨sub_nonneg.mpr (hd s).2, sub_le_self 1 (hd s).1⟩
        · intro j
          fin_cases j
          exact hd s
      · simp [w, Fin.sum_univ_two]
    refine ⟨diagOfWeights w, diagOfWeights_mem_diagPartitionSet hw, ?_⟩
    have hD1 : diagOfWeights w 1 = Matrix.diagonal d := by
      simp [w]
    have hS : weightedSumMatrix (vlcpBlockMatrix (fun _ : Fin 1 ↦ A)) (diagOfWeights w) =
        1 - Matrix.diagonal d + Matrix.diagonal d * A := by
      rw [weightedSumMatrix_def, Fin.sum_univ_two, vlcpBlockMatrix_zero, mul_one,
        vlcpBlockMatrix_one]
      have hD0 : diagOfWeights w 0 = 1 - Matrix.diagonal d := by
        ext s t
        by_cases hst : s = t
        · subst hst; simp [w]
        · simp [w, Matrix.diagonal_apply_ne _ hst, Matrix.one_apply_ne hst]
      rw [hD0, hD1]
    change matLpNorm p
        ((weightedSumMatrix (vlcpBlockMatrix (fun _ : Fin 1 ↦ A)) (diagOfWeights w))⁻¹ *
          diagOfWeights w 1) =
      matLpNorm p ((1 - Matrix.diagonal d + Matrix.diagonal d * A)⁻¹ * Matrix.diagonal d)
    rw [hS, hD1]
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨w, hw, rfl⟩ := mem_diagPartitionSet_iff_exists_weights.mp hD
    rw [mem_weightSimplexSet_iff] at hw
    refine ⟨w 1, fun s ↦ hw.1 1 s, ?_⟩
    have hD1 : diagOfWeights w 1 = Matrix.diagonal (w 1) := by
      rw [diagOfWeights_def]
    have hS : weightedSumMatrix (vlcpBlockMatrix (fun _ : Fin 1 ↦ A)) (diagOfWeights w) =
        1 - Matrix.diagonal (w 1) + Matrix.diagonal (w 1) * A := by
      rw [weightedSumMatrix_def, Fin.sum_univ_two, vlcpBlockMatrix_zero, mul_one,
        vlcpBlockMatrix_one]
      have hD0 : diagOfWeights w 0 = 1 - Matrix.diagonal (w 1) := by
        ext s t
        by_cases hst : s = t
        · subst hst
          have hsum := hw.2 s
          rw [Fin.sum_univ_two] at hsum
          simp [eq_sub_iff_add_eq.mpr hsum]
        · simp [Matrix.diagonal_apply_ne _ hst, Matrix.one_apply_ne hst]
      rw [hD0, hD1]
    change matLpNorm p ((1 - Matrix.diagonal (w 1) + Matrix.diagonal (w 1) * A)⁻¹ *
        Matrix.diagonal (w 1)) =
      matLpNorm p
        ((weightedSumMatrix (vlcpBlockMatrix (fun _ : Fin 1 ↦ A)) (diagOfWeights w))⁻¹ *
          diagOfWeights w 1)
    rw [hS, hD1]

/-- For a single matrix family $(A)$ with positive diagonals,
$\max_{1 \le i \le 1} \{\Lambda_i^{-1} |C_i|\} = |\mathcal{J}(A)|$ and
$\gamma_0 = \langle A \rangle^{-1}$. -/
theorem gammaMatrix_fin_one_eq_comparisonMatrix_inv {A : Matrix ι ι ℝ}
    (hA : IsHPlusMatrix A) :
    maxNormalizedOffDiag (fun _ : Fin 1 ↦ A) = A.jacobiIter.entrywiseAbs ∧
      perronRoot (maxNormalizedOffDiag (fun _ : Fin 1 ↦ A)) < 1 ∧
      gammaMatrix (fun _ : Fin 1 ↦ A) 0 = A.comparisonMatrix⁻¹ := by
  obtain ⟨hH, hdiag⟩ := isHPlusMatrix_iff.mp hA
  have hmax : maxNormalizedOffDiag (fun _ : Fin 1 ↦ A) = A.jacobiIter.entrywiseAbs := by
    ext s t
    rw [maxNormalizedOffDiag_def, entrywiseMaxMatrix_apply,
      inv_diagPart_mul_entrywiseAbs_offDiagNegPart_eq_entrywiseAbs_jacobiIter hdiag]
    simp
  have hρ : perronRoot (maxNormalizedOffDiag (fun _ : Fin 1 ↦ A)) < 1 := by
    rw [hmax]
    exact hH.perronRoot_entrywiseAbs_jacobiIter_lt_one
  refine ⟨hmax, hρ, ?_⟩
  rw [gammaMatrix_def, hmax, inv_diagPart_eq_diagonal_inv (fun s ↦ (hdiag s).ne')]
  symm
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.comparisonMatrix_eq_diag_mul_one_sub_entrywiseAbs_jacobiIter
    (fun s ↦ (hdiag s).ne')]
  have hdetJ : IsUnit (1 - A.jacobiIter.entrywiseAbs).det := by
    have h1 :
        IsUnit ((1 : ℝ) • (1 : Matrix ι ι ℝ) - A.jacobiIter.entrywiseAbs) ∧
          ((1 : ℝ) • (1 : Matrix ι ι ℝ) - A.jacobiIter.entrywiseAbs)⁻¹.IsEntrywiseNonneg :=
      ((Matrix.tfae_perronRoot_lt (Matrix.entrywiseAbs_isEntrywiseNonneg _)
        zero_lt_one).out 1 3).mp hH.perronRoot_entrywiseAbs_jacobiIter_lt_one
    have hu := h1.1
    rw [one_smul] at hu
    exact (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hassoc : (Matrix.diagonal (fun s ↦ ‖A s s‖) * (1 - A.jacobiIter.entrywiseAbs)) *
      ((1 - A.jacobiIter.entrywiseAbs)⁻¹ * Matrix.diagonal (fun s ↦ (A s s)⁻¹)) =
      Matrix.diagonal (fun s ↦ ‖A s s‖) *
        ((1 - A.jacobiIter.entrywiseAbs) * (1 - A.jacobiIter.entrywiseAbs)⁻¹) *
        Matrix.diagonal (fun s ↦ (A s s)⁻¹) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.mul_nonsing_inv _ hdetJ, mul_one, Matrix.diagonal_mul_diagonal]
  ext s t
  by_cases hst : s = t
  · subst hst
    simp [Real.norm_eq_abs, abs_of_pos (hdiag s), mul_inv_cancel₀ (hdiag s).ne']
  · simp [hst]

/-- **Remark 3.5** (`Perturbation_bounds_of_EVLCP.tex:798-802`): for $k = 1$ and an $H_+$-matrix
$M_1 = A$, Corollary 3.1(ii) directly reduces to Theorem 2.5 of Chen and Xiang (`\cite{Chen07}`),
namely $\beta_p(A) \le \|\langle A \rangle^{-1}\|_p$. -/
theorem remark_3_5 (p : ℝ≥0∞) [Fact (1 ≤ p)] {A : Matrix ι ι ℝ}
    (hA : IsHPlusMatrix A) :
    HasRowWProperty (vlcpBlockMatrix (fun _ : Fin 1 ↦ A)) ∧
      tildeGammaConst p (fun _ : Fin 1 ↦ A) 0 = matLpNorm p A.comparisonMatrix⁻¹ ∧
      betaConst p A ≤ matLpNorm p A.comparisonMatrix⁻¹ := by
  obtain ⟨_, hρ, hgamma⟩ := gammaMatrix_fin_one_eq_comparisonMatrix_inv hA
  have hdiag : ∀ (i : Fin 1) (s : ι), 0 < (fun _ : Fin 1 ↦ A) i s s :=
    fun _ s ↦ (isHPlusMatrix_iff.mp hA).2 s
  obtain ⟨hW, hbound⟩ := corollary_3_1 p hdiag hρ
  have htg : tildeGammaConst p (fun _ : Fin 1 ↦ A) 0 = matLpNorm p A.comparisonMatrix⁻¹ := by
    rw [tildeGammaConst_def, hgamma]
  refine ⟨hW, htg, ?_⟩
  rw [betaConst_eq_tildeAlphaConst_fin_one p A, ← htg]
  exact hbound 0

end Case1

end Papers.arxiv_2210_01268
