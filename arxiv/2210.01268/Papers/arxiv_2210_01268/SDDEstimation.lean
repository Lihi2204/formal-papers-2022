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

/-!
# Estimations of $\alpha_i(\mathbf{M})$ and $\tilde{\alpha}_i(\mathbf{M})$: Case 2 (Section 3.2.2)

This module formalizes Case 2 (strictly diagonally dominant matrices) of the computable upper bounds
for the EVLCP and VLCP $\ell_\infty$ perturbation quantities $(\alpha_i(\mathbf{M}))_\infty$ and
$(\tilde{\alpha}_i(\mathbf{M}))_\infty$ from Section 3.2.2 of Wu, Li, and Wang
(`arXiv:2210.01268v1`):

* `Papers.arxiv_2210_01268.lemma_3_4`: if each $M_i$ in $\mathbf{M} = (M_0, \dots, M_k)$ is
  strictly row diagonally dominant and the $s$-th diagonal entries of all $M_i$ have the same sign
  for each $s$, then $S_{\mathbf{M}}(D)$ is strictly row diagonally dominant for every
  $D \in \mathcal{D}$ and $\mathbf{M}$ has the row $\mathcal{W}$-property.
* `Papers.arxiv_2210_01268.theorem_3_5`: under the assumptions of Lemma 3.4,
  $(\alpha_\ell(\mathbf{M}))_\infty \le \delta_\ell =
  (\min_{s \in N} (\langle M_\ell \rangle e)_s)^{-1}$ for all $\ell \in \{0, \dots, k\}$.
* `Papers.arxiv_2210_01268.corollary_3_2`: specialization of Lemma 3.4 and Theorem 3.5 to
  $\mathrm{VLCP}(\mathbf{M}, \mathbf{q})$ with strictly diagonally dominant blocks of positive
  diagonal entries, yielding $(\tilde{\alpha}_\ell(\mathbf{M}))_\infty \le \tilde{\delta}_\ell$.
* `Papers.arxiv_2210_01268.remark_3_6_part1` and
  `Papers.arxiv_2210_01268.remark_3_6_part2`: concrete $2 \times 2$ and $3 \times 3$ block matrix
  examples demonstrating that the conditions of Lemma 3.3 and Lemma 3.4 are mutually independent.
-/

public section

namespace Papers.arxiv_2210_01268

open Matrix
open scoped ENNReal NNReal BigOperators

/-! ### Section 3.2.2: Case 2 — Strictly Diagonally Dominant Matrices -/

section Case2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Lower bound $\langle S_{\mathbf{M}}(D) \rangle e \ge \sum_{i=0}^k D_i \langle M_i \rangle e$
from the proof of Lemma 3.4 (`Perturbation_bounds_of_EVLCP.tex:820-825`). -/
theorem comparisonMatrix_weightedSumMatrix_mulVec_onesVec_ge {k : ℕ}
    {M : Fin (k + 1) → Matrix ι ι ℝ} (hsign : ∀ i j s, 0 < M i s s * M j s s)
    {d : Fin (k + 1) → (ι → ℝ)} (hd : d ∈ weightSimplexSet ι k) (s : ι) :
    ∑ i : Fin (k + 1), d i s * ((M i).comparisonMatrix *ᵥ onesVec ι) s ≤
      ((weightedSumMatrix M (diagOfWeights d)).comparisonMatrix *ᵥ onesVec ι) s := by
  rw [mem_weightSimplexSet_iff] at hd
  set S : Matrix ι ι ℝ := weightedSumMatrix M (diagOfWeights d)
  have hdiag_abs : |S s s| = ∑ i : Fin (k + 1), d i s * |M i s s| := by
    dsimp [S]
    rw [weightedSumMatrix_diagOfWeights_apply]
    have h0 : M 0 s s ≠ 0 := fun h ↦ by
      have hp := hsign 0 0 s; rw [h, zero_mul] at hp; exact lt_irrefl 0 hp
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · have hall : ∀ i : Fin (k + 1), M i s s < 0 := fun i ↦ by
        by_contra hge; push Not at hge
        linarith [hsign 0 i s, mul_nonpos_of_nonpos_of_nonneg hneg.le hge]
      have hsum_nonpos : ∑ i : Fin (k + 1), d i s * M i s s ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hd.1 i s).1 (hall i).le
      rw [abs_of_nonpos hsum_nonpos, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_neg (hall i), mul_neg]
    · have hall : ∀ i : Fin (k + 1), 0 < M i s s := fun i ↦ by
        by_contra hle; push Not at hle
        linarith [hsign 0 i s, mul_nonpos_of_nonneg_of_nonpos hpos.le hle]
      have hsum_nonneg : 0 ≤ ∑ i : Fin (k + 1), d i s * M i s s :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd.1 i s).1 (hall i).le
      rw [abs_of_nonneg hsum_nonneg]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_pos (hall i)]
  have hoff : ∀ t : ι, t ≠ s → -∑ i : Fin (k + 1), d i s * |M i s t| ≤ -|S s t| := fun t _ ↦ by
    rw [neg_le_neg_iff]
    dsimp [S]
    rw [weightedSumMatrix_diagOfWeights_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (hd.1 i s).1]
  have hpoint : ∀ t : ι, ∑ i : Fin (k + 1), d i s * (M i).comparisonMatrix s t ≤
      S.comparisonMatrix s t := fun t ↦ by
    by_cases hst : s = t
    · subst hst; simp [comparisonMatrix_apply_self, Real.norm_eq_abs, hdiag_abs]
    · simp only [comparisonMatrix_apply_ne _ hst, Real.norm_eq_abs, mul_neg,
        Finset.sum_neg_distrib]
      exact hoff t (Ne.symm hst)
  calc
    ∑ i : Fin (k + 1), d i s * ((M i).comparisonMatrix *ᵥ onesVec ι) s
      = ∑ t : ι, ∑ i : Fin (k + 1), d i s * (M i).comparisonMatrix s t := by
        simp only [mulVec, dotProduct, onesVec_apply, mul_one, Finset.mul_sum]
        rw [Finset.sum_comm]
    _ ≤ ∑ t : ι, S.comparisonMatrix s t := Finset.sum_le_sum fun t _ ↦ hpoint t
    _ = (S.comparisonMatrix *ᵥ onesVec ι) s := by simp [mulVec, dotProduct, onesVec_apply]

/-- Under the hypotheses of Lemma 3.4, $S_{\mathbf{M}}(D)$ is strictly row diagonally dominant for
every $D \in \mathcal{D}$. -/
theorem isStrictlyRowDiagDominant_weightedSumMatrix {k : ℕ}
    {M : Fin (k + 1) → Matrix ι ι ℝ} (hSDD : ∀ i, (M i).IsStrictlyRowDiagDominant)
    (hsign : ∀ i j s, 0 < M i s s * M j s s)
    {D : Fin (k + 1) → Matrix ι ι ℝ} (hD : D ∈ diagPartitionSet ι k) :
    (weightedSumMatrix M D).IsStrictlyRowDiagDominant := by
  obtain ⟨d, hd, rfl⟩ := mem_diagPartitionSet_iff_exists_weights.mp hD
  rw [isStrictlyRowDiagDominant_iff_comparisonMatrix_mulVec_pos]
  intro s
  have hge := comparisonMatrix_weightedSumMatrix_mulVec_onesVec_ge hsign hd s
  rw [mem_weightSimplexSet_iff] at hd
  have hpos_i : ∀ i : Fin (k + 1), 0 < ((M i).comparisonMatrix *ᵥ onesVec ι) s := fun i ↦ by
    simpa [onesVec_def] using
      (isStrictlyRowDiagDominant_iff_comparisonMatrix_mulVec_pos.mp (hSDD i)) s
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun i : Fin (k + 1) ↦ ((M i).comparisonMatrix *ᵥ onesVec ι) s)
  have hm : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hpos_i i
  have hsum_pos : 0 < ∑ i : Fin (k + 1), d i s * ((M i).comparisonMatrix *ᵥ onesVec ι) s := by
    calc
      0 < m := hm
      _ = ∑ i : Fin (k + 1), d i s * m := by rw [← Finset.sum_mul, hd.2 s, one_mul]
      _ ≤ ∑ i : Fin (k + 1), d i s * ((M i).comparisonMatrix *ᵥ onesVec ι) s :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (Finset.inf'_le (fun j : Fin (k + 1) ↦ ((M j).comparisonMatrix *ᵥ onesVec ι) s)
            (Finset.mem_univ i)) (hd.1 i s).1
  rw [← onesVec_def]
  exact hsum_pos.trans_le hge

/-- Under the hypotheses of Lemma 3.4, $\mathbf{M}$ has the row $\mathcal{W}$-property. -/
theorem hasRowWProperty_of_isStrictlyRowDiagDominant {k : ℕ}
    {M : Fin (k + 1) → Matrix ι ι ℝ} (hSDD : ∀ i, (M i).IsStrictlyRowDiagDominant)
    (hsign : ∀ i j s, 0 < M i s s * M j s s) :
    HasRowWProperty M := by
  rw [lemma_2_2]
  intro D hD
  exact (isStrictlyRowDiagDominant_weightedSumMatrix hSDD hsign hD).isHMatrix.isUnit

/-- **Lemma 3.4** (`Perturbation_bounds_of_EVLCP.tex:808-827`): if each $M_i$ in
$\mathbf{M} = (M_0, \dots, M_k)$ is a strictly row diagonally dominant matrix with the $s$-th
diagonal entries having the same sign for each $s$, then $S_{\mathbf{M}}(D)$ is strictly row
diagonally dominant for every $D \in \mathcal{D}$ and $\mathbf{M}$ has the row
$\mathcal{W}$-property. -/
theorem lemma_3_4 {k : ℕ} {M : Fin (k + 1) → Matrix ι ι ℝ}
    (hSDD : ∀ i, (M i).IsStrictlyRowDiagDominant)
    (hsign : ∀ i j s, 0 < M i s s * M j s s) :
    (∀ D ∈ diagPartitionSet ι k, (weightedSumMatrix M D).IsStrictlyRowDiagDominant) ∧
      HasRowWProperty M :=
  ⟨fun _ hD ↦ isStrictlyRowDiagDominant_weightedSumMatrix hSDD hsign hD,
    hasRowWProperty_of_isStrictlyRowDiagDominant hSDD hsign⟩

/-- **Theorem 3.5** (`Perturbation_bounds_of_EVLCP.tex:829-869`): under the
assumptions of Lemma 3.4, for every $\ell \in \{0, 1, \dots, k\}$,
$(\alpha_\ell(\mathbf{M}))_\infty \le \delta_\ell$, where
$\delta_\ell = \frac{1}{\min_{s \in N} (\langle M_\ell \rangle e)_s}$. -/
theorem theorem_3_5 [Nonempty ι] {k : ℕ}
    {M : Fin (k + 1) → Matrix ι ι ℝ} (hSDD : ∀ i, (M i).IsStrictlyRowDiagDominant)
    (hsign : ∀ i j s, 0 < M i s s * M j s s) (l : Fin (k + 1)) :
    alphaInftyConst M l ≤ deltaConst M l := by
  rw [alphaInftyConst_def, alphaConst_def]
  have hpos_margin : ∀ i : Fin (k + 1), ∀ s : ι,
      0 < ((M i).comparisonMatrix *ᵥ onesVec ι) s := fun i s ↦ by
    simpa [onesVec_def] using
      (isStrictlyRowDiagDominant_iff_comparisonMatrix_mulVec_pos.mp (hSDD i)) s
  let rl : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun s : ι ↦ ((M l).comparisonMatrix *ᵥ onesVec ι) s)
  have hrl_pos : 0 < rl :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun s _ ↦ hpos_margin l s
  have hdelta_eq : deltaConst M l = 1 / rl := by rw [deltaConst_def, one_div]
  let rmin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (k + 1) ↦
    Finset.univ.inf' Finset.univ_nonempty (fun s : ι ↦ ((M i).comparisonMatrix *ᵥ onesVec ι) s))
  have hrmin_pos : 0 < rmin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun s _ ↦ hpos_margin i s
  obtain ⟨D₀, hD₀⟩ := diagPartitionSet_nonempty (ι := ι) k
  refine csSup_le ⟨_, ⟨D₀, hD₀, rfl⟩⟩ ?_
  rintro _ ⟨D, hD, rfl⟩
  have hdetS : IsUnit (weightedSumMatrix M D).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      ((lemma_2_2 M).mp (hasRowWProperty_of_isStrictlyRowDiagDominant hSDD hsign) D hD)
  obtain ⟨d, hd, hD_eq⟩ := mem_diagPartitionSet_iff_exists_weights.mp hD
  have hd_mem := hd
  rw [mem_weightSimplexSet_iff] at hd
  dsimp only
  rw [matLpNorm_def, hdelta_eq]
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg zero_le_one hrl_pos.le) fun x ↦ ?_
  have hx_norm : ‖x‖ = ‖WithLp.ofLp x‖ := by
    change ‖WithLp.toLp ⊤ (WithLp.ofLp x)‖ = ‖WithLp.ofLp x‖
    rw [← vecLpNorm_def, vecLpNorm_top]
  rw [matLpLin_apply, ← vecLpNorm_def, vecLpNorm_top, hx_norm]
  set v : ι → ℝ := WithLp.ofLp x
  set S : Matrix ι ι ℝ := weightedSumMatrix M D
  set u : ι → ℝ := (S⁻¹ * D l) *ᵥ v
  obtain ⟨s₀, _, hs₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun s : ι ↦ |u s|)
  have hu_norm : ‖u‖ = |u s₀| := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg (u s₀))).mpr fun s ↦ ?_)
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u s₀)
    rw [Real.norm_eq_abs, ← hs₀]
    exact Finset.le_sup' (fun t : ι ↦ |u t|) (Finset.mem_univ s)
  have hSu : S *ᵥ u = D l *ᵥ v := by
    dsimp [u]
    rw [mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetS, Matrix.one_mul]
  have hSu_s₀ : |(S *ᵥ u) s₀| ≤ d l s₀ * ‖v‖ := by
    rw [hSu, hD_eq, diagOfWeights_def, mulVec_diagonal, abs_mul, abs_of_nonneg (hd.1 l s₀).1]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v s₀) (hd.1 l s₀).1
  have hcomp_u : ((S.comparisonMatrix *ᵥ onesVec ι) s₀) * |u s₀| ≤ |(S *ᵥ u) s₀| := by
    refine le_trans ?_ (S.comparisonMatrix_mulVec_abs_le u s₀)
    simp only [mulVec, dotProduct, onesVec_apply, mul_one, Real.norm_eq_abs, Finset.sum_mul]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    by_cases hst : s₀ = t
    · subst hst; exact le_rfl
    · rw [comparisonMatrix_apply_ne _ hst, Real.norm_eq_abs]
      have hle_t : |u t| ≤ |u s₀| := by
        rw [← hs₀]; exact Finset.le_sup' (fun r : ι ↦ |u r|) (Finset.mem_univ t)
      nlinarith [abs_nonneg (S s₀ t)]
  have hmargin_ge : d l s₀ * rl + (1 - d l s₀) * rmin ≤ (S.comparisonMatrix *ᵥ onesVec ι) s₀ := by
    have hge : ∑ i : Fin (k + 1), d i s₀ * ((M i).comparisonMatrix *ᵥ onesVec ι) s₀ ≤
        (S.comparisonMatrix *ᵥ onesVec ι) s₀ := by
      dsimp [S]; rw [hD_eq]
      exact comparisonMatrix_weightedSumMatrix_mulVec_onesVec_ge hsign hd_mem s₀
    refine le_trans ?_ hge
    have h1 : 1 - d l s₀ = ∑ i ∈ Finset.univ.erase l, d i s₀ := by
      have hsum := hd.2 s₀
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at hsum
      linarith
    rw [h1, Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
    refine add_le_add
      (mul_le_mul_of_nonneg_left
        (Finset.inf'_le (fun s : ι ↦ ((M l).comparisonMatrix *ᵥ onesVec ι) s)
          (Finset.mem_univ s₀)) (hd.1 l s₀).1)
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (le_trans
          (Finset.inf'_le (fun j : Fin (k + 1) ↦ Finset.univ.inf' Finset.univ_nonempty
            (fun s : ι ↦ ((M j).comparisonMatrix *ᵥ onesVec ι) s)) (Finset.mem_univ i))
          (Finset.inf'_le (fun s : ι ↦ ((M i).comparisonMatrix *ᵥ onesVec ι) s)
            (Finset.mem_univ s₀)))
        (hd.1 i s₀).1)
  have hden_pos : 0 < d l s₀ * rl + (1 - d l s₀) * rmin := by
    rcases eq_or_lt_of_le (hd.1 l s₀).1 with h0 | hpos
    · rw [← h0, zero_mul, sub_zero, zero_add, one_mul]; exact hrmin_pos
    · exact add_pos_of_pos_of_nonneg (mul_pos hpos hrl_pos)
        (mul_nonneg (sub_nonneg.mpr (hd.1 l s₀).2) hrmin_pos.le)
  have hu_le : |u s₀| ≤ (d l s₀ / (d l s₀ * rl + (1 - d l s₀) * rmin)) * ‖v‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos, mul_comm]
    exact (mul_le_mul_of_nonneg_right hmargin_ge (abs_nonneg _)).trans (hcomp_u.trans hSu_s₀)
  rw [hu_norm]
  exact hu_le.trans (mul_le_mul_of_nonneg_right
    (lemma_2_4 hrl_pos hrmin_pos.le (hd.1 l s₀)) (norm_nonneg v))

/-- Alias for `theorem_3_5`: $(\alpha_\ell(\mathbf{M}))_\infty \le \delta_\ell$. -/
theorem alphaInftyConst_le_deltaConst [Nonempty ι] {k : ℕ}
    {M : Fin (k + 1) → Matrix ι ι ℝ} (hSDD : ∀ i, (M i).IsStrictlyRowDiagDominant)
    (hsign : ∀ i j s, 0 < M i s s * M j s s) (l : Fin (k + 1)) :
    alphaInftyConst M l ≤ deltaConst M l :=
  theorem_3_5 hSDD hsign l

/-- The identity matrix $I$ is strictly row diagonally dominant. -/
theorem isStrictlyRowDiagDominant_one :
    (1 : Matrix ι ι ℝ).IsStrictlyRowDiagDominant := by
  rw [isStrictlyRowDiagDominant_iff_comparisonMatrix_mulVec_pos]
  intro s
  simp [Matrix.comparisonMatrix_one]

/-- Every block of $\mathrm{vlcpBlockMatrix}\ M = (I, M_1, \dots, M_k)$ is strictly row diagonally
dominant whenever $M_1, \dots, M_k$ are strictly row diagonally dominant. -/
theorem vlcpBlockMatrix_isStrictlyRowDiagDominant {k : ℕ} {M : Fin k → Matrix ι ι ℝ}
    (hSDD : ∀ i, (M i).IsStrictlyRowDiagDominant) (j : Fin (k + 1)) :
    (vlcpBlockMatrix M j).IsStrictlyRowDiagDominant := by
  refine Fin.cases ?_ ?_ j
  · rw [vlcpBlockMatrix_zero]
    exact isStrictlyRowDiagDominant_one
  · intro i
    rw [vlcpBlockMatrix_succ]
    exact hSDD i

/-- For $\mathrm{vlcpBlockMatrix}\ M = (I, M_1, \dots, M_k)$ and $1 \le \ell \le k$,
$\delta_\ell((I, M_1, \dots, M_k)) = \tilde{\delta}_\ell(M)$. -/
theorem deltaConst_vlcpBlockMatrix_succ [Nonempty ι] {k : ℕ}
    (M : Fin k → Matrix ι ι ℝ) (l : Fin k) :
    deltaConst (vlcpBlockMatrix M) l.succ = tildeDeltaConst M l := by
  rw [deltaConst_def, tildeDeltaConst_def, vlcpBlockMatrix_succ]

/-- **Corollary 3.2** (`Perturbation_bounds_of_EVLCP.tex:931-949`): let each $M_i$ in
$\mathbf{M} = (I, M_1, \dots, M_k)$ be a strictly row diagonally dominant matrix with positive
diagonal entries. Then:
1. for every $D \in \mathcal{D}$, $S_{\mathbf{M}}^v(D)$ is a strictly row diagonally dominant matrix
   with positive diagonal entries, and $\mathbf{M} = (I, M_1, \dots, M_k)$ has the row
   $\mathcal{W}$-property;
2. for every $\ell \in \{1, \dots, k\}$, $(\tilde{\alpha}_\ell(\mathbf{M}))_\infty \le
   \tilde{\delta}_\ell$. -/
theorem corollary_3_2 [Nonempty ι] {k : ℕ} {M : Fin k → Matrix ι ι ℝ}
    (hSDD : ∀ i, (M i).IsStrictlyRowDiagDominant)
    (hdiag : ∀ i s, 0 < M i s s) :
    (∀ D ∈ diagPartitionSet ι k,
      (weightedSumMatrix (vlcpBlockMatrix M) D).IsStrictlyRowDiagDominant ∧
        ∀ s, 0 < weightedSumMatrix (vlcpBlockMatrix M) D s s) ∧
      HasRowWProperty (vlcpBlockMatrix M) ∧
      ∀ l : Fin k, tildeAlphaInftyConst M l ≤ tildeDeltaConst M l := by
  have hSDD_v : ∀ j, (vlcpBlockMatrix M j).IsStrictlyRowDiagDominant :=
    vlcpBlockMatrix_isStrictlyRowDiagDominant hSDD
  have hdiag_v : ∀ j s, 0 < vlcpBlockMatrix M j s s :=
    vlcpBlockMatrix_diag_pos hdiag
  have hsign_v : ∀ i j s, 0 < vlcpBlockMatrix M i s s * vlcpBlockMatrix M j s s :=
    fun i j s ↦ mul_pos (hdiag_v i s) (hdiag_v j s)
  obtain ⟨hS_sdd, hW⟩ := lemma_3_4 hSDD_v hsign_v
  refine ⟨fun D hD ↦ ⟨hS_sdd D hD, weightedSumMatrix_diag_pos hdiag_v hD⟩, hW, fun l ↦ ?_⟩
  have h35 := theorem_3_5 hSDD_v hsign_v l.succ
  rwa [tildeAlphaInftyConst_def, tildeAlphaConst_def, ← alphaInftyConst_def,
    ← deltaConst_vlcpBlockMatrix_succ]

/-! ### Remark 3.6: Mutual Independence of the Conditions in Lemmas 3.3 and 3.4 -/

/-- The first $2 \times 2$ matrix $M_0 = \begin{bmatrix} 1 & 0 \\ -1 & 1 \end{bmatrix}$ from
Remark 3.6 (`Perturbation_bounds_of_EVLCP.tex:955-963`). -/
def remark36Part1M0 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; -1, 1]

theorem remark36Part1M0_def : remark36Part1M0 = !![(1 : ℝ), 0; -1, 1] := by rfl

/-- The second $2 \times 2$ matrix $M_1 = \begin{bmatrix} 2 & 0 \\ 3 & 2 \end{bmatrix}$ from
Remark 3.6 (`Perturbation_bounds_of_EVLCP.tex:955-963`). -/
def remark36Part1M1 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2, 0; 3, 2]

theorem remark36Part1M1_def : remark36Part1M1 = !![(2 : ℝ), 0; 3, 2] := by rfl

/-- The block matrix $\mathbf{M} = (M_0, M_1)$ from the first example of Remark 3.6. -/
def remark36Part1M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![remark36Part1M0, remark36Part1M1]

theorem remark36Part1M_def : remark36Part1M = ![remark36Part1M0, remark36Part1M1] := by rfl

/-- **Remark 3.6, Part 1** (`Perturbation_bounds_of_EVLCP.tex:952-971`): for
$M_0 = \begin{bmatrix} 1 & 0 \\ -1 & 1 \end{bmatrix}$ and
$M_1 = \begin{bmatrix} 2 & 0 \\ 3 & 2 \end{bmatrix}$, all diagonal entries are positive and
$\rho(\max\{\Lambda_0^{-1} |C_0|, \Lambda_1^{-1} |C_1|\}) = 0 < 1$ (so $\mathbf{M}$ satisfies
the conditions of Lemma 3.3 and has the row $\mathcal{W}$-property), whereas neither $M_0$ nor $M_1$
is strictly row diagonally dominant (so $\mathbf{M}$ does not satisfy the conditions of
Lemma 3.4). -/
theorem remark_3_6_part1 :
    (∀ i s, 0 < remark36Part1M i s s) ∧
      perronRoot (maxNormalizedOffDiag remark36Part1M) = 0 ∧
      perronRoot (maxNormalizedOffDiag remark36Part1M) < 1 ∧
      HasRowWProperty remark36Part1M ∧
      ¬ remark36Part1M0.IsStrictlyRowDiagDominant ∧
      ¬ remark36Part1M1.IsStrictlyRowDiagDominant := by
  have hdiag : ∀ i s, 0 < remark36Part1M i s s := fun i s ↦ by
    fin_cases i <;> fin_cases s <;>
      norm_num [remark36Part1M_def, remark36Part1M0_def, remark36Part1M1_def]
  have htri : (maxNormalizedOffDiag remark36Part1M).IsLowerTriangular := by
    intro s t hst
    fin_cases s <;> fin_cases t
    · exact (lt_irrefl _ hst).elim
    · rw [maxNormalizedOffDiag_apply_ne hdiag (by decide)]
      have hsup : Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin 2 ↦ |remark36Part1M i 0 1| / remark36Part1M i 0 0) ≤ 0 := by
        rw [Finset.sup'_le_iff]
        intro i _
        fin_cases i <;>
          norm_num [remark36Part1M_def, remark36Part1M0_def, remark36Part1M1_def]
      have hge : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin 2 ↦ |remark36Part1M i 0 1| / remark36Part1M i 0 0) := by
        rw [← maxNormalizedOffDiag_apply_ne hdiag (by decide)]
        exact maxNormalizedOffDiag_nonneg hdiag 0 1
      exact le_antisymm hsup hge
    · exact (not_lt_of_gt (by decide) hst).elim
    · exact (lt_irrefl _ hst).elim
  have hρ0 : perronRoot (maxNormalizedOffDiag remark36Part1M) = 0 := by
    rw [Matrix.perronRoot_of_isLowerTriangular (maxNormalizedOffDiag_isEntrywiseNonneg hdiag) htri]
    simp [maxNormalizedOffDiag_apply_self]
  have hρ_lt : perronRoot (maxNormalizedOffDiag remark36Part1M) < 1 := by
    rw [hρ0]; exact zero_lt_one
  have hnot0 : ¬ remark36Part1M0.IsStrictlyRowDiagDominant := by
    intro h0
    have hrow1 := h0 1
    simp [Matrix.offDiagRowSum_def, Fin.sum_univ_two, remark36Part1M0_def] at hrow1
  have hnot1 : ¬ remark36Part1M1.IsStrictlyRowDiagDominant := by
    intro h1
    have hrow1 := h1 1
    simp [Matrix.offDiagRowSum_def, Fin.sum_univ_two, remark36Part1M1_def] at hrow1
    norm_num at hrow1
  exact ⟨hdiag, hρ0, hρ_lt, lemma_3_3 hdiag hρ_lt, hnot0, hnot1⟩

/-- The first $3 \times 3$ matrix
$M_0 = \begin{bmatrix} 2 & 1 & 0 \\ 1 & 2 & 0 \\ 0 & 1 & 2 \end{bmatrix}$ from Remark 3.6
(`Perturbation_bounds_of_EVLCP.tex:973-983`). -/
def remark36Part2M0 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2, 1, 0; 1, 2, 0; 0, 1, 2]

theorem remark36Part2M0_def :
    remark36Part2M0 = !![(2 : ℝ), 1, 0; 1, 2, 0; 0, 1, 2] := by rfl

/-- The second $3 \times 3$ matrix
$M_1 = \begin{bmatrix} 2 & 0 & 1 \\ 0 & 2 & 1 \\ 1 & 0 & 2 \end{bmatrix}$ from Remark 3.6
(`Perturbation_bounds_of_EVLCP.tex:973-983`). -/
def remark36Part2M1 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2, 0, 1; 0, 2, 1; 1, 0, 2]

theorem remark36Part2M1_def :
    remark36Part2M1 = !![(2 : ℝ), 0, 1; 0, 2, 1; 1, 0, 2] := by rfl

/-- The block matrix $\mathbf{M} = (M_0, M_1)$ from the second example of Remark 3.6. -/
def remark36Part2M : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![remark36Part2M0, remark36Part2M1]

theorem remark36Part2M_def :
    remark36Part2M = ![remark36Part2M0, remark36Part2M1] := by rfl

private lemma maxNormalizedOffDiag_remark36Part2M_apply_ne {s t : Fin 3} (hst : s ≠ t) :
    maxNormalizedOffDiag remark36Part2M s t = 1 / 2 := by
  have hdiag : ∀ i (r : Fin 3), 0 < remark36Part2M i r r := fun i r ↦ by
    fin_cases i <;> fin_cases r <;>
      norm_num [remark36Part2M_def, remark36Part2M0_def, remark36Part2M1_def]
  rw [maxNormalizedOffDiag_apply_ne hdiag hst]
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro i _
    fin_cases i <;> fin_cases s <;> fin_cases t <;>
      first | contradiction |
        norm_num [remark36Part2M_def, remark36Part2M0_def, remark36Part2M1_def]
  · rw [Finset.le_sup'_iff]
    fin_cases s <;> fin_cases t <;> solve
    | contradiction
    | (refine ⟨0, Finset.mem_univ 0, ?_⟩
       norm_num [remark36Part2M_def, remark36Part2M0_def])
    | (refine ⟨1, Finset.mem_univ 1, ?_⟩
       norm_num [remark36Part2M_def, remark36Part2M1_def])

private lemma maxNormalizedOffDiag_remark36Part2M_mulVec_onesVec :
    maxNormalizedOffDiag remark36Part2M *ᵥ onesVec (Fin 3) = onesVec (Fin 3) := by
  ext s
  rw [mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases s
  · have h01 : maxNormalizedOffDiag remark36Part2M 0 1 = 1 / 2 :=
      maxNormalizedOffDiag_remark36Part2M_apply_ne (by decide)
    have h02 : maxNormalizedOffDiag remark36Part2M 0 2 = 1 / 2 :=
      maxNormalizedOffDiag_remark36Part2M_apply_ne (by decide)
    simp [maxNormalizedOffDiag_apply_self, h01, h02, onesVec_apply]
    ring
  · have h10 : maxNormalizedOffDiag remark36Part2M 1 0 = 1 / 2 :=
      maxNormalizedOffDiag_remark36Part2M_apply_ne (by decide)
    have h12 : maxNormalizedOffDiag remark36Part2M 1 2 = 1 / 2 :=
      maxNormalizedOffDiag_remark36Part2M_apply_ne (by decide)
    simp [maxNormalizedOffDiag_apply_self, h10, h12, onesVec_apply]
    ring
  · have h20 : maxNormalizedOffDiag remark36Part2M 2 0 = 1 / 2 :=
      maxNormalizedOffDiag_remark36Part2M_apply_ne (by decide)
    have h21 : maxNormalizedOffDiag remark36Part2M 2 1 = 1 / 2 :=
      maxNormalizedOffDiag_remark36Part2M_apply_ne (by decide)
    simp [maxNormalizedOffDiag_apply_self, h20, h21, onesVec_apply]
    ring

/-- **Remark 3.6, Part 2** (`Perturbation_bounds_of_EVLCP.tex:971-990`): for the $3 \times 3$
matrices $M_0$ and $M_1$ of Remark 3.6, both $M_0$ and $M_1$ are strictly row diagonally dominant
with positive diagonal entries (so $\mathbf{M}$ satisfies the conditions of Lemma 3.4 and has the
row $\mathcal{W}$-property), whereas
$\rho(\max\{\Lambda_0^{-1} |C_0|, \Lambda_1^{-1} |C_1|\}) = 1$ (so $\mathbf{M}$ does not satisfy
the condition $\rho < 1$ of Lemma 3.3). -/
theorem remark_3_6_part2 :
    (∀ i, (remark36Part2M i).IsStrictlyRowDiagDominant) ∧
      (∀ i j s, 0 < remark36Part2M i s s * remark36Part2M j s s) ∧
      HasRowWProperty remark36Part2M ∧
      perronRoot (maxNormalizedOffDiag remark36Part2M) = 1 ∧
      ¬ perronRoot (maxNormalizedOffDiag remark36Part2M) < 1 := by
  have hdiag : ∀ i (s : Fin 3), 0 < remark36Part2M i s s := fun i s ↦ by
    fin_cases i <;> fin_cases s <;>
      norm_num [remark36Part2M_def, remark36Part2M0_def, remark36Part2M1_def]
  have hsign : ∀ i j (s : Fin 3), 0 < remark36Part2M i s s * remark36Part2M j s s :=
    fun i j s ↦ mul_pos (hdiag i s) (hdiag j s)
  have hSDD : ∀ i, (remark36Part2M i).IsStrictlyRowDiagDominant := fun i s ↦ by
    fin_cases i <;> fin_cases s <;>
      simp [Matrix.offDiagRowSum_def, Fin.sum_univ_three,
        remark36Part2M_def, remark36Part2M0_def, remark36Part2M1_def]
  set W : Matrix (Fin 3) (Fin 3) ℝ := maxNormalizedOffDiag remark36Part2M
  have hW_nn : W.IsEntrywiseNonneg := maxNormalizedOffDiag_isEntrywiseNonneg hdiag
  have hρ_le : perronRoot W ≤ 1 := by
    have h1 : perronRoot W ≤ collatzQuotient W (onesVec (Fin 3)) :=
      Matrix.perronRoot_le_collatzQuotient hW_nn (fun s ↦ by rw [onesVec_apply]; exact zero_lt_one)
    refine h1.trans ?_
    rw [collatzQuotient_def, maxNormalizedOffDiag_remark36Part2M_mulVec_onesVec]
    simp [onesVec_apply]
  have hnot_lt : ¬ perronRoot W < 1 := by
    intro hlt
    have hunit : IsUnit ((1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - W) ∧
        ((1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - W)⁻¹.IsEntrywiseNonneg :=
      ((Matrix.tfae_perronRoot_lt hW_nn zero_lt_one).out 1 3).mp hlt
    have hu := hunit.1
    rw [one_smul] at hu
    have hinj := Matrix.mulVec_injective_of_isUnit hu
    have hzero : (1 - W) *ᵥ onesVec (Fin 3) = (1 - W) *ᵥ 0 := by
      rw [mulVec_zero, sub_mulVec, one_mulVec,
        maxNormalizedOffDiag_remark36Part2M_mulVec_onesVec, sub_self]
    have h10 : onesVec (Fin 3) 0 = (0 : Fin 3 → ℝ) 0 := congrFun (hinj hzero) 0
    simp [onesVec_apply] at h10
  have hρ_eq : perronRoot W = 1 := le_antisymm hρ_le (not_lt.mp hnot_lt)
  exact ⟨hSDD, hsign, hasRowWProperty_of_isStrictlyRowDiagDominant hSDD hsign, hρ_eq, hnot_lt⟩

end Case2

end Papers.arxiv_2210_01268
