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

public import Papers.arxiv_2210_01268.ClassicalLCPBounds
public import Papers.arxiv_2210_01268.SDDEstimation

/-!
# Relative Perturbation Bounds (`arXiv:2210.01268v1`, Section 4)

This module formalizes the relative perturbation bounds for the extended vertical linear
complementarity problem $\mathrm{EVLCP}(\mathbf{M}, \mathbf{q})$ and vertical linear
complementarity problem $\mathrm{VLCP}(\mathbf{M}, \mathbf{q})$ in Section 4 (Theorem 4.1,
Remark 4.1, Corollary 4.1, Theorem 4.2, Remark 4.2) of Wu, Li, and Wang (`arXiv:2210.01268v1`).

## Main declarations

* `Papers.arxiv_2210_01268.theorem_4_1`, `Papers.arxiv_2210_01268.theorem_4_1_eq_42`,
  `Papers.arxiv_2210_01268.theorem_4_1_eq_43`, `Papers.arxiv_2210_01268.theorem_4_1_vlcp`:
  Theorem 4.1 and its intermediate relative perturbation inequalities (4.2) and (4.3).
* `Papers.arxiv_2210_01268.remark_4_1`: Remark 4.1 specializing Theorem 4.1 to $k = 1$,
  $M_0 = I$, $q_0 = 0$, and $M_1$ a $P$-matrix (deriving Theorem 3.1 of Chen and Xiang).
* `Papers.arxiv_2210_01268.corollary_4_1_gamma`,
  `Papers.arxiv_2210_01268.corollary_4_1_delta`: Corollary 4.1 under the positive-diagonal
  comparison hypothesis of Lemma 3.3 ($\xi = \gamma$) and the strict row diagonal dominance
  hypothesis of Lemma 3.4 ($\xi = \delta$).
* `Papers.arxiv_2210_01268.theorem_4_2`: Theorem 4.2 establishing componentwise relative
  perturbation bounds in the $\ell_\infty$ norm for $H_+$-matrix families.
* `Papers.arxiv_2210_01268.remark_4_2`: Remark 4.2 specializing Theorem 4.2 to $k = 1$,
  $M_0 = I$, $q_0 = 0$ (deriving Theorem 3.3 of Chen and Xiang with
  $\gamma_1 = \langle M \rangle^{-1}$).
-/

public section

namespace Papers.arxiv_2210_01268

open Matrix Complementarity
open scoped ENNReal NNReal BigOperators

/-! ### Private Helpers Bridging Section 3 Results -/

section PrivateHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma matLpNorm_inv_weightedSumMatrix_mul_le_alphaConst
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ} {M : Fin (k + 1) → Matrix ι ι ℝ}
    (hM : HasRowWProperty M) {D : Fin (k + 1) → Matrix ι ι ℝ}
    (hD : D ∈ diagPartitionSet ι k) (i : Fin (k + 1)) :
    matLpNorm p ((weightedSumMatrix M D)⁻¹ * D i) ≤ alphaConst p M i :=
  le_alphaConst p hM hD i

private lemma hasRowWProperty_of_perturbation_lt_one (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {k : ℕ} {M M_tilde : Fin (k + 1) → Matrix ι ι ℝ} (hM : HasRowWProperty M)
    (hsum : ∑ i : Fin (k + 1), alphaConst p M i * matLpNorm p (M_tilde i - M i) < 1) :
    HasRowWProperty M_tilde :=
  lemma_3_1_part1 p hM hsum ((mem_perturbationNeighborhood_iff p).mpr le_rfl)

private lemma exists_diagPartitionSet_evlcp_inv_diff {k : ℕ}
    {M M_tilde : Fin (k + 1) → Matrix ι ι ℝ} {q q_tilde : Fin (k + 1) → (ι → ℝ)}
    (hM : HasRowWProperty M) {x y : ι → ℝ}
    (hx : IsEVLCPSolution M q x) (hy : IsEVLCPSolution M_tilde q_tilde y) :
    ∃ D ∈ diagPartitionSet ι k,
      x - y =
        ∑ i : Fin (k + 1),
          ((weightedSumMatrix M D)⁻¹ * D i) *ᵥ ((M_tilde i - M i) *ᵥ (y - x)) +
        ∑ i : Fin (k + 1),
          ((weightedSumMatrix M D)⁻¹ * D i) *ᵥ ((M_tilde i - M i) *ᵥ x + (q_tilde i - q i)) := by
  obtain ⟨D, hD, hEq⟩ := evlcp_solution_sub_eq_sum hM hx hy
  refine ⟨D, hD, hEq.trans ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mulVec_add]
  congr 1
  rw [mulVec_sub, ← add_assoc, sub_add_cancel]

private lemma alphaConst_le_tildeGammaConst (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ}
    {M : Fin (k + 1) → Matrix ι ι ℝ} (hdiag : ∀ i s, 0 < M i s s)
    (hρ : (maxNormalizedOffDiag M).perronRoot < 1) (l : Fin (k + 1)) :
    alphaConst p M l ≤ tildeGammaConst p M l := by
  rw [tildeGammaConst_def]
  exact theorem_3_4 p hdiag hρ l

end PrivateHelpers

/-! ### Section 4: Relative Perturbation Bounds -/

section RelativePerturbationBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Equation (4.2)** (`Perturbation_bounds_of_EVLCP.tex:1028-1033`):
intermediate perturbation bound for $\mathrm{EVLCP}(\mathbf{M}, \mathbf{q})$ and
$\mathrm{EVLCP}(\tilde{\mathbf{M}}, \tilde{\mathbf{q}})$ when
$\sum_{i=0}^k \alpha_i(\mathbf{M}) \|\tilde{M}_i - M_i\|_p \le \eta < 1$. -/
theorem theorem_4_1_eq_42 (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ}
    {M M_tilde : Fin (k + 1) → Matrix ι ι ℝ} {q q_tilde : Fin (k + 1) → (ι → ℝ)}
    {η : ℝ} (hM : HasRowWProperty M)
    (hΔM_sum : ∑ i : Fin (k + 1), alphaConst p M i * matLpNorm p (M_tilde i - M i) ≤ η)
    (hη : η < 1) {x y : ι → ℝ}
    (hx : IsEVLCPSolution M q x) (hy : IsEVLCPSolution M_tilde q_tilde y) :
    vecLpNorm p (y - x) ≤
      (1 / (1 - η)) *
        ((∑ i : Fin (k + 1), alphaConst p M i * matLpNorm p (M_tilde i - M i)) *
          vecLpNorm p x +
        ∑ i : Fin (k + 1), alphaConst p M i * vecLpNorm p (q_tilde i - q i)) := by
  obtain ⟨D, hD, hxy_eq⟩ := exists_diagPartitionSet_evlcp_inv_diff hM hx hy
  have hterm1 : vecLpNorm p (∑ i : Fin (k + 1),
        ((weightedSumMatrix M D)⁻¹ * D i) *ᵥ ((M_tilde i - M i) *ᵥ (y - x))) ≤
      η * vecLpNorm p (y - x) := by
    calc
      vecLpNorm p (∑ i : Fin (k + 1),
          ((weightedSumMatrix M D)⁻¹ * D i) *ᵥ ((M_tilde i - M i) *ᵥ (y - x)))
        ≤ ∑ i : Fin (k + 1),
            vecLpNorm p (((weightedSumMatrix M D)⁻¹ * D i) *ᵥ ((M_tilde i - M i) *ᵥ (y - x))) :=
        vecLpNorm_sum_le p Finset.univ _
      _ ≤ ∑ i : Fin (k + 1),
            (alphaConst p M i * matLpNorm p (M_tilde i - M i)) * vecLpNorm p (y - x) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine (vecLpNorm_mulVec_le p _ _).trans ?_
        refine (mul_le_mul (matLpNorm_inv_weightedSumMatrix_mul_le_alphaConst p hM hD i)
          (vecLpNorm_mulVec_le p _ _) (vecLpNorm_nonneg p _) (alphaConst_nonneg p M i)).trans_eq ?_
        ring
      _ = (∑ i : Fin (k + 1), alphaConst p M i * matLpNorm p (M_tilde i - M i)) *
            vecLpNorm p (y - x) := (Finset.sum_mul _ _ _).symm
      _ ≤ η * vecLpNorm p (y - x) :=
        mul_le_mul_of_nonneg_right hΔM_sum (vecLpNorm_nonneg p _)
  have hterm2 : vecLpNorm p (∑ i : Fin (k + 1),
        ((weightedSumMatrix M D)⁻¹ * D i) *ᵥ ((M_tilde i - M i) *ᵥ x + (q_tilde i - q i))) ≤
      (∑ i : Fin (k + 1), alphaConst p M i * matLpNorm p (M_tilde i - M i)) * vecLpNorm p x +
        ∑ i : Fin (k + 1), alphaConst p M i * vecLpNorm p (q_tilde i - q i) := by
    calc
      vecLpNorm p (∑ i : Fin (k + 1),
          ((weightedSumMatrix M D)⁻¹ * D i) *ᵥ ((M_tilde i - M i) *ᵥ x + (q_tilde i - q i)))
        ≤ ∑ i : Fin (k + 1), vecLpNorm p
            (((weightedSumMatrix M D)⁻¹ * D i) *ᵥ ((M_tilde i - M i) *ᵥ x + (q_tilde i - q i))) :=
        vecLpNorm_sum_le p Finset.univ _
      _ ≤ ∑ i : Fin (k + 1),
            ((alphaConst p M i * matLpNorm p (M_tilde i - M i)) * vecLpNorm p x +
              alphaConst p M i * vecLpNorm p (q_tilde i - q i)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 : vecLpNorm p (((weightedSumMatrix M D)⁻¹ * D i) *ᵥ
              ((M_tilde i - M i) *ᵥ x + (q_tilde i - q i))) ≤
            alphaConst p M i * vecLpNorm p ((M_tilde i - M i) *ᵥ x + (q_tilde i - q i)) :=
          (vecLpNorm_mulVec_le p _ _).trans
            (mul_le_mul_of_nonneg_right
              (matLpNorm_inv_weightedSumMatrix_mul_le_alphaConst p hM hD i)
              (vecLpNorm_nonneg p _))
        have h2 : vecLpNorm p ((M_tilde i - M i) *ᵥ x + (q_tilde i - q i)) ≤
            matLpNorm p (M_tilde i - M i) * vecLpNorm p x + vecLpNorm p (q_tilde i - q i) :=
          (vecLpNorm_add_le p _ _).trans (add_le_add (vecLpNorm_mulVec_le p _ _) le_rfl)
        exact (h1.trans (mul_le_mul_of_nonneg_left h2 (alphaConst_nonneg p M i))).trans_eq
          (by ring)
      _ = (∑ i : Fin (k + 1), alphaConst p M i * matLpNorm p (M_tilde i - M i)) * vecLpNorm p x +
            ∑ i : Fin (k + 1), alphaConst p M i * vecLpNorm p (q_tilde i - q i) := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
  have hstep : vecLpNorm p (y - x) ≤ η * vecLpNorm p (y - x) +
      ((∑ i : Fin (k + 1), alphaConst p M i * matLpNorm p (M_tilde i - M i)) * vecLpNorm p x +
        ∑ i : Fin (k + 1), alphaConst p M i * vecLpNorm p (q_tilde i - q i)) := by
    conv_lhs => rw [vecLpNorm_sub_rev p y x, hxy_eq]
    exact (vecLpNorm_add_le p _ _).trans (add_le_add hterm1 hterm2)
  have h1η : 0 < 1 - η := sub_pos.mpr hη
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ h1η, mul_comm]
  linarith

omit [DecidableEq ι] in
/-- **Equation (4.3)** (`Perturbation_bounds_of_EVLCP.tex:1036-1044`):
for any solution $x$ of $\mathrm{EVLCP}(\mathbf{M}, \mathbf{q})$,
$(-q_i)_+ \le (M_i x)_+ \le |M_i x| \le |M_i| |x|$ componentwise, and under
$\|\tilde{q}_i - q_i\|_p \le \epsilon_i \|(-q_i)_+\|_p$ with $\epsilon_i \ge 0$,
$\|\tilde{q}_i - q_i\|_p \le \epsilon_i \|(-q_i)_+\|_p \le \epsilon_i \|(M_i x)_+\|_p \le
\epsilon_i \|M_i\|_p \|x\|_p$. -/
theorem theorem_4_1_eq_43 (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ}
    {M : Fin (k + 1) → Matrix ι ι ℝ} {q q_tilde : Fin (k + 1) → (ι → ℝ)}
    {ε : Fin (k + 1) → ℝ} {x : ι → ℝ} (hx : IsEVLCPSolution M q x)
    (hε : ∀ i, 0 ≤ ε i)
    (hΔq : ∀ i, vecLpNorm p (q_tilde i - q i) ≤ ε i * vecLpNorm p (vecPosPart (-q i)))
    (i : Fin (k + 1)) :
    (∀ s : ι,
      vecPosPart (-q i) s ≤ vecPosPart (M i *ᵥ x) s ∧
      vecPosPart (M i *ᵥ x) s ≤ |(M i *ᵥ x) s| ∧
      |(M i *ᵥ x) s| ≤ ((M i).entrywiseAbs *ᵥ fun t ↦ |x t|) s) ∧
    vecLpNorm p (q_tilde i - q i) ≤ ε i * vecLpNorm p (vecPosPart (-q i)) ∧
    ε i * vecLpNorm p (vecPosPart (-q i)) ≤ ε i * vecLpNorm p (vecPosPart (M i *ᵥ x)) ∧
    ε i * vecLpNorm p (vecPosPart (M i *ᵥ x)) ≤ ε i * matLpNorm p (M i) * vecLpNorm p x := by
  have hnn : ∀ s, 0 ≤ (M i *ᵥ x + q i) s := (isEVLCPSolution_iff.mp hx).1 i
  have hpoint : ∀ s : ι,
      vecPosPart (-q i) s ≤ vecPosPart (M i *ᵥ x) s ∧
      vecPosPart (M i *ᵥ x) s ≤ |(M i *ᵥ x) s| ∧
      |(M i *ᵥ x) s| ≤ ((M i).entrywiseAbs *ᵥ fun t ↦ |x t|) s := fun s ↦ by
    have h1 : -q i s ≤ (M i *ᵥ x) s := by
      have hs := hnn s; simp only [Pi.add_apply] at hs; linarith
    simp only [vecPosPart_apply, Pi.neg_apply]
    refine ⟨max_le_max le_rfl h1, max_le (abs_nonneg _) (le_abs_self _), ?_⟩
    simpa [Real.norm_eq_abs] using (M i).entrywiseAbs_mulVec_le x s
  have hnorm1 : vecLpNorm p (vecPosPart (-q i)) ≤ vecLpNorm p (vecPosPart (M i *ᵥ x)) :=
    vecLpNorm_mono p fun s ↦ by
      rw [abs_of_nonneg (vecPosPart_nonneg _ s), abs_of_nonneg (vecPosPart_nonneg _ s)]
      exact (hpoint s).1
  have hnorm2 : vecLpNorm p (vecPosPart (M i *ᵥ x)) ≤ matLpNorm p (M i) * vecLpNorm p x :=
    (vecLpNorm_mono p fun s ↦ by
      rw [abs_of_nonneg (vecPosPart_nonneg _ s)]; exact (hpoint s).2.1).trans
      (vecLpNorm_mulVec_le p (M i) x)
  refine ⟨hpoint, hΔq i, mul_le_mul_of_nonneg_left hnorm1 (hε i), ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hnorm2 (hε i)

/-- **Section 4, first theorem (Theorem 4.1)** (`Perturbation_bounds_of_EVLCP.tex:1002-1020`):
if $\mathbf{M} = (M_0, \dots, M_k)$ has the row $\mathcal{W}$-property,
$\|\tilde{M}_i - M_i\|_p \le \epsilon_i \|M_i\|_p$,
$\|\tilde{q}_i - q_i\|_p \le \epsilon_i \|(-q_i)_+\|_p$, and
$\eta := \sum_{i=0}^k \epsilon_i \alpha_i(\mathbf{M}) \|M_i\|_p < 1$, then:
(i) $\tilde{\mathbf{M}}$ has the row $\mathcal{W}$-property, and
(ii) for any solutions $x$ of $\mathrm{EVLCP}(\mathbf{M}, \mathbf{q})$ and $y$ of
$\mathrm{EVLCP}(\tilde{\mathbf{M}}, \tilde{\mathbf{q}})$,
$\frac{\|x - y\|_p}{\|x\|_p} \le \frac{2\eta}{1 - \eta}$. -/
theorem theorem_4_1 (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ}
    {M M_tilde : Fin (k + 1) → Matrix ι ι ℝ} {q q_tilde : Fin (k + 1) → (ι → ℝ)}
    {ε : Fin (k + 1) → ℝ} (hM : HasRowWProperty M)
    (hε : ∀ i, 0 ≤ ε i)
    (hΔM : ∀ i, matLpNorm p (M_tilde i - M i) ≤ ε i * matLpNorm p (M i))
    (hΔq : ∀ i, vecLpNorm p (q_tilde i - q i) ≤ ε i * vecLpNorm p (vecPosPart (-q i)))
    (hη : ∑ i : Fin (k + 1), ε i * alphaConst p M i * matLpNorm p (M i) < 1) :
    HasRowWProperty M_tilde ∧
      ∀ x y : ι → ℝ,
        IsEVLCPSolution M q x →
        IsEVLCPSolution M_tilde q_tilde y →
        vecLpNorm p (x - y) ≤
          (2 * (∑ i : Fin (k + 1), ε i * alphaConst p M i * matLpNorm p (M i)) /
            (1 - ∑ i : Fin (k + 1), ε i * alphaConst p M i * matLpNorm p (M i))) *
            vecLpNorm p x ∧
        vecLpNorm p (x - y) / vecLpNorm p x ≤
          2 * (∑ i : Fin (k + 1), ε i * alphaConst p M i * matLpNorm p (M i)) /
            (1 - ∑ i : Fin (k + 1), ε i * alphaConst p M i * matLpNorm p (M i)) := by
  set η : ℝ := ∑ i : Fin (k + 1), ε i * alphaConst p M i * matLpNorm p (M i)
  have hsum_le : ∑ i : Fin (k + 1), alphaConst p M i * matLpNorm p (M_tilde i - M i) ≤ η :=
    Finset.sum_le_sum fun i _ ↦
      (mul_le_mul_of_nonneg_left (hΔM i) (alphaConst_nonneg p M i)).trans_eq (by ring)
  refine ⟨hasRowWProperty_of_perturbation_lt_one p hM (hsum_le.trans_lt hη), fun x y hx hy ↦ ?_⟩
  have h42 := theorem_4_1_eq_42 p hM hsum_le hη hx hy
  have hq_sum : ∑ i : Fin (k + 1), alphaConst p M i * vecLpNorm p (q_tilde i - q i) ≤
      η * vecLpNorm p x := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h43 := theorem_4_1_eq_43 p hx hε hΔq i
    have hqi : vecLpNorm p (q_tilde i - q i) ≤ ε i * matLpNorm p (M i) * vecLpNorm p x :=
      h43.2.1.trans (h43.2.2.1.trans h43.2.2.2)
    exact (mul_le_mul_of_nonneg_left hqi (alphaConst_nonneg p M i)).trans_eq (by ring)
  have h1η : 0 < 1 - η := sub_pos.mpr hη
  have hη_nn : 0 ≤ η := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (hε i) (alphaConst_nonneg p M i)) (matLpNorm_nonneg p (M i))
  have hmul : vecLpNorm p (x - y) ≤ (2 * η / (1 - η)) * vecLpNorm p x := by
    rw [vecLpNorm_sub_rev p x y]
    refine h42.trans ?_
    have hM_x : (∑ i : Fin (k + 1), alphaConst p M i * matLpNorm p (M_tilde i - M i)) *
        vecLpNorm p x ≤ η * vecLpNorm p x :=
      mul_le_mul_of_nonneg_right hsum_le (vecLpNorm_nonneg p x)
    have hinner : (∑ i : Fin (k + 1), alphaConst p M i * matLpNorm p (M_tilde i - M i)) *
          vecLpNorm p x +
        ∑ i : Fin (k + 1), alphaConst p M i * vecLpNorm p (q_tilde i - q i) ≤
        (2 * η) * vecLpNorm p x := by linarith
    exact (mul_le_mul_of_nonneg_left hinner (div_nonneg zero_le_one h1η.le)).trans_eq (by ring)
  refine ⟨hmul, ?_⟩
  rcases eq_or_lt_of_le (vecLpNorm_nonneg p x) with hx0 | hxpos
  · rw [← hx0, div_zero]; exact div_nonneg (mul_nonneg zero_le_two hη_nn) h1η.le
  · exact (div_le_iff₀ hxpos).mpr hmul

/-- **VLCP specialization of Theorem 4.1** (`Perturbation_bounds_of_EVLCP.tex:1069-1071`):
for $\mathrm{VLCP}(\mathbf{M}, \mathbf{q})$ and $\mathrm{VLCP}(\tilde{\mathbf{M}},
\tilde{\mathbf{q}})$ with $\|\tilde{M}_i - M_i\|_p \le \epsilon_i \|M_i\|_p$,
$\|\tilde{q}_i - q_i\|_p \le \epsilon_i \|(-q_i)_+\|_p$, and
$\tilde{\eta} := \sum_{i=1}^k \epsilon_i \tilde{\alpha}_i(\mathbf{M}) \|M_i\|_p < 1$,
$\tilde{\mathbf{M}}$ has the row $\mathcal{W}$-property and
$\frac{\|x - y\|_p}{\|x\|_p} \le \frac{2\tilde{\eta}}{1 - \tilde{\eta}}$. -/
theorem theorem_4_1_vlcp (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ}
    {M M_tilde : Fin k → Matrix ι ι ℝ} {q q_tilde : Fin k → (ι → ℝ)}
    {ε : Fin k → ℝ} (hM : HasRowWProperty (vlcpBlockMatrix M))
    (hε : ∀ i, 0 ≤ ε i)
    (hΔM : ∀ i, matLpNorm p (M_tilde i - M i) ≤ ε i * matLpNorm p (M i))
    (hΔq : ∀ i, vecLpNorm p (q_tilde i - q i) ≤ ε i * vecLpNorm p (vecPosPart (-q i)))
    (hη : ∑ i : Fin k, ε i * tildeAlphaConst p M i * matLpNorm p (M i) < 1) :
    HasRowWProperty (vlcpBlockMatrix M_tilde) ∧
      ∀ x y : ι → ℝ,
        IsVLCPSolution M q x →
        IsVLCPSolution M_tilde q_tilde y →
        vecLpNorm p (x - y) / vecLpNorm p x ≤
          2 * (∑ i : Fin k, ε i * tildeAlphaConst p M i * matLpNorm p (M i)) /
            (1 - ∑ i : Fin k, ε i * tildeAlphaConst p M i * matLpNorm p (M i)) := by
  let ε_ext : Fin (k + 1) → ℝ := Fin.cons 0 ε
  have hε_ext : ∀ j, 0 ≤ ε_ext j := Fin.cases le_rfl hε
  have hΔM_ext : ∀ j,
      matLpNorm p (vlcpBlockMatrix M_tilde j - vlcpBlockMatrix M j) ≤
        ε_ext j * matLpNorm p (vlcpBlockMatrix M j) :=
    Fin.cases (by simp [ε_ext]) (fun i ↦ by simpa [ε_ext] using hΔM i)
  have hΔq_ext : ∀ j,
      vecLpNorm p (vlcpBlockVec q_tilde j - vlcpBlockVec q j) ≤
        ε_ext j * vecLpNorm p (vecPosPart (-vlcpBlockVec q j)) :=
    Fin.cases (by simp [ε_ext]) (fun i ↦ by simpa [ε_ext] using hΔq i)
  have hsum_eq :
      (∑ j : Fin (k + 1),
        ε_ext j * alphaConst p (vlcpBlockMatrix M) j * matLpNorm p (vlcpBlockMatrix M j)) =
      ∑ i : Fin k, ε i * tildeAlphaConst p M i * matLpNorm p (M i) := by
    rw [Fin.sum_univ_succ]; simp [ε_ext, tildeAlphaConst_def]
  have h41 := theorem_4_1 p hM hε_ext hΔM_ext hΔq_ext (hsum_eq.trans_lt hη)
  refine ⟨h41.1, fun x y hx hy ↦ ?_⟩
  rw [isVLCPSolution_def] at hx hy
  simpa [hsum_eq] using (h41.2 x y hx hy).2

/-- **Remark 4.1** (`Perturbation_bounds_of_EVLCP.tex:1074-1077`):
taking $k = 1$, $q_0 = 0$, $M_0 = I$, and $M_1 = M$ a $P$-matrix in Theorem 4.1 recovers
Theorem 3.1 of Chen and Xiang (2007) for $\mathrm{LCP}(M, q)$. -/
theorem remark_4_1 (p : ℝ≥0∞) [Fact (1 ≤ p)] {M M_tilde : Matrix ι ι ℝ}
    {q q_tilde : ι → ℝ} {ε : ℝ} (hM : M.IsPMatrix) (hε : 0 ≤ ε)
    (hΔM : matLpNorm p (M_tilde - M) ≤ ε * matLpNorm p M)
    (hΔq : vecLpNorm p (q_tilde - q) ≤ ε * vecLpNorm p (vecPosPart (-q)))
    (hη : ε * betaConst p M * matLpNorm p M < 1) :
    M_tilde.IsPMatrix ∧
      ∀ x y : ι → ℝ,
        IsLCPSolution M q x →
        IsLCPSolution M_tilde q_tilde y →
        vecLpNorm p (x - y) / vecLpNorm p x ≤
          2 * (ε * betaConst p M * matLpNorm p M) /
            (1 - ε * betaConst p M * matLpNorm p M) := by
  have hW : HasRowWProperty (vlcpBlockMatrix (fun _ : Fin 1 ↦ M)) :=
    (hasRowWProperty_vlcpBlockMatrix_fin_one_iff_isPMatrix M).mpr hM
  have hβ : tildeAlphaConst p (fun _ : Fin 1 ↦ M) 0 = betaConst p M :=
    (betaConst_eq_tildeAlphaConst_fin_one p M).symm
  have hη' : ∑ i : Fin 1, (fun _ ↦ ε) i *
      tildeAlphaConst p (fun _ : Fin 1 ↦ M) i * matLpNorm p M < 1 := by
    simpa [hβ] using hη
  have hvlcp := theorem_4_1_vlcp p
    (M := fun _ : Fin 1 ↦ M) (M_tilde := fun _ : Fin 1 ↦ M_tilde)
    (q := fun _ : Fin 1 ↦ q) (q_tilde := fun _ : Fin 1 ↦ q_tilde)
    (ε := fun _ : Fin 1 ↦ ε) hW (fun _ ↦ hε) (fun _ ↦ hΔM) (fun _ ↦ hΔq) hη'
  refine ⟨(hasRowWProperty_vlcpBlockMatrix_fin_one_iff_isPMatrix M_tilde).mp hvlcp.1,
    fun x y hx hy ↦ ?_⟩
  have hx' : IsVLCPSolution (fun _ : Fin 1 ↦ M) (fun _ : Fin 1 ↦ q) x :=
    (isVLCPSolution_fin_one_iff_isLCPSolution M q x).mpr hx
  have hy' : IsVLCPSolution (fun _ : Fin 1 ↦ M_tilde) (fun _ : Fin 1 ↦ q_tilde) y :=
    (isVLCPSolution_fin_one_iff_isLCPSolution M_tilde q_tilde y).mpr hy
  simpa [hβ] using hvlcp.2 x y hx' hy'

private lemma div_two_mono_on_unit {a b : ℝ} (hab : a ≤ b) (hb : b < 1) :
    2 * a / (1 - a) ≤ 2 * b / (1 - b) := by
  have h1a : 0 < 1 - a := by linarith
  have h1b : 0 < 1 - b := by linarith
  rw [div_le_div_iff₀ h1a h1b]
  nlinarith

/-- **Corollary 4.1 (Case 1, $\xi = \gamma$)** (`Perturbation_bounds_of_EVLCP.tex:1085-1099`):
under the assumptions of Theorem 4.1 and Lemma 3.3 (all diagonal entries of $M_i$
are positive and $\rho(\max_{0 \le i \le k} \{\Lambda_i^{-1} |C_i|\}) < 1$), if
$\eta_\gamma := \sum_{i=0}^k \epsilon_i \|\gamma_i\|_p \|M_i\|_p < 1$, then $\tilde{\mathbf{M}}$
has the row $\mathcal{W}$-property and
$\frac{\|x - y\|_p}{\|x\|_p} \le \frac{2\eta_\gamma}{1 - \eta_\gamma}$. -/
theorem corollary_4_1_gamma (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ}
    {M M_tilde : Fin (k + 1) → Matrix ι ι ℝ} {q q_tilde : Fin (k + 1) → (ι → ℝ)}
    {ε : Fin (k + 1) → ℝ}
    (hdiag : ∀ i s, 0 < M i s s)
    (hρ : (maxNormalizedOffDiag M).perronRoot < 1)
    (hε : ∀ i, 0 ≤ ε i)
    (hΔM : ∀ i, matLpNorm p (M_tilde i - M i) ≤ ε i * matLpNorm p (M i))
    (hΔq : ∀ i, vecLpNorm p (q_tilde i - q i) ≤ ε i * vecLpNorm p (vecPosPart (-q i)))
    (hη_gamma : ∑ i : Fin (k + 1), ε i * tildeGammaConst p M i * matLpNorm p (M i) < 1) :
    HasRowWProperty M ∧ HasRowWProperty M_tilde ∧
      ∀ x y : ι → ℝ,
        IsEVLCPSolution M q x →
        IsEVLCPSolution M_tilde q_tilde y →
        vecLpNorm p (x - y) / vecLpNorm p x ≤
          2 * (∑ i : Fin (k + 1), ε i * tildeGammaConst p M i * matLpNorm p (M i)) /
            (1 - ∑ i : Fin (k + 1), ε i * tildeGammaConst p M i * matLpNorm p (M i)) := by
  have hM : HasRowWProperty M := lemma_3_3 hdiag hρ
  have hη_le : ∑ i : Fin (k + 1), ε i * alphaConst p M i * matLpNorm p (M i) ≤
      ∑ i : Fin (k + 1), ε i * tildeGammaConst p M i * matLpNorm p (M i) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (alphaConst_le_tildeGammaConst p hdiag hρ i) (hε i))
      (matLpNorm_nonneg p (M i))
  have h41 := theorem_4_1 p hM hε hΔM hΔq (hη_le.trans_lt hη_gamma)
  exact ⟨hM, h41.1, fun x y hx hy ↦ (h41.2 x y hx hy).2.trans (div_two_mono_on_unit hη_le hη_gamma)⟩

/-- **Corollary 4.1 (Case 2, $\xi = \delta$)** (`Perturbation_bounds_of_EVLCP.tex:1085-1099`):
under the assumptions of Theorem 4.1 and Lemma 3.4 (each $M_i$ is strictly row
diagonally dominant with the $s$-th diagonal entries having the same sign), if
$\eta_\delta := \sum_{i=0}^k \epsilon_i \delta_i \|M_i\|_\infty < 1$, then $\tilde{\mathbf{M}}$
has the row $\mathcal{W}$-property and
$\frac{\|x - y\|_\infty}{\|x\|_\infty} \le \frac{2\eta_\delta}{1 - \eta_\delta}$. -/
theorem corollary_4_1_delta [Nonempty ι] {k : ℕ}
    {M M_tilde : Fin (k + 1) → Matrix ι ι ℝ} {q q_tilde : Fin (k + 1) → (ι → ℝ)}
    {ε : Fin (k + 1) → ℝ}
    (hSDD : ∀ i, (M i).IsStrictlyRowDiagDominant)
    (hsign : ∀ i j s, 0 < M i s s * M j s s)
    (hε : ∀ i, 0 ≤ ε i)
    (hΔM : ∀ i, matLpNorm ⊤ (M_tilde i - M i) ≤ ε i * matLpNorm ⊤ (M i))
    (hΔq : ∀ i, vecLpNorm ⊤ (q_tilde i - q i) ≤ ε i * vecLpNorm ⊤ (vecPosPart (-q i)))
    (hη_delta : ∑ i : Fin (k + 1), ε i * deltaConst M i * matLpNorm ⊤ (M i) < 1) :
    HasRowWProperty M ∧ HasRowWProperty M_tilde ∧
      ∀ x y : ι → ℝ,
        IsEVLCPSolution M q x →
        IsEVLCPSolution M_tilde q_tilde y →
        vecLpNorm ⊤ (x - y) / vecLpNorm ⊤ x ≤
          2 * (∑ i : Fin (k + 1), ε i * deltaConst M i * matLpNorm ⊤ (M i)) /
            (1 - ∑ i : Fin (k + 1), ε i * deltaConst M i * matLpNorm ⊤ (M i)) := by
  have hM : HasRowWProperty M := hasRowWProperty_of_isStrictlyRowDiagDominant hSDD hsign
  have hη_le : ∑ i : Fin (k + 1), ε i * alphaConst ⊤ M i * matLpNorm ⊤ (M i) ≤
      ∑ i : Fin (k + 1), ε i * deltaConst M i * matLpNorm ⊤ (M i) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hα : alphaConst ⊤ M i ≤ deltaConst M i := by
      rw [← alphaInftyConst_def]; exact alphaInftyConst_le_deltaConst hSDD hsign i
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα (hε i))
      (matLpNorm_nonneg ⊤ (M i))
  have h41 := theorem_4_1 ⊤ hM hε hΔM hΔq (hη_le.trans_lt hη_delta)
  exact ⟨hM, h41.1, fun x y hx hy ↦ (h41.2 x y hx hy).2.trans (div_two_mono_on_unit hη_le hη_delta)⟩

/-- **Section 4, second theorem (Theorem 4.2)** (`Perturbation_bounds_of_EVLCP.tex:1105-1127`):
let $\mathbf{M} = (M_0, \dots, M_k)$ have the row $\mathcal{W}$-property with
each $M_i$ an $H_+$-matrix and $\rho(\max_{0 \le i \le k} \{\Lambda_i^{-1} |C_i|\}) < 1$, and let
the componentwise perturbations satisfy $|\tilde{M}_i - M_i| \le \epsilon_i |M_i|$ and
$|\tilde{q}_i - q_i| \le \epsilon_i |(-q_i)_+|$. If
$\hat{\eta} := \sum_{i=0}^k \epsilon_i \|\gamma_i\|_\infty \|M_i\|_\infty < 1$, then:
(i) $\tilde{\mathbf{M}}$ has the row $\mathcal{W}$-property, and
(ii) for any solutions $x$ of $\mathrm{EVLCP}(\mathbf{M}, \mathbf{q})$ and $y$ of
$\mathrm{EVLCP}(\tilde{\mathbf{M}}, \tilde{\mathbf{q}})$,
$\frac{\|x - y\|_\infty}{\|x\|_\infty} \le
\frac{2 \sum_{i=0}^k \epsilon_i \|\gamma_i |M_i|\|_\infty}{1 - \hat{\eta}}$. -/
theorem theorem_4_2 {k : ℕ}
    {M M_tilde : Fin (k + 1) → Matrix ι ι ℝ} {q q_tilde : Fin (k + 1) → (ι → ℝ)}
    {ε : Fin (k + 1) → ℝ} (hM : HasRowWProperty M)
    (hH : ∀ i, IsHPlusMatrix (M i))
    (hρ : (maxNormalizedOffDiag M).perronRoot < 1)
    (hε : ∀ i, 0 ≤ ε i)
    (hΔM : ∀ i s t, |(M_tilde i - M i) s t| ≤ ε i * |M i s t|)
    (hΔq : ∀ i s, |(q_tilde i - q i) s| ≤ ε i * |vecPosPart (-q i) s|)
    (hη_hat : ∑ i : Fin (k + 1), ε i * matLpNorm ⊤ (gammaMatrix M i) * matLpNorm ⊤ (M i) < 1) :
    HasRowWProperty M_tilde ∧
      ∀ x y : ι → ℝ,
        IsEVLCPSolution M q x →
        IsEVLCPSolution M_tilde q_tilde y →
        vecLpNorm ⊤ (x - y) ≤
          (2 * (∑ i : Fin (k + 1), ε i * matLpNorm ⊤ (gammaMatrix M i * (M i).entrywiseAbs)) /
            (1 - ∑ i : Fin (k + 1), ε i * matLpNorm ⊤ (gammaMatrix M i) * matLpNorm ⊤ (M i))) *
            vecLpNorm ⊤ x ∧
        vecLpNorm ⊤ (x - y) / vecLpNorm ⊤ x ≤
          2 * (∑ i : Fin (k + 1), ε i * matLpNorm ⊤ (gammaMatrix M i * (M i).entrywiseAbs)) /
            (1 - ∑ i : Fin (k + 1), ε i * matLpNorm ⊤ (gammaMatrix M i) * matLpNorm ⊤ (M i)) := by
  have hdiag : ∀ i s, 0 < M i s s := fun i s ↦ (isHPlusMatrix_iff.mp (hH i)).2 s
  have hΔM_norm : ∀ i, matLpNorm ⊤ (M_tilde i - M i) ≤ ε i * matLpNorm ⊤ (M i) := fun i ↦ by
    have h1 : matLpNorm ⊤ (M_tilde i - M i) ≤ matLpNorm ⊤ (ε i • (M i).entrywiseAbs) :=
      matLpNorm_le_of_entrywise_le ⊤ fun s t ↦ by
        simpa [Matrix.smul_apply, Matrix.entrywiseAbs_apply, Real.norm_eq_abs] using hΔM i s t
    have h2 : matLpNorm ⊤ (M i).entrywiseAbs = matLpNorm ⊤ (M i) := by
      simp [matLpNorm_top_eq_linftyOpNorm, Matrix.linftyOpNorm_def, Matrix.entrywiseAbs_apply]
    rwa [matLpNorm_smul ⊤, abs_of_nonneg (hε i), h2] at h1
  have hsum_alpha : ∑ i : Fin (k + 1), alphaConst ⊤ M i * matLpNorm ⊤ (M_tilde i - M i) < 1 := by
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_lt hη_hat
    have hα : alphaConst ⊤ M i ≤ matLpNorm ⊤ (gammaMatrix M i) := by
      rw [← tildeGammaConst_def]; exact alphaConst_le_tildeGammaConst ⊤ hdiag hρ i
    exact (mul_le_mul hα (hΔM_norm i) (matLpNorm_nonneg ⊤ _) (matLpNorm_nonneg ⊤ _)).trans_eq
      (by ring)
  refine ⟨hasRowWProperty_of_perturbation_lt_one ⊤ hM hsum_alpha, fun x y hx hy ↦ ?_⟩
  obtain ⟨D, hD, hxy_eq⟩ := exists_diagPartitionSet_evlcp_inv_diff hM hx hy
  set η_hat : ℝ := ∑ i : Fin (k + 1), ε i * matLpNorm ⊤ (gammaMatrix M i) * matLpNorm ⊤ (M i)
  set num : ℝ := ∑ i : Fin (k + 1), ε i * matLpNorm ⊤ (gammaMatrix M i * (M i).entrywiseAbs)
  have hγ_le : ∀ i s t, |((weightedSumMatrix M D)⁻¹ * D i) s t| ≤ gammaMatrix M i s t :=
    fun i s t ↦ abs_weightedSumMatrix_inv_mul_le_gammaMatrix hdiag hρ hD i s t
  have hγ_nn : ∀ i s t, 0 ≤ gammaMatrix M i s t :=
    fun i s t ↦ gammaMatrix_nonneg hdiag hρ i s t
  have hterm1 : vecLpNorm ⊤ (∑ i : Fin (k + 1),
        ((weightedSumMatrix M D)⁻¹ * D i) *ᵥ ((M_tilde i - M i) *ᵥ (y - x))) ≤
      η_hat * vecLpNorm ⊤ (x - y) := by
    calc
      vecLpNorm ⊤ (∑ i : Fin (k + 1),
          ((weightedSumMatrix M D)⁻¹ * D i) *ᵥ ((M_tilde i - M i) *ᵥ (y - x)))
        ≤ ∑ i : Fin (k + 1),
            vecLpNorm ⊤ (((weightedSumMatrix M D)⁻¹ * D i) *ᵥ ((M_tilde i - M i) *ᵥ (y - x))) :=
        vecLpNorm_sum_le ⊤ Finset.univ _
      _ ≤ ∑ i : Fin (k + 1),
            (ε i * matLpNorm ⊤ (gammaMatrix M i) * matLpNorm ⊤ (M i)) * vecLpNorm ⊤ (x - y) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hSD_le : matLpNorm ⊤ ((weightedSumMatrix M D)⁻¹ * D i) ≤
            matLpNorm ⊤ (gammaMatrix M i) :=
          matLpNorm_le_of_entrywise_le ⊤ (hγ_le i)
        rw [vecLpNorm_sub_rev ⊤ x y]
        refine (vecLpNorm_mulVec_le ⊤ _ _).trans ?_
        refine (mul_le_mul hSD_le (vecLpNorm_mulVec_le ⊤ _ _) (vecLpNorm_nonneg ⊤ _)
          (matLpNorm_nonneg ⊤ _)).trans ?_
        refine (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hΔM_norm i) (vecLpNorm_nonneg ⊤ _))
          (matLpNorm_nonneg ⊤ _)).trans_eq (by ring)
      _ = η_hat * vecLpNorm ⊤ (x - y) := (Finset.sum_mul _ _ _).symm
  have hnn : ∀ i s, 0 ≤ (M i *ᵥ x + q i) s := (isEVLCPSolution_iff.mp hx).1
  have hq_entry : ∀ i s, |(q_tilde i - q i) s| ≤
      ε i * ((M i).entrywiseAbs *ᵥ fun t ↦ |x t|) s := fun i s ↦ by
    have h1 : -q i s ≤ (M i *ᵥ x) s := by
      have hs := hnn i s; simp only [Pi.add_apply] at hs; linarith
    have h2 : |vecPosPart (-q i) s| ≤ ((M i).entrywiseAbs *ᵥ fun t ↦ |x t|) s := by
      rw [abs_of_nonneg (vecPosPart_nonneg _ s), vecPosPart_apply, Pi.neg_apply]
      exact (max_le (abs_nonneg _) (h1.trans (le_abs_self _))).trans
        (by simpa [Real.norm_eq_abs] using (M i).entrywiseAbs_mulVec_le x s)
    exact (hΔq i s).trans (mul_le_mul_of_nonneg_left h2 (hε i))
  have hM_entry : ∀ i s, |((M_tilde i - M i) *ᵥ x) s| ≤
      ε i * ((M i).entrywiseAbs *ᵥ fun t ↦ |x t|) s := fun i s ↦ by
    calc
      |((M_tilde i - M i) *ᵥ x) s| ≤ ∑ t : ι, |(M_tilde i - M i) s t * x t| := by
        simpa [mulVec, dotProduct] using
          Finset.abs_sum_le_sum_abs (fun t : ι ↦ (M_tilde i - M i) s t * x t) Finset.univ
      _ ≤ ∑ t : ι, (ε i * |M i s t|) * |x t| := Finset.sum_le_sum fun t _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hΔM i s t) (abs_nonneg _)
      _ = ε i * ((M i).entrywiseAbs *ᵥ fun t ↦ |x t|) s := by
        simp only [mulVec, dotProduct, entrywiseAbs_apply, Real.norm_eq_abs, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ ↦ by ring
  have hterm2 : vecLpNorm ⊤ (∑ i : Fin (k + 1),
        ((weightedSumMatrix M D)⁻¹ * D i) *ᵥ ((M_tilde i - M i) *ᵥ x + (q_tilde i - q i))) ≤
      (2 * num) * vecLpNorm ⊤ x := by
    calc
      vecLpNorm ⊤ (∑ i : Fin (k + 1),
          ((weightedSumMatrix M D)⁻¹ * D i) *ᵥ ((M_tilde i - M i) *ᵥ x + (q_tilde i - q i)))
        ≤ ∑ i : Fin (k + 1), vecLpNorm ⊤
            (((weightedSumMatrix M D)⁻¹ * D i) *ᵥ ((M_tilde i - M i) *ᵥ x + (q_tilde i - q i))) :=
        vecLpNorm_sum_le ⊤ Finset.univ _
      _ ≤ ∑ i : Fin (k + 1),
            (2 * (ε i * matLpNorm ⊤ (gammaMatrix M i * (M i).entrywiseAbs))) *
              vecLpNorm ⊤ x := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        let u_abs : ι → ℝ := fun t ↦ |x t|
        have hpoint : ∀ s : ι,
            |(((weightedSumMatrix M D)⁻¹ * D i) *ᵥ
              ((M_tilde i - M i) *ᵥ x + (q_tilde i - q i))) s| ≤
            |((2 * ε i) • ((gammaMatrix M i * (M i).entrywiseAbs) *ᵥ u_abs)) s| := fun s ↦ by
          have hsum_le : |(((weightedSumMatrix M D)⁻¹ * D i) *ᵥ
                ((M_tilde i - M i) *ᵥ x + (q_tilde i - q i))) s| ≤
              (gammaMatrix M i *ᵥ
                ((2 * ε i) • ((M i).entrywiseAbs *ᵥ u_abs))) s := by
            calc
              |(((weightedSumMatrix M D)⁻¹ * D i) *ᵥ
                  ((M_tilde i - M i) *ᵥ x + (q_tilde i - q i))) s|
                ≤ ∑ t : ι, |((weightedSumMatrix M D)⁻¹ * D i) s t| *
                    |((M_tilde i - M i) *ᵥ x + (q_tilde i - q i)) t| := by
                simpa [mulVec, dotProduct, abs_mul] using
                  Finset.abs_sum_le_sum_abs (fun t : ι ↦
                    ((weightedSumMatrix M D)⁻¹ * D i) s t *
                      ((M_tilde i - M i) *ᵥ x + (q_tilde i - q i)) t) Finset.univ
              _ ≤ ∑ t : ι, gammaMatrix M i s t *
                    ((2 * ε i) * ((M i).entrywiseAbs *ᵥ u_abs) t) := by
                refine Finset.sum_le_sum fun t _ ↦ ?_
                have hadd : |((M_tilde i - M i) *ᵥ x + (q_tilde i - q i)) t| ≤
                    (2 * ε i) * ((M i).entrywiseAbs *ᵥ u_abs) t := by
                  dsimp only [u_abs, Pi.add_apply]
                  linarith [abs_add_le (((M_tilde i - M i) *ᵥ x) t) ((q_tilde i - q i) t),
                    hM_entry i t, hq_entry i t]
                exact mul_le_mul (hγ_le i s t) hadd (abs_nonneg _) (hγ_nn i s t)
              _ = (gammaMatrix M i *ᵥ ((2 * ε i) • ((M i).entrywiseAbs *ᵥ u_abs))) s := by
                simp [mulVec, dotProduct]
          rw [mulVec_smul, mulVec_mulVec] at hsum_le
          exact hsum_le.trans (le_abs_self _)
        calc
          vecLpNorm ⊤ (((weightedSumMatrix M D)⁻¹ * D i) *ᵥ
              ((M_tilde i - M i) *ᵥ x + (q_tilde i - q i)))
            ≤ vecLpNorm ⊤ ((2 * ε i) • ((gammaMatrix M i * (M i).entrywiseAbs) *ᵥ u_abs)) :=
            vecLpNorm_mono ⊤ hpoint
          _ = (2 * ε i) * vecLpNorm ⊤ ((gammaMatrix M i * (M i).entrywiseAbs) *ᵥ u_abs) := by
            rw [vecLpNorm_smul ⊤, abs_of_nonneg (mul_nonneg zero_le_two (hε i))]
          _ ≤ (2 * ε i) * (matLpNorm ⊤ (gammaMatrix M i * (M i).entrywiseAbs) *
                vecLpNorm ⊤ u_abs) :=
            mul_le_mul_of_nonneg_left (vecLpNorm_mulVec_le ⊤ _ _)
              (mul_nonneg zero_le_two (hε i))
          _ = (2 * (ε i * matLpNorm ⊤ (gammaMatrix M i * (M i).entrywiseAbs))) *
                vecLpNorm ⊤ x := by
            rw [show vecLpNorm ⊤ u_abs = vecLpNorm ⊤ x from vecLpNorm_abs ⊤ x]; ring
      _ = (2 * num) * vecLpNorm ⊤ x := by dsimp [num]; rw [Finset.mul_sum, Finset.sum_mul]
  have h1η : 0 < 1 - η_hat := sub_pos.mpr hη_hat
  have hnum_nn : 0 ≤ num := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hε i) (matLpNorm_nonneg ⊤ _)
  have hmul : vecLpNorm ⊤ (x - y) ≤ (2 * num / (1 - η_hat)) * vecLpNorm ⊤ x := by
    have hstep : vecLpNorm ⊤ (x - y) ≤ η_hat * vecLpNorm ⊤ (x - y) + (2 * num) * vecLpNorm ⊤ x := by
      conv_lhs => rw [hxy_eq]
      exact (vecLpNorm_add_le ⊤ _ _).trans (add_le_add hterm1 hterm2)
    rw [div_mul_eq_mul_div, le_div_iff₀ h1η, mul_comm]
    linarith
  refine ⟨hmul, ?_⟩
  rcases eq_or_lt_of_le (vecLpNorm_nonneg ⊤ x) with hx0 | hxpos
  · rw [← hx0, div_zero]; exact div_nonneg (mul_nonneg zero_le_two hnum_nn) h1η.le
  · exact (div_le_iff₀ hxpos).mpr hmul

/-- **Remark 4.2** (`Perturbation_bounds_of_EVLCP.tex:1129-1131`):
taking $k = 1$, $M_0 = I$, and $q_0 = 0$ in Theorem 4.2 reduces the bound (4.3) to
Theorem 3.3 of Chen and Xiang (2007) for an $H_+$-matrix $\mathrm{LCP}(M, q)$:
$\frac{\|x - y\|_\infty}{\|x\|_\infty} \le
\frac{2 \epsilon \|\langle M \rangle^{-1} |M|\|_\infty}
{1 - \epsilon \|\langle M \rangle^{-1}\|_\infty \|M\|_\infty}$. -/
theorem remark_4_2 {M M_tilde : Matrix ι ι ℝ} {q q_tilde : ι → ℝ} {ε : ℝ}
    (hM : IsHPlusMatrix M) (hε : 0 ≤ ε)
    (hΔM : ∀ s t, |(M_tilde - M) s t| ≤ ε * |M s t|)
    (hΔq : ∀ s, |(q_tilde - q) s| ≤ ε * |vecPosPart (-q) s|)
    (hη_hat : ε * matLpNorm ⊤ M.comparisonMatrix⁻¹ * matLpNorm ⊤ M < 1) :
    M_tilde.IsPMatrix ∧
      ∀ x y : ι → ℝ,
        IsLCPSolution M q x →
        IsLCPSolution M_tilde q_tilde y →
        vecLpNorm ⊤ (x - y) / vecLpNorm ⊤ x ≤
          2 * (ε * matLpNorm ⊤ (M.comparisonMatrix⁻¹ * M.entrywiseAbs)) /
            (1 - ε * matLpNorm ⊤ M.comparisonMatrix⁻¹ * matLpNorm ⊤ M) := by
  have hdiag : ∀ s, 0 < M s s := (isHPlusMatrix_iff.mp hM).2
  have hHM : M.IsHMatrix := (isHPlusMatrix_iff.mp hM).1
  have hH_ext : ∀ i : Fin 2, IsHPlusMatrix (vlcpBlockMatrix (fun _ : Fin 1 ↦ M) i) :=
    Fin.cases (by rw [vlcpBlockMatrix_zero, isHPlusMatrix_iff]; exact ⟨isHMatrix_one, by simp⟩)
      (fun j ↦ by rw [vlcpBlockMatrix_succ]; exact hM)
  have hdiag_ext : ∀ i : Fin 2, ∀ s : ι,
      0 < vlcpBlockMatrix (fun _ : Fin 1 ↦ M) i s s :=
    fun i s ↦ (isHPlusMatrix_iff.mp (hH_ext i)).2 s
  obtain ⟨_, hρ1, hγ0⟩ := gammaMatrix_fin_one_eq_comparisonMatrix_inv hM
  have hρ : (maxNormalizedOffDiag (vlcpBlockMatrix (fun _ : Fin 1 ↦ M))).perronRoot < 1 := by
    rwa [maxNormalizedOffDiag_vlcpBlockMatrix (fun _ : Fin 1 ↦ hdiag)]
  have hMW : HasRowWProperty (vlcpBlockMatrix (fun _ : Fin 1 ↦ M)) :=
    lemma_3_3 hdiag_ext hρ
  let ε_ext : Fin 2 → ℝ := Fin.cons 0 (fun _ ↦ ε)
  have hε_ext : ∀ i, 0 ≤ ε_ext i := Fin.cases le_rfl (fun _ ↦ hε)
  have hΔM_ext : ∀ i s t,
      |(vlcpBlockMatrix (fun _ : Fin 1 ↦ M_tilde) i -
        vlcpBlockMatrix (fun _ : Fin 1 ↦ M) i) s t| ≤
      ε_ext i * |vlcpBlockMatrix (fun _ : Fin 1 ↦ M) i s t| :=
    Fin.cases (by simp [ε_ext]) (fun _ s t ↦ by simpa [ε_ext] using hΔM s t)
  have hΔq_ext : ∀ i s,
      |(vlcpBlockVec (fun _ : Fin 1 ↦ q_tilde) i -
        vlcpBlockVec (fun _ : Fin 1 ↦ q) i) s| ≤
      ε_ext i * |vecPosPart (-vlcpBlockVec (fun _ : Fin 1 ↦ q) i) s| :=
    Fin.cases (by simp [ε_ext]) (fun _ s ↦ by simpa [ε_ext] using hΔq s)
  have hγ1 : gammaMatrix (vlcpBlockMatrix (fun _ : Fin 1 ↦ M)) 1 = M.comparisonMatrix⁻¹ := by
    rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl,
      gammaMatrix_vlcpBlockMatrix_succ (fun _ : Fin 1 ↦ hdiag) 0, hγ0]
  have hη_ext : ∑ i : Fin 2,
      ε_ext i * matLpNorm ⊤ (gammaMatrix (vlcpBlockMatrix (fun _ : Fin 1 ↦ M)) i) *
        matLpNorm ⊤ (vlcpBlockMatrix (fun _ : Fin 1 ↦ M) i) < 1 := by
    rw [Fin.sum_univ_two]
    simpa [ε_ext, hγ1] using hη_hat
  have h42 := theorem_4_2 hMW hH_ext hρ hε_ext hΔM_ext hΔq_ext hη_ext
  refine ⟨(hasRowWProperty_vlcpBlockMatrix_fin_one_iff_isPMatrix M_tilde).mp h42.1,
    fun x y hx hy ↦ ?_⟩
  have hx' : IsEVLCPSolution (vlcpBlockMatrix (fun _ : Fin 1 ↦ M))
      (vlcpBlockVec (fun _ : Fin 1 ↦ q)) x :=
    (isVLCPSolution_def _ _ _).mp ((isVLCPSolution_fin_one_iff_isLCPSolution M q x).mpr hx)
  have hy' : IsEVLCPSolution (vlcpBlockMatrix (fun _ : Fin 1 ↦ M_tilde))
      (vlcpBlockVec (fun _ : Fin 1 ↦ q_tilde)) y :=
    (isVLCPSolution_def _ _ _).mp
      ((isVLCPSolution_fin_one_iff_isLCPSolution M_tilde q_tilde y).mpr hy)
  have hbound := (h42.2 x y hx' hy').2
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hbound
  simpa [ε_ext, hγ1] using hbound

end RelativePerturbationBounds

end Papers.arxiv_2210_01268
