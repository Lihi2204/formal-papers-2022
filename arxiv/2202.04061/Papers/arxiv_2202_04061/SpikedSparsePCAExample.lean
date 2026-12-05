module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Agterberg, Jeremias Sulam,
   "Entrywise Recovery Guarantees for Sparse PCA via Sparsistent Algorithms",
   arXiv:2202.04061v1 (v1), https://arxiv.org/abs/2202.04061. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04061.EntrywiseRecovery

/-!
# High-Dimensional Multi-Spike Sparse PCA Instantiation and Joint Non-Vacuity

Concrete high-dimensional ($p_m = (m + 4)^5 > n_m = (m + 4)^4$, $p_m / n_m \to \infty$) multi-spike
($k = 2$, $|J_m| = 2(m + 4)$) Gaussian Sparse PCA model with non-diagonal population covariance
$\Sigma_m$, non-vanishing orthogonal support block $\Sigma_{J_m J_m}^\perp \ne 0$, delocalized
orthonormal leading eigenframe $U_m$ ($\|U_m\|_{2 \to \infty} = \sqrt{2 / |J_m|}$), and genuine
data-driven diagonal-thresholding variable selection `diagThresholdSPCA` for Joshua Agterberg and
Jeremias Sulam, *Entrywise Recovery Guarantees for Sparse PCA via Sparsistent Algorithms*
(`arXiv:2202.04061v1`), formalized in Lean under standard Lean axioms.

This module verifies that Assumptions 1--5 (`SeqAssumptionDimensions`, `AssumptionSparsistency`,
`AssumptionRandomness`, `AssumptionEigenvalues`, and `AssumptionClarity`) hold **jointly** on an
intended high-dimensional multi-spike model and instantiates `thm1`, `cor`, and `cor_bounded_cond`
to obtain $(2 \to \infty)$ entrywise subspace consistency.

## Main declarations

* `Papers.arxiv_2202_04061.diagThresholdSPCA`: data-driven diagonal-thresholding support
  estimator $\hat J(\hat\Sigma) = \{i : \hat\Sigma_{ii} > 3/2\}$.
* `Papers.arxiv_2202_04061.spikedSampleSize`, `Papers.arxiv_2202_04061.spikedDim`,
  `Papers.arxiv_2202_04061.spikedSupport`, `Papers.arxiv_2202_04061.spikedFrame`,
  `Papers.arxiv_2202_04061.spikedCov`: high-dimensional rank-$2$ non-diagonal Sparse PCA family.
* `Papers.arxiv_2202_04061.spiked_joint_assumptions`: joint verification of Assumptions 1--5,
  high-dimensionality ($n_m < p_m$), off-diagonal coupling of $\Sigma_m$, and
  $\Sigma_{J_m J_m}^\perp \ne 0$.
* `Papers.arxiv_2202_04061.spiked_thm1`, `Papers.arxiv_2202_04061.spiked_cor_bounded_cond`,
  `Papers.arxiv_2202_04061.spiked_entrywise_consistency`: concrete instantiations of `thm1`,
  `cor_bounded_cond`, and asymptotic $(2 \to \infty)$ consistency.

## Source correspondence

* `main.tex`, spiked covariance and thresholding discussion (lines
  101--103), Algorithm 1 (lines 173--184), Assumptions 1--5 (lines 318--413), and Theorems 1--2
  (lines 423--436, 601--616).

## Formalization Notes

* None in this module.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix MatrixOrder NNReal

namespace Papers.arxiv_2202_04061

/-! ### 1. High-Dimensional Multi-Spike Covariance Family and Diagonal Thresholding -/

section ModelDefinitions

/-- Sample size sequence $n_m = (m + 4)^4$. -/
def spikedSampleSize (m : ℕ) : ℕ := (m + 4) ^ 4

/-- Ambient dimension sequence $p_m = (m + 4)^5 > n_m$ ($p_m / n_m = m + 4 \to \infty$). -/
def spikedDim (m : ℕ) : ℕ := (m + 4) ^ 5

/-- Active row support $J_m = \{0, \dots, 2(m + 4) - 1\} \subseteq \mathrm{Fin}\,p_m$ of size
$s_m = 2(m + 4)$. -/
def spikedSupport (m : ℕ) : Finset (Fin (spikedDim m)) :=
  Finset.univ.filter fun i ↦ i.val < 2 * (m + 4)

/-- Delocalized orthonormal rank-$2$ sparse frame $U_m \in \mathbb{R}^{p_m \times 2}$: column $0$
takes value $(m + 4)^{-1/2}$ on $\{0, \dots, m + 3\}$ and column $1$ takes value $(m + 4)^{-1/2}$
on $\{m + 4, \dots, 2(m + 4) - 1\}$. -/
noncomputable def spikedFrame (m : ℕ) : Matrix (Fin (spikedDim m)) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if j.val = 0 then
      if i.val < m + 4 then (Real.sqrt ((m : ℝ) + 4))⁻¹ else 0
    else
      if m + 4 ≤ i.val ∧ i.val < 2 * (m + 4) then (Real.sqrt ((m : ℝ) + 4))⁻¹ else 0

/-- Diagonal coordinate projector onto a subset $J \subseteq \mathrm{Fin}\,p$. -/
def supportDiagProj {p : ℕ} (J : Finset (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.diagonal fun i ↦ if i ∈ J then (1 : ℝ) else 0

/-- Non-diagonal rank-$2$ spiked covariance matrix
$\Sigma_m = U_m \mathrm{diag}(6, 4) U_m^\top + P_{J_m} + I_{p_m} \in \mathbb{R}^{p_m \times p_m}$,
with sorted eigenvalues $(8, 6, 2, \dots, 2, 1, \dots, 1)$ and nonzero orthogonal support component
$\Sigma_{J_m J_m}^\perp = 2(I_{J_m} - U_{J_m} U_{J_m}^\top)$. -/
noncomputable def spikedCov (m : ℕ) : Matrix (Fin (spikedDim m)) (Fin (spikedDim m)) ℝ :=
  spikedFrame m * Matrix.diagonal ![(6 : ℝ), 4] * (spikedFrame m)ᵀ +
    supportDiagProj (spikedSupport m) + 1

/-- Sorted population eigenvalue profile $(8, 6, 2, \dots, 2, 1, \dots, 1)$ of `spikedCov m`. -/
def spikedEigenProfile (m : ℕ) (r : Fin (spikedDim m)) : ℝ :=
  if r.val = 0 then 8
  else if r.val = 1 then 6
  else if r.val < 2 * (m + 4) then 2
  else 1

/-- Genuine data-driven diagonal-thresholding support selector
$\hat J(\hat\Sigma) = \{i \in \mathrm{Fin}\,p : \hat\Sigma_{ii} > 3/2\}$. -/
noncomputable def diagThresholdSPCA {p : ℕ} (hatS : Matrix (Fin p) (Fin p) ℝ) :
    Finset (Fin p) := by
  classical
  exact Finset.univ.filter fun i ↦ (3 / 2 : ℝ) < hatS i i

/-- Canonical product Gaussian probability space for sample $m$. -/
abbrev SpikedSampleSpace (m : ℕ) : Type :=
  Fin (spikedSampleSize m) × Fin (spikedDim m) → ℝ

/-- Canonical i.i.d. $\mathcal{N}(0, 1)$ product measure on `SpikedSampleSpace m`. -/
noncomputable def spikedProb (m : ℕ) : Measure (SpikedSampleSpace m) :=
  Measure.pi fun _ : Fin (spikedSampleSize m) × Fin (spikedDim m) ↦ gaussianReal 0 1

/-- Coordinate noise variables $Y_{qj}(\omega) = \omega(q, j)$ on `SpikedSampleSpace m`. -/
def spikedNoise (m : ℕ) (q : Fin (spikedSampleSize m)) (j : Fin (spikedDim m))
    (ω : SpikedSampleSpace m) : ℝ :=
  ω (q, j)

end ModelDefinitions

/-! ### 2. Exact Cardinalities, Orthonormality, Spectrum, and Non-Degeneracy of `spikedCov` -/

section DeterministicStructure

private lemma two_mul_lt_spikedSampleSize (m : ℕ) : 2 * (m + 4) < spikedSampleSize m := by
  rw [spikedSampleSize]
  have hb : 4 ≤ m + 4 := by omega
  nlinarith [pow_le_pow_left' hb 3]

/-- High-dimensional scaling: $n_m < p_m$ for every $m \in \mathbb{N}$. -/
theorem spikedSampleSize_lt_spikedDim (m : ℕ) : spikedSampleSize m < spikedDim m := by
  rw [spikedSampleSize, spikedDim, pow_succ]
  have hpos : 0 < (m + 4) ^ 4 := by positivity
  nlinarith

private lemma two_le_spikedDim (m : ℕ) : 2 ≤ spikedDim m := by
  have h1 := two_mul_lt_spikedSampleSize m
  have h2 := spikedSampleSize_lt_spikedDim m
  omega

private lemma card_filter_lt_eq {p s : ℕ} (hsp : s ≤ p) :
    (Finset.univ.filter fun i : Fin p ↦ i.val < s).card = s := by
  symm
  conv_lhs => rw [← Finset.card_fin s]
  refine Finset.card_bij (fun (a : Fin s) _ ↦ (⟨a.val, lt_of_lt_of_le a.isLt hsp⟩ : Fin p))
    (fun a _ ↦ by simp) (fun a₁ _ a₂ _ h ↦ Fin.ext (Fin.mk.inj h)) ?_
  intro b hb
  have hblt : b.val < s := (Finset.mem_filter.mp hb).2
  exact ⟨⟨b.val, hblt⟩, Finset.mem_univ _, Fin.ext rfl⟩

private lemma card_filter_Ico_eq {p a d : ℕ} (had : a + d ≤ p) :
    (Finset.univ.filter fun i : Fin p ↦ a ≤ i.val ∧ i.val < a + d).card = d := by
  symm
  conv_lhs => rw [← Finset.card_fin d]
  refine Finset.card_bij
    (fun (k : Fin d) _ ↦ (⟨a + k.val, by have := k.isLt; omega⟩ : Fin p))
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := k.isLt; dsimp; omega⟩)
    (fun k₁ _ k₂ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)) ?_
  intro b hb
  have hb_in : a ≤ b.val ∧ b.val < a + d := (Finset.mem_filter.mp hb).2
  exact ⟨⟨b.val - a, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩

/-- Exact cardinality $|J_m| = 2(m + 4)$ of `spikedSupport m`. -/
@[simp]
theorem card_spikedSupport (m : ℕ) : (spikedSupport m).card = 2 * (m + 4) :=
  card_filter_lt_eq
    ((two_mul_lt_spikedSampleSize m).le.trans (spikedSampleSize_lt_spikedDim m).le)

/-- `spikedFrame m` vanishes outside `spikedSupport m`. -/
theorem spikedFrame_eq_zero_of_notMem (m : ℕ) {i : Fin (spikedDim m)}
    (hi : i ∉ spikedSupport m) (j : Fin 2) : spikedFrame m i j = 0 := by
  have hi_ge : 2 * (m + 4) ≤ i.val := by simpa [spikedSupport] using hi
  have h1 : ¬ (i.val < m + 4) := by omega
  have h2 : ¬ (m + 4 ≤ i.val ∧ i.val < 2 * (m + 4)) := by omega
  simp [spikedFrame, h1, h2]

/-- `spikedFrame m` has orthonormal columns. -/
theorem spikedFrame_isOrthonormalCols (m : ℕ) : (spikedFrame m).IsOrthonormalCols := by
  have hle : (m + 4) + (m + 4) ≤ spikedDim m := by
    have := (two_mul_lt_spikedSampleSize m).le.trans (spikedSampleSize_lt_spikedDim m).le
    omega
  have hb_pos : (0 : ℝ) < (m : ℝ) + 4 := by positivity
  have hcast : ((m + 4 : ℕ) : ℝ) = (m : ℝ) + 4 := by push_cast; ring
  rw [Matrix.isOrthonormalCols_iff]
  ext j₁ j₂
  fin_cases j₁ <;> fin_cases j₂
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, spikedFrame,
      Matrix.of_apply, Fin.zero_eta, Fin.val_zero, ↓reduceIte]
    have hmul : ∀ x : Fin (spikedDim m),
        (if x.val < m + 4 then (Real.sqrt ((m : ℝ) + 4))⁻¹ else 0) *
          (if x.val < m + 4 then (Real.sqrt ((m : ℝ) + 4))⁻¹ else 0) =
        if x.val < m + 4 then ((m : ℝ) + 4)⁻¹ else 0 := fun x ↦ by
      split_ifs
      · rw [← sq, inv_pow, Real.sq_sqrt hb_pos.le]
      · simp
    simp_rw [hmul, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      card_filter_lt_eq (by omega : m + 4 ≤ spikedDim m), nsmul_eq_mul, hcast]
    exact mul_inv_cancel₀ hb_pos.ne'
  · change (∑ x : Fin (spikedDim m), spikedFrame m x 0 * spikedFrame m x 1) = 0
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp only [spikedFrame, Matrix.of_apply, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]
    by_cases hx : x.val < m + 4
    · have hx2 : ¬ (m + 4 ≤ x.val ∧ x.val < 2 * (m + 4)) := by omega
      simp [hx, hx2]
    · simp [hx]
  · change (∑ x : Fin (spikedDim m), spikedFrame m x 1 * spikedFrame m x 0) = 0
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp only [spikedFrame, Matrix.of_apply, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]
    by_cases hx : x.val < m + 4
    · have hx2 : ¬ (m + 4 ≤ x.val ∧ x.val < 2 * (m + 4)) := by omega
      simp [hx, hx2]
    · simp [hx]
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.mk_one, Matrix.one_apply_eq,
      spikedFrame, Matrix.of_apply, Fin.val_one, one_ne_zero, ↓reduceIte]
    have hmul : ∀ x : Fin (spikedDim m),
        (if m + 4 ≤ x.val ∧ x.val < 2 * (m + 4) then (Real.sqrt ((m : ℝ) + 4))⁻¹ else 0) *
          (if m + 4 ≤ x.val ∧ x.val < 2 * (m + 4) then (Real.sqrt ((m : ℝ) + 4))⁻¹ else 0) =
        if m + 4 ≤ x.val ∧ x.val < (m + 4) + (m + 4) then ((m : ℝ) + 4)⁻¹ else 0 := fun x ↦ by
      rw [show 2 * (m + 4) = (m + 4) + (m + 4) by ring]
      split_ifs
      · rw [← sq, inv_pow, Real.sq_sqrt hb_pos.le]
      · simp
    simp_rw [hmul, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      card_filter_Ico_eq hle, nsmul_eq_mul, hcast]
    exact mul_inv_cancel₀ hb_pos.ne'

/-- Exact $(2 \to \infty)$ norm of `spikedFrame m`:
$\|U_m\|_{2 \to \infty} = (m + 4)^{-1/2} = \sqrt{2 / |J_m|}$. -/
theorem spikedFrame_maxRowEuclideanNorm (m : ℕ) :
    (spikedFrame m).maxRowEuclideanNorm =
      Real.sqrt ((2 : ℝ) / ((spikedSupport m).card : ℝ)) := by
  have hb_pos : (0 : ℝ) < (m : ℝ) + 4 := by positivity
  have hval_eq : (Real.sqrt ((m : ℝ) + 4))⁻¹ =
      Real.sqrt ((2 : ℝ) / ((spikedSupport m).card : ℝ)) := by
    rw [card_spikedSupport, show ((2 * (m + 4) : ℕ) : ℝ) = 2 * ((m : ℝ) + 4) by push_cast; ring,
      show (2 : ℝ) / (2 * ((m : ℝ) + 4)) = ((m : ℝ) + 4)⁻¹ by field_simp [hb_pos.ne'],
      Real.sqrt_inv]
  rw [← hval_eq]
  have hrow_le : ∀ i : Fin (spikedDim m),
      (spikedFrame m).rowL2Norm i ≤ (Real.sqrt ((m : ℝ) + 4))⁻¹ := fun i ↦ by
    refine (sq_le_sq₀ ((spikedFrame m).rowL2Norm_nonneg i) (by positivity)).mp ?_
    rw [(spikedFrame m).rowL2Norm_sq i, Fin.sum_univ_two]
    simp only [spikedFrame, Matrix.of_apply, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]
    by_cases h1 : i.val < m + 4
    · have h2 : ¬ (m + 4 ≤ i.val ∧ i.val < 2 * (m + 4)) := by omega
      simp [h1, h2]
    · by_cases h2 : m + 4 ≤ i.val ∧ i.val < 2 * (m + 4)
      · simp [h1, h2]
      · simp [h1, h2]
  refine le_antisymm
    (((spikedFrame m).maxRowEuclideanNorm_le_iff_rowL2Norm (by positivity)).mpr hrow_le) ?_
  let i₀ : Fin (spikedDim m) :=
    ⟨0, lt_of_le_of_lt (Nat.zero_le _)
      ((two_mul_lt_spikedSampleSize m).trans (spikedSampleSize_lt_spikedDim m))⟩
  have hi₀ : (spikedFrame m).rowL2Norm i₀ = (Real.sqrt ((m : ℝ) + 4))⁻¹ := by
    refine (sq_eq_sq₀ ((spikedFrame m).rowL2Norm_nonneg i₀) (by positivity)).mp ?_
    rw [(spikedFrame m).rowL2Norm_sq i₀, Fin.sum_univ_two]
    simp [i₀, spikedFrame]
  exact hi₀.symm.trans_le ((spikedFrame m).rowL2Norm_le_maxRowEuclideanNorm i₀)

/-- `spikedCov m` is positive semidefinite. -/
theorem spikedCov_posSemidef (m : ℕ) : (spikedCov m).PosSemidef := by
  rw [spikedCov]
  let B : Matrix (Fin (spikedDim m)) (Fin 2) ℝ :=
    spikedFrame m * Matrix.diagonal ![Real.sqrt 6, Real.sqrt 4]
  have hdiag_sq : Matrix.diagonal ![Real.sqrt 6, Real.sqrt 4] *
      Matrix.diagonal ![Real.sqrt 6, Real.sqrt 4] = Matrix.diagonal ![(6 : ℝ), 4] := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext j; fin_cases j <;> simp [← sq]
  have hB : B * Bᵀ = spikedFrame m * Matrix.diagonal ![(6 : ℝ), 4] * (spikedFrame m)ᵀ := by
    dsimp only [B]
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.diagonal _), hdiag_sq, Matrix.mul_assoc]
  have h1 : (spikedFrame m * Matrix.diagonal ![(6 : ℝ), 4] * (spikedFrame m)ᵀ).PosSemidef := by
    rw [← hB]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose B
  have h2 : (supportDiagProj (spikedSupport m)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by split_ifs <;> norm_num
  exact (h1.add h2).add Matrix.PosSemidef.one

/-- Off-diagonal coupling of `spikedCov m`: entry $(0, 1)$ equals $6 / (m + 4) \ne 0$. -/
theorem spikedCov_exists_offDiag_ne_zero (m : ℕ) :
    ∃ i j : Fin (spikedDim m), i ≠ j ∧ spikedCov m i j ≠ 0 := by
  have hp : 2 < spikedDim m :=
    lt_of_lt_of_le (by omega : 2 < 2 * (m + 4))
      ((two_mul_lt_spikedSampleSize m).le.trans (spikedSampleSize_lt_spikedDim m).le)
  let i₀ : Fin (spikedDim m) := ⟨0, by omega⟩
  let i₁ : Fin (spikedDim m) := ⟨1, by omega⟩
  have hne01 : i₀ ≠ i₁ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [i₀, i₁] at hv; omega
  refine ⟨i₀, i₁, hne01, ?_⟩
  have hb_pos : (0 : ℝ) < (m : ℝ) + 4 := by positivity
  have hf00 : spikedFrame m i₀ 0 = (Real.sqrt ((m : ℝ) + 4))⁻¹ := by
    have h0 : i₀.val < m + 4 := by dsimp [i₀]; omega
    simp [spikedFrame, h0]
  have hf10 : spikedFrame m i₁ 0 = (Real.sqrt ((m : ℝ) + 4))⁻¹ := by
    have h1 : i₁.val < m + 4 := by dsimp [i₁]; omega
    simp [spikedFrame, h1]
  have hf01 : spikedFrame m i₀ 1 = 0 := by
    have hn0 : ¬ (m + 4 ≤ i₀.val ∧ i₀.val < 2 * (m + 4)) := by dsimp [i₀]; omega
    simp [spikedFrame, hn0]
  have hval : spikedCov m i₀ i₁ = 6 * ((m : ℝ) + 4)⁻¹ := by
    rw [spikedCov, Matrix.add_apply, Matrix.add_apply, supportDiagProj,
      Matrix.diagonal_apply_ne _ hne01, Matrix.one_apply_ne hne01, add_zero, add_zero,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [Matrix.transpose_apply, Matrix.diagonal_apply, Fin.isValue, zero_ne_one,
      one_ne_zero, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, hf00, hf10, hf01,
      mul_zero, zero_mul, add_zero]
    rw [mul_comm _ (6 : ℝ), mul_assoc, ← sq, inv_pow, Real.sq_sqrt hb_pos.le]
  rw [hval]
  positivity

/-- Diagonal bounds for `spikedCov m`: $(\Sigma_m)_{ii} \ge 2$ on $J_m$, $(\Sigma_m)_{ii} = 1$
outside $J_m$, and $(\Sigma_m)_{ii} \le 8$ everywhere. -/
theorem spikedCov_diag_bounds (m : ℕ) (i : Fin (spikedDim m)) :
    (i ∈ spikedSupport m → 2 ≤ spikedCov m i i) ∧
      (i ∉ spikedSupport m → spikedCov m i i = 1) ∧
      spikedCov m i i ≤ 8 := by
  have hsq_sum : (spikedFrame m i 0) ^ 2 + (spikedFrame m i 1) ^ 2 ≤ 1 := by
    have hrow := (spikedFrame m).rowL2Norm_le_maxRowEuclideanNorm i
    rw [spikedFrame_maxRowEuclideanNorm, card_spikedSupport] at hrow
    have hsq := pow_le_pow_left₀ ((spikedFrame m).rowL2Norm_nonneg i) hrow 2
    rw [(spikedFrame m).rowL2Norm_sq i, Fin.sum_univ_two,
      Real.sq_sqrt (by positivity)] at hsq
    refine hsq.trans ?_
    rw [div_le_one (by positivity)]
    have : (8 : ℝ) ≤ ((2 * (m + 4) : ℕ) : ℝ) := by exact_mod_cast (by omega : 8 ≤ 2 * (m + 4))
    linarith
  have hquad_eq : (spikedFrame m * Matrix.diagonal ![(6 : ℝ), 4] * (spikedFrame m)ᵀ) i i =
      6 * (spikedFrame m i 0) ^ 2 + 4 * (spikedFrame m i 1) ^ 2 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [Matrix.transpose_apply, Matrix.diagonal_apply, Fin.isValue, zero_ne_one,
      one_ne_zero, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero,
      zero_add]
    ring
  refine ⟨fun hi ↦ ?_, fun hi ↦ ?_, ?_⟩
  · rw [spikedCov, Matrix.add_apply, Matrix.add_apply, hquad_eq, supportDiagProj,
      Matrix.diagonal_apply_eq]
    simp only [hi, ↓reduceIte, Matrix.one_apply_eq]
    nlinarith [sq_nonneg (spikedFrame m i 0), sq_nonneg (spikedFrame m i 1)]
  · rw [spikedCov, Matrix.add_apply, Matrix.add_apply, hquad_eq, supportDiagProj,
      Matrix.diagonal_apply_eq]
    simp only [hi, ↓reduceIte, Matrix.one_apply_eq,
      spikedFrame_eq_zero_of_notMem m hi 0, spikedFrame_eq_zero_of_notMem m hi 1]
    ring
  · rw [spikedCov, Matrix.add_apply, Matrix.add_apply, hquad_eq, supportDiagProj,
      Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    have hproj_le : (if i ∈ spikedSupport m then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    nlinarith [sq_nonneg (spikedFrame m i 0), sq_nonneg (spikedFrame m i 1)]

/-- Eigenvector equation $\Sigma_m U_m = U_m \mathrm{diag}(8, 6)$. -/
theorem spikedCov_mul_spikedFrame (m : ℕ) :
    spikedCov m * spikedFrame m = spikedFrame m * Matrix.diagonal ![(8 : ℝ), 6] := by
  have hPJ : supportDiagProj (spikedSupport m) * spikedFrame m = spikedFrame m := by
    ext i j
    rw [supportDiagProj, Matrix.diagonal_mul]
    by_cases hi : i ∈ spikedSupport m
    · simp [hi]
    · simp [hi, spikedFrame_eq_zero_of_notMem m hi j]
  have horth : (spikedFrame m)ᵀ * spikedFrame m = 1 :=
    Matrix.isOrthonormalCols_iff.mp (spikedFrame_isOrthonormalCols m)
  rw [spikedCov, Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc (spikedFrame m * _), horth,
    Matrix.mul_one, hPJ, Matrix.one_mul]
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_diagonal]
  fin_cases j <;> simp <;> ring

private lemma spikedEigenProfile_antitone (m : ℕ) : Antitone (spikedEigenProfile m) := by
  intro r₁ r₂ hr
  have hle : r₁.val ≤ r₂.val := hr
  simp only [spikedEigenProfile]
  split_ifs <;> norm_num <;> omega

/-- Exact sorted spectrum of `spikedCov m`: for every $j < p_m$,
$\lambda_{j+1}(\Sigma_m) = \mathrm{spikedEigenProfile}\,m\,j$. -/
theorem eigenval_spikedCov_eq (m : ℕ) {j : ℕ} (hj : j < spikedDim m) :
    eigenval (spikedCov m) j = spikedEigenProfile m ⟨j, hj⟩ := by
  have hsp : 2 * (m + 4) ≤ spikedDim m :=
    (two_mul_lt_spikedSampleSize m).le.trans (spikedSampleSize_lt_spikedDim m).le
  have hcard_J : Fintype.card (spikedSupport m) = 2 * (m + 4) :=
    (Fintype.card_coe (spikedSupport m)).trans (card_spikedSupport m)
  let d2 := Fintype.card (spikedSupport m) - 2
  let d3 := spikedDim m - 2 * (m + 4)
  have hd2_eq : 2 + d2 = 2 * (m + 4) := by omega
  have hUJ_orth : (restrictRows (spikedSupport m) (spikedFrame m)).IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    have hUU := Matrix.isOrthonormalCols_iff.mp (spikedFrame_isOrthonormalCols m)
    ext j₁ j₂; rw [← hUU, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, restrictRows_apply]
    rw [Finset.sum_coe_sort (spikedSupport m)
      (fun i ↦ spikedFrame m i j₁ * spikedFrame m i j₂)]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hiJ ↦ by
      rw [spikedFrame_eq_zero_of_notMem m hiJ j₁, zero_mul]
  obtain ⟨V₀, _, _, hV₀_sum⟩ := Matrix.exists_isOrthonormalCols_compl_of_fintype hUJ_orth
  let e_d2 : Fin (Fintype.card (spikedSupport m) - Fintype.card (Fin 2)) ≃ Fin d2 :=
    finCongr (by simp [d2])
  let Vperp : Matrix (spikedSupport m) (Fin d2) ℝ := V₀.submatrix id e_d2.symm
  have hVp_sum : restrictRows (spikedSupport m) (spikedFrame m) *
      (restrictRows (spikedSupport m) (spikedFrame m))ᵀ + Vperp * Vperpᵀ = 1 := by
    convert hV₀_sum using 2
    ext i₁ i₂
    simp only [Vperp, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    exact e_d2.symm.sum_comp fun l ↦ V₀ i₁ l * V₀ i₂ l
  let W2 : Matrix (Fin (spikedDim m)) (Fin d2) ℝ := embedRows (spikedSupport m) Vperp
  let W3 : Matrix (Fin (spikedDim m)) (Fin d3) ℝ :=
    Matrix.of fun i r ↦ if i.val = 2 * (m + 4) + r.val then 1 else 0
  have hsum_J : spikedFrame m * (spikedFrame m)ᵀ + W2 * W2ᵀ =
      supportDiagProj (spikedSupport m) := by
    ext i₁ i₂
    by_cases hi₁ : i₁ ∈ spikedSupport m <;> by_cases hi₂ : i₂ ∈ spikedSupport m
    · have hentry := congr_fun (congr_fun hVp_sum ⟨i₁, hi₁⟩) ⟨i₂, hi₂⟩
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, restrictRows_apply,
        Matrix.one_apply, Subtype.mk.injEq] at hentry
      simp only [W2, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        embedRows_apply_of_mem _ Vperp hi₁, embedRows_apply_of_mem _ Vperp hi₂, supportDiagProj,
        Matrix.diagonal_apply, hi₁, ↓reduceIte]
      exact hentry
    · have hne : i₁ ≠ i₂ := by rintro rfl; exact hi₂ hi₁
      simp only [W2, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        spikedFrame_eq_zero_of_notMem m hi₂, embedRows_apply_of_notMem _ Vperp hi₂,
        mul_zero, Finset.sum_const_zero, add_zero, supportDiagProj, Matrix.diagonal_apply_ne _ hne]
    · have hne : i₁ ≠ i₂ := by rintro rfl; exact hi₁ hi₂
      simp only [W2, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        spikedFrame_eq_zero_of_notMem m hi₁, embedRows_apply_of_notMem _ Vperp hi₁,
        zero_mul, Finset.sum_const_zero, add_zero, supportDiagProj, Matrix.diagonal_apply_ne _ hne]
    · simp only [W2, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        spikedFrame_eq_zero_of_notMem m hi₁, embedRows_apply_of_notMem _ Vperp hi₁,
        zero_mul, Finset.sum_const_zero, add_zero, supportDiagProj, Matrix.diagonal_apply,
        hi₁, ↓reduceIte, ite_self]
  have hsum_Jc : W3 * W3ᵀ = 1 - supportDiagProj (spikedSupport m) := by
    ext i₁ i₂
    by_cases heq : i₁ = i₂
    · subst heq
      simp only [W3, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, ite_mul, one_mul,
        zero_mul, Matrix.sub_apply, Matrix.one_apply_eq, supportDiagProj, Matrix.diagonal_apply_eq]
      by_cases hi : i₁ ∈ spikedSupport m
      · have hlt : i₁.val < 2 * (m + 4) := (Finset.mem_filter.mp hi).2
        simp only [hi, ↓reduceIte, sub_self]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hne_val : i₁.val ≠ 2 * (m + 4) + r.val := by omega
        simp [hne_val]
      · have hge : 2 * (m + 4) ≤ i₁.val := by simpa [spikedSupport] using hi
        let r₀ : Fin d3 := ⟨i₁.val - 2 * (m + 4), by have := i₁.isLt; omega⟩
        simp only [hi, ↓reduceIte, sub_zero]
        rw [Finset.sum_eq_single r₀]
        · have heq0 : i₁.val = 2 * (m + 4) + r₀.val := by dsimp [r₀]; omega
          simp [heq0]
        · intro r _ hr
          have hne_val : i₁.val ≠ 2 * (m + 4) + r.val :=
            fun hv ↦ hr (Fin.ext (by dsimp [r₀]; omega))
          simp [hne_val]
        · exact fun h ↦ absurd (Finset.mem_univ r₀) h
    · simp only [W3, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.sub_apply,
        Matrix.one_apply_ne heq, supportDiagProj, Matrix.diagonal_apply_ne _ heq, sub_zero]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hr1 : i₁.val = 2 * (m + 4) + r.val
      · have hr2 : i₂.val ≠ 2 * (m + 4) + r.val := fun hv ↦ heq (Fin.ext (hr1.trans hv.symm))
        simp [hr1, hr2]
      · simp [hr1]
  let W12 : Matrix (Fin (spikedDim m)) (Fin 2 ⊕ Fin d2) ℝ := Matrix.fromCols (spikedFrame m) W2
  let W : Matrix (Fin (spikedDim m)) ((Fin 2 ⊕ Fin d2) ⊕ Fin d3) ℝ :=
    Matrix.fromCols W12 W3
  have hWWt : W * Wᵀ = 1 := by
    rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
    have hW12 : W12 * W12ᵀ = spikedFrame m * (spikedFrame m)ᵀ + W2 * W2ᵀ := by
      rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
    rw [hW12, hsum_J, hsum_Jc, add_sub_cancel]
  let dFn : (Fin 2 ⊕ Fin d2) ⊕ Fin d3 → ℝ :=
    Sum.elim (Sum.elim ![(8 : ℝ), 6] (fun _ ↦ 2)) (fun _ ↦ 1)
  have hS_WDW : spikedCov m = W * Matrix.diagonal dFn * Wᵀ := by
    have hsplit1 : W * Matrix.diagonal dFn * Wᵀ =
        W12 * Matrix.diagonal (Sum.elim ![(8 : ℝ), 6] (fun _ : Fin d2 ↦ (2 : ℝ))) * W12ᵀ +
          W3 * Matrix.diagonal (fun _ : Fin d3 ↦ (1 : ℝ)) * W3ᵀ := by
      have hd1 : Matrix.diagonal dFn =
          Matrix.fromBlocks (Matrix.diagonal (Sum.elim ![(8 : ℝ), 6] (fun _ : Fin d2 ↦ (2 : ℝ))))
            0 0 (Matrix.diagonal (fun _ : Fin d3 ↦ (1 : ℝ))) := by
        ext (x | x) (y | y) <;> simp [dFn, Matrix.diagonal]
      have hmul1 : W * Matrix.diagonal dFn =
          Matrix.fromCols
            (W12 * Matrix.diagonal (Sum.elim ![(8 : ℝ), 6] (fun _ : Fin d2 ↦ (2 : ℝ))))
            (W3 * Matrix.diagonal (fun _ : Fin d3 ↦ (1 : ℝ))) := by
        rw [hd1]; dsimp only [W]
        rw [Matrix.fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.mul_zero, add_zero, zero_add]
      rw [hmul1, Matrix.transpose_fromCols W12 W3, Matrix.fromCols_mul_fromRows]
    have hsplit2 : W12 * Matrix.diagonal (Sum.elim ![(8 : ℝ), 6] (fun _ : Fin d2 ↦ (2 : ℝ))) *
        W12ᵀ = spikedFrame m * Matrix.diagonal ![(8 : ℝ), 6] * (spikedFrame m)ᵀ +
          W2 * Matrix.diagonal (fun _ : Fin d2 ↦ (2 : ℝ)) * W2ᵀ := by
      have hd2 : Matrix.diagonal (Sum.elim ![(8 : ℝ), 6] (fun _ : Fin d2 ↦ (2 : ℝ))) =
          Matrix.fromBlocks (Matrix.diagonal ![(8 : ℝ), 6]) 0 0
            (Matrix.diagonal (fun _ : Fin d2 ↦ (2 : ℝ))) := by
        ext (x | x) (y | y) <;> simp [Matrix.diagonal]
      have hmul2 : W12 * Matrix.diagonal (Sum.elim ![(8 : ℝ), 6] (fun _ : Fin d2 ↦ (2 : ℝ))) =
          Matrix.fromCols (spikedFrame m * Matrix.diagonal ![(8 : ℝ), 6])
            (W2 * Matrix.diagonal (fun _ : Fin d2 ↦ (2 : ℝ))) := by
        rw [hd2]; dsimp only [W12]
        rw [Matrix.fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.mul_zero, add_zero, zero_add]
      rw [hmul2, Matrix.transpose_fromCols (spikedFrame m) W2, Matrix.fromCols_mul_fromRows]
    have h86 : spikedFrame m * Matrix.diagonal ![(8 : ℝ), 6] * (spikedFrame m)ᵀ =
        spikedFrame m * Matrix.diagonal ![(6 : ℝ), 4] * (spikedFrame m)ᵀ +
          (2 : ℝ) • (spikedFrame m * (spikedFrame m)ᵀ) := by
      ext i₁ i₂
      simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hW2_two : W2 * Matrix.diagonal (fun _ : Fin d2 ↦ (2 : ℝ)) * W2ᵀ =
        (2 : ℝ) • (W2 * W2ᵀ) := by
      have hd_smul : Matrix.diagonal (fun _ : Fin d2 ↦ (2 : ℝ)) = (2 : ℝ) • 1 := by
        ext a b; by_cases h : a = b <;> simp [h]
      rw [hd_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    have hW3_one : W3 * Matrix.diagonal (fun _ : Fin d3 ↦ (1 : ℝ)) * W3ᵀ = W3 * W3ᵀ := by
      rw [Matrix.diagonal_one, Matrix.mul_one]
    rw [hsplit1, hsplit2, h86, hW2_two, hW3_one, add_assoc (spikedFrame m * _ * _),
      ← smul_add (2 : ℝ), hsum_J, hsum_Jc, spikedCov]
    ext i₁ i₂; simp; ring
  let e12 : Fin 2 ⊕ Fin d2 ≃ Fin (2 * (m + 4)) :=
    finSumFinEquiv.trans (finCongr hd2_eq)
  let eAll : (Fin 2 ⊕ Fin d2) ⊕ Fin d3 ≃ Fin (spikedDim m) :=
    (Equiv.sumCongr e12 (Equiv.refl (Fin d3))).trans
      (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hsp)))
  have hdFn_eq : ∀ u : (Fin 2 ⊕ Fin d2) ⊕ Fin d3,
      dFn u = spikedEigenProfile m (eAll u) := by
    rintro ((j2 | r2) | rc)
    · fin_cases j2 <;> simp [dFn, eAll, e12, spikedEigenProfile]
    · have hr_ne1 : 2 + r2.val ≠ 1 := by omega
      have hr_lt : 2 + r2.val < 2 * (m + 4) := by have := r2.isLt; omega
      simp [dFn, eAll, e12, spikedEigenProfile, hr_ne1, hr_lt]
    · have hne1 : 2 * (m + 4) + rc.val ≠ 1 := by omega
      have hnotlt : ¬ (2 * (m + 4) + rc.val < 2 * (m + 4)) := by omega
      simp [dFn, eAll, spikedEigenProfile, hne1, hnotlt]
  let Q : Matrix (Fin (spikedDim m)) (Fin (spikedDim m)) ℝ := W.submatrix id eAll.symm
  let D : Matrix (Fin (spikedDim m)) (Fin (spikedDim m)) ℝ :=
    Matrix.diagonal (spikedEigenProfile m)
  have hQQt : Q * Qᵀ = 1 := by
    calc Q * Qᵀ = (W * Wᵀ).submatrix id id := by
          ext i₁ i₂
          simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
          exact eAll.symm.sum_comp fun u ↦ W i₁ u * W i₂ u
      _ = 1 := by rw [hWWt]; rfl
  have hS_QDQ : spikedCov m = Q * D * Qᵀ := by
    rw [hS_WDW]
    ext i₁ i₂
    simp only [Q, D, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.diagonal_apply]
    rw [← eAll.symm.sum_comp fun u ↦
      (∑ v, W i₁ v * (if v = u then dFn v else 0)) * W i₂ u]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    rw [← eAll.symm.sum_comp fun v ↦
      W i₁ v * (if v = eAll.symm r then dFn v else 0)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hvr : v = r
    · subst hvr; simp [hdFn_eq]
    · simp [eAll.symm.injective.ne hvr, hvr]
  have hHerm : (spikedCov m).IsHermitian := (spikedCov_posSemidef m).isHermitian
  have hchar : (spikedCov m).charpoly = D.charpoly := by
    rw [hS_QDQ, Matrix.mul_assoc Q D, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
      mul_eq_one_comm.mp hQQt, Matrix.mul_one]
  have hrootsS : (spikedCov m).charpoly.roots = Multiset.map hHerm.eigenvalues₀ Finset.univ.val :=
    by simpa [Function.comp_def] using hHerm.roots_charpoly_eq_eigenvalues₀
  have hrootsD : D.charpoly.roots = Multiset.map (spikedEigenProfile m) Finset.univ.val := by
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp [Polynomial.roots_X_sub_C]
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  let eCard : Fin (spikedDim m) ≃ Fin (Fintype.card (Fin (spikedDim m))) :=
    finCongr (Fintype.card_fin (spikedDim m)).symm
  have hmset : Multiset.map (hHerm.eigenvalues₀ ∘ eCard) Finset.univ.val =
      Multiset.map (spikedEigenProfile m) Finset.univ.val := by
    have hmap : Multiset.map (hHerm.eigenvalues₀ ∘ eCard) Finset.univ.val =
        Multiset.map hHerm.eigenvalues₀ Finset.univ.val := by
      have hfv : Finset.univ.val.map (⇑eCard) = Finset.univ.val := by simp
      rw [← hfv, Multiset.map_map]
    rw [hmap, ← hrootsS, hchar, hrootsD]
  have hanti_eig : Antitone (hHerm.eigenvalues₀ ∘ eCard) := fun r₁ r₂ hr ↦
    hHerm.eigenvalues₀_antitone hr
  have hsort : ∀ (g : Fin (spikedDim m) → ℝ), Antitone g →
      (Multiset.map g Finset.univ.val).sort (· ≥ ·) = List.ofFn g := fun g hg ↦ by
    have hmeq : Multiset.map g Finset.univ.val = ↑(List.ofFn g) := by simp [Fin.univ_val_map]
    rw [hmeq, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hg.sortedGE_ofFn
  have hfun_eq : hHerm.eigenvalues₀ ∘ eCard = spikedEigenProfile m :=
    List.ofFn_inj.mp ((hsort _ hanti_eig).symm.trans
      (hmset ▸ hsort _ (spikedEigenProfile_antitone m)))
  have hj_card : j < Fintype.card (Fin (spikedDim m)) := by simpa using hj
  rw [eigenval_eq_eigenvalues₀ hHerm hj_card]
  exact congr_fun hfun_eq ⟨j, hj⟩

/-- Top three sorted eigenvalues of `spikedCov m`: $\lambda_1 = 8$, $\lambda_2 = 6$, and
$\lambda_3 = 2$. -/
theorem spikedCov_top_eigenvals (m : ℕ) :
    eigenval (spikedCov m) 0 = 8 ∧
      eigenval (spikedCov m) 1 = 6 ∧
      eigenval (spikedCov m) 2 = 2 := by
  have hp : 2 < spikedDim m :=
    lt_of_lt_of_le (by omega : 2 < 2 * (m + 4))
      ((two_mul_lt_spikedSampleSize m).le.trans (spikedSampleSize_lt_spikedDim m).le)
  refine ⟨?_, ?_, ?_⟩
  · rw [eigenval_spikedCov_eq m (by omega : 0 < spikedDim m)]; simp [spikedEigenProfile]
  · rw [eigenval_spikedCov_eq m (by omega : 1 < spikedDim m)]; simp [spikedEigenProfile]
  · rw [eigenval_spikedCov_eq m hp]; simp [spikedEigenProfile]

/-- `spikedFrame m` is a genuine sparse leading $2$-eigenframe of `spikedCov m` supported on
`spikedSupport m`. -/
theorem spikedFrame_isSparseLeadingEigenframe (m : ℕ) :
    IsSparseLeadingEigenframe (spikedCov m) (spikedSupport m) 2 (spikedFrame m) := by
  obtain ⟨he0, he1, _⟩ := spikedCov_top_eigenvals m
  refine ⟨spikedCov_posSemidef m,
    ⟨(spikedCov_posSemidef m).isHermitian, spikedFrame_isOrthonormalCols m, ?_⟩,
    fun i hi ↦ spikedFrame_eq_zero_of_notMem m hi⟩
  rw [spikedCov_mul_spikedFrame m, topEigenDiag_def]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j
  · simp [he0]
  · simp
  · simp
  · simp [he1]

/-- Non-degeneracy of the orthogonal support block:
$\Sigma_{J_m J_m}^\perp = \mathrm{sigmaSubmatrixPerp}(\Sigma_m, J_m, 2, U_m) \ne 0$. -/
theorem spikedCov_sigmaSubmatrixPerp_ne_zero (m : ℕ) :
    sigmaSubmatrixPerp (spikedCov m) (spikedSupport m) 2 (spikedFrame m) ≠ 0 := by
  have hp : 2 < spikedDim m :=
    lt_of_lt_of_le (by omega : 2 < 2 * (m + 4))
      ((two_mul_lt_spikedSampleSize m).le.trans (spikedSampleSize_lt_spikedDim m).le)
  let i₂ : Fin (spikedDim m) := ⟨2, hp⟩
  have hi₂_mem : i₂ ∈ spikedSupport m := by simp [spikedSupport, i₂]; omega
  intro hzero
  have hentry := congr_fun (congr_fun hzero ⟨i₂, hi₂_mem⟩) ⟨i₂, hi₂_mem⟩
  rw [sigmaSubmatrixPerp_def] at hentry
  obtain ⟨he0, he1, _⟩ := spikedCov_top_eigenvals m
  have hb_pos : (0 : ℝ) < (m : ℝ) + 4 := by positivity
  have hsq : ((Real.sqrt ((m : ℝ) + 4))⁻¹) ^ 2 = ((m : ℝ) + 4)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hb_pos.le]
  have hf0 : spikedFrame m i₂ 0 = (Real.sqrt ((m : ℝ) + 4))⁻¹ := by
    have hlt2 : i₂.val < m + 4 := by dsimp [i₂]; omega
    simp [spikedFrame, hlt2]
  have hf1 : spikedFrame m i₂ 1 = 0 := by
    have hnot2 : ¬ (m + 4 ≤ i₂.val ∧ i₂.val < 2 * (m + 4)) := by dsimp [i₂]; omega
    simp [spikedFrame, hnot2]
  have hcov_ii : spikedCov m i₂ i₂ = 6 * ((m : ℝ) + 4)⁻¹ + 2 := by
    rw [spikedCov, Matrix.add_apply, Matrix.add_apply, supportDiagProj,
      Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [hi₂_mem, ↓reduceIte, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.isValue,
      zero_ne_one, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero,
      zero_add, hf0, hf1]
    linear_combination 6 * hsq
  have htop_ii : (restrictRows (spikedSupport m) (spikedFrame m) *
      topEigenDiag (spikedCov m) 2 *
      (restrictRows (spikedSupport m) (spikedFrame m))ᵀ) ⟨i₂, hi₂_mem⟩ ⟨i₂, hi₂_mem⟩ =
      8 * ((m : ℝ) + 4)⁻¹ := by
    rw [topEigenDiag_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.transpose_apply, restrictRows_apply, Matrix.diagonal_apply, Fin.isValue,
      zero_ne_one, one_ne_zero, ↓reduceIte, Fin.val_zero, Fin.val_one, he0, he1, hf0, hf1,
      mul_zero, add_zero, zero_add]
    linear_combination 8 * hsq
  rw [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.zero_apply, hcov_ii, htop_ii] at hentry
  have hm4 : (4 : ℝ) ≤ (m : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hinv_le : ((m : ℝ) + 4)⁻¹ ≤ 1 / 4 := by
    rw [one_div, inv_le_inv₀ hb_pos (by norm_num)]
    exact hm4
  linarith

end DeterministicStructure

/-! ### 3. Joint Verification of Assumptions 1--5 and Sparsistency of Diagonal Thresholding -/

section JointAssumptions

private lemma log_spikedDim_le (m : ℕ) :
    Real.log (spikedDim m : ℝ) ≤ 5 * ((m : ℝ) + 4) := by
  have hb_pos : (0 : ℝ) < (m : ℝ) + 4 := by positivity
  rw [spikedDim, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  have hlog_le : Real.log ((m : ℝ) + 4) ≤ (m : ℝ) + 4 := by
    linarith [Real.log_le_sub_one_of_pos hb_pos]
  have hcast : ((m + 4 : ℕ) : ℝ) = (m : ℝ) + 4 := by push_cast; ring
  rw [hcast]
  linarith

private lemma tendsto_inv_add_four :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) + 4)⁻¹) atTop (𝓝 0) := by
  have htop : Tendsto (fun m : ℕ ↦ (m : ℝ) + 4) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact tendsto_inv_atTop_zero.comp htop

private lemma tendsto_sqrt_of_tendsto_zero {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun m ↦ Real.sqrt (f m)) atTop (𝓝 0) := by
  have hcomp := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hf
  rwa [Real.sqrt_zero] at hcomp

/-- The high-dimensional dimension schedule satisfies `SeqAssumptionDimensions`. -/
theorem spiked_seqAssumptionDimensions :
    SeqAssumptionDimensions spikedSampleSize spikedDim (fun _ ↦ 2)
      (fun m ↦ (spikedSupport m).card) := by
  refine ⟨fun m ↦ ?_, ?_, ?_⟩
  · dsimp only
    rw [card_spikedSupport]
    have h2 : 2 * (m + 4) ≤ spikedSampleSize m := (two_mul_lt_spikedSampleSize m).le
    have hp : 2 ≤ spikedDim m := two_le_spikedDim m
    have hn : 1 ≤ spikedSampleSize m := by
      rw [spikedSampleSize]
      exact Nat.one_le_pow 4 (m + 4) (by omega)
    exact ⟨hn, hp, by omega, by omega, h2⟩
  · have hmaj : Tendsto (fun m : ℕ ↦ 10 * (((m : ℝ) + 4)⁻¹) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_inv_add_four.pow 2).const_mul (10 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj (fun m ↦ ?_)
      (fun m ↦ ?_)
    · dsimp only
      have hlog_nn : 0 ≤ Real.log (spikedDim m : ℝ) := by
        linarith [half_le_log_of_two_le (two_le_spikedDim m)]
      positivity
    · dsimp only
      rw [card_spikedSupport, spikedSampleSize]
      have hb_pos : (0 : ℝ) < (m : ℝ) + 4 := by positivity
      have hlog := log_spikedDim_le m
      have hcast_s : ((2 * (m + 4) : ℕ) : ℝ) = 2 * ((m : ℝ) + 4) := by push_cast; ring
      have hcast_n : (((m + 4) ^ 4 : ℕ) : ℝ) = ((m : ℝ) + 4) ^ 4 := by push_cast; ring
      rw [hcast_s, hcast_n]
      calc 2 * ((m : ℝ) + 4) * Real.log (spikedDim m : ℝ) / ((m : ℝ) + 4) ^ 4
          ≤ 2 * ((m : ℝ) + 4) * (5 * ((m : ℝ) + 4)) / ((m : ℝ) + 4) ^ 4 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlog (by positivity)) (by positivity)
        _ = 10 * (((m : ℝ) + 4)⁻¹) ^ 2 := by field_simp [hb_pos.ne']; ring
  · have heq : (fun m : ℕ ↦ ((2 : ℕ) : ℝ) / ((spikedSupport m).card : ℝ)) =
        fun m : ℕ ↦ ((m : ℝ) + 4)⁻¹ := by
      ext m
      rw [card_spikedSupport]
      have hb_pos : (0 : ℝ) < (m : ℝ) + 4 := by positivity
      push_cast; field_simp [hb_pos.ne']
    rw [heq]; exact tendsto_inv_add_four

/-- `AssumptionRandomness` holds at every $m$ with sub-Gaussian parameter $K = 2$ on the canonical
Gaussian product measure `spikedProb m`. -/
theorem spiked_assumptionRandomness (m : ℕ) :
    AssumptionRandomness (spikedProb m) 2 (spikedCov m) (spikedSupport m) 2
      (spikedFrame m) (spikedNoise m) :=
  ⟨spikedFrame_isSparseLeadingEigenframe m,
    isSubgaussianNoiseMatrix_pi_gaussianReal (spikedSampleSize m) (spikedDim m)⟩

/-- `AssumptionClarity` holds at every $m$ with $c_{\mathrm{inc}} = 1$, $\lambda = 6$, and
$\kappa = 4 / 3$. -/
theorem spiked_assumptionClarity (m : ℕ) :
    AssumptionClarity (spikedCov m) (spikedSupport m) 2 (spikedFrame m) 1 6 (4 / 3) := by
  obtain ⟨he0, he1, he2⟩ := spikedCov_top_eigenvals m
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · push_cast; rw [spikedFrame_maxRowEuclideanNorm m, one_mul]
  · push_cast; rw [card_spikedSupport, one_mul]
    refine (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt (by positivity)]
    have : (8 : ℝ) ≤ ((2 * (m + 4) : ℕ) : ℝ) := by exact_mod_cast (by omega : 8 ≤ 2 * (m + 4))
    linarith
  · change eigenval (spikedCov m) 2 ≤ 6 / 2; linarith
  · change 6 ≤ eigenval (spikedCov m) 1; linarith
  · linarith

/-- `AssumptionEigenvalues` holds eventually along the sequence with gap parameter
$\varepsilon = 1 / 4 > 1 / 64$. -/
theorem spiked_eventually_assumptionEigenvalues :
    ∀ᶠ m in atTop,
      AssumptionEigenvalues (spikedCov m) 2
        (spectralConcRadius 2 (spikedCov m) (spikedSupport m) (spikedSampleSize m)) (1 / 4) := by
  obtain ⟨hbasic, hslog, _⟩ := spiked_seqAssumptionDimensions
  have hrad_tendsto : Tendsto
      (fun m ↦ spectralConcRadius 2 (spikedCov m) (spikedSupport m) (spikedSampleSize m))
      atTop (𝓝 0) := by
    have hmaj : Tendsto
        (fun m ↦ specConcConst 2 * 8 * 3 *
          Real.sqrt (((spikedSupport m).card : ℝ) * Real.log (spikedDim m : ℝ) /
            (spikedSampleSize m : ℝ))) atTop (𝓝 0) := by
      have hsq0 := tendsto_sqrt_of_tendsto_zero hslog
      have hmul := hsq0.const_mul (specConcConst 2 * 8 * 3)
      rwa [mul_zero] at hmul
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj (fun m ↦ ?_)
      (fun m ↦ ?_)
    · have h0_nn := eigenval_nonneg_of_posSemidef (spikedCov_posSemidef m) 0
      rw [spectralConcRadius_def, specConcConst_def]; positivity
    · obtain ⟨hn, hp, hk1, hks, _⟩ := hbasic m
      rw [spectralConcRadius_def, (spikedCov_top_eigenvals m).1, mul_assoc (specConcConst 2 * 8)]
      exact (mul_le_mul_of_nonneg_left
        (sqrt_div_add_sqrt_log_div_le_three_mul (hk1.trans hks) hp hn)
        (by rw [specConcConst_def]; positivity)).trans_eq (by ring)
  filter_upwards [hrad_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with m hrad
  obtain ⟨_, he1, he2⟩ := spikedCov_top_eigenvals m
  rw [assumptionEigenvalues_def]
  change 1 / 64 < (1 / 4 : ℝ) ∧
    spectralConcRadius 2 (spikedCov m) (spikedSupport m) (spikedSampleSize m) +
      eigenval (spikedCov m) 2 / 8 ≤ eigenval (spikedCov m) 1 / 8 ∧
    2 * eigenval (spikedCov m) 2 < (1 - 1 / 4) * eigenval (spikedCov m) 1
  rw [he1, he2]
  exact ⟨by norm_num, by linarith, by norm_num⟩

/-- Data-driven diagonal thresholding `diagThresholdSPCA` is sparsistent along the high-dimensional
Gaussian spiked Sparse PCA sequence with failure probability $\delta_m = 2 p_m^{-4}$. -/
theorem spiked_eventually_assumptionSparsistency :
    ∀ᶠ m in atTop,
      AssumptionSparsistency (spikedProb m) diagThresholdSPCA (spikedCov m) (spikedNoise m)
        (spikedSupport m) (2 * ((spikedDim m : ℝ) ^ 4)⁻¹) := by
  have hlog_div : Tendsto
      (fun m : ℕ ↦ 6 * Real.log (spikedDim m : ℝ) / (spikedSampleSize m : ℝ)) atTop (𝓝 0) := by
    have hmaj : Tendsto (fun m : ℕ ↦ 30 * (((m : ℝ) + 4)⁻¹) ^ 3) atTop (𝓝 0) := by
      simpa using (tendsto_inv_add_four.pow 3).const_mul (30 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj (fun m ↦ ?_)
      (fun m ↦ ?_)
    · have hlog_nn : 0 ≤ Real.log (spikedDim m : ℝ) := by
        linarith [half_le_log_of_two_le (two_le_spikedDim m)]
      positivity
    · rw [spikedSampleSize]
      have hb_pos : (0 : ℝ) < (m : ℝ) + 4 := by positivity
      have hlog := log_spikedDim_le m
      have hcast_n : (((m + 4) ^ 4 : ℕ) : ℝ) = ((m : ℝ) + 4) ^ 4 := by push_cast; ring
      rw [hcast_n]
      calc 6 * Real.log (spikedDim m : ℝ) / ((m : ℝ) + 4) ^ 4
          ≤ 6 * (5 * ((m : ℝ) + 4)) / ((m : ℝ) + 4) ^ 4 :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = 30 * (((m : ℝ) + 4)⁻¹) ^ 3 := by field_simp [hb_pos.ne']; ring
  have hthr_tendsto : Tendsto
      (fun m : ℕ ↦ bilinConcConst * (2 : ℝ) ^ 2 * Real.sqrt 8 * Real.sqrt 8 *
        Real.sqrt (6 * Real.log (spikedDim m : ℝ) / (spikedSampleSize m : ℝ)))
      atTop (𝓝 0) := by
    have hmul := (tendsto_sqrt_of_tendsto_zero hlog_div).const_mul
      (bilinConcConst * (2 : ℝ) ^ 2 * Real.sqrt 8 * Real.sqrt 8)
    rwa [mul_zero] at hmul
  filter_upwards [hthr_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with m hthr_lt
  have hY : IsSubgaussianNoiseMatrix (spikedProb m) 2 (spikedNoise m) :=
    (spiked_assumptionRandomness m).2
  have : IsProbabilityMeasure (spikedProb m) := hY.isProbabilityMeasure
  have hn : 1 ≤ spikedSampleSize m := by
    rw [spikedSampleSize]
    exact Nat.one_le_pow 4 (m + 4) (by omega)
  have hp : 2 ≤ spikedDim m := two_le_spikedDim m
  have hp_pos : (0 : ℝ) < spikedDim m := by exact_mod_cast (by omega : 0 < spikedDim m)
  have hS_psd := spikedCov_posSemidef m
  let A := CFC.sqrt (spikedCov m)
  have hA_tr : Aᵀ = A := by
    simpa [A, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (spikedCov m))).isHermitian.eq
  have hA_mul : A * A = spikedCov m := CFC.sqrt_mul_sqrt_self (spikedCov m) hS_psd.nonneg
  have hA_rows : ∀ i : Fin (spikedDim m),
      ∑ u : Fin (spikedDim m), (A i u) ^ 2 ≤ (Real.sqrt 8) ^ 2 := fun i ↦ by
    rw [Real.sq_sqrt (by norm_num)]
    have hsq_eq : (∑ u : Fin (spikedDim m), (A i u) ^ 2) = (A * A) i i := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hsym : A u i = A i u := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hA_tr i) u
      rw [hsym, sq]
    rw [hsq_eq, hA_mul]
    exact (spikedCov_diag_bounds m i).2.2
  have hA_cols : ∀ j : Fin (spikedDim m),
      ∑ v : Fin (spikedDim m), (A v j) ^ 2 ≤ (Real.sqrt 8) ^ 2 := fun j ↦ by
    have htr_row := hA_rows j
    refine (Finset.sum_congr rfl fun v _ ↦ ?_).trans_le htr_row
    have hsym : A v j = A j v := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hA_tr j) v
    rw [hsym]
  set L : ℝ := 6 * Real.log (spikedDim m : ℝ)
  have hL0 : 0 ≤ L := by
    dsimp only [L]
    have hlog_nn : 0 ≤ Real.log (spikedDim m : ℝ) := by linarith [half_le_log_of_two_le hp]
    positivity
  have hLn : L ≤ 4 * (spikedSampleSize m : ℝ) := by
    dsimp only [L]
    have hlog := log_spikedDim_le m
    rw [spikedSampleSize]
    have hcast_n : (((m + 4) ^ 4 : ℕ) : ℝ) = ((m : ℝ) + 4) ^ 3 * ((m : ℝ) + 4) := by
      push_cast; ring
    have h64 : (64 : ℝ) ≤ ((m : ℝ) + 4) ^ 3 := by
      have hb4 : (4 : ℝ) ≤ (m : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      nlinarith [sq_nonneg ((m : ℝ) + 4)]
    rw [hcast_n]
    calc 6 * Real.log (spikedDim m : ℝ)
        ≤ 6 * (5 * ((m : ℝ) + 4)) := by linarith
      _ = 30 * ((m : ℝ) + 4) := by ring
      _ ≤ (4 * ((m : ℝ) + 4) ^ 3) * ((m : ℝ) + 4) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 4 * (((m : ℝ) + 4) ^ 3 * ((m : ℝ) + 4)) := by ring
  have hconc := bilin_noiseSampleGram_concentration hn hY A A (Real.sqrt_nonneg 8)
    (Real.sqrt_nonneg 8) hA_rows hA_cols hL0 hLn
  have hm_diag : ∀ i : Fin (spikedDim m),
      Measurable (fun ω ↦ sampleCov (spikedCov m) (spikedNoise m) ω i i) := fun i ↦ by
    simp_rw [sampleCov_eq_sqrt_mul_noiseSampleGram, Matrix.mul_apply, noiseSampleGram_def,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
    refine Finset.measurable_sum Finset.univ fun v _ ↦ ?_
    refine (Finset.measurable_sum Finset.univ fun u _ ↦ ?_).mul_const _
    refine measurable_const.mul (measurable_const.mul ?_)
    exact Finset.measurable_sum Finset.univ fun q _ ↦
      (hY.2.2.1 q u).mul (hY.2.2.1 q v)
  have hm_sp : MeasurableSet
      {ω | diagThresholdSPCA (sampleCov (spikedCov m) (spikedNoise m) ω) ≠ spikedSupport m} := by
    have heq : {ω | diagThresholdSPCA (sampleCov (spikedCov m) (spikedNoise m) ω) ≠
        spikedSupport m} =
        ⋃ i : Fin (spikedDim m),
          if i ∈ spikedSupport m then
            {ω | ¬ ((3 / 2 : ℝ) < sampleCov (spikedCov m) (spikedNoise m) ω i i)}
          else
            {ω | (3 / 2 : ℝ) < sampleCov (spikedCov m) (spikedNoise m) ω i i} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, ne_eq, Finset.ext_iff, diagThresholdSPCA,
        Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ h_all ↦ ?_⟩
      · obtain ⟨i, hi⟩ := not_forall.mp h
        refine ⟨i, ?_⟩
        by_cases hmem : i ∈ spikedSupport m
        · simp only [hmem, ↓reduceIte, Set.mem_ofPred_eq]
          exact fun hlt ↦ hi (iff_of_true hlt hmem)
        · simp only [hmem, ↓reduceIte, Set.mem_ofPred_eq]
          by_contra hnot
          exact hi (iff_of_false hnot hmem)
      · have hiff := h_all i
        by_cases hmem : i ∈ spikedSupport m
        · simp only [hmem, ↓reduceIte, Set.mem_ofPred_eq] at hi
          exact hi (hiff.mpr hmem)
        · simp only [hmem, ↓reduceIte, Set.mem_ofPred_eq] at hi
          exact hmem (hiff.mp hi)
    rw [heq]
    refine MeasurableSet.iUnion fun i ↦ ?_
    split_ifs
    · exact (measurableSet_lt measurable_const (hm_diag i)).compl
    · exact measurableSet_lt measurable_const (hm_diag i)
  refine ⟨hm_sp, ?_⟩
  have hsub : {ω | diagThresholdSPCA (sampleCov (spikedCov m) (spikedNoise m) ω) ≠
      spikedSupport m} ⊆
      {ω | ∃ i j, bilinConcConst * 2 ^ 2 * Real.sqrt 8 * Real.sqrt 8 *
        Real.sqrt (L / (spikedSampleSize m : ℝ)) <
        |(A * (noiseSampleGram (spikedNoise m) ω - 1) * A) i j|} := fun ω hω ↦ by
    by_contra hnot
    simp only [Set.mem_ofPred_eq, not_exists, not_lt] at hnot
    have heq_J : diagThresholdSPCA (sampleCov (spikedCov m) (spikedNoise m) ω) =
        spikedSupport m := by
      ext i
      simp only [diagThresholdSPCA, Finset.mem_filter, Finset.mem_univ, true_and]
      have hdiff : |(sampleCov (spikedCov m) (spikedNoise m) ω - spikedCov m) i i| < 1 / 2 := by
        rw [sampleCov_sub_eq_sqrt_mul_noiseSampleGram_sub_one hS_psd]
        exact (hnot i i).trans_lt hthr_lt
      have habs := abs_sub_lt_iff.mp hdiff
      obtain ⟨h_in, h_out, _⟩ := spikedCov_diag_bounds m i
      exact ⟨fun hgt ↦ by by_contra hout; have := h_out hout; linarith,
        fun hin ↦ by have := h_in hin; linarith⟩
    exact hω heq_J
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans (hconc.2.trans ?_)
  rw [Fintype.card_fin]
  have hexp : Real.exp (-L) = ((spikedDim m : ℝ) ^ 6)⁻¹ := by
    dsimp only [L]
    rw [Real.exp_neg, show (6 : ℝ) * Real.log (spikedDim m : ℝ) =
      ((6 : ℕ) : ℝ) * Real.log (spikedDim m : ℝ) by norm_num,
      Real.exp_nat_mul, Real.exp_log hp_pos]
  rw [hexp]
  exact le_of_eq (by field_simp [hp_pos.ne'])

/-- **Joint satisfiability of all model assumptions** (`SeqAssumptionDimensions`,
`AssumptionSparsistency`, `AssumptionRandomness`, `AssumptionEigenvalues`, and `AssumptionClarity`)
on the high-dimensional multi-spike Gaussian Sparse PCA family (`spikedSampleSize m < spikedDim m`,
nonzero off-diagonal entries of `spikedCov m`, and `sigmaSubmatrixPerp ≠ 0`). -/
theorem spiked_joint_assumptions :
    (∀ m, spikedSampleSize m < spikedDim m ∧
      (∃ i j : Fin (spikedDim m), i ≠ j ∧ spikedCov m i j ≠ 0) ∧
      sigmaSubmatrixPerp (spikedCov m) (spikedSupport m) 2 (spikedFrame m) ≠ 0) ∧
    SeqAssumptionDimensions spikedSampleSize spikedDim (fun _ ↦ 2)
      (fun m ↦ (spikedSupport m).card) ∧
    (∀ᶠ m in atTop,
      AssumptionSparsistency (spikedProb m) diagThresholdSPCA (spikedCov m) (spikedNoise m)
        (spikedSupport m) (2 * ((spikedDim m : ℝ) ^ 4)⁻¹)) ∧
    (∀ m, AssumptionRandomness (spikedProb m) 2 (spikedCov m) (spikedSupport m) 2
      (spikedFrame m) (spikedNoise m)) ∧
    (∀ᶠ m in atTop,
      AssumptionEigenvalues (spikedCov m) 2
        (spectralConcRadius 2 (spikedCov m) (spikedSupport m) (spikedSampleSize m)) (1 / 4)) ∧
    (∀ m, AssumptionClarity (spikedCov m) (spikedSupport m) 2 (spikedFrame m) 1 6 (4 / 3)) :=
  ⟨fun m ↦ ⟨spikedSampleSize_lt_spikedDim m, spikedCov_exists_offDiag_ne_zero m,
      spikedCov_sigmaSubmatrixPerp_ne_zero m⟩,
    spiked_seqAssumptionDimensions,
    spiked_eventually_assumptionSparsistency,
    spiked_assumptionRandomness,
    spiked_eventually_assumptionEigenvalues,
    spiked_assumptionClarity⟩

end JointAssumptions

/-! ### 4. Instantiation of `thm1`, `cor_bounded_cond`, and $(2 \to \infty)$ Consistency -/

section MainTheoremInstantiations

/-- Concrete instantiation of the five-error-term guarantee `thm1` on the high-dimensional
rank-$2$ Gaussian spiked Sparse PCA model with diagonal thresholding. -/
theorem spiked_thm1 :
    ∀ᶠ m in atTop, ∃ bad : Set (SpikedSampleSpace m), MeasurableSet bad ∧
      (spikedProb m).real bad ≤ 2 * ((spikedDim m : ℝ) ^ 4)⁻¹ + ((spikedDim m : ℝ) ^ 2)⁻¹ ∧
      1 - 2 * ((spikedDim m : ℝ) ^ 4)⁻¹ - ((spikedDim m : ℝ) ^ 2)⁻¹ ≤
        (spikedProb m).real badᶜ ∧
      ∀ ω ∉ bad, ∃ Wstar ∈ Matrix.orthogonalGroup (Fin 2) ℝ,
        (tildeU diagThresholdSPCA (spikedCov m) (spikedNoise m) 2 ω -
            spikedFrame m * Wstar).maxRowEuclideanNorm ≤
          thm1Const 2 * (errTerm1 (spikedCov m) (spikedSupport m) (spikedSampleSize m) 2
              (spikedFrame m) +
            errTerm2 (spikedCov m) (spikedSupport m) (spikedSampleSize m) 2 (spikedFrame m) +
            errTerm3 (spikedCov m) (spikedSupport m) (spikedSampleSize m) 2 (spikedFrame m) +
            errTerm4 (spikedCov m) (spikedSupport m) (spikedSampleSize m) 2 +
            errTerm5 (spikedCov m) (spikedSupport m) (spikedSampleSize m) 2) :=
  thm1 spiked_seqAssumptionDimensions spiked_eventually_assumptionSparsistency
    (Eventually.of_forall spiked_assumptionRandomness) spiked_eventually_assumptionEigenvalues

/-- Concrete instantiation of the bounded-condition-number $(2 \to \infty)$ rate `cor_bounded_cond`
on the high-dimensional rank-$2$ Gaussian spiked Sparse PCA model ($\kappa_m = 4 / 3$). -/
theorem spiked_cor_bounded_cond :
    ∀ᶠ m in atTop, ∃ bad : Set (SpikedSampleSpace m), MeasurableSet bad ∧
      (spikedProb m).real bad ≤ 2 * ((spikedDim m : ℝ) ^ 4)⁻¹ + ((spikedDim m : ℝ) ^ 2)⁻¹ ∧
      1 - 2 * ((spikedDim m : ℝ) ^ 4)⁻¹ - ((spikedDim m : ℝ) ^ 2)⁻¹ ≤
        (spikedProb m).real badᶜ ∧
      ∀ ω ∉ bad, ∃ Wstar ∈ Matrix.orthogonalGroup (Fin 2) ℝ,
        (tildeU diagThresholdSPCA (spikedCov m) (spikedNoise m) 2 ω -
            spikedFrame m * Wstar).maxRowEuclideanNorm ≤
          (corConst 2 1 * (4 / 3 : ℝ) ^ 3) *
            (Real.sqrt (((2 : ℕ) : ℝ) * Real.log (spikedDim m : ℝ) / (spikedSampleSize m : ℝ)) +
              (((spikedSupport m).card : ℝ) * Real.log (spikedDim m : ℝ) /
                (spikedSampleSize m : ℝ))) :=
  cor_bounded_cond spiked_seqAssumptionDimensions spiked_eventually_assumptionSparsistency
    (Eventually.of_forall spiked_assumptionRandomness) spiked_eventually_assumptionEigenvalues
    (Eventually.of_forall spiked_assumptionClarity)
    (Eventually.of_forall fun _ ↦ le_rfl)

/-- **High-dimensional $(2 \to \infty)$ entrywise subspace consistency**: for every tolerance
$\eta > 0$, eventually along the $p_m > n_m$ Gaussian rank-$2$ Sparse PCA sequence, the two-stage
diagonal-thresholding estimator achieves $(2 \to \infty)$ Procrustes error strictly below $\eta$
outside a measurable failure set of probability at most $3 p_m^{-2}$. -/
theorem spiked_entrywise_consistency {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m in atTop, spikedSampleSize m < spikedDim m ∧
      ∃ bad : Set (SpikedSampleSpace m), MeasurableSet bad ∧
        (spikedProb m).real bad ≤ 3 * ((spikedDim m : ℝ) ^ 2)⁻¹ ∧
        ∀ ω ∉ bad, ∃ Wstar ∈ Matrix.orthogonalGroup (Fin 2) ℝ,
          (tildeU diagThresholdSPCA (spikedCov m) (spikedNoise m) 2 ω -
              spikedFrame m * Wstar).maxRowEuclideanNorm < η := by
  obtain ⟨hbasic, hslog, hks⟩ := spiked_seqAssumptionDimensions
  have hklog : Tendsto
      (fun m : ℕ ↦ ((2 : ℕ) : ℝ) * Real.log (spikedDim m : ℝ) / (spikedSampleSize m : ℝ))
      atTop (𝓝 0) := by
    have hprod := hks.mul hslog
    rw [mul_zero] at hprod
    refine hprod.congr fun m ↦ ?_
    dsimp only
    have hs_pos : (0 : ℝ) < (spikedSupport m).card := by rw [card_spikedSupport]; positivity
    field_simp [hs_pos.ne']
  have hrate : Tendsto
      (fun m : ℕ ↦ (corConst 2 1 * (4 / 3 : ℝ) ^ 3) *
        (Real.sqrt (((2 : ℕ) : ℝ) * Real.log (spikedDim m : ℝ) / (spikedSampleSize m : ℝ)) +
          (((spikedSupport m).card : ℝ) * Real.log (spikedDim m : ℝ) /
            (spikedSampleSize m : ℝ)))) atTop (𝓝 0) := by
    have hsum := (tendsto_sqrt_of_tendsto_zero hklog).add hslog
    rw [add_zero] at hsum
    have hmul := hsum.const_mul (corConst 2 1 * (4 / 3 : ℝ) ^ 3)
    rwa [mul_zero] at hmul
  filter_upwards [spiked_cor_bounded_cond, hrate.eventually (gt_mem_nhds hη)]
    with m ⟨bad, hm, hp_bad, _, hbd⟩ hrate_lt
  have hp_ge2 : (2 : ℝ) ≤ spikedDim m := by exact_mod_cast (hbasic m).2.1
  have hp_pos : (0 : ℝ) < spikedDim m := by linarith
  have hp4_le : ((spikedDim m : ℝ) ^ 4)⁻¹ ≤ ((spikedDim m : ℝ) ^ 2)⁻¹ := by
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  refine ⟨spikedSampleSize_lt_spikedDim m, bad, hm, by linarith, fun ω hω ↦ ?_⟩
  obtain ⟨Wstar, hW, hrow⟩ := hbd ω hω
  exact ⟨Wstar, hW, hrow.trans_lt hrate_lt⟩

end MainTheoremInstantiations

end Papers.arxiv_2202_04061

end
