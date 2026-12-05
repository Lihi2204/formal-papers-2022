module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randall Balestriero, Yann LeCun,
   "Contrastive and Non-Contrastive Self-Supervised Learning Recover Global and Local Spectral
   Embedding Methods", arXiv:2205.11508 (v1), https://arxiv.org/abs/2205.11508. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Papers.arxiv_2205_11508.ContrastiveDefs
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Downstream Linear-Probe Normal Equations and Subspace Optimality

This module formalizes the matrix least-squares normal equations, Moore–Penrose / full-SVD
solution family, rank-deficient kernel-family counterexample, left-singular subspace projector,
exact minimum linear-probe loss formula, and zero-error subspace inclusion characterization from
Randall Balestriero and Yann LeCun, *Contrastive and Non-Contrastive Self-Supervised Learning
Recover Global and Local Spectral Embedding Methods* (`arXiv:2205.11508v1`). All declarations in
this module are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2205.11508».frobenius_norm_sq_entries`,
  `Papers.«arxiv-2205.11508».orth_transpose_mul`,
  `Papers.«arxiv-2205.11508».orth_isOrthonormalCols`,
  `Papers.«arxiv-2205.11508».linearProbeLoss_eq_zero_iff_sub`: Frobenius squared-norm entry
  expansion, orthogonal-group column identities, and zero linear-probe loss characterization.
* `Papers.«arxiv-2205.11508».linearProbeLoss_eq_min_add_sq`,
  `Papers.«arxiv-2205.11508».linearProbeLoss_pinv_le`,
  `Papers.«arxiv-2205.11508».linearProbeLoss_isMin_iff_normal_eq`,
  `Papers.«arxiv-2205.11508».normal_eq_iff_exists_ker_add`,
  `Papers.«arxiv-2205.11508».sigmaPinv`,
  `Papers.«arxiv-2205.11508».fullSVD_mul_sigmaPinv_eq_pinv`,
  `Papers.«arxiv-2205.11508».fullSVD_ker_family_isMin`,
  `Papers.«arxiv-2205.11508».downstream_postmultiplied_kernel_family_counterexample`:
  least-squares Pythagorean decomposition, normal equations, SVD Moore–Penrose pseudoinverse,
  kernel solution family, and rank-deficient `Y = 0` counterexample.
* `Papers.«arxiv-2205.11508».projLeftSingular`,
  `Papers.«arxiv-2205.11508».range_projLeftSingular_eq_range`,
  `Papers.«arxiv-2205.11508».projLeftSingular_eq_sum_vecMulVec`,
  `Papers.«arxiv-2205.11508».linearProbeLoss_pinv_eq_sub_proj`,
  `Papers.«arxiv-2205.11508».linearProbeLoss_pinv_eq_sub_sum_dotProduct_sq`,
  `Papers.«arxiv-2205.11508».linearProbeLoss_pinv_eq_zero_iff`,
  `Papers.«arxiv-2205.11508».exists_linearProbeLoss_eq_zero_iff`: left-singular projector, exact
  minimum linear-probe loss, and subspace inclusion zero-loss equivalence.

## Source correspondence

* `content/downstream.tex`: `\label{sec:MSE}`, `\label{eq:solution}`, `\label{sec:conditions}`,
  `\label{thm:optimal}`, `\label{eq:minimal}`.
* `content/proof.tex`: `\label{proof:optimal_matrix}`, `\label{proof:optimal_value}`,
  `\label{proof:loss_value}`.

## Formalization notes

See `Papers/arxiv-2205.11508/README.md` (`## Formalization Notes`) for genuine mathematical
discrepancies verified in this module: in `content/downstream.tex` (`\label{eq:solution}`) and
`content/proof.tex` (`\label{proof:optimal_matrix}`), the post-multiplied kernel family
`(Z.pinv + M) * Y` collapses to `{0}` when `Y = 0` and `Z` is rank-deficient, whereas
`Z.pinv * Y + M` with `Z * M = 0` (`normal_eq_iff_exists_ker_add`) captures all normal-equation
solutions.
-/

public section

namespace Papers.arxiv_2205_11508

open Matrix BigOperators
open scoped Matrix.Norms.Frobenius InnerProductSpace MatrixOrder

/-! ### 1. Matrix Least-Squares Normal Equations & SVD Solution Family -/

/-- Squared Frobenius norm `‖A‖ ^ 2` equals the sum of squared entries `∑ i, ∑ j, A i j ^ 2`. -/
theorem frobenius_norm_sq_entries {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 := by
  have h := Matrix.frobenius_real_inner_eq_sum_mul A A
  rw [real_inner_self_eq_norm_sq] at h
  simpa only [sq] using h

/-- Any orthogonal matrix `Q ∈ orthogonalGroup (Fin m) ℝ` satisfies `Qᵀ * Q = 1`. -/
theorem orth_transpose_mul {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) : Qᵀ * Q = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hQ

/-- Any orthogonal matrix `Q ∈ orthogonalGroup (Fin m) ℝ` has orthonormal columns. -/
theorem orth_isOrthonormalCols {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) : Q.IsOrthonormalCols :=
  Matrix.isOrthonormalCols_iff.mpr (orth_transpose_mul hQ)

/-- `linearProbeLoss Y Z W = 0` holds if and only if `Y = Z * W`. -/
theorem linearProbeLoss_eq_zero_iff_sub {N K C : ℕ} (Y : Matrix (Fin N) (Fin C) ℝ)
    (Z : Matrix (Fin N) (Fin K) ℝ) (W : Matrix (Fin K) (Fin C) ℝ) :
    linearProbeLoss Y Z W = 0 ↔ Y = Z * W := by
  rw [linearProbeLoss_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))

private lemma transpose_mul_pinv_symm {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ) :
    (Z * Z.pinv)ᵀ = Z * Z.pinv := by simpa using (Matrix.isHermitian_mul_pinv Z).eq

private lemma transpose_mul_one_sub_mul_pinv {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ) :
    Zᵀ * (1 - Z * Z.pinv) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← transpose_mul_pinv_symm, ← Matrix.transpose_mul,
    Matrix.mul_pinv_mul_self, sub_self]

/-- **Pythagorean Decomposition of `linearProbeLoss`**: `linearProbeLoss Y Z W` splits into the
minimum loss at `Z.pinv * Y` plus `(1 / 2) ‖Z * (W - Z.pinv * Y)‖ ^ 2`. -/
theorem linearProbeLoss_eq_min_add_sq {N K C : ℕ} (Y : Matrix (Fin N) (Fin C) ℝ)
    (Z : Matrix (Fin N) (Fin K) ℝ) (W : Matrix (Fin K) (Fin C) ℝ) :
    linearProbeLoss Y Z W =
      linearProbeLoss Y Z (Z.pinv * Y) + (2 : ℝ)⁻¹ * ‖Z * (W - Z.pinv * Y)‖ ^ 2 := by
  rw [linearProbeLoss_def, linearProbeLoss_def]
  let R0 : Matrix (Fin N) (Fin C) ℝ := (1 - Z * Z.pinv) * Y
  let D : Matrix (Fin N) (Fin C) ℝ := Z * (W - Z.pinv * Y)
  have hsplit : Y - Z * W = R0 - D := by
    dsimp [R0, D]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  have hR0 : Y - Z * (Z.pinv * Y) = R0 := by
    dsimp [R0]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  have horth : ⟪R0, -D⟫_ℝ = 0 := by
    rw [inner_neg_right, real_inner_comm, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    have hct : Dᴴ = (W - Z.pinv * Y)ᵀ * Zᵀ := by dsimp [D]; simp
    have hzero : Dᴴ * R0 = 0 := by
      dsimp [R0]
      calc Dᴴ * ((1 - Z * Z.pinv) * Y)
          = (W - Z.pinv * Y)ᵀ * (Zᵀ * (1 - Z * Z.pinv)) * Y := by
            rw [hct]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [transpose_mul_one_sub_mul_pinv, Matrix.mul_zero, Matrix.zero_mul]
    rw [hzero, Matrix.trace_zero, neg_zero]
  have hpyth : ‖Y - Z * W‖ ^ 2 = ‖R0‖ ^ 2 + ‖D‖ ^ 2 := by
    rw [hsplit, sub_eq_add_neg, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) R0 (-D) horth,
      norm_neg, ← sq, ← sq]
  rw [hpyth, hR0, mul_add]

/-- `Z.pinv * Y` globally minimizes `linearProbeLoss Y Z`. -/
theorem linearProbeLoss_pinv_le {N K C : ℕ} (Y : Matrix (Fin N) (Fin C) ℝ)
    (Z : Matrix (Fin N) (Fin K) ℝ) (W : Matrix (Fin K) (Fin C) ℝ) :
    linearProbeLoss Y Z (Z.pinv * Y) ≤ linearProbeLoss Y Z W := by
  rw [linearProbeLoss_eq_min_add_sq Y Z W]
  linarith [show 0 ≤ (2 : ℝ)⁻¹ * ‖Z * (W - Z.pinv * Y)‖ ^ 2 by positivity]

private lemma zd_eq_zero_of_normal_diff {N K C : ℕ} {Z : Matrix (Fin N) (Fin K) ℝ}
    {D : Matrix (Fin K) (Fin C) ℝ} (hdiff : Zᵀ * Z * D = 0) : Z * D = 0 := by
  have hsq : ‖Z * D‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    have hct : (Z * D)ᴴ = Dᵀ * Zᵀ := by simp
    have hz : (Z * D)ᴴ * (Z * D) = 0 := by
      calc (Z * D)ᴴ * (Z * D) = Dᵀ * (Zᵀ * Z * D) := by rw [hct]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hdiff, Matrix.mul_zero]
    rw [hz, Matrix.trace_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- **Matrix Normal-Equation Characterization**: `W` globally minimizes `linearProbeLoss Y Z` if
and only if `Zᵀ * Z * W = Zᵀ * Y`. -/
theorem linearProbeLoss_isMin_iff_normal_eq {N K C : ℕ} (Y : Matrix (Fin N) (Fin C) ℝ)
    (Z : Matrix (Fin N) (Fin K) ℝ) (W : Matrix (Fin K) (Fin C) ℝ) :
    (∀ W' : Matrix (Fin K) (Fin C) ℝ, linearProbeLoss Y Z W ≤ linearProbeLoss Y Z W') ↔
      Zᵀ * Z * W = Zᵀ * Y := by
  have hpinv_norm : Zᵀ * Z * (Z.pinv * Y) = Zᵀ * Y := by
    have hct : Zᵀ = Zᴴ := by ext i j; rfl
    rw [← Matrix.mul_assoc, hct, Matrix.conjTranspose_mul_self_mul_pinv]
  constructor
  · intro hmin
    have hle := hmin (Z.pinv * Y)
    rw [linearProbeLoss_eq_min_add_sq Y Z W] at hle
    have heq0 : Z * (W - Z.pinv * Y) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
    have hZW : Z * W = Z * (Z.pinv * Y) := sub_eq_zero.mp (by rwa [← Matrix.mul_sub])
    rw [Matrix.mul_assoc, hZW, ← Matrix.mul_assoc, hpinv_norm]
  · intro hnorm W'
    have hZD : Z * (W - Z.pinv * Y) = 0 :=
      zd_eq_zero_of_normal_diff (by rw [Matrix.mul_sub, hnorm, hpinv_norm, sub_self])
    rw [linearProbeLoss_eq_min_add_sq Y Z W, hZD, norm_zero, sq, mul_zero, mul_zero, add_zero]
    exact linearProbeLoss_pinv_le Y Z W'

/-- **Kernel Solution Family of Normal Equations**: `Zᵀ * Z * W = Zᵀ * Y` holds if and only if
`W = Z.pinv * Y + M` for some matrix `M` in the right kernel `Z * M = 0`. -/
theorem normal_eq_iff_exists_ker_add {N K C : ℕ} (Y : Matrix (Fin N) (Fin C) ℝ)
    (Z : Matrix (Fin N) (Fin K) ℝ) (W : Matrix (Fin K) (Fin C) ℝ) :
    Zᵀ * Z * W = Zᵀ * Y ↔
      ∃ M : Matrix (Fin K) (Fin C) ℝ, Z * M = 0 ∧ W = Z.pinv * Y + M := by
  have hpinv_norm : Zᵀ * Z * (Z.pinv * Y) = Zᵀ * Y := by
    have hct : Zᵀ = Zᴴ := by ext i j; rfl
    rw [← Matrix.mul_assoc, hct, Matrix.conjTranspose_mul_self_mul_pinv]
  refine ⟨fun hnorm ↦ ⟨W - Z.pinv * Y,
    zd_eq_zero_of_normal_diff (by rw [Matrix.mul_sub, hnorm, hpinv_norm, sub_self]),
    (add_sub_cancel _ _).symm⟩, ?_⟩
  rintro ⟨M, hZM, rfl⟩
  rw [Matrix.mul_add, hpinv_norm, Matrix.mul_assoc, hZM, Matrix.mul_zero, add_zero]

/-- Rectangular diagonal pseudoinverse `sigmaPinv D_Z : Matrix (Fin K) (Fin N) ℝ` of a
`FullSVD N K`, inverting strictly positive diagonal singular values and zeroing all other
entries. -/
noncomputable def sigmaPinv {N K : ℕ} (D_Z : Matrix.FullSVD N K) : Matrix (Fin K) (Fin N) ℝ :=
  Matrix.of fun k i ↦
    if hk : k.1 = i.1 then
      let r : Fin (min N K) := ⟨k.1, Nat.lt_min.2 ⟨hk ▸ i.2, k.2⟩⟩
      if 0 < D_Z.s r then (D_Z.s r)⁻¹ else 0
    else 0

theorem sigmaPinv_def {N K : ℕ} (D_Z : Matrix.FullSVD N K) :
    sigmaPinv D_Z = Matrix.of fun k i ↦
      if hk : k.1 = i.1 then
        let r : Fin (min N K) := ⟨k.1, Nat.lt_min.2 ⟨hk ▸ i.2, k.2⟩⟩
        if 0 < D_Z.s r then (D_Z.s r)⁻¹ else 0
      else 0 := by rfl

@[simp]
theorem sigmaPinv_apply {N K : ℕ} (D_Z : Matrix.FullSVD N K) (k : Fin K) (i : Fin N) :
    sigmaPinv D_Z k i =
      if hk : k.1 = i.1 then
        let r : Fin (min N K) := ⟨k.1, Nat.lt_min.2 ⟨hk ▸ i.2, k.2⟩⟩
        if 0 < D_Z.s r then (D_Z.s r)⁻¹ else 0
      else 0 := by rfl

private lemma sigmaMatrix_mul_sigmaPinv_eq_diagonal {N K : ℕ} (D_Z : Matrix.FullSVD N K) :
    D_Z.sigmaMatrix * sigmaPinv D_Z =
      Matrix.diagonal fun i : Fin N ↦
        if hi : i.1 < min N K then (if 0 < D_Z.s ⟨i.1, hi⟩ then 1 else 0) else 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    by_cases hi : i.1 < min N K
    · simp only [hi, ↓reduceDIte]
      let k0 : Fin K := ⟨i.1, (Nat.lt_min.mp hi).2⟩
      rw [Finset.sum_eq_single k0]
      · rw [Matrix.FullSVD.sigmaMatrix_apply, sigmaPinv_apply]
        have hk0 : k0.1 = i.1 := rfl
        simp only [hk0, ↓reduceDIte]
        by_cases hp : 0 < D_Z.s ⟨i.1, hi⟩
        · simp only [hp, ↓reduceIte]; exact mul_inv_cancel₀ hp.ne'
        · simp [hp]
      · intro k _ hk
        have hne : i.1 ≠ k.1 := fun h ↦ hk (Fin.ext h.symm)
        rw [Matrix.FullSVD.sigmaMatrix_apply]; simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [hi, ↓reduceDIte]
      exact Finset.sum_eq_zero fun k _ ↦ by
        have hne : i.1 ≠ k.1 := fun h ↦ hi (Nat.lt_min.mpr ⟨i.2, h ▸ k.2⟩)
        rw [Matrix.FullSVD.sigmaMatrix_apply]; simp [hne]
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i.1 = k.1
    · have hne : k.1 ≠ j.1 := fun h ↦ hij (Fin.ext (hik.trans h))
      rw [sigmaPinv_apply]; simp [hne]
    · rw [Matrix.FullSVD.sigmaMatrix_apply]; simp [hik]

private lemma sigmaPinv_mul_sigmaMatrix_eq_diagonal {N K : ℕ} (D_Z : Matrix.FullSVD N K) :
    sigmaPinv D_Z * D_Z.sigmaMatrix =
      Matrix.diagonal fun k : Fin K ↦
        if hk : k.1 < min N K then (if 0 < D_Z.s ⟨k.1, hk⟩ then 1 else 0) else 0 := by
  ext k1 k2
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hk : k1 = k2
  · subst hk; simp only [↓reduceIte]
    by_cases hlt : k1.1 < min N K
    · simp only [hlt, ↓reduceDIte]
      let i0 : Fin N := ⟨k1.1, (Nat.lt_min.mp hlt).1⟩
      rw [Finset.sum_eq_single i0]
      · rw [sigmaPinv_apply, Matrix.FullSVD.sigmaMatrix_apply]
        have hi0 : i0.1 = k1.1 := rfl
        simp only [hi0, ↓reduceDIte]
        by_cases hp : 0 < D_Z.s ⟨k1.1, hlt⟩
        · simp only [hp, ↓reduceIte]; exact inv_mul_cancel₀ hp.ne'
        · simp [hp]
      · intro i _ hi
        have hne : k1.1 ≠ i.1 := fun h ↦ hi (Fin.ext h.symm)
        rw [sigmaPinv_apply]; simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [hlt, ↓reduceDIte]
      exact Finset.sum_eq_zero fun i _ ↦ by
        have hne : k1.1 ≠ i.1 := fun h ↦ hlt (Nat.lt_min.mpr ⟨h ▸ i.2, k1.2⟩)
        rw [sigmaPinv_apply]; simp [hne]
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hki : k1.1 = i.1
    · have hne : i.1 ≠ k2.1 := fun h ↦ hk (Fin.ext (hki.trans h))
      rw [Matrix.FullSVD.sigmaMatrix_apply]; simp [hne]
    · rw [sigmaPinv_apply]; simp [hki]

/-- **SVD Formula for the Moore–Penrose Pseudoinverse**: for any full SVD `D_Z.IsFullSVD Z`,
`D_Z.V * sigmaPinv D_Z * D_Z.Uᵀ = Z.pinv`. -/
theorem fullSVD_mul_sigmaPinv_eq_pinv {N K : ℕ}
    {Z : Matrix (Fin N) (Fin K) ℝ} {D_Z : Matrix.FullSVD N K} (hDZ : D_Z.IsFullSVD Z) :
    D_Z.V * sigmaPinv D_Z * D_Z.Uᵀ = Z.pinv := by
  rcases (Matrix.FullSVD.isFullSVD_iff D_Z Z).mp hDZ with ⟨hU, hV, hs_nn, _, hZeq⟩
  have hUTU : D_Z.Uᵀ * D_Z.U = 1 := orth_transpose_mul hU
  have hVTV : D_Z.Vᵀ * D_Z.V = 1 := orth_transpose_mul hV
  let dL : Fin N → ℝ := fun i ↦
    if hi : i.1 < min N K then (if 0 < D_Z.s ⟨i.1, hi⟩ then 1 else 0) else 0
  let dR : Fin K → ℝ := fun k ↦
    if hk : k.1 < min N K then (if 0 < D_Z.s ⟨k.1, hk⟩ then 1 else 0) else 0
  have hPL : D_Z.sigmaMatrix * sigmaPinv D_Z = Matrix.diagonal dL :=
    sigmaMatrix_mul_sigmaPinv_eq_diagonal D_Z
  have hPR : sigmaPinv D_Z * D_Z.sigmaMatrix = Matrix.diagonal dR :=
    sigmaPinv_mul_sigmaMatrix_eq_diagonal D_Z
  have hPL_sig : Matrix.diagonal dL * D_Z.sigmaMatrix = D_Z.sigmaMatrix := by
    ext i k
    rw [Matrix.diagonal_mul, Matrix.FullSVD.sigmaMatrix_apply]
    by_cases hik : i.1 = k.1
    · have hi : i.1 < min N K := Nat.lt_min.2 ⟨i.2, hik ▸ k.2⟩
      have hdL_val : dL i = if 0 < D_Z.s ⟨i.1, hi⟩ then 1 else 0 := by
        simp only [dL, hi, ↓reduceDIte]
      have hsig_val :
          (if h : i.1 = k.1 then D_Z.s ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ k.2⟩⟩ else 0) =
            D_Z.s ⟨i.1, hi⟩ := by simp only [hik, ↓reduceDIte]
      rw [hdL_val, hsig_val]
      rcases eq_or_lt_of_le (hs_nn ⟨i.1, hi⟩) with hz | hp
      · rw [← hz]; simp
      · simp [hp]
    · simp [hik]
  have hPR_pinv : Matrix.diagonal dR * sigmaPinv D_Z = sigmaPinv D_Z := by
    ext k i
    rw [Matrix.diagonal_mul, sigmaPinv_apply]
    by_cases hki : k.1 = i.1
    · have hk : k.1 < min N K := Nat.lt_min.2 ⟨hki ▸ i.2, k.2⟩
      have hdR_val : dR k = if 0 < D_Z.s ⟨k.1, hk⟩ then 1 else 0 := by
        simp only [dR, hk, ↓reduceDIte]
      have hpinv_val :
          (if hk' : k.1 = i.1 then
            let r : Fin (min N K) := ⟨k.1, Nat.lt_min.2 ⟨hk' ▸ i.2, k.2⟩⟩
            if 0 < D_Z.s r then (D_Z.s r)⁻¹ else 0
          else 0) = if 0 < D_Z.s ⟨k.1, hk⟩ then (D_Z.s ⟨k.1, hk⟩)⁻¹ else 0 := by
        simp only [hki, ↓reduceDIte]
      rw [hdR_val, hpinv_val]
      by_cases hp : 0 < D_Z.s ⟨k.1, hk⟩ <;> simp [hp]
    · simp [hki]
  rw [Matrix.eq_pinv_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  let G := D_Z.V * sigmaPinv D_Z * D_Z.Uᵀ
  have hZG : Z * G = D_Z.U * Matrix.diagonal dL * D_Z.Uᵀ := by
    dsimp [G]; rw [hZeq, Matrix.FullSVD.eval_def]
    calc D_Z.U * D_Z.sigmaMatrix * D_Z.Vᵀ * (D_Z.V * sigmaPinv D_Z * D_Z.Uᵀ)
        = D_Z.U * (D_Z.sigmaMatrix * (D_Z.Vᵀ * D_Z.V) * sigmaPinv D_Z) * D_Z.Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = D_Z.U * Matrix.diagonal dL * D_Z.Uᵀ := by rw [hVTV, Matrix.mul_one, hPL]
  have hGZ : G * Z = D_Z.V * Matrix.diagonal dR * D_Z.Vᵀ := by
    dsimp [G]; rw [hZeq, Matrix.FullSVD.eval_def]
    calc D_Z.V * sigmaPinv D_Z * D_Z.Uᵀ * (D_Z.U * D_Z.sigmaMatrix * D_Z.Vᵀ)
        = D_Z.V * (sigmaPinv D_Z * (D_Z.Uᵀ * D_Z.U) * D_Z.sigmaMatrix) * D_Z.Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = D_Z.V * Matrix.diagonal dR * D_Z.Vᵀ := by rw [hUTU, Matrix.mul_one, hPR]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hZG, hZeq, Matrix.FullSVD.eval_def]
    calc D_Z.U * Matrix.diagonal dL * D_Z.Uᵀ * (D_Z.U * D_Z.sigmaMatrix * D_Z.Vᵀ)
        = D_Z.U * (Matrix.diagonal dL * (D_Z.Uᵀ * D_Z.U) * D_Z.sigmaMatrix) * D_Z.Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = D_Z.U * D_Z.sigmaMatrix * D_Z.Vᵀ := by rw [hUTU, Matrix.mul_one, hPL_sig]
  · rw [hGZ]
    calc D_Z.V * Matrix.diagonal dR * D_Z.Vᵀ * (D_Z.V * sigmaPinv D_Z * D_Z.Uᵀ)
        = D_Z.V * (Matrix.diagonal dR * (D_Z.Vᵀ * D_Z.V) * sigmaPinv D_Z) * D_Z.Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = D_Z.V * sigmaPinv D_Z * D_Z.Uᵀ := by rw [hVTV, Matrix.mul_one, hPR_pinv]
  · rw [hZG, Matrix.IsHermitian]; simp [Matrix.transpose_mul, Matrix.mul_assoc]
  · rw [hGZ, Matrix.IsHermitian]; simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Every weight matrix of the SVD form `W = (D_Z.V * sigmaPinv D_Z * D_Z.Uᵀ + M) * Y` with
`Z * M = 0` satisfies the normal equations `Zᵀ * Z * W = Zᵀ * Y` and achieves the global minimum
of `linearProbeLoss Y Z`. -/
theorem fullSVD_ker_family_isMin {N K C : ℕ}
    (Y : Matrix (Fin N) (Fin C) ℝ) {Z : Matrix (Fin N) (Fin K) ℝ}
    {D_Z : Matrix.FullSVD N K} (hDZ : D_Z.IsFullSVD Z)
    {M : Matrix (Fin K) (Fin N) ℝ} (hZM : Z * M = 0) :
    let W := (D_Z.V * sigmaPinv D_Z * D_Z.Uᵀ + M) * Y
    Zᵀ * Z * W = Zᵀ * Y ∧
      ∀ W' : Matrix (Fin K) (Fin C) ℝ, linearProbeLoss Y Z W ≤ linearProbeLoss Y Z W' := by
  intro W
  have hW : W = Z.pinv * Y + M * Y := by
    dsimp [W]; rw [Matrix.add_mul, fullSVD_mul_sigmaPinv_eq_pinv hDZ]
  have hZMY : Z * (M * Y) = 0 := by rw [← Matrix.mul_assoc, hZM, Matrix.zero_mul]
  have hnorm : Zᵀ * Z * W = Zᵀ * Y := (normal_eq_iff_exists_ker_add Y Z W).mpr ⟨M * Y, hZMY, hW⟩
  exact ⟨hnorm, (linearProbeLoss_isMin_iff_normal_eq Y Z W).mpr hnorm⟩

/-- **Post-Multiplied Kernel Family Counterexample (`N = 1, K = 1, C = 1`)**: when `Y = 0` and
`Z = 0` is rank-deficient, the post-multiplied set `{(Z.pinv + M) * Y | Z * M = 0}` collapses to
`{0}`, strictly smaller than the normal-equation solution set `{W | Zᵀ * Z * W = Zᵀ * Y}`
containing `W = 1 ≠ 0`. -/
theorem downstream_postmultiplied_kernel_family_counterexample :
    let Y : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Z : Matrix (Fin 1) (Fin 1) ℝ := 0
    let W : Matrix (Fin 1) (Fin 1) ℝ := 1
    Zᵀ * Z * W = Zᵀ * Y ∧ W ≠ 0 ∧ ∀ M : Matrix (Fin 1) (Fin 1) ℝ, (Z.pinv + M) * Y = 0 := by
  intro Y Z W
  refine ⟨by simp [Y, Z], fun hW ↦ ?_, fun M ↦ by simp [Y]⟩
  have h00 := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℝ ↦ A 0 0) hW
  simp [W] at h00

/-! ### 2. Left-Singular Projector, Exact Minimal Loss, and Zero-Loss Characterization -/

/-- Orthogonal projector `projLeftSingular Z = Z * Z.pinv` onto the column space (nonzero left
singular vectors) of `Z`. -/
noncomputable def projLeftSingular {N K : ℕ} (Z : Matrix (Fin N) (Fin K) ℝ) :
    Matrix (Fin N) (Fin N) ℝ := Z * Z.pinv

theorem projLeftSingular_def {N K : ℕ} (Z : Matrix (Fin N) (Fin K) ℝ) :
    projLeftSingular Z = Z * Z.pinv := by rfl

@[simp]
theorem projLeftSingular_transpose {N K : ℕ} (Z : Matrix (Fin N) (Fin K) ℝ) :
    (projLeftSingular Z)ᵀ = projLeftSingular Z := by
  rw [projLeftSingular_def, transpose_mul_pinv_symm]

@[simp]
theorem projLeftSingular_mul_self {N K : ℕ} (Z : Matrix (Fin N) (Fin K) ℝ) :
    projLeftSingular Z * projLeftSingular Z = projLeftSingular Z := by
  rw [projLeftSingular_def, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]

theorem range_projLeftSingular_eq_range {N K : ℕ} (Z : Matrix (Fin N) (Fin K) ℝ) :
    LinearMap.range (projLeftSingular Z).toEuclideanLin = LinearMap.range Z.toEuclideanLin := by
  rw [projLeftSingular_def]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨Z.pinv.toEuclideanLin x, by simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]⟩
  · rintro _ ⟨u, rfl⟩
    refine ⟨Z.toEuclideanLin u, ?_⟩
    calc (Z * Z.pinv).toEuclideanLin (Z.toEuclideanLin u)
        = (Z * Z.pinv * Z).toEuclideanLin u := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.mul_assoc]
      _ = Z.toEuclideanLin u := by rw [Matrix.mul_pinv_mul_self]

private lemma projLeftSingular_eq_fullSVD_sandwich {N K : ℕ}
    {Z : Matrix (Fin N) (Fin K) ℝ} {D_Z : Matrix.FullSVD N K} (hDZ : D_Z.IsFullSVD Z) :
    projLeftSingular Z =
      D_Z.U *
        Matrix.diagonal (fun i : Fin N ↦
          if hi : i.1 < min N K then (if 0 < D_Z.s ⟨i.1, hi⟩ then (1 : ℝ) else 0) else 0) *
        D_Z.Uᵀ := by
  rcases (Matrix.FullSVD.isFullSVD_iff D_Z Z).mp hDZ with ⟨_, hV, _, _, hZeq⟩
  rw [projLeftSingular_def, ← fullSVD_mul_sigmaPinv_eq_pinv hDZ, hZeq, Matrix.FullSVD.eval_def]
  calc D_Z.U * D_Z.sigmaMatrix * D_Z.Vᵀ * (D_Z.V * sigmaPinv D_Z * D_Z.Uᵀ)
      = D_Z.U * (D_Z.sigmaMatrix * (D_Z.Vᵀ * D_Z.V) * sigmaPinv D_Z) * D_Z.Uᵀ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [orth_transpose_mul hV, Matrix.mul_one, sigmaMatrix_mul_sigmaPinv_eq_diagonal]

/-- Explicit outer-product expansion of `projLeftSingular Z` over the left singular vectors of any
`FullSVD` associated to strictly positive singular values. -/
theorem projLeftSingular_eq_sum_vecMulVec {N K : ℕ}
    {Z : Matrix (Fin N) (Fin K) ℝ} {D_Z : Matrix.FullSVD N K} (hDZ : D_Z.IsFullSVD Z) :
    projLeftSingular Z =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (min N K) ↦ 0 < D_Z.s i),
        Matrix.vecMulVec (fun r ↦ D_Z.U r (Fin.castLE (min_le_left N K) i))
          (fun r ↦ D_Z.U r (Fin.castLE (min_le_left N K) i)) := by
  rw [projLeftSingular_eq_fullSVD_sandwich hDZ]
  ext r1 r2; rw [Matrix.mul_apply, Matrix.sum_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.vecMulVec_apply]
  let embI : Fin (min N K) ↪ Fin N := ⟨Fin.castLE (min_le_left N K), Fin.castLE_injective _⟩
  let S := (Finset.univ.filter (fun i : Fin (min N K) ↦ 0 < D_Z.s i)).map embI
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : (embI i).1 < min N K := i.2
    have hi_pos : 0 < D_Z.s ⟨(embI i).1, hi_lt⟩ := (Finset.mem_filter.mp hi).2
    simp only [hi_lt, hi_pos, ↓reduceDIte, ↓reduceIte, mul_one]; rfl
  · intro j _ hj_not
    by_cases hj : j.1 < min N K
    · have hnp : ¬(0 < D_Z.s ⟨j.1, hj⟩) := fun hp ↦ hj_not
        (Finset.mem_map.mpr ⟨⟨j.1, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩)
      simp only [hj, hnp, ↓reduceDIte, ↓reduceIte, mul_zero, zero_mul]
    · simp only [hj, ↓reduceDIte, mul_zero, zero_mul]

private lemma frobenius_pythagorean_projLeftSingular {N K C : ℕ}
    (Y : Matrix (Fin N) (Fin C) ℝ) (Z : Matrix (Fin N) (Fin K) ℝ) :
    ‖Y‖ ^ 2 = ‖projLeftSingular Z * Y‖ ^ 2 + ‖(1 - projLeftSingular Z) * Y‖ ^ 2 := by
  let P := projLeftSingular Z
  have hsum : Y = P * Y + (1 - P) * Y := by rw [Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
  have horth : ⟪P * Y, (1 - P) * Y⟫_ℝ = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    have hct : (P * Y)ᴴ = Yᵀ * P := by
      have h := Matrix.transpose_mul P Y; rw [projLeftSingular_transpose] at h; simpa using h
    have hPP : P * (1 - P) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, projLeftSingular_mul_self, sub_self]
    have hz : (P * Y)ᴴ * ((1 - P) * Y) = 0 := by
      calc (P * Y)ᴴ * ((1 - P) * Y) = Yᵀ * (P * (1 - P)) * Y := by
            rw [hct]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hPP, Matrix.mul_zero, Matrix.zero_mul]
    rw [hz, Matrix.trace_zero]
  conv_lhs => rw [hsum]
  rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) _ _ horth, ← sq, ← sq]

/-- **Exact Minimum Linear-Probe Loss**: for any full SVD `D_Y.IsFullSVD Y`,
`linearProbeLoss Y Z (Z.pinv * Y) = (1 / 2) ‖Y‖ ^ 2 - (1 / 2) ‖projLeftSingular Z * D_Y.U *
D_Y.sigmaMatrix‖ ^ 2`. -/
theorem linearProbeLoss_pinv_eq_sub_proj {N K C : ℕ}
    {Y : Matrix (Fin N) (Fin C) ℝ} (Z : Matrix (Fin N) (Fin K) ℝ)
    {D_Y : Matrix.FullSVD N C} (hDY : D_Y.IsFullSVD Y) :
    linearProbeLoss Y Z (Z.pinv * Y) =
      (2 : ℝ)⁻¹ * ‖Y‖ ^ 2 - (2 : ℝ)⁻¹ * ‖projLeftSingular Z * D_Y.U * D_Y.sigmaMatrix‖ ^ 2 := by
  rcases (Matrix.FullSVD.isFullSVD_iff D_Y Y).mp hDY with ⟨_, hV, _, _, hYeq⟩
  have hres : Y - Z * (Z.pinv * Y) = (1 - projLeftSingular Z) * Y := by
    rw [projLeftSingular_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  have hproj_norm : ‖projLeftSingular Z * Y‖ =
      ‖projLeftSingular Z * D_Y.U * D_Y.sigmaMatrix‖ := by
    conv_lhs => rw [hYeq, Matrix.FullSVD.eval_def]
    have hassoc : projLeftSingular Z * (D_Y.U * D_Y.sigmaMatrix * D_Y.Vᵀ) =
        (projLeftSingular Z * D_Y.U * D_Y.sigmaMatrix) * D_Y.Vᵀ := by simp only [Matrix.mul_assoc]
    rw [hassoc, (orth_isOrthonormalCols hV).frobenius_norm_mul_transpose_right]
  rw [linearProbeLoss_def, hres]
  have hpyth := frobenius_pythagorean_projLeftSingular Y Z
  rw [hproj_norm] at hpyth; linarith

/-- **Index-Sum Form of Minimum Linear-Probe Loss**: expands the projected singular energy into
squared inner products between left singular vectors of `Z` and `Y`. -/
theorem linearProbeLoss_pinv_eq_sub_sum_dotProduct_sq {N K C : ℕ}
    {Y : Matrix (Fin N) (Fin C) ℝ} {Z : Matrix (Fin N) (Fin K) ℝ}
    {D_Z : Matrix.FullSVD N K} (hDZ : D_Z.IsFullSVD Z)
    {D_Y : Matrix.FullSVD N C} (hDY : D_Y.IsFullSVD Y) :
    linearProbeLoss Y Z (Z.pinv * Y) =
      (2 : ℝ)⁻¹ * ‖Y‖ ^ 2 - (2 : ℝ)⁻¹ *
        ∑ i ∈ Finset.univ.filter (fun i : Fin (min N K) ↦ 0 < D_Z.s i),
          ∑ j : Fin (min N C),
            (dotProduct (fun r ↦ D_Z.U r (Fin.castLE (min_le_left N K) i))
              (fun r ↦ D_Y.U r (Fin.castLE (min_le_left N C) j))) ^ 2 * (D_Y.s j) ^ 2 := by
  rw [linearProbeLoss_pinv_eq_sub_proj Z hDY]; congr 2
  rcases (Matrix.FullSVD.isFullSVD_iff D_Z Z).mp hDZ with ⟨hUZ, _, _, _, _⟩
  let dL : Fin N → ℝ := fun r ↦
    if hr : r.1 < min N K then (if 0 < D_Z.s ⟨r.1, hr⟩ then 1 else 0) else 0
  let B : Matrix (Fin N) (Fin C) ℝ := Matrix.diagonal dL * (D_Z.Uᵀ * D_Y.U) * D_Y.sigmaMatrix
  have hnorm_U : ‖projLeftSingular Z * D_Y.U * D_Y.sigmaMatrix‖ = ‖B‖ := by
    rw [projLeftSingular_eq_fullSVD_sandwich hDZ]
    have hassoc : D_Z.U * Matrix.diagonal dL * D_Z.Uᵀ * D_Y.U * D_Y.sigmaMatrix = D_Z.U * B := by
      dsimp [B]; simp only [Matrix.mul_assoc]
    rw [hassoc, (orth_isOrthonormalCols hUZ).frobenius_norm_mul_left_eq]
  rw [hnorm_U, frobenius_norm_sq_entries]
  have hentry : ∀ (r : Fin N) (c : Fin C), B r c ^ 2 = dL r ^ 2 *
      if hc : c.1 < min N C then
        ((D_Z.Uᵀ * D_Y.U) r ⟨c.1, (Nat.lt_min.mp hc).1⟩) ^ 2 * (D_Y.s ⟨c.1, hc⟩) ^ 2 else 0 := by
    intro r c; dsimp only [B]; rw [Matrix.mul_apply]
    by_cases hc : c.1 < min N C
    · simp only [hc, ↓reduceDIte]
      let q0 : Fin N := ⟨c.1, (Nat.lt_min.mp hc).1⟩
      rw [Finset.sum_eq_single q0]
      · rw [Matrix.diagonal_mul, Matrix.FullSVD.sigmaMatrix_apply]
        have hq0 : q0.1 = c.1 := rfl
        simp only [hq0, ↓reduceDIte]; ring
      · intro q _ hq; have hval : q.1 ≠ c.1 := fun h ↦ hq (Fin.ext h)
        simp [Matrix.FullSVD.sigmaMatrix_apply, hval]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [hc, ↓reduceDIte, mul_zero]
      have hz : ∑ q : Fin N, (Matrix.diagonal dL * (D_Z.Uᵀ * D_Y.U)) r q *
          D_Y.sigmaMatrix q c = 0 := Finset.sum_eq_zero fun q _ ↦ by
        have hval : q.1 ≠ c.1 := fun h ↦ hc (Nat.lt_min.mpr ⟨h ▸ q.2, c.2⟩)
        simp [Matrix.FullSVD.sigmaMatrix_apply, hval]
      rw [hz, zero_pow (by decide : 2 ≠ 0)]
  have hcol_sum : ∀ r : Fin N, (∑ c : Fin C, if hc : c.1 < min N C then
        ((D_Z.Uᵀ * D_Y.U) r ⟨c.1, (Nat.lt_min.mp hc).1⟩) ^ 2 * (D_Y.s ⟨c.1, hc⟩) ^ 2 else 0) =
      ∑ j : Fin (min N C),
        (dotProduct (fun m ↦ D_Z.U m r) (fun m ↦ D_Y.U m (Fin.castLE (min_le_left N C) j))) ^ 2 *
          (D_Y.s j) ^ 2 := fun r ↦ by
    let embC : Fin (min N C) ↪ Fin C := ⟨Fin.castLE (min_le_right N C), Fin.castLE_injective _⟩
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map embC))]
    · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · simp only [embC, Function.Embedding.coeFn_mk, Matrix.mul_apply, Matrix.transpose_apply,
          dotProduct, Fin.castLE]
      · exact False.elim (hj j.2)
    · intro c _ hc_not
      have hnot : ¬(c.1 < min N C) := fun hc ↦
        hc_not (Finset.mem_map.mpr ⟨⟨c.1, hc⟩, Finset.mem_univ _, rfl⟩)
      simp only [hnot, ↓reduceDIte]
  have hrow_eq : ∀ r : Fin N, (∑ c : Fin C, B r c ^ 2) = dL r ^ 2 * ∑ j : Fin (min N C),
      (dotProduct (fun m ↦ D_Z.U m r) (fun m ↦ D_Y.U m (Fin.castLE (min_le_left N C) j))) ^ 2 *
        (D_Y.s j) ^ 2 := fun r ↦ by simp_rw [hentry r, ← Finset.mul_sum, hcol_sum r]
  simp_rw [hrow_eq]
  let embI : Fin (min N K) ↪ Fin N := ⟨Fin.castLE (min_le_left N K), Fin.castLE_injective _⟩
  let S := (Finset.univ.filter (fun i : Fin (min N K) ↦ 0 < D_Z.s i)).map embI
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : (embI i).1 < min N K := i.2
    have hi_pos : 0 < D_Z.s ⟨(embI i).1, hi_lt⟩ := (Finset.mem_filter.mp hi).2
    have hd1 : dL (embI i) = 1 := by simp only [dL, hi_lt, hi_pos, ↓reduceDIte, ↓reduceIte]
    rw [hd1, one_pow, one_mul]; rfl
  · intro r _ hr_not
    have hd0 : dL r = 0 := by
      by_cases hr : r.1 < min N K
      · have hnp : ¬(0 < D_Z.s ⟨r.1, hr⟩) := fun hp ↦ hr_not
          (Finset.mem_map.mpr ⟨⟨r.1, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩)
        simp only [dL, hr, hnp, ↓reduceDIte, ↓reduceIte]
      · simp only [dL, hr, ↓reduceDIte]
    rw [hd0, zero_pow (by decide : 2 ≠ 0), zero_mul]

/-- **Necessary and Sufficient Zero-Error Condition at `Z.pinv * Y`**: the minimum linear-probe
loss vanishes if and only if the column space of `Y` is contained in the column space of `Z`. -/
theorem linearProbeLoss_pinv_eq_zero_iff {N K C : ℕ}
    (Y : Matrix (Fin N) (Fin C) ℝ) (Z : Matrix (Fin N) (Fin K) ℝ) :
    linearProbeLoss Y Z (Z.pinv * Y) = 0 ↔
      LinearMap.range Y.toEuclideanLin ≤ LinearMap.range Z.toEuclideanLin := by
  rw [linearProbeLoss_eq_zero_iff_sub]
  constructor
  · intro hY; rintro _ ⟨v, rfl⟩; rw [hY]
    exact ⟨(Z.pinv * Y).toEuclideanLin v,
      by simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]⟩
  · intro hsub
    ext i c
    let ec : EuclideanSpace ℝ (Fin C) := WithLp.toLp 2 (Pi.single c 1)
    obtain ⟨u, hu⟩ := hsub ⟨ec, rfl⟩
    have hproj : (Z * (Z.pinv * Y)).toEuclideanLin ec = Y.toEuclideanLin ec := by
      calc (Z * (Z.pinv * Y)).toEuclideanLin ec
          = (Z * Z.pinv).toEuclideanLin (Y.toEuclideanLin ec) := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
        _ = (Z * Z.pinv * Z).toEuclideanLin u := by
            rw [← hu]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.mul_assoc]
        _ = Y.toEuclideanLin ec := by rw [Matrix.mul_pinv_mul_self, hu]
    have happly : ∀ M : Matrix (Fin N) (Fin C) ℝ, (M.toEuclideanLin ec).ofLp i = M i c :=
      fun M ↦ by simp [ec, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hi := congrArg (fun w : EuclideanSpace ℝ (Fin N) ↦ w.ofLp i) hproj.symm
    rwa [happly, happly] at hi

/-- Zero linear-probe error `(∃ W, linearProbeLoss Y Z W = 0)` is equivalent to
`LinearMap.range Y.toEuclideanLin ≤ LinearMap.range Z.toEuclideanLin`. -/
theorem exists_linearProbeLoss_eq_zero_iff {N K C : ℕ}
    (Y : Matrix (Fin N) (Fin C) ℝ) (Z : Matrix (Fin N) (Fin K) ℝ) :
    (∃ W : Matrix (Fin K) (Fin C) ℝ, linearProbeLoss Y Z W = 0) ↔
      LinearMap.range Y.toEuclideanLin ≤ LinearMap.range Z.toEuclideanLin := by
  rw [← linearProbeLoss_pinv_eq_zero_iff]
  refine ⟨fun ⟨W, hW⟩ ↦ ?_, fun h0 ↦ ⟨Z.pinv * Y, h0⟩⟩
  linarith [linearProbeLoss_pinv_le Y Z W,
    show 0 ≤ linearProbeLoss Y Z (Z.pinv * Y) by rw [linearProbeLoss_def]; positivity]

end Papers.arxiv_2205_11508
