module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaohan Wu, "Impedance Variation Detection
   at MISO Receivers", arXiv:2211.03677 (v1), https://arxiv.org/abs/2211.03677v1, DOI:
   https://doi.org/10.1109/LCOMM.2022.3208875. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03677.Defs
public import PaperLib.LinearAlgebra.Matrix.KroneckerTrace
public import PaperLib.Probability.Distributions.ComplexGaussianSum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# MISO Impedance Variation Detection: System Model and Probability Distributions

This module formalizes Section II and the vectorized
covariance and sufficient-statistic foundations of Section III (`\label{eq_Yi_dist}` to
`\label{eq_Sigma_def}`) of Shaohan Wu, *"Impedance Variation Detection at MISO Receivers"*
(`arXiv:2211.03677v1`).

## Main declarations

- `Papers.arxiv_2211_03677.isOrthogonalEqualEnergy_dftTrainingMatrix`,
  `Papers.arxiv_2211_03677.dftTrainingMatrix_diag_entry`: orthogonal equal-energy property
  $\mathbf{X} \mathbf{X}^H = \frac{P T}{N} \mathbf{I}_N$ for the normalized DFT submatrix
  `dftTrainingMatrix N T P` ($N \le T$).
- `Papers.arxiv_2211_03677.matchedFilterStatistic_eq_add`,
  `Papers.arxiv_2211_03677.sum_normSq_sub_receivedTrainingSignal_eq`,
  `Papers.arxiv_2211_03677.gaussianLikelihood_receivedTrainingSignal_factorization`:
  decomposition $\mathbf{y} = \mathbf{h} + \mathbf{n}$ and Fisher–Neyman sufficiency factorization
  showing $\mathbf{y}$ summarizes all information about $\mathbf{h}$ in $\mathbf{u}$.
- `Papers.arxiv_2211_03677.effectiveNoiseVar_pos`,
  `Papers.arxiv_2211_03677.matchedFilterNoise_covariance_eq`,
  `Papers.arxiv_2211_03677.hasLaw_matchedFilterNoise`,
  `Papers.arxiv_2211_03677.hasLaw_receivedTrainingSignal`,
  `Papers.arxiv_2211_03677.hasLaw_matchedFilterStatistic`: proper complex Gaussian laws for
  the training signal, matched-filter noise, and matched-filter sufficient statistic.
- `Papers.arxiv_2211_03677.normSq_channelFromPathGain`,
  `Papers.arxiv_2211_03677.hasLaw_channelFromPathGain`,
  `Papers.arxiv_2211_03677.hasLaw_packetObsMatrix_col`,
  `Papers.arxiv_2211_03677.nullHypothesis_iff_norm_add_eq`: voltage-divider channel scaling,
  per-packet complex Gaussian observation law, and impedance characterization of $H_0$.
- `Papers.arxiv_2211_03677.vecObsCovMatrix_eq_kronecker`,
  `Papers.arxiv_2211_03677.vecObsCovMatrix_posSemidef`,
  `Papers.arxiv_2211_03677.vecObsCovMatrix_posDef`,
  `Papers.arxiv_2211_03677.exists_isUnitaryEigenDecomp_of_isHermitian`,
  `Papers.arxiv_2211_03677.exists_isUnitaryEigenDecomp_of_posSemidef`,
  `Papers.arxiv_2211_03677.shiftedCov_eq_mul_diagonal`,
  `Papers.arxiv_2211_03677.decorrelatedSampleCov_nonneg`: Kronecker factorization and positive
  definiteness of $\mathbf{\Sigma}_{\mathbf{y}}$, existence of unitary eigendecompositions via the
  spectral theorem, and real non-negativity of $\mathbf{s}_i$.

## Source correspondence

- `\label{eq_u_vec}` (`MISOdet_v10_11_7_2022.tex:259-261`): `hasLaw_receivedTrainingSignal`
- `\label{eq_X}` (`MISOdet_v10_11_7_2022.tex:267-269`):
  `isOrthogonalEqualEnergy_dftTrainingMatrix`, `dftTrainingMatrix_diag_entry`
- `\label{eq_y}` (`MISOdet_v10_11_7_2022.tex:271-273`): `matchedFilterStatistic_eq_add`,
  `sum_normSq_sub_receivedTrainingSignal_eq`,
  `gaussianLikelihood_receivedTrainingSignal_factorization`, `hasLaw_matchedFilterStatistic`
- `\label{eq_sigma_n}` (`MISOdet_v10_11_7_2022.tex:275-277`): `effectiveNoiseVar_pos`,
  `matchedFilterNoise_covariance_eq`, `hasLaw_matchedFilterNoise`
- `\label{eq_Ys}`–`\label{eq_hyp_test}` (`MISOdet_v10_11_7_2022.tex:288-316`):
  `normSq_channelFromPathGain`, `hasLaw_channelFromPathGain`, `hasLaw_packetObsMatrix_col`,
  `nullHypothesis_iff_norm_add_eq`
- `\label{eq_Yi_dist}`–`\label{eq_Sigma_def}` (`MISOdet_v10_11_7_2022.tex:326-352`):
  `vecObsCovMatrix_eq_kronecker`, `vecObsCovMatrix_posSemidef`, `vecObsCovMatrix_posDef`,
  `exists_isUnitaryEigenDecomp_of_isHermitian`, `exists_isUnitaryEigenDecomp_of_posSemidef`,
  `shiftedCov_eq_mul_diagonal`, `quadForm_diag_eq_sum_normSq`,
  `decorrelatedSampleCovComplex_eq_ofReal`, `decorrelatedSampleCov_nonneg`

## Formalization Notes

None in Section II or the Section III preamble.
-/

public section

namespace Papers.arxiv_2211_03677

open Matrix Complex MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Kronecker Matrix ComplexConjugate ComplexOrder

private lemma posSemidef_ofReal_smul_one {n : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    (((a : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
  have h : a • (1 : Matrix (Fin n) (Fin n) ℂ) = ((a : ℂ) • 1) := by
    ext i j
    simp [Complex.real_smul]
  rw [← h]
  exact (Matrix.PosSemidef.one (n := Fin n) (R := ℂ)).smul ha

private lemma posDef_ofReal_smul_one {n : ℕ} {a : ℝ} (ha : 0 < a) :
    (((a : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosDef := by
  have h : a • (1 : Matrix (Fin n) (Fin n) ℂ) = ((a : ℂ) • 1) := by
    ext i j
    simp [Complex.real_smul]
  rw [← h]
  exact (Matrix.PosDef.one (n := Fin n) (R := ℂ)).smul ha

private lemma pos_of_isOrthogonalEqualEnergy {N T : ℕ} {X : Matrix (Fin N) (Fin T) ℂ}
    {P : ℝ} (hX : IsOrthogonalEqualEnergy X P) (hN : N ≠ 0) (hT : T ≠ 0) (hP : P ≠ 0) :
    0 < P := by
  let i₀ : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
  have hdiag := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ (M i₀ i₀).re)
    ((isOrthogonalEqualEnergy_iff X P).mp hX)
  have h_sum : ((X * Xᴴ) i₀ i₀).re = ∑ t : Fin T, Complex.normSq (X i₀ t) := by
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hrhs : ((((P * (T : ℝ) / (N : ℝ) : ℝ) : ℂ) •
      (1 : Matrix (Fin N) (Fin N) ℂ)) i₀ i₀).re = P * (T : ℝ) / (N : ℝ) := by
    simp [Matrix.smul_apply, Matrix.one_apply_eq]
  have hnonneg : 0 ≤ P * (T : ℝ) / (N : ℝ) := by
    rw [← hrhs, ← hdiag, h_sum]
    exact Finset.sum_nonneg fun t _ ↦ Complex.normSq_nonneg _
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
  have hP_nonneg : 0 ≤ P := by
    have hmul := mul_nonneg hnonneg (le_of_lt hN_pos)
    rw [div_mul_cancel₀ _ (ne_of_gt hN_pos)] at hmul
    exact (mul_nonneg_iff_of_pos_right hT_pos).mp hmul
  exact lt_of_le_of_ne hP_nonneg (Ne.symm hP)

private lemma measurable_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    Measurable fun v : Fin n → ℂ ↦ A *ᵥ v := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  change Measurable fun v : Fin n → ℂ ↦ ∑ j : Fin n, A i j * v j
  exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)

/-! ### Section II-A: Training Sequence, DFT Construction, Matched Filter, and Sufficiency -/

section TrainingModel

variable {N T L : ℕ}

/-- When $N \le T$ and $P \ge 0$, the normalized DFT submatrix `dftTrainingMatrix N T P`
(formed from the first $N$ rows of the canonical $T \times T$ unitary DFT matrix scaled by
$\sqrt{P T / N}$) satisfies the orthogonal equal-energy condition
$\mathbf{X}\mathbf{X}^H = \frac{P T}{N}\mathbf{I}_N$. -/
theorem isOrthogonalEqualEnergy_dftTrainingMatrix {N T : ℕ} {P : ℝ}
    (hNT : N ≤ T) (hP : 0 ≤ P) :
    IsOrthogonalEqualEnergy (dftTrainingMatrix N T P) P := by
  rw [isOrthogonalEqualEnergy_iff, dftTrainingMatrix_def]
  by_cases hN : N = 0
  · subst hN
    exact Subsingleton.elim _ _
  have hT_pos : 0 < T := lt_of_lt_of_le (Nat.pos_of_ne_zero hN) hNT
  have : NeZero T := ⟨Nat.ne_of_gt hT_pos⟩
  have hunit : Matrix.dftMatrix T * (Matrix.dftMatrix T)ᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp (Matrix.dftMatrix_mem_unitaryGroup T)
  have hsub :
      (Matrix.of fun (m : Fin N) (t : Fin T) ↦
          if h : m.val < T then Matrix.dftMatrix T ⟨m.val, h⟩ t else 0) *
        (Matrix.of fun (m : Fin N) (t : Fin T) ↦
          if h : m.val < T then Matrix.dftMatrix T ⟨m.val, h⟩ t else 0)ᴴ =
        (1 : Matrix (Fin N) (Fin N) ℂ) := by
    ext i j
    have hi : i.val < T := lt_of_lt_of_le i.isLt hNT
    have hj : j.val < T := lt_of_lt_of_le j.isLt hNT
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum :
        (∑ t : Fin T,
            (Matrix.of fun (m : Fin N) (t : Fin T) ↦
                if h : m.val < T then Matrix.dftMatrix T ⟨m.val, h⟩ t else 0) i t *
              ((Matrix.of fun (m : Fin N) (t : Fin T) ↦
                if h : m.val < T then Matrix.dftMatrix T ⟨m.val, h⟩ t else 0)ᴴ t j)) =
          (Matrix.dftMatrix T * (Matrix.dftMatrix T)ᴴ) ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp [hi, hj]
    rw [hsum, hunit, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · have hne : (⟨i.val, hi⟩ : Fin T) ≠ ⟨j.val, hj⟩ := fun h ↦
        hij (Fin.ext (Fin.mk.inj h))
      simp [hij, hne]
  have hnonneg : 0 ≤ P * (T : ℝ) / (N : ℝ) :=
    div_nonneg (mul_nonneg hP (Nat.cast_nonneg T)) (Nat.cast_nonneg N)
  rw [Matrix.smul_mul, Matrix.conjTranspose_smul, Matrix.mul_smul, smul_smul, hsub]
  congr 1
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hnonneg]

/-- Each diagonal entry of $\mathbf{X} \mathbf{X}^H$ for `dftTrainingMatrix N T P` equals
$\frac{P T}{N}$ when $N \le T$ and $P \ge 0$. -/
theorem dftTrainingMatrix_diag_entry {N T : ℕ} {P : ℝ}
    (hNT : N ≤ T) (hP : 0 ≤ P) (m : Fin N) :
    (dftTrainingMatrix N T P * (dftTrainingMatrix N T P)ᴴ) m m =
      ((P * (T : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
  have h := (isOrthogonalEqualEnergy_iff _ _).mp (isOrthogonalEqualEnergy_dftTrainingMatrix hNT hP)
  rw [h, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]

/-- Under the orthogonal equal-energy condition $\mathbf{X}\mathbf{X}^H = \frac{P T}{N}\mathbf{I}_N$
with $N, T \neq 0$ and $P \neq 0$, the matched-filter sufficient statistic decomposes as
$\mathbf{y} = \mathbf{h} + \mathbf{n}$. -/
theorem matchedFilterStatistic_eq_add {h : Fin N → ℂ} {X : Matrix (Fin N) (Fin T) ℂ}
    {n_L : Fin T → ℂ} {P : ℝ} (hX : IsOrthogonalEqualEnergy X P)
    (hN : N ≠ 0) (hT : T ≠ 0) (hP : P ≠ 0) :
    matchedFilterStatistic P (receivedTrainingSignal h X n_L) X =
      h + matchedFilterNoise P n_L X := by
  rw [matchedFilterStatistic_def, matchedFilterNoise_def, receivedTrainingSignal_def,
    add_vecMul, smul_add]
  congr 1
  rw [isOrthogonalEqualEnergy_iff] at hX
  rw [vecMul_vecMul, hX, vecMul_smul, vecMul_one, smul_smul]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hT' : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT
  have hscalar :
      (((N : ℝ) / (P * (T : ℝ)) : ℝ) : ℂ) * (((P * (T : ℝ) / (N : ℝ) : ℝ) : ℂ)) = 1 := by
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp [hN', hT', hP]
  rw [hscalar, one_smul]

/-- Orthogonal projection identity justifying why
$\mathbf{y} = \frac{N}{PT}(\mathbf{u}\mathbf{X}^H)^T$
is a Fisher–Neyman sufficient statistic for $\mathbf{h}$ given $\mathbf{u}$:
$$\|\mathbf{u} - \mathbf{h}^T \mathbf{X}\|_2^2 =
  \frac{P T}{N} \|\mathbf{y} - \mathbf{h}\|_2^2 +
  \left(\|\mathbf{u}\|_2^2 - \frac{P T}{N} \|\mathbf{y}\|_2^2\right) .$$ -/
theorem sum_normSq_sub_receivedTrainingSignal_eq {h : Fin N → ℂ}
    {X : Matrix (Fin N) (Fin T) ℂ} {u : Fin T → ℂ} {P : ℝ}
    (hX : IsOrthogonalEqualEnergy X P) (hN : N ≠ 0) (hT : T ≠ 0) (hP : P ≠ 0) :
    (∑ t : Fin T, ‖u t - (h ᵥ* X) t‖ ^ 2) =
      (P * (T : ℝ) / (N : ℝ)) *
        (∑ m : Fin N, ‖matchedFilterStatistic P u X m - h m‖ ^ 2) +
      ((∑ t : Fin T, ‖u t‖ ^ 2) -
        (P * (T : ℝ) / (N : ℝ)) *
          (∑ m : Fin N, ‖matchedFilterStatistic P u X m‖ ^ 2)) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hT' : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT
  have hc_hX : ∀ z w : ℂ, ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (z * star w).re := by
    intro z w
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_sub]
    simp [Complex.mul_re]
  have hcross :
      (∑ t : Fin T, (u t * star ((h ᵥ* X) t)).re) =
        (P * (T : ℝ) / (N : ℝ)) *
          ∑ m : Fin N, (matchedFilterStatistic P u X m * star (h m)).re := by
    have hc :
        (∑ t : Fin T, u t * star ((h ᵥ* X) t)) =
          ((P * (T : ℝ) / (N : ℝ) : ℝ) : ℂ) *
            ∑ m : Fin N, matchedFilterStatistic P u X m * star (h m) := by
      calc
        (∑ t : Fin T, u t * star ((h ᵥ* X) t))
            = ∑ t : Fin T, u t * ∑ m : Fin N, star (h m) * star (X m t) := by
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              simp [vecMul, dotProduct, star_sum, star_mul']
        _ = ∑ m : Fin N, star (h m) * ∑ t : Fin T, u t * Xᴴ t m := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
              rw [conjTranspose_apply]
              ring
        _ = ∑ m : Fin N, (u ᵥ* Xᴴ) m * star (h m) := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              simp [vecMul, dotProduct, mul_comm]
        _ = ((P * (T : ℝ) / (N : ℝ) : ℝ) : ℂ) *
              ∑ m : Fin N, matchedFilterStatistic P u X m * star (h m) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [matchedFilterStatistic_apply]
              have hsc :
                  ((P * (T : ℝ) / (N : ℝ) : ℝ) : ℂ) *
                      (((N : ℝ) / (P * (T : ℝ)) : ℝ) : ℂ) = 1 := by
                rw [← Complex.ofReal_mul]
                congr 1
                field_simp [hN', hT', hP]
              calc
                (u ᵥ* Xᴴ) m * star (h m)
                    = (1 * (u ᵥ* Xᴴ) m) * star (h m) := by rw [one_mul]
                _ = ((P * (T : ℝ) / (N : ℝ) : ℝ) : ℂ) *
                      ((((N : ℝ) / (P * (T : ℝ)) : ℝ) : ℂ) * (u ᵥ* Xᴴ) m * star (h m)) := by
                    rw [← mul_assoc, ← mul_assoc, hsc, one_mul]
                _ = _ := by ring
    have hre := congrArg Complex.re hc
    simpa [Complex.re_sum] using hre
  have hquad :
      (∑ t : Fin T, ‖(h ᵥ* X) t‖ ^ 2) =
        (P * (T : ℝ) / (N : ℝ)) * ∑ m : Fin N, ‖h m‖ ^ 2 := by
    have hc :
        (∑ t : Fin T, (h ᵥ* X) t * star ((h ᵥ* X) t)) =
          ((P * (T : ℝ) / (N : ℝ) : ℝ) : ℂ) * ∑ m : Fin N, h m * star (h m) := by
      calc
        (∑ t : Fin T, (h ᵥ* X) t * star ((h ᵥ* X) t))
            = ∑ t : Fin T, (∑ m : Fin N, h m * X m t) *
                ∑ m' : Fin N, star (h m') * Xᴴ t m' := by
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              simp [vecMul, dotProduct, star_sum, star_mul', conjTranspose_apply]
        _ = ∑ m : Fin N, ∑ m' : Fin N,
              h m * star (h m') * (∑ t : Fin T, X m t * Xᴴ t m') := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m' _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
              ring
        _ = ∑ m : Fin N, ∑ m' : Fin N, h m * star (h m') * (X * Xᴴ) m m' := by
              refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun m' _ ↦ ?_
              rw [Matrix.mul_apply]
        _ = ((P * (T : ℝ) / (N : ℝ) : ℝ) : ℂ) * ∑ m : Fin N, h m * star (h m) := by
              rw [(isOrthogonalEqualEnergy_iff X P).mp hX, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
                mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
              ring
    have hre := congrArg Complex.re hc
    have hL : (∑ t : Fin T, (h ᵥ* X) t * star ((h ᵥ* X) t)).re =
        ∑ t : Fin T, ‖(h ᵥ* X) t‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hR : (((P * (T : ℝ) / (N : ℝ) : ℝ) : ℂ) * ∑ m : Fin N, h m * star (h m)).re =
        (P * (T : ℝ) / (N : ℝ)) * ∑ m : Fin N, ‖h m‖ ^ 2 := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    linarith
  simp_rw [hc_hX, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hcross, hquad]
  ring

/-- Fisher–Neyman likelihood factorization for the training Gaussian density
$p(\mathbf{u}; \mathbf{h}) = (\pi \sigma_L^2)^{-T}
\exp(-\|\mathbf{u} - \mathbf{h}^T \mathbf{X}\|_2^2 / \sigma_L^2)$:
`properComplexGaussianPDFReal` factors into a non-negative factor depending on $(\mathbf{y},
\mathbf{h})$ and a factor depending solely on $(\mathbf{u}, \mathbf{X}, T, \sigma_L^2)$. -/
theorem gaussianLikelihood_receivedTrainingSignal_factorization
    {h : Fin N → ℂ} {X : Matrix (Fin N) (Fin T) ℂ} {u : Fin T → ℂ} {P σ_L_sq : ℝ}
    (hX : IsOrthogonalEqualEnergy X P) (hN : N ≠ 0) (hT : T ≠ 0) (hP : P ≠ 0)
    (hσL : 0 < σ_L_sq) :
    properComplexGaussianPDFReal (h ᵥ* X) (((σ_L_sq : ℂ)) • 1) u =
      Real.exp (-(P * (T : ℝ) / (N : ℝ) *
        ∑ m : Fin N, ‖matchedFilterStatistic P u X m - h m‖ ^ 2) / σ_L_sq) *
      (Real.exp (-((∑ t : Fin T, ‖u t‖ ^ 2) -
        P * (T : ℝ) / (N : ℝ) *
          ∑ m : Fin N, ‖matchedFilterStatistic P u X m‖ ^ 2) / σ_L_sq) /
        (Real.pi * σ_L_sq) ^ T) := by
  have hσL_ne : σ_L_sq ≠ 0 := ne_of_gt hσL
  have hC_inv :
      (((σ_L_sq : ℂ)) • (1 : Matrix (Fin T) (Fin T) ℂ))⁻¹ =
        (((σ_L_sq⁻¹ : ℝ) : ℂ)) • (1 : Matrix (Fin T) (Fin T) ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hσL_ne, Complex.ofReal_one, one_smul]
  have hdot :
      (star (u - h ᵥ* X) ⬝ᵥ (u - h ᵥ* X)).re = ∑ t : Fin T, ‖u t - (h ᵥ* X) t‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Pi.sub_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hquad :
      (star (u - h ᵥ* X) ⬝ᵥ
          ((((σ_L_sq : ℂ)) • (1 : Matrix (Fin T) (Fin T) ℂ))⁻¹ *ᵥ (u - h ᵥ* X))).re =
        (∑ t : Fin T, ‖u t - (h ᵥ* X) t‖ ^ 2) / σ_L_sq := by
    rw [hC_inv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.re_ofReal_mul, hdot, inv_mul_eq_div]
  have hdet :
      (((σ_L_sq : ℂ)) • (1 : Matrix (Fin T) (Fin T) ℂ)).det.re = σ_L_sq ^ T := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [properComplexGaussianPDFReal_of_posDef (h ᵥ* X) u (posDef_ofReal_smul_one hσL),
    hquad, hdet, Fintype.card_fin, ← mul_pow,
    sum_normSq_sub_receivedTrainingSignal_eq hX hN hT hP, add_div, neg_add, Real.exp_add,
    mul_div_assoc]
  simp only [neg_div]

/-- Strictly positive parameters $N, T, P, \sigma_L^2 > 0$ yield a strictly positive effective
post-matched-filter noise variance $\sigma_n^2 = \frac{N \sigma_L^2}{T P}$. -/
theorem effectiveNoiseVar_pos {N T : ℕ} {P σ_L_sq : ℝ}
    (hN : 0 < N) (hT : 0 < T) (hP : 0 < P) (hσ : 0 < σ_L_sq) :
    0 < effectiveNoiseVar N T P σ_L_sq := by
  rw [effectiveNoiseVar_def]
  positivity

/-- Covariance transformation identity for the matched-filter noise:
$\left(\frac{N}{P T}\right)^2 \mathbf{X} (\sigma_L^2 \mathbf{I}_T) \mathbf{X}^H =
\sigma_n^2 \mathbf{I}_N$. -/
theorem matchedFilterNoise_covariance_eq {X : Matrix (Fin N) (Fin T) ℂ} {P σ_L_sq : ℝ}
    (hX : IsOrthogonalEqualEnergy X P) (hN : N ≠ 0) (hT : T ≠ 0) (hP : P ≠ 0) :
    ((((N : ℝ) / (P * (T : ℝ)) : ℝ) : ℂ) ^ 2) •
        (X * (((σ_L_sq : ℂ) • (1 : Matrix (Fin T) (Fin T) ℂ)) * Xᴴ)) =
      ((effectiveNoiseVar N T P σ_L_sq : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  rw [isOrthogonalEqualEnergy_iff] at hX
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hX, smul_smul, smul_smul]
  congr 1
  rw [effectiveNoiseVar_def]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hT' : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  field_simp [hN', hT', hP]

/-- Distributional law of the matched-filter noise (Eq. (3)–(4)): if
$\mathbf{n}_L \sim \mathcal{CN}(\mathbf{0}_T, \sigma_L^2 \mathbf{I}_T)$ with $\sigma_L^2 \ge 0$
and $\mathbf{X}\mathbf{X}^H = \frac{PT}{N}\mathbf{I}_N$, then
$\mathbf{n} = \frac{N}{PT}(\mathbf{n}_L \mathbf{X}^H)^T \sim
\mathcal{CN}(\mathbf{0}_N, \sigma_n^2 \mathbf{I}_N)$. -/
theorem hasLaw_matchedFilterNoise {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {n_L : Ω → Fin T → ℂ} {X : Matrix (Fin N) (Fin T) ℂ} {P σ_L_sq : ℝ}
    (hn : HasLaw n_L (properComplexGaussianMeasure 0 ((σ_L_sq : ℂ) • 1)) Pr)
    (hσ : 0 ≤ σ_L_sq) (hX : IsOrthogonalEqualEnergy X P)
    (hN : N ≠ 0) (hT : T ≠ 0) (hP : P ≠ 0) :
    HasLaw (fun ω ↦ matchedFilterNoise P (n_L ω) X)
      (properComplexGaussianMeasure 0 ((effectiveNoiseVar N T P σ_L_sq : ℂ) • 1)) Pr := by
  let Lmat : Matrix (Fin N) (Fin T) ℂ :=
    (((N : ℝ) / (P * (T : ℝ)) : ℝ) : ℂ) • X.map star
  have hmap : (fun ω ↦ matchedFilterNoise P (n_L ω) X) = fun ω ↦ Lmat *ᵥ n_L ω + 0 := by
    ext ω m
    rw [Pi.add_apply, Pi.zero_apply, add_zero, matchedFilterNoise_apply]
    simp only [Lmat, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    congr 1
    simp [mulVec, vecMul, dotProduct, conjTranspose_apply, mul_comm]
  have hcov_psd : (((σ_L_sq : ℂ) • (1 : Matrix (Fin T) (Fin T) ℂ))).PosSemidef :=
    posSemidef_ofReal_smul_one hσ
  have hcov : Lmat * ((σ_L_sq : ℂ) • (1 : Matrix (Fin T) (Fin T) ℂ)) * Lmatᴴ =
      ((effectiveNoiseVar N T P σ_L_sq : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    have hconj : (X.map star)ᴴ = Xᵀ := by
      ext t j
      simp [conjTranspose_apply, transpose_apply]
    have hXmap : X.map star * Xᵀ = (X * Xᴴ)ᵀ := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.map_apply, transpose_apply, conjTranspose_apply]
      refine Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
    have hc : (((N : ℝ) / (P * (T : ℝ)) : ℝ) : ℂ) *
        star (((N : ℝ) / (P * (T : ℝ)) : ℝ) : ℂ) =
        (((N : ℝ) / (P * (T : ℝ)) : ℝ) : ℂ) ^ 2 := by
      rw [Complex.star_def, Complex.conj_ofReal, sq]
    dsimp only [Lmat]
    rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, hconj, hXmap,
      (isOrthogonalEqualEnergy_iff X P).mp hX, Matrix.transpose_smul, Matrix.transpose_one,
      smul_smul, smul_smul, smul_smul]
    congr 1
    rw [effectiveNoiseVar_def]
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hT' : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT
    rw [mul_comm (star (((N : ℝ) / (P * (T : ℝ)) : ℝ) : ℂ)) _, hc,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    field_simp [hN', hT', hP]
  have hlaw := hn.affine_properComplexGaussianMeasure hcov_psd Lmat 0
  rw [Matrix.mulVec_zero, zero_add, hcov, ← hmap] at hlaw
  exact hlaw

/-- Distributional law of the received training signal $\mathbf{u} = \mathbf{h}^T\mathbf{X} +
\mathbf{n}_L$ (Eq. (1)): when $\mathbf{h} \sim \mathcal{CN}(\mathbf{0}_N, \sigma_h^2 \mathbf{I}_N)$
and $\mathbf{n}_L \sim \mathcal{CN}(\mathbf{0}_T, \sigma_L^2 \mathbf{I}_T)$ are independent with
$\sigma_h^2, \sigma_L^2 \ge 0$, $\mathbf{u}$ has law
$\mathcal{CN}(\mathbf{0}_T, \sigma_h^2 \mathbf{X}^T \mathbf{X}^* + \sigma_L^2 \mathbf{I}_T)$. -/
theorem hasLaw_receivedTrainingSignal {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {h : Ω → Fin N → ℂ} {n_L : Ω → Fin T → ℂ} {X : Matrix (Fin N) (Fin T) ℂ}
    {σ_h_sq σ_L_sq : ℝ} (hindep : IndepFun h n_L Pr)
    (hh : HasLaw h (properComplexGaussianMeasure 0 ((σ_h_sq : ℂ) • 1)) Pr)
    (hn : HasLaw n_L (properComplexGaussianMeasure 0 ((σ_L_sq : ℂ) • 1)) Pr)
    (hσh : 0 ≤ σ_h_sq) (hσL : 0 ≤ σ_L_sq) :
    HasLaw (fun ω ↦ receivedTrainingSignal (h ω) X (n_L ω))
      (properComplexGaussianMeasure 0
        (((σ_h_sq : ℂ)) • (Xᵀ * X.map star) + ((σ_L_sq : ℂ)) • 1)) Pr := by
  have hconj : (Xᵀ)ᴴ = X.map star := by
    ext m t
    simp [conjTranspose_apply, transpose_apply]
  have hcov : Xᵀ * ((σ_h_sq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) * (Xᵀ)ᴴ =
      ((σ_h_sq : ℂ)) • (Xᵀ * X.map star) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hconj]
  have h_law_sig : HasLaw (fun ω ↦ Xᵀ *ᵥ h ω)
      (properComplexGaussianMeasure 0 (((σ_h_sq : ℂ)) • (Xᵀ * X.map star))) Pr := by
    have h1 := hh.affine_properComplexGaussianMeasure (posSemidef_ofReal_smul_one hσh) Xᵀ 0
    rw [Matrix.mulVec_zero, zero_add, hcov] at h1
    simpa only [add_zero] using h1
  have hInd : IndepFun (fun ω ↦ Xᵀ *ᵥ h ω) n_L Pr :=
    hindep.comp (measurable_mulVec Xᵀ) measurable_id
  have hpsd₁ : (((σ_h_sq : ℂ)) • (Xᵀ * X.map star)).PosSemidef := by
    rw [← hcov]
    exact (posSemidef_ofReal_smul_one hσh).mul_mul_conjTranspose_same Xᵀ
  have hpsd₂ : (((σ_L_sq : ℂ)) • (1 : Matrix (Fin T) (Fin T) ℂ)).PosSemidef :=
    posSemidef_ofReal_smul_one hσL
  have hadd := hInd.hasLaw_add_properComplexGaussianMeasure_zero h_law_sig hn hpsd₁ hpsd₂
  have hfun : ((fun ω ↦ Xᵀ *ᵥ h ω) + n_L) =
      fun ω ↦ receivedTrainingSignal (h ω) X (n_L ω) := by
    ext ω t
    rw [Pi.add_apply, receivedTrainingSignal_apply]
    simp [vecMul, mulVec, dotProduct, mul_comm]
  rw [hfun] at hadd
  exact hadd

/-- Distributional law of the matched-filter sufficient statistic $\mathbf{y}$ (Eq. (3) and
Eq. (7)): when $\mathbf{h} \sim \mathcal{CN}(\mathbf{0}_N, \sigma_h^2 \mathbf{I}_N)$ and
$\mathbf{n}_L \sim \mathcal{CN}(\mathbf{0}_T, \sigma_L^2 \mathbf{I}_T)$ are independent with
$\sigma_h^2, \sigma_L^2 \ge 0$ and $\mathbf{X}\mathbf{X}^H = \frac{PT}{N}\mathbf{I}_N$
($N, T \neq 0$, $P \neq 0$), $\mathbf{y} \sim \mathcal{CN}(\mathbf{0}_N,
(\sigma_h^2 + \sigma_n^2)\mathbf{I}_N)$. -/
theorem hasLaw_matchedFilterStatistic {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {h : Ω → Fin N → ℂ} {n_L : Ω → Fin T → ℂ} {X : Matrix (Fin N) (Fin T) ℂ}
    {P σ_h_sq σ_L_sq : ℝ} (hindep : IndepFun h n_L Pr)
    (hh : HasLaw h (properComplexGaussianMeasure 0 ((σ_h_sq : ℂ) • 1)) Pr)
    (hn : HasLaw n_L (properComplexGaussianMeasure 0 ((σ_L_sq : ℂ) • 1)) Pr)
    (hσh : 0 ≤ σ_h_sq) (hσL : 0 ≤ σ_L_sq) (hX : IsOrthogonalEqualEnergy X P)
    (hN : N ≠ 0) (hT : T ≠ 0) (hP : P ≠ 0) :
    HasLaw (fun ω ↦ matchedFilterStatistic P (receivedTrainingSignal (h ω) X (n_L ω)) X)
      (properComplexGaussianMeasure 0
        (packetObsCovMatrix N σ_h_sq (effectiveNoiseVar N T P σ_L_sq))) Pr := by
  have hP_pos : 0 < P := pos_of_isOrthogonalEqualEnergy hX hN hT hP
  have hn_law := hasLaw_matchedFilterNoise hn hσL hX hN hT hP
  have hmeas_n : Measurable (fun v : Fin T → ℂ ↦ matchedFilterNoise P v X) := by
    let Lmat : Matrix (Fin N) (Fin T) ℂ :=
      (((N : ℝ) / (P * (T : ℝ)) : ℝ) : ℂ) • X.map star
    have heq : (fun v : Fin T → ℂ ↦ matchedFilterNoise P v X) = fun v ↦ Lmat *ᵥ v := by
      ext v m
      rw [matchedFilterNoise_apply]
      simp only [Lmat, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      congr 1
      simp [mulVec, vecMul, dotProduct, conjTranspose_apply, mul_comm]
    rw [heq]
    exact measurable_mulVec Lmat
  have hInd : IndepFun h (fun ω ↦ matchedFilterNoise P (n_L ω) X) Pr :=
    hindep.comp measurable_id hmeas_n
  have hσn : 0 ≤ effectiveNoiseVar N T P σ_L_sq := by
    rw [effectiveNoiseVar_def]
    positivity
  have hadd := hInd.hasLaw_add_properComplexGaussianMeasure_zero hh hn_law
    (posSemidef_ofReal_smul_one hσh) (posSemidef_ofReal_smul_one hσn)
  have hcov : ((σ_h_sq : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) +
      ((effectiveNoiseVar N T P σ_L_sq : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) =
      packetObsCovMatrix N σ_h_sq (effectiveNoiseVar N T P σ_L_sq) := by
    rw [packetObsCovMatrix_def, ← add_smul, Complex.ofReal_add]
  have hfun : (h + fun ω ↦ matchedFilterNoise P (n_L ω) X) =
      fun ω ↦ matchedFilterStatistic P (receivedTrainingSignal (h ω) X (n_L ω)) X := by
    ext ω m
    rw [Pi.add_apply, matchedFilterStatistic_eq_add hX hN hT hP, Pi.add_apply]
  rw [hcov, hfun] at hadd
  exact hadd

end TrainingModel

/-! ### Section II-B: Voltage Divider, Multi-Packet Observations, and Hypothesis Test -/

section ImpedanceAndHypothesisTest

variable {N L : ℕ}

/-- Componentwise squared magnitude of `channelFromPathGain` scales the squared magnitude of
the physical path gain by $\left|\frac{Z_L}{Z_A + Z_L}\right|^2$. -/
theorem normSq_channelFromPathGain (Z_A Z_L : ℂ) (g : Fin N → ℂ) (m : Fin N) :
    ‖channelFromPathGain Z_A Z_L g m‖ ^ 2 =
      channelVarFromImpedance Z_A Z_L (‖g m‖ ^ 2) := by
  simp only [channelFromPathGain_apply, channelVarFromImpedance_def, norm_mul, mul_pow]

/-- Voltage-divider Gaussian scaling (Eqs. (6) and (8)): if the physical propagation path gains
satisfy $\mathbf{g}_{i,k} \sim \mathcal{CN}(\mathbf{0}_N, \sigma_{g,i}^2 \mathbf{I}_N)$ with
$\sigma_{g,i}^2 \ge 0$, then $\mathbf{h}_{i,k} = \frac{Z_L}{Z_{A,i} + Z_L} \mathbf{g}_{i,k} \sim
\mathcal{CN}(\mathbf{0}_N, \sigma_{h,i}^2 \mathbf{I}_N)$ with
$\sigma_{h,i}^2 = \left|\frac{Z_L}{Z_{A,i} + Z_L}\right|^2 \sigma_{g,i}^2$. -/
theorem hasLaw_channelFromPathGain {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {g : Ω → Fin N → ℂ} {Z_A Z_L : ℂ} {σ_g_sq : ℝ}
    (hg : HasLaw g (properComplexGaussianMeasure 0 ((σ_g_sq : ℂ) • 1)) Pr) (hσg : 0 ≤ σ_g_sq) :
    HasLaw (fun ω ↦ channelFromPathGain Z_A Z_L (g ω))
      (properComplexGaussianMeasure 0
        ((channelVarFromImpedance Z_A Z_L σ_g_sq : ℂ) • 1)) Pr := by
  let alpha : ℂ := voltageDividerFactor Z_A Z_L
  let Lmat : Matrix (Fin N) (Fin N) ℂ := alpha • 1
  have hmap : (fun ω ↦ channelFromPathGain Z_A Z_L (g ω)) = fun ω ↦ Lmat *ᵥ g ω + 0 := by
    ext ω m
    rw [Pi.add_apply, Pi.zero_apply, add_zero, channelFromPathGain_apply]
    simp [Lmat, alpha, voltageDividerFactor_def, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hcov : Lmat * ((σ_g_sq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) * Lmatᴴ =
      ((channelVarFromImpedance Z_A Z_L σ_g_sq : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    dsimp only [Lmat]
    rw [Matrix.conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, smul_smul]
    congr 1
    rw [channelVarFromImpedance_def]
    have hmul : star alpha * alpha = ((‖alpha‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc
      star alpha * alpha * (σ_g_sq : ℂ) = ((‖alpha‖ ^ 2 : ℝ) : ℂ) * (σ_g_sq : ℂ) := by rw [hmul]
      _ = ((‖Z_L / (Z_A + Z_L)‖ ^ 2 * σ_g_sq : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul]
        congr 1
        dsimp only [alpha]
        rw [voltageDividerFactor_def]
  have hlaw := hg.affine_properComplexGaussianMeasure (posSemidef_ofReal_smul_one hσg) Lmat 0
  rw [Matrix.mulVec_zero, zero_add, hcov, ← hmap] at hlaw
  exact hlaw

/-- Per-packet complex Gaussian observation law (Eqs. (5) and (7)): for each packet index $k$,
if $\mathbf{h}_{i,k} \sim \mathcal{CN}(\mathbf{0}_N, \sigma_{h,i}^2 \mathbf{I}_N)$ and
$\mathbf{n}_{i,k} \sim \mathcal{CN}(\mathbf{0}_N, \sigma_n^2 \mathbf{I}_N)$ are independent with
$\sigma_{h,i}^2, \sigma_n^2 \ge 0$, then column $k$ of `packetObsMatrix h n` has law
$\mathcal{CN}(\mathbf{0}_N, (\sigma_{h,i}^2 + \sigma_n^2)\mathbf{I}_N)$. -/
theorem hasLaw_packetObsMatrix_col {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {h n : Ω → Fin L → Fin N → ℂ} {σ_h_sq σ_n_sq : ℝ} (k : Fin L)
    (hindep : IndepFun (fun ω ↦ h ω k) (fun ω ↦ n ω k) Pr)
    (hh : HasLaw (fun ω ↦ h ω k) (properComplexGaussianMeasure 0 ((σ_h_sq : ℂ) • 1)) Pr)
    (hn : HasLaw (fun ω ↦ n ω k) (properComplexGaussianMeasure 0 ((σ_n_sq : ℂ) • 1)) Pr)
    (hσh : 0 ≤ σ_h_sq) (hσn : 0 ≤ σ_n_sq) :
    HasLaw (fun ω m ↦ packetObsMatrix (h ω) (n ω) m k)
      (properComplexGaussianMeasure 0 (packetObsCovMatrix N σ_h_sq σ_n_sq)) Pr := by
  have hadd := hindep.hasLaw_add_properComplexGaussianMeasure_zero hh hn
    (posSemidef_ofReal_smul_one hσh) (posSemidef_ofReal_smul_one hσn)
  have hcov : ((σ_h_sq : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) +
      ((σ_n_sq : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) =
      packetObsCovMatrix N σ_h_sq σ_n_sq := by
    rw [packetObsCovMatrix_def, ← add_smul, Complex.ofReal_add]
  have hfun : ((fun ω ↦ h ω k) + fun ω ↦ n ω k) =
      fun ω m ↦ packetObsMatrix (h ω) (n ω) m k := by
    ext ω m
    rw [Pi.add_apply, Pi.add_apply, packetObsMatrix_apply]
  rw [hcov, hfun] at hadd
  exact hadd

/-- Under equal path-gain variances $\sigma_{g,1}^2 = \sigma_{g,2}^2 = \sigma_g^2 > 0$, non-zero
load impedance $Z_L \neq 0$, and $Z_{A,i} + Z_L \neq 0$, the null hypothesis
$\sigma_{h,1}^2 = \sigma_{h,2}^2$ holds if and only if
$|Z_{A,1} + Z_L| = |Z_{A,2} + Z_L|$. -/
theorem nullHypothesis_iff_norm_add_eq {Z_A1 Z_A2 Z_L : ℂ} {σ_g_sq : ℝ}
    (hZL : Z_L ≠ 0) (h1 : Z_A1 + Z_L ≠ 0) (h2 : Z_A2 + Z_L ≠ 0) (hσ : 0 < σ_g_sq) :
    NullHypothesis ⟨channelVarFromImpedance Z_A1 Z_L σ_g_sq,
        channelVarFromImpedance Z_A2 Z_L σ_g_sq⟩ ↔
      ‖Z_A1 + Z_L‖ = ‖Z_A2 + Z_L‖ := by
  simp only [nullHypothesis_iff, channelVarFromImpedance_def, norm_div]
  have hZL_norm : 0 < ‖Z_L‖ := norm_pos_iff.mpr hZL
  constructor
  · intro h
    have hdiv : (‖Z_L‖ / ‖Z_A1 + Z_L‖) ^ 2 = (‖Z_L‖ / ‖Z_A2 + Z_L‖) ^ 2 :=
      mul_right_cancel₀ (ne_of_gt hσ) h
    have hpos1 : 0 ≤ ‖Z_L‖ / ‖Z_A1 + Z_L‖ := by positivity
    have hpos2 : 0 ≤ ‖Z_L‖ / ‖Z_A2 + Z_L‖ := by positivity
    have hquot : ‖Z_L‖ / ‖Z_A1 + Z_L‖ = ‖Z_L‖ / ‖Z_A2 + Z_L‖ := by
      nlinarith [sq_nonneg (‖Z_L‖ / ‖Z_A1 + Z_L‖ - ‖Z_L‖ / ‖Z_A2 + Z_L‖)]
    have hinv : (‖Z_A1 + Z_L‖)⁻¹ = (‖Z_A2 + Z_L‖)⁻¹ := by
      apply mul_left_cancel₀ (ne_of_gt hZL_norm)
      simpa [div_eq_mul_inv] using hquot
    exact inv_injective hinv
  · intro h
    rw [h]

end ImpedanceAndHypothesisTest

/-! ### Section III Preamble: Vectorized Covariance, Eigendecomposition, and Sufficient Statistic -/

section VectorizedAndEigenDecomp

variable {N L : ℕ}

/-- The vectorized observation covariance factors as a Kronecker product:
$\sigma_h^2 (\mathbf{C} \otimes \mathbf{I}_N) + \sigma_n^2 \mathbf{I}_{NL} =
(\sigma_h^2 \mathbf{C} + \sigma_n^2 \mathbf{I}_L) \otimes \mathbf{I}_N$. -/
theorem vecObsCovMatrix_eq_kronecker (N : ℕ) (σ_h_sq σ_n_sq : ℝ)
    (C : Matrix (Fin L) (Fin L) ℂ) :
    vecObsCovMatrix N σ_h_sq σ_n_sq C =
      (((σ_h_sq : ℂ)) • C + ((σ_n_sq : ℂ)) • (1 : Matrix (Fin L) (Fin L) ℂ)) ⊗ₖ
        (1 : Matrix (Fin N) (Fin N) ℂ) := by
  rw [vecObsCovMatrix_def, add_kronecker, smul_kronecker, smul_kronecker, one_kronecker_one]

/-- When $\mathbf{C}$ is positive semidefinite, $\sigma_h^2 \ge 0$, and $\sigma_n^2 > 0$,
`vecObsCovMatrix N σ_h_sq σ_n_sq C` is positive definite. -/
theorem vecObsCovMatrix_posDef {N L : ℕ} {C : Matrix (Fin L) (Fin L) ℂ}
    (hC : C.PosSemidef) {σ_h_sq σ_n_sq : ℝ} (hσh : 0 ≤ σ_h_sq) (hσn : 0 < σ_n_sq) :
    (vecObsCovMatrix N σ_h_sq σ_n_sq C).PosDef := by
  rw [vecObsCovMatrix_def]
  exact PaperLib.Matrix.posDef_smul_kronecker_one_add_smul_one hC hσh hσn

/-- When $\mathbf{C}$ is positive semidefinite, $\sigma_h^2 \ge 0$, and $\sigma_n^2 > 0$,
`vecObsCovMatrix N σ_h_sq σ_n_sq C` is positive semidefinite. -/
theorem vecObsCovMatrix_posSemidef {N L : ℕ} {C : Matrix (Fin L) (Fin L) ℂ}
    (hC : C.PosSemidef) {σ_h_sq σ_n_sq : ℝ} (hσh : 0 ≤ σ_h_sq) (hσn : 0 < σ_n_sq) :
    (vecObsCovMatrix N σ_h_sq σ_n_sq C).PosSemidef :=
  (vecObsCovMatrix_posDef hC hσh hσn).posSemidef

/-- Every Hermitian temporal correlation matrix $\mathbf{C} \in \mathbb{C}^{L \times L}$ admits
a unitary eigendecomposition $\mathbf{C} = \mathbf{Q}\mathbf{\Lambda}\mathbf{Q}^H$ with real
eigenvalues $\lambda_1, \dots, \lambda_L$. -/
theorem exists_isUnitaryEigenDecomp_of_isHermitian {C : Matrix (Fin L) (Fin L) ℂ}
    (hC : C.IsHermitian) :
    ∃ (Q : Matrix (Fin L) (Fin L) ℂ) (lam : Fin L → ℝ), IsUnitaryEigenDecomp C Q lam := by
  refine ⟨(hC.eigenvectorUnitary : Matrix (Fin L) (Fin L) ℂ), hC.eigenvalues, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · have hspec := hC.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hspec
  · exact (Matrix.mem_unitaryGroup_iff').mp hC.eigenvectorUnitary.prop
  · exact (Matrix.mem_unitaryGroup_iff).mp hC.eigenvectorUnitary.prop

/-- Every positive semidefinite correlation matrix $\mathbf{C} \in \mathbb{C}^{L \times L}$ admits
a unitary eigendecomposition $\mathbf{C} = \mathbf{Q}\mathbf{\Lambda}\mathbf{Q}^H$ with
non-negative eigenvalues $\lambda_k \ge 0$ summing to $\mathrm{Tr}(\mathbf{C})$. -/
theorem exists_isUnitaryEigenDecomp_of_posSemidef {C : Matrix (Fin L) (Fin L) ℂ}
    (hC : C.PosSemidef) :
    ∃ (Q : Matrix (Fin L) (Fin L) ℂ) (lam : Fin L → ℝ),
      IsUnitaryEigenDecomp C Q lam ∧ (∀ k : Fin L, 0 ≤ lam k) ∧
        (∑ k : Fin L, lam k : ℝ) = C.trace.re := by
  refine ⟨(hC.1.eigenvectorUnitary : Matrix (Fin L) (Fin L) ℂ), hC.1.eigenvalues, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · have hspec := hC.1.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hspec
      simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hspec
    · exact (Matrix.mem_unitaryGroup_iff').mp hC.1.eigenvectorUnitary.prop
    · exact (Matrix.mem_unitaryGroup_iff).mp hC.1.eigenvectorUnitary.prop
  · exact hC.eigenvalues_nonneg
  · have htr := congrArg Complex.re hC.1.trace_eq_sum_eigenvalues
    simpa [Complex.re_sum] using htr.symm

/-- Under a unitary eigendecomposition $\mathbf{C} = \mathbf{Q}\mathbf{\Lambda}\mathbf{Q}^H$,
the shifted covariance $\sigma_h^2 \mathbf{C} + \sigma_n^2 \mathbf{I}_L$ factors as
$\mathbf{Q} \mathrm{diag}(\lambda_k \sigma_h^2 + \sigma_n^2) \mathbf{Q}^H$. -/
theorem shiftedCov_eq_mul_diagonal {C Q : Matrix (Fin L) (Fin L) ℂ} {lam : Fin L → ℝ}
    (hC : IsUnitaryEigenDecomp C Q lam) (σ_h_sq σ_n_sq : ℝ) :
    ((σ_h_sq : ℂ)) • C + ((σ_n_sq : ℂ)) • (1 : Matrix (Fin L) (Fin L) ℂ) =
      Q * diagonal (fun k ↦ ((eigenCovScale lam σ_h_sq σ_n_sq k : ℝ) : ℂ)) * Qᴴ := by
  have h1 : (1 : Matrix (Fin L) (Fin L) ℂ) = Q * 1 * Qᴴ := by
    rw [Matrix.mul_one, hC.mul_conjTranspose_self]
  rw [hC.eq_mul_diagonal]
  nth_rw 1 [h1]
  have hdiag :
      diagonal (fun k ↦ ((eigenCovScale lam σ_h_sq σ_n_sq k : ℝ) : ℂ)) =
        ((σ_h_sq : ℂ)) • diagonal (fun k ↦ (lam k : ℂ)) +
          ((σ_n_sq : ℂ)) • (1 : Matrix (Fin L) (Fin L) ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [eigenCovScale_apply, mul_comm]
    · simp [hij]
  rw [hdiag]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

/-- Each diagonal entry of $\mathbf{Q}^H \mathbf{Y}^T \mathbf{Y}^* \mathbf{Q}$ equals
$\sum_{m=1}^N |(\mathbf{Y}^* \mathbf{Q})_{m,k}|^2$. -/
theorem quadForm_diag_eq_sum_normSq (Q : Matrix (Fin L) (Fin L) ℂ)
    (Y : Matrix (Fin N) (Fin L) ℂ) (k : Fin L) :
    (Qᴴ * Yᵀ * Y.map star * Q) k k =
      ∑ m : Fin N, ((‖(Y.map star * Q) m k‖ ^ 2 : ℝ) : ℂ) := by
  have hYstar : Yᵀ = (Y.map star)ᴴ := by
    ext i j
    simp
  have hfact : Qᴴ * Yᵀ * Y.map star * Q = (Y.map star * Q)ᴴ * (Y.map star * Q) := by
    rw [hYstar, ← conjTranspose_mul, Matrix.mul_assoc]
  rw [hfact, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

/-- The complex diagonal entry `decorrelatedSampleCovComplex Q Y k` is purely real and equals the
cast of `decorrelatedSampleCov Q Y k`. -/
theorem decorrelatedSampleCovComplex_eq_ofReal (Q : Matrix (Fin L) (Fin L) ℂ)
    (Y : Matrix (Fin N) (Fin L) ℂ) (k : Fin L) :
    decorrelatedSampleCovComplex Q Y k = (decorrelatedSampleCov Q Y k : ℂ) := by
  have hreal :
      decorrelatedSampleCovComplex Q Y k =
        (((1 / (N : ℝ)) * ∑ m : Fin N, ‖(Y.map star * Q) m k‖ ^ 2 : ℝ) : ℂ) := by
    rw [decorrelatedSampleCovComplex_def]
    simp only [Matrix.diag_apply, Matrix.smul_apply, smul_eq_mul]
    rw [quadForm_diag_eq_sum_normSq]
    push_cast
    rfl
  rw [decorrelatedSampleCov_apply, hreal, Complex.ofReal_re]

/-- Every entry $s_{i,k}$ of the decorrelated sample covariance sufficient statistic vector
$\mathbf{s}_i$ is non-negative. -/
theorem decorrelatedSampleCov_nonneg (Q : Matrix (Fin L) (Fin L) ℂ)
    (Y : Matrix (Fin N) (Fin L) ℂ) (k : Fin L) :
    0 ≤ decorrelatedSampleCov Q Y k := by
  have hreal :
      decorrelatedSampleCovComplex Q Y k =
        (((1 / (N : ℝ)) * ∑ m : Fin N, ‖(Y.map star * Q) m k‖ ^ 2 : ℝ) : ℂ) := by
    rw [decorrelatedSampleCovComplex_def]
    simp only [Matrix.diag_apply, Matrix.smul_apply, smul_eq_mul]
    rw [quadForm_diag_eq_sum_normSq]
    push_cast
    rfl
  have hre :
      decorrelatedSampleCov Q Y k =
        (1 / (N : ℝ)) * ∑ m : Fin N, ‖(Y.map star * Q) m k‖ ^ 2 := by
    rw [decorrelatedSampleCov_apply, hreal, Complex.ofReal_re]
  rw [hre]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end VectorizedAndEigenDecomp

end Papers.arxiv_2211_03677
