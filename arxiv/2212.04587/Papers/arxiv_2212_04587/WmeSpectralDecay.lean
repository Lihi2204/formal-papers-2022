module


/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Pilosov, Carlos
   del-Castillo-Negrete, Tian Yu Yen, Troy Butler, Clint Dawson, "Parameter Estimation with
   Maximal Updated Densities", arXiv:2212.04587, https://arxiv.org/abs/2212.04587, DOI:
   https://doi.org/10.1016/j.cma.2023.115906. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2212_04587.WmeConvergence

import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# WME MUD Existence, Sampling Laws, and Spectral Decay (`arXiv:2212.04587`)

Formalization of Corollary 4.1 (`\label{cor:MUD_wme}`, ll. 1022–1028) and Section 4.4
(`\label{ex:spectral-decay}`, ll. 1031–1055) of Michael Pilosov, Carlos del-Castillo-Negrete,
Tian Yu Yen, Troy Butler, and Clint Dawson, *Parameter Estimation with Maximal Updated Densities*
(`arXiv:2212.04587`, `main.tex`). All results in this module rely
only on standard Lean axioms.

## Main declarations

* **WME MUD existence & sampling laws**:
  `Papers.arxiv_2212_04587.cor_mud_wme_existence`,
  `Papers.arxiv_2212_04587.hasLaw_wmeMudPoint`,
  `Papers.arxiv_2212_04587.hasLaw_mul_wmeMudPoint`.
* **Spectral decay and plateau**:
  `Papers.arxiv_2212_04587.wmeAsymptoticCov_eigenvalues₀_pos_of_lt`,
  `Papers.arxiv_2212_04587.wmeAsymptoticCov_le_wmeUpdatedCov_eigenvalues₀`,
  `Papers.arxiv_2212_04587.l2_opNorm_wmeDecayTerm_le`,
  `Papers.arxiv_2212_04587.l2_opNorm_wmeDecayTerm_le_sup'`,
  `Papers.arxiv_2212_04587.wmeUpdatedCov_eigenvalues₀_informed_le`,
  `Papers.arxiv_2212_04587.tendsto_wmeUpdatedCov_eigenvalues₀_uniform`,
  `Papers.arxiv_2212_04587.wme_spectral_decay_five_twenty`,
  `Papers.arxiv_2212_04587.exists_wmeConvergence_five_twenty_witness`.

## Source correspondence

`main.tex`: Corollary 4.1 (`\label{cor:MUD_wme}`, ll. 1022–1028);
Section 4.4 (`\label{ex:spectral-decay}`, ll. 1031–1055).

## Formalization Notes

* **`\label{cor:MUD_wme}`(b), l. 1026 (`arXiv:2212.04587`)**: The prose states that the variance in
  `\lambda^{MUD}` in `m` directions "decreases at a rate proportional to `N_j`, and is inversely
  proportional to the magnitude of the Gaussian noise", citing `\label{eq:wme_pred_cov}`. More
  precisely, the predicted variance `(N_j / σ_j^2) M_j Σ_init M_jᵀ` in `\label{eq:wme_pred_cov}`
  grows proportionally to `N_j / σ_j^2`, while the updated/sampling variance in the `m`
  data-informed directions is `σ_j^2 / N_j` (inversely proportional to `N_j` and proportional to
  `σ_j^2`, so the precision / decay rate scales as `N_j / σ_j^2`).
* **`\label{ex:spectral-decay}`, l. 1045 (`arXiv:2212.04587`)**:
  The figure caption refers to the 5 decaying eigenvalues as corresponding to "the orthogonal
  null-space of the QoI operator"; as clarified in ll. 1050–1053, those 5 eigenvalues correspond to
  the `m = 5` data-informed directions (orthogonal to `ker M`), whereas the 15 uninformed
  directions in `ker M` retain strictly positive asymptotic eigenvalues (`wmeAsymptoticCov` of rank
  `20 - 5 = 15`).
* **`\label{ex:spectral-decay}`, ll. 1044 & 1053 (`arXiv:2212.04587`)**: For a general
  positive-definite initial covariance `Σ_init`, the 15 leading eigenvalues satisfy
  `λ_k(Σ_0) ≤ λ_k(Σ_update(n)) ≤ λ_k(Σ_0) + O(1/n)` and converge to `λ_k(Σ_0) > 0` as `n → ∞`
  (`tendsto_wmeUpdatedCov_eigenvalues₀_uniform`).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_04587

open Filter MeasureTheory Matrix ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators NNReal RealInnerProductSpace Topology

/-! ### 1. WME MUD Existence, Uniqueness, and Sampling Laws -/

section CorollaryWME

private lemma posDef_det_isUnit {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) :
    IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit

private lemma posDef_gram_of_vecMul_injective {m p : ℕ} {M : Matrix (Fin m) (Fin p) ℝ}
    (hM : Function.Injective M.vecMul) {S_init : Matrix (Fin p) (Fin p) ℝ}
    (hS : S_init.PosDef) : (M * S_init * Mᵀ).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS.mul_mul_conjTranspose_same hM

private lemma wmeGain_transpose {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS : S_init.IsHermitian) :
    (S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹)ᵀ = (M * S_init * Mᵀ)⁻¹ * M * S_init := by
  have hS_symm : S_initᵀ = S_init := by simpa using hS.eq
  have hG_symm : (M * S_init * Mᵀ)ᵀ = M * S_init * Mᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hS_symm, Matrix.mul_assoc]
  have hGinv_symm : ((M * S_init * Mᵀ)⁻¹)ᵀ = (M * S_init * Mᵀ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hG_symm]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hGinv_symm,
    hS_symm, ← Matrix.mul_assoc]

private lemma toEuclideanLin_mul_apply {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma wmeDiagScale_mul_inv {m : ℕ} {N : Fin m → ℕ} (hN : ∀ j, 0 < N j)
    {σ : Fin m → ℝ} (hσ : ∀ j, σ j ≠ 0) :
    Matrix.diagonal (fun j ↦ Real.sqrt (N j : ℝ) / σ j) *
        Matrix.diagonal (fun j ↦ σ j / Real.sqrt (N j : ℝ)) = 1 ∧
      Matrix.diagonal (fun j ↦ σ j / Real.sqrt (N j : ℝ)) *
        Matrix.diagonal (fun j ↦ Real.sqrt (N j : ℝ) / σ j) = 1 ∧
      Matrix.diagonal (fun j ↦ σ j / Real.sqrt (N j : ℝ)) *
        Matrix.diagonal (fun j ↦ σ j / Real.sqrt (N j : ℝ)) =
        Matrix.diagonal (fun j ↦ (σ j) ^ 2 / (N j : ℝ)) := by
  have hsqrt : ∀ j : Fin m, Real.sqrt (N j : ℝ) ≠ 0 :=
    fun j ↦ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hN j))).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun j ↦ by field_simp [hσ j, hsqrt j])
  · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun j ↦ by field_simp [hσ j, hsqrt j])
  · rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun j ↦ by
      rw [div_mul_div_comm, ← sq, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)])

private lemma wmeGain_eq {m p : ℕ} {M : Matrix (Fin m) (Fin p) ℝ}
    (hM : Function.Injective M.vecMul) {S_init : Matrix (Fin p) (Fin p) ℝ} (hS : S_init.PosDef)
    {N : Fin m → ℕ} (hN : ∀ j, 0 < N j) {σ : Fin m → ℝ} (hσ : ∀ j, σ j ≠ 0) :
    S_init * (wmeLinearMatrix M N σ)ᵀ * (predCov (wmeLinearMatrix M N σ) S_init)⁻¹ =
      (S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹) *
        Matrix.diagonal (fun j ↦ σ j / Real.sqrt (N j : ℝ)) := by
  obtain ⟨hD₁, _, _⟩ := wmeDiagScale_mul_inv hN hσ
  have hG_inv := Matrix.mul_nonsing_inv _
    (posDef_det_isUnit (posDef_gram_of_vecMul_injective hM hS))
  let D := Matrix.diagonal (fun j ↦ Real.sqrt (N j : ℝ) / σ j)
  let Dinv := Matrix.diagonal (fun j ↦ σ j / Real.sqrt (N j : ℝ))
  let G := M * S_init * Mᵀ
  have hP_inv : (predCov (wmeLinearMatrix M N σ) S_init)⁻¹ = Dinv * G⁻¹ * Dinv := by
    refine Matrix.inv_eq_right_inv ?_
    rw [show predCov (wmeLinearMatrix M N σ) S_init = D * G * D by
      rw [predCov_def, wmeLinearMatrix_def, Matrix.transpose_mul, Matrix.diagonal_transpose]
      simp only [D, G, Matrix.mul_assoc]]
    calc (D * G * D) * (Dinv * G⁻¹ * Dinv)
        = D * G * (D * Dinv) * G⁻¹ * Dinv := by simp only [Matrix.mul_assoc]
      _ = D * (G * G⁻¹) * Dinv := by rw [hD₁, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hG_inv, Matrix.mul_one, hD₁]
  rw [hP_inv, wmeLinearMatrix_def, Matrix.transpose_mul, Matrix.diagonal_transpose]
  calc S_init * (Mᵀ * D) * (Dinv * (M * S_init * Mᵀ)⁻¹ * Dinv)
      = S_init * Mᵀ * (D * Dinv) * (M * S_init * Mᵀ)⁻¹ * Dinv := by simp only [Matrix.mul_assoc]
    _ = (S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹) * Dinv := by rw [hD₁, Matrix.mul_one]

/-- Linear WME MUD existence, uniqueness, data-consistency, and Gaussian posterior
characterization: given linearly independent rows of `M`, positive-definite `S_init`,
positive noise standard deviations `σ`, and initial mean `lam₀`, there exists a threshold
`N_min : Fin m → ℕ` (`0 < N_min j`) above which predictability holds, the updated measure is a
data-consistent pullback probability measure for `N(0, I_m)` equal to
`multivariateGaussian (wmeMudPoint ...) (wmeUpdatedCov ...)`, and `wmeMudPoint` is the unique MUD
point satisfying `wmeMap ... (wmeMudPoint ...) = 0`. -/
theorem cor_mud_wme_existence {m p : ℕ} {M : Matrix (Fin m) (Fin p) ℝ}
    (hM : Function.Injective M.vecMul) {S_init : Matrix (Fin p) (Fin p) ℝ}
    (hS : S_init.PosDef) {σ : Fin m → ℝ} (hσ : ∀ j, 0 < σ j)
    (lam₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ N_min : Fin m → ℕ, (∀ j, 0 < N_min j) ∧
      ∀ N : Fin m → ℕ, (∀ j, N_min j ≤ N j) → ∀ d : ∀ j : Fin m, Fin (N j) → ℝ,
        (predCov (wmeLinearMatrix M N σ) S_init - 1).PosDef ∧
        IsPredictable (multivariateGaussianPDF 0 1)
          (multivariateGaussianPDF (qoiAffine (wmeLinearMatrix M N σ) (wmeBiasVec N σ d) lam₀)
            (predCov (wmeLinearMatrix M N σ) S_init)) volume ∧
        IsDataConsistentPullback
          (wmeMap (fun j lam ↦ M.toEuclideanLin lam j) N σ d) (multivariateGaussian 0 1)
          (dciUpdatedMeasure volume (wmeMap (fun j lam ↦ M.toEuclideanLin lam j) N σ d)
            (multivariateGaussianPDF lam₀ S_init) (multivariateGaussianPDF 0 1)
            (multivariateGaussianPDF (qoiAffine (wmeLinearMatrix M N σ) (wmeBiasVec N σ d) lam₀)
              (predCov (wmeLinearMatrix M N σ) S_init))) ∧
        IsProbabilityMeasure
          (dciUpdatedMeasure volume (wmeMap (fun j lam ↦ M.toEuclideanLin lam j) N σ d)
            (multivariateGaussianPDF lam₀ S_init) (multivariateGaussianPDF 0 1)
            (multivariateGaussianPDF (qoiAffine (wmeLinearMatrix M N σ) (wmeBiasVec N σ d) lam₀)
              (predCov (wmeLinearMatrix M N σ) S_init))) ∧
        IsUniqueMudPointReal
          (fun lam ↦ (dciUpdatedDensity (wmeMap (fun j lam ↦ M.toEuclideanLin lam j) N σ d)
            (multivariateGaussianPDF lam₀ S_init) (multivariateGaussianPDF 0 1)
            (multivariateGaussianPDF (qoiAffine (wmeLinearMatrix M N σ) (wmeBiasVec N σ d) lam₀)
              (predCov (wmeLinearMatrix M N σ) S_init)) lam).toReal)
          (wmeMudPoint M lam₀ S_init N σ d) ∧
        (∀ lam', IsMudPoint
          (dciUpdatedDensity (wmeMap (fun j lam ↦ M.toEuclideanLin lam j) N σ d)
            (multivariateGaussianPDF lam₀ S_init) (multivariateGaussianPDF 0 1)
            (multivariateGaussianPDF (qoiAffine (wmeLinearMatrix M N σ) (wmeBiasVec N σ d) lam₀)
              (predCov (wmeLinearMatrix M N σ) S_init))) lam' ↔
          lam' = wmeMudPoint M lam₀ S_init N σ d) ∧
        wmeMap (fun j lam ↦ M.toEuclideanLin lam j) N σ d
          (wmeMudPoint M lam₀ S_init N σ d) = 0 ∧
        dciUpdatedMeasure volume (wmeMap (fun j lam ↦ M.toEuclideanLin lam j) N σ d)
          (multivariateGaussianPDF lam₀ S_init) (multivariateGaussianPDF 0 1)
          (multivariateGaussianPDF (qoiAffine (wmeLinearMatrix M N σ) (wmeBiasVec N σ d) lam₀)
            (predCov (wmeLinearMatrix M N σ) S_init)) =
          multivariateGaussian (wmeMudPoint M lam₀ S_init N σ d)
            (wmeUpdatedCov M S_init N σ) := by
  obtain ⟨N_min, hN_min, hspec⟩ := exists_wme_sampleCount_posDef_sub_one hM hS hσ
  refine ⟨N_min, hN_min, fun N hN d ↦ ?_⟩
  have hN_pos : ∀ j, 0 < N j := fun j ↦ lt_of_lt_of_le (hN_min j) (hN j)
  have hσ_ne : ∀ j, σ j ≠ 0 := fun j ↦ (hσ j).ne'
  obtain ⟨hpred_mat, hsub_mat, _, _⟩ := hspec N hN
  have hpred : (predCov (wmeLinearMatrix M N σ) S_init).PosDef := by
    simpa [predCov_def] using hpred_mat
  have hsub : (predCov (wmeLinearMatrix M N σ) S_init - 1).PosDef := by
    simpa [predCov_def] using hsub_mat
  have hpredict := isPredictable_multivariateGaussianPDF_of_posDef_sub 0
    (qoiAffine (wmeLinearMatrix M N σ) (wmeBiasVec N σ d) lam₀) Matrix.PosDef.one hpred hsub
  have hrank : (wmeLinearMatrix M N σ).rank = m := by
    simpa using (Matrix.rank_eq_card_iff_vecMul_injective (wmeLinearMatrix M N σ)).mpr
      (wmeLinearMatrix_vecMul_injective hM hN_pos hσ_ne)
  obtain ⟨hdc, hprob, huniq, hmud, hqoi, hmeas, _⟩ :=
    mud_existence_uniqueness_of_isPredictable hrank (wmeBiasVec N σ d) lam₀ hS 0
      Matrix.PosDef.one hpredict
  have hQ_eq := wmeMap_eq_qoiAffine M N σ d
  have hmud_eq : wmeMudPoint M lam₀ S_init N σ d =
      mudPoint (wmeLinearMatrix M N σ) (wmeBiasVec N σ d) lam₀ S_init 0 :=
    congrFun (wmeMudPoint_def M lam₀ S_init N σ) d
  have hQ_eval : wmeMap (fun j lam ↦ M.toEuclideanLin lam j) N σ d lam₀ =
      qoiAffine (wmeLinearMatrix M N σ) (wmeBiasVec N σ d) lam₀ := congrFun hQ_eq lam₀
  rw [← hQ_eq] at hdc hprob huniq hmud hqoi hmeas
  rw [hQ_eval] at hdc hprob huniq hmud hmeas
  rw [← hmud_eq] at huniq hmud hqoi hmeas
  rw [← wmeUpdatedCov_def] at hmeas
  exact ⟨hsub, hpredict, hdc, hprob, huniq, hmud, hqoi, hmeas⟩

private lemma wmeMudPoint_eq_affine_wmeMap {m p : ℕ} {M : Matrix (Fin m) (Fin p) ℝ}
    (hM : Function.Injective M.vecMul) (lam₀ lam_true : EuclideanSpace ℝ (Fin p))
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS : S_init.PosDef)
    {N : Fin m → ℕ} (hN : ∀ j, 0 < N j) {σ : Fin m → ℝ} (hσ : ∀ j, σ j ≠ 0)
    (d : ∀ j : Fin m, Fin (N j) → ℝ) :
    wmeMudPoint M lam₀ S_init N σ d =
      (-(S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹ *
          Matrix.diagonal (fun j ↦ σ j / Real.sqrt (N j : ℝ)))).toEuclideanLin
          (wmeMap (fun j lam ↦ M.toEuclideanLin lam j) N σ d lam_true) +
        (lam₀ + (S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹).toEuclideanLin
          (M.toEuclideanLin (lam_true - lam₀))) := by
  let A := wmeLinearMatrix M N σ; let K := S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹
  let D := Matrix.diagonal (fun j ↦ Real.sqrt (N j : ℝ) / σ j)
  let Dinv := Matrix.diagonal (fun j ↦ σ j / Real.sqrt (N j : ℝ))
  obtain ⟨_, hD₂, _⟩ := wmeDiagScale_mul_inv hN hσ
  have hwme : -wmeBiasVec N σ d =
      A.toEuclideanLin lam_true - wmeMap (fun j lam ↦ M.toEuclideanLin lam j) N σ d lam_true := by
    rw [wmeMap_linear_eq M N σ d lam_true]; abel
  have hKA : (K * Dinv).toEuclideanLin (A.toEuclideanLin (lam_true - lam₀)) =
      K.toEuclideanLin (M.toEuclideanLin (lam_true - lam₀)) := by
    have hmat : (K * Dinv) * A = K * M := by
      dsimp only [A]; rw [wmeLinearMatrix_def]
      calc (K * Dinv) * (D * M) = K * (Dinv * D) * M := by simp only [Matrix.mul_assoc]
        _ = K * M := by rw [hD₂, Matrix.mul_one]
    rw [← toEuclideanLin_mul_apply, hmat, toEuclideanLin_mul_apply]
  rw [wmeMudPoint_apply, wmeGain_eq hM hS hN hσ, hwme,
    show A.toEuclideanLin lam_true -
        wmeMap (fun j lam ↦ M.toEuclideanLin lam j) N σ d lam_true - A.toEuclideanLin lam₀ =
      A.toEuclideanLin (lam_true - lam₀) -
        wmeMap (fun j lam ↦ M.toEuclideanLin lam j) N σ d lam_true by rw [map_sub]; abel,
    map_sub, hKA, show (-(K * Dinv)).toEuclideanLin
      (wmeMap (fun j lam ↦ M.toEuclideanLin lam j) N σ d lam_true) =
      -((K * Dinv).toEuclideanLin
        (wmeMap (fun j lam ↦ M.toEuclideanLin lam j) N σ d lam_true)) by
      rw [Matrix.toEuclideanLin, map_neg, LinearMap.neg_apply]]
  abel

/-- Parameter-space sampling law of `wmeMudPoint`: under additive
independent `N(0, σ_j^2)` measurement errors `d_{j,i} = M_j(lam_true) + ξ_{j,i}`, `wmeMudPoint`
has multivariate Gaussian law with mean `lam₀ + S_init Mᵀ (M S_init Mᵀ)⁻¹ M (lam_true - lam₀)`
and covariance `wmeDecayTerm M S_init N σ`. -/
theorem hasLaw_wmeMudPoint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m p : ℕ} {M : Matrix (Fin m) (Fin p) ℝ} (hM : Function.Injective M.vecMul)
    (lam₀ lam_true : EuclideanSpace ℝ (Fin p))
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS : S_init.PosDef)
    (N : Fin m → ℕ) (hN : ∀ j, 0 < N j) (σ : Fin m → ℝ) (hσ : ∀ j, 0 < σ j)
    (ξ : (j : Fin m) × Fin (N j) → Ω → ℝ) (hindep : iIndepFun ξ P)
    (hξ : ∀ j i, HasLaw (ξ ⟨j, i⟩) (gaussianReal 0 ⟨(σ j) ^ 2, sq_nonneg (σ j)⟩) P) :
    HasLaw (fun ω ↦ wmeMudPoint M lam₀ S_init N σ
        (fun j i ↦ M.toEuclideanLin lam_true j + ξ ⟨j, i⟩ ω))
      (multivariateGaussian
        (lam₀ + (S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹).toEuclideanLin
          (M.toEuclideanLin (lam_true - lam₀)))
        (wmeDecayTerm M S_init N σ)) P := by
  have hσ_ne : ∀ j, σ j ≠ 0 := fun j ↦ (hσ j).ne'
  let Dinv : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun j ↦ σ j / Real.sqrt (N j : ℝ))
  let K : Matrix (Fin p) (Fin m) ℝ := S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹
  let L : Matrix (Fin p) (Fin m) ℝ := -(K * Dinv)
  let c : EuclideanSpace ℝ (Fin p) := lam₀ + K.toEuclideanLin (M.toEuclideanLin (lam_true - lam₀))
  have hcov : L * (1 : Matrix (Fin m) (Fin m) ℝ) * Lᵀ = wmeDecayTerm M S_init N σ := by
    obtain ⟨_, _, hDinv_sq⟩ := wmeDiagScale_mul_inv hN hσ_ne
    dsimp only [L]
    rw [Matrix.mul_one, Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg, neg_neg,
      Matrix.transpose_mul, wmeGain_transpose M hS.isHermitian]
    dsimp only [Dinv]; rw [Matrix.diagonal_transpose]
    calc K * Dinv * (Dinv * ((M * S_init * Mᵀ)⁻¹ * M * S_init))
        = K * (Dinv * Dinv) * ((M * S_init * Mᵀ)⁻¹ * M * S_init) := by simp only [Matrix.mul_assoc]
      _ = wmeDecayTerm M S_init N σ := by rw [hDinv_sq, wmeDecayTerm_def]
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin m)) Matrix.PosSemidef.one L c
  simp only [map_zero, zero_add, hcov] at hmap
  have hwme := hasLaw_wmeMap (fun j lam ↦ M.toEuclideanLin lam j) N hN σ hσ lam_true ξ hindep hξ
  have haff : HasLaw (fun ω ↦ L.toEuclideanLin
      (wmeMap (fun j lam ↦ M.toEuclideanLin lam j) N σ
        (fun j i ↦ M.toEuclideanLin lam_true j + ξ ⟨j, i⟩ ω) lam_true) + c)
      (multivariateGaussian c (wmeDecayTerm M S_init N σ)) P := by
    simpa only [Function.comp_def] using (HasLaw.mk (by fun_prop) hmap).comp hwme
  refine haff.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only [L, c, K, Dinv]
  exact wmeMudPoint_eq_affine_wmeMap hM lam₀ lam_true hS hN hσ_ne
    (fun j i ↦ M.toEuclideanLin lam_true j + ξ ⟨j, i⟩ ω)

/-- Measurement-space sampling law of `M(wmeMudPoint)`: under additive
independent `N(0, σ_j^2)` measurement errors `d_{j,i} = M_j(lam_true) + ξ_{j,i}`, the pushforward
`M(λ_MUD)` has unbiased multivariate Gaussian law centered at `M(lam_true)` with diagonal
covariance `diag(σ_j^2 / N_j)`. -/
theorem hasLaw_mul_wmeMudPoint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m p : ℕ} {M : Matrix (Fin m) (Fin p) ℝ} (hM : Function.Injective M.vecMul)
    (lam₀ lam_true : EuclideanSpace ℝ (Fin p))
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS : S_init.PosDef)
    (N : Fin m → ℕ) (hN : ∀ j, 0 < N j) (σ : Fin m → ℝ) (hσ : ∀ j, 0 < σ j)
    (ξ : (j : Fin m) × Fin (N j) → Ω → ℝ) (hindep : iIndepFun ξ P)
    (hξ : ∀ j i, HasLaw (ξ ⟨j, i⟩) (gaussianReal 0 ⟨(σ j) ^ 2, sq_nonneg (σ j)⟩) P) :
    HasLaw (fun ω ↦ M.toEuclideanLin (wmeMudPoint M lam₀ S_init N σ
        (fun j i ↦ M.toEuclideanLin lam_true j + ξ ⟨j, i⟩ ω)))
      (multivariateGaussian (M.toEuclideanLin lam_true)
        (Matrix.diagonal fun j ↦ (σ j) ^ 2 / (N j : ℝ))) P := by
  have hmud := hasLaw_wmeMudPoint hM lam₀ lam_true hS N hN σ hσ ξ hindep hξ
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (lam₀ + (S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹).toEuclideanLin
      (M.toEuclideanLin (lam_true - lam₀)))
    (posSemidef_wmeDecayTerm M hS.isHermitian N σ) M 0
  have hmean : M.toEuclideanLin
      (lam₀ + (S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹).toEuclideanLin
        (M.toEuclideanLin (lam_true - lam₀))) + 0 = M.toEuclideanLin lam_true := by
    have hG_inv := Matrix.mul_nonsing_inv _
      (posDef_det_isUnit (posDef_gram_of_vecMul_injective hM hS))
    rw [add_zero, map_add]
    have hmat : M * (S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹) * M = M := by
      calc M * (S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹) * M
          = ((M * S_init * Mᵀ) * (M * S_init * Mᵀ)⁻¹) * M := by simp only [Matrix.mul_assoc]
        _ = M := by rw [hG_inv, Matrix.one_mul]
    rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, hmat, map_sub]; abel
  rw [hmean, mul_wmeDecayTerm_mul_transpose hM hS N σ] at hmap
  have haff : HasLaw (fun ω ↦ M.toEuclideanLin (wmeMudPoint M lam₀ S_init N σ
      (fun j i ↦ M.toEuclideanLin lam_true j + ξ ⟨j, i⟩ ω)) + 0)
      (multivariateGaussian (M.toEuclideanLin lam_true)
        (Matrix.diagonal fun j ↦ (σ j) ^ 2 / (N j : ℝ))) P := by
    simpa only [Function.comp_def] using (HasLaw.mk (by fun_prop) hmap).comp hmud
  simpa only [add_zero] using haff

end CorollaryWME

/-! ### 2. Spectral Plateau and Decay of the Updated Covariance -/

section SpectralDecay

open scoped Matrix.Norms.L2Operator

private lemma eigenvalues₀_congr {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) (k : Fin (Fintype.card (Fin p))) :
    hA.eigenvalues₀ k = hB.eigenvalues₀ k := by subst h; rfl

/-- Strict positivity of the `p - m` leading sorted eigenvalues of `wmeAsymptoticCov M S_init`,
corresponding to the data-uninformed directions `ker M`. -/
theorem wmeAsymptoticCov_eigenvalues₀_pos_of_lt {m p : ℕ} {M : Matrix (Fin m) (Fin p) ℝ}
    (hM : Function.Injective M.vecMul) {S_init : Matrix (Fin p) (Fin p) ℝ} (hS : S_init.PosDef)
    (k : Fin (Fintype.card (Fin p))) (hk : (k : ℕ) < p - m) :
    0 < (posSemidef_wmeAsymptoticCov hM hS).isHermitian.eigenvalues₀ k := by
  have hS₀ := posSemidef_wmeAsymptoticCov hM hS
  by_contra hnot
  have hzero : hS₀.isHermitian.eigenvalues₀ k = 0 :=
    le_antisymm (not_lt.mp hnot) (hS₀.eigenvalues₀_nonneg k)
  have hrank : (wmeAsymptoticCov M S_init).rank ≤ (k : ℕ) :=
    (hS₀.rank_le_iff_eigenvalues₀_eq_zero (k : ℕ)).mpr fun j hj ↦
      le_antisymm ((hS₀.isHermitian.eigenvalues₀_antitone hj).trans hzero.le)
        (hS₀.eigenvalues₀_nonneg j)
  rw [rank_wmeAsymptoticCov hM hS] at hrank; omega

/-- Weyl monotonicity lower bound: every sorted eigenvalue of `wmeUpdatedCov M S_init N σ` is at
least the corresponding sorted eigenvalue of `wmeAsymptoticCov M S_init`. -/
theorem wmeAsymptoticCov_le_wmeUpdatedCov_eigenvalues₀ {m p : ℕ} {M : Matrix (Fin m) (Fin p) ℝ}
    (hM : Function.Injective M.vecMul) {S_init : Matrix (Fin p) (Fin p) ℝ} (hS : S_init.PosDef)
    {N : Fin m → ℕ} (hN : ∀ j, 0 < N j) {σ : Fin m → ℝ} (hσ : ∀ j, σ j ≠ 0)
    (k : Fin (Fintype.card (Fin p))) :
    (posSemidef_wmeAsymptoticCov hM hS).isHermitian.eigenvalues₀ k ≤
      (isHermitian_wmeUpdatedCov M hS.isHermitian N σ).eigenvalues₀ k := by
  have hS₀ := posSemidef_wmeAsymptoticCov hM hS
  have hD := posSemidef_wmeDecayTerm M hS.isHermitian N σ
  have hUpd := isHermitian_wmeUpdatedCov M hS.isHermitian N σ
  let lastIdx : Fin (Fintype.card (Fin p)) := ⟨Fintype.card (Fin p) - 1, Nat.sub_lt k.pos one_pos⟩
  have hidx : (k : ℕ) + Fintype.card (Fin p) ≤ (k : ℕ) + (lastIdx : ℕ) + 1 := by
    dsimp [lastIdx]; omega
  have hweyl := hS₀.isHermitian.le_eigenvalues₀_add hD.isHermitian hidx
  have hcongr := eigenvalues₀_congr (hS₀.isHermitian.add hD.isHermitian) hUpd
    (wmeUpdatedCov_eq_add hM hS hN hσ).symm k
  linarith [hD.eigenvalues₀_nonneg lastIdx]

/-- Euclidean operator norm bound on `wmeDecayTerm`:
`‖wmeDecayTerm M S_init N σ‖ ≤ ‖S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹‖ ^ 2 * ‖fun j ↦ σ_j^2 / N_j‖`. -/
theorem l2_opNorm_wmeDecayTerm_le {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS : S_init.IsHermitian)
    (N : Fin m → ℕ) (σ : Fin m → ℝ) :
    ‖wmeDecayTerm M S_init N σ‖ ≤
      ‖S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹‖ ^ 2 * ‖fun j : Fin m ↦ (σ j) ^ 2 / (N j : ℝ)‖ := by
  let K := S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹
  have hKT_norm : ‖Kᵀ‖ = ‖K‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose K
  rw [wmeDecayTerm_def, ← wmeGain_transpose M hS]
  calc ‖K * Matrix.diagonal (fun j ↦ (σ j) ^ 2 / (N j : ℝ)) * Kᵀ‖
      ≤ ‖K * Matrix.diagonal (fun j ↦ (σ j) ^ 2 / (N j : ℝ))‖ * ‖Kᵀ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖K‖ * ‖Matrix.diagonal (fun j ↦ (σ j) ^ 2 / (N j : ℝ))‖) * ‖Kᵀ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = ‖K‖ ^ 2 * ‖fun j : Fin m ↦ (σ j) ^ 2 / (N j : ℝ)‖ := by
        rw [hKT_norm, Matrix.l2_opNorm_diagonal]; ring

/-- Nonempty-measurement (`0 < m`) form of `l2_opNorm_wmeDecayTerm_le` using `Finset.univ.sup'`. -/
theorem l2_opNorm_wmeDecayTerm_le_sup' {m p : ℕ} (hm : 0 < m) (M : Matrix (Fin m) (Fin p) ℝ)
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS : S_init.IsHermitian)
    (N : Fin m → ℕ) (σ : Fin m → ℝ) :
    ‖wmeDecayTerm M S_init N σ‖ ≤
      ‖S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹‖ ^ 2 *
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
          (fun j ↦ (σ j) ^ 2 / (N j : ℝ)) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  have hsup_nonneg : 0 ≤ Finset.univ.sup' hne (fun j ↦ (σ j) ^ 2 / (N j : ℝ)) :=
    le_trans (by positivity) (Finset.le_sup' (fun j : Fin m ↦ (σ j) ^ 2 / (N j : ℝ))
      (Finset.mem_univ ⟨0, hm⟩))
  refine (l2_opNorm_wmeDecayTerm_le M hS N σ).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  refine (pi_norm_le_iff_of_nonneg hsup_nonneg).mpr fun j ↦ ?_
  rw [Real.norm_of_nonneg (by positivity)]
  exact Finset.le_sup' (fun j : Fin m ↦ (σ j) ^ 2 / (N j : ℝ)) (Finset.mem_univ j)

/-- Informed-direction eigenvalue bound: for `p - m ≤ (k : ℕ)`, the `k`-th sorted eigenvalue of
`wmeUpdatedCov M S_init N σ` is strictly positive and bounded above by `‖wmeDecayTerm M S_init N σ‖`
(hence by `‖S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹‖ ^ 2 * ‖fun j ↦ σ_j^2 / N_j‖`). -/
theorem wmeUpdatedCov_eigenvalues₀_informed_le {m p : ℕ} {M : Matrix (Fin m) (Fin p) ℝ}
    (hM : Function.Injective M.vecMul) {S_init : Matrix (Fin p) (Fin p) ℝ} (hS : S_init.PosDef)
    {N : Fin m → ℕ} (hN : ∀ j, 0 < N j) {σ : Fin m → ℝ} (hσ : ∀ j, σ j ≠ 0)
    (k : Fin (Fintype.card (Fin p))) (hk : p - m ≤ (k : ℕ)) :
    0 < (isHermitian_wmeUpdatedCov M hS.isHermitian N σ).eigenvalues₀ k ∧
      (isHermitian_wmeUpdatedCov M hS.isHermitian N σ).eigenvalues₀ k ≤
        ‖wmeDecayTerm M S_init N σ‖ ∧
      (isHermitian_wmeUpdatedCov M hS.isHermitian N σ).eigenvalues₀ k ≤
        ‖S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹‖ ^ 2 *
          ‖fun j : Fin m ↦ (σ j) ^ 2 / (N j : ℝ)‖ := by
  have hpos : 0 < (isHermitian_wmeUpdatedCov M hS.isHermitian N σ).eigenvalues₀ k := by
    simpa only [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq] using
      (posDef_wmeUpdatedCov hM hS hN hσ).eigenvalues_pos
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p))) k)
  have hS₀ := posSemidef_wmeAsymptoticCov hM hS
  have hweyl := (isHermitian_wmeUpdatedCov M hS.isHermitian N σ).abs_eigenvalues₀_sub_le_norm
    hS₀.isHermitian k
  rw [hS₀.eigenvalues₀_eq_zero_of_rank_le (rank_wmeAsymptoticCov hM hS).le k hk, sub_zero,
    abs_of_pos hpos, show wmeUpdatedCov M S_init N σ - wmeAsymptoticCov M S_init =
      wmeDecayTerm M S_init N σ by rw [wmeUpdatedCov_eq_add hM hS hN hσ, add_sub_cancel_left]]
    at hweyl
  exact ⟨hpos, hweyl, hweyl.trans (l2_opNorm_wmeDecayTerm_le M hS.isHermitian N σ)⟩

private lemma l2_opNorm_wmeDecayTerm_uniform_le {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS : S_init.IsHermitian) (n : ℕ) (σ : Fin m → ℝ) :
    ‖wmeDecayTerm M S_init (fun _ ↦ n) σ‖ ≤
      (‖S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹‖ ^ 2 * ‖σ‖ ^ 2) / (n : ℝ) := by
  have hpi : ‖fun j : Fin m ↦ (σ j) ^ 2 / (n : ℝ)‖ ≤ ‖σ‖ ^ 2 / (n : ℝ) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
    rw [Real.norm_of_nonneg (by positivity), ← sq_abs (σ j)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm σ j) 2) (Nat.cast_nonneg _)
  calc ‖wmeDecayTerm M S_init (fun _ ↦ n) σ‖
      ≤ ‖S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹‖ ^ 2 * ‖fun j : Fin m ↦ (σ j) ^ 2 / (n : ℝ)‖ :=
        l2_opNorm_wmeDecayTerm_le M hS (fun _ ↦ n) σ
    _ ≤ ‖S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹‖ ^ 2 * (‖σ‖ ^ 2 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hpi (sq_nonneg _)
    _ = (‖S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹‖ ^ 2 * ‖σ‖ ^ 2) / (n : ℝ) := by ring

/-- Uniform-sample spectral plateau and `O(1/n)` decay: for uniform
sample counts `n ↦ (fun _ ↦ n)`:
- for `(k : ℕ) < p - m`, the `k`-th sorted eigenvalue stays bounded below by
  `λ_k(wmeAsymptoticCov M S_init) > 0`, satisfies `0 ≤ λ_k(n) - λ_k(wmeAsymptoticCov) ≤ C / n`
  for `0 < n`, and converges to `λ_k(wmeAsymptoticCov)` as `n → ∞`;
- for `p - m ≤ (k : ℕ)`, the `k`-th sorted eigenvalue satisfies `0 < λ_k(n) ≤ C / n` for `0 < n`
  and converges to `0` as `n → ∞`. -/
theorem tendsto_wmeUpdatedCov_eigenvalues₀_uniform {m p : ℕ} {M : Matrix (Fin m) (Fin p) ℝ}
    (hM : Function.Injective M.vecMul) {S_init : Matrix (Fin p) (Fin p) ℝ} (hS : S_init.PosDef)
    {σ : Fin m → ℝ} (hσ : ∀ j, σ j ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ k : Fin (Fintype.card (Fin p)), (k : ℕ) < p - m →
        0 < (posSemidef_wmeAsymptoticCov hM hS).isHermitian.eigenvalues₀ k ∧
        (∀ n : ℕ, 0 < n →
          (posSemidef_wmeAsymptoticCov hM hS).isHermitian.eigenvalues₀ k ≤
            (isHermitian_wmeUpdatedCov M hS.isHermitian (fun _ ↦ n) σ).eigenvalues₀ k ∧
          (isHermitian_wmeUpdatedCov M hS.isHermitian (fun _ ↦ n) σ).eigenvalues₀ k -
            (posSemidef_wmeAsymptoticCov hM hS).isHermitian.eigenvalues₀ k ≤ C / (n : ℝ)) ∧
        Tendsto (fun n : ℕ ↦
            (isHermitian_wmeUpdatedCov M hS.isHermitian (fun _ ↦ n) σ).eigenvalues₀ k)
          atTop (𝓝 ((posSemidef_wmeAsymptoticCov hM hS).isHermitian.eigenvalues₀ k))) ∧
      (∀ k : Fin (Fintype.card (Fin p)), p - m ≤ (k : ℕ) →
        (∀ n : ℕ, 0 < n →
          0 < (isHermitian_wmeUpdatedCov M hS.isHermitian (fun _ ↦ n) σ).eigenvalues₀ k ∧
          (isHermitian_wmeUpdatedCov M hS.isHermitian (fun _ ↦ n) σ).eigenvalues₀ k ≤
            C / (n : ℝ)) ∧
        Tendsto (fun n : ℕ ↦
            (isHermitian_wmeUpdatedCov M hS.isHermitian (fun _ ↦ n) σ).eigenvalues₀ k)
          atTop (𝓝 0)) := by
  let C : ℝ := ‖S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹‖ ^ 2 * ‖σ‖ ^ 2
  have hrate_all : ∀ k : Fin (Fintype.card (Fin p)), ∀ n : ℕ, 0 < n →
      (posSemidef_wmeAsymptoticCov hM hS).isHermitian.eigenvalues₀ k ≤
        (isHermitian_wmeUpdatedCov M hS.isHermitian (fun _ ↦ n) σ).eigenvalues₀ k ∧
      (isHermitian_wmeUpdatedCov M hS.isHermitian (fun _ ↦ n) σ).eigenvalues₀ k -
        (posSemidef_wmeAsymptoticCov hM hS).isHermitian.eigenvalues₀ k ≤ C / (n : ℝ) := by
    intro k n hn
    have hN : ∀ _ : Fin m, 0 < n := fun _ ↦ hn
    have hlow := wmeAsymptoticCov_le_wmeUpdatedCov_eigenvalues₀ hM hS hN hσ k
    have hweyl :=
      (isHermitian_wmeUpdatedCov M hS.isHermitian (fun _ ↦ n) σ).abs_eigenvalues₀_sub_le_norm
        (posSemidef_wmeAsymptoticCov hM hS).isHermitian k
    rw [abs_of_nonneg (sub_nonneg.mpr hlow),
      show wmeUpdatedCov M S_init (fun _ ↦ n) σ - wmeAsymptoticCov M S_init =
        wmeDecayTerm M S_init (fun _ ↦ n) σ by
      rw [wmeUpdatedCov_eq_add hM hS hN hσ, add_sub_cancel_left]] at hweyl
    exact ⟨hlow, hweyl.trans (l2_opNorm_wmeDecayTerm_uniform_le M hS.isHermitian n σ)⟩
  have hlim_zero : Tendsto (fun n : ℕ ↦ C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨C, by positivity, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hlim_add : Tendsto
        (fun n : ℕ ↦
          (posSemidef_wmeAsymptoticCov hM hS).isHermitian.eigenvalues₀ k + C / (n : ℝ))
        atTop (𝓝 ((posSemidef_wmeAsymptoticCov hM hS).isHermitian.eigenvalues₀ k + 0)) :=
      tendsto_const_nhds.add hlim_zero
    rw [add_zero] at hlim_add
    refine ⟨wmeAsymptoticCov_eigenvalues₀_pos_of_lt hM hS k hk, fun n hn ↦ hrate_all k n hn,
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_add ?_ ?_⟩
    · filter_upwards [eventually_ge_atTop 1] with n hn; exact (hrate_all k n hn).1
    · filter_upwards [eventually_ge_atTop 1] with n hn; linarith [(hrate_all k n hn).2]
  · refine ⟨fun n hn ↦ ?_,
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_zero ?_ ?_⟩
    · have hinf := wmeUpdatedCov_eigenvalues₀_informed_le hM hS (fun _ ↦ hn) hσ k hk
      exact ⟨hinf.1, hinf.2.1.trans (l2_opNorm_wmeDecayTerm_uniform_le M hS.isHermitian n σ)⟩
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact (wmeUpdatedCov_eigenvalues₀_informed_le hM hS (fun _ ↦ hn) hσ k hk).1.le
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact (wmeUpdatedCov_eigenvalues₀_informed_le hM hS (fun _ ↦ hn) hσ k hk).2.1.trans
        (l2_opNorm_wmeDecayTerm_uniform_le M hS.isHermitian n σ)

/-- Concrete `m = 5`, `p = 20`, `σ = fun _ ↦ 0.1` instantiation:
for any full-row-rank `M : Matrix (Fin 5) (Fin 20) ℝ` and any positive-definite
`S_init : Matrix (Fin 20) (Fin 20) ℝ`, the `15` leading sorted eigenvalues stay bounded below by
`λ_k(wmeAsymptoticCov M S_init) > 0` and converge to it at rate `O(1/n)`, while the `5` smallest
sorted eigenvalues decay to `0` at rate `C / n`. -/
theorem wme_spectral_decay_five_twenty {M : Matrix (Fin 5) (Fin 20) ℝ} (hM : M.rank = 5)
    {S_init : Matrix (Fin 20) (Fin 20) ℝ} (hS : S_init.PosDef) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ k : Fin (Fintype.card (Fin 20)), (k : ℕ) < 15 →
        0 < (posSemidef_wmeAsymptoticCov_of_rank_eq hM hS).isHermitian.eigenvalues₀ k ∧
        (∀ n : ℕ, 0 < n →
          (posSemidef_wmeAsymptoticCov_of_rank_eq hM hS).isHermitian.eigenvalues₀ k ≤
            (isHermitian_wmeUpdatedCov M hS.isHermitian (fun _ ↦ n)
              (fun _ ↦ 0.1)).eigenvalues₀ k ∧
          (isHermitian_wmeUpdatedCov M hS.isHermitian (fun _ ↦ n)
              (fun _ ↦ 0.1)).eigenvalues₀ k -
            (posSemidef_wmeAsymptoticCov_of_rank_eq hM hS).isHermitian.eigenvalues₀ k ≤
            C / (n : ℝ)) ∧
        Tendsto (fun n : ℕ ↦
            (isHermitian_wmeUpdatedCov M hS.isHermitian (fun _ ↦ n)
              (fun _ ↦ 0.1)).eigenvalues₀ k)
          atTop (𝓝 ((posSemidef_wmeAsymptoticCov_of_rank_eq hM hS).isHermitian.eigenvalues₀ k))) ∧
      (∀ k : Fin (Fintype.card (Fin 20)), 15 ≤ (k : ℕ) →
        (∀ n : ℕ, 0 < n →
          0 < (isHermitian_wmeUpdatedCov M hS.isHermitian (fun _ ↦ n)
              (fun _ ↦ 0.1)).eigenvalues₀ k ∧
          (isHermitian_wmeUpdatedCov M hS.isHermitian (fun _ ↦ n)
              (fun _ ↦ 0.1)).eigenvalues₀ k ≤
            C / (n : ℝ)) ∧
        Tendsto (fun n : ℕ ↦
            (isHermitian_wmeUpdatedCov M hS.isHermitian (fun _ ↦ n)
              (fun _ ↦ 0.1)).eigenvalues₀ k)
          atTop (𝓝 0)) := by
  have hMinj : Function.Injective M.vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective M).mp (by simpa using hM)
  have hσ : ∀ _ : Fin 5, (0.1 : ℝ) ≠ 0 := fun _ ↦ by norm_num
  simpa using tendsto_wmeUpdatedCov_eigenvalues₀_uniform hMinj hS hσ

end SpectralDecay

/-! ### 3. Intended-Domain Non-Vacuity Witness -/

section Witnesses

open scoped Matrix.Norms.L2Operator

/-- Concrete `m = 5, p = 20` non-vacuity witness: taking the coordinate projection matrix
`M_{i,j} = δ_{i,j}` on
`ℝ^{20} → ℝ^5`, `S_init = I_{20}`, and `σ = 0.1`, all hypotheses are satisfied, the `15` leading
eigenvalues remain strictly positive, and the `5` smallest eigenvalues decay as `O(1/n)`. -/
theorem exists_wmeConvergence_five_twenty_witness :
    ∃ (M : Matrix (Fin 5) (Fin 20) ℝ) (S_init : Matrix (Fin 20) (Fin 20) ℝ)
      (hM : M.rank = 5), S_init.PosDef ∧
      ∃ C : ℝ, 0 ≤ C ∧
        (∀ k : Fin (Fintype.card (Fin 20)), (k : ℕ) < 15 →
          0 < (posSemidef_wmeAsymptoticCov_of_rank_eq hM Matrix.PosDef.one).isHermitian.eigenvalues₀
            k) ∧
        (∀ k : Fin (Fintype.card (Fin 20)), 15 ≤ (k : ℕ) → ∀ n : ℕ, 0 < n →
          (isHermitian_wmeUpdatedCov M Matrix.PosDef.one.isHermitian
            (fun _ ↦ n) (fun _ ↦ 0.1)).eigenvalues₀ k ≤ C / (n : ℝ)) := by
  let M : Matrix (Fin 5) (Fin 20) ℝ := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
  have hMinj : Function.Injective M.vecMul := by
    intro x y hxy; ext i
    have hi := congrFun hxy ⟨i.1, by omega⟩
    simp only [M, Matrix.vecMul, dotProduct, Matrix.of_apply, mul_ite, mul_one, mul_zero] at hi
    have hsum : ∀ z : Fin 5 → ℝ,
        ∑ r : Fin 5, (if (r : ℕ) = (i : ℕ) then z r else 0) = z i := fun z ↦ by
      rw [Finset.sum_eq_single i]
      · simp
      · intro r _ hri; simp [show (r : ℕ) ≠ (i : ℕ) from fun h ↦ hri (Fin.ext h)]
      · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem
    simpa only [hsum] using hi
  have hMrank : M.rank = 5 := by
    simpa using (Matrix.rank_eq_card_iff_vecMul_injective M).mpr hMinj
  obtain ⟨C, hC, hUninf, hInf⟩ :=
    wme_spectral_decay_five_twenty hMrank (Matrix.PosDef.one (n := Fin 20))
  exact ⟨M, 1, hMrank, Matrix.PosDef.one, C, hC,
    fun k hk ↦ (hUninf k hk).1, fun k hk n hn ↦ ((hInf k hk).1 n hn).2⟩

end Witnesses

end Papers.arxiv_2212_04587

end

end
