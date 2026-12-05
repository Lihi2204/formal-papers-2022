module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Fereydounian, Aryan Mokhtari,
   Ramtin Pedarsani, Hamed Hassani, "Provably Private Distributed Averaging Consensus: An
   Information-Theoretic Approach", arXiv:2202.09398, https://arxiv.org/abs/2202.09398, DOI:
   https://doi.org/10.1109/tit.2023.3300711. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09398.BasisPursuit
public import Papers.arxiv_2202_09398.GaussianMutualInfo
public import Papers.arxiv_2202_09398.MatrixDecomposition

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Gaussian PPAC Source Covariance, Closed-Form Privacy Leakage, and Noise Monotonicity

This module formalizes the Gaussian randomness model, complement covariance structure, closed-form
full-row-rank mutual-information privacy leakage, and Loewner-order variance monotonicity for the
Provably Private Averaging Consensus (PPAC) protocol under standard Lean axioms:

1. **Complement covariance and strict variance positivity**: diagonal covariance matrix
   $\mathcal{S}_{-j}$ (`ppacSourceComplCov`), Gaussian source predicate `IsPPACGaussian`, strict
   positivity $\sigma_s^2 > 0$ of all private and pure-noise variances from Lebesgue density
   existence, and positive definiteness $\mathcal{S}_{-j} \succ 0$.
2. **Closed-form Gaussian privacy leakage under rank preservation**: positive definiteness of
   $C = M_{-j} \mathcal{S}_{-j} M_{-j}^\top$, closed-form mutual information
   $\frac{1}{2}\log(1 + \sigma_j^2 \mathbf{a}^\top C^{-1} \mathbf{a})$ for full-row-rank linear
   PPAC observations preserving rank upon deleting column $j$, and row-span bridges to finite- and
   infinite-horizon privacy leakage $\pi_i^{(j)}(t)$ and $\pi_i^{(j)}(\infty)$.
3. **Loewner-order noise-variance monotonicity**: increasing the variances of non-$j$ randomness
   sources increases $\mathcal{S}_{-j}$ and $C$ in the positive-semidefinite order, decreases
   $\mathbf{a}^\top C^{-1} \mathbf{a}$ via the Woodbury matrix identity, and monotonically reduces
   Gaussian privacy leakage.

## Main declarations

* `Papers.arxiv_2202_09398.ppacSourceComplCov`,
  `Papers.arxiv_2202_09398.ppacSourceComplCov_def`,
  `Papers.arxiv_2202_09398.ppacSourceComplCov_apply_self`,
  `Papers.arxiv_2202_09398.ppacSourceComplCov_apply_of_ne`,
  `Papers.arxiv_2202_09398.IsPPACGaussian`,
  `Papers.arxiv_2202_09398.isPPACGaussian_def`,
  `Papers.arxiv_2202_09398.isPPACGaussian_iff`,
  `Papers.arxiv_2202_09398.IsPPACGaussian.hasGaussianLaw`.
* `Papers.arxiv_2202_09398.ppacSourceVar_pos_of_isPPACGaussian`,
  `Papers.arxiv_2202_09398.ppacPrivateVar_pos_of_isPPACGaussian`,
  `Papers.arxiv_2202_09398.ppacNoiseVar_pos_of_isPPACGaussian`,
  `Papers.arxiv_2202_09398.posDef_ppacSourceComplCov`.
* `Papers.arxiv_2202_09398.posDef_mul_ppacSourceComplCov_mul_transpose`,
  `Papers.arxiv_2202_09398.mutualInfoRV_mulVec_ppacSourceRV_of_isPPACGaussian`,
  `Papers.arxiv_2202_09398.mutualInfoRV_mulVec_ppacSourceRV_ne_top_of_isPPACGaussian`,
  `Papers.arxiv_2202_09398.toReal_mutualInfoRV_mulVec_ppacSourceRV_of_isPPACGaussian`,
  `Papers.arxiv_2202_09398.ppacPrivacyLeakage_eq_of_span_eq_of_isPPACGaussian`,
  `Papers.arxiv_2202_09398.ppacPrivacyLeakageInf_eq_of_span_eq_of_isPPACGaussian`.
* `Papers.arxiv_2202_09398.posSemidef_sub_ppacSourceComplCov_of_le`,
  `Papers.arxiv_2202_09398.dotProduct_inv_mul_ppacSourceComplCov_le_of_le`,
  `Papers.arxiv_2202_09398.mutualInfoRV_mulVec_ppacSourceRV_le_of_ppacSourceVar_ge`.

## Source correspondence

* `\eqref{covariance}`, `\eqref{case1}`, , `\eqref{ad}` in
  `arxiv.tex` (lines 325, 419, 428–440) and
  `\eqref{a31}`, `\eqref{a32}`, `\eqref{a33}` in `appendix.tex`
  (lines 366–391): `ppacSourceComplCov`, `IsPPACGaussian`,
  `ppacSourceVar_pos_of_isPPACGaussian`, `posDef_ppacSourceComplCov`,
  `posDef_mul_ppacSourceComplCov_mul_transpose`,
  `mutualInfoRV_mulVec_ppacSourceRV_of_isPPACGaussian`,
  `toReal_mutualInfoRV_mulVec_ppacSourceRV_of_isPPACGaussian`,
  `ppacPrivacyLeakage_eq_of_span_eq_of_isPPACGaussian`,
  `ppacPrivacyLeakageInf_eq_of_span_eq_of_isPPACGaussian`,
  `posSemidef_sub_ppacSourceComplCov_of_le`,
  `dotProduct_inv_mul_ppacSourceComplCov_le_of_le`,
  `mutualInfoRV_mulVec_ppacSourceRV_le_of_ppacSourceVar_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_09398

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Matrix MatrixOrder

/-! ### 1. Gaussian PPAC Source Covariance and Variance Positivity -/

section GaussianPPAC

variable {V Ω : Type*}

/-- Diagonal covariance matrix $\mathcal{S}_{-j}$ of all PPAC randomness sources after removing the
coordinate `Sum.inl j` corresponding to node `j`'s private value $u_j$. -/
noncomputable def ppacSourceComplCov [DecidableEq V] (G : SimpleGraph V) (m : V → V)
    [MeasurableSpace Ω] (u : Ω → V → ℝ) (η : Ω → PPACNoiseIdx G m → ℝ) (P : Measure Ω)
    (j : V) :
    Matrix { s : PPACSourceIdx G m // s ≠ Sum.inl j }
      { s : PPACSourceIdx G m // s ≠ Sum.inl j } ℝ :=
  Matrix.diagonal fun s ↦ ppacSourceVar G m u η P s.1

/-- Explicit diagonal-matrix formula for `ppacSourceComplCov`. -/
theorem ppacSourceComplCov_def [DecidableEq V] (G : SimpleGraph V) (m : V → V)
    [MeasurableSpace Ω] (u : Ω → V → ℝ) (η : Ω → PPACNoiseIdx G m → ℝ) (P : Measure Ω)
    (j : V) :
    ppacSourceComplCov G m u η P j = Matrix.diagonal fun s ↦ ppacSourceVar G m u η P s.1 := by
  rfl

/-- Diagonal entries of `ppacSourceComplCov` equal the corresponding source variances. -/
@[simp, grind =] theorem ppacSourceComplCov_apply_self [DecidableEq V] (G : SimpleGraph V)
    (m : V → V) [MeasurableSpace Ω] (u : Ω → V → ℝ) (η : Ω → PPACNoiseIdx G m → ℝ)
    (P : Measure Ω) (j : V) (s : { s : PPACSourceIdx G m // s ≠ Sum.inl j }) :
    ppacSourceComplCov G m u η P j s s = ppacSourceVar G m u η P s.1 := by
  simp [ppacSourceComplCov]

/-- Off-diagonal entries of `ppacSourceComplCov` vanish. -/
theorem ppacSourceComplCov_apply_of_ne [DecidableEq V] (G : SimpleGraph V) (m : V → V)
    [MeasurableSpace Ω] (u : Ω → V → ℝ) (η : Ω → PPACNoiseIdx G m → ℝ) (P : Measure Ω) (j : V)
    {s t : { s : PPACSourceIdx G m // s ≠ Sum.inl j }} (hst : s ≠ t) :
    ppacSourceComplCov G m u η P j s t = 0 := by
  simp [ppacSourceComplCov, hst]

/-- Predicate stating that every PPAC randomness source (`u_s` for `s : V` and `η_p` for
`p : PPACNoiseIdx G m`) has a real Gaussian distribution under `P`. -/
def IsPPACGaussian [MeasurableSpace Ω] (G : SimpleGraph V) (m : V → V)
    (u : Ω → V → ℝ) (η : Ω → PPACNoiseIdx G m → ℝ) (P : Measure Ω) : Prop :=
  ∀ s : PPACSourceIdx G m, ∃ (μ : ℝ) (v : ℝ≥0),
    ProbabilityTheory.HasLaw (fun ω ↦ ppacSourceRV G m u η ω s)
      (ProbabilityTheory.gaussianReal μ v) P

/-- Logical characterization of `IsPPACGaussian`. -/
theorem isPPACGaussian_def [MeasurableSpace Ω] (G : SimpleGraph V) (m : V → V)
    (u : Ω → V → ℝ) (η : Ω → PPACNoiseIdx G m → ℝ) (P : Measure Ω) :
    IsPPACGaussian G m u η P ↔ ∀ s : PPACSourceIdx G m, ∃ (μ : ℝ) (v : ℝ≥0),
      ProbabilityTheory.HasLaw (fun ω ↦ ppacSourceRV G m u η ω s)
        (ProbabilityTheory.gaussianReal μ v) P := by
  rfl

/-- Pointwise characterization of `IsPPACGaussian`. -/
@[simp, grind =] theorem isPPACGaussian_iff [MeasurableSpace Ω] (G : SimpleGraph V) (m : V → V)
    (u : Ω → V → ℝ) (η : Ω → PPACNoiseIdx G m → ℝ) (P : Measure Ω) :
    IsPPACGaussian G m u η P ↔ ∀ s : PPACSourceIdx G m, ∃ (μ : ℝ) (v : ℝ≥0),
      ProbabilityTheory.HasLaw (fun ω ↦ ppacSourceRV G m u η ω s)
        (ProbabilityTheory.gaussianReal μ v) P := by
  rfl

section VariancePositivity

variable [MeasurableSpace Ω] {G : SimpleGraph V} {m : V → V} {u : Ω → V → ℝ}
  {η : Ω → PPACNoiseIdx G m → ℝ} {P : Measure Ω}

/-- Under `IsPPACGaussian`, each individual PPAC randomness source satisfies `HasGaussianLaw`. -/
theorem IsPPACGaussian.hasGaussianLaw (h : IsPPACGaussian G m u η P) (s : PPACSourceIdx G m) :
    HasGaussianLaw (fun ω ↦ ppacSourceRV G m u η ω s) P := by
  obtain ⟨μ, v, hLaw⟩ := h s
  exact ⟨hLaw.aemeasurable, by rw [hLaw.map_eq]; infer_instance⟩

/-- Under `IsPPACRandomness` and `IsPPACGaussian`, every PPAC randomness source has strictly
positive variance because its Gaussian law admits a Lebesgue PDF and cannot be a point mass. -/
theorem ppacSourceVar_pos_of_isPPACGaussian (hRand : IsPPACRandomness G m u η P)
    (hGauss : IsPPACGaussian G m u η P) (s : PPACSourceIdx G m) :
    0 < ppacSourceVar G m u η P s := by
  obtain ⟨μ, v, hLaw⟩ := hGauss s
  have _ : HasPDF (fun ω ↦ ppacSourceRV G m u η ω s) P volume := hRand.hasPDF s
  have hac : gaussianReal μ v ≪ volume := hLaw.map_eq ▸ HasPDF.absolutelyContinuous
  have hv : v ≠ 0 := fun hv0 ↦ by
    subst hv0
    rw [gaussianReal_zero_var] at hac
    have h0 : (Measure.dirac μ) {μ} = 0 := hac Real.volume_singleton
    simp at h0
  rw [ppacSourceVar_def, ← variance_id_map hLaw.aemeasurable, hLaw.map_eq,
    variance_id_gaussianReal]
  exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)

/-- Under `IsPPACRandomness` and `IsPPACGaussian`, every private value $u_j$ has strictly positive
variance $\sigma_j^2 > 0$. -/
theorem ppacPrivateVar_pos_of_isPPACGaussian (hRand : IsPPACRandomness G m u η P)
    (hGauss : IsPPACGaussian G m u η P) (j : V) : 0 < ppacPrivateVar u P j := by
  rw [← ppacSourceVar_inl G m u η P j]
  exact ppacSourceVar_pos_of_isPPACGaussian hRand hGauss (Sum.inl j)

/-- Under `IsPPACRandomness` and `IsPPACGaussian`, every pure-noise fragment $\Gamma_{k\ell}$ has
strictly positive variance $\sigma_{k\ell}^2 > 0$. -/
theorem ppacNoiseVar_pos_of_isPPACGaussian (hRand : IsPPACRandomness G m u η P)
    (hGauss : IsPPACGaussian G m u η P) (p : PPACNoiseIdx G m) : 0 < ppacNoiseVar G m η P p := by
  rw [← ppacSourceVar_inr G m u η P p]
  exact ppacSourceVar_pos_of_isPPACGaussian hRand hGauss (Sum.inr p)

/-- Under `IsPPACRandomness` and `IsPPACGaussian`, the complement source covariance matrix
$\mathcal{S}_{-j}$ is positive definite. -/
theorem posDef_ppacSourceComplCov [DecidableEq V] (hRand : IsPPACRandomness G m u η P)
    (hGauss : IsPPACGaussian G m u η P) (j : V) : (ppacSourceComplCov G m u η P j).PosDef := by
  exact Matrix.PosDef.diagonal fun s ↦ ppacSourceVar_pos_of_isPPACGaussian hRand hGauss s.1

end VariancePositivity

/-! ### 2. Full-Row-Rank Closed-Form Gaussian Privacy Leakage -/

section FullRowRankLeakage

private lemma linearIndependent_of_rank_eq {R C₁ C₂ : Type*} [Finite R] [Fintype C₁] [Fintype C₂]
    {M : Matrix R C₁ ℝ} {N : Matrix R C₂ ℝ} (hM : LinearIndependent ℝ M)
    (hrank : N.rank = M.rank) : LinearIndependent ℝ N := by
  let _ := Fintype.ofFinite R
  have hN_finrank : Module.finrank ℝ (Submodule.span ℝ (Set.range N)) = Fintype.card R := by
    have h1 := N.rank_eq_finrank_span_row
    change N.rank = Module.finrank ℝ (Submodule.span ℝ (Set.range N)) at h1
    rw [← h1, hrank, hM.rank_matrix]
  exact linearIndependent_iff_card_eq_finrank_span.mpr (by rw [Set.finrank, hN_finrank])

private lemma posDef_mul_posDef_mul_transpose {R C : Type*} [Finite R] [Fintype C]
    {N : Matrix R C ℝ} (hN : LinearIndependent ℝ N) {S : Matrix C C ℝ} (hS : S.PosDef) :
    (N * S * Nᵀ).PosDef := by
  classical
  let _ := Fintype.ofFinite R
  have hHerm : (N * S * Nᵀ).IsHermitian := by
    have hconj : (N * S * Nᵀ)ᴴ = N * Sᴴ * Nᵀ := by simp [Matrix.mul_assoc]
    rw [Matrix.IsHermitian, hconj, hS.isHermitian.eq]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun x hx ↦ ?_⟩
  have hNx_ne : Nᵀ *ᵥ x ≠ 0 := fun h0 ↦ hx <| funext fun r ↦
    linearIndependent_iff'.mp hN Finset.univ x
      (funext fun c ↦ by
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using congrFun h0 c)
      r (Finset.mem_univ r)
  have hquad : star x ⬝ᵥ ((N * S * Nᵀ) *ᵥ x) = star (Nᵀ *ᵥ x) ⬝ᵥ (S *ᵥ (Nᵀ *ᵥ x)) := by
    simp only [star_trivial]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hquad]
  exact (Matrix.posDef_iff_dotProduct_mulVec.mp hS).2 hNx_ne

private lemma posSemidef_inv_sub_inv_of_posSemidef_sub {R : Type*} [Fintype R] [DecidableEq R]
    {C₁ C₂ : Matrix R R ℝ} (hC₁ : C₁.PosDef) (hsub : (C₂ - C₁).PosSemidef) :
    (C₁⁻¹ - C₂⁻¹).PosSemidef := by
  obtain ⟨U, hU⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hsub.nonneg
  have hC₂_eq : C₂ = C₁ + Uᴴ * (1 : Matrix R R ℝ) * U := by
    calc C₂ = C₁ + (C₂ - C₁) := by abel
      _ = C₁ + star U * U := by rw [hU]
      _ = C₁ + Uᴴ * (1 : Matrix R R ℝ) * U := by rw [Matrix.mul_one, Matrix.star_eq_conjTranspose]
  have hinv := hC₁.woodbury_inv_eq_sub Matrix.PosDef.one U
  rw [← hC₂_eq] at hinv
  have hdiff : C₁⁻¹ - C₂⁻¹ =
      (U * C₁⁻¹)ᴴ * ((1 : Matrix R R ℝ)⁻¹ + U * C₁⁻¹ * Uᴴ)⁻¹ * (U * C₁⁻¹) := by
    rw [hinv, sub_sub_cancel, Matrix.conjTranspose_mul, hC₁.inv.isHermitian.eq]
    simp only [Matrix.mul_assoc]
  rw [hdiff]
  exact (hC₁.woodbury_capacitance_posDef Matrix.PosDef.one U).inv.posSemidef
    |>.conjTranspose_mul_mul_same (U * C₁⁻¹)

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : V → V} [MeasurableSpace Ω] {u : Ω → V → ℝ} {η : Ω → PPACNoiseIdx G m → ℝ} {P : Measure Ω}

/-- If `M : Matrix R (PPACSourceIdx G m) ℝ` has linearly independent rows and deleting column
`Sum.inl j` preserves its rank, then under `IsPPACRandomness` and `IsPPACGaussian` the covariance
matrix `M_sub * ppacSourceComplCov G m u η P j * M_subᵀ` is positive definite. -/
theorem posDef_mul_ppacSourceComplCov_mul_transpose (hRand : IsPPACRandomness G m u η P)
    (hGauss : IsPPACGaussian G m u η P) {R : Type*} [Finite R]
    {M : Matrix R (PPACSourceIdx G m) ℝ} (hlin : LinearIndependent ℝ M) {j : V}
    (hrank : (Matrix.of fun r (s : { s : PPACSourceIdx G m // s ≠ Sum.inl j }) ↦ M r s.1).rank =
      M.rank) :
    (let M_sub := Matrix.of fun r (s : { s : PPACSourceIdx G m // s ≠ Sum.inl j }) ↦ M r s.1
     M_sub * ppacSourceComplCov G m u η P j * M_subᵀ).PosDef := by
  exact posDef_mul_posDef_mul_transpose (linearIndependent_of_rank_eq hlin hrank)
    (posDef_ppacSourceComplCov hRand hGauss j)

/-- Closed-form Gaussian mutual information for full-row-rank linear PPAC observations: if
`M : Matrix R (PPACSourceIdx G m) ℝ` has linearly independent rows and deleting column `Sum.inl j`
preserves its rank, then under `IsPPACRandomness` and `IsPPACGaussian`,
`mutualInfoRV (fun ω ↦ M *ᵥ ppacSourceRV G m u η ω) (fun ω ↦ u ω j) P` equals
`ENNReal.ofReal ((1 / 2) * log (1 + σ_j^2 * (a ⬝ᵥ (C⁻¹ *ᵥ a))))` where `a r = M r (Sum.inl j)` and
`C = M_sub * ppacSourceComplCov G m u η P j * M_subᵀ`. -/
theorem mutualInfoRV_mulVec_ppacSourceRV_of_isPPACGaussian (hRand : IsPPACRandomness G m u η P)
    (hGauss : IsPPACGaussian G m u η P) {R : Type*} [Fintype R] [DecidableEq R]
    {M : Matrix R (PPACSourceIdx G m) ℝ} (hlin : LinearIndependent ℝ M) {j : V}
    (hrank : (Matrix.of fun r (s : { s : PPACSourceIdx G m // s ≠ Sum.inl j }) ↦ M r s.1).rank =
      M.rank) :
    let M_sub := Matrix.of fun r (s : { s : PPACSourceIdx G m // s ≠ Sum.inl j }) ↦ M r s.1
    let C := M_sub * ppacSourceComplCov G m u η P j * M_subᵀ
    let a : R → ℝ := fun r ↦ M r (Sum.inl j)
    mutualInfoRV (fun ω ↦ M *ᵥ ppacSourceRV G m u η ω) (fun ω ↦ u ω j) P =
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + ppacPrivateVar u P j * (a ⬝ᵥ (C⁻¹ *ᵥ a)))) := by
  dsimp only
  have _ : IsProbabilityMeasure P := hRand.isProbabilityMeasure
  let M_sub : Matrix R { s : PPACSourceIdx G m // s ≠ Sum.inl j } ℝ :=
    Matrix.of fun r s ↦ M r s.1
  let S := ppacSourceComplCov G m u η P j
  let C := M_sub * S * M_subᵀ
  let a : R → ℝ := fun r ↦ M r (Sum.inl j)
  have hC_pd : C.PosDef := posDef_mul_ppacSourceComplCov_mul_transpose hRand hGauss hlin hrank
  let gC : Ω → EuclideanSpace ℝ { s : PPACSourceIdx G m // s ≠ Sum.inl j } :=
    fun ω ↦ WithLp.toLp 2 fun s ↦ ppacSourceRV G m u η ω s.1
  have hgC_gauss : HasGaussianLaw gC P :=
    ((hRand.iIndepFun.precomp Subtype.val_injective).hasGaussianLaw
      fun s : { s : PPACSourceIdx G m // s ≠ Sum.inl j } ↦ hGauss.hasGaussianLaw s.1).toLp_pi 2
  let Y : Ω → EuclideanSpace ℝ R := fun ω ↦ M_sub.toEuclideanLin (gC ω)
  have hY_gauss : HasGaussianLaw Y P :=
    hgC_gauss.map_fun M_sub.toEuclideanLin.toContinuousLinearMap
  have hX_gauss : HasGaussianLaw (fun ω ↦ u ω j) P := by
    simpa using hGauss.hasGaussianLaw (Sum.inl j)
  have hindep_XY : (fun ω ↦ u ω j) ⟂ᵢ[P] Y := (hRand.indepFun_u_compl j).comp measurable_id
    (M_sub.toEuclideanLin.toContinuousLinearMap.measurable.comp
      (MeasurableEquiv.toLp 2 _).measurable)
  have hXY_gauss : HasGaussianLaw (fun ω ↦ (u ω j, Y ω)) P :=
    hindep_XY.hasGaussianLaw hX_gauss hY_gauss
  have hcov_Y : TauCeti.covMatrix (P.map Y) = C := by
    have _ : IsGaussian (P.map gC) := hgC_gauss.isGaussian_map
    have hpsd_S : S.PosSemidef := (posDef_ppacSourceComplCov hRand hGauss j).posSemidef
    have hcov_gC : TauCeti.covMatrix (P.map gC) = S := by
      ext s t
      dsimp only [S]
      rw [TauCeti.covMatrix_apply,
        covariance_map (by fun_prop) (by fun_prop) hgC_gauss.aemeasurable]
      by_cases hst : s = t
      · subst hst
        rw [ppacSourceComplCov_apply_self, ppacSourceVar_def]
        exact covariance_self (hRand.aemeasurable_source s.1)
      · rw [ppacSourceComplCov_apply_of_ne G m u η P j hst]
        exact (hRand.iIndepFun.indepFun (fun h ↦ hst (Subtype.ext h))).covariance_eq_zero
          (hGauss.hasGaussianLaw s.1).memLp_two (hGauss.hasGaussianLaw t.1).memLp_two
    have hmap_gC : P.map gC = multivariateGaussian (∫ x, x ∂(P.map gC)) S :=
      hcov_gC ▸ eq_multivariateGaussian_of_isGaussian (P.map gC)
    have h1 : P.map Y = (P.map gC).map (fun z ↦ M_sub.toEuclideanLin z + 0) := by
      rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hgC_gauss.aemeasurable]
      congr 1
      funext ω
      simp [Y]
    rw [h1, hmap_gC, TauCeti.Probability.map_affine_multivariateGaussian _ hpsd_S M_sub 0,
      add_zero, TauCeti.Probability.covMatrix_multivariateGaussian _ hC_pd.posSemidef]
  have hobs_eq : (fun ω ↦ M *ᵥ ppacSourceRV G m u η ω) =
      fun ω (r : R) ↦ a r * u ω j + Y ω r := funext fun ω ↦ funext fun r ↦ by
    have hY_r : (Y ω).ofLp r =
        ∑ s : { s : PPACSourceIdx G m // s ≠ Sum.inl j },
          M r s.1 * ppacSourceRV G m u η ω s.1 := by
      have hlin_r : (M_sub.toEuclideanLin (gC ω)).ofLp = M_sub *ᵥ (gC ω).ofLp := by
        simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) M_sub (gC ω)
      change (M_sub.toEuclideanLin (gC ω)).ofLp r = _
      rw [hlin_r]
      rfl
    change (M *ᵥ ppacSourceRV G m u η ω) r = a r * u ω j + (Y ω).ofLp r
    rw [hY_r, Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ (Sum.inl j)),
      ppacSourceRV_apply, ppacSourceVec_inl]
    congr 1
    exact Finset.sum_bij (fun s hs ↦ ⟨s, Finset.ne_of_mem_erase hs⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun s _ ↦ ⟨s.1, Finset.mem_erase.mpr ⟨s.2, Finset.mem_univ _⟩, rfl⟩) (fun _ _ ↦ rfl)
  have hvar_j : variance (fun ω ↦ u ω j) P = ppacPrivateVar u P j :=
    (ppacPrivateVar_def u P j).symm
  rw [hobs_eq, mutualInfoRV_add_smul_gaussian hXY_gauss hindep_XY
    (hcov_Y ▸ hC_pd.isUnit) a, hvar_j, hcov_Y]

/-- Under the hypotheses of `mutualInfoRV_mulVec_ppacSourceRV_of_isPPACGaussian`, the mutual
information is finite. -/
theorem mutualInfoRV_mulVec_ppacSourceRV_ne_top_of_isPPACGaussian
    (hRand : IsPPACRandomness G m u η P) (hGauss : IsPPACGaussian G m u η P)
    {R : Type*} [Finite R] {M : Matrix R (PPACSourceIdx G m) ℝ}
    (hlin : LinearIndependent ℝ M) {j : V}
    (hrank : (Matrix.of fun r (s : { s : PPACSourceIdx G m // s ≠ Sum.inl j }) ↦ M r s.1).rank =
      M.rank) :
    mutualInfoRV (fun ω ↦ M *ᵥ ppacSourceRV G m u η ω) (fun ω ↦ u ω j) P ≠ ⊤ := by
  classical
  let _ := Fintype.ofFinite R
  rw [mutualInfoRV_mulVec_ppacSourceRV_of_isPPACGaussian hRand hGauss hlin hrank]
  exact ENNReal.ofReal_ne_top

/-- Real-valued closed form companion to `mutualInfoRV_mulVec_ppacSourceRV_of_isPPACGaussian`. -/
theorem toReal_mutualInfoRV_mulVec_ppacSourceRV_of_isPPACGaussian
    (hRand : IsPPACRandomness G m u η P) (hGauss : IsPPACGaussian G m u η P)
    {R : Type*} [Fintype R] [DecidableEq R] {M : Matrix R (PPACSourceIdx G m) ℝ}
    (hlin : LinearIndependent ℝ M) {j : V}
    (hrank : (Matrix.of fun r (s : { s : PPACSourceIdx G m // s ≠ Sum.inl j }) ↦ M r s.1).rank =
      M.rank) :
    let M_sub := Matrix.of fun r (s : { s : PPACSourceIdx G m // s ≠ Sum.inl j }) ↦ M r s.1
    let C := M_sub * ppacSourceComplCov G m u η P j * M_subᵀ
    let a : R → ℝ := fun r ↦ M r (Sum.inl j)
    (mutualInfoRV (fun ω ↦ M *ᵥ ppacSourceRV G m u η ω) (fun ω ↦ u ω j) P).toReal =
      (1 / 2 : ℝ) * Real.log (1 + ppacPrivateVar u P j * (a ⬝ᵥ (C⁻¹ *ᵥ a))) := by
  dsimp only
  let M_sub := Matrix.of fun r (s : { s : PPACSourceIdx G m // s ≠ Sum.inl j }) ↦ M r s.1
  let C := M_sub * ppacSourceComplCov G m u η P j * M_subᵀ
  let a : R → ℝ := fun r ↦ M r (Sum.inl j)
  have hC_pd : C.PosDef := posDef_mul_ppacSourceComplCov_mul_transpose hRand hGauss hlin hrank
  have hv_pos : 0 ≤ ppacPrivateVar u P j :=
    (ppacPrivateVar_pos_of_isPPACGaussian hRand hGauss j).le
  have hquad : 0 ≤ a ⬝ᵥ (C⁻¹ *ᵥ a) := hC_pd.inv.posSemidef.dotProduct_mulVec_nonneg a
  rw [mutualInfoRV_mulVec_ppacSourceRV_of_isPPACGaussian hRand hGauss hlin hrank,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity)
      (Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg hv_pos hquad))))]

/-- Finite-horizon Gaussian privacy leakage formula via row-span equivalence with a full-row-rank
matrix `M`. -/
theorem ppacPrivacyLeakage_eq_of_span_eq_of_isPPACGaussian (hm : IsNeighborChoice G m)
    {W : Matrix V V ℝ} (hRand : IsPPACRandomness G m u η P) (hGauss : IsPPACGaussian G m u η P)
    {i j : V} {t : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {M : Matrix R (PPACSourceIdx G m) ℝ} (hlin : LinearIndependent ℝ M)
    (hspan : Submodule.span ℝ (Set.range (ppacObsMatrix G m W i t)) =
      Submodule.span ℝ (Set.range M))
    (hrank : (Matrix.of fun r (s : { s : PPACSourceIdx G m // s ≠ Sum.inl j }) ↦ M r s.1).rank =
      M.rank) :
    let M_sub := Matrix.of fun r (s : { s : PPACSourceIdx G m // s ≠ Sum.inl j }) ↦ M r s.1
    let C := M_sub * ppacSourceComplCov G m u η P j * M_subᵀ
    let a : R → ℝ := fun r ↦ M r (Sum.inl j)
    ppacPrivacyLeakage G m W u η P i j t =
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + ppacPrivateVar u P j * (a ⬝ᵥ (C⁻¹ *ᵥ a)))) := by
  dsimp only
  have _ : IsProbabilityMeasure P := hRand.isProbabilityMeasure
  have hobs : ppacObsRV G m W u η i t =
      fun ω r ↦ ppacObsMatrix G m W i t r ⬝ᵥ ppacSourceRV G m u η ω :=
    funext fun ω ↦ funext fun r ↦ by
      rw [ppacObsRV_apply, ppacObsVec_eq_mulVec_ppacObsMatrix G hm, Matrix.mulVec, ppacSourceRV_def]
  rw [ppacPrivacyLeakage_def, hobs, mutualInfoRV_pi_dotProduct_eq_of_span_eq
    hRand.aemeasurable_sourceRV (hRand.aemeasurable_u j) hspan]
  exact mutualInfoRV_mulVec_ppacSourceRV_of_isPPACGaussian hRand hGauss hlin hrank

/-- Infinite-horizon Gaussian privacy leakage formula via row-span equivalence with a finite
full-row-rank basis matrix `M`. -/
theorem ppacPrivacyLeakageInf_eq_of_span_eq_of_isPPACGaussian (hm : IsNeighborChoice G m)
    {W : Matrix V V ℝ} (hRand : IsPPACRandomness G m u η P) (hGauss : IsPPACGaussian G m u η P)
    {i j : V} {R : Type*} [Fintype R] [DecidableEq R] {M : Matrix R (PPACSourceIdx G m) ℝ}
    (hlin : LinearIndependent ℝ M)
    (hspan : Submodule.span ℝ (Set.range (ppacObsInfRow G m W i)) =
      Submodule.span ℝ (Set.range M))
    (hrank : (Matrix.of fun r (s : { s : PPACSourceIdx G m // s ≠ Sum.inl j }) ↦ M r s.1).rank =
      M.rank) :
    let M_sub := Matrix.of fun r (s : { s : PPACSourceIdx G m // s ≠ Sum.inl j }) ↦ M r s.1
    let C := M_sub * ppacSourceComplCov G m u η P j * M_subᵀ
    let a : R → ℝ := fun r ↦ M r (Sum.inl j)
    ppacPrivacyLeakageInf G m W u η P i j =
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + ppacPrivateVar u P j * (a ⬝ᵥ (C⁻¹ *ᵥ a)))) := by
  dsimp only
  have _ : IsProbabilityMeasure P := hRand.isProbabilityMeasure
  have hobs : ppacObsInfRV G m W u η i =
      fun ω r ↦ ppacObsInfRow G m W i r ⬝ᵥ ppacSourceRV G m u η ω :=
    funext fun ω ↦ funext fun r ↦ by
      rw [ppacObsInfRV_apply, ppacObsInfVec_apply_eq_dotProduct G hm, ppacSourceRV_def]
  rw [ppacPrivacyLeakageInf_def, hobs, mutualInfoRV_pi_dotProduct_eq_of_span_eq
    hRand.aemeasurable_sourceRV (hRand.aemeasurable_u j) hspan]
  exact mutualInfoRV_mulVec_ppacSourceRV_of_isPPACGaussian hRand hGauss hlin hrank

end FullRowRankLeakage

/-! ### 3. Loewner-Order Noise-Variance Monotonicity -/

section NoiseMonotonicity

/-- Increasing the variances of the non-`j` randomness sources increases $\mathcal{S}_{-j}$ in the
Loewner positive-semidefinite order. -/
theorem posSemidef_sub_ppacSourceComplCov_of_le [DecidableEq V] (G : SimpleGraph V) (m : V → V)
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {u₁ : Ω₁ → V → ℝ} {η₁ : Ω₁ → PPACNoiseIdx G m → ℝ} {P₁ : Measure Ω₁}
    {u₂ : Ω₂ → V → ℝ} {η₂ : Ω₂ → PPACNoiseIdx G m → ℝ} {P₂ : Measure Ω₂} {j : V}
    (hle : ∀ s : { s : PPACSourceIdx G m // s ≠ Sum.inl j },
      ppacSourceVar G m u₁ η₁ P₁ s.1 ≤ ppacSourceVar G m u₂ η₂ P₂ s.1) :
    (ppacSourceComplCov G m u₂ η₂ P₂ j - ppacSourceComplCov G m u₁ η₁ P₁ j).PosSemidef := by
  have hdiag : ppacSourceComplCov G m u₂ η₂ P₂ j - ppacSourceComplCov G m u₁ η₁ P₁ j =
      Matrix.diagonal fun s ↦
        ppacSourceVar G m u₂ η₂ P₂ s.1 - ppacSourceVar G m u₁ η₁ P₁ s.1 := by
    ext s t
    by_cases hst : s = t
    · subst hst
      simp [ppacSourceComplCov_apply_self]
    · rw [Matrix.sub_apply, ppacSourceComplCov_apply_of_ne G m _ _ _ j hst,
        ppacSourceComplCov_apply_of_ne G m _ _ _ j hst, sub_zero, Matrix.diagonal_apply_ne _ hst]
  rw [hdiag]
  exact Matrix.PosSemidef.diagonal fun s ↦ sub_nonneg.mpr (hle s)

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → V}
  {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {u₁ : Ω₁ → V → ℝ} {η₁ : Ω₁ → PPACNoiseIdx G m → ℝ} {P₁ : Measure Ω₁}
  {u₂ : Ω₂ → V → ℝ} {η₂ : Ω₂ → PPACNoiseIdx G m → ℝ} {P₂ : Measure Ω₂}

/-- Increasing the non-`j` source variances increases `C = M_sub * S_{-j} * M_subᵀ` in Loewner
order and therefore decreases the quadratic form `a ⬝ᵥ (C⁻¹ *ᵥ a)`. -/
theorem dotProduct_inv_mul_ppacSourceComplCov_le_of_le
    (hRand₁ : IsPPACRandomness G m u₁ η₁ P₁) (hGauss₁ : IsPPACGaussian G m u₁ η₁ P₁)
    {R : Type*} [Fintype R] [DecidableEq R]
    {M : Matrix R (PPACSourceIdx G m) ℝ} (hlin : LinearIndependent ℝ M) {j : V}
    (hrank : (Matrix.of fun r (s : { s : PPACSourceIdx G m // s ≠ Sum.inl j }) ↦ M r s.1).rank =
      M.rank)
    (hle : ∀ s : { s : PPACSourceIdx G m // s ≠ Sum.inl j },
      ppacSourceVar G m u₁ η₁ P₁ s.1 ≤ ppacSourceVar G m u₂ η₂ P₂ s.1) (a : R → ℝ) :
    let M_sub := Matrix.of fun r (s : { s : PPACSourceIdx G m // s ≠ Sum.inl j }) ↦ M r s.1
    let C₁ := M_sub * ppacSourceComplCov G m u₁ η₁ P₁ j * M_subᵀ
    let C₂ := M_sub * ppacSourceComplCov G m u₂ η₂ P₂ j * M_subᵀ
    a ⬝ᵥ (C₂⁻¹ *ᵥ a) ≤ a ⬝ᵥ (C₁⁻¹ *ᵥ a) := by
  dsimp only
  let M_sub := Matrix.of fun r (s : { s : PPACSourceIdx G m // s ≠ Sum.inl j }) ↦ M r s.1
  let S₁ := ppacSourceComplCov G m u₁ η₁ P₁ j
  let S₂ := ppacSourceComplCov G m u₂ η₂ P₂ j
  let C₁ := M_sub * S₁ * M_subᵀ
  let C₂ := M_sub * S₂ * M_subᵀ
  have hC₁_pd : C₁.PosDef :=
    posDef_mul_ppacSourceComplCov_mul_transpose hRand₁ hGauss₁ hlin hrank
  have hC_sub : (C₂ - C₁).PosSemidef := by
    have hdiff : C₂ - C₁ = M_sub * (S₂ - S₁) * M_subᴴ := by
      simp [C₁, C₂, Matrix.mul_sub, Matrix.sub_mul]
    exact hdiff ▸ (posSemidef_sub_ppacSourceComplCov_of_le G m hle).mul_mul_conjTranspose_same M_sub
  have hnn : 0 ≤ star a ⬝ᵥ ((C₁⁻¹ - C₂⁻¹) *ᵥ a) :=
    (posSemidef_inv_sub_inv_of_posSemidef_sub hC₁_pd hC_sub).dotProduct_mulVec_nonneg a
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hnn
  linarith

/-- Increasing pure-noise (or other non-`j`) variances while keeping `ppacPrivateVar u P j` fixed
(or smaller) monotonically decreases the Gaussian privacy leakage. -/
theorem mutualInfoRV_mulVec_ppacSourceRV_le_of_ppacSourceVar_ge
    (hRand₁ : IsPPACRandomness G m u₁ η₁ P₁) (hGauss₁ : IsPPACGaussian G m u₁ η₁ P₁)
    (hRand₂ : IsPPACRandomness G m u₂ η₂ P₂) (hGauss₂ : IsPPACGaussian G m u₂ η₂ P₂)
    {R : Type*} [Finite R] {M : Matrix R (PPACSourceIdx G m) ℝ}
    (hlin : LinearIndependent ℝ M) {j : V}
    (hrank : (Matrix.of fun r (s : { s : PPACSourceIdx G m // s ≠ Sum.inl j }) ↦ M r s.1).rank =
      M.rank)
    (huj : ppacPrivateVar u₂ P₂ j ≤ ppacPrivateVar u₁ P₁ j)
    (hle : ∀ s : { s : PPACSourceIdx G m // s ≠ Sum.inl j },
      ppacSourceVar G m u₁ η₁ P₁ s.1 ≤ ppacSourceVar G m u₂ η₂ P₂ s.1) :
    mutualInfoRV (fun ω ↦ M *ᵥ ppacSourceRV G m u₂ η₂ ω) (fun ω ↦ u₂ ω j) P₂ ≤
      mutualInfoRV (fun ω ↦ M *ᵥ ppacSourceRV G m u₁ η₁ ω) (fun ω ↦ u₁ ω j) P₁ := by
  classical
  let _ := Fintype.ofFinite R
  let M_sub := Matrix.of fun r (s : { s : PPACSourceIdx G m // s ≠ Sum.inl j }) ↦ M r s.1
  let C₁ := M_sub * ppacSourceComplCov G m u₁ η₁ P₁ j * M_subᵀ
  let C₂ := M_sub * ppacSourceComplCov G m u₂ η₂ P₂ j * M_subᵀ
  let a : R → ℝ := fun r ↦ M r (Sum.inl j)
  have hquad_le := dotProduct_inv_mul_ppacSourceComplCov_le_of_le hRand₁ hGauss₁ hlin hrank hle a
  have hC₂_pd := posDef_mul_ppacSourceComplCov_mul_transpose hRand₂ hGauss₂ hlin hrank
  have hquad₂_nn : 0 ≤ a ⬝ᵥ (C₂⁻¹ *ᵥ a) := hC₂_pd.inv.posSemidef.dotProduct_mulVec_nonneg a
  have hv₁_nn := (ppacPrivateVar_pos_of_isPPACGaussian hRand₁ hGauss₁ j).le
  have hv₂_nn := (ppacPrivateVar_pos_of_isPPACGaussian hRand₂ hGauss₂ j).le
  have hprod_le := mul_le_mul huj hquad_le hquad₂_nn hv₁_nn
  have harg₂_pos : 0 < 1 + ppacPrivateVar u₂ P₂ j * (a ⬝ᵥ (C₂⁻¹ *ᵥ a)) := by
    have := mul_nonneg hv₂_nn hquad₂_nn
    linarith
  rw [mutualInfoRV_mulVec_ppacSourceRV_of_isPPACGaussian hRand₂ hGauss₂ hlin hrank,
    mutualInfoRV_mulVec_ppacSourceRV_of_isPPACGaussian hRand₁ hGauss₁ hlin hrank]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Real.log_le_log harg₂_pos (by linarith)) (by positivity))

end NoiseMonotonicity

end GaussianPPAC

end Papers.arxiv_2202_09398
