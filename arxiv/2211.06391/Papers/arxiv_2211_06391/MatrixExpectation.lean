module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Jarman, Yotam Yaniv, Deanna
   Needell, "Online Signal Recovery via Heavy Ball Kaczmarz", arXiv:2211.06391 (v1),
   https://arxiv.org/abs/2211.06391. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2211_06391.Defs
public import TauCeti.Analysis.Normed.Module.Normalize
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Normed.Module.Normalize.Measurable
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Properties of the Expected Normalized Outer-Product Matrix

Establishes symmetry, positive semidefiniteness, unit trace, singular-value vs. eigenvalue
identifications, two-sided Rayleigh quotient bounds in terms of `sigmaMin` and `sigmaMax`, and
the isotropic specialization `W = (1 / n) I` for the expected normalized outer-product matrix
`W = 𝔼[φ φᵀ / ‖φ‖²]` in Jarman, Yaniv, and Needell (`arXiv:2211.06391v1`).

## Main declarations

- `Papers.arxiv_2211_06391.abs_normalizedOuterProd_entry_le_one`: uniform entrywise bound
  `|(v_i v_j) / ‖v‖²| ≤ 1`.
- `Papers.arxiv_2211_06391.integrable_normalizedOuterProd_entry`: automatic integrability of
  `ω ↦ (φ ω)_i (φ ω)_j / ‖φ ω‖²` on any probability space for measurable `φ`.
- `Papers.arxiv_2211_06391.expectedNormalizedOuterProd_isHermitian`: symmetry `Wᴴ = W`.
- `Papers.arxiv_2211_06391.expectedNormalizedOuterProd_posSemidef`: positive semidefiniteness
  `W.PosSemidef`.
- `Papers.arxiv_2211_06391.trace_expectedNormalizedOuterProd_eq_one`: unit trace `W.trace = 1`
  when `φ ≠ 0` almost surely.
- `Papers.arxiv_2211_06391.sigmaMax_eq_eigenvalues₀_zero`,
  `Papers.arxiv_2211_06391.sigmaMin_eq_eigenvalues₀_last`: identification of `σ_max(W)` and
  `σ_min(W)` with extreme sorted eigenvalues of positive semidefinite `W`.
- `Papers.arxiv_2211_06391.sigmaMin_mul_norm_sq_le_inner`,
  `Papers.arxiv_2211_06391.inner_le_sigmaMax_mul_norm_sq`: Rayleigh quotient bounds
  `σ_min(W) ‖u‖² ≤ ⟪u, W u⟫ ≤ σ_max(W) ‖u‖²`.
- `Papers.arxiv_2211_06391.expectedNormalizedOuterProd_eq_unit`: invariance of
  `expectedNormalizedOuterProd` under pointwise radial normalization `φ ↦ ‖φ‖⁻¹ • φ`.
- `Papers.arxiv_2211_06391.expectedNormalizedOuterProd_eq_smul_one_of_sign_perm_invariant`,
  `Papers.arxiv_2211_06391.expectedNormalizedOuterProd_eq_smul_one_of_unit_sign_perm_invariant`,
  `Papers.arxiv_2211_06391.expectedNormalizedOuterProd_eq_smul_one_of_unit_uniformSphere`,
  `Papers.arxiv_2211_06391.expectedNormalizedOuterProd_eq_smul_one_of_uniformSphere`,
  `Papers.arxiv_2211_06391.ae_ne_zero_of_hasLaw_stdGaussian`,
  `Papers.arxiv_2211_06391.expectedNormalizedOuterProd_eq_smul_one_of_stdGaussian`,
  `Papers.arxiv_2211_06391.ohbkConvergenceCond_smul_one_iff`: isotropic specialization
  `W = (1 / n) I` (under sign/permutation invariance, uniform `φ / ‖φ‖` on the unit sphere,
  uniform `φ` on the unit sphere, and standard `n`-dimensional Gaussian `φ`) and simplified
  condition `β + β² < 1 / (4n)` (lines 141–145).

## Source correspondence

Corresponds to `asilomarPaper.tex` (`arXiv:2211.06391v1`):
- Lines 128–139: `expectedNormalizedOuterProd_posSemidef`,
  `sigmaMin_mul_norm_sq_le_inner`, `inner_le_sigmaMax_mul_norm_sq`.
- Lines 141–145 (spherical / Gaussian specialization):
  `expectedNormalizedOuterProd_eq_unit`,
  `expectedNormalizedOuterProd_eq_smul_one_of_sign_perm_invariant`,
  `expectedNormalizedOuterProd_eq_smul_one_of_unit_sign_perm_invariant`,
  `expectedNormalizedOuterProd_eq_smul_one_of_unit_uniformSphere`,
  `expectedNormalizedOuterProd_eq_smul_one_of_uniformSphere`,
  `ae_ne_zero_of_hasLaw_stdGaussian`,
  `expectedNormalizedOuterProd_eq_smul_one_of_stdGaussian`,
  `ohbkConvergenceCond_smul_one_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_06391

open scoped InnerProductSpace Matrix RealInnerProductSpace

/-- Each entry `(v_i v_j) / ‖v‖²` of the normalized outer product has absolute value at most `1`.
-/
theorem abs_normalizedOuterProd_entry_le_one {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    |(v.ofLp i * v.ofLp j) / ‖v‖ ^ 2| ≤ 1 := by
  by_cases hv : v = 0
  · simp [hv]
  · have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    rw [abs_div, abs_of_pos hv_pos, div_le_one hv_pos, abs_mul]
    have hi : |v.ofLp i| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
    have hj : |v.ofLp j| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
    calc
      |v.ofLp i| * |v.ofLp j| ≤ ‖v‖ * ‖v‖ :=
        mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
      _ = ‖v‖ ^ 2 := (sq ‖v‖).symm

/-- On a probability space, each entry `ω ↦ (φ ω)_i (φ ω)_j / ‖φ ω‖²` is Bochner integrable
for any measurable `φ : Ω → EuclideanSpace ℝ (Fin n)`. -/
theorem integrable_normalizedOuterProd_entry {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [OpensMeasurableSpace (EuclideanSpace ℝ (Fin n))]
    {φ : Ω → EuclideanSpace ℝ (Fin n)} (hφ : Measurable φ) (i j : Fin n) :
    MeasureTheory.Integrable (fun ω ↦ (φ ω).ofLp i * (φ ω).ofLp j / ‖φ ω‖ ^ 2) μ := by
  have hofLp : Measurable (fun ω ↦ (φ ω).ofLp) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp hφ
  have hcoord_i : Measurable (fun ω ↦ (φ ω).ofLp i) := (measurable_pi_apply i).comp hofLp
  have hcoord_j : Measurable (fun ω ↦ (φ ω).ofLp j) := (measurable_pi_apply j).comp hofLp
  have hnorm_sq : Measurable (fun ω ↦ ‖φ ω‖ ^ 2) :=
    (continuous_norm.measurable.comp hφ).pow_const 2
  have hmeas : Measurable (fun ω ↦ (φ ω).ofLp i * (φ ω).ofLp j / ‖φ ω‖ ^ 2) :=
    (hcoord_i.mul hcoord_j).div hnorm_sq
  refine MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs]
    exact abs_normalizedOuterProd_entry_le_one (φ ω) i j

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    have hfk := hf k (Finset.mem_insert_self k s)
    have hfs := integrable_finset_sum_real s fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)
    rw [MeasureTheory.integral_add hfk hfs, ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)]

/-- The expected normalized outer-product matrix `W = 𝔼[φ φᵀ / ‖φ‖²]` is symmetric
(`IsHermitian`). -/
theorem expectedNormalizedOuterProd_isHermitian {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (φ : Ω → EuclideanSpace ℝ (Fin n)) :
    (expectedNormalizedOuterProd μ φ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, expectedNormalizedOuterProd_apply, star_trivial, mul_comm]

/-- On a probability space, for measurable `φ : Ω → EuclideanSpace ℝ (Fin n)`, the matrix
`W = 𝔼[φ φᵀ / ‖φ‖²]` is positive semidefinite. -/
theorem expectedNormalizedOuterProd_posSemidef {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [OpensMeasurableSpace (EuclideanSpace ℝ (Fin n))]
    {φ : Ω → EuclideanSpace ℝ (Fin n)} (hφ : Measurable φ) :
    (expectedNormalizedOuterProd μ φ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨expectedNormalizedOuterProd_isHermitian μ φ, fun (x : Fin n → ℝ) ↦ ?_⟩
  have hint : ∀ i j : Fin n,
      MeasureTheory.Integrable (fun ω ↦ (φ ω).ofLp i * (φ ω).ofLp j / ‖φ ω‖ ^ 2) μ :=
    fun i j ↦ integrable_normalizedOuterProd_entry hφ i j
  have hquad : star x ⬝ᵥ ((expectedNormalizedOuterProd μ φ) *ᵥ x) =
      ∫ ω, (∑ i : Fin n, x i * (φ ω).ofLp i) ^ 2 / ‖φ ω‖ ^ 2 ∂μ := by
    have hsum : star x ⬝ᵥ ((expectedNormalizedOuterProd μ φ) *ᵥ x) =
        ∑ i : Fin n, ∑ j : Fin n,
          ∫ ω, x i * ((φ ω).ofLp i * (φ ω).ofLp j / ‖φ ω‖ ^ 2) * x j ∂μ := by
      simp only [dotProduct, Matrix.mulVec, expectedNormalizedOuterProd_apply, star_trivial,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul, mul_assoc]
    rw [hsum]
    have hint_inner : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        MeasureTheory.Integrable
          (fun ω ↦ ∑ j : Fin n, x i * ((φ ω).ofLp i * (φ ω).ofLp j / ‖φ ω‖ ^ 2) * x j) μ := by
      intro i _
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        exact (((hint i j).const_mul (x i)).mul_const (x j)).add ih
    have hswap1 :
        (∑ i : Fin n, ∑ j : Fin n,
          ∫ ω, x i * ((φ ω).ofLp i * (φ ω).ofLp j / ‖φ ω‖ ^ 2) * x j ∂μ) =
        ∫ ω, ∑ i : Fin n, ∑ j : Fin n,
          x i * ((φ ω).ofLp i * (φ ω).ofLp j / ‖φ ω‖ ^ 2) * x j ∂μ := by
      calc
        (∑ i : Fin n, ∑ j : Fin n,
            ∫ ω, x i * ((φ ω).ofLp i * (φ ω).ofLp j / ‖φ ω‖ ^ 2) * x j ∂μ) =
          ∑ i : Fin n, ∫ ω, ∑ j : Fin n,
            x i * ((φ ω).ofLp i * (φ ω).ofLp j / ‖φ ω‖ ^ 2) * x j ∂μ :=
          Finset.sum_congr rfl fun i _ ↦
            (integral_finset_sum_real Finset.univ fun j _ ↦
              ((hint i j).const_mul (x i)).mul_const (x j)).symm
        _ = ∫ ω, ∑ i : Fin n, ∑ j : Fin n,
            x i * ((φ ω).ofLp i * (φ ω).ofLp j / ‖φ ω‖ ^ 2) * x j ∂μ :=
          (integral_finset_sum_real Finset.univ hint_inner).symm
    rw [hswap1]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    have hsq_sum : (∑ i : Fin n, x i * (φ ω).ofLp i) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, x i * (φ ω).ofLp i * (x j * (φ ω).ofLp j) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    rw [hsq_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad]
  exact MeasureTheory.integral_nonneg fun ω ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- When `φ ω ≠ 0` almost surely on a probability space, the trace of `W = 𝔼[φ φᵀ / ‖φ‖²]`
equals `1`. -/
theorem trace_expectedNormalizedOuterProd_eq_one {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [OpensMeasurableSpace (EuclideanSpace ℝ (Fin n))]
    {φ : Ω → EuclideanSpace ℝ (Fin n)} (hφ : Measurable φ) (hne : ∀ᵐ ω ∂μ, φ ω ≠ 0) :
    (expectedNormalizedOuterProd μ φ).trace = 1 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, expectedNormalizedOuterProd_apply]
  rw [← integral_finset_sum_real Finset.univ
    (fun i _ ↦ integrable_normalizedOuterProd_entry hφ i i)]
  have hae : (fun ω ↦ ∑ i : Fin n, (φ ω).ofLp i * (φ ω).ofLp i / ‖φ ω‖ ^ 2) =ᵐ[μ]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [hne] with ω hω
    have hnorm_sq : ∑ i : Fin n, (φ ω).ofLp i ^ 2 = ‖φ ω‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin n ↦ ℝ) (φ ω)).symm
    have hsum : ∑ i : Fin n, (φ ω).ofLp i * (φ ω).ofLp i / ‖φ ω‖ ^ 2 =
        (∑ i : Fin n, (φ ω).ofLp i ^ 2) / ‖φ ω‖ ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, hnorm_sq, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hω))]
  rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_const]
  simp

/-- For a real symmetric positive semidefinite matrix `W : Matrix (Fin n) (Fin n) ℝ`, the `k`-th
singular value of `W.toEuclideanLin` equals the `k`-th decreasingly sorted eigenvalue
`hW.isHermitian.eigenvalues₀ ⟨k.1, _⟩`. -/
theorem singularValues_eq_eigenvalues₀ {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosSemidef) (k : Fin n) :
    (Matrix.toEuclideanLin W).singularValues k =
      hW.isHermitian.eigenvalues₀ ⟨k.1, by simp [k.2]⟩ := by
  have hT : (Matrix.toEuclideanLin W).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hW.isHermitian
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  have hμ_nonneg : ∀ i : Fin (Fintype.card (Fin n)), 0 ≤ hW.isHermitian.eigenvalues₀ i :=
    hW.eigenvalues₀_nonneg
  have hμ_sq_anti :
      Antitone (fun i : Fin (Fintype.card (Fin n)) ↦ hW.isHermitian.eigenvalues₀ i ^ 2) := by
    intro i j hij
    exact pow_le_pow_left₀ (hμ_nonneg j) (hW.isHermitian.eigenvalues₀_antitone hij) 2
  have heig : ∀ i : Fin (Fintype.card (Fin n)),
      (LinearMap.adjoint (Matrix.toEuclideanLin W) ∘ₗ Matrix.toEuclideanLin W) (b i) =
        ((hW.isHermitian.eigenvalues₀ i ^ 2 : ℝ) : ℝ) • b i := by
    intro i
    rw [LinearMap.comp_apply, hT.adjoint_eq]
    have hbi : (Matrix.toEuclideanLin W) (b i) =
        (hW.isHermitian.eigenvalues₀ i) • b i := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq, Matrix.IsHermitian.eigenvalues₀] using
        hT.apply_eigenvectorBasis finrank_euclideanSpace i
    rw [hbi, map_smul, hbi, smul_smul, sq]
  have hsq := LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    (Matrix.toEuclideanLin W) b hμ_sq_anti heig ⟨k.1, by simp [k.2]⟩
  exact (sq_eq_sq₀ (LinearMap.singularValues_nonneg _ _) (hμ_nonneg _)).mp hsq

/-- For `n ≥ 1` and positive semidefinite `W : Matrix (Fin n) (Fin n) ℝ`, `sigmaMax W` equals
the largest eigenvalue `hW.isHermitian.eigenvalues₀ ⟨0, _⟩`. -/
theorem sigmaMax_eq_eigenvalues₀_zero {n : ℕ} [NeZero n] {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosSemidef) :
    sigmaMax W = hW.isHermitian.eigenvalues₀ ⟨0, by simp [Nat.pos_of_ne_zero (NeZero.ne n)]⟩ := by
  rw [sigmaMax_def]
  exact singularValues_eq_eigenvalues₀ hW ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩

/-- For `n ≥ 1` and positive semidefinite `W : Matrix (Fin n) (Fin n) ℝ`, `sigmaMin W` equals
the smallest eigenvalue `hW.isHermitian.eigenvalues₀ ⟨n - 1, _⟩`. -/
theorem sigmaMin_eq_eigenvalues₀_last {n : ℕ} [NeZero n] {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosSemidef) :
    sigmaMin W =
      hW.isHermitian.eigenvalues₀
        ⟨n - 1, by simp [Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) zero_lt_one]⟩ := by
  rw [sigmaMin_def]
  have hidx : ((⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) zero_lt_one⟩ : Fin n) : ℕ) =
      n - 1 := rfl
  simpa only [hidx] using
    singularValues_eq_eigenvalues₀ hW
      ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) zero_lt_one⟩

/-- Non-negativity `0 ≤ sigmaMin W`. -/
theorem sigmaMin_nonneg {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ sigmaMin W := by
  rw [sigmaMin_def]
  exact LinearMap.singularValues_nonneg _ _

/-- Ordering `sigmaMin W ≤ sigmaMax W`. -/
theorem sigmaMin_le_sigmaMax {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    sigmaMin W ≤ sigmaMax W := by
  rw [sigmaMin_def, sigmaMax_def]
  exact LinearMap.singularValues_antitone _ (Nat.zero_le _)

/-- Lower Rayleigh quotient bound `σ_min(W) ‖u‖² ≤ ⟪u, W u⟫` for positive semidefinite `W`
when `n ≥ 1`. -/
theorem sigmaMin_mul_norm_sq_le_inner {n : ℕ} [NeZero n] {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosSemidef) (u : EuclideanSpace ℝ (Fin n)) :
    sigmaMin W * ‖u‖ ^ 2 ≤ ⟪u, Matrix.toEuclideanLin W u⟫_ℝ := by
  rw [sigmaMin_eq_eigenvalues₀_last hW]
  have h := hW.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin u
  have hidx : (⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
      Fin (Fintype.card (Fin n))) =
      ⟨n - 1, by simp [Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) zero_lt_one]⟩ := by
    ext; simp
  rwa [hidx] at h

/-- Upper Rayleigh quotient bound `⟪u, W u⟫ ≤ σ_max(W) ‖u‖²` for positive semidefinite `W`
when `n ≥ 1`. -/
theorem inner_le_sigmaMax_mul_norm_sq {n : ℕ} [NeZero n] {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosSemidef) (u : EuclideanSpace ℝ (Fin n)) :
    ⟪u, Matrix.toEuclideanLin W u⟫_ℝ ≤ sigmaMax W * ‖u‖ ^ 2 := by
  rw [sigmaMax_eq_eigenvalues₀_zero hW]
  have h := hW.isHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq u
  have hidx : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin n))) =
      ⟨0, by simp [Nat.pos_of_ne_zero (NeZero.ne n)]⟩ := by
    ext; rfl
  rwa [hidx] at h

/-- If `W.PosSemidef` and `W.trace = 1`, then `σ_min(W) ≤ 1 / n` for `n ≥ 1`. -/
theorem sigmaMin_le_one_div_of_trace_eq_one {n : ℕ} [NeZero n] {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosSemidef) (htrace : W.trace = 1) :
    sigmaMin W ≤ 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [le_div_iff₀ hn_pos, mul_comm]
  have hbasis : ∀ i : Fin n,
      sigmaMin W ≤ ⟪EuclideanSpace.single i (1 : ℝ),
        Matrix.toEuclideanLin W (EuclideanSpace.single i (1 : ℝ))⟫_ℝ := by
    intro i
    have hray := sigmaMin_mul_norm_sq_le_inner hW (EuclideanSpace.single i (1 : ℝ))
    have hnorm : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
      simp
    simpa [hnorm] using hray
  have hdiag : ∀ i : Fin n,
      ⟪EuclideanSpace.single i (1 : ℝ),
        Matrix.toEuclideanLin W (EuclideanSpace.single i (1 : ℝ))⟫_ℝ = W i i := by
    intro i
    simp [EuclideanSpace.inner_single_left, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hsum_trace : ∑ i : Fin n, W i i = 1 := by
    simpa [Matrix.trace] using htrace
  calc
    (n : ℝ) * sigmaMin W = ∑ _i : Fin n, sigmaMin W := by simp
    _ ≤ ∑ i : Fin n,
          ⟪EuclideanSpace.single i (1 : ℝ),
            Matrix.toEuclideanLin W (EuclideanSpace.single i (1 : ℝ))⟫_ℝ :=
        Finset.sum_le_sum fun i _ ↦ hbasis i
    _ = ∑ i : Fin n, W i i := Finset.sum_congr rfl fun i _ ↦ hdiag i
    _ = 1 := hsum_trace

/-- If `W.PosSemidef` and `W.trace = 1`, then `σ_max(W) ≤ 1` for `n ≥ 1`. -/
theorem sigmaMax_le_one_of_trace_eq_one {n : ℕ} [NeZero n] {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosSemidef) (htrace : W.trace = 1) :
    sigmaMax W ≤ 1 := by
  rw [sigmaMax_eq_eigenvalues₀_zero hW]
  have hle := hW.eigenvalues₀_zero_le_trace
  have hidx : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin n))) =
      ⟨0, by simp [Nat.pos_of_ne_zero (NeZero.ne n)]⟩ := by
    ext; rfl
  rwa [hidx, htrace] at hle

/-- **Isotropic measurement distribution (`W = (1 / n) I`)**: if `φ : Ω → EuclideanSpace ℝ (Fin n)`
is measurable, non-zero almost surely, and its law is invariant under coordinate sign flips and
coordinate swaps (which holds in particular when `φ / ‖φ‖` is uniformly distributed on the unit
sphere or when `φ` is standard `n`-dimensional Gaussian), then `W = (1 / n) I`. -/
theorem expectedNormalizedOuterProd_eq_smul_one_of_sign_perm_invariant
    {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin n))]
    {φ : Ω → EuclideanSpace ℝ (Fin n)} (hφ : Measurable φ) (hne : ∀ᵐ ω ∂μ, φ ω ≠ 0)
    (hsign : ∀ i : Fin n,
      MeasureTheory.Measure.map
        (fun ω ↦ WithLp.toLp 2 (Function.update (φ ω).ofLp i (-((φ ω).ofLp i)))) μ =
      MeasureTheory.Measure.map φ μ)
    (hswap : ∀ i j : Fin n,
      MeasureTheory.Measure.map
        (fun ω ↦ WithLp.toLp 2 ((φ ω).ofLp ∘ Equiv.swap i j)) μ =
      MeasureTheory.Measure.map φ μ) :
    expectedNormalizedOuterProd μ φ = (1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hoff : ∀ i j : Fin n, i ≠ j → expectedNormalizedOuterProd μ φ i j = 0 := by
    intro i j hij
    let flip : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun v ↦ WithLp.toLp 2 (Function.update v.ofLp i (-v.ofLp i))
    have hflip_cont : Continuous flip := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
      by_cases hk : k = i
      · subst hk
        simp only [Function.update_self]
        fun_prop
      · simp only [Function.update_of_ne hk]
        fun_prop
    have hflip_norm : ∀ v : EuclideanSpace ℝ (Fin n), ‖flip v‖ ^ 2 = ‖v‖ ^ 2 := by
      intro v
      have h1 : ‖flip v‖ ^ 2 = ∑ k : Fin n, (flip v).ofLp k ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using
          (PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin n ↦ ℝ) (flip v))
      have h2 : ‖v‖ ^ 2 = ∑ k : Fin n, v.ofLp k ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using
          (PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin n ↦ ℝ) v)
      rw [h1, h2]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k = i
      · subst hk; simp [flip, Function.update_self]
      · simp [flip, Function.update_of_ne hk]
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦ v.ofLp i * v.ofLp j / ‖v‖ ^ 2
    have hg_meas : Measurable g := by
      have hof := (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).measurable
      exact (((measurable_pi_apply i).comp hof).mul ((measurable_pi_apply j).comp hof)).div
        (continuous_norm.measurable.pow_const 2)
    have hint_eq : ∫ ω, g (flip (φ ω)) ∂μ = ∫ ω, g (φ ω) ∂μ := by
      have h1 : ∫ ω, g (flip (φ ω)) ∂μ =
          ∫ v, g v ∂(MeasureTheory.Measure.map (flip ∘ φ) μ) :=
        (MeasureTheory.integral_map (hflip_cont.measurable.comp hφ).aemeasurable
          hg_meas.aestronglyMeasurable).symm
      have h2 : ∫ ω, g (φ ω) ∂μ = ∫ v, g v ∂(MeasureTheory.Measure.map φ μ) :=
        (MeasureTheory.integral_map hφ.aemeasurable hg_meas.aestronglyMeasurable).symm
      rw [h1, h2]
      have hmap : MeasureTheory.Measure.map (flip ∘ φ) μ = MeasureTheory.Measure.map φ μ :=
        hsign i
      rw [hmap]
    have hneg : ∫ ω, g (flip (φ ω)) ∂μ = -∫ ω, g (φ ω) ∂μ := by
      rw [← MeasureTheory.integral_neg]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [g, flip, Function.update_self, Function.update_of_ne hij.symm, hflip_norm]
      ring
    have hzero : ∫ ω, g (φ ω) ∂μ = 0 := by linarith
    simpa [expectedNormalizedOuterProd_apply, g] using hzero
  have hdiag_eq : ∀ i j : Fin n,
      expectedNormalizedOuterProd μ φ i i = expectedNormalizedOuterProd μ φ j j := by
    intro i j
    let sw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun v ↦ WithLp.toLp 2 (v.ofLp ∘ Equiv.swap i j)
    have hsw_cont : Continuous sw :=
      (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun k ↦ (continuous_apply (Equiv.swap i j k)).comp
          (PiLp.continuous_ofLp 2 _))
    have hsw_norm : ∀ v : EuclideanSpace ℝ (Fin n), ‖sw v‖ ^ 2 = ‖v‖ ^ 2 := by
      intro v
      have h1 : ‖sw v‖ ^ 2 = ∑ k : Fin n, (sw v).ofLp k ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using
          (PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin n ↦ ℝ) (sw v))
      have h2 : ‖v‖ ^ 2 = ∑ k : Fin n, v.ofLp k ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using
          (PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin n ↦ ℝ) v)
      rw [h1, h2]
      exact Equiv.sum_comp (Equiv.swap i j) fun k ↦ v.ofLp k ^ 2
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦ v.ofLp i * v.ofLp i / ‖v‖ ^ 2
    have hg_meas : Measurable g := by
      have hof := (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).measurable
      exact (((measurable_pi_apply i).comp hof).mul ((measurable_pi_apply i).comp hof)).div
        (continuous_norm.measurable.pow_const 2)
    have hint_eq : ∫ ω, g (sw (φ ω)) ∂μ = ∫ ω, g (φ ω) ∂μ := by
      have h1 : ∫ ω, g (sw (φ ω)) ∂μ = ∫ v, g v ∂(MeasureTheory.Measure.map (sw ∘ φ) μ) :=
        (MeasureTheory.integral_map (hsw_cont.measurable.comp hφ).aemeasurable
          hg_meas.aestronglyMeasurable).symm
      have h2 : ∫ ω, g (φ ω) ∂μ = ∫ v, g v ∂(MeasureTheory.Measure.map φ μ) :=
        (MeasureTheory.integral_map hφ.aemeasurable hg_meas.aestronglyMeasurable).symm
      rw [h1, h2]
      have hmap : MeasureTheory.Measure.map (sw ∘ φ) μ = MeasureTheory.Measure.map φ μ :=
        hswap i j
      rw [hmap]
    have hsw_eval : ∀ ω, g (sw (φ ω)) = (φ ω).ofLp j * (φ ω).ofLp j / ‖φ ω‖ ^ 2 := by
      intro ω
      simp [g, sw, hsw_norm]
    simp only [expectedNormalizedOuterProd_apply]
    rw [← hint_eq]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hsw_eval)
  have htr : ∑ i : Fin n, expectedNormalizedOuterProd μ φ i i = 1 := by
    simpa [Matrix.trace] using trace_expectedNormalizedOuterProd_eq_one hφ hne
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hdiag_val : ∀ i : Fin n, expectedNormalizedOuterProd μ φ i i = 1 / (n : ℝ) := by
    intro i
    have hsum : ∑ k : Fin n, expectedNormalizedOuterProd μ φ k k =
        (n : ℝ) * expectedNormalizedOuterProd μ φ i i := by
      have hconst : ∑ _k : Fin n, expectedNormalizedOuterProd μ φ i i =
          (n : ℝ) * expectedNormalizedOuterProd μ φ i i := by simp
      rw [← hconst]
      exact Finset.sum_congr rfl fun k _ ↦ hdiag_eq k i
    rw [htr] at hsum
    field_simp [hn_ne] at hsum ⊢
    linarith
  ext i j
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, mul_one]
    exact hdiag_val i
  · simp only [hij, ite_false, mul_zero]
    exact hoff i j hij

/-- Pointwise radial normalization `φ ↦ ‖φ‖⁻¹ • φ` preserves `expectedNormalizedOuterProd`
without any measurability or non-vanishing hypotheses. -/
theorem expectedNormalizedOuterProd_eq_unit {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (φ : Ω → EuclideanSpace ℝ (Fin n)) :
    expectedNormalizedOuterProd μ φ =
      expectedNormalizedOuterProd μ (fun ω ↦ ‖φ ω‖⁻¹ • φ ω) := by
  ext i j
  simp only [expectedNormalizedOuterProd_apply]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  by_cases hω : φ ω = 0
  · simp [hω]
  · have hnorm_u : ‖‖φ ω‖⁻¹ • φ ω‖ = 1 := norm_smul_inv_norm hω
    have hnorm_ne : ‖φ ω‖ ≠ 0 := norm_ne_zero_iff.mpr hω
    simp only [PiLp.smul_apply, smul_eq_mul, hnorm_u, one_pow, div_one]
    field_simp [hnorm_ne]

/-- **Isotropic measurement distribution via normalized direction (`W = (1 / n) I`)**:
matches lines 141–145 of `arXiv:2211.06391v1`, where symmetry under coordinate sign flips and
coordinate swaps is assumed directly on the normalized direction `u = φ / ‖φ‖` (without requiring
the radial norm `‖φ‖` itself to be invariant). -/
theorem expectedNormalizedOuterProd_eq_smul_one_of_unit_sign_perm_invariant
    {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin n))]
    {φ : Ω → EuclideanSpace ℝ (Fin n)} (hφ : Measurable φ) (hne : ∀ᵐ ω ∂μ, φ ω ≠ 0)
    (hsign : ∀ i : Fin n,
      MeasureTheory.Measure.map
        (fun ω ↦ WithLp.toLp 2
          (Function.update (‖φ ω‖⁻¹ • φ ω).ofLp i (-((‖φ ω‖⁻¹ • φ ω).ofLp i)))) μ =
      MeasureTheory.Measure.map (fun ω ↦ ‖φ ω‖⁻¹ • φ ω) μ)
    (hswap : ∀ i j : Fin n,
      MeasureTheory.Measure.map
        (fun ω ↦ WithLp.toLp 2 ((‖φ ω‖⁻¹ • φ ω).ofLp ∘ Equiv.swap i j)) μ =
      MeasureTheory.Measure.map (fun ω ↦ ‖φ ω‖⁻¹ • φ ω) μ) :
    expectedNormalizedOuterProd μ φ = (1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  let u : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ ‖φ ω‖⁻¹ • φ ω
  have hu_meas : Measurable u := by
    have hsmul : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ p.1 • p.2) :=
      continuous_smul
    exact hsmul.measurable.comp ((continuous_norm.measurable.comp hφ).inv.prodMk hφ)
  have hu_ne : ∀ᵐ ω ∂μ, u ω ≠ 0 := by
    filter_upwards [hne] with ω hω hu0
    have hn : ‖u ω‖ = 1 := norm_smul_inv_norm hω
    rw [hu0, norm_zero] at hn
    exact zero_ne_one hn
  rw [expectedNormalizedOuterProd_eq_unit μ φ]
  exact expectedNormalizedOuterProd_eq_smul_one_of_sign_perm_invariant hu_meas hu_ne hsign hswap

/-- **Isotropic unit-sphere direction specialization (`W = (1 / n) I`)**: if `φ ω ≠ 0` almost
surely and the normalized direction `TauCeti.sphereDirection e (φ ω)` is uniformly distributed on
the unit sphere of `ℝⁿ` (`n ≥ 1`), then `W = (1 / n) I` (lines 141–145 of `arXiv:2211.06391v1`). -/
theorem expectedNormalizedOuterProd_eq_smul_one_of_unit_uniformSphere
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin n))]
    {φ : Ω → EuclideanSpace ℝ (Fin n)}
    {e : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hne : ∀ᵐ ω ∂μ, φ ω ≠ 0)
    (hlaw : ProbabilityTheory.HasLaw (fun ω ↦ TauCeti.sphereDirection e (φ ω))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) μ) :
    expectedNormalizedOuterProd μ φ = (1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  rw [expectedNormalizedOuterProd_apply]
  have hae :
      (fun ω ↦ (φ ω).ofLp i * (φ ω).ofLp j / ‖φ ω‖ ^ 2) =ᵐ[μ]
        fun ω ↦
          ((TauCeti.sphereDirection e (φ ω) : EuclideanSpace ℝ (Fin n)).ofLp i) *
            ((TauCeti.sphereDirection e (φ ω) : EuclideanSpace ℝ (Fin n)).ofLp j) := by
    filter_upwards [hne] with ω hω
    have hdir : (TauCeti.sphereDirection e (φ ω) : EuclideanSpace ℝ (Fin n)) =
        ‖φ ω‖⁻¹ • φ ω := by
      rw [TauCeti.coe_sphereDirection_of_ne_zero e hω]
      rfl
    rw [hdir]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [← div_eq_inv_mul, ← div_eq_inv_mul, div_mul_div_comm, sq]
  rw [MeasureTheory.integral_congr_ae hae]
  let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun x ↦ (x : EuclideanSpace ℝ (Fin n)).ofLp i * (x : EuclideanSpace ℝ (Fin n)).ofLp j
  have hg_cont : Continuous g := by
    have hcoord : ∀ k : Fin n,
        Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          (x : EuclideanSpace ℝ (Fin n)).ofLp k) :=
      fun k ↦ (continuous_apply k).comp
        ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
    exact (hcoord i).mul (hcoord j)
  have hint_law :
      (∫ ω, g (TauCeti.sphereDirection e (φ ω)) ∂μ) =
        ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          g x ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) :=
    hlaw.integral_comp hg_cont.aestronglyMeasurable
  change (∫ ω, g (TauCeti.sphereDirection e (φ ω)) ∂μ) = _
  rw [hint_law]
  have hg_eq : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      g x = ⟪EuclideanSpace.single i (1 : ℝ), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ *
        ⟪EuclideanSpace.single j (1 : ℝ), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
    intro x
    simp [g, EuclideanSpace.inner_single_left]
  simp_rw [hg_eq]
  rw [TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure,
    finrank_euclideanSpace_fin]
  simp only [EuclideanSpace.inner_single_left, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp [div_eq_mul_inv]
  · simp [hij]

/-- **Uniform unit-sphere specialization (`W = (1 / n) I`)**: if `φ` is uniformly distributed on
the unit sphere of `ℝⁿ` (`n ≥ 1`), then `W = (1 / n) I` (lines 141–145 of `arXiv:2211.06391v1`).
-/
theorem expectedNormalizedOuterProd_eq_smul_one_of_uniformSphere
    {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω}
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin n))]
    {φ : Ω → EuclideanSpace ℝ (Fin n)}
    (hlaw : ProbabilityTheory.HasLaw φ
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map (↑)) μ) :
    expectedNormalizedOuterProd μ φ = (1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have hne : ∀ᵐ ω ∂μ, φ ω ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    have hset : {ω | ¬φ ω ≠ 0} = {ω | φ ω = 0} := by
      ext ω
      simp
    rw [hset, hlaw.measure_eq (p := fun x : EuclideanSpace ℝ (Fin n) ↦ x = 0)
      (measurableSet_singleton 0)]
    have hset0 : {x : EuclideanSpace ℝ (Fin n) | x = 0} = {0} := rfl
    rw [hset0, MeasureTheory.Measure.map_apply measurable_subtype_coe (measurableSet_singleton 0)]
    have hpre : ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
        EuclideanSpace ℝ (Fin n)) ⁻¹' {0} = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact ne_zero_of_mem_sphere one_ne_zero x
    rw [hpre, MeasureTheory.measure_empty]
  have hdir_id :
      ProbabilityTheory.HasLaw (TauCeti.sphereDirection e)
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
        ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map (↑)) := by
    refine ⟨(TauCeti.measurable_sphereDirection e).aemeasurable, ?_⟩
    rw [MeasureTheory.Measure.map_map (TauCeti.measurable_sphereDirection e)
      measurable_subtype_coe]
    have hcomp : TauCeti.sphereDirection e ∘
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
          EuclideanSpace ℝ (Fin n)) = id := by
      funext x
      exact TauCeti.sphereDirection_coe e x
    rw [hcomp, MeasureTheory.Measure.map_id]
  exact expectedNormalizedOuterProd_eq_smul_one_of_unit_uniformSphere hne
    (hdir_id.fun_comp hlaw)

/-- A random vector in `ℝⁿ` (`n ≥ 1`) with standard Gaussian law is almost surely nonzero. -/
theorem ae_ne_zero_of_hasLaw_stdGaussian
    {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω}
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin n))]
    {φ : Ω → EuclideanSpace ℝ (Fin n)}
    (hlaw : ProbabilityTheory.HasLaw φ
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) μ) :
    ∀ᵐ ω ∂μ, φ ω ≠ 0 := by
  rw [MeasureTheory.ae_iff]
  have hset : {ω | ¬φ ω ≠ 0} = {ω | φ ω = 0} := by
    ext ω
    simp
  rw [hset, hlaw.measure_eq (p := fun x : EuclideanSpace ℝ (Fin n) ↦ x = 0)
    (measurableSet_singleton 0)]
  have hset0 : {x : EuclideanSpace ℝ (Fin n) | x = 0} = {0} := rfl
  rw [hset0, TauCeti.Probability.stdGaussian_eq_withDensity_norm]
  rw [MeasureTheory.withDensity_apply _ (measurableSet_singleton 0)]
  have hvol0 :
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) {0} = 0 :=
    MeasureTheory.measure_singleton 0
  exact MeasureTheory.setLIntegral_measure_zero _ _ hvol0

/-- **Standard Gaussian specialization (`W = (1 / n) I`)**: if `φ` has the standard `n`-dimensional
Gaussian distribution (`n ≥ 1`), then `W = (1 / n) I` (lines 141–145 of `arXiv:2211.06391v1`). -/
theorem expectedNormalizedOuterProd_eq_smul_one_of_stdGaussian
    {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω}
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin n))]
    {φ : Ω → EuclideanSpace ℝ (Fin n)}
    (hlaw : ProbabilityTheory.HasLaw φ
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) μ) :
    expectedNormalizedOuterProd μ φ = (1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  exact expectedNormalizedOuterProd_eq_smul_one_of_unit_uniformSphere
    (ae_ne_zero_of_hasLaw_stdGaussian hlaw) (hlaw.sphereDirection_stdGaussian e)

/-- For `W = (1 / n) I` (`n ≥ 1`), both extremal singular values equal `1 / n`. -/
theorem sigmaMin_smul_one {n : ℕ} [NeZero n] :
    sigmaMin ((1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hW : ((1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by positivity)
  rw [sigmaMin_eq_eigenvalues₀_last hW]
  have hdiag_eq : Matrix.diagonal (fun _ : Fin n ↦ 1 / (n : ℝ)) =
      (1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hle1 : (1 / (n : ℝ)) ≤
      hW.isHermitian.eigenvalues₀
        ⟨n - 1, by simp [Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) zero_lt_one]⟩ := by
    have h := Matrix.le_eigenvalues₀_last_diagonal (d := fun _ : Fin n ↦ 1 / (n : ℝ))
      (c := 1 / (n : ℝ)) (fun _ ↦ le_rfl)
    have hidx : (⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
        Fin (Fintype.card (Fin n))) =
        ⟨n - 1, by simp [Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) zero_lt_one]⟩ := by
      ext; simp
    rw [hidx] at h
    simpa only [hdiag_eq] using h
  have hle2 :
      hW.isHermitian.eigenvalues₀
          ⟨n - 1, by simp [Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) zero_lt_one]⟩ ≤
        1 / (n : ℝ) := by
    have h := Matrix.eigenvalues₀_zero_diagonal_le (d := fun _ : Fin n ↦ 1 / (n : ℝ))
      (C := 1 / (n : ℝ)) (fun _ ↦ le_rfl)
    have hanti := hW.isHermitian.eigenvalues₀_antitone
      (Fin.zero_le (⟨n - 1, by simp [Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) zero_lt_one]⟩ :
        Fin (Fintype.card (Fin n))))
    have hidx0 : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin n))) = 0 := by ext; rfl
    rw [hidx0] at h
    simp only [hdiag_eq] at h
    exact hanti.trans h
  linarith

/-- For `W = (1 / n) I` (`n ≥ 1`), `sigmaMax W = 1 / n`. -/
theorem sigmaMax_smul_one {n : ℕ} [NeZero n] :
    sigmaMax ((1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hW : ((1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by positivity)
  rw [sigmaMax_eq_eigenvalues₀_zero hW]
  have hdiag_eq : Matrix.diagonal (fun _ : Fin n ↦ 1 / (n : ℝ)) =
      (1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hle1 :
      hW.isHermitian.eigenvalues₀ ⟨0, by simp [Nat.pos_of_ne_zero (NeZero.ne n)]⟩ ≤
        1 / (n : ℝ) := by
    have h := Matrix.eigenvalues₀_zero_diagonal_le (d := fun _ : Fin n ↦ 1 / (n : ℝ))
      (C := 1 / (n : ℝ)) (fun _ ↦ le_rfl)
    have hidx0 : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin n))) =
        ⟨0, by simp [Nat.pos_of_ne_zero (NeZero.ne n)]⟩ := by ext; rfl
    rw [hidx0] at h
    simpa only [hdiag_eq] using h
  have hle2 :
      1 / (n : ℝ) ≤
        hW.isHermitian.eigenvalues₀ ⟨0, by simp [Nat.pos_of_ne_zero (NeZero.ne n)]⟩ := by
    have h := Matrix.le_eigenvalues₀_last_diagonal (d := fun _ : Fin n ↦ 1 / (n : ℝ))
      (c := 1 / (n : ℝ)) (fun _ ↦ le_rfl)
    have hanti := hW.isHermitian.eigenvalues₀_antitone
      (Fin.zero_le (⟨n - 1, by simp [Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) zero_lt_one]⟩ :
        Fin (Fintype.card (Fin n))))
    have hidx0 : (0 : Fin (Fintype.card (Fin n))) =
        ⟨0, by simp [Nat.pos_of_ne_zero (NeZero.ne n)]⟩ := by ext; rfl
    have hidxLast : (⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
        Fin (Fintype.card (Fin n))) =
        ⟨n - 1, by simp [Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) zero_lt_one]⟩ := by
      ext; simp
    rw [hidxLast] at h
    simp only [hdiag_eq] at h
    rw [hidx0] at hanti
    exact h.trans hanti
  linarith

/-- For `W = (1 / n) I` (`n ≥ 1`), the convergence condition simplifies to `β + β² < 1 / (4n)`
(lines 141–145 of `arXiv:2211.06391v1`). -/
theorem ohbkConvergenceCond_smul_one_iff {n : ℕ} [NeZero n] (β : ℝ) :
    ohbkConvergenceCond β
      (sigmaMin ((1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)))
      (sigmaMax ((1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ))) ↔
      β + β ^ 2 < 1 / (4 * (n : ℝ)) := by
  rw [ohbkConvergenceCond_iff, sigmaMin_smul_one, sigmaMax_smul_one]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have h4n_pos : (0 : ℝ) < 4 * (n : ℝ) := by positivity
  rw [lt_div_iff₀ h4n_pos]
  have halg : 4 * β + 4 * β ^ 2 - (1 + β) * (1 / (n : ℝ)) + β * (1 / (n : ℝ)) =
      ((β + β ^ 2) * (4 * (n : ℝ)) - 1) / (n : ℝ) := by
    field_simp [hn_pos.ne']
    ring
  rw [halg, div_lt_iff₀ hn_pos, zero_mul, sub_lt_zero]

end Papers.arxiv_2211_06391
