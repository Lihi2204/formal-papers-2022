module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Favaro, Sandra Fortini, Stefano
   Peluchetti, "Large-width asymptotics for ReLU neural networks with $\alpha$-Stable
   initializations", arXiv:2206.08065 (v1), https://arxiv.org/abs/2206.08065. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.MultivariateStable
public import Papers.arxiv_2206_08065.Defs
public import Papers.arxiv_2206_08065.Initialization
import PaperLib.Probability.CentralLimitTheorem.LogStableCLT
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.RegularVariation.LogTail
import TauCeti.Probability.Distributions.Stable.Asymptotics
import TauCeti.Probability.Distributions.Stable.Operations

/-!
# Large-width prior limit of $\alpha$-stable ReLU neural networks

This module formalizes Section 2 (`sec2`, lines 236–283) and Appendix B.1 (`proofTh1`, lines
502–690) of Favaro, Fortini, and Peluchetti (`arXiv:2206.08065v1`):

* `priorColPos`, `priorColNeg`, `unitDiracPair`, `priorSpectralMeasure`: the discrete symmetric
  spectral measure $\Gamma_X$ supported on the normalized positive and negative input columns.
* `isSymmetricSpectralMeasure_priorSpectralMeasure`,
  `multivariateStableExponent_priorSpectralMeasure`: symmetry, sphere concentration, and the
  explicit characteristic exponent formula for $\mathrm{St}_k(\alpha, \Gamma_X)$.
* `hasLaw_inner_of_hasLaw_multivariateStableMeasure`,
  `hasLaw_coord_of_hasLaw_multivariateStableMeasure`, `hasLaw_coord_priorSpectralMeasure`:
  coordinate marginal scale
  $\sigma_r = (\int |\langle 1_r, s\rangle|^\alpha\,\mathrm{d}\Gamma(s))^{1/\alpha}$
  (`FFP_ntk.tex`, lines 236–239).
* `teo_priorlimit`, `teo_priorlimit_shared`: Theorem 1, showing that
  the $(m \log m)^{-1/\alpha}$-rescaled shallow ReLU neural network converges in distribution to
  $\mathrm{St}_k(\alpha, \Gamma_X)$ for every input configuration $X$ and every $\alpha \in (0, 2)$.

## Source correspondence

* Section 2 (`sec2`, lines 236–239): `hasLaw_coord_of_hasLaw_multivariateStableMeasure`,
  `hasLaw_coord_priorSpectralMeasure`.
* Section 2 (`sec2`, lines 256–283) and Appendix B.1 (`proofTh1`, lines 502–690):
  `priorColPos`, `priorColNeg`, `unitDiracPair`, `priorSpectralMeasure`,
  `isSymmetricSpectralMeasure_priorSpectralMeasure`,
  `multivariateStableExponent_priorSpectralMeasure`, `teo_priorlimit`, `teo_priorlimit_shared`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_08065

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### 1. Prior Spectral Measure $\Gamma_X$ and Characteristic Exponent -/

section SpectralMeasure

/-- Positive input column vector `[x_{ji} I(x_{ji} > 0)]_j` in `EuclideanSpace ℝ (Fin k)`. -/
def priorColPos {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun j ↦ if 0 < X j i then X j i else 0)

/-- Unapplied definition of `priorColPos`. -/
theorem priorColPos_def {d k : ℕ} :
    @priorColPos d k =
      fun X i ↦ WithLp.toLp 2 (fun j ↦ if 0 < X j i then X j i else 0) := by
  rfl

@[simp]
theorem priorColPos_apply {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    (i : Fin d) (j : Fin k) :
    priorColPos X i j = if 0 < X j i then X j i else 0 := by
  rfl

/-- Coordinatewise formula `priorColPos X i j = relu (X j i)`. -/
theorem priorColPos_apply_eq_relu {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    (i : Fin d) (j : Fin k) :
    priorColPos X i j = relu (X j i) := by
  rw [priorColPos_apply, relu_eq_ite]

/-- Negative input column vector `[x_{ji} I(x_{ji} < 0)]_j` in `EuclideanSpace ℝ (Fin k)`. -/
def priorColNeg {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun j ↦ if X j i < 0 then X j i else 0)

/-- Unapplied definition of `priorColNeg`. -/
theorem priorColNeg_def {d k : ℕ} :
    @priorColNeg d k =
      fun X i ↦ WithLp.toLp 2 (fun j ↦ if X j i < 0 then X j i else 0) := by
  rfl

@[simp]
theorem priorColNeg_apply {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    (i : Fin d) (j : Fin k) :
    priorColNeg X i j = if X j i < 0 then X j i else 0 := by
  rfl

/-- Coordinatewise formula `priorColNeg X i j = -relu (-X j i)`. -/
theorem priorColNeg_apply_eq_neg_relu {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    (i : Fin d) (j : Fin k) :
    priorColNeg X i j = -relu (-X j i) := by
  rw [priorColNeg_apply, relu_eq_ite]
  rcases lt_or_ge (X j i) 0 with h | h
  · have hpos : 0 < -(X j i) := neg_pos.mpr h
    simp [h, hpos]
  · have hnot : ¬X j i < 0 := not_lt.mpr h
    have hnot' : ¬0 < -(X j i) := not_lt.mpr (neg_nonpos.mpr h)
    simp [hnot, hnot']

/-- Symmetric normalized Dirac pair `δ_{v/‖v‖} + δ_{-v/‖v‖}` (or `0` when `v = 0`). -/
def unitDiracPair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (v : E) : Measure E := by
  classical
  exact if v = 0 then 0 else Measure.dirac (‖v‖⁻¹ • v) + Measure.dirac (-(‖v‖⁻¹ • v))

/-- Unapplied definition of `unitDiracPair`. -/
theorem unitDiracPair_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] :
    @unitDiracPair E _ _ _ = fun v ↦
      @ite (Measure E) (v = 0) (Classical.propDecidable (v = 0)) 0
        (Measure.dirac (‖v‖⁻¹ • v) + Measure.dirac (-(‖v‖⁻¹ • v))) := by
  rfl

@[simp]
theorem unitDiracPair_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] :
    unitDiracPair (0 : E) = 0 := by
  classical
  simp [unitDiracPair]

theorem unitDiracPair_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {v : E} (hv : v ≠ 0) :
    unitDiracPair v = Measure.dirac (‖v‖⁻¹ • v) + Measure.dirac (-(‖v‖⁻¹ • v)) := by
  classical
  simp [unitDiracPair, hv]

/-- `unitDiracPair v` is always a symmetric spectral measure on `E`. -/
theorem unitDiracPair_isSymmetricSpectralMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableNeg E] (v : E) :
    IsSymmetricAmbientSpectralMeasure (unitDiracPair v) := by
  by_cases hv : v = 0
  · rw [hv, unitDiracPair_zero]
    exact isSymmetricAmbientSpectralMeasure_zero
  · rw [unitDiracPair_of_ne_zero hv]
    refine isSymmetricAmbientSpectralMeasure_dirac_add_neg ?_
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Spectral measure `\Gamma_X` of the infinitely wide ReLU neural network prior
(`FFP_ntk.tex`, lines 263–281). -/
def priorSpectralMeasure {d k : ℕ} (α : ℝ) (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin k)) :=
  ENNReal.ofReal (twoSidedStableTailConst α / 4) •
    ∑ i : Fin d,
      (ENNReal.ofReal (‖priorColPos X i‖ ^ α) • unitDiracPair (priorColPos X i) +
        ENNReal.ofReal (‖priorColNeg X i‖ ^ α) • unitDiracPair (priorColNeg X i))

/-- Unapplied definition of `priorSpectralMeasure`. -/
theorem priorSpectralMeasure_def {d k : ℕ} (α : ℝ) :
    @priorSpectralMeasure d k α = fun X ↦
      ENNReal.ofReal (twoSidedStableTailConst α / 4) •
        ∑ i : Fin d,
          (ENNReal.ofReal (‖priorColPos X i‖ ^ α) • unitDiracPair (priorColPos X i) +
            ENNReal.ofReal (‖priorColNeg X i‖ ^ α) • unitDiracPair (priorColNeg X i)) := by
  rfl

private lemma isSymmetricSpectralMeasure_finset_sum {E ι : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [MeasurableNeg E] (s : Finset ι) (μ : ι → Measure E)
    (hμ : ∀ i ∈ s, IsSymmetricAmbientSpectralMeasure (μ i)) :
    IsSymmetricAmbientSpectralMeasure (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isSymmetricAmbientSpectralMeasure_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hμ a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hμ i (Finset.mem_insert_of_mem hi))

/-- For `α ∈ (0, 2)`, `priorSpectralMeasure α X` is a symmetric finite spectral measure on
`EuclideanSpace ℝ (Fin k)`. -/
theorem isSymmetricSpectralMeasure_priorSpectralMeasure {d k : ℕ} {α : ℝ}
    (hα : α ∈ Set.Ioo 0 2) (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    IsSymmetricAmbientSpectralMeasure (priorSpectralMeasure α X) := by
  rw [priorSpectralMeasure_def]
  have hc : 0 ≤ twoSidedStableTailConst α / 4 :=
    div_nonneg (twoSidedStableTailConst_pos hα).le (by norm_num)
  rw [← Real.coe_toNNReal _ hc]
  refine IsSymmetricAmbientSpectralMeasure.smul ?_ _
  refine isSymmetricSpectralMeasure_finset_sum Finset.univ _ fun i _ ↦ ?_
  have hp : 0 ≤ ‖priorColPos X i‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
  have hn : 0 ≤ ‖priorColNeg X i‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.coe_toNNReal _ hp, ← Real.coe_toNNReal _ hn]
  exact ((unitDiracPair_isSymmetricSpectralMeasure _).smul _).add
    ((unitDiracPair_isSymmetricSpectralMeasure _).smul _)

private lemma integrable_abs_inner_rpow_of_isSpectral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {α : ℝ} (hα : 0 < α)
    {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) (u : E) :
    Integrable (fun s : E ↦ |⟪u, s⟫_ℝ| ^ α) Γ := by
  have := hΓ.isFiniteMeasure
  refine (integrable_const (‖u‖ ^ α)).mono' (by fun_prop) ?_
  filter_upwards [hΓ.ae_norm_eq_one] with s hs
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow (abs_nonneg _) (by simpa [hs] using abs_real_inner_le_norm u s) hα.le

private lemma integral_abs_inner_rpow_smul_unitDiracPair {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {α : ℝ} (hα : 0 < α)
    (v u : E) :
    ∫ s, |⟪u, s⟫_ℝ| ^ α ∂(ENNReal.ofReal (‖v‖ ^ α) • unitDiracPair v) =
      2 * |⟪u, v⟫_ℝ| ^ α := by
  by_cases hv : v = 0
  · subst hv
    simp [Real.zero_rpow hα.ne']
  · rw [unitDiracPair_of_ne_zero hv, integral_smul_measure,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _), smul_eq_mul]
    have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hunit : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_pos.ne']
    have hint1 : Integrable (fun s : E ↦ |⟪u, s⟫_ℝ| ^ α) (Measure.dirac (‖v‖⁻¹ • v)) :=
      integrable_abs_inner_rpow_of_isSpectral hα (isAmbientSpectralMeasure_dirac hunit) u
    have hint2 : Integrable (fun s : E ↦ |⟪u, s⟫_ℝ| ^ α) (Measure.dirac (-(‖v‖⁻¹ • v))) :=
      integrable_abs_inner_rpow_of_isSpectral hα
        (isAmbientSpectralMeasure_dirac (by simpa using hunit)) u
    rw [integral_add_measure hint1 hint2, integral_dirac, integral_dirac]
    have hneg : |⟪u, -(‖v‖⁻¹ • v)⟫_ℝ| = |⟪u, ‖v‖⁻¹ • v⟫_ℝ| := by
      rw [inner_neg_right, abs_neg]
    have hin : |⟪u, ‖v‖⁻¹ • v⟫_ℝ| = ‖v‖⁻¹ * |⟪u, v⟫_ℝ| := by
      rw [real_inner_smul_right, abs_mul, abs_of_nonneg (inv_nonneg.mpr hnorm_pos.le)]
    rw [hneg, ← two_mul, hin, Real.mul_rpow (inv_nonneg.mpr hnorm_pos.le) (abs_nonneg _),
      show (‖v‖ ^ α) * (2 * ((‖v‖⁻¹ ^ α) * |⟪u, v⟫_ℝ| ^ α)) =
        2 * (((‖v‖ ^ α) * (‖v‖⁻¹ ^ α)) * |⟪u, v⟫_ℝ| ^ α) by ring,
      ← Real.mul_rpow hnorm_pos.le (inv_nonneg.mpr hnorm_pos.le),
      mul_inv_cancel₀ hnorm_pos.ne', Real.one_rpow, one_mul]

private lemma integrable_finset_sum_measure {E ι : Type*} [MeasurableSpace E]
    {f : E → ℝ} (s : Finset ι) (μ : ι → Measure E) (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure {E ι : Type*} [MeasurableSpace E]
    {f : E → ℝ} (s : Finset ι) (μ : ι → Measure E)
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_measure s μ fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma inner_priorColPos {d k : ℕ} (u : EuclideanSpace ℝ (Fin k))
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ⟪u, priorColPos X i⟫_ℝ = ∑ j : Fin k, u j * relu (X j i) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, priorColPos_apply_eq_relu, mul_comm]

private lemma inner_priorColNeg {d k : ℕ} (u : EuclideanSpace ℝ (Fin k))
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ⟪u, priorColNeg X i⟫_ℝ = -∑ j : Fin k, u j * relu (-X j i) := by
  rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, priorColNeg_apply_eq_neg_relu]
  ring

/-- Moment integral `∫ |⟪u, s⟫|^α dΓ_X(s)` for `α ∈ (0, 2)`. -/
theorem integral_abs_inner_rpow_priorSpectralMeasure {d k : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin k)) :
    ∫ s, |⟪u, s⟫_ℝ| ^ α ∂(priorSpectralMeasure α X) =
      (twoSidedStableTailConst α / 2) *
        ∑ i : Fin d,
          (|∑ j : Fin k, u j * relu (X j i)| ^ α +
            |∑ j : Fin k, u j * relu (-X j i)| ^ α) := by
  have hint_unit : ∀ v : EuclideanSpace ℝ (Fin k),
      Integrable (fun s ↦ |⟪u, s⟫_ℝ| ^ α) (ENNReal.ofReal (‖v‖ ^ α) • unitDiracPair v) := by
    intro v
    have hsm : IsAmbientSpectralMeasure ((‖v‖ ^ α).toNNReal • unitDiracPair v) :=
      (unitDiracPair_isSymmetricSpectralMeasure v).isAmbientSpectralMeasure.smul _
    have hpow : ENNReal.ofReal (‖v‖ ^ α) = ((‖v‖ ^ α).toNNReal : ℝ≥0∞) := rfl
    rw [hpow]
    exact integrable_abs_inner_rpow_of_isSpectral hα.1 hsm u
  rw [priorSpectralMeasure_def, integral_smul_measure,
    ENNReal.toReal_ofReal (div_nonneg (twoSidedStableTailConst_pos hα).le (by norm_num)),
    smul_eq_mul, integral_finset_sum_measure Finset.univ _ fun i _ ↦
      (hint_unit _).add_measure (hint_unit _)]
  have hsum_eq :
      ∑ i : Fin d,
        ∫ s, |⟪u, s⟫_ℝ| ^ α ∂(ENNReal.ofReal (‖priorColPos X i‖ ^ α) •
          unitDiracPair (priorColPos X i) +
          ENNReal.ofReal (‖priorColNeg X i‖ ^ α) • unitDiracPair (priorColNeg X i)) =
      2 * ∑ i : Fin d,
        (|∑ j : Fin k, u j * relu (X j i)| ^ α +
          |∑ j : Fin k, u j * relu (-X j i)| ^ α) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_add_measure (hint_unit _) (hint_unit _),
      integral_abs_inner_rpow_smul_unitDiracPair hα.1,
      integral_abs_inner_rpow_smul_unitDiracPair hα.1,
      inner_priorColPos, inner_priorColNeg, abs_neg]
    ring
  rw [hsum_eq]
  ring

/-- Exact multivariate $\alpha$-stable characteristic exponent `Ψ_{α, Γ_X}(u)` for
`α ∈ (0, 2)` (`FFP_ntk.tex`, lines 234–235, 263–281). -/
theorem multivariateStableExponent_priorSpectralMeasure {d k : ℕ} {α : ℝ}
    (hα : α ∈ Set.Ioo 0 2) (X : Fin k → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin k)) :
    multivariateStableExponent α (priorSpectralMeasure α X) u =
      -((twoSidedStableTailConst α / 2) *
          ∑ i : Fin d,
            (|∑ j : Fin k, u j * relu (X j i)| ^ α +
              |∑ j : Fin k, u j * relu (-X j i)| ^ α) : ℝ) := by
  rw [multivariateStableExponent_of_isSymmetric hα.1
    (isSymmetricSpectralMeasure_priorSpectralMeasure hα X) u,
    integral_abs_inner_rpow_priorSpectralMeasure hα X u]

/-- Characteristic function of `multivariateStableMeasure α (priorSpectralMeasure α X)`. -/
theorem charFun_multivariateStableMeasure_priorSpectralMeasure {d k : ℕ} {α : ℝ}
    (hα : α ∈ Set.Ioo 0 2) (X : Fin k → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin k)) :
    charFun (multivariateStableMeasure α (priorSpectralMeasure α X)) u =
      Complex.exp
        (-((twoSidedStableTailConst α / 2) *
          ∑ i : Fin d,
            (|∑ j : Fin k, u j * relu (X j i)| ^ α +
              |∑ j : Fin k, u j * relu (-X j i)| ^ α) : ℝ)) := by
  rw [charFun_multivariateStableMeasure hα
    (isSymmetricSpectralMeasure_priorSpectralMeasure hα X).isAmbientSpectralMeasure u,
    multivariateStableExponent_priorSpectralMeasure hα X u]

end SpectralMeasure

/-! ### 2. Coordinate Marginal Scale (`FFP_ntk.tex`, lines 236–239) -/

section CoordinateMarginals

private lemma charFun_stableMeasure_zero_skew {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (s : ℝ≥0) (t : ℝ) :
    charFun (TauCeti.Probability.stableMeasure α 0 s 0) t =
      Complex.exp (-((|(s : ℝ) * t| ^ α : ℝ) : ℂ)) := by
  rw [TauCeti.Probability.charFun_stableMeasure (β := 0) ⟨hα.1, hα.2.le⟩ (by norm_num) s 0 t]
  simp only [zero_mul, Complex.ofReal_zero, zero_add]
  by_cases hst : (s : ℝ) * t = 0
  · rw [hst, TauCeti.Probability.stableCharacteristicExponent_zero, abs_zero,
      Real.zero_rpow hα.1.ne', Complex.ofReal_zero, neg_zero]
  · by_cases hα1 : α = 1
    · subst hα1
      rw [TauCeti.Probability.stableCharacteristicExponent_one, Real.rpow_one]
      simp
    · rw [TauCeti.Probability.stableCharacteristicExponent_of_ne_one_of_ne_zero hα1 0 hst]
      simp

/-- Every one-dimensional inner-product projection `⟪S, u⟫` of a symmetric multivariate
`α`-stable random vector `S ~ St_E(α, Γ)` has law `stableMeasure α 0 σ_u 0` with scale
`σ_u = (∫ |⟪u, s⟫|^α dΓ(s)) ^ (1 / α)`. -/
theorem hasLaw_inner_of_hasLaw_multivariateStableMeasure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {S : Ω' → E} {α : ℝ} (hα : α ∈ Set.Ioo 0 2) {Γ : Measure E}
    (hΓ : IsSymmetricAmbientSpectralMeasure Γ)
    (hS : HasLaw S (multivariateStableMeasure α Γ) P') (u : E) :
    HasLaw (fun ω' ↦ ⟪S ω', u⟫_ℝ)
      (TauCeti.Probability.stableMeasure α 0
        ((∫ s, |⟪u, s⟫_ℝ| ^ α ∂Γ) ^ (1 / α)).toNNReal 0) P' := by
  have hm : Measurable (fun x : E ↦ ⟪x, u⟫_ℝ) :=
    (continuous_id.inner continuous_const).measurable
  refine ⟨hm.comp_aemeasurable hS.aemeasurable, ?_⟩
  have hmap : P'.map (fun ω' ↦ ⟪S ω', u⟫_ℝ) =
      (multivariateStableMeasure α Γ).map (fun x : E ↦ ⟪x, u⟫_ℝ) := by
    change P'.map ((fun x : E ↦ ⟪x, u⟫_ℝ) ∘ S) = _
    rw [← hm.aemeasurable.map_map_of_aemeasurable hS.aemeasurable, hS.map_eq]
  rw [hmap]
  have _hprob : IsProbabilityMeasure ((multivariateStableMeasure α Γ).map
      (fun x : E ↦ ⟪x, u⟫_ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
  have hcf_eq :
      ∫ x : E, Complex.exp ((t : ℂ) * (⟪x, u⟫_ℝ : ℂ) * Complex.I)
          ∂(multivariateStableMeasure α Γ) =
        charFun (multivariateStableMeasure α Γ) (t • u) := by
    rw [charFun_apply]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [real_inner_smul_right, Complex.ofReal_mul, mul_assoc]
  let I : ℝ := ∫ s, |⟪u, s⟫_ℝ| ^ α ∂Γ
  have hI : 0 ≤ I := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  let σ : ℝ≥0 := (I ^ (1 / α)).toNNReal
  have hσ_coe : (σ : ℝ) = I ^ (1 / α) :=
    Real.coe_toNNReal _ (Real.rpow_nonneg hI _)
  have hσ_rpow : (σ : ℝ) ^ α = I := by
    rw [hσ_coe, ← Real.rpow_mul hI, one_div_mul_cancel hα.1.ne', Real.rpow_one]
  have hint_t : ∫ s, |⟪t • u, s⟫_ℝ| ^ α ∂Γ = |(σ : ℝ) * t| ^ α := by
    simp_rw [real_inner_smul_left, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
      integral_const_mul]
    change |t| ^ α * I = _
    rw [← hσ_rpow, abs_of_nonneg (NNReal.coe_nonneg σ), mul_comm]
  rw [hcf_eq, charFun_multivariateStableMeasure hα hΓ.isAmbientSpectralMeasure (t • u),
    multivariateStableExponent_of_isSymmetric hα.1 hΓ (t • u), hint_t,
    charFun_stableMeasure_zero_skew hα σ t]

/-- Coordinate marginal scale (`FFP_ntk.tex`, lines 236–239): if `S` has law
`multivariateStableMeasure α Γ` with `hΓ : IsSymmetricAmbientSpectralMeasure Γ`, then each
coordinate `S · r` has law `stableMeasure α 0 σ_r 0` with
`σ_r = (∫ |⟪EuclideanSpace.single r 1, s⟫|^α dΓ(s)) ^ (1 / α)`. -/
theorem hasLaw_coord_of_hasLaw_multivariateStableMeasure {k : ℕ}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {S : Ω' → EuclideanSpace ℝ (Fin k)} {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    {Γ : Measure (EuclideanSpace ℝ (Fin k))} (hΓ : IsSymmetricAmbientSpectralMeasure Γ)
    (hS : HasLaw S (multivariateStableMeasure α Γ) P') (r : Fin k) :
    HasLaw (fun ω' ↦ S ω' r)
      (TauCeti.Probability.stableMeasure α 0
        ((∫ s, |⟪EuclideanSpace.single r (1 : ℝ), s⟫_ℝ| ^ α ∂Γ) ^ (1 / α)).toNNReal 0) P' := by
  simpa only [EuclideanSpace.inner_single_right, conj_trivial, one_mul] using
    hasLaw_inner_of_hasLaw_multivariateStableMeasure hα hΓ hS
      (EuclideanSpace.single r (1 : ℝ))

/-- Coordinate marginal scale specialized to the prior spectral measure `priorSpectralMeasure α X`
(`FFP_ntk.tex`, lines 236–239). -/
theorem hasLaw_coord_priorSpectralMeasure {d k : ℕ}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {S : Ω' → EuclideanSpace ℝ (Fin k)} {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (X : Fin k → EuclideanSpace ℝ (Fin d))
    (hS : HasLaw S (multivariateStableMeasure α (priorSpectralMeasure α X)) P') (r : Fin k) :
    HasLaw (fun ω' ↦ S ω' r)
      (TauCeti.Probability.stableMeasure α 0
        ((∫ s, |⟪EuclideanSpace.single r (1 : ℝ), s⟫_ℝ| ^ α
          ∂(priorSpectralMeasure α X)) ^ (1 / α)).toNNReal 0) P' :=
  hasLaw_coord_of_hasLaw_multivariateStableMeasure hα
    (isSymmetricSpectralMeasure_priorSpectralMeasure hα X) hS r

/-- Closed-form coordinate marginal scale for `priorSpectralMeasure α X`. -/
theorem coordScale_priorSpectralMeasure {d k : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (r : Fin k) :
    (∫ s, |⟪EuclideanSpace.single r (1 : ℝ), s⟫_ℝ| ^ α ∂(priorSpectralMeasure α X)) ^
        (1 / α) =
      ((twoSidedStableTailConst α / 2) * ∑ i : Fin d, |X r i| ^ α) ^ (1 / α) := by
  rw [integral_abs_inner_rpow_priorSpectralMeasure hα X (EuclideanSpace.single r (1 : ℝ))]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpos : ∑ j : Fin k, (EuclideanSpace.single r (1 : ℝ)) j * relu (X j i) = relu (X r i) := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hr
      exact (hr (Finset.mem_univ r)).elim
  have hneg : ∑ j : Fin k, (EuclideanSpace.single r (1 : ℝ)) j * relu (-X j i) =
      relu (-X r i) := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hr
      exact (hr (Finset.mem_univ r)).elim
  rw [hpos, hneg]
  rcases le_total 0 (X r i) with h | h
  · rw [relu_of_nonneg h, relu_of_nonpos (neg_nonpos.mpr h), abs_zero,
      Real.zero_rpow hα.1.ne', add_zero, abs_of_nonneg h]
  · rw [relu_of_nonpos h, relu_of_nonneg (neg_nonneg.mpr h), abs_zero,
      Real.zero_rpow hα.1.ne', zero_add, abs_of_nonpos h, abs_of_nonneg (neg_nonneg.mpr h)]

end CoordinateMarginals

/-! ### 3. Theorem 1 (`teo_priorlimit`): Large-Width Prior Limit -/

section Theorem1

private def priorInnerPhi {d k : ℕ} (u : EuclideanSpace ℝ (Fin k))
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin k, u j * relu ⟪v, X j⟫_ℝ

private lemma continuous_priorInnerPhi {d k : ℕ} (u : EuclideanSpace ℝ (Fin k))
    (X : Fin k → EuclideanSpace ℝ (Fin d)) : Continuous (priorInnerPhi u X) := by
  unfold priorInnerPhi
  fun_prop

private lemma priorInnerPhi_zero {d k : ℕ} (u : EuclideanSpace ℝ (Fin k))
    (X : Fin k → EuclideanSpace ℝ (Fin d)) : priorInnerPhi u X 0 = 0 := by
  simp [priorInnerPhi]

private lemma priorInnerPhi_smul_single_nonneg {d k : ℕ} (u : EuclideanSpace ℝ (Fin k))
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (l : Fin d) {t : ℝ} (ht : 0 ≤ t) :
    priorInnerPhi u X (t • EuclideanSpace.single l (1 : ℝ)) =
      t * ∑ j : Fin k, u j * relu (X j l) := by
  simp only [priorInnerPhi, real_inner_smul_left, EuclideanSpace.inner_single_left,
    conj_trivial, one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [relu_mul_of_nonneg ht]
  ring

private lemma priorInnerPhi_smul_single_nonpos {d k : ℕ} (u : EuclideanSpace ℝ (Fin k))
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (l : Fin d) {t : ℝ} (ht : t ≤ 0) :
    priorInnerPhi u X (t • EuclideanSpace.single l (1 : ℝ)) =
      (-t) * ∑ j : Fin k, u j * relu (-X j l) := by
  simp only [priorInnerPhi, real_inner_smul_left, EuclideanSpace.inner_single_left,
    conj_trivial, one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul : t * (X j) l = (-t) * -(X j) l := by ring
  rw [hmul, relu_mul_of_nonneg (neg_nonneg.mpr ht)]
  ring

private lemma abs_priorInnerPhi_sub_le {d k : ℕ} (u : EuclideanSpace ℝ (Fin k))
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (v w : EuclideanSpace ℝ (Fin d)) :
    |priorInnerPhi u X v - priorInnerPhi u X w| ≤
      (∑ j : Fin k, |u j| * ‖X j‖) * ‖v - w‖ := by
  calc |priorInnerPhi u X v - priorInnerPhi u X w|
      = |∑ j : Fin k, u j * (relu ⟪v, X j⟫_ℝ - relu ⟪w, X j⟫_ℝ)| := by
          simp only [priorInnerPhi, ← Finset.sum_sub_distrib, mul_sub]
    _ ≤ ∑ j : Fin k, |u j * (relu ⟪v, X j⟫_ℝ - relu ⟪w, X j⟫_ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin k, |u j| * (‖v - w‖ * ‖X j‖) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact (abs_relu_sub_relu_le _ _).trans
            (by rw [← inner_sub_left]; exact abs_real_inner_le_norm (v - w) (X j))
    _ = (∑ j : Fin k, |u j| * ‖X j‖) * ‖v - w‖ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma norm_single_one_le {d : ℕ} (l : Fin d) :
    ‖EuclideanSpace.single l (1 : ℝ)‖ ≤ 1 := by
  have hsq : ‖EuclideanSpace.single l (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_eq_single l]
    · simp
    · intro m _ hm
      simp [hm]
    · intro hl
      exact (hl (Finset.mem_univ l)).elim
  nlinarith [norm_nonneg (EuclideanSpace.single l (1 : ℝ))]

private lemma euclideanSpace_eq_sum_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ l : Fin d, (v l) • EuclideanSpace.single l (1 : ℝ) := by
  apply WithLp.ofLp_injective 2
  funext m
  have hsum : ∀ s : Finset (Fin d),
      (WithLp.ofLp (∑ l ∈ s, (v l) • EuclideanSpace.single l (1 : ℝ))) m =
        ∑ l ∈ s, (v l) * (EuclideanSpace.single l (1 : ℝ)) m := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change (v a) * (EuclideanSpace.single a (1 : ℝ)) m +
        (WithLp.ofLp (∑ l ∈ s, (v l) • EuclideanSpace.single l (1 : ℝ))) m = _
      rw [ih]
  rw [hsum Finset.univ, Finset.sum_eq_single m]
  · simp
  · intro l _ hl
    simp [hl.symm]
  · intro hm
    exact (hm (Finset.mem_univ m)).elim

private lemma norm_euclideanSpace_le_sum_abs {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ≤ ∑ l : Fin d, |v l| := by
  conv_lhs => rw [euclideanSpace_eq_sum_single v]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (norm_single_one_le l)

private lemma norm_sub_single_le_sum_abs_erase {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (l : Fin d) :
    ‖v - (v l) • EuclideanSpace.single l (1 : ℝ)‖ ≤
      ∑ l' ∈ Finset.univ.erase l, |v l'| := by
  have hsub : v - (v l) • EuclideanSpace.single l (1 : ℝ) =
      ∑ l' ∈ Finset.univ.erase l, (v l') • EuclideanSpace.single l' (1 : ℝ) := by
    nth_rw 1 [euclideanSpace_eq_sum_single v]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l), add_sub_cancel_left]
  rw [hsub]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l' _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (norm_single_one_le l')

private lemma tendsto_rpow_mul_stableMeasure_Ioi_half {α : ℝ} (hα : α ∈ Set.Ioo 0 2) :
    Tendsto
      (fun r : ℝ ↦ r ^ α * (TauCeti.Probability.stableMeasure α 0 1 0).real (Set.Ioi r))
      atTop (𝓝 (twoSidedStableTailConst α / 2)) := by
  have h := TauCeti.Probability.tendsto_rpow_mul_stableMeasure_real_Ioi (β := 0) (s := 1)
    (m := 0) hα (by norm_num)
  simpa [twoSidedStableTailConst_def] using h

private lemma tendsto_rpow_mul_stableMeasure_Iio_neg_half {α : ℝ} (hα : α ∈ Set.Ioo 0 2) :
    Tendsto
      (fun r : ℝ ↦ r ^ α * (TauCeti.Probability.stableMeasure α 0 1 0).real (Set.Iio (-r)))
      atTop (𝓝 (twoSidedStableTailConst α / 2)) := by
  have h := TauCeti.Probability.tendsto_rpow_mul_stableMeasure_real_Iio_neg (β := 0) (s := 1)
    (m := 0) hα (by norm_num)
  simpa [twoSidedStableTailConst_def] using h

private lemma tendsto_rpow_mul_stableMeasure_mul_abs_gt_pos {α θ : ℝ}
    (hα : α ∈ Set.Ioo 0 2) (hθ : 0 < θ) (a : ℝ) :
    Tendsto
      (fun r : ℝ ↦
        r ^ α * (TauCeti.Probability.stableMeasure α 0 1 0).real {t : ℝ | θ * r < t * |a|})
      atTop (𝓝 ((twoSidedStableTailConst α / 2) * θ ^ (-α) * |a| ^ α)) := by
  by_cases ha : a = 0
  · subst ha
    simp only [abs_zero, mul_zero, Real.zero_rpow hα.1.ne']
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
    have hemp : {t : ℝ | θ * r < 0} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (mul_pos hθ hr).le
    dsimp only
    rw [hemp, measureReal_empty, mul_zero]
  · have ha_pos : 0 < |a| := abs_pos.mpr ha
    let c : ℝ := θ / |a|
    have hc : 0 < c := div_pos hθ ha_pos
    have hbase := (tendsto_rpow_mul_stableMeasure_Ioi_half hα).comp
      (tendsto_id.const_mul_atTop hc)
    have hlim := (tendsto_const_nhds (x := c ^ (-α))).mul hbase
    have hconst : c ^ (-α) * (twoSidedStableTailConst α / 2) =
        (twoSidedStableTailConst α / 2) * θ ^ (-α) * |a| ^ α := by
      dsimp only [c]
      rw [Real.div_rpow hθ.le ha_pos.le, Real.rpow_neg hθ.le, Real.rpow_neg ha_pos.le,
        div_eq_mul_inv, inv_inv]
      ring
    rw [hconst] at hlim
    refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
    have hset : {t : ℝ | θ * r < t * |a|} = Set.Ioi (c * r) := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_Ioi, c, div_mul_eq_mul_div]
      exact (div_lt_iff₀ ha_pos).symm
    dsimp only [Function.comp_apply, id_eq]
    rw [hset, Real.mul_rpow hc.le hr.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hc,
      neg_add_cancel, Real.rpow_zero, one_mul]

private lemma tendsto_rpow_mul_stableMeasure_mul_abs_gt_neg {α θ : ℝ}
    (hα : α ∈ Set.Ioo 0 2) (hθ : 0 < θ) (a : ℝ) :
    Tendsto
      (fun r : ℝ ↦
        r ^ α *
          (TauCeti.Probability.stableMeasure α 0 1 0).real {t : ℝ | θ * r < (-t) * |a|})
      atTop (𝓝 ((twoSidedStableTailConst α / 2) * θ ^ (-α) * |a| ^ α)) := by
  by_cases ha : a = 0
  · subst ha
    simp only [abs_zero, mul_zero, Real.zero_rpow hα.1.ne']
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
    have hemp : {t : ℝ | θ * r < 0} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (mul_pos hθ hr).le
    dsimp only
    rw [hemp, measureReal_empty, mul_zero]
  · have ha_pos : 0 < |a| := abs_pos.mpr ha
    let c : ℝ := θ / |a|
    have hc : 0 < c := div_pos hθ ha_pos
    have hbase := (tendsto_rpow_mul_stableMeasure_Iio_neg_half hα).comp
      (tendsto_id.const_mul_atTop hc)
    have hlim := (tendsto_const_nhds (x := c ^ (-α))).mul hbase
    have hconst : c ^ (-α) * (twoSidedStableTailConst α / 2) =
        (twoSidedStableTailConst α / 2) * θ ^ (-α) * |a| ^ α := by
      dsimp only [c]
      rw [Real.div_rpow hθ.le ha_pos.le, Real.rpow_neg hθ.le, Real.rpow_neg ha_pos.le,
        div_eq_mul_inv, inv_inv]
      ring
    rw [hconst] at hlim
    refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
    have hset : {t : ℝ | θ * r < (-t) * |a|} = Set.Iio (-(c * r)) := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_Iio, c, div_mul_eq_mul_div, lt_neg]
      exact (div_lt_iff₀ ha_pos).symm
    dsimp only [Function.comp_apply, id_eq]
    rw [hset, Real.mul_rpow hc.le hr.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hc,
      neg_add_cancel, Real.rpow_zero, one_mul]

private lemma tendsto_rpow_mul_stableMeasure_abs_gt_const {α δ : ℝ}
    (hα : α ∈ Set.Ioo 0 2) (hδ : 0 < δ) :
    Tendsto
      (fun r : ℝ ↦
        r ^ α * (TauCeti.Probability.stableMeasure α 0 1 0).real {t : ℝ | δ * r < |t|})
      atTop (𝓝 (δ ^ (-α) * twoSidedStableTailConst α)) := by
  have hbase := (tendsto_rpow_mul_stableMeasure_abs_gt hα).comp
    (tendsto_id.const_mul_atTop hδ)
  have hlim := (tendsto_const_nhds (x := δ ^ (-α))).mul hbase
  refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
  dsimp only [Function.comp_apply, id_eq]
  rw [Real.mul_rpow hδ.le hr.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hδ,
    neg_add_cancel, Real.rpow_zero, one_mul]

private lemma tendsto_stableMeasure_abs_gt_zero {α δ : ℝ}
    (hα : α ∈ Set.Ioo 0 2) (hδ : 0 < δ) :
    Tendsto
      (fun r : ℝ ↦ (TauCeti.Probability.stableMeasure α 0 1 0).real {t : ℝ | δ * r < |t|})
      atTop (𝓝 0) := by
  have h1 := tendsto_rpow_mul_stableMeasure_abs_gt_const hα hδ
  have h2 : Tendsto (fun r : ℝ ↦ r ^ (-α)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hα.1
  have hmul := h2.mul h1
  rw [zero_mul] at hmul
  refine hmul.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
  dsimp only
  rw [← mul_assoc, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul]

private lemma tendsto_stableMeasure_abs_le_one {α δ : ℝ}
    (hα : α ∈ Set.Ioo 0 2) (hδ : 0 < δ) :
    Tendsto
      (fun r : ℝ ↦ (TauCeti.Probability.stableMeasure α 0 1 0).real {t : ℝ | |t| ≤ δ * r})
      atTop (𝓝 1) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.stableMeasure α 0 1 0) :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure (β := 0) ⟨hα.1, hα.2.le⟩
      (by norm_num) 1 0
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_stableMeasure_abs_gt_zero hα hδ)
  rw [sub_zero] at h
  refine h.congr fun r ↦ ?_
  have hcompl : {t : ℝ | |t| ≤ δ * r} = {t : ℝ | δ * r < |t|}ᶜ := by
    ext t
    simp [not_lt]
  rw [hcompl, measureReal_compl (isOpen_lt continuous_const continuous_abs).measurableSet,
    probReal_univ]

private lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun r ↦ ∑ i ∈ s, f i r) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finset_prod_nhds {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun r ↦ ∏ i ∈ s, f i r) atTop (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_rpow_mul_pi_abs_priorInnerPhi_gt {d k : ℕ} {α : ℝ}
    (hα : α ∈ Set.Ioo 0 2) (u : EuclideanSpace ℝ (Fin k))
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    Tendsto
      (fun r : ℝ ↦
        r ^ α *
          (Measure.pi (fun _ : Fin d ↦ TauCeti.Probability.stableMeasure α 0 1 0)).real
            {v : Fin d → ℝ | r < |priorInnerPhi u X (WithLp.toLp 2 v)|})
      atTop
      (𝓝 ((twoSidedStableTailConst α / 2) *
        ∑ l : Fin d,
          (|∑ j : Fin k, u j * relu (X j l)| ^ α +
            |∑ j : Fin k, u j * relu (-X j l)| ^ α))) := by
  let σS := TauCeti.Probability.stableMeasure α 0 1 0
  let _ : IsProbabilityMeasure σS :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure (β := 0) ⟨hα.1, hα.2.le⟩
      (by norm_num) 1 0
  let πd : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d ↦ σS)
  let _ : IsProbabilityMeasure πd := inferInstance
  let aPos : Fin d → ℝ := fun l ↦ ∑ j : Fin k, u j * relu (X j l)
  let aNeg : Fin d → ℝ := fun l ↦ ∑ j : Fin k, u j * relu (-X j l)
  let L : ℝ := (twoSidedStableTailConst α / 2) * ∑ l : Fin d, (|aPos l| ^ α + |aNeg l| ^ α)
  have hind : iIndepFun (fun (l : Fin d) (v : Fin d → ℝ) ↦ v l) πd :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hlaw : ∀ l : Fin d, HasLaw (fun v : Fin d → ℝ ↦ v l) σS πd := fun l ↦
    ⟨(measurable_pi_apply l).aemeasurable, (measurePreserving_eval (fun _ ↦ σS) l).map_eq⟩
  have hprod_inter : ∀ (T : Fin d → Set ℝ), (∀ l, MeasurableSet (T l)) →
      πd.real (⋂ l : Fin d, {v : Fin d → ℝ | v l ∈ T l}) = ∏ l : Fin d, σS.real (T l) := by
    intro T hT
    have hinter := hind.meas_iInter (s := fun l ↦ (fun v : Fin d → ℝ ↦ v l) ⁻¹' T l)
      (fun l ↦ ⟨T l, hT l, rfl⟩)
    change (πd (⋂ l : Fin d, (fun v : Fin d → ℝ ↦ v l) ⁻¹' T l)).toReal =
      ∏ l : Fin d, σS.real (T l)
    rw [hinter, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [← measureReal_def, ← (hlaw l).map_eq, map_measureReal_apply (measurable_pi_apply l) (hT l)]
  have hsingle_coord : ∀ (l : Fin d) (T : Set ℝ), MeasurableSet T →
      πd.real {v : Fin d → ℝ | v l ∈ T} = σS.real T := fun l T hT ↦ by
    rw [← (hlaw l).map_eq, map_measureReal_apply (measurable_pi_apply l) hT]
    rfl
  let Mφ : ℝ := ∑ j : Fin k, |u j| * ‖X j‖
  let Md : ℝ := (d : ℝ) * Mφ + 1
  let Ma : ℝ := 1 + ∑ l : Fin d, (|aPos l| + |aNeg l|)
  have hMd_ge : 1 ≤ Md := by
    have h1 : 0 ≤ (d : ℝ) * Mφ := mul_nonneg (Nat.cast_nonneg d)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _))
    linarith
  have hMa_ge : 1 ≤ Ma := by
    have h1 : 0 ≤ ∑ l : Fin d, (|aPos l| + |aNeg l|) :=
      Finset.sum_nonneg fun l _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  have haPos_le : ∀ l : Fin d, |aPos l| ≤ Ma := fun l ↦ by
    have h1 : |aPos l| ≤ ∑ l' : Fin d, (|aPos l'| + |aNeg l'|) :=
      (le_add_of_nonneg_right (abs_nonneg (aNeg l))).trans
        (Finset.single_le_sum (fun l' _ ↦ add_nonneg (abs_nonneg (aPos l')) (abs_nonneg (aNeg l')))
          (Finset.mem_univ l))
    linarith
  have haNeg_le : ∀ l : Fin d, |aNeg l| ≤ Ma := fun l ↦ by
    have h1 : |aNeg l| ≤ ∑ l' : Fin d, (|aPos l'| + |aNeg l'|) :=
      (le_add_of_nonneg_left (abs_nonneg (aPos l))).trans
        (Finset.single_le_sum (fun l' _ ↦ add_nonneg (abs_nonneg (aPos l')) (abs_nonneg (aNeg l')))
          (Finset.mem_univ l))
    linarith
  rw [Metric.tendsto_nhds]
  intro η hη
  have hcont_hi : ContinuousAt (fun ε : ℝ ↦ (1 - ε) ^ (-α) * L) 0 :=
    (ContinuousAt.rpow_const (continuousAt_const.sub continuousAt_id)
      (Or.inl (by norm_num))).mul continuousAt_const
  have hcont_lo : ContinuousAt (fun ε : ℝ ↦ (1 + ε) ^ (-α) * L) 0 :=
    (ContinuousAt.rpow_const (continuousAt_const.add continuousAt_id)
      (Or.inl (by norm_num))).mul continuousAt_const
  obtain ⟨ε₁, hε₁, hbd_hi⟩ := Metric.tendsto_nhds_nhds.mp hcont_hi (η / 2) (half_pos hη)
  obtain ⟨ε₂, hε₂, hbd_lo⟩ := Metric.tendsto_nhds_nhds.mp hcont_lo (η / 2) (half_pos hη)
  let ε : ℝ := min (1 / 4) (min (ε₁ / 2) (ε₂ / 2))
  have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min (half_pos hε₁) (half_pos hε₂))
  have hε_lt : ε < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have h1mε_pos : 0 < 1 - ε := by linarith
  have h1pε_pos : 0 < 1 + ε := by linarith
  have hL_hi : (1 - ε) ^ (-α) * L < L + η / 2 := by
    have hd := hbd_hi (show dist ε 0 < ε₁ by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε₁)))
    dsimp only at hd
    rw [sub_zero, Real.one_rpow, one_mul, Real.dist_eq, abs_lt] at hd
    linarith [hd.2]
  have hL_lo : L - η / 2 < (1 + ε) ^ (-α) * L := by
    have hd := hbd_lo (show dist ε 0 < ε₂ by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hε₂)))
    dsimp only at hd
    rw [add_zero, Real.one_rpow, one_mul, Real.dist_eq, abs_lt] at hd
    linarith [hd.1]
  let δ : ℝ := min (ε / (2 * Md)) (1 / (2 * Ma))
  have hδ_pos : 0 < δ := lt_min (div_pos hε_pos (by linarith)) (div_pos one_pos (by linarith))
  have hδMd : δ * Md ≤ ε / 2 := by
    calc δ * Md ≤ (ε / (2 * Md)) * Md := mul_le_mul_of_nonneg_right (min_le_left _ _)
          (by linarith)
      _ = ε / 2 := by field_simp [(by linarith : Md ≠ 0)]
  have hδMa : δ * Ma ≤ 1 / 2 := by
    calc δ * Ma ≤ (1 / (2 * Ma)) * Ma := mul_le_mul_of_nonneg_right (min_le_right _ _)
          (by linarith)
      _ = 1 / 2 := by field_simp [(by linarith : Ma ≠ 0)]
  have hphi_all : ∀ {r : ℝ} {v : Fin d → ℝ}, 0 < r → (∀ l, |v l| ≤ δ * r) →
      |priorInnerPhi u X (WithLp.toLp 2 v)| < r := by
    intro r v hr hv
    have hnorm : ‖WithLp.toLp 2 v‖ ≤ (d : ℝ) * (δ * r) := by
      refine (norm_euclideanSpace_le_sum_abs (WithLp.toLp 2 v)).trans ?_
      calc ∑ l : Fin d, |v l| ≤ ∑ _ : Fin d, δ * r := Finset.sum_le_sum fun l _ ↦ hv l
        _ = (d : ℝ) * (δ * r) := by simp
    have hlip : |priorInnerPhi u X (WithLp.toLp 2 v)| ≤ Mφ * ‖WithLp.toLp 2 v‖ := by
      simpa [priorInnerPhi_zero] using abs_priorInnerPhi_sub_le u X (WithLp.toLp 2 v) 0
    have hMφ_nn : 0 ≤ Mφ := Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)
    calc |priorInnerPhi u X (WithLp.toLp 2 v)|
        ≤ Mφ * ((d : ℝ) * (δ * r)) := hlip.trans (mul_le_mul_of_nonneg_left hnorm hMφ_nn)
      _ = (Mφ * (d : ℝ)) * (δ * r) := by ring
      _ ≤ Md * (δ * r) := mul_le_mul_of_nonneg_right (by linarith)
            (mul_nonneg hδ_pos.le hr.le)
      _ = (δ * Md) * r := by ring
      _ ≤ (ε / 2) * r := mul_le_mul_of_nonneg_right hδMd hr.le
      _ < r := by nlinarith
  have hphi_one : ∀ {r : ℝ} {v : Fin d → ℝ} {l : Fin d}, 0 < r → (∀ l', l' ≠ l → |v l'| ≤ δ * r) →
      |priorInnerPhi u X (WithLp.toLp 2 v) -
          priorInnerPhi u X ((v l) • EuclideanSpace.single l (1 : ℝ))| < ε * r := by
    intro r v l hr hv
    have hnorm : ‖WithLp.toLp 2 v - (v l) • EuclideanSpace.single l (1 : ℝ)‖ ≤
        (d : ℝ) * (δ * r) := by
      refine (norm_sub_single_le_sum_abs_erase (WithLp.toLp 2 v) l).trans ?_
      calc ∑ l' ∈ Finset.univ.erase l, |v l'|
          ≤ ∑ _ ∈ Finset.univ.erase l, δ * r :=
            Finset.sum_le_sum fun l' hl' ↦ hv l' (Finset.ne_of_mem_erase hl')
        _ = ((Finset.univ.erase l).card : ℝ) * (δ * r) := by simp
        _ ≤ (d : ℝ) * (δ * r) := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.card_erase_le.trans (by simp)))
            (mul_nonneg hδ_pos.le hr.le)
    have hlip := abs_priorInnerPhi_sub_le u X (WithLp.toLp 2 v)
      ((v l) • EuclideanSpace.single l (1 : ℝ))
    have hMφ_nn : 0 ≤ Mφ := Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)
    calc |priorInnerPhi u X (WithLp.toLp 2 v) -
            priorInnerPhi u X ((v l) • EuclideanSpace.single l (1 : ℝ))|
        ≤ Mφ * ((d : ℝ) * (δ * r)) := hlip.trans (mul_le_mul_of_nonneg_left hnorm hMφ_nn)
      _ = (Mφ * (d : ℝ)) * (δ * r) := by ring
      _ ≤ Md * (δ * r) := mul_le_mul_of_nonneg_right (by linarith)
            (mul_nonneg hδ_pos.le hr.le)
      _ = (δ * Md) * r := by ring
      _ ≤ (ε / 2) * r := mul_le_mul_of_nonneg_right hδMd hr.le
      _ < ε * r := by nlinarith
  let pairs := Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 ≠ p.2)
  let Etwo : ℝ → Set (Fin d → ℝ) := fun t ↦
    ⋃ p ∈ pairs, {v : Fin d → ℝ | t < |v p.1| ∧ t < |v p.2|}
  let GPos : Fin d → ℝ → Set (Fin d → ℝ) := fun l r ↦
    ⋂ l' : Fin d, {v : Fin d → ℝ | v l' ∈
      if l' = l then {t : ℝ | (1 + ε) * r < t * |aPos l|} else {t : ℝ | |t| ≤ δ * r}}
  let GNeg : Fin d → ℝ → Set (Fin d → ℝ) := fun l r ↦
    ⋂ l' : Fin d, {v : Fin d → ℝ | v l' ∈
      if l' = l then {t : ℝ | (1 + ε) * r < (-t) * |aNeg l|} else {t : ℝ | |t| ≤ δ * r}}
  let hiTerm : ℝ → ℝ := fun r ↦
    r ^ α * πd.real (Etwo (δ * r)) +
      ∑ l : Fin d,
        (r ^ α * πd.real {v : Fin d → ℝ | (1 - ε) * r < v l * |aPos l|} +
         r ^ α * πd.real {v : Fin d → ℝ | (1 - ε) * r < (-v l) * |aNeg l|})
  let loTerm : ℝ → ℝ := fun r ↦
    ∑ l : Fin d, (r ^ α * πd.real (GPos l r) + r ^ α * πd.real (GNeg l r))
  have hEtwo_lim : Tendsto (fun r : ℝ ↦ r ^ α * πd.real (Etwo (δ * r))) atTop (𝓝 0) := by
    have hsum_zero : Tendsto (fun r : ℝ ↦ ∑ p ∈ pairs,
        r ^ α * πd.real ({v : Fin d → ℝ | δ * r < |v p.1|} ∩
          {v : Fin d → ℝ | δ * r < |v p.2|})) atTop (𝓝 0) := by
      rw [← Finset.sum_const_zero (s := pairs)]
      refine tendsto_finset_sum_nhds pairs fun p hp ↦ ?_
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      have hind12 : (fun v : Fin d → ℝ ↦ v p.1) ⟂ᵢ[πd] (fun v : Fin d → ℝ ↦ v p.2) :=
        hind.indepFun hne
      have hprod_eq : ∀ r : ℝ,
          πd.real ({v : Fin d → ℝ | δ * r < |v p.1|} ∩
            {v : Fin d → ℝ | δ * r < |v p.2|}) =
          σS.real {t : ℝ | δ * r < |t|} * σS.real {t : ℝ | δ * r < |t|} := fun r ↦ by
        have hm1 : MeasurableSet[MeasurableSpace.comap (fun v : Fin d → ℝ ↦ v p.1) inferInstance]
            {v : Fin d → ℝ | δ * r < |v p.1|} :=
          ⟨{t : ℝ | δ * r < |t|}, (isOpen_lt continuous_const continuous_abs).measurableSet, rfl⟩
        have hm2 : MeasurableSet[MeasurableSpace.comap (fun v : Fin d → ℝ ↦ v p.2) inferInstance]
            {v : Fin d → ℝ | δ * r < |v p.2|} :=
          ⟨{t : ℝ | δ * r < |t|}, (isOpen_lt continuous_const continuous_abs).measurableSet, rfl⟩
        have hp1 : πd.real {v : Fin d → ℝ | δ * r < |v p.1|} = σS.real {t : ℝ | δ * r < |t|} :=
          hsingle_coord p.1 {t : ℝ | δ * r < |t|}
            (isOpen_lt continuous_const continuous_abs).measurableSet
        have hp2 : πd.real {v : Fin d → ℝ | δ * r < |v p.2|} = σS.real {t : ℝ | δ * r < |t|} :=
          hsingle_coord p.2 {t : ℝ | δ * r < |t|}
            (isOpen_lt continuous_const continuous_abs).measurableSet
        rw [measureReal_def, hind12.meas_inter hm1 hm2, ENNReal.toReal_mul, ← measureReal_def,
          ← measureReal_def, hp1, hp2]
      have h1 := tendsto_rpow_mul_stableMeasure_abs_gt_const hα hδ_pos
      have h2 := tendsto_stableMeasure_abs_gt_zero hα hδ_pos
      have hmul := h1.mul h2
      rw [mul_zero] at hmul
      refine hmul.congr fun r ↦ ?_
      rw [hprod_eq r, mul_assoc]
    refine squeeze_zero'
      ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦
        mul_nonneg (Real.rpow_nonneg hr.le α) measureReal_nonneg)
      ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_) hsum_zero
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le pairs _)
      (Real.rpow_nonneg hr.le α)
  have hhi_lim : Tendsto hiTerm atTop (𝓝 ((1 - ε) ^ (-α) * L)) := by
    have hsum_lim :
        Tendsto (fun r : ℝ ↦ ∑ l : Fin d,
          (r ^ α * πd.real {v : Fin d → ℝ | (1 - ε) * r < v l * |aPos l|} +
           r ^ α * πd.real {v : Fin d → ℝ | (1 - ε) * r < (-v l) * |aNeg l|}))
          atTop (𝓝 ((1 - ε) ^ (-α) * L)) := by
      have hL_eq : (1 - ε) ^ (-α) * L =
          ∑ l : Fin d,
            ((twoSidedStableTailConst α / 2) * (1 - ε) ^ (-α) * |aPos l| ^ α +
             (twoSidedStableTailConst α / 2) * (1 - ε) ^ (-α) * |aNeg l| ^ α) := by
        dsimp only [L]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hL_eq]
      refine tendsto_finset_sum_nhds Finset.univ fun l _ ↦ ?_
      refine Tendsto.add ?_ ?_
      · refine (tendsto_rpow_mul_stableMeasure_mul_abs_gt_pos hα h1mε_pos (aPos l)).congr fun r ↦ ?_
        congr 1
        exact (hsingle_coord l {t : ℝ | (1 - ε) * r < t * |aPos l|}
          (isOpen_lt continuous_const (continuous_id.mul continuous_const)).measurableSet).symm
      · refine (tendsto_rpow_mul_stableMeasure_mul_abs_gt_neg hα h1mε_pos (aNeg l)).congr fun r ↦ ?_
        congr 1
        exact (hsingle_coord l {t : ℝ | (1 - ε) * r < (-t) * |aNeg l|}
          (isOpen_lt continuous_const (continuous_neg.mul continuous_const)).measurableSet).symm
    simpa [hiTerm, zero_add] using hEtwo_lim.add hsum_lim
  have hlo_lim : Tendsto loTerm atTop (𝓝 ((1 + ε) ^ (-α) * L)) := by
    have hL_eq : (1 + ε) ^ (-α) * L =
        ∑ l : Fin d,
          ((twoSidedStableTailConst α / 2) * (1 + ε) ^ (-α) * |aPos l| ^ α +
           (twoSidedStableTailConst α / 2) * (1 + ε) ^ (-α) * |aNeg l| ^ α) := by
      dsimp only [L]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hL_eq]
    refine tendsto_finset_sum_nhds Finset.univ fun l _ ↦ ?_
    have hprod_tail : Tendsto (fun r : ℝ ↦
        ∏ _ ∈ Finset.univ.erase l, σS.real {t : ℝ | |t| ≤ δ * r}) atTop (𝓝 1) := by
      rw [← Finset.prod_const_one (s := Finset.univ.erase l)]
      exact tendsto_finset_prod_nhds _ fun _ _ ↦ tendsto_stableMeasure_abs_le_one hα hδ_pos
    refine Tendsto.add ?_ ?_
    · have hm := (tendsto_rpow_mul_stableMeasure_mul_abs_gt_pos hα h1pε_pos (aPos l)).mul hprod_tail
      rw [mul_one] at hm
      refine hm.congr fun r ↦ ?_
      have hT : ∀ l' : Fin d, MeasurableSet
          (if l' = l then {t : ℝ | (1 + ε) * r < t * |aPos l|} else {t : ℝ | |t| ≤ δ * r}) := by
        intro l'
        split_ifs
        · exact (isOpen_lt continuous_const (continuous_id.mul continuous_const)).measurableSet
        · exact (isClosed_le continuous_abs continuous_const).measurableSet
      rw [hprod_inter _ hT, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
      have heq_prod :
          (∏ l' ∈ Finset.univ.erase l, σS.real
            (if l' = l then {t : ℝ | (1 + ε) * r < t * |aPos l|} else {t : ℝ | |t| ≤ δ * r})) =
          ∏ _ ∈ Finset.univ.erase l, σS.real {t : ℝ | |t| ≤ δ * r} := by
        refine Finset.prod_congr rfl fun l' hl' ↦ ?_
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hl')]
      have hl_self : σS.real
          (if l = l then {t : ℝ | (1 + ε) * r < t * |aPos l|} else {t : ℝ | |t| ≤ δ * r}) =
          σS.real {t : ℝ | (1 + ε) * r < t * |aPos l|} := by simp
      rw [heq_prod, hl_self]
      ring
    · have hm := (tendsto_rpow_mul_stableMeasure_mul_abs_gt_neg hα h1pε_pos (aNeg l)).mul hprod_tail
      rw [mul_one] at hm
      refine hm.congr fun r ↦ ?_
      have hT : ∀ l' : Fin d, MeasurableSet
          (if l' = l then {t : ℝ | (1 + ε) * r < (-t) * |aNeg l|} else {t : ℝ | |t| ≤ δ * r}) := by
        intro l'
        split_ifs
        · exact (isOpen_lt continuous_const (continuous_neg.mul continuous_const)).measurableSet
        · exact (isClosed_le continuous_abs continuous_const).measurableSet
      rw [hprod_inter _ hT, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
      have heq_prod :
          (∏ l' ∈ Finset.univ.erase l, σS.real
            (if l' = l then {t : ℝ | (1 + ε) * r < (-t) * |aNeg l|}
              else {t : ℝ | |t| ≤ δ * r})) =
          ∏ _ ∈ Finset.univ.erase l, σS.real {t : ℝ | |t| ≤ δ * r} := by
        refine Finset.prod_congr rfl fun l' hl' ↦ ?_
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hl')]
      have hl_self : σS.real
          (if l = l then {t : ℝ | (1 + ε) * r < (-t) * |aNeg l|} else {t : ℝ | |t| ≤ δ * r}) =
          σS.real {t : ℝ | (1 + ε) * r < (-t) * |aNeg l|} := by simp
      rw [heq_prod, hl_self]
      ring
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hhi_lim.eventually (eventually_lt_nhds (by linarith : (1 - ε) ^ (-α) * L < L + η)),
    hlo_lim.eventually (eventually_gt_nhds (by linarith : L - η < (1 + ε) ^ (-α) * L))]
    with r hr hhi_r hlo_r
  have hupper : r ^ α * πd.real {v : Fin d → ℝ | r < |priorInnerPhi u X (WithLp.toLp 2 v)|} ≤
      hiTerm r := by
    let U : Fin d → Set (Fin d → ℝ) := fun l ↦
      {v : Fin d → ℝ | (1 - ε) * r < v l * |aPos l|} ∪
        {v : Fin d → ℝ | (1 - ε) * r < (-v l) * |aNeg l|}
    have hsub : {v : Fin d → ℝ | r < |priorInnerPhi u X (WithLp.toLp 2 v)|} ⊆
        Etwo (δ * r) ∪ ⋃ l : Fin d, U l := by
      intro v hv
      change r < |priorInnerPhi u X (WithLp.toLp 2 v)| at hv
      by_cases hE : v ∈ Etwo (δ * r)
      · exact Or.inl hE
      · refine Or.inr ?_
        have hnotall : ¬ ∀ l : Fin d, |v l| ≤ δ * r := fun hall ↦
          (hphi_all hr hall).not_ge hv.le
        push Not at hnotall
        obtain ⟨l, hl⟩ := hnotall
        have hother : ∀ l', l' ≠ l → |v l'| ≤ δ * r := by
          intro l' hl'
          by_contra hgt
          push Not at hgt
          exact hE (Set.mem_iUnion₂.mpr ⟨(l, l'),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl'.symm⟩, ⟨hl, hgt⟩⟩)
        have hdiff := hphi_one hr hother
        have hlt_single : (1 - ε) * r <
            |priorInnerPhi u X ((v l) • EuclideanSpace.single l (1 : ℝ))| := by
          have htri := abs_sub_abs_le_abs_sub (priorInnerPhi u X (WithLp.toLp 2 v))
            (priorInnerPhi u X ((v l) • EuclideanSpace.single l (1 : ℝ)))
          linarith [hv, hdiff, htri]
        refine Set.mem_iUnion.mpr ⟨l, ?_⟩
        rcases lt_trichotomy (v l) 0 with hvn | hvz | hvp
        · refine Or.inr ?_
          rw [priorInnerPhi_smul_single_nonpos u X l hvn.le, abs_mul,
            abs_of_nonneg (neg_nonneg.mpr hvn.le)] at hlt_single
          exact hlt_single
        · rw [hvz, zero_smul, priorInnerPhi_zero, abs_zero] at hlt_single
          linarith [mul_pos h1mε_pos hr]
        · refine Or.inl ?_
          rw [priorInnerPhi_smul_single_nonneg u X l hvp.le, abs_mul,
            abs_of_nonneg hvp.le] at hlt_single
          exact hlt_single
    have hmeas_le : πd.real {v : Fin d → ℝ | r < |priorInnerPhi u X (WithLp.toLp 2 v)|} ≤
        πd.real (Etwo (δ * r)) +
          ∑ l : Fin d,
            (πd.real {v : Fin d → ℝ | (1 - ε) * r < v l * |aPos l|} +
              πd.real {v : Fin d → ℝ | (1 - ε) * r < (-v l) * |aNeg l|}) := by
      refine (measureReal_mono hsub).trans ?_
      refine (measureReal_union_le _ _).trans ?_
      refine add_le_add le_rfl ((measureReal_iUnion_fintype_le U).trans ?_)
      exact Finset.sum_le_sum fun l _ ↦ measureReal_union_le _ _
    refine (mul_le_mul_of_nonneg_left hmeas_le (Real.rpow_nonneg hr.le α)).trans_eq ?_
    dsimp only [hiTerm]
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun l _ ↦ mul_add _ _ _
  have hlower : loTerm r ≤
      r ^ α * πd.real {v : Fin d → ℝ | r < |priorInnerPhi u X (WithLp.toLp 2 v)|} := by
    let G : Fin d × Bool → Set (Fin d → ℝ) := fun p ↦
      if p.2 then GPos p.1 r else GNeg p.1 r
    have hG_meas : ∀ p : Fin d × Bool, MeasurableSet (G p) := by
      rintro ⟨l, b⟩
      cases b <;> dsimp only [G, GPos, GNeg] <;> refine MeasurableSet.iInter fun l' ↦ ?_
      · refine (measurable_pi_apply l') ?_
        split_ifs
        · exact (isOpen_lt continuous_const (continuous_neg.mul continuous_const)).measurableSet
        · exact (isClosed_le continuous_abs continuous_const).measurableSet
      · refine (measurable_pi_apply l') ?_
        split_ifs
        · exact (isOpen_lt continuous_const (continuous_id.mul continuous_const)).measurableSet
        · exact (isClosed_le continuous_abs continuous_const).measurableSet
    have hmem_pos : ∀ {l} {v : Fin d → ℝ}, v ∈ G ⟨l, true⟩ →
        (1 + ε) * r < v l * |aPos l| ∧ ∀ l', l' ≠ l → |v l'| ≤ δ * r := by
      intro l v hv
      have hvi := Set.mem_iInter.mp (by simpa [G, GPos] using hv : v ∈ GPos l r)
      refine ⟨?_, fun l' hl' ↦ ?_⟩
      · have h0 := hvi l
        simpa [Set.mem_ofPred_eq] using h0
      · have h0 := hvi l'
        simpa [Set.mem_ofPred_eq, hl'] using h0
    have hmem_neg : ∀ {l} {v : Fin d → ℝ}, v ∈ G ⟨l, false⟩ →
        (1 + ε) * r < (-v l) * |aNeg l| ∧ ∀ l', l' ≠ l → |v l'| ≤ δ * r := by
      intro l v hv
      have hvi := Set.mem_iInter.mp (by simpa [G, GNeg] using hv : v ∈ GNeg l r)
      refine ⟨?_, fun l' hl' ↦ ?_⟩
      · have h0 := hvi l
        simpa [Set.mem_ofPred_eq] using h0
      · have h0 := hvi l'
        simpa [Set.mem_ofPred_eq, hl'] using h0
    have hG_disj : Pairwise (Function.onFun Disjoint G) := by
      rintro ⟨l₁, b₁⟩ ⟨l₂, b₂⟩ hne
      rw [Function.onFun, Set.disjoint_left]
      intro v hv1 hv2
      by_cases hl : l₁ = l₂
      · subst hl
        have hb : b₁ ≠ b₂ := fun h ↦ hne (congrArg (Prod.mk l₁) h)
        cases b₁ <;> cases b₂
        · exact hb rfl
        · have h1 := (hmem_neg hv1).1
          have h2 := (hmem_pos hv2).1
          have hv_neg : v l₁ < 0 := by nlinarith [mul_pos h1pε_pos hr, abs_nonneg (aNeg l₁)]
          have hv_pos : 0 < v l₁ := by nlinarith [mul_pos h1pε_pos hr, abs_nonneg (aPos l₁)]
          linarith
        · have h1 := (hmem_pos hv1).1
          have h2 := (hmem_neg hv2).1
          have hv_pos : 0 < v l₁ := by nlinarith [mul_pos h1pε_pos hr, abs_nonneg (aPos l₁)]
          have hv_neg : v l₁ < 0 := by nlinarith [mul_pos h1pε_pos hr, abs_nonneg (aNeg l₁)]
          linarith
        · exact hb rfl
      · have hgt : r < |v l₁| * Ma := by
          cases b₁
          · have h1 : r < (-v l₁) * |aNeg l₁| := lt_of_le_of_lt (by nlinarith) (hmem_neg hv1).1
            calc r < (-v l₁) * |aNeg l₁| := h1
              _ ≤ |v l₁| * |aNeg l₁| := mul_le_mul_of_nonneg_right (neg_le_abs _) (abs_nonneg _)
              _ ≤ |v l₁| * Ma := mul_le_mul_of_nonneg_left (haNeg_le l₁) (abs_nonneg _)
          · have h1 : r < v l₁ * |aPos l₁| := lt_of_le_of_lt (by nlinarith) (hmem_pos hv1).1
            calc r < v l₁ * |aPos l₁| := h1
              _ ≤ |v l₁| * |aPos l₁| := mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
              _ ≤ |v l₁| * Ma := mul_le_mul_of_nonneg_left (haPos_le l₁) (abs_nonneg _)
        have hle : |v l₁| ≤ δ * r := by
          cases b₂
          · exact (hmem_neg hv2).2 l₁ hl
          · exact (hmem_pos hv2).2 l₁ hl
        have hle' : |v l₁| * Ma ≤ (1 / 2) * r := by
          calc |v l₁| * Ma ≤ (δ * r) * Ma := mul_le_mul_of_nonneg_right hle (by linarith)
            _ = (δ * Ma) * r := by ring
            _ ≤ (1 / 2) * r := mul_le_mul_of_nonneg_right hδMa hr.le
        linarith
    have hG_sub : ⋃ p : Fin d × Bool, G p ⊆
        {v : Fin d → ℝ | r < |priorInnerPhi u X (WithLp.toLp 2 v)|} := by
      intro v hv
      obtain ⟨⟨l, b⟩, hvG⟩ := Set.mem_iUnion.mp hv
      cases b
      · obtain ⟨hl1, hother⟩ := hmem_neg hvG
        have hvn : v l < 0 := by nlinarith [mul_pos h1pε_pos hr, abs_nonneg (aNeg l)]
        have hdiff := hphi_one hr hother
        have hsingle : (1 + ε) * r <
            |priorInnerPhi u X ((v l) • EuclideanSpace.single l (1 : ℝ))| := by
          rw [priorInnerPhi_smul_single_nonpos u X l hvn.le, abs_mul,
            abs_of_nonneg (neg_nonneg.mpr hvn.le)]
          exact hl1
        have htri := abs_sub_abs_le_abs_sub
          (priorInnerPhi u X ((v l) • EuclideanSpace.single l (1 : ℝ)))
          (priorInnerPhi u X (WithLp.toLp 2 v))
        rw [abs_sub_comm] at htri
        change r < |priorInnerPhi u X (WithLp.toLp 2 v)|
        linarith
      · obtain ⟨hl1, hother⟩ := hmem_pos hvG
        have hvp : 0 < v l := by nlinarith [mul_pos h1pε_pos hr, abs_nonneg (aPos l)]
        have hdiff := hphi_one hr hother
        have hsingle : (1 + ε) * r <
            |priorInnerPhi u X ((v l) • EuclideanSpace.single l (1 : ℝ))| := by
          rw [priorInnerPhi_smul_single_nonneg u X l hvp.le, abs_mul,
            abs_of_nonneg hvp.le]
          exact hl1
        have htri := abs_sub_abs_le_abs_sub
          (priorInnerPhi u X ((v l) • EuclideanSpace.single l (1 : ℝ)))
          (priorInnerPhi u X (WithLp.toLp 2 v))
        rw [abs_sub_comm] at htri
        change r < |priorInnerPhi u X (WithLp.toLp 2 v)|
        linarith
    have hsum_G : loTerm r = r ^ α * πd.real (⋃ p : Fin d × Bool, G p) := by
      rw [measureReal_iUnion_fintype hG_disj hG_meas, Fintype.sum_prod_type]
      dsimp only [loTerm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [G, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, mul_add]
    rw [hsum_G]
    exact mul_le_mul_of_nonneg_left (measureReal_mono hG_sub) (Real.rpow_nonneg hr.le α)
  change |r ^ α * πd.real {v : Fin d → ℝ | r < |priorInnerPhi u X (WithLp.toLp 2 v)|} - L| < η
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 1 (`teo_priorlimit`)** (`FFP_ntk.tex`, lines 256–283): for every `α ∈ (0, 2)`,
input configuration `X : Fin k → EuclideanSpace ℝ (Fin d)`, and sequence of i.i.d. symmetric
`α`-stable neural network initializations `init m`, the rescaled network output
`rescaledNNOutput α m X ((init m).W0 ω)` converges in distribution as `m → +∞` to
`multivariateStableMeasure α (priorSpectralMeasure α X)`. -/
theorem teo_priorlimit {d k : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (X : Fin k → EuclideanSpace ℝ (Fin d))
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)}
    (init : ∀ m, AlphaStableInit (P m) α d m) :
    let _ : ∀ m, IsProbabilityMeasure (P m) := fun m ↦ (init m).isProbabilityMeasure
    TendstoInDistribution (fun m ω ↦ rescaledNNOutput α m X ((init m).W0 ω))
      atTop id P (multivariateStableMeasure α (priorSpectralMeasure α X)) := by
  intro _
  have hX_meas : ∀ m, AEMeasurable (fun ω ↦ rescaledNNOutput α m X ((init m).W0 ω)) (P m) :=
    fun m ↦ ((measurable_rescaledNNOutput α m X).comp (init m).measurable_W0).aemeasurable
  rw [tendstoInDistribution_iff_forall_inner hX_meas aemeasurable_id]
  intro u
  let σS := TauCeti.Probability.stableMeasure α 0 1 0
  let _ : IsProbabilityMeasure σS :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure (β := 0) ⟨hα.1, hα.2.le⟩
      (by norm_num) 1 0
  let πd : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d ↦ σS)
  let _ : IsProbabilityMeasure πd := inferInstance
  let νw0 : Measure (EuclideanSpace ℝ (Fin d)) := πd.map (WithLp.toLp 2)
  let _ : IsProbabilityMeasure νw0 :=
    (Measure.isProbabilityMeasure_map_iff (WithLp.measurable_toLp 2 _).aemeasurable).mpr
      inferInstance
  let Q : Measure (EuclideanSpace ℝ (Fin d) × ℝ) := νw0.prod σS
  let _ : IsProbabilityMeasure Q := inferInstance
  let mulPhi : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦ p.2 * priorInnerPhi u X p.1
  have hmulPhi_cont : Continuous mulPhi :=
    continuous_snd.mul ((continuous_priorInnerPhi u X).comp continuous_fst)
  let μ : Measure ℝ := Q.map mulPhi
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hmulPhi_cont.measurable.aemeasurable).mpr inferInstance
  have hμ_symm : μ.map Neg.neg = μ := by
    have hσ_neg : σS.map Neg.neg = σS := by
      dsimp only [σS]
      exact (TauCeti.Probability.stableMeasure_map_neg α 0 1 0).trans (by simp only [neg_zero])
    have hQ_neg : Q.map (Prod.map id Neg.neg) = Q := by
      change (νw0.prod σS).map (Prod.map id Neg.neg) = νw0.prod σS
      rw [← Measure.map_prod_map νw0 σS measurable_id measurable_neg, Measure.map_id, hσ_neg]
    dsimp only [μ]
    rw [Measure.map_map measurable_neg hmulPhi_cont.measurable]
    have hcomp : Neg.neg ∘ mulPhi = mulPhi ∘ Prod.map id Neg.neg := by
      ext p
      simp [mulPhi]
    rw [hcomp, ← Measure.map_map hmulPhi_cont.measurable
      (measurable_id.prodMap measurable_neg), hQ_neg]
  let L : ℝ := (twoSidedStableTailConst α / 2) *
    ∑ l : Fin d, (|∑ j : Fin k, u j * relu (X j l)| ^ α +
      |∑ j : Fin k, u j * relu (-X j l)| ^ α)
  have hL_nn : 0 ≤ L := mul_nonneg (div_nonneg (twoSidedStableTailConst_pos hα).le (by norm_num))
    (Finset.sum_nonneg fun l _ ↦ add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _))
  let s_u : ℝ≥0 := (L ^ (1 / α)).toNNReal
  have hs_u_rpow : (s_u : ℝ) ^ α = L := by
    have hcoe : (s_u : ℝ) = L ^ (1 / α) := Real.coe_toNNReal _ (Real.rpow_nonneg hL_nn _)
    rw [hcoe, ← Real.rpow_mul hL_nn, one_div_mul_cancel hα.1.ne', Real.rpow_one]
  have htail_μ :
      Tendsto (fun r : ℝ ↦ (r ^ α / Real.log r) * μ.real {y : ℝ | r < |y|})
        atTop (𝓝 (α * twoSidedStableTailConst α * (s_u : ℝ) ^ α)) := by
    have hX_law : HasLaw (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2) σS Q :=
      ⟨measurable_snd.aemeasurable, by simp [Q, Measure.map_snd_prod]⟩
    have hY_law : HasLaw (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ priorInnerPhi u X p.1)
        (νw0.map (priorInnerPhi u X)) Q := by
      refine ⟨((continuous_priorInnerPhi u X).comp continuous_fst).measurable.aemeasurable, ?_⟩
      change (νw0.prod σS).map ((priorInnerPhi u X) ∘ Prod.fst) = _
      rw [← (continuous_priorInnerPhi u X).measurable.aemeasurable.map_map_of_aemeasurable
        measurable_fst.aemeasurable]
      simp [Measure.map_fst_prod]
    have hXY_ind :
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2) ⟂ᵢ[Q]
          (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ priorInnerPhi u X p.1) := by
      refine (indepFun_iff_hasLaw_prodMk_prod hX_law hY_law).mpr ?_
      refine ⟨(measurable_snd.prodMk
        ((continuous_priorInnerPhi u X).comp continuous_fst).measurable).aemeasurable, ?_⟩
      have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.2, priorInnerPhi u X p.1)) =
          Prod.swap ∘ (Prod.map (priorInnerPhi u X) id) := by
        ext p <;> simp
      rw [heq, ← measurable_swap.aemeasurable.map_map_of_aemeasurable
        ((continuous_priorInnerPhi u X).measurable.prodMap measurable_id).aemeasurable]
      dsimp only [Q]
      rw [← Measure.map_prod_map νw0 σS (continuous_priorInnerPhi u X).measurable measurable_id,
        Measure.map_id, Measure.prod_swap]
    have htail_X : Tendsto (fun r : ℝ ↦ r ^ α * Q.real {p | r < |p.2|})
        atTop (𝓝 (twoSidedStableTailConst α)) := by
      refine (tendsto_rpow_mul_stableMeasure_abs_gt hα).congr fun r ↦ ?_
      change r ^ α * σS.real {y : ℝ | r < |y|} = r ^ α * Q.real {p | r < |p.2|}
      rw [← hX_law.map_eq, map_measureReal_apply measurable_snd
        (isOpen_lt continuous_const continuous_abs).measurableSet]
      rfl
    have htail_Y : Tendsto (fun r : ℝ ↦ r ^ α * Q.real {p | r < |priorInnerPhi u X p.1|})
        atTop (𝓝 L) := by
      refine (tendsto_rpow_mul_pi_abs_priorInnerPhi_gt hα u X).congr fun r ↦ ?_
      have hmap_Q : Q.map (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ priorInnerPhi u X p.1) =
          πd.map (fun v : Fin d → ℝ ↦ priorInnerPhi u X (WithLp.toLp 2 v)) := by
        rw [hY_law.map_eq]
        dsimp only [νw0]
        rw [Measure.map_map (continuous_priorInnerPhi u X).measurable
          (WithLp.measurable_toLp 2 _)]
        rfl
      have h1 : Q.real {p | r < |priorInnerPhi u X p.1|} =
          (Q.map (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ priorInnerPhi u X p.1)).real
            {y : ℝ | r < |y|} :=
        (map_measureReal_apply ((continuous_priorInnerPhi u X).comp continuous_fst).measurable
          (isOpen_lt continuous_const continuous_abs).measurableSet).symm
      have h2 : πd.real {v : Fin d → ℝ | r < |priorInnerPhi u X (WithLp.toLp 2 v)|} =
          (πd.map (fun v : Fin d → ℝ ↦ priorInnerPhi u X (WithLp.toLp 2 v))).real
            {y : ℝ | r < |y|} :=
        (map_measureReal_apply
          ((continuous_priorInnerPhi u X).measurable.comp (WithLp.measurable_toLp 2 _))
          (isOpen_lt continuous_const continuous_abs).measurableSet).symm
      rw [h1, h2, hmap_Q]
    have hprod := hXY_ind.tendsto_rpow_div_log_abs_mul_gt
      measurable_snd.aemeasurable
      ((continuous_priorInnerPhi u X).comp continuous_fst).measurable.aemeasurable hα.1
      htail_X htail_Y
    rw [show twoSidedStableTailConst α * L * α =
        α * twoSidedStableTailConst α * (s_u : ℝ) ^ α by rw [hs_u_rpow]; ring] at hprod
    refine hprod.congr fun r ↦ ?_
    dsimp only [μ, mulPhi]
    rw [map_measureReal_apply hmulPhi_cont.measurable
      (isOpen_lt continuous_const continuous_abs).measurableSet]
    rfl
  let Z : ∀ m : ℕ, Fin m → Ω m → ℝ := fun m i ω ↦
    ((init m).W0 ω).w i * priorInnerPhi u X (((init m).W0 ω).w0 i)
  have hZ_indep : ∀ m, iIndepFun (Z m) (P m) := fun m ↦ by
    refine ((init m).iIndepFun_neurons).comp (fun _ p ↦ mulPhi p) ?_
    intro _
    exact hmulPhi_cont.measurable
  have hZ_law : ∀ m i, HasLaw (Z m i) μ (P m) := fun m i ↦ by
    have hn := (init m).hasLaw_neuron i
    refine ⟨hmulPhi_cont.measurable.comp_aemeasurable hn.aemeasurable, ?_⟩
    change (P m).map (mulPhi ∘ fun ω ↦ (((init m).W0 ω).w0 i, ((init m).W0 ω).w i)) = μ
    rw [← hmulPhi_cont.measurable.aemeasurable.map_map_of_aemeasurable hn.aemeasurable, hn.map_eq]
  have hW : HasLaw (fun z : EuclideanSpace ℝ (Fin k) ↦ ⟪id z, u⟫_ℝ)
      (TauCeti.Probability.stableMeasure α 0 s_u 0)
      (multivariateStableMeasure α (priorSpectralMeasure α X)) := by
    have hinner := hasLaw_inner_of_hasLaw_multivariateStableMeasure hα
      (isSymmetricSpectralMeasure_priorSpectralMeasure hα X)
      (⟨aemeasurable_id, Measure.map_id⟩ :
        HasLaw id (multivariateStableMeasure α (priorSpectralMeasure α X))
          (multivariateStableMeasure α (priorSpectralMeasure α X))) u
    simpa only [integral_abs_inner_rpow_priorSpectralMeasure hα X u] using hinner
  have hclt := tendstoInDistribution_inv_rpow_mul_log_symm_stable hZ_indep hμ_symm hZ_law hα
    s_u htail_μ hW
  refine hclt.congr (fun m ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [rescaledNNOutput_def]
  dsimp only
  rw [real_inner_smul_left]
  congr 1
  rw [PiLp.inner_apply]
  have hsum_eq : ∑ j : Fin k, ⟪reluNNOutput X ((init m).W0 ω) j, u j⟫_ℝ =
      ∑ i : Fin m, Z m i ω := by
    simp_rw [RCLike.inner_apply, conj_trivial, reluNNOutput_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [Z, priorInnerPhi]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  exact hsum_eq.symm

/-- Unconditional shared-space specialization of Theorem 1 (`teo_priorlimit`) on
`(canonicalSharedSpace d, canonicalSharedMeasure α d)` via `canonicalSharedInit`. -/
theorem teo_priorlimit_shared {d k : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    let _ : IsProbabilityMeasure (canonicalSharedMeasure α d) :=
      isProbabilityMeasure_canonicalSharedMeasure ⟨hα.1, hα.2.le⟩ d
    TendstoInDistribution
      (fun m ω ↦ rescaledNNOutput α m X ((canonicalSharedInit ⟨hα.1, hα.2.le⟩ d m).W0 ω))
      atTop id (fun _ : ℕ ↦ canonicalSharedMeasure α d)
      (multivariateStableMeasure α (priorSpectralMeasure α X)) := by
  intro _
  exact teo_priorlimit hα X (canonicalSharedInit ⟨hα.1, hα.2.le⟩ d)

end Theorem1

end Papers.arxiv_2206_08065

end
