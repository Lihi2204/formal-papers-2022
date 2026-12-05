module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petre Birtea, Ioana Gavra, "Parametric Lie
   group structures on the probabilistic simplex and generalized Compositional Data",
   arXiv:2206.03774, https://arxiv.org/abs/2206.03774, DOI:
   https://doi.org/10.1016/j.geomphys.2023.105061. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03774.MetricIsometry
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import TauCeti.MeasureTheory.Measure.FrechetMean.Basic
public import TauCeti.Probability.Moments.Covariance
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Affine

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Basic

/-!
# Descriptive Statistics and Normal Distribution on the Generalized Simplex

Formalizes Section 5 of Birtea and Gavra (`arXiv:2206.03774`, lines 488–616) via
`zeroSumToEuclidean ∘ simplexLog ha`:
1. **Borel σ-algebra, expected value, Fréchet mean** (L490–508): `MeasurableSpace`/`BorelSpace` on
   `SimplexQuotient ha`, `measurableSpace_simplexQuotient_eq_comap`, `simplexExpectation`, and
   `simplexExpectation_isUnique_frechetBarycenter` under `L^2`.
2. **Variational PCA equivalence** (L510–550): `simplexSampleMean`, `simplexAffineLine`,
   `euclidAffineLine`, `infDist_simplexAffineLine_eq`, and `variationalPCA_argmin_iff`.
3. **Normal distribution** (Def 2, L557–597): `IsSimplexGaussian`,
   `isSimplexGaussian_iff_exists_gaussianReal`, `isSimplexGaussian_iff_exists_multivariateGaussian`,
   `simplexExpectation_of_basis_decomp`, `simplexCovMatrix`, and `simplexGaussian_std_mean_cov`.
4. **Pushforward Lebesgue measure & density** (L609–615): `coordEquivBasis`, `pushforwardVolume`,
   and the repaired density `simplexGaussian_eq_withDensity`.

## Formalization Notes
1. Lines 497/508 of `BG_QuotientMetrics.tex` claim `L^1` suffices for uniqueness of the Fréchet
   mean; `L^2` (`MemLp ... 2 P`) is needed for finite Fréchet variance.
2. Line 611 prints `√((2π)^N det(Σ_B))` instead of `((2π)^N det(Σ_B))^(-1/2)` (repaired via
   `TauCeti.Probability.multivariateGaussianPDFReal`).
-/

public section

open MeasureTheory ProbabilityTheory Set Finset Filter Function
open scoped Topology ENNReal NNReal InnerProductSpace RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2206_03774

/-! ### 1. Borel σ-Algebra, Expected Value, and Fréchet Mean (L490–508) -/

section BorelAndFrechetMean

variable {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ} (ha : HasSameSign a)

/-- Borel measurable space on `SimplexQuotient ha` from `instTopologicalSpaceSimplexQuotient`. -/
noncomputable instance instMeasurableSpaceSimplexQuotient : MeasurableSpace (SimplexQuotient ha) :=
  borel (SimplexQuotient ha)

/-- `SimplexQuotient ha` carries the Borel σ-algebra of its quotient manifold topology. -/
instance instBorelSpaceSimplexQuotient : BorelSpace (SimplexQuotient ha) := ⟨rfl⟩

/-- Borel σ-algebra identity `B_a = Exp_{C_a}(B)` (`BG_QuotientMetrics.tex`, line 503):
`borel (SimplexQuotient ha)` equals the comap of the Borel σ-algebra on `zeroSumEuclidean ι`
along `zeroSumToEuclidean ∘ simplexLog ha`. -/
theorem measurableSpace_simplexQuotient_eq_comap :
    borel (SimplexQuotient ha) =
      MeasurableSpace.comap (fun π ↦ zeroSumToEuclidean (simplexLog ha π)) inferInstance := by
  rw [congrArg (@borel (SimplexQuotient ha)) (simplexLogEuclidHomeomorph ha).isInducing.eq_induced,
    borel_comap, ← BorelSpace.measurable_eq (α := zeroSumEuclidean ι)]
  congr 1; exact funext (simplexLogEuclidHomeomorph_apply ha)

/-- `borel (SimplexQuotient ha)` equals the comap of the Borel σ-algebra on `ZeroSumTangent ι`
along `simplexLog ha`. -/
theorem measurableSpace_simplexQuotient_eq_comap_log :
    borel (SimplexQuotient ha) = MeasurableSpace.comap (simplexLog ha) inferInstance := by
  rw [congrArg (@borel (SimplexQuotient ha))
      (simplexExpDiffeomorph ha).symm.toHomeomorph.isInducing.eq_induced,
    borel_comap, ← BorelSpace.measurable_eq (α := ZeroSumTangent ι)]
  congr 1; exact funext (simplexExpDiffeomorph_symm_apply ha)

/-- Measurability of `simplexLog ha`. -/
@[fun_prop] theorem measurable_simplexLog : Measurable (simplexLog ha) :=
  (contMDiff_simplexLog ha).continuous.measurable

/-- Measurability of `simplexExp ha`. -/
@[fun_prop] theorem measurable_simplexExp : Measurable (simplexExp ha) :=
  (contMDiff_simplexExp ha).continuous.measurable

/-- Measurability of `π ↦ zeroSumToEuclidean (simplexLog ha π)`. -/
@[fun_prop] theorem measurable_zeroSumToEuclidean_simplexLog :
    Measurable (fun π ↦ zeroSumToEuclidean (simplexLog ha π)) :=
  zeroSumToEuclidean.continuous.measurable.comp (measurable_simplexLog ha)

/-- Measurability of `simplexInner ha μ` in the second variable. -/
@[fun_prop] theorem measurable_simplexInner (μ : SimplexQuotient ha) :
    Measurable (fun π ↦ simplexInner ha μ π) := by simp_rw [simplexInner_def]; fun_prop

/-- Expected value `E_a[X] := Exp_{C_a}(E[Log_{C_a}(X)])` on `SimplexQuotient ha`
(`BG_QuotientMetrics.tex`, line 506). -/
noncomputable def simplexExpectation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → SimplexQuotient ha) : SimplexQuotient ha :=
  simplexExp ha (∫ ω, simplexLog ha (X ω) ∂P)

/-- Definitional unfolding of `simplexExpectation`. -/
lemma simplexExpectation_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → SimplexQuotient ha) :
    simplexExpectation ha P X = simplexExp ha (∫ ω, simplexLog ha (X ω) ∂P) := by
  rw [simplexExpectation]

/-- Logarithm of `simplexExpectation ha P X` equals the Bochner expectation of `simplexLog ∘ X`. -/
@[simp] theorem simplexLog_simplexExpectation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → SimplexQuotient ha) :
    simplexLog ha (simplexExpectation ha P X) = ∫ ω, simplexLog ha (X ω) ∂P := by
  rw [simplexExpectation_def, simplexLog_simplexExp]

/-- Euclidean coordinates of `simplexExpectation ha P X`. -/
theorem zeroSumToEuclidean_simplexLog_simplexExpectation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → SimplexQuotient ha) :
    zeroSumToEuclidean (simplexLog ha (simplexExpectation ha P X)) =
      ∫ ω, zeroSumToEuclidean (simplexLog ha (X ω)) ∂P := by
  rw [simplexLog_simplexExpectation]
  exact (zeroSumToEuclidean.integral_comp_comm (fun ω ↦ simplexLog ha (X ω))).symm

private lemma integral_euclid_sub_sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → SimplexQuotient ha}
    (hL2 : MemLp (fun ω ↦ zeroSumToEuclidean (simplexLog ha (X ω))) 2 P)
    (ν : SimplexQuotient ha) :
    ∫ ω, ‖(zeroSumToEuclidean (simplexLog ha (X ω))).1 -
        (zeroSumToEuclidean (simplexLog ha ν)).1‖ ^ 2 ∂P =
      ‖(zeroSumToEuclidean (simplexLog ha (simplexExpectation ha P X))).1 -
          (zeroSumToEuclidean (simplexLog ha ν)).1‖ ^ 2 +
        Matrix.trace (TauCeti.covMatrix
          (P.map (fun ω ↦ (zeroSumToEuclidean (simplexLog ha (X ω))).1))) := by
  let Y : Ω → EuclideanSpace ℝ ι := fun ω ↦ (zeroSumToEuclidean (simplexLog ha (X ω))).1
  let c : EuclideanSpace ℝ ι := (zeroSumToEuclidean (simplexLog ha ν)).1
  have hY : MemLp Y 2 P := (zeroSumEuclidean ι).subtypeL.comp_memLp' hL2
  have hYm : AEMeasurable Y P := hY.aestronglyMeasurable.aemeasurable
  have hintY : ∫ x, x ∂(P.map Y) =
      (zeroSumToEuclidean (simplexLog ha (simplexExpectation ha P X))).1 := by
    change ∫ x, id x ∂(P.map Y) = _; rw [integral_map hYm aestronglyMeasurable_id]
    change ∫ ω, (zeroSumEuclidean ι).subtypeL (zeroSumToEuclidean (simplexLog ha (X ω))) ∂P = _
    rw [(zeroSumEuclidean ι).subtypeL.integral_comp_comm (hL2.integrable one_le_two),
      ← zeroSumToEuclidean_simplexLog_simplexExpectation]; rfl
  rw [← integral_map hYm (by fun_prop :
      AEStronglyMeasurable (fun x : EuclideanSpace ℝ ι ↦ ‖x - c‖ ^ 2) (P.map Y)),
    TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix (P.map Y)
      ((memLp_map_measure_iff aestronglyMeasurable_id hYm).2 hY) c, hintY]

/-- Hilbert variance identity for the squared simplex distance under finite second moment. -/
theorem integral_simplexDist_sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → SimplexQuotient ha}
    (hL2 : MemLp (fun ω ↦ zeroSumToEuclidean (simplexLog ha (X ω))) 2 P)
    (μ : SimplexQuotient ha) :
    ∫ ω, simplexDist ha μ (X ω) ^ 2 ∂P =
      simplexDist ha μ (simplexExpectation ha P X) ^ 2 +
        ∫ ω, simplexDist ha (simplexExpectation ha P X) (X ω) ^ 2 ∂P := by
  have hdist (ν : SimplexQuotient ha) : ∫ ω, simplexDist ha ν (X ω) ^ 2 ∂P =
      ‖(zeroSumToEuclidean (simplexLog ha (simplexExpectation ha P X))).1 -
        (zeroSumToEuclidean (simplexLog ha ν)).1‖ ^ 2 +
      Matrix.trace (TauCeti.covMatrix
        (P.map fun ω ↦ (zeroSumToEuclidean (simplexLog ha (X ω))).1)) := by
    simp_rw [fun ω ↦ show simplexDist ha ν (X ω) ^ 2 = ‖(zeroSumToEuclidean
      (simplexLog ha (X ω))).1 - (zeroSumToEuclidean (simplexLog ha ν)).1‖ ^ 2 from by
        rw [simplexDist_eq_norm_sub, norm_sub_rev]; rfl]
    exact integral_euclid_sub_sq_eq ha hL2 ν
  have hμ₀ := hdist (simplexExpectation ha P X)
  simp only [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add] at hμ₀
  rw [hdist μ, hμ₀, simplexDist_eq_norm_sub, norm_sub_rev]; rfl

/-- **Existence and uniqueness of the Fréchet mean** (`BG_QuotientMetrics.tex`, lines 494–508,
repaired with finite second moment `MemLp ... 2 P`): `simplexExpectation ha P X` is the unique
`2`-Fréchet barycenter of `P.map X` on `SimplexQuotient ha`. -/
theorem simplexExpectation_isUnique_frechetBarycenter {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → SimplexQuotient ha}
    (hX : AEMeasurable X P)
    (hL2 : MemLp (fun ω ↦ zeroSumToEuclidean (simplexLog ha (X ω))) 2 P) :
    TauCeti.IsFrechetBarycenter 2 (P.map X) (simplexExpectation ha P X) ∧
      ∀ μ, TauCeti.IsFrechetBarycenter 2 (P.map X) μ → μ = simplexExpectation ha P X := by
  let Y : Ω → EuclideanSpace ℝ ι := fun ω ↦ (zeroSumToEuclidean (simplexLog ha (X ω))).1
  let φ : SimplexQuotient ha → EuclideanSpace ℝ ι :=
    fun π ↦ (zeroSumToEuclidean (simplexLog ha π)).1
  let μ₀ := simplexExpectation ha P X
  have hY : MemLp Y 2 P := (zeroSumEuclidean ι).subtypeL.comp_memLp' hL2
  have hpower (ν : SimplexQuotient ha) : TauCeti.frechetPower 2 (P.map X) ν =
      ENNReal.ofReal (‖φ μ₀ - φ ν‖ ^ 2 + Matrix.trace (TauCeti.covMatrix (P.map Y))) := by
    have hint_sq : Integrable (fun ω ↦ ‖Y ω - φ ν‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm (hY.sub (memLp_const _)).aestronglyMeasurable).1
        (hY.sub (memLp_const _))
    rw [show TauCeti.frechetPower 2 (P.map X) ν = ∫⁻ ω, ENNReal.ofReal (‖Y ω - φ ν‖ ^ 2) ∂P from by
        rw [TauCeti.frechetPower_def, lintegral_map' (f := fun y ↦ edist ν y ^ (2 : ℝ≥0∞).toReal)
          ((continuous_const.edist continuous_id).measurable.pow_const _).aemeasurable hX]
        refine lintegral_congr fun ω ↦ ?_
        rw [show edist ν (X ω) = ENNReal.ofReal ‖Y ω - φ ν‖ from by
            rw [edist_dist, simplexDist_eq_dist, simplexDist_eq_norm_sub, norm_sub_rev]; rfl,
          ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (norm_nonneg _)],
      ← ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all P fun _ ↦ sq_nonneg _),
      integral_euclid_sub_sq_eq ha hL2 ν]
  have hm : ∀ z, AEMeasurable (fun y ↦ edist z y) (P.map X) := fun z ↦
    (continuous_const.edist continuous_id).measurable.aemeasurable
  have hiff (ν : SimplexQuotient ha) : TauCeti.IsFrechetBarycenter 2 (P.map X) ν ↔
      ∀ z, TauCeti.frechetPower 2 (P.map X) ν ≤ TauCeti.frechetPower 2 (P.map X) z := by
    rw [TauCeti.isFrechetBarycenter_iff_forall_frechetPower_le (by norm_num)
      ENNReal.ofNat_ne_top hm]
    refine and_iff_right fun htop ↦ ENNReal.top_ne_ofReal (r := ‖φ μ₀ - φ ν‖ ^ 2 +
      Matrix.trace (TauCeti.covMatrix (P.map Y))) ?_
    have h1 := TauCeti.frechetRadius_rpow_eq_frechetPower (p := (2 : ℝ≥0∞))
      (by norm_num) ENNReal.ofNat_ne_top (hm ν)
    rwa [htop, ENNReal.toReal_ofNat, ENNReal.top_rpow_of_pos (by norm_num), hpower ν] at h1
  refine ⟨(hiff μ₀).2 fun z ↦ ?_, fun μ hμ ↦ ?_⟩
  · rw [hpower μ₀, hpower z, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (sq_nonneg _))
  · have hle := (hiff μ).mp hμ μ₀; rw [hpower μ, hpower μ₀] at hle
    have hmapY : MemLp id 2 (P.map Y) :=
      (memLp_map_measure_iff aestronglyMeasurable_id hY.aestronglyMeasurable.aemeasurable).2 hY
    simp only [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add,
      ENNReal.ofReal_le_ofReal_iff (TauCeti.posSemidef_covMatrix (P.map Y) hmapY).trace_nonneg]
      at hle
    exact (simplexLog_injective ha (zeroSumToEuclidean.injective (Subtype.ext (sub_eq_zero.mp
      (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))))))).symm

end BorelAndFrechetMean

/-! ### 2. Variational PCA Equivalence (L510–550) -/

section EuclidPCA

variable {ι : Type*} [Fintype ι]

/-- Sample mean `(1/m) ∑_i x_i` in `zeroSumEuclidean ι` (`BG_QuotientMetrics.tex`, line 522). -/
noncomputable def euclidSampleMean {m : ℕ} (_hm : 0 < m)
    (x : Fin m → zeroSumEuclidean ι) : zeroSumEuclidean ι := (m : ℝ)⁻¹ • ∑ i, x i

/-- Definitional unfolding of `euclidSampleMean`. -/
lemma euclidSampleMean_def {m : ℕ} (hm : 0 < m) (x : Fin m → zeroSumEuclidean ι) :
    euclidSampleMean hm x = (m : ℝ)⁻¹ • ∑ i, x i := by rw [euclidSampleMean]

/-- Affine line `S_v = {x₀ + t v | t ∈ ℝ}` in `zeroSumEuclidean ι`
(`BG_QuotientMetrics.tex`, line 522). -/
def euclidAffineLine (x₀ v : zeroSumEuclidean ι) : Set (zeroSumEuclidean ι) :=
  {y | ∃ t : ℝ, y = x₀ + t • v}

/-- Membership characterization for `euclidAffineLine`. -/
@[simp] theorem mem_euclidAffineLine_iff (x₀ v y : zeroSumEuclidean ι) :
    y ∈ euclidAffineLine x₀ v ↔ ∃ t : ℝ, y = x₀ + t • v := Iff.rfl

end EuclidPCA

section VariationalPCA

variable {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ} (ha : HasSameSign a)

/-- Sample mean `(1/m) ⊙_{C_a} (λ_1 ⊕_{C_a} ... ⊕_{C_a} λ_m)` on `SimplexQuotient ha`
(`BG_QuotientMetrics.tex`, line 533). -/
noncomputable def simplexSampleMean {m : ℕ} (_hm : 0 < m)
    (π : Fin m → SimplexQuotient ha) : SimplexQuotient ha := simplexSmul ha ((m : ℝ)⁻¹) (∏ i, π i)

/-- Definitional unfolding of `simplexSampleMean`. -/
lemma simplexSampleMean_def {m : ℕ} (hm : 0 < m) (π : Fin m → SimplexQuotient ha) :
    simplexSampleMean ha hm π = simplexSmul ha ((m : ℝ)⁻¹) (∏ i, π i) := by rw [simplexSampleMean]

/-- Logarithm of `simplexSampleMean` in Euclidean coordinates equals `euclidSampleMean`. -/
@[simp] theorem zeroSumToEuclidean_simplexLog_simplexSampleMean {m : ℕ} (hm : 0 < m)
    (π : Fin m → SimplexQuotient ha) :
    zeroSumToEuclidean (simplexLog ha (simplexSampleMean ha hm π)) =
      euclidSampleMean hm (fun i ↦ zeroSumToEuclidean (simplexLog ha (π i))) := by
  rw [simplexSampleMean_def, euclidSampleMean_def, simplexLog_simplexSmul, map_smul,
    show simplexLog ha (∏ i, π i) = ∑ i, simplexLog ha (π i) from by
      simpa [simplexLogLinearEquiv_apply, toMul_ofMul, ← ofMul_prod] using
        map_sum (simplexLogLinearEquiv ha) (fun i ↦ Additive.ofMul (π i)) Finset.univ, map_sum]

/-- Affine line `S_μ = {π₀ ⊕_{C_a} t ⊙_{C_a} μ | t ∈ ℝ}` on `SimplexQuotient ha`
(`BG_QuotientMetrics.tex`, line 533). -/
def simplexAffineLine (π₀ μ : SimplexQuotient ha) : Set (SimplexQuotient ha) :=
  {π | ∃ t : ℝ, π = π₀ * simplexSmul ha t μ}

/-- Membership characterization for `simplexAffineLine`. -/
@[simp] theorem mem_simplexAffineLine_iff (π₀ μ π : SimplexQuotient ha) :
    π ∈ simplexAffineLine ha π₀ μ ↔ ∃ t : ℝ, π = π₀ * simplexSmul ha t μ := Iff.rfl

/-- `zeroSumToEuclidean ∘ simplexLog ha` maps `simplexAffineLine ha π₀ μ` onto
`euclidAffineLine`. -/
theorem image_simplexAffineLine (π₀ μ : SimplexQuotient ha) :
    (fun π ↦ zeroSumToEuclidean (simplexLog ha π)) '' simplexAffineLine ha π₀ μ =
      euclidAffineLine (zeroSumToEuclidean (simplexLog ha π₀))
        (zeroSumToEuclidean (simplexLog ha μ)) := by
  ext y; simp only [mem_image, mem_simplexAffineLine_iff, mem_euclidAffineLine_iff]
  exact ⟨fun ⟨_, ⟨t, rfl⟩, hy⟩ ↦ ⟨t, by
      rw [← hy, simplexLog_mul, simplexLog_simplexSmul, map_add, map_smul]⟩,
    fun ⟨t, hy⟩ ↦ ⟨π₀ * simplexSmul ha t μ, ⟨t, rfl⟩, by
      rw [hy, simplexLog_mul, simplexLog_simplexSmul, map_add, map_smul]⟩⟩

/-- Distance from a point to a simplex affine line equals the Euclidean distance from its log to
the image affine line (`BG_QuotientMetrics.tex`, line 541). -/
theorem infDist_simplexAffineLine_eq_euclid (p π₀ μ : SimplexQuotient ha) :
    Metric.infDist p (simplexAffineLine ha π₀ μ) =
      Metric.infDist (zeroSumToEuclidean (simplexLog ha p))
        (euclidAffineLine (zeroSumToEuclidean (simplexLog ha π₀))
          (zeroSumToEuclidean (simplexLog ha μ))) := by
  rw [← image_simplexAffineLine ha π₀ μ, Metric.infDist_eq_iInf, Metric.infDist_eq_iInf]
  refine (Equiv.Set.image _ _ fun _ _ h ↦
    simplexLog_injective ha (zeroSumToEuclidean.injective h)).iInf_congr fun x ↦ ?_
  change dist (zeroSumToEuclidean (simplexLog ha p)) (zeroSumToEuclidean (simplexLog ha x.1)) =
    dist p x.1
  rw [simplexDist_eq_dist, simplexDist_eq_norm_sub, dist_eq_norm]

/-- Distance preservation for the sample-mean affine lines (`BG_QuotientMetrics.tex`, line 541). -/
theorem infDist_simplexAffineLine_eq {m : ℕ} (hm : 0 < m) (π : Fin m → SimplexQuotient ha)
    (i : Fin m) (μ : SimplexQuotient ha) :
    Metric.infDist (π i) (simplexAffineLine ha (simplexSampleMean ha hm π) μ) =
      Metric.infDist (zeroSumToEuclidean (simplexLog ha (π i)))
        (euclidAffineLine (euclidSampleMean hm (fun j ↦ zeroSumToEuclidean (simplexLog ha (π j))))
          (zeroSumToEuclidean (simplexLog ha μ))) := by
  rw [infDist_simplexAffineLine_eq_euclid, zeroSumToEuclidean_simplexLog_simplexSampleMean]

/-- **Variational PCA equivalence** (`BG_QuotientMetrics.tex`, lines 545 and 548): a direction
`μ₀` minimizes the sum of squared orthogonal distances to `S_μ` among unit-norm elements on
`SimplexQuotient ha` if and only if `zeroSumToEuclidean (simplexLog ha μ₀)` minimizes the
corresponding Euclidean PCA objective on `zeroSumEuclidean ι`. -/
theorem variationalPCA_argmin_iff {m : ℕ} (hm : 0 < m) (π : Fin m → SimplexQuotient ha)
    (μ₀ : SimplexQuotient ha) :
    IsMinOn (fun μ ↦ ∑ i, Metric.infDist (π i)
        (simplexAffineLine ha (simplexSampleMean ha hm π) μ) ^ 2)
        {μ | simplexNorm ha μ = 1} μ₀ ↔
      IsMinOn (fun v ↦ ∑ i, Metric.infDist (zeroSumToEuclidean (simplexLog ha (π i)))
        (euclidAffineLine (euclidSampleMean hm (fun j ↦ zeroSumToEuclidean (simplexLog ha (π j))))
          v) ^ 2)
        {v | ‖v‖ = 1} (zeroSumToEuclidean (simplexLog ha μ₀)) := by
  let f : SimplexQuotient ha → ℝ := fun μ ↦ ∑ i,
    Metric.infDist (π i) (simplexAffineLine ha (simplexSampleMean ha hm π) μ) ^ 2
  let g : zeroSumEuclidean ι → ℝ := fun v ↦ ∑ i, Metric.infDist
    (zeroSumToEuclidean (simplexLog ha (π i)))
    (euclidAffineLine (euclidSampleMean hm (fun j ↦ zeroSumToEuclidean (simplexLog ha (π j))))
      v) ^ 2
  have hfg (μ : SimplexQuotient ha) : f μ = g (zeroSumToEuclidean (simplexLog ha μ)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [infDist_simplexAffineLine_eq ha hm π i μ]
  change IsMinOn f {μ | simplexNorm ha μ = 1} μ₀ ↔
    IsMinOn g {v | ‖v‖ = 1} (zeroSumToEuclidean (simplexLog ha μ₀))
  refine ⟨fun hmin v hv ↦ ?_, fun hmin μ hμ ↦ ?_⟩
  · let μ := simplexExp ha (zeroSumFromEuclidean v)
    have hμv : zeroSumToEuclidean (simplexLog ha μ) = v := by
      rw [simplexLog_simplexExp, ← zeroSumToEuclidean_symm, ContinuousLinearEquiv.apply_symm_apply]
    change g (zeroSumToEuclidean (simplexLog ha μ₀)) ≤ g v; rw [← hfg μ₀, ← hμv, ← hfg μ]
    exact hmin (by change simplexNorm ha μ = 1; rw [simplexNorm_def, hμv]; exact hv)
  · change f μ₀ ≤ f μ; rw [hfg μ₀, hfg μ]
    exact hmin (by
      change ‖zeroSumToEuclidean (simplexLog ha μ)‖ = 1; rw [← simplexNorm_def]; exact hμ)

end VariationalPCA

/-! ### 3. Normal Distribution on the Simplex (Definition 2, L557–597) -/

section SimplexGaussian

variable {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ} (ha : HasSameSign a)

/-- **Definition 2** (, `BG_QuotientMetrics.tex`, lines 557–559): a random
vector `X : Ω → SimplexQuotient ha` has a normal distribution on the simplex iff it is
measurable and every scalar projection `ω ↦ ⟨μ, X ω⟩_{C_a}` has a real Gaussian law. -/
def IsSimplexGaussian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → SimplexQuotient ha) : Prop :=
  Measurable X ∧
    ∀ μ : SimplexQuotient ha, ProbabilityTheory.HasGaussianLaw (fun ω ↦ simplexInner ha μ (X ω)) P

/-- Definitional characterization of `IsSimplexGaussian`. -/
lemma isSimplexGaussian_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → SimplexQuotient ha) :
    IsSimplexGaussian ha P X ↔ Measurable X ∧
      ∀ μ : SimplexQuotient ha,
        ProbabilityTheory.HasGaussianLaw (fun ω ↦ simplexInner ha μ (X ω)) P := Iff.rfl

/-- Characterization of `IsSimplexGaussian` via existence of real Gaussian parameters `(m, v)`
for each projection `⟨μ, X⟩_{C_a}` (`BG_QuotientMetrics.tex`, line 558). -/
theorem isSimplexGaussian_iff_exists_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → SimplexQuotient ha) :
    IsSimplexGaussian ha P X ↔
      Measurable X ∧ ∀ μ : SimplexQuotient ha, ∃ (m : ℝ) (v : ℝ≥0),
        ProbabilityTheory.HasLaw (fun ω ↦ simplexInner ha μ (X ω))
          (ProbabilityTheory.gaussianReal m v) P := by
  rw [isSimplexGaussian_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun μ ↦ ⟨fun h ↦
    ⟨P[fun ω ↦ simplexInner ha μ (X ω)], Var[fun ω ↦ simplexInner ha μ (X ω); P].toNNReal,
      h.aemeasurable, h.map_eq_gaussianReal⟩, fun ⟨_, _, hlaw⟩ ↦ hlaw.hasGaussianLaw⟩

section BasisAndCoordinates

variable {κ : Type*} [Fintype κ] (B : OrthonormalBasis κ ℝ (zeroSumEuclidean ι))

/-- Orthonormal basis vector `b_k = Exp_{C_a}(B_k)` on `SimplexQuotient ha`
(`BG_QuotientMetrics.tex`, line 562). -/
noncomputable def basisSimplex (k : κ) : SimplexQuotient ha :=
  simplexExp ha (zeroSumFromEuclidean (B k))

/-- Definitional unfolding of `basisSimplex`. -/
lemma basisSimplex_def (k : κ) :
    basisSimplex ha B k = simplexExp ha (zeroSumFromEuclidean (B k)) := by rw [basisSimplex]

/-- Euclidean log coordinates of `basisSimplex ha B k` recover `B k`. -/
@[simp] theorem zeroSumToEuclidean_simplexLog_basisSimplex (k : κ) :
    zeroSumToEuclidean (simplexLog ha (basisSimplex ha B k)) = B k := by
  rw [basisSimplex_def, simplexLog_simplexExp, ← zeroSumToEuclidean_symm,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Every basis vector `basisSimplex ha B k` has unit simplex norm. -/
theorem simplexNorm_basisSimplex (k : κ) : simplexNorm ha (basisSimplex ha B k) = 1 := by
  rw [simplexNorm_def, zeroSumToEuclidean_simplexLog_basisSimplex]; exact B.norm_eq_one k

/-- Inner product between two basis vectors `basisSimplex ha B k₁` and `basisSimplex ha B k₂`. -/
theorem simplexInner_basisSimplex [DecidableEq κ] (k₁ k₂ : κ) :
    simplexInner ha (basisSimplex ha B k₁) (basisSimplex ha B k₂) = if k₁ = k₂ then 1 else 0 := by
  rw [simplexInner_def, zeroSumToEuclidean_simplexLog_basisSimplex,
    zeroSumToEuclidean_simplexLog_basisSimplex]; exact B.inner_eq_ite k₁ k₂

/-- Linear isometry equivalence `Additive (SimplexQuotient ha) ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ`
given by coordinates in the orthonormal basis `B`. -/
noncomputable def coordIsometryBasis : Additive (SimplexQuotient ha) ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ :=
  (simplexLogIsometryEquiv ha).trans B.repr

/-- Continuous linear equivalence `T : Additive (SimplexQuotient ha) ≃L[ℝ] EuclideanSpace ℝ κ`
associating to each point on the simplex its coordinates in the orthonormal basis `B`
(`BG_QuotientMetrics.tex`, line 609). -/
noncomputable def coordEquivBasis : Additive (SimplexQuotient ha) ≃L[ℝ] EuclideanSpace ℝ κ :=
  (coordIsometryBasis ha B).toContinuousLinearEquiv

/-- Definitional unfolding of `coordEquivBasis`. -/
lemma coordEquivBasis_def : coordEquivBasis ha B =
    (coordIsometryBasis ha B).toContinuousLinearEquiv := by rw [coordEquivBasis]

/-- Action of `coordEquivBasis` in terms of `B.repr` and `zeroSumToEuclidean ∘ simplexLog`. -/
theorem coordEquivBasis_eq_repr (π : Additive (SimplexQuotient ha)) :
    coordEquivBasis ha B π = B.repr (zeroSumToEuclidean (simplexLog ha π.toMul)) := by
  change B.repr (simplexLogIsometryEquiv ha π) = _; rw [simplexLogIsometryEquiv_apply]

/-- Action of `(coordEquivBasis ha B).symm` via `simplexExp ∘ zeroSumFromEuclidean`. -/
theorem coordEquivBasis_symm_eq_ofMul (z : EuclideanSpace ℝ κ) :
    (coordEquivBasis ha B).symm z =
      Additive.ofMul (simplexExp ha (zeroSumFromEuclidean (B.repr.symm z))) := by
  change (simplexLogIsometryEquiv ha).symm (B.repr.symm z) = _
  rw [simplexLogIsometryEquiv_symm_apply]

/-- The `k`-th coordinate of `π` under `coordEquivBasis ha B` is `⟨b_k, π⟩_{C_a}`. -/
@[simp] theorem coordEquivBasis_apply (π : Additive (SimplexQuotient ha)) (k : κ) :
    coordEquivBasis ha B π k = simplexInner ha (basisSimplex ha B k) π.toMul := by
  rw [coordEquivBasis_eq_repr, B.repr_apply_apply, simplexInner_def,
    zeroSumToEuclidean_simplexLog_basisSimplex]

/-- Inverse of `coordEquivBasis ha B` expands a coordinate vector in the basis `basisSimplex`. -/
@[simp] theorem coordEquivBasis_symm_apply (z : EuclideanSpace ℝ κ) :
    (coordEquivBasis ha B).symm z = ∑ k, z k • Additive.ofMul (basisSimplex ha B k) := by
  rw [coordEquivBasis_symm_eq_ofMul, ← simplexLogIsometryEquiv_symm_apply ha (B.repr.symm z),
    show B.repr.symm z = ∑ k, z k • B k from by
      simpa [LinearIsometryEquiv.apply_symm_apply] using (B.sum_repr (B.repr.symm z)).symm, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [map_smul, simplexLogIsometryEquiv_symm_apply, ← basisSimplex_def ha B k]

/-- Orthogonal basis expansion `π = ∑_k ⟨b_k, π⟩_{C_a} ⊙_{C_a} b_k` on `SimplexQuotient ha`
(`BG_QuotientMetrics.tex`, line 571). -/
theorem basisSimplex_decomp (π : SimplexQuotient ha) :
    Additive.ofMul π =
      ∑ k, simplexInner ha (basisSimplex ha B k) π • Additive.ofMul (basisSimplex ha B k) := by
  have h := ((coordEquivBasis ha B).symm_apply_apply (Additive.ofMul π)).symm
  rw [coordEquivBasis_symm_apply] at h; convert h using 2 with k; rw [coordEquivBasis_apply]; rfl

private lemma coordEquivBasis_ofMul_eq_of_decomp {Ω : Type*} {X : Ω → SimplexQuotient ha}
    {Z : Ω → EuclideanSpace ℝ κ}
    (hdecomp : ∀ ω, Additive.ofMul (X ω) = ∑ k, Z ω k • Additive.ofMul (basisSimplex ha B k)) :
    (fun ω ↦ coordEquivBasis ha B (Additive.ofMul (X ω))) = Z := by
  classical
  ext ω k
  have h1 : coordEquivBasis ha B (Additive.ofMul (X ω)) =
      ∑ x, Z ω x • coordEquivBasis ha B (Additive.ofMul (basisSimplex ha B x)) := by
    rw [hdecomp ω, map_sum]; exact Finset.sum_congr rfl fun x _ ↦ map_smul _ _ _
  simpa [coordEquivBasis_apply, simplexInner_basisSimplex] using
    congrArg (fun v : EuclideanSpace ℝ κ ↦ v k) h1

private lemma simplexInner_coordEquivBasis_symm (c : EuclideanSpace ℝ κ) (π : SimplexQuotient ha) :
    ⟪c, coordEquivBasis ha B (Additive.ofMul π)⟫_ℝ =
      simplexInner ha (Additive.toMul ((coordEquivBasis ha B).symm c)) π := by
  have hL : coordIsometryBasis ha B ((coordEquivBasis ha B).symm c) = c :=
    (coordEquivBasis ha B).apply_symm_apply c
  nth_rw 1 [← hL]
  exact (coordIsometryBasis ha B).inner_map_map ((coordEquivBasis ha B).symm c) (Additive.ofMul π)

private lemma measurable_coordEquivBasis_ofMul :
    Measurable (fun π : SimplexQuotient ha ↦ coordEquivBasis ha B (Additive.ofMul π)) := by
  rw [show (fun π : SimplexQuotient ha ↦ coordEquivBasis ha B (Additive.ofMul π)) =
      fun π ↦ B.repr (zeroSumToEuclidean (simplexLog ha π)) from
    funext fun π ↦ coordEquivBasis_eq_repr ha B (Additive.ofMul π)]
  exact B.repr.continuous.measurable.comp (measurable_zeroSumToEuclidean_simplexLog ha)

/-- Every random vector `Z : Ω → EuclideanSpace ℝ κ` with `HasGaussianLaw Z P` has law
`multivariateGaussian (∫ ω, Z ω ∂P) (TauCeti.covMatrix (P.map Z))`. -/
theorem hasLaw_multivariateGaussian_of_hasGaussianLaw [DecidableEq κ]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ κ}
    (hZ : ProbabilityTheory.HasGaussianLaw Z P) :
    ProbabilityTheory.HasLaw Z
      (ProbabilityTheory.multivariateGaussian (∫ ω, Z ω ∂P) (TauCeti.covMatrix (P.map Z))) P := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hmap : MemLp id 2 (P.map Z) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hZ.aemeasurable).2 hZ.memLp_two
  refine ⟨hZ.aemeasurable, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  rw [hZ.charFun_map_eq t,
    ProbabilityTheory.charFun_multivariateGaussian (TauCeti.posSemidef_covMatrix (P.map Z) hmap) t,
    show P[fun ω ↦ ⟪t, Z ω⟫_ℝ] = ⟪t, ∫ ω, Z ω ∂P⟫_ℝ from
      (innerSL ℝ t).integral_comp_comm hZ.integrable,
    show Var[fun ω ↦ ⟪t, Z ω⟫_ℝ; P] = t.ofLp ⬝ᵥ (TauCeti.covMatrix (P.map Z)).mulVec t.ofLp from by
      rw [show Var[fun ω ↦ ⟪t, Z ω⟫_ℝ; P] =
          Var[fun z : EuclideanSpace ℝ κ ↦ ⟪t, z⟫_ℝ; P.map Z] from
          (ProbabilityTheory.variance_map (by fun_prop) hZ.aemeasurable).symm,
        ← ProbabilityTheory.covariance_self (by fun_prop),
        ← ProbabilityTheory.covarianceBilin_apply_eq_cov hmap,
        TauCeti.covarianceBilin_eq_covMatrix (P.map Z) hmap t t, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _]

/-- **Orthonormal basis characterization of simplex normality** (`BG_QuotientMetrics.tex`,
lines 562–581): `X` is normal on `SimplexQuotient ha` if and only if its coordinates `Z` in
an orthonormal basis `B` form a multivariate Gaussian random vector. -/
theorem isSimplexGaussian_iff_exists_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : Ω → SimplexQuotient ha) :
    IsSimplexGaussian ha P X ↔
      ∃ Z : Ω → EuclideanSpace ℝ κ, Measurable Z ∧ ProbabilityTheory.HasGaussianLaw Z P ∧
        ∀ ω, Additive.ofMul (X ω) = ∑ k, Z ω k • Additive.ofMul (basisSimplex ha B k) := by
  refine ⟨fun ⟨hXm, hproj⟩ ↦ ?_, fun ⟨Z, hZm, hZ, hdecomp⟩ ↦ ?_⟩
  · let Z : Ω → EuclideanSpace ℝ κ := fun ω ↦ coordEquivBasis ha B (Additive.ofMul (X ω))
    have hZm : Measurable Z := (measurable_coordEquivBasis_ofMul ha B).comp hXm
    refine ⟨Z, hZm, (ProbabilityTheory.hasGaussianLaw_iff_charFunDual_map_eq
        hZm.aemeasurable).2 fun L ↦ ?_, fun ω ↦ by simpa [Z] using basisSimplex_decomp ha B (X ω)⟩
    let c := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ)).symm L
    have hGL : ProbabilityTheory.HasGaussianLaw (L ∘ Z) P := by
      change ProbabilityTheory.HasGaussianLaw (fun ω ↦ L (Z ω)) P
      rw [show (fun ω ↦ L (Z ω)) =
          fun ω ↦ simplexInner ha (Additive.toMul ((coordEquivBasis ha B).symm c)) (X ω) from
        funext fun ω ↦ by
          rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)]
          exact simplexInner_coordEquivBasis_symm ha B c (X ω)]
      exact hproj _
    rw [show charFunDual (P.map Z) L =
        charFunDual (P.map (L ∘ Z)) (ContinuousLinearMap.id ℝ ℝ) from by
      rw [MeasureTheory.charFunDual_apply, MeasureTheory.charFunDual_apply,
        integral_map hZm.aemeasurable (by fun_prop),
        integral_map (L.continuous.measurable.comp hZm).aemeasurable (by fun_prop)]; rfl,
      hGL.charFunDual_map_eq (ContinuousLinearMap.id ℝ ℝ)]; rfl
  · have hXeq : X = fun ω ↦ Additive.toMul ((coordEquivBasis ha B).symm (Z ω)) := funext fun ω ↦ by
      have h := congrArg Additive.toMul (hdecomp ω)
      rwa [← coordEquivBasis_symm_apply ha B (Z ω)] at h
    have hXm : Measurable X := by
      rw [show X = (fun z ↦ simplexExp ha (zeroSumFromEuclidean (B.repr.symm z))) ∘ Z from
        funext fun ω ↦ by
          simp only [Function.comp_apply, hXeq, coordEquivBasis_symm_eq_ofMul]; rfl]
      exact ((measurable_simplexExp ha).comp (zeroSumFromEuclidean.continuous.measurable.comp
        B.repr.symm.continuous.measurable)).comp hZm
    refine ⟨hXm, fun μ ↦ ?_⟩
    let L :=
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ) (coordEquivBasis ha B (Additive.ofMul μ))
    rw [show (fun ω ↦ simplexInner ha μ (X ω)) = fun ω ↦ L (Z ω) from funext fun ω ↦ by
      rw [hXeq]; simp only [L, InnerProductSpace.toDual_apply_apply]
      have h1 := (simplexInner_coordEquivBasis_symm ha B (coordEquivBasis ha B (Additive.ofMul μ))
        (Additive.toMul ((coordEquivBasis ha B).symm (Z ω)))).symm
      rwa [(coordEquivBasis ha B).symm_apply_apply, toMul_ofMul,
        ofMul_toMul, (coordEquivBasis ha B).apply_symm_apply] at h1]
    exact hZ.map_fun L

/-- Expected value of a simplex random vector in terms of its basis coordinate expectations
(`BG_QuotientMetrics.tex`, lines 584–586). -/
theorem simplexExpectation_of_basis_decomp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → SimplexQuotient ha} {Z : Ω → EuclideanSpace ℝ κ} (hZ : Integrable Z P)
    (hdecomp : ∀ ω, Additive.ofMul (X ω) = ∑ k, Z ω k • Additive.ofMul (basisSimplex ha B k)) :
    Additive.ofMul (simplexExpectation ha P X) =
      ∑ k, (∫ ω, Z ω k ∂P) • Additive.ofMul (basisSimplex ha B k) := by
  have hZeq : (fun ω ↦ zeroSumToEuclidean (simplexLog ha (X ω))) = fun ω ↦ B.repr.symm (Z ω) := by
    ext ω i; have h := congrFun (coordEquivBasis_ofMul_eq_of_decomp ha B hdecomp) ω
    rw [coordEquivBasis_eq_repr] at h
    simpa [LinearIsometryEquiv.symm_apply_apply] using congrArg (fun v ↦ (B.repr.symm v).1 i) h
  have hmean : coordEquivBasis ha B (Additive.ofMul (simplexExpectation ha P X)) = ∫ ω, Z ω ∂P := by
    rw [coordEquivBasis_eq_repr, toMul_ofMul,
      zeroSumToEuclidean_simplexLog_simplexExpectation, hZeq]
    change (B.repr.toLinearIsometry) (∫ ω, B.repr.symm (Z ω) ∂P) = _
    rw [← B.repr.toLinearIsometry.integral_comp_comm]
    change ∫ ω, B.repr (B.repr.symm (Z ω)) ∂P = _; simp [LinearIsometryEquiv.apply_symm_apply]
  rw [← (coordEquivBasis ha B).symm_apply_apply (Additive.ofMul _), hmean,
    coordEquivBasis_symm_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [eval_integral_piLp (q := 2) (fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hZ) k]

/-- Covariance matrix `Σ_B` of `X` with respect to the orthonormal basis `B`
(`BG_QuotientMetrics.tex`, line 587). -/
noncomputable def simplexCovMatrix {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → SimplexQuotient ha) : Matrix κ κ ℝ :=
  TauCeti.covMatrix (P.map (fun ω ↦ coordEquivBasis ha B (Additive.ofMul (X ω))))

/-- Definitional unfolding of `simplexCovMatrix`. -/
lemma simplexCovMatrix_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → SimplexQuotient ha) : simplexCovMatrix ha B P X =
      TauCeti.covMatrix (P.map (fun ω ↦ coordEquivBasis ha B (Additive.ofMul (X ω)))) := by
  rw [simplexCovMatrix]

/-- `(i, j)`-entry of `simplexCovMatrix` is `cov[⟨b_i, X⟩_{C_a}, ⟨b_j, X⟩_{C_a}; P]`. -/
@[simp] theorem simplexCovMatrix_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → SimplexQuotient ha} (hX : AEMeasurable X P) (i j : κ) :
    simplexCovMatrix ha B P X i j =
      cov[fun ω ↦ simplexInner ha (basisSimplex ha B i) (X ω),
        fun ω ↦ simplexInner ha (basisSimplex ha B j) (X ω); P] := by
  rw [simplexCovMatrix_def, TauCeti.covMatrix_apply, ProbabilityTheory.covariance_map (by fun_prop)
    (by fun_prop) (show AEMeasurable (fun ω ↦ coordEquivBasis ha B (Additive.ofMul (X ω))) P from
      (measurable_coordEquivBasis_ofMul ha B).comp_aemeasurable hX)]
  congr 1 <;> ext ω <;> simp [coordEquivBasis_apply]

/-- `simplexCovMatrix` agrees with `TauCeti.covMatrix (P.map Z)` under basis decomposition. -/
theorem simplexCovMatrix_eq_covMatrix_of_decomp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → SimplexQuotient ha} {Z : Ω → EuclideanSpace ℝ κ}
    (hdecomp : ∀ ω, Additive.ofMul (X ω) = ∑ k, Z ω k • Additive.ofMul (basisSimplex ha B k)) :
    simplexCovMatrix ha B P X = TauCeti.covMatrix (P.map Z) := by
  rw [simplexCovMatrix_def, coordEquivBasis_ofMul_eq_of_decomp ha B hdecomp]

/-- **Standard normal case on the simplex** (`BG_QuotientMetrics.tex`, lines 594–597): when
`Z ~ N(0, I_κ)`, `E_a[X] = e_a` and `Σ_B = I_κ`. -/
theorem simplexGaussian_std_mean_cov [DecidableEq κ] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → SimplexQuotient ha} {Z : Ω → EuclideanSpace ℝ κ}
    (hZ : ProbabilityTheory.HasLaw Z (ProbabilityTheory.multivariateGaussian 0 1) P)
    (hdecomp : ∀ ω, Additive.ofMul (X ω) = ∑ k, Z ω k • Additive.ofMul (basisSimplex ha B k)) :
    simplexExpectation ha P X = 1 ∧ simplexCovMatrix ha B P X = 1 ∧
      TauCeti.covMatrix (P.map Z) = 1 := by
  have hZint : Integrable Z P := hZ.hasGaussianLaw.integrable
  have hexp : simplexExpectation ha P X = 1 := by
    have hcoord : ∀ k, ∫ ω, Z ω k ∂P = 0 := fun k ↦ by
      rw [← eval_integral_piLp (q := 2)
        (fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hZint) k,
        TauCeti.Probability.integral_of_hasLaw_multivariateGaussian hZ]; rfl
    simpa [hcoord] using simplexExpectation_of_basis_decomp ha B hZint hdecomp
  have hcov : TauCeti.covMatrix (P.map Z) = 1 := by
    rw [hZ.map_eq,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosDef.one.posSemidef]
  exact ⟨hexp, (simplexCovMatrix_eq_covMatrix_of_decomp ha B hdecomp).trans hcov, hcov⟩

/-- Connection from i.i.d. `N(0, 1)` scalar coordinates (`BG_QuotientMetrics.tex`, line 589) to
`multivariateGaussian 0 1`, `simplexExpectation ha P X = 1`, and `simplexCovMatrix ha B P X = 1`. -/
theorem simplexGaussian_iid_std_mean_cov [DecidableEq κ] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → SimplexQuotient ha} {Z : Ω → EuclideanSpace ℝ κ}
    (hZind : ProbabilityTheory.iIndepFun (fun k ω ↦ Z ω k) P)
    (hZmarg : ∀ k, ProbabilityTheory.HasLaw (fun ω ↦ Z ω k) (ProbabilityTheory.gaussianReal 0 1) P)
    (hdecomp : ∀ ω, Additive.ofMul (X ω) = ∑ k, Z ω k • Additive.ofMul (basisSimplex ha B k)) :
    ProbabilityTheory.HasLaw Z (ProbabilityTheory.multivariateGaussian 0 1) P ∧
      simplexExpectation ha P X = 1 ∧ simplexCovMatrix ha B P X = 1 := by
  have hcoord : AEMeasurable (fun ω k ↦ Z ω k) P :=
    aemeasurable_pi_iff.mpr fun k ↦ (hZmarg k).aemeasurable
  have hZlaw : ProbabilityTheory.HasLaw Z (ProbabilityTheory.multivariateGaussian 0 1) P := by
    refine ⟨(PiLp.continuous_toLp (p := 2) (β := fun _ : κ ↦ ℝ)).measurable.comp_aemeasurable
      hcoord, ?_⟩
    rw [show Z = (WithLp.toLp 2) ∘ (fun ω k ↦ Z ω k) from funext fun _ ↦ rfl,
      ← AEMeasurable.map_map_of_aemeasurable (PiLp.continuous_toLp (p := 2)
        (β := fun _ : κ ↦ ℝ)).measurable.aemeasurable hcoord,
      hZind.map_fun_eq_pi_map fun k ↦ (hZmarg k).aemeasurable]
    simp_rw [fun k ↦ (hZmarg k).map_eq]
    exact (TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0).symm
  exact ⟨hZlaw, simplexGaussian_std_mean_cov ha B hZlaw hdecomp |>.imp id And.left⟩

end BasisAndCoordinates

end SimplexGaussian

/-! ### 4. Pushforward Lebesgue Measure `ν_T` and Repaired Density (L609–615) -/

section Density

variable {ι κ : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ} (ha : HasSameSign a)
variable [Fintype κ] (B : OrthonormalBasis κ ℝ (zeroSumEuclidean ι))

/-- Measurable equivalence `SimplexQuotient ha ≃ᵐ EuclideanSpace ℝ κ` via `coordEquivBasis`. -/
noncomputable def coordMeasurableEquivBasis : SimplexQuotient ha ≃ᵐ EuclideanSpace ℝ κ :=
  ((simplexLogEuclidHomeomorph ha).trans B.repr.toHomeomorph).toMeasurableEquiv

/-- Forward evaluation of `coordMeasurableEquivBasis`. -/
@[simp] theorem coordMeasurableEquivBasis_apply (π : SimplexQuotient ha) :
    coordMeasurableEquivBasis ha B π = coordEquivBasis ha B (Additive.ofMul π) := by
  change B.repr (simplexLogEuclidHomeomorph ha π) = _
  rw [simplexLogEuclidHomeomorph_apply, coordEquivBasis_eq_repr]; rfl

/-- Inverse evaluation of `coordMeasurableEquivBasis`. -/
@[simp] theorem coordMeasurableEquivBasis_symm_apply (z : EuclideanSpace ℝ κ) :
    (coordMeasurableEquivBasis ha B).symm z = Additive.toMul ((coordEquivBasis ha B).symm z) := by
  change (simplexLogEuclidHomeomorph ha).symm (B.repr.symm z) = _
  rw [simplexLogEuclidHomeomorph_symm_apply, coordEquivBasis_symm_eq_ofMul]; rfl

/-- Pushforward Lebesgue measure `ν_T(A) := ν(T(A))` on `SimplexQuotient ha`
(`BG_QuotientMetrics.tex`, line 609). -/
noncomputable def pushforwardVolume : Measure (SimplexQuotient ha) :=
  (volume : Measure (EuclideanSpace ℝ κ)).map
    (fun z ↦ Additive.toMul ((coordEquivBasis ha B).symm z))

/-- Definitional unfolding of `pushforwardVolume`. -/
lemma pushforwardVolume_def : pushforwardVolume ha B = (volume : Measure (EuclideanSpace ℝ κ)).map
    (fun z ↦ Additive.toMul ((coordEquivBasis ha B).symm z)) := by rw [pushforwardVolume]

private lemma pushforwardVolume_eq_map : pushforwardVolume ha B =
    (volume : Measure (EuclideanSpace ℝ κ)).map (coordMeasurableEquivBasis ha B).symm := by
  rw [pushforwardVolume_def]; congr 1
  exact funext fun z ↦ (coordMeasurableEquivBasis_symm_apply ha B z).symm

/-- `pushforwardVolume ha B` is `σ`-finite. -/
instance instSigmaFinitePushforwardVolume : SigmaFinite (pushforwardVolume ha B) := by
  rw [pushforwardVolume_eq_map]; exact (coordMeasurableEquivBasis ha B).symm.sigmaFinite_map

/-- Explicit evaluation `ν_T(A) = ν(T(A))` on Borel sets (`BG_QuotientMetrics.tex`, line 609). -/
theorem pushforwardVolume_apply {A : Set (SimplexQuotient ha)} (hA : MeasurableSet A) :
    pushforwardVolume ha B A = volume ((fun π ↦ coordEquivBasis ha B (Additive.ofMul π)) '' A) := by
  let e := coordMeasurableEquivBasis ha B
  rw [pushforwardVolume_eq_map, show (fun π ↦ coordEquivBasis ha B (Additive.ofMul π)) = e from
      funext fun π ↦ (coordMeasurableEquivBasis_apply ha B π).symm,
    Measure.map_apply e.symm.measurable hA, ← e.image_eq_preimage_symm]

private lemma eq_coordMeasurableEquivBasis_symm_of_decomp {Ω : Type*} {X : Ω → SimplexQuotient ha}
    {Z : Ω → EuclideanSpace ℝ κ}
    (hdecomp : ∀ ω, Additive.ofMul (X ω) = ∑ k, Z ω k • Additive.ofMul (basisSimplex ha B k)) :
    X = (coordMeasurableEquivBasis ha B).symm ∘ Z := funext fun ω ↦ by
  simpa using congrArg (fun z ↦ Additive.toMul ((coordEquivBasis ha B).symm z))
    (congrFun (coordEquivBasis_ofMul_eq_of_decomp ha B hdecomp) ω)

private lemma pdf_eq_comp_coordMeasurable [DecidableEq κ] (m : EuclideanSpace ℝ κ)
    (S : Matrix κ κ ℝ) :
    (fun π ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m S
      (coordEquivBasis ha B (Additive.ofMul π)))) =
      TauCeti.Probability.multivariateGaussianPDF m S ∘ coordMeasurableEquivBasis ha B :=
  funext fun π ↦ by rw [TauCeti.Probability.multivariateGaussianPDF_def]; simp

/-- **Repaired density of a nondegenerate simplex Gaussian** (`BG_QuotientMetrics.tex`,
lines 609–614; repairing the inverted normalizing constant in line 611): if `Z ~ N(m, S)` with
`S` positive definite and `X = ∑_k Z_k ⊙_{C_a} b_k`, then the law of `X` equals
`(pushforwardVolume ha B).withDensity` of `multivariateGaussianPDFReal m S ∘ T`. -/
theorem simplexGaussian_eq_withDensity [DecidableEq κ] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → SimplexQuotient ha} {Z : Ω → EuclideanSpace ℝ κ}
    {m : EuclideanSpace ℝ κ} {S : Matrix κ κ ℝ} (hS : S.PosDef)
    (hZ : ProbabilityTheory.HasLaw Z (ProbabilityTheory.multivariateGaussian m S) P)
    (hdecomp : ∀ ω, Additive.ofMul (X ω) = ∑ k, Z ω k • Additive.ofMul (basisSimplex ha B k)) :
    P.map X = (pushforwardVolume ha B).withDensity (fun π ↦
      ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m S
        (coordEquivBasis ha B (Additive.ofMul π)))) := by
  let e := coordMeasurableEquivBasis ha B
  rw [eq_coordMeasurableEquivBasis_symm_of_decomp ha B hdecomp,
    ← AEMeasurable.map_map_of_aemeasurable e.symm.measurable.aemeasurable hZ.aemeasurable,
    hZ.map_eq, TauCeti.Probability.multivariateGaussian_eq_withDensity hS m]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply e.symm.measurable hs, withDensity_apply _ (e.symm.measurable hs),
    withDensity_apply _ hs, pushforwardVolume_eq_map, pdf_eq_comp_coordMeasurable,
    setLIntegral_map hs ((TauCeti.Probability.measurable_multivariateGaussianPDF m S).comp
      e.measurable) e.symm.measurable]
  refine setLIntegral_congr_fun (e.symm.measurable hs) fun z _ ↦ ?_
  change TauCeti.Probability.multivariateGaussianPDF m S z =
    TauCeti.Probability.multivariateGaussianPDF m S (e (e.symm z)); rw [e.apply_symm_apply]

/-- A nondegenerate simplex Gaussian has a Radon–Nikodym density with respect to
`pushforwardVolume ha B`, equal to `multivariateGaussianPDFReal m S ∘ T`. -/
theorem simplexGaussian_hasPDF [DecidableEq κ] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → SimplexQuotient ha} {Z : Ω → EuclideanSpace ℝ κ}
    {m : EuclideanSpace ℝ κ} {S : Matrix κ κ ℝ} (hS : S.PosDef)
    (hZ : ProbabilityTheory.HasLaw Z (ProbabilityTheory.multivariateGaussian m S) P)
    (hdecomp : ∀ ω, Additive.ofMul (X ω) = ∑ k, Z ω k • Additive.ofMul (basisSimplex ha B k)) :
    HasPDF X P (pushforwardVolume ha B) :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity (by
      rw [pdf_eq_comp_coordMeasurable]
      exact ((TauCeti.Probability.measurable_multivariateGaussianPDF m S).comp
        (coordMeasurableEquivBasis ha B).measurable).aemeasurable)
    ⟨by rw [eq_coordMeasurableEquivBasis_symm_of_decomp ha B hdecomp]
        exact (coordMeasurableEquivBasis ha B).symm.measurable.comp_aemeasurable hZ.aemeasurable,
      simplexGaussian_eq_withDensity ha B hS hZ hdecomp⟩

/-- Explicit normalizing-factor expression for the repaired simplex Gaussian density
(`BG_QuotientMetrics.tex`, line 611 repaired). -/
theorem simplexGaussian_pdfReal_formula [DecidableEq κ] {m : EuclideanSpace ℝ κ}
    {S : Matrix κ κ ℝ} (hS : S.PosDef) (π : SimplexQuotient ha) :
    TauCeti.Probability.multivariateGaussianPDFReal m S
        (coordEquivBasis ha B (Additive.ofMul π)) =
      (√((2 * Real.pi) ^ Fintype.card κ * S.det))⁻¹ *
        Real.exp (-⟪coordEquivBasis ha B (Additive.ofMul π) - m,
          S⁻¹.toEuclideanLin (coordEquivBasis ha B (Additive.ofMul π) - m)⟫_ℝ / 2) := by
  have hdet : 0 < S.det := hS.det_pos; have hpi : 0 < 2 * Real.pi := by positivity
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
    show (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) =
      (√((2 * Real.pi) ^ Fintype.card κ))⁻¹ from by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul hpi.le]; congr 1; ring,
    show S.det ^ (-(1 : ℝ) / 2) = (√S.det)⁻¹ from by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hdet.le]; congr 1; ring,
    Real.sqrt_mul (by positivity), mul_inv]

end Density

end Papers.arxiv_2206_03774
