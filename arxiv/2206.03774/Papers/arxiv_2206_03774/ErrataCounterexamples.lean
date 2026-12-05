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

public import Papers.arxiv_2206_03774.ParticularCases
public import Papers.arxiv_2206_03774.DescriptiveStats

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Formalization Notes Counterexamples for `arXiv:2206.03774`

This module formalizes three genuine-carrier counterexamples on `Fin 2` ($N = 1$) under all
standing assumptions of Birtea and Gavra (`arXiv:2206.03774`), witnessing the three source
discrepancies in `BG_QuotientMetrics.tex`:

1. **Lines 443–446 (`counterexample_weight112_dist_formula_neg`)**: for
   $\mathbf{a} = (1, \dots, 1, 2)$, the printed distance formula omits the exponent `2` on the
   left-hand side and inside both summands on the right-hand side (`paperWeight112DistRHS`). On
   `Fin 2` ($N = 1$), the explicit points $\boldsymbol{\pi}_1 = (1/4, 3/4)$ and
   $\boldsymbol{\pi}_2 = (3/4, 1/4)$ satisfy both `paperWeight112DistRHS 1 π₁ π₂ < 0` and
   `0 < simplexDist (hasSameSign_weight112 1) π₁ π₂`, disproving equality with both
   `d_{C_a}` and `d_{C_a}^2`.
2. **Line 611 (`counterexample_gaussian_density_not_prob_measure`)**: the printed normal density
   writes $\sqrt{(2\pi)^N \det(\Sigma_B)}$ in place of $((2\pi)^N \det(\Sigma_B))^{-1/2}$. On
   `Fin 2` ($N = 1$) with mean `0` and covariance `1`, the printed formula integrates against
   `pushforwardVolume ha B` over `Set.univ` to `ENNReal.ofReal (2 * Real.pi) ≠ 1`, so it does
   not define a probability measure.
3. **Lines 497 and 508 (`counterexample_l1_not_l2_frechetPower_top`)**: Section 5 claims that
   integrability (`L^1`) of $\mathrm{Log}_{\mathcal{C}_a}(X)$ alone guarantees existence and
   uniqueness of a `2`-Fréchet mean minimizing
   $\mathbb{E}[d_{\mathcal{C}_a}^2(\boldsymbol{\lambda}, X)]$. On `Fin 2`, the discrete
   `ℕ`-indexed law `l1NotL2PMF` with weights proportional to $(n + 1)^{-3}$ and random variable
   `l1NotL2SimplexRV` of Euclidean log-norm $n + 1$ satisfies `L^1`-integrability, yet
   `TauCeti.frechetPower 2 (P.map X) μ = ⊤` for every `μ`, leaving
   `TauCeti.IsFrechetBarycenter 2 (P.map X)` empty.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open MeasureTheory ProbabilityTheory Set Finset Filter Function
open scoped Topology ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2206_03774

/-! ### 1. Printed Distance Formula for $\mathbf{a} = (1, \dots, 1, 2)$ (Lines 443–446) -/

section Weight112Erratum

/-- Printed right-hand side of the distance formula for $\mathbf{a} = (1, \dots, 1, 2)$ in
`BG_QuotientMetrics.tex` lines 443–447, which omits the exponent `2` on the left-hand side and
inside both summands on the right-hand side. -/
noncomputable def paperWeight112DistRHS (N : ℕ)
    (π₁ π₂ : SimplexQuotient (hasSameSign_weight112 N)) : ℝ :=
  let M :=
    (∑ j : Fin N, Real.log (π₁.toSimplex.1 j.castSucc / π₂.toSimplex.1 j.castSucc)) +
      r112 N * Real.log (π₁.toSimplex.1 (Fin.last N) / π₂.toSimplex.1 (Fin.last N))
  (∑ i : Fin N, (r112 N) ^ 2 *
    (Real.log (π₁.toSimplex.1 i.castSucc / π₂.toSimplex.1 i.castSucc) -
      M / √((N : ℝ) ^ 2 + 4))) +
  (r112 N) ^ 4 *
    (Real.log (π₁.toSimplex.1 (Fin.last N) / π₂.toSimplex.1 (Fin.last N)) -
      2 * M / √((N : ℝ) ^ 2 + 4))

/-- Definitional expansion of `paperWeight112DistRHS`. -/
lemma paperWeight112DistRHS_def (N : ℕ)
    (π₁ π₂ : SimplexQuotient (hasSameSign_weight112 N)) :
    paperWeight112DistRHS N π₁ π₂ =
      let M :=
        (∑ j : Fin N, Real.log (π₁.toSimplex.1 j.castSucc / π₂.toSimplex.1 j.castSucc)) +
          r112 N * Real.log (π₁.toSimplex.1 (Fin.last N) / π₂.toSimplex.1 (Fin.last N))
      (∑ i : Fin N, (r112 N) ^ 2 *
        (Real.log (π₁.toSimplex.1 i.castSucc / π₂.toSimplex.1 i.castSucc) -
          M / √((N : ℝ) ^ 2 + 4))) +
      (r112 N) ^ 4 *
        (Real.log (π₁.toSimplex.1 (Fin.last N) / π₂.toSimplex.1 (Fin.last N)) -
          2 * M / √((N : ℝ) ^ 2 + 4)) := by
  rw [paperWeight112DistRHS]

/-- Explicit open simplex point `![1 / 4, 3 / 4]` on `Fin 2`. -/
noncomputable def errataSimplexQuarter : OpenSimplexCarrier (Fin 2) :=
  ⟨![1 / 4, 3 / 4], by
    rw [Convexity.mem_openSimplex_iff]
    refine ⟨Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [Fin.sum_univ_two]
    norm_num⟩

/-- Coordinate vector of `errataSimplexQuarter`. -/
lemma errataSimplexQuarter_val :
    errataSimplexQuarter.1 = ![1 / 4, 3 / 4] := by
  rw [errataSimplexQuarter]

/-- Explicit open simplex point `![3 / 4, 1 / 4]` on `Fin 2`. -/
noncomputable def errataSimplexThreeQuarter : OpenSimplexCarrier (Fin 2) :=
  ⟨![3 / 4, 1 / 4], by
    rw [Convexity.mem_openSimplex_iff]
    refine ⟨Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [Fin.sum_univ_two]
    norm_num⟩

/-- Coordinate vector of `errataSimplexThreeQuarter`. -/
lemma errataSimplexThreeQuarter_val :
    errataSimplexThreeQuarter.1 = ![3 / 4, 1 / 4] := by
  rw [errataSimplexThreeQuarter]

/-- Counterexample to the printed distance formula in `BG_QuotientMetrics.tex` lines 443–446
for $\mathbf{a} = (1, 2)$ on `Fin 2` ($N = 1$): at $\boldsymbol{\pi}_1 = (1/4, 3/4)$ and
$\boldsymbol{\pi}_2 = (3/4, 1/4)$, the printed formula is strictly negative while the true
simplex distance is strictly positive, so the printed formula differs from both
$d_{\mathcal{C}_{\mathbf{a}}}(\boldsymbol{\pi}_1, \boldsymbol{\pi}_2)$ and
$d_{\mathcal{C}_{\mathbf{a}}}(\boldsymbol{\pi}_1, \boldsymbol{\pi}_2)^2$. -/
theorem counterexample_weight112_dist_formula_neg :
    let π₁ : SimplexQuotient (hasSameSign_weight112 1) := ⟨errataSimplexQuarter⟩
    let π₂ : SimplexQuotient (hasSameSign_weight112 1) := ⟨errataSimplexThreeQuarter⟩
    paperWeight112DistRHS 1 π₁ π₂ < 0 ∧
      0 < simplexDist (hasSameSign_weight112 1) π₁ π₂ ∧
      paperWeight112DistRHS 1 π₁ π₂ ≠ simplexDist (hasSameSign_weight112 1) π₁ π₂ ∧
      paperWeight112DistRHS 1 π₁ π₂ ≠ simplexDist (hasSameSign_weight112 1) π₁ π₂ ^ 2 := by
  intro π₁ π₂
  have hlog0 : Real.log (π₁.toSimplex.1 (0 : Fin 1).castSucc /
      π₂.toSimplex.1 (0 : Fin 1).castSucc) = -Real.log 3 := by
    change Real.log (errataSimplexQuarter.1 0 / errataSimplexThreeQuarter.1 0) = -Real.log 3
    rw [errataSimplexQuarter_val, errataSimplexThreeQuarter_val]
    norm_num [Matrix.cons_val_zero, ← Real.log_inv]
  have hlog1 : Real.log (π₁.toSimplex.1 (Fin.last 1) /
      π₂.toSimplex.1 (Fin.last 1)) = Real.log 3 := by
    change Real.log (errataSimplexQuarter.1 1 / errataSimplexThreeQuarter.1 1) = Real.log 3
    rw [errataSimplexQuarter_val, errataSimplexThreeQuarter_val]
    norm_num [Matrix.cons_val_one, Matrix.cons_val_zero]
  have hsqrt5_pos : 0 < √(5 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt5_sq : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_cube : √(5 : ℝ) ^ 3 = 5 * √(5 : ℝ) := by
    calc √(5 : ℝ) ^ 3 = √(5 : ℝ) ^ 2 * √(5 : ℝ) := by ring
      _ = 5 * √(5 : ℝ) := by rw [hsqrt5_sq]
  have hsqrt5_four : √(5 : ℝ) ^ 4 = 25 := by
    calc √(5 : ℝ) ^ 4 = (√(5 : ℝ) ^ 2) ^ 2 := by ring
      _ = 25 := by rw [hsqrt5_sq]; norm_num
  have htwo_lt : 2 < √(5 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr_eq : r112 1 = (-1 + √(5 : ℝ)) / 2 := by
    rw [r112_def]
    norm_num
  have hrhs_eq :
      paperWeight112DistRHS 1 π₁ π₂ =
        (r112 1) ^ 2 * Real.log 3 * (3 * (2 - √(5 : ℝ)) / √(5 : ℝ)) := by
    rw [paperWeight112DistRHS_def]
    dsimp only
    rw [Fin.sum_univ_one, Fin.sum_univ_one, hlog0, hlog1]
    have hrad : √(((1 : ℕ) : ℝ) ^ 2 + 4) = √(5 : ℝ) := by norm_num
    rw [hrad, hr_eq]
    field_simp [hsqrt5_pos.ne']
    ring_nf
    simp only [hsqrt5_sq, hsqrt5_cube, hsqrt5_four]
    ring
  have hneg : paperWeight112DistRHS 1 π₁ π₂ < 0 := by
    rw [hrhs_eq]
    have h1 : 0 < (r112 1) ^ 2 * Real.log 3 :=
      mul_pos (sq_pos_of_pos (r112_pos 1)) (Real.log_pos (by norm_num))
    have h2 : 3 * (2 - √(5 : ℝ)) / √(5 : ℝ) < 0 :=
      div_neg_of_neg_of_pos (by linarith) hsqrt5_pos
    exact mul_neg_of_pos_of_neg h1 h2
  have hne_pts : π₁ ≠ π₂ := by
    intro h
    have hc := congrArg (fun π : SimplexQuotient (hasSameSign_weight112 1) ↦ π.toSimplex.1 0) h
    change errataSimplexQuarter.1 0 = errataSimplexThreeQuarter.1 0 at hc
    rw [errataSimplexQuarter_val, errataSimplexThreeQuarter_val] at hc
    norm_num at hc
  have hdist_pos : 0 < simplexDist (hasSameSign_weight112 1) π₁ π₂ := by
    rw [← simplexDist_eq_dist]
    exact dist_pos.mpr hne_pts
  refine ⟨hneg, hdist_pos, (hneg.trans hdist_pos).ne, ?_⟩
  have hsq_nonneg : 0 ≤ simplexDist (hasSameSign_weight112 1) π₁ π₂ ^ 2 := sq_nonneg _
  linarith

end Weight112Erratum

/-! ### 2. Printed Normal Density Normalization (Line 611) -/

section GaussianDensityErratum

/-- Printed normal density formula on `SimplexQuotient ha` from `BG_QuotientMetrics.tex` line
611, which places $\sqrt{(2\pi)^N \det(\Sigma_B)}$ in the numerator instead of the denominator. -/
noncomputable def paperGaussianDensityReal {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] {a : ι → ℝ} (ha : HasSameSign a)
    (B : OrthonormalBasis κ ℝ (zeroSumEuclidean ι))
    (m : EuclideanSpace ℝ κ) (S : Matrix κ κ ℝ) (π : SimplexQuotient ha) : ℝ :=
  let z := coordEquivBasis ha B (Additive.ofMul π) - m
  √((2 * Real.pi) ^ Fintype.card κ * S.det) *
    Real.exp (-⟪z, S⁻¹.toEuclideanLin z⟫_ℝ / 2)

/-- Definitional expansion of `paperGaussianDensityReal`. -/
lemma paperGaussianDensityReal_def {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] {a : ι → ℝ} (ha : HasSameSign a)
    (B : OrthonormalBasis κ ℝ (zeroSumEuclidean ι))
    (m : EuclideanSpace ℝ κ) (S : Matrix κ κ ℝ) (π : SimplexQuotient ha) :
    paperGaussianDensityReal ha B m S π =
      let z := coordEquivBasis ha B (Additive.ofMul π) - m
      √((2 * Real.pi) ^ Fintype.card κ * S.det) *
        Real.exp (-⟪z, S⁻¹.toEuclideanLin z⟫_ℝ / 2) := by
  rw [paperGaussianDensityReal]

/-- Canonical unit vector `(1 / √2, -1 / √2)` in `zeroSumEuclidean (Fin 2)`. -/
noncomputable def canonicalZeroSumUnitFin2 : zeroSumEuclidean (Fin 2) :=
  ⟨WithLp.toLp 2 ![1 / √(2 : ℝ), -1 / √(2 : ℝ)], by
    rw [mem_zeroSumEuclidean_iff, Fin.sum_univ_two]
    change (1 / √(2 : ℝ)) + (-1 / √(2 : ℝ)) = 0
    ring⟩

/-- Coordinate evaluation of `canonicalZeroSumUnitFin2`. -/
@[simp] lemma canonicalZeroSumUnitFin2_val_zero :
    canonicalZeroSumUnitFin2.1 0 = 1 / √(2 : ℝ) := by
  rw [canonicalZeroSumUnitFin2]; rfl

/-- Coordinate evaluation of `canonicalZeroSumUnitFin2` at index `1`. -/
@[simp] lemma canonicalZeroSumUnitFin2_val_one :
    canonicalZeroSumUnitFin2.1 1 = -1 / √(2 : ℝ) := by
  rw [canonicalZeroSumUnitFin2]; rfl

/-- Norm of `canonicalZeroSumUnitFin2` equals `1`. -/
lemma norm_canonicalZeroSumUnitFin2 :
    ‖canonicalZeroSumUnitFin2‖ = 1 := by
  have hsq : ‖canonicalZeroSumUnitFin2‖ ^ 2 = 1 ^ 2 := by
    rw [zeroSumEuclidean_norm_sq_eq, Fin.sum_univ_two, canonicalZeroSumUnitFin2_val_zero,
      canonicalZeroSumUnitFin2_val_one]
    have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    linarith [h2]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Canonical orthonormal basis `Fin 1` of `zeroSumEuclidean (Fin 2)` given by
`canonicalZeroSumUnitFin2`. -/
noncomputable def canonicalZeroSumBasisFin2 :
    OrthonormalBasis (Fin 1) ℝ (zeroSumEuclidean (Fin 2)) :=
  OrthonormalBasis.mk
    (v := fun _ : Fin 1 ↦ canonicalZeroSumUnitFin2)
    (by
      rw [orthonormal_iff_ite]
      intro i j
      rw [Subsingleton.elim i j, real_inner_self_eq_norm_sq, norm_canonicalZeroSumUnitFin2,
        one_pow]
      simp)
    (by
      intro x _
      rw [show Set.range (fun _ : Fin 1 ↦ canonicalZeroSumUnitFin2) = {canonicalZeroSumUnitFin2}
          from by ext y; simp, Submodule.mem_span_singleton]
      refine ⟨√(2 : ℝ) * x.1 0, Subtype.ext (PiLp.ext fun i ↦ ?_)⟩
      have hx : x.1 0 + x.1 1 = 0 := by
        have hsum := mem_zeroSumEuclidean_iff.mp x.2
        rwa [Fin.sum_univ_two] at hsum
      have hsqrt2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      fin_cases i
      · change (√(2 : ℝ) * x.1 0) * canonicalZeroSumUnitFin2.1 0 = x.1 0
        rw [canonicalZeroSumUnitFin2_val_zero]
        field_simp [hsqrt2]
      · change (√(2 : ℝ) * x.1 0) * canonicalZeroSumUnitFin2.1 1 = x.1 1
        rw [canonicalZeroSumUnitFin2_val_one, show x.1 1 = -x.1 0 from by linarith]
        field_simp [hsqrt2])

/-- Evaluation of `canonicalZeroSumBasisFin2` at `0`. -/
@[simp] lemma canonicalZeroSumBasisFin2_apply (k : Fin 1) :
    canonicalZeroSumBasisFin2 k = canonicalZeroSumUnitFin2 := by
  rw [canonicalZeroSumBasisFin2, OrthonormalBasis.coe_mk]

/-- Counterexample to the Gaussian normalization constant in `BG_QuotientMetrics.tex` line 611
on `Fin 2` ($N = 1$): for any parameter vector `a` with `HasSameSign a` and any orthonormal
basis `B` of `zeroSumEuclidean (Fin 2)`, the printed density formula with mean `0` and
covariance `1` integrates against `pushforwardVolume ha B` over `Set.univ` to
`ENNReal.ofReal (2 * Real.pi) ≠ 1`, so its weighted measure is not a probability measure. -/
theorem counterexample_gaussian_density_not_prob_measure
    {a : Fin 2 → ℝ} (ha : HasSameSign a)
    (B : OrthonormalBasis (Fin 1) ℝ (zeroSumEuclidean (Fin 2))) :
    let f : SimplexQuotient ha → ℝ := fun π ↦
      √((2 * Real.pi) ^ 1 * (1 : Matrix (Fin 1) (Fin 1) ℝ).det) *
        Real.exp (-⟪coordEquivBasis ha B (Additive.ofMul π),
          (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.toEuclideanLin
            (coordEquivBasis ha B (Additive.ofMul π))⟫_ℝ / 2)
    (∫⁻ π in Set.univ, ENNReal.ofReal (f π) ∂pushforwardVolume ha B) =
        ENNReal.ofReal (2 * Real.pi) ∧
      ENNReal.ofReal (2 * Real.pi) ≠ 1 ∧
      ¬ IsProbabilityMeasure
          ((pushforwardVolume ha B).withDensity fun π ↦ ENNReal.ofReal (f π)) := by
  intro f
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hsqrt_pos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr hpi_pos
  have hf_eq (π : SimplexQuotient ha) :
      f π = (2 * Real.pi) * TauCeti.Probability.multivariateGaussianPDFReal 0
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (coordEquivBasis ha B (Additive.ofMul π)) := by
    have hpdf := simplexGaussian_pdfReal_formula ha B
      (m := (0 : EuclideanSpace ℝ (Fin 1))) Matrix.PosDef.one π
    simp only [Fintype.card_fin, pow_one, Matrix.det_one, mul_one, sub_zero] at hpdf ⊢
    dsimp only [f]
    rw [hpdf]
    have hmul : √(2 * Real.pi) = (2 * Real.pi) * (√(2 * Real.pi))⁻¹ := by
      have hsq : √(2 * Real.pi) * √(2 * Real.pi) = 2 * Real.pi :=
        Real.mul_self_sqrt hpi_pos.le
      field_simp [hsqrt_pos.ne']
      linarith [hsq]
    simp only [pow_one, Matrix.det_one, mul_one]
    nth_rw 1 [hmul]
    ring
  let e := coordMeasurableEquivBasis ha B
  have hmap : pushforwardVolume ha B =
      (volume : Measure (EuclideanSpace ℝ (Fin 1))).map e.symm := by
    rw [pushforwardVolume_def]
    congr 1
    exact funext fun z ↦ (coordMeasurableEquivBasis_symm_apply ha B z).symm
  have hlint :
      (∫⁻ π in Set.univ, ENNReal.ofReal (f π) ∂pushforwardVolume ha B) =
        ENNReal.ofReal (2 * Real.pi) := by
    rw [setLIntegral_univ]
    have hcongr :
        (fun π ↦ ENNReal.ofReal (f π)) =
          fun π ↦ ENNReal.ofReal (2 * Real.pi) *
            TauCeti.Probability.multivariateGaussianPDF 0
              (1 : Matrix (Fin 1) (Fin 1) ℝ) (e π) := by
      funext π
      rw [hf_eq π, ENNReal.ofReal_mul hpi_pos.le, TauCeti.Probability.multivariateGaussianPDF_def]
      simp [e]
    have he_meas :
        Measurable (fun π : SimplexQuotient ha ↦
          TauCeti.Probability.multivariateGaussianPDF 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) (e π)) :=
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0
        (1 : Matrix (Fin 1) (Fin 1) ℝ)).comp e.measurable
    rw [hcongr, lintegral_const_mul _ he_meas, hmap, lintegral_map he_meas e.symm.measurable]
    have hcomp :
        (fun z ↦ TauCeti.Probability.multivariateGaussianPDF 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (e (e.symm z))) =
          TauCeti.Probability.multivariateGaussianPDF 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      funext z
      rw [e.apply_symm_apply]
    have hprob :
        (∫⁻ z, TauCeti.Probability.multivariateGaussianPDF 0
          (1 : Matrix (Fin 1) (Fin 1) ℝ) z ∂volume) = 1 := by
      have hmeas := TauCeti.Probability.multivariateGaussian_eq_withDensity
        (m := (0 : EuclideanSpace ℝ (Fin 1))) Matrix.PosDef.one
      have huniv := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 1)) ↦ μ Set.univ) hmeas
      rw [measure_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at huniv
      exact huniv.symm
    change ENNReal.ofReal (2 * Real.pi) *
        (∫⁻ z, TauCeti.Probability.multivariateGaussianPDF 0
          (1 : Matrix (Fin 1) (Fin 1) ℝ) (e (e.symm z)) ∂volume) =
      ENNReal.ofReal (2 * Real.pi)
    rw [hcomp, hprob, mul_one]
  have hne : ENNReal.ofReal (2 * Real.pi) ≠ 1 := by
    rw [← ENNReal.ofReal_one, ne_eq, ENNReal.ofReal_eq_ofReal_iff hpi_pos.le zero_le_one]
    have hgt : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
    exact hgt.ne'
  refine ⟨hlint, hne, fun hprob ↦ hne ?_⟩
  have huniv := hprob.measure_univ
  rw [withDensity_apply (fun π ↦ ENNReal.ofReal (f π)) MeasurableSet.univ] at huniv
  exact hlint.symm.trans huniv

/-- Unconditional instantiation of `counterexample_gaussian_density_not_prob_measure` at
`constOne (Fin 2)` and `canonicalZeroSumBasisFin2`. -/
theorem counterexample_gaussian_density_not_prob_measure_canonical :
    (∫⁻ π in Set.univ, ENNReal.ofReal (paperGaussianDensityReal (hasSameSign_constOne (Fin 2))
      canonicalZeroSumBasisFin2 0 1 π)
      ∂pushforwardVolume (hasSameSign_constOne (Fin 2)) canonicalZeroSumBasisFin2) =
        ENNReal.ofReal (2 * Real.pi) ∧
      ENNReal.ofReal (2 * Real.pi) ≠ 1 ∧
      ¬ IsProbabilityMeasure ((pushforwardVolume (hasSameSign_constOne (Fin 2))
        canonicalZeroSumBasisFin2).withDensity fun π ↦
          ENNReal.ofReal (paperGaussianDensityReal (hasSameSign_constOne (Fin 2))
            canonicalZeroSumBasisFin2 0 1 π)) := by
  simpa [paperGaussianDensityReal_def, sub_zero] using
    counterexample_gaussian_density_not_prob_measure
      (hasSameSign_constOne (Fin 2)) canonicalZeroSumBasisFin2

end GaussianDensityErratum

/-! ### 3. Failure of `L^1`-Sufficiency for Fréchet Mean (Lines 497 and 508) -/

section L1FrechetErratum

private lemma summable_inv_succ_cube : Summable (fun n : ℕ ↦ 1 / (n + 1 : ℝ) ^ 3) := by
  have h : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 3) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h

private lemma summable_inv_succ_sq : Summable (fun n : ℕ ↦ 1 / (n + 1 : ℝ) ^ 2) := by
  have h : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h

/-- Normalization constant `c = (∑' n : ℕ, 1 / (n + 1 : ℝ) ^ 3)⁻¹` for `l1NotL2PMF`. -/
noncomputable def l1NotL2NormConst : ℝ :=
  (∑' n : ℕ, 1 / (n + 1 : ℝ) ^ 3)⁻¹

/-- Definitional expansion of `l1NotL2NormConst`. -/
lemma l1NotL2NormConst_def :
    l1NotL2NormConst = (∑' n : ℕ, 1 / (n + 1 : ℝ) ^ 3)⁻¹ := by
  rw [l1NotL2NormConst]

private lemma tsum_inv_succ_cube_pos : 0 < ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ 3 := by
  have hle := summable_inv_succ_cube.le_tsum 0 fun n _ ↦ by positivity
  norm_num at hle
  simpa only [one_div] using zero_lt_one.trans_le hle

private lemma l1NotL2NormConst_pos : 0 < l1NotL2NormConst := by
  rw [l1NotL2NormConst_def]
  exact inv_pos.mpr tsum_inv_succ_cube_pos

/-- Discrete probability mass function on `ℕ` with weights `l1NotL2NormConst / (n + 1) ^ 3`. -/
noncomputable def l1NotL2PMF : PMF ℕ :=
  ⟨fun n ↦ ENNReal.ofReal (l1NotL2NormConst / (n + 1 : ℝ) ^ 3), by
    have hpos : ∀ n : ℕ, 0 ≤ l1NotL2NormConst / (n + 1 : ℝ) ^ 3 := fun n ↦
      div_nonneg l1NotL2NormConst_pos.le (by positivity)
    have hsumR : HasSum (fun n : ℕ ↦ l1NotL2NormConst / (n + 1 : ℝ) ^ 3) 1 := by
      have h0 : HasSum (fun n : ℕ ↦ l1NotL2NormConst * (1 / (n + 1 : ℝ) ^ 3))
          (l1NotL2NormConst * ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ 3) :=
        summable_inv_succ_cube.hasSum.mul_left l1NotL2NormConst
      nth_rw 2 [l1NotL2NormConst_def] at h0
      rw [inv_mul_cancel₀ tsum_inv_succ_cube_pos.ne'] at h0
      simpa [div_eq_mul_inv] using h0
    let pNN : ℕ → ℝ≥0 := fun n ↦ ⟨l1NotL2NormConst / (n + 1 : ℝ) ^ 3, hpos n⟩
    have hsumNN : HasSum pNN 1 := NNReal.hasSum_coe.mp hsumR
    have hcongr :
        (fun n : ℕ ↦ (pNN n : ℝ≥0∞)) =
          fun n : ℕ ↦ ENNReal.ofReal (l1NotL2NormConst / (n + 1 : ℝ) ^ 3) :=
      funext fun n ↦ (ENNReal.ofReal_coe_nnreal (p := pNN n)).symm
    rw [← hcongr]
    exact ENNReal.hasSum_coe.mpr hsumNN⟩

/-- Probability weight of `l1NotL2PMF` at `n : ℕ`. -/
@[simp] lemma l1NotL2PMF_apply (n : ℕ) :
    l1NotL2PMF n = ENNReal.ofReal (l1NotL2NormConst / (n + 1 : ℝ) ^ 3) := by
  rw [l1NotL2PMF]; rfl

/-- Random variable `ℕ → SimplexQuotient ha` on `Fin 2` moving along `canonicalZeroSumBasisFin2 0`
with Euclidean log-norm `n + 1`. -/
noncomputable def l1NotL2SimplexRV {a : Fin 2 → ℝ} (ha : HasSameSign a) (n : ℕ) :
    SimplexQuotient ha :=
  simplexExp ha (zeroSumFromEuclidean ((n + 1 : ℝ) • canonicalZeroSumBasisFin2 0))

/-- Definitional expansion of `l1NotL2SimplexRV`. -/
lemma l1NotL2SimplexRV_def {a : Fin 2 → ℝ} (ha : HasSameSign a) (n : ℕ) :
    l1NotL2SimplexRV ha n =
      simplexExp ha (zeroSumFromEuclidean ((n + 1 : ℝ) • canonicalZeroSumBasisFin2 0)) := by
  rw [l1NotL2SimplexRV]

/-- Log-Euclidean coordinates of `l1NotL2SimplexRV ha n`. -/
@[simp] lemma zeroSumToEuclidean_simplexLog_l1NotL2SimplexRV {a : Fin 2 → ℝ}
    (ha : HasSameSign a) (n : ℕ) :
    zeroSumToEuclidean (simplexLog ha (l1NotL2SimplexRV ha n)) =
      (n + 1 : ℝ) • canonicalZeroSumBasisFin2 0 := by
  rw [l1NotL2SimplexRV_def, simplexLog_simplexExp, ← zeroSumToEuclidean_symm,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Counterexample to the `L^1`-sufficiency claim in `BG_QuotientMetrics.tex` lines 497 and 508:
on `Fin 2`, for any `ha : HasSameSign a`, the probability space `(ℕ, l1NotL2PMF.toMeasure)` and
random variable `X := l1NotL2SimplexRV ha` satisfy `‖zeroSumToEuclidean (simplexLog ha (X n))‖ =
n + 1` and `L^1`-integrability (`Integrable ... P` for both `zeroSumToEuclidean ∘ simplexLog ∘ X`
and `simplexLog ∘ X`), yet `TauCeti.frechetPower 2 (P.map X) μ = ⊤` for every `μ`, so no
`2`-Fréchet barycenter exists. -/
theorem counterexample_l1_not_l2_frechetPower_top {a : Fin 2 → ℝ} (ha : HasSameSign a) :
    let P : Measure ℕ := l1NotL2PMF.toMeasure
    let X : ℕ → SimplexQuotient ha := l1NotL2SimplexRV ha
    Measurable X ∧
      (∀ n : ℕ, ‖zeroSumToEuclidean (simplexLog ha (X n))‖ = (n + 1 : ℝ)) ∧
      Integrable (fun n ↦ zeroSumToEuclidean (simplexLog ha (X n))) P ∧
      Integrable (fun n ↦ simplexLog ha (X n)) P ∧
      (∀ μ : SimplexQuotient ha, TauCeti.frechetPower 2 (P.map X) μ = ⊤) ∧
      ¬ ∃ μ : SimplexQuotient ha, TauCeti.IsFrechetBarycenter 2 (P.map X) μ := by
  intro P X
  have hXm : Measurable X := measurable_of_countable X
  have hnorm (n : ℕ) : ‖zeroSumToEuclidean (simplexLog ha (X n))‖ = (n + 1 : ℝ) := by
    rw [zeroSumToEuclidean_simplexLog_l1NotL2SimplexRV, norm_smul,
      Real.norm_of_nonneg (by positivity), canonicalZeroSumBasisFin2_apply,
      norm_canonicalZeroSumUnitFin2, mul_one]
  have hL1_euclid : Integrable (fun n ↦ zeroSumToEuclidean (simplexLog ha (X n))) P := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def, lintegral_countable']
    have hsumm : Summable (fun n : ℕ ↦ l1NotL2NormConst / (n + 1 : ℝ) ^ 2) := by
      simpa [div_eq_mul_inv] using summable_inv_succ_sq.mul_left l1NotL2NormConst
    have htsum_eq :
        (∑' n : ℕ, ‖zeroSumToEuclidean (simplexLog ha (X n))‖ₑ * P {n}) =
          ENNReal.ofReal (∑' n : ℕ, l1NotL2NormConst / (n + 1 : ℝ) ^ 2) := by
      rw [ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ div_nonneg l1NotL2NormConst_pos.le (by positivity)) hsumm]
      refine tsum_congr fun n ↦ ?_
      have hn1 : (0 : ℝ) < n + 1 := by positivity
      rw [← ofReal_norm, hnorm n,
        show P {n} = ENNReal.ofReal (l1NotL2NormConst / (n + 1 : ℝ) ^ 3) from
          PMF.toMeasure_apply_singleton l1NotL2PMF n (measurableSet_singleton n),
        ← ENNReal.ofReal_mul hn1.le]
      congr 1
      field_simp [hn1.ne']
    rw [htsum_eq]
    exact ENNReal.ofReal_lt_top
  have hL1_log : Integrable (fun n ↦ simplexLog ha (X n)) P := by
    have hcomp := zeroSumFromEuclidean.toContinuousLinearMap.integrable_comp hL1_euclid
    simpa [← zeroSumToEuclidean_symm] using hcomp
  have htop_one : TauCeti.frechetPower 2 (P.map X) (1 : SimplexQuotient ha) = ⊤ := by
    have hed_meas :
        Measurable (fun y : SimplexQuotient ha ↦
          edist (1 : SimplexQuotient ha) y ^ (2 : ℝ≥0∞).toReal) :=
      (continuous_const.edist continuous_id).measurable.pow_const _
    rw [TauCeti.frechetPower_def, lintegral_map hed_meas hXm, lintegral_countable']
    let qNN : ℕ → ℝ≥0 := fun n ↦
      ⟨l1NotL2NormConst / (n + 1 : ℝ), div_nonneg l1NotL2NormConst_pos.le (by positivity)⟩
    have hterm :
        (∑' n : ℕ, edist (1 : SimplexQuotient ha) (X n) ^ (2 : ℝ≥0∞).toReal * P {n}) =
          ∑' n : ℕ, (qNN n : ℝ≥0∞) := by
      refine tsum_congr fun n ↦ ?_
      have hn1 : (0 : ℝ) < n + 1 := by positivity
      have hdist : dist (1 : SimplexQuotient ha) (X n) = (n + 1 : ℝ) := by
        rw [simplexDist_eq_dist, simplexDist_eq_norm_sub, simplexLog_one, map_zero, zero_sub,
          norm_neg, hnorm n]
      rw [edist_dist, hdist, ENNReal.toReal_ofNat, ENNReal.rpow_ofNat,
        ← ENNReal.ofReal_pow hn1.le,
        show P {n} = ENNReal.ofReal (l1NotL2NormConst / (n + 1 : ℝ) ^ 3) from
          PMF.toMeasure_apply_singleton l1NotL2PMF n (measurableSet_singleton n),
        ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_coe_nnreal (p := qNN n)]
      congr 1
      change (n + 1 : ℝ) ^ 2 * (l1NotL2NormConst / (n + 1 : ℝ) ^ 3) =
        l1NotL2NormConst / (n + 1 : ℝ)
      field_simp [hn1.ne']
    rw [hterm]
    by_contra hne
    have hsumm_enn : Summable qNN := by
      simpa [Function.comp_def, ENNReal.toNNReal_coe] using
        ENNReal.summable_toNNReal_of_tsum_ne_top hne
    have hsumm_real : Summable (fun n : ℕ ↦ l1NotL2NormConst / (n + 1 : ℝ)) :=
      NNReal.summable_coe.mpr hsumm_enn
    have hsumm_inv_succ : Summable (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) := by
      simpa [div_eq_mul_inv, inv_mul_cancel_left₀ l1NotL2NormConst_pos.ne'] using
        hsumm_real.mul_left l1NotL2NormConst⁻¹
    have hsumm_inv : Summable (fun n : ℕ ↦ 1 / (n : ℝ)) :=
      (summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using hsumm_inv_succ)
    exact Real.not_summable_one_div_natCast hsumm_inv
  have htop_all : ∀ μ : SimplexQuotient ha, TauCeti.frechetPower 2 (P.map X) μ = ⊤ := by
    intro μ
    by_contra hμ_ne
    have hm (z : SimplexQuotient ha) :
        AEMeasurable (fun y ↦ edist z y) (P.map X) :=
      (continuous_const.edist continuous_id).measurable.aemeasurable
    have hrad_μ : TauCeti.frechetRadius 2 (P.map X) μ ≠ ⊤ := by
      intro hμ_top
      have h1 := TauCeti.frechetRadius_rpow_eq_frechetPower (p := (2 : ℝ≥0∞))
        (by norm_num) ENNReal.ofNat_ne_top (hm μ)
      rw [hμ_top, ENNReal.toReal_ofNat, ENNReal.top_rpow_of_pos (by norm_num)] at h1
      exact hμ_ne h1.symm
    have hrad_one : TauCeti.frechetRadius 2 (P.map X) 1 ≠ ⊤ :=
      TauCeti.frechetRadius_ne_top_of_ne_top (p := 2) (by norm_num) (P.map X) hrad_μ 1
    have hpow_one : TauCeti.frechetPower 2 (P.map X) 1 ≠ ⊤ := by
      rw [← TauCeti.frechetRadius_rpow_eq_frechetPower (p := (2 : ℝ≥0∞))
        (by norm_num) ENNReal.ofNat_ne_top (hm 1), ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
      exact ENNReal.pow_ne_top hrad_one
    exact hpow_one htop_one
  refine ⟨hXm, hnorm, hL1_euclid, hL1_log, htop_all, ?_⟩
  rintro ⟨μ, hμ⟩
  have hrad_ne : TauCeti.frechetRadius 2 (P.map X) μ ≠ ⊤ :=
    (TauCeti.isFrechetBarycenter_iff.mp hμ).1
  have hm : AEMeasurable (fun y ↦ edist μ y) (P.map X) :=
    (continuous_const.edist continuous_id).measurable.aemeasurable
  have hpow_ne : TauCeti.frechetPower 2 (P.map X) μ ≠ ⊤ := by
    rw [← TauCeti.frechetRadius_rpow_eq_frechetPower (p := (2 : ℝ≥0∞))
      (by norm_num) ENNReal.ofNat_ne_top hm, ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
    exact ENNReal.pow_ne_top hrad_ne
  exact hpow_ne (htop_all μ)

/-- Unconditional instantiation of `counterexample_l1_not_l2_frechetPower_top` at
`constOne (Fin 2)`. -/
theorem counterexample_l1_not_l2_frechetPower_top_constOne :
    let ha := hasSameSign_constOne (Fin 2)
    let P : Measure ℕ := l1NotL2PMF.toMeasure
    let X : ℕ → SimplexQuotient ha := l1NotL2SimplexRV ha
    Measurable X ∧
      (∀ n : ℕ, ‖zeroSumToEuclidean (simplexLog ha (X n))‖ = (n + 1 : ℝ)) ∧
      Integrable (fun n ↦ zeroSumToEuclidean (simplexLog ha (X n))) P ∧
      Integrable (fun n ↦ simplexLog ha (X n)) P ∧
      (∀ μ : SimplexQuotient ha, TauCeti.frechetPower 2 (P.map X) μ = ⊤) ∧
      ¬ ∃ μ : SimplexQuotient ha, TauCeti.IsFrechetBarycenter 2 (P.map X) μ :=
  counterexample_l1_not_l2_frechetPower_top (hasSameSign_constOne (Fin 2))

end L1FrechetErratum

end Papers.arxiv_2206_03774
