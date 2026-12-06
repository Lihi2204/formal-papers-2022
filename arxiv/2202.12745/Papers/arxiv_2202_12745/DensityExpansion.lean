module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingtang Ma, Zhengyang Lu, Zhenyu Cui,
   "Delta family approach for the stochastic control problems of utility maximization",
   arXiv:2202.12745 (v1), https://arxiv.org/abs/2202.12745. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Density
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Delta Family Representation of Transition Densities

This module formalizes Section 2.1 of Ma, Lu, and Cui (`arXiv:2202.12745v1`), establishing both the
Schwartz-distributional Dirac delta representation (`Distribution.delta`, `Distribution.ofFun`) and
the $L^2(\mu)$ Parseval / `MeasureTheory.HasPDF` representation of one-dimensional and
multi-dimensional transition probability densities.

## Main declarations

- `Papers.arxiv_2202_12745.expectedDelta`, `Papers.arxiv_2202_12745.expectedDelta_apply`, and
  `Papers.arxiv_2202_12745.expectedDelta_eq_ofFun_pdf`: Distributional representation of
  $\mathbb{E}[\delta(X - \cdot)]$ in `𝓓'(Ω₀, ℝ)` and its identification with `Distribution.ofFun`
  of `MeasureTheory.pdf` (Lemma 2.1, Equation (2.1)).
- `Papers.arxiv_2202_12745.expectation_eq_integral_pdf`: Sifting identity expressing
  $\mathbb{E}[\phi(X)]$ as an integral against the transition density `MeasureTheory.pdf`.
- `Papers.arxiv_2202_12745.IsL2Basis`: Predicate bundling an $L^2(\mu)$ function family with a
  `HilbertBasis` of `MeasureTheory.Lp ℝ 2 μ`.
- `Papers.arxiv_2202_12745.integral_mul_eq_tsum_basis` and
  `Papers.arxiv_2202_12745.tendsto_sum_ofFun_basis_delta_of_pointwise`: Parseval completeness
  expansion in $L^2(\mu)$ and weak-* distributional Dirac delta completeness (Equation (2.2)).
- `Papers.arxiv_2202_12745.expectation_eq_tsum_basis` and
  `Papers.arxiv_2202_12745.expectedDelta_eq_tsum_ofFun_basis`: One-dimensional delta family series
  expansion of $\mathbb{E}[\phi(X)]$ and `expectedDelta` in terms of basis moments
  $\mathbb{E}[g_k(X)]$ (Equation (2.3)).
- `Papers.arxiv_2202_12745.tensorBasisFun` and
  `Papers.arxiv_2202_12745.tensorBasisFun_orthonormal`: Tensor-product basis functions on finite
  product spaces `Fin d → ℝ` and proof of $L^2(\bigotimes_i \mu_i)$ orthonormality.
- `Papers.arxiv_2202_12745.multi_expectedDelta_eq_ofFun_pdf`,
  `Papers.arxiv_2202_12745.multi_expectedDelta_prod_delta`,
  `Papers.arxiv_2202_12745.multi_expectation_eq_tsum_tensorBasis`, and
  `Papers.arxiv_2202_12745.multi_expectedDelta_eq_tsum_ofFun_tensorBasis`: Multi-dimensional
  distributional Dirac-product sifting and tensor-product delta family series expansion
  (Lemma 2.2, Remark 2.1, Equations (2.4)–(2.5)).

## Source correspondence

- `Cui-Ma-HJB-ver8.1.tex`, Section 2.1: Lemma 2.1 (Equation (2.1)),
  Equations (2.2)–(2.3), Lemma 2.2 (Equation (2.4)),
  Remark 2.1, and Equation (2.5).
-/

public section

namespace Papers.arxiv_2202_12745

open MeasureTheory
open scoped Distributions ENNReal InnerProductSpace TopologicalSpace

section OneDimSifting

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- One-dimensional sifting identity (Lemma 2.1, Equation (2.1)): for a random variable `X` with
probability density function `pdf X ℙ μ` on a finite measure space `(Ω, ℙ)`, the expectation of
any `AEStronglyMeasurable` test function `φ` equals its integral against the real-valued
density `(pdf X ℙ μ y).toReal`. -/
theorem expectation_eq_integral_pdf (ℙ : Measure Ω) [IsFiniteMeasure ℙ] (μ : Measure E)
    (X : Ω → E) [HasPDF X ℙ μ] {φ : E → ℝ} (hφ : AEStronglyMeasurable φ μ) :
    ∫ ω, φ (X ω) ∂ℙ = ∫ y, φ y * (pdf X ℙ μ y).toReal ∂μ := by
  rw [← pdf.integral_pdf_smul (X := X) (ℙ := ℙ) (μ := μ) hφ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp [smul_eq_mul, mul_comm]

/-- Specialization of `expectation_eq_integral_pdf` to indicator functions of measurable sets,
recovering the transition probability of an event `{ω | X ω ∈ B}` by integrating the density over
`B`. -/
theorem prob_mem_eq_setIntegral_pdf (ℙ : Measure Ω) [IsFiniteMeasure ℙ] (μ : Measure E)
    (X : Ω → E) [HasPDF X ℙ μ] {B : Set E} (hB : MeasurableSet B) :
    (ℙ {ω | X ω ∈ B}).toReal = ∫ y in B, (pdf X ℙ μ y).toReal ∂μ := by
  have hae_meas := HasPDF.aemeasurable (X := X) (ℙ := ℙ) (μ := μ)
  let X' : Ω → E := hae_meas.mk X
  have hmeas : Measurable X' := hae_meas.measurable_mk
  have hae : X =ᵐ[ℙ] X' := hae_meas.ae_eq_mk
  have hind : ∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) (X ω) ∂ℙ =
      ∫ y, B.indicator (fun _ ↦ (1 : ℝ)) y * (pdf X ℙ μ y).toReal ∂μ :=
    expectation_eq_integral_pdf ℙ μ X
      ((aestronglyMeasurable_indicator_iff hB).mpr aestronglyMeasurable_const)
  have hLHS : ∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) (X ω) ∂ℙ = (ℙ {ω | X ω ∈ B}).toReal := by
    have hcongr : (fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (X ω)) =ᵐ[ℙ]
        (X' ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hae] with ω hω
      by_cases hmem : X' ω ∈ B
      · have : X ω ∈ B := hω ▸ hmem
        simp [this, hmem]
      · have : X ω ∉ B := hω ▸ hmem
        simp [this, hmem]
    rw [integral_congr_ae hcongr, integral_indicator_const (1 : ℝ) (hmeas hB)]
    have hset : {ω | X ω ∈ B} = X ⁻¹' B := rfl
    have hpre : X ⁻¹' B =ᵐ[ℙ] X' ⁻¹' B := hae.preimage B
    rw [hset, measure_congr hpre]
    simp [measureReal_def]
  have hRHS : ∫ y, B.indicator (fun _ ↦ (1 : ℝ)) y * (pdf X ℙ μ y).toReal ∂μ =
      ∫ y in B, (pdf X ℙ μ y).toReal ∂μ := by
    rw [← integral_indicator hB]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ B <;> simp [hy]
  linarith

/-- Expected Dirac delta distribution `𝔼[δ(X - ·)]` on an open domain
`Ω₀ : TopologicalSpace.Opens E`, realized in Mathlib's distribution space `𝓓'(Ω₀, ℝ)` via the
pushforward law `ℙ.map X`. -/
@[expose] noncomputable def expectedDelta
    [NormedAddCommGroup E] [NormedSpace ℝ E] [OpensMeasurableSpace E]
    (ℙ : Measure Ω) (Ω₀ : TopologicalSpace.Opens E) (X : Ω → E) : 𝓓'(Ω₀, ℝ) :=
  Distribution.ofFun Ω₀ (1 : E → ℝ) (ℙ.map X) ⊤

/-- Pairing `expectedDelta ℙ Ω₀ X` against any smooth compactly supported test function
`φ : 𝓓(Ω₀, ℝ)` computes the expectation `𝔼[δ_X(φ)] = ∫ ω, (Distribution.delta (X ω)) φ ∂ℙ`. -/
theorem expectedDelta_apply
    [NormedAddCommGroup E] [NormedSpace ℝ E] [OpensMeasurableSpace E]
    (ℙ : Measure Ω) [IsFiniteMeasure ℙ] (Ω₀ : TopologicalSpace.Opens E) (X : Ω → E)
    (hX : AEMeasurable X ℙ) (φ : 𝓓(Ω₀, ℝ)) :
    expectedDelta ℙ Ω₀ X φ = ∫ ω, (Distribution.delta (X ω) : 𝓓'(Ω₀, ℝ)) φ ∂ℙ := by
  have hloc : LocallyIntegrableOn (1 : E → ℝ) Ω₀ (ℙ.map X) :=
    locallyIntegrableOn_const (1 : ℝ)
  rw [expectedDelta, Distribution.ofFun_apply hloc]
  simp only [Pi.one_apply, smul_eq_mul, mul_one, Distribution.delta_apply]
  exact integral_map hX φ.aestronglyMeasurable

/-- The real-valued probability density function `(pdf X ℙ μ ·).toReal` is `μ`-integrable on any
finite measure space `(Ω, ℙ)` without any square-integrability assumption. -/
theorem integrable_toReal_pdf (ℙ : Measure Ω) [IsFiniteMeasure ℙ] (μ : Measure E)
    (X : Ω → E) [HasPDF X ℙ μ] :
    Integrable (fun y ↦ (pdf X ℙ μ y).toReal) μ := by
  have h := (pdf.integrable_pdf_smul_iff (X := X) (ℙ := ℙ) (μ := μ)
    (f := fun _ : E ↦ (1 : ℝ)) aestronglyMeasurable_const).mpr (integrable_const (1 : ℝ))
  simpa only [smul_eq_mul, mul_one] using h

/-- Distributional Lemma 2.1 (Equation (2.1)): in `𝓓'(Ω₀, ℝ)`, the expected Dirac delta
`𝔼[δ(X - ·)]` equals the distribution `Distribution.ofFun Ω₀ (fun y ↦ (pdf X ℙ μ y).toReal) μ ⊤`
induced by the transition probability density (requiring no `MemLp · 2 μ` assumption). -/
theorem expectedDelta_eq_ofFun_pdf
    [NormedAddCommGroup E] [NormedSpace ℝ E] [OpensMeasurableSpace E]
    (ℙ : Measure Ω) [IsFiniteMeasure ℙ] (μ : Measure E) (X : Ω → E) [HasPDF X ℙ μ]
    (Ω₀ : TopologicalSpace.Opens E) :
    expectedDelta ℙ Ω₀ X =
      Distribution.ofFun Ω₀ (fun y ↦ (pdf X ℙ μ y).toReal) μ ⊤ := by
  ext φ
  have hf_loc : LocallyIntegrableOn (fun y ↦ (pdf X ℙ μ y).toReal) Ω₀ μ :=
    (integrable_toReal_pdf ℙ μ X).locallyIntegrable.locallyIntegrableOn Ω₀
  rw [expectedDelta_apply ℙ Ω₀ X (HasPDF.aemeasurable (X := X) (ℙ := ℙ) (μ := μ)) φ,
    Distribution.ofFun_apply hf_loc]
  simpa only [Distribution.delta_apply, smul_eq_mul] using
    expectation_eq_integral_pdf ℙ μ X φ.aestronglyMeasurable

end OneDimSifting

section HilbertBasisExpansion

variable {E ι : Type*} [MeasurableSpace E]

/-- A family of functions `g : ι → E → ℝ` represents a complete orthonormal basis `b` of
`Lp ℝ 2 μ` when each `g i` lies in `L^2(μ)` and maps to `b i` under `MemLp.toLp`. -/
structure IsL2Basis (μ : Measure E) (g : ι → E → ℝ) (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) : Prop where
  /-- Each basis function is square-integrable with respect to `μ`. -/
  memLp : ∀ i : ι, MemLp (g i) 2 μ
  /-- Each basis function maps to the corresponding element of the Hilbert basis `b`. -/
  toLp_eq : ∀ i : ι, (memLp i).toLp (g i) = b i

/-- Inner product of two `MemLp` functions in `Lp ℝ 2 μ` expressed as the Lebesgue integral of
their pointwise product. -/
theorem inner_toLp_eq_integral_mul {μ : Measure E} {f g : E → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ y, f y * g y ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with y hyf hyg
  simp [hyf, hyg, mul_comm]

/-- Completeness (Parseval) identity in $L^2(\mu)$ (Equation (2.2)): for any
two square-integrable functions `φ, f ∈ L^2(μ)` and any complete orthonormal basis `{g_k}` of
`Lp ℝ 2 μ`, the series `∑' k, (∫ φ g_k dμ) * (∫ f g_k dμ)` is summable and equals `∫ φ f dμ`. -/
theorem hasSum_integral_mul_basis {μ : Measure E} {g : ι → E → ℝ}
    {b : HilbertBasis ι ℝ (Lp ℝ 2 μ)} (hb : IsL2Basis μ g b)
    {φ f : E → ℝ} (hφ : MemLp φ 2 μ) (hf : MemLp f 2 μ) :
    HasSum (fun k ↦ (∫ y, φ y * g k y ∂μ) * (∫ y, f y * g k y ∂μ))
      (∫ y, φ y * f y ∂μ) := by
  have hparseval := b.hasSum_inner_mul_inner (hφ.toLp φ) (hf.toLp f)
  rw [inner_toLp_eq_integral_mul hφ hf] at hparseval
  convert hparseval using 1
  ext k
  rw [← hb.toLp_eq k, inner_toLp_eq_integral_mul hφ (hb.memLp k),
    inner_toLp_eq_integral_mul (hb.memLp k) hf]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ mul_comm (f y) (g k y))

/-- Series form of `hasSum_integral_mul_basis` (Equation (2.2)). -/
theorem integral_mul_eq_tsum_basis {μ : Measure E} {g : ι → E → ℝ}
    {b : HilbertBasis ι ℝ (Lp ℝ 2 μ)} (hb : IsL2Basis μ g b)
    {φ f : E → ℝ} (hφ : MemLp φ 2 μ) (hf : MemLp f 2 μ) :
    ∫ y, φ y * f y ∂μ = ∑' k, (∫ y, φ y * g k y ∂μ) * (∫ y, f y * g k y ∂μ) :=
  (hasSum_integral_mul_basis hb hφ hf).tsum_eq.symm

/-- One-dimensional delta family expansion of expectations (Equation (2.3)): if
`X : Ω → E` has square-integrable density `f_X(y) = (pdf X ℙ μ y).toReal` in `L^2(μ)` and
`φ ∈ L^2(μ)`, then `𝔼[φ(X)]` is the unconditionally convergent series
`∑' k, (∫ φ(y) g_k(y) dμ(y)) * 𝔼[g_k(X)]`. -/
theorem hasSum_expectation_basis {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsFiniteMeasure ℙ] (μ : Measure E) (X : Ω → E) [HasPDF X ℙ μ]
    {g : ι → E → ℝ} {b : HilbertBasis ι ℝ (Lp ℝ 2 μ)} (hb : IsL2Basis μ g b)
    {φ : E → ℝ} (hφ : MemLp φ 2 μ)
    (hf : MemLp (fun y ↦ (pdf X ℙ μ y).toReal) 2 μ) :
    HasSum (fun k ↦ (∫ y, φ y * g k y ∂μ) * (∫ ω, g k (X ω) ∂ℙ))
      (∫ ω, φ (X ω) ∂ℙ) := by
  have hmain := hasSum_integral_mul_basis hb hφ hf
  rw [← expectation_eq_integral_pdf ℙ μ X hφ.aestronglyMeasurable] at hmain
  convert hmain using 1
  ext k
  congr 1
  exact (expectation_eq_integral_pdf ℙ μ X (hb.memLp k).aestronglyMeasurable).trans
    (by congr 1; ext y; exact mul_comm _ _)

/-- `tsum` form of `hasSum_expectation_basis` (Equation (2.3)). -/
theorem expectation_eq_tsum_basis {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsFiniteMeasure ℙ] (μ : Measure E) (X : Ω → E) [HasPDF X ℙ μ]
    {g : ι → E → ℝ} {b : HilbertBasis ι ℝ (Lp ℝ 2 μ)} (hb : IsL2Basis μ g b)
    {φ : E → ℝ} (hφ : MemLp φ 2 μ)
    (hf : MemLp (fun y ↦ (pdf X ℙ μ y).toReal) 2 μ) :
    ∫ ω, φ (X ω) ∂ℙ = ∑' k, (∫ y, φ y * g k y ∂μ) * (∫ ω, g k (X ω) ∂ℙ) :=
  (hasSum_expectation_basis ℙ μ X hb hφ hf).tsum_eq.symm

/-- Every smooth compactly supported test function `φ : 𝓓(Ω₀, ℝ)` lies in `L^2(μ)` for any
locally finite measure `μ` (requiring no manual `MemLp φ 2 μ` hypothesis). -/
theorem testFunction_memLp_two
    [NormedAddCommGroup E] [NormedSpace ℝ E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {Ω₀ : TopologicalSpace.Opens E} (φ : 𝓓(Ω₀, ℝ)) :
    MemLp (φ : E → ℝ) 2 μ :=
  φ.continuous.memLp_of_hasCompactSupport (p := 2) (μ := μ) φ.hasCompactSupport

/-- Any function in `L^2(μ)` is locally `μ`-integrable on any open set `Ω₀` whenever `μ` is
locally finite on a finite-dimensional normed space `E`. -/
theorem locallyIntegrableOn_of_memLp_two
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {Ω₀ : TopologicalSpace.Opens E} {f : E → ℝ} (hf : MemLp f 2 μ) :
    LocallyIntegrableOn f Ω₀ μ := by
  intro x _
  obtain ⟨U, hUc, hxU⟩ := exists_compact_mem_nhds x
  have : IsFiniteMeasure (μ.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hUc.measure_lt_top⟩
  refine ⟨U, nhdsWithin_le_nhds hxU, (hf.restrict U).integrable one_le_two⟩

/-- Weak-* distributional Dirac delta completeness identity (Equation (2.2)): if `{g_k}` is a
locally integrable family and the basis expansion of a test function `φ : 𝓓(Ω₀, ℝ)` converges
pointwise at `a : E` to `φ a`, then the partial sums `∑ k < N, g_k(a) • ofFun(g_k)` converge on
`φ` to `Distribution.delta a φ`. -/
theorem tendsto_sum_ofFun_basis_delta_of_pointwise
    [NormedAddCommGroup E] [NormedSpace ℝ E] [OpensMeasurableSpace E]
    {μ : Measure E} {Ω₀ : TopologicalSpace.Opens E}
    {g : ℕ → E → ℝ} (hg_loc : ∀ k : ℕ, LocallyIntegrableOn (g k) Ω₀ μ)
    (a : E) (φ : 𝓓(Ω₀, ℝ))
    (hpt : Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      (∫ y, φ y * g k y ∂μ) * g k a) Filter.atTop (nhds (φ a))) :
    Filter.Tendsto (fun N : ℕ ↦
      (∑ k ∈ Finset.range N, (g k a) • Distribution.ofFun Ω₀ (g k) μ ⊤) φ)
      Filter.atTop (nhds ((Distribution.delta a : 𝓓'(Ω₀, ℝ)) φ)) := by
  have hsum : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, (g k a) • Distribution.ofFun Ω₀ (g k) μ ⊤) φ =
        ∑ k ∈ Finset.range N, (∫ y, φ y * g k y ∂μ) * g k a := by
    intro N
    simp only [sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Distribution.ofFun_apply (hg_loc k)]
    simp only [smul_eq_mul, mul_comm (g k a)]
  simpa only [hsum, Distribution.delta_apply] using hpt

/-- Distributional Parseval expansion (Equation (2.2) tested against `f ∈ L^2(μ)`): for any
`f ∈ L^2(μ)` and any test function `φ : 𝓓(Ω₀, ℝ)`, the distribution `ofFun Ω₀ f μ ⊤` expands
unconditionally in `{ofFun Ω₀ (g k) μ ⊤}` without requiring a manual `MemLp φ 2 μ` proof. -/
theorem hasSum_ofFun_basis
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {g : ι → E → ℝ} {b : HilbertBasis ι ℝ (Lp ℝ 2 μ)} (hb : IsL2Basis μ g b)
    {f : E → ℝ} (hf : MemLp f 2 μ) (Ω₀ : TopologicalSpace.Opens E) (φ : 𝓓(Ω₀, ℝ)) :
    HasSum (fun k ↦ (∫ y, f y * g k y ∂μ) * (Distribution.ofFun Ω₀ (g k) μ ⊤ φ))
      (Distribution.ofFun Ω₀ f μ ⊤ φ) := by
  have hmain := hasSum_integral_mul_basis hb (testFunction_memLp_two (μ := μ) φ) hf
  rw [Distribution.ofFun_apply (locallyIntegrableOn_of_memLp_two (μ := μ) hf)]
  simp only [smul_eq_mul]
  convert hmain using 1
  ext k
  rw [Distribution.ofFun_apply (locallyIntegrableOn_of_memLp_two (μ := μ) (hb.memLp k))]
  simp only [smul_eq_mul, mul_comm]

/-- Distributional delta family series expansion (Equation (2.3)): for any test function
`φ : 𝓓(Ω₀, ℝ)`, `expectedDelta ℙ Ω₀ X φ` is the unconditionally convergent series
`∑' k, (∫ ω, g k (X ω) ∂ℙ) * (Distribution.ofFun Ω₀ (g k) μ ⊤ φ)`. -/
theorem expectedDelta_hasSum_ofFun_basis {Ω : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [OpensMeasurableSpace E]
    (ℙ : Measure Ω) [IsFiniteMeasure ℙ] (μ : Measure E) [IsLocallyFiniteMeasure μ]
    (X : Ω → E) [HasPDF X ℙ μ]
    {g : ι → E → ℝ} {b : HilbertBasis ι ℝ (Lp ℝ 2 μ)} (hb : IsL2Basis μ g b)
    (hf : MemLp (fun y ↦ (pdf X ℙ μ y).toReal) 2 μ)
    (Ω₀ : TopologicalSpace.Opens E) (φ : 𝓓(Ω₀, ℝ)) :
    HasSum (fun k ↦ (∫ ω, g k (X ω) ∂ℙ) * (Distribution.ofFun Ω₀ (g k) μ ⊤ φ))
      (expectedDelta ℙ Ω₀ X φ) := by
  have hmain := hasSum_expectation_basis ℙ μ X hb (testFunction_memLp_two (μ := μ) φ) hf
  rw [expectedDelta_apply ℙ Ω₀ X (HasPDF.aemeasurable (X := X) (ℙ := ℙ) (μ := μ)) φ]
  simp only [Distribution.delta_apply]
  convert hmain using 1
  ext k
  rw [Distribution.ofFun_apply (locallyIntegrableOn_of_memLp_two (μ := μ) (hb.memLp k))]
  simp only [smul_eq_mul, mul_comm]

/-- `tsum` form of `expectedDelta_hasSum_ofFun_basis` (Equation (2.3)). -/
theorem expectedDelta_eq_tsum_ofFun_basis {Ω : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [OpensMeasurableSpace E]
    (ℙ : Measure Ω) [IsFiniteMeasure ℙ] (μ : Measure E) [IsLocallyFiniteMeasure μ]
    (X : Ω → E) [HasPDF X ℙ μ]
    {g : ι → E → ℝ} {b : HilbertBasis ι ℝ (Lp ℝ 2 μ)} (hb : IsL2Basis μ g b)
    (hf : MemLp (fun y ↦ (pdf X ℙ μ y).toReal) 2 μ)
    (Ω₀ : TopologicalSpace.Opens E) (φ : 𝓓(Ω₀, ℝ)) :
    expectedDelta ℙ Ω₀ X φ =
      ∑' k, (∫ ω, g k (X ω) ∂ℙ) * (Distribution.ofFun Ω₀ (g k) μ ⊤ φ) :=
  (expectedDelta_hasSum_ofFun_basis ℙ μ X hb hf Ω₀ φ).tsum_eq.symm

end HilbertBasisExpansion

section OrthogonalPolynomialWeights

/-- Normalization factor `(k + 1/2)^(1/2)` for orthonormal Legendre functions on `[-1, 1]`
(Section 2.1, Eq. (2.2) examples). -/
@[expose] noncomputable def legendreNormFactor (k : ℕ) : ℝ :=
  Real.sqrt ((k : ℝ) + 1 / 2)

/-- Normalization factor `π^(-1/4) * 2^(-k/2) * (k!)^(-1/2)` for orthonormal Hermite functions
on `ℝ` (Section 2.1, Eq. (2.2) examples). -/
@[expose] noncomputable def hermiteNormFactor (k : ℕ) : ℝ :=
  (Real.pi ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (Nat.factorial k))⁻¹

/-- Exponential weight `exp(-x / 2)` for Laguerre basis functions on `[0, ∞)` (Section 2.1,
Eq. (2.2) examples). -/
@[expose] noncomputable def laguerreWeight (x : ℝ) : ℝ :=
  Real.exp (-x / 2)

/-- Zeroth normalized Legendre basis function `g₀(x) = (1/2)^(1/2)` on `[-1, 1]`. -/
@[expose] noncomputable def legendreMode0 (_x : ℝ) : ℝ :=
  legendreNormFactor 0

/-- First normalized Legendre basis function `g₁(x) = (3/2)^(1/2) * x` on `[-1, 1]`. -/
@[expose] noncomputable def legendreMode1 (x : ℝ) : ℝ :=
  legendreNormFactor 1 * x

lemma legendreNormFactor_def (k : ℕ) :
    legendreNormFactor k = Real.sqrt ((k : ℝ) + 1 / 2) := rfl

lemma hermiteNormFactor_def (k : ℕ) :
    hermiteNormFactor k =
      (Real.pi ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (Nat.factorial k))⁻¹ := rfl

@[simp]
lemma laguerreWeight_apply (x : ℝ) : laguerreWeight x = Real.exp (-x / 2) := rfl

/-- `legendreMode0` has unit $L^2([-1, 1])$ norm squared. -/
theorem integral_legendreMode0_sq :
    ∫ x in (-1 : ℝ)..1, legendreMode0 x * legendreMode0 x = 1 := by
  have h0 : legendreNormFactor 0 ^ 2 = 1 / 2 := by
    rw [legendreNormFactor_def]
    norm_num
  have hconst : ∀ x : ℝ, legendreMode0 x * legendreMode0 x = legendreNormFactor 0 ^ 2 := by
    intro x
    simp [legendreMode0, sq]
  simp_rw [hconst, h0, intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-- `legendreMode1` has unit $L^2([-1, 1])$ norm squared. -/
theorem integral_legendreMode1_sq :
    ∫ x in (-1 : ℝ)..1, legendreMode1 x * legendreMode1 x = 1 := by
  have h1 : legendreNormFactor 1 ^ 2 = 3 / 2 := by
    rw [legendreNormFactor_def]
    have hsum : ((1 : ℕ) : ℝ) + 1 / 2 = 3 / 2 := by norm_num
    rw [hsum, Real.sq_sqrt (by norm_num)]
  have hfun : (fun x : ℝ ↦ legendreMode1 x * legendreMode1 x) =
      fun x : ℝ ↦ legendreNormFactor 1 ^ 2 * x ^ 2 := by
    ext x
    simp [legendreMode1]
    ring
  rw [hfun, intervalIntegral.integral_const_mul]
  have hx2 : ∫ x in (-1 : ℝ)..1, x ^ 2 = 2 / 3 := by
    rw [integral_pow]
    norm_num
  rw [hx2, h1]
  norm_num

/-- `legendreMode0` and `legendreMode1` are orthogonal on `[-1, 1]`. -/
theorem integral_legendreMode0_mul_legendreMode1 :
    ∫ x in (-1 : ℝ)..1, legendreMode0 x * legendreMode1 x = 0 := by
  have hfun : (fun x : ℝ ↦ legendreMode0 x * legendreMode1 x) =
      fun x : ℝ ↦ (legendreNormFactor 0 * legendreNormFactor 1) * x := by
    ext x
    simp [legendreMode0, legendreMode1]
    ring
  rw [hfun, intervalIntegral.integral_const_mul]
  have hx : ∫ x in (-1 : ℝ)..1, x = 0 := by
    rw [integral_id]
    norm_num
  rw [hx, mul_zero]

end OrthogonalPolynomialWeights

section MultiDimSiftingAndTensorBasis

/-- Multi-dimensional transition density sifting identity (Lemma 2.2, Equation (2.4)): for a
$d$-dimensional random vector `X : Ω → (Fin d → ℝ)` with joint density `pdf X ℙ μ`, the
expectation `𝔼[Φ(X)]` equals the $d$-dimensional integral `∫ Φ(y) f(y | x) dμ(y)`. -/
theorem multi_expectation_eq_integral_pdf {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsFiniteMeasure ℙ] {d : ℕ} (μ : Measure (Fin d → ℝ)) (X : Ω → (Fin d → ℝ))
    [HasPDF X ℙ μ] {Φ : (Fin d → ℝ) → ℝ} (hΦ : AEStronglyMeasurable Φ μ) :
    ∫ ω, Φ (X ω) ∂ℙ = ∫ y, Φ y * (pdf X ℙ μ y).toReal ∂μ :=
  expectation_eq_integral_pdf ℙ μ X hΦ

/-- Tensor-product basis function `∏ i, g i (k i) (y i)` constructed from one-dimensional basis
families `g i : ι i → E i → ℝ` (Remark 2.1 & Eq. (2.4)). -/
@[expose] def tensorBasisFun {d : ℕ} {E : Fin d → Type*} {ι : Fin d → Type*}
    (g : ∀ i : Fin d, ι i → E i → ℝ) (k : ∀ i : Fin d, ι i) (y : ∀ i : Fin d, E i) : ℝ :=
  ∏ i : Fin d, g i (k i) (y i)

@[simp]
lemma tensorBasisFun_apply {d : ℕ} {E : Fin d → Type*} {ι : Fin d → Type*}
    (g : ∀ i : Fin d, ι i → E i → ℝ) (k : ∀ i : Fin d, ι i) (y : ∀ i : Fin d, E i) :
    tensorBasisFun g k y = ∏ i : Fin d, g i (k i) (y i) := rfl

/-- Fubini factorization for finite product measures `Measure.pi μ`: the integral of a separable
product `∏ i, h i (y i)` equals the product of the one-dimensional integrals
`∏ i, ∫ y_i, h i y_i`. -/
theorem integral_pi_fin_prod :
    ∀ {d : ℕ} {E : Fin d → Type*} [∀ i, MeasurableSpace (E i)]
      (μ : ∀ i : Fin d, Measure (E i)) [∀ i, SigmaFinite (μ i)]
      (h : ∀ i : Fin d, E i → ℝ),
      ∫ y, (∏ i : Fin d, h i (y i)) ∂Measure.pi μ = ∏ i : Fin d, ∫ x, h i x ∂μ i
  | 0, _, _, μ, _, _ => by
      simp [measureReal_def]
  | d + 1, E, instM, μ, instSF, h => by
      have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (α := E) μ 0
      let E' : Fin d → Type _ := fun j ↦ E (Fin.succAbove 0 j)
      let μ' : ∀ j : Fin d, Measure (E' j) := fun j ↦ μ (Fin.succAbove 0 j)
      let h' : ∀ j : Fin d, E' j → ℝ := fun j x ↦ h (Fin.succAbove 0 j) x
      have heq : ∫ y, (∏ i : Fin (d + 1), h i (y i)) ∂Measure.pi μ =
          ∫ p : E 0 × (∀ j : Fin d, E' j),
            h 0 p.1 * (∏ j : Fin d, h' j (p.2 j)) ∂((μ 0).prod (Measure.pi μ')) := by
        rw [← hmp.symm.integral_comp' (fun y : ∀ i : Fin (d + 1), E i ↦ ∏ i, h i (y i))]
        congr 1
        ext p
        rw [Fin.prod_univ_succAbove
          (fun i ↦ h i ((MeasurableEquiv.piFinSuccAbove E 0).symm p i)) 0]
        change h 0 (Fin.insertNth 0 p.1 p.2 0) *
            ∏ j : Fin d, h (Fin.succAbove 0 j) (Fin.insertNth 0 p.1 p.2 (Fin.succAbove 0 j)) =
          h 0 p.1 * ∏ j : Fin d, h' j (p.2 j)
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, h']
      rw [heq]
      have hprod := MeasureTheory.integral_prod_mul (μ := μ 0) (ν := Measure.pi μ')
        (h 0) (fun q : ∀ j : Fin d, E' j ↦ ∏ j : Fin d, h' j (q j))
      rw [hprod, Fin.prod_univ_succAbove _ 0]
      congr 1
      exact integral_pi_fin_prod μ' h'

/-- Tensor-product orthonormality (Remark 2.1): if each one-dimensional family `g i` is
orthonormal in $L^2(\mu_i)$ (with $\sigma$-finite $\mu_i$), then `tensorBasisFun g` is
orthonormal with respect to the product measure `Measure.pi μ`. -/
theorem tensorBasisFun_orthonormal {d : ℕ} {E : Fin d → Type*} {ι : Fin d → Type*}
    [∀ i, MeasurableSpace (E i)] [∀ i, DecidableEq (ι i)]
    (μ : ∀ i : Fin d, Measure (E i)) [∀ i, SigmaFinite (μ i)]
    (g : ∀ i : Fin d, ι i → E i → ℝ)
    (hortho : ∀ (i : Fin d) (a b : ι i),
      ∫ x, g i a x * g i b x ∂μ i = if a = b then 1 else 0)
    (k m : ∀ i : Fin d, ι i) :
    ∫ y, tensorBasisFun g k y * tensorBasisFun g m y ∂Measure.pi μ =
      if k = m then 1 else 0 := by
  have hprod : (fun y : ∀ i : Fin d, E i ↦ tensorBasisFun g k y * tensorBasisFun g m y) =
      fun y ↦ ∏ i : Fin d, (g i (k i) (y i) * g i (m i) (y i)) := by
    ext y
    simp only [tensorBasisFun_apply, Finset.prod_mul_distrib]
  rw [hprod, integral_pi_fin_prod μ (fun i x ↦ g i (k i) x * g i (m i) x)]
  simp_rw [hortho]
  by_cases hkm : k = m
  · subst hkm
    simp
  · simp only [hkm, ↓reduceIte]
    have hex : ∃ i : Fin d, k i ≠ m i := by
      by_contra hall
      push Not at hall
      exact hkm (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- Multi-dimensional delta family series expansion (Equation (2.5)): when
`tensorBasisFun g` forms an $L^2(\bigotimes_i \mu_i)$ Hilbert basis and `X` has square-integrable
joint transition density, `𝔼[Φ(X)]` expands as the tensor-product series over multi-indices
`k : ∀ i : Fin d, ι i`. -/
theorem multi_expectation_eq_tsum_tensorBasis {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsFiniteMeasure ℙ] {d : ℕ} {E : Fin d → Type*} {ι : Fin d → Type*}
    [∀ i, MeasurableSpace (E i)] (μ : ∀ i : Fin d, Measure (E i))
    (X : Ω → (∀ i : Fin d, E i)) [HasPDF X ℙ (Measure.pi μ)]
    {g : ∀ i : Fin d, ι i → E i → ℝ}
    {b : HilbertBasis (∀ i : Fin d, ι i) ℝ (Lp ℝ 2 (Measure.pi μ))}
    (hb : IsL2Basis (Measure.pi μ) (tensorBasisFun g) b)
    {Φ : (∀ i : Fin d, E i) → ℝ} (hΦ : MemLp Φ 2 (Measure.pi μ))
    (hf : MemLp (fun y ↦ (pdf X ℙ (Measure.pi μ) y).toReal) 2 (Measure.pi μ)) :
    ∫ ω, Φ (X ω) ∂ℙ =
      ∑' k : ∀ i : Fin d, ι i,
        (∫ y, Φ y * (∏ i : Fin d, g i (k i) (y i)) ∂Measure.pi μ) *
          (∫ ω, (∏ i : Fin d, g i (k i) (X ω i)) ∂ℙ) := by
  simpa [tensorBasisFun_apply] using expectation_eq_tsum_basis ℙ (Measure.pi μ) X hb hΦ hf

/-- Distributional Lemma 2.2 (Equation (2.4)): in `𝓓'(Ω₀, ℝ)` on `Fin d → ℝ`, the expected
Dirac delta `𝔼[δ(X - ·)]` equals `Distribution.ofFun Ω₀ (fun y ↦ (pdf X ℙ (Measure.pi μ) y).toReal)
(Measure.pi μ) ⊤` without requiring any `MemLp · 2` assumption. -/
theorem multi_expectedDelta_eq_ofFun_pdf {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsFiniteMeasure ℙ] {d : ℕ} (μ : ∀ _ : Fin d, Measure ℝ)
    (X : Ω → (Fin d → ℝ)) [HasPDF X ℙ (Measure.pi μ)]
    (Ω₀ : TopologicalSpace.Opens (Fin d → ℝ)) :
    expectedDelta ℙ Ω₀ X =
      Distribution.ofFun Ω₀ (fun y ↦ (pdf X ℙ (Measure.pi μ) y).toReal) (Measure.pi μ) ⊤ :=
  expectedDelta_eq_ofFun_pdf ℙ (Measure.pi μ) X Ω₀

/-- Product-of-1D-deltas sifting identity (Lemma 2.2 & Remark 2.1, Equation (2.4)): pairing the
tensor product of one-dimensional Dirac distributions `∏ i, Distribution.delta (X ω i)` against
smooth compactly supported test functions `φ i : 𝓓(Ω₀ i, ℝ)` integrates `∏ i, φ i (y i)` against
the joint transition density `(pdf X ℙ (Measure.pi μ) y).toReal`. -/
theorem multi_expectedDelta_prod_delta {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsFiniteMeasure ℙ] {d : ℕ} (μ : ∀ _ : Fin d, Measure ℝ)
    (X : Ω → (Fin d → ℝ)) [HasPDF X ℙ (Measure.pi μ)]
    (Ω₀ : ∀ _ : Fin d, TopologicalSpace.Opens ℝ)
    (φ : ∀ i : Fin d, 𝓓(Ω₀ i, ℝ)) :
    ∫ ω, (∏ i : Fin d, (Distribution.delta (X ω i) : 𝓓'(Ω₀ i, ℝ)) (φ i)) ∂ℙ =
      ∫ y, (∏ i : Fin d, φ i (y i)) * (pdf X ℙ (Measure.pi μ) y).toReal ∂(Measure.pi μ) := by
  have hcont : Continuous (fun y : Fin d → ℝ ↦ ∏ i : Fin d, φ i (y i)) := by fun_prop
  have hmeas : AEStronglyMeasurable (fun y : Fin d → ℝ ↦ ∏ i : Fin d, φ i (y i))
      (Measure.pi μ) :=
    hcont.aestronglyMeasurable
  simpa only [Distribution.delta_apply] using
    expectation_eq_integral_pdf ℙ (Measure.pi μ) X hmeas

/-- Distributional multi-dimensional delta family expansion (Equation (2.5)): for any smooth
compactly supported test function `Φ : 𝓓(Ω₀, ℝ)` on `Fin d → ℝ`, `expectedDelta ℙ Ω₀ X Φ` expands
as the tensor-product series over multi-indices `k : ∀ i : Fin d, ι i`. -/
theorem multi_expectedDelta_eq_tsum_ofFun_tensorBasis {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsFiniteMeasure ℙ] {d : ℕ} {ι : Fin d → Type*}
    (μ : ∀ _ : Fin d, Measure ℝ) [IsLocallyFiniteMeasure (Measure.pi μ)]
    (X : Ω → (Fin d → ℝ)) [HasPDF X ℙ (Measure.pi μ)]
    {g : ∀ i : Fin d, ι i → ℝ → ℝ}
    {b : HilbertBasis (∀ i : Fin d, ι i) ℝ (Lp ℝ 2 (Measure.pi μ))}
    (hb : IsL2Basis (Measure.pi μ) (tensorBasisFun g) b)
    (hf : MemLp (fun y ↦ (pdf X ℙ (Measure.pi μ) y).toReal) 2 (Measure.pi μ))
    (Ω₀ : TopologicalSpace.Opens (Fin d → ℝ)) (Φ : 𝓓(Ω₀, ℝ)) :
    expectedDelta ℙ Ω₀ X Φ =
      ∑' k : ∀ i : Fin d, ι i,
        (∫ ω, (∏ i : Fin d, g i (k i) (X ω i)) ∂ℙ) *
          (Distribution.ofFun Ω₀ (tensorBasisFun g k) (Measure.pi μ) ⊤ Φ) := by
  simpa [tensorBasisFun_apply] using
    expectedDelta_eq_tsum_ofFun_basis ℙ (Measure.pi μ) X hb hf Ω₀ Φ

end MultiDimSiftingAndTensorBasis

end Papers.arxiv_2202_12745
