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

public import PaperLib.Probability.Distributions.StableDensity
public import Papers.arxiv_2206_08065.AppendixCLT
public import Papers.arxiv_2206_08065.NTKLimitsTwo
public import Papers.arxiv_2206_08065.TrajectoryExistence
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Probability.Distributions.Stable.Operations
import TauCeti.Probability.Distributions.Stable.PDF

/-!
# Verified Errata Counterexamples (`FFP_ntk.tex`)

This module constructs compiling, genuine-carrier counterexamples under standard Lean axioms for
all verified mathematical discrepancies in `FFP_ntk.tex`
(`arXiv:2206.08065v1`):

1. **Erratum #1a (`\eqref{spectral_1}` / `grad_asy_1`)**: the printed leading constant
   `C_{α/2}` differs from the true constant `C_α / C_{α/2}` at `α = 3 / 2, d = 1, k = 1`, and the
   printed spectral measure fails to be the limiting law of `rescaledNTKOne`.
2. **Erratum #1b (`\eqref{spectral2}` / `grad_asy_2`)**: the printed leading constant
   `C_{α/2}` differs from the true constant `C_α / (2 * C_{α/2})` already at
   `α = 1, d = 1, k = 1`, and the printed spectral measure fails to be the limiting law of
   `rescaledNTKTwo`.
3. **Erratum #2 (Lemma `\ref{lem:joint}`, line 876)**: the printed pair
   `(\tilde H_m^{(1)}, \tilde H_m^{(1)})` does not converge in distribution to the product of the
   two marginal limiting laws at `α = 1, d = 1, k = 1`.
4. **Erratum #3 (Theorem `\ref{th:grad_asy2}`)**: without linear independence of the inputs
   (e.g. `d = 2, k = 2, x₁ = x₂ = e₀`), `rescaledNTK` has minimum eigenvalue `≤ 0` identically.
5. **Erratum #4 (Lemma `\ref{eig2}`)**: even for orthonormal inputs
   `d = 2, k = 2, x₁ = e₀, x₂ = e₁`, `ntkSpectralMeasureTwo` concentrates on the 2-dimensional
   diagonal subspace, so the limiting law of `rescaledNTKTwo` is not absolutely continuous w.r.t.
   Haar measure on the 3-dimensional symmetric matrix subspace `symmetricMatrixSubmodule 2` (nor
   on the ambient `2 × 2` matrix space).
6. **Erratum #5 (Theorem `\ref{th:clt}`, line 1788)**: without `m_n → ∞`
   (`Tendsto m atTop atTop`), both directions of the triangular array CLT equivalence fail for
   constant row length `m_n = 1`.

## Main declarations

* `Papers.arxiv_2206_08065.printedSpectralMeasureOne`,
  `Papers.arxiv_2206_08065.erratum1a_spectralOne_constant_ne`,
  `Papers.arxiv_2206_08065.erratum1a_printed_spectralOne_not_tendsto`.
* `Papers.arxiv_2206_08065.printedSpectralMeasureTwo`,
  `Papers.arxiv_2206_08065.erratum1b_spectralTwo_constant_ne`,
  `Papers.arxiv_2206_08065.erratum1b_printed_spectralTwo_not_tendsto`.
* `Papers.arxiv_2206_08065.erratum2_printed_lem_joint_false`.
* `Papers.arxiv_2206_08065.erratum3_th_grad_asy2_counterexample`.
* `Papers.arxiv_2206_08065.symmetricMatrixSubmodule`,
  `Papers.arxiv_2206_08065.erratum4_eig2_not_absolutelyContinuous`,
  `Papers.arxiv_2206_08065.erratum4_eig2_ambient_not_absolutelyContinuous`.
* `Papers.arxiv_2206_08065.erratum5_th_clt_missing_diverging_rowLength`.

## Source correspondence

* `FFP_ntk.tex`, `\eqref{spectral_1}` (`grad_asy_1`), `\eqref{spectral2}` (`grad_asy_2`), and
  `\label{th:clt}`.

## Formalization notes

See `Papers/arxiv_2206_08065/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2206_08065

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators BoundedContinuousFunction ENNReal InnerProductSpace Matrix
open scoped Matrix.Norms.Frobenius NNReal RealInnerProductSpace Topology Papers.arxiv_2206_08065

/-! ### Shared Helpers for 1×1 Counterexamples and Characteristic Functions -/

private lemma isAmbientSpectralMeasure_finset_sum_local {E ι : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (s : Finset ι) (μ : ι → Measure E)
    (hμ : ∀ i ∈ s, IsAmbientSpectralMeasure (μ i)) :
    IsAmbientSpectralMeasure (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    exact isAmbientSpectralMeasure_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hμ a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hμ i (Finset.mem_insert_of_mem hi))

private lemma isAmbientSpectralMeasure_ofReal_smul_local {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (c : ℝ) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) :
    IsAmbientSpectralMeasure (ENNReal.ofReal c • Γ) := by
  simpa [ENNReal.ofReal] using hΓ.smul (Real.toNNReal c)

private lemma stableMeasure_Ioi_zero_eq_half {α : ℝ} (hα : α ∈ Set.Ioc 0 2) :
    (TauCeti.Probability.stableMeasure α 0 1 0).real (Set.Ioi 0) = 1 / 2 := by
  let μ := TauCeti.Probability.stableMeasure α 0 1 0
  let _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure hα (by norm_num) 1 0
  have hneg : μ.map (fun x : ℝ ↦ -x) = μ := by
    dsimp only [μ]
    rw [TauCeti.Probability.stableMeasure_map_neg]
    simp
  have hiio : μ.real (Set.Iio 0) = μ.real (Set.Ioi 0) := by
    nth_rw 1 [← hneg]
    rw [map_measureReal_apply measurable_neg measurableSet_Iio]
    congr 1
    ext x
    simp
  have hzero : μ.real ({0} : Set ℝ) = 0 := by
    rw [measureReal_def, TauCeti.Probability.stableMeasure_singleton (s := 1) (by norm_num) 0]
    simp
  have hici : μ.real (Set.Ici 0) = μ.real (Set.Ioi 0) := by
    have hunion : ({0} : Set ℝ) ∪ Set.Ioi 0 = Set.Ici 0 := by
      ext x
      simp [le_iff_eq_or_lt, eq_comm]
    rw [← hunion, measureReal_union (by simp) measurableSet_Ioi, hzero, zero_add]
  have hsum : μ.real (Set.Iio 0) + μ.real (Set.Ici 0) = 1 := by
    rw [← measureReal_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici,
      Set.Iio_union_Ici, probReal_univ]
  linarith

private lemma canonicalFirstLayerLaw_one_pos_region {α : ℝ} (hα : α ∈ Set.Ioc 0 2) :
    let X : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    (canonicalFirstLayerLaw α 1).real (activationRegion X (fun _ ↦ true)) = 1 / 2 := by
  intro X
  let σS := TauCeti.Probability.stableMeasure α 0 1 0
  let _ : IsProbabilityMeasure σS :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure hα (by norm_num) 1 0
  let π1 := Measure.pi (fun _ : Fin 1 ↦ σS)
  rw [canonicalFirstLayerLaw_def,
    map_measureReal_apply (WithLp.measurable_toLp 2 _) (measurableSet_activationRegion X _)]
  have hpre : (WithLp.toLp 2 : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1)) ⁻¹'
      activationRegion X (fun _ ↦ true) = (fun v : Fin 1 → ℝ ↦ v 0) ⁻¹' Set.Ioi 0 := by
    ext v
    simp [X, EuclideanSpace.inner_single_right]
  have hlaw : π1.map (fun v : Fin 1 → ℝ ↦ v 0) = σS :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin 1 ↦ σS) 0).map_eq
  rw [hpre, ← map_measureReal_apply (measurable_pi_apply 0) measurableSet_Ioi, hlaw]
  exact stableMeasure_Ioi_zero_eq_half hα

private lemma one_fin_one_norm : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, Matrix.frobenius_real_inner_eq_sum_mul]
  simp

private lemma charFun_finOne_one (ν : Measure (Matrix (Fin 1) (Fin 1) ℝ))
    [IsProbabilityMeasure ν] :
    charFun ν (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      ((∫ M, Real.cos (M 0 0) ∂ν : ℝ) : ℂ) +
        ((∫ M, Real.sin (M 0 0) ∂ν : ℝ) : ℂ) * Complex.I := by
  have hinner : ∀ M : Matrix (Fin 1) (Fin 1) ℝ,
      ⟪M, (1 : Matrix (Fin 1) (Fin 1) ℝ)⟫_ℝ = M 0 0 := fun M ↦ by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp
  have hcos_int : Integrable (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦
      ((Real.cos (M 0 0) : ℝ) : ℂ)) ν := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun M ↦ ?_)
    · exact (Complex.continuous_ofReal.comp
        (Real.continuous_cos.comp ((continuous_apply 0).comp (continuous_apply 0)))
        ).aestronglyMeasurable
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
  have hsin_int : Integrable (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦
      ((Real.sin (M 0 0) : ℝ) : ℂ) * Complex.I) ν := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun M ↦ ?_)
    · exact ((Complex.continuous_ofReal.comp
        (Real.continuous_sin.comp ((continuous_apply 0).comp (continuous_apply 0)))
        ).mul continuous_const).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_sin_le_one _
  rw [charFun_apply]
  have hpw : (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦
      Complex.exp ((⟪M, (1 : Matrix (Fin 1) (Fin 1) ℝ)⟫_ℝ : ℂ) * Complex.I)) =
      fun M ↦ ((Real.cos (M 0 0) : ℝ) : ℂ) + ((Real.sin (M 0 0) : ℝ) : ℂ) * Complex.I := by
    ext M
    rw [hinner M, Complex.exp_ofReal_mul_I]
  have hc : ∫ M : Matrix (Fin 1) (Fin 1) ℝ, ((Real.cos (M 0 0) : ℝ) : ℂ) ∂ν =
      ((∫ M : Matrix (Fin 1) (Fin 1) ℝ, Real.cos (M 0 0) ∂ν : ℝ) : ℂ) := integral_ofReal
  have hs : ∫ M : Matrix (Fin 1) (Fin 1) ℝ, ((Real.sin (M 0 0) : ℝ) : ℂ) ∂ν =
      ((∫ M : Matrix (Fin 1) (Fin 1) ℝ, Real.sin (M 0 0) ∂ν : ℝ) : ℂ) := integral_ofReal
  rw [hpw, integral_add hcos_int hsin_int, integral_mul_const, hc, hs]

private lemma charFun_finOne_one_eq_of_tendstoInDistribution
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Y : ∀ m, Ω m → Matrix (Fin 1) (Fin 1) ℝ}
    {ν₁ ν₂ : Measure (Matrix (Fin 1) (Fin 1) ℝ)}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h1 : TendstoInDistribution Y atTop id P ν₁)
    (h2 : TendstoInDistribution Y atTop id P ν₂) :
    charFun ν₁ (1 : Matrix (Fin 1) (Fin 1) ℝ) = charFun ν₂ (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hint_eq : ∀ f : Matrix (Fin 1) (Fin 1) ℝ →ᵇ ℝ, ∫ x, f x ∂ν₁ = ∫ x, f x ∂ν₂ := fun f ↦ by
    have ht1 : Tendsto (fun m ↦ ∫ x, f x ∂((P m).map (Y m))) atTop (𝓝 (∫ x, f x ∂ν₁)) := by
      have hm := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto).mp h1.tendsto f
      simpa [Measure.map_id] using hm
    have ht2 : Tendsto (fun m ↦ ∫ x, f x ∂((P m).map (Y m))) atTop (𝓝 (∫ x, f x ∂ν₂)) := by
      have hm := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto).mp h2.tendsto f
      simpa [Measure.map_id] using hm
    exact tendsto_nhds_unique ht1 ht2
  let fcos : Matrix (Fin 1) (Fin 1) ℝ →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun M ↦ Real.cos (M 0 0))
      (Real.continuous_cos.comp ((continuous_apply 0).comp (continuous_apply 0))) 1
      (fun M ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  let fsin : Matrix (Fin 1) (Fin 1) ℝ →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun M ↦ Real.sin (M 0 0))
      (Real.continuous_sin.comp ((continuous_apply 0).comp (continuous_apply 0))) 1
      (fun M ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  have hcos := hint_eq fcos
  have hsin := hint_eq fsin
  change ∫ x, Real.cos (x 0 0) ∂ν₁ = ∫ x, Real.cos (x 0 0) ∂ν₂ at hcos
  change ∫ x, Real.sin (x 0 0) ∂ν₁ = ∫ x, Real.sin (x 0 0) ∂ν₂ at hsin
  rw [charFun_finOne_one ν₁, charFun_finOne_one ν₂, hcos, hsin]

/-! ### Erratum #1a: Printed Leading Constant in `\eqref{spectral_1}` (`grad_asy_1`) -/

/-- Printed spectral measure `\Gamma_1^\ast` from `\eqref{spectral_1}` (`FFP_ntk.tex`, line 350),
carrying the printed leading constant `twoSidedStableTailConst (α / 2)` instead of
`twoSidedStableTailConst α / twoSidedStableTailConst (α / 2)`. -/
def printedSpectralMeasureOne {d k : ℕ} (α : ℝ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    Measure (Matrix (Fin k) (Fin k) ℝ) :=
  ENNReal.ofReal (twoSidedStableTailConst (α / 2)) •
    ∑ u : Fin k → Bool,
      ENNReal.ofReal
        ((canonicalFirstLayerLaw α d).real (activationRegion X u) *
          ‖ntkPatternOne X u‖ ^ (α / 2)) •
        unitDiracMat (ntkPatternOne X u)

/-- Unapplied definition of `printedSpectralMeasureOne`. -/
theorem printedSpectralMeasureOne_def {d k : ℕ} (α : ℝ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    printedSpectralMeasureOne α X =
      ENNReal.ofReal (twoSidedStableTailConst (α / 2)) •
        ∑ u : Fin k → Bool,
          ENNReal.ofReal
            ((canonicalFirstLayerLaw α d).real (activationRegion X u) *
              ‖ntkPatternOne X u‖ ^ (α / 2)) •
            unitDiracMat (ntkPatternOne X u) := by
  rfl

/-- `printedSpectralMeasureOne α X` is a spectral measure on `Matrix (Fin k) (Fin k) ℝ`. -/
theorem isAmbientSpectralMeasure_printedSpectralMeasureOne {d k : ℕ} (α : ℝ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    IsAmbientSpectralMeasure (printedSpectralMeasureOne α X) := by
  rw [printedSpectralMeasureOne_def]
  refine isAmbientSpectralMeasure_ofReal_smul_local _
    (isAmbientSpectralMeasure_finset_sum_local Finset.univ _ fun u _ ↦ ?_)
  exact isAmbientSpectralMeasure_ofReal_smul_local _ (isAmbientSpectralMeasure_unitDiracMat _)

private lemma cos_three_pi_div_four : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
  rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_four]

private lemma gamma_five_fourths_le_one : Real.Gamma (5 / 4 : ℝ) ≤ 1 := by
  have hI5 : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ ((5 / 4 : ℝ) - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent (by norm_num)
  have hI1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ ((1 : ℝ) - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent zero_lt_one
  have hI2 : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ ((2 : ℝ) - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent zero_lt_two
  have hmono :
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ ((5 / 4 : ℝ) - 1) ≤
        ∫ x in Set.Ioi (0 : ℝ),
          ((3 / 4 : ℝ) * (Real.exp (-x) * x ^ ((1 : ℝ) - 1)) +
            (1 / 4 : ℝ) * (Real.exp (-x) * x ^ ((2 : ℝ) - 1))) := by
    refine setIntegral_mono_on hI5 ((hI1.const_mul _).add (hI2.const_mul _)) measurableSet_Ioi
      fun x hx ↦ ?_
    have hx_pos : (0 : ℝ) < x := hx
    set s : ℝ := x ^ (1 / 4 : ℝ)
    have hs_nn : 0 ≤ s := Real.rpow_nonneg hx_pos.le _
    have hs4 : s ^ 4 = x := by
      dsimp only [s]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
      norm_num
    have hpoly : 4 * s ≤ 3 + x := by
      rw [← hs4]
      have hfac : s ^ 4 - 4 * s + 3 = (s - 1) ^ 2 * (s ^ 2 + 2 * s + 3) := by ring
      have hnn : 0 ≤ (s - 1) ^ 2 * (s ^ 2 + 2 * s + 3) :=
        mul_nonneg (sq_nonneg _) (by nlinarith [hs_nn])
      linarith
    have hpow1 : x ^ ((1 : ℝ) - 1) = 1 := by simp
    have hpow2 : x ^ ((2 : ℝ) - 1) = x := by norm_num
    have hpow5 : x ^ ((5 / 4 : ℝ) - 1) = s := by norm_num [s]
    rw [hpow1, hpow2, hpow5]
    nlinarith [Real.exp_pos (-x)]
  have hlin :
      ∫ x in Set.Ioi (0 : ℝ),
          ((3 / 4 : ℝ) * (Real.exp (-x) * x ^ ((1 : ℝ) - 1)) +
            (1 / 4 : ℝ) * (Real.exp (-x) * x ^ ((2 : ℝ) - 1))) =
        (3 / 4 : ℝ) * Real.Gamma 1 + (1 / 4 : ℝ) * Real.Gamma 2 := by
    rw [integral_add (hI1.const_mul _) (hI2.const_mul _),
      integral_const_mul, integral_const_mul,
      ← Real.Gamma_eq_integral zero_lt_one, ← Real.Gamma_eq_integral zero_lt_two]
  rw [← Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 5 / 4)] at hmono
  rw [hlin, Real.Gamma_one, Real.Gamma_two] at hmono
  linarith

private lemma twoSidedStableTailConst_three_halves_lt_sq :
    twoSidedStableTailConst (3 / 2) < twoSidedStableTailConst (3 / 4) ^ 2 := by
  have hC32 : twoSidedStableTailConst (3 / 2) = 1 / (Real.sqrt Real.pi * Real.sqrt 2) := by
    rw [twoSidedStableTailConst_eq_div_gamma_cos (by constructor <;> norm_num) (by norm_num)]
    have h2 : (2 : ℝ) - 3 / 2 = 1 / 2 := by norm_num
    have h1 : (1 : ℝ) - 3 / 2 = -(1 / 2) := by norm_num
    have hpi : Real.pi * (3 / 2 : ℝ) / 2 = 3 * Real.pi / 4 := by ring
    rw [h2, h1, hpi, Real.Gamma_one_half_eq, cos_three_pi_div_four]
    have hpi0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h20 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hpi0, h20]
  have hC32_sq : twoSidedStableTailConst (3 / 2) ^ 2 = 1 / (2 * Real.pi) := by
    rw [hC32, div_pow, one_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hC32_sq_lt : twoSidedStableTailConst (3 / 2) ^ 2 < 1 / 6 := by
    rw [hC32_sq]
    exact div_lt_div_of_pos_left zero_lt_one (by norm_num) (by linarith [Real.pi_gt_three])
  have hC34 : twoSidedStableTailConst (3 / 4) =
      (1 / 4) / (Real.Gamma (5 / 4) * Real.cos (3 * Real.pi / 8)) := by
    rw [twoSidedStableTailConst_eq_div_gamma_cos (by constructor <;> norm_num) (by norm_num)]
    norm_num [show Real.pi * (3 / 4 : ℝ) / 2 = 3 * Real.pi / 8 by ring]
  have hcos_pos : 0 < Real.cos (3 * Real.pi / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hcos_sq : Real.cos (3 * Real.pi / 8) ^ 2 = (2 - Real.sqrt 2) / 4 := by
    have h2m := Real.cos_two_mul (3 * Real.pi / 8)
    rw [show 2 * (3 * Real.pi / 8) = 3 * Real.pi / 4 by ring, cos_three_pi_div_four] at h2m
    linarith
  have hsqrt2_gt : (7 / 5 : ℝ) < Real.sqrt 2 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hcos_sq_lt : Real.cos (3 * Real.pi / 8) ^ 2 < 3 / 20 := by
    rw [hcos_sq]
    linarith
  have hG_pos : 0 < Real.Gamma (5 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hG_sq_le : Real.Gamma (5 / 4 : ℝ) ^ 2 ≤ 1 := by
    nlinarith [gamma_five_fourths_le_one, hG_pos]
  have hden_pos : 0 < Real.Gamma (5 / 4 : ℝ) ^ 2 * Real.cos (3 * Real.pi / 8) ^ 2 :=
    mul_pos (sq_pos_of_pos hG_pos) (sq_pos_of_pos hcos_pos)
  have hden_lt : Real.Gamma (5 / 4 : ℝ) ^ 2 * Real.cos (3 * Real.pi / 8) ^ 2 < 3 / 20 := by
    calc Real.Gamma (5 / 4 : ℝ) ^ 2 * Real.cos (3 * Real.pi / 8) ^ 2
        ≤ 1 * Real.cos (3 * Real.pi / 8) ^ 2 :=
          mul_le_mul_of_nonneg_right hG_sq_le (sq_nonneg _)
      _ = Real.cos (3 * Real.pi / 8) ^ 2 := one_mul _
      _ < 3 / 20 := hcos_sq_lt
  have hC34_sq_gt : (5 / 12 : ℝ) < twoSidedStableTailConst (3 / 4) ^ 2 := by
    rw [hC34, div_pow, mul_pow]
    have hlt := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < (1 / 4) ^ 2) hden_pos hden_lt
    linarith [show ((1 / 4 : ℝ) ^ 2) / (3 / 20 : ℝ) = 5 / 12 by norm_num]
  have hC32_pos : 0 < twoSidedStableTailConst (3 / 2) :=
    twoSidedStableTailConst_pos (by constructor <;> norm_num)
  have hC34_sq_pos : 0 < twoSidedStableTailConst (3 / 4) ^ 2 := by positivity
  have hsq_lt :
      twoSidedStableTailConst (3 / 2) ^ 2 < (twoSidedStableTailConst (3 / 4) ^ 2) ^ 2 := by
    have h512 : (25 / 144 : ℝ) < (twoSidedStableTailConst (3 / 4) ^ 2) ^ 2 := by
      nlinarith
    linarith
  nlinarith

private lemma spectralOne_one_eval (c : ℝ) (hc : 0 ≤ c) :
    let X : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    (ENNReal.ofReal c •
        ∑ u : Fin 1 → Bool,
          ENNReal.ofReal
            ((canonicalFirstLayerLaw (3 / 2) 1).real (activationRegion X u) *
              ‖ntkPatternOne X u‖ ^ ((3 / 2 : ℝ) / 2)) •
            unitDiracMat (ntkPatternOne X u)) =
      ENNReal.ofReal (c * (1 / 2)) • Measure.dirac (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  intro X
  let ut : Fin 1 → Bool := fun _ ↦ true
  let uf : Fin 1 → Bool := fun _ ↦ false
  have hsum : (∑ u : Fin 1 → Bool,
      ENNReal.ofReal
        ((canonicalFirstLayerLaw (3 / 2) 1).real (activationRegion X u) *
          ‖ntkPatternOne X u‖ ^ ((3 / 2 : ℝ) / 2)) •
        unitDiracMat (ntkPatternOne X u)) =
      ENNReal.ofReal (1 / 2) • Measure.dirac (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {ut, uf} := by
      ext u
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hu : u 0
      · right; ext i; fin_cases i; simp [uf, hu]
      · left; ext i; fin_cases i; simp [ut, hu]
    have hne : ut ≠ uf := fun h ↦ by
      have := congrFun h 0
      simp [ut, uf] at this
    have hpat_t : ntkPatternOne X ut = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j
      fin_cases i; fin_cases j
      simp [ntkPatternOne_apply, ut, X]
    have hpat_f : ntkPatternOne X uf = 0 := by
      ext i j
      fin_cases i; fin_cases j
      simp [ntkPatternOne_apply, uf]
    have hprob : (canonicalFirstLayerLaw (3 / 2) 1).real (activationRegion X ut) = 1 / 2 :=
      canonicalFirstLayerLaw_one_pos_region (by constructor <;> norm_num)
    rw [huniv, Finset.sum_pair hne, hpat_t, hpat_f, one_fin_one_norm, Real.one_rpow, mul_one,
      hprob, unitDiracMat_zero, smul_zero, add_zero,
      unitDiracMat_of_ne_zero (one_ne_zero : (1 : Matrix (Fin 1) (Fin 1) ℝ) ≠ 0),
      one_fin_one_norm, inv_one, one_smul]
  rw [hsum, smul_smul, ← ENNReal.ofReal_mul hc]

/-- **Erratum #1a (distinct spectral measures)**: at `α = 3 / 2`, `d = 1`, `k = 1`, the
printed leading constant `C_{3/4}` differs from `C_{3/2} / C_{3/4}`, so
`printedSpectralMeasureOne (3 / 2) X ≠ ntkSpectralMeasureOne (3 / 2) X`. -/
theorem erratum1a_spectralOne_constant_ne :
    let X : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    twoSidedStableTailConst (3 / 2) < twoSidedStableTailConst (3 / 4) ^ 2 ∧
      printedSpectralMeasureOne (3 / 2) X ≠ ntkSpectralMeasureOne (3 / 2) X := by
  intro X
  have hlt := twoSidedStableTailConst_three_halves_lt_sq
  refine ⟨hlt, fun heq ↦ ?_⟩
  have hC34_pos : 0 < twoSidedStableTailConst (3 / 4) :=
    twoSidedStableTailConst_pos (by constructor <;> norm_num)
  have hC32_pos : 0 < twoSidedStableTailConst (3 / 2) :=
    twoSidedStableTailConst_pos (by constructor <;> norm_num)
  have hdiv_lt : twoSidedStableTailConst (3 / 2) / twoSidedStableTailConst (3 / 4) <
      twoSidedStableTailConst (3 / 4) := by
    rw [div_lt_iff₀ hC34_pos, ← sq]
    exact hlt
  have hhalf : ((3 / 2 : ℝ) / 2) = 3 / 4 := by norm_num
  have h1 : (printedSpectralMeasureOne (3 / 2) X).real Set.univ =
      twoSidedStableTailConst (3 / 4) * (1 / 2) := by
    dsimp only [X]
    rw [printedSpectralMeasureOne_def,
      spectralOne_one_eval _ (twoSidedStableTailConst_pos (by constructor <;> norm_num)).le,
      hhalf, measureReal_def, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, mul_one,
      ENNReal.toReal_ofReal (mul_nonneg hC34_pos.le (by norm_num))]
  have h2 : (ntkSpectralMeasureOne (3 / 2) X).real Set.univ =
      (twoSidedStableTailConst (3 / 2) / twoSidedStableTailConst (3 / 4)) * (1 / 2) := by
    dsimp only [X]
    rw [ntkSpectralMeasureOne_def,
      spectralOne_one_eval _ (div_nonneg hC32_pos.le
        (twoSidedStableTailConst_pos (by constructor <;> norm_num)).le),
      hhalf, measureReal_def, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, mul_one,
      ENNReal.toReal_ofReal (mul_nonneg (div_nonneg hC32_pos.le hC34_pos.le) (by norm_num))]
  have hreal := congrArg (fun μ : Measure (Matrix (Fin 1) (Fin 1) ℝ) ↦ μ.real Set.univ) heq
  rw [h1, h2] at hreal
  linarith

/-- **Erratum #1a (weak-convergence counterexample)**: at `α = 3 / 2`, `d = 1`, `k = 1`,
`rescaledNTKOne` does not converge in distribution to the `3 / 4`-stable law parameterized by
the printed spectral measure `printedSpectralMeasureOne (3 / 2) X`. -/
theorem erratum1a_printed_spectralOne_not_tendsto :
    let X : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let _ : ∀ m, IsProbabilityMeasure (canonicalInitMeasure (3 / 2) 1 m) := fun m ↦
      isProbabilityMeasure_canonicalInitMeasure (by norm_num) 1 m
    ¬ TendstoInDistribution
        (fun m ω ↦ rescaledNTKOne (3 / 2) m X
          ((canonicalInit (α := 3 / 2) (by norm_num) 1 m).W0 ω))
        atTop id (fun m ↦ canonicalInitMeasure (3 / 2) 1 m)
        (multivariateStableMeasure ((3 / 2) / 2) (printedSpectralMeasureOne (3 / 2) X)) := by
  intro X _ hbad
  have hgood := grad_asy_1 (α := 3 / 2) (by constructor <;> norm_num) X
    (fun m ↦ canonicalInit (α := 3 / 2) (by norm_num) 1 m)
  have hcf := charFun_finOne_one_eq_of_tendstoInDistribution hbad hgood
  have hnorm := congrArg norm hcf
  have hα2 : ((3 / 2 : ℝ) / 2) ∈ Set.Ioo (0 : ℝ) 2 := by constructor <;> norm_num
  have hC34_pos : 0 < twoSidedStableTailConst (3 / 4) :=
    twoSidedStableTailConst_pos (by constructor <;> norm_num)
  have hC32_pos : 0 < twoSidedStableTailConst (3 / 2) :=
    twoSidedStableTailConst_pos (by constructor <;> norm_num)
  rw [charFun_multivariateStableMeasure hα2
      (isAmbientSpectralMeasure_printedSpectralMeasureOne _ _),
    charFun_multivariateStableMeasure hα2 (isAmbientSpectralMeasure_ntkSpectralMeasureOne _ _),
    Complex.norm_exp, Complex.norm_exp,
    multivariateStableExponent_re hα2.1 (isAmbientSpectralMeasure_printedSpectralMeasureOne _ _),
    multivariateStableExponent_re hα2.1
      (isAmbientSpectralMeasure_ntkSpectralMeasureOne _ _)] at hnorm
  have hre := Real.exp_injective hnorm
  have hint_eval : ∀ c : ℝ, 0 ≤ c →
      ∫ s : Matrix (Fin 1) (Fin 1) ℝ, |⟪(1 : Matrix (Fin 1) (Fin 1) ℝ), s⟫_ℝ| ^ ((3 / 2 : ℝ) / 2)
        ∂(ENNReal.ofReal (c * (1 / 2)) • Measure.dirac (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      c * (1 / 2) := fun c hc ↦ by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (mul_nonneg hc (by norm_num)),
      integral_dirac, real_inner_self_eq_norm_sq, one_fin_one_norm]
    simp
  have hhalf : ((3 / 2 : ℝ) / 2) = 3 / 4 := by norm_num
  dsimp only [X] at hre
  rw [printedSpectralMeasureOne_def,
    spectralOne_one_eval _ (twoSidedStableTailConst_pos (by constructor <;> norm_num)).le,
    ntkSpectralMeasureOne_def,
    spectralOne_one_eval _ (div_nonneg hC32_pos.le
      (twoSidedStableTailConst_pos (by constructor <;> norm_num)).le),
    hint_eval _ (twoSidedStableTailConst_pos (by constructor <;> norm_num)).le,
    hint_eval _ (div_nonneg hC32_pos.le
      (twoSidedStableTailConst_pos (by constructor <;> norm_num)).le),
    hhalf] at hre
  have hlt : twoSidedStableTailConst (3 / 2) / twoSidedStableTailConst (3 / 4) <
      twoSidedStableTailConst (3 / 4) :=
    (div_lt_iff₀ hC34_pos).mpr (by rw [← sq]; exact twoSidedStableTailConst_three_halves_lt_sq)
  linarith

/-! ### Erratum #1b: Printed Leading Constant in `\eqref{spectral2}` (`grad_asy_2`) -/

/-- Printed spectral measure `\Gamma_2^\ast` from `\eqref{spectral2}` (`FFP_ntk.tex`, line 359),
carrying the printed leading constant `twoSidedStableTailConst (α / 2)` instead of
`twoSidedStableTailConst α / (2 * twoSidedStableTailConst (α / 2))`. -/
def printedSpectralMeasureTwo {d k : ℕ} (α : ℝ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    Measure (Matrix (Fin k) (Fin k) ℝ) :=
  ENNReal.ofReal (twoSidedStableTailConst (α / 2)) •
    ∑ i : Fin d,
      (ENNReal.ofReal (‖reluOuterMat X (EuclideanSpace.single i (1 : ℝ))‖ ^ (α / 2)) •
          unitDiracMat (reluOuterMat X (EuclideanSpace.single i (1 : ℝ))) +
        ENNReal.ofReal (‖reluOuterMat X (-EuclideanSpace.single i (1 : ℝ))‖ ^ (α / 2)) •
          unitDiracMat (reluOuterMat X (-EuclideanSpace.single i (1 : ℝ))))

/-- Unapplied definition of `printedSpectralMeasureTwo`. -/
theorem printedSpectralMeasureTwo_def {d k : ℕ} (α : ℝ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    printedSpectralMeasureTwo α X =
      ENNReal.ofReal (twoSidedStableTailConst (α / 2)) •
        ∑ i : Fin d,
          (ENNReal.ofReal (‖reluOuterMat X (EuclideanSpace.single i (1 : ℝ))‖ ^ (α / 2)) •
              unitDiracMat (reluOuterMat X (EuclideanSpace.single i (1 : ℝ))) +
            ENNReal.ofReal (‖reluOuterMat X (-EuclideanSpace.single i (1 : ℝ))‖ ^ (α / 2)) •
              unitDiracMat (reluOuterMat X (-EuclideanSpace.single i (1 : ℝ)))) := by
  rfl

/-- `printedSpectralMeasureTwo α X` is a spectral measure on `Matrix (Fin k) (Fin k) ℝ`. -/
theorem isAmbientSpectralMeasure_printedSpectralMeasureTwo {d k : ℕ} (α : ℝ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    IsAmbientSpectralMeasure (printedSpectralMeasureTwo α X) := by
  rw [printedSpectralMeasureTwo_def]
  refine isAmbientSpectralMeasure_ofReal_smul_local _
    (isAmbientSpectralMeasure_finset_sum_local Finset.univ _ fun i _ ↦ ?_)
  exact (isAmbientSpectralMeasure_ofReal_smul_local _ (isAmbientSpectralMeasure_unitDiracMat _)).add
    (isAmbientSpectralMeasure_ofReal_smul_local _ (isAmbientSpectralMeasure_unitDiracMat _))

private lemma twoSidedStableTailConst_half_sq :
    twoSidedStableTailConst (1 / 2) ^ 2 = twoSidedStableTailConst 1 := by
  rw [twoSidedStableTailConst_eq_div_gamma_cos (by constructor <;> norm_num) (by norm_num),
    twoSidedStableTailConst_one]
  have h2 : (2 : ℝ) - 1 / 2 = 1 / 2 + 1 := by norm_num
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hpi : Real.pi * (1 / 2 : ℝ) / 2 = Real.pi / 4 := by ring
  rw [h2, h1, hpi, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, Real.cos_pi_div_four]
  have hpi0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h20 : Real.sqrt 2 ≠ 0 := by positivity
  rw [div_pow]
  field_simp [hpi0, h20]
  rw [Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private lemma spectralTwo_one_eval (c : ℝ) :
    let X : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    (ENNReal.ofReal c •
        ∑ i : Fin 1,
          (ENNReal.ofReal (‖reluOuterMat X (EuclideanSpace.single i (1 : ℝ))‖ ^ ((1 : ℝ) / 2)) •
              unitDiracMat (reluOuterMat X (EuclideanSpace.single i (1 : ℝ))) +
            ENNReal.ofReal (‖reluOuterMat X (-EuclideanSpace.single i (1 : ℝ))‖ ^ ((1 : ℝ) / 2)) •
              unitDiracMat (reluOuterMat X (-EuclideanSpace.single i (1 : ℝ))))) =
      ENNReal.ofReal c • Measure.dirac (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  intro X
  have hpos : reluOuterMat X (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 1 := by
    ext j j'
    fin_cases j; fin_cases j'
    simp [reluOuterMat_apply, X]
  have hneg : reluOuterMat X (-EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 0 := by
    ext j j'
    fin_cases j; fin_cases j'
    simp [reluOuterMat_apply, X]
  simp only [Fin.sum_univ_one, hpos, hneg, one_fin_one_norm, Real.one_rpow, ENNReal.ofReal_one,
    one_smul, unitDiracMat_of_ne_zero (one_ne_zero : (1 : Matrix (Fin 1) (Fin 1) ℝ) ≠ 0),
    inv_one, unitDiracMat_zero, smul_zero, add_zero]

/-- **Erratum #1b (distinct spectral measures)**: at `α = 1`, `d = 1`, `k = 1`,
`C_{1/2}^2 = C_1` so the true leading constant `C_1 / (2 * C_{1/2}) = C_{1/2} / 2` differs from
the printed constant `C_{1/2}`, and
`printedSpectralMeasureTwo 1 X ≠ ntkSpectralMeasureTwo 1 X`. -/
theorem erratum1b_spectralTwo_constant_ne :
    let X : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    twoSidedStableTailConst (1 / 2) ^ 2 = twoSidedStableTailConst 1 ∧
      printedSpectralMeasureTwo 1 X ≠ ntkSpectralMeasureTwo 1 X := by
  intro X
  have hsq := twoSidedStableTailConst_half_sq
  refine ⟨hsq, fun heq ↦ ?_⟩
  have hC12_pos : 0 < twoSidedStableTailConst (1 / 2) :=
    twoSidedStableTailConst_pos (by constructor <;> norm_num)
  have hC_eq : twoSidedStableTailConst 1 / (2 * twoSidedStableTailConst (1 / 2)) =
      twoSidedStableTailConst (1 / 2) / 2 := by
    rw [← hsq, sq]
    field_simp [hC12_pos.ne']
  have h1 : (printedSpectralMeasureTwo 1 X).real Set.univ = twoSidedStableTailConst (1 / 2) := by
    dsimp only [X]
    rw [printedSpectralMeasureTwo_def, spectralTwo_one_eval, measureReal_def, smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, mul_one,
      ENNReal.toReal_ofReal hC12_pos.le]
  have h2 : (ntkSpectralMeasureTwo 1 X).real Set.univ = twoSidedStableTailConst (1 / 2) / 2 := by
    dsimp only [X]
    rw [ntkSpectralMeasureTwo_def, spectralTwo_one_eval, hC_eq, measureReal_def, smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, mul_one,
      ENNReal.toReal_ofReal (half_pos hC12_pos).le]
  have hreal := congrArg (fun μ : Measure (Matrix (Fin 1) (Fin 1) ℝ) ↦ μ.real Set.univ) heq
  rw [h1, h2] at hreal
  linarith

/-- **Erratum #1b (weak-convergence counterexample)**: at `α = 1`, `d = 1`, `k = 1`,
`rescaledNTKTwo` does not converge in distribution to the `(1 / 2)`-stable law parameterized by
the printed spectral measure `printedSpectralMeasureTwo 1 X`. -/
theorem erratum1b_printed_spectralTwo_not_tendsto :
    let X : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let _ : ∀ m, IsProbabilityMeasure (canonicalInitMeasure 1 1 m) := fun m ↦
      isProbabilityMeasure_canonicalInitMeasure (by norm_num) 1 m
    ¬ TendstoInDistribution
        (fun m ω ↦ rescaledNTKTwo 1 m X ((canonicalInit (α := 1) (by norm_num) 1 m).W0 ω))
        atTop id (fun m ↦ canonicalInitMeasure 1 1 m)
        (multivariateStableMeasure (1 / 2) (printedSpectralMeasureTwo 1 X)) := by
  intro X _ hbad
  have hgood := grad_asy_2 (α := 1) (by constructor <;> norm_num) X
    (fun m ↦ canonicalInit (α := 1) (by norm_num) 1 m)
  have hcf := charFun_finOne_one_eq_of_tendstoInDistribution hbad hgood
  have hnorm := congrArg norm hcf
  have hα2 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 2 := by constructor <;> norm_num
  have hC12_pos : 0 < twoSidedStableTailConst (1 / 2) :=
    twoSidedStableTailConst_pos (by constructor <;> norm_num)
  have hC_eq : twoSidedStableTailConst 1 / (2 * twoSidedStableTailConst (1 / 2)) =
      twoSidedStableTailConst (1 / 2) / 2 := by
    rw [← twoSidedStableTailConst_half_sq, sq]
    field_simp [hC12_pos.ne']
  rw [charFun_multivariateStableMeasure hα2
      (isAmbientSpectralMeasure_printedSpectralMeasureTwo _ _),
    charFun_multivariateStableMeasure hα2 (isAmbientSpectralMeasure_ntkSpectralMeasureTwo _ _),
    Complex.norm_exp, Complex.norm_exp,
    multivariateStableExponent_re hα2.1 (isAmbientSpectralMeasure_printedSpectralMeasureTwo _ _),
    multivariateStableExponent_re hα2.1
      (isAmbientSpectralMeasure_ntkSpectralMeasureTwo _ _)] at hnorm
  have hre := Real.exp_injective hnorm
  have hint_eval : ∀ c : ℝ, 0 ≤ c →
      ∫ s : Matrix (Fin 1) (Fin 1) ℝ, |⟪(1 : Matrix (Fin 1) (Fin 1) ℝ), s⟫_ℝ| ^ (1 / 2 : ℝ)
        ∂(ENNReal.ofReal c • Measure.dirac (1 : Matrix (Fin 1) (Fin 1) ℝ)) = c := fun c hc ↦ by
    rw [integral_smul_measure, ENNReal.toReal_ofReal hc, integral_dirac,
      real_inner_self_eq_norm_sq, one_fin_one_norm]
    simp
  dsimp only [X] at hre
  rw [printedSpectralMeasureTwo_def, spectralTwo_one_eval, hint_eval _ hC12_pos.le,
    ntkSpectralMeasureTwo_def, spectralTwo_one_eval, hC_eq,
    hint_eval _ (half_pos hC12_pos).le] at hre
  linarith

/-! ### Erratum #2: Printed Self-Pair `(\tilde H_m^{(1)}, \tilde H_m^{(1)})` in `lem:joint` -/

/-- **Erratum #2 (`\label{lem:joint}`, line 876)**: at `α = 1`, `d = 1`, `k = 1`, the printed
duplicate pair `(rescaledNTKOne, rescaledNTKOne)` does not converge in distribution to the
product of the two marginal `(1 / 2)`-stable laws. -/
theorem erratum2_printed_lem_joint_false :
    let X : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let _ : SecondCountableTopology (Matrix (Fin 1) (Fin 1) ℝ) :=
      inferInstanceAs (SecondCountableTopology (Fin 1 → Fin 1 → ℝ))
    let _ : ∀ m, IsProbabilityMeasure (canonicalInitMeasure 1 1 m) := fun m ↦
      isProbabilityMeasure_canonicalInitMeasure (by norm_num) 1 m
    ¬ TendstoInDistribution
        (fun m ω ↦ (rescaledNTKOne 1 m X ((canonicalInit (α := 1) (by norm_num) 1 m).W0 ω),
          rescaledNTKOne 1 m X ((canonicalInit (α := 1) (by norm_num) 1 m).W0 ω)))
        atTop id (fun m ↦ canonicalInitMeasure 1 1 m)
        ((multivariateStableMeasure (1 / 2) (ntkSpectralMeasureOne 1 X)).prod
          (multivariateStableMeasure (1 / 2) (ntkSpectralMeasureTwo 1 X))) := by
  intro X _ _ hbad
  let μ₁ := multivariateStableMeasure (1 / 2) (ntkSpectralMeasureOne 1 X)
  let μ₂ := multivariateStableMeasure (1 / 2) (ntkSpectralMeasureTwo 1 X)
  let hentry : Continuous (fun A : Matrix (Fin 1) (Fin 1) ℝ ↦ A 0 0) :=
    (continuous_apply 0).comp (continuous_apply 0)
  let hcont_diff :
      Continuous (fun p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ ↦
        p.1 0 0 - p.2 0 0) :=
    (hentry.comp continuous_fst).sub (hentry.comp continuous_snd)
  let fcos : (Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun p ↦ Real.cos (p.1 0 0 - p.2 0 0))
      (Real.continuous_cos.comp hcont_diff) 1
      (fun p ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  let fsin : (Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun p ↦ Real.sin (p.1 0 0 - p.2 0 0))
      (Real.continuous_sin.comp hcont_diff) 1
      (fun p ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  have htcos : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (∫ p, fcos p ∂(μ₁.prod μ₂))) := by
    have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto).mp hbad.tendsto fcos
    simp only [Measure.map_id] at ht
    refine ht.congr fun m ↦ ?_
    change ∫ p, fcos p ∂((canonicalInitMeasure 1 1 m).map
      (fun ω ↦ (rescaledNTKOne 1 m X ((canonicalInit (α := 1) (by norm_num) 1 m).W0 ω),
        rescaledNTKOne 1 m X ((canonicalInit (α := 1) (by norm_num) 1 m).W0 ω)))) = 1
    rw [integral_map (hbad.forall_aemeasurable m) fcos.continuous.aestronglyMeasurable]
    simp [fcos]
  have htsin : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (∫ p, fsin p ∂(μ₁.prod μ₂))) := by
    have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto).mp hbad.tendsto fsin
    simp only [Measure.map_id] at ht
    refine ht.congr fun m ↦ ?_
    change ∫ p, fsin p ∂((canonicalInitMeasure 1 1 m).map
      (fun ω ↦ (rescaledNTKOne 1 m X ((canonicalInit (α := 1) (by norm_num) 1 m).W0 ω),
        rescaledNTKOne 1 m X ((canonicalInit (α := 1) (by norm_num) 1 m).W0 ω)))) = 0
    rw [integral_map (hbad.forall_aemeasurable m) fsin.continuous.aestronglyMeasurable]
    simp [fsin]
  have hcos_eq : ∫ p, Real.cos (p.1 0 0 - p.2 0 0) ∂(μ₁.prod μ₂) = 1 := by
    change ∫ p, fcos p ∂(μ₁.prod μ₂) = 1
    exact tendsto_nhds_unique htcos tendsto_const_nhds
  have hsin_eq : ∫ p, Real.sin (p.1 0 0 - p.2 0 0) ∂(μ₁.prod μ₂) = 0 := by
    change ∫ p, fsin p ∂(μ₁.prod μ₂) = 0
    exact tendsto_nhds_unique htsin tendsto_const_nhds
  let g₁ : Matrix (Fin 1) (Fin 1) ℝ → ℂ :=
    fun A ↦ Complex.exp ((⟪A, (1 : Matrix (Fin 1) (Fin 1) ℝ)⟫_ℝ : ℂ) * Complex.I)
  let g₂ : Matrix (Fin 1) (Fin 1) ℝ → ℂ :=
    fun B ↦ Complex.exp ((⟪B, -(1 : Matrix (Fin 1) (Fin 1) ℝ)⟫_ℝ : ℂ) * Complex.I)
  have hprod_int : ∫ p, g₁ p.1 * g₂ p.2 ∂(μ₁.prod μ₂) = charFun μ₁ 1 * charFun μ₂ (-1) := by
    rw [MeasureTheory.integral_prod_mul (f := g₁) (g := g₂)]
    simp only [g₁, g₂, ← charFun_apply]
  have hpw : (fun p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ ↦ g₁ p.1 * g₂ p.2) =
      fun p ↦ ((Real.cos (p.1 0 0 - p.2 0 0) : ℝ) : ℂ) +
        ((Real.sin (p.1 0 0 - p.2 0 0) : ℝ) : ℂ) * Complex.I := by
    ext p
    have h1 : ⟪p.1, (1 : Matrix (Fin 1) (Fin 1) ℝ)⟫_ℝ = p.1 0 0 := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul]; simp
    have h2 : ⟪p.2, -(1 : Matrix (Fin 1) (Fin 1) ℝ)⟫_ℝ = -p.2 0 0 := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul]; simp
    dsimp only [g₁, g₂]
    rw [h1, h2, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← sub_eq_add_neg,
      Complex.exp_ofReal_mul_I]
  have hcos_c : Integrable
      (fun p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ ↦
        ((Real.cos (p.1 0 0 - p.2 0 0) : ℝ) : ℂ)) (μ₁.prod μ₂) := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun p ↦ ?_)
    · exact (Complex.continuous_ofReal.comp
        (Real.continuous_cos.comp hcont_diff)).aestronglyMeasurable
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  have hsin_c : Integrable
      (fun p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ ↦
        ((Real.sin (p.1 0 0 - p.2 0 0) : ℝ) : ℂ) * Complex.I) (μ₁.prod μ₂) := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun p ↦ ?_)
    · exact ((Complex.continuous_ofReal.comp
        (Real.continuous_sin.comp hcont_diff)).mul continuous_const).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_sin_le_one _
  have hchar_eq : (1 : ℂ) = charFun μ₁ 1 * charFun μ₂ (-1) := by
    have hc : ∫ p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ,
        ((Real.cos (p.1 0 0 - p.2 0 0) : ℝ) : ℂ) ∂(μ₁.prod μ₂) =
        ((∫ p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ,
          Real.cos (p.1 0 0 - p.2 0 0) ∂(μ₁.prod μ₂) : ℝ) : ℂ) := integral_ofReal
    have hs : ∫ p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ,
        ((Real.sin (p.1 0 0 - p.2 0 0) : ℝ) : ℂ) ∂(μ₁.prod μ₂) =
        ((∫ p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ,
          Real.sin (p.1 0 0 - p.2 0 0) ∂(μ₁.prod μ₂) : ℝ) : ℂ) := integral_ofReal
    rw [← hprod_int, hpw, integral_add hcos_c hsin_c, integral_mul_const, hc, hs,
      hcos_eq, hsin_eq]
    simp
  have hnorm_eq : (1 : ℝ) = ‖charFun μ₁ 1‖ * ‖charFun μ₂ (-1)‖ := by
    have h := congrArg norm hchar_eq
    simpa [norm_mul] using h
  have hα2 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 2 := by constructor <;> norm_num
  have hnorm2 : ‖charFun μ₂ (-1)‖ ≤ 1 := by
    rw [show charFun μ₂ (-1) = Complex.exp (multivariateStableExponent (1 / 2)
        (ntkSpectralMeasureTwo 1 X) (-1)) from
      charFun_multivariateStableMeasure hα2 (isAmbientSpectralMeasure_ntkSpectralMeasureTwo _ _)
        (-1),
      Complex.norm_exp, multivariateStableExponent_re hα2.1
        (isAmbientSpectralMeasure_ntkSpectralMeasureTwo _ _)]
    exact Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
  have hnorm1 : ‖charFun μ₁ 1‖ < 1 := by
    have hC1_pos : 0 < twoSidedStableTailConst 1 :=
      twoSidedStableTailConst_pos (by constructor <;> norm_num)
    have hC12_pos : 0 < twoSidedStableTailConst (1 / 2) :=
      twoSidedStableTailConst_pos (by constructor <;> norm_num)
    let ut : Fin 1 → Bool := fun _ ↦ true
    let uf : Fin 1 → Bool := fun _ ↦ false
    have hpat_t : ntkPatternOne X ut = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j
      simp [ntkPatternOne_apply, ut, X]
    have hpat_f : ntkPatternOne X uf = 0 := by
      ext i j; fin_cases i; fin_cases j
      simp [ntkPatternOne_apply, uf]
    have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {ut, uf} := by
      ext u
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hu : u 0
      · right; ext i; fin_cases i; simp [uf, hu]
      · left; ext i; fin_cases i; simp [ut, hu]
    have hne : ut ≠ uf := fun h ↦ by
      have := congrFun h 0; simp [ut, uf] at this
    have hprob : (canonicalFirstLayerLaw 1 1).real (activationRegion X ut) = 1 / 2 :=
      canonicalFirstLayerLaw_one_pos_region (by constructor <;> norm_num)
    have hΓ1 : ntkSpectralMeasureOne 1 X =
        ENNReal.ofReal ((twoSidedStableTailConst 1 / twoSidedStableTailConst (1 / 2)) * (1 / 2)) •
          Measure.dirac (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [ntkSpectralMeasureOne_def, huniv, Finset.sum_pair hne, hpat_t, hpat_f,
        one_fin_one_norm, Real.one_rpow, mul_one, hprob, unitDiracMat_zero, smul_zero, add_zero,
        unitDiracMat_of_ne_zero (one_ne_zero : (1 : Matrix (Fin 1) (Fin 1) ℝ) ≠ 0),
        one_fin_one_norm, inv_one, one_smul, smul_smul,
        ← ENNReal.ofReal_mul (div_nonneg hC1_pos.le hC12_pos.le)]
    rw [show charFun μ₁ 1 = Complex.exp (multivariateStableExponent (1 / 2)
        (ntkSpectralMeasureOne 1 X) 1) from
      charFun_multivariateStableMeasure hα2 (isAmbientSpectralMeasure_ntkSpectralMeasureOne _ _) 1,
      Complex.norm_exp, multivariateStableExponent_re hα2.1
        (isAmbientSpectralMeasure_ntkSpectralMeasureOne _ _), hΓ1, integral_smul_measure,
      ENNReal.toReal_ofReal (mul_nonneg (div_nonneg hC1_pos.le hC12_pos.le) (by norm_num)),
      integral_dirac, real_inner_self_eq_norm_sq, one_fin_one_norm,
      one_pow, abs_one, Real.one_rpow, smul_eq_mul, mul_one, Real.exp_lt_one_iff, neg_lt_zero]
    exact mul_pos (div_pos hC1_pos hC12_pos) (by norm_num)
  nlinarith [norm_nonneg (charFun μ₁ 1), norm_nonneg (charFun μ₂ (-1))]

/-! ### Erratum #3: Missing Linear-Independence Assumption in Theorem `th:grad_asy2` -/

/-- **Erratum #3**: at `d = 2, k = 2` with identical inputs
`x₀ = x₁ = e₀`, every realization of `rescaledNTK` has `minEigenvalue ≤ 0`, so
`λ_min(rescaledNTK) > lam` has probability `0` for every `lam > 0`. -/
theorem erratum3_th_grad_asy2_counterexample {α : ℝ} (hα : α ∈ Set.Ioo 0 2) (m : ℕ) :
    let X : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    (∀ ω, (posSemidef_rescaledNTK α m X
        ((canonicalInit ⟨hα.1, hα.2.le⟩ 2 m).W0 ω)).isHermitian.minEigenvalue ≤ 0) ∧
      ∀ lam : ℝ, 0 < lam →
        (canonicalInitMeasure α 2 m).real
          {ω | lam < (posSemidef_rescaledNTK α m X
            ((canonicalInit ⟨hα.1, hα.2.le⟩ 2 m).W0 ω)).isHermitian.minEigenvalue} = 0 := by
  intro X
  have hdet : ∀ W : NNWeights 2 m,
      (posSemidef_rescaledNTK α m X W).isHermitian.minEigenvalue ≤ 0 := by
    intro W
    let v : Fin 2 → ℝ := ![1, -1]
    have hconst : ∀ j j' : Fin 2, rescaledNTK α m X W j j' = rescaledNTK α m X W 0 0 := by
      intro j j'
      have hXj : X j = X 0 := rfl
      have hXj' : X j' = X 0 := rfl
      simp only [rescaledNTK_apply, rescaledNTKOne_apply, rescaledNTKTwo_apply, hXj, hXj']
    have hquad : v ⬝ᵥ (rescaledNTK α m X W *ᵥ v) = 0 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hconst, v, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    have hvv : v ⬝ᵥ v = 2 := by
      simp [dotProduct, Fin.sum_univ_two, v]
      norm_num
    have hle := (posSemidef_rescaledNTK α m X W).isHermitian.minEigenvalue_mul_dotProduct_le v
    rw [hquad, hvv] at hle
    linarith
  refine ⟨fun ω ↦ hdet ((canonicalInit ⟨hα.1, hα.2.le⟩ 2 m).W0 ω), fun lam hlam ↦ ?_⟩
  have hempty : {ω : canonicalInitSpace 2 m |
      lam < (posSemidef_rescaledNTK α m X
        ((canonicalInit ⟨hα.1, hα.2.le⟩ 2 m).W0 ω)).isHermitian.minEigenvalue} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact (hdet _).trans hlam.le
  rw [hempty, measureReal_empty]

/-! ### Erratum #4: Support Concentration of `\Gamma_2^\ast` in Lemma `eig2` -/

/-- The subspace of `k × k` real symmetric matrices `{M | Mᵀ = M}` under the Frobenius module
structure compatible with `Matrix.frobeniusInnerProductSpace`. -/
def symmetricMatrixSubmodule (k : ℕ) :
    @Submodule ℝ (Matrix (Fin k) (Fin k) ℝ) _ _
      (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := Fin k) (n := Fin k)
        ).toNormedSpace.toModule :=
  let _ : Module ℝ (Matrix (Fin k) (Fin k) ℝ) :=
    (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := Fin k) (n := Fin k)
      ).toNormedSpace.toModule
  { carrier := {M : Matrix (Fin k) (Fin k) ℝ | Mᵀ = M}
    zero_mem' := Matrix.transpose_zero
    add_mem' := fun {A B} hA hB ↦ by
      rw [Set.mem_ofPred_eq, Matrix.transpose_add, hA, hB]
    smul_mem' := fun c {A} hA ↦ by
      rw [Set.mem_ofPred_eq, frobeniusInnerProductSpace_smul_eq, Matrix.transpose_smul, hA] }

private def diagMatrixSubmoduleTwo :
    @Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) _ _
      (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := Fin 2) (n := Fin 2)
        ).toNormedSpace.toModule :=
  let _ : Module ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
    (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := Fin 2) (n := Fin 2)
      ).toNormedSpace.toModule
  { carrier := {M : Matrix (Fin 2) (Fin 2) ℝ | M 0 1 = 0 ∧ M 1 0 = 0}
    zero_mem' := ⟨rfl, rfl⟩
    add_mem' := fun {A B} hA hB ↦ ⟨by simp [hA.1, hB.1], by simp [hA.2, hB.2]⟩
    smul_mem' := fun c {A} hA ↦ by
      rw [Set.mem_ofPred_eq, frobeniusInnerProductSpace_smul_eq]
      exact ⟨by simp [hA.1], by simp [hA.2]⟩ }

private lemma diagMatrixSubmoduleTwo_le_symm :
    diagMatrixSubmoduleTwo ≤ symmetricMatrixSubmodule 2 := by
  intro M hM
  ext i j
  fin_cases i <;> fin_cases j <;> simp_all [diagMatrixSubmoduleTwo]

private lemma diagMatrixSubmoduleTwo_lt_symm :
    diagMatrixSubmoduleTwo < symmetricMatrixSubmodule 2 := by
  refine lt_of_le_of_ne diagMatrixSubmoduleTwo_le_symm fun h ↦ ?_
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  have hsymm : M ∈ symmetricMatrixSubmodule 2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hdiag : M ∈ diagMatrixSubmoduleTwo := h ▸ hsymm
  have : M 0 1 = 0 := hdiag.1
  norm_num [M] at this

private lemma diagMatrixSubmoduleTwo_ne_top :
    diagMatrixSubmoduleTwo ≠ ⊤ := by
  intro htop
  exact absurd (htop ▸ diagMatrixSubmoduleTwo_lt_symm) (not_lt_of_ge le_top)

private lemma isClosed_diagMatrixSubmoduleTwo :
    IsClosed (diagMatrixSubmoduleTwo : Set (Matrix (Fin 2) (Fin 2) ℝ)) := by
  have heq : (diagMatrixSubmoduleTwo : Set (Matrix (Fin 2) (Fin 2) ℝ)) =
      {M : Matrix (Fin 2) (Fin 2) ℝ | M 0 1 = 0} ∩
        {M : Matrix (Fin 2) (Fin 2) ℝ | M 1 0 = 0} := by
    ext M; rfl
  rw [heq]
  exact (isClosed_eq ((continuous_apply 1).comp (continuous_apply 0)) continuous_const).inter
    (isClosed_eq ((continuous_apply 0).comp (continuous_apply 1)) continuous_const)

private lemma ntkSpectralMeasureTwo_orthonormal_compl_diag_eq_zero {α : ℝ} :
    ntkSpectralMeasureTwo α (orthonormalInputs (le_refl 2))
        ((diagMatrixSubmoduleTwo : Set (Matrix (Fin 2) (Fin 2) ℝ))ᶜ) = 0 := by
  let X := orthonormalInputs (le_refl 2)
  have hmem_diag : ∀ {M : Matrix (Fin 2) (Fin 2) ℝ},
      M ∈ diagMatrixSubmoduleTwo →
      (unitDiracMat M) ((diagMatrixSubmoduleTwo : Set (Matrix (Fin 2) (Fin 2) ℝ))ᶜ) = 0 := by
    intro M hM
    by_cases hM0 : M = 0
    · simp [hM0]
    · rw [unitDiracMat_of_ne_zero hM0]
      have hsm : ‖M‖⁻¹ • M ∈ diagMatrixSubmoduleTwo := by
        rw [← frobeniusInnerProductSpace_smul_eq]
        exact diagMatrixSubmoduleTwo.smul_mem (‖M‖⁻¹) hM
      rw [Measure.dirac_apply' _ isClosed_diagMatrixSubmoduleTwo.measurableSet.compl,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hsm)]
  have hp0 : reluOuterMat X (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∈
      diagMatrixSubmoduleTwo := by
    simp [diagMatrixSubmoduleTwo, reluOuterMat_apply, X, EuclideanSpace.inner_single_right]
  have hn0 : reluOuterMat X (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∈
      diagMatrixSubmoduleTwo := by
    simp [diagMatrixSubmoduleTwo, reluOuterMat_apply, X, EuclideanSpace.inner_single_right]
  have hp1 : reluOuterMat X (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ∈
      diagMatrixSubmoduleTwo := by
    simp [diagMatrixSubmoduleTwo, reluOuterMat_apply, X, EuclideanSpace.inner_single_right]
  have hn1 : reluOuterMat X (-EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ∈
      diagMatrixSubmoduleTwo := by
    simp [diagMatrixSubmoduleTwo, reluOuterMat_apply, X, EuclideanSpace.inner_single_right]
  rw [ntkSpectralMeasureTwo_def]
  simp only [smul_apply, smul_eq_mul, Fin.sum_univ_two, add_apply]
  rw [hmem_diag hp0, hmem_diag hn0, hmem_diag hp1, hmem_diag hn1]
  simp

/-- **Erratum #4 (subspace failure on `symmetricMatrixSubmodule 2`)**: for `d = 2, k = 2` with
orthonormal inputs `X = orthonormalInputs (le_refl 2)` (so `LinearIndependent ℝ X` and
`∀ j, ‖X j‖ = 1`), `ntkSpectralMeasureTwo α X` concentrates on the 2-dimensional diagonal
submodule inside the 3-dimensional symmetric matrix subspace `symmetricMatrixSubmodule 2`, so the
restricted `(α / 2)`-stable law on `symmetricMatrixSubmodule 2` is not absolutely continuous with
respect to any additive Haar measure on `symmetricMatrixSubmodule 2`. -/
theorem erratum4_eig2_not_absolutelyContinuous {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (μS : Measure ↥(symmetricMatrixSubmodule 2)) [μS.IsAddHaarMeasure] :
    let X := orthonormalInputs (le_refl 2)
    LinearIndependent ℝ X ∧ (∀ j, ‖X j‖ = 1) ∧
      ¬ ((multivariateStableMeasure (α / 2) (ntkSpectralMeasureTwo α X)).comap
          (Subtype.val : ↥(symmetricMatrixSubmodule 2) → Matrix (Fin 2) (Fin 2) ℝ) ≪ μS) := by
  let _ : Module ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
    (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := Fin 2) (n := Fin 2)
      ).toNormedSpace.toModule
  let X := orthonormalInputs (le_refl 2)
  refine ⟨linearIndependent_orthonormalInputs (le_refl 2),
    norm_orthonormalInputs (le_refl 2), fun hac ↦ ?_⟩
  let S := symmetricMatrixSubmodule 2
  let Γ := ntkSpectralMeasureTwo α X
  have hΓ : IsAmbientSpectralMeasure Γ := isAmbientSpectralMeasure_ntkSpectralMeasureTwo α X
  have hα2 : α / 2 ∈ Set.Ioo 0 2 := ⟨half_pos hα.1, by linarith [hα.2]⟩
  have hΓ_diag : Γ ((diagMatrixSubmoduleTwo : Set (Matrix (Fin 2) (Fin 2) ℝ))ᶜ) = 0 :=
    ntkSpectralMeasureTwo_orthonormal_compl_diag_eq_zero
  have hΓ_S : Γ ((S : Set (Matrix (Fin 2) (Fin 2) ℝ))ᶜ) = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr diagMatrixSubmoduleTwo_le_symm) hΓ_diag
  have hS_closed : IsClosed (S : Set (Matrix (Fin 2) (Fin 2) ℝ)) := by
    have heq : (S : Set (Matrix (Fin 2) (Fin 2) ℝ)) =
        {M : Matrix (Fin 2) (Fin 2) ℝ | Mᵀ = M} := rfl
    rw [heq]
    exact isClosed_eq continuous_id.matrix_transpose continuous_id
  have hemb : MeasurableEmbedding (Subtype.val : ↥S → Matrix (Fin 2) (Fin 2) ℝ) :=
    MeasurableEmbedding.subtype_coe hS_closed.measurableSet
  let ΓS : Measure ↥S := Γ.comap Subtype.val
  have hΓS_map : ΓS.map Subtype.val = Γ := by
    rw [hemb.map_comap, Subtype.range_coe_subtype]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by convert hΓ_S))
  have hΓS_fin : IsFiniteMeasure ΓS := by
    refine ⟨?_⟩
    have hle : ΓS Set.univ ≤ Γ Set.univ := by
      rw [← hΓS_map, Measure.map_apply hemb.measurable MeasurableSet.univ, Set.preimage_univ]
    exact lt_of_le_of_lt hle hΓ.isFiniteMeasure.measure_univ_lt_top
  have hΓS_spec : IsAmbientSpectralMeasure ΓS := by
    refine isAmbientSpectralMeasure_iff.mpr ⟨hΓS_fin, ?_⟩
    have hpre : (Subtype.val : ↥S → Matrix (Fin 2) (Fin 2) ℝ) ⁻¹'
        (Metric.sphere (0 : Matrix (Fin 2) (Fin 2) ℝ) 1)ᶜ =
        (Metric.sphere (0 : ↥S) 1)ᶜ := by
      ext s
      simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_sphere, dist_zero_right]
      rfl
    have hsph : Γ (Metric.sphere (0 : Matrix (Fin 2) (Fin 2) ℝ) 1)ᶜ = 0 :=
      hΓ.measure_compl_sphere
    rw [← hΓS_map, Measure.map_apply hemb.measurable
      Metric.isClosed_sphere.measurableSet.compl, hpre] at hsph
    exact hsph
  have hcomap_eq :
      (multivariateStableMeasure (α / 2) Γ).comap
          (Subtype.val : ↥S → Matrix (Fin 2) (Fin 2) ℝ) =
        multivariateStableMeasure (α / 2) ΓS := by
    have _ := isProbabilityMeasure_comap_subtype_multivariateStableMeasure hα2 hΓ S hΓ_S
    refine eq_multivariateStableMeasure_of_charFun hα2 hΓS_spec fun v ↦ ?_
    rw [charFun_comap_subtype_multivariateStableMeasure hα2 hΓ S hΓ_S v]
    congr 1
    have hexp : multivariateStableExponent (α / 2) ΓS v =
        multivariateStableExponent (α / 2) Γ (v : Matrix (Fin 2) (Fin 2) ℝ) := by
      by_cases h1 : α / 2 = 1
      · simp only [multivariateStableExponent_def, h1, ↓reduceIte]
        congr 1
        have haesm : AEStronglyMeasurable
            (fun s : Matrix (Fin 2) (Fin 2) ℝ ↦
              ((|⟪(v : Matrix (Fin 2) (Fin 2) ℝ), s⟫_ℝ| : ℝ) : ℂ) *
                (1 + Complex.I * (2 / Real.pi : ℂ) *
                  (Real.sign ⟪(v : Matrix (Fin 2) (Fin 2) ℝ), s⟫_ℝ : ℂ) *
                  (Real.log |⟪(v : Matrix (Fin 2) (Fin 2) ℝ), s⟫_ℝ| : ℂ)))
            (ΓS.map Subtype.val) := by
          have hlog : Continuous (fun t : ℝ ↦ ((|t| : ℝ) : ℂ) *
              (1 + Complex.I * (2 / Real.pi : ℂ) * (Real.sign t : ℂ) * (Real.log |t| : ℂ))) := by
            have heq : (fun t : ℝ ↦ ((|t| : ℝ) : ℂ) *
                (1 + Complex.I * (2 / Real.pi : ℂ) * (Real.sign t : ℂ) * (Real.log |t| : ℂ))) =
                fun t : ℝ ↦ ((|t| : ℝ) : ℂ) +
                  Complex.I * ((2 / Real.pi : ℝ) : ℂ) * ((t * Real.log |t| : ℝ) : ℂ) := by
              ext t
              by_cases ht : t = 0
              · simp [ht]
              · have hsign : |t| * Real.sign t = t := by
                  rcases lt_or_gt_of_ne ht with h | h
                  · rw [abs_of_neg h, Real.sign_of_neg h]; ring
                  · rw [abs_of_pos h, Real.sign_of_pos h, mul_one]
                simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_mul]
                have hsc : ((|t| : ℝ) : ℂ) * (Real.sign t : ℂ) = (t : ℂ) := by
                  rw [← Complex.ofReal_mul, hsign]
                linear_combination (Complex.I * (2 / (Real.pi : ℂ)) * (Real.log |t| : ℂ)) * hsc
            rw [heq]
            have hml : Continuous (fun t : ℝ ↦ t * Real.log |t|) := by
              simpa only [Real.log_abs] using Real.continuous_mul_log
            exact (Complex.continuous_ofReal.comp continuous_abs).add
              (continuous_const.mul (Complex.continuous_ofReal.comp hml))
          exact (hlog.comp (continuous_const.inner continuous_id)).aestronglyMeasurable
        rw [← hΓS_map, integral_map hemb.measurable.aemeasurable haesm]
        rfl
      · simp only [multivariateStableExponent_def, h1, ↓reduceIte]
        congr 1
        have haesm : AEStronglyMeasurable
            (fun s : Matrix (Fin 2) (Fin 2) ℝ ↦
              ((|⟪(v : Matrix (Fin 2) (Fin 2) ℝ), s⟫_ℝ| ^ (α / 2) : ℝ) : ℂ) *
                (1 - Complex.I * (Real.sign ⟪(v : Matrix (Fin 2) (Fin 2) ℝ), s⟫_ℝ : ℂ) *
                  (Real.tan (Real.pi * (α / 2) / 2) : ℂ)))
            (ΓS.map Subtype.val) := by
          refine Measurable.aestronglyMeasurable ?_
          have hsign_meas : Measurable Real.sign := by
            have heq :
                Real.sign = fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0 := by
              ext r
              rcases lt_trichotomy r 0 with h | rfl | h
              · simp [h, Real.sign_of_neg h]
              · simp
              · simp [h, not_lt.mpr h.le, Real.sign_of_pos h]
            rw [heq]
            exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
              measurable_const
              (Measurable.ite (measurableSet_lt measurable_const measurable_id)
                measurable_const measurable_const)
          have hinn : Measurable (fun s : Matrix (Fin 2) (Fin 2) ℝ ↦
              ⟪(v : Matrix (Fin 2) (Fin 2) ℝ), s⟫_ℝ) :=
            (continuous_const.inner continuous_id).measurable
          exact ((Complex.continuous_ofReal.comp
              ((continuous_abs.rpow_const fun _ ↦ Or.inr (half_pos hα.1).le))).measurable.comp
              hinn).mul
            (measurable_const.sub ((measurable_const.mul
              ((Complex.measurable_ofReal.comp hsign_meas).comp hinn)).mul measurable_const))
        rw [← hΓS_map, integral_map hemb.measurable.aemeasurable haesm]
        rfl
    exact hexp.symm
  let VdiagS : Submodule ℝ ↥S := diagMatrixSubmoduleTwo.comap S.subtype
  have hVdiagS_ne_top : VdiagS ≠ ⊤ := by
    intro htop
    have hlt := diagMatrixSubmoduleTwo_lt_symm
    obtain ⟨M, hM_S, hM_not⟩ :
        ∃ M : Matrix (Fin 2) (Fin 2) ℝ, M ∈ S ∧ M ∉ diagMatrixSubmoduleTwo := by
      by_contra hall
      push Not at hall
      exact hlt.ne (le_antisymm diagMatrixSubmoduleTwo_le_symm fun M hM ↦ hall M hM)
    have hmem : (⟨M, hM_S⟩ : ↥S) ∈ VdiagS := htop ▸ Submodule.mem_top
    exact hM_not hmem
  have hΓS_diag : ΓS ((VdiagS : Set ↥S)ᶜ) = 0 := by
    rw [← hΓS_map, Measure.map_apply hemb.measurable] at hΓ_diag
    · have hsub : (VdiagS : Set ↥S)ᶜ ⊆
          (Subtype.val : ↥S → Matrix (Fin 2) (Fin 2) ℝ) ⁻¹'
            (diagMatrixSubmoduleTwo : Set (Matrix (Fin 2) (Fin 2) ℝ))ᶜ := by
        intro s hs
        simpa [VdiagS] using hs
      exact measure_mono_null hsub hΓ_diag
    · exact isClosed_diagMatrixSubmoduleTwo.measurableSet.compl
  rw [hcomap_eq] at hac
  exact @ProbabilityTheory.not_multivariateStableMeasure_absolutelyContinuous_of_ne_top
    ↥S _ _ _ _ _ (α / 2) hα2 ΓS hΓS_spec VdiagS hVdiagS_ne_top hΓS_diag μS ‹_› hac

/-- **Erratum #4 (ambient matrix-space failure)**: under the same orthonormal setup
(`d = 2, k = 2`), `multivariateStableMeasure (α / 2) (ntkSpectralMeasureTwo α X)` is not
absolutely continuous with respect to any additive Haar measure on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem erratum4_eig2_ambient_not_absolutelyContinuous {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (μE : Measure (Matrix (Fin 2) (Fin 2) ℝ)) [μE.IsAddHaarMeasure] :
    let X := orthonormalInputs (le_refl 2)
    LinearIndependent ℝ X ∧ (∀ j, ‖X j‖ = 1) ∧
      ¬ (multivariateStableMeasure (α / 2) (ntkSpectralMeasureTwo α X) ≪ μE) := by
  let X := orthonormalInputs (le_refl 2)
  refine ⟨linearIndependent_orthonormalInputs (le_refl 2),
    norm_orthonormalInputs (le_refl 2), ?_⟩
  have hα2 : α / 2 ∈ Set.Ioo 0 2 := ⟨half_pos hα.1, by linarith [hα.2]⟩
  exact @ProbabilityTheory.not_multivariateStableMeasure_absolutelyContinuous_of_ne_top
    (Matrix (Fin 2) (Fin 2) ℝ) Matrix.frobeniusNormedAddCommGroup
    Matrix.frobeniusInnerProductSpace instFiniteMatrixFrobenius inferInstance
    instBorelSpaceMatrixFrobenius (α / 2) hα2 _
    (isAmbientSpectralMeasure_ntkSpectralMeasureTwo α X) diagMatrixSubmoduleTwo
    diagMatrixSubmoduleTwo_ne_top ntkSpectralMeasureTwo_orthonormal_compl_diag_eq_zero μE ‹_›

/-! ### Erratum #5: Missing `m_n → ∞` Hypothesis in Theorem 6 (`th:clt`) -/

/-- **Erratum #5 (`\label{th:clt}`, line 1788)**: without the diverging row-length hypothesis
`Tendsto m atTop atTop`, both implications of Theorem 6 fail at constant row length `m_n = 1`:
1. An i.i.d. array with `m_n = 1` can satisfy `TendstoInDistribution` to `infDivMeasure c` while
   failing the truncated covariance convergence condition `(ii)`.
2. An i.i.d. array with `m_n = 1` can satisfy all three conditions `(i)–(iii)` while failing
   `TendstoInDistribution` to `infDivMeasure c`. -/
theorem erratum5_th_clt_missing_diverging_rowLength :
    (∃ (μs : ℕ → Measure (EuclideanSpace ℝ (Fin 1))) (_ : ∀ n, IsProbabilityMeasure (μs n))
        (ξ : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        (c : InfDivCharacteristics 1) (h : ℝ),
        0 < h ∧ c.levyMeasure {x | ‖x‖ = h} = 0 ∧
        (∀ n j, AEMeasurable (ξ n j) (μs n)) ∧
        (∀ n, iIndepFun (ξ n) (μs n)) ∧
        (∀ n j, (μs n).map (ξ n j) = μs n) ∧
        TendstoInDistribution (fun n ω ↦ ∑ j : Fin 1, ξ n j ω) atTop id μs
          (infDivMeasure c) ∧
        ¬ Tendsto (fun n ↦ ((1 : ℕ) : ℝ) • Matrix.of fun i j ↦
            ∫ x in {x | ‖x‖ < h}, x i * x j ∂(μs n)) atTop (𝓝 (modifiedCov c h))) ∧
    (∃ (μs : ℕ → Measure (EuclideanSpace ℝ (Fin 1))) (_ : ∀ n, IsProbabilityMeasure (μs n))
        (ξ : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        (c : InfDivCharacteristics 1) (h : ℝ),
        0 < h ∧ c.levyMeasure {x | ‖x‖ = h} = 0 ∧
        (∀ n j, AEMeasurable (ξ n j) (μs n)) ∧
        (∀ n, iIndepFun (ξ n) (μs n)) ∧
        (∀ n j, (μs n).map (ξ n j) = μs n) ∧
        TendstoVagueAwayFromZero (fun n ↦ ((1 : ℕ) : ℝ≥0∞) • μs n) c.levyMeasure ∧
        Tendsto (fun n ↦ ((1 : ℕ) : ℝ) • Matrix.of fun i j ↦
            ∫ x in {x | ‖x‖ < h}, x i * x j ∂(μs n)) atTop (𝓝 (modifiedCov c h)) ∧
        Tendsto (fun n ↦ ((1 : ℕ) : ℝ) • ∫ x in {x | ‖x‖ < h}, x ∂(μs n)) atTop
          (𝓝 (modifiedDrift c h)) ∧
        ¬ TendstoInDistribution (fun n ω ↦ ∑ j : Fin 1, ξ n j ω) atTop id μs
            (infDivMeasure c)) := by
  obtain ⟨⟨μ₁, hμ₁, c₁, h₁, hh₁, hcont₁, hconv₁, hncov₁⟩,
      ⟨μ₂, hμ₂, c₂, h₂, hh₂, hcont₂, hvag₂, hcov₂, hdr₂, hnconv₂⟩⟩ :=
    ProbabilityTheory.not_tendsto_iid_array_infDivMeasure_of_const_rowLength
  let ξ : ∀ n : ℕ, Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ x ↦ x
  have hconv_eq : ∀ (μs : ℕ → Measure (EuclideanSpace ℝ (Fin 1)))
      [∀ n, IsProbabilityMeasure (μs n)] (c : InfDivCharacteristics 1),
      (∀ n, (μs n).map (fun ω ↦ ∑ j : Fin 1, ξ n j ω) = (μs n).convolutionPower 1) := by
    intro μs _ c n
    simp [ξ]
  have hξ_sum_meas : ∀ (μs : ℕ → Measure (EuclideanSpace ℝ (Fin 1))) (n : ℕ),
      AEMeasurable (fun ω ↦ ∑ j : Fin 1, ξ n j ω) (μs n) := fun μs n ↦
    (Finset.measurable_sum _ fun _ _ ↦ measurable_id).aemeasurable
  refine ⟨⟨μ₁, hμ₁, ξ, c₁, h₁, hh₁, hcont₁, fun _ _ ↦ aemeasurable_id,
      fun _ ↦ ProbabilityTheory.iIndepFun.of_subsingleton,
      fun n _ ↦ Measure.map_id, ⟨hξ_sum_meas μ₁, aemeasurable_id, ?_⟩, hncov₁⟩,
    ⟨μ₂, hμ₂, ξ, c₂, h₂, hh₂, hcont₂, fun _ _ ↦ aemeasurable_id,
      fun _ ↦ ProbabilityTheory.iIndepFun.of_subsingleton,
      fun n _ ↦ Measure.map_id, hvag₂, hcov₂, hdr₂, fun hbad ↦ hnconv₂ ?_⟩⟩
  · have hlim : (⟨(infDivMeasure c₁).map id,
        (Measure.isProbabilityMeasure_map_iff aemeasurable_id).mpr inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) =
        (infDivMeasure c₁).toProbabilityMeasure :=
      Subtype.ext Measure.map_id
    rw [hlim]
    exact hconv₁.congr fun n ↦ Subtype.ext (hconv_eq μ₁ c₁ n).symm
  · have hlim : (⟨(infDivMeasure c₂).map id,
        (Measure.isProbabilityMeasure_map_iff aemeasurable_id).mpr inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) =
        (infDivMeasure c₂).toProbabilityMeasure :=
      Subtype.ext Measure.map_id
    have ht := hbad.tendsto
    rw [hlim] at ht
    exact ht.congr fun n ↦ Subtype.ext (hconv_eq μ₂ c₂ n)

end Papers.arxiv_2206_08065
