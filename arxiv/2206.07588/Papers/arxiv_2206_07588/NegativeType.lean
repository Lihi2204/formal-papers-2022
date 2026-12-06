module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johanna Ziegel, David Ginsbourger, Lutz
   Dümbgen, "Characteristic kernels on Hilbert spaces, Banach spaces, and on sets of measures",
   arXiv:2206.07588 (v1), https://arxiv.org/abs/2206.07588. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07588.Basic

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Metric Spaces of Negative Type and Strong Negative Type

This module formalizes the second half of Section 4.1 (Theorem 4.2) of
Ziegel, Ginsbourger, and Dümbgen (arXiv:2206.07588v1):

- **Metrics of negative type**: `IsNegativeTypeMetric` and Berg–Christensen–Ressel Lemma 3.2.1
  (`distanceKernel_posSemidef`), showing that
  $k_{z_0}(x, y) = \rho(x, z_0) + \rho(y, z_0) - \rho(x, y)$ is positive semidefinite for any
  anchor $z_0 \in X$.
- **Metric spaces of strong negative type and characteristic radial Laplace kernels**:
  `IntegrableMetricMeasures`, `IsStrongNegativeTypeMetric`,
  `strongNegativeTypeKernel_posSemidef`, and `strongNegativeTypeKernel_isCharacteristic`, proving
  that $k(x, y) = \varphi(\rho(x, y))$ is characteristic on $(X, \rho)$ whenever $(X, \rho)$ is a
  separable Borel metric space of strong negative type and $\varphi \in \Phi_\infty^+$.
-/

public section

open MeasureTheory Set Filter
open scoped ComplexOrder ENNReal NNReal Topology

namespace Papers.arxiv_2206_07588

/-! ### Metric spaces of negative type and strong negative type -/

/-- A metric space $(X, \rho)$ is of **negative type** (Berg–Christensen–Ressel Definition 3.1.1)
if $\rho$ is conditionally negative definite. -/
@[expose, nolint defsWithUnderscore]
def IsNegativeTypeMetric (X : Type*) [MetricSpace X] : Prop :=
  TauCeti.IsConditionallyNegDef (dist : X → X → ℝ)

section DistanceKernel

variable {X : Type*} [MetricSpace X]

/-- Distance kernel $k_{z_0}(x, y) = \rho(x, z_0) + \rho(y, z_0) - \rho(x, y)$ anchored at
$z_0 \in X$. -/
@[expose, nolint defsWithUnderscore]
def distanceKernel (z₀ x y : X) : ℝ :=
  dist x z₀ + dist y z₀ - dist x y

theorem distanceKernel_nonneg (z₀ x y : X) : 0 ≤ distanceKernel z₀ x y := by
  unfold distanceKernel
  linarith [dist_triangle_right x y z₀]

/-- Berg–Christensen–Ressel Lemma 3.2.1: if $(X, \rho)$ is a metric space of negative type and
$z_0 \in X$, then $k_{z_0}(x, y) = \rho(x, z_0) + \rho(y, z_0) - \rho(x, y)$ is positive
semidefinite on $X$. -/
theorem distanceKernel_posSemidef (hX : IsNegativeTypeMetric X) (z₀ : X) :
    Matrix.PosSemidef (distanceKernel z₀) := by
  refine TauCeti.posSemidef_iff_finite_sum.mpr ⟨fun x y ↦ ?_, fun {ι : Type} _ x c ↦ ?_⟩
  · simp [distanceKernel, dist_comm, add_comm]
  · let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let n : ℕ := Fintype.card ι
    let x' : Fin (n + 1) → X := Fin.cons z₀ (x ∘ e.symm)
    let c' : Fin (n + 1) → ℝ := Fin.cons (-∑ i : Fin n, c (e.symm i)) (c ∘ e.symm)
    have hsum_c' : ∑ k : Fin (n + 1), c' k = 0 := by
      simp [c', Fin.sum_univ_succ]
    have hcnd := (TauCeti.isConditionallyNegDef_iff.mp hX).2 (n + 1) x' c' hsum_c'
    have hexpand : (∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
        c' k * c' l * dist (x' k) (x' l)) =
        -∑ i : Fin n, ∑ j : Fin n,
          c (e.symm i) * c (e.symm j) * distanceKernel z₀ (x (e.symm i)) (x (e.symm j)) := by
      rw [Fin.sum_univ_succ]
      simp_rw [Fin.sum_univ_succ]
      simp only [x', c', Fin.cons_zero, Fin.cons_succ, Function.comp_apply, dist_self,
        mul_zero, zero_add]
      have hsymm : ∀ j : Fin n, dist (x (e.symm j)) z₀ = dist z₀ (x (e.symm j)) :=
        fun j ↦ dist_comm _ _
      simp_rw [hsymm]
      simp only [distanceKernel, dist_comm _ z₀, sub_eq_add_neg, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul, neg_mul, mul_neg]
      have hswap : (∑ i : Fin n, ∑ j : Fin n,
          c (e.symm j) * c (e.symm i) * dist z₀ (x (e.symm i))) =
          ∑ i : Fin n, ∑ j : Fin n,
            c (e.symm i) * c (e.symm j) * dist z₀ (x (e.symm j)) := Finset.sum_comm
      rw [hswap]
      simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexpand] at hcnd
    simp only [star_trivial]
    have hreindex : (∑ i : ι, ∑ j : ι, c i * distanceKernel z₀ (x i) (x j) * c j) =
        ∑ i : Fin n, ∑ j : Fin n,
          c (e.symm i) * c (e.symm j) * distanceKernel z₀ (x (e.symm i)) (x (e.symm j)) := by
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hreindex]
    linarith

/-- Positive semidefiniteness of $k(x, y) = \varphi(\rho(x, y))$ for any metric space of negative
type and $\varphi \in \Phi_\infty$. -/
theorem strongNegativeTypeKernel_posSemidef (hX : IsNegativeTypeMetric X)
    {φ : ℝ → ℝ} (hφ : IsLaplaceKernelProfile φ) :
    Matrix.PosSemidef (fun x y : X ↦ φ (dist x y)) := by
  rcases hφ with ⟨ν, hfin, heq⟩
  refine TauCeti.posSemidef_iff_finite_sum.mpr ⟨fun x y ↦ ?_, fun {ι : Type} _ v c ↦ ?_⟩
  · simp only [star_trivial, dist_comm]
  · simp only [star_trivial]
    have hexp_int (x y : X) :
        Integrable (fun θ : ℝ≥0 ↦ Real.exp (-(θ : ℝ) * dist x y)) ν :=
      Integrable.of_bound
        (by fun_prop :
          Continuous (fun θ : ℝ≥0 ↦ Real.exp (-(θ : ℝ) * dist x y))).aestronglyMeasurable
        1 (ae_of_all _ fun θ ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr
            (by nlinarith [θ.coe_nonneg, dist_nonneg (x := x) (y := y)]))
    have hterm_int (i j : ι) :
        Integrable (fun θ : ℝ≥0 ↦ c i * Real.exp (-(θ : ℝ) * dist (v i) (v j)) * c j) ν := by
      have h := (hexp_int (v i) (v j)).const_mul (c i * c j)
      simpa [mul_assoc, mul_left_comm, mul_comm] using h
    have hsum_int {α : Type} (s : Finset α) (f : α → ℝ≥0 → ℝ)
        (hf : ∀ a ∈ s, Integrable (f a) ν) :
        Integrable (fun θ ↦ ∑ a ∈ s, f a θ) ν ∧
          (∑ a ∈ s, ∫ θ, f a θ ∂ν) = ∫ θ, ∑ a ∈ s, f a θ ∂ν := by
      classical
      induction s using Finset.induction_on with
      | empty => exact ⟨integrable_zero _ _ _, by simp⟩
      | insert a s ha ih =>
        have hfs : ∀ b ∈ s, Integrable (f b) ν := fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
        have hfa := hf a (Finset.mem_insert_self a s)
        have hih := ih hfs
        simp_rw [Finset.sum_insert ha]
        exact ⟨hfa.add hih.1, by rw [hih.2, integral_add hfa hih.1]⟩
    have hrewrite :
        (∑ i : ι, ∑ j : ι, c i * φ (dist (v i) (v j)) * c j) =
          ∫ θ : ℝ≥0,
            (∑ i : ι, ∑ j : ι, c i * Real.exp (-(θ : ℝ) * dist (v i) (v j)) * c j) ∂ν := by
      have h1 : (∑ i : ι, ∑ j : ι, c i * φ (dist (v i) (v j)) * c j) =
          ∑ i : ι, ∑ j : ι,
            ∫ θ : ℝ≥0, c i * Real.exp (-(θ : ℝ) * dist (v i) (v j)) * c j ∂ν := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [heq (dist (v i) (v j)) dist_nonneg, TauCeti.laplaceTransform_apply]
        have hcm := (integral_const_mul (c i * c j)
          (fun θ : ℝ≥0 ↦ Real.exp (-((θ : ℝ) * dist (v i) (v j)))) (μ := ν)).symm
        calc c i * (∫ x : ℝ≥0, Real.exp (-(dist (v i) (v j) * ↑x)) ∂ν) * c j
          _ = (c i * c j) * ∫ x : ℝ≥0, Real.exp (-((x : ℝ) * dist (v i) (v j))) ∂ν := by
            simp_rw [mul_comm (dist (v i) (v j)) _]; ring
          _ = ∫ θ : ℝ≥0, (c i * c j) * Real.exp (-((θ : ℝ) * dist (v i) (v j))) ∂ν := hcm
          _ = ∫ θ : ℝ≥0, c i * Real.exp (-(θ : ℝ) * dist (v i) (v j)) * c j ∂ν := by
            refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
            dsimp only
            rw [neg_mul]
            ring
      rw [h1]
      have h_inner (i : ι) :
          (∑ j : ι, ∫ θ : ℝ≥0, c i * Real.exp (-(θ : ℝ) * dist (v i) (v j)) * c j ∂ν) =
            ∫ θ : ℝ≥0, ∑ j : ι, c i * Real.exp (-(θ : ℝ) * dist (v i) (v j)) * c j ∂ν :=
        (hsum_int Finset.univ _ fun j _ ↦ hterm_int i j).2
      simp_rw [h_inner]
      exact (hsum_int Finset.univ _ fun i _ ↦
        (hsum_int Finset.univ _ fun j _ ↦ hterm_int i j).1).2
    rw [hrewrite]
    refine integral_nonneg fun θ ↦ ?_
    have hpsd_θ : Matrix.PosSemidef (fun x y : X ↦ Real.exp (-(θ : ℝ) * dist x y)) := by
      have h := (TauCeti.isConditionallyNegDef_iff_posSemidef_real_exp_nonneg.mp hX)
        (θ : ℝ) θ.coe_nonneg
      simpa [neg_mul] using h
    simpa [star_trivial] using (TauCeti.posSemidef_iff_finite_sum.mp hpsd_θ).2 v c

end DistanceKernel

/-- $\mathcal{M}_\rho(X)$: finite signed measures $\mu$ with
$\int_X \rho(x, z_0)\,d|\mu|(x) < \infty$ for some $z_0 \in X$. -/
@[expose, nolint defsWithUnderscore]
def IntegrableMetricMeasures {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : SignedMeasure X) : Prop :=
  ∃ z₀ : X, Integrable (fun x : X ↦ dist x z₀) (totalVarMeasure μ)

/-- A metric space $(X, \rho)$ is of **strong negative type** (Lyons 2013, Section 3) if it is of
negative type and $\int_X \int_X \rho(x, y)\,d\mu(x)\,d\mu(y) = 0$ implies $\mu = 0$ for all
$\mu \in \mathcal{M}_0(X) \cap \mathcal{M}_\rho(X)$. -/
@[expose, nolint defsWithUnderscore]
def IsStrongNegativeTypeMetric (X : Type*) [MetricSpace X] [MeasurableSpace X] : Prop :=
  IsNegativeTypeMetric X ∧
    ∀ μ : SignedMeasure X, isZeroTotalMass μ → IntegrableMetricMeasures μ →
      signedDoubleIntegral μ dist = 0 → μ = 0

section StrongNegativeType

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

private lemma posSemidef_mul_of_posSemidef {Y : Type*} {K₁ K₂ : Y → Y → ℝ}
    (h₁ : Matrix.PosSemidef K₁) (h₂ : Matrix.PosSemidef K₂) :
    Matrix.PosSemidef (fun x y : Y ↦ K₁ x y * K₂ x y) := by
  refine TauCeti.posSemidef_iff_finite_sum.mpr ⟨fun x y ↦ ?_, fun {ι : Type} _ v c ↦ ?_⟩
  · simp only [star_trivial]
    have hs₁ : K₁ x y = K₁ y x := by simpa using h₁.isHermitian.apply y x
    have hs₂ : K₂ x y = K₂ y x := by simpa using h₂.isHermitian.apply y x
    rw [hs₁, hs₂]
  · simp only [star_trivial]
    have hM₁ : (Matrix.of fun i j : ι ↦ K₁ (v i) (v j)).PosSemidef := h₁.submatrix v
    have hM₂ : (Matrix.of fun i j : ι ↦ K₂ (v i) (v j)).PosSemidef := h₂.submatrix v
    have hhad := hM₁.hadamard hM₂
    have hquad := (TauCeti.posSemidef_iff_finite_sum.mp hhad).2 id c
    simpa [Matrix.hadamard_apply, mul_assoc, mul_left_comm, mul_comm] using hquad

private lemma posSemidef_rpow_of_posSemidef {Y : Type*} {K : Y → Y → ℝ}
    (hK : Matrix.PosSemidef K) : ∀ ℓ : ℕ, Matrix.PosSemidef (fun x y : Y ↦ K x y ^ ℓ)
  | 0 => by
    refine TauCeti.posSemidef_iff_finite_sum.mpr ⟨fun _ _ ↦ by simp, fun {ι : Type} _ _ c ↦ ?_⟩
    simp only [pow_zero, mul_one, star_trivial]
    have hsum : (∑ i : ι, ∑ j : ι, c i * c j) = (∑ i : ι, c i) ^ 2 := by
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    rw [hsum]
    exact sq_nonneg _
  | ℓ + 1 => by
    have hih := posSemidef_rpow_of_posSemidef hK ℓ
    simpa [pow_succ] using posSemidef_mul_of_posSemidef hih hK

private lemma integrable_kolmogorovFeature_of_cont_sqrt_diag [OpensMeasurableSpace X]
    [TopologicalSpace.SeparableSpace X]
    {K : X → X → ℝ} (hK : Matrix.PosSemidef K) (hKc : Continuous (Function.uncurry K))
    {ν : Measure X}
    (hdiag : Integrable (fun x : X ↦ Real.sqrt (K x x)) ν) :
    Integrable hK.kolmogorovFeature ν := by
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  refine Integrable.mono' hdiag (hK.continuous_kolmogorovFeature hKc).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have hsq : ‖hK.kolmogorovFeature x‖ ^ 2 = K x x := by simp
  calc ‖hK.kolmogorovFeature x‖
    _ = Real.sqrt (‖hK.kolmogorovFeature x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (K x x) := by rw [hsq]
    _ ≤ Real.sqrt (K x x) := le_rfl

private lemma integrable_kolmogorovFeature_of_cont_bound [OpensMeasurableSpace X]
    [TopologicalSpace.SeparableSpace X]
    {K : X → X → ℝ} (hK : Matrix.PosSemidef K) (hKc : Continuous (Function.uncurry K))
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ x : X, K x x ≤ C ^ 2)
    (ν : Measure X) [IsFiniteMeasure ν] :
    Integrable hK.kolmogorovFeature ν := by
  refine integrable_kolmogorovFeature_of_cont_sqrt_diag hK hKc ?_
  have hcont_diag : Continuous (fun x : X ↦ Real.sqrt (K x x)) :=
    Real.continuous_sqrt.comp (hKc.comp (continuous_id.prodMk continuous_id))
  refine Integrable.of_bound hcont_diag.aestronglyMeasurable C (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (Real.sqrt_le_sqrt (hbdd x)).trans_eq (Real.sqrt_sq hC)

private lemma laplaceMetricKernel_isCharacteristic [Nonempty X] [OpensMeasurableSpace X]
    [TopologicalSpace.SeparableSpace X]
    (hX : IsStrongNegativeTypeMetric X) {t : ℝ} (ht : 0 < t) :
    IsCharacteristicKernel (show Matrix.PosSemidef (fun x y : X ↦ Real.exp (-t * dist x y)) by
      have h := (TauCeti.isConditionallyNegDef_iff_posSemidef_real_exp_nonneg.mp hX.1) t ht.le
      simpa [neg_mul] using h) := by
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have hk_psd : Matrix.PosSemidef (fun x y : X ↦ Real.exp (-t * dist x y)) := by
    have h := (TauCeti.isConditionallyNegDef_iff_posSemidef_real_exp_nonneg.mp hX.1) t ht.le
    simpa [neg_mul] using h
  have hk_cont : Continuous (Function.uncurry fun x y : X ↦ Real.exp (-t * dist x y)) := by
    unfold Function.uncurry
    fun_prop
  have hfeat_int : ∀ (m : Measure X) [IsFiniteMeasure m], Integrable hk_psd.kolmogorovFeature m :=
    fun m _ ↦ integrable_kolmogorovFeature_of_cont_bound hk_psd hk_cont zero_le_one
      (fun x ↦ by simp) m
  rw [isCharacteristicKernel_iff_ispd_zeroMass hk_psd hk_cont.measurable zero_le_one
    (fun x y ↦ by
      rw [abs_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [dist_nonneg (x := x) (y := y)]))
    (fun m _ ↦ hfeat_int m)]
  intro μ hμ_zero hμ_ne
  have hInt : Integrable hk_psd.kolmogorovFeature (totalVarMeasure μ) :=
    hfeat_int (totalVarMeasure μ)
  rw [← norm_signedKernelMeanEmbedding_sq hk_psd hInt]
  refine sq_pos_of_ne_zero fun hnorm0 ↦ hμ_ne ?_
  have hdouble0 : signedDoubleIntegral μ (fun x y : X ↦ Real.exp (-t * dist x y)) = 0 := by
    rw [← norm_signedKernelMeanEmbedding_sq hk_psd hInt, hnorm0]
    simp
  let z₀ : X := Classical.arbitrary X
  let K : X → X → ℝ := fun x y ↦ t * distanceKernel z₀ x y
  have hK_nonneg : ∀ x y : X, 0 ≤ K x y := fun x y ↦
    mul_nonneg ht.le (distanceKernel_nonneg z₀ x y)
  have hK_le : ∀ x y : X, K x y ≤ t * dist x z₀ + t * dist y z₀ := by
    intro x y
    dsimp only [K, distanceKernel]
    nlinarith [dist_nonneg (x := x) (y := y)]
  have hK_cont : Continuous (Function.uncurry K) := by
    unfold K distanceKernel Function.uncurry
    fun_prop
  have hK_psd : Matrix.PosSemidef K := by
    have h := (distanceKernel_posSemidef hX.1 z₀).smul ht.le
    convert h using 2
  let w : X → ℝ := fun x ↦ Real.exp (-t * dist x z₀)
  have hw_meas : Measurable w := by fun_prop
  have hw_ofReal_meas : Measurable (fun x : X ↦ ENNReal.ofReal (w x)) :=
    ENNReal.measurable_ofReal.comp hw_meas
  have hw_pos : ∀ x : X, 0 < w x := fun x ↦ Real.exp_pos _
  have hw_le_one : ∀ x : X, w x ≤ 1 := fun x ↦
    Real.exp_le_one_iff.mpr (by nlinarith [dist_nonneg (x := x) (y := z₀)])
  let Ptilde : Measure X := (posPart μ).withDensity (fun x ↦ ENNReal.ofReal (w x))
  let Qtilde : Measure X := (negPart μ).withDensity (fun x ↦ ENNReal.ofReal (w x))
  have hfin_Ptilde : IsFiniteMeasure Ptilde := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    calc ∫⁻ x, ENNReal.ofReal (w x) ∂posPart μ
      _ ≤ ∫⁻ _, 1 ∂posPart μ := lintegral_mono fun x ↦ ENNReal.ofReal_le_one.mpr (hw_le_one x)
      _ = posPart μ Set.univ := by simp
      _ < ⊤ := measure_lt_top (posPart μ) Set.univ
  have hfin_Qtilde : IsFiniteMeasure Qtilde := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    calc ∫⁻ x, ENNReal.ofReal (w x) ∂negPart μ
      _ ≤ ∫⁻ _, 1 ∂negPart μ := lintegral_mono fun x ↦ ENNReal.ofReal_le_one.mpr (hw_le_one x)
      _ = negPart μ Set.univ := by simp
      _ < ⊤ := measure_lt_top (negPart μ) Set.univ
  let μtilde : SignedMeasure X := signedDiff Ptilde Qtilde
  have h_exp_int (m : Measure X) [IsFiniteMeasure m] :
      Integrable (fun x : X ↦ Real.exp (t * dist x z₀))
        (m.withDensity (fun x ↦ ENNReal.ofReal (w x))) := by
    rw [integrable_withDensity_iff hw_ofReal_meas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have heq : (fun x : X ↦ Real.exp (t * dist x z₀) * (ENNReal.ofReal (w x)).toReal) = 1 := by
      ext x
      rw [ENNReal.toReal_ofReal (hw_pos x).le]
      dsimp only [w, Pi.one_apply]
      rw [← Real.exp_add]
      simp
    rw [heq]
    exact integrable_const 1
  have h_exp_Ptilde : Integrable (fun x : X ↦ Real.exp (t * dist x z₀)) Ptilde :=
    h_exp_int (posPart μ)
  have h_exp_Qtilde : Integrable (fun x : X ↦ Real.exp (t * dist x z₀)) Qtilde :=
    h_exp_int (negPart μ)
  have h_dist_Ptilde : Integrable (fun x : X ↦ dist x z₀) Ptilde := by
    refine Integrable.mono' (h_exp_Ptilde.const_mul t⁻¹) (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg dist_nonneg]
    have hle := Real.add_one_le_exp (t * dist x z₀)
    have hmul : t * dist x z₀ ≤ Real.exp (t * dist x z₀) := by linarith
    calc dist x z₀
      _ = t⁻¹ * (t * dist x z₀) := by rw [inv_mul_cancel_left₀ ht.ne']
      _ ≤ t⁻¹ * Real.exp (t * dist x z₀) := by gcongr
  have h_dist_Qtilde : Integrable (fun x : X ↦ dist x z₀) Qtilde := by
    refine Integrable.mono' (h_exp_Qtilde.const_mul t⁻¹) (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg dist_nonneg]
    have hle := Real.add_one_le_exp (t * dist x z₀)
    have hmul : t * dist x z₀ ≤ Real.exp (t * dist x z₀) := by linarith
    calc dist x z₀
      _ = t⁻¹ * (t * dist x z₀) := by rw [inv_mul_cancel_left₀ ht.ne']
      _ ≤ t⁻¹ * Real.exp (t * dist x z₀) := by gcongr
  have h_pow_int (ℓ : ℕ) (m₁ m₂ : Measure X) [IsFiniteMeasure m₁] [IsFiniteMeasure m₂]
      (hm₁ : Integrable (fun x : X ↦ Real.exp (t * dist x z₀)) m₁)
      (hm₂ : Integrable (fun y : X ↦ Real.exp (t * dist y z₀)) m₂) :
      Integrable (Function.uncurry fun x y : X ↦ (ℓ.factorial : ℝ)⁻¹ * K x y ^ ℓ)
        (m₁.prod m₂) := by
    refine Integrable.mono'
      ((hm₁.mul_prod hm₂).const_mul 1) (by fun_prop) (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.uncurry]
    rw [one_mul, Real.norm_of_nonneg (mul_nonneg (by positivity) (pow_nonneg (hK_nonneg _ _) _))]
    calc (ℓ.factorial : ℝ)⁻¹ * K p.1 p.2 ^ ℓ
      _ = K p.1 p.2 ^ ℓ / (ℓ.factorial : ℝ) := by ring
      _ ≤ Real.exp (K p.1 p.2) := Real.pow_div_factorial_le_exp _ (hK_nonneg _ _) ℓ
      _ ≤ Real.exp (t * dist p.1 z₀ + t * dist p.2 z₀) := Real.exp_le_exp.mpr (hK_le _ _)
      _ = Real.exp (t * dist p.1 z₀) * Real.exp (t * dist p.2 z₀) := Real.exp_add _ _
  have h_exp_series (r : ℝ) :
      HasSum (fun ℓ : ℕ ↦ (ℓ.factorial : ℝ)⁻¹ * r ^ ℓ) (Real.exp r) := by
    have h := NormedSpace.expSeries_div_hasSum_exp r
    rw [← Real.exp_eq_exp_ℝ] at h
    convert h using 1
    ext ℓ
    ring
  have h_pair_sum (m₁ m₂ : Measure X) [IsFiniteMeasure m₁] [IsFiniteMeasure m₂]
      (hm₁ : Integrable (fun x : X ↦ Real.exp (t * dist x z₀)) m₁)
      (hm₂ : Integrable (fun y : X ↦ Real.exp (t * dist y z₀)) m₂) :
      HasSum (fun ℓ : ℕ ↦ (ℓ.factorial : ℝ)⁻¹ * (∫ x : X, ∫ y : X, K x y ^ ℓ ∂m₂ ∂m₁))
        (∫ x : X, ∫ y : X, Real.exp (K x y) ∂m₂ ∂m₁) := by
    have h_exp_prod :
        Integrable (Function.uncurry fun x y : X ↦ Real.exp (K x y)) (m₁.prod m₂) := by
      refine Integrable.mono' (hm₁.mul_prod hm₂) (by fun_prop) (ae_of_all _ fun p ↦ ?_)
      dsimp only [Function.uncurry]
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (hK_le _ _)
    have hprod_sum : HasSum
        (fun ℓ : ℕ ↦ ∫ p : X × X, (ℓ.factorial : ℝ)⁻¹ * K p.1 p.2 ^ ℓ ∂(m₁.prod m₂))
        (∫ p : X × X, Real.exp (K p.1 p.2) ∂(m₁.prod m₂)) := by
      refine hasSum_integral_of_dominated_convergence
        (fun ℓ : ℕ ↦ fun p : X × X ↦ (ℓ.factorial : ℝ)⁻¹ * K p.1 p.2 ^ ℓ)
        (fun ℓ ↦ (by fun_prop : Measurable fun p : X × X ↦
          (ℓ.factorial : ℝ)⁻¹ * K p.1 p.2 ^ ℓ).aestronglyMeasurable)
        (fun ℓ ↦ ae_of_all _ fun p ↦ le_of_eq (Real.norm_of_nonneg
          (mul_nonneg (by positivity) (pow_nonneg (hK_nonneg _ _) _))))
        (ae_of_all _ fun p ↦ (h_exp_series (K p.1 p.2)).summable)
        ?_
        (ae_of_all _ fun p ↦ h_exp_series (K p.1 p.2))
      refine h_exp_prod.congr (ae_of_all _ fun p ↦ ?_)
      dsimp only [Function.uncurry]
      exact ((h_exp_series (K p.1 p.2)).tsum_eq).symm
    have hprod_eq : (∫ p : X × X, Real.exp (K p.1 p.2) ∂(m₁.prod m₂)) =
        ∫ x : X, ∫ y : X, Real.exp (K x y) ∂m₂ ∂m₁ := by
      simpa [Function.uncurry] using
        integral_prod (Function.uncurry fun x y : X ↦ Real.exp (K x y)) h_exp_prod
    have hterm_eq (ℓ : ℕ) : (∫ p : X × X, (ℓ.factorial : ℝ)⁻¹ * K p.1 p.2 ^ ℓ ∂(m₁.prod m₂)) =
        (ℓ.factorial : ℝ)⁻¹ * ∫ x : X, ∫ y : X, K x y ^ ℓ ∂m₂ ∂m₁ := by
      simpa [Function.uncurry, integral_const_mul] using
        integral_prod (Function.uncurry fun x y : X ↦ (ℓ.factorial : ℝ)⁻¹ * K x y ^ ℓ)
          (h_pow_int ℓ m₁ m₂ hm₁ hm₂)
    simpa only [hterm_eq, hprod_eq] using hprod_sum
  have h_mu_exp_eq : signedDoubleIntegral μtilde (fun x y : X ↦ Real.exp (K x y)) = 0 := by
    have h_exp_pq : Integrable (Function.uncurry fun x y : X ↦ Real.exp (K x y))
        ((Ptilde + Qtilde).prod (Ptilde + Qtilde)) := by
      refine Integrable.mono' ((h_exp_Ptilde.add_measure h_exp_Qtilde).mul_prod
        (h_exp_Ptilde.add_measure h_exp_Qtilde)) (by fun_prop) (ae_of_all _ fun p ↦ ?_)
      dsimp only [Function.uncurry]
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (hK_le _ _)
    have h_exp_inner (x : X) :
        Integrable (fun y : X ↦ Real.exp (K x y)) (Ptilde + Qtilde) := by
      refine Integrable.mono'
        ((h_exp_Ptilde.add_measure h_exp_Qtilde).const_mul (Real.exp (t * dist x z₀)))
        (by fun_prop) (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (hK_le x y)
    rw [signedDoubleIntegral_signedDiff Ptilde Qtilde h_exp_pq h_exp_inner]
    have hrew (m₁ m₂ : Measure X) [IsFiniteMeasure m₁] [IsFiniteMeasure m₂] :
        (∫ x : X, ∫ y : X, Real.exp (K x y) ∂(m₂.withDensity (fun y ↦ ENNReal.ofReal (w y)))
          ∂(m₁.withDensity (fun x ↦ ENNReal.ofReal (w x)))) =
          ∫ x : X, ∫ y : X, Real.exp (-t * dist x y) ∂m₂ ∂m₁ := by
      rw [integral_withDensity_eq_integral_toReal_smul hw_ofReal_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [integral_withDensity_eq_integral_toReal_smul hw_ofReal_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hw_pos x).le, ENNReal.toReal_ofReal (hw_pos y).le, smul_eq_mul]
      dsimp only [w, K, distanceKernel]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    dsimp only [Ptilde, Qtilde]
    rw [hrew (posPart μ) (posPart μ), hrew (posPart μ) (negPart μ),
      hrew (negPart μ) (posPart μ), hrew (negPart μ) (negPart μ)]
    have hbd := signedDoubleIntegral_eq_four_integrals μ
      (k := fun x y : X ↦ Real.exp (-t * dist x y))
      (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun p ↦ by
        dsimp only [Function.uncurry]
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [dist_nonneg (x := p.1) (y := p.2)])))
    linarith [hdouble0, hbd]
  have h_series : HasSum
      (fun ℓ : ℕ ↦ (ℓ.factorial : ℝ)⁻¹ * signedDoubleIntegral μtilde (fun x y : X ↦ K x y ^ ℓ))
      0 := by
    have h1 := h_pair_sum Ptilde Ptilde h_exp_Ptilde h_exp_Ptilde
    have h2 := h_pair_sum Ptilde Qtilde h_exp_Ptilde h_exp_Qtilde
    have h3 := h_pair_sum Qtilde Ptilde h_exp_Qtilde h_exp_Ptilde
    have h4 := h_pair_sum Qtilde Qtilde h_exp_Qtilde h_exp_Qtilde
    have hcomb := ((h1.sub h2).sub (h3.sub h4))
    have h_exp_pq : Integrable (Function.uncurry fun x y : X ↦ Real.exp (K x y))
        ((Ptilde + Qtilde).prod (Ptilde + Qtilde)) := by
      refine Integrable.mono' ((h_exp_Ptilde.add_measure h_exp_Qtilde).mul_prod
        (h_exp_Ptilde.add_measure h_exp_Qtilde)) (by fun_prop) (ae_of_all _ fun p ↦ ?_)
      dsimp only [Function.uncurry]
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (hK_le _ _)
    have h_exp_inner (x : X) :
        Integrable (fun y : X ↦ Real.exp (K x y)) (Ptilde + Qtilde) := by
      refine Integrable.mono'
        ((h_exp_Ptilde.add_measure h_exp_Qtilde).const_mul (Real.exp (t * dist x z₀)))
        (by fun_prop) (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (hK_le x y)
    have hsum_val :
        (∫ x : X, ∫ y : X, Real.exp (K x y) ∂Ptilde ∂Ptilde) -
        (∫ x : X, ∫ y : X, Real.exp (K x y) ∂Qtilde ∂Ptilde) -
        ((∫ x : X, ∫ y : X, Real.exp (K x y) ∂Ptilde ∂Qtilde) -
         (∫ x : X, ∫ y : X, Real.exp (K x y) ∂Qtilde ∂Qtilde)) = 0 := by
      rw [← signedDoubleIntegral_signedDiff Ptilde Qtilde h_exp_pq h_exp_inner, h_mu_exp_eq]
    rw [hsum_val] at hcomb
    convert hcomb using 1
    ext ℓ
    have h_pow_pq : Integrable (Function.uncurry fun x y : X ↦ K x y ^ ℓ)
        ((Ptilde + Qtilde).prod (Ptilde + Qtilde)) := by
      have h := h_pow_int ℓ (Ptilde + Qtilde) (Ptilde + Qtilde)
        (h_exp_Ptilde.add_measure h_exp_Qtilde) (h_exp_Ptilde.add_measure h_exp_Qtilde)
      convert h.const_mul (ℓ.factorial : ℝ) using 1
      ext p
      dsimp only [Function.uncurry]
      field_simp
    have h_pow_inner (x : X) :
        Integrable (fun y : X ↦ K x y ^ ℓ) (Ptilde + Qtilde) := by
      refine Integrable.mono'
        ((h_exp_Ptilde.add_measure h_exp_Qtilde).const_mul
          ((ℓ.factorial : ℝ) * Real.exp (t * dist x z₀)))
        (by fun_prop) (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (pow_nonneg (hK_nonneg x y) ℓ)]
      have h1 := Real.pow_div_factorial_le_exp (K x y) (hK_nonneg x y) ℓ
      rw [div_le_iff₀ (by positivity)] at h1
      calc K x y ^ ℓ
        _ ≤ Real.exp (K x y) * (ℓ.factorial : ℝ) := h1
        _ ≤ Real.exp (t * dist x z₀ + t * dist y z₀) * (ℓ.factorial : ℝ) := by
          gcongr
          exact hK_le x y
        _ = (ℓ.factorial : ℝ) * Real.exp (t * dist x z₀) * Real.exp (t * dist y z₀) := by
          rw [Real.exp_add]
          ring
    rw [signedDoubleIntegral_signedDiff Ptilde Qtilde h_pow_pq h_pow_inner]
    ring
  have h_term_nonneg : ∀ ℓ : ℕ,
      0 ≤ (ℓ.factorial : ℝ)⁻¹ * signedDoubleIntegral μtilde (fun x y : X ↦ K x y ^ ℓ) := by
    intro ℓ
    refine mul_nonneg (by positivity) ?_
    have hpsd_ℓ := posSemidef_rpow_of_posSemidef hK_psd ℓ
    have hKc_ℓ : Continuous (Function.uncurry fun x y : X ↦ K x y ^ ℓ) := hK_cont.pow ℓ
    have hInt_ℓ : Integrable hpsd_ℓ.kolmogorovFeature (totalVarMeasure μtilde) := by
      refine integrable_kolmogorovFeature_of_cont_sqrt_diag hpsd_ℓ hKc_ℓ ?_
      have hle_tv : totalVarMeasure μtilde ≤ Ptilde + Qtilde :=
        add_le_add (posPart_signedDiff_le Ptilde Qtilde) (negPart_signedDiff_le Ptilde Qtilde)
      refine Integrable.mono_measure ?_ hle_tv
      refine Integrable.mono'
        ((h_exp_Ptilde.add_measure h_exp_Qtilde).const_mul (Real.sqrt (ℓ.factorial : ℝ)))
        (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hdiag : K x x ^ ℓ ≤ (ℓ.factorial : ℝ) * Real.exp (K x x) := by
        have h1 := Real.pow_div_factorial_le_exp (K x x) (hK_nonneg x x) ℓ
        rw [div_le_iff₀ (by positivity)] at h1
        linarith
      have hKxx : K x x = 2 * (t * dist x z₀) := by
        dsimp only [K, distanceKernel]
        simp only [dist_self, sub_zero]
        ring
      calc Real.sqrt (K x x ^ ℓ)
        _ ≤ Real.sqrt ((ℓ.factorial : ℝ) * Real.exp (2 * (t * dist x z₀))) := by
          rw [← hKxx]
          exact Real.sqrt_le_sqrt hdiag
        _ = Real.sqrt (ℓ.factorial : ℝ) * Real.sqrt (Real.exp (t * dist x z₀) ^ 2) := by
          rw [Real.sqrt_mul (by positivity), ← Real.exp_nat_mul]
          congr 2
        _ = Real.sqrt (ℓ.factorial : ℝ) * Real.exp (t * dist x z₀) := by
          rw [Real.sqrt_sq (Real.exp_nonneg _)]
    rw [← norm_signedKernelMeanEmbedding_sq hpsd_ℓ hInt_ℓ]
    exact sq_nonneg _
  have hall_terms_zero : ∀ ℓ : ℕ,
      signedDoubleIntegral μtilde (fun x y : X ↦ K x y ^ ℓ) = 0 := by
    intro ℓ
    have h_le :
        (ℓ.factorial : ℝ)⁻¹ * signedDoubleIntegral μtilde (fun x y : X ↦ K x y ^ ℓ) ≤ 0 := by
      have hle := h_series.summable.le_tsum ℓ (fun j _ ↦ h_term_nonneg j)
      rwa [h_series.tsum_eq] at hle
    have h0 : (ℓ.factorial : ℝ)⁻¹ * signedDoubleIntegral μtilde (fun x y : X ↦ K x y ^ ℓ) = 0 :=
      le_antisymm h_le (h_term_nonneg ℓ)
    exact (mul_eq_zero.mp h0).resolve_left (by positivity)
  have hPQ_mass : Ptilde.real Set.univ = Qtilde.real Set.univ := by
    have h0 := hall_terms_zero 0
    simp only [pow_zero] at h0
    have h1_pq : Integrable (Function.uncurry fun _ _ : X ↦ (1 : ℝ))
        ((Ptilde + Qtilde).prod (Ptilde + Qtilde)) := integrable_const _
    rw [signedDoubleIntegral_signedDiff Ptilde Qtilde h1_pq (fun _ ↦ integrable_const _)] at h0
    simp only [integral_const, smul_eq_mul, mul_one, Measure.real] at h0
    have hsq : (Ptilde.real Set.univ - Qtilde.real Set.univ) ^ 2 = 0 := by
      unfold Measure.real
      linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hμtilde_zero_mass : isZeroTotalMass μtilde := by
    rw [isZeroTotalMass_iff_posPart_eq_negPart_univ]
    have hmeas := signedDiff_measure_eq Ptilde Qtilde
    have h1 : (Ptilde + negPart μtilde).real Set.univ =
        (Qtilde + posPart μtilde).real Set.univ := by
      rw [hmeas]
    rw [Measure.real, Measure.real] at h1
    simp only [add_apply,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h1
    unfold Measure.real at hPQ_mass
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (by linarith)
  have hμtilde_int : IntegrableMetricMeasures μtilde := by
    refine ⟨z₀, ?_⟩
    have hle_tv : totalVarMeasure μtilde ≤ Ptilde + Qtilde :=
      add_le_add (posPart_signedDiff_le Ptilde Qtilde) (negPart_signedDiff_le Ptilde Qtilde)
    exact (h_dist_Ptilde.add_measure h_dist_Qtilde).mono_measure hle_tv
  have hμtilde_dist : signedDoubleIntegral μtilde dist = 0 := by
    have h1 := hall_terms_zero 1
    simp only [pow_one] at h1
    have hdist_fst : Integrable (fun p : X × X ↦ dist p.1 z₀)
        ((Ptilde + Qtilde).prod (Ptilde + Qtilde)) := by
      simpa using (h_dist_Ptilde.add_measure h_dist_Qtilde).mul_prod (integrable_const (1 : ℝ))
    have hdist_snd : Integrable (fun p : X × X ↦ dist p.2 z₀)
        ((Ptilde + Qtilde).prod (Ptilde + Qtilde)) := by
      simpa using (integrable_const (1 : ℝ)).mul_prod (h_dist_Ptilde.add_measure h_dist_Qtilde)
    have hK_pq : Integrable (Function.uncurry K) ((Ptilde + Qtilde).prod (Ptilde + Qtilde)) := by
      refine Integrable.mono' ((hdist_fst.const_mul t).add (hdist_snd.const_mul t))
        (by fun_prop) (ae_of_all _ fun p ↦ ?_)
      dsimp only [Function.uncurry, Pi.add_apply]
      rw [Real.norm_of_nonneg (hK_nonneg _ _)]
      exact hK_le _ _
    have hdist_pq : Integrable (Function.uncurry (dist : X → X → ℝ))
        ((Ptilde + Qtilde).prod (Ptilde + Qtilde)) := by
      refine Integrable.mono' (hdist_fst.add hdist_snd) (by fun_prop) (ae_of_all _ fun p ↦ ?_)
      dsimp only [Function.uncurry, Pi.add_apply]
      rw [Real.norm_of_nonneg dist_nonneg]
      exact dist_triangle_right p.1 p.2 z₀
    have hdist_inner (x : X) : Integrable (fun y : X ↦ dist x y) (Ptilde + Qtilde) := by
      refine Integrable.mono' ((integrable_const (dist x z₀)).add
        (h_dist_Ptilde.add_measure h_dist_Qtilde)) (by fun_prop) (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg dist_nonneg]
      exact dist_triangle_right x y z₀
    have hK_inner (x : X) : Integrable (fun y : X ↦ K x y) (Ptilde + Qtilde) := by
      refine Integrable.mono' (((integrable_const (dist x z₀)).add
        (h_dist_Ptilde.add_measure h_dist_Qtilde)).const_mul t)
        (by fun_prop) (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (hK_nonneg x y)]
      dsimp only [Pi.add_apply]
      exact (hK_le x y).trans (by ring_nf; exact le_rfl)
    rw [signedDoubleIntegral_signedDiff Ptilde Qtilde hK_pq hK_inner] at h1
    rw [signedDoubleIntegral_signedDiff Ptilde Qtilde hdist_pq hdist_inner]
    have hK_int (m₁ m₂ : Measure X) [IsFiniteMeasure m₁] [IsFiniteMeasure m₂]
        (hm₁ : Integrable (fun x : X ↦ dist x z₀) m₁)
        (hm₂ : Integrable (fun y : X ↦ dist y z₀) m₂) :
        (∫ x : X, ∫ y : X, K x y ∂m₂ ∂m₁) =
          t * (∫ x : X, dist x z₀ ∂m₁) * m₂.real Set.univ +
          t * m₁.real Set.univ * (∫ y : X, dist y z₀ ∂m₂) -
          t * (∫ x : X, ∫ y : X, dist x y ∂m₂ ∂m₁) := by
      have h_in (x : X) : (∫ y : X, K x y ∂m₂) =
          t * dist x z₀ * m₂.real Set.univ + t * (∫ y : X, dist y z₀ ∂m₂) -
          t * (∫ y : X, dist x y ∂m₂) := by
        dsimp only [K, distanceKernel]
        have hd_y : Integrable (fun y : X ↦ dist x y) m₂ := by
          refine Integrable.mono' ((integrable_const (dist x z₀)).add hm₂) (by fun_prop)
            (ae_of_all _ fun y ↦ ?_)
          rw [Real.norm_of_nonneg dist_nonneg]
          exact dist_triangle_right x y z₀
        have h1' : (∫ y : X, t * (dist x z₀ + dist y z₀ - dist x y) ∂m₂) =
            t * ∫ y : X, (dist x z₀ + dist y z₀ - dist x y) ∂m₂ := integral_const_mul _ _
        rw [h1', integral_sub (f := fun y ↦ dist x z₀ + dist y z₀) (g := fun y ↦ dist x y)
            ((integrable_const (dist x z₀)).add hm₂) hd_y,
          integral_add (f := fun _ ↦ dist x z₀) (g := fun y ↦ dist y z₀)
            (integrable_const (dist x z₀)) hm₂,
          integral_const, smul_eq_mul]
        ring
      simp_rw [h_in]
      have hdist_m₁₂ : Integrable (Function.uncurry (dist : X → X → ℝ)) (m₁.prod m₂) := by
        have hf1 : Integrable (fun p : X × X ↦ dist p.1 z₀) (m₁.prod m₂) := by
          simpa using hm₁.mul_prod (integrable_const (1 : ℝ))
        have hf2 : Integrable (fun p : X × X ↦ dist p.2 z₀) (m₁.prod m₂) := by
          simpa using (integrable_const (1 : ℝ)).mul_prod hm₂
        refine Integrable.mono' (hf1.add hf2) (by fun_prop) (ae_of_all _ fun p ↦ ?_)
        dsimp only [Function.uncurry, Pi.add_apply]
        rw [Real.norm_of_nonneg dist_nonneg]
        exact dist_triangle_right p.1 p.2 z₀
      have hd_xy : Integrable (fun x : X ↦ ∫ y : X, dist x y ∂m₂) m₁ :=
        hdist_m₁₂.integral_prod_left
      rw [integral_sub
          (f := fun x ↦ t * dist x z₀ * m₂.real Set.univ + t * ∫ y : X, dist y z₀ ∂m₂)
          (g := fun x ↦ t * ∫ y : X, dist x y ∂m₂)
          (((hm₁.const_mul t).mul_const _).add (integrable_const _)) (hd_xy.const_mul t),
        integral_add
          (f := fun x ↦ t * dist x z₀ * m₂.real Set.univ)
          (g := fun _ ↦ t * ∫ y : X, dist y z₀ ∂m₂)
          ((hm₁.const_mul t).mul_const _) (integrable_const _),
        integral_mul_const, integral_const_mul, integral_const, integral_const_mul, smul_eq_mul]
      ring
    rw [hK_int Ptilde Ptilde h_dist_Ptilde h_dist_Ptilde,
      hK_int Ptilde Qtilde h_dist_Ptilde h_dist_Qtilde,
      hK_int Qtilde Ptilde h_dist_Qtilde h_dist_Ptilde,
      hK_int Qtilde Qtilde h_dist_Qtilde h_dist_Qtilde, hPQ_mass] at h1
    have ht0 : -t * ((∫ x : X, ∫ y : X, dist x y ∂Ptilde ∂Ptilde) -
        (∫ x : X, ∫ y : X, dist x y ∂Qtilde ∂Ptilde) -
        ((∫ x : X, ∫ y : X, dist x y ∂Ptilde ∂Qtilde) -
         (∫ x : X, ∫ y : X, dist x y ∂Qtilde ∂Qtilde))) = 0 := by
      linarith
    exact (mul_eq_zero.mp ht0).resolve_left (neg_ne_zero.mpr ht.ne')
  have hμtilde_zero : μtilde = 0 := hX.2 μtilde hμtilde_zero_mass hμtilde_int hμtilde_dist
  have hPQtilde_eq : Ptilde = Qtilde := (signedDiff_eq_zero_iff Ptilde Qtilde).mp hμtilde_zero
  let invW : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((w x)⁻¹)
  have hinvW_meas : Measurable invW := ENNReal.measurable_ofReal.comp hw_meas.inv
  have hmul_one : (fun x ↦ ENNReal.ofReal (w x)) * invW = 1 := by
    ext x
    dsimp only [Pi.mul_apply, invW, Pi.one_apply]
    rw [← ENNReal.ofReal_mul (hw_pos x).le, mul_inv_cancel₀ (hw_pos x).ne', ENNReal.ofReal_one]
  have hrec (m : Measure X) :
      (m.withDensity (fun x ↦ ENNReal.ofReal (w x))).withDensity invW = m := by
    rw [← withDensity_mul _ hw_ofReal_meas hinvW_meas, hmul_one, withDensity_one]
  have hparts_eq : posPart μ = negPart μ := by
    rw [← hrec (posPart μ), ← hrec (negPart μ)]
    exact congrArg (fun m : Measure X ↦ m.withDensity invW) hPQtilde_eq
  exact (eq_zero_iff_posPart_eq_negPart μ).mpr hparts_eq

/-- **Theorem 4.2**: Let $(X, \rho)$ be a separable Borel metric space of
strong negative type and $\varphi \in \Phi_\infty^+$. Then $k(x, y) := \varphi(\rho(x, y))$ is
a characteristic kernel on $X$, that is, integrally strictly positive definite with respect to
$\mathcal{M}_0(X)$. -/
theorem strongNegativeTypeKernel_isCharacteristic [OpensMeasurableSpace X]
    [TopologicalSpace.SeparableSpace X]
    (hX : IsStrongNegativeTypeMetric X) {φ : ℝ → ℝ} (hφ : IsStrictLaplaceKernelProfile φ) :
    IsCharacteristicKernel (strongNegativeTypeKernel_posSemidef hX.1
      (IsStrictLaplaceKernelProfile.toIsLaplaceKernelProfile hφ)) := by
  by_cases hne_X : Nonempty X
  · have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
    rcases hφ with ⟨ν, hfin, hne, heq⟩
    have hφ_prof : IsLaplaceKernelProfile φ := ⟨ν, hfin, heq⟩
    have hpos_Ioi : 0 < ν (Set.Ioi 0) := pos_iff_ne_zero.mpr hne
    let νℝ : Measure ℝ := ν.map (fun θ : ℝ≥0 ↦ (θ : ℝ))
    have : IsFiniteMeasure νℝ := Measure.isFiniteMeasure_map ν (fun θ : ℝ≥0 ↦ (θ : ℝ))
    have hνℝ_pos : 0 < νℝ (Set.Ioi (0 : ℝ)) := by
      rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
      convert hpos_Ioi using 1
      congr 1
    have hcongr : (fun x y : X ↦ φ (dist x y)) =
        fun x y : X ↦ ∫ θ : ℝ, (if 0 ≤ θ then Real.exp (-(θ * dist x y)) else 0) ∂νℝ := by
      ext x y
      rw [heq (dist x y) dist_nonneg, TauCeti.laplaceTransform_apply,
        integral_map (by fun_prop)
          ((Measurable.ite measurableSet_Ici (by fun_prop) measurable_const).aestronglyMeasurable)]
      refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
      simp [θ.coe_nonneg, mul_comm]
    have hk_psd := strongNegativeTypeKernel_posSemidef hX.1 hφ_prof
    have hk_cont : Continuous (Function.uncurry fun x y : X ↦ φ (dist x y)) :=
      hφ_prof.continuousOn.comp_continuous continuous_dist fun _ ↦ dist_nonneg
    have hbd0 : ∀ x y : X, |φ (dist x y)| ≤ φ 0 := by
      intro x y
      have h := hφ_prof.nonneg_and_le_zero (dist_nonneg (x := x) (y := y))
      rw [abs_of_nonneg h.1]
      exact h.2
    have h0_nonneg : 0 ≤ φ 0 := (hφ_prof.nonneg_and_le_zero le_rfl).1
    rw [isCharacteristicKernel_iff_ispd_zeroMass hk_psd hk_cont.measurable h0_nonneg hbd0
      (fun m _ ↦ integrable_kolmogorovFeature_of_cont_bound hk_psd hk_cont
        (C := Real.sqrt (φ 0)) (Real.sqrt_nonneg _)
        (fun x ↦ by simp [Real.sq_sqrt h0_nonneg]) m)]
    rw [hcongr]
    refine isIntegrallyStrictlyPosDef_integralKernel νℝ
      (k := fun (θ : ℝ) (x y : X) ↦ if 0 ≤ θ then Real.exp (-(θ * dist x y)) else 0)
      (by
        have hm : Measurable (fun p : ℝ × X × X ↦ Real.exp (-(p.1 * dist p.2.1 p.2.2))) := by
          fun_prop
        exact Measurable.ite (measurableSet_Ici.preimage measurable_fst) hm measurable_const)
      (C := 1)
      (fun θ x y ↦ by
        split_ifs with hθ
        · rw [abs_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr (by nlinarith [dist_nonneg (x := x) (y := y)])
        · simp)
      (fun θ μ ↦ by
        by_cases hθ : 0 ≤ θ
        · have hpsd : Matrix.PosSemidef
              (fun x y : X ↦ if 0 ≤ θ then Real.exp (-(θ * dist x y)) else 0) := by
            have h := (TauCeti.isConditionallyNegDef_iff_posSemidef_real_exp_nonneg.mp hX.1) θ hθ
            convert h using 2
            simp [hθ]
          have hkc : Continuous (Function.uncurry
              (fun x y : X ↦ if 0 ≤ θ then Real.exp (-(θ * dist x y)) else 0)) := by
            simp only [hθ, ↓reduceIte]
            unfold Function.uncurry
            fun_prop
          have hInt : Integrable hpsd.kolmogorovFeature (totalVarMeasure μ) :=
            integrable_kolmogorovFeature_of_cont_bound hpsd hkc zero_le_one
              (fun x ↦ by simp [hθ]) (totalVarMeasure μ)
          rw [← norm_signedKernelMeanEmbedding_sq hpsd hInt]
          exact sq_nonneg _
        · have hzero_k :
              (fun x y : X ↦ if 0 ≤ θ then Real.exp (-(θ * dist x y)) else 0) = 0 := by
            ext x y
            simp [hθ]
          rw [hzero_k]
          simp [signedDoubleIntegral_def, signedIntegral_def])
      hνℝ_pos
      (fun θ hθ μ hμ_zero hμ_ne ↦ ?_)
    have hθ_pos : 0 < θ := hθ
    have hchar := laplaceMetricKernel_isCharacteristic hX hθ_pos
    have hpsd_t : Matrix.PosSemidef (fun x y : X ↦ Real.exp (-θ * dist x y)) := by
      have h :=
        (TauCeti.isConditionallyNegDef_iff_posSemidef_real_exp_nonneg.mp hX.1) θ hθ_pos.le
      simpa [neg_mul] using h
    have hkc_t : Continuous (Function.uncurry fun x y : X ↦ Real.exp (-θ * dist x y)) := by
      unfold Function.uncurry
      fun_prop
    have hispd_t := (isCharacteristicKernel_iff_ispd_zeroMass hpsd_t hkc_t.measurable zero_le_one
      (fun x y ↦ by
        rw [abs_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [dist_nonneg (x := x) (y := y)]))
      (fun m _ ↦ integrable_kolmogorovFeature_of_cont_bound hpsd_t hkc_t zero_le_one
        (fun x ↦ by simp) m)).mp hchar
    have hkeq : (fun x y : X ↦ if 0 ≤ θ then Real.exp (-(θ * dist x y)) else 0) =
        fun x y : X ↦ Real.exp (-θ * dist x y) := by
      ext x y
      simp [hθ_pos.le, neg_mul]
    rw [hkeq]
    exact hispd_t μ hμ_zero hμ_ne
  · rw [not_nonempty_iff] at hne_X
    intro P hP Q _ _
    have h1 : P Set.univ = 1 := hP.1.measure_univ
    have h0 : P Set.univ = 0 := by simp [Set.univ_eq_empty_iff.mpr hne_X]
    exact False.elim (one_ne_zero (h1.symm.trans h0))

end StrongNegativeType

end Papers.arxiv_2206_07588
