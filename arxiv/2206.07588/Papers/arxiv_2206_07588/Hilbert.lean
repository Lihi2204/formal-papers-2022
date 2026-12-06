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
public import TauCeti.Probability.Moments.Determinacy

import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Radial Kernels on Hilbert Spaces

This module formalizes Section 3 of Ziegel, Ginsbourger, and Dümbgen
(arXiv:2206.07588v1):

- **Moment-generating function determinacy on separable Hilbert spaces**:
  `eq_of_mgf_hilbert_eq`, showing that two finite Borel measures on a separable Hilbert space $H$
  whose moment-generating functions $y \mapsto \int_H \exp(\langle x, y \rangle)\,d\mu_j(x)$ agree
  on a closed ball $\|y\| \le \varepsilon$ ($\varepsilon > 0$) must be equal.
- **Integrally strictly positive definiteness of Gaussian kernels on separable Hilbert spaces**:
  `gaussianKernelScaled_isIntegrallyStrictlyPosDef` (for any scale
  $c > 0$) and `gaussianKernel_isIntegrallyStrictlyPosDef` (for $k(x, y) = \exp(-\|x - y\|^2 / 2)$)
  with respect to all finite signed measures $\mathcal{M}(H)$.
- **Integrally strictly positive definiteness of $\Phi_\infty^+$ radial kernels on separable
  Hilbert spaces**: `radialKernel_isIntegrallyStrictlyPosDef`,
  showing that $k(x, y) = \varphi(\|x - y\|^2)$ is integrally strictly positive definite with
  respect to $\mathcal{M}(H)$ for every $\varphi \in \Phi_\infty^+$.
-/

public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped ComplexOrder ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2206_07588

/-! ### Moment-generating function determinacy on separable Hilbert spaces -/

section MGFHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]

/-- **Lemma 3.3**: Let $H$ be a separable Hilbert space and
$\mu_1, \mu_2 \in \mathcal{M}_+(H)$ finite Borel measures. Suppose that for some $\varepsilon > 0$,
$\int_H \exp(\langle x, y \rangle)\,d\mu_1(x) =
\int_H \exp(\langle x, y \rangle)\,d\mu_2(x) < \infty$
whenever $\|y\| \le \varepsilon$. Then $\mu_1 = \mu_2$. -/
theorem eq_of_mgf_hilbert_eq {μ₁ μ₂ : Measure H} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {ε : ℝ} (hε : 0 < ε)
    (hint₁ : ∀ y : H, ‖y‖ ≤ ε → Integrable (fun x : H ↦ Real.exp ⟪x, y⟫_ℝ) μ₁)
    (hint₂ : ∀ y : H, ‖y‖ ≤ ε → Integrable (fun x : H ↦ Real.exp ⟪x, y⟫_ℝ) μ₂)
    (hmgf : ∀ y : H, ‖y‖ ≤ ε →
      (∫ x : H, Real.exp ⟪x, y⟫_ℝ ∂μ₁) = ∫ x : H, Real.exp ⟪x, y⟫_ℝ ∂μ₂) :
    μ₁ = μ₂ := by
  refine Measure.ext_of_charFunDual ?_
  ext L
  rw [charFunDual_eq_charFun_map_one L, charFunDual_eq_charFun_map_one L]
  let y₀ : H := (InnerProductSpace.toDual ℝ H).symm L
  have hL : ∀ x : H, L x = ⟪x, y₀⟫_ℝ := fun x ↦ by
    rw [real_inner_comm]
    exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := x) (y := L)).symm
  let δ : ℝ := ε / (‖y₀‖ + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hbound : ∀ t : ℝ, dist t 0 < δ → ‖t • y₀‖ ≤ ε := by
    intro t ht
    rw [Real.dist_eq, sub_zero] at ht
    rw [norm_smul, Real.norm_eq_abs]
    calc |t| * ‖y₀‖
      _ ≤ δ * (‖y₀‖ + 1) := by
        gcongr
        linarith
      _ = ε := div_mul_cancel₀ ε (by positivity)
  have hint_map₁ : ∀ t ∈ Metric.ball (0 : ℝ) δ,
      Integrable (fun u : ℝ ↦ Real.exp (t * u)) (μ₁.map L) := by
    intro t ht
    rw [integrable_map_measure (by fun_prop) L.measurable.aemeasurable]
    have heq : ((fun u : ℝ ↦ Real.exp (t * u)) ∘ L) = fun x : H ↦ Real.exp ⟪x, t • y₀⟫_ℝ := by
      ext x
      simp only [Function.comp_apply, hL x, inner_smul_right]
    rw [heq]
    exact hint₁ (t • y₀) (hbound t ht)
  have hint_map₂ : ∀ t ∈ Metric.ball (0 : ℝ) δ,
      Integrable (fun u : ℝ ↦ Real.exp (t * u)) (μ₂.map L) := by
    intro t ht
    rw [integrable_map_measure (by fun_prop) L.measurable.aemeasurable]
    have heq : ((fun u : ℝ ↦ Real.exp (t * u)) ∘ L) = fun x : H ↦ Real.exp ⟪x, t • y₀⟫_ℝ := by
      ext x
      simp only [Function.comp_apply, hL x, inner_smul_right]
    rw [heq]
    exact hint₂ (t • y₀) (hbound t ht)
  have hmem0 : (0 : ℝ) ∈ interior (integrableExpSet id (μ₁.map L)) := by
    rw [mem_interior_iff_mem_nhds]
    exact Filter.mem_of_superset (Metric.ball_mem_nhds 0 hδ) fun t ht ↦ by
      simpa [integrableExpSet] using hint_map₁ t ht
  have hmgf_nhds : mgf id (μ₁.map L) =ᶠ[𝓝 (0 : ℝ)] mgf id (μ₂.map L) := by
    rw [Filter.EventuallyEq, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    rw [mgf_id_map L.measurable.aemeasurable, mgf_id_map L.measurable.aemeasurable]
    have _ := hint_map₂ t ht
    unfold mgf
    have heq : (fun x : H ↦ Real.exp (t * L x)) = fun x : H ↦ Real.exp ⟪x, t • y₀⟫_ℝ := by
      ext x
      simp only [hL x, inner_smul_right]
    rw [heq]
    exact hmgf (t • y₀) (hbound t ht)
  exact congrFun (TauCeti.charFun_eq_of_mgf_eq hmem0 hmgf_nhds) 1

end MGFHilbert

/-! ### Gaussian and radial kernels on separable Hilbert spaces -/

section HilbertKernels

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Scaled Gaussian kernel $k_c(x, y) = \exp(-c \|x - y\|^2)$ on an inner product space. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gaussianKernelScaled (c : ℝ) (x y : H) : ℝ :=
  Real.exp (-c * ‖x - y‖ ^ 2)

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
@[simp] theorem gaussianKernelScaled_apply (c : ℝ) (x y : H) :
    gaussianKernelScaled c x y = Real.exp (-c * ‖x - y‖ ^ 2) := rfl

/-- Standard Gaussian kernel $k(x, y) = \exp(-\|x - y\|^2 / 2)$ on an inner product space. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gaussianKernel (x y : H) : ℝ :=
  Real.exp (-‖x - y‖ ^ 2 / 2)

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem gaussianKernel_eq_scaled (x y : H) :
    gaussianKernel x y = gaussianKernelScaled (1 / 2) x y := by
  unfold gaussianKernel gaussianKernelScaled
  ring_nf

omit [CompleteSpace H] in
/-- Every scaled Gaussian kernel $k_c(x, y) = \exp(-c \|x - y\|^2)$ with $c \ge 0$ is positive
semidefinite on any inner product space. -/
theorem gaussianKernelScaled_posSemidef {c : ℝ} (hc : 0 ≤ c) :
    Matrix.PosSemidef (gaussianKernelScaled c : H → H → ℝ) := by
  have hcnd : TauCeti.IsConditionallyNegDef (fun x y : H ↦ ‖x - y‖ ^ 2) :=
    TauCeti.isConditionallyNegDef_norm_sub_sq
  have hpsd := (TauCeti.isConditionallyNegDef_iff_posSemidef_real_exp_nonneg.mp hcnd) c hc
  unfold gaussianKernelScaled
  simpa [neg_mul] using hpsd

omit [CompleteSpace H] in
/-- The standard Gaussian kernel $k(x, y) = \exp(-\|x - y\|^2 / 2)$ is positive semidefinite. -/
theorem gaussianKernel_posSemidef :
    Matrix.PosSemidef (gaussianKernel : H → H → ℝ) := by
  have heq : (gaussianKernel : H → H → ℝ) = gaussianKernelScaled (1 / 2) :=
    funext fun x ↦ funext fun y ↦ gaussianKernel_eq_scaled x y
  rw [heq]
  exact gaussianKernelScaled_posSemidef (by norm_num)

omit [CompleteSpace H] in
private lemma gaussianKernelScaled_expand (c : ℝ) (x y : H) :
    gaussianKernelScaled c x y =
      Real.exp (-c * ‖x‖ ^ 2) * Real.exp (-c * ‖y‖ ^ 2) * Real.exp ⟪x, (2 * c) • y⟫_ℝ := by
  unfold gaussianKernelScaled
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [norm_sub_sq_real, inner_smul_right]
  ring

variable [MeasurableSpace H] [BorelSpace H]

omit [CompleteSpace H] in
private lemma integrable_exp_inner_tilted {c : ℝ} (hc : 0 < c) (m : Measure H)
    [IsFiniteMeasure m] (z : H) :
    Integrable (fun x : H ↦ Real.exp ⟪x, z⟫_ℝ)
      (m.withDensity (fun x : H ↦ ENNReal.ofReal (Real.exp (-c * ‖x‖ ^ 2)))) := by
  have hdens_meas : Measurable (fun x : H ↦ ENNReal.ofReal (Real.exp (-c * ‖x‖ ^ 2))) := by
    fun_prop
  rw [integrable_withDensity_iff hdens_meas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine Integrable.mono' (integrable_const (Real.exp (‖z‖ ^ 2 / (4 * c)))) ?_ ?_
  · exact (by fun_prop : Measurable fun x : H ↦
      Real.exp ⟪x, z⟫_ℝ * (ENNReal.ofReal (Real.exp (-c * ‖x‖ ^ 2))).toReal).aestronglyMeasurable
  · refine ae_of_all _ fun x ↦ ?_
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), Real.norm_of_nonneg (by positivity),
      ← Real.exp_add, Real.exp_le_exp]
    have hcs : ⟪x, z⟫_ℝ ≤ ‖x‖ * ‖z‖ := real_inner_le_norm x z
    have hsq : 0 ≤ (2 * c * ‖x‖ - ‖z‖) ^ 2 := sq_nonneg _
    have hmul : 4 * c * (⟪x, z⟫_ℝ + -c * ‖x‖ ^ 2) ≤ ‖z‖ ^ 2 := by nlinarith
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)

variable [TopologicalSpace.SeparableSpace H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma integrable_kolmogorovFeature_of_cont_bound {k : H → H → ℝ}
    (hk : Matrix.PosSemidef k) (hkc : Continuous (Function.uncurry k))
    {C : ℝ} (hC : 0 ≤ C) (hdiag : ∀ x : H, k x x ≤ C ^ 2)
    (ν : Measure H) [IsFiniteMeasure ν] :
    Integrable hk.kolmogorovFeature ν := by
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  refine Integrable.of_bound (hk.continuous_kolmogorovFeature hkc).aestronglyMeasurable C ?_
  refine ae_of_all _ fun x ↦ ?_
  have hsq : ‖hk.kolmogorovFeature x‖ ^ 2 ≤ C ^ 2 := by
    rw [hk.norm_kolmogorovFeature_sq x]
    exact hdiag x
  nlinarith [norm_nonneg (hk.kolmogorovFeature x)]

/-- **Theorem 3.1** (general scale $c > 0$): On a separable Hilbert
space $H$, the scaled Gaussian kernel $k_c(x, y) = \exp(-c \|x - y\|^2)$ ($c > 0$) is integrally
strictly positive definite with respect to $\mathcal{M}(H)$. -/
theorem gaussianKernelScaled_isIntegrallyStrictlyPosDef {c : ℝ} (hc : 0 < c) :
    IsIntegrallyStrictlyPosDef (gaussianKernelScaled c : H → H → ℝ) Set.univ := by
  have hk : Matrix.PosSemidef (gaussianKernelScaled c : H → H → ℝ) :=
    gaussianKernelScaled_posSemidef hc.le
  have hkc : Continuous (Function.uncurry (gaussianKernelScaled c : H → H → ℝ)) := by
    unfold gaussianKernelScaled Function.uncurry
    fun_prop
  have hfeat_int : ∀ (ν : Measure H) [IsFiniteMeasure ν], Integrable hk.kolmogorovFeature ν :=
    fun ν _ ↦ integrable_kolmogorovFeature_of_cont_bound hk hkc zero_le_one
      (fun x ↦ by unfold gaussianKernelScaled; simp) ν
  rw [isIntegrallyStrictlyPosDef_iff_norm_pos hk (fun μ _ ↦ hfeat_int (totalVarMeasure μ))]
  intro μ _ hμ_ne
  by_contra! hle
  have hnorm_zero : signedKernelMeanEmbedding hk μ = 0 :=
    norm_le_zero_iff.mp (by nlinarith [norm_nonneg (signedKernelMeanEmbedding hk μ)])
  let w : H → ℝ := fun x ↦ Real.exp (-c * ‖x‖ ^ 2)
  have hw_meas : Measurable w := by fun_prop
  have hw_pos : ∀ x : H, 0 < w x := fun x ↦ Real.exp_pos _
  have hw_le_one : ∀ x : H, w x ≤ 1 := fun x ↦
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])
  let μtilde_pos : Measure H := (posPart μ).withDensity (fun x ↦ ENNReal.ofReal (w x))
  let μtilde_neg : Measure H := (negPart μ).withDensity (fun x ↦ ENNReal.ofReal (w x))
  have hfin_pos : IsFiniteMeasure μtilde_pos := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    calc ∫⁻ x, ENNReal.ofReal (w x) ∂posPart μ
      _ ≤ ∫⁻ _, 1 ∂posPart μ := lintegral_mono fun x ↦ ENNReal.ofReal_le_one.mpr (hw_le_one x)
      _ = posPart μ Set.univ := by simp
      _ < ⊤ := measure_lt_top (posPart μ) Set.univ
  have hfin_neg : IsFiniteMeasure μtilde_neg := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    calc ∫⁻ x, ENNReal.ofReal (w x) ∂negPart μ
      _ ≤ ∫⁻ _, 1 ∂negPart μ := lintegral_mono fun x ↦ ENNReal.ofReal_le_one.mpr (hw_le_one x)
      _ = negPart μ Set.univ := by simp
      _ < ⊤ := measure_lt_top (negPart μ) Set.univ
  have h_inner_eq : ∀ y : H,
      (∫ x : H, gaussianKernelScaled c y x ∂posPart μ) =
        ∫ x : H, gaussianKernelScaled c y x ∂negPart μ := by
    intro y
    have hInt : Integrable hk.kolmogorovFeature (totalVarMeasure μ) :=
      hfeat_int (totalVarMeasure μ)
    have h0 : ⟪hk.kolmogorovFeature y, signedKernelMeanEmbedding hk μ⟫_ℝ = 0 := by
      rw [hnorm_zero, inner_zero_right]
    rw [inner_signedKernelMeanEmbedding hk hInt (hk.kolmogorovFeature y)] at h0
    have hsymm : (fun x : H ↦ ⟪hk.kolmogorovFeature y, hk.kolmogorovFeature x⟫_ℝ) =
        fun x : H ↦ gaussianKernelScaled c y x := by
      ext x
      exact hk.inner_kolmogorovFeature y x
    rw [hsymm] at h0
    rw [signedIntegral_def] at h0
    linarith
  have hmgf_all : ∀ z : H,
      (∫ x : H, Real.exp ⟪x, z⟫_ℝ ∂μtilde_pos) = ∫ x : H, Real.exp ⟪x, z⟫_ℝ ∂μtilde_neg := by
    intro z
    let y : H := (2 * c)⁻¹ • z
    have h2c : 2 * c ≠ 0 := by positivity
    have hyz : (2 * c) • y = z := smul_inv_smul₀ h2c z
    have heq_y := h_inner_eq y
    have hrew (m : Measure H) [IsFiniteMeasure m] :
        (∫ x : H, gaussianKernelScaled c y x ∂m) =
          w y * ∫ x : H, Real.exp ⟪x, z⟫_ℝ ∂(m.withDensity (fun x ↦ ENNReal.ofReal (w x))) := by
      rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hw_pos x).le, smul_eq_mul, ← hyz]
      have hexp := gaussianKernelScaled_expand c x y
      have hsymm : gaussianKernelScaled c y x = gaussianKernelScaled c x y := by
        simpa using hk.isHermitian.apply x y
      rw [hsymm, hexp]
      dsimp only [w]
      ring
    rw [hrew (posPart μ), hrew (negPart μ)] at heq_y
    exact mul_left_cancel₀ (hw_pos y).ne' heq_y
  have htilde_eq : μtilde_pos = μtilde_neg :=
    eq_of_mgf_hilbert_eq zero_lt_one
      (fun z _ ↦ integrable_exp_inner_tilted hc (posPart μ) z)
      (fun z _ ↦ integrable_exp_inner_tilted hc (negPart μ) z)
      (fun z _ ↦ hmgf_all z)
  have hparts_eq : posPart μ = negPart μ := by
    let invW : H → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((w x)⁻¹)
    have hinvW_meas : Measurable invW := by fun_prop
    have hmul_one : (fun x ↦ ENNReal.ofReal (w x)) * invW = 1 := by
      ext x
      dsimp only [Pi.mul_apply, invW, Pi.one_apply]
      rw [← ENNReal.ofReal_mul (hw_pos x).le, mul_inv_cancel₀ (hw_pos x).ne', ENNReal.ofReal_one]
    have hrec (m : Measure H) :
        (m.withDensity (fun x ↦ ENNReal.ofReal (w x))).withDensity invW = m := by
      rw [← withDensity_mul _ (by fun_prop) hinvW_meas, hmul_one, withDensity_one]
    rw [← hrec (posPart μ), ← hrec (negPart μ)]
    exact congrArg (fun m : Measure H ↦ m.withDensity invW) htilde_eq
  exact hμ_ne ((eq_zero_iff_posPart_eq_negPart μ).mpr hparts_eq)

/-- **Theorem 3.1**: Let $H$ be a separable Hilbert space.
Then the Gaussian kernel $k(x, y) = \exp(-\|x - y\|^2 / 2)$ on $H$ is integrally strictly
positive definite with respect to $\mathcal{M}(H)$. -/
theorem gaussianKernel_isIntegrallyStrictlyPosDef :
    IsIntegrallyStrictlyPosDef (gaussianKernel : H → H → ℝ) Set.univ := by
  have heq : (gaussianKernel : H → H → ℝ) = gaussianKernelScaled (1 / 2) :=
    funext fun x ↦ funext fun y ↦ gaussianKernel_eq_scaled x y
  rw [heq]
  exact gaussianKernelScaled_isIntegrallyStrictlyPosDef (by norm_num)

omit [CompleteSpace H] in
/-- **Corollary 3.2**: Let $H$ be a separable Hilbert space and
$\varphi \in \Phi_\infty^+$. Then the radial kernel $k(x, y) = \varphi(\|x - y\|^2)$ on $H$
is positive semidefinite and integrally strictly positive definite with respect to
$\mathcal{M}(H)$. -/
theorem radialKernel_posSemidef {φ : ℝ → ℝ} (hφ : IsLaplaceKernelProfile φ) :
    Matrix.PosSemidef (fun x y : H ↦ φ (‖x - y‖ ^ 2)) := by
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  exact hφ.posSemidef_comp
    (by fun_prop : Continuous (Function.uncurry fun x y : H ↦ ‖x - y‖ ^ 2)).measurable
    (fun x y ↦ sq_nonneg ‖x - y‖)
    TauCeti.isConditionallyNegDef_norm_sub_sq

theorem radialKernel_isIntegrallyStrictlyPosDef {φ : ℝ → ℝ} (hφ : IsStrictLaplaceKernelProfile φ) :
    IsIntegrallyStrictlyPosDef (fun x y : H ↦ φ (‖x - y‖ ^ 2)) Set.univ := by
  rcases hφ with ⟨ν, hfin, hne, heq⟩
  have hpos : 0 < ν (Set.Ioi 0) := pos_iff_ne_zero.mpr hne
  let νℝ : Measure ℝ := ν.map (fun θ : ℝ≥0 ↦ (θ : ℝ))
  have : IsFiniteMeasure νℝ := Measure.isFiniteMeasure_map ν (fun θ : ℝ≥0 ↦ (θ : ℝ))
  have hνℝ_pos : 0 < νℝ (Set.Ioi (0 : ℝ)) := by
    rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
    convert hpos using 1
    congr 1
  have hcongr : (fun x y : H ↦ φ (‖x - y‖ ^ 2)) =
      fun x y : H ↦ ∫ θ : ℝ, (if 0 ≤ θ then Real.exp (-(θ * ‖x - y‖ ^ 2)) else 0) ∂νℝ := by
    ext x y
    rw [heq (‖x - y‖ ^ 2) (sq_nonneg _), TauCeti.laplaceTransform_apply,
      integral_map (by fun_prop)
        ((Measurable.ite measurableSet_Ici (by fun_prop) measurable_const).aestronglyMeasurable)]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    simp [θ.coe_nonneg, mul_comm]
  rw [hcongr]
  refine isIntegrallyStrictlyPosDef_integralKernel νℝ
    (k := fun (θ : ℝ) (x y : H) ↦ if 0 ≤ θ then Real.exp (-(θ * ‖x - y‖ ^ 2)) else 0)
    (by
      have hm : Measurable (fun p : ℝ × H × H ↦ Real.exp (-(p.1 * ‖p.2.1 - p.2.2‖ ^ 2))) := by
        fun_prop
      exact Measurable.ite (measurableSet_Ici.preimage measurable_fst) hm measurable_const)
    (C := 1)
    (fun θ x y ↦ by
      split_ifs with hθ
      · rw [abs_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x - y‖])
      · simp)
    (fun θ μ ↦ by
      by_cases hθ : 0 ≤ θ
      · have hpsd : Matrix.PosSemidef
            (fun x y : H ↦ if 0 ≤ θ then Real.exp (-(θ * ‖x - y‖ ^ 2)) else 0) := by
          have hcnd : TauCeti.IsConditionallyNegDef (fun x y : H ↦ ‖x - y‖ ^ 2) :=
            TauCeti.isConditionallyNegDef_norm_sub_sq
          have h := (TauCeti.isConditionallyNegDef_iff_posSemidef_real_exp_nonneg.mp hcnd) θ hθ
          convert h using 2
          simp [hθ]
        have hkc : Continuous (Function.uncurry
            (fun x y : H ↦ if 0 ≤ θ then Real.exp (-(θ * ‖x - y‖ ^ 2)) else 0)) := by
          simp only [hθ, ↓reduceIte]
          fun_prop
        have hInt : Integrable hpsd.kolmogorovFeature (totalVarMeasure μ) :=
          integrable_kolmogorovFeature_of_cont_bound hpsd hkc zero_le_one
            (fun x ↦ by simp [hθ]) (totalVarMeasure μ)
        rw [← norm_signedKernelMeanEmbedding_sq hpsd hInt]
        exact sq_nonneg _
      · have hzero_k :
            (fun x y : H ↦ if 0 ≤ θ then Real.exp (-(θ * ‖x - y‖ ^ 2)) else 0) = 0 := by
          ext x y
          simp [hθ]
        rw [hzero_k]
        simp [signedDoubleIntegral_def, signedIntegral_def])
    hνℝ_pos
    (fun θ hθ ↦ ?_)
  have hθpos : 0 < θ := hθ
  have hkeq : (fun x y : H ↦ if 0 ≤ θ then Real.exp (-(θ * ‖x - y‖ ^ 2)) else 0) =
      gaussianKernelScaled θ := by
    ext x y
    unfold gaussianKernelScaled
    simp [hθpos.le, neg_mul]
  rw [hkeq]
  exact gaussianKernelScaled_isIntegrallyStrictlyPosDef hθpos

end HilbertKernels

end Papers.arxiv_2206_07588
