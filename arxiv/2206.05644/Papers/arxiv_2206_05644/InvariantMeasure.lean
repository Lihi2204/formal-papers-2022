module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ildebrando Magnani, "Monte Carlo with Soft
   Constraints: the Surface Augmented Sampler", arXiv:2206.05644 (v1),
   https://arxiv.org/abs/2206.05644. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2206_05644.SamplerPairing

import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Probability.Kernel.Integral
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Invariant Measure and $L^2_\rho(\Omega)$ Self-Adjointness of the Surface Augmented Sampler

Formalization of the target normalization, $L^2_\rho(\Omega)$ self-adjointness, reversibility, and
stationarity of the Surface Augmented Sampler Markov kernel $R$ in Section 5 (Verifying the
Invariant Measure) of Ildebrando Magnani's *Monte Carlo with Soft Constraints: the Surface
Augmented Sampler* (`arXiv:2206.05644v1`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main theorems

* `Papers.arxiv_2206_05644.isProbabilityMeasure_augmentedMeasure`: normalization of the augmented
  target measure $\rho$ (Equations (2.1) and (5.1)).
* `Papers.arxiv_2206_05644.sasKernel_selfAdjoint_L2`: self-adjointness of $R$ in
  $L^2_\rho(\Omega)$ (Section 5, following Equation (5.11)).
* `Papers.arxiv_2206_05644.sasKernel_pairing_one_eq`: constant-function pairing identity
  $(f, 1)_\rho = (f, R 1)_\rho = (Rf, 1)_\rho$ for $f \in L^2_\rho(\Omega)$ (Equation (5.12)).
* `Papers.arxiv_2206_05644.sasKernel_isReversible`, `sasKernel_invariant`,
  `sasKernel_invariant_lintegral`, `sasKernel_invariant_real`: reversibility and invariance of
  $\rho$ (Equations (5.12)–(5.13)).

## Source correspondence

* `arXiv:2206.05644v1`, Section 2 (Equation (2.1)) and Section 5 (Verifying the Invariant Measure,
  Equations (5.1) and (5.11)–(5.13)).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MeasureTheory

namespace Papers.arxiv_2206_05644

/-! ### 1. Probability Normalization of the Augmented Target Measure -/

/-- When $f_1, f_2 \ge 0$ are measurable and integrable on $\Omega_1, \Omega_2$ with normalizing
constant $Z = \int_{\Omega_1} f_1\,\mathrm{d}\mu_1 + \int_{\Omega_2} f_2\,\mathrm{d}\mu_2 > 0$, the
augmented measure $\rho(dx) = Z^{-1}[f_1(x)\mu_1(dx) + f_2(x)\mu_2(dx)]$ is a probability measure
(Equations (2.1) and (5.1)). -/
theorem isProbabilityMeasure_augmentedMeasure {Ω : Type*} [MeasurableSpace Ω]
    {Ω₁ Ω₂ : Set Ω} {μ₁ μ₂ : Measure Ω} {f₁ f₂ : Ω → ℝ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₂_nonneg : ∀ x, 0 ≤ f₂ x)
    (hf₁_int : IntegrableOn f₁ Ω₁ μ₁) (hf₂_int : IntegrableOn f₂ Ω₂ μ₂)
    (hZ : 0 < augmentedNormalizingConst Ω₁ Ω₂ μ₁ μ₂ f₁ f₂) :
    IsProbabilityMeasure
      (augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂
        (augmentedNormalizingConst Ω₁ Ω₂ μ₁ μ₂ f₁ f₂)) := by
  set Z := augmentedNormalizingConst Ω₁ Ω₂ μ₁ μ₂ f₁ f₂
  have h1_lt : ∫⁻ x in Ω₁, ENNReal.ofReal (f₁ x) ∂μ₁ < ⊤ :=
    (lintegral_mono fun x ↦ Real.ofReal_le_eNorm (f₁ x)).trans_lt hf₁_int.2
  have h2_lt : ∫⁻ x in Ω₂, ENNReal.ofReal (f₂ x) ∂μ₂ < ⊤ :=
    (lintegral_mono fun x ↦ Real.ofReal_le_eNorm (f₂ x)).trans_lt hf₂_int.2
  have h1_eq : ((μ₁.restrict Ω₁).withDensity (fun x ↦ ENNReal.ofReal (f₁ x))) Set.univ =
      ENNReal.ofReal (∫ x in Ω₁, f₁ x ∂μ₁) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf₁_nonneg) hf₁.aestronglyMeasurable,
      ENNReal.ofReal_toReal h1_lt.ne]
  have h2_eq : ((μ₂.restrict Ω₂).withDensity (fun x ↦ ENNReal.ofReal (f₂ x))) Set.univ =
      ENNReal.ofReal (∫ x in Ω₂, f₂ x ∂μ₂) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf₂_nonneg) hf₂.aestronglyMeasurable,
      ENNReal.ofReal_toReal h2_lt.ne]
  have h1_nn : 0 ≤ ∫ x in Ω₁, f₁ x ∂μ₁ := setIntegral_nonneg_of_ae (ae_of_all _ hf₁_nonneg)
  have h2_nn : 0 ≤ ∫ x in Ω₂, f₂ x ∂μ₂ := setIntegral_nonneg_of_ae (ae_of_all _ hf₂_nonneg)
  refine ⟨?_⟩
  rw [augmentedMeasure_apply, unnormAugmentedMeasure_apply, h1_eq, h2_eq,
    ← ENNReal.ofReal_add h1_nn h2_nn, ← augmentedNormalizingConst_def,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

/-! ### 2. $L^2_\rho(\Omega)$ Extension and Self-Adjointness -/

private theorem kernel_sq_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {R : Kernel Ω Ω} [IsMarkovKernel R] {ρ : Measure Ω} [IsFiniteMeasure ρ]
    (h_sa : ∀ {φ ψ : Ω → ℝ}, Measurable φ → (∃ C, ∀ x, ‖φ x‖ ≤ C) →
      Measurable ψ → (∃ C, ∀ x, ‖ψ x‖ ≤ C) →
      ∫ x, φ x * (∫ y, ψ y ∂(R x)) ∂ρ = ∫ x, (∫ y, φ y ∂(R x)) * ψ x ∂ρ)
    {g : Ω → ℝ} (hg_meas : Measurable g) (hg_lp : MemLp g 2 ρ) :
    MemLp (fun x ↦ ∫ y, g y ∂(R x)) 2 ρ ∧
      (∫ x, (∫ y, g y ∂(R x)) ^ 2 ∂ρ ≤ ∫ x, g x ^ 2 ∂ρ) ∧
      (∀ᵐ x ∂ρ, Integrable g (R x)) := by
  let gN : ℕ → Ω → ℝ := fun n y ↦ min (g y ^ 2) (n : ℝ)
  have hgN_meas : ∀ n, Measurable (gN n) := fun n ↦ (hg_meas.pow_const 2).min measurable_const
  have hgN_bdd : ∀ n, ∃ C, ∀ y, ‖gN n y‖ ≤ C := fun n ↦ ⟨n, fun y ↦ by
    rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg n))]
    exact min_le_right _ _⟩
  have hgN_sa : ∀ n, ∫ x, ∫ y, gN n y ∂(R x) ∂ρ = ∫ x, gN n x ∂ρ := by
    intro n
    have := h_sa (φ := fun _ ↦ (1 : ℝ)) measurable_const ⟨1, fun _ ↦ by norm_num⟩
      (hgN_meas n) (hgN_bdd n)
    simpa only [one_mul, integral_const, probReal_univ, smul_eq_mul] using this
  have h_sup_eq : ∀ y, (⨆ n : ℕ, ENNReal.ofReal (gN n y)) = ENNReal.ofReal (g y ^ 2) := by
    intro y
    refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (g y ^ 2)
    exact le_iSup_of_le n (by simp [gN, min_eq_left hn])
  have h_lint : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (g y ^ 2) ∂(R x) ∂ρ =
      ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂ρ := by
    simp_rw [← h_sup_eq]
    have h_in : ∀ x, (∫⁻ y, ⨆ n : ℕ, ENNReal.ofReal (gN n y) ∂(R x)) =
        ⨆ n : ℕ, ∫⁻ y, ENNReal.ofReal (gN n y) ∂(R x) := fun x ↦
      lintegral_iSup (fun n ↦ (hgN_meas n).ennreal_ofReal)
        (fun i j hij y ↦ ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hij)))
    simp_rw [h_in]
    rw [lintegral_iSup (fun n ↦ Measurable.lintegral_kernel ((hgN_meas n).ennreal_ofReal))
          (fun i j hij x ↦ lintegral_mono fun y ↦
            ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hij))),
        lintegral_iSup (fun n ↦ (hgN_meas n).ennreal_ofReal)
          (fun i j hij y ↦ ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hij)))]
    congr 1; ext n
    have h1 : (∫ x, ∫ y, gN n y ∂(R x) ∂ρ) =
        (∫⁻ x, ENNReal.ofReal (∫ y, gN n y ∂(R x)) ∂ρ).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦
        integral_nonneg fun y ↦ le_min (sq_nonneg _) (Nat.cast_nonneg n))
        (MeasureTheory.StronglyMeasurable.integral_kernel (κ := R)
          (hgN_meas n).stronglyMeasurable).aestronglyMeasurable
    have h2 : (∫ x, gN n x ∂ρ) = (∫⁻ x, ENNReal.ofReal (gN n x) ∂ρ).toReal :=
      integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun x ↦ le_min (sq_nonneg _) (Nat.cast_nonneg n))
        (hgN_meas n).aestronglyMeasurable
    have h_in_lt : ∀ x, ∫⁻ y, ENNReal.ofReal (gN n y) ∂(R x) < ⊤ := fun x ↦ by
      calc
        ∫⁻ y, ENNReal.ofReal (gN n y) ∂(R x) ≤ ∫⁻ _, ENNReal.ofReal n ∂(R x) :=
          lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _)
        _ = ENNReal.ofReal n := by simp
        _ < ⊤ := ENNReal.ofReal_lt_top
    have h_in_eq : ∀ x, ENNReal.ofReal (∫ y, gN n y ∂(R x)) =
        ∫⁻ y, ENNReal.ofReal (gN n y) ∂(R x) := fun x ↦ by
      rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun y ↦ le_min (sq_nonneg _) (Nat.cast_nonneg n))
        (hgN_meas n).aestronglyMeasurable,
        ENNReal.ofReal_toReal (h_in_lt x).ne]
    simp_rw [← h_in_eq]
    have h_out1 : ∫⁻ x, ENNReal.ofReal (∫ y, gN n y ∂(R x)) ∂ρ < ⊤ := by
      calc
        ∫⁻ x, ENNReal.ofReal (∫ y, gN n y ∂(R x)) ∂ρ ≤ ∫⁻ _, ENNReal.ofReal n ∂ρ := by
          refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
          calc
            ∫ y, gN n y ∂(R x) ≤ ∫ _, (n : ℝ) ∂(R x) := integral_mono_of_nonneg
              (ae_of_all _ fun y ↦ le_min (sq_nonneg _) (Nat.cast_nonneg n))
              (integrable_const _) (ae_of_all _ fun _ ↦ min_le_right _ _)
            _ = n := by simp
        _ = ENNReal.ofReal n * ρ Set.univ := lintegral_const _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ρ Set.univ)
    have h_out2 : ∫⁻ x, ENNReal.ofReal (gN n x) ∂ρ < ⊤ := by
      calc
        ∫⁻ x, ENNReal.ofReal (gN n x) ∂ρ ≤ ∫⁻ _, ENNReal.ofReal n ∂ρ :=
          lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _)
        _ = ENNReal.ofReal n * ρ Set.univ := lintegral_const _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ρ Set.univ)
    have h_eq_real := hgN_sa n
    rw [h1, h2] at h_eq_real
    exact (ENNReal.toReal_eq_toReal_iff' h_out1.ne h_out2.ne).mp h_eq_real
  have h_fin_rho : ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂ρ < ⊤ :=
    (lintegral_mono fun x ↦ Real.ofReal_le_eNorm (g x ^ 2)).trans_lt hg_lp.integrable_sq.2
  have h_ae_fin : ∀ᵐ x ∂ρ, ∫⁻ y, ENNReal.ofReal (g y ^ 2) ∂(R x) < ⊤ :=
    ae_lt_top (Measurable.lintegral_kernel ((hg_meas.pow_const 2).ennreal_ofReal))
      (h_lint ▸ h_fin_rho).ne
  have h_ae_memLp : ∀ᵐ x ∂ρ, MemLp g 2 (R x) := by
    filter_upwards [h_ae_fin] with x hx
    rw [memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable]
    exact ⟨(hg_meas.pow_const 2).aestronglyMeasurable, by
      simpa [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal (sq_nonneg _)] using hx⟩
  have h_ptwise : ∀ᵐ x ∂ρ, (∫ y, g y ∂(R x)) ^ 2 ≤ ∫ y, g y ^ 2 ∂(R x) := by
    filter_upwards [h_ae_memLp] with x hg_rx
    have hg_int1 : Integrable g (R x) := hg_rx.integrable one_le_two
    have hg_int2 : Integrable (fun y ↦ g y ^ 2) (R x) := hg_rx.integrable_sq
    set c := ∫ y, g y ∂(R x)
    have h_var : 0 ≤ ∫ y, (g y ^ 2 - 2 * c * g y + c ^ 2) ∂(R x) :=
      integral_nonneg fun y ↦ by
        have h_eq : g y ^ 2 - 2 * c * g y + c ^ 2 = (g y - c) ^ 2 := by ring
        rw [h_eq]; exact sq_nonneg _
    rw [integral_add (f := fun y ↦ g y ^ 2 - 2 * c * g y) (g := fun _ ↦ c ^ 2)
          (hg_int2.sub (hg_int1.const_mul (2 * c))) (integrable_const (c ^ 2)),
      integral_sub (f := fun y ↦ g y ^ 2) (g := fun y ↦ 2 * c * g y)
        hg_int2 (hg_int1.const_mul (2 * c)),
      integral_const_mul, integral_const, probReal_univ, one_smul] at h_var
    nlinarith
  have h_sq_meas : Measurable (fun y ↦ g y ^ 2) := hg_meas.pow_const 2
  have h_dom_int : Integrable (fun x ↦ ∫ y, g y ^ 2 ∂(R x)) ρ := by
    refine ⟨(MeasureTheory.StronglyMeasurable.integral_kernel (κ := R)
      h_sq_meas.stronglyMeasurable).aestronglyMeasurable, ?_⟩
    have h_enorm : ∀ x, ‖∫ y, g y ^ 2 ∂(R x)‖ₑ ≤ ∫⁻ y, ENNReal.ofReal (g y ^ 2) ∂(R x) := by
      intro x
      rw [Real.eNorm_eq_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
          h_sq_meas.aestronglyMeasurable]
      exact ENNReal.ofReal_toReal_le
    exact (lintegral_mono h_enorm).trans_lt (h_lint ▸ h_fin_rho)
  have h_Tg_meas : Measurable (fun x ↦ ∫ y, g y ∂(R x)) :=
    (MeasureTheory.StronglyMeasurable.integral_kernel (κ := R)
      hg_meas.stronglyMeasurable).measurable
  have h_Tg_sq_int : Integrable (fun x ↦ (∫ y, g y ∂(R x)) ^ 2) ρ :=
    h_dom_int.mono' (h_Tg_meas.pow_const 2).aestronglyMeasurable
      (h_ptwise.mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx)
  refine ⟨(memLp_two_iff_integrable_sq h_Tg_meas.aestronglyMeasurable).mpr h_Tg_sq_int, ?_,
    h_ae_memLp.mono fun _ hx ↦ hx.integrable one_le_two⟩
  calc
    ∫ x, (∫ y, g y ∂(R x)) ^ 2 ∂ρ ≤ ∫ x, ∫ y, g y ^ 2 ∂(R x) ∂ρ :=
      integral_mono_ae h_Tg_sq_int h_dom_int h_ptwise
    _ = (∫⁻ x, ENNReal.ofReal (∫ y, g y ^ 2 ∂(R x)) ∂ρ).toReal :=
      integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (MeasureTheory.StronglyMeasurable.integral_kernel (κ := R)
          h_sq_meas.stronglyMeasurable).aestronglyMeasurable
    _ ≤ (∫⁻ x, ∫⁻ y, ENNReal.ofReal (g y ^ 2) ∂(R x) ∂ρ).toReal := by
      refine ENNReal.toReal_mono (h_lint ▸ h_fin_rho).ne (lintegral_mono fun x ↦ ?_)
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
        h_sq_meas.aestronglyMeasurable]
      exact ENNReal.ofReal_toReal_le
    _ = ∫ x, g x ^ 2 ∂ρ := by
      rw [h_lint, ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
        h_sq_meas.aestronglyMeasurable]

private theorem kernel_ae_null {Ω : Type*} [MeasurableSpace Ω]
    {R : Kernel Ω Ω} [IsMarkovKernel R] {ρ : Measure Ω} [IsFiniteMeasure ρ]
    (h_sa : ∀ {φ ψ : Ω → ℝ}, Measurable φ → (∃ C, ∀ x, ‖φ x‖ ≤ C) →
      Measurable ψ → (∃ C, ∀ x, ‖ψ x‖ ≤ C) →
      ∫ x, φ x * (∫ y, ψ y ∂(R x)) ∂ρ = ∫ x, (∫ y, φ y ∂(R x)) * ψ x ∂ρ)
    {N : Set Ω} (hN : ρ N = 0) :
    ∀ᵐ x ∂ρ, R x N = 0 := by
  let S := toMeasurable ρ N
  have hS_meas : MeasurableSet S := measurableSet_toMeasurable ρ N
  have hS_zero : ρ S = 0 := by rw [measure_toMeasurable, hN]
  have h_eq := h_sa (φ := fun _ ↦ (1 : ℝ)) measurable_const ⟨1, fun _ ↦ by norm_num⟩
    (ψ := S.indicator (fun _ ↦ (1 : ℝ))) (measurable_one.indicator hS_meas)
    ⟨1, fun y ↦ by by_cases hy : y ∈ S <;> simp [hy]⟩
  simp_rw [one_mul, integral_indicator_const (1 : ℝ) hS_meas, smul_eq_mul, mul_one,
    integral_const, probReal_univ, smul_eq_mul, one_mul] at h_eq
  rw [integral_indicator_const (1 : ℝ) hS_meas, smul_eq_mul, mul_one,
    Measure.real, hS_zero, ENNReal.toReal_zero] at h_eq
  have h_ae_real : ∀ᵐ x ∂ρ, (R x).real S = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ measureReal_nonneg)
      (Kernel.IsMarkovKernel.integrable ρ R hS_meas)).mp h_eq
  filter_upwards [h_ae_real] with x hx
  have hRxS : R x S = 0 :=
    ((ENNReal.toReal_eq_zero_iff (R x S)).mp hx).resolve_right (measure_ne_top (R x) S)
  exact measure_mono_null (subset_toMeasurable ρ N) hRxS

private theorem sasKernel_sa_fn {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) {Ω₁ Ω₂ : Set Ω}
    (h_disj : Disjoint Ω₁ Ω₂) (h_union : Ω₁ ∪ Ω₂ = Set.univ)
    (hΩ₁ : MeasurableSet Ω₁)
    (μ₁ μ₂ : Measure Ω) [SFinite μ₁] [SFinite μ₂]
    {f₁ f₂ : Ω → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₂_nonneg : ∀ x, 0 ≤ f₂ x)
    (hf₁_int : IntegrableOn f₁ Ω₁ μ₁) (hf₂_int : IntegrableOn f₂ Ω₂ μ₂)
    (Z : ℝ) (hZ : 0 < Z)
    {h : Fin 2 → Fin 2 → Ω → Ω → ℝ} (hh : ∀ i j, Measurable (Function.uncurry (h i j)))
    (hh_nonneg : ∀ i j x y, 0 ≤ h i j x y)
    (h_subprob : ∀ i j, ∀ x ∈ regimeSet Ω₁ Ω₂ i,
      ∫⁻ y in regimeSet Ω₁ Ω₂ j,
        mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x y ∂(regimeMeasure μ₁ μ₂ j) ≤ 1)
    {φ ψ : Ω → ℝ} (hu1 : Measurable φ) (hu2 : ∃ C, ∀ x, ‖φ x‖ ≤ C)
    (hv1 : Measurable ψ) (hv2 : ∃ C, ∀ x, ‖ψ x‖ ≤ C) :
    ∫ x, φ x * (∫ y, ψ y ∂(sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h x))
      ∂(augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z) =
    ∫ x, (∫ y, φ y ∂(sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h x)) * ψ x
      ∂(augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z) :=
  sasKernel_selfAdjoint_boundedMeasurable L h_disj h_union hΩ₁ μ₁ μ₂
    hf₁ hf₂ hf₁_nonneg hf₂_nonneg hf₁_int hf₂_int Z hZ hh hh_nonneg h_subprob hu1 hu2 hv1 hv2

/-- Self-adjointness of the Surface Augmented Sampler transition operator $R$ in $L^2_\rho(\Omega)$
(Section 5, following Equation (5.11)):
$\langle \varphi, R\psi \rangle_{L^2_\rho} = \langle R\varphi, \psi \rangle_{L^2_\rho}$ for all
$\varphi, \psi \in L^2_\rho(\Omega)$. -/
theorem sasKernel_selfAdjoint_L2 {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) {Ω₁ Ω₂ : Set Ω}
    (h_disj : Disjoint Ω₁ Ω₂) (h_union : Ω₁ ∪ Ω₂ = Set.univ)
    (hΩ₁ : MeasurableSet Ω₁)
    (μ₁ μ₂ : Measure Ω) [SFinite μ₁] [SFinite μ₂]
    {f₁ f₂ : Ω → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₂_nonneg : ∀ x, 0 ≤ f₂ x)
    (hf₁_int : IntegrableOn f₁ Ω₁ μ₁) (hf₂_int : IntegrableOn f₂ Ω₂ μ₂)
    (Z : ℝ) (hZ : 0 < Z)
    {h : Fin 2 → Fin 2 → Ω → Ω → ℝ} (hh : ∀ i j, Measurable (Function.uncurry (h i j)))
    (hh_nonneg : ∀ i j x y, 0 ≤ h i j x y)
    (h_subprob : ∀ i j, ∀ x ∈ regimeSet Ω₁ Ω₂ i,
      ∫⁻ y in regimeSet Ω₁ Ω₂ j,
        mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x y ∂(regimeMeasure μ₁ μ₂ j) ≤ 1)
    (φ ψ : MeasureTheory.Lp ℝ 2 (augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z)) :
    (∫ x, φ x * (∫ y, ψ y ∂(sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h x))
      ∂(augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z)) =
    (∫ x, (∫ y, φ y ∂(sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h x)) * ψ x
      ∂(augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z)) := by
  let R := sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h
  let ρ := augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z
  have : IsMarkovKernel R :=
    isMarkovKernel_sasKernel L h_disj h_union hΩ₁ μ₁ μ₂ hf₁ hf₂ hh h_subprob
  have : IsFiniteMeasure ρ := isFiniteMeasure_augmentedMeasure hf₁_int hf₂_int
  have h_sa := fun {u v} ↦ sasKernel_sa_fn L h_disj h_union hΩ₁ μ₁ μ₂ hf₁ hf₂ hf₁_nonneg hf₂_nonneg
    hf₁_int hf₂_int Z hZ hh hh_nonneg h_subprob (φ := u) (ψ := v)
  let mkRep : Lp ℝ 2 ρ → Ω → ℝ := fun u ↦ (Lp.aestronglyMeasurable u).mk u
  have hmk_meas : ∀ u : Lp ℝ 2 ρ, Measurable (mkRep u) := fun u ↦
    (Lp.aestronglyMeasurable u).measurable_mk
  have hmk_ae : ∀ u : Lp ℝ 2 ρ, (fun x ↦ u x) =ᵐ[ρ] mkRep u := fun u ↦
    (Lp.aestronglyMeasurable u).ae_eq_mk
  have hmk_lp : ∀ u : Lp ℝ 2 ρ, MemLp (mkRep u) 2 ρ := fun u ↦
    (Lp.memLp u).ae_eq (hmk_ae u)
  let lift : Lp ℝ 2 ρ → Lp ℝ 2 ρ := fun u ↦
    (kernel_sq_integral_le h_sa (hmk_meas u) (hmk_lp u)).1.toLp (fun x ↦ ∫ y, mkRep u y ∂(R x))
  have h_lift_ae : ∀ u : Lp ℝ 2 ρ, (fun x ↦ (lift u) x) =ᵐ[ρ] fun x ↦ ∫ y, u y ∂(R x) := by
    intro u
    have h_null : ∀ᵐ x ∂ρ, R x {y | u y ≠ mkRep u y} = 0 :=
      kernel_ae_null h_sa ((ae_iff).mp (hmk_ae u))
    filter_upwards [(kernel_sq_integral_le h_sa (hmk_meas u) (hmk_lp u)).1.coeFn_toLp, h_null]
      with x hx1 hx2
    rw [hx1]
    exact integral_congr_ae (Filter.EventuallyEq.symm (ae_iff.mpr hx2))
  have h_norm_sq : ∀ (w : Lp ℝ 2 ρ) (w₀ : Ω → ℝ), (fun x ↦ w x) =ᵐ[ρ] w₀ →
      ‖w‖ ^ 2 = ∫ x, w₀ x ^ 2 ∂ρ := by
    intro w w₀ hw
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (hw.mono fun x hx ↦ ?_)
    dsimp only at hx ⊢; rw [RCLike.inner_apply, conj_trivial, hx, sq]
  have h_lift_norm : ∀ u : Lp ℝ 2 ρ, ‖lift u‖ ≤ ‖u‖ := by
    intro u
    have h_sq_le := (kernel_sq_integral_le h_sa (hmk_meas u) (hmk_lp u)).2.1
    have h1 := h_norm_sq (lift u) _
      (kernel_sq_integral_le h_sa (hmk_meas u) (hmk_lp u)).1.coeFn_toLp
    have h2 := h_norm_sq u (mkRep u) (hmk_ae u)
    nlinarith [norm_nonneg (lift u), norm_nonneg u]
  have h_lift_sub : ∀ u v : Lp ℝ 2 ρ, lift (u - v) = lift u - lift v := by
    intro u v
    ext1
    have h_ae_diff : ∀ᵐ x ∂ρ, (u - v : Lp ℝ 2 ρ) x = mkRep u x - mkRep v x := by
      filter_upwards [Lp.coeFn_sub u v, hmk_ae u, hmk_ae v] with x hx1 hx2 hx3
      rw [hx1, Pi.sub_apply, hx2, hx3]
    have h_null_uv := kernel_ae_null h_sa ((ae_iff).mp h_ae_diff)
    have h_null_u := kernel_ae_null h_sa ((ae_iff).mp (hmk_ae u))
    have h_null_v := kernel_ae_null h_sa ((ae_iff).mp (hmk_ae v))
    filter_upwards [h_lift_ae (u - v), Lp.coeFn_sub (lift u) (lift v), h_lift_ae u, h_lift_ae v,
      h_null_uv, h_null_u, h_null_v,
      (kernel_sq_integral_le h_sa (hmk_meas u) (hmk_lp u)).2.2,
      (kernel_sq_integral_le h_sa (hmk_meas v) (hmk_lp v)).2.2] with x h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [h1, h2, Pi.sub_apply, h3, h4, integral_congr_ae (ae_iff.mpr h5),
      integral_congr_ae (ae_iff.mpr h6), integral_congr_ae (ae_iff.mpr h7), integral_sub h8 h9]
  have h_lhs_inner : (∫ x, φ x * (∫ y, ψ y ∂(R x)) ∂ρ) = inner ℝ φ (lift ψ) := by
    rw [L2.inner_def]
    refine integral_congr_ae ((h_lift_ae ψ).mono fun x hx ↦ ?_)
    dsimp only at hx ⊢; rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]
  have h_rhs_inner : (∫ x, (∫ y, φ y ∂(R x)) * ψ x ∂ρ) = inner ℝ (lift φ) ψ := by
    rw [L2.inner_def]
    refine integral_congr_ae ((h_lift_ae φ).mono fun x hx ↦ ?_)
    dsimp only at hx ⊢; rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]
  rw [h_lhs_inner, h_rhs_inner]
  refine sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _)))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  let M : ℝ := max (‖φ‖ + ‖ψ‖ + 1) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ : ℝ := min (ε / (4 * M)) 1
  have hδ : 0 < δ := lt_min (div_pos hε (mul_pos (by norm_num) hM)) zero_lt_one
  have hδ_le_one : δ ≤ 1 := min_le_right _ _
  have hδ_mul : 4 * M * δ ≤ ε :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg (by norm_num) hM.le)).trans_eq
      (mul_div_cancel₀ ε (mul_pos (by norm_num) hM).ne')
  obtain ⟨gs, hgs_dist, hgs_mem⟩ :=
    (Lp.memLp φ).exists_simpleFunc_eLpNorm_sub_lt ENNReal.ofNat_ne_top
      (ENNReal.ofReal_pos.mpr hδ).ne'
  obtain ⟨hs, hhs_dist, hhs_mem⟩ :=
    (Lp.memLp ψ).exists_simpleFunc_eLpNorm_sub_lt ENNReal.ofNat_ne_top
      (ENNReal.ofReal_pos.mpr hδ).ne'
  let g : Lp ℝ 2 ρ := hgs_mem.toLp gs
  let hLp : Lp ℝ 2 ρ := hhs_mem.toLp hs
  have h_sub_dist : ∀ (u : Lp ℝ 2 ρ) (sf : SimpleFunc Ω ℝ) (hsf : MemLp sf 2 ρ),
      eLpNorm ((u : Ω → ℝ) - ⇑sf) 2 ρ < ENNReal.ofReal δ → ‖u - hsf.toLp sf‖ ≤ δ := by
    intro u sf hsf hdist
    have h1 : eLpNorm ((u - hsf.toLp sf : Lp ℝ 2 ρ) : Ω → ℝ) 2 ρ =
        eLpNorm ((u : Ω → ℝ) - ⇑sf) 2 ρ := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub u (hsf.toLp sf), hsf.coeFn_toLp] with x hx1 hx2
      rw [hx1, Pi.sub_apply, hx2, Pi.sub_apply]
    rw [Lp.norm_def, h1]; exact ENNReal.toReal_le_of_le_ofReal hδ.le hdist.le
  have hg_sub : ‖φ - g‖ ≤ δ := h_sub_dist φ gs hgs_mem hgs_dist
  have hh_sub : ‖ψ - hLp‖ ≤ δ := h_sub_dist ψ hs hhs_mem hhs_dist
  have hψ_le_M : ‖ψ‖ ≤ M := le_max_of_le_left (by linarith [norm_nonneg φ])
  have hφ_le_M : ‖φ‖ ≤ M := le_max_of_le_left (by linarith [norm_nonneg ψ])
  have hM1 : ‖φ‖ + ‖ψ‖ + 1 ≤ M := le_max_left _ _
  have hg_norm : ‖g‖ ≤ M := by
    have : ‖g‖ ≤ ‖φ‖ + ‖φ - g‖ := by simpa [sub_sub_cancel] using norm_sub_le φ (φ - g)
    linarith [norm_nonneg ψ]
  have hh_norm : ‖hLp‖ ≤ M := by
    have : ‖hLp‖ ≤ ‖ψ‖ + ‖ψ - hLp‖ := by simpa [sub_sub_cancel] using norm_sub_le ψ (ψ - hLp)
    linarith [norm_nonneg φ]
  have h_simple_sa : inner ℝ g (lift hLp) = inner ℝ (lift g) hLp := by
    have h_bdd : ∀ sf : SimpleFunc Ω ℝ, ∃ C, ∀ x, ‖sf x‖ ≤ C := fun sf ↦
      ⟨((sf.range.sup fun r ↦ ‖r‖₊ : ℝ≥0) : ℝ), fun x ↦ by
        exact_mod_cast Finset.le_sup (f := fun r ↦ ‖r‖₊) (sf.mem_range_self x)⟩
    have h_null_g := kernel_ae_null h_sa ((ae_iff).mp hgs_mem.coeFn_toLp)
    have h_null_h := kernel_ae_null h_sa ((ae_iff).mp hhs_mem.coeFn_toLp)
    have h1 : inner ℝ g (lift hLp) = ∫ x, gs x * (∫ y, hs y ∂(R x)) ∂ρ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hgs_mem.coeFn_toLp, h_lift_ae hLp, h_null_h] with x hx1 hx2 hx3
      rw [RCLike.inner_apply, conj_trivial, hx1, hx2,
        integral_congr_ae (ae_iff.mpr hx3), mul_comm]
    have h2 : inner ℝ (lift g) hLp = ∫ x, (∫ y, gs y ∂(R x)) * hs x ∂ρ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hhs_mem.coeFn_toLp, h_lift_ae g, h_null_g] with x hx1 hx2 hx3
      rw [RCLike.inner_apply, conj_trivial, hx1, hx2,
        integral_congr_ae (ae_iff.mpr hx3), mul_comm]
    rw [h1, h2]; exact h_sa gs.measurable (h_bdd gs) hs.measurable (h_bdd hs)
  have h_decomp : inner ℝ φ (lift ψ) - inner ℝ (lift φ) ψ =
      inner ℝ (φ - g) (lift ψ) + inner ℝ g (lift (ψ - hLp)) -
        inner ℝ (lift (φ - g)) hLp - inner ℝ (lift φ) (ψ - hLp) := by
    rw [inner_sub_left φ g (lift ψ), h_lift_sub ψ hLp, inner_sub_right g,
      h_lift_sub φ g, inner_sub_left (lift φ), inner_sub_right (lift φ) ψ hLp, h_simple_sa]
    ring
  rw [h_decomp]
  calc
    |inner ℝ (φ - g) (lift ψ) + inner ℝ g (lift (ψ - hLp)) -
        inner ℝ (lift (φ - g)) hLp - inner ℝ (lift φ) (ψ - hLp)|
      ≤ |inner ℝ (φ - g) (lift ψ)| + |inner ℝ g (lift (ψ - hLp))| +
          |inner ℝ (lift (φ - g)) hLp| + |inner ℝ (lift φ) (ψ - hLp)| := by
        grw [abs_sub, abs_sub, abs_add_le]
    _ ≤ ‖φ - g‖ * ‖lift ψ‖ + ‖g‖ * ‖lift (ψ - hLp)‖ +
          ‖lift (φ - g)‖ * ‖hLp‖ + ‖lift φ‖ * ‖ψ - hLp‖ := by
        gcongr <;> exact abs_real_inner_le_norm _ _
    _ ≤ δ * ‖ψ‖ + M * ‖ψ - hLp‖ + ‖φ - g‖ * ‖hLp‖ + ‖φ‖ * ‖ψ - hLp‖ := by
        gcongr
        · exact h_lift_norm ψ
        · exact h_lift_norm (ψ - hLp)
        · exact h_lift_norm (φ - g)
        · exact h_lift_norm φ
    _ ≤ δ * M + M * δ + δ * M + M * δ := by gcongr
    _ = 4 * M * δ := by ring
    _ ≤ ε := hδ_mul

/-! ### 3. Constant-Function Pairing, Reversibility, and Stationarity -/

/-- Pairing identity $(f, 1)_\rho = (f, R 1)_\rho = (Rf, 1)_\rho$ for every $f \in L^2_\rho(\Omega)$
(Equation (5.12)). -/
theorem sasKernel_pairing_one_eq {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) {Ω₁ Ω₂ : Set Ω}
    (h_disj : Disjoint Ω₁ Ω₂) (h_union : Ω₁ ∪ Ω₂ = Set.univ)
    (hΩ₁ : MeasurableSet Ω₁)
    (μ₁ μ₂ : Measure Ω) [SFinite μ₁] [SFinite μ₂]
    {f₁ f₂ : Ω → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₂_nonneg : ∀ x, 0 ≤ f₂ x)
    (hf₁_int : IntegrableOn f₁ Ω₁ μ₁) (hf₂_int : IntegrableOn f₂ Ω₂ μ₂)
    (Z : ℝ) (hZ : 0 < Z)
    {h : Fin 2 → Fin 2 → Ω → Ω → ℝ} (hh : ∀ i j, Measurable (Function.uncurry (h i j)))
    (hh_nonneg : ∀ i j x y, 0 ≤ h i j x y)
    (h_subprob : ∀ i j, ∀ x ∈ regimeSet Ω₁ Ω₂ i,
      ∫⁻ y in regimeSet Ω₁ Ω₂ j,
        mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x y ∂(regimeMeasure μ₁ μ₂ j) ≤ 1)
    (f : MeasureTheory.Lp ℝ 2 (augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z)) :
    (∫ x, f x ∂(augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z) =
      ∫ x, f x * (∫ _, (1 : ℝ) ∂(sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h x))
        ∂(augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z)) ∧
    (∫ x, f x * (∫ _, (1 : ℝ) ∂(sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h x))
        ∂(augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z) =
      ∫ x, (∫ y, f y ∂(sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h x)) * 1
        ∂(augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z)) := by
  let R := sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h
  let ρ := augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z
  have : IsMarkovKernel R :=
    isMarkovKernel_sasKernel L h_disj h_union hΩ₁ μ₁ μ₂ hf₁ hf₂ hh h_subprob
  have : IsFiniteMeasure ρ := isFiniteMeasure_augmentedMeasure hf₁_int hf₂_int
  have h_sa := fun {u v} ↦ sasKernel_sa_fn L h_disj h_union hΩ₁ μ₁ μ₂ hf₁ hf₂ hf₁_nonneg hf₂_nonneg
    hf₁_int hf₂_int Z hZ hh hh_nonneg h_subprob (φ := u) (ψ := v)
  refine ⟨?_, ?_⟩
  · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [integral_const, probReal_univ]
  · let oneLp : Lp ℝ 2 ρ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))
    have hone_ae : (fun x ↦ oneLp x) =ᵐ[ρ] fun _ ↦ (1 : ℝ) := (memLp_const (1 : ℝ)).coeFn_toLp
    have h_null : ∀ᵐ x ∂ρ, R x {y | oneLp y ≠ 1} = 0 :=
      kernel_ae_null h_sa ((ae_iff).mp hone_ae)
    have h_l2 := sasKernel_selfAdjoint_L2 L h_disj h_union hΩ₁ μ₁ μ₂ hf₁ hf₂
      hf₁_nonneg hf₂_nonneg hf₁_int hf₂_int Z hZ hh hh_nonneg h_subprob f oneLp
    have h_lhs : (∫ x, f x * (∫ _, (1 : ℝ) ∂(R x)) ∂ρ) =
        ∫ x, f x * (∫ y, oneLp y ∂(R x)) ∂ρ := by
      refine integral_congr_ae (h_null.mono fun x hx ↦ ?_)
      dsimp only
      rw [integral_congr_ae (ae_iff.mpr hx)]
    have h_rhs : (∫ x, (∫ y, f y ∂(R x)) * oneLp x ∂ρ) =
        ∫ x, (∫ y, f y ∂(R x)) * 1 ∂ρ := by
      refine integral_congr_ae (hone_ae.mono fun x hx ↦ ?_)
      dsimp only at hx ⊢
      rw [hx]
    rw [h_lhs, h_l2, h_rhs]

/-- Reversibility (detailed balance) of the Surface Augmented Sampler transition kernel $R$
with respect to $\rho$ (Equation (5.12)). -/
theorem sasKernel_isReversible {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) {Ω₁ Ω₂ : Set Ω}
    (h_disj : Disjoint Ω₁ Ω₂) (h_union : Ω₁ ∪ Ω₂ = Set.univ)
    (hΩ₁ : MeasurableSet Ω₁)
    (μ₁ μ₂ : Measure Ω) [SFinite μ₁] [SFinite μ₂]
    {f₁ f₂ : Ω → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₂_nonneg : ∀ x, 0 ≤ f₂ x)
    (hf₁_int : IntegrableOn f₁ Ω₁ μ₁) (hf₂_int : IntegrableOn f₂ Ω₂ μ₂)
    (Z : ℝ) (hZ : 0 < Z)
    {h : Fin 2 → Fin 2 → Ω → Ω → ℝ} (hh : ∀ i j, Measurable (Function.uncurry (h i j)))
    (hh_nonneg : ∀ i j x y, 0 ≤ h i j x y)
    (h_subprob : ∀ i j, ∀ x ∈ regimeSet Ω₁ Ω₂ i,
      ∫⁻ y in regimeSet Ω₁ Ω₂ j,
        mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x y ∂(regimeMeasure μ₁ μ₂ j) ≤ 1) :
    ProbabilityTheory.Kernel.IsReversible
      (sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h)
      (augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z) := by
  have : IsMarkovKernel (sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h) :=
    isMarkovKernel_sasKernel L h_disj h_union hΩ₁ μ₁ μ₂ hf₁ hf₂ hh h_subprob
  have : IsFiniteMeasure (augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z) :=
    isFiniteMeasure_augmentedMeasure hf₁_int hf₂_int
  intro A B hA hB
  have h_sa := sasKernel_sa_fn L h_disj h_union hΩ₁ μ₁ μ₂ hf₁ hf₂ hf₁_nonneg hf₂_nonneg
    hf₁_int hf₂_int Z hZ hh hh_nonneg h_subprob
    (φ := A.indicator (fun _ ↦ (1 : ℝ))) (measurable_one.indicator hA)
    ⟨1, fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]⟩
    (ψ := B.indicator (fun _ ↦ (1 : ℝ))) (measurable_one.indicator hB)
    ⟨1, fun x ↦ by by_cases hx : x ∈ B <;> simp [hx]⟩
  have h_lhs : (∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x *
      (∫ y, B.indicator (fun _ ↦ (1 : ℝ)) y ∂(sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h x))
      ∂(augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z)) =
      ∫ x in A, (sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h x).real B
        ∂(augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z) := by
    simp_rw [integral_indicator_const (1 : ℝ) hB, smul_eq_mul, mul_one]
    have h_ind : ∀ x, A.indicator (fun _ ↦ (1 : ℝ)) x *
        (sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h x).real B =
        A.indicator (fun x ↦ (sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h x).real B) x := fun x ↦ by
      by_cases hx : x ∈ A <;> simp [hx]
    simp_rw [h_ind, integral_indicator hA]
  have h_rhs : (∫ x, (∫ y, A.indicator (fun _ ↦ (1 : ℝ)) y
      ∂(sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h x)) * B.indicator (fun _ ↦ (1 : ℝ)) x
      ∂(augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z)) =
      ∫ x in B, (sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h x).real A
        ∂(augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z) := by
    simp_rw [integral_indicator_const (1 : ℝ) hA, smul_eq_mul, mul_one]
    have h_ind : ∀ x, (sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h x).real A *
        B.indicator (fun _ ↦ (1 : ℝ)) x =
        B.indicator (fun x ↦ (sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h x).real A) x := fun x ↦ by
      by_cases hx : x ∈ B <;> simp [hx]
    simp_rw [h_ind, integral_indicator hB]
  rw [h_lhs, h_rhs] at h_sa
  have h_intA : IntegrableOn (fun x ↦ (sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h x).real B) A
      (augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z) :=
    (Kernel.IsMarkovKernel.integrable _ _ hB).integrableOn
  have h_intB : IntegrableOn (fun x ↦ (sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h x).real A) B
      (augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z) :=
    (Kernel.IsMarkovKernel.integrable _ _ hA).integrableOn
  have h_ofReal := congrArg ENNReal.ofReal h_sa
  rw [ofReal_integral_eq_lintegral_ofReal h_intA (ae_of_all _ fun _ ↦ measureReal_nonneg),
    ofReal_integral_eq_lintegral_ofReal h_intB (ae_of_all _ fun _ ↦ measureReal_nonneg)]
    at h_ofReal
  simpa only [Measure.real, ENNReal.ofReal_toReal
    (measure_ne_top (sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h _) _)] using h_ofReal

/-- Invariance of the augmented target measure $\rho$ under the Surface Augmented Sampler
transition kernel $R$ (Equation (5.13)). -/
theorem sasKernel_invariant {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) {Ω₁ Ω₂ : Set Ω}
    (h_disj : Disjoint Ω₁ Ω₂) (h_union : Ω₁ ∪ Ω₂ = Set.univ)
    (hΩ₁ : MeasurableSet Ω₁)
    (μ₁ μ₂ : Measure Ω) [SFinite μ₁] [SFinite μ₂]
    {f₁ f₂ : Ω → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₂_nonneg : ∀ x, 0 ≤ f₂ x)
    (hf₁_int : IntegrableOn f₁ Ω₁ μ₁) (hf₂_int : IntegrableOn f₂ Ω₂ μ₂)
    (Z : ℝ) (hZ : 0 < Z)
    {h : Fin 2 → Fin 2 → Ω → Ω → ℝ} (hh : ∀ i j, Measurable (Function.uncurry (h i j)))
    (hh_nonneg : ∀ i j x y, 0 ≤ h i j x y)
    (h_subprob : ∀ i j, ∀ x ∈ regimeSet Ω₁ Ω₂ i,
      ∫⁻ y in regimeSet Ω₁ Ω₂ j,
        mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x y ∂(regimeMeasure μ₁ μ₂ j) ≤ 1) :
    ProbabilityTheory.Kernel.Invariant
      (sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h)
      (augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z) := by
  have : IsMarkovKernel (sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h) :=
    isMarkovKernel_sasKernel L h_disj h_union hΩ₁ μ₁ μ₂ hf₁ hf₂ hh h_subprob
  exact (sasKernel_isReversible L h_disj h_union hΩ₁ μ₁ μ₂ hf₁ hf₂ hf₁_nonneg hf₂_nonneg
    hf₁_int hf₂_int Z hZ hh hh_nonneg h_subprob).invariant

/-- Set-wise extended-nonnegative stationarity $\rho(A) = \int R(x, A) \rho(dx)$ for every
measurable set $A$ (Equation (5.13)). -/
theorem sasKernel_invariant_lintegral {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) {Ω₁ Ω₂ : Set Ω}
    (h_disj : Disjoint Ω₁ Ω₂) (h_union : Ω₁ ∪ Ω₂ = Set.univ)
    (hΩ₁ : MeasurableSet Ω₁)
    (μ₁ μ₂ : Measure Ω) [SFinite μ₁] [SFinite μ₂]
    {f₁ f₂ : Ω → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₂_nonneg : ∀ x, 0 ≤ f₂ x)
    (hf₁_int : IntegrableOn f₁ Ω₁ μ₁) (hf₂_int : IntegrableOn f₂ Ω₂ μ₂)
    (Z : ℝ) (hZ : 0 < Z)
    {h : Fin 2 → Fin 2 → Ω → Ω → ℝ} (hh : ∀ i j, Measurable (Function.uncurry (h i j)))
    (hh_nonneg : ∀ i j x y, 0 ≤ h i j x y)
    (h_subprob : ∀ i j, ∀ x ∈ regimeSet Ω₁ Ω₂ i,
      ∫⁻ y in regimeSet Ω₁ Ω₂ j,
        mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x y ∂(regimeMeasure μ₁ μ₂ j) ≤ 1)
    {A : Set Ω} (hA : MeasurableSet A) :
    augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z A =
      ∫⁻ x, sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h x A
        ∂(augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z) := by
  have h_inv := sasKernel_invariant L h_disj h_union hΩ₁ μ₁ μ₂ hf₁ hf₂ hf₁_nonneg hf₂_nonneg
    hf₁_int hf₂_int Z hZ hh hh_nonneg h_subprob
  have h1 : (augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z).bind
      (sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h) =
      augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z := h_inv.def
  conv_lhs => rw [← h1]
  rw [Measure.bind_apply hA (Kernel.aemeasurable _)]

/-- Set-wise real-valued stationarity $\rho(A) = \int R(x, A) \rho(dx)$ for every measurable set
$A$ (Equation (5.13)). -/
theorem sasKernel_invariant_real {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) {Ω₁ Ω₂ : Set Ω}
    (h_disj : Disjoint Ω₁ Ω₂) (h_union : Ω₁ ∪ Ω₂ = Set.univ)
    (hΩ₁ : MeasurableSet Ω₁)
    (μ₁ μ₂ : Measure Ω) [SFinite μ₁] [SFinite μ₂]
    {f₁ f₂ : Ω → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₂_nonneg : ∀ x, 0 ≤ f₂ x)
    (hf₁_int : IntegrableOn f₁ Ω₁ μ₁) (hf₂_int : IntegrableOn f₂ Ω₂ μ₂)
    (Z : ℝ) (hZ : 0 < Z)
    {h : Fin 2 → Fin 2 → Ω → Ω → ℝ} (hh : ∀ i j, Measurable (Function.uncurry (h i j)))
    (hh_nonneg : ∀ i j x y, 0 ≤ h i j x y)
    (h_subprob : ∀ i j, ∀ x ∈ regimeSet Ω₁ Ω₂ i,
      ∫⁻ y in regimeSet Ω₁ Ω₂ j,
        mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x y ∂(regimeMeasure μ₁ μ₂ j) ≤ 1)
    {A : Set Ω} (hA : MeasurableSet A) :
    (augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z).real A =
      ∫ x, (sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h x).real A
        ∂(augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z) := by
  have : IsMarkovKernel (sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h) :=
    isMarkovKernel_sasKernel L h_disj h_union hΩ₁ μ₁ μ₂ hf₁ hf₂ hh h_subprob
  have : IsFiniteMeasure (augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z) :=
    isFiniteMeasure_augmentedMeasure hf₁_int hf₂_int
  have h_lint := sasKernel_invariant_lintegral L h_disj h_union hΩ₁ μ₁ μ₂ hf₁ hf₂ hf₁_nonneg
    hf₂_nonneg hf₁_int hf₂_int Z hZ hh hh_nonneg h_subprob hA
  have h_int : Integrable (fun x ↦ (sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h x).real A)
      (augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z) :=
    Kernel.IsMarkovKernel.integrable _ _ hA
  rw [Measure.real, h_lint,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ measureReal_nonneg)
      h_int.aestronglyMeasurable]
  congr 1
  refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact (ENNReal.ofReal_toReal (measure_ne_top (sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h x) A)).symm

end Papers.arxiv_2206_05644
