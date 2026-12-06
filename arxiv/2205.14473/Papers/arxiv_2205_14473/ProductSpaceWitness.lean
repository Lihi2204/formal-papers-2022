module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congliang Chen, Li Shen, Wei Liu, Zhi-Quan
   Luo, "Efficient-Adam: Communication-Efficient Distributed Adam", arXiv:2205.14473 (v1),
   https://arxiv.org/abs/2205.14473. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14473.Convergence
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Efficient-Adam: Product-Space Random Index Bridge and Non-Convex Witness (`arXiv:2205.14473v1`)

Connects the finite-horizon uniform time-average `(1 / T) ∑_{t=0}^{T-1} 𝔼[‖∇F(x_t)‖^2]` to the
expectation `𝔼[‖∇F(x_τ^T)‖^2]` over an independent uniform random iterate index `τ ∈ Fin T` on
the product probability space `Ω × Fin T`, and constructs a concrete non-convex `L`-smooth
objective on `EuclideanSpace ℝ (Fin 2)` with an explicit `2`-worker product-space Rademacher
stochastic gradient process witnessing joint non-vacuity of the main complexity theorems.

## Main declarations

- **Random-index product measure equivalence**: `uniformFinPMF`, `expected_uniform_pick_eq`,
  `expected_grad_norm_sq_tau_eq`, `complexity_quantization_tau`, `compressor_complexity_tau`,
  `bit_complexity_quantization_tau`.
- **Non-convex smooth objective**: `witnessObjective`, `witnessObjective_lower_bound`,
  `witnessObjective_not_convexOn`, `witnessObjective_differentiable`,
  `witnessObjective_gradient`, `witnessObjective_lipschitz`.
- **Canonical product probability space & filtered stochastic gradients**:
  `WitnessSampleSpace`, `witnessMeasure`, `witnessFiltration`, `witnessStochGrad`,
  `stronglyMeasurable_witnessStochGrad`, `witnessStochGrad_norm_le`, `witnessStochGrad_unbiased`.
- **Joint non-vacuity witnesses**: `witnessQuantizationComplexity`,
  `witnessCompressorComplexity`, `witnessLogFloorBitComplexity`, `witnessBitComplexity`.
-/

public section

namespace Papers.arxiv_2205_14473

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Random-Index Product Probability Space Equivalence -/

/-- Uniform probability mass function on `Fin T` for `NeZero T`. -/
noncomputable def uniformFinPMF (T : ℕ) [NeZero T] : PMF (Fin T) :=
  PMF.ofFintype (fun _ : Fin T ↦ (T : ℝ≥0∞)⁻¹) (by
    have hT0 : (T : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne T)
    have hTtop : (T : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top T
    simp [Finset.card_univ, Fintype.card_fin, ENNReal.mul_inv_cancel hT0 hTtop])

theorem uniformFinPMF_apply (T : ℕ) [NeZero T] (t : Fin T) :
    uniformFinPMF T t = (T : ℝ≥0∞)⁻¹ :=
  PMF.ofFintype_apply _ t

/-- Expectation over an independent uniform random iterate index `τ ∈ Fin T` on `Ω × Fin T`
equals the finite-horizon average `(T : ℝ)⁻¹ * ∑ t : Fin T, ∫ ω, φ t ω ∂μ`. -/
theorem expected_uniform_pick_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (T : ℕ) [NeZero T] (φ : Fin T → Ω → ℝ)
    (hφ : ∀ t : Fin T, Integrable (φ t) μ) :
    ∫ z : Ω × Fin T, φ z.2 z.1 ∂(μ.prod (uniformFinPMF T).toMeasure) =
      (T : ℝ)⁻¹ * ∑ t : Fin T, ∫ ω, φ t ω ∂μ := by
  let ν : Measure (Fin T) := (uniformFinPMF T).toMeasure
  have h1f : AEStronglyMeasurable (fun z : Ω × Fin T ↦ φ z.2 z.1) (μ.prod ν) := by
    have heq : (fun z : Ω × Fin T ↦ φ z.2 z.1) =
        fun z : Ω × Fin T ↦ ∑ t : Fin T,
          Set.indicator {w : Ω × Fin T | w.2 = t} (fun w ↦ φ t w.1) z := by
      ext ⟨ω, s⟩
      simp [Set.indicator_apply]
    rw [heq]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun t _ ↦ ?_
    exact (aestronglyMeasurable_indicator_iff
      (measurableSet_eq_fun measurable_snd measurable_const)).mpr
      (((hφ t).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mono_measure Measure.restrict_le_self)
  have hprod_int : Integrable (fun z : Ω × Fin T ↦ φ z.2 z.1) (μ.prod ν) := by
    rw [integrable_prod_iff h1f]
    refine ⟨ae_of_all μ fun ω ↦ Integrable.of_finite, ?_⟩
    have heq_norm : (fun ω : Ω ↦ ∫ t : Fin T, ‖φ t ω‖ ∂ν) =
        fun ω : Ω ↦ ∑ t : Fin T, ν.real {t} * ‖φ t ω‖ := by
      ext ω
      simpa [smul_eq_mul] using integral_fintype (Integrable.of_finite (f := fun t ↦ ‖φ t ω‖))
    rw [heq_norm]
    induction (Finset.univ : Finset (Fin T)) using Finset.induction_on with
    | empty => simp
    | insert t s hts ih =>
      simp_rw [Finset.sum_insert hts]
      exact ((hφ t).norm.const_mul (ν.real {t})).add ih
  rw [integral_prod_symm _ hprod_int]
  have hinter : Integrable (fun t : Fin T ↦ ∫ ω, φ t ω ∂μ) ν := Integrable.of_finite
  rw [integral_fintype hinter]
  have hν_real : ∀ t : Fin T, ν.real {t} = (T : ℝ)⁻¹ := fun t ↦ by
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ t (MeasurableSet.singleton t),
      uniformFinPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hν_real, smul_eq_mul, ← Finset.mul_sum]

/-- Product-space expectation of `‖gradient F (x_τ)‖^2` for `τ ~ Uniform(Fin T)` equals the
time-averaged expected squared gradient norm along an Efficient-Adam trajectory. -/
theorem expected_grad_norm_sq_tau_eq {Ω : Type*} [mΩ : MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {d N : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps L : ℝ) (T : ℕ) [NeZero T]
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    {δ_s δ_s' δ_w δ_w' : ℝ}
    (hL : 0 ≤ L) (hF_lip : ∀ x y, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hθ0 : 0 < θ) (heps : 0 ≤ eps)
    (hγ : β < 1 - θ / (T : ℝ))
    (hQs_meas : Measurable Q_s) (hQw_meas : Measurable Q_w)
    (hg_meas : ∀ t < T, ∀ i, Measurable (g t i))
    (hδs0 : 0 < δ_s) (hδs1 : δ_s ≤ 1) (hδs' : 0 ≤ δ_s')
    (hδw0 : 0 < δ_w) (hδw1 : δ_w ≤ 1) (hδw' : 0 ≤ δ_w')
    (hQs_err : ∀ t < T, ∀ ω, QsErrAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) δ_s δ_s' t)
    (hQw_err : ∀ t < T, ∀ i, ∀ ω,
      QwErrAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) δ_w δ_w' t i)
    (hQw_norm : ∀ t < T, ∀ i, ∀ ω,
      QwNormAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) δ_w t i) :
    ∫ z : Ω × Fin T, ‖gradient F
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' z.1) z.2.1).x‖ ^ 2
        ∂((volume : Measure Ω).prod (uniformFinPMF T).toMeasure) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖gradient F
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).x‖ ^ 2 ∂volume := by
  have hT_pos : 0 < T := NeZero.pos T
  rw [expected_uniform_pick_eq (volume : Measure Ω) T
    (fun (t : Fin T) (ω : Ω) ↦
      ‖gradient F
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t.1).x‖ ^ 2)
    fun t ↦ ?_]
  · rw [Fin.sum_univ_eq_sum_range
      (fun t : ℕ ↦ ∫ ω, ‖gradient F
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).x‖ ^ 2 ∂volume) T]
  · obtain ⟨B_grad, _, _, _, _, _, _, _, hbd⟩ :=
      trajectory_bounds_of_quant F x₁ α β θ eps L T Q_s Q_w hF_lip
        hT_pos hβ0 hβ1 hθ0 heps hγ hδs0 hδs1 hδs' hδw0 hδw1 hδw' t.1
    have hst_m := measurable_efficientAdamState_lt (constFiltration mΩ.toMeasurableSpace)
      x₁ α β θ eps T hQs_meas hQw_meas g
      (fun k hk i ↦ (hg_meas k (lt_trans hk t.isLt) i).stronglyMeasurable)
      (le_refl t.1)
    have hgrad_m : Measurable fun ω : Ω ↦
        gradient F (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t.1).x :=
      (continuous_gradient_of_lip hL hF_lip).measurable.comp hst_m.1
    refine Integrable.of_bound (hgrad_m.norm.pow_const 2).aestronglyMeasurable (B_grad ^ 2)
      (ae_of_all volume fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hω := (hbd (fun k i' ↦ g k i' ω)
      (fun l hl ↦ hQs_err l (lt_trans hl t.isLt) ω)
      (fun l hl i ↦ hQw_err l (lt_trans hl t.isLt) i ω)
      (fun l hl i ↦ hQw_norm l (lt_trans hl t.isLt) i ω)).1
    exact pow_le_pow_left₀ (norm_nonneg _) hω 2

/-! ### Concrete Non-Convex Smooth Objective on `EuclideanSpace ℝ (Fin 2)` -/

/-- Non-convex smooth objective `F(x) = (1 - cos x₀) / 2 + (1 - cos x₁) / 2`
on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def witnessObjective (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 - Real.cos (x 0)) / 2 + (1 - Real.cos (x 1)) / 2

theorem witnessObjective_def (x : EuclideanSpace ℝ (Fin 2)) :
    witnessObjective x = (1 - Real.cos (x 0)) / 2 + (1 - Real.cos (x 1)) / 2 := rfl

/-- Global lower bound `0 ≤ witnessObjective x`. -/
theorem witnessObjective_lower_bound (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ witnessObjective x := by
  rw [witnessObjective_def]
  have h0 : Real.cos (x 0) ≤ 1 := Real.cos_le_one (x 0)
  have h1 : Real.cos (x 1) ≤ 1 := Real.cos_le_one (x 1)
  linarith

/-- `witnessObjective` is strictly non-convex on `Set.univ`. -/
theorem witnessObjective_not_convexOn :
    ¬ ConvexOn ℝ Set.univ witnessObjective := by
  intro hconv
  let x : EuclideanSpace ℝ (Fin 2) := 0
  let y : EuclideanSpace ℝ (Fin 2) := vecOfFn ![2 * Real.pi, 0]
  have hineq := hconv.2 (Set.mem_univ x) (Set.mem_univ y)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hx : witnessObjective x = 0 := by
    simp [witnessObjective_def, x]
  have hy : witnessObjective y = 0 := by
    simp [witnessObjective_def, y]
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = vecOfFn ![Real.pi, 0] := by
    ext j
    fin_cases j <;> simp [x, y]
  have hval : witnessObjective ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) = 1 := by
    rw [hmid, witnessObjective_def]
    simp
  rw [hx, hy, hval] at hineq
  norm_num at hineq

/-- Exact gradient of `witnessObjective` at `x`: `∇F(x) = (sin x₀ / 2, sin x₁ / 2)`. -/
theorem witnessObjective_hasGradientAt (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt witnessObjective (vecOfFn ![Real.sin (x 0) / 2, Real.sin (x 1) / 2]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj 0
  let p1 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj 1
  have d0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 - Real.cos (z 0)) / 2)
      ((Real.sin (x 0) / 2) • p0) x := by
    have hc : HasDerivAt (fun r : ℝ ↦ (1 - Real.cos r) / 2) (Real.sin (x 0) / 2) (x 0) := by
      convert ((hasDerivAt_const (x 0) (1 : ℝ)).sub (Real.hasDerivAt_cos (x 0))).div_const 2
        using 1
      ring
    exact hc.comp_hasFDerivAt x p0.hasFDerivAt
  have d1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 - Real.cos (z 1)) / 2)
      ((Real.sin (x 1) / 2) • p1) x := by
    have hc : HasDerivAt (fun r : ℝ ↦ (1 - Real.cos r) / 2) (Real.sin (x 1) / 2) (x 1) := by
      convert ((hasDerivAt_const (x 1) (1 : ℝ)).sub (Real.hasDerivAt_cos (x 1))).div_const 2
        using 1
      ring
    exact hc.comp_hasFDerivAt x p1.hasFDerivAt
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      (vecOfFn ![Real.sin (x 0) / 2, Real.sin (x 1) / 2]) =
      (Real.sin (x 0) / 2) • p0 + (Real.sin (x 1) / 2) • p1 := by
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj,
      InnerProductSpace.toDual_apply_apply, inner_eq_sum_mul, Fin.sum_univ_two,
      vecOfFn_apply, Matrix.cons_val_zero, Matrix.cons_val_one, p0, p1]
  rw [hdual]
  exact d0.add d1

theorem witnessObjective_differentiable : Differentiable ℝ witnessObjective :=
  fun x ↦ (witnessObjective_hasGradientAt x).differentiableAt

theorem witnessObjective_gradient (x : EuclideanSpace ℝ (Fin 2)) :
    gradient witnessObjective x = vecOfFn ![Real.sin (x 0) / 2, Real.sin (x 1) / 2] :=
  (witnessObjective_hasGradientAt x).gradient

/-- `(1 / 2)`-Lipschitz continuity of `gradient witnessObjective`. -/
theorem witnessObjective_lipschitz (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖gradient witnessObjective x - gradient witnessObjective y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
  have hsq : ‖gradient witnessObjective x - gradient witnessObjective y‖ ^ 2 ≤
      ((1 / 2 : ℝ) * ‖x - y‖) ^ 2 := by
    rw [witnessObjective_gradient, witnessObjective_gradient, mul_pow, norm_sq_eq_sum_sq,
      norm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two]
    have hdiff0 : (vecOfFn ![Real.sin (x 0) / 2, Real.sin (x 1) / 2] -
        vecOfFn ![Real.sin (y 0) / 2, Real.sin (y 1) / 2]) 0 =
        (Real.sin (x 0) - Real.sin (y 0)) / 2 := by
      simp; ring
    have hdiff1 : (vecOfFn ![Real.sin (x 0) / 2, Real.sin (x 1) / 2] -
        vecOfFn ![Real.sin (y 0) / 2, Real.sin (y 1) / 2]) 1 =
        (Real.sin (x 1) - Real.sin (y 1)) / 2 := by
      simp; ring
    have hsin_le : ∀ a b : ℝ, |Real.sin a - Real.sin b| ≤ |a - b| := fun a b ↦ by
      rw [Real.sin_sub_sin, abs_mul, abs_mul, (by norm_num : |(2 : ℝ)| = 2)]
      calc 2 * |Real.sin ((a - b) / 2)| * |Real.cos ((a + b) / 2)|
          ≤ 2 * |(a - b) / 2| * 1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num))
              (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ = |a - b| := by rw [abs_div, (by norm_num : |(2 : ℝ)| = 2)]; ring
    have h0 : ((Real.sin (x 0) - Real.sin (y 0)) / 2) ^ 2 ≤
        (1 / 4 : ℝ) * ((x - y) 0) ^ 2 := by
      rw [div_pow, ← sq_abs (Real.sin (x 0) - Real.sin (y 0)), ← sq_abs ((x - y) 0)]
      have hs0 := pow_le_pow_left₀ (abs_nonneg _) (hsin_le (x 0) (y 0)) 2
      change |Real.sin (x 0) - Real.sin (y 0)| ^ 2 ≤ |(x - y) 0| ^ 2 at hs0
      linarith
    have h1 : ((Real.sin (x 1) - Real.sin (y 1)) / 2) ^ 2 ≤
        (1 / 4 : ℝ) * ((x - y) 1) ^ 2 := by
      rw [div_pow, ← sq_abs (Real.sin (x 1) - Real.sin (y 1)), ← sq_abs ((x - y) 1)]
      have hs1 := pow_le_pow_left₀ (abs_nonneg _) (hsin_le (x 1) (y 1)) 2
      change |Real.sin (x 1) - Real.sin (y 1)| ^ 2 ≤ |(x - y) 1| ^ 2 at hs1
      linarith
    rw [hdiff0, hdiff1]
    linarith
  exact le_of_sq_le_sq hsq (by positivity)

/-! ### Canonical Product Probability Space and Filtered Stochastic Gradients -/

/-- Canonical finite product sample space `Fin T → Fin 2 → Bool` for `T` iterations and `2`
workers. -/
@[ext] structure WitnessSampleSpace (T : ℕ) where
  /-- Per-iteration, per-worker binary outcome array `Fin T → Fin 2 → Bool`. -/
  coord : Fin T → Fin 2 → Bool

instance (T : ℕ) : Fintype (WitnessSampleSpace T) :=
  Fintype.ofEquiv (Fin T → Fin 2 → Bool)
    ⟨WitnessSampleSpace.mk, WitnessSampleSpace.coord, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance (T : ℕ) : MeasurableSpace (WitnessSampleSpace T) := ⊤

instance (T : ℕ) : MeasurableSingletonClass (WitnessSampleSpace T) :=
  ⟨fun _ ↦ trivial⟩

/-- Fair Bernoulli probability mass function on `Bool`. -/
noncomputable def fairBoolPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹) (by
    simp only [Fintype.sum_bool]
    exact ENNReal.inv_two_add_inv_two)

theorem fairBoolPMF_apply (b : Bool) : fairBoolPMF b = (2 : ℝ≥0∞)⁻¹ :=
  PMF.ofFintype_apply _ b

private lemma measurable_witnessSampleMk (T : ℕ) :
    Measurable (WitnessSampleSpace.mk : (Fin T → Fin 2 → Bool) → WitnessSampleSpace T) :=
  measurable_of_finite _

/-- Canonical product probability measure on `WitnessSampleSpace T`. -/
@[expose] noncomputable def witnessMeasure (T : ℕ) : Measure (WitnessSampleSpace T) :=
  Measure.map WitnessSampleSpace.mk
    (Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin 2 ↦ fairBoolPMF.toMeasure)

noncomputable instance instMeasureSpaceWitnessSampleSpace (T : ℕ) :
    MeasureSpace (WitnessSampleSpace T) where
  volume := witnessMeasure T

instance instIsProbabilityMeasureWitnessSampleSpace (T : ℕ) :
    IsProbabilityMeasure (volume : Measure (WitnessSampleSpace T)) := by
  change IsProbabilityMeasure (witnessMeasure T)
  rw [witnessMeasure]
  exact ⟨by
    rw [Measure.map_apply (measurable_witnessSampleMk T) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- Coordinate restriction of a sample path `ω : WitnessSampleSpace T` to iterations `< t`. -/
abbrev witnessPrefixProj (T t : ℕ) (ω : WitnessSampleSpace T) :
    {k : Fin T // (k : ℕ) < t} → Fin 2 → Bool :=
  fun k ↦ ω.coord k.1

/-- Discrete-time natural filtration on `WitnessSampleSpace T` generated by sample outcomes
strictly before iteration `t`. -/
@[expose] def witnessFiltration (T : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (WitnessSampleSpace T)) where
  seq t := MeasurableSpace.comap (witnessPrefixProj T t) MeasurableSpace.pi
  mono' s t hst := by
    intro U hU
    rw [MeasurableSpace.measurableSet_comap] at hU ⊢
    obtain ⟨V, hV, rfl⟩ := hU
    let φ : ({k : Fin T // (k : ℕ) < t} → Fin 2 → Bool) →
        ({k : Fin T // (k : ℕ) < s} → Fin 2 → Bool) :=
      fun x k ↦ x ⟨k.1, lt_of_lt_of_le k.2 hst⟩
    have hφ : Measurable φ :=
      measurable_pi_iff.mpr fun k ↦
        measurable_pi_apply (⟨k.1, lt_of_lt_of_le k.2 hst⟩ : {k : Fin T // (k : ℕ) < t})
    exact ⟨φ ⁻¹' V, hφ hV, rfl⟩
  le' _ := le_top

/-- Symmetric Rademacher sign `±1` on `Bool`. -/
@[expose] def witnessRadNoise (b : Bool) : ℝ :=
  if b then 1 else -1

@[simp]
theorem abs_witnessRadNoise (b : Bool) : |witnessRadNoise b| = 1 := by
  cases b <;> simp [witnessRadNoise]

/-- Standard coordinate basis vector in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def witnessBasisVec (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  vecOfFn fun j ↦ if i = j then 1 else 0

theorem norm_witnessBasisVec (i : Fin 2) : ‖witnessBasisVec i‖ = 1 := by
  have hsq : ‖witnessBasisVec i‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum_sq, Fin.sum_univ_two]
    fin_cases i <;> simp [witnessBasisVec]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

/-- Trajectory state of `Efficient-Adam` driven by the canonical filtered Rademacher stochastic
gradients on `WitnessSampleSpace T`. -/
@[expose] noncomputable def witnessState (x₁ : EuclideanSpace ℝ (Fin 2)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (ω : WitnessSampleSpace T) : ℕ → EfficientAdamState 2 2
  | 0 => EfficientAdamState.init x₁ eps
  | t + 1 =>
      let st := witnessState x₁ α β θ eps T Q_s Q_w ω t
      let gt : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦
        gradient witnessObjective st.x +
          (if ht : t < T then witnessRadNoise (ω.coord ⟨t, ht⟩ i) else 0) • witnessBasisVec i
      efficientAdamStep (adamAlphaStep α T) β (adamThetaStep θ T) Q_s Q_w st gt

/-- Filtered stochastic gradient oracle on `WitnessSampleSpace T` adding independent coordinate
Rademacher noise to `∇witnessObjective(x_t)`. -/
@[expose] noncomputable def witnessStochGrad (x₁ : EuclideanSpace ℝ (Fin 2)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (t : ℕ) (i : Fin 2) (ω : WitnessSampleSpace T) : EuclideanSpace ℝ (Fin 2) :=
  gradient witnessObjective (witnessState x₁ α β θ eps T Q_s Q_w ω t).x +
    (if ht : t < T then witnessRadNoise (ω.coord ⟨t, ht⟩ i) else 0) • witnessBasisVec i

theorem witnessState_eq_efficientAdamRun (x₁ : EuclideanSpace ℝ (Fin 2)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (ω : WitnessSampleSpace T) (t : ℕ) :
    efficientAdamRun x₁ α β θ eps T Q_s Q_w
        (fun k i' ↦ witnessStochGrad x₁ α β θ eps T Q_s Q_w k i' ω) t =
      witnessState x₁ α β θ eps T Q_s Q_w ω t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [efficientAdamRun_succ, ih]
    rfl

private lemma measurable_witnessState (x₁ : EuclideanSpace ℝ (Fin 2)) (α β θ eps : ℝ) (T : ℕ)
    {Q_s Q_w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hQs_meas : Measurable Q_s) (hQw_meas : Measurable Q_w) (t : ℕ) :
    Measurable[witnessFiltration T t] (fun ω ↦ (witnessState x₁ α β θ eps T Q_s Q_w ω t).x) ∧
      Measurable[witnessFiltration T t]
        (fun ω ↦ (witnessState x₁ α β θ eps T Q_s Q_w ω t).eServer) ∧
      (∀ i, Measurable[witnessFiltration T t]
        (fun ω ↦ (witnessState x₁ α β θ eps T Q_s Q_w ω t).eWorker i)) ∧
      (∀ i j, Measurable[witnessFiltration T t]
        (fun ω ↦ (witnessState x₁ α β θ eps T Q_s Q_w ω t).m i j)) ∧
      (∀ i j, Measurable[witnessFiltration T t]
        (fun ω ↦ (witnessState x₁ α β θ eps T Q_s Q_w ω t).v i j)) := by
  let ℱ := witnessFiltration T
  induction t with
  | zero =>
    refine ⟨measurable_const, measurable_const, fun _ ↦ measurable_const,
      fun _ _ ↦ measurable_const, fun _ _ ↦ measurable_const⟩
  | succ t ih =>
    have hm_x : Measurable[ℱ (t + 1)]
        (fun ω ↦ (witnessState x₁ α β θ eps T Q_s Q_w ω t).x) :=
      ih.1.mono (ℱ.mono (Nat.le_succ t)) le_rfl
    have hm_eS : Measurable[ℱ (t + 1)]
        (fun ω ↦ (witnessState x₁ α β θ eps T Q_s Q_w ω t).eServer) :=
      ih.2.1.mono (ℱ.mono (Nat.le_succ t)) le_rfl
    have hm_eW : ∀ i, Measurable[ℱ (t + 1)]
        (fun ω ↦ (witnessState x₁ α β θ eps T Q_s Q_w ω t).eWorker i) :=
      fun i ↦ (ih.2.2.1 i).mono (ℱ.mono (Nat.le_succ t)) le_rfl
    have hm_m : ∀ i j, Measurable[ℱ (t + 1)]
        (fun ω ↦ (witnessState x₁ α β θ eps T Q_s Q_w ω t).m i j) :=
      fun i j ↦ (ih.2.2.2.1 i j).mono (ℱ.mono (Nat.le_succ t)) le_rfl
    have hm_v : ∀ i j, Measurable[ℱ (t + 1)]
        (fun ω ↦ (witnessState x₁ α β θ eps T Q_s Q_w ω t).v i j) :=
      fun i j ↦ (ih.2.2.2.2 i j).mono (ℱ.mono (Nat.le_succ t)) le_rfl
    have hm_noise : ∀ i : Fin 2, Measurable[ℱ (t + 1)]
        (fun ω : WitnessSampleSpace T ↦
          (if ht : t < T then witnessRadNoise (ω.coord ⟨t, ht⟩ i) else 0) •
            witnessBasisVec i) := by
      intro i
      by_cases ht : t < T
      · simp only [ht, ↓reduceDIte]
        let k₀ : {k : Fin T // (k : ℕ) < t + 1} := ⟨⟨t, ht⟩, Nat.lt_succ_self t⟩
        have hrow : Measurable[ℱ (t + 1)] (fun ω : WitnessSampleSpace T ↦ ω.coord ⟨t, ht⟩) :=
          (@measurable_pi_apply _ (fun _ ↦ (Fin 2 → Bool)) (fun _ ↦ inferInstance) k₀).comp
            (comap_measurable (witnessPrefixProj T (t + 1)))
        have hbool : Measurable (fun b : Bool ↦ witnessRadNoise b) :=
          Measurable.ite (measurableSet_singleton true) measurable_const measurable_const
        exact ((hbool.comp (measurable_pi_apply i)).comp hrow).smul_const (witnessBasisVec i)
      · simp only [ht, ↓reduceDIte]
        exact measurable_const
    have hm_grad : Measurable[ℱ (t + 1)]
        (fun ω ↦ gradient witnessObjective (witnessState x₁ α β θ eps T Q_s Q_w ω t).x) :=
      (continuous_gradient_of_lip (by norm_num) witnessObjective_lipschitz).measurable.comp hm_x
    have hm_gt : ∀ i : Fin 2, Measurable[ℱ (t + 1)]
        (fun ω ↦ witnessStochGrad x₁ α β θ eps T Q_s Q_w t i ω) :=
      fun i ↦ hm_grad.add (hm_noise i)
    have hm_g : ∀ i j : Fin 2, Measurable[ℱ (t + 1)]
        (fun ω ↦ witnessStochGrad x₁ α β θ eps T Q_s Q_w t i ω j) :=
      fun i j ↦ (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j).measurable.comp (hm_gt i)
    have hm_v' : ∀ i j : Fin 2, Measurable[ℱ (t + 1)]
        (fun ω ↦ (witnessState x₁ α β θ eps T Q_s Q_w ω (t + 1)).v i j) :=
      fun i j ↦ (measurable_const.mul (hm_v i j)).add
        (measurable_const.mul ((hm_g i j).pow_const 2))
    have hm_m' : ∀ i j : Fin 2, Measurable[ℱ (t + 1)]
        (fun ω ↦ (witnessState x₁ α β θ eps T Q_s Q_w ω (t + 1)).m i j) :=
      fun i j ↦ (measurable_const.mul (hm_m i j)).add (measurable_const.mul (hm_g i j))
    have hm_step : ∀ i : Fin 2, Measurable[ℱ (t + 1)]
        (fun ω ↦ vecOfFn fun j : Fin 2 ↦
          adamAlphaStep α T * (witnessState x₁ α β θ eps T Q_s Q_w ω (t + 1)).m i j /
            Real.sqrt ((witnessState x₁ α β θ eps T Q_s Q_w ω (t + 1)).v i j)) := by
      intro i
      refine @measurable_vecOfFn _ (ℱ (t + 1)) 2 _ fun j ↦ ?_
      exact (measurable_const.mul (hm_m' i j)).div (hm_v' i j).sqrt
    have hm_dW : ∀ i : Fin 2, Measurable[ℱ (t + 1)]
        (fun ω ↦ Q_w ((vecOfFn fun j : Fin 2 ↦
          adamAlphaStep α T * (witnessState x₁ α β θ eps T Q_s Q_w ω (t + 1)).m i j /
            Real.sqrt ((witnessState x₁ α β θ eps T Q_s Q_w ω (t + 1)).v i j)) +
          (witnessState x₁ α β θ eps T Q_s Q_w ω t).eWorker i)) :=
      fun i ↦ hQw_meas.comp ((hm_step i).add (hm_eW i))
    have hm_eW' : ∀ i : Fin 2, Measurable[ℱ (t + 1)]
        (fun ω ↦ (witnessState x₁ α β θ eps T Q_s Q_w ω (t + 1)).eWorker i) :=
      fun i ↦ ((hm_step i).add (hm_eW i)).sub (hm_dW i)
    have hm_dHat : Measurable[ℱ (t + 1)]
        (fun ω ↦ ((2 : ℝ)⁻¹) • ∑ i : Fin 2, Q_w ((vecOfFn fun j : Fin 2 ↦
          adamAlphaStep α T * (witnessState x₁ α β θ eps T Q_s Q_w ω (t + 1)).m i j /
            Real.sqrt ((witnessState x₁ α β θ eps T Q_s Q_w ω (t + 1)).v i j)) +
          (witnessState x₁ α β θ eps T Q_s Q_w ω t).eWorker i)) :=
      Measurable.const_smul (Finset.measurable_sum Finset.univ fun i _ ↦ hm_dW i) (2 : ℝ)⁻¹
    have hm_dTilde : Measurable[ℱ (t + 1)]
        (fun ω ↦ Q_s ((((2 : ℝ)⁻¹) • ∑ i : Fin 2, Q_w ((vecOfFn fun j : Fin 2 ↦
          adamAlphaStep α T * (witnessState x₁ α β θ eps T Q_s Q_w ω (t + 1)).m i j /
            Real.sqrt ((witnessState x₁ α β θ eps T Q_s Q_w ω (t + 1)).v i j)) +
          (witnessState x₁ α β θ eps T Q_s Q_w ω t).eWorker i)) +
          (witnessState x₁ α β θ eps T Q_s Q_w ω t).eServer)) :=
      hQs_meas.comp (hm_dHat.add hm_eS)
    have hm_eS' : Measurable[ℱ (t + 1)]
        (fun ω ↦ (witnessState x₁ α β θ eps T Q_s Q_w ω (t + 1)).eServer) :=
      (hm_dHat.add hm_eS).sub hm_dTilde
    have hm_x' : Measurable[ℱ (t + 1)]
        (fun ω ↦ (witnessState x₁ α β θ eps T Q_s Q_w ω (t + 1)).x) :=
      hm_x.sub hm_dTilde
    exact ⟨hm_x', hm_eS', hm_eW', hm_m', hm_v'⟩

/-- `witnessStochGrad t i` is strongly measurable with respect to `witnessFiltration T (t + 1)`. -/
theorem stronglyMeasurable_witnessStochGrad (x₁ : EuclideanSpace ℝ (Fin 2)) (α β θ eps : ℝ)
    (T : ℕ) {Q_s Q_w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hQs_meas : Measurable Q_s) (hQw_meas : Measurable Q_w) (t : ℕ) (i : Fin 2) :
    StronglyMeasurable[witnessFiltration T (t + 1)]
      (witnessStochGrad x₁ α β θ eps T Q_s Q_w t i) := by
  have hm_x := (measurable_witnessState x₁ α β θ eps T hQs_meas hQw_meas t).1.mono
    ((witnessFiltration T).mono (Nat.le_succ t)) le_rfl
  have hm_grad : Measurable[witnessFiltration T (t + 1)]
      (fun ω ↦ gradient witnessObjective (witnessState x₁ α β θ eps T Q_s Q_w ω t).x) :=
    (continuous_gradient_of_lip (by norm_num) witnessObjective_lipschitz).measurable.comp hm_x
  have hm_noise : Measurable[witnessFiltration T (t + 1)]
      (fun ω : WitnessSampleSpace T ↦
        (if ht : t < T then witnessRadNoise (ω.coord ⟨t, ht⟩ i) else 0) •
          witnessBasisVec i) := by
    by_cases ht : t < T
    · simp only [ht, ↓reduceDIte]
      let k₀ : {k : Fin T // (k : ℕ) < t + 1} := ⟨⟨t, ht⟩, Nat.lt_succ_self t⟩
      have hrow : Measurable[witnessFiltration T (t + 1)]
          (fun ω : WitnessSampleSpace T ↦ ω.coord ⟨t, ht⟩) :=
        (@measurable_pi_apply _ (fun _ ↦ (Fin 2 → Bool)) (fun _ ↦ inferInstance) k₀).comp
          (comap_measurable (witnessPrefixProj T (t + 1)))
      have hbool : Measurable (fun b : Bool ↦ witnessRadNoise b) :=
        Measurable.ite (measurableSet_singleton true) measurable_const measurable_const
      exact ((hbool.comp (measurable_pi_apply i)).comp hrow).smul_const (witnessBasisVec i)
    · simp only [ht, ↓reduceDIte]
      exact measurable_const
  exact (hm_grad.add hm_noise).stronglyMeasurable

/-- Deterministic Euclidean norm bound `‖witnessStochGrad x₁ α β θ eps T Q_s Q_w t i ω‖ ≤ 2`. -/
theorem witnessStochGrad_norm_le (x₁ : EuclideanSpace ℝ (Fin 2)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (t : ℕ) (i : Fin 2) (ω : WitnessSampleSpace T) :
    ‖witnessStochGrad x₁ α β θ eps T Q_s Q_w t i ω‖ ≤ 2 := by
  rw [witnessStochGrad]
  have hgrad_le : ‖gradient witnessObjective (witnessState x₁ α β θ eps T Q_s Q_w ω t).x‖ ≤ 1 := by
    have hsq : ‖gradient witnessObjective (witnessState x₁ α β θ eps T Q_s Q_w ω t).x‖ ^ 2 ≤
        (1 : ℝ) ^ 2 := by
      rw [witnessObjective_gradient, norm_sq_eq_sum_sq, Fin.sum_univ_two]
      simp only [vecOfFn_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hs0 : (Real.sin ((witnessState x₁ α β θ eps T Q_s Q_w ω t).x 0) / 2) ^ 2 ≤ 1 / 4 := by
        rw [div_pow, ← sq_abs]
        have h1 : |Real.sin ((witnessState x₁ α β θ eps T Q_s Q_w ω t).x 0)| ^ 2 ≤ (1 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) 2
        linarith
      have hs1 : (Real.sin ((witnessState x₁ α β θ eps T Q_s Q_w ω t).x 1) / 2) ^ 2 ≤ 1 / 4 := by
        rw [div_pow, ← sq_abs]
        have h1 : |Real.sin ((witnessState x₁ α β θ eps T Q_s Q_w ω t).x 1)| ^ 2 ≤ (1 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) 2
        linarith
      linarith
    exact le_of_sq_le_sq hsq zero_le_one
  have hnoise_le :
      ‖(if ht : t < T then witnessRadNoise (ω.coord ⟨t, ht⟩ i) else 0) •
        witnessBasisVec i‖ ≤ 1 := by
    rw [norm_smul, norm_witnessBasisVec, mul_one, Real.norm_eq_abs]
    split_ifs
    · rw [abs_witnessRadNoise]
    · simp
  have hadd := norm_add_le
    (gradient witnessObjective (witnessState x₁ α β θ eps T Q_s Q_w ω t).x)
    ((if ht : t < T then witnessRadNoise (ω.coord ⟨t, ht⟩ i) else 0) • witnessBasisVec i)
  linarith

private lemma map_not_fairBoolPMF_measure :
    Measure.map Bool.not fairBoolPMF.toMeasure = fairBoolPMF.toMeasure := by
  have hpmf : fairBoolPMF.map Bool.not = fairBoolPMF := by
    ext b
    rw [PMF.map_apply]
    cases b <;> simp [fairBoolPMF_apply]
  have hmeas : Measurable Bool.not := measurable_of_finite Bool.not
  rw [PMF.toMeasure_map Bool.not fairBoolPMF hmeas, hpmf]

private def flipSample {T : ℕ} (t₀ : Fin T) (i₀ : Fin 2)
    (ω : WitnessSampleSpace T) : WitnessSampleSpace T :=
  ⟨fun t i ↦ if t = t₀ ∧ i = i₀ then !(ω.coord t i) else ω.coord t i⟩

private lemma map_flipSample_witnessMeasure {T : ℕ} (t₀ : Fin T) (i₀ : Fin 2) :
    Measure.map (flipSample t₀ i₀) (witnessMeasure T) = witnessMeasure T := by
  let flipRow : (Fin 2 → Bool) → (Fin 2 → Bool) := fun r i ↦ if i = i₀ then !(r i) else r i
  have hrow_map :
      Measure.map flipRow (Measure.pi fun _ : Fin 2 ↦ fairBoolPMF.toMeasure) =
        Measure.pi fun _ : Fin 2 ↦ fairBoolPMF.toMeasure := by
    let gRow : (i : Fin 2) → Bool → Bool := fun i ↦ if i = i₀ then Bool.not else id
    have hg_eq : flipRow = fun r i ↦ gRow i (r i) := by
      ext r i
      dsimp [flipRow, gRow]
      split_ifs <;> rfl
    have hsf : ∀ i : Fin 2,
        SigmaFinite (Measure.map (gRow i) fairBoolPMF.toMeasure) := fun i ↦ by
      dsimp [gRow]
      split_ifs
      · rw [map_not_fairBoolPMF_measure]
        infer_instance
      · simp only [Measure.map_id]
        infer_instance
    rw [hg_eq, Measure.pi_map_pi (fun i ↦ (measurable_of_finite (gRow i)).aemeasurable)]
    congr 1
    funext i
    dsimp [gRow]
    split_ifs
    · exact map_not_fairBoolPMF_measure
    · simp
  let fOuter : (t : Fin T) → (Fin 2 → Bool) → (Fin 2 → Bool) :=
    fun t ↦ if t = t₀ then flipRow else id
  let flipCoord : (Fin T → Fin 2 → Bool) → (Fin T → Fin 2 → Bool) :=
    fun ω t ↦ fOuter t (ω t)
  have hf_comp : flipSample t₀ i₀ ∘ WitnessSampleSpace.mk =
      WitnessSampleSpace.mk ∘ flipCoord := by
    ext ω t i
    dsimp [flipSample, flipCoord, fOuter, flipRow]
    split_ifs with h1 h2 h3 <;> simp_all
  have hsf_outer : ∀ t : Fin T,
      SigmaFinite (Measure.map (fOuter t) (Measure.pi fun _ : Fin 2 ↦ fairBoolPMF.toMeasure)) :=
    fun t ↦ by
      dsimp [fOuter]
      split_ifs
      · rw [hrow_map]
        infer_instance
      · simp only [Measure.map_id]
        infer_instance
  have hcoord_map :
      Measure.map flipCoord
          (Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin 2 ↦ fairBoolPMF.toMeasure) =
        Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin 2 ↦ fairBoolPMF.toMeasure := by
    rw [Measure.pi_map_pi (fun t ↦ (measurable_of_finite (fOuter t)).aemeasurable)]
    congr 1
    funext t
    dsimp [fOuter]
    split_ifs
    · exact hrow_map
    · simp
  rw [witnessMeasure, Measure.map_map (measurable_of_finite _) (measurable_witnessSampleMk T),
    hf_comp, ← Measure.map_map (measurable_witnessSampleMk T) (measurable_of_finite _), hcoord_map]

private lemma flipSample_preimage_filtration {T : ℕ} (t : ℕ) (ht : t < T) (i₀ : Fin 2)
    {s : Set (WitnessSampleSpace T)} (hs : MeasurableSet[witnessFiltration T t] s) :
    flipSample ⟨t, ht⟩ i₀ ⁻¹' s = s := by
  rw [witnessFiltration, MeasurableSpace.measurableSet_comap] at hs
  obtain ⟨U, _, rfl⟩ := hs
  ext ω
  simp only [Set.mem_preimage]
  have hfun : witnessPrefixProj T t (flipSample ⟨t, ht⟩ i₀ ω) = witnessPrefixProj T t ω := by
    ext k j
    have hne : k.1 ≠ ⟨t, ht⟩ := fun h ↦ by
      have hk_lt : (k.1 : ℕ) < t := k.2
      rw [h] at hk_lt
      exact Nat.lt_irrefl t hk_lt
    simp [witnessPrefixProj, flipSample, hne]
  rw [hfun]

/-- Conditional unbiasedness of `witnessStochGrad` with respect to `witnessFiltration T`:
for every `t < T` and worker `i`, `𝔼[witnessStochGrad t i | ℱ t] = ∇witnessObjective(x_t)` a.s. -/
theorem witnessStochGrad_unbiased (x₁ : EuclideanSpace ℝ (Fin 2)) (α β θ eps : ℝ) (T : ℕ)
    {Q_s Q_w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hQs_meas : Measurable Q_s) (hQw_meas : Measurable Q_w) (t : ℕ) (ht : t < T) (i : Fin 2) :
    volume[witnessStochGrad x₁ α β θ eps T Q_s Q_w t i | witnessFiltration T t] =ᵐ[volume]
      fun ω ↦ gradient witnessObjective
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w
          (fun k i' ↦ witnessStochGrad x₁ α β θ eps T Q_s Q_w k i' ω) t).x := by
  have hm_le : witnessFiltration T t ≤
      (inferInstance : MeasurableSpace (WitnessSampleSpace T)) :=
    (witnessFiltration T).le t
  let Y : WitnessSampleSpace T → EuclideanSpace ℝ (Fin 2) :=
    fun ω ↦ gradient witnessObjective (witnessState x₁ α β θ eps T Q_s Q_w ω t).x
  let Z : WitnessSampleSpace T → EuclideanSpace ℝ (Fin 2) :=
    fun ω ↦ witnessRadNoise (ω.coord ⟨t, ht⟩ i) • witnessBasisVec i
  have hdecomp : witnessStochGrad x₁ α β θ eps T Q_s Q_w t i = Y + Z := by
    ext ω j
    simp [witnessStochGrad, Y, Z, ht]
  have hY_meas : Measurable[witnessFiltration T t] Y :=
    (continuous_gradient_of_lip (by norm_num) witnessObjective_lipschitz).measurable.comp
      (measurable_witnessState x₁ α β θ eps T hQs_meas hQw_meas t).1
  have hY_int : Integrable Y volume := by
    refine Integrable.of_bound (hY_meas.mono hm_le le_rfl).stronglyMeasurable.aestronglyMeasurable
      1 (ae_of_all volume fun ω ↦ ?_)
    have hsq : ‖Y ω‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
      dsimp [Y]
      rw [witnessObjective_gradient, norm_sq_eq_sum_sq, Fin.sum_univ_two]
      simp only [vecOfFn_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hs0 : (Real.sin ((witnessState x₁ α β θ eps T Q_s Q_w ω t).x 0) / 2) ^ 2 ≤ 1 / 4 := by
        rw [div_pow, ← sq_abs]
        have h1 : |Real.sin ((witnessState x₁ α β θ eps T Q_s Q_w ω t).x 0)| ^ 2 ≤ (1 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) 2
        linarith
      have hs1 : (Real.sin ((witnessState x₁ α β θ eps T Q_s Q_w ω t).x 1) / 2) ^ 2 ≤ 1 / 4 := by
        rw [div_pow, ← sq_abs]
        have h1 : |Real.sin ((witnessState x₁ α β θ eps T Q_s Q_w ω t).x 1)| ^ 2 ≤ (1 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) 2
        linarith
      linarith
    exact le_of_sq_le_sq hsq zero_le_one
  have hZ_meas : Measurable Z := measurable_of_finite Z
  have hZ_int : Integrable Z volume := by
    refine Integrable.of_bound hZ_meas.stronglyMeasurable.aestronglyMeasurable
      1 (ae_of_all volume fun ω ↦ ?_)
    dsimp [Z]
    rw [norm_smul, norm_witnessBasisVec, mul_one, Real.norm_eq_abs, abs_witnessRadNoise]
  have hY_cond : volume[Y | witnessFiltration T t] = Y :=
    condExp_of_stronglyMeasurable hm_le hY_meas.stronglyMeasurable hY_int
  have hZ_cond : (0 : WitnessSampleSpace T → EuclideanSpace ℝ (Fin 2)) =ᵐ[volume]
      volume[Z | witnessFiltration T t] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm_le hZ_int
      (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_) aestronglyMeasurable_zero
    simp only [Pi.zero_apply, integral_zero]
    symm
    let φ := flipSample ⟨t, ht⟩ i
    have hmap : Measure.map φ (volume : Measure (WitnessSampleSpace T)) = volume :=
      map_flipSample_witnessMeasure ⟨t, ht⟩ i
    have hpre : φ ⁻¹' s = s := flipSample_preimage_filtration t ht i hs
    have hZ_neg : ∀ ω, Z (φ ω) = - Z ω := fun ω ↦ by
      dsimp [Z, φ, flipSample]
      simp only [← neg_smul]
      congr 1
      cases ω.coord ⟨t, ht⟩ i <;> simp [witnessRadNoise]
    have hint_eq : ∫ ω in s, Z ω ∂volume = - ∫ ω in s, Z ω ∂volume := by
      calc ∫ ω in s, Z ω ∂volume
          = ∫ ω in s, Z ω ∂(Measure.map φ volume) := by rw [hmap]
        _ = ∫ ω in φ ⁻¹' s, Z (φ ω) ∂volume :=
            setIntegral_map (hm_le s hs)
              (by rw [hmap]; exact hZ_meas.stronglyMeasurable.aestronglyMeasurable)
              (measurable_of_finite φ).aemeasurable
        _ = ∫ ω in s, - Z ω ∂volume := by
            rw [hpre]
            exact setIntegral_congr_ae (hm_le s hs) (ae_of_all volume fun ω _ ↦ hZ_neg ω)
        _ = - ∫ ω in s, Z ω ∂volume := integral_neg _
    have h2 : (2 : ℝ) • ∫ ω in s, Z ω ∂volume = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hint_eq
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hadd := condExp_add hY_int hZ_int (witnessFiltration T t)
  filter_upwards [hadd, hZ_cond] with ω hω1 hω2
  rw [hdecomp, hω1, Pi.add_apply, hY_cond, ← hω2, Pi.zero_apply, add_zero,
    witnessState_eq_efficientAdamRun]

/-! ### Product-Space Random-Iterate Complexity Bounds and Non-Vacuity Witnesses -/

/-- Product-space expectation complexity bound under two-way quantization for a uniform random
iterate `τ ~ Uniform(Fin T)`. -/
theorem complexity_quantization_tau {Ω : Type*} [mΩ : MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ} [NeZero d] [NeZero N]
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps L F_star varepsilon : ℝ) (T : ℕ) [NeZero T]
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    {G δ_s δ_s' δ_w δ_w' : ℝ}
    (hF_diff : Differentiable ℝ F)
    (hF_lb : ∀ x, F_star ≤ F x)
    (hL : 0 ≤ L) (hF_lip : ∀ x y, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖)
    (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (heps : 0 < eps)
    (hγ : β < 1 - θ / (T : ℝ)) (hG : 0 ≤ G)
    (hvar_pos : 0 < varepsilon)
    (hQs_meas : Measurable Q_s) (hQw_meas : Measurable Q_w)
    (hg_meas : ∀ t < T, ∀ i, StronglyMeasurable[ℱ (t + 1)] (g t i))
    (hg_bound : ∀ t < T, ∀ i, ∀ ω, ‖g t i ω‖ ≤ G)
    (hg_unbiased : ∀ t < T, ∀ i,
      volume[g t i | ℱ t] =ᵐ[volume]
        fun ω ↦ gradient F
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).x)
    (hQs : IsQuantizationMap Q_s δ_s δ_s')
    (hQw : IsQuantizationMap Q_w δ_w δ_w')
    (hT_ge : 4 * (G ^ 2 + eps * (d : ℝ)) / ((1 - β) ^ 2 * α ^ 2 * varepsilon ^ 2) *
      (F x₁ - F_star + adamC2 d α β θ eps L G δ_s δ_w T) ^ 2 ≤ (T : ℝ)) :
    ∫ z : Ω × Fin T, ‖gradient F
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' z.1) z.2.1).x‖ ^ 2
        ∂((volume : Measure Ω).prod (uniformFinPMF T).toMeasure) ≤
      varepsilon +
        (δ_s' / δ_s + (2 - δ_w) * δ_w' / (δ_s * δ_w)) *
          (2 * L * (2 - δ_s) * Real.sqrt (G ^ 2 + eps * (d : ℝ)) * adamC3 d β θ eps G T /
            (1 - β)) := by
  have htau := expected_grad_norm_sq_tau_eq F x₁ α β θ eps L T Q_s Q_w g hL hF_lip
    hβ0 hβ1 hθ0 heps.le hγ hQs_meas hQw_meas
    (fun t ht i ↦ (hg_meas t ht i).measurable.mono (ℱ.le (t + 1)) le_rfl)
    hQs.1 hQs.delta_le_one_euclidean hQs.2.1 hQw.1 hQw.delta_le_one_euclidean hQw.2.1
    (fun _ _ _ ↦ hQs.2.2.1 _ (Set.mem_univ _))
    (fun _ _ _ _ ↦ hQw.2.2.1 _ (Set.mem_univ _))
    (fun _ _ _ _ ↦ hQw.2.2.2 _ (Set.mem_univ _))
  rw [htau]
  exact complexity_quantization ℱ F x₁ α β θ eps L F_star varepsilon T Q_s Q_w g
    hF_diff hF_lb hL hF_lip (NeZero.pos T) hα hβ0 hβ1 hθ0 hθ1 heps hγ hG hvar_pos
    hQs_meas hQw_meas hg_meas hg_bound hg_unbiased hQs hQw hT_ge

/-- Product-space expectation complexity bound under bi-directional compressors for a uniform
random iterate `τ ~ Uniform(Fin T)`. -/
theorem compressor_complexity_tau {Ω : Type*} [mΩ : MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ} [NeZero d] [NeZero N]
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps L F_star varepsilon : ℝ) (T : ℕ) [NeZero T]
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    {G δ_s δ_w : ℝ}
    (hF_diff : Differentiable ℝ F)
    (hF_lb : ∀ x, F_star ≤ F x)
    (hL : 0 ≤ L) (hF_lip : ∀ x y, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖)
    (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (heps : 0 < eps)
    (hγ : β < 1 - θ / (T : ℝ)) (hG : 0 ≤ G)
    (hvar_pos : 0 < varepsilon)
    (hQs_meas : Measurable Q_s) (hQw_meas : Measurable Q_w)
    (hg_meas : ∀ t < T, ∀ i, StronglyMeasurable[ℱ (t + 1)] (g t i))
    (hg_bound : ∀ t < T, ∀ i, ∀ ω, ‖g t i ω‖ ≤ G)
    (hg_unbiased : ∀ t < T, ∀ i,
      volume[g t i | ℱ t] =ᵐ[volume]
        fun ω ↦ gradient F
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).x)
    (hQs : IsCompressorMap Q_s δ_s)
    (hQw : IsCompressorMap Q_w δ_w)
    (hT_ge : 4 * (G ^ 2 + eps * (d : ℝ)) / ((1 - β) ^ 2 * α ^ 2 * varepsilon ^ 2) *
      (F x₁ - F_star + adamC2 d α β θ eps L G δ_s δ_w T) ^ 2 ≤ (T : ℝ)) :
    ∫ z : Ω × Fin T, ‖gradient F
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' z.1) z.2.1).x‖ ^ 2
        ∂((volume : Measure Ω).prod (uniformFinPMF T).toMeasure) ≤
      varepsilon := by
  have htau := expected_grad_norm_sq_tau_eq F x₁ α β θ eps L T Q_s Q_w g hL hF_lip
    hβ0 hβ1 hθ0 heps.le hγ hQs_meas hQw_meas
    (fun t ht i ↦ (hg_meas t ht i).measurable.mono (ℱ.le (t + 1)) le_rfl)
    hQs.1 hQs.isQuantizationMap.delta_le_one_euclidean le_rfl
    hQw.1 hQw.isQuantizationMap.delta_le_one_euclidean le_rfl
    (fun _ _ _ ↦ by simpa [QsErrAt_def] using hQs.2 _)
    (fun _ _ _ _ ↦ by simpa [QwErrAt_def] using hQw.2 _)
    (fun _ _ _ _ ↦ hQw.norm_le _)
  rw [htau]
  exact compressor_complexity ℱ F x₁ α β θ eps L F_star varepsilon T Q_s Q_w g
    hF_diff hF_lb hL hF_lip (NeZero.pos T) hα hβ0 hβ1 hθ0 hθ1 heps hγ hG hvar_pos
    hQs_meas hQw_meas hg_meas hg_bound hg_unbiased hQs hQw hT_ge

private lemma witness_init_obj :
    witnessObjective (vecOfFn ![Real.pi / 2, Real.pi / 2]) = 1 := by
  simp [witnessObjective_def]
  norm_num

private lemma witness_init_not_stationary :
    ¬ IsEpsStationary witnessObjective (1 / 4) (vecOfFn ![Real.pi / 2, Real.pi / 2]) := by
  rw [isEpsStationary_iff, not_and]
  intro _
  rw [witnessObjective_gradient, norm_sq_eq_sum_sq, Fin.sum_univ_two]
  simp only [vecOfFn_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_pi_div_two]
  norm_num

private lemma witness_adamC3_le (T : ℕ) :
    adamC3 2 0 (1 / 2) 1 2 T ≤ 4 := by
  rw [adamC3_def, adamGamma_def]
  have hinner :
      ((2 : ℕ) : ℝ) / ((1 / 2 : ℝ) * (1 - Real.sqrt (0 / (1 - (1 / 2 : ℝ) / (T : ℝ)))) ^ 4) *
        (Real.log (1 + (2 : ℝ) ^ 2 / (1 * ((2 : ℕ) : ℝ))) + (1 / 2 : ℝ) / (1 - 1 / 2)) =
        4 * (Real.log 3 + 1) := by
    norm_num
  rw [hinner]
  have hlog : Real.log 3 ≤ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have hlog_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hrad : 4 * (Real.log 3 + 1) ≤ (4 : ℝ) ^ 2 := by linarith
  calc Real.sqrt (4 * (Real.log 3 + 1))
      ≤ Real.sqrt ((4 : ℝ) ^ 2) := Real.sqrt_le_sqrt hrad
    _ = 4 := Real.sqrt_sq (by norm_num)

private lemma witness_adamC2_le (T : ℕ) :
    adamC2 2 1 0 (1 / 2) 1 (1 / 2) 2 (1 / 2) (1 / 2) T ≤ 102 := by
  rw [adamC2_def, adamC1_def, adamGamma_def]
  have hinner :
      ((2 : ℕ) : ℝ) / (1 - Real.sqrt (0 / (1 - (1 / 2 : ℝ) / (T : ℝ)))) *
        (((2 - (1 / 2 : ℝ)) * (2 - (1 / 2 : ℝ)) * (1 : ℝ) ^ 2 * (1 / 2 : ℝ)) /
            ((1 / 2 : ℝ) * (1 - Real.sqrt (0 / (1 - (1 / 2 : ℝ) / (T : ℝ)))) ^ 2 *
              (1 / 2 : ℝ) * (1 / 2 : ℝ)) +
          (2 * (((0 : ℝ) / (1 - 0)) /
              Real.sqrt ((1 - 0 / (1 - (1 / 2 : ℝ) / (T : ℝ))) * adamThetaStep (1 / 2) T) + 1) ^ 2 *
            (2 : ℝ) * (1 : ℝ)) / Real.sqrt (1 / 2)) *
        (Real.log (1 + (2 : ℝ) ^ 2 / (1 * ((2 : ℕ) : ℝ))) + (1 / 2 : ℝ) / (1 - 1 / 2)) =
        2 * (9 + 4 / Real.sqrt (1 / 2)) * (Real.log 3 + 1) := by
    norm_num
  rw [hinner]
  have hsq_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2) := by
    calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (1 / 2) := Real.sqrt_le_sqrt (by norm_num)
  have hinv_le : 4 / Real.sqrt (1 / 2) ≤ 8 := by
    have h1 : 1 / Real.sqrt (1 / 2) ≤ 1 / (1 / 2 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) hsq_ge
    rw [div_eq_mul_one_div]
    linarith
  have hinv_nn : 0 ≤ 4 / Real.sqrt (1 / 2) := by positivity
  have hlog_le : Real.log 3 ≤ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have hlog_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  nlinarith

/-- Joint intended-domain non-vacuity witness for two-way quantization complexity:
on the non-convex `(1/2)`-smooth objective `witnessObjective` and canonical `2`-worker product
space `WitnessSampleSpace T` (`T = 5000000`) with `deadzoneQuantizer 1`, `x₁ = (π/2, π/2)` is not
`(1/4)`-stationary while `complexity_quantization_tau` holds unconditionally. -/
theorem witnessQuantizationComplexity :
    let T : ℕ := 5000000
    let x₁ : EuclideanSpace ℝ (Fin 2) := vecOfFn ![Real.pi / 2, Real.pi / 2]
    let Q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := deadzoneQuantizer 1
    let g := witnessStochGrad x₁ 1 0 (1 / 2) 1 T Q Q
    ¬ ConvexOn ℝ Set.univ witnessObjective ∧
    ¬ IsEpsStationary witnessObjective (1 / 4) x₁ ∧
    ∫ z : WitnessSampleSpace T × Fin T, ‖gradient witnessObjective
        (efficientAdamRun x₁ 1 0 (1 / 2) 1 T Q Q (fun k i' ↦ g k i' z.1) z.2.1).x‖ ^ 2
        ∂((volume : Measure (WitnessSampleSpace T)).prod (uniformFinPMF T).toMeasure) ≤
      (1 / 4 : ℝ) +
        ((1 : ℝ) / (1 / 2) + (2 - (1 / 2 : ℝ)) * 1 / ((1 / 2 : ℝ) * (1 / 2))) *
          (2 * (1 / 2 : ℝ) * (2 - (1 / 2 : ℝ)) *
            Real.sqrt ((2 : ℝ) ^ 2 + 1 * ((2 : ℕ) : ℝ)) *
            adamC3 2 0 (1 / 2) 1 2 T / (1 - 0)) := by
  intro T x₁ Q g
  refine ⟨witnessObjective_not_convexOn, witness_init_not_stationary, ?_⟩
  have hQ_meas : Measurable Q := measurable_deadzoneQuantizer 1
  have hQ_quant : IsQuantizationMap Q (1 / 2) 1 :=
    deadzoneQuantizer_isQuantizationMap (by norm_num)
  have hT_ge : 4 * ((2 : ℝ) ^ 2 + 1 * ((2 : ℕ) : ℝ)) /
        ((1 - (0 : ℝ)) ^ 2 * (1 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 2) *
      (witnessObjective x₁ - 0 + adamC2 2 1 0 (1 / 2) 1 (1 / 2) 2 (1 / 2) (1 / 2) T) ^ 2 ≤
      (T : ℝ) := by
    have hx1 : witnessObjective x₁ = 1 := witness_init_obj
    have hc2_le : adamC2 2 1 0 (1 / 2) 1 (1 / 2) 2 (1 / 2) (1 / 2) T ≤ 102 :=
      witness_adamC2_le T
    have hc2_nn : 0 ≤ adamC2 2 1 0 (1 / 2) 1 (1 / 2) 2 (1 / 2) (1 / 2) T :=
      (adam_constants_nonneg (by norm_num : 0 < T) (by norm_num) le_rfl (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1
    rw [hx1]
    have hsq : (1 - 0 + adamC2 2 1 0 (1 / 2) 1 (1 / 2) 2 (1 / 2) (1 / 2) T) ^ 2 ≤ (103 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hcoeff :
        4 * ((2 : ℝ) ^ 2 + 1 * ((2 : ℕ) : ℝ)) /
          ((1 - (0 : ℝ)) ^ 2 * (1 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 2) = 384 := by
      norm_num
    rw [hcoeff]
    have hT_val : (T : ℝ) = 5000000 := by norm_num [T]
    rw [hT_val]
    linarith
  exact complexity_quantization_tau (witnessFiltration T) witnessObjective x₁ 1 0 (1 / 2) 1
    (1 / 2) 0 (1 / 4) T Q Q g witnessObjective_differentiable witnessObjective_lower_bound
    (by norm_num) witnessObjective_lipschitz (by norm_num) le_rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hQ_meas hQ_meas (fun t _ i ↦ stronglyMeasurable_witnessStochGrad x₁ 1 0 (1 / 2) 1 T
      hQ_meas hQ_meas t i)
    (fun t _ i ω ↦ witnessStochGrad_norm_le x₁ 1 0 (1 / 2) 1 T Q Q t i ω)
    (fun t ht i ↦ witnessStochGrad_unbiased x₁ 1 0 (1 / 2) 1 T hQ_meas hQ_meas t ht i)
    hQ_quant hQ_quant hT_ge

/-- Joint intended-domain non-vacuity witness for bi-directional compressor complexity:
on `witnessObjective` and `WitnessSampleSpace T` (`T = 5000000`) with `scaleQuantizer (1 / 2)`,
`x₁ = (π/2, π/2)` is not `(1/4)`-stationary while `compressor_complexity_tau` reaches expected
squared gradient norm `≤ 1 / 4`. -/
theorem witnessCompressorComplexity :
    let T : ℕ := 5000000
    let x₁ : EuclideanSpace ℝ (Fin 2) := vecOfFn ![Real.pi / 2, Real.pi / 2]
    let Q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := scaleQuantizer (1 / 2)
    let g := witnessStochGrad x₁ 1 0 (1 / 2) 1 T Q Q
    ¬ ConvexOn ℝ Set.univ witnessObjective ∧
    ¬ IsEpsStationary witnessObjective (1 / 4) x₁ ∧
    ∫ z : WitnessSampleSpace T × Fin T, ‖gradient witnessObjective
        (efficientAdamRun x₁ 1 0 (1 / 2) 1 T Q Q (fun k i' ↦ g k i' z.1) z.2.1).x‖ ^ 2
        ∂((volume : Measure (WitnessSampleSpace T)).prod (uniformFinPMF T).toMeasure) ≤
      (1 / 4 : ℝ) := by
  intro T x₁ Q g
  refine ⟨witnessObjective_not_convexOn, witness_init_not_stationary, ?_⟩
  have hQ_meas : Measurable Q := measurable_scaleQuantizer (1 / 2)
  have hQ_comp : IsCompressorMap Q (1 / 2) := by
    have h := scaleQuantizer_isCompressorMap (X := EuclideanSpace ℝ (Fin 2))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  have hT_ge : 4 * ((2 : ℝ) ^ 2 + 1 * ((2 : ℕ) : ℝ)) /
        ((1 - (0 : ℝ)) ^ 2 * (1 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 2) *
      (witnessObjective x₁ - 0 + adamC2 2 1 0 (1 / 2) 1 (1 / 2) 2 (1 / 2) (1 / 2) T) ^ 2 ≤
      (T : ℝ) := by
    have hx1 : witnessObjective x₁ = 1 := witness_init_obj
    have hc2_le : adamC2 2 1 0 (1 / 2) 1 (1 / 2) 2 (1 / 2) (1 / 2) T ≤ 102 :=
      witness_adamC2_le T
    have hc2_nn : 0 ≤ adamC2 2 1 0 (1 / 2) 1 (1 / 2) 2 (1 / 2) (1 / 2) T :=
      (adam_constants_nonneg (by norm_num : 0 < T) (by norm_num) le_rfl (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1
    rw [hx1]
    have hsq : (1 - 0 + adamC2 2 1 0 (1 / 2) 1 (1 / 2) 2 (1 / 2) (1 / 2) T) ^ 2 ≤ (103 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hcoeff :
        4 * ((2 : ℝ) ^ 2 + 1 * ((2 : ℕ) : ℝ)) /
          ((1 - (0 : ℝ)) ^ 2 * (1 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 2) = 384 := by
      norm_num
    rw [hcoeff]
    have hT_val : (T : ℝ) = 5000000 := by norm_num [T]
    rw [hT_val]
    linarith
  exact compressor_complexity_tau (witnessFiltration T) witnessObjective x₁ 1 0 (1 / 2) 1
    (1 / 2) 0 (1 / 4) T Q Q g witnessObjective_differentiable witnessObjective_lower_bound
    (by norm_num) witnessObjective_lipschitz (by norm_num) le_rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hQ_meas hQ_meas (fun t _ i ↦ stronglyMeasurable_witnessStochGrad x₁ 1 0 (1 / 2) 1 T
      hQ_meas hQ_meas t i)
    (fun t _ i ω ↦ witnessStochGrad_norm_le x₁ 1 0 (1 / 2) 1 T Q Q t i ω)
    (fun t ht i ↦ witnessStochGrad_unbiased x₁ 1 0 (1 / 2) 1 T hQ_meas hQ_meas t ht i)
    hQ_comp hQ_comp hT_ge

/-- Joint intended-domain non-vacuity witness for zero-clamped logarithmic quantization:
on `witnessObjective` and `WitnessSampleSpace T` (`T = 20000000`) with `logFloorQuantizer (-12) 2`,
all trajectories stay inside the quantization box, every transmitted coordinate decodes from the
`31`-symbol alphabet `LogFloorCode (-12) 2`, and the product-space expected squared gradient norm
is at most `1 / 4` while the initial point `x₁ = (π/2, π/2)` has squared gradient norm `1 / 2`. -/
theorem witnessLogFloorBitComplexity :
    let T : ℕ := 20000000
    let k : ℤ := -12
    let K : ℤ := 2
    let x₁ : EuclideanSpace ℝ (Fin 2) := vecOfFn ![Real.pi / 2, Real.pi / 2]
    let Q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := logFloorQuantizer k K
    let g := witnessStochGrad x₁ 1 0 (1 / 2) 1 T Q Q
    ¬ ConvexOn ℝ Set.univ witnessObjective ∧
    ¬ IsEpsStationary witnessObjective (1 / 4) x₁ ∧
    Fintype.card (LogFloorCode k K) = 31 ∧
    (∀ t : ℕ, ∀ ω : WitnessSampleSpace T,
      (∀ i : Fin 2, ∀ j : Fin 2, ∃ c : LogFloorCode k K,
        decodeLogFloorCode k K c =
          adamWorkerDelta x₁ 1 0 (1 / 2) 1 T Q Q (fun m i' ↦ g m i' ω) t i j) ∧
      (∀ j : Fin 2, ∃ c : LogFloorCode k K,
        decodeLogFloorCode k K c =
          adamServerBroadcast x₁ 1 0 (1 / 2) 1 T Q Q (fun m i' ↦ g m i' ω) t j)) ∧
    ∫ z : WitnessSampleSpace T × Fin T, ‖gradient witnessObjective
        (efficientAdamRun x₁ 1 0 (1 / 2) 1 T Q Q (fun k' i' ↦ g k' i' z.1) z.2.1).x‖ ^ 2
        ∂((volume : Measure (WitnessSampleSpace T)).prod (uniformFinPMF T).toMeasure) ≤
      (1 / 4 : ℝ) := by
  intro T k K x₁ Q g
  have hkK : k < K := by norm_num [k, K]
  have hQ_meas : Measurable Q := measurable_logFloorQuantizer k K
  have hK_ge : (1 : ℝ) / Real.sqrt ((1 - adamGamma 0 (1 / 2) T) * (1 / 2)) ≤ (2 : ℝ) ^ K := by
    rw [adamGamma_def]
    norm_num [K]
    have hsq2 : Real.sqrt 2 ≤ 2 := by
      calc Real.sqrt 2 ≤ Real.sqrt ((2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 2 := Real.sqrt_sq (by norm_num)
    linarith
  have hT_ge : 16 * ((2 : ℝ) ^ 2 + 1 * ((2 : ℕ) : ℝ)) /
        ((1 - (0 : ℝ)) ^ 2 * (1 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 2) *
      (witnessObjective x₁ - 0 + adamC4 2 1 0 (1 / 2) 1 (1 / 2) 2 T) ^ 2 ≤
      (T : ℝ) := by
    have hx1 : witnessObjective x₁ = 1 := witness_init_obj
    have hc4_le : adamC4 2 1 0 (1 / 2) 1 (1 / 2) 2 T ≤ 102 := by
      rw [← adamC2_half_eq_adamC4]
      exact witness_adamC2_le T
    have hc4_nn : 0 ≤ adamC4 2 1 0 (1 / 2) 1 (1 / 2) 2 T :=
      (adam_constants_nonneg (δ_s := 1) (δ_w := 1)
        (by norm_num : 0 < T) (by norm_num) le_rfl (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2
    rw [hx1]
    have hsq : (1 - 0 + adamC4 2 1 0 (1 / 2) 1 (1 / 2) 2 T) ^ 2 ≤ (103 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hcoeff :
        16 * ((2 : ℝ) ^ 2 + 1 * ((2 : ℕ) : ℝ)) /
          ((1 - (0 : ℝ)) ^ 2 * (1 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 2) = 1536 := by
      norm_num
    rw [hcoeff]
    have hT_val : (T : ℝ) = 20000000 := by norm_num [T]
    rw [hT_val]
    linarith
  have hk_le : (2 : ℝ) ^ k *
      (24 * (1 / 2 : ℝ) * Real.sqrt ((2 : ℕ) : ℝ) *
        Real.sqrt ((2 : ℝ) ^ 2 + 1 * ((2 : ℕ) : ℝ)) *
        adamC3 2 0 (1 / 2) 1 2 T / (1 - (0 : ℝ))) ≤ (1 / 4 : ℝ) / 2 := by
    have h2k : (2 : ℝ) ^ k = 1 / 4096 := by norm_num [k]
    have hsq2 : Real.sqrt ((2 : ℕ) : ℝ) ≤ 2 := by
      calc Real.sqrt ((2 : ℕ) : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (by norm_num)
        _ = 2 := Real.sqrt_sq (by norm_num)
    have hsq6 : Real.sqrt ((2 : ℝ) ^ 2 + 1 * ((2 : ℕ) : ℝ)) ≤ 3 := by
      calc Real.sqrt ((2 : ℝ) ^ 2 + 1 * ((2 : ℕ) : ℝ)) ≤ Real.sqrt ((3 : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (by norm_num)
        _ = 3 := Real.sqrt_sq (by norm_num)
    have hc3 : adamC3 2 0 (1 / 2) 1 2 T ≤ 4 := witness_adamC3_le T
    have hc3_nn : 0 ≤ adamC3 2 0 (1 / 2) 1 2 T := Real.sqrt_nonneg _
    have hprod1 : Real.sqrt ((2 : ℕ) : ℝ) * Real.sqrt ((2 : ℝ) ^ 2 + 1 * ((2 : ℕ) : ℝ)) ≤ 2 * 3 :=
      mul_le_mul hsq2 hsq6 (Real.sqrt_nonneg _) (by norm_num)
    have hprod2 :
        (Real.sqrt ((2 : ℕ) : ℝ) * Real.sqrt ((2 : ℝ) ^ 2 + 1 * ((2 : ℕ) : ℝ))) *
          adamC3 2 0 (1 / 2) 1 2 T ≤ 6 * 4 :=
      mul_le_mul (by linarith) hc3 hc3_nn (by norm_num)
    rw [h2k]
    nlinarith
  have hrep := repaired_bit_complexity_quantization (witnessFiltration T) witnessObjective
    x₁ 1 0 (1 / 2) 1 (1 / 2) 0 (1 / 4) T k K hkK g
    witnessObjective_differentiable witnessObjective_lower_bound
    (by norm_num) witnessObjective_lipschitz (by norm_num) (by norm_num) le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun t _ i ↦ stronglyMeasurable_witnessStochGrad x₁ 1 0 (1 / 2) 1 T
      hQ_meas hQ_meas t i)
    (fun t _ i ω ↦ witnessStochGrad_norm_le x₁ 1 0 (1 / 2) 1 T Q Q t i ω)
    (fun t ht i ↦ witnessStochGrad_unbiased x₁ 1 0 (1 / 2) 1 T hQ_meas hQ_meas t ht i)
    hK_ge hT_ge hk_le
  have hbox : ∀ t : ℕ, ∀ ω : WitnessSampleSpace T, _ := fun t ω ↦
    logFloorQuantizer_trajectory_in_box x₁ 1 0 (1 / 2) 1 T k K hkK
      (fun m i' ↦ g m i' ω) (by norm_num) (by norm_num) le_rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hK_ge t
  have hQ_box := logFloorQuantizer_isQuantizationMapOn_box (d := 2) hkK
  have htau := expected_grad_norm_sq_tau_eq witnessObjective x₁ 1 0 (1 / 2) 1 (1 / 2) T Q Q g
    (δ_s := 1 / 2) (δ_s' := (2 : ℝ) ^ k * Real.sqrt ((2 : ℕ) : ℝ))
    (δ_w := 1 / 2) (δ_w' := (2 : ℝ) ^ k * Real.sqrt ((2 : ℕ) : ℝ))
    (by norm_num) witnessObjective_lipschitz le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hQ_meas hQ_meas
    (fun t ht i ↦ (stronglyMeasurable_witnessStochGrad x₁ 1 0 (1 / 2) 1 T
      hQ_meas hQ_meas t i).measurable.mono ((witnessFiltration T).le (t + 1)) le_rfl)
    (by norm_num) (by norm_num) (by positivity) (by norm_num) (by norm_num) (by positivity)
    (fun t _ ω ↦ by rw [QsErrAt_def]; exact hQ_box.2.2.1 _ ((hbox t ω).2.2.2))
    (fun t _ i ω ↦ by rw [QwErrAt_def]; exact hQ_box.2.2.1 _ ((hbox t ω).2.2.1 i))
    (fun t _ i ω ↦ by rw [QwNormAt_def]; exact hQ_box.2.2.2 _ ((hbox t ω).2.2.1 i))
  refine ⟨witnessObjective_not_convexOn, witness_init_not_stationary, ?_, hrep.2.1, ?_⟩
  · simp [k, K]
  · rw [htau]
    exact hrep.2.2

/-- Product-space random-iterate version of `bit_complexity_quantization` (`Repaired Corollary 1`)
for `τ ~ Uniform(Fin T)`. -/
theorem bit_complexity_quantization_tau {Ω : Type*} [mΩ : MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ} [NeZero N]
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps L F_star varepsilon : ℝ) (T : ℕ) [NeZero T]
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    {G : ℝ}
    (hF_diff : Differentiable ℝ F)
    (hF_lb : ∀ x, F_star ≤ F x)
    (hL : 0 ≤ L) (hF_lip : ∀ x y, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖)
    (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (heps : 0 < eps)
    (hγ : β < 1 - θ / (T : ℝ)) (hG : 0 ≤ G)
    (hvar_pos : 0 < varepsilon)
    (hg_meas : ∀ t < T, ∀ i, StronglyMeasurable[ℱ (t + 1)] (g t i))
    (hg_bound : ∀ t < T, ∀ i, ∀ ω, ‖g t i ω‖ ≤ G)
    (hg_unbiased : ∀ t < T, ∀ i,
      volume[g t i | ℱ t] =ᵐ[volume]
        fun ω ↦ gradient F
          (efficientAdamRun x₁ α β θ eps T
            (logFloorQuantizer (logFloorLowerExp d α β θ eps L G varepsilon T)
              (logFloorUpperExp α β θ T))
            (logFloorQuantizer (logFloorLowerExp d α β θ eps L G varepsilon T)
              (logFloorUpperExp α β θ T))
            (fun m i' ↦ g m i' ω) t).x)
    (hT_ge : 16 * (G ^ 2 + eps * (d : ℝ)) / ((1 - β) ^ 2 * α ^ 2 * varepsilon ^ 2) *
      (F x₁ - F_star + adamC4 d α β θ eps L G T) ^ 2 ≤ (T : ℝ)) :
    let k := logFloorLowerExp d α β θ eps L G varepsilon T
    let K := logFloorUpperExp α β θ T
    k < K ∧
    Fintype.card (LogFloorCode k K) = 2 * (K - k).toNat + 3 ∧
    Real.logb 2 (Fintype.card (Fin d → LogFloorCode k K) : ℝ) ≤
      adamRepairedC5 d α β θ eps L G varepsilon T ∧
    (∀ t : ℕ, ∀ ω : Ω,
      (∀ i : Fin N, ∀ j : Fin d, ∃ c : LogFloorCode k K,
        decodeLogFloorCode k K c =
          adamWorkerDelta x₁ α β θ eps T (logFloorQuantizer k K) (logFloorQuantizer k K)
            (fun m i' ↦ g m i' ω) t i j) ∧
      (∀ j : Fin d, ∃ c : LogFloorCode k K,
        decodeLogFloorCode k K c =
          adamServerBroadcast x₁ α β θ eps T (logFloorQuantizer k K) (logFloorQuantizer k K)
            (fun m i' ↦ g m i' ω) t j)) ∧
    ∫ z : Ω × Fin T, ‖gradient F
        (efficientAdamRun x₁ α β θ eps T
          (logFloorQuantizer k K) (logFloorQuantizer k K)
          (fun k' i' ↦ g k' i' z.1) z.2.1).x‖ ^ 2
        ∂((volume : Measure Ω).prod (uniformFinPMF T).toMeasure) ≤
      varepsilon := by
  intro k K
  have hkK : k < K := logFloorLowerExp_lt_upperExp d α β θ eps L G varepsilon T
  have hQ_meas : Measurable (logFloorQuantizer (d := d) k K) := measurable_logFloorQuantizer k K
  have hK_ge : α / Real.sqrt ((1 - adamGamma β θ T) * θ) ≤ (2 : ℝ) ^ K :=
    logFloorUpperExp_pow_ge (NeZero.pos T) hα hβ0 hθ0 hθ1 hγ
  have hbox : ∀ t : ℕ, ∀ ω : Ω, _ := fun t ω ↦
    logFloorQuantizer_trajectory_in_box x₁ α β θ eps T k K hkK
      (fun m i' ↦ g m i' ω) (NeZero.pos T) hα.le hβ0 hβ1 hθ0 heps.le hγ hK_ge t
  have hQ_box := logFloorQuantizer_isQuantizationMapOn_box (d := d) hkK
  have htau := expected_grad_norm_sq_tau_eq F x₁ α β θ eps L T
    (logFloorQuantizer k K) (logFloorQuantizer k K) g
    (δ_s := 1 / 2) (δ_s' := (2 : ℝ) ^ k * Real.sqrt d)
    (δ_w := 1 / 2) (δ_w' := (2 : ℝ) ^ k * Real.sqrt d)
    hL hF_lip hβ0 hβ1 hθ0 heps.le hγ hQ_meas hQ_meas
    (fun t ht i ↦ (hg_meas t ht i).measurable.mono (ℱ.le (t + 1)) le_rfl)
    (by norm_num) (by norm_num) (by positivity) (by norm_num) (by norm_num) (by positivity)
    (fun t _ ω ↦ by rw [QsErrAt_def]; exact hQ_box.2.2.1 _ ((hbox t ω).2.2.2))
    (fun t _ i ω ↦ by rw [QwErrAt_def]; exact hQ_box.2.2.1 _ ((hbox t ω).2.2.1 i))
    (fun t _ i ω ↦ by rw [QwNormAt_def]; exact hQ_box.2.2.2 _ ((hbox t ω).2.2.1 i))
  have hbit := bit_complexity_quantization ℱ F x₁ α β θ eps L F_star varepsilon T g
    hF_diff hF_lb hL hF_lip (NeZero.pos T) hα hβ0 hβ1 hθ0 hθ1 heps hγ hG hvar_pos
    hg_meas hg_bound hg_unbiased hT_ge
  refine ⟨hbit.1, hbit.2.1, hbit.2.2.1, hbit.2.2.2.1, ?_⟩
  rw [htau]
  exact hbit.2.2.2.2

/-- Joint non-vacuity witness for the closed-form `bit_complexity_quantization_tau` theorem
(`Repaired Corollary 1`) using the hyperparameter-derived exponents `logFloorLowerExp` and
`logFloorUpperExp`. -/
theorem witnessBitComplexity :
    let T : ℕ := 20000000
    let k : ℤ := logFloorLowerExp 2 1 0 (1 / 2) 1 (1 / 2) 2 (1 / 4) T
    let K : ℤ := logFloorUpperExp 1 0 (1 / 2) T
    let x₁ : EuclideanSpace ℝ (Fin 2) := vecOfFn ![Real.pi / 2, Real.pi / 2]
    let Q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := logFloorQuantizer k K
    let g := witnessStochGrad x₁ 1 0 (1 / 2) 1 T Q Q
    ¬ ConvexOn ℝ Set.univ witnessObjective ∧
    ¬ IsEpsStationary witnessObjective (1 / 4) x₁ ∧
    k < K ∧
    Real.logb 2 (Fintype.card (Fin 2 → LogFloorCode k K) : ℝ) ≤
      adamRepairedC5 2 1 0 (1 / 2) 1 (1 / 2) 2 (1 / 4) T ∧
    (∀ t : ℕ, ∀ ω : WitnessSampleSpace T,
      (∀ i : Fin 2, ∀ j : Fin 2, ∃ c : LogFloorCode k K,
        decodeLogFloorCode k K c =
          adamWorkerDelta x₁ 1 0 (1 / 2) 1 T Q Q (fun m i' ↦ g m i' ω) t i j) ∧
      (∀ j : Fin 2, ∃ c : LogFloorCode k K,
        decodeLogFloorCode k K c =
          adamServerBroadcast x₁ 1 0 (1 / 2) 1 T Q Q (fun m i' ↦ g m i' ω) t j)) ∧
    ∫ z : WitnessSampleSpace T × Fin T, ‖gradient witnessObjective
        (efficientAdamRun x₁ 1 0 (1 / 2) 1 T Q Q (fun k' i' ↦ g k' i' z.1) z.2.1).x‖ ^ 2
        ∂((volume : Measure (WitnessSampleSpace T)).prod (uniformFinPMF T).toMeasure) ≤
      (1 / 4 : ℝ) := by
  intro T k K x₁ Q g
  have hQ_meas : Measurable Q := measurable_logFloorQuantizer k K
  have hT_ge : 16 * ((2 : ℝ) ^ 2 + 1 * ((2 : ℕ) : ℝ)) /
        ((1 - (0 : ℝ)) ^ 2 * (1 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 2) *
      (witnessObjective x₁ - 0 + adamC4 2 1 0 (1 / 2) 1 (1 / 2) 2 T) ^ 2 ≤
      (T : ℝ) := by
    have hx1 : witnessObjective x₁ = 1 := witness_init_obj
    have hc4_le : adamC4 2 1 0 (1 / 2) 1 (1 / 2) 2 T ≤ 102 := by
      rw [← adamC2_half_eq_adamC4]
      exact witness_adamC2_le T
    have hc4_nn : 0 ≤ adamC4 2 1 0 (1 / 2) 1 (1 / 2) 2 T :=
      (adam_constants_nonneg (δ_s := 1) (δ_w := 1)
        (by norm_num : 0 < T) (by norm_num) le_rfl (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2
    rw [hx1]
    have hsq : (1 - 0 + adamC4 2 1 0 (1 / 2) 1 (1 / 2) 2 T) ^ 2 ≤ (103 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hcoeff :
        16 * ((2 : ℝ) ^ 2 + 1 * ((2 : ℕ) : ℝ)) /
          ((1 - (0 : ℝ)) ^ 2 * (1 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 2) = 1536 := by
      norm_num
    rw [hcoeff]
    have hT_val : (T : ℝ) = 20000000 := by norm_num [T]
    rw [hT_val]
    linarith
  have hbit := bit_complexity_quantization_tau (witnessFiltration T) witnessObjective
    x₁ 1 0 (1 / 2) 1 (1 / 2) 0 (1 / 4) T g
    witnessObjective_differentiable witnessObjective_lower_bound
    (by norm_num) witnessObjective_lipschitz (by norm_num) le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun t _ i ↦ stronglyMeasurable_witnessStochGrad x₁ 1 0 (1 / 2) 1 T
      hQ_meas hQ_meas t i)
    (fun t _ i ω ↦ witnessStochGrad_norm_le x₁ 1 0 (1 / 2) 1 T Q Q t i ω)
    (fun t ht i ↦ witnessStochGrad_unbiased x₁ 1 0 (1 / 2) 1 T hQ_meas hQ_meas t ht i)
    hT_ge
  exact ⟨witnessObjective_not_convexOn, witness_init_not_stationary,
    hbit.1, hbit.2.2.1, hbit.2.2.2.1, hbit.2.2.2.2⟩

end Papers.arxiv_2205_14473
