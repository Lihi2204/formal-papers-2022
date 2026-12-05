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

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2211_06391.Defs

import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2211_06391.Isotropic

/-!
# Non-Vacuity Witnesses for Isotropic Online Heavy Ball Kaczmarz

Constructs explicit probability spaces `(Ω, μ)` and i.i.d. measurement sequences `{φ_t}_{t ≥ 0}`
in `ℝ²`—first distributed uniformly over `{±e₀, ±e₁}`, and second distributed as standard
`2`-dimensional Gaussian vectors—witnessing unconditionally that all hypotheses and conclusions of
`ohbk_isotropic_linear_convergence`, `ohbk_std_gaussian_linear_convergence`, and
`ohbk_linear_convergence_in_expectation` are jointly satisfiable on non-degenerate models
(`n = 2`, `β = 1 / 16 > 0`, `x₀ = e₀ ≠ 0 = x*`).

## Main declarations

- `Papers.arxiv_2211_06391.ohbk_isotropic_linear_convergence_nonvacuity`: unconditional
  non-degenerate joint-hypothesis witness for `ohbk_isotropic_linear_convergence` and
  `ohbk_linear_convergence_in_expectation`.
- `Papers.arxiv_2211_06391.ohbk_std_gaussian_linear_convergence_nonvacuity`: unconditional
  non-degenerate joint-hypothesis witness for `ohbk_std_gaussian_linear_convergence` and
  `ohbk_linear_convergence_in_expectation`.
-/

public section

namespace Papers.arxiv_2211_06391

private noncomputable def signedBasis2 : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => EuclideanSpace.single 0 1
  | 1 => -EuclideanSpace.single 0 1
  | 2 => EuclideanSpace.single 1 1
  | 3 => -EuclideanSpace.single 1 1

private noncomputable def uniformFin4Measure : MeasureTheory.Measure (Fin 4) :=
  (1 / 4 : ENNReal) • MeasureTheory.Measure.count

private lemma isProbabilityMeasure_uniformFin4 :
    MeasureTheory.IsProbabilityMeasure uniformFin4Measure := by
  refine ⟨?_⟩
  change ((1 / 4 : ENNReal) • MeasureTheory.Measure.count) Set.univ = 1
  rw [FunLike.coe_smul, Pi.smul_apply, MeasureTheory.Measure.count_univ]
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat, ENat.toENNReal_ofNat,
    smul_eq_mul, one_div]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma uniformFin4Measure_map_equiv (e : Fin 4 ≃ Fin 4) :
    MeasureTheory.Measure.map e uniformFin4Measure = uniformFin4Measure := by
  refine MeasureTheory.Measure.ext_of_singleton fun k ↦ ?_
  rw [MeasureTheory.Measure.map_apply (measurable_of_finite e) (measurableSet_singleton k)]
  change (1 / 4 : ENNReal) • MeasureTheory.Measure.count (e ⁻¹' {k}) =
    (1 / 4 : ENNReal) • MeasureTheory.Measure.count {k}
  congr 1
  have hmeas : MeasurableSet (e ⁻¹' {k}) :=
    (measurableSet_singleton k).preimage (measurable_of_finite e)
  rw [MeasureTheory.Measure.count_apply hmeas,
    MeasureTheory.Measure.count_apply (measurableSet_singleton k),
    Set.encard_preimage_of_bijective e.bijective]

/-- **Unconditional non-degenerate joint-hypothesis witness**: in dimension `n = 2` with
momentum `β = 1 / 16 > 0`, distinct initial and target signals `x₀ = e₀ ≠ 0 = x*`, and i.i.d.
measurements distributed uniformly over `{±e₀, ±e₁}`, every hypothesis and conclusion of
`ohbk_isotropic_linear_convergence` and `ohbk_linear_convergence_in_expectation` holds
unconditionally. -/
theorem ohbk_isotropic_linear_convergence_nonvacuity :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
      (_ : MeasureTheory.IsProbabilityMeasure μ)
      (mV : MeasurableSpace (EuclideanSpace ℝ (Fin 2)))
      (_ : @BorelSpace (EuclideanSpace ℝ (Fin 2)) _ mV)
      (β : ℝ) (x₀ xStar : EuclideanSpace ℝ (Fin 2))
      (φ : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
      0 < β ∧ x₀ ≠ xStar ∧
      (∀ s, @Measurable _ _ _ mV (φ s)) ∧
      ProbabilityTheory.iIndepFun (m := fun _ ↦ mV) φ μ ∧
      (∀ s ≥ 1, @ProbabilityTheory.IdentDistrib _ _ _ _ _ mV (φ s) (φ 1) μ μ) ∧
      (∀ᵐ ω ∂μ, φ 1 ω ≠ 0) ∧
      (∀ i : Fin 2,
        @MeasureTheory.Measure.map _ _ _ mV
          (fun ω ↦ WithLp.toLp 2 (Function.update (φ 1 ω).ofLp i (-((φ 1 ω).ofLp i)))) μ =
        @MeasureTheory.Measure.map _ _ _ mV (φ 1) μ) ∧
      (∀ i j : Fin 2,
        @MeasureTheory.Measure.map _ _ _ mV
          (fun ω ↦ WithLp.toLp 2 ((φ 1 ω).ofLp ∘ Equiv.swap i j)) μ =
        @MeasureTheory.Measure.map _ _ _ mV (φ 1) μ) ∧
      β + β ^ 2 < 1 / (4 * (2 : ℝ)) ∧
      ∃ δ' > 0, ∃ q' ∈ Set.Ioo (0 : ℝ) 1,
        ∀ t : ℕ,
          (∫ ω, ‖ohbkNoiselessIter β x₀ xStar (fun s ↦ φ s ω) t - xStar‖ ^ 2 ∂μ) ≤
            q' ^ t * (1 + δ') * ‖x₀ - xStar‖ ^ 2 := by
  let mV : MeasurableSpace (EuclideanSpace ℝ (Fin 2)) := borel (EuclideanSpace ℝ (Fin 2))
  have hmV : @BorelSpace (EuclideanSpace ℝ (Fin 2)) _ mV := ⟨rfl⟩
  let : MeasurableSpace (EuclideanSpace ℝ (Fin 2)) := mV
  have : BorelSpace (EuclideanSpace ℝ (Fin 2)) := hmV
  have : MeasureTheory.IsProbabilityMeasure uniformFin4Measure :=
    isProbabilityMeasure_uniformFin4
  let Ω := ℕ → Fin 4
  let μ : MeasureTheory.Measure Ω :=
    MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ uniformFin4Measure)
  let X : ℕ → Ω → Fin 4 := fun s ω ↦ ω s
  let φ : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun s ω ↦ signedBasis2 (X s ω)
  have hX_meas : ∀ s, Measurable (X s) := fun s ↦ measurable_pi_apply s
  have hX_indep : ProbabilityTheory.iIndepFun X μ := by
    rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map hX_meas]
    have hid : (fun ω s ↦ X s ω) = (id : Ω → Ω) := rfl
    rw [hid, MeasureTheory.Measure.map_id]
    refine congrArg MeasureTheory.Measure.infinitePi (funext fun s ↦ ?_)
    exact (MeasureTheory.Measure.infinitePi_map_eval (fun _ : ℕ ↦ uniformFin4Measure) s).symm
  have hX_ident : ∀ s ≥ 1, ProbabilityTheory.IdentDistrib (X s) (X 1) μ μ := by
    intro s _
    refine ⟨(hX_meas s).aemeasurable, (hX_meas 1).aemeasurable, ?_⟩
    rw [MeasureTheory.Measure.infinitePi_map_eval, MeasureTheory.Measure.infinitePi_map_eval]
  have hφ_meas : ∀ s, Measurable (φ s) :=
    fun s ↦ (measurable_of_finite signedBasis2).comp (hX_meas s)
  have hφ_indep : ProbabilityTheory.iIndepFun φ μ :=
    hX_indep.comp (fun _ ↦ signedBasis2) (fun _ ↦ measurable_of_finite signedBasis2)
  have hφ_ident : ∀ s ≥ 1, ProbabilityTheory.IdentDistrib (φ s) (φ 1) μ μ :=
    fun s hs ↦ (hX_ident s hs).comp (measurable_of_finite signedBasis2)
  have hne : ∀ᵐ ω ∂μ, φ 1 ω ≠ 0 := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    match h : X 1 ω with
    | 0 => intro hzero; have hn := congrArg norm hzero; simp [φ, signedBasis2, h] at hn
    | 1 => intro hzero; have hn := congrArg norm hzero; simp [φ, signedBasis2, h] at hn
    | 2 => intro hzero; have hn := congrArg norm hzero; simp [φ, signedBasis2, h] at hn
    | 3 => intro hzero; have hn := congrArg norm hzero; simp [φ, signedBasis2, h] at hn
  have hmap_φ1 : MeasureTheory.Measure.map (φ 1) μ =
      MeasureTheory.Measure.map signedBasis2 uniformFin4Measure := by
    have hcomp : φ 1 = signedBasis2 ∘ X 1 := rfl
    rw [hcomp, ← MeasureTheory.Measure.map_map (measurable_of_finite signedBasis2) (hX_meas 1),
      MeasureTheory.Measure.infinitePi_map_eval]
  have hsign : ∀ i : Fin 2,
      MeasureTheory.Measure.map
        (fun ω ↦ WithLp.toLp 2 (Function.update (φ 1 ω).ofLp i (-((φ 1 ω).ofLp i)))) μ =
      MeasureTheory.Measure.map (φ 1) μ := by
    intro i
    let flip : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun v ↦ WithLp.toLp 2 (Function.update v.ofLp i (-v.ofLp i))
    have hflip_meas : Measurable flip := by
      refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)).measurable
      by_cases hk : k = i
      · subst hk; simp only [Function.update_self]; fun_prop
      · simp only [Function.update_of_ne hk]; fun_prop
    have hcomp : (fun ω ↦ flip (φ 1 ω)) = (flip ∘ signedBasis2) ∘ X 1 := rfl
    rw [hcomp, ← MeasureTheory.Measure.map_map (hflip_meas.comp (measurable_of_finite signedBasis2))
      (hX_meas 1), MeasureTheory.Measure.infinitePi_map_eval, hmap_φ1]
    let σ : Fin 4 ≃ Fin 4 :=
      if i = 0 then Equiv.swap 0 1 else Equiv.swap 2 3
    have hσ_eq : flip ∘ signedBasis2 = signedBasis2 ∘ σ := by
      funext k
      fin_cases i <;> fin_cases k <;> ext j <;> fin_cases j <;>
        simp [flip, signedBasis2, σ, Equiv.swap_apply_def]
    rw [hσ_eq, ← MeasureTheory.Measure.map_map (measurable_of_finite signedBasis2)
      (measurable_of_finite σ), uniformFin4Measure_map_equiv σ]
  have hswap : ∀ i j : Fin 2,
      MeasureTheory.Measure.map
        (fun ω ↦ WithLp.toLp 2 ((φ 1 ω).ofLp ∘ Equiv.swap i j)) μ =
      MeasureTheory.Measure.map (φ 1) μ := by
    intro i j
    let sw : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun v ↦ WithLp.toLp 2 (v.ofLp ∘ Equiv.swap i j)
    have hsw_meas : Measurable sw :=
      ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun k ↦ (continuous_apply (Equiv.swap i j k)).comp
          (PiLp.continuous_ofLp 2 _))).measurable
    have hcomp : (fun ω ↦ sw (φ 1 ω)) = (sw ∘ signedBasis2) ∘ X 1 := rfl
    rw [hcomp, ← MeasureTheory.Measure.map_map (hsw_meas.comp (measurable_of_finite signedBasis2))
      (hX_meas 1), MeasureTheory.Measure.infinitePi_map_eval, hmap_φ1]
    let τ : Fin 4 ≃ Fin 4 :=
      if i = j then Equiv.refl (Fin 4) else Equiv.swap 0 2 * Equiv.swap 1 3
    have hτ_eq : sw ∘ signedBasis2 = signedBasis2 ∘ τ := by
      funext k
      fin_cases i <;> fin_cases j <;> fin_cases k <;> ext r <;> fin_cases r <;>
        simp [sw, signedBasis2, τ, Equiv.swap_apply_def]
    rw [hτ_eq, ← MeasureTheory.Measure.map_map (measurable_of_finite signedBasis2)
      (measurable_of_finite τ), uniformFin4Measure_map_equiv τ]
  have hβ : (0 : ℝ) < 1 / 16 := by norm_num
  have hx0_ne : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h
    have hn := congrArg norm h
    simp at hn
  have hβ_iso : (1 / 16 : ℝ) + (1 / 16 : ℝ) ^ 2 < 1 / (4 * (2 : ℝ)) := by norm_num
  exact ⟨Ω, inferInstance, μ, inferInstance, mV, hmV, 1 / 16, EuclideanSpace.single 0 1, 0, φ,
    hβ, hx0_ne, hφ_meas, hφ_indep, hφ_ident, hne, hsign, hswap, hβ_iso,
    ohbk_isotropic_linear_convergence hβ.le (EuclideanSpace.single 0 1) 0
      hφ_meas hφ_indep hφ_ident hne hsign hswap hβ_iso⟩

/-- **Unconditional non-degenerate joint-hypothesis witness for standard Gaussian measurements**:
in dimension `n = 2` with momentum `β = 1 / 16 > 0`, distinct initial and target signals
`x₀ = e₀ ≠ 0 = x*`, and i.i.d. standard Gaussian measurements
`φ_t ~ stdGaussian (EuclideanSpace ℝ (Fin 2))`, every hypothesis and conclusion of
`ohbk_std_gaussian_linear_convergence` and `ohbk_linear_convergence_in_expectation` holds
unconditionally. -/
theorem ohbk_std_gaussian_linear_convergence_nonvacuity :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
      (_ : MeasureTheory.IsProbabilityMeasure μ)
      (mV : MeasurableSpace (EuclideanSpace ℝ (Fin 2)))
      (_ : @BorelSpace (EuclideanSpace ℝ (Fin 2)) _ mV)
      (β : ℝ) (x₀ xStar : EuclideanSpace ℝ (Fin 2))
      (φ : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
      0 < β ∧ x₀ ≠ xStar ∧
      (∀ s, @Measurable _ _ _ mV (φ s)) ∧
      ProbabilityTheory.iIndepFun (m := fun _ ↦ mV) φ μ ∧
      (∀ s ≥ 1, @ProbabilityTheory.IdentDistrib _ _ _ _ _ mV (φ s) (φ 1) μ μ) ∧
      @ProbabilityTheory.HasLaw _ _ _ mV (φ 1)
        (@ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2)) _ _ _ mV) μ ∧
      β + β ^ 2 < 1 / (4 * (2 : ℝ)) ∧
      ∃ δ' > 0, ∃ q' ∈ Set.Ioo (0 : ℝ) 1,
        ∀ t : ℕ,
          (∫ ω, ‖ohbkNoiselessIter β x₀ xStar (fun s ↦ φ s ω) t - xStar‖ ^ 2 ∂μ) ≤
            q' ^ t * (1 + δ') * ‖x₀ - xStar‖ ^ 2 := by
  let mV : MeasurableSpace (EuclideanSpace ℝ (Fin 2)) := borel (EuclideanSpace ℝ (Fin 2))
  have hmV : @BorelSpace (EuclideanSpace ℝ (Fin 2)) _ mV := ⟨rfl⟩
  let : MeasurableSpace (EuclideanSpace ℝ (Fin 2)) := mV
  have : BorelSpace (EuclideanSpace ℝ (Fin 2)) := hmV
  let Ω := ℕ → EuclideanSpace ℝ (Fin 2)
  let μ : MeasureTheory.Measure Ω :=
    MeasureTheory.Measure.infinitePi
      (fun _ : ℕ ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2)))
  let φ : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun s ω ↦ ω s
  have hφ_meas : ∀ s, Measurable (φ s) := fun s ↦ measurable_pi_apply s
  have hφ_indep : ProbabilityTheory.iIndepFun φ μ := by
    rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map hφ_meas]
    have hid : (fun ω s ↦ φ s ω) = (id : Ω → Ω) := rfl
    rw [hid, MeasureTheory.Measure.map_id]
    refine congrArg MeasureTheory.Measure.infinitePi (funext fun s ↦ ?_)
    exact (MeasureTheory.Measure.infinitePi_map_eval
      (fun _ : ℕ ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))) s).symm
  have hφ_ident : ∀ s ≥ 1, ProbabilityTheory.IdentDistrib (φ s) (φ 1) μ μ := by
    intro s _
    refine ⟨(hφ_meas s).aemeasurable, (hφ_meas 1).aemeasurable, ?_⟩
    rw [MeasureTheory.Measure.infinitePi_map_eval, MeasureTheory.Measure.infinitePi_map_eval]
  have hlaw : ProbabilityTheory.HasLaw (φ 1)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))) μ :=
    ⟨(hφ_meas 1).aemeasurable, MeasureTheory.Measure.infinitePi_map_eval _ 1⟩
  have hβ : (0 : ℝ) < 1 / 16 := by norm_num
  have hx0_ne : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h
    have hn := congrArg norm h
    simp at hn
  have hβ_iso : (1 / 16 : ℝ) + (1 / 16 : ℝ) ^ 2 < 1 / (4 * (2 : ℝ)) := by norm_num
  exact ⟨Ω, inferInstance, μ, inferInstance, mV, hmV, 1 / 16, EuclideanSpace.single 0 1, 0, φ,
    hβ, hx0_ne, hφ_meas, hφ_indep, hφ_ident, hlaw, hβ_iso,
    ohbk_std_gaussian_linear_convergence hβ.le (EuclideanSpace.single 0 1) 0
      hφ_meas hφ_indep hφ_ident hlaw hβ_iso⟩

end Papers.arxiv_2211_06391
