module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oriane Blondel, "A note on the antisymmetry
   in the speed of a random walk in reversible dynamic random environment", arXiv:2210.10427,
   https://arxiv.org/abs/2210.10427, DOI: https://doi.org/10.1214/23-ecp514. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2210_10427.DiscreteAntisymmetry

import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Discrete-Time Joint Non-Vacuity Witness and Shared Probability Helpers

This module constructs a genuine, dynamic, space-time stationary, time-reversible discrete-time
Boolean spin environment witness satisfying every hypothesis of `discrete_antisymmetry` with
nonzero asymptotic speeds `v(1/4) = 1/4` and `v(-1/4) = -1/4`. It also provides shared helper
lemmas (product-space pair independence, `discreteDir` expectation under `Bernoulli(p)`, variance
decay to weak LLN, and unit-interval product marginals) reused by the continuous-time witness.

## Main declarations

- `Papers.«arxiv-2210.10427».indepFun_prod_pair`,
  `Papers.«arxiv-2210.10427».integral_discreteDir_eq`,
  `Papers.«arxiv-2210.10427».tendstoInMeasure_of_variance_bound`,
  `Papers.«arxiv-2210.10427».isUniform_unitInterval_infinitePi`: shared probability helpers for
  constructed witnesses.
- `Papers.«arxiv-2210.10427».exists_discrete_antisymmetry_witness`: non-vacuity of
  `discrete_antisymmetry` with nonzero speed on a dynamic environment.

## Source correspondence

- `antisymmetry.tex`:
  - Theorem 1 discrete setting (L90–L102): joint non-vacuity on a genuinely dynamic
    time-varying environment with nonzero asymptotic speed (`exists_discrete_antisymmetry_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2210_10427

open MeasureTheory ProbabilityTheory Filter TauCeti TauCeti.Probability
open scoped Topology ENNReal NNReal

/-! ### Shared probability helpers -/

section SharedProbHelpers

/-- Pairwise product-space lifting of `IndepFun`: if `(f₁, g₁)` are independent under `μ₁` and
`(f₂, g₂)` are independent under `μ₂`, then `(f₁, f₂)` and `(g₁, g₂)` are independent under
`μ₁.prod μ₂`. -/
theorem indepFun_prod_pair {Ω₁ Ω₂ β₁ β₂ γ₁ γ₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace β₁] [MeasurableSpace β₂]
    [MeasurableSpace γ₁] [MeasurableSpace γ₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f₁ : Ω₁ → β₁} {g₁ : Ω₁ → γ₁} {f₂ : Ω₂ → β₂} {g₂ : Ω₂ → γ₂}
    (hf₁ : Measurable f₁) (hg₁ : Measurable g₁) (hf₂ : Measurable f₂) (hg₂ : Measurable g₂)
    (h₁ : IndepFun f₁ g₁ μ₁) (h₂ : IndepFun f₂ g₂ μ₂) :
    IndepFun (fun ω : Ω₁ × Ω₂ ↦ (f₁ ω.1, f₂ ω.2))
      (fun ω : Ω₁ × Ω₂ ↦ (g₁ ω.1, g₂ ω.2)) (μ₁.prod μ₂) := by
  rw [IndepFun_iff]
  rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
  let f : Ω₁ × Ω₂ → β₁ × β₂ := fun ω ↦ (f₁ ω.1, f₂ ω.2)
  let g : Ω₁ × Ω₂ → γ₁ × γ₂ := fun ω ↦ (g₁ ω.1, g₂ ω.2)
  have hf : Measurable f := (hf₁.comp measurable_fst).prodMk (hf₂.comp measurable_snd)
  have hg : Measurable g := (hg₁.comp measurable_fst).prodMk (hg₂.comp measurable_snd)
  have h1 : ∀ ω₂ : Ω₂,
      μ₁ ((fun x : Ω₁ ↦ (x, ω₂)) ⁻¹' (f ⁻¹' A ∩ g ⁻¹' B)) =
        μ₁ ((fun x : Ω₁ ↦ (x, ω₂)) ⁻¹' (f ⁻¹' A)) *
          μ₁ ((fun x : Ω₁ ↦ (x, ω₂)) ⁻¹' (g ⁻¹' B)) := by
    intro ω₂
    have heqA : (fun x : Ω₁ ↦ (x, ω₂)) ⁻¹' (f ⁻¹' A) = f₁ ⁻¹' {y₁ | (y₁, f₂ ω₂) ∈ A} := rfl
    have heqB : (fun x : Ω₁ ↦ (x, ω₂)) ⁻¹' (g ⁻¹' B) = g₁ ⁻¹' {z₁ | (z₁, g₂ ω₂) ∈ B} := rfl
    have heqAB : (fun x : Ω₁ ↦ (x, ω₂)) ⁻¹' (f ⁻¹' A ∩ g ⁻¹' B) =
        f₁ ⁻¹' {y₁ | (y₁, f₂ ω₂) ∈ A} ∩ g₁ ⁻¹' {z₁ | (z₁, g₂ ω₂) ∈ B} := rfl
    rw [heqAB, heqA, heqB]
    exact h₁.measure_inter_preimage_eq_mul _ _
      (hA.preimage (measurable_id.prodMk measurable_const))
      (hB.preimage (measurable_id.prodMk measurable_const))
  let φ : β₂ → ℝ≥0∞ := fun y₂ ↦ μ₁ (f₁ ⁻¹' {y₁ | (y₁, y₂) ∈ A})
  let ψ : γ₂ → ℝ≥0∞ := fun z₂ ↦ μ₁ (g₁ ⁻¹' {z₁ | (z₁, z₂) ∈ B})
  have hφ : Measurable φ := by
    have hm : MeasurableSet ((fun p : β₂ × Ω₁ ↦ (f₁ p.2, p.1)) ⁻¹' A) :=
      ((hf₁.comp measurable_snd).prodMk measurable_fst) hA
    change Measurable fun x ↦ μ₁ (Prod.mk x ⁻¹' ((fun p : β₂ × Ω₁ ↦ (f₁ p.2, p.1)) ⁻¹' A))
    exact measurable_measure_prodMk_left hm
  have hψ : Measurable ψ := by
    have hm : MeasurableSet ((fun p : γ₂ × Ω₁ ↦ (g₁ p.2, p.1)) ⁻¹' B) :=
      ((hg₁.comp measurable_snd).prodMk measurable_fst) hB
    change Measurable fun x ↦ μ₁ (Prod.mk x ⁻¹' ((fun p : γ₂ × Ω₁ ↦ (g₁ p.2, p.1)) ⁻¹' B))
    exact measurable_measure_prodMk_left hm
  have hL : (μ₁.prod μ₂) (f ⁻¹' A ∩ g ⁻¹' B) =
      ∫⁻ ω₂, φ (f₂ ω₂) * ψ (g₂ ω₂) ∂μ₂ := by
    rw [Measure.prod_apply_symm ((hf hA).inter (hg hB))]
    refine lintegral_congr fun ω₂ ↦ ?_
    exact h1 ω₂
  have hA_eq : (μ₁.prod μ₂) (f ⁻¹' A) = ∫⁻ ω₂, φ (f₂ ω₂) ∂μ₂ := by
    rw [Measure.prod_apply_symm (hf hA)]
    rfl
  have hB_eq : (μ₁.prod μ₂) (g ⁻¹' B) = ∫⁻ ω₂, ψ (g₂ ω₂) ∂μ₂ := by
    rw [Measure.prod_apply_symm (hg hB)]
    rfl
  rw [hL, hA_eq, hB_eq]
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
    (hφ.comp hf₂) (hψ.comp hg₂) (h₂.comp hφ hψ)

private lemma uniform_real_Iic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : pdf.IsUniform U (Set.Icc (0 : ℝ) 1) P)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    P.real {ω | U ω ≤ a} = a := by
  have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Iic a = Set.Icc (0 : ℝ) a := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3.trans ha1⟩, h3⟩⟩
  have hm : P {ω | U ω ≤ a} = ENNReal.ofReal a := by
    change P (U ⁻¹' Set.Iic a) = ENNReal.ofReal a
    rw [hU.measure_preimage measurableSet_Iic, hinter, Real.volume_Icc, Real.volume_Icc,
      sub_zero, sub_zero, ENNReal.ofReal_one, div_one]
  rw [measureReal_def, hm, ENNReal.toReal_ofReal ha0]

/-- Expected single step of `discreteDir c (B ω) (U ω)` when `B ~ Bernoulli(p)` and
`U ~ Uniform([0, 1])` are independent and `c ∈ [-1/2, 1/2]`. -/
theorem integral_discreteDir_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : Ω → Bool} {U : Ω → ℝ} {p : unitInterval}
    (hB_meas : Measurable B) (hU_meas : Measurable U)
    (hB : HasLaw B (bernoulliMeasure true false p) P)
    (hU : pdf.IsUniform U (Set.Icc (0 : ℝ) 1) P)
    (hBU : IndepFun B U P) {c : ℝ} (hc1 : -1 / 2 ≤ c) (hc2 : c ≤ 1 / 2) :
    ∫ ω, (discreteDir c (B ω) (U ω) : ℝ) ∂P = (4 * (p : ℝ) - 2) * c := by
  let indT : Ω → ℝ := fun ω ↦ if B ω = true then 1 else 0
  let indF : Ω → ℝ := fun ω ↦ if B ω = false then 1 else 0
  let dT : Ω → ℝ := fun ω ↦ (discreteDir c true (U ω) : ℝ)
  let dF : Ω → ℝ := fun ω ↦ (discreteDir c false (U ω) : ℝ)
  have hindT_meas : Measurable indT :=
    Measurable.ite (hB_meas (measurableSet_singleton true)) measurable_const measurable_const
  have hindF_meas : Measurable indF :=
    Measurable.ite (hB_meas (measurableSet_singleton false)) measurable_const measurable_const
  have hdT_meas : Measurable dT :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      ((measurable_discreteDir c true).comp hU_meas)
  have hdF_meas : Measurable dF :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      ((measurable_discreteDir c false).comp hU_meas)
  have hbd_dir (b : Bool) (ω : Ω) : |(discreteDir c b (U ω) : ℝ)| ≤ 1 := by
    rcases discreteDir_mem_pair c b (U ω) with h | h <;>
      (rw [h]; norm_num)
  have heq : (fun ω ↦ (discreteDir c (B ω) (U ω) : ℝ)) =
      fun ω ↦ indT ω * dT ω + indF ω * dF ω := by
    ext ω
    cases h : B ω <;> simp [indT, indF, dT, dF, h]
  rw [heq]
  have hiT : Integrable (fun ω ↦ indT ω * dT ω) P :=
    (integrable_const (1 : ℝ)).mono' (hindT_meas.mul hdT_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |indT ω| ≤ 1 := by by_cases hb : B ω = true <;> simp [indT, hb]
        calc |indT ω| * |dT ω| ≤ 1 * 1 :=
              mul_le_mul h1 (hbd_dir true ω) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1)
  have hiF : Integrable (fun ω ↦ indF ω * dF ω) P :=
    (integrable_const (1 : ℝ)).mono' (hindF_meas.mul hdF_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |indF ω| ≤ 1 := by by_cases hb : B ω = false <;> simp [indF, hb]
        calc |indF ω| * |dF ω| ≤ 1 * 1 :=
              mul_le_mul h1 (hbd_dir false ω) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1)
  rw [integral_add hiT hiF]
  have hindepT : IndepFun indT dT P :=
    hBU.comp (Measurable.of_discrete (f := fun b : Bool ↦ if b = true then (1 : ℝ) else 0))
      ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp (measurable_discreteDir c true))
  have hindepF : IndepFun indF dF P :=
    hBU.comp (Measurable.of_discrete (f := fun b : Bool ↦ if b = false then (1 : ℝ) else 0))
      ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp (measurable_discreteDir c false))
  rw [hindepT.integral_fun_mul_eq_mul_integral
      hindT_meas.aestronglyMeasurable hdT_meas.aestronglyMeasurable,
    hindepF.integral_fun_mul_eq_mul_integral
      hindF_meas.aestronglyMeasurable hdF_meas.aestronglyMeasurable]
  have hET : ∫ ω, indT ω ∂P = (p : ℝ) := by
    let ST : Set Ω := B ⁻¹' {true}
    have hind : indT = ST.indicator 1 := by
      ext ω
      simp [indT, ST, Set.indicator]
    rw [hind, integral_indicator_one (hB_meas (measurableSet_singleton true))]
    change P.real {ω | B ω = true} = (p : ℝ)
    rw [hB.measureReal_eq (p := fun b : Bool ↦ b = true) (measurableSet_singleton true)]
    change (bernoulliMeasure true false p).real {true} = (p : ℝ)
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true)
        rfl Bool.false_ne_true]
  have hEF : ∫ ω, indF ω ∂P = 1 - (p : ℝ) := by
    let SF : Set Ω := B ⁻¹' {false}
    have hind : indF = SF.indicator 1 := by
      ext ω
      simp [indF, SF, Set.indicator]
    rw [hind, integral_indicator_one (hB_meas (measurableSet_singleton false))]
    change P.real {ω | B ω = false} = 1 - (p : ℝ)
    rw [hB.measureReal_eq (p := fun b : Bool ↦ b = false) (measurableSet_singleton false)]
    change (bernoulliMeasure true false p).real {false} = 1 - (p : ℝ)
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false)
        Bool.false_ne_true.symm rfl]
  have hdT_int : ∫ ω, dT ω ∂P = 2 * c := by
    let S : Set Ω := {ω | U ω ≤ 1 / 2 + c}
    have hS : MeasurableSet S := hU_meas measurableSet_Iic
    have hfun : dT = fun ω ↦ 2 * S.indicator 1 ω - 1 := by
      ext ω
      simp only [dT, discreteDir_true, S, Set.indicator, Pi.one_apply, Set.mem_ofPred_eq]
      split_ifs <;> norm_num
    rw [hfun, integral_sub (f := fun ω ↦ 2 * S.indicator 1 ω) (g := fun _ ↦ (1 : ℝ))
        (((integrable_const (1 : ℝ)).indicator hS).const_mul 2) (integrable_const 1),
      integral_const_mul, integral_indicator_one hS, integral_const, probReal_univ, smul_eq_mul,
      mul_one, uniform_real_Iic hU (by linarith) (by linarith)]
    ring
  have hdF_int : ∫ ω, dF ω ∂P = -2 * c := by
    let S : Set Ω := {ω | U ω ≤ 1 / 2 - c}
    have hS : MeasurableSet S := hU_meas measurableSet_Iic
    have hfun : dF = fun ω ↦ 2 * S.indicator 1 ω - 1 := by
      ext ω
      simp only [dF, discreteDir_false, S, Set.indicator, Pi.one_apply, Set.mem_ofPred_eq]
      split_ifs <;> norm_num
    rw [hfun, integral_sub (f := fun ω ↦ 2 * S.indicator 1 ω) (g := fun _ ↦ (1 : ℝ))
        (((integrable_const (1 : ℝ)).indicator hS).const_mul 2) (integrable_const 1),
      integral_const_mul, integral_indicator_one hS, integral_const, probReal_univ, smul_eq_mul,
      mul_one, uniform_real_Iic hU (by linarith) (by linarith)]
    ring
  rw [hET, hEF, hdT_int, hdF_int]
  ring

/-- Chebyshev-based weak LLN criterion: if `Z n` has constant expectation `c` and variance
`Var[Z n; P] ≤ C / n` for `n ≥ 1`, then `Z` converges in measure to `c`. -/
theorem tendstoInMeasure_of_variance_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} {c C : ℝ}
    (hZ_mem : ∀ n : ℕ, 1 ≤ n → MemLp (Z n) 2 P)
    (hZ_int : ∀ n : ℕ, 1 ≤ n → ∫ ω, Z n ω ∂P = c)
    (hZ_var : ∀ n : ℕ, 1 ≤ n → Var[Z n; P] ≤ C / (n : ℝ)) :
    TendstoInMeasure P Z atTop (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_dist]
  intro δ hδ
  have hlim_real : Tendsto (fun n : ℕ ↦ (C / δ ^ 2) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim_enn : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((C / δ ^ 2) / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_real
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_enn
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
  have hcheb := meas_ge_le_variance_div_sq (hZ_mem n hn) hδ
  rw [hZ_int n hn] at hcheb
  have hset : {ω | δ ≤ dist (Z n ω) c} = {ω | δ ≤ |Z n ω - c|} := by
    ext ω
    simp [Real.dist_eq]
  rw [hset]
  refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
  have hdiv : Var[Z n; P] / δ ^ 2 ≤ (C / (n : ℝ)) / δ ^ 2 :=
    div_le_div_of_nonneg_right (hZ_var n hn) (sq_nonneg δ)
  rw [div_div, mul_comm (n : ℝ) (δ ^ 2), ← div_div] at hdiv
  exact hdiv

/-- Coordinate evaluation `(u : ι → unitInterval) ↦ (u p : ℝ)` is uniform on `[0, 1]` under the
infinite product measure of `volume` on `unitInterval`. -/
theorem isUniform_unitInterval_infinitePi {ι : Type*} (p : ι) :
    pdf.IsUniform (fun u : ι → unitInterval ↦ (u p : ℝ)) (Set.Icc (0 : ℝ) 1)
      (Measure.infinitePi fun _ : ι ↦ (volume : Measure unitInterval)) := by
  have hm : Measurable fun u : ι → unitInterval ↦ (u p : ℝ) :=
    measurable_subtype_coe.comp (measurable_pi_apply p)
  refine ⟨hm.aemeasurable, ?_⟩
  have hcomp : (fun u : ι → unitInterval ↦ (u p : ℝ)) =
      ((↑) : unitInterval → ℝ) ∘ fun u : ι → unitInterval ↦ u p := rfl
  rw [hcomp, ← Measure.map_map measurable_subtype_coe (measurable_pi_apply p),
    Measure.infinitePi_map_eval, unitInterval.measurePreserving_coe.map_eq,
    ProbabilityTheory.cond, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]

end SharedProbHelpers

/-! ### Discrete-time dynamic non-trivial speed witness -/

section DiscreteAntisymmetryWitness

private lemma discreteWalk_abs_le {Ω : Type*} (ε : ℝ) (η : ℕ → Ω → ℤ → Bool)
    (U : ℤ × ℕ → Ω → ℝ) (ω : Ω) (n : ℕ) :
    |discreteWalk ε η U 0 n ω| ≤ (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [discreteWalk_succ, Nat.cast_succ]
    have htri := abs_add_le (discreteWalk ε η U 0 n ω)
      (discreteArrow ε η U (discreteWalk ε η U 0 n ω) n ω)
    have har : |discreteArrow ε η U (discreteWalk ε η U 0 n ω) n ω| = 1 := by
      rcases discreteArrow_mem_pair ε η U (discreteWalk ε η U 0 n ω) n ω with h | h <;> simp [h]
    linarith

private lemma discreteWalk_factor_of_le (c : ℝ) (j k : ℕ) (hk : k ≤ j) :
    ∃ F : ({m : ℕ | m < j} → ℤ → Bool) × ({p : ℤ × ℕ | p.2 < j} → unitInterval) → ℤ,
      Measurable F ∧
      ∀ (w₁ : ℕ → ℤ → Bool) (w₂ : ℤ × ℕ → unitInterval),
        discreteWalk c (fun m (ω : (ℕ → ℤ → Bool) × (ℤ × ℕ → unitInterval)) ↦ ω.1 m)
            (fun p ω ↦ (ω.2 p : ℝ)) 0 k (w₁, w₂) =
          F (({m : ℕ | m < j} : Set ℕ).domRestrict w₁,
            ({p : ℤ × ℕ | p.2 < j} : Set (ℤ × ℕ)).domRestrict w₂) := by
  induction k with
  | zero => exact ⟨fun _ ↦ 0, measurable_const, fun _ _ ↦ rfl⟩
  | succ k ih =>
    have hkj : k < j := hk
    obtain ⟨F, hF_meas, hF_eq⟩ := ih hkj.le
    let G : ({m : ℕ | m < j} → ℤ → Bool) × ({p : ℤ × ℕ | p.2 < j} → unitInterval) → ℤ :=
      fun s ↦
        let y := F s
        y + discreteDir c (s.1 ⟨k, hkj⟩ y) ((s.2 ⟨(y, k), hkj⟩ : unitInterval) : ℝ)
    have hG_meas : Measurable G := by
      refine hF_meas.add ?_
      have hb : Measurable fun s : ({m : ℕ | m < j} → ℤ → Bool) ×
            ({p : ℤ × ℕ | p.2 < j} → unitInterval) ↦ s.1 ⟨k, hkj⟩ (F s) := by
        intro A hA
        have hpre : (fun s ↦ s.1 ⟨k, hkj⟩ (F s)) ⁻¹' A =
            ⋃ y : ℤ, F ⁻¹' {y} ∩ (fun s ↦ s.1 ⟨k, hkj⟩ y) ⁻¹' A := by
          ext s; simp [Set.mem_iUnion]
        rw [hpre]
        exact MeasurableSet.iUnion fun y ↦ (hF_meas (measurableSet_singleton y)).inter
          (((measurable_pi_apply y).comp
            ((measurable_pi_apply (⟨k, hkj⟩ : {m : ℕ | m < j})).comp measurable_fst)) hA)
      have hu : Measurable fun s : ({m : ℕ | m < j} → ℤ → Bool) ×
            ({p : ℤ × ℕ | p.2 < j} → unitInterval) ↦
          ((s.2 ⟨(F s, k), hkj⟩ : unitInterval) : ℝ) := by
        intro A hA
        have hpre : (fun s ↦ ((s.2 ⟨(F s, k), hkj⟩ : unitInterval) : ℝ)) ⁻¹' A =
            ⋃ y : ℤ, F ⁻¹' {y} ∩ (fun s ↦ ((s.2 ⟨(y, k), hkj⟩ : unitInterval) : ℝ)) ⁻¹' A := by
          ext s; simp [Set.mem_iUnion]
        rw [hpre]
        exact MeasurableSet.iUnion fun y ↦ (hF_meas (measurableSet_singleton y)).inter
          ((measurable_subtype_coe.comp
            ((measurable_pi_apply (⟨(y, k), hkj⟩ : {p : ℤ × ℕ | p.2 < j})).comp measurable_snd))
            hA)
      exact (measurable_discreteDir_uncurry c).comp (hb.prodMk hu)
    refine ⟨G, hG_meas, fun w₁ w₂ ↦ ?_⟩
    rw [discreteWalk_succ, hF_eq w₁ w₂]
    rfl

private lemma tendstoInMeasure_discreteWalk_witness (c : ℝ) (hc1 : -1 / 2 ≤ c) (hc2 : c ≤ 1 / 2) :
    let p34 : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
    let Ω₁ := ℕ → ℤ → Bool
    let Ω₂ := ℤ × ℕ → unitInterval
    let Q₁ : Measure Ω₁ := Measure.infinitePi fun _ : ℕ ↦ bernoulliHomMeasure ℤ p34
    let Q₂ : Measure Ω₂ := Measure.infinitePi fun _ : ℤ × ℕ ↦ (volume : Measure unitInterval)
    let P : Measure (Ω₁ × Ω₂) := Q₁.prod Q₂
    let η : ℕ → (Ω₁ × Ω₂) → ℤ → Bool := fun n ω ↦ ω.1 n
    let U : ℤ × ℕ → (Ω₁ × Ω₂) → ℝ := fun p ω ↦ (ω.2 p : ℝ)
    TendstoInMeasure P (fun n ω ↦ (discreteWalk c η U 0 n ω : ℝ) / n) atTop (fun _ ↦ c) := by
  intro p34 Ω₁ Ω₂ Q₁ Q₂ P η U
  have hη_meas : ∀ n, Measurable (η n) := fun n ↦ (measurable_pi_apply n).comp measurable_fst
  have hU_meas : ∀ p, Measurable (U p) := fun p ↦
    measurable_subtype_coe.comp ((measurable_pi_apply p).comp measurable_snd)
  have hU_unif : ∀ p, pdf.IsUniform (U p) (Set.Icc (0 : ℝ) 1) P := by
    intro p
    refine ⟨(hU_meas p).aemeasurable, ?_⟩
    have hcomp : U p = ((↑) : unitInterval → ℝ) ∘ (fun u : Ω₂ ↦ u p) ∘ Prod.snd := rfl
    rw [hcomp,
      ← Measure.map_map measurable_subtype_coe ((measurable_pi_apply p).comp measurable_snd),
      ← Measure.map_map (measurable_pi_apply p) measurable_snd, measurePreserving_snd.map_eq]
    have hcomp2 : (fun u : Ω₂ ↦ (u p : ℝ)) = ((↑) : unitInterval → ℝ) ∘ fun u : Ω₂ ↦ u p := rfl
    have hmp := (isUniform_unitInterval_infinitePi (ι := ℤ × ℕ) p).map_eq
    rw [hcomp2, ← Measure.map_map measurable_subtype_coe (measurable_pi_apply p)] at hmp
    exact hmp
  have hUη_indep : IndepFun (fun ω p ↦ U p ω) (fun ω n ↦ η n ω) P :=
    (indepFun_prod (measurable_id : Measurable (id : Ω₁ → Ω₁))
      (measurable_pi_iff.mpr fun p ↦ measurable_subtype_coe.comp (measurable_pi_apply p))).symm
  let Y : ℕ → (Ω₁ × Ω₂) → ℤ := discreteWalk c η U 0
  let step : ℕ → (Ω₁ × Ω₂) → ℝ := fun k ω ↦ (discreteArrow c η U (Y k ω) k ω : ℝ)
  have hstep_meas : ∀ k, Measurable (step k) := fun k ↦ by
    have heq : step k = fun ω ↦ ((Y (k + 1) ω - Y k ω : ℤ) : ℝ) := by
      ext ω
      simp [step, Y, discreteWalk_succ]
    rw [heq]
    exact (measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      ((measurable_discreteWalk c hη_meas hU_meas 0 (k + 1)).sub
        (measurable_discreteWalk c hη_meas hU_meas 0 k))
  have hstep_bd : ∀ k ω, step k ω ∈ Set.Icc (-1 : ℝ) 1 := fun k ω ↦ by
    rcases discreteArrow_mem_pair c η U (Y k ω) k ω with h | h <;>
      simp [step, h, Set.mem_Icc]
  have hstep_mem : ∀ k, MemLp (step k) 2 P := fun k ↦
    memLp_of_bounded (Eventually.of_forall (hstep_bd k)) (hstep_meas k).aestronglyMeasurable 2
  have hY_sum : ∀ n ω, (Y n ω : ℝ) = ∑ k ∈ Finset.range n, step k ω := fun n ω ↦ by
    induction n with
    | zero => simp [Y]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      simp [Y, step, discreteWalk_succ]
  have harrow_int (y : ℤ) (j : ℕ) :
      ∫ ω, (discreteArrow c η U y j ω : ℝ) ∂P = c := by
    let B : Ω₁ × Ω₂ → Bool := fun ω ↦ η j ω y
    have hB_meas : Measurable B := (measurable_pi_apply y).comp (hη_meas j)
    have hB_law : HasLaw B (bernoulliMeasure true false p34) P := by
      refine ⟨hB_meas.aemeasurable, ?_⟩
      have hcomp : B = (fun ζ : ℤ → Bool ↦ ζ y) ∘ (fun w₁ : Ω₁ ↦ w₁ j) ∘ Prod.fst := rfl
      rw [hcomp, ← Measure.map_map (measurable_pi_apply y)
          ((measurable_pi_apply j).comp measurable_fst),
        ← Measure.map_map (measurable_pi_apply j) measurable_fst, measurePreserving_fst.map_eq,
        Measure.infinitePi_map_eval, bernoulliHomMeasure_def, map_eval_bernoulliProdMeasure]
    have hBU : IndepFun B (U (y, j)) P := by
      have hf : Measurable fun f : ℕ → ℤ → Bool ↦ f j y :=
        (measurable_pi_apply y).comp (measurable_pi_apply j)
      have hg : Measurable fun u : ℤ × ℕ → ℝ ↦ u (y, j) := measurable_pi_apply (y, j)
      exact (hUη_indep.symm.comp hf hg)
    have hint :=
      integral_discreteDir_eq hB_meas (hU_meas (y, j)) hB_law (hU_unif (y, j)) hBU hc1 hc2
    have hp_coe : (p34 : ℝ) = 3 / 4 := rfl
    rw [hp_coe] at hint
    change ∫ ω, (discreteDir c (B ω) (U (y, j) ω) : ℝ) ∂P = c
    rw [hint]
    ring
  have hindep_past (j : ℕ) :
      IndepFun
        (fun ω : Ω₁ × Ω₂ ↦ (({m : ℕ | m < j} : Set ℕ).domRestrict ω.1,
          ({p : ℤ × ℕ | p.2 < j} : Set (ℤ × ℕ)).domRestrict ω.2))
        (fun ω : Ω₁ × Ω₂ ↦ (ω.1 j, fun z : ℤ ↦ ω.2 (z, j))) P := by
    let S₁ : Set ℕ := {m | m < j}
    let T₁ : Set ℕ := {j}
    have hST₁ : Disjoint S₁ T₁ := Set.disjoint_singleton_right.mpr (lt_irrefl j)
    have h₁ : IndepFun (fun w₁ : Ω₁ ↦ S₁.domRestrict w₁) (fun w₁ : Ω₁ ↦ w₁ j) Q₁ := by
      have hi := indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ bernoulliHomMeasure ℤ p34) hST₁
      exact hi.comp measurable_id (measurable_pi_apply ⟨j, rfl⟩)
    let S₂ : Set (ℤ × ℕ) := {p | p.2 < j}
    let T₂ : Set (ℤ × ℕ) := {p | p.2 = j}
    have hST₂ : Disjoint S₂ T₂ :=
      Set.disjoint_left.mpr fun p (hp1 : p.2 < j) (hp2 : p.2 = j) ↦ hp1.ne hp2
    have h₂ : IndepFun (fun w₂ : Ω₂ ↦ S₂.domRestrict w₂)
        (fun w₂ : Ω₂ ↦ fun z : ℤ ↦ w₂ (z, j)) Q₂ := by
      have hi := indepFun_domRestrict_infinitePi
        (fun _ : ℤ × ℕ ↦ (volume : Measure unitInterval)) hST₂
      exact hi.comp measurable_id (measurable_pi_iff.mpr fun z ↦ measurable_pi_apply ⟨(z, j), rfl⟩)
    exact indepFun_prod_pair (Set.measurable_restrict S₁) (measurable_pi_apply j)
      (Set.measurable_restrict S₂) (measurable_pi_iff.mpr fun z ↦ measurable_pi_apply (z, j))
      h₁ h₂
  have hstep_int (j : ℕ) : ∫ ω, step j ω ∂P = c := by
    obtain ⟨F, hF_meas, hF_eq⟩ := discreteWalk_factor_of_le c j j le_rfl
    let I : Finset ℤ := Finset.Icc (-(j : ℤ)) (j : ℤ)
    have hdec : step j = fun ω ↦ ∑ y ∈ I,
        ({ω' | Y j ω' = y}.indicator (fun _ ↦ (1 : ℝ)) ω) *
          (discreteArrow c η U y j ω : ℝ) := by
      ext ω
      have hmem : Y j ω ∈ I := Finset.mem_Icc.mpr (abs_le.mp (discreteWalk_abs_le c η U ω j))
      rw [Finset.sum_eq_single (Y j ω)]
      · simp [step]
      · intro y _ hy
        simp [Set.indicator, Ne.symm hy]
      · intro hnot; exact absurd hmem hnot
    have hterm_int (y : ℤ) :
        Integrable (fun ω ↦ ({ω' | Y j ω' = y}.indicator (fun _ ↦ (1 : ℝ)) ω) *
          (discreteArrow c η U y j ω : ℝ)) P := by
      have hm1 : Measurable fun ω ↦ ({ω' | Y j ω' = y}.indicator (fun _ ↦ (1 : ℝ)) ω) :=
        measurable_const.indicator
          ((measurable_discreteWalk c hη_meas hU_meas 0 j) (measurableSet_singleton y))
      have hm2 : Measurable fun ω ↦ (discreteArrow c η U y j ω : ℝ) :=
        (measurable_of_countable (Int.cast : ℤ → ℝ)).comp
          (measurable_discreteArrow c (hη_meas j) (hU_meas (y, j)))
      refine (integrable_const (1 : ℝ)).mono' (hm1.mul hm2).aestronglyMeasurable ?_
      refine Eventually.of_forall fun ω ↦ ?_
      rcases discreteArrow_mem_pair c η U y j ω with h | h <;>
        by_cases hy : Y j ω = y <;> simp [Set.indicator, hy, h]
    rw [hdec, integral_finsetSum I fun y _ ↦ hterm_int y]
    have hterm (y : ℤ) :
        ∫ ω, ({ω' | Y j ω' = y}.indicator (fun _ ↦ (1 : ℝ)) ω) *
            (discreteArrow c η U y j ω : ℝ) ∂P =
          (∫ ω, ({ω' | Y j ω' = y}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P) * c := by
      let φ₁ : ({m : ℕ | m < j} → ℤ → Bool) × ({p : ℤ × ℕ | p.2 < j} → unitInterval) → ℝ :=
        fun s ↦ if F s = y then 1 else 0
      let ψ₁ : (ℤ → Bool) × (ℤ → unitInterval) → ℝ :=
        fun t ↦ (discreteDir c (t.1 y) (t.2 y : ℝ) : ℝ)
      have hφ₁ : Measurable φ₁ :=
        Measurable.ite (hF_meas (measurableSet_singleton y)) measurable_const measurable_const
      have hpair : Measurable fun t : (ℤ → Bool) × (ℤ → unitInterval) ↦ (t.1 y, (t.2 y : ℝ)) :=
        ((measurable_pi_apply y).comp measurable_fst).prodMk
          (measurable_subtype_coe.comp ((measurable_pi_apply y).comp measurable_snd))
      have hψ₁ : Measurable ψ₁ :=
        (measurable_of_countable (Int.cast : ℤ → ℝ)).comp
          ((measurable_discreteDir_uncurry c).comp hpair)
      have hind := (hindep_past j).comp hφ₁ hψ₁
      have heq1 : (fun ω ↦ {ω' | Y j ω' = y}.indicator (fun _ ↦ (1 : ℝ)) ω) =
          φ₁ ∘ fun ω ↦ (({m : ℕ | m < j} : Set ℕ).domRestrict ω.1,
            ({p : ℤ × ℕ | p.2 < j} : Set (ℤ × ℕ)).domRestrict ω.2) := by
        ext ⟨w₁, w₂⟩
        have hF' : discreteWalk c η U 0 j (w₁, w₂) =
            F (({m : ℕ | m < j} : Set ℕ).domRestrict w₁,
              ({p : ℤ × ℕ | p.2 < j} : Set (ℤ × ℕ)).domRestrict w₂) := hF_eq w₁ w₂
        dsimp only [φ₁, Function.comp_apply, Y, Set.indicator, Set.mem_ofPred_eq]
        simp only [hF']
      have heq2 : (fun ω ↦ (discreteArrow c η U y j ω : ℝ)) =
          ψ₁ ∘ fun ω ↦ (ω.1 j, fun z : ℤ ↦ ω.2 (z, j)) := rfl
      rw [← heq1, ← heq2] at hind
      have hm1 : Measurable fun ω ↦ {ω' | Y j ω' = y}.indicator (fun _ ↦ (1 : ℝ)) ω :=
        measurable_const.indicator
          ((measurable_discreteWalk c hη_meas hU_meas 0 j) (measurableSet_singleton y))
      have hm2 : Measurable fun ω ↦ (discreteArrow c η U y j ω : ℝ) :=
        (measurable_of_countable (Int.cast : ℤ → ℝ)).comp
          (measurable_discreteArrow c (hη_meas j) (hU_meas (y, j)))
      rw [hind.integral_fun_mul_eq_mul_integral hm1.aestronglyMeasurable hm2.aestronglyMeasurable,
        harrow_int y j]
    simp_rw [hterm, ← Finset.sum_mul]
    have hsum1 :
        ∑ y ∈ I, (∫ ω, {ω' | Y j ω' = y}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P) =
          ∫ ω, ∑ y ∈ I, {ω' | Y j ω' = y}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
      refine (integral_finsetSum I fun y _ ↦ ?_).symm
      exact (integrable_const (1 : ℝ)).indicator
        ((measurable_discreteWalk c hη_meas hU_meas 0 j) (measurableSet_singleton y))
    have hsum_eq : (fun ω ↦ ∑ y ∈ I, {ω' | Y j ω' = y}.indicator (fun _ ↦ (1 : ℝ)) ω) =
        fun _ ↦ (1 : ℝ) := by
      ext ω
      have hmem : Y j ω ∈ I := Finset.mem_Icc.mpr (abs_le.mp (discreteWalk_abs_le c η U ω j))
      rw [Finset.sum_eq_single (Y j ω)]
      · simp [Set.indicator]
      · intro y _ hy; simp [Set.indicator, Ne.symm hy]
      · intro hnot; exact absurd hmem hnot
    rw [hsum1, hsum_eq, integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul]
  have hcov_zero {i j : ℕ} (hij : i < j) : cov[step i, step j; P] = 0 := by
    rw [covariance_eq_sub (hstep_mem i) (hstep_mem j), hstep_int i, hstep_int j]
    suffices h : ∫ ω, step i ω * step j ω ∂P = c * c by
      change (∫ ω, step i ω * step j ω ∂P) - c * c = 0
      rw [h, sub_self]
    obtain ⟨Fi, hFi_meas, hFi_eq⟩ := discreteWalk_factor_of_le c j i hij.le
    obtain ⟨Fi1, hFi1_meas, hFi1_eq⟩ := discreteWalk_factor_of_le c j (i + 1) hij
    obtain ⟨Fj, hFj_meas, hFj_eq⟩ := discreteWalk_factor_of_le c j j le_rfl
    let I : Finset ℤ := Finset.Icc (-(j : ℤ)) (j : ℤ)
    have hdec : (fun ω ↦ step i ω * step j ω) = fun ω ↦ ∑ y ∈ I,
        (step i ω * {ω' | Y j ω' = y}.indicator (fun _ ↦ (1 : ℝ)) ω) *
          (discreteArrow c η U y j ω : ℝ) := by
      ext ω
      have hmem : Y j ω ∈ I := Finset.mem_Icc.mpr (abs_le.mp (discreteWalk_abs_le c η U ω j))
      rw [Finset.sum_eq_single (Y j ω)]
      · simp [step]
      · intro y _ hy; simp [Set.indicator, Ne.symm hy]
      · intro hnot; exact absurd hmem hnot
    have hterm_int (y : ℤ) :
        Integrable (fun ω ↦ (step i ω * {ω' | Y j ω' = y}.indicator (fun _ ↦ (1 : ℝ)) ω) *
          (discreteArrow c η U y j ω : ℝ)) P := by
      have hm1 : Measurable fun ω ↦
          step i ω * {ω' | Y j ω' = y}.indicator (fun _ ↦ (1 : ℝ)) ω :=
        (hstep_meas i).mul (measurable_const.indicator
          ((measurable_discreteWalk c hη_meas hU_meas 0 j) (measurableSet_singleton y)))
      have hm2 : Measurable fun ω ↦ (discreteArrow c η U y j ω : ℝ) :=
        (measurable_of_countable (Int.cast : ℤ → ℝ)).comp
          (measurable_discreteArrow c (hη_meas j) (hU_meas (y, j)))
      refine (integrable_const (1 : ℝ)).mono' (hm1.mul hm2).aestronglyMeasurable ?_
      refine Eventually.of_forall fun ω ↦ ?_
      have h1 := hstep_bd i ω
      rcases discreteArrow_mem_pair c η U y j ω with h2 | h2 <;>
        by_cases hy : Y j ω = y
      · simp [Set.indicator, hy, h2, abs_le.mpr h1]
      · simp [Set.indicator, hy]
      · simp [Set.indicator, hy, h2, abs_le.mpr h1]
      · simp [Set.indicator, hy]
    rw [hdec, integral_finsetSum I fun y _ ↦ hterm_int y]
    have hterm (y : ℤ) :
        ∫ ω, (step i ω * {ω' | Y j ω' = y}.indicator (fun _ ↦ (1 : ℝ)) ω) *
            (discreteArrow c η U y j ω : ℝ) ∂P =
          (∫ ω, step i ω * {ω' | Y j ω' = y}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P) * c := by
      let φ₁ : ({m : ℕ | m < j} → ℤ → Bool) × ({p : ℤ × ℕ | p.2 < j} → unitInterval) → ℝ :=
        fun s ↦ ((Fi1 s - Fi s : ℤ) : ℝ) * (if Fj s = y then 1 else 0)
      let ψ₁ : (ℤ → Bool) × (ℤ → unitInterval) → ℝ :=
        fun t ↦ (discreteDir c (t.1 y) (t.2 y : ℝ) : ℝ)
      have hφ₁ : Measurable φ₁ :=
        ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp (hFi1_meas.sub hFi_meas)).mul
          (Measurable.ite (hFj_meas (measurableSet_singleton y)) measurable_const measurable_const)
      have hpair : Measurable fun t : (ℤ → Bool) × (ℤ → unitInterval) ↦ (t.1 y, (t.2 y : ℝ)) :=
        ((measurable_pi_apply y).comp measurable_fst).prodMk
          (measurable_subtype_coe.comp ((measurable_pi_apply y).comp measurable_snd))
      have hψ₁ : Measurable ψ₁ :=
        (measurable_of_countable (Int.cast : ℤ → ℝ)).comp
          ((measurable_discreteDir_uncurry c).comp hpair)
      have hind := (hindep_past j).comp hφ₁ hψ₁
      have heq1 : (fun ω ↦ step i ω * {ω' | Y j ω' = y}.indicator (fun _ ↦ (1 : ℝ)) ω) =
          φ₁ ∘ fun ω ↦ (({m : ℕ | m < j} : Set ℕ).domRestrict ω.1,
            ({p : ℤ × ℕ | p.2 < j} : Set (ℤ × ℕ)).domRestrict ω.2) := by
        ext ⟨w₁, w₂⟩
        have hst : step i (w₁, w₂) = ((Y (i + 1) (w₁, w₂) - Y i (w₁, w₂) : ℤ) : ℝ) := by
          simp [step, Y, discreteWalk_succ]
        have hFi' : discreteWalk c η U 0 i (w₁, w₂) =
            Fi (({m : ℕ | m < j} : Set ℕ).domRestrict w₁,
              ({p : ℤ × ℕ | p.2 < j} : Set (ℤ × ℕ)).domRestrict w₂) := hFi_eq w₁ w₂
        have hFi1' : discreteWalk c η U 0 (i + 1) (w₁, w₂) =
            Fi1 (({m : ℕ | m < j} : Set ℕ).domRestrict w₁,
              ({p : ℤ × ℕ | p.2 < j} : Set (ℤ × ℕ)).domRestrict w₂) := hFi1_eq w₁ w₂
        have hFj' : discreteWalk c η U 0 j (w₁, w₂) =
            Fj (({m : ℕ | m < j} : Set ℕ).domRestrict w₁,
              ({p : ℤ × ℕ | p.2 < j} : Set (ℤ × ℕ)).domRestrict w₂) := hFj_eq w₁ w₂
        dsimp only [φ₁, Function.comp_apply, Y, Set.indicator, Set.mem_ofPred_eq] at hst ⊢
        simp only [hst, hFi', hFi1', hFj']
      have heq2 : (fun ω ↦ (discreteArrow c η U y j ω : ℝ)) =
          ψ₁ ∘ fun ω ↦ (ω.1 j, fun z : ℤ ↦ ω.2 (z, j)) := rfl
      rw [← heq1, ← heq2] at hind
      have hm1 : Measurable fun ω ↦
          step i ω * {ω' | Y j ω' = y}.indicator (fun _ ↦ (1 : ℝ)) ω :=
        (hstep_meas i).mul (measurable_const.indicator
          ((measurable_discreteWalk c hη_meas hU_meas 0 j) (measurableSet_singleton y)))
      have hm2 : Measurable fun ω ↦ (discreteArrow c η U y j ω : ℝ) :=
        (measurable_of_countable (Int.cast : ℤ → ℝ)).comp
          (measurable_discreteArrow c (hη_meas j) (hU_meas (y, j)))
      rw [hind.integral_fun_mul_eq_mul_integral hm1.aestronglyMeasurable hm2.aestronglyMeasurable,
        harrow_int y j]
    simp_rw [hterm, ← Finset.sum_mul]
    have hsum1 :
        ∑ y ∈ I, (∫ ω, step i ω * {ω' | Y j ω' = y}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P) =
          ∫ ω, ∑ y ∈ I, step i ω * {ω' | Y j ω' = y}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
      refine (integral_finsetSum I fun y _ ↦ ?_).symm
      exact (integrable_const (1 : ℝ)).mono'
        (((hstep_meas i).mul (measurable_const.indicator ((measurable_discreteWalk c
          hη_meas hU_meas 0 j) (measurableSet_singleton y)))).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by
          by_cases hy : Y j ω = y
          · simp [Set.indicator, hy, abs_le.mpr (hstep_bd i ω)]
          · simp [Set.indicator, hy])
    have hsum_eq : (fun ω ↦ ∑ y ∈ I, step i ω * {ω' | Y j ω' = y}.indicator (fun _ ↦ (1 : ℝ)) ω) =
        step i := by
      ext ω
      have hmem : Y j ω ∈ I := Finset.mem_Icc.mpr (abs_le.mp (discreteWalk_abs_le c η U ω j))
      rw [Finset.sum_eq_single (Y j ω)]
      · simp [Set.indicator]
      · intro y _ hy; simp [Set.indicator, Ne.symm hy]
      · intro hnot; exact absurd hmem hnot
    rw [hsum1, hsum_eq, hstep_int i, mul_comm]
  have hcov_ne {i j : ℕ} (hne : i ≠ j) : cov[step i, step j; P] = 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcov_zero hlt
    · rw [covariance_comm]
      exact hcov_zero hgt
  refine tendstoInMeasure_of_variance_bound (C := 1) (fun n _ ↦ ?_) (fun n hn ↦ ?_)
    (fun n hn ↦ ?_)
  · have hmem : MemLp (fun ω ↦ (Y n ω : ℝ)) 2 P := by
      have heq : (fun ω ↦ (Y n ω : ℝ)) = ∑ k ∈ Finset.range n, step k := by
        ext ω; rw [Finset.sum_apply, hY_sum n ω]
      rw [heq]
      exact memLp_finsetSum' _ fun k _ ↦ hstep_mem k
    have heq2 : (fun ω ↦ (Y n ω : ℝ) / n) = fun ω ↦ (n : ℝ)⁻¹ * (Y n ω : ℝ) := by
      ext ω; rw [div_eq_mul_inv, mul_comm]
    rw [heq2]
    exact hmem.const_mul ((n : ℝ)⁻¹)
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have heq : (fun ω ↦ (Y n ω : ℝ) / n) = fun ω ↦ (∑ k ∈ Finset.range n, step k ω) / (n : ℝ) := by
      ext ω; rw [hY_sum n ω]
    rw [heq, integral_div, integral_finsetSum _ fun k _ ↦ (hstep_mem k).integrable one_le_two]
    simp_rw [hstep_int, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ hn_pos.ne']
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hvar_sum : Var[fun ω ↦ (Y n ω : ℝ); P] ≤ (n : ℝ) := by
      have heq : (fun ω ↦ (Y n ω : ℝ)) = fun ω ↦ ∑ k ∈ Finset.range n, step k ω := by
        ext ω; exact hY_sum n ω
      rw [heq, variance_fun_sum' fun k _ ↦ hstep_mem k]
      have hdiag (k : ℕ) :
          ∑ j ∈ Finset.range n, cov[step k, step j; P] =
            if k ∈ Finset.range n then Var[step k; P] else 0 := by
        split_ifs with hk
        · rw [Finset.sum_eq_single k (fun j _ hjk ↦ hcov_ne hjk.symm) (fun h ↦ absurd hk h),
            covariance_self (hstep_meas k).aemeasurable]
        · exact Finset.sum_eq_zero fun j hj ↦ hcov_ne fun h ↦ hk (h ▸ hj)
      have hterm_le (k : ℕ) : Var[step k; P] ≤ 1 := by
        have hbd := variance_le_sq_of_bounded (μ := P) (Eventually.of_forall (hstep_bd k))
          (hstep_meas k).aemeasurable
        norm_num at hbd
        exact hbd
      calc
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, cov[step i, step j; P]
            = ∑ i ∈ Finset.range n, Var[step i; P] := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              simp [hdiag i, hi]
        _ ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = (n : ℝ) := by simp
    have heq2 : (fun ω ↦ (Y n ω : ℝ) / n) = fun ω ↦ (n : ℝ)⁻¹ * (Y n ω : ℝ) := by
      ext ω; rw [div_eq_mul_inv, mul_comm]
    rw [heq2, variance_const_mul]
    calc
      ((n : ℝ)⁻¹) ^ 2 * Var[fun ω ↦ (Y n ω : ℝ); P]
          ≤ ((n : ℝ)⁻¹) ^ 2 * (n : ℝ) := mul_le_mul_of_nonneg_left hvar_sum (sq_nonneg _)
      _ = 1 / (n : ℝ) := by field_simp [hn_pos.ne']

/-- **Discrete-time joint non-vacuity witness**: there exists a dynamic (non-constant in time),
space-time stationary, time-reversible discrete-time Boolean spin environment with i.i.d. uniform
coin flips `(U_{x,n})` and `ε = 1/4` satisfying every hypothesis of `discrete_antisymmetry` with
nonzero asymptotic speeds `v(1/4) = 1/4` and `v(-1/4) = -1/4`. -/
theorem exists_discrete_antisymmetry_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (η : ℕ → Ω → ℤ → Bool) (U : ℤ × ℕ → Ω → ℝ) (ε v₁ v₂ : ℝ),
      IsProbabilityMeasure P ∧
      (∀ n, Measurable (η n)) ∧ (∀ p, Measurable (U p)) ∧
      IsStationaryDiscreteEnv P η ∧ IsReversibleDiscreteEnv P η ∧
      (∀ p, pdf.IsUniform (U p) (Set.Icc (0 : ℝ) 1) P) ∧ iIndepFun U P ∧
      IndepFun (fun ω p ↦ U p ω) (fun ω n ↦ η n ω) P ∧
      TendstoInMeasure P (fun n ω ↦ (discreteWalk ε η U 0 n ω : ℝ) / n) atTop (fun _ ↦ v₁) ∧
      TendstoInMeasure P (fun n ω ↦ (discreteWalk (-ε) η U 0 n ω : ℝ) / n) atTop (fun _ ↦ v₂) ∧
      v₁ ≠ 0 ∧ v₂ = -v₁ ∧
      P {ω | η 0 ω 0 ≠ η 1 ω 0} ≠ 0 := by
  let p34 : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let Ω₁ := ℕ → ℤ → Bool
  let Ω₂ := ℤ × ℕ → unitInterval
  let Q₁ : Measure Ω₁ := Measure.infinitePi fun _ : ℕ ↦ bernoulliHomMeasure ℤ p34
  let Q₂ : Measure Ω₂ := Measure.infinitePi fun _ : ℤ × ℕ ↦ (volume : Measure unitInterval)
  let P : Measure (Ω₁ × Ω₂) := Q₁.prod Q₂
  let η : ℕ → (Ω₁ × Ω₂) → ℤ → Bool := fun n ω ↦ ω.1 n
  let U : ℤ × ℕ → (Ω₁ × Ω₂) → ℝ := fun p ω ↦ (ω.2 p : ℝ)
  have hη_meas : ∀ n, Measurable (η n) := fun n ↦ (measurable_pi_apply n).comp measurable_fst
  have hU_meas : ∀ p, Measurable (U p) := fun p ↦
    measurable_subtype_coe.comp ((measurable_pi_apply p).comp measurable_snd)
  have hη_stat : IsStationaryDiscreteEnv P η := by
    intro t x
    have hmL : Measurable fun ω : Ω₁ × Ω₂ ↦ discreteEnvShift t x (fun s ↦ η s ω) :=
      (measurable_discreteEnvShift t x).comp (measurable_pi_iff.mpr hη_meas)
    have hmR : Measurable fun ω : Ω₁ × Ω₂ ↦ fun s ↦ η s ω := measurable_pi_iff.mpr hη_meas
    refine ⟨hmL.aemeasurable, hmR.aemeasurable, ?_⟩
    have hcompL : (fun ω : Ω₁ × Ω₂ ↦ discreteEnvShift t x (fun s ↦ η s ω)) =
        (fun w₁ : Ω₁ ↦ discreteEnvShift t x w₁) ∘ Prod.fst := rfl
    have hcompR : (fun ω : Ω₁ × Ω₂ ↦ fun s ↦ η s ω) = id ∘ Prod.fst := rfl
    rw [hcompL, hcompR, ← Measure.map_map (measurable_discreteEnvShift t x) measurable_fst,
      ← Measure.map_map measurable_id measurable_fst, measurePreserving_fst.map_eq, Measure.map_id]
    have h1 : Measurable fun (ζ : ℕ → ℤ → Bool) s ↦ shiftConfig x (ζ s) :=
      measurable_pi_iff.mpr fun s ↦ (measurable_shiftConfig x).comp (measurable_pi_apply s)
    have h2 : Measurable fun (ω : Ω₁) s ↦ ω (t + s) :=
      measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (t + s)
    have hdec : discreteEnvShift t x =
        (fun (ζ : ℕ → ℤ → Bool) s ↦ shiftConfig x (ζ s)) ∘ (fun ω s ↦ ω (t + s)) := rfl
    rw [hdec, ← Measure.map_map h1 h2,
      Measure.map_infinitePi_infinitePi_of_inj (add_right_injective t)]
    have hi := (iIndepFun_eval_infinitePi (fun _ : ℕ ↦ bernoulliHomMeasure ℤ p34)).comp
      (fun _ ↦ shiftConfig x) (fun _ ↦ measurable_shiftConfig x)
    have hm_shift := hi.map_fun_eq_infinitePi_map
      (fun s ↦ (measurable_shiftConfig x).comp (measurable_pi_apply s))
    dsimp only [Q₁]
    rw [show (fun (ζ : ℕ → ℤ → Bool) s ↦ shiftConfig x (ζ s)) =
          fun ζ s ↦ (shiftConfig x ∘ fun w : ℕ → ℤ → Bool ↦ w s) ζ from rfl, hm_shift]
    congr 1
    funext s
    rw [← Measure.map_map (measurable_shiftConfig x) (measurable_pi_apply s),
      Measure.infinitePi_map_eval, map_shiftConfig_bernoulliHomMeasure x p34]
  have hη_rev : IsReversibleDiscreteEnv P η := by
    intro N _
    have hmL : Measurable fun ω : Ω₁ × Ω₂ ↦ discreteEnvRev N (fun s ↦ η s ω) :=
      (measurable_discreteEnvRev N).comp (measurable_pi_iff.mpr hη_meas)
    have hmR : Measurable fun ω : Ω₁ × Ω₂ ↦ discreteEnvRestrict N (fun s ↦ η s ω) :=
      (measurable_discreteEnvRestrict N).comp (measurable_pi_iff.mpr hη_meas)
    refine ⟨hmL.aemeasurable, hmR.aemeasurable, ?_⟩
    let eL : Set.Icc (0 : ℕ) N → ℕ := fun t ↦ N - t.1
    let eR : Set.Icc (0 : ℕ) N → ℕ := fun t ↦ t.1
    have heL : Function.Injective eL := fun a b h ↦ by
      have ha : a.1 ≤ N := a.2.2
      have hb : b.1 ≤ N := b.2.2
      dsimp only [eL] at h
      exact Subtype.ext (by omega)
    have heR : Function.Injective eR := fun a b h ↦ Subtype.ext h
    have hcompL : (fun ω : Ω₁ × Ω₂ ↦ discreteEnvRev N (fun s ↦ η s ω)) =
        (fun w₁ : Ω₁ ↦ fun t ↦ w₁ (eL t)) ∘ Prod.fst := rfl
    have hcompR : (fun ω : Ω₁ × Ω₂ ↦ discreteEnvRestrict N (fun s ↦ η s ω)) =
        (fun w₁ : Ω₁ ↦ fun t ↦ w₁ (eR t)) ∘ Prod.fst := rfl
    rw [hcompL, hcompR,
      ← Measure.map_map (measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (eL t)) measurable_fst,
      ← Measure.map_map (measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (eR t)) measurable_fst,
      measurePreserving_fst.map_eq, Measure.map_infinitePi_infinitePi_of_inj heL,
      Measure.map_infinitePi_infinitePi_of_inj heR]
  have hU_unif : ∀ p, pdf.IsUniform (U p) (Set.Icc (0 : ℝ) 1) P := by
    intro p
    refine ⟨(hU_meas p).aemeasurable, ?_⟩
    have hcomp : U p = ((↑) : unitInterval → ℝ) ∘ (fun u : Ω₂ ↦ u p) ∘ Prod.snd := rfl
    rw [hcomp,
      ← Measure.map_map measurable_subtype_coe ((measurable_pi_apply p).comp measurable_snd),
      ← Measure.map_map (measurable_pi_apply p) measurable_snd, measurePreserving_snd.map_eq]
    have hcomp2 : (fun u : Ω₂ ↦ (u p : ℝ)) = ((↑) : unitInterval → ℝ) ∘ fun u : Ω₂ ↦ u p := rfl
    have hmp := (isUniform_unitInterval_infinitePi (ι := ℤ × ℕ) p).map_eq
    rw [hcomp2, ← Measure.map_map measurable_subtype_coe (measurable_pi_apply p)] at hmp
    exact hmp
  have hU_indep : iIndepFun U P := by
    have hm : ∀ p, Measurable (U p) := hU_meas
    have hi : iIndepFun (fun p (u : Ω₂) ↦ (u p : ℝ)) Q₂ :=
      iIndepFun_infinitePi fun _ ↦ measurable_subtype_coe
    have hin : ∀ p, Measurable fun u : Ω₂ ↦ (u p : ℝ) := fun p ↦
      measurable_subtype_coe.comp (measurable_pi_apply p)
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
    have hcomp : (fun ω p ↦ U p ω) = (fun (u : Ω₂) p ↦ (u p : ℝ)) ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_iff.mpr hin) measurable_snd,
      measurePreserving_snd.map_eq, (iIndepFun_iff_map_fun_eq_infinitePi_map hin).mp hi]
    congr 1
    funext p
    have hp_eq : U p = (fun u : Ω₂ ↦ (u p : ℝ)) ∘ Prod.snd := rfl
    rw [hp_eq, ← Measure.map_map (hin p) measurable_snd, measurePreserving_snd.map_eq]
  have hUη_indep : IndepFun (fun ω p ↦ U p ω) (fun ω n ↦ η n ω) P :=
    (indepFun_prod (measurable_id : Measurable (id : Ω₁ → Ω₁))
      (measurable_pi_iff.mpr fun p ↦ measurable_subtype_coe.comp (measurable_pi_apply p))).symm
  have hv₁ := tendstoInMeasure_discreteWalk_witness (1 / 4) (by norm_num) (by norm_num)
  have hv₂ := tendstoInMeasure_discreteWalk_witness (-(1 / 4)) (by norm_num) (by norm_num)
  have hdyn : P {ω | η 0 ω 0 ≠ η 1 ω 0} ≠ 0 := by
    have hind : IndepFun (fun ω : Ω₁ × Ω₂ ↦ η 0 ω 0) (fun ω : Ω₁ × Ω₂ ↦ η 1 ω 0) P := by
      have hi : IndepFun (fun w₁ : Ω₁ ↦ w₁ 0) (fun w₁ : Ω₁ ↦ w₁ 1) Q₁ :=
        iIndepFun.indepFun (iIndepFun_eval_infinitePi (fun _ : ℕ ↦ bernoulliHomMeasure ℤ p34))
          (by decide : (0 : ℕ) ≠ 1)
      have hi' : IndepFun (fun w₁ : Ω₁ ↦ w₁ 0 0) (fun w₁ : Ω₁ ↦ w₁ 1 0) Q₁ :=
        hi.comp (measurable_pi_apply (0 : ℤ)) (measurable_pi_apply (0 : ℤ))
      have hpair := indepFun_prod_pair
        ((measurable_pi_apply (0 : ℤ)).comp (measurable_pi_apply (0 : ℕ)))
        ((measurable_pi_apply (0 : ℤ)).comp (measurable_pi_apply (1 : ℕ)))
        measurable_const measurable_const hi'
        (indepFun_const_left (μ := Q₂) () (fun _ : Ω₂ ↦ ()))
      exact hpair.comp measurable_fst measurable_fst
    let E0 : Set (Ω₁ × Ω₂) := (fun ω ↦ η 0 ω 0) ⁻¹' {true}
    let E1 : Set (Ω₁ × Ω₂) := (fun ω ↦ η 1 ω 0) ⁻¹' {false}
    have hsub : E0 ∩ E1 ⊆ {ω | η 0 ω 0 ≠ η 1 ω 0} := by
      rintro ω ⟨h0, h1⟩ heq
      dsimp only [E0, E1] at h0 h1
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at h0 h1
      rw [h0, h1] at heq
      exact Bool.false_ne_true heq.symm
    have hpos0 : 0 < P E0 := by
      have hpre : E0 = Prod.fst ⁻¹' ((fun w : Ω₁ ↦ w 0) ⁻¹' {ζ : ℤ → Bool | ζ 0 = true}) := rfl
      have hset : MeasurableSet {ζ : ℤ → Bool | ζ 0 = true} :=
        (measurableSet_singleton true).preimage (measurable_pi_apply 0)
      rw [hpre, ← Measure.map_apply measurable_fst ((measurable_pi_apply 0) hset),
        measurePreserving_fst.map_eq, ← Measure.map_apply (measurable_pi_apply 0) hset,
        Measure.infinitePi_map_eval, bernoulliHomMeasure_def, bernoulliProdMeasure_eval_true]
      rw [← ENNReal.coe_zero, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
      norm_num [p34]
    have hpos1 : 0 < P E1 := by
      have hpre : E1 = Prod.fst ⁻¹' ((fun w : Ω₁ ↦ w 1) ⁻¹' {ζ : ℤ → Bool | ζ 0 = false}) := rfl
      have hset : MeasurableSet {ζ : ℤ → Bool | ζ 0 = false} :=
        (measurableSet_singleton false).preimage (measurable_pi_apply 0)
      rw [hpre, ← Measure.map_apply measurable_fst ((measurable_pi_apply 1) hset),
        measurePreserving_fst.map_eq, ← Measure.map_apply (measurable_pi_apply 1) hset,
        Measure.infinitePi_map_eval, bernoulliHomMeasure_def, bernoulliProdMeasure_eval_false]
      rw [← ENNReal.coe_zero, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
      norm_num [p34, unitInterval.coe_symm_eq]
    have hinter := hind.measure_inter_preimage_eq_mul {true} {false}
      (measurableSet_singleton true) (measurableSet_singleton false)
    have hpos : 0 < P (E0 ∩ E1) := by
      change 0 < P ((fun ω ↦ η 0 ω 0) ⁻¹' {true} ∩ (fun ω ↦ η 1 ω 0) ⁻¹' {false})
      rw [hinter]
      exact ENNReal.mul_pos hpos0.ne' hpos1.ne'
    exact (lt_of_lt_of_le hpos (measure_mono hsub)).ne'
  refine ⟨Ω₁ × Ω₂, inferInstance, P, η, U, 1 / 4, 1 / 4, -(1 / 4), inferInstance, hη_meas,
    hU_meas, hη_stat, hη_rev, hU_unif, hU_indep, hUη_indep, hv₁, hv₂, by norm_num, rfl, hdyn⟩

end DiscreteAntisymmetryWitness

end Papers.arxiv_2210_10427
