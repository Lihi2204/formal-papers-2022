module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonin Della Noce, Paul-Henry Cournède,
   "Analysis of the dynamics induced by a competition index in a heterogeneous population of
   plants: from an individual-based model to a macroscopic model", arXiv:2207.01748,
   https://arxiv.org/abs/2207.01748. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_2207_01748.Basic
public import Papers.arxiv_2207_01748.FinitePopulation
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Logarithmic-Coordinate Mean-Field Fixed-Point Operator and A Priori Bounds

Formalization of the logarithmic-coordinate reformulation, weighted Banach space
`𝒮ℒ_{t₀, δt}`, contraction mapping `Φ` (`meanFieldPhi`), local Picard–Lindelöf
existence (`exists_local_logMeanFieldSol`), moment propagation and Grönwall growth bound
(`logMeanFieldSol_moment_and_growth`, Eq. (31)), and uniqueness on `[0, T]`
(`logMeanFieldSol_unique_on_Icc`) from Section 3.2 of Della Noce and Cournède
(`arXiv:2207.01748`).
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2207_01748

noncomputable section

/-- Phase-space point `(s, x, S, γ)` or `(r, x, S, γ)` in `ℝ × ℝ² × ℝ × ℝ`. -/
@[nolint defsWithUnderscore]
abbrev WPoint := ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ

/-- Borel measure on `WPoint`. -/
@[nolint defsWithUnderscore]
abbrev WMeas := Measure WPoint

/-- Continuous clamping retraction onto `ThetaSet sₘ Rₘ γₘ`. -/
@[nolint defsWithUnderscore]
def retractTheta (sₘ Rₘ γₘ : ℝ) (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hγₘ : 0 < γₘ)
    (θ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) : ThetaSet sₘ Rₘ γₘ :=
  ⟨(θ.1, max sₘ (min (sₘ * Real.exp Rₘ) θ.2.1), max 0 (min γₘ θ.2.2)), by
    have hS : sₘ ≤ sₘ * Real.exp Rₘ := by nlinarith [Real.one_le_exp hRₘ.le]
    simp only [mem_thetaSet_iff]
    exact ⟨⟨le_max_left _ _, max_le hS (min_le_left _ _)⟩,
      ⟨le_max_left _ _, max_le hγₘ.le (min_le_left _ _)⟩⟩⟩

lemma continuous_retractTheta {sₘ Rₘ γₘ : ℝ} (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hγₘ : 0 < γₘ) :
    Continuous (retractTheta sₘ Rₘ γₘ hsₘ hRₘ hγₘ) := Continuous.subtype_mk (by fun_prop) _

lemma retractTheta_of_mem {sₘ Rₘ γₘ : ℝ} (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hγₘ : 0 < γₘ)
    {θ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ} (hθ : θ ∈ ThetaSet sₘ Rₘ γₘ) :
    retractTheta sₘ Rₘ γₘ hsₘ hRₘ hγₘ θ = ⟨θ, hθ⟩ := by
  ext
  · rfl
  · simp only [mem_thetaSet_iff] at hθ
    simp [retractTheta, min_eq_right hθ.1.2, max_eq_right hθ.1.1]
  · simp only [mem_thetaSet_iff] at hθ
    simp [retractTheta, min_eq_right hθ.2.2, max_eq_right hθ.2.1]

/-- Initial logarithmic-size distribution `ν₀ = (log(s / sₘ), θ)# μ₀` (`schneider_article.tex`,
line 563). -/
@[expose, nolint defsWithUnderscore]
def logInitialMeasure (sₘ : ℝ)
    (μ₀ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)) :
    Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) :=
  Measure.map (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ (Real.log (z.1 / sₘ), z.2)) μ₀

lemma logInitialMeasure_def (sₘ : ℝ)
    (μ₀ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)) :
    logInitialMeasure sₘ μ₀ =
      Measure.map (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ (Real.log (z.1 / sₘ), z.2)) μ₀ :=
  rfl

lemma measurable_logCoords (sₘ : ℝ) :
    Measurable (fun z : WPoint ↦ (Real.log (z.1 / sₘ), z.2)) :=
  (Real.measurable_log.comp (measurable_fst.div_const sₘ)).prodMk measurable_snd

@[expose] instance isProbabilityMeasure_logInitialMeasure (sₘ : ℝ)
    (μ₀ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)) :
    IsProbabilityMeasure (logInitialMeasure sₘ μ₀) :=
  ⟨by rw [logInitialMeasure, Measure.map_apply (measurable_logCoords sₘ) MeasurableSet.univ]; simp⟩

lemma logInitialMeasure_sq_integrable (sₘ : ℝ) {μ₀ : ProbabilityMeasure WPoint}
    (hμ₀_int : Integrable (fun z : WPoint ↦ (Real.log (z.1 / sₘ)) ^ 2) μ₀) :
    Integrable (fun w : WPoint ↦ w.1 ^ 2) (logInitialMeasure sₘ μ₀) := by
  rw [logInitialMeasure,
    integrable_map_measure (by fun_prop) (measurable_logCoords sₘ).aemeasurable]
  exact hμ₀_int

/-- First weighted moment `R₁(ν) = ∫ (1 + |r|) dν` (`schneider_article.tex`, line 649). -/
@[expose, nolint defsWithUnderscore]
def weightedMoment1 (ν : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)) : ℝ :=
  ∫ w, (1 + |w.1|) ∂ν

/-- Second weighted moment `R₂(ν) = ∫ (1 + |r|)² dν` (`schneider_article.tex`, line 649). -/
@[expose, nolint defsWithUnderscore]
def weightedMoment2 (ν : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)) : ℝ :=
  ∫ w, (1 + |w.1|) ^ 2 ∂ν

lemma weightedMoment1_def (ν : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)) :
    weightedMoment1 ν = ∫ w, (1 + |w.1|) ∂ν :=
  rfl

lemma weightedMoment2_def (ν : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)) :
    weightedMoment2 ν = ∫ w, (1 + |w.1|) ^ 2 ∂ν :=
  rfl

lemma integrable_weightedMoment2_of_sq {ν : WMeas} [IsProbabilityMeasure ν]
    (hsq : Integrable (fun w ↦ w.1 ^ 2) ν) : Integrable (fun w ↦ (1 + |w.1|) ^ 2) ν := by
  refine ((integrable_const 2).add (hsq.const_mul 2)).mono' (by fun_prop)
    (Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
  have h1 : (1 + |w.1|) ^ 2 ≤ 2 * (1 ^ 2 + |w.1| ^ 2) := add_sq_le
  rw [sq_abs, one_pow] at h1; linarith

lemma integrable_weightedMoment1_of_sq {ν : WMeas} [IsProbabilityMeasure ν]
    (hsq : Integrable (fun w ↦ w.1 ^ 2) ν) : Integrable (fun w ↦ 1 + |w.1|) ν := by
  refine (integrable_weightedMoment2_of_sq hsq).mono' (by fun_prop)
    (Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]; nlinarith [abs_nonneg w.1]

lemma weightedMoment1_nonneg (ν : WMeas) : 0 ≤ weightedMoment1 ν :=
  integral_nonneg fun _ ↦ by positivity

lemma weightedMoment2_nonneg (ν : WMeas) : 0 ≤ weightedMoment2 ν :=
  integral_nonneg fun _ ↦ sq_nonneg _

private lemma abs_logCompetitionPotential_le {Rₘ : ℝ} (σᵣ σₓ : ℝ) (hRₘ : 0 < Rₘ) (r r' d : ℝ) :
    |logCompetitionPotential Rₘ σᵣ σₓ r r' d| ≤ |r'| / Rₘ := by
  rw [logCompetitionPotential_def]
  let den : ℝ := 2 * Rₘ * (1 + d ^ 2 / σₓ ^ 2)
  have hden : 2 * Rₘ ≤ den := by dsimp [den]; nlinarith [show 0 ≤ d ^ 2 / σₓ ^ 2 by positivity]
  have hden_pos : 0 < den := by linarith
  change |(r' / den) * (1 + Real.tanh ((r' - r) / σᵣ))| ≤ |r'| / Rₘ
  rw [abs_mul, abs_div, abs_of_pos hden_pos, abs_of_nonneg (one_add_tanh_nonneg _)]
  calc (|r'| / den) * (1 + Real.tanh ((r' - r) / σᵣ))
      ≤ (|r'| / (2 * Rₘ)) * 2 :=
        mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden)
          (one_add_tanh_le_two _) (one_add_tanh_nonneg _) (by positivity)
    _ = |r'| / Rₘ := by field_simp [hRₘ.ne']

private lemma logCompetitionPotential_lipschitz_global {Rₘ σᵣ : ℝ} (σₓ : ℝ)
    (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (r₁ r₂ r₁' r₂' d : ℝ) :
    |logCompetitionPotential Rₘ σᵣ σₓ r₁ r₁' d - logCompetitionPotential Rₘ σᵣ σₓ r₂ r₂' d| ≤
      |r₁' - r₂'| / Rₘ + (|r₂'| / (2 * Rₘ * σᵣ)) * (|r₁ - r₂| + |r₁' - r₂'|) := by
  let den : ℝ := 2 * Rₘ * (1 + d ^ 2 / σₓ ^ 2)
  have hden : 2 * Rₘ ≤ den := by dsimp [den]; nlinarith [show 0 ≤ d ^ 2 / σₓ ^ 2 by positivity]
  have hden_pos : 0 < den := by linarith
  rw [logCompetitionPotential_def, logCompetitionPotential_def]
  have hsplit : (r₁' / den) * (1 + Real.tanh ((r₁' - r₁) / σᵣ)) -
      (r₂' / den) * (1 + Real.tanh ((r₂' - r₂) / σᵣ)) =
      ((r₁' - r₂') / den) * (1 + Real.tanh ((r₁' - r₁) / σᵣ)) +
      (r₂' / den) * (Real.tanh ((r₁' - r₁) / σᵣ) - Real.tanh ((r₂' - r₂) / σᵣ)) := by ring
  change |(r₁' / den) * (1 + Real.tanh ((r₁' - r₁) / σᵣ)) -
      (r₂' / den) * (1 + Real.tanh ((r₂' - r₂) / σᵣ))| ≤ _
  rw [hsplit]
  have htan1 : |1 + Real.tanh ((r₁' - r₁) / σᵣ)| ≤ 2 := by
    rw [abs_of_nonneg (one_add_tanh_nonneg _)]; exact one_add_tanh_le_two _
  have htan2 : |Real.tanh ((r₁' - r₁) / σᵣ) - Real.tanh ((r₂' - r₂) / σᵣ)| ≤
      (|r₁ - r₂| + |r₁' - r₂'|) / σᵣ := by
    calc _ ≤ |(r₁' - r₁) / σᵣ - (r₂' - r₂) / σᵣ| := abs_tanh_sub_tanh_le _ _
      _ = |(r₁' - r₂') - (r₁ - r₂)| / σᵣ := by rw [← sub_div, abs_div, abs_of_pos hσᵣ]; ring_nf
      _ ≤ (|r₁ - r₂| + |r₁' - r₂'|) / σᵣ := by gcongr; linarith [abs_sub (r₁' - r₂') (r₁ - r₂)]
  have hterm1 : |((r₁' - r₂') / den) * (1 + Real.tanh ((r₁' - r₁) / σᵣ))| ≤ |r₁' - r₂'| / Rₘ := by
    rw [abs_mul, abs_div, abs_of_pos hden_pos]
    calc _ ≤ (|r₁' - r₂'| / (2 * Rₘ)) * 2 := by gcongr
      _ = |r₁' - r₂'| / Rₘ := by field_simp [hRₘ.ne']
  have hterm2 : |(r₂' / den) * (Real.tanh ((r₁' - r₁) / σᵣ) - Real.tanh ((r₂' - r₂) / σᵣ))| ≤
      (|r₂'| / (2 * Rₘ * σᵣ)) * (|r₁ - r₂| + |r₁' - r₂'|) := by
    rw [abs_mul, abs_div, abs_of_pos hden_pos]
    calc _ ≤ (|r₂'| / (2 * Rₘ)) * ((|r₁ - r₂| + |r₁' - r₂'|) / σᵣ) := by gcongr
      _ = (|r₂'| / (2 * Rₘ * σᵣ)) * (|r₁ - r₂| + |r₁' - r₂'|) := by ring
  exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)

/-- Domain `[t₀ - δt, t₀ + δt] × ℝ × Θ` for the local contraction (`schneider_article.tex`,
§3.2). -/
@[nolint defsWithUnderscore]
abbrev WeightedDomain (t₀ δt sₘ Rₘ γₘ : ℝ) : Type :=
  Icc (t₀ - δt) (t₀ + δt) × ℝ × ThetaSet sₘ Rₘ γₘ

/-- Weighted Banach space `𝒮ℒ_{t₀,δt}` (`r^* = 1`) represented isometrically as
`BoundedContinuousFunction (WeightedDomain t₀ δt sₘ Rₘ γₘ) ℝ`. -/
@[nolint defsWithUnderscore]
abbrev SLSpace (t₀ δt sₘ Rₘ γₘ : ℝ) : Type :=
  BoundedContinuousFunction (WeightedDomain t₀ δt sₘ Rₘ γₘ) ℝ

/-- Evaluation `(1 + |r|) f(t, r, θ)` of `f ∈ SLSpace`. -/
@[nolint defsWithUnderscore]
def slEval {t₀ δt sₘ Rₘ γₘ : ℝ} (f : SLSpace t₀ δt sₘ Rₘ γₘ)
    (p : WeightedDomain t₀ δt sₘ Rₘ γₘ) : ℝ := (1 + |p.2.1|) * f p

private lemma abs_slEval_le {t₀ δt sₘ Rₘ γₘ : ℝ} (f : SLSpace t₀ δt sₘ Rₘ γₘ)
    (p : WeightedDomain t₀ δt sₘ Rₘ γₘ) : |slEval f p| ≤ ‖f‖ * (1 + |p.2.1|) := by
  rw [slEval, abs_mul, abs_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm p) (by positivity)

/-- Constant extension of `slEval f` in time outside `[t₀ - δt, t₀ + δt]`. -/
@[nolint defsWithUnderscore]
def slExtend {t₀ δt sₘ Rₘ γₘ : ℝ} (hδt : 0 < δt) (f : SLSpace t₀ δt sₘ Rₘ γₘ)
    (t r : ℝ) (θ : ThetaSet sₘ Rₘ γₘ) : ℝ :=
  slEval f (⟨max (t₀ - δt) (min (t₀ + δt) t),
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩, r, θ)

private lemma slExtend_of_mem {t₀ δt sₘ Rₘ γₘ : ℝ} (hδt : 0 < δt) (f : SLSpace t₀ δt sₘ Rₘ γₘ)
    {t : ℝ} (ht : t ∈ Icc (t₀ - δt) (t₀ + δt)) (r : ℝ) (θ : ThetaSet sₘ Rₘ γₘ) :
    slExtend hδt f t r θ = slEval f (⟨t, ht⟩, r, θ) := by
  simp [slExtend, min_eq_right ht.2, max_eq_right ht.1]

private lemma continuous_slExtend {t₀ δt sₘ Rₘ γₘ : ℝ} (hδt : 0 < δt)
    (f : SLSpace t₀ δt sₘ Rₘ γₘ) :
    Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦ slExtend hδt f p.1 p.2.1 p.2.2) :=
  ((by fun_prop : Continuous (fun p : WeightedDomain t₀ δt sₘ Rₘ γₘ ↦ 1 + |p.2.1|)).mul
    f.continuous).comp ((Continuous.subtype_mk (by fun_prop) _).prodMk (by fun_prop))

private lemma abs_slExtend_le {t₀ δt sₘ Rₘ γₘ : ℝ} (hδt : 0 < δt) (f : SLSpace t₀ δt sₘ Rₘ γₘ)
    (t r : ℝ) (θ : ThetaSet sₘ Rₘ γₘ) : |slExtend hδt f t r θ| ≤ ‖f‖ * (1 + |r|) :=
  abs_slEval_le f _

private lemma abs_slExtend_sub_le {t₀ δt sₘ Rₘ γₘ : ℝ} (hδt : 0 < δt)
    (f₁ f₂ : SLSpace t₀ δt sₘ Rₘ γₘ) (t r : ℝ) (θ : ThetaSet sₘ Rₘ γₘ) :
    |slExtend hδt f₁ t r θ - slExtend hδt f₂ t r θ| ≤ ‖f₁ - f₂‖ * (1 + |r|) := by
  have h : slExtend hδt f₁ t r θ - slExtend hδt f₂ t r θ = slExtend hδt (f₁ - f₂) t r θ := by
    simp [slExtend, slEval, mul_sub]
  rw [h]; exact abs_slExtend_le hδt (f₁ - f₂) t r θ

/-- Optional box clamping `[0, Rₘ]` (`clamp = false` is the unclamped Theorem 1 equation). -/
@[expose, nolint defsWithUnderscore]
def clampBoxVal (clamp : Bool) (Rₘ r : ℝ) : ℝ := if clamp then max 0 (min Rₘ r) else r

lemma clampBoxVal_def (clamp : Bool) (Rₘ r : ℝ) :
    clampBoxVal clamp Rₘ r = if clamp then max 0 (min Rₘ r) else r :=
  rfl

private lemma abs_clampBoxVal_le (clamp : Bool) {Rₘ : ℝ} (hRₘ : 0 < Rₘ) (r : ℝ) :
    |clampBoxVal clamp Rₘ r| ≤ |r| := by
  cases clamp
  · simp [clampBoxVal]
  · simp only [clampBoxVal, ite_true, abs_of_nonneg (le_max_left (0 : ℝ) (min Rₘ r))]
    rcases le_total 0 r with hr | hr
    · rw [abs_of_nonneg hr]; exact max_le hr (min_le_right Rₘ r)
    · rw [min_eq_right (hr.trans hRₘ.le), max_eq_left hr]; exact abs_nonneg r

private lemma abs_clampBoxVal_sub_le (clamp : Bool) (Rₘ r₁ r₂ : ℝ) :
    |clampBoxVal clamp Rₘ r₁ - clampBoxVal clamp Rₘ r₂| ≤ |r₁ - r₂| := by
  cases clamp
  · simp [clampBoxVal]
  · simpa [clampBoxVal, Real.dist_eq] using (clampBox_lipschitz 0 Rₘ).dist_le_mul r₁ r₂

lemma continuous_clampBoxVal (clamp : Bool) (Rₘ : ℝ) :
    Continuous (clampBoxVal clamp Rₘ) := by
  cases clamp
  · change Continuous (fun r : ℝ ↦ r); fun_prop
  · change Continuous (fun r : ℝ ↦ max 0 (min Rₘ r)); fun_prop

/-- Logarithmic-size mean-field competition index `𝒞_r(ρ, t, r₀, θ)` (`schneider_article.tex`,
Eq. (24)). -/
@[expose, nolint defsWithUnderscore]
def logMeanFieldCompetitionIndex (clamp : Bool) (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hγₘ : 0 < γₘ)
    (ν : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ))
    (ρ : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ) (t r₀ : ℝ) (θ : ThetaSet sₘ Rₘ γₘ) : ℝ :=
  ∫ w', logCompetitionPotential Rₘ σᵣ σₓ (ρ t r₀ θ)
    (clampBoxVal clamp Rₘ (ρ t w'.1 (retractTheta sₘ Rₘ γₘ hsₘ hRₘ hγₘ w'.2)))
    ‖θ.1.1 - w'.2.1‖ ∂ν

lemma logMeanFieldCompetitionIndex_def (clamp : Bool) (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hγₘ : 0 < γₘ)
    (ν : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ))
    (ρ : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ) (t r₀ : ℝ) (θ : ThetaSet sₘ Rₘ γₘ) :
    logMeanFieldCompetitionIndex clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν ρ t r₀ θ =
      ∫ w', logCompetitionPotential Rₘ σᵣ σₓ (ρ t r₀ θ)
        (clampBoxVal clamp Rₘ (ρ t w'.1 (retractTheta sₘ Rₘ γₘ hsₘ hRₘ hγₘ w'.2)))
        ‖θ.1.1 - w'.2.1‖ ∂ν :=
  rfl

/-- Right-hand side of the logarithmic-size mean-field ODE (`schneider_article.tex`, Eq. (24)). -/
@[expose, nolint defsWithUnderscore]
def logMeanFieldRhs (clamp : Bool) (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hγₘ : 0 < γₘ)
    (ν : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ))
    (ρ : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ) (t r₀ : ℝ) (θ : ThetaSet sₘ Rₘ γₘ) : ℝ :=
  θ.1.2.2 * (Real.log (θ.1.2.1 / sₘ) *
    (1 - logMeanFieldCompetitionIndex clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν ρ t r₀ θ) - ρ t r₀ θ)

lemma logMeanFieldRhs_def (clamp : Bool) (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hγₘ : 0 < γₘ)
    (ν : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ))
    (ρ : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ) (t r₀ : ℝ) (θ : ThetaSet sₘ Rₘ γₘ) :
    logMeanFieldRhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν ρ t r₀ θ =
      θ.1.2.2 * (Real.log (θ.1.2.1 / sₘ) *
        (1 - logMeanFieldCompetitionIndex clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν ρ t r₀ θ) -
        ρ t r₀ θ) :=
  rfl

/-- Shorthand for `retractTheta`. -/
@[nolint defsWithUnderscore]
abbrev rTh (sₘ Rₘ γₘ : ℝ) (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hγₘ : 0 < γₘ) :=
  retractTheta sₘ Rₘ γₘ hsₘ hRₘ hγₘ

/-- Shorthand for `logMeanFieldRhs`. -/
@[nolint defsWithUnderscore]
abbrev Rhs (clamp : Bool) (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hγₘ : 0 < γₘ) :=
  logMeanFieldRhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ

/-- Shorthand for `logMeanFieldCompetitionIndex`. -/
@[nolint defsWithUnderscore]
abbrev CIdx (clamp : Bool) (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hγₘ : 0 < γₘ) :=
  logMeanFieldCompetitionIndex clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ

lemma Rhs_def (clamp : Bool) (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hγₘ : 0 < γₘ)
    (ν : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ))
    (ρ : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ) (t r₀ : ℝ) (θ : ThetaSet sₘ Rₘ γₘ) :
    Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν ρ t r₀ θ =
      logMeanFieldRhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν ρ t r₀ θ :=
  rfl

lemma CIdx_def (clamp : Bool) (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hγₘ : 0 < γₘ)
    (ν : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ))
    (ρ : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ) (t r₀ : ℝ) (θ : ThetaSet sₘ Rₘ γₘ) :
    CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν ρ t r₀ θ =
      logMeanFieldCompetitionIndex clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν ρ t r₀ θ :=
  rfl

lemma theta_logS_bounds (sₘ Rₘ _σᵣ _σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (_hRₘ : 0 < Rₘ) (_hσᵣ : 0 < _σᵣ) (_hγₘ : 0 < γₘ) (θ : ThetaSet sₘ Rₘ γₘ) :
    0 ≤ Real.log (θ.1.2.1 / sₘ) ∧ Real.log (θ.1.2.1 / sₘ) ≤ Rₘ := by
  have hθ := θ.2; simp only [mem_thetaSet_iff] at hθ
  refine ⟨Real.log_nonneg ((one_le_div hsₘ).mpr hθ.1.1), ?_⟩
  calc Real.log (θ.1.2.1 / sₘ) ≤ Real.log (Real.exp Rₘ) :=
        Real.log_le_log (div_pos (hsₘ.trans_le hθ.1.1) hsₘ)
          ((div_le_iff₀ hsₘ).mpr (by simpa [mul_comm] using hθ.1.2))
    _ = Rₘ := Real.log_exp Rₘ

lemma theta_gamma_bounds (sₘ Rₘ _σᵣ _σₓ γₘ : ℝ)
    (_hsₘ : 0 < sₘ) (_hRₘ : 0 < Rₘ) (_hσᵣ : 0 < _σᵣ) (_hγₘ : 0 < γₘ) (θ : ThetaSet sₘ Rₘ γₘ) :
    0 ≤ θ.1.2.2 ∧ θ.1.2.2 ≤ γₘ := by
  have hθ := θ.2; simp only [mem_thetaSet_iff] at hθ; exact hθ.2

lemma logMeanFieldRhs_congr (clamp : Bool) (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (_hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ) {ν : WMeas}
    {ρ₁ ρ₂ : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ} {t r₀ : ℝ} {θ : ThetaSet sₘ Rₘ γₘ}
    (hpt : ρ₁ t r₀ θ = ρ₂ t r₀ θ)
    (hall : ∀ w' : WPoint, ρ₁ t w'.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w'.2) = ρ₂ t w'.1 (rTh sₘ Rₘ γₘ
      hsₘ hRₘ hγₘ w'.2)) :
    Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν ρ₁ t r₀ θ = Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν ρ₂
      t r₀ θ := by
  dsimp only [Rhs]; unfold logMeanFieldRhs logMeanFieldCompetitionIndex
  rw [hpt]; congr 5; ext w'; rw [hall w']

lemma integral_logMeanFieldRhs_congr (clamp : Bool) (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ) {ν : WMeas}
    {ρ₁ ρ₂ : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ} {a b r₀ : ℝ} {θ : ThetaSet sₘ Rₘ γₘ}
    (h : ∀ τ ∈ uIcc a b, ∀ r₁ θ₁, ρ₁ τ r₁ θ₁ = ρ₂ τ r₁ θ₁) :
    ∫ τ in a..b, Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν ρ₁ τ r₀ θ = ∫ τ in a..b, Rhs clamp sₘ Rₘ
      σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν ρ₂ τ r₀ θ :=
  intervalIntegral.integral_congr fun τ hτ ↦
    logMeanFieldRhs_congr clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ (h τ hτ r₀ θ) fun w' ↦ h τ hτ w'.1 _

lemma integrable_logPotential_term (clamp : Bool) (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (_hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ) {ν : WMeas}
    [IsProbabilityMeasure ν] (hsq : Integrable (fun w ↦ w.1 ^ 2) ν)
    {ρ : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ}
    (hρ_cont : Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦ ρ p.1 p.2.1 p.2.2))
    {C : ℝ} (hρ_bound : ∀ t r θ, |ρ t r θ| ≤ C * (1 + |r|))
    (t r₀ : ℝ) (θ : ThetaSet sₘ Rₘ γₘ) :
    Integrable (fun w' : WPoint ↦
      logCompetitionPotential Rₘ σᵣ σₓ (ρ t r₀ θ)
        (clampBoxVal clamp Rₘ (ρ t w'.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w'.2))) ‖θ.1.1 - w'.2.1‖) ν := by
  have h1 : Continuous (fun w' : WPoint ↦ clampBoxVal clamp Rₘ (ρ t w'.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ
    hγₘ w'.2))) :=
    (continuous_clampBoxVal clamp Rₘ).comp (hρ_cont.comp (continuous_const.prodMk
      (continuous_fst.prodMk ((continuous_retractTheta hsₘ hRₘ hγₘ).comp continuous_snd))))
  have hc : Continuous (fun w' : WPoint ↦
      logCompetitionPotential Rₘ σᵣ σₓ (ρ t r₀ θ)
        (clampBoxVal clamp Rₘ (ρ t w'.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w'.2))) ‖θ.1.1 - w'.2.1‖) := by
    simp only [logCompetitionPotential_def]
    exact (h1.div (by fun_prop) fun _ ↦ by positivity [hRₘ]).mul (continuous_const.add
      (Real.continuous_tanh.comp ((h1.sub continuous_const).div_const σᵣ)))
  refine ((integrable_weightedMoment1_of_sq hsq).const_mul (C / Rₘ)).mono'
    hc.aestronglyMeasurable (Eventually.of_forall fun w' ↦ ?_)
  rw [Real.norm_eq_abs]
  have hb := (abs_logCompetitionPotential_le σᵣ σₓ hRₘ (ρ t r₀ θ)
    (clampBoxVal clamp Rₘ (ρ t w'.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w'.2))) ‖θ.1.1 - w'.2.1‖).trans
    (div_le_div_of_nonneg_right ((abs_clampBoxVal_le clamp hRₘ _).trans (hρ_bound _ _ _))
      hRₘ.le)
  linarith [show C * (1 + |w'.1|) / Rₘ = C / Rₘ * (1 + |w'.1|) by ring]

private lemma abs_CIdx_le (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (_hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ) (clamp : Bool) {ν : WMeas}
      [IsProbabilityMeasure ν]
    (hsq : Integrable (fun w ↦ w.1 ^ 2) ν) {ρ : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ} {C : ℝ}
    (hρ : ∀ t r θ, |ρ t r θ| ≤ C * (1 + |r|)) (t r₀ : ℝ) (θ : ThetaSet sₘ Rₘ γₘ) :
    |CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν ρ t r₀ θ| ≤ (C / Rₘ) * weightedMoment1 ν := by
  dsimp only [CIdx]; unfold logMeanFieldCompetitionIndex
  refine abs_integral_le_integral_abs.trans ?_
  calc _ ≤ ∫ w', (C / Rₘ) * (1 + |w'.1|) ∂ν :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
          ((integrable_weightedMoment1_of_sq hsq).const_mul (C / Rₘ))
          (Eventually.of_forall fun w' ↦ by
            have hb := (abs_logCompetitionPotential_le σᵣ σₓ hRₘ (ρ t r₀ θ)
              (clampBoxVal clamp Rₘ (ρ t w'.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w'.2))) ‖θ.1.1 -
                w'.2.1‖).trans
              (div_le_div_of_nonneg_right ((abs_clampBoxVal_le clamp hRₘ _).trans (hρ _ _ _))
                hRₘ.le)
            linarith [show C * (1 + |w'.1|) / Rₘ = C / Rₘ * (1 + |w'.1|) by ring])
    _ = (C / Rₘ) * weightedMoment1 ν := by rw [integral_const_mul, weightedMoment1]

lemma CIdx_sub_le (clamp : Bool) (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ) {ν : WMeas}
      [IsProbabilityMeasure ν]
    (hsq : Integrable (fun w ↦ w.1 ^ 2) ν) {ρ₁ ρ₂ : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ}
    (hρ₁_cont : Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦ ρ₁ p.1 p.2.1 p.2.2))
    (hρ₂_cont : Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦ ρ₂ p.1 p.2.1 p.2.2))
    {C₁ C₂ D : ℝ} (hC₂ : 0 ≤ C₂)
    (hρ₁_bound : ∀ t r θ, |ρ₁ t r θ| ≤ C₁ * (1 + |r|))
    (hρ₂_bound : ∀ t r θ, |ρ₂ t r θ| ≤ C₂ * (1 + |r|))
    (t : ℝ) (hdiff : ∀ r θ, |ρ₁ t r θ - ρ₂ t r θ| ≤ D * (1 + |r|))
    (r₀ : ℝ) (θ : ThetaSet sₘ Rₘ γₘ) :
    |CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν ρ₁ t r₀ θ - CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν
      ρ₂ t r₀ θ| ≤
      D * (weightedMoment1 ν / Rₘ +
        (C₂ / (2 * Rₘ * σᵣ)) * (weightedMoment1 ν * (1 + |r₀|) + weightedMoment2 ν)) := by
  dsimp only [CIdx]; unfold logMeanFieldCompetitionIndex
  rw [← integral_sub (integrable_logPotential_term
    clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsq hρ₁_cont hρ₁_bound t r₀ θ)
    (integrable_logPotential_term
      clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsq hρ₂_cont hρ₂_bound t r₀ θ)]
  let dom : WPoint → ℝ := fun w' ↦ D * ((1 + |w'.1|) / Rₘ +
    (C₂ / (2 * Rₘ * σᵣ)) * ((1 + |w'.1|) * (1 + |r₀|) + (1 + |w'.1|) ^ 2))
  have h1 : Integrable (fun w' : WPoint ↦ (1 + |w'.1|) / Rₘ) ν :=
    (integrable_weightedMoment1_of_sq hsq).div_const Rₘ
  have h2 : Integrable (fun w' : WPoint ↦ (1 + |w'.1|) * (1 + |r₀|)) ν :=
    (integrable_weightedMoment1_of_sq hsq).mul_const _
  have h3 : Integrable (fun w' : WPoint ↦ (1 + |w'.1|) ^ 2) ν :=
    integrable_weightedMoment2_of_sq hsq
  refine abs_integral_le_integral_abs.trans ?_
  calc _ ≤ ∫ w', dom w' ∂ν :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
          ((h1.add ((h2.add h3).const_mul _)).const_mul D)
          (Eventually.of_forall fun w' ↦ by
            have hlip := logCompetitionPotential_lipschitz_global σₓ hRₘ hσᵣ
              (ρ₁ t r₀ θ) (ρ₂ t r₀ θ)
              (clampBoxVal clamp Rₘ (ρ₁ t w'.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w'.2)))
              (clampBoxVal clamp Rₘ (ρ₂ t w'.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w'.2))) ‖θ.1.1 - w'.2.1‖
            have hc_diff : |clampBoxVal clamp Rₘ (ρ₁ t w'.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w'.2)) -
                clampBoxVal clamp Rₘ (ρ₂ t w'.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w'.2))| ≤ D * (1 +
                  |w'.1|) :=
              (abs_clampBoxVal_sub_le clamp Rₘ _ _).trans (hdiff w'.1 _)
            have hc_abs : |clampBoxVal clamp Rₘ (ρ₂ t w'.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w'.2))| ≤
              C₂ * (1 + |w'.1|) :=
              (abs_clampBoxVal_le clamp hRₘ _).trans (hρ₂_bound t w'.1 _)
            calc _ ≤ (D * (1 + |w'.1|)) / Rₘ + ((C₂ * (1 + |w'.1|)) / (2 * Rₘ * σᵣ)) *
                      (D * (1 + |r₀|) + D * (1 + |w'.1|)) :=
                  hlip.trans (add_le_add (div_le_div_of_nonneg_right hc_diff hRₘ.le)
                    (mul_le_mul (div_le_div_of_nonneg_right hc_abs (by positivity [hRₘ, hσᵣ]))
                      (add_le_add (hdiff r₀ θ) hc_diff)
                      (add_nonneg (abs_nonneg _) (abs_nonneg _))
                      (by positivity [hRₘ, hσᵣ])))
              _ = dom w' := by dsimp [dom]; ring)
    _ = _ := by
        dsimp only [dom]; rw [integral_const_mul]; congr 1
        have h23 : Integrable (fun w' : WPoint ↦
            C₂ / (2 * Rₘ * σᵣ) * ((1 + |w'.1|) * (1 + |r₀|) + (1 + |w'.1|) ^ 2)) ν :=
          (h2.add h3).const_mul _
        rw [integral_add h1 h23, integral_div, integral_const_mul,
          integral_add h2 h3, integral_mul_const]
        simp [weightedMoment1, weightedMoment2]

private lemma abs_Rhs_le (clamp : Bool) (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ) {ν : WMeas}
      [IsProbabilityMeasure ν]
    (hsq : Integrable (fun w ↦ w.1 ^ 2) ν) {ρ : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hρ : ∀ t r θ, |ρ t r θ| ≤ C * (1 + |r|)) (t r₀ : ℝ)
    (θ : ThetaSet sₘ Rₘ γₘ) :
    |Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν ρ t r₀ θ| ≤ γₘ * (Rₘ + C * (weightedMoment1 ν + 1))
      * (1 + |r₀|) := by
  dsimp only [Rhs]; unfold logMeanFieldRhs
  obtain ⟨hlog0, hlogR⟩ := theta_logS_bounds sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ θ
  obtain ⟨hγ0, hγγ⟩ := theta_gamma_bounds sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ θ
  have hc := abs_CIdx_le sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ clamp hsq hρ t r₀ θ
  have h1c : |1 - CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν ρ t r₀ θ| ≤ 1 + (C / Rₘ) *
    weightedMoment1 ν := by
    have := abs_sub (1 : ℝ) (CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν ρ t r₀ θ)
    linarith [show |(1 : ℝ)| = 1 by norm_num]
  have hterm1 : |Real.log (θ.1.2.1 / sₘ) * (1 - CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν ρ t r₀ θ)| ≤
      (Rₘ + C * weightedMoment1 ν) * (1 + |r₀|) := by
    rw [abs_mul, abs_of_nonneg hlog0]
    calc _ ≤ Rₘ * (1 + (C / Rₘ) * weightedMoment1 ν) :=
          mul_le_mul hlogR h1c (abs_nonneg _) hRₘ.le
      _ = Rₘ + C * weightedMoment1 ν := by field_simp [hRₘ.ne']
      _ ≤ _ := le_mul_of_one_le_right
          (add_nonneg hRₘ.le (mul_nonneg hC (weightedMoment1_nonneg ν)))
          (by linarith [abs_nonneg r₀])
  rw [abs_mul, abs_of_nonneg hγ0]
  calc _ ≤ γₘ * (|Real.log (θ.1.2.1 / sₘ) * (1 - CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν ρ t r₀
    θ)| + |ρ t r₀ θ|) :=
        mul_le_mul hγγ (abs_sub _ _) (abs_nonneg _) hγₘ.le
    _ ≤ γₘ * ((Rₘ + C * weightedMoment1 ν) * (1 + |r₀|) + C * (1 + |r₀|)) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 (hρ t r₀ θ)) hγₘ.le
    _ = _ := by ring

private lemma abs_Rhs_sub_le (clamp : Bool) (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ) {ν : WMeas}
      [IsProbabilityMeasure ν]
    (hsq : Integrable (fun w ↦ w.1 ^ 2) ν) {ρ₁ ρ₂ : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ}
    (hρ₁_cont : Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦ ρ₁ p.1 p.2.1 p.2.2))
    (hρ₂_cont : Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦ ρ₂ p.1 p.2.1 p.2.2))
    {C₁ C₂ D : ℝ} (hC₂ : 0 ≤ C₂) (hD : 0 ≤ D)
    (hρ₁_bound : ∀ t r θ, |ρ₁ t r θ| ≤ C₁ * (1 + |r|))
    (hρ₂_bound : ∀ t r θ, |ρ₂ t r θ| ≤ C₂ * (1 + |r|))
    (t : ℝ) (hdiff : ∀ r θ, |ρ₁ t r θ - ρ₂ t r θ| ≤ D * (1 + |r|))
    (r₀ : ℝ) (θ : ThetaSet sₘ Rₘ γₘ) :
    |Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν ρ₁ t r₀ θ - Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν
      ρ₂ t r₀ θ| ≤
      γₘ * (1 + weightedMoment1 ν +
        (C₂ / (2 * σᵣ)) * (weightedMoment1 ν + weightedMoment2 ν)) * D * (1 + |r₀|) := by
  dsimp only [Rhs]; unfold logMeanFieldRhs
  obtain ⟨hlog0, hlogR⟩ := theta_logS_bounds sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ θ
  obtain ⟨hγ0, hγγ⟩ := theta_gamma_bounds sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ θ
  have hidx := CIdx_sub_le
    clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsq hρ₁_cont hρ₂_cont hC₂ hρ₁_bound hρ₂_bound t hdiff r₀ θ
  have hw1 := weightedMoment1_nonneg ν; have hw2 := weightedMoment2_nonneg ν
  have hw12 : weightedMoment1 ν * (1 + |r₀|) + weightedMoment2 ν ≤
      (weightedMoment1 ν + weightedMoment2 ν) * (1 + |r₀|) := by nlinarith [abs_nonneg r₀]
  have hw1_le : weightedMoment1 ν ≤ weightedMoment1 ν * (1 + |r₀|) :=
    le_mul_of_one_le_right hw1 (by linarith [abs_nonneg r₀])
  have hterm1 : Real.log (θ.1.2.1 / sₘ) *
      |CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν ρ₁ t r₀ θ - CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ
        ν ρ₂ t r₀ θ| ≤
      (weightedMoment1 ν + (C₂ / (2 * σᵣ)) * (weightedMoment1 ν + weightedMoment2 ν)) *
        D * (1 + |r₀|) := by
    have hcoeff : 0 ≤ C₂ / (2 * Rₘ * σᵣ) := by positivity [hRₘ, hσᵣ]
    calc _ ≤ Rₘ * (D * (weightedMoment1 ν / Rₘ +
            (C₂ / (2 * Rₘ * σᵣ)) * ((weightedMoment1 ν + weightedMoment2 ν) * (1 + |r₀|)))) :=
          mul_le_mul hlogR (hidx.trans (mul_le_mul_of_nonneg_left
            (add_le_add_right (mul_le_mul_of_nonneg_left hw12 hcoeff) _) hD))
            (abs_nonneg _) hRₘ.le
      _ = (weightedMoment1 ν + (C₂ / (2 * σᵣ)) * (weightedMoment1 ν + weightedMoment2 ν) *
            (1 + |r₀|)) * D := by field_simp [hRₘ.ne', hσᵣ.ne']
      _ ≤ (weightedMoment1 ν * (1 + |r₀|) +
            (C₂ / (2 * σᵣ)) * (weightedMoment1 ν + weightedMoment2 ν) * (1 + |r₀|)) * D :=
          mul_le_mul_of_nonneg_right (add_le_add_left hw1_le _) hD
      _ = _ := by ring
  have hsplit : (Real.log (θ.1.2.1 / sₘ) * (1 - CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν ρ₁ t r₀
    θ) - ρ₁ t r₀ θ) -
      (Real.log (θ.1.2.1 / sₘ) * (1 - CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν ρ₂ t r₀ θ) - ρ₂ t
        r₀ θ) =
      Real.log (θ.1.2.1 / sₘ) * (CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν ρ₂ t r₀ θ - CIdx clamp
        sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν ρ₁ t r₀ θ) -
      (ρ₁ t r₀ θ - ρ₂ t r₀ θ) := by ring
  rw [← mul_sub, abs_mul, abs_of_nonneg hγ0, hsplit]
  have habs_inner : |Real.log (θ.1.2.1 / sₘ) *
      (CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν ρ₂ t r₀ θ - CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ
        ν ρ₁ t r₀ θ) - (ρ₁ t r₀ θ - ρ₂ t r₀ θ)| ≤
      Real.log (θ.1.2.1 / sₘ) * |CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν ρ₁ t r₀ θ - CIdx clamp
        sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν ρ₂ t r₀ θ| +
        |ρ₁ t r₀ θ - ρ₂ t r₀ θ| := by
    calc _ ≤ |Real.log _ * _| + |_| := abs_sub _ _
      _ = _ := by rw [abs_mul, abs_of_nonneg hlog0, abs_sub_comm]
  calc _ ≤ γₘ * (Real.log (θ.1.2.1 / sₘ) *
          |CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν ρ₁ t r₀ θ - CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ
            hγₘ ν ρ₂ t r₀ θ| + |ρ₁ t r₀ θ - ρ₂ t r₀ θ|) :=
        mul_le_mul hγγ habs_inner (abs_nonneg _) hγₘ.le
    _ ≤ γₘ * ((weightedMoment1 ν + (C₂ / (2 * σᵣ)) * (weightedMoment1 ν + weightedMoment2 ν)) *
          D * (1 + |r₀|) + D * (1 + |r₀|)) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 (hdiff r₀ θ)) hγₘ.le
    _ = _ := by ring

lemma continuous_CIdx_timeClamp (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ) (clamp : Bool) {ν : WMeas}
    [IsProbabilityMeasure ν] (hsq : Integrable (fun w ↦ w.1 ^ 2) ν)
    {ρ : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ}
    (hρ_cont : Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦ ρ p.1 p.2.1 p.2.2))
    {C : ℝ} (hρ_bound : ∀ t r θ, |ρ t r θ| ≤ C * (1 + |r|)) :
    Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦ CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν ρ
      p.1 p.2.1 p.2.2) := by
  refine continuous_of_dominated (bound := fun w' : WPoint ↦ (C / Rₘ) * (1 + |w'.1|))
    (fun p ↦ (integrable_logPotential_term clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsq hρ_cont
      hρ_bound p.1 p.2.1 p.2.2).aestronglyMeasurable)
    (fun p ↦ Eventually.of_forall fun w' ↦ ?_)
    ((integrable_weightedMoment1_of_sq hsq).const_mul (C / Rₘ))
    (Eventually.of_forall fun w' ↦ ?_)
  · rw [Real.norm_eq_abs]
    have hb := (abs_logCompetitionPotential_le σᵣ σₓ hRₘ (ρ p.1 p.2.1 p.2.2)
      (clampBoxVal clamp Rₘ (ρ p.1 w'.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w'.2))) ‖p.2.2.1.1 -
        w'.2.1‖).trans
      (div_le_div_of_nonneg_right ((abs_clampBoxVal_le clamp hRₘ _).trans (hρ_bound _ _ _))
        hRₘ.le)
    linarith [show C * (1 + |w'.1|) / Rₘ = C / Rₘ * (1 + |w'.1|) by ring]
  · simp only [logCompetitionPotential_def]
    have h1 : Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦
        clampBoxVal clamp Rₘ (ρ p.1 w'.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w'.2))) :=
      (continuous_clampBoxVal clamp Rₘ).comp
        (hρ_cont.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_const)))
    have hsub : Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦ p.2.2.1.1 - w'.2.1) := by
      fun_prop
    exact (h1.div (by fun_prop) fun _ ↦ by positivity [hRₘ]).mul (continuous_const.add
      (Real.continuous_tanh.comp ((h1.sub hρ_cont).div_const σᵣ)))

lemma continuous_Rhs (clamp : Bool) (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ) {ν : WMeas}
      [IsProbabilityMeasure ν]
    (hsq : Integrable (fun w ↦ w.1 ^ 2) ν) {ρ : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ}
    (hρ_cont : Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦ ρ p.1 p.2.1 p.2.2))
    {C : ℝ} (hρ_bound : ∀ t r θ, |ρ t r θ| ≤ C * (1 + |r|)) :
    Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦ Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν ρ p.1
      p.2.1 p.2.2) := by
  have hidx := continuous_CIdx_timeClamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ clamp hsq hρ_cont hρ_bound
  have hS : Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦ p.2.2.1.2.1 / sₘ) := by fun_prop
  have hlog : Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦
      Real.log (p.2.2.1.2.1 / sₘ)) :=
    hS.log fun p ↦ div_ne_zero (by linarith [hsₘ, p.2.2.2.2.1.1]) hsₘ.ne'
  have hγ : Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦ p.2.2.1.2.2) := by fun_prop
  exact hγ.mul ((hlog.mul (continuous_const.sub hidx)).sub hρ_cont)

lemma hasDerivAt_integral_of_continuous {g : ℝ → ℝ} (hg : Continuous g) (a t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ s in a..τ, g s) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a t)
    (hg.stronglyMeasurableAtFilter volume (𝓝 t)) hg.continuousAt

private lemma integral_affine_rescale {F : ℝ → ℝ} (hF : Continuous F) (a b : ℝ) :
    ∫ τ in a..b, F τ = (b - a) * ∫ u in (0 : ℝ)..1, F (a + u * (b - a)) := by
  let G : ℝ → ℝ := fun s ↦
    (∫ τ in a..(a + s * (b - a)), F τ) - (b - a) * ∫ v in (0 : ℝ)..s, F (a + v * (b - a))
  have hG_deriv : ∀ u : ℝ, HasDerivAt G 0 u := fun u ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ ∫ τ in a..(a + s * (b - a)), F τ)
        (F (a + u * (b - a)) * (b - a)) u := by
      simpa only [Function.comp_def, id_eq, one_mul] using
        (hasDerivAt_integral_of_continuous hF a (a + u * (b - a))).comp u
          (((hasDerivAt_id u).mul_const (b - a)).const_add a)
    have h2 : HasDerivAt (fun s : ℝ ↦ (b - a) * ∫ v in (0 : ℝ)..s, F (a + v * (b - a)))
        ((b - a) * F (a + u * (b - a))) u :=
      (hasDerivAt_integral_of_continuous
        (hF.comp (continuous_const.add (continuous_id.mul continuous_const))) 0 u).const_mul (b - a)
    convert h1.sub h2 using 1; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one
    (HasDerivAt.continuousOn fun u _ ↦ hG_deriv u)
    (fun u _ ↦ (hG_deriv u).hasDerivWithinAt) (intervalIntegrable_const)
  simp only [intervalIntegral.integral_zero, G, zero_mul, add_zero,
    intervalIntegral.integral_same, mul_zero, sub_self, sub_zero, one_mul, add_sub_cancel] at hftc
  linarith

private lemma continuous_integral_Rhs (clamp : Bool) (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ) {ν : WMeas}
    [IsProbabilityMeasure ν] (hsq : Integrable (fun w ↦ w.1 ^ 2) ν)
    {t₀ δt : ℝ} (hδt : 0 < δt) (f : SLSpace t₀ δt sₘ Rₘ γₘ) :
    Continuous (fun p : WeightedDomain t₀ δt sₘ Rₘ γₘ ↦
      ∫ τ in t₀..p.1.1, Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν (slExtend hδt f) τ p.2.1 p.2.2) := by
  let G : ℝ → ℝ × ThetaSet sₘ Rₘ γₘ → ℝ := fun τ q ↦
    Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν (slExtend hδt f) τ q.1 q.2
  have hG_cont : Continuous (fun pq : ℝ × (ℝ × ThetaSet sₘ Rₘ γₘ) ↦ G pq.1 pq.2) :=
    continuous_Rhs
      clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ (ν := ν) hsq
        (continuous_slExtend hδt f) (abs_slExtend_le hδt f)
  have hrew : (fun p : WeightedDomain t₀ δt sₘ Rₘ γₘ ↦ ∫ τ in t₀..p.1.1, G τ p.2) =
      fun p ↦ (p.1.1 - t₀) * ∫ u in Ioc (0 : ℝ) 1, G (t₀ + u * (p.1.1 - t₀)) p.2 := by
    ext p
    have hFp : Continuous (fun τ : ℝ ↦ G τ p.2) := by fun_prop
    rw [integral_affine_rescale hFp t₀ p.1.1, intervalIntegral.integral_of_le zero_le_one]
  rw [hrew, continuous_iff_continuousAt]; intro p₀
  let K : ℝ := γₘ * (Rₘ + ‖f‖ * (weightedMoment1 ν + 1)) * (2 + |p₀.2.1|)
  have hcont_int : ContinuousAt
      (fun p : WeightedDomain t₀ δt sₘ Rₘ γₘ ↦
        ∫ u in Ioc (0 : ℝ) 1, G (t₀ + u * (p.1.1 - t₀)) p.2) p₀ := by
    have : Fact (volume (Ioc (0 : ℝ) 1) < ⊤) := ⟨measure_Ioc_lt_top⟩
    refine continuousAt_of_dominated (bound := fun _ ↦ K)
      (Eventually.of_forall fun p ↦ (by fun_prop : Continuous
        (fun u : ℝ ↦ G (t₀ + u * (p.1.1 - t₀)) p.2)).aestronglyMeasurable)
      ?_ (integrable_const K) (Eventually.of_forall fun u ↦ ?_)
    · have hball : {p : WeightedDomain t₀ δt sₘ Rₘ γₘ | |p.2.1 - p₀.2.1| < 1} ∈ 𝓝 p₀ :=
        isOpen_lt ((continuous_fst.comp continuous_snd).sub continuous_const).abs continuous_const
          |>.mem_nhds (by simp)
      filter_upwards [hball] with p hp; refine Eventually.of_forall fun u ↦ ?_
      rw [Real.norm_eq_abs]
      have h1 : |p.2.1| ≤ 1 + |p₀.2.1| := by have := abs_sub_abs_le_abs_sub p.2.1 p₀.2.1; linarith
      have hc_nn : 0 ≤ γₘ * (Rₘ + ‖f‖ * (weightedMoment1 ν + 1)) := by
        have := weightedMoment1_nonneg ν; positivity [hγₘ, hRₘ]
      calc |G (t₀ + u * (p.1.1 - t₀)) p.2|
          ≤ γₘ * (Rₘ + ‖f‖ * (weightedMoment1 ν + 1)) * (1 + |p.2.1|) :=
            abs_Rhs_le
              clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsq (norm_nonneg f) (abs_slExtend_le hδt f) _ _ _
        _ ≤ K := mul_le_mul_of_nonneg_left (by linarith) hc_nn
    · exact (by fun_prop : Continuous (fun p : WeightedDomain t₀ δt sₘ Rₘ γₘ ↦
        G (t₀ + u * (p.1.1 - t₀)) p.2)).continuousAt
  exact ((continuous_subtype_val.comp continuous_fst).sub continuous_const).continuousAt.mul
    hcont_int

private lemma meanFieldPhi_norm_bound (clamp : Bool) (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ) {ν : WMeas}
    [IsProbabilityMeasure ν] (hsq : Integrable (fun w ↦ w.1 ^ 2) ν)
    {t₀ δt : ℝ} (hδt : 0 < δt) (f : SLSpace t₀ δt sₘ Rₘ γₘ)
    (p : WeightedDomain t₀ δt sₘ Rₘ γₘ) :
    |(p.2.1 + ∫ τ in t₀..p.1.1, Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν (slExtend hδt f) τ p.2.1
      p.2.2) / (1 + |p.2.1|)| ≤
      1 + γₘ * δt * (Rₘ + ‖f‖ * (weightedMoment1 ν + 1)) := by
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ 1 + |p.2.1|),
    div_le_iff₀ (by positivity : 0 < 1 + |p.2.1|)]
  have hsub_t : |p.1.1 - t₀| ≤ δt := abs_le.mpr ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩
  have hint_bound : |∫ τ in t₀..p.1.1, Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν (slExtend hδt f) τ
    p.2.1 p.2.2| ≤
      γₘ * δt * (Rₘ + ‖f‖ * (weightedMoment1 ν + 1)) * (1 + |p.2.1|) := by
    rw [← Real.norm_eq_abs]; have := weightedMoment1_nonneg ν
    calc ‖∫ τ in t₀..p.1.1, _‖
        ≤ (γₘ * (Rₘ + ‖f‖ * (weightedMoment1 ν + 1)) * (1 + |p.2.1|)) * |p.1.1 - t₀| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦ by
            rw [Real.norm_eq_abs]
            exact abs_Rhs_le
              clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsq (norm_nonneg f) (abs_slExtend_le hδt f) τ
                p.2.1 p.2.2
      _ ≤ (γₘ * (Rₘ + ‖f‖ * (weightedMoment1 ν + 1)) * (1 + |p.2.1|)) * δt := by
          gcongr
      _ = _ := by ring
  calc |p.2.1 + ∫ τ in t₀..p.1.1, _| ≤ |p.2.1| + |∫ τ in t₀..p.1.1, _| := abs_add_le _ _
    _ ≤ (1 + |p.2.1|) + γₘ * δt * (Rₘ + ‖f‖ * (weightedMoment1 ν + 1)) * (1 + |p.2.1|) := by
        linarith
    _ = _ := by ring

/-- Contraction operator `Φ` on `𝒮ℒ_{t₀,δt}` (`schneider_article.tex`, Eq. (26)). -/
@[nolint defsWithUnderscore]
def meanFieldPhi (clamp : Bool) (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ)
    {ν : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)} [IsProbabilityMeasure ν]
    (hsq : Integrable (fun w : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ w.1 ^ 2) ν)
    {t₀ δt : ℝ} (hδt : 0 < δt) (f : SLSpace t₀ δt sₘ Rₘ γₘ) :
    SLSpace t₀ δt sₘ Rₘ γₘ where
  toFun p :=
    (p.2.1 + ∫ τ in t₀..p.1.1, logMeanFieldRhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν
      (slExtend hδt f) τ p.2.1 p.2.2) / (1 + |p.2.1|)
  continuous_toFun := by
    exact ((continuous_fst.comp continuous_snd).add
      (continuous_integral_Rhs
        clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsq hδt f)).div (by
          fun_prop) fun _ ↦ by positivity
  map_bounded' := by
    refine ⟨2 * (1 + γₘ * δt * (Rₘ + ‖f‖ * (weightedMoment1 ν + 1))), fun p q ↦ ?_⟩
    rw [Real.dist_eq]
    have hp := meanFieldPhi_norm_bound clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsq hδt f p
    have hq := meanFieldPhi_norm_bound clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsq hδt f q
    exact (abs_sub _ _).trans (by linarith)

theorem exists_local_logMeanFieldSol (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ) (clamp : Bool)
    {ν : WMeas} [IsProbabilityMeasure ν] (hsq : Integrable (fun w ↦ w.1 ^ 2) ν)
    {t₀ δt : ℝ} (hδt : 0 < δt)
    (hδ1 : γₘ * δt * (Rₘ + 2 * (weightedMoment1 ν + 1)) ≤ 1)
    (hδ2 : γₘ * δt * (1 + weightedMoment1 ν +
      (1 / σᵣ) * (weightedMoment1 ν + weightedMoment2 ν)) ≤ 1 / 2) :
    ∃ r : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ,
      Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦ r p.1 p.2.1 p.2.2) ∧
      (∀ t r₀ θ, |r t r₀ θ| ≤ 2 * (1 + |r₀|)) ∧
      (∀ t ∈ Icc (t₀ - δt) (t₀ + δt), ∀ r₀ θ,
        r t r₀ θ = r₀ + ∫ τ in t₀..t, Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν r τ r₀ θ) := by
  let Φ := meanFieldPhi clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ
    (ν := ν) hsq (t₀ := t₀) hδt
  let B : Set (SLSpace t₀ δt sₘ Rₘ γₘ) := Metric.closedBall 0 2
  have hmaps : MapsTo Φ B B := by
    intro f hf; rw [Metric.mem_closedBall, dist_zero_right] at hf ⊢
    rw [BoundedContinuousFunction.norm_le (by positivity)]; intro p; rw [Real.norm_eq_abs]
    calc |Φ f p| ≤ 1 + γₘ * δt * (Rₘ + ‖f‖ * (weightedMoment1 ν + 1)) :=
          meanFieldPhi_norm_bound clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsq hδt f p
      _ ≤ 1 + γₘ * δt * (Rₘ + 2 * (weightedMoment1 ν + 1)) := by
          have := weightedMoment1_nonneg ν; gcongr
      _ ≤ 2 := by linarith
  let Φ_ball : B → B := hmaps.restrict _ B B
  have hcontract : ContractingWith (1 / 2 : ℝ≥0) Φ_ball := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f₁ f₂ ↦ ?_⟩
    rw [Subtype.dist_eq, dist_eq_norm, Subtype.dist_eq, dist_eq_norm, NNReal.coe_div,
      NNReal.coe_one, NNReal.coe_ofNat]
    have hf₂ : ‖f₂.1‖ ≤ 2 := by simpa [dist_zero_right] using Metric.mem_closedBall.mp f₂.2
    have hw1 := weightedMoment1_nonneg ν; have hw2 := weightedMoment2_nonneg ν
    let L : ℝ := γₘ * δt * (1 + weightedMoment1 ν +
      (‖f₂.1‖ / (2 * σᵣ)) * (weightedMoment1 ν + weightedMoment2 ν))
    have hL_le : L ≤ 1 / 2 := by
      calc L ≤ γₘ * δt * (1 + weightedMoment1 ν +
              (2 / (2 * σᵣ)) * (weightedMoment1 ν + weightedMoment2 ν)) := by
            dsimp [L]; have := hγₘ; have := hσᵣ; gcongr
        _ = γₘ * δt * (1 + weightedMoment1 ν +
              (1 / σᵣ) * (weightedMoment1 ν + weightedMoment2 ν)) := by ring
        _ ≤ 1 / 2 := hδ2
    have hnorm : ‖Φ f₁.1 - Φ f₂.1‖ ≤ L * ‖f₁.1 - f₂.1‖ := by
      rw [BoundedContinuousFunction.norm_le (by dsimp [L]; positivity [hγₘ, hσᵣ])]
      intro p; rw [FunLike.coe_sub, Pi.sub_apply]
      change |((p.2.1 + ∫ τ in t₀..p.1.1, Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν (slExtend hδt
        f₁.1) τ p.2.1 p.2.2) /
          (1 + |p.2.1|)) -
        ((p.2.1 + ∫ τ in t₀..p.1.1, Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν (slExtend hδt f₂.1) τ
          p.2.1 p.2.2) /
          (1 + |p.2.1|))| ≤ _
      rw [← sub_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ 1 + |p.2.1|),
        div_le_iff₀ (by positivity : 0 < 1 + |p.2.1|)]
      have hint1 := ((continuous_Rhs
        clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ (ν := ν) hsq
          (continuous_slExtend hδt f₁.1)
        (abs_slExtend_le hδt f₁.1)).comp
        (continuous_id.prodMk (continuous_const (y := p.2)))).intervalIntegrable
          (μ := volume) t₀ p.1.1
      have hint2 := ((continuous_Rhs
        clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ (ν := ν) hsq
          (continuous_slExtend hδt f₂.1)
        (abs_slExtend_le hδt f₂.1)).comp
        (continuous_id.prodMk (continuous_const (y := p.2)))).intervalIntegrable
          (μ := volume) t₀ p.1.1
      dsimp only [Function.comp_def, id_eq] at hint1 hint2
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hint1 hint2, ← Real.norm_eq_abs]
      have hsub_t : |p.1.1 - t₀| ≤ δt := abs_le.mpr ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩
      calc ‖∫ τ in t₀..p.1.1, _‖
          ≤ (γₘ * (1 + weightedMoment1 ν +
              (‖f₂.1‖ / (2 * σᵣ)) * (weightedMoment1 ν + weightedMoment2 ν)) *
              ‖f₁.1 - f₂.1‖ * (1 + |p.2.1|)) * |p.1.1 - t₀| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦ by
              rw [Real.norm_eq_abs]
              exact abs_Rhs_sub_le
                clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsq (continuous_slExtend hδt f₁.1)
                (continuous_slExtend hδt f₂.1) (norm_nonneg _) (norm_nonneg _)
                (abs_slExtend_le hδt f₁.1) (abs_slExtend_le hδt f₂.1)
                τ (abs_slExtend_sub_le hδt f₁.1 f₂.1 τ) p.2.1 p.2.2
        _ ≤ _ := by
          calc _ ≤ (γₘ * (1 + weightedMoment1 ν +
                  (‖f₂.1‖ / (2 * σᵣ)) * (weightedMoment1 ν + weightedMoment2 ν)) *
                  ‖f₁.1 - f₂.1‖ * (1 + |p.2.1|)) * δt := by gcongr
            _ = L * ‖f₁.1 - f₂.1‖ * (1 + |p.2.1|) := by dsimp [L]; ring
    exact hnorm.trans (mul_le_mul_of_nonneg_right hL_le (norm_nonneg _))
  have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  let f_fix : B :=
    hcontract.efixedPoint Φ_ball ⟨0, Metric.mem_closedBall_self (by norm_num)⟩ (edist_ne_top _ _)
  have hfix : Φ f_fix.1 = f_fix.1 :=
    congrArg Subtype.val (hcontract.efixedPoint_isFixedPt (edist_ne_top _ _))
  refine ⟨slExtend hδt f_fix.1, continuous_slExtend hδt f_fix.1, fun t r₀ θ ↦ ?_, ?_⟩
  · have hf_norm : ‖f_fix.1‖ ≤ 2 := by
      simpa [dist_zero_right] using Metric.mem_closedBall.mp f_fix.2
    exact (abs_slExtend_le hδt f_fix.1 _ _ _).trans
      (mul_le_mul_of_nonneg_right hf_norm (by positivity))
  · intro t ht r₀ θ
    have hpt :=
      congrArg (fun g : SLSpace t₀ δt sₘ Rₘ γₘ ↦ g (⟨t, ht⟩, r₀, θ)) hfix
    change ((r₀ + ∫ τ in t₀..t, Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν (slExtend hδt f_fix.1) τ
      r₀ θ) / (1 + |r₀|)) =
      f_fix.1 (⟨t, ht⟩, r₀, θ) at hpt
    have hmul := (div_eq_iff (by positivity : 1 + |r₀| ≠ 0)).mp hpt
    rw [slExtend_of_mem hδt f_fix.1 ht, slEval]; dsimp only
    rw [mul_comm (1 + |r₀|), hmul]

/-! ### Moment propagation, Grönwall growth bound (Eq. (31)), uniqueness, and global `r_∞` -/

private lemma integral_gronwall_le {T u₀ a b : ℝ} (hT : 0 ≤ T) (hb : 0 < b) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 T))
    (hineq : ∀ t ∈ Icc 0 T, u t ≤ u₀ + ∫ τ in (0 : ℝ)..t, (a + b * u τ)) :
    ∀ t ∈ Icc 0 T, u t ≤ (u₀ + a / b) * Real.exp (b * t) - a / b := by
  let uExt : ℝ → ℝ := fun τ ↦ u (max 0 (min T τ))
  have huExt : Continuous uExt := hu.comp_continuous (by fun_prop) fun τ ↦
    ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have huExt_eq : ∀ τ ∈ Icc 0 T, uExt τ = u τ := fun τ hτ ↦ by
    simp [uExt, min_eq_right hτ.2, max_eq_right hτ.1]
  let Y : ℝ → ℝ := fun t ↦ u₀ + ∫ τ in (0 : ℝ)..t, (a + b * uExt τ)
  have hY_deriv : ∀ t : ℝ, HasDerivAt Y (a + b * uExt t) t := fun t ↦
    (hasDerivAt_integral_of_continuous
      (continuous_const.add (continuous_const.mul huExt)) 0 t).const_add u₀
  have hY_eq : ∀ t ∈ Icc 0 T, Y t = u₀ + ∫ τ in (0 : ℝ)..t, (a + b * u τ) := fun t ht ↦ by
    dsimp [Y]; congr 1; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le ht.1] at hτ; rw [huExt_eq τ ⟨hτ.1, hτ.2.trans ht.2⟩]
  intro t ht
  let Z : ℝ → ℝ := fun τ ↦ Real.exp (-b * τ) * Y τ + (a / b) * (Real.exp (-b * τ) - 1)
  have hZ_deriv : ∀ τ ∈ Icc (0 : ℝ) t,
      HasDerivAt Z (Real.exp (-b * τ) * (a + b * uExt τ - b * Y τ - a)) τ := fun τ _ ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (-b * s)) (Real.exp (-b * τ) * (-b * 1)) τ :=
      ((hasDerivAt_id τ).const_mul (-b)).exp
    convert (hexp.mul (hY_deriv τ)).add ((hexp.sub_const 1).const_mul (a / b)) using 1
    field_simp [hb.ne']; ring
  have hantitone : AntitoneOn Z (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (HasDerivAt.continuousOn fun τ hτ ↦ hZ_deriv τ hτ)
      (fun τ hτ ↦ (hZ_deriv τ (interior_subset hτ)).hasDerivWithinAt.differentiableWithinAt)
      (fun τ hτ ↦ ?_)
    have hτ' : τ ∈ Icc 0 T := ⟨(interior_subset hτ).1, (interior_subset hτ).2.trans ht.2⟩
    rw [(hZ_deriv τ (interior_subset hτ)).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    rw [huExt_eq τ hτ']; have h1 := hineq τ hτ'; have h2 := hY_eq τ hτ'; nlinarith [hb.le]
  have hZt : Z t ≤ u₀ := by
    have hZ0 : Z 0 = u₀ := by simp [Z, Y]
    rw [← hZ0]; exact hantitone ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
  have hmul := mul_le_mul_of_nonneg_left hZt (Real.exp_pos (b * t)).le
  have hexp_cancel : Real.exp (b * t) * Real.exp (-b * t) = 1 := by
    rw [← Real.exp_add, show b * t + -b * t = 0 by ring, Real.exp_zero]
  have hrew : Real.exp (b * t) * Z t = Y t + a / b - (a / b) * Real.exp (b * t) := by
    dsimp [Z]
    calc _ = (Real.exp (b * t) * Real.exp (-b * t)) * Y t +
              (a / b) * (Real.exp (b * t) * Real.exp (-b * t)) - (a / b) * Real.exp (b * t) := by
            ring
      _ = _ := by rw [hexp_cancel]; ring
  rw [hrew] at hmul; linarith [hineq t ht, hY_eq t ht]

/-- Time-clamped flow `t ↦ r(max 0 (min T t), r₀, θ)` used for uniqueness on `[0, T]`. -/
@[expose, nolint defsWithUnderscore]
def timeClamp {sₘ Rₘ γₘ : ℝ} (T : ℝ) (r : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ)
    (t r₀ : ℝ) (θ : ThetaSet sₘ Rₘ γₘ) : ℝ := r (max 0 (min T t)) r₀ θ

lemma timeClamp_def {sₘ Rₘ γₘ : ℝ} (T : ℝ) (r : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ)
    (t r₀ : ℝ) (θ : ThetaSet sₘ Rₘ γₘ) :
    timeClamp T r t r₀ θ = r (max 0 (min T t)) r₀ θ :=
  rfl

lemma timeClamp_of_mem {sₘ Rₘ γₘ T : ℝ} {r : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ}
    {t : ℝ} (ht : t ∈ Icc 0 T) (r₀ : ℝ) (θ : ThetaSet sₘ Rₘ γₘ) :
    timeClamp T r t r₀ θ = r t r₀ θ := by simp [timeClamp, min_eq_right ht.2, max_eq_right ht.1]

lemma continuous_timeClamp {sₘ Rₘ γₘ : ℝ} (T : ℝ) {r : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ}
    (hr_cont : Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦ r p.1 p.2.1 p.2.2)) :
    Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦ timeClamp T r p.1 p.2.1 p.2.2) :=
  hr_cont.comp ((by fun_prop : Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦
    max 0 (min T p.1))).prodMk continuous_snd)

lemma abs_timeClamp_le {sₘ Rₘ γₘ T : ℝ} (hT : 0 ≤ T) {r : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ}
    {C : ℝ} (hr_bound : ∀ t ∈ Icc 0 T, ∀ r₀ θ, |r t r₀ θ| ≤ C * (1 + |r₀|))
    (t r₀ : ℝ) (θ : ThetaSet sₘ Rₘ γₘ) : |timeClamp T r t r₀ θ| ≤ C * (1 + |r₀|) :=
  hr_bound _ ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩ r₀ θ

lemma integrable_fst_sq_map (sₘ Rₘ _σᵣ _σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (_hσᵣ : 0 < _σᵣ) (hγₘ : 0 < γₘ) {ν₀ : WMeas}
      [IsProbabilityMeasure ν₀]
    (hsq : Integrable (fun w ↦ w.1 ^ 2) ν₀) {t₀ : ℝ} {r : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ}
    (hr_cont : Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦ r p.1 p.2.1 p.2.2))
    {C : ℝ} (hr_bound : ∀ r₀ θ, |r t₀ r₀ θ| ≤ C * (1 + |r₀|)) :
    Integrable (fun w : WPoint ↦ w.1 ^ 2)
      (Measure.map (fun w : WPoint ↦ (r t₀ w.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w.2), w.2)) ν₀) := by
  let φ : WPoint → WPoint := fun w ↦ (r t₀ w.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w.2), w.2)
  have hφ_cont : Continuous φ :=
    (hr_cont.comp (continuous_const.prodMk (continuous_fst.prodMk
      ((continuous_retractTheta hsₘ hRₘ hγₘ).comp continuous_snd)))).prodMk
      continuous_snd
  rw [integrable_map_measure
    ((by fun_prop : Continuous (fun w : WPoint ↦ w.1 ^ 2)).aestronglyMeasurable)
    hφ_cont.aemeasurable]
  refine ((integrable_weightedMoment2_of_sq hsq).const_mul (C ^ 2)).mono'
    ((continuous_fst.comp hφ_cont).pow 2).aestronglyMeasurable (Eventually.of_forall fun w ↦ ?_)
  dsimp [φ]; rw [← sq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 := hr_bound w.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w.2)
  have h2 : |r t₀ w.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w.2)| ^ 2 ≤ (C * (1 + |w.1|)) ^ 2 := by
    simpa only [sq] using mul_self_le_mul_self (abs_nonneg _) h1
  linarith [show (C * (1 + |w.1|)) ^ 2 = C ^ 2 * (1 + |w.1|) ^ 2 by ring]

/-- Moment propagation and Grönwall growth bound (Eq. (31)) on `[0, T]`. -/
theorem logMeanFieldSol_moment_and_growth (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ) (clamp : Bool)
    {ν₀ : WMeas} [IsProbabilityMeasure ν₀] (hsq : Integrable (fun w ↦ w.1 ^ 2) ν₀)
    {T : ℝ} (hT : 0 ≤ T) {r : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ}
    (hr_cont : Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦ r p.1 p.2.1 p.2.2))
    {C : ℝ} (hr_bound : ∀ t ∈ Icc 0 T, ∀ r₀ θ, |r t r₀ θ| ≤ C * (1 + |r₀|))
    (hr_sol : ∀ t ∈ Icc 0 T, ∀ r₀ θ, r t r₀ θ = r₀ + ∫ τ in (0 : ℝ)..t, Rhs clamp sₘ Rₘ σᵣ σₓ γₘ
      hsₘ hRₘ hγₘ ν₀ r τ r₀ θ) :
    (∀ t ∈ Icc 0 T, ∫ w, |r t w.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w.2)| ∂ν₀ ≤
        (∫ w, |w.1| ∂ν₀ + Rₘ / 2) * Real.exp (2 * γₘ * t) - Rₘ / 2) ∧
    ∀ t ∈ Icc 0 T, ∀ r₀ θ, |r t r₀ θ| ≤ ((1 + Rₘ) * Real.exp (γₘ * T) +
        ((∫ w, |w.1| ∂ν₀) + Rₘ / 2) * Real.exp (3 * γₘ * T) + 1) * (1 + |r₀|) := by
  let rc := timeClamp T r
  have hrc_cont := continuous_timeClamp T hr_cont
  have hrc_bound := abs_timeClamp_le hT hr_bound
  have hC : 0 ≤ C := by
    let θ₀ := rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ ((0 : EuclideanSpace ℝ (Fin 2)), sₘ, (0 : ℝ))
    have h0 := (abs_nonneg (r 0 0 θ₀)).trans (hr_bound 0 ⟨le_rfl, hT⟩ 0 θ₀)
    linarith [show C * (1 + |(0 : ℝ)|) = C by simp]
  let M₁ : ℝ → ℝ := fun t ↦ ∫ w, |rc t w.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w.2)| ∂ν₀
  have hM₁_int : ∀ t : ℝ, Integrable (fun w ↦ |rc t w.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w.2)|) ν₀ :=
    fun t ↦
    ((integrable_weightedMoment1_of_sq hsq).const_mul C).mono'
      ((hrc_cont.comp (continuous_const.prodMk (continuous_fst.prodMk
        ((continuous_retractTheta hsₘ hRₘ hγₘ).comp
          continuous_snd)))).abs.aestronglyMeasurable)
      (Eventually.of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hrc_bound t w.1 _)
  have hM₁_cont : Continuous M₁ :=
    continuous_of_dominated (bound := fun w : WPoint ↦ C * (1 + |w.1|))
      (fun t ↦ (hM₁_int t).aestronglyMeasurable)
      (fun t ↦ Eventually.of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hrc_bound t w.1 _)
      ((integrable_weightedMoment1_of_sq hsq).const_mul C)
      (Eventually.of_forall fun w ↦ by
        fun_prop)
  have hpt_ineq : ∀ t ∈ Icc 0 T, ∀ r₀ θ,
      |r t r₀ θ| ≤ |r₀| + ∫ τ in (0 : ℝ)..t, (γₘ * Rₘ + γₘ * M₁ τ + γₘ * |rc τ r₀ θ|) := by
    intro t ht r₀ θ; rw [hr_sol t ht r₀ θ]
    have hG_cont := continuous_Rhs
      clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ (ν := ν₀) hsq hrc_cont
        hrc_bound
    have hrhs_le : ∀ τ ∈ Icc 0 t,
        |Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ rc τ r₀ θ| ≤ γₘ * Rₘ + γₘ * M₁ τ + γₘ * |rc τ
          r₀ θ| := by
      intro τ _; dsimp only [Rhs]; unfold logMeanFieldRhs
      obtain ⟨hlog0, hlogR⟩ := theta_logS_bounds sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ θ
      obtain ⟨hγ0, hγγ⟩ := theta_gamma_bounds sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ θ
      have hidx_le : |CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ rc τ r₀ θ| ≤ M₁ τ / Rₘ := by
        dsimp only [CIdx]; unfold logMeanFieldCompetitionIndex
        refine abs_integral_le_integral_abs.trans ?_
        calc _ ≤ ∫ w', |rc τ w'.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w'.2)| / Rₘ ∂ν₀ :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
                ((hM₁_int τ).div_const Rₘ) (Eventually.of_forall fun w' ↦
                  (abs_logCompetitionPotential_le σᵣ σₓ hRₘ _ _ _).trans
                    (div_le_div_of_nonneg_right (abs_clampBoxVal_le clamp hRₘ _) hRₘ.le))
          _ = M₁ τ / Rₘ := integral_div Rₘ _
      have h1c : |1 - CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ rc τ r₀ θ| ≤ 1 + M₁ τ / Rₘ := by
        have := abs_sub (1 : ℝ) (CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ rc τ r₀ θ)
        linarith [show |(1 : ℝ)| = 1 by norm_num]
      rw [abs_mul, abs_of_nonneg hγ0]
      have habs_in : |Real.log (θ.1.2.1 / sₘ) * (1 - CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ rc
        τ r₀ θ) - rc τ r₀ θ| ≤
          Real.log (θ.1.2.1 / sₘ) * |1 - CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ rc τ r₀ θ| +
            |rc τ r₀ θ| := by
        calc _ ≤ |Real.log _ * _| + |_| := abs_sub _ _
          _ = _ := by rw [abs_mul, abs_of_nonneg hlog0]
      calc _ ≤ γₘ * (Real.log (θ.1.2.1 / sₘ) * |1 - CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ rc
        τ r₀ θ| + |rc τ r₀ θ|) :=
            mul_le_mul hγγ habs_in (abs_nonneg _) hγₘ.le
        _ ≤ γₘ * (Rₘ * (1 + M₁ τ / Rₘ) + |rc τ r₀ θ|) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul hlogR h1c (abs_nonneg _) hRₘ.le) le_rfl) hγₘ.le
        _ = _ := by field_simp [hRₘ.ne']
    have hint_eq : ∫ τ in (0 : ℝ)..t, Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ r τ r₀ θ =
        ∫ τ in (0 : ℝ)..t, Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ rc τ r₀ θ :=
      integral_logMeanFieldRhs_congr clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ fun τ hτ r₁ θ₁ ↦ by
        rw [uIcc_of_le ht.1] at hτ
        exact (timeClamp_of_mem ⟨hτ.1, hτ.2.trans ht.2⟩ r₁ θ₁).symm
    have hint1 :=
      (hG_cont.comp (continuous_id.prodMk (continuous_const (y := (r₀, θ))))).intervalIntegrable
        (μ := volume) 0 t
    have hint2 : IntervalIntegrable (fun τ ↦ γₘ * Rₘ + γₘ * M₁ τ + γₘ * |rc τ r₀ θ|)
        volume 0 t :=
      ((continuous_const.add (continuous_const.mul hM₁_cont)).add (continuous_const.mul
        (hrc_cont.comp
          (continuous_id.prodMk (continuous_const (y := (r₀, θ))))).abs)).intervalIntegrable 0 t
    calc |r₀ + ∫ τ in (0 : ℝ)..t, _|
        ≤ |r₀| + |∫ τ in (0 : ℝ)..t,
            Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ rc τ r₀ θ| := by
          rw [hint_eq]; exact abs_add_le _ _
      _ ≤ |r₀| + ∫ τ in (0 : ℝ)..t,
            |Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ rc τ r₀ θ| := by
          gcongr; simp_rw [intervalIntegral.integral_of_le ht.1]; exact abs_integral_le_integral_abs
      _ ≤ _ := by gcongr; exact intervalIntegral.integral_mono_on ht.1 hint1.abs hint2 hrhs_le
  have hM₁_0_eq : M₁ 0 = ∫ w, |w.1| ∂ν₀ := by
    dsimp only [M₁, rc]; refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only; rw [timeClamp_of_mem ⟨le_rfl, hT⟩, hr_sol 0 ⟨le_rfl, hT⟩]; simp
  have hM₁_int_ineq : ∀ t ∈ Icc 0 T,
      M₁ t ≤ M₁ 0 + ∫ τ in (0 : ℝ)..t, (γₘ * Rₘ + 2 * γₘ * M₁ τ) := by
    intro t ht
    have hM₁_t : M₁ t = ∫ w, |r t w.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w.2)| ∂ν₀ := by
      dsimp only [M₁, rc]; congr 1; ext w; rw [timeClamp_of_mem ht]
    rw [hM₁_t, hM₁_0_eq]
    let H : WPoint → ℝ → ℝ := fun w τ ↦
      γₘ * Rₘ + γₘ * M₁ (max 0 (min t τ)) + γₘ * |rc (max 0 (min t τ)) w.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ
        hγₘ w.2)|
    have hH_int_prod : Integrable (Function.uncurry H) (ν₀.prod (volume.restrict (Ioc 0 t))) := by
      have hae : AEStronglyMeasurable (Function.uncurry H)
          (ν₀.prod (volume.restrict (Ioc 0 t))) := by
        refine Continuous.aestronglyMeasurable ?_
        have hcl : Continuous (fun p : WPoint × ℝ ↦ max 0 (min t p.2)) := by fun_prop
        have h1 : Continuous (fun p : WPoint × ℝ ↦
            rc (max 0 (min t p.2)) p.1.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ p.1.2)) :=
          hrc_cont.comp (hcl.prodMk ((continuous_fst.comp continuous_fst).prodMk
            ((continuous_retractTheta hsₘ hRₘ hγₘ).comp
              (continuous_snd.comp continuous_fst))))
        exact (continuous_const.add (continuous_const.mul (hM₁_cont.comp hcl))).add
          (continuous_const.mul h1.abs)
      obtain ⟨M_c, hMc⟩ :=
        (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn hM₁_cont.continuousOn
      let M₀ : ℝ := max M_c 0
      have : Fact (volume (Ioc (0 : ℝ) t) < ⊤) := ⟨measure_Ioc_lt_top⟩
      refine (((integrable_const (γₘ * Rₘ + γₘ * M₀)).add
        ((integrable_weightedMoment1_of_sq hsq).const_mul (γₘ * C))).comp_fst
        (volume.restrict (Ioc 0 t))).mono' hae (Eventually.of_forall fun p ↦ ?_)
      have hτ_mem : max 0 (min t p.2) ∈ Icc 0 t := ⟨le_max_left _ _, max_le ht.1 (min_le_left _ _)⟩
      have hM₁_le : M₁ (max 0 (min t p.2)) ≤ M₀ :=
        (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hMc _ hτ_mem).trans (le_max_left _ 0))
      have hrc_le := hrc_bound (max 0 (min t p.2)) p.1.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ p.1.2)
      have hM₁_nn : 0 ≤ M₁ (max 0 (min t p.2)) := integral_nonneg fun _ ↦ abs_nonneg _
      dsimp [Function.uncurry, H]
      rw [abs_of_nonneg (by positivity [hγₘ, hRₘ, hM₁_nn])]
      nlinarith [hγₘ.le]
    have hH_eq_int : ∀ w, ∫ τ in (0 : ℝ)..t, H w τ =
        ∫ τ in (0 : ℝ)..t, (γₘ * Rₘ + γₘ * M₁ τ + γₘ * |rc τ w.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ
          w.2)|) := by
      intro w; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le ht.1] at hτ; dsimp [H]; simp [min_eq_right hτ.2, max_eq_right hτ.1]
    have hswap : ∫ w, (∫ τ in (0 : ℝ)..t, H w τ) ∂ν₀ = ∫ τ in (0 : ℝ)..t, (∫ w, H w τ ∂ν₀) := by
      simp_rw [intervalIntegral.integral_of_le ht.1]; exact integral_integral_swap hH_int_prod
    have hinner : ∀ τ ∈ uIcc 0 t, ∫ w, H w τ ∂ν₀ = γₘ * Rₘ + 2 * γₘ * M₁ τ := by
      intro τ hτ; rw [uIcc_of_le ht.1] at hτ
      have hcl : max 0 (min t τ) = τ := by simp [min_eq_right hτ.2, max_eq_right hτ.1]
      dsimp [H]; simp_rw [hcl]
      rw [integral_add (integrable_const _) ((hM₁_int τ).const_mul γₘ), integral_const,
        probReal_univ, one_smul, integral_const_mul]
      change γₘ * Rₘ + γₘ * M₁ τ + γₘ * M₁ τ = _; ring
    have hw1 : Integrable (fun w : WPoint ↦ |w.1|) ν₀ :=
      (integrable_weightedMoment1_of_sq hsq).mono' (continuous_fst.abs.aestronglyMeasurable)
        (Eventually.of_forall fun w ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; linarith)
    have hH_left : Integrable (fun w ↦ ∫ τ in (0 : ℝ)..t, H w τ) ν₀ := by
      simp_rw [intervalIntegral.integral_of_le ht.1]; exact hH_int_prod.integral_prod_left
    calc _ ≤ ∫ w, (|w.1| + ∫ τ in (0 : ℝ)..t, H w τ) ∂ν₀ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (hw1.add hH_left) (Eventually.of_forall fun w ↦ by
              dsimp only; rw [hH_eq_int]; exact hpt_ineq t ht w.1 _)
      _ = (∫ w, |w.1| ∂ν₀) + ∫ τ in (0 : ℝ)..t, (γₘ * Rₘ + 2 * γₘ * M₁ τ) := by
          rw [integral_add hw1 hH_left, hswap]; congr 1
          exact intervalIntegral.integral_congr hinner
  have hM₁_exp := integral_gronwall_le hT (by positivity [hγₘ]) hM₁_cont.continuousOn hM₁_int_ineq
  have hdiv_eq : (γₘ * Rₘ) / (2 * γₘ) = Rₘ / 2 := by field_simp [hγₘ.ne']
  have hint_w1_nn : 0 ≤ ∫ w, |w.1| ∂ν₀ := integral_nonneg fun _ ↦ abs_nonneg _
  refine ⟨fun t ht ↦ ?_, fun t ht r₀ θ ↦ ?_⟩
  · have h1 := hM₁_exp t ht; rw [hM₁_0_eq, hdiv_eq] at h1
    have h2 : M₁ t = ∫ w, |r t w.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w.2)| ∂ν₀ := by
      dsimp only [M₁, rc]; congr 1; ext w; rw [timeClamp_of_mem ht]
    rwa [← h2]
  · let A : ℝ := (∫ w, |w.1| ∂ν₀) + Rₘ / 2
    have hA_nonneg : 0 ≤ A := by dsimp [A]; positivity [hRₘ]
    let a_t : ℝ := γₘ * Rₘ + γₘ * A * Real.exp (2 * γₘ * t)
    have hu_ineq : ∀ s ∈ Icc 0 t,
        |rc s r₀ θ| ≤ |r₀| + ∫ τ in (0 : ℝ)..s, (a_t + γₘ * |rc τ r₀ θ|) := by
      intro s hs; have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      dsimp only [rc]; rw [timeClamp_of_mem hsT]
      have hint_a : IntervalIntegrable
          (fun τ ↦ γₘ * Rₘ + γₘ * M₁ τ + γₘ * |rc τ r₀ θ|) volume 0 s :=
        ((continuous_const.add (continuous_const.mul hM₁_cont)).add (continuous_const.mul
          (hrc_cont.comp
            (continuous_id.prodMk (continuous_const (y := (r₀, θ))))).abs)).intervalIntegrable 0 s
      have hint_b : IntervalIntegrable (fun τ ↦ a_t + γₘ * |rc τ r₀ θ|) volume 0 s :=
        (continuous_const.add (continuous_const.mul
          (hrc_cont.comp
            (continuous_id.prodMk (continuous_const (y := (r₀, θ))))).abs)).intervalIntegrable 0 s
      refine (hpt_ineq s hsT r₀ θ).trans
        (add_le_add_right (intervalIntegral.integral_mono_on hs.1 hint_a hint_b ?_) _)
      intro τ hτ; have hm := hM₁_exp τ ⟨hτ.1, hτ.2.trans hsT.2⟩; rw [hM₁_0_eq, hdiv_eq] at hm
      have hexp_le := Real.exp_le_exp.mpr
        (show 2 * γₘ * τ ≤ 2 * γₘ * t by nlinarith [hγₘ.le, hτ.2, hs.2])
      have hm' : M₁ τ ≤ A * Real.exp (2 * γₘ * t) - Rₘ / 2 :=
        hm.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left hexp_le hA_nonneg) _)
      dsimp [a_t]; nlinarith [hγₘ.le, hRₘ.le]
    have hgr := integral_gronwall_le ht.1 hγₘ
      (hrc_cont.comp (continuous_id.prodMk (continuous_const (y := (r₀, θ))))).abs.continuousOn
      hu_ineq t ⟨ht.1, le_rfl⟩
    change |rc t r₀ θ| ≤ _ at hgr
    dsimp only [rc] at hgr
    rw [timeClamp_of_mem ht, show a_t / γₘ = Rₘ + A * Real.exp (2 * γₘ * t) by
      dsimp [a_t]; field_simp [hγₘ.ne']] at hgr
    have hexp1 := Real.exp_le_exp.mpr (show γₘ * t ≤ γₘ * T by nlinarith [hγₘ.le, ht.2])
    have hexp2 := Real.exp_le_exp.mpr
      (show 2 * γₘ * t ≤ 2 * γₘ * T by nlinarith [hγₘ.le, ht.2])
    have hexp_prod : Real.exp (2 * γₘ * T) * Real.exp (γₘ * T) = Real.exp (3 * γₘ * T) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsub_nn : 0 ≤ Rₘ + A * Real.exp (2 * γₘ * t) := by positivity [hRₘ, hA_nonneg]
    have hgr' : |r t r₀ θ| ≤ (|r₀| + Rₘ + A * Real.exp (2 * γₘ * t)) * Real.exp (γₘ * t) := by
      linarith [show (|r₀| + (Rₘ + A * Real.exp (2 * γₘ * t))) * Real.exp (γₘ * t) =
        (|r₀| + Rₘ + A * Real.exp (2 * γₘ * t)) * Real.exp (γₘ * t) by ring]
    calc |r t r₀ θ| ≤ (|r₀| + Rₘ + A * Real.exp (2 * γₘ * t)) * Real.exp (γₘ * t) := hgr'
      _ ≤ ((1 + Rₘ) * (1 + |r₀|) + A * Real.exp (2 * γₘ * T)) * Real.exp (γₘ * T) :=
          mul_le_mul (add_le_add (by linarith [mul_nonneg hRₘ.le (abs_nonneg r₀)])
            (mul_le_mul_of_nonneg_left hexp2 hA_nonneg)) hexp1 (Real.exp_pos _).le
            (by positivity [hRₘ])
      _ = (1 + Rₘ) * Real.exp (γₘ * T) * (1 + |r₀|) + A * Real.exp (3 * γₘ * T) := by
          rw [← hexp_prod]; ring
      _ ≤ _ := by
          dsimp only [A]
          have hB : 0 ≤ (∫ (w : WPoint), |w.1| ∂ν₀ + Rₘ / 2) * Real.exp (3 * γₘ * T) := by
            positivity [hRₘ, hint_w1_nn]
          nlinarith [abs_nonneg r₀]

/-- Uniqueness of solutions to Eq. (25) on `[0, T]`. -/
theorem logMeanFieldSol_unique_on_Icc (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ) (clamp : Bool)
    {ν₀ : WMeas} [IsProbabilityMeasure ν₀] (hsq : Integrable (fun w ↦ w.1 ^ 2) ν₀)
    {T : ℝ} (hT : 0 ≤ T) {r₁ r₂ : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ}
    (hr₁_cont : Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦ r₁ p.1 p.2.1 p.2.2))
    (hr₂_cont : Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦ r₂ p.1 p.2.1 p.2.2))
    {C : ℝ} (hC : 0 ≤ C)
    (hr₁_bound : ∀ t ∈ Icc 0 T, ∀ r₀ θ, |r₁ t r₀ θ| ≤ C * (1 + |r₀|))
    (hr₂_bound : ∀ t ∈ Icc 0 T, ∀ r₀ θ, |r₂ t r₀ θ| ≤ C * (1 + |r₀|))
    (hr₁_sol : ∀ t ∈ Icc 0 T, ∀ r₀ θ,
      r₁ t r₀ θ = r₀ + ∫ τ in (0 : ℝ)..t, Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ r₁ τ r₀ θ)
    (hr₂_sol : ∀ t ∈ Icc 0 T, ∀ r₀ θ,
      r₂ t r₀ θ = r₀ + ∫ τ in (0 : ℝ)..t, Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ r₂ τ r₀ θ) :
    ∀ t ∈ Icc 0 T, ∀ r₀ θ, r₁ t r₀ θ = r₂ t r₀ θ := by
  let rc₁ := timeClamp T r₁; let rc₂ := timeClamp T r₂
  have hrc₁_cont := continuous_timeClamp T hr₁_cont
  have hrc₂_cont := continuous_timeClamp T hr₂_cont
  have hrc₁_bound := abs_timeClamp_le hT hr₁_bound
  have hrc₂_bound := abs_timeClamp_le hT hr₂_bound
  let slice : ℝ → BoundedContinuousFunction (ℝ × ThetaSet sₘ Rₘ γₘ) ℝ := fun t ↦
    { toFun := fun q ↦ (rc₁ t q.1 q.2 - rc₂ t q.1 q.2) / (1 + |q.1|)
      continuous_toFun := ((hrc₁_cont.comp (continuous_const.prodMk continuous_id)).sub
        (hrc₂_cont.comp (continuous_const.prodMk continuous_id))).div
        (by fun_prop) fun _ ↦ by positivity
      map_bounded' := by
        refine ⟨4 * C, fun q₁ q₂ ↦ ?_⟩; rw [Real.dist_eq]
        have hb : ∀ q : ℝ × ThetaSet sₘ Rₘ γₘ,
            |(rc₁ t q.1 q.2 - rc₂ t q.1 q.2) / (1 + |q.1|)| ≤ 2 * C := fun q ↦ by
          rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ 1 + |q.1|),
            div_le_iff₀ (by positivity : 0 < 1 + |q.1|)]
          calc _ ≤ |rc₁ t q.1 q.2| + |rc₂ t q.1 q.2| := abs_sub _ _
            _ ≤ C * (1 + |q.1|) + C * (1 + |q.1|) :=
                add_le_add (hrc₁_bound _ _ _) (hrc₂_bound _ _ _)
            _ = _ := by ring
        calc _ ≤ |_| + |_| := abs_sub _ _
          _ ≤ 2 * C + 2 * C := add_le_add (hb q₁) (hb q₂)
          _ = _ := by ring }
  let d : ℝ → ℝ := fun t ↦ ‖slice t‖
  have hd_diff : ∀ t r₀ θ, |rc₁ t r₀ θ - rc₂ t r₀ θ| ≤ d t * (1 + |r₀|) := fun t r₀ θ ↦ by
    have h1 : |(rc₁ t r₀ θ - rc₂ t r₀ θ) / (1 + |r₀|)| ≤ d t := by
      have hnorm := (slice t).norm_coe_le_norm (r₀, θ)
      rwa [Real.norm_eq_abs] at hnorm
    rwa [abs_div, abs_of_nonneg (by positivity : 0 ≤ 1 + |r₀|),
      div_le_iff₀ (by positivity : 0 < 1 + |r₀|)] at h1
  have hint_eq1 : ∀ t ∈ Icc 0 T, ∀ r₀ θ,
      ∫ τ in (0 : ℝ)..t, Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ r₁ τ r₀ θ = ∫ τ in (0 : ℝ)..t,
        Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ rc₁ τ r₀ θ :=
    fun t ht r₀ θ ↦ integral_logMeanFieldRhs_congr
      clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ fun τ hτ r' θ' ↦ by
      rw [uIcc_of_le ht.1] at hτ; exact (timeClamp_of_mem ⟨hτ.1, hτ.2.trans ht.2⟩ r' θ').symm
  have hint_eq2 : ∀ t ∈ Icc 0 T, ∀ r₀ θ,
      ∫ τ in (0 : ℝ)..t, Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ r₂ τ r₀ θ = ∫ τ in (0 : ℝ)..t,
        Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ rc₂ τ r₀ θ :=
    fun t ht r₀ θ ↦ integral_logMeanFieldRhs_congr
      clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ fun τ hτ r' θ' ↦ by
      rw [uIcc_of_le ht.1] at hτ; exact (timeClamp_of_mem ⟨hτ.1, hτ.2.trans ht.2⟩ r' θ').symm
  let M_lip : ℝ := 2 * γₘ * (Rₘ + C * (weightedMoment1 ν₀ + 1))
  have hM_lip_nn : 0 ≤ M_lip := by
    have := weightedMoment1_nonneg ν₀; dsimp [M_lip]; positivity [hγₘ, hRₘ]
  have hd_cont : ContinuousOn d (Icc 0 T) := by
    refine Metric.continuousOn_iff.mpr fun t₁ ht₁ ε hε ↦ ?_
    refine ⟨ε / (M_lip + 1), by positivity, fun t₂ ht₂ hdist ↦ ?_⟩
    have hnorm_sub : ‖slice t₁ - slice t₂‖ ≤ M_lip * |t₁ - t₂| := by
      rw [BoundedContinuousFunction.norm_le (by positivity)]; intro q
      change |((rc₁ t₁ q.1 q.2 - rc₂ t₁ q.1 q.2) / (1 + |q.1|)) -
        ((rc₁ t₂ q.1 q.2 - rc₂ t₂ q.1 q.2) / (1 + |q.1|))| ≤ _
      dsimp only [rc₁, rc₂]
      rw [← sub_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ 1 + |q.1|),
        div_le_iff₀ (by positivity : 0 < 1 + |q.1|), timeClamp_of_mem ht₁, timeClamp_of_mem ht₁,
        timeClamp_of_mem ht₂, timeClamp_of_mem ht₂,
        hr₁_sol t₁ ht₁, hr₂_sol t₁ ht₁, hr₁_sol t₂ ht₂, hr₂_sol t₂ ht₂,
        hint_eq1 t₁ ht₁, hint_eq1 t₂ ht₂, hint_eq2 t₁ ht₁, hint_eq2 t₂ ht₂]
      have hG₁ := continuous_Rhs
        clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ (ν := ν₀) hsq hrc₁_cont
          hrc₁_bound
      have hG₂ := continuous_Rhs
        clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ (ν := ν₀) hsq hrc₂_cont
          hrc₂_bound
      have h1a : IntervalIntegrable (fun τ ↦ Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ rc₁ τ q.1
        q.2) volume 0 t₂ :=
        (hG₁.comp (continuous_id.prodMk (continuous_const (y := q)))).intervalIntegrable 0 t₂
      have h1b : IntervalIntegrable (fun τ ↦ Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ rc₁ τ q.1
        q.2) volume t₂ t₁ :=
        (hG₁.comp (continuous_id.prodMk (continuous_const (y := q)))).intervalIntegrable t₂ t₁
      have h2a : IntervalIntegrable (fun τ ↦ Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ rc₂ τ q.1
        q.2) volume 0 t₂ :=
        (hG₂.comp (continuous_id.prodMk (continuous_const (y := q)))).intervalIntegrable 0 t₂
      have h2b : IntervalIntegrable (fun τ ↦ Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ rc₂ τ q.1
        q.2) volume t₂ t₁ :=
        (hG₂.comp (continuous_id.prodMk (continuous_const (y := q)))).intervalIntegrable t₂ t₁
      rw [← intervalIntegral.integral_add_adjacent_intervals h1a h1b,
        ← intervalIntegral.integral_add_adjacent_intervals h2a h2b]
      have hcancel : ∀ a b c d : ℝ,
          ((q.1 + (a + b)) - (q.1 + (c + d))) - ((q.1 + a) - (q.1 + c)) = b - d :=
        fun _ _ _ _ ↦ by ring
      rw [hcancel, ← Real.norm_eq_abs]
      calc ‖(∫ τ in t₂..t₁, _) - (∫ τ in t₂..t₁, _)‖
          ≤ ‖∫ τ in t₂..t₁, Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ rc₁ τ q.1 q.2‖ +
            ‖∫ τ in t₂..t₁, Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ rc₂ τ q.1 q.2‖ :=
              norm_sub_le _ _
        _ ≤ (M_lip / 2) * (1 + |q.1|) * |t₁ - t₂| + (M_lip / 2) * (1 + |q.1|) * |t₁ - t₂| :=
            add_le_add
              (intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦ by
                rw [Real.norm_eq_abs]; dsimp [M_lip]
                convert abs_Rhs_le
                  clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsq hC hrc₁_bound τ q.1 q.2 using 2; ring)
              (intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦ by
                rw [Real.norm_eq_abs]; dsimp [M_lip]
                convert abs_Rhs_le
                  clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsq hC hrc₂_bound τ q.1 q.2 using 2; ring)
        _ = _ := by ring
    rw [Real.dist_eq] at hdist ⊢
    calc |d t₂ - d t₁| ≤ ‖slice t₂ - slice t₁‖ := abs_norm_sub_norm_le _ _
      _ = ‖slice t₁ - slice t₂‖ := norm_sub_rev _ _
      _ ≤ M_lip * |t₁ - t₂| := hnorm_sub
      _ = M_lip * |t₂ - t₁| := by rw [abs_sub_comm]
      _ ≤ M_lip * (ε / (M_lip + 1)) := mul_le_mul_of_nonneg_left hdist.le hM_lip_nn
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  let K_u : ℝ := γₘ * (1 + weightedMoment1 ν₀ +
    (C / (2 * σᵣ)) * (weightedMoment1 ν₀ + weightedMoment2 ν₀))
  have hK_pos : 0 < K_u := by
    have := weightedMoment1_nonneg ν₀; have := weightedMoment2_nonneg ν₀
    dsimp [K_u]; positivity [hγₘ, hσᵣ]
  have hd_ineq : ∀ t ∈ Icc 0 T, d t ≤ 0 + ∫ τ in (0 : ℝ)..t, (0 + K_u * d τ) := by
    intro t ht; rw [zero_add]
    have hint_rhs : 0 ≤ ∫ τ in (0 : ℝ)..t, (0 + K_u * d τ) :=
      intervalIntegral.integral_nonneg ht.1 fun τ _ ↦ by
        have : 0 ≤ d τ := norm_nonneg _; positivity
    rw [BoundedContinuousFunction.norm_le hint_rhs]; intro q
    change |(rc₁ t q.1 q.2 - rc₂ t q.1 q.2) / (1 + |q.1|)| ≤ _
    dsimp only [rc₁, rc₂]
    rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ 1 + |q.1|),
      div_le_iff₀ (by positivity : 0 < 1 + |q.1|), timeClamp_of_mem ht, timeClamp_of_mem ht,
      hr₁_sol t ht, hr₂_sol t ht, hint_eq1 t ht, hint_eq2 t ht, add_sub_add_left_eq_sub]
    have hG₁ := continuous_Rhs
      clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ (ν := ν₀) hsq hrc₁_cont
        hrc₁_bound
    have hG₂ := continuous_Rhs
      clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ (ν := ν₀) hsq hrc₂_cont
        hrc₂_bound
    have hint1 : IntervalIntegrable (fun τ ↦ Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ rc₁ τ q.1
      q.2) volume 0 t :=
      (hG₁.comp (continuous_id.prodMk (continuous_const (y := q)))).intervalIntegrable 0 t
    have hint2 : IntervalIntegrable (fun τ ↦ Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ rc₂ τ q.1
      q.2) volume 0 t :=
      (hG₂.comp (continuous_id.prodMk (continuous_const (y := q)))).intervalIntegrable 0 t
    have hd_ext : Continuous (fun τ : ℝ ↦ d (max 0 (min T τ))) :=
      hd_cont.comp_continuous (by fun_prop) fun τ ↦ ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
    have hint_d : IntervalIntegrable (fun τ ↦ K_u * d τ * (1 + |q.1|)) volume 0 t := by
      have hi : IntervalIntegrable (fun τ ↦ K_u * d (max 0 (min T τ)) * (1 + |q.1|)) volume 0 t :=
        ((continuous_const.mul hd_ext).mul continuous_const).intervalIntegrable 0 t
      exact hi.congr fun τ hτ ↦ by
        rw [uIoc_of_le ht.1] at hτ
        simp [min_eq_right (hτ.2.trans ht.2), max_eq_right hτ.1.le]
    rw [← intervalIntegral.integral_sub hint1 hint2, ← intervalIntegral.integral_mul_const]
    calc |∫ τ in (0 : ℝ)..t, _|
        ≤ ∫ τ in (0 : ℝ)..t, |Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ rc₁ τ q.1 q.2 - Rhs clamp
          sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ rc₂ τ q.1 q.2| := by
          simp_rw [intervalIntegral.integral_of_le ht.1]; exact abs_integral_le_integral_abs
      _ ≤ ∫ τ in (0 : ℝ)..t, K_u * d τ * (1 + |q.1|) :=
          intervalIntegral.integral_mono_on ht.1 (hint1.sub hint2).abs hint_d fun τ _ ↦
            abs_Rhs_sub_le
              clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsq hrc₁_cont hrc₂_cont hC (norm_nonneg _)
              hrc₁_bound hrc₂_bound τ (hd_diff τ) q.1 q.2
      _ = _ := by simp only [zero_add, intervalIntegral.integral_mul_const]
  have hd_zero := integral_gronwall_le hT hK_pos hd_cont hd_ineq
  intro t ht r₀ θ
  have heq_rc := sub_eq_zero.mp (abs_nonpos_iff.mp ((hd_diff t r₀ θ).trans
    (mul_nonpos_of_nonpos_of_nonneg (by simpa using hd_zero t ht) (by positivity))))
  dsimp only [rc₁, rc₂] at heq_rc; rwa [timeClamp_of_mem ht, timeClamp_of_mem ht] at heq_rc


end

end Papers.arxiv_2207_01748
