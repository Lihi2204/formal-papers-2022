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
public import Papers.arxiv_2207_01748.MeanFieldLogFlow
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Existence and Uniqueness of the Mean-Field Flow

Formalization of Section 3.2 (and Appendix A.1 integral representation) of Della Noce and
Cournède (`arXiv:2207.01748`):

* `meanFieldCompetitionIndex`, `meanFieldRhs` — mean-field competition index and ODE (Eq. (23)).
* `existsUnique_meanFieldFlow`, `meanFieldFlow`, `meanFieldFlow_zero`, `meanFieldFlow_pos`,
  `hasDerivWithinAt_meanFieldFlow` — Theorem 1 (Eq. (23)) via the weighted Banach space
  `𝒮ℒ_{t₀,δt}`, contraction `Φ`, moment propagation, and Grönwall growth (Eq. (31)).
* `meanFieldMeasure`, `meanFieldMeasure_zero` — mean-field distribution `μ_∞(t)` (Eq. (38)).
* `meanFieldFlow_integral_eq`, `meanFieldFlow_mem_Ioo` — integral representation (Eq. (56)) and
  strict invariant bounds `sₘ < s_∞(t, s₀, θ) < S`.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2207_01748

noncomputable section


private def glueStep {sₘ Rₘ γₘ : ℝ} (t₀ : ℝ) (r r_loc : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ)
    (t r₀ : ℝ) (θ : ThetaSet sₘ Rₘ γₘ) : ℝ :=
  if t ≤ t₀ then r t r₀ θ else r_loc t (r t₀ r₀ θ) θ

private lemma glueStep_cont {sₘ Rₘ γₘ t₀ : ℝ} {r r_loc : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ}
    (hr_cont : Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦ r p.1 p.2.1 p.2.2))
    (hloc_cont : Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦ r_loc p.1 p.2.1 p.2.2))
    (hloc_t₀ : ∀ r₁ θ, r_loc t₀ r₁ θ = r₁) :
    Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦ glueStep t₀ r r_loc p.1 p.2.1 p.2.2) := by
  have hcomp :
      Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦ r_loc p.1 (r t₀ p.2.1 p.2.2) p.2.2) :=
    hloc_cont.comp (continuous_fst.prodMk
      ((hr_cont.comp (continuous_const.prodMk continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)))
  refine Continuous.if_le hr_cont hcomp (continuous_fst (X := ℝ) (Y := ℝ × ThetaSet sₘ Rₘ γₘ))
    continuous_const fun p hp ↦ ?_
  rw [hp, hloc_t₀]

private lemma glueStep_bound {sₘ Rₘ γₘ t₀ : ℝ} {r r_loc : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hr_bound : ∀ t r₀ θ, |r t r₀ θ| ≤ C * (1 + |r₀|))
    (hloc_bound : ∀ t r₀ θ, |r_loc t r₀ θ| ≤ 2 * (1 + |r₀|)) (t r₀ : ℝ) (θ : ThetaSet sₘ Rₘ γₘ) :
    |glueStep t₀ r r_loc t r₀ θ| ≤ (C + 2 * (1 + C)) * (1 + |r₀|) := by
  dsimp [glueStep]; split_ifs
  · exact (hr_bound t r₀ θ).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have h1 := hloc_bound t (r t₀ r₀ θ) θ; have h2 := hr_bound t₀ r₀ θ; nlinarith [abs_nonneg r₀]

private lemma glueStep_sol (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ) (clamp : Bool)
    {ν₀ : WMeas} [IsProbabilityMeasure ν₀] (hsq : Integrable (fun w ↦ w.1 ^ 2) ν₀)
    {t₀ t₁ δ : ℝ} (ht₀ : 0 ≤ t₀) (ht₁ : t₁ ≤ t₀ + δ)
    {r r_loc : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ}
    (hr_cont : Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦ r p.1 p.2.1 p.2.2))
    (hloc_cont : Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦ r_loc p.1 p.2.1 p.2.2))
    {C : ℝ} (hC : 0 ≤ C) (hr_bound : ∀ t r₀ θ, |r t r₀ θ| ≤ C * (1 + |r₀|))
    (hloc_bound : ∀ t r₀ θ, |r_loc t r₀ θ| ≤ 2 * (1 + |r₀|))
    (hloc_t₀ : ∀ r₁ θ, r_loc t₀ r₁ θ = r₁)
    (hr_sol : ∀ t ∈ Icc 0 t₀, ∀ r₀ θ, r t r₀ θ = r₀ + ∫ τ in (0 : ℝ)..t, Rhs clamp sₘ Rₘ σᵣ σₓ
      γₘ hsₘ hRₘ hγₘ ν₀ r τ r₀ θ)
    (hloc_sol : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ r₁ θ, r_loc t r₁ θ = r₁ + ∫ τ in t₀..t,
      Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ (Measure.map (fun w : WPoint ↦ (r t₀ w.1 (rTh sₘ Rₘ
        γₘ hsₘ hRₘ hγₘ w.2), w.2)) ν₀) r_loc τ r₁ θ) :
    ∀ t ∈ Icc 0 t₁, ∀ r₀ θ,
      glueStep t₀ r r_loc t r₀ θ =
        r₀ + ∫ τ in (0 : ℝ)..t, Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ (glueStep t₀ r r_loc) τ
          r₀ θ := by
  let φ : WPoint → WPoint := fun w ↦ (r t₀ w.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w.2), w.2)
  have hφ_meas : Measurable φ :=
    (hr_cont.comp (continuous_const.prodMk (continuous_fst.prodMk
      ((continuous_retractTheta hsₘ hRₘ hγₘ).comp
        continuous_snd)))).measurable.prodMk measurable_snd
  let ν₁ := Measure.map φ ν₀
  have : IsProbabilityMeasure ν₁ := ⟨by rw [Measure.map_apply hφ_meas MeasurableSet.univ]; simp⟩
  have hsq_ν₁ : Integrable (fun w ↦ w.1 ^ 2) ν₁ :=
    integrable_fst_sq_map sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsq hr_cont (hr_bound t₀)
  intro t ht r₀ θ
  rcases le_or_gt t t₀ with hle | hgt
  · have heq : glueStep t₀ r r_loc t r₀ θ = r t r₀ θ := ite_eq_left_iff.mpr fun h ↦ absurd hle h
    rw [heq, hr_sol t ⟨ht.1, hle⟩ r₀ θ]; congr 1
    exact integral_logMeanFieldRhs_congr clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ fun τ hτ r₁ θ₁ ↦ by
      rw [uIcc_of_le ht.1] at hτ
      exact (ite_eq_left_iff.mpr fun h ↦ absurd (hτ.2.trans hle) h).symm
  · have heq : glueStep t₀ r r_loc t r₀ θ = r_loc t (r t₀ r₀ θ) θ :=
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)
    have hδ_nn : 0 ≤ δ := by linarith [ht.2]
    rw [heq, hloc_sol t ⟨by linarith, ht.2.trans ht₁⟩ (r t₀ r₀ θ) θ,
      hr_sol t₀ ⟨ht₀, le_rfl⟩ r₀ θ, add_assoc]; congr 1
    have hG' := continuous_Rhs
      clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ (ν := ν₀) hsq
      (glueStep_cont hr_cont hloc_cont hloc_t₀) (glueStep_bound hC hr_bound hloc_bound)
    have ha :
        IntervalIntegrable (fun τ ↦ Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ (glueStep t₀ r
          r_loc) τ r₀ θ) volume 0 t₀ :=
      (hG'.comp (continuous_id.prodMk (continuous_const (y := (r₀, θ))))).intervalIntegrable
        (μ := volume) 0 t₀
    have hb :
        IntervalIntegrable (fun τ ↦ Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ (glueStep t₀ r
          r_loc) τ r₀ θ) volume t₀ t :=
      (hG'.comp (continuous_id.prodMk (continuous_const (y := (r₀, θ))))).intervalIntegrable
        (μ := volume) t₀ t
    rw [← intervalIntegral.integral_add_adjacent_intervals ha hb]; congr 1
    · exact integral_logMeanFieldRhs_congr clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ fun τ hτ r₁ θ₁ ↦ by
        rw [uIcc_of_le ht₀] at hτ
        exact (ite_eq_left_iff.mpr fun h ↦ absurd hτ.2 h).symm
    · refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hgt.le] at hτ
      have hagree_τ : ∀ r₁ θ₁, glueStep t₀ r r_loc τ r₁ θ₁ = r_loc τ (r t₀ r₁ θ₁) θ₁ :=
        fun r₁ θ₁ ↦ by
          dsimp [glueStep]; split_ifs with hle'
          · have heq' : τ = t₀ := le_antisymm hle' hτ.1; subst heq'; rw [hloc_t₀]
          · rfl
      have hidx_push : CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₁ r_loc τ (r t₀ r₀ θ) θ =
          CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ (glueStep t₀ r r_loc) τ r₀ θ := by
        dsimp only [ν₁]; rw [CIdx_def, CIdx_def, logMeanFieldCompetitionIndex_def,
          logMeanFieldCompetitionIndex_def]
        rw [integral_map hφ_meas.aemeasurable
          (integrable_logPotential_term
            clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsq_ν₁ hloc_cont hloc_bound
            τ (r t₀ r₀ θ) θ).aestronglyMeasurable]
        exact integral_congr_ae
          (Eventually.of_forall fun w' ↦ by dsimp [φ]; rw [hagree_τ, hagree_τ])
      dsimp only [ν₁, φ] at hidx_push
      rw [CIdx_def, CIdx_def] at hidx_push
      have hagree_τ0 := hagree_τ r₀ θ
      rw [hr_sol t₀ ⟨ht₀, le_rfl⟩ r₀ θ] at hidx_push hagree_τ0
      rw [Rhs_def, logMeanFieldRhs_def, Rhs_def, logMeanFieldRhs_def, hidx_push, hagree_τ0]

/-- Global existence on `[0, T]` by step-by-step gluing with uniform step size `δ_T > 0`. -/
private theorem exists_logMeanFieldSol_on_Icc (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ) (clamp : Bool)
    {ν₀ : WMeas} [IsProbabilityMeasure ν₀] (hsq : Integrable (fun w ↦ w.1 ^ 2) ν₀)
    {T : ℝ} (hT : 0 < T) :
    ∃ r : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ,
      Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦ r p.1 p.2.1 p.2.2) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t r₀ θ, |r t r₀ θ| ≤ C * (1 + |r₀|)) ∧
      (∀ t ∈ Icc 0 T, ∀ r₀ θ, r t r₀ θ = r₀ + ∫ τ in (0 : ℝ)..t, Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ
        hRₘ hγₘ ν₀ r τ r₀ θ) := by
  have hint_w1_nn : 0 ≤ ∫ w, |w.1| ∂ν₀ := integral_nonneg fun _ ↦ abs_nonneg _
  obtain ⟨A_T, hA_T_def⟩ : ∃ A_T : ℝ, A_T = (1 + Rₘ) * Real.exp (γₘ * T) +
      ((∫ w, |w.1| ∂ν₀) + Rₘ / 2) * Real.exp (3 * γₘ * T) + 1 := ⟨_, rfl⟩
  have hA_pos : 0 < A_T := by rw [hA_T_def]; positivity [hRₘ]
  obtain ⟨B₁, hB₁_def⟩ : ∃ B₁ : ℝ, B₁ = (1 + A_T) * weightedMoment1 ν₀ := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂_def⟩ : ∃ B₂ : ℝ, B₂ = (1 + A_T) ^ 2 * weightedMoment2 ν₀ := ⟨_, rfl⟩
  have hB₁ : 0 ≤ B₁ := by rw [hB₁_def]; exact mul_nonneg (by positivity) (weightedMoment1_nonneg ν₀)
  have hB₂ : 0 ≤ B₂ := by rw [hB₂_def]; exact mul_nonneg (sq_nonneg _) (weightedMoment2_nonneg ν₀)
  obtain ⟨denom, hdenom_def⟩ : ∃ denom : ℝ,
      denom = γₘ * (Rₘ + 2 * (B₁ + 1) + 2 * (1 + B₁ + (1 / σᵣ) * (B₁ + B₂))) + 1 := ⟨_, rfl⟩
  have hdenom : 0 < denom := by rw [hdenom_def]; positivity [hγₘ, hRₘ, hσᵣ]
  obtain ⟨δ, hδ_def⟩ : ∃ δ : ℝ, δ = 1 / denom := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδ_def]; positivity
  have hδ1 : γₘ * δ * (Rₘ + 2 * (B₁ + 1)) ≤ 1 := by
    have : 0 ≤ γₘ * (2 * (1 + B₁ + (1 / σᵣ) * (B₁ + B₂))) := by positivity [hγₘ, hσᵣ]
    calc γₘ * δ * (Rₘ + 2 * (B₁ + 1))
        = (γₘ * (Rₘ + 2 * (B₁ + 1))) / denom := by rw [hδ_def]; ring
      _ ≤ 1 := (div_le_one hdenom).mpr (by rw [hdenom_def]; linarith only [this])
  have hδ2 : γₘ * δ * (1 + B₁ + (1 / σᵣ) * (B₁ + B₂)) ≤ 1 / 2 := by
    have : 0 ≤ γₘ * (Rₘ + 2 * (B₁ + 1)) := by positivity [hγₘ, hRₘ]
    calc γₘ * δ * (1 + B₁ + (1 / σᵣ) * (B₁ + B₂))
        = (γₘ * (1 + B₁ + (1 / σᵣ) * (B₁ + B₂))) / denom := by rw [hδ_def]; ring
      _ ≤ 1 / 2 := (div_le_div_iff₀ hdenom (by norm_num)).mpr
          (by rw [hdenom_def]; linarith only [this])
  have hind : ∀ n : ℕ, ∃ r : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ,
      Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦ r p.1 p.2.1 p.2.2) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t r₀ θ, |r t r₀ θ| ≤ C * (1 + |r₀|)) ∧
      (∀ t ∈ Icc 0 (min T ((n : ℝ) * δ)), ∀ r₀ θ,
        r t r₀ θ = r₀ + ∫ τ in (0 : ℝ)..t, Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ r τ r₀ θ) := by
    intro n; induction n with
    | zero =>
      refine ⟨fun _ r₀ _ ↦ r₀, by fun_prop, ⟨1, zero_le_one, fun _ r₀ _ ↦ by linarith⟩, ?_⟩
      intro t ht r₀ θ; simp only [Nat.cast_zero, zero_mul, min_eq_right hT.le, mem_Icc] at ht
      have ht0 : t = 0 := le_antisymm ht.2 ht.1; subst ht0; simp
    | succ n ih =>
      obtain ⟨r, hr_cont, ⟨C, hC, hr_bound⟩, hr_sol⟩ := ih
      let t₀ : ℝ := min T ((n : ℝ) * δ); let t₁ : ℝ := min T (((n + 1 : ℕ) : ℝ) * δ)
      have ht₀_nonneg : 0 ≤ t₀ := le_min hT.le (by positivity)
      have ht₁_le_add : t₁ ≤ t₀ + δ := by
        dsimp [t₀, t₁]; push_cast
        rcases le_total T ((n : ℝ) * δ) with hle | hge
        · rw [min_eq_left hle, min_eq_left (by nlinarith)]; linarith
        · rw [min_eq_right hge]; exact (min_le_right _ _).trans (by nlinarith)
      let φ : WPoint → WPoint := fun w ↦ (r t₀ w.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w.2), w.2)
      have hφ_meas : Measurable φ :=
        (hr_cont.comp (continuous_const.prodMk (continuous_fst.prodMk
          ((continuous_retractTheta hsₘ hRₘ hγₘ).comp continuous_snd)))).measurable.prodMk
          measurable_snd
      let ν₁ : WMeas := Measure.map φ ν₀
      have : IsProbabilityMeasure ν₁ := ⟨by rw [Measure.map_apply hφ_meas MeasurableSet.univ]; simp⟩
      obtain ⟨_, hgrowth⟩ :=
        logMeanFieldSol_moment_and_growth
          sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ clamp hsq ht₀_nonneg hr_cont
          (fun t _ r₀ θ ↦ hr_bound t r₀ θ) hr_sol
      have hgrowth_A : ∀ r₀ θ, |r t₀ r₀ θ| ≤ A_T * (1 + |r₀|) := fun r₀ θ ↦ by
        have hg := hgrowth t₀ ⟨ht₀_nonneg, le_rfl⟩ r₀ θ
        have ht₀_le_T : t₀ ≤ T := min_le_left _ _
        have hexp1 := Real.exp_le_exp.mpr (show γₘ * t₀ ≤ γₘ * T by nlinarith [hγₘ.le])
        have hexp3 := Real.exp_le_exp.mpr
          (show 3 * γₘ * t₀ ≤ 3 * γₘ * T by nlinarith [hγₘ.le])
        have hA_coeff : 0 ≤ (∫ w, |w.1| ∂ν₀) + Rₘ / 2 := by positivity [hRₘ]
        have h1 : (1 + Rₘ) * Real.exp (γₘ * t₀) +
            ((∫ w, |w.1| ∂ν₀) + Rₘ / 2) * Real.exp (3 * γₘ * t₀) + 1 ≤ A_T := by
          rw [hA_T_def]; nlinarith [hRₘ.le]
        exact hg.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
      have hsq_ν₁ : Integrable (fun w ↦ w.1 ^ 2) ν₁ :=
        integrable_fst_sq_map sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsq hr_cont hgrowth_A
      have hw1_ν₁ : weightedMoment1 ν₁ ≤ B₁ := by
        rw [weightedMoment1_def]
        rw [integral_map hφ_meas.aemeasurable (f := fun w : WPoint ↦ 1 + |w.1|)
          (continuous_const.add continuous_fst.abs).aestronglyMeasurable]
        calc _ ≤ ∫ w, (1 + A_T) * (1 + |w.1|) ∂ν₀ :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity)
                ((integrable_weightedMoment1_of_sq hsq).const_mul (1 + A_T))
                (Eventually.of_forall fun w ↦ by
                  have h1 := hgrowth_A w.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w.2); linarith [abs_nonneg
                    w.1])
          _ = B₁ := by rw [integral_const_mul, ← weightedMoment1_def, ← hB₁_def]
      have hw2_ν₁ : weightedMoment2 ν₁ ≤ B₂ := by
        rw [weightedMoment2_def, integral_map hφ_meas.aemeasurable
          (f := fun w : WPoint ↦ (1 + |w.1|) ^ 2)
          ((continuous_const.add continuous_fst.abs).pow 2).aestronglyMeasurable]
        calc _ ≤ ∫ w, (1 + A_T) ^ 2 * (1 + |w.1|) ^ 2 ∂ν₀ :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
                ((integrable_weightedMoment2_of_sq hsq).const_mul ((1 + A_T) ^ 2))
                (Eventually.of_forall fun w ↦ by
                  have h1 := hgrowth_A w.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w.2)
                  have hw_nn : 0 ≤ |w.1| := abs_nonneg w.1
                  have hmul_eq : (1 + A_T) * (1 + |w.1|) = 1 + |w.1| + A_T * (1 + |w.1|) := by
                    ring
                  have h2 : 1 + |r t₀ w.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w.2)| ≤ (1 + A_T) * (1 +
                    |w.1|) := by
                    linarith only [h1, hw_nn, hmul_eq]
                  have h3 := mul_self_le_mul_self (by positivity) h2
                  dsimp only [φ]
                  calc (1 + |r t₀ w.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w.2)|) ^ 2
                      = (1 + |r t₀ w.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w.2)|) *
                          (1 + |r t₀ w.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w.2)|) := sq _
                    _ ≤ ((1 + A_T) * (1 + |w.1|)) * ((1 + A_T) * (1 + |w.1|)) := h3
                    _ = (1 + A_T) ^ 2 * (1 + |w.1|) ^ 2 := by ring)
          _ = B₂ := by rw [integral_const_mul, ← weightedMoment2_def, ← hB₂_def]
      have hb1_step : γₘ * δ * (Rₘ + 2 * (weightedMoment1 ν₁ + 1)) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (by linarith only [hw1_ν₁]) (by positivity [hγₘ])).trans hδ1
      have hb2_step : γₘ * δ * (1 + weightedMoment1 ν₁ +
          (1 / σᵣ) * (weightedMoment1 ν₁ + weightedMoment2 ν₁)) ≤ 1 / 2 := by
        have h12 := mul_le_mul_of_nonneg_left (add_le_add hw1_ν₁ hw2_ν₁)
          (one_div_nonneg.mpr hσᵣ.le)
        exact (mul_le_mul_of_nonneg_left (by linarith only [hw1_ν₁, h12])
          (by positivity [hγₘ])).trans hδ2
      obtain ⟨r_loc, hloc_cont, hloc_bound, hloc_sol⟩ :=
        exists_local_logMeanFieldSol
          sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ clamp hsq_ν₁ (t₀ := t₀) hδ hb1_step hb2_step
      have hloc_t₀ : ∀ r₁ θ, r_loc t₀ r₁ θ = r₁ := fun r₁ θ ↦ by
        rw [hloc_sol t₀ ⟨by linarith, by linarith⟩ r₁ θ, intervalIntegral.integral_same, add_zero]
      exact ⟨glueStep t₀ r r_loc, glueStep_cont hr_cont hloc_cont hloc_t₀,
        ⟨C + 2 * (1 + C), by positivity, glueStep_bound hC hr_bound hloc_bound⟩,
        glueStep_sol
          sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ clamp hsq ht₀_nonneg ht₁_le_add hr_cont hloc_cont
          hC hr_bound hloc_bound hloc_t₀ hr_sol hloc_sol⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (T / δ)
  obtain ⟨r, hr_cont, hr_bound, hr_sol⟩ := hind n
  rw [min_eq_left ((div_le_iff₀ hδ).mp hn)] at hr_sol
  exact ⟨r, hr_cont, hr_bound, hr_sol⟩

/-- Global existence and uniqueness of the logarithmic-size mean-field flow `r_∞` on `ℝ`
(`schneider_article.tex`, Eq. (25)). -/
private theorem existsUnique_logMeanFieldFlow (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ) (clamp : Bool)
    {ν₀ : WMeas} [IsProbabilityMeasure ν₀] (hsq : Integrable (fun w ↦ w.1 ^ 2) ν₀) :
    ∃! r : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ,
      Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦ r p.1 p.2.1 p.2.2) ∧
      (∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ r₀ θ, |r t r₀ θ| ≤ C * (1 + |r₀|)) ∧
      (∀ t : ℝ, t < 0 → ∀ r₀ θ, r t r₀ θ = r₀) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ r₀ θ, r t r₀ θ = r₀ + ∫ τ in (0 : ℝ)..t, Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ
        hRₘ hγₘ ν₀ r τ r₀ θ := by
  let ex (n : ℕ) := exists_logMeanFieldSol_on_Icc
    sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ clamp hsq (Nat.cast_add_one_pos n)
  let r_nat (n : ℕ) : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ := (ex n).choose
  have hr_cont (n : ℕ) :
      Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦ r_nat n p.1 p.2.1 p.2.2) :=
    (ex n).choose_spec.1
  have hr_bound (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ t r₀ θ, |r_nat n t r₀ θ| ≤ C * (1 + |r₀|) :=
    (ex n).choose_spec.2.1
  have hr_sol (n : ℕ) : ∀ t ∈ Icc 0 ((n : ℝ) + 1), ∀ r₀ θ,
      r_nat n t r₀ θ = r₀ + ∫ τ in (0 : ℝ)..t, Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ (r_nat n)
        τ r₀ θ :=
    (ex n).choose_spec.2.2
  have hr_nat0 : ∀ (n : ℕ) r₀ θ, r_nat n 0 r₀ θ = r₀ := fun n r₀ θ ↦ by
    rw [hr_sol n 0 ⟨le_rfl, by positivity⟩, intervalIntegral.integral_same, add_zero]
  have hr_compat : ∀ {m n : ℕ}, m ≤ n → ∀ {t : ℝ}, t ∈ Icc 0 ((m : ℝ) + 1) → ∀ r₀ θ,
      r_nat m t r₀ θ = r_nat n t r₀ θ := by
    intro m n hmn t ht r₀ θ
    obtain ⟨Cm, hCm, hbm⟩ := hr_bound m; obtain ⟨Cn, hCn, hbn⟩ := hr_bound n
    have hmn_r : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact logMeanFieldSol_unique_on_Icc
      sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ clamp hsq (by positivity) (hr_cont m) (hr_cont n)
      (le_max_of_le_left hCm)
      (fun τ _ r₁ θ₁ ↦ (hbm τ r₁ θ₁).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
      (fun τ _ r₁ θ₁ ↦ (hbn τ r₁ θ₁).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
      (hr_sol m) (fun τ hτ ↦ hr_sol n τ ⟨hτ.1, hτ.2.trans hmn_r⟩) t ht r₀ θ
  let r : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ := fun t r₀ θ ↦
    if t < 0 then r₀ else r_nat ⌊t⌋₊ t r₀ θ
  have hr_agree : ∀ {N : ℕ} {t : ℝ}, t ≤ (N : ℝ) + 1 → ∀ r₀ θ,
      r t r₀ θ = if t ≤ 0 then r₀ else r_nat (N + 1) t r₀ θ := by
    intro N t ht r₀ θ; dsimp only [r]
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
    · simp only [lt_self_iff_false, ↓reduceIte, le_rfl, Nat.floor_zero]
      exact hr_nat0 0 r₀ θ
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le),
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]
      have hm_le : ⌊t⌋₊ ≤ N + 1 := by
        have h1 : (⌊t⌋₊ : ℝ) ≤ (N + 1 : ℕ) := by push_cast; exact (Nat.floor_le hgt.le).trans ht
        exact Nat.cast_le.mp h1
      exact hr_compat hm_le ⟨hgt.le, (Nat.lt_floor_add_one t).le⟩ r₀ θ
  refine ⟨r, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [continuous_iff_continuousAt]; intro p₀
    let N : ℕ := ⌊|p₀.1|⌋₊ + 1
    have hp₀_lt : p₀.1 < (N : ℝ) + 1 := by
      dsimp [N]; push_cast; linarith [le_abs_self p₀.1, Nat.lt_floor_add_one |p₀.1|]
    have hcont_N : Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦
        if p.1 ≤ 0 then p.2.1 else r_nat (N + 1) p.1 p.2.1 p.2.2) :=
      Continuous.if_le (continuous_fst.comp continuous_snd) (hr_cont (N + 1))
        (continuous_fst (X := ℝ) (Y := ℝ × ThetaSet sₘ Rₘ γₘ)) continuous_const
        fun (p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ) hp ↦ by rw [hp, hr_nat0]
    refine hcont_N.continuousAt.congr ?_
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hp₀_lt] with p hp
    exact (hr_agree hp.le p.2.1 p.2.2).symm
  · intro T hT; obtain ⟨C, _, hC_b⟩ := hr_bound (⌊T⌋₊ + 1)
    refine ⟨C, fun t ht r₀ θ ↦ ?_⟩
    have ht_lt : t ≤ (⌊T⌋₊ : ℝ) + 1 := ht.2.trans (Nat.lt_floor_add_one T).le
    rw [hr_agree ht_lt]; split_ifs with h0
    · have : t = 0 := le_antisymm h0 ht.1; subst this
      simpa [hr_nat0] using hC_b 0 r₀ θ
    · exact hC_b t r₀ θ
  · intro t ht r₀ θ; exact ite_eq_left_iff.mpr fun h ↦ absurd ht h
  · intro t ht r₀ θ; let N := ⌊t⌋₊
    have ht_lt : t ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one t).le
    have heq_t : r t r₀ θ = r_nat (N + 1) t r₀ θ := by
      rw [hr_agree ht_lt]; split_ifs with h0
      · have : t = 0 := le_antisymm h0 ht; subst this; exact (hr_nat0 (N + 1) r₀ θ).symm
      · rfl
    have ht_N1 : t ≤ ((N + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    rw [heq_t, hr_sol (N + 1) t ⟨ht, ht_N1⟩ r₀ θ]; congr 1
    refine integral_logMeanFieldRhs_congr clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ fun τ hτ r₁ θ₁ ↦ ?_
    rw [uIcc_of_le ht] at hτ
    rw [hr_agree (hτ.2.trans ht_lt)]; split_ifs with h0
    · have : τ = 0 := le_antisymm h0 hτ.1; subst this; exact hr_nat0 (N + 1) r₁ θ₁
    · rfl
  · intro r' ⟨hr'_cont, hr'_b, hr'_neg, hr'_sol⟩; ext t r₀ θ
    rcases lt_or_ge t 0 with hlt | hge
    · rw [hr'_neg t hlt]; dsimp only [r]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hlt h).symm
    · obtain ⟨C₁, _, hC₁⟩ := hr_bound (⌊t⌋₊ + 1)
      obtain ⟨C₂, hC₂⟩ := hr'_b t hge
      let C := max (max C₁ C₂) 1
      have ht_lt : t ≤ (⌊t⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one t).le
      have hr_b_t : ∀ τ ∈ Icc 0 t, ∀ r₁ θ₁, |r τ r₁ θ₁| ≤ C * (1 + |r₁|) := by
        intro τ hτ r₁ θ₁; rw [hr_agree (hτ.2.trans ht_lt)]; split_ifs with h0
        · have : τ = 0 := le_antisymm h0 hτ.1; subst this
          exact (by linarith : |r₁| ≤ 1 * (1 + |r₁|)).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        · exact (hC₁ τ r₁ θ₁).trans (mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans (le_max_left _ _)) (by positivity))
      have ht_lt1 : t ≤ ((⌊t⌋₊ + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith [ht_lt]
      exact (logMeanFieldSol_unique_on_Icc sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ clamp hsq hge (by
          rw [continuous_iff_continuousAt]; intro p₀
          let M := ⌊|p₀.1|⌋₊ + 1
          have hM : p₀.1 < (M : ℝ) + 1 := by
            dsimp [M]; push_cast; linarith [le_abs_self p₀.1, Nat.lt_floor_add_one |p₀.1|]
          exact (Continuous.if_le (continuous_fst.comp continuous_snd) (hr_cont (M + 1))
            (continuous_fst (X := ℝ) (Y := ℝ × ThetaSet sₘ Rₘ γₘ)) continuous_const
            fun (p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ) hp ↦ by
              rw [hp, hr_nat0]; rfl).continuousAt.congr
            (by filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hM] with p hp
                exact (hr_agree hp.le p.2.1 p.2.2).symm))
        hr'_cont (by positivity) hr_b_t
        (fun τ hτ r₁ θ₁ ↦ (hC₂ τ hτ r₁ θ₁).trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_left _ _)) (by positivity)))
        (fun τ hτ r₁ θ₁ ↦ by
          have ha1 : r τ r₁ θ₁ = r_nat (⌊t⌋₊ + 1) τ r₁ θ₁ := by
            rw [hr_agree (hτ.2.trans ht_lt)]; split_ifs with h0
            · have : τ = 0 := le_antisymm h0 hτ.1; subst this; exact (hr_nat0 _ _ _).symm
            · rfl
          rw [ha1, hr_sol (⌊t⌋₊ + 1) τ ⟨hτ.1, hτ.2.trans ht_lt1⟩ r₁ θ₁]; congr 1
          exact integral_logMeanFieldRhs_congr
            clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ fun u hu r₂ θ₂ ↦ by
            rw [uIcc_of_le hτ.1] at hu
            rw [hr_agree ((hu.2.trans hτ.2).trans ht_lt)]; split_ifs with h0
            · have : u = 0 := le_antisymm h0 hu.1; subst this; exact hr_nat0 _ _ _
            · rfl)
        (fun τ hτ ↦ hr'_sol τ hτ.1) t ⟨hge, le_rfl⟩ r₀ θ).symm

private def logMeanFieldFlow (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ) (clamp : Bool)
    {ν₀ : WMeas} [IsProbabilityMeasure ν₀] (hsq : Integrable (fun w ↦ w.1 ^ 2) ν₀) :
    ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ :=
  (existsUnique_logMeanFieldFlow sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ clamp hsq).choose

private lemma logMeanFieldFlow_cont (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ) (clamp : Bool)
    {ν₀ : WMeas} [IsProbabilityMeasure ν₀] (hsq : Integrable (fun w ↦ w.1 ^ 2) ν₀) :
    Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦
      logMeanFieldFlow sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ clamp hsq p.1 p.2.1 p.2.2) :=
  (existsUnique_logMeanFieldFlow sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ clamp hsq).choose_spec.1.1

private lemma logMeanFieldFlow_bound (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ) (clamp : Bool)
    {ν₀ : WMeas} [IsProbabilityMeasure ν₀] (hsq : Integrable (fun w ↦ w.1 ^ 2) ν₀)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ r₀ θ, |logMeanFieldFlow
      sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ clamp hsq t r₀ θ| ≤ C * (1 + |r₀|) :=
  (existsUnique_logMeanFieldFlow sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ clamp hsq).choose_spec.1.2.1 T hT

private lemma logMeanFieldFlow_sol (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ) (clamp : Bool)
    {ν₀ : WMeas} [IsProbabilityMeasure ν₀] (hsq : Integrable (fun w ↦ w.1 ^ 2) ν₀)
    {t : ℝ} (ht : 0 ≤ t) (r₀ : ℝ) (θ : ThetaSet sₘ Rₘ γₘ) :
    logMeanFieldFlow sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ clamp hsq t r₀ θ =
      r₀ + ∫ τ in (0 : ℝ)..t, Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ (logMeanFieldFlow
        sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ clamp hsq) τ r₀ θ :=
  (existsUnique_logMeanFieldFlow
    sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ clamp hsq).choose_spec.1.2.2.2 t ht r₀ θ

private lemma logMeanFieldFlow_zero (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ) (clamp : Bool)
    {ν₀ : WMeas} [IsProbabilityMeasure ν₀] (hsq : Integrable (fun w ↦ w.1 ^ 2) ν₀)
    (r₀ : ℝ) (θ : ThetaSet sₘ Rₘ γₘ) :
    logMeanFieldFlow sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ clamp hsq 0 r₀ θ = r₀ := by
  rw [logMeanFieldFlow_sol
    sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ clamp hsq le_rfl, intervalIntegral.integral_same, add_zero]

private lemma hasDerivWithinAt_logMeanFieldFlow (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ) (clamp : Bool)
    {ν₀ : WMeas} [IsProbabilityMeasure ν₀] (hsq : Integrable (fun w ↦ w.1 ^ 2) ν₀)
    {t : ℝ} (ht : 0 ≤ t) (r₀ : ℝ) (θ : ThetaSet sₘ Rₘ γₘ) :
    HasDerivWithinAt (fun τ ↦ logMeanFieldFlow sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ clamp hsq τ r₀ θ)
      (Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ (logMeanFieldFlow
        sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ clamp hsq) t r₀ θ) (Ici 0) t := by
  obtain ⟨C, hCb⟩ := logMeanFieldFlow_bound
    sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ clamp hsq (show 0 ≤ t + 1 by linarith)
  let rc := timeClamp (t + 1) (logMeanFieldFlow sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ clamp hsq)
  have hrc_cont := continuous_timeClamp (t + 1) (logMeanFieldFlow_cont
    sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ clamp hsq)
  have hrc_b := abs_timeClamp_le (show 0 ≤ t + 1 by linarith) hCb
  have hG_cont := continuous_Rhs
    clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ (ν := ν₀) hsq hrc_cont hrc_b
  have hd : HasDerivAt (fun τ ↦ r₀ + ∫ s in (0 : ℝ)..τ, Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀
    rc s r₀ θ)
      (Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ rc t r₀ θ) t :=
    (hasDerivAt_integral_of_continuous
      (hG_cont.comp (continuous_id.prodMk (continuous_const (y := (r₀, θ))))) 0 t).const_add r₀
  have heq_t : Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ rc t r₀ θ = Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ
    hRₘ hγₘ ν₀ (logMeanFieldFlow
    sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ clamp hsq) t r₀ θ :=
    logMeanFieldRhs_congr
      clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ (timeClamp_of_mem ⟨ht, by linarith⟩ r₀ θ) fun w' ↦
      timeClamp_of_mem ⟨ht, by linarith⟩ w'.1 _
  rw [heq_t] at hd
  refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show t < t + 1 by linarith)),
      self_mem_nhdsWithin] with τ hτ_lt hτ_ge
    rw [logMeanFieldFlow_sol sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ clamp hsq hτ_ge r₀ θ]; congr 1
    exact integral_logMeanFieldRhs_congr clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ fun s hs r₁ θ₁ ↦ by
      rw [uIcc_of_le hτ_ge] at hs
      exact (timeClamp_of_mem ⟨hs.1, hs.2.trans hτ_lt.le⟩ r₁ θ₁).symm
  · rw [logMeanFieldFlow_sol sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ clamp hsq ht r₀ θ]; congr 1
    exact integral_logMeanFieldRhs_congr clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ fun s hs r₁ θ₁ ↦ by
      rw [uIcc_of_le ht] at hs
      exact (timeClamp_of_mem ⟨hs.1, hs.2.trans (by linarith)⟩ r₁ θ₁).symm

/-! ### Theorem 1 (Eq. (23)), mean-field measure (Eq. (38)), and invariant bounds -/

/-- Mean-field competition index `𝒞(s, t, s₀, θ)` (`schneider_article.tex`, Eq. (23)). -/
@[expose, nolint defsWithUnderscore]
def meanFieldCompetitionIndex (sₘ Rₘ σᵣ σₓ : ℝ)
    (μ₀ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ))
    (s : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ × ℝ → ℝ)
    (t s₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) : ℝ :=
  ∫ z', competitionPotential sₘ Rₘ σᵣ σₓ (s t s₀ θ) (s t z'.1 z'.2) ‖θ.1 - z'.2.1‖
    ∂(μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ))

lemma meanFieldCompetitionIndex_def (sₘ Rₘ σᵣ σₓ : ℝ)
    (μ₀ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ))
    (s : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ × ℝ → ℝ)
    (t s₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) :
    meanFieldCompetitionIndex sₘ Rₘ σᵣ σₓ μ₀ s t s₀ θ =
      ∫ z', competitionPotential sₘ Rₘ σᵣ σₓ (s t s₀ θ) (s t z'.1 z'.2) ‖θ.1 - z'.2.1‖
        ∂(μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)) :=
  rfl

/-- Right-hand side of the mean-field size ODE (`schneider_article.tex`, Eq. (23)). -/
@[expose, nolint defsWithUnderscore]
def meanFieldRhs (sₘ Rₘ σᵣ σₓ : ℝ)
    (μ₀ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ))
    (s : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ × ℝ → ℝ)
    (t s₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) : ℝ :=
  θ.2.2 * s t s₀ θ *
    (Real.log (θ.2.1 / sₘ) * (1 - meanFieldCompetitionIndex sₘ Rₘ σᵣ σₓ μ₀ s t s₀ θ) -
      Real.log (s t s₀ θ / sₘ))

lemma meanFieldRhs_def (sₘ Rₘ σᵣ σₓ : ℝ)
    (μ₀ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ))
    (s : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ × ℝ → ℝ)
    (t s₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) :
    meanFieldRhs sₘ Rₘ σᵣ σₓ μ₀ s t s₀ θ =
      θ.2.2 * s t s₀ θ *
        (Real.log (θ.2.1 / sₘ) * (1 - meanFieldCompetitionIndex sₘ Rₘ σᵣ σₓ μ₀ s t s₀ θ) -
          Real.log (s t s₀ θ / sₘ)) :=
  rfl

private lemma rTh_eq_mk (sₘ Rₘ _σᵣ _σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (_hσᵣ : 0 < _σᵣ) (hγₘ : 0 < γₘ) {θ : EuclideanSpace ℝ (Fin 2) ×
      ℝ × ℝ}
    (hθ : θ ∈ ThetaSet sₘ Rₘ γₘ) :
    rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ θ = ⟨θ, hθ⟩ :=
  retractTheta_of_mem hsₘ hRₘ hγₘ hθ

private lemma meanFieldCompetitionIndex_eq_log (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ)
    {μ₀ : ProbabilityMeasure WPoint}
    (hsupp : ∀ᵐ z ∂(μ₀ : Measure WPoint), 0 < z.1 ∧ z.2 ∈ ThetaSet sₘ Rₘ γₘ)
    {r : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ}
    (hr_cont : Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦ r p.1 p.2.1 p.2.2))
    {s : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ × ℝ → ℝ}
    (hs_eq : ∀ {t s₀ : ℝ}, 0 ≤ t → 0 < s₀ → ∀ {θ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ},
      (hθ : θ ∈ ThetaSet sₘ Rₘ γₘ) →
      s t s₀ θ = sₘ * Real.exp (r t (Real.log (s₀ / sₘ)) ⟨θ, hθ⟩))
    {t s₀ : ℝ} (ht : 0 ≤ t) (hs₀ : 0 < s₀) {θ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ}
    (hθ : θ ∈ ThetaSet sₘ Rₘ γₘ) :
    meanFieldCompetitionIndex sₘ Rₘ σᵣ σₓ μ₀ s t s₀ θ =
      CIdx false sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ (logInitialMeasure sₘ μ₀) r t (Real.log (s₀ / sₘ))
        ⟨θ, hθ⟩ := by
  rw [meanFieldCompetitionIndex_def, CIdx_def, logMeanFieldCompetitionIndex_def,
    logInitialMeasure_def]
  have hae : AEStronglyMeasurable (fun w' : WPoint ↦
      logCompetitionPotential Rₘ σᵣ σₓ (r t (Real.log (s₀ / sₘ)) ⟨θ, hθ⟩)
        (clampBoxVal false Rₘ (r t w'.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w'.2))) ‖θ.1 - w'.2.1‖)
      (Measure.map (fun z : WPoint ↦ (Real.log (z.1 / sₘ), z.2)) μ₀) := by
    refine Continuous.aestronglyMeasurable ?_
    have h1 : Continuous (fun w' : WPoint ↦
        clampBoxVal false Rₘ (r t w'.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w'.2))) :=
      (continuous_clampBoxVal false Rₘ).comp (hr_cont.comp (continuous_const.prodMk
        (continuous_fst.prodMk ((continuous_retractTheta hsₘ hRₘ hγₘ).comp continuous_snd))))
    simp only [logCompetitionPotential_def]
    exact (h1.div (by fun_prop) fun _ ↦ by positivity [hRₘ]).mul (continuous_const.add
      (Real.continuous_tanh.comp ((h1.sub continuous_const).div_const σᵣ)))
  rw [integral_map (measurable_logCoords sₘ).aemeasurable hae]
  refine integral_congr_ae ?_
  filter_upwards [hsupp] with z' ⟨hz₁, hz₂⟩
  rw [clampBoxVal_def]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hs_eq ht hs₀ hθ, hs_eq ht hz₁ hz₂, rTh_eq_mk sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hz₂]
  exact competitionPotential_eq_logCompetitionPotential hsₘ Rₘ σᵣ σₓ _ _ _

private lemma meanFieldRhs_eq_log (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ)
    {μ₀ : ProbabilityMeasure WPoint}
    (hsupp : ∀ᵐ z ∂(μ₀ : Measure WPoint), 0 < z.1 ∧ z.2 ∈ ThetaSet sₘ Rₘ γₘ)
    {r : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ}
    (hr_cont : Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦ r p.1 p.2.1 p.2.2))
    {s : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ × ℝ → ℝ}
    (hs_eq : ∀ {t s₀ : ℝ}, 0 ≤ t → 0 < s₀ → ∀ {θ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ},
      (hθ : θ ∈ ThetaSet sₘ Rₘ γₘ) →
      s t s₀ θ = sₘ * Real.exp (r t (Real.log (s₀ / sₘ)) ⟨θ, hθ⟩))
    {t s₀ : ℝ} (ht : 0 ≤ t) (hs₀ : 0 < s₀) {θ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ}
    (hθ : θ ∈ ThetaSet sₘ Rₘ γₘ) :
    meanFieldRhs sₘ Rₘ σᵣ σₓ μ₀ s t s₀ θ =
      s t s₀ θ * Rhs false sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ (logInitialMeasure sₘ μ₀) r t (Real.log
        (s₀ / sₘ)) ⟨θ, hθ⟩ := by
  rw [meanFieldRhs_def, Rhs_def, logMeanFieldRhs_def]
  rw [meanFieldCompetitionIndex_eq_log
    sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsupp hr_cont hs_eq ht hs₀ hθ, hs_eq ht hs₀ hθ,
    mul_div_cancel_left₀ _ hsₘ.ne', Real.log_exp]
  ring

private def meanFieldFlowCand (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ) {μ₀ : ProbabilityMeasure WPoint}
    (hμ₀_int : Integrable (fun z : WPoint ↦ (Real.log (z.1 / sₘ)) ^ 2) μ₀)
    (t s₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) : ℝ := by
  classical
  exact if h : 0 ≤ t ∧ 0 < s₀ ∧ θ ∈ ThetaSet sₘ Rₘ γₘ then
    sₘ * Real.exp (logMeanFieldFlow
      sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ false (logInitialMeasure_sq_integrable sₘ hμ₀_int)
      t (Real.log (s₀ / sₘ)) ⟨θ, h.2.2⟩)
  else s₀

private lemma meanFieldFlowCand_spec (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ) {μ₀ : ProbabilityMeasure WPoint}
    (hsupp : ∀ᵐ z ∂(μ₀ : Measure WPoint), 0 < z.1 ∧ z.2 ∈ ThetaSet sₘ Rₘ γₘ)
    (hμ₀_int : Integrable (fun z : WPoint ↦ (Real.log (z.1 / sₘ)) ^ 2) μ₀) :
    let s := meanFieldFlowCand sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hμ₀_int
    ContinuousOn (fun p : ℝ × ℝ × (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) ↦ s p.1 p.2.1 p.2.2)
      (Ici 0 ×ˢ (Ioi 0 ×ˢ ThetaSet sₘ Rₘ γₘ)) ∧
    (∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ s₀ θ, 0 < s₀ → θ ∈ ThetaSet sₘ Rₘ γₘ →
      |Real.log (s t s₀ θ / sₘ)| ≤ C * (1 + |Real.log (s₀ / sₘ)|)) ∧
    (∀ s₀ θ, 0 < s₀ → θ ∈ ThetaSet sₘ Rₘ γₘ → ∀ t ≥ 0, 0 < s t s₀ θ) ∧
    (∀ s₀ θ, 0 < s₀ → θ ∈ ThetaSet sₘ Rₘ γₘ → s 0 s₀ θ = s₀) ∧
    (∀ s₀ θ, 0 < s₀ → θ ∈ ThetaSet sₘ Rₘ γₘ → ∀ t ≥ 0,
      HasDerivWithinAt (fun τ ↦ s τ s₀ θ)
        (meanFieldRhs sₘ Rₘ σᵣ σₓ μ₀ s t s₀ θ) (Ici 0) t) ∧
    (∀ t s₀ θ, ¬(0 ≤ t ∧ 0 < s₀ ∧ θ ∈ ThetaSet sₘ Rₘ γₘ) → s t s₀ θ = s₀) := by
  intro s
  let hsq := logInitialMeasure_sq_integrable sₘ hμ₀_int
  let r := logMeanFieldFlow sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ false hsq
  have hs_dom : ∀ {t s₀ : ℝ}, 0 ≤ t → 0 < s₀ → ∀ {θ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ},
      (hθ : θ ∈ ThetaSet sₘ Rₘ γₘ) →
      s t s₀ θ = sₘ * Real.exp (r t (Real.log (s₀ / sₘ)) ⟨θ, hθ⟩) := by
    intro t s₀ ht hs₀ θ hθ; dsimp only [s]; rw [meanFieldFlowCand]
    split_ifs with h
    · rfl
    · exact absurd ⟨ht, hs₀, hθ⟩ h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hcont_aux : ContinuousOn (fun p : ℝ × ℝ × (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) ↦
        sₘ * Real.exp (logMeanFieldFlow
          sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ false hsq p.1 (Real.log (p.2.1 / sₘ)) (rTh sₘ Rₘ γₘ hsₘ
            hRₘ hγₘ p.2.2)))
        (Ici 0 ×ˢ (Ioi 0 ×ˢ ThetaSet sₘ Rₘ γₘ)) := by
      refine ContinuousOn.mul continuousOn_const (Real.continuous_exp.comp_continuousOn ?_)
      have hdiv_ne : ∀ p ∈ (Ici (0 : ℝ) ×ˢ (Ioi (0 : ℝ) ×ˢ ThetaSet sₘ Rₘ γₘ)),
          p.2.1 / sₘ ≠ 0 := fun p hp ↦ (div_pos hp.2.1 hsₘ).ne'
      exact (logMeanFieldFlow_cont sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ false hsq).comp_continuousOn
        (continuousOn_fst.prodMk (ContinuousOn.prodMk
          (Real.continuousOn_log.comp
            ((continuous_fst.comp continuous_snd).continuousOn.div_const sₘ) hdiv_ne)
          ((continuous_retractTheta hsₘ hRₘ hγₘ).comp
            (continuous_snd.comp continuous_snd)).continuousOn))
    refine hcont_aux.congr fun p hp ↦ ?_
    obtain ⟨hp1, hp2, hp3⟩ := hp
    dsimp only
    rw [hs_dom hp1 hp2 hp3, rTh_eq_mk sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hp3]
  · intro T hT
    obtain ⟨C, hCb⟩ :=
      logMeanFieldFlow_bound sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ false hsq hT
    refine ⟨C, fun t ht s₀ θ hs₀ hθ ↦ ?_⟩
    rw [hs_dom ht.1 hs₀ hθ, mul_div_cancel_left₀ _ hsₘ.ne', Real.log_exp]
    exact hCb t ht (Real.log (s₀ / sₘ)) ⟨θ, hθ⟩
  · intro s₀ θ hs₀ hθ t ht; rw [hs_dom ht hs₀ hθ]; positivity [hsₘ]
  · intro s₀ θ hs₀ hθ
    rw [hs_dom le_rfl hs₀ hθ]; dsimp only [r]
    rw [logMeanFieldFlow_zero, Real.exp_log (div_pos hs₀ hsₘ),
      mul_div_cancel₀ _ hsₘ.ne']
  · intro s₀ θ hs₀ hθ t ht
    have hdrv :=
      ((hasDerivWithinAt_logMeanFieldFlow sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ false hsq ht
        (Real.log (s₀ / sₘ)) ⟨θ, hθ⟩).exp).const_mul sₘ
    have heq_f : (fun τ ↦ sₘ * Real.exp (r τ (Real.log (s₀ / sₘ)) ⟨θ, hθ⟩)) =ᶠ[𝓝[Ici 0] t]
        fun τ ↦ s τ s₀ θ := by
      filter_upwards [self_mem_nhdsWithin] with τ hτ; exact (hs_dom hτ hs₀ hθ).symm
    have hval : sₘ * (Real.exp (r t (Real.log (s₀ / sₘ)) ⟨θ, hθ⟩) *
        Rhs false sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ (logInitialMeasure sₘ μ₀) r t (Real.log (s₀ / sₘ))
          ⟨θ, hθ⟩) =
        meanFieldRhs sₘ Rₘ σᵣ σₓ μ₀ s t s₀ θ := by
      rw [meanFieldRhs_eq_log
        sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsupp (logMeanFieldFlow_cont sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ
          hγₘ false hsq)
        (fun {t' s₁} ht' hs₁ {θ₁} hθ₁ ↦ hs_dom ht' hs₁ hθ₁) ht hs₀ hθ,
        hs_dom ht hs₀ hθ]; ring
    rw [hval] at hdrv; exact hdrv.congr_of_eventuallyEq heq_f.symm (hs_dom ht hs₀ hθ)
  · intro t s₀ θ hnot; dsimp only [s]; rw [meanFieldFlowCand]; split_ifs; rfl

/-- **Theorem 1** (`schneider_article.tex`, Eq. (23)): global existence and uniqueness of the
mean-field flow `s_∞(t, s₀, θ) = sₘ exp(r_∞(t, log(s₀ / sₘ), θ))` on `[0, ∞) × (0, ∞) × Θ`. -/
theorem existsUnique_meanFieldFlow {sₘ Rₘ σᵣ σₓ γₘ : ℝ}
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ)
    {μ₀ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    (hsupp : ∀ᵐ z ∂(μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)),
      0 < z.1 ∧ z.2 ∈ ThetaSet sₘ Rₘ γₘ)
    (hμ₀_int : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
      (Real.log (z.1 / sₘ)) ^ 2) μ₀) :
    ∃! s : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ × ℝ → ℝ,
      ContinuousOn (fun p : ℝ × ℝ × (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) ↦ s p.1 p.2.1 p.2.2)
        (Ici 0 ×ˢ (Ioi 0 ×ˢ ThetaSet sₘ Rₘ γₘ)) ∧
      (∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ s₀ θ, 0 < s₀ → θ ∈ ThetaSet sₘ Rₘ γₘ →
        |Real.log (s t s₀ θ / sₘ)| ≤ C * (1 + |Real.log (s₀ / sₘ)|)) ∧
      (∀ s₀ θ, 0 < s₀ → θ ∈ ThetaSet sₘ Rₘ γₘ → ∀ t ≥ 0, 0 < s t s₀ θ) ∧
      (∀ s₀ θ, 0 < s₀ → θ ∈ ThetaSet sₘ Rₘ γₘ → s 0 s₀ θ = s₀) ∧
      (∀ s₀ θ, 0 < s₀ → θ ∈ ThetaSet sₘ Rₘ γₘ → ∀ t ≥ 0,
        HasDerivWithinAt (fun τ ↦ s τ s₀ θ) (meanFieldRhs sₘ Rₘ σᵣ σₓ μ₀ s t s₀ θ) (Ici 0) t) ∧
      (∀ t s₀ θ, ¬(0 ≤ t ∧ 0 < s₀ ∧ θ ∈ ThetaSet sₘ Rₘ γₘ) → s t s₀ θ = s₀) := by
  let hsq := logInitialMeasure_sq_integrable sₘ hμ₀_int
  let r := logMeanFieldFlow sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ false hsq
  let s := meanFieldFlowCand sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hμ₀_int
  have hs_dom : ∀ {t s₀ : ℝ}, 0 ≤ t → 0 < s₀ → ∀ {θ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ},
      (hθ : θ ∈ ThetaSet sₘ Rₘ γₘ) →
      s t s₀ θ = sₘ * Real.exp (r t (Real.log (s₀ / sₘ)) ⟨θ, hθ⟩) := by
    intro t s₀ ht hs₀ θ hθ; dsimp only [s, meanFieldFlowCand]
    split_ifs with h
    · rfl
    · exact absurd ⟨ht, hs₀, hθ⟩ h
  refine ⟨s, meanFieldFlowCand_spec sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsupp hμ₀_int, ?_⟩
  intro s' ⟨hs'_cont, hs'_b, hs'_pos, hs'_zero, hs'_deriv, hs'_out⟩
  let r' : ℝ → ℝ → ThetaSet sₘ Rₘ γₘ → ℝ := fun t r₀ θ ↦
    if t < 0 then r₀ else Real.log (s' t (sₘ * Real.exp r₀) θ.1 / sₘ)
  have hr'_dom : ∀ {t : ℝ}, 0 ≤ t → ∀ (r₀ : ℝ) (θ : ThetaSet sₘ Rₘ γₘ),
      s' t (sₘ * Real.exp r₀) θ.1 = sₘ * Real.exp (r' t r₀ θ) := by
    intro t ht r₀ θ; dsimp [r']; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)]
    have hpos := hs'_pos (sₘ * Real.exp r₀) θ.1 (by positivity) θ.2 t ht
    rw [Real.exp_log (div_pos hpos hsₘ)]
    exact (mul_div_cancel₀ _ hsₘ.ne').symm
  have hr'_cont : Continuous (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦ r' p.1 p.2.1 p.2.2) := by
    have hmap_cont : ContinuousOn (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦
        (p.1, sₘ * Real.exp p.2.1, (p.2.2 : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)))
        (Ici 0 ×ˢ (univ ×ˢ univ)) := by fun_prop
    have hmap_to : MapsTo (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦
        (p.1, sₘ * Real.exp p.2.1, (p.2.2 : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)))
        (Ici 0 ×ˢ (univ ×ˢ univ)) (Ici 0 ×ˢ (Ioi 0 ×ˢ ThetaSet sₘ Rₘ γₘ)) :=
      fun q hq ↦ ⟨hq.1, mul_pos hsₘ (Real.exp_pos _), q.2.2.2⟩
    have hcont_pos : ContinuousOn (fun p : ℝ × ℝ × ThetaSet sₘ Rₘ γₘ ↦
        Real.log (s' p.1 (sₘ * Real.exp p.2.1) p.2.2.1 / sₘ))
        (Ici 0 ×ˢ (univ ×ˢ univ)) :=
      Real.continuousOn_log.comp
        ((hs'_cont.comp hmap_cont hmap_to).div_const sₘ) fun p hp ↦
          (div_pos (hs'_pos _ _ (mul_pos hsₘ (Real.exp_pos _)) p.2.2.2 p.1 hp.1) hsₘ).ne'
    have huniv : (Iic (0 : ℝ) ×ˢ (univ ×ˢ univ) : Set (ℝ × ℝ × ThetaSet sₘ Rₘ γₘ)) ∪
        (Ici 0 ×ˢ (univ ×ˢ univ)) = univ := by ext p; simp [le_total p.1 0]
    rw [← continuousOn_univ, ← huniv]
    refine ContinuousOn.union_of_isClosed
      ((continuous_fst.comp continuous_snd).continuousOn.congr fun p hp ↦ by
        dsimp [r']; rcases lt_or_eq_of_le hp.1 with hlt | heq
        · exact ite_eq_left_iff.mpr fun h ↦ absurd hlt h
        · simp [heq, hs'_zero _ _ (mul_pos hsₘ (Real.exp_pos _)) p.2.2.2,
            mul_div_cancel_left₀ _ hsₘ.ne'])
      (hcont_pos.congr fun p hp ↦ by
        dsimp [r']; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hp.1))
      (isClosed_Iic.prod (isClosed_univ.prod isClosed_univ))
      (isClosed_Ici.prod (isClosed_univ.prod isClosed_univ))
  have hr'_b : ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ r₀ θ, |r' t r₀ θ| ≤ C * (1 + |r₀|) := by
    intro T hT; obtain ⟨C, hCb⟩ := hs'_b T hT
    refine ⟨C, fun t ht r₀ θ ↦ ?_⟩
    dsimp [r']; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht.1)]
    have h1 := hCb t ht (sₘ * Real.exp r₀) θ.1 (by positivity) θ.2
    rwa [mul_div_cancel_left₀ _ hsₘ.ne', Real.log_exp] at h1
  have hr'_sol : ∀ t : ℝ, 0 ≤ t → ∀ r₀ θ,
      r' t r₀ θ = r₀ + ∫ τ in (0 : ℝ)..t, Rhs false sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ
        (logInitialMeasure sₘ μ₀) r' τ r₀ θ := by
    intro t ht r₀ θ; let s₀ := sₘ * Real.exp r₀
    have hs₀ : 0 < s₀ := by positivity
    have hr₀ : Real.log (s₀ / sₘ) = r₀ := by simp [s₀, mul_div_cancel_left₀ _ hsₘ.ne']
    obtain ⟨C_t, hCb_t⟩ := hr'_b t ht
    let rc' := timeClamp t r'
    have hrc'_cont := continuous_timeClamp t hr'_cont
    have hrc'_b := abs_timeClamp_le ht hCb_t
    have hdrv : ∀ τ ∈ Icc (0 : ℝ) t, HasDerivWithinAt (fun u ↦ r' u r₀ θ)
        (Rhs false sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ (logInitialMeasure sₘ μ₀) r' τ r₀ θ) (Ioi τ) τ := by
      intro τ hτ
      have hd1 := ((hs'_deriv s₀ θ.1 hs₀ θ.2 τ hτ.1).div_const sₘ).log
        (div_pos (hs'_pos s₀ θ.1 hs₀ θ.2 τ hτ.1) hsₘ).ne'
      have heq_u : (fun u ↦ Real.log (s' u s₀ θ.1 / sₘ)) =ᶠ[𝓝[Ici 0] τ] fun u ↦ r' u r₀ θ := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        dsimp [r']; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hu)]
      have hval : meanFieldRhs sₘ Rₘ σᵣ σₓ μ₀ s' τ s₀ θ.1 / sₘ / (s' τ s₀ θ.1 / sₘ) =
          Rhs false sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ (logInitialMeasure sₘ μ₀) r' τ r₀ θ := by
        have hs'_eq_u : ∀ {u s₁ : ℝ}, 0 ≤ u → 0 < s₁ → ∀ {θ₁ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ},
            (hθ₁ : θ₁ ∈ ThetaSet sₘ Rₘ γₘ) →
            s' u s₁ θ₁ = sₘ * Real.exp (r' u (Real.log (s₁ / sₘ)) ⟨θ₁, hθ₁⟩) := by
          intro u s₁ hu hs₁ θ₁ hθ₁
          have h1 := hr'_dom hu (Real.log (s₁ / sₘ)) ⟨θ₁, hθ₁⟩
          rwa [Real.exp_log (div_pos hs₁ hsₘ), mul_div_cancel₀ _ hsₘ.ne'] at h1
        have hmr := meanFieldRhs_eq_log sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsupp hr'_cont
          (fun {u s₁} hu hs₁ {θ₁} hθ₁ ↦ hs'_eq_u hu hs₁ hθ₁) hτ.1 hs₀ θ.2
        rw [hmr, hr₀]
        have hpos := hs'_pos s₀ θ.1 hs₀ θ.2 τ hτ.1
        field_simp [hpos.ne', hsₘ.ne']
      rw [hval] at hd1
      exact (hd1.congr_of_eventuallyEq heq_u.symm
        (by dsimp [r']; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hτ.1))).mono
        (Ioi_subset_Ici hτ.1)
    have hint_rc' : IntervalIntegrable (fun τ ↦
        Rhs false sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ (logInitialMeasure sₘ μ₀) rc' τ r₀ θ) volume 0 t :=
      ((continuous_Rhs
        false sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ (ν := logInitialMeasure
          sₘ μ₀) hsq hrc'_cont hrc'_b).comp
        (continuous_id.prodMk (continuous_const (y := (r₀, θ))))).intervalIntegrable 0 t
    have hint_eq := integral_logMeanFieldRhs_congr
      false sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ (ν := logInitialMeasure sₘ μ₀)
      (ρ₁ := rc') (ρ₂ := r') (a := 0) (b := t) (r₀ := r₀) (θ := θ) fun τ hτ r₁ θ₁ ↦
        timeClamp_of_mem (uIcc_of_le ht ▸ hτ) r₁ θ₁
    have hint_r' : IntervalIntegrable (fun τ ↦
        Rhs false sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ (logInitialMeasure sₘ μ₀) r' τ r₀ θ) volume 0 t :=
      hint_rc'.congr fun τ hτ ↦ by
        rw [uIoc_of_le ht] at hτ
        dsimp only [rc']
        exact logMeanFieldRhs_congr
          false sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ (timeClamp_of_mem ⟨hτ.1.le, hτ.2⟩ r₀ θ) fun w' ↦
          timeClamp_of_mem ⟨hτ.1.le, hτ.2⟩ w'.1 _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
      (hr'_cont.comp (continuous_id.prodMk (continuous_const (y := (r₀, θ))))).continuousOn
      (fun τ hτ ↦ hdrv τ (Ioo_subset_Icc_self hτ))
      hint_r'
    dsimp only [Function.comp_apply, id_eq] at hftc
    have hr'0 : r' 0 r₀ θ = r₀ := by
      dsimp [r']
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0), hs'_zero s₀ θ.1 hs₀ θ.2]
      exact hr₀
    linarith
  have hr'_eq : r' = r := (existsUnique_logMeanFieldFlow
    sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ false hsq).unique
    ⟨hr'_cont, hr'_b, fun t ht _ _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h, hr'_sol⟩
    (existsUnique_logMeanFieldFlow sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ false hsq).choose_spec.1
  ext t s₀ θ
  classical
  by_cases hdom : 0 ≤ t ∧ 0 < s₀ ∧ θ ∈ ThetaSet sₘ Rₘ γₘ
  · have h1 := hr'_dom hdom.1 (Real.log (s₀ / sₘ)) ⟨θ, hdom.2.2⟩
    rw [Real.exp_log (div_pos hdom.2.1 hsₘ), mul_div_cancel₀ _ hsₘ.ne', hr'_eq] at h1
    rw [h1, hs_dom hdom.1 hdom.2.1 hdom.2.2]
  · rw [hs'_out t s₀ θ hdom]; dsimp only [s]; rw [meanFieldFlowCand, dite_eq_right hdom]

/-- The unique global mean-field flow `s_∞(t, s₀, θ)` (`schneider_article.tex`, Theorem 1). -/
@[expose, nolint defsWithUnderscore]
def meanFieldFlow (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ)
    {μ₀ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    (hsupp : ∀ᵐ z ∂(μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)),
      0 < z.1 ∧ z.2 ∈ ThetaSet sₘ Rₘ γₘ)
    (hμ₀_int : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
      (Real.log (z.1 / sₘ)) ^ 2) μ₀)
    (t s₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) : ℝ :=
  (existsUnique_meanFieldFlow (σₓ := σₓ) hsₘ hRₘ hσᵣ hγₘ hsupp hμ₀_int).choose t s₀ θ

private lemma meanFieldFlow_eq_exp {sₘ Rₘ σᵣ σₓ γₘ : ℝ}
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ)
    {μ₀ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    (hsupp : ∀ᵐ z ∂(μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)),
      0 < z.1 ∧ z.2 ∈ ThetaSet sₘ Rₘ γₘ)
    (hμ₀_int : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
      (Real.log (z.1 / sₘ)) ^ 2) μ₀)
    {t s₀ : ℝ} (ht : 0 ≤ t) (hs₀ : 0 < s₀) {θ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ}
    (hθ : θ ∈ ThetaSet sₘ Rₘ γₘ) :
    meanFieldFlow sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsupp hμ₀_int t s₀ θ =
      sₘ * Real.exp (logMeanFieldFlow sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ false
        (logInitialMeasure_sq_integrable sₘ hμ₀_int) t (Real.log (s₀ / sₘ)) ⟨θ, hθ⟩) := by
  have hchoose :=
    (existsUnique_meanFieldFlow (σₓ := σₓ) hsₘ hRₘ hσᵣ hγₘ hsupp hμ₀_int).choose_spec.2
      (meanFieldFlowCand
        sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hμ₀_int) (meanFieldFlowCand_spec sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ
          hσᵣ hγₘ hsupp hμ₀_int)
  change (existsUnique_meanFieldFlow (σₓ := σₓ) hsₘ hRₘ hσᵣ hγₘ hsupp hμ₀_int).choose t s₀ θ = _
  have hval := congrFun (congrFun (congrFun hchoose t) s₀) θ
  rw [← hval, meanFieldFlowCand]
  split_ifs with h
  · rfl
  · exact absurd ⟨ht, hs₀, hθ⟩ h

@[simp]
theorem meanFieldFlow_zero {sₘ Rₘ σᵣ σₓ γₘ : ℝ}
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ)
    {μ₀ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    (hsupp : ∀ᵐ z ∂(μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)),
      0 < z.1 ∧ z.2 ∈ ThetaSet sₘ Rₘ γₘ)
    (hμ₀_int : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
      (Real.log (z.1 / sₘ)) ^ 2) μ₀)
    {s₀ : ℝ} (hs₀ : 0 < s₀) {θ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ}
    (hθ : θ ∈ ThetaSet sₘ Rₘ γₘ) :
    meanFieldFlow sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsupp hμ₀_int 0 s₀ θ = s₀ :=
  (existsUnique_meanFieldFlow (σₓ := σₓ) hsₘ hRₘ hσᵣ hγₘ hsupp hμ₀_int).choose_spec.1.2.2.2.1
    s₀ θ hs₀ hθ

theorem meanFieldFlow_pos {sₘ Rₘ σᵣ σₓ γₘ : ℝ}
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ)
    {μ₀ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    (hsupp : ∀ᵐ z ∂(μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)),
      0 < z.1 ∧ z.2 ∈ ThetaSet sₘ Rₘ γₘ)
    (hμ₀_int : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
      (Real.log (z.1 / sₘ)) ^ 2) μ₀)
    {t s₀ : ℝ} (ht : 0 ≤ t) (hs₀ : 0 < s₀) {θ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ}
    (hθ : θ ∈ ThetaSet sₘ Rₘ γₘ) :
    0 < meanFieldFlow sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsupp hμ₀_int t s₀ θ :=
  (existsUnique_meanFieldFlow (σₓ := σₓ) hsₘ hRₘ hσᵣ hγₘ hsupp hμ₀_int).choose_spec.1.2.2.1
    s₀ θ hs₀ hθ t ht

theorem hasDerivWithinAt_meanFieldFlow {sₘ Rₘ σᵣ σₓ γₘ : ℝ}
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ)
    {μ₀ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    (hsupp : ∀ᵐ z ∂(μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)),
      0 < z.1 ∧ z.2 ∈ ThetaSet sₘ Rₘ γₘ)
    (hμ₀_int : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
      (Real.log (z.1 / sₘ)) ^ 2) μ₀)
    {t s₀ : ℝ} (ht : 0 ≤ t) (hs₀ : 0 < s₀) {θ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ}
    (hθ : θ ∈ ThetaSet sₘ Rₘ γₘ) :
    HasDerivWithinAt (fun τ ↦ meanFieldFlow sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsupp hμ₀_int τ s₀ θ)
      (meanFieldRhs sₘ Rₘ σᵣ σₓ μ₀
        (meanFieldFlow sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsupp hμ₀_int) t s₀ θ) (Ici 0) t :=
  (existsUnique_meanFieldFlow (σₓ := σₓ) hsₘ hRₘ hσᵣ hγₘ hsupp hμ₀_int).choose_spec.1.2.2.2.2.1
    s₀ θ hs₀ hθ t ht

/-- Mean-field population distribution `μ_∞(t) = (s_∞(t, ·, ·), Id_Θ)# μ₀` (`schneider_article.tex`,
Eq. (38)). -/
@[expose, nolint defsWithUnderscore]
def meanFieldMeasure (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ)
    {μ₀ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    (hsupp : ∀ᵐ z ∂(μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)),
      0 < z.1 ∧ z.2 ∈ ThetaSet sₘ Rₘ γₘ)
    (hμ₀_int : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
      (Real.log (z.1 / sₘ)) ^ 2) μ₀)
    (t : ℝ) : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) :=
  Measure.map (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
    (meanFieldFlow sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsupp hμ₀_int t z.1 z.2, z.2))
    (μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ))

lemma meanFieldMeasure_def (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ)
    {μ₀ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    (hsupp : ∀ᵐ z ∂(μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)),
      0 < z.1 ∧ z.2 ∈ ThetaSet sₘ Rₘ γₘ)
    (hμ₀_int : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
      (Real.log (z.1 / sₘ)) ^ 2) μ₀)
    (t : ℝ) :
    meanFieldMeasure sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsupp hμ₀_int t =
      Measure.map (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
        (meanFieldFlow sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsupp hμ₀_int t z.1 z.2, z.2))
        (μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)) :=
  rfl

theorem meanFieldMeasure_zero {sₘ Rₘ σᵣ σₓ γₘ : ℝ}
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ)
    {μ₀ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    (hsupp : ∀ᵐ z ∂(μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)),
      0 < z.1 ∧ z.2 ∈ ThetaSet sₘ Rₘ γₘ)
    (hμ₀_int : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
      (Real.log (z.1 / sₘ)) ^ 2) μ₀) :
    meanFieldMeasure sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsupp hμ₀_int 0 =
      (μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)) := by
  unfold meanFieldMeasure
  have hae : (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
      (meanFieldFlow sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsupp hμ₀_int 0 z.1 z.2, z.2)) =ᶠ[
        ae (μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ))] id := by
    filter_upwards [hsupp] with z ⟨hz₁, hz₂⟩
    simp [meanFieldFlow_zero hsₘ hRₘ hσᵣ hγₘ hsupp hμ₀_int hz₁ hz₂]
  rw [Measure.map_congr hae, Measure.map_id]

private lemma logMeanFieldFlow_variation_of_constants (sₘ Rₘ σᵣ σₓ γₘ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ) (clamp : Bool)
    {ν₀ : WMeas} [IsProbabilityMeasure ν₀] (hsq : Integrable (fun w ↦ w.1 ^ 2) ν₀)
    {t : ℝ} (ht : 0 ≤ t) (r₀ : ℝ) (θ : ThetaSet sₘ Rₘ γₘ) :
    let r := logMeanFieldFlow sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ clamp hsq
    r t r₀ θ = r₀ * Real.exp (-θ.1.2.2 * t) +
      θ.1.2.2 * Real.log (θ.1.2.1 / sₘ) *
        ∫ τ in (0 : ℝ)..t, (1 - CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ r τ r₀ θ) * Real.exp
          (θ.1.2.2 * (τ - t)) := by
  intro r; let γ := θ.1.2.2; let R_θ := Real.log (θ.1.2.1 / sₘ)
  obtain ⟨C, hCb⟩ := logMeanFieldFlow_bound sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ clamp hsq ht
  let rc := timeClamp t r
  have hrc_cont := continuous_timeClamp t (logMeanFieldFlow_cont
    sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ clamp hsq)
  have hrc_b := abs_timeClamp_le ht hCb
  have hCIdx_rc_cont : Continuous (fun τ : ℝ ↦ CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ rc τ r₀
    θ) :=
    (continuous_CIdx_timeClamp
      sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ clamp (ν := ν₀) hsq hrc_cont hrc_b).comp
      (continuous_id.prodMk (continuous_const (y := (r₀, θ))))
  let g : ℝ → ℝ := fun τ ↦ Real.exp (γ * τ) * r τ r₀ θ
  have hdrv : ∀ τ ∈ Icc (0 : ℝ) t, HasDerivWithinAt g
      (γ * R_θ * (1 - CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ r τ r₀ θ) * Real.exp (γ * τ))
        (Ioi τ) τ := by
    intro τ hτ
    have hexp : HasDerivWithinAt (fun u ↦ Real.exp (γ * u)) (Real.exp (γ * τ) * γ) (Ioi τ) τ :=
      ((Real.hasDerivAt_exp (γ * τ)).comp τ
        (by simpa using (hasDerivAt_id τ).const_mul γ)).hasDerivWithinAt
    have hr_drv : HasDerivWithinAt (fun u ↦ r u r₀ θ)
        (Rhs clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ r τ r₀ θ) (Ioi τ) τ :=
      (hasDerivWithinAt_logMeanFieldFlow
        sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ clamp hsq hτ.1 r₀ θ).mono (Ioi_subset_Ici hτ.1)
    refine (hexp.mul hr_drv).congr_deriv ?_
    rw [Rhs_def, logMeanFieldRhs_def]; dsimp [γ, R_θ]; ring
  have hint_rc : IntervalIntegrable (fun τ ↦
      γ * R_θ * (1 - CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ rc τ r₀ θ) * Real.exp (γ * τ))
        volume 0 t :=
    ((continuous_const.mul (continuous_const.sub hCIdx_rc_cont)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 t
  have hint_eq : ∀ τ ∈ Icc (0 : ℝ) t, CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ rc τ r₀ θ = CIdx
    clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ r τ r₀ θ := by
    intro τ hτ; dsimp only [rc]; rw [CIdx_def, CIdx_def, logMeanFieldCompetitionIndex_def,
      logMeanFieldCompetitionIndex_def]; congr 1; ext w'
    rw [timeClamp_of_mem hτ, timeClamp_of_mem hτ]
  have hint_r : IntervalIntegrable (fun τ ↦
      γ * R_θ * (1 - CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ r τ r₀ θ) * Real.exp (γ * τ))
        volume 0 t :=
    hint_rc.congr fun τ hτ ↦ by
      rw [uIoc_of_le ht] at hτ; rw [hint_eq τ ⟨hτ.1.le, hτ.2⟩]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((logMeanFieldFlow_cont sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ clamp hsq).comp
        (continuous_id.prodMk (continuous_const (y := (r₀, θ)))))).continuousOn)
    (fun τ hτ ↦ hdrv τ (Ioo_subset_Icc_self hτ))
    hint_r
  change ∫ y in (0 : ℝ)..t, _ = g t - g 0 at hftc
  have hg0 : g 0 = r₀ := by dsimp [g, r]; rw [logMeanFieldFlow_zero]; simp
  have hmul := congrArg (fun z ↦ Real.exp (-γ * t) * z) hftc
  have hexp_cancel : Real.exp (-γ * t) * Real.exp (γ * t) = 1 := by
    rw [← Real.exp_add, show -γ * t + γ * t = 0 by ring, Real.exp_zero]
  have hleft : Real.exp (-γ * t) * (g t - g 0) = r t r₀ θ - r₀ * Real.exp (-γ * t) := by
    rw [hg0]; dsimp [g]
    calc _ = (Real.exp (-γ * t) * Real.exp (γ * t)) * r t r₀ θ - r₀ * Real.exp (-γ * t) := by ring
      _ = _ := by rw [hexp_cancel, one_mul]
  rw [hleft, ← intervalIntegral.integral_const_mul] at hmul
  have hint_pull : ∫ τ in (0 : ℝ)..t, Real.exp (-γ * t) *
      (γ * R_θ * (1 - CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ r τ r₀ θ) * Real.exp (γ * τ)) =
      γ * R_θ * ∫ τ in (0 : ℝ)..t, (1 - CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ r τ r₀ θ) *
        Real.exp (γ * (τ - t)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    have hexp_comb : Real.exp (-γ * t) * Real.exp (γ * τ) = Real.exp (γ * (τ - t)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc _ = (γ * R_θ * (1 - CIdx clamp sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ r τ r₀ θ)) *
            (Real.exp (-γ * t) * Real.exp (γ * τ)) := by ring
      _ = _ := by rw [hexp_comb]; ring
  rw [hint_pull] at hmul; linarith

/-- Variation-of-constants integral representation of `s_∞(t, s₀, θ)` (`schneider_article.tex`,
Eq. (56)). -/
theorem meanFieldFlow_integral_eq {sₘ Rₘ σᵣ σₓ γₘ : ℝ}
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ)
    {μ₀ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    (hsupp : ∀ᵐ z ∂(μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)),
      0 < z.1 ∧ z.2 ∈ ThetaSet sₘ Rₘ γₘ)
    (hμ₀_int : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
      (Real.log (z.1 / sₘ)) ^ 2) μ₀)
    {t s₀ : ℝ} (ht : 0 ≤ t) (hs₀ : 0 < s₀) {θ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ}
    (hθ : θ ∈ ThetaSet sₘ Rₘ γₘ) :
    meanFieldFlow sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsupp hμ₀_int t s₀ θ =
      sₘ * (s₀ / sₘ) ^ Real.exp (-θ.2.2 * t) *
        Real.exp (θ.2.2 * Real.log (θ.2.1 / sₘ) *
          ∫ τ in (0 : ℝ)..t,
            (1 - meanFieldCompetitionIndex sₘ Rₘ σᵣ σₓ μ₀
              (meanFieldFlow sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsupp hμ₀_int) τ s₀ θ) *
            Real.exp (θ.2.2 * (τ - t))) := by
  let hsq := logInitialMeasure_sq_integrable sₘ hμ₀_int
  let r := logMeanFieldFlow sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ false hsq
  have hvoc := logMeanFieldFlow_variation_of_constants
    sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ false hsq ht (Real.log (s₀ / sₘ)) ⟨θ, hθ⟩
  have hint_c : ∫ τ in (0 : ℝ)..t,
      (1 - meanFieldCompetitionIndex sₘ Rₘ σᵣ σₓ μ₀
        (meanFieldFlow sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsupp hμ₀_int) τ s₀ θ) *
      Real.exp (θ.2.2 * (τ - t)) =
      ∫ τ in (0 : ℝ)..t,
        (1 - CIdx false sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ (logInitialMeasure sₘ μ₀) r τ (Real.log (s₀ /
          sₘ)) ⟨θ, hθ⟩) *
        Real.exp (θ.2.2 * (τ - t)) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le ht] at hτ
    rw [meanFieldCompetitionIndex_eq_log
      sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ hsupp (logMeanFieldFlow_cont sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ
        false hsq)
      (fun {t' s₁} ht' hs₁ {θ₁} hθ₁ ↦
        meanFieldFlow_eq_exp hsₘ hRₘ hσᵣ hγₘ hsupp hμ₀_int ht' hs₁ hθ₁)
      hτ.1 hs₀ hθ]
  rw [meanFieldFlow_eq_exp hsₘ hRₘ hσᵣ hγₘ hsupp hμ₀_int ht hs₀ hθ, hvoc, hint_c, Real.exp_add,
    Real.rpow_def_of_pos (div_pos hs₀ hsₘ)]
  ring

private lemma gamma_integral_exp_sub {γ t : ℝ} (ht : 0 ≤ t) :
    γ * ∫ τ in (0 : ℝ)..t, Real.exp (γ * (τ - t)) = 1 - Real.exp (-γ * t) := by
  have hdrv : ∀ τ ∈ Icc (0 : ℝ) t, HasDerivWithinAt (fun u ↦ Real.exp (γ * (u - t)))
      (γ * Real.exp (γ * (τ - t))) (Ioi τ) τ := fun τ _ ↦ by
    have h1 : HasDerivAt (fun u ↦ Real.exp (γ * (u - t))) (Real.exp (γ * (τ - t)) * (γ * 1)) τ :=
      (((hasDerivAt_id τ).sub_const t).const_mul γ).exp
    rw [mul_one, mul_comm] at h1
    exact h1.hasDerivWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    (by fun_prop : Continuous (fun u ↦ Real.exp (γ * (u - t)))).continuousOn
    (fun τ hτ ↦ hdrv τ (Ioo_subset_Icc_self hτ))
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable 0 t)
  simp only [sub_self, mul_zero, Real.exp_zero, zero_sub, mul_neg] at hftc
  rw [intervalIntegral.integral_const_mul] at hftc
  simpa [neg_mul] using hftc

/-- Strict invariant bounds `sₘ < s_∞(t, s₀, θ) < S` when initial sizes lie in
`(sₘ, sₘ exp Rₘ)` and `sₘ < s₀ < S` (`schneider_article.tex`, §3.2). -/
theorem meanFieldFlow_mem_Ioo {sₘ Rₘ σᵣ σₓ γₘ : ℝ}
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγₘ : 0 < γₘ)
    {μ₀ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    (hsupp : ∀ᵐ z ∂(μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)),
      z.1 ∈ Ioo sₘ (sₘ * Real.exp Rₘ) ∧ z.2 ∈ ThetaSet sₘ Rₘ γₘ)
    (hμ₀_int : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
      (Real.log (z.1 / sₘ)) ^ 2) μ₀)
    {t s₀ : ℝ} (ht : 0 ≤ t) (hs₀_gt : sₘ < s₀) {θ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ}
    (hθ : θ ∈ ThetaSet sₘ Rₘ γₘ) (hs₀_lt : s₀ < θ.2.1) :
    meanFieldFlow sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ
        (hsupp.mono fun _ h ↦ ⟨hsₘ.trans h.1.1, h.2⟩) hμ₀_int t s₀ θ ∈ Ioo sₘ θ.2.1 := by
  let hsupp' : ∀ᵐ z ∂(μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)),
      0 < z.1 ∧ z.2 ∈ ThetaSet sₘ Rₘ γₘ := hsupp.mono fun _ h ↦ ⟨hsₘ.trans h.1.1, h.2⟩
  let ν₀ := logInitialMeasure sₘ μ₀
  let hsq := logInitialMeasure_sq_integrable sₘ hμ₀_int
  let r_cl := logMeanFieldFlow sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ true hsq
  have hcl_cidx : ∀ τ r₁ θ₁, 0 ≤ CIdx true sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ r_cl τ r₁ θ₁ ∧ CIdx
    true sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ r_cl τ r₁ θ₁ ≤ 1 := by
    intro τ r₁ θ₁; rw [CIdx_def, logMeanFieldCompetitionIndex_def]
    refine ⟨integral_nonneg fun w' ↦ ?_, ?_⟩
    · have h0 : 0 ≤ clampBoxVal true Rₘ (r_cl τ w'.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w'.2)) :=
      le_max_left _ _
      rw [logCompetitionPotential_def]
      exact mul_nonneg (div_nonneg h0 (by positivity [hRₘ])) (one_add_tanh_nonneg _)
    · calc _ ≤ ∫ _ : WPoint, (1 : ℝ) ∂ν₀ :=
            integral_mono_of_nonneg (Eventually.of_forall fun w' ↦ by
              have h0 : 0 ≤ clampBoxVal true Rₘ (r_cl τ w'.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w'.2)) :=
                le_max_left _ _
              rw [logCompetitionPotential_def]
              exact mul_nonneg (div_nonneg h0 (by positivity [hRₘ])) (one_add_tanh_nonneg _))
              (integrable_const 1) (Eventually.of_forall fun w' ↦ by
                have h0 : 0 ≤ clampBoxVal true Rₘ (r_cl τ w'.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w'.2))
                  := le_max_left _ _
                have hle : clampBoxVal true Rₘ (r_cl τ w'.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w'.2)) ≤ Rₘ :=
                  max_le hRₘ.le (min_le_left _ _)
                rw [← competitionPotential_eq_logCompetitionPotential hsₘ Rₘ σᵣ σₓ]
                exact competitionPotential_le_one hsₘ hRₘ
                  (by nlinarith [Real.one_le_exp h0])
                  (by rw [mul_le_mul_iff_of_pos_left hsₘ]; exact Real.exp_le_exp.mpr hle))
        _ = 1 := by simp
  have hCIdx_int : ∀ (u : ℝ) (hu : 0 ≤ u) (r₁ : ℝ) (θ₁ : ThetaSet sₘ Rₘ γₘ),
      IntervalIntegrable (fun τ ↦
        (1 - CIdx true sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ r_cl τ r₁ θ₁) * Real.exp (θ₁.1.2.2 * (τ -
          u))) volume 0 u := by
    intro u hu r₁ θ₁
    obtain ⟨C, hCb⟩ := logMeanFieldFlow_bound sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ true hsq hu
    let rc := timeClamp u r_cl
    have hrc_cont := continuous_timeClamp u (logMeanFieldFlow_cont
      sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ true hsq)
    have hrc_b := abs_timeClamp_le hu hCb
    have hc : Continuous (fun τ : ℝ ↦ CIdx true sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ rc τ r₁ θ₁) :=
      (continuous_CIdx_timeClamp
        sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ true (ν := ν₀) hsq hrc_cont hrc_b).comp
        (continuous_id.prodMk (continuous_const (y := (r₁, θ₁))))
    have hcont_int : Continuous (fun τ : ℝ ↦
        (1 - CIdx true sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ rc τ r₁ θ₁) * Real.exp (θ₁.1.2.2 * (τ -
          u))) := by fun_prop
    refine (hcont_int.intervalIntegrable (μ := volume) 0 u).congr fun τ hτ ↦ ?_
    rw [uIoc_of_le hu] at hτ
    dsimp only [rc]; rw [CIdx_def, CIdx_def, logMeanFieldCompetitionIndex_def,
      logMeanFieldCompetitionIndex_def]; congr 3; ext w'
    rw [timeClamp_of_mem ⟨hτ.1.le, hτ.2⟩, timeClamp_of_mem ⟨hτ.1.le, hτ.2⟩]
  have hcl_inv : ∀ {u : ℝ}, 0 ≤ u → ∀ {r₁ : ℝ}, r₁ ∈ Icc 0 Rₘ → ∀ (θ₁ : ThetaSet sₘ Rₘ γₘ),
      r_cl u r₁ θ₁ ∈ Icc 0 Rₘ := by
    intro u hu r₁ hr₁ θ₁
    have hvoc := logMeanFieldFlow_variation_of_constants
      sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ true hsq hu r₁ θ₁
    dsimp only [r_cl] at hvoc ⊢
    obtain ⟨hlog0, hlogR⟩ := theta_logS_bounds sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ θ₁
    obtain ⟨hγ0, _⟩ := theta_gamma_bounds sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ θ₁
    have hint_ge : 0 ≤ ∫ τ in (0 : ℝ)..u,
        (1 - CIdx true sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ r_cl τ r₁ θ₁) * Real.exp (θ₁.1.2.2 * (τ -
          u)) := by
      rw [intervalIntegral.integral_of_le hu]
      exact integral_nonneg fun τ ↦
        mul_nonneg (by linarith [(hcl_cidx τ r₁ θ₁).2]) (Real.exp_pos _).le
    have hint_le : ∫ τ in (0 : ℝ)..u,
        (1 - CIdx true sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ r_cl τ r₁ θ₁) * Real.exp (θ₁.1.2.2 * (τ - u)) ≤
        ∫ τ in (0 : ℝ)..u, Real.exp (θ₁.1.2.2 * (τ - u)) :=
      intervalIntegral.integral_mono_on hu (hCIdx_int u hu r₁ θ₁)
        ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable 0 u)
        fun τ _ ↦ mul_le_of_le_one_left (Real.exp_pos _).le (by linarith [(hcl_cidx τ r₁ θ₁).1])
    refine ⟨by rw [hvoc]; positivity [hr₁.1], ?_⟩
    have hexp_pos : 0 < Real.exp (-θ₁.1.2.2 * u) := Real.exp_pos _
    have hexp_le1 : Real.exp (-θ₁.1.2.2 * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h1 : θ₁.1.2.2 * Real.log (θ₁.1.2.1 / sₘ) *
        ∫ τ in (0 : ℝ)..u, (1 - CIdx true sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ r_cl τ r₁ θ₁) * Real.exp
          (θ₁.1.2.2 * (τ - u)) ≤
        Rₘ * (1 - Real.exp (-θ₁.1.2.2 * u)) := by
      calc _ ≤ Rₘ * (θ₁.1.2.2 * ∫ τ in (0 : ℝ)..u, Real.exp (θ₁.1.2.2 * (τ - u))) := by
            have := mul_le_mul hlogR (mul_le_mul_of_nonneg_left hint_le hγ0)
              (mul_nonneg hγ0 hint_ge) hRₘ.le
            linarith [show θ₁.1.2.2 * Real.log (θ₁.1.2.1 / sₘ) *
              ∫ τ in (0 : ℝ)..u, (1 - CIdx true sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ r_cl τ r₁ θ₁) *
                Real.exp (θ₁.1.2.2 * (τ - u)) =
              Real.log (θ₁.1.2.1 / sₘ) * (θ₁.1.2.2 *
              ∫ τ in (0 : ℝ)..u,
                (1 - CIdx true sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ r_cl τ r₁ θ₁) * Real.exp (θ₁.1.2.2
                  * (τ - u))) by ring]
        _ = Rₘ * (1 - Real.exp (-θ₁.1.2.2 * u)) := by rw [gamma_integral_exp_sub hu]
    calc _ ≤ r₁ * Real.exp (-θ₁.1.2.2 * u) + Rₘ * (1 - Real.exp (-θ₁.1.2.2 * u)) := by linarith
      _ ≤ Rₘ * Real.exp (-θ₁.1.2.2 * u) + Rₘ * (1 - Real.exp (-θ₁.1.2.2 * u)) := by
          nlinarith [hr₁.2]
      _ = Rₘ := by ring
  have hcl_eq_pt : ∀ {τ : ℝ}, 0 ≤ τ → ∀ r₁ θ₁,
      CIdx false sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ r_cl τ r₁ θ₁ = CIdx true sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ
        hγₘ ν₀ r_cl τ r₁ θ₁ := by
    intro τ hτ r₁ θ₁
    dsimp only [ν₀]; rw [CIdx_def, CIdx_def, logMeanFieldCompetitionIndex_def,
      logMeanFieldCompetitionIndex_def, logInitialMeasure_def]
    have hcont_pot : ∀ b : Bool, Continuous (fun w' : WPoint ↦
        logCompetitionPotential Rₘ σᵣ σₓ (r_cl τ r₁ θ₁)
          (clampBoxVal b Rₘ (r_cl τ w'.1 (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ w'.2))) ‖θ₁.1.1 - w'.2.1‖) := by
      intro b; simp only [logCompetitionPotential_def]
      have h1 : Continuous (fun w' : WPoint ↦ clampBoxVal b Rₘ (r_cl τ w'.1 (rTh sₘ Rₘ γₘ hsₘ
        hRₘ hγₘ w'.2))) :=
        (continuous_clampBoxVal b Rₘ).comp ((logMeanFieldFlow_cont
          sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ true hsq).comp
          (continuous_const.prodMk (continuous_fst.prodMk
            ((continuous_retractTheta hsₘ hRₘ hγₘ).comp continuous_snd))))
      exact (h1.div (by fun_prop) fun _ ↦ by positivity [hRₘ]).mul (continuous_const.add
        (Real.continuous_tanh.comp ((h1.sub continuous_const).div_const σᵣ)))
    rw [integral_map (measurable_logCoords sₘ).aemeasurable (hcont_pot false).aestronglyMeasurable,
      integral_map (measurable_logCoords sₘ).aemeasurable (hcont_pot true).aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hsupp] with z' ⟨hz₁, _⟩
    have hw_mem : Real.log (z'.1 / sₘ) ∈ Icc 0 Rₘ := by
      refine ⟨Real.log_nonneg ((one_le_div hsₘ).mpr hz₁.1.le), ?_⟩
      calc Real.log (z'.1 / sₘ) ≤ Real.log (Real.exp Rₘ) :=
            Real.log_le_log (div_pos (hsₘ.trans hz₁.1) hsₘ)
              ((div_le_iff₀ hsₘ).mpr (by simpa [mul_comm] using hz₁.2.le))
        _ = Rₘ := Real.log_exp Rₘ
    have hmem := hcl_inv hτ hw_mem (rTh sₘ Rₘ γₘ hsₘ hRₘ hγₘ z'.2)
    simp [clampBoxVal_def, min_eq_right hmem.2, max_eq_right hmem.1]
  have hcl_eq_uncl : r_cl = logMeanFieldFlow sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ false hsq := by
    refine (existsUnique_logMeanFieldFlow sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ false hsq).unique
      ⟨logMeanFieldFlow_cont
        sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ true hsq, fun T hT ↦ logMeanFieldFlow_bound sₘ Rₘ σᵣ σₓ
          γₘ hsₘ hRₘ hσᵣ hγₘ true hsq hT,
        fun u hu _ _ ↦ (existsUnique_logMeanFieldFlow
          sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ true hsq).choose_spec.1.2.2.1 u hu _ _,
        fun u hu r₁ θ₁ ↦ ?_⟩
      (existsUnique_logMeanFieldFlow sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ false hsq).choose_spec.1
    dsimp only [r_cl]
    rw [logMeanFieldFlow_sol sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ true hsq hu r₁ θ₁]; congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hu] at hτ
    have hpt := hcl_eq_pt hτ.1 r₁ θ₁
    dsimp only [r_cl] at hpt; rw [CIdx_def, CIdx_def] at hpt
    rw [Rhs_def, Rhs_def, logMeanFieldRhs_def, logMeanFieldRhs_def, hpt]
  have hs₀ : 0 < s₀ := hsₘ.trans hs₀_gt
  have hS_pos : 0 < θ.2.1 := hs₀.trans hs₀_lt
  let r₀ := Real.log (s₀ / sₘ); let R_θ := Real.log (θ.2.1 / sₘ); let γ := θ.2.2
  have hr₀_pos : 0 < r₀ := Real.log_pos ((one_lt_div hsₘ).mpr hs₀_gt)
  have hr₀_lt : r₀ < R_θ := Real.log_lt_log (div_pos hs₀ hsₘ) (div_lt_div_of_pos_right hs₀_lt hsₘ)
  have hvoc := logMeanFieldFlow_variation_of_constants
    sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ false hsq ht r₀ ⟨θ, hθ⟩
  rw [← hcl_eq_uncl] at hvoc
  obtain ⟨hγ0, _⟩ := theta_gamma_bounds sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hσᵣ hγₘ ⟨θ, hθ⟩
  have hint_ge : 0 ≤ ∫ τ in (0 : ℝ)..t,
      (1 - CIdx false sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ r_cl τ r₀ ⟨θ, hθ⟩) * Real.exp (γ * (τ - t)) :=
    intervalIntegral.integral_nonneg ht fun τ hτ ↦
      mul_nonneg (by rw [hcl_eq_pt hτ.1]; linarith [(hcl_cidx τ r₀ ⟨θ, hθ⟩).2]) (Real.exp_pos _).le
  have hint_le : ∫ τ in (0 : ℝ)..t,
      (1 - CIdx false sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ r_cl τ r₀ ⟨θ, hθ⟩) * Real.exp (γ * (τ - t)) ≤
      ∫ τ in (0 : ℝ)..t, Real.exp (γ * (τ - t)) :=
    intervalIntegral.integral_mono_on ht
      ((hCIdx_int t ht r₀ ⟨θ, hθ⟩).congr fun τ hτ ↦ by
        rw [uIoc_of_le ht] at hτ; rw [hcl_eq_pt hτ.1.le])
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable 0 t)
      fun τ hτ ↦ mul_le_of_le_one_left (Real.exp_pos _).le
        (by rw [hcl_eq_pt hτ.1]; linarith [(hcl_cidx τ r₀ ⟨θ, hθ⟩).1])
  have hr_gt : 0 < r_cl t r₀ ⟨θ, hθ⟩ := by
    rw [hvoc]; have : 0 < r₀ * Real.exp (-γ * t) := mul_pos hr₀_pos (Real.exp_pos _)
    have : 0 ≤ γ * R_θ * ∫ τ in (0 : ℝ)..t,
        (1 - CIdx false sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ r_cl τ r₀ ⟨θ, hθ⟩) * Real.exp (γ * (τ - t)) :=
      mul_nonneg (mul_nonneg hγ0 (hr₀_pos.trans hr₀_lt).le) hint_ge
    linarith
  have hr_lt : r_cl t r₀ ⟨θ, hθ⟩ < R_θ := by
    have h1 : γ * R_θ * ∫ τ in (0 : ℝ)..t,
        (1 - CIdx false sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ r_cl τ r₀ ⟨θ, hθ⟩) * Real.exp (γ * (τ - t)) ≤
        R_θ * (1 - Real.exp (-γ * t)) := by
      calc _ ≤ R_θ * (γ * ∫ τ in (0 : ℝ)..t, Real.exp (γ * (τ - t))) := by
            have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_le hγ0)
              (hr₀_pos.trans hr₀_lt).le
            linarith [show γ * R_θ * ∫ τ in (0 : ℝ)..t,
              (1 - CIdx false sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ r_cl τ r₀ ⟨θ, hθ⟩) * Real.exp (γ *
                (τ - t)) =
              R_θ * (γ * ∫ τ in (0 : ℝ)..t,
              (1 - CIdx false sₘ Rₘ σᵣ σₓ γₘ hsₘ hRₘ hγₘ ν₀ r_cl τ r₀ ⟨θ, hθ⟩) * Real.exp (γ *
                (τ - t))) by ring]
        _ = R_θ * (1 - Real.exp (-γ * t)) := by rw [gamma_integral_exp_sub ht]
    have hexp_pos : 0 < Real.exp (-γ * t) := Real.exp_pos _
    nlinarith
  rw [meanFieldFlow_eq_exp hsₘ hRₘ hσᵣ hγₘ hsupp' hμ₀_int ht hs₀ hθ, ← hcl_eq_uncl]
  change sₘ * Real.exp (r_cl t r₀ ⟨θ, hθ⟩) ∈ Ioo sₘ θ.2.1
  refine ⟨by nlinarith [Real.one_lt_exp_iff.mpr hr_gt], ?_⟩
  calc sₘ * Real.exp (r_cl t r₀ ⟨θ, hθ⟩) < sₘ * Real.exp R_θ :=
        mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hr_lt) hsₘ
    _ = θ.2.1 := by
        dsimp [R_θ]; rw [Real.exp_log (div_pos hS_pos hsₘ), mul_div_cancel₀ _ hsₘ.ne']

end

end Papers.arxiv_2207_01748
