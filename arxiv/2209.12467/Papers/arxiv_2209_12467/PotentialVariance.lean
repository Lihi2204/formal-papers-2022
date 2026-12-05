/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Formalization of "Convergence rate of the (1+1)-evolution strategy on locally strongly
convex functions with lipschitz continuous gradient" (arXiv:2209.12467, CC BY 4.0) by
Daiki Morinaga, Kazuto Fukuchi, Jun Sakuma, and Youhei Akimoto.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Morinaga, Kazuto Fukuchi, Jun Sakuma,
   Youhei Akimoto, "Convergence rate of the (1+1)-evolution strategy on locally strongly convex
   functions with lipschitz continuous gradient", arXiv:2209.12467 (v1),
   https://arxiv.org/abs/2209.12467, DOI: https://doi.org/10.1109/TEVC.2023.3266955. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2209_12467.Defs
public import Papers.arxiv_2209_12467.BasicProperties
public import Papers.arxiv_2209_12467.InvarianceAndMartingale
public import Papers.arxiv_2209_12467.LogProgressBounds
public import Papers.arxiv_2209_12467.SuccessProbability
public import Papers.arxiv_2209_12467.Potential
public import Papers.arxiv_2209_12467.PotentialDrift

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Independence.CondExp

/-!
# Conditional Variance Summability of the Potential Function

Formalizes Lemma 7 (`lemma:v_variance_bound`, L1632–1635; proof `apdx:lemma:v_variance_bound`,
L4201–4294) of Morinaga, Fukuchi, Sakuma, and Akimoto (`arXiv:2209.12467v1`), establishing `L²`
regularity of the potential sequence `V(θ_t)` and almost-sure summability of
`Var[V(θ_{t+1}) | ℱ_t] / (t + 1)^2` for `3 < d`.

## Main declarations
- `potentialStepSqBound`, `potentialStepSqBound_def`, `potentialStepSqBound_nonneg`: explicit
  uniform second-moment bound on one-step potential increments.
- `integral_sq_potential_next_sub_le`: uniform single-step `L²` bound under `stdGaussian`.
- `memLp_two_potential_esChain`, `memLp_two_potential_martingaleDiff`: `L²` regularity of
  `V(θ_t)` and its martingale differences.
- `condVar_potential_ae_le`, `lemma_v_variance_bound`: Lemma 7 (`lemma:v_variance_bound`).

## Source correspondence (`template.tex`, `arXiv:2209.12467v1`)
- Lemma 7 (`lemma:v_variance_bound`, L1632–1635; proof `apdx:lemma:v_variance_bound`, L4201–4294)

## Formalization Notes
None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Real InnerProductSpace NNReal

namespace Papers.arxiv_2209_12467

/-! ### Lemma 7 (`lemma:v_variance_bound`): `L²` Regularity and Conditional Variance Summability -/

section Lemma7

variable {d : ℕ} {L U : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Explicit uniform upper bound `C_var` on `𝔼[(V(esNext p f θ y) - V(θ))^2]` over `θ ∈ Θ_0`
for `3 < d` (Appendix H, L4243–4293). -/
noncomputable def potentialStepSqBound (d : ℕ) (p : ESParams) (L U : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (qLow qHigh : ℝ) : ℝ :=
  4 * (1 + potentialV p L f qLow qHigh) ^ 2 * ((U / L) * (1 + 1 / ((d : ℝ) - 3)) - 1) +
    8 * (potentialV p L f qLow qHigh * Real.log (p.αUp / p.αDown)) ^ 2

/-- Definitional equation for `potentialStepSqBound`. -/
lemma potentialStepSqBound_def (d : ℕ) (p : ESParams) (L U : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (qLow qHigh : ℝ) :
    potentialStepSqBound d p L U f qLow qHigh =
      4 * (1 + potentialV p L f qLow qHigh) ^ 2 * ((U / L) * (1 + 1 / ((d : ℝ) - 3)) - 1) +
        8 * (potentialV p L f qLow qHigh * Real.log (p.αUp / p.αDown)) ^ 2 := by rfl

/-- Nonnegativity `0 ≤ potentialStepSqBound` for `3 < d` and `SatisfiesAsm1 L U f`. -/
lemma potentialStepSqBound_nonneg (hd : 3 < d) (hf1 : SatisfiesAsm1 L U f) (p : ESParams)
    (qLow qHigh : ℝ) :
    0 ≤ potentialStepSqBound d p L U f qLow qHigh := by
  rw [potentialStepSqBound_def]
  have hd3 : (0 : ℝ) < (d : ℝ) - 3 := by
    have : (3 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    linarith
  have hUL : 1 ≤ U / L := (one_le_div hf1.L_pos).mpr hf1.L_le_U
  have h1 : 0 ≤ (U / L) * (1 + 1 / ((d : ℝ) - 3)) - 1 := by nlinarith [one_div_pos.mpr hd3]
  positivity

/-- Uniform single-step `L²` bound on `V(esNext p f θ y) - V(θ)` under `stdGaussian` for `3 < d`
and every `θ ∈ Θ_0` (Appendix H, L4243–4293). -/
theorem integral_sq_potential_next_sub_le (hd : 3 < d) (hf : f ∈ classS d L U) (p : ESParams)
    {qLow qHigh : ℝ} (hqLow : qLow ∈ intervalIq f) (hqHigh : qHigh ∈ intervalIqHigh p f qLow)
    {θ : ESState d} (hθ : θ ∈ esStateZero d) :
    Integrable (fun y ↦ (potential p L f qLow qHigh (esNext p f θ y) -
        potential p L f qLow qHigh θ) ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
      ∫ y, (potential p L f qLow qHigh (esNext p f θ y) -
          potential p L f qLow qHigh θ) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
        potentialStepSqBound d p L U f qLow qHigh := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d)); have hf1 := (mem_classS.mp hf).1
  have hfm_ne := (hf1.pos_of_ne_zero θ.1 (mem_esStateZero.mp hθ)).ne'
  set a : ℝ := 1 + potentialV p L f qLow qHigh
  set b : ℝ := 2 * potentialV p L f qLow qHigh * Real.log (p.αUp / p.αDown)
  have hmeas : Measurable (fun y ↦ (potential p L f qLow qHigh (esNext p f θ y) -
      potential p L f qLow qHigh θ) ^ 2) :=
    (((measurable_potential p L hf1.measurable qLow qHigh).comp
      ((measurable_esNext p hf1.measurable).comp (measurable_const.prodMk measurable_id))).sub
      measurable_const).pow_const 2
  have hae_sq : ∀ᵐ y ∂μ, (potential p L f qLow qHigh (esNext p f θ y) -
      potential p L f qLow qHigh θ) ^ 2 ≤ 2 * a ^ 2 * (logProgress f θ y) ^ 2 + 2 * b ^ 2 := by
    filter_upwards [ae_esNext_fst_ne_zero p f hθ] with y hnext
    have habs := abs_potential_next_sub_le hf p hqLow hqHigh hθ hnext
    rw [log_esNext_div_eq_logProgress p hfm_ne y] at habs
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2; rw [sq_abs] at hsq
    nlinarith [sq_nonneg (a * |logProgress f θ y| - b), sq_abs (logProgress f θ y)]
  have hdom : Integrable (fun y ↦ 2 * a ^ 2 * (logProgress f θ y) ^ 2 + 2 * b ^ 2) μ :=
    ((integrable_sq_logProgress hd hf1 hθ).const_mul (2 * a ^ 2)).add (integrable_const (2 * b ^ 2))
  have hint : Integrable (fun y ↦ (potential p L f qLow qHigh (esNext p f θ y) -
      potential p L f qLow qHigh θ) ^ 2) μ :=
    hdom.mono' hmeas.aestronglyMeasurable
      (hae_sq.mono fun y hy ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨hint, ?_⟩
  have hle := integral_mono_ae hint hdom hae_sq
  rw [integral_add ((integrable_sq_logProgress hd hf1 hθ).const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hle
  have hsq_le := integral_sq_logProgress_le hd hf1 hθ; rw [potentialStepSqBound_def]
  have halg : 2 * a ^ 2 * (2 * ((U / L) * (1 + 1 / ((d : ℝ) - 3)) - 1)) + 2 * b ^ 2 =
      4 * (1 + potentialV p L f qLow qHigh) ^ 2 * ((U / L) * (1 + 1 / ((d : ℝ) - 3)) - 1) +
        8 * (potentialV p L f qLow qHigh * Real.log (p.αUp / p.αDown)) ^ 2 := by
    dsimp only [a, b]; ring
  nlinarith [mul_le_mul_of_nonneg_left hsq_le (by positivity : (0 : ℝ) ≤ 2 * a ^ 2)]

private lemma integrable_sq_potential_chain_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 3 < d) (hf : f ∈ classS d L U) (p : ESParams)
    {qLow qHigh : ℝ} (hqLow : qLow ∈ intervalIq f) (hqHigh : qHigh ∈ intervalIqHigh p f qLow)
    {θ₀ : ESState d} (hθ₀ : θ₀ ∈ esStateZero d)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hz : ∀ k, Measurable (z k))
    (hindep : iIndepFun z P)
    (hlaw : ∀ k, HasLaw (z k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) (t : ℕ) :
    Integrable (fun ω ↦ (potential p L f qLow qHigh (esChain p f θ₀ z (t + 1) ω) -
        potential p L f qLow qHigh (esChain p f θ₀ z t ω)) ^ 2) P := by
  have hf1 := (mem_classS.mp hf).1; let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  let ψ : ESState d × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    (potential p L f qLow qHigh (esNext p f q.1 q.2) - potential p L f qLow qHigh q.1) ^ 2
  have hψ_meas : Measurable ψ :=
    (((measurable_potential p L hf1.measurable qLow qHigh).comp
      (measurable_esNext p hf1.measurable)).sub
      ((measurable_potential p L hf1.measurable qLow qHigh).comp measurable_fst)).pow_const 2
  have hX_meas := measurable_esChain_esFiltration p hf1.measurable θ₀ hz t
  have hX_meas' := measurable_esChain p hf1.measurable θ₀ hz t
  have hprod : P.map (fun ω ↦ (esChain p f θ₀ z t ω, z t ω)) =
      (P.map (esChain p f θ₀ z t)).prod μ := by
    have h := TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep
      ((esFiltration p hf1.measurable θ₀ hz).le t) hX_meas (hz t)
      (indep_comap_noise_esFiltration p hf1.measurable θ₀ hz hindep t) MeasurableSet.univ
    simpa only [Measure.restrict_univ, (hlaw t).map_eq] using h
  rw [show (fun ω ↦ (potential p L f qLow qHigh (esChain p f θ₀ z (t + 1) ω) -
      potential p L f qLow qHigh (esChain p f θ₀ z t ω)) ^ 2) =
    ψ ∘ fun ω ↦ (esChain p f θ₀ z t ω, z t ω) from funext fun ω ↦ by simp only [ψ,
      Function.comp_apply, esChain_succ],
    ← integrable_map_measure hψ_meas.aestronglyMeasurable (hX_meas'.prodMk (hz t)).aemeasurable,
    hprod, integrable_prod_iff hψ_meas.aestronglyMeasurable]
  have hzero_meas : MeasurableSet (esStateZero d) := by
    have heq : esStateZero d = (Prod.fst ⁻¹' {(0 : EuclideanSpace ℝ (Fin d))})ᶜ := by
      ext θ; simp [mem_esStateZero]
    rw [heq]; exact (measurable_fst (measurableSet_singleton _)).compl
  have hae_θ : ∀ᵐ θ ∂(P.map (esChain p f θ₀ z t)), θ ∈ esStateZero d := by
    rw [ae_map_iff hX_meas'.aemeasurable hzero_meas (p := (· ∈ esStateZero d))]
    filter_upwards [ae_esChain_mem_esStateZero (by omega) p hf1.measurable hθ₀ hz hindep hlaw]
      with ω hω using hω t
  refine ⟨hae_θ.mono fun θ hθ ↦ (integral_sq_potential_next_sub_le hd hf p hqLow hqHigh hθ).1, ?_⟩
  refine (integrable_const (potentialStepSqBound d p L U f qLow qHigh)).mono'
    hψ_meas.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards [hae_θ] with θ hθ
  have hnorm_eq : ∫ y, ‖ψ (θ, y)‖ ∂μ = ∫ y, ψ (θ, y) ∂μ := by
    congr 1; ext y; exact Real.norm_of_nonneg (sq_nonneg _)
  rw [hnorm_eq, Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact (integral_sq_potential_next_sub_le hd hf p hqLow hqHigh hθ).2

/-- Square-integrability `MemLp (fun ω ↦ V(θ_t ω)) 2 P` of the potential process for all `t : ℕ`
when `3 < d` (prerequisite for Lemma 7 and Proposition 2). -/
theorem memLp_two_potential_esChain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 3 < d) (hf : f ∈ classS d L U) (p : ESParams)
    {qLow qHigh : ℝ} (hqLow : qLow ∈ intervalIq f) (hqHigh : qHigh ∈ intervalIqHigh p f qLow)
    {θ₀ : ESState d} (hθ₀ : θ₀ ∈ esStateZero d)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hz : ∀ k, Measurable (z k))
    (hindep : iIndepFun z P)
    (hlaw : ∀ k, HasLaw (z k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) (t : ℕ) :
    MemLp (fun ω ↦ potential p L f qLow qHigh (esChain p f θ₀ z t ω)) 2 P := by
  have hf1 := (mem_classS.mp hf).1
  induction t with
  | zero => simpa only [esChain_zero] using memLp_const (potential p L f qLow qHigh θ₀)
  | succ t ih =>
    have hdiff_meas : AEStronglyMeasurable (fun ω ↦
        potential p L f qLow qHigh (esChain p f θ₀ z (t + 1) ω) -
        potential p L f qLow qHigh (esChain p f θ₀ z t ω)) P :=
      (((measurable_potential p L hf1.measurable qLow qHigh).comp
        (measurable_esChain p hf1.measurable θ₀ hz (t + 1))).sub
        ((measurable_potential p L hf1.measurable qLow qHigh).comp
          (measurable_esChain p hf1.measurable θ₀ hz t))).aestronglyMeasurable
    have hdiff_L2 : MemLp (fun ω ↦
        potential p L f qLow qHigh (esChain p f θ₀ z (t + 1) ω) -
        potential p L f qLow qHigh (esChain p f θ₀ z t ω)) 2 P :=
      (memLp_two_iff_integrable_sq hdiff_meas).mpr
        (integrable_sq_potential_chain_step hd hf p hqLow hqHigh hθ₀ hz hindep hlaw t)
    have heq : (fun ω ↦ potential p L f qLow qHigh (esChain p f θ₀ z (t + 1) ω)) =
        (fun ω ↦ potential p L f qLow qHigh (esChain p f θ₀ z (t + 1) ω) -
          potential p L f qLow qHigh (esChain p f θ₀ z t ω)) +
        (fun ω ↦ potential p L f qLow qHigh (esChain p f θ₀ z t ω)) :=
      funext fun ω ↦ by simp [Pi.add_apply]
    rw [heq]; exact hdiff_L2.add ih

/-- Square-integrability of the martingale difference `V(θ_{t+1}) - 𝔼[V(θ_{t+1}) | ℱ_t]` for `3 < d`
(directly discharging `hZ_L2` in Proposition 2). -/
theorem memLp_two_potential_martingaleDiff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 3 < d) (hf : f ∈ classS d L U) (p : ESParams)
    {qLow qHigh : ℝ} (hqLow : qLow ∈ intervalIq f) (hqHigh : qHigh ∈ intervalIqHigh p f qLow)
    {θ₀ : ESState d} (hθ₀ : θ₀ ∈ esStateZero d)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hz : ∀ k, Measurable (z k))
    (hindep : iIndepFun z P)
    (hlaw : ∀ k, HasLaw (z k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) (t : ℕ) :
    MemLp (fun ω ↦ potential p L f qLow qHigh (esChain p f θ₀ z (t + 1) ω) -
      P[fun ω' ↦ potential p L f qLow qHigh (esChain p f θ₀ z (t + 1) ω') |
        esFiltration p (mem_classS.mp hf).1.measurable θ₀ hz t] ω) 2 P :=
  (memLp_two_potential_esChain hd hf p hqLow hqHigh hθ₀ hz hindep hlaw (t + 1)).sub
    ((memLp_two_potential_esChain hd hf p hqLow hqHigh hθ₀ hz hindep hlaw (t + 1)).condExp
      one_le_two)

/-- Pointwise a.s. uniform bound on the conditional variance `Var[V(θ_{t+1}) | ℱ_t] ≤ C_var`
for `3 < d` (key step of Lemma 7, Appendix H, L4204–4293). -/
theorem condVar_potential_ae_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 3 < d) (hf : f ∈ classS d L U) (p : ESParams)
    {qLow qHigh : ℝ} (hqLow : qLow ∈ intervalIq f) (hqHigh : qHigh ∈ intervalIqHigh p f qLow)
    {θ₀ : ESState d} (hθ₀ : θ₀ ∈ esStateZero d)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hz : ∀ k, Measurable (z k))
    (hindep : iIndepFun z P)
    (hlaw : ∀ k, HasLaw (z k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) (t : ℕ) :
    let ℱ := esFiltration p (mem_classS.mp hf).1.measurable θ₀ hz
    let V := fun k ω ↦ potential p L f qLow qHigh (esChain p f θ₀ z k ω)
    ∀ᵐ ω ∂P, 0 ≤ P[fun ω' ↦ (V (t + 1) ω' - P[V (t + 1) | ℱ t] ω') ^ 2 | ℱ t] ω ∧
      P[fun ω' ↦ (V (t + 1) ω' - P[V (t + 1) | ℱ t] ω') ^ 2 | ℱ t] ω ≤
        potentialStepSqBound d p L U f qLow qHigh := by
  intro ℱ V; have hf1 := (mem_classS.mp hf).1
  have hV_L2 : ∀ k, MemLp (V k) 2 P :=
    memLp_two_potential_esChain hd hf p hqLow hqHigh hθ₀ hz hindep hlaw
  have hVt_sm : StronglyMeasurable[ℱ t] (V t) :=
    ((measurable_potential p L hf1.measurable qLow qHigh).comp
      (measurable_esChain_esFiltration p hf1.measurable θ₀ hz t)).stronglyMeasurable
  let Y : Ω → ℝ := fun ω ↦ V (t + 1) ω - V t ω; let mY : Ω → ℝ := P[Y | ℱ t]
  have hY_L2 : MemLp Y 2 P := (hV_L2 (t + 1)).sub (hV_L2 t)
  have hmY_L2 : MemLp mY 2 P := hY_L2.condExp one_le_two
  have hsub_ae : (fun ω ↦ V (t + 1) ω - P[V (t + 1) | ℱ t] ω) =ᵐ[P] fun ω ↦ Y ω - mY ω := by
    have hVt_ce := condExp_of_stronglyMeasurable (ℱ.le t) hVt_sm ((hV_L2 t).integrable one_le_two)
    filter_upwards [condExp_sub ((hV_L2 (t + 1)).integrable one_le_two)
      ((hV_L2 t).integrable one_le_two) (ℱ t)] with ω hsub
    have hsub' : mY ω = P[V (t + 1) | ℱ t] ω - P[V t | ℱ t] ω := hsub
    dsimp only [Y]; rw [hsub', hVt_ce]; ring
  have hvar_eq : P[fun ω' ↦ (V (t + 1) ω' - P[V (t + 1) | ℱ t] ω') ^ 2 | ℱ t] =ᵐ[P]
      P[fun ω' ↦ (Y ω' - mY ω') ^ 2 | ℱ t] :=
    condExp_congr_ae (hsub_ae.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])
  have hvar_le_Y2 : P[fun ω' ↦ (Y ω' - mY ω') ^ 2 | ℱ t] ≤ᵐ[P] P[fun ω' ↦ Y ω' ^ 2 | ℱ t] := by
    have hcross : P[fun ω' ↦ mY ω' * Y ω' | ℱ t] =ᵐ[P] fun ω' ↦ mY ω' * mY ω' := by
      have hpull := condExp_mul_of_stronglyMeasurable_left
        (stronglyMeasurable_condExp (m := ℱ t) (f := Y) (μ := P))
        (hmY_L2.integrable_mul hY_L2) (hY_L2.integrable one_le_two)
      have hmul_eq : mY * Y = fun ω' ↦ mY ω' * Y ω' := rfl
      have hmul_eq' : mY * mY = fun ω' ↦ mY ω' * mY ω' := rfl
      simpa only [mY, hmul_eq, hmul_eq'] using hpull
    have hmY2_ce : P[fun ω' ↦ mY ω' ^ 2 | ℱ t] = fun ω' ↦ mY ω' ^ 2 :=
      condExp_of_stronglyMeasurable (ℱ.le t) (stronglyMeasurable_condExp.pow 2) hmY_L2.integrable_sq
    have hexp_eq : (fun ω' ↦ (Y ω' - mY ω') ^ 2) =
        fun ω' ↦ (Y ω' ^ 2 - (2 : ℝ) * (mY ω' * Y ω')) + mY ω' ^ 2 := funext fun _ ↦ by ring
    have h1 := hY_L2.integrable_sq; have h3 := hmY_L2.integrable_sq
    have h2 : Integrable (fun ω' ↦ (2 : ℝ) * (mY ω' * Y ω')) P :=
      (hmY_L2.integrable_mul hY_L2).const_mul 2
    rw [hexp_eq]
    filter_upwards [condExp_add (h1.sub h2) h3 (ℱ t), condExp_sub h1 h2 (ℱ t),
      condExp_smul (2 : ℝ) (fun ω' ↦ mY ω' * Y ω') (ℱ t), hcross] with ω ha hs hsm hc
    have ha' : P[fun ω' ↦ (Y ω' ^ 2 - 2 * (mY ω' * Y ω')) + mY ω' ^ 2 | ℱ t] ω =
        P[fun ω' ↦ Y ω' ^ 2 - 2 * (mY ω' * Y ω') | ℱ t] ω + P[fun ω' ↦ mY ω' ^ 2 | ℱ t] ω := ha
    have hs' : P[fun ω' ↦ Y ω' ^ 2 - 2 * (mY ω' * Y ω') | ℱ t] ω =
        P[fun ω' ↦ Y ω' ^ 2 | ℱ t] ω - P[fun ω' ↦ 2 * (mY ω' * Y ω') | ℱ t] ω := hs
    have hsm' : P[fun ω' ↦ 2 * (mY ω' * Y ω') | ℱ t] ω =
        2 * P[fun ω' ↦ mY ω' * Y ω' | ℱ t] ω := hsm
    rw [ha', hs', hsm', hc, hmY2_ce]; nlinarith [sq_nonneg (mY ω)]
  let ψ : ESState d × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    (potential p L f qLow qHigh (esNext p f q.1 q.2) - potential p L f qLow qHigh q.1) ^ 2
  have hψ_sm : StronglyMeasurable ψ :=
    ((((measurable_potential p L hf1.measurable qLow qHigh).comp
      (measurable_esNext p hf1.measurable)).sub
      ((measurable_potential p L hf1.measurable qLow qHigh).comp measurable_fst)).pow_const
      2).stronglyMeasurable
  have hY2_eq : (fun ω' ↦ Y ω' ^ 2) = fun ω' ↦ ψ (esChain p f θ₀ z t ω', z t ω') :=
    funext fun ω' ↦ by simp only [Y, V, ψ, esChain_succ]
  have hY2_freeze : P[fun ω' ↦ Y ω' ^ 2 | ℱ t] =ᵐ[P]
      fun ω ↦ ∫ y, ψ (esChain p f θ₀ z t ω, y) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    have hY2_int := integrable_sq_potential_chain_step hd hf p hqLow hqHigh hθ₀ hz hindep hlaw t
    rw [hY2_eq] at hY2_int ⊢
    exact condExp_esChain_step_ae_eq p hf1.measurable θ₀ hz hindep hlaw t hψ_sm hY2_int
  have hnonneg : (0 : Ω → ℝ) ≤ᵐ[P]
      P[fun ω' ↦ (V (t + 1) ω' - P[V (t + 1) | ℱ t] ω') ^ 2 | ℱ t] :=
    condExp_nonneg (ae_of_all P fun _ ↦ show (0 : ℝ) ≤ _ from sq_nonneg _)
  filter_upwards [hnonneg, hvar_eq, hvar_le_Y2, hY2_freeze,
    ae_esChain_mem_esStateZero (by omega) p hf1.measurable hθ₀ hz hindep hlaw]
    with ω hnn hveq hvle hfr hmem
  refine ⟨hnn, ?_⟩; rw [hveq]
  exact hvle.trans
    (hfr.le.trans (integral_sq_potential_next_sub_le hd hf p hqLow hqHigh (hmem t)).2)

/-- **Lemma 7 (`lemma:v_variance_bound`, L1632–1635; proof L4201–4294)**: for `3 < d`,
`f ∈ 𝒮_{d, L, U}`, `q^low ∈ I_q`, `q^high ∈ I_q^high(q^low)`, and `θ_0 ∈ Θ_0`,
the conditional variance series `∑_t Var[V(θ_{t+1}) | ℱ_t] / (t + 1)^2` converges almost surely
(matching Condition C3 of Proposition 2(I) in `InvarianceAndMartingale.lean`). -/
theorem lemma_v_variance_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 3 < d) (hf : f ∈ classS d L U) (p : ESParams)
    {qLow qHigh : ℝ} (hqLow : qLow ∈ intervalIq f) (hqHigh : qHigh ∈ intervalIqHigh p f qLow)
    {θ₀ : ESState d} (hθ₀ : θ₀ ∈ esStateZero d)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hz : ∀ k, Measurable (z k))
    (hindep : iIndepFun z P)
    (hlaw : ∀ k, HasLaw (z k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    let ℱ := esFiltration p (mem_classS.mp hf).1.measurable θ₀ hz
    let V := fun k ω ↦ potential p L f qLow qHigh (esChain p f θ₀ z k ω)
    ∀ᵐ ω ∂P, Summable (fun t : ℕ ↦
      P[fun ω' ↦ (V (t + 1) ω' - P[V (t + 1) | ℱ t] ω') ^ 2 | ℱ t] ω / ((t : ℝ) + 1) ^ 2) := by
  intro ℱ V; let C : ℝ := potentialStepSqBound d p L U f qLow qHigh
  have hsum_base : Summable (fun t : ℕ ↦ C / ((t : ℝ) + 1) ^ 2) := by
    have h2 : Summable (fun t : ℕ ↦ (((t + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) 1).mpr
        (Real.summable_nat_pow_inv.mpr one_lt_two)
    exact (h2.mul_left C).congr fun t ↦ by rw [Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
  filter_upwards [ae_all_iff.mpr fun t ↦
      condVar_potential_ae_le hd hf p hqLow hqHigh hθ₀ hz hindep hlaw t] with ω hω
  exact Summable.of_nonneg_of_le (fun t ↦ div_nonneg (hω t).1 (sq_nonneg _))
    (fun t ↦ div_le_div_of_nonneg_right (hω t).2 (sq_nonneg _)) hsum_base

end Lemma7

end Papers.arxiv_2209_12467
