module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Kuruzov, Mohammad Alkousa, Fedor
   Stonyakin, Alexander Gasnikov, "Gradient-Type Methods For Decentralized Optimization Problems
   With Polyak-{\L}ojasiewicz Condition Over Time-Varying Networks", arXiv:2210.03810 (v2),
   https://arxiv.org/abs/2210.03810. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2210_03810.MinimizationDet

import PaperLib.Optimization.Minimax.InexactDescent
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Stochastic Decentralized Gradient Descent under the PL Condition

Formalizes decentralized gradient descent with multi-round consensus driven by a stochastic
`(δ, σ²)`-biased gradient oracle, proving measurability, `L²` integrability, and stepwise
independence of the random iterates, conditional bias and noise variance bounds, general Hilbert
space stochastic inexact Polyak–Łojasiewicz convergence, the repaired stochastic consensus round
complexity and main convergence guarantees (including small-stepsize noise reduction), and a
genuine probability-space counterexample to the unamended stochastic consensus bound formula under
standard Lean axioms for Kuruzov–Alkousa–Stonyakin–Gasnikov (`arXiv:2210.03810v2`).

## Main declarations

* `Papers.«arxiv-2210.03810».stochDgdConsensus`, `stochDgdConsensusPreStep`,
  `measurable_stochDgdConsensus`, `indepFun_stochDgdConsensus`, `memLp_stochDgdConsensus`,
  `memLp_stochDgdConsensusPreStep`: stochastic decentralized gradient descent and regularity.
* `Papers.«arxiv-2210.03810».integral_norm_oracle_sub_stackedGrad_consensusProj_sq_le`,
  `est_noise_step_le`, `lemma_est_noise`: conditional bias and noise variance bounds.
* `Papers.«arxiv-2210.03810».stoch_inexact_pl_descent_step_le`, `lemma_conv_stoch_pl`,
  `lemma_conv_stoch_pl_of_condExp`, `lemma_conv_stoch_pl_condExp`: stochastic inexact PL descent.
* `Papers.«arxiv-2210.03810».stochInexactSq`, `stochConsensusBound`,
  `stochDgdConsensus_convergence_rate`,
  `integral_norm_stochDgdConsensusPreStep_sub_consensusProj_sq_le`,
  `stochDgdConsensus_invariance_and_rate`, `theorem_main_theorem_stoch`,
  `stochDgdConsensus_small_stepsize`: repaired consensus bound, main stochastic theorem, and
  small-stepsize noise reduction.
* `Papers.«arxiv-2210.03810».paperStochBoundD`, `erratum1_stoch_counterexample_k0`: literal
  displayed stochastic consensus formula and verified counterexample.

## Source correspondence

Read against `main.tex` (Section 3, Remarks 1–2, and Appendices A–C, `arXiv:2210.03810v2`):

* Algorithm 2 (`\label{alg:base_alg}`, stochastic oracle regime): `stochDgdConsensus`,
  `stochDgdConsensusPreStep`, `netAvg_stochDgdConsensus_succ`,
  `consensusProj_stochDgdConsensus_succ`.
* Lemma 3.2 (`\label{est_noise_lemma}`) and Appendix A (`\label{app:noise_est}`):
  `integral_norm_oracle_sub_stackedGrad_consensusProj_sq_le`, `est_noise_step_le`,
  `lemma_est_noise`.
* Lemma 3.3 (`\label{lemma_conv}`, `\label{convergence_rate_lemma}`) and Appendix B
  (`\label{app:proof_lemma_conv}`): `stoch_inexact_pl_descent_step_le`, `lemma_conv_stoch_pl`,
  `lemma_conv_stoch_pl_of_condExp`, `lemma_conv_stoch_pl_condExp`.
* Theorem 3.4 (`\label{theorem:main_theorem_full}`, `\label{quality_x}`), Remark 1, and Appendix C
  (`\label{app:proof_main_theorem_full}`): `stochInexactSq`, `stochConsensusBound`,
  `stochDgdConsensus_convergence_rate`,
  `integral_norm_stochDgdConsensusPreStep_sub_consensusProj_sq_le`,
  `stochDgdConsensus_invariance_and_rate`, `theorem_main_theorem_stoch`,
  `stochDgdConsensus_small_stepsize`.
* Note on consensus bound `D` in Theorem 3.4 and Appendix C: the displayed consensus bound `D`
  multiplies the initial suboptimality gap by `(1 - μ / L_g)` (omitting the `k = 0` outer step
  where the exponent is `0`), uses `L_g²` in place of `L_l²` when bounding
  `‖∇F(X̄^k) - ∇F(X̄^*)‖²`, and writes `(γ² + 1 / μ²)` rather than `γ² * (1 + L_l² / μ²)`. The
  literal formula is recorded as `paperStochBoundD` and refuted at `μ = L_g` by
  `erratum1_stoch_counterexample_k0`, while `stochConsensusBound` provides the sharp repaired bound.
-/

public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators Matrix RealInnerProductSpace

namespace Papers.arxiv_2210_03810

/-! ### 1. Stochastic Decentralized Gradient Descent and Iterate Regularity -/

section StochasticAlgorithm

section StepDefs
variable {n : ℕ} {E Ξ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (gTil : NetSpace n E → Ξ → NetSpace n E)
  (γ : ℝ) (T : ℕ → ℕ) (X₀ : NetSpace n E) (ξ : ℕ → Ω → Ξ)

/-- Stochastic decentralized gradient descent with multi-round consensus starting at `X₀`. -/
def stochDgdConsensus : ℕ → Ω → NetSpace n E
  | 0, _ => X₀
  | k + 1, ω =>
      let Xk := stochDgdConsensus k ω
      consensusRun W (commClock T k) (T k) (Xk - γ • gTil Xk (ξ k ω))

/-- Initial iterate of `stochDgdConsensus`. -/
@[simp, grind =] theorem stochDgdConsensus_zero (ω : Ω) :
    stochDgdConsensus W gTil γ T X₀ ξ 0 ω = X₀ := by rfl
/-- Outer-step recurrence of `stochDgdConsensus`. -/
@[simp, grind =] theorem stochDgdConsensus_succ (k : ℕ) (ω : Ω) :
    stochDgdConsensus W gTil γ T X₀ ξ (k + 1) ω = consensusRun W (commClock T k) (T k)
      (stochDgdConsensus W gTil γ T X₀ ξ k ω -
        γ • gTil (stochDgdConsensus W gTil γ T X₀ ξ k ω) (ξ k ω)) := by rfl

/-- Defining recurrence characterization of `stochDgdConsensus`. -/
theorem stochDgdConsensus_def (k : ℕ) (ω : Ω) :
    stochDgdConsensus W gTil γ T X₀ ξ k ω = Nat.casesOn k X₀ (fun m ↦
      consensusRun W (commClock T m) (T m)
        (stochDgdConsensus W gTil γ T X₀ ξ m ω -
          γ • gTil (stochDgdConsensus W gTil γ T X₀ ξ m ω) (ξ m ω))) := by
  cases k <;> rfl

/-- Pre-consensus stochastic local gradient step `X^k(ω) - γ • gTil (X^k(ω)) (ξ_k(ω))`. -/
def stochDgdConsensusPreStep (k : ℕ) (ω : Ω) : NetSpace n E :=
  stochDgdConsensus W gTil γ T X₀ ξ k ω -
    γ • gTil (stochDgdConsensus W gTil γ T X₀ ξ k ω) (ξ k ω)

/-- Unapplied defining formula for `stochDgdConsensusPreStep`. -/
theorem stochDgdConsensusPreStep_def : stochDgdConsensusPreStep W gTil γ T X₀ ξ = fun k ω ↦
    stochDgdConsensus W gTil γ T X₀ ξ k ω -
      γ • gTil (stochDgdConsensus W gTil γ T X₀ ξ k ω) (ξ k ω) := by rfl
/-- Evaluation of `stochDgdConsensusPreStep` at outer step `k` and sample `ω`. -/
@[simp, grind =] theorem stochDgdConsensusPreStep_apply (k : ℕ) (ω : Ω) :
    stochDgdConsensusPreStep W gTil γ T X₀ ξ k ω = stochDgdConsensus W gTil γ T X₀ ξ k ω -
      γ • gTil (stochDgdConsensus W gTil γ T X₀ ξ k ω) (ξ k ω) := by rfl
/-- Outer-step recurrence of `stochDgdConsensus` expressed via `stochDgdConsensusPreStep`. -/
theorem stochDgdConsensus_preStep (k : ℕ) (ω : Ω) :
    stochDgdConsensus W gTil γ T X₀ ξ (k + 1) ω =
      consensusRun W (commClock T k) (T k) (stochDgdConsensusPreStep W gTil γ T X₀ ξ k ω) := by rfl

end StepDefs

section StepAvgAndProj
variable {n : ℕ} {E Ξ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Under `∀ t, 1 ᵥ* W t = 1`, `netAvg` of `stochDgdConsensus` evolves by the averaged step. -/
theorem netAvg_stochDgdConsensus_succ {W : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hcol : ∀ t, 1 ᵥ* W t = 1) (gTil : NetSpace n E → Ξ → NetSpace n E)
    (γ : ℝ) (T : ℕ → ℕ) (X₀ : NetSpace n E) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    netAvg (stochDgdConsensus W gTil γ T X₀ ξ (k + 1) ω) =
      netAvg (stochDgdConsensus W gTil γ T X₀ ξ k ω) -
        γ • netAvg (gTil (stochDgdConsensus W gTil γ T X₀ ξ k ω) (ξ k ω)) := by
  rw [stochDgdConsensus_succ, netAvg_consensusRun hcol, netAvg_sub, netAvg_smul]

/-- Under `∀ t, 1 ᵥ* W t = 1`, `consensusProj` of `X (k + 1)` equals `consensusProj` of pre-step. -/
theorem consensusProj_stochDgdConsensus_succ {W : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hcol : ∀ t, 1 ᵥ* W t = 1) (gTil : NetSpace n E → Ξ → NetSpace n E)
    (γ : ℝ) (T : ℕ → ℕ) (X₀ : NetSpace n E) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    consensusProj (stochDgdConsensus W gTil γ T X₀ ξ (k + 1) ω) =
      consensusProj (stochDgdConsensusPreStep W gTil γ T X₀ ξ k ω) := by
  rw [stochDgdConsensus_preStep, consensusProj_consensusRun hcol]

end StepAvgAndProj

section MeasurabilityAndMoments
variable {n : ℕ} {E Ξ Ω : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace Ξ] [MeasurableSpace Ω] {P : Measure Ω} {D : Measure Ξ}

private def stochPrefixMap (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (gTil : NetSpace n E → Ξ → NetSpace n E) (γ : ℝ) (T : ℕ → ℕ) (X₀ : NetSpace n E) :
    (k : ℕ) → (Finset.range k → Ξ) → NetSpace n E
  | 0, _ => X₀
  | k + 1, z =>
      let Xk := stochPrefixMap W gTil γ T X₀ k fun j ↦
        z ⟨j.1, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 j.2))⟩
      consensusRun W (commClock T k) (T k)
        (Xk - γ • gTil Xk (z ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩))

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace Ξ] [MeasurableSpace Ω] in
private lemma stochDgdConsensus_eq_prefixMap (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (gTil : NetSpace n E → Ξ → NetSpace n E) (γ : ℝ) (T : ℕ → ℕ) (X₀ : NetSpace n E)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    stochDgdConsensus W gTil γ T X₀ ξ k ω =
      stochPrefixMap W gTil γ T X₀ k (fun j : Finset.range k ↦ ξ j.1 ω) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [stochDgdConsensus_succ, stochPrefixMap, ih]

omit [CompleteSpace E] [MeasurableSpace Ω] in
private lemma measurable_stochPrefixMap (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    {gTil : NetSpace n E → Ξ → NetSpace n E} (hgTil : StronglyMeasurable (Function.uncurry gTil))
    (γ : ℝ) (T : ℕ → ℕ) (X₀ : NetSpace n E) (k : ℕ) :
    Measurable (stochPrefixMap W gTil γ T X₀ k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hrest : Measurable (fun (z : Finset.range (k + 1) → Ξ) (j : Finset.range k) ↦
        z ⟨j.1, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 j.2))⟩) :=
      measurable_pi_iff.2 fun j ↦ measurable_pi_apply
        (⟨j.1, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 j.2))⟩ :
          Finset.range (k + 1))
    have hXk := ih.comp hrest
    have hzk : Measurable (fun z : Finset.range (k + 1) → Ξ ↦
        z ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩) := measurable_pi_apply _
    exact (continuous_consensusRun W (commClock T k) (T k)).measurable.comp
      (hXk.sub ((hgTil.measurable.comp (hXk.prodMk hzk)).const_smul γ))

omit [CompleteSpace E] in
/-- Measurability of `stochDgdConsensus W gTil γ T X₀ ξ k` from measurable noise draws `ξ`. -/
theorem measurable_stochDgdConsensus (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    {gTil : NetSpace n E → Ξ → NetSpace n E} (hgTil : StronglyMeasurable (Function.uncurry gTil))
    (γ : ℝ) (T : ℕ → ℕ) (X₀ : NetSpace n E) {ξ : ℕ → Ω → Ξ} (hξ_meas : ∀ k, Measurable (ξ k))
    (k : ℕ) : Measurable (stochDgdConsensus W gTil γ T X₀ ξ k) := by
  rw [show stochDgdConsensus W gTil γ T X₀ ξ k =
      stochPrefixMap W gTil γ T X₀ k ∘ fun ω (j : Finset.range k) ↦ ξ j.1 ω from
    funext (stochDgdConsensus_eq_prefixMap W gTil γ T X₀ ξ k)]
  exact (measurable_stochPrefixMap W hgTil γ T X₀ k).comp
    (measurable_pi_iff.2 fun j ↦ hξ_meas j.1)

omit [CompleteSpace E] in
/-- Stepwise independence of `stochDgdConsensus W gTil γ T X₀ ξ k` and `ξ k` under `iIndepFun`. -/
theorem indepFun_stochDgdConsensus (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    {gTil : NetSpace n E → Ξ → NetSpace n E} (hgTil : StronglyMeasurable (Function.uncurry gTil))
    (γ : ℝ) (T : ℕ → ℕ) (X₀ : NetSpace n E) {ξ : ℕ → Ω → Ξ}
    (h_indep : ProbabilityTheory.iIndepFun ξ P) (hξ_meas : ∀ k, Measurable (ξ k)) (k : ℕ) :
    ProbabilityTheory.IndepFun (stochDgdConsensus W gTil γ T X₀ ξ k) (ξ k) P := by
  have hdisj : Disjoint (Finset.range k) ({k} : Finset ℕ) :=
    Finset.disjoint_singleton_right.2 Finset.notMem_range_self
  have hcomp := (h_indep.indepFun_finset (Finset.range k) ({k} : Finset ℕ) hdisj hξ_meas).comp
    (measurable_stochPrefixMap W hgTil γ T X₀ k)
    (measurable_pi_apply ⟨k, Finset.mem_singleton_self k⟩)
  have heq1 : (stochPrefixMap W gTil γ T X₀ k ∘ fun ω (j : Finset.range k) ↦ ξ j.1 ω) =
      stochDgdConsensus W gTil γ T X₀ ξ k :=
    (funext (stochDgdConsensus_eq_prefixMap W gTil γ T X₀ ξ k)).symm
  rwa [heq1] at hcomp

omit [CompleteSpace E] in
/-- `L²(P)` membership of every iterate `stochDgdConsensus W gTil γ T X₀ ξ k`. -/
theorem memLp_stochDgdConsensus [IsProbabilityMeasure P] {L : Fin n → ℝ} {f : Fin n → E → ℝ}
    {g : Fin n → E → E} {δ σ : ℝ} {gTil : NetSpace n E → Ξ → NetSpace n E}
    (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (T : ℕ → ℕ) (X₀ : NetSpace n E)
    {ξ : ℕ → Ω → Ξ} (hSmooth : IsLocalSmoothFamily L f g)
    (hOracle : IsBiasedGradOracle δ σ (stackedGrad g) D gTil)
    (hgTil : StronglyMeasurable (Function.uncurry gTil))
    (h_indep : ProbabilityTheory.iIndepFun ξ P) (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_law : ∀ k, Measure.map (ξ k) P = D) (k : ℕ) :
    MemLp (stochDgdConsensus W gTil γ T X₀ ξ k) 2 P := by
  have : IsProbabilityMeasure D :=
    hξ_law 0 ▸ (Measure.isProbabilityMeasure_map_iff (hξ_meas 0).aemeasurable).2 inferInstance
  have hg_sm : StronglyMeasurable (stackedGrad g) :=
    hSmooth.hasLipschitzGrad_stackedObj.continuous_grad.stronglyMeasurable
  induction k with
  | zero => exact memLp_const X₀
  | succ k ih =>
    have hgTil_k := hOracle.memLp_comp hgTil hg_sm
      (measurable_stochDgdConsensus W hgTil γ T X₀ hξ_meas k) (hξ_meas k) (hξ_law k)
      (indepFun_stochDgdConsensus W hgTil γ T X₀ h_indep hξ_meas k)
      (memLp_grad_comp_of_memLp_two hSmooth.hasLipschitzGrad_stackedObj ih)
    have hZ_L2 : MemLp (stochDgdConsensusPreStep W gTil γ T X₀ ξ k) 2 P :=
      ih.sub (hgTil_k.const_smul γ)
    have hrun := (consensusRunCLM W (commClock T k) (T k)).comp_memLp' hZ_L2
    have heq : ⇑(consensusRunCLM W (commClock T k) (T k)) ∘
        stochDgdConsensusPreStep W gTil γ T X₀ ξ k =
        stochDgdConsensus W gTil γ T X₀ ξ (k + 1) :=
      funext fun ω ↦ (consensusRunCLM_apply W (commClock T k) (T k) _).trans
        (stochDgdConsensus_preStep W gTil γ T X₀ ξ k ω).symm
    rwa [heq] at hrun

omit [CompleteSpace E] in
/-- `L²(P)` membership of `stochDgdConsensusPreStep W gTil γ T X₀ ξ k`. -/
theorem memLp_stochDgdConsensusPreStep [IsProbabilityMeasure P] {L : Fin n → ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E} {δ σ : ℝ} {gTil : NetSpace n E → Ξ → NetSpace n E}
    (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (T : ℕ → ℕ) (X₀ : NetSpace n E)
    {ξ : ℕ → Ω → Ξ} (hSmooth : IsLocalSmoothFamily L f g)
    (hOracle : IsBiasedGradOracle δ σ (stackedGrad g) D gTil)
    (hgTil : StronglyMeasurable (Function.uncurry gTil))
    (h_indep : ProbabilityTheory.iIndepFun ξ P) (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_law : ∀ k, Measure.map (ξ k) P = D) (k : ℕ) :
    MemLp (stochDgdConsensusPreStep W gTil γ T X₀ ξ k) 2 P := by
  have : IsProbabilityMeasure D :=
    hξ_law 0 ▸ (Measure.isProbabilityMeasure_map_iff (hξ_meas 0).aemeasurable).2 inferInstance
  have hXk_L2 := memLp_stochDgdConsensus W γ T X₀ hSmooth hOracle hgTil h_indep hξ_meas hξ_law k
  have hg_sm : StronglyMeasurable (stackedGrad g) :=
    hSmooth.hasLipschitzGrad_stackedObj.continuous_grad.stronglyMeasurable
  have hgTil_k := hOracle.memLp_comp hgTil hg_sm
    (measurable_stochDgdConsensus W hgTil γ T X₀ hξ_meas k) (hξ_meas k) (hξ_law k)
    (indepFun_stochDgdConsensus W hgTil γ T X₀ h_indep hξ_meas k)
    (memLp_grad_comp_of_memLp_two hSmooth.hasLipschitzGrad_stackedObj hXk_L2)
  exact hXk_L2.sub (hgTil_k.const_smul γ)

end MeasurabilityAndMoments
end StochasticAlgorithm

/-! ### 2. Conditional Bias and Noise Estimation for Averaged Stochastic Gradients -/

section BiasAndNoiseEstimation
variable {n : ℕ} {E Ξ Ω : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace Ξ] [mΩ : MeasurableSpace Ω] {P : Measure Ω} {D : Measure Ξ}
  [IsProbabilityMeasure P]

@[instance_reducible]
private noncomputable def avgComap {n : ℕ} {F α : Type*} [AddCommMonoid F] [Module ℝ F]
    [MeasurableSpace F] (X : α → NetSpace n F) : MeasurableSpace α :=
  MeasurableSpace.comap (fun ω ↦ netAvg (X ω)) inferInstance

private lemma norm_add_sq_le_two_mul {F : Type*} [SeminormedAddCommGroup F] (u v : F) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2, sq_nonneg (‖u‖ - ‖v‖)]

private lemma norm_add_three_sq_le {F : Type*} [SeminormedAddCommGroup F] (u v w : F) :
    ‖u + v + w‖ ^ 2 ≤ 3 * ‖u‖ ^ 2 + 3 * ‖v‖ ^ 2 + 3 * ‖w‖ ^ 2 := by
  have htri : ‖u + v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ :=
    (norm_add_le (u + v) w).trans (by linarith [norm_add_le u v])
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
    sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖u‖ - ‖w‖), sq_nonneg (‖v‖ - ‖w‖)]

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace Ξ] mΩ in
private lemma norm_oracleMean_sub_stackedGrad_consensusProj_sq_le {L : Fin n → ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E} {δ σ : ℝ} {_mΞ : MeasurableSpace Ξ}
    {D' : Measure Ξ} {gTil : NetSpace n E → Ξ → NetSpace n E}
    (hSmooth : IsLocalSmoothFamily L f g)
    (hOracle : IsBiasedGradOracle δ σ (stackedGrad g) D' gTil) (X : NetSpace n E) :
    ‖oracleMean D' gTil X - stackedGrad g (consensusProj X)‖ ^ 2 ≤
      2 * δ ^ 2 + 2 * localLip L ^ 2 * ‖X - consensusProj X‖ ^ 2 := by
  have hsplit : oracleMean D' gTil X - stackedGrad g (consensusProj X) =
      (oracleMean D' gTil X - stackedGrad g X) +
        (stackedGrad g X - stackedGrad g (consensusProj X)) := by abel
  have h1 : ‖oracleMean D' gTil X - stackedGrad g X‖ ^ 2 ≤ δ ^ 2 := by
    rw [oracleMean_apply]; exact pow_le_pow_left₀ (norm_nonneg _) (hOracle.2.2.2.1 X) 2
  have h2 : ‖stackedGrad g X - stackedGrad g (consensusProj X)‖ ^ 2 ≤
      localLip L ^ 2 * ‖X - consensusProj X‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (hSmooth.hasLipschitzGrad_stackedObj.lipschitz X
      (consensusProj X)) 2).trans_eq (mul_pow _ _ 2)
  rw [hsplit]
  linarith [norm_add_sq_le_two_mul (oracleMean D' gTil X - stackedGrad g X)
    (stackedGrad g X - stackedGrad g (consensusProj X))]

/-- Second-moment deviation of `gTil (X ω) (ξ ω)` from `stackedGrad g (consensusProj (X ω))`. -/
theorem integral_norm_oracle_sub_stackedGrad_consensusProj_sq_le {L : Fin n → ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E} {δ σ δ' : ℝ}
    {gTil : NetSpace n E → Ξ → NetSpace n E} {X : Ω → NetSpace n E} {ξ : Ω → Ξ}
    (hSmooth : IsLocalSmoothFamily L f g)
    (hOracle : IsBiasedGradOracle δ σ (stackedGrad g) D gTil)
    (hgTil : StronglyMeasurable (Function.uncurry gTil))
    (hXm : Measurable X) (hX2 : MemLp X 2 P)
    (hξm : Measurable ξ) (hξ_law : Measure.map ξ P = D)
    (hindep : ProbabilityTheory.IndepFun X ξ P)
    (hcons : ∫ ω, ‖X ω - consensusProj (X ω)‖ ^ 2 ∂P ≤ δ') :
    ∫ ω, ‖gTil (X ω) (ξ ω) - stackedGrad g (consensusProj (X ω))‖ ^ 2 ∂P ≤
      σ ^ 2 + 2 * δ ^ 2 + 2 * localLip L ^ 2 * δ' := by
  have : IsProbabilityMeasure D :=
    hξ_law ▸ (Measure.isProbabilityMeasure_map_iff hξm.aemeasurable).2 inferInstance
  have hg_sm := hSmooth.hasLipschitzGrad_stackedObj.continuous_grad.stronglyMeasurable
  have hgX := memLp_grad_comp_of_memLp_two hSmooth.hasLipschitzGrad_stackedObj hX2
  let u : NetSpace n E → NetSpace n E := fun Z ↦ stackedGrad g (consensusProj Z)
  have hu_sm : StronglyMeasurable u :=
    (hSmooth.hasLipschitzGrad_stackedObj.continuous_grad.comp
      continuous_consensusProj).stronglyMeasurable
  have hprojX2 : MemLp (fun ω ↦ consensusProj (X ω)) 2 P := (consensusProjCLM n E).comp_memLp' hX2
  have huX : MemLp (u ∘ X) 2 P :=
    memLp_grad_comp_of_memLp_two hSmooth.hasLipschitzGrad_stackedObj hprojX2
  have hfub := hOracle.integral_norm_sub_sq_eq hgTil hg_sm hXm hξm hξ_law hindep hgX hu_sm huX
  have hnoise := hOracle.integral_noise_sq_le hgTil hXm hξm hξ_law hindep
  have hdiff_int : Integrable (fun ω ↦ ‖X ω - consensusProj (X ω)‖ ^ 2) P :=
    (hX2.sub hprojX2).integrable_norm_pow (by decide)
  have hbias_int : Integrable (fun ω ↦ ‖oracleMean D gTil (X ω) - u (X ω)‖ ^ 2) P :=
    ((hOracle.memLp_oracleMean_comp hgTil hXm hgX).1.sub huX).integrable_norm_pow (by decide)
  have hdom_int : Integrable
      (fun ω ↦ 2 * δ ^ 2 + 2 * localLip L ^ 2 * ‖X ω - consensusProj (X ω)‖ ^ 2) P :=
    (integrable_const (2 * δ ^ 2)).add (hdiff_int.const_mul (2 * localLip L ^ 2))
  have hbias_le : ∫ ω, ‖oracleMean D gTil (X ω) - u (X ω)‖ ^ 2 ∂P ≤
      2 * δ ^ 2 + 2 * localLip L ^ 2 * δ' := by
    calc ∫ ω, ‖oracleMean D gTil (X ω) - u (X ω)‖ ^ 2 ∂P
        ≤ ∫ ω, (2 * δ ^ 2 + 2 * localLip L ^ 2 * ‖X ω - consensusProj (X ω)‖ ^ 2) ∂P :=
          integral_mono hbias_int hdom_int fun ω ↦
            norm_oracleMean_sub_stackedGrad_consensusProj_sq_le hSmooth hOracle (X ω)
      _ = 2 * δ ^ 2 + 2 * localLip L ^ 2 * ∫ ω, ‖X ω - consensusProj (X ω)‖ ^ 2 ∂P := by
          rw [integral_add (integrable_const _) (hdiff_int.const_mul _), integral_const,
            integral_const_mul, probReal_univ, one_smul]
      _ ≤ 2 * δ ^ 2 + 2 * localLip L ^ 2 * δ' := by
          linarith [mul_le_mul_of_nonneg_left hcons (by positivity : 0 ≤ 2 * localLip L ^ 2)]
  change ∫ ω, ‖gTil (X ω) (ξ ω) - u (X ω)‖ ^ 2 ∂P ≤ _
  linarith

/-- Single-step conditional bias, total `L²` deviation, and conditional noise variance bounds for
`gBar ω = netAvg (gTil (X ω) (ξ ω))` given `comap (netAvg ∘ X)`. -/
theorem est_noise_step_le {L : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    {δ σ δ' : ℝ} {gTil : NetSpace n E → Ξ → NetSpace n E} {X : Ω → NetSpace n E} {ξ : Ω → Ξ}
    (hSmooth : IsLocalSmoothFamily L f g)
    (hOracle : IsBiasedGradOracle δ σ (stackedGrad g) D gTil)
    (hgTil : StronglyMeasurable (Function.uncurry gTil))
    (hXm : Measurable X) (hX2 : MemLp X 2 P)
    (hξm : Measurable ξ) (hξ_law : Measure.map ξ P = D)
    (hindep : ProbabilityTheory.IndepFun X ξ P)
    (hcons : ∫ ω, ‖X ω - consensusProj (X ω)‖ ^ 2 ∂P ≤ δ') :
    let gBar : Ω → E := fun ω ↦ netAvg (gTil (X ω) (ξ ω))
    let mx : MeasurableSpace Ω := MeasurableSpace.comap (fun ω ↦ netAvg (X ω)) inferInstance
    MemLp gBar 2 P ∧
      ∫ ω, ‖(P[gBar | mx]) ω - sumGrad g (netAvg (X ω))‖ ^ 2 ∂P ≤
        (2 * δ ^ 2 + 2 * localLip L ^ 2 * δ') / (n : ℝ) ∧
      ∫ ω, ‖gBar ω - sumGrad g (netAvg (X ω))‖ ^ 2 ∂P ≤
        (σ ^ 2 + 2 * δ ^ 2 + 2 * localLip L ^ 2 * δ') / (n : ℝ) ∧
      ∫ ω, ‖(P[gBar | mx]) ω - gBar ω‖ ^ 2 ∂P ≤
        (σ ^ 2 + 2 * δ ^ 2 + 2 * localLip L ^ 2 * δ') / (n : ℝ) ∧
      ∫ ω, ‖(P[gBar | mx]) ω - gBar ω‖ ^ 2 ∂P ≤
        (16 * localLip L ^ 2 * δ' + 18 * σ ^ 2 + 16 * δ ^ 2) / (n : ℝ) := by
  intro gBar
  change MemLp gBar 2 P ∧
    ∫ ω, ‖(P[gBar | avgComap X]) ω - sumGrad g (netAvg (X ω))‖ ^ 2 ∂P ≤ _ ∧
    ∫ ω, ‖gBar ω - sumGrad g (netAvg (X ω))‖ ^ 2 ∂P ≤ _ ∧
    ∫ ω, ‖(P[gBar | avgComap X]) ω - gBar ω‖ ^ 2 ∂P ≤ _ ∧
    ∫ ω, ‖(P[gBar | avgComap X]) ω - gBar ω‖ ^ 2 ∂P ≤ _
  have : IsProbabilityMeasure D :=
    hξ_law ▸ (Measure.isProbabilityMeasure_map_iff hξm.aemeasurable).2 inferInstance
  have hδ' : 0 ≤ δ' := (integral_nonneg fun _ ↦ sq_nonneg _).trans hcons
  have hg_sm := hSmooth.hasLipschitzGrad_stackedObj.continuous_grad.stronglyMeasurable
  have hgX := memLp_grad_comp_of_memLp_two hSmooth.hasLipschitzGrad_stackedObj hX2
  have hgTilX := hOracle.memLp_comp hgTil hg_sm hXm hξm hξ_law hindep hgX
  have hgBar_L2 : MemLp gBar 2 P := (netAvgCLM n E).comp_memLp' hgTilX
  have hmx_le_X : avgComap X ≤ MeasurableSpace.comap X inferInstance := by
    change MeasurableSpace.comap (netAvg ∘ X) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono continuous_netAvg.measurable.comap_le
  have hmx_le : avgComap X ≤ mΩ := hmx_le_X.trans hXm.comap_le
  let H : Ω → E := fun ω ↦ sumGrad g (netAvg (X ω))
  have hH_m : StronglyMeasurable[avgComap X] H :=
    hSmooth.hasLipschitzGrad_sumObj.continuous_grad.stronglyMeasurable.comp_measurable
      (comap_measurable fun ω ↦ netAvg (X ω))
  have hH_L2 : MemLp H 2 P := memLp_grad_comp_of_memLp_two hSmooth.hasLipschitzGrad_sumObj
    ((netAvgCLM n E).comp_memLp' hX2)
  let M : Ω → E := fun ω ↦ netAvg (oracleMean D gTil (X ω))
  have hM_L2 : MemLp M 2 P :=
    (netAvgCLM n E).comp_memLp' (hOracle.memLp_oracleMean_comp hgTil hXm hgX).1
  have hce_zero := hOracle.condExp_linear_sub_oracleMean_eq_zero (netAvgCLM n E) hgTil hg_sm
    hXm hξm hξ_law hindep hgX hmx_le_X
  have hbias_proj := (integral_norm_condExp_le_of_condExp_sub_zero hmx_le hgBar_L2 hM_L2 hH_m hH_L2
    hce_zero).2
  have hprojX2 : MemLp (fun ω ↦ consensusProj (X ω)) 2 P := (consensusProjCLM n E).comp_memLp' hX2
  have hdiff_int : Integrable (fun ω ↦ ‖X ω - consensusProj (X ω)‖ ^ 2) P :=
    (hX2.sub hprojX2).integrable_norm_pow (by decide)
  have hMH_int : Integrable (fun ω ↦ ‖M ω - H ω‖ ^ 2) P :=
    (hM_L2.sub hH_L2).integrable_norm_pow (by decide)
  have hdom_bias : Integrable (fun ω ↦
      (n : ℝ)⁻¹ * (2 * δ ^ 2 + 2 * localLip L ^ 2 * ‖X ω - consensusProj (X ω)‖ ^ 2)) P :=
    ((integrable_const (2 * δ ^ 2)).add
      (hdiff_int.const_mul (2 * localLip L ^ 2))).const_mul (n : ℝ)⁻¹
  have hMH_le : ∫ ω, ‖M ω - H ω‖ ^ 2 ∂P ≤ (2 * δ ^ 2 + 2 * localLip L ^ 2 * δ') / (n : ℝ) := by
    calc ∫ ω, ‖M ω - H ω‖ ^ 2 ∂P
        ≤ ∫ ω, (n : ℝ)⁻¹ *
            (2 * δ ^ 2 + 2 * localLip L ^ 2 * ‖X ω - consensusProj (X ω)‖ ^ 2) ∂P := by
          refine integral_mono hMH_int hdom_bias fun ω ↦ ?_
          have hsub_eq : M ω - H ω =
              netAvg (oracleMean D gTil (X ω) - stackedGrad g (consensusProj (X ω))) := by
            dsimp only [M, H]; rw [← netAvg_stackedGrad_consensusProj g (X ω), ← netAvg_sub]
          rw [hsub_eq]
          exact (norm_netAvg_sq_le _).trans (mul_le_mul_of_nonneg_left
            (norm_oracleMean_sub_stackedGrad_consensusProj_sq_le hSmooth hOracle (X ω))
            (inv_nonneg.2 (Nat.cast_nonneg n)))
      _ = (n : ℝ)⁻¹ * (2 * δ ^ 2 + 2 * localLip L ^ 2 * ∫ ω, ‖X ω - consensusProj (X ω)‖ ^ 2 ∂P) :=
          by rw [integral_const_mul, integral_add (integrable_const _) (hdiff_int.const_mul _),
               integral_const, integral_const_mul, probReal_univ, one_smul]
      _ ≤ (2 * δ ^ 2 + 2 * localLip L ^ 2 * δ') / (n : ℝ) := by
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left
            (by linarith [mul_le_mul_of_nonneg_left hcons (by positivity : 0 ≤ 2 * localLip L ^ 2)])
            (inv_nonneg.2 (Nat.cast_nonneg n))
  have hbias_bound := hbias_proj.trans hMH_le
  have hstacked_tot := integral_norm_oracle_sub_stackedGrad_consensusProj_sq_le hSmooth hOracle
    hgTil hXm hX2 hξm hξ_law hindep hcons
  have huX_L2 : MemLp (fun ω ↦ stackedGrad g (consensusProj (X ω))) 2 P :=
    memLp_grad_comp_of_memLp_two hSmooth.hasLipschitzGrad_stackedObj hprojX2
  have hstacked_int : Integrable
      (fun ω ↦ ‖gTil (X ω) (ξ ω) - stackedGrad g (consensusProj (X ω))‖ ^ 2) P :=
    (hgTilX.sub huX_L2).integrable_norm_pow (by decide)
  have hgBarH_int : Integrable (fun ω ↦ ‖gBar ω - H ω‖ ^ 2) P :=
    (hgBar_L2.sub hH_L2).integrable_norm_pow (by decide)
  have htot_bound : ∫ ω, ‖gBar ω - H ω‖ ^ 2 ∂P ≤
      (σ ^ 2 + 2 * δ ^ 2 + 2 * localLip L ^ 2 * δ') / (n : ℝ) := by
    calc ∫ ω, ‖gBar ω - H ω‖ ^ 2 ∂P
        ≤ ∫ ω, (n : ℝ)⁻¹ * ‖gTil (X ω) (ξ ω) - stackedGrad g (consensusProj (X ω))‖ ^ 2 ∂P := by
          refine integral_mono hgBarH_int (hstacked_int.const_mul (n : ℝ)⁻¹) fun ω ↦ ?_
          have hsub_eq : gBar ω - H ω =
              netAvg (gTil (X ω) (ξ ω) - stackedGrad g (consensusProj (X ω))) := by
            dsimp only [gBar, H]; rw [← netAvg_stackedGrad_consensusProj g (X ω), ← netAvg_sub]
          rw [hsub_eq]; exact norm_netAvg_sq_le _
      _ = (n : ℝ)⁻¹ * ∫ ω, ‖gTil (X ω) (ξ ω) - stackedGrad g (consensusProj (X ω))‖ ^ 2 ∂P :=
          integral_const_mul _ _
      _ ≤ (σ ^ 2 + 2 * δ ^ 2 + 2 * localLip L ^ 2 * δ') / (n : ℝ) := by
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left hstacked_tot (inv_nonneg.2 (Nat.cast_nonneg n))
  have hpyth := integral_norm_condExp_sub_sq_add_noise_sq hmx_le hgBar_L2 hH_m hH_L2
  have hrev : ∫ ω, ‖(P[gBar | avgComap X]) ω - gBar ω‖ ^ 2 ∂P =
      ∫ ω, ‖gBar ω - (P[gBar | avgComap X]) ω‖ ^ 2 ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω ↦
      show ‖(P[gBar | avgComap X]) ω - gBar ω‖ ^ 2 = ‖gBar ω - (P[gBar | avgComap X]) ω‖ ^ 2 by
        rw [norm_sub_rev])
  have hce_nn : 0 ≤ ∫ ω, ‖(P[gBar | avgComap X]) ω - H ω‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hnoise_sharp : ∫ ω, ‖(P[gBar | avgComap X]) ω - gBar ω‖ ^ 2 ∂P ≤
      (σ ^ 2 + 2 * δ ^ 2 + 2 * localLip L ^ 2 * δ') / (n : ℝ) := by linarith
  have hnoise_paper : ∫ ω, ‖(P[gBar | avgComap X]) ω - gBar ω‖ ^ 2 ∂P ≤
      (16 * localLip L ^ 2 * δ' + 18 * σ ^ 2 + 16 * δ ^ 2) / (n : ℝ) := by
    refine hnoise_sharp.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n))
    have : 0 ≤ localLip L ^ 2 * δ' := mul_nonneg (sq_nonneg _) hδ'
    nlinarith [sq_nonneg σ, sq_nonneg δ]
  exact ⟨hgBar_L2, hbias_bound, htot_bound, hnoise_sharp, hnoise_paper⟩

/-- Iterate-specialized conditional bias and noise variance bounds for `stochDgdConsensus`. -/
theorem lemma_est_noise {L : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    {δ σ δ' γ : ℝ} {gTil : NetSpace n E → Ξ → NetSpace n E}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {T : ℕ → ℕ} {X₀ : NetSpace n E} {ξ : ℕ → Ω → Ξ}
    {k : ℕ} (hSmooth : IsLocalSmoothFamily L f g)
    (hOracle : IsBiasedGradOracle δ σ (stackedGrad g) D gTil)
    (hgTil : StronglyMeasurable (Function.uncurry gTil))
    (h_indep : ProbabilityTheory.iIndepFun ξ P) (hξ_meas : ∀ j, Measurable (ξ j))
    (hξ_law : ∀ j, Measure.map (ξ j) P = D)
    (hcons : ∀ j ≤ k,
      ∫ ω, ‖stochDgdConsensus W gTil γ T X₀ ξ j ω -
        consensusProj (stochDgdConsensus W gTil γ T X₀ ξ j ω)‖ ^ 2 ∂P ≤ δ') :
    let Xk := stochDgdConsensus W gTil γ T X₀ ξ k
    let gBar : Ω → E := fun ω ↦ netAvg (gTil (Xk ω) (ξ k ω))
    let mx : MeasurableSpace Ω := MeasurableSpace.comap (fun ω ↦ netAvg (Xk ω)) inferInstance
    MemLp gBar 2 P ∧
      ∫ ω, ‖(P[gBar | mx]) ω - sumGrad g (netAvg (Xk ω))‖ ^ 2 ∂P ≤
        (2 * δ ^ 2 + 2 * localLip L ^ 2 * δ') / (n : ℝ) ∧
      ∫ ω, ‖(P[gBar | mx]) ω - gBar ω‖ ^ 2 ∂P ≤
        (16 * localLip L ^ 2 * δ' + 18 * σ ^ 2 + 16 * δ ^ 2) / (n : ℝ) := by
  intro Xk gBar
  have hstep := est_noise_step_le hSmooth hOracle hgTil
    (measurable_stochDgdConsensus W hgTil γ T X₀ hξ_meas k)
    (memLp_stochDgdConsensus W γ T X₀ hSmooth hOracle hgTil h_indep hξ_meas hξ_law k)
    (hξ_meas k) (hξ_law k)
    (indepFun_stochDgdConsensus W hgTil γ T X₀ h_indep hξ_meas k) (hcons k le_rfl)
  exact ⟨hstep.1, hstep.2.1, hstep.2.2.2.2⟩

end BiasAndNoiseEstimation

/-! ### 3. Stochastic Inexact Polyak–Łojasiewicz Convergence -/

section StochasticInexactPL

section SingleStepPL
variable {Ω E : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma integral_inner_eq_zero_of_condExp_eq_zero (hm : m ≤ mΩ)
    {u v : Ω → E} (hu_m : StronglyMeasurable[m] u) (hu2 : MemLp u 2 P)
    (hv2 : MemLp v 2 P) (hv_ce : P[v | m] =ᵐ[P] 0) :
    Integrable (fun ω ↦ ⟪u ω, v ω⟫) P ∧ ∫ ω, ⟪u ω, v ω⟫ ∂P = 0 := by
  have hint : Integrable (fun ω ↦ ⟪u ω, v ω⟫) P := by
    refine (hu2.norm.integrable_mul hv2.norm).mono
      (hu2.aestronglyMeasurable.inner hv2.aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
    have hpos : 0 ≤ ‖u ω‖ * ‖v ω‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    change |⟪u ω, v ω⟫| ≤ ‖‖u ω‖ * ‖v ω‖‖
    rw [Real.norm_of_nonneg hpos]; exact abs_real_inner_le_norm _ _
  have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hu_m hint
    (hv2.integrable one_le_two)
  have hce_zero : P[fun ω ↦ ⟪u ω, v ω⟫ | m] =ᵐ[P] 0 := by
    filter_upwards [hpull, hv_ce] with ω h1 h2
    have h1' : (P[fun ω' ↦ ((innerSL ℝ) (u ω')) (v ω') | m]) ω =
        ((innerSL ℝ) (u ω)) ((P[v | m]) ω) := h1
    have h2' : (P[v | m]) ω = 0 := h2
    change (P[fun ω' ↦ ((innerSL ℝ) (u ω')) (v ω') | m]) ω = 0
    rw [h1', h2', map_zero]
  refine ⟨hint, ?_⟩
  calc ∫ ω, ⟪u ω, v ω⟫ ∂P
      = ∫ ω, (P[fun ω' ↦ ⟪u ω', v ω'⟫ | m]) ω ∂P := (integral_condExp hm).symm
    _ = 0 := by rw [integral_congr_ae hce_zero]; exact integral_zero _ _

/-- One-step expected descent inequality for stochastic inexact gradient descent under
`L`-smoothness, the PL condition, `m`-measurable iterate `x` and bias `b`, and zero-mean noise. -/
theorem stoch_inexact_pl_descent_step_le {L μ fStar γ δ σ : ℝ} {f : E → ℝ} {g : E → E}
    (hm : m ≤ mΩ) (hL : TauCeti.HasLipschitzGrad L f g) (hL_pos : 0 < L)
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar f g) (hγ₀ : 0 ≤ γ) (hγL : γ ≤ L⁻¹)
    {x xNext b noise : Ω → E} (hxm : StronglyMeasurable[m] x) (hx2 : MemLp x 2 P)
    (hbm : StronglyMeasurable[m] b) (hb2 : MemLp b 2 P)
    (hnoise2 : MemLp noise 2 P) (hnoise_ce : P[noise | m] =ᵐ[P] 0)
    (hstep : ∀ ω, xNext ω = x ω - γ • (g (x ω) + b ω + noise ω))
    (hb_sq : ∫ ω, ‖b ω‖ ^ 2 ∂P ≤ δ ^ 2) (hnoise_sq : ∫ ω, ‖noise ω‖ ^ 2 ∂P ≤ σ ^ 2) :
    ∫ ω, (f (xNext ω) - fStar) ∂P ≤ (1 - γ * μ) * ∫ ω, (f (x ω) - fStar) ∂P +
      (γ / 2) * δ ^ 2 + (L * γ ^ 2 / 2) * σ ^ 2 := by
  have hg_m : StronglyMeasurable[m] (fun ω ↦ g (x ω)) :=
    hL.continuous_grad.comp_stronglyMeasurable hxm
  have hg2 : MemLp (fun ω ↦ g (x ω)) 2 P := memLp_grad_comp_of_memLp_two hL hx2
  have hxNext2 : MemLp xNext 2 P := by
    rw [show xNext = fun ω ↦ x ω - γ • (g (x ω) + b ω + noise ω) from funext hstep]
    exact hx2.sub (((hg2.add hb2).add hnoise2).const_smul γ)
  let u : Ω → E := fun ω ↦ (L * γ ^ 2) • (g (x ω) + b ω) - γ • g (x ω)
  have hu_m : StronglyMeasurable[m] u :=
    ((hg_m.add hbm).const_smul (L * γ ^ 2)).sub (hg_m.const_smul γ)
  have hu2 : MemLp u 2 P := ((hg2.add hb2).const_smul (L * γ ^ 2)).sub (hg2.const_smul γ)
  obtain ⟨hinner_int, hinner_zero⟩ :=
    integral_inner_eq_zero_of_condExp_eq_zero hm hu_m hu2 hnoise2 hnoise_ce
  have hLγ : L * γ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hγL hL_pos.le).trans_eq (mul_inv_cancel₀ hL_pos.ne')
  have hpt : ∀ ω : Ω, f (xNext ω) - fStar ≤
      (1 - γ * μ) * (f (x ω) - fStar) + (γ / 2) * ‖b ω‖ ^ 2 +
        (L * γ ^ 2 / 2) * ‖noise ω‖ ^ 2 + ⟪u ω, noise ω⟫ := fun ω ↦ by
    have hdesc := Optimization.inexact_descent_step_le hL γ (x ω) (g (x ω) + b ω + noise ω)
    have hnsq := norm_add_sq_real (g (x ω) + b ω) (noise ω)
    have hbsq := norm_add_sq_real (g (x ω)) (b ω)
    have hin1 : ⟪g (x ω), g (x ω) + b ω + noise ω⟫ =
        ‖g (x ω)‖ ^ 2 + ⟪g (x ω), b ω⟫ + ⟪g (x ω), noise ω⟫ := by
      rw [inner_add_right, inner_add_right, real_inner_self_eq_norm_sq]
    have hin_u : ⟪u ω, noise ω⟫ =
        L * γ ^ 2 * ⟪g (x ω) + b ω, noise ω⟫ - γ * ⟪g (x ω), noise ω⟫ := by
      dsimp only [u]; rw [inner_sub_left, inner_smul_left, inner_smul_left]; simp
    rw [← hstep ω, hin1, hnsq] at hdesc
    have hquad : (L / 2) * γ ^ 2 * ‖g (x ω) + b ω‖ ^ 2 ≤ (γ / 2) * ‖g (x ω) + b ω‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    have hid : -γ * (‖g (x ω)‖ ^ 2 + ⟪g (x ω), b ω⟫ + ⟪g (x ω), noise ω⟫) +
        (L / 2) * γ ^ 2 * (2 * ⟪g (x ω) + b ω, noise ω⟫ + ‖noise ω‖ ^ 2) +
        (γ / 2) * ‖g (x ω) + b ω‖ ^ 2 =
        -(γ / 2) * ‖g (x ω)‖ ^ 2 + (γ / 2) * ‖b ω‖ ^ 2 +
          (L * γ ^ 2 / 2) * ‖noise ω‖ ^ 2 + ⟪u ω, noise ω⟫ := by
      rw [hbsq, hin_u]; ring
    have hpl := mul_le_mul_of_nonneg_left (hPL.two_mul_sub_le_norm_sq (x ω))
      (by positivity : 0 ≤ γ / 2)
    linarith
  have hIf_next := integrable_comp_sub_of_memLp_two hL hxNext2 fStar
  have hIf := (integrable_comp_sub_of_memLp_two hL hx2 fStar).const_mul (1 - γ * μ)
  have hIb := (hb2.integrable_norm_pow (by decide)).const_mul (γ / 2)
  have hIn := (hnoise2.integrable_norm_pow (by decide)).const_mul (L * γ ^ 2 / 2)
  have hI12 : Integrable (fun ω ↦
      (1 - γ * μ) * (f (x ω) - fStar) + (γ / 2) * ‖b ω‖ ^ 2) P := hIf.add hIb
  have hI123 : Integrable (fun ω ↦
      (1 - γ * μ) * (f (x ω) - fStar) + (γ / 2) * ‖b ω‖ ^ 2 +
        (L * γ ^ 2 / 2) * ‖noise ω‖ ^ 2) P := hI12.add hIn
  have hIrhs : Integrable (fun ω ↦
      (1 - γ * μ) * (f (x ω) - fStar) + (γ / 2) * ‖b ω‖ ^ 2 +
        (L * γ ^ 2 / 2) * ‖noise ω‖ ^ 2 + ⟪u ω, noise ω⟫) P := hI123.add hinner_int
  calc ∫ ω, (f (xNext ω) - fStar) ∂P
      ≤ ∫ ω, ((1 - γ * μ) * (f (x ω) - fStar) + (γ / 2) * ‖b ω‖ ^ 2 +
          (L * γ ^ 2 / 2) * ‖noise ω‖ ^ 2 + ⟪u ω, noise ω⟫) ∂P :=
        integral_mono hIf_next hIrhs hpt
    _ = (1 - γ * μ) * ∫ ω, (f (x ω) - fStar) ∂P +
          (γ / 2) * ∫ ω, ‖b ω‖ ^ 2 ∂P + (L * γ ^ 2 / 2) * ∫ ω, ‖noise ω‖ ^ 2 ∂P := by
        rw [integral_add hI123 hinner_int, integral_add hI12 hIn, integral_add hIf hIb,
          integral_const_mul, integral_const_mul, integral_const_mul, hinner_zero, add_zero]
    _ ≤ (1 - γ * μ) * ∫ ω, (f (x ω) - fStar) ∂P +
          (γ / 2) * δ ^ 2 + (L * γ ^ 2 / 2) * σ ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hb_sq (by positivity : 0 ≤ γ / 2),
          mul_le_mul_of_nonneg_left hnoise_sq (by positivity : 0 ≤ L * γ ^ 2 / 2)]

end SingleStepPL

section MultiStepPL
variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Iterated stochastic inexact Polyak–Łojasiewicz convergence bound on any complete real inner
product space under adapted bias `b j` and conditionally zero-mean noise `noise j`. -/
theorem lemma_conv_stoch_pl {L μ fStar γ δ σ : ℝ} {f : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad L f g) (hL_pos : 0 < L)
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar f g) (hγ₀ : 0 ≤ γ) (hγL : γ ≤ L⁻¹)
    {m : ℕ → MeasurableSpace Ω} {x b noise : ℕ → Ω → E} {k : ℕ}
    (hm : ∀ j < k, m j ≤ mΩ)
    (hxm : ∀ j < k, StronglyMeasurable[m j] (x j)) (hx2 : ∀ j < k, MemLp (x j) 2 P)
    (hbm : ∀ j < k, StronglyMeasurable[m j] (b j)) (hb2 : ∀ j < k, MemLp (b j) 2 P)
    (hnoise2 : ∀ j < k, MemLp (noise j) 2 P) (hnoise_ce : ∀ j < k, P[noise j | m j] =ᵐ[P] 0)
    (hstep : ∀ j < k, ∀ ω, x (j + 1) ω = x j ω - γ • (g (x j ω) + b j ω + noise j ω))
    (hb_sq : ∀ j < k, ∫ ω, ‖b j ω‖ ^ 2 ∂P ≤ δ ^ 2)
    (hnoise_sq : ∀ j < k, ∫ ω, ‖noise j ω‖ ^ 2 ∂P ≤ σ ^ 2) :
    ∫ ω, (f (x k ω) - fStar) ∂P ≤
      (1 - γ * μ) ^ k * ∫ ω, (f (x 0 ω) - fStar) ∂P +
        δ ^ 2 / (2 * μ) + L * γ * σ ^ 2 / (2 * μ) := by
  have hμ_pos : 0 < μ := hPL.pos
  have hfloor_nn : 0 ≤ δ ^ 2 / (2 * μ) + L * γ * σ ^ 2 / (2 * μ) := by positivity
  by_cases hne : ∃ y : E, f y ≠ fStar
  · obtain ⟨xStar, hxStar⟩ := optSet_nonempty hL hPL
    have hμL : μ ≤ L := mu_le_of_hasLipschitzGrad_of_isPolyakLojasiewicz hL hPL hxStar hne
    have h1_nn : 0 ≤ 1 - γ * μ := by
      have hγμ : γ * μ ≤ L⁻¹ * L := mul_le_mul hγL hμL hμ_pos.le (inv_pos.mpr hL_pos).le
      rw [inv_mul_cancel₀ hL_pos.ne'] at hγμ; linarith
    induction k with
    | zero => simp only [pow_zero, one_mul]; linarith
    | succ k ih =>
      have hk_prev := ih (fun j hj ↦ hm j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hxm j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hx2 j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hbm j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hb2 j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hnoise2 j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hnoise_ce j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hb_sq j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hnoise_sq j (Nat.lt_succ_of_lt hj))
      have hlt : k < k + 1 := Nat.lt_succ_self k
      have hone := stoch_inexact_pl_descent_step_le (hm k hlt) hL hL_pos hPL hγ₀ hγL
        (hxm k hlt) (hx2 k hlt) (hbm k hlt) (hb2 k hlt) (hnoise2 k hlt) (hnoise_ce k hlt)
        (hstep k hlt) (hb_sq k hlt) (hnoise_sq k hlt)
      set floor := δ ^ 2 / (2 * μ) + L * γ * σ ^ 2 / (2 * μ)
      have hfp : (1 - γ * μ) * floor + (γ / 2) * δ ^ 2 + (L * γ ^ 2 / 2) * σ ^ 2 = floor := by
        dsimp only [floor]; have := hμ_pos.ne'; field_simp; ring
      have hmul := mul_le_mul_of_nonneg_left hk_prev h1_nn
      have halg : (1 - γ * μ) ^ (k + 1) * ∫ ω, (f (x 0 ω) - fStar) ∂P + floor =
          (1 - γ * μ) * ((1 - γ * μ) ^ k * ∫ ω, (f (x 0 ω) - fStar) ∂P + floor) +
            (γ / 2) * δ ^ 2 + (L * γ ^ 2 / 2) * σ ^ 2 := by
        rw [mul_add, ← mul_assoc, ← pow_succ']; linarith
      linarith
  · push Not at hne
    have h0 : ∀ z : Ω → E, ∫ ω, (f (z ω) - fStar) ∂P = 0 := fun z ↦ by simp [hne]
    rw [h0 (x k), h0 (x 0), mul_zero, zero_add]; exact hfloor_nn

/-- Automatic conditional-expectation decomposition wrapper for `lemma_conv_stoch_pl` along an
arbitrary sequence of sub-σ-algebras `m j ≤ mΩ`. -/
theorem lemma_conv_stoch_pl_of_condExp {L μ fStar γ bSq sSq : ℝ} {f : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad L f g) (hL_pos : 0 < L)
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar f g) (hγ₀ : 0 ≤ γ) (hγL : γ ≤ L⁻¹)
    (hbSq : 0 ≤ bSq) (hsSq : 0 ≤ sSq)
    {m : ℕ → MeasurableSpace Ω} {x gHat : ℕ → Ω → E} {k : ℕ}
    (hm : ∀ j < k, m j ≤ mΩ)
    (hxm : ∀ j < k, StronglyMeasurable[m j] (x j)) (hx2 : ∀ j < k, MemLp (x j) 2 P)
    (hgHat2 : ∀ j < k, MemLp (gHat j) 2 P)
    (hstep : ∀ j < k, ∀ ω, x (j + 1) ω = x j ω - γ • gHat j ω)
    (hbias : ∀ j < k, ∫ ω, ‖(P[gHat j | m j]) ω - g (x j ω)‖ ^ 2 ∂P ≤ bSq)
    (hnoise : ∀ j < k, ∫ ω, ‖(P[gHat j | m j]) ω - gHat j ω‖ ^ 2 ∂P ≤ sSq) :
    ∫ ω, (f (x k ω) - fStar) ∂P ≤
      (1 - γ * μ) ^ k * ∫ ω, (f (x 0 ω) - fStar) ∂P +
        bSq / (2 * μ) + L * γ * sSq / (2 * μ) := by
  let b : ℕ → Ω → E := fun j ω ↦ (P[gHat j | m j]) ω - g (x j ω)
  let noise : ℕ → Ω → E := fun j ω ↦ gHat j ω - (P[gHat j | m j]) ω
  have hmain := lemma_conv_stoch_pl (δ := Real.sqrt bSq) (σ := Real.sqrt sSq) (b := b)
    (noise := noise) hL hL_pos hPL hγ₀ hγL hm hxm hx2
    (fun j hj ↦ stronglyMeasurable_condExp.sub
      (hL.continuous_grad.comp_stronglyMeasurable (hxm j hj)))
    (fun j hj ↦ (MemLp.condExp (m := m j) one_le_two (hgHat2 j hj)).sub
      (memLp_grad_comp_of_memLp_two hL (hx2 j hj)))
    (fun j hj ↦ (hgHat2 j hj).sub (MemLp.condExp (m := m j) one_le_two (hgHat2 j hj)))
    (fun j hj ↦ condExp_sub_self_ae_eq_zero (hm j hj) ((hgHat2 j hj).integrable one_le_two))
    (fun j hj ω ↦ by
      rw [hstep j hj ω]
      exact congrArg (fun v ↦ x j ω - γ • v) (by dsimp only [b, noise]; abel))
    (fun j hj ↦ by rw [Real.sq_sqrt hbSq]; exact hbias j hj)
    (fun j hj ↦ by
      rw [Real.sq_sqrt hsSq]
      have hrev : ∫ ω, ‖noise j ω‖ ^ 2 ∂P = ∫ ω, ‖(P[gHat j | m j]) ω - gHat j ω‖ ^ 2 ∂P :=
        integral_congr_ae (Eventually.of_forall fun ω ↦
          show ‖noise j ω‖ ^ 2 = ‖(P[gHat j | m j]) ω - gHat j ω‖ ^ 2 by
            dsimp only [noise]; rw [norm_sub_rev])
      exact hrev ▸ hnoise j hj)
  rwa [Real.sq_sqrt hbSq, Real.sq_sqrt hsSq] at hmain

/-- Conditional-expectation form of stochastic inexact PL convergence conditioning automatically on
`MeasurableSpace.comap (x j) inferInstance` for each step `j < k`. -/
theorem lemma_conv_stoch_pl_condExp [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {L μ fStar γ bSq sSq : ℝ} {f : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad L f g) (hL_pos : 0 < L)
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar f g) (hγ₀ : 0 ≤ γ) (hγL : γ ≤ L⁻¹)
    (hbSq : 0 ≤ bSq) (hsSq : 0 ≤ sSq)
    {x gHat : ℕ → Ω → E} {k : ℕ}
    (hxm : ∀ j < k, Measurable (x j)) (hx2 : ∀ j < k, MemLp (x j) 2 P)
    (hgHat2 : ∀ j < k, MemLp (gHat j) 2 P)
    (hstep : ∀ j < k, ∀ ω, x (j + 1) ω = x j ω - γ • gHat j ω)
    (hbias : ∀ j < k,
      ∫ ω, ‖(P[gHat j | MeasurableSpace.comap (x j) inferInstance]) ω - g (x j ω)‖ ^ 2 ∂P ≤ bSq)
    (hnoise : ∀ j < k,
      ∫ ω, ‖(P[gHat j | MeasurableSpace.comap (x j) inferInstance]) ω - gHat j ω‖ ^ 2 ∂P ≤ sSq) :
    ∫ ω, (f (x k ω) - fStar) ∂P ≤
      (1 - γ * μ) ^ k * ∫ ω, (f (x 0 ω) - fStar) ∂P +
        bSq / (2 * μ) + L * γ * sSq / (2 * μ) :=
  lemma_conv_stoch_pl_of_condExp hL hL_pos hPL hγ₀ hγL hbSq hsSq
    (m := fun j ↦ MeasurableSpace.comap (x j) inferInstance)
    (fun j hj ↦ (hxm j hj).comap_le)
    (fun j _ ↦ continuous_id.stronglyMeasurable.comp_measurable (comap_measurable (x j)))
    hx2 hgHat2 hstep hbias hnoise

end MultiStepPL
end StochasticInexactPL

/-! ### 4. Repaired Stochastic Consensus Bound, Main Theorem, and Small-Stepsize Refinement -/

section MainTheoremStoch

section RepairedStochBoundDefs

/-- Combined stochastic inexactness parameter `Δ² = 18 * (Ll² * δ' + σ² + δ²)`. -/
def stochInexactSq (Ll δ' σ δ : ℝ) : ℝ := 18 * (Ll ^ 2 * δ' + σ ^ 2 + δ ^ 2)

/-- Defining formula for `stochInexactSq`. -/
theorem stochInexactSq_def (Ll δ' σ δ : ℝ) :
    stochInexactSq Ll δ' σ δ = 18 * (Ll ^ 2 * δ' + σ ^ 2 + δ ^ 2) := by rfl
/-- Evaluation lemma for `stochInexactSq`. -/
@[simp, grind =] theorem stochInexactSq_apply (Ll δ' σ δ : ℝ) :
    stochInexactSq Ll δ' σ δ = 18 * (Ll ^ 2 * δ' + σ ^ 2 + δ ^ 2) := by rfl
/-- Nonnegativity of `stochInexactSq` whenever `0 ≤ δ'`. -/
theorem stochInexactSq_nonneg {Ll δ' σ δ : ℝ} (hδ' : 0 ≤ δ') :
    0 ≤ stochInexactSq Ll δ' σ δ := by rw [stochInexactSq_def]; positivity

/-- Repaired pre-consensus second-moment disagreement bound `D` for stochastic DGD. -/
noncomputable def stochConsensusBound {n : ℕ} (L : Fin n → ℝ) (μ δ' ΔSq γ gap Gopt : ℝ) : ℝ :=
  6 * γ ^ 2 * Gopt ^ 2 + 2 * δ' + 6 * γ ^ 2 * (1 + (localLip L / μ) ^ 2) * ΔSq +
    (12 * γ ^ 2 * localLip L ^ 2 / μ) * gap

/-- Defining formula for `stochConsensusBound`. -/
theorem stochConsensusBound_def {n : ℕ} (L : Fin n → ℝ) (μ δ' ΔSq γ gap Gopt : ℝ) :
    stochConsensusBound L μ δ' ΔSq γ gap Gopt =
      6 * γ ^ 2 * Gopt ^ 2 + 2 * δ' + 6 * γ ^ 2 * (1 + (localLip L / μ) ^ 2) * ΔSq +
        (12 * γ ^ 2 * localLip L ^ 2 / μ) * gap := by rfl
/-- Evaluation lemma for `stochConsensusBound`. -/
@[simp, grind =] theorem stochConsensusBound_apply {n : ℕ} (L : Fin n → ℝ)
    (μ δ' ΔSq γ gap Gopt : ℝ) : stochConsensusBound L μ δ' ΔSq γ gap Gopt =
      6 * γ ^ 2 * Gopt ^ 2 + 2 * δ' + 6 * γ ^ 2 * (1 + (localLip L / μ) ^ 2) * ΔSq +
        (12 * γ ^ 2 * localLip L ^ 2 / μ) * gap := by rfl
/-- Nonnegativity of `stochConsensusBound` for nonnegative `μ`, `δ'`, `ΔSq`, and `gap`. -/
theorem stochConsensusBound_nonneg {n : ℕ} (L : Fin n → ℝ) {μ δ' ΔSq γ gap Gopt : ℝ}
    (hμ : 0 ≤ μ) (hδ' : 0 ≤ δ') (hΔ : 0 ≤ ΔSq) (hgap : 0 ≤ gap) :
    0 ≤ stochConsensusBound L μ δ' ΔSq γ gap Gopt := by
  rw [stochConsensusBound_def]; positivity

end RepairedStochBoundDefs

private lemma pow_one_sub_mul_sub_le_self_stoch {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L μ fStar γ : ℝ} {f : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad L f g) (hL_pos : 0 < L)
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (hγ₀ : 0 ≤ γ) (hγL : γ ≤ L⁻¹) (x₀ : E) (k : ℕ) :
    (1 - γ * μ) ^ k * (f x₀ - fStar) ≤ f x₀ - fStar := by
  by_cases hne : ∃ y : E, f y ≠ fStar
  · obtain ⟨xStar, hxStar⟩ := optSet_nonempty hL hPL
    have hμL : μ ≤ L := mu_le_of_hasLipschitzGrad_of_isPolyakLojasiewicz hL hPL hxStar hne
    have h1_nn : 0 ≤ 1 - γ * μ := by
      have hγμ : γ * μ ≤ L⁻¹ * L := mul_le_mul hγL hμL hPL.pos.le (inv_pos.mpr hL_pos).le
      rw [inv_mul_cancel₀ hL_pos.ne'] at hγμ; linarith
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (n := k) h1_nn
      (by linarith [mul_nonneg hγ₀ hPL.pos.le])) (hPL.sub_nonneg x₀)).trans_eq (one_mul _)
  · push Not at hne; simp [hne x₀]

private lemma integral_norm_le_sqrt_of_integral_norm_sq_le {Ω F : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup F] {Y : Ω → F} {δ' : ℝ}
    (hδ' : 0 < δ') (hY2 : MemLp Y 2 P) (hsq : ∫ ω, ‖Y ω‖ ^ 2 ∂P ≤ δ') :
    ∫ ω, ‖Y ω‖ ∂P ≤ Real.sqrt δ' := by
  set s := Real.sqrt δ'
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hδ'
  have hs_sq : s ^ 2 = δ' := Real.sq_sqrt hδ'.le
  have hY1 : Integrable (fun ω ↦ ‖Y ω‖) P := hY2.norm.integrable one_le_two
  have hY2_int : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P := hY2.integrable_norm_pow (by decide)
  have hint : ∫ ω, (2 * s * ‖Y ω‖) ∂P ≤ ∫ ω, (‖Y ω‖ ^ 2 + δ') ∂P :=
    integral_mono (hY1.const_mul (2 * s)) (hY2_int.add (integrable_const δ')) fun ω ↦ by
      nlinarith [sq_nonneg (‖Y ω‖ - s), hs_sq]
  rw [integral_const_mul, integral_add hY2_int (integrable_const δ'), integral_const,
    probReal_univ, one_smul] at hint
  exact le_of_mul_le_mul_left (by nlinarith [hs_sq] : 2 * s * ∫ ω, ‖Y ω‖ ∂P ≤ 2 * s * s)
    (by positivity)

section StochConvergenceAndInvariance
variable {n : ℕ} [NeZero n] {E Ξ Ω : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace Ξ] [MeasurableSpace Ω] {P : Measure Ω} {D : Measure Ξ}
  [IsProbabilityMeasure P]
  {L : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
  {μ fStar δ σ δ' γ ε Gopt : ℝ} {gTil : NetSpace n E → Ξ → NetSpace n E}
  {G : ℕ → SimpleGraph (Fin n)} {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {τ : ℕ} {lam : ℝ}
  {T : ℕ → ℕ} {X₀ : NetSpace n E} {ξ : ℕ → Ω → Ξ}

/-- Expected suboptimality convergence rate of `stochDgdConsensus` for general step-size
`0 ≤ γ ≤ (globalLip L)⁻¹` under prefix consensus accuracy `δ'`. -/
theorem stochDgdConsensus_convergence_rate {k : ℕ}
    (hSmooth : IsLocalSmoothFamily L f g)
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar (sumObj f) (sumGrad g))
    (hOracle : IsBiasedGradOracle δ σ (stackedGrad g) D gTil)
    (hgTil : StronglyMeasurable (Function.uncurry gTil))
    (hW : IsMixingMatrixSeq G W τ lam) (hδ' : 0 ≤ δ')
    (hγ₀ : 0 ≤ γ) (hγL : γ ≤ (globalLip L)⁻¹)
    (h_indep : ProbabilityTheory.iIndepFun ξ P) (hξ_meas : ∀ j, Measurable (ξ j))
    (hξ_law : ∀ j, Measure.map (ξ j) P = D)
    (hcons : ∀ j < k,
      ∫ ω, ‖stochDgdConsensus W gTil γ T X₀ ξ j ω -
        consensusProj (stochDgdConsensus W gTil γ T X₀ ξ j ω)‖ ^ 2 ∂P ≤ δ') :
    let X := stochDgdConsensus W gTil γ T X₀ ξ
    ∫ ω, sumObj f (netAvg (X k ω)) ∂P - fStar ≤
      (1 - γ * μ) ^ k * (sumObj f (netAvg X₀) - fStar) +
        (2 * δ ^ 2 + 2 * localLip L ^ 2 * δ' +
          globalLip L * γ * (16 * localLip L ^ 2 * δ' + 18 * σ ^ 2 + 16 * δ ^ 2)) /
            (2 * μ * (n : ℝ)) ∧
    ∫ ω, sumObj f (netAvg (X k ω)) ∂P - fStar ≤
      (1 - γ * μ) ^ k * (sumObj f (netAvg X₀) - fStar) +
        stochInexactSq (localLip L) δ' σ δ / (2 * μ * (n : ℝ)) := by
  intro X
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hLg_pos : 0 < globalLip L := globalLip_pos fun i ↦ (hSmooth i).1
  have hμ_pos : 0 < μ := hPL.pos
  let x : ℕ → Ω → E := fun j ω ↦ netAvg (X j ω)
  let gHat : ℕ → Ω → E := fun j ω ↦ netAvg (gTil (X j ω) (ξ j ω))
  let bSq := (2 * δ ^ 2 + 2 * localLip L ^ 2 * δ') / (n : ℝ)
  let sSq := (16 * localLip L ^ 2 * δ' + 18 * σ ^ 2 + 16 * δ ^ 2) / (n : ℝ)
  have hX_meas : ∀ j : ℕ, Measurable (x j) := fun j ↦
    continuous_netAvg.measurable.comp (measurable_stochDgdConsensus W hgTil γ T X₀ hξ_meas j)
  have hX_L2 : ∀ j : ℕ, MemLp (x j) 2 P := fun j ↦
    (netAvgCLM n E).comp_memLp'
      (memLp_stochDgdConsensus W γ T X₀ hSmooth hOracle hgTil h_indep hξ_meas hξ_law j)
  have hstep_noise : ∀ j < k, MemLp (gHat j) 2 P ∧
      ∫ ω, ‖(P[gHat j | MeasurableSpace.comap (x j) inferInstance]) ω -
        sumGrad g (x j ω)‖ ^ 2 ∂P ≤ bSq ∧
      ∫ ω, ‖(P[gHat j | MeasurableSpace.comap (x j) inferInstance]) ω -
        gHat j ω‖ ^ 2 ∂P ≤ sSq := fun j hj ↦ by
    have hest := est_noise_step_le hSmooth hOracle hgTil
      (measurable_stochDgdConsensus W hgTil γ T X₀ hξ_meas j)
      (memLp_stochDgdConsensus W γ T X₀ hSmooth hOracle hgTil h_indep hξ_meas hξ_law j)
      (hξ_meas j) (hξ_law j)
      (indepFun_stochDgdConsensus W hgTil γ T X₀ h_indep hξ_meas j) (hcons j hj)
    exact ⟨hest.1, hest.2.1, hest.2.2.2.2⟩
  have hconv := lemma_conv_stoch_pl_condExp hSmooth.hasLipschitzGrad_sumObj hLg_pos hPL
    hγ₀ hγL (by dsimp only [bSq]; positivity) (by dsimp only [sSq]; positivity)
    (fun j _ ↦ hX_meas j) (fun j _ ↦ hX_L2 j) (fun j hj ↦ (hstep_noise j hj).1)
    (fun j _ ω ↦ netAvg_stochDgdConsensus_succ hW.one_vecMul gTil γ T X₀ ξ j ω)
    (fun j hj ↦ (hstep_noise j hj).2.1) (fun j hj ↦ (hstep_noise j hj).2.2)
  have hint_fk := integrable_comp_of_memLp_two hSmooth.hasLipschitzGrad_sumObj (hX_L2 k)
  have hlhs : ∫ ω, (sumObj f (x k ω) - fStar) ∂P = ∫ ω, sumObj f (x k ω) ∂P - fStar := by
    rw [integral_sub hint_fk (integrable_const fStar), integral_const, probReal_univ, one_smul]
  have hrhs0 : ∫ ω, (sumObj f (x 0 ω) - fStar) ∂P = sumObj f (netAvg X₀) - fStar := by
    change ∫ _ω, (sumObj f (netAvg X₀) - fStar) ∂P = _
    rw [integral_const, probReal_univ, one_smul]
  have hfloor_eq : bSq / (2 * μ) + globalLip L * γ * sSq / (2 * μ) =
      (2 * δ ^ 2 + 2 * localLip L ^ 2 * δ' +
        globalLip L * γ * (16 * localLip L ^ 2 * δ' + 18 * σ ^ 2 + 16 * δ ^ 2)) /
          (2 * μ * (n : ℝ)) := by
    dsimp only [bSq, sSq]; have := hμ_pos.ne'; have := hn_pos.ne'; field_simp
  rw [hlhs, hrhs0, add_assoc, hfloor_eq] at hconv
  refine ⟨hconv, hconv.trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right ?_ (mul_pos (mul_pos two_pos hμ_pos) hn_pos).le))⟩
  have hLγ : globalLip L * γ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hγL hLg_pos.le).trans_eq (mul_inv_cancel₀ hLg_pos.ne')
  have h16_nn : 0 ≤ 16 * localLip L ^ 2 * δ' + 18 * σ ^ 2 + 16 * δ ^ 2 := by positivity
  rw [stochInexactSq_apply]; nlinarith

/-- Pre-consensus second-moment disagreement bound at outer step `k` under prefix second-moment
consensus accuracy `δ'`. -/
theorem integral_norm_stochDgdConsensusPreStep_sub_consensusProj_sq_le {k : ℕ}
    (hSmooth : IsLocalSmoothFamily L f g)
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar (sumObj f) (sumGrad g))
    (hOracle : IsBiasedGradOracle δ σ (stackedGrad g) D gTil)
    (hgTil : StronglyMeasurable (Function.uncurry gTil))
    (hW : IsMixingMatrixSeq G W τ lam) (hγ₀ : 0 ≤ γ) (hγL : γ ≤ (globalLip L)⁻¹)
    (hGopt : ∀ xStar ∈ optSet (sumObj f) fStar, ‖stackedGrad g (consensusLift n xStar)‖ ≤ Gopt)
    (h_indep : ProbabilityTheory.iIndepFun ξ P) (hξ_meas : ∀ j, Measurable (ξ j))
    (hξ_law : ∀ j, Measure.map (ξ j) P = D)
    (hcons : ∀ j ≤ k,
      ∫ ω, ‖stochDgdConsensus W gTil γ T X₀ ξ j ω -
        consensusProj (stochDgdConsensus W gTil γ T X₀ ξ j ω)‖ ^ 2 ∂P ≤ δ') :
    let gap := stackedObj f (consensusProj X₀) - (n : ℝ) * fStar
    let ΔSq := stochInexactSq (localLip L) δ' σ δ
    let Zk := stochDgdConsensusPreStep W gTil γ T X₀ ξ k
    ∫ ω, ‖Zk ω - consensusProj (Zk ω)‖ ^ 2 ∂P ≤
      stochConsensusBound L μ δ' ΔSq γ gap Gopt := by
  intro gap ΔSq Zk
  let X := stochDgdConsensus W gTil γ T X₀ ξ
  have : IsProbabilityMeasure D :=
    hξ_law 0 ▸ (Measure.isProbabilityMeasure_map_iff (hξ_meas 0).aemeasurable).2 inferInstance
  have hμ_pos : 0 < μ := hPL.pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hLg_pos : 0 < globalLip L := globalLip_pos fun i ↦ (hSmooth i).1
  have hδ' : 0 ≤ δ' := (integral_nonneg fun _ ↦ sq_nonneg _).trans (hcons k le_rfl)
  obtain ⟨xStar₀, hxStar₀⟩ := optSet_nonempty hSmooth.hasLipschitzGrad_sumObj hPL
  have hpt : ∀ ω : Ω, ‖Zk ω - consensusProj (Zk ω)‖ ^ 2 ≤
      2 * ‖X k ω - consensusProj (X k ω)‖ ^ 2 +
        6 * γ ^ 2 * ‖gTil (X k ω) (ξ k ω) - stackedGrad g (consensusProj (X k ω))‖ ^ 2 +
        6 * γ ^ 2 * localLip L ^ 2 * (n : ℝ) *
          ((2 / μ) * (sumObj f (netAvg (X k ω)) - fStar)) +
        6 * γ ^ 2 * Gopt ^ 2 := fun ω ↦ by
    have hproj_le : ‖Zk ω - consensusProj (Zk ω)‖ ^ 2 ≤ ‖Zk ω - consensusProj (X k ω)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        (norm_sub_consensusProj_le_of_mem_consensusSubspace (Zk ω)
          (consensusProj_mem_consensusSubspace (X k ω))) 2
    have hstep1 : ‖Zk ω - consensusProj (X k ω)‖ ^ 2 ≤
        2 * ‖X k ω - consensusProj (X k ω)‖ ^ 2 + 2 * γ ^ 2 * ‖gTil (X k ω) (ξ k ω)‖ ^ 2 := by
      rw [show Zk ω - consensusProj (X k ω) =
          (X k ω - consensusProj (X k ω)) + (-(γ • gTil (X k ω) (ξ k ω))) by
        dsimp only [Zk, X]; rw [stochDgdConsensusPreStep_apply]; abel]
      refine (norm_add_sq_le_two_mul _ _).trans ?_
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hγ₀, mul_pow, mul_assoc]
    have hxStar_all : ∀ xStar ∈ optSet (sumObj f) fStar, ‖gTil (X k ω) (ξ k ω)‖ ^ 2 ≤
        3 * ‖gTil (X k ω) (ξ k ω) - stackedGrad g (consensusProj (X k ω))‖ ^ 2 +
          3 * localLip L ^ 2 * (n : ℝ) * dist (netAvg (X k ω)) xStar ^ 2 +
          3 * Gopt ^ 2 := fun xStar hxStar ↦ by
      let u1 := gTil (X k ω) (ξ k ω) - stackedGrad g (consensusProj (X k ω))
      let u2 := stackedGrad g (consensusProj (X k ω)) - stackedGrad g (consensusLift n xStar)
      let u3 := stackedGrad g (consensusLift n xStar)
      have h3 := norm_add_three_sq_le u1 u2 u3
      rw [show u1 + u2 + u3 = gTil (X k ω) (ξ k ω) by dsimp [u1, u2, u3]; abel] at h3
      have hu2 : ‖u2‖ ^ 2 ≤ localLip L ^ 2 * (n : ℝ) * dist (netAvg (X k ω)) xStar ^ 2 := by
        have hlip : ‖u2‖ ≤ localLip L * (Real.sqrt n * ‖netAvg (X k ω) - xStar‖) := by
          have hl := hSmooth.hasLipschitzGrad_stackedObj.lipschitz
            (consensusProj (X k ω)) (consensusLift n xStar)
          rwa [consensusProj_def, ← consensusLift_sub, norm_consensusLift] at hl
        rw [dist_eq_norm]
        exact (pow_le_pow_left₀ (norm_nonneg _) hlip 2).trans_eq
          (by rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring)
      linarith [pow_le_pow_left₀ (norm_nonneg _) (hGopt xStar hxStar) 2]
    have hinf_sq : ‖gTil (X k ω) (ξ k ω)‖ ^ 2 ≤
        3 * ‖gTil (X k ω) (ξ k ω) - stackedGrad g (consensusProj (X k ω))‖ ^ 2 +
          3 * localLip L ^ 2 * (n : ℝ) *
            infDist (netAvg (X k ω)) (optSet (sumObj f) fStar) ^ 2 +
          3 * Gopt ^ 2 := by
      refine le_of_forall_pos_lt_add fun η hη ↦ ?_
      set C := 3 * localLip L ^ 2 * (n : ℝ)
      have hC_nn : 0 ≤ C := by positivity
      set d := infDist (netAvg (X k ω)) (optSet (sumObj f) fStar)
      have hd_nn : 0 ≤ d := infDist_nonneg
      let δ_eps := min 1 (η / ((C + 1) * (2 * d + 1)))
      have hδ_pos : 0 < δ_eps := lt_min zero_lt_one (div_pos hη (by positivity))
      obtain ⟨xStar, hxStar, hdist_lt⟩ := (infDist_lt_iff ⟨xStar₀, hxStar₀⟩).mp
        (lt_add_of_pos_right d hδ_pos)
      have hδ_le_one : δ_eps ≤ 1 := min_le_left _ _
      have hsq_lt : dist (netAvg (X k ω)) xStar ^ 2 ≤ d ^ 2 + (2 * d + 1) * δ_eps := by
        have h1 := pow_le_pow_left₀ dist_nonneg hdist_lt.le 2
        nlinarith [sq_nonneg δ_eps]
      have hC_err : (C * (2 * d + 1)) * δ_eps < η := by
        have hmul := mul_le_mul_of_nonneg_left (min_le_right 1 (η / ((C + 1) * (2 * d + 1))))
          (mul_nonneg hC_nn (by positivity : 0 ≤ 2 * d + 1))
        have hlt_strict : (C * (2 * d + 1)) * (η / ((C + 1) * (2 * d + 1))) < η := by
          have hd1_ne : (2 * d + 1 : ℝ) ≠ 0 := by positivity
          have hC1_pos : 0 < C + 1 := by positivity
          rw [show (C * (2 * d + 1)) * (η / ((C + 1) * (2 * d + 1))) = C * η / (C + 1) by
            field_simp, div_lt_iff₀ hC1_pos]
          nlinarith
        exact hmul.trans_lt hlt_strict
      linarith [hxStar_all xStar hxStar, mul_le_mul_of_nonneg_left hsq_lt hC_nn]
    have hmul_qg := mul_le_mul_of_nonneg_left
      (infDist_optSet_sq_le hSmooth.hasLipschitzGrad_sumObj hPL (netAvg (X k ω)))
      (by positivity : 0 ≤ 3 * localLip L ^ 2 * (n : ℝ))
    have hgTil_qg : ‖gTil (X k ω) (ξ k ω)‖ ^ 2 ≤
        3 * ‖gTil (X k ω) (ξ k ω) - stackedGrad g (consensusProj (X k ω))‖ ^ 2 +
          3 * localLip L ^ 2 * (n : ℝ) * ((2 / μ) * (sumObj f (netAvg (X k ω)) - fStar)) +
          3 * Gopt ^ 2 := by linarith
    linarith [mul_le_mul_of_nonneg_left hgTil_qg (by positivity : 0 ≤ 2 * γ ^ 2)]
  have hXk_m := measurable_stochDgdConsensus W hgTil γ T X₀ hξ_meas k
  have hXk_L2 := memLp_stochDgdConsensus W γ T X₀ hSmooth hOracle hgTil h_indep hξ_meas hξ_law k
  have hXk_indep := indepFun_stochDgdConsensus W hgTil γ T X₀ h_indep hξ_meas k
  have hZk_L2 := memLp_stochDgdConsensusPreStep W γ T X₀ hSmooth hOracle hgTil
    h_indep hξ_meas hξ_law k
  have hIZ : Integrable (fun ω ↦ ‖Zk ω - consensusProj (Zk ω)‖ ^ 2) P :=
    (hZk_L2.sub ((consensusProjCLM n E).comp_memLp' hZk_L2)).integrable_norm_pow (by decide)
  have hprojXk_L2 : MemLp (fun ω ↦ consensusProj (X k ω)) 2 P :=
    (consensusProjCLM n E).comp_memLp' hXk_L2
  let f1 : Ω → ℝ := fun ω ↦ 2 * ‖X k ω - consensusProj (X k ω)‖ ^ 2
  let f2 : Ω → ℝ := fun ω ↦
    6 * γ ^ 2 * ‖gTil (X k ω) (ξ k ω) - stackedGrad g (consensusProj (X k ω))‖ ^ 2
  let f3 : Ω → ℝ := fun ω ↦
    6 * γ ^ 2 * localLip L ^ 2 * (n : ℝ) * ((2 / μ) * (sumObj f (netAvg (X k ω)) - fStar))
  let f4 : Ω → ℝ := fun _ ↦ 6 * γ ^ 2 * Gopt ^ 2
  have hI1 : Integrable f1 P :=
    ((hXk_L2.sub hprojXk_L2).integrable_norm_pow (by decide)).const_mul 2
  have hgTil_L2 := hOracle.memLp_comp hgTil
    hSmooth.hasLipschitzGrad_stackedObj.continuous_grad.stronglyMeasurable hXk_m (hξ_meas k)
    (hξ_law k) hXk_indep (memLp_grad_comp_of_memLp_two hSmooth.hasLipschitzGrad_stackedObj hXk_L2)
  have hI2 : Integrable f2 P := ((hgTil_L2.sub (memLp_grad_comp_of_memLp_two
    hSmooth.hasLipschitzGrad_stackedObj hprojXk_L2)).integrable_norm_pow (by decide)).const_mul _
  have havgXk_L2 : MemLp (fun ω ↦ netAvg (X k ω)) 2 P := (netAvgCLM n E).comp_memLp' hXk_L2
  have hI3 : Integrable f3 P :=
    ((integrable_comp_sub_of_memLp_two hSmooth.hasLipschitzGrad_sumObj havgXk_L2 fStar).const_mul
      (2 / μ)).const_mul (6 * γ ^ 2 * localLip L ^ 2 * (n : ℝ))
  have hI4 : Integrable f4 P := integrable_const _
  have hI12 : Integrable (fun ω ↦ f1 ω + f2 ω) P := hI1.add hI2
  have hI123 : Integrable (fun ω ↦ f1 ω + f2 ω + f3 ω) P := hI12.add hI3
  have hI1234 : Integrable (fun ω ↦ f1 ω + f2 ω + f3 ω + f4 ω) P := hI123.add hI4
  have hint_le := integral_mono hIZ hI1234 hpt
  rw [integral_add hI123 hI4, integral_add hI12 hI3, integral_add hI1 hI2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul] at hint_le
  have horacle_err : ∫ ω, ‖gTil (X k ω) (ξ k ω) - stackedGrad g (consensusProj (X k ω))‖ ^ 2 ∂P ≤
      ΔSq := by
    refine (integral_norm_oracle_sub_stackedGrad_consensusProj_sq_le hSmooth hOracle hgTil
      hXk_m hXk_L2 (hξ_meas k) (hξ_law k) hXk_indep (hcons k le_rfl)).trans ?_
    dsimp only [ΔSq]; rw [stochInexactSq_apply]
    have : 0 ≤ localLip L ^ 2 * δ' := mul_nonneg (sq_nonneg _) hδ'
    nlinarith [sq_nonneg σ, sq_nonneg δ]
  have hrate := (stochDgdConsensus_convergence_rate hSmooth hPL hOracle hgTil hW hδ' hγ₀ hγL
    h_indep hξ_meas hξ_law (k := k) fun j hj ↦ hcons j hj.le).2
  have hdecay := pow_one_sub_mul_sub_le_self_stoch hSmooth.hasLipschitzGrad_sumObj hLg_pos hPL
    hγ₀ hγL (netAvg X₀) k
  have hfk_eq : ∫ ω, (sumObj f (netAvg (X k ω)) - fStar) ∂P =
      ∫ ω, sumObj f (netAvg (X k ω)) ∂P - fStar := by
    rw [integral_sub (integrable_comp_of_memLp_two hSmooth.hasLipschitzGrad_sumObj havgXk_L2)
      (integrable_const fStar), integral_const, probReal_univ, one_smul]
  have hfk_le : ∫ ω, (sumObj f (netAvg (X k ω)) - fStar) ∂P ≤
      (sumObj f (netAvg X₀) - fStar) + ΔSq / (2 * μ * (n : ℝ)) := by rw [hfk_eq]; linarith
  have hgap_eq : gap = (n : ℝ) * (sumObj f (netAvg X₀) - fStar) := by
    dsimp only [gap]; rw [stackedObj_consensusProj]; ring
  have hterm3 : 6 * γ ^ 2 * localLip L ^ 2 * (n : ℝ) *
      ((2 / μ) * ∫ ω, (sumObj f (netAvg (X k ω)) - fStar) ∂P) ≤
      6 * γ ^ 2 * (localLip L / μ) ^ 2 * ΔSq + (12 * γ ^ 2 * localLip L ^ 2 / μ) * gap := by
    calc 6 * γ ^ 2 * localLip L ^ 2 * (n : ℝ) *
          ((2 / μ) * ∫ ω, (sumObj f (netAvg (X k ω)) - fStar) ∂P)
        ≤ 6 * γ ^ 2 * localLip L ^ 2 * (n : ℝ) *
            ((2 / μ) * ((sumObj f (netAvg X₀) - fStar) + ΔSq / (2 * μ * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hfk_le (div_pos two_pos hμ_pos).le) (by positivity)
      _ = 6 * γ ^ 2 * (localLip L / μ) ^ 2 * ΔSq + (12 * γ ^ 2 * localLip L ^ 2 / μ) * gap := by
          rw [hgap_eq]; have := hμ_pos.ne'; have := hn_pos.ne'; field_simp; ring
  rw [stochConsensusBound_apply]
  linarith [mul_le_mul_of_nonneg_left (hcons k le_rfl) zero_le_two,
    mul_le_mul_of_nonneg_left horacle_err (by positivity : 0 ≤ 6 * γ ^ 2)]

/-- Joint consensus-accuracy invariance (in `L²` and `L¹`) and expected objective convergence rate
for `stochDgdConsensus` under `commSteps` communication rounds per outer step. -/
theorem stochDgdConsensus_invariance_and_rate (hSmooth : IsLocalSmoothFamily L f g)
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar (sumObj f) (sumGrad g))
    (hOracle : IsBiasedGradOracle δ σ (stackedGrad g) D gTil)
    (hgTil : StronglyMeasurable (Function.uncurry gTil)) (hW : IsMixingMatrixSeq G W τ lam)
    (hδ' : 0 < δ') (hγ₀ : 0 ≤ γ) (hγL : γ ≤ (globalLip L)⁻¹)
    (hX₀ : ‖X₀ - consensusProj X₀‖ ^ 2 ≤ δ')
    (hGopt : ∀ xStar ∈ optSet (sumObj f) fStar, ‖stackedGrad g (consensusLift n xStar)‖ ≤ Gopt)
    (h_indep : ProbabilityTheory.iIndepFun ξ P) (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_law : ∀ k, Measure.map (ξ k) P = D) (hdvd : ∀ k : ℕ, τ ∣ T k)
    (hT : ∀ k : ℕ, commSteps τ lam
      (stochConsensusBound L μ δ' (stochInexactSq (localLip L) δ' σ δ) γ
        (stackedObj f (consensusProj X₀) - (n : ℝ) * fStar) Gopt) δ' ≤ T k) :
    let X := stochDgdConsensus W gTil γ T X₀ ξ
    (∀ k : ℕ, ∫ ω, ‖X k ω - consensusProj (X k ω)‖ ^ 2 ∂P ≤ δ') ∧
      (∀ k : ℕ, ∫ ω, ‖X k ω - consensusProj (X k ω)‖ ∂P ≤ Real.sqrt δ') ∧
      (∀ k : ℕ, ∫ ω, sumObj f (netAvg (X k ω)) ∂P - fStar ≤
        (1 - γ * μ) ^ k * (sumObj f (netAvg X₀) - fStar) +
          (2 * δ ^ 2 + 2 * localLip L ^ 2 * δ' +
            globalLip L * γ * (16 * localLip L ^ 2 * δ' + 18 * σ ^ 2 + 16 * δ ^ 2)) /
              (2 * μ * (n : ℝ))) := by
  intro X
  have hpref : ∀ k : ℕ, ∀ j ≤ k, ∫ ω, ‖X j ω - consensusProj (X j ω)‖ ^ 2 ∂P ≤ δ' := fun k ↦ by
    induction k with
    | zero =>
      intro j hj; obtain rfl : j = 0 := Nat.le_zero.mp hj
      change ∫ _ω, ‖X₀ - consensusProj X₀‖ ^ 2 ∂P ≤ δ'
      rw [integral_const, probReal_univ, one_smul]; exact hX₀
    | succ k ih =>
      intro j hj; rcases Nat.of_le_succ hj with hle | rfl
      · exact ih j hle
      · have hZ_sq := integral_norm_stochDgdConsensusPreStep_sub_consensusProj_sq_le
          hSmooth hPL hOracle hgTil hW hγ₀ hγL hGopt h_indep hξ_meas hξ_law ih
        have hZ_L2 := memLp_stochDgdConsensusPreStep W γ T X₀ hSmooth hOracle hgTil
          h_indep hξ_meas hξ_law k
        have hZ_int := (hZ_L2.sub ((consensusProjCLM n E).comp_memLp' hZ_L2)).integrable_norm_pow
          (by decide)
        have heq : (fun ω ↦ ‖X (k + 1) ω - consensusProj (X (k + 1) ω)‖ ^ 2) = fun ω ↦
            ‖consensusRun W (commClock T k) (T k)
                (stochDgdConsensusPreStep W gTil γ T X₀ ξ k ω) -
              consensusProj (stochDgdConsensusPreStep W gTil γ T X₀ ξ k ω)‖ ^ 2 := by
          ext ω; dsimp only [X]
          rw [stochDgdConsensus_preStep, consensusProj_consensusRun hW.one_vecMul]
        rw [heq]
        exact hW.integral_norm_consensusRun_sub_consensusProj_sq_le_of_commSteps_le
          (commClock T k) hδ' (hdvd k) (hT k) hZ_L2.aestronglyMeasurable hZ_int hZ_sq
  have hcons_sq : ∀ k : ℕ, ∫ ω, ‖X k ω - consensusProj (X k ω)‖ ^ 2 ∂P ≤ δ' :=
    fun k ↦ hpref k k le_rfl
  have hcons_l1 : ∀ k : ℕ, ∫ ω, ‖X k ω - consensusProj (X k ω)‖ ∂P ≤ Real.sqrt δ' := fun k ↦ by
    have hXk_L2 := memLp_stochDgdConsensus W γ T X₀ hSmooth hOracle hgTil h_indep hξ_meas hξ_law k
    exact integral_norm_le_sqrt_of_integral_norm_sq_le hδ'
      (hXk_L2.sub ((consensusProjCLM n E).comp_memLp' hXk_L2)) (hcons_sq k)
  exact ⟨hcons_sq, hcons_l1, fun k ↦
    (stochDgdConsensus_convergence_rate hSmooth hPL hOracle hgTil hW hδ'.le hγ₀ hγL
      h_indep hξ_meas hξ_law fun j _ ↦ hcons_sq j).1⟩

/-- **Main Stochastic Decentralized PL Convergence Theorem** (repaired consensus bound):
from `X₀ ∈ consensusSubspace n E` with `γ = (globalLip L)⁻¹`, `T_step = commSteps τ lam D_val δ'`,
and `N = gradSteps (globalLip L) μ (sumObj f (netAvg X₀) - fStar) ε`, the iterates maintain
`𝔼‖X^k - consensusProj X^k‖² ≤ δ'` (and `𝔼‖X^k - consensusProj X^k‖ ≤ √δ'`) and reach
`𝔼[sumObj f (netAvg (X^N))] - fStar ≤ ε + ΔSq / (2 * μ * n)`. -/
theorem theorem_main_theorem_stoch (hSmooth : IsLocalSmoothFamily L f g)
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar (sumObj f) (sumGrad g))
    (hOracle : IsBiasedGradOracle δ σ (stackedGrad g) D gTil)
    (hgTil : StronglyMeasurable (Function.uncurry gTil)) (hW : IsMixingMatrixSeq G W τ lam)
    (hδ' : 0 < δ') (hε : 0 < ε) (hX₀ : X₀ ∈ consensusSubspace n E)
    (hGopt : ∀ xStar ∈ optSet (sumObj f) fStar, ‖stackedGrad g (consensusLift n xStar)‖ ≤ Gopt)
    (h_indep : ProbabilityTheory.iIndepFun ξ P) (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_law : ∀ k, Measure.map (ξ k) P = D) :
    let γ := (globalLip L)⁻¹; let gap := stackedObj f (consensusProj X₀) - (n : ℝ) * fStar
    let ΔSq := stochInexactSq (localLip L) δ' σ δ
    let D_val := stochConsensusBound L μ δ' ΔSq γ gap Gopt; let T_step := commSteps τ lam D_val δ'
    let N := gradSteps (globalLip L) μ (sumObj f (netAvg X₀) - fStar) ε
    let X := stochDgdConsensus W gTil γ (fun _ ↦ T_step) X₀ ξ
    (∀ k : ℕ, ∫ ω, ‖X k ω - consensusProj (X k ω)‖ ^ 2 ∂P ≤ δ') ∧
      (∀ k : ℕ, ∫ ω, ‖X k ω - consensusProj (X k ω)‖ ∂P ≤ Real.sqrt δ') ∧
      ∫ ω, sumObj f (netAvg (X N ω)) ∂P - fStar ≤ ε + ΔSq / (2 * μ * (n : ℝ)) ∧
      ∫ ω, ‖X N ω - consensusProj (X N ω)‖ ^ 2 ∂P ≤ δ' := by
  intro γ gap ΔSq D_val T_step N X
  have hLg_pos : 0 < globalLip L := globalLip_pos fun i ↦ (hSmooth i).1
  have hX₀_sq : ‖X₀ - consensusProj X₀‖ ^ 2 ≤ δ' := by
    rw [mem_consensusSubspace_iff.mp hX₀, sub_self, norm_zero, sq, zero_mul]; exact hδ'.le
  obtain ⟨hcons_sq, hcons_l1, hrate⟩ := stochDgdConsensus_invariance_and_rate
    hSmooth hPL hOracle hgTil hW hδ' (inv_pos.mpr hLg_pos).le le_rfl hX₀_sq hGopt
    h_indep hξ_meas hξ_law (fun _ ↦ dvd_commSteps τ lam D_val δ') (fun _ ↦ le_rfl)
  have hrate_N := hrate N
  have hnum_eq : 2 * δ ^ 2 + 2 * localLip L ^ 2 * δ' +
      globalLip L * γ * (16 * localLip L ^ 2 * δ' + 18 * σ ^ 2 + 16 * δ ^ 2) = ΔSq := by
    rw [mul_inv_cancel₀ hLg_pos.ne']; dsimp only [ΔSq]; rw [stochInexactSq_apply]; ring
  rw [inv_mul_eq_div (globalLip L) μ, hnum_eq] at hrate_N
  have hdecay_N : (1 - μ / globalLip L) ^ N * (sumObj f (netAvg X₀) - fStar) ≤ ε := by
    by_cases hne : ∃ y : E, sumObj f y ≠ fStar
    · obtain ⟨xStar, hxStar⟩ := optSet_nonempty hSmooth.hasLipschitzGrad_sumObj hPL
      exact pow_one_sub_div_mul_le_of_gradSteps_le hLg_pos hPL.pos
        (mu_le_of_hasLipschitzGrad_of_isPolyakLojasiewicz
          hSmooth.hasLipschitzGrad_sumObj hPL hxStar hne)
        (hPL.sub_nonneg (netAvg X₀)) hε le_rfl
    · push Not at hne; rw [hne (netAvg X₀), sub_self, mul_zero]; exact hε.le
  exact ⟨hcons_sq, hcons_l1, by linarith, hcons_sq N⟩

/-- Small-stepsize stochastic decentralized PL convergence: for any `0 < γ ≤ (globalLip L)⁻¹`,
taking `N = gradSteps γ⁻¹ μ (sumObj f (netAvg X₀) - fStar) ε` outer steps suppresses the `σ²`
variance contribution by `globalLip L * γ` while preserving consensus accuracy `δ'`. -/
theorem stochDgdConsensus_small_stepsize (hSmooth : IsLocalSmoothFamily L f g)
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar (sumObj f) (sumGrad g))
    (hOracle : IsBiasedGradOracle δ σ (stackedGrad g) D gTil)
    (hgTil : StronglyMeasurable (Function.uncurry gTil)) (hW : IsMixingMatrixSeq G W τ lam)
    (hδ' : 0 < δ') (hε : 0 < ε) (hγ₀ : 0 < γ) (hγL : γ ≤ (globalLip L)⁻¹)
    (hX₀ : X₀ ∈ consensusSubspace n E)
    (hGopt : ∀ xStar ∈ optSet (sumObj f) fStar, ‖stackedGrad g (consensusLift n xStar)‖ ≤ Gopt)
    (h_indep : ProbabilityTheory.iIndepFun ξ P) (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_law : ∀ k, Measure.map (ξ k) P = D) :
    let gap := stackedObj f (consensusProj X₀) - (n : ℝ) * fStar
    let ΔSq := stochInexactSq (localLip L) δ' σ δ
    let D_val := stochConsensusBound L μ δ' ΔSq γ gap Gopt; let T_step := commSteps τ lam D_val δ'
    let N := gradSteps γ⁻¹ μ (sumObj f (netAvg X₀) - fStar) ε
    let X := stochDgdConsensus W gTil γ (fun _ ↦ T_step) X₀ ξ
    let ΔγSq := 2 * δ ^ 2 + 2 * localLip L ^ 2 * δ' +
      globalLip L * γ * (16 * localLip L ^ 2 * δ' + 18 * σ ^ 2 + 16 * δ ^ 2)
    (∀ k : ℕ, ∫ ω, ‖X k ω - consensusProj (X k ω)‖ ^ 2 ∂P ≤ δ') ∧
      (∀ k : ℕ, ∫ ω, ‖X k ω - consensusProj (X k ω)‖ ∂P ≤ Real.sqrt δ') ∧
      ∫ ω, sumObj f (netAvg (X N ω)) ∂P - fStar ≤ ε + ΔγSq / (2 * μ * (n : ℝ)) ∧
      ∫ ω, ‖X N ω - consensusProj (X N ω)‖ ^ 2 ∂P ≤ δ' := by
  intro gap ΔSq D_val T_step N X ΔγSq
  have hLg_pos : 0 < globalLip L := globalLip_pos fun i ↦ (hSmooth i).1
  have hX₀_sq : ‖X₀ - consensusProj X₀‖ ^ 2 ≤ δ' := by
    rw [mem_consensusSubspace_iff.mp hX₀, sub_self, norm_zero, sq, zero_mul]; exact hδ'.le
  obtain ⟨hcons_sq, hcons_l1, hrate⟩ := stochDgdConsensus_invariance_and_rate
    hSmooth hPL hOracle hgTil hW hδ' hγ₀.le hγL hX₀_sq hGopt
    h_indep hξ_meas hξ_law (fun _ ↦ dvd_commSteps τ lam D_val δ') (fun _ ↦ le_rfl)
  have hrate_N := hrate N
  have hdecay_N : (1 - γ * μ) ^ N * (sumObj f (netAvg X₀) - fStar) ≤ ε := by
    by_cases hne : ∃ y : E, sumObj f y ≠ fStar
    · obtain ⟨xStar, hxStar⟩ := optSet_nonempty hSmooth.hasLipschitzGrad_sumObj hPL
      have hμLg : μ ≤ globalLip L := mu_le_of_hasLipschitzGrad_of_isPolyakLojasiewicz
        hSmooth.hasLipschitzGrad_sumObj hPL hxStar hne
      have hLg_γ_le : globalLip L * γ ≤ 1 :=
        (mul_le_mul_of_nonneg_left hγL hLg_pos.le).trans_eq (mul_inv_cancel₀ hLg_pos.ne')
      have hLg_inv : globalLip L ≤ γ⁻¹ := by
        have hm := mul_le_mul_of_nonneg_right hLg_γ_le (inv_pos.mpr hγ₀).le
        rwa [one_mul, mul_inv_cancel_right₀ hγ₀.ne'] at hm
      rw [← show μ / γ⁻¹ = γ * μ by rw [div_inv_eq_mul, mul_comm]]
      exact pow_one_sub_div_mul_le_of_gradSteps_le (inv_pos.mpr hγ₀) hPL.pos
        (hμLg.trans hLg_inv) (hPL.sub_nonneg (netAvg X₀)) hε le_rfl
    · push Not at hne; rw [hne (netAvg X₀), sub_self, mul_zero]; exact hε.le
  exact ⟨hcons_sq, hcons_l1, by linarith, hcons_sq N⟩

end StochConvergenceAndInvariance
end MainTheoremStoch

/-! ### 5. Literal Stochastic Consensus Formula and Counterexample -/

section Erratum1StochCounterexample

section PaperStochBoundDefs
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (L : Fin n → ℝ) (f : Fin n → E → ℝ) (g : Fin n → E → E) (μ fStar δ σ δ' : ℝ)
  (X₀ : NetSpace n E) (xStar : E)

/-- Literal displayed consensus bound `D` in the stochastic theorem evaluated at `xStar`. -/
noncomputable def paperStochBoundD : ℝ :=
  let γ := (globalLip L)⁻¹
  let ΔSq := stochInexactSq (localLip L) δ' σ δ
  let gap := stackedObj f (consensusProj X₀) - (n : ℝ) * fStar
  6 * γ ^ 2 * ‖stackedGrad g (consensusLift n xStar)‖ ^ 2 + 2 * δ' +
    6 * (γ ^ 2 + 1 / μ ^ 2) * ΔSq +
    (12 * γ ^ 2 * globalLip L ^ 2 / μ) * (1 - μ / globalLip L) * gap

/-- Defining formula for `paperStochBoundD`. -/
theorem paperStochBoundD_def : paperStochBoundD L f g μ fStar δ σ δ' X₀ xStar =
    (let γ := (globalLip L)⁻¹; let ΔSq := stochInexactSq (localLip L) δ' σ δ
     let gap := stackedObj f (consensusProj X₀) - (n : ℝ) * fStar
     6 * γ ^ 2 * ‖stackedGrad g (consensusLift n xStar)‖ ^ 2 + 2 * δ' +
       6 * (γ ^ 2 + 1 / μ ^ 2) * ΔSq +
       (12 * γ ^ 2 * globalLip L ^ 2 / μ) * (1 - μ / globalLip L) * gap) := by rfl
/-- Evaluation lemma for `paperStochBoundD`. -/
@[simp, grind =] theorem paperStochBoundD_apply :
    paperStochBoundD L f g μ fStar δ σ δ' X₀ xStar =
      6 * ((globalLip L)⁻¹) ^ 2 * ‖stackedGrad g (consensusLift n xStar)‖ ^ 2 + 2 * δ' +
        6 * (((globalLip L)⁻¹) ^ 2 + 1 / μ ^ 2) * stochInexactSq (localLip L) δ' σ δ +
        (12 * ((globalLip L)⁻¹) ^ 2 * globalLip L ^ 2 / μ) * (1 - μ / globalLip L) *
          (stackedObj f (consensusProj X₀) - (n : ℝ) * fStar) := by rfl

end PaperStochBoundDefs

private noncomputable def lazyTwoNodeMatStoch : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (3 / 4 : ℝ) else 1 / 4

private lemma kronIdMap_lazyTwoNodeStoch_sub_consensusProj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Z : NetSpace 2 E) :
    Matrix.kronIdMap lazyTwoNodeMatStoch Z - consensusProj Z =
      (1 / 2 : ℝ) • (Z - consensusProj Z) := by
  have hmat : lazyTwoNodeMatStoch - Matrix.completeConsensus (Fin 2) =
      (1 / 2 : ℝ) • (1 - Matrix.completeConsensus (Fin 2)) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [lazyTwoNodeMatStoch, Matrix.completeConsensus_apply] <;> norm_num
  rw [consensusProj_eq_kronIdMap, ← LinearMap.sub_apply, ← Matrix.kronIdMap_sub, hmat,
    Matrix.kronIdMap_smul, Matrix.kronIdMap_sub, Matrix.kronIdMap_id, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.id_apply]

private lemma isMixingMatrixSeq_lazyTwoNodeStoch :
    IsMixingMatrixSeq (fun _ ↦ (⊤ : SimpleGraph (Fin 2)))
      (fun _ ↦ lazyTwoNodeMatStoch) 1 (1 / 2) := by
  have hrow : lazyTwoNodeMatStoch *ᵥ 1 = 1 := by
    ext i; fin_cases i <;>
      simp [lazyTwoNodeMatStoch, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hcol : 1 ᵥ* lazyTwoNodeMatStoch = 1 := by
    ext j; fin_cases j <;>
      simp [lazyTwoNodeMatStoch, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  refine ⟨Nat.zero_lt_one, by norm_num, by norm_num,
    fun _ _ _ hij hnadj ↦ False.elim (hnadj hij), fun _ ↦ hrow, fun _ ↦ hcol, fun k _ x ↦ ?_⟩
  rw [show windowProd (fun _ ↦ lazyTwoNodeMatStoch) k 1 = lazyTwoNodeMatStoch by
    simp [windowProd_def, Matrix.transitionProd_succ],
    kronIdMap_lazyTwoNodeStoch_sub_consensusProj,
    norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith

private lemma consensusRun_lazyTwoNodeStoch_sub_consensusProj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (t₀ T : ℕ) (Z : NetSpace 2 E) :
    consensusRun (fun _ ↦ lazyTwoNodeMatStoch) t₀ T Z - consensusProj Z =
      ((1 / 2 : ℝ) ^ T) • (Z - consensusProj Z) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hproj := consensusProj_consensusRun isMixingMatrixSeq_lazyTwoNodeStoch.one_vecMul t₀ T Z
    rw [consensusRun_succ, ← hproj, kronIdMap_lazyTwoNodeStoch_sub_consensusProj, hproj, ih,
      smul_smul, pow_succ']

private lemma hasLipschitzGrad_quad_real_stoch {a : ℝ} (ha : 0 ≤ a) :
    TauCeti.HasLipschitzGrad a (fun x : ℝ ↦ (a / 2) * x ^ 2) (fun x : ℝ ↦ a * x) := by
  refine ⟨ha, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hbase := (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x).const_mul a
    have hfun : (fun z : ℝ ↦ a * (‖z‖ ^ 2 / 2)) = fun z : ℝ ↦ (a / 2) * z ^ 2 := by
      ext z; rw [Real.norm_eq_abs, sq_abs]; ring
    change HasFDerivAt (fun z : ℝ ↦ a * (‖z‖ ^ 2 / 2)) _ x at hbase; rw [hfun] at hbase
    exact hbase.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp; ring)
  · rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg ha, ← Real.norm_eq_abs]

private lemma iIndepFun_unit_const (P : Measure Unit) [IsProbabilityMeasure P] :
    ProbabilityTheory.iIndepFun (fun (_ : ℕ) (_ : Unit) ↦ ()) P := by
  classical
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  have hpre : ∀ i : ℕ, (fun _ : Unit ↦ ()) ⁻¹' sets i = if () ∈ sets i then Set.univ else ∅ :=
    fun i ↦ by ext u; cases u; split_ifs with h <;> simp [h]
  by_cases hall : ∀ i ∈ S, () ∈ sets i
  · have hinter : (⋂ i ∈ S, (fun _ : Unit ↦ ()) ⁻¹' sets i) = Set.univ := by
      ext u; cases u; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]
      exact hall
    rw [hinter, measure_univ, Finset.prod_eq_one fun i hi ↦ by
      rw [hpre i, ite_eq_left_iff.mpr fun hc ↦ (hc (hall i hi)).elim, measure_univ]]
  · push Not at hall; obtain ⟨i₀, hi₀, hni₀⟩ := hall
    have hinter : (⋂ i ∈ S, (fun _ : Unit ↦ ()) ⁻¹' sets i) = ∅ := by
      ext u; cases u
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_forall]
      exact ⟨i₀, hi₀, hni₀⟩
    rw [hinter, measure_empty]
    exact (Finset.prod_eq_zero hi₀ (by
      rw [hpre i₀, ite_eq_right_iff.mpr fun hc ↦ (hni₀ hc).elim, measure_empty])).symm

/-- **Stochastic Counterexample (missing `k = 0` exponent in `paperStochBoundD`):**
on `(Unit, Measure.dirac ())` with `n = 2`, `E = ℝ`, `L = ![3, 1]` (`L_g = 2`, `μ = 2`),
`δ = 0`, `σ = 0`, `δ' = 1`, `X₀ = consensusLift 2 1000`, and `ε = 500000`, all standing
assumptions hold while `1 < ∫ ω, ‖X N ω - consensusProj (X N ω)‖ ^ 2 ∂P`. -/
theorem erratum1_stoch_counterexample_k0 :
    ∃ (L : Fin 2 → ℝ) (f : Fin 2 → ℝ → ℝ) (g : Fin 2 → ℝ → ℝ)
      (G : ℕ → SimpleGraph (Fin 2)) (W : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
      (X₀ : NetSpace 2 ℝ) (P : Measure Unit) (D_meas : Measure Unit)
      (gTil : NetSpace 2 ℝ → Unit → NetSpace 2 ℝ) (ξ : ℕ → Unit → Unit),
      ∃ (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure D_meas),
      let γ := (globalLip L)⁻¹; let D_val := paperStochBoundD L f g 2 0 0 0 1 X₀ 0
      let T_step := commSteps 1 (1 / 2) D_val 1
      let N := gradSteps (globalLip L) 2 (sumObj f (netAvg X₀) - 0) 500000
      let X := stochDgdConsensus W gTil γ (fun _ ↦ T_step) X₀ ξ
      IsLocalSmoothFamily L f g ∧ TauCeti.IsPolyakLojasiewicz 2 0 (sumObj f) (sumGrad g) ∧
        IsBiasedGradOracle 0 0 (stackedGrad g) D_meas gTil ∧
        StronglyMeasurable (Function.uncurry gTil) ∧ IsMixingMatrixSeq G W 1 (1 / 2) ∧
        X₀ ∈ consensusSubspace 2 ℝ ∧ optSet (sumObj f) 0 = {(0 : ℝ)} ∧
        ProbabilityTheory.iIndepFun ξ P ∧ (∀ k, Measurable (ξ k)) ∧
        (∀ k, Measure.map (ξ k) P = D_meas) ∧ D_val = 488 ∧
        (1 : ℝ) < ∫ ω, ‖X N ω - consensusProj (X N ω)‖ ^ 2 ∂P := by
  let L : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else 1
  let f : Fin 2 → ℝ → ℝ := fun i x ↦ (L i / 2) * x ^ 2
  let g : Fin 2 → ℝ → ℝ := fun i x ↦ L i * x
  let X₀ : NetSpace 2 ℝ := consensusLift 2 (1000 : ℝ)
  let P : Measure Unit := Measure.dirac ()
  let gTil : NetSpace 2 ℝ → Unit → NetSpace 2 ℝ := fun X _ ↦ stackedGrad g X
  let ξ : ℕ → Unit → Unit := fun _ _ ↦ ()
  have hSmooth : IsLocalSmoothFamily L f g := fun i ↦ by
    fin_cases i <;> exact ⟨by norm_num [L], hasLipschitzGrad_quad_real_stoch (by norm_num [L])⟩
  have hLg : globalLip L = 2 := by simp [globalLip_apply, L, Fin.sum_univ_two]; norm_num
  have hLl : localLip L = 3 := le_antisymm
    (by rw [localLip_le_iff]; intro i; fin_cases i <;> norm_num [L]) (le_localLip L 0)
  have hsum_f : ∀ x : ℝ, sumObj f x = x ^ 2 := fun x ↦ by
    simp [sumObj_apply, f, L, Fin.sum_univ_two]; ring
  have hsum_g : ∀ x : ℝ, sumGrad g x = 2 * x := fun x ↦ by
    simp [sumGrad_apply, g, L, Fin.sum_univ_two]; ring
  have hPL : TauCeti.IsPolyakLojasiewicz 2 0 (sumObj f) (sumGrad g) :=
    ⟨two_pos, fun x ↦ ⟨by rw [hsum_f]; positivity, by
      rw [hsum_f, hsum_g, Real.norm_eq_abs, sq_abs]; ring_nf; exact le_rfl⟩⟩
  have hopt : optSet (sumObj f) 0 = {(0 : ℝ)} := by
    ext x; rw [mem_optSet_iff, mem_singleton_iff, hsum_f]; exact sq_eq_zero_iff
  have hdet : IsDetBiasedOracle 0 (stackedGrad g) (stackedGrad g) := ⟨le_rfl, fun _ ↦ by simp⟩
  have hOracle : IsBiasedGradOracle 0 0 (stackedGrad g) P gTil := hdet.isBiasedGradOracle P
  have hgTil : StronglyMeasurable (Function.uncurry gTil) :=
    (hSmooth.hasLipschitzGrad_stackedObj.continuous_grad.comp continuous_fst).stronglyMeasurable
  have hgrad0 : stackedGrad g (consensusLift 2 (0 : ℝ)) = 0 := by ext i; simp [g]
  have hD : paperStochBoundD L f g 2 0 0 0 1 X₀ 0 = 488 := by
    rw [paperStochBoundD_apply, stochInexactSq_apply, hLg, hLl, hgrad0, norm_zero]; norm_num
  refine ⟨L, f, g, fun _ ↦ ⊤, fun _ ↦ lazyTwoNodeMatStoch, X₀, P, P, gTil, ξ,
    inferInstance, inferInstance, hSmooth, hPL, hOracle, hgTil, isMixingMatrixSeq_lazyTwoNodeStoch,
    consensusLift_mem_consensusSubspace 1000, hopt, iIndepFun_unit_const P,
    fun _ ↦ measurable_const, fun _ ↦ by simp [ξ, P], hD, ?_⟩
  set T_step := commSteps 1 (1 / 2) (paperStochBoundD L f g 2 0 0 0 1 X₀ 0) 1
  have hT_le : T_step ≤ 8 := by
    dsimp only [T_step]; rw [hD, commSteps_def, one_mul]; refine Nat.ceil_le.mpr ?_
    rw [show (1 : ℝ) / (2 * (1 / 2)) = 1 by norm_num, one_mul, div_one, Nat.cast_ofNat,
      Real.log_le_iff_le_exp (by norm_num)]
    have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have h16 : (3 / 2 : ℝ) ^ 16 ≤ Real.exp 8 :=
      (pow_le_pow_left₀ (by positivity) h1 16).trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
    exact (by norm_num : (488 : ℝ) ≤ (3 / 2 : ℝ) ^ 16).trans h16
  have hN_eq : gradSteps (globalLip L) 2 (sumObj f (netAvg X₀) - 0) 500000 = 1 := by
    rw [gradSteps_def, hLg, show netAvg X₀ = 1000 from netAvg_consensusLift 1000, hsum_f,
      show (2 : ℝ) / 2 * Real.log ((1000 ^ 2 - 0) / 500000) = Real.log 2 by norm_num]
    refine (Nat.ceil_eq_iff one_ne_zero).mpr ⟨by simpa using Real.log_pos (by norm_num), ?_⟩
    rw [Nat.cast_one, Real.log_le_iff_le_exp two_pos]; linarith [Real.add_one_le_exp (1 : ℝ)]
  set Z₁ := stochDgdConsensusPreStep (fun _ ↦ lazyTwoNodeMatStoch) gTil (globalLip L)⁻¹
    (fun _ ↦ T_step) X₀ ξ 0 ()
  have havgZ : netAvg Z₁ = 0 := by
    rw [show Z₁ = X₀ - (globalLip L)⁻¹ • stackedGrad g X₀ from rfl, netAvg_sub, netAvg_smul,
      show X₀ = consensusLift 2 (1000 : ℝ) from rfl, netAvg_consensusLift,
      netAvg_stackedGrad_consensusLift, hLg, hsum_g]; norm_num
  have hZ₁_val : ∀ i : Fin 2, (Z₁ - consensusProj Z₁) i = if i = 0 then -500 else 500 := fun i ↦ by
    rw [PiLp.sub_apply, consensusProj_apply, havgZ]; dsimp only [Z₁]
    rw [stochDgdConsensusPreStep_apply, stochDgdConsensus_zero, hLg]
    fin_cases i <;> simp [X₀, gTil, g, L] <;> norm_num
  have hZ₁_sq : ‖Z₁ - consensusProj Z₁‖ ^ 2 = 500000 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hZ₁_val 0, hZ₁_val 1]; simp; norm_num
  rw [hN_eq]; dsimp only [P]
  rw [integral_dirac, stochDgdConsensus_preStep,
    consensusProj_consensusRun isMixingMatrixSeq_lazyTwoNodeStoch.one_vecMul,
    consensusRun_lazyTwoNodeStoch_sub_consensusProj, norm_smul,
    Real.norm_of_nonneg (by positivity), mul_pow, hZ₁_sq]
  have hpow : (1 / 256 : ℝ) ≤ (1 / 2 : ℝ) ^ T_step := by
    rw [show (1 / 256 : ℝ) = (1 / 2 : ℝ) ^ 8 by norm_num]
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) hT_le
  nlinarith [pow_le_pow_left₀ (by positivity) hpow 2]

end Erratum1StochCounterexample

end Papers.arxiv_2210_03810
