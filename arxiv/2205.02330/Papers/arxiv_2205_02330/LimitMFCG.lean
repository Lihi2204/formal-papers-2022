module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Angiuli, Nils Detering, Jean-Pierre
   Fouque, Mathieu Laurière, Jimin Lin, "Reinforcement Learning Algorithm for Mixed Mean Field
   Control Games", arXiv:2205.02330 (v1), https://arxiv.org/abs/2205.02330. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoProcess
public import Papers.arxiv_2205_02330.FinitePlayerLQ

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.StochasticFubini
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Limiting Linear-Quadratic MFCG Solution, Brownian FBSDE, and Pontryagin Verification

This module formalizes Appendix A.2 of Angiuli, Detering,
Fouque, Laurière, and Lin (`arXiv:2205.02330v1`):

1. **Limiting mean trajectory**: `limitMeanTraj`, `limitMeanTraj_eq_cosh`,
   `continuous_limitMeanTraj`, and `hasDerivAt_limitMeanTraj` solving
   $\frac{d}{dt}\bar{\mu}^\infty_t = -\phi^\infty_t \bar{\mu}^\infty_t$ with
   $\bar{\mu}^\infty_0 = x_0$.
2. **Closed-loop optimal Brownian Itô processes**: `limitOptimalX`, `limitOptimalY`, and
   `limitOptimalControl` constructed on a filtered Brownian motion
   (`TauCeti.Probability.IsFilteredPreBrownianReal`), proving the forward SDE
   (`isBrownianItoProcess_limitOptimalX`), mean fixed-point identity
   (`integral_limitOptimalX_eq_limitMeanTraj`), backward SDE with zero terminal condition
   (`isBrownianItoProcess_limitOptimalY`, `limitOptimalY_terminal`), global Pontryagin
   optimality verification (`limitOptimalControl_isLeast_cost`) over all admissible $L^2$
   Brownian-integrable controls, and a concrete non-degenerate witness
   (`limitMFCG_nondegenerate_witness`).

## Main declarations

* `Papers.arxiv_2205_02330.limitMeanTraj`,
  `Papers.arxiv_2205_02330.limitMeanTraj_eq_cosh`,
  `Papers.arxiv_2205_02330.continuous_limitMeanTraj`,
  `Papers.arxiv_2205_02330.hasDerivAt_limitMeanTraj`
* `Papers.arxiv_2205_02330.limitMFCGCost`,
  `Papers.arxiv_2205_02330.limitOptimalX`,
  `Papers.arxiv_2205_02330.limitOptimalY`,
  `Papers.arxiv_2205_02330.limitOptimalControl`,
  `Papers.arxiv_2205_02330.limitOptimalY_terminal`,
  `Papers.arxiv_2205_02330.isBrownianItoProcess_limitOptimalX`,
  `Papers.arxiv_2205_02330.integral_limitOptimalX_eq_limitMeanTraj`,
  `Papers.arxiv_2205_02330.isBrownianItoProcess_limitOptimalY`,
  `Papers.arxiv_2205_02330.limitOptimalControl_isLeast_cost`,
  `Papers.arxiv_2205_02330.limitMFCG_nondegenerate_witness`

## Source correspondence

* `main.tex` (`arXiv:2205.02330v1`):
  * , : limiting MFCG mean trajectory, Brownian FBSDE, and
    Pontryagin optimality verification.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_02330

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Limiting MFCG Mean Trajectory and Cost Functional -/

/-- Limiting MFCG mean trajectory
$\bar{\mu}^\infty_t = x_0 \exp\left(-\int_0^t \phi^\infty_s \, ds\right)$,
where $\phi^\infty_s = \mathrm{riccatiTanh}(c_2, T, s)$. -/
def limitMeanTraj (c₂ T x₀ t : ℝ) : ℝ :=
  x₀ * Real.exp (-(∫ s in (0 : ℝ)..t, riccatiTanh c₂ T s))

/-- Definitional unfolding of `limitMeanTraj`. -/
theorem limitMeanTraj_def (c₂ T x₀ t : ℝ) :
    limitMeanTraj c₂ T x₀ t =
      x₀ * Real.exp (-(∫ s in (0 : ℝ)..t, riccatiTanh c₂ T s)) := by rfl

/-- Pointwise evaluation of `limitMeanTraj`. -/
@[simp, grind =]
theorem limitMeanTraj_apply (c₂ T x₀ t : ℝ) :
    limitMeanTraj c₂ T x₀ t =
      x₀ * Real.exp (-(∫ s in (0 : ℝ)..t, riccatiTanh c₂ T s)) := by rfl

/-- Initial value `limitMeanTraj c₂ T x₀ 0 = x₀`. -/
theorem limitMeanTraj_zero (c₂ T x₀ : ℝ) : limitMeanTraj c₂ T x₀ 0 = x₀ := by
  simp [limitMeanTraj_apply]

/-- Closed-form hyperbolic-cosine formula for `limitMeanTraj`:
$\bar{\mu}^\infty_t = x_0 \frac{\cosh(\sqrt{c_2}(T - t))}{\cosh(\sqrt{c_2} T)}$. -/
theorem limitMeanTraj_eq_cosh (c₂ T x₀ t : ℝ) :
    limitMeanTraj c₂ T x₀ t =
      x₀ * Real.cosh (Real.sqrt c₂ * (T - t)) / Real.cosh (Real.sqrt c₂ * T) := by
  by_cases hc₂ : Real.sqrt c₂ = 0
  · simp [limitMeanTraj_apply, riccatiTanh_apply, hc₂]
  · set a := Real.sqrt c₂
    have hF (s : ℝ) : HasDerivAt (fun r : ℝ ↦ -Real.log (Real.cosh (a * (T - r))))
        (riccatiTanh c₂ T s) s := by
      have harg : HasDerivAt (fun r : ℝ ↦ a * (T - r)) (-a) s := by
        have h := ((hasDerivAt_const s T).sub (hasDerivAt_id s)).const_mul a
        simpa using h
      have hcosh : HasDerivAt (fun r : ℝ ↦ Real.cosh (a * (T - r)))
          (Real.sinh (a * (T - s)) * (-a)) s := harg.cosh
      have hne : Real.cosh (a * (T - s)) ≠ 0 := (Real.cosh_pos _).ne'
      have hlog := (hcosh.log hne).neg
      refine hlog.congr_deriv ?_
      have htanh : Real.tanh (a * (T - s)) =
          Real.sinh (a * (T - s)) / Real.cosh (a * (T - s)) :=
        Real.tanh_eq_sinh_div_cosh _
      rw [riccatiTanh_eq_sqrt_mul_tanh]
      change -(Real.sinh (a * (T - s)) * -a / Real.cosh (a * (T - s))) = a * Real.tanh (a * (T - s))
      rw [htanh]
      ring
    have hint : ∫ s in (0 : ℝ)..t, riccatiTanh c₂ T s =
        Real.log (Real.cosh (a * T)) - Real.log (Real.cosh (a * (T - t))) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF s)
        ((continuous_riccatiTanh c₂ T).intervalIntegrable 0 t)]
      simp only [sub_zero]
      ring
    rw [limitMeanTraj_apply, hint, neg_sub,
      Real.exp_sub, Real.exp_log (Real.cosh_pos _), Real.exp_log (Real.cosh_pos _)]
    ring

/-- Continuity of `limitMeanTraj c₂ T x₀` in time `t`. -/
theorem continuous_limitMeanTraj (c₂ T x₀ : ℝ) : Continuous (limitMeanTraj c₂ T x₀) := by
  have heq : limitMeanTraj c₂ T x₀ = fun t ↦
      x₀ * Real.cosh (Real.sqrt c₂ * (T - t)) / Real.cosh (Real.sqrt c₂ * T) :=
    funext (limitMeanTraj_eq_cosh c₂ T x₀)
  rw [heq]
  exact (continuous_const.mul (Real.continuous_cosh.comp
    (continuous_const.mul (continuous_const.sub continuous_id)))).div_const _

/-- Differential equation solved by `limitMeanTraj`:
$\frac{d}{dt} \bar{\mu}^\infty_t = -\phi^\infty_t \bar{\mu}^\infty_t$. -/
theorem hasDerivAt_limitMeanTraj (c₂ T x₀ t : ℝ) :
    HasDerivAt (limitMeanTraj c₂ T x₀) (-riccatiTanh c₂ T t * limitMeanTraj c₂ T x₀ t) t := by
  have heq : limitMeanTraj c₂ T x₀ = fun s ↦
      x₀ * Real.cosh (Real.sqrt c₂ * (T - s)) / Real.cosh (Real.sqrt c₂ * T) :=
    funext (limitMeanTraj_eq_cosh c₂ T x₀)
  rw [heq]
  have harg : HasDerivAt (fun s : ℝ ↦ Real.sqrt c₂ * (T - s)) (-Real.sqrt c₂) t := by
    have h := ((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_mul (Real.sqrt c₂)
    simpa using h
  have hcosh := ((harg.cosh.const_mul x₀).div_const (Real.cosh (Real.sqrt c₂ * T)))
  refine hcosh.congr_deriv ?_
  dsimp only
  rw [riccatiTanh_eq_sqrt_mul_tanh, Real.tanh_eq_sinh_div_cosh]
  have hne : Real.cosh (Real.sqrt c₂ * (T - t)) ≠ 0 := (Real.cosh_pos _).ne'
  have hne0 : Real.cosh (Real.sqrt c₂ * T) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp [hne, hne0]

/-- Mean-field control game cost functional on `[0, T]` for a fixed deterministic flow `μbar`,
control `α`, and state `X`:
$$J(\alpha; \mu) = \mathbb{E}\left[\int_0^T \left\{\frac{1}{2}\alpha_t^2 +
\frac{c_1}{2}(\bar{\mu}_t - X_t)^2 + \frac{c_2}{2}(\mathbb{E}[X_t])^2\right\} dt\right].$$ -/
def limitMFCGCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c₁ c₂ : ℝ) (T : ℝ≥0) (μbar : ℝ≥0 → ℝ) (α X : ℝ≥0 → Ω → ℝ) : ℝ :=
  (∫ p, (1 / 2) * (α p.1 p.2) ^ 2 + (c₁ / 2) * (μbar p.1 - X p.1 p.2) ^ 2
    ∂((timeMeasure T).prod P)) +
    ∫ t, (c₂ / 2) * (∫ ω, X t ω ∂P) ^ 2 ∂(timeMeasure T)

/-- Definitional unfolding of `limitMFCGCost`. -/
theorem limitMFCGCost_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c₁ c₂ : ℝ) (T : ℝ≥0) (μbar : ℝ≥0 → ℝ) (α X : ℝ≥0 → Ω → ℝ) :
    limitMFCGCost P c₁ c₂ T μbar α X =
      (∫ p, (1 / 2) * (α p.1 p.2) ^ 2 + (c₁ / 2) * (μbar p.1 - X p.1 p.2) ^ 2
        ∂((timeMeasure T).prod P)) +
        ∫ t, (c₂ / 2) * (∫ ω, X t ω ∂P) ^ 2 ∂(timeMeasure T) := by rfl

/-- Pointwise evaluation of `limitMFCGCost`. -/
@[simp, grind =]
theorem limitMFCGCost_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c₁ c₂ : ℝ) (T : ℝ≥0) (μbar : ℝ≥0 → ℝ) (α X : ℝ≥0 → Ω → ℝ) :
    limitMFCGCost P c₁ c₂ T μbar α X =
      (∫ p, (1 / 2) * (α p.1 p.2) ^ 2 + (c₁ / 2) * (μbar p.1 - X p.1 p.2) ^ 2
        ∂((timeMeasure T).prod P)) +
        ∫ t, (c₂ / 2) * (∫ ω, X t ω ∂P) ^ 2 ∂(timeMeasure T) := by rfl

/-! ### 2. Closed-Loop Optimal Brownian FBSDE and Pontryagin Verification -/

section LimitingFBSDE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- Explicit integrating-factor solution for the closed-loop limiting MFCG state process
$dX^*_t = \bigl(\eta^\infty_t (\bar{\mu}^\infty_t - X^*_t) - \phi^\infty_t \bar{\mu}^\infty_t
\bigr) dt + \sigma \, dW_t$ on `[0, T]` with initial value `X₀`:
$$X^*_t = \bar{\mu}^\infty_t + \frac{\cosh(\sqrt{c_1}(T - t))}{\cosh(\sqrt{c_1} T)} (X_0 - x_0)
+ \sigma \cosh(\sqrt{c_1}(T - t)) \int_0^t \frac{1}{\cosh(\sqrt{c_1}(T - s))} \, dW_s.$$ -/
def limitOptimalX (hW : IsFilteredPreBrownianReal ℱ W P)
    (c₁ c₂ σ x₀ : ℝ) (T : ℝ≥0) (X₀ : Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  limitMeanTraj c₂ T x₀ t +
    (Real.cosh (Real.sqrt c₁ * (T - t)) / Real.cosh (Real.sqrt c₁ * T)) * (X₀ ω - x₀) +
    σ * Real.cosh (Real.sqrt c₁ * (T - t)) *
      hW.itoIntegral (fun s _ ↦ 1 / Real.cosh (Real.sqrt c₁ * (T - s))) t ω

/-- Definitional unfolding of `limitOptimalX`. -/
theorem limitOptimalX_def (hW : IsFilteredPreBrownianReal ℱ W P)
    (c₁ c₂ σ x₀ : ℝ) (T : ℝ≥0) (X₀ : Ω → ℝ) :
    limitOptimalX hW c₁ c₂ σ x₀ T X₀ = fun (t : ℝ≥0) ω ↦
      limitMeanTraj c₂ T x₀ t +
        (Real.cosh (Real.sqrt c₁ * (T - t)) / Real.cosh (Real.sqrt c₁ * T)) * (X₀ ω - x₀) +
        σ * Real.cosh (Real.sqrt c₁ * (T - t)) *
          hW.itoIntegral (fun s _ ↦ 1 / Real.cosh (Real.sqrt c₁ * (T - s))) t ω := by rfl

/-- Pointwise evaluation of `limitOptimalX`. -/
@[simp, grind =]
theorem limitOptimalX_apply (hW : IsFilteredPreBrownianReal ℱ W P)
    (c₁ c₂ σ x₀ : ℝ) (T : ℝ≥0) (X₀ : Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    limitOptimalX hW c₁ c₂ σ x₀ T X₀ t ω =
      limitMeanTraj c₂ T x₀ t +
        (Real.cosh (Real.sqrt c₁ * (T - t)) / Real.cosh (Real.sqrt c₁ * T)) * (X₀ ω - x₀) +
        σ * Real.cosh (Real.sqrt c₁ * (T - t)) *
          hW.itoIntegral (fun s _ ↦ 1 / Real.cosh (Real.sqrt c₁ * (T - s))) t ω := by rfl

/-- Closed-loop limiting adjoint process
$Y^*_t = -\eta^\infty_t (\bar{\mu}^\infty_t - X^*_t) + \phi^\infty_t \bar{\mu}^\infty_t$. -/
def limitOptimalY (hW : IsFilteredPreBrownianReal ℱ W P)
    (c₁ c₂ σ x₀ : ℝ) (T : ℝ≥0) (X₀ : Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  -riccatiTanh c₁ T t * (limitMeanTraj c₂ T x₀ t - limitOptimalX hW c₁ c₂ σ x₀ T X₀ t ω) +
    riccatiTanh c₂ T t * limitMeanTraj c₂ T x₀ t

/-- Definitional unfolding of `limitOptimalY`. -/
theorem limitOptimalY_def (hW : IsFilteredPreBrownianReal ℱ W P)
    (c₁ c₂ σ x₀ : ℝ) (T : ℝ≥0) (X₀ : Ω → ℝ) :
    limitOptimalY hW c₁ c₂ σ x₀ T X₀ = fun (t : ℝ≥0) ω ↦
      -riccatiTanh c₁ T t * (limitMeanTraj c₂ T x₀ t - limitOptimalX hW c₁ c₂ σ x₀ T X₀ t ω) +
        riccatiTanh c₂ T t * limitMeanTraj c₂ T x₀ t := by rfl

/-- Pointwise evaluation of `limitOptimalY`. -/
@[simp, grind =]
theorem limitOptimalY_apply (hW : IsFilteredPreBrownianReal ℱ W P)
    (c₁ c₂ σ x₀ : ℝ) (T : ℝ≥0) (X₀ : Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    limitOptimalY hW c₁ c₂ σ x₀ T X₀ t ω =
      -riccatiTanh c₁ T t * (limitMeanTraj c₂ T x₀ t - limitOptimalX hW c₁ c₂ σ x₀ T X₀ t ω) +
        riccatiTanh c₂ T t * limitMeanTraj c₂ T x₀ t := by rfl

/-- Closed-loop optimal control $\alpha^*_t = -Y^*_t$. -/
def limitOptimalControl (hW : IsFilteredPreBrownianReal ℱ W P)
    (c₁ c₂ σ x₀ : ℝ) (T : ℝ≥0) (X₀ : Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  -limitOptimalY hW c₁ c₂ σ x₀ T X₀ t ω

/-- Definitional unfolding of `limitOptimalControl`. -/
theorem limitOptimalControl_def (hW : IsFilteredPreBrownianReal ℱ W P)
    (c₁ c₂ σ x₀ : ℝ) (T : ℝ≥0) (X₀ : Ω → ℝ) :
    limitOptimalControl hW c₁ c₂ σ x₀ T X₀ = fun (t : ℝ≥0) ω ↦
      -limitOptimalY hW c₁ c₂ σ x₀ T X₀ t ω := by rfl

/-- Pointwise evaluation of `limitOptimalControl`. -/
@[simp, grind =]
theorem limitOptimalControl_apply (hW : IsFilteredPreBrownianReal ℱ W P)
    (c₁ c₂ σ x₀ : ℝ) (T : ℝ≥0) (X₀ : Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    limitOptimalControl hW c₁ c₂ σ x₀ T X₀ t ω =
      -limitOptimalY hW c₁ c₂ σ x₀ T X₀ t ω := by rfl

/-- At terminal time `t = T`, the limiting adjoint vanishes everywhere: `Y^*_T = 0`. -/
theorem limitOptimalY_terminal (hW : IsFilteredPreBrownianReal ℱ W P)
    (c₁ c₂ σ x₀ : ℝ) (T : ℝ≥0) (X₀ : Ω → ℝ) (ω : Ω) :
    limitOptimalY hW c₁ c₂ σ x₀ T X₀ T ω = 0 := by
  simp [limitOptimalY_apply]

private lemma brownianIntegrable_of_continuous_det {f : ℝ≥0 → ℝ} (hf : Continuous f)
    [IsFiniteMeasure P] :
    BrownianIntegrable ℱ P (fun t (_ : Ω) ↦ f t) := by
  have hp : IsStronglyPredictable ℱ (fun t (_ : Ω) ↦ f t) :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ hf)
  refine ⟨hp, fun T ↦ ?_⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ≥0) T)
    hf.continuousOn
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  refine MemLp.of_bound (hp.mono ℱ.predictable_le_prod).aestronglyMeasurable (max C 0) ?_
  have hnull : ((timeMeasure T).prod P) ((Set.Ioc 0 T)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
    rw [Measure.prod_prod, timeMeasure_def,
      Measure.restrict_apply measurableSet_Ioc.compl, Set.compl_inter_self, measure_empty, zero_mul]
  filter_upwards [compl_mem_ae_iff.mpr hnull] with ⟨s, ω⟩ hs
  have hs_ioc : s ∈ Set.Ioc 0 T := by simpa using hs
  rw [Real.norm_eq_abs]
  have hCs : |f s| ≤ C := by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs_ioc.2⟩
  exact hCs.trans (le_max_left _ _)

private lemma memLp_uncurry_timeMeasure_of_ito
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → ℝ} {b σ X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianItoProcess hW X₀ b σ X) (t : ℝ≥0) :
    MemLp (Function.uncurry X) 2 ((timeMeasure t).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨Xpred, hXpred, hind⟩ :=
    hX.stronglyAdapted.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
      (hX.ae_continuous.mono fun _ hω ↦ hω.isLeftContinuous)
  have hae_prod : Function.uncurry Xpred =ᵐ[(timeMeasure t).prod P] Function.uncurry X :=
    (Measure.quasiMeasurePreserving_snd.ae hind).mono fun ⟨u, _⟩ h ↦ h u
  have hae_le : ∀ᵐ u ∂(timeMeasure t), u ≤ t := by
    rw [timeMeasure_def]; exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hu ↦ hu.2
  refine ((hX.memLp_sSup_abs_Icc hc t).comp_snd (timeMeasure t)).mono
    ((hXpred.mono ℱ.predictable_le_prod).aestronglyMeasurable.congr hae_prod) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_le,
    Measure.quasiMeasurePreserving_snd.ae hX.ae_continuous] with ⟨u, ω⟩ hut hcω
  have hle : |X u ω| ≤ sSup ((fun r ↦ |X r ω|) '' Set.Icc 0 t) :=
    le_csSup (isCompact_Icc.image hcω.abs).bddAbove ⟨u, ⟨zero_le, hut⟩, rfl⟩
  change ‖X u ω‖ ≤ ‖sSup ((fun r ↦ |X r ω|) '' Set.Icc 0 t)‖
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans hle)]

private lemma brownianIntegrable_of_isBrownianItoProcess
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → ℝ} {b σ X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianItoProcess hW X₀ b σ X)
    (hX_pred : IsStronglyPredictable ℱ X) :
    BrownianIntegrable ℱ P X := by
  refine ⟨hX_pred, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  exact memLp_uncurry_timeMeasure_of_ito hW hc hX T

private lemma map_coe_timeMeasure (t : ℝ≥0) :
    Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasure t) = volume.restrict (Set.Ioc 0 (t : ℝ)) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply NNReal.continuous_coe.measurable hs,
    timeMeasure_apply t (NNReal.continuous_coe.measurable hs),
    Measure.restrict_apply hs]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
  constructor
  · rintro ⟨u, hmem, rfl⟩
    exact ⟨hmem.1, hmem.2⟩
  · rintro ⟨hxs, hx_ioc⟩
    exact ⟨⟨x, hx_ioc.1.le⟩, ⟨hxs, hx_ioc⟩, rfl⟩

private lemma integrableOn_real_of_integrableOn_nnvolume {t : ℝ≥0} {g : ℝ≥0 → ℝ}
    (hg : IntegrableOn g (Set.Ioc 0 t) nnvolume) :
    IntegrableOn (fun s : ℝ ↦ g s.toNNReal) (Set.Ioc 0 (t : ℝ)) volume := by
  have hg_tm : Integrable g (timeMeasure t) := by
    rwa [timeMeasure_def, ← nnvolume_def]
  have h1 : Integrable (fun s : ℝ ↦ g s.toNNReal)
      (Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasure t)) := by
    refine (NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff).mpr ?_
    simpa [Function.comp_def, Real.toNNReal_coe] using hg_tm
  rwa [map_coe_timeMeasure t] at h1

private lemma setIntegral_Ioc_nnvolume_eq_setIntegral_real {t : ℝ≥0} {g : ℝ≥0 → ℝ} :
    ∫ s in Set.Ioc 0 t, g s ∂nnvolume = ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), g s.toNNReal := by
  rw [nnvolume_def, ← timeMeasure_def, ← map_coe_timeMeasure t,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
  simp [Real.toNNReal_coe]

private lemma setIntegral_Ioc_nnvolume_fun_eq_real {u t : ℝ≥0} (hut : u ≤ t) {g : ℝ → ℝ}
    (hg : Continuous g) :
    ∫ s in Set.Ioc u t, g s ∂nnvolume = ∫ s in (u : ℝ)..(t : ℝ), g s := by
  have heq : ∫ s in Set.Ioc u t, g s ∂nnvolume =
      (∫ s in Set.Ioc 0 t, g s ∂nnvolume) - ∫ s in Set.Ioc 0 u, g s ∂nnvolume := by
    have hdisj : Disjoint (Set.Ioc (0 : ℝ≥0) u) (Set.Ioc u t) :=
      Set.disjoint_left.mpr fun _ (h1 : _ ∈ Set.Ioc (0 : ℝ≥0) u) (h2 : _ ∈ Set.Ioc u t) ↦
        h1.2.not_gt h2.1
    have h1 : IntegrableOn (fun s : ℝ≥0 ↦ g s) (Set.Ioc 0 u) nnvolume :=
      (hg.comp NNReal.continuous_coe).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have h2 : IntegrableOn (fun s : ℝ≥0 ↦ g s) (Set.Ioc u t) nnvolume :=
      (hg.comp NNReal.continuous_coe).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hu := setIntegral_union hdisj measurableSet_Ioc h1 h2
    rw [Set.Ioc_union_Ioc_eq_Ioc zero_le hut] at hu
    linarith
  have h0 (c : ℝ≥0) :
      ∫ s in Set.Ioc 0 c, g (s : ℝ) ∂nnvolume = ∫ s in (0 : ℝ)..(c : ℝ), g s := by
    rw [setIntegral_Ioc_nnvolume_eq_setIntegral_real,
      ← intervalIntegral.integral_of_le c.coe_nonneg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hs
    rw [Set.uIoc_of_le c.coe_nonneg] at hs
    rw [Real.coe_toNNReal s hs.1.le]
  rw [heq, h0 t, h0 u,
    intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable 0 t)
      (hg.intervalIntegrable 0 u)]

private lemma integral_Ioc_det_mul_ibp {f f' h : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ s, HasDerivAt f (f' s) s) (hf' : Continuous f')
    (hh : IntegrableOn h (Set.Ioc 0 t) volume) :
    ∫ s in Set.Ioc 0 t, (f' s * (∫ u in Set.Ioc 0 s, h u) + f s * h s) =
      f t * ∫ s in Set.Ioc 0 t, h s := by
  have hh_int : IntervalIntegrable h volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hh
  have hc0 : (0 : ℝ) ∈ Set.uIcc 0 t := left_mem_uIcc
  have hf_ac : AbsolutelyContinuousOnInterval f 0 t := by
    refine ((LipschitzWith.const (f 0)).lipschitzOnWith.absolutelyContinuousOnInterval.add
      ((hf'.intervalIntegrable 0 t).absolutelyContinuousOnInterval_intervalIntegral
        hc0)).congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht] at hs
    dsimp only [Pi.add_apply]
    linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hf x)
      (hf'.intervalIntegrable 0 s)]
  let g_ivl : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, h u
  have hg_ac : AbsolutelyContinuousOnInterval g_ivl 0 t :=
    hh_int.absolutelyContinuousOnInterval_intervalIntegral hc0
  have hibp := hf_ac.integral_deriv_mul_eq_sub hg_ac
  rw [show g_ivl 0 = 0 by simp [g_ivl],
    show g_ivl t = ∫ u in Set.Ioc 0 t, h u by simp [g_ivl, intervalIntegral.integral_of_le ht],
    intervalIntegral.integral_of_le ht, mul_zero, sub_zero] at hibp
  refine (integral_congr_ae ?_).symm.trans hibp
  filter_upwards [ae_restrict_of_ae (IntervalIntegrable.ae_hasDerivAt_integral hh_int),
    ae_restrict_mem measurableSet_Ioc] with s hd_g hs
  rw [(hf s).deriv, (hd_g (by rw [Set.uIcc_of_le ht]; exact ⟨hs.1.le, hs.2⟩) 0 hc0).deriv,
    show g_ivl s = ∫ u in Set.Ioc 0 s, h u by
      simp [g_ivl, intervalIntegral.integral_of_le hs.1.le]]

private lemma itoIntegral_det_mul_eq_f_mul_sub
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f')
    {σ : ℝ≥0 → Ω → ℝ} (hσ : BrownianIntegrable ℱ P σ) (t : ℝ≥0) :
    hW.itoIntegral (fun s ω ↦ f s * σ s ω) t =ᵐ[P] fun ω ↦
      f t * hW.itoIntegral σ t ω -
        ∫ s in Set.Ioc 0 t, f' s * hW.itoIntegral σ s ω ∂nnvolume := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hf_cont : Continuous f := Differentiable.continuous fun x ↦ (hf x).differentiableAt
  have hfc_nn : Continuous (fun s : ℝ≥0 ↦ f s) := hf_cont.comp NNReal.continuous_coe
  have hf'_meas : AEStronglyMeasurable (fun s : ℝ≥0 ↦ f' s) (nnvolume.restrict (Ioc 0 t)) :=
    (hf'.comp NNReal.continuous_coe).aestronglyMeasurable
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ≥0) t) (hf'.comp NNReal.continuous_coe).continuousOn
  have hw_bdd : ∃ C', ∀ s ∈ Set.Ioc 0 t, |f' (s : ℝ)| ≤ C' :=
    ⟨C, fun s hs ↦ by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs.2⟩⟩
  have hfub := hW.weighted_stochastic_fubini_Ioc_ae_eq hc hσ (zero_le : (0 : ℝ≥0) ≤ t)
    hf'_meas hw_bdd
  have htail (u : ℝ≥0) :
      (if u ∈ Set.Ioc 0 t then ∫ s in Set.Ioc u t, f' s ∂nnvolume else 0) =
      if u ∈ Set.Ioc 0 t then f t - f u else 0 := by
    split_ifs with hu
    · rw [setIntegral_Ioc_nnvolume_fun_eq_real hu.2 hf',
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hf x)
          (hf'.intervalIntegrable u t)]
    · rfl
  simp_rw [htail] at hfub
  have hbi_mul (g : ℝ≥0 → ℝ) (hg : Continuous g) :
      BrownianIntegrable ℱ P (fun s ω ↦ (if s ≤ t then g s else 0) * σ s ω) := by
    have hg_pred : IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ g s) :=
      StronglyAdapted.isStronglyPredictable_of_continuous
        (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ hg)
    have hg_bi : BrownianIntegrable ℱ P (fun s ω ↦ g s * σ s ω) := by
      refine ⟨hg_pred.mul hσ.isStronglyPredictable, fun T ↦ ?_⟩
      obtain ⟨C', hC'⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ≥0) T)
        hg.continuousOn
      rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
      have hnull : ((timeMeasure T).prod P) ((Set.Ioc 0 T)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
        rw [Measure.prod_prod, timeMeasure_def,
          Measure.restrict_apply measurableSet_Ioc.compl, Set.compl_inter_self, measure_empty,
          zero_mul]
      have hm : AEStronglyMeasurable (Function.uncurry fun s ω ↦ g s * σ s ω)
          ((timeMeasure T).prod P) :=
        ((hg_pred.mul hσ.isStronglyPredictable).mono ℱ.predictable_le_prod).aestronglyMeasurable
      refine ((hσ.memLp_timeMeasure T).const_mul (max C' 0)).mono hm ?_
      filter_upwards [compl_mem_ae_iff.mpr hnull] with ⟨s, ω⟩ hs
      have hs_ioc : s ∈ Set.Ioc 0 T := by simpa using hs
      change ‖g s * σ s ω‖ ≤ ‖max C' 0 * σ s ω‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (le_max_right C' 0)]
      have hCs : |g s| ≤ max C' 0 :=
        (by simpa [Real.norm_eq_abs] using hC' s ⟨zero_le, hs_ioc.2⟩ : |g s| ≤ C').trans
          (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right hCs (abs_nonneg _)
    have heq : (fun s ω ↦ (if s ≤ t then g s else 0) * σ s ω) =
        fun s ω ↦ if s ≤ t then g s * σ s ω else 0 := by
      ext s ω; by_cases hs : s ≤ t <;> simp [hs]
    rw [heq]
    exact hg_bi.ite_le_const t
  have hf_prod_bi := hbi_mul (fun _ ↦ f t) continuous_const
  have hfu_bi := hbi_mul (fun s ↦ f s) hfc_nn
  have hdiff_bi : BrownianIntegrable ℱ P
      (fun u ω ↦ (if u ∈ Ioc 0 t then f t - f u else 0) * σ u ω) := by
    have hpred : IsStronglyPredictable ℱ
        (fun u ω ↦ (if u ∈ Ioc 0 t then f t - f u else 0) * σ u ω) := by
      have hp1 : IsStronglyPredictable ℱ
          (fun u (_ : Ω) ↦ if u ∈ Ioc 0 t then f t - f u else 0) :=
        Measurable.isStronglyPredictable_ite_zero
          (((continuous_const.sub hfc_nn).measurable).comp ℱ.measurable_fst_predictable)
          measurableSet_Ioc
      exact hp1.mul hσ.isStronglyPredictable
    refine (hf_prod_bi.sub hfu_bi).congr hpred fun T' ↦ ?_
    have hnull : ((timeMeasure T').prod P) ({0} ×ˢ (Set.univ : Set Ω)) = 0 := by
      rw [Measure.prod_prod, timeMeasure_singleton_zero, zero_mul]
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ⟨u, ω⟩ hu
    have hu0 : 0 < u := pos_iff_ne_zero.mpr fun h0 ↦ hu ⟨h0, trivial⟩
    change ((if u ≤ t then f (t : ℝ) else 0) * σ u ω -
        (if u ≤ t then f (u : ℝ) else 0) * σ u ω) =
      (if u ∈ Ioc 0 t then f (t : ℝ) - f (u : ℝ) else 0) * σ u ω
    by_cases hut : u ≤ t
    · simp [Set.mem_Ioc, hu0, hut, sub_mul]
    · simp [Set.mem_Ioc, hut]
  have hito_sub_congr :
      hW.itoIntegral (fun u ω ↦ (if u ∈ Ioc 0 t then f t - f u else 0) * σ u ω) ≡ᵐ[P]
        hW.itoIntegral (fun u ω ↦ (if u ≤ t then f t else 0) * σ u ω -
          (if u ≤ t then f u else 0) * σ u ω) := by
    refine hW.itoIntegral_congr_indist hc hdiff_bi (hf_prod_bi.sub hfu_bi).isStronglyPredictable
      fun T' ↦ ?_
    have hnull : ((timeMeasure T').prod P) ({0} ×ˢ (Set.univ : Set Ω)) = 0 := by
      rw [Measure.prod_prod, timeMeasure_singleton_zero, zero_mul]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ⟨u, ω⟩ hu
    have hu0 : 0 < u := pos_iff_ne_zero.mpr fun h0 ↦ hu ⟨h0, trivial⟩
    change (if u ∈ Ioc 0 t then f (t : ℝ) - f (u : ℝ) else 0) * σ u ω =
      (if u ≤ t then f (t : ℝ) else 0) * σ u ω - (if u ≤ t then f (u : ℝ) else 0) * σ u ω
    by_cases hut : u ≤ t
    · simp [Set.mem_Ioc, hu0, hut, sub_mul]
    · simp [Set.mem_Ioc, hut]
  have hsplit : hW.itoIntegral (fun u ω ↦ (if u ∈ Ioc 0 t then f t - f u else 0) * σ u ω) t =ᵐ[P]
      hW.itoIntegral (fun u ω ↦ (if u ≤ t then f t else 0) * σ u ω) t -
        hW.itoIntegral (fun u ω ↦ (if u ≤ t then f u else 0) * σ u ω) t :=
    (hito_sub_congr.ae_eq_eval t).trans
      ((hW.itoIntegral_sub_indist hc hf_prod_bi hfu_bi).ae_eq_eval t)
  have h1 : hW.itoIntegral (fun u ω ↦ (if u ≤ t then f t else 0) * σ u ω) t =ᵐ[P]
      fun ω ↦ f t * hW.itoIntegral σ t ω := by
    have heq : (fun u ω ↦ (if u ≤ t then f t else 0) * σ u ω) =
        fun u ω ↦ if u ≤ t then f t * σ u ω else 0 := by
      ext u ω; by_cases hut : u ≤ t <;> simp [hut]
    rw [heq]
    filter_upwards [(hW.itoIntegral_indicator_Iic_indist hc (hσ.const_mul (f t)) t).ae_eq_eval t,
      (hW.itoIntegral_const_mul_indist hc hσ (f t)).ae_eq_eval t] with ω hstop hmul
    rw [min_self] at hstop
    exact hstop.trans hmul
  have h2 : hW.itoIntegral (fun u ω ↦ (if u ≤ t then f u else 0) * σ u ω) t =ᵐ[P]
      hW.itoIntegral (fun s ω ↦ f s * σ s ω) t := by
    have hfc_pred : IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ f s) :=
      StronglyAdapted.isStronglyPredictable_of_continuous
        (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ hfc_nn)
    have hfc_bi : BrownianIntegrable ℱ P (fun s ω ↦ f s * σ s ω) := by
      refine ⟨hfc_pred.mul hσ.isStronglyPredictable, fun T ↦ ?_⟩
      obtain ⟨C', hC'⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ≥0) T)
        hfc_nn.continuousOn
      rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
      have hnull : ((timeMeasure T).prod P) ((Set.Ioc 0 T)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
        rw [Measure.prod_prod, timeMeasure_def,
          Measure.restrict_apply measurableSet_Ioc.compl, Set.compl_inter_self, measure_empty,
          zero_mul]
      have hm : AEStronglyMeasurable (Function.uncurry fun (s : ℝ≥0) ω ↦ f s * σ s ω)
          ((timeMeasure T).prod P) :=
        ((hfc_pred.mul hσ.isStronglyPredictable).mono ℱ.predictable_le_prod).aestronglyMeasurable
      refine ((hσ.memLp_timeMeasure T).const_mul (max C' 0)).mono hm ?_
      filter_upwards [compl_mem_ae_iff.mpr hnull] with ⟨s, ω⟩ hs
      have hs_ioc : s ∈ Set.Ioc 0 T := by simpa using hs
      change ‖f s * σ s ω‖ ≤ ‖max C' 0 * σ s ω‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (le_max_right C' 0)]
      have hCs : |f (s : ℝ)| ≤ max C' 0 :=
        (by simpa [Real.norm_eq_abs] using hC' s ⟨zero_le, hs_ioc.2⟩ : |f (s : ℝ)| ≤ C').trans
          (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right hCs (abs_nonneg _)
    have heq : (fun u ω ↦ (if u ≤ t then f u else 0) * σ u ω) =
        fun u ω ↦ if u ≤ t then f u * σ u ω else 0 := by
      ext u ω; by_cases hut : u ≤ t <;> simp [hut]
    rw [heq]
    filter_upwards [(hW.itoIntegral_indicator_Iic_indist hc hfc_bi t).ae_eq_eval t] with ω hstop
    simpa only [min_self] using hstop
  filter_upwards [hfub, hsplit, h1, h2, hW.itoIntegral_zero_ae_eq hc hσ] with ω hfa hs h1ω h2ω h0ω
  have h0_val : hW.itoIntegral σ 0 ω = 0 := h0ω
  simp_rw [h0_val, sub_zero] at hfa
  have hs' : hW.itoIntegral (fun u ω' ↦ (if u ∈ Ioc 0 t then f t - f u else 0) * σ u ω') t ω =
      hW.itoIntegral (fun u ω' ↦ (if u ≤ t then f t else 0) * σ u ω') t ω -
        hW.itoIntegral (fun u ω' ↦ (if u ≤ t then f u else 0) * σ u ω') t ω := hs
  have h1' : hW.itoIntegral (fun u ω' ↦ (if u ≤ t then f t else 0) * σ u ω') t ω =
      f t * hW.itoIntegral σ t ω := h1ω
  have h2' : hW.itoIntegral (fun u ω' ↦ (if u ≤ t then f u else 0) * σ u ω') t ω =
      hW.itoIntegral (fun s ω' ↦ f s * σ s ω') t ω := h2ω
  linarith

private lemma brownianIntegrable_det_mul_fn [IsFiniteMeasure P]
    {f : ℝ≥0 → ℝ} (hf : Continuous f) {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    BrownianIntegrable ℱ P (fun t ω ↦ f t * H t ω) := by
  have hf_pred : IsStronglyPredictable ℱ (fun t (_ : Ω) ↦ f t) :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ hf)
  refine ⟨hf_pred.mul hH.isStronglyPredictable, fun T ↦ ?_⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ≥0) T)
    hf.continuousOn
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  have hnull : ((timeMeasure T).prod P) ((Set.Ioc 0 T)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
    rw [Measure.prod_prod, timeMeasure_def,
      Measure.restrict_apply measurableSet_Ioc.compl, Set.compl_inter_self, measure_empty, zero_mul]
  have hm : AEStronglyMeasurable (Function.uncurry fun t ω ↦ f t * H t ω)
      ((timeMeasure T).prod P) :=
    ((hf_pred.mul hH.isStronglyPredictable).mono ℱ.predictable_le_prod).aestronglyMeasurable
  refine ((hH.memLp_timeMeasure T).const_mul (max C 0)).mono hm ?_
  filter_upwards [compl_mem_ae_iff.mpr hnull] with ⟨s, ω⟩ hs
  have hs_ioc : s ∈ Set.Ioc 0 T := by simpa using hs
  change ‖f s * H s ω‖ ≤ ‖max C 0 * H s ω‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (le_max_right C 0)]
  have hCs : |f s| ≤ max C 0 :=
    (by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs_ioc.2⟩ : |f s| ≤ C).trans
      (le_max_left _ _)
  exact mul_le_mul_of_nonneg_right hCs (abs_nonneg _)

private lemma isBrownianItoProcess_det_mul_continuous_drift_aux
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f')
    {X₀ : Ω → ℝ} {b σ X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianItoProcess hW X₀ b σ X)
    (hX_pred : IsStronglyPredictable ℱ X) :
    IsBrownianItoProcess hW (fun ω ↦ f 0 * X₀ ω)
      (fun t ω ↦ f' t * X t ω + f t * b t ω)
      (fun t ω ↦ f t * σ t ω)
      (fun t ω ↦ f t * X t ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hf_cont : Continuous f := Differentiable.continuous fun x ↦ (hf x).differentiableAt
  have hfc_nn : Continuous (fun t : ℝ≥0 ↦ f t) := hf_cont.comp NNReal.continuous_coe
  have hf'c_nn : Continuous (fun t : ℝ≥0 ↦ f' t) := hf'.comp NNReal.continuous_coe
  have hX_bi : BrownianIntegrable ℱ P X :=
    brownianIntegrable_of_isBrownianItoProcess hW hc hX hX_pred
  have hb_new : BrownianIntegrable ℱ P (fun t ω ↦ f' t * X t ω + f t * b t ω) :=
    (brownianIntegrable_det_mul_fn hf'c_nn hX_bi).add
      (brownianIntegrable_det_mul_fn hfc_nn hX.brownianIntegrable_drift)
  have hσ_new : BrownianIntegrable ℱ P (fun t ω ↦ f t * σ t ω) :=
    brownianIntegrable_det_mul_fn hfc_nn hX.brownianIntegrable_diffusion
  rw [isBrownianItoProcess_iff]
  refine ⟨hX.stronglyMeasurable_init.const_mul (f 0), hX.memLp_init.const_mul (f 0),
    hb_new, hσ_new, fun t ↦ (hX.stronglyAdapted t).const_mul (f t),
    hX.ae_continuous.mono fun _ hω ↦ hfc_nn.mul hω, fun t ↦ ?_⟩
  have hX_ind : X ≡ᵐ[P] hW.itoProcess X₀ b σ := hX.indist_itoProcess hc
  filter_upwards [hX.ae_eq_decomp t, hX_ind,
    itoIntegral_det_mul_eq_f_mul_sub hW hc hf hf' hX.brownianIntegrable_diffusion t,
    hX.brownianIntegrable_drift.locallyBrownianIntegrable.ae_integrableOn,
    hW.ae_continuous_itoIntegral hc hX.brownianIntegrable_diffusion]
    with ω hXt hXind hIω hb_int hM_cont
  change f t * X t ω =
    f 0 * X₀ ω + (∫ s, (f' s * X s ω + f s * b s ω) ∂(timeMeasure t)) +
      hW.itoIntegral (fun s ω' ↦ f s * σ s ω') t ω
  have hM_int : IntegrableOn (fun s : ℝ≥0 ↦ f' s * hW.itoIntegral σ s ω)
      (Set.Ioc 0 t) nnvolume :=
    (hf'c_nn.mul hM_cont).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hX0_int : IntegrableOn (fun s : ℝ≥0 ↦ f' s * X₀ ω) (Set.Ioc 0 t) nnvolume :=
    (hf'c_nn.mul continuous_const).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hB_ioc : IntegrableOn (fun s : ℝ≥0 ↦ b s ω) (Set.Ioc 0 t) nnvolume := hb_int t
  have hA_cont : Continuous (fun s : ℝ≥0 ↦ ∫ u in Set.Ioc 0 s, b u ω ∂nnvolume) :=
    continuous_integral_Ioc_of_forall_integrable fun T' ↦ hb_int T'
  have hA_int : IntegrableOn
      (fun s : ℝ≥0 ↦ f' s * ∫ u in Set.Ioc 0 s, b u ω ∂nnvolume) (Set.Ioc 0 t) nnvolume :=
    (hf'c_nn.mul hA_cont).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hfB_int : IntegrableOn (fun s : ℝ≥0 ↦ f s * b s ω) (Set.Ioc 0 t) nnvolume := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (0 : ℝ≥0) t) hfc_nn.continuousOn
    exact (hB_ioc.norm.const_mul (max C 0)).mono'
      ((hfc_nn.aestronglyMeasurable).mul hB_ioc.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          ((by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs.2⟩ : |f (s : ℝ)| ≤ C).trans
            (le_max_left _ _)) (abs_nonneg _))
  have hf'X_eq : ∀ s : ℝ≥0, f' s * X s ω =
      f' s * X₀ ω + f' s * (∫ u in Set.Ioc 0 s, b u ω ∂nnvolume) +
        f' s * hW.itoIntegral σ s ω := fun s ↦ by
    have hs : X s ω = hW.itoProcess X₀ b σ s ω := hXind s
    rw [hW.itoProcess_apply, timeMeasure_def, ← nnvolume_def] at hs
    rw [hs]; ring
  rw [timeMeasure_def, ← nnvolume_def]
  have hfun_split : (fun s : ℝ≥0 ↦ f' s * X s ω + f s * b s ω) =
      fun s : ℝ≥0 ↦
        (f' s * X₀ ω + (f' s * (∫ u in Set.Ioc 0 s, b u ω ∂nnvolume) + f s * b s ω)) +
          f' s * hW.itoIntegral σ s ω := by
    ext s; rw [hf'X_eq s]; ring
  have hcongr : ∫ s in Set.Ioc 0 t, (f' s * X s ω + f s * b s ω) ∂nnvolume =
      (∫ s in Set.Ioc 0 t, f' s * X₀ ω ∂nnvolume) +
      (∫ s in Set.Ioc 0 t, (f' s * (∫ u in Set.Ioc 0 s, b u ω ∂nnvolume) +
        f s * b s ω) ∂nnvolume) +
      (∫ s in Set.Ioc 0 t, f' s * hW.itoIntegral σ s ω ∂nnvolume) := by
    rw [hfun_split]
    rw [integral_add (f := fun s : ℝ≥0 ↦
          f' s * X₀ ω + (f' s * (∫ u in Set.Ioc 0 s, b u ω ∂nnvolume) + f s * b s ω))
        (g := fun s : ℝ≥0 ↦ f' s * hW.itoIntegral σ s ω)
        (hX0_int.add (hA_int.add hfB_int)) hM_int,
      integral_add (f := fun s : ℝ≥0 ↦ f' s * X₀ ω)
        (g := fun s : ℝ≥0 ↦ f' s * (∫ u in Set.Ioc 0 s, b u ω ∂nnvolume) + f s * b s ω)
        hX0_int (hA_int.add hfB_int)]
  have h1_eval : ∫ s in Set.Ioc 0 t, f' s * X₀ ω ∂nnvolume = (f t - f 0) * X₀ ω := by
    rw [integral_mul_const, setIntegral_Ioc_nnvolume_fun_eq_real zero_le hf', NNReal.coe_zero,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hf x)
        (hf'.intervalIntegrable 0 t)]
  have h2_eval : ∫ s in Set.Ioc 0 t,
      (f' s * (∫ u in Set.Ioc 0 s, b u ω ∂nnvolume) + f s * b s ω) ∂nnvolume =
      f t * ∫ s in Set.Ioc 0 t, b s ω ∂nnvolume := by
    have hibp_real := integral_Ioc_det_mul_ibp t.coe_nonneg hf hf'
      (integrableOn_real_of_integrableOn_nnvolume hB_ioc)
    rw [setIntegral_Ioc_nnvolume_eq_setIntegral_real,
      setIntegral_Ioc_nnvolume_eq_setIntegral_real]
    have hcongr_real : ∫ s in Set.Ioc (0 : ℝ) t,
          (f' (s.toNNReal : ℝ) * (∫ u in Set.Ioc 0 s.toNNReal, b u ω ∂nnvolume) +
            f (s.toNNReal : ℝ) * b s.toNNReal ω) =
        ∫ s in Set.Ioc (0 : ℝ) t,
          (f' s * (∫ u in Set.Ioc 0 s, b u.toNNReal ω) + f s * b s.toNNReal ω) :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        rw [setIntegral_Ioc_nnvolume_eq_setIntegral_real, Real.coe_toNNReal s hs.1.le]
    rw [hcongr_real]
    exact hibp_real
  rw [hcongr, h1_eval, h2_eval, hIω, hXt, timeMeasure_def, ← nnvolume_def]
  ring

private lemma isBrownianItoProcess_horizon_stop
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → ℝ} {b σ X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianItoProcess hW X₀ b σ X) (T : ℝ≥0) :
    IsBrownianItoProcess hW X₀ (fun t ω ↦ if t ≤ T then b t ω else 0)
      (fun t ω ↦ if t ≤ T then σ t ω else 0) (fun t ω ↦ X (min t T) ω) := by
  rw [isBrownianItoProcess_iff]
  refine ⟨hX.stronglyMeasurable_init, hX.memLp_init, hX.brownianIntegrable_drift.ite_le_const T,
    hX.brownianIntegrable_diffusion.ite_le_const T,
    fun t ↦ (hX.stronglyAdapted (min t T)).mono (ℱ.mono (min_le_left t T)),
    hX.ae_continuous.mono fun _ hω ↦ hω.comp (continuous_id.min continuous_const), fun t ↦ ?_⟩
  filter_upwards [hX.ae_eq_decomp (min t T),
    (hW.itoIntegral_indicator_Iic_indist hc hX.brownianIntegrable_diffusion T).ae_eq_eval t]
    with ω hXm hstop
  change X (min t T) ω =
    X₀ ω + (∫ s, (if s ≤ T then b s ω else 0) ∂(timeMeasure t)) +
      hW.itoIntegral (fun s ω' ↦ if s ≤ T then σ s ω' else 0) t ω
  have hstop' : hW.itoIntegral (fun s ω' ↦ if s ≤ T then σ s ω' else 0) t ω =
      hW.itoIntegral σ (min t T) ω := hstop
  have hdrift : ∫ s, (if s ≤ T then b s ω else 0) ∂(timeMeasure t) =
      ∫ s, b s ω ∂(timeMeasure (min t T)) := by
    rw [timeMeasure_def, ← nnvolume_def, timeMeasure_def, ← nnvolume_def,
      show (fun s : ℝ≥0 ↦ if s ≤ T then b s ω else 0) = (Set.Iic T).indicator (fun s ↦ b s ω) by
        ext s; by_cases hs : s ≤ T <;> simp [hs],
      setIntegral_indicator measurableSet_Iic, Set.inter_comm]
    rw [show Set.Iic T ∩ Set.Ioc (0 : ℝ≥0) t = Set.Ioc 0 (min t T) by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, le_min_iff]
      exact ⟨fun ⟨h3, h1, h2⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h3, h1, h2⟩⟩]
  rw [hstop', hdrift, hXm]

private lemma isBrownianItoProcess_det_fn
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f') :
    IsBrownianItoProcess hW (fun _ ↦ f 0) (fun t _ ↦ f' t) 0 (fun t _ ↦ f t) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hf_cont : Continuous f := Differentiable.continuous fun x ↦ (hf x).differentiableAt
  have hb_bi : BrownianIntegrable ℱ P (fun t (_ : Ω) ↦ f' t) :=
    brownianIntegrable_of_continuous_det (hf'.comp NNReal.continuous_coe)
  have h0_bi : BrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩
  rw [isBrownianItoProcess_iff]
  refine ⟨stronglyMeasurable_const, memLp_const (f 0), hb_bi, h0_bi,
    fun _ ↦ stronglyMeasurable_const, .of_forall fun _ ↦ hf_cont.comp NNReal.continuous_coe,
    fun t ↦ ?_⟩
  filter_upwards [(hW.itoIntegral_zero_indist hc).ae_eq_eval t] with ω h0
  have h0' : hW.itoIntegral 0 t ω = 0 := h0
  change f t = f 0 + (∫ s, f' s ∂(timeMeasure t)) + hW.itoIntegral 0 t ω
  rw [h0', add_zero, timeMeasure_def, ← nnvolume_def,
    setIntegral_Ioc_nnvolume_fun_eq_real zero_le hf', NNReal.coe_zero,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hf x) (hf'.intervalIntegrable 0 t)]
  ring

private lemma hasDerivAt_cosh_mul (c₁ T t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cosh (Real.sqrt c₁ * (T - s)))
      (-riccatiTanh c₁ T t * Real.cosh (Real.sqrt c₁ * (T - t))) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ Real.sqrt c₁ * (T - s)) (-Real.sqrt c₁) t := by
    have h := ((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_mul (Real.sqrt c₁)
    simpa using h
  refine harg.cosh.congr_deriv ?_
  rw [riccatiTanh_eq_sqrt_mul_tanh, Real.tanh_eq_sinh_div_cosh]
  have hne : Real.cosh (Real.sqrt c₁ * (T - t)) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp [hne]

private lemma isBrownianItoProcess_limitOptimalX_unstopped
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (c₁ c₂ σ x₀ : ℝ) (T : ℝ≥0)
    {X₀ : Ω → ℝ} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀₂ : MemLp X₀ 2 P) :
    IsBrownianItoProcess hW X₀
      (fun t ω ↦
        riccatiTanh c₁ T t * (limitMeanTraj c₂ T x₀ t - limitOptimalX hW c₁ c₂ σ x₀ T X₀ t ω) -
          riccatiTanh c₂ T t * limitMeanTraj c₂ T x₀ t)
      (fun _ _ ↦ σ)
      (limitOptimalX hW c₁ c₂ σ x₀ T X₀) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let μbar : ℝ → ℝ := limitMeanTraj c₂ T x₀
  let φc₂ : ℝ → ℝ := fun t ↦ -riccatiTanh c₂ T t * μbar t
  have hμbar_d : ∀ t, HasDerivAt μbar (φc₂ t) t := fun t ↦ hasDerivAt_limitMeanTraj c₂ T x₀ t
  have hφc₂_cont : Continuous φc₂ :=
    ((continuous_riccatiTanh c₂ T).neg).mul (continuous_limitMeanTraj c₂ T x₀)
  have hμ_ito : IsBrownianItoProcess hW (fun _ ↦ x₀) (fun t _ ↦ φc₂ t) 0
      (fun t _ ↦ μbar t) := by
    simpa [μbar, limitMeanTraj_zero] using isBrownianItoProcess_det_fn hW hc hμbar_d hφc₂_cont
  let ψ : ℝ → ℝ := fun t ↦ Real.cosh (Real.sqrt c₁ * (T - t)) / Real.cosh (Real.sqrt c₁ * T)
  let ψ' : ℝ → ℝ := fun t ↦ -riccatiTanh c₁ T t * ψ t
  have hψ_d : ∀ t, HasDerivAt ψ (ψ' t) t := fun t ↦ by
    have h := (hasDerivAt_cosh_mul c₁ T t).div_const (Real.cosh (Real.sqrt c₁ * T))
    refine h.congr_deriv ?_
    simp only [ψ', ψ]; ring
  have hψ'_cont : Continuous ψ' :=
    ((continuous_riccatiTanh c₁ T).neg).mul
      ((Real.continuous_cosh.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).div_const _)
  have hX0_const : IsBrownianItoProcess hW (fun ω ↦ X₀ ω - x₀) 0 0 (fun _ ω ↦ X₀ ω - x₀) := by
    have h0_bi : BrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) :=
      (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩
    rw [isBrownianItoProcess_iff]
    refine ⟨hX₀.sub stronglyMeasurable_const, hX₀₂.sub (memLp_const x₀), h0_bi, h0_bi,
      fun t ↦ (hX₀.sub stronglyMeasurable_const).mono (ℱ.mono bot_le),
      .of_forall fun _ ↦ continuous_const, fun t ↦ ?_⟩
    filter_upwards [(hW.itoIntegral_zero_indist hc).ae_eq_eval t] with ω h0
    have h0' : hW.itoIntegral 0 t ω = 0 := h0
    change X₀ ω - x₀ = (X₀ ω - x₀) + (∫ _, (0 : ℝ) ∂(timeMeasure t)) + hW.itoIntegral 0 t ω
    simp [h0']
  have hX0_pred : IsStronglyPredictable ℱ (fun (_ : ℝ≥0) ω ↦ X₀ ω - x₀) :=
    ((locallyBrownianIntegrable_const_iff (P := P)).mpr
      (hX₀.sub stronglyMeasurable_const)).isStronglyPredictable
  have hHom :=
    isBrownianItoProcess_det_mul_continuous_drift_aux hW hc hψ_d hψ'_cont hX0_const hX0_pred
  let invCosh : ℝ≥0 → Ω → ℝ := fun s _ ↦ 1 / Real.cosh (Real.sqrt c₁ * (T - s))
  have hinvCosh_bi : BrownianIntegrable ℱ P invCosh := by
    refine brownianIntegrable_of_continuous_det ?_
    exact continuous_const.div (Real.continuous_cosh.comp
      (continuous_const.mul (continuous_const.sub NNReal.continuous_coe)))
      fun _ ↦ (Real.cosh_pos _).ne'
  have h0_bi : BrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩
  let M : ℝ≥0 → Ω → ℝ := hW.itoIntegral invCosh
  have hM_ito : IsBrownianItoProcess hW 0 0 invCosh M := by
    rw [isBrownianItoProcess_iff]
    exact ⟨stronglyMeasurable_zero, MemLp.zero, h0_bi, hinvCosh_bi,
      (hW.isStronglyPredictable_itoIntegral hc hinvCosh_bi).stronglyAdapted,
      hW.ae_continuous_itoIntegral hc hinvCosh_bi,
      fun t ↦ .of_forall fun ω ↦ by simp [M]⟩
  let fCosh : ℝ → ℝ := fun t ↦ σ * Real.cosh (Real.sqrt c₁ * (T - t))
  let fCosh' : ℝ → ℝ := fun t ↦ -riccatiTanh c₁ T t * fCosh t
  have hfCosh_d : ∀ t, HasDerivAt fCosh (fCosh' t) t := fun t ↦ by
    have h := (hasDerivAt_cosh_mul c₁ T t).const_mul σ
    refine h.congr_deriv ?_
    simp only [fCosh', fCosh]; ring
  have hfCosh'_cont : Continuous fCosh' :=
    ((continuous_riccatiTanh c₁ T).neg).mul (continuous_const.mul
      (Real.continuous_cosh.comp (continuous_const.mul (continuous_const.sub continuous_id))))
  have hNoise := isBrownianItoProcess_det_mul_continuous_drift_aux hW hc hfCosh_d hfCosh'_cont
    hM_ito (hW.isStronglyPredictable_itoIntegral hc hinvCosh_bi)
  have hSum := (hμ_ito.add hc hHom).add hc hNoise
  have hX_eq : limitOptimalX hW c₁ c₂ σ x₀ T X₀ =
      (fun (t : ℝ≥0) ω ↦ μbar t + ψ t * (X₀ ω - x₀)) + fun (t : ℝ≥0) ω ↦ fCosh t * M t ω := by
    ext t ω; simp only [limitOptimalX_apply, Pi.add_apply, μbar, ψ, fCosh, M]; ring
  have hX0_eq : (fun ω ↦ x₀ + ψ 0 * (X₀ ω - x₀) + fCosh 0 * 0) = X₀ := by
    ext ω
    have hψ0 : ψ 0 = 1 := by simp only [ψ, sub_zero, div_self (Real.cosh_pos _).ne']
    rw [hψ0]; ring
  have hb_eq :
      (fun (t : ℝ≥0) ω ↦ (φc₂ t + (ψ' t * (X₀ ω - x₀) + ψ t * 0)) +
        (fCosh' t * M t ω + fCosh t * 0)) =
      (fun (t : ℝ≥0) ω ↦ riccatiTanh c₁ T t *
          (limitMeanTraj c₂ T x₀ t - limitOptimalX hW c₁ c₂ σ x₀ T X₀ t ω) -
        riccatiTanh c₂ T t * limitMeanTraj c₂ T x₀ t) := by
    ext t ω; simp only [φc₂, ψ', fCosh', limitOptimalX_apply, μbar, ψ, fCosh, M]; ring
  have hσ_eq :
      (fun (t : ℝ≥0) ω ↦ ((0 : ℝ≥0 → Ω → ℝ) t ω + ψ t * 0) + fCosh t * invCosh t ω) =
      fun _ _ ↦ σ := by
    ext t ω; simp only [Pi.zero_apply, mul_zero, add_zero, zero_add, fCosh, invCosh]
    field_simp [(Real.cosh_pos _).ne']
  have hInit_eq : ((fun _ ↦ x₀) + (fun ω ↦ ψ 0 * (X₀ ω - x₀)) + fun ω ↦ fCosh 0 * 0) = X₀ := by
    ext ω; simp only [Pi.add_apply]; exact congrFun hX0_eq ω
  have hProc_eq : ((fun (t : ℝ≥0) _ ↦ μbar t) + (fun (t : ℝ≥0) ω ↦ ψ t * (X₀ ω - x₀)) +
      fun (t : ℝ≥0) ω ↦ fCosh t * M t ω) = limitOptimalX hW c₁ c₂ σ x₀ T X₀ := by
    ext t ω; exact congrFun (congrFun hX_eq t) ω
  have hDrift_eq : ((fun (t : ℝ≥0) _ ↦ φc₂ t) + (fun (t : ℝ≥0) ω ↦ ψ' t * (X₀ ω - x₀) + ψ t * 0) +
      fun (t : ℝ≥0) ω ↦ fCosh' t * M t ω + fCosh t * 0) =
      (fun (t : ℝ≥0) ω ↦ riccatiTanh c₁ T t *
          (limitMeanTraj c₂ T x₀ t - limitOptimalX hW c₁ c₂ σ x₀ T X₀ t ω) -
        riccatiTanh c₂ T t * limitMeanTraj c₂ T x₀ t) := hb_eq
  have hDiff_eq : (0 + (fun (t : ℝ≥0) _ ↦ ψ t * 0) + fun (t : ℝ≥0) ω ↦ fCosh t * invCosh t ω) =
      fun _ _ ↦ σ := hσ_eq
  have hSum' : IsBrownianItoProcess hW
      ((fun _ ↦ x₀) + (fun ω ↦ ψ 0 * (X₀ ω - x₀)) + fun ω ↦ fCosh 0 * 0)
      ((fun (t : ℝ≥0) _ ↦ φc₂ t) + (fun (t : ℝ≥0) ω ↦ ψ' t * (X₀ ω - x₀) + ψ t * 0) +
        fun (t : ℝ≥0) ω ↦ fCosh' t * M t ω + fCosh t * 0)
      (0 + (fun (t : ℝ≥0) _ ↦ ψ t * 0) + fun (t : ℝ≥0) ω ↦ fCosh t * invCosh t ω)
      ((fun (t : ℝ≥0) _ ↦ μbar t) + (fun (t : ℝ≥0) ω ↦ ψ t * (X₀ ω - x₀)) +
        fun (t : ℝ≥0) ω ↦ fCosh t * M t ω) := hSum
  rwa [hInit_eq, hProc_eq, hDrift_eq, hDiff_eq] at hSum'

/-- **Forward SDE verification for `limitOptimalX`**:
on `[0, T]`, `limitOptimalX` is an `L²` Brownian Itô process solving
$dX^*_t = \bigl(\eta^\infty_t (\bar{\mu}^\infty_t - X^*_t) - \phi^\infty_t \bar{\mu}^\infty_t
\bigr) dt + \sigma \, dW_t$ with initial value `X₀`. -/
theorem isBrownianItoProcess_limitOptimalX
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (c₁ c₂ σ x₀ : ℝ) (T : ℝ≥0)
    {X₀ : Ω → ℝ} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀₂ : MemLp X₀ 2 P) :
    IsBrownianItoProcess hW X₀
      (fun t ω ↦
        if t ≤ T then
          riccatiTanh c₁ T t * (limitMeanTraj c₂ T x₀ t - limitOptimalX hW c₁ c₂ σ x₀ T X₀ t ω) -
            riccatiTanh c₂ T t * limitMeanTraj c₂ T x₀ t
        else 0)
      (fun t _ ↦ if t ≤ T then σ else 0)
      (fun t ω ↦ limitOptimalX hW c₁ c₂ σ x₀ T X₀ (min t T) ω) :=
  isBrownianItoProcess_horizon_stop hW hc
    (isBrownianItoProcess_limitOptimalX_unstopped hW hc c₁ c₂ σ x₀ T hX₀ hX₀₂) T

/-- **Exact fixed-point condition** for `limitOptimalX`:
if $\mathbb{E}[X_0] = x_0$, then $\mathbb{E}[X^*_t] = \bar{\mu}^\infty_t$ for every `t ≤ T`. -/
theorem integral_limitOptimalX_eq_limitMeanTraj
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (c₁ c₂ σ x₀ : ℝ) (T : ℝ≥0) {X₀ : Ω → ℝ} (hX₀₂ : MemLp X₀ 2 P)
    (hmean : ∫ ω, X₀ ω ∂P = x₀) {t : ℝ≥0} :
    ∫ ω, limitOptimalX hW c₁ c₂ σ x₀ T X₀ t ω ∂P = limitMeanTraj c₂ T x₀ t := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hbi : BrownianIntegrable ℱ P (fun s _ ↦ 1 / Real.cosh (Real.sqrt c₁ * (T - s))) := by
    refine brownianIntegrable_of_continuous_det ?_
    exact continuous_const.div (Real.continuous_cosh.comp
      (continuous_const.mul (continuous_const.sub NNReal.continuous_coe)))
      fun _ ↦ (Real.cosh_pos _).ne'
  have h1 : Integrable (fun _ : Ω ↦ limitMeanTraj c₂ T x₀ t) P := integrable_const _
  have h2 : Integrable (fun ω ↦
      (Real.cosh (Real.sqrt c₁ * (T - t)) / Real.cosh (Real.sqrt c₁ * T)) * (X₀ ω - x₀)) P :=
    ((hX₀₂.integrable one_le_two).sub (integrable_const x₀)).const_mul _
  have h3 : Integrable (fun ω ↦ σ * Real.cosh (Real.sqrt c₁ * (T - t)) *
      hW.itoIntegral (fun s _ ↦ 1 / Real.cosh (Real.sqrt c₁ * (T - s))) t ω) P :=
    ((hW.memLp_itoIntegral hc hbi t).integrable one_le_two).const_mul _
  have heq : (fun ω ↦ limitOptimalX hW c₁ c₂ σ x₀ T X₀ t ω) =
      fun ω ↦ (limitMeanTraj c₂ T x₀ t +
        (Real.cosh (Real.sqrt c₁ * (T - t)) / Real.cosh (Real.sqrt c₁ * T)) * (X₀ ω - x₀)) +
        σ * Real.cosh (Real.sqrt c₁ * (T - t)) *
          hW.itoIntegral (fun s _ ↦ 1 / Real.cosh (Real.sqrt c₁ * (T - s))) t ω := by
    ext ω; simp [limitOptimalX_apply]
  change ∫ ω, (fun ω' ↦ limitOptimalX hW c₁ c₂ σ x₀ T X₀ t ω') ω ∂P = _
  rw [heq,
    integral_add (f := fun ω ↦ limitMeanTraj c₂ T x₀ t +
        (Real.cosh (Real.sqrt c₁ * (T - t)) / Real.cosh (Real.sqrt c₁ * T)) * (X₀ ω - x₀))
      (g := fun ω ↦ σ * Real.cosh (Real.sqrt c₁ * (T - t)) *
        hW.itoIntegral (fun s _ ↦ 1 / Real.cosh (Real.sqrt c₁ * (T - s))) t ω)
      (h1.add h2) h3,
    integral_add h1 h2, integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_const_mul,
    integral_sub (hX₀₂.integrable one_le_two) (integrable_const x₀), hmean, integral_const,
    probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero, integral_const_mul,
    hW.integral_itoIntegral_eq_zero hc hbi t, mul_zero, add_zero, add_zero]

/-- **Backward SDE verification for `limitOptimalY`**:
on `[0, T]`, `limitOptimalY` is an `L²` Brownian Itô process solving
$dY^*_t = \bigl(c_1(\bar{\mu}^\infty_t - X^*_t) - c_2 \bar{\mu}^\infty_t\bigr) dt +
(\sigma \eta^\infty_t)\,dW_t$ with terminal condition `Y^*_T = 0`. -/
theorem isBrownianItoProcess_limitOptimalY
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (σ x₀ : ℝ) (T : ℝ≥0)
    {X₀ : Ω → ℝ} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀₂ : MemLp X₀ 2 P) :
    IsBrownianItoProcess hW (fun ω ↦ limitOptimalY hW c₁ c₂ σ x₀ T X₀ 0 ω)
      (fun t ω ↦
        if t ≤ T then
          c₁ * (limitMeanTraj c₂ T x₀ t - limitOptimalX hW c₁ c₂ σ x₀ T X₀ t ω) -
            c₂ * limitMeanTraj c₂ T x₀ t
        else 0)
      (fun t _ ↦ if t ≤ T then σ * riccatiTanh c₁ T t else 0)
      (fun t ω ↦ limitOptimalY hW c₁ c₂ σ x₀ T X₀ (min t T) ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let μbar : ℝ → ℝ := limitMeanTraj c₂ T x₀
  let η : ℝ → ℝ := riccatiTanh c₁ T
  let φ : ℝ → ℝ := riccatiTanh c₂ T
  let η' : ℝ → ℝ := fun t ↦ (η t) ^ 2 - c₁
  let φ' : ℝ → ℝ := fun t ↦ (φ t) ^ 2 - c₂
  have hη_d : ∀ t, HasDerivAt η (η' t) t := fun t ↦ hasDerivAt_riccatiTanh hc₁ T t
  have hφ_d : ∀ t, HasDerivAt φ (φ' t) t := fun t ↦ hasDerivAt_riccatiTanh hc₂ T t
  have hη'_cont : Continuous η' := ((continuous_riccatiTanh c₁ T).pow 2).sub continuous_const
  have hφ'_cont : Continuous φ' := ((continuous_riccatiTanh c₂ T).pow 2).sub continuous_const
  have hX_un := isBrownianItoProcess_limitOptimalX_unstopped hW hc c₁ c₂ σ x₀ T hX₀ hX₀₂
  have hX_pred : IsStronglyPredictable ℱ (limitOptimalX hW c₁ c₂ σ x₀ T X₀) := by
    have hinvCosh_bi : BrownianIntegrable ℱ P
        (fun (s : ℝ≥0) (_ : Ω) ↦ 1 / Real.cosh (Real.sqrt c₁ * (T - s))) := by
      refine brownianIntegrable_of_continuous_det ?_
      exact continuous_const.div (Real.continuous_cosh.comp
        (continuous_const.mul (continuous_const.sub NNReal.continuous_coe)))
        fun _ ↦ (Real.cosh_pos _).ne'
    have hX0_pred : IsStronglyPredictable ℱ (fun (_ : ℝ≥0) ω ↦ X₀ ω - x₀) :=
      ((locallyBrownianIntegrable_const_iff (P := P)).mpr
        (hX₀.sub stronglyMeasurable_const)).isStronglyPredictable
    have hcosh_nn : Continuous (fun s : ℝ≥0 ↦ Real.cosh (Real.sqrt c₁ * (T - s))) :=
      Real.continuous_cosh.comp (continuous_const.mul (continuous_const.sub NNReal.continuous_coe))
    have h1 : IsStronglyPredictable ℱ
        (fun (s : ℝ≥0) (_ : Ω) ↦ limitMeanTraj c₂ T x₀ s) :=
      StronglyAdapted.isStronglyPredictable_of_continuous
        (fun _ ↦ stronglyMeasurable_const)
        (fun _ ↦ (continuous_limitMeanTraj c₂ T x₀).comp NNReal.continuous_coe)
    have h2 : IsStronglyPredictable ℱ
        (fun (s : ℝ≥0) ω ↦
          (Real.cosh (Real.sqrt c₁ * (T - s)) / Real.cosh (Real.sqrt c₁ * T)) * (X₀ ω - x₀)) :=
      (StronglyAdapted.isStronglyPredictable_of_continuous
        (fun _ ↦ stronglyMeasurable_const)
        (fun _ ↦ hcosh_nn.div_const (Real.cosh (Real.sqrt c₁ * T)))).mul hX0_pred
    have h3 : IsStronglyPredictable ℱ
        (fun (s : ℝ≥0) ω ↦
          (σ * Real.cosh (Real.sqrt c₁ * (T - s))) *
            hW.itoIntegral (fun r _ ↦ 1 / Real.cosh (Real.sqrt c₁ * (T - r))) s ω) :=
      (StronglyAdapted.isStronglyPredictable_of_continuous
        (fun _ ↦ stronglyMeasurable_const)
        (fun _ ↦ (continuous_const (y := σ)).mul hcosh_nn)).mul
        (hW.isStronglyPredictable_itoIntegral hc hinvCosh_bi)
    have hsum_pred : IsStronglyPredictable ℱ
        (fun (s : ℝ≥0) ω ↦
          limitMeanTraj c₂ T x₀ s +
            (Real.cosh (Real.sqrt c₁ * (T - s)) / Real.cosh (Real.sqrt c₁ * T)) * (X₀ ω - x₀) +
            (σ * Real.cosh (Real.sqrt c₁ * (T - s))) *
              hW.itoIntegral (fun r _ ↦ 1 / Real.cosh (Real.sqrt c₁ * (T - r))) s ω) :=
      (h1.add h2).add h3
    convert hsum_pred using 1
    ext s ω
    simp only [limitOptimalX_apply]
  have hηX := isBrownianItoProcess_det_mul_continuous_drift_aux hW hc hη_d hη'_cont hX_un hX_pred
  let ψdet : ℝ → ℝ := fun t ↦ (φ t - η t) * μbar t
  let ψdet' : ℝ → ℝ := fun t ↦ (φ' t - η' t) * μbar t + (φ t - η t) * (-φ t * μbar t)
  have hψdet_d : ∀ t, HasDerivAt ψdet (ψdet' t) t := fun t ↦
    ((hφ_d t).sub (hη_d t)).mul (hasDerivAt_limitMeanTraj c₂ T x₀ t)
  have hψdet'_cont : Continuous ψdet' :=
    ((hφ'_cont.sub hη'_cont).mul (continuous_limitMeanTraj c₂ T x₀)).add
      (((continuous_riccatiTanh c₂ T).sub (continuous_riccatiTanh c₁ T)).mul
        (((continuous_riccatiTanh c₂ T).neg).mul (continuous_limitMeanTraj c₂ T x₀)))
  have hDet := isBrownianItoProcess_det_fn hW hc hψdet_d hψdet'_cont
  have hY_un := hηX.add hc hDet
  have hY_eq :
      ((fun (t : ℝ≥0) ω ↦ η t * limitOptimalX hW c₁ c₂ σ x₀ T X₀ t ω) + fun (t : ℝ≥0) _ ↦ ψdet t) =
      limitOptimalY hW c₁ c₂ σ x₀ T X₀ := by
    ext t ω; simp only [Pi.add_apply, ψdet, limitOptimalY_apply, η, φ, μbar]; ring
  have hY0_ae :
      ((fun ω ↦ η 0 * X₀ ω) + fun _ ↦ ψdet 0) =ᵐ[P]
      fun ω ↦ limitOptimalY hW c₁ c₂ σ x₀ T X₀ 0 ω := by
    have hinvCosh_bi : BrownianIntegrable ℱ P
        (fun (s : ℝ≥0) (_ : Ω) ↦ 1 / Real.cosh (Real.sqrt c₁ * (T - s))) := by
      refine brownianIntegrable_of_continuous_det ?_
      exact continuous_const.div (Real.continuous_cosh.comp
        (continuous_const.mul (continuous_const.sub NNReal.continuous_coe)))
        fun _ ↦ (Real.cosh_pos _).ne'
    filter_upwards [hW.itoIntegral_zero_ae_eq hc hinvCosh_bi] with ω hM0
    have hM0' : hW.itoIntegral (fun s _ ↦ 1 / Real.cosh (Real.sqrt c₁ * (T - s))) 0 ω = 0 := hM0
    simp only [Pi.add_apply, ψdet, limitOptimalY_apply, limitOptimalX_apply, η, φ, μbar,
      NNReal.coe_zero, sub_zero, div_self (Real.cosh_pos _).ne', one_mul, limitMeanTraj_zero,
      hM0', mul_zero, add_zero]
    ring
  have hY_sm : StronglyMeasurable[ℱ 0] (fun ω ↦ limitOptimalY hW c₁ c₂ σ x₀ T X₀ 0 ω) := by
    rw [show (fun ω ↦ limitOptimalY hW c₁ c₂ σ x₀ T X₀ 0 ω) =
        fun ω ↦ (-riccatiTanh c₁ T 0 * (x₀ - limitOptimalX hW c₁ c₂ σ x₀ T X₀ 0 ω) +
          riccatiTanh c₂ T 0 * x₀) by ext ω; simp [limitOptimalY_apply]]
    exact (stronglyMeasurable_const.mul
      (stronglyMeasurable_const.sub (hX_un.stronglyAdapted 0))).add stronglyMeasurable_const
  have hY_lp0 : MemLp (fun ω ↦ limitOptimalY hW c₁ c₂ σ x₀ T X₀ 0 ω) 2 P := by
    rw [show (fun ω ↦ limitOptimalY hW c₁ c₂ σ x₀ T X₀ 0 ω) =
        fun ω ↦ (-riccatiTanh c₁ T 0 * (x₀ - limitOptimalX hW c₁ c₂ σ x₀ T X₀ 0 ω) +
          riccatiTanh c₂ T 0 * x₀) by ext ω; simp [limitOptimalY_apply]]
    exact ((memLp_const x₀ |>.sub (hX_un.memLp hc 0)).const_mul _).add (memLp_const _)
  have hb_eq :
      ((fun (t : ℝ≥0) ω ↦ η' t * limitOptimalX hW c₁ c₂ σ x₀ T X₀ t ω +
        η t * (riccatiTanh c₁ T t *
          (limitMeanTraj c₂ T x₀ t - limitOptimalX hW c₁ c₂ σ x₀ T X₀ t ω) -
          riccatiTanh c₂ T t * limitMeanTraj c₂ T x₀ t)) + fun (t : ℝ≥0) _ ↦ ψdet' t) =
      (fun (t : ℝ≥0) ω ↦ c₁ * (limitMeanTraj c₂ T x₀ t - limitOptimalX hW c₁ c₂ σ x₀ T X₀ t ω) -
        c₂ * limitMeanTraj c₂ T x₀ t) := by
    ext t ω; simp only [Pi.add_apply, η', η, φ, μbar, ψdet']; ring
  have hσ_eq :
      ((fun (t : ℝ≥0) (_ : Ω) ↦ η t * σ) + (0 : ℝ≥0 → Ω → ℝ)) =
      fun (t : ℝ≥0) (_ : Ω) ↦ σ * riccatiTanh c₁ T t := by
    ext t ω; change η t * σ + 0 = σ * riccatiTanh c₁ T t; simp only [add_zero, η]; ring
  have hY_un_sde : IsBrownianItoProcess hW (fun ω ↦ limitOptimalY hW c₁ c₂ σ x₀ T X₀ 0 ω)
      (fun t ω ↦ c₁ * (limitMeanTraj c₂ T x₀ t - limitOptimalX hW c₁ c₂ σ x₀ T X₀ t ω) -
        c₂ * limitMeanTraj c₂ T x₀ t)
      (fun t _ ↦ σ * riccatiTanh c₁ T t)
      (limitOptimalY hW c₁ c₂ σ x₀ T X₀) := by
    have hb_bi : BrownianIntegrable ℱ P (fun t ω ↦
        c₁ * (limitMeanTraj c₂ T x₀ t - limitOptimalX hW c₁ c₂ σ x₀ T X₀ t ω) -
          c₂ * limitMeanTraj c₂ T x₀ t) := by
      rw [← hb_eq]; exact hY_un.brownianIntegrable_drift
    have hσ_bi : BrownianIntegrable ℱ P (fun t (_ : Ω) ↦ σ * riccatiTanh c₁ T t) := by
      rw [← hσ_eq]; exact hY_un.brownianIntegrable_diffusion
    rw [isBrownianItoProcess_iff]
    refine ⟨hY_sm, hY_lp0, hb_bi, hσ_bi, ?_, ?_, fun t ↦ ?_⟩
    · rw [← hY_eq]; exact hY_un.stronglyAdapted
    · rw [← hY_eq]; exact hY_un.ae_continuous
    · filter_upwards [hY_un.ae_eq_decomp t, hY0_ae] with ω hdec h0
      have hLHS_y : ((fun (t : ℝ≥0) ω' ↦ η t * limitOptimalX hW c₁ c₂ σ x₀ T X₀ t ω') +
          fun (t : ℝ≥0) (_ : Ω) ↦ ψdet t) t ω = limitOptimalY hW c₁ c₂ σ x₀ T X₀ t ω :=
        congrFun (congrFun hY_eq t) ω
      have hRHS_y : ((fun (t : ℝ≥0) ω' ↦ η t * limitOptimalX hW c₁ c₂ σ x₀ T X₀ t ω') +
          fun (t : ℝ≥0) (_ : Ω) ↦ ψdet t) 0 ω = limitOptimalY hW c₁ c₂ σ x₀ T X₀ 0 ω :=
        congrFun (congrFun hY_eq 0) ω
      rw [← hLHS_y, hdec, h0, ← hRHS_y, hb_eq, hσ_eq]
  exact isBrownianItoProcess_horizon_stop hW hc hY_un_sde T

/-- **Pontryagin optimality verification theorem for the limiting MFCG**:
for any nonnegative `c₁, c₂`, horizon `T`, initial state `X₀ ∈ L²(ℱ₀, P)` with `E[X₀] = x₀`,
and any admissible `L²` Brownian-integrable control `α` with state process
`IsBrownianItoProcess hW X₀ α (fun _ _ ↦ σ) X`, the closed-loop strategy `α^*` achieves at most
the cost of `(α, X)` against the fixed-point flow $\bar{\mu}^\infty$:
$$J(\alpha^*; \bar{\mu}^\infty) \le J(\alpha; \bar{\mu}^\infty).$$ -/
theorem limitOptimalControl_isLeast_cost
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (σ x₀ : ℝ) (T : ℝ≥0)
    {X₀ : Ω → ℝ} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀₂ : MemLp X₀ 2 P)
    (hmean : ∫ ω, X₀ ω ∂P = x₀)
    {α X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianItoProcess hW X₀ α (fun _ _ ↦ σ) X) :
    limitMFCGCost P c₁ c₂ T (fun t ↦ limitMeanTraj c₂ T x₀ t)
      (limitOptimalControl hW c₁ c₂ σ x₀ T X₀)
      (limitOptimalX hW c₁ c₂ σ x₀ T X₀) ≤
    limitMFCGCost P c₁ c₂ T (fun t ↦ limitMeanTraj c₂ T x₀ t) α X := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Xstar : ℝ≥0 → Ω → ℝ := fun t ω ↦ limitOptimalX hW c₁ c₂ σ x₀ T X₀ (min t T) ω
  let Ystar : ℝ≥0 → Ω → ℝ := fun t ω ↦ limitOptimalY hW c₁ c₂ σ x₀ T X₀ (min t T) ω
  let αstar : ℝ≥0 → Ω → ℝ := fun t ω ↦ limitOptimalControl hW c₁ c₂ σ x₀ T X₀ t ω
  let Xraw : ℝ≥0 → Ω → ℝ := limitOptimalX hW c₁ c₂ σ x₀ T X₀
  let μbar : ℝ≥0 → ℝ := fun t ↦ limitMeanTraj c₂ T x₀ t
  have hX_fwd := isBrownianItoProcess_limitOptimalX hW hc c₁ c₂ σ x₀ T hX₀ hX₀₂
  have hY_bwd := isBrownianItoProcess_limitOptimalY hW hc hc₁ hc₂ σ x₀ T hX₀ hX₀₂
  have hδX := hX.sub hc hX_fwd
  have hIBP := hY_bwd.integral_mul_eq hc hδX T
  have hLHS : ∫ ω, Ystar T ω * (X - Xstar) T ω ∂P = 0 := by
    simp [Ystar]
  have hInit : ∫ ω, limitOptimalY hW c₁ c₂ σ x₀ T X₀ 0 ω * (X₀ - X₀) ω ∂P = 0 := by simp
  rw [hLHS, hInit, zero_add] at hIBP
  have h_le_T_tm : ∀ᵐ t ∂(timeMeasure T), t ≤ T := by
    rw [timeMeasure_def]; exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hu ↦ hu.2
  have h_le_T : ∀ᵐ p ∂((timeMeasure T).prod P), p.1 ≤ T :=
    Measure.quasiMeasurePreserving_fst.ae h_le_T_tm
  have hμ_eq_ex : ∀ t ≤ T, μbar t = ∫ ω, Xstar t ω ∂P := fun t ht ↦ by
    simp only [Xstar, min_eq_left ht, μbar]
    exact (integral_limitOptimalX_eq_limitMeanTraj hW hc c₁ c₂ σ x₀ T hX₀₂ hmean).symm
  have hX_lp_prod : MemLp (Function.uncurry X) 2 ((timeMeasure T).prod P) :=
    memLp_uncurry_timeMeasure_of_ito hW hc hX T
  have hXstar_lp_prod : MemLp (Function.uncurry Xstar) 2 ((timeMeasure T).prod P) :=
    memLp_uncurry_timeMeasure_of_ito hW hc hX_fwd T
  have hYstar_lp_prod : MemLp (Function.uncurry Ystar) 2 ((timeMeasure T).prod P) :=
    memLp_uncurry_timeMeasure_of_ito hW hc hY_bwd T
  have hα_lp_prod : MemLp (Function.uncurry α) 2 ((timeMeasure T).prod P) :=
    hX.brownianIntegrable_drift.memLp_timeMeasure T
  have hαstar_lp_prod : MemLp (Function.uncurry αstar) 2 ((timeMeasure T).prod P) := by
    have heq : Function.uncurry αstar =ᵐ[(timeMeasure T).prod P]
        fun p ↦ -Ystar p.1 p.2 :=
      h_le_T.mono fun ⟨t, ω⟩ ht ↦ by
        change αstar t ω = -Ystar t ω
        simp only [αstar, Ystar, limitOptimalControl_apply, limitOptimalY_apply,
          limitOptimalX_apply, min_eq_left ht]
    exact hYstar_lp_prod.neg.ae_eq heq.symm
  have hμ_lp_prod : MemLp (fun p : ℝ≥0 × Ω ↦ μbar p.1) 2 ((timeMeasure T).prod P) :=
    (brownianIntegrable_of_continuous_det (ℱ := ℱ)
      ((continuous_limitMeanTraj c₂ T x₀).comp NNReal.continuous_coe)).memLp_timeMeasure T
  have hX_raw_eq : (fun p : ℝ≥0 × Ω ↦ (1 / 2) * (αstar p.1 p.2) ^ 2 +
        (c₁ / 2) * (μbar p.1 - Xraw p.1 p.2) ^ 2) =ᵐ[(timeMeasure T).prod P]
      (fun p ↦ (1 / 2) * (αstar p.1 p.2) ^ 2 + (c₁ / 2) * (μbar p.1 - Xstar p.1 p.2) ^ 2) :=
    h_le_T.mono fun ⟨t, ω⟩ ht ↦ by simp only [Xstar, Xraw, min_eq_left ht]
  have hX_ex_eq : (fun t ↦ (c₂ / 2) * (∫ ω, Xraw t ω ∂P) ^ 2) =ᵐ[timeMeasure T]
      (fun t ↦ (c₂ / 2) * (∫ ω, Xstar t ω ∂P) ^ 2) :=
    h_le_T_tm.mono fun t ht ↦ by simp only [Xstar, Xraw, min_eq_left ht]
  have hα_int_prod : Integrable (fun p : ℝ≥0 × Ω ↦
      (1 / 2) * (α p.1 p.2) ^ 2 + (c₁ / 2) * (μbar p.1 - X p.1 p.2) ^ 2)
      ((timeMeasure T).prod P) :=
    (hα_lp_prod.integrable_sq.const_mul (1 / 2)).add
      (((hμ_lp_prod.sub hX_lp_prod).integrable_sq).const_mul (c₁ / 2))
  have hαstar_int_prod : Integrable (fun p : ℝ≥0 × Ω ↦
      (1 / 2) * (αstar p.1 p.2) ^ 2 + (c₁ / 2) * (μbar p.1 - Xstar p.1 p.2) ^ 2)
      ((timeMeasure T).prod P) :=
    (hαstar_lp_prod.integrable_sq.const_mul (1 / 2)).add
      (((hμ_lp_prod.sub hXstar_lp_prod).integrable_sq).const_mul (c₁ / 2))
  have hEX_int : Integrable (fun t ↦ (c₂ / 2) * (∫ ω, X t ω ∂P) ^ 2) (timeMeasure T) := by
    have hMem_prod : MemLp (fun t ↦ ∫ ω, X t ω ∂P) 2 (timeMeasure T) := by
      have hint_m : AEStronglyMeasurable (fun t ↦ ∫ ω, X t ω ∂P) (timeMeasure T) :=
        (hX_lp_prod.integrable one_le_two).integral_prod_left.aestronglyMeasurable
      have hsq_le : ∀ᵐ t ∂(timeMeasure T), (∫ ω, X t ω ∂P) ^ 2 ≤ ∫ ω, (X t ω) ^ 2 ∂P := by
        have hlp_t : ∀ᵐ t ∂(timeMeasure T), MemLp (X t) 2 P :=
          hX_lp_prod.ae_memLp_prod_right
        refine hlp_t.mono fun t ht ↦ ?_
        have h1 := ht.integrable one_le_two
        have h2 := ht.integrable_sq
        set m := ∫ ω, X t ω ∂P
        have hnonneg_sq : 0 ≤ ∫ ω, (X t ω - m) ^ 2 ∂P :=
          integral_nonneg fun _ ↦ sq_nonneg _
        have hexp : ∫ ω, (X t ω - m) ^ 2 ∂P = (∫ ω, (X t ω) ^ 2 ∂P) - m ^ 2 := by
          have heq : (fun ω ↦ (X t ω - m) ^ 2) =
              fun ω ↦ (X t ω) ^ 2 - (2 * m * X t ω - m ^ 2) := by ext ω; ring
          rw [heq,
            integral_sub (f := fun ω ↦ X t ω ^ 2) (g := fun ω ↦ 2 * m * X t ω - m ^ 2)
              h2 ((h1.const_mul (2 * m)).sub (integrable_const (m ^ 2))),
            integral_sub (f := fun ω ↦ 2 * m * X t ω) (g := fun _ ↦ m ^ 2)
              (h1.const_mul (2 * m)) (integrable_const (m ^ 2)),
            integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
          ring
        linarith
      have hRHS_int : Integrable (fun t ↦ ∫ ω, (X t ω) ^ 2 ∂P) (timeMeasure T) :=
        hX_lp_prod.integrable_sq.integral_prod_left
      refine (memLp_two_iff_integrable_sq hint_m).mpr ?_
      exact hRHS_int.mono' (hint_m.pow 2) (hsq_le.mono fun t ht ↦ by
        rwa [Real.norm_of_nonneg (sq_nonneg _)])
    exact hMem_prod.integrable_sq.const_mul (c₂ / 2)
  have hEXstar_int : Integrable (fun t ↦ (c₂ / 2) * (∫ ω, Xstar t ω ∂P) ^ 2) (timeMeasure T) := by
    have hcongr : (fun t ↦ (c₂ / 2) * (∫ ω, Xstar t ω ∂P) ^ 2) =ᵐ[timeMeasure T]
        fun t ↦ (c₂ / 2) * (μbar t) ^ 2 :=
      h_le_T_tm.mono fun t ht ↦ by dsimp only; rw [← hμ_eq_ex t ht]
    have hμ_tm : MemLp μbar 2 (timeMeasure T) := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Set.Icc (0 : ℝ≥0) T)
        ((continuous_limitMeanTraj c₂ T x₀).comp NNReal.continuous_coe).continuousOn
      refine MemLp.of_bound ((continuous_limitMeanTraj c₂ T x₀).comp
        NNReal.continuous_coe).aestronglyMeasurable (max C 0) ?_
      filter_upwards [h_le_T_tm] with t ht
      rw [Real.norm_eq_abs]
      exact (by simpa [Real.norm_eq_abs, μbar] using hC t ⟨zero_le, ht⟩ : |μbar t| ≤ C).trans
        (le_max_left _ _)
    exact (hμ_tm.integrable_sq.const_mul (c₂ / 2)).congr hcongr.symm
  have hIBP_lhs : ∫ p, (Ystar p.1 p.2 * (α p.1 p.2 - αstar p.1 p.2) +
      (c₁ * (μbar p.1 - Xstar p.1 p.2) - c₂ * μbar p.1) * (X p.1 p.2 - Xstar p.1 p.2))
      ∂((timeMeasure T).prod P) = 0 := by
    have hprod_ae :
        (fun p : ℝ≥0 × Ω ↦ Ystar p.1 p.2 * (α - (fun t ω ↦
            if t ≤ T then
              riccatiTanh c₁ T t * (μbar t - Xraw t ω) - riccatiTanh c₂ T t * μbar t
            else 0)) p.1 p.2 +
          ((fun t ω ↦
            if t ≤ T then c₁ * (μbar t - Xraw t ω) - c₂ * μbar t else 0) p.1 p.2) *
            (X - Xstar) p.1 p.2 +
          ((fun t (_ : Ω) ↦ if t ≤ T then σ * riccatiTanh c₁ T t else 0) p.1 p.2) *
            ((fun (_ : ℝ≥0) (_ : Ω) ↦ σ) -
              (fun (t : ℝ≥0) (_ : Ω) ↦ if t ≤ T then σ else 0)) p.1 p.2) =ᵐ[
          (timeMeasure T).prod P]
        (fun p : ℝ≥0 × Ω ↦ Ystar p.1 p.2 * (α p.1 p.2 - αstar p.1 p.2) +
          (c₁ * (μbar p.1 - Xstar p.1 p.2) - c₂ * μbar p.1) * (X p.1 p.2 - Xstar p.1 p.2)) := by
      filter_upwards [h_le_T] with ⟨t, ω⟩ ht
      simp only [Pi.sub_apply]
      have hαst : αstar t ω =
          riccatiTanh c₁ T t * (μbar t - Xraw t ω) - riccatiTanh c₂ T t * μbar t := by
        simp [αstar, limitOptimalControl_apply, limitOptimalY_apply, μbar, Xraw]; ring
      have hXst : Xstar t ω = Xraw t ω := by simp only [Xstar, Xraw, min_eq_left ht]
      rw [ite_eq_left ht, ite_eq_left ht, ite_eq_left ht, ite_eq_left ht, ← hαst, hXst,
        sub_self, mul_zero, add_zero]
    rw [← integral_congr_ae hprod_ae]
    exact hIBP.symm
  have hDiff_eq :
      limitMFCGCost P c₁ c₂ T μbar α X -
        limitMFCGCost P c₁ c₂ T μbar αstar Xraw =
      (∫ p, (1 / 2) * (α p.1 p.2 - αstar p.1 p.2) ^ 2 +
          (c₁ / 2) * (X p.1 p.2 - Xstar p.1 p.2) ^ 2 ∂((timeMeasure T).prod P)) +
        ∫ t, (c₂ / 2) * (∫ ω, (X t ω - Xstar t ω) ∂P) ^ 2 ∂(timeMeasure T) := by
    have hcost_star : limitMFCGCost P c₁ c₂ T μbar αstar Xraw =
        (∫ p, (1 / 2) * (αstar p.1 p.2) ^ 2 + (c₁ / 2) * (μbar p.1 - Xstar p.1 p.2) ^ 2
          ∂((timeMeasure T).prod P)) +
          ∫ t, (c₂ / 2) * (∫ ω, Xstar t ω ∂P) ^ 2 ∂(timeMeasure T) := by
      simp only [limitMFCGCost_apply]
      rw [integral_congr_ae hX_raw_eq, integral_congr_ae hX_ex_eq]
    rw [limitMFCGCost_apply, hcost_star]
    have hlin_c2 : ∫ t, c₂ * μbar t * (∫ ω, (X t ω - Xstar t ω) ∂P) ∂(timeMeasure T) =
        ∫ p, c₂ * μbar p.1 * (X p.1 p.2 - Xstar p.1 p.2) ∂((timeMeasure T).prod P) := by
      have hInt_p : Integrable (fun p : ℝ≥0 × Ω ↦ c₂ * μbar p.1 * (X p.1 p.2 - Xstar p.1 p.2))
          ((timeMeasure T).prod P) :=
        ((hμ_lp_prod.const_mul c₂).integrable_mul (hX_lp_prod.sub hXstar_lp_prod))
      rw [integral_prod _ hInt_p]
      simp_rw [← integral_const_mul]
    have hquad_prod :
        (∫ p, (1 / 2) * (α p.1 p.2) ^ 2 + (c₁ / 2) * (μbar p.1 - X p.1 p.2) ^ 2
          ∂((timeMeasure T).prod P)) -
        (∫ p, (1 / 2) * (αstar p.1 p.2) ^ 2 + (c₁ / 2) * (μbar p.1 - Xstar p.1 p.2) ^ 2
          ∂((timeMeasure T).prod P)) =
        (∫ p, (1 / 2) * (α p.1 p.2 - αstar p.1 p.2) ^ 2 +
            (c₁ / 2) * (X p.1 p.2 - Xstar p.1 p.2) ^ 2 ∂((timeMeasure T).prod P)) +
          ∫ p, (αstar p.1 p.2 * (α p.1 p.2 - αstar p.1 p.2) -
            c₁ * (μbar p.1 - Xstar p.1 p.2) * (X p.1 p.2 - Xstar p.1 p.2))
            ∂((timeMeasure T).prod P) := by
      have hq_int : Integrable (fun p : ℝ≥0 × Ω ↦
          (1 / 2) * (α p.1 p.2 - αstar p.1 p.2) ^ 2 +
            (c₁ / 2) * (X p.1 p.2 - Xstar p.1 p.2) ^ 2) ((timeMeasure T).prod P) :=
        ((hα_lp_prod.sub hαstar_lp_prod).integrable_sq.const_mul (1 / 2)).add
          (((hX_lp_prod.sub hXstar_lp_prod).integrable_sq).const_mul (c₁ / 2))
      have hl_int : Integrable (fun p : ℝ≥0 × Ω ↦
          αstar p.1 p.2 * (α p.1 p.2 - αstar p.1 p.2) -
            c₁ * (μbar p.1 - Xstar p.1 p.2) * (X p.1 p.2 - Xstar p.1 p.2))
          ((timeMeasure T).prod P) :=
        (hαstar_lp_prod.integrable_mul (hα_lp_prod.sub hαstar_lp_prod)).sub
          (((hμ_lp_prod.sub hXstar_lp_prod).const_mul c₁).integrable_mul
            (hX_lp_prod.sub hXstar_lp_prod))
      rw [← integral_sub hα_int_prod hαstar_int_prod, ← integral_add hq_int hl_int]
      refine integral_congr_ae (.of_forall fun p ↦ by ring)
    have hquad_c2 :
        (∫ t, (c₂ / 2) * (∫ ω, X t ω ∂P) ^ 2 ∂(timeMeasure T)) -
        (∫ t, (c₂ / 2) * (∫ ω, Xstar t ω ∂P) ^ 2 ∂(timeMeasure T)) =
        (∫ t, (c₂ / 2) * (∫ ω, (X t ω - Xstar t ω) ∂P) ^ 2 ∂(timeMeasure T)) +
          ∫ t, c₂ * μbar t * (∫ ω, (X t ω - Xstar t ω) ∂P) ∂(timeMeasure T) := by
      have hq_c2 : Integrable (fun t ↦ (c₂ / 2) * (∫ ω, (X t ω - Xstar t ω) ∂P) ^ 2)
          (timeMeasure T) := by
        have hMem_prod : MemLp (fun t ↦ ∫ ω, (X t ω - Xstar t ω) ∂P) 2 (timeMeasure T) := by
          have hd_lp := hX_lp_prod.sub hXstar_lp_prod
          have hint_m : AEStronglyMeasurable (fun t ↦ ∫ ω, (X t ω - Xstar t ω) ∂P)
              (timeMeasure T) :=
            (hd_lp.integrable one_le_two).integral_prod_left.aestronglyMeasurable
          have hsq_le : ∀ᵐ t ∂(timeMeasure T),
              (∫ ω, (X t ω - Xstar t ω) ∂P) ^ 2 ≤ ∫ ω, (X t ω - Xstar t ω) ^ 2 ∂P := by
            refine hd_lp.ae_memLp_prod_right.mono fun t ht ↦ ?_
            have h1 := ht.integrable one_le_two
            have h2 := ht.integrable_sq
            dsimp only [Function.uncurry_apply_pair, Pi.sub_apply] at h1 h2
            set m := ∫ ω, (X t ω - Xstar t ω) ∂P
            have hnonneg_sq : 0 ≤ ∫ ω, ((X t ω - Xstar t ω) - m) ^ 2 ∂P :=
              integral_nonneg fun _ ↦ sq_nonneg _
            have hexp : ∫ ω, ((X t ω - Xstar t ω) - m) ^ 2 ∂P =
                (∫ ω, (X t ω - Xstar t ω) ^ 2 ∂P) - m ^ 2 := by
              have heq : (fun ω ↦ ((X t ω - Xstar t ω) - m) ^ 2) =
                  fun ω ↦ (X t ω - Xstar t ω) ^ 2 -
                    (2 * m * (X t ω - Xstar t ω) - m ^ 2) := by ext ω; ring
              rw [heq,
                integral_sub (f := fun ω ↦ (X t ω - Xstar t ω) ^ 2)
                  (g := fun ω ↦ 2 * m * (X t ω - Xstar t ω) - m ^ 2)
                  h2 ((h1.const_mul (2 * m)).sub (integrable_const (m ^ 2))),
                integral_sub (f := fun ω ↦ 2 * m * (X t ω - Xstar t ω)) (g := fun _ ↦ m ^ 2)
                  (h1.const_mul (2 * m)) (integrable_const (m ^ 2)),
                integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
              ring
            linarith
          refine (memLp_two_iff_integrable_sq hint_m).mpr ?_
          exact (hd_lp.integrable_sq.integral_prod_left).mono' (hint_m.pow 2)
            (hsq_le.mono fun t ht ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
        exact hMem_prod.integrable_sq.const_mul (c₂ / 2)
      have hl_c2 : Integrable (fun t ↦ c₂ * μbar t * (∫ ω, (X t ω - Xstar t ω) ∂P))
          (timeMeasure T) := by
        have hInt_p : Integrable (fun p : ℝ≥0 × Ω ↦ c₂ * μbar p.1 * (X p.1 p.2 - Xstar p.1 p.2))
            ((timeMeasure T).prod P) :=
          ((hμ_lp_prod.const_mul c₂).integrable_mul (hX_lp_prod.sub hXstar_lp_prod))
        have heq : (fun t ↦ c₂ * μbar t * (∫ ω, (X t ω - Xstar t ω) ∂P)) =ᵐ[timeMeasure T]
            fun t ↦ ∫ ω, c₂ * μbar t * (X t ω - Xstar t ω) ∂P :=
          (hX_lp_prod.sub hXstar_lp_prod).ae_memLp_prod_right.mono fun t ht ↦
            (integral_const_mul _ _).symm
        exact hInt_p.integral_prod_left.congr heq.symm
      rw [← integral_sub hEX_int hEXstar_int, ← integral_add hq_c2 hl_c2]
      refine integral_congr_ae ?_
      filter_upwards [h_le_T_tm, hX_lp_prod.ae_memLp_prod_right, hXstar_lp_prod.ae_memLp_prod_right]
        with t ht hXt hXst
      have hd_eq : ∫ ω, (X t ω - Xstar t ω) ∂P = (∫ ω, X t ω ∂P) - ∫ ω, Xstar t ω ∂P :=
        integral_sub (hXt.integrable one_le_two) (hXst.integrable one_le_two)
      rw [hd_eq, ← hμ_eq_ex t ht]
      ring
    have hlin_sum :
        (∫ p, (αstar p.1 p.2 * (α p.1 p.2 - αstar p.1 p.2) -
            c₁ * (μbar p.1 - Xstar p.1 p.2) * (X p.1 p.2 - Xstar p.1 p.2))
            ∂((timeMeasure T).prod P)) +
          ∫ p, c₂ * μbar p.1 * (X p.1 p.2 - Xstar p.1 p.2) ∂((timeMeasure T).prod P) = 0 := by
      have hl_int1 : Integrable (fun p : ℝ≥0 × Ω ↦
          αstar p.1 p.2 * (α p.1 p.2 - αstar p.1 p.2) -
            c₁ * (μbar p.1 - Xstar p.1 p.2) * (X p.1 p.2 - Xstar p.1 p.2))
          ((timeMeasure T).prod P) :=
        (hαstar_lp_prod.integrable_mul (hα_lp_prod.sub hαstar_lp_prod)).sub
          (((hμ_lp_prod.sub hXstar_lp_prod).const_mul c₁).integrable_mul
            (hX_lp_prod.sub hXstar_lp_prod))
      have hl_int2 : Integrable (fun p : ℝ≥0 × Ω ↦ c₂ * μbar p.1 * (X p.1 p.2 - Xstar p.1 p.2))
          ((timeMeasure T).prod P) :=
        ((hμ_lp_prod.const_mul c₂).integrable_mul (hX_lp_prod.sub hXstar_lp_prod))
      rw [← integral_add hl_int1 hl_int2]
      have hae0 : (fun p : ℝ≥0 × Ω ↦
          (αstar p.1 p.2 * (α p.1 p.2 - αstar p.1 p.2) -
            c₁ * (μbar p.1 - Xstar p.1 p.2) * (X p.1 p.2 - Xstar p.1 p.2)) +
          c₂ * μbar p.1 * (X p.1 p.2 - Xstar p.1 p.2)) =ᵐ[(timeMeasure T).prod P]
          fun p ↦ -(Ystar p.1 p.2 * (α p.1 p.2 - αstar p.1 p.2) +
            (c₁ * (μbar p.1 - Xstar p.1 p.2) - c₂ * μbar p.1) * (X p.1 p.2 - Xstar p.1 p.2)) :=
        h_le_T.mono fun ⟨t, ω⟩ ht ↦ by
          dsimp only
          have hαy : αstar t ω = -Ystar t ω := by
            simp only [αstar, Ystar, limitOptimalControl_apply, limitOptimalY_apply,
              limitOptimalX_apply, min_eq_left ht]
          rw [hαy]; ring
      rw [integral_congr_ae hae0, integral_neg, hIBP_lhs, neg_zero]
    linarith [hquad_prod, hquad_c2, hlin_c2, hlin_sum]
  have hnonneg : 0 ≤ (∫ p, (1 / 2) * (α p.1 p.2 - αstar p.1 p.2) ^ 2 +
      (c₁ / 2) * (X p.1 p.2 - Xstar p.1 p.2) ^ 2 ∂((timeMeasure T).prod P)) +
      ∫ t, (c₂ / 2) * (∫ ω, (X t ω - Xstar t ω) ∂P) ^ 2 ∂(timeMeasure T) := by
    refine add_nonneg (integral_nonneg fun _ ↦ ?_) (integral_nonneg fun _ ↦ ?_)
    · exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (mul_nonneg (div_nonneg hc₁ (by norm_num)) (sq_nonneg _))
    · exact mul_nonneg (div_nonneg hc₂ (by norm_num)) (sq_nonneg _)
  linarith [hDiff_eq, hnonneg]

/-- **Concrete non-degenerate intended-domain witness** for Appendix A.2 (`c₁ = 1`, `c₂ = 1`,
`σ = 1/2`, `x₀ = 1`, `T = 1`) on a nontrivial filtered Brownian motion: all hypotheses of
`isBrownianItoProcess_limitOptimalX`, `integral_limitOptimalX_eq_limitMeanTraj`,
`isBrownianItoProcess_limitOptimalY`, and `limitOptimalControl_isLeast_cost` are jointly
satisfied, `0 < limitMeanTraj 1 1 1 0`, and the closed-loop optimal control `limitOptimalControl`
achieves cost at most that of the zero-control Brownian Itô process `X`. -/
theorem limitMFCG_nondegenerate_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (W : ℝ≥0 → Ω → ℝ) (hW : IsFilteredPreBrownianReal ℱ W P)
      (X₀ : Ω → ℝ) (α X : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧
      0 < limitMeanTraj 1 1 1 0 ∧
      IsBrownianItoProcess hW X₀
        (fun t ω ↦
          if t ≤ (1 : ℝ≥0) then
            riccatiTanh 1 1 t *
                (limitMeanTraj 1 1 1 t - limitOptimalX hW 1 1 (1 / 2) 1 1 X₀ t ω) -
              riccatiTanh 1 1 t * limitMeanTraj 1 1 1 t
          else 0)
        (fun t _ ↦ if t ≤ (1 : ℝ≥0) then (1 / 2 : ℝ) else 0)
        (fun t ω ↦ limitOptimalX hW 1 1 (1 / 2) 1 1 X₀ (min t 1) ω) ∧
      (∀ t : ℝ≥0,
        ∫ ω, limitOptimalX hW 1 1 (1 / 2) 1 1 X₀ t ω ∂P = limitMeanTraj 1 1 1 t) ∧
      IsBrownianItoProcess hW (fun ω ↦ limitOptimalY hW 1 1 (1 / 2) 1 1 X₀ 0 ω)
        (fun t ω ↦
          if t ≤ (1 : ℝ≥0) then
            1 * (limitMeanTraj 1 1 1 t - limitOptimalX hW 1 1 (1 / 2) 1 1 X₀ t ω) -
              1 * limitMeanTraj 1 1 1 t
          else 0)
        (fun t _ ↦ if t ≤ (1 : ℝ≥0) then (1 / 2 : ℝ) * riccatiTanh 1 1 t else 0)
        (fun t ω ↦ limitOptimalY hW 1 1 (1 / 2) 1 1 X₀ (min t 1) ω) ∧
      IsBrownianItoProcess hW X₀ α (fun _ _ ↦ 1 / 2) X ∧
      limitMFCGCost P 1 1 1 (fun t ↦ limitMeanTraj 1 1 1 t)
        (limitOptimalControl hW 1 1 (1 / 2) 1 1 X₀)
        (limitOptimalX hW 1 1 (1 / 2) 1 1 X₀) ≤
      limitMFCGCost P 1 1 1 (fun t ↦ limitMeanTraj 1 1 1 t) α X := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, W, hW, _, hnt, hcW, _, _⟩ := exists_nontrivial_isBrownianItoProcess
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := .of_forall hcW
  let X₀ : Ω → ℝ := fun _ ↦ 1
  have hX₀ : StronglyMeasurable[ℱ 0] X₀ := stronglyMeasurable_const
  have hX₀₂ : MemLp X₀ 2 P := memLp_const 1
  have hmean : ∫ ω, X₀ ω ∂P = 1 := by simp [X₀]
  have h0 : BrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩
  have hσ : BrownianIntegrable ℱ P (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 / 2 : ℝ)) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const (1 / 2)⟩
  let X : ℝ≥0 → Ω → ℝ := hW.itoProcess X₀ 0 (fun _ _ ↦ 1 / 2)
  have hX : IsBrownianItoProcess hW X₀ 0 (fun _ _ ↦ 1 / 2) X :=
    hW.isBrownianItoProcess_itoProcess hc hX₀ hX₀₂ h0 hσ
  have hmean0 : 0 < limitMeanTraj 1 1 1 0 := by
    rw [limitMeanTraj_zero]
    norm_num
  exact ⟨Ω, mΩ, P, hP, ℱ, W, hW, X₀, 0, X, hnt, hmean0,
    isBrownianItoProcess_limitOptimalX hW hc 1 1 (1 / 2) 1 1 hX₀ hX₀₂,
    fun t ↦ integral_limitOptimalX_eq_limitMeanTraj hW hc 1 1 (1 / 2) 1 1 hX₀₂ hmean,
    isBrownianItoProcess_limitOptimalY hW hc zero_le_one zero_le_one (1 / 2) 1 1 hX₀ hX₀₂,
    hX,
    limitOptimalControl_isLeast_cost hW hc zero_le_one zero_le_one (1 / 2) 1 1 hX₀ hX₀₂ hmean hX⟩

end LimitingFBSDE

end Papers.arxiv_2205_02330

end
end
