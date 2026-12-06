/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongyu Wang, Peng Yi, Jie Chen, "An Optimal
   Distributed Algorithm with Operator Extrapolation for Stochastic Aggregative Games",
   arXiv:2205.07003, https://arxiv.org/abs/2205.07003. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07003.Consensus
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Stochastic Gradient Oracle, Filtration Adaptation, and Noise Moment Bounds

Expected-cost stochastic sample representation (Eq. (1)), Assumption 4 sample gradient oracle
conditions, and derived martingale-difference moment, orthogonality, and consensus-error
integrability bounds (Eq. (12)) for `arXiv:2205.07003v1`.

## Main declarations

- Stochastic sample oracle & derived moment bounds: `sampleLocalGrad`, `sampleLocalGrad_def`,
  `IsStochasticSampleGame`, `StochasticAlgModel`, `StochasticAlgModel.memLp_gradNoise`,
  `StochasticAlgModel.memLp_gradNoise_coord`, `StochasticAlgModel.noise_condExp_zero`,
  `StochasticAlgModel.condExp_gradNoise_coord_sq_le`,
  `StochasticAlgModel.condExp_gradNoise_sq_le`, `StochasticAlgModel.noise_var_le`,
  `StochasticAlgModel.integrable_gradNoise`, `StochasticAlgModel.integrable_gradNoise_sq`,
  `StochasticAlgModel.integral_gradNoise_sq_le`,
  `StochasticAlgModel.integral_norm_gradNoise_le`, `StochasticAlgModel.aestronglyMeasurable_x`,
  `StochasticAlgModel.aestronglyMeasurable_vHat`,
  `StochasticAlgModel.integral_inner_gradNoise_eq_zero`, `integrable_consensusError`.

## Source correspondence

- `Automatica_OE_AggregativeGame_0301.tex` (`arXiv:2205.07003v1`):
  - Section 2.1 & Section 2.2 (`Automatica_OE_AggregativeGame_0301.tex:294-298,394-400`, Eq. (1),
    Assumption 4): `sampleLocalGrad`, `IsStochasticSampleGame`.
  - Section 3.1 (`Automatica_OE_AggregativeGame_0301.tex:434-471`, Eqs. (11)--(12)):
    `StochasticAlgModel`, `StochasticAlgModel.memLp_gradNoise`,
    `StochasticAlgModel.noise_condExp_zero`, `StochasticAlgModel.condExp_gradNoise_coord_sq_le`,
    `StochasticAlgModel.condExp_gradNoise_sq_le`, `StochasticAlgModel.noise_var_le`,
    `StochasticAlgModel.integral_gradNoise_sq_le`, `StochasticAlgModel.integral_norm_gradNoise_le`,
    `StochasticAlgModel.integral_inner_gradNoise_eq_zero`.
-/

public section

open Filter Set MeasureTheory
open scoped InnerProductSpace Topology ENNReal

namespace Papers.arxiv_2205_07003

/-! ### 1. Stochastic Gradient Oracle and Filtration Moment Bounds -/

section StochasticOracle

/-- Sampled local aggregative operator
$q_i(x_i, z; \xi_i) = (\nabla_{x_i} \psi_i(\cdot, \sigma; \xi_i) +
\nabla_\sigma \psi_i(x_i, \cdot; \xi_i))\big|_{\sigma = z}$
(Assumption 4(b), `Automatica_OE_AggregativeGame_0301.tex:397`). -/
noncomputable def sampleLocalGrad {m d : ℕ}
    (ψ : StrategySpace m → StrategySpace m → EuclideanSpace ℝ (Fin d) → ℝ)
    (xi z : StrategySpace m) (ξ : EuclideanSpace ℝ (Fin d)) : StrategySpace m :=
  localAggOperator (fun u σ ↦ ψ u σ ξ) xi z

theorem sampleLocalGrad_def {m d : ℕ}
    (ψ : StrategySpace m → StrategySpace m → EuclideanSpace ℝ (Fin d) → ℝ)
    (xi z : StrategySpace m) (ξ : EuclideanSpace ℝ (Fin d)) :
    sampleLocalGrad ψ xi z ξ = localAggOperator (fun u σ ↦ ψ u σ ξ) xi z := by
  unfold sampleLocalGrad; rfl

/-- Stochastic sample-cost representation (Eq. (1),
`Automatica_OE_AggregativeGame_0301.tex:294-298`) and unbiased bounded-variance sample gradient
oracle conditions (Assumption 4, `Automatica_OE_AggregativeGame_0301.tex:394-400`). -/
structure IsStochasticSampleGame {N m : ℕ} (X : Fin N → Set (StrategySpace m))
    (f : Fin N → StrategySpace m → StrategySpace m → ℝ)
    (d : Fin N → ℕ)
    (ψ : ∀ i : Fin N, StrategySpace m → StrategySpace m → EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (law : ∀ i : Fin N, Measure (EuclideanSpace ℝ (Fin (d i))))
    (ν : Fin N → ℝ) : Prop where
  /-- Each sample distribution $\mathbb{P}_i$ is a probability measure. -/
  law_prob : ∀ i, IsProbabilityMeasure (law i)
  /-- Each coordinate variance bound parameter satisfies $\nu_i > 0$. -/
  nu_pos : ∀ i, 0 < ν i
  /-- Joint measurability of $(x_i, \sigma, \xi_i) \mapsto \psi_i(x_i, \sigma; \xi_i)$. -/
  psi_measurable : ∀ i,
    Measurable (fun q : (StrategySpace m × StrategySpace m) × EuclideanSpace ℝ (Fin (d i)) ↦
      ψ i q.1.1 q.1.2 q.2)
  /-- Differentiability of $u \mapsto \psi_i(u, \sigma; \xi_i)$ at every $x_i \in X_i$. -/
  psi_diff_x : ∀ i, ∀ xi ∈ X i, ∀ σ : StrategySpace m, ∀ ξ : EuclideanSpace ℝ (Fin (d i)),
    DifferentiableAt ℝ (fun u ↦ ψ i u σ ξ) xi
  /-- Differentiability of $s \mapsto \psi_i(x_i, s; \xi_i)$ at every $\sigma \in \mathbb{R}^m$.
  -/
  psi_diff_sigma : ∀ i, ∀ xi ∈ X i, ∀ σ : StrategySpace m, ∀ ξ : EuclideanSpace ℝ (Fin (d i)),
    DifferentiableAt ℝ (fun s ↦ ψ i xi s ξ) σ
  /-- Expected-cost representation
  $f_i(x_i, \sigma) = \mathbb{E}_{\xi_i}[\psi_i(x_i, \sigma; \xi_i)]$ on $X_i \times \mathbb{R}^m$
  (Eq. (1)). -/
  cost_eq_integral : ∀ i, ∀ xi ∈ X i, ∀ σ : StrategySpace m,
    f i xi σ = ∫ ξ, ψ i xi σ ξ ∂(law i)
  /-- Square-integrability of $q_i(x_i, z; \cdot)$ with respect to $\mathbb{P}_i$. -/
  sampleGrad_memLp : ∀ i, ∀ xi ∈ X i, ∀ z : StrategySpace m,
    MemLp (fun ξ ↦ sampleLocalGrad (ψ i) xi z ξ) 2 (law i)
  /-- Unbiasedness $\mathbb{E}_{\xi_i}[q_i(x_i, z; \xi_i)] = F_i(x_i, z)$ for all $x_i \in X_i$
  and $z \in \mathbb{R}^m$. -/
  sampleGrad_unbiased : ∀ i, ∀ xi ∈ X i, ∀ z : StrategySpace m,
    ∫ ξ, sampleLocalGrad (ψ i) xi z ξ ∂(law i) = localAggOperator (f i) xi z
  /-- Conditional variance bound $\mathbb{E}_{\xi_i}[\|q_i(x_i, z; \xi_i) - F_i(x_i, z)\|^2]
  \le \nu_i^2$. -/
  sampleGrad_var_le : ∀ i, ∀ xi ∈ X i, ∀ z : StrategySpace m,
    ∫ ξ, ‖sampleLocalGrad (ψ i) xi z ξ - localAggOperator (f i) xi z‖ ^ 2 ∂(law i) ≤ (ν i) ^ 2

/-- Filtration-adapted stochastic realization of Algorithm 1
(`Automatica_OE_AggregativeGame_0301.tex:434-463`) driven by random samples
$\xi_{i,k} \sim \mathbb{P}_i$ independent of $\mathcal{F}_k$. -/
structure StochasticAlgModel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    {N m : ℕ} (X : Fin N → Set (StrategySpace m))
    (f : Fin N → StrategySpace m → StrategySpace m → ℝ) (h : StrategySpace m → ℝ)
    (W : ℕ → Matrix (Fin N) (Fin N) ℝ) (α lam : ℕ → ℝ)
    (d : Fin N → ℕ)
    (ψ : ∀ i : Fin N, StrategySpace m → StrategySpace m → EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (law : ∀ i : Fin N, Measure (EuclideanSpace ℝ (Fin (d i))))
    (ξ : ℕ → ∀ i : Fin N, Ω → EuclideanSpace ℝ (Fin (d i)))
    (qSample : ℕ → Ω → Fin N → StrategySpace m) (x : ℕ → Ω → JointStrategy N m)
    (v vHat : ℕ → Ω → Fin N → StrategySpace m) (ν : Fin N → ℝ) : Prop where
  /-- Expected-cost representation (Eq. (1)) and Assumption 4 sample gradient oracle conditions. -/
  sample_game : IsStochasticSampleGame X f d ψ law ν
  /-- Samplewise Algorithm 1 trajectory condition. -/
  traj : ∀ ω, AlgTrajectory X h W α lam (fun k i ↦ qSample k ω i) (fun k ↦ x k ω)
    (fun k i ↦ v k ω i) (fun k i ↦ vHat k ω i)
  /-- Each random sample $\xi_{i,k}$ ($k \ge 1$) is measurable on $\Omega$. -/
  xi_measurable : ∀ k ≥ 1, ∀ i, Measurable (ξ k i)
  /-- Each random sample $\xi_{i,k}$ ($k \ge 1$) has distribution $\mathbb{P}_i = \mathrm{law}_i$.
  -/
  xi_law : ∀ k ≥ 1, ∀ i, P.map (ξ k i) = law i
  /-- Each random sample $\xi_{i,k}$ ($k \ge 1$) is independent of $\mathcal{F}_k$. -/
  xi_indep : ∀ k ≥ 1, ∀ i,
    ProbabilityTheory.Indep (MeasurableSpace.comap (ξ k i) inferInstance) (ℱ k) P
  /-- Sampled local operator $q_{i,k} = q_i(x_{i,k}, N \hat{v}_{i,k+1}; \xi_{i,k})$ for
  $k \ge 1$. -/
  qSample_eq : ∀ k ≥ 1, ∀ ω i,
    qSample k ω i =
      sampleLocalGrad (ψ i) (x k ω i) ((N : ℝ) • vHat (k + 1) ω i) (ξ k i ω)
  /-- Strategy iterates $\mathbf{x}_k$ ($k \ge 1$) are $\mathcal{F}_k$-measurable. -/
  x_adapted : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (fun ω ↦ x k ω)
  /-- Intermediate consensus estimates $\hat{v}_{i,k+1}$ ($k \ge 1$) are
  $\mathcal{F}_k$-measurable. -/
  vHat_adapted : ∀ k ≥ 1, ∀ i, StronglyMeasurable[ℱ k] (fun ω ↦ vHat (k + 1) ω i)

private structure SigmaBox {Ω : Type*} (_m : MeasurableSpace Ω) where
  val : Ω

private instance instMeasurableSpaceSigmaBox {Ω : Type*} (m : MeasurableSpace Ω) :
    MeasurableSpace (SigmaBox m) :=
  MeasurableSpace.comap SigmaBox.val m

private lemma measurable_sigmaBox_val {Ω : Type*} (m : MeasurableSpace Ω) :
    @Measurable (SigmaBox m) Ω (instMeasurableSpaceSigmaBox m) m SigmaBox.val :=
  comap_measurable SigmaBox.val

private lemma measurable_sigmaBox_mk {Ω : Type*} {mΩ m₁ : MeasurableSpace Ω} (hm : m₁ ≤ mΩ) :
    @Measurable Ω (SigmaBox m₁) mΩ (instMeasurableSpaceSigmaBox m₁) SigmaBox.mk :=
  measurable_iff_comap_le.mpr (by
    rw [instMeasurableSpaceSigmaBox, MeasurableSpace.comap_comp,
      show SigmaBox.val ∘ SigmaBox.mk = id from rfl, MeasurableSpace.comap_id]
    exact hm)

private lemma measurable_sampleLocalGrad_sub {m d : ℕ} {Xi : Set (StrategySpace m)}
    {ψ : StrategySpace m → StrategySpace m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_meas : Measurable (fun q : (StrategySpace m × StrategySpace m) × EuclideanSpace ℝ (Fin d) ↦
      ψ q.1.1 q.1.2 q.2))
    (hψ_diff_x : ∀ xi ∈ Xi, ∀ σ ξ, DifferentiableAt ℝ (fun u ↦ ψ u σ ξ) xi)
    (hψ_diff_σ : ∀ xi ∈ Xi, ∀ σ ξ, DifferentiableAt ℝ (fun s ↦ ψ xi s ξ) σ) :
    Measurable (fun q : {q : (StrategySpace m × StrategySpace m) × EuclideanSpace ℝ (Fin d) //
        q.1.1 ∈ Xi} ↦
      sampleLocalGrad ψ q.1.1.1 q.1.1.2 q.1.2) := by
  let Q := {q : (StrategySpace m × StrategySpace m) × EuclideanSpace ℝ (Fin d) // q.1.1 ∈ Xi}
  have hpi : ∀ g : Q → StrategySpace m,
      (∀ l : Fin m, Measurable (fun q : Q ↦ g q l)) → Measurable g := by
    intro g hg
    have heq : g = fun q ↦ WithLp.toLp 2 (fun l ↦ g q l) := by
      ext q l; rfl
    rw [heq]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp (Measurable.of_eval hg)
  have hcoord1 : ∀ l : Fin m,
      Measurable (fun q : Q ↦ (gradient (fun u ↦ ψ u q.1.1.2 q.1.2) q.1.1.1) l) := by
    intro l
    let e : StrategySpace m := EuclideanSpace.single l (1 : ℝ)
    refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) (q : Q) ↦
        ((n : ℝ) + 1) *
          (ψ (q.1.1.1 + ((n : ℝ) + 1)⁻¹ • e) q.1.1.2 q.1.2 - ψ q.1.1.1 q.1.1.2 q.1.2))
      (fun n ↦ ?_) (tendsto_pi_nhds.mpr fun q ↦ ?_)
    · have hbase : Measurable (fun q : Q ↦ q.1) := measurable_subtype_coe
      have hfst : Measurable (fun q : Q ↦ q.1.1.1) :=
        measurable_fst.comp (measurable_fst.comp hbase)
      have hsnd : Measurable (fun q : Q ↦ q.1.1.2) :=
        measurable_snd.comp (measurable_fst.comp hbase)
      have hξ : Measurable (fun q : Q ↦ q.1.2) := measurable_snd.comp hbase
      have hshift : Measurable (fun q : Q ↦ q.1.1.1 + ((n : ℝ) + 1)⁻¹ • e) :=
        hfst.add measurable_const
      have h1 : Measurable (fun q : Q ↦ ψ (q.1.1.1 + ((n : ℝ) + 1)⁻¹ • e) q.1.1.2 q.1.2) :=
        hψ_meas.comp ((hshift.prodMk hsnd).prodMk hξ)
      have h2 : Measurable (fun q : Q ↦ ψ q.1.1.1 q.1.1.2 q.1.2) := hψ_meas.comp hbase
      exact measurable_const.mul (h1.sub h2)
    · let G : StrategySpace m → ℝ := fun u ↦ ψ u q.1.1.2 q.1.2
      have hG : DifferentiableAt ℝ G q.1.1.1 := hψ_diff_x q.1.1.1 q.2 q.1.1.2 q.1.2
      have hf : HasFDerivAt G (innerSL ℝ (gradient G q.1.1.1)) q.1.1.1 :=
        hasGradientAt_iff_hasFDerivAt.mp hG.hasGradientAt
      have hline : HasDerivAt (fun t : ℝ ↦ q.1.1.1 + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add q.1.1.1
      have hcomp : HasDerivAt (fun t : ℝ ↦ G (q.1.1.1 + t • e))
          ((gradient G q.1.1.1) l) 0 := by
        have hc := hf.comp_hasDerivAt_of_eq 0 hline (by simp)
        simpa only [Function.comp_def, innerSL_apply_apply, e,
          EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial] using hc
      have hslope := hcomp.tendsto_slope_zero
      have ht_tend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Filter.Eventually.of_forall fun n ↦ ?_)
        · exact tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        · exact inv_ne_zero (by positivity)
      simpa [Function.comp_def, G, slope, zero_add, vsub_eq_sub, smul_eq_mul, inv_inv] using
        hslope.comp ht_tend
  have hcoord2 : ∀ l : Fin m,
      Measurable (fun q : Q ↦ (gradient (fun s ↦ ψ q.1.1.1 s q.1.2) q.1.1.2) l) := by
    intro l
    let e : StrategySpace m := EuclideanSpace.single l (1 : ℝ)
    refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) (q : Q) ↦
        ((n : ℝ) + 1) *
          (ψ q.1.1.1 (q.1.1.2 + ((n : ℝ) + 1)⁻¹ • e) q.1.2 - ψ q.1.1.1 q.1.1.2 q.1.2))
      (fun n ↦ ?_) (tendsto_pi_nhds.mpr fun q ↦ ?_)
    · have hbase : Measurable (fun q : Q ↦ q.1) := measurable_subtype_coe
      have hfst : Measurable (fun q : Q ↦ q.1.1.1) :=
        measurable_fst.comp (measurable_fst.comp hbase)
      have hsnd : Measurable (fun q : Q ↦ q.1.1.2) :=
        measurable_snd.comp (measurable_fst.comp hbase)
      have hξ : Measurable (fun q : Q ↦ q.1.2) := measurable_snd.comp hbase
      have hshift : Measurable (fun q : Q ↦ q.1.1.2 + ((n : ℝ) + 1)⁻¹ • e) :=
        hsnd.add measurable_const
      have h1 : Measurable (fun q : Q ↦ ψ q.1.1.1 (q.1.1.2 + ((n : ℝ) + 1)⁻¹ • e) q.1.2) :=
        hψ_meas.comp ((hfst.prodMk hshift).prodMk hξ)
      have h2 : Measurable (fun q : Q ↦ ψ q.1.1.1 q.1.1.2 q.1.2) := hψ_meas.comp hbase
      exact measurable_const.mul (h1.sub h2)
    · let G : StrategySpace m → ℝ := fun s ↦ ψ q.1.1.1 s q.1.2
      have hG : DifferentiableAt ℝ G q.1.1.2 := hψ_diff_σ q.1.1.1 q.2 q.1.1.2 q.1.2
      have hf : HasFDerivAt G (innerSL ℝ (gradient G q.1.1.2)) q.1.1.2 :=
        hasGradientAt_iff_hasFDerivAt.mp hG.hasGradientAt
      have hline : HasDerivAt (fun t : ℝ ↦ q.1.1.2 + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add q.1.1.2
      have hcomp : HasDerivAt (fun t : ℝ ↦ G (q.1.1.2 + t • e))
          ((gradient G q.1.1.2) l) 0 := by
        have hc := hf.comp_hasDerivAt_of_eq 0 hline (by simp)
        simpa only [Function.comp_def, innerSL_apply_apply, e,
          EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial] using hc
      have hslope := hcomp.tendsto_slope_zero
      have ht_tend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Filter.Eventually.of_forall fun n ↦ ?_)
        · exact tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        · exact inv_ne_zero (by positivity)
      simpa [Function.comp_def, G, slope, zero_add, vsub_eq_sub, smul_eq_mul, inv_inv] using
        hslope.comp ht_tend
  have hsum : Measurable (fun q : Q ↦
      gradient (fun u ↦ ψ u q.1.1.2 q.1.2) q.1.1.1 +
        gradient (fun σ ↦ ψ q.1.1.1 σ q.1.2) q.1.1.2) :=
    (hpi _ hcoord1).add (hpi _ hcoord2)
  simpa only [sampleLocalGrad_def, localAggOperator_def] using hsum

private lemma gradNoise_zero_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {h : StrategySpace m → ℝ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam : ℕ → ℝ}
    {d : Fin N → ℕ}
    {ψ : ∀ i : Fin N, StrategySpace m → StrategySpace m → EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {law : ∀ i : Fin N, Measure (EuclideanSpace ℝ (Fin (d i)))}
    {ξ : ℕ → ∀ i : Fin N, Ω → EuclideanSpace ℝ (Fin (d i))}
    {qSample : ℕ → Ω → Fin N → StrategySpace m} {x : ℕ → Ω → JointStrategy N m}
    {v vHat : ℕ → Ω → Fin N → StrategySpace m} {ν : Fin N → ℝ}
    (hmodel : StochasticAlgModel P ℱ X f h W α lam d ψ law ξ qSample x v vHat ν) (ω : Ω) :
    gradNoise f (fun r ↦ x r ω) (fun r i ↦ vHat r ω i) (fun r i ↦ qSample r ω i) 0 =
      gradNoise f (fun r ↦ x r ω) (fun r i ↦ vHat r ω i) (fun r i ↦ qSample r ω i) 1 := by
  ext i l
  simp only [gradNoise_apply, (hmodel.traj ω).init_q, (hmodel.traj ω).init_x,
    (hmodel.traj ω).init_vHat]

private lemma StochasticAlgModel.coord_noise_props_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {h : StrategySpace m → ℝ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam : ℕ → ℝ}
    {d : Fin N → ℕ}
    {ψ : ∀ i : Fin N, StrategySpace m → StrategySpace m → EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {law : ∀ i : Fin N, Measure (EuclideanSpace ℝ (Fin (d i)))}
    {ξ : ℕ → ∀ i : Fin N, Ω → EuclideanSpace ℝ (Fin (d i))}
    {qSample : ℕ → Ω → Fin N → StrategySpace m} {x : ℕ → Ω → JointStrategy N m}
    {v vHat : ℕ → Ω → Fin N → StrategySpace m} {ν : Fin N → ℝ}
    (hmodel : StochasticAlgModel P ℱ X f h W α lam d ψ law ξ qSample x v vHat ν)
    (hgame : IsValidPayoffGame X f) (hh_diff : ContDiff ℝ 1 h)
    {k : ℕ} (hk : 1 ≤ k) (i : Fin N) :
    MemLp (fun ω ↦ gradNoise f (fun r ↦ x r ω) (fun r j ↦ vHat r ω j)
        (fun r j ↦ qSample r ω j) k i) 2 P ∧
      (∀ s, MeasurableSet[ℱ k] s →
        ∫ ω in s, gradNoise f (fun r ↦ x r ω) (fun r j ↦ vHat r ω j)
          (fun r j ↦ qSample r ω j) k i ∂P = 0) ∧
      (∀ s, MeasurableSet[ℱ k] s →
        ∫ ω in s, ‖gradNoise f (fun r ↦ x r ω) (fun r j ↦ vHat r ω j)
          (fun r j ↦ qSample r ω j) k i‖ ^ 2 ∂P ≤
          ∫ ω in s, (ν i) ^ 2 ∂P) := by
  have : IsProbabilityMeasure (law i) := hmodel.sample_game.law_prob i
  classical
  let boxOf : Ω → SigmaBox (ℱ k) := SigmaBox.mk
  have hbox_meas : Measurable boxOf := measurable_sigmaBox_mk (ℱ.le k)
  have hξ_meas : Measurable (ξ k i) := hmodel.xi_measurable k hk i
  have hindep : ProbabilityTheory.IndepFun boxOf (ξ k i) P := by
    have hind : ProbabilityTheory.Indep (ℱ k)
        (MeasurableSpace.comap (ξ k i) inferInstance) P :=
      (hmodel.xi_indep k hk i).symm
    have hcomap : MeasurableSpace.comap boxOf (instMeasurableSpaceSigmaBox (ℱ k)) = ℱ k := by
      rw [instMeasurableSpaceSigmaBox, MeasurableSpace.comap_comp,
        show SigmaBox.val ∘ boxOf = id from rfl, MeasurableSpace.comap_id]
    change ProbabilityTheory.Indep (MeasurableSpace.comap boxOf (instMeasurableSpaceSigmaBox (ℱ k)))
      (MeasurableSpace.comap (ξ k i) inferInstance) P
    rw [hcomap]
    exact hind
  let Pbox : Measure (SigmaBox (ℱ k)) := P.map boxOf
  have : IsProbabilityMeasure Pbox :=
    (Measure.isProbabilityMeasure_map_iff hbox_meas.aemeasurable).mpr inferInstance
  have hmap_prod : P.map (fun ω ↦ (boxOf ω, ξ k i ω)) = Pbox.prod (law i) := by
    rw [hindep.map_prod_eq_prod_map_map hbox_meas.aemeasurable hξ_meas.aemeasurable,
      hmodel.xi_law k hk i]
  have hx_k_meas : Measurable[ℱ k] (fun ω ↦ x k ω i) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ StrategySpace m) i).comp_stronglyMeasurable
      (hmodel.x_adapted k hk)).measurable
  have hv_k_meas : Measurable[ℱ k] (fun ω ↦ (N : ℝ) • vHat (k + 1) ω i) :=
    ((hmodel.vHat_adapted k hk i).measurable).const_smul (N : ℝ)
  have hx_box : Measurable (fun b : SigmaBox (ℱ k) ↦ x k b.val i) :=
    hx_k_meas.comp (measurable_sigmaBox_val (ℱ k))
  have hv_box : Measurable (fun b : SigmaBox (ℱ k) ↦ (N : ℝ) • vHat (k + 1) b.val i) :=
    hv_k_meas.comp (measurable_sigmaBox_val (ℱ k))
  let Q := {q : (StrategySpace m × StrategySpace m) × EuclideanSpace ℝ (Fin (d i)) //
    q.1.1 ∈ X i}
  let Psub := {p : StrategySpace m × StrategySpace m // p.1 ∈ X i}
  let toPsub : SigmaBox (ℱ k) → Psub := fun b ↦
    ⟨(x k b.val i, (N : ℝ) • vHat (k + 1) b.val i),
      mem_jointStrategySet.mp
        (algTrajectory_mem_jointStrategySet (hmodel.traj b.val) hgame hh_diff k) i⟩
  have htoPsub : Measurable toPsub := (hx_box.prodMk hv_box).subtype_mk
  let toQ : SigmaBox (ℱ k) × EuclideanSpace ℝ (Fin (d i)) → Q := fun q ↦
    ⟨((x k q.1.val i, (N : ℝ) • vHat (k + 1) q.1.val i), q.2),
      mem_jointStrategySet.mp
        (algTrajectory_mem_jointStrategySet (hmodel.traj q.1.val) hgame hh_diff k) i⟩
  have htoQ : Measurable toQ :=
    ((hx_box.comp measurable_fst).prodMk (hv_box.comp measurable_fst) |>.prodMk
      measurable_snd).subtype_mk
  have hq_sub_meas : Measurable (fun q : Q ↦ sampleLocalGrad (ψ i) q.1.1.1 q.1.1.2 q.1.2) :=
    measurable_sampleLocalGrad_sub (hmodel.sample_game.psi_measurable i)
      (hmodel.sample_game.psi_diff_x i) (hmodel.sample_game.psi_diff_sigma i)
  have hF_sub_cont : Continuous (fun p : Psub ↦ localAggOperator (f i) p.1.1 p.1.2) :=
    (continuousOn_localAggOperator (hgame.contDiff_cost i)).comp_continuous continuous_subtype_val
      fun p ↦ ⟨p.2, Set.mem_univ _⟩
  have hF_sub_meas : Measurable (fun p : Psub ↦ localAggOperator (f i) p.1.1 p.1.2) :=
    hF_sub_cont.measurable
  let Z : SigmaBox (ℱ k) × EuclideanSpace ℝ (Fin (d i)) → StrategySpace m := fun q ↦
    sampleLocalGrad (ψ i) (x k q.1.val i) ((N : ℝ) • vHat (k + 1) q.1.val i) q.2 -
      localAggOperator (f i) (x k q.1.val i) ((N : ℝ) • vHat (k + 1) q.1.val i)
  have hZ_meas : Measurable Z :=
    (hq_sub_meas.comp htoQ).sub (hF_sub_meas.comp (htoPsub.comp measurable_fst))
  have hZ_eq : ∀ ω, Z (boxOf ω, ξ k i ω) =
      gradNoise f (fun r ↦ x r ω) (fun r j ↦ vHat r ω j) (fun r j ↦ qSample r ω j) k i := by
    intro ω
    simp only [Z, boxOf, gradNoise_apply, hmodel.qSample_eq k hk ω i]
  have hpair_meas : Measurable (fun ω ↦ (boxOf ω, ξ k i ω)) := hbox_meas.prodMk hξ_meas
  have hslice_memLp : ∀ b : SigmaBox (ℱ k), MemLp (fun ξ' ↦ Z (b, ξ')) 2 (law i) := by
    intro b
    have hx_mem := mem_jointStrategySet.mp
      (algTrajectory_mem_jointStrategySet (hmodel.traj b.val) hgame hh_diff k) i
    exact (hmodel.sample_game.sampleGrad_memLp i (x k b.val i) hx_mem
      ((N : ℝ) • vHat (k + 1) b.val i)).sub
      (memLp_const (localAggOperator (f i) (x k b.val i) ((N : ℝ) • vHat (k + 1) b.val i)))
  have hslice_sq_int : ∀ b : SigmaBox (ℱ k), Integrable (fun ξ' ↦ ‖Z (b, ξ')‖ ^ 2) (law i) :=
    fun b ↦ (hslice_memLp b).norm.integrable_sq
  have hslice_sq_le : ∀ b : SigmaBox (ℱ k),
      ∫ ξ', ‖Z (b, ξ')‖ ^ 2 ∂(law i) ≤ (ν i) ^ 2 := by
    intro b
    have hx_mem := mem_jointStrategySet.mp
      (algTrajectory_mem_jointStrategySet (hmodel.traj b.val) hgame hh_diff k) i
    exact hmodel.sample_game.sampleGrad_var_le i (x k b.val i) hx_mem
      ((N : ℝ) • vHat (k + 1) b.val i)
  have hZ_sq_prod_int : Integrable (fun q ↦ ‖Z q‖ ^ 2) (Pbox.prod (law i)) := by
    refine (integrable_prod_iff (hZ_meas.norm.pow_const 2).aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall fun b ↦ hslice_sq_int b, ?_⟩
    have hmeas_int : AEStronglyMeasurable (fun b ↦ ∫ ξ', ‖‖Z (b, ξ')‖ ^ 2‖ ∂(law i)) Pbox :=
      ((hZ_meas.norm.pow_const 2).norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    refine Integrable.of_bound hmeas_int ((ν i) ^ 2) (Filter.Eventually.of_forall fun b ↦ ?_)
    have hnn : 0 ≤ ∫ ξ', ‖Z (b, ξ')‖ ^ 2 ∂(law i) := integral_nonneg fun _ ↦ sq_nonneg _
    simpa [Real.norm_of_nonneg (sq_nonneg _), abs_of_nonneg hnn] using hslice_sq_le b
  have hZ_sq_int : Integrable (fun ω ↦
      ‖gradNoise f (fun r ↦ x r ω) (fun r j ↦ vHat r ω j)
        (fun r j ↦ qSample r ω j) k i‖ ^ 2) P := by
    have heq : (fun ω ↦ ‖gradNoise f (fun r ↦ x r ω) (fun r j ↦ vHat r ω j)
        (fun r j ↦ qSample r ω j) k i‖ ^ 2) =
        (fun q ↦ ‖Z q‖ ^ 2) ∘ fun ω ↦ (boxOf ω, ξ k i ω) := by
      ext ω; simp [hZ_eq ω]
    rw [heq]
    exact (hmap_prod ▸ hZ_sq_prod_int).comp_measurable hpair_meas
  have hζ_meas : Measurable (fun ω ↦
      gradNoise f (fun r ↦ x r ω) (fun r j ↦ vHat r ω j) (fun r j ↦ qSample r ω j) k i) := by
    have heq : (fun ω ↦ gradNoise f (fun r ↦ x r ω) (fun r j ↦ vHat r ω j)
        (fun r j ↦ qSample r ω j) k i) = Z ∘ fun ω ↦ (boxOf ω, ξ k i ω) := by
      ext ω; simp [hZ_eq ω]
    rw [heq]
    exact hZ_meas.comp hpair_meas
  have hζ_memLp : MemLp (fun ω ↦ gradNoise f (fun r ↦ x r ω) (fun r j ↦ vHat r ω j)
      (fun r j ↦ qSample r ω j) k i) 2 P :=
    (memLp_two_iff_integrable_sq_norm hζ_meas.aestronglyMeasurable).mpr hZ_sq_int
  have hZ_prod_int : Integrable Z (Pbox.prod (law i)) := by
    have hsq := (memLp_two_iff_integrable_sq_norm hZ_meas.aestronglyMeasurable).mpr hZ_sq_prod_int
    exact hsq.integrable one_le_two
  refine ⟨hζ_memLp, ?_, ?_⟩
  · intro s hs
    let sBox : Set (SigmaBox (ℱ k)) := SigmaBox.val ⁻¹' s
    have hsBox : MeasurableSet sBox := measurable_sigmaBox_val (ℱ k) hs
    let F_s : SigmaBox (ℱ k) × EuclideanSpace ℝ (Fin (d i)) → StrategySpace m :=
      fun q ↦ if q.1 ∈ sBox then Z q else 0
    have hFs_meas : Measurable F_s := by
      refine Measurable.ite (measurable_fst hsBox) hZ_meas measurable_const
    have hFs_prod_int : Integrable F_s (Pbox.prod (law i)) := by
      refine hZ_prod_int.mono hFs_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun q ↦ ?_)
      dsimp only [F_s]
      split_ifs <;> simp
    have hind_eq : (Set.indicator s (fun ω ↦ gradNoise f (fun r ↦ x r ω) (fun r j ↦ vHat r ω j)
        (fun r j ↦ qSample r ω j) k i)) = F_s ∘ fun ω ↦ (boxOf ω, ξ k i ω) := by
      ext ω
      by_cases hω : ω ∈ s
      · simp [F_s, sBox, boxOf, hω, hZ_eq ω]
      · simp [F_s, sBox, boxOf, hω]
    rw [← integral_indicator (ℱ.le k s hs), hind_eq]
    change ∫ ω, F_s (boxOf ω, ξ k i ω) ∂P = 0
    rw [← integral_map hpair_meas.aemeasurable hFs_meas.aestronglyMeasurable, hmap_prod,
      integral_prod F_s hFs_prod_int]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun b ↦ ?_)
    dsimp only [F_s]
    split_ifs
    · have hx_mem := mem_jointStrategySet.mp
        (algTrajectory_mem_jointStrategySet (hmodel.traj b.val) hgame hh_diff k) i
      have hq_int : Integrable (fun ξ' ↦ sampleLocalGrad (ψ i) (x k b.val i)
          ((N : ℝ) • vHat (k + 1) b.val i) ξ') (law i) :=
        (hmodel.sample_game.sampleGrad_memLp i (x k b.val i) hx_mem
          ((N : ℝ) • vHat (k + 1) b.val i)).integrable one_le_two
      have hF_int : Integrable (fun _ : EuclideanSpace ℝ (Fin (d i)) ↦
          localAggOperator (f i) (x k b.val i) ((N : ℝ) • vHat (k + 1) b.val i)) (law i) :=
        integrable_const _
      change ∫ ξ', (sampleLocalGrad (ψ i) (x k b.val i) ((N : ℝ) • vHat (k + 1) b.val i) ξ' -
        localAggOperator (f i) (x k b.val i) ((N : ℝ) • vHat (k + 1) b.val i)) ∂(law i) = 0
      rw [integral_sub hq_int hF_int, integral_const, probReal_univ, one_smul,
        hmodel.sample_game.sampleGrad_unbiased i (x k b.val i) hx_mem
          ((N : ℝ) • vHat (k + 1) b.val i), sub_self]
    · simp
  · intro s hs
    let sBox : Set (SigmaBox (ℱ k)) := SigmaBox.val ⁻¹' s
    have hsBox : MeasurableSet sBox := measurable_sigmaBox_val (ℱ k) hs
    let G_s : SigmaBox (ℱ k) × EuclideanSpace ℝ (Fin (d i)) → ℝ :=
      fun q ↦ if q.1 ∈ sBox then ‖Z q‖ ^ 2 else 0
    have hGs_meas : Measurable G_s :=
      Measurable.ite (measurable_fst hsBox) (hZ_meas.norm.pow_const 2) measurable_const
    have hGs_prod_int : Integrable G_s (Pbox.prod (law i)) := by
      refine hZ_sq_prod_int.mono hGs_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun q ↦ ?_)
      dsimp only [G_s]
      split_ifs
      · simp
      · simp
    have hind_eq : (Set.indicator s (fun ω ↦ ‖gradNoise f (fun r ↦ x r ω) (fun r j ↦ vHat r ω j)
        (fun r j ↦ qSample r ω j) k i‖ ^ 2)) = G_s ∘ fun ω ↦ (boxOf ω, ξ k i ω) := by
      ext ω
      by_cases hω : ω ∈ s
      · simp [G_s, sBox, boxOf, hω, hZ_eq ω]
      · simp [G_s, sBox, boxOf, hω]
    rw [← integral_indicator (ℱ.le k s hs), hind_eq]
    change ∫ ω, G_s (boxOf ω, ξ k i ω) ∂P ≤ ∫ ω in s, (ν i) ^ 2 ∂P
    rw [← integral_map hpair_meas.aemeasurable hGs_meas.aestronglyMeasurable, hmap_prod,
      integral_prod G_s hGs_prod_int]
    let C_s : SigmaBox (ℱ k) → ℝ := fun b ↦ if b ∈ sBox then (ν i) ^ 2 else 0
    have hCs_meas : Measurable C_s := Measurable.ite hsBox measurable_const measurable_const
    have hconst_prod : ∫ ω in s, (ν i) ^ 2 ∂P = ∫ b, C_s b ∂Pbox := by
      rw [← integral_indicator (ℱ.le k s hs)]
      have heq_s : (Set.indicator s (fun _ : Ω ↦ (ν i) ^ 2)) = C_s ∘ boxOf := by
        ext ω
        by_cases hω : ω ∈ s <;> simp [C_s, sBox, boxOf, hω]
      rw [heq_s]
      exact (integral_map hbox_meas.aemeasurable hCs_meas.aestronglyMeasurable).symm
    rw [hconst_prod]
    refine integral_mono ?_ ?_ fun b ↦ ?_
    · exact hGs_prod_int.integral_prod_left
    · exact Integrable.of_bound hCs_meas.aestronglyMeasurable ((ν i) ^ 2)
        (Filter.Eventually.of_forall fun b ↦ by
          dsimp only [C_s]
          split_ifs
          · simp
          · simp [sq_nonneg (ν i)])
    · dsimp only [G_s, C_s]
      split_ifs
      · simpa using hslice_sq_le b
      · simp

private lemma aestronglyMeasurable_finset_sum {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {ι : Type*} (s : Finset ι) (g : ι → Ω → E)
    (hg : ∀ i ∈ s, AEStronglyMeasurable (g i) P) :
    AEStronglyMeasurable (fun ω ↦ ∑ i ∈ s, g i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aestronglyMeasurable_const
  | insert a s ha ih =>
    have h1 : (fun ω ↦ ∑ i ∈ insert a s, g i ω) = fun ω ↦ g a ω + ∑ i ∈ s, g i ω :=
      funext fun ω ↦ Finset.sum_insert ha
    rw [h1]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Gradient sampling noise $\bm{\zeta}_k$ belongs to $L^2(P)$ for every $k \ge 0$, derived
from Eq. (1) and Assumption 4. -/
theorem StochasticAlgModel.memLp_gradNoise {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {h : StrategySpace m → ℝ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam : ℕ → ℝ}
    {d : Fin N → ℕ}
    {ψ : ∀ i : Fin N, StrategySpace m → StrategySpace m → EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {law : ∀ i : Fin N, Measure (EuclideanSpace ℝ (Fin (d i)))}
    {ξ : ℕ → ∀ i : Fin N, Ω → EuclideanSpace ℝ (Fin (d i))}
    {qSample : ℕ → Ω → Fin N → StrategySpace m} {x : ℕ → Ω → JointStrategy N m}
    {v vHat : ℕ → Ω → Fin N → StrategySpace m} {ν : Fin N → ℝ}
    (hmodel : StochasticAlgModel P ℱ X f h W α lam d ψ law ξ qSample x v vHat ν)
    (hgame : IsValidPayoffGame X f) (hh_diff : ContDiff ℝ 1 h) (k : ℕ) :
    MemLp (fun ω ↦
      gradNoise f (fun r ↦ x r ω) (fun r i ↦ vHat r ω i) (fun r i ↦ qSample r ω i) k) 2 P := by
  have hpos : ∀ {k : ℕ}, 1 ≤ k →
      MemLp (fun ω ↦ gradNoise f (fun r ↦ x r ω) (fun r i ↦ vHat r ω i)
        (fun r i ↦ qSample r ω i) k) 2 P := by
    intro k hk
    have hcoord : ∀ i, MemLp (fun ω ↦ gradNoise f (fun r ↦ x r ω) (fun r j ↦ vHat r ω j)
        (fun r j ↦ qSample r ω j) k i) 2 P :=
      fun i ↦ (hmodel.coord_noise_props_of_pos hgame hh_diff hk i).1
    have haes : AEStronglyMeasurable (fun ω ↦ gradNoise f (fun r ↦ x r ω) (fun r i ↦ vHat r ω i)
        (fun r i ↦ qSample r ω i) k) P := by
      have heq : (fun ω ↦ gradNoise f (fun r ↦ x r ω) (fun r i ↦ vHat r ω i)
          (fun r i ↦ qSample r ω i) k) =
          fun ω ↦ ∑ i : Fin N, WithLp.toLp 2 (Pi.single i
            (gradNoise f (fun r ↦ x r ω) (fun r j ↦ vHat r ω j)
              (fun r j ↦ qSample r ω j) k i)) := by
        ext ω i l
        simp [Pi.single_apply]
      rw [heq]
      refine aestronglyMeasurable_finset_sum (Finset.univ : Finset (Fin N)) _ fun i _ ↦ ?_
      have hsingle : Continuous (fun y : StrategySpace m ↦
          WithLp.toLp 2 (Pi.single (M := fun _ : Fin N ↦ StrategySpace m) i y)) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ StrategySpace m)).comp
          (continuous_pi fun j ↦ by
            by_cases hj : j = i
            · subst hj
              rw [show (fun y : StrategySpace m ↦
                  Pi.single (M := fun _ : Fin N ↦ StrategySpace m) j y j) =
                  (fun y : StrategySpace m ↦ y) from
                funext fun y ↦ Pi.single_eq_same (M := fun _ : Fin N ↦ StrategySpace m) j y]
              exact continuous_id
            · simp [Pi.single, hj, continuous_const])
      exact hsingle.comp_aestronglyMeasurable (hcoord i).aestronglyMeasurable
    have hsq_int : Integrable (fun ω ↦ ‖gradNoise f (fun r ↦ x r ω) (fun r i ↦ vHat r ω i)
        (fun r i ↦ qSample r ω i) k‖ ^ 2) P := by
      have hsq_eq : (fun ω ↦ ‖gradNoise f (fun r ↦ x r ω) (fun r i ↦ vHat r ω i)
          (fun r i ↦ qSample r ω i) k‖ ^ 2) =
          fun ω ↦ ∑ i : Fin N, ‖gradNoise f (fun r ↦ x r ω) (fun r j ↦ vHat r ω j)
            (fun r j ↦ qSample r ω j) k i‖ ^ 2 := by
        ext ω
        rw [PiLp.norm_sq_eq_of_L2]
      rw [hsq_eq]
      exact integrable_finsetSum _ fun i _ ↦ (hcoord i).norm.integrable_sq
    exact (memLp_two_iff_integrable_sq_norm haes).mpr hsq_int
  rcases eq_or_ne k 0 with rfl | hk0
  · have heq : (fun ω ↦ gradNoise f (fun r ↦ x r ω) (fun r i ↦ vHat r ω i)
        (fun r i ↦ qSample r ω i) 0) =
        fun ω ↦ gradNoise f (fun r ↦ x r ω) (fun r i ↦ vHat r ω i)
          (fun r i ↦ qSample r ω i) 1 :=
      funext (gradNoise_zero_eq_one hmodel)
    rw [heq]
    exact hpos le_rfl
  · exact hpos (Nat.one_le_iff_ne_zero.mpr hk0)

/-- Coordinatewise gradient sampling noise $\zeta_{i,k}$ belongs to $L^2(P)$ for every $k \ge 0$
and $i \in \mathcal{N}$. -/
theorem StochasticAlgModel.memLp_gradNoise_coord {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {h : StrategySpace m → ℝ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam : ℕ → ℝ}
    {d : Fin N → ℕ}
    {ψ : ∀ i : Fin N, StrategySpace m → StrategySpace m → EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {law : ∀ i : Fin N, Measure (EuclideanSpace ℝ (Fin (d i)))}
    {ξ : ℕ → ∀ i : Fin N, Ω → EuclideanSpace ℝ (Fin (d i))}
    {qSample : ℕ → Ω → Fin N → StrategySpace m} {x : ℕ → Ω → JointStrategy N m}
    {v vHat : ℕ → Ω → Fin N → StrategySpace m} {ν : Fin N → ℝ}
    (hmodel : StochasticAlgModel P ℱ X f h W α lam d ψ law ξ qSample x v vHat ν)
    (hgame : IsValidPayoffGame X f) (hh_diff : ContDiff ℝ 1 h) (k : ℕ) (i : Fin N) :
    MemLp (fun ω ↦
      gradNoise f (fun r ↦ x r ω) (fun r j ↦ vHat r ω j) (fun r j ↦ qSample r ω j) k i) 2 P :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ StrategySpace m) i).comp_memLp'
    (hmodel.memLp_gradNoise hgame hh_diff k)

/-- Conditional unbiasedness $\mathbb{E}[\bm{\zeta}_k \mid \mathcal{F}_k] = 0$ a.s. for every
$k \ge 1$, derived from Eq. (1) and Assumption 4. -/
theorem StochasticAlgModel.noise_condExp_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {h : StrategySpace m → ℝ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam : ℕ → ℝ}
    {d : Fin N → ℕ}
    {ψ : ∀ i : Fin N, StrategySpace m → StrategySpace m → EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {law : ∀ i : Fin N, Measure (EuclideanSpace ℝ (Fin (d i)))}
    {ξ : ℕ → ∀ i : Fin N, Ω → EuclideanSpace ℝ (Fin (d i))}
    {qSample : ℕ → Ω → Fin N → StrategySpace m} {x : ℕ → Ω → JointStrategy N m}
    {v vHat : ℕ → Ω → Fin N → StrategySpace m} {ν : Fin N → ℝ}
    (hmodel : StochasticAlgModel P ℱ X f h W α lam d ψ law ξ qSample x v vHat ν)
    (hgame : IsValidPayoffGame X f) (hh_diff : ContDiff ℝ 1 h) {k : ℕ} (hk : 1 ≤ k) :
    P[fun ω ↦ gradNoise f (fun r ↦ x r ω) (fun r i ↦ vHat r ω i)
        (fun r i ↦ qSample r ω i) k | ℱ k] =ᵐ[P] 0 := by
  have hζ_int : Integrable (fun ω ↦ gradNoise f (fun r ↦ x r ω) (fun r i ↦ vHat r ω i)
      (fun r i ↦ qSample r ω i) k) P :=
    (hmodel.memLp_gradNoise hgame hh_diff k).integrable one_le_two
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k) hζ_int
    (fun s _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_) aestronglyMeasurable_zero).symm
  rw [integral_zero]
  symm
  refine PiLp.ext fun i ↦ ?_
  have hproj : (∫ ω in s, gradNoise f (fun r ↦ x r ω) (fun r j ↦ vHat r ω j)
        (fun r j ↦ qSample r ω j) k ∂P).ofLp i =
      ∫ ω in s, gradNoise f (fun r ↦ x r ω) (fun r j ↦ vHat r ω j)
        (fun r j ↦ qSample r ω j) k i ∂P := by
    have hc := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ StrategySpace m) i).integral_comp_comm
      (hζ_int.integrableOn (s := s))
    simpa [PiLp.proj_apply] using hc.symm
  rw [show (0 : JointStrategy N m).ofLp i = 0 from rfl, hproj]
  exact (hmodel.coord_noise_props_of_pos hgame hh_diff hk i).2.1 s hs

/-- Coordinate conditional variance bound
$\mathbb{E}[\|\zeta_{i,k}\|^2 \mid \mathcal{F}_k] \le \nu_i^2$ a.s. for every $k \ge 1$ and
$i \in \mathcal{N}$, derived from Eq. (1) and Assumption 4. -/
theorem StochasticAlgModel.condExp_gradNoise_coord_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {h : StrategySpace m → ℝ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam : ℕ → ℝ}
    {d : Fin N → ℕ}
    {ψ : ∀ i : Fin N, StrategySpace m → StrategySpace m → EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {law : ∀ i : Fin N, Measure (EuclideanSpace ℝ (Fin (d i)))}
    {ξ : ℕ → ∀ i : Fin N, Ω → EuclideanSpace ℝ (Fin (d i))}
    {qSample : ℕ → Ω → Fin N → StrategySpace m} {x : ℕ → Ω → JointStrategy N m}
    {v vHat : ℕ → Ω → Fin N → StrategySpace m} {ν : Fin N → ℝ}
    (hmodel : StochasticAlgModel P ℱ X f h W α lam d ψ law ξ qSample x v vHat ν)
    (hgame : IsValidPayoffGame X f) (hh_diff : ContDiff ℝ 1 h)
    {k : ℕ} (hk : 1 ≤ k) (i : Fin N) :
    P[fun ω ↦ ‖gradNoise f (fun r ↦ x r ω) (fun r j ↦ vHat r ω j)
        (fun r j ↦ qSample r ω j) k i‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ (ν i) ^ 2 := by
  have hsq_int : Integrable (fun ω ↦ ‖gradNoise f (fun r ↦ x r ω) (fun r j ↦ vHat r ω j)
      (fun r j ↦ qSample r ω j) k i‖ ^ 2) P :=
    (hmodel.memLp_gradNoise_coord hgame hh_diff k i).norm.integrable_sq
  have htrim_ce : Integrable (P[fun ω ↦ ‖gradNoise f (fun r ↦ x r ω) (fun r j ↦ vHat r ω j)
      (fun r j ↦ qSample r ω j) k i‖ ^ 2 | ℱ k]) (P.trim (ℱ.le k)) :=
    integrable_condExp.trim (ℱ.le k) stronglyMeasurable_condExp
  have htrim_const : Integrable (fun _ : Ω ↦ (ν i) ^ 2) (P.trim (ℱ.le k)) :=
    (integrable_const _).trim (ℱ.le k) stronglyMeasurable_const
  refine ae_le_of_ae_le_trim (ae_le_of_forall_setIntegral_le htrim_ce htrim_const fun s hs _ ↦ ?_)
  rw [← setIntegral_trim (ℱ.le k) stronglyMeasurable_condExp hs,
    ← setIntegral_trim (ℱ.le k) stronglyMeasurable_const hs,
    setIntegral_condExp (ℱ.le k) hsq_int hs]
  exact (hmodel.coord_noise_props_of_pos hgame hh_diff hk i).2.2 s hs

/-- Joint conditional variance bound
$\mathbb{E}[\|\bm{\zeta}_k\|^2 \mid \mathcal{F}_k] \le \sum_{i=1}^N \nu_i^2$ a.s. for every
$k \ge 1$ (Eq. (12)), derived from Eq. (1) and Assumption 4. -/
theorem StochasticAlgModel.condExp_gradNoise_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {h : StrategySpace m → ℝ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam : ℕ → ℝ}
    {d : Fin N → ℕ}
    {ψ : ∀ i : Fin N, StrategySpace m → StrategySpace m → EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {law : ∀ i : Fin N, Measure (EuclideanSpace ℝ (Fin (d i)))}
    {ξ : ℕ → ∀ i : Fin N, Ω → EuclideanSpace ℝ (Fin (d i))}
    {qSample : ℕ → Ω → Fin N → StrategySpace m} {x : ℕ → Ω → JointStrategy N m}
    {v vHat : ℕ → Ω → Fin N → StrategySpace m} {ν : Fin N → ℝ}
    (hmodel : StochasticAlgModel P ℱ X f h W α lam d ψ law ξ qSample x v vHat ν)
    (hgame : IsValidPayoffGame X f) (hh_diff : ContDiff ℝ 1 h) {k : ℕ} (hk : 1 ≤ k) :
    P[fun ω ↦ ‖gradNoise f (fun r ↦ x r ω) (fun r j ↦ vHat r ω j)
        (fun r j ↦ qSample r ω j) k‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ ∑ i : Fin N, (ν i) ^ 2 := by
  have hsq_coord : ∀ i : Fin N, Integrable (fun ω ↦ ‖gradNoise f (fun r ↦ x r ω)
      (fun r j ↦ vHat r ω j) (fun r j ↦ qSample r ω j) k i‖ ^ 2) P :=
    fun i ↦ (hmodel.memLp_gradNoise_coord hgame hh_diff k i).norm.integrable_sq
  have hsum_fn : (fun ω ↦ ‖gradNoise f (fun r ↦ x r ω) (fun r j ↦ vHat r ω j)
      (fun r j ↦ qSample r ω j) k‖ ^ 2) =
      ∑ i : Fin N, fun ω ↦ ‖gradNoise f (fun r ↦ x r ω) (fun r j ↦ vHat r ω j)
        (fun r j ↦ qSample r ω j) k i‖ ^ 2 := by
    ext ω
    simp [PiLp.norm_sq_eq_of_L2]
  rw [hsum_fn]
  have hce_sum := condExp_finsetSum (s := (Finset.univ : Finset (Fin N)))
    (fun i _ ↦ hsq_coord i) (ℱ k)
  have hce_coord : ∀ i : Fin N, ∀ᵐ ω ∂P,
      P[fun ω ↦ ‖gradNoise f (fun r ↦ x r ω) (fun r j ↦ vHat r ω j)
        (fun r j ↦ qSample r ω j) k i‖ ^ 2 | ℱ k] ω ≤ (ν i) ^ 2 :=
    fun i ↦ hmodel.condExp_gradNoise_coord_sq_le hgame hh_diff hk i
  rw [← ae_all_iff] at hce_coord
  filter_upwards [hce_sum, hce_coord] with ω hsum_ω hle_ω
  rw [hsum_ω, Finset.sum_apply]
  exact Finset.sum_le_sum fun i _ ↦ hle_ω i

/-- Total conditional noise variance bound $\mathbb{E}[\|\bm{\zeta}_k\|^2 \mid \mathcal{F}_k] \le
\sum_{i=1}^N \nu_i^2$ a.s. (Eq. (12)). -/
theorem StochasticAlgModel.noise_var_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {h : StrategySpace m → ℝ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam : ℕ → ℝ}
    {d : Fin N → ℕ}
    {ψ : ∀ i : Fin N, StrategySpace m → StrategySpace m → EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {law : ∀ i : Fin N, Measure (EuclideanSpace ℝ (Fin (d i)))}
    {ξ : ℕ → ∀ i : Fin N, Ω → EuclideanSpace ℝ (Fin (d i))}
    {qSample : ℕ → Ω → Fin N → StrategySpace m} {x : ℕ → Ω → JointStrategy N m}
    {v vHat : ℕ → Ω → Fin N → StrategySpace m} {ν : Fin N → ℝ}
    (hmodel : StochasticAlgModel P ℱ X f h W α lam d ψ law ξ qSample x v vHat ν)
    (hgame : IsValidPayoffGame X f) (hh_diff : ContDiff ℝ 1 h) {k : ℕ} (hk : 1 ≤ k) :
    P[fun ω ↦ ‖gradNoise f (fun r ↦ x r ω) (fun r i ↦ vHat r ω i)
        (fun r i ↦ qSample r ω i) k‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ ∑ i : Fin N, (ν i) ^ 2 :=
  hmodel.condExp_gradNoise_sq_le hgame hh_diff hk

/-- Integrability of gradient sampling noise $\bm{\zeta}_k$ for every $k \ge 0$. -/
theorem StochasticAlgModel.integrable_gradNoise {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {h : StrategySpace m → ℝ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam : ℕ → ℝ}
    {d : Fin N → ℕ}
    {ψ : ∀ i : Fin N, StrategySpace m → StrategySpace m → EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {law : ∀ i : Fin N, Measure (EuclideanSpace ℝ (Fin (d i)))}
    {ξ : ℕ → ∀ i : Fin N, Ω → EuclideanSpace ℝ (Fin (d i))}
    {qSample : ℕ → Ω → Fin N → StrategySpace m} {x : ℕ → Ω → JointStrategy N m}
    {v vHat : ℕ → Ω → Fin N → StrategySpace m} {ν : Fin N → ℝ}
    (hmodel : StochasticAlgModel P ℱ X f h W α lam d ψ law ξ qSample x v vHat ν)
    (hgame : IsValidPayoffGame X f) (hh_diff : ContDiff ℝ 1 h) (k : ℕ) :
    Integrable (fun ω ↦
      gradNoise f (fun r ↦ x r ω) (fun r i ↦ vHat r ω i) (fun r i ↦ qSample r ω i) k) P :=
  (hmodel.memLp_gradNoise hgame hh_diff k).integrable one_le_two

/-- Integrability of $\|\bm{\zeta}_k\|^2$ for every $k \ge 0$. -/
theorem StochasticAlgModel.integrable_gradNoise_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {h : StrategySpace m → ℝ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam : ℕ → ℝ}
    {d : Fin N → ℕ}
    {ψ : ∀ i : Fin N, StrategySpace m → StrategySpace m → EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {law : ∀ i : Fin N, Measure (EuclideanSpace ℝ (Fin (d i)))}
    {ξ : ℕ → ∀ i : Fin N, Ω → EuclideanSpace ℝ (Fin (d i))}
    {qSample : ℕ → Ω → Fin N → StrategySpace m} {x : ℕ → Ω → JointStrategy N m}
    {v vHat : ℕ → Ω → Fin N → StrategySpace m} {ν : Fin N → ℝ}
    (hmodel : StochasticAlgModel P ℱ X f h W α lam d ψ law ξ qSample x v vHat ν)
    (hgame : IsValidPayoffGame X f) (hh_diff : ContDiff ℝ 1 h) (k : ℕ) :
    Integrable (fun ω ↦
      ‖gradNoise f (fun r ↦ x r ω) (fun r i ↦ vHat r ω i) (fun r i ↦ qSample r ω i) k‖ ^ 2) P :=
  (hmodel.memLp_gradNoise hgame hh_diff k).norm.integrable_sq

/-- Unconditional second-moment bound $\mathbb{E}[\|\bm{\zeta}_k\|^2] \le \sum_{i=1}^N \nu_i^2$
for every $k \ge 0$. -/
theorem StochasticAlgModel.integral_gradNoise_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {h : StrategySpace m → ℝ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam : ℕ → ℝ}
    {d : Fin N → ℕ}
    {ψ : ∀ i : Fin N, StrategySpace m → StrategySpace m → EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {law : ∀ i : Fin N, Measure (EuclideanSpace ℝ (Fin (d i)))}
    {ξ : ℕ → ∀ i : Fin N, Ω → EuclideanSpace ℝ (Fin (d i))}
    {qSample : ℕ → Ω → Fin N → StrategySpace m} {x : ℕ → Ω → JointStrategy N m}
    {v vHat : ℕ → Ω → Fin N → StrategySpace m} {ν : Fin N → ℝ}
    (hmodel : StochasticAlgModel P ℱ X f h W α lam d ψ law ξ qSample x v vHat ν)
    (hgame : IsValidPayoffGame X f) (hh_diff : ContDiff ℝ 1 h) (k : ℕ) :
    ∫ ω, ‖gradNoise f (fun r ↦ x r ω) (fun r i ↦ vHat r ω i)
        (fun r i ↦ qSample r ω i) k‖ ^ 2 ∂P ≤ ∑ i : Fin N, (ν i) ^ 2 := by
  have hpos : ∀ {k : ℕ}, 1 ≤ k →
      ∫ ω, ‖gradNoise f (fun r ↦ x r ω) (fun r i ↦ vHat r ω i)
          (fun r i ↦ qSample r ω i) k‖ ^ 2 ∂P ≤ ∑ i : Fin N, (ν i) ^ 2 := by
    intro k hk
    calc ∫ ω, ‖gradNoise f (fun r ↦ x r ω) (fun r i ↦ vHat r ω i)
          (fun r i ↦ qSample r ω i) k‖ ^ 2 ∂P
        = ∫ ω, P[fun ω ↦ ‖gradNoise f (fun r ↦ x r ω) (fun r i ↦ vHat r ω i)
            (fun r i ↦ qSample r ω i) k‖ ^ 2 | ℱ k] ω ∂P :=
          (integral_condExp (ℱ.le k)).symm
      _ ≤ ∫ _, ∑ i : Fin N, (ν i) ^ 2 ∂P :=
          integral_mono_ae integrable_condExp (integrable_const _)
            (hmodel.condExp_gradNoise_sq_le hgame hh_diff hk)
      _ = ∑ i : Fin N, (ν i) ^ 2 := by simp
  rcases eq_or_ne k 0 with rfl | hk0
  · have heq : ∀ ω, gradNoise f (fun r ↦ x r ω) (fun r i ↦ vHat r ω i)
        (fun r i ↦ qSample r ω i) 0 =
        gradNoise f (fun r ↦ x r ω) (fun r i ↦ vHat r ω i)
          (fun r i ↦ qSample r ω i) 1 :=
      gradNoise_zero_eq_one hmodel
    simp_rw [heq]
    exact hpos le_rfl
  · exact hpos (Nat.one_le_iff_ne_zero.mpr hk0)

/-- Coordinatewise expected norm bound $\mathbb{E}[\|\zeta_{i,k}\|] \le \nu_i$ for every $k \ge 0$
and $i \in \mathcal{N}$ when $\nu_i \ge 0$. -/
theorem StochasticAlgModel.integral_norm_gradNoise_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {h : StrategySpace m → ℝ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam : ℕ → ℝ}
    {d : Fin N → ℕ}
    {ψ : ∀ i : Fin N, StrategySpace m → StrategySpace m → EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {law : ∀ i : Fin N, Measure (EuclideanSpace ℝ (Fin (d i)))}
    {ξ : ℕ → ∀ i : Fin N, Ω → EuclideanSpace ℝ (Fin (d i))}
    {qSample : ℕ → Ω → Fin N → StrategySpace m} {x : ℕ → Ω → JointStrategy N m}
    {v vHat : ℕ → Ω → Fin N → StrategySpace m} {ν : Fin N → ℝ}
    (hmodel : StochasticAlgModel P ℱ X f h W α lam d ψ law ξ qSample x v vHat ν)
    (hgame : IsValidPayoffGame X f) (hh_diff : ContDiff ℝ 1 h)
    (k : ℕ) (i : Fin N) (hν : 0 ≤ ν i) :
    ∫ ω, ‖gradNoise f (fun r ↦ x r ω) (fun r j ↦ vHat r ω j)
        (fun r j ↦ qSample r ω j) k i‖ ∂P ≤ ν i := by
  have hcoord := hmodel.memLp_gradNoise_coord hgame hh_diff k i
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hcoord.norm
    (memLp_const (1 : ℝ))
  simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul] at hcs
  have hsq_le : ∫ ω, ‖gradNoise f (fun r ↦ x r ω) (fun r j ↦ vHat r ω j)
      (fun r j ↦ qSample r ω j) k i‖ ^ 2 ∂P ≤ (ν i) ^ 2 := by
    have hpos : ∀ {k : ℕ}, 1 ≤ k →
        ∫ ω, ‖gradNoise f (fun r ↦ x r ω) (fun r j ↦ vHat r ω j)
            (fun r j ↦ qSample r ω j) k i‖ ^ 2 ∂P ≤ (ν i) ^ 2 := by
      intro k hk
      simpa using
        (hmodel.coord_noise_props_of_pos hgame hh_diff hk i).2.2 Set.univ MeasurableSet.univ
    rcases eq_or_ne k 0 with rfl | hk0
    · have heq : ∀ ω, gradNoise f (fun r ↦ x r ω) (fun r j ↦ vHat r ω j)
          (fun r j ↦ qSample r ω j) 0 i =
          gradNoise f (fun r ↦ x r ω) (fun r j ↦ vHat r ω j)
            (fun r j ↦ qSample r ω j) 1 i :=
        fun ω ↦ congrFun (congrArg WithLp.ofLp (gradNoise_zero_eq_one hmodel ω)) i
      simp_rw [heq]
      exact hpos le_rfl
    · exact hpos (Nat.one_le_iff_ne_zero.mpr hk0)
  have hint_nn : 0 ≤ ∫ ω, ‖gradNoise f (fun r ↦ x r ω) (fun r j ↦ vHat r ω j)
      (fun r j ↦ qSample r ω j) k i‖ ∂P :=
    integral_nonneg fun _ ↦ norm_nonneg _
  have hsq : (∫ ω, ‖gradNoise f (fun r ↦ x r ω) (fun r j ↦ vHat r ω j)
      (fun r j ↦ qSample r ω j) k i‖ ∂P) ^ 2 ≤ (ν i) ^ 2 :=
    hcs.trans hsq_le
  exact le_of_sq_le_sq hsq hν

/-- Almost-everywhere strong measurability of strategy iterates $\mathbf{x}_r$ for all
$r \ge 0$. -/
theorem StochasticAlgModel.aestronglyMeasurable_x {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {h : StrategySpace m → ℝ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam : ℕ → ℝ}
    {d : Fin N → ℕ}
    {ψ : ∀ i : Fin N, StrategySpace m → StrategySpace m → EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {law : ∀ i : Fin N, Measure (EuclideanSpace ℝ (Fin (d i)))}
    {ξ : ℕ → ∀ i : Fin N, Ω → EuclideanSpace ℝ (Fin (d i))}
    {qSample : ℕ → Ω → Fin N → StrategySpace m} {x : ℕ → Ω → JointStrategy N m}
    {v vHat : ℕ → Ω → Fin N → StrategySpace m} {ν : Fin N → ℝ}
    (hmodel : StochasticAlgModel P ℱ X f h W α lam d ψ law ξ qSample x v vHat ν) (r : ℕ) :
    AEStronglyMeasurable (fun ω ↦ x r ω) P := by
  rcases eq_or_ne r 0 with rfl | hr0
  · have heq : (fun ω ↦ x 0 ω) = fun ω ↦ x 1 ω := funext fun ω ↦ (hmodel.traj ω).init_x
    rw [heq]
    exact ((hmodel.x_adapted 1 le_rfl).mono (ℱ.le 1)).aestronglyMeasurable
  · have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
    exact ((hmodel.x_adapted r hr).mono (ℱ.le r)).aestronglyMeasurable

/-- Almost-everywhere strong measurability of consensus estimates $\hat{v}_{i,k+1}$ for all
$k \ge 0$, derived from $\hat{v}_{i,1} = \hat{v}_{i,2}$ at $k = 0$ and `vHat_adapted` for
$k \ge 1$. -/
theorem StochasticAlgModel.aestronglyMeasurable_vHat {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {h : StrategySpace m → ℝ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam : ℕ → ℝ}
    {d : Fin N → ℕ}
    {ψ : ∀ i : Fin N, StrategySpace m → StrategySpace m → EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {law : ∀ i : Fin N, Measure (EuclideanSpace ℝ (Fin (d i)))}
    {ξ : ℕ → ∀ i : Fin N, Ω → EuclideanSpace ℝ (Fin (d i))}
    {qSample : ℕ → Ω → Fin N → StrategySpace m} {x : ℕ → Ω → JointStrategy N m}
    {v vHat : ℕ → Ω → Fin N → StrategySpace m} {ν : Fin N → ℝ}
    (hmodel : StochasticAlgModel P ℱ X f h W α lam d ψ law ξ qSample x v vHat ν)
    (k : ℕ) (i : Fin N) :
    AEStronglyMeasurable (fun ω ↦ vHat (k + 1) ω i) P := by
  rcases eq_or_ne k 0 with rfl | hk0
  · have heq : (fun ω ↦ vHat 1 ω i) = fun ω ↦ vHat 2 ω i :=
      funext fun ω ↦ congrFun (hmodel.traj ω).init_vHat i
    rw [zero_add, heq]
    exact ((hmodel.vHat_adapted 1 le_rfl i).mono (ℱ.le 1)).aestronglyMeasurable
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    exact ((hmodel.vHat_adapted k hk i).mono (ℱ.le k)).aestronglyMeasurable

theorem StochasticAlgModel.memLp_x_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {h : StrategySpace m → ℝ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam : ℕ → ℝ}
    {d : Fin N → ℕ}
    {ψ : ∀ i : Fin N, StrategySpace m → StrategySpace m → EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {law : ∀ i : Fin N, Measure (EuclideanSpace ℝ (Fin (d i)))}
    {ξ : ℕ → ∀ i : Fin N, Ω → EuclideanSpace ℝ (Fin (d i))}
    {qSample : ℕ → Ω → Fin N → StrategySpace m} {x : ℕ → Ω → JointStrategy N m}
    {v vHat : ℕ → Ω → Fin N → StrategySpace m} {ν : Fin N → ℝ}
    (hmodel : StochasticAlgModel P ℱ X f h W α lam d ψ law ξ qSample x v vHat ν)
    (hgame : IsValidPayoffGame X f) (hh_diff : ContDiff ℝ 1 h)
    {k : ℕ} (_hk : 1 ≤ k) (xStar : JointStrategy N m) :
    MemLp (fun ω ↦ x k ω - xStar) 2 P := by
  have haes : AEStronglyMeasurable (fun ω ↦ x k ω - xStar) P :=
    (hmodel.aestronglyMeasurable_x k).sub aestronglyMeasurable_const
  let g : JointStrategy N m → ℝ := fun z ↦ ‖z - xStar‖
  have hg_cont : Continuous g := (continuous_id.sub continuous_const).norm
  have hcomp := isCompact_jointStrategySet hgame.compact
  obtain ⟨M₁, hM₁⟩ := (hcomp.image hg_cont).bddAbove
  refine MemLp.of_bound haes (max M₁ 0) (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hx_mem := algTrajectory_mem_jointStrategySet (hmodel.traj ω) hgame hh_diff k
  exact (hM₁ ⟨x k ω, hx_mem, rfl⟩).trans (le_max_left _ _)

/-- Orthogonality $\mathbb{E}[\langle \bm{\zeta}_k, \mathbf{x}_k - \mathbf{x}^* \rangle] = 0$
for all $k \ge 1$. -/
theorem StochasticAlgModel.integral_inner_gradNoise_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {h : StrategySpace m → ℝ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam : ℕ → ℝ}
    {d : Fin N → ℕ}
    {ψ : ∀ i : Fin N, StrategySpace m → StrategySpace m → EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {law : ∀ i : Fin N, Measure (EuclideanSpace ℝ (Fin (d i)))}
    {ξ : ℕ → ∀ i : Fin N, Ω → EuclideanSpace ℝ (Fin (d i))}
    {qSample : ℕ → Ω → Fin N → StrategySpace m} {x : ℕ → Ω → JointStrategy N m}
    {v vHat : ℕ → Ω → Fin N → StrategySpace m} {ν : Fin N → ℝ}
    (hmodel : StochasticAlgModel P ℱ X f h W α lam d ψ law ξ qSample x v vHat ν)
    (hgame : IsValidPayoffGame X f) (hh_diff : ContDiff ℝ 1 h)
    {k : ℕ} (hk : 1 ≤ k) (xStar : JointStrategy N m) :
    ∫ ω, inner ℝ (gradNoise f (fun r ↦ x r ω) (fun r i ↦ vHat r ω i)
        (fun r i ↦ qSample r ω i) k) (x k ω - xStar) ∂P = 0 := by
  have hζ_mem := hmodel.memLp_gradNoise hgame hh_diff k
  have hx_mem := hmodel.memLp_x_sub hgame hh_diff hk xStar
  have hint : Integrable (fun ω ↦ inner ℝ (gradNoise f (fun r ↦ x r ω)
      (fun r i ↦ vHat r ω i) (fun r i ↦ qSample r ω i) k) (x k ω - xStar)) P :=
    hζ_mem.integrable_inner hx_mem
  have hx_sm : StronglyMeasurable[ℱ k] (fun ω ↦ x k ω - xStar) :=
    (hmodel.x_adapted k hk).sub stronglyMeasurable_const
  have hce := condExp_bilin_of_stronglyMeasurable_right (innerSL ℝ) hx_sm hint
    (hζ_mem.integrable one_le_two)
  have hzero := hmodel.noise_condExp_zero hgame hh_diff hk
  rw [← integral_condExp (ℱ.le k)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hce, hzero] with ω hω1 hω2
  change P[fun ω' ↦ (innerSL ℝ) (gradNoise f (fun r ↦ x r ω') (fun r i ↦ vHat r ω' i)
      (fun r i ↦ qSample r ω' i) k) (x k ω' - xStar) | ℱ k] ω = 0
  rw [hω1]
  simp [hω2]

/-- Integrability of the consensus tracking error $\varepsilon_k$ for all $k \ge 1$. -/
theorem integrable_consensusError {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {h : StrategySpace m → ℝ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam : ℕ → ℝ}
    {d : Fin N → ℕ}
    {ψ : ∀ i : Fin N, StrategySpace m → StrategySpace m → EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {law : ∀ i : Fin N, Measure (EuclideanSpace ℝ (Fin (d i)))}
    {ξ : ℕ → ∀ i : Fin N, Ω → EuclideanSpace ℝ (Fin (d i))}
    {qSample : ℕ → Ω → Fin N → StrategySpace m} {x : ℕ → Ω → JointStrategy N m}
    {v vHat : ℕ → Ω → Fin N → StrategySpace m} {ν : Fin N → ℝ}
    {L η R : ℝ} {B : ℕ} {Lf : Fin N → ℝ}
    (hmodel : StochasticAlgModel P ℱ X f h W α lam d ψ law ξ qSample x v vHat ν)
    (hgraph : IsValidGraphSequence W η B) (hself : ∀ k i, η ≤ W k i i)
    (hgame : IsValidPayoffGame X f) (hlip : IsLipschitzGame X f L Lf R)
    (hh_diff : ContDiff ℝ 1 h)
    {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω ↦ consensusError X Lf (fun r ↦ x r ω) (fun r i ↦ vHat r ω i) k) P := by
  have hv_aes : ∀ r ≥ 1, ∀ i, AEStronglyMeasurable (fun ω ↦ vHat r ω i) P := by
    intro r hr i
    have heq : (r - 1) + 1 = r := Nat.sub_add_cancel hr
    simpa only [heq] using hmodel.aestronglyMeasurable_vHat (r - 1) i
  have hx_agg : ∀ r, AEStronglyMeasurable (fun ω ↦ strategyAggregate (x r ω)) P := by
    intro r
    simp only [strategyAggregate_def]
    exact aestronglyMeasurable_finset_sum (Finset.univ : Finset (Fin N))
      (fun j ω ↦ x r ω j) fun j _ ↦
      (PiLp.continuous_apply 2 (fun _ : Fin N ↦ StrategySpace m) j).comp_aestronglyMeasurable
        (hmodel.aestronglyMeasurable_x r)
  have haes : AEStronglyMeasurable (fun ω ↦
      consensusError X Lf (fun r ↦ x r ω) (fun r i ↦ vHat r ω i) k) P := by
    simp only [consensusError_def]
    refine aestronglyMeasurable_const.mul
      (aestronglyMeasurable_finset_sum (Finset.univ : Finset (Fin N))
        (fun i ω ↦ Lf i * playerBound (X i) *
          (‖(N : ℝ) • vHat (k + 1) ω i - strategyAggregate (x k ω)‖ +
            ‖(N : ℝ) • vHat k ω i - strategyAggregate (x (k - 1) ω)‖)) fun i _ ↦ ?_)
    have h1 : AEStronglyMeasurable (fun ω ↦
        ‖(N : ℝ) • vHat (k + 1) ω i - strategyAggregate (x k ω)‖) P :=
      (((hv_aes (k + 1) (by omega) i).const_smul (N : ℝ)).sub (hx_agg k)).norm
    have h2 : AEStronglyMeasurable (fun ω ↦
        ‖(N : ℝ) • vHat k ω i - strategyAggregate (x (k - 1) ω)‖) P :=
      (((hv_aes k hk i).const_smul (N : ℝ)).sub (hx_agg (k - 1))).norm
    exact aestronglyMeasurable_const.mul (h1.add h2)
  obtain ⟨Cbd, hCbd_def⟩ : ∃ Cbd, Cbd =
      4 * (N : ℝ) * consensusConstant N η B (totalStrategyBound X) *
        ∑ i : Fin N, Lf i * playerBound (X i) := ⟨_, rfl⟩
  refine Integrable.of_bound haes (max |Cbd| 0) (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hnn := consensusError_nonneg hgame hlip (fun r ↦ x r ω) (fun r i ↦ vHat r ω i) k
  have hcons_ω : ∀ r i, ‖(N : ℝ) • vHat (r + 1) ω i - strategyAggregate (x r ω)‖ ≤
      (N : ℝ) * consensusConstant N η B (totalStrategyBound X) :=
    fun r i ↦
      norm_nsmul_vHat_sub_strategyAggregate_le (hmodel.traj ω) hgraph hself hgame hh_diff r i
  have hle : consensusError X Lf (fun r ↦ x r ω) (fun r i ↦ vHat r ω i) k ≤ Cbd := by
    rw [hCbd_def]
    exact consensusError_le hgame hlip hk hcons_ω
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hle.trans ((le_abs_self Cbd).trans (le_max_left _ _))

end StochasticOracle

end Papers.arxiv_2205_07003
