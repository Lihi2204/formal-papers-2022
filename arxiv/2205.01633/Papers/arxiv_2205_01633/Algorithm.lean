/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spyridon Pougkakiotis, Dionysis Kalogerias,
   "A Zeroth-Order Proximal Stochastic Gradient Method for Weakly Convex Stochastic
   Optimization", arXiv:2205.01633, https://arxiv.org/abs/2205.01633, DOI:
   https://doi.org/10.1137/22m1494270. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2205_01633.GaussianSmoothingBridge

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Independence.Integration

/-!
# Algorithm Z-ProxSG, Stochastic Process Assumptions, and Auxiliary Proximal Representation

Algorithm `Z-ProxSG`, natural filtration, randomized return law, stochastic process assumptions
(`IsZProxSGProcess`), independence infrastructure, `[Nontrivial]` witnesses, repaired auxiliary
proximal representation for `Optimization.expectedObjective`, and the erratum counterexample for
the unhatted-gradient typo of Spyridon Pougkakiotis and Dionysios S. Kalogerias, *A Zeroth-order
Proximal Stochastic Gradient Method for Weakly Convex Stochastic Optimization* (`arXiv:2205.01633`).

## Main declarations

* **Algorithm Z-ProxSG, natural filtration, and randomized return law**:
  `Papers.«arxiv-2205.01633».zProxSGEst`, `Papers.«arxiv-2205.01633».zProxSGStep`,
  `Papers.«arxiv-2205.01633».zProxSGIterate`, `Papers.«arxiv-2205.01633».zProxSGFiltration`,
  `Papers.«arxiv-2205.01633».zProxSGFiltration_le`,
  `Papers.«arxiv-2205.01633».measurable_zProxSGStep_uncurry`,
  `Papers.«arxiv-2205.01633».measurable_zProxSGIterate`,
  `Papers.«arxiv-2205.01633».zProxSGWeight`, `Papers.«arxiv-2205.01633».zProxSGIndexMeasure`,
  `Papers.«arxiv-2205.01633».isProbabilityMeasure_zProxSGIndexMeasure`,
  `Papers.«arxiv-2205.01633».integral_prod_zProxSGIndexMeasure_eq_sum`.
* **Stochastic process assumptions & independence infrastructure**:
  `Papers.«arxiv-2205.01633».IsZProxSGProcess`,
  `Papers.«arxiv-2205.01633».IsZProxSGProcess.iIndep_sumElim`,
  `Papers.«arxiv-2205.01633».IsZProxSGProcess.indepFun_U_xi`,
  `Papers.«arxiv-2205.01633».IsZProxSGProcess.indep_pair_zProxSGFiltration`,
  `Papers.«arxiv-2205.01633».IsZProxSGProcess.map_pair_eq_prod`,
  `Papers.«arxiv-2205.01633».exists_nontrivial_isZProxSGProcess`,
  `Papers.«arxiv-2205.01633».exists_nontrivial_not_isZProxSGProcess`.
* **Auxiliary proximal representation and erratum counterexample**:
  `Papers.«arxiv-2205.01633».proximalMap_compositeObj_eq_proximalMap_r`,
  `Papers.«arxiv-2205.01633».xhat_eq_proximalMap_r_gaussianSmoothed`,
  `Papers.«arxiv-2205.01633».exists_xhat_prox_typo_counterexample`.

## Source correspondence

Anchored to `arXiv:2205.01633`:
* `\label{Assumption: final assumption}` (Section 3, line 220):
  `IsZProxSGProcess`, `IsZProxSGProcess.iIndep_sumElim`, `IsZProxSGProcess.indepFun_U_xi`,
  `IsZProxSGProcess.indep_pair_zProxSGFiltration`, `IsZProxSGProcess.map_pair_eq_prod`,
  `exists_nontrivial_isZProxSGProcess`, `exists_nontrivial_not_isZProxSGProcess`.
* `\label{Algorithm: Z-ProxSG}` (Section 3, lines 231–245):
  `zProxSGEst`, `zProxSGStep`, `zProxSGIterate`, `zProxSGFiltration`, `measurable_zProxSGIterate`,
  `zProxSGWeight`, `zProxSGIndexMeasure`, `isProbabilityMeasure_zProxSGIndexMeasure`,
  `integral_prod_zProxSGIndexMeasure_eq_sum`.
* `\label{lemma: x_hat prox representation w.r.t. r}` (lines 249–255) &
  `\label{Appendix: proof of lemma x_hat prox representation w.r.t. r}` (lines 556–566):
  `proximalMap_compositeObj_eq_proximalMap_r`, `xhat_eq_proximalMap_r_gaussianSmoothed`,
  `exists_xhat_prox_typo_counterexample`.

## Formalization notes

1. **Unhatted gradient typo in `\label{lemma: x_hat prox representation w.r.t. r}` (lines 251 &
   562)**:
   Both the statement (line 251) and the final line of Appendix A.1 (line 562) write
   $\hat{x}_t = \mathrm{prox}_{\alpha_t r}(\alpha_t \bar{\rho} x_t - \alpha_t \nabla f_\mu(x_t) +
   \delta_t \hat{x}_t)$ with unhatted $\nabla f_\mu(x_t)$, even though the immediately preceding
   display in Appendix A.1 (line 561) derives the identity with $\nabla f_\mu(\hat{x}_t)$ and the
   proof of `\label{lemma: descent property of iterates}` (line 266) uses $\nabla f_\mu(\hat{x}_t)$.
   The unhatted statement fails under all standing assumptions of Section 3 (`IsZProxSGProcess`,
   including global pathwise `1`-Lipschitzness and genuine nonconvexity) for every dimension
   $n \ge 1$ and smoothing scale $\mu > 0$: taking $F(z, \xi) = -\sqrt{z_0^2 + 1}$, $C \equiv 1$,
   $r \equiv 0$, $\rho = 1$, $\bar{\rho} = 2$, $\alpha_t \equiv \frac{1}{2}$ ($\delta_t \equiv 0$),
   and $x_0 = e_0$, the smoothed gradient $\nabla f_\mu(z) = -h(z_0) e_0$ has strictly increasing
   odd coefficient $h$ (`0 < h(1)`), forcing $\nabla f_\mu(\hat{x}_0) \ne \nabla f_\mu(x_0)$ and
   hence $\hat{x}_0 \ne \mathrm{prox}_{\alpha_0 r}(\alpha_0 \bar{\rho} x_0 -
   \alpha_0 \nabla f_\mu(x_0) + \delta_0 \hat{x}_0)$, as certified in
   `exists_xhat_prox_typo_counterexample`. The true identity with $\nabla f_\mu(\hat{x}_t)$ is
   proved in `proximalMap_compositeObj_eq_proximalMap_r` and
   `xhat_eq_proximalMap_r_gaussianSmoothed`.
-/

@[expose] public section
noncomputable section

open Filter Finset InnerProductSpace MeasureTheory Metric NonsmoothOptimization
  ProbabilityTheory Real Set TauCeti.Probability Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

namespace Papers.arxiv_2205_01633

/-! ### 1. Algorithm Z-ProxSG, Natural Filtration, and Randomized Return Law -/

section AlgorithmDefs

/-- Stochastic one-point zeroth-order gradient estimator
`G(x, u, z) = μ⁻¹ • (F (x + μ • u) z - F x z) • u` (evaluating to `0` at `μ = 0`). -/
def zProxSGEst {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → Ξ → ℝ) (μ : ℝ) (x u : E) (z : Ξ) : E :=
  μ⁻¹ • (F (x + μ • u) z - F x z) • u

/-- Definitional unfolding of `Papers.«arxiv-2205.01633».zProxSGEst`. -/
theorem zProxSGEst_def {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → Ξ → ℝ) (μ : ℝ) (x u : E) (z : Ξ) :
    zProxSGEst F μ x u z = μ⁻¹ • (F (x + μ • u) z - F x z) • u := rfl

@[simp, grind =]
theorem zProxSGEst_apply {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → Ξ → ℝ) (μ : ℝ) (x u : E) (z : Ξ) :
    zProxSGEst F μ x u z = μ⁻¹ • (F (x + μ • u) z - F x z) • u := rfl

/-- Deterministic one-step update map of Z-ProxSG:
`zProxSGStep F r μ α x u z = prox_{α r}(x - α • zProxSGEst F μ x u z)`. -/
def zProxSGStep {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → Ξ → ℝ) (r : E → EReal) (μ : ℝ) (α : ℝ≥0) (x u : E) (z : Ξ) : E :=
  TauCeti.proximalMap r α (x - (α : ℝ) • zProxSGEst F μ x u z)

/-- Definitional unfolding of `Papers.«arxiv-2205.01633».zProxSGStep`. -/
theorem zProxSGStep_def {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → Ξ → ℝ) (r : E → EReal) (μ : ℝ) (α : ℝ≥0) (x u : E) (z : Ξ) :
    zProxSGStep F r μ α x u z = TauCeti.proximalMap r α (x - (α : ℝ) • zProxSGEst F μ x u z) :=
  rfl

@[simp, grind =]
theorem zProxSGStep_apply {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → Ξ → ℝ) (r : E → EReal) (μ : ℝ) (α : ℝ≥0) (x u : E) (z : Ξ) :
    zProxSGStep F r μ α x u z = TauCeti.proximalMap r α (x - (α : ℝ) • zProxSGEst F μ x u z) :=
  rfl

/-- Recursive iterate sequence `{x_t}_{t ≥ 0}` of Z-ProxSG driven by step sizes `α`, initial point
`x₀`, Gaussian directions `U`, and sample sequence `ξ`. -/
def zProxSGIterate {E Ω Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → Ξ → ℝ) (r : E → EReal) (μ : ℝ) (α : ℕ → ℝ≥0) (x₀ : E)
    (U : ℕ → Ω → E) (ξ : ℕ → Ω → Ξ) : ℕ → Ω → E
  | 0 => fun _ ↦ x₀
  | t + 1 => fun ω ↦
      zProxSGStep F r μ (α t) (zProxSGIterate F r μ α x₀ U ξ t ω) (U t ω) (ξ t ω)

@[simp, grind =]
theorem zProxSGIterate_zero {E Ω Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → Ξ → ℝ) (r : E → EReal) (μ : ℝ) (α : ℕ → ℝ≥0) (x₀ : E)
    (U : ℕ → Ω → E) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    zProxSGIterate F r μ α x₀ U ξ 0 ω = x₀ := rfl

@[simp, grind =]
theorem zProxSGIterate_succ {E Ω Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → Ξ → ℝ) (r : E → EReal) (μ : ℝ) (α : ℕ → ℝ≥0) (x₀ : E)
    (U : ℕ → Ω → E) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    zProxSGIterate F r μ α x₀ U ξ (t + 1) ω =
      zProxSGStep F r μ (α t) (zProxSGIterate F r μ α x₀ U ξ t ω) (U t ω) (ξ t ω) := rfl

/-- Natural filtration `ℱ_t = σ(U_0, ξ_0, …, U_{t-1}, ξ_{t-1})` generated by the stochastic oracle
history strictly prior to iteration `t` (with `ℱ_0 = ⊥`). -/
@[instance_reducible]
def zProxSGFiltration {E Ω Ξ : Type*} [MeasurableSpace E] [MeasurableSpace Ξ]
    (U : ℕ → Ω → E) (ξ : ℕ → Ω → Ξ) : ℕ → MeasurableSpace Ω
  | 0 => ⊥
  | t + 1 =>
      zProxSGFiltration U ξ t ⊔
        (MeasurableSpace.comap (U t) inferInstance ⊔ MeasurableSpace.comap (ξ t) inferInstance)

@[simp, grind =]
theorem zProxSGFiltration_zero {E Ω Ξ : Type*} [MeasurableSpace E] [MeasurableSpace Ξ]
    (U : ℕ → Ω → E) (ξ : ℕ → Ω → Ξ) : zProxSGFiltration U ξ 0 = ⊥ := rfl

@[simp, grind =]
theorem zProxSGFiltration_succ {E Ω Ξ : Type*} [MeasurableSpace E] [MeasurableSpace Ξ]
    (U : ℕ → Ω → E) (ξ : ℕ → Ω → Ξ) (t : ℕ) :
    zProxSGFiltration U ξ (t + 1) = zProxSGFiltration U ξ t ⊔
      (MeasurableSpace.comap (U t) inferInstance ⊔ MeasurableSpace.comap (ξ t) inferInstance) :=
  rfl

/-- Every σ-algebra in `zProxSGFiltration U ξ` is a sub-σ-algebra of the ambient `MeasurableSpace Ω`
whenever each `U i` and `ξ i` is measurable. -/
theorem zProxSGFiltration_le {E Ω Ξ : Type*} [MeasurableSpace E] [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {U : ℕ → Ω → E} {ξ : ℕ → Ω → Ξ}
    (hU : ∀ i, Measurable (U i)) (hξ : ∀ i, Measurable (ξ i)) (t : ℕ) :
    zProxSGFiltration U ξ t ≤ mΩ := by
  induction t with
  | zero => exact bot_le
  | succ t ih => exact sup_le ih (sup_le (hU t).comap_le (hξ t).comap_le)

/-- Joint measurability of `(x, (u, z)) ↦ zProxSGStep F r μ α x u z` whenever `F` is jointly
measurable, `IsClosedConvexProper r`, and `0 < α`. -/
theorem measurable_zProxSGStep_uncurry {E Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ]
    {F : E → Ξ → ℝ} {r : E → EReal} (hF : Measurable (Function.uncurry F))
    (hr : IsClosedConvexProper r) (μ : ℝ) {α : ℝ≥0} (hα : 0 < α) :
    Measurable (fun p : E × (E × Ξ) ↦ zProxSGStep F r μ α p.1 p.2.1 p.2.2) := by
  have hprox := (TauCeti.lipschitzWith_proximalMap hr.isProper hr.convex_epigraph
    hr.lowerSemicontinuous hα).continuous.measurable
  have hm_u : Measurable (fun p : E × (E × Ξ) ↦ p.2.1) := measurable_fst.comp measurable_snd
  have hm_z : Measurable (fun p : E × (E × Ξ) ↦ p.2.2) := measurable_snd.comp measurable_snd
  have hm_F1 := hF.comp ((measurable_fst.add (hm_u.const_smul μ)).prodMk hm_z)
  have hm_F2 := hF.comp (measurable_fst.prodMk hm_z)
  exact hprox.comp
    (measurable_fst.sub ((((hm_F1.sub hm_F2).smul hm_u).const_smul μ⁻¹).const_smul (α : ℝ)))

/-- **Adaptedness of Z-ProxSG iterates**: for each `t : ℕ`, `zProxSGIterate ... t` is measurable
with respect to `zProxSGFiltration U ξ t` whenever `F` is jointly measurable,
`IsClosedConvexProper r`, and `0 < α k` for all `k`. -/
theorem measurable_zProxSGIterate {E Ω Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ]
    {F : E → Ξ → ℝ} {r : E → EReal} (hF : Measurable (Function.uncurry F))
    (hr : IsClosedConvexProper r) (μ : ℝ) {α : ℕ → ℝ≥0} (hα : ∀ k, 0 < α k)
    (x₀ : E) (U : ℕ → Ω → E) (ξ : ℕ → Ω → Ξ) (t : ℕ) :
    Measurable[zProxSGFiltration U ξ t] (zProxSGIterate F r μ α x₀ U ξ t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
      exact (measurable_zProxSGStep_uncurry hF hr μ (hα t)).comp
        ((ih.mono le_sup_left le_rfl).prodMk
          (((Measurable.of_comap_le le_rfl).mono (le_sup_left.trans le_sup_right) le_rfl).prodMk
            ((Measurable.of_comap_le le_rfl).mono (le_sup_right.trans le_sup_right) le_rfl)))

/-- Step-size sampling weight `w_t = α_t / ∑_{i=0}^T α_i` for the randomized return index `t*`. -/
def zProxSGWeight (α : ℕ → ℝ≥0) (T t : ℕ) : ℝ :=
  (α t : ℝ) / ∑ i ∈ Finset.range (T + 1), (α i : ℝ)

/-- Definitional unfolding of `Papers.«arxiv-2205.01633».zProxSGWeight`. -/
theorem zProxSGWeight_def (α : ℕ → ℝ≥0) (T t : ℕ) :
    zProxSGWeight α T t = (α t : ℝ) / ∑ i ∈ Finset.range (T + 1), (α i : ℝ) := rfl

@[simp, grind =]
theorem zProxSGWeight_apply (α : ℕ → ℝ≥0) (T t : ℕ) :
    zProxSGWeight α T t = (α t : ℝ) / ∑ i ∈ Finset.range (T + 1), (α i : ℝ) := rfl

/-- Every sampling weight `zProxSGWeight α T t` is nonnegative. -/
theorem zProxSGWeight_nonneg (α : ℕ → ℝ≥0) (T t : ℕ) : 0 ≤ zProxSGWeight α T t :=
  div_nonneg (α t).coe_nonneg (Finset.sum_nonneg fun _ _ ↦ (α _).coe_nonneg)

/-- The sampling weights over `t ∈ {0, …, T}` sum to `1` whenever `0 < ∑_{i=0}^T α_i`. -/
theorem sum_zProxSGWeight_eq_one {α : ℕ → ℝ≥0} {T : ℕ}
    (hsum : 0 < ∑ i ∈ Finset.range (T + 1), (α i : ℝ)) :
    ∑ t ∈ Finset.range (T + 1), zProxSGWeight α T t = 1 := by
  simp_rw [zProxSGWeight_apply, ← Finset.sum_div]; exact div_self hsum.ne'

/-- Discrete distribution of the randomized return index `t* ∈ {0, …, T}` with
`ℙ(t* = t) = zProxSGWeight α T t`. -/
def zProxSGIndexMeasure (α : ℕ → ℝ≥0) (T : ℕ) : Measure ℕ :=
  ∑ t ∈ Finset.range (T + 1), ENNReal.ofReal (zProxSGWeight α T t) • Measure.dirac t

/-- Definitional unfolding of `Papers.«arxiv-2205.01633».zProxSGIndexMeasure`. -/
theorem zProxSGIndexMeasure_def (α : ℕ → ℝ≥0) (T : ℕ) :
    zProxSGIndexMeasure α T =
      ∑ t ∈ Finset.range (T + 1), ENNReal.ofReal (zProxSGWeight α T t) • Measure.dirac t := rfl

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]

/-- Whenever `0 < ∑_{i=0}^T α_i`, `zProxSGIndexMeasure α T` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_zProxSGIndexMeasure {α : ℕ → ℝ≥0} {T : ℕ}
    (hsum : 0 < ∑ i ∈ Finset.range (T + 1), (α i : ℝ)) :
    IsProbabilityMeasure (zProxSGIndexMeasure α T) := by
  refine ⟨?_⟩
  rw [zProxSGIndexMeasure_def, finset_sum_measure_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ zProxSGWeight_nonneg α T t),
    sum_zProxSGWeight_eq_one hsum, ENNReal.ofReal_one]

/-- Exact product-space expectation identity for the randomized return point
`(ω, k) ↦ zProxSGIterate ... k ω` under `P.prod (zProxSGIndexMeasure α T)`. -/
theorem integral_prod_zProxSGIndexMeasure_eq_sum {E Ω Ξ G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {P : Measure Ω} [SigmaFinite P]
    {F : E → Ξ → ℝ} {r : E → EReal} {μ : ℝ} {α : ℕ → ℝ≥0} {x₀ : E}
    {U : ℕ → Ω → E} {ξ : ℕ → Ω → Ξ} {T : ℕ}
    (hsum : 0 < ∑ i ∈ Finset.range (T + 1), (α i : ℝ)) {ψ : E → G}
    (hint : ∀ t ∈ Finset.range (T + 1),
      Integrable (fun ω ↦ ψ (zProxSGIterate F r μ α x₀ U ξ t ω)) P) :
    ∫ p : Ω × ℕ, ψ (zProxSGIterate F r μ α x₀ U ξ p.2 p.1) ∂(P.prod (zProxSGIndexMeasure α T)) =
      ∑ t ∈ Finset.range (T + 1),
        zProxSGWeight α T t • ∫ ω, ψ (zProxSGIterate F r μ α x₀ U ξ t ω) ∂P := by
  have hm_pair (t : ℕ) : Measurable (fun ω : Ω ↦ (ω, t)) := measurable_id.prodMk measurable_const
  have hmap_dirac (t : ℕ) : P.map (fun ω : Ω ↦ (ω, t)) = P.prod (Measure.dirac t) := by
    refine (Measure.prod_eq fun s u hs hu ↦ ?_).symm
    rw [Measure.map_apply (hm_pair t) (MeasurableSet.prod hs hu)]
    by_cases htu : t ∈ u
    · rw [Measure.dirac_apply' _ hu, Set.indicator_of_mem htu, Pi.one_apply, mul_one]
      congr 1; ext ω; simp [htu]
    · rw [Measure.dirac_apply' _ hu, Set.indicator_of_notMem htu, mul_zero,
        show (fun ω : Ω ↦ (ω, t)) ⁻¹' (s ×ˢ u) = ∅ by ext ω; simp [htu], measure_empty]
  have hae_snd (t : ℕ) : ∀ᵐ p : Ω × ℕ ∂P.prod (Measure.dirac t), p.2 = t := by
    rw [← hmap_dirac t, ae_map_iff (hm_pair t).aemeasurable
      (measurableSet_eq_fun measurable_snd measurable_const)]
    exact Eventually.of_forall fun _ ↦ rfl
  have hprod_eq : P.prod (zProxSGIndexMeasure α T) =
      ∑ t ∈ Finset.range (T + 1),
        ENNReal.ofReal (zProxSGWeight α T t) • P.prod (Measure.dirac t) := by
    have : IsProbabilityMeasure (zProxSGIndexMeasure α T) :=
      isProbabilityMeasure_zProxSGIndexMeasure hsum
    refine Measure.prod_eq fun s u hs hu ↦ ?_
    rw [zProxSGIndexMeasure_def, finset_sum_measure_apply, finset_sum_measure_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.prod_prod]; ring
  have hasm_fst (t : ℕ) (ht : t ∈ Finset.range (T + 1)) :
      AEStronglyMeasurable (fun p : Ω × ℕ ↦ ψ (zProxSGIterate F r μ α x₀ U ξ t p.1))
        (P.map (fun ω : Ω ↦ (ω, t))) := by
    have hfst : (P.map (fun ω : Ω ↦ (ω, t))).map Prod.fst = P := by
      rw [Measure.map_map measurable_fst (hm_pair t)]; exact Measure.map_id
    exact ((hint t ht).aestronglyMeasurable.mono_measure hfst.le).comp_measurable measurable_fst
  have hterm_int (t : ℕ) (ht : t ∈ Finset.range (T + 1)) :
      Integrable (fun p : Ω × ℕ ↦ ψ (zProxSGIterate F r μ α x₀ U ξ p.2 p.1))
        (P.prod (Measure.dirac t)) :=
    (hmap_dirac t ▸ (integrable_map_measure (hasm_fst t ht) (hm_pair t).aemeasurable).2
      (hint t ht)).congr ((hae_snd t).mono fun p hp ↦ by simp [hp])
  rw [hprod_eq, integral_finsetSum_measure
    (fun t ht ↦ (hterm_int t ht).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (zProxSGWeight_nonneg α T t)]
  congr 1
  calc ∫ p : Ω × ℕ, ψ (zProxSGIterate F r μ α x₀ U ξ p.2 p.1) ∂P.prod (Measure.dirac t)
      = ∫ p : Ω × ℕ, ψ (zProxSGIterate F r μ α x₀ U ξ t p.1) ∂P.prod (Measure.dirac t) :=
          integral_congr_ae ((hae_snd t).mono fun p hp ↦ by simp [hp])
    _ = ∫ p : Ω × ℕ, ψ (zProxSGIterate F r μ α x₀ U ξ t p.1) ∂P.map (fun ω ↦ (ω, t)) := by
          rw [hmap_dirac t]
    _ = ∫ ω, ψ (zProxSGIterate F r μ α x₀ U ξ t ω) ∂P :=
          integral_map (hm_pair t).aemeasurable (hasm_fst t ht)

end AlgorithmDefs

/-! ### 2. Stochastic Process Assumptions and Independence Infrastructure -/

section ZProxSGProcess

variable {E Ω Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- Stochastic process assumptions for Z-ProxSG: `IsStochasticWeaklyConvex P F (ξ 0) ρ C`,
`IsClosedConvexProper r`, measurable i.i.d. standard Gaussian `{U_t}`, measurable i.i.d. `{ξ_t}`,
and process-level independence of `U` and `ξ`. -/
def IsZProxSGProcess (P : Measure Ω) (F : E → Ξ → ℝ) (r : E → EReal) (ρ : ℝ) (C : Ξ → ℝ)
    (U : ℕ → Ω → E) (ξ : ℕ → Ω → Ξ) : Prop :=
  IsStochasticWeaklyConvex P F (ξ 0) ρ C ∧ IsClosedConvexProper r ∧
    (∀ t : ℕ, Measurable (U t)) ∧ (∀ t : ℕ, Measurable (ξ t)) ∧
    (∀ t : ℕ, HasLaw (U t) (stdGaussian E) P) ∧ iIndepFun U P ∧
    (∀ t : ℕ, IdentDistrib (ξ t) (ξ 0) P P) ∧ iIndepFun ξ P ∧
    IndepFun (fun ω t ↦ U t ω) (fun ω t ↦ ξ t ω) P

/-- Definitional unfolding of `Papers.«arxiv-2205.01633».IsZProxSGProcess`. -/
theorem isZProxSGProcess_def (P : Measure Ω) (F : E → Ξ → ℝ) (r : E → EReal) (ρ : ℝ) (C : Ξ → ℝ)
    (U : ℕ → Ω → E) (ξ : ℕ → Ω → Ξ) :
    IsZProxSGProcess P F r ρ C U ξ =
      (IsStochasticWeaklyConvex P F (ξ 0) ρ C ∧ IsClosedConvexProper r ∧
        (∀ t : ℕ, Measurable (U t)) ∧ (∀ t : ℕ, Measurable (ξ t)) ∧
        (∀ t : ℕ, HasLaw (U t) (stdGaussian E) P) ∧ iIndepFun U P ∧
        (∀ t : ℕ, IdentDistrib (ξ t) (ξ 0) P P) ∧ iIndepFun ξ P ∧
        IndepFun (fun ω t ↦ U t ω) (fun ω t ↦ ξ t ω) P) := rfl

@[simp, grind =]
theorem isZProxSGProcess_iff {P : Measure Ω} {F : E → Ξ → ℝ} {r : E → EReal} {ρ : ℝ} {C : Ξ → ℝ}
    {U : ℕ → Ω → E} {ξ : ℕ → Ω → Ξ} :
    IsZProxSGProcess P F r ρ C U ξ ↔
      IsStochasticWeaklyConvex P F (ξ 0) ρ C ∧ IsClosedConvexProper r ∧
        (∀ t : ℕ, Measurable (U t)) ∧ (∀ t : ℕ, Measurable (ξ t)) ∧
        (∀ t : ℕ, HasLaw (U t) (stdGaussian E) P) ∧ iIndepFun U P ∧
        (∀ t : ℕ, IdentDistrib (ξ t) (ξ 0) P P) ∧ iIndepFun ξ P ∧
        IndepFun (fun ω t ↦ U t ω) (fun ω t ↦ ξ t ω) P := Iff.rfl

section Accessors
variable {P : Measure Ω} {F : E → Ξ → ℝ} {r : E → EReal} {ρ : ℝ} {C : Ξ → ℝ}
  {U : ℕ → Ω → E} {ξ : ℕ → Ω → Ξ}

/-- Extract `IsStochasticWeaklyConvex P F (ξ 0) ρ C` from `IsZProxSGProcess`. -/
theorem IsZProxSGProcess.isStochasticWeaklyConvex_zero (h : IsZProxSGProcess P F r ρ C U ξ) :
    IsStochasticWeaklyConvex P F (ξ 0) ρ C := h.1
/-- Extract `IsClosedConvexProper r` from `IsZProxSGProcess`. -/
theorem IsZProxSGProcess.isClosedConvexProper_r (h : IsZProxSGProcess P F r ρ C U ξ) :
    IsClosedConvexProper r := h.2.1
/-- Measurability of each Gaussian direction `U t` under `IsZProxSGProcess`. -/
theorem IsZProxSGProcess.measurable_U (h : IsZProxSGProcess P F r ρ C U ξ) (t : ℕ) :
    Measurable (U t) := h.2.2.1 t
/-- Measurability of each sample `ξ t` under `IsZProxSGProcess`. -/
theorem IsZProxSGProcess.measurable_xi (h : IsZProxSGProcess P F r ρ C U ξ) (t : ℕ) :
    Measurable (ξ t) := h.2.2.2.1 t
/-- Standard Gaussian law of each `U t` under `IsZProxSGProcess`. -/
theorem IsZProxSGProcess.hasLaw_U (h : IsZProxSGProcess P F r ρ C U ξ) (t : ℕ) :
    HasLaw (U t) (stdGaussian E) P := h.2.2.2.2.1 t
/-- Mutual independence of the Gaussian sequence `U` under `IsZProxSGProcess`. -/
theorem IsZProxSGProcess.iIndepFun_U (h : IsZProxSGProcess P F r ρ C U ξ) : iIndepFun U P :=
  h.2.2.2.2.2.1
/-- Identical distribution of each `ξ t` with `ξ 0` under `IsZProxSGProcess`. -/
theorem IsZProxSGProcess.identDistrib_xi (h : IsZProxSGProcess P F r ρ C U ξ) (t : ℕ) :
    IdentDistrib (ξ t) (ξ 0) P P := h.2.2.2.2.2.2.1 t
/-- Mutual independence of the sample sequence `ξ` under `IsZProxSGProcess`. -/
theorem IsZProxSGProcess.iIndepFun_xi (h : IsZProxSGProcess P F r ρ C U ξ) : iIndepFun ξ P :=
  h.2.2.2.2.2.2.2.1
/-- Process-level independence of `U` and `ξ` under `IsZProxSGProcess`. -/
theorem IsZProxSGProcess.indepFun_process (h : IsZProxSGProcess P F r ρ C U ξ) :
    IndepFun (fun ω t ↦ U t ω) (fun ω t ↦ ξ t ω) P := h.2.2.2.2.2.2.2.2

/-- Every `IsZProxSGProcess` forces `P` to be a probability measure (via `HasLaw (U 0)`). -/
theorem IsZProxSGProcess.isProbabilityMeasure (h : IsZProxSGProcess P F r ρ C U ξ) :
    IsProbabilityMeasure P := by
  refine ⟨?_⟩
  have h1 : (P.map (U 0)) Set.univ = 1 := by rw [(h.hasLaw_U 0).map_eq]; exact measure_univ
  rwa [Measure.map_apply (h.measurable_U 0) MeasurableSet.univ, preimage_univ] at h1

/-- Transfer of `IsStochasticWeaklyConvex`, `Optimization.expectedObjective`, and second moment of
`C` to any index `t : ℕ` under `IsZProxSGProcess`. -/
theorem IsZProxSGProcess.isStochasticWeaklyConvex_at (h : IsZProxSGProcess P F r ρ C U ξ) (t : ℕ) :
    Optimization.expectedObjective P F (ξ t) = Optimization.expectedObjective P F (ξ 0) ∧
      IsStochasticWeaklyConvex P F (ξ t) ρ C ∧
      ∫ ω, C (ξ t ω) ^ 2 ∂P = ∫ ω, C (ξ 0 ω) ^ 2 ∂P :=
  h.isStochasticWeaklyConvex_zero.of_identDistrib (h.identDistrib_xi t)

/-- **Combined mutual independence** of the tagged family of comap σ-algebras generated by
`{U_i}_{i ≥ 0}` and `{ξ_j}_{j ≥ 0}` indexed by `ℕ ⊕ ℕ`. -/
theorem IsZProxSGProcess.iIndep_sumElim (h : IsZProxSGProcess P F r ρ C U ξ) :
    iIndep (fun s : ℕ ⊕ ℕ ↦ match s with
      | Sum.inl i => MeasurableSpace.comap (U i) inferInstance
      | Sum.inr j => MeasurableSpace.comap (ξ j) inferInstance) P := by
  classical
  rw [iIndep_iff]; intro S f hf
  let SU : Finset ℕ := S.preimage Sum.inl (fun _ _ _ _ h' ↦ Sum.inl.inj h')
  let Sξ : Finset ℕ := S.preimage Sum.inr (fun _ _ _ _ h' ↦ Sum.inr.inj h')
  have hS_eq : S = SU.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ Sξ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x; cases x <;> simp [SU, Sξ]
  have hdisj : Disjoint (SU.map ⟨Sum.inl, Sum.inl_injective⟩)
      (Sξ.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
    rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨_, _, h'⟩; exact Sum.inl_ne_inr h'.symm
  have hinter_eq : (⋂ s ∈ S, f s) = (⋂ i ∈ SU, f (Sum.inl i)) ∩ (⋂ j ∈ Sξ, f (Sum.inr j)) := by
    ext ω; simp only [Set.mem_iInter, Set.mem_inter_iff]
    refine ⟨fun hω ↦ ⟨fun i hi ↦ hω (Sum.inl i) (Finset.mem_preimage.1 hi),
        fun j hj ↦ hω (Sum.inr j) (Finset.mem_preimage.1 hj)⟩, fun ⟨hUω, hξω⟩ s hs ↦ ?_⟩
    cases s with
    | inl i => exact hUω i (Finset.mem_preimage.2 hs)
    | inr j => exact hξω j (Finset.mem_preimage.2 hs)
  have hU_mem : MeasurableSet[MeasurableSpace.comap (fun ω t ↦ U t ω) inferInstance]
      (⋂ i ∈ SU, f (Sum.inl i)) :=
    MeasurableSet.biInter (Finset.countable_toSet SU) fun i hi ↦ by
      obtain ⟨A, hA, hAeq⟩ := hf (Sum.inl i) (Finset.mem_preimage.1 hi)
      exact ⟨(fun g : ℕ → E ↦ g i) ⁻¹' A, (measurable_pi_apply i) hA, hAeq⟩
  have hξ_mem : MeasurableSet[MeasurableSpace.comap (fun ω t ↦ ξ t ω) inferInstance]
      (⋂ j ∈ Sξ, f (Sum.inr j)) :=
    MeasurableSet.biInter (Finset.countable_toSet Sξ) fun j hj ↦ by
      obtain ⟨B, hB, hBeq⟩ := hf (Sum.inr j) (Finset.mem_preimage.1 hj)
      exact ⟨(fun g : ℕ → Ξ ↦ g j) ⁻¹' B, (measurable_pi_apply j) hB, hBeq⟩
  rw [hinter_eq, (Indep_iff _ _ P).1 h.indepFun_process _ _ hU_mem hξ_mem,
    (iIndep_iff _ P).1 h.iIndepFun_U SU (fun i hi ↦ hf (Sum.inl i) (Finset.mem_preimage.1 hi)),
    (iIndep_iff _ P).1 h.iIndepFun_xi Sξ (fun j hj ↦ hf (Sum.inr j) (Finset.mem_preimage.1 hj)),
    hS_eq, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]; rfl

/-- At every iteration `t : ℕ`, `U t` and `ξ t` are independent under `P`. -/
theorem IsZProxSGProcess.indepFun_U_xi (h : IsZProxSGProcess P F r ρ C U ξ) (t : ℕ) :
    IndepFun (U t) (ξ t) P :=
  h.iIndep_sumElim.indep (i := Sum.inl t) (j := Sum.inr t) Sum.inl_ne_inr

/-- The joint law of `(U t, ξ t)` under `P` equals `(stdGaussian E).prod (P.map (ξ 0))`. -/
theorem IsZProxSGProcess.map_pair_eq_prod (h : IsZProxSGProcess P F r ρ C U ξ) (t : ℕ) :
    P.map (fun ω ↦ (U t ω, ξ t ω)) = (stdGaussian E).prod (P.map (ξ 0)) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  rw [(h.indepFun_U_xi t).map_prod_eq_prod_map_map (h.measurable_U t).aemeasurable
    (h.measurable_xi t).aemeasurable, (h.hasLaw_U t).map_eq, (h.identDistrib_xi t).map_eq]

private lemma zProxSGFiltration_eq_iSup {E' Ω' Ξ' : Type*} [MeasurableSpace E'] [MeasurableSpace Ξ']
    (U : ℕ → Ω' → E') (ξ : ℕ → Ω' → Ξ') (t : ℕ) :
    zProxSGFiltration U ξ t =
      ⨆ s ∈ ({x : ℕ ⊕ ℕ | match x with | Sum.inl i => i < t | Sum.inr j => j < t} : Set (ℕ ⊕ ℕ)),
        (fun y : ℕ ⊕ ℕ ↦ match y with
          | Sum.inl i => MeasurableSpace.comap (U i) inferInstance
          | Sum.inr j => MeasurableSpace.comap (ξ j) inferInstance) s := by
  let m : ℕ ⊕ ℕ → MeasurableSpace Ω' := fun y ↦ match y with
    | Sum.inl i => MeasurableSpace.comap (U i) inferInstance
    | Sum.inr j => MeasurableSpace.comap (ξ j) inferInstance
  change zProxSGFiltration U ξ t =
    ⨆ s ∈ ({x : ℕ ⊕ ℕ | match x with | Sum.inl i => i < t | Sum.inr j => j < t} : Set (ℕ ⊕ ℕ)), m s
  induction t with
  | zero =>
      simp only [zProxSGFiltration_zero]; symm
      refine iSup_eq_bot.2 fun s ↦ iSup_eq_bot.2 fun hs ↦ ?_
      cases s with
      | inl i => exact absurd hs (Nat.not_lt_zero i)
      | inr j => exact absurd hs (Nat.not_lt_zero j)
  | succ t ih =>
      rw [zProxSGFiltration_succ, ih]
      refine le_antisymm ?_ ?_
      · refine sup_le ?_ (sup_le
          (le_iSup₂_of_le (f := fun s _ ↦ m s) (Sum.inl t) (Nat.lt_succ_self t) le_rfl)
          (le_iSup₂_of_le (f := fun s _ ↦ m s) (Sum.inr t) (Nat.lt_succ_self t) le_rfl))
        refine iSup₂_le fun s hs ↦ le_iSup₂_of_le (f := fun s _ ↦ m s) s ?_ le_rfl
        cases s with
        | inl i => exact Nat.lt_succ_of_lt hs
        | inr j => exact Nat.lt_succ_of_lt hs
      · refine iSup₂_le fun s hs ↦ ?_
        cases s with
        | inl i =>
            rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hlt | rfl
            · exact (le_iSup₂_of_le (f := fun s _ ↦ m s) (Sum.inl i) hlt le_rfl).trans le_sup_left
            · exact le_sup_left.trans le_sup_right
        | inr j =>
            rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hlt | rfl
            · exact (le_iSup₂_of_le (f := fun s _ ↦ m s) (Sum.inr j) hlt le_rfl).trans le_sup_left
            · exact le_sup_right.trans le_sup_right

/-- **Step-to-filtration independence**: at every iteration `t : ℕ`, the fresh oracle pair
`(U t, ξ t)` is independent of the past filtration `zProxSGFiltration U ξ t` under `P`. -/
theorem IsZProxSGProcess.indep_pair_zProxSGFiltration (h : IsZProxSGProcess P F r ρ C U ξ)
    (t : ℕ) :
    Indep (MeasurableSpace.comap (fun ω ↦ (U t ω, ξ t ω)) inferInstance)
      (zProxSGFiltration U ξ t) P := by
  let m : ℕ ⊕ ℕ → MeasurableSpace Ω := fun s ↦ match s with
    | Sum.inl i => MeasurableSpace.comap (U i) inferInstance
    | Sum.inr j => MeasurableSpace.comap (ξ j) inferInstance
  have hm_le : ∀ s : ℕ ⊕ ℕ, m s ≤ ‹MeasurableSpace Ω› := fun s ↦ by
    cases s with
    | inl i => exact (h.measurable_U i).comap_le
    | inr j => exact (h.measurable_xi j).comap_le
  let S : Set (ℕ ⊕ ℕ) := {Sum.inl t, Sum.inr t}
  let T : Set (ℕ ⊕ ℕ) := {x : ℕ ⊕ ℕ | match x with | Sum.inl i => i < t | Sum.inr j => j < t}
  have hdisj : Disjoint S T := Set.disjoint_left.2 fun x hxS hxT ↦ by
    rcases hxS with rfl | rfl <;> exact Nat.lt_irrefl t hxT
  have hind := indep_iSup_of_disjoint hm_le h.iIndep_sumElim hdisj
  have hS_eq : (⨆ s ∈ S, m s) = MeasurableSpace.comap (fun ω ↦ (U t ω, ξ t ω)) inferInstance := by
    rw [show MeasurableSpace.comap (fun ω ↦ (U t ω, ξ t ω)) inferInstance =
      MeasurableSpace.comap (U t) inferInstance ⊔ MeasurableSpace.comap (ξ t) inferInstance from
        MeasurableSpace.comap_prodMk (U t) (ξ t)]
    refine le_antisymm (iSup₂_le fun s hs ↦ ?_) (sup_le
      (le_iSup₂_of_le (f := fun s _ ↦ m s) (Sum.inl t) (by simp [S]) le_rfl)
      (le_iSup₂_of_le (f := fun s _ ↦ m s) (Sum.inr t) (by simp [S]) le_rfl))
    rcases hs with rfl | rfl
    · exact le_sup_left
    · exact le_sup_right
  rwa [hS_eq, ← zProxSGFiltration_eq_iSup U ξ t] at hind

end Accessors
end ZProxSGProcess

section ZProxSGProcessWitnesses

/-- Positive `[Nontrivial]` witness for `IsZProxSGProcess`: on any nontrivial finite-dimensional
Borel real inner product space `E`, the infinite product probability space built from
`stdGaussian E` and `exists_nontrivial_isStochasticWeaklyConvex` satisfies `IsZProxSGProcess` with
a genuinely nonconvex expected objective. -/
theorem exists_nontrivial_isZProxSGProcess (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    ∃ (P : Measure ((ℕ → E) × (ℕ → ℝ))) (F : E → ℝ → ℝ) (r : E → EReal) (C : ℝ → ℝ)
      (U : ℕ → ((ℕ → E) × (ℕ → ℝ)) → E) (ξ : ℕ → ((ℕ → E) × (ℕ → ℝ)) → ℝ),
      IsProbabilityMeasure P ∧ IsZProxSGProcess P F r 1 C U ξ ∧
        ¬ ConvexOn ℝ Set.univ (Optimization.expectedObjective P F (ξ 0)) := by
  obtain ⟨P₀, F, ξ₀, C, _, hswc₀, hnot_cvx₀⟩ := exists_nontrivial_isStochasticWeaklyConvex E
  let Q : Measure ℝ := P₀.map ξ₀
  have hQ_prob : IsProbabilityMeasure Q :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hswc₀.aemeasurable_xi MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  let P : Measure ((ℕ → E) × (ℕ → ℝ)) :=
    (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian E)).prod (Measure.infinitePi (fun _ : ℕ ↦ Q))
  let U : ℕ → ((ℕ → E) × (ℕ → ℝ)) → E := fun t ω ↦ ω.1 t
  let ξ : ℕ → ((ℕ → E) × (ℕ → ℝ)) → ℝ := fun t ω ↦ ω.2 t
  let r : E → EReal := fun _ ↦ 0
  have hmU : ∀ t : ℕ, Measurable (U t) := fun t ↦ (measurable_pi_apply t).comp measurable_fst
  have hmξ : ∀ t : ℕ, Measurable (ξ t) := fun t ↦ (measurable_pi_apply t).comp measurable_snd
  have hU_law : ∀ t : ℕ, HasLaw (U t) (stdGaussian E) P := fun t ↦ by
    refine ⟨(hmU t).aemeasurable, ?_⟩
    change P.map ((fun f : ℕ → E ↦ f t) ∘ Prod.fst) = stdGaussian E
    rw [← Measure.map_map (measurable_pi_apply t) measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ stdGaussian E) t).map_eq
  have hξ_map : ∀ t : ℕ, P.map (ξ t) = Q := fun t ↦ by
    change P.map ((fun f : ℕ → ℝ ↦ f t) ∘ Prod.snd) = Q
    rw [← Measure.map_map (measurable_pi_apply t) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) t).map_eq
  have hU_iindep : iIndepFun U P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hmU]
    change P.map Prod.fst = _; rw [Measure.map_fst_prod, measure_univ, one_smul]
    exact congrArg Measure.infinitePi (funext fun t ↦ (hU_law t).map_eq.symm)
  have hξ_iindep : iIndepFun ξ P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hmξ]
    change P.map Prod.snd = _; rw [Measure.map_snd_prod, measure_univ, one_smul]
    exact congrArg Measure.infinitePi (funext fun t ↦ (hξ_map t).symm)
  obtain ⟨hexp_eq, hswc_P, _⟩ := hswc₀.of_map_eq (hmξ 0).aemeasurable (hξ_map 0)
  have hr_ccp : IsClosedConvexProper r := by
    have h := isClosedConvexProper_charIndicator (Set.univ_nonempty (α := E)) isClosed_univ
      convex_univ
    rwa [show VariationalAnalysis.charIndicator (Set.univ : Set E) = r by ext x; simp [r]] at h
  exact ⟨P, F, r, C, U, ξ, inferInstance,
    ⟨hswc_P, hr_ccp, hmU, hmξ, hU_law, hU_iindep,
      fun t ↦ ⟨(hmξ t).aemeasurable, (hmξ 0).aemeasurable, by rw [hξ_map t, hξ_map 0]⟩,
      hξ_iindep, indepFun_prod measurable_id measurable_id⟩, hexp_eq ▸ hnot_cvx₀⟩

/-- Negative `[Nontrivial]` witness for `IsZProxSGProcess`: on any nontrivial finite-dimensional
Borel real inner product space `E`, duplicating `U t ω = ω` across all steps violates
`iIndepFun U P`, hence fails `IsZProxSGProcess` for every `(F, r, ρ, C, ξ)`. -/
theorem exists_nontrivial_not_isZProxSGProcess (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    ∃ (P : Measure E) (U : ℕ → E → E),
      IsProbabilityMeasure P ∧ (∀ t : ℕ, HasLaw (U t) (stdGaussian E) P) ∧
        ∀ (F : E → ℝ → ℝ) (r : E → EReal) (ρ : ℝ) (C : ℝ → ℝ) (ξ : ℕ → E → ℝ),
          ¬ IsZProxSGProcess P F r ρ C U ξ := by
  let P : Measure E := stdGaussian E
  let U : ℕ → E → E := fun _ x ↦ x
  refine ⟨P, U, inferInstance, fun _ ↦ ⟨measurable_id.aemeasurable, Measure.map_id⟩,
    fun F r ρ C ξ h ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let A : Set E := {x : E | 0 ≤ ⟪v, x⟫}
  have hA_meas : MeasurableSet A :=
    measurableSet_le measurable_const (continuous_const.inner continuous_id).measurable
  have hself := (h.iIndepFun_U.indepFun (by norm_num : (0 : ℕ) ≠ 1)).measure_inter_preimage_eq_mul
    A A hA_meas hA_meas
  change P (A ∩ A) = P A * P A at hself; rw [Set.inter_self] at hself
  let ℓ : StrongDual ℝ E := InnerProductSpace.toDual ℝ E v
  have hzero_meas : P (ℓ ⁻¹' {0}) = 0 := by
    have hker : LinearMap.ker ℓ.toLinearMap ≠ ⊤ := fun htop ↦
      hv (inner_self_eq_zero.1 (by
        have hm : v ∈ LinearMap.ker ℓ.toLinearMap := htop ▸ Submodule.mem_top; exact hm))
    rw [show P = volume.withDensity (fun u ↦ ENNReal.ofReal (stdGaussianDensity E u)) from
      stdGaussian_eq_withDensity_stdGaussianDensity,
      withDensity_apply _ (ℓ.continuous.measurable (measurableSet_singleton 0))]
    exact setLIntegral_measure_zero _ _ (Measure.addHaar_submodule volume _ hker)
  have hsymm : P A = P (ℓ ⁻¹' Set.Iic (0 : ℝ)) := by
    let negE : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
    have hpre : negE ⁻¹' A = ℓ ⁻¹' Set.Iic (0 : ℝ) := by
      ext x; have hnegx : negE x = -x := rfl
      simp only [Set.mem_preimage, A, ℓ, Set.mem_ofPred_eq, Set.mem_Iic,
        InnerProductSpace.toDual_apply_apply, hnegx, inner_neg_right, Left.nonneg_neg_iff]
    rw [← hpre, ← Measure.map_apply negE.continuous.measurable hA_meas, stdGaussian_map negE]
  have hPA_eq_compl : P A = P Aᶜ := by
    rw [hsymm, show Aᶜ = ℓ ⁻¹' Set.Iio (0 : ℝ) by ext x; simp [A, ℓ],
      show ℓ ⁻¹' Set.Iic (0 : ℝ) = ℓ ⁻¹' Set.Iio (0 : ℝ) ∪ ℓ ⁻¹' {0} by
        ext x; simp [le_iff_lt_or_eq]]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [hzero_meas, add_zero]))
      (measure_mono Set.subset_union_left)
  have hsum_one : P A + P A = 1 :=
    calc P A + P A = P A + P Aᶜ := by rw [← hPA_eq_compl]
      _ = 1 := by rw [measure_add_measure_compl hA_meas, measure_univ]
  have hPA_real : (P A).toReal = 1 / 2 := by
    have hto := congrArg ENNReal.toReal hsum_one
    rw [ENNReal.toReal_add (measure_ne_top P A) (measure_ne_top P A), ENNReal.toReal_one] at hto
    linarith
  have hself_real := congrArg ENNReal.toReal hself
  rw [ENNReal.toReal_mul, hPA_real] at hself_real; norm_num at hself_real

end ZProxSGProcessWitnesses

/-! ### 3. Auxiliary Proximal Representation and Unhatted-Gradient Erratum -/

section AuxiliaryProxRep

/-- **Repaired auxiliary proximal representation**: on any real Hilbert space `E`, if `f : E → ℝ`
is `ρ`-weakly convex and Fréchet differentiable, `r : E → EReal` satisfies `IsClosedConvexProper`,
`ρ < barρ`, `0 < barρ`, and `0 < α`, then `xhat = prox_{barρ⁻¹ (f + r)}(x)` satisfies
`xhat = prox_{α r}((α * barρ) • x - α • ∇ f xhat + (1 - α * barρ) • xhat)`. -/
theorem proximalMap_compositeObj_eq_proximalMap_r {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {r : E → EReal} {ρ barρ : ℝ} {α : ℝ≥0}
    (hf_wc : IsWeaklyConvex ρ f) (hf_diff : Differentiable ℝ f) (hr : IsClosedConvexProper r)
    (hρ_lt : ρ < barρ) (hbarρ_pos : 0 < barρ) (hα : 0 < α) (x : E) :
    let γ : ℝ≥0 := ⟨barρ⁻¹, (inv_pos.2 hbarρ_pos).le⟩
    let xhat : E := TauCeti.proximalMap (compositeObj f r) γ x
    xhat = TauCeti.proximalMap r α
      (((α : ℝ) * barρ) • x - (α : ℝ) • ∇ f xhat + (1 - (α : ℝ) * barρ) • xhat) := by
  dsimp only
  set γ : ℝ≥0 := ⟨barρ⁻¹, (inv_pos.2 hbarρ_pos).le⟩
  set xhat : E := TauCeti.proximalMap (compositeObj f r) γ x
  have hγ_pos : 0 < γ := NNReal.coe_pos.1 (inv_pos.2 hbarρ_pos)
  have hργ : 0 < 1 - ρ * (γ : ℝ) := by
    change 0 < 1 - ρ * barρ⁻¹; rw [sub_pos, ← div_eq_mul_inv, div_lt_one hbarρ_pos]; exact hρ_lt
  have hopt := smul_sub_proximalMap_mem_innerFrechetSubdiff_compositeObj hf_wc
    hf_diff.continuous.lowerSemicontinuous hr hγ_pos hργ x
  change (γ : ℝ)⁻¹ • (x - xhat) ∈ VariationalAnalysis.innerFrechetSubdiff (compositeObj f r) xhat
    at hopt
  rw [show (γ : ℝ)⁻¹ = barρ from inv_inv barρ] at hopt
  have hsub_r : barρ • (x - xhat) - ∇ f xhat ∈ TauCeti.subdifferential (innerₗ E) r xhat := by
    rw [← innerFrechetSubdiff_eq_subdifferential_of_isClosedConvexProper hr xhat]
    exact (mem_innerFrechetSubdiff_compositeObj_iff_of_hasFDerivAt
      (hf_diff xhat).hasGradientAt.hasFDerivAt).1 hopt
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hr.isProper hr.convex_epigraph
    hr.lowerSemicontinuous hα,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hr.isProper hr.convex_epigraph hα,
    show (α : ℝ)⁻¹ •
      ((((α : ℝ) * barρ) • x - (α : ℝ) • ∇ f xhat + (1 - (α : ℝ) * barρ) • xhat) - xhat) =
      barρ • (x - xhat) - ∇ f xhat by
        rw [show (((α : ℝ) * barρ) • x - (α : ℝ) • ∇ f xhat + (1 - (α : ℝ) * barρ) • xhat) - xhat =
          (α : ℝ) • (barρ • (x - xhat) - ∇ f xhat) by module,
          inv_smul_smul₀ (NNReal.coe_pos.2 hα).ne']]
  exact hsub_r

/-- Specialization of `proximalMap_compositeObj_eq_proximalMap_r` to the Gaussian-smoothed expected
objective `f_μ = gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)`. -/
theorem xhat_eq_proximalMap_r_gaussianSmoothed {E Ω Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : E → Ξ → ℝ} {ξ : Ω → Ξ}
    {r : E → EReal} {ρ barρ μ : ℝ} {C : Ξ → ℝ} {α : ℝ≥0}
    (hswc : IsStochasticWeaklyConvex P F ξ ρ C) (hr : IsClosedConvexProper r)
    (hμ : 0 < μ) (hρ_lt : ρ < barρ) (hbarρ_pos : 0 < barρ) (hα : 0 < α) (x : E) :
    let fμ : E → ℝ := gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)
    let γ : ℝ≥0 := ⟨barρ⁻¹, (inv_pos.2 hbarρ_pos).le⟩
    let xhat : E := TauCeti.proximalMap (compositeObj fμ r) γ x
    xhat = TauCeti.proximalMap r α
      (((α : ℝ) * barρ) • x - (α : ℝ) • ∇ fμ xhat + (1 - (α : ℝ) * barρ) • xhat) :=
  proximalMap_compositeObj_eq_proximalMap_r
    (hswc.isWeaklyConvex_gaussianSmoothedFun hswc.lipschitzWith_rmsLipModulus μ)
    ((hswc.contDiff_gaussianSmoothedFun_expectedObj hμ).differentiable one_ne_zero)
    hr hρ_lt hbarρ_pos hα x

private def negHypot1D (s : ℝ) : ℝ := -Real.sqrt (s ^ 2 + 1)

private def hypotSlope1D (s : ℝ) : ℝ := s / Real.sqrt (s ^ 2 + 1)

private lemma hasDerivAt_negHypot1D (s : ℝ) : HasDerivAt negHypot1D (-hypotSlope1D s) s := by
  have hpos : 0 < s ^ 2 + 1 := by positivity
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).add_const (1 : ℝ)
  refine (hd.sqrt hpos.ne').neg.congr_deriv ?_
  dsimp [hypotSlope1D]
  field_simp [(Real.sqrt_pos.2 hpos).ne']

private lemma abs_hypotSlope1D_le_one (s : ℝ) : |hypotSlope1D s| ≤ 1 := by
  dsimp [hypotSlope1D]
  have hsq : 0 < Real.sqrt (s ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
  rw [abs_div, abs_of_pos hsq, div_le_one hsq]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs s])

private lemma hasDerivAt_hypotSlope1D (s : ℝ) :
    HasDerivAt hypotSlope1D (1 / ((s ^ 2 + 1) * Real.sqrt (s ^ 2 + 1))) s := by
  have hpos : 0 < s ^ 2 + 1 := by positivity
  have hsq : 0 < Real.sqrt (s ^ 2 + 1) := Real.sqrt_pos.2 hpos
  have hd : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + 1)) (s / Real.sqrt (s ^ 2 + 1)) s := by
    have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).add_const (1 : ℝ)
    refine (hd2.sqrt hpos.ne').congr_deriv ?_
    field_simp [hsq.ne']
  refine ((hasDerivAt_id s).div hd hsq.ne').congr_deriv ?_
  dsimp only [id_eq]
  rw [one_mul, mul_div_assoc', sub_div' hsq.ne', div_div, Real.sq_sqrt hpos.le,
    Real.mul_self_sqrt hpos.le, mul_comm _ (s ^ 2 + 1)]
  ring

private lemma strictMono_hypotSlope1D : StrictMono hypotSlope1D :=
  strictMono_of_deriv_pos fun s ↦ by rw [(hasDerivAt_hypotSlope1D s).deriv]; positivity

private lemma lipschitzWith_negHypot1D : LipschitzWith 1 negHypot1D := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun s ↦ (hasDerivAt_negHypot1D s).differentiableAt)
    fun s ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, (hasDerivAt_negHypot1D s).deriv, abs_neg,
    NNReal.coe_one]
  exact abs_hypotSlope1D_le_one s

private lemma lipschitzWith_hypotSlope1D : LipschitzWith 1 hypotSlope1D := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun s ↦ (hasDerivAt_hypotSlope1D s).differentiableAt)
    fun s ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, (hasDerivAt_hypotSlope1D s).deriv,
    NNReal.coe_one]
  have hpos : 0 < (s ^ 2 + 1) * Real.sqrt (s ^ 2 + 1) := by positivity
  rw [abs_of_pos (div_pos one_pos hpos), div_le_one hpos]
  have hge1 : 1 ≤ Real.sqrt (s ^ 2 + 1) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg s])
  nlinarith [sq_nonneg s]

private def smoothedHypotSlope {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (ν : Measure E) (e₀ : E) (μ s : ℝ) : ℝ :=
  ∫ u : E, hypotSlope1D (s + μ * ⟪e₀, u⟫) ∂ν

private lemma negHypot_props {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {e₀ : E} (he₀ : ‖e₀‖ = 1) :
    LipschitzWith 1 (fun z : E ↦ negHypot1D ⟪e₀, z⟫) ∧
      IsWeaklyConvex 1 (fun z : E ↦ negHypot1D ⟪e₀, z⟫) ∧
      ¬ ConvexOn ℝ Set.univ (fun z : E ↦ negHypot1D ⟪e₀, z⟫) ∧
      ∀ z : E,
        HasFDerivAt (fun w : E ↦ negHypot1D ⟪e₀, w⟫)
          ((-hypotSlope1D ⟪e₀, z⟫) • InnerProductSpace.toDual ℝ E e₀) z := by
  let ℓ : StrongDual ℝ E := InnerProductSpace.toDual ℝ E e₀
  let f : E → ℝ := fun z ↦ negHypot1D ⟪e₀, z⟫
  have hcoord_le : ∀ z₁ z₂ : E, |⟪e₀, z₁⟫ - ⟪e₀, z₂⟫| ≤ ‖z₁ - z₂‖ := fun z₁ z₂ ↦ by
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm e₀ (z₁ - z₂)).trans_eq (by rw [he₀, one_mul])
  have hf_lip : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    have h1 := lipschitzWith_negHypot1D.dist_le_mul ⟪e₀, z₁⟫ ⟪e₀, z₂⟫
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h1
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
    exact h1.trans (hcoord_le z₁ z₂)
  have hf_fderiv : ∀ z : E, HasFDerivAt f ((-hypotSlope1D ⟪e₀, z⟫) • ℓ) z := fun z ↦ by
    change HasFDerivAt (negHypot1D ∘ ℓ) ((-hypotSlope1D (ℓ z)) • ℓ) z
    refine ((hasDerivAt_negHypot1D (ℓ z)).comp_hasFDerivAt z ℓ.hasFDerivAt).congr_fderiv ?_
    ext w; simp
  have hf_grad : ∀ z : E, HasGradientAt f ((-hypotSlope1D ⟪e₀, z⟫) • e₀) z := fun z ↦ by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]; exact hf_fderiv z
  have hf_diff : Differentiable ℝ f := fun z ↦ (hf_grad z).differentiableAt
  have hf_wc : IsWeaklyConvex 1 f := by
    refine isWeaklyConvex_of_differentiable_of_norm_gradient_sub_le hf_diff fun z₁ z₂ ↦ ?_
    rw [(hf_grad z₁).gradient, (hf_grad z₂).gradient, ← sub_smul, norm_smul, he₀, mul_one,
      one_mul, Real.norm_eq_abs, show -hypotSlope1D ⟪e₀, z₁⟫ - -hypotSlope1D ⟪e₀, z₂⟫ =
        hypotSlope1D ⟪e₀, z₂⟫ - hypotSlope1D ⟪e₀, z₁⟫ by ring, abs_sub_comm]
    have h1 := lipschitzWith_hypotSlope1D.dist_le_mul ⟪e₀, z₁⟫ ⟪e₀, z₂⟫
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h1
    exact h1.trans (hcoord_le z₁ z₂)
  have hf_not_cvx : ¬ ConvexOn ℝ Set.univ f := fun hcvx ↦ by
    have hmid := hcvx.2 (mem_univ (-e₀)) (mem_univ e₀)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hsum : (1 / 2 : ℝ) • (-e₀) + (1 / 2 : ℝ) • e₀ = 0 := by module
    have hf0 : f 0 = -1 := by simp [f, negHypot1D]
    have hfe : f e₀ = -Real.sqrt 2 := by simp [f, negHypot1D, he₀]; norm_num
    have hfne : f (-e₀) = -Real.sqrt 2 := by simp [f, negHypot1D, he₀]; norm_num
    simp only [hsum, hf0, hfe, hfne, smul_eq_mul] at hmid
    linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)]
  exact ⟨hf_lip, hf_wc, hf_not_cvx, hf_fderiv⟩

private lemma smoothedHypotSlope_props {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (hν_neg : ν.map (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) = ν)
    {e₀ : E} (he₀ : ‖e₀‖ = 1) (μ : ℝ)
    (hint_shift : ∀ z : E, Integrable (fun u : E ↦ negHypot1D ⟪e₀, z + μ • u⟫) ν) :
    0 < smoothedHypotSlope ν e₀ μ 1 ∧ StrictMono (smoothedHypotSlope ν e₀ μ) ∧
      ∀ z : E,
        HasGradientAt (fun w : E ↦ ∫ u, negHypot1D ⟪e₀, w + μ • u⟫ ∂ν)
          ((-smoothedHypotSlope ν e₀ μ ⟪e₀, z⟫) • e₀) z := by
  obtain ⟨hf_lip, _, _, hf_fderiv⟩ := negHypot_props he₀
  let ℓ : StrongDual ℝ E := InnerProductSpace.toDual ℝ E e₀
  have hℓ_norm : ‖ℓ‖ = 1 := by rw [LinearIsometryEquiv.norm_map, he₀]
  have hh_int : ∀ s : ℝ, Integrable (fun u : E ↦ hypotSlope1D (s + μ * ⟪e₀, u⟫)) ν :=
    fun s ↦ (integrable_const (1 : ℝ)).mono'
      ((lipschitzWith_hypotSlope1D.continuous.comp
        (continuous_const.add (continuous_const.mul
          (continuous_const.inner continuous_id)))).aestronglyMeasurable)
      (Eventually.of_forall fun u ↦ by rw [Real.norm_eq_abs]; exact abs_hypotSlope1D_le_one _)
  have hh_zero : smoothedHypotSlope ν e₀ μ 0 = 0 := by
    let negE : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
    have hmap : smoothedHypotSlope ν e₀ μ 0 =
        ∫ u : E, hypotSlope1D (0 + μ * ⟪e₀, negE u⟫) ∂ν := by
      rw [smoothedHypotSlope]
      conv_lhs => rw [← hν_neg]
      exact integral_map negE.continuous.aemeasurable
        (hν_neg.symm ▸ (hh_int 0).aestronglyMeasurable)
    have hneg : smoothedHypotSlope ν e₀ μ 0 = -smoothedHypotSlope ν e₀ μ 0 := by
      conv_lhs => rw [hmap]
      rw [smoothedHypotSlope, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      have hnu : negE u = -u := rfl
      dsimp only
      rw [hnu, inner_neg_right]; simp [hypotSlope1D, neg_div]
    linarith
  have hh_mono : StrictMono (smoothedHypotSlope ν e₀ μ) := fun s₁ s₂ hs ↦ by
    let δ : E → ℝ := fun u ↦ hypotSlope1D (s₂ + μ * ⟪e₀, u⟫) - hypotSlope1D (s₁ + μ * ⟪e₀, u⟫)
    have hδ_pos : ∀ u : E, 0 < δ u := fun u ↦
      sub_pos.2 (strictMono_hypotSlope1D (by linarith))
    have hsupp : Function.support δ = Set.univ :=
      Set.eq_univ_of_forall fun u ↦ (hδ_pos u).ne'
    have hint_pos : 0 < ∫ u : E, δ u ∂ν :=
      (MeasureTheory.integral_pos_iff_support_of_nonneg (fun u ↦ (hδ_pos u).le)
        ((hh_int s₂).sub (hh_int s₁))).2 (by rw [hsupp, measure_univ]; exact zero_lt_one)
    dsimp [δ] at hint_pos
    rw [integral_sub (hh_int s₂) (hh_int s₁)] at hint_pos
    unfold smoothedHypotSlope; linarith
  have hfμ_grad : ∀ z : E,
      HasGradientAt (fun w : E ↦ ∫ u, negHypot1D ⟪e₀, w + μ • u⟫ ∂ν)
        ((-smoothedHypotSlope ν e₀ μ ⟪e₀, z⟫) • e₀) z := fun z ↦ by
    let Fk : E → E → ℝ := fun w u ↦ negHypot1D ⟪e₀, w + μ • u⟫
    let Fk' : E → E → (E →L[ℝ] ℝ) := fun w u ↦ (-hypotSlope1D (⟪e₀, w⟫ + μ * ⟪e₀, u⟫)) • ℓ
    let bound : E → ℝ := fun _ ↦ 1
    have hFk_meas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (Fk w) ν :=
      Eventually.of_forall fun w ↦ (hf_lip.continuous.comp
        (continuous_const.add (continuous_const.smul continuous_id))).aestronglyMeasurable
    have hFk'_meas : AEStronglyMeasurable (Fk' z) ν :=
      (((continuous_neg.comp (lipschitzWith_hypotSlope1D.continuous.comp
        (continuous_const.add (continuous_const.mul
          (continuous_const.inner continuous_id))))).smul continuous_const).aestronglyMeasurable)
    have hFk'_le : ∀ᵐ u ∂ν, ∀ w ∈ (Set.univ : Set E), ‖Fk' w u‖ ≤ bound u :=
      Eventually.of_forall fun u w _ ↦ by
        dsimp only [Fk', bound]
        rw [norm_smul, hℓ_norm, mul_one, Real.norm_eq_abs, abs_neg]
        exact abs_hypotSlope1D_le_one _
    have hFk_diff : ∀ᵐ u ∂ν, ∀ w ∈ (Set.univ : Set E), HasFDerivAt (Fk · u) (Fk' w u) w :=
      Eventually.of_forall fun u w _ ↦ by
        have hd := (hf_fderiv (w + μ • u)).comp w ((hasFDerivAt_id w).add_const (μ • u))
        have hadd : ⟪e₀, w + μ • u⟫ = ⟪e₀, w⟫ + μ * ⟪e₀, u⟫ := by
          rw [inner_add_right, real_inner_smul_right]
        rw [hadd] at hd
        exact hd.congr_fderiv (by ext v; simp [Fk', ℓ])
    have hparam := hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem hFk_meas
      (hint_shift z) hFk'_meas hFk'_le (integrable_const 1) hFk_diff
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hparam.congr_fderiv ?_
    dsimp only [Fk']
    rw [integral_smul_const, integral_neg, map_smul]; rfl
  exact ⟨hh_zero ▸ hh_mono zero_lt_one, hh_mono, hfμ_grad⟩

/-- **Erratum counterexample for the unhatted gradient typo**: for every dimension `n ≥ 1`
(`[NeZero n]`) and every smoothing scale `μ > 0`, there is a genuine nonconvex
`IsZProxSGProcess P F r ρ C U ξ` instance on `E = EuclideanSpace ℝ (Fin n)`
(`F z _ = -√(⟪e₀, z⟫² + 1)`, `C ≡ 1 > 0`, `r ≡ 0`, `ρ = 1 > 0`, `barρ = 2 ∈ Set.Ioc ρ (2 * ρ)`,
`α_t ≡ 1 / 2 ∈ (0, barρ⁻¹]`, `r x₀ ≠ ⊤`, `x₀ = EuclideanSpace.single 0 1`) such that at iterate
`x_t = zProxSGIterate F r μ α x₀ U ξ 0 ω₀`, `xhat = prox_{barρ⁻¹ (f_μ + r)}(x_t)` satisfies the
repaired identity with `∇ f_μ(xhat)` while strictly violating the printed unhatted formula with
`∇ f_μ(x_t)`. -/
theorem exists_xhat_prox_typo_counterexample (n : ℕ) [NeZero n] {μ : ℝ} (hμ : 0 < μ) :
    let E := EuclideanSpace ℝ (Fin n)
    ∃ (P : Measure ((ℕ → E) × (ℕ → ℝ))) (F : E → ℝ → ℝ) (r : E → EReal) (ρ barρ : ℝ)
      (C : ℝ → ℝ) (U : ℕ → ((ℕ → E) × (ℕ → ℝ)) → E) (ξ : ℕ → ((ℕ → E) × (ℕ → ℝ)) → ℝ)
      (α : ℕ → ℝ≥0) (x₀ : E) (ω₀ : (ℕ → E) × (ℕ → ℝ)),
      let fμ : E → ℝ := gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))
      let γ : ℝ≥0 := Real.toNNReal barρ⁻¹
      let x_t : E := zProxSGIterate F r μ α x₀ U ξ 0 ω₀
      let xhat : E := TauCeti.proximalMap (compositeObj fμ r) γ x_t
      IsProbabilityMeasure P ∧
        IsZProxSGProcess P F r ρ C U ξ ∧
        ¬ ConvexOn ℝ Set.univ (Optimization.expectedObjective P F (ξ 0)) ∧
        0 < ρ ∧ barρ ∈ Set.Ioc ρ (2 * ρ) ∧
        (∀ z : ℝ, 0 < C z) ∧ ∫ ω, C (ξ 0 ω) ^ 2 ∂P ≤ (1 : ℝ) ^ 2 ∧
        (∀ t : ℕ, 0 < α t ∧ (α t : ℝ) ≤ barρ⁻¹) ∧ r x₀ ≠ ⊤ ∧
        xhat = TauCeti.proximalMap r (α 0)
          (((α 0 : ℝ) * barρ) • x_t - (α 0 : ℝ) • ∇ fμ xhat +
            (1 - (α 0 : ℝ) * barρ) • xhat) ∧
        xhat ≠ TauCeti.proximalMap r (α 0)
          (((α 0 : ℝ) * barρ) • x_t - (α 0 : ℝ) • ∇ fμ x_t +
            (1 - (α 0 : ℝ) * barρ) • xhat) := by
  dsimp only
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_inner : ⟪e₀, e₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₀, one_pow]
  obtain ⟨hf_lip, hf_wc, hf_not_cvx, _⟩ := negHypot_props he₀
  let ν : Measure (EuclideanSpace ℝ (Fin n)) := stdGaussian (EuclideanSpace ℝ (Fin n))
  obtain ⟨hh_one_pos, hh_mono, hfμ_hasGrad⟩ :=
    smoothedHypotSlope_props ν (stdGaussian_map _) he₀ μ
      (fun z ↦ integrable_comp_add_smul_stdGaussian hf_lip μ z)
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ negHypot1D ⟪e₀, z⟫
  have hfμ_grad : ∀ z : EuclideanSpace ℝ (Fin n),
      ∇ (gaussianSmoothedFun μ f) z = (-smoothedHypotSlope ν e₀ μ ⟪e₀, z⟫) • e₀ := fun z ↦ by
    rw [show gaussianSmoothedFun μ f = fun w ↦ ∫ u, negHypot1D ⟪e₀, w + μ • u⟫ ∂ν from
      funext fun w ↦ gaussianSmoothedFun_apply μ f w]
    exact (hfμ_hasGrad z).gradient
  let F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun z _ ↦ f z
  let r : EuclideanSpace ℝ (Fin n) → EReal := fun _ ↦ 0
  let C : ℝ → ℝ := fun _ ↦ 1
  let Q : Measure ℝ := Measure.dirac 0
  set P : Measure ((ℕ → EuclideanSpace ℝ (Fin n)) × (ℕ → ℝ)) :=
    (Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin n))).prod
      (Measure.infinitePi fun _ : ℕ ↦ Q) with hP_def
  let U : ℕ → ((ℕ → EuclideanSpace ℝ (Fin n)) × (ℕ → ℝ)) → EuclideanSpace ℝ (Fin n) :=
    fun t ω ↦ ω.1 t
  let ξ : ℕ → ((ℕ → EuclideanSpace ℝ (Fin n)) × (ℕ → ℝ)) → ℝ := fun t ω ↦ ω.2 t
  let α : ℕ → ℝ≥0 := fun _ ↦ (1 / 2 : ℝ≥0)
  have hmU : ∀ t : ℕ, Measurable (U t) := fun t ↦ (measurable_pi_apply t).comp measurable_fst
  have hmξ : ∀ t : ℕ, Measurable (ξ t) := fun t ↦ (measurable_pi_apply t).comp measurable_snd
  have hU_law : ∀ t : ℕ, HasLaw (U t) (stdGaussian (EuclideanSpace ℝ (Fin n))) P := fun t ↦ by
    refine ⟨(hmU t).aemeasurable, ?_⟩
    change P.map ((fun g : ℕ → EuclideanSpace ℝ (Fin n) ↦ g t) ∘ Prod.fst) = _
    rw [← Measure.map_map (measurable_pi_apply t) measurable_fst, hP_def, Measure.map_fst_prod,
      measure_univ, one_smul]
    exact (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin n))) t).map_eq
  have hξ_map : ∀ t : ℕ, P.map (ξ t) = Q := fun t ↦ by
    change P.map ((fun g : ℕ → ℝ ↦ g t) ∘ Prod.snd) = Q
    rw [← Measure.map_map (measurable_pi_apply t) measurable_snd, hP_def, Measure.map_snd_prod,
      measure_univ, one_smul]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) t).map_eq
  have hU_iindep : iIndepFun U P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hmU]
    change P.map Prod.fst = _; rw [hP_def, Measure.map_fst_prod, measure_univ, one_smul]
    exact congrArg Measure.infinitePi (funext fun t ↦ (hU_law t).map_eq.symm)
  have hξ_iindep : iIndepFun ξ P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hmξ]
    change P.map Prod.snd = _; rw [hP_def, Measure.map_snd_prod, measure_univ, one_smul]
    exact congrArg Measure.infinitePi (funext fun t ↦ (hξ_map t).symm)
  have hP_prob : IsProbabilityMeasure P := by rw [hP_def]; infer_instance
  have hexp_eq : Optimization.expectedObjective P F (ξ 0) = f := by
    ext z; rw [Optimization.expectedObjective_apply]; simp [F]
  have hswc : IsStochasticWeaklyConvex P F (ξ 0) 1 C := by
    refine ⟨hf_lip.continuous.measurable.comp measurable_fst, (hmξ 0).aemeasurable,
      fun z ↦ memLp_const (f z), zero_le_one, hexp_eq ▸ hf_wc, memLp_const 1,
      Eventually.of_forall fun _ z₁ z₂ ↦ ?_⟩
    simpa [F, C, Real.dist_eq, dist_eq_norm] using hf_lip.dist_le_mul z₁ z₂
  have hr_ccp : IsClosedConvexProper r := by
    have h := isClosedConvexProper_charIndicator
      (Set.univ_nonempty (α := EuclideanSpace ℝ (Fin n))) isClosed_univ convex_univ
    rwa [show VariationalAnalysis.charIndicator (Set.univ : Set (EuclideanSpace ℝ (Fin n))) = r by
      ext z; simp [r]] at h
  have hproc : IsZProxSGProcess P F r 1 C U ξ :=
    ⟨hswc, hr_ccp, hmU, hmξ, hU_law, hU_iindep,
      fun t ↦ ⟨(hmξ t).aemeasurable, (hmξ 0).aemeasurable, by rw [hξ_map t, hξ_map 0]⟩,
      hξ_iindep, by rw [hP_def]; exact indepFun_prod measurable_id measurable_id⟩
  have hprox_r : ∀ y : EuclideanSpace ℝ (Fin n), TauCeti.proximalMap r (α 0) y = y := fun y ↦ by
    symm
    rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hr_ccp.isProper
      hr_ccp.convex_epigraph hr_ccp.lowerSemicontinuous (by norm_num [α] : (0 : ℝ≥0) < α 0),
      TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    intro z
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div (by norm_num [α] : (0 : ℝ≥0) < α 0),
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div (by norm_num [α] : (0 : ℝ≥0) < α 0)]
    simp only [r, zero_add, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, EReal.coe_zero]
    exact EReal.coe_nonneg.2 (by positivity)
  set fμ : EuclideanSpace ℝ (Fin n) → ℝ :=
    gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))
  set γ : ℝ≥0 := Real.toNNReal (2 : ℝ)⁻¹
  set x_t : EuclideanSpace ℝ (Fin n) := zProxSGIterate F r μ α e₀ U ξ 0 (0, 0)
  set xhat : EuclideanSpace ℝ (Fin n) := TauCeti.proximalMap (compositeObj fμ r) γ x_t
  have hxt : x_t = e₀ := rfl
  have hfμ_eq : fμ = gaussianSmoothedFun μ f := by simp [fμ, hexp_eq]
  have hα_val : (α 0 : ℝ) = 1 / 2 := by norm_num [α]
  have hγ_eq : (⟨(2 : ℝ)⁻¹, inv_nonneg.2 (by norm_num : (0 : ℝ) ≤ 2)⟩ : ℝ≥0) = γ := by
    ext; simp [γ, Real.toNNReal_of_nonneg]
  have hrep_true : xhat = TauCeti.proximalMap r (α 0)
      (((α 0 : ℝ) * 2) • x_t - (α 0 : ℝ) • ∇ fμ xhat + (1 - (α 0 : ℝ) * 2) • xhat) := by
    have hrep := xhat_eq_proximalMap_r_gaussianSmoothed hswc hr_ccp hμ (barρ := 2)
      (by norm_num) (by norm_num) (by norm_num [α] : (0 : ℝ≥0) < α 0) x_t
    dsimp only at hrep
    rwa [hγ_eq] at hrep
  have hne_typo : xhat ≠ TauCeti.proximalMap r (α 0)
      (((α 0 : ℝ) * 2) • x_t - (α 0 : ℝ) • ∇ fμ x_t + (1 - (α 0 : ℝ) * 2) • xhat) := by
    intro htypo
    have hxhat_vec : xhat = (1 + (1 / 2 : ℝ) * smoothedHypotSlope ν e₀ μ ⟪e₀, xhat⟫) • e₀ := by
      have h1 := hrep_true
      rw [hprox_r, hxt, hfμ_eq, hfμ_grad xhat, hα_val] at h1
      calc xhat = ((1 / 2 : ℝ) * 2) • e₀ -
            (1 / 2 : ℝ) • (-smoothedHypotSlope ν e₀ μ ⟪e₀, xhat⟫ • e₀) +
            (1 - (1 / 2 : ℝ) * 2) • xhat := h1
        _ = (1 + (1 / 2 : ℝ) * smoothedHypotSlope ν e₀ μ ⟪e₀, xhat⟫) • e₀ := by module
    have htypo_vec : xhat = (1 + (1 / 2 : ℝ) * smoothedHypotSlope ν e₀ μ 1) • e₀ := by
      have h2 := htypo
      rw [hprox_r, hxt, hfμ_eq, hfμ_grad e₀, he₀_inner, hα_val] at h2
      calc xhat = ((1 / 2 : ℝ) * 2) • e₀ - (1 / 2 : ℝ) • (-smoothedHypotSlope ν e₀ μ 1 • e₀) +
            (1 - (1 / 2 : ℝ) * 2) • xhat := h2
        _ = (1 + (1 / 2 : ℝ) * smoothedHypotSlope ν e₀ μ 1) • e₀ := by module
    have hc1 : ⟪e₀, xhat⟫ = 1 + (1 / 2 : ℝ) * smoothedHypotSlope ν e₀ μ ⟪e₀, xhat⟫ := by
      have h := congrArg (fun v ↦ ⟪e₀, v⟫) hxhat_vec
      rwa [real_inner_smul_right, he₀_inner, mul_one] at h
    have hc2 : ⟪e₀, xhat⟫ = 1 + (1 / 2 : ℝ) * smoothedHypotSlope ν e₀ μ 1 := by
      have h := congrArg (fun v ↦ ⟪e₀, v⟫) htypo_vec
      rwa [real_inner_smul_right, he₀_inner, mul_one] at h
    have hh_eq : smoothedHypotSlope ν e₀ μ ⟪e₀, xhat⟫ = smoothedHypotSlope ν e₀ μ 1 := by linarith
    have hxhat0_eq : ⟪e₀, xhat⟫ = 1 := hh_mono.injective hh_eq
    linarith
  exact ⟨P, F, r, 1, 2, C, U, ξ, α, e₀, (0, 0), hP_prob, hproc, hexp_eq ▸ hf_not_cvx,
    zero_lt_one, ⟨by norm_num, by norm_num⟩, fun _ ↦ zero_lt_one, by simp [C],
    fun _ ↦ ⟨by norm_num [α], by norm_num [α]⟩, by simp [r], hrep_true, hne_typo⟩

end AuxiliaryProxRep

end Papers.arxiv_2205_01633
