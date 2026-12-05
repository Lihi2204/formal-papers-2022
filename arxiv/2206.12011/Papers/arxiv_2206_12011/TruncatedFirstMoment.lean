module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeynep K, Bobak Nazer, "Detecting
   Correlated Gaussian Databases", arXiv:2206.12011 (v1), https://arxiv.org/abs/2206.12011v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2206_12011.CycleExpectation
public import Papers.arxiv_2206_12011.GaussianChaos
public import Papers.arxiv_2206_12011.Inequalities
public import Papers.arxiv_2206_12011.Model
public import Papers.arxiv_2206_12011.UnconditionalConverse

import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Truncation Event and First-Moment Bound for Correlated Database Detection

This module formalizes the fixed-point truncation event `\Gamma_\sigma`, the truncated Bayes
likelihood ratio `\tilde{L}`, and the truncated first-order moment lower bound
(`lemma: truncated-first` and its asymptotic consequence) in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_12011.truncationEvent` and
  `Papers.arxiv_2206_12011.truncatedLikelihoodRatio`: fixed-point norm and inner-product
  truncation event `\Gamma_\sigma` (`eq: truncation`) and truncated Bayes likelihood ratio
  `\tilde{L}`, with measurability, integrability, dominance bounds, and the Fubini expectation
  identity `integral_truncatedLikelihoodRatio_null`.
* `Papers.arxiv_2206_12011.wTrunc`, `Papers.arxiv_2206_12011.vTrunc`,
  `Papers.arxiv_2206_12011.psi1Term`, and `Papers.arxiv_2206_12011.psi2Term`: row-norm and
  signed inner-product thresholds and per-`k` Laurent–Massart and Gaussian-chaos exponents.
* `Papers.arxiv_2206_12011.truncated_first_moment_le` and
  `Papers.arxiv_2206_12011.truncated_first_moment_tendsto`: quantitative first-moment truncation
  bound `1 - \mathbb{E}_0[\tilde{L}] \le 4 e^{-k^* \psi} / (1 - e^{-\psi})` and asymptotic
  convergence `\mathbb{E}_0[\tilde{L}] \to 1` as `k^* \to \infty` (`lemma: truncated-first`).

## Source correspondence

* `5-Converse.tex`:
  - Equation `eq: truncation`: `truncationEvent`, `truncatedLikelihoodRatio`,
    `integral_truncatedLikelihoodRatio_null`.
  - `lemma: truncated-first`: `wTrunc`, `vTrunc`, `psi1Term`, `psi2Term`,
    `truncated_first_moment_le`, `truncated_first_moment_tendsto`.
* `app-Converse.tex` (Section A.4):
  - `app: truncated-first`: `chiSq_lower_tail_subset`, `signedInner_upper_tail_subset`,
    `one_sub_altMeasure_truncationEvent_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2206_12011

open scoped Papers.arxiv_2206_12011

/-! ### 1. Fixed-Point Truncation Event and Truncated Likelihood Ratio -/

section TruncationDefinition

/-- Truncation event `\Gamma_\sigma` (`5-Converse.tex`, Equation `eq: truncation`): for every
integer `k \in [k^*, N_1^\sigma]` and every subset `T \subseteq F_\sigma` of fixed points of `σ`
with `|T| = k`, both row-norm sums `\sum_{i \in T} \|X_i\|^2` and `\sum_{i \in T} \|Y_i\|^2`
exceed `w_k`, and the signed matched inner product
`\mathrm{sign}(\rho) \sum_{i \in T} X_i^\mathsf{T} Y_{\sigma_i}` is strictly less than `v_k`. -/
def truncationEvent (d n : ℕ) (ρ : ℝ) (σ : Equiv.Perm (Fin n)) (kStar : ℕ)
    (w v : ℕ → ℝ) : Set (DatabasePair d n) :=
  {p | ∀ k ∈ Finset.Icc kStar σ.fixedPointCount,
    ∀ T ∈ σ.fixedPointFinset.powersetCard k,
      w k < ∑ i ∈ T, vecNormSq (p.1 i) ∧
      w k < ∑ i ∈ T, vecNormSq (p.2 i) ∧
      Real.sign ρ * ∑ i ∈ T, vecInner (p.1 i) (p.2 (σ i)) < v k}

/-- Defining formula for `truncationEvent`. -/
theorem truncationEvent_def (d n : ℕ) (ρ : ℝ) (σ : Equiv.Perm (Fin n)) (kStar : ℕ)
    (w v : ℕ → ℝ) :
    truncationEvent d n ρ σ kStar w v =
      {p | ∀ k ∈ Finset.Icc kStar σ.fixedPointCount,
        ∀ T ∈ σ.fixedPointFinset.powersetCard k,
          w k < ∑ i ∈ T, vecNormSq (p.1 i) ∧
          w k < ∑ i ∈ T, vecNormSq (p.2 i) ∧
          Real.sign ρ * ∑ i ∈ T, vecInner (p.1 i) (p.2 (σ i)) < v k} := by
  rw [truncationEvent]

/-- Membership characterization for `truncationEvent`. -/
@[simp, grind =]
theorem mem_truncationEvent_iff (d n : ℕ) (ρ : ℝ) (σ : Equiv.Perm (Fin n)) (kStar : ℕ)
    (w v : ℕ → ℝ) (p : DatabasePair d n) :
    p ∈ truncationEvent d n ρ σ kStar w v ↔
      ∀ k ∈ Finset.Icc kStar σ.fixedPointCount,
        ∀ T ⊆ σ.fixedPointFinset, T.card = k →
          w k < ∑ i ∈ T, vecNormSq (p.1 i) ∧
          w k < ∑ i ∈ T, vecNormSq (p.2 i) ∧
          Real.sign ρ * ∑ i ∈ T, vecInner (p.1 i) (p.2 (σ i)) < v k := by
  simp only [truncationEvent_def, Set.mem_ofPred_eq, Finset.mem_powersetCard, and_imp]

/-- When `σ` has fewer than `kStar` fixed points, `truncationEvent` is the whole space. -/
theorem truncationEvent_eq_univ_of_lt {d n : ℕ} {ρ : ℝ} {σ : Equiv.Perm (Fin n)} {kStar : ℕ}
    (hlt : σ.fixedPointCount < kStar) (w v : ℕ → ℝ) :
    truncationEvent d n ρ σ kStar w v = Set.univ := by
  ext p
  simp only [mem_truncationEvent_iff, Finset.mem_Icc, Set.mem_univ, iff_true]
  intro k hk; omega

/-- Measurability of `truncationEvent d n ρ σ kStar w v`. -/
theorem measurableSet_truncationEvent (d n : ℕ) (ρ : ℝ) (σ : Equiv.Perm (Fin n)) (kStar : ℕ)
    (w v : ℕ → ℝ) :
    MeasurableSet (truncationEvent d n ρ σ kStar w v) := by
  have heq : truncationEvent d n ρ σ kStar w v =
      ⋂ k ∈ Finset.Icc kStar σ.fixedPointCount, ⋂ T ∈ σ.fixedPointFinset.powersetCard k,
        {p : DatabasePair d n | w k < ∑ i ∈ T, vecNormSq (p.1 i)} ∩
        ({p : DatabasePair d n | w k < ∑ i ∈ T, vecNormSq (p.2 i)} ∩
         {p : DatabasePair d n |
           Real.sign ρ * ∑ i ∈ T, vecInner (p.1 i) (p.2 (σ i)) < v k}) := by
    ext p; simp only [truncationEvent_def, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
  rw [heq]
  refine Finset.measurableSet_biInter _ fun k _ => Finset.measurableSet_biInter _ fun T _ => ?_
  exact (measurableSet_lt measurable_const (Finset.measurable_sum _ fun _ _ => by fun_prop)).inter
    ((measurableSet_lt measurable_const (Finset.measurable_sum _ fun _ _ => by fun_prop)).inter
      (measurableSet_lt (measurable_const.mul
        (Finset.measurable_sum _ fun _ _ => by fun_prop)) measurable_const))

/-- Truncated Bayes likelihood ratio
`\tilde{L}(X^n, Y^n) = \sum_{\sigma \in S_n} \pi(\sigma) L_\sigma(X^n, Y^n)`
`\mathbbm{1}_{\Gamma_\sigma}(X^n, Y^n)` (`5-Converse.tex`, line 30). -/
def truncatedLikelihoodRatio (d n : ℕ) (ρ : ℝ) (π : PMF (Equiv.Perm (Fin n))) (kStar : ℕ)
    (w v : ℕ → ℝ) (p : DatabasePair d n) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n),
    (π σ).toReal * (truncationEvent d n ρ σ kStar w v).indicator (likelihoodRatio d n ρ σ) p

/-- Defining formula for `truncatedLikelihoodRatio`. -/
theorem truncatedLikelihoodRatio_def (d n : ℕ) (ρ : ℝ) (π : PMF (Equiv.Perm (Fin n)))
    (kStar : ℕ) (w v : ℕ → ℝ) :
    truncatedLikelihoodRatio d n ρ π kStar w v =
      fun p => ∑ σ : Equiv.Perm (Fin n),
        (π σ).toReal *
          (truncationEvent d n ρ σ kStar w v).indicator (likelihoodRatio d n ρ σ) p := by
  ext p; rw [truncatedLikelihoodRatio]

/-- Pointwise evaluation of `truncatedLikelihoodRatio`. -/
@[simp, grind =]
theorem truncatedLikelihoodRatio_apply (d n : ℕ) (ρ : ℝ) (π : PMF (Equiv.Perm (Fin n)))
    (kStar : ℕ) (w v : ℕ → ℝ) (p : DatabasePair d n) :
    truncatedLikelihoodRatio d n ρ π kStar w v p =
      ∑ σ : Equiv.Perm (Fin n),
        (π σ).toReal *
          (truncationEvent d n ρ σ kStar w v).indicator (likelihoodRatio d n ρ σ) p := by
  rw [truncatedLikelihoodRatio]

/-- Measurability of `truncatedLikelihoodRatio`. -/
@[fun_prop]
theorem measurable_truncatedLikelihoodRatio (d n : ℕ) (ρ : ℝ) (π : PMF (Equiv.Perm (Fin n)))
    (kStar : ℕ) (w v : ℕ → ℝ) :
    Measurable (truncatedLikelihoodRatio d n ρ π kStar w v) := by
  rw [truncatedLikelihoodRatio_def]
  exact Finset.measurable_sum Finset.univ fun σ _ =>
    ((measurable_likelihoodRatio d n ρ σ).indicator
      (measurableSet_truncationEvent d n ρ σ kStar w v)).const_mul _

/-- Nonnegativity of `truncatedLikelihoodRatio`. -/
theorem truncatedLikelihoodRatio_nonneg (d n : ℕ) (ρ : ℝ) (π : PMF (Equiv.Perm (Fin n)))
    (kStar : ℕ) (w v : ℕ → ℝ) (p : DatabasePair d n) :
    0 ≤ truncatedLikelihoodRatio d n ρ π kStar w v p := by
  rw [truncatedLikelihoodRatio_apply]
  exact Finset.sum_nonneg fun σ _ => mul_nonneg ENNReal.toReal_nonneg
    (Set.indicator_nonneg (fun _ _ => likelihoodRatio_nonneg d n ρ σ p) p)

/-- Pointwise dominance `\tilde{L}(p) \le L(p)` by the untruncated Bayes likelihood ratio. -/
theorem truncatedLikelihoodRatio_le_bayesLikelihoodRatio (d n : ℕ) (ρ : ℝ)
    (π : PMF (Equiv.Perm (Fin n))) (kStar : ℕ) (w v : ℕ → ℝ) (p : DatabasePair d n) :
    truncatedLikelihoodRatio d n ρ π kStar w v p ≤ bayesLikelihoodRatio d n ρ π p := by
  rw [truncatedLikelihoodRatio_apply, bayesLikelihoodRatio_apply]
  refine Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  by_cases hp : p ∈ truncationEvent d n ρ σ kStar w v
  · simp only [Set.indicator_of_mem hp, le_rfl]
  · simp only [Set.indicator_of_notMem hp]
    exact likelihoodRatio_nonneg d n ρ σ p

/-- Integrability of `truncatedLikelihoodRatio` under `nullMeasure d n` for `|ρ| < 1`. -/
theorem integrable_truncatedLikelihoodRatio_null (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (π : PMF (Equiv.Perm (Fin n))) (kStar : ℕ) (w v : ℕ → ℝ) :
    Integrable (truncatedLikelihoodRatio d n ρ π kStar w v) (nullMeasure d n) := by
  refine (integrable_bayesLikelihoodRatio_null d n hρ π).mono'
    (measurable_truncatedLikelihoodRatio d n ρ π kStar w v).aestronglyMeasurable
    (.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (truncatedLikelihoodRatio_nonneg d n ρ π kStar w v p)]
  exact truncatedLikelihoodRatio_le_bayesLikelihoodRatio d n ρ π kStar w v p

/-- Square-integrability of `truncatedLikelihoodRatio` under `nullMeasure d n` for `|ρ| < 1`. -/
theorem integrable_sq_truncatedLikelihoodRatio_null (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (π : PMF (Equiv.Perm (Fin n))) (kStar : ℕ) (w v : ℕ → ℝ) :
    Integrable (fun p => truncatedLikelihoodRatio d n ρ π kStar w v p ^ 2) (nullMeasure d n) :=
  integrable_sq_of_nonneg_of_le_bayesLikelihoodRatio hρ π
    (measurable_truncatedLikelihoodRatio d n ρ π kStar w v)
    (truncatedLikelihoodRatio_nonneg d n ρ π kStar w v)
    (truncatedLikelihoodRatio_le_bayesLikelihoodRatio d n ρ π kStar w v)

/-- Fubini first-moment identity (`5-Converse.tex`, line 39):
`\mathbb{E}_0[\tilde{L}] = \sum_\sigma \pi(\sigma) \mathbb{P}_{1|\sigma}(\Gamma_\sigma)`. -/
theorem integral_truncatedLikelihoodRatio_null (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (π : PMF (Equiv.Perm (Fin n))) (kStar : ℕ) (w v : ℕ → ℝ) :
    ∫ p, truncatedLikelihoodRatio d n ρ π kStar w v p ∂(nullMeasure d n) =
      ∑ σ : Equiv.Perm (Fin n),
        (π σ).toReal * (altMeasure d n ρ σ).real (truncationEvent d n ρ σ kStar w v) := by
  simp_rw [truncatedLikelihoodRatio_apply]
  exact integral_truncatedLikelihood_eq hρ π
    (fun σ => truncationEvent d n ρ σ kStar w v)
    (fun σ => measurableSet_truncationEvent d n ρ σ kStar w v)

/-- Truncated minimax detection risk lower bound instantiated at `truncatedLikelihoodRatio`. -/
theorem minimaxDetectionRisk_ge_one_sub_truncatedLikelihoodRatio (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (π : PMF (Equiv.Perm (Fin n))) (kStar : ℕ) (w v : ℕ → ℝ) :
    1 - (Real.sqrt
          (∫ p, truncatedLikelihoodRatio d n ρ π kStar w v p ^ 2 ∂(nullMeasure d n) - 1 +
            2 * (1 - ∫ p, truncatedLikelihoodRatio d n ρ π kStar w v p ∂(nullMeasure d n))) +
        (1 - ∫ p, truncatedLikelihoodRatio d n ρ π kStar w v p ∂(nullMeasure d n))) ≤
      minimaxDetectionRisk d n ρ :=
  minimaxDetectionRisk_ge_one_sub_truncated hρ π
    (truncatedLikelihoodRatio d n ρ π kStar w v)
    (measurable_truncatedLikelihoodRatio d n ρ π kStar w v)
    (truncatedLikelihoodRatio_le_bayesLikelihoodRatio d n ρ π kStar w v)
    (integrable_sq_truncatedLikelihoodRatio_null d n hρ π kStar w v)

end TruncationDefinition

/-! ### 2. Thresholds, Exponents, and Truncated First-Order Moment -/

section TruncatedFirstMoment

/-- Lower row-norm truncation threshold `w_k = d k - 2 \sqrt{d} k r_k` (`5-Converse.tex`,
line 54). -/
def wTrunc (d : ℕ) (r : ℕ → ℝ) (k : ℕ) : ℝ :=
  (d : ℝ) * k - 2 * Real.sqrt d * k * r k

/-- Defining formula for `wTrunc`. -/
theorem wTrunc_def (d : ℕ) (r : ℕ → ℝ) (k : ℕ) :
  wTrunc d r k = (d : ℝ) * k - 2 * Real.sqrt d * k * r k := by
  rw [wTrunc]

/-- Evaluation of `wTrunc`. -/
@[simp, grind =]
theorem wTrunc_apply (d : ℕ) (r : ℕ → ℝ) (k : ℕ) :
    wTrunc d r k = (d : ℝ) * k - 2 * Real.sqrt d * k * r k := by
  rw [wTrunc]

/-- Upper signed inner-product truncation threshold
`v_k = |\rho| d k + 4 |\rho| \sqrt{d} k s_k` (`5-Converse.tex`, line 54). -/
def vTrunc (d : ℕ) (ρ : ℝ) (s : ℕ → ℝ) (k : ℕ) : ℝ :=
  |ρ| * d * k + 4 * |ρ| * Real.sqrt d * k * s k

/-- Defining formula for `vTrunc`. -/
theorem vTrunc_def (d : ℕ) (ρ : ℝ) (s : ℕ → ℝ) (k : ℕ) :
    vTrunc d ρ s k = |ρ| * d * k + 4 * |ρ| * Real.sqrt d * k * s k := by
  rw [vTrunc]

/-- Evaluation of `vTrunc`. -/
@[simp, grind =]
theorem vTrunc_apply (d : ℕ) (ρ : ℝ) (s : ℕ → ℝ) (k : ℕ) :
    vTrunc d ρ s k = |ρ| * d * k + 4 * |ρ| * Real.sqrt d * k * s k := by
  rw [vTrunc]

/-- Per-`k` chi-squared exponent `-\ln(e n / k) + r_k^2` in `\psi_1` (`5-Converse.tex`,
line 59). -/
def psi1Term (n : ℕ) (r : ℕ → ℝ) (k : ℕ) : ℝ :=
  -Real.log (Real.exp 1 * n / k) + r k ^ 2

/-- Defining formula for `psi1Term`. -/
theorem psi1Term_def (n : ℕ) (r : ℕ → ℝ) (k : ℕ) :
    psi1Term n r k = -Real.log (Real.exp 1 * n / k) + r k ^ 2 := by
  rw [psi1Term]

/-- Evaluation of `psi1Term`. -/
@[simp, grind =]
theorem psi1Term_apply (n : ℕ) (r : ℕ → ℝ) (k : ℕ) :
    psi1Term n r k = -Real.log (Real.exp 1 * n / k) + r k ^ 2 := by
  rw [psi1Term]

/-- Per-`k` Gaussian-chaos exponent in `\psi_2` (`5-Converse.tex`, line 60). -/
def psi2Term (d n : ℕ) (ρ : ℝ) (s : ℕ → ℝ) (k : ℕ) : ℝ :=
  (|ρ| * Real.sqrt d * s k / 4) *
      min (1 / |ρ|) (min (2 / Real.sqrt (1 - ρ ^ 2))
        (min (s k / (|ρ| * Real.sqrt d)) (4 * |ρ| * s k / ((1 - ρ ^ 2) * Real.sqrt d)))) -
    Real.log (Real.exp 1 * n / k)

/-- Defining formula for `psi2Term`. -/
theorem psi2Term_def (d n : ℕ) (ρ : ℝ) (s : ℕ → ℝ) (k : ℕ) :
    psi2Term d n ρ s k =
      (|ρ| * Real.sqrt d * s k / 4) *
          min (1 / |ρ|) (min (2 / Real.sqrt (1 - ρ ^ 2))
            (min (s k / (|ρ| * Real.sqrt d)) (4 * |ρ| * s k / ((1 - ρ ^ 2) * Real.sqrt d)))) -
        Real.log (Real.exp 1 * n / k) := by
  rw [psi2Term]

/-- Evaluation of `psi2Term`. -/
@[simp, grind =]
theorem psi2Term_apply (d n : ℕ) (ρ : ℝ) (s : ℕ → ℝ) (k : ℕ) :
    psi2Term d n ρ s k =
      (|ρ| * Real.sqrt d * s k / 4) *
          min (1 / |ρ|) (min (2 / Real.sqrt (1 - ρ ^ 2))
            (min (s k / (|ρ| * Real.sqrt d)) (4 * |ρ| * s k / ((1 - ρ ^ 2) * Real.sqrt d)))) -
        Real.log (Real.exp 1 * n / k) := by
  rw [psi2Term]

private lemma map_fst_altMeasure (d n : ℕ) (ρ : ℝ) (σ : Equiv.Perm (Fin n)) :
    (altMeasure d n ρ σ).map Prod.fst = stdDatabaseMeasure d n := by
  rw [altMeasure_eq, Measure.map_map measurable_fst (measurable_corrMap ρ σ)]
  have hcomp : Prod.fst ∘ corrMap (d := d) (n := n) ρ σ = Prod.fst := by
    ext p; simp [corrMap_apply]
  rw [hcomp, nullMeasure_eq, Measure.map_fst_prod]; simp

private lemma map_swap_altMeasure_one (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) :
    (altMeasure d n ρ 1).map Prod.swap = altMeasure d n ρ 1 := by
  ext s hs
  rw [Measure.map_apply measurable_swap hs, altMeasure_eq_withDensity d n hρ 1,
    withDensity_apply _ (measurable_swap hs), withDensity_apply _ hs,
    ← lintegral_indicator (measurable_swap hs), ← lintegral_indicator hs]
  have hmp : MeasurePreserving Prod.swap (nullMeasure d n) (nullMeasure d n) := by
    rw [nullMeasure_eq]; exact Measure.measurePreserving_swap
  conv_rhs =>
    rw [← hmp.map_eq, lintegral_map
      ((measurable_likelihoodRatio d n ρ 1).ennreal_ofReal.indicator hs) measurable_swap]
  refine lintegral_congr fun p => ?_
  by_cases hp : Prod.swap p ∈ s
  · have hp' : p ∈ Prod.swap ⁻¹' s := hp
    simp only [Set.indicator_of_mem hp, Set.indicator_of_mem hp', likelihoodRatio_apply,
      pairLikelihoodRatio_apply, Prod.fst_swap, Prod.snd_swap, Equiv.Perm.coe_one, id_eq]
    congr 1; refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun m _ => ?_
    congr 2; ring
  · have hp' : p ∉ Prod.swap ⁻¹' s := hp
    simp [hp, hp']

private lemma map_snd_altMeasure (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) (σ : Equiv.Perm (Fin n)) :
    (altMeasure d n ρ σ).map Prod.snd = stdDatabaseMeasure d n := by
  have halt : altMeasure d n ρ σ = (altMeasure d n ρ 1).map (permPairMap 1 σ⁻¹) := by
    rw [map_permPairMap_altMeasure]; simp
  rw [halt, Measure.map_map measurable_snd (measurable_permPairMap 1 σ⁻¹)]
  have hcomp : Prod.snd ∘ permPairMap (d := d) 1 σ⁻¹ =
      (fun (Y : Database d n) j => Y (σ⁻¹ j)) ∘ Prod.snd := by ext p; simp [permPairMap_apply]
  have hsnd1 : (altMeasure d n ρ 1).map Prod.snd = stdDatabaseMeasure d n := by
    rw [← map_swap_altMeasure_one d n hρ, Measure.map_map measurable_snd measurable_swap]
    exact map_fst_altMeasure d n ρ 1
  rw [hcomp, ← Measure.map_map (by fun_prop) measurable_snd, hsnd1]
  exact (measurePreserving_perm_stdDatabaseMeasure d n σ⁻¹).map_eq

private def flattenSubset {d n k : ℕ} (T : Finset (Fin n)) (hT : T.card = k)
    (X : Database d n) (m : Fin (d * k)) : ℝ :=
  let eT : Fin k ≃ T := (Fintype.equivFinOfCardEq (by simpa using hT)).symm
  X (eT (finProdFinEquiv.symm m).2).1 (finProdFinEquiv.symm m).1

private lemma map_flattenSubset_stdDatabaseMeasure {d n k : ℕ} (T : Finset (Fin n))
    (hT : T.card = k) :
    (stdDatabaseMeasure d n).map (flattenSubset T hT) =
      Measure.pi fun _ : Fin (d * k) => gaussianReal 0 1 := by
  classical
  have hφ_meas : Measurable (flattenSubset (d := d) T hT) := by unfold flattenSubset; fun_prop
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hφ_meas (MeasurableSet.univ_pi hs), stdDatabaseMeasure_eq]
  simp_rw [stdGaussianRow_eq]
  let eT : Fin k ≃ T := (Fintype.equivFinOfCardEq (by simpa using hT)).symm
  let idx : Fin (d * k) → Fin n × Fin d :=
    fun m => ((eT (finProdFinEquiv.symm m).2).1, (finProdFinEquiv.symm m).1)
  have hidx_inj : Function.Injective idx := fun m₁ m₂ h => finProdFinEquiv.symm.injective
    (Prod.ext (congrArg Prod.snd h) (eT.injective (Subtype.ext (congrArg Prod.fst h))))
  let box : Fin n → Fin d → Set ℝ := fun i j =>
    if h : ∃ m : Fin (d * k), idx m = (i, j) then s h.choose else Set.univ
  have hpre : flattenSubset T hT ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i : Fin n => Set.univ.pi (box i) := by
    ext X; simp only [Set.mem_preimage, Set.mem_univ_pi, flattenSubset, box]
    refine ⟨fun hX i j => ?_, fun hX m => ?_⟩
    · split_ifs with h
      · convert hX h.choose using 2
        exacts [(congrArg Prod.fst h.choose_spec).symm, (congrArg Prod.snd h.choose_spec).symm]
      · exact Set.mem_univ _
    · have hex : ∃ m' : Fin (d * k), idx m' = idx m := ⟨m, rfl⟩
      have hXm := hX (idx m).1 (idx m).2
      change X (idx m).1 (idx m).2 ∈
        (if h : ∃ m' : Fin (d * k), idx m' = idx m then s h.choose else Set.univ) at hXm
      rwa [dite_eq_left hex, hidx_inj hex.choose_spec] at hXm
  rw [hpre, Measure.pi_pi]
  have hrow : ∀ i : Fin n,
      (Measure.pi fun _ : Fin d => (gaussianReal 0 1 : Measure ℝ)) (Set.univ.pi (box i)) =
        ∏ j : Fin d, gaussianReal 0 1 (box i j) := fun i => Measure.pi_pi _ _
  simp_rw [hrow]
  rw [← Finset.prod_product', Finset.univ_product_univ,
    ← Finset.prod_mul_prod_compl (Finset.univ.image idx)]
  have hcompl : (∏ q ∈ (Finset.univ.image idx)ᶜ, gaussianReal 0 1 (box q.1 q.2)) = 1 := by
    refine Finset.prod_eq_one fun q hq => ?_
    rw [Finset.mem_compl, Finset.mem_image] at hq; push Not at hq
    have hnot : ¬ ∃ m : Fin (d * k), idx m = (q.1, q.2) :=
      fun ⟨m, hm⟩ => hq m (Finset.mem_univ m) hm
    simp [box, hnot]
  rw [hcompl, mul_one, Finset.prod_image (fun m₁ _ m₂ _ h => hidx_inj h)]
  refine Finset.prod_congr rfl fun m _ => ?_
  have hex : ∃ m' : Fin (d * k), idx m' = idx m := ⟨m, rfl⟩
  change gaussianReal 0 1
    (if h : ∃ m' : Fin (d * k), idx m' = idx m then s h.choose else Set.univ) = _
  rw [dite_eq_left hex, hidx_inj hex.choose_spec]

/-- Lower-tail chi-squared bound for the sum of squared row norms over a `k`-element subset `T`
under `stdDatabaseMeasure d n` (`app-Converse.tex`, Equation `eq: first-moment-1`). -/
theorem chiSq_lower_tail_subset {d n k : ℕ} (T : Finset (Fin n)) (hT : T.card = k) {w : ℝ}
    (hw : w < (d : ℝ) * k) :
    (stdDatabaseMeasure d n).real {X | ∑ i ∈ T, vecNormSq (X i) ≤ w} ≤
      Real.exp (-((d : ℝ) * k - w) ^ 2 / (4 * ((d : ℝ) * k))) := by
  have hφ_meas : Measurable (flattenSubset (d := d) T hT) := by unfold flattenSubset; fun_prop
  have hsum_eq : ∀ X : Database d n,
      ∑ m : Fin (d * k), flattenSubset T hT X m ^ 2 = ∑ i ∈ T, vecNormSq (X i) := by
    intro X; unfold flattenSubset
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Equiv.symm_apply_apply, ← vecNormSq_apply]
    rw [Equiv.sum_comp (Fintype.equivFinOfCardEq (by simpa using hT)).symm
        (fun u : T => vecNormSq (X u.1)),
      Finset.sum_coe_sort T (fun i => vecNormSq (X i))]
  set t : ℝ := (d : ℝ) * k - w
  have hpre : {X : Database d n | ∑ i ∈ T, vecNormSq (X i) ≤ w} =
      flattenSubset T hT ⁻¹'
        {x : Fin (d * k) → ℝ | ∑ m : Fin (d * k), (1 : ℝ) * (x m ^ 2 - 1) ≤ -t} := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, one_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_mul, hsum_eq X, t]
    constructor <;> intro h <;> linarith
  rw [hpre, ← map_measureReal_apply hφ_meas (measurableSet_le (by fun_prop) measurable_const),
    map_flattenSubset_stdDatabaseMeasure T hT]
  have hlm :=
    laurent_massart (d := d * k) (fun _ => (1 : ℝ)) (fun _ => zero_le_one) (sub_pos.mpr hw)
  convert hlm using 3; simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_mul]

private lemma integral_sum_mul_matrix_pi {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∫ y : ι → ℝ, (∑ i : ι, ∑ j : ι, y i * (A i j * y j))
      ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = A.trace := by
  classical
  let P := Measure.pi fun _ : ι => gaussianReal 0 1
  let φ : (ι → ℝ) → EuclideanSpace ℝ ι := WithLp.toLp 2
  have hmap : P.map φ = stdGaussian (EuclideanSpace ℝ ι) := by
    simpa [P, φ] using (ProbabilityTheory.map_pi_eq_stdGaussian (ι := ι))
  have hquad (x : ι → ℝ) :
      ⟪φ x, A.toEuclideanLin (φ x)⟫ = ∑ i : ι, ∑ j : ι, x i * (A i j * x j) := by
    simp [φ, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm, Finset.mul_sum]
  change ∫ y : ι → ℝ, (∑ i : ι, ∑ j : ι, y i * (A i j * y j)) ∂P = A.trace
  rw [← integral_inner_toEuclideanLin_stdGaussian hA, ← hmap,
    integral_map (by fun_prop : Measurable φ).aemeasurable (by fun_prop)]
  simp_rw [hquad]

private def chaosBlockMatrix (N : ℕ) (ρ : ℝ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.of fun u v => match u, v with
    | Sum.inl i, Sum.inl j => if i = j then |ρ| else 0
    | Sum.inl i, Sum.inr j => if i = j then Real.sign ρ * Real.sqrt (1 - ρ ^ 2) / 2 else 0
    | Sum.inr i, Sum.inl j => if i = j then Real.sign ρ * Real.sqrt (1 - ρ ^ 2) / 2 else 0
    | Sum.inr _, Sum.inr _ => 0

private lemma isHermitian_chaosBlockMatrix (N : ℕ) (ρ : ℝ) :
    (chaosBlockMatrix N ρ).IsHermitian := by
  ext u v; simp only [Matrix.conjTranspose_apply, star_trivial, chaosBlockMatrix, Matrix.of_apply]
  cases u <;> cases v <;> simp [eq_comm]

private lemma trace_chaosBlockMatrix (N : ℕ) (ρ : ℝ) :
    (chaosBlockMatrix N ρ).trace = (N : ℝ) * |ρ| := by
  simp [Matrix.trace, Fintype.sum_sum_type, chaosBlockMatrix]

private lemma diagNormSq_chaosBlockMatrix (N : ℕ) (ρ : ℝ) :
    ∑ u : Fin N ⊕ Fin N, (chaosBlockMatrix N ρ u u) ^ 2 = (N : ℝ) * ρ ^ 2 := by
  simp [Fintype.sum_sum_type, chaosBlockMatrix, sq_abs]

private lemma diagSupNorm_chaosBlockMatrix {N : ℕ} (hN : 1 ≤ N) (ρ : ℝ) :
    (⨆ u : Fin N ⊕ Fin N, |chaosBlockMatrix N ρ u u|) = |ρ| := by
  have : Nonempty (Fin N ⊕ Fin N) := ⟨Sum.inl ⟨0, by omega⟩⟩
  have hbdd : BddAbove (Set.range fun u : Fin N ⊕ Fin N => |chaosBlockMatrix N ρ u u|) :=
    (Set.finite_range _).bddAbove
  refine le_antisymm (ciSup_le fun u => ?_) ?_
  · cases u <;> simp [chaosBlockMatrix]
  · refine (le_of_eq ?_).trans (le_ciSup hbdd (Sum.inl ⟨0, by omega⟩))
    simp [chaosBlockMatrix]

private lemma chaosOffDiag_chaosBlockMatrix_sq (N : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) (hρ_ne : ρ ≠ 0) :
    chaosOffDiag (chaosBlockMatrix N ρ) * chaosOffDiag (chaosBlockMatrix N ρ) =
      ((1 - ρ ^ 2) / 4) • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) := by
  ext u v
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  have hsign : Real.sign ρ ^ 2 = 1 := by
    rcases lt_or_gt_of_ne hρ_ne with hneg | hpos
    · rw [Real.sign_of_neg hneg]; norm_num
    · rw [Real.sign_of_pos hpos]; norm_num
  have hhalf_sq : (Real.sign ρ * Real.sqrt (1 - ρ ^ 2) / 2) ^ 2 = (1 - ρ ^ 2) / 4 := by
    calc (Real.sign ρ * Real.sqrt (1 - ρ ^ 2) / 2) ^ 2
        = Real.sign ρ ^ 2 * Real.sqrt (1 - ρ ^ 2) ^ 2 / 4 := by ring
      _ = (1 - ρ ^ 2) / 4 := by
          rw [hsign, Real.sq_sqrt (by nlinarith [abs_lt.1 hρ]), one_mul]
  cases u <;> cases v <;>
    simp [chaosBlockMatrix, Matrix.diagonal_apply, Matrix.smul_apply,
      Matrix.one_apply, ← sq, hhalf_sq]

private lemma eigenvalues_sq_chaosOffDiag (N : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) (hρ_ne : ρ ≠ 0)
    (u : Fin N ⊕ Fin N) :
    (isHermitian_chaosOffDiag (isHermitian_chaosBlockMatrix N ρ)).eigenvalues u ^ 2 =
      (1 - ρ ^ 2) / 4 := by
  let hO := isHermitian_chaosOffDiag (isHermitian_chaosBlockMatrix N ρ)
  let O := chaosOffDiag (chaosBlockMatrix N ρ)
  let v := hO.eigenvectorBasis u
  have hv_ne : v ≠ 0 := hO.eigenvectorBasis.orthonormal.ne_zero u
  have heig1 : O.toEuclideanLin v = hO.eigenvalues u • v := hO.toEuclideanLin_eigenvectorBasis u
  have heig2 : (O * O).toEuclideanLin v = (hO.eigenvalues u ^ 2) • v := by
    have hmul : (O * O).toEuclideanLin v = O.toEuclideanLin (O.toEuclideanLin v) := by
      ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hmul, heig1, map_smul, heig1, smul_smul, sq]
  have hsq_lin : (O * O).toEuclideanLin v = ((1 - ρ ^ 2) / 4) • v := by
    rw [chaosOffDiag_chaosBlockMatrix_sq N hρ hρ_ne]; ext i; simp [Matrix.toEuclideanLin]
  exact smul_left_injective ℝ hv_ne (heig2.symm.trans hsq_lin)

private lemma offSupNorm_chaosBlockMatrix_le {N : ℕ} (hN : 1 ≤ N) {ρ : ℝ} (hρ : |ρ| < 1)
    (hρ_ne : ρ ≠ 0) :
    let hO := isHermitian_chaosOffDiag (isHermitian_chaosBlockMatrix N ρ)
    (⨆ u : Fin N ⊕ Fin N, |hO.eigenvalues u|) ≤ Real.sqrt (1 - ρ ^ 2) / 2 := by
  have : Nonempty (Fin N ⊕ Fin N) := ⟨Sum.inl ⟨0, by omega⟩⟩
  intro hO
  have h1 : 0 ≤ 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  refine ciSup_le fun u => ?_
  have habs_sq : |hO.eigenvalues u| ^ 2 = (Real.sqrt (1 - ρ ^ 2) / 2) ^ 2 := by
    rw [sq_abs, eigenvalues_sq_chaosOffDiag N hρ hρ_ne u, div_pow, Real.sq_sqrt h1]; norm_num
  have hnonneg1 : 0 ≤ |hO.eigenvalues u| := abs_nonneg _
  have hnonneg2 : 0 ≤ Real.sqrt (1 - ρ ^ 2) / 2 := by positivity
  nlinarith

/-- Gaussian-chaos upper tail bound for `\mathrm{sign}(\rho) \sum_{i \in T}`
`X_i^\mathsf{T} Y_{\sigma_i}` under `altMeasure d n ρ σ`
(`app-Converse.tex`, Equation `eq: first-moment-2-mid`). -/
theorem signedInner_upper_tail_subset {d n k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {ρ : ℝ} (hρ : |ρ| < 1) (hρ_ne : ρ ≠ 0) (σ : Equiv.Perm (Fin n))
    (T : Finset (Fin n)) (hT : T.card = k) {s : ℝ} (hs : 0 < s) :
    (altMeasure d n ρ σ).real
        {p | vTrunc d ρ (fun _ => s) k ≤ Real.sign ρ * ∑ i ∈ T, vecInner (p.1 i) (p.2 (σ i))} ≤
      2 * Real.exp (-(k : ℝ) *
        ((|ρ| * Real.sqrt d * s / 4) *
          min (1 / |ρ|) (min (2 / Real.sqrt (1 - ρ ^ 2))
            (min (s / (|ρ| * Real.sqrt d)) (4 * |ρ| * s / ((1 - ρ ^ 2) * Real.sqrt d)))))) := by
  let N : ℕ := d * k
  have hN : 1 ≤ N := Nat.mul_pos hd hk
  have : Nonempty (Fin N ⊕ Fin N) := ⟨Sum.inl ⟨0, by omega⟩⟩
  let φ₁ := flattenSubset (d := d) T hT
  have hφ₁_meas : Measurable φ₁ := by unfold φ₁ flattenSubset; fun_prop
  have hmap₁ : (stdDatabaseMeasure d n).map φ₁ = Measure.pi fun _ : Fin N => gaussianReal 0 1 :=
    map_flattenSubset_stdDatabaseMeasure T hT
  let ψPair : DatabasePair d n → (Fin N ⊕ Fin N → ℝ) := fun q => Sum.elim (φ₁ q.1) (φ₁ q.2)
  have hψ_meas : Measurable ψPair := by
    refine measurable_pi_iff.mpr fun u => ?_
    cases u <;> simp only [ψPair, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have hmap_pair :
      (nullMeasure d n).map ψPair = Measure.pi fun _ : Fin N ⊕ Fin N => gaussianReal 0 1 := by
    refine (Measure.pi_eq fun u hu => ?_).symm
    rw [Measure.map_apply hψ_meas (MeasurableSet.univ_pi hu), nullMeasure_eq]
    have hpre : ψPair ⁻¹' Set.univ.pi u =
        (φ₁ ⁻¹' Set.univ.pi fun i => u (Sum.inl i)) ×ˢ
          (φ₁ ⁻¹' Set.univ.pi fun j => u (Sum.inr j)) := by
      ext q; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, ψPair]
      refine ⟨fun h => ⟨fun i => h (Sum.inl i), fun j => h (Sum.inr j)⟩, ?_⟩
      rintro ⟨h1, h2⟩ (i | j)
      · exact h1 i
      · exact h2 j
    rw [hpre, Measure.prod_prod,
      ← Measure.map_apply hφ₁_meas (MeasurableSet.univ_pi fun _ => hu _),
      ← Measure.map_apply hφ₁_meas (MeasurableSet.univ_pi fun _ => hu _),
      hmap₁, Measure.pi_pi, Measure.pi_pi, Fintype.prod_sum_type]
  let A := chaosBlockMatrix N ρ
  have hA := isHermitian_chaosBlockMatrix N ρ
  have hquad_eq : ∀ q : DatabasePair d n,
      (∑ u : Fin N ⊕ Fin N, ∑ v : Fin N ⊕ Fin N, ψPair q u * (A u v * ψPair q v)) =
        Real.sign ρ * ∑ i ∈ T, vecInner (q.1 i) (corrStep ρ (q.1 i) (q.2 i)) := by
    intro q
    simp only [Fintype.sum_sum_type, ψPair, A, chaosBlockMatrix, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.sum_const_zero, add_zero]
    rw [← Finset.sum_add_distrib]; unfold φ₁ flattenSubset
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Equiv.symm_apply_apply]
    let eT : Fin k ≃ T := (Fintype.equivFinOfCardEq (by simpa using hT)).symm
    have hsum_T :
        ∑ x : Fin k, ∑ m : Fin d,
            (q.1 (eT x).1 m * (|ρ| * q.1 (eT x).1 m) +
              q.1 (eT x).1 m * (Real.sign ρ * Real.sqrt (1 - ρ ^ 2) / 2 * q.2 (eT x).1 m) +
              q.2 (eT x).1 m * (Real.sign ρ * Real.sqrt (1 - ρ ^ 2) / 2 * q.1 (eT x).1 m)) =
          ∑ u : T, ∑ m : Fin d,
            (q.1 u.1 m * (|ρ| * q.1 u.1 m) +
              q.1 u.1 m * (Real.sign ρ * Real.sqrt (1 - ρ ^ 2) / 2 * q.2 u.1 m) +
              q.2 u.1 m * (Real.sign ρ * Real.sqrt (1 - ρ ^ 2) / 2 * q.1 u.1 m)) :=
      Fintype.sum_equiv eT _ _ fun _ => rfl
    rw [hsum_T, Finset.sum_coe_sort T (fun i => ∑ m : Fin d,
      (q.1 i m * (|ρ| * q.1 i m) +
        q.1 i m * (Real.sign ρ * Real.sqrt (1 - ρ ^ 2) / 2 * q.2 i m) +
        q.2 i m * (Real.sign ρ * Real.sqrt (1 - ρ ^ 2) / 2 * q.1 i m))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [vecInner_apply, corrStep_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hsign_mul : Real.sign ρ * ρ = |ρ| := by
      rcases lt_trichotomy ρ 0 with h | rfl | h
      · rw [Real.sign_of_neg h, abs_of_neg h]; ring
      · simp
      · rw [Real.sign_of_pos h, abs_of_pos h]; ring
    calc q.1 i m * (|ρ| * q.1 i m) +
            q.1 i m * (Real.sign ρ * Real.sqrt (1 - ρ ^ 2) / 2 * q.2 i m) +
            q.2 i m * (Real.sign ρ * Real.sqrt (1 - ρ ^ 2) / 2 * q.1 i m)
        = (Real.sign ρ * ρ) * q.1 i m ^ 2 +
            Real.sign ρ * Real.sqrt (1 - ρ ^ 2) * q.1 i m * q.2 i m := by rw [hsign_mul]; ring
      _ = Real.sign ρ * (q.1 i m * (ρ * q.1 i m + Real.sqrt (1 - ρ ^ 2) * q.2 i m)) := by ring
  set t : ℝ := 4 * |ρ| * Real.sqrt d * k * s
  have hρ_pos : 0 < |ρ| := abs_pos.mpr hρ_ne
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have ht : 0 < t := by dsimp [t]; positivity
  have htrace : (∫ y : Fin N ⊕ Fin N → ℝ,
      (∑ u : Fin N ⊕ Fin N, ∑ v : Fin N ⊕ Fin N, y u * (A u v * y v))
        ∂(Measure.pi fun _ : Fin N ⊕ Fin N => gaussianReal 0 1)) = (N : ℝ) * |ρ| := by
    rw [integral_sum_mul_matrix_pi hA, trace_chaosBlockMatrix]
  let S_chaos : Set (Fin N ⊕ Fin N → ℝ) :=
    {x | (∑ u : Fin N ⊕ Fin N, ∑ v : Fin N ⊕ Fin N, x u * (A u v * x v)) -
      (∫ y : Fin N ⊕ Fin N → ℝ,
        (∑ u : Fin N ⊕ Fin N, ∑ v : Fin N ⊕ Fin N, y u * (A u v * y v))
          ∂(Measure.pi fun _ : Fin N ⊕ Fin N => gaussianReal 0 1)) ≥ t}
  have hmeas_alt : MeasurableSet
      {p : DatabasePair d n |
        vTrunc d ρ (fun _ => s) k ≤ Real.sign ρ * ∑ i ∈ T, vecInner (p.1 i) (p.2 (σ i))} :=
    measurableSet_le measurable_const
      (measurable_const.mul (Finset.measurable_sum _ fun _ _ => by fun_prop))
  have hpre_alt :
      (corrMap ρ σ) ⁻¹'
        {p : DatabasePair d n |
          vTrunc d ρ (fun _ => s) k ≤ Real.sign ρ * ∑ i ∈ T, vecInner (p.1 i) (p.2 (σ i))} =
      ψPair ⁻¹' S_chaos := by
    ext q
    have hinv_id : ∀ x : Fin n, σ⁻¹ (σ x) = x := fun x => Equiv.symm_apply_apply σ x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, corrMap_apply, hinv_id,
      vTrunc_apply, S_chaos, hquad_eq q, htrace, t]
    have hNcast : (N : ℝ) * |ρ| = |ρ| * (d : ℝ) * (k : ℝ) := by dsimp [N]; push_cast; ring
    rw [hNcast]; constructor <;> intro h <;> linarith
  rw [altMeasure_eq, map_measureReal_apply (measurable_corrMap ρ σ) hmeas_alt, hpre_alt,
    ← map_measureReal_apply hψ_meas (measurableSet_le measurable_const (by fun_prop)), hmap_pair]
  refine (gaussian_chaos_pi hA ht).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  have h1mρ : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  have hdiag2 : ∑ u : Fin N ⊕ Fin N, (A u u) ^ 2 = (N : ℝ) * ρ ^ 2 :=
    diagNormSq_chaosBlockMatrix N ρ
  have hdiagInf : (⨆ u : Fin N ⊕ Fin N, |A u u|) = |ρ| := diagSupNorm_chaosBlockMatrix hN ρ
  have hoffInf := offSupNorm_chaosBlockMatrix_le hN hρ hρ_ne
  have hoff2_eq : ∑ u : Fin N ⊕ Fin N, (isHermitian_chaosOffDiag hA).eigenvalues u ^ 2 =
      (1 - ρ ^ 2) * ((d : ℝ) * (k : ℝ)) / 2 := by
    simp only [eigenvalues_sq_chaosOffDiag N hρ hρ_ne, Finset.sum_const, Finset.card_univ,
      Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
    dsimp [N]; push_cast; ring
  rw [hdiag2, hdiagInf, hoff2_eq]
  have hNreal : (N : ℝ) = (d : ℝ) * (k : ℝ) := by dsimp [N]; push_cast; rfl
  have hdsq : Real.sqrt d ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
  have hsqrt_ne : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
  have hterm1 : s / (|ρ| * Real.sqrt d) ≤ t / (2 * ((N : ℝ) * ρ ^ 2)) := by
    rw [hNreal, le_div_iff₀ (by positivity)]; dsimp [t]
    calc s / (|ρ| * Real.sqrt d) * (2 * ((d : ℝ) * (k : ℝ) * ρ ^ 2))
        = s / (|ρ| * Real.sqrt d) * (2 * ((d : ℝ) * (k : ℝ) * |ρ| ^ 2)) := by rw [sq_abs]
      _ = 2 * |ρ| * (d : ℝ) * (k : ℝ) * s / Real.sqrt d := by field_simp
      _ ≤ 4 * |ρ| * (d : ℝ) * (k : ℝ) * s / Real.sqrt d := by gcongr; norm_num
      _ = 4 * |ρ| * Real.sqrt d * (k : ℝ) * s := by field_simp; nlinarith
  have hterm3 : 4 * |ρ| * s / ((1 - ρ ^ 2) * Real.sqrt d) ≤
      t / (2 * ((1 - ρ ^ 2) * ((d : ℝ) * (k : ℝ)) / 2)) := by
    refine le_of_eq ?_; dsimp [t]; field_simp; nlinarith
  have hterm4 : 2 / Real.sqrt (1 - ρ ^ 2) ≤
      1 / ⨆ u : Fin N ⊕ Fin N, |(isHermitian_chaosOffDiag hA).eigenvalues u| := by
    let g : Fin N ⊕ Fin N → ℝ := fun u => |(isHermitian_chaosOffDiag hA).eigenvalues u|
    let u₀ : Fin N ⊕ Fin N := Sum.inl ⟨0, by omega⟩
    have hg0_sq : g u₀ ^ 2 = (1 - ρ ^ 2) / 4 := by
      dsimp [g]; rw [sq_abs, eigenvalues_sq_chaosOffDiag N hρ hρ_ne u₀]
    have hg0_pos : 0 < g u₀ := by
      have hne : g u₀ ≠ 0 := fun h => by rw [h, zero_pow two_ne_zero] at hg0_sq; linarith
      exact lt_of_le_of_ne (abs_nonneg _) hne.symm
    have hsup_pos : 0 < ⨆ u, g u :=
      hg0_pos.trans_le (le_ciSup (Set.Finite.bddAbove (Set.finite_range g)) u₀)
    calc 2 / Real.sqrt (1 - ρ ^ 2) = 1 / (Real.sqrt (1 - ρ ^ 2) / 2) := by ring
      _ ≤ 1 / ⨆ u, g u := div_le_div_of_nonneg_left zero_le_one hsup_pos hoffInf
  have hm2_le :
      min (1 / |ρ|) (min (2 / Real.sqrt (1 - ρ ^ 2))
        (min (s / (|ρ| * Real.sqrt d)) (4 * |ρ| * s / ((1 - ρ ^ 2) * Real.sqrt d)))) ≤
      min (t / (2 * ((N : ℝ) * ρ ^ 2)))
        (min (1 / |ρ|) (min (t / (2 * ((1 - ρ ^ 2) * ((d : ℝ) * (k : ℝ)) / 2)))
          (1 / ⨆ u : Fin N ⊕ Fin N, |(isHermitian_chaosOffDiag hA).eigenvalues u|))) :=
    le_min ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)) |>.trans hterm1)
      (le_min (min_le_left _ _)
        (le_min
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)) |>.trans hterm3)
          ((min_le_right _ _).trans (min_le_left _ _) |>.trans hterm4)))
  have ht16_nn : 0 ≤ t / 16 := by positivity
  have hmul_le := mul_le_mul_of_nonneg_left hm2_le ht16_nn
  have ht_eq : t / 16 = (k : ℝ) * (|ρ| * Real.sqrt d * s / 4) := by dsimp [t]; ring
  linarith

/-- Finite geometric tail bound `\sum_{k = k^*}^n e^{-k \psi} \le e^{-k^* \psi} / (1 - e^{-\psi})`
for `\psi > 0`. -/
theorem sum_Icc_exp_neg_mul_le (kStar n : ℕ) {ψ : ℝ} (hψ : 0 < ψ) :
    ∑ k ∈ Finset.Icc kStar n, Real.exp (-(k : ℝ) * ψ) ≤
      Real.exp (-(kStar : ℝ) * ψ) / (1 - Real.exp (-ψ)) := by
  have hexp_lt : Real.exp (-ψ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hexp_nn : 0 ≤ Real.exp (-ψ) := Real.exp_nonneg _
  have hterm : ∀ k ∈ Finset.Icc kStar n,
      Real.exp (-(k : ℝ) * ψ) = Real.exp (-(kStar : ℝ) * ψ) * Real.exp (-ψ) ^ (k - kStar) := by
    intro k hk; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1
    rw [Nat.cast_sub (Finset.mem_Icc.mp hk).1]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hinj : Set.InjOn (fun k => k - kStar) (Finset.Icc kStar n) := fun k₁ hk₁ k₂ hk₂ h => by
    dsimp at h; have := (Finset.mem_Icc.mp hk₁).1; have := (Finset.mem_Icc.mp hk₂).1; omega
  have hsub : (Finset.Icc kStar n).image (fun k => k - kStar) ⊆ Finset.range (n + 1) := by
    intro j hj; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    rw [Finset.mem_range]; have := (Finset.mem_Icc.mp hk).2; omega
  have hsum_le : ∑ k ∈ Finset.Icc kStar n, Real.exp (-ψ) ^ (k - kStar) ≤
      ∑ j ∈ Finset.range (n + 1), Real.exp (-ψ) ^ j := by
    rw [← Finset.sum_image hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hexp_nn _
  calc Real.exp (-(kStar : ℝ) * ψ) * ∑ k ∈ Finset.Icc kStar n, Real.exp (-ψ) ^ (k - kStar)
      ≤ Real.exp (-(kStar : ℝ) * ψ) * (1 - Real.exp (-ψ))⁻¹ :=
        mul_le_mul_of_nonneg_left
          (hsum_le.trans (sum_le_hasSum _ (fun _ _ => pow_nonneg hexp_nn _)
            (hasSum_geometric_of_lt_one hexp_nn hexp_lt)))
          (Real.exp_nonneg _)
    _ = Real.exp (-(kStar : ℝ) * ψ) / (1 - Real.exp (-ψ)) := (div_eq_mul_inv _ _).symm

/-- Per-permutation truncation failure bound (`app-Converse.tex`, line 244):
`1 - \mathbb{P}_{1|\sigma}(\Gamma_\sigma) \le 4 e^{-k^* \psi} / (1 - e^{-\psi})`. -/
theorem one_sub_altMeasure_truncationEvent_le {d n kStar : ℕ} (hd : 1 ≤ d) (hkStar : 1 ≤ kStar)
    {ρ : ℝ} (hρ : |ρ| < 1) (hρ_ne : ρ ≠ 0) (σ : Equiv.Perm (Fin n))
    (r s : ℕ → ℝ) (hr : ∀ k ∈ Finset.Icc kStar n, 0 < r k)
    (hs : ∀ k ∈ Finset.Icc kStar n, 0 < s k)
    {ψ : ℝ} (hψ_pos : 0 < ψ)
    (hψ : ∀ k ∈ Finset.Icc kStar n, ψ ≤ psi1Term n r k ∧ ψ ≤ psi2Term d n ρ s k) :
    1 - (altMeasure d n ρ σ).real (truncationEvent d n ρ σ kStar (wTrunc d r) (vTrunc d ρ s)) ≤
      4 * Real.exp (-(kStar : ℝ) * ψ) / (1 - Real.exp (-ψ)) := by
  rw [← MeasureTheory.probReal_compl_eq_one_sub (measurableSet_truncationEvent d n ρ σ kStar _ _)]
  have hcov : (truncationEvent d n ρ σ kStar (wTrunc d r) (vTrunc d ρ s))ᶜ ⊆
      ⋃ k ∈ Finset.Icc kStar σ.fixedPointCount, ⋃ T ∈ σ.fixedPointFinset.powersetCard k,
        ({p : DatabasePair d n | ∑ i ∈ T, vecNormSq (p.1 i) ≤ wTrunc d r k} ∪
         ({p : DatabasePair d n | ∑ i ∈ T, vecNormSq (p.2 i) ≤ wTrunc d r k} ∪
          {p : DatabasePair d n |
            vTrunc d ρ s k ≤ Real.sign ρ * ∑ i ∈ T, vecInner (p.1 i) (p.2 (σ i))})) := by
    intro p hp
    simp only [truncationEvent_def, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_and_or,
      not_lt] at hp
    obtain ⟨k, hk, T, hT, hcond⟩ := hp
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨k, hk, T, hT, hcond⟩
  refine (measureReal_mono hcov (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le (Finset.Icc kStar σ.fixedPointCount) _).trans ?_)
  have hfp_le_n : σ.fixedPointCount ≤ n := by
    simpa [Fintype.card_fin] using σ.fixedPointCount_le_card
  have hinner_le : ∀ k ∈ Finset.Icc kStar σ.fixedPointCount,
      (altMeasure d n ρ σ).real
          (⋃ T ∈ σ.fixedPointFinset.powersetCard k,
            ({p : DatabasePair d n | ∑ i ∈ T, vecNormSq (p.1 i) ≤ wTrunc d r k} ∪
             ({p : DatabasePair d n | ∑ i ∈ T, vecNormSq (p.2 i) ≤ wTrunc d r k} ∪
              {p : DatabasePair d n |
                vTrunc d ρ s k ≤ Real.sign ρ * ∑ i ∈ T, vecInner (p.1 i) (p.2 (σ i))}))) ≤
        2 * Real.exp (-(k : ℝ) * ψ) + 2 * Real.exp (-(k : ℝ) * ψ) := by
    intro k hk
    have hk_ge : kStar ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_le_fp : k ≤ σ.fixedPointCount := (Finset.mem_Icc.mp hk).2
    have hk_le_n : k ≤ n := hk_le_fp.trans hfp_le_n
    have hk_mem_n : k ∈ Finset.Icc kStar n := Finset.mem_Icc.mpr ⟨hk_ge, hk_le_n⟩
    have hk1 : 1 ≤ k := hkStar.trans hk_ge
    have hn1 : 1 ≤ n := hk1.trans hk_le_n
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    refine (measureReal_biUnion_finset_le (σ.fixedPointFinset.powersetCard k) _).trans ?_
    have hT_le : ∀ T ∈ σ.fixedPointFinset.powersetCard k,
        (altMeasure d n ρ σ).real
            ({p : DatabasePair d n | ∑ i ∈ T, vecNormSq (p.1 i) ≤ wTrunc d r k} ∪
             ({p : DatabasePair d n | ∑ i ∈ T, vecNormSq (p.2 i) ≤ wTrunc d r k} ∪
              {p : DatabasePair d n |
                vTrunc d ρ s k ≤ Real.sign ρ * ∑ i ∈ T, vecInner (p.1 i) (p.2 (σ i))})) ≤
          2 * Real.exp (-(k : ℝ) * r k ^ 2) +
            2 * Real.exp (-(k : ℝ) * ((|ρ| * Real.sqrt d * s k / 4) *
              min (1 / |ρ|) (min (2 / Real.sqrt (1 - ρ ^ 2))
                (min (s k / (|ρ| * Real.sqrt d))
                  (4 * |ρ| * s k / ((1 - ρ ^ 2) * Real.sqrt d)))))) := by
      intro T hT_mem
      have hT_card : T.card = k := (Finset.mem_powersetCard.mp hT_mem).2
      have hw_lt : wTrunc d r k < (d : ℝ) * k := by
        rw [wTrunc_apply]; have hrk := hr k hk_mem_n
        have : 0 < 2 * Real.sqrt d * k * r k := by positivity
        linarith
      have hmeas_inner : MeasurableSet
          {X : Database d n | ∑ i ∈ T, vecNormSq (X i) ≤ wTrunc d r k} :=
        measurableSet_le (Finset.measurable_sum _ fun _ _ => by fun_prop) measurable_const
      have hchi_le :
          (stdDatabaseMeasure d n).real {X | ∑ i ∈ T, vecNormSq (X i) ≤ wTrunc d r k} ≤
            Real.exp (-(k : ℝ) * r k ^ 2) := by
        refine (chiSq_lower_tail_subset T hT_card hw_lt).trans_eq ?_
        congr 1; rw [wTrunc_apply]
        have hdsq : Real.sqrt d ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
        have hne : (d : ℝ) * (k : ℝ) ≠ 0 := by positivity
        field_simp; nlinarith
      have hX_tail :
          (altMeasure d n ρ σ).real
              {p : DatabasePair d n | ∑ i ∈ T, vecNormSq (p.1 i) ≤ wTrunc d r k} ≤
            Real.exp (-(k : ℝ) * r k ^ 2) := by
        change (altMeasure d n ρ σ).real
          (Prod.fst ⁻¹' {X : Database d n | ∑ i ∈ T, vecNormSq (X i) ≤ wTrunc d r k}) ≤ _
        rw [← map_measureReal_apply measurable_fst hmeas_inner, map_fst_altMeasure]; exact hchi_le
      have hY_tail :
          (altMeasure d n ρ σ).real
              {p : DatabasePair d n | ∑ i ∈ T, vecNormSq (p.2 i) ≤ wTrunc d r k} ≤
            Real.exp (-(k : ℝ) * r k ^ 2) := by
        change (altMeasure d n ρ σ).real
          (Prod.snd ⁻¹' {Y : Database d n | ∑ i ∈ T, vecNormSq (Y i) ≤ wTrunc d r k}) ≤ _
        rw [← map_measureReal_apply measurable_snd hmeas_inner, map_snd_altMeasure d n hρ σ]
        exact hchi_le
      have hXY_tail := signedInner_upper_tail_subset hd hk1 hρ hρ_ne σ T hT_card (hs k hk_mem_n)
      have hv_eq : vTrunc d ρ (fun _ => s k) k = vTrunc d ρ s k := by simp [vTrunc_apply]
      rw [hv_eq] at hXY_tail
      have hu1 := measureReal_union_le (μ := altMeasure d n ρ σ)
        {p : DatabasePair d n | ∑ i ∈ T, vecNormSq (p.1 i) ≤ wTrunc d r k}
        ({p : DatabasePair d n | ∑ i ∈ T, vecNormSq (p.2 i) ≤ wTrunc d r k} ∪
         {p : DatabasePair d n |
           vTrunc d ρ s k ≤ Real.sign ρ * ∑ i ∈ T, vecInner (p.1 i) (p.2 (σ i))})
      have hu2 := measureReal_union_le (μ := altMeasure d n ρ σ)
        {p : DatabasePair d n | ∑ i ∈ T, vecNormSq (p.2 i) ≤ wTrunc d r k}
        {p : DatabasePair d n |
          vTrunc d ρ s k ≤ Real.sign ρ * ∑ i ∈ T, vecInner (p.1 i) (p.2 (σ i))}
      linarith
    refine (Finset.sum_le_sum hT_le).trans ?_
    rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    have hchoose : (Nat.choose σ.fixedPointFinset.card k : ℝ) ≤ (Real.exp 1 * n / k) ^ k := by
      have hle_n : Nat.choose σ.fixedPointFinset.card k ≤ Nat.choose n k :=
        Nat.choose_le_choose k (by rw [← σ.fixedPointCount_def]; exact hfp_le_n)
      exact (Nat.cast_le.mpr hle_n).trans (choose_le_exp_div_pow hk1)
    have hpow_exp : (Real.exp 1 * n / k) ^ k =
        Real.exp ((k : ℝ) * Real.log (Real.exp 1 * n / k)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), mul_comm]
    have hchoose_mul : ∀ x : ℝ, ψ ≤ x - Real.log (Real.exp 1 * n / k) →
        (Nat.choose σ.fixedPointFinset.card k : ℝ) * (2 * Real.exp (-(k : ℝ) * x)) ≤
          2 * Real.exp (-(k : ℝ) * ψ) := by
      intro x hx
      calc (Nat.choose σ.fixedPointFinset.card k : ℝ) * (2 * Real.exp (-(k : ℝ) * x))
          ≤ Real.exp ((k : ℝ) * Real.log (Real.exp 1 * n / k)) *
              (2 * Real.exp (-(k : ℝ) * x)) :=
            mul_le_mul_of_nonneg_right (hchoose.trans_eq hpow_exp) (by positivity)
        _ = 2 * Real.exp (-(k : ℝ) * (x - Real.log (Real.exp 1 * n / k))) := by
            rw [← mul_assoc, mul_comm _ 2, mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ 2 * Real.exp (-(k : ℝ) * ψ) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) zero_le_two
    obtain ⟨hψ1, hψ2⟩ := hψ k hk_mem_n
    rw [psi1Term_apply] at hψ1; rw [psi2Term_apply] at hψ2
    have hpart1 := hchoose_mul (r k ^ 2) (by linarith)
    have hpart2 := hchoose_mul _ hψ2
    rw [mul_add]
    exact add_le_add hpart1 hpart2
  refine (Finset.sum_le_sum hinner_le).trans ?_
  calc ∑ k ∈ Finset.Icc kStar σ.fixedPointCount,
        (2 * Real.exp (-(k : ℝ) * ψ) + 2 * Real.exp (-(k : ℝ) * ψ))
      = 4 * ∑ k ∈ Finset.Icc kStar σ.fixedPointCount, Real.exp (-(k : ℝ) * ψ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ 4 * ∑ k ∈ Finset.Icc kStar n, Real.exp (-(k : ℝ) * ψ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_right hfp_le_n) fun _ _ _ => Real.exp_nonneg _) (by norm_num)
    _ ≤ 4 * (Real.exp (-(kStar : ℝ) * ψ) / (1 - Real.exp (-ψ))) :=
        mul_le_mul_of_nonneg_left (sum_Icc_exp_neg_mul_le kStar n hψ_pos) (by norm_num)
    _ = 4 * Real.exp (-(kStar : ℝ) * ψ) / (1 - Real.exp (-ψ)) := by ring

/-- **Truncated first-order moment bound** (`lemma: truncated-first`, `5-Converse.tex`, lines
51–60): for any prior `\pi`, `1 \le d`, `1 \le k^*`, `|\rho| < 1`, `\rho \ne 0`, and positive
sequences `r_k, s_k` whose per-`k` exponents satisfy `\psi \le \min(\psi_1(k), \psi_2(k))` with
`\psi > 0`,
`1 - \mathbb{E}_0[\tilde{L}] \le 4 e^{-k^* \psi} / (1 - e^{-\psi})`. -/
theorem truncated_first_moment_le {d n kStar : ℕ} (hd : 1 ≤ d) (hkStar : 1 ≤ kStar)
    {ρ : ℝ} (hρ : |ρ| < 1) (hρ_ne : ρ ≠ 0) (π : PMF (Equiv.Perm (Fin n)))
    (r s : ℕ → ℝ) (hr : ∀ k ∈ Finset.Icc kStar n, 0 < r k)
    (hs : ∀ k ∈ Finset.Icc kStar n, 0 < s k)
    {ψ : ℝ} (hψ_pos : 0 < ψ)
    (hψ : ∀ k ∈ Finset.Icc kStar n, ψ ≤ psi1Term n r k ∧ ψ ≤ psi2Term d n ρ s k) :
    1 - ∫ p, truncatedLikelihoodRatio d n ρ π kStar (wTrunc d r) (vTrunc d ρ s) p
        ∂(nullMeasure d n) ≤
      4 * Real.exp (-(kStar : ℝ) * ψ) / (1 - Real.exp (-ψ)) := by
  rw [integral_truncatedLikelihoodRatio_null d n hρ π]
  have hpi_sum : ∑ σ : Equiv.Perm (Fin n), (π σ).toReal = 1 := by
    have hpi : ∑ σ : Equiv.Perm (Fin n), π σ = 1 := by simpa [tsum_fintype] using π.tsum_coe
    rw [← ENNReal.toReal_sum (fun σ _ => π.apply_ne_top σ), hpi, ENNReal.toReal_one]
  calc
    1 - ∑ σ : Equiv.Perm (Fin n),
          (π σ).toReal *
            (altMeasure d n ρ σ).real (truncationEvent d n ρ σ kStar (wTrunc d r) (vTrunc d ρ s))
      = (∑ σ : Equiv.Perm (Fin n), (π σ).toReal) -
          ∑ σ : Equiv.Perm (Fin n),
            (π σ).toReal *
              (altMeasure d n ρ σ).real
                (truncationEvent d n ρ σ kStar (wTrunc d r) (vTrunc d ρ s)) := by rw [hpi_sum]
    _ = ∑ σ : Equiv.Perm (Fin n),
          (π σ).toReal *
            (1 - (altMeasure d n ρ σ).real
              (truncationEvent d n ρ σ kStar (wTrunc d r) (vTrunc d ρ s))) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun σ _ => by ring
    _ ≤ ∑ σ : Equiv.Perm (Fin n),
          (π σ).toReal * (4 * Real.exp (-(kStar : ℝ) * ψ) / (1 - Real.exp (-ψ))) :=
        Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
          (one_sub_altMeasure_truncationEvent_le hd hkStar hρ hρ_ne σ r s hr hs hψ_pos hψ)
          ENNReal.toReal_nonneg
    _ = 4 * Real.exp (-(kStar : ℝ) * ψ) / (1 - Real.exp (-ψ)) := by
        rw [← Finset.sum_mul, hpi_sum, one_mul]

/-- **Asymptotic truncated first-order moment convergence** (`lemma: truncated-first`,
`5-Converse.tex`, line 61): if `k^*_m \to \infty` and the per-`k` exponents `\psi_1, \psi_2` are
bounded below by a fixed `\psi > 0`, then `\mathbb{E}_0[\tilde{L}] \to 1`. -/
theorem truncated_first_moment_tendsto {d n kStar : ℕ → ℕ} {ρ : ℕ → ℝ}
    (π : ∀ m, PMF (Equiv.Perm (Fin (n m))))
    (r s : ℕ → ℕ → ℝ) {ψ : ℝ} (hψ_pos : 0 < ψ)
    (hd : ∀ᶠ m in Filter.atTop, 1 ≤ d m)
    (hρ : ∀ᶠ m in Filter.atTop, |ρ m| < 1)
    (hρ_ne : ∀ᶠ m in Filter.atTop, ρ m ≠ 0)
    (hk_tend : Filter.Tendsto kStar Filter.atTop Filter.atTop)
    (hr : ∀ᶠ m in Filter.atTop, ∀ k ∈ Finset.Icc (kStar m) (n m), 0 < r m k)
    (hs : ∀ᶠ m in Filter.atTop, ∀ k ∈ Finset.Icc (kStar m) (n m), 0 < s m k)
    (hψ : ∀ᶠ m in Filter.atTop, ∀ k ∈ Finset.Icc (kStar m) (n m),
      ψ ≤ psi1Term (n m) (r m) k ∧ ψ ≤ psi2Term (d m) (n m) (ρ m) (s m) k) :
    Filter.Tendsto
      (fun m => ∫ p : DatabasePair (d m) (n m),
        truncatedLikelihoodRatio (d m) (n m) (ρ m) (π m)
          (kStar m) (wTrunc (d m) (r m)) (vTrunc (d m) (ρ m) (s m)) p
          ∂(nullMeasure (d m) (n m)))
      Filter.atTop (nhds 1) := by
  have hk1 : ∀ᶠ m in Filter.atTop, 1 ≤ kStar m :=
    hk_tend.eventually (Filter.eventually_ge_atTop 1)
  have hbounds : ∀ᶠ m in Filter.atTop,
      1 - 4 * Real.exp (-(kStar m : ℝ) * ψ) / (1 - Real.exp (-ψ)) ≤
        (∫ p : DatabasePair (d m) (n m),
          truncatedLikelihoodRatio (d m) (n m) (ρ m) (π m)
            (kStar m) (wTrunc (d m) (r m)) (vTrunc (d m) (ρ m) (s m)) p
            ∂(nullMeasure (d m) (n m))) ∧
      (∫ p : DatabasePair (d m) (n m),
          truncatedLikelihoodRatio (d m) (n m) (ρ m) (π m)
            (kStar m) (wTrunc (d m) (r m)) (vTrunc (d m) (ρ m) (s m)) p
            ∂(nullMeasure (d m) (n m))) ≤ 1 := by
    filter_upwards [hd, hk1, hρ, hρ_ne, hr, hs, hψ] with m hdm hkm hρm hρm_ne hrm hsm hψm
    have h1 := truncated_first_moment_le hdm hkm hρm hρm_ne (π m) (r m) (s m) hrm hsm hψ_pos hψm
    refine ⟨by linarith, ?_⟩
    rw [← integral_bayesLikelihoodRatio_null (d m) (n m) hρm (π m)]
    exact integral_mono
      (integrable_truncatedLikelihoodRatio_null (d m) (n m) hρm (π m) (kStar m)
        (wTrunc (d m) (r m)) (vTrunc (d m) (ρ m) (s m)))
      (integrable_bayesLikelihoodRatio_null (d m) (n m) hρm (π m))
      (truncatedLikelihoodRatio_le_bayesLikelihoodRatio (d m) (n m) (ρ m) (π m) (kStar m)
        (wTrunc (d m) (r m)) (vTrunc (d m) (ρ m) (s m)))
  have hneg : Filter.Tendsto (fun m => -(kStar m : ℝ) * ψ) Filter.atTop Filter.atBot := by
    have hk_r : Filter.Tendsto (fun m => (kStar m : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp hk_tend
    simpa only [Function.comp_def, neg_mul] using
      tendsto_neg_atTop_atBot.comp (hk_r.atTop_mul_const hψ_pos)
  have htail : Filter.Tendsto
      (fun m => 4 * Real.exp (-(kStar m : ℝ) * ψ) / (1 - Real.exp (-ψ)))
      Filter.atTop (nhds 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp hneg).const_mul 4).div_const (1 - Real.exp (-ψ))
  have hlow : Filter.Tendsto
      (fun m => 1 - 4 * Real.exp (-(kStar m : ℝ) * ψ) / (1 - Real.exp (-ψ)))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub htail
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    (Filter.Eventually.mono hbounds fun _ h => h.1)
    (Filter.Eventually.mono hbounds fun _ h => h.2)

end TruncatedFirstMoment

end Papers.arxiv_2206_12011

end
