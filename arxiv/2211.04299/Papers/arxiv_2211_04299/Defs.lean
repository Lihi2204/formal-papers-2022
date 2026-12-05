module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matilde Gargiani, Dominic Liao-McPherson, Andrea Zanelli, and John Lygeros, "Inexact GMRES Policy
Iteration for Large-Scale Markov Decision Processes", arXiv:2211.04299 (v1),
https://arxiv.org/abs/2211.04299v1. Original paper copyright (c) 2022 Matilde Gargiani, Dominic
Liao-McPherson, Andrea Zanelli, and John Lygeros, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# MDP Foundations: Policies, Transition Matrices, and Cumulative Discounted Cost

Problem setting foundations for finite-state infinite-horizon discounted Markov decision processes
(`arXiv:2211.04299v1`, Section 2): admissible stationary deterministic policies, row-stochastic
policy transition matrices, stage-cost vectors, and cumulative discounted cost vectors together
with their path-space Markov chain expectation law.

## Main declarations

- `Papers.arxiv_2211_04299.policySet`, `Papers.arxiv_2211_04299.policyMatrix`,
  `Papers.arxiv_2211_04299.policyCostVec`: admissible stationary policy set $\Pi$, induced
  row-stochastic transition matrix $P^\pi$, and policy stage-cost vector $g^\pi$.
- `Papers.arxiv_2211_04299.policyCost`, `Papers.arxiv_2211_04299.policyKernel`,
  `Papers.arxiv_2211_04299.integral_sum_range_markovChainLaw_policyKernel`,
  `Papers.arxiv_2211_04299.tendsto_integral_sum_range_markovChainLaw_policyKernel`: cumulative
  discounted cost $V^\pi$ and its identification with the infinite-horizon expected discounted cost
  under `TauCeti.Probability.markovChainLaw`.

## Source correspondence

Corresponds to `ifacconf.tex` (`\label{sec:problem_setting}`,
lines 69–80):
- Admissible policies $\Pi$, transition matrix $P^\pi$, and stage-cost vector $g^\pi$ (lines 71–80):
  `policySet`, `finite_policySet`, `nonempty_policySet`, `policyMatrix`,
  `policyMatrix_mem_rowStochastic`, `linfty_opNorm_policyMatrix_eq_one`, `policyCostVec`.
- `\label{eq: cost of pi}` (lines 73–79): `policyCost`, `policyKernel`,
  `integral_sum_range_markovChainLaw_policyKernel`,
  `tendsto_integral_sum_range_markovChainLaw_policyKernel`,
  `tendsto_integral_sum_range_markovChainLaw_policyKernel_of_Ioo`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2211_04299

open scoped BigOperators ENNReal NNReal Topology Matrix Matrix.Norms.Operator ProbabilityTheory

/-! ### 1. Admissible Policies, Row-Stochastic Transition Matrices, and Stage Costs -/

section PolicySetBasic
variable {S A : Type*}

/-- Set $\Pi$ of admissible deterministic stationary control policies $\pi : S \to A$ satisfying
$\pi(s) \in \mathcal{A}(s)$ for every state $s \in S$. -/
def policySet (adm : S → Finset A) : Set (S → A) :=
  {π | ∀ s, π s ∈ adm s}

/-- Definitional unfolding of `policySet`. -/
lemma policySet_def (adm : S → Finset A) :
    policySet adm = {π | ∀ s, π s ∈ adm s} := (rfl)

@[simp, grind =]
lemma mem_policySet_iff {adm : S → Finset A} {π : S → A} :
    π ∈ policySet adm ↔ ∀ s, π s ∈ adm s := Iff.rfl

/-- If every state $s \in S$ admits at least one allowed action, `policySet adm` is nonempty. -/
theorem nonempty_policySet {adm : S → Finset A} (hadm : ∀ s, (adm s).Nonempty) :
    (policySet adm).Nonempty :=
  ⟨fun s ↦ (hadm s).choose, fun s ↦ (hadm s).choose_spec⟩

/-- On a finite state space $S$ with finite admissible action sets, `policySet adm` is finite. -/
theorem finite_policySet [Finite S] (adm : S → Finset A) : (policySet adm).Finite :=
  (Set.Finite.pi' fun s ↦ (adm s).finite_toSet).subset fun _ hπ s ↦ hπ s

/-- Stage-cost vector $g^\pi \in \mathbb{R}^S$ induced by a policy $\pi : S \to A$, with entries
$g^\pi(s) = g(s, \pi(s))$. -/
def policyCostVec (g : S → A → ℝ) (π : S → A) : S → ℝ :=
  fun s ↦ g s (π s)

/-- Definitional unfolding of `policyCostVec`. -/
lemma policyCostVec_def (g : S → A → ℝ) (π : S → A) :
    policyCostVec g π = fun s ↦ g s (π s) := (rfl)

@[simp, grind =]
lemma policyCostVec_apply (g : S → A → ℝ) (π : S → A) (s : S) :
    policyCostVec g π s = g s (π s) := (rfl)

/-- Transition probability matrix $P^\pi \in \mathbb{R}^{S \times S}$ induced by a policy
$\pi : S \to A$, with entries $[P^\pi]_{s s'} = P(s, \pi(s), s')$. -/
def policyMatrix (P : S → A → PMF S) (π : S → A) : Matrix S S ℝ :=
  fun s s' ↦ (P s (π s) s').toReal

/-- Definitional unfolding of `policyMatrix`. -/
lemma policyMatrix_def (P : S → A → PMF S) (π : S → A) :
    policyMatrix P π = fun s s' ↦ (P s (π s) s').toReal := (rfl)

@[simp, grind =]
lemma policyMatrix_apply (P : S → A → PMF S) (π : S → A) (s s' : S) :
    policyMatrix P π s s' = (P s (π s) s').toReal := (rfl)

/-- Every entry of `policyMatrix P π` is nonnegative. -/
theorem policyMatrix_nonneg (P : S → A → PMF S) (π : S → A) (s s' : S) :
    0 ≤ policyMatrix P π s s' :=
  ENNReal.toReal_nonneg

/-- Every entry of `policyMatrix P π` is at most $1$. -/
theorem policyMatrix_le_one (P : S → A → PMF S) (π : S → A) (s s' : S) :
    policyMatrix P π s s' ≤ 1 := by
  rw [policyMatrix_apply, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (P s (π s)) s')

end PolicySetBasic

section PolicyMatrixFintype
variable {S A : Type*} [Fintype S]

/-- Each row of `policyMatrix P π` sums to $1$. -/
@[grind =]
theorem sum_policyMatrix_eq_one (P : S → A → PMF S) (π : S → A) (s : S) :
    ∑ s' : S, policyMatrix P π s s' = 1 :=
  PMF.sum_toReal_eq_one (P s (π s))

/-- Right-multiplying `policyMatrix P π` by a constant vector leaves that constant vector fixed. -/
@[simp, grind =]
theorem policyMatrix_mulVec_const (P : S → A → PMF S) (π : S → A) (c : ℝ) :
    policyMatrix P π *ᵥ Function.const S c = Function.const S c := by
  ext s
  simp only [Matrix.mulVec, dotProduct, Function.const_apply, ← Finset.sum_mul,
    sum_policyMatrix_eq_one, one_mul]

private lemma sum_nnnorm_policyMatrix_row (P : S → A → PMF S) (π : S → A) (s : S) :
    ∑ s' : S, ‖policyMatrix P π s s'‖₊ = 1 := by
  apply NNReal.coe_injective
  push_cast
  have hrow : ∀ s' : S, ‖policyMatrix P π s s'‖ = policyMatrix P π s s' :=
    fun s' ↦ Real.norm_of_nonneg (policyMatrix_nonneg P π s s')
  simp_rw [hrow]
  exact sum_policyMatrix_eq_one P π s

/-- The induced $\ell_\infty$ operator norm of `policyMatrix P π` is at most $1$. -/
theorem linfty_opNorm_policyMatrix_le_one (P : S → A → PMF S) (π : S → A) :
    ‖policyMatrix P π‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def]
  exact_mod_cast Finset.sup_le fun s _ ↦ (sum_nnnorm_policyMatrix_row P π s).le

/-- On a nonempty finite state space, `policyMatrix P π` has $\ell_\infty$ operator norm $1$. -/
@[simp, grind =]
theorem linfty_opNorm_policyMatrix_eq_one [Nonempty S] (P : S → A → PMF S) (π : S → A) :
    ‖policyMatrix P π‖ = 1 := by
  rw [Matrix.linfty_opNorm_def]
  simp_rw [sum_nnnorm_policyMatrix_row P π]
  rw [Finset.sup_const Finset.univ_nonempty (1 : ℝ≥0), NNReal.coe_one]

/-- Applying `policyMatrix P π` is nonexpansive in the supremum norm on `S → ℝ`. -/
theorem norm_policyMatrix_mulVec_le (P : S → A → PMF S) (π : S → A) (V : S → ℝ) :
    ‖policyMatrix P π *ᵥ V‖ ≤ ‖V‖ :=
  (Matrix.linfty_opNorm_mulVec (policyMatrix P π) V).trans
    ((mul_le_mul_of_nonneg_right (linfty_opNorm_policyMatrix_le_one P π)
      (norm_nonneg V)).trans_eq (one_mul ‖V‖))

private lemma norm_iterate_policyMatrix_mulVec_le (P : S → A → PMF S) (π : S → A) (V : S → ℝ)
    (t : ℕ) : ‖(fun W ↦ policyMatrix P π *ᵥ W)^[t] V‖ ≤ ‖V‖ := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (norm_policyMatrix_mulVec_le P π _).trans ih

end PolicyMatrixFintype

section PolicyMatrixRowStochastic
variable {S A : Type*} [Fintype S] [DecidableEq S]

/-- For every policy $\pi$, `policyMatrix P π` belongs to the submonoid `Matrix.rowStochastic ℝ S`
of row-stochastic matrices. -/
theorem policyMatrix_mem_rowStochastic (P : S → A → PMF S) (π : S → A) :
    policyMatrix P π ∈ Matrix.rowStochastic ℝ S :=
  Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨policyMatrix_nonneg P π, sum_policyMatrix_eq_one P π⟩

/-- Every matrix power `(policyMatrix P π) ^ t` is row-stochastic. -/
theorem pow_policyMatrix_mem_rowStochastic (P : S → A → PMF S) (π : S → A) (t : ℕ) :
    policyMatrix P π ^ t ∈ Matrix.rowStochastic ℝ S :=
  (Matrix.rowStochastic ℝ S).pow_mem (policyMatrix_mem_rowStochastic P π) t

end PolicyMatrixRowStochastic

/-! ### 2. Cumulative Discounted Cost and Markov-Chain Path-Space Expectation -/

section PolicyCost
variable {S A : Type*} [Fintype S]

/-- Cumulative infinite-horizon discounted cost vector $V^\pi \in \mathbb{R}^S$ induced by a
policy $\pi : S \to A$, defined coordinatewise via the iterated transition operator by
$V^\pi(s) = \sum_{t=0}^\infty \gamma^t ((P^\pi)^t g^\pi)(s)$. -/
def policyCost (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ) (π : S → A) : S → ℝ :=
  fun s ↦ ∑' t : ℕ, γ ^ t * ((fun V ↦ policyMatrix P π *ᵥ V)^[t] (policyCostVec g π) s)

/-- Definitional unfolding of `policyCost`. -/
lemma policyCost_def (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ) (π : S → A) :
    policyCost P g γ π =
      fun s ↦ ∑' t : ℕ, γ ^ t * ((fun V ↦ policyMatrix P π *ᵥ V)^[t] (policyCostVec g π) s) :=
  (rfl)

lemma policyCost_apply (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ) (π : S → A) (s : S) :
    policyCost P g γ π s =
      ∑' t : ℕ, γ ^ t * ((fun V ↦ policyMatrix P π *ᵥ V)^[t] (policyCostVec g π) s) :=
  (rfl)

/-- Vector-valued summability of $\gamma^t (P^\pi)^t g^\pi$ in `S → ℝ` when $\|\gamma\| < 1$. -/
theorem summable_policyCost_vec (P : S → A → PMF S) (g : S → A → ℝ) {γ : ℝ} (hγ : ‖γ‖ < 1)
    (π : S → A) :
    Summable (fun t : ℕ ↦ γ ^ t • (fun V ↦ policyMatrix P π *ᵥ V)^[t] (policyCostVec g π)) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg γ) hγ).mul_right ‖policyCostVec g π‖) fun t ↦ ?_
  rw [norm_smul, norm_pow]
  exact mul_le_mul_of_nonneg_left
    (norm_iterate_policyMatrix_mulVec_le P π (policyCostVec g π) t) (pow_nonneg (norm_nonneg γ) t)

/-- Coordinatewise summability of the discounted stage-cost series at state $s$ when
$\|\gamma\| < 1$. -/
theorem summable_policyCost_term (P : S → A → PMF S) (g : S → A → ℝ) {γ : ℝ} (hγ : ‖γ‖ < 1)
    (π : S → A) (s : S) :
    Summable
      (fun t : ℕ ↦ γ ^ t * ((fun V ↦ policyMatrix P π *ᵥ V)^[t] (policyCostVec g π) s)) := by
  have h := (ContinuousLinearMap.proj (R := ℝ) s).summable (summable_policyCost_vec P g hγ π)
  simpa only [Function.comp_def, ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]
    using h

/-- Vector `tsum` representation $V^\pi = \sum_{t=0}^\infty \gamma^t (P^\pi)^t g^\pi$ when
$\|\gamma\| < 1$. -/
theorem policyCost_eq_tsum (P : S → A → PMF S) (g : S → A → ℝ) {γ : ℝ} (hγ : ‖γ‖ < 1)
    (π : S → A) :
    policyCost P g γ π =
      ∑' t : ℕ, γ ^ t • (fun V ↦ policyMatrix P π *ᵥ V)^[t] (policyCostVec g π) := by
  ext s
  have h := ((ContinuousLinearMap.proj (R := ℝ) s).map_tsum (summable_policyCost_vec P g hγ π)).symm
  simpa only [policyCost_apply, ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul] using h

/-- Matrix-power representation $V^\pi(s) = \sum_{t=0}^\infty \gamma^t ((P^\pi)^t g^\pi)(s)$. -/
theorem policyCost_eq_tsum_pow [DecidableEq S] (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ)
    (π : S → A) (s : S) :
    policyCost P g γ π s = ∑' t : ℕ, γ ^ t * (((policyMatrix P π ^ t) *ᵥ policyCostVec g π) s) := by
  have hiter : ∀ t : ℕ, (fun V ↦ policyMatrix P π *ᵥ V)^[t] (policyCostVec g π) =
      (policyMatrix P π ^ t) *ᵥ policyCostVec g π := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih => rw [Function.iterate_succ_apply', ih, Matrix.mulVec_mulVec, ← pow_succ']
  simp_rw [policyCost_apply, hiter]

end PolicyCost

section PolicyMarkovChainLaw
variable {S A : Type*} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Homogeneous Markov transition kernel on $S$ induced by a deterministic stationary policy
$\pi : S \to A$, sending each state $s$ to $(P(s, \pi(s))).\mathrm{toMeasure}$. -/
def policyKernel (P : S → A → PMF S) (π : S → A) : ProbabilityTheory.Kernel S S :=
  ProbabilityTheory.Kernel.ofFunOfCountable fun s ↦ (P s (π s)).toMeasure

/-- Definitional unfolding of `policyKernel`. -/
lemma policyKernel_def (P : S → A → PMF S) (π : S → A) :
    policyKernel P π = ProbabilityTheory.Kernel.ofFunOfCountable fun s ↦ (P s (π s)).toMeasure :=
  (rfl)

@[simp, grind =]
lemma policyKernel_apply (P : S → A → PMF S) (π : S → A) (s : S) :
    policyKernel P π s = (P s (π s)).toMeasure := (rfl)

/-- For every policy $\pi$, `policyKernel P π` is a Markov kernel on $S$. -/
scoped instance instIsMarkovKernelPolicyKernel (P : S → A → PMF S) (π : S → A) :
    ProbabilityTheory.IsMarkovKernel (policyKernel P π) :=
  ⟨fun s ↦ by rw [policyKernel_apply]; infer_instance⟩

private lemma integral_comp_policyKernel (P : S → A → PMF S) (π : S → A)
    (ν : MeasureTheory.Measure S) [MeasureTheory.IsFiniteMeasure ν] (f : S → ℝ) :
    ∫ y, f y ∂(policyKernel P π ∘ₘ ν) = ∫ x, (policyMatrix P π *ᵥ f) x ∂ν := by
  rw [MeasureTheory.integral_fintype .of_finite, MeasureTheory.integral_fintype .of_finite]
  have hmeas : ∀ y : S, (policyKernel P π ∘ₘ ν).real {y} =
      ∑ x : S, ν.real {x} * policyMatrix P π x y := fun y ↦ by
    rw [MeasureTheory.measureReal_def,
      MeasureTheory.Measure.bind_apply (MeasurableSet.singleton y)
        (ProbabilityTheory.Kernel.aemeasurable _),
      MeasureTheory.lintegral_fintype]
    rw [ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top
      (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_ne_top ν {x})]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ENNReal.toReal_mul, mul_comm, MeasureTheory.measureReal_def, policyKernel_apply,
      PMF.toMeasure_apply_singleton _ y (MeasurableSet.singleton y), policyMatrix_apply]
  simp_rw [hmeas, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, mul_assoc, ← Finset.mul_sum]

private lemma integral_eval_markovChainLaw_policyKernel (P : S → A → PMF S) (π : S → A)
    (f : S → ℝ) (t : ℕ) (s : S) :
    ∫ ω, f (ω t) ∂(TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac s)
      (policyKernel P π)) = (fun V ↦ policyMatrix P π *ᵥ V)^[t] f s := by
  induction t generalizing f with
  | zero =>
    rw [← MeasureTheory.integral_map (measurable_pi_apply 0).aemeasurable
      (Measurable.of_discrete.aestronglyMeasurable),
      TauCeti.Probability.markovChainLaw_map_eval_zero, MeasureTheory.integral_dirac,
      Function.iterate_zero_apply]
  | succ t ih =>
    rw [← MeasureTheory.integral_map (measurable_pi_apply (t + 1)).aemeasurable
      (Measurable.of_discrete.aestronglyMeasurable),
      TauCeti.Probability.markovChainLaw_map_eval_succ,
      integral_comp_policyKernel P π _ f,
      MeasureTheory.integral_map (measurable_pi_apply t).aemeasurable
        (Measurable.of_discrete.aestronglyMeasurable),
      ih (policyMatrix P π *ᵥ f), Function.iterate_succ_apply]

/-- Finite-horizon Markov-chain path-space expectation identity: for every initial state $s \in S$
and horizon $T \in \mathbb{N}$, the expected discounted cost over $\{0, \dots, T - 1\}$ under
`markovChainLaw (Measure.dirac s) (policyKernel P π)` equals
$\sum_{t=0}^{T-1} \gamma^t ((P^\pi)^t g^\pi)(s)$. -/
theorem integral_sum_range_markovChainLaw_policyKernel (P : S → A → PMF S) (g : S → A → ℝ)
    (γ : ℝ) (π : S → A) (s : S) (T : ℕ) :
    ∫ ω, (∑ t ∈ Finset.range T, γ ^ t * g (ω t) (π (ω t)))
      ∂(TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac s) (policyKernel P π)) =
      ∑ t ∈ Finset.range T,
        γ ^ t * ((fun V ↦ policyMatrix P π *ᵥ V)^[t] (policyCostVec g π) s) := by
  let μ := TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac s) (policyKernel P π)
  have hint_term : ∀ t : ℕ, MeasureTheory.Integrable
      (fun ω : ℕ → S ↦ γ ^ t * g (ω t) (π (ω t))) μ := fun t ↦
    MeasureTheory.Integrable.of_bound
      ((Measurable.of_discrete (f := fun x : S ↦ γ ^ t * g x (π x))).comp
        (measurable_pi_apply t)).aestronglyMeasurable
      ‖fun x : S ↦ γ ^ t * g x (π x)‖ (.of_forall fun ω ↦
        norm_le_pi_norm (fun x : S ↦ γ ^ t * g x (π x)) (ω t))
  have hint_sum : ∀ n : ℕ, MeasureTheory.Integrable
      (fun ω : ℕ → S ↦ ∑ t ∈ Finset.range n, γ ^ t * g (ω t) (π (ω t))) μ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ihn =>
      exact (ihn.add (hint_term n)).congr (.of_forall fun ω ↦ (Finset.sum_range_succ _ _).symm)
  induction T with
  | zero => simp
  | succ T ih =>
    simp_rw [Finset.sum_range_succ]
    rw [MeasureTheory.integral_add (hint_sum T) (hint_term T), ih,
      MeasureTheory.integral_const_mul]
    have heval := integral_eval_markovChainLaw_policyKernel P π (policyCostVec g π) T s
    simpa only [policyCostVec_apply] using congrArg (fun x ↦
      ∑ t ∈ Finset.range T, γ ^ t * ((fun V ↦ policyMatrix P π *ᵥ V)^[t] (policyCostVec g π) s) +
        γ ^ T * x) heval

/-- Infinite-horizon Markov-chain path-space expectation limit: when $\|\gamma\| < 1$, the
finite-horizon expected discounted cost converges as $T \to \infty$ to `policyCost P g γ π s`. -/
theorem tendsto_integral_sum_range_markovChainLaw_policyKernel (P : S → A → PMF S)
    (g : S → A → ℝ) {γ : ℝ} (hγ : ‖γ‖ < 1) (π : S → A) (s : S) :
    Filter.Tendsto
      (fun T : ℕ ↦ ∫ ω, (∑ t ∈ Finset.range T, γ ^ t * g (ω t) (π (ω t)))
        ∂(TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac s) (policyKernel P π)))
      Filter.atTop (nhds (policyCost P g γ π s)) := by
  simp_rw [integral_sum_range_markovChainLaw_policyKernel, policyCost_apply]
  exact (summable_policyCost_term P g hγ π s).hasSum.tendsto_sum_nat

/-- Specialization of `tendsto_integral_sum_range_markovChainLaw_policyKernel` to
$\gamma \in (0, 1)$. -/
theorem tendsto_integral_sum_range_markovChainLaw_policyKernel_of_Ioo (P : S → A → PMF S)
    (g : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (π : S → A) (s : S) :
    Filter.Tendsto
      (fun T : ℕ ↦ ∫ ω, (∑ t ∈ Finset.range T, γ ^ t * g (ω t) (π (ω t)))
        ∂(TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac s) (policyKernel P π)))
      Filter.atTop (nhds (policyCost P g γ π s)) :=
  tendsto_integral_sum_range_markovChainLaw_policyKernel P g
    (by rw [Real.norm_eq_abs]; exact abs_lt.mpr ⟨by linarith, hγ₁⟩) π s

end PolicyMarkovChainLaw

end Papers.arxiv_2211_04299

end
end
