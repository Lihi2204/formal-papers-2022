module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Måns Karlsson, Ola Hössjer, "Classification
   Under Partial Reject Options", arXiv:2202.14011, https://arxiv.org/abs/2202.14011. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.NaiveBayes
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Statistical Model, Ordered Posteriors, and Optimal Classifiers

Formalization of Section 2 of Karlsson and Hössjer, *Classification
Under Partial Reject Options* (`arXiv:2202.14011`), establishing the Bayesian finite-class model,
simplex bounds for Bayes posterior probabilities, ascending and descending order statistics of
posteriors, conditional value functions, global expected rewards, pointwise and global Bayes
optimality, and optimality and error-dominance properties of the Maximum Aposteriori (MAP)
classifier.

Reuses `ProbabilityTheory.bayesDiscriminant`, `ProbabilityTheory.bayesMarginalDensity`,
`ProbabilityTheory.bayesPosterior`, `ProbabilityTheory.sum_bayesPosterior_eq_one`,
`ProbabilityTheory.IsMAPClass`, and `ProbabilityTheory.mapClassify` directly from
`PaperLib.Statistics.Bayesian.NaiveBayes`.

## Main declarations

* `Papers.arxiv_2202_14011.bayesMarginalDensity_nonneg`,
  `Papers.arxiv_2202_14011.bayesPosterior_nonneg`,
  `Papers.arxiv_2202_14011.bayesPosterior_le_one`,
  `Papers.arxiv_2202_14011.bayesMarginalDensity_mul_bayesPosterior`: nonnegativity, unit-interval
  bounds, and totalized denominator clearing for the Bayes posterior distribution.
* `Papers.arxiv_2202_14011.orderedAsc`, `Papers.arxiv_2202_14011.orderedDesc`,
  `Papers.arxiv_2202_14011.monotone_orderedAsc`,
  `Papers.arxiv_2202_14011.antitone_orderedDesc`,
  `Papers.arxiv_2202_14011.orderedAsc_rev_eq_orderedDesc`,
  `Papers.arxiv_2202_14011.orderedDesc_zero_eq_sup'`,
  `Papers.arxiv_2202_14011.le_orderedDesc_zero`,
  `Papers.arxiv_2202_14011.sum_orderedDesc_eq_sum`,
  `Papers.arxiv_2202_14011.inv_nat_le_orderedDesc_zero`: sorted posterior probabilities
  $p_{(1)} \le \dots \le p_{(N)}$, monotonicity/antitonicity, maximum characterization, and the
  pigeonhole lower bound $1 / N \le p_{(N)}$.
* `Papers.arxiv_2202_14011.condValue`, `Papers.arxiv_2202_14011.expectedReward`,
  `Papers.arxiv_2202_14011.expectedReward_eq_integral_bayesMarginalDensity_mul_condValue`,
  `Papers.arxiv_2202_14011.IsBayesOptimalAt`,
  `Papers.arxiv_2202_14011.expectedReward_le_of_isBayesOptimalAt`: conditional value function
  $V(z; \mathcal{I})$, expected reward $\bar{V}$, marginal-posterior disintegration, and pointwise
  to global Bayes optimality.
* `Papers.arxiv_2202_14011.mapReward`, `Papers.arxiv_2202_14011.mapSingleton`,
  `Papers.arxiv_2202_14011.card_mapSingleton`,
  `Papers.arxiv_2202_14011.isMAPClass_sortDesc_zero`,
  `Papers.arxiv_2202_14011.isBayesOptimalAt_mapReward_mapSingleton`,
  `Papers.arxiv_2202_14011.isBayesOptimalAt_mapReward_mapClassify`,
  `Papers.arxiv_2202_14011.condValue_compl_mapReward_gt_of_lt_half`,
  `Papers.arxiv_2202_14011.expectedReward_compl_mapReward_gt_of_lt_half`: MAP reward function,
  singleton firm-decision classifier, Bayes optimality of the MAP rule, and strict dominance of
  misclassification probability over correct classification probability when $p_{(N)} < 1 / 2$.
* `Papers.arxiv_2202_14011.exists_nondegenerate_threeClass_witness`: non-degenerate three-class
  concrete model with distinct nonuniform priors and nonconstant densities verifying joint
  hypotheses.

## Source correspondence

From `Class_part_reject_6.tex`, Section 2:

* Equations `(\ref{Hi})`, `(\ref{pi})`: `bayesMarginalDensity_nonneg`, `bayesPosterior_nonneg`,
  `bayesPosterior_le_one`, `bayesMarginalDensity_mul_bayesPosterior` (with
  `ProbabilityTheory.bayesPosterior`, `ProbabilityTheory.bayesMarginalDensity`, and
  `ProbabilityTheory.sum_bayesPosterior_eq_one`).
* Equation `(\ref{pOrdered})`: `orderedAsc`, `orderedDesc`, `monotone_orderedAsc`,
  `antitone_orderedDesc`, `orderedAsc_rev_eq_orderedDesc`, `orderedDesc_zero_eq_sup'`,
  `le_orderedDesc_zero`, `orderedDesc_nonneg`, `orderedDesc_le_sum`, `sum_orderedDesc_eq_sum`,
  `inv_nat_le_orderedDesc_zero`, `orderedDesc_zero_pos`.
* Equations `(\ref{V})`, `(\ref{Vz})`: `condValue`, `expectedReward`,
  `expectedReward_eq_integral_bayesMarginalDensity_mul_condValue`, `IsBayesOptimalAt`,
  `expectedReward_le_of_isBayesOptimalAt`.
* Equations `(\ref{hIMAP})`, `(\ref{hISizeOne})`, `(\ref{RMAP})`: `mapReward`, `mapSingleton`,
  `card_mapSingleton`, `isMAPClass_sortDesc_zero`, `condValue_mapReward_singleton`,
  `condValue_mapReward_eq_zero_of_card_ne_one`, `condValue_mapReward_le_orderedDesc_zero`,
  `isBayesOptimalAt_mapReward_mapSingleton`, `isBayesOptimalAt_mapReward_mapClassify`,
  `expectedReward_le_mapSingleton`, `expectedReward_le_mapClassify`,
  `condValue_compl_mapReward_gt_of_lt_half`, `expectedReward_compl_mapReward_gt_of_lt_half`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory

namespace Papers.arxiv_2202_14011

/-! ### Posterior probabilities and simplex properties -/

section PosteriorSimplex

variable {κ Z : Type*} [Fintype κ]

/-- Under nonnegative class priors $\pi_j \ge 0$ and nonnegative class densities $f_j(z) \ge 0$,
the Bayes marginal density $\sum_j \pi_j f_j(z)$ is nonnegative. -/
lemma bayesMarginalDensity_nonneg {π : κ → ℝ} {f : κ → Z → ℝ} {z : Z}
    (hπ : ∀ j, 0 ≤ π j) (hf : ∀ j, 0 ≤ f j z) :
    0 ≤ ProbabilityTheory.bayesMarginalDensity π f z := by
  rw [ProbabilityTheory.bayesMarginalDensity_apply]
  exact Finset.sum_nonneg fun j _ ↦ by
    rw [ProbabilityTheory.bayesDiscriminant_apply]
    exact mul_nonneg (hπ j) (hf j)

/-- Under nonnegative class priors and densities, every Bayes posterior probability $p_i(z)$ is
nonnegative (including the totalized division-by-zero case). -/
lemma bayesPosterior_nonneg {π : κ → ℝ} {f : κ → Z → ℝ} {i : κ} {z : Z}
    (hπ : ∀ j, 0 ≤ π j) (hf : ∀ j, 0 ≤ f j z) :
    0 ≤ ProbabilityTheory.bayesPosterior π f i z := by
  rw [ProbabilityTheory.bayesPosterior_apply, ProbabilityTheory.bayesDiscriminant_apply]
  exact div_nonneg (mul_nonneg (hπ i) (hf i)) (bayesMarginalDensity_nonneg hπ hf)

/-- Under nonnegative class priors and densities, every Bayes posterior probability $p_i(z)$ is at
most $1$. -/
lemma bayesPosterior_le_one {π : κ → ℝ} {f : κ → Z → ℝ} {i : κ} {z : Z}
    (hπ : ∀ j, 0 ≤ π j) (hf : ∀ j, 0 ≤ f j z) :
    ProbabilityTheory.bayesPosterior π f i z ≤ 1 := by
  rw [ProbabilityTheory.bayesPosterior_apply]
  refine div_le_one_of_le₀ ?_ (bayesMarginalDensity_nonneg hπ hf)
  rw [ProbabilityTheory.bayesMarginalDensity_apply]
  have hnonneg : ∀ j ∈ (Finset.univ : Finset κ), 0 ≤ ProbabilityTheory.bayesDiscriminant π f j z :=
    fun j _ ↦ by
      rw [ProbabilityTheory.bayesDiscriminant_apply]
      exact mul_nonneg (hπ j) (hf j)
  exact Finset.single_le_sum hnonneg (Finset.mem_univ i)

/-- Under nonnegative priors and densities, multiplying the Bayes marginal density by the posterior
probability $p_i(z)$ recovers the joint discriminant $\pi_i f_i(z)$, even when the marginal density
vanishes. -/
lemma bayesMarginalDensity_mul_bayesPosterior {π : κ → ℝ} {f : κ → Z → ℝ} {z : Z}
    (hπ : ∀ j, 0 ≤ π j) (hf : ∀ j, 0 ≤ f j z) (i : κ) :
    ProbabilityTheory.bayesMarginalDensity π f z *
        ProbabilityTheory.bayesPosterior π f i z = π i * f i z := by
  rw [ProbabilityTheory.bayesPosterior_apply, ProbabilityTheory.bayesDiscriminant_apply]
  by_cases hmarg : ProbabilityTheory.bayesMarginalDensity π f z = 0
  · have hsum : ∑ j : κ, π j * f j z = 0 := by
      simpa only [ProbabilityTheory.bayesMarginalDensity_apply,
        ProbabilityTheory.bayesDiscriminant_apply] using hmarg
    have hzero : ∀ j ∈ (Finset.univ : Finset κ), π j * f j z = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hπ j) (hf j)).mp hsum
    rw [hmarg, zero_mul, (hzero i (Finset.mem_univ i)).symm]
  · exact mul_div_cancel₀ (π i * f i z) hmarg

end PosteriorSimplex

/-! ### Ordered posterior probabilities -/

section OrderedPosteriors

variable {N : ℕ}

/-- Ascending rearrangement $p_{(1)} \le \dots \le p_{(N)}$ of a finite family $p : \mathrm{Fin}\,N
\to \mathbb{R}$. -/
noncomputable def orderedAsc (p : Fin N → ℝ) : Fin N → ℝ :=
  p ∘ Tuple.sort p

lemma orderedAsc_def (p : Fin N → ℝ) : orderedAsc p = p ∘ Tuple.sort p := rfl

@[simp, grind =]
lemma orderedAsc_apply (p : Fin N → ℝ) (k : Fin N) :
    orderedAsc p k = p (Tuple.sort p k) := rfl

/-- Descending rearrangement $p_{(N)} \ge \dots \ge p_{(1)}$ of a finite family $p : \mathrm{Fin}\,N
\to \mathbb{R}$. -/
noncomputable def orderedDesc (p : Fin N → ℝ) : Fin N → ℝ :=
  p ∘ Tuple.sortDesc p

lemma orderedDesc_def (p : Fin N → ℝ) : orderedDesc p = p ∘ Tuple.sortDesc p := rfl

@[simp, grind =]
lemma orderedDesc_apply (p : Fin N → ℝ) (k : Fin N) :
    orderedDesc p k = p (Tuple.sortDesc p k) := rfl

/-- The ascending rearrangement `orderedAsc p` is monotone. -/
lemma monotone_orderedAsc (p : Fin N → ℝ) : Monotone (orderedAsc p) :=
  Tuple.monotone_sort p

/-- The descending rearrangement `orderedDesc p` is antitone. -/
lemma antitone_orderedDesc (p : Fin N → ℝ) : Antitone (orderedDesc p) :=
  Tuple.antitone_sortDesc p

/-- Reversing the ascending rearrangement yields the descending rearrangement. -/
lemma orderedAsc_rev_eq_orderedDesc (p : Fin N → ℝ) :
    orderedAsc p ∘ Fin.rev = orderedDesc p :=
  Tuple.comp_sort_comp_rev_eq_comp_sortDesc

/-- The leading descending order statistic equals the global maximum over `Fin N`. -/
lemma orderedDesc_zero_eq_sup' [NeZero N] (p : Fin N → ℝ) :
    orderedDesc p 0 = Finset.univ.sup' Finset.univ_nonempty p := by
  refine le_antisymm ?_ ?_
  · rw [orderedDesc_apply]
    exact Finset.le_sup' p (Finset.mem_univ _)
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have hle : orderedDesc p ((Tuple.sortDesc p).symm i) ≤ orderedDesc p 0 :=
      antitone_orderedDesc p (Fin.zero_le _)
    simpa only [orderedDesc_apply, Equiv.apply_symm_apply] using hle

/-- Every entry $p_i$ is bounded above by the largest entry `orderedDesc p 0`. -/
lemma le_orderedDesc_zero [NeZero N] (p : Fin N → ℝ) (i : Fin N) :
    p i ≤ orderedDesc p 0 := by
  rw [orderedDesc_zero_eq_sup']
  exact Finset.le_sup' p (Finset.mem_univ i)

/-- Every entry of `orderedDesc p` is nonnegative when all entries of `p` are nonnegative. -/
lemma orderedDesc_nonneg {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i) (k : Fin N) :
    0 ≤ orderedDesc p k := by
  rw [orderedDesc_apply]
  exact hp _

/-- When all entries of `p` are nonnegative, every entry of `orderedDesc p` is bounded above by
the total sum $\sum_i p_i$. -/
lemma orderedDesc_le_sum {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i) (k : Fin N) :
    orderedDesc p k ≤ ∑ i : Fin N, p i := by
  rw [orderedDesc_apply]
  exact Finset.single_le_sum (fun i _ ↦ hp i) (Finset.mem_univ _)

/-- Summing the descending rearrangement equals the sum of the original family. -/
lemma sum_orderedDesc_eq_sum (p : Fin N → ℝ) :
    ∑ k : Fin N, orderedDesc p k = ∑ i : Fin N, p i := by
  simp only [orderedDesc_apply]
  exact Equiv.sum_comp (Tuple.sortDesc p) p

/-- Pigeonhole lower bound: for any family on $N > 0$ categories summing to $1$, the maximum entry
satisfies $N^{-1} \le p_{(N)}$. -/
lemma inv_nat_le_orderedDesc_zero (hN : 0 < N) {p : Fin N → ℝ} (hsum : ∑ i : Fin N, p i = 1) :
    (N : ℝ)⁻¹ ≤ orderedDesc p ⟨0, hN⟩ := by
  have _ : NeZero N := ⟨hN.ne'⟩
  have h0 : (⟨0, hN⟩ : Fin N) = 0 := Fin.ext (Nat.zero_mod N).symm
  have hle : (1 : ℝ) ≤ (N : ℝ) * orderedDesc p ⟨0, hN⟩ := by
    calc (1 : ℝ) = ∑ i : Fin N, p i := hsum.symm
      _ ≤ ∑ _i : Fin N, orderedDesc p ⟨0, hN⟩ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [h0]
        exact le_orderedDesc_zero p i
      _ = (N : ℝ) * orderedDesc p ⟨0, hN⟩ := by simp
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [inv_eq_one_div, div_le_iff₀ hNpos]
  linarith

/-- For any family on $N > 0$ categories summing to $1$, the largest entry is strictly positive. -/
lemma orderedDesc_zero_pos (hN : 0 < N) {p : Fin N → ℝ} (hsum : ∑ i : Fin N, p i = 1) :
    0 < orderedDesc p ⟨0, hN⟩ :=
  lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr hN)) (inv_nat_le_orderedDesc_zero hN hsum)

end OrderedPosteriors

/-! ### Conditional value function, expected reward, and Bayes optimality -/

section ValueAndOptimality

variable {κ Z : Type*} [Fintype κ]

/-- Conditional expected reward (value function) $V(z; \mathcal{I}) = \sum_{i} R(\mathcal{I}, i)
p_i$ for a set-valued decision $\mathcal{I}$ and posterior distribution $p$. -/
def condValue (R : Finset κ → κ → ℝ) (p : κ → ℝ) (I : Finset κ) : ℝ :=
  ∑ i : κ, R I i * p i

lemma condValue_def (R : Finset κ → κ → ℝ) (p : κ → ℝ) :
    condValue R p = fun I ↦ ∑ i : κ, R I i * p i := rfl

@[simp, grind =]
lemma condValue_apply (R : Finset κ → κ → ℝ) (p : κ → ℝ) (I : Finset κ) :
    condValue R p I = ∑ i : κ, R I i * p i := rfl

/-- Global expected reward $\bar{V} = \sum_i \pi_i \int_{\mathcal{Z}} R(\hat{I}(z), i)
f_i(z)\,\mathrm{d}\nu(z)$ of a set-valued classifier $\hat{I}$ with respect to prior $\pi$,
class densities $f_i$, and dominating measure $\nu$. -/
noncomputable def expectedReward [MeasurableSpace Z] (R : Finset κ → κ → ℝ) (π : κ → ℝ)
    (f : κ → Z → ℝ) (Ihat : Z → Finset κ) (ν : Measure Z) : ℝ :=
  ∑ i : κ, π i * ∫ z, R (Ihat z) i * f i z ∂ν

lemma expectedReward_def [MeasurableSpace Z] (R : Finset κ → κ → ℝ) (π : κ → ℝ)
    (f : κ → Z → ℝ) (Ihat : Z → Finset κ) :
    expectedReward R π f Ihat = fun ν ↦ ∑ i : κ, π i * ∫ z, R (Ihat z) i * f i z ∂ν := rfl

@[simp, grind =]
lemma expectedReward_apply [MeasurableSpace Z] (R : Finset κ → κ → ℝ) (π : κ → ℝ)
    (f : κ → Z → ℝ) (Ihat : Z → Finset κ) (ν : Measure Z) :
    expectedReward R π f Ihat ν = ∑ i : κ, π i * ∫ z, R (Ihat z) i * f i z ∂ν := rfl

/-- Pointwise algebraic identity relating the marginal-posterior integrand to the sum of prior-
weighted class rewards. -/
private lemma bayesMarginalDensity_mul_condValue_eq (R : Finset κ → κ → ℝ) {π : κ → ℝ}
    {f : κ → Z → ℝ} (hπ : ∀ i, 0 ≤ π i) (hf : ∀ i z, 0 ≤ f i z) (Ihat : Z → Finset κ) (z : Z) :
    ProbabilityTheory.bayesMarginalDensity π f z *
        condValue R (fun i ↦ ProbabilityTheory.bayesPosterior π f i z) (Ihat z) =
      ∑ i : κ, π i * (R (Ihat z) i * f i z) := by
  rw [condValue_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc ProbabilityTheory.bayesMarginalDensity π f z *
          (R (Ihat z) i * ProbabilityTheory.bayesPosterior π f i z)
      = R (Ihat z) i * (ProbabilityTheory.bayesMarginalDensity π f z *
          ProbabilityTheory.bayesPosterior π f i z) := by ring
    _ = R (Ihat z) i * (π i * f i z) := by
          rw [bayesMarginalDensity_mul_bayesPosterior hπ (fun j ↦ hf j z) i]
    _ = π i * (R (Ihat z) i * f i z) := by ring

/-- Exact marginal-posterior disintegration of expected reward:
$\bar{V} = \int_{\mathcal{Z}} p(z) V(z; \hat{I}(z))\,\mathrm{d}\nu(z)$. -/
theorem expectedReward_eq_integral_bayesMarginalDensity_mul_condValue [MeasurableSpace Z]
    (R : Finset κ → κ → ℝ) {π : κ → ℝ} {f : κ → Z → ℝ} (Ihat : Z → Finset κ) (ν : Measure Z)
    (hπ : ∀ i, 0 ≤ π i) (hf : ∀ i z, 0 ≤ f i z)
    (hint : ∀ i, Integrable (fun z ↦ R (Ihat z) i * f i z) ν) :
    expectedReward R π f Ihat ν =
      ∫ z, ProbabilityTheory.bayesMarginalDensity π f z *
        condValue R (fun i ↦ ProbabilityTheory.bayesPosterior π f i z) (Ihat z) ∂ν := by
  have hint_mul : ∀ i ∈ (Finset.univ : Finset κ),
      Integrable (fun z ↦ π i * (R (Ihat z) i * f i z)) ν :=
    fun i _ ↦ (hint i).const_mul (π i)
  have hsum_eq :
      expectedReward R π f Ihat ν = ∫ z, ∑ i : κ, π i * (R (Ihat z) i * f i z) ∂ν := by
    rw [expectedReward_apply]
    simp_rw [← integral_const_mul]
    exact (integral_finsetSum Finset.univ hint_mul).symm
  rw [hsum_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  exact (bayesMarginalDensity_mul_condValue_eq R hπ hf Ihat z).symm

/-- Predicate stating that subset `Istar` maximizes the conditional value function `condValue R p`
among all subsets of `κ`. -/
def IsBayesOptimalAt (R : Finset κ → κ → ℝ) (p : κ → ℝ) (Istar : Finset κ) : Prop :=
  ∀ I : Finset κ, condValue R p I ≤ condValue R p Istar

lemma isBayesOptimalAt_def (R : Finset κ → κ → ℝ) (p : κ → ℝ) (Istar : Finset κ) :
    IsBayesOptimalAt R p Istar = ∀ I : Finset κ, condValue R p I ≤ condValue R p Istar := rfl

@[simp, grind =]
lemma isBayesOptimalAt_iff (R : Finset κ → κ → ℝ) (p : κ → ℝ) (Istar : Finset κ) :
    IsBayesOptimalAt R p Istar ↔ ∀ I : Finset κ, condValue R p I ≤ condValue R p Istar :=
  Iff.rfl

/-- Pointwise maximization of the conditional value function implies global maximization of the
expected reward $\bar{V}$. -/
theorem expectedReward_le_of_isBayesOptimalAt [MeasurableSpace Z] (R : Finset κ → κ → ℝ)
    {π : κ → ℝ} {f : κ → Z → ℝ} (Ihat Istar : Z → Finset κ) (ν : Measure Z)
    (hπ : ∀ i, 0 ≤ π i) (hf : ∀ i z, 0 ≤ f i z)
    (hopt : ∀ z, IsBayesOptimalAt R (fun i ↦ ProbabilityTheory.bayesPosterior π f i z) (Istar z))
    (hint_hat : ∀ i, Integrable (fun z ↦ R (Ihat z) i * f i z) ν)
    (hint_star : ∀ i, Integrable (fun z ↦ R (Istar z) i * f i z) ν) :
    expectedReward R π f Ihat ν ≤ expectedReward R π f Istar ν := by
  rw [expectedReward_eq_integral_bayesMarginalDensity_mul_condValue R Ihat ν hπ hf hint_hat,
    expectedReward_eq_integral_bayesMarginalDensity_mul_condValue R Istar ν hπ hf hint_star]
  have hint_lhs : Integrable
      (fun z ↦ ProbabilityTheory.bayesMarginalDensity π f z *
        condValue R (fun i ↦ ProbabilityTheory.bayesPosterior π f i z) (Ihat z)) ν := by
    have hfun : (fun z ↦ ProbabilityTheory.bayesMarginalDensity π f z *
        condValue R (fun i ↦ ProbabilityTheory.bayesPosterior π f i z) (Ihat z)) =
        fun z ↦ ∑ i : κ, π i * (R (Ihat z) i * f i z) :=
      funext (bayesMarginalDensity_mul_condValue_eq R hπ hf Ihat)
    rw [hfun]
    exact integrable_finsetSum _ fun i _ ↦ (hint_hat i).const_mul (π i)
  have hint_rhs : Integrable
      (fun z ↦ ProbabilityTheory.bayesMarginalDensity π f z *
        condValue R (fun i ↦ ProbabilityTheory.bayesPosterior π f i z) (Istar z)) ν := by
    have hfun : (fun z ↦ ProbabilityTheory.bayesMarginalDensity π f z *
        condValue R (fun i ↦ ProbabilityTheory.bayesPosterior π f i z) (Istar z)) =
        fun z ↦ ∑ i : κ, π i * (R (Istar z) i * f i z) :=
      funext (bayesMarginalDensity_mul_condValue_eq R hπ hf Istar)
    rw [hfun]
    exact integrable_finsetSum _ fun i _ ↦ (hint_star i).const_mul (π i)
  refine integral_mono hint_lhs hint_rhs fun z ↦ ?_
  exact mul_le_mul_of_nonneg_left (hopt z (Ihat z))
    (bayesMarginalDensity_nonneg hπ (fun j ↦ hf j z))

end ValueAndOptimality

/-! ### MAP reward function, MAP classifier, and misclassification comparison -/

section MAPReward

/-- Zero-one MAP reward function awarding $1$ when the classified set $\mathcal{I}$ is the exact
singleton $\{i\}$ of the true category $i$, and $0$ otherwise. -/
def mapReward {κ : Type*} [DecidableEq κ] (I : Finset κ) (i : κ) : ℝ :=
  if I = {i} then 1 else 0

lemma mapReward_def {κ : Type*} [DecidableEq κ] (I : Finset κ) :
    mapReward I = fun i ↦ if I = {i} then 1 else 0 := rfl

@[simp, grind =]
lemma mapReward_apply {κ : Type*} [DecidableEq κ] (I : Finset κ) (i : κ) :
    mapReward I i = if I = {i} then 1 else 0 := rfl

/-- Canonical singleton MAP classifier $\hat{I} = \{(N)\}$ selecting an index attaining the maximum
posterior probability `orderedDesc p 0`. -/
noncomputable def mapSingleton {N : ℕ} [NeZero N] (p : Fin N → ℝ) : Finset (Fin N) :=
  {Tuple.sortDesc p 0}

lemma mapSingleton_def {N : ℕ} [NeZero N] (p : Fin N → ℝ) :
    mapSingleton p = {Tuple.sortDesc p 0} := rfl

/-- The MAP classifier always returns a set of cardinality $1$. -/
lemma card_mapSingleton {N : ℕ} [NeZero N] (p : Fin N → ℝ) :
    (mapSingleton p).card = 1 :=
  Finset.card_singleton _

@[simp, grind =]
lemma mem_mapSingleton_iff {N : ℕ} [NeZero N] (p : Fin N → ℝ) (i : Fin N) :
    i ∈ mapSingleton p ↔ i = Tuple.sortDesc p 0 :=
  Finset.mem_singleton

/-- The leading descending sort index of the Bayes posterior at $z$ is always a MAP class in the
sense of `ProbabilityTheory.IsMAPClass`. -/
lemma isMAPClass_sortDesc_zero {N : ℕ} [NeZero N] {Z : Type*} (π : Fin N → ℝ)
    (f : Fin N → Z → ℝ) (z : Z) :
    ProbabilityTheory.IsMAPClass π f z
      (Tuple.sortDesc (fun i ↦ ProbabilityTheory.bayesPosterior π f i z) 0) := by
  rw [ProbabilityTheory.isMAPClass_iff]
  intro i
  exact le_orderedDesc_zero (fun j ↦ ProbabilityTheory.bayesPosterior π f j z) i

/-- On a singleton set $\{i\}$, the conditional MAP value equals $p_i$. -/
lemma condValue_mapReward_singleton {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : κ → ℝ) (i : κ) :
    condValue mapReward p {i} = p i := by
  rw [condValue_apply]
  have hterm : ∀ j : κ, mapReward ({i} : Finset κ) j * p j = if j = i then p j else 0 := by
    intro j
    rw [mapReward_apply]
    by_cases hij : j = i
    · subst hij; simp
    · have hne : ({i} : Finset κ) ≠ {j} := fun h ↦ hij (Finset.singleton_inj.mp h).symm
      simp [hij, hne]
  simp_rw [hterm]
  simp

/-- For any classified set $\mathcal{I}$ with $|\mathcal{I}| \ne 1$, the conditional MAP value is
zero. -/
lemma condValue_mapReward_eq_zero_of_card_ne_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : κ → ℝ) {I : Finset κ} (hI : I.card ≠ 1) :
    condValue mapReward p I = 0 := by
  rw [condValue_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hne : I ≠ {i} := fun h ↦ hI (by rw [h, Finset.card_singleton])
  simp [mapReward_apply, hne]

/-- For nonnegative posterior probabilities, every classified subset has conditional MAP value at
most $p_{(N)}$. -/
lemma condValue_mapReward_le_orderedDesc_zero {N : ℕ} [NeZero N] {p : Fin N → ℝ}
    (hp : ∀ i, 0 ≤ p i) (I : Finset (Fin N)) :
    condValue mapReward p I ≤ orderedDesc p 0 := by
  by_cases hI : I.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hI
    rw [condValue_mapReward_singleton]
    exact le_orderedDesc_zero p i
  · rw [condValue_mapReward_eq_zero_of_card_ne_one p hI]
    exact orderedDesc_nonneg hp 0

/-- For nonnegative weights $p$, `mapSingleton p` is Bayes optimal under `mapReward`. -/
theorem isBayesOptimalAt_mapReward_mapSingleton {N : ℕ} [NeZero N] {p : Fin N → ℝ}
    (hp : ∀ i, 0 ≤ p i) :
    IsBayesOptimalAt mapReward p (mapSingleton p) := by
  intro I
  calc condValue mapReward p I ≤ orderedDesc p 0 := condValue_mapReward_le_orderedDesc_zero hp I
    _ = p (Tuple.sortDesc p 0) := orderedDesc_apply p 0
    _ = condValue mapReward p (mapSingleton p) := by
          rw [mapSingleton_def, condValue_mapReward_singleton]

/-- Under nonnegative priors and densities, the singleton classifier `{ProbabilityTheory.mapClassify
π f z}` from `PaperLib.Statistics.Bayesian.NaiveBayes` is Bayes optimal at $z$ for
`mapReward`. -/
theorem isBayesOptimalAt_mapReward_mapClassify {N : ℕ} [NeZero N] {Z : Type*}
    {π : Fin N → ℝ} {f : Fin N → Z → ℝ} {z : Z} (hπ : ∀ i, 0 ≤ π i) (hf : ∀ i, 0 ≤ f i z) :
    IsBayesOptimalAt mapReward (fun i ↦ ProbabilityTheory.bayesPosterior π f i z)
      {ProbabilityTheory.mapClassify π f z} := by
  let p : Fin N → ℝ := fun i ↦ ProbabilityTheory.bayesPosterior π f i z
  have hp : ∀ i, 0 ≤ p i := fun i ↦ bayesPosterior_nonneg hπ hf
  intro I
  have hle : condValue mapReward p I ≤ orderedDesc p 0 :=
    condValue_mapReward_le_orderedDesc_zero hp I
  have hmax : orderedDesc p 0 ≤ p (ProbabilityTheory.mapClassify π f z) := by
    by_cases hmarg : ProbabilityTheory.bayesMarginalDensity π f z = 0
    · simp only [p, orderedDesc_apply, ProbabilityTheory.bayesPosterior_apply, hmarg, div_zero,
        le_refl]
    · have hmarg_pos : 0 < ProbabilityTheory.bayesMarginalDensity π f z :=
        lt_of_le_of_ne (bayesMarginalDensity_nonneg hπ hf) (Ne.symm hmarg)
      have hmap : ProbabilityTheory.IsMAPClass π f z (ProbabilityTheory.mapClassify π f z) :=
        ProbabilityTheory.isMAPClass_mapClassify hmarg_pos
      rw [orderedDesc_apply]
      exact (ProbabilityTheory.isMAPClass_iff π f z _).mp hmap (Tuple.sortDesc p 0)
  rw [condValue_mapReward_singleton]
  exact hle.trans hmax

/-- Global Bayes optimality of `mapSingleton` over all integrable set-valued classifiers under
`mapReward`. -/
theorem expectedReward_le_mapSingleton {N : ℕ} [NeZero N] {Z : Type*} [MeasurableSpace Z]
    {π : Fin N → ℝ} {f : Fin N → Z → ℝ} (Ihat : Z → Finset (Fin N)) (ν : Measure Z)
    (hπ : ∀ i, 0 ≤ π i) (hf : ∀ i z, 0 ≤ f i z)
    (hint_hat : ∀ i, Integrable (fun z ↦ mapReward (Ihat z) i * f i z) ν)
    (hint_star : ∀ i, Integrable
      (fun z ↦ mapReward
        (mapSingleton (fun j ↦ ProbabilityTheory.bayesPosterior π f j z)) i * f i z) ν) :
    expectedReward mapReward π f Ihat ν ≤
      expectedReward mapReward π f
        (fun z ↦ mapSingleton (fun j ↦ ProbabilityTheory.bayesPosterior π f j z)) ν :=
  expectedReward_le_of_isBayesOptimalAt mapReward Ihat _ ν hπ hf
    (fun z ↦ isBayesOptimalAt_mapReward_mapSingleton
      (fun _ ↦ bayesPosterior_nonneg hπ (fun k ↦ hf k z)))
    hint_hat hint_star

/-- Global Bayes optimality of `{ProbabilityTheory.mapClassify π f z}` over all integrable
set-valued classifiers under `mapReward`. -/
theorem expectedReward_le_mapClassify {N : ℕ} [NeZero N] {Z : Type*} [MeasurableSpace Z]
    {π : Fin N → ℝ} {f : Fin N → Z → ℝ} (Ihat : Z → Finset (Fin N)) (ν : Measure Z)
    (hπ : ∀ i, 0 ≤ π i) (hf : ∀ i z, 0 ≤ f i z)
    (hint_hat : ∀ i, Integrable (fun z ↦ mapReward (Ihat z) i * f i z) ν)
    (hint_star : ∀ i, Integrable
      (fun z ↦ mapReward ({ProbabilityTheory.mapClassify π f z}) i * f i z) ν) :
    expectedReward mapReward π f Ihat ν ≤
      expectedReward mapReward π f (fun z ↦ {ProbabilityTheory.mapClassify π f z}) ν :=
  expectedReward_le_of_isBayesOptimalAt mapReward Ihat _ ν hπ hf
    (fun z ↦ isBayesOptimalAt_mapReward_mapClassify hπ (fun j ↦ hf j z))
    hint_hat hint_star

/-- Conditional misclassification comparison: whenever a posterior distribution summing to $1$
satisfies $p_{(N)} < 1 / 2$, the conditional correct-classification probability under
`mapSingleton p` is strictly less than the conditional misclassification probability. -/
theorem condValue_compl_mapReward_gt_of_lt_half {N : ℕ} [NeZero N] {p : Fin N → ℝ}
    (hsum : ∑ i : Fin N, p i = 1) (hlt : orderedDesc p 0 < 1 / 2) :
    condValue mapReward p (mapSingleton p) <
      ∑ i : Fin N, (1 - mapReward (mapSingleton p) i) * p i := by
  have hcorr : condValue mapReward p (mapSingleton p) = orderedDesc p 0 := by
    rw [mapSingleton_def, condValue_mapReward_singleton, orderedDesc_apply]
  have herr :
      ∑ i : Fin N, (1 - mapReward (mapSingleton p) i) * p i = 1 - orderedDesc p 0 := by
    have hsplit : ∀ i : Fin N, (1 - mapReward (mapSingleton p) i) * p i =
        p i - mapReward (mapSingleton p) i * p i := fun i ↦ by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, hsum]
    rw [← condValue_apply, hcorr]
  rw [hcorr, herr]
  linarith

/-- Global misclassification comparison: if $p_{(N)}(z) < 1 / 2$ holds everywhere and the marginal
density has strictly positive total integral, then the MAP classifier's global expected reward
(correct classification probability) is strictly less than its global misclassification
probability. -/
theorem expectedReward_compl_mapReward_gt_of_lt_half {N : ℕ} [NeZero N] {Z : Type*}
    [MeasurableSpace Z] {π : Fin N → ℝ} {f : Fin N → Z → ℝ} {ν : Measure Z}
    (hπ : ∀ i, 0 ≤ π i) (hf : ∀ i z, 0 ≤ f i z)
    (hlt : ∀ z, orderedDesc (fun i ↦ ProbabilityTheory.bayesPosterior π f i z) 0 < 1 / 2)
    (hmass : 0 < ∫ z, ProbabilityTheory.bayesMarginalDensity π f z ∂ν)
    (hint_corr : ∀ i, Integrable
      (fun z ↦ mapReward
        (mapSingleton (fun j ↦ ProbabilityTheory.bayesPosterior π f j z)) i * f i z) ν)
    (hint_err : ∀ i, Integrable
      (fun z ↦ (1 - mapReward
        (mapSingleton (fun j ↦ ProbabilityTheory.bayesPosterior π f j z)) i) * f i z) ν) :
    expectedReward mapReward π f
        (fun z ↦ mapSingleton (fun i ↦ ProbabilityTheory.bayesPosterior π f i z)) ν <
      expectedReward (fun I i ↦ 1 - mapReward I i) π f
        (fun z ↦ mapSingleton (fun i ↦ ProbabilityTheory.bayesPosterior π f i z)) ν := by
  let p : Z → Fin N → ℝ := fun z i ↦ ProbabilityTheory.bayesPosterior π f i z
  let Ihat : Z → Finset (Fin N) := fun z ↦ mapSingleton (p z)
  let g : Z → ℝ := fun z ↦ ProbabilityTheory.bayesMarginalDensity π f z *
    condValue mapReward (p z) (Ihat z)
  let h : Z → ℝ := fun z ↦ ProbabilityTheory.bayesMarginalDensity π f z *
    condValue (fun I i ↦ 1 - mapReward I i) (p z) (Ihat z)
  have hg_int : Integrable g ν := by
    have hfun : g = fun z ↦ ∑ i : Fin N, π i * (mapReward (Ihat z) i * f i z) :=
      funext (bayesMarginalDensity_mul_condValue_eq mapReward hπ hf Ihat)
    rw [hfun]
    exact integrable_finsetSum _ fun i _ ↦ (hint_corr i).const_mul (π i)
  have hh_int : Integrable h ν := by
    have hfun : h = fun z ↦ ∑ i : Fin N, π i * ((1 - mapReward (Ihat z) i) * f i z) :=
      funext (bayesMarginalDensity_mul_condValue_eq (fun I i ↦ 1 - mapReward I i) hπ hf Ihat)
    rw [hfun]
    exact integrable_finsetSum _ fun i _ ↦ (hint_err i).const_mul (π i)
  have hpoint : ∀ z, ProbabilityTheory.bayesMarginalDensity π f z ≠ 0 → 0 < h z - g z := by
    intro z hmarg
    have hmarg_pos : 0 < ProbabilityTheory.bayesMarginalDensity π f z :=
      lt_of_le_of_ne (bayesMarginalDensity_nonneg hπ (fun j ↦ hf j z)) (Ne.symm hmarg)
    have hsum : ∑ i : Fin N, p z i = 1 := ProbabilityTheory.sum_bayesPosterior_eq_one hmarg
    have hlt_z : condValue mapReward (p z) (Ihat z) <
        condValue (fun I i ↦ 1 - mapReward I i) (p z) (Ihat z) := by
      simpa only [condValue_apply] using condValue_compl_mapReward_gt_of_lt_half hsum (hlt z)
    have hmul : g z < h z := mul_lt_mul_of_pos_left hlt_z hmarg_pos
    exact sub_pos.mpr hmul
  have hnonneg : ∀ z, 0 ≤ h z - g z := by
    intro z
    by_cases hmarg : ProbabilityTheory.bayesMarginalDensity π f z = 0
    · simp only [g, h, hmarg, zero_mul, sub_self, le_refl]
    · exact (hpoint z hmarg).le
  have hdiff_pos : 0 < ∫ z, (h z - g z) ∂ν := by
    refine lt_of_le_of_ne (integral_nonneg hnonneg) ?_
    intro hzero
    have hae : (fun z ↦ h z - g z) =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg hnonneg (hh_int.sub hg_int)).mp hzero.symm
    have hae_marg : ProbabilityTheory.bayesMarginalDensity π f =ᵐ[ν] 0 := by
      filter_upwards [hae] with z hz
      by_contra hmarg
      exact (hpoint z hmarg).ne' hz
    have hmass_zero : ∫ z, ProbabilityTheory.bayesMarginalDensity π f z ∂ν = 0 :=
      integral_eq_zero_of_ae hae_marg
    exact hmass.ne' hmass_zero
  rw [expectedReward_eq_integral_bayesMarginalDensity_mul_condValue mapReward Ihat ν hπ hf
      hint_corr,
    expectedReward_eq_integral_bayesMarginalDensity_mul_condValue
      (fun I i ↦ 1 - mapReward I i) Ihat ν hπ hf hint_err]
  change ∫ z, g z ∂ν < ∫ z, h z ∂ν
  rw [integral_sub hh_int hg_int] at hdiff_pos
  linarith

/-! ### Non-degenerate three-class witness -/

/-- Non-degenerate concrete three-class Bayesian model (`N = 3`, `Z = Fin 2`, counting measure)
with strictly distinct priors, observation-dependent nonconstant probability mass functions,
varying MAP classification across observations, and $p_{(3)}(z) < 1 / 2$ everywhere, witnessing the
joint hypotheses of Bayes optimality and misclassification dominance. -/
theorem exists_nondegenerate_threeClass_witness :
    ∃ (π : Fin 3 → ℝ) (f : Fin 3 → Fin 2 → ℝ),
      (∀ i, 0 < π i) ∧ (∑ i : Fin 3, π i = 1) ∧
      π 0 ≠ π 1 ∧ π 1 ≠ π 2 ∧ π 0 ≠ π 2 ∧
      (∀ i z, 0 < f i z) ∧ (∀ i, ∫ z, f i z ∂Measure.count = 1) ∧
      ProbabilityTheory.mapClassify π f 0 ≠ ProbabilityTheory.mapClassify π f 1 ∧
      (∀ z, orderedDesc (fun i ↦ ProbabilityTheory.bayesPosterior π f i z) 0 < 1 / 2) ∧
      0 < ∫ z, ProbabilityTheory.bayesMarginalDensity π f z ∂Measure.count ∧
      expectedReward mapReward π f
          (fun z ↦ mapSingleton (fun i ↦ ProbabilityTheory.bayesPosterior π f i z))
          Measure.count <
        expectedReward (fun I i ↦ 1 - mapReward I i) π f
          (fun z ↦ mapSingleton (fun i ↦ ProbabilityTheory.bayesPosterior π f i z))
          Measure.count := by
  let π : Fin 3 → ℝ := ![11 / 30, 1 / 3, 3 / 10]
  let f : Fin 3 → Fin 2 → ℝ := ![ ![5 / 11, 6 / 11], ![3 / 5, 2 / 5], ![4 / 9, 5 / 9] ]
  have hπ_pos : ∀ i, 0 < π i := by
    intro i; fin_cases i <;> simp only [π] <;> norm_num
  have hπ_nonneg : ∀ i, 0 ≤ π i := fun i ↦ (hπ_pos i).le
  have hπ_sum : ∑ i : Fin 3, π i = 1 := by
    simp only [π, Fin.sum_univ_three]
    norm_num
  have hf_pos : ∀ i z, 0 < f i z := by
    intro i z; fin_cases i <;> fin_cases z <;> simp only [f] <;> norm_num
  have hf_nonneg : ∀ i z, 0 ≤ f i z := fun i z ↦ (hf_pos i z).le
  have hcount : ∀ g : Fin 2 → ℝ, ∫ z, g z ∂Measure.count = g 0 + g 1 := by
    intro g
    rw [integral_count, Fin.sum_univ_two]
  have hf_norm : ∀ i, ∫ z, f i z ∂Measure.count = 1 := by
    intro i; rw [hcount]; fin_cases i <;> simp only [f] <;> norm_num
  have hmarg_vals : ∀ z : Fin 2, ProbabilityTheory.bayesMarginalDensity π f z = 1 / 2 := by
    intro z
    rw [ProbabilityTheory.bayesMarginalDensity_apply]
    simp only [Fin.sum_univ_three, ProbabilityTheory.bayesDiscriminant_apply]
    fin_cases z <;> simp only [π, f] <;> norm_num
  have hpost_le : ∀ z i, ProbabilityTheory.bayesPosterior π f i z ≤ 2 / 5 := by
    intro z i
    rw [ProbabilityTheory.bayesPosterior_apply, ProbabilityTheory.bayesDiscriminant_apply,
      hmarg_vals z]
    fin_cases z <;> fin_cases i <;> simp only [π, f] <;> norm_num
  have hlt : ∀ z, orderedDesc (fun i ↦ ProbabilityTheory.bayesPosterior π f i z) 0 < 1 / 2 := by
    intro z
    rw [orderedDesc_apply]
    exact lt_of_le_of_lt (hpost_le z _) (by norm_num)
  have hmass : 0 < ∫ z, ProbabilityTheory.bayesMarginalDensity π f z ∂Measure.count := by
    rw [hcount]
    simp only [hmarg_vals]
    norm_num
  have hmap_ne : ProbabilityTheory.mapClassify π f 0 ≠ ProbabilityTheory.mapClassify π f 1 := by
    have hc0 : ProbabilityTheory.mapClassify π f 0 = 1 := by
      have hdisc0 : ProbabilityTheory.bayesDiscriminant π f 0 0 <
          ProbabilityTheory.bayesDiscriminant π f 1 0 := by
        simp only [ProbabilityTheory.bayesDiscriminant_apply, π, f]; norm_num
      have hdisc2 : ProbabilityTheory.bayesDiscriminant π f 2 0 <
          ProbabilityTheory.bayesDiscriminant π f 1 0 := by
        simp only [ProbabilityTheory.bayesDiscriminant_apply, π, f]; norm_num
      refine ProbabilityTheory.mapClassify_eq_of_mem_strictDecisionRegion Set.univ π f ?_
      rw [ProbabilityTheory.mem_strictDecisionRegion_iff]
      refine ⟨Set.mem_univ _, fun i hi ↦ ?_⟩
      fin_cases i
      · exact hdisc0
      · exact (hi rfl).elim
      · exact hdisc2
    have hc1 : ProbabilityTheory.mapClassify π f 1 = 0 := by
      have hdisc1 : ProbabilityTheory.bayesDiscriminant π f 1 1 <
          ProbabilityTheory.bayesDiscriminant π f 0 1 := by
        simp only [ProbabilityTheory.bayesDiscriminant_apply, π, f]; norm_num
      have hdisc2 : ProbabilityTheory.bayesDiscriminant π f 2 1 <
          ProbabilityTheory.bayesDiscriminant π f 0 1 := by
        simp only [ProbabilityTheory.bayesDiscriminant_apply, π, f]; norm_num
      refine ProbabilityTheory.mapClassify_eq_of_mem_strictDecisionRegion Set.univ π f ?_
      rw [ProbabilityTheory.mem_strictDecisionRegion_iff]
      refine ⟨Set.mem_univ _, fun i hi ↦ ?_⟩
      fin_cases i
      · exact (hi rfl).elim
      · exact hdisc1
      · exact hdisc2
    rw [hc0, hc1]
    decide
  have hdom := expectedReward_compl_mapReward_gt_of_lt_half hπ_nonneg hf_nonneg hlt hmass
    (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
  refine ⟨π, f, hπ_pos, hπ_sum, ?_, ?_, ?_, hf_pos, hf_norm, hmap_ne, hlt, hmass, hdom⟩
  all_goals simp only [π]; norm_num

end MAPReward

end Papers.arxiv_2202_14011
