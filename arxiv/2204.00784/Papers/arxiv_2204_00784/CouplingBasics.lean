module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somenath Biswas, "Various proofs of the
   Fundamental Theorem of Markov Chains", arXiv:2204.00784, https://arxiv.org/abs/2204.00784.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_00784.Preliminaries

/-!
# Couplings of Distributions and Markov Chains

This module formalizes Subsections 4.2.1–4.2.3 of Somenath Biswas, *"Various proofs of the
Fundamental Theorem of Markov Chains"* (`arXiv:2204.00784v1`), under standard Lean axioms:

1. **Overview and mixing-time motivation** (Subsection 4.2.1):
   coupling upper bounds for convergence to stationarity and mixing times (`P.maxTvDist`,
   `P.mixingTime`), formalized via `coupling_lemma_stationary` and
   `maxTvDist_and_mixingTime_le_of_forall_coupling`.
2. **Coupling of two distributions and optimal coupling** (Subsection 4.2.2):
   `IsDistCoupling`, `tvDistVec_le_ne_prob_of_isDistCoupling`,
   `tvDistVec_le_prob_ne_of_rv`, `optimalDistCoupling`, and `tvDistVec_eq_optimalDistCoupling`.
3. **Coupling of a Markov chain, sticking, Coupling Lemma, and faithful couplings**
   (Subsection 4.2.3):
   `IsMarkovCoupling`, `meetingTime`, `stickProcess`, `NowEqualsForever`,
   `nowEqualsForever_stickProcess_meetingTime`, `coupling_lemma_now_equals_forever`,
   `coupling_lemma_stationary`, `maxTvDist_and_mixingTime_le_of_forall_coupling`,
   `IsFaithfulCoupling`, `cond_step_eq_of_isFaithfulCoupling`,
   `isFaithfulCoupling_of_cond_step_eq`, `isFaithfulCoupling_iff_cond_step_eq`,
   `isStochasticMatrix_of_isFaithfulCoupling`, `isFaithfulCoupling_iff_kernel_isCoupling`,
   `isFaithfulCoupling_iff_marginals`, `markovChainLaw_map_stickProcess_of_isFaithfulCoupling`,
   and the 2-state counterexample `not_markov_stickProcess_nonfaithful` showing that sticking an
   unfaithful Markov coupling need not preserve the Markov property.

## Main declarations

* `Papers.«arxiv-2204.00784».IsDistCoupling`, `Papers.«arxiv-2204.00784».optimalDistCoupling`,
  `Papers.«arxiv-2204.00784».tvDistVec_le_ne_prob_of_isDistCoupling`,
  `Papers.«arxiv-2204.00784».tvDistVec_eq_optimalDistCoupling`.
* `Papers.«arxiv-2204.00784».IsMarkovCoupling`, `Papers.«arxiv-2204.00784».meetingTime`,
  `Papers.«arxiv-2204.00784».stickProcess`, `Papers.«arxiv-2204.00784».NowEqualsForever`,
  `Papers.«arxiv-2204.00784».coupling_lemma_now_equals_forever`,
  `Papers.«arxiv-2204.00784».coupling_lemma_stationary`,
  `Papers.«arxiv-2204.00784».maxTvDist_and_mixingTime_le_of_forall_coupling`.
* `Papers.«arxiv-2204.00784».IsFaithfulCoupling`,
  `Papers.«arxiv-2204.00784».cond_step_eq_of_isFaithfulCoupling`,
  `Papers.«arxiv-2204.00784».isFaithfulCoupling_of_cond_step_eq`,
  `Papers.«arxiv-2204.00784».isFaithfulCoupling_iff_cond_step_eq`,
  `Papers.«arxiv-2204.00784».isFaithfulCoupling_iff_kernel_isCoupling`,
  `Papers.«arxiv-2204.00784».isFaithfulCoupling_iff_marginals`,
  `Papers.«arxiv-2204.00784».markovChainLaw_map_stickProcess_of_isFaithfulCoupling`,
  `Papers.«arxiv-2204.00784».not_markov_stickProcess_nonfaithful`.

## Source correspondence

* `markov-thm-5.tex`, Subsections 4.2.1–4.2.3 (lines 813–927):
  * Subsection 4.2.1 ("Convergence using coupling", lines 813–828): overview of coupling for
    mixing-time upper bounds and motivation for faithful couplings.
  * Subsection 4.2.2 ("Coupling of two distributions", lines 830–846): distribution couplings,
    total-variation inequality, and constructive optimal coupling (citing Proposition 4.7 of
    Levin–Peres–Wilmer).
  * Subsection 4.2.3 ("Coupling of a Markov chain", lines 848–927): Markov-chain couplings,
    sticking Equation (7) (`\label{sticking}`, lines 875–885), Rosenthal's faithful vs.
    non-faithful sticking phenomenon (lines 887–889), Lemma 10 (`\label{coupling-lemma}`,
    lines 893–900), mixing-time upper bounds from coupling meeting tails (lines 902–909), and
    Definition 11 ("Faithful coupling", conditional-probability form lines 914–920 and matrix
    marginal form lines 921–926).
-/

@[expose] public section

open scoped BigOperators Matrix NNReal ENNReal Topology ProbabilityTheory
open Filter Finset Function MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2204_00784

/-! ### 1. Coupling of two distributions and optimal coupling -/

section DistCoupling

/-- A joint distribution $\theta : \Omega \times \Omega \to \mathbb{R}$ is a *coupling* of two
probability distributions $\mu, \nu : \Omega \to \mathbb{R}$ if $\theta$ is a probability
distribution on $\Omega \times \Omega$ with first marginal $\mu$ and second marginal $\nu$. -/
def IsDistCoupling {Ω : Type*} [Fintype Ω] (θ : Ω × Ω → ℝ) (μ ν : Ω → ℝ) : Prop :=
  IsProbDist θ ∧ (∀ x : Ω, ∑ y : Ω, θ (x, y) = μ x) ∧ (∀ y : Ω, ∑ x : Ω, θ (x, y) = ν y)

/-- Definitional unfolding of `IsDistCoupling`. -/
lemma isDistCoupling_def {Ω : Type*} [Fintype Ω] (θ : Ω × Ω → ℝ) (μ ν : Ω → ℝ) :
    IsDistCoupling θ μ ν =
      (IsProbDist θ ∧ (∀ x : Ω, ∑ y : Ω, θ (x, y) = μ x) ∧ (∀ y : Ω, ∑ x : Ω, θ (x, y) = ν y)) :=
  rfl

/-- Equivalence characterization of `IsDistCoupling`. -/
@[simp, grind =]
lemma isDistCoupling_iff {Ω : Type*} [Fintype Ω] {θ : Ω × Ω → ℝ} {μ ν : Ω → ℝ} :
    IsDistCoupling θ μ ν ↔
      IsProbDist θ ∧ (∀ x : Ω, ∑ y : Ω, θ (x, y) = μ x) ∧ (∀ y : Ω, ∑ x : Ω, θ (x, y) = ν y) :=
  Iff.rfl

/-- Total-variation upper bound for distribution couplings (matrix/vector form): for any
coupling $\theta$ of $\mu$ and $\nu$,
$\|\mu - \nu\|_{\mathrm{TV}} \le \sum_{x \ne y} \theta(x, y)$. -/
theorem tvDistVec_le_ne_prob_of_isDistCoupling {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {θ : Ω × Ω → ℝ} {μ ν : Ω → ℝ} (hθ : IsDistCoupling θ μ ν) :
    tvDistVec μ ν ≤ ∑ p : Ω × Ω, if p.1 ≠ p.2 then θ p else 0 := by
  obtain ⟨hprob, hfst, hsnd⟩ := hθ
  have hdiff (x : Ω) : μ x - ν x =
      ∑ y ∈ Finset.univ.erase x, θ (x, y) - ∑ y ∈ Finset.univ.erase x, θ (y, x) := by
    rw [← hfst x, ← hsnd x,
      ← Finset.add_sum_erase Finset.univ (fun y ↦ θ (x, y)) (Finset.mem_univ x),
      ← Finset.add_sum_erase Finset.univ (fun y ↦ θ (y, x)) (Finset.mem_univ x)]
    ring
  have hsum_abs : ∑ x : Ω, |μ x - ν x| ≤
      2 * ∑ p : Ω × Ω, if p.1 ≠ p.2 then θ p else 0 := by
    have htri (x : Ω) : |μ x - ν x| ≤
        ∑ y ∈ Finset.univ.erase x, θ (x, y) + ∑ y ∈ Finset.univ.erase x, θ (y, x) := by
      rw [hdiff x]
      calc |∑ y ∈ Finset.univ.erase x, θ (x, y) - ∑ y ∈ Finset.univ.erase x, θ (y, x)|
          ≤ |∑ y ∈ Finset.univ.erase x, θ (x, y)| + |∑ y ∈ Finset.univ.erase x, θ (y, x)| :=
            abs_sub _ _
        _ = ∑ y ∈ Finset.univ.erase x, θ (x, y) + ∑ y ∈ Finset.univ.erase x, θ (y, x) := by
            rw [abs_of_nonneg (Finset.sum_nonneg fun y _ ↦ hprob.nonneg (x, y)),
              abs_of_nonneg (Finset.sum_nonneg fun y _ ↦ hprob.nonneg (y, x))]
    have h1 : ∑ x : Ω, ∑ y ∈ Finset.univ.erase x, θ (x, y) =
        ∑ p : Ω × Ω, if p.1 ≠ p.2 then θ p else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext y; simp [ne_comm]
    have h2 : ∑ x : Ω, ∑ y ∈ Finset.univ.erase x, θ (y, x) =
        ∑ p : Ω × Ω, if p.1 ≠ p.2 then θ p else 0 := by
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext y; simp
    calc ∑ x : Ω, |μ x - ν x|
        ≤ ∑ x : Ω, (∑ y ∈ Finset.univ.erase x, θ (x, y) +
            ∑ y ∈ Finset.univ.erase x, θ (y, x)) := Finset.sum_le_sum fun x _ ↦ htri x
      _ = ∑ x : Ω, ∑ y ∈ Finset.univ.erase x, θ (x, y) +
            ∑ x : Ω, ∑ y ∈ Finset.univ.erase x, θ (y, x) := Finset.sum_add_distrib
      _ = 2 * ∑ p : Ω × Ω, if p.1 ≠ p.2 then θ p else 0 := by rw [h1, h2]; ring
  rw [tvDistVec_apply]
  linarith

/-- Total-variation upper bound for random variables $(X, Y)$ on a probability space
$(\Omega_0, \rho)$: if $X$ has finite distribution $\mu$ and $Y$ has finite distribution $\nu$,
then $\|\mu - \nu\|_{\mathrm{TV}} \le \rho_{\mathbb{R}}\{X \ne Y\}$. -/
theorem tvDistVec_le_prob_ne_of_rv {Ω₀ Ω : Type*} [MeasurableSpace Ω₀] [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {ρ : Measure Ω₀} [IsProbabilityMeasure ρ]
    {X Y : Ω₀ → Ω} {μ ν : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hX_law : ∀ x : Ω, ρ.real {ω | X ω = x} = μ x)
    (hY_law : ∀ y : Ω, ρ.real {ω | Y ω = y} = ν y) :
    tvDistVec μ ν ≤ ρ.real {ω | X ω ≠ Y ω} := by
  classical
  let θ : Ω × Ω → ℝ := fun p ↦ ρ.real {ω | X ω = p.1 ∧ Y ω = p.2}
  have hθ_prob : IsProbDist θ := by
    refine ⟨fun _ ↦ measureReal_nonneg, ?_⟩
    have hdisj : Pairwise (Disjoint on fun p : Ω × Ω ↦ {ω : Ω₀ | X ω = p.1 ∧ Y ω = p.2}) :=
      fun p₁ p₂ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
        hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
    have hmeas (p : Ω × Ω) : MeasurableSet {ω : Ω₀ | X ω = p.1 ∧ Y ω = p.2} :=
      (hX (measurableSet_singleton p.1)).inter (hY (measurableSet_singleton p.2))
    have hunion : (⋃ p : Ω × Ω, {ω : Ω₀ | X ω = p.1 ∧ Y ω = p.2}) = Set.univ := by
      ext ω; simp
    rw [show (∑ p : Ω × Ω, θ p) = ρ.real (⋃ p : Ω × Ω, {ω : Ω₀ | X ω = p.1 ∧ Y ω = p.2}) from
      (measureReal_iUnion_fintype hdisj hmeas).symm, hunion, probReal_univ]
  have hθ_fst (x : Ω) : ∑ y : Ω, θ (x, y) = μ x := by
    have hdisj : Pairwise (Disjoint on fun y : Ω ↦ {ω : Ω₀ | X ω = x ∧ Y ω = y}) :=
      fun y₁ y₂ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.2.symm.trans h2.2)
    have hmeas (y : Ω) : MeasurableSet {ω : Ω₀ | X ω = x ∧ Y ω = y} :=
      (hX (measurableSet_singleton x)).inter (hY (measurableSet_singleton y))
    have hunion : (⋃ y : Ω, {ω : Ω₀ | X ω = x ∧ Y ω = y}) = {ω : Ω₀ | X ω = x} := by
      ext ω; simp
    rw [show (∑ y : Ω, θ (x, y)) = ρ.real (⋃ y : Ω, {ω : Ω₀ | X ω = x ∧ Y ω = y}) from
      (measureReal_iUnion_fintype hdisj hmeas).symm, hunion, hX_law x]
  have hθ_snd (y : Ω) : ∑ x : Ω, θ (x, y) = ν y := by
    have hdisj : Pairwise (Disjoint on fun x : Ω ↦ {ω : Ω₀ | X ω = x ∧ Y ω = y}) :=
      fun x₁ x₂ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.1.symm.trans h2.1)
    have hmeas (x : Ω) : MeasurableSet {ω : Ω₀ | X ω = x ∧ Y ω = y} :=
      (hX (measurableSet_singleton x)).inter (hY (measurableSet_singleton y))
    have hunion : (⋃ x : Ω, {ω : Ω₀ | X ω = x ∧ Y ω = y}) = {ω : Ω₀ | Y ω = y} := by
      ext ω; simp
    rw [show (∑ x : Ω, θ (x, y)) = ρ.real (⋃ x : Ω, {ω : Ω₀ | X ω = x ∧ Y ω = y}) from
      (measureReal_iUnion_fintype hdisj hmeas).symm, hunion, hY_law y]
  have hne_sum : (∑ p : Ω × Ω, if p.1 ≠ p.2 then θ p else 0) = ρ.real {ω | X ω ≠ Y ω} := by
    have hpart : {ω : Ω₀ | X ω ≠ Y ω} =
        ⋃ p ∈ (Finset.univ.filter fun p : Ω × Ω ↦ p.1 ≠ p.2),
          {ω : Ω₀ | X ω = p.1 ∧ Y ω = p.2} := by
      ext ω; simp
    have hdisj : Set.PairwiseDisjoint
        ↑(Finset.univ.filter fun p : Ω × Ω ↦ p.1 ≠ p.2)
        (fun p : Ω × Ω ↦ {ω : Ω₀ | X ω = p.1 ∧ Y ω = p.2}) :=
      fun p₁ _ p₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
        hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
    have hmeas (p : Ω × Ω) : MeasurableSet {ω : Ω₀ | X ω = p.1 ∧ Y ω = p.2} :=
      (hX (measurableSet_singleton p.1)).inter (hY (measurableSet_singleton p.2))
    rw [hpart, measureReal_biUnion_finset hdisj (fun p _ ↦ hmeas p), Finset.sum_filter]
  exact (tvDistVec_le_ne_prob_of_isDistCoupling ⟨hθ_prob, hθ_fst, hθ_snd⟩).trans_eq hne_sum

/-- Constructive optimal coupling of two probability distributions $\mu, \nu$ on a finite space
$\Omega$, placing $\min(\mu(x), \nu(x))$ on the diagonal $(x, x)$ and normalizing the residual
mass $(\mu - \mu \wedge \nu) \otimes (\nu - \mu \wedge \nu) / \|\mu - \nu\|_{\mathrm{TV}}$ off
the diagonal. -/
noncomputable def optimalDistCoupling {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ ν : Ω → ℝ) (p : Ω × Ω) : ℝ :=
  if p.1 = p.2 then min (μ p.1) (ν p.1)
  else if tvDistVec μ ν = 0 then 0
  else (max (μ p.1 - ν p.1) 0 * max (ν p.2 - μ p.2) 0) / tvDistVec μ ν

/-- Definitional unfolding of `optimalDistCoupling`. -/
lemma optimalDistCoupling_def {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (μ ν : Ω → ℝ) :
    optimalDistCoupling μ ν = fun p : Ω × Ω ↦
      if p.1 = p.2 then min (μ p.1) (ν p.1)
      else if tvDistVec μ ν = 0 then 0
      else (max (μ p.1 - ν p.1) 0 * max (ν p.2 - μ p.2) 0) / tvDistVec μ ν := rfl

/-- Coordinatewise evaluation of `optimalDistCoupling`. -/
@[simp, grind =]
lemma optimalDistCoupling_apply {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (μ ν : Ω → ℝ) (x y : Ω) :
    optimalDistCoupling μ ν (x, y) =
      if x = y then min (μ x) (ν x)
      else if tvDistVec μ ν = 0 then 0
      else (max (μ x - ν x) 0 * max (ν y - μ y) 0) / tvDistVec μ ν := rfl

private lemma sum_max_sub_zero_eq_tvDistVec {Ω : Type*} [Fintype Ω] {μ ν : Ω → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    ∑ x : Ω, max (μ x - ν x) 0 = tvDistVec μ ν := by
  have h1 : ∀ x : Ω, |μ x - ν x| = max (μ x - ν x) 0 + max (ν x - μ x) 0 := fun x ↦ by
    rcases le_total (μ x) (ν x) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr h),
        max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr h),
        max_eq_right (sub_nonpos.mpr h)]; ring
  have h2 : ∀ x : Ω, μ x - ν x = max (μ x - ν x) 0 - max (ν x - μ x) 0 := fun x ↦ by
    rcases le_total (μ x) (ν x) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
  have hdiff_sum : ∑ x : Ω, (μ x - ν x) = 0 := by
    rw [Finset.sum_sub_distrib, hμ.sum_eq_one, hν.sum_eq_one, sub_self]
  have hsplit_diff : ∑ x : Ω, max (μ x - ν x) 0 - ∑ x : Ω, max (ν x - μ x) 0 = 0 := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.sum_congr rfl fun x _ ↦ (h2 x).symm).trans hdiff_sum
  have hsum_abs : ∑ x : Ω, |μ x - ν x| =
      ∑ x : Ω, max (μ x - ν x) 0 + ∑ x : Ω, max (ν x - μ x) 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ h1 x
  rw [tvDistVec_apply, hsum_abs]
  linarith

/-- `optimalDistCoupling μ ν` is a genuine coupling of $\mu$ and $\nu$ and attains exact equality
$\sum_{x \ne y} \theta^*(x, y) = \|\mu - \nu\|_{\mathrm{TV}} = \inf_{\theta} \sum_{x \ne y}
\theta(x, y)$. -/
theorem tvDistVec_eq_optimalDistCoupling {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {μ ν : Ω → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    IsDistCoupling (optimalDistCoupling μ ν) μ ν ∧
      (∑ p : Ω × Ω, if p.1 ≠ p.2 then optimalDistCoupling μ ν p else 0) = tvDistVec μ ν ∧
      IsLeast {r : ℝ | ∃ θ : Ω × Ω → ℝ, IsDistCoupling θ μ ν ∧
        r = ∑ p : Ω × Ω, if p.1 ≠ p.2 then θ p else 0} (tvDistVec μ ν) := by
  have hd_pos_sum : ∑ x : Ω, max (μ x - ν x) 0 = tvDistVec μ ν :=
    sum_max_sub_zero_eq_tvDistVec hμ hν
  have hd_neg_sum : ∑ y : Ω, max (ν y - μ y) 0 = tvDistVec μ ν := by
    rw [tvDistVec_comm]; exact sum_max_sub_zero_eq_tvDistVec hν hμ
  have hdiag_sum : ∑ x : Ω, min (μ x) (ν x) = 1 - tvDistVec μ ν := by
    have hmin_eq : ∀ x : Ω, 2 * min (μ x) (ν x) = μ x + ν x - |μ x - ν x| := fun x ↦ by
      rcases le_total (μ x) (ν x) with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    have hsum : 2 * ∑ x : Ω, min (μ x) (ν x) =
        ∑ x : Ω, μ x + ∑ x : Ω, ν x - ∑ x : Ω, |μ x - ν x| := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ hmin_eq x
    rw [hμ.sum_eq_one, hν.sum_eq_one] at hsum
    rw [tvDistVec_apply]
    linarith
  have hdiag_prod_zero : ∀ x : Ω, max (μ x - ν x) 0 * max (ν x - μ x) 0 = 0 := fun x ↦ by
    rcases le_total (μ x) (ν x) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), zero_mul]
    · rw [max_eq_right (sub_nonpos.mpr h), mul_zero]
  have hfst (x : Ω) : ∑ y : Ω, optimalDistCoupling μ ν (x, y) = μ x := by
    rw [← Finset.add_sum_erase Finset.univ (fun y ↦ optimalDistCoupling μ ν (x, y))
      (Finset.mem_univ x), optimalDistCoupling_apply, ite_eq_left rfl]
    by_cases hd0 : tvDistVec μ ν = 0
    · have hμν : μ = ν := tvDistVec_eq_zero_iff.mp hd0
      have hzero : ∑ y ∈ Finset.univ.erase x, optimalDistCoupling μ ν (x, y) = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by
          rw [optimalDistCoupling_apply, ite_eq_right (Finset.ne_of_mem_erase hy).symm,
            ite_eq_left hd0]
      rw [hzero, add_zero, hμν, min_self]
    · have herase : ∑ y ∈ Finset.univ.erase x, optimalDistCoupling μ ν (x, y) =
          max (μ x - ν x) 0 := by
        have hcongr : ∑ y ∈ Finset.univ.erase x, optimalDistCoupling μ ν (x, y) =
            ∑ y ∈ Finset.univ.erase x,
              (max (μ x - ν x) 0 * max (ν y - μ y) 0) / tvDistVec μ ν :=
          Finset.sum_congr rfl fun y hy ↦ by
            rw [optimalDistCoupling_apply, ite_eq_right (Finset.ne_of_mem_erase hy).symm,
              ite_eq_right hd0]
        rw [hcongr, ← Finset.sum_div, ← Finset.mul_sum]
        have hsum_y : ∑ y ∈ Finset.univ.erase x, max (ν y - μ y) 0 =
            tvDistVec μ ν - max (ν x - μ x) 0 := by
          have h := Finset.add_sum_erase Finset.univ (fun y ↦ max (ν y - μ y) 0)
            (Finset.mem_univ x)
          linarith [hd_neg_sum]
        rw [hsum_y, mul_sub, hdiag_prod_zero x, sub_zero, mul_div_cancel_right₀ _ hd0]
      rw [herase]
      rcases le_total (μ x) (ν x) with h | h
      · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
      · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring
  have hsnd (y : Ω) : ∑ x : Ω, optimalDistCoupling μ ν (x, y) = ν y := by
    rw [← Finset.add_sum_erase Finset.univ (fun x ↦ optimalDistCoupling μ ν (x, y))
      (Finset.mem_univ y), optimalDistCoupling_apply, ite_eq_left rfl]
    by_cases hd0 : tvDistVec μ ν = 0
    · have hμν : μ = ν := tvDistVec_eq_zero_iff.mp hd0
      have hzero : ∑ x ∈ Finset.univ.erase y, optimalDistCoupling μ ν (x, y) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          rw [optimalDistCoupling_apply, ite_eq_right (Finset.ne_of_mem_erase hx),
            ite_eq_left hd0]
      rw [hzero, add_zero, hμν, min_self]
    · have herase : ∑ x ∈ Finset.univ.erase y, optimalDistCoupling μ ν (x, y) =
          max (ν y - μ y) 0 := by
        have hcongr : ∑ x ∈ Finset.univ.erase y, optimalDistCoupling μ ν (x, y) =
            ∑ x ∈ Finset.univ.erase y,
              (max (μ x - ν x) 0 * max (ν y - μ y) 0) / tvDistVec μ ν :=
          Finset.sum_congr rfl fun x hx ↦ by
            rw [optimalDistCoupling_apply, ite_eq_right (Finset.ne_of_mem_erase hx),
              ite_eq_right hd0]
        rw [hcongr, ← Finset.sum_div, ← Finset.sum_mul]
        have hsum_x : ∑ x ∈ Finset.univ.erase y, max (μ x - ν x) 0 =
            tvDistVec μ ν - max (μ y - ν y) 0 := by
          have h := Finset.add_sum_erase Finset.univ (fun x ↦ max (μ x - ν x) 0)
            (Finset.mem_univ y)
          linarith [hd_pos_sum]
        rw [hsum_x, sub_mul, hdiag_prod_zero y, sub_zero, mul_div_cancel_left₀ _ hd0]
      rw [herase]
      rcases le_total (μ y) (ν y) with h | h
      · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring
      · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h), add_zero]
  have hnonneg (p : Ω × Ω) : 0 ≤ optimalDistCoupling μ ν p := by
    rw [optimalDistCoupling_def]
    dsimp only
    by_cases hp : p.1 = p.2
    · rw [ite_eq_left hp]; exact le_min (hμ.nonneg _) (hν.nonneg _)
    · rw [ite_eq_right hp]
      by_cases hd0 : tvDistVec μ ν = 0
      · rw [ite_eq_left hd0]
      · rw [ite_eq_right hd0]
        exact div_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _))
          (tvDistVec_nonneg μ ν)
  have hsum_one : ∑ p : Ω × Ω, optimalDistCoupling μ ν p = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [hfst, hμ.sum_eq_one]
  have hcoup : IsDistCoupling (optimalDistCoupling μ ν) μ ν := ⟨⟨hnonneg, hsum_one⟩, hfst, hsnd⟩
  have hoff : (∑ p : Ω × Ω, if p.1 ≠ p.2 then optimalDistCoupling μ ν p else 0) =
      tvDistVec μ ν := by
    have hsplit : ∑ p : Ω × Ω, optimalDistCoupling μ ν p =
        (∑ p : Ω × Ω, if p.1 = p.2 then optimalDistCoupling μ ν p else 0) +
        (∑ p : Ω × Ω, if p.1 ≠ p.2 then optimalDistCoupling μ ν p else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p.1 = p.2 <;> simp [hp]
    have hdiag : (∑ p : Ω × Ω, if p.1 = p.2 then optimalDistCoupling μ ν p else 0) =
        ∑ x : Ω, min (μ x) (ν x) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [Finset.sum_ite_eq, Finset.mem_univ]
    linarith [hsum_one, hsplit, hdiag, hdiag_sum]
  refine ⟨hcoup, hoff, ⟨⟨optimalDistCoupling μ ν, hcoup, hoff.symm⟩, ?_⟩⟩
  rintro _ ⟨θ, hθ, rfl⟩
  exact tvDistVec_le_ne_prob_of_isDistCoupling hθ

end DistCoupling

/-! ### 2. Markov couplings, sticking, coupling lemma, faithful vs. non-faithful couplings -/

section MarkovCouplingAndFaithfulness

/-- A process pair $(X_i, Y_i)_{i \ge 0}$ on a probability space $(\Omega_0, \rho)$ is a
*Markov coupling* for transition matrix $P$ and initial distributions $\mu_0, \nu_0$ if at every
step $i \ge 0$ the marginal distributions of $X_i$ and $Y_i$ are $\mu_0 P^i$ and $\nu_0 P^i$
respectively. -/
structure IsMarkovCoupling {Ω₀ Ω : Type*} [MeasurableSpace Ω₀] [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (ρ : Measure Ω₀) [IsProbabilityMeasure ρ]
    (X Y : ℕ → Ω₀ → Ω) (P : Matrix Ω Ω ℝ) (μ₀ ν₀ : Ω → ℝ) : Prop where
  /-- The transition matrix $P$ is row-stochastic. -/
  isStochastic : IsStochasticMatrix P
  /-- First initial vector $\mu_0$ is a probability distribution. -/
  isProbDist_left : IsProbDist μ₀
  /-- Second initial vector $\nu_0$ is a probability distribution. -/
  isProbDist_right : IsProbDist ν₀
  /-- Measurability of $X_i$ for all $i$. -/
  measurable_left : ∀ i : ℕ, Measurable (X i)
  /-- Measurability of $Y_i$ for all $i$. -/
  measurable_right : ∀ i : ℕ, Measurable (Y i)
  /-- Marginal law of $X_i$ equals $\mu_0 P^i$. -/
  marginal_left : ∀ i : ℕ, chainDist ρ X i = μ₀ ᵥ* P ^ i
  /-- Marginal law of $Y_i$ equals $\nu_0 P^i$. -/
  marginal_right : ∀ i : ℕ, chainDist ρ Y i = ν₀ ᵥ* P ^ i

/-- Definitional unfolding of `IsMarkovCoupling`. -/
lemma isMarkovCoupling_def {Ω₀ Ω : Type*} [MeasurableSpace Ω₀] [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (ρ : Measure Ω₀) [IsProbabilityMeasure ρ]
    (X Y : ℕ → Ω₀ → Ω) (P : Matrix Ω Ω ℝ) (μ₀ ν₀ : Ω → ℝ) :
    IsMarkovCoupling ρ X Y P μ₀ ν₀ ↔
      IsStochasticMatrix P ∧ IsProbDist μ₀ ∧ IsProbDist ν₀ ∧
        (∀ i : ℕ, Measurable (X i)) ∧ (∀ i : ℕ, Measurable (Y i)) ∧
        (∀ i : ℕ, chainDist ρ X i = μ₀ ᵥ* P ^ i) ∧
        (∀ i : ℕ, chainDist ρ Y i = ν₀ ᵥ* P ^ i) :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- First meeting time $T(\omega) = \inf\{i \in \mathbb{N} \mid X_i(\omega) = Y_i(\omega)\}$
in $\mathbb{N}_\infty$. -/
noncomputable def meetingTime {Ω₀ Ω : Type*} (X Y : ℕ → Ω₀ → Ω) (ω : Ω₀) : ℕ∞ :=
  ⨅ (i : ℕ) (_ : X i ω = Y i ω), (i : ℕ∞)

/-- Definitional unfolding of `meetingTime`. -/
lemma meetingTime_def {Ω₀ Ω : Type*} (X Y : ℕ → Ω₀ → Ω) :
    meetingTime X Y = fun ω ↦ ⨅ (i : ℕ) (_ : X i ω = Y i ω), (i : ℕ∞) := rfl

/-- Pointwise evaluation of `meetingTime`. -/
@[simp, grind =]
lemma meetingTime_apply {Ω₀ Ω : Type*} (X Y : ℕ → Ω₀ → Ω) (ω : Ω₀) :
    meetingTime X Y ω = ⨅ (i : ℕ) (_ : X i ω = Y i ω), (i : ℕ∞) := rfl

/-- Characterization of `(n : ℕ∞) < meetingTime X Y ω` as disagreement for all $k \le n$. -/
theorem lt_meetingTime_iff {Ω₀ Ω : Type*} (X Y : ℕ → Ω₀ → Ω) (n : ℕ) (ω : Ω₀) :
    (n : ℕ∞) < meetingTime X Y ω ↔ ∀ k ≤ n, X k ω ≠ Y k ω := by
  rw [meetingTime_apply]
  refine ⟨fun h k hk heq ↦ ?_, fun h ↦ ?_⟩
  · have hle := h.trans_le (iInf₂_le k heq)
    rw [Nat.cast_lt] at hle
    omega
  · refine lt_of_not_ge fun hle ↦ ?_
    by_cases hex : ∃ k : ℕ, X k ω = Y k ω
    · classical
      let m := Nat.find hex
      have hm_eq : X m ω = Y m ω := Nat.find_spec hex
      have hm_le : (m : ℕ∞) = ⨅ (i : ℕ) (_ : X i ω = Y i ω), (i : ℕ∞) :=
        le_antisymm (le_iInf₂ fun i hi ↦ Nat.cast_le.mpr (Nat.find_min' hex hi)) (iInf₂_le m hm_eq)
      rw [← hm_le, Nat.cast_le] at hle
      exact h m hle hm_eq
    · have htop : (⨅ (i : ℕ) (_ : X i ω = Y i ω), (i : ℕ∞)) = ⊤ := by
        simp only [iInf_eq_top]
        exact fun i hi ↦ (hex ⟨i, hi⟩).elim
      rw [htop] at hle
      exact (WithTop.coe_lt_top n).not_ge hle

/-- Sticking operation: given $(X_i, Y_i)_{i \ge 0}$ and a time $T(\omega) \in \mathbb{N}_\infty$,
define $Z_i(\omega) = Y_i(\omega)$ if $i \le T(\omega)$ and $X_i(\omega)$ otherwise. -/
noncomputable def stickProcess {Ω₀ Ω : Type*} (X Y : ℕ → Ω₀ → Ω) (T : Ω₀ → ℕ∞)
    (i : ℕ) (ω : Ω₀) : Ω :=
  if (i : ℕ∞) ≤ T ω then Y i ω else X i ω

/-- Definitional unfolding of `stickProcess`. -/
lemma stickProcess_def {Ω₀ Ω : Type*} (X Y : ℕ → Ω₀ → Ω) (T : Ω₀ → ℕ∞) :
    stickProcess X Y T = fun (i : ℕ) ω ↦ if (i : ℕ∞) ≤ T ω then Y i ω else X i ω := rfl

/-- Pointwise evaluation of `stickProcess`. -/
@[simp, grind =]
lemma stickProcess_apply {Ω₀ Ω : Type*} (X Y : ℕ → Ω₀ → Ω) (T : Ω₀ → ℕ∞) (i : ℕ) (ω : Ω₀) :
    stickProcess X Y T i ω = if (i : ℕ∞) ≤ T ω then Y i ω else X i ω := rfl

/-- When $T = \mathrm{meetingTime}\,X\,Y$, the pair $(X, Z)$ agrees with the meeting-time splice
of $(X, Y)$ and satisfies the *now-equals-forever* property: if $X_i \ne Z_i$, then $T > i$. -/
lemma stickProcess_meetingTime_ne_iff {Ω₀ Ω : Type*} (X Y : ℕ → Ω₀ → Ω) (i : ℕ) (ω : Ω₀) :
    X i ω ≠ stickProcess X Y (meetingTime X Y) i ω ↔ (i : ℕ∞) < meetingTime X Y ω := by
  rw [stickProcess_apply, lt_meetingTime_iff]
  refine ⟨fun hne k hk heq ↦ ?_, fun hforall ↦ ?_⟩
  · have hle : meetingTime X Y ω ≤ (k : ℕ∞) := iInf₂_le k heq
    rcases lt_or_eq_of_le (hle.trans (Nat.cast_le.mpr hk)) with hlt | heq'
    · rw [ite_eq_right hlt.not_ge] at hne
      exact hne rfl
    · have hle_i : (i : ℕ∞) ≤ meetingTime X Y ω := heq'.symm ▸ le_rfl
      rw [ite_eq_left hle_i] at hne
      have hk_le_i : (k : ℕ∞) ≤ (i : ℕ∞) := Nat.cast_le.mpr hk
      have hi_le_k : (i : ℕ∞) ≤ (k : ℕ∞) := le_trans (heq'.symm ▸ le_rfl) hle
      have hk_eq : k = i := Nat.cast_injective (le_antisymm hk_le_i hi_le_k)
      subst hk_eq
      exact hne heq
  · have hlt : (i : ℕ∞) < meetingTime X Y ω := (lt_meetingTime_iff X Y i ω).mpr hforall
    rw [ite_eq_left hlt.le]
    exact hforall i le_rfl

/-- *Now-equals-forever* property for a process pair $(X_i, Z_i)$: whenever $X_j = Z_j$, one has
$X_k = Z_k$ for all $k \ge j$. -/
def NowEqualsForever {Ω₀ Ω : Type*} (X Z : ℕ → Ω₀ → Ω) : Prop :=
  ∀ (ω : Ω₀) (j k : ℕ), j ≤ k → X j ω = Z j ω → X k ω = Z k ω

/-- Definitional unfolding of `NowEqualsForever`. -/
lemma nowEqualsForever_def {Ω₀ Ω : Type*} (X Z : ℕ → Ω₀ → Ω) :
    NowEqualsForever X Z = ∀ (ω : Ω₀) (j k : ℕ), j ≤ k → X j ω = Z j ω → X k ω = Z k ω := rfl

/-- Equivalence characterization of `NowEqualsForever`. -/
@[simp, grind =]
lemma nowEqualsForever_iff {Ω₀ Ω : Type*} {X Z : ℕ → Ω₀ → Ω} :
    NowEqualsForever X Z ↔ ∀ (ω : Ω₀) (j k : ℕ), j ≤ k → X j ω = Z j ω → X k ω = Z k ω := Iff.rfl

/-- Sticking at `meetingTime X Y` yields a pair $(X, Z)$ satisfying `NowEqualsForever`. -/
theorem nowEqualsForever_stickProcess_meetingTime {Ω₀ Ω : Type*} (X Y : ℕ → Ω₀ → Ω) :
    NowEqualsForever X (stickProcess X Y (meetingTime X Y)) := by
  intro ω j k hjk hj
  by_contra hne
  have hlt_k : (k : ℕ∞) < meetingTime X Y ω := (stickProcess_meetingTime_ne_iff X Y k ω).mp hne
  have hlt_j : (j : ℕ∞) < meetingTime X Y ω :=
    lt_of_le_of_lt (Nat.cast_le.mpr hjk) hlt_k
  exact (stickProcess_meetingTime_ne_iff X Y j ω).mpr hlt_j hj

/-- Coupling inequality under the now-equals-forever property: for any Markov coupling
$(X_i, Y_i)_{i \ge 0}$ of $\mu_0 P^i$ and $\nu_0 P^i$ satisfying `NowEqualsForever X Y`,
$\|\mu_0 P^i - \nu_0 P^i\|_{\mathrm{TV}} \le \rho_{\mathbb{R}}\{i < T\}$. -/
theorem coupling_lemma_now_equals_forever {Ω₀ Ω : Type*} [MeasurableSpace Ω₀] [Fintype Ω]
    [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {ρ : Measure Ω₀} [IsProbabilityMeasure ρ]
    {X Y : ℕ → Ω₀ → Ω} {P : Matrix Ω Ω ℝ} {μ₀ ν₀ : Ω → ℝ}
    (hCoup : IsMarkovCoupling ρ X Y P μ₀ ν₀)
    (hNEF : NowEqualsForever X Y) (i : ℕ) :
    tvDistVec (μ₀ ᵥ* P ^ i) (ν₀ ᵥ* P ^ i) ≤ ρ.real {ω | (i : ℕ∞) < meetingTime X Y ω} := by
  have htv : tvDistVec (μ₀ ᵥ* P ^ i) (ν₀ ᵥ* P ^ i) ≤ ρ.real {ω | X i ω ≠ Y i ω} :=
    tvDistVec_le_prob_ne_of_rv (hCoup.measurable_left i) (hCoup.measurable_right i)
      (fun x ↦ congr_fun (hCoup.marginal_left i) x)
      (fun y ↦ congr_fun (hCoup.marginal_right i) y)
  have heq_set : {ω : Ω₀ | X i ω ≠ Y i ω} = {ω : Ω₀ | (i : ℕ∞) < meetingTime X Y ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, lt_meetingTime_iff]
    refine ⟨fun hne k hk heq ↦ hne (hNEF ω k i hk heq), fun hforall ↦ hforall i le_rfl⟩
  rwa [← heq_set]

/-- Stationary coupling upper bound: if $\pi$ is stationary for $P$, then for any Markov coupling
$(X_i, Y_i)_{i \ge 0}$ of $\pi$ and $\nu_0$ satisfying `NowEqualsForever X Y`,
$\|\nu_0 P^i - \pi\|_{\mathrm{TV}} \le \rho_{\mathbb{R}}\{i < T\}$. -/
theorem coupling_lemma_stationary {Ω₀ Ω : Type*} [MeasurableSpace Ω₀] [Fintype Ω]
    [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {ρ : Measure Ω₀} [IsProbabilityMeasure ρ]
    {X Y : ℕ → Ω₀ → Ω} {P : Matrix Ω Ω ℝ} {π ν₀ : Ω → ℝ}
    (hπ_stat : IsStationaryMeasure P π) (hCoup : IsMarkovCoupling ρ X Y P π ν₀)
    (hNEF : NowEqualsForever X Y) (i : ℕ) :
    tvDistVec (ν₀ ᵥ* P ^ i) π ≤ ρ.real {ω | (i : ℕ∞) < meetingTime X Y ω} := by
  have h := coupling_lemma_now_equals_forever hCoup hNEF i
  rwa [(isStationaryMeasure_iff (P ^ i) π).mp (hπ_stat.pow i), tvDistVec_comm] at h

/-- Mixing-time upper bound via Markov couplings: if $\pi$ is a stationary probability distribution
for $P$ and from every initial state $x \in \Omega$ there exists a Markov coupling of $\pi$ and
`Pi.single x 1` satisfying `NowEqualsForever` whose meeting time exceeds $i$ with probability at
most $\varepsilon$, then `P.maxTvDist π i ≤ ε` and `P.mixingTime π ε ≤ i`. -/
theorem maxTvDist_and_mixingTime_le_of_forall_coupling {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {P : Matrix Ω Ω ℝ} {π : Ω → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure P π) {i : ℕ} {ε : ℝ}
    (hCoup : ∀ x : Ω, ∃ (Ω₀ : Type*) (_ : MeasurableSpace Ω₀) (ρ : Measure Ω₀)
      (_ : IsProbabilityMeasure ρ) (X Y : ℕ → Ω₀ → Ω),
      IsMarkovCoupling ρ X Y P π (Pi.single x 1) ∧
      NowEqualsForever X Y ∧
      ρ.real {ω | (i : ℕ∞) < meetingTime X Y ω} ≤ ε) :
    P.maxTvDist π i ≤ ε ∧ P.mixingTime π ε ≤ i := by
  have : Nonempty Ω := hπ_prob.nonempty
  have hmax : P.maxTvDist π i ≤ ε := by
    rw [Matrix.maxTvDist_eq_sup']
    refine Finset.sup'_le _ _ fun x _ ↦ ?_
    obtain ⟨Ω₀, mΩ₀, ρ, hρ, X, Y, hc, hnef, hbd⟩ := hCoup x
    have hstep := coupling_lemma_stationary hπ_stat hc hnef i
    have hrow : Pi.single x (1 : ℝ) ᵥ* P ^ i = (P ^ i) x := by
      ext y; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
    rw [hrow] at hstep
    exact hstep.trans hbd
  exact ⟨hmax, Matrix.mixingTime_le_of_le hmax⟩

/-- A transition matrix $Q$ on $\Omega \times \Omega$ is a *faithful coupling* of $P$ if all
entries of $Q$ are nonnegative, every row marginal over the second coordinate equals $P(i, i')$,
and every row marginal over the first coordinate equals $P(j, j')$. -/
def IsFaithfulCoupling {Ω : Type*} [Fintype Ω] (Q : Matrix (Ω × Ω) (Ω × Ω) ℝ)
    (P : Matrix Ω Ω ℝ) : Prop :=
  (∀ i j i' j' : Ω, 0 ≤ Q (i, j) (i', j')) ∧
  (∀ i j i' : Ω, ∑ j' : Ω, Q (i, j) (i', j') = P i i') ∧
  (∀ i j j' : Ω, ∑ i' : Ω, Q (i, j) (i', j') = P j j')

/-- Definitional unfolding of `IsFaithfulCoupling`. -/
lemma isFaithfulCoupling_def {Ω : Type*} [Fintype Ω] (Q : Matrix (Ω × Ω) (Ω × Ω) ℝ)
    (P : Matrix Ω Ω ℝ) :
    IsFaithfulCoupling Q P ↔
      (∀ i j i' j' : Ω, 0 ≤ Q (i, j) (i', j')) ∧
      (∀ i j i' : Ω, ∑ j' : Ω, Q (i, j) (i', j') = P i i') ∧
      (∀ i j j' : Ω, ∑ i' : Ω, Q (i, j) (i', j') = P j j') := Iff.rfl

/-- Equivalence characterization of `IsFaithfulCoupling`. -/
@[simp, grind =]
lemma isFaithfulCoupling_iff {Ω : Type*} [Fintype Ω] {Q : Matrix (Ω × Ω) (Ω × Ω) ℝ}
    {P : Matrix Ω Ω ℝ} :
    IsFaithfulCoupling Q P ↔
      (∀ i j i' j' : Ω, 0 ≤ Q (i, j) (i', j')) ∧
      (∀ i j i' : Ω, ∑ j' : Ω, Q (i, j) (i', j') = P i i') ∧
      (∀ i j j' : Ω, ∑ i' : Ω, Q (i, j) (i', j') = P j j') := Iff.rfl

private lemma cond_fst_and_snd_eq_sum_of_markovChain {Ω₀ Ω : Type*} [MeasurableSpace Ω₀]
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {ρ : Measure Ω₀} [IsProbabilityMeasure ρ] {X Y : ℕ → Ω₀ → Ω}
    {Q : Matrix (Ω × Ω) (Ω × Ω) ℝ}
    (hMC : IsTimeHomogeneousMarkovChain ρ (fun t ω ↦ (X t ω, Y t ω)) Q)
    {t : ℕ} {x y : Ω} (hpos : ρ {ω | X t ω = x ∧ Y t ω = y} ≠ 0) :
    (∀ x' : Ω, (ρ[|{ω | X t ω = x ∧ Y t ω = y}]).real {ω | X (t + 1) ω = x'} =
      ∑ y' : Ω, Q (x, y) (x', y')) ∧
    (∀ y' : Ω, (ρ[|{ω | X t ω = x ∧ Y t ω = y}]).real {ω | Y (t + 1) ω = y'} =
      ∑ x' : Ω, Q (x, y) (x', y')) := by
  let W : ℕ → Ω₀ → Ω × Ω := fun s ω ↦ (X s ω, Y s ω)
  have hB : {ω : Ω₀ | X t ω = x ∧ Y t ω = y} = {ω : Ω₀ | W t ω = (x, y)} := by
    ext ω; simp [W, Prod.ext_iff]
  have hposW : ρ {ω | W t ω = (x, y)} ≠ 0 := by rwa [← hB]
  have hB_meas : MeasurableSet {ω : Ω₀ | W t ω = (x, y)} :=
    hMC.measurable_step t (measurableSet_singleton (x, y))
  have : IsProbabilityMeasure (ρ[|{ω | W t ω = (x, y)}]) :=
    cond_isProbabilityMeasure hposW
  refine ⟨fun x' ↦ ?_, fun y' ↦ ?_⟩
  · have hunion : {ω : Ω₀ | X (t + 1) ω = x'} = ⋃ y' : Ω, {ω : Ω₀ | W (t + 1) ω = (x', y')} := by
      ext ω; simp [W, Prod.ext_iff]
    have hdisj : Pairwise (Disjoint on fun y' : Ω ↦ {ω : Ω₀ | W (t + 1) ω = (x', y')}) :=
      fun y₁ y₂ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
        hne (congrArg Prod.snd (h1.symm.trans h2))
    have hmeas (y' : Ω) : MeasurableSet {ω : Ω₀ | W (t + 1) ω = (x', y')} :=
      hMC.measurable_step (t + 1) (measurableSet_singleton (x', y'))
    rw [hB, hunion, measureReal_iUnion_fintype hdisj hmeas]
    exact Finset.sum_congr rfl fun y' _ ↦ hMC.cond_one_step_eq_apply t (x, y) (x', y') hposW
  · have hunion : {ω : Ω₀ | Y (t + 1) ω = y'} = ⋃ x' : Ω, {ω : Ω₀ | W (t + 1) ω = (x', y')} := by
      ext ω; simp [W, Prod.ext_iff]
    have hdisj : Pairwise (Disjoint on fun x' : Ω ↦ {ω : Ω₀ | W (t + 1) ω = (x', y')}) :=
      fun x₁ x₂ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
        hne (congrArg Prod.fst (h1.symm.trans h2))
    have hmeas (x' : Ω) : MeasurableSet {ω : Ω₀ | W (t + 1) ω = (x', y')} :=
      hMC.measurable_step (t + 1) (measurableSet_singleton (x', y'))
    rw [hB, hunion, measureReal_iUnion_fintype hdisj hmeas]
    exact Finset.sum_congr rfl fun x' _ ↦ hMC.cond_one_step_eq_apply t (x, y) (x', y') hposW

/-- Conditional-probability form of a faithful coupling: if $(X_t, Y_t)_{t \ge 0}$ is a
time-homogeneous Markov chain on $\Omega \times \Omega$ with transition matrix $Q$ and
`IsFaithfulCoupling Q P`, then whenever $\rho\{X_t = x \land Y_t = y\} \ne 0$, the conditional
next-step probabilities satisfy $\rho[X_{t+1} = x' \mid X_t = x,\ Y_t = y] = P(x, x')$ and
$\rho[Y_{t+1} = y' \mid X_t = x,\ Y_t = y] = P(y, y')$. -/
theorem cond_step_eq_of_isFaithfulCoupling {Ω₀ Ω : Type*} [MeasurableSpace Ω₀]
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {ρ : Measure Ω₀} [IsProbabilityMeasure ρ] {X Y : ℕ → Ω₀ → Ω}
    {Q : Matrix (Ω × Ω) (Ω × Ω) ℝ} {P : Matrix Ω Ω ℝ}
    (hMC : IsTimeHomogeneousMarkovChain ρ (fun t ω ↦ (X t ω, Y t ω)) Q)
    (hQ : IsFaithfulCoupling Q P) (t : ℕ) (x y x' y' : Ω)
    (hpos : ρ {ω | X t ω = x ∧ Y t ω = y} ≠ 0) :
    (ρ[|{ω | X t ω = x ∧ Y t ω = y}]).real {ω | X (t + 1) ω = x'} = P x x' ∧
      (ρ[|{ω | X t ω = x ∧ Y t ω = y}]).real {ω | Y (t + 1) ω = y'} = P y y' := by
  obtain ⟨hfst, hsnd⟩ := cond_fst_and_snd_eq_sum_of_markovChain hMC hpos
  exact ⟨(hfst x').trans (hQ.2.1 x y x'), (hsnd y').trans (hQ.2.2 x y y')⟩

/-- Converse conditional-probability criterion for faithfulness: if $(X_t, Y_t)_{t \ge 0}$ is a
time-homogeneous Markov chain on $\Omega \times \Omega$ with transition matrix $Q$ and at some step
$t \in \mathbb{N}$ every joint state $(x, y)$ has nonzero probability and satisfies
$\rho[X_{t+1} = x' \mid X_t = x,\ Y_t = y] = P(x, x')$ and
$\rho[Y_{t+1} = y' \mid X_t = x,\ Y_t = y] = P(y, y')$, then `IsFaithfulCoupling Q P` holds. -/
theorem isFaithfulCoupling_of_cond_step_eq {Ω₀ Ω : Type*} [MeasurableSpace Ω₀]
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {ρ : Measure Ω₀} [IsProbabilityMeasure ρ] {X Y : ℕ → Ω₀ → Ω}
    {Q : Matrix (Ω × Ω) (Ω × Ω) ℝ} {P : Matrix Ω Ω ℝ}
    (hMC : IsTimeHomogeneousMarkovChain ρ (fun t ω ↦ (X t ω, Y t ω)) Q)
    {t : ℕ} (hpos : ∀ x y : Ω, ρ {ω | X t ω = x ∧ Y t ω = y} ≠ 0)
    (hfst : ∀ x y x' : Ω,
      (ρ[|{ω | X t ω = x ∧ Y t ω = y}]).real {ω | X (t + 1) ω = x'} = P x x')
    (hsnd : ∀ x y y' : Ω,
      (ρ[|{ω | X t ω = x ∧ Y t ω = y}]).real {ω | Y (t + 1) ω = y'} = P y y') :
    IsFaithfulCoupling Q P := by
  refine ⟨fun i j i' j' ↦ hMC.isStochastic.nonneg (i, j) (i', j'), fun i j i' ↦ ?_,
    fun i j j' ↦ ?_⟩
  · exact ((cond_fst_and_snd_eq_sum_of_markovChain hMC (hpos i j)).1 i').symm.trans (hfst i j i')
  · exact ((cond_fst_and_snd_eq_sum_of_markovChain hMC (hpos i j)).2 j').symm.trans (hsnd i j j')

/-- Equivalence between `IsFaithfulCoupling Q P` and the one-step conditional marginal identities
for any time-homogeneous Markov chain $(X_t, Y_t)_{t \ge 0}$ with transition matrix $Q$ at a step
$t$ where every joint state $(x, y) \in \Omega \times \Omega$ has nonzero probability. -/
theorem isFaithfulCoupling_iff_cond_step_eq {Ω₀ Ω : Type*} [MeasurableSpace Ω₀]
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {ρ : Measure Ω₀} [IsProbabilityMeasure ρ] {X Y : ℕ → Ω₀ → Ω}
    {Q : Matrix (Ω × Ω) (Ω × Ω) ℝ} {P : Matrix Ω Ω ℝ}
    (hMC : IsTimeHomogeneousMarkovChain ρ (fun t ω ↦ (X t ω, Y t ω)) Q)
    {t : ℕ} (hpos : ∀ x y : Ω, ρ {ω | X t ω = x ∧ Y t ω = y} ≠ 0) :
    IsFaithfulCoupling Q P ↔
      (∀ x y x' : Ω,
        (ρ[|{ω | X t ω = x ∧ Y t ω = y}]).real {ω | X (t + 1) ω = x'} = P x x') ∧
      (∀ x y y' : Ω,
        (ρ[|{ω | X t ω = x ∧ Y t ω = y}]).real {ω | Y (t + 1) ω = y'} = P y y') :=
  ⟨fun hQ ↦ ⟨fun x y x' ↦ (cond_step_eq_of_isFaithfulCoupling hMC hQ t x y x' x (hpos x y)).1,
      fun x y y' ↦ (cond_step_eq_of_isFaithfulCoupling hMC hQ t x y x y' (hpos x y)).2⟩,
   fun ⟨hfst, hsnd⟩ ↦ isFaithfulCoupling_of_cond_step_eq hMC hpos hfst hsnd⟩

/-- Every faithful coupling $Q$ of a row-stochastic matrix $P$ is row-stochastic on
$\Omega \times \Omega$. -/
theorem isStochasticMatrix_of_isFaithfulCoupling {Ω : Type*} [Fintype Ω]
    {Q : Matrix (Ω × Ω) (Ω × Ω) ℝ} {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P)
    (hQ : IsFaithfulCoupling Q P) : IsStochasticMatrix Q := by
  refine ⟨fun p q ↦ hQ.1 p.1 p.2 q.1 q.2, fun p ↦ ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [hQ.2.1 p.1 p.2]
  exact hP.row_sum p.1

/-- Faithful couplings match `TauCeti.IsCoupling` on the associated Markov kernels. -/
theorem isFaithfulCoupling_iff_kernel_isCoupling {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {Q : Matrix (Ω × Ω) (Ω × Ω) ℝ} {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P)
    (hQ : IsStochasticMatrix Q) :
    IsFaithfulCoupling Q P ↔
      ∀ p : Ω × Ω, TauCeti.IsCoupling
        (Matrix.rowStochastic.toKernel hQ.toRowStochastic p)
        (Matrix.rowStochastic.toKernel hP.toRowStochastic p.1)
        (Matrix.rowStochastic.toKernel hP.toRowStochastic p.2) := by
  refine ⟨fun h ⟨i, j⟩ ↦ ?_, fun h ↦ ⟨fun _ _ _ _ ↦ hQ.nonneg _ _, fun i j i' ↦ ?_,
    fun i j j' ↦ ?_⟩⟩
  · refine ⟨Measure.ext_iff_singleton.mpr fun i' ↦ ?_,
      Measure.ext_iff_singleton.mpr fun j' ↦ ?_⟩
    · rw [Measure.fst_apply (measurableSet_singleton i')]
      have hdisj : Pairwise (Disjoint on fun j' : Ω ↦ ({(i', j')} : Set (Ω × Ω))) :=
        fun j₁ j₂ hne ↦ Set.disjoint_left.mpr fun z h1 h2 ↦
          hne (congrArg Prod.snd (h1.symm.trans h2))
      have hunion : Prod.fst ⁻¹' ({i'} : Set Ω) = ⋃ j' : Ω, {(i', j')} := by
        ext ⟨a, b⟩; simp [eq_comm]
      rw [hunion, measure_iUnion hdisj (fun _ ↦ measurableSet_singleton _), tsum_fintype]
      simp_rw [Matrix.rowStochastic.toKernel_apply_singleton]
      rw [← ENNReal.ofNNReal_finsetSum]
      refine congrArg ENNReal.ofNNReal ?_
      rw [← NNReal.coe_inj, NNReal.coe_sum]
      simpa only [IsStochasticMatrix.coe_toRowStochastic_apply hQ,
        IsStochasticMatrix.coe_toRowStochastic_apply hP] using h.2.1 i j i'
    · rw [Measure.snd_apply (measurableSet_singleton j')]
      have hdisj : Pairwise (Disjoint on fun i' : Ω ↦ ({(i', j')} : Set (Ω × Ω))) :=
        fun i₁ i₂ hne ↦ Set.disjoint_left.mpr fun z h1 h2 ↦
          hne (congrArg Prod.fst (h1.symm.trans h2))
      have hunion : Prod.snd ⁻¹' ({j'} : Set Ω) = ⋃ i' : Ω, {(i', j')} := by
        ext ⟨a, b⟩; simp [eq_comm]
      rw [hunion, measure_iUnion hdisj (fun _ ↦ measurableSet_singleton _), tsum_fintype]
      simp_rw [Matrix.rowStochastic.toKernel_apply_singleton]
      rw [← ENNReal.ofNNReal_finsetSum]
      refine congrArg ENNReal.ofNNReal ?_
      rw [← NNReal.coe_inj, NNReal.coe_sum]
      simpa only [IsStochasticMatrix.coe_toRowStochastic_apply hQ,
        IsStochasticMatrix.coe_toRowStochastic_apply hP] using h.2.2 i j j'
  · have hf := congrArg (fun m : Measure Ω ↦ m {i'}) (h (i, j)).fst_eq
    rw [Measure.fst_apply (measurableSet_singleton i')] at hf
    have hunion : Prod.fst ⁻¹' ({i'} : Set Ω) = ⋃ j' : Ω, {(i', j')} := by
      ext ⟨a, b⟩; simp [eq_comm]
    have hdisj : Pairwise (Disjoint on fun j' : Ω ↦ ({(i', j')} : Set (Ω × Ω))) :=
      fun j₁ j₂ hne ↦ Set.disjoint_left.mpr fun z h1 h2 ↦
        hne (congrArg Prod.snd (h1.symm.trans h2))
    rw [hunion, measure_iUnion hdisj (fun _ ↦ measurableSet_singleton _), tsum_fintype] at hf
    simp_rw [Matrix.rowStochastic.toKernel_apply_singleton] at hf
    have hcoe := congrArg ENNReal.toReal hf
    rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.coe_ne_top)] at hcoe
    simpa only [ENNReal.coe_toReal, IsStochasticMatrix.coe_toRowStochastic_apply hQ,
      IsStochasticMatrix.coe_toRowStochastic_apply hP] using hcoe
  · have hs := congrArg (fun m : Measure Ω ↦ m {j'}) (h (i, j)).snd_eq
    rw [Measure.snd_apply (measurableSet_singleton j')] at hs
    have hunion : Prod.snd ⁻¹' ({j'} : Set Ω) = ⋃ i' : Ω, {(i', j')} := by
      ext ⟨a, b⟩; simp [eq_comm]
    have hdisj : Pairwise (Disjoint on fun i' : Ω ↦ ({(i', j')} : Set (Ω × Ω))) :=
      fun i₁ i₂ hne ↦ Set.disjoint_left.mpr fun z h1 h2 ↦
        hne (congrArg Prod.fst (h1.symm.trans h2))
    rw [hunion, measure_iUnion hdisj (fun _ ↦ measurableSet_singleton _), tsum_fintype] at hs
    simp_rw [Matrix.rowStochastic.toKernel_apply_singleton] at hs
    have hcoe := congrArg ENNReal.toReal hs
    rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.coe_ne_top)] at hcoe
    simpa only [ENNReal.coe_toReal, IsStochasticMatrix.coe_toRowStochastic_apply hQ,
      IsStochasticMatrix.coe_toRowStochastic_apply hP] using hcoe

/-- Marginal characterization of faithful couplings: a row-stochastic matrix $Q$ on
$\Omega \times \Omega$ is a faithful coupling of $P$ if and only if
$\sum_{j'} Q((i, j), (i', j')) = P(i, i')$ and $\sum_{i'} Q((i, j), (i', j')) = P(j, j')$
for all $i, j, i', j' \in \Omega$. -/
theorem isFaithfulCoupling_iff_marginals {Ω : Type*} [Fintype Ω]
    {Q : Matrix (Ω × Ω) (Ω × Ω) ℝ} {P : Matrix Ω Ω ℝ} (hQ : IsStochasticMatrix Q) :
    IsFaithfulCoupling Q P ↔
      (∀ i j i' : Ω, ∑ j' : Ω, Q (i, j) (i', j') = P i i') ∧
      (∀ i j j' : Ω, ∑ i' : Ω, Q (i, j) (i', j') = P j j') := by
  simp [isFaithfulCoupling_iff, hQ.nonneg]

/-- Sticking equivalence for faithful couplings: for any faithful coupling transition matrix $Q$
of $P$ and any initial joint distribution $\theta_0$ on $\Omega \times \Omega$ with marginals
$\mu_0$ and $\nu_0$, the process obtained by sticking the first coordinate to the second at their
first meeting time has the exact same path law as the Markov chain with initial distribution
$\mu_0$ and transition matrix $P$. -/
theorem markovChainLaw_map_stickProcess_of_isFaithfulCoupling {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {P : Matrix Ω Ω ℝ}
    {Q : Matrix (Ω × Ω) (Ω × Ω) ℝ} {θ₀ : Ω × Ω → ℝ} {μ₀ ν₀ : Ω → ℝ}
    (hP : IsStochasticMatrix P) (hQ : IsFaithfulCoupling Q P) (hθ : IsDistCoupling θ₀ μ₀ ν₀)
    (hμ₀ : IsProbDist μ₀) :
    let hQ_st : IsStochasticMatrix Q := isStochasticMatrix_of_isFaithfulCoupling hP hQ
    let ρ := TauCeti.Probability.markovChainLaw hθ.1.toPMF.toMeasure
      (Matrix.rowStochastic.toKernel hQ_st.toRowStochastic)
    ρ.map (fun ω n ↦ stickProcess (fun k w ↦ (w k).2) (fun k w ↦ (w k).1)
        (meetingTime (fun k w ↦ (w k).2) (fun k w ↦ (w k).1)) n ω) =
      TauCeti.Probability.markovChainLaw hμ₀.toPMF.toMeasure
        (Matrix.rowStochastic.toKernel hP.toRowStochastic) := by
  intro hQ_st ρ
  let κ := Matrix.rowStochastic.toKernel hP.toRowStochastic
  let η := Matrix.rowStochastic.toKernel hQ_st.toRowStochastic
  have hη : ∀ p : Ω × Ω, TauCeti.IsCoupling (η p) (κ p.1) (κ p.2) :=
    (isFaithfulCoupling_iff_kernel_isCoupling hP hQ_st).mp hQ
  have hstick_eq : (fun (ω : ℕ → Ω × Ω) (n : ℕ) ↦
      stickProcess (fun k w ↦ (w k).2) (fun k w ↦ (w k).1)
        (meetingTime (fun k w ↦ (w k).2) (fun k w ↦ (w k).1)) n ω) =
      TauCeti.Probability.spliceAtMeeting := by
    ext ω n
    rw [stickProcess_apply]
    classical
    by_cases hex : ∃ k ≤ n, (ω k).1 = (ω k).2
    · obtain ⟨k, hk, hkeq⟩ := hex
      have hmt : meetingTime (fun k w ↦ (w k).2) (fun k w ↦ (w k).1) ω ≤ (k : ℕ∞) :=
        iInf₂_le k hkeq.symm
      rw [TauCeti.Probability.spliceAtMeeting_of_exists ⟨k, hk, hkeq⟩]
      by_cases hle : (n : ℕ∞) ≤ meetingTime (fun k w ↦ (w k).2) (fun k w ↦ (w k).1) ω
      · have hle_k : (n : ℕ∞) ≤ (k : ℕ∞) := hle.trans hmt
        have hnk : n = k := Nat.le_antisymm (Nat.cast_le.mp hle_k) hk
        subst hnk
        rw [ite_eq_left hle, hkeq]
      · rw [ite_eq_right hle]
    · have hmt_gt : (n : ℕ∞) < meetingTime (fun k w ↦ (w k).2) (fun k w ↦ (w k).1) ω := by
        rw [lt_meetingTime_iff]
        intro k hk heq
        exact hex ⟨k, hk, heq.symm⟩
      rw [TauCeti.Probability.spliceAtMeeting_of_forall_ne (fun k hk h ↦ hex ⟨k, hk, h⟩),
        ite_eq_left hmt_gt.le]
  rw [hstick_eq]
  have hsplice := MeasureTheory.Measure.markovChainLaw_map_spliceAtMeeting
    hθ.1.toPMF.toMeasure hη (κ := κ)
  rw [hsplice]
  congr 1
  refine Measure.ext_iff_singleton.mpr fun x ↦ ?_
  rw [Measure.fst_apply (measurableSet_singleton x)]
  have hunion : Prod.fst ⁻¹' ({x} : Set Ω) = ⋃ y : Ω, {(x, y)} := by
    ext ⟨a, b⟩; simp [eq_comm]
  have hdisj : Pairwise (Disjoint on fun y : Ω ↦ ({(x, y)} : Set (Ω × Ω))) :=
    fun y₁ y₂ hne ↦ Set.disjoint_left.mpr fun z h1 h2 ↦
      hne (congrArg Prod.snd (h1.symm.trans h2))
  rw [hunion, measure_iUnion hdisj (fun _ ↦ measurableSet_singleton _), tsum_fintype]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), IsProbDist.toPMF_apply]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ hθ.1.nonneg (x, y)), hθ.2.1 x]

/-- Finite-state non-faithful Markov coupling counterexample: for the fair coin-flip chain
$P = \frac{1}{2}\mathbf{1}\mathbf{1}^\mathsf{T}$ on `Fin 2`, there exists a probability space
$(\Omega_0, \rho)$ and processes $(X, Y)$ forming a valid `IsMarkovCoupling` with
$\mu_0 = \nu_0 = (1/2, 1/2)$, yet sticking $Y$ to $X$ at `meetingTime X Y` yields a process $Z$
that is not a time-homogeneous Markov chain with transition matrix $P$. -/
theorem not_markov_stickProcess_nonfaithful :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 2
    let μ₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (ρ : Measure Ω₀) (_ : IsProbabilityMeasure ρ)
      (X Y : ℕ → Ω₀ → Fin 2),
      IsMarkovCoupling ρ X Y P μ₀ μ₀ ∧
      ¬ IsTimeHomogeneousMarkovChain ρ (stickProcess X Y (meetingTime X Y)) P := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 2
  let μ₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hP : IsStochasticMatrix P :=
    ⟨fun _ _ ↦ by dsimp [P]; norm_num, fun _ ↦ by norm_num [P, Fin.sum_univ_two]⟩
  have hμ₀ : IsProbDist μ₀ :=
    ⟨fun _ ↦ by dsimp [μ₀]; norm_num, by norm_num [μ₀, Fin.sum_univ_two]⟩
  have hPow (i : ℕ) : μ₀ ᵥ* P ^ i = μ₀ := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, ← Matrix.vecMul_vecMul, ih]
      ext j; fin_cases j <;> norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two, P, μ₀]
  let ρ : Measure (Fin 2 × Fin 2) := uniformOn Set.univ
  have hρ_prob : IsProbabilityMeasure ρ := isProbabilityMeasure_uniformOn (Set.finite_univ)
    ⟨(0, 0), Set.mem_univ _⟩
  let X : ℕ → Fin 2 × Fin 2 → Fin 2 := fun _ p ↦ p.1
  let Y : ℕ → Fin 2 × Fin 2 → Fin 2 := fun i p ↦
    if i = 0 then (if p.2 = 0 then p.1 else 1 - p.1) else 1 - p.1
  have hρ_atom (p : Fin 2 × Fin 2) : ρ.real {p} = 1 / 4 := by
    rw [Measure.real_def]
    have h1 : ρ {p} = ProbabilityTheory.uniformOn ((Finset.univ : Finset (Fin 2 × Fin 2)) :
        Set (Fin 2 × Fin 2)) ((({p} : Finset (Fin 2 × Fin 2)) : Set (Fin 2 × Fin 2))) := by
      simp [ρ]
    rw [h1, ProbabilityTheory.uniformOn_apply_finset, Finset.univ_inter, Finset.card_singleton,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    norm_num
  have hρ_finset (F : Finset (Fin 2 × Fin 2)) :
      ρ.real (F : Set (Fin 2 × Fin 2)) = (F.card : ℝ) * (1 / 4 : ℝ) := by
    have hmeas (p : Fin 2 × Fin 2) : MeasurableSet ({p} : Set (Fin 2 × Fin 2)) :=
      measurableSet_singleton p
    have hdisj : Set.PairwiseDisjoint (F : Set (Fin 2 × Fin 2))
        (fun p : Fin 2 × Fin 2 ↦ ({p} : Set (Fin 2 × Fin 2))) :=
      fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
    have hunion : (F : Set (Fin 2 × Fin 2)) = ⋃ p ∈ F, ({p} : Set (Fin 2 × Fin 2)) := by
      ext p; simp
    conv_lhs => rw [hunion]
    rw [measureReal_biUnion_finset hdisj (fun p _ ↦ hmeas p)]
    simp_rw [hρ_atom, Finset.sum_const, nsmul_eq_mul]
  refine ⟨Fin 2 × Fin 2, inferInstance, ρ, hρ_prob, X, Y, ?_, ?_⟩
  · refine ⟨hP, hμ₀, hμ₀, fun _ ↦ measurable_fst, fun _ ↦ measurable_of_finite _,
      fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [hPow i]
      ext j
      rw [chainDist_apply,
        show {p : Fin 2 × Fin 2 | X i p = j} =
          ((Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ X i p = j) : Set (Fin 2 × Fin 2)) by
          ext; simp,
        hρ_finset]
      have hcard : (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ X i p = j).card = 2 := by
        fin_cases j <;> decide
      rw [hcard]; simp [μ₀]; norm_num
    · rw [hPow i]
      ext j
      rw [chainDist_apply,
        show {p : Fin 2 × Fin 2 | Y i p = j} =
          ((Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ Y i p = j) : Set (Fin 2 × Fin 2)) by
          ext; simp,
        hρ_finset]
      cases i with
      | zero =>
        have hcard : (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ Y 0 p = j).card = 2 := by
          fin_cases j <;> decide
        rw [hcard]; simp [μ₀]; norm_num
      | succ i =>
        have hcard : (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ Y (i + 1) p = j).card = 2 := by
          rw [show (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ Y (i + 1) p = j) =
              Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ 1 - p.1 = j from
            Finset.filter_congr fun p _ ↦ by simp [Y]]
          fin_cases j <;> decide
        rw [hcard]; simp [μ₀]; norm_num
  · intro hMC
    let Z := stickProcess X Y (meetingTime X Y)
    have hZ_eq : ∀ p : Fin 2 × Fin 2, Z 1 p = Z 0 p := fun ⟨a, b⟩ ↦ by
      fin_cases a <;> fin_cases b
      · have hT : meetingTime X Y (0, 0) = 0 :=
          le_antisymm (iInf₂_le 0 (by simp [X, Y])) bot_le
        have h1 : Z 1 (0, 0) = X 1 (0, 0) := by
          rw [show Z 1 (0, 0) = stickProcess X Y (meetingTime X Y) 1 (0, 0) from rfl,
            stickProcess_apply, ite_eq_right (by rw [hT]; simp)]
        have h0 : Z 0 (0, 0) = Y 0 (0, 0) := by
          rw [show Z 0 (0, 0) = stickProcess X Y (meetingTime X Y) 0 (0, 0) from rfl,
            stickProcess_apply,
            ite_eq_left (show ((0 : ℕ) : ℕ∞) ≤ meetingTime X Y (0, 0) from bot_le)]
        change Z 1 (0, 0) = Z 0 (0, 0)
        rw [h1, h0]; simp [X, Y]
      · have hT : meetingTime X Y (0, 1) = ⊤ := by
          simp only [meetingTime_apply, iInf_eq_top]
          intro k hk
          cases k <;> simp [X, Y] at hk
        have h1 : Z 1 (0, 1) = Y 1 (0, 1) := by
          rw [show Z 1 (0, 1) = stickProcess X Y (meetingTime X Y) 1 (0, 1) from rfl,
            stickProcess_apply, ite_eq_left (by rw [hT]; exact le_top)]
        have h0 : Z 0 (0, 1) = Y 0 (0, 1) := by
          rw [show Z 0 (0, 1) = stickProcess X Y (meetingTime X Y) 0 (0, 1) from rfl,
            stickProcess_apply,
            ite_eq_left (show ((0 : ℕ) : ℕ∞) ≤ meetingTime X Y (0, 1) from bot_le)]
        change Z 1 (0, 1) = Z 0 (0, 1)
        rw [h1, h0]; simp [Y]
      · have hT : meetingTime X Y (1, 0) = 0 :=
          le_antisymm (iInf₂_le 0 (by simp [X, Y])) bot_le
        have h1 : Z 1 (1, 0) = X 1 (1, 0) := by
          rw [show Z 1 (1, 0) = stickProcess X Y (meetingTime X Y) 1 (1, 0) from rfl,
            stickProcess_apply, ite_eq_right (by rw [hT]; simp)]
        have h0 : Z 0 (1, 0) = Y 0 (1, 0) := by
          rw [show Z 0 (1, 0) = stickProcess X Y (meetingTime X Y) 0 (1, 0) from rfl,
            stickProcess_apply,
            ite_eq_left (show ((0 : ℕ) : ℕ∞) ≤ meetingTime X Y (1, 0) from bot_le)]
        change Z 1 (1, 0) = Z 0 (1, 0)
        rw [h1, h0]; simp [X, Y]
      · have hT : meetingTime X Y (1, 1) = ⊤ := by
          simp only [meetingTime_apply, iInf_eq_top]
          intro k hk
          cases k <;> simp [X, Y] at hk
        have h1 : Z 1 (1, 1) = Y 1 (1, 1) := by
          rw [show Z 1 (1, 1) = stickProcess X Y (meetingTime X Y) 1 (1, 1) from rfl,
            stickProcess_apply, ite_eq_left (by rw [hT]; exact le_top)]
        have h0 : Z 0 (1, 1) = Y 0 (1, 1) := by
          rw [show Z 0 (1, 1) = stickProcess X Y (meetingTime X Y) 0 (1, 1) from rfl,
            stickProcess_apply,
            ite_eq_left (show ((0 : ℕ) : ℕ∞) ≤ meetingTime X Y (1, 1) from bot_le)]
        change Z 1 (1, 1) = Z 0 (1, 1)
        rw [h1, h0]; simp [Y]
    have hcyl := hMC.cylinder_succ 0 ![0, 0]
    have hlhs_set : {p : Fin 2 × Fin 2 | ∀ k : Fin 2, Z k p = ![0, 0] k} =
        {p : Fin 2 × Fin 2 | Z 0 p = 0} := by
      ext p
      simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact ⟨fun ⟨h0, _⟩ ↦ h0, fun h0 ↦ ⟨h0, (hZ_eq p).trans h0⟩⟩
    have hrhs_set : {p : Fin 2 × Fin 2 | ∀ k : Fin 1, Z k.castSucc p = ![0, 0] k.castSucc} =
        {p : Fin 2 × Fin 2 | Z 0 p = 0} := by
      ext p
      simp [Fin.forall_fin_one]
    rw [hlhs_set, hrhs_set] at hcyl
    have hZ0 : ρ.real {p : Fin 2 × Fin 2 | Z 0 p = 0} = 1 / 2 := by
      have hz0 : {p : Fin 2 × Fin 2 | Z 0 p = 0} =
          ((Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ Y 0 p = 0) : Set (Fin 2 × Fin 2)) := by
        ext p; simp [Z, stickProcess_apply]
      rw [hz0, hρ_finset]
      have hcard : (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ Y 0 p = 0).card = 2 := by
        decide
      rw [hcard]; norm_num
    rw [hZ0] at hcyl
    simp at hcyl

end MarkovCouplingAndFaithfulness

end Papers.arxiv_2204_00784
