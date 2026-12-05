module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sinnu Susan Thomas, Jacopo Palandri, Mohsen
   Lakehal-ayat, Punarjay Chakravarty, Friedrich Wolf-Monheim, Matthew B. Blaschko, "Designing
   MacPherson Suspension Architectures using Bayesian Optimization", arXiv:2206.09022 (v1),
   https://arxiv.org/abs/2206.09022. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.GaussianProcess.RKHSBound
public import Papers.arxiv_2206_09022.VarianceReduction

/-!
# Algorithm 1 and Proposition 1 (Termination of Expected Improvement)

This module formalizes Algorithm 1 (, lines 154–173) and Proposition 1 (Section 2.3,
Equations (13)–(15), lines 229–251) of Sinnu Susan Thomas, Jacopo Palandri, Mohsen Lakehal-ayat,
Punarjay Chakravarty, Friedrich Wolf-Monheim, and Matthew B. Blaschko, *Designing MacPherson
Suspension Architectures using Bayesian Optimization* (`arXiv:2206.09022v1`):

1. **Tier-2 Expected Improvement Criterion and Monotonicity Ingredients (Equations (13)–(15))**:
   - `SatisfiesEICriterion` ($\forall \mathbf{y} \in \mathcal{Y}, \mathrm{EI}(\mathbf{y}) \le
     \varepsilon$) and supremum equivalence `satisfiesEICriterion_iff_sSup_le`.
   - Monotone decrease of Expected Improvement from the paper's proof ingredients
     (`expectedImprovementAcq_mono_step`, `antitone_expectedImprovementAcq_seq`) and the abstract
     uniform-vanishing lemma (`eventually_satisfiesEICriterion_of_tendsto_zero`).
2. **Algorithm 1 Coupled to Canonical GP Posteriors**:
   - Sequential GP posterior mean `gpStepMean` (`ProbabilityTheory.gpPosteriorMean`), predictive
     standard deviation `gpStepStd` (`ProbabilityTheory.gpPosteriorStd`), Expected Improvement
     acquisition `gpStepEI`, single-step maximizer predicate `IsAlgorithm1EIStep`, and full
     sequential trajectory predicate `IsAlgorithm1EIRun`.
   - Continuity of `gpStepMean`, `gpStepStd`, and `gpStepEI` on any topological domain, and
     existence of Algorithm 1 trajectories (`exists_algorithm1EIRun_of_isCompact`) on any nonempty
     compact design domain $\mathcal{Y}$.
3. **RKHS Posterior Error Bounds and Compact-Domain Variance Vanishing**:
   - Pointwise RKHS posterior error bounds (`abs_sub_gpPosteriorMean_le_of_posSemidef` and
     `abs_sub_gpPosteriorMean_le_of_rkhs`) bridged directly from
     `PaperLib.Statistics.GaussianProcess.RKHSBound`.
   - Vanishing of the next-query predictive standard deviation
     `tendsto_gpStepStd_next_zero_of_isCompact` along any sequence in compact $\mathcal{Y}$,
     proved from Theorem 1 (`gpPosteriorVar_le_single_site`) and total boundedness.
4. **Proposition 1 (Repaired Termination of Algorithm 1 with Expected Improvement) and Quantitative
   Optimality Guarantees**:
   - `algorithm1_ei_terminates_of_posSemidef`, `algorithm1_ei_terminates_sSup_of_posSemidef`, and
     `algorithm1_ei_terminates_of_rkhs`: for any compact design domain $\mathcal{Y}$, continuous
     strictly positive definite covariance kernel $k$, continuous prior mean $\mu_0$, objective
     $f$ with $f - \mu_0$ in the RKHS of $k$, exploration shift $\xi \le 0$ (covering both the
     unshifted $\xi = 0$ formula and the standard minimization exploration shift
     $f(\mathbf{y}^+) - \mu(\mathbf{y}) - \xi_{\mathrm{exp}}$), and tolerance $\varepsilon > 0$,
     every Algorithm 1 EI trajectory terminates in finitely many iterations with
     $\sup_{\mathbf{y} \in \mathcal{Y}} \mathrm{EI}_N(\mathbf{y}) \le \varepsilon$.
   - Quantitative suboptimality bound at termination
     (`bestObservedValue_sub_sInf_le_of_satisfiesEICriterion`, justifying lines 250–251) via Bull's
     uniform Expected Improvement inequality (`ProbabilityTheory.bullEIRatio`), and Tier-1
     convergence of Algorithm 1 on feasible generalized-inverse targets
     (`algorithm1_tier1_terminates_of_feasible`, Equations (9)–(10)).

## Main declarations

* `Papers.arxiv_2206_09022.SatisfiesEICriterion`,
  `Papers.arxiv_2206_09022.satisfiesEICriterion_iff_sSup_le`
* `Papers.arxiv_2206_09022.expectedImprovementAcq_mono_step`,
  `Papers.arxiv_2206_09022.antitone_expectedImprovementAcq_seq`
* `Papers.arxiv_2206_09022.gpPrefixSites`,
  `Papers.arxiv_2206_09022.gpStepMean`,
  `Papers.arxiv_2206_09022.gpStepStd`,
  `Papers.arxiv_2206_09022.gpStepEI`,
  `Papers.arxiv_2206_09022.IsAlgorithm1EIStep`,
  `Papers.arxiv_2206_09022.IsAlgorithm1EIRun`
* `Papers.arxiv_2206_09022.exists_algorithm1EIRun_of_isCompact`
* `Papers.arxiv_2206_09022.abs_sub_gpPosteriorMean_le_of_posSemidef`,
  `Papers.arxiv_2206_09022.abs_sub_gpPosteriorMean_le_of_rkhs`
* `Papers.arxiv_2206_09022.tendsto_gpStepStd_next_zero_of_isCompact`
* `Papers.arxiv_2206_09022.algorithm1_ei_terminates_of_posSemidef`,
  `Papers.arxiv_2206_09022.algorithm1_ei_terminates_sSup_of_posSemidef`,
  `Papers.arxiv_2206_09022.algorithm1_ei_terminates_of_rkhs`
* `Papers.arxiv_2206_09022.bestObservedValue_sub_sInf_le_of_satisfiesEICriterion`,
  `Papers.arxiv_2206_09022.algorithm1_tier1_terminates_of_feasible`

## Source correspondence

* Section 2.1, Algorithm 1 (, `main.tex`, lines 154–173):
  `gpPrefixSites`, `gpStepMean`, `gpStepStd`, `gpStepEI`, `IsAlgorithm1EIStep`,
  `IsAlgorithm1EIRun`, `exists_algorithm1EIRun_of_isCompact`.
* Section 2.3, Proposition 1 (Termination of Expected Improvement), Equations (13)–(15)
  (`main.tex`, lines 229–251):
  `SatisfiesEICriterion`, `satisfiesEICriterion_iff_sSup_le`,
  `expectedImprovementAcq_mono_step`, `antitone_expectedImprovementAcq_seq`,
  `eventually_satisfiesEICriterion_of_tendsto_zero`,
  `eventually_sSup_expectedImprovementAcq_le`,
  `algorithm1_ei_terminates_of_posSemidef`,
  `algorithm1_ei_terminates_sSup_of_posSemidef`,
  `algorithm1_ei_terminates_of_rkhs`,
  `bestObservedValue_sub_sInf_le_of_satisfiesEICriterion`,
  `algorithm1_tier1_terminates_of_feasible`.
-/

public section

namespace Papers.arxiv_2206_09022

open Filter Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped BigOperators InnerProductSpace Matrix MatrixOrder NNReal Topology

/-! ### 1. Tier-2 EI Criterion and Monotonicity Ingredients (Section 2.3, Eqs. (13)–(15)) -/

section PropositionOneIngredients

variable {T : Type*}

/-- Tier-2 Expected Improvement termination criterion (`main.tex`, Section 2.3, Proposition 1,
Equation (13), line 234):
$\max_{\mathbf{y} \in \mathcal{Y}} \mathrm{EI}(\mathbf{y}) \le \varepsilon$, expressed uniformly
over all $\mathbf{y} \in \mathcal{Y}$. -/
def SatisfiesEICriterion (fBest ξ : ℝ) (μ σ : T → ℝ) (Y : Set T) (ε : ℝ) : Prop :=
  ∀ y ∈ Y, expectedImprovementAcq fBest ξ μ σ y ≤ ε

/-- Unfolding equivalence for `SatisfiesEICriterion`. -/
@[simp, grind =]
theorem satisfiesEICriterion_iff {fBest ξ : ℝ} {μ σ : T → ℝ} {Y : Set T} {ε : ℝ} :
    SatisfiesEICriterion fBest ξ μ σ Y ε ↔
      ∀ y ∈ Y, expectedImprovementAcq fBest ξ μ σ y ≤ ε := by rfl

/-- Equivalence between `SatisfiesEICriterion` and the supremum bound
$\sup_{\mathbf{y} \in \mathcal{Y}} \mathrm{EI}(\mathbf{y}) \le \varepsilon$ on any nonempty design
domain $\mathcal{Y}$ where $\mathrm{EI}$ is bounded above (`main.tex`, Equation (13), line 234). -/
theorem satisfiesEICriterion_iff_sSup_le {fBest ξ : ℝ} {μ σ : T → ℝ} {Y : Set T}
    (hY : Y.Nonempty) (hbdd : BddAbove (expectedImprovementAcq fBest ξ μ σ '' Y)) (ε : ℝ) :
    SatisfiesEICriterion fBest ξ μ σ Y ε ↔
      sSup (expectedImprovementAcq fBest ξ μ σ '' Y) ≤ ε := by
  rw [satisfiesEICriterion_iff, csSup_le_iff hbdd (hY.image _)]
  simp

/-- **Monotone Decrease of Expected Improvement from the Proof Ingredients of Proposition 1**
(`main.tex`, Section 2.3, Equations (14)–(15), lines 239–248): if the improvement surplus
$-\mu(\mathbf{y}) + f(\mathbf{y}^+) + \xi$ (Equation (15)) and the predictive standard deviation
$\sigma(\mathbf{y}) \ge 0$ (Theorem 1) both decrease from step $n$ to step $n + 1$, then
$\mathrm{EI}_{n+1}(\mathbf{y}) \le \mathrm{EI}_n(\mathbf{y})$. -/
theorem expectedImprovementAcq_mono_step {fBest₁ fBest₂ ξ : ℝ} {μ₁ μ₂ σ₁ σ₂ : T → ℝ} {y : T}
    (hsurplus : -μ₂ y + fBest₂ + ξ ≤ -μ₁ y + fBest₁ + ξ)
    (hσ₂_nn : 0 ≤ σ₂ y) (hσ_le : σ₂ y ≤ σ₁ y) :
    expectedImprovementAcq fBest₂ ξ μ₂ σ₂ y ≤ expectedImprovementAcq fBest₁ ξ μ₁ σ₁ y := by
  have hshift₁ : expectedImprovement (fBest₁ + ξ) (μ₁ y) (σ₁ y) =
      expectedImprovement (-μ₁ y + fBest₁ + ξ) 0 (σ₁ y) := by
    have h := expectedImprovement_affine (fBest₁ + ξ) (μ₁ y) (σ₁ y) zero_le_one (-μ₁ y)
    simp only [one_mul] at h
    have harg : fBest₁ + ξ + -μ₁ y = -μ₁ y + fBest₁ + ξ := by ring
    have hzero : μ₁ y + -μ₁ y = 0 := by ring
    rw [harg, hzero] at h
    exact h.symm
  have hshift₂ : expectedImprovement (fBest₂ + ξ) (μ₂ y) (σ₂ y) =
      expectedImprovement (-μ₂ y + fBest₂ + ξ) 0 (σ₂ y) := by
    have h := expectedImprovement_affine (fBest₂ + ξ) (μ₂ y) (σ₂ y) zero_le_one (-μ₂ y)
    simp only [one_mul] at h
    have harg : fBest₂ + ξ + -μ₂ y = -μ₂ y + fBest₂ + ξ := by ring
    have hzero : μ₂ y + -μ₂ y = 0 := by ring
    rw [harg, hzero] at h
    exact h.symm
  rw [expectedImprovementAcq_def, expectedImprovementAcq_def, hshift₁, hshift₂]
  have h1 : expectedImprovement (-μ₂ y + fBest₂ + ξ) 0 (σ₂ y) ≤
      expectedImprovement (-μ₁ y + fBest₁ + ξ) 0 (σ₂ y) :=
    expectedImprovement_mono_yTarget 0 (σ₂ y) hsurplus
  have h2 : expectedImprovement (-μ₁ y + fBest₁ + ξ) 0 (σ₂ y) ≤
      expectedImprovement (-μ₁ y + fBest₁ + ξ) 0 (σ₁ y) :=
    monotoneOn_expectedImprovement_stdDev (-μ₁ y + fBest₁ + ξ) 0
      (Set.mem_Ici.mpr hσ₂_nn) (Set.mem_Ici.mpr (hσ₂_nn.trans hσ_le)) hσ_le
  exact h1.trans h2

/-- Pointwise antitonicity of the Expected Improvement sequence
$n \mapsto \mathrm{EI}_n(\mathbf{y})$ along iterations when the improvement surplus
$n \mapsto -\mu_n(\mathbf{y}) + f(\mathbf{y}_n^+) + \xi$ and predictive standard deviation
$n \mapsto \sigma_n(\mathbf{y}) \ge 0$ are antitone. -/
theorem antitone_expectedImprovementAcq_seq {fBest : ℕ → ℝ} {ξ : ℝ} {μ σ : ℕ → T → ℝ} {y : T}
    (hsurplus : Antitone fun n ↦ -μ n y + fBest n + ξ)
    (hσ_nn : ∀ n, 0 ≤ σ n y) (hσ_anti : Antitone fun n ↦ σ n y) :
    Antitone fun n ↦ expectedImprovementAcq (fBest n) ξ (μ n) (σ n) y :=
  fun _ n hmn ↦
    expectedImprovementAcq_mono_step (hsurplus hmn) (hσ_nn n) (hσ_anti hmn)

/-- Abstract uniform-vanishing termination criterion for Expected Improvement: if the uniform
improvement surplus and uniform predictive standard deviation on $\mathcal{Y}$ converge to $0$,
then `SatisfiesEICriterion` holds for all sufficiently large $n$. -/
theorem eventually_satisfiesEICriterion_of_tendsto_zero
    {fBest : ℕ → ℝ} {ξ : ℝ} {μ σ : ℕ → T → ℝ} {Y : Set T} {a b : ℕ → ℝ}
    (hsurplus : ∀ n, ∀ y ∈ Y, max (-μ n y + fBest n + ξ) 0 ≤ a n)
    (hσ_nn : ∀ n, ∀ y ∈ Y, 0 ≤ σ n y)
    (hσ_le : ∀ n, ∀ y ∈ Y, σ n y ≤ b n)
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, SatisfiesEICriterion (fBest n) ξ (μ n) (σ n) Y ε := by
  have hcomb : Tendsto (fun n ↦ a n + b n / √(2 * Real.pi)) atTop (𝓝 0) := by
    simpa using ha.add (hb.div_const √(2 * Real.pi))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hcomb.eventually (gt_mem_nhds hε))
  refine ⟨N, fun n hn y hy ↦ ?_⟩
  have h1 := expectedImprovementAcq_le_max_add_div_sqrt_two_pi
    (fBest n) ξ (μ n) (σ n) y (hσ_nn n y hy)
  have h2 := hsurplus n y hy
  have h3 : σ n y / √(2 * Real.pi) ≤ b n / √(2 * Real.pi) :=
    div_le_div_of_nonneg_right (hσ_le n y hy) (Real.sqrt_nonneg _)
  have h4 := (hN n hn).le
  linarith

/-- Supremum form of `eventually_satisfiesEICriterion_of_tendsto_zero`. -/
theorem eventually_sSup_expectedImprovementAcq_le
    {fBest : ℕ → ℝ} {ξ : ℝ} {μ σ : ℕ → T → ℝ} {Y : Set T} (hY : Y.Nonempty) {a b : ℕ → ℝ}
    (hsurplus : ∀ n, ∀ y ∈ Y, max (-μ n y + fBest n + ξ) 0 ≤ a n)
    (hσ_nn : ∀ n, ∀ y ∈ Y, 0 ≤ σ n y)
    (hσ_le : ∀ n, ∀ y ∈ Y, σ n y ≤ b n)
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      sSup (expectedImprovementAcq (fBest n) ξ (μ n) (σ n) '' Y) ≤ ε := by
  obtain ⟨N, hN⟩ := eventually_satisfiesEICriterion_of_tendsto_zero
    hsurplus hσ_nn hσ_le ha hb hε
  refine ⟨N, fun n hn ↦ ?_⟩
  refine csSup_le (hY.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hN n hn y hy

end PropositionOneIngredients

/-! ### 2. Algorithm 1 Coupled to Canonical GP Posteriors -/

section AlgorithmOneGP

variable {T : Type*}

/-- Prefix of the first $n + 1$ design points $(\mathbf{y}_0, \dots, \mathbf{y}_n)$ evaluated in
Algorithm 1 (, `main.tex`, lines 158–170). -/
def gpPrefixSites (ySeq : ℕ → T) (n : ℕ) : Fin (n + 1) → T :=
  fun i ↦ ySeq i

/-- Pointwise evaluation of `gpPrefixSites`. -/
@[simp, grind =]
theorem gpPrefixSites_apply (ySeq : ℕ → T) (n : ℕ) (i : Fin (n + 1)) :
    gpPrefixSites ySeq n i = ySeq i := by rfl

/-- Step-$n$ noiseless GP posterior mean $\hat{f}_n(\mathbf{y})$ given dataset
$\mathbb{D}_{n+1} = \{(\mathbf{y}_i, f(\mathbf{y}_i))\}_{i=0}^{n}$ (`main.tex`, Algorithm 1,
line 167), defined directly via `ProbabilityTheory.gpPosteriorMean`. -/
noncomputable def gpStepMean (f μ₀ : T → ℝ) (k : T → T → ℝ) (ySeq : ℕ → T) (n : ℕ) (y : T) : ℝ :=
  gpPosteriorMean μ₀ k (gpPrefixSites ySeq n) 0 (fun i ↦ f (ySeq i)) y

/-- Unfolding equation for `gpStepMean`. -/
theorem gpStepMean_def (f μ₀ : T → ℝ) (k : T → T → ℝ) (ySeq : ℕ → T) (n : ℕ) (y : T) :
    gpStepMean f μ₀ k ySeq n y =
      gpPosteriorMean μ₀ k (gpPrefixSites ySeq n) 0 (fun i ↦ f (ySeq i)) y := by rfl

/-- Step-$n$ noiseless GP posterior standard deviation $\sigma_n(\mathbf{y})$ given dataset
$\mathbb{D}_{n+1}$ (`main.tex`, Algorithm 1, line 167), defined directly via
`ProbabilityTheory.gpPosteriorStd`. -/
noncomputable def gpStepStd (k : T → T → ℝ) (ySeq : ℕ → T) (n : ℕ) (y : T) : ℝ :=
  gpPosteriorStd k (gpPrefixSites ySeq n) 0 y

/-- Unfolding equation for `gpStepStd`. -/
theorem gpStepStd_def (k : T → T → ℝ) (ySeq : ℕ → T) (n : ℕ) (y : T) :
    gpStepStd k ySeq n y = gpPosteriorStd k (gpPrefixSites ySeq n) 0 y := by rfl

/-- Step-$n$ Expected Improvement acquisition function $\mathrm{EI}_n(\mathbf{y})$ in Algorithm 1
(`main.tex`, Equation (5) and Algorithm 1, line 168). -/
noncomputable def gpStepEI (f μ₀ : T → ℝ) (k : T → T → ℝ) (ξ : ℝ) (ySeq : ℕ → T) (n : ℕ)
    (y : T) : ℝ :=
  expectedImprovementAcq (bestObservedValue f ySeq n) ξ
    (gpStepMean f μ₀ k ySeq n) (gpStepStd k ySeq n) y

/-- Unfolding equation for `gpStepEI`. -/
theorem gpStepEI_def (f μ₀ : T → ℝ) (k : T → T → ℝ) (ξ : ℝ) (ySeq : ℕ → T) (n : ℕ) (y : T) :
    gpStepEI f μ₀ k ξ ySeq n y =
      expectedImprovementAcq (bestObservedValue f ySeq n) ξ
        (gpStepMean f μ₀ k ySeq n) (gpStepStd k ySeq n) y := by rfl

/-- Single iteration of Algorithm 1 (, `main.tex`, lines 166–171) using Expected
Improvement: $\mathbf{y}_{n+1} \in \arg\max_{\mathbf{y} \in \mathcal{Y}} \mathrm{EI}_n(\mathbf{y})$.
-/
def IsAlgorithm1EIStep (f μ₀ : T → ℝ) (k : T → T → ℝ) (ξ : ℝ) (Y : Set T)
    (ySeq : ℕ → T) (n : ℕ) : Prop :=
  IsAcquisitionMaximizer (gpStepEI f μ₀ k ξ ySeq n) Y (ySeq (n + 1))

/-- Pointwise characterization of `IsAlgorithm1EIStep`. -/
@[simp, grind =]
theorem isAlgorithm1EIStep_iff {f μ₀ : T → ℝ} {k : T → T → ℝ} {ξ : ℝ} {Y : Set T}
    {ySeq : ℕ → T} {n : ℕ} :
    IsAlgorithm1EIStep f μ₀ k ξ Y ySeq n ↔
      ySeq (n + 1) ∈ Y ∧ ∀ y ∈ Y, gpStepEI f μ₀ k ξ ySeq n y ≤
        gpStepEI f μ₀ k ξ ySeq n (ySeq (n + 1)) := by
  simp [IsAlgorithm1EIStep]

/-- Full sequential trajectory of Algorithm 1 (, `main.tex`, lines 154–173) with
Expected Improvement acquisition: all queried sites lie in $\mathcal{Y}$, the initial design
$\{\mathbf{y}_0, \dots, \mathbf{y}_{n_{\mathrm{init}}}\}$ consists of distinct points, and every
subsequent query $\mathbf{y}_{n+1}$ ($n \ge n_{\mathrm{init}}$) maximizes the posterior Expected
Improvement $\mathrm{EI}_n$ over $\mathcal{Y}$. -/
def IsAlgorithm1EIRun (f μ₀ : T → ℝ) (k : T → T → ℝ) (ξ : ℝ) (Y : Set T)
    (nInit : ℕ) (ySeq : ℕ → T) : Prop :=
  (∀ m, ySeq m ∈ Y) ∧
    Function.Injective (gpPrefixSites ySeq nInit) ∧
    ∀ n ≥ nInit, IsAlgorithm1EIStep f μ₀ k ξ Y ySeq n

/-- Unfolding equation for `IsAlgorithm1EIRun`. -/
theorem isAlgorithm1EIRun_def (f μ₀ : T → ℝ) (k : T → T → ℝ) (ξ : ℝ) (Y : Set T)
    (nInit : ℕ) (ySeq : ℕ → T) :
    IsAlgorithm1EIRun f μ₀ k ξ Y nInit ySeq =
      ((∀ m, ySeq m ∈ Y) ∧
        Function.Injective (gpPrefixSites ySeq nInit) ∧
        ∀ n ≥ nInit, IsAlgorithm1EIStep f μ₀ k ξ Y ySeq n) := by rfl

private lemma continuousOn_sum_real [TopologicalSpace T] {ι : Type*} (s : Finset ι)
    {g : ι → T → ℝ} {Y : Set T} (hg : ∀ i ∈ s, ContinuousOn (g i) Y) :
    ContinuousOn (fun y ↦ ∑ i ∈ s, g i y) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr fun y _ ↦ Finset.sum_insert ha

private lemma continuousOn_gpPosteriorMean_top [TopologicalSpace T] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {μ₀ : T → ℝ} {k : T → T → ℝ} {xs : ι → T} {Y : Set T}
    (σ : ℝ) (obs : ι → ℝ) (hμ₀ : ContinuousOn μ₀ Y)
    (hk : ∀ i : ι, ContinuousOn (fun y ↦ k (xs i) y) Y) :
    ContinuousOn (gpPosteriorMean μ₀ k xs σ obs) Y := by
  have heq : gpPosteriorMean μ₀ k xs σ obs =
      fun y ↦ μ₀ y + ∑ i : ι, k (xs i) y *
        ((nuggetMatrix (gpGramMatrix k xs) (σ ^ 2))⁻¹ *ᵥ (obs - fun j ↦ μ₀ (xs j))) i := by
    ext y
    simp [gpPosteriorMean_apply, dotProduct]
  rw [heq]
  exact hμ₀.add (continuousOn_sum_real Finset.univ fun i _ ↦ (hk i).mul continuousOn_const)

private lemma continuousOn_gpPosteriorStd_top [TopologicalSpace T] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {k : T → T → ℝ} {xs : ι → T} {Y : Set T}
    (σ : ℝ) (hdiag : ContinuousOn (fun y ↦ k y y) Y)
    (hk : ∀ i : ι, ContinuousOn (fun y ↦ k (xs i) y) Y) :
    ContinuousOn (gpPosteriorStd k xs σ) Y := by
  have heq : gpPosteriorStd k xs σ =
      fun y ↦ √(k y y - ∑ i : ι, k (xs i) y *
        ∑ j : ι, (nuggetMatrix (gpGramMatrix k xs) (σ ^ 2))⁻¹ i j * k (xs j) y) := by
    ext y
    simp [gpPosteriorStd_apply, gpPosteriorVar_apply, gpPosteriorCov_apply,
      dotProduct, Matrix.mulVec]
  rw [heq]
  refine ContinuousOn.sqrt (hdiag.sub (continuousOn_sum_real Finset.univ fun i _ ↦ ?_))
  exact (hk i).mul (continuousOn_sum_real Finset.univ fun j _ ↦ continuousOn_const.mul (hk j))

private lemma continuousOn_gpKernel_sections [TopologicalSpace T] {k : T → T → ℝ} {Y : Set T}
    (hk : ContinuousOn (Function.uncurry k) (Y ×ˢ Y)) :
    ContinuousOn (fun y ↦ k y y) Y ∧ ∀ z ∈ Y, ContinuousOn (fun y ↦ k z y) Y := by
  refine ⟨?_, fun z hz ↦ ?_⟩
  · have hpair : ContinuousOn (fun y : T ↦ (y, y)) Y := continuousOn_id.prodMk continuousOn_id
    exact hk.comp hpair fun y hy ↦ ⟨hy, hy⟩
  · have hpair : ContinuousOn (fun y : T ↦ (z, y)) Y := continuousOn_const.prodMk continuousOn_id
    exact hk.comp hpair fun y hy ↦ ⟨hz, hy⟩

/-- Continuity of the step-$n$ Expected Improvement acquisition function `gpStepEI` on $Y$. -/
theorem continuousOn_gpStepEI [TopologicalSpace T] (f : T → ℝ) {μ₀ : T → ℝ} {k : T → T → ℝ}
    (ξ : ℝ) {Y : Set T} {ySeq : ℕ → T} (hy : ∀ m, ySeq m ∈ Y)
    (hμ₀ : ContinuousOn μ₀ Y) (hk : ContinuousOn (Function.uncurry k) (Y ×ˢ Y)) (n : ℕ) :
    ContinuousOn (gpStepEI f μ₀ k ξ ySeq n) Y := by
  obtain ⟨hdiag, hsec⟩ := continuousOn_gpKernel_sections hk
  have hmean : ContinuousOn (gpStepMean f μ₀ k ySeq n) Y :=
    continuousOn_gpPosteriorMean_top 0 _ hμ₀ fun i ↦ hsec (ySeq i) (hy i)
  have hstd : ContinuousOn (gpStepStd k ySeq n) Y :=
    continuousOn_gpPosteriorStd_top 0 hdiag fun i ↦ hsec (ySeq i) (hy i)
  exact continuousOn_expectedImprovementAcq _ ξ hmean hstd fun y _ ↦ gpPosteriorStd_nonneg _ _ _ y

private noncomputable def buildAlgorithm1Prefix [TopologicalSpace T]
    (f : T → ℝ) {μ₀ : T → ℝ} {k : T → T → ℝ} (ξ : ℝ) {Y : Set T}
    (hY_comp : IsCompact Y) (hY_ne : Y.Nonempty)
    (hμ₀ : ContinuousOn μ₀ Y) (hk : ContinuousOn (Function.uncurry k) (Y ×ˢ Y))
    {nInit : ℕ} (yInit : Fin (nInit + 1) → T) (hyInit : ∀ i, yInit i ∈ Y) :
    (d : ℕ) → { p : Fin (nInit + d + 1) → T // ∀ i, p i ∈ Y }
  | 0 => ⟨yInit, hyInit⟩
  | d + 1 =>
    let prev := buildAlgorithm1Prefix f ξ hY_comp hY_ne hμ₀ hk yInit hyInit d
    let fBest := (Finset.univ : Finset (Fin (nInit + d + 1))).inf' Finset.univ_nonempty
      fun i ↦ f (prev.1 i)
    let α : T → ℝ := expectedImprovementAcq fBest ξ
      (gpPosteriorMean μ₀ k prev.1 0 (fun i ↦ f (prev.1 i)))
      (gpPosteriorStd k prev.1 0)
    have hα : ContinuousOn α Y := by
      obtain ⟨hdiag, hsec⟩ := continuousOn_gpKernel_sections hk
      exact continuousOn_expectedImprovementAcq fBest ξ
        (continuousOn_gpPosteriorMean_top 0 _ hμ₀ fun i ↦ hsec (prev.1 i) (prev.2 i))
        (continuousOn_gpPosteriorStd_top 0 hdiag fun i ↦ hsec (prev.1 i) (prev.2 i))
        fun y _ ↦ gpPosteriorStd_nonneg _ _ _ y
    let hmax := hY_comp.exists_isMaxOn hY_ne hα
    let yNext := hmax.choose
    have hyNext : yNext ∈ Y := hmax.choose_spec.1
    ⟨Fin.snoc (α := fun _ ↦ T) prev.1 yNext, fun i ↦ by
      induction i using Fin.lastCases with
      | last => simpa using hyNext
      | cast j => simpa using prev.2 j⟩

private lemma buildAlgorithm1Prefix_mono [TopologicalSpace T]
    (f : T → ℝ) {μ₀ : T → ℝ} {k : T → T → ℝ} (ξ : ℝ) {Y : Set T}
    (hY_comp : IsCompact Y) (hY_ne : Y.Nonempty)
    (hμ₀ : ContinuousOn μ₀ Y) (hk : ContinuousOn (Function.uncurry k) (Y ×ˢ Y))
    {nInit : ℕ} (yInit : Fin (nInit + 1) → T) (hyInit : ∀ i, yInit i ∈ Y)
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (m : ℕ) (hm : m < nInit + d₁ + 1) :
    (buildAlgorithm1Prefix f ξ hY_comp hY_ne hμ₀ hk yInit hyInit d₂).1 ⟨m, by omega⟩ =
      (buildAlgorithm1Prefix f ξ hY_comp hY_ne hμ₀ hk yInit hyInit d₁).1 ⟨m, hm⟩ := by
  induction d₂ with
  | zero =>
    have h0 : d₁ = 0 := by omega
    subst h0
    rfl
  | succ d₂ ih =>
    rcases eq_or_lt_of_le hd with rfl | hlt
    · rfl
    · have hle : d₁ ≤ d₂ := by omega
      have hm' : m < nInit + d₂ + 1 := by omega
      have hsnoc : (buildAlgorithm1Prefix f ξ hY_comp hY_ne hμ₀ hk yInit hyInit (d₂ + 1)).1
          ⟨m, by omega⟩ =
          (buildAlgorithm1Prefix f ξ hY_comp hY_ne hμ₀ hk yInit hyInit d₂).1 ⟨m, hm'⟩ := by
        change Fin.snoc (α := fun _ ↦ T)
          (buildAlgorithm1Prefix f ξ hY_comp hY_ne hμ₀ hk yInit hyInit d₂).1 _
          (Fin.castSucc ⟨m, hm'⟩) = _
        rw [Fin.snoc_castSucc]
      rw [hsnoc, ih hle]

/-- **Existence of Algorithm 1 Expected Improvement Trajectories on Compact Domains**
(`main.tex`, Algorithm 1, , lines 154–173): on any nonempty compact design domain
$\mathcal{Y}$ with continuous prior mean $\mu_0$ and continuous covariance kernel $k$, any distinct
initial design `yInit : Fin (nInit + 1) → T` in $\mathcal{Y}$ extends to a complete Algorithm 1
Expected Improvement trajectory `IsAlgorithm1EIRun f μ₀ k ξ Y nInit ySeq`. -/
theorem exists_algorithm1EIRun_of_isCompact [TopologicalSpace T]
    (f : T → ℝ) {μ₀ : T → ℝ} {k : T → T → ℝ} (ξ : ℝ) {Y : Set T}
    (hY_comp : IsCompact Y) (hY_ne : Y.Nonempty)
    (hμ₀ : ContinuousOn μ₀ Y) (hk : ContinuousOn (Function.uncurry k) (Y ×ˢ Y))
    {nInit : ℕ} (yInit : Fin (nInit + 1) → T) (hyInit : ∀ i, yInit i ∈ Y)
    (hinj : Function.Injective yInit) :
    ∃ ySeq : ℕ → T,
      (∀ i : Fin (nInit + 1), ySeq i = yInit i) ∧
      IsAlgorithm1EIRun f μ₀ k ξ Y nInit ySeq := by
  let ySeq : ℕ → T := fun m ↦
    (buildAlgorithm1Prefix f ξ hY_comp hY_ne hμ₀ hk yInit hyInit m).1 ⟨m, by omega⟩
  have hprefix : ∀ d : ℕ, ∀ i : Fin (nInit + d + 1),
      ySeq i = (buildAlgorithm1Prefix f ξ hY_comp hY_ne hμ₀ hk yInit hyInit d).1 i := by
    intro d i
    rcases le_or_gt (i : ℕ) d with hle | hgt
    · exact (buildAlgorithm1Prefix_mono f ξ hY_comp hY_ne hμ₀ hk yInit hyInit hle i
        (by omega)).symm
    · exact buildAlgorithm1Prefix_mono f ξ hY_comp hY_ne hμ₀ hk yInit hyInit hgt.le i i.2
  have hinit : ∀ i : Fin (nInit + 1), ySeq i = yInit i := by
    intro i
    simpa [buildAlgorithm1Prefix] using hprefix 0 i
  refine ⟨ySeq, hinit, ?_, ?_, ?_⟩
  · intro m
    exact (buildAlgorithm1Prefix f ξ hY_comp hY_ne hμ₀ hk yInit hyInit m).2 ⟨m, by omega⟩
  · intro i j hij
    apply hinj
    simpa [gpPrefixSites_apply, hinit] using hij
  · intro n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hp_eq : gpPrefixSites ySeq (nInit + d) =
        (buildAlgorithm1Prefix f ξ hY_comp hY_ne hμ₀ hk yInit hyInit d).1 := by
      ext i
      exact hprefix d i
    have hnext : ySeq (nInit + d + 1) =
        (buildAlgorithm1Prefix f ξ hY_comp hY_ne hμ₀ hk yInit hyInit (d + 1)).1
          (Fin.last (nInit + d + 1)) := by
      simpa using hprefix (d + 1) (Fin.last (nInit + d + 1))
    rw [isAlgorithm1EIStep_iff]
    let prev := buildAlgorithm1Prefix f ξ hY_comp hY_ne hμ₀ hk yInit hyInit d
    let fBest := (Finset.univ : Finset (Fin (nInit + d + 1))).inf' Finset.univ_nonempty
      fun i ↦ f (prev.1 i)
    let α : T → ℝ := expectedImprovementAcq fBest ξ
      (gpPosteriorMean μ₀ k prev.1 0 (fun i ↦ f (prev.1 i)))
      (gpPosteriorStd k prev.1 0)
    have hα : ContinuousOn α Y := by
      obtain ⟨hdiag, hsec⟩ := continuousOn_gpKernel_sections hk
      exact continuousOn_expectedImprovementAcq fBest ξ
        (continuousOn_gpPosteriorMean_top 0 _ hμ₀ fun i ↦ hsec (prev.1 i) (prev.2 i))
        (continuousOn_gpPosteriorStd_top 0 hdiag fun i ↦ hsec (prev.1 i) (prev.2 i))
        fun y _ ↦ gpPosteriorStd_nonneg _ _ _ y
    have hspec := (hY_comp.exists_isMaxOn hY_ne hα).choose_spec
    have hyNext_eq : ySeq (nInit + d + 1) = (hY_comp.exists_isMaxOn hY_ne hα).choose := by
      rw [hnext]
      change Fin.snoc (α := fun _ ↦ T) prev.1 (hY_comp.exists_isMaxOn hY_ne hα).choose
        (Fin.last (nInit + d + 1)) = _
      exact Fin.snoc_last _ _
    have hEI_eq : gpStepEI f μ₀ k ξ ySeq (nInit + d) = α := by
      ext y
      have hbest : bestObservedValue f ySeq (nInit + d) = fBest := by
        rw [bestObservedValue_def]
        congr 1
        ext i
        exact congrArg f (hprefix d i)
      have hmean : gpStepMean f μ₀ k ySeq (nInit + d) =
          gpPosteriorMean μ₀ k prev.1 0 (fun i ↦ f (prev.1 i)) := by
        ext z
        rw [gpStepMean_def, hp_eq]
        congr 1
        ext i
        exact congrArg f (hprefix d i)
      have hstd : gpStepStd k ySeq (nInit + d) = gpPosteriorStd k prev.1 0 := by
        ext z
        rw [gpStepStd_def, hp_eq]
      rw [gpStepEI_def, hbest, hmean, hstd]
    refine ⟨hyNext_eq.symm ▸ hspec.1, fun y hy ↦ ?_⟩
    rw [hEI_eq, hyNext_eq]
    exact hspec.2 hy

end AlgorithmOneGP

/-! ### 3. RKHS Posterior Error Bounds and Compact-Domain Variance Vanishing -/

section RKHSAndVarianceVanishing

variable {T : Type*}

/-- **Pointwise RKHS Error Bound for `ProbabilityTheory.gpPosteriorMean`** via Aronszajn's
positive-semidefinite condition on $f - \mu_0$: whenever `(gpGramMatrix k yObs).PosDef` and
`((M ^ 2) • TauCeti.positiveDefiniteKernelOperator k - RKHS.outerKernel ℝ (f - μ₀)).PosSemidef`,
$$|f(y) - \hat{f}_n(y)| \le M \cdot \sigma_n(y).$$ -/
theorem abs_sub_gpPosteriorMean_le_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {k : T → T → ℝ} (hk_symm : ∀ a b, k a b = k b a) {f μ₀ : T → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hpsd : ((M ^ 2) • TauCeti.positiveDefiniteKernelOperator k -
      RKHS.outerKernel ℝ (fun y ↦ f y - μ₀ y)).PosSemidef)
    {yObs : n → T} (hK : (gpGramMatrix k yObs).PosDef) (y : T) :
    |f y - gpPosteriorMean μ₀ k yObs 0 (fun i ↦ f (yObs i)) y| ≤
      M * gpPosteriorStd k yObs 0 y := by
  have hK' : (Matrix.of fun i j : n ↦ k (yObs i) (yObs j)).PosDef := by
    rwa [← gpGramMatrix_def]
  have hbd := abs_sub_simpleKrigingMean_le_of_posSemidef hM hpsd yObs hK' zero_lt_one y
  dsimp only at hbd
  rw [div_one, one_mul] at hbd
  have hky : (fun i : n ↦ k y (yObs i)) = gpCrossCov k yObs y := by
    ext i
    rw [gpCrossCov_apply]
    exact hk_symm y (yObs i)
  have hmean : f y - gpPosteriorMean μ₀ k yObs 0 (fun i ↦ f (yObs i)) y =
      (f y - μ₀ y) - simpleKrigingMean (Matrix.of fun i j : n ↦ k (yObs i) (yObs j))
        (fun i : n ↦ k y (yObs i)) ((fun z ↦ f z - μ₀ z) ∘ yObs) 0 := by
    rw [gpPosteriorMean_apply, sq, zero_mul, nuggetMatrix_zero, simpleKrigingMean_def,
      zero_smul, sub_zero, zero_add, hky, ← gpGramMatrix_def]
    have hsymm : (gpGramMatrix k yObs)⁻¹ᵀ = (gpGramMatrix k yObs)⁻¹ :=
      (isSymm_gpGramMatrix hk_symm yObs).inv.eq
    have hdot : ((fun z ↦ f z - μ₀ z) ∘ yObs) ⬝ᵥ
        ((gpGramMatrix k yObs)⁻¹ *ᵥ gpCrossCov k yObs y) =
        gpCrossCov k yObs y ⬝ᵥ ((gpGramMatrix k yObs)⁻¹ *ᵥ ((fun i ↦ f (yObs i)) -
          fun i ↦ μ₀ (yObs i))) := by
      have hsub : ((fun z ↦ f z - μ₀ z) ∘ yObs) = (fun i ↦ f (yObs i)) - fun i ↦ μ₀ (yObs i) := rfl
      rw [hsub, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm]
    rw [hdot]
    ring
  have hstd : gpPosteriorStd k yObs 0 y =
      √(k y y - (fun i : n ↦ k y (yObs i)) ⬝ᵥ
        ((Matrix.of fun i j : n ↦ k (yObs i) (yObs j))⁻¹ *ᵥ fun i : n ↦ k y (yObs i))) := by
    rw [gpPosteriorStd_apply, gpPosteriorVar_apply, gpPosteriorCov_apply, sq, zero_mul,
      nuggetMatrix_zero, hky, ← gpGramMatrix_def]
  rw [hmean, hstd]
  exact hbd

/-- **Pointwise RKHS Error Bound for `ProbabilityTheory.gpPosteriorMean`** for an element `h : H`
of a complete real scalar RKHS `[RKHS ℝ H T ℝ]` with reproducing kernel `k`. -/
theorem abs_sub_gpPosteriorMean_le_of_rkhs {H n : Type*} [Fintype n] [DecidableEq n]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H T ℝ]
    {k : T → T → ℝ} (hk_symm : ∀ a b, k a b = k b a)
    (hker : ∀ x y : T, RKHS.kernel H x y 1 = k x y)
    {f μ₀ : T → ℝ} (h : H) (hf : ∀ y, f y - μ₀ y = h y)
    {yObs : n → T} (hK : (gpGramMatrix k yObs).PosDef) (y : T) :
    |f y - gpPosteriorMean μ₀ k yObs 0 (fun i ↦ f (yObs i)) y| ≤
      ‖h‖ * gpPosteriorStd k yObs 0 y := by
  have hfun : (fun y ↦ f y - μ₀ y) = fun y ↦ h y := funext hf
  exact abs_sub_gpPosteriorMean_le_of_posSemidef hk_symm (norm_nonneg h)
    (hfun ▸ posSemidef_sub_outerKernel_of_rkhs hker h) hK y

/-- **Compact-Domain Vanishing of Next-Query Predictive Standard Deviation**: along any sequence
`ySeq : ℕ → T` in a compact metric design domain $\mathcal{Y}$ with continuous covariance kernel
$k$ having positive diagonal on $\mathcal{Y}$ and positive definite prefix Gram matrices from
$n_{\mathrm{init}}$ onwards,
$$\lim_{n \to \infty} \sigma_n(\mathbf{y}_{n+1}) = 0.$$ -/
theorem tendsto_gpStepStd_next_zero_of_isCompact [PseudoMetricSpace T]
    {k : T → T → ℝ} (hk : IsCovarianceKernel k)
    {Y : Set T} (hY_comp : IsCompact Y)
    (hk_cont : ContinuousOn (Function.uncurry k) (Y ×ˢ Y))
    (hk_diag : ∀ y ∈ Y, 0 < k y y)
    {nInit : ℕ} {ySeq : ℕ → T} (hy : ∀ m, ySeq m ∈ Y)
    (hK : ∀ n ≥ nInit, (gpGramMatrix k (gpPrefixSites ySeq n)).PosDef) :
    Tendsto (fun n ↦ gpStepStd k ySeq n (ySeq (n + 1))) atTop (𝓝 0) := by
  have hvar_tendsto :
      Tendsto (fun n ↦ gpPosteriorVar k (gpPrefixSites ySeq n) 0 (ySeq (n + 1))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let h : T × T → ℝ := fun p ↦ k p.2 p.2 - (k p.1 p.2) ^ 2 / k p.1 p.1
    have hh_cont : ContinuousOn h (Y ×ˢ Y) := by
      have h1 : ContinuousOn (fun p : T × T ↦ k p.2 p.2) (Y ×ˢ Y) :=
        hk_cont.comp (continuousOn_snd.prodMk continuousOn_snd) fun p hp ↦ ⟨hp.2, hp.2⟩
      have h2 : ContinuousOn (fun p : T × T ↦ (k p.1 p.2) ^ 2) (Y ×ˢ Y) := hk_cont.pow 2
      have h3 : ContinuousOn (fun p : T × T ↦ k p.1 p.1) (Y ×ˢ Y) :=
        hk_cont.comp (continuousOn_fst.prodMk continuousOn_fst) fun p hp ↦ ⟨hp.1, hp.1⟩
      exact h1.sub (h2.div h3 fun p hp ↦ (hk_diag p.1 hp.1).ne')
    have hunif := (hY_comp.prod hY_comp).uniformContinuousOn_of_continuous hh_cont
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuousOn_iff.mp hunif ε hε
    obtain ⟨C, hC_fin, hC_cov⟩ :=
      Metric.totallyBounded_iff.mp hY_comp.totallyBounded (δ / 2) (half_pos hδ)
    classical
    let N : ℕ := max nInit (hC_fin.toFinset.sup fun c ↦
      if hex : ∃ m, ySeq m ∈ Metric.ball c (δ / 2) then Nat.find hex else 0)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_init : nInit ≤ n := (le_max_left _ _).trans hn
    have hK' : (nuggetMatrix (gpGramMatrix k (gpPrefixSites ySeq n)) ((0 : ℝ) ^ 2)).PosDef := by
      simpa [nuggetMatrix_zero] using hK n hn_init
    have hnn : 0 ≤ gpPosteriorVar k (gpPrefixSites ySeq n) 0 (ySeq (n + 1)) :=
      gpPosteriorVar_nonneg_of_posDef hk hK' (ySeq (n + 1))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    have hmem_cov : ySeq (n + 1) ∈ ⋃ c ∈ C, Metric.ball c (δ / 2) := hC_cov (hy (n + 1))
    simp only [Set.mem_iUnion, exists_prop] at hmem_cov
    obtain ⟨c, hcC, hyn1_ball⟩ := hmem_cov
    have hex : ∃ m, ySeq m ∈ Metric.ball c (δ / 2) := ⟨n + 1, hyn1_ball⟩
    let m₀ : ℕ := Nat.find hex
    have hm₀_ball : ySeq m₀ ∈ Metric.ball c (δ / 2) := Nat.find_spec hex
    have hm₀_le_sup : m₀ ≤ hC_fin.toFinset.sup (fun c' ↦
        if hex' : ∃ m, ySeq m ∈ Metric.ball c' (δ / 2) then Nat.find hex' else 0) := by
      have hmem_fin : c ∈ hC_fin.toFinset := hC_fin.mem_toFinset.mpr hcC
      have hle := Finset.le_sup (f := fun c' ↦
        if hex' : ∃ m, ySeq m ∈ Metric.ball c' (δ / 2) then Nat.find hex' else 0) hmem_fin
      split_ifs at hle
      exact hle
    have hm₀_lt : m₀ < n + 1 := Nat.lt_succ_of_le (hm₀_le_sup.trans ((le_max_right _ _).trans hn))
    have hdist : dist (ySeq m₀) (ySeq (n + 1)) < δ := by
      calc
        dist (ySeq m₀) (ySeq (n + 1)) ≤ dist (ySeq m₀) c + dist c (ySeq (n + 1)) :=
          dist_triangle _ _ _
        _ = dist (ySeq m₀) c + dist (ySeq (n + 1)) c := by rw [dist_comm c]
        _ < δ / 2 + δ / 2 := add_lt_add (Metric.mem_ball.mp hm₀_ball) (Metric.mem_ball.mp hyn1_ball)
        _ = δ := add_halves δ
    have hdist_prod : dist (ySeq m₀, ySeq (n + 1)) (ySeq (n + 1), ySeq (n + 1)) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hdist
    have hdiag_zero : h (ySeq (n + 1), ySeq (n + 1)) = 0 := by
      dsimp only [h]
      rw [sq, mul_div_cancel_right₀ _ (hk_diag (ySeq (n + 1)) (hy (n + 1))).ne', sub_self]
    have hh_lt : h (ySeq m₀, ySeq (n + 1)) < ε := by
      have habs := hδ_spec (ySeq m₀, ySeq (n + 1)) ⟨hy m₀, hy (n + 1)⟩
        (ySeq (n + 1), ySeq (n + 1)) ⟨hy (n + 1), hy (n + 1)⟩ hdist_prod
      rw [Real.dist_eq, hdiag_zero, sub_zero] at habs
      exact (le_abs_self _).trans_lt habs
    have hle_single := gpPosteriorVar_le_single_site hk.symm (hK n hn_init)
      ⟨m₀, hm₀_lt⟩ (ySeq (n + 1))
    exact hle_single.trans_lt hh_lt
  have hsqrt : Tendsto (fun n ↦ √(gpPosteriorVar k (gpPrefixSites ySeq n) 0 (ySeq (n + 1))))
      atTop (𝓝 0) := by
    have hc := (Real.continuous_sqrt.tendsto 0).comp hvar_tendsto
    rw [Real.sqrt_zero] at hc
    exact hc
  exact hsqrt.congr fun n ↦ by rw [gpStepStd_def, gpPosteriorStd_apply]

end RKHSAndVarianceVanishing

/-! ### 4. Proposition 1 (Termination of Algorithm 1 with EI) and Optimality Guarantees -/

section PropositionOneAlgorithmOne

variable {T : Type*}

private lemma gpStepEI_at_observed_eq_zero {f μ₀ : T → ℝ} {k : T → T → ℝ} {ξ : ℝ} (hξ : ξ ≤ 0)
    {ySeq : ℕ → T} {n : ℕ} (hK : (gpGramMatrix k (gpPrefixSites ySeq n)).PosDef)
    (i : Fin (n + 1)) :
    gpStepEI f μ₀ k ξ ySeq n (ySeq i) = 0 := by
  have hmean : gpStepMean f μ₀ k ySeq n (ySeq i) = f (ySeq i) := by
    simpa [gpStepMean_def, gpPrefixSites_apply] using
      gpPosteriorMean_eval_of_posDef μ₀ hK (fun j ↦ f (ySeq j)) i
  have hstd : gpStepStd k ySeq n (ySeq i) = 0 := by
    rw [gpStepStd_def, gpPosteriorStd_apply]
    have hvar : gpPosteriorVar k (gpPrefixSites ySeq n) 0 (ySeq i) = 0 := by
      simpa [gpPrefixSites_apply] using gpPosteriorVar_eval_of_posDef hK i
    rw [hvar, Real.sqrt_zero]
  rw [gpStepEI_def, expectedImprovementAcq_of_nonpos _ _ _ _ _ hstd.le, hmean]
  have hle : bestObservedValue f ySeq n ≤ f (ySeq i) := bestObservedValue_le_apply f ySeq n i
  exact max_eq_right (by linarith)

/-- **Proposition 1 (Repaired Termination of Expected Improvement for Algorithm 1)**
(`main.tex`, Section 2.3, Proposition 1, Equations (13)–(15), lines 229–248):
on any nonempty compact metric design domain $\mathcal{Y} \subseteq T$ with continuous strictly
positive definite covariance kernel $k$, continuous prior mean $\mu_0$, objective $f$ with
$f - \mu_0$ lying in the RKHS of $k$ (expressed via Aronszajn's positive-semidefinite condition
with norm bound $M \ge 0$), and exploration shift $\xi \le 0$ (covering both the unshifted
$\xi = 0$ Expected Improvement of Equation (5), line 139, and the standard minimization shift
$f(\mathbf{y}^+) - \mu(\mathbf{y}) - \xi_{\mathrm{exp}}$), **every** Algorithm 1 trajectory
`IsAlgorithm1EIRun f μ₀ k ξ Y nInit ySeq` terminates in finitely many iterations for every
fixed tolerance $\varepsilon > 0$:
$$\exists N \ge n_{\mathrm{init}}, \quad \forall \mathbf{y} \in \mathcal{Y}, \quad
  \mathrm{EI}_N(\mathbf{y}) \le \varepsilon.$$ -/
theorem algorithm1_ei_terminates_of_posSemidef [PseudoMetricSpace T]
    {f μ₀ : T → ℝ} {k : T → T → ℝ} (hk : IsCovarianceKernel k)
    (hk_strict : Matrix.IsStrictlyPosDef k)
    {Y : Set T} (hY_comp : IsCompact Y) (hY_ne : Y.Nonempty)
    (hμ₀ : ContinuousOn μ₀ Y) (hk_cont : ContinuousOn (Function.uncurry k) (Y ×ˢ Y))
    {M : ℝ} (hM : 0 ≤ M)
    (hpsd : ((M ^ 2) • TauCeti.positiveDefiniteKernelOperator k -
      RKHS.outerKernel ℝ (fun y ↦ f y - μ₀ y)).PosSemidef)
    {ξ : ℝ} (hξ : ξ ≤ 0) {nInit : ℕ} {ySeq : ℕ → T}
    (hrun : IsAlgorithm1EIRun f μ₀ k ξ Y nInit ySeq)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N ≥ nInit,
      (gpGramMatrix k (gpPrefixSites ySeq N)).PosDef ∧
      SatisfiesEICriterion (bestObservedValue f ySeq N) ξ
        (gpStepMean f μ₀ k ySeq N) (gpStepStd k ySeq N) Y ε := by
  rcases hrun with ⟨hy, hinit_inj, hsteps⟩
  by_contra hno
  push Not at hno
  have hdiag_pos : ∀ y ∈ Y, 0 < k y y := fun y _ ↦ by
    have hpd : (gpGramMatrix k (fun _ : Fin 1 ↦ y)).PosDef :=
      posDef_gpGramMatrix_of_isStrictlyPosDef hk_strict (fun a b _ ↦ Subsingleton.elim a b)
    simpa [gpGramMatrix_apply] using hpd.diag_pos (i := (0 : Fin 1))
  have hinj_all : ∀ n ≥ nInit, Function.Injective (gpPrefixSites ySeq n) := by
    intro n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction d with
    | zero => simpa using hinit_inj
    | succ d ih =>
      have hprev_inj : Function.Injective (gpPrefixSites ySeq (nInit + d)) := ih (by omega)
      have hK_prev : (gpGramMatrix k (gpPrefixSites ySeq (nInit + d))).PosDef :=
        posDef_gpGramMatrix_of_isStrictlyPosDef hk_strict hprev_inj
      have hnot_sat : ¬ SatisfiesEICriterion (bestObservedValue f ySeq (nInit + d)) ξ
          (gpStepMean f μ₀ k ySeq (nInit + d)) (gpStepStd k ySeq (nInit + d)) Y ε :=
        hno (nInit + d) (by omega) hK_prev
      rw [satisfiesEICriterion_iff] at hnot_sat
      push Not at hnot_sat
      obtain ⟨z, hzY, hz_gt⟩ := hnot_sat
      have hstep := (isAlgorithm1EIStep_iff.mp (hsteps (nInit + d) (by omega))).2 z hzY
      have hnext_pos : 0 < gpStepEI f μ₀ k ξ ySeq (nInit + d) (ySeq (nInit + d + 1)) :=
        hε.trans (hz_gt.trans_le hstep)
      have hnew_ne : ∀ i : Fin (nInit + d + 1), ySeq (nInit + d + 1) ≠ ySeq i := by
        intro i heq
        have hzero := gpStepEI_at_observed_eq_zero (f := f) (μ₀ := μ₀) hξ hK_prev i
        rw [heq, hzero] at hnext_pos
        exact lt_irrefl 0 hnext_pos
      intro a b hab
      induction a using Fin.lastCases with
      | last =>
        induction b using Fin.lastCases with
        | last => rfl
        | cast j =>
          exact False.elim (hnew_ne j hab)
      | cast i =>
        induction b using Fin.lastCases with
        | last =>
          exact False.elim (hnew_ne i hab.symm)
        | cast j =>
          exact congrArg Fin.castSucc (hprev_inj hab)
  have hK_all : ∀ n ≥ nInit, (gpGramMatrix k (gpPrefixSites ySeq n)).PosDef :=
    fun n hn ↦ posDef_gpGramMatrix_of_isStrictlyPosDef hk_strict (hinj_all n hn)
  have hstd_tendsto : Tendsto (fun n ↦ gpStepStd k ySeq n (ySeq (n + 1))) atTop (𝓝 0) :=
    tendsto_gpStepStd_next_zero_of_isCompact hk hY_comp hk_cont hdiag_pos hy hK_all
  have hlow_cont : ContinuousOn (fun y ↦ μ₀ y - M * √(k y y)) Y := by
    have hdiag_cont := (continuousOn_gpKernel_sections hk_cont).1
    exact hμ₀.sub (continuousOn_const.mul hdiag_cont.sqrt)
  obtain ⟨yLow, _, hyLow_min⟩ := hY_comp.exists_isMinOn hY_ne hlow_cont
  have hf_bdd : ∀ y ∈ Y, μ₀ yLow - M * √(k yLow yLow) ≤ f y := fun y hyY ↦ by
    have habs := abs_le_mul_sqrt_diag_of_posSemidef hM hpsd y
    have hle1 : μ₀ y - M * √(k y y) ≤ f y := by linarith [(abs_le.mp habs).1]
    exact (hyLow_min hyY).trans hle1
  have hbest_bdd : BddBelow (Set.range (bestObservedValue f ySeq)) := by
    refine ⟨μ₀ yLow - M * √(k yLow yLow), ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [← apply_bestObservedPoint f ySeq n]
    exact hf_bdd _ (bestObservedPoint_mem f hy n)
  have hbest_tendsto : Tendsto (bestObservedValue f ySeq) atTop
      (𝓝 (⨅ n, bestObservedValue f ySeq n)) :=
    tendsto_atTop_ciInf (antitone_bestObservedValue f ySeq) hbest_bdd
  have hinc_tendsto :
      Tendsto (fun n ↦ bestObservedValue f ySeq n - bestObservedValue f ySeq (n + 1))
        atTop (𝓝 0) := by
    have hshift : Tendsto (fun n ↦ bestObservedValue f ySeq (n + 1)) atTop
        (𝓝 (⨅ n, bestObservedValue f ySeq n)) :=
      hbest_tendsto.comp (tendsto_add_atTop_nat 1)
    simpa using hbest_tendsto.sub hshift
  have hrhs_tendsto :
      Tendsto (fun n ↦ (bestObservedValue f ySeq n - bestObservedValue f ySeq (n + 1)) +
        (M + 1 / √(2 * Real.pi)) * gpStepStd k ySeq n (ySeq (n + 1))) atTop (𝓝 0) := by
    simpa using hinc_tendsto.add (hstd_tendsto.const_mul (M + 1 / √(2 * Real.pi)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hrhs_tendsto.eventually (gt_mem_nhds hε))
  let N := max nInit N₀
  have hN_init : nInit ≤ N := le_max_left _ _
  have hN_N₀ : N₀ ≤ N := le_max_right _ _
  have hKN : (gpGramMatrix k (gpPrefixSites ySeq N)).PosDef := hK_all N hN_init
  have hnot_sat : ¬ SatisfiesEICriterion (bestObservedValue f ySeq N) ξ
      (gpStepMean f μ₀ k ySeq N) (gpStepStd k ySeq N) Y ε := hno N hN_init hKN
  apply hnot_sat
  intro y hyY
  have hmax := (isAlgorithm1EIStep_iff.mp (hsteps N hN_init)).2 y hyY
  have hupper := expectedImprovementAcq_le_max_add_div_sqrt_two_pi
    (bestObservedValue f ySeq N) ξ (gpStepMean f μ₀ k ySeq N) (gpStepStd k ySeq N)
    (ySeq (N + 1)) (gpPosteriorStd_nonneg _ _ _ _)
  have hrkhs := abs_sub_gpPosteriorMean_le_of_posSemidef hk.symm hM hpsd hKN (ySeq (N + 1))
  have hdiff_le : bestObservedValue f ySeq N - f (ySeq (N + 1)) ≤
      bestObservedValue f ySeq N - bestObservedValue f ySeq (N + 1) := by
    rw [bestObservedValue_succ]
    linarith [min_le_right (bestObservedValue f ySeq N) (f (ySeq (N + 1)))]
  have hinc_nn : 0 ≤ bestObservedValue f ySeq N - bestObservedValue f ySeq (N + 1) :=
    sub_nonneg.mpr (bestObservedValue_succ_le f ySeq N)
  have hstd_nn : 0 ≤ gpStepStd k ySeq N (ySeq (N + 1)) := gpPosteriorStd_nonneg _ _ _ _
  have hsurplus_le :
      max (-gpStepMean f μ₀ k ySeq N (ySeq (N + 1)) + bestObservedValue f ySeq N + ξ) 0 ≤
        (bestObservedValue f ySeq N - bestObservedValue f ySeq (N + 1)) +
          M * gpStepStd k ySeq N (ySeq (N + 1)) := by
    refine max_le ?_ (by positivity)
    have herr : f (ySeq (N + 1)) - gpStepMean f μ₀ k ySeq N (ySeq (N + 1)) ≤
        M * gpStepStd k ySeq N (ySeq (N + 1)) := (abs_le.mp hrkhs).2
    linarith
  have hdiv_eq : gpStepStd k ySeq N (ySeq (N + 1)) / √(2 * Real.pi) =
      1 / √(2 * Real.pi) * gpStepStd k ySeq N (ySeq (N + 1)) := by ring
  have hlt := hN₀ N hN_N₀
  have hbound : gpStepEI f μ₀ k ξ ySeq N (ySeq (N + 1)) ≤ ε := by
    rw [gpStepEI_def]
    linarith
  exact hmax.trans hbound

/-- Supremum form of `algorithm1_ei_terminates_of_posSemidef` (`main.tex`, Equation (13),
line 234): $\sup_{\mathbf{y} \in \mathcal{Y}} \mathrm{EI}_N(\mathbf{y}) \le \varepsilon$. -/
theorem algorithm1_ei_terminates_sSup_of_posSemidef [PseudoMetricSpace T]
    {f μ₀ : T → ℝ} {k : T → T → ℝ} (hk : IsCovarianceKernel k)
    (hk_strict : Matrix.IsStrictlyPosDef k)
    {Y : Set T} (hY_comp : IsCompact Y) (hY_ne : Y.Nonempty)
    (hμ₀ : ContinuousOn μ₀ Y) (hk_cont : ContinuousOn (Function.uncurry k) (Y ×ˢ Y))
    {M : ℝ} (hM : 0 ≤ M)
    (hpsd : ((M ^ 2) • TauCeti.positiveDefiniteKernelOperator k -
      RKHS.outerKernel ℝ (fun y ↦ f y - μ₀ y)).PosSemidef)
    {ξ : ℝ} (hξ : ξ ≤ 0) {nInit : ℕ} {ySeq : ℕ → T}
    (hrun : IsAlgorithm1EIRun f μ₀ k ξ Y nInit ySeq)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N ≥ nInit,
      (gpGramMatrix k (gpPrefixSites ySeq N)).PosDef ∧
      sSup (gpStepEI f μ₀ k ξ ySeq N '' Y) ≤ ε := by
  obtain ⟨N, hN, hKN, hsat⟩ := algorithm1_ei_terminates_of_posSemidef hk hk_strict
    hY_comp hY_ne hμ₀ hk_cont hM hpsd hξ hrun hε
  refine ⟨N, hN, hKN, csSup_le (hY_ne.image _) ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hsat y hy

/-- RKHS-typeclass form of **Proposition 1** (`algorithm1_ei_terminates_of_posSemidef`): for any
element `h : H` of a complete real scalar RKHS `[RKHS ℝ H T ℝ]` with reproducing kernel `k`
such that `f - μ₀ = h`, every Algorithm 1 Expected Improvement trajectory with $\xi \le 0$
terminates in finitely many iterations for every $\varepsilon > 0$. -/
theorem algorithm1_ei_terminates_of_rkhs [PseudoMetricSpace T] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H T ℝ]
    {k : T → T → ℝ} (hk : IsCovarianceKernel k) (hk_strict : Matrix.IsStrictlyPosDef k)
    (hker : ∀ x y : T, RKHS.kernel H x y 1 = k x y)
    {Y : Set T} (hY_comp : IsCompact Y) (hY_ne : Y.Nonempty)
    {f μ₀ : T → ℝ} (h : H) (hf : ∀ y, f y - μ₀ y = h y)
    (hμ₀ : ContinuousOn μ₀ Y) (hk_cont : ContinuousOn (Function.uncurry k) (Y ×ˢ Y))
    {ξ : ℝ} (hξ : ξ ≤ 0) {nInit : ℕ} {ySeq : ℕ → T}
    (hrun : IsAlgorithm1EIRun f μ₀ k ξ Y nInit ySeq)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N ≥ nInit,
      (gpGramMatrix k (gpPrefixSites ySeq N)).PosDef ∧
      SatisfiesEICriterion (bestObservedValue f ySeq N) ξ
        (gpStepMean f μ₀ k ySeq N) (gpStepStd k ySeq N) Y ε := by
  have hfun : (fun y ↦ f y - μ₀ y) = fun y ↦ h y := funext hf
  exact algorithm1_ei_terminates_of_posSemidef hk hk_strict hY_comp hY_ne hμ₀ hk_cont
    (norm_nonneg h) (hfun ▸ posSemidef_sub_outerKernel_of_rkhs hker h) hξ hrun hε

/-- **Quantitative Optimality Guarantee at Tier-2 Termination** (`main.tex`, Section 2.3,
lines 250–251, via Bull 2011 Lemma 8 / `ProbabilityTheory.bullEIRatio`): when unshifted ($\xi = 0$)
Expected Improvement terminates at iteration $N$ with $\max_{\mathbf{y} \in \mathcal{Y}}
\mathrm{EI}_N(\mathbf{y}) \le \varepsilon$, the incumbent best objective value satisfies
$$f(\mathbf{y}_N^+) - \inf_{\mathbf{y} \in \mathcal{Y}} f(\mathbf{y}) \le
  \mathrm{bullEIRatio}(M) \cdot \varepsilon.$$ -/
theorem bestObservedValue_sub_sInf_le_of_satisfiesEICriterion
    {f μ₀ : T → ℝ} {k : T → T → ℝ} (hk_symm : ∀ a b, k a b = k b a)
    {Y : Set T} (hY_ne : Y.Nonempty)
    {M : ℝ} (hM : 0 ≤ M)
    (hpsd : ((M ^ 2) • TauCeti.positiveDefiniteKernelOperator k -
      RKHS.outerKernel ℝ (fun y ↦ f y - μ₀ y)).PosSemidef)
    {ySeq : ℕ → T} {N : ℕ} (hKN : (gpGramMatrix k (gpPrefixSites ySeq N)).PosDef)
    {ε : ℝ} (hsat : SatisfiesEICriterion (bestObservedValue f ySeq N) 0
      (gpStepMean f μ₀ k ySeq N) (gpStepStd k ySeq N) Y ε) :
    bestObservedValue f ySeq N - sInf (f '' Y) ≤ bullEIRatio M * ε := by
  have hpt : ∀ y ∈ Y, bestObservedValue f ySeq N - bullEIRatio M * ε ≤ f y := by
    intro y hyY
    have hrkhs := abs_sub_gpPosteriorMean_le_of_posSemidef hk_symm hM hpsd hKN y
    have hbull := max_sub_le_bullEIRatio_mul_expectedImprovement
      (yTarget := bestObservedValue f ySeq N) (f_z := f y)
      (m := gpStepMean f μ₀ k ySeq N y) (s := gpStepStd k ySeq N y)
      (gpPosteriorStd_nonneg _ _ _ _) hM hrkhs
    have hEI_le : expectedImprovement (bestObservedValue f ySeq N)
        (gpStepMean f μ₀ k ySeq N y) (gpStepStd k ySeq N y) ≤ ε := by
      simpa [expectedImprovementAcq_def, add_zero] using hsat y hyY
    have hmul : bullEIRatio M * expectedImprovement (bestObservedValue f ySeq N)
        (gpStepMean f μ₀ k ySeq N y) (gpStepStd k ySeq N y) ≤ bullEIRatio M * ε :=
      mul_le_mul_of_nonneg_left hEI_le (bullEIRatio_pos M).le
    have hmax := (le_max_left (bestObservedValue f ySeq N - f y) 0).trans (hbull.trans hmul)
    linarith
  have hle_inf : bestObservedValue f ySeq N - bullEIRatio M * ε ≤ sInf (f '' Y) := by
    refine le_csInf (hY_ne.image f) ?_
    rintro _ ⟨y, hyY, rfl⟩
    exact hpt y hyY
  linarith

/-- **Tier-1 Residual Termination of Algorithm 1 for Feasible Generalized-Inverse Targets**
(`main.tex`, Section 2.3, Equations (9)–(10), lines 202–210, via Bull 2011 Theorem 2): for any
feasible generalized-inverse target `IsFeasibleTarget g Y x` whose squared-residual objective
$f(\mathbf{y}) = \|g(\mathbf{y}) - \mathbf{x}\|^2$ satisfies $f - \mu_0 \in \mathcal{H}_k$, every
unshifted ($\xi = 0$) Algorithm 1 trajectory terminates under the Tier-1 residual criterion
$\|g(\mathbf{y}_N^+) - \mathbf{x}\|^2 < \varepsilon$ for every $\varepsilon > 0$. -/
theorem algorithm1_tier1_terminates_of_feasible [PseudoMetricSpace T]
    {X_space : Type*} [SeminormedAddCommGroup X_space]
    {g : T → X_space} {Y : Set T} {x : X_space}
    (hY_comp : IsCompact Y) (hfeas : IsFeasibleTarget g Y x)
    {μ₀ : T → ℝ} {k : T → T → ℝ} (hk : IsCovarianceKernel k)
    (hk_strict : Matrix.IsStrictlyPosDef k)
    (hμ₀ : ContinuousOn μ₀ Y) (hk_cont : ContinuousOn (Function.uncurry k) (Y ×ˢ Y))
    {M : ℝ} (hM : 0 ≤ M)
    (hpsd : ((M ^ 2) • TauCeti.positiveDefiniteKernelOperator k -
      RKHS.outerKernel ℝ (fun y ↦ inverseResidualObjective g x y - μ₀ y)).PosSemidef)
    {nInit : ℕ} {ySeq : ℕ → T}
    (hrun : IsAlgorithm1EIRun (inverseResidualObjective g x) μ₀ k 0 Y nInit ySeq)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N ≥ nInit,
      SatisfiesResidualCriterion g x ε
        (bestObservedPoint (inverseResidualObjective g x) ySeq N) := by
  rw [isFeasibleTarget_def] at hfeas
  have hB_pos : 0 < bullEIRatio M := bullEIRatio_pos M
  let ε' : ℝ := ε / (2 * bullEIRatio M)
  have hε' : 0 < ε' := by positivity
  obtain ⟨N, hN, hKN, hsat⟩ := algorithm1_ei_terminates_of_posSemidef hk hk_strict
    hY_comp hfeas.1 hμ₀ hk_cont hM hpsd le_rfl hrun hε'
  have hgap := bestObservedValue_sub_sInf_le_of_satisfiesEICriterion hk.symm hfeas.1 hM hpsd
    hKN hsat
  rw [hfeas.2, sub_zero] at hgap
  refine ⟨N, hN, ?_⟩
  rw [satisfiesResidualCriterion_iff, ← inverseResidualObjective_def,
    apply_bestObservedPoint (inverseResidualObjective g x) ySeq N]
  have hmul : bullEIRatio M * ε' = ε / 2 := by
    dsimp only [ε']
    field_simp [hB_pos.ne']
  linarith

end PropositionOneAlgorithmOne

end Papers.arxiv_2206_09022
