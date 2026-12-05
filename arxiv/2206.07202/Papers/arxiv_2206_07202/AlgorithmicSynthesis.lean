module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Ruzayqat, Neil K. Chada, Ajay Jasra,
   "Unbiased Estimation Using Underdamped Langevin Dynamics", arXiv:2206.07202,
   https://arxiv.org/abs/2206.07202, DOI: https://doi.org/10.1137/22m1503385. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07202.CoupledIncrementKernels
public import Papers.arxiv_2206_07202.ComplexityRegimes
public import Papers.arxiv_2206_07202.BenchmarkModels

/-!
# End-to-End Algorithm 1 Synthesis, Complexity Scaling, and Target Estimators (`arXiv:2206.07202`)

Connects Algorithm 1 constructed from the actual coupled underdamped
Langevin Markov kernels (`uldRegUnitKernel`, `uldCoupledKernel`, `uldCrossInitKernel`,
`uldFourCoupledKernel`, `uldSingleLevelChainLaw`, `uldFourChainLaw`, and `multilevelMeasure`)
directly to Proposition 3.1, Remark 3.1, the $\mathcal{O}(1 + \varepsilon_{\mathrm{tol}}^{-2})$
cost–MSE and high-probability finite-cost complexity regimes (Sections 3.3 and 4.4), the position
Gibbs marginalization identity (Section 2.2), and the Bayesian logistic regression, quartic
double-well, and 3D periodic Ginzburg–Landau models (Sections 4.1–4.3) of Ruzayqat, Chada, and
Jasra, *Unbiased Estimation Using Underdamped Langevin Dynamics* (`arXiv:2206.07202`,
`ub_under_damped_06_10.tex`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_07202.uldBaseChainLaw`,
  `Papers.arxiv_2206_07202.uldLevelChainLaw`,
  `Papers.arxiv_2206_07202.uldMultilevelMeasure`,
  `Papers.arxiv_2206_07202.uldMultilevelIIDMeasure`:
  canonical base, cross-level four-chain, single-replicate, and $M$-replicate Algorithm 1 laws.
* `Papers.arxiv_2206_07202.alg1_uld_timeAvg_unbiased_finite_variance`,
  `Papers.arxiv_2206_07202.alg1_uld_unbiased_finite_variance`:
  end-to-end unbiasedness and finite variance for Algorithm 1 initialized at `(u₀, u₁)`.
* `Papers.arxiv_2206_07202.alg1_uld_mse_and_expected_cost_le`,
  `Papers.arxiv_2206_07202.alg1_uld_singleTerm_mse_and_expected_cost_le`,
  `Papers.arxiv_2206_07202.alg1_uld_high_prob_finite_cost_and_variance`:
  end-to-end $\mathcal{O}(1 + \varepsilon_{\mathrm{tol}}^{-2})$ MSE–cost and high-probability
  finite-cost guarantees.
* `Papers.arxiv_2206_07202.alg1_uld_positionObservable_unbiased`,
  `Papers.arxiv_2206_07202.alg1_uld_blr_positionObservable_unbiased`,
  `Papers.arxiv_2206_07202.alg1_uld_doubleWell_odd_unbiased`,
  `Papers.arxiv_2206_07202.alg1_uld_glLattice_odd_unbiased`:
  position-marginal unbiasedness specializations and benchmark target instantiations.

## Source correspondence

* `ub_under_damped_06_10.tex:486-513` (Section 2.4.4, Algorithm 1 `\label{alg:final}`): Section 1.
* `ub_under_damped_06_10.tex:606-635, 763-802` (Proposition 3.1 `\label{prop:main_prop}`,
  Remark 3.1 `\label{rem:1}`, Sections 3.3 and 4.4): Section 2.
* `ub_under_damped_06_10.tex:297-298, 683-762` (Section 2.2 position marginal identity and
  Sections 4.1–4.3 BLR, Double-Well, and Ginzburg–Landau models): Section 3.

## Formalization notes

* Discrepancy 2 (`ub_under_damped_06_10.tex:525, 587`): Algorithm 1 uses deterministic
  initialization `(u₀, u₁)`, so literal all-pairs `AssumptionA5` (`fourTupleBall`) is impossible
  for non-Dirac targets; all end-to-end theorems below use the repaired cross-level
  `AssumptionA5Cross`.
* Discrepancy 3 (`ub_under_damped_06_10.tex:489-496`): Algorithm 1 allows arbitrary distinct
  initial points `(u₀, uTilde₀)` and `(u₀F, uTilde₀F), (u₀C, uTilde₀C)`, whereas Sections
  2.4.2–2.4.3 (`L371, L454`) require $\check{\nu}_s$ to couple $(\nu_s, \nu_s)$ so the lag
  identity $\mathbb{E}[\varphi(\tilde{U}_{1,s})] = \mathbb{E}[\varphi(U_{0,s})]$ holds;
  deterministic initialization here uses equal Dirac pairs at $l_*$ and matching fine/coarse
  Dirac pairs at $l > l_*$.
-/

public section

namespace Papers.arxiv_2206_07202

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

/-- Local `MeasurableSpace` instance on `PhaseSpace ι` keeping `synthInstance` size small. -/
local instance instMeasurableSpacePhaseSpaceAlg {ι : Type*} :
    MeasurableSpace (PhaseSpace ι) :=
  Prod.instMeasurableSpace

/-! ### 1. Algorithm 1 Canonical ULD Laws and Probability Measures -/

section AlgorithmicLaws

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Base-level coupled ULD path law `PStar` for Algorithm 1 initialized symmetrically at
`(u₀, u₀)`. -/
noncomputable def uldBaseChainLaw (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable b) (κ σ : ℝ) (σSeq : ℕ → ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (lStar : ℕ) (u₀ : PhaseSpace ι) : Measure (ℕ → PhaseSpace ι × PhaseSpace ι) :=
  uldSingleLevelChainLaw b hb κ σ σSeq hα0 hα1 lStar ((Measure.dirac u₀).prod (Measure.dirac u₀))

lemma uldBaseChainLaw_def (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : Measurable b)
    (κ σ : ℝ) (σSeq : ℕ → ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (lStar : ℕ)
    (u₀ : PhaseSpace ι) :
    uldBaseChainLaw b hb κ σ σSeq hα0 hα1 lStar u₀ =
      uldSingleLevelChainLaw b hb κ σ σSeq hα0 hα1 lStar
        ((Measure.dirac u₀).prod (Measure.dirac u₀)) := by rfl

instance instIsProbabilityMeasureUldBaseChainLaw
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : Measurable b) (κ σ : ℝ) (σSeq : ℕ → ℝ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (lStar : ℕ) (u₀ : PhaseSpace ι) :
    IsProbabilityMeasure (uldBaseChainLaw b hb κ σ σSeq hα0 hα1 lStar u₀) := by
  rw [uldBaseChainLaw_def]; infer_instance

/-- Cross-level four-chain ULD path law `PLevel l` for Algorithm 1 initialized symmetrically at
`(u₁, u₁)` on the fine level and `(if l - 1 = lStar then u₀ else u₁)` on the coarse level. -/
noncomputable def uldLevelChainLaw (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable b) (κ σ : ℝ) (σSeq : ℕ → ℝ) (α : ℝ) (lStar : ℕ) (u₀ u₁ : PhaseSpace ι)
    (l : ℕ) : Measure (ℕ → FourPhaseSpace ι) :=
  let uC : PhaseSpace ι := if l - 1 = lStar then u₀ else u₁
  uldFourChainLaw b hb κ σ σSeq α l
    (((Measure.dirac u₁).prod (Measure.dirac u₁)).prod
      ((Measure.dirac uC).prod (Measure.dirac uC)))

lemma uldLevelChainLaw_def (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : Measurable b)
    (κ σ : ℝ) (σSeq : ℕ → ℝ) (α : ℝ) (lStar : ℕ) (u₀ u₁ : PhaseSpace ι) (l : ℕ) :
    uldLevelChainLaw b hb κ σ σSeq α lStar u₀ u₁ l =
      let uC : PhaseSpace ι := if l - 1 = lStar then u₀ else u₁
      uldFourChainLaw b hb κ σ σSeq α l
        (((Measure.dirac u₁).prod (Measure.dirac u₁)).prod
          ((Measure.dirac uC).prod (Measure.dirac uC))) := by rfl

instance instIsProbabilityMeasureUldLevelChainLaw
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : Measurable b) (κ σ : ℝ) (σSeq : ℕ → ℝ)
    (α : ℝ) (lStar : ℕ) (u₀ u₁ : PhaseSpace ι) (l : ℕ) :
    IsProbabilityMeasure (uldLevelChainLaw b hb κ σ σSeq α lStar u₀ u₁ l) := by
  rw [uldLevelChainLaw_def]; infer_instance

/-- Single-replicate Algorithm 1 multilevel probability law pairing `levelPMFMeasure p` with
`uldBaseChainLaw` and `uldLevelChainLaw`. -/
noncomputable def uldMultilevelMeasure (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable b) (κ σ : ℝ) (σSeq : ℕ → ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (lStar : ℕ) (p : ℕ → ℝ) (u₀ u₁ : PhaseSpace ι) :
    Measure (MultilevelSampleSpace (PhaseSpace ι)) :=
  multilevelMeasure p (uldBaseChainLaw b hb κ σ σSeq hα0 hα1 lStar u₀)
    (uldLevelChainLaw b hb κ σ σSeq α lStar u₀ u₁)

lemma uldMultilevelMeasure_def (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : Measurable b)
    (κ σ : ℝ) (σSeq : ℕ → ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (lStar : ℕ) (p : ℕ → ℝ)
    (u₀ u₁ : PhaseSpace ι) :
    uldMultilevelMeasure b hb κ σ σSeq hα0 hα1 lStar p u₀ u₁ =
      multilevelMeasure p (uldBaseChainLaw b hb κ σ σSeq hα0 hα1 lStar u₀)
        (uldLevelChainLaw b hb κ σ σSeq α lStar u₀ u₁) := by rfl

/-- Countable i.i.d. replicate law for the averaged Algorithm 1 estimator. -/
noncomputable def uldMultilevelIIDMeasure (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable b) (κ σ : ℝ) (σSeq : ℕ → ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (lStar : ℕ) (p : ℕ → ℝ) (u₀ u₁ : PhaseSpace ι) :
    Measure (ℕ → MultilevelSampleSpace (PhaseSpace ι)) :=
  multilevelIIDMeasure p (uldBaseChainLaw b hb κ σ σSeq hα0 hα1 lStar u₀)
    (uldLevelChainLaw b hb κ σ σSeq α lStar u₀ u₁)

lemma uldMultilevelIIDMeasure_def (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable b) (κ σ : ℝ) (σSeq : ℕ → ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (lStar : ℕ) (p : ℕ → ℝ) (u₀ u₁ : PhaseSpace ι) :
    uldMultilevelIIDMeasure b hb κ σ σSeq hα0 hα1 lStar p u₀ u₁ =
      multilevelIIDMeasure p (uldBaseChainLaw b hb κ σ σSeq hα0 hα1 lStar u₀)
        (uldLevelChainLaw b hb κ σ σSeq α lStar u₀ u₁) := by rfl

theorem isProbabilityMeasure_uldMultilevelMeasure
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : Measurable b) (κ σ : ℝ) (σSeq : ℕ → ℝ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {lStar : ℕ} {p : ℕ → ℝ}
    (hp : IsPositiveLevelPMF lStar p) (u₀ u₁ : PhaseSpace ι) :
    IsProbabilityMeasure (uldMultilevelMeasure b hb κ σ σSeq hα0 hα1 lStar p u₀ u₁) := by
  rw [uldMultilevelMeasure_def]
  exact hp.isProbabilityMeasure_multilevelMeasure _ _

end AlgorithmicLaws

/-! ### 2. End-to-End Algorithm 1 Unbiasedness, Variance, and Complexity Theorems -/

section EndToEndAlgorithm1

private lemma isCoupling_dirac_prod_dirac {X : Type*} [MeasurableSpace X] (x y : X) :
    IsCoupling ((Measure.dirac x).prod (Measure.dirac y)) (Measure.dirac x) (Measure.dirac y) :=
  ⟨Measure.fst_prod, Measure.snd_prod⟩

private lemma isCoupling_prod_dirac_pairs {X : Type*} [MeasurableSpace X] (x y : X) :
    IsCoupling (((Measure.dirac x).prod (Measure.dirac x)).prod
        ((Measure.dirac y).prod (Measure.dirac y)))
      ((Measure.dirac x).prod (Measure.dirac x)) ((Measure.dirac y).prod (Measure.dirac y)) :=
  ⟨Measure.fst_prod, Measure.snd_prod⟩

private lemma dirac_lyapunov_bound {U : Type*} [MeasurableSpace U] {V : U → ℝ}
    (hV : IsLyapunovFun V) (u₀ u₁ : U) (lStar : ℕ) :
    ∃ M₀ : ℝ, ∀ s : ℕ, lStar ≤ s →
      Integrable V (Measure.dirac (if s = lStar then u₀ else u₁)) ∧
      ∫ u, V u ∂(Measure.dirac (if s = lStar then u₀ else u₁)) ≤ M₀ := by
  have hmV : Measurable V := (isLyapunovFun_iff.mp hV).1
  refine ⟨max (V u₀) (V u₁), fun s _ ↦ ?_⟩
  let x : U := if s = lStar then u₀ else u₁
  have hint : Integrable V (Measure.dirac x) := by
    rw [← Measure.map_dirac' (f := fun _ : Unit ↦ x) measurable_const (),
      integrable_map_measure hmV.aestronglyMeasurable measurable_const.aemeasurable]
    exact integrable_const (V x)
  have heval : ∫ u, V u ∂(Measure.dirac x) = V x := by
    rw [← Measure.map_dirac' (f := fun _ : Unit ↦ x) measurable_const (),
      integral_map measurable_const.aemeasurable hmV.aestronglyMeasurable]
    simp
  refine ⟨hint, heval.trans_le ?_⟩
  dsimp only [x]; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]

private lemma uld_coupling_bridge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : Measurable b) (κ : ℝ) {σ : ℝ}
    (hσ : 0 < σ) {σSeq : ℕ → ℝ} (hσSeq : IsPosRegNoiseSeq σSeq) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (lStar : ℕ) (u₀ u₁ : PhaseSpace ι) :
    let K := uldRegUnitKernel b hb κ σ σSeq
    let ν : ℕ → Measure (PhaseSpace ι) := fun s ↦ Measure.dirac (if s = lStar then u₀ else u₁)
    let νCheck : ℕ → Measure (PhaseSpace ι × PhaseSpace ι) := fun s ↦ (ν s).prod (ν s)
    let νCheckPair : ℕ → Measure (FourPhaseSpace ι) := fun l ↦
      (νCheck l).prod (νCheck (l - 1))
    let KCheck := fun l ↦ uldCoupledKernel b hb κ σ σSeq α l
    let KBar := fun l ↦ uldCrossInitKernel b hb κ σ σSeq l
    let KCheckPair := fun l ↦ uldFourCoupledKernel b hb κ σ σSeq α l
    let _ := fun l ↦ isMarkovKernel_uldCoupledKernel b hb κ σ σSeq hα0 hα1 l
    uldBaseChainLaw b hb κ σ σSeq hα0 hα1 lStar u₀ =
        markovChainLaw (laggedCoupledInit (νCheck lStar) (K lStar)) (KCheck lStar) ∧
      (∀ l, lStar + 1 ≤ l →
        uldLevelChainLaw b hb κ σ σSeq α lStar u₀ u₁ l =
          markovChainLaw (fourChainLaggedInit (νCheckPair l) (KBar l)) (KCheckPair l)) ∧
      (∀ s, lStar ≤ s → IsCoupling (νCheck s) (ν s) (ν s)) ∧
      (∀ l, lStar + 1 ≤ l → IsCoupling (νCheckPair l) (νCheck l) (νCheck (l - 1))) ∧
      (∀ l, lStar + 1 ≤ l → ∀ q, IsCoupling (KBar l q) (K l q.1) (K (l - 1) q.2)) ∧
      (∀ s, lStar ≤ s → ∀ p, IsCoupling (KCheck s p) (K s p.1) (K s p.2)) ∧
      (∀ s, lStar ≤ s → ∀ u, KCheck s (u, u) {p | p.1 ≠ p.2} = 0) ∧
      (∀ l, lStar + 1 ≤ l → ∀ z,
        IsCoupling (KCheckPair l z) (KCheck l z.1) (KCheck (l - 1) z.2)) := by
  intro K ν νCheck νCheckPair KCheck KBar KCheckPair
  let _ := fun l ↦ isMarkovKernel_uldCoupledKernel b hb κ σ σSeq hα0 hα1 l
  have hσ_pos : ∀ s, 0 < σSeq s := (isPosRegNoiseSeq_iff.mp hσSeq).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [uldBaseChainLaw_def, uldSingleLevelChainLaw_def, uldSingleLevelInit_def]
    dsimp only [K, νCheck, ν, KCheck]; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  · intro l hl
    have hl_ne : l ≠ lStar := by omega
    rw [uldLevelChainLaw_def, uldFourChainLaw_def, uldFourChainInit_def]
    dsimp only [νCheckPair, νCheck, ν, KBar, KCheckPair]
    rw [ite_eq_right_iff.mpr fun h ↦ (hl_ne h).elim]
  · intro s _; exact isCoupling_dirac_prod_dirac _ _
  · intro l hl
    have hl_ne : l ≠ lStar := by omega
    dsimp only [νCheckPair, νCheck, ν]
    rw [ite_eq_right_iff.mpr fun h ↦ (hl_ne h).elim]
    exact isCoupling_prod_dirac_pairs u₁ (if l - 1 = lStar then u₀ else u₁)
  · intro l _ q; exact isCoupling_uldCrossInitKernel b hb κ σ σSeq l q
  · intro s _ p; exact isCoupling_uldCoupledKernel b hb κ hσ hα0 hα1 (hσ_pos s) p
  · intro s _ u
    have hdiag := uldCoupledKernel_self b hb κ hσ hα0 hα1 (hσ_pos s) u
    have hC : MeasurableSet {p : PhaseSpace ι × PhaseSpace ι | p.1 ≠ p.2} :=
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
    rw [show KCheck s = uldCoupledKernel b hb κ σ σSeq α s from rfl, hdiag,
      Measure.diagonalCoupling_apply _ hC]
    simp
  · intro l _ z
    exact isCoupling_uldFourCoupledKernel b hb κ hσ hα0 hα1 (hσ_pos l) (hσ_pos (l - 1)) z

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : Measurable b) {κ σ : ℝ}
  {σSeq : ℕ → ℝ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
  {lStar : ℕ} {π_lvl : ℕ → Measure (PhaseSpace ι)} {π : Measure (PhaseSpace ι)}
  {dtilde : PhaseSpace ι → PhaseSpace ι → ℝ} {V : PhaseSpace ι → ℝ} {β₁ β₂ ε : ℝ}
  (u₀ u₁ : PhaseSpace ι)

/-- **End-to-End Algorithm 1 Unbiasedness and Finite Variance (Time-Averaged)**:
for `hσ : 0 < σ`, `hσSeq : IsPosRegNoiseSeq σSeq`, `0 ≤ α ≤ 1`, and `(A1)`–`(A5)` instantiated on
the actual ULD kernels `uldRegUnitKernel`, `uldBaseChainLaw`, `uldLevelChainLaw`, and
`uldFourCoupledKernel`, there exists an observable-independent positive level PMF `p` making
`timeAvgSingleTermEstimator` unbiased for `π(φ)` with finite $L^2$ variance under
`uldMultilevelMeasure`. -/
theorem alg1_uld_timeAvg_unbiased_finite_variance
    (hσ : 0 < σ) (hσSeq : IsPosRegNoiseSeq σSeq)
    (hA1 : AssumptionA1 lStar (uldRegUnitKernel b hb κ σ σSeq) π_lvl V)
    (hA2 : AssumptionA2 lStar (uldBaseChainLaw b hb κ σ σSeq hα0 hα1 lStar u₀)
      (uldFourCoupledKernel b hb κ σ σSeq α))
    (hA3 : AssumptionA3 lStar (uldRegUnitKernel b hb κ σ σSeq) dtilde)
    (hA4 : AssumptionA4 lStar (uldRegUnitKernel b hb κ σ σSeq) π_lvl π β₁)
    (hA5 : AssumptionA5Cross lStar (uldLevelChainLaw b hb κ σ σSeq α lStar u₀ u₁) dtilde V β₂ ε) :
    ∃ p : ℕ → ℝ, IsPositiveLevelPMF lStar p ∧
      let μ := uldMultilevelMeasure b hb κ σ σSeq hα0 hα1 lStar p u₀ u₁
      IsProbabilityMeasure μ ∧
        ∀ (φ : PhaseSpace ι → ℝ), IsBoundedLipschitz dtilde φ → ∀ {k m : ℕ}, k ≤ m →
          Integrable (timeAvgSingleTermEstimator lStar p φ k m) μ ∧
          ∫ ω, timeAvgSingleTermEstimator lStar p φ k m ω ∂μ = measureEval π φ ∧
          estimatorBias (timeAvgSingleTermEstimator lStar p φ k m) (measureEval π φ) μ = 0 ∧
          MemLp (timeAvgSingleTermEstimator lStar p φ k m) 2 μ := by
  let _ := fun s ↦ isMarkovKernel_uldCoupledKernel b hb κ σ σSeq hα0 hα1 s
  obtain ⟨hPStar, hPLevel, hν, hνPair, hKBar, hKCheck, hKCheck_diag, hKCheckPair⟩ :=
    uld_coupling_bridge b hb κ hσ hσSeq hα0 hα1 lStar u₀ u₁
  simpa only [uldMultilevelMeasure_def] using
    remark_time_avg_diracInit u₀ u₁ hA1 hA2 hA3 hA4 hA5 hPStar hPLevel hν hνPair hKBar
      hKCheck hKCheck_diag hKCheckPair

/-- **End-to-End Algorithm 1 Unbiasedness and Finite Variance (Standard Single-Time)**:
specialization of `alg1_uld_timeAvg_unbiased_finite_variance` to `singleTermEstimator`
(`m = k`). -/
theorem alg1_uld_unbiased_finite_variance
    (hσ : 0 < σ) (hσSeq : IsPosRegNoiseSeq σSeq)
    (hA1 : AssumptionA1 lStar (uldRegUnitKernel b hb κ σ σSeq) π_lvl V)
    (hA2 : AssumptionA2 lStar (uldBaseChainLaw b hb κ σ σSeq hα0 hα1 lStar u₀)
      (uldFourCoupledKernel b hb κ σ σSeq α))
    (hA3 : AssumptionA3 lStar (uldRegUnitKernel b hb κ σ σSeq) dtilde)
    (hA4 : AssumptionA4 lStar (uldRegUnitKernel b hb κ σ σSeq) π_lvl π β₁)
    (hA5 : AssumptionA5Cross lStar (uldLevelChainLaw b hb κ σ σSeq α lStar u₀ u₁) dtilde V β₂ ε) :
    ∃ p : ℕ → ℝ, IsPositiveLevelPMF lStar p ∧
      let μ := uldMultilevelMeasure b hb κ σ σSeq hα0 hα1 lStar p u₀ u₁
      IsProbabilityMeasure μ ∧
        ∀ (φ : PhaseSpace ι → ℝ), IsBoundedLipschitz dtilde φ → ∀ k : ℕ,
          Integrable (singleTermEstimator lStar p φ k) μ ∧
          ∫ ω, singleTermEstimator lStar p φ k ω ∂μ = measureEval π φ ∧
          estimatorBias (singleTermEstimator lStar p φ k) (measureEval π φ) μ = 0 ∧
          MemLp (singleTermEstimator lStar p φ k) 2 μ := by
  obtain ⟨p, hp, hprob_μ, hall⟩ :=
    alg1_uld_timeAvg_unbiased_finite_variance b hb hα0 hα1 u₀ u₁ hσ hσSeq hA1 hA2 hA3 hA4 hA5
  exact ⟨p, hp, hprob_μ, fun φ hφ k ↦ by
    simpa only [timeAvgSingleTermEstimator_self] using hall φ hφ (le_rfl : k ≤ k)⟩

/-- **End-to-End Algorithm 1 MSE and Expected-Cost Complexity**:
for `1 < rate < 2 * min β₁ (β₂ / 2)` and tolerance `0 < tol`, choosing `p = geometricLevelPMF
lStar rate` yields an $M$-replicate time-averaged Algorithm 1 estimator with zero bias, MSE
`≤ tol ^ 2`, and total expected step-evaluation cost `≤ B_tot * (1 + 1 / tol ^ 2)`. -/
theorem alg1_uld_mse_and_expected_cost_le {rate tol : ℝ}
    (hσ : 0 < σ) (hσSeq : IsPosRegNoiseSeq σSeq)
    (hA1 : AssumptionA1 lStar (uldRegUnitKernel b hb κ σ σSeq) π_lvl V)
    (hA2 : AssumptionA2 lStar (uldBaseChainLaw b hb κ σ σSeq hα0 hα1 lStar u₀)
      (uldFourCoupledKernel b hb κ σ σSeq α))
    (hA3 : AssumptionA3 lStar (uldRegUnitKernel b hb κ σ σSeq) dtilde)
    (hA4 : AssumptionA4 lStar (uldRegUnitKernel b hb κ σ σSeq) π_lvl π β₁)
    (hA5 : AssumptionA5Cross lStar (uldLevelChainLaw b hb κ σ σSeq α lStar u₀ u₁) dtilde V β₂ ε)
    (hrate1 : 1 < rate) (hrate_lt : rate < 2 * min β₁ (β₂ / 2)) (htol : 0 < tol)
    {φ : PhaseSpace ι → ℝ} (hφ : IsBoundedLipschitz dtilde φ) {k m : ℕ} (hk : k ≤ m) :
    let p := geometricLevelPMF lStar rate
    let μ_iid := uldMultilevelIIDMeasure b hb κ σ σSeq hα0 hα1 lStar p u₀ u₁
    ∃ (M : ℕ) (B_tot : ℝ), 1 ≤ M ∧ 0 < B_tot ∧
      estimatorBias (avgTimeAvgEstimator lStar p φ k m M) (measureEval π φ) μ_iid = 0 ∧
      meanSquaredError (avgTimeAvgEstimator lStar p φ k m M) (measureEval π φ) μ_iid ≤
        tol ^ 2 ∧
      Integrable (totalReplicateCost lStar M) μ_iid ∧
      ∫ ω, totalReplicateCost lStar M ω ∂μ_iid ≤ B_tot * (1 + 1 / tol ^ 2) := by
  let _ := fun s ↦ isMarkovKernel_uldCoupledKernel b hb κ σ σSeq hα0 hα1 s
  obtain ⟨hPStar, hPLevel, hν, hνPair, hKBar, hKCheck, hKCheck_diag, hKCheckPair⟩ :=
    uld_coupling_bridge b hb κ hσ hσSeq hα0 hα1 lStar u₀ u₁
  have hmom := dirac_lyapunov_bound hA1.isLyapunov u₀ u₁ lStar
  simpa only [uldMultilevelIIDMeasure_def] using
    avgTimeAvgEstimator_mse_and_expected_cost_le hA1 hA2 hA3 hA4 hA5 hPStar hPLevel hν hνPair
      hKBar hKCheck hKCheck_diag hKCheckPair hmom hrate1 hrate_lt htol hφ hk

/-- **End-to-End Algorithm 1 MSE and Expected-Cost Complexity (Single-Time)**:
specialization of `alg1_uld_mse_and_expected_cost_le` to `avgSingleTermEstimator` (`m = k`). -/
theorem alg1_uld_singleTerm_mse_and_expected_cost_le {rate tol : ℝ}
    (hσ : 0 < σ) (hσSeq : IsPosRegNoiseSeq σSeq)
    (hA1 : AssumptionA1 lStar (uldRegUnitKernel b hb κ σ σSeq) π_lvl V)
    (hA2 : AssumptionA2 lStar (uldBaseChainLaw b hb κ σ σSeq hα0 hα1 lStar u₀)
      (uldFourCoupledKernel b hb κ σ σSeq α))
    (hA3 : AssumptionA3 lStar (uldRegUnitKernel b hb κ σ σSeq) dtilde)
    (hA4 : AssumptionA4 lStar (uldRegUnitKernel b hb κ σ σSeq) π_lvl π β₁)
    (hA5 : AssumptionA5Cross lStar (uldLevelChainLaw b hb κ σ σSeq α lStar u₀ u₁) dtilde V β₂ ε)
    (hrate1 : 1 < rate) (hrate_lt : rate < 2 * min β₁ (β₂ / 2)) (htol : 0 < tol)
    {φ : PhaseSpace ι → ℝ} (hφ : IsBoundedLipschitz dtilde φ) (k : ℕ) :
    let p := geometricLevelPMF lStar rate
    let μ_iid := uldMultilevelIIDMeasure b hb κ σ σSeq hα0 hα1 lStar p u₀ u₁
    ∃ (M : ℕ) (B_tot : ℝ), 1 ≤ M ∧ 0 < B_tot ∧
      estimatorBias (avgSingleTermEstimator lStar p φ k M) (measureEval π φ) μ_iid = 0 ∧
      meanSquaredError (avgSingleTermEstimator lStar p φ k M) (measureEval π φ) μ_iid ≤
        tol ^ 2 ∧
      Integrable (totalReplicateCost lStar M) μ_iid ∧
      ∫ ω, totalReplicateCost lStar M ω ∂μ_iid ≤ B_tot * (1 + 1 / tol ^ 2) := by
  simpa only [avgTimeAvgEstimator_self] using
    alg1_uld_mse_and_expected_cost_le b hb hα0 hα1 u₀ u₁ hσ hσSeq hA1 hA2 hA3 hA4 hA5 hrate1
      hrate_lt htol hφ (le_rfl : k ≤ k)

/-- **End-to-End Algorithm 1 High-Probability Finite Cost**:
for arbitrary $\beta_1, \beta_2 > 0$, choosing `p = geometricLevelPMF lStar (min β₁ (β₂ / 2))`
ensures unbiasedness, finite variance, and high-probability finite replicate cost. -/
theorem alg1_uld_high_prob_finite_cost_and_variance
    (hσ : 0 < σ) (hσSeq : IsPosRegNoiseSeq σSeq)
    (hA1 : AssumptionA1 lStar (uldRegUnitKernel b hb κ σ σSeq) π_lvl V)
    (hA2 : AssumptionA2 lStar (uldBaseChainLaw b hb κ σ σSeq hα0 hα1 lStar u₀)
      (uldFourCoupledKernel b hb κ σ σSeq α))
    (hA3 : AssumptionA3 lStar (uldRegUnitKernel b hb κ σ σSeq) dtilde)
    (hA4 : AssumptionA4 lStar (uldRegUnitKernel b hb κ σ σSeq) π_lvl π β₁)
    (hA5 : AssumptionA5Cross lStar (uldLevelChainLaw b hb κ σ σSeq α lStar u₀ u₁) dtilde V β₂ ε) :
    let rate : ℝ := min β₁ (β₂ / 2)
    let p := geometricLevelPMF lStar rate
    let μ := uldMultilevelMeasure b hb κ σ σSeq hα0 hα1 lStar p u₀ u₁
    IsPositiveLevelPMF lStar p ∧ IsProbabilityMeasure μ ∧
      (∀ δ > 0, ∃ K_bd > 0, μ.real {ω | K_bd < singleReplicateCost lStar ω} ≤ δ) ∧
      ∀ (φ : PhaseSpace ι → ℝ), IsBoundedLipschitz dtilde φ → ∀ {k m : ℕ}, k ≤ m →
        Integrable (timeAvgSingleTermEstimator lStar p φ k m) μ ∧
        ∫ ω, timeAvgSingleTermEstimator lStar p φ k m ω ∂μ = measureEval π φ ∧
        estimatorBias (timeAvgSingleTermEstimator lStar p φ k m) (measureEval π φ) μ = 0 ∧
        MemLp (timeAvgSingleTermEstimator lStar p φ k m) 2 μ := by
  let _ := fun s ↦ isMarkovKernel_uldCoupledKernel b hb κ σ σSeq hα0 hα1 s
  obtain ⟨hPStar, hPLevel, hν, hνPair, hKBar, hKCheck, hKCheck_diag, hKCheckPair⟩ :=
    uld_coupling_bridge b hb κ hσ hσSeq hα0 hα1 lStar u₀ u₁
  have hmom := dirac_lyapunov_bound hA1.isLyapunov u₀ u₁ lStar
  simpa only [uldMultilevelMeasure_def] using
    timeAvg_high_prob_finite_cost_and_variance hA1 hA2 hA3 hA4 hA5 hPStar hPLevel hν hνPair hKBar
      hKCheck hKCheck_diag hKCheckPair hmom

end EndToEndAlgorithm1

/-! ### 3. Position-Observable Gibbs Marginalization and Section 4 Target Models -/

section PositionObservablesAndModels

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma measureEval_odd_positionGibbsMeasure_zero {U : EuclideanSpace ℝ ι → ℝ}
    (hU_cont : Continuous U) (hU_even : ∀ x : EuclideanSpace ℝ ι, U (-x) = U x) (κ σ : ℝ)
    (Ψ : EuclideanSpace ℝ ι → ℝ) (hΨ_odd : ∀ x : EuclideanSpace ℝ ι, Ψ (-x) = -Ψ x) :
    measureEval (positionGibbsMeasure U κ σ) Ψ = 0 := by
  let w : EuclideanSpace ℝ ι → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (positionGibbsDensity U κ σ x)
  have hφ_cont : Continuous (positionGibbsDensity U κ σ) := by
    rw [funext (positionGibbsDensity_def U κ σ)]
    exact Real.continuous_exp.comp (continuous_const.mul hU_cont)
  rw [measureEval_apply, positionGibbsMeasure_def, normalizedDensityMeasure_def,
    integral_smul_measure, integral_withDensity_eq_integral_toReal_smul
      hφ_cont.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  let g : EuclideanSpace ℝ ι → ℝ := fun x ↦ (w x).toReal • Ψ x
  have hg_odd : ∀ x : EuclideanSpace ℝ ι, g (-x) = -g x := fun x ↦ by
    dsimp only [g, w]
    rw [positionGibbsDensity_def, hU_even x, ← positionGibbsDensity_def, hΨ_odd x, smul_neg]
  have hpres :=
    (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ ι))).integral_comp
      (MeasurableEquiv.neg (EuclideanSpace ℝ ι)).measurableEmbedding g
  have hneg : ∫ x, g (-x) ∂(volume : Measure (EuclideanSpace ℝ ι)) = -∫ x, g x ∂volume := by
    simp_rw [hg_odd]; exact integral_neg g
  change ((∫⁻ x, w x)⁻¹).toReal • ∫ x, g x ∂volume = 0
  rw [show ∫ x, g x ∂(volume : Measure (EuclideanSpace ℝ ι)) = 0 by linarith, smul_zero]

/-- **Position-Observable ULD Algorithm 1 Specialization (`ub_under_damped_06_10.tex:297-298`)**:
when $\pi = \mathrm{underdampedGibbsMeasure}\,U\,\kappa\,\sigma$ and $\Psi$ is a position
observable with `fun u ↦ Ψ u.1` in $\mathcal{B}_b(\mathsf{U}) \cap
\mathrm{Lip}_{\tilde{\mathsf{d}}}$, Algorithm 1 yields an unbiased finite-variance estimator of
$\tilde{\pi}(\Psi) = \mathrm{measureEval}\,(\mathrm{positionGibbsMeasure}\,U\,\kappa\,\sigma)\,
\Psi$. -/
theorem alg1_uld_positionObservable_unbiased
    (U : EuclideanSpace ℝ ι → ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : Measurable b) {κ σ : ℝ}
    (hκ : 0 < κ) (hσ : 0 < σ) (hint : Integrable (positionGibbsDensity U κ σ) volume)
    {σSeq : ℕ → ℝ} (hσSeq : IsPosRegNoiseSeq σSeq) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {lStar : ℕ} {π_lvl : ℕ → Measure (PhaseSpace ι)}
    {dtilde : PhaseSpace ι → PhaseSpace ι → ℝ} {V : PhaseSpace ι → ℝ} {β₁ β₂ ε : ℝ}
    (u₀ u₁ : PhaseSpace ι)
    (hA1 : AssumptionA1 lStar (uldRegUnitKernel b hb κ σ σSeq) π_lvl V)
    (hA2 : AssumptionA2 lStar (uldBaseChainLaw b hb κ σ σSeq hα0 hα1 lStar u₀)
      (uldFourCoupledKernel b hb κ σ σSeq α))
    (hA3 : AssumptionA3 lStar (uldRegUnitKernel b hb κ σ σSeq) dtilde)
    (hA4 : AssumptionA4 lStar (uldRegUnitKernel b hb κ σ σSeq) π_lvl
      (underdampedGibbsMeasure U κ σ) β₁)
    (hA5 : AssumptionA5Cross lStar (uldLevelChainLaw b hb κ σ σSeq α lStar u₀ u₁) dtilde V β₂ ε)
    {Ψ : EuclideanSpace ℝ ι → ℝ} (hΨ : IsBoundedLipschitz dtilde (fun u : PhaseSpace ι ↦ Ψ u.1)) :
    ∃ p : ℕ → ℝ, IsPositiveLevelPMF lStar p ∧
      let μ := uldMultilevelMeasure b hb κ σ σSeq hα0 hα1 lStar p u₀ u₁
      IsProbabilityMeasure μ ∧
        ∀ {k m : ℕ}, k ≤ m →
          Integrable (timeAvgSingleTermEstimator lStar p (fun u : PhaseSpace ι ↦ Ψ u.1) k m) μ ∧
          ∫ ω, timeAvgSingleTermEstimator lStar p (fun u : PhaseSpace ι ↦ Ψ u.1) k m ω ∂μ =
            measureEval (positionGibbsMeasure U κ σ) Ψ ∧
          estimatorBias (timeAvgSingleTermEstimator lStar p (fun u : PhaseSpace ι ↦ Ψ u.1) k m)
            (measureEval (positionGibbsMeasure U κ σ) Ψ) μ = 0 ∧
          MemLp (timeAvgSingleTermEstimator lStar p (fun u : PhaseSpace ι ↦ Ψ u.1) k m) 2 μ := by
  obtain ⟨p, hp, hprob_μ, hall⟩ :=
    alg1_uld_timeAvg_unbiased_finite_variance b hb hα0 hα1 u₀ u₁ hσ hσSeq hA1 hA2 hA3 hA4 hA5
  have hmarg : measureEval (underdampedGibbsMeasure U κ σ) (fun u : PhaseSpace ι ↦ Ψ u.1) =
      measureEval (positionGibbsMeasure U κ σ) Ψ := by
    have htf : (fun u : PhaseSpace ι ↦ Ψ u.1) = tensorFun Ψ (fun _ ↦ 1) := by
      ext u; simp [tensorFun_apply]
    rw [htf]; exact measureEval_tensorFun_one_underdampedGibbsMeasure U hκ hσ hint Ψ
  refine ⟨p, hp, hprob_μ, fun {k m} hk ↦ ?_⟩
  simpa only [hmarg] using hall (fun u : PhaseSpace ι ↦ Ψ u.1) hΨ hk

omit [DecidableEq ι] in
/-- Measurability of the Bayesian logistic regression drift field `-blrGrad x y Λ`. -/
theorem measurable_neg_blrGrad {n : ℕ} (x : Fin n → EuclideanSpace ℝ ι)
    (y : Fin n → ℝ) (Λ : Matrix ι ι ℝ) : Measurable (-blrGrad x y Λ) := by
  classical
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) Λ
  have heq : -blrGrad x y Λ = fun α : EuclideanSpace ℝ ι ↦
      -(-∑ k : Fin n, y k • x k +
        ∑ k : Fin n, (Real.exp ⟪α, x k⟫ / (1 + Real.exp ⟪α, x k⟫)) • x k + L α) := by
    ext α; simp [blrGrad_apply, L, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
  rw [heq]
  have hsum : Continuous (fun α : EuclideanSpace ℝ ι ↦
      ∑ k : Fin n, (Real.exp ⟪α, x k⟫ / (1 + Real.exp ⟪α, x k⟫)) • x k) := by
    have h0 : Continuous (∑ k : Fin n, fun α : EuclideanSpace ℝ ι ↦
        (Real.exp ⟪α, x k⟫ / (1 + Real.exp ⟪α, x k⟫)) • x k) :=
      Finset.sum_induction (fun k (α : EuclideanSpace ℝ ι) ↦
          (Real.exp ⟪α, x k⟫ / (1 + Real.exp ⟪α, x k⟫)) • x k)
        Continuous (fun _ _ ha hb ↦ ha.add hb) continuous_const fun k _ ↦
        ((Real.continuous_exp.comp (continuous_id.inner continuous_const)).div
          (continuous_const.add (Real.continuous_exp.comp (continuous_id.inner continuous_const)))
          fun α ↦ by dsimp; linarith [Real.exp_pos ⟪α, x k⟫]).smul continuous_const
    rwa [show (fun α : EuclideanSpace ℝ ι ↦
        ∑ k : Fin n, (Real.exp ⟪α, x k⟫ / (1 + Real.exp ⟪α, x k⟫)) • x k) =
        ∑ k : Fin n, fun α : EuclideanSpace ℝ ι ↦
          (Real.exp ⟪α, x k⟫ / (1 + Real.exp ⟪α, x k⟫)) • x k by
      ext α; simp]
  have hcont : Continuous (fun α : EuclideanSpace ℝ ι ↦
      -(-∑ k : Fin n, y k • x k +
        ∑ k : Fin n, (Real.exp ⟪α, x k⟫ / (1 + Real.exp ⟪α, x k⟫)) • x k + L α)) :=
    ((continuous_const.add hsum).add L.continuous).neg
  exact hcont.measurable

omit [DecidableEq ι] in
/-- Measurability of the quartic double-well drift field `-doubleWellGrad`. -/
theorem measurable_neg_doubleWellGrad :
    Measurable (-doubleWellGrad (ι := ι)) := by
  have heq : -doubleWellGrad (ι := ι) =
      fun x : EuclideanSpace ℝ ι ↦ -((‖x‖ ^ 2 - 1) • x) := by
    ext x; simp [doubleWellGrad_apply]
  rw [heq]
  exact (((continuous_norm.pow 2).sub continuous_const).smul continuous_id).neg.measurable

/-- Measurability of the 3D periodic Ginzburg–Landau drift field `-glLatticeGrad`. -/
theorem measurable_neg_glLatticeGrad {d₀ : ℕ} (Tbar γ ζ : ℝ) :
    Measurable (-glLatticeGrad (d₀ := d₀) Tbar γ ζ) := by
  have hproj : ∀ t : GLLattice d₀, Measurable (fun ψ : EuclideanSpace ℝ (GLLattice d₀) ↦ ψ t) :=
    fun t ↦ (measurable_pi_apply t).comp (WithLp.measurable_ofLp 2 _)
  have hlap : ∀ s : GLLattice d₀,
      Measurable (fun ψ : EuclideanSpace ℝ (GLLattice d₀) ↦ glDiscreteNegLaplacian ψ s) :=
    fun s ↦ by
      simp_rw [glDiscreteNegLaplacian_apply]
      exact (measurable_const.mul (hproj s)).sub
        ((((((hproj (s.1 + 1, s.2.1, s.2.2)).add (hproj (s.1 - 1, s.2.1, s.2.2))).add
          (hproj (s.1, s.2.1 + 1, s.2.2))).add (hproj (s.1, s.2.1 - 1, s.2.2))).add
            (hproj (s.1, s.2.1, s.2.2 + 1))).add (hproj (s.1, s.2.1, s.2.2 - 1)))
  have heq : -glLatticeGrad (d₀ := d₀) Tbar γ ζ =
      fun ψ : EuclideanSpace ℝ (GLLattice d₀) ↦
        WithLp.toLp 2 fun s ↦ -((1 - Tbar) * ψ s + γ * Tbar * glDiscreteNegLaplacian ψ s +
          ζ * Tbar * (ψ s) ^ 3) := by
    ext ψ s; simp [glLatticeGrad_apply]
  rw [heq]
  exact (WithLp.measurable_toLp 2 (GLLattice d₀ → ℝ)).comp (Measurable.of_eval fun s ↦
    (((measurable_const.mul (hproj s)).add (measurable_const.mul (hlap s))).add
      (measurable_const.mul ((hproj s).pow_const 3))).neg)

/-- **Section 4.1 Bayesian Logistic Regression Instantiation**:
on `blrPotential x y Λ` with positive-definite precision `Λ` and `y k ∈ [0, 1]`, Algorithm 1
unbiasedly estimates `measureEval (positionGibbsMeasure (blrPotential x y Λ) κ σ) Ψ`. -/
theorem alg1_uld_blr_positionObservable_unbiased {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ ι) {y : Fin n → ℝ} (hy : ∀ k : Fin n, y k ∈ Icc (0 : ℝ) 1)
    {Λ : Matrix ι ι ℝ} (hΛ : Λ.PosDef)
    {κ σ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) {σSeq : ℕ → ℝ} (hσSeq : IsPosRegNoiseSeq σSeq)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {lStar : ℕ} {π_lvl : ℕ → Measure (PhaseSpace ι)}
    {dtilde : PhaseSpace ι → PhaseSpace ι → ℝ} {V : PhaseSpace ι → ℝ} {β₁ β₂ ε : ℝ}
    (u₀ u₁ : PhaseSpace ι)
    (hA1 : AssumptionA1 lStar
      (uldRegUnitKernel (-blrGrad x y Λ) (measurable_neg_blrGrad x y Λ) κ σ σSeq) π_lvl V)
    (hA2 : AssumptionA2 lStar
      (uldBaseChainLaw (-blrGrad x y Λ) (measurable_neg_blrGrad x y Λ) κ σ σSeq hα0 hα1 lStar u₀)
      (uldFourCoupledKernel (-blrGrad x y Λ) (measurable_neg_blrGrad x y Λ) κ σ σSeq α))
    (hA3 : AssumptionA3 lStar
      (uldRegUnitKernel (-blrGrad x y Λ) (measurable_neg_blrGrad x y Λ) κ σ σSeq) dtilde)
    (hA4 : AssumptionA4 lStar
      (uldRegUnitKernel (-blrGrad x y Λ) (measurable_neg_blrGrad x y Λ) κ σ σSeq) π_lvl
      (underdampedGibbsMeasure (blrPotential x y Λ) κ σ) β₁)
    (hA5 : AssumptionA5Cross lStar
      (uldLevelChainLaw (-blrGrad x y Λ) (measurable_neg_blrGrad x y Λ) κ σ σSeq α lStar u₀ u₁)
      dtilde V β₂ ε)
    {Ψ : EuclideanSpace ℝ ι → ℝ} (hΨ : IsBoundedLipschitz dtilde (fun u : PhaseSpace ι ↦ Ψ u.1)) :
    ∃ p : ℕ → ℝ, IsPositiveLevelPMF lStar p ∧
      let μ := uldMultilevelMeasure (-blrGrad x y Λ) (measurable_neg_blrGrad x y Λ)
        κ σ σSeq hα0 hα1 lStar p u₀ u₁
      IsProbabilityMeasure μ ∧
        ∀ {k m : ℕ}, k ≤ m →
          Integrable (timeAvgSingleTermEstimator lStar p (fun u : PhaseSpace ι ↦ Ψ u.1) k m) μ ∧
          ∫ ω, timeAvgSingleTermEstimator lStar p (fun u : PhaseSpace ι ↦ Ψ u.1) k m ω ∂μ =
            measureEval (positionGibbsMeasure (blrPotential x y Λ) κ σ) Ψ ∧
          estimatorBias (timeAvgSingleTermEstimator lStar p (fun u : PhaseSpace ι ↦ Ψ u.1) k m)
            (measureEval (positionGibbsMeasure (blrPotential x y Λ) κ σ) Ψ) μ = 0 ∧
          MemLp (timeAvgSingleTermEstimator lStar p (fun u : PhaseSpace ι ↦ Ψ u.1) k m) 2 μ :=
  alg1_uld_positionObservable_unbiased (blrPotential x y Λ) (-blrGrad x y Λ)
    (measurable_neg_blrGrad x y Λ) hκ hσ
    (integrable_positionGibbsDensity_blrPotential x hy hΛ hκ hσ) hσSeq hα0 hα1 u₀ u₁
    hA1 hA2 hA3 hA4 hA5 hΨ

/-- **Section 4.2 Quartic Double-Well Odd-Observable Instantiation**:
for any bounded-Lipschitz odd observable $\Psi$ (with true expectation `0`), Algorithm 1
unbiasedly estimates `0` with finite variance. -/
theorem alg1_uld_doubleWell_odd_unbiased
    {κ σ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) {σSeq : ℕ → ℝ} (hσSeq : IsPosRegNoiseSeq σSeq)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {lStar : ℕ} {π_lvl : ℕ → Measure (PhaseSpace ι)}
    {dtilde : PhaseSpace ι → PhaseSpace ι → ℝ} {V : PhaseSpace ι → ℝ} {β₁ β₂ ε : ℝ}
    (u₀ u₁ : PhaseSpace ι)
    (hA1 : AssumptionA1 lStar
      (uldRegUnitKernel (-doubleWellGrad) measurable_neg_doubleWellGrad κ σ σSeq) π_lvl V)
    (hA2 : AssumptionA2 lStar
      (uldBaseChainLaw (-doubleWellGrad) measurable_neg_doubleWellGrad κ σ σSeq hα0 hα1 lStar u₀)
      (uldFourCoupledKernel (-doubleWellGrad) measurable_neg_doubleWellGrad κ σ σSeq α))
    (hA3 : AssumptionA3 lStar
      (uldRegUnitKernel (-doubleWellGrad) measurable_neg_doubleWellGrad κ σ σSeq) dtilde)
    (hA4 : AssumptionA4 lStar
      (uldRegUnitKernel (-doubleWellGrad) measurable_neg_doubleWellGrad κ σ σSeq) π_lvl
      (underdampedGibbsMeasure doubleWellPotential κ σ) β₁)
    (hA5 : AssumptionA5Cross lStar
      (uldLevelChainLaw (-doubleWellGrad) measurable_neg_doubleWellGrad κ σ σSeq α lStar u₀ u₁)
      dtilde V β₂ ε)
    {Ψ : EuclideanSpace ℝ ι → ℝ} (hΨ : IsBoundedLipschitz dtilde (fun u : PhaseSpace ι ↦ Ψ u.1))
    (hΨ_odd : ∀ x : EuclideanSpace ℝ ι, Ψ (-x) = -Ψ x) :
    ∃ p : ℕ → ℝ, IsPositiveLevelPMF lStar p ∧
      let μ := uldMultilevelMeasure (-doubleWellGrad) measurable_neg_doubleWellGrad
        κ σ σSeq hα0 hα1 lStar p u₀ u₁
      IsProbabilityMeasure μ ∧
        ∀ {k m : ℕ}, k ≤ m →
          Integrable (timeAvgSingleTermEstimator lStar p (fun u : PhaseSpace ι ↦ Ψ u.1) k m) μ ∧
          ∫ ω, timeAvgSingleTermEstimator lStar p (fun u : PhaseSpace ι ↦ Ψ u.1) k m ω ∂μ = 0 ∧
          estimatorBias (timeAvgSingleTermEstimator lStar p (fun u : PhaseSpace ι ↦ Ψ u.1) k m)
            0 μ = 0 ∧
          MemLp (timeAvgSingleTermEstimator lStar p (fun u : PhaseSpace ι ↦ Ψ u.1) k m) 2 μ := by
  obtain ⟨p, hp, hprob_μ, hall⟩ :=
    alg1_uld_positionObservable_unbiased doubleWellPotential (-doubleWellGrad)
      measurable_neg_doubleWellGrad hκ hσ
      (integrable_positionGibbsDensity_doubleWellPotential hκ hσ) hσSeq hα0 hα1 u₀ u₁
      hA1 hA2 hA3 hA4 hA5 hΨ
  have hzero : measureEval (positionGibbsMeasure (ι := ι) doubleWellPotential κ σ) Ψ = 0 :=
    measureEval_odd_positionGibbsMeasure_zero contDiff_doubleWellPotential.continuous
      doubleWellPotential_neg κ σ Ψ hΨ_odd
  exact ⟨p, hp, hprob_μ, fun {k m} hk ↦
    let ⟨hi, hexp, hbias, hmem⟩ := hall hk; ⟨hi, hzero ▸ hexp, hzero ▸ hbias, hmem⟩⟩

/-- **Section 4.3 3D Periodic Ginzburg–Landau Benchmark Instantiation**:
at the benchmark configuration `d₀ = 10`, `Tbar = 2`, `γ = 1/10`, `ζ = 1/2`, `σ = 3`, `κ = 9/2`,
for any bounded-Lipschitz odd observable $\Psi$, Algorithm 1 unbiasedly estimates `0` with finite
variance. -/
theorem alg1_uld_glLattice_odd_unbiased
    {σSeq : ℕ → ℝ} (hσSeq : IsPosRegNoiseSeq σSeq)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {lStar : ℕ}
    {π_lvl : ℕ → Measure (PhaseSpace (GLLattice 10))}
    {dtilde : PhaseSpace (GLLattice 10) → PhaseSpace (GLLattice 10) → ℝ}
    {V : PhaseSpace (GLLattice 10) → ℝ} {β₁ β₂ ε : ℝ}
    (u₀ u₁ : PhaseSpace (GLLattice 10))
    (hA1 : AssumptionA1 lStar
      (uldRegUnitKernel (-glLatticeGrad (d₀ := 10) 2 (1 / 10) (1 / 2))
        (measurable_neg_glLatticeGrad 2 (1 / 10) (1 / 2)) (9 / 2) 3 σSeq)
      π_lvl V)
    (hA2 : AssumptionA2 lStar
      (uldBaseChainLaw (-glLatticeGrad (d₀ := 10) 2 (1 / 10) (1 / 2))
        (measurable_neg_glLatticeGrad 2 (1 / 10) (1 / 2)) (9 / 2) 3 σSeq hα0 hα1 lStar u₀)
      (uldFourCoupledKernel (-glLatticeGrad (d₀ := 10) 2 (1 / 10) (1 / 2))
        (measurable_neg_glLatticeGrad 2 (1 / 10) (1 / 2)) (9 / 2) 3 σSeq α))
    (hA3 : AssumptionA3 lStar
      (uldRegUnitKernel (-glLatticeGrad (d₀ := 10) 2 (1 / 10) (1 / 2))
        (measurable_neg_glLatticeGrad 2 (1 / 10) (1 / 2)) (9 / 2) 3 σSeq)
      dtilde)
    (hA4 : AssumptionA4 lStar
      (uldRegUnitKernel (-glLatticeGrad (d₀ := 10) 2 (1 / 10) (1 / 2))
        (measurable_neg_glLatticeGrad 2 (1 / 10) (1 / 2)) (9 / 2) 3 σSeq)
      π_lvl (underdampedGibbsMeasure (glLatticePotential (d₀ := 10) 2 (1 / 10) (1 / 2)) (9 / 2) 3)
      β₁)
    (hA5 : AssumptionA5Cross lStar
      (uldLevelChainLaw (-glLatticeGrad (d₀ := 10) 2 (1 / 10) (1 / 2))
        (measurable_neg_glLatticeGrad 2 (1 / 10) (1 / 2)) (9 / 2) 3 σSeq α lStar u₀ u₁)
      dtilde V β₂ ε)
    {Ψ : EuclideanSpace ℝ (GLLattice 10) → ℝ}
    (hΨ : IsBoundedLipschitz dtilde (fun u : PhaseSpace (GLLattice 10) ↦ Ψ u.1))
    (hΨ_odd : ∀ ψ : EuclideanSpace ℝ (GLLattice 10), Ψ (-ψ) = -Ψ ψ) :
    ∃ p : ℕ → ℝ, IsPositiveLevelPMF lStar p ∧
      let μ := uldMultilevelMeasure (-glLatticeGrad (d₀ := 10) 2 (1 / 10) (1 / 2))
        (measurable_neg_glLatticeGrad 2 (1 / 10) (1 / 2)) (9 / 2) 3 σSeq hα0 hα1 lStar p u₀ u₁
      IsProbabilityMeasure μ ∧
        ∀ {k m : ℕ}, k ≤ m →
          Integrable (timeAvgSingleTermEstimator lStar p
            (fun u : PhaseSpace (GLLattice 10) ↦ Ψ u.1) k m) μ ∧
          ∫ ω, timeAvgSingleTermEstimator lStar p
            (fun u : PhaseSpace (GLLattice 10) ↦ Ψ u.1) k m ω ∂μ = 0 ∧
          estimatorBias (timeAvgSingleTermEstimator lStar p
            (fun u : PhaseSpace (GLLattice 10) ↦ Ψ u.1) k m) 0 μ = 0 ∧
          MemLp (timeAvgSingleTermEstimator lStar p
            (fun u : PhaseSpace (GLLattice 10) ↦ Ψ u.1) k m) 2 μ := by
  have hT : (0 : ℝ) < 2 := by norm_num
  have hγ : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have hζ : (0 : ℝ) < 1 / 2 := by norm_num
  have hκ : (0 : ℝ) < 9 / 2 := by norm_num
  have hσ : (0 : ℝ) < 3 := by norm_num
  obtain ⟨p, hp, hprob_μ, hall⟩ :=
    alg1_uld_positionObservable_unbiased (glLatticePotential (d₀ := 10) 2 (1 / 10) (1 / 2))
      (-glLatticeGrad (d₀ := 10) 2 (1 / 10) (1 / 2))
      (measurable_neg_glLatticeGrad 2 (1 / 10) (1 / 2)) hκ hσ
      (integrable_positionGibbsDensity_glLatticePotential hT hγ hζ hκ hσ) hσSeq hα0 hα1 u₀ u₁
      hA1 hA2 hA3 hA4 hA5 hΨ
  have hzero : measureEval
      (positionGibbsMeasure (glLatticePotential (d₀ := 10) 2 (1 / 10) (1 / 2)) (9 / 2) 3) Ψ = 0 :=
    measureEval_odd_positionGibbsMeasure_zero
      (contDiff_glLatticePotential 2 (1 / 10) (1 / 2)).continuous
      (glLatticePotential_neg 2 (1 / 10) (1 / 2)) (9 / 2) 3 Ψ hΨ_odd
  exact ⟨p, hp, hprob_μ, fun {k m} hk ↦
    let ⟨hi, hexp, hbias, hmem⟩ := hall hk; ⟨hi, hzero ▸ hexp, hzero ▸ hbias, hmem⟩⟩

end PositionObservablesAndModels

end Papers.arxiv_2206_07202
