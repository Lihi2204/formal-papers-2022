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

public import PaperLib.Probability.Coupling.ConditionalMaximal
public import PaperLib.Probability.MonteCarlo.RheeGlynn.CoupledChain
public import Papers.arxiv_2206_07202.Defs

import TauCeti.Probability.Kernel.Composition.Power

/-!
# Conditional Maximal Couplings and Single-Level Coupled ULD Kernels for `arXiv:2206.07202`

Formalizes the two-target and four-target conditional-type maximal coupling framework, the
synchronous common-noise and final-step reflection-maximal coupled Euler–Maruyama Markov kernels,
their convex-combination kernel, lagged initialization, faithfulness, and single-level Glynn–Rhee
unbiasedness and finite-variance guarantees from Ruzayqat, Chada, and Jasra, *Unbiased Estimation
Using Underdamped Langevin Dynamics* (`arXiv:2206.07202`,
`ub_under_damped_06_10.tex`).

## Main declarations

* `Papers.arxiv_2206_07202.isCoupling_condMaximalCoupling`,
  `Papers.arxiv_2206_07202.condMaximalCoupling_setOf_snd_eq_pos`,
  `Papers.arxiv_2206_07202.fourTarget_condPairwiseCoupling_marginals`: conditional couplings.
* `Papers.arxiv_2206_07202.uldSyncStepsKernel`, `Papers.arxiv_2206_07202.uldSyncKernel`,
  `Papers.arxiv_2206_07202.uldSyncPreKernel`: synchronous common-noise kernels $\check{Q}_l$.
* `Papers.arxiv_2206_07202.uldStepReflectionKernel`,
  `Papers.arxiv_2206_07202.uldMaximalKernel`: reflection-maximal and $\check{P}_l$ kernels.
* `Papers.arxiv_2206_07202.uldCoupledKernel`, `Papers.arxiv_2206_07202.uldSingleLevelInit`,
  `Papers.arxiv_2206_07202.uldSingleLevelChainLaw`,
  `Papers.arxiv_2206_07202.singleLevel_unbiased_and_secondMoment`,
  `Papers.arxiv_2206_07202.singleLevel_timeAvg_unbiased_and_secondMoment`: mixture kernel
  $\check{K}_l$, lagged initialization $\overline{\nu}_l$, faithfulness, and single-level $L^2$
  unbiasedness under standard Lean axioms.

## Source correspondence

* `ub_under_damped_06_10.tex:299-313` (Section 2.3): Section 1.
* `ub_under_damped_06_10.tex:343-370, 924-956` (Section 2.4.2, Algorithms 2–3): Sections 2–4
  (`uldSyncKernel`,
  `uldMaximalKernel`, `uldCoupledKernel`).
* `ub_under_damped_06_10.tex:371-415` ($\overline{\nu}_l$, $\tau_l$): `uldSingleLevelInit`,
  `uldSingleLevelChainLaw`,
  `singleLevel_unbiased_and_secondMoment`, `singleLevel_timeAvg_unbiased_and_secondMoment`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_07202

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped ENNReal NNReal

/-! ### 1. Conditional-Type Maximal Coupling Framework -/

section ConditionalMaxCoupling
variable {X₁ X₂ Y : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y]
/-- Joint marginal preservation for two-target conditional maximal couplings. -/
theorem isCoupling_condMaximalCoupling {μCheck : Measure (X₁ × X₂)} [SFinite μCheck]
    {μ₁ : Measure X₁} {μ₂ : Measure X₂} {κ₁ : Kernel X₁ Y} [IsSFiniteKernel κ₁]
    {κ₂ : Kernel X₂ Y} [IsSFiniteKernel κ₂] {κBar : Kernel (X₁ × X₂) (Y × Y)}
    [IsSFiniteKernel κBar] (hμ : IsCoupling μCheck μ₁ μ₂)
    (hκ : ∀ p, IsMaximalCoupling (κBar p) (κ₁ p.1) (κ₂ p.2)) :
    IsCoupling (condCouplingMeasure μCheck κBar) (μ₁ ⊗ₘ κ₁) (μ₂ ⊗ₘ κ₂) :=
  isCoupling_condCouplingMeasure hμ fun p ↦ (hκ p).isCoupling
/-- Fiber-marginal preservation on $Y \times Y$ for two-target conditional maximal couplings. -/
theorem isCoupling_map_snd_condMaximalCoupling {μCheck : Measure (X₁ × X₂)} [SFinite μCheck]
    {μ₁ : Measure X₁} {μ₂ : Measure X₂} {κ₁ : Kernel X₁ Y} {κ₂ : Kernel X₂ Y}
    {κBar : Kernel (X₁ × X₂) (Y × Y)} [IsSFiniteKernel κBar] (hμ : IsCoupling μCheck μ₁ μ₂)
    (hκ : ∀ p, IsMaximalCoupling (κBar p) (κ₁ p.1) (κ₂ p.2)) :
    IsCoupling ((condCouplingMeasure μCheck κBar).map (Prod.map Prod.snd Prod.snd))
      (κ₁ ∘ₘ μ₁) (κ₂ ∘ₘ μ₂) :=
  isCoupling_map_snd_condCouplingMeasure hμ fun p ↦ (hκ p).isCoupling
/-- Exact $Y$-coordinate meeting probability of a two-target conditional maximal coupling. -/
theorem condMaximalCoupling_setOf_snd_eq [MeasurableEq Y] {μCheck : Measure (X₁ × X₂)}
    [SFinite μCheck] {κ₁ : Kernel X₁ Y} {κ₂ : Kernel X₂ Y} {κBar : Kernel (X₁ × X₂) (Y × Y)}
    [IsSFiniteKernel κBar] (hκ : ∀ p, IsMaximalCoupling (κBar p) (κ₁ p.1) (κ₂ p.2)) :
    condCouplingMeasure μCheck κBar {q | q.1.2 = q.2.2} =
      ∫⁻ p, (κ₁ p.1 ⊓ κ₂ p.2) univ ∂μCheck :=
  condCouplingMeasure_setOf_snd_eq_of_forall_isMaximalCoupling hκ
/-- Strict positivity of $Y$-coordinate meeting probability under conditional maximal coupling. -/
theorem condMaximalCoupling_setOf_snd_eq_pos [MeasurableEq Y] {μCheck : Measure (X₁ × X₂)}
    [SFinite μCheck] {κ₁ : Kernel X₁ Y} {κ₂ : Kernel X₂ Y} {κBar : Kernel (X₁ × X₂) (Y × Y)}
    [IsSFiniteKernel κBar] (hμ : μCheck ≠ 0)
    (hκ : ∀ p, IsMaximalCoupling (κBar p) (κ₁ p.1) (κ₂ p.2))
    (hoverlap : ∀ p : X₁ × X₂, 0 < (κ₁ p.1 ⊓ κ₂ p.2) univ) :
    0 < condCouplingMeasure μCheck κBar {q | q.1.2 = q.2.2} :=
  condCouplingMeasure_setOf_snd_eq_pos hμ fun p ↦ (hκ p).measure_diagonal ▸ hoverlap p
/-- Strict positivity of diagonal mass on the $Y \times Y$ fiber projection. -/
theorem map_snd_condMaximalCoupling_diagonal_pos [MeasurableEq Y] {μCheck : Measure (X₁ × X₂)}
    [SFinite μCheck] {κ₁ : Kernel X₁ Y} {κ₂ : Kernel X₂ Y} {κBar : Kernel (X₁ × X₂) (Y × Y)}
    [IsSFiniteKernel κBar] (hμ : μCheck ≠ 0)
    (hκ : ∀ p, IsMaximalCoupling (κBar p) (κ₁ p.1) (κ₂ p.2))
    (hoverlap : ∀ p : X₁ × X₂, 0 < (κ₁ p.1 ⊓ κ₂ p.2) univ) :
    0 < ((condCouplingMeasure μCheck κBar).map (Prod.map Prod.snd Prod.snd)) (diagonal Y) :=
  map_snd_condCouplingMeasure_diagonal_pos hμ fun p ↦ (hκ p).measure_diagonal ▸ hoverlap p
/-- Four-target extension preserving fine/coarse conditional couplings and all four marginals. -/
theorem fourTarget_condPairwiseCoupling_marginals {X₃ X₄ Y₁ Y₂ Y₃ Y₄ : Type*}
    [MeasurableSpace X₃] [MeasurableSpace X₄] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    [MeasurableSpace Y₃] [MeasurableSpace Y₄] {μCheck : Measure ((X₁ × X₂) × (X₃ × X₄))}
    [SFinite μCheck] {μCheckF : Measure (X₁ × X₂)} {μCheckC : Measure (X₃ × X₄)}
    {μ₁ : Measure X₁} {μ₂ : Measure X₂} {μ₃ : Measure X₃} {μ₄ : Measure X₄}
    {κ₁ : Kernel X₁ Y₁} [IsSFiniteKernel κ₁] {κ₂ : Kernel X₂ Y₂} [IsSFiniteKernel κ₂]
    {κ₃ : Kernel X₃ Y₃} [IsSFiniteKernel κ₃] {κ₄ : Kernel X₄ Y₄} [IsSFiniteKernel κ₄]
    {κBarF : Kernel (X₁ × X₂) (Y₁ × Y₂)} [IsSFiniteKernel κBarF]
    {κBarC : Kernel (X₃ × X₄) (Y₃ × Y₄)} [IsSFiniteKernel κBarC]
    {κBar : Kernel ((X₁ × X₂) × (X₃ × X₄)) ((Y₁ × Y₂) × (Y₃ × Y₄))} [IsSFiniteKernel κBar]
    (hμ : IsCoupling μCheck μCheckF μCheckC) (hF : IsCoupling μCheckF μ₁ μ₂)
    (hC : IsCoupling μCheckC μ₃ μ₄) (hκ : ∀ z, IsCoupling (κBar z) (κBarF z.1) (κBarC z.2))
    (hκF : ∀ p, IsCoupling (κBarF p) (κ₁ p.1) (κ₂ p.2))
    (hκC : ∀ q, IsCoupling (κBarC q) (κ₃ q.1) (κ₄ q.2)) :
    IsCoupling (condPairwiseCouplingMeasure μCheck κBar)
        (condCouplingMeasure μCheckF κBarF) (condCouplingMeasure μCheckC κBarC) ∧
      IsCoupling (condPairwiseCouplingMeasure μCheck κBar).fst (μ₁ ⊗ₘ κ₁) (μ₂ ⊗ₘ κ₂) ∧
      IsCoupling (condPairwiseCouplingMeasure μCheck κBar).snd (μ₃ ⊗ₘ κ₃) (μ₄ ⊗ₘ κ₄) :=
  ⟨isCoupling_condPairwiseCouplingMeasure hμ hκ,
    isCoupling_fst_condPairwiseCouplingMeasure hμ.fst_eq hF (fun z ↦ (hκ z).fst_eq) hκF,
    isCoupling_snd_condPairwiseCouplingMeasure hμ.snd_eq hC (fun z ↦ (hκ z).snd_eq) hκC⟩
end ConditionalMaxCoupling

/-! ### 2. Synchronous Common-Noise Multi-Step and Unit-Time Kernels -/

section SynchronousKernels
private lemma measurable_uldEulerTraj_uncurry {ι : Type*}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hb : Measurable b) (κ Δ σPos σ : ℝ) (N : ℕ) :
    Measurable (fun q : PhaseSpace ι × (ℕ → PhaseSpace ι) ↦
      uldEulerTraj b κ Δ σPos σ q.1 q.2 N) := by
  induction N with
  | zero =>
    exact (funext fun q ↦ uldEulerTraj_zero b κ Δ σPos σ q.1 q.2 :
      (fun q : PhaseSpace ι × (ℕ → PhaseSpace ι) ↦ uldEulerTraj b κ Δ σPos σ q.1 q.2 0) =
        Prod.fst) ▸ measurable_fst
  | succ k ih =>
    have heq : (fun q : PhaseSpace ι × (ℕ → PhaseSpace ι) ↦
        uldEulerTraj b κ Δ σPos σ q.1 q.2 (k + 1)) = fun q ↦
          uldEulerStep b κ Δ σPos σ (uldEulerTraj b κ Δ σPos σ q.1 q.2 k) (q.2 k) :=
      funext fun q ↦ uldEulerTraj_succ b κ Δ σPos σ q.1 q.2 k
    exact heq ▸ (measurable_uldEulerStep_uncurry hb κ Δ σPos σ).comp
      (ih.prodMk ((measurable_pi_apply k).comp measurable_snd))
private lemma measurable_uldSyncPairMap {ι : Type*}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hb : Measurable b) (κ Δ σPos σ : ℝ) (N : ℕ) :
    Measurable (fun q : (PhaseSpace ι × PhaseSpace ι) × (ℕ → PhaseSpace ι) ↦
      (uldEulerTraj b κ Δ σPos σ q.1.1 q.2 N, uldEulerTraj b κ Δ σPos σ q.1.2 q.2 N)) :=
  ((measurable_uldEulerTraj_uncurry hb κ Δ σPos σ N).comp
    (measurable_fst.fst.prodMk measurable_snd)).prodMk
    ((measurable_uldEulerTraj_uncurry hb κ Δ σPos σ N).comp
      (measurable_fst.snd.prodMk measurable_snd))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Common-noise synchronous $N$-step Euler–Maruyama coupling kernel on $\mathsf{U}^2$. -/
noncomputable def uldSyncStepsKernel (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (_hb : Measurable b) (κ Δ σPos σ : ℝ) (N : ℕ) :
    Kernel (PhaseSpace ι × PhaseSpace ι) (PhaseSpace ι × PhaseSpace ι) :=
  (((Kernel.id : Kernel (PhaseSpace ι × PhaseSpace ι) (PhaseSpace ι × PhaseSpace ι)) ×ₖ
    Kernel.const (PhaseSpace ι × PhaseSpace ι) (Measure.infinitePi fun _ : ℕ ↦
      (multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))).prod
        (multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))))).map
    (fun q ↦ (uldEulerTraj b κ Δ σPos σ q.1.1 q.2 N, uldEulerTraj b κ Δ σPos σ q.1.2 q.2 N)))
/-- Unit-time synchronous common-noise Euler–Maruyama coupling kernel $\check{Q}_l$. -/
noncomputable def uldSyncKernel (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : Measurable b)
    (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) :
    Kernel (PhaseSpace ι × PhaseSpace ι) (PhaseSpace ι × PhaseSpace ι) :=
  uldSyncStepsKernel b hb κ (dyadicStep l) (σSeq l) σ (2 ^ l)
/-- Pre-final synchronous common-noise kernel up to time $1 - \Delta_l$ ($2^l - 1$ steps). -/
noncomputable def uldSyncPreKernel (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable b) (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) :
    Kernel (PhaseSpace ι × PhaseSpace ι) (PhaseSpace ι × PhaseSpace ι) :=
  uldSyncStepsKernel b hb κ (dyadicStep l) (σSeq l) σ (2 ^ l - 1)

section SyncAPI
variable (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : Measurable b)
lemma uldSyncStepsKernel_def (κ Δ σPos σ : ℝ) (N : ℕ) :
    uldSyncStepsKernel b hb κ Δ σPos σ N =
      (((Kernel.id : Kernel (PhaseSpace ι × PhaseSpace ι) (PhaseSpace ι × PhaseSpace ι)) ×ₖ
        Kernel.const (PhaseSpace ι × PhaseSpace ι) (Measure.infinitePi fun _ : ℕ ↦
          (multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))).prod
            (multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))))).map
        (fun q ↦ (uldEulerTraj b κ Δ σPos σ q.1.1 q.2 N,
          uldEulerTraj b κ Δ σPos σ q.1.2 q.2 N))) := by rfl
@[simp] theorem uldSyncStepsKernel_apply (κ Δ σPos σ : ℝ) (N : ℕ)
    (p : PhaseSpace ι × PhaseSpace ι) :
    uldSyncStepsKernel b hb κ Δ σPos σ N p =
      (Measure.infinitePi fun _ : ℕ ↦ (multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))).prod
        (multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)))).map
        (fun ω ↦ (uldEulerTraj b κ Δ σPos σ p.1 ω N, uldEulerTraj b κ Δ σPos σ p.2 ω N)) := by
  have hm := measurable_uldSyncPairMap hb κ Δ σPos σ N
  rw [uldSyncStepsKernel_def, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]; rfl
instance instIsMarkovKernelUldSyncStepsKernel (κ Δ σPos σ : ℝ) (N : ℕ) :
    IsMarkovKernel (uldSyncStepsKernel b hb κ Δ σPos σ N) :=
  uldSyncStepsKernel_def b hb κ Δ σPos σ N ▸
    Kernel.IsMarkovKernel.map _ (measurable_uldSyncPairMap hb κ Δ σPos σ N)
lemma uldSyncKernel_def (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) :
    uldSyncKernel b hb κ σ σSeq l =
      uldSyncStepsKernel b hb κ (dyadicStep l) (σSeq l) σ (2 ^ l) := by rfl
instance instIsMarkovKernelUldSyncKernel (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) :
    IsMarkovKernel (uldSyncKernel b hb κ σ σSeq l) := by rw [uldSyncKernel_def]; infer_instance
lemma uldSyncPreKernel_def (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) :
    uldSyncPreKernel b hb κ σ σSeq l =
      uldSyncStepsKernel b hb κ (dyadicStep l) (σSeq l) σ (2 ^ l - 1) := by rfl
instance instIsMarkovKernelUldSyncPreKernel (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) :
    IsMarkovKernel (uldSyncPreKernel b hb κ σ σSeq l) := by
  rw [uldSyncPreKernel_def]; infer_instance
/-- Marginal coupling property of `uldSyncStepsKernel` for $\Delta \ge 0$. -/
theorem isCoupling_uldSyncStepsKernel (κ : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) (σPos σ : ℝ) (N : ℕ)
    (p : PhaseSpace ι × PhaseSpace ι) :
    IsCoupling (uldSyncStepsKernel b hb κ Δ σPos σ N p)
      ((uldStepKernel b hb κ Δ σPos σ ^ N) p.1) ((uldStepKernel b hb κ Δ σPos σ ^ N) p.2) := by
  rw [uldSyncStepsKernel_apply]
  exact isCoupling_map_prodMk_of_aemeasurable
    (measurable_uldEulerTraj hb κ Δ σPos σ p.1 N).aemeasurable
    (measurable_uldEulerTraj hb κ Δ σPos σ p.2 N).aemeasurable
    (map_uldEulerTraj_infinitePi_eq_pow_uldStepKernel b hb κ hΔ σPos σ p.1 N)
    (map_uldEulerTraj_infinitePi_eq_pow_uldStepKernel b hb κ hΔ σPos σ p.2 N)
/-- Marginal coupling property of $\check{Q}_l$ with respect to $K_l$. -/
theorem isCoupling_uldSyncKernel (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ)
    (p : PhaseSpace ι × PhaseSpace ι) :
    IsCoupling (uldSyncKernel b hb κ σ σSeq l p)
      (uldRegUnitKernel b hb κ σ σSeq l p.1) (uldRegUnitKernel b hb κ σ σSeq l p.2) := by
  rw [uldSyncKernel_def, uldRegUnitKernel_eq_pow, uldRegStepKernel_def]
  exact isCoupling_uldSyncStepsKernel b hb κ (dyadicStep_pos l).le (σSeq l) σ (2 ^ l) p
/-- Marginal coupling property of `uldSyncPreKernel` with respect to $P_l^{2^l-1}$. -/
theorem isCoupling_uldSyncPreKernel (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ)
    (p : PhaseSpace ι × PhaseSpace ι) :
    IsCoupling (uldSyncPreKernel b hb κ σ σSeq l p)
      ((uldRegStepKernel b hb κ σ σSeq l ^ (2 ^ l - 1)) p.1)
      ((uldRegStepKernel b hb κ σ σSeq l ^ (2 ^ l - 1)) p.2) := by
  rw [uldSyncPreKernel_def, uldRegStepKernel_def]
  exact isCoupling_uldSyncStepsKernel b hb κ (dyadicStep_pos l).le (σSeq l) σ (2 ^ l - 1) p
/-- Diagonal absorption of `uldSyncStepsKernel` at $(u, u)$ for $\Delta \ge 0$. -/
theorem uldSyncStepsKernel_self (κ : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) (σPos σ : ℝ) (N : ℕ)
    (u : PhaseSpace ι) :
    uldSyncStepsKernel b hb κ Δ σPos σ N (u, u) =
      ((uldStepKernel b hb κ Δ σPos σ ^ N) u).diagonalCoupling := by
  rw [uldSyncStepsKernel_apply]
  have hcomp : (fun ω : ℕ → PhaseSpace ι ↦
      (uldEulerTraj b κ Δ σPos σ u ω N, uldEulerTraj b κ Δ σPos σ u ω N)) =
      (fun x : PhaseSpace ι ↦ (x, x)) ∘ (fun ω ↦ uldEulerTraj b κ Δ σPos σ u ω N) := rfl
  rw [hcomp, ← Measure.map_map (measurable_id'.prodMk measurable_id')
    (measurable_uldEulerTraj hb κ Δ σPos σ u N),
    map_uldEulerTraj_infinitePi_eq_pow_uldStepKernel b hb κ hΔ σPos σ u N,
    (Measure.measurePreserving_diagonal _).map_eq]
/-- Diagonal absorption of $\check{Q}_l$ at $(u, u)$. -/
theorem uldSyncKernel_self (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) (u : PhaseSpace ι) :
    uldSyncKernel b hb κ σ σSeq l (u, u) =
      (uldRegUnitKernel b hb κ σ σSeq l u).diagonalCoupling := by
  rw [uldSyncKernel_def, uldRegUnitKernel_eq_pow, uldRegStepKernel_def]
  exact uldSyncStepsKernel_self b hb κ (dyadicStep_pos l).le (σSeq l) σ (2 ^ l) u
/-- Diagonal absorption of `uldSyncPreKernel` at $(u, u)$. -/
theorem uldSyncPreKernel_self (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) (u : PhaseSpace ι) :
    uldSyncPreKernel b hb κ σ σSeq l (u, u) =
      ((uldRegStepKernel b hb κ σ σSeq l ^ (2 ^ l - 1)) u).diagonalCoupling := by
  rw [uldSyncPreKernel_def, uldRegStepKernel_def]
  exact uldSyncStepsKernel_self b hb κ (dyadicStep_pos l).le (σSeq l) σ (2 ^ l - 1) u
/-- One-step synchronous coupling has zero meeting probability when the Euler drifts differ. -/
theorem uldSyncStepsKernel_one_diagonal_eq_zero_of_drift_ne (κ Δ σPos σ : ℝ)
    {u uTilde : PhaseSpace ι} (hne : uldEulerDrift b κ Δ u ≠ uldEulerDrift b κ Δ uTilde) :
    uldSyncStepsKernel b hb κ Δ σPos σ 1 (u, uTilde) (diagonal (PhaseSpace ι)) = 0 := by
  rw [uldSyncStepsKernel_apply, Measure.map_apply
    ((measurable_uldEulerTraj hb κ Δ σPos σ u 1).prodMk
      (measurable_uldEulerTraj hb κ Δ σPos σ uTilde 1)) measurableSet_diagonal]
  suffices h : (fun ω : ℕ → PhaseSpace ι ↦ (uldEulerTraj b κ Δ σPos σ u ω 1,
      uldEulerTraj b κ Δ σPos σ uTilde ω 1)) ⁻¹' diagonal (PhaseSpace ι) = ∅ by
    rw [h, measure_empty]
  ext ω; simp only [mem_preimage, mem_diagonal_iff, mem_empty_iff_false, iff_false,
    uldEulerTraj_succ, uldEulerTraj_zero, uldEulerStep_eq_add_smul]
  exact fun h ↦ hne (Prod.ext (add_right_cancel (congrArg Prod.fst h))
    (add_right_cancel (congrArg Prod.snd h)))
/-- Multi-step synchronous coupling has zero meeting probability for distinct states whenever
the Euler drift map is injective. -/
theorem uldSyncStepsKernel_diagonal_eq_zero_of_injective_drift (κ Δ σPos σ : ℝ) (N : ℕ)
    (hinj : Function.Injective (uldEulerDrift b κ Δ)) {u uTilde : PhaseSpace ι}
    (hne : u ≠ uTilde) :
    uldSyncStepsKernel b hb κ Δ σPos σ N (u, uTilde) (diagonal (PhaseSpace ι)) = 0 := by
  rw [uldSyncStepsKernel_apply, Measure.map_apply
    ((measurable_uldEulerTraj hb κ Δ σPos σ u N).prodMk
      (measurable_uldEulerTraj hb κ Δ σPos σ uTilde N)) measurableSet_diagonal]
  suffices h : (fun ω : ℕ → PhaseSpace ι ↦ (uldEulerTraj b κ Δ σPos σ u ω N,
      uldEulerTraj b κ Δ σPos σ uTilde ω N)) ⁻¹' diagonal (PhaseSpace ι) = ∅ by
    rw [h, measure_empty]
  ext ω; simp only [mem_preimage, mem_diagonal_iff, mem_empty_iff_false, iff_false]
  induction N with
  | zero => simpa [uldEulerTraj_zero] using hne
  | succ k ih =>
    rw [uldEulerTraj_succ, uldEulerTraj_succ, uldEulerStep_eq_add_smul, uldEulerStep_eq_add_smul]
    exact fun h ↦ ih (hinj (Prod.ext (add_right_cancel (congrArg Prod.fst h))
      (add_right_cancel (congrArg Prod.snd h))))
/-- Unit-time synchronous kernel $\check{Q}_l$ has zero meeting probability for $u \ne \tilde{u}$
whenever the level-$l$ Euler drift map is injective. -/
theorem uldSyncKernel_diagonal_eq_zero_of_injective_drift (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ)
    (hinj : Function.Injective (uldEulerDrift b κ (dyadicStep l))) {u uTilde : PhaseSpace ι}
    (hne : u ≠ uTilde) :
    uldSyncKernel b hb κ σ σSeq l (u, uTilde) (diagonal (PhaseSpace ι)) = 0 :=
  uldSyncStepsKernel_diagonal_eq_zero_of_injective_drift b hb κ (dyadicStep l) (σSeq l) σ (2 ^ l)
    hinj hne
end SyncAPI
end SynchronousKernels

/-! ### 3. One-Step Reflection-Maximal Coupling and Conditional Maximal Kernel -/

section ReflectionAndMaximalKernels
private lemma isMaximalCoupling_map_measurableEquiv {X Y : Type*} [MeasurableSpace X]
    [MeasurableEq X] [MeasurableSpace Y] [MeasurableEq Y] (e : X ≃ᵐ Y) {π : Measure (X × X)}
    {μ₁ μ₂ : Measure X} [IsFiniteMeasure μ₁] (hπ : IsMaximalCoupling π μ₁ μ₂) :
    IsMaximalCoupling (π.map (Prod.map e e)) (μ₁.map e) (μ₂.map e) := by
  have hc := hπ.isCoupling.map e.measurable e.measurable
  have : IsFiniteMeasure (μ₁.map e) := Measure.isFiniteMeasure_map μ₁ e
  rw [isMaximalCoupling_iff_forall_isCoupling_le hc]; intro σ hσ
  have hσ_back : IsCoupling (σ.map (Prod.map e.symm e.symm)) μ₁ μ₂ := by
    have hmap := hσ.map e.symm.measurable e.symm.measurable
    rwa [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id,
      Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id] at hmap
  have hle := (isMaximalCoupling_iff_forall_isCoupling_le hπ.isCoupling).mp hπ _ hσ_back
  have hpre_e : Prod.map e e ⁻¹' diagonal Y = diagonal X := by ext q; simp [e.injective.eq_iff]
  have hpre_s : Prod.map e.symm e.symm ⁻¹' diagonal X = diagonal Y := by
    ext q; simp [e.symm.injective.eq_iff]
  rw [Measure.map_apply (e.measurable.prodMap e.measurable) measurableSet_diagonal, hpre_e]
  rwa [Measure.map_apply (e.symm.measurable.prodMap e.symm.measurable) measurableSet_diagonal,
    hpre_s] at hle

private lemma bind_diagonalCoupling_eq_diagonalCoupling {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure X) (κ : Kernel (X × X) (Y × Y)) (K : Kernel X Y)
    (hdiag : ∀ x : X, κ (x, x) = (K x).diagonalCoupling) :
    κ ∘ₘ μ.diagonalCoupling = (K ∘ₘ μ).diagonalCoupling := by
  ext s hs
  rw [Measure.bind_apply hs κ.aemeasurable, ← (Measure.measurePreserving_diagonal μ).map_eq,
    lintegral_map (κ.measurable_coe hs) (measurable_id'.prodMk measurable_id')]
  have hcongr : (fun x : X ↦ κ (x, x) s) = fun x ↦ K x ((fun z ↦ (z, z)) ⁻¹' s) := by
    ext x; rw [hdiag x, Measure.diagonalCoupling_apply _ hs]; rfl
  rw [hcongr, ← Measure.bind_apply (hs.preimage (measurable_id'.prodMk measurable_id'))
    K.aemeasurable, Measure.diagonalCoupling_apply _ hs]; rfl

variable {ι : Type*} [Fintype ι]
/-- One-step phase-space reflection-maximal Gaussian coupling kernel. -/
noncomputable def uldStepReflectionKernel (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable b) (κ Δ σPos σ : ℝ) :
    Kernel (PhaseSpace ι × PhaseSpace ι) (PhaseSpace ι × PhaseSpace ι) :=
  ((reflectionMaximalKernel (uldNoiseScaleCLE ι Δ σPos σ)).comap
    (Prod.map (phaseEquivSum ι ∘ uldEulerDrift b κ Δ) (phaseEquivSum ι ∘ uldEulerDrift b κ Δ))
    (((phaseEquivSum ι).continuous.measurable.comp (measurable_uldEulerDrift hb κ Δ)).prodMap
      ((phaseEquivSum ι).continuous.measurable.comp (measurable_uldEulerDrift hb κ Δ)))).map
    (Prod.map (phaseEquivSum ι).symm (phaseEquivSum ι).symm)

section StepReflectionBasic
variable (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : Measurable b)
lemma uldStepReflectionKernel_def (κ Δ σPos σ : ℝ) :
    uldStepReflectionKernel b hb κ Δ σPos σ =
      ((reflectionMaximalKernel (uldNoiseScaleCLE ι Δ σPos σ)).comap
        (Prod.map (phaseEquivSum ι ∘ uldEulerDrift b κ Δ) (phaseEquivSum ι ∘ uldEulerDrift b κ Δ))
        (((phaseEquivSum ι).continuous.measurable.comp (measurable_uldEulerDrift hb κ Δ)).prodMap
          ((phaseEquivSum ι).continuous.measurable.comp (measurable_uldEulerDrift hb κ Δ)))).map
        (Prod.map (phaseEquivSum ι).symm (phaseEquivSum ι).symm) := by rfl
@[simp] theorem uldStepReflectionKernel_apply (κ Δ σPos σ : ℝ) (p : PhaseSpace ι × PhaseSpace ι) :
    uldStepReflectionKernel b hb κ Δ σPos σ p =
      (reflectionMaximalKernel (uldNoiseScaleCLE ι Δ σPos σ)
        (phaseEquivSum ι (uldEulerDrift b κ Δ p.1),
          phaseEquivSum ι (uldEulerDrift b κ Δ p.2))).map
        (Prod.map (phaseEquivSum ι).symm (phaseEquivSum ι).symm) := by
  rw [uldStepReflectionKernel_def, Kernel.map_apply _
    ((phaseEquivSum ι).symm.continuous.measurable.prodMap
      (phaseEquivSum ι).symm.continuous.measurable), Kernel.comap_apply]; rfl
instance instIsMarkovKernelUldStepReflectionKernel (κ Δ σPos σ : ℝ) :
    IsMarkovKernel (uldStepReflectionKernel b hb κ Δ σPos σ) := by
  refine ⟨fun p ↦ ?_⟩; rw [uldStepReflectionKernel_apply]
  exact (Measure.isProbabilityMeasure_map_iff
    ((phaseEquivSum ι).symm.continuous.measurable.prodMap
      (phaseEquivSum ι).symm.continuous.measurable).aemeasurable).mpr inferInstance
/-- Strict positivity of one-step meeting probability of `uldStepReflectionKernel`. -/
theorem uldStepReflectionKernel_diagonal_pos (κ Δ σPos σ : ℝ) (p : PhaseSpace ι × PhaseSpace ι) :
    0 < uldStepReflectionKernel b hb κ Δ σPos σ p (diagonal (PhaseSpace ι)) := by
  have hm : Measurable ((phaseEquivSum ι).symm : EuclideanSpace ℝ (ι ⊕ ι) → PhaseSpace ι) :=
    (phaseEquivSum ι).symm.continuous.measurable
  rw [uldStepReflectionKernel_apply, Measure.map_apply (hm.prodMap hm) measurableSet_diagonal]
  have hpre : Prod.map (phaseEquivSum ι).symm (phaseEquivSum ι).symm ⁻¹'
      diagonal (PhaseSpace ι) = diagonal (EuclideanSpace ℝ (ι ⊕ ι)) := by
    ext q; simp [(phaseEquivSum ι).symm.injective.eq_iff]
  rw [hpre]
  exact reflectionMaximalKernel_diagonal_pos (uldNoiseScaleCLE ι Δ σPos σ)
    (phaseEquivSum ι (uldEulerDrift b κ Δ p.1)) (phaseEquivSum ι (uldEulerDrift b κ Δ p.2))
end StepReflectionBasic

variable [DecidableEq ι]
/-- Unit-time conditional maximal coupling kernel $\check{P}_l$. -/
noncomputable def uldMaximalKernel (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable b) (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) :
    Kernel (PhaseSpace ι × PhaseSpace ι) (PhaseSpace ι × PhaseSpace ι) :=
  uldStepReflectionKernel b hb κ (dyadicStep l) (σSeq l) σ ∘ₖ uldSyncPreKernel b hb κ σ σSeq l

section MaximalAPI
variable (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : Measurable b)
private lemma uldStepKernel_eq_map_phaseEquivSum_symm (κ : ℝ) {Δ σPos σ : ℝ}
    (hΔ : 0 < Δ) (hσPos : 0 < σPos) (hσ : 0 < σ) (u : PhaseSpace ι) :
    uldStepKernel b hb κ Δ σPos σ u =
      ((stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))).map
        (fun ξ ↦ phaseEquivSum ι (uldEulerDrift b κ Δ u) +
          uldNoiseScaleCLE ι Δ σPos σ ξ)).map (phaseEquivSum ι).symm := by
  rw [← map_phaseEquivSum_uldStepKernel_eq_map_stdGaussian b hb κ hΔ hσPos hσ u,
    Measure.map_map (phaseEquivSum ι).symm.continuous.measurable
      (phaseEquivSum ι).continuous.measurable]
  rw [show (phaseEquivSum ι).symm ∘ phaseEquivSum ι = id from
    funext (phaseEquivSum ι).symm_apply_apply, Measure.map_id]
/-- Maximal coupling optimality of `uldStepReflectionKernel` ($\Delta, \sigma_{\mathrm{pos}},
\sigma > 0$). -/
theorem isMaximalCoupling_uldStepReflectionKernel (κ : ℝ) {Δ σPos σ : ℝ} (hΔ : 0 < Δ)
    (hσPos : 0 < σPos) (hσ : 0 < σ) (p : PhaseSpace ι × PhaseSpace ι) :
    IsMaximalCoupling (uldStepReflectionKernel b hb κ Δ σPos σ p)
      (uldStepKernel b hb κ Δ σPos σ p.1) (uldStepKernel b hb κ Δ σPos σ p.2) := by
  let e : EuclideanSpace ℝ (ι ⊕ ι) ≃ᵐ PhaseSpace ι :=
    (phaseEquivSum ι).symm.toHomeomorph.toMeasurableEquiv
  rw [uldStepReflectionKernel_apply,
    uldStepKernel_eq_map_phaseEquivSum_symm b hb κ hΔ hσPos hσ p.1,
    uldStepKernel_eq_map_phaseEquivSum_symm b hb κ hΔ hσPos hσ p.2]
  exact isMaximalCoupling_map_measurableEquiv e
    (isMaximalCoupling_reflectionMaximalKernel (uldNoiseScaleCLE ι Δ σPos σ)
      (phaseEquivSum ι (uldEulerDrift b κ Δ p.1)) (phaseEquivSum ι (uldEulerDrift b κ Δ p.2)))
/-- Marginal coupling corollary for `uldStepReflectionKernel`. -/
theorem isCoupling_uldStepReflectionKernel (κ : ℝ) {Δ σPos σ : ℝ} (hΔ : 0 < Δ)
    (hσPos : 0 < σPos) (hσ : 0 < σ) (p : PhaseSpace ι × PhaseSpace ι) :
    IsCoupling (uldStepReflectionKernel b hb κ Δ σPos σ p)
      (uldStepKernel b hb κ Δ σPos σ p.1) (uldStepKernel b hb κ Δ σPos σ p.2) :=
  (isMaximalCoupling_uldStepReflectionKernel b hb κ hΔ hσPos hσ p).isCoupling
/-- Diagonal absorption of `uldStepReflectionKernel` at $(u, u)$. -/
theorem uldStepReflectionKernel_self (κ : ℝ) {Δ σPos σ : ℝ} (hΔ : 0 < Δ) (hσPos : 0 < σPos)
    (hσ : 0 < σ) (u : PhaseSpace ι) :
    uldStepReflectionKernel b hb κ Δ σPos σ (u, u) =
      (uldStepKernel b hb κ Δ σPos σ u).diagonalCoupling := by
  set μ := (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))).map
    (fun ξ ↦ phaseEquivSum ι (uldEulerDrift b κ Δ u) + uldNoiseScaleCLE ι Δ σPos σ ξ)
  have hm : Measurable ((phaseEquivSum ι).symm : EuclideanSpace ℝ (ι ⊕ ι) → PhaseSpace ι) :=
    (phaseEquivSum ι).symm.continuous.measurable
  rw [uldStepReflectionKernel_apply, reflectionMaximalKernel_self,
    uldStepKernel_eq_map_phaseEquivSum_symm b hb κ hΔ hσPos hσ u,
    ← (Measure.measurePreserving_diagonal μ).map_eq,
    ← (Measure.measurePreserving_diagonal (μ.map (phaseEquivSum ι).symm)).map_eq,
    Measure.map_map (hm.prodMap hm) (measurable_id'.prodMk measurable_id'),
    Measure.map_map (measurable_id'.prodMk measurable_id') hm]; rfl
lemma uldMaximalKernel_def (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) :
    uldMaximalKernel b hb κ σ σSeq l =
      uldStepReflectionKernel b hb κ (dyadicStep l) (σSeq l) σ ∘ₖ
        uldSyncPreKernel b hb κ σ σSeq l := by rfl
theorem uldMaximalKernel_apply (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ)
    (p : PhaseSpace ι × PhaseSpace ι) :
    uldMaximalKernel b hb κ σ σSeq l p =
      uldStepReflectionKernel b hb κ (dyadicStep l) (σSeq l) σ ∘ₘ
        uldSyncPreKernel b hb κ σ σSeq l p := by rw [uldMaximalKernel_def, Kernel.comp_apply]
instance instIsMarkovKernelUldMaximalKernel (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ) :
    IsMarkovKernel (uldMaximalKernel b hb κ σ σSeq l) := by
  rw [uldMaximalKernel_def]; infer_instance
/-- Realization of $\check{P}_l(p, \cdot)$ as the fiber marginal of `condCouplingMeasure`. -/
theorem uldMaximalKernel_eq_map_snd_condCouplingMeasure (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ)
    (p : PhaseSpace ι × PhaseSpace ι) :
    uldMaximalKernel b hb κ σ σSeq l p =
      (condCouplingMeasure (uldSyncPreKernel b hb κ σ σSeq l p)
        (uldStepReflectionKernel b hb κ (dyadicStep l) (σSeq l) σ)).map
        (Prod.map Prod.snd Prod.snd) := by
  rw [map_snd_condCouplingMeasure, uldMaximalKernel_apply]
private lemma comp_pow_sub_one_uldRegStepKernel (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ)
    (u : PhaseSpace ι) :
    uldRegStepKernel b hb κ σ σSeq l ∘ₘ ((uldRegStepKernel b hb κ σ σSeq l ^ (2 ^ l - 1)) u) =
      uldRegUnitKernel b hb κ σ σSeq l u := by
  let P_l := uldRegStepKernel b hb κ σ σSeq l
  have hpow : P_l ∘ₖ (P_l ^ (2 ^ l - 1)) = P_l ^ (2 ^ l) := by
    rw [← Nat.sub_add_cancel (Nat.one_le_two_pow (n := l))]
    exact (pow_succ' P_l (2 ^ l - 1)).symm
  rw [← Kernel.comp_apply P_l (P_l ^ (2 ^ l - 1)) u, hpow, ← uldRegUnitKernel_eq_pow]
/-- Marginal coupling property of $\check{P}_l$ with respect to $K_l$ ($\sigma, \sigma_l > 0$). -/
theorem isCoupling_uldMaximalKernel (κ : ℝ) {σ : ℝ} (hσ : 0 < σ) {σSeq : ℕ → ℝ} {l : ℕ}
    (hσl : 0 < σSeq l) (p : PhaseSpace ι × PhaseSpace ι) :
    IsCoupling (uldMaximalKernel b hb κ σ σSeq l p)
      (uldRegUnitKernel b hb κ σ σSeq l p.1) (uldRegUnitKernel b hb κ σ σSeq l p.2) := by
  rw [uldMaximalKernel_apply, ← comp_pow_sub_one_uldRegStepKernel b hb κ σ σSeq l p.1,
    ← comp_pow_sub_one_uldRegStepKernel b hb κ σ σSeq l p.2]
  refine isCoupling_comp_of_forall_isCoupling
    (isCoupling_uldSyncPreKernel b hb κ σ σSeq l p) fun q ↦ ?_
  rw [uldRegStepKernel_def]
  exact isCoupling_uldStepReflectionKernel b hb κ (dyadicStep_pos l) hσl hσ q
/-- Diagonal absorption of $\check{P}_l$ at $(u, u)$ for $\sigma, \sigma_l > 0$. -/
theorem uldMaximalKernel_self (κ : ℝ) {σ : ℝ} (hσ : 0 < σ) {σSeq : ℕ → ℝ} {l : ℕ}
    (hσl : 0 < σSeq l) (u : PhaseSpace ι) :
    uldMaximalKernel b hb κ σ σSeq l (u, u) =
      (uldRegUnitKernel b hb κ σ σSeq l u).diagonalCoupling := by
  rw [uldMaximalKernel_apply, uldSyncPreKernel_self,
    ← comp_pow_sub_one_uldRegStepKernel b hb κ σ σSeq l u]
  refine bind_diagonalCoupling_eq_diagonalCoupling _ _ _ fun x ↦ ?_
  rw [uldRegStepKernel_def]; exact uldStepReflectionKernel_self b hb κ (dyadicStep_pos l) hσl hσ x
/-- State-independent positive meeting probability of $\check{P}_l$ for every $p$. -/
theorem uldMaximalKernel_diagonal_pos (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ)
    (p : PhaseSpace ι × PhaseSpace ι) :
    0 < uldMaximalKernel b hb κ σ σSeq l p (diagonal (PhaseSpace ι)) := by
  rw [uldMaximalKernel_eq_map_snd_condCouplingMeasure]
  exact map_snd_condCouplingMeasure_diagonal_pos (IsProbabilityMeasure.ne_zero _)
    (uldStepReflectionKernel_diagonal_pos b hb κ (dyadicStep l) (σSeq l) σ)
end MaximalAPI
end ReflectionAndMaximalKernels

/-! ### 4. Mixture Kernel, Lagged Initialization, Faithfulness, and Single-Level Estimators -/

section SingleLevelMixtureAndUnbiasedness
/-- Scalar multiplication of a measurable kernel by a weight $c \in [0, \infty]$. -/
noncomputable def kernelSMul {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : ℝ≥0∞) (κ : Kernel X Y) : Kernel X Y where
  toFun x := c • κ x
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp_rw [smul_apply, smul_eq_mul]; exact (κ.measurable_coe hs).const_mul c
@[simp] lemma kernelSMul_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : ℝ≥0∞) (κ : Kernel X Y) (x : X) : kernelSMul c κ x = c • κ x := by rfl
private lemma ofReal_add_ofReal_one_sub {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ENNReal.ofReal α + ENNReal.ofReal (1 - α) = 1 := by
  rw [← ENNReal.ofReal_add hα0 (sub_nonneg.mpr hα1), add_sub_cancel, ENNReal.ofReal_one]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Single-level mixture kernel $\check{K}_l = \alpha \check{Q}_l + (1 - \alpha)\check{P}_l$. -/
noncomputable def uldCoupledKernel (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable b) (κ σ : ℝ) (σSeq : ℕ → ℝ) (α : ℝ) (l : ℕ) :
    Kernel (PhaseSpace ι × PhaseSpace ι) (PhaseSpace ι × PhaseSpace ι) :=
  kernelSMul (ENNReal.ofReal α) (uldSyncKernel b hb κ σ σSeq l) +
    kernelSMul (ENNReal.ofReal (1 - α)) (uldMaximalKernel b hb κ σ σSeq l)
/-- One-step lagged initial coupling measure $\overline{\nu}_l$. -/
noncomputable def uldSingleLevelInit (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable b) (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ)
    (νCheck : Measure (PhaseSpace ι × PhaseSpace ι)) : Measure (PhaseSpace ι × PhaseSpace ι) :=
  laggedCoupledInit νCheck (uldRegUnitKernel b hb κ σ σSeq l)

section MixtureAPI
variable (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : Measurable b)
lemma uldCoupledKernel_def (κ σ : ℝ) (σSeq : ℕ → ℝ) (α : ℝ) (l : ℕ) :
    uldCoupledKernel b hb κ σ σSeq α l =
      kernelSMul (ENNReal.ofReal α) (uldSyncKernel b hb κ σ σSeq l) +
        kernelSMul (ENNReal.ofReal (1 - α)) (uldMaximalKernel b hb κ σ σSeq l) := by rfl
@[simp] theorem uldCoupledKernel_apply (κ σ : ℝ) (σSeq : ℕ → ℝ) (α : ℝ) (l : ℕ)
    (p : PhaseSpace ι × PhaseSpace ι) :
    uldCoupledKernel b hb κ σ σSeq α l p =
      ENNReal.ofReal α • uldSyncKernel b hb κ σ σSeq l p +
        ENNReal.ofReal (1 - α) • uldMaximalKernel b hb κ σ σSeq l p := by rfl
/-- For $\alpha \in [0, 1]$, `uldCoupledKernel` is a Markov kernel. -/
theorem isMarkovKernel_uldCoupledKernel (κ σ : ℝ) (σSeq : ℕ → ℝ) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (l : ℕ) : IsMarkovKernel (uldCoupledKernel b hb κ σ σSeq α l) := by
  refine ⟨fun p ↦ ⟨?_⟩⟩
  rw [uldCoupledKernel_apply, FunLike.coe_add, Pi.add_apply, smul_apply, smul_apply,
    measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ofReal_add_ofReal_one_sub hα0 hα1]
/-- Marginal coupling property of $\check{K}_l$ with respect to $K_l$. -/
theorem isCoupling_uldCoupledKernel (κ : ℝ) {σ : ℝ} (hσ : 0 < σ) {σSeq : ℕ → ℝ} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {l : ℕ} (hσl : 0 < σSeq l) (p : PhaseSpace ι × PhaseSpace ι) :
    IsCoupling (uldCoupledKernel b hb κ σ σSeq α l p)
      (uldRegUnitKernel b hb κ σ σSeq l p.1) (uldRegUnitKernel b hb κ σ σSeq l p.2) := by
  rw [uldCoupledKernel_apply]
  have hsum := ((isCoupling_uldSyncKernel b hb κ σ σSeq l p).smul (ENNReal.ofReal α)).add
    ((isCoupling_uldMaximalKernel b hb κ hσ hσl p).smul (ENNReal.ofReal (1 - α)))
  rwa [← add_smul, ofReal_add_ofReal_one_sub hα0 hα1, one_smul,
    ← add_smul, ofReal_add_ofReal_one_sub hα0 hα1, one_smul] at hsum
/-- Diagonal absorption of $\check{K}_l$ at $(u, u)$. -/
theorem uldCoupledKernel_self (κ : ℝ) {σ : ℝ} (hσ : 0 < σ) {σSeq : ℕ → ℝ} {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {l : ℕ} (hσl : 0 < σSeq l) (u : PhaseSpace ι) :
    uldCoupledKernel b hb κ σ σSeq α l (u, u) =
      (uldRegUnitKernel b hb κ σ σSeq l u).diagonalCoupling := by
  rw [uldCoupledKernel_apply, uldSyncKernel_self, uldMaximalKernel_self b hb κ hσ hσl u,
    ← add_smul, ofReal_add_ofReal_one_sub hα0 hα1, one_smul]
/-- State-independent positive meeting probability of $\check{K}_l$ whenever $\alpha < 1$. -/
theorem uldCoupledKernel_diagonal_pos (κ σ : ℝ) (σSeq : ℕ → ℝ) {α : ℝ} (hα1 : α < 1) (l : ℕ)
    (p : PhaseSpace ι × PhaseSpace ι) :
    0 < uldCoupledKernel b hb κ σ σSeq α l p (diagonal (PhaseSpace ι)) := by
  rw [uldCoupledKernel_apply, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul]
  exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr hα1)).ne'
    (uldMaximalKernel_diagonal_pos b hb κ σ σSeq l p).ne') le_add_self
lemma uldSingleLevelInit_def (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ)
    (νCheck : Measure (PhaseSpace ι × PhaseSpace ι)) : uldSingleLevelInit b hb κ σ σSeq l νCheck =
      laggedCoupledInit νCheck (uldRegUnitKernel b hb κ σ σSeq l) := by rfl
instance instSFiniteUldSingleLevelInit (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ)
    (νCheck : Measure (PhaseSpace ι × PhaseSpace ι)) [SFinite νCheck] :
    SFinite (uldSingleLevelInit b hb κ σ σSeq l νCheck) := by
  rw [uldSingleLevelInit_def]; infer_instance
instance instIsProbabilityMeasureUldSingleLevelInit (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ)
    (νCheck : Measure (PhaseSpace ι × PhaseSpace ι)) [IsProbabilityMeasure νCheck] :
    IsProbabilityMeasure (uldSingleLevelInit b hb κ σ σSeq l νCheck) := by
  rw [uldSingleLevelInit_def]; infer_instance
/-- Explicit integral representation of $\overline{\nu}_l(s)$ against $\check{\nu}_l$. -/
theorem uldSingleLevelInit_apply (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ)
    (νCheck : Measure (PhaseSpace ι × PhaseSpace ι))
    {s : Set (PhaseSpace ι × PhaseSpace ι)} (hs : MeasurableSet s) :
    uldSingleLevelInit b hb κ σ σSeq l νCheck s =
      ∫⁻ p, ((uldRegUnitKernel b hb κ σ σSeq l p.1).prod (Measure.dirac p.2)) s ∂νCheck := by
  rw [uldSingleLevelInit_def, laggedCoupledInit_def,
    Measure.bind_apply hs (Kernel.aemeasurable _)]
  exact lintegral_congr fun p ↦ by rw [Kernel.parallelComp_apply, Kernel.id_apply]
/-- Whenever $\check{\nu}_l$ couples $(\nu_l, \nu_l)$, $\overline{\nu}_l$ couples
$(\nu_l K_l, \nu_l)$. -/
theorem isCoupling_uldSingleLevelInit (κ σ : ℝ) (σSeq : ℕ → ℝ) (l : ℕ)
    {νCheck : Measure (PhaseSpace ι × PhaseSpace ι)} {ν : Measure (PhaseSpace ι)}
    (hν : IsCoupling νCheck ν ν) :
    IsCoupling (uldSingleLevelInit b hb κ σ σSeq l νCheck)
      (uldRegUnitKernel b hb κ σ σSeq l ∘ₘ ν) ν :=
  uldSingleLevelInit_def b hb κ σ σSeq l νCheck ▸
    isCoupling_laggedCoupledInit hν (uldRegUnitKernel b hb κ σ σSeq l)
end MixtureAPI

/-- Path-space law of the single-level coupled Markov chain initialized at $\overline{\nu}_l$. -/
noncomputable def uldSingleLevelChainLaw (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable b) (κ σ : ℝ) (σSeq : ℕ → ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (l : ℕ) (νCheck : Measure (PhaseSpace ι × PhaseSpace ι)) :
    Measure (ℕ → PhaseSpace ι × PhaseSpace ι) :=
  @markovChainLaw _ _ (uldSingleLevelInit b hb κ σ σSeq l νCheck)
    (uldCoupledKernel b hb κ σ σSeq α l) (isMarkovKernel_uldCoupledKernel b hb κ σ σSeq hα0 hα1 l)
section ChainLawAndEstimators
variable (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : Measurable b)
lemma uldSingleLevelChainLaw_def (κ σ : ℝ) (σSeq : ℕ → ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (l : ℕ) (νCheck : Measure (PhaseSpace ι × PhaseSpace ι)) :
    uldSingleLevelChainLaw b hb κ σ σSeq hα0 hα1 l νCheck =
      @markovChainLaw _ _ (uldSingleLevelInit b hb κ σ σSeq l νCheck)
        (uldCoupledKernel b hb κ σ σSeq α l)
        (isMarkovKernel_uldCoupledKernel b hb κ σ σSeq hα0 hα1 l) := by rfl
instance instIsProbabilityMeasureUldSingleLevelChainLaw (κ σ : ℝ) (σSeq : ℕ → ℝ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (l : ℕ) (νCheck : Measure (PhaseSpace ι × PhaseSpace ι))
    [IsProbabilityMeasure νCheck] :
    IsProbabilityMeasure (uldSingleLevelChainLaw b hb κ σ σSeq hα0 hα1 l νCheck) := by
  let _ := isMarkovKernel_uldCoupledKernel b hb κ σ σSeq hα0 hα1 l
  rw [uldSingleLevelChainLaw_def]; infer_instance
/-- Faithfulness of any coupled Markov chain evolving under `uldCoupledKernel`. -/
theorem isFaithfulPair_markovChainLaw_uldCoupledKernel (κ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {σSeq : ℕ → ℝ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {l : ℕ} (hσl : 0 < σSeq l)
    (ρ : Measure (PhaseSpace ι × PhaseSpace ι)) [SFinite ρ] :
    IsFaithfulPair (fun n ω ↦ (ω n).1) (fun n ω ↦ (ω n).2)
      (@markovChainLaw _ _ ρ (uldCoupledKernel b hb κ σ σSeq α l)
        (isMarkovKernel_uldCoupledKernel b hb κ σ σSeq hα0 hα1 l)) := by
  let _ := isMarkovKernel_uldCoupledKernel b hb κ σ σSeq hα0 hα1 l
  exact isFaithfulPair_markovChainLaw_of_diagonalCoupling ρ
    (uldCoupledKernel_self b hb κ hσ hα0 hα1 hσl)
/-- Faithfulness of the single-level coupled chain initialized at $\overline{\nu}_l$. -/
theorem isFaithfulPair_uldSingleLevelChainLaw (κ : ℝ) {σ : ℝ} (hσ : 0 < σ) {σSeq : ℕ → ℝ}
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {l : ℕ} (hσl : 0 < σSeq l)
    (νCheck : Measure (PhaseSpace ι × PhaseSpace ι)) [SFinite νCheck] :
    IsFaithfulPair (fun n ω ↦ (ω n).1) (fun n ω ↦ (ω n).2)
      (uldSingleLevelChainLaw b hb κ σ σSeq hα0 hα1 l νCheck) :=
  uldSingleLevelChainLaw_def b hb κ σ σSeq hα0 hα1 l νCheck ▸
    isFaithfulPair_markovChainLaw_uldCoupledKernel b hb κ hσ hα0 hα1 hσl _
/-- Marginal laws of the single-level coupled chain ($U_{n,l} \sim \nu_l K_l^{n+1}$,
$\tilde{U}_{n,l} \sim \nu_l K_l^n$). -/
theorem uldSingleLevelChainLaw_marginals (κ : ℝ) {σ : ℝ} (hσ : 0 < σ) {σSeq : ℕ → ℝ} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {l : ℕ} (hσl : 0 < σSeq l)
    {νCheck : Measure (PhaseSpace ι × PhaseSpace ι)} {ν : Measure (PhaseSpace ι)}
    (hν : IsCoupling νCheck ν ν) (n : ℕ) :
    (uldSingleLevelChainLaw b hb κ σ σSeq hα0 hα1 l νCheck).map (fun ω ↦ (ω n).1) =
        (uldRegUnitKernel b hb κ σ σSeq l ^ (n + 1)) ∘ₘ ν ∧
      (uldSingleLevelChainLaw b hb κ σ σSeq hα0 hα1 l νCheck).map (fun ω ↦ (ω n).2) =
        (uldRegUnitKernel b hb κ σ σSeq l ^ n) ∘ₘ ν := by
  let _ := isMarkovKernel_uldCoupledKernel b hb κ σ σSeq hα0 hα1 l
  rw [uldSingleLevelChainLaw_def, uldSingleLevelInit_def]
  exact ⟨markovChainLaw_laggedCoupledInit_map_fst hν
      (isCoupling_uldCoupledKernel b hb κ hσ hα0 hα1 hσl) n,
    markovChainLaw_laggedCoupledInit_map_snd hν
      (isCoupling_uldCoupledKernel b hb κ hσ hα0 hα1 hσl) n⟩
/-- Ergodic convergence of `(K_l ^ n ∘ₘ ν) φ` implies primary chain expectation convergence. -/
theorem tendsto_integral_fst_uldSingleLevelChainLaw (κ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {σSeq : ℕ → ℝ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {l : ℕ} (hσl : 0 < σSeq l)
    {νCheck : Measure (PhaseSpace ι × PhaseSpace ι)} {ν π_l : Measure (PhaseSpace ι)}
    (hν : IsCoupling νCheck ν ν) {φ : PhaseSpace ι → ℝ} (hφ : Measurable φ)
    (herg : Tendsto (fun n : ℕ ↦ measureEval ((uldRegUnitKernel b hb κ σ σSeq l ^ n) ∘ₘ ν) φ)
      atTop (𝓝 (measureEval π_l φ))) :
    Tendsto (fun n ↦ ∫ ω, φ ((ω n).1)
      ∂uldSingleLevelChainLaw b hb κ σ σSeq hα0 hα1 l νCheck) atTop (𝓝 (measureEval π_l φ)) := by
  refine (herg.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
  rw [Function.comp_apply, measureEval_apply,
    ← (uldSingleLevelChainLaw_marginals b hb κ hσ hα0 hα1 hσl hν n).1,
    integral_map (measurable_pi_apply n).fst.aemeasurable hφ.aestronglyMeasurable]
/-- Time-averaged single-level unbiasedness and $L^2$ second-moment theorem ($k \le m$). -/
theorem singleLevel_timeAvg_unbiased_and_secondMoment (κ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {σSeq : ℕ → ℝ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {l : ℕ} (hσl : 0 < σSeq l)
    {νCheck : Measure (PhaseSpace ι × PhaseSpace ι)} {ν π_l : Measure (PhaseSpace ι)}
    [IsProbabilityMeasure ν] (hν : IsCoupling νCheck ν ν)
    {φ : PhaseSpace ι → ℝ} (hφ : IsBoundedMeasurable φ) {k m : ℕ} (hk : k ≤ m)
    (hconv : Tendsto (fun n ↦ ∫ ω, φ ((ω n).1)
      ∂uldSingleLevelChainLaw b hb κ σ σSeq hα0 hα1 l νCheck) atTop (𝓝 (measureEval π_l φ)))
    {C ρ : ℝ} (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (htail : ∀ n : ℕ, 1 ≤ n →
      (uldSingleLevelChainLaw b hb κ σ σSeq hα0 hα1 l νCheck).real
        {ω | (n : ℕ∞) < coupledMeetingTime (fun j w ↦ (w j).1) (fun j w ↦ (w j).2) ω} ≤
        C * ρ ^ n) :
    MemLp (glynnRheeTimeAvgEstimator φ k m (fun j w ↦ (w j).1) (fun j w ↦ (w j).2)) 2
        (uldSingleLevelChainLaw b hb κ σ σSeq hα0 hα1 l νCheck) ∧
      (∫ ω, glynnRheeTimeAvgEstimator φ k m (fun j w ↦ (w j).1) (fun j w ↦ (w j).2) ω
          ∂uldSingleLevelChainLaw b hb κ σ σSeq hα0 hα1 l νCheck = measureEval π_l φ) ∧
      (∫ ω, (glynnRheeTimeAvgEstimator φ k m (fun j w ↦ (w j).1) (fun j w ↦ (w j).2) ω) ^ 2
          ∂uldSingleLevelChainLaw b hb κ σ σSeq hα0 hα1 l νCheck ≤
        glynnRheeSecondMomentBound (supNorm φ) C ρ k) := by
  let _ := isMarkovKernel_uldCoupledKernel b hb κ σ σSeq hα0 hα1 l
  have : IsProbabilityMeasure νCheck := hν.isProbabilityMeasure
  set P := uldSingleLevelChainLaw b hb κ σ σSeq hα0 hα1 l νCheck
  let X : ℕ → (ℕ → PhaseSpace ι × PhaseSpace ι) → PhaseSpace ι := fun j w ↦ (w j).1
  let Y : ℕ → (ℕ → PhaseSpace ι × PhaseSpace ι) → PhaseSpace ι := fun j w ↦ (w j).2
  have hφX : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (X n ω)) P := fun n ↦
    (hφ.measurable.comp (measurable_fst.comp (measurable_pi_apply n))).aestronglyMeasurable
  have hφY : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (Y n ω)) P := fun n ↦
    (hφ.measurable.comp (measurable_snd.comp (measurable_pi_apply n))).aestronglyMeasurable
  have hτ := measurable_coupledMeetingTime (U := PhaseSpace ι)
    (fun n ↦ measurable_fst.comp (measurable_pi_apply n))
    (fun n ↦ measurable_snd.comp (measurable_pi_apply n))
  have hfaith := isFaithfulPair_uldSingleLevelChainLaw b hb κ hσ hα0 hα1 hσl νCheck
  have hlag : ∀ n : ℕ, 1 ≤ n → ∫ ω, φ (Y n ω) ∂P = ∫ ω, φ (X (n - 1) ω) ∂P := fun n hn ↦ by
    dsimp only [P, X, Y]; rw [uldSingleLevelChainLaw_def, uldSingleLevelInit_def]
    exact integral_markovChainLaw_laggedCoupledInit_snd_eq hν
      (isCoupling_uldCoupledKernel b hb κ hσ hα0 hα1 hσl) hφ.measurable hn
  exact ⟨memLp_glynnRheeTimeAvgEstimator hk hφX hφY hτ hfaith hφ.abs_le_supNorm hC hρ0 hρ1 htail,
    integral_glynnRheeTimeAvgEstimator_eq hk hφX hφY hτ hfaith hφ.abs_le_supNorm hC hρ0 hρ1 htail
      hlag hconv,
    integral_sq_glynnRheeTimeAvgEstimator_le hk hφX hφY hτ hfaith hφ.abs_le_supNorm hC hρ0 hρ1
      htail⟩
/-- Standard single-level unbiasedness and $L^2$ second-moment theorem ($m = k$). -/
theorem singleLevel_unbiased_and_secondMoment (κ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {σSeq : ℕ → ℝ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {l : ℕ} (hσl : 0 < σSeq l)
    {νCheck : Measure (PhaseSpace ι × PhaseSpace ι)} {ν π_l : Measure (PhaseSpace ι)}
    [IsProbabilityMeasure ν] (hν : IsCoupling νCheck ν ν)
    {φ : PhaseSpace ι → ℝ} (hφ : IsBoundedMeasurable φ) (k : ℕ)
    (hconv : Tendsto (fun n ↦ ∫ ω, φ ((ω n).1)
      ∂uldSingleLevelChainLaw b hb κ σ σSeq hα0 hα1 l νCheck) atTop (𝓝 (measureEval π_l φ)))
    {C ρ : ℝ} (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (htail : ∀ n : ℕ, 1 ≤ n →
      (uldSingleLevelChainLaw b hb κ σ σSeq hα0 hα1 l νCheck).real
        {ω | (n : ℕ∞) < coupledMeetingTime (fun j w ↦ (w j).1) (fun j w ↦ (w j).2) ω} ≤
        C * ρ ^ n) :
    MemLp (glynnRheeEstimator φ k (fun j w ↦ (w j).1) (fun j w ↦ (w j).2)) 2
        (uldSingleLevelChainLaw b hb κ σ σSeq hα0 hα1 l νCheck) ∧
      (∫ ω, glynnRheeEstimator φ k (fun j w ↦ (w j).1) (fun j w ↦ (w j).2) ω
          ∂uldSingleLevelChainLaw b hb κ σ σSeq hα0 hα1 l νCheck = measureEval π_l φ) ∧
      (∫ ω, (glynnRheeEstimator φ k (fun j w ↦ (w j).1) (fun j w ↦ (w j).2) ω) ^ 2
          ∂uldSingleLevelChainLaw b hb κ σ σSeq hα0 hα1 l νCheck ≤
        glynnRheeSecondMomentBound (supNorm φ) C ρ k) := by
  have heq : glynnRheeTimeAvgEstimator φ k k
      (fun j (w : ℕ → PhaseSpace ι × PhaseSpace ι) ↦ (w j).1) (fun j w ↦ (w j).2) =
      glynnRheeEstimator φ k (fun j w ↦ (w j).1) (fun j w ↦ (w j).2) :=
    funext (glynnRheeTimeAvgEstimator_self φ k _ _)
  simpa only [heq] using singleLevel_timeAvg_unbiased_and_secondMoment b hb κ hσ hα0 hα1 hσl hν hφ
    (le_rfl : k ≤ k) hconv hC hρ0 hρ1 htail
end ChainLawAndEstimators
end SingleLevelMixtureAndUnbiasedness
end Papers.arxiv_2206_07202
