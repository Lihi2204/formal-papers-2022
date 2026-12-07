module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ildebrando Magnani, "Monte Carlo with Soft
   Constraints: the Surface Augmented Sampler", arXiv:2206.05644 (v4),
   https://arxiv.org/abs/2206.05644. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import Mathlib.Probability.Kernel.Invariance
public import Papers.arxiv_2206_05644.Defs

import Mathlib.Probability.Kernel.Integral
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.WithDensity

/-!
# Transition Kernel and Detailed Balance of the Surface Augmented Sampler

Formalization of the construction and detailed balance of the Surface Augmented Sampler Markov
kernel in Section 5 (Verifying the Invariant Measure) of Ildebrando Magnani's *Monte Carlo with
Soft Constraints: the Surface Augmented Sampler* (`arXiv:2206.05644v4`): construction of the
component Metropolis-Hastings transition kernels $R_{ij}(x, dy)$ and full Surface Augmented
Sampler Markov kernel $R(x, dy)$, finiteness of the normalized augmented measure $\rho$, bridge
to `ProbabilityTheory.mhAcceptProb` and `ProbabilityTheory.acceptRejectKernel`, and pointwise
detailed balance of the acceptance probability.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Papers.arxiv_2206_05644.regimeSet`, `regimeMeasure`, `regimeDensity`: indexing of the two
  regimes $\Omega_1, \Omega_2$, reference measures $\mu_1, \mu_2$, and densities $f_1, f_2$ by
  `Fin 2` (`0` = off-surface regime `1`, `1` = on-surface regime `2`).
* `Papers.arxiv_2206_05644.scaleKernel`: scaling of a transition kernel by a measurable
  `ℝ≥0∞`-valued weight function.
* `Papers.arxiv_2206_05644.mhProposalKernelDensity`, `rejectionProb`: accepted proposal kernel
  density $a_{ij}(x, y) h_{ij}(x, y)$ and rejection probability $r_{ij}(x)$.
* `Papers.arxiv_2206_05644.componentKernel`, `sasKernel`: component Metropolis-Hastings
  kernels $R_{ij}$ (Equation (5.2)) and full Surface Augmented Sampler kernel $R$
  (Equation (5.3)).

## Main theorems

* `Papers.arxiv_2206_05644.isMarkovKernel_componentKernel`, `isMarkovKernel_sasKernel`:
  Markov property of $R_{ij}$ and $R$.
* `Papers.arxiv_2206_05644.sasKernel_apply_mem_off`, `sasKernel_apply_mem_on`: piecewise
  two-term representation of $R(x, dy)$ on $\Omega_1$ and $\Omega_2$.
* `Papers.arxiv_2206_05644.isFiniteMeasure_augmentedMeasure`: finiteness of the normalized
  augmented target measure $\rho$.
* `Papers.arxiv_2206_05644.mhAccept_ofReal_eq_mhAcceptProb`,
  `componentKernel_eq_acceptRejectKernel_of_prob`: compatibility with
  `ProbabilityTheory.mhAcceptProb` and `ProbabilityTheory.acceptRejectKernel`.
* `Papers.arxiv_2206_05644.mhAccept_detailedBalance`: pointwise detailed balance
  $f_i(x)\lambda_{ij}(x)h_{ij}(x,y)a_{ij}(x,y) = f_j(y)\lambda_{ji}(y)h_{ji}(y,x)a_{ji}(y,x)$
  (Equation (5.4)).

## Source correspondence

* `arXiv:2206.05644v4`, Section 5 (Verifying the Invariant Measure, Equations (5.1)–(5.4)).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MeasureTheory

namespace Papers.arxiv_2206_05644

/-! ### 1. Regime Indexing and Kernel Scaling Combinator -/

/-- State space $\Omega_i$ indexed by `i : Fin 2` (`0` = $\Omega_1$, `1` = $\Omega_2$). -/
def regimeSet {Ω : Type*} (Ω₁ Ω₂ : Set Ω) (i : Fin 2) : Set Ω :=
  if i = 0 then Ω₁ else Ω₂

theorem regimeSet_def {Ω : Type*} (Ω₁ Ω₂ : Set Ω) (i : Fin 2) :
    regimeSet Ω₁ Ω₂ i = if i = 0 then Ω₁ else Ω₂ := by
  rw [regimeSet]

@[simp]
theorem regimeSet_zero {Ω : Type*} (Ω₁ Ω₂ : Set Ω) : regimeSet Ω₁ Ω₂ 0 = Ω₁ := by
  rw [regimeSet]; simp

@[simp]
theorem regimeSet_one {Ω : Type*} (Ω₁ Ω₂ : Set Ω) : regimeSet Ω₁ Ω₂ 1 = Ω₂ := by
  rw [regimeSet]; simp

/-- Reference measure $\mu_i$ indexed by `i : Fin 2` (`0` = $\mu_1$, `1` = $\mu_2$). -/
def regimeMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ₁ μ₂ : Measure Ω) (i : Fin 2) : Measure Ω :=
  if i = 0 then μ₁ else μ₂

theorem regimeMeasure_def {Ω : Type*} [MeasurableSpace Ω]
    (μ₁ μ₂ : Measure Ω) (i : Fin 2) :
    regimeMeasure μ₁ μ₂ i = if i = 0 then μ₁ else μ₂ := by
  rw [regimeMeasure]

@[simp]
theorem regimeMeasure_zero {Ω : Type*} [MeasurableSpace Ω] (μ₁ μ₂ : Measure Ω) :
    regimeMeasure μ₁ μ₂ 0 = μ₁ := by
  rw [regimeMeasure]; simp

@[simp]
theorem regimeMeasure_one {Ω : Type*} [MeasurableSpace Ω] (μ₁ μ₂ : Measure Ω) :
    regimeMeasure μ₁ μ₂ 1 = μ₂ := by
  rw [regimeMeasure]; simp

instance instSFiniteRegimeMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ₁ μ₂ : Measure Ω) [SFinite μ₁] [SFinite μ₂] (i : Fin 2) :
    SFinite (regimeMeasure μ₁ μ₂ i) := by
  fin_cases i <;> simpa using ‹_›

/-- Unnormalized density $f_i$ indexed by `i : Fin 2` (`0` = $f_1$, `1` = $f_2$). -/
def regimeDensity {Ω : Type*} (f₁ f₂ : Ω → ℝ) (i : Fin 2) : Ω → ℝ :=
  if i = 0 then f₁ else f₂

theorem regimeDensity_def {Ω : Type*} (f₁ f₂ : Ω → ℝ) (i : Fin 2) :
    regimeDensity f₁ f₂ i = if i = 0 then f₁ else f₂ := by
  rw [regimeDensity]

@[simp]
theorem regimeDensity_zero {Ω : Type*} (f₁ f₂ : Ω → ℝ) :
    regimeDensity f₁ f₂ 0 = f₁ := by
  rw [regimeDensity]; simp

@[simp]
theorem regimeDensity_one {Ω : Type*} (f₁ f₂ : Ω → ℝ) :
    regimeDensity f₁ f₂ 1 = f₂ := by
  rw [regimeDensity]; simp

theorem measurable_regimeSet {Ω : Type*} [MeasurableSpace Ω]
    {Ω₁ Ω₂ : Set Ω} (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂) (i : Fin 2) :
    MeasurableSet (regimeSet Ω₁ Ω₂ i) := by
  fin_cases i <;> simp [hΩ₁, hΩ₂]

/-- Scaling of a transition kernel `κ` by a measurable function `c : α → ℝ≥0∞` (and `0` if `c`
is not measurable). -/
noncomputable def scaleKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (c : α → ℝ≥0∞) (κ : Kernel α β) : Kernel α β :=
  @dite _ (Measurable c) (Classical.propDecidable _)
    (fun hc ↦ ⟨fun x ↦ c x • κ x, by
      refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
      simp_rw [smul_apply, smul_eq_mul]
      exact hc.mul (κ.measurable_coe hs)⟩)
    (fun _ ↦ 0)

theorem scaleKernel_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (c : α → ℝ≥0∞) (κ : Kernel α β) :
    scaleKernel c κ =
      @dite _ (Measurable c) (Classical.propDecidable _)
        (fun hc ↦ ⟨fun x ↦ c x • κ x, by
          refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
          simp_rw [smul_apply, smul_eq_mul]
          exact hc.mul (κ.measurable_coe hs)⟩)
        (fun _ ↦ 0) := by
  rw [scaleKernel]

@[simp]
theorem scaleKernel_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {c : α → ℝ≥0∞} (hc : Measurable c) (κ : Kernel α β) (x : α) :
    scaleKernel c κ x = c x • κ x := by
  rw [scaleKernel_def, dite_eq_left hc]; rfl

/-! ### 2. Component Kernels and Surface Augmented Sampler Kernel -/

/-- Extended-nonnegative accepted proposal density
`ENNReal.ofReal (a_{ij}(x, y) * h_{ij}(x, y))` (Equation (5.2)). -/
noncomputable def mhProposalKernelDensity {Ω : Type*}
    (L : LabelProbs) (Ω₁ Ω₂ : Set Ω) (f₁ f₂ : Ω → ℝ)
    (h : Fin 2 → Fin 2 → Ω → Ω → ℝ) (i j : Fin 2) (x y : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal
    (mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h i j x y * h i j x y)

theorem mhProposalKernelDensity_def {Ω : Type*}
    (L : LabelProbs) (Ω₁ Ω₂ : Set Ω) (f₁ f₂ : Ω → ℝ)
    (h : Fin 2 → Fin 2 → Ω → Ω → ℝ) (i j : Fin 2) :
    mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j = fun x y ↦
      ENNReal.ofReal
        (mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h i j x y * h i j x y) := by
  ext x y; rw [mhProposalKernelDensity]

@[simp]
theorem mhProposalKernelDensity_apply {Ω : Type*}
    (L : LabelProbs) (Ω₁ Ω₂ : Set Ω) (f₁ f₂ : Ω → ℝ)
    (h : Fin 2 → Fin 2 → Ω → Ω → ℝ) (i j : Fin 2) (x y : Ω) :
    mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x y =
      ENNReal.ofReal
        (mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h i j x y * h i j x y) := by
  rw [mhProposalKernelDensity]

/-- Overall rejection probability
$r_{ij}(x) = 1 - \int_{\Omega_j} a_{ij}(x, y) h_{ij}(x, y) \mu_j(dy)$ (Equation (5.2)). -/
noncomputable def rejectionProb {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) (Ω₁ Ω₂ : Set Ω) (μ₁ μ₂ : Measure Ω) (f₁ f₂ : Ω → ℝ)
    (h : Fin 2 → Fin 2 → Ω → Ω → ℝ) (i j : Fin 2) (x : Ω) : ℝ≥0∞ :=
  1 - ∫⁻ y in regimeSet Ω₁ Ω₂ j,
    mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x y ∂(regimeMeasure μ₁ μ₂ j)

theorem rejectionProb_def {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) (Ω₁ Ω₂ : Set Ω) (μ₁ μ₂ : Measure Ω) (f₁ f₂ : Ω → ℝ)
    (h : Fin 2 → Fin 2 → Ω → Ω → ℝ) (i j : Fin 2) :
    rejectionProb L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j = fun x ↦
      1 - ∫⁻ y in regimeSet Ω₁ Ω₂ j,
        mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x y ∂(regimeMeasure μ₁ μ₂ j) := by
  ext x; rw [rejectionProb]

@[simp]
theorem rejectionProb_apply {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) (Ω₁ Ω₂ : Set Ω) (μ₁ μ₂ : Measure Ω) (f₁ f₂ : Ω → ℝ)
    (h : Fin 2 → Fin 2 → Ω → Ω → ℝ) (i j : Fin 2) (x : Ω) :
    rejectionProb L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j x =
      1 - ∫⁻ y in regimeSet Ω₁ Ω₂ j,
        mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x y ∂(regimeMeasure μ₁ μ₂ j) := by
  rw [rejectionProb]

/-- Measurability of the regime-indexed density $f_i$ when $f_1, f_2$ are measurable. -/
theorem measurable_regimeDensity {Ω : Type*} [MeasurableSpace Ω]
    {f₁ f₂ : Ω → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (i : Fin 2) :
    Measurable (regimeDensity f₁ f₂ i) := by
  fin_cases i <;> simp [hf₁, hf₂]

/-- Measurability of the label proposal probability $\lambda_{ij}$ on measurable sets
$\Omega_1, \Omega_2$. -/
theorem measurable_labelWeight {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) {Ω₁ Ω₂ : Set Ω}
    (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂) (i j : Fin 2) :
    Measurable (labelWeight L Ω₁ Ω₂ i j) := by
  have h_eq : labelWeight L Ω₁ Ω₂ i j =
      fun x ↦ L.prob i j * (regimeSet Ω₁ Ω₂ i).indicator 1 x := by
    ext x; rw [labelWeight_apply, regimeSet_def]
  rw [h_eq]
  exact measurable_const.mul (measurable_one.indicator (measurable_regimeSet hΩ₁ hΩ₂ i))

/-- Joint measurability of the Metropolis-Hastings acceptance ratio $a_{ij}(x, y)$. -/
theorem measurable_mhAccept {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) {Ω₁ Ω₂ : Set Ω} (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂)
    {f₁ f₂ : Ω → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    {h : Fin 2 → Fin 2 → Ω → Ω → ℝ} (hh : ∀ i j, Measurable (Function.uncurry (h i j)))
    (i j : Fin 2) :
    Measurable
      (Function.uncurry (mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h i j)) := by
  have h_eq :
      Function.uncurry (mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h i j) =
        fun p : Ω × Ω ↦ min 1
          ((regimeDensity f₁ f₂ j p.2 * labelWeight L Ω₁ Ω₂ j i p.2 *
              Function.uncurry (h j i) (p.2, p.1)) /
            (regimeDensity f₁ f₂ i p.1 * labelWeight L Ω₁ Ω₂ i j p.1 *
              Function.uncurry (h i j) p)) := by
    ext ⟨x, y⟩; simp [mhAccept_apply]
  rw [h_eq]
  have hfi : Measurable (fun p : Ω × Ω ↦ regimeDensity f₁ f₂ i p.1) :=
    (measurable_regimeDensity hf₁ hf₂ i).comp measurable_fst
  have hfj : Measurable (fun p : Ω × Ω ↦ regimeDensity f₁ f₂ j p.2) :=
    (measurable_regimeDensity hf₁ hf₂ j).comp measurable_snd
  have hwi : Measurable (fun p : Ω × Ω ↦ labelWeight L Ω₁ Ω₂ i j p.1) :=
    (measurable_labelWeight L hΩ₁ hΩ₂ i j).comp measurable_fst
  have hwj : Measurable (fun p : Ω × Ω ↦ labelWeight L Ω₁ Ω₂ j i p.2) :=
    (measurable_labelWeight L hΩ₁ hΩ₂ j i).comp measurable_snd
  have hhji : Measurable (fun p : Ω × Ω ↦ Function.uncurry (h j i) (p.2, p.1)) :=
    (hh j i).comp measurable_swap
  exact measurable_const.min (((hfj.mul hwj).mul hhji).div ((hfi.mul hwi).mul (hh i j)))

/-- Joint measurability of the extended-nonnegative accepted proposal density
`mhProposalKernelDensity`. -/
theorem measurable_mhProposalKernelDensity {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) {Ω₁ Ω₂ : Set Ω} (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂)
    {f₁ f₂ : Ω → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    {h : Fin 2 → Fin 2 → Ω → Ω → ℝ} (hh : ∀ i j, Measurable (Function.uncurry (h i j)))
    (i j : Fin 2) :
    Measurable (Function.uncurry (mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j)) := by
  have h_eq : Function.uncurry (mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j) =
      fun p : Ω × Ω ↦ ENNReal.ofReal
        (Function.uncurry (mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h i j) p *
          Function.uncurry (h i j) p) := by
    ext ⟨x, y⟩; simp [mhProposalKernelDensity_apply]
  rw [h_eq]
  exact ENNReal.measurable_ofReal.comp
    ((measurable_mhAccept L hΩ₁ hΩ₂ hf₁ hf₂ hh i j).mul (hh i j))

/-- Measurability of the component rejection probability $r_{ij}(x)$. -/
theorem measurable_rejectionProb {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) {Ω₁ Ω₂ : Set Ω} (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂)
    (μ₁ μ₂ : Measure Ω) [SFinite μ₁] [SFinite μ₂]
    {f₁ f₂ : Ω → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    {h : Fin 2 → Fin 2 → Ω → Ω → ℝ} (hh : ∀ i j, Measurable (Function.uncurry (h i j)))
    (i j : Fin 2) :
    Measurable (rejectionProb L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j) := by
  rw [rejectionProb_def]
  refine measurable_const.sub ?_
  exact Measurable.setLIntegral_kernel_prod_right (κ := Kernel.const Ω (regimeMeasure μ₁ μ₂ j))
    (measurable_mhProposalKernelDensity L hΩ₁ hΩ₂ hf₁ hf₂ hh i j)
    (measurable_regimeSet hΩ₁ hΩ₂ j)

/-- Component Metropolis-Hastings transition kernel
$R_{ij}(x, dy) = r_{ij}(x)\delta_x(dy) + a_{ij}(x,y)h_{ij}(x,y)\mu_j(dy)$ for $x \in \Omega_i$,
extended measurably to all $x \in \Omega$ by $\delta_x$ outside $\Omega_i$ (Equation (5.2)). -/
noncomputable def componentKernel {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) (Ω₁ Ω₂ : Set Ω) (μ₁ μ₂ : Measure Ω) (f₁ f₂ : Ω → ℝ)
    (h : Fin 2 → Fin 2 → Ω → Ω → ℝ) [SFinite μ₁] [SFinite μ₂]
    (i j : Fin 2) : Kernel Ω Ω :=
  @dite _ (MeasurableSet Ω₁ ∧ MeasurableSet Ω₂) (Classical.propDecidable _)
    (fun hΩ ↦
      have : DecidablePred (· ∈ regimeSet Ω₁ Ω₂ i) := Classical.decPred _
      let acceptSub :=
        Kernel.withDensity
          ((Kernel.const Ω (regimeMeasure μ₁ μ₂ j)).restrict
            (measurable_regimeSet hΩ.1 hΩ.2 j))
          (mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j)
      let rejectSub :=
        scaleKernel (rejectionProb L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j) Kernel.id
      Kernel.piecewise (measurable_regimeSet hΩ.1 hΩ.2 i) (rejectSub + acceptSub) Kernel.id)
    (fun _ ↦ Kernel.id)

theorem componentKernel_def {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) (Ω₁ Ω₂ : Set Ω) (μ₁ μ₂ : Measure Ω) (f₁ f₂ : Ω → ℝ)
    (h : Fin 2 → Fin 2 → Ω → Ω → ℝ) [SFinite μ₁] [SFinite μ₂]
    (i j : Fin 2) :
    componentKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j =
      @dite _ (MeasurableSet Ω₁ ∧ MeasurableSet Ω₂) (Classical.propDecidable _)
        (fun hΩ ↦
          have : DecidablePred (· ∈ regimeSet Ω₁ Ω₂ i) := Classical.decPred _
          let acceptSub :=
            Kernel.withDensity
              ((Kernel.const Ω (regimeMeasure μ₁ μ₂ j)).restrict
                (measurable_regimeSet hΩ.1 hΩ.2 j))
              (mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j)
          let rejectSub :=
            scaleKernel (rejectionProb L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j) Kernel.id
          Kernel.piecewise (measurable_regimeSet hΩ.1 hΩ.2 i) (rejectSub + acceptSub) Kernel.id)
        (fun _ ↦ Kernel.id) := by
  rw [componentKernel]

theorem componentKernel_apply_mem {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) {Ω₁ Ω₂ : Set Ω} (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂)
    (μ₁ μ₂ : Measure Ω) [SFinite μ₁] [SFinite μ₂]
    {f₁ f₂ : Ω → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    {h : Fin 2 → Fin 2 → Ω → Ω → ℝ} (hh : ∀ i j, Measurable (Function.uncurry (h i j)))
    (i j : Fin 2) {x : Ω} (hx : x ∈ regimeSet Ω₁ Ω₂ i) :
    componentKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j x =
      rejectionProb L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j x • Measure.dirac x +
        ((regimeMeasure μ₁ μ₂ j).restrict (regimeSet Ω₁ Ω₂ j)).withDensity
          (mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x) := by
  classical
  have h_dens := measurable_mhProposalKernelDensity L hΩ₁ hΩ₂ hf₁ hf₂ hh i j
  have h_rej := measurable_rejectionProb L hΩ₁ hΩ₂ μ₁ μ₂ hf₁ hf₂ hh i j
  rw [componentKernel_def, dite_eq_left ⟨hΩ₁, hΩ₂⟩, Kernel.piecewise_apply,
    ite_eq_left_iff.mpr fun hnx ↦ (hnx hx).elim, add_apply, scaleKernel_apply h_rej,
    Kernel.id_apply, Kernel.withDensity_apply _ h_dens, Kernel.restrict_apply, Kernel.const_apply]

theorem componentKernel_apply_notMem {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) {Ω₁ Ω₂ : Set Ω} (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂)
    (μ₁ μ₂ : Measure Ω) [SFinite μ₁] [SFinite μ₂]
    (f₁ f₂ : Ω → ℝ) (h : Fin 2 → Fin 2 → Ω → Ω → ℝ)
    (i j : Fin 2) {x : Ω} (hx : x ∉ regimeSet Ω₁ Ω₂ i) :
    componentKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j x = Measure.dirac x := by
  classical
  rw [componentKernel_def, dite_eq_left ⟨hΩ₁, hΩ₂⟩, Kernel.piecewise_apply,
    ite_eq_right_iff.mpr fun hmem ↦ (hx hmem).elim, Kernel.id_apply]

theorem componentKernel_apply {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) {Ω₁ Ω₂ : Set Ω} (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂)
    (μ₁ μ₂ : Measure Ω) [SFinite μ₁] [SFinite μ₂]
    {f₁ f₂ : Ω → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    {h : Fin 2 → Fin 2 → Ω → Ω → ℝ} (hh : ∀ i j, Measurable (Function.uncurry (h i j)))
    (i j : Fin 2) (x : Ω) [Decidable (x ∈ regimeSet Ω₁ Ω₂ i)] :
    componentKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j x =
      if x ∈ regimeSet Ω₁ Ω₂ i then
        rejectionProb L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j x • Measure.dirac x +
          ((regimeMeasure μ₁ μ₂ j).restrict (regimeSet Ω₁ Ω₂ j)).withDensity
            (mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x)
      else Measure.dirac x := by
  split_ifs with hx
  · exact componentKernel_apply_mem L hΩ₁ hΩ₂ μ₁ μ₂ hf₁ hf₂ hh i j hx
  · exact componentKernel_apply_notMem L hΩ₁ hΩ₂ μ₁ μ₂ f₁ f₂ h i j hx

/-- Each component kernel $R_{ij}$ is a Markov transition kernel when the accepted proposal mass
from any $x \in \Omega_i$ is at most $1$ (Equation (5.2)). -/
theorem isMarkovKernel_componentKernel {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) {Ω₁ Ω₂ : Set Ω} (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂)
    (μ₁ μ₂ : Measure Ω) [SFinite μ₁] [SFinite μ₂]
    {f₁ f₂ : Ω → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    {h : Fin 2 → Fin 2 → Ω → Ω → ℝ} (hh : ∀ i j, Measurable (Function.uncurry (h i j)))
    (i j : Fin 2)
    (h_subprob : ∀ x ∈ regimeSet Ω₁ Ω₂ i,
      ∫⁻ y in regimeSet Ω₁ Ω₂ j,
        mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x y ∂(regimeMeasure μ₁ μ₂ j) ≤ 1) :
    IsMarkovKernel (componentKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  by_cases hx : x ∈ regimeSet Ω₁ Ω₂ i
  · rw [componentKernel_apply_mem L hΩ₁ hΩ₂ μ₁ μ₂ hf₁ hf₂ hh i j hx,
      add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, rejectionProb_apply]
    exact tsub_add_cancel_of_le (h_subprob x hx)
  · rw [componentKernel_apply_notMem L hΩ₁ hΩ₂ μ₁ μ₂ f₁ f₂ h i j hx, measure_univ]

/-- Full Surface Augmented Sampler Markov transition kernel
$R(x, dy) = \sum_{i, j \in \{1, 2\}} \lambda_{ij}(x) R_{ij}(x, dy)$ (Equation (5.3)). -/
noncomputable def sasKernel {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) (Ω₁ Ω₂ : Set Ω) (μ₁ μ₂ : Measure Ω) (f₁ f₂ : Ω → ℝ)
    (h : Fin 2 → Fin 2 → Ω → Ω → ℝ) [SFinite μ₁] [SFinite μ₂] : Kernel Ω Ω :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    scaleKernel (fun x ↦ ENNReal.ofReal (labelWeight L Ω₁ Ω₂ i j x))
      (componentKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j)

theorem sasKernel_def {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) (Ω₁ Ω₂ : Set Ω) (μ₁ μ₂ : Measure Ω) (f₁ f₂ : Ω → ℝ)
    (h : Fin 2 → Fin 2 → Ω → Ω → ℝ) [SFinite μ₁] [SFinite μ₂] :
    sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h =
      ∑ i : Fin 2, ∑ j : Fin 2,
        scaleKernel (fun x ↦ ENNReal.ofReal (labelWeight L Ω₁ Ω₂ i j x))
          (componentKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j) := by
  rw [sasKernel]

theorem sasKernel_apply {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) {Ω₁ Ω₂ : Set Ω} (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂)
    (μ₁ μ₂ : Measure Ω) [SFinite μ₁] [SFinite μ₂]
    (f₁ f₂ : Ω → ℝ) (h : Fin 2 → Fin 2 → Ω → Ω → ℝ) (x : Ω) :
    sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h x =
      ∑ i : Fin 2, ∑ j : Fin 2,
        ENNReal.ofReal (labelWeight L Ω₁ Ω₂ i j x) •
          componentKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j x := by
  have hm : ∀ i j, Measurable (fun x ↦ ENNReal.ofReal (labelWeight L Ω₁ Ω₂ i j x)) :=
    fun i j ↦ ENNReal.measurable_ofReal.comp (measurable_labelWeight L hΩ₁ hΩ₂ i j)
  rw [sasKernel]
  simp only [Fin.sum_univ_two, add_apply, scaleKernel_apply (hm _ _)]

/-- When $x \in \Omega_1$ and $\Omega_1, \Omega_2$ are disjoint, the SAS transition kernel reduces
to $\lambda_{11} R_{11}(x, dy) + \lambda_{12} R_{12}(x, dy)$ (Section 5). -/
theorem sasKernel_apply_mem_off {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) {Ω₁ Ω₂ : Set Ω} (h_disj : Disjoint Ω₁ Ω₂)
    (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂)
    (μ₁ μ₂ : Measure Ω) [SFinite μ₁] [SFinite μ₂]
    (f₁ f₂ : Ω → ℝ) (h : Fin 2 → Fin 2 → Ω → Ω → ℝ)
    {x : Ω} (hx : x ∈ Ω₁) :
    sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h x =
      ENNReal.ofReal L.lam11 • componentKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h 0 0 x +
        ENNReal.ofReal L.lam12 • componentKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h 0 1 x := by
  have hx2 : x ∉ Ω₂ := disjoint_left.mp h_disj hx
  rw [sasKernel_apply L hΩ₁ hΩ₂]
  simp [Fin.sum_univ_two, labelWeight_apply, hx, hx2]

/-- When $x \in \Omega_2$ and $\Omega_1, \Omega_2$ are disjoint, the SAS transition kernel reduces
to $\lambda_{21} R_{21}(x, dy) + \lambda_{22} R_{22}(x, dy)$ (Section 5). -/
theorem sasKernel_apply_mem_on {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) {Ω₁ Ω₂ : Set Ω} (h_disj : Disjoint Ω₁ Ω₂)
    (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂)
    (μ₁ μ₂ : Measure Ω) [SFinite μ₁] [SFinite μ₂]
    (f₁ f₂ : Ω → ℝ) (h : Fin 2 → Fin 2 → Ω → Ω → ℝ)
    {x : Ω} (hx : x ∈ Ω₂) :
    sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h x =
      ENNReal.ofReal L.lam21 • componentKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h 1 0 x +
        ENNReal.ofReal L.lam22 • componentKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h 1 1 x := by
  have hx1 : x ∉ Ω₁ := disjoint_right.mp h_disj hx
  rw [sasKernel_apply L hΩ₁ hΩ₂]
  simp [Fin.sum_univ_two, labelWeight_apply, hx, hx1]

/-- If $\Omega_1, \Omega_2$ partition $\Omega$ and $\Omega_1$ is measurable, then $\Omega_2$ is
measurable. -/
theorem measurableSet_snd_of_partition {Ω : Type*} [MeasurableSpace Ω]
    {Ω₁ Ω₂ : Set Ω} (h_disj : Disjoint Ω₁ Ω₂) (h_union : Ω₁ ∪ Ω₂ = Set.univ)
    (hΩ₁ : MeasurableSet Ω₁) : MeasurableSet Ω₂ := by
  have h_eq : Ω₂ = Ω₁ᶜ := by
    ext x; simp only [mem_compl_iff]
    exact ⟨fun hx2 hx1 ↦ disjoint_left.mp h_disj hx1 hx2,
      fun hx1 ↦ (h_union.symm ▸ mem_univ x).resolve_left hx1⟩
  rw [h_eq]; exact hΩ₁.compl

/-- The Surface Augmented Sampler transition kernel $R(x, dy)$ is a Markov transition kernel
(Equation (5.3)). -/
theorem isMarkovKernel_sasKernel {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) {Ω₁ Ω₂ : Set Ω}
    (h_disj : Disjoint Ω₁ Ω₂) (h_union : Ω₁ ∪ Ω₂ = Set.univ)
    (hΩ₁ : MeasurableSet Ω₁)
    (μ₁ μ₂ : Measure Ω) [SFinite μ₁] [SFinite μ₂]
    {f₁ f₂ : Ω → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    {h : Fin 2 → Fin 2 → Ω → Ω → ℝ} (hh : ∀ i j, Measurable (Function.uncurry (h i j)))
    (h_subprob : ∀ i j, ∀ x ∈ regimeSet Ω₁ Ω₂ i,
      ∫⁻ y in regimeSet Ω₁ Ω₂ j,
        mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x y ∂(regimeMeasure μ₁ μ₂ j) ≤ 1) :
    IsMarkovKernel (sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h) := by
  have hΩ₂ := measurableSet_snd_of_partition h_disj h_union hΩ₁
  have h_comp : ∀ i j, IsMarkovKernel (componentKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j) :=
    fun i j ↦ isMarkovKernel_componentKernel L hΩ₁ hΩ₂ μ₁ μ₂ hf₁ hf₂ hh i j (h_subprob i j)
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [sasKernel_apply L hΩ₁ hΩ₂]
  simp only [Fin.sum_univ_two, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (labelWeight_nonneg L Ω₁ Ω₂ 0 0 x) (labelWeight_nonneg L Ω₁ Ω₂ 0 1 x),
    ← ENNReal.ofReal_add (labelWeight_nonneg L Ω₁ Ω₂ 1 0 x) (labelWeight_nonneg L Ω₁ Ω₂ 1 1 x),
    ← ENNReal.ofReal_add
      (add_nonneg (labelWeight_nonneg L Ω₁ Ω₂ 0 0 x) (labelWeight_nonneg L Ω₁ Ω₂ 0 1 x))
      (add_nonneg (labelWeight_nonneg L Ω₁ Ω₂ 1 0 x) (labelWeight_nonneg L Ω₁ Ω₂ 1 1 x))]
  have hsum := labelWeight_sum_eq_one L h_disj h_union x
  simp only [Fin.sum_univ_two] at hsum
  rw [hsum, ENNReal.ofReal_one]

/-! ### 3. Pointwise Detailed Balance, `ProbabilityTheory` Bridge, and Finiteness of $\rho$ -/

theorem mhAccept_nonneg {Ω : Type*}
    {f : Fin 2 → Ω → ℝ} {w : Fin 2 → Fin 2 → Ω → ℝ}
    {h : Fin 2 → Fin 2 → Ω → Ω → ℝ}
    (hf : ∀ i x, 0 ≤ f i x) (hw : ∀ i j x, 0 ≤ w i j x)
    (hh : ∀ i j x y, 0 ≤ h i j x y)
    (i j : Fin 2) (x y : Ω) :
    0 ≤ mhAccept f w h i j x y := by
  rw [mhAccept_apply]
  exact le_min zero_le_one (div_nonneg
    (mul_nonneg (mul_nonneg (hf j y) (hw j i y)) (hh j i y x))
    (mul_nonneg (mul_nonneg (hf i x) (hw i j x)) (hh i j x y)))

theorem mhAccept_le_one {Ω : Type*}
    (f : Fin 2 → Ω → ℝ) (w : Fin 2 → Fin 2 → Ω → ℝ)
    (h : Fin 2 → Fin 2 → Ω → Ω → ℝ)
    (i j : Fin 2) (x y : Ω) :
    mhAccept f w h i j x y ≤ 1 := by
  rw [mhAccept_apply]; exact min_le_left 1 _

/-- Pointwise Metropolis-Hastings detailed balance (Equation (5.4)):
$f_i(x)\lambda_{ij}(x)h_{ij}(x,y)a_{ij}(x,y) = f_j(y)\lambda_{ji}(y)h_{ji}(y,x)a_{ji}(y,x)$. -/
theorem mhAccept_detailedBalance {Ω : Type*}
    {f : Fin 2 → Ω → ℝ} {w : Fin 2 → Fin 2 → Ω → ℝ}
    {h : Fin 2 → Fin 2 → Ω → Ω → ℝ}
    (hf : ∀ i x, 0 ≤ f i x) (hw : ∀ i j x, 0 ≤ w i j x)
    (hh : ∀ i j x y, 0 ≤ h i j x y)
    (i j : Fin 2) (x y : Ω) :
    f i x * w i j x * h i j x y * mhAccept f w h i j x y =
      f j y * w j i y * h j i y x * mhAccept f w h j i y x := by
  rw [mhAccept_apply, mhAccept_apply]
  set A := f i x * w i j x * h i j x y
  set B := f j y * w j i y * h j i y x
  have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg (hf i x) (hw i j x)) (hh i j x y)
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg (hf j y) (hw j i y)) (hh j i y x)
  rcases eq_or_lt_of_le hA0 with hA | hA; · simp [← hA]
  rcases eq_or_lt_of_le hB0 with hB | hB; · simp [← hB]
  rcases le_total B A with hBA | hAB
  · rw [min_eq_right ((div_le_one hA).mpr hBA), min_eq_left ((one_le_div hB).mpr hBA),
      mul_div_cancel₀ B hA.ne', mul_one]
  · rw [min_eq_left ((one_le_div hA).mpr hAB), min_eq_right ((div_le_one hB).mpr hAB),
      mul_one, mul_div_cancel₀ A hB.ne']

/-- Compatibility of `mhAccept` with `ProbabilityTheory.mhAcceptProb` on `Fin 2 × Ω` whenever the
proposal-target flux `f_i(x) \lambda_{ij}(x) h_{ij}(x, y)` is strictly positive. -/
theorem mhAccept_ofReal_eq_mhAcceptProb {Ω : Type*}
    {f : Fin 2 → Ω → ℝ} {w : Fin 2 → Fin 2 → Ω → ℝ}
    {h : Fin 2 → Fin 2 → Ω → Ω → ℝ}
    (hf : ∀ k z, 0 ≤ f k z) (hw : ∀ k l z, 0 ≤ w k l z)
    (hh : ∀ k l z₁ z₂, 0 ≤ h k l z₁ z₂)
    (i j : Fin 2) (x y : Ω)
    (h_pos : 0 < f i x * w i j x * h i j x y) :
    ENNReal.ofReal (mhAccept f w h i j x y) =
      ProbabilityTheory.mhAcceptProb
        (fun p : Fin 2 × Ω ↦ ENNReal.ofReal (f p.1 p.2))
        (fun p₁ p₂ : Fin 2 × Ω ↦
          ENNReal.ofReal (w p₁.1 p₂.1 p₁.2 * h p₁.1 p₂.1 p₁.2 p₂.2))
        (i, x) (j, y) := by
  have h_toReal := ProbabilityTheory.mhAcceptProb_ofReal_toReal
    (π := fun p : Fin 2 × Ω ↦ f p.1 p.2)
    (q := fun p₁ p₂ : Fin 2 × Ω ↦ w p₁.1 p₂.1 p₁.2 * h p₁.1 p₂.1 p₁.2 p₂.2)
    (θ := (i, x)) (θ' := (j, y))
    (hf i x) (hf j y)
    (mul_nonneg (hw i j x) (hh i j x y)) (mul_nonneg (hw j i y) (hh j i y x))
  have h_ne : f i x * (w i j x * h i j x y) ≠ 0 := by
    have : f i x * (w i j x * h i j x y) = f i x * w i j x * h i j x y := by ring
    exact this ▸ h_pos.ne'
  rw [ite_eq_right_iff.mpr fun h0 ↦ (h_ne h0).elim] at h_toReal
  have h_eq :
      min 1 ((f j y * (w j i y * h j i y x)) / (f i x * (w i j x * h i j x y))) =
        mhAccept f w h i j x y := by
    rw [mhAccept_apply]; ring_nf
  rw [h_eq] at h_toReal
  rw [← h_toReal, ENNReal.ofReal_toReal (ProbabilityTheory.mhAcceptProb_ne_top _ _ _ _)]

/-- When `x ∈ regimeSet Ω₁ Ω₂ i` and the proposal density `h i j x ·` integrates to `1` over
`regimeSet Ω₁ Ω₂ j` under `regimeMeasure μ₁ μ₂ j`, `componentKernel` agrees at `x` with
`ProbabilityTheory.acceptRejectKernel` applied to `proposalDensityKernel`. -/
theorem componentKernel_eq_acceptRejectKernel_of_prob {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) {Ω₁ Ω₂ : Set Ω} (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂)
    (μ₁ μ₂ : Measure Ω) [SFinite μ₁] [SFinite μ₂]
    {f₁ f₂ : Ω → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₂_nonneg : ∀ x, 0 ≤ f₂ x)
    {h : Fin 2 → Fin 2 → Ω → Ω → ℝ} (hh : ∀ i j, Measurable (Function.uncurry (h i j)))
    (hh_nonneg : ∀ i j x y, 0 ≤ h i j x y)
    (i j : Fin 2) {x : Ω} (hx : x ∈ regimeSet Ω₁ Ω₂ i)
    (h_prob : ∫⁻ y in regimeSet Ω₁ Ω₂ j,
      ENNReal.ofReal (h i j x y) ∂(regimeMeasure μ₁ μ₂ j) = 1) :
    componentKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j x =
      ProbabilityTheory.acceptRejectKernel
        (ProbabilityTheory.proposalDensityKernel
          ((regimeMeasure μ₁ μ₂ j).restrict (regimeSet Ω₁ Ω₂ j))
          (fun a b ↦ ENNReal.ofReal (h i j a b)))
        (fun a b ↦
          ENNReal.ofReal (mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h i j a b))
        x := by
  let ν := (regimeMeasure μ₁ μ₂ j).restrict (regimeSet Ω₁ Ω₂ j)
  let q : Ω → Ω → ℝ≥0∞ := fun a b ↦ ENNReal.ofReal (h i j a b)
  let P := ProbabilityTheory.proposalDensityKernel ν q
  let α : Ω → Ω → ℝ≥0∞ :=
    fun a b ↦ ENNReal.ofReal (mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h i j a b)
  have hq : Measurable (Function.uncurry q) := ENNReal.measurable_ofReal.comp (hh i j)
  have hα : Measurable (Function.uncurry α) :=
    ENNReal.measurable_ofReal.comp (measurable_mhAccept L hΩ₁ hΩ₂ hf₁ hf₂ hh i j)
  have : IsSFiniteKernel P :=
    ProbabilityTheory.isSFiniteKernel_proposalDensityKernel ν (fun _ _ ↦ ENNReal.ofReal_ne_top)
  have hf_nn : ∀ k z, 0 ≤ regimeDensity f₁ f₂ k z := fun k z ↦ by
    fin_cases k <;> simp [hf₁_nonneg z, hf₂_nonneg z]
  have hα_le : ∀ a b, α a b ≤ 1 := fun a b ↦
    ENNReal.ofReal_le_one.mpr (mhAccept_le_one _ _ _ i j a b)
  have h_dens_eq : ∀ y, q x y * α x y = mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x y := by
    intro y
    have h_acc_nn := mhAccept_nonneg hf_nn (labelWeight_nonneg L Ω₁ Ω₂) hh_nonneg i j x y
    rw [mhProposalKernelDensity_apply, mul_comm (mhAccept _ _ _ _ _ _ _),
      ← ENNReal.ofReal_mul (hh_nonneg i j x y)]
  have h_acc_meas : ((ν.withDensity (q x)).withDensity (α x)) =
      ν.withDensity (mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x) := by
    rw [← withDensity_mul _ hq.of_uncurry_left hα.of_uncurry_left]
    exact withDensity_congr_ae (ae_of_all _ h_dens_eq)
  have h_Px_univ : P x Set.univ = 1 := by
    rw [ProbabilityTheory.proposalDensityKernel_apply' ν hq x Set.univ, Measure.restrict_univ]
    exact h_prob
  have h_sum : (∫⁻ y, α x y ∂(P x)) +
      ProbabilityTheory.acceptRejectRejectionProb P α x = 1 := by
    rw [ProbabilityTheory.acceptRejectRejectionProb_apply,
      ← lintegral_add_left hα.of_uncurry_left]
    have hpt : (fun y ↦ α x y + (1 - α x y)) = fun _ ↦ (1 : ℝ≥0∞) :=
      funext fun y ↦ add_tsub_cancel_of_le (hα_le x y)
    rw [hpt, lintegral_const, h_Px_univ, mul_one]
  have h_fin : (∫⁻ y, α x y ∂(P x)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((lintegral_mono (hα_le x)).trans_eq (by rw [lintegral_const, h_Px_univ, mul_one]))
  have h_acc_int : (∫⁻ y, α x y ∂(P x)) = ∫⁻ y in regimeSet Ω₁ Ω₂ j,
      mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x y ∂(regimeMeasure μ₁ μ₂ j) := by
    rw [ProbabilityTheory.proposalDensityKernel_apply ν hq x,
      lintegral_withDensity_eq_lintegral_mul _ hq.of_uncurry_left hα.of_uncurry_left]
    exact lintegral_congr_ae (ae_of_all _ h_dens_eq)
  have h_rej : ProbabilityTheory.acceptRejectRejectionProb P α x =
      rejectionProb L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j x := by
    rw [rejectionProb_apply, ← h_acc_int, ← h_sum, ENNReal.add_sub_cancel_left h_fin]
  rw [componentKernel_apply_mem L hΩ₁ hΩ₂ μ₁ μ₂ hf₁ hf₂ hh i j hx,
    ProbabilityTheory.acceptRejectKernel_apply P hα x,
    ProbabilityTheory.proposalDensityKernel_apply ν hq x, h_acc_meas, h_rej, add_comm]

/-- Specialization of `componentKernel_eq_acceptRejectKernel_of_prob` when the proposal density
kernel is globally Markov. -/
theorem componentKernel_eq_acceptRejectKernel_of_isMarkov {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) {Ω₁ Ω₂ : Set Ω} (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂)
    (μ₁ μ₂ : Measure Ω) [SFinite μ₁] [SFinite μ₂]
    {f₁ f₂ : Ω → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₂_nonneg : ∀ x, 0 ≤ f₂ x)
    {h : Fin 2 → Fin 2 → Ω → Ω → ℝ} (hh : ∀ i j, Measurable (Function.uncurry (h i j)))
    (hh_nonneg : ∀ i j x y, 0 ≤ h i j x y)
    (i j : Fin 2)
    [IsMarkovKernel (ProbabilityTheory.proposalDensityKernel
      ((regimeMeasure μ₁ μ₂ j).restrict (regimeSet Ω₁ Ω₂ j))
      (fun a b ↦ ENNReal.ofReal (h i j a b)))]
    {x : Ω} (hx : x ∈ regimeSet Ω₁ Ω₂ i) :
    componentKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j x =
      ProbabilityTheory.acceptRejectKernel
        (ProbabilityTheory.proposalDensityKernel
          ((regimeMeasure μ₁ μ₂ j).restrict (regimeSet Ω₁ Ω₂ j))
          (fun a b ↦ ENNReal.ofReal (h i j a b)))
        (fun a b ↦
          ENNReal.ofReal (mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h i j a b))
        x := by
  have hq : Measurable (Function.uncurry (fun a b ↦ ENNReal.ofReal (h i j a b))) :=
    ENNReal.measurable_ofReal.comp (hh i j)
  have h_prob : (ProbabilityTheory.proposalDensityKernel
      ((regimeMeasure μ₁ μ₂ j).restrict (regimeSet Ω₁ Ω₂ j))
      (fun a b ↦ ENNReal.ofReal (h i j a b))) x Set.univ = 1 := measure_univ
  rw [ProbabilityTheory.proposalDensityKernel_apply' _ hq x Set.univ,
    Measure.restrict_univ] at h_prob
  exact componentKernel_eq_acceptRejectKernel_of_prob L hΩ₁ hΩ₂ μ₁ μ₂ hf₁ hf₂
    hf₁_nonneg hf₂_nonneg hh hh_nonneg i j hx h_prob

private theorem isFiniteMeasure_regimeWithDensity {Ω : Type*} [MeasurableSpace Ω]
    {Ω_k : Set Ω} {μ_k : Measure Ω} {f_k : Ω → ℝ}
    (hf_int : IntegrableOn f_k Ω_k μ_k) :
    IsFiniteMeasure ((μ_k.restrict Ω_k).withDensity (fun x ↦ ENNReal.ofReal (f_k x))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (lintegral_mono fun x ↦ Real.ofReal_le_eNorm (f_k x)).trans_lt hf_int.2

/-- The normalized augmented measure $\rho$ is a finite measure whenever $f_1, f_2$ are integrable
on $\Omega_1, \Omega_2$ respectively. -/
theorem isFiniteMeasure_augmentedMeasure {Ω : Type*} [MeasurableSpace Ω]
    {Ω₁ Ω₂ : Set Ω} {μ₁ μ₂ : Measure Ω} {f₁ f₂ : Ω → ℝ} {Z : ℝ}
    (hf₁_int : IntegrableOn f₁ Ω₁ μ₁) (hf₂_int : IntegrableOn f₂ Ω₂ μ₂) :
    IsFiniteMeasure (augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z) := by
  have := isFiniteMeasure_regimeWithDensity hf₁_int
  have := isFiniteMeasure_regimeWithDensity hf₂_int
  rw [augmentedMeasure_def, unnormAugmentedMeasure_def]
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

end Papers.arxiv_2206_05644
