module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jader E. Brasil, Elismar R. Oliveira,
   Rafael Rigão Souza, "Thermodynamic formalism for general iterated function systems with
   measures", arXiv:2211.04919, https://arxiv.org/abs/2211.04919. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Authors: Jader E. Brasil, Elismar R. Oliveira, Rafael Rigão Souza.
Title: "Thermodynamic formalism for general iterated function systems with measures",
arXiv:2211.04919 (arXiv:2211.04919v1), https://arxiv.org/abs/2211.04919.
Copyright © 2022 Jader E. Brasil, Elismar R. Oliveira, Rafael Rigão Souza.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties; see Section 5 (Disclaimer of Warranties and Limitation of
Liability) of CC BY 4.0. This Lean 4 module is an AI-generated formalization adapted from
the source preprint. No endorsement by the original authors is implied.
-/

public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2211_04919.Eigenmeasures
public import Papers.arxiv_2211_04919.Holonomic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Holonomic Liftings and Sharp Unit-Mass Characterization

Formalization of holonomic liftings of invariant probability measures from Section 4
(`\label{sec-holonomic}`, lines 780–805) of Jader E. Brasil, Elismar R. Oliveira, and Rafael
Rigão Souza, *Thermodynamic formalism for general iterated function systems with measures*
(`arXiv:2211.04919v1`, https://arxiv.org/abs/2211.04919), together with the sharp unit-mass
equivalence and an explicit $[0, 1]$ non-normalized counterexample.

## Main declarations

- `holonomicLiftingMeasure`, `normalizedLifting`, `fstMarginal_normalizedLifting`,
  `holonomicLifting`, `integral_thetaDiff_holonomicLifting`,
  `holonomicLifting_mem_holonomicProbSet_iff`,
  `holonomicLifting_mem_holonomicProbSet_iff_forall_support`: holonomic liftings and exact
  unit-mass characterization on $\mathrm{supp}(\nu)$.
- `ae_fstCondKernel_normalizedLifting`, `normalizedLifting_mem_holonomicProbSet_iff`,
  `holonomicLiftingOfNormalized`: unconditional normalized lifting theorem.
- `counterexampleIFSBranch`, `counterexampleIFSMass`, `isMeasuredIFS_counterexample`,
  `counterexampleEigenprob`, `counterexampleEigenprob_mem_ifsEigenprobSet_one`,
  `exists_nonHolonomic_holonomicLifting_counterexample`: explicit unnormalized `IFSm` witness on
  $X = \Theta = [0, 1]$.

## Source correspondence

- `arXiv:2211.04919v1`, Section 4 (`\label{sec-holonomic}`, lines 780–803):
  `holonomicLiftingMeasure`, `holonomicLifting`, `holonomicLifting_mem_holonomicProbSet_iff`,
  `normalizedLifting`, `holonomicLiftingOfNormalized`,
  `exists_nonHolonomic_holonomicLifting_counterexample`.

## Formalization Notes

- Section 4 (`arXiv:2211.04919v1`, lines 780–803): for a general (not necessarily normalized)
  `IFSm` $\mathcal{R}_q = (X, \tau, q)$ and $\nu \in \mathscr{M}_1(X)$ with
  $\mathcal{L}_q(\nu) = \nu$, the lifted measure $d\hat{\mu}(x, \theta) = dq_x(\theta)\,d\nu(x)$
  has total mass $\int_X q_x(\Theta)\,d\nu(x) = \mathcal{L}_q(\nu)(X) = 1$, so it is a probability
  measure (`holonomicLifting`). In passing from line 796 to line 800, however,
  $\int_X \int_\Theta f(x)\,dq_x(\theta)\,d\nu(x) = \int_X f(x) q_x(\Theta)\,d\nu(x)$, which agrees
  with $\int_X f(x)\,d\nu(x)$ for all $f \in C(X, \mathbb{R})$ if and only if $q_x(\Theta) = 1$ for
  $\nu$-almost every $x \in X$; similarly, the $X$-marginal of $\hat{\mu}$ is $q_x(\Theta)\,d\nu(x)$
  and its fiber disintegration is $q_x(\Theta)^{-1} q_x$ unless $q_x(\Theta) = 1$ $\nu$-a.e. We
  formalize the sharp equivalence (`holonomicLifting_mem_holonomicProbSet_iff`,
  `holonomicLifting_mem_holonomicProbSet_iff_forall_support`), the unconditional theorem for
  normalized systems (`normalizedLifting_mem_holonomicProbSet_iff`, `holonomicLiftingOfNormalized`),
  and an explicit `IFSm` on $X = \Theta = [0, 1]$ satisfying $(\tau 1)$ and $(q1)$–$(q4)$
  (`exists_nonHolonomic_holonomicLifting_counterexample`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2211_04919

/-! ### 3. Holonomic Liftings, Sharp Unit-Mass Criterion, and Compact-Interval Counterexample -/

section HolonomicLifting

section LiftingMeasureDef

variable {Θ X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Θ] [MeasurableSpace Θ] {τ : Θ → X → X} {q : X → Measure Θ}

/-- Composition-product measure $d\hat{\mu}(x, \theta) = dq_x(\theta)\,d\nu(x)$ on $X \times \Theta$
associated to an `IFSm` $(\tau, q)$ and $\nu \in \mathscr{M}_1(X)$. -/
noncomputable def holonomicLiftingMeasure (hR : IsMeasuredIFS τ q) (ν : ProbabilityMeasure X) :
    Measure (X × Θ) := (ν : Measure X) ⊗ₘ hR.kernel

theorem holonomicLiftingMeasure_def (hR : IsMeasuredIFS τ q) (ν : ProbabilityMeasure X) :
    holonomicLiftingMeasure hR ν = (ν : Measure X) ⊗ₘ hR.kernel := by rfl

/-- `holonomicLiftingMeasure hR ν` is always a finite Borel measure on $X \times \Theta$. -/
instance instIsFiniteMeasureHolonomicLiftingMeasure (hR : IsMeasuredIFS τ q)
    (ν : ProbabilityMeasure X) : IsFiniteMeasure (holonomicLiftingMeasure hR ν) := by
  rw [holonomicLiftingMeasure_def]; infer_instance

/-- For a normalized `IFSm` and any $\nu \in \mathscr{M}_1(X)$, `(ν : Measure X) ⊗ₘ q` is a Borel
probability measure on $X \times \Theta$. -/
noncomputable def normalizedLifting (hR : IsNormalizedMeasuredIFS τ q)
    (ν : ProbabilityMeasure X) : ProbabilityMeasure (X × Θ) :=
  ⟨holonomicLiftingMeasure hR.isMeasuredIFS ν, by
    have := hR.isMarkovKernel; rw [holonomicLiftingMeasure_def]; infer_instance⟩

theorem normalizedLifting_def (hR : IsNormalizedMeasuredIFS τ q) (ν : ProbabilityMeasure X) :
    (normalizedLifting hR ν : Measure (X × Θ)) = holonomicLiftingMeasure hR.isMeasuredIFS ν := by
  rfl

@[simp, grind =]
theorem coe_normalizedLifting (hR : IsNormalizedMeasuredIFS τ q) (ν : ProbabilityMeasure X) :
    (normalizedLifting hR ν : Measure (X × Θ)) = (ν : Measure X) ⊗ₘ hR.isMeasuredIFS.kernel := by
  rfl

/-- The first-coordinate marginal of `normalizedLifting hR ν` is $\nu$. -/
@[simp, grind =]
theorem fstMarginal_normalizedLifting (hR : IsNormalizedMeasuredIFS τ q)
    (ν : ProbabilityMeasure X) : fstMarginal (normalizedLifting hR ν) = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  have := hR.isMarkovKernel; rw [coe_fstMarginal, coe_normalizedLifting, Measure.fst_compProd]

end LiftingMeasureDef

section LiftingMass

variable {Θ X : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] [TopologicalSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace (Θ × X)] [BorelSpace X]
  {τ : Θ → X → X} {q : X → Measure Θ}

/-- Real total mass of `holonomicLiftingMeasure hR ν` equals $\mathcal{L}_q(\nu)(X)$. -/
theorem holonomicLiftingMeasure_real_univ (hR : IsMeasuredIFS τ q) (ν : ProbabilityMeasure X) :
    (holonomicLiftingMeasure hR ν).real Set.univ =
      (ifsMarkovMeasure hR (ν : Measure X)).real Set.univ := by
  rw [ifsMarkovMeasure_def, Measure.real, Measure.real,
    Measure.map_apply hR.isContinuousIFS.measurable_uncurry_swap MeasurableSet.univ,
    Set.preimage_univ, holonomicLiftingMeasure_def]

end LiftingMass

section GeneralIFSm

variable {Θ X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  {τ : Θ → X → X} {q : X → Measure Θ}

/-- When $\nu \in \mathcal{G}^*(q, 1)$, `holonomicLiftingMeasure hR ν` has total mass $1$. -/
theorem isProbabilityMeasure_holonomicLiftingMeasure (hR : IsMeasuredIFS τ q)
    {ν : ProbabilityMeasure X} (hν : ν ∈ ifsEigenprobSet hR 1) :
    IsProbabilityMeasure (holonomicLiftingMeasure hR ν) := ⟨by
  have hreal : (holonomicLiftingMeasure hR ν).real Set.univ = 1 := by
    rw [holonomicLiftingMeasure_real_univ,
      ← eq_ifsMarkovMeasure_real_univ_of_mem_ifsEigenprobSet hR hν]
  rw [← ENNReal.ofReal_toReal (measure_ne_top (holonomicLiftingMeasure hR ν) Set.univ)]
  simpa [Measure.real] using congrArg ENNReal.ofReal hreal⟩

/-- Bundled probability measure $d\hat{\mu}(x, \theta) = dq_x(\theta)\,d\nu(x)$ for
$\nu \in \mathcal{G}^*(q, 1)$. -/
noncomputable def holonomicLifting (hR : IsMeasuredIFS τ q) {ν : ProbabilityMeasure X}
    (hν : ν ∈ ifsEigenprobSet hR 1) : ProbabilityMeasure (X × Θ) :=
  ⟨holonomicLiftingMeasure hR ν, isProbabilityMeasure_holonomicLiftingMeasure hR hν⟩

theorem holonomicLifting_def (hR : IsMeasuredIFS τ q) {ν : ProbabilityMeasure X}
    (hν : ν ∈ ifsEigenprobSet hR 1) :
    holonomicLifting hR hν =
      ⟨holonomicLiftingMeasure hR ν, isProbabilityMeasure_holonomicLiftingMeasure hR hν⟩ := by rfl

@[simp, grind =]
theorem coe_holonomicLifting (hR : IsMeasuredIFS τ q) {ν : ProbabilityMeasure X}
    (hν : ν ∈ ifsEigenprobSet hR 1) :
    (holonomicLifting hR hν : Measure (X × Θ)) = holonomicLiftingMeasure hR ν := by rfl

/-- Expectation of `thetaDiff` against `holonomicLifting hR hν`:
$\int_\Omega df \, d\hat{\mu} = \int_X f(x)(1 - q_x(\Theta))\,d\nu(x)$. -/
theorem integral_thetaDiff_holonomicLifting (hR : IsMeasuredIFS τ q) {ν : ProbabilityMeasure X}
    (hν : ν ∈ ifsEigenprobSet hR 1) (f : C(X, ℝ)) :
    ∫ p, thetaDiff hR.isContinuousIFS f p ∂(holonomicLifting hR hν : Measure (X × Θ)) =
      ∫ x, f x * (1 - (q x).real Set.univ) ∂(ν : Measure X) := by
  have hint_diff : Integrable (thetaDiff hR.isContinuousIFS f) ((ν : Measure X) ⊗ₘ hR.kernel) :=
    (thetaDiff hR.isContinuousIFS f).continuous.integrable_of_compactSpace
  rw [coe_holonomicLifting, holonomicLiftingMeasure_def, Measure.integral_compProd hint_diff]
  have hfiber : ∀ x : X,
      (∫ θ, thetaDiff hR.isContinuousIFS f (x, θ) ∂hR.kernel x) =
        ifsTransferOp hR f x - f x * (q x).real Set.univ := fun x ↦ by
    have := hR.isFiniteMeasure x
    have hfτ : Integrable (fun θ : Θ ↦ f (τ θ x)) (q x) :=
      (f.continuous.comp (hR.isContinuousIFS.continuous_eval x)).integrable_of_compactSpace
    rw [hR.kernel_apply]; simp_rw [thetaDiff_apply]
    rw [integral_sub hfτ (integrable_const _), ← ifsTransferOp_apply, integral_const, smul_eq_mul,
      mul_comm]
  simp_rw [hfiber]
  have hint_fq : Integrable (fun x : X ↦ f x * (q x).real Set.univ) (ν : Measure X) :=
    (f.continuous.mul hR.continuous_mass).integrable_of_compactSpace
  have heig : ∫ x, ifsTransferOp hR f x ∂(ν : Measure X) = ∫ x, f x ∂(ν : Measure X) := by
    simpa using (mem_ifsEigenprobSet_iff_forall_integral hR).mp hν f
  rw [integral_sub (ifsTransferOp hR f).continuous.integrable_of_compactSpace hint_fq, heig,
    ← integral_sub f.continuous.integrable_of_compactSpace hint_fq]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

/-- **Sharp holonomic-lifting characterization**: for $\nu \in \mathcal{G}^*(q, 1)$,
`holonomicLifting hR hν ∈ holonomicProbSet τ ↔ ∀ᵐ x ∂ν, (q x).real Set.univ = 1`. -/
theorem holonomicLifting_mem_holonomicProbSet_iff (hR : IsMeasuredIFS τ q)
    {ν : ProbabilityMeasure X} (hν : ν ∈ ifsEigenprobSet hR 1) :
    holonomicLifting hR hν ∈ holonomicProbSet τ ↔
      ∀ᵐ x ∂(ν : Measure X), (q x).real Set.univ = 1 := by
  rw [mem_holonomicProbSet_iff, isHolonomicProb_iff_forall_thetaDiff hR.isContinuousIFS]
  refine ⟨fun hhol ↦ ?_, fun hae f ↦ ?_⟩
  · let g : C(X, ℝ) := ⟨fun x ↦ 1 - (q x).real Set.univ, continuous_const.sub hR.continuous_mass⟩
    have hg0 := hhol g; rw [integral_thetaDiff_holonomicLifting hR hν g] at hg0
    have hint : Integrable (fun x : X ↦ g x * (1 - (q x).real Set.univ)) (ν : Measure X) :=
      (g.continuous.mul (continuous_const.sub hR.continuous_mass)).integrable_of_compactSpace
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ mul_self_nonneg _) hint).mp hg0]
      with x hx
    have hsq : (1 - (q x).real Set.univ) * (1 - (q x).real Set.univ) = 0 := hx
    exact (sub_eq_zero.mp (mul_self_eq_zero.mp hsq)).symm
  · rw [integral_thetaDiff_holonomicLifting hR hν f]
    have hzero : (fun x : X ↦ f x * (1 - (q x).real Set.univ)) =ᵐ[(ν : Measure X)]
        fun _ ↦ (0 : ℝ) := by filter_upwards [hae] with x hx using by simp [hx]
    rw [integral_congr_ae hzero, integral_zero]

/-- Support version of `holonomicLifting_mem_holonomicProbSet_iff`: `holonomicLifting hR hν` is
holonomic if and only if $q_x(\Theta) = 1$ for every $x \in \mathrm{supp}(\nu)$. -/
theorem holonomicLifting_mem_holonomicProbSet_iff_forall_support (hR : IsMeasuredIFS τ q)
    {ν : ProbabilityMeasure X} (hν : ν ∈ ifsEigenprobSet hR 1) :
    holonomicLifting hR hν ∈ holonomicProbSet τ ↔
      ∀ x ∈ (ν : Measure X).support, (q x).real Set.univ = 1 := by
  rw [holonomicLifting_mem_holonomicProbSet_iff hR hν]
  exact ⟨fun hae ↦ Measure.support_subset_of_isClosed
      (isClosed_eq hR.continuous_mass continuous_const) hae,
    fun hsupp ↦ by filter_upwards [Measure.support_mem_ae (μ := (ν : Measure X))] with x hx
                   exact hsupp x hx⟩

end GeneralIFSm

section NormalizedIFSm

/-- For $\nu$-almost every $x \in X$, `fstCondKernel (normalizedLifting hR ν) x = q x`. -/
theorem ae_fstCondKernel_normalizedLifting {Θ X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {τ : Θ → X → X} {q : X → Measure Θ} (hR : IsNormalizedMeasuredIFS τ q)
    (ν : ProbabilityMeasure X) :
    ∀ᵐ x ∂(ν : Measure X), fstCondKernel (normalizedLifting hR ν) x = q x := by
  have := hR.isMarkovKernel
  have hae : hR.isMeasuredIFS.kernel =ᵐ[(fstMarginal (normalizedLifting hR ν) : Measure X)]
      fstCondKernel (normalizedLifting hR ν) := by
    refine ae_eq_fstCondKernel_of_compProd_eq (normalizedLifting hR ν) ?_
    rw [fstMarginal_normalizedLifting, coe_normalizedLifting]
  rw [fstMarginal_normalizedLifting] at hae
  filter_upwards [hae] with x hx using hx.symm.trans (hR.isMeasuredIFS.kernel_apply x)

variable {Θ X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  {τ : Θ → X → X} {q : X → Measure Θ}

/-- Agreement of `normalizedLifting` and `holonomicLifting` for $\nu \in \mathcal{G}^*(q, 1)$. -/
@[grind =]
theorem holonomicLifting_eq_normalizedLifting (hR : IsNormalizedMeasuredIFS τ q)
    {ν : ProbabilityMeasure X} (hν : ν ∈ ifsEigenprobSet hR.isMeasuredIFS 1) :
    holonomicLifting hR.isMeasuredIFS hν = normalizedLifting hR ν :=
  ProbabilityMeasure.toMeasure_injective rfl

/-- Expectation of `thetaDiff` against `normalizedLifting hR ν`. -/
theorem integral_thetaDiff_normalizedLifting (hR : IsNormalizedMeasuredIFS τ q)
    (ν : ProbabilityMeasure X) (f : C(X, ℝ)) :
    ∫ p, thetaDiff hR.isMeasuredIFS.isContinuousIFS f p
        ∂(normalizedLifting hR ν : Measure (X × Θ)) =
      ∫ x, ifsTransferOp hR.isMeasuredIFS f x ∂(ν : Measure X) - ∫ x, f x ∂(ν : Measure X) := by
  have hτ := hR.isMeasuredIFS.isContinuousIFS
  have hint₁ : Integrable (fun p : X × Θ ↦ f (τ p.2 p.1))
      (normalizedLifting hR ν : Measure (X × Θ)) :=
    (f.continuous.comp (hτ.continuous_uncurry.comp continuous_swap)).integrable_of_compactSpace
  have hint₂ : Integrable (fun p : X × Θ ↦ f p.1) (normalizedLifting hR ν : Measure (X × Θ)) :=
    (f.continuous.comp continuous_fst).integrable_of_compactSpace
  simp_rw [thetaDiff_apply]
  rw [integral_sub hint₁ hint₂]
  have h1 : ∫ p, f (τ p.2 p.1) ∂(normalizedLifting hR ν : Measure (X × Θ)) =
      ∫ x, ifsTransferOp hR.isMeasuredIFS f x ∂(ν : Measure X) := by
    rw [coe_normalizedLifting] at hint₁ ⊢; rw [Measure.integral_compProd hint₁]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [hR.isMeasuredIFS.kernel_apply, ← ifsTransferOp_apply]
  have h2 : ∫ p, f p.1 ∂(normalizedLifting hR ν : Measure (X × Θ)) = ∫ x, f x ∂(ν : Measure X) := by
    rw [← integral_fstMarginal (normalizedLifting hR ν), fstMarginal_normalizedLifting]
    rw [fstMarginal_normalizedLifting]; exact f.continuous.aestronglyMeasurable
  rw [h1, h2]

/-- **Normalized holonomic lifting equivalence**: `normalizedLifting hR ν ∈ holonomicProbSet τ ↔
ν ∈ ifsEigenprobSet hR.isMeasuredIFS 1`. -/
theorem normalizedLifting_mem_holonomicProbSet_iff (hR : IsNormalizedMeasuredIFS τ q)
    (ν : ProbabilityMeasure X) :
    normalizedLifting hR ν ∈ holonomicProbSet τ ↔ ν ∈ ifsEigenprobSet hR.isMeasuredIFS 1 := by
  rw [mem_holonomicProbSet_iff,
    isHolonomicProb_iff_forall_thetaDiff hR.isMeasuredIFS.isContinuousIFS,
    mem_ifsEigenprobSet_iff_forall_integral]
  exact forall_congr' fun _ ↦ by rw [integral_thetaDiff_normalizedLifting, one_mul, sub_eq_zero]

/-- Complete normalized holonomic-lifting package for $\mathcal{L}_q(\nu) = \nu$. -/
theorem holonomicLiftingOfNormalized (hR : IsNormalizedMeasuredIFS τ q)
    {ν : ProbabilityMeasure X} (hν : ifsMarkovProb hR ν = ν) :
    normalizedLifting hR ν ∈ holonomicProbSet τ ∧ fstMarginal (normalizedLifting hR ν) = ν ∧
      (∀ᵐ x ∂(ν : Measure X), fstCondKernel (normalizedLifting hR ν) x = q x) :=
  ⟨(normalizedLifting_mem_holonomicProbSet_iff hR ν).mpr
      ((mem_ifsEigenprobSet_one_iff_ifsMarkovProb hR).mpr hν),
    fstMarginal_normalizedLifting hR ν, ae_fstCondKernel_normalizedLifting hR ν⟩

end NormalizedIFSm

/-! ### 4. Counterexample on $X = \Theta = [0, 1]$ for Unnormalized `IFSm` -/

section Counterexample

/-- Branch family $\tau_\theta(x) = 1 - x$ on `unitInterval` ($[0, 1] \subseteq \mathbb{R}$). -/
def counterexampleIFSBranch (_θ x : unitInterval) : unitInterval := unitInterval.symm x

theorem counterexampleIFSBranch_def (θ x : unitInterval) :
    counterexampleIFSBranch θ x = unitInterval.symm x := by rfl

@[simp, grind =]
theorem coe_counterexampleIFSBranch (θ x : unitInterval) :
    (counterexampleIFSBranch θ x : ℝ) = 1 - (x : ℝ) := by rfl

/-- Fiber measure family $q_x = (\frac{1}{2} + \frac{3}{2} x)\,\delta_0$ on `unitInterval`. -/
noncomputable def counterexampleIFSMass (x : unitInterval) : Measure unitInterval :=
  ENNReal.ofReal (1 / 2 + (3 / 2 : ℝ) * (x : ℝ)) • Measure.dirac (0 : unitInterval)

theorem counterexampleIFSMass_def (x : unitInterval) :
    counterexampleIFSMass x =
      ENNReal.ofReal (1 / 2 + (3 / 2 : ℝ) * (x : ℝ)) • Measure.dirac (0 : unitInterval) := by rfl

private lemma counterexample_weight_pos (x : unitInterval) :
    0 < (1 / 2 : ℝ) + (3 / 2 : ℝ) * (x : ℝ) := by have := x.2.1; linarith

private lemma counterexample_weight_le_two (x : unitInterval) :
    (1 / 2 : ℝ) + (3 / 2 : ℝ) * (x : ℝ) ≤ 2 := by have := x.2.2; linarith

@[simp, grind =]
theorem counterexampleIFSMass_real_univ (x : unitInterval) :
    (counterexampleIFSMass x).real Set.univ = 1 / 2 + (3 / 2 : ℝ) * (x : ℝ) := by
  rw [counterexampleIFSMass_def, Measure.real, smul_apply, measure_univ, smul_eq_mul, mul_one,
    ENNReal.toReal_ofReal (counterexample_weight_pos x).le]

/-- `(counterexampleIFSBranch, counterexampleIFSMass)` satisfies all `IFSm` axioms on $[0, 1]$. -/
theorem isMeasuredIFS_counterexample :
    IsMeasuredIFS counterexampleIFSBranch counterexampleIFSMass := by
  rw [isMeasuredIFS_iff_continuousMap]
  have hτ : IsContinuousIFS counterexampleIFSBranch :=
    isContinuousIFS_iff.mpr (unitInterval.continuous_symm.comp continuous_snd)
  have hbdd : BddAbove
      ((fun x : unitInterval ↦ (counterexampleIFSMass x).real Set.univ) '' Set.univ) :=
    ⟨2, by rintro _ ⟨x, -, rfl⟩; dsimp only; rw [counterexampleIFSMass_real_univ]
           exact counterexample_weight_le_two x⟩
  have hinf : 0 < infMass counterexampleIFSMass := by
    rw [infMass_def]
    refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
      (le_csInf (Set.univ_nonempty.image _) ?_)
    rintro _ ⟨x, -, rfl⟩; dsimp only; rw [counterexampleIFSMass_real_univ]; have := x.2.1; linarith
  have hmeas : ∀ A : Set unitInterval, MeasurableSet A →
      Measurable (fun x : unitInterval ↦ counterexampleIFSMass x A) := fun A hA ↦ by
    have hw : Measurable (fun x : unitInterval ↦
        ENNReal.ofReal (1 / 2 + (3 / 2 : ℝ) * (x : ℝ))) :=
      (continuous_const.add (continuous_const.mul continuous_subtype_val)).measurable.ennreal_ofReal
    have heq : (fun x : unitInterval ↦ counterexampleIFSMass x A) =
        fun x : unitInterval ↦
          ENNReal.ofReal (1 / 2 + (3 / 2 : ℝ) * (x : ℝ)) * Measure.dirac 0 A := by
      ext x; simp [counterexampleIFSMass_def, Measure.dirac_apply' _ hA]
    rw [heq]; exact hw.mul measurable_const
  have hcont : ∀ g : C(unitInterval, ℝ),
      Continuous (fun x : unitInterval ↦ ∫ θ, g θ ∂counterexampleIFSMass x) := fun g ↦ by
    have heq : (fun x : unitInterval ↦ ∫ θ, g θ ∂counterexampleIFSMass x) =
        fun x : unitInterval ↦ (1 / 2 + (3 / 2 : ℝ) * (x : ℝ)) * g 0 := by
      ext x; rw [counterexampleIFSMass_def, integral_smul_measure, integral_dirac, smul_eq_mul,
        ENNReal.toReal_ofReal (counterexample_weight_pos x).le]
    rw [heq]
    exact (continuous_const.add (continuous_const.mul continuous_subtype_val)).mul continuous_const
  exact ⟨hτ, ⟨fun _ ↦ ⟨by simp [counterexampleIFSMass_def, ENNReal.ofReal_lt_top]⟩, hbdd⟩,
    ⟨Set.univ_nonempty, hinf⟩, hmeas, hcont⟩

/-- Invariant probability measure $\nu = \frac{2}{3}\delta_0 + \frac{1}{3}\delta_1$ on $[0, 1]$. -/
noncomputable def counterexampleEigenprob : ProbabilityMeasure unitInterval :=
  ⟨(2 / 3 : ℝ≥0) • Measure.dirac (0 : unitInterval) +
      (1 / 3 : ℝ≥0) • Measure.dirac (1 : unitInterval), ⟨by
    simp only [FunLike.coe_add, Pi.add_apply, Measure.coe_nnreal_smul_apply, measure_univ,
      mul_one, ← ENNReal.coe_add]; norm_cast; norm_num⟩⟩

theorem counterexampleEigenprob_def :
    (counterexampleEigenprob : Measure unitInterval) =
      (2 / 3 : ℝ≥0) • Measure.dirac (0 : unitInterval) +
        (1 / 3 : ℝ≥0) • Measure.dirac (1 : unitInterval) := by rfl

private lemma integral_counterexampleEigenprob (f : C(unitInterval, ℝ)) :
    ∫ x, f x ∂(counterexampleEigenprob : Measure unitInterval) =
      (2 / 3 : ℝ) * f 0 + (1 / 3 : ℝ) * f 1 := by
  rw [counterexampleEigenprob_def,
    integral_add_measure f.continuous.integrable_of_compactSpace
      f.continuous.integrable_of_compactSpace,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac, integral_dirac]
  simp [NNReal.smul_def]

/-- `counterexampleEigenprob` belongs to $\mathcal{G}^*(q, 1)$, i.e., $\mathcal{L}_q(\nu) = \nu$. -/
theorem counterexampleEigenprob_mem_ifsEigenprobSet_one :
    counterexampleEigenprob ∈ ifsEigenprobSet isMeasuredIFS_counterexample 1 := by
  rw [mem_ifsEigenprobSet_iff_forall_integral]; intro f
  rw [integral_counterexampleEigenprob (ifsTransferOp isMeasuredIFS_counterexample f),
    integral_counterexampleEigenprob f, one_mul]
  have hB0 : ifsTransferOp isMeasuredIFS_counterexample f 0 = (1 / 2 : ℝ) * f 1 := by
    rw [ifsTransferOp_apply, counterexampleIFSMass_def, integral_smul_measure, integral_dirac,
      counterexampleIFSBranch_def, unitInterval.symm_zero, smul_eq_mul]
    have hval : (1 / 2 : ℝ) + (3 / 2 : ℝ) * ((0 : unitInterval) : ℝ) = 1 / 2 := by norm_num
    rw [hval, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hB1 : ifsTransferOp isMeasuredIFS_counterexample f 1 = 2 * f 0 := by
    rw [ifsTransferOp_apply, counterexampleIFSMass_def, integral_smul_measure, integral_dirac,
      counterexampleIFSBranch_def, unitInterval.symm_one, smul_eq_mul]
    have hval : (1 / 2 : ℝ) + (3 / 2 : ℝ) * ((1 : unitInterval) : ℝ) = 2 := by norm_num
    rw [hval, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hB0, hB1]; ring

/-- The lifted measure $dq_x(\theta)\,d\nu(x)$ for `counterexampleEigenprob` is neither holonomic
nor has first-coordinate marginal $\nu$. -/
theorem counterexample_holonomicLifting_notMem_and_fstMarginal_ne :
    holonomicLifting isMeasuredIFS_counterexample
        counterexampleEigenprob_mem_ifsEigenprobSet_one ∉
      holonomicProbSet counterexampleIFSBranch ∧
    fstMarginal (holonomicLifting isMeasuredIFS_counterexample
        counterexampleEigenprob_mem_ifsEigenprobSet_one) ≠ counterexampleEigenprob := by
  let μHat := holonomicLifting isMeasuredIFS_counterexample
    counterexampleEigenprob_mem_ifsEigenprobSet_one
  let fId : C(unitInterval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hdiff : ∫ p, thetaDiff isMeasuredIFS_counterexample.isContinuousIFS fId p
      ∂(μHat : Measure (unitInterval × unitInterval)) = -(1 / 3 : ℝ) := by
    rw [integral_thetaDiff_holonomicLifting]
    let h : C(unitInterval, ℝ) :=
      ⟨fun x ↦ fId x * (1 - (counterexampleIFSMass x).real Set.univ),
        fId.continuous.mul (continuous_const.sub isMeasuredIFS_counterexample.continuous_mass)⟩
    change ∫ x, h x ∂(counterexampleEigenprob : Measure unitInterval) = -(1 / 3 : ℝ)
    rw [integral_counterexampleEigenprob h]; simp [h, fId]; norm_num
  refine ⟨fun hmem ↦ ?_, fun hmarg ↦ ?_⟩
  · have h0 := (isHolonomicProb_iff_forall_thetaDiff
      isMeasuredIFS_counterexample.isContinuousIFS).mp (mem_holonomicProbSet_iff.mp hmem) fId
    rw [hdiff] at h0; norm_num at h0
  · have hint_eq : ∫ x, fId x ∂(fstMarginal μHat : Measure unitInterval) =
        ∫ x, fId x ∂(counterexampleEigenprob : Measure unitInterval) := by rw [hmarg]
    have hlhs : ∫ x, fId x ∂(fstMarginal μHat : Measure unitInterval) = 2 / 3 := by
      have hint_p : Integrable (fun p : unitInterval × unitInterval ↦ fId p.1)
          ((counterexampleEigenprob : Measure unitInterval) ⊗ₘ
            isMeasuredIFS_counterexample.kernel) :=
        (fId.continuous.comp continuous_fst).integrable_of_compactSpace
      rw [integral_fstMarginal μHat fId.continuous.aestronglyMeasurable,
        coe_holonomicLifting, holonomicLiftingMeasure_def, Measure.integral_compProd hint_p]
      let g : C(unitInterval, ℝ) :=
        ⟨fun x ↦ fId x * (counterexampleIFSMass x).real Set.univ,
          fId.continuous.mul isMeasuredIFS_counterexample.continuous_mass⟩
      have hfg : (fun x : unitInterval ↦
          ∫ _ : unitInterval, fId x ∂isMeasuredIFS_counterexample.kernel x) = g := by
        ext x; have := isMeasuredIFS_counterexample.isFiniteMeasure x
        rw [isMeasuredIFS_counterexample.kernel_apply, integral_const, smul_eq_mul, mul_comm]; rfl
      rw [hfg, integral_counterexampleEigenprob g]; simp [g, fId]; norm_num
    have hrhs : ∫ x, fId x ∂(counterexampleEigenprob : Measure unitInterval) = 1 / 3 := by
      rw [integral_counterexampleEigenprob fId]; simp [fId]
    rw [hlhs, hrhs] at hint_eq; norm_num at hint_eq

/-- Compact-interval witness showing that without unit fiber mass on $\mathrm{supp}(\nu)$,
an `IFSm` on $[0, 1]$ admits $\nu \in \mathcal{G}^*(q, 1)$ whose lifting is non-holonomic with
first-coordinate marginal distinct from $\nu$. -/
theorem exists_nonHolonomic_holonomicLifting_counterexample :
    ∃ (τ : unitInterval → unitInterval → unitInterval) (q : unitInterval → Measure unitInterval)
      (hR : IsMeasuredIFS τ q) (ν : ProbabilityMeasure unitInterval)
      (hν : ν ∈ ifsEigenprobSet hR 1),
      holonomicLifting hR hν ∉ holonomicProbSet τ ∧ fstMarginal (holonomicLifting hR hν) ≠ ν :=
  ⟨counterexampleIFSBranch, counterexampleIFSMass, isMeasuredIFS_counterexample,
    counterexampleEigenprob, counterexampleEigenprob_mem_ifsEigenprobSet_one,
    counterexample_holonomicLifting_notMem_and_fstMarginal_ne⟩

end Counterexample
end HolonomicLifting

end Papers.arxiv_2211_04919
