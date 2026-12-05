module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nickos Papadatos, "Order statistics from
   exchangeable random variables are always sufficient", arXiv:2206.00044 (v1),
   https://arxiv.org/abs/2206.00044. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.Exchangeability.ProductKernel
public import PaperLib.Probability.Kernel.SharedCondLaw
public import PaperLib.Statistics.Dependence.OrderStatistics
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Notation
public import Papers.arxiv_2206_00044.SymmetricSigmaField

import PaperLib.Probability.Exchangeability.Symmetrization
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Conditional Expectations and Conditional Distributions Given Order Statistics

This module formalizes the core probabilistic results of Nickos Papadatos's paper *Order statistics
from exchangeable random variables are always sufficient* (`arXiv:2206.00044v1`):

- the permutation-averaging identity over $S_n$ (`permAvg_orderStatVec_eq`, Eq. (2));
- the conditional-expectation set-integral identity over $\sigma(\mathbf{Y})$
  (`setIntegral_eq_permAvg_orderStatVec`, Eq. (1));
- the conditional-expectation formula $\mathbb{E}[g(\mathbf{X}) \mid \mathbf{Y}] =
  \frac{1}{n!} \sum_{\boldsymbol{\pi}} g(Y_{\pi(1)}, \ldots, Y_{\pi(n)})$ almost surely
  (`condExp_comp_orderStatVec_ae_eq`, Theorem 1);
- the universal conditional distribution formula for $\mathbf{X}$ given $\mathbf{Y}$
  (`condProb_orderStatVec_ae_eq`, Corollary 1) together with the parameter-free Markov kernel
  `orderStatCondKernel`, the disintegration `map_orderStatVec_prod_eq_compProd`, regular conditional
  distributions (`condDistrib_orderStatVec_ae_eq`, `isRegularCondDist_orderStatCondKernel`), and
  distribution-freeness across exchangeable random vectors (`sharedCondLaw_orderStatVec`).

## Main declarations

- `Papers.arxiv_2206_00044.sum_perm_orderStatVec_eq`,
  `Papers.arxiv_2206_00044.permAvg_orderStatVec_eq`: permutation-averaging identity Eq. (2).
- `Papers.arxiv_2206_00044.setIntegral_eq_permAvg_orderStatVec`: set-integral identity Eq. (1).
- `Papers.arxiv_2206_00044.condExp_comp_orderStatVec_ae_eq`,
  `Papers.arxiv_2206_00044.condExp_comp_orderStatVec_ae_eq_coords`,
  `Papers.arxiv_2206_00044.condExp_comp_paperLib_orderStatVec_ae_eq`: Theorem 1 (`theo.1`).
- `Papers.arxiv_2206_00044.orderStatCondKernel`,
  `Papers.arxiv_2206_00044.isMarkovKernel_orderStatCondKernel`,
  `Papers.arxiv_2206_00044.condProb_orderStatVec_ae_eq`,
  `Papers.arxiv_2206_00044.map_orderStatVec_prod_eq_compProd`,
  `Papers.arxiv_2206_00044.hasCondDistrib_orderStatVec`,
  `Papers.arxiv_2206_00044.condDistrib_orderStatVec_ae_eq`,
  `Papers.arxiv_2206_00044.isRegularCondDist_orderStatCondKernel`,
  `Papers.arxiv_2206_00044.sharedCondLaw_orderStatVec`,
  `Papers.arxiv_2206_00044.exists_exchangeable_condExp_witness`: Corollary 1 (`cor.1`),
  distribution-freeness of the conditional law of $\mathbf{X}$ given $\mathbf{Y}$, and a
  non-degenerate $n = 2$ exchangeable witness.

## Source correspondence

- `main.tex` (lines 99–108, 146–230):
  Eq. , Eq. , Theorem , Corollary .

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_00044

open MeasureTheory Set Finset ProbabilityTheory
open scoped ENNReal ProbabilityTheory

section PermutationAverages

/-- Summing any function over all coordinate permutations of the order-statistic vector
`orderStatVec n x` equals summing over all coordinate permutations of `x`. -/
theorem sum_perm_orderStatVec_eq {E : Type*} [AddCommMonoid E] {n : ℕ}
    (g : (Fin n → ℝ) → E) (x : Fin n → ℝ) :
    ∑ σ : Equiv.Perm (Fin n), g (fun i ↦ orderStatVec n x (σ i)) =
      ∑ σ : Equiv.Perm (Fin n), g (fun i ↦ x (σ i)) := by
  refine Fintype.sum_equiv (Equiv.mulLeft (Tuple.sort x)) _ _ fun σ ↦ ?_
  have hcoord : (fun i ↦ orderStatVec n x (σ i)) = fun i ↦ x ((Tuple.sort x * σ) i) := by
    ext i
    rw [orderStatVec_eq_comp_sort]
    rfl
  rw [hcoord]
  rfl

/-- Permutation-averaging identity (Eq. (2)):
$\frac{1}{n!} \sum_{\boldsymbol{\pi}} g(Y_{\pi(1)}, \ldots, Y_{\pi(n)}) =
\frac{1}{n!} \sum_{\boldsymbol{\pi}} g(X_{\pi(1)}, \ldots, X_{\pi(n)})$. -/
theorem permAvg_orderStatVec_eq {n : ℕ} (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), g (fun i ↦ orderStatVec n x (σ i)) =
      (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), g (fun i ↦ x (σ i)) := by
  rw [sum_perm_orderStatVec_eq]

private lemma measurable_permAvg {n : ℕ} {g : (Fin n → ℝ) → ℝ} (hg : Measurable g) :
    Measurable fun y : Fin n → ℝ ↦
      (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), g (fun i ↦ y (σ i)) := by
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum Finset.univ fun σ _ ↦ ?_
  exact hg.comp (Measurable.of_eval fun i ↦ measurable_pi_apply (σ i))

private lemma stronglyMeasurable_comap_permAvg_orderStatVec {Ω : Type*}
    {n : ℕ} (X : Ω → Fin n → ℝ) {g : (Fin n → ℝ) → ℝ} (hg : Measurable g) :
    StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ orderStatVec n (X ω)) inferInstance]
      (fun ω ↦ (n.factorial : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), g (fun i ↦ orderStatVec n (X ω) (σ i))) := by
  have hm : Measurable[MeasurableSpace.comap (fun ω ↦ orderStatVec n (X ω)) inferInstance]
      (fun ω ↦ orderStatVec n (X ω)) :=
    measurable_iff_comap_le.mpr le_rfl
  exact ((measurable_permAvg hg).comp hm).stronglyMeasurable

/-- For an exchangeable measurable random vector $\mathbf{X}$ with $\mathbb{E}|g(\mathbf{X})| <
\infty$, every coordinate permutation $g(X_{\sigma(1)}, \ldots, X_{\sigma(n)})$ is integrable. -/
lemma integrable_comp_perm_of_isExchangeable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Ω → Fin n → ℝ} (hX : Measurable X)
    (hX_exch : ProbabilityTheory.IsExchangeable X P) {g : (Fin n → ℝ) → ℝ} (hg : Measurable g)
    (hint : Integrable (fun ω ↦ g (X ω)) P) (σ : Equiv.Perm (Fin n)) :
    Integrable (fun ω ↦ g (fun i ↦ X ω (σ i))) P :=
  (hX_exch.integrable_comp_perm_iff hX.aemeasurable hg.aestronglyMeasurable σ).mpr hint

/-- For an exchangeable measurable random vector $\mathbf{X}$ with $\mathbb{E}|g(\mathbf{X})| <
\infty$, every coordinate permutation $g(Y_{\sigma(1)}, \ldots, Y_{\sigma(n)})$ of the order
statistics is integrable. -/
lemma integrable_orderStatVec_comp_perm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Ω → Fin n → ℝ} (hX : Measurable X)
    (hX_exch : ProbabilityTheory.IsExchangeable X P) {g : (Fin n → ℝ) → ℝ} (hg : Measurable g)
    (hint : Integrable (fun ω ↦ g (X ω)) P) (σ : Equiv.Perm (Fin n)) :
    Integrable (fun ω ↦ g (fun i ↦ orderStatVec n (X ω) (σ i))) P := by
  have hmeas : Measurable (fun ω ↦ g (fun i ↦ orderStatVec n (X ω) (σ i))) := by
    refine hg.comp ?_
    exact (Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)).comp
      ((measurable_orderStatVec n).comp hX)
  have hbound : Integrable (fun ω ↦ ∑ τ : Equiv.Perm (Fin n), ‖g (fun i ↦ X ω (τ i))‖) P :=
    integrable_finsetSum Finset.univ fun τ _ ↦
      (integrable_comp_perm_of_isExchangeable hX hX_exch hg hint τ).norm
  refine hbound.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hcoord : (fun i ↦ orderStatVec n (X ω) (σ i)) =
      fun i ↦ X ω ((Tuple.sort (X ω) * σ) i) := by
    ext i
    rw [orderStatVec_eq_comp_sort]
    rfl
  rw [hcoord]
  exact Finset.single_le_sum (fun τ _ ↦ norm_nonneg (g (fun i ↦ X ω (τ i))))
    (Finset.mem_univ (Tuple.sort (X ω) * σ))

/-- The permutation average $\frac{1}{n!} \sum_{\boldsymbol{\pi}} g(Y_{\pi(1)}, \ldots,
Y_{\pi(n)})$ is integrable whenever $g(\mathbf{X})$ is integrable and $\mathbf{X}$ is
exchangeable. -/
lemma integrable_permAvg_orderStatVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Ω → Fin n → ℝ} (hX : Measurable X)
    (hX_exch : ProbabilityTheory.IsExchangeable X P) {g : (Fin n → ℝ) → ℝ} (hg : Measurable g)
    (hint : Integrable (fun ω ↦ g (X ω)) P) :
    Integrable (fun ω ↦ (n.factorial : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin n), g (fun i ↦ orderStatVec n (X ω) (σ i))) P :=
  (integrable_finsetSum Finset.univ fun σ _ ↦
    integrable_orderStatVec_comp_perm hX hX_exch hg hint σ).const_mul _

end PermutationAverages

section ConditionalExpectation

private lemma setIntegral_permAvg_eq_setIntegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Ω → Fin n → ℝ} (hX : Measurable X)
    (hX_exch : ProbabilityTheory.IsExchangeable X P) {g : (Fin n → ℝ) → ℝ} (hg : Measurable g)
    (hint : Integrable (fun ω ↦ g (X ω)) P) {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.comap (fun ω ↦ orderStatVec n (X ω)) inferInstance] A) :
    ∫ ω in A, (n.factorial : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), g (fun i ↦ orderStatVec n (X ω) (σ i)) ∂P =
      ∫ ω in A, g (X ω) ∂P := by
  obtain ⟨B, hB, rfl⟩ := (measurableSet_comap_orderStatVec_iff X).mp hA
  set S : Set (Fin n → ℝ) := symmOrbit (B ∩ PaperLib.ProbabilityTheory.monotoneCone n)
  have hS_meas : MeasurableSet S :=
    measurableSet_symmOrbit
      (hB.inter (PaperLib.ProbabilityTheory.isClosed_monotoneCone n).measurableSet)
  have hS_symm : TauCeti.IsSymmetricSet S := isSymmetricSet_symmOrbit _
  have hpre_meas : MeasurableSet (X ⁻¹' S) := hS_meas.preimage hX
  let h : (Fin n → ℝ) → ℝ := fun x ↦ S.indicator (fun _ ↦ (1 : ℝ)) x * g x
  have hh_meas : Measurable h := (measurable_const.indicator hS_meas).mul hg
  have h_eq_left : (fun ω ↦ (X ⁻¹' S).indicator (fun ω' ↦ g (X ω')) ω) = fun ω ↦ h (X ω) := by
    ext ω
    by_cases hω : X ω ∈ S <;> simp [h, hω]
  have h_eq_perm : ∀ σ : Equiv.Perm (Fin n),
      (fun ω ↦ (X ⁻¹' S).indicator (fun ω' ↦ g (fun i ↦ X ω' (σ i))) ω) =
        fun ω ↦ h (fun i ↦ X ω (σ i)) := by
    intro σ
    ext ω
    have h_ind := indicator_comp_perm_of_isSymmetricSet hS_symm σ (X ω)
    by_cases hω : X ω ∈ S <;> by_cases hωσ : (fun i ↦ X ω (σ i)) ∈ S <;>
      simp [h, hω, hωσ] at h_ind ⊢
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      ∫ ω in X ⁻¹' S, g (fun i ↦ X ω (σ i)) ∂P = ∫ ω in X ⁻¹' S, g (X ω) ∂P := by
    intro σ
    rw [← integral_indicator hpre_meas, h_eq_perm σ,
      hX_exch.integral_comp_perm_eq hX.aemeasurable hh_meas.aestronglyMeasurable σ,
      ← h_eq_left, integral_indicator hpre_meas]
  have hint_perm : ∀ σ : Equiv.Perm (Fin n),
      IntegrableOn (fun ω ↦ g (fun i ↦ X ω (σ i))) (X ⁻¹' S) P := fun σ ↦
    (integrable_comp_perm_of_isExchangeable hX hX_exch hg hint σ).integrableOn
  simp_rw [permAvg_orderStatVec_eq]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun σ _ ↦ hint_perm σ]
  simp_rw [hterm]
  have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = (n.factorial : ℝ) := by
    simp [Fintype.card_perm, Fintype.card_fin]
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, ← mul_assoc,
    inv_mul_cancel₀ hfac_ne, one_mul]

/-- Set-integral identity (Eq. (1)): for every $\sigma(\mathbf{Y})$-measurable event $A$,
$\int_A g(\mathbf{X}) \, \mathrm{d}\mathbb{P} = \frac{1}{n!} \sum_{\boldsymbol{\pi}} \int_A
g(Y_{\pi(1)}, \ldots, Y_{\pi(n)}) \, \mathrm{d}\mathbb{P}$. -/
theorem setIntegral_eq_permAvg_orderStatVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Ω → Fin n → ℝ} (hX : Measurable X)
    (hX_exch : ProbabilityTheory.IsExchangeable X P) {g : (Fin n → ℝ) → ℝ} (hg : Measurable g)
    (hint : Integrable (fun ω ↦ g (X ω)) P) {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.comap (fun ω ↦ orderStatVec n (X ω)) inferInstance] A) :
    ∫ ω in A, g (X ω) ∂P =
      (n.factorial : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), ∫ ω in A, g (fun i ↦ orderStatVec n (X ω) (σ i)) ∂P := by
  have hint_perm : ∀ σ : Equiv.Perm (Fin n),
      IntegrableOn (fun ω ↦ g (fun i ↦ orderStatVec n (X ω) (σ i))) A P := fun σ ↦
    (integrable_orderStatVec_comp_perm hX hX_exch hg hint σ).integrableOn
  rw [← integral_finsetSum Finset.univ fun σ _ ↦ hint_perm σ, ← integral_const_mul]
  exact (setIntegral_permAvg_eq_setIntegral hX hX_exch hg hint hA).symm

/-- **Theorem 1**: If $X_1, \ldots, X_n$ are exchangeable random variables and
$g : \mathbb{R}^n \to \mathbb{R}$ is Borel measurable with $\mathbb{E}|g(\mathbf{X})| < \infty$,
then $\mathbb{E}[g(\mathbf{X}) \mid \mathbf{Y}] = \frac{1}{n!} \sum_{\boldsymbol{\pi}}
g(Y_{\pi(1)}, \ldots, Y_{\pi(n)})$ almost surely. -/
theorem condExp_comp_orderStatVec_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} {X : Ω → Fin n → ℝ} (hX : Measurable X)
    (hX_exch : ProbabilityTheory.IsExchangeable X P) {g : (Fin n → ℝ) → ℝ} (hg : Measurable g)
    (hint : Integrable (fun ω ↦ g (X ω)) P) :
    P[fun ω ↦ g (X ω) |
        MeasurableSpace.comap (fun ω ↦ orderStatVec n (X ω)) inferInstance] =ᵐ[P]
      fun ω ↦ (n.factorial : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), g (fun i ↦ orderStatVec n (X ω) (σ i)) := by
  have hmY :
      MeasurableSpace.comap (fun ω ↦ orderStatVec n (X ω)) inferInstance ≤ ‹MeasurableSpace Ω› :=
    ((measurable_orderStatVec n).comp hX).comap_le
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmY hint ?_ ?_ ?_).symm
  · intro _ _ _
    exact (integrable_permAvg_orderStatVec hX hX_exch hg hint).integrableOn
  · intro A hA _
    exact setIntegral_permAvg_eq_setIntegral hX hX_exch hg hint hA
  · exact (stronglyMeasurable_comap_permAvg_orderStatVec X hg).aestronglyMeasurable

/-- Coordinate-indexed form of Theorem 1 for an exchangeable tuple of measurable random variables
$X_0, \ldots, X_{n-1} : \Omega \to \mathbb{R}$. -/
theorem condExp_comp_orderStatVec_ae_eq_coords {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i : Fin n, Measurable (X i))
    (hX_exch : ProbabilityTheory.IsExchangeable (fun ω i ↦ X i ω) P) {g : (Fin n → ℝ) → ℝ}
    (hg : Measurable g) (hint : Integrable (fun ω ↦ g (fun i ↦ X i ω)) P) :
    P[fun ω ↦ g (fun i ↦ X i ω) |
        MeasurableSpace.comap (fun ω ↦ orderStatVec n (fun i ↦ X i ω)) inferInstance] =ᵐ[P]
      fun ω ↦ (n.factorial : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), g (fun i ↦ orderStatVec n (fun j ↦ X j ω) (σ i)) :=
  condExp_comp_orderStatVec_ae_eq (Measurable.of_eval hX) hX_exch hg hint

/-- Form of Theorem 1 stated directly with `ProbabilityTheory.orderStatVec` from
`PaperLib.Statistics.Dependence.OrderStatistics`. -/
theorem condExp_comp_paperLib_orderStatVec_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : ∀ i : Fin n, Measurable (X i))
    (hX_exch : ProbabilityTheory.IsExchangeable (fun ω i ↦ X i ω) P)
    {g : (Fin n → ℝ) → ℝ} (hg : Measurable g)
    (hint : Integrable (fun ω ↦ g (fun i ↦ X i ω)) P) :
    P[fun ω ↦ g (fun i ↦ X i ω) |
        MeasurableSpace.comap (ProbabilityTheory.orderStatVec X) inferInstance] =ᵐ[P]
      fun ω ↦ (n.factorial : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), g (fun i ↦ ProbabilityTheory.orderStatVec X ω (σ i)) :=
  condExp_comp_orderStatVec_ae_eq_coords hX hX_exch hg hint

end ConditionalExpectation

section ConditionalDistribution

/-- The parameter-free Markov kernel on $\mathbb{R}^n$ assigning to each vector
$\mathbf{y} \in \mathbb{R}^n$ the uniform distribution
$\frac{1}{n!} \sum_{\boldsymbol{\pi} \in S_n} \delta_{(y_{\pi(1)}, \ldots, y_{\pi(n)})}$
over all coordinate permutations of $\mathbf{y}$. -/
@[expose]
noncomputable def orderStatCondKernel (n : ℕ) : Kernel (Fin n → ℝ) (Fin n → ℝ) where
  toFun y := ((n.factorial : ℝ≥0∞)⁻¹) •
    Measure.sum (fun σ : Equiv.Perm (Fin n) ↦ Measure.dirac (fun i ↦ y (σ i)))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    simp_rw [smul_apply, smul_eq_mul, Measure.sum_apply _ hB, Measure.dirac_apply' _ hB]
    refine Measurable.const_mul (Measurable.tsum fun σ ↦ ?_) _
    exact measurable_one.indicator
      (hB.preimage (Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)))

/-- Definitional expansion of `orderStatCondKernel` as a scaled sum of Dirac measures. -/
lemma orderStatCondKernel_def (n : ℕ) (y : Fin n → ℝ) :
    orderStatCondKernel n y = ((n.factorial : ℝ≥0∞)⁻¹) •
      Measure.sum (fun σ : Equiv.Perm (Fin n) ↦ Measure.dirac (fun i ↦ y (σ i))) :=
  rfl

/-- Evaluation of `orderStatCondKernel n y` on any subset $B \subseteq \mathbb{R}^n$. -/
@[simp]
lemma orderStatCondKernel_apply (n : ℕ) (y : Fin n → ℝ) (B : Set (Fin n → ℝ)) :
    orderStatCondKernel n y B =
      (n.factorial : ℝ≥0∞)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (fun i ↦ y (σ i)) := by
  rw [orderStatCondKernel_def, smul_apply, smul_eq_mul, Measure.sum_apply_of_countable]
  simp_rw [tsum_fintype, Measure.dirac_apply]
  rfl

/-- Real-valued evaluation of `orderStatCondKernel n y` on any subset $B \subseteq \mathbb{R}^n$.
-/
lemma orderStatCondKernel_real_apply (n : ℕ) (y : Fin n → ℝ) (B : Set (Fin n → ℝ)) :
    (orderStatCondKernel n y).real B =
      (n.factorial : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), B.indicator (fun _ ↦ (1 : ℝ)) (fun i ↦ y (σ i)) := by
  rw [measureReal_def, orderStatCondKernel_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum (fun σ _ ↦ by
      by_cases h : (fun i ↦ y (σ i)) ∈ B <;> simp [h])]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases h : (fun i ↦ y (σ i)) ∈ B <;> simp [h]

/-- For every $n \in \mathbb{N}$, `orderStatCondKernel n` is a Markov kernel. -/
instance isMarkovKernel_orderStatCondKernel (n : ℕ) : IsMarkovKernel (orderStatCondKernel n) := by
  refine ⟨fun y ↦ ⟨?_⟩⟩
  rw [orderStatCondKernel_apply]
  have hfac_ne : (n.factorial : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfac_top : (n.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  simp only [indicator_univ, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel hfac_ne hfac_top

/-- **Corollary 1**: The conditional distribution of $\mathbf{X}$ given
$\mathbf{Y}$ is $\mathbb{P}(\mathbf{X} \in B \mid \mathbf{Y}) = \frac{1}{n!}
\sum_{\boldsymbol{\pi}} I_B(Y_{\pi(1)}, \ldots, Y_{\pi(n)})$ almost surely for every Borel set
$B \in \mathcal{B}(\mathbb{R}^n)$. -/
theorem condProb_orderStatVec_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} {X : Ω → Fin n → ℝ} (hX : Measurable X)
    (hX_exch : ProbabilityTheory.IsExchangeable X P) {B : Set (Fin n → ℝ)}
    (hB : MeasurableSet B) :
    P⟦X ⁻¹' B | MeasurableSpace.comap (fun ω ↦ orderStatVec n (X ω)) inferInstance⟧ =ᵐ[P]
      fun ω ↦ (n.factorial : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n),
          B.indicator (fun _ ↦ (1 : ℝ)) (fun i ↦ orderStatVec n (X ω) (σ i)) := by
  have hg_meas : Measurable (B.indicator fun _ : Fin n → ℝ ↦ (1 : ℝ)) :=
    measurable_const.indicator hB
  have hint : Integrable (fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (X ω)) P :=
    (integrable_const (1 : ℝ)).indicator (hB.preimage hX)
  have hpre : (X ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) =
      fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (X ω) := by
    ext ω
    by_cases hω : X ω ∈ B <;> simp [hω]
  rw [hpre]
  exact condExp_comp_orderStatVec_ae_eq hX hX_exch hg_meas hint

/-- Kernel form of Corollary 1: for every Borel set $B \in \mathcal{B}(\mathbb{R}^n)$,
$\mathbb{P}(\mathbf{X} \in B \mid \mathbf{Y}) = \mathrm{orderStatCondKernel}_n(\mathbf{Y})(B)$
almost surely. -/
theorem condProb_orderStatVec_ae_eq_kernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} {X : Ω → Fin n → ℝ} (hX : Measurable X)
    (hX_exch : ProbabilityTheory.IsExchangeable X P) {B : Set (Fin n → ℝ)}
    (hB : MeasurableSet B) :
    P⟦X ⁻¹' B | MeasurableSpace.comap (fun ω ↦ orderStatVec n (X ω)) inferInstance⟧ =ᵐ[P]
      fun ω ↦ (orderStatCondKernel n (orderStatVec n (X ω))).real B := by
  filter_upwards [condProb_orderStatVec_ae_eq hX hX_exch hB] with ω hω
  simpa only [orderStatCondKernel_real_apply] using hω

/-- Joint disintegration of $(\mathbf{Y}, \mathbf{X})$ under an exchangeable finite measure $P$:
$P_* (\mathbf{Y}, \mathbf{X}) = (P_* \mathbf{Y}) \otimes_m \mathrm{orderStatCondKernel}_n$. -/
theorem map_orderStatVec_prod_eq_compProd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} {X : Ω → Fin n → ℝ} (hX : Measurable X)
    (hX_exch : ProbabilityTheory.IsExchangeable X P) :
    P.map (fun ω ↦ (orderStatVec n (X ω), X ω)) =
      P.map (fun ω ↦ orderStatVec n (X ω)) ⊗ₘ orderStatCondKernel n := by
  have hY : Measurable (fun ω ↦ orderStatVec n (X ω)) := (measurable_orderStatVec n).comp hX
  refine Measure.ext_prod fun {S B} hS hB ↦ ?_
  rw [Measure.map_apply (hY.prodMk hX) (hS.prod hB), Measure.compProd_apply_prod hS hB,
    setLIntegral_map hS ((orderStatCondKernel n).measurable_coe hB) hY]
  have hpre : (fun ω ↦ (orderStatVec n (X ω), X ω)) ⁻¹' (S ×ˢ B) =
      (fun ω ↦ orderStatVec n (X ω)) ⁻¹' S ∩ X ⁻¹' B := rfl
  rw [hpre]
  have h_fin_lhs : P ((fun ω ↦ orderStatVec n (X ω)) ⁻¹' S ∩ X ⁻¹' B) ≠ ⊤ :=
    measure_ne_top P _
  have h_fin_rhs :
      ∫⁻ ω in (fun ω ↦ orderStatVec n (X ω)) ⁻¹' S,
        orderStatCondKernel n (orderStatVec n (X ω)) B ∂P ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_ne_top P Set.univ) ?_
    calc ∫⁻ ω in (fun ω ↦ orderStatVec n (X ω)) ⁻¹' S,
          orderStatCondKernel n (orderStatVec n (X ω)) B ∂P
        ≤ ∫⁻ _ in (fun ω ↦ orderStatVec n (X ω)) ⁻¹' S, (1 : ℝ≥0∞) ∂P :=
          setLIntegral_mono' (hS.preimage hY) fun _ _ ↦ prob_le_one
      _ = P ((fun ω ↦ orderStatVec n (X ω)) ⁻¹' S) := by simp
      _ ≤ P Set.univ := measure_mono (Set.subset_univ _)
  rw [← ENNReal.toReal_eq_toReal_iff' h_fin_lhs h_fin_rhs]
  have h_ae : MeasurableSet[MeasurableSpace.comap (fun ω ↦ orderStatVec n (X ω)) inferInstance]
      ((fun ω ↦ orderStatVec n (X ω)) ⁻¹' S) :=
    ⟨S, hS, rfl⟩
  have h_int_eq :
      ∫ ω in (fun ω ↦ orderStatVec n (X ω)) ⁻¹' S,
          (orderStatCondKernel n (orderStatVec n (X ω))).real B ∂P =
        ∫ ω in (fun ω ↦ orderStatVec n (X ω)) ⁻¹' S,
          B.indicator (fun _ ↦ (1 : ℝ)) (X ω) ∂P := by
    simp_rw [orderStatCondKernel_real_apply]
    exact setIntegral_permAvg_eq_setIntegral hX hX_exch (measurable_const.indicator hB)
      ((integrable_const (1 : ℝ)).indicator (hB.preimage hX)) h_ae
  have h_lhs :
      (P ((fun ω ↦ orderStatVec n (X ω)) ⁻¹' S ∩ X ⁻¹' B)).toReal =
        ∫ ω in (fun ω ↦ orderStatVec n (X ω)) ⁻¹' S,
          B.indicator (fun _ ↦ (1 : ℝ)) (X ω) ∂P := by
    have h_ind_eq : (fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (X ω)) =
        (X ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      by_cases hω : X ω ∈ B <;> simp [hω]
    rw [h_ind_eq, integral_indicator (hB.preimage hX), setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Measure.restrict_apply (hB.preimage hX), Set.inter_comm]
  have h_rhs :
      (∫⁻ ω in (fun ω ↦ orderStatVec n (X ω)) ⁻¹' S,
          orderStatCondKernel n (orderStatVec n (X ω)) B ∂P).toReal =
        ∫ ω in (fun ω ↦ orderStatVec n (X ω)) ⁻¹' S,
          (orderStatCondKernel n (orderStatVec n (X ω))).real B ∂P := by
    have hm : AEStronglyMeasurable
        (fun ω ↦ orderStatCondKernel n (orderStatVec n (X ω)) B)
        (P.restrict ((fun ω ↦ orderStatVec n (X ω)) ⁻¹' S)) :=
      (((orderStatCondKernel n).measurable_coe hB).comp hY).aemeasurable.aestronglyMeasurable
    have hlt : ∀ᵐ ω ∂(P.restrict ((fun ω ↦ orderStatVec n (X ω)) ⁻¹' S)),
        orderStatCondKernel n (orderStatVec n (X ω)) B < ⊤ :=
      Filter.Eventually.of_forall fun ω ↦ measure_lt_top _ B
    exact (integral_toReal hm.aemeasurable hlt).symm
  rw [h_lhs, h_rhs, h_int_eq]

/-- Under an exchangeable finite measure $P$, the canonical `ProbabilityTheory.HasCondDistrib`
predicate holds between $\mathbf{X}$, its order statistics $\mathbf{Y}$, and the
parameter-free Markov kernel `orderStatCondKernel n`. -/
theorem hasCondDistrib_orderStatVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} {X : Ω → Fin n → ℝ} (hX : Measurable X)
    (hX_exch : ProbabilityTheory.IsExchangeable X P) :
    ProbabilityTheory.HasCondDistrib X (fun ω ↦ orderStatVec n (X ω))
      (orderStatCondKernel n) P where
  aemeasurable := (((measurable_orderStatVec n).comp hX).prodMk hX).aemeasurable
  map_eq := map_orderStatVec_prod_eq_compProd hX hX_exch

/-- The canonical conditional distribution `ProbabilityTheory.condDistrib` of an exchangeable
measurable random vector $\mathbf{X}$ given its order statistics $\mathbf{Y}$ coincides
$(P_* \mathbf{Y})$-almost everywhere with the parameter-free kernel `orderStatCondKernel n`. -/
theorem condDistrib_orderStatVec_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} {X : Ω → Fin n → ℝ} (hX : Measurable X)
    (hX_exch : ProbabilityTheory.IsExchangeable X P) :
    ProbabilityTheory.condDistrib X (fun ω ↦ orderStatVec n (X ω)) P =ᵐ[
        P.map (fun ω ↦ orderStatVec n (X ω))]
      orderStatCondKernel n := by
  have hY : Measurable (fun ω ↦ orderStatVec n (X ω)) := (measurable_orderStatVec n).comp hX
  exact condDistrib_ae_eq_of_measure_eq_compProd hY.aemeasurable hX.aemeasurable
    (map_orderStatVec_prod_eq_compProd hX hX_exch)

/-- `orderStatCondKernel n` composed with the order-statistic map $\mathbf{Y}$ is a regular
conditional distribution (`ProbabilityTheory.IsRegularCondDist`) of $\mathbf{X}$ given
$\sigma(\mathbf{Y})$ under $P$. -/
theorem isRegularCondDist_orderStatCondKernel {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {n : ℕ} {X : Ω → Fin n → ℝ} (hX : Measurable X)
    (hX_exch : ProbabilityTheory.IsExchangeable X P) :
    ProbabilityTheory.IsRegularCondDist
      (MeasurableSpace.comap (fun ω ↦ orderStatVec n (X ω)) inferInstance) X
      (ProbabilityTheory.Kernel.comap
        (mγ := MeasurableSpace.comap (fun ω ↦ orderStatVec n (X ω)) inferInstance)
        (orderStatCondKernel n) (fun ω ↦ orderStatVec n (X ω))
        (measurable_iff_comap_le.mpr le_rfl))
      P := by
  refine ⟨⟨fun ω ↦ ?_⟩, fun B hB ↦ ?_⟩
  · rw [ProbabilityTheory.Kernel.comap_apply]
    exact IsMarkovKernel.isProbabilityMeasure _
  · filter_upwards [condProb_orderStatVec_ae_eq_kernel hX hX_exch hB] with ω hω
    rw [ProbabilityTheory.Kernel.comap_apply]
    exact hω.symm

/-- **Distribution-freeness of the conditional law**: Any two exchangeable measurable random
vectors $\mathbf{X}$ and $\mathbf{X}'$ (possibly on different probability spaces and with
different underlying distributions $F$ and $F'$) share the same conditional distribution given
their order statistics (`ProbabilityTheory.SharedCondLaw`). -/
theorem sharedCondLaw_orderStatVec {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsFiniteMeasure P] {P' : Measure Ω'} [IsFiniteMeasure P']
    {n : ℕ} {X : Ω → Fin n → ℝ} {X' : Ω' → Fin n → ℝ}
    (hX : Measurable X) (hX_exch : ProbabilityTheory.IsExchangeable X P)
    (hX' : Measurable X') (hX'_exch : ProbabilityTheory.IsExchangeable X' P') :
    ProbabilityTheory.SharedCondLaw X (fun ω ↦ orderStatVec n (X ω)) P
      X' (fun ω' ↦ orderStatVec n (X' ω')) P' :=
  ⟨orderStatCondKernel n, inferInstance,
    map_orderStatVec_prod_eq_compProd hX hX_exch,
    map_orderStatVec_prod_eq_compProd hX' hX'_exch⟩

/-- Whenever $P'_* \mathbf{Y}' \ll P_* \mathbf{Y}$, the canonical `condDistrib` kernels of two
exchangeable measurable random vectors $\mathbf{X}$ and $\mathbf{X}'$ agree
$(P'_* \mathbf{Y}')$-almost everywhere. -/
theorem condDistrib_orderStatVec_ae_eq_of_absolutelyContinuous {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsFiniteMeasure P]
    {P' : Measure Ω'} [IsFiniteMeasure P'] {n : ℕ} {X : Ω → Fin n → ℝ} {X' : Ω' → Fin n → ℝ}
    (hX : Measurable X) (hX_exch : ProbabilityTheory.IsExchangeable X P)
    (hX' : Measurable X') (hX'_exch : ProbabilityTheory.IsExchangeable X' P')
    (hac : P'.map (fun ω' ↦ orderStatVec n (X' ω')) ≪ P.map (fun ω ↦ orderStatVec n (X ω))) :
    ProbabilityTheory.condDistrib X (fun ω ↦ orderStatVec n (X ω)) P =ᵐ[
        P'.map (fun ω' ↦ orderStatVec n (X' ω'))]
      ProbabilityTheory.condDistrib X' (fun ω' ↦ orderStatVec n (X' ω')) P' := by
  have hY : AEMeasurable (fun ω ↦ orderStatVec n (X ω)) P :=
    ((measurable_orderStatVec n).comp hX).aemeasurable
  have hY' : AEMeasurable (fun ω' ↦ orderStatVec n (X' ω')) P' :=
    ((measurable_orderStatVec n).comp hX').aemeasurable
  exact (sharedCondLaw_iff_condDistrib_ae_eq_of_absolutelyContinuous
    hX.aemeasurable hY hX'.aemeasurable hY' hac).mp
    (sharedCondLaw_orderStatVec hX hX_exch hX' hX'_exch)

end ConditionalDistribution

section Witness

private lemma perm_fin_two_eval_zero_bijective :
    Function.Bijective (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) := by
  refine ⟨fun σ τ h0 ↦ ?_, fun i ↦ ?_⟩
  · refine Equiv.ext fun i ↦ Fin.ext ?_
    fin_cases i
    · exact congr_arg Fin.val h0
    · change (σ 1).val = (τ 1).val
      have h0' : (σ 0).val = (τ 0).val := congr_arg Fin.val h0
      have hσ : (σ 1).val ≠ (σ 0).val := Fin.val_ne_of_ne (σ.injective.ne (by decide))
      have hτ : (τ 1).val ≠ (τ 0).val := Fin.val_ne_of_ne (τ.injective.ne (by decide))
      omega
  · fin_cases i
    · exact ⟨1, rfl⟩
    · exact ⟨Equiv.swap 0 1, rfl⟩

/-- Concrete $n = 2$ non-degenerate joint-hypothesis witness for `condExp_comp_orderStatVec_ae_eq`
and `condProb_orderStatVec_ae_eq` with non-constant coordinates almost surely. -/
theorem exists_exchangeable_condExp_witness :
    ∃ (P : Measure (Fin 2 → ℝ)) (X : (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (g : (Fin 2 → ℝ) → ℝ) (B : Set (Fin 2 → ℝ)),
      IsProbabilityMeasure P ∧
      Measurable X ∧
      ProbabilityTheory.IsExchangeable X P ∧
      (∀ᵐ x ∂P, x 0 ≠ x 1) ∧
      Measurable g ∧
      Integrable (fun ω ↦ g (X ω)) P ∧
      MeasurableSet B ∧
      P[fun ω ↦ g (X ω) |
          MeasurableSpace.comap (fun ω ↦ orderStatVec 2 (X ω)) inferInstance] =ᵐ[P]
        (fun _ ↦ (1 / 2 : ℝ)) ∧
      P⟦X ⁻¹' B |
          MeasurableSpace.comap (fun ω ↦ orderStatVec 2 (X ω)) inferInstance⟧ =ᵐ[P]
        (fun _ ↦ (1 / 2 : ℝ)) := by
  let x₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then (0 : ℝ) else 1
  let x₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 : ℝ) else 0
  let P : Measure (Fin 2 → ℝ) :=
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac x₀ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac x₁
  let X : (Fin 2 → ℝ) → (Fin 2 → ℝ) := id
  let g : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0
  let B : Set (Fin 2 → ℝ) := {x | x 0 = 0}
  have hprob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one,
      ENNReal.inv_two_add_inv_two]
  have hX_meas : Measurable X := measurable_id
  have hexch : ProbabilityTheory.IsExchangeable X P := by
    intro σ
    have hperm : Measurable (fun x : Fin 2 → ℝ ↦ fun i ↦ x (σ i)) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)
    rw [Measure.map_id]
    change P.map (fun x : Fin 2 → ℝ ↦ fun i ↦ x (σ i)) = P
    ext s hs
    rw [Measure.map_apply hperm hs]
    simp only [P, add_apply, smul_apply, Measure.dirac_apply' _ (hs.preimage hperm),
      Measure.dirac_apply' _ hs]
    change (2 : ℝ≥0∞)⁻¹ • s.indicator 1 (fun i ↦ x₀ (σ i)) +
        (2 : ℝ≥0∞)⁻¹ • s.indicator 1 (fun i ↦ x₁ (σ i)) =
      (2 : ℝ≥0∞)⁻¹ • s.indicator 1 x₀ + (2 : ℝ≥0∞)⁻¹ • s.indicator 1 x₁
    have hne : (σ 0).val ≠ (σ 1).val := Fin.val_ne_of_ne (σ.injective.ne (by decide))
    rcases (by omega : (σ 0).val = 0 ∨ (σ 0).val = 1) with h0 | h0 <;>
      rcases (by omega : (σ 1).val = 0 ∨ (σ 1).val = 1) with h1 | h1
    · exact absurd (h0.trans h1.symm) hne
    · have h0' : σ 0 = 0 := Fin.ext h0
      have h1' : σ 1 = 1 := Fin.ext h1
      have hx₀ : (fun i ↦ x₀ (σ i)) = x₀ := by ext i; fin_cases i <;> simp [x₀, h0', h1']
      have hx₁ : (fun i ↦ x₁ (σ i)) = x₁ := by ext i; fin_cases i <;> simp [x₁, h0', h1']
      rw [hx₀, hx₁]
    · have h0' : σ 0 = 1 := Fin.ext h0
      have h1' : σ 1 = 0 := Fin.ext h1
      have hx₀ : (fun i ↦ x₀ (σ i)) = x₁ := by ext i; fin_cases i <;> simp [x₀, x₁, h0', h1']
      have hx₁ : (fun i ↦ x₁ (σ i)) = x₀ := by ext i; fin_cases i <;> simp [x₀, x₁, h0', h1']
      rw [hx₀, hx₁, add_comm]
    · exact absurd (h0.trans h1.symm) hne
  have hP_supp : ∀ᵐ ω ∂P, ω = x₀ ∨ ω = x₁ := by
    rw [ae_iff]
    have hset : {ω : Fin 2 → ℝ | ¬ (ω = x₀ ∨ ω = x₁)} = ({x₀} ∪ {x₁})ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff,
        not_or]
    have hx₀_not : x₀ ∉ ({x₀} ∪ {x₁} : Set (Fin 2 → ℝ))ᶜ := by simp
    have hx₁_not : x₁ ∉ ({x₀} ∪ {x₁} : Set (Fin 2 → ℝ))ᶜ := by simp
    rw [hset]
    simp only [P, add_apply, smul_apply, Measure.dirac_apply,
      Set.indicator_of_notMem hx₀_not, Set.indicator_of_notMem hx₁_not, smul_zero, add_zero]
  have hae_ne : ∀ᵐ x ∂P, x 0 ≠ x 1 := by
    filter_upwards [hP_supp] with x hx
    rcases hx with rfl | rfl <;> simp [x₀, x₁]
  have hg_meas : Measurable g := measurable_pi_apply 0
  have hg_int : Integrable (fun ω ↦ g (X ω)) P := by
    have hbound : ∀ᵐ ω ∂P, ‖g (X ω)‖ ≤ (1 : ℝ) := by
      filter_upwards [hP_supp] with ω hω
      rcases hω with rfl | rfl <;> simp [X, g, x₀, x₁]
    exact (integrable_const (1 : ℝ)).mono' (hg_meas.comp hX_meas).aestronglyMeasurable hbound
  have hB_meas : MeasurableSet B :=
    (isClosed_eq (continuous_apply 0) continuous_const).measurableSet
  have hY₀ : orderStatVec 2 x₀ = x₀ := by
    refine orderStatVec_eq_self_of_mem_monotoneCone fun i j hij ↦ ?_
    fin_cases i <;> fin_cases j <;> simp_all [x₀]
  have hY₁ : orderStatVec 2 x₁ = x₀ := by
    have hx₁_eq : x₁ = fun i ↦ x₀ (Equiv.swap (0 : Fin 2) 1 i) := by
      ext i
      fin_cases i <;> simp [x₀, x₁]
    rw [hx₁_eq, orderStatVec_comp_perm, hY₀]
  have hce :
      P[fun ω ↦ g (X ω) |
          MeasurableSpace.comap (fun ω ↦ orderStatVec 2 (X ω)) inferInstance] =ᵐ[P]
        (fun _ ↦ (1 / 2 : ℝ)) := by
    refine (condExp_comp_orderStatVec_ae_eq hX_meas hexch hg_meas hg_int).trans ?_
    filter_upwards [hP_supp] with ω hω
    have hYω : orderStatVec 2 (X ω) = x₀ := by
      rcases hω with rfl | rfl
      · exact hY₀
      · exact hY₁
    rw [hYω]
    have hsum : (∑ σ : Equiv.Perm (Fin 2), g (fun i ↦ x₀ (σ i))) = (1 : ℝ) := by
      calc ∑ σ : Equiv.Perm (Fin 2), g (fun i ↦ x₀ (σ i))
          = ∑ i : Fin 2, x₀ i :=
            Fintype.sum_bijective (fun σ : Equiv.Perm (Fin 2) ↦ σ 0)
              perm_fin_two_eval_zero_bijective _ _ fun _ ↦ rfl
        _ = x₀ 0 + x₀ 1 := Fin.sum_univ_two x₀
        _ = 1 := by simp [x₀]
    rw [hsum]
    norm_num
  have hcp :
      P⟦X ⁻¹' B |
          MeasurableSpace.comap (fun ω ↦ orderStatVec 2 (X ω)) inferInstance⟧ =ᵐ[P]
        (fun _ ↦ (1 / 2 : ℝ)) := by
    refine (condProb_orderStatVec_ae_eq hX_meas hexch hB_meas).trans ?_
    filter_upwards [hP_supp] with ω hω
    have hYω : orderStatVec 2 (X ω) = x₀ := by
      rcases hω with rfl | rfl
      · exact hY₀
      · exact hY₁
    rw [hYω]
    have hsum :
        (∑ σ : Equiv.Perm (Fin 2), B.indicator (fun _ ↦ (1 : ℝ)) (fun i ↦ x₀ (σ i))) =
          (1 : ℝ) := by
      calc ∑ σ : Equiv.Perm (Fin 2), B.indicator (fun _ ↦ (1 : ℝ)) (fun i ↦ x₀ (σ i))
          = ∑ i : Fin 2, (if x₀ i = 0 then (1 : ℝ) else 0) := by
            refine Fintype.sum_bijective (fun σ : Equiv.Perm (Fin 2) ↦ σ 0)
              perm_fin_two_eval_zero_bijective _ _ fun σ ↦ ?_
            by_cases h0 : x₀ (σ 0) = 0
            · have hmem : (fun i ↦ x₀ (σ i)) ∈ B := h0
              simp [hmem, h0]
            · have hnot : (fun i ↦ x₀ (σ i)) ∉ B := h0
              simp [hnot, h0]
        _ = (if x₀ 0 = 0 then (1 : ℝ) else 0) + (if x₀ 1 = 0 then (1 : ℝ) else 0) :=
            Fin.sum_univ_two _
        _ = 1 := by simp [x₀]
    rw [hsum]
    norm_num
  exact ⟨P, X, g, B, hprob, hX_meas, hexch, hae_ne, hg_meas, hg_int, hB_meas, hce, hcp⟩

end Witness

end Papers.arxiv_2206_00044
