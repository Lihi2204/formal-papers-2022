module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amit Acharya, "A dual variational principle for nonlinear dislocation dynamics",
arXiv:2211.00079 (2022-10-27), https://arxiv.org/abs/2211.00079. Original paper copyright
(c) 2022 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2211_00079.InitialBoundaryDualRecovery

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Augmented IBVP Dual Functional and Euler--Lagrange Recovery

This module formalizes the augmented IBVP dual functional $S_{ibvp}[\lambda, \gamma, \rho]$
(`\label{eq:S_ibvp}`, lines 376–387 of `Dislocations_dual.tex`), admissible dual variations with
prescribed terminal and complementary boundary values, the first-variation identity
$\delta S_{ibvp} = 0$, complete Euler--Lagrange recovery of `IsIbvpSolution` (`\label{eq:H-J_ibc}`
and `\label{eq:ibc}`), and the empty $\partial\Omega_{\nabla u}$ prescription remark (line 307).

## Main declarations

* `ibvpDualAction`, `ibvpFirstVariation`, `hasDerivAt_ibvpDualAction`: augmented IBVP dual
  functional $S_{ibvp}[\lambda, \gamma, \rho]$ (`\label{eq:S_ibvp}`, lines 376–380) and its
  directional derivative at $\varepsilon = 0$.
* `IsIbvpAdmissibleVariation`, `ibvpFirstVariation_eq_collected_of_admissible`: admissibility
  conditions (lines 381–384) and residual-boundary expansion of $\delta S_{ibvp}$.
* `IsStationaryIbvpDualAction`, `isStationaryIbvpDualAction_iff`: stationarity predicate for
  $S_{ibvp}$ over smooth compactly supported admissible variations.

## Source correspondence

* `Dislocations_dual.tex` (`arXiv:2211.00079v4`), Section 5
  (`\label{sec:nonlin_bc}`, lines 375–387):
  - Augmented IBVP dual action `\label{eq:S_ibvp}` (lines 376–380): `ibvpDualAction`,
    `ibvpFirstVariation`, `hasDerivAt_ibvpDualAction`.
  - Admissible variations (lines 381–384): `IsIbvpAdmissibleVariation`,
    `ibvpFirstVariation_eq_collected_of_admissible`.
  - Stationarity predicate: `IsStationaryIbvpDualAction`, `isStationaryIbvpDualAction_iff`.

## Formalization Notes

* Display typo note on `Dislocations_dual.tex`
  (`arXiv:2211.00079v4`, Section 5, line 368): the collected boundary integral for $\delta\lambda_I$
  writes $(\mathbb{M}_{jk} \mathfrak{A}_{Ij}(U_H) + u^H_J \mathbb{B}_{IJk} +
  \mathbb{C}_{IJik} B^H_{JI}) n_k$, whereas integration by parts of line 359
  ($\mathfrak{A}_{Ik}(U_H) \partial_k \delta\lambda_I$) and line 358
  ($B^H_{Ii} \mathbb{C}_{JIil} \partial_l \delta\lambda_J$) yields
  $(\mathfrak{A}_{Ik}(U_H) + \mathbb{B}_{IJk} u^H_J + \mathbb{C}_{IJik} B^H_{Ji}) n_k$, matching
  the traction boundary condition `\label{eq:ibc}` (lines 299–300) and canceling the
  $\partial\Omega_\tau$ boundary term in `\label{eq:S_ibvp}` (line 379).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2211_00079

private lemma integrableOn_finset_sum {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (t : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ t, f i x) s μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_finset_sum {α ι : Type*} [TopologicalSpace α]
    {s : Set α} (t : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (t : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    ∫ x in s, (∑ i ∈ t, f i x) ∂μ = ∑ i ∈ t, ∫ x in s, f i x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, integral_zero]
  | insert a t ha ih =>
    have ha_int : IntegrableOn (f a) s μ := hf a (Finset.mem_insert_self a t)
    have ht_int : IntegrableOn (fun x ↦ ∑ i ∈ t, f i x) s μ :=
      integrableOn_finset_sum t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd := integral_add ha_int ht_int
    simp only [Finset.sum_insert ha]
    rw [hadd, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### Augmented IBVP Dual Action and Admissible Variations -/

section IbvpActionAndVariations

variable {d n : ℕ}
  (A_const : Fin n → Fin n → ℝ) (B_const : Fin n → Fin n → Fin d → ℝ)
  (C_const : Fin n → Fin n → Fin d → Fin d → ℝ)
  (f_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) → Fin n → ℝ)
  (A_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) →
    Fin n → Fin d → ℝ)
  (H : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) →
    EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
  (UH : IbvpPrimalSpace d n → IbvpDualMultiplierSpace d n →
    EuclideanSpace ℝ (Fin d) → ℝ → IbvpPrimalSpace d n)
  (Ω Γ_τ Γ_u Γ_grad : Set (EuclideanSpace ℝ (Fin d)))
  (D : MeasureTheory.GaussGreenBundle d) (T : ℝ)
  (u_init : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
  (τ_bar u_bdry : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ)
  (B_bdry : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ)
  (lam δlam : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ)
  (γ δγ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ)
  (ρ δρ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → Fin d → ℝ)

/-- Augmented IBVP dual functional $S_{ibvp}[\lambda, \gamma, \rho]$ (`\label{eq:S_ibvp}`,
lines 378–380 of `Dislocations_dual.tex`), augmenting the interior dual action $S$ with the
initial-time integral on $\Omega \times \{0\}$ and lateral boundary integrals on
$(\partial\Omega \cap \Gamma_\tau) \times (0, T)$, $(\partial\Omega \cap \Gamma_u) \times (0, T)$,
and $(\partial\Omega \cap \Gamma_{\nabla u}) \times (0, T)$. -/
def ibvpDualAction : ℝ :=
  ibvpInteriorDualAction A_const B_const C_const f_nl A_nl H UH Ω T lam γ ρ -
    (∫ x in Ω, ∑ I : Fin n, lam (x, 0) I * u_init x I) -
    (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_τ,
      ∑ I : Fin n, lam (y, t) I * τ_bar (y, t) I ∂D.boundaryMeasure) +
    (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_u,
      ∑ I : Fin n, ∑ i : Fin d,
        γ (y, t) I i * u_bdry (y, t) I * D.outwardNormal y i ∂D.boundaryMeasure) +
    (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_grad,
      ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
        ρ (y, t) I i j * B_bdry (y, t) I i * D.outwardNormal y j ∂D.boundaryMeasure)

@[simp, grind =] theorem ibvpDualAction_apply :
    ibvpDualAction A_const B_const C_const f_nl A_nl H UH Ω Γ_τ Γ_u Γ_grad D T
        u_init τ_bar u_bdry B_bdry lam γ ρ =
      ibvpInteriorDualAction A_const B_const C_const f_nl A_nl H UH Ω T lam γ ρ -
        (∫ x in Ω, ∑ I : Fin n, lam (x, 0) I * u_init x I) -
        (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_τ,
          ∑ I : Fin n, lam (y, t) I * τ_bar (y, t) I ∂D.boundaryMeasure) +
        (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_u,
          ∑ I : Fin n, ∑ i : Fin d,
            γ (y, t) I i * u_bdry (y, t) I * D.outwardNormal y i ∂D.boundaryMeasure) +
        (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_grad,
          ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
            ρ (y, t) I i j * B_bdry (y, t) I i * D.outwardNormal y j ∂D.boundaryMeasure) := by
  rfl

/-- First variation $\delta S_{ibvp}$ of the augmented IBVP dual functional. -/
def ibvpFirstVariation
    (uH : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ)
    (BH : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ)
    (CH : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → Fin d → ℝ)
    (δlam : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ)
    (δγ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ)
    (δρ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → Fin d → ℝ) : ℝ :=
  ibvpInteriorFirstVariation A_const B_const C_const f_nl A_nl Ω T uH BH CH δlam δγ δρ -
    (∫ x in Ω, ∑ I : Fin n, δlam (x, 0) I * u_init x I) -
    (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_τ,
      ∑ I : Fin n, δlam (y, t) I * τ_bar (y, t) I ∂D.boundaryMeasure) +
    (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_u,
      ∑ I : Fin n, ∑ i : Fin d,
        δγ (y, t) I i * u_bdry (y, t) I * D.outwardNormal y i ∂D.boundaryMeasure) +
    (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_grad,
      ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
        δρ (y, t) I i j * B_bdry (y, t) I i * D.outwardNormal y j ∂D.boundaryMeasure)

@[simp, grind =] theorem ibvpFirstVariation_apply
    (uH : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ)
    (BH : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ)
    (CH : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → Fin d → ℝ)
    (δlam : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ)
    (δγ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ)
    (δρ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → Fin d → ℝ) :
    ibvpFirstVariation A_const B_const C_const f_nl A_nl Ω Γ_τ Γ_u Γ_grad D T
        u_init τ_bar u_bdry B_bdry uH BH CH δlam δγ δρ =
      ibvpInteriorFirstVariation A_const B_const C_const f_nl A_nl Ω T uH BH CH δlam δγ δρ -
        (∫ x in Ω, ∑ I : Fin n, δlam (x, 0) I * u_init x I) -
        (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_τ,
          ∑ I : Fin n, δlam (y, t) I * τ_bar (y, t) I ∂D.boundaryMeasure) +
        (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_u,
          ∑ I : Fin n, ∑ i : Fin d,
            δγ (y, t) I i * u_bdry (y, t) I * D.outwardNormal y i ∂D.boundaryMeasure) +
        (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_grad,
          ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
            δρ (y, t) I i j * B_bdry (y, t) I i * D.outwardNormal y j ∂D.boundaryMeasure) := by
  rfl

/-- Admissibility condition for IBVP dual variations $(\delta\lambda, \delta\gamma, \delta\rho)$
(lines 381–384 of `Dislocations_dual.tex`): $\delta\lambda = 0$ at $t = T$ on $\overline{\Omega}$
and on $(\partial\Omega \setminus \Gamma_\tau) \times (0, T)$, $\delta\gamma = 0$ on
$(\partial\Omega \setminus \Gamma_u) \times (0, T)$, and $\delta\rho = 0$ on
$(\partial\Omega \setminus \Gamma_{\nabla u}) \times (0, T)$. -/
def IsIbvpAdmissibleVariation : Prop :=
  (∀ x ∈ closure Ω, ∀ I : Fin n, δlam (x, T) I = 0) ∧
  (∀ y ∈ frontier Ω \ Γ_τ, ∀ t ∈ Ioo 0 T, ∀ I : Fin n, δlam (y, t) I = 0) ∧
  (∀ y ∈ frontier Ω \ Γ_u, ∀ t ∈ Ioo 0 T, ∀ (I : Fin n) (i : Fin d), δγ (y, t) I i = 0) ∧
  (∀ y ∈ frontier Ω \ Γ_grad, ∀ t ∈ Ioo 0 T, ∀ (I : Fin n) (i j : Fin d),
    δρ (y, t) I i j = 0)

@[simp, grind =] theorem isIbvpAdmissibleVariation_iff :
    IsIbvpAdmissibleVariation Ω Γ_τ Γ_u Γ_grad T δlam δγ δρ ↔
      (∀ x ∈ closure Ω, ∀ I : Fin n, δlam (x, T) I = 0) ∧
      (∀ y ∈ frontier Ω \ Γ_τ, ∀ t ∈ Ioo 0 T, ∀ I : Fin n, δlam (y, t) I = 0) ∧
      (∀ y ∈ frontier Ω \ Γ_u, ∀ t ∈ Ioo 0 T, ∀ (I : Fin n) (i : Fin d), δγ (y, t) I i = 0) ∧
      (∀ y ∈ frontier Ω \ Γ_grad, ∀ t ∈ Ioo 0 T, ∀ (I : Fin n) (i j : Fin d),
        δρ (y, t) I i j = 0) := by
  rfl

end IbvpActionAndVariations

/-! ### Directional Derivative, Collected IBVP First Variation & Euler--Lagrange Recovery -/

section IbvpRecovery

variable {d n : ℕ}

private lemma hasDerivAt_affine_real (a b : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ a + ε * b) b 0 := by
  have hd := (hasDerivAt_const (0 : ℝ) a).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const b)
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ by simp [mul_comm])
    |>.congr_deriv (by ring)

private lemma setIntegral_frontier_eq_inter
    {Ω Γ : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hΓ : IsOpen Γ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hzero : ∀ y ∈ frontier Ω \ Γ, f y = 0) :
    (∫ y in frontier Ω, f y ∂μ) = ∫ y in frontier Ω ∩ Γ, f y ∂μ := by
  have hm : MeasurableSet (frontier Ω ∩ Γ) := isClosed_frontier.measurableSet.inter hΓ.measurableSet
  rw [← integral_indicator isClosed_frontier.measurableSet, ← integral_indicator hm]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  by_cases hyfr : y ∈ frontier Ω
  · by_cases hyΓ : y ∈ Γ
    · simp [hyfr, hyΓ]
    · simp [hyfr, hyΓ, hzero y ⟨hyfr, hyΓ⟩]
  · simp [hyfr]

private lemma integrableOn_frontier_inter
    {Ω Γ : Set (EuclideanSpace ℝ (Fin d))} {D : MeasureTheory.GaussGreenBundle d}
    (hΩ_bdd : Bornology.IsBounded Ω) (hD : MeasureTheory.IsGaussGreenBoundaryDomain Ω D)
    (_hΓ : IsOpen Γ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g (frontier Ω)) :
    IntegrableOn g (frontier Ω ∩ Γ) D.boundaryMeasure := by
  obtain ⟨_, _, _, hfin_bd, _, _, _, _⟩ := MeasureTheory.isGaussGreenBoundaryDomain_iff.mp hD
  have : IsFiniteMeasure (D.boundaryMeasure.restrict (frontier Ω)) := inferInstance
  exact (hg.integrableOn_compact
    (hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier
      frontier_subset_closure)).mono_set inter_subset_left

private lemma integrableOn_Ioo_integral_frontier_inter
    {Ω Γ : Set (EuclideanSpace ℝ (Fin d))} {D : MeasureTheory.GaussGreenBundle d} {T : ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hD : MeasureTheory.IsGaussGreenBoundaryDomain Ω D)
    (hΓ : IsOpen Γ)
    {g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hg : ContinuousOn g (frontier Ω ×ˢ Icc 0 T)) :
    IntegrableOn (fun t ↦ ∫ y in frontier Ω ∩ Γ, g (y, t) ∂D.boundaryMeasure)
      (Ioo 0 T) volume := by
  obtain ⟨_, _, _, hfin_bd, _, _, _, _⟩ := MeasureTheory.isGaussGreenBoundaryDomain_iff.mp hD
  obtain ⟨C, hC⟩ := ((hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure).prod isCompact_Icc).exists_bound_of_continuousOn hg
  let μ_fr := D.boundaryMeasure.restrict (frontier Ω)
  let ν_t := (volume : Measure ℝ).restrict (Ioo 0 T)
  have : IsFiniteMeasure μ_fr := inferInstance
  have : IsFiniteMeasure ν_t := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top⟩
  have hset_m : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × ℝ | p.1 ∈ Γ} :=
    hΓ.measurableSet.preimage measurable_fst
  have hjoint : Integrable
      ({p : EuclideanSpace ℝ (Fin d) × ℝ | p.1 ∈ Γ}.indicator g) (μ_fr.prod ν_t) := by
    have hg_meas : AEStronglyMeasurable g (μ_fr.prod ν_t) := by
      rw [Measure.prod_restrict]
      exact (hg.aestronglyMeasurable (isClosed_frontier.measurableSet.prod measurableSet_Icc)
        ).mono_set (prod_mono subset_rfl Ioo_subset_Icc_self)
    refine Integrable.mono' (integrable_const C)
      ((aestronglyMeasurable_indicator_iff hset_m).mpr hg_meas.restrict) ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (isClosed_frontier.measurableSet.prod measurableSet_Ioo)]
      with p hp
    by_cases hpΓ : p.1 ∈ Γ
    · simp only [mem_ofPred_eq, hpΓ, indicator_of_mem]
      exact hC p ⟨hp.1, Ioo_subset_Icc_self hp.2⟩
    · simp only [mem_ofPred_eq, hpΓ, not_false_eq_true, indicator_of_notMem, norm_zero]
      exact le_trans (norm_nonneg _) (hC p ⟨hp.1, Ioo_subset_Icc_self hp.2⟩)
  have hcongr : EqOn (fun t ↦ ∫ y in frontier Ω ∩ Γ, g (y, t) ∂D.boundaryMeasure)
      (fun t ↦ ∫ y, ({p : EuclideanSpace ℝ (Fin d) × ℝ | p.1 ∈ Γ}.indicator g) (y, t) ∂μ_fr)
      (Ioo 0 T) := fun t _ ↦ by
    have hm : MeasurableSet (frontier Ω ∩ Γ) :=
      isClosed_frontier.measurableSet.inter hΓ.measurableSet
    dsimp only
    rw [← integral_indicator hm, ← integral_indicator isClosed_frontier.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hyfr : y ∈ frontier Ω <;> by_cases hyΓ : y ∈ Γ <;> simp [hyfr, hyΓ]
  exact IntegrableOn.congr_fun hjoint.integral_prod_right
    (fun t ht ↦ (hcongr ht).symm) measurableSet_Ioo

private lemma integrableOn_Ioo_integral_frontier_inter_normal
    {Ω Γ : Set (EuclideanSpace ℝ (Fin d))} {D : MeasureTheory.GaussGreenBundle d} {T : ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hD : MeasureTheory.IsGaussGreenBoundaryDomain Ω D)
    (hΓ : IsOpen Γ) (k : Fin d)
    {g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hg : ContinuousOn g (frontier Ω ×ˢ Icc 0 T)) :
    IntegrableOn (fun t ↦ ∫ y in frontier Ω ∩ Γ, g (y, t) * D.outwardNormal y k ∂D.boundaryMeasure)
      (Ioo 0 T) volume := by
  obtain ⟨_, _, _, hfin_bd, _, hmeas_ν, hunit_ν, _⟩ :=
    MeasureTheory.isGaussGreenBoundaryDomain_iff.mp hD
  obtain ⟨C, hC⟩ := ((hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure).prod isCompact_Icc).exists_bound_of_continuousOn hg
  let μ_fr := D.boundaryMeasure.restrict (frontier Ω)
  let ν_t := (volume : Measure ℝ).restrict (Ioo 0 T)
  have : IsFiniteMeasure μ_fr := inferInstance
  have : IsFiniteMeasure ν_t := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top⟩
  have hset_m : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × ℝ | p.1 ∈ Γ} :=
    hΓ.measurableSet.preimage measurable_fst
  have hjoint : Integrable
      ({p : EuclideanSpace ℝ (Fin d) × ℝ | p.1 ∈ Γ}.indicator
        (fun p ↦ g p * D.outwardNormal p.1 k)) (μ_fr.prod ν_t) := by
    have hg_meas : AEStronglyMeasurable (fun p ↦ g p * D.outwardNormal p.1 k) (μ_fr.prod ν_t) := by
      have h1 : AEStronglyMeasurable g
          ((D.boundaryMeasure.restrict (frontier Ω)).prod (volume.restrict (Ioo 0 T))) := by
        rw [Measure.prod_restrict]
        exact (hg.aestronglyMeasurable (isClosed_frontier.measurableSet.prod measurableSet_Icc)
          ).mono_set (prod_mono subset_rfl Ioo_subset_Icc_self)
      exact h1.mul
        ((((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp hmeas_ν).comp
          measurable_fst).aestronglyMeasurable)
    refine Integrable.mono' (integrable_const C)
      ((aestronglyMeasurable_indicator_iff hset_m).mpr hg_meas.restrict) ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (isClosed_frontier.measurableSet.prod measurableSet_Ioo)]
      with p hp
    have h0 : 0 ≤ C := le_trans (norm_nonneg _) (hC p ⟨hp.1, Ioo_subset_Icc_self hp.2⟩)
    have hni := (PiLp.norm_apply_le (D.outwardNormal p.1) k).trans_eq (hunit_ν p.1 hp.1)
    by_cases hpΓ : p.1 ∈ Γ
    · simp only [mem_ofPred_eq, hpΓ, indicator_of_mem, norm_mul]
      calc ‖g p‖ * ‖D.outwardNormal p.1 k‖ ≤ C * 1 :=
            mul_le_mul (hC p ⟨hp.1, Ioo_subset_Icc_self hp.2⟩) hni (norm_nonneg _) h0
        _ = C := mul_one C
    · simp only [mem_ofPred_eq, hpΓ, not_false_eq_true, indicator_of_notMem, norm_zero]
      exact h0
  have hcongr : EqOn
      (fun t ↦ ∫ y in frontier Ω ∩ Γ, g (y, t) * D.outwardNormal y k ∂D.boundaryMeasure)
      (fun t ↦ ∫ y, ({p : EuclideanSpace ℝ (Fin d) × ℝ | p.1 ∈ Γ}.indicator
        (fun p ↦ g p * D.outwardNormal p.1 k)) (y, t) ∂μ_fr) (Ioo 0 T) := fun t _ ↦ by
    have hm : MeasurableSet (frontier Ω ∩ Γ) :=
      isClosed_frontier.measurableSet.inter hΓ.measurableSet
    dsimp only
    rw [← integral_indicator hm, ← integral_indicator isClosed_frontier.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hyfr : y ∈ frontier Ω <;> by_cases hyΓ : y ∈ Γ <;> simp [hyfr, hyΓ]
  exact IntegrableOn.congr_fun hjoint.integral_prod_right
    (fun t ht ↦ (hcongr ht).symm) measurableSet_Ioo

private lemma integrableOn_frontier_inter_normal_mul
    {Ω Γ : Set (EuclideanSpace ℝ (Fin d))} {D : MeasureTheory.GaussGreenBundle d} {T : ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hD : MeasureTheory.IsGaussGreenBoundaryDomain Ω D)
    (_hΓ : IsOpen Γ)
    {g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hg : ContinuousOn g (frontier Ω ×ˢ Icc 0 T))
    (k : Fin d) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    IntegrableOn (fun y ↦ g (y, t) * D.outwardNormal y k) (frontier Ω ∩ Γ) D.boundaryMeasure := by
  obtain ⟨_, _, _, hfin_bd, _, hmeas_ν, hunit_ν, _⟩ :=
    MeasureTheory.isGaussGreenBoundaryDomain_iff.mp hD
  have : IsFiniteMeasure (D.boundaryMeasure.restrict (frontier Ω)) := inferInstance
  obtain ⟨C, hC⟩ := ((hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure).prod isCompact_Icc).exists_bound_of_continuousOn hg
  have hm1 : AEStronglyMeasurable (fun y ↦ g (y, t))
      (D.boundaryMeasure.restrict (frontier Ω)) :=
    (hg.comp (continuousOn_id.prodMk continuousOn_const)
      fun y hy ↦ ⟨hy, Ioo_subset_Icc_self ht⟩).aestronglyMeasurable
      isClosed_frontier.measurableSet
  have hm2 : AEStronglyMeasurable (fun y ↦ D.outwardNormal y k)
      (D.boundaryMeasure.restrict (frontier Ω)) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp
      hmeas_ν).aestronglyMeasurable)
  refine IntegrableOn.mono_set
    (Integrable.mono' (integrable_const C) (hm1.mul hm2) ?_) inter_subset_left
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with y hy
  have h0 : 0 ≤ C := le_trans (norm_nonneg _) (hC (y, t) ⟨hy, Ioo_subset_Icc_self ht⟩)
  have hni := (PiLp.norm_apply_le (D.outwardNormal y) k).trans_eq (hunit_ν y hy)
  calc ‖g (y, t) * D.outwardNormal y k‖ = ‖g (y, t)‖ * ‖D.outwardNormal y k‖ := norm_mul _ _
    _ ≤ C * 1 := mul_le_mul (hC (y, t) ⟨hy, Ioo_subset_Icc_self ht⟩) hni (norm_nonneg _) h0
    _ = C := mul_one C

/-- **Directional derivative of the augmented IBVP dual functional**
(`Dislocations_dual.tex`, Section 5, lines 376–380):
$\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0}
S_{ibvp}[\lambda + \varepsilon \delta\lambda, \gamma + \varepsilon \delta\gamma,
\rho + \varepsilon \delta\rho] = \delta S_{ibvp}$. -/
theorem hasDerivAt_ibvpDualAction
    {A_const : Fin n → Fin n → ℝ} {B_const : Fin n → Fin n → Fin d → ℝ}
    {C_const : Fin n → Fin n → Fin d → Fin d → ℝ}
    {f_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) → Fin n → ℝ}
    {A_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) →
      Fin n → Fin d → ℝ}
    {H : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) →
      EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {UH : IbvpPrimalSpace d n → IbvpDualMultiplierSpace d n →
      EuclideanSpace ℝ (Fin d) → ℝ → IbvpPrimalSpace d n}
    {Ω Γ_τ Γ_u Γ_grad U_open : Set (EuclideanSpace ℝ (Fin d))}
    {D : MeasureTheory.GaussGreenBundle d} {J : Set ℝ} {T : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hD : MeasureTheory.IsGaussGreenBoundaryDomain Ω D) (hT : 0 < T)
    (hΓ_τ : IsOpen Γ_τ) (hΓ_u : IsOpen Γ_u) (hΓ_grad : IsOpen Γ_grad)
    (hU_open : IsOpen U_open) (hJ : IsOpen J)
    (hsub : closure Ω ×ˢ Icc 0 T ⊆ U_open ×ˢ J)
    {u_init : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    {τ_bar u_bdry : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ}
    {B_bdry : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ}
    (hu_init : ContinuousOn u_init (closure Ω))
    (hτ_bar : ContinuousOn τ_bar (frontier Ω ×ˢ Icc 0 T))
    (hu_bdry : ContinuousOn u_bdry (frontier Ω ×ˢ Icc 0 T))
    (hB_bdry : ContinuousOn B_bdry (frontier Ω ×ˢ Icc 0 T))
    {lam δlam : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ}
    {γ δγ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ}
    {ρ δρ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → Fin d → ℝ}
    (hlam : ContDiffOn ℝ 1 lam (U_open ×ˢ J)) (hδlam : ContDiffOn ℝ 1 δlam (U_open ×ˢ J))
    (hγ : ContDiffOn ℝ 1 γ (U_open ×ˢ J)) (hδγ : ContDiffOn ℝ 1 δγ (U_open ×ˢ J))
    (hρ : ContDiffOn ℝ 1 ρ (U_open ×ˢ J)) (hδρ : ContDiffOn ℝ 1 δρ (U_open ×ˢ J))
    (hUH_cd : ContDiff ℝ 1
      (fun q : (IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n) ×
        (EuclideanSpace ℝ (Fin d) × ℝ) ↦ UH q.1.1 q.1.2 q.2.1 q.2.2))
    (hH_cd : ContDiff ℝ 1
      (fun q : IbvpPrimalSpace d n × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        H q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
    (hF_cd : ContDiff ℝ 1 (ibvpNonlinearFlux f_nl A_nl))
    (hstat : ∀ p ∈ closure Ω ×ˢ Icc 0 T,
      IsIbvpStationaryPrimal f_nl A_nl H UH
        (ibvpDualP A_const B_const C_const lam γ ρ p) (ibvpDualL lam p) p.1 p.2) :
    HasDerivAt
      (fun ε : ℝ ↦ ibvpDualAction A_const B_const C_const f_nl A_nl H UH
        Ω Γ_τ Γ_u Γ_grad D T u_init τ_bar u_bdry B_bdry
        (fun q ↦ lam q + ε • δlam q) (fun q ↦ γ q + ε • δγ q) (fun q ↦ ρ q + ε • δρ q))
      (ibvpFirstVariation A_const B_const C_const f_nl A_nl Ω Γ_τ Γ_u Γ_grad D T
        u_init τ_bar u_bdry B_bdry
        (fun q ↦ (UH (ibvpDualP A_const B_const C_const lam γ ρ q) (ibvpDualL lam q) q.1 q.2).1)
        (fun q ↦ (UH (ibvpDualP A_const B_const C_const lam γ ρ q) (ibvpDualL lam q) q.1 q.2).2.1)
        (fun q ↦ (UH (ibvpDualP A_const B_const C_const lam γ ρ q) (ibvpDualL lam q) q.1 q.2).2.2)
        δlam δγ δρ) 0 := by
  have hd_int := hasDerivAt_ibvpInteriorDualAction hΩ_open hΩ_bdd hU_open hJ hsub
    hlam hδlam hγ hδγ hρ hδρ hUH_cd hH_cd hF_cd hstat
  have h1 : ∀ l : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ,
      ContDiffOn ℝ 1 l (U_open ×ˢ J) →
      IntegrableOn (fun x ↦ ∑ I : Fin n, l (x, 0) I * u_init x I) Ω volume := fun l hl ↦
    integrableOn_finset_sum _ fun I _ ↦ integrableOn_of_continuousOn_closure hΩ_bdd
      ((((Iff.mp contDiffOn_pi hl I).continuousOn.mono hsub).comp
        (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hx, left_mem_Icc.mpr hT.le⟩).mul (Iff.mp continuousOn_pi hu_init I))
  have h2 : ∀ l : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ,
      ContDiffOn ℝ 1 l (U_open ×ˢ J) →
      IntegrableOn (fun t ↦ ∫ y in frontier Ω ∩ Γ_τ,
        ∑ I : Fin n, l (y, t) I * τ_bar (y, t) I ∂D.boundaryMeasure)
        (Ioo 0 T) volume := fun l hl ↦ by
    have hti : ∀ I : Fin n, IntegrableOn (fun t ↦ ∫ y in frontier Ω ∩ Γ_τ,
        l (y, t) I * τ_bar (y, t) I ∂D.boundaryMeasure) (Ioo 0 T) volume := fun I ↦
      integrableOn_Ioo_integral_frontier_inter hΩ_bdd hD hΓ_τ
        ((((Iff.mp contDiffOn_pi hl I).continuousOn.mono hsub).mono
          (prod_mono frontier_subset_closure subset_rfl)).mul
          (Iff.mp continuousOn_pi hτ_bar I))
    refine (integrableOn_finset_sum Finset.univ fun I _ ↦ hti I).congr_fun
      (fun t ht ↦ ?_) measurableSet_Ioo
    rw [integral_finset_sum]
    intro I _
    exact integrableOn_frontier_inter hΩ_bdd hD hΓ_τ
      ((((((Iff.mp contDiffOn_pi hl I).continuousOn.mono hsub).mono
        (prod_mono frontier_subset_closure subset_rfl)).mul
        (Iff.mp continuousOn_pi hτ_bar I))).comp (continuousOn_id.prodMk continuousOn_const)
        fun y hy ↦ ⟨hy, Ioo_subset_Icc_self ht⟩)
  have h3 : ∀ g : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ,
      ContDiffOn ℝ 1 g (U_open ×ˢ J) →
      IntegrableOn (fun t ↦ ∫ y in frontier Ω ∩ Γ_u,
        ∑ I : Fin n, ∑ i : Fin d,
          g (y, t) I i * u_bdry (y, t) I * D.outwardNormal y i ∂D.boundaryMeasure)
        (Ioo 0 T) volume := fun g hg ↦ by
    have hg_c : ∀ (I : Fin n) (i : Fin d), ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ g p I i * u_bdry p I)
        (frontier Ω ×ˢ Icc 0 T) := fun I i ↦
      (((Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hg I) i).continuousOn.mono hsub).mono
        (prod_mono frontier_subset_closure subset_rfl)).mul
        (Iff.mp continuousOn_pi hu_bdry I)
    have hti : ∀ (I : Fin n) (i : Fin d), IntegrableOn (fun t ↦ ∫ y in frontier Ω ∩ Γ_u,
        (g (y, t) I i * u_bdry (y, t) I) * D.outwardNormal y i ∂D.boundaryMeasure)
        (Ioo 0 T) volume := fun I i ↦
      integrableOn_Ioo_integral_frontier_inter_normal hΩ_bdd hD hΓ_u i (hg_c I i)
    refine (integrableOn_finset_sum Finset.univ fun I _ ↦
      integrableOn_finset_sum Finset.univ fun i _ ↦ hti I i).congr_fun
      (fun t ht ↦ ?_) measurableSet_Ioo
    simp_rw [← integral_finset_sum _ fun i _ ↦
      integrableOn_frontier_inter_normal_mul hΩ_bdd hD hΓ_u (hg_c _ i) i ht]
    rw [← integral_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun i _ ↦
      integrableOn_frontier_inter_normal_mul hΩ_bdd hD hΓ_u (hg_c I i) i ht]
  have h4 : ∀ r : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → Fin d → ℝ,
      ContDiffOn ℝ 1 r (U_open ×ˢ J) →
      IntegrableOn (fun t ↦ ∫ y in frontier Ω ∩ Γ_grad,
        ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
          r (y, t) I i j * B_bdry (y, t) I i * D.outwardNormal y j ∂D.boundaryMeasure)
        (Ioo 0 T) volume := fun r hr ↦ by
    have hr_c : ∀ (I : Fin n) (i j : Fin d), ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ r p I i j * B_bdry p I i)
        (frontier Ω ×ˢ Icc 0 T) := fun I i j ↦
      (((Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi
        (Iff.mp contDiffOn_pi hr I) i) j).continuousOn.mono hsub).mono
        (prod_mono frontier_subset_closure subset_rfl)).mul
        (Iff.mp continuousOn_pi (Iff.mp continuousOn_pi hB_bdry I) i)
    have hti : ∀ (I : Fin n) (i j : Fin d), IntegrableOn (fun t ↦ ∫ y in frontier Ω ∩ Γ_grad,
        (r (y, t) I i j * B_bdry (y, t) I i) * D.outwardNormal y j ∂D.boundaryMeasure)
        (Ioo 0 T) volume := fun I i j ↦
      integrableOn_Ioo_integral_frontier_inter_normal hΩ_bdd hD hΓ_grad j (hr_c I i j)
    refine (integrableOn_finset_sum Finset.univ fun I _ ↦
      integrableOn_finset_sum Finset.univ fun i _ ↦
        integrableOn_finset_sum Finset.univ fun j _ ↦ hti I i j).congr_fun
      (fun t ht ↦ ?_) measurableSet_Ioo
    simp_rw [← integral_finset_sum _ fun j _ ↦
        integrableOn_frontier_inter_normal_mul hΩ_bdd hD hΓ_grad (hr_c _ _ j) j ht,
      ← integral_finset_sum _ fun i _ ↦ integrableOn_finset_sum _ fun j _ ↦
        integrableOn_frontier_inter_normal_mul hΩ_bdd hD hΓ_grad (hr_c _ i j) j ht]
    rw [← integral_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun i _ ↦
      integrableOn_finset_sum _ fun j _ ↦
        integrableOn_frontier_inter_normal_mul hΩ_bdd hD hΓ_grad (hr_c I i j) j ht]
  have hd1 : HasDerivAt (fun ε : ℝ ↦ ∫ x in Ω, ∑ I : Fin n, (lam (x, 0) I + ε * δlam (x, 0) I) *
      u_init x I) (∫ x in Ω, ∑ I : Fin n, δlam (x, 0) I * u_init x I) 0 := by
    have heq : (fun ε : ℝ ↦ ∫ x in Ω, ∑ I : Fin n, (lam (x, 0) I + ε * δlam (x, 0) I) *
        u_init x I) = fun ε ↦ (∫ x in Ω, ∑ I : Fin n, lam (x, 0) I * u_init x I) +
        ε * ∫ x in Ω, ∑ I : Fin n, δlam (x, 0) I * u_init x I := by
      ext ε
      have hpt : ∀ x, (∑ I : Fin n, (lam (x, 0) I + ε * δlam (x, 0) I) * u_init x I) =
          (∑ I : Fin n, lam (x, 0) I * u_init x I) +
            ε * (∑ I : Fin n, δlam (x, 0) I * u_init x I) := fun x ↦ by
        simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]; ring
      simp_rw [hpt]
      rw [integral_add (h1 lam hlam) ((h1 δlam hδlam).const_mul ε), integral_const_mul]
    rw [heq]; exact hasDerivAt_affine_real _ _
  have hd2 : HasDerivAt (fun ε : ℝ ↦ ∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_τ,
      ∑ I : Fin n, (lam (y, t) I + ε * δlam (y, t) I) * τ_bar (y, t) I ∂D.boundaryMeasure)
      (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_τ,
        ∑ I : Fin n, δlam (y, t) I * τ_bar (y, t) I ∂D.boundaryMeasure) 0 := by
    have heq : (fun ε : ℝ ↦ ∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_τ,
        ∑ I : Fin n, (lam (y, t) I + ε * δlam (y, t) I) * τ_bar (y, t) I ∂D.boundaryMeasure) =
        fun ε ↦ (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_τ,
          ∑ I : Fin n, lam (y, t) I * τ_bar (y, t) I ∂D.boundaryMeasure) +
          ε * ∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_τ,
            ∑ I : Fin n, δlam (y, t) I * τ_bar (y, t) I ∂D.boundaryMeasure := by
      ext ε
      have hslice : EqOn (fun t ↦ ∫ y in frontier Ω ∩ Γ_τ,
          ∑ I : Fin n, (lam (y, t) I + ε * δlam (y, t) I) * τ_bar (y, t) I ∂D.boundaryMeasure)
          (fun t ↦ (∫ y in frontier Ω ∩ Γ_τ,
              ∑ I : Fin n, lam (y, t) I * τ_bar (y, t) I ∂D.boundaryMeasure) +
            ε * (∫ y in frontier Ω ∩ Γ_τ,
              ∑ I : Fin n, δlam (y, t) I * τ_bar (y, t) I ∂D.boundaryMeasure)) (Ioo 0 T) :=
        fun t ht ↦ by
          have ha : IntegrableOn (fun y ↦ ∑ I : Fin n, lam (y, t) I * τ_bar (y, t) I)
              (frontier Ω ∩ Γ_τ) D.boundaryMeasure :=
            integrableOn_finset_sum _ fun I _ ↦ integrableOn_frontier_inter hΩ_bdd hD hΓ_τ
              (((((Iff.mp contDiffOn_pi hlam I).continuousOn.mono hsub).mono
                (prod_mono frontier_subset_closure subset_rfl)).mul
                (Iff.mp continuousOn_pi hτ_bar I)).comp (continuousOn_id.prodMk continuousOn_const)
                fun y hy ↦ ⟨hy, Ioo_subset_Icc_self ht⟩)
          have hb : IntegrableOn (fun y ↦ ∑ I : Fin n, δlam (y, t) I * τ_bar (y, t) I)
              (frontier Ω ∩ Γ_τ) D.boundaryMeasure :=
            integrableOn_finset_sum _ fun I _ ↦ integrableOn_frontier_inter hΩ_bdd hD hΓ_τ
              (((((Iff.mp contDiffOn_pi hδlam I).continuousOn.mono hsub).mono
                (prod_mono frontier_subset_closure subset_rfl)).mul
                (Iff.mp continuousOn_pi hτ_bar I)).comp (continuousOn_id.prodMk continuousOn_const)
                fun y hy ↦ ⟨hy, Ioo_subset_Icc_self ht⟩)
          have hpt : ∀ y, (∑ I : Fin n, (lam (y, t) I + ε * δlam (y, t) I) * τ_bar (y, t) I) =
              (∑ I : Fin n, lam (y, t) I * τ_bar (y, t) I) +
                ε * (∑ I : Fin n, δlam (y, t) I * τ_bar (y, t) I) := fun y ↦ by
            simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]; ring
          simp_rw [hpt]
          rw [integral_add ha (hb.const_mul ε), integral_const_mul]
      rw [setIntegral_congr_fun measurableSet_Ioo hslice,
        integral_add (h2 lam hlam) ((h2 δlam hδlam).const_mul ε), integral_const_mul]
    rw [heq]; exact hasDerivAt_affine_real _ _
  have hd3 : HasDerivAt (fun ε : ℝ ↦ ∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_u,
      ∑ I : Fin n, ∑ i : Fin d,
        (γ (y, t) I i + ε * δγ (y, t) I i) * u_bdry (y, t) I * D.outwardNormal y i
          ∂D.boundaryMeasure)
      (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_u,
        ∑ I : Fin n, ∑ i : Fin d,
          δγ (y, t) I i * u_bdry (y, t) I * D.outwardNormal y i ∂D.boundaryMeasure) 0 := by
    have heq : (fun ε : ℝ ↦ ∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_u,
        ∑ I : Fin n, ∑ i : Fin d,
          (γ (y, t) I i + ε * δγ (y, t) I i) * u_bdry (y, t) I * D.outwardNormal y i
            ∂D.boundaryMeasure) =
        fun ε ↦ (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_u,
          ∑ I : Fin n, ∑ i : Fin d,
            γ (y, t) I i * u_bdry (y, t) I * D.outwardNormal y i ∂D.boundaryMeasure) +
          ε * ∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_u,
            ∑ I : Fin n, ∑ i : Fin d,
              δγ (y, t) I i * u_bdry (y, t) I * D.outwardNormal y i ∂D.boundaryMeasure := by
      ext ε
      have hslice : EqOn (fun t ↦ ∫ y in frontier Ω ∩ Γ_u, ∑ I : Fin n, ∑ i : Fin d,
          (γ (y, t) I i + ε * δγ (y, t) I i) * u_bdry (y, t) I * D.outwardNormal y i
            ∂D.boundaryMeasure)
          (fun t ↦ (∫ y in frontier Ω ∩ Γ_u, ∑ I : Fin n, ∑ i : Fin d,
              γ (y, t) I i * u_bdry (y, t) I * D.outwardNormal y i ∂D.boundaryMeasure) +
            ε * (∫ y in frontier Ω ∩ Γ_u, ∑ I : Fin n, ∑ i : Fin d,
              δγ (y, t) I i * u_bdry (y, t) I * D.outwardNormal y i ∂D.boundaryMeasure))
          (Ioo 0 T) := fun t ht ↦ by
        have ha : IntegrableOn (fun y ↦ ∑ I : Fin n, ∑ i : Fin d,
            γ (y, t) I i * u_bdry (y, t) I * D.outwardNormal y i)
            (frontier Ω ∩ Γ_u) D.boundaryMeasure :=
          integrableOn_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun i _ ↦
            integrableOn_frontier_inter_normal_mul hΩ_bdd hD hΓ_u
              ((((Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hγ I) i).continuousOn.mono hsub).mono
                (prod_mono frontier_subset_closure subset_rfl)).mul
                (Iff.mp continuousOn_pi hu_bdry I)) i ht
        have hb : IntegrableOn (fun y ↦ ∑ I : Fin n, ∑ i : Fin d,
            δγ (y, t) I i * u_bdry (y, t) I * D.outwardNormal y i)
            (frontier Ω ∩ Γ_u) D.boundaryMeasure :=
          integrableOn_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun i _ ↦
            integrableOn_frontier_inter_normal_mul hΩ_bdd hD hΓ_u
              ((((Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hδγ I) i).continuousOn.mono
                hsub).mono (prod_mono frontier_subset_closure subset_rfl)).mul
                (Iff.mp continuousOn_pi hu_bdry I)) i ht
        have hpt : ∀ y, (∑ I : Fin n, ∑ i : Fin d,
            (γ (y, t) I i + ε * δγ (y, t) I i) * u_bdry (y, t) I * D.outwardNormal y i) =
            (∑ I : Fin n, ∑ i : Fin d, γ (y, t) I i * u_bdry (y, t) I * D.outwardNormal y i) +
              ε * (∑ I : Fin n, ∑ i : Fin d,
                δγ (y, t) I i * u_bdry (y, t) I * D.outwardNormal y i) := fun y ↦ by
          simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]; ring
        simp_rw [hpt]
        rw [integral_add ha (hb.const_mul ε), integral_const_mul]
      rw [setIntegral_congr_fun measurableSet_Ioo hslice,
        integral_add (h3 γ hγ) ((h3 δγ hδγ).const_mul ε), integral_const_mul]
    rw [heq]; exact hasDerivAt_affine_real _ _
  have hd4 : HasDerivAt (fun ε : ℝ ↦ ∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_grad,
      ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
        (ρ (y, t) I i j + ε * δρ (y, t) I i j) * B_bdry (y, t) I i * D.outwardNormal y j
          ∂D.boundaryMeasure)
      (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_grad,
        ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
          δρ (y, t) I i j * B_bdry (y, t) I i * D.outwardNormal y j ∂D.boundaryMeasure) 0 := by
    have heq : (fun ε : ℝ ↦ ∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_grad,
        ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
          (ρ (y, t) I i j + ε * δρ (y, t) I i j) * B_bdry (y, t) I i * D.outwardNormal y j
            ∂D.boundaryMeasure) =
        fun ε ↦ (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_grad,
          ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
            ρ (y, t) I i j * B_bdry (y, t) I i * D.outwardNormal y j ∂D.boundaryMeasure) +
          ε * ∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_grad,
            ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
              δρ (y, t) I i j * B_bdry (y, t) I i * D.outwardNormal y j ∂D.boundaryMeasure := by
      ext ε
      have hslice : EqOn (fun t ↦ ∫ y in frontier Ω ∩ Γ_grad, ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
          (ρ (y, t) I i j + ε * δρ (y, t) I i j) * B_bdry (y, t) I i * D.outwardNormal y j
            ∂D.boundaryMeasure)
          (fun t ↦ (∫ y in frontier Ω ∩ Γ_grad, ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
              ρ (y, t) I i j * B_bdry (y, t) I i * D.outwardNormal y j ∂D.boundaryMeasure) +
            ε * (∫ y in frontier Ω ∩ Γ_grad, ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
              δρ (y, t) I i j * B_bdry (y, t) I i * D.outwardNormal y j ∂D.boundaryMeasure))
          (Ioo 0 T) := fun t ht ↦ by
        have ha : IntegrableOn (fun y ↦ ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
            ρ (y, t) I i j * B_bdry (y, t) I i * D.outwardNormal y j)
            (frontier Ω ∩ Γ_grad) D.boundaryMeasure :=
          integrableOn_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun i _ ↦
            integrableOn_finset_sum _ fun j _ ↦
              integrableOn_frontier_inter_normal_mul hΩ_bdd hD hΓ_grad
                ((((Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi
                  (Iff.mp contDiffOn_pi hρ I) i) j).continuousOn.mono hsub).mono
                  (prod_mono frontier_subset_closure subset_rfl)).mul
                  (Iff.mp continuousOn_pi (Iff.mp continuousOn_pi hB_bdry I) i)) j ht
        have hb : IntegrableOn (fun y ↦ ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
            δρ (y, t) I i j * B_bdry (y, t) I i * D.outwardNormal y j)
            (frontier Ω ∩ Γ_grad) D.boundaryMeasure :=
          integrableOn_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun i _ ↦
            integrableOn_finset_sum _ fun j _ ↦
              integrableOn_frontier_inter_normal_mul hΩ_bdd hD hΓ_grad
                ((((Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi
                  (Iff.mp contDiffOn_pi hδρ I) i) j).continuousOn.mono hsub).mono
                  (prod_mono frontier_subset_closure subset_rfl)).mul
                  (Iff.mp continuousOn_pi (Iff.mp continuousOn_pi hB_bdry I) i)) j ht
        have hpt : ∀ y, (∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
            (ρ (y, t) I i j + ε * δρ (y, t) I i j) * B_bdry (y, t) I i * D.outwardNormal y j) =
            (∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
              ρ (y, t) I i j * B_bdry (y, t) I i * D.outwardNormal y j) +
              ε * (∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
                δρ (y, t) I i j * B_bdry (y, t) I i * D.outwardNormal y j) := fun y ↦ by
          simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]; ring
        simp_rw [hpt]
        rw [integral_add ha (hb.const_mul ε), integral_const_mul]
      rw [setIntegral_congr_fun measurableSet_Ioo hslice,
        integral_add (h4 ρ hρ) ((h4 δρ hδρ).const_mul ε), integral_const_mul]
    rw [heq]; exact hasDerivAt_affine_real _ _
  simpa only [ibvpDualAction_apply, ibvpFirstVariation_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
    (((hd_int.fun_sub hd1).fun_sub hd2).fun_add hd3).fun_add hd4

/-- **Collected residual-boundary expansion of $\delta S_{ibvp}$ for admissible variations**
(`Dislocations_dual.tex`, Section 5, lines 363–385): when
$(\delta\lambda, \delta\gamma, \delta\rho)$ vanishes at $t = T$ and on the complementary
boundary parts $\partial\Omega \setminus \Gamma_\tau$, $\partial\Omega \setminus \Gamma_u$,
$\partial\Omega \setminus \Gamma_{\nabla u}$, the terminal integral vanishes and the lateral
boundary integrals combine with the prescribed data
$(\overline{u}^{(i)}, \overline{\tau}, \overline{u}^{(b)}, \overline{B})$. -/
theorem ibvpFirstVariation_eq_collected_of_admissible
    {A_const : Fin n → Fin n → ℝ} {B_const : Fin n → Fin n → Fin d → ℝ}
    {C_const : Fin n → Fin n → Fin d → Fin d → ℝ}
    {f_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) → Fin n → ℝ}
    {A_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) →
      Fin n → Fin d → ℝ}
    {Ω Γ_τ Γ_u Γ_grad U_open : Set (EuclideanSpace ℝ (Fin d))}
    {D : MeasureTheory.GaussGreenBundle d} {J : Set ℝ} {T : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hD : MeasureTheory.IsGaussGreenBoundaryDomain Ω D) (hT : 0 < T)
    (hΓ_τ : IsOpen Γ_τ) (hΓ_u : IsOpen Γ_u) (hΓ_grad : IsOpen Γ_grad)
    (hU_open : IsOpen U_open) (hJ : IsOpen J)
    (hsub : closure Ω ×ˢ Icc 0 T ⊆ U_open ×ˢ J)
    {u_init : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    {τ_bar u_bdry : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ}
    {B_bdry : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ}
    (hu_init : ContinuousOn u_init (closure Ω))
    (hτ_bar : ContinuousOn τ_bar (frontier Ω ×ˢ Icc 0 T))
    (hu_bdry : ContinuousOn u_bdry (frontier Ω ×ˢ Icc 0 T))
    (hB_bdry : ContinuousOn B_bdry (frontier Ω ×ˢ Icc 0 T))
    {uH δlam : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ}
    {BH δγ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ}
    {CH δρ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → Fin d → ℝ}
    (huH : ContDiffOn ℝ 1 uH (U_open ×ˢ J)) (hBH : ContDiffOn ℝ 1 BH (U_open ×ˢ J))
    (hCH : ContDiffOn ℝ 1 CH (U_open ×ˢ J))
    (hδlam : ContDiffOn ℝ 1 δlam (U_open ×ˢ J)) (hδγ : ContDiffOn ℝ 1 δγ (U_open ×ˢ J))
    (hδρ : ContDiffOn ℝ 1 δρ (U_open ×ˢ J))
    (hF_cd : ContDiff ℝ 1 (ibvpNonlinearFlux f_nl A_nl))
    (hadm : IsIbvpAdmissibleVariation Ω Γ_τ Γ_u Γ_grad T δlam δγ δρ) :
    ibvpFirstVariation A_const B_const C_const f_nl A_nl Ω Γ_τ Γ_u Γ_grad D T
        u_init τ_bar u_bdry B_bdry uH BH CH δlam δγ δρ =
      (∫ x in Ω, ∑ I : Fin n, δlam (x, 0) I * (uH (x, 0) I - u_init x I)) +
      (∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n,
        δlam p I * ibvpEvolutionResidual A_const B_const C_const f_nl A_nl uH BH CH p I) +
      (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_τ,
        ∑ I : Fin n, δlam (y, t) I *
          ((∑ k : Fin d,
              ibvpTractionFlux B_const C_const A_nl (uH (y, t)) (BH (y, t)) (CH (y, t)) I k *
                D.outwardNormal y k) - τ_bar (y, t) I) ∂D.boundaryMeasure) -
      (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_u,
        ∑ I : Fin n, ∑ i : Fin d,
          δγ (y, t) I i * (uH (y, t) I - u_bdry (y, t) I) * D.outwardNormal y i
            ∂D.boundaryMeasure) +
      (∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, ∑ i : Fin d,
        δγ p I i * ibvpGradResidual uH BH p I i) -
      (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_grad,
        ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
          δρ (y, t) I i j * (BH (y, t) I i - B_bdry (y, t) I i) * D.outwardNormal y j
            ∂D.boundaryMeasure) +
      (∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
        δρ p I i j * ibvpHessResidual BH CH p I i j) := by
  obtain ⟨hT_zero, hτ_zero, hu_zero, hB_zero⟩ :=
    (isIbvpAdmissibleVariation_iff _ _ _ _ _ _ _ _).mp hadm
  rw [ibvpFirstVariation_apply,
    ibvpInteriorFirstVariation_eq_collected hΩ_open hΩ_bdd hD hT hU_open hJ hsub
      huH hBH hCH hδlam hδγ hδρ hF_cd]
  have hterm_T : (∫ x in Ω, ∑ I : Fin n, δlam (x, T) I * uH (x, T) I) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
      Finset.sum_eq_zero fun I _ ↦ by simp [hT_zero x (subset_closure hx) I]
  have hinit_comb : (∫ x in Ω, ∑ I : Fin n, δlam (x, 0) I * uH (x, 0) I) -
      (∫ x in Ω, ∑ I : Fin n, δlam (x, 0) I * u_init x I) =
      ∫ x in Ω, ∑ I : Fin n, δlam (x, 0) I * (uH (x, 0) I - u_init x I) := by
    have ha : IntegrableOn (fun x ↦ ∑ I : Fin n, δlam (x, 0) I * uH (x, 0) I) Ω volume :=
      integrableOn_finset_sum _ fun I _ ↦ integrableOn_of_continuousOn_closure hΩ_bdd
        ((((Iff.mp contDiffOn_pi hδlam I).continuousOn.mul
          (Iff.mp contDiffOn_pi huH I).continuousOn).mono hsub).comp
          (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, left_mem_Icc.mpr hT.le⟩)
    have hb : IntegrableOn (fun x ↦ ∑ I : Fin n, δlam (x, 0) I * u_init x I) Ω volume :=
      integrableOn_finset_sum _ fun I _ ↦ integrableOn_of_continuousOn_closure hΩ_bdd
        ((((Iff.mp contDiffOn_pi hδlam I).continuousOn.mono hsub).comp
          (continuousOn_id.prodMk continuousOn_const)
          fun x hx ↦ ⟨hx, left_mem_Icc.mpr hT.le⟩).mul (Iff.mp continuousOn_pi hu_init I))
    rw [← integral_sub ha hb]
    refine setIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ ?_
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hF_comp := hF_cd.comp_contDiffOn (huH.prodMk (hBH.prodMk hCH))
  have hAnl_cd : ∀ (I : Fin n) (k : Fin d),
      ContDiffOn ℝ 1 (fun p ↦ A_nl (uH p) (BH p) (CH p) I k) (U_open ×ˢ J) := fun I k ↦ by
    have h2_eq : (fun p ↦ A_nl (uH p) (BH p) (CH p) I k) =
        fun x ↦ ((ibvpNonlinearFlux f_nl A_nl ∘ fun x ↦ (uH x, BH x, CH x)) x).2 I k := by
      ext p; simp [ibvpNonlinearFlux_apply]
    rw [h2_eq]
    exact Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hF_comp.snd I) k
  have hτ_comb :
      (∫ t in Ioo 0 T, ∫ y in frontier Ω, ∑ I : Fin n, δlam (y, t) I *
        ∑ k : Fin d, ibvpTractionFlux B_const C_const A_nl (uH (y, t)) (BH (y, t)) (CH (y, t)) I k *
          D.outwardNormal y k ∂D.boundaryMeasure) -
      (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_τ,
        ∑ I : Fin n, δlam (y, t) I * τ_bar (y, t) I ∂D.boundaryMeasure) =
      ∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_τ, ∑ I : Fin n, δlam (y, t) I *
        ((∑ k : Fin d,
            ibvpTractionFlux B_const C_const A_nl (uH (y, t)) (BH (y, t)) (CH (y, t)) I k *
              D.outwardNormal y k) - τ_bar (y, t) I) ∂D.boundaryMeasure := by
    have hfl_c : ∀ (I : Fin n) (k : Fin d), ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
          δlam p I * ibvpTractionFlux B_const C_const A_nl (uH p) (BH p) (CH p) I k)
        (frontier Ω ×ˢ Icc 0 T) := fun I k ↦ by
      have hfl_eq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
            δlam p I * ibvpTractionFlux B_const C_const A_nl (uH p) (BH p) (CH p) I k) =
          fun p ↦ δlam p I * (A_nl (uH p) (BH p) (CH p) I k +
            (∑ J' : Fin n, B_const I J' k * uH p J') +
            (∑ J' : Fin n, ∑ i : Fin d, C_const I J' i k * BH p J' i)) := by
        ext p; simp [ibvpTractionFlux_apply]
      rw [hfl_eq]
      exact (((Iff.mp contDiffOn_pi hδlam I).continuousOn.mul
        ((hAnl_cd I k).continuousOn.add
          (continuousOn_finset_sum _ fun J' _ ↦
            continuousOn_const.mul (Iff.mp contDiffOn_pi huH J').continuousOn) |>.add
          (continuousOn_finset_sum _ fun J' _ ↦ continuousOn_finset_sum _ fun i _ ↦
            continuousOn_const.mul
              (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hBH J') i).continuousOn))).mono
        hsub).mono (prod_mono frontier_subset_closure subset_rfl)
    have hfl_int : IntegrableOn (fun t ↦ ∫ y in frontier Ω ∩ Γ_τ, ∑ I : Fin n, δlam (y, t) I *
        ∑ k : Fin d, ibvpTractionFlux B_const C_const A_nl (uH (y, t)) (BH (y, t)) (CH (y, t)) I k *
          D.outwardNormal y k ∂D.boundaryMeasure) (Ioo 0 T) volume := by
      refine (integrableOn_finset_sum Finset.univ fun I _ ↦
        integrableOn_finset_sum Finset.univ fun k _ ↦
          integrableOn_Ioo_integral_frontier_inter_normal hΩ_bdd hD hΓ_τ k (hfl_c I k)).congr_fun
        (fun t ht ↦ ?_) measurableSet_Ioo
      simp_rw [Finset.mul_sum]
      simp_rw [← integral_finset_sum _ fun k _ ↦
        integrableOn_frontier_inter_normal_mul hΩ_bdd hD hΓ_τ (hfl_c _ k) k ht]
      rw [← integral_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun k _ ↦
        integrableOn_frontier_inter_normal_mul hΩ_bdd hD hΓ_τ (hfl_c I k) k ht]
      refine setIntegral_congr_fun (isClosed_frontier.measurableSet.inter hΓ_τ.measurableSet)
        fun y _ ↦ ?_
      refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hτ_int : IntegrableOn (fun t ↦ ∫ y in frontier Ω ∩ Γ_τ,
        ∑ I : Fin n, δlam (y, t) I * τ_bar (y, t) I ∂D.boundaryMeasure) (Ioo 0 T) volume := by
      refine (integrableOn_finset_sum Finset.univ fun I _ ↦
        integrableOn_Ioo_integral_frontier_inter
          hΩ_bdd hD hΓ_τ ((((Iff.mp contDiffOn_pi hδlam I).continuousOn.mono hsub).mono
            (prod_mono frontier_subset_closure subset_rfl)).mul
            (Iff.mp continuousOn_pi hτ_bar I))).congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
      rw [integral_finset_sum]
      · rfl
      · intro I _
        exact integrableOn_frontier_inter hΩ_bdd hD hΓ_τ
          ((((((Iff.mp contDiffOn_pi hδlam I).continuousOn.mono hsub).mono
            (prod_mono frontier_subset_closure subset_rfl)).mul
            (Iff.mp continuousOn_pi hτ_bar I))).comp (continuousOn_id.prodMk continuousOn_const)
            fun y hy ↦ ⟨hy, Ioo_subset_Icc_self ht⟩)
    have hfr_eq : (∫ t in Ioo 0 T, ∫ y in frontier Ω, ∑ I : Fin n, δlam (y, t) I *
          ∑ k : Fin d,
            ibvpTractionFlux B_const C_const A_nl (uH (y, t)) (BH (y, t)) (CH (y, t)) I k *
            D.outwardNormal y k ∂D.boundaryMeasure) =
        ∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_τ, ∑ I : Fin n, δlam (y, t) I *
          ∑ k : Fin d,
            ibvpTractionFlux B_const C_const A_nl (uH (y, t)) (BH (y, t)) (CH (y, t)) I k *
            D.outwardNormal y k ∂D.boundaryMeasure :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
        setIntegral_frontier_eq_inter hΓ_τ fun y hy ↦
          Finset.sum_eq_zero fun I _ ↦ by simp [hτ_zero y hy t ht I]
    rw [hfr_eq, ← integral_sub hfl_int hτ_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ha : IntegrableOn (fun y ↦ ∑ I : Fin n, δlam (y, t) I * ∑ k : Fin d,
        ibvpTractionFlux B_const C_const A_nl (uH (y, t)) (BH (y, t)) (CH (y, t)) I k *
          D.outwardNormal y k) (frontier Ω ∩ Γ_τ) D.boundaryMeasure :=
      (integrableOn_finset_sum Finset.univ fun I _ ↦
        integrableOn_finset_sum Finset.univ fun k _ ↦
          integrableOn_frontier_inter_normal_mul hΩ_bdd hD hΓ_τ (hfl_c I k) k ht).congr_fun
        (fun y _ ↦ by
          refine Finset.sum_congr rfl fun I _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring)
        (isClosed_frontier.measurableSet.inter hΓ_τ.measurableSet)
    have hb : IntegrableOn (fun y ↦ ∑ I : Fin n, δlam (y, t) I * τ_bar (y, t) I)
        (frontier Ω ∩ Γ_τ) D.boundaryMeasure :=
      integrableOn_finset_sum _ fun I _ ↦ integrableOn_frontier_inter hΩ_bdd hD hΓ_τ
        ((((((Iff.mp contDiffOn_pi hδlam I).continuousOn.mono hsub).mono
          (prod_mono frontier_subset_closure subset_rfl)).mul
          (Iff.mp continuousOn_pi hτ_bar I))).comp (continuousOn_id.prodMk continuousOn_const)
          fun y hy ↦ ⟨hy, Ioo_subset_Icc_self ht⟩)
    rw [← integral_sub ha hb]
    refine setIntegral_congr_fun (isClosed_frontier.measurableSet.inter hΓ_τ.measurableSet)
      fun y _ ↦ ?_
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hu_comb :
      -(∫ t in Ioo 0 T, ∫ y in frontier Ω, ∑ I : Fin n, ∑ i : Fin d,
          δγ (y, t) I i * uH (y, t) I * D.outwardNormal y i ∂D.boundaryMeasure) +
      (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_u, ∑ I : Fin n, ∑ i : Fin d,
        δγ (y, t) I i * u_bdry (y, t) I * D.outwardNormal y i ∂D.boundaryMeasure) =
      -(∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_u, ∑ I : Fin n, ∑ i : Fin d,
        δγ (y, t) I i * (uH (y, t) I - u_bdry (y, t) I) * D.outwardNormal y i
          ∂D.boundaryMeasure) := by
    have huH_c : ∀ (I : Fin n) (i : Fin d), ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ δγ p I i * uH p I) (frontier Ω ×ˢ Icc 0 T) :=
      fun I i ↦ (((Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hδγ I) i).continuousOn.mul
        (Iff.mp contDiffOn_pi huH I).continuousOn).mono hsub).mono
        (prod_mono frontier_subset_closure subset_rfl)
    have hub_c : ∀ (I : Fin n) (i : Fin d), ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ δγ p I i * u_bdry p I) (frontier Ω ×ˢ Icc 0 T) :=
      fun I i ↦ (((Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hδγ I) i).continuousOn.mono hsub).mono
        (prod_mono frontier_subset_closure subset_rfl)).mul (Iff.mp continuousOn_pi hu_bdry I)
    have ha_int : IntegrableOn (fun t ↦ ∫ y in frontier Ω ∩ Γ_u, ∑ I : Fin n, ∑ i : Fin d,
        δγ (y, t) I i * uH (y, t) I * D.outwardNormal y i ∂D.boundaryMeasure) (Ioo 0 T) volume := by
      refine (integrableOn_finset_sum Finset.univ fun I _ ↦
        integrableOn_finset_sum Finset.univ fun i _ ↦
          integrableOn_Ioo_integral_frontier_inter_normal hΩ_bdd hD hΓ_u i (huH_c I i)).congr_fun
        (fun t ht ↦ ?_) measurableSet_Ioo
      simp_rw [← integral_finset_sum _ fun i _ ↦
        integrableOn_frontier_inter_normal_mul hΩ_bdd hD hΓ_u (huH_c _ i) i ht]
      rw [← integral_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun i _ ↦
        integrableOn_frontier_inter_normal_mul hΩ_bdd hD hΓ_u (huH_c I i) i ht]
    have hb_int : IntegrableOn (fun t ↦ ∫ y in frontier Ω ∩ Γ_u, ∑ I : Fin n, ∑ i : Fin d,
        δγ (y, t) I i * u_bdry (y, t) I * D.outwardNormal y i ∂D.boundaryMeasure)
        (Ioo 0 T) volume := by
      refine (integrableOn_finset_sum Finset.univ fun I _ ↦
        integrableOn_finset_sum Finset.univ fun i _ ↦
          integrableOn_Ioo_integral_frontier_inter_normal hΩ_bdd hD hΓ_u i (hub_c I i)).congr_fun
        (fun t ht ↦ ?_) measurableSet_Ioo
      simp_rw [← integral_finset_sum _ fun i _ ↦
        integrableOn_frontier_inter_normal_mul hΩ_bdd hD hΓ_u (hub_c _ i) i ht]
      rw [← integral_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun i _ ↦
        integrableOn_frontier_inter_normal_mul hΩ_bdd hD hΓ_u (hub_c I i) i ht]
    have hfr_eq : (∫ t in Ioo 0 T, ∫ y in frontier Ω, ∑ I : Fin n, ∑ i : Fin d,
          δγ (y, t) I i * uH (y, t) I * D.outwardNormal y i ∂D.boundaryMeasure) =
        ∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_u, ∑ I : Fin n, ∑ i : Fin d,
          δγ (y, t) I i * uH (y, t) I * D.outwardNormal y i ∂D.boundaryMeasure :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
        setIntegral_frontier_eq_inter hΓ_u fun y hy ↦
          Finset.sum_eq_zero fun I _ ↦ Finset.sum_eq_zero fun i _ ↦ by simp [hu_zero y hy t ht I i]
    have hneg : ∀ (a b : ℝ), -a + b = -(a - b) := fun a b ↦ by ring
    rw [hfr_eq, hneg, ← integral_sub ha_int hb_int]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ha : IntegrableOn (fun y ↦ ∑ I : Fin n, ∑ i : Fin d,
        δγ (y, t) I i * uH (y, t) I * D.outwardNormal y i)
        (frontier Ω ∩ Γ_u) D.boundaryMeasure :=
      integrableOn_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun i _ ↦
        integrableOn_frontier_inter_normal_mul hΩ_bdd hD hΓ_u (huH_c I i) i ht
    have hb : IntegrableOn (fun y ↦ ∑ I : Fin n, ∑ i : Fin d,
        δγ (y, t) I i * u_bdry (y, t) I * D.outwardNormal y i)
        (frontier Ω ∩ Γ_u) D.boundaryMeasure :=
      integrableOn_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun i _ ↦
        integrableOn_frontier_inter_normal_mul hΩ_bdd hD hΓ_u (hub_c I i) i ht
    rw [← integral_sub ha hb]
    refine setIntegral_congr_fun (isClosed_frontier.measurableSet.inter hΓ_u.measurableSet)
      fun y _ ↦ ?_
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  have hB_comb :
      -(∫ t in Ioo 0 T, ∫ y in frontier Ω, ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
          δρ (y, t) I i j * BH (y, t) I i * D.outwardNormal y j ∂D.boundaryMeasure) +
      (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_grad, ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
        δρ (y, t) I i j * B_bdry (y, t) I i * D.outwardNormal y j ∂D.boundaryMeasure) =
      -(∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_grad, ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
        δρ (y, t) I i j * (BH (y, t) I i - B_bdry (y, t) I i) * D.outwardNormal y j
          ∂D.boundaryMeasure) := by
    have hBH_c : ∀ (I : Fin n) (i j : Fin d), ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ δρ p I i j * BH p I i) (frontier Ω ×ˢ Icc 0 T) :=
      fun I i j ↦ (((Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi
        (Iff.mp contDiffOn_pi hδρ I) i) j).continuousOn.mul
        (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hBH I) i).continuousOn).mono hsub).mono
        (prod_mono frontier_subset_closure subset_rfl)
    have hBb_c : ∀ (I : Fin n) (i j : Fin d), ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ δρ p I i j * B_bdry p I i)
        (frontier Ω ×ˢ Icc 0 T) := fun I i j ↦
      (((Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi
        (Iff.mp contDiffOn_pi hδρ I) i) j).continuousOn.mono hsub).mono
        (prod_mono frontier_subset_closure subset_rfl)).mul
        (Iff.mp continuousOn_pi (Iff.mp continuousOn_pi hB_bdry I) i)
    have ha_int : IntegrableOn (fun t ↦ ∫ y in frontier Ω ∩ Γ_grad,
        ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
          δρ (y, t) I i j * BH (y, t) I i * D.outwardNormal y j ∂D.boundaryMeasure)
        (Ioo 0 T) volume := by
      refine (integrableOn_finset_sum Finset.univ fun I _ ↦
        integrableOn_finset_sum Finset.univ fun i _ ↦
          integrableOn_finset_sum Finset.univ fun j _ ↦
            integrableOn_Ioo_integral_frontier_inter_normal hΩ_bdd hD hΓ_grad j
              (hBH_c I i j)).congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
      simp_rw [← integral_finset_sum _ fun j _ ↦
          integrableOn_frontier_inter_normal_mul hΩ_bdd hD hΓ_grad (hBH_c _ _ j) j ht,
        ← integral_finset_sum _ fun i _ ↦ integrableOn_finset_sum _ fun j _ ↦
          integrableOn_frontier_inter_normal_mul hΩ_bdd hD hΓ_grad (hBH_c _ i j) j ht]
      rw [← integral_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun i _ ↦
        integrableOn_finset_sum _ fun j _ ↦
          integrableOn_frontier_inter_normal_mul hΩ_bdd hD hΓ_grad (hBH_c I i j) j ht]
    have hb_int : IntegrableOn (fun t ↦ ∫ y in frontier Ω ∩ Γ_grad,
        ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
          δρ (y, t) I i j * B_bdry (y, t) I i * D.outwardNormal y j ∂D.boundaryMeasure)
        (Ioo 0 T) volume := by
      refine (integrableOn_finset_sum Finset.univ fun I _ ↦
        integrableOn_finset_sum Finset.univ fun i _ ↦
          integrableOn_finset_sum Finset.univ fun j _ ↦
            integrableOn_Ioo_integral_frontier_inter_normal hΩ_bdd hD hΓ_grad j
              (hBb_c I i j)).congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
      simp_rw [← integral_finset_sum _ fun j _ ↦
          integrableOn_frontier_inter_normal_mul hΩ_bdd hD hΓ_grad (hBb_c _ _ j) j ht,
        ← integral_finset_sum _ fun i _ ↦ integrableOn_finset_sum _ fun j _ ↦
          integrableOn_frontier_inter_normal_mul hΩ_bdd hD hΓ_grad (hBb_c _ i j) j ht]
      rw [← integral_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun i _ ↦
        integrableOn_finset_sum _ fun j _ ↦
          integrableOn_frontier_inter_normal_mul hΩ_bdd hD hΓ_grad (hBb_c I i j) j ht]
    have hfr_eq : (∫ t in Ioo 0 T, ∫ y in frontier Ω, ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
          δρ (y, t) I i j * BH (y, t) I i * D.outwardNormal y j ∂D.boundaryMeasure) =
        ∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_grad, ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
          δρ (y, t) I i j * BH (y, t) I i * D.outwardNormal y j ∂D.boundaryMeasure :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
        setIntegral_frontier_eq_inter hΓ_grad fun y hy ↦
          Finset.sum_eq_zero fun I _ ↦ Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
            by simp [hB_zero y hy t ht I i j]
    have hneg : ∀ (a b : ℝ), -a + b = -(a - b) := fun a b ↦ by ring
    rw [hfr_eq, hneg, ← integral_sub ha_int hb_int]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ha : IntegrableOn (fun y ↦ ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
        δρ (y, t) I i j * BH (y, t) I i * D.outwardNormal y j)
        (frontier Ω ∩ Γ_grad) D.boundaryMeasure :=
      integrableOn_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun i _ ↦
        integrableOn_finset_sum _ fun j _ ↦
          integrableOn_frontier_inter_normal_mul hΩ_bdd hD hΓ_grad (hBH_c I i j) j ht
    have hb : IntegrableOn (fun y ↦ ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
        δρ (y, t) I i j * B_bdry (y, t) I i * D.outwardNormal y j)
        (frontier Ω ∩ Γ_grad) D.boundaryMeasure :=
      integrableOn_finset_sum _ fun I _ ↦ integrableOn_finset_sum _ fun i _ ↦
        integrableOn_finset_sum _ fun j _ ↦
          integrableOn_frontier_inter_normal_mul hΩ_bdd hD hΓ_grad (hBb_c I i j) j ht
    rw [← integral_sub ha hb]
    refine setIntegral_congr_fun (isClosed_frontier.measurableSet.inter hΓ_grad.measurableSet)
      fun y _ ↦ ?_
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [hterm_T, sub_zero]
  calc
    (∫ x in Ω, ∑ I : Fin n, δlam (x, 0) I * uH (x, 0) I) +
      (∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n,
        δlam p I * ibvpEvolutionResidual A_const B_const C_const f_nl A_nl uH BH CH p I) +
      (∫ t in Ioo 0 T, ∫ y in frontier Ω, ∑ I : Fin n, δlam (y, t) I *
        ∑ k : Fin d, ibvpTractionFlux B_const C_const A_nl (uH (y, t)) (BH (y, t)) (CH (y, t)) I k *
          D.outwardNormal y k ∂D.boundaryMeasure) -
      (∫ t in Ioo 0 T, ∫ y in frontier Ω, ∑ I : Fin n, ∑ i : Fin d,
        δγ (y, t) I i * uH (y, t) I * D.outwardNormal y i ∂D.boundaryMeasure) +
      (∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, ∑ i : Fin d, δγ p I i * ibvpGradResidual uH BH p I i) -
      (∫ t in Ioo 0 T, ∫ y in frontier Ω, ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
        δρ (y, t) I i j * BH (y, t) I i * D.outwardNormal y j ∂D.boundaryMeasure) +
      (∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
        δρ p I i j * ibvpHessResidual BH CH p I i j) -
      (∫ x in Ω, ∑ I : Fin n, δlam (x, 0) I * u_init x I) -
      (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_τ,
        ∑ I : Fin n, δlam (y, t) I * τ_bar (y, t) I ∂D.boundaryMeasure) +
      (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_u, ∑ I : Fin n, ∑ i : Fin d,
        δγ (y, t) I i * u_bdry (y, t) I * D.outwardNormal y i ∂D.boundaryMeasure) +
      (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_grad, ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
        δρ (y, t) I i j * B_bdry (y, t) I i * D.outwardNormal y j ∂D.boundaryMeasure)
    _ = ((∫ x in Ω, ∑ I : Fin n, δlam (x, 0) I * uH (x, 0) I) -
          (∫ x in Ω, ∑ I : Fin n, δlam (x, 0) I * u_init x I)) +
        (∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n,
          δlam p I * ibvpEvolutionResidual A_const B_const C_const f_nl A_nl uH BH CH p I) +
        ((∫ t in Ioo 0 T, ∫ y in frontier Ω, ∑ I : Fin n, δlam (y, t) I *
            ∑ k : Fin d,
              ibvpTractionFlux B_const C_const A_nl (uH (y, t)) (BH (y, t)) (CH (y, t)) I k *
                D.outwardNormal y k ∂D.boundaryMeasure) -
          (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_τ,
            ∑ I : Fin n, δlam (y, t) I * τ_bar (y, t) I ∂D.boundaryMeasure)) +
        (-(∫ t in Ioo 0 T, ∫ y in frontier Ω, ∑ I : Fin n, ∑ i : Fin d,
            δγ (y, t) I i * uH (y, t) I * D.outwardNormal y i ∂D.boundaryMeasure) +
          (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_u, ∑ I : Fin n, ∑ i : Fin d,
            δγ (y, t) I i * u_bdry (y, t) I * D.outwardNormal y i ∂D.boundaryMeasure)) +
        (∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, ∑ i : Fin d, δγ p I i * ibvpGradResidual uH BH p I i) +
        (-(∫ t in Ioo 0 T, ∫ y in frontier Ω, ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
            δρ (y, t) I i j * BH (y, t) I i * D.outwardNormal y j ∂D.boundaryMeasure) +
          (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_grad, ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
            δρ (y, t) I i j * B_bdry (y, t) I i * D.outwardNormal y j ∂D.boundaryMeasure)) +
        (∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
          δρ p I i j * ibvpHessResidual BH CH p I i j) := by ring
    _ = _ := by rw [hinit_comb, hτ_comb, hu_comb, hB_comb]; ring

/-- Stationarity predicate for the augmented IBVP dual functional $S_{ibvp}[\lambda, \gamma, \rho]$
(`Dislocations_dual.tex`, Section 5, lines 376–385): the directional derivative at $\varepsilon = 0$
vanishes for all smooth compactly supported admissible variations
$(\delta\lambda, \delta\gamma, \delta\rho)$. -/
def IsStationaryIbvpDualAction
    (A_const : Fin n → Fin n → ℝ) (B_const : Fin n → Fin n → Fin d → ℝ)
    (C_const : Fin n → Fin n → Fin d → Fin d → ℝ)
    (f_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) → Fin n → ℝ)
    (A_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) →
      Fin n → Fin d → ℝ)
    (H : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) →
      EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (UH : IbvpPrimalSpace d n → IbvpDualMultiplierSpace d n →
      EuclideanSpace ℝ (Fin d) → ℝ → IbvpPrimalSpace d n)
    (Ω Γ_τ Γ_u Γ_grad U_open : Set (EuclideanSpace ℝ (Fin d)))
    (D : MeasureTheory.GaussGreenBundle d) (J : Set ℝ) (T : ℝ)
    (u_init : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (τ_bar u_bdry : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ)
    (B_bdry : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ)
    (lam : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ)
    (γ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → Fin d → ℝ) : Prop :=
  ∀ (δlam : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ)
    (δγ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ)
    (δρ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → Fin d → ℝ),
    (∀ I : Fin n, ContDiff ℝ ∞ (fun q ↦ δlam q I)) →
    (∀ I : Fin n, HasCompactSupport (fun q ↦ δlam q I)) →
    (∀ I : Fin n, tsupport (fun q ↦ δlam q I) ⊆ U_open ×ˢ J) →
    (∀ (I : Fin n) (i : Fin d), ContDiff ℝ ∞ (fun q ↦ δγ q I i)) →
    (∀ (I : Fin n) (i : Fin d), HasCompactSupport (fun q ↦ δγ q I i)) →
    (∀ (I : Fin n) (i : Fin d), tsupport (fun q ↦ δγ q I i) ⊆ U_open ×ˢ J) →
    (∀ (I : Fin n) (i j : Fin d), ContDiff ℝ ∞ (fun q ↦ δρ q I i j)) →
    (∀ (I : Fin n) (i j : Fin d), HasCompactSupport (fun q ↦ δρ q I i j)) →
    (∀ (I : Fin n) (i j : Fin d), tsupport (fun q ↦ δρ q I i j) ⊆ U_open ×ˢ J) →
    IsIbvpAdmissibleVariation Ω Γ_τ Γ_u Γ_grad T δlam δγ δρ →
    deriv (fun ε : ℝ ↦ ibvpDualAction A_const B_const C_const f_nl A_nl H UH
      Ω Γ_τ Γ_u Γ_grad D T u_init τ_bar u_bdry B_bdry
      (fun q ↦ lam q + ε • δlam q) (fun q ↦ γ q + ε • δγ q) (fun q ↦ ρ q + ε • δρ q)) 0 = 0

@[simp, grind =] theorem isStationaryIbvpDualAction_iff
    (A_const : Fin n → Fin n → ℝ) (B_const : Fin n → Fin n → Fin d → ℝ)
    (C_const : Fin n → Fin n → Fin d → Fin d → ℝ)
    (f_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) → Fin n → ℝ)
    (A_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) →
      Fin n → Fin d → ℝ)
    (H : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) →
      EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (UH : IbvpPrimalSpace d n → IbvpDualMultiplierSpace d n →
      EuclideanSpace ℝ (Fin d) → ℝ → IbvpPrimalSpace d n)
    (Ω Γ_τ Γ_u Γ_grad U_open : Set (EuclideanSpace ℝ (Fin d)))
    (D : MeasureTheory.GaussGreenBundle d) (J : Set ℝ) (T : ℝ)
    (u_init : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (τ_bar u_bdry : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ)
    (B_bdry : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ)
    (lam : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ)
    (γ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → Fin d → ℝ) :
    IsStationaryIbvpDualAction A_const B_const C_const f_nl A_nl H UH
        Ω Γ_τ Γ_u Γ_grad U_open D J T u_init τ_bar u_bdry B_bdry lam γ ρ ↔
      ∀ (δlam : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ)
        (δγ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ)
        (δρ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → Fin d → ℝ),
        (∀ I : Fin n, ContDiff ℝ ∞ (fun q ↦ δlam q I)) →
        (∀ I : Fin n, HasCompactSupport (fun q ↦ δlam q I)) →
        (∀ I : Fin n, tsupport (fun q ↦ δlam q I) ⊆ U_open ×ˢ J) →
        (∀ (I : Fin n) (i : Fin d), ContDiff ℝ ∞ (fun q ↦ δγ q I i)) →
        (∀ (I : Fin n) (i : Fin d), HasCompactSupport (fun q ↦ δγ q I i)) →
        (∀ (I : Fin n) (i : Fin d), tsupport (fun q ↦ δγ q I i) ⊆ U_open ×ˢ J) →
        (∀ (I : Fin n) (i j : Fin d), ContDiff ℝ ∞ (fun q ↦ δρ q I i j)) →
        (∀ (I : Fin n) (i j : Fin d), HasCompactSupport (fun q ↦ δρ q I i j)) →
        (∀ (I : Fin n) (i j : Fin d), tsupport (fun q ↦ δρ q I i j) ⊆ U_open ×ˢ J) →
        IsIbvpAdmissibleVariation Ω Γ_τ Γ_u Γ_grad T δlam δγ δρ →
        deriv (fun ε : ℝ ↦ ibvpDualAction A_const B_const C_const f_nl A_nl H UH
          Ω Γ_τ Γ_u Γ_grad D T u_init τ_bar u_bdry B_bdry
          (fun q ↦ lam q + ε • δlam q) (fun q ↦ γ q + ε • δγ q)
          (fun q ↦ ρ q + ε • δρ q)) 0 = 0 := by
  rfl

end IbvpRecovery

end Papers.arxiv_2211_00079

end
