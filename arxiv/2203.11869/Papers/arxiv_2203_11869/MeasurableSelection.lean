/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Taghvaei, Bamdad Hosseini, "An
   Optimal Transport Formulation of Bayes' Law for Nonlinear Filtering Algorithms",
   arXiv:2203.11869, https://arxiv.org/abs/2203.11869. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Probability.Kernel.Basic
public import Papers.arxiv_2203_11869.Defs
public import TauCeti.Analysis.Convex.SameDerivative
public import TauCeti.MeasureTheory.OptimalTransport.Brenier

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.UniformSpace.Ascoli
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.MeasureTheory.OptimalTransport.Stability
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Borel
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment

/-!
# Measurable Selection of Conditional Brenier Potentials

This module formalizes the existence, uniqueness, continuity, and joint measurability of
mean-zero convex Brenier potentials and their gradient transport maps parameterized by a Markov
kernel (`main.tex` Section 2, lines 292–311, `arXiv:2203.11869v2`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Normalized Brenier potentials (`quadHalfCost`, `IsNormalizedConvexPotential`,
   `IsBrenierPotentialFor`)**:
   real-valued convex functions `φ : E → ℝ` that are `μ`-integrable with `∫ x, φ x ∂μ = 0` and
   whose gradient `∇ φ` pushes `μ` to `ν` as a Kantorovich optimal transport map for the half
   squared Euclidean cost `‖x - y‖ ^ 2 / 2`.
2. **Uniqueness (`eq_add_const_of_gradient_ae_eq`, `eq_of_gradient_ae_eq_of_integral_eq`,
   `IsBrenierPotentialFor.unique`)**:
   when `(volume : Measure E) ≪ μ` and `μ ≪ volume` with finite second moments,
   `IsBrenierPotentialFor` determines a unique normalized potential.
3. **Existence and stability (`exists_isBrenierPotentialFor`, `continuous_brenierPotentialMap`)**:
   for every target law `ν` in the quadratic Wasserstein space `TauCeti.WassersteinSpace 2 E`,
   there exists a unique normalized convex Brenier potential `φ_ν ∈ C(E, ℝ)`, and the selector
   `ν ↦ φ_ν` is continuous in the compact-open topology on `C(E, ℝ)`.
4. **Measurable selection (`exists_measurable_normalized_brenierPotential`)**:
   composing with any Markov kernel `κ : Kernel F E` having finite second moments yields jointly
   measurable `(x, y) ↦ fBar x y` and `(x, y) ↦ T x y = ∇_x fBar x y`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace Papers.arxiv_2203_11869

/-! ### 1. Normalized Brenier Potentials -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E]

/-- Half squared Euclidean transport cost `ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)`. -/
@[expose] def quadHalfCost (z : E × E) : ℝ≥0∞ :=
  ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)

/-- Definitional unfolding of `quadHalfCost`. -/
theorem quadHalfCost_def :
    (quadHalfCost : E × E → ℝ≥0∞) = fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) := rfl

/-- Pointwise evaluation of `quadHalfCost`. -/
@[simp, grind =]
theorem quadHalfCost_apply (z : E × E) :
    quadHalfCost z = ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) := rfl

variable [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- A real-valued convex function `φ : E → ℝ` on all of `E` that is `μ`-integrable with mean
zero (`∫ x, φ x ∂μ = 0`). -/
@[expose] def IsNormalizedConvexPotential (μ : Measure E) (φ : E → ℝ) : Prop :=
  ConvexOn ℝ Set.univ φ ∧ Integrable φ μ ∧ ∫ x, φ x ∂μ = 0

/-- Definitional unfolding of `IsNormalizedConvexPotential`. -/
theorem isNormalizedConvexPotential_def (μ : Measure E) (φ : E → ℝ) :
    IsNormalizedConvexPotential μ φ =
      (ConvexOn ℝ Set.univ φ ∧ Integrable φ μ ∧ ∫ x, φ x ∂μ = 0) := rfl

/-- Logical characterization of `IsNormalizedConvexPotential`. -/
@[simp, grind =]
theorem isNormalizedConvexPotential_iff {μ : Measure E} {φ : E → ℝ} :
    IsNormalizedConvexPotential μ φ ↔
      ConvexOn ℝ Set.univ φ ∧ Integrable φ μ ∧ ∫ x, φ x ∂μ = 0 := Iff.rfl

variable [CompleteSpace E]

/-- `φ : E → ℝ` is a normalized convex Brenier potential from `μ` to `ν` if it is a mean-zero
`μ`-integrable convex function whose gradient `∇ φ` pushes `μ` to `ν` optimally for
`quadHalfCost`. -/
@[expose] def IsBrenierPotentialFor (μ ν : Measure E) (φ : E → ℝ) : Prop :=
  IsNormalizedConvexPotential μ φ ∧
    HasLaw (∇ φ) ν μ ∧
    TauCeti.IsKantorovichOptimalTransportMap quadHalfCost μ ν (∇ φ)

/-- Definitional unfolding of `IsBrenierPotentialFor`. -/
theorem isBrenierPotentialFor_def (μ ν : Measure E) (φ : E → ℝ) :
    IsBrenierPotentialFor μ ν φ =
      (IsNormalizedConvexPotential μ φ ∧
        HasLaw (∇ φ) ν μ ∧
        TauCeti.IsKantorovichOptimalTransportMap quadHalfCost μ ν (∇ φ)) := rfl

/-- Logical characterization of `IsBrenierPotentialFor`. -/
@[simp, grind =]
theorem isBrenierPotentialFor_iff {μ ν : Measure E} {φ : E → ℝ} :
    IsBrenierPotentialFor μ ν φ ↔
      IsNormalizedConvexPotential μ φ ∧
        HasLaw (∇ φ) ν μ ∧
        TauCeti.IsKantorovichOptimalTransportMap quadHalfCost μ ν (∇ φ) := Iff.rfl

end Definitions

/-! ### 2. Uniqueness of Normalized Convex Brenier Potentials -/

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma convex_epigraph_coe_ereal {u : E → ℝ} (hu : ConvexOn ℝ Set.univ u) :
    Convex ℝ {p : E × ℝ | ((u p.1 : EReal) ≤ p.2)} := by
  convert hu.convex_epigraph using 1
  ext p
  simp [EReal.coe_le_coe_iff]

/-- A real-valued convex function on `E` is `μ`-almost everywhere differentiable whenever `μ` is
absolutely continuous with respect to Lebesgue measure. -/
theorem ae_differentiableAt_of_convexOn {μ : Measure E}
    (hμ : μ ≪ (volume : Measure E)) {φ : E → ℝ} (hconv : ConvexOn ℝ Set.univ φ) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ φ x := by
  filter_upwards [hμ (TauCeti.ae_eventually_ne_top_and_differentiableAt_toReal
    (μ := (volume : Measure E)) (convex_epigraph_coe_ereal hconv)
    (fun _ ↦ EReal.coe_ne_bot _))] with x hx
  simpa only [EReal.toReal_coe] using (hx (EReal.coe_ne_top _)).2

/-- If two convex functions `u, v : E → ℝ` have `μ`-a.e. equal gradients on a connected open
set `Ω` on which Lebesgue measure is absolutely continuous with respect to `μ`, then `u` and `v`
differ by a constant on `Ω`. -/
theorem eq_add_const_of_gradient_ae_eq {μ : Measure E} {u v : E → ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hu : ConvexOn ℝ Set.univ u)
    (hv : ConvexOn ℝ Set.univ v) (hμ : (volume : Measure E).restrict Ω ≪ μ)
    (hgrad : ∇ u =ᵐ[μ.restrict Ω] ∇ v) :
    ∃ c : ℝ, Ω.EqOn u (fun x ↦ v x + c) := by
  have h1 : (∇ fun x ↦ ((u x : EReal)).toReal) =ᵐ[μ.restrict Ω]
      ∇ fun x ↦ ((v x : EReal)).toReal := by
    simpa only [EReal.toReal_coe] using hgrad
  obtain ⟨c, hc⟩ := hΩ.exists_eq_add_of_gradient_ae_eq (ρ := (volume : Measure E))
    hΩc (convex_epigraph_coe_ereal hu) (fun _ ↦ EReal.coe_ne_bot _)
    (convex_epigraph_coe_ereal hv) (fun _ ↦ EReal.coe_ne_bot _)
    (fun _ _ ↦ EReal.coe_ne_top _) (fun _ _ ↦ EReal.coe_ne_top _) hμ h1
  refine ⟨c, fun x hx ↦ ?_⟩
  have hcx := hc hx
  dsimp only at hcx
  rw [← EReal.coe_add, EReal.coe_eq_coe_iff] at hcx
  exact hcx

/-- Two mean-zero `μ`-integrable convex functions with `μ`-a.e. equal gradients coincide
everywhere whenever `(volume : Measure E) ≪ μ`. -/
theorem eq_of_gradient_ae_eq_of_integral_eq {μ : Measure E} [IsProbabilityMeasure μ]
    (hvol : (volume : Measure E) ≪ μ) {u v : E → ℝ} (hu : ConvexOn ℝ Set.univ u)
    (hv : ConvexOn ℝ Set.univ v) (hvi : Integrable v μ)
    (hint : ∫ x, u x ∂μ = ∫ x, v x ∂μ) (hgrad : ∇ u =ᵐ[μ] ∇ v) :
    u = v := by
  obtain ⟨c, hc⟩ := eq_add_const_of_gradient_ae_eq isOpen_univ isPreconnected_univ hu hv
    (by simpa only [Measure.restrict_univ] using hvol)
    (by simpa only [Measure.restrict_univ] using hgrad)
  have huv : u = fun x ↦ v x + c := funext fun x ↦ hc (Set.mem_univ x)
  have hc0 : c = 0 := by
    have h1 : ∫ x, u x ∂μ = ∫ x, (v x + c) ∂μ := by rw [huv]
    rw [integral_add hvi (integrable_const c), integral_const, probReal_univ, one_smul] at h1
    linarith
  ext x
  simp [huv, hc0]

/-- Uniqueness of the normalized convex Brenier potential between measures of finite second
moment when `μ` is mutually absolutely continuous with respect to Lebesgue measure. -/
theorem IsBrenierPotentialFor.unique {μ ν : Measure E} [IsProbabilityMeasure μ]
    (hμ : μ ≪ (volume : Measure E)) (hvol : (volume : Measure E) ≪ μ)
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) {φ₁ φ₂ : E → ℝ}
    (h1 : IsBrenierPotentialFor μ ν φ₁) (h2 : IsBrenierPotentialFor μ ν φ₂) :
    φ₁ = φ₂ := by
  rcases h1 with ⟨⟨hu1, _, hint1⟩, hlaw1, -⟩
  rcases h2 with ⟨⟨hu2, hi2, hint2⟩, hlaw2, -⟩
  have hdiff1 : ∀ᵐ x ∂μ,
      ((φ₁ x : EReal)) ≠ ⊤ ∧ DifferentiableAt ℝ (fun x' ↦ ((φ₁ x' : EReal)).toReal) x :=
    (ae_differentiableAt_of_convexOn hμ hu1).mono fun _ hx ↦
      ⟨EReal.coe_ne_top _, by simpa only [EReal.toReal_coe] using hx⟩
  have hdiff2 : ∀ᵐ x ∂μ,
      ((φ₂ x : EReal)) ≠ ⊤ ∧ DifferentiableAt ℝ (fun x' ↦ ((φ₂ x' : EReal)).toReal) x :=
    (ae_differentiableAt_of_convexOn hμ hu2).mono fun _ hx ↦
      ⟨EReal.coe_ne_top _, by simpa only [EReal.toReal_coe] using hx⟩
  have hgrad : ∇ φ₁ =ᵐ[μ] ∇ φ₂ := by
    have h := TauCeti.gradient_ae_eq_gradient_of_hasLaw (ρ := (volume : Measure E))
      hμ2 hν2 hμ (convex_epigraph_coe_ereal hu1) (fun _ ↦ EReal.coe_ne_bot _) hdiff1
      (by simpa only [EReal.toReal_coe] using hlaw1)
      (convex_epigraph_coe_ereal hu2) (fun _ ↦ EReal.coe_ne_bot _) hdiff2
      (by simpa only [EReal.toReal_coe] using hlaw2)
    simpa only [EReal.toReal_coe] using h
  exact eq_of_gradient_ae_eq_of_integral_eq hvol hu1 hu2 hi2 (hint1.trans hint2.symm) hgrad

end Uniqueness

/-! ### 3. Existence of Normalized Real-Valued Brenier Potentials -/

section Existence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Equivalence between `MemLp id 2 μ` and `TauCeti.HasFiniteMoment 2 μ` for a probability measure
`μ`. -/
theorem memLp_id_iff_hasFiniteMoment {μ : Measure E} [IsProbabilityMeasure μ] :
    MemLp (id : E → E) 2 μ ↔ TauCeti.HasFiniteMoment 2 μ := by
  rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : E))
    measurable_edist_right.aestronglyMeasurable]
  simp only [MemLp, eLpNorm, eLpNorm', two_ne_zero, ↓reduceIte, ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofNat, edist_zero_left, eNorm_eq_nnNorm, id_eq, eNorm_eq_self,
    aestronglyMeasurable_id]
  split_ifs with h
  · rfl
  · exact absurd measurable_edist_right.aestronglyMeasurable h

private lemma transportCost_quadHalfCost_ne_top {μ ν : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) :
    TauCeti.transportCost quadHalfCost μ ν ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_
    (TauCeti.transportCost_le_lintegral (TauCeti.isCoupling_prod μ ν) quadHalfCost)
  have hμsq : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := by
    simpa using hμ2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hνsq : Integrable (fun y : E ↦ ‖y‖ ^ 2) ν := by
    simpa using hν2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have h1 : Integrable (fun z : E × E ↦ ‖z.1‖ ^ 2) (μ.prod ν) :=
    (MeasureTheory.measurePreserving_fst.integrable_comp hμsq.aestronglyMeasurable).2 hμsq
  have h2 : Integrable (fun z : E × E ↦ ‖z.2‖ ^ 2) (μ.prod ν) :=
    (MeasureTheory.measurePreserving_snd.integrable_comp hνsq.aestronglyMeasurable).2 hνsq
  have hint : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2 / 2) (μ.prod ν) := by
    refine (h1.add h2).mono' (((measurable_fst.sub measurable_snd).norm.pow_const 2).div_const 2
      |>.aestronglyMeasurable) (.of_forall fun z ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (by positivity)]
    have htri : ‖z.1 - z.2‖ ≤ ‖z.1‖ + ‖z.2‖ := norm_sub_le z.1 z.2
    nlinarith [norm_nonneg z.1, norm_nonneg z.2, norm_nonneg (z.1 - z.2),
      sq_nonneg (‖z.1‖ - ‖z.2‖)]
  have hfin := hint.hasFiniteIntegral
  rw [HasFiniteIntegral] at hfin
  convert hfin.ne using 2
  ext z
  exact (Real.eNorm_eq_ofReal (by positivity)).symm

omit [MeasurableSpace E] [BorelSpace E] in
private lemma eq_univ_of_dense_convex {D : Set E} (hd : Dense D) (hc : Convex ℝ D) :
    D = Set.univ := by
  have hspan : affineSpan ℝ D = ⊤ := by
    have hcl : IsClosed (affineSpan ℝ D : Set E) :=
      AffineSubspace.isClosed_of_finiteDimensional (affineSpan ℝ D)
    have hsub : (Set.univ : Set E) ⊆ (affineSpan ℝ D : Set E) := by
      rw [← hd.closure_eq, ← hcl.closure_eq]
      exact closure_mono (subset_affineSpan ℝ D)
    exact SetLike.ext fun x ↦ ⟨fun _ ↦ Set.mem_univ x, fun hx ↦ hsub hx⟩
  have hne : (interior D).Nonempty := hc.interior_nonempty_iff_affineSpan_eq_top.2 hspan
  have hint_univ : interior D = Set.univ := by
    rw [← hc.interior_closure_eq_interior_of_nonempty_interior hne, hd.closure_eq, interior_univ]
  exact Set.eq_univ_of_univ_subset (hint_univ ▸ interior_subset)

private lemma forall_ne_top_of_convex_epigraph_of_ae_ne_top {μ : Measure E}
    (hvol : (volume : Measure E) ≪ μ) {u : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2})
    (hae : ∀ᵐ x ∂μ, u x ≠ ⊤) :
    ∀ x : E, u x ≠ ⊤ := by
  set D : Set E := {x | u x ≠ ⊤}
  have hD_ae : ∀ᵐ x ∂(volume : Measure E), x ∈ D := hvol hae
  have hD_dense : Dense D := by
    refine dense_iff_inter_open.2 fun U hU hUne ↦ ?_
    have hUpos : (volume : Measure E) U ≠ 0 := hU.measure_ne_zero volume hUne
    have hDc : (volume : Measure E) Dᶜ = 0 := ae_iff.1 hD_ae
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : U ⊆ Dᶜ := fun x hxU hxD ↦ by
      have : x ∈ U ∩ D := ⟨hxU, hxD⟩
      rw [hemp] at this
      exact this
    exact hUpos (measure_mono_null hsub hDc)
  have hD_conv : Convex ℝ D := TauCeti.convex_setOf_ne_top hconv
  have hD_univ : D = Set.univ := eq_univ_of_dense_convex hD_dense hD_conv
  intro x
  have : x ∈ D := by rw [hD_univ]; exact Set.mem_univ x
  exact this

/-- Existence of a normalized real-valued convex Brenier potential between probability measures
with finite second moments when `μ` is mutually absolutely continuous with respect to Lebesgue
measure. -/
theorem exists_isBrenierPotentialFor {μ ν : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : μ ≪ (volume : Measure E))
    (hvol : (volume : Measure E) ≪ μ) (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) :
    ∃ φ : E → ℝ, IsBrenierPotentialFor μ ν φ := by
  have hfin := transportCost_quadHalfCost_ne_top hμ2 hν2
  obtain ⟨u, hconv, -, hbot, hdiff, hopt, -, -⟩ :=
    TauCeti.exists_isKantorovichOptimalTransportMap_gradient (ρ := (volume : Measure E)) hμ hfin
  have htop : ∀ x : E, u x ≠ ⊤ :=
    forall_ne_top_of_convex_epigraph_of_ae_ne_top hvol hconv
      (hdiff.mono fun _ hx ↦ hx.1.self_of_nhds)
  set u₀ : E → ℝ := fun x ↦ (u x).toReal
  have hu₀_conv : ConvexOn ℝ Set.univ u₀ := by
    have hdom : {x : E | u x ≠ ⊤} = Set.univ := Set.eq_univ_of_forall htop
    have hc := TauCeti.convexOn_toReal hconv hbot
    rw [hdom] at hc
    exact hc
  have hu₀_cont : Continuous u₀ := continuousOn_univ.1 (hu₀_conv.continuousOn isOpen_univ)
  have hT_memLp : MemLp (∇ u₀) 2 μ := by
    have hlaw : Measure.map (∇ u₀) μ = ν := hopt.toHasLaw.map_eq
    have hν2' : MemLp id 2 (Measure.map (∇ u₀) μ) := hlaw ▸ hν2
    exact (memLp_map_measure_iff hν2'.aestronglyMeasurable
      (TauCeti.measurable_gradient u₀).aemeasurable).1 hν2'
  have hinner_int : Integrable (fun x : E ↦ ⟪∇ u₀ x, x⟫) μ := by
    have hTsq : Integrable (fun x : E ↦ ‖∇ u₀ x‖ ^ 2) μ := by
      simpa using hT_memLp.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have hXsq : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := by
      simpa using hμ2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    refine ((hTsq.add hXsq).div_const 2).mono'
      ((TauCeti.measurable_gradient u₀).aestronglyMeasurable.inner aestronglyMeasurable_id)
      (.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs]
    have hcs : |⟪∇ u₀ x, x⟫| ≤ ‖∇ u₀ x‖ * ‖x‖ := abs_real_inner_le_norm (∇ u₀ x) x
    nlinarith [norm_nonneg (∇ u₀ x), norm_nonneg x, sq_nonneg (‖∇ u₀ x‖ - ‖x‖)]
  have hu₀_int : Integrable u₀ μ := by
    obtain ⟨x₀, hx₀⟩ := hdiff.exists
    have hlow : ∀ x : E, u₀ x₀ + ⟪∇ u₀ x₀, x - x₀⟫ ≤ u₀ x := fun x ↦ by
      have hsub := hu₀_conv.inner_gradient_sub_le hx₀.2 x
      linarith
    have hhigh : ∀ᵐ x ∂μ, u₀ x ≤ u₀ 0 + ⟪∇ u₀ x, x⟫ := by
      filter_upwards [hdiff] with x hx
      have hsub := hu₀_conv.inner_gradient_sub_le hx.2 0
      simp only [zero_sub, inner_neg_right] at hsub
      linarith
    have hlow_int : Integrable (fun x : E ↦ u₀ x₀ + ⟪∇ u₀ x₀, x - x₀⟫) μ :=
      (integrable_const _).add
        (((hμ2.integrable one_le_two).sub (integrable_const _)).const_inner _)
    have hhigh_int : Integrable (fun x : E ↦ u₀ 0 + ⟪∇ u₀ x, x⟫) μ :=
      (integrable_const _).add hinner_int
    refine integrable_of_le_of_le hu₀_cont.aestronglyMeasurable
      (.of_forall hlow) hhigh hlow_int hhigh_int
  set φ : E → ℝ := fun x ↦ u₀ x - ∫ z, u₀ z ∂μ
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hc := hu₀_conv.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [φ, smul_eq_mul] at hc ⊢
    calc u₀ (a • x + b • y) - ∫ z, u₀ z ∂μ
        ≤ a * u₀ x + b * u₀ y - (a + b) * ∫ z, u₀ z ∂μ := by
          rw [hab, one_mul]
          linarith
      _ = a * (u₀ x - ∫ z, u₀ z ∂μ) + b * (u₀ y - ∫ z, u₀ z ∂μ) := by ring
  have hφ_int : Integrable φ μ := hu₀_int.sub (integrable_const _)
  have hφ_mean : ∫ x, φ x ∂μ = 0 := by
    simp only [φ]
    rw [integral_sub hu₀_int (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_self]
  have hgrad_eq : ∇ φ = ∇ u₀ := by
    ext x
    change ∇ (u₀ - fun _ ↦ ∫ z, u₀ z ∂μ) x = ∇ u₀ x
    have hconst : (fun _ : E ↦ ∫ z, u₀ z ∂μ) = Function.const E (∫ z, u₀ z ∂μ) := rfl
    by_cases hx : DifferentiableAt ℝ u₀ x
    · rw [TauCeti.gradient_sub hx (differentiableAt_const _), hconst, gradient_const, sub_zero]
    · have hnx : ¬ DifferentiableAt ℝ (u₀ - fun _ ↦ ∫ z, u₀ z ∂μ) x := fun h ↦
        hx (by simpa [hconst] using h.add (differentiableAt_const (∫ z, u₀ z ∂μ)))
      simp [gradient, fderiv_zero_of_not_differentiableAt hx,
        fderiv_zero_of_not_differentiableAt hnx]
  refine ⟨φ, ⟨hφ_conv, hφ_int, hφ_mean⟩, ?_, ?_⟩
  · rw [hgrad_eq]
    exact hopt.toHasLaw
  · rw [hgrad_eq]
    exact hopt

end Existence

/-! ### 4. Stability and Continuity of the Normalized Potential Selector -/

section Continuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Canonical selector assigning to each target law `ν` in `TauCeti.WassersteinSpace 2 E` its
unique mean-zero continuous convex Brenier potential in `C(E, ℝ)`. -/
def brenierPotentialMap {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : μ ≪ (volume : Measure E)) (hvol : (volume : Measure E) ≪ μ)
    (hμ2 : MemLp id 2 μ) (ν : TauCeti.WassersteinSpace 2 E) : C(E, ℝ) :=
  have : IsProbabilityMeasure (ν : Measure E) := ν.toProbabilityMeasure.prop
  have hν2 : MemLp id 2 (ν : Measure E) := memLp_id_iff_hasFiniteMoment.2 ν.hasFiniteMoment
  have hex := exists_isBrenierPotentialFor hμ hvol hμ2 hν2
  ⟨Classical.choose hex,
    continuousOn_univ.1 ((Classical.choose_spec hex).1.1.continuousOn isOpen_univ)⟩

/-- `brenierPotentialMap` satisfies `IsBrenierPotentialFor μ ν`. -/
theorem isBrenierPotentialFor_brenierPotentialMap {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : μ ≪ (volume : Measure E)) (hvol : (volume : Measure E) ≪ μ)
    (hμ2 : MemLp id 2 μ) (ν : TauCeti.WassersteinSpace 2 E) :
    IsBrenierPotentialFor μ (ν : Measure E) (brenierPotentialMap hμ hvol hμ2 ν) := by
  have : IsProbabilityMeasure (ν : Measure E) := ν.toProbabilityMeasure.prop
  have hν2 : MemLp id 2 (ν : Measure E) := memLp_id_iff_hasFiniteMoment.2 ν.hasFiniteMoment
  exact Classical.choose_spec (exists_isBrenierPotentialFor hμ hvol hμ2 hν2)

/-- Any normalized convex Brenier potential coincides with `brenierPotentialMap`. -/
theorem brenierPotentialMap_eq_of_isBrenierPotentialFor {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : μ ≪ (volume : Measure E)) (hvol : (volume : Measure E) ≪ μ)
    (hμ2 : MemLp id 2 μ) (ν : TauCeti.WassersteinSpace 2 E) {φ : C(E, ℝ)}
    (hφ : IsBrenierPotentialFor μ (ν : Measure E) φ) :
    brenierPotentialMap hμ hvol hμ2 ν = φ := by
  have : IsProbabilityMeasure (ν : Measure E) := ν.toProbabilityMeasure.prop
  have hν2 : MemLp id 2 (ν : Measure E) := memLp_id_iff_hasFiniteMoment.2 ν.hasFiniteMoment
  ext x
  exact congrFun
    ((isBrenierPotentialFor_brenierPotentialMap hμ hvol hμ2 ν).unique hμ hvol hμ2 hν2 hφ) x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma lipschitzOnWith_closedBall_of_convexOn {φ : E → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) {R M : ℝ} (hM0 : 0 ≤ M)
    (hbound : ∀ z ∈ Metric.closedBall (0 : E) (R + 1), |φ z| ≤ M) :
    LipschitzOnWith (⟨2 * M, by positivity⟩ : ℝ≥0) φ (Metric.closedBall (0 : E) R) := by
  let K : ℝ≥0 := ⟨2 * M, by positivity⟩
  change LipschitzOnWith K φ (Metric.closedBall (0 : E) R)
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.dist_eq, dist_eq_norm]
  suffices hhalf : ∀ u ∈ Metric.closedBall (0 : E) R, ∀ v ∈ Metric.closedBall (0 : E) R,
      φ v - φ u ≤ (K : ℝ) * ‖u - v‖ by
    rw [abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · rw [norm_sub_rev]
      exact hhalf y hy x hx
    · exact hhalf x hx y hy
  intro u hu v hv
  rcases eq_or_ne v u with rfl | hvu
  · simp
  set d : ℝ := ‖v - u‖
  have hd : 0 < d := norm_sub_pos_iff.2 hvu
  set t : ℝ := d / (1 + d)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  set w : E := v + d⁻¹ • (v - u)
  have hw : w ∈ Metric.closedBall (0 : E) (R + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right] at hv ⊢
    calc ‖w‖ ≤ ‖v‖ + ‖d⁻¹ • (v - u)‖ := norm_add_le _ _
      _ = ‖v‖ + d⁻¹ * d := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd.le)]
      _ = ‖v‖ + 1 := by rw [inv_mul_cancel₀ hd.ne']
      _ ≤ R + 1 := by linarith
  have hv_comb : v = (1 - t) • u + t • w := by
    have hcancel : t * d⁻¹ = 1 - t := by
      simp only [t]
      field_simp
      ring
    simp only [w, smul_add, smul_smul, hcancel]
    module
  have hconv_v :=
    hconv.2 (Set.mem_univ u) (Set.mem_univ w) (sub_nonneg.2 ht1) ht0 (sub_add_cancel 1 t)
  rw [← hv_comb] at hconv_v
  simp only [smul_eq_mul] at hconv_v
  have hφw : φ w ≤ M := (abs_le.1 (hbound w hw)).2
  have hφu : -M ≤ φ u :=
    (abs_le.1 (hbound u (Metric.closedBall_subset_closedBall (by linarith) hu))).1
  have hdiff_le : φ v - φ u ≤ t * (2 * M) := by nlinarith
  have ht_le_d : t ≤ d := div_le_self hd.le (by linarith)
  calc φ v - φ u ≤ t * (2 * M) := hdiff_le
    _ ≤ d * (2 * M) := mul_le_mul_of_nonneg_right ht_le_d (by positivity)
    _ = (K : ℝ) * ‖u - v‖ := by
      rw [norm_sub_rev]
      have hK : (K : ℝ) = 2 * M := rfl
      rw [hK]
      ring

omit [MeasurableSpace E] [BorelSpace E] in
private lemma tendsto_gradient_of_tendsto_of_convexOn {φs : ℕ → E → ℝ} {ψ : E → ℝ} {x : E}
    (hφ_conv : ∀ n, ConvexOn ℝ Set.univ (φs n))
    (hpt : ∀ z, Tendsto (fun n ↦ φs n z) atTop (𝓝 (ψ z)))
    (hφ_diff : ∀ n, DifferentiableAt ℝ (φs n) x) (hψ_diff : DifferentiableAt ℝ ψ x) :
    Tendsto (fun n ↦ ∇ (φs n) x) atTop (𝓝 (∇ ψ x)) := by
  let b := stdOrthonormalBasis ℝ E
  have hupper : ∀ w : E, ∀ c : ℝ, ⟪∇ ψ x, w⟫ < c →
      ∀ᶠ n in atTop, ⟪∇ (φs n) x, w⟫ < c := by
    intro w c hc
    have hderiv : Tendsto (fun t : ℝ ↦ (ψ (x + t • w) - ψ x) / t) (𝓝[>] 0) (𝓝 ⟪∇ ψ x, w⟫) := by
      have hg : HasDerivAt (fun t : ℝ ↦ ψ (x + t • w)) ⟪∇ ψ x, w⟫ 0 := by
        have hline : HasDerivAt (fun t : ℝ ↦ x + t • w) w 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
        have hψ0 : HasFDerivAt ψ ((InnerProductSpace.toDual ℝ E) (∇ ψ x)) (x + (0 : ℝ) • w) := by
          simpa using hψ_diff.hasGradientAt.hasFDerivAt
        have hcomp := (hψ0.comp (0 : ℝ) hline.hasFDerivAt).hasDerivAt
        simpa only [Function.comp_def, zero_smul, add_zero, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.toSpanSingleton_apply, one_smul,
          InnerProductSpace.toDual_apply_apply] using hcomp
      have hslope0 := hg.tendsto_slope_zero
      simp only [smul_eq_mul, zero_smul, zero_add, add_zero, div_eq_inv_mul] at hslope0 ⊢
      exact hslope0.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (Set.mem_Ioi.1 ht))
    have hev_t : ∀ᶠ t : ℝ in 𝓝[>] 0, (ψ (x + t • w) - ψ x) / t < c :=
      hderiv.eventually (gt_mem_nhds hc)
    obtain ⟨t, ht_lt, ht_pos⟩ := (hev_t.and self_mem_nhdsWithin).exists
    have ht_tend : Tendsto (fun n ↦ (φs n (x + t • w) - φs n x) / t) atTop
        (𝓝 ((ψ (x + t • w) - ψ x) / t)) :=
      ((hpt (x + t • w)).sub (hpt x)).div_const t
    filter_upwards [ht_tend.eventually (gt_mem_nhds ht_lt)] with n hn
    have hsub := (hφ_conv n).inner_gradient_sub_le (hφ_diff n) (x + t • w)
    simp only [add_sub_cancel_left, inner_smul_right] at hsub
    have hle_n : ⟪∇ (φs n) x, w⟫ ≤ (φs n (x + t • w) - φs n x) / t := by
      rw [le_div_iff₀ (Set.mem_Ioi.1 ht_pos)]
      linarith
    exact hle_n.trans_lt hn
  have hcoord : ∀ i, Tendsto (fun n ↦ ⟪∇ (φs n) x, b i⟫) atTop (𝓝 ⟪∇ ψ x, b i⟫) := by
    intro i
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun c hc ↦ hupper (b i) c hc⟩
    have ha' : ⟪∇ ψ x, -b i⟫ < -a := by
      rw [inner_neg_right]
      linarith
    filter_upwards [hupper (-b i) (-a) ha'] with n hn
    rw [inner_neg_right] at hn
    linarith
  have hbound_norm : ∀ n, ‖∇ (φs n) x - ∇ ψ x‖ ≤ ∑ i, ‖⟪∇ (φs n) x, b i⟫ - ⟪∇ ψ x, b i⟫‖ :=
    fun n ↦ by
      have hdecomp : ∇ (φs n) x - ∇ ψ x = ∑ i, (⟪∇ (φs n) x, b i⟫ - ⟪∇ ψ x, b i⟫) • b i := by
        simpa only [OrthonormalBasis.repr_apply_apply, real_inner_comm (b _), inner_sub_right]
          using (b.sum_repr (∇ (φs n) x - ∇ ψ x)).symm
      rw [hdecomp]
      calc ‖∑ i, (⟪∇ (φs n) x, b i⟫ - ⟪∇ ψ x, b i⟫) • b i‖
          ≤ ∑ i, ‖(⟪∇ (φs n) x, b i⟫ - ⟪∇ ψ x, b i⟫) • b i‖ := norm_sum_le _ _
        _ = ∑ i, ‖⟪∇ (φs n) x, b i⟫ - ⟪∇ ψ x, b i⟫‖ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, b.norm_eq_one, mul_one]
  have hsum_tend : ∀ s : Finset (Fin (Module.finrank ℝ E)),
      Tendsto (fun n ↦ ∑ i ∈ s, ‖⟪∇ (φs n) x, b i⟫ - ⟪∇ ψ x, b i⟫‖) atTop (𝓝 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have ha0 : Tendsto (fun n ↦ ‖⟪∇ (φs n) x, b a⟫ - ⟪∇ ψ x, b a⟫‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.1 (hcoord a)
      simpa using ha0.add ih
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound_norm (hsum_tend Finset.univ)

/-- Global quadratic lower bound on a normalized convex Brenier potential `φ` in terms of the
second moments of `μ` and `ν`. -/
theorem lower_bound_of_isBrenierPotentialFor {μ ν : Measure E} [IsProbabilityMeasure μ]
    (hμ : μ ≪ (volume : Measure E)) (hμ2 : MemLp id 2 μ)
    (hν2 : MemLp id 2 ν) {φ : E → ℝ} (hφ : IsBrenierPotentialFor μ ν φ) {M₂ : ℝ}
    (hM₂ : ∫ y, ‖y‖ ^ 2 ∂ν ≤ M₂) (z : E) :
    -(M₂ / 2 + (∫ x, ‖x‖ ^ 2 ∂μ) + ‖z‖ ^ 2) ≤ φ z := by
  rcases hφ with ⟨⟨hconv, hφ_int, hφ_mean⟩, hlaw, -⟩
  have hνsq : Integrable (fun y : E ↦ ‖y‖ ^ 2) ν := by
    simpa using hν2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hmap_sq : Integrable (fun y : E ↦ ‖y‖ ^ 2) (Measure.map (∇ φ) μ) := hlaw.map_eq.symm ▸ hνsq
  have hTsq : Integrable (fun x : E ↦ ‖∇ φ x‖ ^ 2) μ := by
    simpa only [Function.comp_def] using
      (integrable_map_measure hmap_sq.aestronglyMeasurable hlaw.aemeasurable).1 hmap_sq
  have hTsq_int : ∫ x, ‖∇ φ x‖ ^ 2 ∂μ = ∫ y, ‖y‖ ^ 2 ∂ν := by
    rw [← hlaw.map_eq, integral_map hlaw.aemeasurable hmap_sq.aestronglyMeasurable]
  have hXsq : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := by
    simpa using hμ2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  let rhs : E → ℝ := fun x ↦ φ z + ‖∇ φ x‖ ^ 2 / 2 + ‖x‖ ^ 2 + ‖z‖ ^ 2
  have hrhs_int : Integrable rhs μ :=
    (((integrable_const (φ z)).add (hTsq.div_const 2)).add hXsq).add (integrable_const _)
  have hle : φ ≤ᵐ[μ] rhs := by
    filter_upwards [ae_differentiableAt_of_convexOn hμ hconv] with x hx
    have hsub := hconv.inner_gradient_sub_le hx z
    have hcs : ⟪∇ φ x, x - z⟫ ≤ ‖∇ φ x‖ * ‖x - z‖ := real_inner_le_norm _ _
    have htri : ‖x - z‖ ≤ ‖x‖ + ‖z‖ := norm_sub_le x z
    have hneg : ⟪∇ φ x, z - x⟫ = -⟪∇ φ x, x - z⟫ := by rw [← inner_neg_right, neg_sub]
    dsimp only [rhs]
    nlinarith [norm_nonneg (∇ φ x), norm_nonneg x, norm_nonneg z, norm_nonneg (x - z),
      sq_nonneg (‖∇ φ x‖ - ‖x - z‖), sq_nonneg (‖x‖ - ‖z‖)]
  have hint_le := integral_mono_ae hφ_int hrhs_int hle
  rw [hφ_mean] at hint_le
  have hrhs_val :
      ∫ x, rhs x ∂μ = φ z + (∫ x, ‖∇ φ x‖ ^ 2 ∂μ) / 2 + (∫ x, ‖x‖ ^ 2 ∂μ) + ‖z‖ ^ 2 := by
    dsimp only [rhs]
    rw [integral_add (f := fun x ↦ φ z + ‖∇ φ x‖ ^ 2 / 2 + ‖x‖ ^ 2) (g := fun _ ↦ ‖z‖ ^ 2)
        (((integrable_const _).add (hTsq.div_const 2)).add hXsq) (integrable_const _),
      integral_add (f := fun x ↦ φ z + ‖∇ φ x‖ ^ 2 / 2) (g := fun x ↦ ‖x‖ ^ 2)
        ((integrable_const _).add (hTsq.div_const 2)) hXsq,
      integral_add (f := fun _ ↦ φ z) (g := fun x ↦ ‖∇ φ x‖ ^ 2 / 2)
        (integrable_const _) (hTsq.div_const 2),
      integral_div, integral_const, integral_const, probReal_univ, one_smul, one_smul]
  rw [hrhs_val, hTsq_int] at hint_le
  linarith

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma tendsto_measure_zero_of_absolutelyContinuous {μ ν : Measure E} [IsFiniteMeasure ν]
    (hνμ : ν ≪ μ) {B : ℕ → Set E} (hB : ∀ k, MeasurableSet (B k))
    (hμ0 : Tendsto (fun k ↦ μ (B k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ν (B k)) atTop (𝓝 0) := by
  by_contra hnot
  rw [ENNReal.tendsto_nhds_zero] at hnot
  push Not at hnot
  obtain ⟨ε, hε0, hfreq⟩ := hnot
  obtain ⟨ks, hks_mono, hks_ge⟩ := extraction_of_frequently_atTop hfreq
  have hμ0' : Tendsto (fun j ↦ μ (B (ks j))) atTop (𝓝 0) := hμ0.comp hks_mono.tendsto_atTop
  have hex_ms : ∀ j : ℕ, ∃ m : ℕ, μ (B (ks m)) ≤ (1 / 2 : ℝ≥0∞) ^ j := fun j ↦
    (ENNReal.tendsto_nhds_zero.1 hμ0' ((1 / 2 : ℝ≥0∞) ^ j) (ENNReal.pow_pos (by norm_num) j)).exists
  have hstep : ∀ j prev : ℕ, ∃ m > prev, μ (B (ks m)) ≤ (1 / 2 : ℝ≥0∞) ^ (j + 1) := by
    intro j prev
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 hμ0'
      ((1 / 2 : ℝ≥0∞) ^ (j + 1)) (ENNReal.pow_pos (by norm_num) (j + 1)))
    exact ⟨max N (prev + 1), Nat.lt_of_lt_of_le (Nat.lt_succ_self prev) (le_max_right _ _),
      hN _ (le_max_left _ _)⟩
  let ms : ℕ → ℕ := Nat.rec (Classical.choose (hex_ms 0))
    fun j prev ↦ Classical.choose (hstep j prev)
  have hms_mono : StrictMono ms := strictMono_nat_of_lt_succ fun j ↦
    (Classical.choose_spec (hstep j (ms j))).1
  have hms_le : ∀ j, μ (B (ks (ms j))) ≤ (1 / 2 : ℝ≥0∞) ^ j := by
    intro j; cases j with
    | zero => exact Classical.choose_spec (hex_ms 0)
    | succ j => exact (Classical.choose_spec (hstep j (ms j))).2
  let C : ℕ → Set E := fun j ↦ B (ks (ms j))
  have htsum : ∑' j, μ (C j) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hms_le)
    rw [ENNReal.tsum_geometric]; norm_num
  have hν_lim : ν (limsup C atTop) = 0 := hνμ (measure_limsup_atTop_eq_zero htsum)
  let U : ℕ → Set E := fun N ↦ ⋃ n ≥ N, C n
  have hU_tend : Tendsto (fun N ↦ ν (U N)) atTop (𝓝 (ν (⋂ N, U N))) :=
    tendsto_measure_iInter_atTop (fun N ↦ (MeasurableSet.biUnion (Set.to_countable _)
      fun n _ ↦ (hB _)).nullMeasurableSet)
      (fun _ _ hab _ hy ↦ by
        obtain ⟨n, hn, hyn⟩ := Set.mem_iUnion₂.1 hy
        exact Set.mem_iUnion₂.2 ⟨n, hab.trans hn, hyn⟩) ⟨0, measure_ne_top ν _⟩
  have h_eq_lim : (⋂ N, U N) = limsup C atTop := (limsup_eq_iInf_iSup_of_nat).symm
  rw [h_eq_lim, hν_lim] at hU_tend
  exact (lt_of_lt_of_le hε0 (ge_of_tendsto' hU_tend fun N ↦
    (hks_ge (ms N)).le.trans (measure_mono fun _ hy ↦ Set.mem_iUnion₂.2 ⟨N, le_rfl, hy⟩))).false

private lemma uniform_bound_ball_of_isBrenierPotentialFor {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : μ ≪ (volume : Measure E)) (hvol : (volume : Measure E) ≪ μ) (hμ2 : MemLp id 2 μ)
    {νs : ℕ → Measure E} (hν2 : ∀ n, MemLp id 2 (νs n))
    {φs : ℕ → C(E, ℝ)} (hφ : ∀ n, IsBrenierPotentialFor μ (νs n) (φs n)) {M₂ : ℝ}
    (hM₂0 : 0 ≤ M₂) (hM₂ : ∀ n, ∫ y, ‖y‖ ^ 2 ∂(νs n) ≤ M₂) {R : ℝ} (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ z ∈ Metric.closedBall (0 : E) R, |φs n z| ≤ M := by
  let M_X : ℝ := ∫ x, ‖x‖ ^ 2 ∂μ
  have hMX0 : 0 ≤ M_X := integral_nonneg fun _ ↦ sq_nonneg _
  let L : ℝ := M₂ / 2 + M_X + R ^ 2
  have hL0 : 0 ≤ L := by positivity
  have hlow : ∀ n, ∀ z ∈ Metric.closedBall (0 : E) R, -L ≤ φs n z := by
    intro n z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have h1 := lower_bound_of_isBrenierPotentialFor hμ hμ2 (hν2 n) (hφ n) (hM₂ n) z
    have hsq : ‖z‖ ^ 2 ≤ R ^ 2 := sq_le_sq.2 (by rwa [abs_of_nonneg (norm_nonneg z),
      abs_of_nonneg hR])
    dsimp only [L, M_X]; linarith
  by_contra hnot
  push Not at hnot
  have hex_k : ∀ k : ℕ, ∃ n : ℕ, ∃ z ∈ Metric.closedBall (0 : E) R,
      2 * ((k : ℝ) + L + 1) < φs n z := by
    intro k
    obtain ⟨n, z, hz, hgt⟩ := hnot (2 * ((k : ℝ) + L + 1)) (by positivity)
    refine ⟨n, z, hz, ?_⟩
    by_cases hnonneg : 0 ≤ φs n z
    · rwa [abs_of_nonneg hnonneg] at hgt
    · push Not at hnonneg; rw [abs_of_neg hnonneg] at hgt
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith [hlow n z hz]
  choose ns zs hzs_mem hzs_gt using hex_k
  let B : Set E := Metric.ball (0 : E) (2 * R + 2)
  let A : ℕ → Set E := fun k ↦ B ∩ {x : E | φs (ns k) (zs k) / 2 ≤ φs (ns k) x}
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦
    Metric.isOpen_ball.measurableSet.inter
      (isClosed_le continuous_const (φs (ns k)).continuous).measurableSet
  have hcov : ∀ k, Metric.ball (0 : E) 1 ⊆
      A k ∪ (fun x ↦ (2 : ℝ) • zs k - x) ⁻¹' A k := by
    intro k x hx1
    rw [Metric.mem_ball, dist_zero_right] at hx1
    have hzk := hzs_mem k
    rw [Metric.mem_closedBall, dist_zero_right] at hzk
    by_cases hge : φs (ns k) (zs k) / 2 ≤ φs (ns k) x
    · exact Or.inl ⟨by rw [Metric.mem_ball, dist_zero_right]; linarith, hge⟩
    · push Not at hge
      refine Or.inr ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right]
        calc ‖(2 : ℝ) • zs k - x‖ ≤ ‖(2 : ℝ) • zs k‖ + ‖x‖ := norm_sub_le _ _
          _ = 2 * ‖zs k‖ + ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          _ < 2 * R + 2 := by linarith
      · have hmid : zs k = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • ((2 : ℝ) • zs k - x) := by module
        have hc := (hφ (ns k)).1.1.2 (Set.mem_univ x) (Set.mem_univ ((2 : ℝ) • zs k - x))
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        rw [← hmid] at hc; simp only [smul_eq_mul] at hc
        have hMk_pos : 0 < φs (ns k) (zs k) := by
          have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith [hzs_gt k]
        change φs (ns k) (zs k) / 2 ≤ φs (ns k) ((2 : ℝ) • zs k - x)
        linarith
  have hvol_pos : ∀ k, volume (Metric.ball (0 : E) 1) ≤ 2 * volume (A k) := by
    intro k
    have hmp : MeasurePreserving (fun x : E ↦ (2 : ℝ) • zs k - x) volume volume := by
      have heq : (fun x : E ↦ (2 : ℝ) • zs k - x) =
          (fun x : E ↦ x + (2 : ℝ) • zs k) ∘ Neg.neg := by ext x; simp [sub_eq_add_neg, add_comm]
      rw [heq]
      exact (measurePreserving_add_right volume ((2 : ℝ) • zs k)).comp
        (Measure.measurePreserving_neg volume)
    calc volume (Metric.ball (0 : E) 1)
        ≤ volume (A k ∪ (fun x ↦ (2 : ℝ) • zs k - x) ⁻¹' A k) := measure_mono (hcov k)
      _ ≤ volume (A k) + volume ((fun x ↦ (2 : ℝ) • zs k - x) ⁻¹' A k) := measure_union_le _ _
      _ = 2 * volume (A k) := by
        rw [hmp.measure_preimage (hA_meas k).nullMeasurableSet, ← two_mul]
  let L₀ : E → ℝ := fun x ↦ M₂ / 2 + M_X + ‖x‖ ^ 2
  have hXsq : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := by
    simpa using hμ2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hL₀_int : Integrable L₀ μ := (integrable_const _).add hXsq
  let C₀ : ℝ := ∫ x, L₀ x ∂μ
  have hC₀0 : 0 ≤ C₀ := integral_nonneg fun x ↦ by dsimp only [L₀]; positivity
  have hμA_le : ∀ k, (μ (A k)).toReal ≤ 2 * C₀ / φs (ns k) (zs k) := by
    intro k
    have hMk_pos : 0 < φs (ns k) (zs k) := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith [hzs_gt k]
    have hnonneg : ∀ x, 0 ≤ φs (ns k) x + L₀ x := fun x ↦ by
      have := lower_bound_of_isBrenierPotentialFor hμ hμ2 (hν2 (ns k)) (hφ (ns k)) (hM₂ (ns k)) x
      dsimp only [L₀, M_X]; linarith
    have hsum_int : Integrable (fun x ↦ φs (ns k) x + L₀ x) μ := (hφ (ns k)).1.2.1.add hL₀_int
    have hsum_val : ∫ x, (φs (ns k) x + L₀ x) ∂μ = C₀ := by
      rw [integral_add (hφ (ns k)).1.2.1 hL₀_int, (hφ (ns k)).1.2.2, zero_add]
    have hlow_A : (φs (ns k) (zs k) / 2) * (μ (A k)).toReal ≤
        ∫ x in A k, (φs (ns k) x + L₀ x) ∂μ := by
      have hconst := setIntegral_const (c := φs (ns k) (zs k) / 2) (μ := μ) (s := A k)
      simp only [smul_eq_mul, Measure.real] at hconst
      rw [mul_comm, ← hconst]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
        hsum_int.integrableOn (hA_meas k) fun x hx ↦ ?_
      have hx2 : φs (ns k) (zs k) / 2 ≤ φs (ns k) x := hx.2
      have hL₀0 : 0 ≤ L₀ x := by dsimp only [L₀]; positivity
      linarith
    rw [le_div_iff₀ hMk_pos]
    linarith [hsum_val ▸ setIntegral_le_integral (s := A k) hsum_int (.of_forall hnonneg)]
  have hμA_tend : Tendsto (fun k ↦ μ (A k)) atTop (𝓝 0) := by
    have hreal_tend : Tendsto (fun k ↦ (μ (A k)).toReal) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) hμA_le ?_
      have hgrow : Tendsto (fun k : ℕ ↦ φs (ns k) (zs k)) atTop atTop :=
        tendsto_atTop_mono (fun k ↦ (hzs_gt k).le)
          (((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add
            tendsto_const_nhds).const_mul_atTop zero_lt_two)
      exact tendsto_const_nhds.div_atTop hgrow
    rw [← ENNReal.toReal_zero] at hreal_tend
    exact (ENNReal.tendsto_toReal_iff (fun k ↦ measure_ne_top μ (A k)) ENNReal.zero_ne_top).1
      hreal_tend
  have hvolA_tend : Tendsto (fun k ↦ volume (A k)) atTop (𝓝 0) := by
    have : IsFiniteMeasure ((volume : Measure E).restrict B) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact Metric.isBounded_ball.measure_lt_top⟩
    have h := tendsto_measure_zero_of_absolutelyContinuous
      ((Measure.restrict_le_self (s := B)).absolutelyContinuous.trans hvol) hA_meas hμA_tend
    have hsub : ∀ k, A k ∩ B = A k := fun k ↦ Set.inter_eq_left.2 fun _ hx ↦ hx.1
    simpa only [Measure.restrict_apply' (s := B) Metric.isOpen_ball.measurableSet, hsub] using h
  have hlim_ge : volume (Metric.ball (0 : E) 1) ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul hvolA_tend (Or.inr ENNReal.ofNat_ne_top)) hvol_pos
  exact (lt_of_lt_of_le (Metric.measure_ball_pos volume 0 zero_lt_one) hlim_ge).false

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma tendsto_setIntegral_compl_ball_zero {μ : Measure E}
    {g : E → ℝ} (hg : Integrable g μ) :
    Tendsto (fun R : ℕ ↦ ∫ x in (Metric.closedBall (0 : E) (R : ℝ))ᶜ, g x ∂μ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R : ℕ ↦
      ∫ x, (Metric.closedBall (0 : E) (R : ℝ))ᶜ.indicator g x ∂μ) atTop (𝓝 0) := by
    have hdom := tendsto_integral_filter_of_dominated_convergence (μ := μ)
      (F := fun (R : ℕ) ↦ (Metric.closedBall (0 : E) (R : ℝ))ᶜ.indicator g)
      (f := fun _ ↦ 0) (bound := fun x ↦ ‖g x‖)
      (Eventually.of_forall fun _ ↦ hg.aestronglyMeasurable.indicator
        Metric.isClosed_closedBall.isOpen_compl.measurableSet)
      (Eventually.of_forall fun R ↦ .of_forall fun x ↦ by
        by_cases hx : x ∈ (Metric.closedBall (0 : E) (R : ℝ))ᶜ <;> simp [hx])
      hg.norm (.of_forall fun x ↦ by
        obtain ⟨R₀, hR₀⟩ := exists_nat_gt ‖x‖
        refine tendsto_nhds_of_eventually_eq (eventually_atTop.2 ⟨R₀, fun R hR ↦ ?_⟩)
        have hmem : x ∈ Metric.closedBall (0 : E) (R : ℝ) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact hR₀.le.trans (Nat.cast_le.2 hR)
        simp [hmem])
    simpa only [integral_zero] using hdom
  simpa only [integral_indicator Metric.isClosed_closedBall.isOpen_compl.measurableSet] using h1

/-- Continuity of the canonical normalized Brenier potential selector
`brenierPotentialMap : TauCeti.WassersteinSpace 2 E → C(E, ℝ)` in the compact-open topology. -/
theorem continuous_brenierPotentialMap {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : μ ≪ (volume : Measure E)) (hvol : (volume : Measure E) ≪ μ)
    (hμ2 : MemLp id 2 μ) :
    Continuous (brenierPotentialMap hμ hvol hμ2) := by
  let Φ := brenierPotentialMap hμ hvol hμ2
  refine continuous_iff_seqContinuous.2 fun νs ν hνs ↦ tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  let μs : ℕ → TauCeti.WassersteinSpace 2 E := fun n ↦ νs (ns n)
  have hμs : Tendsto μs atTop (𝓝 ν) := hνs.comp hns
  have hprob : ∀ n, IsProbabilityMeasure ((μs n : ProbabilityMeasure E) : Measure E) :=
    fun n ↦ (μs n : ProbabilityMeasure E).prop
  have hν_prob : IsProbabilityMeasure ((ν : ProbabilityMeasure E) : Measure E) :=
    (ν : ProbabilityMeasure E).prop
  have hμs2 : ∀ n, MemLp id 2 ((μs n : ProbabilityMeasure E) : Measure E) :=
    fun n ↦ have := hprob n; memLp_id_iff_hasFiniteMoment.2 (μs n).hasFiniteMoment
  have hν2 : MemLp id 2 ((ν : ProbabilityMeasure E) : Measure E) :=
    memLp_id_iff_hasFiniteMoment.2 ν.hasFiniteMoment
  let φ : ℕ → C(E, ℝ) := fun n ↦ Φ (μs n)
  have hφ : ∀ n, IsBrenierPotentialFor μ ((μs n : ProbabilityMeasure E) : Measure E) (φ n) :=
    fun n ↦ isBrenierPotentialFor_brenierPotentialMap hμ hvol hμ2 (μs n)
  have hm2_tend : Tendsto
      (fun n ↦ ∫ y, dist y (0 : E) ^ (2 : ℝ≥0∞).toReal ∂((μs n : ProbabilityMeasure E) : Measure E))
      atTop
      (𝓝 (∫ y, dist y (0 : E) ^ (2 : ℝ≥0∞).toReal ∂((ν : ProbabilityMeasure E) : Measure E))) :=
    (TauCeti.WassersteinSpace.continuous_integral_dist_rpow (p := (2 : ℝ≥0∞))
      (0 : E)).continuousAt.tendsto.comp hμs
  obtain ⟨M₂', hM₂'⟩ := (Metric.isBounded_range_of_tendsto _ hm2_tend).bddAbove
  let M₂ : ℝ := max M₂' 0
  have hM₂0 : 0 ≤ M₂ := le_max_right _ _
  have hM₂ : ∀ n, ∫ y, ‖y‖ ^ 2 ∂((μs n : ProbabilityMeasure E) : Measure E) ≤ M₂ := fun n ↦ by
    have h1 : ∫ y, dist y (0 : E) ^ (2 : ℝ≥0∞).toReal
        ∂((μs n : ProbabilityMeasure E) : Measure E) ≤ M₂ :=
      (hM₂' ⟨n, rfl⟩).trans (le_max_left M₂' 0)
    simpa only [dist_zero_right, ENNReal.toReal_ofNat, Real.rpow_two] using h1
  have hball_bd : ∀ R : ℝ, 0 ≤ R →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ z ∈ Metric.closedBall (0 : E) R, |φ n z| ≤ M :=
    fun R hR ↦ uniform_bound_ball_of_isBrenierPotentialFor hμ hvol hμ2 hμs2 hφ hM₂0 hM₂ hR
  have hpt_bd : ∀ x : E, ∃ M : ℝ, 0 ≤ M ∧ ∀ n, |φ n x| ≤ M := fun x ↦ by
    obtain ⟨M, hM0, hM⟩ := hball_bd ‖x‖ (norm_nonneg x)
    exact ⟨M, hM0, fun n ↦ hM n x (Metric.mem_closedBall.2 (by simp))⟩
  choose Mpt hMpt0 hMpt using hpt_bd
  have hclemb : IsClosedEmbedding
      (UniformOnFun.ofFun {K : Set E | IsCompact K} ∘ (ContinuousMap.toFun : C(E, ℝ) → E → ℝ)) :=
    ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, by
      rw [show (UniformOnFun.ofFun {K : Set E | IsCompact K} ∘
          (ContinuousMap.toFun : C(E, ℝ) → E → ℝ)) =
          ContinuousMap.toUniformOnFunIsCompact from rfl,
        ContinuousMap.range_toUniformOnFunIsCompact]
      exact UniformOnFun.isClosed_setOfPred_continuous
        (CompactlyCoherentSpace.isCoherentWith (X := E))⟩
  have hcomp_cls : IsCompact (closure (Set.range φ)) :=
    ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (fun _ hK ↦ hK) hclemb
      (fun K hK ↦ by
        obtain ⟨R, hRsub⟩ := hK.isBounded.subset_closedBall (0 : E)
        obtain ⟨M, hM0, hM⟩ := hball_bd (max R 0 + 1) (by positivity)
        intro x hx u hu
        rcases Metric.mem_uniformity_dist.1 hu with ⟨ε, _, hεu⟩
        refine Metric.mem_nhdsWithin_iff.2 ⟨ε / (2 * M + 1), by positivity, fun y hy g ↦ ?_⟩
        obtain ⟨n, hn⟩ := g.2
        have hlip := lipschitzOnWith_closedBall_of_convexOn (hφ n).1.1 hM0 (hM n)
        have hx' := Metric.closedBall_subset_closedBall (le_max_left R 0) (hRsub hx)
        have hy' := Metric.closedBall_subset_closedBall (le_max_left R 0) (hRsub hy.2)
        have hd := hlip.dist_le_mul x hx' y hy'
        change dist ((φ n) x) ((φ n) y) ≤ 2 * M * dist x y at hd
        have hpos : 0 < 2 * M + 1 := by positivity
        have hyx : dist y x < ε / (2 * M + 1) := Metric.mem_ball.1 hy.1
        rw [dist_comm] at hyx
        rw [lt_div_iff₀ hpos] at hyx
        refine hεu ?_
        change dist ((g : C(E, ℝ)) x) ((g : C(E, ℝ)) y) < ε
        rw [← hn]
        nlinarith [dist_nonneg (x := x) (y := y)])
      (fun _ _ x _ ↦ ⟨Set.Icc (-Mpt x) (Mpt x), isCompact_Icc, by
        rintro _ ⟨n, rfl⟩
        exact Set.mem_Icc.2 (abs_le.1 (hMpt x n))⟩)
  obtain ⟨ψ, -, ks, hks_mono, hψ_tend⟩ :=
    hcomp_cls.tendsto_subseq fun n ↦ subset_closure ⟨n, rfl⟩
  have hunif : ∀ K : Set E, IsCompact K →
      TendstoUniformlyOn (fun j (x : E) ↦ φ (ks j) x) ψ atTop K :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 hψ_tend
  have hψ_pt : ∀ z, Tendsto (fun j ↦ φ (ks j) z) atTop (𝓝 (ψ z)) := fun z ↦
    (continuous_eval_const z).continuousAt.tendsto.comp hψ_tend
  have hψ_conv : ConvexOn ℝ Set.univ ψ := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦
    le_of_tendsto_of_tendsto' (hψ_pt (a • x + b • y))
      ((hψ_pt x).const_mul a |>.add ((hψ_pt y).const_mul b))
      fun j ↦ by simpa only [smul_eq_mul] using
        (hφ (ks j)).1.1.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab⟩
  let M_X : ℝ := ∫ x, ‖x‖ ^ 2 ∂μ
  let L : E → ℝ := fun x ↦ M₂ / 2 + M_X + ‖x‖ ^ 2
  have hL_cont : Continuous L := continuous_const.add (continuous_norm.pow 2)
  have hXsq : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := by
    simpa using hμ2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hL_int : Integrable L μ := (integrable_const _).add hXsq
  have hψ_int : Integrable ψ μ := by
    have hnonneg : ∀ j x, 0 ≤ φ (ks j) x + L x := fun j x ↦ by
      have := lower_bound_of_isBrenierPotentialFor hμ hμ2 (hμs2 (ks j)) (hφ (ks j)) (hM₂ (ks j)) x
      dsimp only [L, M_X]; linarith
    have hψL_nn : ∀ x, 0 ≤ ψ x + L x := fun x ↦
      ge_of_tendsto' ((hψ_pt x).add (tendsto_const_nhds (x := L x))) fun j ↦ hnonneg j x
    have hfatou : ∫⁻ x, ENNReal.ofReal (ψ x + L x) ∂μ ≤ ENNReal.ofReal (∫ x, L x ∂μ) := by
      have hlim_eq : ∀ x, ENNReal.ofReal (ψ x + L x) =
          liminf (fun j ↦ ENNReal.ofReal (φ (ks j) x + L x)) atTop := fun x ↦
        (Tendsto.liminf_eq ((ENNReal.continuous_ofReal.tendsto _).comp
          ((hψ_pt x).add (tendsto_const_nhds (x := L x))))).symm
      calc ∫⁻ x, ENNReal.ofReal (ψ x + L x) ∂μ
          = ∫⁻ x, liminf (fun j ↦ ENNReal.ofReal (φ (ks j) x + L x)) atTop ∂μ :=
            lintegral_congr hlim_eq
        _ ≤ liminf (fun j ↦ ∫⁻ x, ENNReal.ofReal (φ (ks j) x + L x) ∂μ) atTop :=
            lintegral_liminf_le fun j ↦ ENNReal.continuous_ofReal.measurable.comp
              ((φ (ks j)).continuous.add hL_cont).measurable
        _ = ENNReal.ofReal (∫ x, L x ∂μ) := by
            have hconst : (fun j ↦ ∫⁻ x, ENNReal.ofReal (φ (ks j) x + L x) ∂μ) =
                fun _ ↦ ENNReal.ofReal (∫ x, L x ∂μ) := by
              ext j
              rw [← ofReal_integral_eq_lintegral_ofReal (f := fun x ↦ φ (ks j) x + L x)
                ((hφ (ks j)).1.2.1.add hL_int) (.of_forall (hnonneg j)),
                integral_add (f := fun x ↦ φ (ks j) x) (g := L) (hφ (ks j)).1.2.1 hL_int,
                (hφ (ks j)).1.2.2, zero_add]
            rw [hconst, liminf_const]
    have hsum_int : Integrable (fun x ↦ ψ x + L x) μ := by
      refine ⟨(ψ.continuous.add hL_cont).aestronglyMeasurable, ?_⟩
      have heq_en : (fun x ↦ ‖ψ x + L x‖ₑ) = fun x ↦ ENNReal.ofReal (ψ x + L x) :=
        funext fun x ↦ Real.eNorm_eq_ofReal (hψL_nn x)
      rw [HasFiniteIntegral, heq_en]
      exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top
    exact (hsum_int.sub hL_int).congr (.of_forall fun x ↦ by simp)
  have hψ_mean : ∫ x, ψ x ∂μ = 0 := by
    by_contra hne
    have hδ : 0 < |∫ x, ψ x ∂μ| / 2 := by positivity
    let δ : ℝ := |∫ x, ψ x ∂μ| / 2
    let ε : ℝ := δ / (4 * (M₂ + 1))
    have hε : 0 < ε := by positivity
    let tail : E → ℝ := fun x ↦ |ψ x| + L x + Mpt 0 + ‖x‖ ^ 2 / (2 * ε)
    have htail_int : Integrable tail μ :=
      (((hψ_int.norm.add hL_int).add (integrable_const _)).add (hXsq.div_const _))
    obtain ⟨R, hR_tail⟩ := ((tendsto_setIntegral_compl_ball_zero htail_int).eventually
      (gt_mem_nhds (div_pos hδ (by norm_num) : 0 < δ / 4))).exists
    let B_R : Set E := Metric.closedBall (0 : E) (R : ℝ)
    have hB_meas : MeasurableSet B_R := Metric.isClosed_closedBall.measurableSet
    obtain ⟨j, hj⟩ := ((Metric.tendstoUniformlyOn_iff.1
      (hunif B_R (isCompact_closedBall (0 : E) (R : ℝ))) (δ / 3) (by positivity))).exists
    have hball_diff : |∫ x in B_R, φ (ks j) x ∂μ - ∫ x in B_R, ψ x ∂μ| ≤ δ / 3 := by
      rw [← integral_sub (hφ (ks j)).1.2.1.integrableOn hψ_int.integrableOn]
      calc |∫ x in B_R, (φ (ks j) x - ψ x) ∂μ|
          = ‖∫ x in B_R, (φ (ks j) x - ψ x) ∂μ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x in B_R, ‖φ (ks j) x - ψ x‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in B_R, (δ / 3) ∂μ := setIntegral_mono_on
            ((hφ (ks j)).1.2.1.sub hψ_int).norm.integrableOn
            (integrableOn_const (hs := measure_ne_top μ _)) hB_meas fun x hx ↦ by
              rw [Real.norm_eq_abs, abs_sub_comm]; exact (hj x hx).le
        _ = (δ / 3) * (μ B_R).toReal := by
            rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
        _ ≤ (δ / 3) * 1 := mul_le_mul_of_nonneg_left
            (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one) (by positivity)
        _ = δ / 3 := mul_one _
    have htail_φ : |∫ x in B_Rᶜ, φ (ks j) x ∂μ| ≤ ∫ x in B_Rᶜ, tail x ∂μ + (ε / 2) * M₂ := by
      have hνsq : Integrable (fun y : E ↦ ‖y‖ ^ 2)
          ((μs (ks j) : ProbabilityMeasure E) : Measure E) := by
        simpa using (hμs2 (ks j)).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
      have hlaw := (hφ (ks j)).2.1
      have hmap_sq : Integrable (fun y : E ↦ ‖y‖ ^ 2) (Measure.map (∇ (φ (ks j))) μ) :=
        hlaw.map_eq.symm ▸ hνsq
      have hTsq : Integrable (fun x : E ↦ ‖∇ (φ (ks j)) x‖ ^ 2) μ := by
        simpa only [Function.comp_def] using
          (integrable_map_measure hmap_sq.aestronglyMeasurable hlaw.aemeasurable).1 hmap_sq
      have hTsq_int : ∫ x, ‖∇ (φ (ks j)) x‖ ^ 2 ∂μ ≤ M₂ := by
        have h1 := hM₂ (ks j)
        rwa [← hlaw.map_eq, integral_map hlaw.aemeasurable hmap_sq.aestronglyMeasurable] at h1
      let dom : E → ℝ := fun x ↦ tail x + (ε / 2) * ‖∇ (φ (ks j)) x‖ ^ 2
      have hdom_int : Integrable dom μ := htail_int.add (hTsq.const_mul _)
      have hae_bd : ∀ᵐ x ∂μ, ‖φ (ks j) x‖ ≤ dom x := by
        filter_upwards [ae_differentiableAt_of_convexOn hμ (hφ (ks j)).1.1] with x hx
        have hlow := lower_bound_of_isBrenierPotentialFor hμ hμ2 (hμs2 (ks j)) (hφ (ks j))
          (hM₂ (ks j)) x
        have hsub := (hφ (ks j)).1.1.inner_gradient_sub_le hx 0
        simp only [zero_sub, inner_neg_right] at hsub
        have h0 : φ (ks j) 0 ≤ Mpt 0 := (abs_le.1 (hMpt 0 (ks j))).2
        have hcs : ⟪∇ (φ (ks j)) x, x⟫ ≤ ‖∇ (φ (ks j)) x‖ * ‖x‖ := real_inner_le_norm _ _
        have hL0 : 0 ≤ L x := by dsimp only [L, M_X]; positivity
        have hsq_amgm : ‖∇ (φ (ks j)) x‖ * ‖x‖ ≤
            (ε / 2) * ‖∇ (φ (ks j)) x‖ ^ 2 + ‖x‖ ^ 2 / (2 * ε) := by
          have h1 : ‖∇ (φ (ks j)) x‖ * ‖x‖ * (2 * ε) ≤
              ((ε / 2) * ‖∇ (φ (ks j)) x‖ ^ 2) * (2 * ε) + ‖x‖ ^ 2 := by
            nlinarith [sq_nonneg (ε * ‖∇ (φ (ks j)) x‖ - ‖x‖)]
          have h2 : ‖∇ (φ (ks j)) x‖ * ‖x‖ - (ε / 2) * ‖∇ (φ (ks j)) x‖ ^ 2 ≤
              ‖x‖ ^ 2 / (2 * ε) :=
            (le_div_iff₀ (by positivity : 0 < 2 * ε)).2 (by linarith)
          linarith
        have h0_pos : 0 ≤ Mpt 0 := hMpt0 0
        have habs_pos : 0 ≤ |ψ x| := abs_nonneg _
        have hsq_pos : 0 ≤ (ε / 2) * ‖∇ (φ (ks j)) x‖ ^ 2 := by positivity
        have hdiv_pos : 0 ≤ ‖x‖ ^ 2 / (2 * ε) := by positivity
        have hL0' : 0 ≤ M₂ / 2 + (∫ z, ‖z‖ ^ 2 ∂μ) + ‖x‖ ^ 2 := by positivity
        rw [Real.norm_eq_abs, abs_le]
        dsimp only [dom, tail, L, M_X]
        refine ⟨by linarith [norm_nonneg (∇ (φ (ks j)) x), sq_nonneg ‖∇ (φ (ks j)) x‖],
          by linarith⟩
      calc |∫ x in B_Rᶜ, φ (ks j) x ∂μ|
          ≤ ∫ x in B_Rᶜ, ‖φ (ks j) x‖ ∂μ := norm_integral_le_integral_norm (fun x ↦ φ (ks j) x)
        _ ≤ ∫ x in B_Rᶜ, dom x ∂μ :=
            setIntegral_mono_ae_restrict (hφ (ks j)).1.2.1.norm.integrableOn
              hdom_int.integrableOn (ae_restrict_of_ae hae_bd)
        _ = ∫ x in B_Rᶜ, tail x ∂μ + (ε / 2) * ∫ x in B_Rᶜ, ‖∇ (φ (ks j)) x‖ ^ 2 ∂μ := by
            dsimp only [dom]
            rw [integral_add htail_int.integrableOn (hTsq.const_mul _).integrableOn,
              integral_const_mul]
        _ ≤ ∫ x in B_Rᶜ, tail x ∂μ + (ε / 2) * M₂ := by
            gcongr
            exact (setIntegral_le_integral hTsq (.of_forall fun _ ↦ sq_nonneg _)).trans hTsq_int
    have htail_ψ : |∫ x in B_Rᶜ, ψ x ∂μ| ≤ ∫ x in B_Rᶜ, tail x ∂μ := by
      calc |∫ x in B_Rᶜ, ψ x ∂μ|
          ≤ ∫ x in B_Rᶜ, ‖ψ x‖ ∂μ := norm_integral_le_integral_norm (fun x ↦ ψ x)
        _ ≤ ∫ x in B_Rᶜ, tail x ∂μ := setIntegral_mono_on hψ_int.norm.integrableOn
            htail_int.integrableOn hB_meas.compl fun x _ ↦ by
              dsimp only [tail]; rw [Real.norm_eq_abs]
              have h0_pos : 0 ≤ Mpt 0 := hMpt0 0
              have hL_pos : 0 ≤ L x := by dsimp only [L, M_X]; positivity
              have : 0 ≤ L x + Mpt 0 + ‖x‖ ^ 2 / (2 * ε) := by positivity
              linarith [abs_nonneg (ψ x)]
    have hεM₂ : (ε / 2) * M₂ ≤ δ / 8 := by
      dsimp only [ε]
      have hM₂_lt : M₂ ≤ M₂ + 1 := by linarith
      calc (δ / (4 * (M₂ + 1)) / 2) * M₂ = (δ / 8) * (M₂ / (M₂ + 1)) := by field_simp; ring
        _ ≤ (δ / 8) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by linarith)).2 hM₂_lt) (by positivity)
        _ = δ / 8 := mul_one _
    have hsplit_ψ := integral_add_compl hB_meas hψ_int
    have hsplit_φ := integral_add_compl hB_meas (hφ (ks j)).1.2.1
    rw [(hφ (ks j)).1.2.2] at hsplit_φ
    have hR_tail_abs : ∫ x in B_Rᶜ, tail x ∂μ < δ / 4 := hR_tail
    rw [abs_le] at hball_diff htail_φ htail_ψ
    have habs_le : |∫ x, ψ x ∂μ| ≤ δ := by
      rw [abs_le]
      constructor <;> linarith
    dsimp only [δ] at habs_le
    linarith [abs_pos.2 hne]
  have hψ_law : HasLaw (∇ ψ) ((ν : ProbabilityMeasure E) : Measure E) μ := by
    have hgrad_meas : Measurable (∇ ψ) := TauCeti.measurable_gradient ψ
    let p_map : ProbabilityMeasure E := ⟨Measure.map (∇ ψ) μ, inferInstance⟩
    have hdiff_all : ∀ᵐ x ∂μ, DifferentiableAt ℝ ψ x ∧ ∀ j, DifferentiableAt ℝ (φ (ks j)) x :=
      (ae_differentiableAt_of_convexOn hμ hψ_conv).and
        (ae_all_iff.2 fun j ↦ ae_differentiableAt_of_convexOn hμ (hφ (ks j)).1.1)
    have hweak : Tendsto (fun j ↦ (μs (ks j) : ProbabilityMeasure E)) atTop
        (𝓝 (ν : ProbabilityMeasure E)) :=
      TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.continuousAt.tendsto.comp
        (hμs.comp hks_mono.tendsto_atTop)
    have hconst_tend : Tendsto (fun _ : ℕ ↦ p_map) atTop (𝓝 (ν : ProbabilityMeasure E)) := by
      refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun g ↦ ?_
      have hg_dom : Integrable (fun _ : E ↦ ‖g‖) μ := integrable_const _
      have h1 : Tendsto (fun j ↦ ∫ x, g (∇ (φ (ks j)) x) ∂μ) atTop (𝓝 (∫ x, g (∇ ψ x) ∂μ)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖)
          (fun j ↦ g.continuous.measurable.comp (TauCeti.measurable_gradient (φ (ks j)))
            |>.aestronglyMeasurable) hg_dom (fun j ↦ .of_forall fun x ↦ g.norm_coe_le_norm _) ?_
        filter_upwards [hdiff_all] with x ⟨hxψ, hxφ⟩
        exact (g.continuous.tendsto _).comp
          (tendsto_gradient_of_tendsto_of_convexOn (fun j ↦ (hφ (ks j)).1.1) hψ_pt hxφ hxψ)
      have h2 : Tendsto (fun j ↦ ∫ x, g (∇ (φ (ks j)) x) ∂μ) atTop
          (𝓝 (∫ y, g y ∂((ν : ProbabilityMeasure E) : Measure E))) := by
        have hweak_g := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hweak) g
        convert hweak_g using 2 with j
        have hlaw_j := (hφ (ks j)).2.1
        rw [← hlaw_j.map_eq, integral_map hlaw_j.aemeasurable g.continuous.aestronglyMeasurable]
      have heq_int : ∫ y, g y ∂(p_map : Measure E) =
          ∫ y, g y ∂((ν : ProbabilityMeasure E) : Measure E) := by
        rw [show (p_map : Measure E) = Measure.map (∇ ψ) μ from rfl,
          integral_map hgrad_meas.aemeasurable g.continuous.aestronglyMeasurable]
        exact tendsto_nhds_unique h1 h2
      simpa only [heq_int] using tendsto_const_nhds
    have hp_eq : p_map = (ν : ProbabilityMeasure E) := tendsto_const_nhds_iff.1 hconst_tend
    exact ⟨hgrad_meas.aemeasurable, congrArg Subtype.val hp_eq⟩
  have hψ_opt : TauCeti.IsKantorovichOptimalTransportMap quadHalfCost μ
      ((ν : ProbabilityMeasure E) : Measure E) (∇ ψ) := by
    have hψ_diff_er : ∀ᵐ x ∂μ, ((ψ x : EReal)) ≠ ⊤ ∧
        DifferentiableAt ℝ (fun x' ↦ ((ψ x' : EReal)).toReal) x :=
      (ae_differentiableAt_of_convexOn hμ hψ_conv).mono fun _ hx ↦
        ⟨EReal.coe_ne_top _, by simpa only [EReal.toReal_coe] using hx⟩
    have h := TauCeti.isKantorovichOptimalTransportMap_gradient hμ2 hν2
      (convex_epigraph_coe_ereal hψ_conv) (fun _ ↦ EReal.coe_ne_bot _) hψ_diff_er
      (by simpa only [EReal.toReal_coe] using hψ_law)
    change TauCeti.IsKantorovichOptimalTransportMap
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ
      ((ν : ProbabilityMeasure E) : Measure E) (∇ ψ)
    simpa only [EReal.toReal_coe] using h
  have hψ_eq : ψ = Φ ν :=
    (brenierPotentialMap_eq_of_isBrenierPotentialFor hμ hvol hμ2 ν
      ⟨⟨hψ_conv, hψ_int, hψ_mean⟩, hψ_law, hψ_opt⟩).symm
  refine ⟨ks, ?_⟩
  simpa only [Function.comp_def, hψ_eq] using hψ_tend

end Continuity

/-! ### 5. Joint Measurability of Conditional Brenier Potentials and Maps -/

section MeasurableSelection

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F]

/-- Jointly measurable evaluation `(p : C(E, ℝ) × E) ↦ ∇ p.1 p.2` when `C(E, ℝ)` carries the
compact-open Borel σ-algebra. -/
theorem measurable_gradient_continuousMap :
    let : MeasurableSpace C(E, ℝ) := borel C(E, ℝ)
    Measurable (fun p : C(E, ℝ) × E ↦ ∇ p.1 p.2) := by
  borelize C(E, ℝ)
  have hf : Continuous (Function.uncurry (fun (φ : C(E, ℝ)) (x : E) ↦ φ x)) := continuous_eval
  have hfd := measurable_fderiv_with_param ℝ hf
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp hfd

/-- Embed a probability measure `μ` with finite second moment into
`TauCeti.WassersteinSpace 2 E`. -/
def toWasserstein2 {μ : Measure E} [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ) :
    TauCeti.WassersteinSpace 2 E :=
  let p : ProbabilityMeasure E := ⟨μ, inferInstance⟩
  have : IsProbabilityMeasure (p : Measure E) := p.prop
  TauCeti.WassersteinSpace.mk p (memLp_id_iff_hasFiniteMoment.1 hμ2)

/-- Coercion of `toWasserstein2 hμ2` back to `Measure E`. -/
@[simp, grind =]
theorem coe_toWasserstein2 {μ : Measure E} [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ) :
    ((toWasserstein2 hμ2 : ProbabilityMeasure E) : Measure E) = μ :=
  congrArg Subtype.val (TauCeti.WassersteinSpace.coe_mk ⟨μ, inferInstance⟩ _)

/-- Given a Markov kernel `κ : Kernel F E` with finite second moments and a continuous selector
`Φ : TauCeti.WassersteinSpace 2 E → C(E, ℝ)`, the induced potential `fBar x y := Φ (κ y) x` and
gradient transport map `T x y := ∇ (fun z ↦ fBar z y) x` are jointly measurable. -/
theorem measurable_uncurry_of_continuous_selector (κ : Kernel F E) [IsMarkovKernel κ]
    (hκ2 : ∀ y : F, MemLp id 2 (κ y)) {Φ : TauCeti.WassersteinSpace 2 E → C(E, ℝ)}
    (hΦ : Continuous Φ) :
    Measurable (Function.uncurry fun (x : E) (y : F) ↦
      Φ (toWasserstein2 (hκ2 y)) x) ∧
    Measurable (Function.uncurry fun (x : E) (y : F) ↦
      ∇ (fun z ↦ Φ (toWasserstein2 (hκ2 y)) z) x) := by
  borelize C(E, ℝ)
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  let p : F → ProbabilityMeasure E := fun y ↦ ⟨κ y, IsMarkovKernel.isProbabilityMeasure y⟩
  have hp_prob : ∀ y, IsProbabilityMeasure (p y : Measure E) := fun y ↦ (p y).prop
  let g : F → TauCeti.WassersteinSpace 2 E := fun y ↦ toWasserstein2 (hκ2 y)
  have hg : Measurable g := by
    dsimp only [g, toWasserstein2]
    exact TauCeti.WassersteinSpace.measurable_mk (Kernel.measurable κ).subtype_mk fun y ↦
      have := hp_prob y
      memLp_id_iff_hasFiniteMoment.1 (hκ2 y)
  have hψ : Measurable (Φ ∘ g) := hΦ.measurable.comp hg
  have hpair : Measurable (fun q : E × F ↦ ((Φ ∘ g) q.2, q.1)) :=
    (hψ.comp measurable_snd).prodMk measurable_fst
  refine ⟨continuous_eval.measurable.comp hpair, ?_⟩
  exact measurable_gradient_continuousMap.comp hpair

/-- **Measurable selection of conditional Brenier potentials (`main.tex` Section 2, lines
292–311, `arXiv:2203.11869v2`).** Given a prior `P_X` mutually absolutely continuous with respect
to Lebesgue measure and a Markov kernel `κ : Kernel F E` with finite second moments, there exist
jointly measurable `fBar : E → F → ℝ` and `T : E → F → E` such that for every `y : F`, `fBar · y`
is the unique mean-zero `P_X`-integrable convex Brenier potential pushing `P_X` to `κ y` via
`T x y = ∇ (fun z ↦ fBar z y) x`. -/
theorem exists_measurable_normalized_brenierPotential {P_X : Measure E}
    [IsProbabilityMeasure P_X] (hPX : P_X ≪ (volume : Measure E))
    (hvol : (volume : Measure E) ≪ P_X) (hPX2 : MemLp id 2 P_X)
    (κ : Kernel F E) [IsMarkovKernel κ] (hκ2 : ∀ y : F, MemLp id 2 (κ y)) :
    ∃ (fBar : E → F → ℝ) (T : E → F → E),
      Measurable (Function.uncurry fBar) ∧
      Measurable (Function.uncurry T) ∧
      IsDualPotential P_X fBar ∧
      (∀ y : F, IsBrenierPotentialFor P_X (κ y) (fun x ↦ fBar x y)) ∧
      (∀ x : E, ∀ y : F, T x y = ∇ (fun z ↦ fBar z y) x) := by
  let Φ := brenierPotentialMap hPX hvol hPX2
  let fBar : E → F → ℝ := fun x y ↦ Φ (toWasserstein2 (hκ2 y)) x
  let T : E → F → E := fun x y ↦ ∇ (fun z ↦ fBar z y) x
  obtain ⟨hf_meas, hT_meas⟩ := measurable_uncurry_of_continuous_selector κ hκ2
    (continuous_brenierPotentialMap hPX hvol hPX2)
  have hbren : ∀ y : F, IsBrenierPotentialFor P_X (κ y) (fun x ↦ fBar x y) := fun y ↦ by
    simpa only [fBar, coe_toWasserstein2] using
      isBrenierPotentialFor_brenierPotentialMap hPX hvol hPX2 (toWasserstein2 (hκ2 y))
  refine ⟨fBar, T, hf_meas, hT_meas, ?_, hbren, fun _ _ ↦ rfl⟩
  exact ⟨hf_meas, fun y ↦ (hbren y).1.1, fun y ↦ (hbren y).1.2.1⟩

end MeasurableSelection

end Papers.arxiv_2203_11869
