module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ram Surat Chauhan, Debdas Ghosh, Qamrul
   Hasan Ansari, "Generalized Hukuhara Hadamard Derivative of Interval-valued Functions and Its
   Applications to Interval Optimization", arXiv:2210.02852, https://arxiv.org/abs/2210.02852.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_02852.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convexity, Linearity, Efficiency, and Hadamard Derivative Definitions (`arXiv:2210.02852`)

This module formalizes Subsection 2.2 ("Convexity and Calculus of IVFs"), Appendix B, and the
foundational derivative, efficiency, and optimization-cone definitions of
Sections 3–6 of Ram Surat Chauhan, Debdas Ghosh, and Qamrul Hasan Ansari, *Generalized Hukuhara
Hadamard Derivative of Interval-valued Functions and Its Applications to Interval Optimization*
(`arXiv:2210.02852v1`).

## Main declarations

* Convexity, continuity, and linearity of interval-valued functions: `IsDegenerateIVFOn`,
  `IsConvexIVFOn`, `isConvexIVFOn_iff_endpoints`, `IsGHContinuousWithinAt`, `IsGHContinuousAt`,
  `IsGHContinuousOn`, `IsLinearIVFOn`, `IsLinearIVF`, `isLinearIVF_sum_linearMap_smul`,
  `isLinearIVF_linearMap_smul`, `erratum_lemma_nb1_comparable_at_zero`,
  `IsLinearIVFOn.eq_zero_or_incomparable_of_not_compStrictLe_zero`,
  `IsLinearIVFOn.zero_mem_of_not_compStrictLe_zero`, `IsLinearIVFOn.eq_zero_of_compLe_zero`.
* Efficiency and derivatives: `IsEfficientOn`, `IsLocalEfficientOn`, `HasRightDirDerivAt`,
  `HasVectorHadamardLimAt`, `HasVectorHadamardDerivAt`, `HasGHDirDerivAt`, `HasGHGateauxDerivAt`,
  `HasGHFrechetDerivAt`, `GHFrechetDifferentiableAt`, `HasGHHadamardLimAt`,
  `HasGHHadamardDerivOnSubspace`, `HasGHHadamardDerivAt`, `GHHadamardDifferentiableAt`,
  `hasGHHadamardLimAt_iff_seq`.
* Constrained optimization cones and linear independence: `descentCone`, `strictDescentCone`,
  `feasibleDirCone`, `iopFeasibleSet`, `activeSetEq`, `activeSetZeroMem`,
  `IntervalsLinearIndependent`.

## Source correspondence

* `main.tex` (`arXiv:2210.02852v1`), Subsection 2.2 & Appendix B:
  * Subsection 2.2 (lines 364–380) & `\label{lc1}` -> `IsDegenerateIVFOn`, `IsConvexIVFOn`,
    `isConvexIVFOn_iff_endpoints`, `IsGHContinuousWithinAt`, `IsGHContinuousAt`,
    `IsGHContinuousOn`
  * `\label{linear}`, `\label{nb}` & `\label{anb}` ->
    `IsLinearIVFOn`, `IsLinearIVF`, `erratum_lemma_nb1_comparable_at_zero`,
    `IsLinearIVFOn.eq_zero_or_incomparable_of_not_compStrictLe_zero`,
    `IsLinearIVFOn.zero_mem_of_not_compStrictLe_zero`, `IsLinearIVFOn.eq_zero_of_compLe_zero`
  * `\label{efficient_point_def}`, `\label{IOP}` -> `IsEfficientOn`, `IsLocalEfficientOn`
  * `\label{ddd}` & `\label{frechet_derivative}` -> `HasRightDirDerivAt`, `HasGHFrechetDerivAt`,
    `GHFrechetDifferentiableAt`
  * `\label{derivative}` & `\label{re1}` -> `HasGHHadamardLimAt`, `HasGHHadamardDerivOnSubspace`,
    `HasGHHadamardDerivAt`, `GHHadamardDifferentiableAt`, `hasGHHadamardLimAt_iff_seq`
  * `\label{dK2}`, `\label{linearindep}` -> `descentCone`, `strictDescentCone`,
    `feasibleDirCone`, `IntervalsLinearIndependent`

## Formalization Notes

* Lemma 4(i) (`\label{nb}`, lines 395 and 1272–1281): even for a non-degenerate
  linear IVF `F` on `EuclideanSpace ℝ (Fin 2)` (`S = ⊤`), `∀ y ∈ S, ¬ compStrictLe (F y) 0` does
  not exclude nonzero kernel vectors `x ≠ 0` where `F x = 0` is comparable with `0`
  (`erratum_lemma_nb1_comparable_at_zero`). The proof in Appendix B actually establishes
  `¬ compStrictLe (F x) 0 ∧ ¬ compStrictLe 0 (F x)`, which is equivalent to
  `F x = 0 ∨ IntervalsIncomparable 0 (F x)` and implies `(0 : ℝ) ∈ F x`
  (`IsLinearIVFOn.eq_zero_or_incomparable_of_not_compStrictLe_zero`,
  `IsLinearIVFOn.zero_mem_of_not_compStrictLe_zero`).
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2210_02852

open NonemptyInterval
open scoped IntervalCalculus

/-! ### Degeneracy, efficiency, cones, and active sets -/

section BareType

variable {E : Type*}

/-- An interval-valued function `F` is degenerate on `S` when its lower and upper endpoints agree
at every point of `S`. -/
def IsDegenerateIVFOn (F : E → NonemptyInterval ℝ) (S : Set E) : Prop :=
  ∀ x ∈ S, (F x).fst = (F x).snd

@[simp]
theorem isDegenerateIVFOn_iff (F : E → NonemptyInterval ℝ) (S : Set E) :
    IsDegenerateIVFOn F S ↔ ∀ x ∈ S, (F x).fst = (F x).snd := by rfl

/-- A point `x₀ ∈ S` is a global efficient point of the interval optimization problem
`min_{x ∈ S} F(x)` when no `x ∈ S` strictly dominates `x₀` (`¬ compStrictLe (F x) (F x₀)`). -/
def IsEfficientOn (F : E → NonemptyInterval ℝ) (S : Set E) (x₀ : E) : Prop :=
  x₀ ∈ S ∧ ∀ x ∈ S, ¬ compStrictLe (F x) (F x₀)

theorem isEfficientOn_def (F : E → NonemptyInterval ℝ) (S : Set E) (x₀ : E) :
    IsEfficientOn F S x₀ ↔ x₀ ∈ S ∧ ∀ x ∈ S, ¬ compStrictLe (F x) (F x₀) := by rfl

@[simp]
theorem isEfficientOn_iff (F : E → NonemptyInterval ℝ) (S : Set E) (x₀ : E) :
    IsEfficientOn F S x₀ ↔ x₀ ∈ S ∧ ∀ x ∈ S, ¬ compStrictLe (F x) (F x₀) := by rfl

/-- The `compStrictLe`-based descent cone `{d | compStrictLe (G d) 0}` of a derivative map `G`. -/
def descentCone (G : E → NonemptyInterval ℝ) : Set E :=
  {d : E | compStrictLe (G d) 0}

@[simp]
theorem mem_descentCone_iff (G : E → NonemptyInterval ℝ) (d : E) :
    d ∈ descentCone G ↔ compStrictLe (G d) 0 := by rfl

/-- The `compLt`-based strict descent cone `{d | compLt (G d) 0}` using better strict dominance. -/
def strictDescentCone (G : E → NonemptyInterval ℝ) : Set E :=
  {d : E | compLt (G d) 0}

@[simp]
theorem mem_strictDescentCone_iff (G : E → NonemptyInterval ℝ) (d : E) :
    d ∈ strictDescentCone G ↔ compLt (G d) 0 := by rfl

/-- Feasible set `{x ∈ S | ∀ i, compLe (G i x) 0}` of an inequality-constrained interval
optimization problem. -/
def iopFeasibleSet {ι : Type*} (S : Set E) (G : ι → E → NonemptyInterval ℝ) : Set E :=
  {x ∈ S | ∀ i, compLe (G i x) 0}

@[simp]
theorem mem_iopFeasibleSet_iff {ι : Type*} (S : Set E) (G : ι → E → NonemptyInterval ℝ) (x : E) :
    x ∈ iopFeasibleSet S G ↔ x ∈ S ∧ ∀ i, compLe (G i x) 0 := by rfl

/-- Equality-based active index set `I(x₀) = {i | G i x₀ = 0}`. -/
def activeSetEq {ι : Type*} (G : ι → E → NonemptyInterval ℝ) (x₀ : E) : Set ι :=
  {i | G i x₀ = 0}

@[simp]
theorem mem_activeSetEq_iff {ι : Type*} (G : ι → E → NonemptyInterval ℝ) (x₀ : E) (i : ι) :
    i ∈ activeSetEq G x₀ ↔ G i x₀ = 0 := by rfl

/-- Effective upper-active index set `I₀(x₀) = {i | (0 : ℝ) ∈ G i x₀}` (equivalently
`(G i x₀).snd = 0` at feasible points). -/
def activeSetZeroMem {ι : Type*} (G : ι → E → NonemptyInterval ℝ) (x₀ : E) : Set ι :=
  {i | (0 : ℝ) ∈ G i x₀}

@[simp]
theorem mem_activeSetZeroMem_iff {ι : Type*} (G : ι → E → NonemptyInterval ℝ) (x₀ : E) (i : ι) :
    i ∈ activeSetZeroMem G x₀ ↔ (0 : ℝ) ∈ G i x₀ := by rfl

end BareType

section Topological

variable {E : Type*} [TopologicalSpace E]

/-- A point `x₀ ∈ S` is a local efficient point of `min_{x ∈ S} F(x)` when `F x` does not strictly
dominate `F x₀` on `S ∩ U` for some neighborhood `U ∈ 𝓝 x₀`. -/
def IsLocalEfficientOn (F : E → NonemptyInterval ℝ) (S : Set E) (x₀ : E) : Prop :=
  x₀ ∈ S ∧ ∃ U ∈ 𝓝 x₀, ∀ x ∈ S ∩ U, ¬ compStrictLe (F x) (F x₀)

theorem isLocalEfficientOn_def (F : E → NonemptyInterval ℝ) (S : Set E) (x₀ : E) :
    IsLocalEfficientOn F S x₀ ↔
      x₀ ∈ S ∧ ∃ U ∈ 𝓝 x₀, ∀ x ∈ S ∩ U, ¬ compStrictLe (F x) (F x₀) := by rfl

theorem IsEfficientOn.isLocalEfficientOn {F : E → NonemptyInterval ℝ} {S : Set E} {x₀ : E}
    (h : IsEfficientOn F S x₀) : IsLocalEfficientOn F S x₀ :=
  ⟨h.1, univ, univ_mem, fun x hx ↦ h.2 x hx.1⟩

end Topological

/-! ### Generalized Hukuhara continuity -/

section SeminormedGroup

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Generalized Hukuhara continuity of `F` at `x` within `S`:
`markovSub (F (x + d)) (F x) → 0` as `d → 0` with `x + d ∈ S`. -/
def IsGHContinuousWithinAt (F : E → NonemptyInterval ℝ) (S : Set E) (x : E) : Prop :=
  Tendsto (fun d : E ↦ markovSub (F (x + d)) (F x)) (𝓝[{d : E | x + d ∈ S}] 0) (𝓝 0)

theorem isGHContinuousWithinAt_def (F : E → NonemptyInterval ℝ) (S : Set E) (x : E) :
    IsGHContinuousWithinAt F S x ↔
      Tendsto (fun d : E ↦ markovSub (F (x + d)) (F x)) (𝓝[{d : E | x + d ∈ S}] 0) (𝓝 0) := by
  rfl

/-- Generalized Hukuhara continuity of `F` at `x` on the ambient space `E`. -/
def IsGHContinuousAt (F : E → NonemptyInterval ℝ) (x : E) : Prop :=
  Tendsto (fun d : E ↦ markovSub (F (x + d)) (F x)) (𝓝 0) (𝓝 0)

theorem isGHContinuousAt_def (F : E → NonemptyInterval ℝ) (x : E) :
    IsGHContinuousAt F x ↔
      Tendsto (fun d : E ↦ markovSub (F (x + d)) (F x)) (𝓝 0) (𝓝 0) := by rfl

/-- Generalized Hukuhara continuity of `F` on `S`. -/
def IsGHContinuousOn (F : E → NonemptyInterval ℝ) (S : Set E) : Prop :=
  ∀ x ∈ S, IsGHContinuousWithinAt F S x

theorem isGHContinuousOn_def (F : E → NonemptyInterval ℝ) (S : Set E) :
    IsGHContinuousOn F S ↔ ∀ x ∈ S, IsGHContinuousWithinAt F S x := by rfl

theorem isGHContinuousWithinAt_univ (F : E → NonemptyInterval ℝ) (x : E) :
    IsGHContinuousWithinAt F univ x ↔ IsGHContinuousAt F x := by
  simp [IsGHContinuousWithinAt, IsGHContinuousAt]

theorem isGHContinuousAt_iff_continuousAt (F : E → NonemptyInterval ℝ) (x : E) :
    IsGHContinuousAt F x ↔ ContinuousAt F x := by
  rw [isGHContinuousAt_def, Metric.tendsto_nhds, ContinuousAt, Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    have h0 : ∀ᶠ d in 𝓝 (0 : E), dist (F (x + d)) (F x) < ε := by
      filter_upwards [h ε hε] with d hd
      rwa [← norm_eq_dist_zero, norm_markovSub] at hd
    have hcont : Continuous (fun y : E ↦ y - x) := continuous_id.sub continuous_const
    have htr : Tendsto (fun y : E ↦ y - x) (𝓝 x) (𝓝 0) := by
      have ht := hcont.tendsto x
      rwa [sub_self] at ht
    filter_upwards [htr.eventually h0] with y hy
    simpa [add_sub_cancel] using hy
  · intro h ε hε
    have hcont : Continuous (fun d : E ↦ x + d) := continuous_const.add continuous_id
    have htr : Tendsto (fun d : E ↦ x + d) (𝓝 (0 : E)) (𝓝 x) := by
      have ht := hcont.tendsto 0
      rwa [add_zero] at ht
    filter_upwards [htr.eventually (h ε hε)] with d hd
    rwa [← norm_eq_dist_zero, norm_markovSub]

theorem isGHContinuousWithinAt_iff_continuousWithinAt (F : E → NonemptyInterval ℝ) (S : Set E)
    (x : E) : IsGHContinuousWithinAt F S x ↔ ContinuousWithinAt F S x := by
  rw [isGHContinuousWithinAt_def, Metric.tendsto_nhds, ContinuousWithinAt, Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    have hcont : Continuous (fun y : E ↦ y - x) := continuous_id.sub continuous_const
    have htr : Tendsto (fun y : E ↦ y - x) (𝓝[S] x) (𝓝[{d : E | x + d ∈ S}] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have ht := (hcont.tendsto x).mono_left (nhdsWithin_le_nhds (s := S))
        rwa [sub_self] at ht
      · filter_upwards [self_mem_nhdsWithin] with y hy
        simpa [add_sub_cancel] using hy
    filter_upwards [htr.eventually (h ε hε)] with y hy
    simpa [← norm_eq_dist_zero, norm_markovSub, add_sub_cancel] using hy
  · intro h ε hε
    have hcont : Continuous (fun d : E ↦ x + d) := continuous_const.add continuous_id
    have htr : Tendsto (fun d : E ↦ x + d) (𝓝[{d : E | x + d ∈ S}] 0) (𝓝[S] x) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have ht := (hcont.tendsto (0 : E)).mono_left
          (nhdsWithin_le_nhds (s := {d : E | x + d ∈ S}))
        rwa [add_zero] at ht
      · exact self_mem_nhdsWithin
    filter_upwards [htr.eventually (h ε hε)] with d hd
    rwa [← norm_eq_dist_zero, norm_markovSub]

theorem isGHContinuousOn_iff_continuousOn (F : E → NonemptyInterval ℝ) (S : Set E) :
    IsGHContinuousOn F S ↔ ContinuousOn F S :=
  forall₂_congr fun x _ ↦ isGHContinuousWithinAt_iff_continuousWithinAt F S x

end SeminormedGroup

/-! ### Convexity and linearity of interval-valued functions -/

section ModuleReal

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Convexity of an interval-valued function `F` on a set `S`: `S` is convex and
`compLe (F (a • x₁ + b • x₂)) (a • F x₁ + b • F x₂)` for all `x₁, x₂ ∈ S` and convex weights
`a, b ≥ 0` with `a + b = 1`. -/
def IsConvexIVFOn (F : E → NonemptyInterval ℝ) (S : Set E) : Prop :=
  Convex ℝ S ∧ ∀ ⦃x₁⦄, x₁ ∈ S → ∀ ⦃x₂⦄, x₂ ∈ S → ∀ ⦃a b : ℝ⦄,
    0 ≤ a → 0 ≤ b → a + b = 1 → compLe (F (a • x₁ + b • x₂)) (a • F x₁ + b • F x₂)

theorem isConvexIVFOn_def (F : E → NonemptyInterval ℝ) (S : Set E) :
    IsConvexIVFOn F S ↔ Convex ℝ S ∧ ∀ ⦃x₁⦄, x₁ ∈ S → ∀ ⦃x₂⦄, x₂ ∈ S → ∀ ⦃a b : ℝ⦄,
      0 ≤ a → 0 ≤ b → a + b = 1 → compLe (F (a • x₁ + b • x₂)) (a • F x₁ + b • F x₂) := by rfl

/-- Endpoint characterization of convex interval-valued functions: `F` is convex on `S` if and only
if both endpoint functions `x ↦ (F x).fst` and `x ↦ (F x).snd` are convex on `S`. -/
theorem isConvexIVFOn_iff_endpoints (F : E → NonemptyInterval ℝ) (S : Set E) :
    IsConvexIVFOn F S ↔
      ConvexOn ℝ S (fun x ↦ (F x).fst) ∧ ConvexOn ℝ S (fun x ↦ (F x).snd) := by
  rw [isConvexIVFOn_def, ConvexOn, ConvexOn]
  constructor
  · rintro ⟨hS, hF⟩
    refine ⟨⟨hS, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩,
      ⟨hS, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩⟩
    · have hc := (hF hx₁ hx₂ ha hb hab).1
      rwa [fst_add, smul_of_nonneg ha, smul_of_nonneg hb] at hc
    · have hc := (hF hx₁ hx₂ ha hb hab).2
      rwa [snd_add, smul_of_nonneg ha, smul_of_nonneg hb] at hc
  · rintro ⟨⟨hS, h1⟩, ⟨_, h2⟩⟩
    refine ⟨hS, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
    rw [compLe_def, fst_add, snd_add, smul_of_nonneg ha, smul_of_nonneg hb]
    exact ⟨h1 hx₁ hx₂ ha hb hab, h2 hx₁ hx₂ ha hb hab⟩

/-- Linearity of an interval-valued function `F` on a linear subspace `S ≤ E`: real homogeneity
`F (c • x) = c • F x` together with the condition that for all `x, y ∈ S`, either
`F x + F y = F (x + y)` or `F x + F y` and `F (x + y)` are incomparable. -/
def IsLinearIVFOn (F : E → NonemptyInterval ℝ) (S : Submodule ℝ E) : Prop :=
  (∀ x ∈ S, ∀ c : ℝ, F (c • x) = c • F x) ∧
    (∀ x ∈ S, ∀ y ∈ S,
      F x + F y = F (x + y) ∨ IntervalsIncomparable (F x + F y) (F (x + y)))

theorem isLinearIVFOn_def (F : E → NonemptyInterval ℝ) (S : Submodule ℝ E) :
    IsLinearIVFOn F S ↔
      (∀ x ∈ S, ∀ c : ℝ, F (c • x) = c • F x) ∧
        (∀ x ∈ S, ∀ y ∈ S,
          F x + F y = F (x + y) ∨ IntervalsIncomparable (F x + F y) (F (x + y))) := by rfl

/-- Linearity of an interval-valued function `F : E → NonemptyInterval ℝ` on the whole space `E`. -/
def IsLinearIVF (F : E → NonemptyInterval ℝ) : Prop :=
  IsLinearIVFOn F ⊤

theorem isLinearIVF_def (F : E → NonemptyInterval ℝ) :
    IsLinearIVF F ↔
      (∀ x : E, ∀ c : ℝ, F (c • x) = c • F x) ∧
        (∀ x y : E, F x + F y = F (x + y) ∨ IntervalsIncomparable (F x + F y) (F (x + y))) := by
  simp [IsLinearIVF, IsLinearIVFOn]

theorem IsLinearIVFOn.map_zero {F : E → NonemptyInterval ℝ} {S : Submodule ℝ E}
    (hF : IsLinearIVFOn F S) : F 0 = 0 := by
  have h0 := hF.1 0 S.zero_mem 0
  simpa using h0

theorem IsLinearIVFOn.map_smul {F : E → NonemptyInterval ℝ} {S : Submodule ℝ E}
    (hF : IsLinearIVFOn F S) {x : E} (hx : x ∈ S) (c : ℝ) : F (c • x) = c • F x :=
  hF.1 x hx c

theorem IsLinearIVFOn.map_neg {F : E → NonemptyInterval ℝ} {S : Submodule ℝ E}
    (hF : IsLinearIVFOn F S) {x : E} (hx : x ∈ S) : F (-x) = -F x := by
  have h := hF.1 x hx (-1)
  rwa [_root_.neg_one_smul, NonemptyInterval.neg_one_smul] at h

theorem IsLinearIVF.map_zero {F : E → NonemptyInterval ℝ} (hF : IsLinearIVF F) : F 0 = 0 :=
  IsLinearIVFOn.map_zero hF

theorem IsLinearIVF.map_smul {F : E → NonemptyInterval ℝ} (hF : IsLinearIVF F) (x : E) (c : ℝ) :
    F (c • x) = c • F x :=
  hF.1 x trivial c

theorem IsLinearIVF.map_neg {F : E → NonemptyInterval ℝ} (hF : IsLinearIVF F) (x : E) :
    F (-x) = -F x :=
  IsLinearIVFOn.map_neg hF trivial

private lemma fst_smul_midpoint_width (r : ℝ) (C : NonemptyInterval ℝ) :
    (r • C).fst = r * ((C.fst + C.snd) / 2) - |r| * ((C.snd - C.fst) / 2) := by
  rcases le_total 0 r with hr | hr
  · rw [smul_of_nonneg hr, abs_of_nonneg hr]
    ring
  · rw [smul_of_nonpos hr, abs_of_nonpos hr]
    ring

private lemma snd_smul_midpoint_width (r : ℝ) (C : NonemptyInterval ℝ) :
    (r • C).snd = r * ((C.fst + C.snd) / 2) + |r| * ((C.snd - C.fst) / 2) := by
  rcases le_total 0 r with hr | hr
  · rw [smul_of_nonneg hr, abs_of_nonneg hr]
    ring
  · rw [smul_of_nonpos hr, abs_of_nonpos hr]
    ring

private lemma fst_sum {ι : Type*} (s : Finset ι) (f : ι → NonemptyInterval ℝ) :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a t hat ih => simp [Finset.sum_insert hat, ih]

private lemma snd_sum {ι : Type*} (s : Finset ι) (f : ι → NonemptyInterval ℝ) :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a t hat ih => simp [Finset.sum_insert hat, ih]

/-- Any finite Minkowski sum `v ↦ ∑ i ∈ s, φ i v • C i` of linear functionals scaling fixed compact
intervals is a linear interval-valued function. -/
theorem isLinearIVF_sum_linearMap_smul {ι : Type*} (s : Finset ι) (φ : ι → E →ₗ[ℝ] ℝ)
    (C : ι → NonemptyInterval ℝ) :
    IsLinearIVF (fun v : E ↦ ∑ i ∈ s, φ i v • C i) := by
  rw [isLinearIVF_def]
  refine ⟨fun x c ↦ ?_, fun x y ↦ ?_⟩
  · rw [smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_smul_real]
  · set M : ℝ := ∑ i ∈ s, (φ i x + φ i y) * (((C i).fst + (C i).snd) / 2)
    set R₁ : ℝ := ∑ i ∈ s, |φ i x + φ i y| * (((C i).snd - (C i).fst) / 2)
    set R₂ : ℝ := ∑ i ∈ s, (|φ i x| + |φ i y|) * (((C i).snd - (C i).fst) / 2)
    have hR : R₁ ≤ R₂ := Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (abs_add_le _ _) (by linarith [(C i).fst_le_snd])
    have hfst_xy : (∑ i ∈ s, φ i (x + y) • C i).fst = M - R₁ := by
      rw [fst_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_add, fst_smul_midpoint_width]
    have hsnd_xy : (∑ i ∈ s, φ i (x + y) • C i).snd = M + R₁ := by
      rw [snd_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_add, snd_smul_midpoint_width]
    have hfst_add : ((∑ i ∈ s, φ i x • C i) + ∑ i ∈ s, φ i y • C i).fst = M - R₂ := by
      rw [fst_add, fst_sum, fst_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [fst_smul_midpoint_width, fst_smul_midpoint_width]
      ring
    have hsnd_add : ((∑ i ∈ s, φ i x • C i) + ∑ i ∈ s, φ i y • C i).snd = M + R₂ := by
      rw [snd_add, snd_sum, snd_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [snd_smul_midpoint_width, snd_smul_midpoint_width]
      ring
    rcases hR.eq_or_lt with heq | hlt
    · left
      ext
      · rw [hfst_add, hfst_xy, heq]
      · rw [hsnd_add, hsnd_xy, heq]
    · right
      rw [intervalsIncomparable_iff_endpoints]
      left
      rw [hfst_add, hfst_xy, hsnd_add, hsnd_xy]
      exact ⟨by linarith, by linarith⟩

/-- Scaling a fixed compact interval `C` by a real linear functional `φ : E →ₗ[ℝ] ℝ` yields a
linear interval-valued function `v ↦ φ v • C`. -/
theorem isLinearIVF_linearMap_smul (φ : E →ₗ[ℝ] ℝ) (C : NonemptyInterval ℝ) :
    IsLinearIVF (fun v : E ↦ φ v • C) := by
  simpa using isLinearIVF_sum_linearMap_smul ({()} : Finset Unit) (fun _ ↦ φ) (fun _ ↦ C)

/-- Counterexample to the literal statement of Lemma 4(i): on
`EuclideanSpace ℝ (Fin 2)` with `S = ⊤`, the non-degenerate linear IVF
`F y := (y 0) • [-1, 1]` satisfies `∀ y ∈ S, ¬ compStrictLe (F y) 0`, yet at the nonzero vector
`x = EuclideanSpace.single 1 1 ∈ S` (`x ≠ 0`) we have `F x = 0` and hence
`IntervalsComparable 0 (F x)` (and likewise `IntervalsComparable 0 (F 0)` on any subspace `S`). -/
theorem erratum_lemma_nb1_comparable_at_zero :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ)
      (x : EuclideanSpace ℝ (Fin 2)),
      IsLinearIVFOn F ⊤ ∧
      ¬ IsDegenerateIVFOn F univ ∧
      (∀ y ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))), ¬ compStrictLe (F y) 0) ∧
      x ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) ∧
      x ≠ 0 ∧
      IntervalsComparable 0 (F x) := by
  let C : NonemptyInterval ℝ := ⟨(-1, 1), by linarith⟩
  let F : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ := fun y ↦ (y 0) • C
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  refine ⟨F, x, isLinearIVF_linearMap_smul (EuclideanSpace.proj (0 : Fin 2)).toLinearMap C,
    ?_, ?_, trivial, ?_, ?_⟩
  · rw [isDegenerateIVFOn_iff]
    intro hdeg
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have h1 := hdeg e₀ trivial
    have hFe0 : F e₀ = C := by
      have he0 : e₀ 0 = 1 := by simp [e₀, EuclideanSpace.single]
      change (e₀ 0) • C = C
      rw [he0, one_smul]
    rw [hFe0] at h1
    have h1' : (-1 : ℝ) = 1 := h1
    linarith
  · intro y _
    rw [not_compStrictLe_zero_iff]
    rcases lt_trichotomy (y 0) 0 with hneg | heq | hpos
    · left
      change 0 < ((y 0) • C).snd
      rw [smul_of_nonpos hneg.le]
      change 0 < (y 0) * (-1)
      linarith
    · right
      change (y 0) • C = 0
      rw [heq, NonemptyInterval.zero_smul]
    · left
      change 0 < ((y 0) • C).snd
      rw [smul_of_nonneg hpos.le]
      change 0 < (y 0) * 1
      linarith
  · intro hx0
    have hx1 : x 1 = 0 := by simp [hx0]
    have hx1' : x 1 = 1 := by simp [x, EuclideanSpace.single]
    linarith
  · have hFx : F x = 0 := by
      have hx0 : x 0 = 0 := by simp [x, EuclideanSpace.single]
      change (x 0) • C = 0
      rw [hx0, NonemptyInterval.zero_smul]
    rw [hFx]
    exact intervalsComparable_refl 0

/-- Repaired form of the first property of linear interval-valued functions: if `F` is linear on a
subspace `S` and `¬ compStrictLe (F x) 0` for all `x ∈ S`, then for every `x ∈ S`, neither
`compStrictLe (F x) 0` nor `compStrictLe 0 (F x)` holds, hence either `F x = 0` or `0` and `F x`
are incomparable. -/
theorem IsLinearIVFOn.eq_zero_or_incomparable_of_not_compStrictLe_zero
    {F : E → NonemptyInterval ℝ} {S : Submodule ℝ E} (hF : IsLinearIVFOn F S)
    (h0 : ∀ x ∈ S, ¬ compStrictLe (F x) 0) {x : E} (hx : x ∈ S) :
    F x = 0 ∨ IntervalsIncomparable 0 (F x) := by
  have h1 : ¬ compStrictLe (F x) 0 := h0 x hx
  have hneg : ¬ compStrictLe 0 (F x) := by
    intro hpos
    apply h0 (-x) (S.neg_mem hx)
    rw [hF.map_neg hx, compStrictLe_iff_endpoints]
    rw [compStrictLe_iff_endpoints] at hpos
    simp only [fst_neg, snd_neg, toProd_zero, Prod.fst_zero, Prod.snd_zero] at hpos ⊢
    rcases hpos with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact .inr ⟨by linarith, by linarith⟩
    · exact .inl ⟨by linarith, by linarith⟩
  rw [not_compStrictLe_zero_iff] at h1
  rw [zero_not_compStrictLe_iff] at hneg
  rcases h1 with hsnd | heq1
  · rcases hneg with hfst | heq2
    · right
      rw [intervalsIncomparable_iff_endpoints]
      exact .inr ⟨hfst, hsnd⟩
    · exact .inl heq2
  · exact .inl heq1

/-- Under `IsLinearIVFOn F S` and `∀ x ∈ S, ¬ compStrictLe (F x) 0`, every interval `F x` (`x ∈ S`)
contains `0`. -/
theorem IsLinearIVFOn.zero_mem_of_not_compStrictLe_zero
    {F : E → NonemptyInterval ℝ} {S : Submodule ℝ E} (hF : IsLinearIVFOn F S)
    (h0 : ∀ x ∈ S, ¬ compStrictLe (F x) 0) {x : E} (hx : x ∈ S) :
    (0 : ℝ) ∈ F x := by
  rcases hF.eq_zero_or_incomparable_of_not_compStrictLe_zero h0 hx with heq | hinc
  · rw [heq]
    exact ⟨le_rfl, le_rfl⟩
  · rw [intervalsIncomparable_iff_endpoints] at hinc
    simp only [toProd_zero, Prod.fst_zero, Prod.snd_zero] at hinc
    rcases hinc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · linarith [(F x).fst_le_snd]
    · exact ⟨h1.le, h2.le⟩

/-- Second property of linear interval-valued functions: if `F` is linear on `S` and
`compLe (F x) 0` for all `x ∈ S`, then `F x = 0` for all `x ∈ S`. -/
theorem IsLinearIVFOn.eq_zero_of_compLe_zero
    {F : E → NonemptyInterval ℝ} {S : Submodule ℝ E} (hF : IsLinearIVFOn F S)
    (h0 : ∀ x ∈ S, compLe (F x) 0) {x : E} (hx : x ∈ S) :
    F x = 0 := by
  have h1 : compLe (F x) 0 := h0 x hx
  have h2 : compLe (-F x) 0 := by
    rw [← hF.map_neg hx]
    exact h0 (-x) (S.neg_mem hx)
  refine compLe_antisymm h1 ?_
  rw [compLe_def] at h2 ⊢
  simp only [fst_neg, snd_neg, toProd_zero, Prod.fst_zero, Prod.snd_zero] at h2 ⊢
  exact ⟨by linarith, by linarith⟩

theorem smul_mem_descentCone {G : E → NonemptyInterval ℝ} (hG : IsLinearIVF G) {d : E}
    (hd : d ∈ descentCone G) {t : ℝ} (ht : 0 < t) : t • d ∈ descentCone G := by
  rw [mem_descentCone_iff, hG.map_smul d t]
  simpa using compStrictLe_smul_of_pos ht hd

theorem smul_mem_strictDescentCone {G : E → NonemptyInterval ℝ} (hG : IsLinearIVF G) {d : E}
    (hd : d ∈ strictDescentCone G) {t : ℝ} (ht : 0 < t) : t • d ∈ strictDescentCone G := by
  rw [mem_strictDescentCone_iff, hG.map_smul d t]
  exact compLt_smul_zero_of_pos ht hd

/-- Cone of feasible directions of `S` at `x₀`: nonzero directions `d ≠ 0` such that
`x₀ + t • d ∈ S` for all `t ∈ (0, δ)` for some `δ > 0`. -/
def feasibleDirCone (S : Set E) (x₀ : E) : Set E :=
  {d : E | d ≠ 0 ∧ ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, x₀ + t • d ∈ S}

@[simp]
theorem mem_feasibleDirCone_iff (S : Set E) (x₀ d : E) :
    d ∈ feasibleDirCone S x₀ ↔ d ≠ 0 ∧ ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, x₀ + t • d ∈ S := by rfl

end ModuleReal

/-! ### Directional, Fréchet, and Hadamard derivatives -/

section NormedSpace

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- One-sided directional derivative of a normed-space-valued map `f : E → W` at `x` in direction
`h`: `lim_{t → 0+} t⁻¹ • (f (x + t • h) - f x) = L`. -/
def HasRightDirDerivAt {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    (f : E → W) (L : W) (x h : E) : Prop :=
  Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • h) - f x)) (𝓝[>] 0) (𝓝 L)

theorem hasRightDirDerivAt_def {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    (f : E → W) (L : W) (x h : E) :
    HasRightDirDerivAt f L x h ↔
      Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • h) - f x)) (𝓝[>] 0) (𝓝 L) := by rfl

/-- Hadamard directional limit of a normed-space-valued map `H : E → W` at `x` in direction `v`:
`lim_{(t, h) → (0+, v)} t⁻¹ • (H (x + t • h) - H x) = L`. -/
def HasVectorHadamardLimAt {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    (H : E → W) (L : W) (x v : E) : Prop :=
  Tendsto (fun p : ℝ × E ↦ p.1⁻¹ • (H (x + p.1 • p.2) - H x)) (𝓝[>] 0 ×ˢ 𝓝 v) (𝓝 L)

theorem hasVectorHadamardLimAt_def {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    (H : E → W) (L : W) (x v : E) :
    HasVectorHadamardLimAt H L x v ↔
      Tendsto (fun p : ℝ × E ↦ p.1⁻¹ • (H (x + p.1 • p.2) - H x)) (𝓝[>] 0 ×ˢ 𝓝 v) (𝓝 L) := by
  rfl

/-- Hadamard derivative of a vector-valued map `H : E → W` at `x` with continuous linear map
`A : E →L[ℝ] W`. -/
def HasVectorHadamardDerivAt {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    (H : E → W) (A : E →L[ℝ] W) (x : E) : Prop :=
  ∀ v : E, HasVectorHadamardLimAt H (A v) x v

theorem hasVectorHadamardDerivAt_def {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    (H : E → W) (A : E →L[ℝ] W) (x : E) :
    HasVectorHadamardDerivAt H A x ↔ ∀ v : E, HasVectorHadamardLimAt H (A v) x v := by rfl

/-- One-sided `gH`-directional derivative of an interval-valued function `F` at `x` in direction
`h`: `lim_{t → 0+} t⁻¹ • markovSub (F (x + t • h)) (F x) = L`. -/
def HasGHDirDerivAt (F : E → NonemptyInterval ℝ) (L : NonemptyInterval ℝ) (x h : E) : Prop :=
  Tendsto (fun t : ℝ ↦ t⁻¹ • markovSub (F (x + t • h)) (F x)) (𝓝[>] 0) (𝓝 L)

theorem hasGHDirDerivAt_def (F : E → NonemptyInterval ℝ) (L : NonemptyInterval ℝ) (x h : E) :
    HasGHDirDerivAt F L x h ↔
      Tendsto (fun t : ℝ ↦ t⁻¹ • markovSub (F (x + t • h)) (F x)) (𝓝[>] 0) (𝓝 L) := by rfl

/-- Generalized Hukuhara Gâteaux derivative of `F` at `x`: `G` is a `gH`-continuous linear IVF
whose value in every direction `h` is the `gH`-directional derivative of `F` at `x`. -/
def HasGHGateauxDerivAt (F : E → NonemptyInterval ℝ) (G : E → NonemptyInterval ℝ) (x : E) :
    Prop :=
  IsLinearIVF G ∧ Continuous G ∧ ∀ h : E, HasGHDirDerivAt F (G h) x h

theorem hasGHGateauxDerivAt_def (F : E → NonemptyInterval ℝ) (G : E → NonemptyInterval ℝ)
    (x : E) :
    HasGHGateauxDerivAt F G x ↔
      IsLinearIVF G ∧ Continuous G ∧ ∀ h : E, HasGHDirDerivAt F (G h) x h := by rfl

/-- Generalized Hukuhara Fréchet derivative of `F` at `x`: `G : E → NonemptyInterval ℝ` is a
`gH`-continuous linear IVF satisfying
`lim_{‖h‖ → 0} ‖markovSub (markovSub (F (x + h)) (F x)) (G h)‖ / ‖h‖ = 0`. -/
def HasGHFrechetDerivAt (F : E → NonemptyInterval ℝ) (G : E → NonemptyInterval ℝ) (x : E) :
    Prop :=
  IsLinearIVF G ∧ Continuous G ∧
    Tendsto (fun h : E ↦ ‖h‖⁻¹ * ‖markovSub (markovSub (F (x + h)) (F x)) (G h)‖)
      (𝓝[≠] 0) (𝓝 0)

theorem hasGHFrechetDerivAt_def (F : E → NonemptyInterval ℝ) (G : E → NonemptyInterval ℝ)
    (x : E) :
    HasGHFrechetDerivAt F G x ↔
      IsLinearIVF G ∧ Continuous G ∧
        Tendsto (fun h : E ↦ ‖h‖⁻¹ * ‖markovSub (markovSub (F (x + h)) (F x)) (G h)‖)
          (𝓝[≠] 0) (𝓝 0) := by rfl

/-- Generalized Hukuhara Fréchet differentiability of `F` at `x`. -/
def GHFrechetDifferentiableAt (F : E → NonemptyInterval ℝ) (x : E) : Prop :=
  ∃ G : E → NonemptyInterval ℝ, HasGHFrechetDerivAt F G x

theorem ghFrechetDifferentiableAt_def (F : E → NonemptyInterval ℝ) (x : E) :
    GHFrechetDifferentiableAt F x ↔ ∃ G : E → NonemptyInterval ℝ, HasGHFrechetDerivAt F G x := by
  rfl

/-- Directional `gH`-Hadamard limit (Hadamard semiderivative) of `F` at `x` in direction `v`:
`lim_{(t, h) → (0+, v)} t⁻¹ • markovSub (F (x + t • h)) (F x) = L`. -/
def HasGHHadamardLimAt (F : E → NonemptyInterval ℝ) (L : NonemptyInterval ℝ) (x v : E) : Prop :=
  Tendsto (fun p : ℝ × E ↦ p.1⁻¹ • markovSub (F (x + p.1 • p.2)) (F x)) (𝓝[>] 0 ×ˢ 𝓝 v) (𝓝 L)

theorem hasGHHadamardLimAt_def (F : E → NonemptyInterval ℝ) (L : NonemptyInterval ℝ) (x v : E) :
    HasGHHadamardLimAt F L x v ↔
      Tendsto (fun p : ℝ × E ↦ p.1⁻¹ • markovSub (F (x + p.1 • p.2)) (F x))
        (𝓝[>] 0 ×ˢ 𝓝 v) (𝓝 L) := by rfl

theorem HasGHHadamardLimAt.unique {F : E → NonemptyInterval ℝ} {L₁ L₂ : NonemptyInterval ℝ}
    {x v : E} (h₁ : HasGHHadamardLimAt F L₁ x v) (h₂ : HasGHHadamardLimAt F L₂ x v) :
    L₁ = L₂ := by
  have hne1 : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hne2 : (𝓝[>] (0 : ℝ) ×ˢ 𝓝 v).NeBot := Filter.prod_neBot.mpr ⟨hne1, inferInstance⟩
  exact tendsto_nhds_unique h₁ h₂

theorem HasGHHadamardLimAt.hasGHDirDerivAt {F : E → NonemptyInterval ℝ} {L : NonemptyInterval ℝ}
    {x v : E} (h : HasGHHadamardLimAt F L x v) : HasGHDirDerivAt F L x v := by
  have hmap : Tendsto (fun t : ℝ ↦ (t, v)) (𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝 v) :=
    tendsto_id.prodMk tendsto_const_nhds
  exact h.comp hmap

/-- Sequential characterization of the directional `gH`-Hadamard limit: `HasGHHadamardLimAt F L x v`
holds if and only if for every positive sequence `tₙ → 0` and every sequence `hₙ → v`,
`tₙ⁻¹ • markovSub (F (x + tₙ • hₙ)) (F x) → L`. -/
theorem hasGHHadamardLimAt_iff_seq (F : E → NonemptyInterval ℝ) (L : NonemptyInterval ℝ)
    (x v : E) :
    HasGHHadamardLimAt F L x v ↔
      ∀ (t : ℕ → ℝ) (h : ℕ → E), (∀ n, 0 < t n) → Tendsto t atTop (𝓝 0) →
        Tendsto h atTop (𝓝 v) →
        Tendsto (fun n ↦ (t n)⁻¹ • markovSub (F (x + t n • h n)) (F x)) atTop (𝓝 L) := by
  rw [hasGHHadamardLimAt_def, tendsto_iff_seq_tendsto]
  constructor
  · intro H t h htpos ht0 hhv
    have hp : Tendsto (fun n ↦ (t n, h n)) atTop (𝓝[>] 0 ×ˢ 𝓝 v) :=
      (tendsto_nhdsWithin_iff.mpr ⟨ht0, Eventually.of_forall htpos⟩).prodMk hhv
    exact H (fun n ↦ (t n, h n)) hp
  · intro H seq hseq
    rw [Filter.tendsto_prod_iff'] at hseq
    rcases tendsto_nhdsWithin_iff.mp hseq.1 with ⟨ht0, htpos⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp htpos
    have hshift := H (fun n ↦ (seq (n + N)).1) (fun n ↦ (seq (n + N)).2)
      (fun n ↦ hN (n + N) (Nat.le_add_left N n))
      (ht0.comp (tendsto_add_atTop_nat N))
      (hseq.2.comp (tendsto_add_atTop_nat N))
    exact (tendsto_add_atTop_iff_nat N).mp hshift

/-- Generalized Hukuhara Hadamard derivative of `F` at `x` along a linear subspace `S ≤ E`, where
directions and perturbations lie in `S`. -/
def HasGHHadamardDerivOnSubspace (F : E → NonemptyInterval ℝ) (G : E → NonemptyInterval ℝ)
    (S : Submodule ℝ E) (x : E) : Prop :=
  IsLinearIVFOn G S ∧ ∀ v ∈ S,
    Tendsto (fun p : ℝ × E ↦ p.1⁻¹ • markovSub (F (x + p.1 • p.2)) (F x))
      (𝓝[>] 0 ×ˢ 𝓝[S] v) (𝓝 (G v))

theorem hasGHHadamardDerivOnSubspace_def (F : E → NonemptyInterval ℝ) (G : E → NonemptyInterval ℝ)
    (S : Submodule ℝ E) (x : E) :
    HasGHHadamardDerivOnSubspace F G S x ↔
      IsLinearIVFOn G S ∧ ∀ v ∈ S,
        Tendsto (fun p : ℝ × E ↦ p.1⁻¹ • markovSub (F (x + p.1 • p.2)) (F x))
          (𝓝[>] 0 ×ˢ 𝓝[S] v) (𝓝 (G v)) := by rfl

/-- Generalized Hukuhara Hadamard derivative of `F` at `x`: `G : E → NonemptyInterval ℝ` is a
linear IVF and `HasGHHadamardLimAt F (G v) x v` holds for every direction `v : E`. -/
def HasGHHadamardDerivAt (F : E → NonemptyInterval ℝ) (G : E → NonemptyInterval ℝ) (x : E) :
    Prop :=
  IsLinearIVF G ∧ ∀ v : E, HasGHHadamardLimAt F (G v) x v

theorem hasGHHadamardDerivAt_def (F : E → NonemptyInterval ℝ) (G : E → NonemptyInterval ℝ)
    (x : E) :
    HasGHHadamardDerivAt F G x ↔ IsLinearIVF G ∧ ∀ v : E, HasGHHadamardLimAt F (G v) x v := by
  rfl

theorem hasGHHadamardDerivOnSubspace_top_iff (F G : E → NonemptyInterval ℝ) (x : E) :
    HasGHHadamardDerivOnSubspace F G ⊤ x ↔ HasGHHadamardDerivAt F G x := by
  simp [HasGHHadamardDerivOnSubspace, HasGHHadamardDerivAt, IsLinearIVF, HasGHHadamardLimAt]

theorem HasGHHadamardDerivAt.hasGHHadamardDerivOnSubspace {F G : E → NonemptyInterval ℝ} {x : E}
    (h : HasGHHadamardDerivAt F G x) (S : Submodule ℝ E) :
    HasGHHadamardDerivOnSubspace F G S x := by
  refine ⟨⟨fun y _ c ↦ h.1.1 y trivial c, fun y _ z _ ↦ h.1.2 y trivial z trivial⟩, fun v _ ↦ ?_⟩
  exact (h.2 v).mono_left (Filter.prod_mono le_rfl nhdsWithin_le_nhds)

theorem HasGHHadamardDerivAt.unique {F G₁ G₂ : E → NonemptyInterval ℝ} {x : E}
    (h₁ : HasGHHadamardDerivAt F G₁ x) (h₂ : HasGHHadamardDerivAt F G₂ x) : G₁ = G₂ :=
  funext fun v ↦ (h₁.2 v).unique (h₂.2 v)

/-- Generalized Hukuhara Hadamard differentiability of `F` at `x`. -/
def GHHadamardDifferentiableAt (F : E → NonemptyInterval ℝ) (x : E) : Prop :=
  ∃ G : E → NonemptyInterval ℝ, HasGHHadamardDerivAt F G x

theorem ghHadamardDifferentiableAt_def (F : E → NonemptyInterval ℝ) (x : E) :
    GHHadamardDifferentiableAt F x ↔
      ∃ G : E → NonemptyInterval ℝ, HasGHHadamardDerivAt F G x := by rfl

end NormedSpace

/-- Linear independence of a family of compact intervals: every finite
subfamily `{X i : i ∈ s}` satisfies `0 ∈ ∑ i ∈ s, c i • X i ↔ ∀ i ∈ s, c i = 0`. For a finite
index type `[Fintype ι]`, see `intervalsLinearIndependent_fintype_iff`. -/
def IntervalsLinearIndependent {ι : Type*} (X : ι → NonemptyInterval ℝ) : Prop :=
  ∀ (s : Finset ι) (c : ι → ℝ), (0 : ℝ) ∈ ∑ i ∈ s, c i • X i ↔ ∀ i ∈ s, c i = 0

theorem intervalsLinearIndependent_def {ι : Type*} (X : ι → NonemptyInterval ℝ) :
    IntervalsLinearIndependent X ↔
      ∀ (s : Finset ι) (c : ι → ℝ), (0 : ℝ) ∈ ∑ i ∈ s, c i • X i ↔ ∀ i ∈ s, c i = 0 := by
  rfl

theorem intervalsLinearIndependent_fintype_iff {ι : Type*} [Fintype ι]
    (X : ι → NonemptyInterval ℝ) :
    IntervalsLinearIndependent X ↔
      ∀ c : ι → ℝ, (0 : ℝ) ∈ ∑ i, c i • X i ↔ ∀ i, c i = 0 := by
  classical
  constructor
  · intro h c
    simpa using h Finset.univ c
  · intro h s c
    have hsum : (∑ i : ι, (if i ∈ s then c i else 0) • X i) = ∑ i ∈ s, c i • X i := by
      rw [← Finset.sum_subset (Finset.subset_univ s)]
      · exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
      · intro i _ hi
        simp [hi]
    rw [← hsum, h]
    exact ⟨fun hc i hi ↦ by simpa [hi] using hc i,
      fun hc i ↦ by by_cases hi : i ∈ s <;> simp [hi, hc i]⟩

end Papers.arxiv_2210_02852
