module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, "Concatenation of dishonest
   Feller processes, exit laws, and limit theorems on graphs", arXiv:2204.09354,
   https://arxiv.org/abs/2204.09354. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09354.ExitLaws

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Excessive Functions, Measurable Exit-Limit Representation, and Regular Feller Boundary

Formalizes Section 4 (, `konkusarchiv.tex`, ll. 578–610) of Adam Bobrowski,
*Concatenation of dishonest Feller processes, exit laws, and limit theorems on graphs*,
`arXiv:2204.09354v1`, under standard Lean axioms:

1. **Continuous excessive functions (`IsExcessive`, `\eqref{exces}`, `\eqref{edefef}`)**:
   nonnegative continuous functions `nad ≤ 1` satisfying `lam • R lam nad ≤ nad` for all `lam > 0`.
   Every nontrivial excessive function induces an exit law
   `excessiveExitLaw R nad lam := nad - lam • R lam nad`
   (`IsExcessive.isExitLaw_excessiveExitLaw`), and when `ker A = ⊥`, `nad` is uniquely determined
   by `excessiveExitLaw R nad lam` (`eq_of_excessiveExitLaw_eq_of_ker_eq_bot`).
2. **Bounded-measurable exit-law representation (`\eqref{defef}`, `\eqref{repra}`)**: on a
   compact Borel space `S`, the pointwise limit `exitLimit ℓ` of any exit law `ℓ` is Borel
   measurable and satisfies `ℓ lam x = exitLimit ℓ x - lam * ∫ y, exitLimit ℓ y ∂m` against any
   regular representing measure `m` of `f ↦ R lam f x`
   (`IsExitLaw.apply_eq_exitLimit_sub_integral`).
3. **Regular Feller exit boundaries (Definition 4.1 , `\eqref{repre}`)**:
   `IsFellerBoundaryFamily` and `HasRegularFellerBoundary` for `κ` exit points.

## Source correspondence

* Section 4, `\eqref{exces}`–`\eqref{edefef}` (ll. 579–587): `IsExcessive`, `excessiveExitLaw`,
  `IsExcessive.isExitLaw_excessiveExitLaw`.
* Section 4, `\eqref{defef}`–`\eqref{repra}` (ll. 589–594): `IsExitLaw.measurable_exitLimit`,
  `IsExitLaw.apply_eq_exitLimit_sub_integral`, `eq_of_excessiveExitLaw_eq_of_ker_eq_bot`.
* Definition 4.1, , `\eqref{repre}` (ll. 599–609): `IsFellerBoundaryFamily`,
  `HasRegularFellerBoundary`,
  `IsFellerBoundaryFamily.exists_isFellerBoundaryFamily_iff_ker_generator`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory TauCeti.Semigroups
open scoped NNReal Topology

namespace Papers.arxiv_2204_09354

/-! ### 1. Continuous excessive functions and induced exit laws -/

section ExcessiveAndBoundary

section Base

variable {S : Type*} [TopologicalSpace S]

/-- A function `nad : C(S, ℝ)` is **excessive** (for `R`) if `0 ≤ nad`, `nad ≤ 1`, and
`lam • R lam nad ≤ nad` for all `lam > 0`. -/
def IsExcessive (R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)) (nad : C(S, ℝ)) : Prop :=
  0 ≤ nad ∧ nad ≤ 1 ∧ ∀ lam : ℝ, 0 < lam → lam • R lam nad ≤ nad

/-- Definitional unfolding of `IsExcessive`. -/
theorem isExcessive_def (R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)) (nad : C(S, ℝ)) :
    IsExcessive R nad = (0 ≤ nad ∧ nad ≤ 1 ∧ ∀ lam : ℝ, 0 < lam → lam • R lam nad ≤ nad) := rfl

/-- Characterization of `IsExcessive`. -/
@[simp, grind =]
theorem isExcessive_iff {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {nad : C(S, ℝ)} :
    IsExcessive R nad ↔ 0 ≤ nad ∧ nad ≤ 1 ∧ ∀ lam : ℝ, 0 < lam → lam • R lam nad ≤ nad :=
  Iff.rfl

namespace IsExcessive

/-- Nonnegativity of an excessive function. -/
theorem nonneg {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {nad : C(S, ℝ)}
    (hnad : IsExcessive R nad) : 0 ≤ nad := hnad.1

/-- Upper bound `nad ≤ 1` for an excessive function. -/
theorem le_one {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {nad : C(S, ℝ)}
    (hnad : IsExcessive R nad) : nad ≤ 1 := hnad.2.1

/-- Super-median inequality `lam • R lam nad ≤ nad` for `lam > 0`. -/
theorem smul_resolvent_le {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {nad : C(S, ℝ)}
    (hnad : IsExcessive R nad) {lam : ℝ} (hlam : 0 < lam) : lam • R lam nad ≤ nad :=
  hnad.2.2 lam hlam

/-- The constant function `0` is excessive for every `R`. -/
theorem zero (R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)) : IsExcessive R 0 :=
  ⟨le_rfl, ContinuousMap.le_one_iff.mpr fun _ ↦ zero_le_one, fun _ _ ↦ by simp⟩

end IsExcessive

/-- The constant function `1` is excessive for every Feller resolvent `R`. -/
theorem IsFellerResolvent.isExcessive_one
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hR : IsFellerResolvent R) : IsExcessive R 1 :=
  ⟨ContinuousMap.zero_le_iff.mpr fun _ ↦ zero_le_one, le_rfl,
    fun _ hlam ↦ hR.smul_apply_one_le hlam⟩

/-- The exit-law transform `nad - lam • R lam nad` attached to an excessive function `nad`. -/
def excessiveExitLaw (R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)) (nad : C(S, ℝ)) (lam : ℝ) : C(S, ℝ) :=
  nad - lam • R lam nad

/-- Definitional unfolding of `excessiveExitLaw`. -/
theorem excessiveExitLaw_def (R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)) (nad : C(S, ℝ)) (lam : ℝ) :
    excessiveExitLaw R nad lam = nad - lam • R lam nad := rfl

/-- Pointwise evaluation formula for `excessiveExitLaw`. -/
@[simp]
theorem excessiveExitLaw_apply (R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)) (nad : C(S, ℝ)) (lam : ℝ)
    (x : S) :
    excessiveExitLaw R nad lam x = nad x - lam * R lam nad x := by simp [excessiveExitLaw_def]

/-- `excessiveExitLaw R 1` equals `lifetimeExitLaw R`. -/
@[simp]
theorem excessiveExitLaw_one (R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)) :
    excessiveExitLaw R 1 = lifetimeExitLaw R := rfl

/-- Summation identity: if `∑ j ∈ s, nad j = 1`, then
`∑ j ∈ s, excessiveExitLaw R (nad j) lam = lifetimeExitLaw R lam`. -/
theorem sum_excessiveExitLaw_eq_lifetimeExitLaw {ι : Type*}
    (R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)) (s : Finset ι) (nad : ι → C(S, ℝ))
    (hsum : ∑ j ∈ s, nad j = 1) (lam : ℝ) :
    ∑ j ∈ s, excessiveExitLaw R (nad j) lam = lifetimeExitLaw R lam := by
  simp only [excessiveExitLaw_def, Finset.sum_sub_distrib, hsum, ← Finset.smul_sum, ← map_sum,
    lifetimeExitLaw_def]

/-- Uniqueness of excessive representation when `R` has no nonzero `lam • R lam`-fixed points:
if `excessiveExitLaw R nad₁ lam = excessiveExitLaw R nad₂ lam` for some `lam > 0`, then
`nad₁ = nad₂`. -/
theorem eq_of_excessiveExitLaw_eq
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)}
    (hker : ∀ f : C(S, ℝ), (∃ lam : ℝ, 0 < lam ∧ lam • R lam f = f) → f = 0)
    {nad₁ nad₂ : C(S, ℝ)} {lam : ℝ} (hlam : 0 < lam)
    (heq : excessiveExitLaw R nad₁ lam = excessiveExitLaw R nad₂ lam) : nad₁ = nad₂ := by
  have hfix : lam • R lam (nad₁ - nad₂) = nad₁ - nad₂ := by
    rw [map_sub, smul_sub]
    have heq' : nad₁ - lam • R lam nad₁ = nad₂ - lam • R lam nad₂ := heq
    exact (sub_eq_sub_iff_sub_eq_sub.mp heq').symm
  exact sub_eq_zero.mp (hker (nad₁ - nad₂) ⟨lam, hlam, hfix⟩)

/-! ### 2. Regular Feller exit boundaries -/

/-- A family `nad : Fin κ → C(S, ℝ)` forms a **regular Feller exit boundary** for `R` if `R`
has no nonzero fixed points `lam • R lam f = f`, each `nad j` is a nontrivial excessive function,
and `∑ j, nad j = 1`. -/
def IsFellerBoundaryFamily (R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)) {κ : ℕ}
    (nad : Fin κ → C(S, ℝ)) : Prop :=
  (∀ f : C(S, ℝ), (∃ lam : ℝ, 0 < lam ∧ lam • R lam f = f) → f = 0) ∧
    (∀ j : Fin κ, IsExcessive R (nad j)) ∧
    (∀ j : Fin κ, ∃ lam : ℝ, 0 < lam ∧ lam • R lam (nad j) ≠ nad j) ∧
    ∑ j : Fin κ, nad j = 1

/-- Definitional unfolding of `IsFellerBoundaryFamily`. -/
theorem isFellerBoundaryFamily_def (R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)) {κ : ℕ}
    (nad : Fin κ → C(S, ℝ)) :
    IsFellerBoundaryFamily R nad =
      ((∀ f : C(S, ℝ), (∃ lam : ℝ, 0 < lam ∧ lam • R lam f = f) → f = 0) ∧
        (∀ j : Fin κ, IsExcessive R (nad j)) ∧
        (∀ j : Fin κ, ∃ lam : ℝ, 0 < lam ∧ lam • R lam (nad j) ≠ nad j) ∧
        ∑ j : Fin κ, nad j = 1) := rfl

/-- Characterization of `IsFellerBoundaryFamily`. -/
@[simp, grind =]
theorem isFellerBoundaryFamily_iff {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {κ : ℕ}
    {nad : Fin κ → C(S, ℝ)} :
    IsFellerBoundaryFamily R nad ↔
      (∀ f : C(S, ℝ), (∃ lam : ℝ, 0 < lam ∧ lam • R lam f = f) → f = 0) ∧
        (∀ j : Fin κ, IsExcessive R (nad j)) ∧
        (∀ j : Fin κ, ∃ lam : ℝ, 0 < lam ∧ lam • R lam (nad j) ≠ nad j) ∧
        ∑ j : Fin κ, nad j = 1 := Iff.rfl

/-- `R` **has a regular Feller boundary with `κ` exit points** if there exists a family
`nad : Fin κ → C(S, ℝ)` satisfying `IsFellerBoundaryFamily R nad`. -/
def HasRegularFellerBoundary (R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)) (κ : ℕ) : Prop :=
  ∃ nad : Fin κ → C(S, ℝ), IsFellerBoundaryFamily R nad

/-- Definitional unfolding of `HasRegularFellerBoundary`. -/
theorem hasRegularFellerBoundary_def (R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)) (κ : ℕ) :
    HasRegularFellerBoundary R κ = ∃ nad : Fin κ → C(S, ℝ), IsFellerBoundaryFamily R nad := rfl

/-- Characterization of `HasRegularFellerBoundary`. -/
@[simp, grind =]
theorem hasRegularFellerBoundary_iff {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {κ : ℕ} :
    HasRegularFellerBoundary R κ ↔ ∃ nad : Fin κ → C(S, ℝ), IsFellerBoundaryFamily R nad :=
  Iff.rfl

namespace IsFellerBoundaryFamily

/-- Fixed-point triviality extracted from `IsFellerBoundaryFamily`. -/
theorem eq_zero_of_exists_smul_resolvent_eq {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {κ : ℕ}
    {nad : Fin κ → C(S, ℝ)} (hfb : IsFellerBoundaryFamily R nad) {f : C(S, ℝ)}
    (hf : ∃ lam : ℝ, 0 < lam ∧ lam • R lam f = f) : f = 0 := hfb.1 f hf

/-- Every gate function `nad j` of a regular Feller boundary is excessive. -/
theorem isExcessive {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {κ : ℕ}
    {nad : Fin κ → C(S, ℝ)} (hfb : IsFellerBoundaryFamily R nad) (j : Fin κ) :
    IsExcessive R (nad j) := hfb.2.1 j

/-- Every gate function `nad j` is nontrivial. -/
theorem exists_smul_resolvent_ne {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {κ : ℕ}
    {nad : Fin κ → C(S, ℝ)} (hfb : IsFellerBoundaryFamily R nad) (j : Fin κ) :
    ∃ lam : ℝ, 0 < lam ∧ lam • R lam (nad j) ≠ nad j := hfb.2.2.1 j

/-- The gate functions sum to `1`. -/
theorem sum_eq_one {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {κ : ℕ}
    {nad : Fin κ → C(S, ℝ)} (hfb : IsFellerBoundaryFamily R nad) :
    ∑ j : Fin κ, nad j = 1 := hfb.2.2.2

/-- Partition of the lifetime exit law into gate exit laws. -/
theorem sum_excessiveExitLaw_eq_lifetimeExitLaw {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {κ : ℕ}
    {nad : Fin κ → C(S, ℝ)} (hfb : IsFellerBoundaryFamily R nad) (lam : ℝ) :
    ∑ j : Fin κ, excessiveExitLaw R (nad j) lam = lifetimeExitLaw R lam :=
  Papers.arxiv_2204_09354.sum_excessiveExitLaw_eq_lifetimeExitLaw R Finset.univ nad
    hfb.sum_eq_one lam

/-- On a nonempty space `S`, a regular Feller boundary must have `0 < κ`. -/
theorem pos_of_nonempty [Nonempty S] {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {κ : ℕ}
    {nad : Fin κ → C(S, ℝ)} (hfb : IsFellerBoundaryFamily R nad) : 0 < κ := by
  by_contra h0
  have hκ : κ = 0 := Nat.eq_zero_of_not_pos h0
  subst hκ
  have hsum := hfb.sum_eq_one
  rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
  have h01 := congrArg (fun g : C(S, ℝ) ↦ g (Classical.arbitrary S)) hsum
  simp at h01

/-- On a nonempty space `S`, any resolvent admitting a regular Feller boundary is
non-conservative. -/
theorem not_isConservative [Nonempty S] {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {κ : ℕ}
    {nad : Fin κ → C(S, ℝ)} (hfb : IsFellerBoundaryFamily R nad) :
    ¬ IsFellerResolvent.isConservative R := fun hcons ↦ by
  have h1 := hfb.eq_zero_of_exists_smul_resolvent_eq (f := 1) ⟨1, one_pos, hcons 1 one_pos⟩
  have h01 := congrArg (fun g : C(S, ℝ) ↦ g (Classical.arbitrary S)) h1
  simp at h01

end IsFellerBoundaryFamily

end Base

section Compact

variable {S : Type*} [TopologicalSpace S] [CompactSpace S]

/-- **Equation `\eqref{edefef}`**: every nontrivial excessive function `nad` produces an exit law
`excessiveExitLaw R nad`. -/
theorem IsExcessive.isExitLaw_excessiveExitLaw
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {nad : C(S, ℝ)}
    (hnad : IsExcessive R nad) (hR : IsFellerResolvent R)
    (hnontriv : ∃ lam : ℝ, 0 < lam ∧ lam • R lam nad ≠ nad) :
    IsExitLaw R (excessiveExitLaw R nad) :=
  IsFellerResolvent.isExitLaw_sub_smul hR hnad.nonneg hnad.le_one
    (fun _ hlam ↦ hnad.smul_resolvent_le hlam)
    hnontriv

/-- Each component of a regular Feller boundary gives an exit law. -/
theorem IsFellerBoundaryFamily.isExitLaw_excessiveExitLaw
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {κ : ℕ} {nad : Fin κ → C(S, ℝ)}
    (hfb : IsFellerBoundaryFamily R nad) (hR : IsFellerResolvent R) (j : Fin κ) :
    IsExitLaw R (excessiveExitLaw R (nad j)) :=
  (hfb.isExcessive j).isExitLaw_excessiveExitLaw hR (hfb.exists_smul_resolvent_ne j)

/-- Uniqueness of excessive representation in terms of
`T.toStronglyContinuousSemigroup.generator.ker = ⊥`. -/
theorem eq_of_excessiveExitLaw_eq_of_ker_eq_bot
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {T : ContractionSemigroup C(S, ℝ)}
    (hTR : ∀ lam : ℝ, 0 < lam → T.resolventFun lam = R lam)
    (hker : T.toStronglyContinuousSemigroup.generator.ker = ⊥)
    {nad₁ nad₂ : C(S, ℝ)} {lam : ℝ} (hlam : 0 < lam)
    (heq : excessiveExitLaw R nad₁ lam = excessiveExitLaw R nad₂ lam) : nad₁ = nad₂ :=
  eq_of_excessiveExitLaw_eq ((fixedPoint_eq_zero_iff_ker_eq_bot hTR).mpr hker) hlam heq

/-- Generator-kernel equivalence for `IsFellerBoundaryFamily`. -/
theorem IsFellerBoundaryFamily.exists_isFellerBoundaryFamily_iff_ker_generator
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {T : ContractionSemigroup C(S, ℝ)}
    (hTR : ∀ lam : ℝ, 0 < lam → T.resolventFun lam = R lam) (κ : ℕ) :
    (∃ nad : Fin κ → C(S, ℝ), IsFellerBoundaryFamily R nad) ↔
      T.toStronglyContinuousSemigroup.generator.ker = ⊥ ∧
        ∃ nad : Fin κ → C(S, ℝ),
          (∀ j : Fin κ, IsExcessive R (nad j)) ∧
          (∀ j : Fin κ, ∃ lam : ℝ, 0 < lam ∧ lam • R lam (nad j) ≠ nad j) ∧
          ∑ j : Fin κ, nad j = 1 := by
  rw [← fixedPoint_eq_zero_iff_ker_eq_bot hTR]
  exact ⟨fun ⟨nad, h1, h2, h3, h4⟩ ↦ ⟨h1, nad, h2, h3, h4⟩,
    fun ⟨h1, nad, h2, h3, h4⟩ ↦ ⟨nad, h1, h2, h3, h4⟩⟩

/-- Generator `LinearMap.ker`-form equivalence for `HasRegularFellerBoundary`. -/
theorem hasRegularFellerBoundary_iff_toFun_ker_generator
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {T : ContractionSemigroup C(S, ℝ)}
    (hTR : ∀ lam : ℝ, 0 < lam → T.resolventFun lam = R lam) (κ : ℕ) :
    HasRegularFellerBoundary R κ ↔
      LinearMap.ker T.toStronglyContinuousSemigroup.generator.toFun = ⊥ ∧
        ∃ nad : Fin κ → C(S, ℝ),
          (∀ j : Fin κ, IsExcessive R (nad j)) ∧
          (∀ j : Fin κ, ∃ lam : ℝ, 0 < lam ∧ lam • R lam (nad j) ≠ nad j) ∧
          ∑ j : Fin κ, nad j = 1 := by
  rw [hasRegularFellerBoundary_iff,
    IsFellerBoundaryFamily.exists_isFellerBoundaryFamily_iff_ker_generator hTR κ,
    ← fixedPoint_eq_zero_iff_ker_eq_bot hTR,
    fixedPoint_eq_zero_iff_toFun_ker_eq_bot hTR]

/-! ### 3. Bounded-measurable limit representation for general exit laws -/

section HausdorffBorel

variable [MeasurableSpace S] [BorelSpace S]

/-- For an exit law `ℓ`, the pointwise limit `exitLimit ℓ` is Borel measurable on `S`. -/
theorem IsExitLaw.measurable_exitLimit
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)} (hℓ : IsExitLaw R ℓ) :
    Measurable (exitLimit ℓ) := by
  let mu : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hmu_tend : Tendsto mu atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n ↦ div_pos one_pos (by positivity)⟩
  refine measurable_of_tendsto_metrizable
    (f := fun n : ℕ ↦ fun x : S ↦ ℓ (mu n) x)
    (fun n ↦ (ℓ (mu n)).continuous.measurable)
    (tendsto_pi_nhds.mpr fun x ↦ (hℓ.tendsto_exitLimit x).comp hmu_tend)

/-- **Equation `\eqref{repra}`**: for an exit law `ℓ` and any regular representing measure `m` of
`f ↦ R lam f x` (`lam > 0`), `ℓ lam x = exitLimit ℓ x - lam * ∫ y, exitLimit ℓ y ∂m`. -/
theorem IsExitLaw.apply_eq_exitLimit_sub_integral
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hℓ : IsExitLaw R ℓ) (hR : IsFellerResolvent R) {lam : ℝ} (hlam : 0 < lam) {x : S}
    {m : Measure S} (hm_reg : m.Regular) (hm : ∀ f : C(S, ℝ), R lam f x = ∫ y, f y ∂m) :
    ℓ lam x = exitLimit ℓ x - lam * ∫ y, exitLimit ℓ y ∂m := by
  have : IsFiniteMeasure m := inferInstance
  let mu : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hmu_pos : ∀ n : ℕ, 0 < mu n := fun n ↦ div_pos one_pos (by positivity)
  have hmu_zero : Tendsto mu atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hmu_within : Tendsto mu atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hmu_zero, Eventually.of_forall hmu_pos⟩
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (fun y : S ↦ ℓ (mu n) y) m := fun n ↦
    (ℓ (mu n)).continuous.aestronglyMeasurable
  have hF_bound : ∀ n : ℕ, ∀ᵐ y ∂m, ‖ℓ (mu n) y‖ ≤ (1 : ℝ) := fun n ↦
    Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hℓ.apply_nonneg (hmu_pos n) y)]
      exact (hℓ.apply_le_exitLimit hR y (hmu_pos n)).trans (hℓ.exitLimit_le_one y)
  have hF_lim : ∀ᵐ y ∂m, Tendsto (fun n : ℕ ↦ ℓ (mu n) y) atTop (𝓝 (exitLimit ℓ y)) :=
    Eventually.of_forall fun y ↦ (hℓ.tendsto_exitLimit y).comp hmu_within
  have hint_tend : Tendsto (fun n : ℕ ↦ ∫ y, ℓ (mu n) y ∂m) atTop
      (𝓝 (∫ y, exitLimit ℓ y ∂m)) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      hF_meas (integrable_const (1 : ℝ)) hF_bound hF_lim
  have h_eq_seq : ∀ n : ℕ,
      (lam - mu n) * ∫ y, ℓ (mu n) y ∂m = ℓ (mu n) x - ℓ lam x := fun n ↦ by
    rw [← hm (ℓ (mu n))]
    simpa only [ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul] using
      congrArg (fun g : C(S, ℝ) ↦ g x) (hℓ.exit_eq hlam (hmu_pos n))
  have hlhs : Tendsto (fun n : ℕ ↦ (lam - mu n) * ∫ y, ℓ (mu n) y ∂m) atTop
      (𝓝 (lam * ∫ y, exitLimit ℓ y ∂m)) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hmu_zero).mul hint_tend
  have hrhs : Tendsto (fun n : ℕ ↦ ℓ (mu n) x - ℓ lam x) atTop
      (𝓝 (exitLimit ℓ x - ℓ lam x)) :=
    ((hℓ.tendsto_exitLimit x).comp hmu_within).sub tendsto_const_nhds
  have hlim_eq : lam * ∫ y, exitLimit ℓ y ∂m = exitLimit ℓ x - ℓ lam x :=
    tendsto_nhds_unique hlhs (hrhs.congr' (Eventually.of_forall fun n ↦ (h_eq_seq n).symm))
  linarith

/-- Nonnegativity consequence of `\eqref{repra}`: `lam * ∫ y, exitLimit ℓ y ∂m ≤ exitLimit ℓ x`. -/
theorem IsExitLaw.mul_integral_exitLimit_le
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hℓ : IsExitLaw R ℓ) (hR : IsFellerResolvent R) {lam : ℝ} (hlam : 0 < lam) {x : S}
    {m : Measure S} (hm_reg : m.Regular) (hm : ∀ f : C(S, ℝ), R lam f x = ∫ y, f y ∂m) :
    lam * ∫ y, exitLimit ℓ y ∂m ≤ exitLimit ℓ x := by
  have hrep := hℓ.apply_eq_exitLimit_sub_integral hR hlam hm_reg hm
  have hnn := hℓ.apply_nonneg hlam x
  linarith

end HausdorffBorel

end Compact

end ExcessiveAndBoundary

/-! ### 4. Domain-authentic positive and negative boundary witnesses -/

section Witnesses

/-- **Positive `κ = 1` boundary witness on `Set.Icc (0 : ℝ) 1`**: the killed identity semigroup
admits a regular Feller boundary with `1` exit point. -/
theorem exists_killed_Icc_regularFellerBoundary_one :
    let S := Set.Icc (0 : ℝ) 1
    let R := (killedIdentitySemigroup S).resolventFun
    IsFellerResolvent R ∧ HasRegularFellerBoundary R 1 := by
  intro S R
  have hF : IsFellerSemigroupC (killedIdentitySemigroup S) :=
    isFellerSemigroupC_killedIdentitySemigroup S
  have hR : IsFellerResolvent R := IsFellerResolvent.of_semigroup hF
  have x₀ : S := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hfb : HasRegularFellerBoundary R 1 := by
    refine ⟨fun _ ↦ 1, fun _ hf ↦ eq_zero_of_smul_resolventFun_killedIdentitySemigroup S hf,
      fun _ ↦ (IsFellerResolvent.isExcessive_one hR), fun _ ↦ ⟨1, one_pos, ?_⟩, by simp⟩
    dsimp only [R]
    rw [resolventFun_killedIdentitySemigroup S one_pos]
    intro h
    have hval := congrArg (fun g : C(S, ℝ) ↦ g x₀) h
    simp at hval
  exact ⟨hR, hfb⟩

/-- **Positive `κ = 2` boundary witness on `Bool`**: the killed identity semigroup on `Bool`
admits a regular Feller boundary with `2` exit points `nad 0 = 1_{true}` and `nad 1 = 1_{false}`,
whose excessive exit laws are genuine exit laws summing to `lifetimeExitLaw`. -/
theorem exists_killed_bool_regularFellerBoundary_two :
    let R := (killedIdentitySemigroup Bool).resolventFun
    let fTrue : C(Bool, ℝ) := ⟨fun b ↦ if b then 1 else 0, continuous_of_discreteTopology⟩
    let fFalse : C(Bool, ℝ) := ⟨fun b ↦ if b then 0 else 1, continuous_of_discreteTopology⟩
    let nad : Fin 2 → C(Bool, ℝ) := ![fTrue, fFalse]
    IsFellerResolvent R ∧
      IsFellerBoundaryFamily R nad ∧
      HasRegularFellerBoundary R 2 ∧
      (∀ j : Fin 2, IsExitLaw R (excessiveExitLaw R (nad j))) ∧
      (∀ lam : ℝ, ∑ j : Fin 2, excessiveExitLaw R (nad j) lam = lifetimeExitLaw R lam) := by
  intro R fTrue fFalse nad
  have hF : IsFellerSemigroupC (killedIdentitySemigroup Bool) :=
    isFellerSemigroupC_killedIdentitySemigroup Bool
  have hR : IsFellerResolvent R := IsFellerResolvent.of_semigroup hF
  have hex : ∀ j : Fin 2, IsExcessive R (nad j) := by
    intro j
    rw [isExcessive_iff]
    refine ⟨ContinuousMap.zero_le_iff.mpr fun b ↦ ?_,
      ContinuousMap.le_one_iff.mpr fun b ↦ ?_, fun lam hlam ↦ ?_⟩
    · fin_cases j <;> cases b <;> simp [nad, fTrue, fFalse]
    · fin_cases j <;> cases b <;> simp [nad, fTrue, fFalse]
    · dsimp only [R]
      rw [resolventFun_killedIdentitySemigroup Bool hlam, smul_apply,
        ContinuousLinearMap.id_apply, smul_smul]
      refine ContinuousMap.le_def.mpr fun b ↦ ?_
      rw [ContinuousMap.smul_apply, smul_eq_mul]
      have hfrac : lam * (lam + 1)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith
      have hnn : 0 ≤ nad j b := by fin_cases j <;> cases b <;> simp [nad, fTrue, fFalse]
      exact mul_le_of_le_one_left hnn hfrac
  have hnt : ∀ j : Fin 2, ∃ lam : ℝ, 0 < lam ∧ lam • R lam (nad j) ≠ nad j := fun j ↦ by
    refine ⟨1, one_pos, fun heq ↦ ?_⟩
    dsimp only [R] at heq
    rw [resolventFun_killedIdentitySemigroup Bool one_pos] at heq
    fin_cases j
    · have ht := congrArg (fun g : C(Bool, ℝ) ↦ g true) heq
      simp [nad, fTrue] at ht
    · have hf := congrArg (fun g : C(Bool, ℝ) ↦ g false) heq
      simp [nad, fFalse] at hf
  have hsum : ∑ j : Fin 2, nad j = 1 := by
    ext b; rw [Fin.sum_univ_two]; cases b <;> simp [nad, fTrue, fFalse]
  have hfb : IsFellerBoundaryFamily R nad :=
    ⟨fun _ hf ↦ eq_zero_of_smul_resolventFun_killedIdentitySemigroup Bool hf, hex, hnt, hsum⟩
  exact ⟨hR, hfb, ⟨nad, hfb⟩, fun j ↦ hfb.isExitLaw_excessiveExitLaw hR j,
    fun lam ↦ hfb.sum_excessiveExitLaw_eq_lifetimeExitLaw lam⟩

/-- **Negative boundary witness (`boolFlipGenerator`)**: the Markov flip semigroup `T` on
`C(Bool, ℝ)` is conservative, so `lifetimeExitLaw R = 0` on `(0, ∞)` (hence not an `IsExitLaw`),
its generator kernel is nontrivial (`1 ∈ A.ker`), and `T.resolventFun` admits no regular Feller
boundary for any `κ : ℕ`. -/
theorem exists_boolFlip_negative_boundary_witness :
    ∃ T : ContractionSemigroup C(Bool, ℝ),
      let R := T.resolventFun
      let A := T.toStronglyContinuousSemigroup.generator
      IsFellerResolvent R ∧
      IsFellerResolvent.isConservative R ∧
      (∀ lam : ℝ, 0 < lam → lifetimeExitLaw R lam = 0) ∧
      ¬ IsExitLaw R (lifetimeExitLaw R) ∧
      (1 : C(Bool, ℝ)) ∈ A.ker ∧
      A.ker ≠ ⊥ ∧
      LinearMap.ker A.toFun ≠ ⊥ ∧
      ∀ κ : ℕ, ¬ HasRegularFellerBoundary R κ := by
  obtain ⟨T, hT, -, hcons, -⟩ := exists_boolFlip_conservative_fellerSemigroupC
  refine ⟨T, ?_⟩
  dsimp only
  have hR : IsFellerResolvent T.resolventFun := IsFellerResolvent.of_semigroup hT
  have hRcons : IsFellerResolvent.isConservative T.resolventFun :=
    (isConservative_iff_isConservative_resolventFun T).mp hcons
  have hlife : ∀ lam : ℝ, 0 < lam → lifetimeExitLaw T.resolventFun lam = 0 := fun lam hlam ↦ by
    rw [lifetimeExitLaw_def, hRcons lam hlam, sub_self]
  have hnot_exit : ¬ IsExitLaw T.resolventFun (lifetimeExitLaw T.resolventFun) := fun hex ↦ by
    obtain ⟨lam, hlam, hne⟩ := hex.exists_ne_zero
    exact hne (hlife lam hlam)
  obtain ⟨h1dom, hA1⟩ := (isConservative_iff_mem_domain_generator_eq_zero T).mp hcons
  have h1ker : (1 : C(Bool, ℝ)) ∈ T.toStronglyContinuousSemigroup.generator.ker :=
    LinearPMap.mem_ker_iff.mpr ⟨⟨1, h1dom⟩, rfl, hA1⟩
  have h1ne : (1 : C(Bool, ℝ)) ≠ 0 := fun h0 ↦ by
    have ht := congrArg (fun g : C(Bool, ℝ) ↦ g true) h0
    simp at ht
  have hker_ne : T.toStronglyContinuousSemigroup.generator.ker ≠ ⊥ := fun hbot ↦ by
    rw [hbot] at h1ker
    exact h1ne ((Submodule.mem_bot ℝ).mp h1ker)
  have htoFun_ne : LinearMap.ker T.toStronglyContinuousSemigroup.generator.toFun ≠ ⊥ :=
    fun hbot ↦ hker_ne ((fixedPoint_eq_zero_iff_ker_eq_bot (fun _ _ ↦ rfl)).mp
      ((fixedPoint_eq_zero_iff_toFun_ker_eq_bot (fun _ _ ↦ rfl)).mpr hbot))
  exact ⟨hR, hRcons, hlife, hnot_exit, h1ker, hker_ne, htoFun_ne,
    fun κ ⟨nad, hfb⟩ ↦ hfb.not_isConservative hRcons⟩

end Witnesses

end Papers.arxiv_2204_09354

end
