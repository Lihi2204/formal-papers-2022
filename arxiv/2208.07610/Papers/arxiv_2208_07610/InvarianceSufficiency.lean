module

/- Source paper attribution (adapted work):
Muriel Felipe Pérez-Ortiz, Tyron Lardy, Rianne de Heide, Peter D. Grünwald,
"E-statistics, group invariance and anytime valid testing",
arXiv:2208.07610 (https://arxiv.org/abs/2208.07610, DOI: https://doi.org/10.1214/24-aos2394).
Copyright © 2022–2024 the authors. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
Provided without warranty (CC BY 4.0 Section 5). Adapted as an AI-generated Lean 4 formalization;
no endorsement by the authors is implied. -/

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Invariance, Finite-Group Wijsman Duality, and C. Stein's Sufficiency Theorem

This module formalizes the group-invariance, finite-group Wijsman and KL-minimization duality, and
invariance-versus-sufficiency results from Pérez-Ortiz, Lardy, de Heide, and Grünwald
(arXiv:2208.07610):

1. **Maximal invariants, invariant models, and orbit reparametrization**:
   `Papers.«arxiv-2208.07610».IsMaximalInvariant` and its universal factorization property,
   orbit-quotient realization via `MulAction.orbitRel.Quotient`,
   `Papers.«arxiv-2208.07610».IsInvariantModel`, dependence of the law of any invariant statistic on
   a maximal invariant parameter, and free-action orbit reparametrization by the group `G`.
2. **Finite-group Wijsman representation and KL minimization duality**:
   uniform and general prior mixtures `Papers.«arxiv-2208.07610».finiteGroupMixture` and
   `Papers.«arxiv-2208.07610».finiteGroupUnifMixture` over a finite group `G`, invariance of the
   mixture density ratio, the finite-group Wijsman theorem identifying the maximal-invariant
   likelihood ratio with the ratio of uniform-mixture densities, equality of Kullback–Leibler
   divergences between the uniform mixtures and the maximal-invariant pushforwards, and attainment
   of the minimum KL divergence over all pairs of priors at the uniform prior.
3. **Sufficient statistics, Fisher–Neyman factorization, and C. Stein's theorem**:
   `Papers.«arxiv-2208.07610».HasFactorization` (Fisher–Neyman factorization) and
   `Papers.«arxiv-2208.07610».IsLikelihoodRatioSufficient`, proof that Fisher–Neyman factorization
   implies likelihood-ratio sufficiency, invariance of `InformationTheory.klDiv` under
   likelihood-ratio sufficient transformations, and C. Stein's theorem establishing invariant
   sufficiency of the maximal invariant of an equivariant sufficient statistic together with
   equality of KL divergences and a.e. equality of maximal-invariant likelihood ratios.
4. **Concrete intended-domain witness**:
   sign-flip action of `ℤˣ` on `ℝ × ℝ`, verifying maximal invariance, model invariance, the
   finite-group Wijsman identity, strictly positive KL minimization equality, and C. Stein's
   invariant sufficiency theorem.

## Main declarations

- `Papers.«arxiv-2208.07610».IsMaximalInvariant`,
  `Papers.«arxiv-2208.07610».isMaximalInvariant_def`,
  `Papers.«arxiv-2208.07610».isMaximalInvariant_iff`,
  `Papers.«arxiv-2208.07610».IsMaximalInvariant.factors`,
  `Papers.«arxiv-2208.07610».isMaximalInvariant_quotientMk`.
- `Papers.«arxiv-2208.07610».IsInvariantModel`, `Papers.«arxiv-2208.07610».isInvariantModel_def`,
  `Papers.«arxiv-2208.07610».isInvariantModel_iff`,
  `Papers.«arxiv-2208.07610».isInvariantModel_iff_measure_image`,
  `Papers.«arxiv-2208.07610».IsInvariantModel.map_eq_of_maximalInvariant_eq`,
  `Papers.«arxiv-2208.07610».orbitReparam_bijective`,
  `Papers.«arxiv-2208.07610».IsInvariantModel.orbitReparam_eq_map`,
  `Papers.«arxiv-2208.07610».IsInvariantModel.density_smul_ae`.
- `Papers.«arxiv-2208.07610».finiteGroupMixture`,
  `Papers.«arxiv-2208.07610».finiteGroupUnifMixture`,
  `Papers.«arxiv-2208.07610».finiteGroupMixture_def`,
  `Papers.«arxiv-2208.07610».finiteGroupUnifMixture_def`,
  `Papers.«arxiv-2208.07610».finiteGroupMixture_map_invariant`,
  `Papers.«arxiv-2208.07610».finiteGroup_wijsman_rnDeriv`,
  `Papers.«arxiv-2208.07610».finiteGroup_klDiv_unifMixture_eq_map`,
  `Papers.«arxiv-2208.07610».finiteGroup_klDiv_map_le_mixture`,
  `Papers.«arxiv-2208.07610».finiteGroup_klDiv_min_attained_unif`.
- `Papers.«arxiv-2208.07610».HasFactorization`, `Papers.«arxiv-2208.07610».hasFactorization_def`,
  `Papers.«arxiv-2208.07610».hasFactorization_iff`,
  `Papers.«arxiv-2208.07610».IsLikelihoodRatioSufficient`,
  `Papers.«arxiv-2208.07610».isLikelihoodRatioSufficient_def`,
  `Papers.«arxiv-2208.07610».isLikelihoodRatioSufficient_iff`,
  `Papers.«arxiv-2208.07610».HasFactorization.isLikelihoodRatioSufficient`,
  `Papers.«arxiv-2208.07610».klDiv_map_eq_of_rnDeriv_ae_eq`.
- `Papers.«arxiv-2208.07610».stein_invariantly_sufficient`,
  `Papers.«arxiv-2208.07610».maxInv_suff_klDiv_eq`,
  `Papers.«arxiv-2208.07610».maxInv_suff_rnDeriv_ae_eq`,
  `Papers.«arxiv-2208.07610».finiteGroup_stein_quotient`.
- `Papers.«arxiv-2208.07610».signFlipWitness_invariance_wijsman_sufficiency`: concrete
  non-vacuity witness for the `ℤˣ` sign-flip action on `ℝ × ℝ`.

## Source correspondence

- `\label{sec:intro-group-invariance}`, `\label{eq:def_invariant_model}`:
  `Papers.«arxiv-2208.07610».IsMaximalInvariant`, `Papers.«arxiv-2208.07610».IsInvariantModel`,
  `Papers.«arxiv-2208.07610».isInvariantModel_iff_measure_image`,
  `Papers.«arxiv-2208.07610».IsInvariantModel.map_eq_of_maximalInvariant_eq`.
- `\label{sec:technical-outline}`, `\label{eq:main_problem_group_parametrization}`:
  `Papers.«arxiv-2208.07610».IsInvariantModel.orbitReparam_eq_map`,
  `Papers.«arxiv-2208.07610».orbitReparam_bijective`.
- `\label{sec:finite-groups}`, `\label{eq:baby_wijsman}`,
  `\label{eq:baby_kl_maxmin_duality}`, `\label{eq:duality_achieved}`:
  `Papers.«arxiv-2208.07610».finiteGroup_wijsman_rnDeriv`,
  `Papers.«arxiv-2208.07610».finiteGroup_klDiv_unifMixture_eq_map`,
  `Papers.«arxiv-2208.07610».finiteGroup_klDiv_map_le_mixture`,
  `Papers.«arxiv-2208.07610».finiteGroup_klDiv_min_attained_unif`.
- `\label{sec:invar-suff}`, `\label{theo:stein_invariantly_sufficient}`,
  `\label{prop:max_inv_suff_kl_equivalence}`, `\label{cor:e-statistic-sufficiency}`:
  `Papers.«arxiv-2208.07610».HasFactorization.isLikelihoodRatioSufficient`,
  `Papers.«arxiv-2208.07610».klDiv_map_eq_of_rnDeriv_ae_eq`,
  `Papers.«arxiv-2208.07610».stein_invariantly_sufficient`,
  `Papers.«arxiv-2208.07610».maxInv_suff_klDiv_eq`,
  `Papers.«arxiv-2208.07610».maxInv_suff_rnDeriv_ae_eq`,
  `Papers.«arxiv-2208.07610».finiteGroup_stein_quotient`.

## Formalization notes

None.
-/

@[expose] public section

open scoped ENNReal NNReal BigOperators
open MeasureTheory InformationTheory Set Function

namespace Papers.arxiv_2208_07610

/-! ### 1. Maximal invariants, invariant models, and orbit reparametrization -/

section MaximalInvariant

variable (G : Type*) [Group G] {X Y Z : Type*} [MulAction G X]

/-- A map `m : X → Y` is a *maximal invariant* for the action of `G` on `X` if it is `G`-invariant
(`m (g • x) = m x`) and separates orbits (`m x₁ = m x₂ → ∃ g, g • x₁ = x₂`). -/
def IsMaximalInvariant (m : X → Y) : Prop :=
  (∀ g : G, ∀ x : X, m (g • x) = m x) ∧
    (∀ x₁ x₂ : X, m x₁ = m x₂ → ∃ g : G, g • x₁ = x₂)

/-- Definitional expansion of `IsMaximalInvariant`. -/
lemma isMaximalInvariant_def (m : X → Y) :
    IsMaximalInvariant G m =
      ((∀ g : G, ∀ x : X, m (g • x) = m x) ∧
        (∀ x₁ x₂ : X, m x₁ = m x₂ → ∃ g : G, g • x₁ = x₂)) :=
  rfl

/-- Characterization of `IsMaximalInvariant`. -/
@[simp, grind =]
lemma isMaximalInvariant_iff {m : X → Y} :
    IsMaximalInvariant G m ↔
      (∀ g : G, ∀ x : X, m (g • x) = m x) ∧
        (∀ x₁ x₂ : X, m x₁ = m x₂ → ∃ g : G, g • x₁ = x₂) :=
  Iff.rfl

variable {G}

/-- A maximal invariant is constant along `G`-orbits. -/
lemma IsMaximalInvariant.smul {m : X → Y} (hm : IsMaximalInvariant G m) (g : G) (x : X) :
    m (g • x) = m x :=
  hm.1 g x

/-- Points with the same maximal-invariant value lie in the same `G`-orbit. -/
lemma IsMaximalInvariant.exists_smul_eq {m : X → Y} (hm : IsMaximalInvariant G m)
    {x₁ x₂ : X} (h : m x₁ = m x₂) : ∃ g : G, g • x₁ = x₂ :=
  hm.2 x₁ x₂ h

/-- Two points have the same maximal-invariant value iff they lie in the same `G`-orbit. -/
lemma IsMaximalInvariant.eq_iff_exists_smul {m : X → Y} (hm : IsMaximalInvariant G m)
    (x₁ x₂ : X) : m x₁ = m x₂ ↔ ∃ g : G, g • x₁ = x₂ :=
  ⟨hm.2 x₁ x₂, fun ⟨g, hg⟩ ↦ by rw [← hg, hm.1]⟩

/-- Universal property of a maximal invariant: every `G`-invariant function `f : X → Z` factors
through a maximal invariant `m : X → Y` (assuming `Nonempty Z` when `m` is not surjective). -/
theorem IsMaximalInvariant.factors [Nonempty Z] {m : X → Y} (hm : IsMaximalInvariant G m)
    {f : X → Z} (hf : ∀ g : G, ∀ x : X, f (g • x) = f x) :
    ∃ φ : Y → Z, ∀ x : X, φ (m x) = f x := by
  classical
  refine ⟨fun y ↦ if h : ∃ x : X, m x = y then f h.choose else Classical.arbitrary Z, fun x ↦ ?_⟩
  have hex : ∃ x' : X, m x' = m x := ⟨x, rfl⟩
  dsimp only
  rw [dite_eq_left hex]
  obtain ⟨g, hg⟩ := hm.exists_smul_eq hex.choose_spec
  calc f hex.choose = f (g • hex.choose) := (hf g hex.choose).symm
    _ = f x := congrArg f hg

/-- For a surjective maximal invariant `m : X → Y`, the factorization of any `G`-invariant function
`f : X → Z` is unique (and requires no `Nonempty Z` assumption). -/
theorem IsMaximalInvariant.factors_unique {m : X → Y} (hm : IsMaximalInvariant G m)
    (hsurj : Surjective m) {f : X → Z} (hf : ∀ g : G, ∀ x : X, f (g • x) = f x) :
    ∃! φ : Y → Z, ∀ x : X, φ (m x) = f x := by
  classical
  refine ⟨fun y ↦ f (hsurj y).choose, fun x ↦ ?_, fun φ hφ ↦ funext fun y ↦ ?_⟩
  · dsimp only
    obtain ⟨g, hg⟩ := hm.exists_smul_eq (hsurj (m x)).choose_spec
    calc f (hsurj (m x)).choose = f (g • (hsurj (m x)).choose) := (hf g _).symm
      _ = f x := congrArg f hg
  · obtain ⟨x, rfl⟩ := hsurj y
    rw [hφ x]
    obtain ⟨g, hg⟩ := hm.exists_smul_eq (hsurj (m x)).choose_spec
    calc f x = f (g • (hsurj (m x)).choose) := congrArg f hg.symm
      _ = f (hsurj (m x)).choose := hf g _

/-- Post-composition of an equivariant map with a maximal invariant on the target is
`G`-invariant. -/
lemma isInvariant_comp_equivariant {S : Type*} [MulAction G S] {s : X → S}
    (hs : ∀ g : G, ∀ x : X, s (g • x) = g • s x) {mS : S → Y} (hmS : IsMaximalInvariant G mS) :
    ∀ g : G, ∀ x : X, mS (s (g • x)) = mS (s x) :=
  fun g x ↦ by rw [hs g x, hmS.smul]

/-- For a measurable space `X`, any measurable `G`-invariant function `f : X → Z` descends to a
measurable function on the orbit quotient `MulAction.orbitRel.Quotient G X`. -/
theorem exists_measurable_descend_quotient [MeasurableSpace X] [MeasurableSpace Z]
    {f : X → Z} (hf_meas : Measurable f) (hf_inv : ∀ g : G, ∀ x : X, f (g • x) = f x) :
    ∃ φ : MulAction.orbitRel.Quotient G X → Z,
      Measurable φ ∧ ∀ x : X, φ (Quotient.mk'' x) = f x := by
  let φ : MulAction.orbitRel.Quotient G X → Z :=
    Quotient.lift f fun x₁ x₂ h ↦ by
      obtain ⟨g, hg⟩ := h
      rw [← hg, hf_inv]
  refine ⟨φ, ?_, fun _ ↦ rfl⟩
  rw [measurable_from_quotient]
  exact hf_meas

end MaximalInvariant

/-- The canonical quotient projection `Quotient.mk'' : X → MulAction.orbitRel.Quotient G X` is a
maximal invariant for the action of `G` on `X`. -/
theorem isMaximalInvariant_quotientMk (G : Type*) [Group G] (X : Type*) [MulAction G X] :
    IsMaximalInvariant G (Quotient.mk'' : X → MulAction.orbitRel.Quotient G X) := by
  refine ⟨fun g x ↦ MulAction.orbitRel.Quotient.quotient_smul_eq, fun x₁ x₂ h ↦ ?_⟩
  have hrel : MulAction.orbitRel G X x₁ x₂ := Quotient.exact' h
  obtain ⟨g, hg⟩ := hrel
  exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩

section InvariantModel

variable (G : Type*) [Group G] {Θ X : Type*} [MulAction G Θ] [MulAction G X] [MeasurableSpace X]

/-- A statistical model `P : Θ → Measure X` is *`G`-invariant* if translating the observation by
`g : G` pushes `P θ` forward to `P (g • θ)` (`\label{eq:def_invariant_model}`). -/
def IsInvariantModel (P : Θ → Measure X) : Prop :=
  ∀ g : G, ∀ θ : Θ, (P θ).map (g • ·) = P (g • θ)

/-- Definitional expansion of `IsInvariantModel`. -/
lemma isInvariantModel_def (P : Θ → Measure X) :
    IsInvariantModel G P = (∀ g : G, ∀ θ : Θ, (P θ).map (g • ·) = P (g • θ)) :=
  rfl

/-- Characterization of `IsInvariantModel`. -/
@[simp, grind =]
lemma isInvariantModel_iff {P : Θ → Measure X} :
    IsInvariantModel G P ↔ ∀ g : G, ∀ θ : Θ, (P θ).map (g • ·) = P (g • θ) :=
  Iff.rfl

variable {G}

/-- Equivalence with the event-translate formulation
`P θ B = P (g • θ) ((g • ·) '' B)` for all measurable sets `B`
(`\label{eq:def_invariant_model}`). -/
theorem isInvariantModel_iff_measure_image [MeasurableConstSMul G X] {P : Θ → Measure X} :
    IsInvariantModel G P ↔
      ∀ (g : G) (θ : Θ) (B : Set X), MeasurableSet B →
        P θ B = P (g • θ) ((g • ·) '' B) := by
  constructor
  · intro hP g θ B hB
    have hinv : MeasurableSet ((g • ·) '' B) := by
      have hEq : (g • ·) '' B = (g⁻¹ • ·) ⁻¹' B := by
        ext y
        simp only [mem_image, mem_preimage]
        exact ⟨fun ⟨x, hx, hgx⟩ ↦ by rwa [← hgx, inv_smul_smul],
          fun hy ↦ ⟨g⁻¹ • y, hy, smul_inv_smul g y⟩⟩
      rw [hEq]
      exact measurable_const_smul g⁻¹ hB
    rw [← hP g θ, Measure.map_apply (measurable_const_smul g) hinv]
    congr 1
    exact (Set.preimage_image_eq B (MulAction.injective g)).symm
  · intro h g θ
    ext A hA
    rw [Measure.map_apply (measurable_const_smul g) hA]
    have hpre : MeasurableSet ((g • ·) ⁻¹' A) := measurable_const_smul g hA
    rw [h g θ _ hpre]
    congr 1
    ext y
    simp only [mem_image, mem_preimage]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx,
      fun hy ↦ ⟨g⁻¹ • y, by rwa [smul_inv_smul], smul_inv_smul g y⟩⟩

/-- In a `G`-invariant model, the distribution `(P θ).map m` of any measurable `G`-invariant
statistic `m` is invariant along `G`-orbits in `Θ`. -/
lemma IsInvariantModel.map_invariant_smul [MeasurableConstSMul G X] {Y : Type*}
    [MeasurableSpace Y] {P : Θ → Measure X} (hP : IsInvariantModel G P) {m : X → Y}
    (hm_meas : Measurable m) (hm_inv : ∀ g : G, ∀ x : X, m (g • x) = m x) (g : G) (θ : Θ) :
    (P (g • θ)).map m = (P θ).map m := by
  rw [← hP g θ, Measure.map_map hm_meas (measurable_const_smul g)]
  congr 1
  ext x
  exact hm_inv g x

/-- In a `G`-invariant model, the distribution `(P θ).map m` of any measurable `G`-invariant
statistic `m` depends on `θ` only through a maximal invariant parameter `δ : Θ → Δ`. -/
theorem IsInvariantModel.map_eq_of_maximalInvariant_eq [MeasurableConstSMul G X]
    {Y Δ : Type*} [MeasurableSpace Y] {P : Θ → Measure X} (hP : IsInvariantModel G P)
    {m : X → Y} (hm_meas : Measurable m) (hm_inv : ∀ g : G, ∀ x : X, m (g • x) = m x)
    {δ : Θ → Δ} (hδ : IsMaximalInvariant G δ) {θ₁ θ₂ : Θ} (hθ : δ θ₁ = δ θ₂) :
    (P θ₁).map m = (P θ₂).map m := by
  obtain ⟨g, rfl⟩ := hδ.exists_smul_eq hθ
  exact (hP.map_invariant_smul hm_meas hm_inv g θ₁).symm

/-- Free-action orbit reparametrization (`\label{eq:main_problem_group_parametrization}`):
for a free action of `G` on `Θ`, a maximal invariant parameter `δ : Θ → Δ`, and a base point
`θ₀ : Θ`, the map `g ↦ g • θ₀` is a bijection from `G` onto the fiber `{θ | δ θ = δ θ₀}`. -/
theorem orbitReparam_bijective [IsCancelSMul G Θ] {Δ : Type*} {δ : Θ → Δ}
    (hδ : IsMaximalInvariant G δ) (θ₀ : Θ) :
    Bijective (fun g : G ↦ (⟨g • θ₀, hδ.smul g θ₀⟩ : {θ : Θ // δ θ = δ θ₀})) := by
  constructor
  · intro g₁ g₂ h
    have hval : g₁ • θ₀ = g₂ • θ₀ := congrArg Subtype.val h
    exact IsCancelSMul.right_cancel g₁ g₂ θ₀ hval
  · rintro ⟨θ, hθ⟩
    obtain ⟨g, hg⟩ := hδ.exists_smul_eq hθ.symm
    exact ⟨g, Subtype.ext hg⟩

/-- Under orbit reparametrization `P_g := P (g • θ₀)`, an invariant model satisfies
`P (g • θ₀) = (P θ₀).map (g • ·)` (`\label{eq:main_problem_group_parametrization}`). -/
lemma IsInvariantModel.orbitReparam_eq_map {P : Θ → Measure X} (hP : IsInvariantModel G P)
    (θ₀ : Θ) (g : G) : P (g • θ₀) = (P θ₀).map (g • ·) :=
  (hP g θ₀).symm

/-- Pushforward of `ν.withDensity f` by `g • ·` when `ν` is `G`-invariant equals
`ν.withDensity (fun x ↦ f (g⁻¹ • x))`. -/
private lemma map_smul_withDensity_of_invariant [MeasurableConstSMul G X]
    {ν : Measure X} (hν_inv : ∀ g : G, ν.map (g • ·) = ν)
    (f : X → ℝ≥0∞) (g : G) :
    (ν.withDensity f).map (g • ·) = ν.withDensity (fun x ↦ f (g⁻¹ • x)) := by
  ext s hs
  rw [Measure.map_apply (measurable_const_smul g) hs,
    withDensity_apply _ (measurable_const_smul g hs), withDensity_apply _ hs]
  have hmp : MeasurePreserving (g⁻¹ • ·) ν ν :=
    ⟨measurable_const_smul g⁻¹, hν_inv g⁻¹⟩
  calc ∫⁻ x in (g • ·) ⁻¹' s, f x ∂ν
      = ∫⁻ x, ((g • ·) ⁻¹' s).indicator f x ∂ν :=
        (lintegral_indicator (measurable_const_smul g hs) _).symm
    _ = ∫⁻ x, ((g • ·) ⁻¹' s).indicator f (g⁻¹ • x) ∂ν := by
        rw [← hmp.lintegral_comp_emb (MeasurableEquiv.smul g⁻¹).measurableEmbedding]
    _ = ∫⁻ x, s.indicator (fun x ↦ f (g⁻¹ • x)) x ∂ν := by
        congr 1; ext x
        by_cases hx : x ∈ s
        · have hx' : g⁻¹ • x ∈ (g • ·) ⁻¹' s := by simp [mem_preimage, hx]
          simp [hx, hx']
        · have hx' : g⁻¹ • x ∉ (g • ·) ⁻¹' s := by simp [mem_preimage, hx]
          simp [hx, hx']
    _ = ∫⁻ x in s, f (g⁻¹ • x) ∂ν := lintegral_indicator hs _

/-- If a `G`-invariant model `P θ = ν.withDensity (p θ)` is dominated by a `G`-invariant σ-finite
measure `ν`, then the density transforms as `p (g • θ) x = p θ (g⁻¹ • x)` for `ν`-a.e. `x`. -/
theorem IsInvariantModel.density_smul_ae [MeasurableConstSMul G X] {ν : Measure X} [SigmaFinite ν]
    [SMulInvariantMeasure G X ν] {P : Θ → Measure X} (hP : IsInvariantModel G P)
    {p : Θ → X → ℝ≥0∞} (hp_meas : ∀ θ, Measurable (p θ))
    (hP_dens : ∀ θ, P θ = ν.withDensity (p θ)) (g : G) (θ : Θ) :
    p (g • θ) =ᵐ[ν] fun x ↦ p θ (g⁻¹ • x) := by
  have hν_inv : ∀ u : G, ν.map (u • ·) = ν := fun u ↦ by
    ext t ht
    rw [Measure.map_apply (measurable_const_smul u) ht]
    exact SMulInvariantMeasure.measure_preimage_smul u ht
  have heq : ν.withDensity (p (g • θ)) = ν.withDensity (fun x ↦ p θ (g⁻¹ • x)) := by
    rw [← hP_dens (g • θ), ← hP g θ, hP_dens θ, map_smul_withDensity_of_invariant hν_inv]
  have h1 := Measure.rnDeriv_withDensity ν (hp_meas (g • θ))
  have h2 := Measure.rnDeriv_withDensity ν ((hp_meas θ).comp (measurable_const_smul g⁻¹))
  rw [heq] at h1
  exact h1.symm.trans h2

end InvariantModel

/-! ### 2. Finite-group Wijsman representation and KL minimization duality -/

section FiniteGroupMixtures

variable {G X : Type*} [Fintype G] [MeasurableSpace X]

/-- Finite-group mixture of a family `P : G → Measure X` with weight function `w : G → ℝ≥0∞`. -/
noncomputable def finiteGroupMixture (P : G → Measure X) (w : G → ℝ≥0∞) : Measure X :=
  ∑ g : G, w g • P g

/-- Definitional expansion of `finiteGroupMixture`. -/
lemma finiteGroupMixture_def (P : G → Measure X) (w : G → ℝ≥0∞) :
    finiteGroupMixture P w = ∑ g : G, w g • P g :=
  rfl

/-- Evaluation of `finiteGroupMixture` on a set `s`. -/
@[simp]
lemma finiteGroupMixture_apply (P : G → Measure X) (w : G → ℝ≥0∞) (s : Set X) :
    finiteGroupMixture P w s = ∑ g : G, w g * P g s := by
  classical
  change (∑ g ∈ Finset.univ, w g • P g) s = ∑ g ∈ Finset.univ, w g * P g s
  induction (Finset.univ : Finset G) using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, smul_apply, smul_eq_mul, ih]

/-- Uniform mixture over a finite group `G` of a family `P : G → Measure X`:
`∑ g : G, (|G| : ℝ≥0∞)⁻¹ • P g`. -/
noncomputable def finiteGroupUnifMixture (P : G → Measure X) : Measure X :=
  finiteGroupMixture P (fun _ ↦ (Fintype.card G : ℝ≥0∞)⁻¹)

/-- Definitional expansion of `finiteGroupUnifMixture`. -/
lemma finiteGroupUnifMixture_def (P : G → Measure X) :
    finiteGroupUnifMixture P = ∑ g : G, (Fintype.card G : ℝ≥0∞)⁻¹ • P g :=
  rfl

/-- Evaluation of `finiteGroupUnifMixture` on a set `s`. -/
@[simp]
lemma finiteGroupUnifMixture_apply (P : G → Measure X) (s : Set X) :
    finiteGroupUnifMixture P s = ∑ g : G, (Fintype.card G : ℝ≥0∞)⁻¹ * P g s :=
  finiteGroupMixture_apply P _ s

/-- `finiteGroupMixture` is a probability measure whenever each `P g` is a probability measure and
`∑ g, w g = 1`. -/
lemma isProbabilityMeasure_finiteGroupMixture {P : G → Measure X}
    [∀ g, IsProbabilityMeasure (P g)] {w : G → ℝ≥0∞} (hw : ∑ g : G, w g = 1) :
    IsProbabilityMeasure (finiteGroupMixture P w) := by
  constructor
  simp [hw]

/-- `finiteGroupUnifMixture` is a probability measure whenever `Nonempty G` and each `P g` is a
probability measure. -/
instance instIsProbabilityMeasure_finiteGroupUnifMixture [Nonempty G] (P : G → Measure X)
    [∀ g, IsProbabilityMeasure (P g)] :
    IsProbabilityMeasure (finiteGroupUnifMixture P) := by
  apply isProbabilityMeasure_finiteGroupMixture
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : (Fintype.card G : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact ENNReal.mul_inv_cancel hpos (ENNReal.natCast_ne_top _)

/-- Helper: a finite sum of `ν.withDensity (f g)` equals `ν.withDensity (fun x ↦ ∑ g, f g x)`. -/
private lemma withDensity_finset_sum {ι : Type*} (s : Finset ι) (ν : Measure X)
    (f : ι → X → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ν.withDensity (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, ν.withDensity (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hf_a : Measurable (f a) := hf a (Finset.mem_insert_self a t)
    have hf_t : ∀ i ∈ t, Measurable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun x ↦ ∑ i ∈ insert a t, f i x) = f a + fun x ↦ ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum, Finset.sum_insert ha, withDensity_add_left hf_a, ih hf_t]

/-- Density of `finiteGroupMixture` when each `P g = ν.withDensity (p g)`. -/
lemma finiteGroupMixture_eq_withDensity {ν : Measure X} {P : G → Measure X}
    {p : G → X → ℝ≥0∞} (hp_meas : ∀ g, Measurable (p g))
    (hP : ∀ g, P g = ν.withDensity (p g)) (w : G → ℝ≥0∞) :
    finiteGroupMixture P w = ν.withDensity (fun x ↦ ∑ g : G, w g * p g x) := by
  rw [finiteGroupMixture_def, withDensity_finset_sum Finset.univ ν
    (fun g x ↦ w g * p g x) (fun g _ ↦ measurable_const.mul (hp_meas g))]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [hP g, ← withDensity_smul (w g) (hp_meas g)]
  rfl

/-- Density of `finiteGroupUnifMixture` when each `P g = ν.withDensity (p g)`. -/
lemma finiteGroupUnifMixture_eq_withDensity {ν : Measure X} {P : G → Measure X}
    {p : G → X → ℝ≥0∞} (hp_meas : ∀ g, Measurable (p g))
    (hP : ∀ g, P g = ν.withDensity (p g)) :
    finiteGroupUnifMixture P =
      ν.withDensity (fun x ↦ (Fintype.card G : ℝ≥0∞)⁻¹ * ∑ g : G, p g x) := by
  rw [finiteGroupUnifMixture, finiteGroupMixture_eq_withDensity hp_meas hP]
  congr 1
  ext x
  rw [Finset.mul_sum]

end FiniteGroupMixtures

section FiniteGroupWijsman

variable {G X : Type*} [Group G] [Fintype G] [MulAction G X] [MeasurableSpace X]

/-- Pushforward of a `G`-invariant finite-group mixture by any measurable `G`-invariant statistic
`m` equals `(P 1).map m`, independent of the mixing prior `w` with `∑ g, w g = 1`. -/
theorem finiteGroupMixture_map_invariant [MeasurableConstSMul G X] {Y : Type*}
    [MeasurableSpace Y] {P : G → Measure X} (hP : ∀ g : G, P g = (P 1).map (g • ·))
    {w : G → ℝ≥0∞} (hw : ∑ g : G, w g = 1) {m : X → Y} (hm_meas : Measurable m)
    (hm_inv : ∀ g : G, ∀ x : X, m (g • x) = m x) :
    (finiteGroupMixture P w).map m = (P 1).map m := by
  ext s hs
  rw [Measure.map_apply hm_meas hs, finiteGroupMixture_apply, Measure.map_apply hm_meas hs]
  have hterm : ∀ g : G, P g (m ⁻¹' s) = P 1 (m ⁻¹' s) := fun g ↦ by
    rw [hP g, Measure.map_apply (measurable_const_smul g) (hm_meas hs)]
    congr 1
    ext x
    simp [mem_preimage, hm_inv g x]
  simp_rw [hterm, ← Finset.sum_mul, hw, one_mul]

/-- Helper: Radon–Nikodym derivative of two `ν`-dominated finite measures as ratio of densities. -/
private lemma rnDeriv_withDensity_div_ae {ν : Measure X} [SigmaFinite ν]
    {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    [IsFiniteMeasure (ν.withDensity f)] [IsFiniteMeasure (ν.withDensity g)] :
    (ν.withDensity f).rnDeriv (ν.withDensity g) =ᵐ[ν.withDensity g] fun x ↦ f x / g x := by
  have h1 : ν.withDensity f ≪ ν := withDensity_absolutelyContinuous ν f
  have h2 : ν.withDensity g ≪ ν := withDensity_absolutelyContinuous ν g
  have hr : (ν.withDensity f).rnDeriv (ν.withDensity g) =ᵐ[ν.withDensity g]
      fun x ↦ (ν.withDensity f).rnDeriv ν x / (ν.withDensity g).rnDeriv ν x :=
    Measure.rnDeriv_eq_div h1 h2
  filter_upwards [hr, h2 (Measure.rnDeriv_withDensity ν hf),
    h2 (Measure.rnDeriv_withDensity ν hg)] with x hx hfx hgx
  rw [hx, hfx, hgx]

omit [MulAction G X] in
/-- Helper: Radon–Nikodym derivative of two uniform mixtures over a finite group `G`. -/
private lemma rnDeriv_finiteGroupUnifMixture_eq_div
    {ν : Measure X} [SigmaFinite ν]
    {P Q : G → Measure X} [∀ g, IsProbabilityMeasure (P g)] [∀ g, IsProbabilityMeasure (Q g)]
    {p q : G → X → ℝ≥0∞} (hp_meas : ∀ g, Measurable (p g)) (hq_meas : ∀ g, Measurable (q g))
    (hP_dens : ∀ g, P g = ν.withDensity (p g)) (hQ_dens : ∀ g, Q g = ν.withDensity (q g)) :
    (finiteGroupUnifMixture Q).rnDeriv (finiteGroupUnifMixture P)
      =ᵐ[finiteGroupUnifMixture P] fun x ↦ (∑ g : G, q g x) / (∑ g : G, p g x) := by
  have hc_ne_zero : (Fintype.card G : ℝ≥0∞)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hc_ne_top : (Fintype.card G : ℝ≥0∞)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hP_w := finiteGroupUnifMixture_eq_withDensity hp_meas hP_dens
  have hQ_w := finiteGroupUnifMixture_eq_withDensity hq_meas hQ_dens
  have hP_fin : IsFiniteMeasure
      (ν.withDensity (fun x ↦ (Fintype.card G : ℝ≥0∞)⁻¹ * ∑ g : G, p g x)) :=
    hP_w ▸ inferInstance
  have hQ_fin : IsFiniteMeasure
      (ν.withDensity (fun x ↦ (Fintype.card G : ℝ≥0∞)⁻¹ * ∑ g : G, q g x)) :=
    hQ_w ▸ inferInstance
  have hratio := rnDeriv_withDensity_div_ae (ν := ν)
    (f := fun x ↦ (Fintype.card G : ℝ≥0∞)⁻¹ * ∑ g : G, q g x)
    (g := fun x ↦ (Fintype.card G : ℝ≥0∞)⁻¹ * ∑ g : G, p g x)
    (measurable_const.mul (Finset.measurable_sum _ fun g _ ↦ hq_meas g))
    (measurable_const.mul (Finset.measurable_sum _ fun g _ ↦ hp_meas g))
  rw [← hP_w, ← hQ_w] at hratio
  filter_upwards [hratio] with x hx
  rw [hx, ENNReal.mul_div_mul_left _ _ hc_ne_zero hc_ne_top]

omit [MeasurableSpace X] in
/-- Helper: invariance of `∑ g : G, f g x` when `f g x = f 1 (g⁻¹ • x)`. -/
private lemma sum_shift_invariant {f : G → X → ℝ≥0∞}
    (hf : ∀ g x, f g x = f 1 (g⁻¹ • x)) (h : G) (x : X) :
    (∑ g : G, f g (h • x)) = ∑ g : G, f g x := by
  have h1 : ∀ g : G, f g (h • x) = f 1 ((h⁻¹ * g)⁻¹ • x) := fun g ↦ by
    rw [hf g (h • x), smul_smul, mul_inv_rev, inv_inv]
  have h2 : ∀ g : G, f g x = f 1 (g⁻¹ • x) := fun g ↦ hf g x
  simp_rw [h1, h2]
  exact Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun _ ↦ rfl

/-- Helper: invariance of KL divergence when the Radon–Nikodym derivative equals the pushforward
Radon–Nikodym derivative composed with `s`. -/
theorem klDiv_map_eq_of_rnDeriv_ae_eq {Y : Type*} [MeasurableSpace Y]
    {P₁ P₀ : Measure X} [IsFiniteMeasure P₁] [IsFiniteMeasure P₀]
    (h_ac : P₁ ≪ P₀) {s : X → Y} (hs : Measurable s)
    (h_rn : P₁.rnDeriv P₀ =ᵐ[P₀] fun x ↦ (P₁.map s).rnDeriv (P₀.map s) (s x)) :
    klDiv (P₁.map s) (P₀.map s) = klDiv P₁ P₀ := by
  rw [klDiv_eq_lintegral_klFun_of_ac (h_ac.map hs), klDiv_eq_lintegral_klFun_of_ac h_ac]
  have hmeas : Measurable
      (fun y ↦ ENNReal.ofReal (klFun ((P₁.map s).rnDeriv (P₀.map s) y).toReal)) :=
    by fun_prop
  rw [lintegral_map hmeas hs]
  refine lintegral_congr_ae ?_
  filter_upwards [h_rn] with x hx
  rw [hx]

/-- Helper: when a `P₀`-a.e. representative of `P₁.rnDeriv P₀` factors measurably through `m`, it
coincides `P₀`-a.e. with `(P₁.map m).rnDeriv (P₀.map m) ∘ m`. -/
private lemma rnDeriv_map_comp_eq_of_factors {Y : Type*} [MeasurableSpace Y]
    {P₁ P₀ : Measure X} [IsFiniteMeasure P₁] [IsFiniteMeasure P₀]
    (h_ac : P₁ ≪ P₀) {m : X → Y} (hm : Measurable m)
    {φ : Y → ℝ≥0∞} (hφ : Measurable φ)
    (h_eq : P₁.rnDeriv P₀ =ᵐ[P₀] fun x ↦ φ (m x)) :
    (fun x ↦ (P₁.map m).rnDeriv (P₀.map m) (m x)) =ᵐ[P₀] fun x ↦ φ (m x) := by
  have h1 : (fun x ↦ (P₁.map m).rnDeriv (P₀.map m) (m x)) =ᵐ[P₀]
      P₀⁻[P₁.rnDeriv P₀ | ‹MeasurableSpace Y›.comap m] :=
    rnDeriv_map h_ac hm
  have h2 : P₀⁻[P₁.rnDeriv P₀ | ‹MeasurableSpace Y›.comap m] =ᵐ[P₀]
      P₀⁻[fun x ↦ φ (m x) | ‹MeasurableSpace Y›.comap m] :=
    condLExp_congr_ae h_eq
  have hφm : Measurable[‹MeasurableSpace Y›.comap m] (fun x ↦ φ (m x)) :=
    hφ.comp (measurable_iff_comap_le.mpr le_rfl)
  have h3 : P₀⁻[fun x ↦ φ (m x) | ‹MeasurableSpace Y›.comap m] = fun x ↦ φ (m x) :=
    condLExp_eq_self hm.comap_le P₀ hφm
  exact h1.trans (h2.trans (Filter.EventuallyEq.of_eq h3))

/-- **Finite-group Wijsman representation (`\label{eq:baby_wijsman}`)**:
for finite-group invariant probability models `P g = (P 1).map (g • ·)` and
`Q g = (Q 1).map (g • ·)` dominated by a σ-finite measure `ν` with densities
`p g x = p 1 (g⁻¹ • x)` and `q g x = q 1 (g⁻¹ • x)`, the likelihood ratio of the orbit-quotient
maximal invariant `m = Quotient.mk''` equals `(∑ g, q g x) / (∑ g, p g x)` a.e. under the uniform
mixture `finiteGroupUnifMixture P`. -/
theorem finiteGroup_wijsman_rnDeriv [MeasurableConstSMul G X]
    {ν : Measure X} [SigmaFinite ν]
    {P Q : G → Measure X} [∀ g, IsProbabilityMeasure (P g)] [∀ g, IsProbabilityMeasure (Q g)]
    (hP_inv : ∀ g : G, P g = (P 1).map (g • ·))
    (hQ_inv : ∀ g : G, Q g = (Q 1).map (g • ·))
    {p q : G → X → ℝ≥0∞} (hp_meas : ∀ g, Measurable (p g)) (hq_meas : ∀ g, Measurable (q g))
    (hP_dens : ∀ g, P g = ν.withDensity (p g)) (hQ_dens : ∀ g, Q g = ν.withDensity (q g))
    (hp_shift : ∀ g x, p g x = p 1 (g⁻¹ • x)) (hq_shift : ∀ g x, q g x = q 1 (g⁻¹ • x))
    (h_ac : finiteGroupUnifMixture Q ≪ finiteGroupUnifMixture P) :
    (fun x ↦ ((Q 1).map (Quotient.mk'' : X → MulAction.orbitRel.Quotient G X)).rnDeriv
      ((P 1).map (Quotient.mk'' : X → MulAction.orbitRel.Quotient G X)) (Quotient.mk'' x))
      =ᵐ[finiteGroupUnifMixture P]
      fun x ↦ (∑ g : G, q g x) / (∑ g : G, p g x) := by
  let m : X → MulAction.orbitRel.Quotient G X := Quotient.mk''
  have hm_meas : Measurable m := measurable_quotient_mk''
  have hm_inv : ∀ g : G, ∀ x : X, m (g • x) = m x :=
    fun g x ↦ MulAction.orbitRel.Quotient.quotient_smul_eq
  have hhw : ∑ _ : G, (Fintype.card G : ℝ≥0∞)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)
  have hPm : (finiteGroupUnifMixture P).map m = (P 1).map m :=
    finiteGroupMixture_map_invariant hP_inv hhw hm_meas hm_inv
  have hQm : (finiteGroupUnifMixture Q).map m = (Q 1).map m :=
    finiteGroupMixture_map_invariant hQ_inv hhw hm_meas hm_inv
  have hr_unif := rnDeriv_finiteGroupUnifMixture_eq_div hp_meas hq_meas hP_dens hQ_dens
  have hf_meas : Measurable (fun x ↦ (∑ g : G, q g x) / (∑ g : G, p g x)) :=
    (Finset.measurable_sum _ fun g _ ↦ hq_meas g).div
      (Finset.measurable_sum _ fun g _ ↦ hp_meas g)
  have hf_inv : ∀ h : G, ∀ x : X,
      (∑ g : G, q g (h • x)) / (∑ g : G, p g (h • x)) =
      (∑ g : G, q g x) / (∑ g : G, p g x) :=
    fun h x ↦ by rw [sum_shift_invariant hq_shift h x, sum_shift_invariant hp_shift h x]
  obtain ⟨φ, hφ_meas, hφ_eq⟩ := exists_measurable_descend_quotient hf_meas hf_inv
  have hr_phi : (finiteGroupUnifMixture Q).rnDeriv (finiteGroupUnifMixture P)
      =ᵐ[finiteGroupUnifMixture P] fun x ↦ φ (m x) := by
    filter_upwards [hr_unif] with x hx using hx.trans (hφ_eq x).symm
  have hmap_rn := rnDeriv_map_comp_eq_of_factors h_ac hm_meas hφ_meas hr_phi
  rw [hPm, hQm] at hmap_rn
  filter_upwards [hmap_rn] with x hx
  exact hx.trans (hφ_eq x)

/-- Finite-group Wijsman KL equality: the KL divergence between the uniform mixtures over `G`
equals the KL divergence between the maximal-invariant distributions
(`\label{eq:baby_wijsman}`, `\label{eq:baby_kl_maxmin_duality}`). -/
theorem finiteGroup_klDiv_unifMixture_eq_map [MeasurableConstSMul G X]
    {ν : Measure X} [SigmaFinite ν]
    {P Q : G → Measure X} [∀ g, IsProbabilityMeasure (P g)] [∀ g, IsProbabilityMeasure (Q g)]
    (hP_inv : ∀ g : G, P g = (P 1).map (g • ·))
    (hQ_inv : ∀ g : G, Q g = (Q 1).map (g • ·))
    {p q : G → X → ℝ≥0∞} (hp_meas : ∀ g, Measurable (p g)) (hq_meas : ∀ g, Measurable (q g))
    (hP_dens : ∀ g, P g = ν.withDensity (p g)) (hQ_dens : ∀ g, Q g = ν.withDensity (q g))
    (hp_shift : ∀ g x, p g x = p 1 (g⁻¹ • x)) (hq_shift : ∀ g x, q g x = q 1 (g⁻¹ • x))
    (h_ac : finiteGroupUnifMixture Q ≪ finiteGroupUnifMixture P) :
    klDiv (finiteGroupUnifMixture Q) (finiteGroupUnifMixture P) =
      klDiv ((Q 1).map (Quotient.mk'' : X → MulAction.orbitRel.Quotient G X))
        ((P 1).map (Quotient.mk'' : X → MulAction.orbitRel.Quotient G X)) := by
  let m : X → MulAction.orbitRel.Quotient G X := Quotient.mk''
  have hm_meas : Measurable m := measurable_quotient_mk''
  have hm_inv : ∀ g : G, ∀ x : X, m (g • x) = m x :=
    fun g x ↦ MulAction.orbitRel.Quotient.quotient_smul_eq
  have hhw : ∑ _ : G, (Fintype.card G : ℝ≥0∞)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)
  have hPm : (finiteGroupUnifMixture P).map m = (P 1).map m :=
    finiteGroupMixture_map_invariant hP_inv hhw hm_meas hm_inv
  have hQm : (finiteGroupUnifMixture Q).map m = (Q 1).map m :=
    finiteGroupMixture_map_invariant hQ_inv hhw hm_meas hm_inv
  have hwijs := finiteGroup_wijsman_rnDeriv hP_inv hQ_inv hp_meas hq_meas hP_dens hQ_dens
    hp_shift hq_shift h_ac
  have hr_unif := rnDeriv_finiteGroupUnifMixture_eq_div hp_meas hq_meas hP_dens hQ_dens
  have h_rn : (finiteGroupUnifMixture Q).rnDeriv (finiteGroupUnifMixture P)
      =ᵐ[finiteGroupUnifMixture P]
      fun x ↦
        ((finiteGroupUnifMixture Q).map m).rnDeriv ((finiteGroupUnifMixture P).map m) (m x) := by
    rw [hPm, hQm]
    exact hr_unif.trans hwijs.symm
  rw [← hPm, ← hQm]
  exact (klDiv_map_eq_of_rnDeriv_ae_eq h_ac hm_meas h_rn).symm

/-- **Finite-group KL lower bound by data processing (`\label{eq:baby_kl_maxmin_duality}`)**:
for any pair of probability distributions `w₀, w₁` on `G` and any measurable `G`-invariant
statistic `m`,
`klDiv ((Q 1).map m) ((P 1).map m) ≤ klDiv (finiteGroupMixture Q w₁) (finiteGroupMixture P w₀)`. -/
theorem finiteGroup_klDiv_map_le_mixture [MeasurableConstSMul G X] {Y : Type*}
    [MeasurableSpace Y] {P Q : G → Measure X}
    [∀ g, IsProbabilityMeasure (P g)] [∀ g, IsProbabilityMeasure (Q g)]
    (hP_inv : ∀ g : G, P g = (P 1).map (g • ·))
    (hQ_inv : ∀ g : G, Q g = (Q 1).map (g • ·))
    {w₀ w₁ : G → ℝ≥0∞} (hw₀ : ∑ g : G, w₀ g = 1) (hw₁ : ∑ g : G, w₁ g = 1)
    {m : X → Y} (hm_meas : Measurable m) (hm_inv : ∀ g : G, ∀ x : X, m (g • x) = m x) :
    klDiv ((Q 1).map m) ((P 1).map m) ≤
      klDiv (finiteGroupMixture Q w₁) (finiteGroupMixture P w₀) := by
  have _ : IsProbabilityMeasure (finiteGroupMixture P w₀) :=
    isProbabilityMeasure_finiteGroupMixture hw₀
  have _ : IsProbabilityMeasure (finiteGroupMixture Q w₁) :=
    isProbabilityMeasure_finiteGroupMixture hw₁
  rw [← finiteGroupMixture_map_invariant hP_inv hw₀ hm_meas hm_inv,
    ← finiteGroupMixture_map_invariant hQ_inv hw₁ hm_meas hm_inv]
  exact klDiv_map_le (finiteGroupMixture Q w₁) (finiteGroupMixture P w₀) hm_meas

/-- **Finite-group KL minimization attained at uniform priors
(`\label{eq:baby_kl_maxmin_duality}`, `\label{eq:duality_achieved}`)**:
the infimum of `klDiv (finiteGroupMixture Q w₁) (finiteGroupMixture P w₀)` over all probability
distributions `w₀, w₁` on `G` equals `klDiv ((Q 1).map Quotient.mk'') ((P 1).map Quotient.mk'')`
and is attained at the uniform priors `w₀ = w₁ = (|G|)⁻¹`. -/
theorem finiteGroup_klDiv_min_attained_unif [MeasurableConstSMul G X]
    {ν : Measure X} [SigmaFinite ν]
    {P Q : G → Measure X} [∀ g, IsProbabilityMeasure (P g)] [∀ g, IsProbabilityMeasure (Q g)]
    (hP_inv : ∀ g : G, P g = (P 1).map (g • ·))
    (hQ_inv : ∀ g : G, Q g = (Q 1).map (g • ·))
    {p q : G → X → ℝ≥0∞} (hp_meas : ∀ g, Measurable (p g)) (hq_meas : ∀ g, Measurable (q g))
    (hP_dens : ∀ g, P g = ν.withDensity (p g)) (hQ_dens : ∀ g, Q g = ν.withDensity (q g))
    (hp_shift : ∀ g x, p g x = p 1 (g⁻¹ • x)) (hq_shift : ∀ g x, q g x = q 1 (g⁻¹ • x))
    (h_ac : finiteGroupUnifMixture Q ≪ finiteGroupUnifMixture P) :
    (∀ w₀ w₁ : G → ℝ≥0∞, ∑ g : G, w₀ g = 1 → ∑ g : G, w₁ g = 1 →
      klDiv (finiteGroupUnifMixture Q) (finiteGroupUnifMixture P) ≤
        klDiv (finiteGroupMixture Q w₁) (finiteGroupMixture P w₀)) ∧
      klDiv (finiteGroupUnifMixture Q) (finiteGroupUnifMixture P) =
        klDiv ((Q 1).map (Quotient.mk'' : X → MulAction.orbitRel.Quotient G X))
          ((P 1).map (Quotient.mk'' : X → MulAction.orbitRel.Quotient G X)) := by
  have heq := finiteGroup_klDiv_unifMixture_eq_map hP_inv hQ_inv hp_meas hq_meas hP_dens hQ_dens
    hp_shift hq_shift h_ac
  refine ⟨fun w₀ w₁ hw₀ hw₁ ↦ ?_, heq⟩
  rw [heq]
  exact finiteGroup_klDiv_map_le_mixture hP_inv hQ_inv hw₀ hw₁ measurable_quotient_mk''
    fun _ _ ↦ MulAction.orbitRel.Quotient.quotient_smul_eq

end FiniteGroupWijsman

/-! ### 3. Sufficient statistics, Fisher–Neyman factorization, and C. Stein's theorem -/

section SufficiencyAndStein

variable {Θ X S : Type*} [MeasurableSpace X] [MeasurableSpace S]

/-- A density family `p : Θ → X → ℝ≥0∞` relative to `μ` admits a *Fisher–Neyman factorization*
through `s : X → S` if there exists a measurable base factor `h : X → ℝ≥0∞` and, for every `θ`, a
measurable function `g : S → ℝ≥0∞` such that `p θ =ᵐ[μ] fun x ↦ g (s x) * h x`. -/
def HasFactorization (μ : Measure X) (p : Θ → X → ℝ≥0∞) (s : X → S) : Prop :=
  ∃ h : X → ℝ≥0∞, Measurable h ∧
    ∀ θ : Θ, ∃ g : S → ℝ≥0∞, Measurable g ∧ p θ =ᵐ[μ] fun x ↦ g (s x) * h x

/-- Definitional expansion of `HasFactorization`. -/
lemma hasFactorization_def (μ : Measure X) (p : Θ → X → ℝ≥0∞) (s : X → S) :
    HasFactorization μ p s =
      (∃ h : X → ℝ≥0∞, Measurable h ∧
        ∀ θ : Θ, ∃ g : S → ℝ≥0∞, Measurable g ∧ p θ =ᵐ[μ] fun x ↦ g (s x) * h x) :=
  rfl

/-- Characterization of `HasFactorization`. -/
@[simp, grind =]
lemma hasFactorization_iff {μ : Measure X} {p : Θ → X → ℝ≥0∞} {s : X → S} :
    HasFactorization μ p s ↔
      ∃ h : X → ℝ≥0∞, Measurable h ∧
        ∀ θ : Θ, ∃ g : S → ℝ≥0∞, Measurable g ∧ p θ =ᵐ[μ] fun x ↦ g (s x) * h x :=
  Iff.rfl

/-- A statistic `s : X → S` is *likelihood-ratio sufficient* for a model `P : Θ → Measure X` if
every pairwise Radon–Nikodym derivative `(P θ₁).rnDeriv (P θ₂)` agrees `(P θ₂)`-a.e. with the
pushforward Radon–Nikodym derivative `((P θ₁).map s).rnDeriv ((P θ₂).map s)` evaluated at `s x`. -/
def IsLikelihoodRatioSufficient (P : Θ → Measure X) (s : X → S) : Prop :=
  ∀ θ₁ θ₂ : Θ, (P θ₁).rnDeriv (P θ₂) =ᵐ[P θ₂]
    fun x ↦ ((P θ₁).map s).rnDeriv ((P θ₂).map s) (s x)

/-- Definitional expansion of `IsLikelihoodRatioSufficient`. -/
lemma isLikelihoodRatioSufficient_def (P : Θ → Measure X) (s : X → S) :
    IsLikelihoodRatioSufficient P s =
      (∀ θ₁ θ₂ : Θ, (P θ₁).rnDeriv (P θ₂) =ᵐ[P θ₂]
        fun x ↦ ((P θ₁).map s).rnDeriv ((P θ₂).map s) (s x)) :=
  rfl

/-- Characterization of `IsLikelihoodRatioSufficient`. -/
@[simp, grind =]
lemma isLikelihoodRatioSufficient_iff {P : Θ → Measure X} {s : X → S} :
    IsLikelihoodRatioSufficient P s ↔
      ∀ θ₁ θ₂ : Θ, (P θ₁).rnDeriv (P θ₂) =ᵐ[P θ₂]
        fun x ↦ ((P θ₁).map s).rnDeriv ((P θ₂).map s) (s x) :=
  Iff.rfl

/-- **Fisher–Neyman factorization implies likelihood-ratio sufficiency**:
if a mutually absolutely continuous family of probability measures `P θ = μ.withDensity (p θ)`
(with `μ` σ-finite) has a Fisher–Neyman factorization through a measurable statistic `s : X → S`
whose base factor `h` is `μ`-a.e. finite, then `s` is likelihood-ratio sufficient for `P`. -/
theorem HasFactorization.isLikelihoodRatioSufficient {μ : Measure X} [SigmaFinite μ]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {p : Θ → X → ℝ≥0∞} (hp_meas : ∀ θ, Measurable (p θ))
    (hP_dens : ∀ θ, P θ = μ.withDensity (p θ))
    (h_ac : ∀ θ₁ θ₂, P θ₁ ≪ P θ₂)
    {s : X → S} (hs : Measurable s)
    (hfact : ∃ h : X → ℝ≥0∞, Measurable h ∧ (∀ᵐ x ∂μ, h x ≠ ∞) ∧
      ∀ θ : Θ, ∃ g : S → ℝ≥0∞, Measurable g ∧ p θ =ᵐ[μ] fun x ↦ g (s x) * h x) :
    IsLikelihoodRatioSufficient P s := by
  obtain ⟨h, _, hh_fin, hg_all⟩ := hfact
  intro θ₁ θ₂
  obtain ⟨g₁, hg₁_meas, hg₁_eq⟩ := hg_all θ₁
  obtain ⟨g₂, hg₂_meas, hg₂_eq⟩ := hg_all θ₂
  have hP₂_ac_μ : P θ₂ ≪ μ := hP_dens θ₂ ▸ withDensity_absolutelyContinuous μ (p θ₂)
  have hfin₁ : IsFiniteMeasure (μ.withDensity (p θ₁)) := hP_dens θ₁ ▸ inferInstance
  have hfin₂ : IsFiniteMeasure (μ.withDensity (p θ₂)) := hP_dens θ₂ ▸ inferInstance
  have hr_div : (P θ₁).rnDeriv (P θ₂) =ᵐ[P θ₂] fun x ↦ p θ₁ x / p θ₂ x := by
    have h1 := rnDeriv_withDensity_div_ae (ν := μ) (hp_meas θ₁) (hp_meas θ₂)
    simpa only [← hP_dens θ₁, ← hP_dens θ₂] using h1
  have hp₂_pos : ∀ᵐ x ∂P θ₂, p θ₂ x ≠ 0 := by
    have hset : MeasurableSet {x | p θ₂ x = 0} := hp_meas θ₂ (measurableSet_singleton 0)
    have hnull : P θ₂ {x | p θ₂ x = 0} = 0 := by
      rw [hP_dens θ₂, withDensity_apply _ hset]
      exact setLIntegral_eq_zero hset fun x hx ↦ hx
    exact ae_iff.mpr (by simpa using hnull)
  have hratio_s : (P θ₁).rnDeriv (P θ₂) =ᵐ[P θ₂] fun x ↦ g₁ (s x) / g₂ (s x) := by
    filter_upwards [hr_div, hP₂_ac_μ hg₁_eq, hP₂_ac_μ hg₂_eq, hP₂_ac_μ hh_fin, hp₂_pos]
      with x hrx h1 h2 hfin hp₂
    rw [hrx, h1, h2]
    have hh_ne_zero : h x ≠ 0 := by
      intro hz
      apply hp₂
      rw [h2, hz, mul_zero]
    exact ENNReal.mul_div_mul_right (g₁ (s x)) (g₂ (s x)) hh_ne_zero hfin
  have hmap := rnDeriv_map_comp_eq_of_factors (h_ac θ₁ θ₂) hs (hg₁_meas.div hg₂_meas) hratio_s
  exact hratio_s.trans hmap.symm

/-- **KL invariance under likelihood-ratio sufficient statistics**:
if `s` is likelihood-ratio sufficient for `P` and `P θ₁ ≪ P θ₀`, then
`klDiv ((P θ₁).map s) ((P θ₀).map s) = klDiv (P θ₁) (P θ₀)`. -/
theorem IsLikelihoodRatioSufficient.klDiv_map_eq {P : Θ → Measure X}
    [∀ θ, IsFiniteMeasure (P θ)] {s : X → S} (hs : Measurable s)
    (hsuff : IsLikelihoodRatioSufficient P s) {θ₁ θ₀ : Θ} (h_ac : P θ₁ ≪ P θ₀) :
    klDiv ((P θ₁).map s) ((P θ₀).map s) = klDiv (P θ₁) (P θ₀) :=
  klDiv_map_eq_of_rnDeriv_ae_eq h_ac hs (hsuff θ₁ θ₀)

/-! #### C. Stein's theorem and equivalence of invariance reductions (Section 4) -/

section SteinTheorem

variable {G YX YS : Type*} [Group G] [MeasurableSpace G]
  [MulAction G Θ] [MulAction G X] [MulAction G S]
  [MeasurableSpace YX] [MeasurableSpace YS]

omit [MeasurableSpace X] [MeasurableSpace S] [MulAction G X] [MulAction G S] in
/-- Cancellation of the base factor `h x` in right-Haar averages of a Fisher–Neyman factorized
density family: for every `x` with `0 < h x < ∞`, the Haar-averaged density ratio depends on `x`
only through `s x`. -/
lemma haarRatio_cancel_factor {ρ : Measure G} {p : Θ → X → ℝ≥0∞} {s : X → S}
    {g : Θ → S → ℝ≥0∞} {h : X → ℝ≥0∞}
    (hfact : ∀ θ x, p θ x = g θ (s x) * h x)
    (θ₁ θ₀ : Θ) {x : X} (hh₀ : h x ≠ 0) (hh_top : h x ≠ ∞) :
    (∫⁻ u, p (u • θ₁) x ∂ρ) / (∫⁻ u, p (u • θ₀) x ∂ρ) =
      (∫⁻ u, g (u • θ₁) (s x) ∂ρ) / (∫⁻ u, g (u • θ₀) (s x) ∂ρ) := by
  have h1 : (∫⁻ u, p (u • θ₁) x ∂ρ) = (∫⁻ u, g (u • θ₁) (s x) ∂ρ) * h x := by
    simp_rw [hfact]
    exact lintegral_mul_const' (h x) (fun u ↦ g (u • θ₁) (s x)) hh_top
  have h0 : (∫⁻ u, p (u • θ₀) x ∂ρ) = (∫⁻ u, g (u • θ₀) (s x) ∂ρ) * h x := by
    simp_rw [hfact]
    exact lintegral_mul_const' (h x) (fun u ↦ g (u • θ₀) (s x)) hh_top
  rw [h1, h0, ENNReal.mul_div_mul_right _ _ hh₀ hh_top]

omit [MeasurableSpace S] [MulAction G X] [MulAction G S] in
/-- **C. Stein's theorem (algebraic factorization helper for
`\label{theo:stein_invariantly_sufficient}`)**:
Given a `G`-invariant model `P : Θ → Measure X` with Fisher–Neyman factorized densities
`p θ x = g θ (s x) * h x`, measurable maximal invariants `mX : X → YX` and `mS : S → YS`, and a
measure `ρ` on `G`, this algebraic helper derives likelihood-ratio sufficiency of `f : YX → YS`
for `θ ↦ (P θ).map mX` from the measurable factorization `mS ∘ s = f ∘ mX`, the Wijsman
representation `hwijs`, and measurable descent `hfactor_mS`. All of these hypotheses are discharged
in full locally compact generality without callback assumptions in `SteinSufficiency.lean`
(`stein_invariantly_sufficient_locallyCompact`). -/
theorem stein_invariantly_sufficient {ρ : Measure G}
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {s : X → S} {mX : X → YX} (hmX_meas : Measurable mX)
    (h_ac : ∀ θ₁ θ₀, (P θ₁).map mX ≪ (P θ₀).map mX)
    {mS : S → YS} {f : YX → YS} (hf_meas : Measurable f) (hf_comp : ∀ x : X, f (mX x) = mS (s x))
    {p : Θ → X → ℝ≥0∞} {g : Θ → S → ℝ≥0∞} {h : X → ℝ≥0∞}
    (hfact : ∀ θ x, p θ x = g θ (s x) * h x)
    (hh_pos : ∀ θ, ∀ᵐ x ∂P θ, h x ≠ 0) (hh_fin : ∀ θ, ∀ᵐ x ∂P θ, h x ≠ ∞)
    (hwijs : ∀ θ₁ θ₀,
      (fun x ↦ ((P θ₁).map mX).rnDeriv ((P θ₀).map mX) (mX x)) =ᵐ[P θ₀]
        fun x ↦ (∫⁻ u, p (u • θ₁) x ∂ρ) / (∫⁻ u, p (u • θ₀) x ∂ρ))
    (hfactor_mS : ∀ θ₁ θ₀, ∃ ψ : YS → ℝ≥0∞, Measurable ψ ∧
      ∀ y : S, ψ (mS y) = (∫⁻ u, g (u • θ₁) y ∂ρ) / (∫⁻ u, g (u • θ₀) y ∂ρ)) :
    IsLikelihoodRatioSufficient (fun θ ↦ (P θ).map mX) f := by
  intro θ₁ θ₀
  obtain ⟨ψ, hψ_meas, hψ_eq⟩ := hfactor_mS θ₁ θ₀
  have hcomp_eq : (fun x ↦ ((P θ₁).map mX).rnDeriv ((P θ₀).map mX) (mX x))
      =ᵐ[P θ₀] fun x ↦ ψ (f (mX x)) := by
    filter_upwards [hwijs θ₁ θ₀, hh_pos θ₀, hh_fin θ₀] with x hwx hh0 hhfin
    rw [hwx, haarRatio_cancel_factor hfact θ₁ θ₀ hh0 hhfin, ← hψ_eq (s x), hf_comp x]
  have h_ae_mX : ((P θ₁).map mX).rnDeriv ((P θ₀).map mX)
      =ᵐ[(P θ₀).map mX] fun z ↦ ψ (f z) := by
    have hmeas_lhs : Measurable (((P θ₁).map mX).rnDeriv ((P θ₀).map mX)) :=
      Measure.measurable_rnDeriv _ _
    have hmeas_rhs : Measurable (fun z ↦ ψ (f z)) := hψ_meas.comp hf_meas
    rw [Filter.EventuallyEq, ae_map_iff hmX_meas.aemeasurable
      (measurableSet_eq_fun hmeas_lhs hmeas_rhs)]
    exact hcomp_eq
  have hmap_rn := rnDeriv_map_comp_eq_of_factors (h_ac θ₁ θ₀) hf_meas hψ_meas h_ae_mX
  exact h_ae_mX.trans hmap_rn.symm

omit [MeasurableSpace S] [MulAction G X] [MulAction G S] in
/-- **Proposition (algebraic factorization helper for
`\label{prop:max_inv_suff_kl_equivalence}`)**:
Algebraic helper deriving equality of KL divergences for `mX` and `mS ∘ s` from the Wijsman and
measurable-descent hypotheses of `stein_invariantly_sufficient`. Those hypotheses are discharged in
full locally compact generality in `SteinSufficiency.lean`
(`maxInv_suff_klDiv_eq_locallyCompact`). -/
theorem maxInv_suff_klDiv_eq {ρ : Measure G}
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {s : X → S} {mX : X → YX} (hmX_meas : Measurable mX)
    (h_ac : ∀ θ₁ θ₀, (P θ₁).map mX ≪ (P θ₀).map mX)
    {mS : S → YS} {f : YX → YS} (hf_meas : Measurable f) (hf_comp : ∀ x : X, f (mX x) = mS (s x))
    {p : Θ → X → ℝ≥0∞} {g : Θ → S → ℝ≥0∞} {h : X → ℝ≥0∞}
    (hfact : ∀ θ x, p θ x = g θ (s x) * h x)
    (hh_pos : ∀ θ, ∀ᵐ x ∂P θ, h x ≠ 0) (hh_fin : ∀ θ, ∀ᵐ x ∂P θ, h x ≠ ∞)
    (hwijs : ∀ θ₁ θ₀,
      (fun x ↦ ((P θ₁).map mX).rnDeriv ((P θ₀).map mX) (mX x)) =ᵐ[P θ₀]
        fun x ↦ (∫⁻ u, p (u • θ₁) x ∂ρ) / (∫⁻ u, p (u • θ₀) x ∂ρ))
    (hfactor_mS : ∀ θ₁ θ₀, ∃ ψ : YS → ℝ≥0∞, Measurable ψ ∧
      ∀ y : S, ψ (mS y) = (∫⁻ u, g (u • θ₁) y ∂ρ) / (∫⁻ u, g (u • θ₀) y ∂ρ))
    (θ₁ θ₀ : Θ) :
    klDiv ((P θ₁).map mX) ((P θ₀).map mX) =
      klDiv ((P θ₁).map (mS ∘ s)) ((P θ₀).map (mS ∘ s)) := by
  have hsuff := stein_invariantly_sufficient hmX_meas h_ac hf_meas hf_comp
    hfact hh_pos hh_fin hwijs hfactor_mS
  have hcomp_map : ∀ θ, ((P θ).map mX).map f = (P θ).map (mS ∘ s) := fun θ ↦ by
    rw [Measure.map_map hf_meas hmX_meas]
    congr 1
    ext x
    exact hf_comp x
  rw [← hcomp_map θ₁, ← hcomp_map θ₀]
  exact (hsuff.klDiv_map_eq hf_meas (h_ac θ₁ θ₀)).symm

omit [MeasurableSpace S] [MulAction G X] [MulAction G S] in
/-- **Corollary (algebraic factorization helper for `\label{cor:e-statistic-sufficiency}`)**:
Algebraic helper deriving `(P θ₀)`-a.e. equality of the likelihood ratios of `mX` and `mS ∘ s` from
the Wijsman and measurable-descent hypotheses of `stein_invariantly_sufficient`. Those hypotheses
and the GROW/REGROW optimality conclusion are discharged in full locally compact generality in
`SteinSufficiency.lean` (`eStatistic_sufficiency_locallyCompact`). -/
theorem maxInv_suff_rnDeriv_ae_eq {ρ : Measure G}
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {s : X → S} {mX : X → YX} (hmX_meas : Measurable mX)
    (h_ac : ∀ θ₁ θ₀, (P θ₁).map mX ≪ (P θ₀).map mX)
    {mS : S → YS} {f : YX → YS} (hf_meas : Measurable f) (hf_comp : ∀ x : X, f (mX x) = mS (s x))
    {p : Θ → X → ℝ≥0∞} {g : Θ → S → ℝ≥0∞} {h : X → ℝ≥0∞}
    (hfact : ∀ θ x, p θ x = g θ (s x) * h x)
    (hh_pos : ∀ θ, ∀ᵐ x ∂P θ, h x ≠ 0) (hh_fin : ∀ θ, ∀ᵐ x ∂P θ, h x ≠ ∞)
    (hwijs : ∀ θ₁ θ₀,
      (fun x ↦ ((P θ₁).map mX).rnDeriv ((P θ₀).map mX) (mX x)) =ᵐ[P θ₀]
        fun x ↦ (∫⁻ u, p (u • θ₁) x ∂ρ) / (∫⁻ u, p (u • θ₀) x ∂ρ))
    (hfactor_mS : ∀ θ₁ θ₀, ∃ ψ : YS → ℝ≥0∞, Measurable ψ ∧
      ∀ y : S, ψ (mS y) = (∫⁻ u, g (u • θ₁) y ∂ρ) / (∫⁻ u, g (u • θ₀) y ∂ρ))
    (θ₁ θ₀ : Θ) :
    (fun x ↦ ((P θ₁).map mX).rnDeriv ((P θ₀).map mX) (mX x)) =ᵐ[P θ₀]
      fun x ↦ ((P θ₁).map (mS ∘ s)).rnDeriv ((P θ₀).map (mS ∘ s)) (mS (s x)) := by
  have hsuff := stein_invariantly_sufficient hmX_meas h_ac hf_meas hf_comp
    hfact hh_pos hh_fin hwijs hfactor_mS
  have hcomp_map : ∀ θ, ((P θ).map mX).map f = (P θ).map (mS ∘ s) := fun θ ↦ by
    rw [Measure.map_map hf_meas hmX_meas]
    congr 1
    ext x
    exact hf_comp x
  have h_ae := hsuff θ₁ θ₀
  rw [hcomp_map θ₁, hcomp_map θ₀] at h_ae
  have hmeas_lhs : Measurable (((P θ₁).map mX).rnDeriv ((P θ₀).map mX)) :=
    Measure.measurable_rnDeriv _ _
  have hmeas_rhs : Measurable
      (fun z ↦ ((P θ₁).map (mS ∘ s)).rnDeriv ((P θ₀).map (mS ∘ s)) (f z)) :=
    (Measure.measurable_rnDeriv _ _).comp hf_meas
  rw [Filter.EventuallyEq, ae_map_iff hmX_meas.aemeasurable
    (measurableSet_eq_fun hmeas_lhs hmeas_rhs)] at h_ae
  filter_upwards [h_ae] with x hx
  simpa only [hf_comp x] using hx

omit [MeasurableSpace G] in
/-- Orbit-quotient specialization of C. Stein's theorem
(`\label{theo:stein_invariantly_sufficient}`, `\label{prop:max_inv_suff_kl_equivalence}`,
`\label{cor:e-statistic-sufficiency}`) for a finite group `G` with `mX = Quotient.mk''` and
`mS = Quotient.mk''`: here the Wijsman representation, the quotient factorization
`mS ∘ s = f ∘ mX`, and the descent of the `s`-side average ratio to `mS` are all derived directly
from `G`-invariance and Fisher–Neyman factorization without extra assumptions. -/
theorem finiteGroup_stein_quotient [Fintype G]
    [MeasurableConstSMul G X]
    {ν : Measure X} [SigmaFinite ν]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    (hP_inv : IsInvariantModel G P)
    {p : Θ → X → ℝ≥0∞} (hp_meas : ∀ θ, Measurable (p θ))
    (hP_dens : ∀ θ, P θ = ν.withDensity (p θ))
    (hp_shift : ∀ (u : G) (θ : Θ) (x : X), p (u • θ) x = p θ (u⁻¹ • x))
    {s : X → S} (hs_meas : Measurable s) (hs_eqv : ∀ (u : G) (x : X), s (u • x) = u • s x)
    {g : Θ → S → ℝ≥0∞} (hg_meas : ∀ θ, Measurable (g θ))
    (hg_shift : ∀ (u : G) (θ : Θ) (y : S), g (u • θ) y = g θ (u⁻¹ • y))
    {h : X → ℝ≥0∞} (hfact : ∀ θ x, p θ x = g θ (s x) * h x)
    (hh_pos : ∀ θ, ∀ᵐ x ∂P θ, h x ≠ 0) (hh_fin : ∀ θ, ∀ᵐ x ∂P θ, h x ≠ ∞)
    (h_ac_unif : ∀ θ₁ θ₀,
      finiteGroupUnifMixture (fun u : G ↦ P (u • θ₁)) ≪
        finiteGroupUnifMixture (fun u : G ↦ P (u • θ₀)))
    (θ₁ θ₀ : Θ) :
    let mX : X → MulAction.orbitRel.Quotient G X := Quotient.mk''
    let mS : S → MulAction.orbitRel.Quotient G S := Quotient.mk''
    klDiv ((P θ₁).map mX) ((P θ₀).map mX) =
      klDiv ((P θ₁).map (mS ∘ s)) ((P θ₀).map (mS ∘ s)) ∧
    (fun x ↦ ((P θ₁).map mX).rnDeriv ((P θ₀).map mX) (mX x)) =ᵐ[P θ₀]
      fun x ↦ ((P θ₁).map (mS ∘ s)).rnDeriv ((P θ₀).map (mS ∘ s)) (mS (s x)) := by
  let _ : MeasurableSpace G := ⊤
  let mX : X → MulAction.orbitRel.Quotient G X := Quotient.mk''
  let mS : S → MulAction.orbitRel.Quotient G S := Quotient.mk''
  have hmX_meas : Measurable mX := measurable_quotient_mk''
  have hmS_meas : Measurable mS := measurable_quotient_mk''
  have hmS_comp_inv : ∀ (u : G) (x : X), mS (s (u • x)) = mS (s x) :=
    fun u x ↦ by rw [hs_eqv u x]; exact MulAction.orbitRel.Quotient.quotient_smul_eq
  obtain ⟨f, hf_meas, hf_comp⟩ :=
    exists_measurable_descend_quotient (hmS_meas.comp hs_meas) hmS_comp_inv
  have hP_orbit : ∀ (θ : Θ) (u : G), P (u • θ) = (P ((1 : G) • θ)).map (u • ·) := fun θ u ↦ by
    rw [one_smul]; exact (hP_inv u θ).symm
  have hp_orbit : ∀ (θ : Θ) (u : G) (x : X), p (u • θ) x = p ((1 : G) • θ) (u⁻¹ • x) :=
    fun θ u x ↦ by rw [one_smul]; exact hp_shift u θ x
  have hhw : ∑ _ : G, (Fintype.card G : ℝ≥0∞)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)
  have h_ac_mX : ∀ a b : Θ, (P a).map mX ≪ (P b).map mX := by
    intro a b
    have hPa : (finiteGroupUnifMixture (fun u : G ↦ P (u • a))).map mX = (P a).map mX := by
      have h := finiteGroupMixture_map_invariant (P := fun u : G ↦ P (u • a))
        (hP_orbit a) hhw hmX_meas (fun _ _ ↦ MulAction.orbitRel.Quotient.quotient_smul_eq)
      rw [one_smul] at h
      exact h
    have hPb : (finiteGroupUnifMixture (fun u : G ↦ P (u • b))).map mX = (P b).map mX := by
      have h := finiteGroupMixture_map_invariant (P := fun u : G ↦ P (u • b))
        (hP_orbit b) hhw hmX_meas (fun _ _ ↦ MulAction.orbitRel.Quotient.quotient_smul_eq)
      rw [one_smul] at h
      exact h
    rw [← hPa, ← hPb]
    exact (h_ac_unif a b).map hmX_meas
  have hwijs : ∀ a b : Θ,
      (fun x ↦ ((P a).map mX).rnDeriv ((P b).map mX) (mX x)) =ᵐ[P b]
        fun x ↦
          (∫⁻ u : G, p (u • a) x ∂Measure.count) / (∫⁻ u : G, p (u • b) x ∂Measure.count) := by
    intro a b
    have hw_ae := finiteGroup_wijsman_rnDeriv
      (P := fun u : G ↦ P (u • b)) (Q := fun u : G ↦ P (u • a))
      (hP_orbit b) (hP_orbit a) (fun u ↦ hp_meas (u • b)) (fun u ↦ hp_meas (u • a))
      (fun u ↦ hP_dens (u • b)) (fun u ↦ hP_dens (u • a))
      (hp_orbit b) (hp_orbit a) (h_ac_unif a b)
    simp only [one_smul] at hw_ae
    have hPb_ac : P b ≪ finiteGroupUnifMixture (fun u : G ↦ P (u • b)) := by
      intro E hE
      rw [finiteGroupUnifMixture_apply] at hE
      have hterm : (Fintype.card G : ℝ≥0∞)⁻¹ * P ((1 : G) • b) E = 0 :=
        Finset.sum_eq_zero_iff.mp hE 1 (Finset.mem_univ 1)
      have hc0 : (Fintype.card G : ℝ≥0∞)⁻¹ ≠ 0 :=
        ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
      simpa only [one_smul] using (mul_eq_zero.mp hterm).resolve_left hc0
    filter_upwards [hPb_ac hw_ae] with x hx
    rw [hx, lintegral_count, lintegral_count, tsum_fintype, tsum_fintype]
  have hfactor_mS : ∀ a b : Θ, ∃ ψ : MulAction.orbitRel.Quotient G S → ℝ≥0∞, Measurable ψ ∧
      ∀ y : S, ψ (mS y) =
        (∫⁻ u : G, g (u • a) y ∂Measure.count) / (∫⁻ u : G, g (u • b) y ∂Measure.count) := by
    intro a b
    have hfun_eq : ∀ y : S,
        (∫⁻ u : G, g (u • a) y ∂Measure.count) / (∫⁻ u : G, g (u • b) y ∂Measure.count) =
          (∑ u : G, g (u • a) y) / (∑ u : G, g (u • b) y) := fun y ↦ by
      rw [lintegral_count, lintegral_count, tsum_fintype, tsum_fintype]
    have hmeas_r : Measurable (fun y : S ↦ (∑ u : G, g (u • a) y) / (∑ u : G, g (u • b) y)) :=
      (Finset.measurable_sum _ fun u _ ↦ hg_meas (u • a)).div
        (Finset.measurable_sum _ fun u _ ↦ hg_meas (u • b))
    have hinv_r : ∀ (v : G) (y : S),
        (∑ u : G, g (u • a) (v • y)) / (∑ u : G, g (u • b) (v • y)) =
          (∑ u : G, g (u • a) y) / (∑ u : G, g (u • b) y) := by
      intro v y
      have hg_orbit : ∀ c : Θ, ∀ u y, g (u • c) y = g ((1 : G) • c) (u⁻¹ • y) :=
        fun c u y ↦ by rw [one_smul]; exact hg_shift u c y
      rw [sum_shift_invariant (hg_orbit a) v y, sum_shift_invariant (hg_orbit b) v y]
    obtain ⟨ψ, hψ_meas, hψ_eq⟩ := exists_measurable_descend_quotient hmeas_r hinv_r
    exact ⟨ψ, hψ_meas, fun y ↦ (hψ_eq y).trans (hfun_eq y).symm⟩
  exact ⟨maxInv_suff_klDiv_eq (ρ := Measure.count) (s := s) hmX_meas h_ac_mX hf_meas
      hf_comp hfact hh_pos hh_fin hwijs hfactor_mS θ₁ θ₀,
    maxInv_suff_rnDeriv_ae_eq (ρ := Measure.count) (s := s) hmX_meas h_ac_mX hf_meas
      hf_comp hfact hh_pos hh_fin hwijs hfactor_mS θ₁ θ₀⟩

end SteinTheorem

end SufficiencyAndStein

/-! ### 4. Concrete intended-domain witness: sign-flip `ℤˣ` action on `ℝ × ℝ` -/

section ConcreteWitness

private lemma units_int_smul_real (u : ℤˣ) (x : ℝ) : u • x = ((u : ℤ) : ℝ) * x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Units.smul_def]

private lemma units_int_smul_prod (u : ℤˣ) (z : ℝ × ℝ) :
    u • z = (((u : ℤ) : ℝ) * z.1, ((u : ℤ) : ℝ) * z.2) :=
  Prod.ext (units_int_smul_real u z.1) (units_int_smul_real u z.2)

private lemma instMeasurableConstSMul_unitsInt_prod : MeasurableConstSMul ℤˣ (ℝ × ℝ) :=
  ⟨fun u ↦ by
    have hfun : (fun z : ℝ × ℝ ↦ u • z) = fun z ↦ (((u : ℤ) : ℝ) * z.1, ((u : ℤ) : ℝ) * z.2) :=
      funext (units_int_smul_prod u)
    rw [hfun]; fun_prop⟩

private lemma instMeasurableConstSMul_unitsInt_real : MeasurableConstSMul ℤˣ ℝ :=
  ⟨fun u ↦ by
    have hfun : (fun x : ℝ ↦ u • x) = fun x ↦ ((u : ℤ) : ℝ) * x :=
      funext (units_int_smul_real u)
    rw [hfun]; fun_prop⟩

private noncomputable def signFlipNu : Measure (ℝ × ℝ) :=
  Measure.dirac (1, 1) + Measure.dirac (-1, -1) + Measure.dirac (2, 1) + Measure.dirac (-2, -1)

private noncomputable def signFlipBaseDens (a b c d : ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  if x = 1 then a else if x = -1 then b else if x = 2 then c else if x = -2 then d else 0

private lemma measurable_signFlipBaseDens (a b c d : ℝ≥0∞) :
    Measurable (signFlipBaseDens a b c d) := by
  unfold signFlipBaseDens
  refine Measurable.ite (measurableSet_singleton 1) measurable_const ?_
  refine Measurable.ite (measurableSet_singleton (-1)) measurable_const ?_
  refine Measurable.ite (measurableSet_singleton 2) measurable_const ?_
  exact Measurable.ite (measurableSet_singleton (-2)) measurable_const measurable_const

private lemma signFlipNu_map_smul (u : ℤˣ) : signFlipNu.map (u • ·) = signFlipNu := by
  have _ : MeasurableConstSMul ℤˣ (ℝ × ℝ) := instMeasurableConstSMul_unitsInt_prod
  rcases Int.units_eq_one_or u with rfl | rfl
  · have hid : ((1 : ℤˣ) • · : ℝ × ℝ → ℝ × ℝ) = id := funext fun z ↦ one_smul ℤˣ z
    rw [hid, Measure.map_id]
  · have hmeas : Measurable ((-1 : ℤˣ) • · : ℝ × ℝ → ℝ × ℝ) := measurable_const_smul (-1 : ℤˣ)
    have hdir : ∀ z : ℝ × ℝ, (Measure.dirac z).map ((-1 : ℤˣ) • ·) = Measure.dirac (-z.1, -z.2) :=
      fun z ↦ by rw [Measure.map_dirac' hmeas z, units_int_smul_prod]; simp
    simp only [signFlipNu, Measure.map_add _ _ hmeas, hdir]
    norm_num
    abel

private lemma signFlipNu_withDensity_univ {a b c d : ℝ≥0∞} (hsum : a + b + c + d = 1) :
    IsProbabilityMeasure
      (signFlipNu.withDensity (fun z : ℝ × ℝ ↦ signFlipBaseDens a b c d z.1)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp only [signFlipNu, lintegral_add_measure, lintegral_dirac, signFlipBaseDens]
  norm_num
  exact hsum

private lemma signFlipNu_ac_withDensity {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f)
    (h1 : f (1, 1) ≠ 0) (h2 : f (-1, -1) ≠ 0) (h3 : f (2, 1) ≠ 0) (h4 : f (-2, -1) ≠ 0)
    {A : Set (ℝ × ℝ)} (hA : signFlipNu.withDensity f A = 0) : signFlipNu A = 0 := by
  have hwd_add : ∀ (μ₁ μ₂ : Measure (ℝ × ℝ)),
      (μ₁ + μ₂).withDensity f A = μ₁.withDensity f A + μ₂.withDensity f A := fun μ₁ μ₂ ↦ by
    rw [withDensity_add_measure, add_apply]
  have hnotmem : ∀ z : ℝ × ℝ, (Measure.dirac z).withDensity f A = 0 → f z ≠ 0 → z ∉ A := by
    intro z hdz hfz hmem
    have hsing : (Measure.dirac z).withDensity f {z} = f z := by
      rw [withDensity_apply _ (measurableSet_singleton z),
        setLIntegral_dirac' hf (measurableSet_singleton z)]
      simp
    have hle : f z ≤ 0 := by
      rw [← hsing, ← hdz]
      exact measure_mono (Set.singleton_subset_iff.mpr hmem)
    exact hfz (nonpos_iff_eq_zero.mp hle)
  have hsum : (Measure.dirac (1, 1)).withDensity f A + (Measure.dirac (-1, -1)).withDensity f A +
      (Measure.dirac (2, 1)).withDensity f A + (Measure.dirac (-2, -1)).withDensity f A = 0 := by
    simpa only [signFlipNu, hwd_add] using hA
  have hz123 := (add_eq_zero.mp hsum).1
  have hz12 := (add_eq_zero.mp hz123).1
  have ha1 := hnotmem (1, 1) (add_eq_zero.mp hz12).1 h1
  have ha2 := hnotmem (-1, -1) (add_eq_zero.mp hz12).2 h2
  have ha3 := hnotmem (2, 1) (add_eq_zero.mp hz123).2 h3
  have ha4 := hnotmem (-2, -1) (add_eq_zero.mp hsum).2 h4
  simp only [signFlipNu, add_apply, Measure.dirac_apply, Set.indicator_of_notMem ha1,
    Set.indicator_of_notMem ha2, Set.indicator_of_notMem ha3, Set.indicator_of_notMem ha4, add_zero]

private lemma signFlipBaseDens_pos_atoms {a b c d : ℝ≥0∞}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (u : ℤˣ) :
    signFlipBaseDens a b c d (u⁻¹ • ((1 : ℝ), (1 : ℝ))).1 ≠ 0 ∧
    signFlipBaseDens a b c d (u⁻¹ • ((-1 : ℝ), (-1 : ℝ))).1 ≠ 0 ∧
    signFlipBaseDens a b c d (u⁻¹ • ((2 : ℝ), (1 : ℝ))).1 ≠ 0 ∧
    signFlipBaseDens a b c d (u⁻¹ • ((-2 : ℝ), (-1 : ℝ))).1 ≠ 0 := by
  have hpos : ∀ x : ℝ, (x = 1 ∨ x = -1 ∨ x = 2 ∨ x = -2) → signFlipBaseDens a b c d x ≠ 0 := by
    rintro x (rfl | rfl | rfl | rfl)
    · simp only [signFlipBaseDens, ↓reduceIte]; exact ha
    · norm_num [signFlipBaseDens]; exact hb
    · norm_num [signFlipBaseDens]; exact hc
    · norm_num [signFlipBaseDens]; exact hd
  have hmem : ∀ z : ℝ × ℝ, (z.1 = 1 ∨ z.1 = -1 ∨ z.1 = 2 ∨ z.1 = -2) →
      (u⁻¹ • z).1 = 1 ∨ (u⁻¹ • z).1 = -1 ∨ (u⁻¹ • z).1 = 2 ∨ (u⁻¹ • z).1 = -2 := by
    intro z hz
    rcases Int.units_eq_one_or u with rfl | rfl
    · simpa using hz
    · rw [inv_neg, inv_one, units_int_smul_prod]
      rcases hz with h | h | h | h <;> simp [h]
  exact ⟨hpos _ (hmem (1, 1) (by simp)), hpos _ (hmem (-1, -1) (by simp)),
    hpos _ (hmem (2, 1) (by simp)), hpos _ (hmem (-2, -1) (by simp))⟩

/-- Concrete non-vacuity witness on `X = ℝ × ℝ` with the finite group `G = ℤˣ = {±1}` acting
by componentwise sign flip (`Units.instSMul`), dominating `G`-invariant discrete measure `ν`
supported on two orbits `{(1, 1), (-1, -1)}` and `{(2, 1), (-2, -1)}`, `G`-equivariant sufficient
statistic `s = Prod.fst : ℝ × ℝ → ℝ`, and non-uniform probability models `P_u, Q_u` with
`P_1 ≠ Q_1` having distinct orbit masses `(3/4, 1/4)` vs `(1/4, 3/4)` and non-constant density
within orbits. Verifies maximal invariance of `|·|` on `ℝ`, model invariance, the finite-group
Wijsman KL identity, strictly positive KL divergence with uniform-prior optimality, and C. Stein's
invariant sufficiency theorem. -/
theorem signFlipWitness_invariance_wijsman_sufficiency :
    let s : ℝ × ℝ → ℝ := Prod.fst
    let mS : ℝ → ℝ := fun x ↦ |x|
    ∃ (ν : Measure (ℝ × ℝ)) (P Q : ℤˣ → Measure (ℝ × ℝ))
      (p q : ℤˣ → ℝ × ℝ → ℝ≥0∞),
      SigmaFinite ν ∧
      (∀ u, IsProbabilityMeasure (P u)) ∧
      (∀ u, IsProbabilityMeasure (Q u)) ∧
      (∀ u, P u = (P 1).map (u • ·)) ∧
      (∀ u, Q u = (Q 1).map (u • ·)) ∧
      (∀ u, P u = ν.withDensity (p u)) ∧
      (∀ u, Q u = ν.withDensity (q u)) ∧
      IsMaximalInvariant ℤˣ mS ∧
      (∀ (u : ℤˣ) (z : ℝ × ℝ), s (u • z) = u • s z) ∧
      (klDiv (finiteGroupUnifMixture Q) (finiteGroupUnifMixture P) =
        klDiv ((Q 1).map (Quotient.mk'' : ℝ × ℝ → MulAction.orbitRel.Quotient ℤˣ (ℝ × ℝ)))
          ((P 1).map (Quotient.mk'' : ℝ × ℝ → MulAction.orbitRel.Quotient ℤˣ (ℝ × ℝ)))) ∧
      (klDiv (finiteGroupUnifMixture Q) (finiteGroupUnifMixture P) ≠ 0) ∧
      (∀ w₀ w₁ : ℤˣ → ℝ≥0∞, ∑ u : ℤˣ, w₀ u = 1 → ∑ u : ℤˣ, w₁ u = 1 →
        klDiv (finiteGroupUnifMixture Q) (finiteGroupUnifMixture P) ≤
          klDiv (finiteGroupMixture Q w₁) (finiteGroupMixture P w₀)) ∧
      (klDiv ((Q 1).map (Quotient.mk'' : ℝ × ℝ → MulAction.orbitRel.Quotient ℤˣ (ℝ × ℝ)))
          ((P 1).map (Quotient.mk'' : ℝ × ℝ → MulAction.orbitRel.Quotient ℤˣ (ℝ × ℝ))) =
        klDiv ((Q 1).map (Quotient.mk'' ∘ s : ℝ × ℝ → MulAction.orbitRel.Quotient ℤˣ ℝ))
          ((P 1).map (Quotient.mk'' ∘ s : ℝ × ℝ → MulAction.orbitRel.Quotient ℤˣ ℝ))) := by
  have _ : MeasurableConstSMul ℤˣ (ℝ × ℝ) := instMeasurableConstSMul_unitsInt_prod
  have _ : MeasurableConstSMul ℤˣ ℝ := instMeasurableConstSMul_unitsInt_real
  have _ : IsFiniteMeasure signFlipNu := by unfold signFlipNu; infer_instance
  let gp₁ := signFlipBaseDens (1 / 2) (1 / 4) (1 / 8) (1 / 8)
  let gq₁ := signFlipBaseDens (1 / 6) (1 / 12) (3 / 8) (3 / 8)
  let p : ℤˣ → ℝ × ℝ → ℝ≥0∞ := fun u z ↦ gp₁ (u⁻¹ • z).1
  let q : ℤˣ → ℝ × ℝ → ℝ≥0∞ := fun u z ↦ gq₁ (u⁻¹ • z).1
  let P : ℤˣ → Measure (ℝ × ℝ) := fun u ↦ signFlipNu.withDensity (p u)
  let Q : ℤˣ → Measure (ℝ × ℝ) := fun u ↦ signFlipNu.withDensity (q u)
  have hgp₁_m : Measurable gp₁ := measurable_signFlipBaseDens _ _ _ _
  have hgq₁_m : Measurable gq₁ := measurable_signFlipBaseDens _ _ _ _
  have hp_meas : ∀ u, Measurable (p u) :=
    fun u ↦ (hgp₁_m.comp measurable_fst).comp (measurable_const_smul u⁻¹)
  have hq_meas : ∀ u, Measurable (q u) :=
    fun u ↦ (hgq₁_m.comp measurable_fst).comp (measurable_const_smul u⁻¹)
  have hP1 : P 1 = signFlipNu.withDensity (fun z : ℝ × ℝ ↦ gp₁ z.1) := by
    change signFlipNu.withDensity (fun z ↦ gp₁ ((1 : ℤˣ)⁻¹ • z).1) = _; simp
  have hQ1 : Q 1 = signFlipNu.withDensity (fun z : ℝ × ℝ ↦ gq₁ z.1) := by
    change signFlipNu.withDensity (fun z ↦ gq₁ ((1 : ℤˣ)⁻¹ • z).1) = _; simp
  have hP_inv : ∀ u : ℤˣ, P u = (P 1).map (u • ·) := fun u ↦ by
    rw [hP1, map_smul_withDensity_of_invariant signFlipNu_map_smul _ u]
  have hQ_inv : ∀ u : ℤˣ, Q u = (Q 1).map (u • ·) := fun u ↦ by
    rw [hQ1, map_smul_withDensity_of_invariant signFlipNu_map_smul _ u]
  have hP1_prob : IsProbabilityMeasure (P 1) := by
    rw [hP1]
    refine signFlipNu_withDensity_univ ?_
    rw [show (1 : ℝ≥0∞) / 2 + 1 / 4 + 1 / 8 + 1 / 8 = ENNReal.ofReal (1 / 2 + 1 / 4 + 1 / 8 + 1 / 8)
      by rw [ENNReal.ofReal_add (by norm_num) (by norm_num),
        ENNReal.ofReal_add (by norm_num) (by norm_num),
        ENNReal.ofReal_add (by norm_num) (by norm_num)]; simp]
    norm_num
  have hQ1_prob : IsProbabilityMeasure (Q 1) := by
    rw [hQ1]
    refine signFlipNu_withDensity_univ ?_
    rw [show (1 : ℝ≥0∞) / 6 + 1 / 12 + 3 / 8 + 3 / 8 =
        ENNReal.ofReal (1 / 6 + 1 / 12 + 3 / 8 + 3 / 8) by
      rw [ENNReal.ofReal_add (by norm_num) (by norm_num),
        ENNReal.ofReal_add (by norm_num) (by norm_num),
        ENNReal.ofReal_add (by norm_num) (by norm_num)]
      simp [ENNReal.ofReal_div_of_pos]]
    norm_num
  have hP_prob : ∀ u, IsProbabilityMeasure (P u) := fun u ↦ by
    rw [hP_inv u]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_const_smul u).aemeasurable).mpr hP1_prob
  have hQ_prob : ∀ u, IsProbabilityMeasure (Q u) := fun u ↦ by
    rw [hQ_inv u]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_const_smul u).aemeasurable).mpr hQ1_prob
  have hp_shift : ∀ u z, p u z = p 1 (u⁻¹ • z) := fun u z ↦ by
    change gp₁ (u⁻¹ • z).1 = gp₁ ((1 : ℤˣ)⁻¹ • (u⁻¹ • z)).1; simp
  have hq_shift : ∀ u z, q u z = q 1 (u⁻¹ • z) := fun u z ↦ by
    change gq₁ (u⁻¹ • z).1 = gq₁ ((1 : ℤˣ)⁻¹ • (u⁻¹ • z)).1; simp
  have hp_pos : ∀ u : ℤˣ, p u (1, 1) ≠ 0 ∧ p u (-1, -1) ≠ 0 ∧ p u (2, 1) ≠ 0 ∧ p u (-2, -1) ≠ 0 :=
    fun u ↦ signFlipBaseDens_pos_atoms (by norm_num) (by norm_num) (by norm_num) (by norm_num) u
  have hq_pos : ∀ u : ℤˣ, q u (1, 1) ≠ 0 ∧ q u (-1, -1) ≠ 0 ∧ q u (2, 1) ≠ 0 ∧ q u (-2, -1) ≠ 0 :=
    fun u ↦ signFlipBaseDens_pos_atoms (by norm_num) (by norm_num) (by norm_num) (by norm_num) u
  have h_ac_unif : finiteGroupUnifMixture Q ≪ finiteGroupUnifMixture P := by
    intro A hA
    rw [finiteGroupUnifMixture_apply] at hA ⊢
    have hP1A : P 1 A = 0 :=
      (mul_eq_zero.mp (Finset.sum_eq_zero_iff.mp hA 1 (Finset.mem_univ 1))).resolve_left
        (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    obtain ⟨h1, h2, h3, h4⟩ := hp_pos 1
    have hνA : signFlipNu A = 0 := signFlipNu_ac_withDensity (hp_meas 1) h1 h2 h3 h4 hP1A
    exact Finset.sum_eq_zero fun u _ ↦ by rw [(withDensity_absolutelyContinuous _ _) hνA, mul_zero]
  have hmS_max : IsMaximalInvariant ℤˣ (fun x : ℝ ↦ |x|) :=
    ⟨fun u x ↦ by rw [units_int_smul_real]; rcases Int.units_eq_one_or u with rfl | rfl <;> simp,
      fun x₁ x₂ hx ↦ (abs_eq_abs.mp hx).elim (fun h ↦ ⟨1, by simp [h]⟩)
        (fun h ↦ ⟨-1, by rw [units_int_smul_real]; simp [h]⟩)⟩
  have hs_eqv : ∀ (u : ℤˣ) (z : ℝ × ℝ), (u • z).1 = u • z.1 :=
    fun u z ↦ by rw [units_int_smul_prod, units_int_smul_real]
  have hkl_min := finiteGroup_klDiv_min_attained_unif hP_inv hQ_inv hp_meas hq_meas
    (fun _ ↦ rfl) (fun _ ↦ rfl) hp_shift hq_shift h_ac_unif
  have hkl_ne_zero : klDiv (finiteGroupUnifMixture Q) (finiteGroupUnifMixture P) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun μ : Measure (ℝ × ℝ) ↦ μ {(1, 1)}) (klDiv_eq_zero_iff.mp h0)
    have hpt : ∀ (f : ℝ × ℝ → ℝ≥0∞), Measurable f → signFlipNu.withDensity f {(1, 1)} = f (1, 1) :=
      fun f hf ↦ by
        rw [withDensity_apply _ (measurableSet_singleton (1, 1))]
        simp only [signFlipNu, Measure.restrict_add, lintegral_add_measure,
          setLIntegral_dirac' hf (measurableSet_singleton (1, 1))]
        norm_num
    have hsum_u : ∀ F : ℤˣ → ℝ≥0∞, ∑ u : ℤˣ, F u = F 1 + F (-1) := fun F ↦ by
      rw [show (Finset.univ : Finset ℤˣ) = {1, -1} by ext u; simp [Int.units_eq_one_or u],
        Finset.sum_pair (by decide)]
    simp only [finiteGroupUnifMixture_apply, P, Q, hpt _ (hp_meas _), hpt _ (hq_meas _),
      hsum_u] at h1
    have h2 : q 1 (1, 1) + q (-1) (1, 1) = p 1 (1, 1) + p (-1) (1, 1) :=
      (ENNReal.mul_right_inj (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
        (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))).mp
        (by simpa only [mul_add] using h1)
    have hvals : q 1 (1, 1) = 1 / 6 ∧ q (-1) (1, 1) = 1 / 12 ∧
        p 1 (1, 1) = 1 / 2 ∧ p (-1) (1, 1) = 1 / 4 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · change signFlipBaseDens _ _ _ _ ((1 : ℤˣ)⁻¹ • ((1 : ℝ), (1 : ℝ))).1 = 1 / 6
        rw [inv_one, one_smul]; simp [signFlipBaseDens]
      · change signFlipBaseDens _ _ _ _ ((-1 : ℤˣ)⁻¹ • ((1 : ℝ), (1 : ℝ))).1 = 1 / 12
        rw [inv_neg, inv_one, units_int_smul_prod]; norm_num [signFlipBaseDens]
      · change signFlipBaseDens _ _ _ _ ((1 : ℤˣ)⁻¹ • ((1 : ℝ), (1 : ℝ))).1 = 1 / 2
        rw [inv_one, one_smul]; simp [signFlipBaseDens]
      · change signFlipBaseDens _ _ _ _ ((-1 : ℤˣ)⁻¹ • ((1 : ℝ), (1 : ℝ))).1 = 1 / 4
        rw [inv_neg, inv_one, units_int_smul_prod]; norm_num [signFlipBaseDens]
    rw [hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2] at h2
    have hL : (1 : ℝ≥0∞) / 6 + 1 / 12 = ENNReal.ofReal (1 / 4) := by
      rw [show (1 / 4 : ℝ) = 1 / 6 + 1 / 12 by norm_num]; simp [ENNReal.ofReal_add]
    have hR : (1 : ℝ≥0∞) / 2 + 1 / 4 = ENNReal.ofReal (3 / 4) := by
      rw [show (3 / 4 : ℝ) = 1 / 2 + 1 / 4 by norm_num]; simp [ENNReal.ofReal_add]
    rw [hL, hR, ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)] at h2
    norm_num at h2
  -- Verify C. Stein's theorem on the combined two-orbit family `Θ_w = Bool × ℤˣ`
  let Θ_w := Bool × ℤˣ
  let _ : MulAction ℤˣ Θ_w :=
    { smul := fun u θ ↦ (θ.1, u * θ.2)
      one_smul := fun ⟨_, v⟩ ↦ Prod.ext rfl (one_mul v)
      mul_smul := fun u v ⟨_, w⟩ ↦ Prod.ext rfl (mul_assoc u v w) }
  let M_w : Θ_w → Measure (ℝ × ℝ) := fun θ ↦ if θ.1 then Q θ.2 else P θ.2
  let pm_w : Θ_w → ℝ × ℝ → ℝ≥0∞ := fun θ z ↦ if θ.1 then q θ.2 z else p θ.2 z
  let gm_w : Θ_w → ℝ → ℝ≥0∞ := fun θ x ↦ if θ.1 then gq₁ (θ.2⁻¹ • x) else gp₁ (θ.2⁻¹ • x)
  have hM_prob : ∀ θ : Θ_w, IsProbabilityMeasure (M_w θ) :=
    fun ⟨b, _⟩ ↦ by cases b <;> simpa [M_w] using (by infer_instance)
  have hM_inv : IsInvariantModel ℤˣ M_w := fun u ⟨b, v⟩ ↦ by
    cases b
    · change (P v).map (u • ·) = P (u * v)
      rw [hP_inv v, hP_inv (u * v), Measure.map_map (measurable_const_smul u)
        (measurable_const_smul v)]
      congr 1; exact funext fun z ↦ (mul_smul u v z).symm
    · change (Q v).map (u • ·) = Q (u * v)
      rw [hQ_inv v, hQ_inv (u * v), Measure.map_map (measurable_const_smul u)
        (measurable_const_smul v)]
      congr 1; exact funext fun z ↦ (mul_smul u v z).symm
  have h_ac_w : ∀ θ₁ θ₀ : Θ_w,
      finiteGroupUnifMixture (fun u : ℤˣ ↦ M_w (u • θ₁)) ≪
        finiteGroupUnifMixture (fun u : ℤˣ ↦ M_w (u • θ₀)) := by
    intro ⟨b₁, v₁⟩ ⟨b₀, v₀⟩ A hA
    rw [finiteGroupUnifMixture_apply] at hA ⊢
    have hM0A : M_w (b₀, v₀) A = 0 := by
      have hz := (mul_eq_zero.mp (Finset.sum_eq_zero_iff.mp hA 1 (Finset.mem_univ 1))).resolve_left
        (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
      simpa only [one_smul] using hz
    have hνA : signFlipNu A = 0 := by
      cases b₀
      · obtain ⟨h1, h2, h3, h4⟩ := hp_pos v₀
        exact signFlipNu_ac_withDensity (hp_meas v₀) h1 h2 h3 h4 hM0A
      · obtain ⟨h1, h2, h3, h4⟩ := hq_pos v₀
        exact signFlipNu_ac_withDensity (hq_meas v₀) h1 h2 h3 h4 hM0A
    exact Finset.sum_eq_zero fun u _ ↦ by
      have hmu : M_w (u • (b₁, v₁)) A = 0 := by
        cases b₁ <;> exact (withDensity_absolutelyContinuous _ _) hνA
      rw [hmu, mul_zero]
  have hstein := finiteGroup_stein_quotient (G := ℤˣ) (Θ := Θ_w) (p := pm_w) (g := gm_w) hM_inv
    (fun ⟨b, u⟩ ↦ by cases b with | false => exact hp_meas u | true => exact hq_meas u)
    (fun ⟨b, _⟩ ↦ by cases b <;> rfl)
    (fun u ⟨b, v⟩ z ↦ by
      cases b
      · change gp₁ ((u * v)⁻¹ • z).1 = gp₁ (v⁻¹ • (u⁻¹ • z)).1; rw [mul_inv_rev, mul_smul]
      · change gq₁ ((u * v)⁻¹ • z).1 = gq₁ (v⁻¹ • (u⁻¹ • z)).1; rw [mul_inv_rev, mul_smul])
    measurable_fst hs_eqv
    (fun ⟨b, u⟩ ↦ by
      cases b
      · exact hgp₁_m.comp (measurable_const_smul u⁻¹)
      · exact hgq₁_m.comp (measurable_const_smul u⁻¹))
    (fun u ⟨b, v⟩ x ↦ by
      cases b
      · change gp₁ ((u * v)⁻¹ • x) = gp₁ (v⁻¹ • (u⁻¹ • x)); rw [mul_inv_rev, mul_smul]
      · change gq₁ ((u * v)⁻¹ • x) = gq₁ (v⁻¹ • (u⁻¹ • x)); rw [mul_inv_rev, mul_smul])
    (fun ⟨b, u⟩ z ↦ by
      cases b
      · change gp₁ (u⁻¹ • z).1 = gp₁ (u⁻¹ • z.1) * 1; rw [mul_one, hs_eqv]
      · change gq₁ (u⁻¹ • z).1 = gq₁ (u⁻¹ • z.1) * 1; rw [mul_one, hs_eqv])
    (fun _ ↦ ae_of_all _ fun _ ↦ one_ne_zero)
    (fun _ ↦ ae_of_all _ fun _ ↦ ENNReal.one_ne_top)
    h_ac_w (true, 1) (false, 1)
  exact ⟨signFlipNu, P, Q, p, q, inferInstance, hP_prob, hQ_prob, hP_inv, hQ_inv,
    fun _ ↦ rfl, fun _ ↦ rfl, hmS_max, hs_eqv, hkl_min.2, hkl_ne_zero, hkl_min.1, hstein.1⟩

end ConcreteWitness

end Papers.arxiv_2208_07610
