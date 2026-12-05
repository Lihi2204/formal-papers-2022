module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Di Persio, Yuri Kondratiev, Viktorya
   Vardanyan, "Classical gases with singular densities", arXiv:2212.11902 (v1),
   https://arxiv.org/abs/2212.11902. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11902.PlatoMinlos
public import Papers.arxiv_2212_11902.ConeDensity
public import Papers.arxiv_2212_11902.ConeKTransformOps

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lebesgue–Poisson Minlos / Campbell–Mecke Identities on `𝕂_0(ℝ^d)`

Formalization of Lemma 4.11 for `ℒ_σ` on `𝕂_0(ℝ^d)` in *Classical gases with
singular densities* (`arXiv:2212.11902v1`), transferred from `Π_0(ℝ^d_0 × ℝ^d)` via
`reflectFiniteEquiv` under standard Lean axioms (`main.tex` lines 999–1018).

## Main declarations

- `FiniteRadonCone.unionLeft`, `DiscreteRadonCone.unionLeft`,
  `FiniteRadonCone.window_reflectFiniteEquiv`, `sum_powerset_window_reflectFiniteEquiv`,
  `ae_disjoint_support_conePoissonMeasure`, `ae_disjoint_support_lebesguePoissonMeasureK0`.
- `lintegral_lebesguePoissonMeasureK0_mul_union`, `integral_lebesguePoissonMeasureK0_mul_union`,
  `integral_lebesguePoissonMeasureK0_mul_union_of_integrable_sum` (Minlos part 1).
- `sum_supportFinset_velAtPunctured`, `lintegral_lebesguePoissonMeasureK0_sum_pts`,
  `integral_lebesguePoissonMeasureK0_sum_pts`,
  `integral_lebesguePoissonMeasureK0_sum_pts_of_integrable_sum` (Minlos part 2).

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2212_11902

private lemma finitePlato_snd_injOn {d : ℕ} (γ : FinitePlatoSpace d) :
    Set.InjOn Prod.snd (γ.toFinset : Set (PhaseSpace d)) := fun _ hp₁ _ hp₂ hx ↦
  Prod.ext (isPinpointed_iff.mp γ.isPinpointed
    (γ.toPlato.pts_def ▸ γ.pts_def ▸ FinitePlatoSpace.mem_toFinset.mp hp₁)
    (γ.toPlato.pts_def ▸ γ.pts_def ▸ FinitePlatoSpace.mem_toFinset.mp hp₂) hx) hx

private lemma finiteRadonCone_support_eq_spatialSupport {d : ℕ} (η : FiniteRadonCone d) :
    η.support = (reflectFiniteEquiv.symm η).toPlato.spatialSupport := by
  conv_lhs => rw [← reflectFiniteEquiv.apply_symm_apply η, support_reflectFiniteEquiv]

private lemma spatialSupport_unionLeft_aux {d : ℕ} {P₁ P₂ : Set (PhaseSpace d)}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : ∀ x, x ∈ S ↔ ∃ v, (v, x) ∈ P₁) :
    Prod.snd '' (P₁ ∪ {p ∈ P₂ | p.2 ∉ S}) = (Prod.snd '' P₁) ∪ (Prod.snd '' P₂) := by
  ext x; simp only [mem_image, mem_union, mem_sep_iff, Prod.exists, exists_eq_right]
  refine ⟨by rintro ⟨v, h | ⟨h, _⟩⟩; exacts [Or.inl ⟨v, h⟩, Or.inr ⟨v, h⟩], ?_⟩
  rintro (⟨v, h⟩ | ⟨v, h⟩); · exact ⟨v, Or.inl h⟩
  · by_cases hx : x ∈ S
    · obtain ⟨w, hw⟩ := (hS x).mp hx; exact ⟨w, Or.inl hw⟩
    · exact ⟨v, Or.inr ⟨h, hx⟩⟩

/-! ### 1. Left-biased union, submeasure windows, and a.e. disjointness -/

section UnionLeftAndWindows

namespace FiniteRadonCone

variable {d : ℕ}

/-- Left-biased pinpointed union `ξ₁ +_L ξ₂` on `𝕂_0(ℝ^d)`, pulled across `reflectFiniteEquiv`. -/
def unionLeft (ξ₁ ξ₂ : FiniteRadonCone d) : FiniteRadonCone d :=
  reflectFiniteEquiv ((reflectFiniteEquiv.symm ξ₁).unionLeft (reflectFiniteEquiv.symm ξ₂))

/-- Defining equation for `FiniteRadonCone.unionLeft`. -/
theorem unionLeft_def (ξ₁ ξ₂ : FiniteRadonCone d) :
    ξ₁.unionLeft ξ₂ =
      reflectFiniteEquiv ((reflectFiniteEquiv.symm ξ₁).unionLeft (reflectFiniteEquiv.symm ξ₂)) :=
  (rfl)

@[simp, grind =] theorem reflectFiniteEquiv_unionLeft (γ₁ γ₂ : FinitePlatoSpace d) :
    reflectFiniteEquiv (γ₁.unionLeft γ₂) =
      (reflectFiniteEquiv γ₁).unionLeft (reflectFiniteEquiv γ₂) := by simp [unionLeft_def]

@[simp, grind =] theorem reflectFiniteEquiv_symm_unionLeft (ξ₁ ξ₂ : FiniteRadonCone d) :
    reflectFiniteEquiv.symm (ξ₁.unionLeft ξ₂) =
      (reflectFiniteEquiv.symm ξ₁).unionLeft (reflectFiniteEquiv.symm ξ₂) :=
  reflectFiniteEquiv.symm_apply_apply _

@[simp, grind =] theorem unionLeft_zero_left (ξ : FiniteRadonCone d) :
    (0 : FiniteRadonCone d).unionLeft ξ = ξ := by
  rw [unionLeft_def, reflectFiniteEquiv_symm_zero, FinitePlatoSpace.unionLeft_empty_left,
    reflectFiniteEquiv.apply_symm_apply]

@[simp, grind =] theorem unionLeft_zero_right (ξ : FiniteRadonCone d) : ξ.unionLeft 0 = ξ := by
  rw [unionLeft_def, reflectFiniteEquiv_symm_zero, FinitePlatoSpace.unionLeft_empty_right,
    reflectFiniteEquiv.apply_symm_apply]

/-- When `ξ₁` and `ξ₂` have disjoint supports, `ξ₁.unionLeft ξ₂` equals `ξ₁.union ξ₂`. -/
theorem unionLeft_eq_union {ξ₁ ξ₂ : FiniteRadonCone d} (hdisj : Disjoint ξ₁.support ξ₂.support) :
    ξ₁.unionLeft ξ₂ =
      ξ₁.union ξ₂ fun _ hx₁ hx₂ ↦ False.elim (disjoint_left.mp hdisj hx₁ hx₂) := by
  refine reflectFiniteEquiv.symm.injective (FinitePlatoSpace.ext_pts ?_)
  have hdisj' : Disjoint (reflectFiniteEquiv.symm ξ₁).toPlato.spatialSupport
      (reflectFiniteEquiv.symm ξ₂).toPlato.spatialSupport := by
    simpa only [← finiteRadonCone_support_eq_spatialSupport] using hdisj
  rw [reflectFiniteEquiv_symm_unionLeft, FinitePlatoSpace.pts_unionLeft_of_disjoint hdisj',
    pts_reflectFiniteEquiv_symm_union]

@[simp, grind =] theorem support_unionLeft (ξ₁ ξ₂ : FiniteRadonCone d) :
    (ξ₁.unionLeft ξ₂).support = ξ₁.support ∪ ξ₂.support := by
  rw [finiteRadonCone_support_eq_spatialSupport, finiteRadonCone_support_eq_spatialSupport ξ₁,
    finiteRadonCone_support_eq_spatialSupport ξ₂, reflectFiniteEquiv_symm_unionLeft]
  simp only [PlatoSpace.spatialSupport_def, ← FinitePlatoSpace.pts_def,
    FinitePlatoSpace.pts_unionLeft]
  exact spatialSupport_unionLeft_aux fun _ ↦ by simp

/-- When `x ∉ η.support`, `η.unionLeft (single v x)` coincides with `η.insertPt`. -/
theorem unionLeft_single_eq_insertPt {η : FiniteRadonCone d} {v : PuncturedEuclidean d}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ η.support) :
    η.unionLeft (single v x) = η.insertPt (p := (v, x)) (Or.inl hx) := by
  refine reflectFiniteEquiv.symm.injective (FinitePlatoSpace.ext_pts ?_)
  have hx' : x ∉ (reflectFiniteEquiv.symm η).toPlato.spatialSupport := by
    rwa [← finiteRadonCone_support_eq_spatialSupport]
  rw [reflectFiniteEquiv_symm_unionLeft, ← reflectFiniteEquiv_singleton (v, x),
    reflectFiniteEquiv.symm_apply_apply, FinitePlatoSpace.pts_unionLeft,
    FinitePlatoSpace.pts_singleton, pts_reflectFiniteEquiv_symm_insertPt]
  ext p; simp only [mem_union, mem_singleton_iff, mem_insert_iff]
  exact ⟨by rintro (h | ⟨rfl, _⟩); exacts [Or.inr h, Or.inl rfl],
    by rintro (rfl | h); exacts [Or.inr ⟨rfl, hx'⟩, Or.inl h]⟩

/-- `FiniteRadonCone.unionLeft` is jointly Borel measurable on `𝕂_0(ℝ^d) × 𝕂_0(ℝ^d)`. -/
@[fun_prop] theorem measurable_unionLeft :
    Measurable (fun p : FiniteRadonCone d × FiniteRadonCone d ↦ p.1.unionLeft p.2) :=
  measurable_reflectFiniteEquiv.comp (FinitePlatoSpace.measurable_unionLeft.comp
    (measurable_reflectFiniteEquiv_symm.prodMap measurable_reflectFiniteEquiv_symm))

/-- Single-atom embedding `p ↦ single p.1 p.2` is Borel measurable. -/
@[fun_prop] theorem measurable_single :
    Measurable (fun p : PhaseSpace d ↦ FiniteRadonCone.single p.1 p.2) :=
  (show (fun p : PhaseSpace d ↦ FiniteRadonCone.single p.1 p.2) = reflectFiniteEquiv ∘
      tupleToFinitePlato 1 ∘ fun p ↦ ⟨fun _ ↦ p, fun _ _ _ ↦ Subsingleton.elim _ _⟩ from
    funext fun p ↦ by
      simp [Function.comp_apply, FinitePlatoSpace.ext_pts
        (show (tupleToFinitePlato 1 ⟨fun _ ↦ p, fun _ _ _ ↦ Subsingleton.elim _ _⟩).pts =
          (FinitePlatoSpace.singleton p).pts by simp)]) ▸
    measurable_reflectFiniteEquiv.comp ((FinitePlatoSpace.continuous_tupleToFinitePlato 1)
      |>.measurable.comp ((continuous_pi fun _ ↦ continuous_id).subtype_mk _).measurable)

@[simp, grind =] theorem window_reflectFiniteEquiv (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (γ : FinitePlatoSpace d) :
    (reflectFiniteEquiv γ).window Λ = reflectFiniteEquiv (γ.window (univ ×ˢ Λ)) :=
  reflectFiniteEquiv.symm.injective (by simp)

@[grind =] theorem window_compl_reflectFiniteEquiv (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (γ : FinitePlatoSpace d) :
    (reflectFiniteEquiv γ).window Λᶜ = reflectFiniteEquiv (γ.window (univ ×ˢ Λ)ᶜ) := by
  rw [window_reflectFiniteEquiv,
    show (univ ×ˢ Λᶜ : Set (PhaseSpace d)) = (univ ×ˢ Λ)ᶜ from by ext ⟨_, _⟩; simp]

@[fun_prop] theorem measurable_window {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : MeasurableSet Λ) :
    Measurable (FiniteRadonCone.window Λ : FiniteRadonCone d → FiniteRadonCone d) :=
  (show (FiniteRadonCone.window Λ : FiniteRadonCone d → FiniteRadonCone d) = fun η ↦
      reflectFiniteEquiv ((reflectFiniteEquiv.symm η).window (univ ×ˢ Λ)) from funext fun η ↦ by
    rw [← window_reflectFiniteEquiv, reflectFiniteEquiv.apply_symm_apply]) ▸
    measurable_reflectFiniteEquiv.comp ((FinitePlatoSpace.measurable_window
      (MeasurableSet.univ.prod hΛ)).comp measurable_reflectFiniteEquiv_symm)

end FiniteRadonCone

/-- Transfer powerset-window sums on `(reflectFiniteEquiv γ).supportFinset` to `γ.toFinset`. -/
theorem sum_powerset_window_reflectFiniteEquiv {d : ℕ} {β : Type*} [AddCommMonoid β]
    (γ : FinitePlatoSpace d) (f : FiniteRadonCone d × FiniteRadonCone d → β) :
    (∑ s ∈ (reflectFiniteEquiv γ).supportFinset.powerset,
        f ((reflectFiniteEquiv γ).window (s : Set (EuclideanSpace ℝ (Fin d))),
          (reflectFiniteEquiv γ).window ((s : Set (EuclideanSpace ℝ (Fin d)))ᶜ))) =
      ∑ t ∈ γ.toFinset.powerset,
        f (reflectFiniteEquiv (γ.window (t : Set (PhaseSpace d))),
          reflectFiniteEquiv (γ.window ((t : Set (PhaseSpace d))ᶜ))) := by
  classical
  have hsup := supportFinset_reflectFiniteEquiv γ; have hinj := finitePlato_snd_injOn γ
  have hsub {t₁ t₂ : Finset (PhaseSpace d)} (ht₁ : t₁ ⊆ γ.toFinset) (ht₂ : t₂ ⊆ γ.toFinset)
      (heq : t₁.image Prod.snd = t₂.image Prod.snd) : t₁ ⊆ t₂ := fun p hp ↦ by
    obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_image_of_mem Prod.snd hp)
    rwa [hinj (ht₁ hp) (ht₂ hq) hqp.symm]
  refine (Finset.sum_bij (fun t _ ↦ t.image Prod.snd)
    (fun _ ht ↦ Finset.mem_powerset.mpr (hsup ▸ Finset.image_subset_image
      (Finset.mem_powerset.mp ht)))
    (fun _ ht₁ _ ht₂ heq ↦ Finset.Subset.antisymm
      (hsub (Finset.mem_powerset.mp ht₁) (Finset.mem_powerset.mp ht₂) heq)
      (hsub (Finset.mem_powerset.mp ht₂) (Finset.mem_powerset.mp ht₁) heq.symm))
    (fun s hs ↦ ⟨γ.toFinset.filter (·.2 ∈ s), Finset.mem_powerset.mpr (Finset.filter_subset _ _),
      Finset.ext fun x ↦ ⟨fun hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨_, h, rfl⟩; exact (Finset.mem_filter.mp h).2,
        fun hx ↦ by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ((hsup ▸ Finset.mem_powerset.mp hs) hx)
          exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hx⟩, rfl⟩⟩⟩)
    fun t ht ↦ ?_).symm
  have hs_mem {p} (hp : p ∈ γ.pts) : p.2 ∈ (t.image Prod.snd : Set _) ↔ p ∈ t :=
    ⟨fun h ↦ by
      obtain ⟨q, hqt, hqp⟩ := Finset.mem_image.mp h
      rwa [hinj (FinitePlatoSpace.mem_toFinset.mpr hp) (Finset.mem_powerset.mp ht hqt) hqp.symm],
     fun h ↦ Finset.mem_image.mpr ⟨p, h, rfl⟩⟩
  rw [FiniteRadonCone.window_reflectFiniteEquiv, FiniteRadonCone.window_compl_reflectFiniteEquiv]
  congr 2 <;> refine congrArg reflectFiniteEquiv (FinitePlatoSpace.ext_pts ?_) <;> ext p <;>
    simp only [FinitePlatoSpace.pts_window, mem_inter_iff, mem_compl_iff, mem_prod, mem_univ,
      true_and]
  · exact and_congr_right fun hp ↦ (hs_mem hp).symm
  · exact and_congr_right fun hp ↦ not_congr (hs_mem hp).symm

namespace DiscreteRadonCone

variable {d : ℕ}

/-- Left-biased pinpointed union of `η₁ ∈ 𝕂_0(ℝ^d)` and `η₂ ∈ 𝕂(ℝ^d)`, pulled across `ℛ`. -/
def unionLeft (η₁ : FiniteRadonCone d) (η₂ : DiscreteRadonCone d) : DiscreteRadonCone d :=
  reflectEquiv (PlatoSpace.unionLeft (reflectFiniteEquiv.symm η₁) (reflectEquiv.symm η₂))

/-- Defining equation for `DiscreteRadonCone.unionLeft`. -/
theorem unionLeft_def (η₁ : FiniteRadonCone d) (η₂ : DiscreteRadonCone d) :
    DiscreteRadonCone.unionLeft η₁ η₂ =
      reflectEquiv (PlatoSpace.unionLeft (reflectFiniteEquiv.symm η₁) (reflectEquiv.symm η₂)) :=
  (rfl)

@[simp, grind =] theorem toCone_unionLeft (η₁ η₂ : FiniteRadonCone d) :
    (η₁.unionLeft η₂).toCone = DiscreteRadonCone.unionLeft η₁ η₂.toCone := by
  conv_lhs => rw [← reflectFiniteEquiv.apply_symm_apply (η₁.unionLeft η₂)]
  rw [toCone_reflectFiniteEquiv, FiniteRadonCone.reflectFiniteEquiv_symm_unionLeft,
    PlatoSpace.toPlato_unionLeft, toPlato_reflectFiniteEquiv_symm, unionLeft_def,
    reflectEquiv_apply]

@[simp, grind =] theorem support_unionLeft (η₁ : FiniteRadonCone d) (η₂ : DiscreteRadonCone d) :
    (DiscreteRadonCone.unionLeft η₁ η₂).support = η₁.support ∪ η₂.support := by
  rw [unionLeft_def, reflectEquiv_apply, support_reflectToCone,
    finiteRadonCone_support_eq_spatialSupport, support_eq_spatialSupport]
  simp only [PlatoSpace.spatialSupport_def, PlatoSpace.pts_unionLeft, ← FinitePlatoSpace.pts_def]
  exact spatialSupport_unionLeft_aux fun _ ↦ by simp

@[simp, grind =] theorem unionLeft_zero_left (η : DiscreteRadonCone d) :
    DiscreteRadonCone.unionLeft 0 η = η := by
  rw [unionLeft_def, FiniteRadonCone.reflectFiniteEquiv_symm_zero,
    PlatoSpace.unionLeft_empty_left, reflectEquiv.apply_symm_apply]

@[simp, grind =] theorem unionLeft_zero_right (η : FiniteRadonCone d) :
    DiscreteRadonCone.unionLeft η 0 = η.toCone := by simpa using (toCone_unionLeft η 0).symm

end DiscreteRadonCone

/-- `DiscreteRadonCone.unionLeft` is jointly Borel measurable on `𝕂_0(ℝ^d) × 𝕂(ℝ^d)`. -/
@[fun_prop] theorem measurable_unionLeft_cone {d : ℕ} :
    Measurable (fun p : FiniteRadonCone d × DiscreteRadonCone d ↦
      DiscreteRadonCone.unionLeft p.1 p.2) :=
  (show (fun p : FiniteRadonCone d × DiscreteRadonCone d ↦ DiscreteRadonCone.unionLeft p.1 p.2) =
      fun p ↦ reflectToCone (PlatoSpace.unionLeft (reflectFiniteEquiv.symm p.1)
        (reflectEquiv.symm p.2)) from funext fun p ↦ by
    rw [DiscreteRadonCone.unionLeft_def, reflectEquiv_apply]) ▸
    measurable_reflectToCone.comp (measurable_unionLeft_plato.comp
      (measurable_reflectFiniteEquiv_symm.prodMap measurable_reflectEquiv_symm))

/-- `reflectFiniteEquiv` pushes `lebesguePoissonMeasurePi0 σ` to `lebesguePoissonMeasureK0 σ`. -/
theorem measurePreserving_reflectFiniteEquiv {d : ℕ} (σ : Measure (PhaseSpace d)) :
    MeasurePreserving reflectFiniteEquiv (lebesguePoissonMeasurePi0 σ)
      (lebesguePoissonMeasureK0 σ) :=
  ⟨measurable_reflectFiniteEquiv, (lebesguePoissonMeasureK0_def σ).symm⟩

/-- `lebesguePoissonMeasureK0 σ` is `σ`-finite whenever `σ` is locally finite. -/
instance instSigmaFiniteLebesguePoissonMeasureK0 {d : ℕ}
    (σ : Measure (PhaseSpace d)) [IsLocallyFiniteMeasure σ] :
    SigmaFinite (lebesguePoissonMeasureK0 σ) := by
  rw [lebesguePoissonMeasureK0_def]; exact reflectFiniteMeasurableEquiv.sigmaFinite_map

private lemma measurableSet_disjoint_support_cone {d : ℕ} (η : FiniteRadonCone d) :
    MeasurableSet {ξ : DiscreteRadonCone d | Disjoint η.support ξ.support} := by
  have hm (x : EuclideanSpace ℝ (Fin d)) :
      MeasurableSet {ξ : DiscreteRadonCone d | x ∈ ξ.support} := by
    rw [show {ξ : DiscreteRadonCone d | x ∈ ξ.support} = reflectEquiv.symm ⁻¹'
        (PlatoSpace.toConfig ⁻¹' ({ω : ConfigSpace d | ω.pts ∩ (univ ×ˢ {x}) = ∅}ᶜ)) by
      ext ξ; simp [DiscreteRadonCone.support_eq_spatialSupport, PlatoSpace.mem_spatialSupport,
        PlatoSpace.pts_def, Set.ext_iff]]
    exact measurable_reflectEquiv_symm (PlatoSpace.measurable_toConfig
      (measurableSet_pts_inter_eq_empty
        (MeasurableSet.univ.prod (measurableSet_singleton x))).compl)
  rw [show {ξ : DiscreteRadonCone d | Disjoint η.support ξ.support} =
      (⋃ x ∈ η.supportFinset, {ξ : DiscreteRadonCone d | x ∈ ξ.support})ᶜ by
    ext ξ; simp [disjoint_left]]
  exact (Finset.measurableSet_biUnion _ fun x _ ↦ hm x).compl

/-- For fixed `η : 𝕂_0(ℝ^d)`, `conePoissonMeasure lam m`-a.e. `ξ : 𝕂(ℝ^d)` has spatial support
disjoint from `η.support`. -/
theorem ae_disjoint_support_conePoissonMeasure {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    (η : FiniteRadonCone d) :
    ∀ᵐ ξ ∂conePoissonMeasure lam m, Disjoint η.support ξ.support := by
  rw [conePoissonMeasure_def, ae_map_iff measurable_reflectToCone.aemeasurable
    (measurableSet_disjoint_support_cone η)]
  filter_upwards
    [ae_disjoint_spatialSupport_platoPoissonMeasure lam m (reflectFiniteEquiv.symm η)] with γ h
  rwa [finiteRadonCone_support_eq_spatialSupport, DiscreteRadonCone.support_reflectToCone]

/-- For fixed `η : 𝕂_0(ℝ^d)`, `lebesguePoissonMeasureK0 (intensityMeasure lam m)`-a.e.
`ξ : 𝕂_0(ℝ^d)` has spatial support disjoint from `η.support`. -/
theorem ae_disjoint_support_lebesguePoissonMeasureK0 {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite lam] [SigmaFinite m] [NullSingletonClass m] (η : FiniteRadonCone d) :
    ∀ᵐ ξ ∂lebesguePoissonMeasureK0 (intensityMeasure lam m), Disjoint η.support ξ.support := by
  have hm : MeasurableSet {ξ : FiniteRadonCone d | Disjoint η.support ξ.support} :=
    FiniteRadonCone.measurable_toCone (measurableSet_disjoint_support_cone η)
  rw [lebesguePoissonMeasureK0_def, ae_map_iff measurable_reflectFiniteEquiv.aemeasurable hm]
  filter_upwards [ae_disjoint_spatialSupport_lebesguePoissonMeasurePi0 lam m
    (reflectFiniteEquiv.symm η)] with γ h
  rwa [finiteRadonCone_support_eq_spatialSupport, support_reflectFiniteEquiv]

/-- For fixed `η : 𝕂_0(ℝ^d)`, `intensityMeasure lam m`-a.e. `p` has `p.2 ∉ η.support`. -/
theorem ae_notMem_support_intensityMeasure {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite m] [NullSingletonClass m] (η : FiniteRadonCone d) :
    ∀ᵐ p ∂intensityMeasure lam m, p.2 ∉ η.support := by
  have hnull : m η.support = 0 :=
    (FiniteRadonCone.support_def η ▸ η.finite_support).countable.measure_zero m
  rw [ae_iff, show {p : PhaseSpace d | ¬ p.2 ∉ η.support} = univ ×ˢ η.support by
    ext ⟨_, _⟩; simp, intensityMeasure_def, Measure.prod_prod, hnull, mul_zero]

/-- For `intensityMeasure lam m`-a.e. `p`, `η.unionLeft (single p.1 p.2) = η.insertPt`. -/
theorem ae_unionLeft_single_eq_insertPt {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite m] [NullSingletonClass m] (η : FiniteRadonCone d) :
    ∀ᵐ p ∂intensityMeasure lam m, ∃ hx : p.2 ∉ η.support,
      η.unionLeft (FiniteRadonCone.single p.1 p.2) = η.insertPt (p := p) (Or.inl hx) :=
  (ae_notMem_support_intensityMeasure lam m η).mono fun _ hx ↦
    ⟨hx, FiniteRadonCone.unionLeft_single_eq_insertPt hx⟩

end UnionLeftAndWindows

/-! ### 2. Minlos lemma on `𝕂_0(ℝ^d)` (part 1, binary partitions) -/

section MinlosPart1

private lemma lintegral_k0_eq_pi0 {d : ℕ} (σ : Measure (PhaseSpace d))
    {F : FiniteRadonCone d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ η, F η ∂lebesguePoissonMeasureK0 σ =
      ∫⁻ γ, F (reflectFiniteEquiv γ) ∂lebesguePoissonMeasurePi0 σ := by
  rw [lebesguePoissonMeasureK0_def, lintegral_map hF measurable_reflectFiniteEquiv]

private lemma integral_k0_eq_pi0 {d : ℕ} (σ : Measure (PhaseSpace d))
    (F : FiniteRadonCone d → ℝ) :
    ∫ η, F η ∂lebesguePoissonMeasureK0 σ =
      ∫ γ, F (reflectFiniteEquiv γ) ∂lebesguePoissonMeasurePi0 σ :=
  ((measurePreserving_reflectFiniteEquiv σ).integral_comp'
    (f := reflectFiniteMeasurableEquiv) F).symm

private lemma integral_k0_prod_eq_pi0 {d : ℕ} (σ : Measure (PhaseSpace d))
    [IsLocallyFiniteMeasure σ] (F : FiniteRadonCone d × FiniteRadonCone d → ℝ) :
    ∫ p, F p ∂((lebesguePoissonMeasureK0 σ).prod (lebesguePoissonMeasureK0 σ)) =
      ∫ q, F (reflectFiniteEquiv q.1, reflectFiniteEquiv q.2)
        ∂((lebesguePoissonMeasurePi0 σ).prod (lebesguePoissonMeasurePi0 σ)) :=
  (((measurePreserving_reflectFiniteEquiv σ).prod
    (measurePreserving_reflectFiniteEquiv σ)).integral_comp'
    (f := reflectFiniteMeasurableEquiv.prodCongr reflectFiniteMeasurableEquiv) F).symm

private lemma sfinite_lebesguePoissonMeasureK0 {d : ℕ} (σ : Measure (PhaseSpace d))
    [SigmaFinite σ] : SFinite (lebesguePoissonMeasureK0 σ) := by
  have hpi (n : ℕ) : SFinite (((n.factorial : ℝ≥0∞)⁻¹) • ((Measure.pi fun _ : Fin n ↦ σ).comap
      (Subtype.val : PinpointedTuple d n → Fin n → PhaseSpace d)).map
      (tupleToFinitePlato n)) := by
    have he : MeasurableEmbedding (Subtype.val : PinpointedTuple d n → Fin n → PhaseSpace d) :=
      MeasurableEmbedding.subtype_coe <| (show {u : Fin n → PhaseSpace d |
          Injective (fun i ↦ (u i).2)} = ⋂ (i : Fin n) (j : Fin n) (_ : i ≠ j),
          {u : Fin n → PhaseSpace d | (u i).2 ≠ (u j).2} by
        ext u; simp only [mem_ofPred_eq, mem_iInter]
        exact ⟨fun h _ _ hij e ↦ hij (h e), fun h _ _ e ↦ by_contra fun hij ↦ h _ _ hij e⟩) ▸
        MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
          (isOpen_ne_fun (continuous_snd.comp (continuous_apply i))
            (continuous_snd.comp (continuous_apply j))).measurableSet
    have : SigmaFinite ((Measure.pi fun _ : Fin n ↦ σ).comap Subtype.val) :=
      SigmaFinite.of_map _ he.measurable.aemeasurable (by rw [he.map_comap]; infer_instance)
    have : Fact (((n.factorial : ℝ≥0∞)⁻¹) < ⊤) :=
      ⟨ENNReal.inv_lt_top.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))⟩
    infer_instance
  rw [lebesguePoissonMeasureK0_def, lebesguePoissonMeasurePi0_def]; infer_instance

/-- Measurability of the partition sum `η ↦ ∑_{ξ ⊆ η} H(ξ, η - ξ)` on `𝕂_0(ℝ^d)`. -/
@[fun_prop] theorem measurable_sum_powerset_window_cone {d : ℕ} {α : Type*} [AddCommMonoid α]
    [MeasurableSpace α] [MeasurableAdd₂ α]
    {H : FiniteRadonCone d × FiniteRadonCone d → α} (hH : Measurable H) :
    Measurable fun η : FiniteRadonCone d ↦
      ∑ s ∈ η.supportFinset.powerset,
        H (η.window (s : Set (EuclideanSpace ℝ (Fin d))),
          η.window ((s : Set (EuclideanSpace ℝ (Fin d)))ᶜ)) :=
  (show (fun η : FiniteRadonCone d ↦ ∑ s ∈ η.supportFinset.powerset,
      H (η.window (s : Set (EuclideanSpace ℝ (Fin d))),
        η.window ((s : Set (EuclideanSpace ℝ (Fin d)))ᶜ))) =
    (fun γ : FinitePlatoSpace d ↦ ∑ t ∈ γ.toFinset.powerset,
      H (reflectFiniteEquiv (γ.window (t : Set (PhaseSpace d))),
        reflectFiniteEquiv (γ.window ((t : Set (PhaseSpace d))ᶜ)))) ∘
      reflectFiniteEquiv.symm from funext fun η ↦ by
    dsimp only [Function.comp_apply]
    conv_lhs => rw [← reflectFiniteEquiv.apply_symm_apply η]
    exact sum_powerset_window_reflectFiniteEquiv (reflectFiniteEquiv.symm η) H) ▸
    (measurable_sum_powerset_window (hH.comp
      (measurable_reflectFiniteEquiv.prodMap measurable_reflectFiniteEquiv))).comp
      measurable_reflectFiniteEquiv_symm

/-- **Minlos lemma on `𝕂_0(ℝ^d)` (part 1, `ℝ≥0∞`)**: for `σ = λ ⊗ m` and measurable
`G : 𝕂_0 → ℝ≥0∞`, `H : 𝕂_0 × 𝕂_0 → ℝ≥0∞`,
`∫⁻ ξ₁, ∫⁻ ξ₂, G (ξ₁.unionLeft ξ₂) * H (ξ₁, ξ₂) ∂ℒ_σ ∂ℒ_σ =
  ∫⁻ η, G η * ∑ ξ ⊆ η, H (ξ, η - ξ) ∂ℒ_σ` (`main.tex` lines 1004–1009). -/
theorem lintegral_lebesguePoissonMeasureK0_mul_union {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite lam] [SigmaFinite m] [NullSingletonClass m]
    {G : FiniteRadonCone d → ℝ≥0∞} (hG : Measurable G)
    {H : FiniteRadonCone d × FiniteRadonCone d → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ξ₁, ∫⁻ ξ₂, G (ξ₁.unionLeft ξ₂) * H (ξ₁, ξ₂)
        ∂lebesguePoissonMeasureK0 (intensityMeasure lam m)
        ∂lebesguePoissonMeasureK0 (intensityMeasure lam m) =
      ∫⁻ η, G η * ∑ s ∈ η.supportFinset.powerset,
          H (η.window (s : Set (EuclideanSpace ℝ (Fin d))),
            η.window ((s : Set (EuclideanSpace ℝ (Fin d)))ᶜ))
        ∂lebesguePoissonMeasureK0 (intensityMeasure lam m) := by
  have := sfinite_lebesguePoissonMeasureK0 (d := d) (intensityMeasure lam m)
  have hφ : Measurable fun p : FiniteRadonCone d × FiniteRadonCone d ↦
      G (p.1.unionLeft p.2) * H p := (hG.comp FiniteRadonCone.measurable_unionLeft).mul hH
  rw [lintegral_k0_eq_pi0 (intensityMeasure lam m) hφ.lintegral_prod_right']
  dsimp only
  rw [lintegral_congr fun γ₁ ↦ ?_, lintegral_lebesguePoissonMeasurePi0_mul_union lam m
      (hG.comp measurable_reflectFiniteEquiv)
      (hH.comp (measurable_reflectFiniteEquiv.prodMap measurable_reflectFiniteEquiv)),
    lintegral_k0_eq_pi0 (intensityMeasure lam m) (F := fun η : FiniteRadonCone d ↦ G η * _)
      (hG.mul (measurable_sum_powerset_window_cone hH))]
  · exact lintegral_congr fun γ ↦ by
      dsimp only [Function.comp_apply, Prod.map_apply]
      rw [sum_powerset_window_reflectFiniteEquiv γ H]
  · rw [lintegral_k0_eq_pi0 (intensityMeasure lam m) (F := fun y ↦
        G ((reflectFiniteEquiv γ₁).unionLeft y) * H (reflectFiniteEquiv γ₁, y))
      (hφ.comp (measurable_const.prodMk measurable_id))]
    exact lintegral_congr fun γ₂ ↦ by simp

private lemma integrable_mul_union_k0_iff_pi0 {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m]
    (G : FiniteRadonCone d → ℝ) (H : FiniteRadonCone d × FiniteRadonCone d → ℝ) :
    Integrable (fun p : FiniteRadonCone d × FiniteRadonCone d ↦ G (p.1.unionLeft p.2) * H p)
        ((lebesguePoissonMeasureK0 (intensityMeasure lam m)).prod
          (lebesguePoissonMeasureK0 (intensityMeasure lam m))) ↔
      Integrable (fun q : FinitePlatoSpace d × FinitePlatoSpace d ↦
          G (reflectFiniteEquiv (q.1.unionLeft q.2)) *
            H (reflectFiniteEquiv q.1, reflectFiniteEquiv q.2))
        ((lebesguePoissonMeasurePi0 (intensityMeasure lam m)).prod
          (lebesguePoissonMeasurePi0 (intensityMeasure lam m))) := by
  let hmp := measurePreserving_reflectFiniteEquiv (intensityMeasure lam m)
  rw [← (hmp.prod hmp).integrable_comp_emb
    (reflectFiniteMeasurableEquiv.prodCongr reflectFiniteMeasurableEquiv).measurableEmbedding]
  exact integrable_congr (Filter.Eventually.of_forall fun ⟨_, _⟩ ↦ by simp)

/-- Bochner integrability equivalence for Minlos part 1 on `𝕂_0(ℝ^d)`. -/
theorem integrable_lebesguePoissonMeasureK0_prod_mul_union_iff {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    {G : FiniteRadonCone d → ℝ} (hG : Measurable G)
    {H : FiniteRadonCone d × FiniteRadonCone d → ℝ} (hH : Measurable H) :
    Integrable (fun p : FiniteRadonCone d × FiniteRadonCone d ↦ G (p.1.unionLeft p.2) * H p)
        ((lebesguePoissonMeasureK0 (intensityMeasure lam m)).prod
          (lebesguePoissonMeasureK0 (intensityMeasure lam m))) ↔
      Integrable (fun η : FiniteRadonCone d ↦ |G η| * ∑ s ∈ η.supportFinset.powerset,
          |H (η.window (s : Set (EuclideanSpace ℝ (Fin d))),
            η.window ((s : Set (EuclideanSpace ℝ (Fin d)))ᶜ))|)
        (lebesguePoissonMeasureK0 (intensityMeasure lam m)) := by
  refine (integrable_mul_union_k0_iff_pi0 lam m G H).trans
    ((integrable_lebesguePoissonMeasurePi0_prod_mul_union_iff lam m
      (hG.comp measurable_reflectFiniteEquiv)
      (hH.comp (measurable_reflectFiniteEquiv.prodMap measurable_reflectFiniteEquiv))).trans ?_)
  rw [← (measurePreserving_reflectFiniteEquiv (intensityMeasure lam m)).integrable_comp_emb
    reflectFiniteMeasurableEquiv.measurableEmbedding]
  exact (integrable_congr (Filter.Eventually.of_forall fun γ ↦ by
    dsimp only [Function.comp_apply, Prod.map_apply]
    rw [sum_powerset_window_reflectFiniteEquiv γ fun q ↦ |H q|])).symm

/-- **Minlos lemma on `𝕂_0(ℝ^d)` (part 1, Bochner `ℝ`)**: under integrability of
`(ξ₁, ξ₂) ↦ G (ξ₁.unionLeft ξ₂) * H (ξ₁, ξ₂)` with respect to `ℒ_σ ⊗ ℒ_σ`,
`∫ ξ₁, ∫ ξ₂, G (ξ₁.unionLeft ξ₂) * H (ξ₁, ξ₂) ∂ℒ_σ ∂ℒ_σ =
  ∫ η, G η * ∑ ξ ⊆ η, H (ξ, η - ξ) ∂ℒ_σ` (`main.tex` lines 1004–1009). -/
theorem integral_lebesguePoissonMeasureK0_mul_union {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    {G : FiniteRadonCone d → ℝ} (hG : Measurable G)
    {H : FiniteRadonCone d × FiniteRadonCone d → ℝ} (hH : Measurable H)
    (hint : Integrable (fun p : FiniteRadonCone d × FiniteRadonCone d ↦
        G (p.1.unionLeft p.2) * H p)
      ((lebesguePoissonMeasureK0 (intensityMeasure lam m)).prod
        (lebesguePoissonMeasureK0 (intensityMeasure lam m)))) :
    ∫ ξ₁, ∫ ξ₂, G (ξ₁.unionLeft ξ₂) * H (ξ₁, ξ₂)
        ∂lebesguePoissonMeasureK0 (intensityMeasure lam m)
        ∂lebesguePoissonMeasureK0 (intensityMeasure lam m) =
      ∫ η, G η * ∑ s ∈ η.supportFinset.powerset,
          H (η.window (s : Set (EuclideanSpace ℝ (Fin d))),
            η.window ((s : Set (EuclideanSpace ℝ (Fin d)))ᶜ))
        ∂lebesguePoissonMeasureK0 (intensityMeasure lam m) := by
  let σ := intensityMeasure lam m
  have hint' := (integrable_mul_union_k0_iff_pi0 lam m G H).mp hint
  have hpi := integral_lebesguePoissonMeasurePi0_mul_union lam m
    (hG.comp measurable_reflectFiniteEquiv)
    (hH.comp (measurable_reflectFiniteEquiv.prodMap measurable_reflectFiniteEquiv)) hint'
  dsimp only [Function.comp_apply, Prod.map_apply] at hpi
  rw [← integral_prod _ hint, integral_k0_prod_eq_pi0 σ]
  simp_rw [← FiniteRadonCone.reflectFiniteEquiv_unionLeft]
  rw [integral_prod _ hint']; dsimp only; rw [hpi, integral_k0_eq_pi0 σ]
  exact integral_congr_ae (Filter.Eventually.of_forall fun γ ↦ by
    dsimp only [Function.comp_apply]; rw [sum_powerset_window_reflectFiniteEquiv γ H])

/-- **Minlos lemma on `𝕂_0(ℝ^d)` (part 1, Bochner `ℝ`)** assuming integrability of the majorant
`η ↦ |G η| * ∑_{ξ ⊆ η} |H (ξ, η - ξ)|`. -/
theorem integral_lebesguePoissonMeasureK0_mul_union_of_integrable_sum {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    {G : FiniteRadonCone d → ℝ} (hG : Measurable G)
    {H : FiniteRadonCone d × FiniteRadonCone d → ℝ} (hH : Measurable H)
    (hint : Integrable (fun η : FiniteRadonCone d ↦ |G η| * ∑ s ∈ η.supportFinset.powerset,
        |H (η.window (s : Set (EuclideanSpace ℝ (Fin d))),
          η.window ((s : Set (EuclideanSpace ℝ (Fin d)))ᶜ))|)
      (lebesguePoissonMeasureK0 (intensityMeasure lam m))) :
    ∫ ξ₁, ∫ ξ₂, G (ξ₁.unionLeft ξ₂) * H (ξ₁, ξ₂)
        ∂lebesguePoissonMeasureK0 (intensityMeasure lam m)
        ∂lebesguePoissonMeasureK0 (intensityMeasure lam m) =
      ∫ η, G η * ∑ s ∈ η.supportFinset.powerset,
          H (η.window (s : Set (EuclideanSpace ℝ (Fin d))),
            η.window ((s : Set (EuclideanSpace ℝ (Fin d)))ᶜ))
        ∂lebesguePoissonMeasureK0 (intensityMeasure lam m) :=
  integral_lebesguePoissonMeasureK0_mul_union lam m hG hH
    ((integrable_lebesguePoissonMeasureK0_prod_mul_union_iff lam m hG hH).mpr hint)

end MinlosPart1

/-! ### 3. Minlos lemma on `𝕂_0(ℝ^d)` (part 2, single-point sums) -/

section MinlosPart2

private lemma integral_k0_phase_eq_pi0 {d : ℕ} (σ : Measure (PhaseSpace d))
    [IsLocallyFiniteMeasure σ] (F : FiniteRadonCone d × PhaseSpace d → ℝ) :
    ∫ q, F q ∂((lebesguePoissonMeasureK0 σ).prod σ) =
      ∫ q, F (reflectFiniteEquiv q.1, q.2) ∂((lebesguePoissonMeasurePi0 σ).prod σ) :=
  (((measurePreserving_reflectFiniteEquiv σ).prod (MeasurePreserving.id σ)).integral_comp'
    (f := reflectFiniteMeasurableEquiv.prodCongr (MeasurableEquiv.refl (PhaseSpace d))) F).symm

/-- Additive bijection between `η.supportFinset` and `(reflectFiniteEquiv.symm η).toFinset` for
sums over atoms `(v_x, x)` of `η ∈ 𝕂_0(ℝ^d)`. -/
theorem sum_supportFinset_velAtPunctured {d : ℕ} {β : Type*} [AddCommMonoid β]
    (η : FiniteRadonCone d) (f : PhaseSpace d → β) :
    (∑ x ∈ η.supportFinset.attach,
        f (η.velAtPunctured (FiniteRadonCone.mem_supportFinset.mp x.2), x.1)) =
      ∑ p ∈ (reflectFiniteEquiv.symm η).toFinset, f p :=
  Multiplicative.ofAdd.injective <| by
    simp only [ofAdd_sum]
    exact prod_supportFinset_velAtPunctured η fun p ↦ Multiplicative.ofAdd (f p)

/-- Measurability of the single-point sum `η ↦ ∑_{x ∈ τ(η)} H(η, v_x, x)` on `𝕂_0(ℝ^d)`. -/
@[fun_prop] theorem measurable_sum_pts_finiteRadonCone {d : ℕ} {α : Type*} [AddCommMonoid α]
    [MeasurableSpace α] [MeasurableAdd₂ α]
    {H : FiniteRadonCone d → PhaseSpace d → α}
    (hH : Measurable fun q : FiniteRadonCone d × PhaseSpace d ↦ H q.1 q.2) :
    Measurable fun η : FiniteRadonCone d ↦
      ∑ x ∈ η.supportFinset.attach,
        H η (η.velAtPunctured (FiniteRadonCone.mem_supportFinset.mp x.2), x.1) :=
  (show (fun η : FiniteRadonCone d ↦ ∑ x ∈ η.supportFinset.attach,
      H η (η.velAtPunctured (FiniteRadonCone.mem_supportFinset.mp x.2), x.1)) =
    (fun γ : FinitePlatoSpace d ↦ ∑ p ∈ γ.toFinset, H (reflectFiniteEquiv γ) p) ∘
      reflectFiniteEquiv.symm from funext fun η ↦ by
    dsimp only [Function.comp_apply]
    rw [sum_supportFinset_velAtPunctured η (H η), reflectFiniteEquiv.apply_symm_apply]) ▸
    (measurable_sum_pts_finitePlato
      (hH.comp (measurable_reflectFiniteEquiv.prodMap measurable_id))).comp
      measurable_reflectFiniteEquiv_symm

/-- **Minlos lemma on `𝕂_0(ℝ^d)` (part 2, `ℝ≥0∞`)**: for `σ = λ ⊗ m` and measurable
`H : 𝕂_0 × (ℝ^d_0 × ℝ^d) → ℝ≥0∞`,
`∫⁻ η, ∑_{x ∈ τ(η)} H(η, v_x, x) ∂ℒ_σ =
  ∫⁻ η, ∫⁻ (v, x), H(η + v δ_x, v, x) ∂σ ∂ℒ_σ` (`main.tex` lines 1010–1017). -/
theorem lintegral_lebesguePoissonMeasureK0_sum_pts {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite lam] [SigmaFinite m] [NullSingletonClass m]
    {H : FiniteRadonCone d → PhaseSpace d → ℝ≥0∞}
    (hH : Measurable fun q : FiniteRadonCone d × PhaseSpace d ↦ H q.1 q.2) :
    ∫⁻ η, ∑ x ∈ η.supportFinset.attach,
          H η (η.velAtPunctured (FiniteRadonCone.mem_supportFinset.mp x.2), x.1)
        ∂lebesguePoissonMeasureK0 (intensityMeasure lam m) =
      ∫⁻ η, ∫⁻ p, H (η.unionLeft (FiniteRadonCone.single p.1 p.2)) p ∂intensityMeasure lam m
        ∂lebesguePoissonMeasureK0 (intensityMeasure lam m) := by
  let σ := intensityMeasure lam m
  have hm_rhs : Measurable fun η : FiniteRadonCone d ↦
      ∫⁻ p, H (η.unionLeft (FiniteRadonCone.single p.1 p.2)) p ∂σ :=
    (hH.comp ((FiniteRadonCone.measurable_unionLeft.comp
      (measurable_fst.prodMk (FiniteRadonCone.measurable_single.comp measurable_snd))).prodMk
      measurable_snd)).lintegral_prod_right'
  rw [lintegral_k0_eq_pi0 σ (measurable_sum_pts_finiteRadonCone hH)]
  simp_rw [sum_supportFinset_velAtPunctured, reflectFiniteEquiv.symm_apply_apply]
  rw [lintegral_lebesguePoissonMeasurePi0_sum_pts lam m
      (hH.comp (measurable_reflectFiniteEquiv.prodMap measurable_id)), lintegral_k0_eq_pi0 σ hm_rhs]
  exact lintegral_congr fun _ ↦ lintegral_congr fun _ ↦ by simp

private lemma integrable_sum_pts_k0_iff_pi0 {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m]
    (H : FiniteRadonCone d → PhaseSpace d → ℝ) :
    Integrable (fun q : FiniteRadonCone d × PhaseSpace d ↦
        H (q.1.unionLeft (FiniteRadonCone.single q.2.1 q.2.2)) q.2)
        ((lebesguePoissonMeasureK0 (intensityMeasure lam m)).prod (intensityMeasure lam m)) ↔
      Integrable (fun q : FinitePlatoSpace d × PhaseSpace d ↦
          H (reflectFiniteEquiv (q.1.unionLeft (FinitePlatoSpace.singleton q.2))) q.2)
        ((lebesguePoissonMeasurePi0 (intensityMeasure lam m)).prod (intensityMeasure lam m)) := by
  let σ := intensityMeasure lam m
  rw [← ((measurePreserving_reflectFiniteEquiv σ).prod (MeasurePreserving.id σ)).integrable_comp_emb
    (reflectFiniteMeasurableEquiv.prodCongr
      (MeasurableEquiv.refl (PhaseSpace d))).measurableEmbedding]
  exact integrable_congr (Filter.Eventually.of_forall fun ⟨_, _⟩ ↦ by simp)

/-- Bochner integrability equivalence for Minlos part 2 on `𝕂_0(ℝ^d)`. -/
theorem integrable_lebesguePoissonMeasureK0_sum_pts_iff {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    {H : FiniteRadonCone d → PhaseSpace d → ℝ}
    (hH : Measurable fun q : FiniteRadonCone d × PhaseSpace d ↦ H q.1 q.2) :
    Integrable (fun η : FiniteRadonCone d ↦ ∑ x ∈ η.supportFinset.attach,
          |H η (η.velAtPunctured (FiniteRadonCone.mem_supportFinset.mp x.2), x.1)|)
        (lebesguePoissonMeasureK0 (intensityMeasure lam m)) ↔
      Integrable (fun q : FiniteRadonCone d × PhaseSpace d ↦
          H (q.1.unionLeft (FiniteRadonCone.single q.2.1 q.2.2)) q.2)
        ((lebesguePoissonMeasureK0 (intensityMeasure lam m)).prod (intensityMeasure lam m)) := by
  refine Iff.trans ?_ ((integrable_lebesguePoissonMeasurePi0_sum_pts_iff lam m
    (H := fun γ p ↦ H (reflectFiniteEquiv γ) p)
    (hH.comp (measurable_reflectFiniteEquiv.prodMap measurable_id))).trans
    (integrable_sum_pts_k0_iff_pi0 lam m H).symm)
  rw [← (measurePreserving_reflectFiniteEquiv (intensityMeasure lam m)).integrable_comp_emb
    reflectFiniteMeasurableEquiv.measurableEmbedding]
  exact integrable_congr (Filter.Eventually.of_forall fun γ ↦ by
    dsimp only [Function.comp_apply]
    rw [sum_supportFinset_velAtPunctured (reflectFiniteEquiv γ)
      fun p ↦ |H (reflectFiniteEquiv γ) p|, reflectFiniteEquiv.symm_apply_apply])

/-- **Minlos lemma on `𝕂_0(ℝ^d)` (part 2, Bochner `ℝ`)**: under integrability of
`(η, p) ↦ H (η.unionLeft (single p.1 p.2)) p` with respect to `ℒ_σ ⊗ σ`,
`∫ η, ∑_{x ∈ τ(η)} H(η, v_x, x) ∂ℒ_σ =
  ∫ η, ∫ (v, x), H(η + v δ_x, v, x) ∂σ ∂ℒ_σ` (`main.tex` lines 1010–1017). -/
theorem integral_lebesguePoissonMeasureK0_sum_pts {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    {H : FiniteRadonCone d → PhaseSpace d → ℝ}
    (hH : Measurable fun q : FiniteRadonCone d × PhaseSpace d ↦ H q.1 q.2)
    (hint : Integrable (fun q : FiniteRadonCone d × PhaseSpace d ↦
        H (q.1.unionLeft (FiniteRadonCone.single q.2.1 q.2.2)) q.2)
      ((lebesguePoissonMeasureK0 (intensityMeasure lam m)).prod (intensityMeasure lam m))) :
    ∫ η, ∑ x ∈ η.supportFinset.attach,
          H η (η.velAtPunctured (FiniteRadonCone.mem_supportFinset.mp x.2), x.1)
        ∂lebesguePoissonMeasureK0 (intensityMeasure lam m) =
      ∫ η, ∫ p, H (η.unionLeft (FiniteRadonCone.single p.1 p.2)) p ∂intensityMeasure lam m
        ∂lebesguePoissonMeasureK0 (intensityMeasure lam m) := by
  let σ := intensityMeasure lam m
  have hint' := (integrable_sum_pts_k0_iff_pi0 lam m H).mp hint
  rw [integral_k0_eq_pi0 σ]
  simp_rw [sum_supportFinset_velAtPunctured, reflectFiniteEquiv.symm_apply_apply]
  rw [integral_lebesguePoissonMeasurePi0_sum_pts lam m
      (hH.comp (measurable_reflectFiniteEquiv.prodMap measurable_id)) hint',
    ← integral_prod _ hint', ← integral_prod _ hint, integral_k0_phase_eq_pi0 σ]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ⟨_, _⟩ ↦ by simp)

/-- **Minlos lemma on `𝕂_0(ℝ^d)` (part 2, Bochner `ℝ`)** assuming integrability of the majorant
`η ↦ ∑_{x ∈ τ(η)} |H(η, v_x, x)|`. -/
theorem integral_lebesguePoissonMeasureK0_sum_pts_of_integrable_sum {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    {H : FiniteRadonCone d → PhaseSpace d → ℝ}
    (hH : Measurable fun q : FiniteRadonCone d × PhaseSpace d ↦ H q.1 q.2)
    (hint : Integrable (fun η : FiniteRadonCone d ↦ ∑ x ∈ η.supportFinset.attach,
        |H η (η.velAtPunctured (FiniteRadonCone.mem_supportFinset.mp x.2), x.1)|)
      (lebesguePoissonMeasureK0 (intensityMeasure lam m))) :
    ∫ η, ∑ x ∈ η.supportFinset.attach,
          H η (η.velAtPunctured (FiniteRadonCone.mem_supportFinset.mp x.2), x.1)
        ∂lebesguePoissonMeasureK0 (intensityMeasure lam m) =
      ∫ η, ∫ p, H (η.unionLeft (FiniteRadonCone.single p.1 p.2)) p ∂intensityMeasure lam m
        ∂lebesguePoissonMeasureK0 (intensityMeasure lam m) :=
  integral_lebesguePoissonMeasureK0_sum_pts lam m hH
    ((integrable_lebesguePoissonMeasureK0_sum_pts_iff lam m hH).mp hint)

end MinlosPart2

end Papers.arxiv_2212_11902
