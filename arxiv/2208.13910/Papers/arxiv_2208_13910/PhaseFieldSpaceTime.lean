module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleš Wodecki, Pavel Strachota, Tomáš
   Oberhuber, Kateřina Škardová, Monika Balázsová, "Numerical Optimization of the Dirichlet
   Boundary Condition in the Phase Field Model with an Application to Pure Substance
   Solidification", arXiv:2208.13910, https://arxiv.org/abs/2208.13910, DOI:
   https://doi.org/10.1016/j.camwa.2023.06.007. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Phase Subdomains, Green's Second Identity, and Space-Time Integration by Parts

Foundational geometric and calculus infrastructure for Section 3 of Wodecki et al.
(`PF-Adjoint1.tex`, `arXiv:2208.13910v1`):

- Solid subdomain `Ω_s(t)`, liquid subdomain `Ω_l(t)`, and phase interface `Γ(t)`
  (–), with pairwise disjointness and
  decomposition of `Ω`.
- Green's second identity on smooth bounded domains `Ω ⊆ EuclideanSpace ℝ (Fin n)` (`n ≥ 2`),
  derived from `TauCeti.PDE.greenFirstIdentity` with outward normal `-gradient ρ`, and the 1D
  interval counterpart on `[a, b] ⊂ ℝ`.
- Space-time `C^{1,2}` regularity predicates `IsSpaceTimeC2` (on `[0, T] × closure Ω`) and
  `IsSpaceTimeC2OneDim` (on `[0, T] × [a, b]`), closed under linear combinations and time
  reversal `t ↦ T - t`, together with space-time integration by parts in time and 1D space.

## Main declarations

* `Papers.arxiv_2208_13910.solidSubdomain`, `Papers.arxiv_2208_13910.liquidSubdomain`,
  `Papers.arxiv_2208_13910.phaseInterface`: phase subdomains and interface.
* `Papers.arxiv_2208_13910.greenSecondIdentity_neg`,
  `Papers.arxiv_2208_13910.greenSecondIdentity_oneDim`: Green's second identities (`n ≥ 2` and
  1D).
* `Papers.arxiv_2208_13910.IsSpaceTimeC2`, `Papers.arxiv_2208_13910.isSpaceTimeC2_of_contDiff`:
  space-time `C^{1,2}` predicate and `ContDiff ℝ 2` constructor.
* `Papers.arxiv_2208_13910.spaceTimeIBP_time`: space-time integration by parts over `[0, T] × Ω`.
* `Papers.arxiv_2208_13910.IsSpaceTimeC2OneDim`,
  `Papers.arxiv_2208_13910.spaceTimeIBP_time_oneDim`,
  `Papers.arxiv_2208_13910.spaceTimeIBP_space_oneDim`: 1D space-time `C^{1,2}` regularity and
  integration by parts over `[0, T] × [a, b]`.

## Source correspondence

* –:
  `Papers.arxiv_2208_13910.solidSubdomain`, `Papers.arxiv_2208_13910.liquidSubdomain`,
  `Papers.arxiv_2208_13910.phaseInterface`,
  `Papers.arxiv_2208_13910.solidSubdomain_union_liquidSubdomain_union_phaseInterface`.
* ,  (Green and time integration by parts):
  `Papers.arxiv_2208_13910.greenSecondIdentity_neg`,
  `Papers.arxiv_2208_13910.spaceTimeIBP_time`,
  `Papers.arxiv_2208_13910.greenSecondIdentity_oneDim`,
  `Papers.arxiv_2208_13910.spaceTimeIBP_time_oneDim`,
  `Papers.arxiv_2208_13910.spaceTimeIBP_space_oneDim`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval Topology

namespace Papers.arxiv_2208_13910

section PhaseSubdomains

variable {n : ℕ}

/-- Solid subdomain `Ω_s(t) = {x ∈ Ω | ytilde t x > 1 / 2}`. -/
def solidSubdomain (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ytilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ Ω | 1 / 2 < ytilde t x}

/-- Liquid subdomain `Ω_l(t) = {x ∈ Ω | ytilde t x < 1 / 2}`. -/
def liquidSubdomain (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ytilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ Ω | ytilde t x < 1 / 2}

/-- Phase interface `Γ(t) = {x ∈ Ω | ytilde t x = 1 / 2}`. -/
def phaseInterface (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ytilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ Ω | ytilde t x = 1 / 2}

lemma solidSubdomain_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ytilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    solidSubdomain Ω ytilde t = {x ∈ Ω | 1 / 2 < ytilde t x} := by rfl

lemma liquidSubdomain_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ytilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    liquidSubdomain Ω ytilde t = {x ∈ Ω | ytilde t x < 1 / 2} := by rfl

lemma phaseInterface_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ytilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    phaseInterface Ω ytilde t = {x ∈ Ω | ytilde t x = 1 / 2} := by rfl

@[simp, grind =]
lemma mem_solidSubdomain {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ytilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ solidSubdomain Ω ytilde t ↔ x ∈ Ω ∧ 1 / 2 < ytilde t x := Iff.rfl

@[simp, grind =]
lemma mem_liquidSubdomain {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ytilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ liquidSubdomain Ω ytilde t ↔ x ∈ Ω ∧ ytilde t x < 1 / 2 := Iff.rfl

@[simp, grind =]
lemma mem_phaseInterface {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ytilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ phaseInterface Ω ytilde t ↔ x ∈ Ω ∧ ytilde t x = 1 / 2 := Iff.rfl

/-- `Ω` decomposes into the union of `solidSubdomain`, `liquidSubdomain`, and
`phaseInterface` at every time `t`. -/
theorem solidSubdomain_union_liquidSubdomain_union_phaseInterface
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ytilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    solidSubdomain Ω ytilde t ∪ liquidSubdomain Ω ytilde t ∪ phaseInterface Ω ytilde t = Ω := by
  ext x
  simp only [mem_union, mem_solidSubdomain, mem_liquidSubdomain, mem_phaseInterface]
  constructor
  · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  · intro hx
    rcases lt_trichotomy (ytilde t x) (1 / 2) with hlt | heq | hgt
    · exact Or.inl (Or.inr ⟨hx, hlt⟩)
    · exact Or.inr ⟨hx, heq⟩
    · exact Or.inl (Or.inl ⟨hx, hgt⟩)

/-- `solidSubdomain` and `liquidSubdomain` are disjoint at every time `t`. -/
theorem disjoint_solidSubdomain_liquidSubdomain (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ytilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    Disjoint (solidSubdomain Ω ytilde t) (liquidSubdomain Ω ytilde t) := by
  rw [Set.disjoint_left]
  intro x h1 h2
  linarith [h1.2, h2.2]

/-- `solidSubdomain` and `phaseInterface` are disjoint at every time `t`. -/
theorem disjoint_solidSubdomain_phaseInterface (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ytilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    Disjoint (solidSubdomain Ω ytilde t) (phaseInterface Ω ytilde t) := by
  rw [Set.disjoint_left]
  intro x h1 h2
  linarith [h1.2, h2.2]

/-- `liquidSubdomain` and `phaseInterface` are disjoint at every time `t`. -/
theorem disjoint_liquidSubdomain_phaseInterface (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ytilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    Disjoint (liquidSubdomain Ω ytilde t) (phaseInterface Ω ytilde t) := by
  rw [Set.disjoint_left]
  intro x h1 h2
  linarith [h1.2, h2.2]

end PhaseSubdomains

section MeasureHelpers

variable {n : ℕ}

lemma integrableOn_continuous_domain {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn f (closure Ω)) : IntegrableOn f Ω :=
  (hf.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure

lemma integrableOn_spaceTime_continuous {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ closure Ω)) :
    Integrable (Function.uncurry f) ((volume.restrict (Ioc 0 T)).prod (volume.restrict Ω)) := by
  have hint_cpt : IntegrableOn (Function.uncurry f) (Icc 0 T ×ˢ closure Ω)
      (volume.prod volume) :=
    hf.integrableOn_compact (isCompact_Icc.prod hΩ.isCompact_closure)
  have hsub : Ioc 0 T ×ˢ Ω ⊆ Icc 0 T ×ˢ closure Ω :=
    Set.prod_mono Ioc_subset_Icc_self subset_closure
  have hint_sub := hint_cpt.mono_set hsub
  rwa [IntegrableOn, ← Measure.prod_restrict] at hint_sub

lemma integrableOn_spaceTime_surface_continuous (hn : 2 ≤ n) {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ frontier Ω)) :
    Integrable (Function.uncurry f)
      ((volume.restrict (Ioc 0 T)).prod (TauCeti.PDE.surfaceMeasure Ω)) := by
  have : IsFiniteMeasure (TauCeti.PDE.surfaceMeasure Ω) :=
    TauCeti.PDE.isFiniteMeasure_surfaceMeasure hn hΩ
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hint_cpt : IntegrableOn (Function.uncurry f) (Icc 0 T ×ˢ frontier Ω)
      (volume.prod (TauCeti.PDE.surfaceMeasure Ω)) :=
    hf.integrableOn_compact (isCompact_Icc.prod hfr_cpt)
  have hsub : Ioc 0 T ×ˢ frontier Ω ⊆ Icc 0 T ×ˢ frontier Ω :=
    Set.prod_mono Ioc_subset_Icc_self Subset.rfl
  have hm := hint_cpt.mono_set hsub
  rwa [IntegrableOn, ← Measure.prod_restrict,
    Measure.restrict_eq_self_of_ae_mem (TauCeti.PDE.ae_surfaceMeasure_frontier Ω)] at hm

lemma intervalIntegrable_space_of_continuous {T : ℝ} (hT : 0 ≤ T)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ closure Ω)) :
    IntervalIntegrable (fun t ↦ ∫ x in Ω, f t x) volume 0 T := by
  have hint := integrableOn_spaceTime_continuous hΩ hf
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hint.integral_prod_left

lemma intervalIntegrable_surface_of_continuous (hn : 2 ≤ n) {T : ℝ} (hT : 0 ≤ T)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ frontier Ω)) :
    IntervalIntegrable (fun t ↦ ∫ x, f t x ∂(TauCeti.PDE.surfaceMeasure Ω)) volume 0 T := by
  have : IsFiniteMeasure (TauCeti.PDE.surfaceMeasure Ω) :=
    TauCeti.PDE.isFiniteMeasure_surfaceMeasure hn hΩ
  have hint := integrableOn_spaceTime_surface_continuous hn hΩ hf
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hint.integral_prod_left

lemma continuousOn_fst_slice {T : ℝ} {α : Type*} [TopologicalSpace α] {S : Set α}
    {f : ℝ → α → ℝ} (t : ℝ) (ht : t ∈ Icc 0 T)
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ S)) :
    ContinuousOn (f t) S :=
  hf.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hx ↦ ⟨ht, hx⟩

lemma continuousOn_snd_slice {T : ℝ} {α : Type*} [TopologicalSpace α] {S : Set α}
    {f : ℝ → α → ℝ} {x : α} (hx : x ∈ S)
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ S)) :
    ContinuousOn (fun t ↦ f t x) (Icc 0 T) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ ht ↦ ⟨ht, hx⟩

lemma intervalIntegral_eq_zero_of_Ioo {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : ∀ t ∈ Ioo 0 T, g t = 0) : ∫ t in (0 : ℝ)..T, g t = 0 := by
  rw [intervalIntegral.integral_of_le hT]
  refine setIntegral_eq_zero_of_ae_eq_zero ?_
  have hne : ∀ᵐ t ∂volume, t ≠ T := by
    rw [ae_iff]
    have heq : {t : ℝ | ¬t ≠ T} = {T} := by ext t; simp
    rw [heq]
    exact measure_singleton T
  filter_upwards [hne] with t htne ht
  exact hg t ⟨ht.1, lt_of_le_of_ne ht.2 htne⟩

end MeasureHelpers

section GreenAndSpaceTimeIBP

variable {n : ℕ}

/-- **Green's Second Identity on Smooth Bounded Domains**: for `n ≥ 2`, `v, p₁ ∈ C²(ℝⁿ)`, and a
global defining function `ρ` (so `-gradient ρ` is the outward unit normal on `frontier Ω`),
`∫_Ω (-Δv) p₁ = -∫_Ω (Δp₁) v + ∫_{∂Ω} v ⟪∇p₁, -∇ρ⟫ dσ - ∫_{∂Ω} p₁ ⟪∇v, -∇ρ⟫ dσ`. -/
theorem greenSecondIdentity_neg (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {v p₁ : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 2 v) (hp₁ : ContDiff ℝ 2 p₁) :
    ∫ x in Ω, (-Laplacian.laplacian v x) * p₁ x =
      -(∫ x in Ω, Laplacian.laplacian p₁ x * v x) +
        (∫ x, v x * ⟪gradient p₁ x, -gradient ρ x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω)) -
        ∫ x, p₁ x * ⟪gradient v x, -gradient ρ x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω) := by
  have h1 := TauCeti.PDE.greenFirstIdentity hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm
    hv (hp₁.of_le (by norm_num))
  have h2 := TauCeti.PDE.greenFirstIdentity hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm
    hp₁ (hv.of_le (by norm_num))
  have hinner_vol : (∫ x in Ω, ⟪gradient v x, gradient p₁ x⟫_ℝ) =
      ∫ x in Ω, ⟪gradient p₁ x, gradient v x⟫_ℝ :=
    setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ real_inner_comm _ _
  have hneg_vol : (∫ x in Ω, (-Laplacian.laplacian v x) * p₁ x) =
      -(∫ x in Ω, Laplacian.laplacian v x * p₁ x) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ ?_
    ring
  have hsurf_p : (∫ x, v x * ⟪gradient p₁ x, -gradient ρ x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω)) =
      -(∫ x, v x * ⟪gradient p₁ x, gradient ρ x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω)) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [inner_neg_right, mul_neg]
  have hsurf_v : (∫ x, p₁ x * ⟪gradient v x, -gradient ρ x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω)) =
      -(∫ x, p₁ x * ⟪gradient v x, gradient ρ x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω)) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [inner_neg_right, mul_neg]
  rw [hneg_vol, h1, hinner_vol, hsurf_p, hsurf_v]
  linarith

/-- Space-time `C^{1,2}` regularity on `[0, T] × closure Ω`: `y` is continuously differentiable in
time on `[0, T]` with derivative `y_t`, `C²` in space at each `t ∈ [0, T]`, and `y`, `y_t`, `Δy`
are continuous on `[0, T] × closure Ω` while `∇y` is continuous on `[0, T] × frontier Ω`. -/
def IsSpaceTimeC2 (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (y y_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, ContDiff ℝ 2 (y t)) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, HasDerivAt (fun s ↦ y s x) (y_t t x) t) ∧
    ContinuousOn (Function.uncurry y) (Icc 0 T ×ˢ closure Ω) ∧
    ContinuousOn (Function.uncurry y_t) (Icc 0 T ×ˢ closure Ω) ∧
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ Laplacian.laplacian (y p.1) p.2)
      (Icc 0 T ×ˢ closure Ω) ∧
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ gradient (y p.1) p.2)
      (Icc 0 T ×ˢ frontier Ω)

lemma isSpaceTimeC2_iff (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (y y_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsSpaceTimeC2 T Ω y y_t ↔
      (∀ t ∈ Icc 0 T, ContDiff ℝ 2 (y t)) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, HasDerivAt (fun s ↦ y s x) (y_t t x) t) ∧
        ContinuousOn (Function.uncurry y) (Icc 0 T ×ˢ closure Ω) ∧
        ContinuousOn (Function.uncurry y_t) (Icc 0 T ×ˢ closure Ω) ∧
        ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ Laplacian.laplacian (y p.1) p.2)
          (Icc 0 T ×ˢ closure Ω) ∧
        ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ gradient (y p.1) p.2)
          (Icc 0 T ×ˢ frontier Ω) := by
  exact Iff.rfl

lemma IsSpaceTimeC2.contDiff_space {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {y y_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hy : IsSpaceTimeC2 T Ω y y_t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ContDiff ℝ 2 (y t) :=
  (isSpaceTimeC2_iff T Ω y y_t).mp hy |>.1 t ht

lemma IsSpaceTimeC2.hasDerivAt_time {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {y y_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hy : IsSpaceTimeC2 T Ω y y_t)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω) :
    HasDerivAt (fun s ↦ y s x) (y_t t x) t :=
  (isSpaceTimeC2_iff T Ω y y_t).mp hy |>.2.1 t ht x hx

lemma IsSpaceTimeC2.continuousOn_val {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {y y_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hy : IsSpaceTimeC2 T Ω y y_t) :
    ContinuousOn (Function.uncurry y) (Icc 0 T ×ˢ closure Ω) :=
  (isSpaceTimeC2_iff T Ω y y_t).mp hy |>.2.2.1

lemma IsSpaceTimeC2.continuousOn_val_frontier {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {y y_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hy : IsSpaceTimeC2 T Ω y y_t) :
    ContinuousOn (Function.uncurry y) (Icc 0 T ×ˢ frontier Ω) :=
  hy.continuousOn_val.mono (Set.prod_mono Subset.rfl frontier_subset_closure)

lemma IsSpaceTimeC2.continuousOn_dt {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {y y_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hy : IsSpaceTimeC2 T Ω y y_t) :
    ContinuousOn (Function.uncurry y_t) (Icc 0 T ×ˢ closure Ω) :=
  (isSpaceTimeC2_iff T Ω y y_t).mp hy |>.2.2.2.1

lemma IsSpaceTimeC2.continuousOn_laplacian {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {y y_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hy : IsSpaceTimeC2 T Ω y y_t) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ Laplacian.laplacian (y p.1) p.2)
      (Icc 0 T ×ˢ closure Ω) :=
  (isSpaceTimeC2_iff T Ω y y_t).mp hy |>.2.2.2.2.1

lemma IsSpaceTimeC2.continuousOn_grad_frontier {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {y y_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hy : IsSpaceTimeC2 T Ω y y_t) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ gradient (y p.1) p.2)
      (Icc 0 T ×ˢ frontier Ω) :=
  (isSpaceTimeC2_iff T Ω y y_t).mp hy |>.2.2.2.2.2

/-- Any globally `C²` space-time function `y` on `ℝ × EuclideanSpace ℝ (Fin n)` satisfies
`IsSpaceTimeC2 T Ω y (fun t x ↦ deriv (fun s ↦ y s x) t)`. -/
theorem isSpaceTimeC2_of_contDiff {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {y : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hy : ContDiff ℝ 2 (Function.uncurry y)) :
    IsSpaceTimeC2 T Ω y (fun t x ↦ deriv (fun s ↦ y s x) t) := by
  have hy_diff : Differentiable ℝ (Function.uncurry y) := hy.differentiable (by norm_num)
  have hderiv_eq : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ deriv (fun s ↦ y s p.2) p.1) =
      fun p ↦ fderiv ℝ (Function.uncurry y) p (1, 0) := by
    funext p
    rcases p with ⟨t, x⟩
    have hline : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
    exact ((hy_diff (t, x)).hasFDerivAt.comp_hasDerivAt t hline).deriv
  let G : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun p ↦ (fderiv ℝ (Function.uncurry y) p).comp
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))
  have hG_cd1 : ContDiff ℝ 1 G :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (ℝ × EuclideanSpace ℝ (Fin n)) ℝ).flip
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) |>.contDiff.comp
      (hy.fderiv_right (m := 1) (by norm_num))
  have hfderiv_y : ∀ t x, fderiv ℝ (y t) x = G (t, x) := fun t x ↦ by
    have hinc : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin n) ↦ (t, x'))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    exact ((hy_diff (t, x)).hasFDerivAt.comp x hinc).fderiv
  have hgrad_eq : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ gradient (y p.1) p.2) =
      fun p ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (G p) := by
    funext p
    rcases p with ⟨t, x⟩
    simp only [gradient, hfderiv_y t x]
  have hlap_eq : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ Laplacian.laplacian (y p.1) p.2) =
      fun p ↦ TauCeti.traceL ((fderiv ℝ G p).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))) := by
    funext p
    rcases p with ⟨t, x⟩
    rw [TauCeti.laplacian_eq_traceL]
    congr 1
    have hG_fun : fderiv ℝ (y t) = fun z ↦ G (t, z) := funext fun z ↦ hfderiv_y t z
    rw [hG_fun]
    have hinc : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin n) ↦ (t, x'))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have hG_diff : DifferentiableAt ℝ G (t, x) :=
      (hG_cd1.differentiable (by norm_num)) (t, x)
    exact (hG_diff.hasFDerivAt.comp x hinc).fderiv
  refine (isSpaceTimeC2_iff T Ω y _).mpr ⟨fun t _ ↦ hy.comp (contDiff_const.prodMk contDiff_id),
    fun t _ x _ ↦ ?_, hy.continuous.continuousOn, ?_, ?_, ?_⟩
  · have hline : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
    exact ((hy_diff (t, x)).hasFDerivAt.comp_hasDerivAt t hline).differentiableAt.hasDerivAt
  · have hcont : Continuous
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ deriv (fun s ↦ y s p.2) p.1) := by
      rw [hderiv_eq]
      exact (hy.continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact hcont.continuousOn
  · have hcont : Continuous
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ Laplacian.laplacian (y p.1) p.2) := by
      rw [hlap_eq]
      have hcomp : Continuous
          (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
            (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))) :=
        ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (ℝ × EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).flip
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))).continuous.comp
          (hG_cd1.continuous_fderiv (by norm_num))
      exact TauCeti.traceL.continuous.comp hcomp
    exact hcont.continuousOn
  · have hcont : Continuous
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ gradient (y p.1) p.2) := by
      rw [hgrad_eq]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
        hG_cd1.continuous
    exact hcont.continuousOn

lemma IsSpaceTimeC2.add {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {y y_t v v_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hy : IsSpaceTimeC2 T Ω y y_t) (hv : IsSpaceTimeC2 T Ω v v_t) :
    IsSpaceTimeC2 T Ω (fun t x ↦ y t x + v t x) (fun t x ↦ y_t t x + v_t t x) := by
  refine (isSpaceTimeC2_iff T Ω (fun t x ↦ y t x + v t x) (fun t x ↦ y_t t x + v_t t x)).mpr
    ⟨fun t ht ↦ (hy.contDiff_space ht).add (hv.contDiff_space ht),
      fun t ht x hx ↦ (hy.hasDerivAt_time ht hx).fun_add (hv.hasDerivAt_time ht hx),
      hy.continuousOn_val.add hv.continuousOn_val,
      hy.continuousOn_dt.add hv.continuousOn_dt, ?_, ?_⟩
  · refine (hy.continuousOn_laplacian.add hv.continuousOn_laplacian).congr fun p hp ↦ ?_
    change Laplacian.laplacian (y p.1 + v p.1) p.2 =
      Laplacian.laplacian (y p.1) p.2 + Laplacian.laplacian (v p.1) p.2
    exact (hy.contDiff_space hp.1).contDiffAt.laplacian_add
      (hv.contDiff_space hp.1).contDiffAt
  · refine (hy.continuousOn_grad_frontier.add hv.continuousOn_grad_frontier).congr fun p hp ↦ ?_
    change gradient (y p.1 + v p.1) p.2 = gradient (y p.1) p.2 + gradient (v p.1) p.2
    exact TauCeti.gradient_add ((hy.contDiff_space hp.1).differentiable (by norm_num) p.2)
      ((hv.contDiff_space hp.1).differentiable (by norm_num) p.2)

lemma IsSpaceTimeC2.smul {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (c : ℝ)
    {y y_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hy : IsSpaceTimeC2 T Ω y y_t) :
    IsSpaceTimeC2 T Ω (fun t x ↦ c * y t x) (fun t x ↦ c * y_t t x) := by
  refine (isSpaceTimeC2_iff T Ω (fun t x ↦ c * y t x) (fun t x ↦ c * y_t t x)).mpr
    ⟨fun t ht ↦ (hy.contDiff_space ht).const_smul c,
      fun t ht x hx ↦ (hy.hasDerivAt_time ht hx).const_mul c,
      continuousOn_const.mul hy.continuousOn_val,
      continuousOn_const.mul hy.continuousOn_dt, ?_, ?_⟩
  · refine ((continuousOn_const (c := c)).mul hy.continuousOn_laplacian).congr fun p hp ↦ ?_
    change Laplacian.laplacian (c • y p.1) p.2 = c * Laplacian.laplacian (y p.1) p.2
    exact InnerProductSpace.laplacian_smul c (hy.contDiff_space hp.1).contDiffAt
  · refine ((continuousOn_const (c := c)).smul hy.continuousOn_grad_frontier).congr fun p hp ↦ ?_
    change gradient (c • y p.1) p.2 = c • gradient (y p.1) p.2
    rw [TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial]

lemma IsSpaceTimeC2.neg {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {y y_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hy : IsSpaceTimeC2 T Ω y y_t) :
    IsSpaceTimeC2 T Ω (fun t x ↦ -y t x) (fun t x ↦ -y_t t x) := by
  simpa only [neg_one_mul] using hy.smul (-1)

lemma IsSpaceTimeC2.sub {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {y y_t v v_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hy : IsSpaceTimeC2 T Ω y y_t) (hv : IsSpaceTimeC2 T Ω v v_t) :
    IsSpaceTimeC2 T Ω (fun t x ↦ y t x - v t x) (fun t x ↦ y_t t x - v_t t x) := by
  simpa only [sub_eq_add_neg] using hy.add hv.neg

/-- Space-time `C^{1,2}` regularity is preserved under time reversal `t ↦ T - t` (with negated time
derivative `t ↦ -y_t (T - t)`). -/
lemma IsSpaceTimeC2.timeRev {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {y y_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hy : IsSpaceTimeC2 T Ω y y_t) :
    IsSpaceTimeC2 T Ω (fun t x ↦ y (T - t) x) (fun t x ↦ -y_t (T - t) x) := by
  have hrev_mem : ∀ {t : ℝ}, t ∈ Icc 0 T → T - t ∈ Icc 0 T := fun ⟨ht0, htT⟩ ↦
    ⟨sub_nonneg.mpr htT, sub_le_self T ht0⟩
  let rev : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) := fun p ↦ (T - p.1, p.2)
  have hrev_cont : Continuous rev := (continuous_const.sub continuous_fst).prodMk continuous_snd
  have hmap_cl : MapsTo rev (Icc 0 T ×ˢ closure Ω) (Icc 0 T ×ˢ closure Ω) := fun _ hp ↦
    ⟨hrev_mem hp.1, hp.2⟩
  have hmap_fr : MapsTo rev (Icc 0 T ×ˢ frontier Ω) (Icc 0 T ×ˢ frontier Ω) := fun _ hp ↦
    ⟨hrev_mem hp.1, hp.2⟩
  have hc_val : ContinuousOn (Function.uncurry fun t x ↦ y (T - t) x)
      (Icc 0 T ×ˢ closure Ω) :=
    (hy.continuousOn_val.comp hrev_cont.continuousOn hmap_cl).congr fun _ _ ↦ by
      dsimp only [rev, Function.comp_apply, Function.uncurry_apply_pair]; rfl
  have hc_dt : ContinuousOn (Function.uncurry fun t x ↦ -y_t (T - t) x)
      (Icc 0 T ×ˢ closure Ω) :=
    (hy.continuousOn_dt.comp hrev_cont.continuousOn hmap_cl).neg.congr fun _ _ ↦ by
      dsimp only [rev, Function.comp_apply, Pi.neg_apply, Function.uncurry_apply_pair]; rfl
  have hc_lap : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        Laplacian.laplacian (fun x ↦ y (T - p.1) x) p.2)
      (Icc 0 T ×ˢ closure Ω) :=
    (hy.continuousOn_laplacian.comp hrev_cont.continuousOn hmap_cl).congr fun _ _ ↦ by
      dsimp only [rev, Function.comp_apply]
  have hc_grad : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ gradient (fun x ↦ y (T - p.1) x) p.2)
      (Icc 0 T ×ˢ frontier Ω) :=
    (hy.continuousOn_grad_frontier.comp hrev_cont.continuousOn hmap_fr).congr fun _ _ ↦ by
      dsimp only [rev, Function.comp_apply]
  refine (isSpaceTimeC2_iff T Ω (fun t x ↦ y (T - t) x) (fun t x ↦ -y_t (T - t) x)).mpr
    ⟨fun t ht ↦ hy.contDiff_space (hrev_mem ht), fun t ht x hx ↦ ?_,
      hc_val, hc_dt, hc_lap, hc_grad⟩
  have hcomp := (hy.hasDerivAt_time (hrev_mem ht) hx).comp t ((hasDerivAt_id' t).const_sub T)
  exact hcomp.congr_deriv (by ring)

/-- **Space-time integration by parts in time**: for `0 ≤ T` and space-time `C^{1,2}` fields
`(v, v_t)` and `(p, p_t)` on `[0, T] × closure Ω`,
`∫_0^T ∫_Ω v_t p = ∫_Ω (p(T) v(T) - p(0) v(0)) - ∫_0^T ∫_Ω p_t v`. -/
theorem spaceTimeIBP_time {T : ℝ} (hT : 0 ≤ T) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {v v_t p p_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : IsSpaceTimeC2 T Ω v v_t) (hp : IsSpaceTimeC2 T Ω p p_t) :
    (∫ t in (0 : ℝ)..T, ∫ x in Ω, v_t t x * p t x) =
      (∫ x in Ω, (p T x * v T x - p 0 x * v 0 x)) -
        ∫ t in (0 : ℝ)..T, ∫ x in Ω, p_t t x * v t x := by
  have hvp_cont : ContinuousOn (Function.uncurry fun t x ↦ v_t t x * p t x)
      (Icc 0 T ×ˢ closure Ω) := hv.continuousOn_dt.mul hp.continuousOn_val
  have hpv_cont : ContinuousOn (Function.uncurry fun t x ↦ p_t t x * v t x)
      (Icc 0 T ×ˢ closure Ω) := hp.continuousOn_dt.mul hv.continuousOn_val
  have hvp_int := integrableOn_spaceTime_continuous hΩ hvp_cont
  have hpv_int := integrableOn_spaceTime_continuous hΩ hpv_cont
  have huIoc : Set.uIoc (0 : ℝ) T = Ioc 0 T := Set.uIoc_of_le hT
  have hswap1 : (∫ t in (0 : ℝ)..T, ∫ x in Ω, v_t t x * p t x) =
      ∫ x in Ω, (∫ t in (0 : ℝ)..T, v_t t x * p t x) :=
    MeasureTheory.intervalIntegral_integral_swap (huIoc ▸ hvp_int)
  have hswap2 : (∫ t in (0 : ℝ)..T, ∫ x in Ω, p_t t x * v t x) =
      ∫ x in Ω, (∫ t in (0 : ℝ)..T, p_t t x * v t x) :=
    MeasureTheory.intervalIntegral_integral_swap (huIoc ▸ hpv_int)
  have hptwise : ∀ x ∈ Ω,
      (∫ t in (0 : ℝ)..T, v_t t x * p t x) =
        (p T x * v T x - p 0 x * v 0 x) - ∫ t in (0 : ℝ)..T, p_t t x * v t x := by
    intro x hx
    have hxcl : x ∈ closure Ω := subset_closure hx
    have hv_t_int : IntervalIntegrable (fun t ↦ v_t t x) volume 0 T :=
      (continuousOn_snd_slice hxcl hv.continuousOn_dt).intervalIntegrable_of_Icc hT
    have hp_t_int : IntervalIntegrable (fun t ↦ p_t t x) volume 0 T :=
      (continuousOn_snd_slice hxcl hp.continuousOn_dt).intervalIntegrable_of_Icc hT
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := 0) (b := T) (u := fun t ↦ v t x) (v := fun t ↦ p t x)
      (u' := fun t ↦ v_t t x) (v' := fun t ↦ p_t t x)
      (fun t ht ↦ hv.hasDerivAt_time (Set.uIcc_of_le hT ▸ ht) hxcl)
      (fun t ht ↦ hp.hasDerivAt_time (Set.uIcc_of_le hT ▸ ht) hxcl)
      hv_t_int hp_t_int
    have hcomm1 : (∫ t in (0 : ℝ)..T, v_t t x * p t x) = ∫ t in (0 : ℝ)..T, p t x * v_t t x :=
      intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
    have hcomm2 : (∫ t in (0 : ℝ)..T, v t x * p_t t x) = ∫ t in (0 : ℝ)..T, p_t t x * v t x :=
      intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
    rw [← hcomm2]
    linarith [hibp, hcomm1]
  have hbd_int : IntegrableOn (fun x ↦ p T x * v T x - p 0 x * v 0 x) Ω := by
    have hT_mem : T ∈ Icc (0 : ℝ) T := right_mem_Icc.mpr hT
    have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) T := left_mem_Icc.mpr hT
    have hcont : ContinuousOn (fun x ↦ p T x * v T x - p 0 x * v 0 x) (closure Ω) :=
      ((continuousOn_fst_slice T hT_mem hp.continuousOn_val).mul
        (continuousOn_fst_slice T hT_mem hv.continuousOn_val)).sub
        ((continuousOn_fst_slice 0 h0_mem hp.continuousOn_val).mul
          (continuousOn_fst_slice 0 h0_mem hv.continuousOn_val))
    exact integrableOn_continuous_domain hΩ hcont
  have htime_int : Integrable (fun x ↦ ∫ t in (0 : ℝ)..T, p_t t x * v t x)
      (volume.restrict Ω) := by
    have hr := hpv_int.integral_prod_right
    refine hr.congr ?_
    filter_upwards with x
    dsimp only [Function.uncurry]
    rw [intervalIntegral.integral_of_le hT]
  rw [hswap1, hswap2]
  rw [setIntegral_congr_fun hΩ.isOpen.measurableSet hptwise]
  exact integral_sub hbd_int htime_int

end GreenAndSpaceTimeIBP

section OneDimGreenAndIBP

/-- **1D Green's Second Identity on `[a, b]`**: for `a ≤ b` and `C²` functions `v, p₁` with first
derivatives `v', p₁'` and continuous second derivatives `v'', p₁''` on `[a, b]`,
`∫_a^b (-v'') p₁ = -∫_a^b p₁'' v + (v(b) p₁'(b) - v(a) p₁'(a)) - (p₁(b) v'(b) - p₁(a) v'(a))`. -/
theorem greenSecondIdentity_oneDim {a b : ℝ} (hab : a ≤ b)
    {v v' v'' p₁ p₁' p₁'' : ℝ → ℝ}
    (hv : ∀ x ∈ Icc a b, HasDerivAt v (v' x) x)
    (hv' : ∀ x ∈ Icc a b, HasDerivAt v' (v'' x) x)
    (hp₁ : ∀ x ∈ Icc a b, HasDerivAt p₁ (p₁' x) x)
    (hp₁' : ∀ x ∈ Icc a b, HasDerivAt p₁' (p₁'' x) x)
    (hv''_cont : ContinuousOn v'' (Icc a b)) (hp₁''_cont : ContinuousOn p₁'' (Icc a b)) :
    (∫ x in a..b, (-v'' x) * p₁ x) =
      -(∫ x in a..b, p₁'' x * v x) +
        (v b * p₁' b - v a * p₁' a) - (p₁ b * v' b - p₁ a * v' a) := by
  have hIcc : [[a, b]] = Icc a b := Set.uIcc_of_le hab
  have hv'_cont : ContinuousOn v' (Icc a b) := fun x hx ↦
    (hv' x hx).continuousAt.continuousWithinAt
  have hp₁'_cont : ContinuousOn p₁' (Icc a b) := fun x hx ↦
    (hp₁' x hx).continuousAt.continuousWithinAt
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (u := v') (v := p₁) (u' := v'') (v' := p₁')
    (fun x hx ↦ hv' x (hIcc ▸ hx)) (fun x hx ↦ hp₁ x (hIcc ▸ hx))
    (hv''_cont.intervalIntegrable_of_Icc hab) (hp₁'_cont.intervalIntegrable_of_Icc hab)
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (u := v) (v := p₁') (u' := v') (v' := p₁'')
    (fun x hx ↦ hv x (hIcc ▸ hx)) (fun x hx ↦ hp₁' x (hIcc ▸ hx))
    (hv'_cont.intervalIntegrable_of_Icc hab) (hp₁''_cont.intervalIntegrable_of_Icc hab)
  have hneg : (∫ x in a..b, (-v'' x) * p₁ x) = -(∫ x in a..b, v'' x * p₁ x) := by
    simp_rw [neg_mul]
    exact intervalIntegral.integral_neg
  have hcomm1 : (∫ x in a..b, p₁'' x * v x) = ∫ x in a..b, v x * p₁'' x :=
    intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  have hcomm2 : (∫ x in a..b, v'' x * p₁ x) = ∫ x in a..b, p₁ x * v'' x :=
    intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  have hcomm3 : (∫ x in a..b, v' x * p₁' x) = ∫ x in a..b, p₁' x * v' x :=
    intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  rw [hneg, hcomm1]
  linarith [hibp1, hibp2, hcomm2, hcomm3]

/-- Space-time `C^{1,2}` regularity on `[0, T] × [a, b]` for 1D phase field models. -/
def IsSpaceTimeC2OneDim (T a b : ℝ) (y y_t y_x y_xx : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, HasDerivAt (y t) (y_x t x) x) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, HasDerivAt (y_x t) (y_xx t x) x) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, HasDerivAt (fun s ↦ y s x) (y_t t x) t) ∧
    ContinuousOn (Function.uncurry y) (Icc 0 T ×ˢ Icc a b) ∧
    ContinuousOn (Function.uncurry y_t) (Icc 0 T ×ˢ Icc a b) ∧
    ContinuousOn (Function.uncurry y_x) (Icc 0 T ×ˢ Icc a b) ∧
    ContinuousOn (Function.uncurry y_xx) (Icc 0 T ×ˢ Icc a b)

lemma isSpaceTimeC2OneDim_iff (T a b : ℝ) (y y_t y_x y_xx : ℝ → ℝ → ℝ) :
    IsSpaceTimeC2OneDim T a b y y_t y_x y_xx ↔
      (∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, HasDerivAt (y t) (y_x t x) x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, HasDerivAt (y_x t) (y_xx t x) x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, HasDerivAt (fun s ↦ y s x) (y_t t x) t) ∧
        ContinuousOn (Function.uncurry y) (Icc 0 T ×ˢ Icc a b) ∧
        ContinuousOn (Function.uncurry y_t) (Icc 0 T ×ˢ Icc a b) ∧
        ContinuousOn (Function.uncurry y_x) (Icc 0 T ×ˢ Icc a b) ∧
        ContinuousOn (Function.uncurry y_xx) (Icc 0 T ×ˢ Icc a b) := by
  exact Iff.rfl

lemma IsSpaceTimeC2OneDim.hasDerivAt_space {T a b : ℝ} {y y_t y_x y_xx : ℝ → ℝ → ℝ}
    (hy : IsSpaceTimeC2OneDim T a b y y_t y_x y_xx) {t : ℝ} (ht : t ∈ Icc 0 T)
    {x : ℝ} (hx : x ∈ Icc a b) : HasDerivAt (y t) (y_x t x) x :=
  (isSpaceTimeC2OneDim_iff T a b y y_t y_x y_xx).mp hy |>.1 t ht x hx

lemma IsSpaceTimeC2OneDim.hasDerivAt_space2 {T a b : ℝ} {y y_t y_x y_xx : ℝ → ℝ → ℝ}
    (hy : IsSpaceTimeC2OneDim T a b y y_t y_x y_xx) {t : ℝ} (ht : t ∈ Icc 0 T)
    {x : ℝ} (hx : x ∈ Icc a b) : HasDerivAt (y_x t) (y_xx t x) x :=
  (isSpaceTimeC2OneDim_iff T a b y y_t y_x y_xx).mp hy |>.2.1 t ht x hx

lemma IsSpaceTimeC2OneDim.hasDerivAt_time {T a b : ℝ} {y y_t y_x y_xx : ℝ → ℝ → ℝ}
    (hy : IsSpaceTimeC2OneDim T a b y y_t y_x y_xx) {t : ℝ} (ht : t ∈ Icc 0 T)
    {x : ℝ} (hx : x ∈ Icc a b) : HasDerivAt (fun s ↦ y s x) (y_t t x) t :=
  (isSpaceTimeC2OneDim_iff T a b y y_t y_x y_xx).mp hy |>.2.2.1 t ht x hx

lemma IsSpaceTimeC2OneDim.continuousOn_val {T a b : ℝ} {y y_t y_x y_xx : ℝ → ℝ → ℝ}
    (hy : IsSpaceTimeC2OneDim T a b y y_t y_x y_xx) :
    ContinuousOn (Function.uncurry y) (Icc 0 T ×ˢ Icc a b) :=
  (isSpaceTimeC2OneDim_iff T a b y y_t y_x y_xx).mp hy |>.2.2.2.1

lemma IsSpaceTimeC2OneDim.continuousOn_dt {T a b : ℝ} {y y_t y_x y_xx : ℝ → ℝ → ℝ}
    (hy : IsSpaceTimeC2OneDim T a b y y_t y_x y_xx) :
    ContinuousOn (Function.uncurry y_t) (Icc 0 T ×ˢ Icc a b) :=
  (isSpaceTimeC2OneDim_iff T a b y y_t y_x y_xx).mp hy |>.2.2.2.2.1

lemma IsSpaceTimeC2OneDim.continuousOn_dx {T a b : ℝ} {y y_t y_x y_xx : ℝ → ℝ → ℝ}
    (hy : IsSpaceTimeC2OneDim T a b y y_t y_x y_xx) :
    ContinuousOn (Function.uncurry y_x) (Icc 0 T ×ˢ Icc a b) :=
  (isSpaceTimeC2OneDim_iff T a b y y_t y_x y_xx).mp hy |>.2.2.2.2.2.1

lemma IsSpaceTimeC2OneDim.continuousOn_dxx {T a b : ℝ} {y y_t y_x y_xx : ℝ → ℝ → ℝ}
    (hy : IsSpaceTimeC2OneDim T a b y y_t y_x y_xx) :
    ContinuousOn (Function.uncurry y_xx) (Icc 0 T ×ˢ Icc a b) :=
  (isSpaceTimeC2OneDim_iff T a b y y_t y_x y_xx).mp hy |>.2.2.2.2.2.2

/-- Time reversal preserves `IsSpaceTimeC2OneDim` (`t ↦ T - t`, negating `y_t`). -/
lemma IsSpaceTimeC2OneDim.timeRev {T a b : ℝ} {y y_t y_x y_xx : ℝ → ℝ → ℝ}
    (hy : IsSpaceTimeC2OneDim T a b y y_t y_x y_xx) :
    IsSpaceTimeC2OneDim T a b (fun t x ↦ y (T - t) x) (fun t x ↦ -y_t (T - t) x)
      (fun t x ↦ y_x (T - t) x) (fun t x ↦ y_xx (T - t) x) := by
  have hrev_mem : ∀ {t : ℝ}, t ∈ Icc 0 T → T - t ∈ Icc 0 T := fun ⟨ht0, htT⟩ ↦
    ⟨sub_nonneg.mpr htT, sub_le_self T ht0⟩
  let rev : ℝ × ℝ → ℝ × ℝ := fun p ↦ (T - p.1, p.2)
  have hrev_cont : Continuous rev := (continuous_const.sub continuous_fst).prodMk continuous_snd
  have hmap : MapsTo rev (Icc 0 T ×ˢ Icc a b) (Icc 0 T ×ˢ Icc a b) := fun _ hp ↦
    ⟨hrev_mem hp.1, hp.2⟩
  refine (isSpaceTimeC2OneDim_iff T a b (fun t x ↦ y (T - t) x) (fun t x ↦ -y_t (T - t) x)
    (fun t x ↦ y_x (T - t) x) (fun t x ↦ y_xx (T - t) x)).mpr
    ⟨fun t ht x hx ↦ hy.hasDerivAt_space (hrev_mem ht) hx,
      fun t ht x hx ↦ hy.hasDerivAt_space2 (hrev_mem ht) hx,
      fun t ht x hx ↦ ?_,
      hy.continuousOn_val.comp hrev_cont.continuousOn hmap,
      (hy.continuousOn_dt.comp hrev_cont.continuousOn hmap).neg,
      hy.continuousOn_dx.comp hrev_cont.continuousOn hmap,
      hy.continuousOn_dxx.comp hrev_cont.continuousOn hmap⟩
  exact ((hy.hasDerivAt_time (hrev_mem ht) hx).comp t
    ((hasDerivAt_id' t).const_sub T)).congr_deriv (by ring)

/-- 1D space-time integration by parts in time over `[0, T] × [a, b]`. -/
theorem spaceTimeIBP_time_oneDim {T a b : ℝ} (hT : 0 ≤ T) (hab : a ≤ b)
    {v v_t v_x v_xx p p_t p_x p_xx : ℝ → ℝ → ℝ}
    (hv : IsSpaceTimeC2OneDim T a b v v_t v_x v_xx)
    (hp : IsSpaceTimeC2OneDim T a b p p_t p_x p_xx) :
    (∫ t in (0 : ℝ)..T, ∫ x in a..b, v_t t x * p t x) =
      (∫ x in a..b, (p T x * v T x - p 0 x * v 0 x)) -
        ∫ t in (0 : ℝ)..T, ∫ x in a..b, p_t t x * v t x := by
  have hint1 : Integrable (Function.uncurry fun t x ↦ v_t t x * p t x)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc a b))) := by
    have hsub : IntegrableOn (Function.uncurry fun t x ↦ v_t t x * p t x)
        (Ioc 0 T ×ˢ Ioc a b) (volume.prod volume) :=
      ((hv.continuousOn_dt.mul hp.continuousOn_val).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rwa [IntegrableOn, ← Measure.prod_restrict] at hsub
  have hint2 : Integrable (Function.uncurry fun t x ↦ p_t t x * v t x)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc a b))) := by
    have hsub : IntegrableOn (Function.uncurry fun t x ↦ p_t t x * v t x)
        (Ioc 0 T ×ˢ Ioc a b) (volume.prod volume) :=
      ((hp.continuousOn_dt.mul hv.continuousOn_val).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rwa [IntegrableOn, ← Measure.prod_restrict] at hsub
  have huIoc : Set.uIoc (0 : ℝ) T = Ioc 0 T := Set.uIoc_of_le hT
  have hswap1 : (∫ t in (0 : ℝ)..T, ∫ x in a..b, v_t t x * p t x) =
      ∫ x in a..b, ∫ t in (0 : ℝ)..T, v_t t x * p t x := by
    simp_rw [intervalIntegral.integral_of_le hab]
    exact MeasureTheory.intervalIntegral_integral_swap (huIoc ▸ hint1)
  have hswap2 : (∫ t in (0 : ℝ)..T, ∫ x in a..b, p_t t x * v t x) =
      ∫ x in a..b, ∫ t in (0 : ℝ)..T, p_t t x * v t x := by
    simp_rw [intervalIntegral.integral_of_le hab]
    exact MeasureTheory.intervalIntegral_integral_swap (huIoc ▸ hint2)
  have hptwise : ∀ x ∈ Icc a b,
      (∫ t in (0 : ℝ)..T, v_t t x * p t x) =
        (p T x * v T x - p 0 x * v 0 x) - ∫ t in (0 : ℝ)..T, p_t t x * v t x := by
    intro x hx
    have hv_t_int : IntervalIntegrable (fun t ↦ v_t t x) volume 0 T :=
      (continuousOn_snd_slice hx hv.continuousOn_dt).intervalIntegrable_of_Icc hT
    have hp_t_int : IntervalIntegrable (fun t ↦ p_t t x) volume 0 T :=
      (continuousOn_snd_slice hx hp.continuousOn_dt).intervalIntegrable_of_Icc hT
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := 0) (b := T) (u := fun t ↦ v t x) (v := fun t ↦ p t x)
      (u' := fun t ↦ v_t t x) (v' := fun t ↦ p_t t x)
      (fun t ht ↦ hv.hasDerivAt_time (Set.uIcc_of_le hT ▸ ht) hx)
      (fun t ht ↦ hp.hasDerivAt_time (Set.uIcc_of_le hT ▸ ht) hx)
      hv_t_int hp_t_int
    have hcomm1 : (∫ t in (0 : ℝ)..T, v_t t x * p t x) = ∫ t in (0 : ℝ)..T, p t x * v_t t x :=
      intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
    have hcomm2 : (∫ t in (0 : ℝ)..T, v t x * p_t t x) = ∫ t in (0 : ℝ)..T, p_t t x * v t x :=
      intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
    rw [← hcomm2]
    linarith [hibp, hcomm1]
  have hbd_int : IntervalIntegrable (fun x ↦ p T x * v T x - p 0 x * v 0 x) volume a b := by
    have hT_mem : T ∈ Icc (0 : ℝ) T := right_mem_Icc.mpr hT
    have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) T := left_mem_Icc.mpr hT
    have hcont : ContinuousOn (fun x ↦ p T x * v T x - p 0 x * v 0 x) (Icc a b) :=
      ((continuousOn_fst_slice T hT_mem hp.continuousOn_val).mul
        (continuousOn_fst_slice T hT_mem hv.continuousOn_val)).sub
        ((continuousOn_fst_slice 0 h0_mem hp.continuousOn_val).mul
          (continuousOn_fst_slice 0 h0_mem hv.continuousOn_val))
    exact hcont.intervalIntegrable_of_Icc hab
  have htime_int : IntervalIntegrable (fun x ↦ ∫ t in (0 : ℝ)..T, p_t t x * v t x) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hr := hint2.integral_prod_right
    refine hr.congr ?_
    filter_upwards with x
    dsimp only [Function.uncurry]
    rw [intervalIntegral.integral_of_le hT]
  rw [hswap1, hswap2]
  rw [intervalIntegral.integral_congr (fun x hx ↦ hptwise x (Set.uIcc_of_le hab ▸ hx))]
  exact intervalIntegral.integral_sub hbd_int htime_int

/-- 1D space-time integration by parts in space over `[0, T] × [a, b]`. -/
theorem spaceTimeIBP_space_oneDim {T a b : ℝ} (hT : 0 ≤ T) (hab : a ≤ b)
    {v v_t v_x v_xx p₁ p₁_t p₁_x p₁_xx : ℝ → ℝ → ℝ}
    (hv : IsSpaceTimeC2OneDim T a b v v_t v_x v_xx)
    (hp₁ : IsSpaceTimeC2OneDim T a b p₁ p₁_t p₁_x p₁_xx) :
    (∫ t in (0 : ℝ)..T, ∫ x in a..b, (-v_xx t x) * p₁ t x) =
      -(∫ t in (0 : ℝ)..T, ∫ x in a..b, p₁_xx t x * v t x) +
        (∫ t in (0 : ℝ)..T, (v t b * p₁_x t b - v t a * p₁_x t a)) -
        ∫ t in (0 : ℝ)..T, (p₁ t b * v_x t b - p₁ t a * v_x t a) := by
  have hpt : ∀ t ∈ [[(0 : ℝ), T]],
      (∫ x in a..b, (-v_xx t x) * p₁ t x) =
        (-(∫ x in a..b, p₁_xx t x * v t x) +
          (v t b * p₁_x t b - v t a * p₁_x t a)) -
          (p₁ t b * v_x t b - p₁ t a * v_x t a) := fun t ht ↦ by
    have ht_mem : t ∈ Icc 0 T := Set.uIcc_of_le hT ▸ ht
    exact greenSecondIdentity_oneDim hab
      (fun x hx ↦ hv.hasDerivAt_space ht_mem hx) (fun x hx ↦ hv.hasDerivAt_space2 ht_mem hx)
      (fun x hx ↦ hp₁.hasDerivAt_space ht_mem hx) (fun x hx ↦ hp₁.hasDerivAt_space2 ht_mem hx)
      (continuousOn_fst_slice t ht_mem hv.continuousOn_dxx)
      (continuousOn_fst_slice t ht_mem hp₁.continuousOn_dxx)
  have hint_pxx : Integrable (Function.uncurry fun t x ↦ p₁_xx t x * v t x)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc a b))) := by
    have hsub : IntegrableOn (Function.uncurry fun t x ↦ p₁_xx t x * v t x)
        (Ioc 0 T ×ˢ Ioc a b) (volume.prod volume) :=
      ((hp₁.continuousOn_dxx.mul hv.continuousOn_val).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rwa [IntegrableOn, ← Measure.prod_restrict] at hsub
  have hi_vol : IntervalIntegrable (fun t ↦ ∫ x in a..b, p₁_xx t x * v t x) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    have hl := hint_pxx.integral_prod_left
    refine hl.congr ?_
    filter_upwards with t
    dsimp only [Function.uncurry]
    rw [intervalIntegral.integral_of_le hab]
  have hi_vol_neg : IntervalIntegrable (fun t ↦ -(∫ x in a..b, p₁_xx t x * v t x)) volume 0 T :=
    hi_vol.neg
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb_mem : b ∈ Icc a b := right_mem_Icc.mpr hab
  have hi_b1 : IntervalIntegrable (fun t ↦ v t b * p₁_x t b - v t a * p₁_x t a) volume 0 T :=
    (((continuousOn_snd_slice hb_mem hv.continuousOn_val).mul
      (continuousOn_snd_slice hb_mem hp₁.continuousOn_dx)).sub
      ((continuousOn_snd_slice ha_mem hv.continuousOn_val).mul
        (continuousOn_snd_slice ha_mem hp₁.continuousOn_dx))).intervalIntegrable_of_Icc hT
  have hi_b2 : IntervalIntegrable (fun t ↦ p₁ t b * v_x t b - p₁ t a * v_x t a) volume 0 T :=
    (((continuousOn_snd_slice hb_mem hp₁.continuousOn_val).mul
      (continuousOn_snd_slice hb_mem hv.continuousOn_dx)).sub
      ((continuousOn_snd_slice ha_mem hp₁.continuousOn_val).mul
        (continuousOn_snd_slice ha_mem hv.continuousOn_dx))).intervalIntegrable_of_Icc hT
  rw [intervalIntegral.integral_congr hpt,
    intervalIntegral.integral_sub (hi_vol_neg.add hi_b1) hi_b2,
    intervalIntegral.integral_add hi_vol_neg hi_b1,
    intervalIntegral.integral_neg]

end OneDimGreenAndIBP

end Papers.arxiv_2208_13910
