module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel W. van Wyk and Dana P. Williams,
"Properties preserved by groupoid equivalence", arXiv:2203.15620 (v1),
https://arxiv.org/abs/2203.15620. Original paper copyright (c) 2022 Daniel W. van Wyk and
Dana P. Williams, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2203_15620.HaarSystem
public import Papers.arxiv_2203_15620.ProperCartan
public import Mathlib.Analysis.Complex.Circle

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.TietzeExtension

/-!
# Integrable Groupoids and Equivalence Invariance

This module formalizes integrable groupoids and equivalence invariance of integrability in
Section 5 (`\label{sec:integrable-groupoids}`, `main.tex:1329–1373`) of van Wyk and Williams
(*Properties preserved by groupoid equivalence*, `arXiv:2203.15620v1`):

1. **Integrable Haar systems and independence of Haar system choice (`\eqref{eq:10}`)**:
   `Papers.«arxiv-2203.15620».HaarSystem.IsIntegrable`,
   `Papers.«arxiv-2203.15620».HasIntegrableHaarSystem`, and
   `Papers.«arxiv-2203.15620».HaarSystem.isIntegrable_iff_of_isOpenGroupoid`.
2. **Isomorphism, blow-up, and equivalence invariance (`\label{prop-bounded-trace}`)**:
   `Papers.«arxiv-2203.15620».TopGroupoidIso.isIntegrable_haarSystem_iff`,
   `Papers.«arxiv-2203.15620».HaarSystem.isIntegrable_blowUp_iff`,
   `Papers.«arxiv-2203.15620».hasIntegrableHaarSystem_iff_blowUp`,
   `Papers.«arxiv-2203.15620».hasIntegrableHaarSystem_iff_of_equivalence`, and
   `Papers.«arxiv-2203.15620».integrable_of_equivalence`.

## Main declarations

- `Papers.«arxiv-2203.15620».HaarSystem.IsIntegrable`,
  `Papers.«arxiv-2203.15620».HasIntegrableHaarSystem`,
  `Papers.«arxiv-2203.15620».HaarSystem.isIntegrable_iff_of_isOpenGroupoid`.
- `Papers.«arxiv-2203.15620».TopGroupoidIso.isIntegrable_haarSystem_iff`,
  `Papers.«arxiv-2203.15620».HaarSystem.isIntegrable_blowUp_iff`,
  `Papers.«arxiv-2203.15620».hasIntegrableHaarSystem_iff_blowUp`.
- `Papers.«arxiv-2203.15620».hasIntegrableHaarSystem_iff_of_equivalence`,
  `Papers.«arxiv-2203.15620».integrable_of_equivalence`.

## Source correspondence

- `\eqref{eq:10}` (`main.tex:1336`):
  `Papers.«arxiv-2203.15620».HaarSystem.IsIntegrable`,
  `Papers.«arxiv-2203.15620».HasIntegrableHaarSystem`.
- `\label{prop-bounded-trace}` (`main.tex:1355`):
  `Papers.«arxiv-2203.15620».hasIntegrableHaarSystem_iff_of_equivalence`,
  `Papers.«arxiv-2203.15620».integrable_of_equivalence`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2203_15620

open CategoryTheory Filter Function MeasureTheory Set TopologicalSpace Topology
open TauCeti (IsTopologicalGroupoid)
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal

local instance instLCObjOpenGroupoidInt {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsOpenGroupoid G] :
    LocallyCompactSpace G :=
  IsOpenGroupoid.locallyCompactSpace_obj

local instance instT2ObjOpenGroupoidInt {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsOpenGroupoid G] : T2Space G :=
  IsOpenGroupoid.t2Space_obj

local instance instLCTotOpenGroupoidInt {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsOpenGroupoid G] :
    LocallyCompactSpace (Quiver.Total G) := IsOpenGroupoid.locallyCompactSpace_total

local instance instT2TotOpenGroupoidInt {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsOpenGroupoid G] :
    T2Space (Quiver.Total G) :=
  IsOpenGroupoid.t2Space_total

section MeasureAndGroupoidHelpers

private theorem total_comp_inv_right {C : Type*} [Category C] [IsGroupoid C]
    (d a : Quiver.Total C) (h : d.right = a.right) :
    (d.comp ⟨a.right, a.left, inv a.hom⟩ h).comp a
      (Quiver.Total.comp_right d ⟨a.right, a.left, inv a.hom⟩ h) = d := by
  obtain ⟨u, w, f⟩ := d; obtain ⟨v, w', g⟩ := a; dsimp at h; subst h; simp [Quiver.Total.comp_def]

private theorem total_inv_comp_self_right {C : Type*} [Category C] [IsGroupoid C]
    (c d : Quiver.Total C) (h : c.right = d.right) :
    (⟨(d.comp ⟨c.right, c.left, inv c.hom⟩ h.symm).right,
      (d.comp ⟨c.right, c.left, inv c.hom⟩ h.symm).left,
      inv (d.comp ⟨c.right, c.left, inv c.hom⟩ h.symm).hom⟩ : Quiver.Total C).comp
        d (Quiver.Total.comp_left d ⟨c.right, c.left, inv c.hom⟩ h.symm) = c := by
  obtain ⟨x, u, f⟩ := c; obtain ⟨y, u', g⟩ := d; dsimp at h; subst h
  have h1 : ({ left := y, right := u, hom := g } : Quiver.Total C).comp ⟨u, x, inv f⟩ rfl =
      ⟨y, x, g ≫ inv f⟩ := by simp [Quiver.Total.comp_def]
  have key : ∀ (w : Quiver.Total C) (hw : w.left = y), w = ⟨y, x, g ≫ inv f⟩ →
      (⟨w.right, w.left, inv w.hom⟩ : Quiver.Total C).comp ⟨y, u, g⟩ hw = ⟨x, u, f⟩ := by
    rintro _ _ rfl; simp [Quiver.Total.comp_def]
  exact key _ _ h1

private noncomputable def totalInvHomeomorph {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsTopologicalGroupoid C] :
    Quiver.Total C ≃ₜ Quiver.Total C where
  toFun a := ⟨a.right, a.left, inv a.hom⟩
  invFun a := ⟨a.right, a.left, inv a.hom⟩
  left_inv := fun ⟨_, _, _⟩ ↦ by simp
  right_inv := fun ⟨_, _, _⟩ ↦ by simp
  continuous_toFun := IsTopologicalGroupoid.continuous_inverse
  continuous_invFun := IsTopologicalGroupoid.continuous_inverse

private lemma exists_cc_one_on_isCompact {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] {K : Set X} (hK : IsCompact K) :
    ∃ Φ : C_c(X, ℝ), (∀ x, 0 ≤ Φ x) ∧ (∀ x ∈ K, Φ x = 1) ∧ ∀ x, Φ x ≤ 1 := by
  obtain ⟨φ, h1, hcomp, _, hIcc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
  exact ⟨⟨φ, hasCompactSupport_def.mpr hcomp⟩, fun x ↦ (hIcc x).1, h1, fun x ↦ (hIcc x).2⟩

private theorem ContinuousFiberSystem.measure_closed_le_of_exists_functional {X Y : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [TopologicalSpace Y]
    {f : X → Y} (S : ContinuousFiberSystem f) (y : Y)
    {F : Set X} (hF : IsClosed F) {M : ℝ≥0} (hK : ∀ K : Set X, K ⊆ F → IsCompact K →
      ∃ Φ : C_c(X, ℝ), (∀ x, 0 ≤ Φ x) ∧ (∀ x ∈ K, 1 ≤ Φ x) ∧ S.functional y Φ ≤ M) :
    S.measure y F ≤ M := S.measure_closed_le_of_isCompact y hF fun K hKF hKc ↦ by
  obtain ⟨Φ, hΦ_nn, hΦ_one, hΦ_le⟩ := hK K hKF hKc
  exact S.measure_isCompact_le_of_functional y hKc hΦ_nn hΦ_one hΦ_le

private theorem integral_indicator_const_eq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {A : Set X} (hA : MeasurableSet A) (c : ℝ) :
    ∫ x, A.indicator (fun _ ↦ c) x ∂μ = c * (μ A).toReal := by
  rw [integral_indicator hA, integral_const, smul_eq_mul, mul_comm]; simp [Measure.real]

private theorem integral_le_mul_of_le_indicator {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (Φ : C_c(X, ℝ)) {A : Set X} (hA : MeasurableSet A) {C : ℝ} (hC : 0 ≤ C) {M : ℝ≥0}
    (hμA : μ A ≤ M) (hle : ∀ x, Φ x ≤ A.indicator (fun _ ↦ C) x) :
    ∫ x, Φ x ∂μ ≤ C * (M : ℝ) := by
  have hfin : μ A < ⊤ := hμA.trans_lt ENNReal.coe_lt_top
  calc ∫ x, Φ x ∂μ ≤ ∫ x, A.indicator (fun _ ↦ C) x ∂μ :=
        integral_mono (Φ.continuous.integrable_of_hasCompactSupport Φ.hasCompactSupport)
          ((integrableOn_const (hs := hfin.ne)).integrable_indicator hA) hle
    _ = C * (μ A).toReal := integral_indicator_const_eq μ hA C
    _ ≤ C * (M : ℝ) := mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal NNReal.zero_le_coe
          (hμA.trans_eq ENNReal.ofReal_coe_nnreal.symm)) hC

private lemma ContinuousFiberSystem.exists_pos_inf_on_isCompact {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (S : ContinuousFiberSystem f) {N : Set Y} (hN : IsCompact N) (hN_ne : N.Nonempty)
    (Φ : C_c(X, ℝ)) (hpos : ∀ v ∈ N, 0 < S.functional v Φ) :
    ∃ m : ℝ, 0 < m ∧ ∀ v ∈ N, m ≤ S.functional v Φ := by
  obtain ⟨v₀, hv₀N, hv₀_eq⟩ :=
    (hN.image_of_continuousOn (S.continuous_apply Φ).continuousOn).sInf_mem (hN_ne.image _)
  exact ⟨sInf ((fun v : Y ↦ S.functional v Φ) '' N), hv₀_eq ▸ hpos v₀ hv₀N, fun v hv ↦
    csInf_le (hN.image_of_continuousOn (S.continuous_apply Φ).continuousOn).bddBelow ⟨v, hv, rfl⟩⟩

end MeasureAndGroupoidHelpers

/-! ### 1. Integrable Haar Systems (`\eqref{eq:10}`) -/

/-- A groupoid `G` with left Haar system `μ = {λ^u}_{u ∈ G^{(0)}}` is **integrable**
(`\eqref{eq:10}`, `main.tex:1336`) if for every compact subset `N ⊆ G^{(0)}`,
`sup_{u ∈ N} λ^u(s⁻¹(N)) < ∞`. -/
def HaarSystem.IsIntegrable {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsOpenGroupoid G]
    (μ : HaarSystem G) : Prop :=
  let _ : MeasurableSpace (Quiver.Total G) := borel (Quiver.Total G)
  have : BorelSpace (Quiver.Total G) := ⟨rfl⟩
  ∀ N : Set G, IsCompact N →
    ∃ M : ℝ≥0, ∀ u ∈ N, μ.toContinuousFiberSystem.measure u (Quiver.Total.left ⁻¹' N) ≤ M

/-- Definitional unfolding of `HaarSystem.IsIntegrable`. -/
theorem HaarSystem.isIntegrable_def {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsOpenGroupoid G]
    (μ : HaarSystem G) :
    μ.IsIntegrable ↔
      (let _ : MeasurableSpace (Quiver.Total G) := borel (Quiver.Total G)
      have : BorelSpace (Quiver.Total G) := ⟨rfl⟩
      ∀ N : Set G, IsCompact N →
        ∃ M : ℝ≥0, ∀ u ∈ N, μ.toContinuousFiberSystem.measure u (Quiver.Total.left ⁻¹' N) ≤ M) :=
  Iff.rfl

/-- Characterization of `HaarSystem.IsIntegrable` with respect to any `BorelSpace` instance on
`Quiver.Total G`. -/
theorem HaarSystem.isIntegrable_iff (G : Type*) [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsOpenGroupoid G]
    [MeasurableSpace (Quiver.Total G)] [BorelSpace (Quiver.Total G)]
    (μ : HaarSystem G) :
    μ.IsIntegrable ↔
      ∀ N : Set G, IsCompact N →
        ∃ M : ℝ≥0, ∀ u ∈ N, μ.toContinuousFiberSystem.measure u (Quiver.Total.left ⁻¹' N) ≤ M := by
  have h := BorelSpace.measurable_eq (α := Quiver.Total G)
  subst h; rfl

/-- Existence of an integrable left Haar system on `G`. -/
def HasIntegrableHaarSystem (G : Type*) [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsOpenGroupoid G] : Prop :=
  ∃ μ : HaarSystem G, μ.IsIntegrable

@[simp, grind =]
theorem hasIntegrableHaarSystem_iff (G : Type*) [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsOpenGroupoid G] :
    HasIntegrableHaarSystem G ↔ ∃ μ : HaarSystem G, μ.IsIntegrable := Iff.rfl

/-! ### 2. Independence of Haar System Choice and Equivalence Invariance
(`\label{prop-bounded-trace}`) -/

section Integrable

variable {G : Type*} [Category G] [IsGroupoid G]
  [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsOpenGroupoid G]

private theorem isCompact_mulImage {A B : Set (Quiver.Total G)} (hA : IsCompact A)
    (hB : IsCompact B) : IsCompact
      ((fun p : ↥((A ×ˢ B) ∩ { p : Quiver.Total G × Quiver.Total G | p.1.right = p.2.left }) ↦
        p.1.1.comp p.1.2 p.2.2) '' univ) := by
  let P := (A ×ˢ B) ∩ { p : Quiver.Total G × Quiver.Total G | p.1.right = p.2.left }
  have hP : IsCompact P := (hA.prod hB).inter_right
    (isClosed_eq (IsTopologicalGroupoid.continuous_target.comp continuous_fst)
      (IsTopologicalGroupoid.continuous_source.comp continuous_snd))
  have : CompactSpace ↥P := isCompact_iff_compactSpace.mp hP
  exact isCompact_univ.image (IsTopologicalGroupoid.continuous_comp.comp
    (continuous_subtype_val.subtype_mk (fun p : ↥P ↦ p.2.2)))

/-- **Independence of Haar system choice for integrability**: on any second countable locally
compact Hausdorff groupoid `G` with open range and source maps, any two left Haar systems `μ₁` and
`μ₂` satisfy `μ₁.IsIntegrable ↔ μ₂.IsIntegrable`. -/
theorem HaarSystem.isIntegrable_iff_of_isOpenGroupoid
    [SecondCountableTopology (Quiver.Total G)]
    (μ₁ μ₂ : HaarSystem G) : μ₁.IsIntegrable ↔ μ₂.IsIntegrable := by
  let _ := borel (Quiver.Total G); have : BorelSpace (Quiver.Total G) := ⟨rfl⟩
  rw [HaarSystem.isIntegrable_iff, HaarSystem.isIntegrable_iff]
  suffices h_imp : ∀ (ν₁ ν₂ : HaarSystem G), (∀ N : Set G, IsCompact N →
        ∃ M : ℝ≥0, ∀ u ∈ N, ν₁.toContinuousFiberSystem.measure u (Quiver.Total.left ⁻¹' N) ≤ M) →
      ∀ N : Set G, IsCompact N →
        ∃ M : ℝ≥0, ∀ u ∈ N, ν₂.toContinuousFiberSystem.measure u (Quiver.Total.left ⁻¹' N) ≤ M from
    ⟨h_imp μ₁ μ₂, h_imp μ₂ μ₁⟩
  intro ν₁ ν₂ hν₁ N hN; rcases N.eq_empty_or_nonempty with rfl | hN_ne
  · exact ⟨0, fun _ hx ↦ False.elim hx⟩
  have hexΦ : ∀ v : G,
      ∃ Φv : C_c(Quiver.Total G, ℝ), (∀ x, 0 ≤ Φv x) ∧ 0 < ν₁.functional v Φv := fun v ↦ by
    obtain ⟨φ₀, hφ₀_nn, hφ₀_one, _⟩ :=
      exists_cc_one_on_isCompact (isCompact_singleton (x := (⟨v, v, 𝟙 v⟩ : Quiver.Total G)))
    exact ⟨φ₀, hφ₀_nn, ν₁.pos_of_pos_on_fiber v φ₀ hφ₀_nn
      ⟨⟨v, v, 𝟙 v⟩, rfl, by rw [hφ₀_one _ rfl]; exact zero_lt_one⟩⟩
  choose Φv hΦv_nn hΦv_pos using hexΦ
  obtain ⟨s, hs⟩ := hN.elim_finite_subcover (fun v : G ↦ { w : G | 0 < ν₁.functional w (Φv v) })
    (fun v ↦ isOpen_lt continuous_const (ν₁.continuous_apply (Φv v)))
    (fun v _ ↦ mem_iUnion.mpr ⟨v, hΦv_pos v⟩)
  let Φ : C_c(Quiver.Total G, ℝ) := ∑ v ∈ s, Φv v
  have hΦ_nn : ∀ γ : Quiver.Total G, 0 ≤ Φ γ := fun γ ↦ by
    change 0 ≤ (∑ v ∈ s, Φv v) γ; rw [CompactlySupportedContinuousMap.sum_apply]
    exact Finset.sum_nonneg fun v _ ↦ hΦv_nn v γ
  obtain ⟨m₁, hm₁_pos, hm₁_le⟩ := ν₁.toContinuousFiberSystem.exists_pos_inf_on_isCompact
    hN hN_ne Φ fun v hv ↦ by
      obtain ⟨w, hws, hvw⟩ := mem_iUnion₂.mp (hs hv)
      rw [show ν₁.functional v Φ = ∑ z ∈ s, ν₁.functional v (Φv z) from map_sum _ _ _]
      exact Finset.sum_pos' (fun z _ ↦ (ν₁.functional v).map_nonneg (hΦv_nn z)) ⟨w, hws, hvw⟩
  let Φ_inv := pullbackCcOfClosedEmbedding totalInvHomeomorph.isClosedEmbedding Φ
  let N_Φ : Set G := Quiver.Total.right '' tsupport Φ_inv; have hN_Φ : IsCompact N_Φ :=
    Φ_inv.hasCompactSupport.isCompact.image IsTopologicalGroupoid.continuous_target
  let M₂ : ℝ := max 0 (sSup ((fun w : G ↦ ν₂.functional w Φ_inv) '' N_Φ))
  have hM₂_ge : ∀ w : G, ν₂.functional w Φ_inv ≤ M₂ := fun w ↦ by
    by_cases hw : w ∈ N_Φ
    · exact (le_csSup (hN_Φ.image_of_continuousOn
        (ν₂.continuous_apply Φ_inv).continuousOn).bddAbove ⟨w, hw, rfl⟩).trans (le_max_right _ _)
    · rw [ν₂.eq_zero_of_eq_zero_on_fiber w Φ_inv fun ζ hζ ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ hw ⟨ζ, hm, hζ⟩]; exact le_max_left _ _
  obtain ⟨M₁, hM₁⟩ := hν₁ (N ∪ N_Φ) (hN.union hN_Φ)
  let Bnd : ℝ≥0 := ⟨(M₂ * (M₁ : ℝ)) / m₁, by positivity⟩
  refine ⟨Bnd, fun u hu ↦ ?_⟩
  refine ν₂.toContinuousFiberSystem.measure_closed_le_of_isCompact u
    (hN.isClosed.preimage IsTopologicalGroupoid.continuous_source) fun K hKN hK ↦ ?_
  let Ru : Set (Quiver.Total G) := Quiver.Total.right ⁻¹' {u}
  have hRu_closed : IsClosed Ru :=
    isClosed_singleton.preimage IsTopologicalGroupoid.continuous_target
  let Ku : Set (Quiver.Total G) := K ∩ Ru; have hKu : IsCompact Ku := hK.inter_right hRu_closed
  have hK_eq_Ku :
      ν₂.toContinuousFiberSystem.measure u K = ν₂.toContinuousFiberSystem.measure u Ku := by
    refine le_antisymm ?_ (measure_mono inter_subset_left)
    have hsub : ν₂.toContinuousFiberSystem.measure u K ≤
        ν₂.toContinuousFiberSystem.measure u Ku + ν₂.toContinuousFiberSystem.measure u Ruᶜ :=
      (measure_mono fun γ hγ ↦ by_cases (fun h : γ ∈ Ru ↦ Or.inl ⟨hγ, h⟩) Or.inr).trans
        (measure_union_le _ _)
    rwa [ν₂.toContinuousFiberSystem.measure_compl_fiber_eq_zero
      IsTopologicalGroupoid.continuous_target u, add_zero] at hsub
  rw [hK_eq_Ku]; let Cδ : Set (Quiver.Total G) :=
    (fun p : ↥((tsupport Φ ×ˢ Ku) ∩ { p | p.1.right = p.2.left }) ↦ p.1.1.comp p.1.2 p.2.2) '' univ
  have hCδ : IsCompact Cδ := isCompact_mulImage Φ.hasCompactSupport hKu
  have hCδ_r : ∀ δ ∈ Cδ, δ.right = u := by
    rintro _ ⟨⟨⟨ζ, γ'⟩, hmem, hcomp⟩, -, rfl⟩
    exact (Quiver.Total.comp_right ζ γ' hcomp).trans hmem.2.2
  let Cγ : Set (Quiver.Total G) :=
    (fun p : ↥((tsupport Φ_inv ×ˢ Cδ) ∩ { p | p.1.right = p.2.left }) ↦
      p.1.1.comp p.1.2 p.2.2) '' univ
  have hCγ : IsCompact Cγ := isCompact_mulImage Φ_inv.hasCompactSupport hCδ
  let Dom : Set (Quiver.Total G × Quiver.Total G) := Ru ×ˢ Cδ
  have hDom_closed : IsClosed Dom := hRu_closed.prod hCδ.isClosed; let F_dom : C_c(↥Dom, ℝ) :=
    { toFun := fun p ↦ Φ (p.1.2.comp ⟨p.1.1.right, p.1.1.left, inv p.1.1.hom⟩
        ((hCδ_r p.1.2 p.2.2).trans p.2.1.symm))
      continuous_toFun := Φ.continuous.comp (IsTopologicalGroupoid.continuous_comp.comp
        (((continuous_snd.comp continuous_subtype_val).prodMk
          (IsTopologicalGroupoid.continuous_inverse.comp
            (continuous_fst.comp continuous_subtype_val))).subtype_mk
          (fun p : ↥Dom ↦ (hCδ_r p.1.2 p.2.2).trans p.2.1.symm)))
      hasCompactSupport' := by
        refine HasCompactSupport.of_support_subset_isCompact
          (hDom_closed.isClosedEmbedding_subtypeVal.isCompact_preimage (hCγ.prod hCδ))
          fun p hp ↦ ?_; rw [Function.mem_support] at hp
        have hr_eq : p.1.2.right = p.1.1.right := (hCδ_r p.1.2 p.2.2).trans p.2.1.symm
        let ζ := p.1.2.comp ⟨p.1.1.right, p.1.1.left, inv p.1.1.hom⟩ hr_eq
        have hζInv_supp : totalInvHomeomorph ζ ∈ tsupport Φ_inv := subset_tsupport _ (by
          simp only [Function.mem_support, Φ_inv, pullbackCcOfClosedEmbedding_apply]
          have hinv_inv : totalInvHomeomorph (totalInvHomeomorph ζ) = ζ :=
            totalInvHomeomorph.left_inv ζ
          rwa [hinv_inv])
        exact ⟨⟨⟨(totalInvHomeomorph ζ, p.1.2), ⟨hζInv_supp, p.2.2⟩, Quiver.Total.comp_left _ _ _⟩,
          mem_univ _, total_inv_comp_self_right p.1.1 p.1.2 hr_eq.symm⟩, p.2.2⟩ }
  obtain ⟨F_ext, hF_ext_eq, hF_ext_nn⟩ := exists_compactlySupported_extension hDom_closed F_dom
  let μKu : Measure (Quiver.Total G) := (ν₂.toContinuousFiberSystem.measure u).restrict Ku
  let μCδ : Measure (Quiver.Total G) := (ν₁.toContinuousFiberSystem.measure u).restrict Cδ
  have : IsFiniteMeasure μKu := ⟨by rw [Measure.restrict_apply_univ]; exact hKu.measure_lt_top⟩
  have : IsFiniteMeasure μCδ := ⟨by rw [Measure.restrict_apply_univ]; exact hCδ.measure_lt_top⟩
  have hF_ext_int : Integrable (fun p : Quiver.Total G × Quiver.Total G ↦ F_ext p) (μKu.prod μCδ) :=
    Integrable.of_bound F_ext.continuous.aestronglyMeasurable ‖F_ext.toBoundedContinuousFunction‖
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]; exact F_ext.toBoundedContinuousFunction.norm_coe_le_norm p)
  have h_inner_lo : ∀ γ ∈ Ku, m₁ ≤ ∫ δ, F_ext (γ, δ) ∂μCδ := fun γ hγKu ↦ by
    let ψ_Ru : C_c(↥Ru, ℝ) :=
      { toFun := fun δ ↦ Φ (δ.1.comp ⟨γ.right, γ.left, inv γ.hom⟩ (δ.2.trans hγKu.2.symm))
        continuous_toFun := Φ.continuous.comp (IsTopologicalGroupoid.continuous_comp.comp
          ((continuous_subtype_val.prodMk continuous_const).subtype_mk
            (fun δ : ↥Ru ↦ δ.2.trans hγKu.2.symm)))
        hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
          (hRu_closed.isClosedEmbedding_subtypeVal.isCompact_preimage hCδ) fun δ hδ ↦ by
            rw [Function.mem_support] at hδ
            let ζ := δ.1.comp ⟨γ.right, γ.left, inv γ.hom⟩ (δ.2.trans hγKu.2.symm)
            exact ⟨⟨(ζ, γ), ⟨subset_tsupport _ hδ, hγKu⟩, Quiver.Total.comp_right _ _ _⟩,
              mem_univ _, total_comp_inv_right δ.1 γ (δ.2.trans hγKu.2.symm)⟩ }
    obtain ⟨ψ_γ, hψ_γ_eq, _⟩ := exists_compactlySupported_extension hRu_closed ψ_Ru
    have h_on_Cδ :
        ∫ δ, F_ext (γ, δ) ∂μCδ = ∫ δ in Cδ, ψ_γ δ ∂(ν₁.toContinuousFiberSystem.measure u) :=
      setIntegral_congr_fun hCδ.measurableSet fun δ hδC ↦
        (hF_ext_eq ⟨(γ, δ), ⟨hγKu.2, hδC⟩⟩).trans (hψ_γ_eq ⟨δ, hCδ_r δ hδC⟩).symm
    have h_on_diff : ∫ δ in Ru \ Cδ, ψ_γ δ ∂(ν₁.toContinuousFiberSystem.measure u) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun δ ⟨hδRu, hδ_not_Cδ⟩ ↦ ?_
      rw [hψ_γ_eq ⟨δ, hδRu⟩]
      let ζ := δ.comp ⟨γ.right, γ.left, inv γ.hom⟩ (hδRu.trans hγKu.2.symm); change Φ ζ = 0
      refine image_eq_zero_of_notMem_tsupport fun hsupp ↦ hδ_not_Cδ ?_
      exact ⟨⟨(ζ, γ), ⟨hsupp, hγKu⟩, Quiver.Total.comp_right _ _ _⟩,
        mem_univ _, total_comp_inv_right δ γ (hδRu.trans hγKu.2.symm)⟩
    have h_on_Ru : ∫ δ in Ru, ψ_γ δ ∂(ν₁.toContinuousFiberSystem.measure u) =
          ∫ δ in Cδ, ψ_γ δ ∂(ν₁.toContinuousFiberSystem.measure u) := by
      have hint_ψ : Integrable ψ_γ (ν₁.toContinuousFiberSystem.measure u) :=
        ψ_γ.continuous.integrable_of_hasCompactSupport ψ_γ.hasCompactSupport
      rw [← union_sdiff_cancel (s := Cδ) (t := Ru) (fun δ hδ ↦ hCδ_r δ hδ),
        setIntegral_union (f := fun δ ↦ ψ_γ δ) disjoint_sdiff_self_right
          (hRu_closed.measurableSet.diff hCδ.measurableSet)
          hint_ψ.integrableOn hint_ψ.integrableOn, h_on_diff, add_zero]
    rw [h_on_Cδ, ← h_on_Ru, setIntegral_eq_integral_of_ae_compl_eq_zero
      ((ae_iff.mpr (ν₁.toContinuousFiberSystem.measure_compl_fiber_eq_zero
        IsTopologicalGroupoid.continuous_target u)).mono fun _ h hnot ↦ False.elim (hnot h)),
      ν₁.toContinuousFiberSystem.integral_measure u ψ_γ]
    have hγ_r : γ.right = u := hγKu.2
    have h_left : ν₁.functional u ψ_γ = ν₁.functional γ.left Φ := by
      rw [← hγ_r]
      exact (ν₁.left_invariant_inv γ Φ ψ_γ fun δ hδ ↦ hψ_γ_eq ⟨δ, hδ.symm.trans hγ_r⟩).symm
    rw [h_left]; exact hm₁_le γ.left (hKN hγKu.1)
  have h_inner_hi : ∀ δ ∈ Cδ, ∫ γ, F_ext (γ, δ) ∂μKu ≤
      (Quiver.Total.left ⁻¹' N_Φ).indicator (fun _ ↦ M₂) δ := fun δ hδC ↦ by
    have hδRu : δ ∈ Ru := hCδ_r δ hδC; let sliceR : C_c(Quiver.Total G, ℝ) :=
      { toFun := fun γ ↦ F_ext (γ, δ), continuous_toFun :=
          F_ext.continuous.comp (continuous_id.prodMk continuous_const)
        hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
          (F_ext.hasCompactSupport.isCompact.image continuous_fst) fun γ hγ ↦
            ⟨(γ, δ), subset_tsupport _ hγ, rfl⟩ }
    have h_eq_inv : ν₂.functional u sliceR = ν₂.functional δ.left Φ_inv := by
      have hδ_r : δ.right = u := hδRu; rw [← hδ_r]
      refine (ν₂.left_invariant_inv δ Φ_inv sliceR fun γ hγ ↦ ?_).symm
      change F_ext (γ, δ) = _; rw [hF_ext_eq ⟨(γ, δ), ⟨hγ.symm.trans hδ_r, hδC⟩⟩]
      change Φ (δ.comp ⟨γ.right, γ.left, inv γ.hom⟩
          ((hCδ_r δ hδC).trans (hγ.symm.trans hδ_r).symm)) =
        Φ_inv (γ.comp ⟨δ.right, δ.left, inv δ.hom⟩ hγ.symm)
      rw [pullbackCcOfClosedEmbedding_apply]
      congr 1; obtain ⟨x, u', g₁⟩ := γ; obtain ⟨y, u'', g₂⟩ := δ
      dsimp at hδRu hγ ⊢; subst hγ
      have hcomp1 : ({ left := x, right := u'', hom := g₁ } : Quiver.Total G).comp
          ⟨u'', y, inv g₂⟩ rfl = ⟨x, y, g₁ ≫ inv g₂⟩ := by simp [Quiver.Total.comp_def]
      have key : ∀ w : Quiver.Total G, w = ⟨x, y, g₁ ≫ inv g₂⟩ →
          ({ left := y, right := u'', hom := g₂ } : Quiver.Total G).comp
            ⟨u'', x, inv g₁⟩ rfl = totalInvHomeomorph w := by
        rintro _ rfl; simp [totalInvHomeomorph, Quiver.Total.comp_def]
      exact key _ hcomp1
    refine (setIntegral_le_integral (f := fun γ ↦ sliceR γ)
      (sliceR.continuous.integrable_of_hasCompactSupport sliceR.hasCompactSupport)
      (Eventually.of_forall fun γ ↦ hF_ext_nn (fun _ ↦ hΦ_nn _) (γ, δ))).trans ?_
    rw [ν₂.toContinuousFiberSystem.integral_measure u sliceR, h_eq_inv]
    by_cases hδ_NΦ : δ.left ∈ N_Φ
    · simp only [mem_preimage, hδ_NΦ, indicator_of_mem]; exact hM₂_ge δ.left
    · rw [ν₂.eq_zero_of_eq_zero_on_fiber δ.left Φ_inv fun ζ hζ ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ hδ_NΦ ⟨ζ, hm, hζ⟩]
      simp only [mem_preimage, hδ_NΦ, not_false_eq_true, indicator_of_notMem, le_refl]
  have h_double_lo : m₁ * (ν₂.toContinuousFiberSystem.measure u Ku).toReal ≤
      ∫ γ, ∫ δ, F_ext (γ, δ) ∂μCδ ∂μKu := by
    have hconst : m₁ * (ν₂.toContinuousFiberSystem.measure u Ku).toReal =
        ∫ _ : Quiver.Total G, m₁ ∂μKu := by
      rw [integral_const, smul_eq_mul, mul_comm]; congr 1; simp [μKu, Measure.real]
    rw [hconst]; exact integral_mono_ae (integrable_const m₁)
      (Integrable.integral_prod_left hF_ext_int)
      (ae_restrict_of_forall_mem hKu.measurableSet h_inner_lo)
  have h_double_hi : ∫ δ, ∫ γ, F_ext (γ, δ) ∂μKu ∂μCδ ≤ M₂ * (M₁ : ℝ) := by
    have hN_Φ_meas : MeasurableSet (Quiver.Total.left ⁻¹' N_Φ) :=
      (hN_Φ.isClosed.preimage IsTopologicalGroupoid.continuous_source).measurableSet
    have h1 : ∫ δ, ∫ γ, F_ext (γ, δ) ∂μKu ∂μCδ ≤
        ∫ δ, (Quiver.Total.left ⁻¹' N_Φ).indicator (fun _ ↦ M₂) δ ∂μCδ :=
      integral_mono_ae (Integrable.integral_prod_right hF_ext_int)
        ((integrable_const M₂).indicator hN_Φ_meas)
        (ae_restrict_of_forall_mem hCδ.measurableSet h_inner_hi)
    rw [integral_indicator_const_eq μCδ hN_Φ_meas M₂] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (le_max_left _ _))
    have hrest : μCδ (Quiver.Total.left ⁻¹' N_Φ) ≤
        ν₁.toContinuousFiberSystem.measure u (Quiver.Total.left ⁻¹' (N ∪ N_Φ)) :=
      (Measure.restrict_apply_le _ _).trans (measure_mono (preimage_mono subset_union_right))
    exact (ENNReal.toReal_mono ((hM₁ u (mem_union_left _ hu)).trans_lt ENNReal.coe_lt_top).ne
      hrest).trans (ENNReal.toReal_le_of_le_ofReal NNReal.zero_le_coe
        ((hM₁ u (mem_union_left _ hu)).trans_eq ENNReal.ofReal_coe_nnreal.symm))
  have h_real_le : (ν₂.toContinuousFiberSystem.measure u Ku).toReal ≤ (Bnd : ℝ) := by
    change _ ≤ (M₂ * (M₁ : ℝ)) / m₁
    rw [le_div_iff₀ hm₁_pos, mul_comm]
    exact h_double_lo.trans ((MeasureTheory.integral_integral_swap hF_ext_int).trans_le h_double_hi)
  exact (ENNReal.ofReal_toReal hKu.measure_lt_top.ne).symm.trans_le
    ((ENNReal.ofReal_le_ofReal h_real_le).trans_eq (ENNReal.ofReal_coe_nnreal (p := Bnd)))

section TwoGroupoidIntegrable

variable {H : Type*} [Category H] [IsGroupoid H] [TopologicalSpace H]
  [TopologicalSpace (Quiver.Total H)] [IsOpenGroupoid H]
  [SecondCountableTopology (Quiver.Total G)] [SecondCountableTopology (Quiver.Total H)]

omit [SecondCountableTopology (Quiver.Total G)] in
private theorem isIntegrable_haarSystem_of_iso (e : TopGroupoidIso G H) (μ : HaarSystem G)
    (hμ : μ.IsIntegrable) : (e.haarSystem μ).IsIntegrable := by
  let _ := borel (Quiver.Total G); have : BorelSpace (Quiver.Total G) := ⟨rfl⟩
  let _ := borel (Quiver.Total H); have : BorelSpace (Quiver.Total H) := ⟨rfl⟩
  rw [HaarSystem.isIntegrable_iff] at hμ ⊢; intro N hN; obtain ⟨U, hU_open, hNU, _, hU_comp⟩ :=
    exists_open_between_and_isCompact_closure hN isOpen_univ (subset_univ _)
  obtain ⟨M, hM⟩ := hμ (e.objHomeomorph.symm '' closure U)
    (hU_comp.image e.objHomeomorph.symm.continuous); refine ⟨M, fun v hv ↦ ?_⟩
  refine (e.haarSystem μ).toContinuousFiberSystem.measure_closed_le_of_exists_functional v
    (hN.isClosed.preimage IsTopologicalGroupoid.continuous_source) fun K hKN hK ↦ ?_
  let K' : Set (Quiver.Total G) := e.totalHomeomorph.symm '' K
  have hK' : IsCompact K' := hK.image e.totalHomeomorph.symm.continuous
  let W_G : Set (Quiver.Total G) := (e.objHomeomorph ∘ Quiver.Total.left) ⁻¹' U
  have hW_G_open : IsOpen W_G :=
    hU_open.preimage (e.objHomeomorph.continuous.comp IsTopologicalGroupoid.continuous_source)
  have hK'_sub : K' ⊆ W_G := by
    rintro _ ⟨b, hbK, rfl⟩; change e.objHomeomorph (e.totalHomeomorph.symm b).left ∈ U
    rw [e.objHomeomorph_left, e.totalHomeomorph.apply_symm_apply]; exact hNU (hKN hbK)
  obtain ⟨Φ, hΦ_one, hΦ_comp, hΦ_supp, hΦ_Icc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK' hW_G_open hK'_sub
  let Φc : C_c(Quiver.Total G, ℝ) := ⟨Φ, hasCompactSupport_def.mpr hΦ_comp⟩
  let Ψc := pullbackCcOfClosedEmbedding e.totalHomeomorph.symm.isClosedEmbedding Φc
  refine ⟨Ψc, fun b ↦ ?_, fun b hbK ↦ ?_, ?_⟩
  · rw [pullbackCcOfClosedEmbedding_apply]; exact (hΦ_Icc _).1
  · rw [pullbackCcOfClosedEmbedding_apply]; exact le_of_eq (hΦ_one ⟨b, hbK, rfl⟩).symm
  · have hpull_eq : e.pullbackTotalCc Ψc = Φc := by ext a; simp [Ψc]
    rw [e.haarSystem_functional, hpull_eq, ← μ.toContinuousFiberSystem.integral_measure]
    have hmeas : MeasurableSet (Quiver.Total.left ⁻¹' (e.objHomeomorph.symm '' closure U)) :=
      ((hU_comp.image e.objHomeomorph.symm.continuous).isClosed.preimage
        IsTopologicalGroupoid.continuous_source).measurableSet
    refine (integral_le_mul_of_le_indicator _ Φc hmeas zero_le_one
      (hM _ ⟨v, subset_closure (hNU hv), rfl⟩) fun a ↦ ?_).trans_eq (one_mul _)
    by_cases ha_supp : a ∈ tsupport Φ
    · have ha_mem : a ∈ Quiver.Total.left ⁻¹' (e.objHomeomorph.symm '' closure U) :=
        ⟨e.objHomeomorph a.left, subset_closure (hΦ_supp ha_supp),
          e.objHomeomorph.symm_apply_apply a.left⟩
      simp only [ha_mem, indicator_of_mem]; exact (hΦ_Icc a).2
    · change Φ a ≤ _
      rw [image_eq_zero_of_notMem_tsupport ha_supp]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) a

/-- Topological groupoid isomorphism preserves `HaarSystem.IsIntegrable`. -/
theorem TopGroupoidIso.isIntegrable_haarSystem_iff (e : TopGroupoidIso G H) (μ : HaarSystem G) :
    μ.IsIntegrable ↔ (e.haarSystem μ).IsIntegrable := ⟨isIntegrable_haarSystem_of_iso e μ, fun hH ↦
    (HaarSystem.isIntegrable_iff_of_isOpenGroupoid μ _).mpr
      (isIntegrable_haarSystem_of_iso e.symm (e.haarSystem μ) hH)⟩

end TwoGroupoidIntegrable

section BlowUpIntegrable

variable [SecondCountableTopology (Quiver.Total G)]
  {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]

/-- **Blow-up invariance of Haar system integrability**: for any continuous open surjection
`f : X → G` between second countable locally compact Hausdorff spaces, a left Haar system `μ` on
`G` is integrable if and only if its lift `μ.blowUp hf_cont α` on `BlowUp G f` is integrable. -/
theorem HaarSystem.isIntegrable_blowUp_iff {f : X → G} (hf_cont : Continuous f)
    (hf_open : IsOpenMap f) (hf_surj : Function.Surjective f) (μ : HaarSystem G)
    (α : ContinuousFiberSystem f) : have := BlowUp.isOpenGroupoid (G := G) hf_cont hf_open
    μ.IsIntegrable ↔ (μ.blowUp hf_cont α).IsIntegrable := by
  dsimp only
  have := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
  have := BlowUp.isOpenGroupoid (G := G) hf_cont hf_open
  let _ := borel X; have : BorelSpace X := ⟨rfl⟩
  let _ := borel (Quiver.Total G); have : BorelSpace (Quiver.Total G) := ⟨rfl⟩
  let _ := borel (Quiver.Total (BlowUp G f))
  have : BorelSpace (Quiver.Total (BlowUp G f)) := ⟨rfl⟩
  rw [HaarSystem.isIntegrable_iff, HaarSystem.isIntegrable_iff]; constructor
  · intro hμ K hK; rcases K.eq_empty_or_nonempty with rfl | _
    · exact ⟨0, fun _ hx ↦ False.elim hx⟩
    obtain ⟨U, hU_open, hNU, _, hU_comp⟩ :=
      exists_open_between_and_isCompact_closure (hK.image hf_cont) isOpen_univ (subset_univ _)
    let N' : Set G := closure U; obtain ⟨M₀, hM₀⟩ := hμ N' hU_comp
    obtain ⟨χ_map, hχ_one, hχ_comp, hχ_supp, hχ_Icc⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK (hU_open.preimage hf_cont)
        (fun x hxK ↦ hNU ⟨x, hxK, rfl⟩)
    let χ : C_c(X, ℝ) := ⟨χ_map, hasCompactSupport_def.mpr hχ_comp⟩
    let Cα : ℝ≥0 := ⟨max 0 (sSup ((fun u : G ↦ α.functional u χ) '' N')), le_max_left _ _⟩
    refine ⟨M₀ * Cα, fun y hyK ↦ ?_⟩; have hfyN' : f y ∈ N' := subset_closure (hNU ⟨y, hyK, rfl⟩)
    refine (μ.blowUp hf_cont α).toContinuousFiberSystem.measure_closed_le_of_exists_functional y
      (hK.isClosed.preimage InducedCategory.continuous_source) fun C_arr hCK hC_arr ↦ ?_
    obtain ⟨Φ₀, hΦ₀_nn, hΦ₀_one, hΦ₀_le⟩ := exists_cc_one_on_isCompact hC_arr
    let Φ : C_c(Quiver.Total (BlowUp G f), ℝ) :=
      { toFun := fun a ↦ Φ₀ a * χ a.left, continuous_toFun :=
          Φ₀.continuous.mul (χ.continuous.comp InducedCategory.continuous_source)
        hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact Φ₀.hasCompactSupport
          fun a ha ↦ by
            rw [Function.mem_support, mul_ne_zero_iff] at ha
            exact subset_tsupport _ ha.1 }
    let Ψ₀ := blowUpTargetExt (G := G) hf_cont Φ
    let Ψ : C_c((X × Quiver.Total G) × X, ℝ) :=
      { toFun := fun p ↦ min (Ψ₀ p) (χ p.2), continuous_toFun :=
          Ψ₀.continuous.min (χ.continuous.comp continuous_snd)
        hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact Ψ₀.hasCompactSupport
          fun p hp ↦ subset_tsupport _ fun h0 ↦ hp (by
            change min (Ψ₀ p) (χ p.2) = 0; rw [h0]; exact min_eq_left (hχ_Icc p.2).1) }
    have hΨ_ext : ∀ a : Quiver.Total (BlowUp G f),
        Ψ (((a.right : X), ⟨f a.left, f a.right, a.hom.hom⟩), (a.left : X)) = Φ a := fun a ↦ by
      have hle : Φ a ≤ χ a.left :=
        (mul_le_mul_of_nonneg_right (hΦ₀_le a) (hχ_Icc _).1).trans_eq (one_mul _)
      change min (Ψ₀ (((a.right : X), ⟨f a.left, f a.right, a.hom.hom⟩), (a.left : X)))
        (χ a.left) = Φ a
      rw [← blowUpEmbedTarget_apply (G := G) f a, blowUpTargetExt_eq hf_cont Φ a]
      exact min_eq_left hle
    refine ⟨Φ, fun a ↦ mul_nonneg (hΦ₀_nn a) (hχ_Icc a.left).1, fun a haC ↦ by
      have h1 : Φ₀ a = 1 := hΦ₀_one a haC; have h2 : χ a.left = 1 := hχ_one (hCK haC)
      dsimp [Φ]; rw [h1, h2, mul_one], ?_⟩
    rw [μ.blowUp_functional_apply hf_cont α y Φ Ψ hΨ_ext,
      ← μ.toContinuousFiberSystem.integral_measure (f y)]
    have hmeasN' : MeasurableSet (Quiver.Total.left ⁻¹' N') :=
      (hU_comp.isClosed.preimage IsTopologicalGroupoid.continuous_source).measurableSet
    refine (integral_le_mul_of_le_indicator _
      (fiberSlice (α.sliceIntegral blowUpGSource continuous_blowUpGSource Ψ) y)
      hmeasN' Cα.2 (hM₀ _ hfyN') fun γ ↦ ?_).trans_eq (mul_comm _ _)
    simp only [fiberSlice_apply, ContinuousFiberSystem.sliceIntegral_apply, blowUpGSource_apply]
    by_cases hγN' : γ.left ∈ N'
    · simp only [mem_preimage, hγN', indicator_of_mem]
      exact (OrderHomClass.mono (α.functional γ.left) (CompactlySupportedContinuousMap.le_def.mpr
        fun _ ↦ min_le_right _ _)).trans ((le_csSup (hU_comp.image_of_continuousOn
          (α.continuous_apply χ).continuousOn).bddAbove ⟨γ.left, hγN', rfl⟩).trans
            (le_max_right _ _))
    · simp only [mem_preimage, hγN', not_false_eq_true, indicator_of_notMem]
      rw [α.eq_zero_of_eq_zero_on_fiber γ.left _ fun x hx ↦ by
        have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
          hγN' (subset_closure (hx ▸ hχ_supp hm)); change min (Ψ₀ ((y, γ), x)) (χ x) = 0; rw [hχ0]
        exact min_eq_right (blowUpTargetExt_nonneg hf_cont
          (fun a ↦ mul_nonneg (hΦ₀_nn _) (hχ_Icc _).1) ((y, γ), x))]
  · intro hμX N hN; rcases N.eq_empty_or_nonempty with rfl | hN_ne
    · exact ⟨0, fun _ hx ↦ False.elim hx⟩
    choose C hC_comp hC_nhds using fun x : X ↦ exists_compact_mem_nhds x
    obtain ⟨s, hs⟩ := hN.elim_finite_subcover (fun x : X ↦ f '' interior (C x))
      (fun _ ↦ hf_open _ isOpen_interior) fun u _ ↦ by
        obtain ⟨x, rfl⟩ := hf_surj u
        exact mem_iUnion.mpr ⟨x, x, mem_of_mem_nhds (interior_mem_nhds.mpr (hC_nhds x)), rfl⟩
    let K : Set X := ⋃ x ∈ s, C x
    have hK : IsCompact K := s.finite_toSet.isCompact_biUnion fun x _ ↦ hC_comp x
    have hN_cov : N ⊆ f '' K := fun u hu ↦ by
      obtain ⟨x, hxs, w, hw_int, rfl⟩ := mem_iUnion₂.mp (hs hu)
      exact ⟨w, mem_biUnion hxs (interior_subset hw_int), rfl⟩
    obtain ⟨χ, hχ_nn, hχ_one, hχ_le⟩ := exists_cc_one_on_isCompact hK
    obtain ⟨mα, hmα_pos, hmα_le⟩ := α.exists_pos_inf_on_isCompact hN hN_ne χ fun v hv ↦ by
      obtain ⟨x, hxK, hfx⟩ := hN_cov hv
      exact α.pos_of_pos_on_fiber v χ hχ_nn ⟨x, hfx, by rw [hχ_one x hxK]; exact zero_lt_one⟩
    let Kχ : Set X := K ∪ tsupport χ; have hKχ : IsCompact Kχ := hK.union χ.hasCompactSupport
    obtain ⟨MK, hMK⟩ := hμX Kχ hKχ
    let BndG : ℝ≥0 := ⟨(MK : ℝ) / mα, by positivity⟩
    refine ⟨BndG, fun u hu ↦ ?_⟩
    obtain ⟨y, hyK, hfy⟩ := hN_cov hu
    refine μ.toContinuousFiberSystem.measure_closed_le_of_isCompact u
      (hN.isClosed.preimage IsTopologicalGroupoid.continuous_source) fun CG hCGN hCG ↦ ?_
    obtain ⟨φ, hφ_nn, hφ_one, hφ_le⟩ := exists_cc_one_on_isCompact hCG
    obtain ⟨χy, _, hχy_one, hχy_le⟩ := exists_cc_one_on_isCompact (isCompact_singleton (x := y))
    let Ψ : C_c((X × Quiver.Total G) × X, ℝ) :=
      { toFun := fun p ↦ χy p.1.1 * (φ p.1.2 * χ p.2)
        continuous_toFun := (χy.continuous.comp (continuous_fst.comp continuous_fst)).mul
            ((φ.continuous.comp (continuous_snd.comp continuous_fst)).mul
              (χ.continuous.comp continuous_snd))
        hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
          ((χy.hasCompactSupport.prod φ.hasCompactSupport).prod χ.hasCompactSupport) fun p hp ↦ by
            rw [Function.mem_support, mul_ne_zero_iff, mul_ne_zero_iff] at hp
            exact ⟨⟨subset_tsupport _ hp.1, subset_tsupport _ hp.2.1⟩, subset_tsupport _ hp.2.2⟩ }
    let Φ_sub := pullbackCcOfClosedEmbedding
      (isClosedEmbedding_blowUpEmbedTarget (G := G) hf_cont) Ψ
    have hmeasKχ :
        MeasurableSet ((Quiver.Total.left : Quiver.Total (BlowUp G f) → BlowUp G f) ⁻¹' Kχ) :=
      (hKχ.isClosed.preimage InducedCategory.continuous_source).measurableSet
    have h_blow_le : (μ.blowUp hf_cont α).functional y Φ_sub ≤ MK := by
      rw [← (μ.blowUp hf_cont α).toContinuousFiberSystem.integral_measure y]
      refine (integral_le_mul_of_le_indicator _ Φ_sub hmeasKχ zero_le_one
        (hMK y (mem_union_left _ hyK)) fun a ↦ ?_).trans_eq (one_mul _)
      by_cases haKχ : a.left ∈ Kχ
      · simp only [mem_preimage, haKχ, indicator_of_mem, Φ_sub,
          pullbackCcOfClosedEmbedding_apply, blowUpEmbedTarget_apply]
        change χy a.right * (φ ⟨f a.left, f a.right, a.hom.hom⟩ * χ a.left) ≤ 1
        exact (mul_le_mul (hχy_le _) (mul_le_mul (hφ_le _) (hχ_le _) (hχ_nn _) zero_le_one)
          (mul_nonneg (hφ_nn _) (hχ_nn _)) zero_le_one).trans_eq (by ring)
      · simp only [mem_preimage, haKχ, not_false_eq_true, indicator_of_notMem, Φ_sub,
          pullbackCcOfClosedEmbedding_apply, blowUpEmbedTarget_apply]
        have hχ0 : χ a.left = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ haKχ (mem_union_right _ hm)
        change χy a.right * (φ ⟨f a.left, f a.right, a.hom.hom⟩ * χ a.left) ≤ 0
        rw [hχ0, mul_zero, mul_zero]
    have h_blow_eq : (μ.blowUp hf_cont α).functional y Φ_sub =
        ∫ γ, φ γ * α.functional γ.left χ ∂(μ.toContinuousFiberSystem.measure u) := by
      rw [μ.blowUp_functional_apply hf_cont α y Φ_sub Ψ
        (fun a ↦ by simp [Φ_sub]), ← hfy,
        ← μ.toContinuousFiberSystem.integral_measure (f y)]
      congr 1; ext γ
      simp only [fiberSlice_apply, ContinuousFiberSystem.sliceIntegral_apply, blowUpGSource_apply]
      have hslice_eq : fiberSlice Ψ (y, γ) = φ γ • χ := by
        ext x; change χy y * (φ γ * χ x) = φ γ * χ x; rw [hχy_one y rfl, one_mul]
      rw [hslice_eq, map_smul, smul_eq_mul]
    have h_lo_G : mα * (μ.toContinuousFiberSystem.measure u CG).toReal ≤
        ∫ γ, φ γ * α.functional γ.left χ ∂(μ.toContinuousFiberSystem.measure u) := by
      have h_ind_le : ∀ γ : Quiver.Total G,
          CG.indicator (fun _ ↦ mα) γ ≤ φ γ * α.functional γ.left χ := fun γ ↦ by
        by_cases hγCG : γ ∈ CG
        · simp only [hγCG, indicator_of_mem, hφ_one γ hγCG, one_mul]
          exact hmα_le γ.left (hCGN hγCG)
        · simp only [hγCG, not_false_eq_true, indicator_of_notMem]
          exact mul_nonneg (hφ_nn γ) ((α.functional γ.left).map_nonneg hχ_nn)
      have h_rhs_int : Integrable (fun γ : Quiver.Total G ↦ φ γ * α.functional γ.left χ)
          (μ.toContinuousFiberSystem.measure u) :=
        (φ.continuous.mul ((α.continuous_apply χ).comp
          IsTopologicalGroupoid.continuous_source)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun γ hγ ↦ by
            change φ γ * α.functional γ.left χ ≠ 0 at hγ
            rw [mul_ne_zero_iff] at hγ; exact subset_tsupport _ hγ.1)
      rw [← integral_indicator_const_eq _ hCG.measurableSet mα]; exact integral_mono
        ((integrableOn_const (hs := hCG.measure_lt_top.ne)).integrable_indicator hCG.measurableSet)
        h_rhs_int h_ind_le
    have h_real_le : (μ.toContinuousFiberSystem.measure u CG).toReal ≤ (BndG : ℝ) := by
      change _ ≤ (MK : ℝ) / mα
      rw [le_div_iff₀ hmα_pos, mul_comm]; exact h_lo_G.trans (h_blow_eq.symm.trans_le h_blow_le)
    exact (ENNReal.ofReal_toReal hCG.measure_lt_top.ne).symm.trans_le
      ((ENNReal.ofReal_le_ofReal h_real_le).trans_eq (ENNReal.ofReal_coe_nnreal (p := BndG)))

/-- **Blow-up invariance of `HasIntegrableHaarSystem`**: for a continuous open surjection
`f : X → G` between second countable locally compact Hausdorff spaces, `G` admits an integrable
Haar system if and only if `BlowUp G f` admits an integrable Haar system. -/
theorem hasIntegrableHaarSystem_iff_blowUp {f : X → G} (hf_cont : Continuous f)
    (hf_open : IsOpenMap f) (hf_surj : Function.Surjective f) :
    have := BlowUp.isOpenGroupoid (G := G) hf_cont hf_open
    HasIntegrableHaarSystem G ↔ HasIntegrableHaarSystem (BlowUp G f) := by
  have := secondCountableTopology_obj_of_total G
  have := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
  have := BlowUp.isOpenGroupoid (G := G) hf_cont hf_open
  obtain ⟨α⟩ := exists_continuousFiberSystem hf_cont hf_open hf_surj; constructor
  · rintro ⟨μ, hμ⟩
    exact ⟨μ.blowUp hf_cont α, (μ.isIntegrable_blowUp_iff hf_cont hf_open hf_surj α).mp hμ⟩
  · rintro ⟨μX, hμX⟩
    have hBX : HasHaarSystem (BlowUp G f) := (hasHaarSystem_iff _).mpr ⟨μX⟩
    obtain ⟨μ⟩ :=
      (hasHaarSystem_iff _).mp ((hasHaarSystem_iff_blowUp hf_cont hf_open hf_surj).mpr hBX)
    have h_blow : (μ.blowUp hf_cont α).IsIntegrable :=
      (HaarSystem.isIntegrable_iff_of_isOpenGroupoid (μ.blowUp hf_cont α) μX).mpr hμX
    exact ⟨μ, (μ.isIntegrable_blowUp_iff hf_cont hf_open hf_surj α).mpr h_blow⟩

end BlowUpIntegrable

/-- **Equivalence invariance of `HasIntegrableHaarSystem` (`\label{prop-bounded-trace}`,
`main.tex:1355`)**: if `G` and `H` are equivalent second countable locally compact Hausdorff
groupoids with open range and source maps, then `G` admits an integrable Haar system if and only if
`H` admits an integrable Haar system. -/
theorem hasIntegrableHaarSystem_iff_of_equivalence {H : Type*} [Category H] [IsGroupoid H]
    [TopologicalSpace H] [TopologicalSpace (Quiver.Total H)] [IsOpenGroupoid H]
    [SecondCountableTopology (Quiver.Total G)] [SecondCountableTopology (Quiver.Total H)]
    (heq : EquivalentGroupoids G H) :
    HasIntegrableHaarSystem G ↔ HasIntegrableHaarSystem H := by
  obtain ⟨Z, tZ, ⟨E⟩⟩ := heq
  have := E.locallyCompactSpace; have := E.t2Space; have := E.secondCountableTopology
  have := InducedCategory.isTopologicalGroupoid_of_continuous E.left.continuous_anchor
  have := InducedCategory.isTopologicalGroupoid_of_continuous E.right.continuous_anchor
  have := BlowUp.isOpenGroupoid (G := G) E.left.continuous_anchor E.isOpenMap_left_anchor
  have := BlowUp.isOpenGroupoid (G := H) E.right.continuous_anchor E.isOpenMap_right_anchor
  obtain ⟨φ⟩ := E.exists_blowUpIso
  refine ⟨fun hintG ↦ ?_, fun hintH ↦ ?_⟩
  · obtain ⟨μ_GZ, hμ_GZ⟩ := (hasIntegrableHaarSystem_iff_blowUp E.left.continuous_anchor
      E.isOpenMap_left_anchor E.surjective_left_anchor).mp hintG
    exact (hasIntegrableHaarSystem_iff_blowUp E.right.continuous_anchor
      E.isOpenMap_right_anchor E.surjective_right_anchor).mpr
      ⟨φ.haarSystem μ_GZ, (φ.isIntegrable_haarSystem_iff μ_GZ).mp hμ_GZ⟩
  · obtain ⟨μ_HZ, hμ_HZ⟩ := (hasIntegrableHaarSystem_iff_blowUp E.right.continuous_anchor
      E.isOpenMap_right_anchor E.surjective_right_anchor).mp hintH
    exact (hasIntegrableHaarSystem_iff_blowUp E.left.continuous_anchor
      E.isOpenMap_left_anchor E.surjective_left_anchor).mpr
      ⟨φ.symm.haarSystem μ_HZ, (φ.symm.isIntegrable_haarSystem_iff μ_HZ).mp hμ_HZ⟩

/-- **Equivalence transfer of integrability for principal groupoids (`\label{prop-bounded-trace}`,
`main.tex:1355`)**: if `G` is a second countable principal locally compact Hausdorff groupoid with
open range and source maps admitting an integrable Haar system, and `H` is a second countable
locally compact Hausdorff groupoid with open range and source maps equivalent to `G`, then `H` is
principal, admits a Haar system, admits an integrable Haar system, and every Haar system on `H` is
integrable. -/
theorem integrable_of_equivalence {H : Type*} [Category H] [IsGroupoid H] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total H)] [IsOpenGroupoid H]
    [SecondCountableTopology (Quiver.Total G)] [SecondCountableTopology (Quiver.Total H)]
    (hprinG : IsPrincipalGroupoid G) (heq : EquivalentGroupoids G H)
    (hintG : HasIntegrableHaarSystem G) :
    IsPrincipalGroupoid H ∧ HasHaarSystem H ∧ HasIntegrableHaarSystem H ∧
      ∀ μH : HaarSystem H, μH.IsIntegrable := by
  have hprinH : IsPrincipalGroupoid H := (isPrincipalGroupoid_iff_of_equivalence heq).mp hprinG
  have hintH : HasIntegrableHaarSystem H :=
    (hasIntegrableHaarSystem_iff_of_equivalence heq).mp hintG
  obtain ⟨μH₀, hμH₀⟩ := hintH
  exact ⟨hprinH, (hasHaarSystem_iff H).mpr ⟨μH₀⟩, ⟨μH₀, hμH₀⟩,
    fun μH ↦ (HaarSystem.isIntegrable_iff_of_isOpenGroupoid μH₀ μH).mp hμH₀⟩

end Integrable

/-! ### 3. Non-Vacuity Witness on `ActionCategory Circle Circle` -/

section NonVacuityWitness

private def circleActionLabel (a : Quiver.Total (ActionCategory Circle Circle)) : Circle :=
  a.hom.hom

private noncomputable def circleSliceMap (u : ActionCategory Circle Circle) (g : Circle) :
    Quiver.Total (ActionCategory Circle Circle) :=
  (TauCeti.ActionGroupoid.arrowHomeomorph Circle Circle).symm
    (g, g⁻¹ * TauCeti.ActionGroupoid.objectHomeomorph Circle Circle u)

private lemma continuous_circleSliceMap :
    Continuous (fun p : ActionCategory Circle Circle × Circle ↦ circleSliceMap p.1 p.2) :=
  (TauCeti.ActionGroupoid.arrowHomeomorph Circle Circle).symm.continuous.comp
    (continuous_snd.prodMk
      (continuous_snd.inv.mul
        ((TauCeti.ActionGroupoid.objectHomeomorph Circle Circle).continuous.comp continuous_fst)))

private lemma circleSliceMap_fst_snd (u : ActionCategory Circle Circle) (g : Circle) :
    circleActionLabel (circleSliceMap u g) = g ∧
      (circleSliceMap u g).left.back =
        g⁻¹ * TauCeti.ActionGroupoid.objectHomeomorph Circle Circle u := by
  have happ := TauCeti.ActionGroupoid.arrowHomeomorph_apply Circle Circle (circleSliceMap u g)
  have hsymm : TauCeti.ActionGroupoid.arrowHomeomorph Circle Circle (circleSliceMap u g) =
      (g, g⁻¹ * TauCeti.ActionGroupoid.objectHomeomorph Circle Circle u) :=
    (TauCeti.ActionGroupoid.arrowHomeomorph Circle Circle).apply_symm_apply _
  have heq := happ.symm.trans hsymm
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

private lemma circleSliceMap_right (u : ActionCategory Circle Circle) (g : Circle) :
    (circleSliceMap u g).right = u := by
  obtain ⟨hfst, hsnd⟩ := circleSliceMap_fst_snd u g
  apply (TauCeti.ActionGroupoid.objectHomeomorph Circle Circle).injective
  simp only [TauCeti.ActionGroupoid.objectHomeomorph_apply]
  have hsm : circleActionLabel (circleSliceMap u g) • (circleSliceMap u g).left.back =
      (circleSliceMap u g).right.back := (circleSliceMap u g).hom.map_val
  rw [smul_eq_mul] at hsm
  rw [← hsm, hfst, hsnd, mul_inv_cancel_left, TauCeti.ActionGroupoid.objectHomeomorph_apply]

private lemma circleSliceMap_eq_of_right {u : ActionCategory Circle Circle}
    {b : Quiver.Total (ActionCategory Circle Circle)} (hb : b.right = u) :
    circleSliceMap u (circleActionLabel b) = b := by
  apply (TauCeti.ActionGroupoid.arrowHomeomorph Circle Circle).injective
  dsimp only [circleSliceMap]
  rw [Homeomorph.apply_symm_apply, TauCeti.ActionGroupoid.arrowHomeomorph_apply]
  refine Prod.ext rfl ?_
  have h1 : circleActionLabel b * b.left.back =
      TauCeti.ActionGroupoid.objectHomeomorph Circle Circle u := by
    have hsm : circleActionLabel b • b.left.back = b.right.back := b.hom.map_val
    rw [smul_eq_mul, ← TauCeti.ActionGroupoid.objectHomeomorph_apply Circle Circle b.right,
      hb] at hsm
    exact hsm
  exact (eq_inv_mul_of_mul_eq h1).symm

private lemma circleSliceMap_comp (a : Quiver.Total (ActionCategory Circle Circle)) (g : Circle) :
    (circleSliceMap a.left g).comp a (circleSliceMap_right a.left g) =
      circleSliceMap a.right (circleActionLabel a * g) := by
  apply (TauCeti.ActionGroupoid.arrowHomeomorph Circle Circle).injective
  have happ_rhs : TauCeti.ActionGroupoid.arrowHomeomorph Circle Circle
      (circleSliceMap a.right (circleActionLabel a * g)) =
      (circleActionLabel a * g, (circleActionLabel a * g)⁻¹ *
        TauCeti.ActionGroupoid.objectHomeomorph Circle Circle a.right) :=
    (TauCeti.ActionGroupoid.arrowHomeomorph Circle Circle).apply_symm_apply _
  rw [TauCeti.ActionGroupoid.arrowHomeomorph_apply, happ_rhs]
  have hcomp_eq : ∀ (x y : Quiver.Total (ActionCategory Circle Circle)) (hxy : x.right = y.left),
      circleActionLabel (x.comp y hxy) = circleActionLabel y * circleActionLabel x ∧
      (x.comp y hxy).left = x.left := by
    rintro ⟨u₁, v₁, φ₁⟩ ⟨v₂, w₂, φ₂⟩ hxy
    dsimp only at hxy; subst hxy
    rw [Quiver.Total.comp_def]
    simp only [eqToHom_refl, Category.id_comp, circleActionLabel, ActionCategory.comp_hom,
      and_self]
  obtain ⟨hlbl, hleft⟩ := hcomp_eq (circleSliceMap a.left g) a (circleSliceMap_right a.left g)
  obtain ⟨hfst, hsnd⟩ := circleSliceMap_fst_snd a.left g
  refine Prod.ext (hlbl.trans (by rw [hfst])) ?_
  change ((circleSliceMap a.left g).comp a (circleSliceMap_right a.left g)).left.back = _
  rw [hleft, hsnd]
  have hsm : circleActionLabel a *
      TauCeti.ActionGroupoid.objectHomeomorph Circle Circle a.left =
      TauCeti.ActionGroupoid.objectHomeomorph Circle Circle a.right := by
    have hmv : circleActionLabel a • a.left.back = a.right.back := a.hom.map_val
    rwa [smul_eq_mul, ← TauCeti.ActionGroupoid.objectHomeomorph_apply Circle Circle a.left,
      ← TauCeti.ActionGroupoid.objectHomeomorph_apply Circle Circle a.right] at hmv
  rw [mul_inv_rev, mul_assoc, eq_inv_mul_of_mul_eq hsm]

/-- Concrete non-degenerate `IsOpenGroupoid`: `Circle` acting on itself by multiplication. -/
theorem circleAction_isOpenGroupoid : IsOpenGroupoid (ActionCategory Circle Circle) :=
  actionGroupoid_isOpenGroupoid Circle Circle

/-- `ActionCategory Circle Circle` is a proper groupoid. -/
theorem circleAction_isProperGroupoid : IsProperGroupoid (ActionCategory Circle Circle) := by
  have : CompactSpace (Quiver.Total (ActionCategory Circle Circle)) :=
    (TauCeti.ActionGroupoid.arrowHomeomorph Circle Circle).symm.compactSpace
  exact (TauCeti.IsTopologicalGroupoid.continuous_source.prodMk
    TauCeti.IsTopologicalGroupoid.continuous_target).isProperMap

/-- `ActionCategory Circle Circle` is a Cartan groupoid. -/
theorem circleAction_isCartanGroupoid : IsCartanGroupoid (ActionCategory Circle Circle) :=
  have := circleAction_isOpenGroupoid
  have : LocallyCompactSpace (ActionCategory Circle Circle) :=
    IsOpenGroupoid.locallyCompactSpace_obj
  circleAction_isProperGroupoid.isCartanGroupoid

/-- `ActionCategory Circle Circle` is a principal groupoid. -/
theorem circleAction_isPrincipalGroupoid : IsPrincipalGroupoid (ActionCategory Circle Circle) :=
  fun u f ↦ by
    apply Functor.Elements.Hom.ext
    let g : Circle := f.hom
    have hsm : g • u.back = u.back := f.map_val
    rw [smul_eq_mul] at hsm
    change g = 1
    calc g = (g * u.back) * u.back⁻¹ := (mul_inv_cancel_right g u.back).symm
      _ = u.back * u.back⁻¹ := by rw [hsm]
      _ = 1 := mul_inv_cancel u.back

/-- Explicit left Haar system on `ActionCategory Circle Circle` from Haar measure on `Circle`. -/
noncomputable def circleActionHaarSystem : HaarSystem (ActionCategory Circle Circle) :=
  let : MeasurableSpace Circle := borel Circle
  have : BorelSpace Circle := ⟨rfl⟩
  have := circleAction_isOpenGroupoid
  { functional := fun u ↦ PositiveLinearMap.mk₀
      { toFun := fun φ ↦ ∫ g : Circle, φ (circleSliceMap u g) ∂MeasureTheory.Measure.haar
        map_add' := fun φ₁ φ₂ ↦ by
          have hi : ∀ ψ : C_c(Quiver.Total (ActionCategory Circle Circle), ℝ),
              Integrable (fun g : Circle ↦ ψ (circleSliceMap u g)) MeasureTheory.Measure.haar :=
            fun ψ ↦ (ψ.continuous.comp (continuous_circleSliceMap.comp
              ((continuous_const (y := u)).prodMk
                continuous_id))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          simpa [Pi.add_apply] using integral_add (hi φ₁) (hi φ₂)
        map_smul' := fun c φ ↦ by
          simpa [Pi.smul_apply, smul_eq_mul] using
            integral_const_mul c (fun g : Circle ↦ φ (circleSliceMap u g)) }
      (fun φ hφ ↦ integral_nonneg fun g ↦ hφ (circleSliceMap u g))
    continuous_apply := fun φ ↦ by
      have : CompactSpace (Quiver.Total (ActionCategory Circle Circle)) :=
        (TauCeti.ActionGroupoid.arrowHomeomorph Circle Circle).symm.compactSpace
      have : IsFiniteMeasure (MeasureTheory.Measure.haar : Measure Circle) :=
        ⟨isCompact_univ.measure_lt_top⟩
      obtain ⟨C, hC⟩ := (isCompact_univ.image φ.continuous.norm).bddAbove
      exact continuous_of_dominated (bound := fun _ ↦ C)
        (fun u ↦ (φ.continuous.comp (continuous_circleSliceMap.comp
          ((continuous_const (y := u)).prodMk continuous_id))).aestronglyMeasurable)
        (fun u ↦ Filter.Eventually.of_forall fun g ↦
          hC ⟨circleSliceMap u g, Set.mem_univ _, rfl⟩)
        (integrable_const C)
        (Filter.Eventually.of_forall fun g ↦
          φ.continuous.comp (continuous_circleSliceMap.comp
            (continuous_id.prodMk (continuous_const (y := g)))))
    eq_zero_of_eq_zero_on_fiber := fun u φ hφ ↦ by
      change ∫ g : Circle, φ (circleSliceMap u g) ∂MeasureTheory.Measure.haar = 0
      simp_rw [fun g ↦ hφ (circleSliceMap u g) (circleSliceMap_right u g)]
      exact integral_zero Circle ℝ
    pos_of_pos_on_fiber := fun u φ hφ ⟨b₀, hb₀u, hb₀_pos⟩ ↦ by
      have hf_cont : Continuous (fun g : Circle ↦ φ (circleSliceMap u g)) :=
        φ.continuous.comp (continuous_circleSliceMap.comp
          ((continuous_const (y := u)).prodMk continuous_id))
      refine hf_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero
        (HasCompactSupport.of_compactSpace _) (fun g ↦ hφ (circleSliceMap u g))
        (x := circleActionLabel b₀) ?_
      rw [circleSliceMap_eq_of_right hb₀u]
      exact hb₀_pos.ne'
    left_invariant := fun a φ ψ hψ ↦ by
      have heq : (fun g : Circle ↦ ψ (circleSliceMap a.left g)) =
          fun g : Circle ↦ φ (circleSliceMap a.right (circleActionLabel a * g)) := by
        funext g
        rw [hψ (circleSliceMap a.left g) (circleSliceMap_right a.left g).symm,
          circleSliceMap_comp]
      change ∫ g : Circle, φ (circleSliceMap a.right g) ∂MeasureTheory.Measure.haar =
        ∫ g : Circle, ψ (circleSliceMap a.left g) ∂MeasureTheory.Measure.haar
      rw [heq]
      exact (MeasureTheory.integral_mul_left_eq_self
        (fun g : Circle ↦ φ (circleSliceMap a.right g)) (circleActionLabel a)).symm }

private lemma circleActionHaarSystem_apply (u : ActionCategory Circle Circle)
    (φ : C_c(Quiver.Total (ActionCategory Circle Circle), ℝ)) :
    circleActionHaarSystem.functional u φ =
      let : MeasurableSpace Circle := borel Circle
      have : BorelSpace Circle := ⟨rfl⟩
      ∫ g : Circle, φ (circleSliceMap u g) ∂MeasureTheory.Measure.haar :=
  rfl

private noncomputable def circleActionHaarMeasureBound : ℝ≥0 :=
  let : MeasurableSpace Circle := borel Circle
  have : BorelSpace Circle := ⟨rfl⟩
  ⟨max 0 (∫ _ : Circle, (1 : ℝ) ∂MeasureTheory.Measure.haar), le_max_left _ _⟩

/-- `ActionCategory Circle Circle` admits an integrable left Haar system, and its blow-up
along `Prod.fst : Circle × Circle → Circle` inherits integrability via
`integrable_of_equivalence`. -/
theorem circleAction_hasIntegrableHaarSystem_and_blowUp_witness :
    let _ := circleAction_isOpenGroupoid
    let f : Circle × Circle → ActionCategory Circle Circle :=
      (TauCeti.ActionGroupoid.objectHomeomorph Circle Circle).symm ∘ Prod.fst
    have hf_cont : Continuous f :=
      (TauCeti.ActionGroupoid.objectHomeomorph Circle Circle).symm.continuous.comp continuous_fst
    have hf_open : IsOpenMap f :=
      (TauCeti.ActionGroupoid.objectHomeomorph Circle Circle).symm.isOpenMap.comp isOpenMap_fst
    let _ := BlowUp.isOpenGroupoid (G := ActionCategory Circle Circle) hf_cont hf_open
    HasIntegrableHaarSystem (ActionCategory Circle Circle) ∧
      (IsPrincipalGroupoid (BlowUp (ActionCategory Circle Circle) f) ∧
        HasIntegrableHaarSystem (BlowUp (ActionCategory Circle Circle) f)) := by
  have := circleAction_isOpenGroupoid
  let G := ActionCategory Circle Circle
  let f : Circle × Circle → G :=
    (TauCeti.ActionGroupoid.objectHomeomorph Circle Circle).symm ∘ Prod.fst
  have hf_cont : Continuous f :=
    (TauCeti.ActionGroupoid.objectHomeomorph Circle Circle).symm.continuous.comp continuous_fst
  have hf_open : IsOpenMap f :=
    (TauCeti.ActionGroupoid.objectHomeomorph Circle Circle).symm.isOpenMap.comp isOpenMap_fst
  have hf_surj : Function.Surjective f :=
    (TauCeti.ActionGroupoid.objectHomeomorph Circle Circle).symm.surjective.comp Prod.fst_surjective
  have := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
  have := BlowUp.isOpenGroupoid (G := G) hf_cont hf_open
  have hintG : HasIntegrableHaarSystem G := by
    let : MeasurableSpace Circle := borel Circle
    have : BorelSpace Circle := ⟨rfl⟩
    let := borel (Quiver.Total G)
    have : BorelSpace (Quiver.Total G) := ⟨rfl⟩
    have : CompactSpace (Quiver.Total G) :=
      (TauCeti.ActionGroupoid.arrowHomeomorph Circle Circle).symm.compactSpace
    obtain ⟨Φ, hΦ_nn, hΦ_one, _⟩ := exists_cc_one_on_isCompact (X := Quiver.Total G) isCompact_univ
    refine ⟨circleActionHaarSystem, ?_⟩
    rw [HaarSystem.isIntegrable_iff]
    intro N _
    refine ⟨circleActionHaarMeasureBound, fun u _ ↦ ?_⟩
    have hfun : circleActionHaarSystem.functional u Φ =
        ∫ _ : Circle, (1 : ℝ) ∂MeasureTheory.Measure.haar := by
      rw [circleActionHaarSystem_apply]
      simp_rw [hΦ_one _ (Set.mem_univ _)]
    have hm_le : circleActionHaarSystem.toContinuousFiberSystem.measure u Set.univ ≤
        circleActionHaarMeasureBound := by
      refine (circleActionHaarSystem.toContinuousFiberSystem.measure_isCompact_le_of_functional u
        isCompact_univ hΦ_nn (fun x _ ↦ (hΦ_one x (Set.mem_univ _)).ge) ?_)
      rw [hfun]
      dsimp only [circleActionHaarMeasureBound]
      exact le_max_right _ _
    exact (measure_mono (Set.subset_univ _)).trans hm_le
  have heq : EquivalentGroupoids G (BlowUp G f) :=
    EquivalentGroupoids.symm ⟨BlowUp.EquivSpace G f, inferInstance,
      ⟨BlowUp.equivalence hf_cont hf_open hf_surj⟩⟩
  have hres := integrable_of_equivalence circleAction_isPrincipalGroupoid heq hintG
  exact ⟨hintG, hres.1, hres.2.2.1⟩

end NonVacuityWitness

end Papers.arxiv_2203_15620
end
