module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongyang Deng, Tsung-wei Hu, Ming-Jun Lai,
   "The Harmonic GBC Function Map is a Bijection if the Target Domain is Convex",
   arXiv:2204.09769, https://arxiv.org/abs/2204.09769. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_09769.PolygonsAndGBC

import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.PDE.Perron.Barrier
import TauCeti.Analysis.PDE.Perron.Regular
import TauCeti.Topology.FilledHull

/-!
# Harmonic Generalized Barycentric Coordinates on Polygonal Domains with a Hole

Formalization of Remark 4 of Deng–Hu–Lai (`arXiv:2204.09769`, lines 834–863) on harmonic
generalized barycentric coordinates (GBCs) over a planar polygonal domain `Pout.closedRegion \
Pin.interiorRegion` with a strictly interior polygonal hole
`Pin.closedRegion ⊆ Pout.interiorRegion`:

* `IsGBCFamilyWithHole` and `IsHarmonicGBCFamilyWithHole`: definitions and full `@[simp]` API.
* `exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier_annular`: continuous Dirichlet problem
  on the perforated Jordan domain `Pout.interiorRegion \ Pin.closedRegion`, solved via Perron's
  method (`TauCeti.exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier`) using Jordan-domain
  barriers on `Pout.interiorRegion` and the inverted exterior of `Pin.boundary ℝ`.
* `exists_isHarmonicGBCFamilyWithHole`: existence of harmonic GBC families on any simple outer
  polygon containing a simple inner polygonal hole (`Pin.closedRegion ⊆ Pout.interiorRegion`).
* `eqOn_of_isHarmonicGBCFamilyWithHole`: uniqueness of harmonic GBC families on perforated
  polygonal domains.
* `exists_positivelyOriented_isHarmonicGBCFamilyWithHole`: joint intended-domain non-vacuity
  witness on positively oriented nested triangles `scaledConcentricTri 1` and
  `scaledConcentricTri (1 / 2)`.

## Main declarations

* `Papers.«arxiv-2204.09769».IsGBCFamilyWithHole`
* `Papers.«arxiv-2204.09769».IsHarmonicGBCFamilyWithHole`
* `Papers.«arxiv-2204.09769».exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier_annular`
* `Papers.«arxiv-2204.09769».exists_isHarmonicGBCFamilyWithHole`
* `Papers.«arxiv-2204.09769».eqOn_of_isHarmonicGBCFamilyWithHole`
* `Papers.«arxiv-2204.09769».exists_positivelyOriented_isHarmonicGBCFamilyWithHole`

## Source correspondence

* `DHLpaper.tex` (`arXiv:2204.09769v1`):
  - Section 1 (`lines 93-94, 248-249`) & Section 3, item 4 (`lines 834-863`):
    `IsGBCFamilyWithHole`, `IsHarmonicGBCFamilyWithHole`, `exists_isHarmonicGBCFamilyWithHole`,
    `eqOn_of_isHarmonicGBCFamilyWithHole`,
    `exists_positivelyOriented_isHarmonicGBCFamilyWithHole`.
-/

public section

namespace Papers.arxiv_2204_09769

open Complex EuclideanGeometry Filter InnerProductSpace Metric Real Set TauCeti Topology
open scoped unitInterval

section HoleDefinitions

/-- A **GBC family on a polygonal domain with an interior hole** `Pout.closedRegion \
Pin.interiorRegion` consists of outer coordinate functions `ϕOut : Fin n → ℂ → ℝ` and inner hole
coordinate functions `ϕIn : Fin m → ℂ → ℝ` satisfying nonnegativity on the perforated domain,
standard GBC boundary conditions on `Pout` while vanishing on `Pin.boundary ℝ`, standard GBC
boundary conditions on `Pin` while vanishing on `Pout.boundary ℝ`, partition of unity, and linear
reproduction from the combined outer and inner vertices. -/
def IsGBCFamilyWithHole {n m : ℕ} (Pout : Polygon ℂ n) (Pin : Polygon ℂ m)
    (ϕOut : Fin n → ℂ → ℝ) (ϕIn : Fin m → ℂ → ℝ) : Prop :=
  (∀ i, ∀ z ∈ Pout.closedRegion \ Pin.interiorRegion, 0 ≤ ϕOut i z) ∧
  (∀ j, ∀ z ∈ Pout.closedRegion \ Pin.interiorRegion, 0 ≤ ϕIn j z) ∧
  (∀ i k, ∀ s ∈ Icc (0 : ℝ) 1, ϕOut i (Pout.edgePath ℝ k s) =
    (1 - s) * ϕOut i (Pout k) + s * ϕOut i (Pout (finRotate n k))) ∧
  (∀ i k, ϕOut i (Pout k) = if i = k then 1 else 0) ∧
  (∀ i, ∀ z ∈ Pin.boundary ℝ, ϕOut i z = 0) ∧
  (∀ j l, ∀ s ∈ Icc (0 : ℝ) 1, ϕIn j (Pin.edgePath ℝ l s) =
    (1 - s) * ϕIn j (Pin l) + s * ϕIn j (Pin (finRotate m l))) ∧
  (∀ j l, ϕIn j (Pin l) = if j = l then 1 else 0) ∧
  (∀ j, ∀ z ∈ Pout.boundary ℝ, ϕIn j z = 0) ∧
  (∀ z ∈ Pout.closedRegion \ Pin.interiorRegion, ∑ i, ϕOut i z + ∑ j, ϕIn j z = 1) ∧
  (∀ z ∈ Pout.closedRegion \ Pin.interiorRegion,
    ∑ i, ϕOut i z • Pout i + ∑ j, ϕIn j z • Pin j = z)

/-- Definitional expansion of `IsGBCFamilyWithHole`. -/
theorem isGBCFamilyWithHole_def {n m : ℕ} (Pout : Polygon ℂ n) (Pin : Polygon ℂ m)
    (ϕOut : Fin n → ℂ → ℝ) (ϕIn : Fin m → ℂ → ℝ) :
    IsGBCFamilyWithHole Pout Pin ϕOut ϕIn =
      ((∀ i, ∀ z ∈ Pout.closedRegion \ Pin.interiorRegion, 0 ≤ ϕOut i z) ∧
      (∀ j, ∀ z ∈ Pout.closedRegion \ Pin.interiorRegion, 0 ≤ ϕIn j z) ∧
      (∀ i k, ∀ s ∈ Icc (0 : ℝ) 1, ϕOut i (Pout.edgePath ℝ k s) =
        (1 - s) * ϕOut i (Pout k) + s * ϕOut i (Pout (finRotate n k))) ∧
      (∀ i k, ϕOut i (Pout k) = if i = k then 1 else 0) ∧
      (∀ i, ∀ z ∈ Pin.boundary ℝ, ϕOut i z = 0) ∧
      (∀ j l, ∀ s ∈ Icc (0 : ℝ) 1, ϕIn j (Pin.edgePath ℝ l s) =
        (1 - s) * ϕIn j (Pin l) + s * ϕIn j (Pin (finRotate m l))) ∧
      (∀ j l, ϕIn j (Pin l) = if j = l then 1 else 0) ∧
      (∀ j, ∀ z ∈ Pout.boundary ℝ, ϕIn j z = 0) ∧
      (∀ z ∈ Pout.closedRegion \ Pin.interiorRegion, ∑ i, ϕOut i z + ∑ j, ϕIn j z = 1) ∧
      (∀ z ∈ Pout.closedRegion \ Pin.interiorRegion,
        ∑ i, ϕOut i z • Pout i + ∑ j, ϕIn j z • Pin j = z)) := by rfl

/-- Logical equivalence for `IsGBCFamilyWithHole`. -/
@[simp]
theorem isGBCFamilyWithHole_iff {n m : ℕ} {Pout : Polygon ℂ n} {Pin : Polygon ℂ m}
    {ϕOut : Fin n → ℂ → ℝ} {ϕIn : Fin m → ℂ → ℝ} :
    IsGBCFamilyWithHole Pout Pin ϕOut ϕIn ↔
      (∀ i, ∀ z ∈ Pout.closedRegion \ Pin.interiorRegion, 0 ≤ ϕOut i z) ∧
      (∀ j, ∀ z ∈ Pout.closedRegion \ Pin.interiorRegion, 0 ≤ ϕIn j z) ∧
      (∀ i k, ∀ s ∈ Icc (0 : ℝ) 1, ϕOut i (Pout.edgePath ℝ k s) =
        (1 - s) * ϕOut i (Pout k) + s * ϕOut i (Pout (finRotate n k))) ∧
      (∀ i k, ϕOut i (Pout k) = if i = k then 1 else 0) ∧
      (∀ i, ∀ z ∈ Pin.boundary ℝ, ϕOut i z = 0) ∧
      (∀ j l, ∀ s ∈ Icc (0 : ℝ) 1, ϕIn j (Pin.edgePath ℝ l s) =
        (1 - s) * ϕIn j (Pin l) + s * ϕIn j (Pin (finRotate m l))) ∧
      (∀ j l, ϕIn j (Pin l) = if j = l then 1 else 0) ∧
      (∀ j, ∀ z ∈ Pout.boundary ℝ, ϕIn j z = 0) ∧
      (∀ z ∈ Pout.closedRegion \ Pin.interiorRegion, ∑ i, ϕOut i z + ∑ j, ϕIn j z = 1) ∧
      (∀ z ∈ Pout.closedRegion \ Pin.interiorRegion,
        ∑ i, ϕOut i z • Pout i + ∑ j, ϕIn j z • Pin j = z) := by rfl

/-- A **harmonic GBC family on a polygonal domain with a hole** is an `IsGBCFamilyWithHole` pair
whose coordinate functions are continuous on `Pout.closedRegion \ Pin.interiorRegion` and harmonic
on the open perforated interior `Pout.interiorRegion \ Pin.closedRegion`. -/
def IsHarmonicGBCFamilyWithHole {n m : ℕ} (Pout : Polygon ℂ n) (Pin : Polygon ℂ m)
    (ϕOut : Fin n → ℂ → ℝ) (ϕIn : Fin m → ℂ → ℝ) : Prop :=
  IsGBCFamilyWithHole Pout Pin ϕOut ϕIn ∧
    (∀ i, ContinuousOn (ϕOut i) (Pout.closedRegion \ Pin.interiorRegion) ∧
      HarmonicOnNhd (ϕOut i) (Pout.interiorRegion \ Pin.closedRegion)) ∧
    (∀ j, ContinuousOn (ϕIn j) (Pout.closedRegion \ Pin.interiorRegion) ∧
      HarmonicOnNhd (ϕIn j) (Pout.interiorRegion \ Pin.closedRegion))

/-- Definitional expansion of `IsHarmonicGBCFamilyWithHole`. -/
theorem isHarmonicGBCFamilyWithHole_def {n m : ℕ} (Pout : Polygon ℂ n) (Pin : Polygon ℂ m)
    (ϕOut : Fin n → ℂ → ℝ) (ϕIn : Fin m → ℂ → ℝ) :
    IsHarmonicGBCFamilyWithHole Pout Pin ϕOut ϕIn =
      (IsGBCFamilyWithHole Pout Pin ϕOut ϕIn ∧
        (∀ i, ContinuousOn (ϕOut i) (Pout.closedRegion \ Pin.interiorRegion) ∧
          HarmonicOnNhd (ϕOut i) (Pout.interiorRegion \ Pin.closedRegion)) ∧
        (∀ j, ContinuousOn (ϕIn j) (Pout.closedRegion \ Pin.interiorRegion) ∧
          HarmonicOnNhd (ϕIn j) (Pout.interiorRegion \ Pin.closedRegion))) := by rfl

/-- Logical equivalence for `IsHarmonicGBCFamilyWithHole`. -/
@[simp]
theorem isHarmonicGBCFamilyWithHole_iff {n m : ℕ} {Pout : Polygon ℂ n} {Pin : Polygon ℂ m}
    {ϕOut : Fin n → ℂ → ℝ} {ϕIn : Fin m → ℂ → ℝ} :
    IsHarmonicGBCFamilyWithHole Pout Pin ϕOut ϕIn ↔
      IsGBCFamilyWithHole Pout Pin ϕOut ϕIn ∧
        (∀ i, ContinuousOn (ϕOut i) (Pout.closedRegion \ Pin.interiorRegion) ∧
          HarmonicOnNhd (ϕOut i) (Pout.interiorRegion \ Pin.closedRegion)) ∧
        (∀ j, ContinuousOn (ϕIn j) (Pout.closedRegion \ Pin.interiorRegion) ∧
          HarmonicOnNhd (ϕIn j) (Pout.interiorRegion \ Pin.closedRegion)) := by rfl

end HoleDefinitions

section AnnularDirichlet

private lemma annular_closure_and_frontier {Ωout Ωin : Set ℂ}
    (hOut : IsJordanDomain Ωout) (hIn : IsJordanDomain Ωin) (hSub : closure Ωin ⊆ Ωout) :
    let U := Ωout \ closure Ωin
    IsOpen U ∧ Bornology.IsBounded U ∧
      closure U = closure Ωout \ Ωin ∧ frontier U = frontier Ωout ∪ frontier Ωin := by
  intro U
  have hUo : IsOpen U := hOut.isOpen.sdiff isClosed_closure
  have hUb : Bornology.IsBounded U := hOut.isBounded.subset sdiff_subset
  have hclU_sub : closure U ⊆ closure Ωout \ Ωin :=
    (IsClosed.closure_subset_iff (isClosed_closure.sdiff hIn.isOpen)).mpr
      fun _ ⟨hz1, hz2⟩ ↦ ⟨subset_closure hz1, fun hz_in ↦ hz2 (subset_closure hz_in)⟩
  have hclU_eq : closure U = closure Ωout \ Ωin := by
    refine Subset.antisymm hclU_sub fun z ⟨hz_out, hz_not_in⟩ ↦ ?_
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases hz_in_cl : z ∈ closure Ωin
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hOut.isOpen z (hSub hz_in_cl)
      have hfr_cl : z ∈ frontier (closure Ωin) := by
        rw [frontier, isClosed_closure.closure_eq, interior_closure_eq_of_isJordanDomain hIn]
        exact ⟨hz_in_cl, hz_not_in⟩
      by_contra h_all; push Not at h_all
      have hsub_in : ball z (min ε r) ⊆ closure Ωin := fun w hw ↦ by
        by_contra hw_not
        have hwU : w ∈ U := ⟨hball (lt_of_lt_of_le hw (min_le_right ε r)), hw_not⟩
        have hdist : dist z w < ε := by rw [dist_comm]; exact lt_of_lt_of_le hw (min_le_left ε r)
        exact (h_all w hwU).not_gt hdist
      exact hfr_cl.2 (mem_interior.mpr ⟨ball z (min ε r), hsub_in, isOpen_ball,
        mem_ball_self (lt_min hε hr)⟩)
    · have hne_cl : (closure Ωin).Nonempty := hIn.nonempty.mono subset_closure
      have hpos_dist : 0 < Metric.infDist z (closure Ωin) :=
        (IsClosed.notMem_iff_infDist_pos isClosed_closure hne_cl).mp hz_in_cl
      obtain ⟨w, hw_int, hzw⟩ := Metric.mem_closure_iff.mp hz_out _ (lt_min hε hpos_dist)
      refine ⟨w, ⟨hw_int, fun hw_in ↦ ?_⟩, lt_of_lt_of_le hzw (min_le_left _ _)⟩
      linarith [Metric.infDist_le_dist_of_mem hw_in (x := z),
        lt_of_lt_of_le hzw (min_le_right _ _)]
  have hfrU_sub : frontier U ⊆ frontier Ωout ∪ frontier Ωin := by
    intro z hz
    rw [hUo.frontier_eq, hclU_eq] at hz
    obtain ⟨⟨hz_out, hz_not_in⟩, hz_not_U⟩ := hz
    by_cases hz_in_cl : z ∈ closure Ωin
    · exact Or.inr (hIn.isOpen.frontier_eq.symm ▸ ⟨hz_in_cl, hz_not_in⟩)
    · exact Or.inl (hOut.isOpen.frontier_eq.symm ▸ ⟨hz_out, fun hi ↦ hz_not_U ⟨hi, hz_in_cl⟩⟩)
  have hfrU_sup : frontier Ωout ∪ frontier Ωin ⊆ frontier U := by
    rintro z (hz_out | hz_in)
    · rw [hUo.frontier_eq, hclU_eq]
      have hz_out_fr := hOut.isOpen.frontier_eq ▸ hz_out
      have hz_not_in_cl : z ∉ closure Ωin := fun hc ↦ hz_out_fr.2 (hSub hc)
      refine ⟨⟨hz_out_fr.1, fun hi ↦ hz_not_in_cl (subset_closure hi)⟩, fun hU ↦ hz_out_fr.2 hU.1⟩
    · rw [hUo.frontier_eq, hclU_eq]
      have hz_in_fr := hIn.isOpen.frontier_eq ▸ hz_in
      refine ⟨⟨subset_closure (hSub hz_in_fr.1), hz_in_fr.2⟩, fun hU ↦ hU.2 hz_in_fr.1⟩
  exact ⟨hUo, hUb, hclU_eq, Subset.antisymm hfrU_sub hfrU_sup⟩

private lemma exists_isBarrier_annular_outer {Ωout Ωin : Set ℂ}
    (hOut : IsJordanDomain Ωout) {ξ : ℂ} (hξ : ξ ∈ frontier Ωout) :
    ∃ w : ℂ → ℝ, TauCeti.IsBarrier (Ωout \ closure Ωin) ξ w := by
  obtain ⟨u, hu_harm, hu_cont, hu_fr⟩ :=
    exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier hOut
      (continuous_id.dist continuous_const).continuousOn
  exact ⟨u, (InnerProductSpace.HarmonicOnNhd.isBarrier hu_harm hOut.isOpen hOut.isBounded hu_cont
    hξ hu_fr).mono sdiff_subset⟩

private lemma exists_isBarrier_annular_inner {Ωout Ωin : Set ℂ}
    (hOut : IsJordanDomain Ωout) (hIn : IsJordanDomain Ωin) (hSub : closure Ωin ⊆ Ωout)
    {ξ : ℂ} (hξ : ξ ∈ frontier Ωin) :
    ∃ w : ℂ → ℝ, TauCeti.IsBarrier (Ωout \ closure Ωin) ξ w := by
  let U := Ωout \ closure Ωin
  obtain ⟨hUo, -, hclU, -⟩ := annular_closure_and_frontier hOut hIn hSub
  obtain ⟨p, hp⟩ := hIn.nonempty
  have hCin : IsJordanCurve (frontier Ωin) := hIn.isJordanCurve_frontier
  have hp_hull : p ∈ filledHull (frontier Ωin) \ frontier Ωin := by
    rwa [← hCin.eq_filledHull_sdiff_of_isOpen_of_isBounded hIn.isOpen hIn.isBounded]
  let invMap : ℂ → ℂ := fun z ↦ (z - p)⁻¹
  let Dinv : Set ℂ := insert 0 (invMap '' (filledHull (frontier Ωin))ᶜ)
  have hDinv : IsJordanDomain Dinv :=
    hCin.isJordanDomain_insert_zero_image_inv_sub_compl_filledHull hp_hull
  have hfr_inv : frontier Dinv = invMap '' frontier Ωin :=
    hCin.frontier_insert_zero_image_inv_sub_compl_filledHull hp_hull
  have hcl_in_eq : closure Ωin = filledHull (frontier Ωin) := by
    conv_lhs => rw [hCin.eq_filledHull_sdiff_of_isOpen_of_isBounded hIn.isOpen hIn.isBounded]
    rw [hCin.closure_filledHull_sdiff]
  have hcl_Dinv_eq : closure Dinv = insert 0 (invMap '' (filledHull (frontier Ωin))ᶜ) ∪
      invMap '' frontier Ωin := by
    rw [closure_eq_self_union_frontier, hfr_inv]
  have hinv_maps_cl : MapsTo invMap (closure U) (closure Dinv) := by
    intro z hz
    rw [hclU] at hz
    by_cases hz_in_cl : z ∈ closure Ωin
    · have hz_fr : z ∈ frontier Ωin := hIn.isOpen.frontier_eq.symm ▸ ⟨hz_in_cl, hz.2⟩
      exact frontier_subset_closure (hfr_inv ▸ ⟨z, hz_fr, rfl⟩)
    · have hz_out : z ∈ (filledHull (frontier Ωin))ᶜ := hcl_in_eq ▸ hz_in_cl
      exact subset_closure (Or.inr ⟨z, hz_out, rfl⟩)
  have hinv_maps_U : MapsTo invMap U Dinv := fun z hz ↦ by
    refine Or.inr ⟨z, ?_, rfl⟩
    rw [← hcl_in_eq]
    exact hz.2
  have hinv_inj_cl : InjOn invMap (closure U) := fun z₁ hz₁ z₂ hz₂ hEq ↦ by
    have hinv_inj : Function.Injective invMap :=
      inv_injective.comp (sub_left_injective (b := p))
    exact hinv_inj hEq
  have hz_ne_p_cl : ∀ z ∈ closure U, z ≠ p := fun z hz hzp ↦ by
    rw [hclU] at hz
    exact hz.2 (hzp ▸ hp)
  have h0_not_fr : (0 : ℂ) ∉ frontier Dinv := by
    rw [hfr_inv]
    rintro ⟨z, hz, hz0⟩
    simp only [invMap, inv_eq_zero, sub_eq_zero] at hz0
    exact hp_hull.2 (hz0 ▸ hz)
  let g_inv : ℂ → ℝ := fun w ↦ dist (p + w⁻¹) ξ
  have hg_inv_cont : ContinuousOn g_inv (frontier Dinv) :=
    (continuous_id.dist continuous_const).comp_continuousOn
      (continuousOn_const.add (continuousOn_inv₀.mono fun w hw hw0 ↦ h0_not_fr (hw0 ▸ hw)))
  obtain ⟨v, hv_harm, hv_cont, hv_fr⟩ :=
    exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier hDinv hg_inv_cont
  have hv_nonneg_fr : ∀ w ∈ frontier Dinv, 0 ≤ v w := fun w hw ↦ by
    rw [hv_fr hw]; exact dist_nonneg
  have hv_nonneg_cl : ∀ w ∈ closure Dinv, 0 ≤ v w :=
    nonneg_closure_of_harmonicOnNhd_of_nonneg_frontier hDinv.isOpen hDinv.isBounded hv_harm
      hv_cont hv_nonneg_fr
  have hv_pos_Dinv : ∀ w ∈ Dinv, 0 < v w := by
    rcases eq_zero_on_or_pos_on_of_harmonicOnNhd_of_nonneg hDinv.isOpen
        hDinv.isConnected.isPreconnected hv_harm fun w hw ↦ hv_nonneg_cl w (subset_closure hw) with
      hzero | hpos
    · exfalso
      have hne_sub := hCin.not_subsingleton
      rw [Set.not_subsingleton_iff] at hne_sub
      obtain ⟨z₁, hz₁, z₂, hz₂, hz12⟩ := hne_sub
      have hex : ∃ z₀ ∈ frontier Ωin, z₀ ≠ ξ := by
        by_cases h1 : z₁ = ξ
        · exact ⟨z₂, hz₂, fun h2 ↦ hz12 (h1.trans h2.symm)⟩
        · exact ⟨z₁, hz₁, h1⟩
      obtain ⟨z₀, hz₀, hz₀ξ⟩ := hex
      have hw₀_fr : invMap z₀ ∈ frontier Dinv := hfr_inv ▸ ⟨z₀, hz₀, rfl⟩
      have hv_eq_zero_cl : EqOn v (fun _ ↦ (0 : ℝ)) (closure Dinv) := by
        intro w hw
        have : (𝓝[Dinv] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hw
        have hzero' : Tendsto v (𝓝[Dinv] w) (𝓝 0) :=
          tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (hzero hy).symm)
        have hcont' : Tendsto v (𝓝[Dinv] w) (𝓝 (v w)) :=
          (hv_cont w hw).tendsto.mono_left (nhdsWithin_mono w subset_closure)
        exact tendsto_nhds_unique hcont' hzero'
      have hv0 : v (invMap z₀) = 0 := hv_eq_zero_cl (frontier_subset_closure hw₀_fr)
      rw [hv_fr hw₀_fr] at hv0
      dsimp only [g_inv] at hv0
      have hinv_cancel : p + (invMap z₀)⁻¹ = z₀ := by
        have hne : z₀ - p ≠ 0 := sub_ne_zero.mpr fun h ↦ hp_hull.2 (h ▸ hz₀)
        simp [invMap]
      rw [hinv_cancel, dist_eq_zero] at hv0
      exact hz₀ξ hv0
    · exact hpos
  let w : ℂ → ℝ := v ∘ invMap
  have hinv_cont_cl : ContinuousOn invMap (closure U) :=
    (continuousOn_id.sub continuousOn_const).inv₀ fun z hz hsub ↦
      hz_ne_p_cl z hz (sub_eq_zero.mp hsub)
  have hw_cont : ContinuousOn w (closure U) := hv_cont.comp hinv_cont_cl hinv_maps_cl
  have hw_harm : HarmonicOnNhd w U := fun z hz ↦ by
    have hz_ne_p : z ≠ p := hz_ne_p_cl z (subset_closure hz)
    have hψ : AnalyticAt ℂ invMap z :=
      (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hz_ne_p)
    exact harmonicAt_comp_analyticAt (hv_harm (invMap z) (hinv_maps_U hz)) hψ
  have hw_self : w ξ = 0 := by
    have hξ_fr_inv : invMap ξ ∈ frontier Dinv := hfr_inv ▸ ⟨ξ, hξ, rfl⟩
    change v (invMap ξ) = 0
    rw [hv_fr hξ_fr_inv]
    simp [g_inv, invMap]
  have hw_pos : ∀ z ∈ closure U, z ≠ ξ → 0 < w z := fun z hz hzξ ↦ by
    change 0 < v (invMap z)
    by_cases hzU : z ∈ U
    · exact hv_pos_Dinv _ (hinv_maps_U hzU)
    · have hz_fr : z ∈ frontier U := hUo.frontier_eq.symm ▸ ⟨hz, hzU⟩
      obtain ⟨-, -, -, hfrU⟩ := annular_closure_and_frontier hOut hIn hSub
      rw [hfrU] at hz_fr
      rcases hz_fr with hz_out | hz_in
      · have hz_not_in : z ∉ filledHull (frontier Ωin) := by
          rw [← hcl_in_eq]
          intro hzc
          exact (hOut.isOpen.frontier_eq ▸ hz_out).2 (hSub hzc)
        exact hv_pos_Dinv _ (Or.inr ⟨z, hz_not_in, rfl⟩)
      · have hz_fr_inv : invMap z ∈ frontier Dinv := hfr_inv ▸ ⟨z, hz_in, rfl⟩
        rw [hv_fr hz_fr_inv]
        simp only [g_inv, invMap, inv_inv, add_sub_cancel]
        exact dist_pos.mpr hzξ
  exact ⟨w, hw_harm.neg.subharmonicOn, hw_cont, hw_self, hw_pos⟩

/-- **Continuous Dirichlet problem on a perforated Jordan domain** `Ωout \ closure Ωin`: for two
Jordan domains `Ωout, Ωin ⊆ ℂ` with `closure Ωin ⊆ Ωout` and any boundary data `g : ℂ → ℝ`
continuous on `frontier Ωout ∪ frontier Ωin`, there exists `u : ℂ → ℝ` harmonic on
`Ωout \ closure Ωin`, continuous on `closure Ωout \ Ωin`, and agreeing with `g` on
`frontier Ωout ∪ frontier Ωin`. -/
theorem exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier_annular
    {Ωout Ωin : Set ℂ} (hOut : IsJordanDomain Ωout) (hIn : IsJordanDomain Ωin)
    (hSub : closure Ωin ⊆ Ωout) {g : ℂ → ℝ}
    (hg : ContinuousOn g (frontier Ωout ∪ frontier Ωin)) :
    ∃ u : ℂ → ℝ, HarmonicOnNhd u (Ωout \ closure Ωin) ∧
      ContinuousOn u (closure Ωout \ Ωin) ∧ EqOn u g (frontier Ωout ∪ frontier Ωin) := by
  obtain ⟨hUo, hUb, hclU, hfrU⟩ := annular_closure_and_frontier hOut hIn hSub
  have hreg : ∀ ξ ∈ frontier (Ωout \ closure Ωin), ∃ w, IsBarrier (Ωout \ closure Ωin) ξ w := by
    intro ξ hξ
    rw [hfrU] at hξ
    rcases hξ with hξ_out | hξ_in
    · exact exists_isBarrier_annular_outer hOut hξ_out
    · exact exists_isBarrier_annular_inner hOut hIn hSub hξ_in
  obtain ⟨u, hu_harm, hu_cont, hu_fr⟩ :=
    TauCeti.exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier hUo hUb hreg (hfrU ▸ hg)
  exact ⟨u, hu_harm, hclU ▸ hu_cont, hfrU ▸ hu_fr⟩

end AnnularDirichlet

section HoleExistenceAndUniqueness

private lemma continuousOn_finset_sum_hole {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℂ → E} {U : Set ℂ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) U) :
    ContinuousOn (fun z ↦ ∑ i ∈ s, f i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : ℂ ↦ (0 : E)) U)
  | @insert a s ha ih =>
      have heq : (fun z ↦ ∑ i ∈ insert a s, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z := by
        ext z; simp [Finset.sum_insert ha]
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma boundary_disjoint_of_hole {n m : ℕ}
    {Pout : Polygon ℂ n} {Pin : Polygon ℂ m}
    (hSub : Pin.closedRegion ⊆ Pout.interiorRegion) :
    Disjoint (Pout.boundary ℝ) (Pin.boundary ℝ) := by
  rw [Set.disjoint_left]
  intro z hz_out hz_in
  exact (Polygon.mem_interiorRegion_iff.mp
    (hSub (Pin.boundary_subset_closedRegion hz_in))).2 hz_out

/-- **Existence of harmonic GBCs on a polygonal domain with a hole (`Remark 4`)**: for any nonempty
simple planar polygons `Pout : Polygon ℂ n` and `Pin : Polygon ℂ m` with `Pin.closedRegion ⊆
Pout.interiorRegion`, there exists a pair `(ϕOut, ϕIn)` satisfying
`IsHarmonicGBCFamilyWithHole Pout Pin ϕOut ϕIn`. -/
theorem exists_isHarmonicGBCFamilyWithHole {n m : ℕ} [NeZero n] [NeZero m]
    {Pout : Polygon ℂ n} {Pin : Polygon ℂ m}
    (hOut : Pout.IsSimple ℝ) (hIn : Pin.IsSimple ℝ)
    (hSub : Pin.closedRegion ⊆ Pout.interiorRegion) :
    ∃ (ϕOut : Fin n → ℂ → ℝ) (ϕIn : Fin m → ℂ → ℝ),
      IsHarmonicGBCFamilyWithHole Pout Pin ϕOut ϕIn := by
  classical
  have hOutJ := isJordanDomain_interiorRegion hOut
  have hInJ := isJordanDomain_interiorRegion hIn
  have hcl_out := closure_interiorRegion_eq_closedRegion hOut
  have hfr_out := frontier_interiorRegion_eq_boundary hOut
  have hcl_in := closure_interiorRegion_eq_closedRegion hIn
  have hfr_in := frontier_interiorRegion_eq_boundary hIn
  have hSub' : closure Pin.interiorRegion ⊆ Pout.interiorRegion := hcl_in.symm ▸ hSub
  obtain ⟨hUo, hUb, hclU, hfrU⟩ := annular_closure_and_frontier hOutJ hInJ hSub'
  have hcl_dom : closure (Pout.interiorRegion \ closure Pin.interiorRegion) =
      Pout.closedRegion \ Pin.interiorRegion := by
    rw [hclU, hcl_out]
  have hU_eq : Pout.interiorRegion \ closure Pin.interiorRegion =
      Pout.interiorRegion \ Pin.closedRegion := by rw [hcl_in]
  have hfr_eq : frontier (Pout.interiorRegion \ closure Pin.interiorRegion) =
      Pout.boundary ℝ ∪ Pin.boundary ℝ := by rw [hfrU, hfr_out, hfr_in]
  have hdisj : Disjoint (Pout.boundary ℝ) (Pin.boundary ℝ) := boundary_disjoint_of_hole hSub
  let gOut : Fin n → ℂ → ℝ := fun i z ↦
    if z ∈ Pout.boundary ℝ then gbcBoundaryHat Pout hOut i z else 0
  let gIn : Fin m → ℂ → ℝ := fun j z ↦
    if z ∈ Pin.boundary ℝ then gbcBoundaryHat Pin hIn j z else 0
  have hgOut_cont (i : Fin n) : ContinuousOn (gOut i) (Pout.boundary ℝ ∪ Pin.boundary ℝ) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ Pout.isCompact_boundary.isClosed
      Pin.isCompact_boundary.isClosed
    · exact (continuousOn_gbcBoundaryHat hOut i).congr fun z hz ↦ ite_eq_left hz
    · exact (continuousOn_const (c := (0 : ℝ))).congr fun z hz ↦
        ite_eq_right (Set.disjoint_right.mp hdisj hz)
  have hgIn_cont (j : Fin m) : ContinuousOn (gIn j) (Pout.boundary ℝ ∪ Pin.boundary ℝ) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ Pout.isCompact_boundary.isClosed
      Pin.isCompact_boundary.isClosed
    · exact (continuousOn_const (c := (0 : ℝ))).congr fun z hz ↦
        ite_eq_right (Set.disjoint_left.mp hdisj hz)
    · exact (continuousOn_gbcBoundaryHat hIn j).congr fun z hz ↦ ite_eq_left hz
  have hexOut (i : Fin n) : ∃ u : ℂ → ℝ,
      HarmonicOnNhd u (Pout.interiorRegion \ Pin.closedRegion) ∧
      ContinuousOn u (Pout.closedRegion \ Pin.interiorRegion) ∧
      EqOn u (gOut i) (Pout.boundary ℝ ∪ Pin.boundary ℝ) := by
    obtain ⟨u, hu_harm, hu_cont, hu_fr⟩ :=
      exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier_annular hOutJ hInJ hSub'
        (hfr_out.symm ▸ hfr_in.symm ▸ hgOut_cont i)
    exact ⟨u, hcl_in ▸ hu_harm, hcl_out ▸ hu_cont, hfr_out ▸ hfr_in ▸ hu_fr⟩
  have hexIn (j : Fin m) : ∃ u : ℂ → ℝ,
      HarmonicOnNhd u (Pout.interiorRegion \ Pin.closedRegion) ∧
      ContinuousOn u (Pout.closedRegion \ Pin.interiorRegion) ∧
      EqOn u (gIn j) (Pout.boundary ℝ ∪ Pin.boundary ℝ) := by
    obtain ⟨u, hu_harm, hu_cont, hu_fr⟩ :=
      exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier_annular hOutJ hInJ hSub'
        (hfr_out.symm ▸ hfr_in.symm ▸ hgIn_cont j)
    exact ⟨u, hcl_in ▸ hu_harm, hcl_out ▸ hu_cont, hfr_out ▸ hfr_in ▸ hu_fr⟩
  let ϕOut : Fin n → ℂ → ℝ := fun i ↦ Classical.choose (hexOut i)
  let ϕIn : Fin m → ℂ → ℝ := fun j ↦ Classical.choose (hexIn j)
  have hOut_harm (i : Fin n) : HarmonicOnNhd (ϕOut i) (Pout.interiorRegion \ Pin.closedRegion) :=
    (Classical.choose_spec (hexOut i)).1
  have hOut_cont (i : Fin n) : ContinuousOn (ϕOut i) (Pout.closedRegion \ Pin.interiorRegion) :=
    (Classical.choose_spec (hexOut i)).2.1
  have hOut_fr (i : Fin n) : EqOn (ϕOut i) (gOut i) (Pout.boundary ℝ ∪ Pin.boundary ℝ) :=
    (Classical.choose_spec (hexOut i)).2.2
  have hIn_harm (j : Fin m) : HarmonicOnNhd (ϕIn j) (Pout.interiorRegion \ Pin.closedRegion) :=
    (Classical.choose_spec (hexIn j)).1
  have hIn_cont (j : Fin m) : ContinuousOn (ϕIn j) (Pout.closedRegion \ Pin.interiorRegion) :=
    (Classical.choose_spec (hexIn j)).2.1
  have hIn_fr (j : Fin m) : EqOn (ϕIn j) (gIn j) (Pout.boundary ℝ ∪ Pin.boundary ℝ) :=
    (Classical.choose_spec (hexIn j)).2.2
  have hOut_vert (i k : Fin n) : ϕOut i (Pout k) = if i = k then 1 else 0 := by
    have hk := Pout.apply_mem_boundary ℝ k
    rw [hOut_fr i (Or.inl hk)]
    dsimp only [gOut]
    rw [ite_eq_left hk, gbcBoundaryHat_vertex hOut i k]
  have hOut_edge (i k : Fin n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
      ϕOut i (Pout.edgePath ℝ k s) =
        (1 - s) * ϕOut i (Pout k) + s * ϕOut i (Pout (finRotate n k)) := by
    have hmem : Pout.edgePath ℝ k s ∈ Pout.boundary ℝ :=
      Polygon.mem_boundary_iff.mpr ⟨k, s, hs, rfl⟩
    rw [hOut_fr i (Or.inl hmem)]
    dsimp only [gOut]
    rw [ite_eq_left hmem, gbcBoundaryHat_edgePath hOut i k hs,
      hOut_vert i k, hOut_vert i (finRotate n k)]
  have hOut_zero (i : Fin n) (z : ℂ) (hz : z ∈ Pin.boundary ℝ) : ϕOut i z = 0 := by
    rw [hOut_fr i (Or.inr hz)]
    dsimp only [gOut]
    exact ite_eq_right (Set.disjoint_right.mp hdisj hz)
  have hIn_vert (j l : Fin m) : ϕIn j (Pin l) = if j = l then 1 else 0 := by
    have hl := Pin.apply_mem_boundary ℝ l
    rw [hIn_fr j (Or.inr hl)]
    dsimp only [gIn]
    rw [ite_eq_left hl, gbcBoundaryHat_vertex hIn j l]
  have hIn_edge (j l : Fin m) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
      ϕIn j (Pin.edgePath ℝ l s) =
        (1 - s) * ϕIn j (Pin l) + s * ϕIn j (Pin (finRotate m l)) := by
    have hmem : Pin.edgePath ℝ l s ∈ Pin.boundary ℝ :=
      Polygon.mem_boundary_iff.mpr ⟨l, s, hs, rfl⟩
    rw [hIn_fr j (Or.inr hmem)]
    dsimp only [gIn]
    rw [ite_eq_left hmem, gbcBoundaryHat_edgePath hIn j l hs,
      hIn_vert j l, hIn_vert j (finRotate m l)]
  have hIn_zero (j : Fin m) (z : ℂ) (hz : z ∈ Pout.boundary ℝ) : ϕIn j z = 0 := by
    rw [hIn_fr j (Or.inl hz)]
    dsimp only [gIn]
    exact ite_eq_right (Set.disjoint_left.mp hdisj hz)
  have hOut_nonneg (i : Fin n) : ∀ z ∈ Pout.closedRegion \ Pin.interiorRegion, 0 ≤ ϕOut i z := by
    rw [← hcl_dom]
    refine nonneg_closure_of_harmonicOnNhd_of_nonneg_frontier hUo hUb
      (hU_eq.symm ▸ hOut_harm i) (hcl_dom.symm ▸ hOut_cont i) fun z hz ↦ ?_
    rw [hfr_eq] at hz
    rcases hz with hz_out | hz_in
    · obtain ⟨k, s, hs, rfl⟩ := Polygon.mem_boundary_iff.mp hz_out
      rw [hOut_edge i k hs, hOut_vert i k, hOut_vert i (finRotate n k)]
      have h1 : 0 ≤ (if i = k then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have h2 : 0 ≤ (if i = finRotate n k then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      nlinarith [hs.1, hs.2]
    · rw [hOut_zero i z hz_in]
  have hIn_nonneg (j : Fin m) : ∀ z ∈ Pout.closedRegion \ Pin.interiorRegion, 0 ≤ ϕIn j z := by
    rw [← hcl_dom]
    refine nonneg_closure_of_harmonicOnNhd_of_nonneg_frontier hUo hUb
      (hU_eq.symm ▸ hIn_harm j) (hcl_dom.symm ▸ hIn_cont j) fun z hz ↦ ?_
    rw [hfr_eq] at hz
    rcases hz with hz_out | hz_in
    · rw [hIn_zero j z hz_out]
    · obtain ⟨l, s, hs, rfl⟩ := Polygon.mem_boundary_iff.mp hz_in
      rw [hIn_edge j l hs, hIn_vert j l, hIn_vert j (finRotate m l)]
      have h1 : 0 ≤ (if j = l then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have h2 : 0 ≤ (if j = finRotate m l then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      nlinarith [hs.1, hs.2]
  have hsum_one :
      ∀ z ∈ Pout.closedRegion \ Pin.interiorRegion, ∑ i, ϕOut i z + ∑ j, ϕIn j z = 1 := by
    have hS_harm : HarmonicOnNhd (fun z ↦ ∑ i, ϕOut i z + ∑ j, ϕIn j z)
        (Pout.interiorRegion \ closure Pin.interiorRegion) :=
      (harmonicOnNhd_finset_sum_real Finset.univ fun i _ ↦ hU_eq.symm ▸ hOut_harm i).add
        (harmonicOnNhd_finset_sum_real Finset.univ fun j _ ↦ hU_eq.symm ▸ hIn_harm j)
    have hS_cont : ContinuousOn (fun z ↦ ∑ i, ϕOut i z + ∑ j, ϕIn j z)
        (closure (Pout.interiorRegion \ closure Pin.interiorRegion)) :=
      hcl_dom.symm ▸ (continuousOn_finset_sum_hole Finset.univ fun i _ ↦ hOut_cont i).add
        (continuousOn_finset_sum_hole Finset.univ fun j _ ↦ hIn_cont j)
    have heq := eqOn_closure_of_harmonicOnNhd_of_eqOn_frontier hUo hUb hS_harm
      (harmonicOnNhd_const (1 : ℝ)) hS_cont continuousOn_const fun z hz ↦ by
        rw [hfr_eq] at hz
        rcases hz with hz_out | hz_in
        · obtain ⟨k, s, hs, rfl⟩ := Polygon.mem_boundary_iff.mp hz_out
          have hIn0 : ∑ j, ϕIn j (Pout.edgePath ℝ k s) = 0 :=
            Finset.sum_eq_zero fun j _ ↦
              hIn_zero j _ (Polygon.mem_boundary_iff.mpr ⟨k, s, hs, rfl⟩)
          rw [hIn0, add_zero]
          simp only [hOut_edge _ k hs, hOut_vert]
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp
        · obtain ⟨l, s, hs, rfl⟩ := Polygon.mem_boundary_iff.mp hz_in
          have hOut0 : ∑ i, ϕOut i (Pin.edgePath ℝ l s) = 0 :=
            Finset.sum_eq_zero fun i _ ↦
              hOut_zero i _ (Polygon.mem_boundary_iff.mpr ⟨l, s, hs, rfl⟩)
          rw [hOut0, zero_add]
          simp only [hIn_edge _ l hs, hIn_vert]
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp
    exact fun z hz ↦ heq (hcl_dom.symm ▸ hz)
  have hreprod : ∀ z ∈ Pout.closedRegion \ Pin.interiorRegion,
      ∑ i, ϕOut i z • Pout i + ∑ j, ϕIn j z • Pin j = z := by
    have hbdry_reprod : ∀ z ∈ frontier (Pout.interiorRegion \ closure Pin.interiorRegion),
        ∑ i, ϕOut i z • Pout i + ∑ j, ϕIn j z • Pin j = z := by
      intro z hz
      rw [hfr_eq] at hz
      rcases hz with hz_out | hz_in
      · obtain ⟨k, s, hs, rfl⟩ := Polygon.mem_boundary_iff.mp hz_out
        have hIn0 : ∑ j, ϕIn j (Pout.edgePath ℝ k s) • Pin j = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            rw [hIn_zero j _ (Polygon.mem_boundary_iff.mpr ⟨k, s, hs, rfl⟩), zero_smul]
        rw [hIn0, add_zero]
        simp_rw [hOut_edge _ k hs, hOut_vert]
        exact sum_ite_edgePath_smul Pout k s
      · obtain ⟨l, s, hs, rfl⟩ := Polygon.mem_boundary_iff.mp hz_in
        have hOut0 : ∑ i, ϕOut i (Pin.edgePath ℝ l s) • Pout i = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            rw [hOut_zero i _ (Polygon.mem_boundary_iff.mpr ⟨l, s, hs, rfl⟩), zero_smul]
        rw [hOut0, zero_add]
        simp_rw [hIn_edge _ l hs, hIn_vert]
        exact sum_ite_edgePath_smul Pin l s
    have hre_harm : HarmonicOnNhd (fun z ↦ (∑ i, ϕOut i z • Pout i + ∑ j, ϕIn j z • Pin j).re)
        (Pout.interiorRegion \ closure Pin.interiorRegion) := by
      have heq' : (fun z ↦ (∑ i, ϕOut i z • Pout i + ∑ j, ϕIn j z • Pin j).re) =
          (fun z ↦ ∑ i, ((Pout i).re • ϕOut i) z) +
            (fun z ↦ ∑ j, ((Pin j).re • ϕIn j) z) := by
        ext z; simp [Complex.re_sum, mul_comm]
      rw [heq']
      exact (harmonicOnNhd_finset_sum_real Finset.univ fun i _ ↦
        (hU_eq.symm ▸ hOut_harm i).const_smul (c := (Pout i).re)).add
        (harmonicOnNhd_finset_sum_real Finset.univ fun j _ ↦
          (hU_eq.symm ▸ hIn_harm j).const_smul (c := (Pin j).re))
    have him_harm : HarmonicOnNhd (fun z ↦ (∑ i, ϕOut i z • Pout i + ∑ j, ϕIn j z • Pin j).im)
        (Pout.interiorRegion \ closure Pin.interiorRegion) := by
      have heq' : (fun z ↦ (∑ i, ϕOut i z • Pout i + ∑ j, ϕIn j z • Pin j).im) =
          (fun z ↦ ∑ i, ((Pout i).im • ϕOut i) z) +
            (fun z ↦ ∑ j, ((Pin j).im • ϕIn j) z) := by
        ext z; simp [Complex.im_sum, mul_comm]
      rw [heq']
      exact (harmonicOnNhd_finset_sum_real Finset.univ fun i _ ↦
        (hU_eq.symm ▸ hOut_harm i).const_smul (c := (Pout i).im)).add
        (harmonicOnNhd_finset_sum_real Finset.univ fun j _ ↦
          (hU_eq.symm ▸ hIn_harm j).const_smul (c := (Pin j).im))
    have hsum_cont : ContinuousOn (fun z ↦ ∑ i, ϕOut i z • Pout i + ∑ j, ϕIn j z • Pin j)
        (closure (Pout.interiorRegion \ closure Pin.interiorRegion)) :=
      hcl_dom.symm ▸
        (continuousOn_finset_sum_hole Finset.univ fun i _ ↦
          (hOut_cont i).smul continuousOn_const).add
        (continuousOn_finset_sum_hole Finset.univ fun j _ ↦
          (hIn_cont j).smul continuousOn_const)
    have hid_re_harm : HarmonicOnNhd (fun z : ℂ ↦ z.re)
        (Pout.interiorRegion \ closure Pin.interiorRegion) :=
      fun _ _ ↦ analyticAt_id.harmonicAt_re
    have hid_im_harm : HarmonicOnNhd (fun z : ℂ ↦ z.im)
        (Pout.interiorRegion \ closure Pin.interiorRegion) :=
      fun _ _ ↦ analyticAt_id.harmonicAt_im
    have hre_eq := eqOn_closure_of_harmonicOnNhd_of_eqOn_frontier hUo hUb hre_harm hid_re_harm
      (Complex.continuous_re.comp_continuousOn hsum_cont) Complex.continuous_re.continuousOn
      fun z hz ↦ congrArg Complex.re (hbdry_reprod z hz)
    have him_eq := eqOn_closure_of_harmonicOnNhd_of_eqOn_frontier hUo hUb him_harm hid_im_harm
      (Complex.continuous_im.comp_continuousOn hsum_cont) Complex.continuous_im.continuousOn
      fun z hz ↦ congrArg Complex.im (hbdry_reprod z hz)
    exact fun z hz ↦ Complex.ext (hre_eq (hcl_dom.symm ▸ hz)) (him_eq (hcl_dom.symm ▸ hz))
  refine ⟨ϕOut, ϕIn, isHarmonicGBCFamilyWithHole_iff.mpr
    ⟨isGBCFamilyWithHole_iff.mpr
      ⟨hOut_nonneg, hIn_nonneg, fun i k s hs ↦ hOut_edge i k hs, hOut_vert, hOut_zero,
        fun j l s hs ↦ hIn_edge j l hs, hIn_vert, hIn_zero, hsum_one, hreprod⟩,
      fun i ↦ ⟨hOut_cont i, hOut_harm i⟩, fun j ↦ ⟨hIn_cont j, hIn_harm j⟩⟩⟩

/-- **Uniqueness of harmonic GBCs on a perforated polygonal domain**: when the hole
`Pin.closedRegion` lies inside `Pout.interiorRegion` for simple polygons `Pout` and `Pin`, any two
harmonic GBC families with hole agree on `Pout.closedRegion \ Pin.interiorRegion`. -/
theorem eqOn_of_isHarmonicGBCFamilyWithHole {n m : ℕ} [NeZero n] [NeZero m]
    {Pout : Polygon ℂ n} {Pin : Polygon ℂ m}
    (hOut : Pout.IsSimple ℝ) (hIn : Pin.IsSimple ℝ)
    (hSub : Pin.closedRegion ⊆ Pout.interiorRegion)
    {ϕOut₁ ϕOut₂ : Fin n → ℂ → ℝ} {ϕIn₁ ϕIn₂ : Fin m → ℂ → ℝ}
    (h₁ : IsHarmonicGBCFamilyWithHole Pout Pin ϕOut₁ ϕIn₁)
    (h₂ : IsHarmonicGBCFamilyWithHole Pout Pin ϕOut₂ ϕIn₂) :
    (∀ i : Fin n, EqOn (ϕOut₁ i) (ϕOut₂ i) (Pout.closedRegion \ Pin.interiorRegion)) ∧
      (∀ j : Fin m, EqOn (ϕIn₁ j) (ϕIn₂ j) (Pout.closedRegion \ Pin.interiorRegion)) := by
  have hOutJ := isJordanDomain_interiorRegion hOut
  have hInJ := isJordanDomain_interiorRegion hIn
  have hSub' : closure Pin.interiorRegion ⊆ Pout.interiorRegion :=
    (closure_interiorRegion_eq_closedRegion hIn).symm ▸ hSub
  obtain ⟨hUo, hUb, hclU, hfrU⟩ := annular_closure_and_frontier hOutJ hInJ hSub'
  have hcl_dom : closure (Pout.interiorRegion \ closure Pin.interiorRegion) =
      Pout.closedRegion \ Pin.interiorRegion := by
    rw [hclU, closure_interiorRegion_eq_closedRegion hOut]
  have hU_eq : Pout.interiorRegion \ closure Pin.interiorRegion =
      Pout.interiorRegion \ Pin.closedRegion := by
    rw [closure_interiorRegion_eq_closedRegion hIn]
  have hfr_eq : frontier (Pout.interiorRegion \ closure Pin.interiorRegion) =
      Pout.boundary ℝ ∪ Pin.boundary ℝ := by
    rw [hfrU, frontier_interiorRegion_eq_boundary hOut, frontier_interiorRegion_eq_boundary hIn]
  obtain ⟨g₁, hOutReg₁, hInReg₁⟩ := isHarmonicGBCFamilyWithHole_iff.mp h₁
  obtain ⟨g₂, hOutReg₂, hInReg₂⟩ := isHarmonicGBCFamilyWithHole_iff.mp h₂
  obtain ⟨-, -, hOutEdge₁, hOutVert₁, hOutZero₁, hInEdge₁, hInVert₁, hInZero₁, -, -⟩ :=
    isGBCFamilyWithHole_iff.mp g₁
  obtain ⟨-, -, hOutEdge₂, hOutVert₂, hOutZero₂, hInEdge₂, hInVert₂, hInZero₂, -, -⟩ :=
    isGBCFamilyWithHole_iff.mp g₂
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [← hcl_dom]
    refine eqOn_closure_of_harmonicOnNhd_of_eqOn_frontier hUo hUb
      (hU_eq.symm ▸ (hOutReg₁ i).2) (hU_eq.symm ▸ (hOutReg₂ i).2)
      (hcl_dom.symm ▸ (hOutReg₁ i).1) (hcl_dom.symm ▸ (hOutReg₂ i).1) fun z hz ↦ ?_
    rw [hfr_eq] at hz
    rcases hz with hz_out | hz_in
    · obtain ⟨k, s, hs, rfl⟩ := Polygon.mem_boundary_iff.mp hz_out
      rw [hOutEdge₁ i k s hs, hOutEdge₂ i k s hs, hOutVert₁, hOutVert₂, hOutVert₁, hOutVert₂]
    · rw [hOutZero₁ i z hz_in, hOutZero₂ i z hz_in]
  · rw [← hcl_dom]
    refine eqOn_closure_of_harmonicOnNhd_of_eqOn_frontier hUo hUb
      (hU_eq.symm ▸ (hInReg₁ j).2) (hU_eq.symm ▸ (hInReg₂ j).2)
      (hcl_dom.symm ▸ (hInReg₁ j).1) (hcl_dom.symm ▸ (hInReg₂ j).1) fun z hz ↦ ?_
    rw [hfr_eq] at hz
    rcases hz with hz_out | hz_in
    · rw [hInZero₁ j z hz_out, hInZero₂ j z hz_out]
    · obtain ⟨l, s, hs, rfl⟩ := Polygon.mem_boundary_iff.mp hz_in
      rw [hInEdge₁ j l s hs, hInEdge₂ j l s hs, hInVert₁, hInVert₂, hInVert₁, hInVert₂]

end HoleExistenceAndUniqueness

section HoleWitnesses

private noncomputable def scaledConcentricTri (c : ℝ) : Polygon ℂ 3 :=
  ⟨![(2 * c : ℝ), (-c : ℝ) + (2 * c : ℝ) * Complex.I, (-c : ℝ) - (2 * c : ℝ) * Complex.I]⟩

private noncomputable def outerTriBary (i : Fin 3) (z : ℂ) : ℝ :=
  match i with
  | 0 => (z.re + 1) / 3
  | 1 => (2 - z.re) / 6 + z.im / 4
  | 2 => (2 - z.re) / 6 - z.im / 4

private lemma continuous_outerTriBary : ∀ i : Fin 3, Continuous (outerTriBary i)
  | 0 => (Complex.continuous_re.add continuous_const).div_const 3
  | 1 => ((continuous_const.sub Complex.continuous_re).div_const 6).add
      (Complex.continuous_im.div_const 4)
  | 2 => ((continuous_const.sub Complex.continuous_re).div_const 6).sub
      (Complex.continuous_im.div_const 4)

private lemma scaledConcentricTri_isPositivelyOriented {c : ℝ} (hc : 0 < c) :
    (scaledConcentricTri c).IsPositivelyOriented := by
  have hind : AffineIndependent ℝ (scaledConcentricTri c).vertices := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hcomb i
    rw [Finset.weightedVSub_eq_linear_combination Finset.univ hw] at hcomb
    have hre := congrArg Complex.re hcomb
    have him := congrArg Complex.im hcomb
    simp only [Fin.sum_univ_three, scaledConcentricTri, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im] at hre him
    simp only [Fin.sum_univ_three] at hw
    have h12 : (w 1 - w 2) * (2 * c) = 0 := by rw [← him]; ring
    have h012 : (2 * w 0 - w 1 - w 2) * c = 0 := by rw [← hre]; ring
    have hw12 : w 1 - w 2 = 0 := (mul_eq_zero.mp h12).resolve_right (by linarith)
    have hw012 : 2 * w 0 - w 1 - w 2 = 0 := (mul_eq_zero.mp h012).resolve_right hc.ne'
    rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl <;> linarith
  let tC : Affine.Triangle ℝ ℂ := ⟨(scaledConcentricTri c).vertices, hind⟩
  have hS : (scaledConcentricTri c).IsSimple ℝ := tC.toPolygon_isSimple
  refine (hS.isPositivelyOriented_iff_im_div_pos_at_lexMin (i := 2) ?_).mpr ?_
  · intro k
    refine ⟨?_, fun _ ↦ ?_⟩ <;> (fin_cases k <;> simp [scaledConcentricTri] <;> linarith)
  · have hout : (scaledConcentricTri c).outVec 2 =
        ((3 * c : ℝ) : ℂ) + (2 * c : ℝ) * Complex.I := by
      rw [Polygon.outVec_def, show finRotate 3 2 = 0 by decide]
      apply Complex.ext <;> simp [scaledConcentricTri]; ring
    have hin : (scaledConcentricTri c).inVec 2 = (4 * c : ℝ) * Complex.I := by
      rw [Polygon.inVec_def, show (finRotate 3).symm 2 = 1 by decide]
      apply Complex.ext <;> simp [scaledConcentricTri]; ring
    rw [hout, hin, Complex.div_im]
    have hnsq : 0 < Complex.normSq (((3 * c : ℝ) : ℂ) + (2 * c : ℝ) * Complex.I) := by
      rw [Complex.normSq_apply]; simp; nlinarith
    simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, mul_one, add_zero, zero_add, zero_div, sub_zero]
    exact div_pos (by nlinarith) hnsq

private lemma nested_concentricTri_setup :
    let Pout := scaledConcentricTri 1
    let Pin := scaledConcentricTri (1 / 2)
    Pout.IsPositivelyOriented ∧ Pin.IsPositivelyOriented ∧
      Pin.closedRegion ⊆ Pout.interiorRegion := by
  let Pout := scaledConcentricTri 1
  let Pin := scaledConcentricTri (1 / 2)
  have hPout_pos : Pout.IsPositivelyOriented := scaledConcentricTri_isPositivelyOriented one_pos
  have hPin_pos : Pin.IsPositivelyOriented :=
    scaledConcentricTri_isPositivelyOriented (by norm_num : (0 : ℝ) < 1 / 2)
  have hbary_sum (z : ℂ) : ∑ i : Fin 3, outerTriBary i z = 1 := by
    simp [Fin.sum_univ_three, outerTriBary]; ring
  have hbary_reprod (z : ℂ) : ∑ i : Fin 3, outerTriBary i z • Pout i = z := by
    apply Complex.ext <;>
      (simp [Fin.sum_univ_three, outerTriBary, Pout, scaledConcentricTri, Complex.real_smul];
       ring)
  have hbary_affine (i : Fin 3) (a b : ℂ) (s : ℝ) :
      outerTriBary i ((1 - s) • a + s • b) =
        (1 - s) * outerTriBary i a + s * outerTriBary i b := by
    fin_cases i <;> (simp [outerTriBary, Complex.real_smul]; ring)
  have hbary_Pin (i k : Fin 3) :
      outerTriBary i (Pin k) = (if i = k then (1 / 2 : ℝ) else 0) + 1 / 6 := by
    fin_cases i <;> fin_cases k <;> (simp [outerTriBary, Pin, scaledConcentricTri]; norm_num)
  have hPout_cl := hPout_pos.closedRegion_eq_convexHull_three
  have hPin_cl := hPin_pos.closedRegion_eq_convexHull_three
  have hPin_sub_int : Pin.closedRegion ⊆ Pout.interiorRegion := by
    rw [← interior_closedRegion_eq_interiorRegion hPout_pos.isSimple]
    have hopen_set : IsOpen {z : ℂ | ∀ i : Fin 3, 0 < outerTriBary i z} := by
      rw [show {z : ℂ | ∀ i : Fin 3, 0 < outerTriBary i z} =
        ⋂ i : Fin 3, {z : ℂ | 0 < outerTriBary i z} by ext z; simp]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_outerTriBary i)
    have hsub_cl : {z : ℂ | ∀ i : Fin 3, 0 < outerTriBary i z} ⊆ Pout.closedRegion :=
      fun z hz ↦ by
        rw [hPout_cl, ← hbary_reprod z]
        exact (convex_convexHull ℝ ({Pout 0, Pout 1, Pout 2} : Set ℂ)).sum_mem
          (fun i _ ↦ (hz i).le) (hbary_sum z)
          fun i _ ↦ subset_convexHull ℝ _ (by fin_cases i <;> simp)
    refine Subset.trans ?_ (interior_maximal hsub_cl hopen_set)
    rw [hPin_cl]
    refine convexHull_min ?_ (fun a ha b hb u v hu hv huv i ↦ ?_)
    · rintro w (rfl | rfl | rfl) i <;> (rw [hbary_Pin]; split_ifs <;> norm_num)
    · change 0 < outerTriBary i (u • a + v • b)
      rw [show u = 1 - v by linarith, hbary_affine]
      rcases eq_or_lt_of_le hu with rfl | _
      · rw [zero_add] at huv; rw [huv]; linarith [hb i]
      · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (ha i)) (mul_nonneg hv (hb i).le)
  exact ⟨hPout_pos, hPin_pos, hPin_sub_int⟩

/-- **Joint intended-domain non-vacuity of `IsHarmonicGBCFamilyWithHole`**: there exist
positively oriented simple outer and inner planar polygons `Pout, Pin` with `Pin.closedRegion ⊆
Pout.interiorRegion` together with a unique harmonic GBC family `(ϕOut, ϕIn)` satisfying
`IsHarmonicGBCFamilyWithHole Pout Pin ϕOut ϕIn`. -/
theorem exists_positivelyOriented_isHarmonicGBCFamilyWithHole :
    ∃ (Pout Pin : Polygon ℂ 3) (ϕOut ϕIn : Fin 3 → ℂ → ℝ),
      Pout.IsPositivelyOriented ∧ Pin.IsPositivelyOriented ∧
      Pin.closedRegion ⊆ Pout.interiorRegion ∧
      IsHarmonicGBCFamilyWithHole Pout Pin ϕOut ϕIn := by
  obtain ⟨hPout_pos, hPin_pos, hPin_sub_int⟩ := nested_concentricTri_setup
  obtain ⟨ϕOut, ϕIn, hHarm⟩ :=
    exists_isHarmonicGBCFamilyWithHole hPout_pos.isSimple hPin_pos.isSimple hPin_sub_int
  exact ⟨scaledConcentricTri 1, scaledConcentricTri (1 / 2), ϕOut, ϕIn,
    hPout_pos, hPin_pos, hPin_sub_int, hHarm⟩

/-- **Non-vacuity of `IsGBCFamilyWithHole`**: there exist positively oriented outer and inner
planar polygons `Pout, Pin` with `Pin.closedRegion ⊆ Pout.interiorRegion` and a continuous
explicit GBC family `(ϕOut, ϕIn)` satisfying `IsGBCFamilyWithHole Pout Pin ϕOut ϕIn`. -/
theorem exists_positivelyOriented_isGBCFamilyWithHole :
    ∃ (Pout Pin : Polygon ℂ 3) (ϕOut ϕIn : Fin 3 → ℂ → ℝ),
      Pout.IsPositivelyOriented ∧ Pin.IsPositivelyOriented ∧
      Pin.closedRegion ⊆ Pout.interiorRegion ∧
      IsGBCFamilyWithHole Pout Pin ϕOut ϕIn := by
  obtain ⟨Pout, Pin, ϕOut, ϕIn, hPout, hPin, hSub, hHarm⟩ :=
    exists_positivelyOriented_isHarmonicGBCFamilyWithHole
  exact ⟨Pout, Pin, ϕOut, ϕIn, hPout, hPin, hSub, (isHarmonicGBCFamilyWithHole_iff.mp hHarm).1⟩

end HoleWitnesses

end Papers.arxiv_2204_09769
