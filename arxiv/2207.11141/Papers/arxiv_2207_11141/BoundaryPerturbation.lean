module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Celledoni, Helge Glöckner, Jørgen
   Riseth, Alexander Schmeding, "Deep neural networks on diffeomorphism groups for optimal shape
   reparameterization", arXiv:2207.11141 (v2), https://arxiv.org/abs/2207.11141, DOI:
   https://doi.org/10.1007/s10543-023-00989-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.CompactSmoothMap.Diffeomorph
public import Papers.arxiv_2207_11141.CompositionOperators

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Order.IntermediateValue

/-!
# Boundary-Fixing Perturbations of the Identity and Global Displacement Chart

Global displacement chart and perturbation-of-identity theorems for
$\mathrm{Diff}_\partial^{C^m}(\Omega)$ and $\mathrm{Diff}_\partial(\Omega)$ on compact convex
subsets $\Omega \subseteq E$ with dense interior in a real Banach space $E$, proved under
standard Lean axioms.

## Main declarations

* `denseInterior_iff_interior_nonempty`, `uniqueDiffOn_of_denseInterior`,
  `boundaryGlobalChartCm`, `boundaryGlobalChart`, `isEmbedding_boundaryGlobalChartCm`,
  `isOpen_range_boundaryGlobalChartCm`, `isOpenEmbedding_boundaryGlobalChartCm`,
  `isOpenEmbedding_boundaryGlobalChart`.
* `boundaryUnitLipCm`, `boundaryUnitLip`, `isOpen_boundaryUnitLipCm`,
  `boundaryUnitLipCm_eq_lipConst_lt_one`, `boundaryUnitLip_ambient_eq_derivNorm_lt_one`.
* `id_add_maps_bijective`, `ofBoundaryVanishingDerivNormLtOne`, `boundaryUnitLipInvChartCm`,
  `boundaryUnitLipInvChart`, `boundaryUnitLipCm_subset_range_boundaryGlobalChartCm`,
  `boundaryUnitLip_subset_range_boundaryGlobalChart`, `id_add_mem_boundaryFixingDiffCm`,
  `id_add_mem_boundaryFixingDiff`, `boundaryUnitLipCm_nat_open_nhds_and_subset_range`,
  `id_add_mem_boundaryFixingDiff_nat`.
* `derivWithin_pos_of_mem_boundaryFixing_Icc`, `ofIntervalDerivGtNegOne`,
  `mem_range_boundaryGlobalChart_Icc_iff`, `intervalCubicWitness`,
  `boundaryUnitLip_ssubset_range_boundaryGlobalChart_Icc`.

## Source correspondence

* `main.tex` (`arXiv:2207.11141v2`, ,
  lines 428–545, 598–607, 708–710):  (eq. (3.1)), Example 3.0.1
  (lines 457–459),  (eq. (3.2)), Lemma 3.1 (,
  lines 486–489),  (eq. (3.3)),
  (eq. (3.4)),  (eq. (3.5)), and Remark 3.2 (lines 543–545).

## Formalization notes

None.
-/

public noncomputable section

open Filter Function LocallyConvex Real Set Topology
open scoped ContDiff NNReal

namespace Papers.arxiv_2207_11141

section GlobalChart
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ∞} {Ω : Set E}

/-- On compact convex `Ω`, `Ω.Nonempty ∧ closure (interior Ω) = Ω ↔ (interior Ω).Nonempty`. -/
theorem denseInterior_iff_interior_nonempty (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω) :
    (Ω.Nonempty ∧ closure (interior Ω) = Ω) ↔ (interior Ω).Nonempty :=
  ⟨fun ⟨hne, hcl⟩ ↦ by_contra fun hemp ↦
    hne.ne_empty (by rwa [Set.not_nonempty_iff_eq_empty.mp hemp, closure_empty, eq_comm] at hcl),
   fun hΩi ↦ ⟨hΩi.mono interior_subset, Set.closure_interior_eq_of_isCompact_convex hΩc hΩv hΩi⟩⟩

/-- Nonempty compact convex `Ω` with dense interior satisfies `UniqueDiffOn ℝ Ω`. -/
theorem uniqueDiffOn_of_denseInterior (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω)
    (hΩne : Ω.Nonempty) (hΩd : closure (interior Ω) = Ω) : UniqueDiffOn ℝ Ω :=
  uniqueDiffOn_convex hΩv ((denseInterior_iff_interior_nonempty hΩc hΩv).mp ⟨hΩne, hΩd⟩)

/-- The $C^m$ global displacement chart $\kappa(\varphi) = \varphi - \mathrm{id}_\Omega$. -/
def boundaryGlobalChartCm (m : ℕ∞) (Ω : Set E) (φ : CompactBoundaryFixingDiff m Ω) :
    CompactContDiffMap.boundaryVanishingSubmodule m Ω E :=
  ⟨CompactDiffeomorph.kappa φ.1, CompactDiffeomorph.kappa_mem_boundaryVanishing_iff.mpr φ.2⟩

theorem boundaryGlobalChartCm_def (m : ℕ∞) (Ω : Set E) (φ : CompactBoundaryFixingDiff m Ω) :
    boundaryGlobalChartCm m Ω φ = ⟨CompactDiffeomorph.kappa φ.1,
      CompactDiffeomorph.kappa_mem_boundaryVanishing_iff.mpr φ.2⟩ := by rfl

/-- Smooth global displacement chart $\kappa$ on $\mathrm{Diff}_\partial(\Omega)$. -/
abbrev boundaryGlobalChart (Ω : Set E) : CompactBoundaryFixingDiff (⊤ : ℕ∞) Ω →
    CompactContDiffMap.boundaryVanishingSubmodule (⊤ : ℕ∞) Ω E :=
  boundaryGlobalChartCm (⊤ : ℕ∞) Ω

/-- Underlying `CompactContDiffMap` of `boundaryGlobalChartCm m Ω φ`. -/
theorem coe_boundaryGlobalChartCm (φ : CompactBoundaryFixingDiff m Ω) :
    (boundaryGlobalChartCm m Ω φ : CompactContDiffMap m Ω E) = CompactDiffeomorph.kappa φ.1 := by
  rw [boundaryGlobalChartCm_def]

@[simp, grind =] theorem boundaryGlobalChartCm_apply (φ : CompactBoundaryFixingDiff m Ω)
    (x : Ω) :
    (boundaryGlobalChartCm m Ω φ : CompactContDiffMap m Ω E) x = (φ.1 x : E) - x.1 := by
  rw [coe_boundaryGlobalChartCm, CompactDiffeomorph.kappa_apply]

/-- Injectivity of `boundaryGlobalChartCm m Ω`. -/
theorem boundaryGlobalChartCm_injective (m : ℕ∞) (Ω : Set E) :
    Function.Injective (boundaryGlobalChartCm m Ω) :=
  fun _ _ h ↦ Subtype.ext (CompactDiffeomorph.kappa_injective (congrArg Subtype.val h))

@[simp, grind =] theorem boundaryGlobalChartCm_one (m : ℕ∞) (Ω : Set E) :
    boundaryGlobalChartCm m Ω 1 = 0 := Subtype.ext CompactDiffeomorph.kappa_one

/-- Pointwise composition formula for `boundaryGlobalChartCm`. -/
theorem boundaryGlobalChartCm_mul_apply (φ ψ : CompactBoundaryFixingDiff m Ω) (x : Ω) :
    (boundaryGlobalChartCm m Ω (φ * ψ) : CompactContDiffMap m Ω E) x =
      (boundaryGlobalChartCm m Ω ψ : CompactContDiffMap m Ω E) x +
        (boundaryGlobalChartCm m Ω φ : CompactContDiffMap m Ω E) (ψ.1 x) := by
  simp only [coe_boundaryGlobalChartCm]; exact CompactDiffeomorph.kappa_mul_formula φ.1 ψ.1 x

/-- Extension composition formula `(κ(φ * ψ))(x) = (κ ψ)(x) + (κ φ).extend (x + (κ ψ)(x))`. -/
theorem boundaryGlobalChartCm_mul_extend_apply (φ ψ : CompactBoundaryFixingDiff m Ω) (x : Ω) :
    (boundaryGlobalChartCm m Ω (φ * ψ) : CompactContDiffMap m Ω E) x =
      (boundaryGlobalChartCm m Ω ψ : CompactContDiffMap m Ω E) x +
        (boundaryGlobalChartCm m Ω φ : CompactContDiffMap m Ω E).extend
          (x.1 + (boundaryGlobalChartCm m Ω ψ : CompactContDiffMap m Ω E) x) := by
  rw [boundaryGlobalChartCm_mul_apply, show x.1 +
    (boundaryGlobalChartCm m Ω ψ : CompactContDiffMap m Ω E) x = (ψ.1 x : E) by
      rw [boundaryGlobalChartCm_apply]; abel, CompactContDiffMap.extend_coe]

/-- `boundaryGlobalChartCm m Ω` is a topological embedding into $C^m_\partial(\Omega, E)$. -/
theorem isEmbedding_boundaryGlobalChartCm (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) :
    @Topology.IsEmbedding _ _
      (@instTopologicalSpaceSubtype _ _ (CompactDiffeomorph.topology hΩ hΩu))
      (@instTopologicalSpaceSubtype _ _ (CompactContDiffMap.topology hΩ hΩu))
      (boundaryGlobalChartCm m Ω) :=
  let _ := CompactContDiffMap.topology (m := m) (F := E) hΩ hΩu
  let _ := CompactDiffeomorph.topology (m := m) hΩ hΩu
  have hcomp : Topology.IsEmbedding (Subtype.val ∘ boundaryGlobalChartCm m Ω) :=
    (funext coe_boundaryGlobalChartCm :
      Subtype.val ∘ boundaryGlobalChartCm m Ω = CompactDiffeomorph.kappa ∘ Subtype.val) ▸
      (CompactDiffeomorph.isEmbedding_kappa hΩ hΩu).comp Topology.IsEmbedding.subtypeVal
  Topology.IsEmbedding.of_comp
    (Topology.IsInducing.subtypeVal.continuous_iff.mpr hcomp.continuous) continuous_subtype_val
    hcomp

/-- Continuity of `f ↦ derivNorm 1 f.1` on $C^m_\partial(\Omega, E)$ (`1 ≤ m`). -/
theorem continuous_derivNorm_one_on_boundaryVanishingCm (hΩ : IsCompact Ω)
    (hΩu : UniqueDiffOn ℝ Ω) (h1m : (1 : ℕ∞) ≤ m) :
    @Continuous (CompactContDiffMap.boundaryVanishingSubmodule m Ω E) ℝ
      (@instTopologicalSpaceSubtype _ _ (CompactContDiffMap.topology hΩ hΩu)) _
      (fun f ↦ CompactContDiffMap.derivNorm 1 f.1) :=
  let _ := CompactContDiffMap.topology (m := m) (F := E) hΩ hΩu
  (CompactContDiffMap.continuous_derivNorm hΩ hΩu (by simpa using h1m)).comp continuous_subtype_val
end GlobalChart

section UnitLipNeighborhood
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ∞} {Ω : Set E}

/-- Open $0$-neighborhood $\mathcal{U}_1^{C^m}(\Omega)$ (`derivNorm 1 f < 1`). -/
def boundaryUnitLipCm (m : ℕ∞) (Ω : Set E) :
    Set (CompactContDiffMap.boundaryVanishingSubmodule m Ω E) :=
  {f | CompactContDiffMap.derivNorm 1 f.1 < 1}
theorem boundaryUnitLipCm_def (m : ℕ∞) (Ω : Set E) :
    boundaryUnitLipCm m Ω = {f | CompactContDiffMap.derivNorm 1 f.1 < 1} := by rfl
@[simp, grind =] theorem mem_boundaryUnitLipCm_iff
    {f : CompactContDiffMap.boundaryVanishingSubmodule m Ω E} :
    f ∈ boundaryUnitLipCm m Ω ↔ CompactContDiffMap.derivNorm 1 f.1 < 1 := by
  rw [boundaryUnitLipCm_def, Set.mem_ofPred_eq]
/-- Smooth open $0$-neighborhood $\mathcal{U}_1(\Omega)$ in $C^\infty_\partial(\Omega, E)$. -/
abbrev boundaryUnitLip (Ω : Set E) :
    Set (CompactContDiffMap.boundaryVanishingSubmodule (⊤ : ℕ∞) Ω E) :=
  boundaryUnitLipCm (⊤ : ℕ∞) Ω
/-- Zero belongs to `boundaryUnitLipCm m Ω`. -/
theorem zero_mem_boundaryUnitLipCm (m : ℕ∞) (Ω : Set E) :
    (0 : CompactContDiffMap.boundaryVanishingSubmodule m Ω E) ∈ boundaryUnitLipCm m Ω := by simp
/-- `boundaryUnitLipCm m Ω` (`1 ≤ m`) is open and a neighborhood of `0` in $C^m_\partial$. -/
theorem isOpen_boundaryUnitLipCm (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    (h1m : (1 : ℕ∞) ≤ m) :
    @IsOpen _ (@instTopologicalSpaceSubtype _ _ (CompactContDiffMap.topology hΩ hΩu))
        (boundaryUnitLipCm m Ω) ∧
      boundaryUnitLipCm m Ω ∈
        @nhds _ (@instTopologicalSpaceSubtype _ _ (CompactContDiffMap.topology hΩ hΩu)) 0 :=
  let _ := CompactContDiffMap.topology (m := m) (F := E) hΩ hΩu
  have hopen : IsOpen (boundaryUnitLipCm m Ω) :=
    isOpen_Iio.preimage (continuous_derivNorm_one_on_boundaryVanishingCm hΩ hΩu h1m)
  ⟨hopen, hopen.mem_nhds (zero_mem_boundaryUnitLipCm m Ω)⟩
/-- Exact equality `{f | lipConst f.1 < 1} = boundaryUnitLipCm m Ω` (`1 ≤ m`). -/
theorem boundaryUnitLipCm_eq_lipConst_lt_one (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω)
    (hΩd : closure (interior Ω) = Ω) (h1m : (1 : ℕ∞) ≤ m) :
    {f : CompactContDiffMap.boundaryVanishingSubmodule m Ω E | lipConst f.1 < 1} =
      boundaryUnitLipCm m Ω := by
  ext f; simp [lipConst_eq_derivNorm_one_of_dense_interior hΩc hΩv hΩd h1m f.1]
/-- Ambient equality `{f ∈ C^∞_∂ | lipConst f < 1} = {f ∈ C^∞_∂ | derivNorm 1 f < 1}`. -/
theorem boundaryUnitLip_ambient_eq_derivNorm_lt_one (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω)
    (hΩd : closure (interior Ω) = Ω) :
    {f : CompactSmoothMap Ω E | f ∈ CompactContDiffMap.boundaryVanishingSubmodule
        (⊤ : ℕ∞) Ω E ∧ lipConst f < 1} = {f : CompactSmoothMap Ω E |
        f ∈ CompactContDiffMap.boundaryVanishingSubmodule (⊤ : ℕ∞) Ω E ∧
          CompactContDiffMap.derivNorm 1 f < 1} := by
  ext f; simp [lipConst_eq_derivNorm_one_of_dense_interior hΩc hΩv hΩd le_top f]
end UnitLipNeighborhood

section PerturbationOfIdentity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ∞} {Ω : Set E}

/-- Boundary preservation `(id + f.extend) '' frontier Ω = frontier Ω`. -/
theorem image_id_add_frontier_eq (hΩcl : IsClosed Ω) {f : CompactContDiffMap m Ω E}
    (hf_bdry : f ∈ CompactContDiffMap.boundaryVanishingSubmodule m Ω E) :
    (∀ x ∈ frontier Ω, x + f.extend x = x) ∧
      (fun x ↦ x + f.extend x) '' frontier Ω = frontier Ω :=
  have hfr : frontier Ω ⊆ Ω := by rw [frontier, hΩcl.closure_eq]; exact sdiff_subset
  have hfix : ∀ x ∈ frontier Ω, x + f.extend x = x := fun x hx ↦ by
    rw [f.extend_apply_of_mem (hfr hx), hf_bdry ⟨x, hfr hx⟩ hx, add_zero]
  ⟨hfix, (Set.image_congr hfix).trans (Set.image_id _)⟩

/-- Injectivity of `x ↦ x + f.extend x` on `Ω` for `derivNorm 1 f < 1` (`1 ≤ m`). -/
theorem injOn_id_add_of_derivNorm_lt_one (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω)
    (hΩi : (interior Ω).Nonempty) (h1m : (1 : ℕ∞) ≤ m) {f : CompactContDiffMap m Ω E}
    (hf_norm : CompactContDiffMap.derivNorm 1 f < 1) : InjOn (fun x ↦ x + f.extend x) Ω := by
  obtain ⟨K, hK_lt, hlip⟩ := (CompactContDiffMap.derivNorm_one_lt_one_iff_exists_lipschitzOnWith
    hΩc hΩv hΩi h1m f).mp hf_norm
  have hK_lt' : (K : ℝ) < 1 := by exact_mod_cast hK_lt
  intro x hx y hy hxy; have h1 := hlip.norm_sub_le hx hy
  rw [show f.extend x - f.extend y = (x + f.extend x) - (y + f.extend y) - (x - y) by abel,
    sub_eq_zero.mpr hxy, zero_sub, norm_neg] at h1
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - y)]))

/-- Disjointness `(id + f.extend) '' interior Ω ∩ frontier Ω = ∅`. -/
theorem image_id_add_interior_inter_frontier_eq_empty (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω)
    (hΩi : (interior Ω).Nonempty) (h1m : (1 : ℕ∞) ≤ m) {f : CompactContDiffMap m Ω E}
    (hf_bdry : f ∈ CompactContDiffMap.boundaryVanishingSubmodule m Ω E)
    (hf_norm : CompactContDiffMap.derivNorm 1 f < 1) :
    (fun x ↦ x + f.extend x) '' interior Ω ∩ frontier Ω = ∅ := by
  have hfr : frontier Ω ⊆ Ω := by rw [frontier, hΩc.isClosed.closure_eq]; exact sdiff_subset
  ext y; simp only [mem_inter_iff, mem_image, mem_empty_iff_false, iff_false, not_and]
  rintro ⟨x, hxi, rfl⟩ hy_fr
  rw [← injOn_id_add_of_derivNorm_lt_one hΩc hΩv hΩi h1m hf_norm (interior_subset hxi) (hfr hy_fr)
    ((image_id_add_frontier_eq hΩc.isClosed hf_bdry).1 _ hy_fr).symm] at hy_fr
  exact hy_fr.2 hxi

/-- Interior invariance `MapsTo (id + f.extend) (interior Ω) (interior Ω)` via frontier balls. -/
theorem mapsTo_id_add_interior (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω)
    (hΩi : (interior Ω).Nonempty) (h1m : (1 : ℕ∞) ≤ m) {f : CompactContDiffMap m Ω E}
    (hf_bdry : f ∈ CompactContDiffMap.boundaryVanishingSubmodule m Ω E)
    (hf_norm : CompactContDiffMap.derivNorm 1 f < 1) :
    MapsTo (fun x ↦ x + f.extend x) (interior Ω) (interior Ω) := by
  by_cases hsub : Subsingleton E
  · exact fun x hx ↦ by dsimp only; rwa [Subsingleton.elim (x + f.extend x) x]
  · have _ : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    have hfr : frontier Ω ⊆ Ω := by rw [frontier, hΩc.isClosed.closure_eq]; exact sdiff_subset
    obtain ⟨K, hK_lt, hlip⟩ := (CompactContDiffMap.derivNorm_one_lt_one_iff_exists_lipschitzOnWith
      hΩc hΩv hΩi h1m f).mp hf_norm
    have hK_lt' : (K : ℝ) < 1 := by exact_mod_cast hK_lt
    intro x₀ hx₀
    obtain ⟨_, ⟨y₀, hy₀_fr, hy₀_dist⟩, hball⟩ := Set.ball_infDist_frontier_subset_interior hΩc hx₀
    have h1 := hlip.norm_sub_le (interior_subset hx₀) (hfr hy₀_fr)
    rw [f.extend_apply_of_mem (hfr hy₀_fr), hf_bdry ⟨y₀, hfr hy₀_fr⟩ hy₀_fr, sub_zero,
      hy₀_dist] at h1
    apply hball; rw [Metric.mem_ball, dist_eq_norm]; simpa using h1.trans_lt (by nlinarith)

variable [CompleteSpace E]

/-- Complete perturbation-of-identity mapping theorem on compact convex bodies (`1 ≤ m`). -/
theorem id_add_maps_bijective (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω) (hΩi : (interior Ω).Nonempty)
    (h1m : (1 : ℕ∞) ≤ m) {f : CompactContDiffMap m Ω E}
    (hf_bdry : f ∈ CompactContDiffMap.boundaryVanishingSubmodule m Ω E)
    (hf_norm : CompactContDiffMap.derivNorm 1 f < 1) :
    let F : E → E := fun x ↦ x + f.extend x
    InjOn F Ω ∧ (∀ x ∈ frontier Ω, F x = x) ∧ F '' interior Ω = interior Ω ∧
      F '' Ω = Ω ∧ (∀ x ∈ Ω, IsUnit (fderivWithin ℝ F Ω x)) := by
  intro F; have hΩu := uniqueDiffOn_convex hΩv hΩi
  have hF_fr := (image_id_add_frontier_eq hΩc.isClosed hf_bdry).1
  have hF_inj := injOn_id_add_of_derivNorm_lt_one hΩc hΩv hΩi h1m hf_norm
  have hF_int := mapsTo_id_add_interior hΩc hΩv hΩi h1m hf_bdry hf_norm
  have hF_unit : ∀ x ∈ Ω, IsUnit (fderivWithin ℝ F Ω x) := fun x hx ↦ by
    rw [fderivWithin_id_add_eq hΩu h1m f hx]
    have hu := (Units.oneSub (-(fderivWithin ℝ f.extend Ω x)) (by
      rw [norm_neg]; exact (CompactContDiffMap.norm_fderivWithin_le_derivNorm_one hΩc hΩu h1m
        f hx).trans_lt hf_norm)).isUnit
    rw [← ContinuousLinearMap.one_def] at *; simpa [sub_neg_eq_add] using hu
  have hF_maps : MapsTo F Ω Ω := fun x hx ↦ by
    by_cases hxi : x ∈ interior Ω
    · exact interior_subset (hF_int hxi)
    · rw [show F x = x + f.extend x from rfl, hF_fr x ⟨subset_closure hx, hxi⟩]; exact hx
  have hF_open : IsOpen (F '' interior Ω) := by
    rw [isOpen_iff_mem_nhds]; rintro y ⟨x, hx, rfl⟩
    have hst := ((contDiff_id.contDiffOn.add f.contDiffOn_extend).of_le
      (mod_cast h1m : (1 : ℕ∞ω) ≤ (m : ℕ∞ω))).contDiffAt
      (mem_interior_iff_mem_nhds.mp hx) |>.hasStrictFDerivAt_fderiv one_ne_zero
    obtain ⟨u, hu⟩ := hF_unit x (interior_subset hx)
    have hL : HasStrictFDerivAt F (ContinuousLinearEquiv.unitsEquiv ℝ E u : E →L[ℝ] E) x :=
      (show (ContinuousLinearEquiv.unitsEquiv ℝ E u : E →L[ℝ] E) = fderiv ℝ F x from by
        rw [← fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx), ← hu]; rfl) ▸ hst
    rw [← hL.map_nhds_eq_of_equiv]; exact Filter.image_mem_map (isOpen_interior.mem_nhds hx)
  have hF_closed : IsClosed (F '' Ω) := (hΩc.image_of_continuousOn
    (continuous_id.continuousOn.add f.contDiffOn_extend.continuousOn)).isClosed
  have hF_inter : F '' interior Ω = (F '' Ω) ∩ interior Ω :=
    Subset.antisymm (subset_inter (image_mono interior_subset) (image_subset_iff.mpr hF_int))
      fun y ⟨⟨x, hx, hxy⟩, hyi⟩ ↦ ⟨x, by_contra fun hxi ↦ by
        rw [show F x = x + f.extend x from rfl, hF_fr x ⟨subset_closure hx, hxi⟩] at hxy
        exact hxi (hxy ▸ hyi), hxy⟩
  have hF_int_surj : F '' interior Ω = interior Ω :=
    Subset.antisymm (image_subset_iff.mpr hF_int)
      ((Set.isConnected_interior_of_convex hΩv hΩi).isPreconnected.subset_left_of_subset_union
        hF_open hF_closed.isOpen_compl
        (disjoint_compl_right.mono_left (image_mono interior_subset)) (fun z hz ↦ by
          by_cases hzm : z ∈ F '' Ω <;>
            [exact Or.inl (hF_inter ▸ ⟨hzm, hz⟩); exact Or.inr hzm])
        (let ⟨x₀, hx₀⟩ := hΩi; ⟨F x₀, hF_int hx₀, ⟨x₀, hx₀, rfl⟩⟩))
  refine ⟨hF_inj, hF_fr, hF_int_surj, Subset.antisymm (image_subset_iff.mpr hF_maps) ?_, hF_unit⟩
  intro y hy; by_cases hyi : y ∈ interior Ω
  · rw [← hF_int_surj] at hyi; exact image_mono interior_subset hyi
  · exact ⟨y, hy, hF_fr y ⟨subset_closure hy, hyi⟩⟩

/-- Interior surjectivity `(id + f.extend) '' interior Ω = interior Ω` (`1 ≤ m`). -/
theorem image_id_add_interior_eq (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω) (hΩne : Ω.Nonempty)
    (hΩd : closure (interior Ω) = Ω) (h1m : (1 : ℕ∞) ≤ m)
    {f : CompactContDiffMap.boundaryVanishingSubmodule m Ω E} (hf : f ∈ boundaryUnitLipCm m Ω) :
    (fun x ↦ x + f.1.extend x) '' interior Ω = interior Ω :=
  (id_add_maps_bijective hΩc hΩv ((denseInterior_iff_interior_nonempty hΩc hΩv).mp ⟨hΩne, hΩd⟩)
    h1m f.2 (mem_boundaryUnitLipCm_iff.mp hf)).2.2.1

private def diffeomorphOfBijectiveMaps {m : ℕ∞} {Ω : Set E} (hΩc : IsCompact Ω)
    (hΩu : UniqueDiffOn ℝ Ω) (h1m : (1 : ℕ∞) ≤ m) {F : E → E}
    (hF_cd : ContDiffOn ℝ (m : ℕ∞ω) F Ω) (hF_cont : Continuous fun x : Ω ↦ F x.1)
    (hF_inj : InjOn F Ω) (hF_im : F '' Ω = Ω) (hF_unit : ∀ x ∈ Ω, IsUnit (fderivWithin ℝ F Ω x)) :
    { φ : CompactDiffeomorph m Ω // ∀ x : Ω, (φ x : E) = F x.1 } :=
  let e0 : Ω ≃ Ω := Equiv.ofBijective (fun x ↦ ⟨F x.1, hF_im.subset ⟨x.1, x.2, rfl⟩⟩)
    ⟨fun _ _ h ↦ Subtype.ext (hF_inj (Subtype.coe_prop _) (Subtype.coe_prop _)
      (congrArg Subtype.val h)),
     fun y ↦ let ⟨x, hx, hFx⟩ := hF_im.symm.subset y.2; ⟨⟨x, hx⟩, Subtype.ext hFx⟩⟩
  let _ := isCompact_iff_compactSpace.mp hΩc
  let e : Ω ≃ₜ Ω := (Topology.IsInducing.subtypeVal.continuous_iff.mpr hF_cont :
    Continuous e0).homeoOfEquivCompactToT2
  let hcd := CompactContDiffMap.contDiffOn_extend_of_eqOn hF_cd fun _ ↦ rfl
  let hu : ∀ x ∈ Ω, IsUnit (fderivWithin ℝ
      (Function.extend Subtype.val (fun x : Ω ↦ (e x : E)) 0) Ω x) := fun x hx ↦ by
    have hc : EqOn (Function.extend Subtype.val (fun x : Ω ↦ (e x : E)) 0) F Ω := fun y hy ↦ by
      rw [Subtype.val_injective.extend_apply (fun x : Ω ↦ (e x : E)) 0 ⟨y, hy⟩]; rfl
    rw [fderivWithin_congr hc (hc hx)]; exact hF_unit x hx
  ⟨CompactDiffeomorph.ofHomeomorphFDerivWithinIsUnit hΩu h1m e hcd hu, fun x ↦
    congrArg Subtype.val
      (CompactDiffeomorph.ofHomeomorphFDerivWithinIsUnit_apply hΩu h1m e hcd hu x)⟩

private def ofBoundaryVanishingDerivNormLtOneData (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω)
    (hΩi : (interior Ω).Nonempty) (h1m : (1 : ℕ∞) ≤ m) {f : CompactContDiffMap m Ω E}
    (hf_bdry : f ∈ CompactContDiffMap.boundaryVanishingSubmodule m Ω E)
    (hf_norm : CompactContDiffMap.derivNorm 1 f < 1) :
    { φ : CompactDiffeomorph m Ω // ∀ x : Ω, (φ x : E) = x.1 + f x } :=
  let hd := id_add_maps_bijective hΩc hΩv hΩi h1m hf_bdry hf_norm
  let res := diffeomorphOfBijectiveMaps hΩc (uniqueDiffOn_convex hΩv hΩi) h1m
    (contDiff_id.contDiffOn.add f.contDiffOn_extend)
    ((continuous_subtype_val.add f.continuous).congr fun x ↦ by simp)
    hd.1 hd.2.2.2.1 hd.2.2.2.2
  ⟨res.1, fun x ↦ (res.2 x).trans (by simp)⟩

/-- Perturbation-of-identity constructor `x ↦ x + f x` in `CompactDiffeomorph m Ω` (`1 ≤ m`). -/
def ofBoundaryVanishingDerivNormLtOne (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω)
    (hΩi : (interior Ω).Nonempty) (h1m : (1 : ℕ∞) ≤ m) {f : CompactContDiffMap m Ω E}
    (hf_bdry : f ∈ CompactContDiffMap.boundaryVanishingSubmodule m Ω E)
    (hf_norm : CompactContDiffMap.derivNorm 1 f < 1) : CompactDiffeomorph m Ω :=
  (ofBoundaryVanishingDerivNormLtOneData hΩc hΩv hΩi h1m hf_bdry hf_norm).1
@[simp, grind =] theorem ofBoundaryVanishingDerivNormLtOne_apply (hΩc : IsCompact Ω)
    (hΩv : Convex ℝ Ω) (hΩi : (interior Ω).Nonempty) (h1m : (1 : ℕ∞) ≤ m)
    {f : CompactContDiffMap m Ω E}
    (hf_bdry : f ∈ CompactContDiffMap.boundaryVanishingSubmodule m Ω E)
    (hf_norm : CompactContDiffMap.derivNorm 1 f < 1) (x : Ω) :
    (ofBoundaryVanishingDerivNormLtOne hΩc hΩv hΩi h1m hf_bdry hf_norm x : E) = x.1 + f x :=
  (ofBoundaryVanishingDerivNormLtOneData hΩc hΩv hΩi h1m hf_bdry hf_norm).2 x
@[simp, grind =] theorem kappa_ofBoundaryVanishingDerivNormLtOne (hΩc : IsCompact Ω)
    (hΩv : Convex ℝ Ω) (hΩi : (interior Ω).Nonempty) (h1m : (1 : ℕ∞) ≤ m)
    {f : CompactContDiffMap m Ω E}
    (hf_bdry : f ∈ CompactContDiffMap.boundaryVanishingSubmodule m Ω E)
    (hf_norm : CompactContDiffMap.derivNorm 1 f < 1) :
    CompactDiffeomorph.kappa (ofBoundaryVanishingDerivNormLtOne hΩc hΩv hΩi h1m hf_bdry hf_norm) =
      f := by ext x; simp [CompactDiffeomorph.kappa_apply]

/-- Membership of `ofBoundaryVanishingDerivNormLtOne` in `CompactBoundaryFixingDiff m Ω`. -/
theorem ofBoundaryVanishingDerivNormLtOne_mem_boundaryFixing (hΩc : IsCompact Ω)
    (hΩv : Convex ℝ Ω) (hΩi : (interior Ω).Nonempty) (h1m : (1 : ℕ∞) ≤ m)
    {f : CompactContDiffMap m Ω E}
    (hf_bdry : f ∈ CompactContDiffMap.boundaryVanishingSubmodule m Ω E)
    (hf_norm : CompactContDiffMap.derivNorm 1 f < 1) :
    ofBoundaryVanishingDerivNormLtOne hΩc hΩv hΩi h1m hf_bdry hf_norm ∈
      CompactBoundaryFixingDiff m Ω := by
  rw [← CompactDiffeomorph.kappa_mem_boundaryVanishing_iff,
    kappa_ofBoundaryVanishingDerivNormLtOne]; exact hf_bdry

/-- Inverse chart $\kappa^{-1}(f) = \mathrm{id}_\Omega + f$ on `boundaryUnitLipCm m Ω`. -/
def boundaryUnitLipInvChartCm (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω) (hΩne : Ω.Nonempty)
    (hΩd : closure (interior Ω) = Ω) (h1m : (1 : ℕ∞) ≤ m) (f : boundaryUnitLipCm m Ω) :
    CompactBoundaryFixingDiff m Ω :=
  have hΩi := (denseInterior_iff_interior_nonempty hΩc hΩv).mp ⟨hΩne, hΩd⟩
  ⟨ofBoundaryVanishingDerivNormLtOne hΩc hΩv hΩi h1m f.1.2 (mem_boundaryUnitLipCm_iff.mp f.2),
    ofBoundaryVanishingDerivNormLtOne_mem_boundaryFixing hΩc hΩv hΩi h1m f.1.2
      (mem_boundaryUnitLipCm_iff.mp f.2)⟩
theorem boundaryUnitLipInvChartCm_def (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω) (hΩne : Ω.Nonempty)
    (hΩd : closure (interior Ω) = Ω) (h1m : (1 : ℕ∞) ≤ m) (f : boundaryUnitLipCm m Ω) :
    boundaryUnitLipInvChartCm hΩc hΩv hΩne hΩd h1m f =
      ⟨ofBoundaryVanishingDerivNormLtOne hΩc hΩv
        ((denseInterior_iff_interior_nonempty hΩc hΩv).mp ⟨hΩne, hΩd⟩) h1m f.1.2
        (mem_boundaryUnitLipCm_iff.mp f.2),
      ofBoundaryVanishingDerivNormLtOne_mem_boundaryFixing hΩc hΩv
        ((denseInterior_iff_interior_nonempty hΩc hΩv).mp ⟨hΩne, hΩd⟩) h1m f.1.2
        (mem_boundaryUnitLipCm_iff.mp f.2)⟩ := by rfl
/-- Smooth inverse chart $\kappa^{-1}(f) = \mathrm{id}_\Omega + f$ on `boundaryUnitLip Ω`. -/
abbrev boundaryUnitLipInvChart (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω) (hΩne : Ω.Nonempty)
    (hΩd : closure (interior Ω) = Ω) : boundaryUnitLip Ω → CompactBoundaryFixingDiff (⊤ : ℕ∞) Ω :=
  boundaryUnitLipInvChartCm hΩc hΩv hΩne hΩd le_top
@[simp, grind =] theorem boundaryGlobalChartCm_invChart (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω)
    (hΩne : Ω.Nonempty) (hΩd : closure (interior Ω) = Ω) (h1m : (1 : ℕ∞) ≤ m)
    (f : boundaryUnitLipCm m Ω) :
    boundaryGlobalChartCm m Ω (boundaryUnitLipInvChartCm hΩc hΩv hΩne hΩd h1m f) = f.1 := by
  rw [boundaryGlobalChartCm_def, boundaryUnitLipInvChartCm_def]; exact Subtype.ext (by simp)
@[simp, grind =] theorem boundaryUnitLipInvChartCm_apply (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω)
    (hΩne : Ω.Nonempty) (hΩd : closure (interior Ω) = Ω) (h1m : (1 : ℕ∞) ≤ m)
    (f : boundaryUnitLipCm m Ω) (x : Ω) :
    ((boundaryUnitLipInvChartCm hΩc hΩv hΩne hΩd h1m f).1 x : E) = x.1 + f.1.1 x := by
  rw [boundaryUnitLipInvChartCm_def]; simp
/-- Inclusion `boundaryUnitLipCm m Ω ⊆ range (boundaryGlobalChartCm m Ω)` (`1 ≤ m`). -/
theorem boundaryUnitLipCm_subset_range_boundaryGlobalChartCm (hΩc : IsCompact Ω)
    (hΩv : Convex ℝ Ω) (hΩne : Ω.Nonempty) (hΩd : closure (interior Ω) = Ω) (h1m : (1 : ℕ∞) ≤ m) :
    boundaryUnitLipCm m Ω ⊆ Set.range (boundaryGlobalChartCm m Ω) := fun f hf ↦
  ⟨boundaryUnitLipInvChartCm hΩc hΩv hΩne hΩd h1m ⟨f, hf⟩,
    boundaryGlobalChartCm_invChart hΩc hΩv hΩne hΩd h1m ⟨f, hf⟩⟩
/-- Smooth inclusion `boundaryUnitLip Ω ⊆ range (boundaryGlobalChart Ω)`. -/
theorem boundaryUnitLip_subset_range_boundaryGlobalChart (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω)
    (hΩne : Ω.Nonempty) (hΩd : closure (interior Ω) = Ω) :
    boundaryUnitLip Ω ⊆ Set.range (boundaryGlobalChart Ω) :=
  boundaryUnitLipCm_subset_range_boundaryGlobalChartCm hΩc hΩv hΩne hΩd le_top
/-- Unique realization `φ ∈ Diff_∂^{C^m}(Ω)` with `φ = id + f` for `f ∈ boundaryUnitLipCm m Ω`. -/
theorem id_add_mem_boundaryFixingDiffCm (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω) (hΩne : Ω.Nonempty)
    (hΩd : closure (interior Ω) = Ω) (h1m : (1 : ℕ∞) ≤ m)
    {f : CompactContDiffMap.boundaryVanishingSubmodule m Ω E} (hf : f ∈ boundaryUnitLipCm m Ω) :
    ∃! φ : CompactBoundaryFixingDiff m Ω,
      boundaryGlobalChartCm m Ω φ = f ∧ ∀ x : Ω, (φ.1 x : E) = x.1 + f.1 x :=
  ⟨boundaryUnitLipInvChartCm hΩc hΩv hΩne hΩd h1m ⟨f, hf⟩,
    ⟨boundaryGlobalChartCm_invChart hΩc hΩv hΩne hΩd h1m ⟨f, hf⟩,
      boundaryUnitLipInvChartCm_apply hΩc hΩv hΩne hΩd h1m ⟨f, hf⟩⟩, fun _ ⟨hψ, _⟩ ↦
    boundaryGlobalChartCm_injective m Ω
      (hψ.trans (boundaryGlobalChartCm_invChart hΩc hΩv hΩne hΩd h1m ⟨f, hf⟩).symm)⟩
/-- Smooth realization `φ ∈ Diff_∂(Ω)` with `φ = id + f` for `f ∈ boundaryUnitLip Ω`. -/
theorem id_add_mem_boundaryFixingDiff (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω) (hΩne : Ω.Nonempty)
    (hΩd : closure (interior Ω) = Ω)
    {f : CompactContDiffMap.boundaryVanishingSubmodule (⊤ : ℕ∞) Ω E}
    (hf : f ∈ boundaryUnitLip Ω) :
    ∃! φ : CompactBoundaryFixingDiff (⊤ : ℕ∞) Ω,
      boundaryGlobalChart Ω φ = f ∧ ∀ x : Ω, (φ.1 x : E) = x.1 + f.1 x :=
  id_add_mem_boundaryFixingDiffCm hΩc hΩv hΩne hΩd le_top hf
/-- Finite-regularity $C^\ell$ (`1 ≤ ℓ`) open `0`-neighborhood and chart-image inclusion. -/
theorem boundaryUnitLipCm_nat_open_nhds_and_subset_range {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hΩc : IsCompact Ω)
    (hΩv : Convex ℝ Ω) (hΩne : Ω.Nonempty) (hΩd : closure (interior Ω) = Ω) :
    let hΩu := uniqueDiffOn_of_denseInterior hΩc hΩv hΩne hΩd
    @IsOpen _ (@instTopologicalSpaceSubtype _ _ (CompactContDiffMap.topology hΩc hΩu))
        (boundaryUnitLipCm (ℓ : ℕ∞) Ω) ∧
      boundaryUnitLipCm (ℓ : ℕ∞) Ω ∈
        @nhds _ (@instTopologicalSpaceSubtype _ _ (CompactContDiffMap.topology hΩc hΩu)) 0 ∧
      {f : CompactContDiffMap.boundaryVanishingSubmodule (ℓ : ℕ∞) Ω E | lipConst f.1 < 1} =
        boundaryUnitLipCm (ℓ : ℕ∞) Ω ∧
      boundaryUnitLipCm (ℓ : ℕ∞) Ω ⊆ Set.range (boundaryGlobalChartCm (ℓ : ℕ∞) Ω) :=
  have h1ℓ : (1 : ℕ∞) ≤ (ℓ : ℕ∞) := by exact_mod_cast hℓ
  let hΩu := uniqueDiffOn_of_denseInterior hΩc hΩv hΩne hΩd
  ⟨(isOpen_boundaryUnitLipCm hΩc hΩu h1ℓ).1, (isOpen_boundaryUnitLipCm hΩc hΩu h1ℓ).2,
    boundaryUnitLipCm_eq_lipConst_lt_one hΩc hΩv hΩd h1ℓ,
    boundaryUnitLipCm_subset_range_boundaryGlobalChartCm hΩc hΩv hΩne hΩd h1ℓ⟩
/-- Explicit $C^\ell$ diffeomorphism realization `id_Ω + f ∈ Diff_∂^{C^ℓ}(Ω)` (`1 ≤ ℓ`). -/
theorem id_add_mem_boundaryFixingDiff_nat {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hΩc : IsCompact Ω)
    (hΩv : Convex ℝ Ω) (hΩne : Ω.Nonempty) (hΩd : closure (interior Ω) = Ω)
    {f : CompactContDiffMap.boundaryVanishingSubmodule (ℓ : ℕ∞) Ω E} (hf : lipConst f.1 < 1) :
    ∃! φ : CompactBoundaryFixingDiff (ℓ : ℕ∞) Ω,
      boundaryGlobalChartCm (ℓ : ℕ∞) Ω φ = f ∧ ∀ x : Ω, (φ.1 x : E) = x.1 + f.1 x :=
  have h1ℓ : (1 : ℕ∞) ≤ (ℓ : ℕ∞) := by exact_mod_cast hℓ
  id_add_mem_boundaryFixingDiffCm hΩc hΩv hΩne hΩd h1ℓ
    ((boundaryUnitLipCm_eq_lipConst_lt_one hΩc hΩv hΩd h1ℓ) ▸ hf)

/-- Openness of `Set.range (boundaryGlobalChartCm m Ω)` in $C^m_\partial(\Omega, E)$ (`1 ≤ m`). -/
theorem isOpen_range_boundaryGlobalChartCm (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω)
    (hΩne : Ω.Nonempty) (hΩd : closure (interior Ω) = Ω) (h1m : (1 : ℕ∞) ≤ m) :
    let hΩu := uniqueDiffOn_of_denseInterior hΩc hΩv hΩne hΩd
    @IsOpen _ (@instTopologicalSpaceSubtype _ _ (CompactContDiffMap.topology hΩc hΩu))
      (Set.range (boundaryGlobalChartCm m Ω)) := by
  intro hΩu; let _ := CompactContDiffMap.topology (m := m) (F := E) hΩc hΩu
  have _ := CompactContDiffMap.isTopologicalAddGroup (m := m) (F := E) hΩc hΩu
  have hm_ne : (m : ℕ∞ω) ≠ 0 := ne_of_gt (lt_of_lt_of_le (by simp) (mod_cast h1m : (1 : ℕ∞ω) ≤ _))
  rw [isOpen_iff_mem_nhds]; rintro f₀ ⟨φ₀, hf₀⟩
  set C := CompactContDiffMap.derivNorm 1 φ₀.1⁻¹.toCompactContDiffMap; set r := 1 / (C + 1)
  have hC_nn := CompactContDiffMap.derivNorm_nonneg 1 φ₀.1⁻¹.toCompactContDiffMap
  have hU : IsOpen {f : CompactContDiffMap.boundaryVanishingSubmodule m Ω E |
      CompactContDiffMap.derivNorm 1 (f.1 - f₀.1) < r} :=
    isOpen_Iio.preimage <| (CompactContDiffMap.continuous_derivNorm hΩc hΩu
      (by simpa using h1m : ((1 : ℕ) : ℕ∞) ≤ m)).comp
      (continuous_subtype_val.sub continuous_const)
  refine Filter.mem_of_superset (hU.mem_nhds (by simpa using div_pos zero_lt_one (by linarith)))
    fun f hf_U ↦ ?_
  have hmaps : MapsTo φ₀.1⁻¹.toCompactContDiffMap.extend Ω Ω := fun x hx ↦ by
    rw [φ₀.1⁻¹.toCompactContDiffMap.extend_apply_of_mem hx]; exact (φ₀.1⁻¹ ⟨x, hx⟩).2
  let gFun : E → E := (f.1 - f₀.1).extend ∘ φ₀.1⁻¹.toCompactContDiffMap.extend
  let g := CompactContDiffMap.ofContDiffOn gFun
    ((f.1 - f₀.1).contDiffOn_extend.comp φ₀.1⁻¹.contDiffOn_extend_toFun hmaps)
  have hg_apply : ∀ x : Ω, g x = (f.1 - f₀.1) (φ₀.1⁻¹ x) := fun x ↦ by
    change (f.1 - f₀.1).extend (φ₀.1⁻¹.toCompactContDiffMap.extend x.1) = _
    rw [φ₀.1⁻¹.toCompactContDiffMap.extend_coe, CompactDiffeomorph.toCompactContDiffMap_apply,
      (f.1 - f₀.1).extend_coe]
  have hg_bdry : g ∈ CompactContDiffMap.boundaryVanishingSubmodule m Ω E := fun x hx ↦ by
    rw [hg_apply x, (CompactDiffeomorph.boundaryFixingSubgroup m Ω).inv_mem φ₀.2 x hx]
    exact (CompactContDiffMap.boundaryVanishingSubmodule m Ω E).sub_mem f.2 f₀.2 x hx
  have hg_norm : CompactContDiffMap.derivNorm 1 g < 1 := by
    have hle : CompactContDiffMap.derivNorm 1 g ≤
        CompactContDiffMap.derivNorm 1 (f.1 - f₀.1) * C :=
      CompactContDiffMap.derivNorm_le_of_forall_le g
        (mul_nonneg (CompactContDiffMap.derivNorm_nonneg 1 _) hC_nn) fun x hx ↦ by
        have h1 := (f.1 - f₀.1).contDiffOn_extend.differentiableOn hm_ne _ (hmaps hx)
        have h2 := φ₀.1⁻¹.contDiffOn_extend_toFun.differentiableOn hm_ne x hx
        rw [norm_iteratedFDerivWithin_one g.extend (hΩu x hx),
          CompactContDiffMap.fderivWithin_extend_eq_of_eqOn (g := gFun) g (fun _ ↦ rfl) hx,
          (h1.hasFDerivWithinAt.comp x h2.hasFDerivWithinAt hmaps).fderivWithin (hΩu x hx)]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
          (CompactContDiffMap.norm_fderivWithin_le_derivNorm_one hΩc hΩu h1m _ (hmaps hx))
          (CompactContDiffMap.norm_fderivWithin_le_derivNorm_one hΩc hΩu h1m _ hx)
          (norm_nonneg _) (CompactContDiffMap.derivNorm_nonneg 1 _))
    have h1 := mul_le_mul_of_nonneg_left (by linarith : C ≤ C + 1)
      (CompactContDiffMap.derivNorm_nonneg 1 (f.1 - f₀.1))
    have h2 := mul_lt_mul_of_pos_right (hf_U : CompactContDiffMap.derivNorm 1 (f.1 - f₀.1) < r)
      (by linarith : 0 < C + 1)
    have h3 : r * (C + 1) = 1 := by simp only [r]; field_simp [show C + 1 ≠ 0 by linarith]
    linarith
  refine ⟨boundaryUnitLipInvChartCm hΩc hΩv hΩne hΩd h1m ⟨⟨g, hg_bdry⟩, hg_norm⟩ * φ₀, ?_⟩
  apply Subtype.ext; ext x; rw [boundaryGlobalChartCm_mul_apply, hf₀,
    boundaryGlobalChartCm_invChart hΩc hΩv hΩne hΩd h1m ⟨⟨g, hg_bdry⟩, hg_norm⟩]
  change f₀.1 x + g (φ₀.1 x) = f.1 x
  rw [hg_apply (φ₀.1 x), CompactDiffeomorph.inv_apply, φ₀.1.symm_apply_apply]; simp
/-- Global-chart openness, `0`-neighborhood property, and `IsOpenEmbedding` for `m` (`1 ≤ m`). -/
theorem isOpenEmbedding_boundaryGlobalChartCm (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω)
    (hΩne : Ω.Nonempty) (hΩd : closure (interior Ω) = Ω) (h1m : (1 : ℕ∞) ≤ m) :
    let hΩu := uniqueDiffOn_of_denseInterior hΩc hΩv hΩne hΩd
    @IsOpen _ (@instTopologicalSpaceSubtype _ _ (CompactContDiffMap.topology hΩc hΩu))
        (Set.range (boundaryGlobalChartCm m Ω)) ∧
      Set.range (boundaryGlobalChartCm m Ω) ∈
        @nhds _ (@instTopologicalSpaceSubtype _ _ (CompactContDiffMap.topology hΩc hΩu)) 0 ∧
      @Topology.IsOpenEmbedding _ _
        (@instTopologicalSpaceSubtype _ _ (CompactDiffeomorph.topology hΩc hΩu))
        (@instTopologicalSpaceSubtype _ _ (CompactContDiffMap.topology hΩc hΩu))
        (boundaryGlobalChartCm m Ω) :=
  let hΩu := uniqueDiffOn_of_denseInterior hΩc hΩv hΩne hΩd
  let _ := CompactContDiffMap.topology (m := m) (F := E) hΩc hΩu
  let _ := CompactDiffeomorph.topology (m := m) hΩc hΩu
  have hopen := isOpen_range_boundaryGlobalChartCm hΩc hΩv hΩne hΩd h1m
  ⟨hopen, hopen.mem_nhds ⟨1, boundaryGlobalChartCm_one m Ω⟩,
    ⟨isEmbedding_boundaryGlobalChartCm hΩc hΩu, hopen⟩⟩
/-- Smooth global-chart openness, `0`-neighborhood property, and `IsOpenEmbedding`. -/
theorem isOpenEmbedding_boundaryGlobalChart (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω)
    (hΩne : Ω.Nonempty) (hΩd : closure (interior Ω) = Ω) :
    let hΩu := uniqueDiffOn_of_denseInterior hΩc hΩv hΩne hΩd
    @IsOpen _ (@instTopologicalSpaceSubtype _ _ (CompactContDiffMap.topology hΩc hΩu))
        (Set.range (boundaryGlobalChart Ω)) ∧
      Set.range (boundaryGlobalChart Ω) ∈
        @nhds _ (@instTopologicalSpaceSubtype _ _ (CompactContDiffMap.topology hΩc hΩu)) 0 ∧
      @Topology.IsOpenEmbedding _ _
        (@instTopologicalSpaceSubtype _ _ (CompactDiffeomorph.topology hΩc hΩu))
        (@instTopologicalSpaceSubtype _ _ (CompactContDiffMap.topology hΩc hΩu))
        (boundaryGlobalChart Ω) :=
  isOpenEmbedding_boundaryGlobalChartCm hΩc hΩv hΩne hΩd le_top
end PerturbationOfIdentity

section IntervalCriterion
variable {a b : ℝ}

/-- Every `φ ∈ CompactBoundaryFixingDiff ⊤ (Icc a b)` (`a < b`) has `φ' > 0` on `[a, b]`. -/
theorem derivWithin_pos_of_mem_boundaryFixing_Icc (hab : a < b)
    {φ : CompactSmoothDiffeomorph (Icc a b)}
    (hφ : φ ∈ CompactBoundaryFixingDiff (⊤ : ℕ∞) (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    0 < derivWithin φ.toCompactContDiffMap.extend (Icc a b) x := by
  have hΩu := uniqueDiffOn_Icc hab; let F := φ.toCompactContDiffMap.extend
  have hF_cd := φ.contDiffOn_extend_toFun
  have hF_maps : MapsTo F (Icc a b) (Icc a b) := fun z hz ↦ by
    dsimp only [F]; rw [φ.toCompactContDiffMap.extend_apply_of_mem hz]; exact (φ ⟨z, hz⟩).2
  have hGF : EqOn (φ⁻¹.toCompactContDiffMap.extend ∘ F) id (Icc a b) := fun z hz ↦ by
    dsimp only [F, Function.comp_apply, id_eq]
    rw [φ.toCompactContDiffMap.extend_apply_of_mem hz,
      CompactDiffeomorph.toCompactContDiffMap_apply, φ⁻¹.toCompactContDiffMap.extend_coe,
      CompactDiffeomorph.toCompactContDiffMap_apply, CompactDiffeomorph.inv_apply,
      φ.symm_apply_apply]
  have hF_diff : ∀ z ∈ Icc a b, HasDerivWithinAt F (derivWithin F (Icc a b) z) (Icc a b) z :=
    fun z hz ↦ (hF_cd.differentiableOn (by simp) z hz).hasDerivWithinAt
  have hF_ne : ∀ z ∈ Icc a b, derivWithin F (Icc a b) z ≠ 0 := fun z hz ↦
    right_ne_zero_of_mul_eq_one (by
      rw [← ((φ⁻¹.contDiffOn_extend_toFun.differentiableOn (by simp) (F z)
        (hF_maps hz)).hasDerivWithinAt.comp z (hF_diff z hz) hF_maps).derivWithin (hΩu z hz),
        ((hasDerivWithinAt_id z (Icc a b)).congr hGF (hGF hz)).derivWithin (hΩu z hz)])
  have hF_bd : ∀ z (hz : z ∈ Icc a b), z ∈ frontier (Icc a b) → F z = z := fun z hz hfr ↦ by
    dsimp only [F]; rw [φ.toCompactContDiffMap.extend_apply_of_mem hz,
      CompactDiffeomorph.toCompactContDiffMap_apply, hφ ⟨z, hz⟩ hfr]
  obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope F hab hF_cd.continuousOn fun z hz ↦
    ((hF_diff z (Ioo_subset_Icc_self hz)).hasDerivAt
      (Icc_mem_nhds hz.1 hz.2)).differentiableAt.differentiableWithinAt
  have hc_dw : derivWithin F (Icc a b) c = 1 := by
    rw [← ((hF_diff c (Ioo_subset_Icc_self hc)).hasDerivAt (Icc_mem_nhds hc.1 hc.2)).deriv,
      hc_eq, hF_bd b (right_mem_Icc.mpr hab.le) (by rw [frontier_Icc hab.le]; simp),
      hF_bd a (left_mem_Icc.mpr hab.le) (by rw [frontier_Icc hab.le]; simp),
      div_self (sub_ne_zero.mpr hab.ne')]
  by_contra hnot; rcases (convex_Icc a b).isPreconnected.intermediate_value hx
    (Ioo_subset_Icc_self hc) ((contDiffOn_infty_iff_derivWithin hΩu).mp hF_cd).2.continuousOn
    ⟨le_of_not_gt hnot, by linarith⟩ with ⟨z, hz, hz0⟩; exact hF_ne z hz hz0

private def ofIntervalDerivGtNegOneData (hab : a < b) {f : CompactSmoothMap (Icc a b) ℝ}
    (hf_bdry : f ∈ CompactContDiffMap.boundaryVanishingSubmodule (⊤ : ℕ∞) (Icc a b) ℝ)
    (hf_deriv : ∀ x ∈ Icc a b, -1 < derivWithin f.extend (Icc a b) x) :
    { φ : CompactSmoothDiffeomorph (Icc a b) // ∀ x : Icc a b, (φ x : ℝ) = x.1 + f x } :=
  let F : ℝ → ℝ := fun x ↦ x + f.extend x; have hΩu := uniqueDiffOn_Icc hab
  have hF_cd : ContDiffOn ℝ ∞ F (Icc a b) := contDiff_id.contDiffOn.add f.contDiffOn_extend
  have hF_pos : ∀ x ∈ Icc a b, 0 < derivWithin F (Icc a b) x := fun x hx ↦ by
    have hd := ((hasDerivWithinAt_id x (Icc a b)).add
      (f.contDiffOn_extend.differentiableOn (by simp) x hx).hasDerivWithinAt).derivWithin
      (hΩu x hx)
    change derivWithin F (Icc a b) x = _ at hd; rw [hd]; linarith [hf_deriv x hx]
  have hF_mono : StrictMonoOn F (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) hF_cd.continuousOn fun x hx ↦ by
      rw [interior_Icc] at hx; rw [(derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)).symm]
      exact hF_pos x (Ioo_subset_Icc_self hx)
  have hFa : F a = a := by have ha := left_mem_Icc.mpr hab.le; simp [F, f.extend_apply_of_mem ha,
    hf_bdry ⟨a, ha⟩ (by rw [frontier_Icc hab.le]; simp)]
  have hFb : F b = b := by have hb := right_mem_Icc.mpr hab.le; simp [F, f.extend_apply_of_mem hb,
    hf_bdry ⟨b, hb⟩ (by rw [frontier_Icc hab.le]; simp)]
  have hF_maps : MapsTo F (Icc a b) (Icc a b) := fun x hx ↦
    ⟨hFa ▸ hF_mono.monotoneOn (left_mem_Icc.mpr hab.le) hx hx.1,
      hFb ▸ hF_mono.monotoneOn hx (right_mem_Icc.mpr hab.le) hx.2⟩
  let res := diffeomorphOfBijectiveMaps isCompact_Icc hΩu le_top hF_cd
    ((continuous_subtype_val.add f.continuous).congr fun x ↦ by simp [F]) hF_mono.injOn
    (Subset.antisymm hF_maps.image_subset (by
      simpa only [hFa, hFb] using intermediate_value_Icc hab.le hF_cd.continuousOn))
    fun x hx ↦ by
      set c := derivWithin F (Icc a b) x; have hc : c ≠ 0 := (hF_pos x hx).ne'
      have hfd : fderivWithin ℝ F (Icc a b) x = c • ContinuousLinearMap.id ℝ ℝ := by
        apply ContinuousLinearMap.ext; intro v; simpa [smul_eq_mul, mul_comm] using congrArg
          (fun L : ℝ →L[ℝ] ℝ ↦ L v) (((hF_cd.differentiableOn (by simp)) x
            hx).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin (hΩu x hx))
      rw [hfd]; exact ⟨⟨c • ContinuousLinearMap.id ℝ ℝ, c⁻¹ • ContinuousLinearMap.id ℝ ℝ,
        by ext; simp [inv_mul_cancel₀ hc], by ext; simp [mul_inv_cancel₀ hc]⟩, rfl⟩
  ⟨res.1, fun x ↦ (res.2 x).trans (by simp [F])⟩

/-- Construct `x ↦ x + f x` in `CompactSmoothDiffeomorph (Icc a b)` from `f' > -1` on `[a, b]`. -/
def ofIntervalDerivGtNegOne (hab : a < b) {f : CompactSmoothMap (Icc a b) ℝ}
    (hf_bdry : f ∈ CompactContDiffMap.boundaryVanishingSubmodule (⊤ : ℕ∞) (Icc a b) ℝ)
    (hf_deriv : ∀ x ∈ Icc a b, -1 < derivWithin f.extend (Icc a b) x) :
    CompactSmoothDiffeomorph (Icc a b) := (ofIntervalDerivGtNegOneData hab hf_bdry hf_deriv).1
@[simp, grind =] theorem ofIntervalDerivGtNegOne_apply (hab : a < b)
    {f : CompactSmoothMap (Icc a b) ℝ}
    (hf_bdry : f ∈ CompactContDiffMap.boundaryVanishingSubmodule (⊤ : ℕ∞) (Icc a b) ℝ)
    (hf_deriv : ∀ x ∈ Icc a b, -1 < derivWithin f.extend (Icc a b) x) (x : Icc a b) :
    (ofIntervalDerivGtNegOne hab hf_bdry hf_deriv x : ℝ) = x.1 + f x :=
  (ofIntervalDerivGtNegOneData hab hf_bdry hf_deriv).2 x
@[simp, grind =] theorem kappa_ofIntervalDerivGtNegOne (hab : a < b)
    {f : CompactSmoothMap (Icc a b) ℝ}
    (hf_bdry : f ∈ CompactContDiffMap.boundaryVanishingSubmodule (⊤ : ℕ∞) (Icc a b) ℝ)
    (hf_deriv : ∀ x ∈ Icc a b, -1 < derivWithin f.extend (Icc a b) x) :
    CompactDiffeomorph.kappa (ofIntervalDerivGtNegOne hab hf_bdry hf_deriv) = f := by
  ext x; simp [CompactDiffeomorph.kappa_apply]

/-- Membership of `ofIntervalDerivGtNegOne` in `CompactBoundaryFixingDiff ⊤ (Icc a b)`. -/
theorem ofIntervalDerivGtNegOne_mem_boundaryFixing (hab : a < b)
    {f : CompactSmoothMap (Icc a b) ℝ}
    (hf_bdry : f ∈ CompactContDiffMap.boundaryVanishingSubmodule (⊤ : ℕ∞) (Icc a b) ℝ)
    (hf_deriv : ∀ x ∈ Icc a b, -1 < derivWithin f.extend (Icc a b) x) :
    ofIntervalDerivGtNegOne hab hf_bdry hf_deriv ∈
      CompactBoundaryFixingDiff (⊤ : ℕ∞) (Icc a b) := by
  rw [← CompactDiffeomorph.kappa_mem_boundaryVanishing_iff, kappa_ofIntervalDerivGtNegOne]
  exact hf_bdry

/-- Exact characterization of `Set.range (boundaryGlobalChart (Icc a b))` (`a < b`). -/
theorem mem_range_boundaryGlobalChart_Icc_iff (hab : a < b)
    {f : CompactContDiffMap.boundaryVanishingSubmodule (⊤ : ℕ∞) (Icc a b) ℝ} :
    f ∈ Set.range (boundaryGlobalChart (Icc a b)) ↔
      ∀ x ∈ Icc a b, -1 < derivWithin f.1.extend (Icc a b) x := by
  refine ⟨fun ⟨φ, hφ⟩ x hx ↦ ?_, fun hf ↦ ⟨⟨ofIntervalDerivGtNegOne hab f.2 hf,
    ofIntervalDerivGtNegOne_mem_boundaryFixing hab f.2 hf⟩,
    Subtype.ext (kappa_ofIntervalDerivGtNegOne hab f.2 hf)⟩⟩
  have hEq : EqOn φ.1.toCompactContDiffMap.extend (fun y ↦ y + f.1.extend y) (Icc a b) :=
    fun y hy ↦ by
      have hv := congrArg (fun u : CompactSmoothMap (Icc a b) ℝ ↦ u ⟨y, hy⟩)
        (congrArg Subtype.val hφ)
      change (φ.1 ⟨y, hy⟩ : ℝ) - y = f.1 ⟨y, hy⟩ at hv
      dsimp only; rw [φ.1.toCompactContDiffMap.extend_apply_of_mem hy, f.1.extend_apply_of_mem hy,
        CompactDiffeomorph.toCompactContDiffMap_apply]; linarith
  have hsum : HasDerivWithinAt (fun y ↦ y + f.1.extend y) (1 + derivWithin f.1.extend (Icc a b) x)
      (Icc a b) x := (hasDerivWithinAt_id x (Icc a b)).add
    ((f.1.contDiffOn_extend.differentiableOn (by simp) x hx).hasDerivWithinAt)
  have hpos := derivWithin_pos_of_mem_boundaryFixing_Icc hab φ.2 hx
  rw [derivWithin_congr hEq (hEq hx), hsum.derivWithin (uniqueDiffOn_Icc hab x hx)] at hpos
  linarith

/-- Smooth cubic witness $2(x - a)(b - x)^2/(b - a)^2$ in $C^\infty_\partial([a, b], \R)$. -/
def intervalCubicWitness (hab : a < b) :
    CompactContDiffMap.boundaryVanishingSubmodule (⊤ : ℕ∞) (Icc a b) ℝ :=
  ⟨CompactContDiffMap.ofContDiff (fun x ↦ 2 * (x - a) * (b - x) ^ 2 / (b - a) ^ 2) (by fun_prop),
  fun x hx ↦ by
    rw [frontier_Icc hab.le] at hx; rcases hx with hxa | hxb
    · change 2 * (x.1 - a) * (b - x.1) ^ 2 / (b - a) ^ 2 = 0; simp [hxa]
    · change 2 * (x.1 - a) * (b - x.1) ^ 2 / (b - a) ^ 2 = 0; simp [mem_singleton_iff.mp hxb]⟩
@[simp, grind =] theorem intervalCubicWitness_apply (hab : a < b) (x : Icc a b) :
    (intervalCubicWitness hab : CompactSmoothMap (Icc a b) ℝ) x =
      2 * (x.1 - a) * (b - x.1) ^ 2 / (b - a) ^ 2 := by rfl

private lemma derivWithin_intervalCubicWitness (hab : a < b) {x : ℝ} (hx : x ∈ Icc a b) :
    derivWithin (intervalCubicWitness hab).1.extend (Icc a b) x =
      2 * (b - x) * (b + 2 * a - 3 * x) / (b - a) ^ 2 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * (t - a)) (2 * (1 - 0)) x :=
    ((hasDerivAt_id x).sub (hasDerivAt_const x a)).const_mul 2
  have h2 : HasDerivAt (fun t : ℝ ↦ (b - t) ^ 2) (↑(2 : ℕ) * (b - x) ^ (2 - 1) * (0 - 1)) x :=
    ((hasDerivAt_const x b).sub (hasDerivAt_id x)).pow 2
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * (t - a) * (b - t) ^ 2)
      (2 * (b - x) * (b + 2 * a - 3 * x)) x := by convert h1.mul h2 using 1; ring
  have hEq : EqOn (intervalCubicWitness hab).1.extend
      (fun t ↦ 2 * (t - a) * (b - t) ^ 2 / (b - a) ^ 2) (Icc a b) := fun y hy ↦ by
    rw [(intervalCubicWitness hab).1.extend_apply_of_mem hy, intervalCubicWitness_apply]
  rw [derivWithin_congr hEq (hEq hx)]
  exact (hnum.div_const ((b - a) ^ 2)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x hx)

/-- On `[a, b]` (`a < b`), `intervalCubicWitness hab` satisfies `f'(x) ≥ -2/3 > -1` everywhere. -/
theorem intervalCubicWitness_deriv_gt_neg_one (hab : a < b) :
    ∀ x ∈ Icc a b, -1 < derivWithin (intervalCubicWitness hab).1.extend (Icc a b) x := by
  intro x hx; rw [derivWithin_intervalCubicWitness hab hx]
  have : 2 * (b - x) * (b + 2 * a - 3 * x) / (b - a) ^ 2 + 2 / 3 =
      6 * ((x - a) / (b - a) - 2 / 3) ^ 2 := by field_simp [sub_ne_zero.mpr hab.ne']; ring
  linarith [sq_nonneg ((x - a) / (b - a) - 2 / 3)]

/-- Exact supremum norm `derivNorm 1 (intervalCubicWitness hab).1 = 2` (`a < b`). -/
theorem derivNorm_one_intervalCubicWitness (hab : a < b) :
    CompactContDiffMap.derivNorm 1 (intervalCubicWitness hab).1 = 2 := by
  have hΩu := uniqueDiffOn_Icc hab; have hba := sub_ne_zero.mpr hab.ne'
  refine le_antisymm (CompactContDiffMap.derivNorm_le_of_forall_le _ (by norm_num) fun x hx ↦ ?_)
    ?_
  · rw [norm_iteratedFDerivWithin_one _ (hΩu x hx), ← norm_derivWithin_eq_norm_fderivWithin,
      derivWithin_intervalCubicWitness hab hx, Real.norm_eq_abs, abs_le]
    set u : ℝ := (x - a) / (b - a)
    have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hab).le
    have hu1 : u ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hx.2 a)
    rw [show 2 * (b - x) * (b + 2 * a - 3 * x) / (b - a) ^ 2 = 6 * (u - 2 / 3) ^ 2 - 2 / 3 by
      dsimp only [u]; field_simp [hba]; ring]
    have : 2 - (6 * (u - 2 / 3) ^ 2 - 2 / 3) = 2 * u * (4 - 3 * u) := by ring
    exact ⟨by nlinarith [sq_nonneg (u - 2 / 3)],
      by linarith [mul_nonneg (by linarith : 0 ≤ 2 * u) (by linarith : 0 ≤ 4 - 3 * u)]⟩
  · have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
    have hle := CompactContDiffMap.norm_fderivWithin_le_derivNorm_one isCompact_Icc hΩu le_top
      (intervalCubicWitness hab).1 ha
    rw [← norm_derivWithin_eq_norm_fderivWithin, derivWithin_intervalCubicWitness hab ha,
      Real.norm_eq_abs, show 2 * (b - a) * (b + 2 * a - 3 * a) / (b - a) ^ 2 = 2 by
        field_simp [hba]; ring] at hle
    norm_num at hle; exact hle

/-- Strict inclusion $\mathcal{U}_1([a, b]) \subsetneq \kappa(\mathrm{Diff}_\partial([a, b]))$. -/
theorem boundaryUnitLip_ssubset_range_boundaryGlobalChart_Icc (hab : a < b) :
    boundaryUnitLip (Icc a b) ⊂ Set.range (boundaryGlobalChart (Icc a b)) := by
  have hd : closure (interior (Icc a b)) = Icc a b := by rw [interior_Icc, closure_Ioo hab.ne]
  refine ssubset_iff_subset_ne.mpr ⟨boundaryUnitLipCm_subset_range_boundaryGlobalChartCm
    isCompact_Icc (convex_Icc a b) ⟨a, left_mem_Icc.mpr hab.le⟩ hd le_top, fun hEq ↦ ?_⟩
  have hmem := (mem_range_boundaryGlobalChart_Icc_iff hab).mpr
    (intervalCubicWitness_deriv_gt_neg_one hab)
  have hnot : intervalCubicWitness hab ∉ boundaryUnitLip (Icc a b) := by
    rw [mem_boundaryUnitLipCm_iff, derivNorm_one_intervalCubicWitness hab]; norm_num
  exact hnot (hEq ▸ hmem)
end IntervalCriterion
end Papers.arxiv_2207_11141
