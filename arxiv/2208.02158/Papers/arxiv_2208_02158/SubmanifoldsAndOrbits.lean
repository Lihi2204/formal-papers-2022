module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Boumuki, "An example of a domain
   in a complex flag manifold", arXiv:2208.02158 (v1), https://arxiv.org/abs/2208.02158. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Papers.arxiv_2208_02158.Algebra
public import Papers.arxiv_2208_02158.Decomposition
public import Papers.arxiv_2208_02158.FlagManifolds
public import Papers.arxiv_2208_02158.LieGroups
public import Papers.arxiv_2208_02158.RealForm
public import Papers.arxiv_2208_02158.SimplyConnected
public import TauCeti.Analysis.Complex.CoordinateRealification
public import TauCeti.Geometry.Manifold.AnalyticSubmanifold.Basic
public import TauCeti.Geometry.Manifold.AnalyticSubmanifold.Complex

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Continuous
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Complex and Real Submanifolds `Z`, Open Domain `D`, and Orbit Identifications

This module establishes the holomorphic group action of $G_\mathbb{C} = Sp(2, \mathbb{C})$ on
the complex flag manifold $X = G_\mathbb{C} / B$, constructs the compact orbit
$Z = S \cdot o \subset X$ and the open domain $D = G \cdot o \subset X$, proves the set and
fiber inclusions `(c3)`, `(v)`, and `(c2)`, establishes the homogeneous homeomorphisms `(ii)`
and `(iii)`, and proves the complex and real analytic submanifold and dimension results for `Z`,
`D`, and `X = G_\mathbb{C} / B` from Nobutaka Boumuki, *An example of a domain in a complex flag
manifold* (`arXiv:2208.02158v1`, Section 1 and Example 1), under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2208.02158».contMDiff_nBVec`,
  `Papers.«arxiv-2208.02158».contMDiff_quotientB_mk`,
  `Papers.«arxiv-2208.02158».isSubmersion_quotientB_mk`,
  `Papers.«arxiv-2208.02158».instContMDiffSMulSp2CQuotientB`: holomorphicity of the natural
  quotient projection and joint holomorphic action of `Sp(2, ℂ)` on `Sp(2, ℂ) / B`.
- `Papers.«arxiv-2208.02158».Z`, `Papers.«arxiv-2208.02158».D`: orbits of `S` and `G = Sp(1, 1)`
  through `originX : Sp2C ⧸ B`.
- `Papers.«arxiv-2208.02158».Z_subset_D`,
  `Papers.«arxiv-2208.02158».Z_subset_Q_quotient_eq_preimage_Pr`,
  `Papers.«arxiv-2208.02158».Z_contained_in_fiber_Pr`: conditions `(c3)`, `(v)`, and `(c2)`.
- `Papers.«arxiv-2208.02158».zHomeomorphQuotientS`,
  `Papers.«arxiv-2208.02158».zHomeomorphCircleProdSU2Quotient`,
  `Papers.«arxiv-2208.02158».isMAnalyticSubmanifold_complex_Z`,
  `Papers.«arxiv-2208.02158».isMAnalyticSubmanifold_real_Z`: topological, homogeneous, and
  analytic submanifold characterizations `(ii)` for `Z` (`dim_ℂ Z = 1`, `dim_ℝ Z = 2`).
- `Papers.«arxiv-2208.02158».isOpen_D`, `Papers.«arxiv-2208.02158».dHomeomorphQuotientG`,
  `Papers.«arxiv-2208.02158».isMAnalyticSubmanifold_complex_D`,
  `Papers.«arxiv-2208.02158».isMAnalyticSubmanifold_real_D`,
  `Papers.«arxiv-2208.02158».isMAnalyticSubmanifold_real_quotientB`: domain openness,
  homogeneous homeomorphism `(iii)`, and real dimension `dim_ℝ D = 8 = dim_ℝ (G_ℂ / B)`.
-/

public section

namespace Papers.arxiv_2208_02158

open Filter Matrix Set Function Topology
open scoped ContDiff Manifold Pointwise

/-! ### Part 1: Holomorphic quotient submersion and holomorphic action of `Sp2C` on `Sp2C ⧸ B` -/

theorem contMDiff_nBVec (r : ℕ∞ω) :
    ContMDiff 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 10 → ℂ) r nBVec := by
  let ι : (Fin 10 → ℂ) →ₗ[ℂ] (Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 → ℂ) :=
    { toFun := fun u i j ↦ (sp2CEquiv.symm u : Mat4) i j
      map_add' := fun u₁ u₂ ↦ by
        ext i j
        exact congrArg (fun X : sp2C ↦ (X : Mat4) i j) (sp2CEquiv.symm.map_add u₁ u₂)
      map_smul' := fun c u ↦ by
        ext i j
        exact congrArg (fun X : sp2C ↦ (X : Mat4) i j) (sp2CEquiv.symm.map_smul c u) }
  have hι_inj : Injective ι := fun u₁ u₂ h ↦ sp2CEquiv.symm.injective <| Subtype.ext <| by
    ext i j; exact congrFun (congrFun h i) j
  obtain ⟨L, hL⟩ := ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot_of_injective hι_inj)
  let CL : (Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 → ℂ) →L[ℂ] (Fin 10 → ℂ) := L.toContinuousLinearMap
  intro v₀
  let h₀ : Sp2C := nBVec v₀
  let U : Set (Fin 4 → ℂ) := {v | (1 + ((h₀⁻¹ * nBVec v : Sp2C) : Mat4)).det ≠ 0}
  have hentry_all : ∀ (x : Sp2C) i j,
      ContDiff ℂ r (fun v : Fin 4 → ℂ ↦ ((x * nBVec v : Sp2C) : Mat4) i j) := by
    intro x i j
    have hmul : (fun v : Fin 4 → ℂ ↦ ((x * nBVec v : Sp2C) : Mat4) i j) =
        fun v ↦ ∑ k : Fin 2 ⊕ Fin 2, (x : Mat4) i k * (nBVec v : Mat4) k j := by
      ext v; simp [Submonoid.coe_mul, Matrix.mul_apply]
    rw [hmul]
    exact ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_coe_nBVec_entry k j r)
  have hdet_cont : Continuous (fun v : Fin 4 → ℂ ↦
      (1 + ((h₀⁻¹ * nBVec v : Sp2C) : Mat4)).det) :=
    Continuous.matrix_det <| continuous_const.add <| continuous_matrix fun i j ↦
      (hentry_all h₀⁻¹ i j).continuous
  have hU_open : IsOpen U := isOpen_ne.preimage hdet_cont
  have hv₀U : v₀ ∈ U := by
    change (1 + ((h₀⁻¹ * h₀ : Sp2C) : Mat4)).det ≠ 0
    rw [inv_mul_cancel]
    exact det_one_add_one
  let C : (Fin 4 → ℂ) → (Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 → ℂ) :=
    fun v i j ↦ cayleyInv ((h₀⁻¹ * nBVec v : Sp2C) : Mat4) i j
  have hC_diff : ContDiffOn ℂ r C U := by
    have hinv := contDiffOn_cayleyInv_entry
      (f := fun v ↦ ((h₀⁻¹ * nBVec v : Sp2C) : Mat4)) (s := U)
      (fun i j ↦ (hentry_all h₀⁻¹ i j).contDiffOn) fun _ hv ↦ hv
    exact contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ hinv i j
  let u : (Fin 4 → ℂ) → (Fin 10 → ℂ) := fun v ↦ CL (C v)
  have hu_diff : ContDiffOn ℂ r u U := CL.contDiff.comp_contDiffOn hC_diff
  have hu_prop : ∀ v ∈ U,
      u v ∈ cayleyOpenSp2C ∧ h₀ * cayleySp2CFun (u v) = nBVec v := by
    intro v hv
    let g : Sp2C := h₀⁻¹ * nBVec v
    have hg_det : (1 + (g : Mat4)).det ≠ 0 := hv
    let X : sp2C := ⟨cayleyInv (g : Mat4), cayleyInv_mem_sp2C hg_det⟩
    have hCu : C v = ι (sp2CEquiv X) := by
      ext i j
      change cayleyInv (g : Mat4) i j = (sp2CEquiv.symm (sp2CEquiv X) : Mat4) i j
      rw [LinearEquiv.symm_apply_apply]
    have hu_eq : u v = sp2CEquiv X := by
      change L (C v) = sp2CEquiv X
      rw [hCu]
      exact DFunLike.congr_fun hL (sp2CEquiv X)
    have hsp_eq : (sp2CEquiv.symm (u v) : Mat4) = cayleyInv (g : Mat4) := by
      rw [hu_eq, LinearEquiv.symm_apply_apply]
    have hu_open : u v ∈ cayleyOpenSp2C := by
      rw [mem_cayleyOpenSp2C_iff, hsp_eq]
      exact det_one_sub_cayleyInv_ne_zero hg_det
    refine ⟨hu_open, Subtype.ext ?_⟩
    rw [Submonoid.coe_mul, coe_cayleySp2CFun hu_open, hsp_eq, cayleyMat_cayleyInv hg_det]
    change (h₀ : Mat4) * (g : Mat4) = (nBVec v : Mat4)
    rw [← Submonoid.coe_mul]
    simp [g]
  have hcomp : ContMDiffOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 10 → ℂ) r
      (fun v ↦ h₀ * cayleySp2CFun (u v)) U :=
    (contMDiff_const.mul (contMDiff_id (I := 𝓘(ℂ, Fin 10 → ℂ)))).comp_contMDiffOn
      ((contMDiffOn_cayleySp2CFun r).comp hu_diff.contMDiffOn fun v hv ↦ (hu_prop v hv).1)
  refine (hcomp.contMDiffAt (hU_open.mem_nhds hv₀U)).congr_of_eventuallyEq ?_
  filter_upwards [hU_open.mem_nhds hv₀U] with v hv
  exact (hu_prop v hv).2.symm

theorem contMDiff_quotientB_mk (r : ℕ∞ω) :
    ContMDiff 𝓘(ℂ, Fin 10 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) r (QuotientGroup.mk : Sp2C → Sp2C ⧸ B) := by
  intro g₀
  let π : Sp2C → Sp2C ⧸ B := QuotientGroup.mk
  let U : Set Sp2C := {g | g₀⁻¹ * g ∈ bigCellB}
  have hmul_mdiff : ContMDiff 𝓘(ℂ, Fin 10 → ℂ) 𝓘(ℂ, Fin 10 → ℂ) r (fun g : Sp2C ↦ g₀⁻¹ * g) :=
    contMDiff_const.mul contMDiff_id
  have hU_open : IsOpen U := isOpen_bigCellB.preimage hmul_mdiff.continuous
  have hg₀U : g₀ ∈ U := by
    change g₀⁻¹ * g₀ ∈ bigCellB
    rw [inv_mul_cancel]
    exact one_mem_bigCellB
  have hU_cell : ∀ g ∈ U, π g ∈ (bruhatChartB g₀).source := by
    intro g hg
    rw [bruhatChartB_source, mem_cellSetB_mk_iff]
    exact hg
  let f : Sp2C → Fin 4 → ℂ := fun g ↦ bigCellBVecMat ((g₀⁻¹ * g : Sp2C) : Mat4)
  have hentry_mdiff : ∀ i j,
      ContMDiff 𝓘(ℂ, Fin 10 → ℂ) 𝓘(ℂ, ℂ) r (fun g : Sp2C ↦ ((g₀⁻¹ * g : Sp2C) : Mat4) i j) :=
    fun i j ↦ (contMDiff_sp2C_entry r i j).comp hmul_mdiff
  let e := chartAt (Fin 10 → ℂ) g₀
  let s : Set (Fin 10 → ℂ) := e.target ∩ e.symm ⁻¹' U
  have hs_open : IsOpen s :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hU_open
  have hs_mem : e g₀ ∈ s := ⟨e.map_source (mem_chart_source _ g₀), by
    rw [mem_preimage, e.left_inv (mem_chart_source _ g₀)]; exact hg₀U⟩
  have hf_on_chart : ContDiffOn ℂ r (f ∘ e.symm) s := by
    have hentry_chart : ∀ i j,
        ContDiffOn ℂ r (fun v ↦ ((g₀⁻¹ * e.symm v : Sp2C) : Mat4) i j) s := by
      intro i j
      have hc := (hentry_mdiff i j).contMDiffOn (s := U)
      have hc' : ContMDiffOn 𝓘(ℂ, Fin 10 → ℂ) 𝓘(ℂ, ℂ) r
          ((fun g : Sp2C ↦ ((g₀⁻¹ * g : Sp2C) : Mat4) i j) ∘ e.symm) s := by
        refine hc.comp ?_ (fun _ hv ↦ hv.2)
        exact (contMDiffOn_chart_symm (H := Fin 10 → ℂ) (x := g₀)).mono inter_subset_left
      exact contMDiffOn_iff_contDiffOn.mp hc'
    refine contDiffOn_bigCellBVec_entries hentry_chart fun v hv ↦ ?_
    exact mem_bigCellB_iff.mp hv.2
  have hf_at : ContMDiffAt 𝓘(ℂ, Fin 10 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) r f g₀ := by
    rw [contMDiffAt_iff_source]
    have h1 : ContMDiffAt 𝓘(ℂ, Fin 10 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) r (f ∘ e.symm) (e g₀) :=
      (hf_on_chart.contDiffAt (hs_open.mem_nhds hs_mem)).contMDiffAt
    simpa [extChartAt, e] using h1.contMDiffWithinAt
  have hsymm_on : ContMDiffOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) r (bruhatChartB g₀).symm univ := by
    simpa [bruhatChartB_target] using
      contMDiffOn_symm_of_mem_maximalAtlas (bruhatChartB_mem_maximalAtlas g₀ r)
  have hcomp : ContMDiffAt 𝓘(ℂ, Fin 10 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) r
      ((bruhatChartB g₀).symm ∘ f) g₀ :=
    (hsymm_on.contMDiffAt Filter.univ_mem).comp g₀ hf_at
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hU_open.mem_nhds hg₀U] with g hg
  simp only [Function.comp_apply, f]
  rw [← bruhatChartB_mk_apply_of_mem g₀ g hg]
  exact ((bruhatChartB g₀).left_inv (hU_cell g hg)).symm

theorem mdifferentiable_quotientB_mk :
    MDifferentiable 𝓘(ℂ, Fin 10 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) (QuotientGroup.mk : Sp2C → Sp2C ⧸ B) :=
  (contMDiff_quotientB_mk 1).mdifferentiable one_ne_zero

theorem isSubmersion_quotientB_mk :
    Manifold.IsSubmersion 𝓘(ℂ, Fin 10 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ω
      (QuotientGroup.mk : Sp2C → Sp2C ⧸ B) := by
  let π : Sp2C → Sp2C ⧸ B := QuotientGroup.mk
  refine ((contMDiff_quotientB_mk ω).mdifferentiable (by simp)
    |>.isSubmersionOfComplement_of_surjective_mfderiv le_top fun g₀ ↦ ?_).isSubmersion
  let s : (Sp2C ⧸ B) → Sp2C := fun x ↦ g₀ * nBVec (bruhatChartB g₀ x)
  have hx₀ : π g₀ ∈ (bruhatChartB g₀).source := by
    rw [bruhatChartB_source]; exact mem_cellSetB_self g₀
  have hs_mdiff : MDifferentiableAt 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 10 → ℂ) s (π g₀) := by
    have hchart : ContMDiffOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ω
        (bruhatChartB g₀) (bruhatChartB g₀).source :=
      contMDiffOn_of_mem_maximalAtlas (bruhatChartB_mem_maximalAtlas g₀ ω)
    have hcomp : ContMDiffOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 10 → ℂ) ω s (bruhatChartB g₀).source :=
      (contMDiff_const.mul (contMDiff_nBVec ω)).comp_contMDiffOn hchart
    exact (hcomp.contMDiffAt ((bruhatChartB g₀).open_source.mem_nhds hx₀)).mdifferentiableAt
      (by simp)
  have hs_apply : s (π g₀) = g₀ := by
    simp [s, π, bruhatChartB_self_eq_zero, nBVec_zero, mul_one]
  have h_ev : (π ∘ s) =ᶠ[𝓝 (π g₀)] id := by
    filter_upwards [(bruhatChartB g₀).open_source.mem_nhds hx₀] with y hy
    have hlinv := (bruhatChartB g₀).left_inv hy
    simpa [Function.comp_apply, s, π, bruhatChartB_symm_apply] using hlinv
  intro v
  refine ⟨mfderiv 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 10 → ℂ) s (π g₀) v, ?_⟩
  have hcomp := mfderiv_comp_apply_of_eq (I := 𝓘(ℂ, Fin 4 → ℂ)) (I' := 𝓘(ℂ, Fin 10 → ℂ))
    (I'' := 𝓘(ℂ, Fin 4 → ℂ)) (f := s) (g := π) (x := π g₀) (y := g₀)
    (mdifferentiable_quotientB_mk g₀) hs_mdiff hs_apply v
  have hev_v := DFunLike.congr_fun
    (h_ev.mfderiv_eq (I := 𝓘(ℂ, Fin 4 → ℂ)) (I' := 𝓘(ℂ, Fin 4 → ℂ))) v
  rw [mfderiv_id, ContinuousLinearMap.comp_id] at hev_v
  have hpt : id (π g₀) = (π ∘ s) (π g₀) := by simp [hs_apply]
  exact eq_of_heq ((heq_of_eq hcomp.symm).trans
    ((heq_of_eq hev_v).trans (TauCeti.heq_tangentSpaceCast hpt v)))

scoped instance instContMDiffSMulSp2CQuotientB (r : ℕ∞ω) :
    ContMDiffSMul 𝓘(ℂ, Fin 10 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) r Sp2C (Sp2C ⧸ B) where
  contMDiff_smul := by
    intro ⟨g₀, x₀⟩
    let h₀ : Sp2C := Quotient.out x₀
    let sec : (Sp2C ⧸ B) → Sp2C := fun x ↦ h₀ * nBVec (bruhatChartB h₀ x)
    have hx₀ : x₀ ∈ (bruhatChartB h₀).source := by
      rw [bruhatChartB_source, ← QuotientGroup.out_eq' x₀]
      exact mem_cellSetB_self h₀
    have hchart : ContMDiffOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) r
        (bruhatChartB h₀) (bruhatChartB h₀).source :=
      contMDiffOn_of_mem_maximalAtlas (bruhatChartB_mem_maximalAtlas h₀ r)
    have hsec_at : ContMDiffAt 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 10 → ℂ) r sec x₀ :=
      ((contMDiff_const.mul (contMDiff_nBVec r)).comp_contMDiffOn hchart).contMDiffAt
        ((bruhatChartB h₀).open_source.mem_nhds hx₀)
    have hsec_snd : ContMDiffAt (𝓘(ℂ, Fin 10 → ℂ).prod 𝓘(ℂ, Fin 4 → ℂ)) 𝓘(ℂ, Fin 10 → ℂ) r
        (fun p : Sp2C × (Sp2C ⧸ B) ↦ sec p.2) (g₀, x₀) :=
      ContMDiffAt.comp (f := Prod.snd) (g := sec) (g₀, x₀) hsec_at
        (contMDiffAt_snd (I := 𝓘(ℂ, Fin 10 → ℂ)) (J := 𝓘(ℂ, Fin 4 → ℂ)))
    have hact_at : ContMDiffAt (𝓘(ℂ, Fin 10 → ℂ).prod 𝓘(ℂ, Fin 4 → ℂ)) 𝓘(ℂ, Fin 4 → ℂ) r
        (fun p : Sp2C × (Sp2C ⧸ B) ↦ (QuotientGroup.mk (p.1 * sec p.2) : Sp2C ⧸ B)) (g₀, x₀) :=
      ContMDiffAt.comp (f := fun p : Sp2C × (Sp2C ⧸ B) ↦ p.1 * sec p.2) (g := QuotientGroup.mk)
        (g₀, x₀) (contMDiff_quotientB_mk r).contMDiffAt (contMDiffAt_fst.mul hsec_snd)
    refine hact_at.congr_of_eventuallyEq ?_
    have h_nhds : (Set.univ ×ˢ (bruhatChartB h₀).source) ∈ 𝓝 (g₀, x₀) :=
      prod_mem_nhds Filter.univ_mem ((bruhatChartB h₀).open_source.mem_nhds hx₀)
    filter_upwards [h_nhds] with ⟨g, x⟩ ⟨_, hx⟩
    have hx_eq : ((sec x : Sp2C) : Sp2C ⧸ B) = x := by
      simpa [sec, bruhatChartB_symm_apply] using (bruhatChartB h₀).left_inv hx
    conv_lhs => rw [← hx_eq]
    rfl

scoped instance instContMDiffSMulRealSp2CQuotientB (r : ℕ∞ω) :
    ContMDiffSMul 𝓘(ℝ, Fin 10 → ℂ) 𝓘(ℝ, Fin 4 → ℂ) r Sp2C (Sp2C ⧸ B) where
  contMDiff_smul := by
    have h := ((instContMDiffSMulSp2CQuotientB r).contMDiff_smul).restrictScalars ℝ
    rwa [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars,
      modelWithCornersSelf_restrictScalars] at h

scoped instance instContMDiffSMulGQuotientB (r : ℕ∞ω) :
    ContMDiffSMul 𝓘(ℝ, Fin 10 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) r ↥G (Sp2C ⧸ B) :=
  MulAction.contMDiffSMul_compHom (I := 𝓘(ℝ, Fin 10 → ℂ)) (I' := 𝓘(ℝ, Fin 4 → ℂ))
    (f := G.subtype) (contMDiff_G_incl r)

theorem mdifferentiable_smul_quotientB :
    MDifferentiable (𝓘(ℂ, Fin 10 → ℂ).prod 𝓘(ℂ, Fin 4 → ℂ)) 𝓘(ℂ, Fin 4 → ℂ)
      (fun p : Sp2C × (Sp2C ⧸ B) ↦ p.1 • p.2) :=
  (contMDiff_smul (I := 𝓘(ℂ, Fin 10 → ℂ)) (I' := 𝓘(ℂ, Fin 4 → ℂ)) (n := ω)).mdifferentiable
    (by simp)

/-! ### Part 2: Orbits `Z` and `D` and inclusion/fiber claims `(c3)`, `(v)`, `(c2)` -/

/-- The compact orbit $Z = S \cdot o \subset Sp(2, \mathbb{C}) / B$. -/
noncomputable def Z : Set (Sp2C ⧸ B) :=
  MulAction.orbit S originX

/-- The open orbit $D = G \cdot o \subset Sp(2, \mathbb{C}) / B$. -/
def D : Set (Sp2C ⧸ B) :=
  MulAction.orbit G originX

theorem mem_Z_iff {x : Sp2C ⧸ B} :
    x ∈ Z ↔ ∃ s ∈ S, (s : Sp2C ⧸ B) = x := by
  rw [Z, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨s, hs⟩, rfl⟩
    exact ⟨s, hs, (smul_originX s).symm⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨⟨s, hs⟩, smul_originX s⟩

theorem Z_eq_image_S :
    Z = (QuotientGroup.mk : Sp2C → Sp2C ⧸ B) '' (S : Set Sp2C) := by
  ext x; exact mem_Z_iff

theorem originX_mem_Z : originX ∈ Z := by
  rw [Z]; exact MulAction.mem_orbit_self originX

theorem mem_D_iff {x : Sp2C ⧸ B} :
    x ∈ D ↔ ∃ g ∈ G, (g : Sp2C ⧸ B) = x := by
  rw [D, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩
    exact ⟨g, hg, (smul_originX g).symm⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨⟨g, hg⟩, smul_originX g⟩

theorem D_eq_image_G :
    D = (QuotientGroup.mk : Sp2C → Sp2C ⧸ B) '' (G : Set Sp2C) := by
  ext x; exact mem_D_iff

theorem originX_mem_D : originX ∈ D := by
  rw [D]; exact MulAction.mem_orbit_self originX

theorem smul_mem_D_of_mem_G {g : Sp2C} (hg : g ∈ G) {x : Sp2C ⧸ B} (hx : x ∈ D) :
    g • x ∈ D := by
  obtain ⟨h, hh, rfl⟩ := mem_D_iff.mp hx
  exact mem_D_iff.mpr ⟨g * h, G.mul_mem hg hh, rfl⟩

/-- Condition `(c3)`: $Z \subset D$. -/
theorem Z_subset_D : Z ⊆ D := by
  intro x hx
  obtain ⟨s, hs, rfl⟩ := mem_Z_iff.mp hx
  exact mem_D_iff.mpr ⟨s, S_le_G hs, rfl⟩

theorem Z_subset_image_Q :
    Z ⊆ (QuotientGroup.mk : Sp2C → Sp2C ⧸ B) '' (Q : Set Sp2C) := by
  rw [Z_eq_image_S]
  exact Set.image_mono S_le_Q

/-- Condition `(v)`: $Z = SB / B \subset Q / B = \Pr^{-1}(o)$. -/
theorem Z_subset_Q_quotient_eq_preimage_Pr :
    Z ⊆ (QuotientGroup.mk : Sp2C → Sp2C ⧸ B) '' (Q : Set Sp2C) ∧
      (QuotientGroup.mk : Sp2C → Sp2C ⧸ B) '' (Q : Set Sp2C) = Pr ⁻¹' {Pr originX} :=
  ⟨Z_subset_image_Q, by rw [Pr_originX, preimage_Pr_originQ]⟩

theorem Pr_eq_originQ_of_mem_Z {z : Sp2C ⧸ B} (hz : z ∈ Z) : Pr z = Pr originX := by
  have hz' := Z_subset_image_Q hz
  rw [← preimage_Pr_originQ, mem_preimage, mem_singleton_iff] at hz'
  rw [hz', Pr_originX]

/-- Condition `(c2)`: $Z$ is contained in a fiber of `Pr`. -/
theorem Z_contained_in_fiber_Pr : ∃ y : Sp2C ⧸ Q, Z ⊆ Pr ⁻¹' {y} :=
  ⟨Pr originX, fun _ hz ↦ Pr_eq_originQ_of_mem_Z hz⟩

/-! ### Part 3: Topology, homogeneous quotient `(ii)`, and analytic submanifold structure on `Z` -/

theorem isCompact_Z : IsCompact Z := by
  rw [Z_eq_image_S]
  exact isCompact_S.image QuotientGroup.continuous_mk

theorem isClosed_Z : IsClosed Z :=
  isCompact_Z.isClosed

theorem isPathConnected_Z : IsPathConnected Z := by
  have hZ : Z = (fun s : ↥S ↦ (s.1 : Sp2C ⧸ B)) '' univ := by
    ext x; simp [mem_Z_iff]
  rw [hZ]
  exact isPathConnected_univ.image (QuotientGroup.continuous_mk.comp continuous_subtype_val)

theorem isConnected_Z : IsConnected Z :=
  isPathConnected_Z.isConnected

scoped instance compactSpace_Z : CompactSpace ↥Z :=
  isCompact_iff_compactSpace.mp isCompact_Z

scoped instance pathConnectedSpace_Z : PathConnectedSpace ↥Z :=
  isPathConnected_iff_pathConnectedSpace.mp isPathConnected_Z

scoped instance connectedSpace_Z : ConnectedSpace ↥Z :=
  inferInstance

theorem stabilizer_S_originX :
    MulAction.stabilizer ↥S originX = B.subgroupOf S := by
  ext ⟨s, hs⟩
  change ((⟨s, hs⟩ : ↥S) • originX = originX) ↔ s ∈ B
  rw [Subgroup.smul_def, smul_originX, originX_eq_mk_one, QuotientGroup.eq, mul_one,
    Subgroup.inv_mem_iff]

/-- Topological group isomorphism `B.subgroupOf S ≃ₜ* U(1) × U(1)`. -/
noncomputable def bSubgroupOfSContinuousMulEquiv :
    ↥(B.subgroupOf S) ≃ₜ* Circle × Circle :=
  let hEq : ↥(B.subgroupOf S) ≃* ↥(S ⊓ B) :=
    { toFun := fun s ↦ ⟨s.1.1, ⟨s.1.2, s.2⟩⟩
      invFun := fun s ↦ ⟨⟨s.1, s.2.1⟩, s.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let hTop : ↥(B.subgroupOf S) ≃ₜ ↥(S ⊓ B) :=
    { toEquiv := hEq.toEquiv
      continuous_toFun := continuous_induced_rng.mpr
        ((continuous_subtype_val : Continuous (fun s : ↥S ↦ (s : Sp2C))).comp
          (continuous_subtype_val : Continuous (fun s : ↥(B.subgroupOf S) ↦ (s : ↥S))))
      continuous_invFun := continuous_induced_rng.mpr
        (continuous_induced_rng.mpr continuous_subtype_val) }
  { toEquiv := (hEq.trans sInfBContinuousMulEquiv.toMulEquiv).toEquiv
    map_mul' := (hEq.trans sInfBContinuousMulEquiv.toMulEquiv).map_mul'
    continuous_toFun := sInfBContinuousMulEquiv.continuous_toFun.comp hTop.continuous
    continuous_invFun := hTop.symm.continuous.comp sInfBContinuousMulEquiv.continuous_invFun }

/-- Homogeneous homeomorphism `(ii)`: $Z \cong S / (S \cap B)$. -/
noncomputable def zHomeomorphQuotientS : ↥Z ≃ₜ (↥S ⧸ B.subgroupOf S) := by
  let H := MulAction.stabilizer ↥S originX
  let e₁ : ↥Z ≃ ↥S ⧸ H := MulAction.orbitEquivQuotientStabilizer ↥S originX
  have hrel : ∀ a b : ↥S, (QuotientGroup.leftRel H) a b ↔
      (QuotientGroup.leftRel (B.subgroupOf S)) a b := fun a b ↦ by
    simp only [QuotientGroup.leftRel_apply, H, stabilizer_S_originX]
  let e₂ : ↥S ⧸ H ≃ ↥S ⧸ B.subgroupOf S := Quotient.congrRight hrel
  let fEquiv : ↥S ⧸ B.subgroupOf S ≃ ↥Z := (e₁.trans e₂).symm
  have hcont : Continuous fEquiv := by
    rw [(QuotientGroup.isQuotientMap_mk (B.subgroupOf S)).continuous_iff]
    refine Continuous.subtype_mk ?_ _
    refine (QuotientGroup.continuous_mk.comp continuous_subtype_val).congr fun s ↦ ?_
    change (s.1 : Sp2C ⧸ B) =
      ((e₁.symm (e₂.symm (QuotientGroup.mk s : ↥S ⧸ B.subgroupOf S)) : ↥Z) : Sp2C ⧸ B)
    have hq : e₂.symm (QuotientGroup.mk s : ↥S ⧸ B.subgroupOf S) =
        (QuotientGroup.mk s : ↥S ⧸ H) := rfl
    rw [hq]
    change (s.1 : Sp2C ⧸ B) =
      (((MulAction.orbitEquivQuotientStabilizer ↥S originX).symm (s : ↥S ⧸ H) : ↥Z) : Sp2C ⧸ B)
    rw [MulAction.orbitEquivQuotientStabilizer_symm_apply]
    exact (smul_originX s.1).symm
  have : CompactSpace (↥S ⧸ B.subgroupOf S) :=
    QuotientGroup.mk_surjective.compactSpace QuotientGroup.continuous_mk
  exact (hcont.homeoOfEquivCompactToT2).symm

private lemma t2Space_quotient_of_isClosed_subgroup {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] {H : Subgroup Γ} (hH : IsClosed (H : Set Γ)) :
    T2Space (Γ ⧸ H) := by
  rw [t2_iff_isClosed_diagonal]
  let π : Γ → Γ ⧸ H := QuotientGroup.mk
  have hπ : IsOpenQuotientMap (Prod.map π π) :=
    QuotientGroup.isOpenQuotientMap_mk.prodMap QuotientGroup.isOpenQuotientMap_mk
  rw [← hπ.isQuotientMap.isCoinducing.isClosed_preimage]
  have hpre : Prod.map π π ⁻¹' diagonal (Γ ⧸ H) = {p : Γ × Γ | p.1⁻¹ * p.2 ∈ H} := by
    ext ⟨g₁, g₂⟩; simp [π, mem_diagonal_iff, QuotientGroup.eq]
  rw [hpre]
  exact hH.preimage ((continuous_fst.inv).mul continuous_snd)

/-- Homogeneous homeomorphism `(ii)`: $Z \cong (U(1) \times SU(2)) / (B \cap S)$. -/
noncomputable def zHomeomorphCircleProdSU2Quotient :
    ↥Z ≃ₜ ((Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ) ⧸
      (B.subgroupOf S).map sContinuousMulEquiv.toMonoidHom) := by
  let K := B.subgroupOf S
  let φ := sContinuousMulEquiv
  let K' := K.map φ.toMonoidHom
  let e : ↥S ⧸ K ≃ (Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ) ⧸ K' :=
    Quotient.congr φ.toEquiv fun a b ↦ by
      simp only [QuotientGroup.leftRel_apply, K']
      constructor
      · intro hab
        exact ⟨a⁻¹ * b, hab, by simp⟩
      · rintro ⟨x, hxK, hEq⟩
        have hEq' : φ (a⁻¹ * b) = φ x := by
          rw [map_mul, map_inv]
          exact hEq.symm
        rwa [φ.injective hEq']
  have he_cont : Continuous e := by
    rw [(QuotientGroup.isQuotientMap_mk K).continuous_iff]
    exact QuotientGroup.continuous_mk.comp φ.continuous
  have : CompactSpace (↥S ⧸ K) :=
    QuotientGroup.mk_surjective.compactSpace QuotientGroup.continuous_mk
  have hK' : IsClosed (K' : Set (Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ)) := by
    have hK : IsClosed (K : Set ↥S) := isClosed_B.preimage continuous_subtype_val
    have himg : (K' : Set (Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ)) = φ.symm ⁻¹' K := by
      ext p
      constructor
      · rintro ⟨s, hs, hEq⟩
        change φ.symm p ∈ K
        rw [← hEq]
        change φ.symm (φ s) ∈ K
        rw [φ.symm_apply_apply]
        exact hs
      · intro hp
        exact ⟨φ.symm p, hp, φ.apply_symm_apply p⟩
    rw [himg]
    exact hK.preimage φ.symm.continuous
  have : T2Space ((Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ) ⧸ K') :=
    t2Space_quotient_of_isClosed_subgroup hK'
  exact zHomeomorphQuotientS.trans he_cont.homeoOfEquivCompactToT2

theorem Z_eq_sl2Q_orbit :
    Z = (QuotientGroup.mk : Sp2C → Sp2C ⧸ B) '' (sl2QHom.range : Set Sp2C) := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, rfl⟩ := mem_Z_iff.mp hx
    obtain ⟨a, Y, hmat⟩ := mem_S_iff.mp hs
    let Y' : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
      ⟨Y.1, (Matrix.mem_specialUnitaryGroup_iff.mp Y.2).2⟩
    let t : Sp2C := torusHom (a, 1)
    have hts : s = sl2QHom Y' * t := by
      ext1
      rw [Submonoid.coe_mul, coe_sl2QHom_apply, coe_torusHom_apply]
      have htmat : Matrix.diagonal
          (Sum.elim ![(a : ℂ), ((1 : Circle) : ℂ)] ![(a : ℂ)⁻¹, ((1 : Circle) : ℂ)⁻¹]) =
          blockDiagSymp (Matrix.diagonal ![(a : ℂ), (a : ℂ)⁻¹]) 1 := by
        ext i j
        rcases i with c | c <;> rcases j with d | d <;> fin_cases c <;> fin_cases d <;>
          simp [blockDiagSymp_apply]
      rw [htmat, blockDiagSymp_mul, one_mul, mul_one, hmat]
    have htB : t ∈ B := (mem_G_inf_B_iff.mpr ⟨a, 1, coe_torusHom_apply (a, 1)⟩).2
    refine ⟨sl2QHom Y', ⟨Y', rfl⟩, ?_⟩
    rw [hts]
    exact (QuotientGroup.eq.mpr (by simpa using htB)).symm
  · rintro ⟨g, ⟨M, rfl⟩, rfl⟩
    obtain ⟨U, b, hb01, hM⟩ := exists_su2_mul_upper2 M
    have hmul : sl2QHom M = sHom (1, U) * sl2QHom b := by
      ext1
      rw [Submonoid.coe_mul, coe_sl2QHom_apply, coe_sHom_apply, coe_sl2QHom_apply,
        blockDiagSymp_mul, Circle.coe_one, inv_one, ← hM]
      congr 1
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hsS : sHom (1, U) ∈ S := S_eq_sHom_range ▸ ⟨(1, U), rfl⟩
    have hbB : sl2QHom b ∈ B := by
      rw [mem_B_iff_blocks, coe_sl2QHom_apply]
      refine ⟨?_, by simp [blockDiagSymp_apply]⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.toBlocks₁₂, blockDiagSymp_apply, hb01]
    exact mem_Z_iff.mpr ⟨sHom (1, U), hsS, by
      rw [hmul]; exact QuotientGroup.eq.mpr (by simpa using hbB)⟩

private lemma bruhatChartB_sl2Q_inter_Z (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    bruhatChartB (sl2QHom M) '' (Z ∩ (bruhatChartB (sl2QHom M)).source) =
      {v : Fin 4 → ℂ | v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0} := by
  ext v
  constructor
  · rintro ⟨z, ⟨hzZ, hzsrc⟩, rfl⟩
    set w := bruhatChartB (sl2QHom M) z
    have hzw : ((sl2QHom M * nBVec w : Sp2C) : Sp2C ⧸ B) = z := by
      simpa [w, bruhatChartB_symm_apply] using (bruhatChartB (sl2QHom M)).left_inv hzsrc
    rw [Z_eq_sl2Q_orbit] at hzZ
    obtain ⟨g, ⟨N, rfl⟩, hgz⟩ := hzZ
    have hmemB : (sl2QHom N)⁻¹ * (sl2QHom M * nBVec w) ∈ B :=
      QuotientGroup.eq.mp (hgz.trans hzw.symm)
    have hmemQ : nBVec w ∈ Q := by
      have hmul : nBVec w = (sl2QHom M)⁻¹ * sl2QHom N *
          ((sl2QHom N)⁻¹ * (sl2QHom M * nBVec w)) := by group
      rw [hmul]
      exact Q.mul_mem (Q.mul_mem (Q.inv_mem (sl2QHom_mem_Q M)) (sl2QHom_mem_Q N)) (B_le_Q hmemB)
    have hnQ_mem : nQ (w 0) (w 1) (w 2) ∈ Q := by
      have hnB_eq : nBVec w = nQ (w 0) (w 1) (w 2) * eQ (w 3) :=
        Subtype.ext (by rw [nBVec_apply, coe_nB, Submonoid.coe_mul])
      have heQ_mem : eQ (w 3) ∈ Q := eQ_mem_Q (w 3)
      have hmul : nQ (w 0) (w 1) (w 2) = nBVec w * (eQ (w 3))⁻¹ := by
        rw [hnB_eq, mul_inv_cancel_right]
      rw [hmul]
      exact Q.mul_mem hmemQ (Q.inv_mem heQ_mem)
    obtain ⟨h02, h12, h32⟩ := mem_Q_iff_entries.mp hnQ_mem
    have hw0 : w 0 = 0 := by
      simpa [coe_nQ, Matrix.fromBlocks_multiply] using h32
    have hw2 : w 2 = 0 := by
      simpa [coe_nQ, Matrix.fromBlocks_multiply, hw0] using h12
    have hw1 : w 1 = 0 := by
      simpa [coe_nQ, Matrix.fromBlocks_multiply, hw0, hw2] using h02
    exact ⟨hw0, hw1, hw2⟩
  · rintro ⟨hv0, hv1, hv2⟩
    let Nmat : Matrix (Fin 2) (Fin 2) ℂ := !![1, v 3; 0, 1]
    let N : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
      ⟨Nmat, by rw [Matrix.det_fin_two_of]; simp⟩
    have heQ : (nBVec v : Mat4) = (sl2QHom N : Mat4) := by
      rw [nBVec_apply, coe_nB, coe_nQ, coe_eQ, hv0, hv1, hv2, coe_sl2QHom_apply]
      ext i j
      rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
        simp [N, Nmat, blockDiagSymp_apply, Matrix.fromBlocks_multiply]
    have hsub : sl2QHom N = nBVec v := Subtype.ext heQ.symm
    have hz_mem : ((sl2QHom (M * N) : Sp2C) : Sp2C ⧸ B) ∈ Z := by
      rw [Z_eq_sl2Q_orbit]
      exact ⟨sl2QHom (M * N), ⟨M * N, rfl⟩, rfl⟩
    have hz_src : ((sl2QHom (M * N) : Sp2C) : Sp2C ⧸ B) ∈ (bruhatChartB (sl2QHom M)).source := by
      rw [bruhatChartB_source, mem_cellSetB_mk_iff, map_mul, inv_mul_cancel_left, hsub]
      exact nBVec_mem_bigCellB v
    refine ⟨((sl2QHom (M * N) : Sp2C) : Sp2C ⧸ B), ⟨hz_mem, hz_src⟩, ?_⟩
    have hchart : (bruhatChartB (sl2QHom M)).symm v = ((sl2QHom (M * N) : Sp2C) : Sp2C ⧸ B) := by
      rw [bruhatChartB_symm_apply, ← hsub, map_mul]
    rw [← hchart]
    exact (bruhatChartB (sl2QHom M)).right_inv (by rw [bruhatChartB_target]; exact mem_univ v)

theorem isMAnalyticSubmanifold_complex_Z :
    TauCeti.IsMAnalyticSubmanifold 𝓘(ℂ, Fin 4 → ℂ)
      (ContinuousLinearEquiv.refl ℂ (Fin 4 → ℂ)) 1 Z := by
  rw [TauCeti.isMAnalyticSubmanifold_iff_exists_mem_maximalAtlas]
  refine ⟨⟨originX, originX_mem_Z⟩, fun z hz ↦ ?_⟩
  rw [Z_eq_sl2Q_orbit] at hz
  obtain ⟨_, ⟨M, rfl⟩, rfl⟩ := hz
  refine ⟨bruhatChartB (sl2QHom M), bruhatChartB_mem_maximalAtlas (sl2QHom M) ω,
    by rw [bruhatChartB_source]; exact mem_cellSetB_self _, univ, isOpen_univ, mem_univ _, ?_⟩
  have himg : (ContinuousLinearEquiv.refl ℂ (Fin 4 → ℂ) ∘
      (bruhatChartB (sl2QHom M)).extend 𝓘(ℂ, Fin 4 → ℂ)) ''
        (Z ∩ (bruhatChartB (sl2QHom M)).source) =
      {v : Fin 4 → ℂ | v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0} := by
    have hcoe : (ContinuousLinearEquiv.refl ℂ (Fin 4 → ℂ) ∘
        (bruhatChartB (sl2QHom M)).extend 𝓘(ℂ, Fin 4 → ℂ)) = bruhatChartB (sl2QHom M) := by
      ext x k
      rw [Function.comp_apply, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe]
      rfl
    rw [hcoe, bruhatChartB_sl2Q_inter_Z]
  rw [univ_inter, himg]
  have hcoord : TauCeti.IsAnalyticSubmanifold (𝕜 := ℂ) (n := 4) 1
      {y : Fin 4 → ℂ | ∀ i : Fin 4, 1 ≤ i.val → y i = 0} :=
    TauCeti.isAnalyticSubmanifold_coordSubspace (by decide)
  have hswap := hcoord.preimage_comp_equiv (Equiv.swap (0 : Fin 4) (3 : Fin 4))
  have h0' : Equiv.swap (0 : Fin 4) 3 0 = 3 := Equiv.swap_apply_left 0 3
  have h3' : Equiv.swap (0 : Fin 4) 3 3 = 0 := Equiv.swap_apply_right 0 3
  have h1' : Equiv.swap (0 : Fin 4) 3 1 = 1 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have h2' : Equiv.swap (0 : Fin 4) 3 2 = 2 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have heq : (fun x : Fin 4 → ℂ ↦ x ∘ Equiv.swap (0 : Fin 4) (3 : Fin 4)) ⁻¹'
      {y : Fin 4 → ℂ | ∀ i : Fin 4, 1 ≤ i.val → y i = 0} =
      {v : Fin 4 → ℂ | v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply]
    constructor
    · intro h
      exact ⟨by simpa [h3'] using h 3 (by decide),
        by simpa [h1'] using h 1 (by decide),
        by simpa [h2'] using h 2 (by decide)⟩
    · rintro ⟨hv0, hv1, hv2⟩ i hi
      fin_cases i
      · exact False.elim (Nat.not_succ_le_zero 0 hi)
      · simpa [h1'] using hv1
      · simpa [h2'] using hv2
      · simpa [h3'] using hv0
  rwa [heq] at hswap

theorem isMAnalyticSubmanifold_real_Z :
    TauCeti.IsMAnalyticSubmanifold 𝓘(ℝ, Fin 4 → ℂ) (TauCeti.complexPiEquivRealPi 4) 2 Z := by
  simpa using isMAnalyticSubmanifold_complex_Z.real_of_complex (TauCeti.complexPiEquivRealPi 4)

/-! ### Part 4: Open domain `D`, homogeneous quotient `(iii)`, and dimensions -/

theorem isPathConnected_D : IsPathConnected D := by
  have hD : D = (fun g : ↥G ↦ (g.1 : Sp2C ⧸ B)) '' univ := by
    ext x; simp [mem_D_iff]
  rw [hD]
  exact isPathConnected_univ.image (QuotientGroup.continuous_mk.comp continuous_subtype_val)

theorem isConnected_D : IsConnected D :=
  isPathConnected_D.isConnected

scoped instance pathConnectedSpace_D : PathConnectedSpace ↥D :=
  isPathConnected_iff_pathConnectedSpace.mp isPathConnected_D

scoped instance connectedSpace_D : ConnectedSpace ↥D :=
  inferInstance

private noncomputable def secMat (z : Fin 4 → ℂ) : Mat4 :=
  let c₀ : ℂ := (2⁻¹ : ℂ) * z 0
  let c₁ : ℂ := (2⁻¹ : ℂ) * z 1
  let c₂ : ℂ := (2⁻¹ : ℂ) * z 2
  let c₃ : ℂ := (2⁻¹ : ℂ) * z 3
  Matrix.of fun i j ↦ match i, j with
    | .inl 0, .inl 1 => c₀
    | .inl 1, .inl 0 => star c₀
    | .inr 0, .inr 1 => -star c₀
    | .inr 1, .inr 0 => -c₀
    | .inl 0, .inr 0 => c₁
    | .inl 0, .inr 1 => c₂
    | .inl 1, .inr 0 => c₂
    | .inl 1, .inr 1 => c₃
    | .inr 0, .inl 0 => -star c₁
    | .inr 0, .inl 1 => star c₂
    | .inr 1, .inl 0 => star c₂
    | .inr 1, .inl 1 => -star c₃
    | _, _ => 0

private lemma secMat_zero : secMat 0 = 0 := by
  ext i j
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;> simp [secMat]

private lemma secMat_add (z₁ z₂ : Fin 4 → ℂ) : secMat (z₁ + z₂) = secMat z₁ + secMat z₂ := by
  ext i j
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [secMat] <;> ring

private lemma secMat_smul (r : ℝ) (z : Fin 4 → ℂ) : secMat (r • z) = (r : ℂ) • secMat z := by
  ext i j
  have hstar (w : ℂ) : star ((r : ℂ) * w) = (r : ℂ) * star w := by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [secMat, Complex.real_smul, hstar] <;> ring

private lemma secMat_mem_sp2C (z : Fin 4 → ℂ) : secMat z ∈ sp2C := by
  rw [Matrix.mem_symplecticLieAlgebra_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp [secMat]

private lemma secMat_mem_gReal (z : Fin 4 → ℂ) :
    (RestrictScalars.addEquiv ℝ ℂ sp2C).symm ⟨secMat z, secMat_mem_sp2C z⟩ ∈ gReal := by
  rw [mem_gReal_iff]
  change (secMat z)ᴴ * K11 + K11 * secMat z = 0
  have hk00 : K11 (.inl 0) (.inl 0) = 1 := K11_apply_zero_zero
  have hk11 : K11 (.inl 1) (.inl 1) = -1 := K11_apply_one_one
  have hk22 : K11 (.inr 0) (.inr 0) = 1 := K11_apply_two_two
  have hk33 : K11 (.inr 1) (.inr 1) = -1 := K11_apply_three_three
  have h2 : ((starRingEnd ℂ) (2 : ℂ))⁻¹ = (2⁻¹ : ℂ) := by
    rw [map_ofNat]
  ext i j
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [secMat, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      hk00, hk11, hk22, hk33, h2]

private noncomputable def sec8CLM : (Fin 4 → ℂ) →L[ℝ] (Fin 10 → ℝ) :=
  let f : (Fin 4 → ℂ) →ₗ[ℝ] gReal :=
    { toFun := fun z ↦ ⟨(RestrictScalars.addEquiv ℝ ℂ sp2C).symm
        ⟨secMat z, secMat_mem_sp2C z⟩, secMat_mem_gReal z⟩
      map_add' := fun z₁ z₂ ↦ Subtype.ext <| by
        apply (RestrictScalars.addEquiv ℝ ℂ sp2C).injective
        change (⟨secMat (z₁ + z₂), secMat_mem_sp2C (z₁ + z₂)⟩ : sp2C) =
          ⟨secMat z₁, secMat_mem_sp2C z₁⟩ + ⟨secMat z₂, secMat_mem_sp2C z₂⟩
        exact Subtype.ext (secMat_add z₁ z₂)
      map_smul' := fun r z ↦ Subtype.ext <| by
        apply (RestrictScalars.addEquiv ℝ ℂ sp2C).injective
        change (RestrictScalars.addEquiv ℝ ℂ sp2C)
            ((RestrictScalars.addEquiv ℝ ℂ sp2C).symm ⟨secMat (r • z), secMat_mem_sp2C (r • z)⟩) =
          (RestrictScalars.addEquiv ℝ ℂ sp2C)
            (r • (RestrictScalars.addEquiv ℝ ℂ sp2C).symm ⟨secMat z, secMat_mem_sp2C z⟩)
        rw [RestrictScalars.addEquiv_map_smul, AddEquiv.apply_symm_apply,
          AddEquiv.apply_symm_apply]
        change (⟨secMat (r • z), secMat_mem_sp2C (r • z)⟩ : sp2C) =
          (r : ℂ) • (⟨secMat z, secMat_mem_sp2C z⟩ : sp2C)
        exact Subtype.ext (secMat_smul r z) }
  (gRealEquiv.toLinearMap.comp f).toContinuousLinearMap

private lemma gRealCoeMat_sec8CLM (z : Fin 4 → ℂ) :
    gRealCoeMat (gRealEquiv.symm (sec8CLM z)) = secMat z := by
  change gRealCoeMat (gRealEquiv.symm (gRealEquiv _)) = secMat z
  rw [LinearEquiv.symm_apply_apply, gRealCoeMat_def]
  change (((RestrictScalars.addEquiv ℝ ℂ sp2C)
      ((RestrictScalars.addEquiv ℝ ℂ sp2C).symm ⟨secMat z, secMat_mem_sp2C z⟩) : sp2C) : Mat4) =
    secMat z
  rw [AddEquiv.apply_symm_apply]

private lemma secMat_entry_hasFDerivAt (i j : Fin 2 ⊕ Fin 2) :
    ∃ f' : (Fin 4 → ℂ) →L[ℝ] ℂ,
      (∀ z, f' z = secMat z i j) ∧ HasFDerivAt (fun z ↦ secMat z i j) f' 0 := by
  let f' : (Fin 4 → ℂ) →L[ℝ] ℂ :=
    ({ toFun := fun z ↦ secMat z i j
       map_add' := fun z₁ z₂ ↦ congrFun (congrFun (secMat_add z₁ z₂) i) j
       map_smul' := fun r z ↦ by
         simpa [Complex.real_smul] using congrFun (congrFun (secMat_smul r z) i) j } :
      (Fin 4 → ℂ) →ₗ[ℝ] ℂ).toContinuousLinearMap
  exact ⟨f', fun _ ↦ rfl, f'.hasFDerivAt⟩

private lemma contDiff_secMat_entry (i j : Fin 2 ⊕ Fin 2) :
    ContDiff ℝ ω (fun z : Fin 4 → ℂ ↦ secMat z i j) := by
  obtain ⟨f', hf', _⟩ := secMat_entry_hasFDerivAt i j
  have heq : (fun z : Fin 4 → ℂ ↦ secMat z i j) = f' := funext fun z ↦ (hf' z).symm
  rw [heq]
  exact f'.contDiff

private noncomputable def nBVecLin (z : Fin 4 → ℂ) : Mat4 :=
  Matrix.of fun i j ↦ match i, j with
    | .inl 0, .inl 1 => z 0
    | .inl 0, .inr 0 => z 1
    | .inl 0, .inr 1 => z 2
    | .inl 1, .inr 0 => z 2
    | .inl 1, .inr 1 => z 3
    | .inr 1, .inr 0 => -z 0
    | _, _ => 0

private lemma bAlgLift_mem_bAlg (z : Fin 4 → ℂ) :
    ∃ bElt : sp2C, (bElt : Mat4) = (2 : ℂ) • secMat z - nBVecLin z ∧ bElt ∈ bAlg := by
  have hb_sp : (2 : ℂ) • secMat z - nBVecLin z ∈ sp2C := by
    rw [Matrix.mem_symplecticLieAlgebra_iff]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
      fin_cases i <;> fin_cases j <;> simp [secMat, nBVecLin]
  refine ⟨⟨(2 : ℂ) • secMat z - nBVecLin z, hb_sp⟩, rfl, ?_⟩
  rw [mem_bAlg_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [secMat, nBVecLin]

private lemma hasDerivAt_nBVec_real (z : Fin 4 → ℂ) (i j : Fin 2 ⊕ Fin 2) :
    HasDerivAt (fun t : ℝ ↦ (nBVec (t • z) : Mat4) i j) (nBVecLin z i j) 0 := by
  have hblocks : ∀ t : ℝ, (nBVec (t • z) : Mat4) =
      Matrix.fromBlocks !![1, (t : ℂ) * z 0; 0, 1]
        !![(t : ℂ) * z 1 - (t : ℂ) * z 0 * ((t : ℂ) * z 2),
          (t : ℂ) * z 2 + (t : ℂ) * z 0 * ((t : ℂ) * z 3);
          (t : ℂ) * z 2, (t : ℂ) * z 3]
        0 !![1, 0; -((t : ℂ) * z 0), 1] := fun t ↦ by
    rw [nBVec_apply, coe_nB, coe_nQ, coe_eQ, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    ext a b
    rcases a with c | c <;> rcases b with d | d <;> fin_cases c <;> fin_cases d <;>
      simp [Complex.real_smul] <;> ring
  simp_rw [hblocks]
  have hc (c : ℂ) : HasDerivAt (fun _ : ℝ ↦ c) 0 (0 : ℝ) := hasDerivAt_const (0 : ℝ) c
  have hlin (a : ℂ) : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * a) a 0 := by
    have hC : HasDerivAt (fun w : ℂ ↦ w * a) a ((0 : ℝ) : ℂ) := by
      simpa using hasDerivAt_mul_const a (x := (0 : ℂ))
    exact HasDerivAt.comp_ofReal hC
  have hquad (a b : ℂ) :
      HasDerivAt (fun t : ℝ ↦ (t : ℂ) * a + (t : ℂ) * b * (t : ℂ)) a 0 := by
    have hfC : HasDerivAt (fun w : ℂ ↦ w * a + (w * b) * w) a ((0 : ℝ) : ℂ) := by
      have h1 : HasDerivAt (fun w : ℂ ↦ w * a) a 0 := hasDerivAt_mul_const a
      have h2 : HasDerivAt (fun w : ℂ ↦ (w * b) * w) 0 0 := by
        have hm := (hasDerivAt_mul_const b (x := (0 : ℂ))).mul (hasDerivAt_id (0 : ℂ))
        simpa [Pi.mul_def] using hm
      have hsum := h1.add h2
      simpa [Pi.add_def] using hsum
    exact HasDerivAt.comp_ofReal hfC
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, nBVecLin]
  · exact hc 1
  · exact hlin (z 0)
  · exact hc 0
  · exact hc 1
  · have heq : (fun t : ℝ ↦ (t : ℂ) * z 1 - (t : ℂ) * z 0 * ((t : ℂ) * z 2)) =
        fun t : ℝ ↦ (t : ℂ) * z 1 + (t : ℂ) * (-z 0 * z 2) * (t : ℂ) := by
      ext t; ring
    rw [heq]; exact hquad (z 1) (-z 0 * z 2)
  · have heq : (fun t : ℝ ↦ (t : ℂ) * z 2 + (t : ℂ) * z 0 * ((t : ℂ) * z 3)) =
        fun t : ℝ ↦ (t : ℂ) * z 2 + (t : ℂ) * (z 0 * z 3) * (t : ℂ) := by
      ext t; ring
    rw [heq]; exact hquad (z 2) (z 0 * z 3)
  · exact hlin (z 2)
  · exact hlin (z 3)
  · exact hc 0
  · exact hc 0
  · exact hc 0
  · exact hc 0
  · exact hc 1
  · exact hc 0
  · have heq : (fun t : ℝ ↦ -((t : ℂ) * z 0)) = fun t : ℝ ↦ (t : ℂ) * (-z 0) := by
      ext t; ring
    rw [heq]; exact hlin (-z 0)
  · exact hc 1

private lemma hasFDerivAt_cayley_secMat_zero :
    ∃ L : (Fin 4 → ℂ) →L[ℝ] (Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 → ℂ),
      (∀ z i j, L z i j = (2 : ℂ) * secMat z i j) ∧
      HasFDerivAt (fun z i j ↦ cayleyMat (secMat z) i j) L 0 := by
  let Ufun : (Fin 4 → ℂ) → Mat4 := fun z ↦ cayleyMat (secMat z)
  let W₀ : Set (Fin 4 → ℂ) := sec8CLM ⁻¹' cayleyOpenG
  have hW₀_open : IsOpen W₀ := isOpen_cayleyOpenG.preimage sec8CLM.continuous
  have h0_W₀ : (0 : Fin 4 → ℂ) ∈ W₀ := by
    change sec8CLM 0 ∈ cayleyOpenG; rw [map_zero]; exact zero_mem_cayleyOpenG
  have hW₀_det : ∀ z ∈ W₀, (1 - secMat z).det ≠ 0 := fun z hz ↦ by
    have hz' := mem_cayleyOpenG_iff.mp hz
    rwa [gRealCoeMat_sec8CLM] at hz'
  let rem : (Fin 4 → ℂ) → Mat4 := fun z ↦ (2 : ℂ) • ((secMat z * secMat z) * (1 - secMat z)⁻¹)
  have hinv_diff : ∀ i j, DifferentiableAt ℝ (fun z ↦ (1 - secMat z)⁻¹ i j) 0 := by
    intro i j
    have hcay : ContDiffOn ℝ ω (fun z ↦ Ufun z i j) W₀ :=
      contDiffOn_cayleyMat_entry (𝕜 := ℝ)
        (fun a b ↦ (contDiff_secMat_entry a b).contDiffOn) hW₀_det i j
    have hhalf : ContDiffOn ℝ ω (fun z ↦ (2⁻¹ : ℂ) * ((1 : Mat4) i j + Ufun z i j)) W₀ :=
      contDiffOn_const.mul (contDiffOn_const.add hcay)
    have hcongr : (fun z ↦ (1 - secMat z)⁻¹ i j) =ᶠ[𝓝 0]
        fun z ↦ (2⁻¹ : ℂ) * ((1 : Mat4) i j + Ufun z i j) := by
      filter_upwards [hW₀_open.mem_nhds h0_W₀] with z hz
      have h1 := congrFun (congrFun (one_add_cayleyMat (hW₀_det z hz)) i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h1
      change (1 - secMat z)⁻¹ i j = (2⁻¹ : ℂ) * ((1 : Mat4) i j + cayleyMat (secMat z) i j)
      linear_combination -(2⁻¹ : ℂ) * h1
    have hdiff : DifferentiableAt ℝ
        (fun z ↦ (2⁻¹ : ℂ) * ((1 : Mat4) i j + Ufun z i j)) 0 :=
      (hhalf.contDiffAt (hW₀_open.mem_nhds h0_W₀)).differentiableAt (by simp)
    exact hdiff.congr_of_eventuallyEq hcongr
  have hrem_entry : ∀ i j, HasFDerivAt (fun z ↦ rem z i j) (0 : (Fin 4 → ℂ) →L[ℝ] ℂ) 0 :=
    fun i j ↦ by
      have hterm : ∀ (a b : Fin 2 ⊕ Fin 2), HasFDerivAt
          (fun z ↦ ((2 : ℂ) * secMat z i a) * (secMat z a b * (1 - secMat z)⁻¹ b j))
          (0 : (Fin 4 → ℂ) →L[ℝ] ℂ) 0 := fun a b ↦ by
        obtain ⟨_, _, hia⟩ := secMat_entry_hasFDerivAt i a
        have h1 : DifferentiableAt ℝ (fun z ↦ (2 : ℂ) * secMat z i a) 0 :=
          (hia.const_smul (2 : ℂ)).differentiableAt
        have h2 : DifferentiableAt ℝ (fun z ↦ secMat z a b * (1 - secMat z)⁻¹ b j) 0 :=
          ((secMat_entry_hasFDerivAt a b).choose_spec.2.differentiableAt).mul (hinv_diff b j)
        have hm := h1.hasFDerivAt.mul h2.hasFDerivAt
        have hz1 : (2 : ℂ) * secMat 0 i a = 0 := by simp [secMat_zero]
        have hz2 : secMat 0 a b * (1 - secMat 0)⁻¹ b j = 0 := by simp [secMat_zero]
        simpa [Pi.mul_def, hz1, hz2] using hm
      have hsum : HasFDerivAt
          (∑ p : (Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2),
            fun z ↦ ((2 : ℂ) * secMat z i p.1) * (secMat z p.1 p.2 * (1 - secMat z)⁻¹ p.2 j))
          (∑ _p : (Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2), (0 : (Fin 4 → ℂ) →L[ℝ] ℂ)) 0 :=
        HasFDerivAt.sum fun p _ ↦ hterm p.1 p.2
      rw [Finset.sum_const_zero] at hsum
      refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
      change rem z i j = (∑ p : (Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2),
        fun z' ↦ ((2 : ℂ) * secMat z' i p.1) * (secMat z' p.1 p.2 * (1 - secMat z')⁻¹ p.2 j)) z
      rw [Finset.sum_apply, Fintype.sum_prod_type]
      simp only [rem, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      ring
  have hU_entry : ∀ i j, ∃ Lij : (Fin 4 → ℂ) →L[ℝ] ℂ,
      (∀ z, Lij z = (2 : ℂ) * secMat z i j) ∧ HasFDerivAt (fun z ↦ Ufun z i j) Lij 0 := by
    intro i j
    obtain ⟨f', hf', hf'_deriv⟩ := secMat_entry_hasFDerivAt i j
    let Lij : (Fin 4 → ℂ) →L[ℝ] ℂ := (2 : ℂ) • f'
    refine ⟨Lij, fun z ↦ by simp [Lij, hf'], ?_⟩
    have hsum : HasFDerivAt
        (fun z ↦ (1 : Mat4) i j + (2 : ℂ) * secMat z i j + rem z i j) Lij 0 := by
      have h2f : HasFDerivAt (fun z ↦ (2 : ℂ) * secMat z i j) Lij 0 := by
        simpa [Pi.smul_def, Lij] using hf'_deriv.const_smul (2 : ℂ)
      have hlin : HasFDerivAt (fun z ↦ (1 : Mat4) i j + (2 : ℂ) * secMat z i j) Lij 0 := by
        simpa [Pi.add_def] using (hasFDerivAt_const ((1 : Mat4) i j) (0 : Fin 4 → ℂ)).add h2f
      simpa [Pi.add_def] using hlin.add (hrem_entry i j)
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards [hW₀_open.mem_nhds h0_W₀] with z hz
    simp only [Ufun, cayleyMat_second_order (hW₀_det z hz), Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, rem]
  let L : (Fin 4 → ℂ) →L[ℝ] (Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 → ℂ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦ (hU_entry i j).choose
  refine ⟨L, fun z i j ↦ (hU_entry i j).choose_spec.1 z, ?_⟩
  rw [hasFDerivAt_pi]
  intro i
  rw [hasFDerivAt_pi]
  intro j
  exact (hU_entry i j).choose_spec.2

private lemma exists_localSection_D :
    ∃ (W : Set (Fin 4 → ℂ)) (Φ σ : (Fin 4 → ℂ) → (Fin 4 → ℂ)),
      IsOpen W ∧ 0 ∈ W ∧
      (∀ z ∈ W, sec8CLM z ∈ cayleyOpenG ∧ (cayleyGFun (sec8CLM z) : Sp2C) ∈ bigCellB ∧
        Φ z = bigCellBVecMat ((cayleyGFun (sec8CLM z) : Sp2C) : Mat4)) ∧
      Filter.Tendsto σ (𝓝 0) (𝓝 0) ∧ ContinuousAt σ 0 ∧ σ 0 = 0 ∧
      (∀ᶠ y in 𝓝 0, Φ (σ y) = y) ∧
      Filter.map Φ (𝓝 0) = 𝓝 0 := by
  let MatFun := Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 → ℂ
  let oneFun : MatFun := fun i j ↦ (1 : Mat4) i j
  have hof : ∀ M : Mat4, Matrix.of (fun i j ↦ M i j) = M := fun M ↦ by ext i j; rfl
  let F : MatFun → (Fin 4 → ℂ) := fun M ↦ bigCellBVecMat (Matrix.of M)
  let Smat : Set MatFun :=
    {M | M (Sum.inr 0) (Sum.inr 0) ≠ 0 ∧ (Matrix.of M).toBlocks₂₂.det ≠ 0}
  have hSmat_open : IsOpen Smat := by
    have hc1 : Continuous (fun M : MatFun ↦ M (Sum.inr 0) (Sum.inr 0)) :=
      (continuous_apply (Sum.inr (0 : Fin 2))).comp (continuous_apply (Sum.inr (0 : Fin 2)))
    have hc2 : Continuous (fun M : MatFun ↦ (Matrix.of M).toBlocks₂₂.det) := by
      refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
      exact (continuous_apply (Sum.inr j)).comp (continuous_apply (Sum.inr i))
    exact (isOpen_ne.preimage hc1).inter (isOpen_ne.preimage hc2)
  have h1_Smat : oneFun ∈ Smat := by
    refine ⟨by simp [oneFun], ?_⟩
    have hblk : (1 : Mat4).toBlocks₂₂ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.toBlocks₂₂]
    change (Matrix.of (fun i j ↦ (1 : Mat4) i j)).toBlocks₂₂.det ≠ 0
    rw [hof, hblk, Matrix.det_one]
    exact one_ne_zero
  have hF_C : ContDiffOn ℂ ω F Smat := by
    refine contDiffOn_bigCellBVec_entries (E := MatFun) (f := fun M ↦ Matrix.of M) ?_ ?_
    · intro i j
      exact (contDiff_apply_apply (𝕜 := ℂ) (E := ℂ) i j).contDiffOn
    · exact fun M hM ↦ hM
  have hF_R : ContDiffOn ℝ ω F Smat := hF_C.restrict_scalars ℝ
  have hF_at : ContDiffAt ℝ ω F oneFun :=
    hF_R.contDiffAt (hSmat_open.mem_nhds h1_Smat)
  have hF_diff : DifferentiableAt ℝ F oneFun := hF_at.differentiableAt (by simp)
  let Ufun : (Fin 4 → ℂ) → MatFun := fun z i j ↦ cayleyMat (secMat z) i j
  let W₀ : Set (Fin 4 → ℂ) := sec8CLM ⁻¹' cayleyOpenG
  have hW₀_open : IsOpen W₀ := isOpen_cayleyOpenG.preimage sec8CLM.continuous
  have h0_W₀ : (0 : Fin 4 → ℂ) ∈ W₀ := by
    change sec8CLM 0 ∈ cayleyOpenG; rw [map_zero]; exact zero_mem_cayleyOpenG
  have hW₀_det : ∀ z ∈ W₀, (1 - secMat z).det ≠ 0 := fun z hz ↦ by
    have hz' := mem_cayleyOpenG_iff.mp hz
    rwa [gRealCoeMat_sec8CLM] at hz'
  have hU_diff : ContDiffOn ℝ ω Ufun W₀ :=
    contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦
      contDiffOn_cayleyMat_entry (𝕜 := ℝ)
        (fun a b ↦ (contDiff_secMat_entry a b).contDiffOn) hW₀_det i j
  let W : Set (Fin 4 → ℂ) := W₀ ∩ Ufun ⁻¹' Smat
  have hW_open : IsOpen W := hU_diff.continuousOn.isOpen_inter_preimage hW₀_open hSmat_open
  have hU0 : Ufun 0 = oneFun := by
    ext i j; simp [Ufun, oneFun, secMat_zero]
  have h0_W : (0 : Fin 4 → ℂ) ∈ W := ⟨h0_W₀, by change Ufun 0 ∈ Smat; rw [hU0]; exact h1_Smat⟩
  let Φ : (Fin 4 → ℂ) → (Fin 4 → ℂ) := fun z ↦ F (Ufun z)
  have hΦ_contDiff : ContDiffOn ℝ ω Φ W :=
    hF_R.comp (hU_diff.mono inter_subset_left) fun _ hz ↦ hz.2
  have hΦ_diffAt : ContDiffAt ℝ ω Φ 0 := hΦ_contDiff.contDiffAt (hW_open.mem_nhds h0_W)
  obtain ⟨L, hL_apply, hU_fderiv⟩ := hasFDerivAt_cayley_secMat_zero
  have hF_fderiv : ∀ z : Fin 4 → ℂ, fderiv ℝ F oneFun (L z) = z := by
    intro z
    let linFun : MatFun := fun i j ↦ nBVecLin z i j
    have hnb : fderiv ℝ F oneFun linFun = z := by
      let γ : ℝ → MatFun := fun t i j ↦ (nBVec (t • z) : Mat4) i j
      have hcurve : ∀ t : ℝ, F (γ t) = t • z := fun t ↦ by
        change bigCellBVecMat (Matrix.of (fun i j ↦ (nBVec (t • z) : Mat4) i j)) = t • z
        rw [hof, bigCellBVecMat_nBVec]
      have hγ0 : γ 0 = oneFun := by
        ext i j; simp [γ, oneFun, nBVec_zero]
      have hγ_deriv : HasDerivAt γ linFun 0 :=
        hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hasDerivAt_nBVec_real z i j
      have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hF_diff.hasFDerivAt hγ_deriv hγ0.symm
      have hcomp' : HasDerivAt (fun t : ℝ ↦ t • z) z 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const z
      have hcomp0' : HasDerivAt (F ∘ γ) z 0 := by
        simpa [Function.comp_def, hcurve] using hcomp'
      exact hcomp.unique hcomp0'
    obtain ⟨bElt, hb_eq, hb_alg⟩ := bAlgLift_mem_bAlg z
    let bFun : MatFun := fun i j ↦ (bElt : Mat4) i j
    have hb_deriv : fderiv ℝ F oneFun bFun = 0 := by
      let T : Set ℝ := {t : ℝ | (1 - (t : ℂ) • (bElt : Mat4)).det ≠ 0}
      have hT_open : IsOpen T := isOpen_ne.preimage <|
        Continuous.matrix_det <| continuous_const.sub <|
          (Complex.continuous_ofReal.smul continuous_const)
      have h0T : (0 : ℝ) ∈ T := by change (1 - (0 : ℂ) • (bElt : Mat4)).det ≠ 0; simp
      let γb : ℝ → MatFun := fun t i j ↦ cayleyMat ((t : ℂ) • (bElt : Mat4)) i j
      have hγb0 : γb 0 = oneFun := by
        ext i j; simp [γb, oneFun]
      have hzero_on_T : ∀ t ∈ T, F (γb t) = 0 := by
        intro t ht
        let bt : sp2C := (t : ℂ) • bElt
        have hbt_alg : bt ∈ bAlg := bAlg.smul_mem (t : ℂ) hb_alg
        have hdet : (1 - (bt : Mat4)).det ≠ 0 := ht
        let gt : Sp2C := ⟨cayleyMat (bt : Mat4), cayleyMat_mem_Sp2C hdet⟩
        have hgt_B : gt ∈ B := cayleyMat_mem_B hbt_alg hdet
        have hchart := bruhatChartB_mk_apply_of_mem 1 gt
          (by simpa [inv_one, one_mul] using mul_mem_bigCellB_of_mem_B one_mem_bigCellB hgt_B)
        have hmk : (gt : Sp2C ⧸ B) = ((1 : Sp2C) : Sp2C ⧸ B) :=
          QuotientGroup.eq.mpr (by simpa using B.inv_mem hgt_B)
        rw [hmk, bruhatChartB_self_eq_zero, inv_one, one_mul] at hchart
        change bigCellBVecMat (Matrix.of (fun i j ↦ (gt : Mat4) i j)) = 0
        rw [hof]
        exact hchart.symm
      have hcay_deriv : HasDerivAt γb ((2 : ℝ) • bFun) 0 := by
        rw [hasDerivAt_pi]
        intro i
        rw [hasDerivAt_pi]
        intro j
        have hcC : HasDerivAt (fun w : ℂ ↦ cayleyMat (w • (bElt : Mat4)) i j)
            (2 * (bElt : Mat4) i j) ((0 : ℝ) : ℂ) := by
          simpa using hasDerivAt_cayleyMat_entry_zero (bElt : Mat4) i j
        have hcR : HasDerivAt (fun t : ℝ ↦ cayleyMat ((t : ℂ) • (bElt : Mat4)) i j)
            (2 * (bElt : Mat4) i j) 0 := HasDerivAt.comp_ofReal hcC
        have hd : ((2 : ℝ) • bFun) i j = 2 * (bElt : Mat4) i j := by
          change (2 : ℝ) • (bElt : Mat4) i j = 2 * (bElt : Mat4) i j
          rw [Complex.real_smul]
          norm_num
        change HasDerivAt (fun t : ℝ ↦ cayleyMat ((t : ℂ) • (bElt : Mat4)) i j)
          (((2 : ℝ) • bFun) i j) 0
        rwa [hd]
      have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hF_diff.hasFDerivAt hcay_deriv
        hγb0.symm
      have hconst : HasDerivAt (F ∘ γb) 0 0 :=
        (hasDerivAt_const (0 : ℝ) (0 : Fin 4 → ℂ)).congr_of_eventuallyEq
          (by filter_upwards [hT_open.mem_nhds h0T] with t ht; exact hzero_on_T t ht)
      have h2zero := hcomp.unique hconst
      rw [map_smul, smul_eq_zero] at h2zero
      exact h2zero.resolve_left (by norm_num)
    have hsplit : L z = linFun + bFun := by
      ext i j
      change L z i j = linFun i j + bFun i j
      rw [hL_apply]
      change (2 : ℂ) * secMat z i j = nBVecLin z i j + (bElt : Mat4) i j
      rw [hb_eq]
      simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hsplit, map_add, hnb, hb_deriv, add_zero]
  have hΦ_fderiv : HasFDerivAt Φ (ContinuousLinearMap.id ℝ (Fin 4 → ℂ)) 0 := by
    have hF_at_U0 : HasFDerivAt F (fderiv ℝ F oneFun) (Ufun 0) := by
      rw [hU0]; exact hF_diff.hasFDerivAt
    have hcomp := HasFDerivAt.comp (0 : Fin 4 → ℂ) hF_at_U0 hU_fderiv
    have hLcomp : (fderiv ℝ F oneFun).comp L =
        ContinuousLinearMap.id ℝ (Fin 4 → ℂ) := by
      ext z; simp [hF_fderiv z]
    simpa [Φ, hLcomp] using hcomp
  have hΦ_strict : HasStrictFDerivAt Φ
      ((ContinuousLinearEquiv.refl ℝ (Fin 4 → ℂ) :
        (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ))) 0 :=
    hΦ_diffAt.hasStrictFDerivAt hΦ_fderiv (by simp)
  let σ : (Fin 4 → ℂ) → (Fin 4 → ℂ) :=
    hΦ_strict.localInverse Φ (ContinuousLinearEquiv.refl ℝ (Fin 4 → ℂ)) 0
  have hΦ0 : Φ 0 = 0 := by
    change F (Ufun 0) = 0
    rw [hU0]
    change bigCellBVecMat (Matrix.of (fun i j ↦ (1 : Mat4) i j)) = 0
    rw [hof]
    have h1eq : (1 : Mat4) = (nBVec 0 : Mat4) := by rw [nBVec_zero]; rfl
    rw [h1eq, bigCellBVecMat_nBVec]
  refine ⟨W, Φ, σ, hW_open, h0_W, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    refine ⟨hz.1, ?_, ?_⟩
    · rw [mem_bigCellB_iff, coe_cayleyGFun hz.1, gRealCoeMat_sec8CLM]
      change Ufun z (Sum.inr 0) (Sum.inr 0) ≠ 0 ∧ (Matrix.of (Ufun z)).toBlocks₂₂.det ≠ 0
      exact hz.2
    · change bigCellBVecMat (Matrix.of (Ufun z)) =
        bigCellBVecMat ((cayleyGFun (sec8CLM z) : Sp2C) : Mat4)
      rw [coe_cayleyGFun hz.1, gRealCoeMat_sec8CLM, hof]
  · simpa [hΦ0] using hΦ_strict.localInverse_tendsto
  · simpa [hΦ0] using hΦ_strict.localInverse_continuousAt
  · simpa [hΦ0] using hΦ_strict.localInverse_apply_image
  · simpa [hΦ0] using hΦ_strict.eventually_right_inverse
  · simpa [hΦ0] using hΦ_strict.map_nhds_eq_of_equiv

theorem isOpen_D : IsOpen D := by
  obtain ⟨W, Φ, _, hW_open, h0_W, hW_prop, _, _, _, _, hmap⟩ := exists_localSection_D
  have hΦW_nhds : Φ '' W ∈ 𝓝 (0 : Fin 4 → ℂ) := by
    rw [← hmap, Filter.mem_map]
    exact Filter.mem_of_superset (hW_open.mem_nhds h0_W) (Set.subset_preimage_image Φ W)
  have hD_nhds0 : D ∈ 𝓝 originX := by
    have hsrc : originX ∈ (bruhatChartB 1).source := by
      rw [originX_eq_mk_one, bruhatChartB_source]; exact mem_cellSetB_self 1
    have hcont : ContinuousAt (bruhatChartB 1) originX :=
      (bruhatChartB 1).continuousOn.continuousAt ((bruhatChartB 1).open_source.mem_nhds hsrc)
    have h0_eq : bruhatChartB 1 originX = 0 := by
      rw [originX_eq_mk_one]; exact bruhatChartB_self_eq_zero 1
    have hpre : (bruhatChartB 1).source ∩ bruhatChartB 1 ⁻¹' (Φ '' W) ∈ 𝓝 originX :=
      Filter.inter_mem ((bruhatChartB 1).open_source.mem_nhds hsrc)
        (hcont.preimage_mem_nhds (by rwa [h0_eq]))
    refine Filter.mem_of_superset hpre fun x ⟨hxsrc, hximg⟩ ↦ ?_
    obtain ⟨z, hzW, hzΦ⟩ := hximg
    obtain ⟨_, hz_cell, hΦz⟩ := hW_prop z hzW
    have hsymm : (bruhatChartB 1).symm (Φ z) =
        ((cayleyGFun (sec8CLM z) : Sp2C) : Sp2C ⧸ B) := by
      have hm := bruhatChartB_mk_apply_of_mem 1 (cayleyGFun (sec8CLM z))
        (by simpa [inv_one, one_mul] using hz_cell)
      rw [inv_one, one_mul, ← hΦz] at hm
      rw [← hm]
      exact (bruhatChartB 1).left_inv
        (by rw [bruhatChartB_source, mem_cellSetB_mk_iff, inv_one, one_mul]; exact hz_cell)
    have hx_eq : x = ((cayleyGFun (sec8CLM z) : Sp2C) : Sp2C ⧸ B) := by
      rw [← hsymm, hzΦ]
      exact ((bruhatChartB 1).left_inv hxsrc).symm
    rw [hx_eq]
    exact mem_D_iff.mpr ⟨(cayleyGFun (sec8CLM z) : Sp2C), (cayleyGFun (sec8CLM z)).2, rfl⟩
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨g, hg, rfl⟩ := mem_D_iff.mp hx
  rw [← smul_originX]
  have hpre : (fun y : Sp2C ⧸ B ↦ g⁻¹ • y) ⁻¹' D ⊆ D := fun y hy ↦ by
    have hy' := smul_mem_D_of_mem_G hg hy
    rwa [smul_inv_smul] at hy'
  have hcont_inv : ContinuousAt (fun y : Sp2C ⧸ B ↦ g⁻¹ • y) (g • originX) := by
    have hfun : (fun y : Sp2C ⧸ B ↦ g⁻¹ • y) = leftMulQuotientBDiffeomorph g⁻¹ ω :=
      funext fun y ↦ (leftMulQuotientBDiffeomorph_apply g⁻¹ ω y).symm
    rw [hfun]
    exact (leftMulQuotientBDiffeomorph g⁻¹ ω).continuous.continuousAt
  exact Filter.mem_of_superset
    (hcont_inv.preimage_mem_nhds (by rwa [inv_smul_smul])) hpre

theorem stabilizer_G_originX :
    MulAction.stabilizer ↥G originX = B.subgroupOf G := by
  ext ⟨g, hg⟩
  change ((⟨g, hg⟩ : ↥G) • originX = originX) ↔ g ∈ B
  rw [Subgroup.smul_def, smul_originX, originX_eq_mk_one, QuotientGroup.eq, mul_one,
    Subgroup.inv_mem_iff]

/-- Topological group isomorphism `B.subgroupOf G ≃ₜ* U(1) × U(1)`. -/
noncomputable def bSubgroupOfGContinuousMulEquiv :
    ↥(B.subgroupOf G) ≃ₜ* Circle × Circle :=
  let hEq : ↥(B.subgroupOf G) ≃* ↥(G ⊓ B) :=
    { toFun := fun g ↦ ⟨g.1.1, ⟨g.1.2, g.2⟩⟩
      invFun := fun g ↦ ⟨⟨g.1, g.2.1⟩, g.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let hTop : ↥(B.subgroupOf G) ≃ₜ ↥(G ⊓ B) :=
    { toEquiv := hEq.toEquiv
      continuous_toFun := continuous_induced_rng.mpr
        ((continuous_subtype_val : Continuous (fun g : ↥G ↦ (g : Sp2C))).comp
          (continuous_subtype_val : Continuous (fun g : ↥(B.subgroupOf G) ↦ (g : ↥G))))
      continuous_invFun := continuous_induced_rng.mpr
        (continuous_induced_rng.mpr continuous_subtype_val) }
  { toEquiv := (hEq.trans gInfBContinuousMulEquiv.toMulEquiv).toEquiv
    map_mul' := (hEq.trans gInfBContinuousMulEquiv.toMulEquiv).map_mul'
    continuous_toFun := gInfBContinuousMulEquiv.continuous_toFun.comp hTop.continuous
    continuous_invFun := hTop.symm.continuous.comp gInfBContinuousMulEquiv.continuous_invFun }

/-- Homogeneous homeomorphism `(iii)`: $D \cong G / (G \cap B)$. -/
noncomputable def dHomeomorphQuotientG : ↥D ≃ₜ (↥G ⧸ B.subgroupOf G) := by
  classical
  let H := MulAction.stabilizer ↥G originX
  let e₁ : ↥D ≃ ↥G ⧸ H := MulAction.orbitEquivQuotientStabilizer ↥G originX
  have hrel : ∀ a b : ↥G, (QuotientGroup.leftRel H) a b ↔
      (QuotientGroup.leftRel (B.subgroupOf G)) a b := fun a b ↦ by
    simp only [QuotientGroup.leftRel_apply, H, stabilizer_G_originX]
  let e₂ : ↥G ⧸ H ≃ ↥G ⧸ B.subgroupOf G := Quotient.congrRight hrel
  let e : ↥G ⧸ B.subgroupOf G ≃ ↥D := (e₁.trans e₂).symm
  have he_cont : Continuous e := by
    rw [(QuotientGroup.isQuotientMap_mk (B.subgroupOf G)).continuous_iff]
    refine Continuous.subtype_mk ?_ _
    refine (QuotientGroup.continuous_mk.comp continuous_subtype_val).congr fun g ↦ ?_
    change (g.1 : Sp2C ⧸ B) =
      ((e₁.symm (e₂.symm (QuotientGroup.mk g : ↥G ⧸ B.subgroupOf G)) : ↥D) : Sp2C ⧸ B)
    have hq : e₂.symm (QuotientGroup.mk g : ↥G ⧸ B.subgroupOf G) =
        (QuotientGroup.mk g : ↥G ⧸ H) := rfl
    rw [hq]
    change (g.1 : Sp2C ⧸ B) =
      (((MulAction.orbitEquivQuotientStabilizer ↥G originX).symm (g : ↥G ⧸ H) : ↥D) : Sp2C ⧸ B)
    rw [MulAction.orbitEquivQuotientStabilizer_symm_apply]
    exact (smul_originX g.1).symm
  let orbG : ↥G → ↥D := fun g ↦ ⟨(g.1 : Sp2C ⧸ B), mem_D_iff.mpr ⟨g.1, g.2, rfl⟩⟩
  have horb_eq : orbG = e ∘ QuotientGroup.mk := by
    ext g
    change (g.1 : Sp2C ⧸ B) =
      ((e₁.symm (e₂.symm (QuotientGroup.mk g : ↥G ⧸ B.subgroupOf G)) : ↥D) : Sp2C ⧸ B)
    have hq : e₂.symm (QuotientGroup.mk g : ↥G ⧸ B.subgroupOf G) =
        (QuotientGroup.mk g : ↥G ⧸ H) := rfl
    rw [hq]
    change (g.1 : Sp2C ⧸ B) =
      (((MulAction.orbitEquivQuotientStabilizer ↥G originX).symm (g : ↥G ⧸ H) : ↥D) : Sp2C ⧸ B)
    rw [MulAction.orbitEquivQuotientStabilizer_symm_apply]
    exact (smul_originX g.1).symm
  have horb_surj : Surjective orbG := fun ⟨x, hx⟩ ↦
    let ⟨g, hg, hgx⟩ := mem_D_iff.mp hx; ⟨⟨g, hg⟩, Subtype.ext hgx⟩
  have horb_open : IsOpenMap orbG := by
    obtain ⟨W, Φ, σ, hW_open, h0_W, hW_prop, hσ_tend, hσ_cont, hσ0, hσ_rinv, _⟩ :=
      exists_localSection_D
    let U₀ : Set (Fin 4 → ℂ) := interior {y | σ y ∈ W ∧ Φ (σ y) = y}
    have hU₀_open : IsOpen U₀ := isOpen_interior
    have h0_U₀ : (0 : Fin 4 → ℂ) ∈ U₀ := by
      rw [mem_interior_iff_mem_nhds]
      exact Filter.inter_mem (hσ_tend.eventually_mem (hW_open.mem_nhds h0_W)) hσ_rinv
    let V₀ : Set (Sp2C ⧸ B) := (bruhatChartB 1).source ∩ bruhatChartB 1 ⁻¹' U₀
    have hV₀_open : IsOpen V₀ :=
      (bruhatChartB 1).continuousOn.isOpen_inter_preimage (bruhatChartB 1).open_source hU₀_open
    have horigin_V₀ : originX ∈ V₀ := by
      rw [originX_eq_mk_one]
      exact ⟨by rw [bruhatChartB_source]; exact mem_cellSetB_self 1,
        by simpa [bruhatChartB_self_eq_zero] using h0_U₀⟩
    let sec₀ : (Sp2C ⧸ B) → ↥G := fun x ↦ cayleyGFun (sec8CLM (σ (bruhatChartB 1 x)))
    have hsec₀_cont : ContinuousAt sec₀ originX := by
      have hcay_cont : ContinuousAt cayleyGFun 0 :=
        (contMDiffOn_cayleyGFun 0).continuousOn.continuousAt
          (isOpen_cayleyOpenG.mem_nhds zero_mem_cayleyOpenG)
      have hchart_cont : ContinuousAt (bruhatChartB 1) originX :=
        (bruhatChartB 1).continuousOn.continuousAt
          ((bruhatChartB 1).open_source.mem_nhds
            (by rw [bruhatChartB_source, originX_eq_mk_one]; exact mem_cellSetB_self 1))
      have h0_chart : bruhatChartB 1 originX = 0 := by
        rw [originX_eq_mk_one]; exact bruhatChartB_self_eq_zero 1
      have hσ0' : sec8CLM (σ (bruhatChartB 1 originX)) = 0 := by
        rw [h0_chart, hσ0, map_zero]
      exact hcay_cont.comp_of_eq (sec8CLM.continuous.continuousAt.comp
        (hσ_cont.comp_of_eq hchart_cont h0_chart)) hσ0'
    have hsec₀_one : sec₀ originX = 1 := by
      change cayleyGFun (sec8CLM (σ (bruhatChartB 1 originX))) = 1
      rw [originX_eq_mk_one, bruhatChartB_self_eq_zero, hσ0, map_zero, cayleyGFun_zero]
    have hsec₀_right : ∀ x ∈ V₀, ((sec₀ x : Sp2C) : Sp2C ⧸ B) = x := by
      intro x ⟨hxsrc, hxU₀⟩
      have hxmem := interior_subset hxU₀
      obtain ⟨_, hz_cell, hΦz⟩ := hW_prop _ hxmem.1
      have hmk_mem : ((sec₀ x : Sp2C) : Sp2C ⧸ B) ∈ (bruhatChartB 1).source := by
        rw [bruhatChartB_source, mem_cellSetB_mk_iff, inv_one, one_mul]
        exact hz_cell
      have hchart_eq : bruhatChartB 1 ((sec₀ x : Sp2C) : Sp2C ⧸ B) = bruhatChartB 1 x := by
        rw [bruhatChartB_mk_apply_of_mem 1 _ (by simpa [inv_one, one_mul] using hz_cell),
          inv_one, one_mul, ← hΦz]
        exact hxmem.2
      exact (bruhatChartB 1).injOn hmk_mem hxsrc hchart_eq
    refine IsOpenMap.of_sections fun γ₀ ↦ ?_
    let g_sec : ↥D → ↥G := fun y ↦
      if (γ₀.1)⁻¹ • y.1 ∈ V₀ then γ₀ * sec₀ ((γ₀.1)⁻¹ • y.1) else Function.surjInv horb_surj y
    refine ⟨g_sec, ?_, ?_, ?_⟩
    · let Uγ : Set ↥D := {y : ↥D | (γ₀.1)⁻¹ • y.1 ∈ V₀}
      have hact_cont : Continuous (fun y : ↥D ↦ (γ₀.1)⁻¹ • y.1) := by
        have hfun : (fun y : ↥D ↦ (γ₀.1)⁻¹ • y.1) =
            (leftMulQuotientBDiffeomorph (γ₀.1)⁻¹ ω) ∘ Subtype.val :=
          funext fun y ↦ (leftMulQuotientBDiffeomorph_apply (γ₀.1)⁻¹ ω y.1).symm
        rw [hfun]
        exact (leftMulQuotientBDiffeomorph (γ₀.1)⁻¹ ω).continuous.comp continuous_subtype_val
      have hUγ_open : IsOpen Uγ := hV₀_open.preimage hact_cont
      have hpt : (γ₀.1)⁻¹ • (orbG γ₀).1 = originX := by
        change (γ₀.1)⁻¹ • (γ₀.1 : Sp2C ⧸ B) = originX
        rw [← smul_originX, inv_smul_smul]
      have hγ_Uγ : orbG γ₀ ∈ Uγ := by
        change (γ₀.1)⁻¹ • (orbG γ₀).1 ∈ V₀
        rw [hpt]
        exact horigin_V₀
      have hcont_loc : ContinuousAt (fun y : ↥D ↦ γ₀ * sec₀ ((γ₀.1)⁻¹ • y.1)) (orbG γ₀) :=
        continuous_const.continuousAt.mul (hsec₀_cont.comp_of_eq hact_cont.continuousAt hpt)
      refine hcont_loc.congr_of_eventuallyEq ?_
      filter_upwards [hUγ_open.mem_nhds hγ_Uγ] with y hy
      dsimp only [g_sec]
      split_ifs with h
      · rfl
      · exact False.elim (h hy)
    · have hpt : (γ₀.1)⁻¹ • (orbG γ₀).1 = originX := by
        change (γ₀.1)⁻¹ • (γ₀.1 : Sp2C ⧸ B) = originX
        rw [← smul_originX, inv_smul_smul]
      have hγ_mem : (γ₀.1)⁻¹ • (orbG γ₀).1 ∈ V₀ := hpt ▸ horigin_V₀
      change (if (γ₀.1)⁻¹ • (orbG γ₀).1 ∈ V₀ then γ₀ * sec₀ ((γ₀.1)⁻¹ • (orbG γ₀).1)
        else Function.surjInv horb_surj (orbG γ₀)) = γ₀
      split_ifs
      rw [hpt, hsec₀_one, mul_one]
    · intro y
      dsimp only [g_sec]
      split_ifs with hy
      · apply Subtype.ext
        change (((γ₀ * sec₀ ((γ₀.1)⁻¹ • y.1) : ↥G) : Sp2C) : Sp2C ⧸ B) = y.1
        rw [Subgroup.coe_mul, ← smul_originX, mul_smul, smul_originX, hsec₀_right _ hy,
          smul_inv_smul]
      · exact Function.surjInv_eq horb_surj y
  have he_open : IsOpenMap e :=
    (horb_eq ▸ horb_open).of_comp QuotientGroup.continuous_mk QuotientGroup.mk_surjective
  exact { toEquiv := e.symm
          continuous_toFun := (Equiv.continuous_symm_iff e).mpr he_open
          continuous_invFun := he_cont }

theorem isMAnalyticSubmanifold_complex_D :
    TauCeti.IsMAnalyticSubmanifold 𝓘(ℂ, Fin 4 → ℂ)
      (ContinuousLinearEquiv.refl ℂ (Fin 4 → ℂ)) 4 D :=
  isOpen_D.isMAnalyticSubmanifold ⟨originX, originX_mem_D⟩

theorem isMAnalyticSubmanifold_real_D :
    TauCeti.IsMAnalyticSubmanifold 𝓘(ℝ, Fin 4 → ℂ) (TauCeti.complexPiEquivRealPi 4) 8 D := by
  simpa using isMAnalyticSubmanifold_complex_D.real_of_complex (TauCeti.complexPiEquivRealPi 4)

theorem isMAnalyticSubmanifold_real_quotientB :
    TauCeti.IsMAnalyticSubmanifold 𝓘(ℝ, Fin 4 → ℂ)
      (TauCeti.complexPiEquivRealPi 4) 8 (Set.univ : Set (Sp2C ⧸ B)) := by
  simpa using
    (TauCeti.isMAnalyticSubmanifold_univ (I := 𝓘(ℂ, Fin 4 → ℂ)) (M := Sp2C ⧸ B)
      (ContinuousLinearEquiv.refl ℂ (Fin 4 → ℂ))).real_of_complex
      (TauCeti.complexPiEquivRealPi 4)

theorem finrank_real_model_quotientB : Module.finrank ℝ (Fin 4 → ℂ) = 8 := by
  rw [(TauCeti.complexPiEquivRealPi 4).finrank_eq, Module.finrank_fin_fun]

end Papers.arxiv_2208_02158
