module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Mustafa, "Klein-Gordon particles in
   G\"odel-type Som-Raychaudhuri cosmic string spacetime and the phenomenon of spacetime
   associated degeneracies", arXiv:2208.00171 (v1), https://arxiv.org/abs/2208.00171, DOI:
   https://doi.org/10.1088/1402-4896/aca72b. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import Papers.arxiv_2208_00171.Metrics
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Som–Raychaudhuri Lorentzian Spacetime and Causality

This module formalizes the Lorentzian manifold structure and causal properties of the
Som–Raychaudhuri (SR) cosmic string spacetime from Section 1 of Omar Mustafa, *"Klein-Gordon
particles in Gödel-type Som-Raychaudhuri cosmic string spacetime and the phenomenon of spacetime
associated degeneracies"* (`arXiv:2208.00171v1`, `Phys. Scr. 98 (2023) 015302`):

1. The smooth `4`-manifold `srManifold := ℝ × srRadialDomain × AddCircle (2 * Real.pi) × ℝ`
   modelling cylindrical coordinates `(t, r, φ, z)` with `r > 0` and `2π`-periodic `φ`, together
   with local trivialization constancy on the tangent bundle.
2. The smooth bilinear metric field `somRaychaudhuriMetric` (`Eq. (Som metric)`), matching
   `somRaychaudhuriCovMatrix` in the standard coordinate frame (`somRaychaudhuriMetric_matrix_eq`).
3. The canonical future time orientation `somRaychaudhuriTimeOrientation` (`∂_t`), Lorentzian
   signature `(3, 1)` (`isLorentzianMetric_somRaychaudhuriMetric`), critical radius
   `r_c = 1 / |Ω|` (`somRaychaudhuri_g22_neg_iff`, `tendsto_godelCriticalRadius_zero`),
   chronological safety at `Ω = 0` (`isCausalSpacetime_somRaychaudhuriMetric_zero`) and inside the
   subcritical region `r < r_c`, and closed future-pointing timelike curves whenever `Ω ≠ 0`
   (`not_isCausalSpacetime_somRaychaudhuriMetric`).
-/

public section

noncomputable section

open Bundle FiberBundle Filter Set Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2208_00171

/-! ### 1. Smooth Som–Raychaudhuri Manifold `ℝ × ℝ_{>0} × S¹ × ℝ` -/

/-- Positivity of the angular period `2π`, scoped to `Papers.arxiv_2208_00171`. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Open radial half-line `ℝ_{>0} = (0, ∞)` for cylindrical coordinates. -/
@[expose] def srRadialDomain : TopologicalSpace.Opens ℝ := ⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩

/-- Membership in `srRadialDomain` is positivity of the radial coordinate. -/
@[simp]
theorem mem_srRadialDomain_iff (r : ℝ) : r ∈ srRadialDomain ↔ 0 < r := Iff.rfl

/-- Smooth manifold model `𝓘(ℝ) × (𝓘(ℝ) × (𝓘(ℝ) × 𝓘(ℝ)))` for `4`-dimensional cylindrical
coordinates. -/
abbrev srModel :
    ModelWithCorners ℝ (ℝ × ℝ × ℝ × ℝ) (ModelProd ℝ (ModelProd ℝ (ModelProd ℝ ℝ))) :=
  𝓘(ℝ).prod (𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ)))

/-- Smooth `4`-manifold `ℝ × ℝ_{>0} × S¹ × ℝ` of the Som–Raychaudhuri cosmic string spacetime. -/
abbrev srManifold : Type :=
  ℝ × srRadialDomain × AddCircle (2 * Real.pi) × ℝ

/-- Standard coordinate vector `∂_μ` (`0:t, 1:r, 2:φ, 3:z`) in the model space
`ℝ × ℝ × ℝ × ℝ`. -/
def srCoordVec : Fin 4 → ℝ × ℝ × ℝ × ℝ
  | 0 => (1, 0, 0, 0)
  | 1 => (0, 1, 0, 0)
  | 2 => (0, 0, 1, 0)
  | 3 => (0, 0, 0, 1)

@[simp] theorem srCoordVec_zero : srCoordVec 0 = (1, 0, 0, 0) := srCoordVec.eq_1
@[simp] theorem srCoordVec_one : srCoordVec 1 = (0, 1, 0, 0) := srCoordVec.eq_2
@[simp] theorem srCoordVec_two : srCoordVec 2 = (0, 0, 1, 0) := srCoordVec.eq_3
@[simp] theorem srCoordVec_three : srCoordVec 3 = (0, 0, 0, 1) := srCoordVec.eq_4

/-! ### 2. Smooth Bilinear Metric Field `somRaychaudhuriMetric` -/

private def srCoordT : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)

private def srCoordR : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))

private def srCoordPhi : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))

private def srCoordZ : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))

/-- Continuous bilinear form on `ℝ × ℝ × ℝ × ℝ` representing the Som–Raychaudhuri metric at
radial coordinate `r`. -/
private def srBilin (α Ω r : ℝ) : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  let tform := srCoordT + (α * Ω * r ^ 2) • srCoordPhi;
  -(tform.smulRight tform) + srCoordR.smulRight srCoordR +
    (α ^ 2 * r ^ 2) • (srCoordPhi.smulRight srCoordPhi) + srCoordZ.smulRight srCoordZ

private theorem srBilin_apply (α Ω r : ℝ) (v w : ℝ × ℝ × ℝ × ℝ) :
    srBilin α Ω r v w =
      -(v.1 + α * Ω * r ^ 2 * v.2.2.1) * (w.1 + α * Ω * r ^ 2 * w.2.2.1) +
        v.2.1 * w.2.1 + α ^ 2 * r ^ 2 * v.2.2.1 * w.2.2.1 + v.2.2.2 * w.2.2.2 := by
  simp only [srBilin, add_apply, neg_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, srCoordT, srCoordR, srCoordPhi, srCoordZ]
  ring

private theorem contDiff_srBilin (α Ω : ℝ) :
    ContDiff ℝ ∞ (fun r : ℝ ↦ srBilin α Ω r) := by
  have htform : ContDiff ℝ ∞ (fun r : ℝ ↦ srCoordT + (α * Ω * r ^ 2) • srCoordPhi) :=
    contDiff_const.add ((contDiff_const.mul (contDiff_id.pow 2)).smul contDiff_const)
  have hphi : ContDiff ℝ ∞ (fun r : ℝ ↦ α ^ 2 * r ^ 2) :=
    contDiff_const.mul (contDiff_id.pow 2)
  have heq : (fun r : ℝ ↦ srBilin α Ω r) = fun r : ℝ ↦
      -((srCoordT + (α * Ω * r ^ 2) • srCoordPhi).smulRight
          (srCoordT + (α * Ω * r ^ 2) • srCoordPhi)) +
        srCoordR.smulRight srCoordR +
        (α ^ 2 * r ^ 2) • (srCoordPhi.smulRight srCoordPhi) +
        srCoordZ.smulRight srCoordZ :=
    funext fun r ↦ srBilin.eq_1 α Ω r
  rw [heq]
  exact (((htform.smulRight htform).neg.add contDiff_const).add
    (hphi.smul contDiff_const)).add contDiff_const

private theorem srBilin_left_nondeg {α r : ℝ} (hα : α ≠ 0) (hr : r ≠ 0) (Ω : ℝ)
    {v : ℝ × ℝ × ℝ × ℝ} (hv : ∀ y : ℝ × ℝ × ℝ × ℝ, srBilin α Ω r v y = 0) : v = 0 := by
  have h0 := hv (1, 0, 0, 0)
  have h1 := hv (0, 1, 0, 0)
  have h2 := hv (0, 0, 1, 0)
  have h3 := hv (0, 0, 0, 1)
  rw [srBilin_apply] at h0 h1 h2 h3
  have hc0 : v.1 + α * Ω * r ^ 2 * v.2.2.1 = 0 := by linarith
  have hv1 : v.2.1 = 0 := by linarith
  have hv2 : v.2.2.1 = 0 := by
    rw [hc0] at h2
    have hsq : α ^ 2 * r ^ 2 * v.2.2.1 = 0 := by linarith
    have hcoeff : α ^ 2 * r ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hα) (pow_ne_zero 2 hr)
    exact (mul_eq_zero.mp hsq).resolve_left hcoeff
  have hv3 : v.2.2.2 = 0 := by linarith
  have hv0 : v.1 = 0 := by
    rw [hv2, mul_zero, add_zero] at hc0
    exact hc0
  exact Prod.ext hv0 (Prod.ext hv1 (Prod.ext hv2 hv3))

private theorem eventually_symmL_srManifold_trivializationAt_eq (p₀ : srManifold) :
    ∀ᶠ p in nhds p₀,
      p ∈ (trivializationAt (ℝ × ℝ × ℝ × ℝ) (TangentSpace srModel) p₀).baseSet ∧
        ∀ z : ℝ × ℝ × ℝ × ℝ,
          (trivializationAt (ℝ × ℝ × ℝ × ℝ) (TangentSpace srModel) p₀).symmL ℝ p z = z := by
  have hbase : ∀ᶠ p in nhds p₀,
      p ∈ (trivializationAt (ℝ × ℝ × ℝ × ℝ) (TangentSpace srModel) p₀).baseSet :=
    (trivializationAt (ℝ × ℝ × ℝ × ℝ) (TangentSpace srModel) p₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt (ℝ × ℝ × ℝ × ℝ) (TangentSpace srModel) p₀)
  have hrad : ∀ᶠ p in nhds p₀, ∀ u : ℝ,
      (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) p₀.2.1).symmL ℝ p.2.1 u = u := by
    have hopen := (TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
      (I := 𝓘(ℝ)) p₀.2.1).mono fun r hr u ↦ by
      have h := hr u
      rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply, TangentBundle.symmL_model_space] at h
      exact h
    exact (continuousAt_fst.comp continuousAt_snd).eventually hopen
  filter_upwards [hbase, hrad] with p hpbase hprad
  refine ⟨hpbase, fun z ↦ ?_⟩
  have hchart123 : p ∈ (chartAt (ModelProd ℝ (ModelProd ℝ (ModelProd ℝ ℝ))) p₀).source := by
    simpa [TangentBundle.trivializationAt_baseSet] using hpbase
  have hchart234 : p.2 ∈ (chartAt (ModelProd ℝ (ModelProd ℝ ℝ)) p₀.2).source := by
    simpa [prodChartedSpace_chartAt] using hchart123.2
  have hchart34 : p.2.2 ∈ (chartAt (ModelProd ℝ ℝ) p₀.2.2).source := by
    simpa [prodChartedSpace_chartAt] using hchart234.2
  have hchart3 : p.2.2.1 ∈ (chartAt ℝ p₀.2.2.1).source := by
    simpa [prodChartedSpace_chartAt] using hchart34.1
  have h1 := TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt
    (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ))) hchart123 z
  have h2 := TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt
    (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod 𝓘(ℝ)) hchart234 z.2
  have h3 := TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt
    (I := 𝓘(ℝ)) (J := 𝓘(ℝ)) hchart34 z.2.2
  rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply] at h1 h2 h3
  have hphi : ∀ u : ℝ,
      (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) p₀.2.2.1).symmL ℝ p.2.2.1 u = u := by
    have hinv := TauCeti.Manifold.inverse_mfderiv_extChartAt (I := 𝓘(ℝ)) p₀.2.2.1
      (by simpa [extChartAt_source] using hchart3)
    have hmf : mfderiv 𝓘(ℝ) 𝓘(ℝ) (extChartAt 𝓘(ℝ) p₀.2.2.1) p.2.2.1 =
        ContinuousLinearMap.id ℝ ℝ := by
      have heq : (extChartAt 𝓘(ℝ) p₀.2.2.1 : AddCircle (2 * Real.pi) → ℝ) =
          chartAt ℝ p₀.2.2.1 := by
        ext y
        simp [extChartAt]
      rw [heq]
      exact AddCircle.mfderiv_of_coe_apply
        (fun y hy ↦ AddCircle.coe_apply_of_mem_atlas (chart_mem_atlas ℝ p₀.2.2.1) hy) hchart3
    have hinv' : (mfderiv 𝓘(ℝ) 𝓘(ℝ) (extChartAt 𝓘(ℝ) p₀.2.2.1) p.2.2.1 : ℝ →L[ℝ] ℝ).inverse =
        (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) p₀.2.2.1).symmL ℝ p.2.2.1 := hinv
    have hinv_id : ContinuousLinearMap.id ℝ ℝ =
        (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) p₀.2.2.1).symmL ℝ p.2.2.1 := by
      have hcongr : (mfderiv 𝓘(ℝ) 𝓘(ℝ) (extChartAt 𝓘(ℝ) p₀.2.2.1) p.2.2.1 : ℝ →L[ℝ] ℝ) =
          ContinuousLinearMap.id ℝ ℝ := hmf
      have h1 : (ContinuousLinearMap.id ℝ ℝ).inverse =
          (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) p₀.2.2.1).symmL ℝ p.2.2.1 := by
        rw [← hcongr]
        exact hinv'
      exact ContinuousLinearMap.inverse_id.symm.trans h1
    intro u
    exact congrArg (fun f : ℝ →L[ℝ] ℝ ↦ f u) hinv_id.symm
  have h1f : ((trivializationAt (ℝ × ℝ × ℝ × ℝ) (TangentSpace srModel) p₀).symmL ℝ p z).1 =
      z.1 := by
    have hf := congrArg Prod.fst h1
    rw [TangentBundle.symmL_model_space] at hf
    exact hf
  have h1s : ((trivializationAt (ℝ × ℝ × ℝ × ℝ) (TangentSpace srModel) p₀).symmL ℝ p z).2 =
      (trivializationAt (ℝ × ℝ × ℝ) (TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ))))
        p₀.2).symmL ℝ p.2 z.2 := congrArg Prod.snd h1
  have h2f : ((trivializationAt (ℝ × ℝ × ℝ) (TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ))))
        p₀.2).symmL ℝ p.2 z.2).1 =
      (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) p₀.2.1).symmL ℝ p.2.1 z.2.1 :=
    congrArg Prod.fst h2
  have h2s : ((trivializationAt (ℝ × ℝ × ℝ) (TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ))))
        p₀.2).symmL ℝ p.2 z.2).2 =
      (trivializationAt (ℝ × ℝ) (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)))
        p₀.2.2).symmL ℝ p.2.2 z.2.2 := congrArg Prod.snd h2
  have h3f : ((trivializationAt (ℝ × ℝ) (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)))
        p₀.2.2).symmL ℝ p.2.2 z.2.2).1 =
      (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) p₀.2.2.1).symmL ℝ p.2.2.1 z.2.2.1 :=
    congrArg Prod.fst h3
  have h3s : ((trivializationAt (ℝ × ℝ) (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)))
        p₀.2.2).symmL ℝ p.2.2 z.2.2).2 =
      (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) p₀.2.2.2).symmL ℝ p.2.2.2 z.2.2.2 :=
    congrArg Prod.snd h3
  apply Prod.ext h1f
  apply Prod.ext
  · exact (congrArg Prod.fst h1s).trans (h2f.trans (hprad z.2.1))
  · apply Prod.ext
    · exact (congrArg Prod.fst ((congrArg Prod.snd h1s).trans h2s)).trans (h3f.trans (hphi z.2.2.1))
    · refine (congrArg Prod.snd ((congrArg Prod.snd h1s).trans h2s)).trans (h3s.trans ?_)
      rw [TangentBundle.symmL_model_space]
      rfl

/-- Scoped topology instance on the `1`-form bundle over `srManifold` so that nested bilinear-form
bundle topology synthesis stays well below `synthInstance.maxSize`. -/
scoped instance instTopologicalSpaceSR1FormBundle :
    TopologicalSpace (Bundle.TotalSpace ((ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ)
      fun x : srManifold ↦ TangentSpace srModel x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    (ℝ × ℝ × ℝ × ℝ) (TangentSpace srModel) ℝ (fun _ : srManifold ↦ ℝ)

/-- The Som–Raychaudhuri cosmic string metric (Eq. `(2)` / `(Som metric)` of `arXiv:2208.00171v1`)
as a smooth symmetric nondegenerate metric on `srManifold = ℝ × ℝ_{>0} × S¹ × ℝ`. -/
def somRaychaudhuriMetric {α : ℝ} (hα : α ≠ 0) (Ω : ℝ) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := srModel) (M := srManifold) where
  toContMDiffSection :=
    { toFun := fun p ↦ (srBilin α Ω (p.2.1 : ℝ) :
        TangentSpace srModel p →L[ℝ] TangentSpace srModel p →L[ℝ] ℝ)
      contMDiff_toFun := fun p₀ ↦ (contMDiffAt_section_iff p₀).2 <| by
        have hsmooth : ContMDiffAt srModel 𝓘(ℝ, (ℝ × ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ)
            ∞ (fun p : srManifold ↦ srBilin α Ω (p.2.1 : ℝ)) p₀ :=
          (contDiff_srBilin α Ω).contMDiff.contMDiffAt.comp p₀
            (contMDiff_subtype_val.contMDiffAt.comp p₀
              (contMDiffAt_fst.comp p₀ contMDiffAt_snd))
        refine hsmooth.congr_of_eventuallyEq ?_
        filter_upwards [eventually_symmL_srManifold_trivializationAt_eq p₀] with p ⟨hpbase, hsymm⟩
        refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
        let b : TangentSpace srModel p →L[ℝ] TangentSpace srModel p →L[ℝ] ℝ :=
          srBilin α Ω (p.2.1 : ℝ)
        change ((trivializationAt ((ℝ × ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ)
          (fun y : srManifold ↦ TangentSpace srModel y →L[ℝ] TangentSpace srModel y →L[ℝ] ℝ) p₀)
          ⟨p, b⟩).2 v w = srBilin α Ω (p.2.1 : ℝ) v w
        simp only [hom_trivializationAt_apply]
        rw [inCoordinates_apply_eq₂ hpbase hpbase (by simp)]
        simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
          LinearMap.id_apply]
        have hv : (trivializationAt (ℝ × ℝ × ℝ × ℝ) (TangentSpace srModel) p₀).symm p v = v := by
          rw [← Bundle.Trivialization.symmL_apply _ (R := ℝ) hpbase v]
          exact hsymm v
        have hw : (trivializationAt (ℝ × ℝ × ℝ × ℝ) (TangentSpace srModel) p₀).symm p w = w := by
          rw [← Bundle.Trivialization.symmL_apply _ (R := ℝ) hpbase w]
          exact hsymm w
        rw [hv, hw]
        rfl }
  symm p := ⟨fun v w ↦ by
    let v' : ℝ × ℝ × ℝ × ℝ := v
    let w' : ℝ × ℝ × ℝ × ℝ := w
    change srBilin α Ω (p.2.1 : ℝ) v' w' = srBilin α Ω (p.2.1 : ℝ) w' v'
    simp only [srBilin_apply]
    ring⟩
  nondegenerate p := by
    have hr : (p.2.1 : ℝ) ≠ 0 := p.2.1.property.ne'
    refine ⟨fun v hv ↦ srBilin_left_nondeg hα hr Ω fun y ↦ hv y,
      fun v hv ↦ srBilin_left_nondeg hα hr Ω fun y ↦ ?_⟩
    let v' : ℝ × ℝ × ℝ × ℝ := v
    have hy := hv y
    change srBilin α Ω (p.2.1 : ℝ) y v' = 0 at hy
    change srBilin α Ω (p.2.1 : ℝ) v' y = 0
    rw [← hy, srBilin_apply, srBilin_apply]
    ring

/-- Pointwise evaluation of `somRaychaudhuriMetric` in cylindrical tangent coordinates
`(v_t, v_r, v_φ, v_z)`. -/
@[simp]
theorem somRaychaudhuriMetric_apply {α : ℝ} (hα : α ≠ 0) (Ω : ℝ) (p : srManifold)
    (v w : TangentSpace srModel p) :
    somRaychaudhuriMetric hα Ω p v w =
      -((v : ℝ × ℝ × ℝ × ℝ).1 + α * Ω * (p.2.1 : ℝ) ^ 2 * (v : ℝ × ℝ × ℝ × ℝ).2.2.1) *
          ((w : ℝ × ℝ × ℝ × ℝ).1 + α * Ω * (p.2.1 : ℝ) ^ 2 * (w : ℝ × ℝ × ℝ × ℝ).2.2.1) +
        (v : ℝ × ℝ × ℝ × ℝ).2.1 * (w : ℝ × ℝ × ℝ × ℝ).2.1 +
        α ^ 2 * (p.2.1 : ℝ) ^ 2 * (v : ℝ × ℝ × ℝ × ℝ).2.2.1 * (w : ℝ × ℝ × ℝ × ℝ).2.2.1 +
        (v : ℝ × ℝ × ℝ × ℝ).2.2.2 * (w : ℝ × ℝ × ℝ × ℝ).2.2.2 :=
  srBilin_apply α Ω (p.2.1 : ℝ) v w

private lemma somRaychaudhuriCovMatrix_eq (α Ω r : ℝ) :
    somRaychaudhuriCovMatrix α Ω r =
      ![![-1, 0, -(α * Ω * r ^ 2), 0],
        ![0, 1, 0, 0],
        ![-(α * Ω * r ^ 2), 0, α ^ 2 * r ^ 2 * (1 - Ω ^ 2 * r ^ 2), 0],
        ![0, 0, 0, 1]] := by
  have hs := somRaychaudhuriCovMatrix_isSymm α Ω r
  let f := Matrix.toBilin' (somRaychaudhuriCovMatrix α Ω r)
  ext i j
  have hp : 2 * somRaychaudhuriCovMatrix α Ω r i j =
      f (Pi.single i 1 + Pi.single j 1) (Pi.single i 1 + Pi.single j 1) -
        f (Pi.single i 1) (Pi.single i 1) - f (Pi.single j 1) (Pi.single j 1) := by
    simp only [f, Matrix.toBilin'_apply]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four] <;>
      linarith [hs.apply 0 1, hs.apply 0 2, hs.apply 0 3,
        hs.apply 1 2, hs.apply 1 3, hs.apply 2 3]
  simp only [f, somRaychaudhuriCovMatrix_quadForm] at hp
  fin_cases i <;> fin_cases j <;> simp at hp ⊢ <;> linarith

/-- Evaluating `somRaychaudhuriMetric hα Ω p` on the standard coordinate basis vectors `srCoordVec`
reproduces the covariant metric matrix `somRaychaudhuriCovMatrix α Ω (p.2.1 : ℝ)` (`Eq. (3)`). -/
theorem somRaychaudhuriMetric_matrix_eq {α : ℝ} (hα : α ≠ 0) (Ω : ℝ) (p : srManifold)
    (i j : Fin 4) :
    somRaychaudhuriMetric hα Ω p (srCoordVec i) (srCoordVec j) =
      somRaychaudhuriCovMatrix α Ω (p.2.1 : ℝ) i j := by
  let vi : TangentSpace srModel p := srCoordVec i
  let vj : TangentSpace srModel p := srCoordVec j
  change somRaychaudhuriMetric hα Ω p vi vj = somRaychaudhuriCovMatrix α Ω (p.2.1 : ℝ) i j
  rw [somRaychaudhuriMetric_apply, somRaychaudhuriCovMatrix_eq]
  fin_cases i <;> fin_cases j <;> simp [vi, vj]; ring

/-- When `α = 1` and `Ω = 0`, `somRaychaudhuriMetric` reduces to the flat Minkowski metric in
cylindrical coordinates `(t, r, φ, z)` (`main.tex`, Section 1). -/
theorem somRaychaudhuriMetric_minkowski_cylindrical (p : srManifold)
    (v w : TangentSpace srModel p) :
    somRaychaudhuriMetric one_ne_zero 0 p v w =
      -(v : ℝ × ℝ × ℝ × ℝ).1 * (w : ℝ × ℝ × ℝ × ℝ).1 +
        (v : ℝ × ℝ × ℝ × ℝ).2.1 * (w : ℝ × ℝ × ℝ × ℝ).2.1 +
        (p.2.1 : ℝ) ^ 2 * (v : ℝ × ℝ × ℝ × ℝ).2.2.1 * (w : ℝ × ℝ × ℝ × ℝ).2.2.1 +
        (v : ℝ × ℝ × ℝ × ℝ).2.2.2 * (w : ℝ × ℝ × ℝ × ℝ).2.2.2 := by
  rw [somRaychaudhuriMetric_apply]
  ring

/-! ### 3. Time Orientation, Signature `(3, 1)`, and Critical Radius -/

/-- Canonical future time orientation `∂_t = (1, 0, 0, 0)` on the Som–Raychaudhuri spacetime. -/
def somRaychaudhuriTimeOrientation {α : ℝ} (hα : α ≠ 0) (Ω : ℝ) :
    TauCeti.Manifold.TimeOrientation (somRaychaudhuriMetric hα Ω) where
  timeField :=
    { toFun := fun p ↦ (((1 : ℝ), 0, 0, 0) : TangentSpace srModel p)
      contMDiff_toFun := fun p₀ ↦ (contMDiffAt_section_iff p₀).2 <|
        (contMDiffAt_const (c := ((1 : ℝ), 0, 0, 0))).congr_of_eventuallyEq <| by
          filter_upwards [eventually_symmL_srManifold_trivializationAt_eq p₀] with p
            ⟨hpbase, hsymm⟩
          change ((trivializationAt (ℝ × ℝ × ℝ × ℝ) (TangentSpace srModel) p₀)
            ⟨p, (((1 : ℝ), 0, 0, 0) : TangentSpace srModel p)⟩).2 = ((1 : ℝ), 0, 0, 0)
          have hsymm' : (trivializationAt (ℝ × ℝ × ℝ × ℝ) (TangentSpace srModel) p₀).symm
              p ((1 : ℝ), 0, 0, 0) = ((1 : ℝ), 0, 0, 0) := by
            rw [← Bundle.Trivialization.symmL_apply _ (R := ℝ) hpbase ((1 : ℝ), 0, 0, 0)]
            exact hsymm ((1 : ℝ), 0, 0, 0)
          have hmk : (⟨p, (((1 : ℝ), 0, 0, 0) : TangentSpace srModel p)⟩ :
              Bundle.TotalSpace (ℝ × ℝ × ℝ × ℝ) (TangentSpace srModel)) =
              ⟨p, (trivializationAt (ℝ × ℝ × ℝ × ℝ) (TangentSpace srModel) p₀).symm
                p ((1 : ℝ), 0, 0, 0)⟩ :=
            congrArg (Bundle.TotalSpace.mk p) hsymm'.symm
          have happ := (trivializationAt (ℝ × ℝ × ℝ × ℝ) (TangentSpace srModel) p₀).apply_mk_symm
            hpbase ((1 : ℝ), 0, 0, 0)
          rw [hmk]
          exact congrArg Prod.snd happ }
  timelike p := by
    rw [somRaychaudhuriMetric_apply]
    change -(1 + α * Ω * (p.2.1 : ℝ) ^ 2 * 0) * (1 + α * Ω * (p.2.1 : ℝ) ^ 2 * 0) +
        0 * 0 + α ^ 2 * (p.2.1 : ℝ) ^ 2 * 0 * 0 + 0 * 0 < 0
    norm_num

/-- Coordinate representation of `somRaychaudhuriTimeOrientation`. -/
@[simp]
theorem somRaychaudhuriTimeOrientation_apply {α : ℝ} (hα : α ≠ 0) (Ω : ℝ) (p : srManifold) :
    (somRaychaudhuriTimeOrientation hα Ω p : ℝ × ℝ × ℝ × ℝ) = (1, 0, 0, 0) := by
  rw [somRaychaudhuriTimeOrientation.eq_1]
  rfl

/-- The Som–Raychaudhuri metric has Lorentzian signature `(3, 1)` everywhere on `srManifold`. -/
theorem isLorentzianMetric_somRaychaudhuriMetric {α : ℝ} (hα : α ≠ 0) (Ω : ℝ) :
    TauCeti.Manifold.IsLorentzianMetric 3 (somRaychaudhuriMetric hα Ω) := by
  rw [TauCeti.Manifold.isLorentzianMetric_iff]
  intro p
  have hr : (p.2.1 : ℝ) ≠ 0 := p.2.1.property.ne'
  let Q₁ : QuadraticForm ℝ ℝ := QuadraticMap.sq
  let Q₃ : QuadraticForm ℝ (ℝ × ℝ × ℝ) := Q₁.prod (Q₁.prod Q₁)
  let Q₀ : QuadraticForm ℝ ((ℝ × ℝ × ℝ) × ℝ) := Q₃.prod (-Q₁)
  let e₀ : (ℝ × ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ) × ℝ :=
    { toFun := fun v ↦ ((v.2.1, α * (p.2.1 : ℝ) * v.2.2.1, v.2.2.2),
        v.1 + α * Ω * (p.2.1 : ℝ) ^ 2 * v.2.2.1)
      invFun := fun w ↦ (w.2 - α * Ω * (p.2.1 : ℝ) ^ 2 * (w.1.2.1 / (α * (p.2.1 : ℝ))),
        w.1.1, w.1.2.1 / (α * (p.2.1 : ℝ)), w.1.2.2)
      map_add' := fun u v ↦ by
        ext <;> simp <;> ring
      map_smul' := fun c v ↦ by
        ext <;> simp <;> ring
      left_inv := fun v ↦ by
        ext <;> simp [hα, hr]
      right_inv := fun w ↦ by
        ext <;> simp; field_simp }
  let e : (somRaychaudhuriMetric hα Ω p).toBilinForm.toQuadraticMap.IsometryEquiv Q₀ :=
    { toLinearEquiv := e₀
      map_app' := fun v ↦ by
        let v' : ℝ × ℝ × ℝ × ℝ := v
        change Q₀ (e₀ v') = somRaychaudhuriMetric hα Ω p v v
        rw [somRaychaudhuriMetric_apply]
        simp only [Q₀, Q₃, Q₁, e₀, QuadraticMap.prod_apply, neg_apply,
          QuadraticMap.sq_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        ring }
  have hpd1 : Q₁.PosDef := fun r hr0 ↦ by
    change (0 : ℝ) < r * r
    exact mul_self_pos.mpr hr0
  have hneg1 : sigNeg Q₁ = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Q₁).mp hpd1).1
  have hpos1 : sigPos Q₁ = 1 := by
    have hnd := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Q₁).mp hpd1).2
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q₁ hnd
    rw [hneg1, Module.finrank_self] at hsum
    omega
  have hpos3 : sigPos Q₃ = 3 := by
    dsimp only [Q₃]
    rw [QuadraticForm.sigPos_prod, QuadraticForm.sigPos_prod, hpos1]
  have hneg3 : sigNeg Q₃ = 0 := by
    dsimp only [Q₃]
    rw [QuadraticForm.sigNeg_prod, QuadraticForm.sigNeg_prod, hneg1]
  refine Prod.ext ?_ ?_
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_fst,
      QuadraticMap.Equivalent.sigPos_eq ⟨e⟩, QuadraticForm.sigPos_prod,
      sigPos_neg, hpos3, hneg1]
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_snd,
      QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩, QuadraticForm.sigNeg_prod,
      sigNeg_neg, hneg3, hpos1]

/-- For `α ≠ 0`, `Ω ≠ 0`, and `r > 0`, the azimuthal metric component `g_{φφ}(r)` becomes strictly
negative exactly beyond the Som–Raychaudhuri critical radius `r_c = 1 / |Ω|`. -/
theorem somRaychaudhuri_g22_neg_iff (α Ω r : ℝ) (hα : α ≠ 0) (hΩ : Ω ≠ 0) (hr : 0 < r) :
    somRaychaudhuriCovMatrix α Ω r 2 2 < 0 ↔ 1 / |Ω| < r := by
  rw [somRaychaudhuriCovMatrix_eq]
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have hpref : 0 < α ^ 2 * r ^ 2 := by positivity
  have hΩ_pos : 0 < |Ω| := abs_pos.mpr hΩ
  have hmul : α ^ 2 * r ^ 2 * (1 - Ω ^ 2 * r ^ 2) < 0 ↔ 1 < Ω ^ 2 * r ^ 2 := by
    constructor
    · intro h
      nlinarith
    · intro h
      exact mul_neg_of_pos_of_neg hpref (sub_neg.mpr h)
  have hsq : 1 < Ω ^ 2 * r ^ 2 ↔ 1 < |Ω| * r := by
    have heq : Ω ^ 2 * r ^ 2 = (|Ω| * r) ^ 2 := by rw [mul_pow, sq_abs]
    rw [heq]
    constructor
    · intro h
      nlinarith [mul_pos hΩ_pos hr]
    · intro h
      nlinarith [mul_pos hΩ_pos hr]
  rw [hmul, hsq, one_div, inv_lt_iff_one_lt_mul₀ hΩ_pos, mul_comm]

/-- The critical radius `r_c(μ̃) = (1 / μ̃) artanh(μ̃ / |Ω|)` of the general Gödel-type metric
converges to the Som–Raychaudhuri critical radius `r_c = 1 / |Ω|` as `μ̃ → 0`. -/
theorem tendsto_godelCriticalRadius_zero {Ω : ℝ} (hΩ : Ω ≠ 0) :
    Tendsto (fun μtilde : ℝ ↦ godelCriticalRadius Ω μtilde)
      (nhdsWithin 0 {0}ᶜ) (𝓝 (1 / |Ω|)) := by
  have hΩ_pos : 0 < |Ω| := abs_pos.mpr hΩ
  have h_artanh : HasDerivAt Real.artanh 1 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add 1
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_sub 1
    have hdiv : HasDerivAt (fun x : ℝ ↦ (1 + x) / (1 - x)) 2 0 :=
      (h1.div h2 (by norm_num)).congr_deriv (by norm_num)
    have hsqrt : HasDerivAt (fun x : ℝ ↦ √((1 + x) / (1 - x))) 1 0 :=
      (HasDerivAt.sqrt hdiv (by norm_num)).congr_deriv (by norm_num)
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log √((1 + x) / (1 - x))) 1 0 :=
      (HasDerivAt.log hsqrt (by norm_num)).congr_deriv (by norm_num)
    exact hlog
  have hcomp : HasDerivAt (fun μtilde : ℝ ↦ Real.artanh (μtilde / |Ω|)) (1 / |Ω|) 0 := by
    have hd : HasDerivAt (fun μtilde : ℝ ↦ μtilde / |Ω|) (1 / |Ω|) 0 :=
      ((hasDerivAt_id (0 : ℝ)).div_const |Ω|).congr_deriv (by ring)
    have h_artanh0 : HasDerivAt Real.artanh 1 (0 / |Ω|) := by
      rw [zero_div]
      exact h_artanh
    refine (h_artanh0.comp 0 hd).congr_deriv ?_
    rw [one_mul]
  have hsl := hcomp.tendsto_slope_zero
  simp only [zero_div, Real.artanh_zero, sub_zero, zero_add, smul_eq_mul] at hsl
  refine hsl.congr fun μtilde ↦ ?_
  rw [godelCriticalRadius_def, one_div, div_eq_inv_mul, mul_comm |Ω|⁻¹ μtilde]

/-! ### 4. Chronological Safety (`Ω = 0`, `r < r_c`) vs Closed Timelike Curves (`Ω ≠ 0`) -/

/-- Any future-pointing causal vector at a point satisfying `|Ω| * r < 1` (in particular, everywhere
when `Ω = 0`, or strictly inside the critical radius `r < 1 / |Ω|` when `Ω ≠ 0`) has strictly
positive `t`-component. -/
private theorem sr_futureCausal_t_pos {α : ℝ} (hα : α ≠ 0) (Ω : ℝ) {p : srManifold}
    (hr_sub : |Ω| * (p.2.1 : ℝ) < 1) {v : TangentSpace srModel p}
    (hv : TauCeti.Manifold.IsFutureCausalVector (somRaychaudhuriTimeOrientation hα Ω) p v) :
    0 < (v : ℝ × ℝ × ℝ × ℝ).1 := by
  have hr_pos : 0 < (p.2.1 : ℝ) := p.2.1.property
  rw [TauCeti.Manifold.isFutureCausalVector_iff, somRaychaudhuriMetric_apply,
    somRaychaudhuriMetric_apply, somRaychaudhuriTimeOrientation_apply] at hv
  rcases hv with ⟨hnorm, hfut⟩
  set r : ℝ := (p.2.1 : ℝ)
  set vt : ℝ := (v : ℝ × ℝ × ℝ × ℝ).1
  set vr : ℝ := (v : ℝ × ℝ × ℝ × ℝ).2.1
  set vphi : ℝ := (v : ℝ × ℝ × ℝ × ℝ).2.2.1
  set vz : ℝ := (v : ℝ × ℝ × ℝ × ℝ).2.2.2
  set A : ℝ := vt + α * Ω * r ^ 2 * vphi
  have hA_pos : 0 < A := by
    have hfut' : -A < 0 := by
      calc -A = -(1 + α * Ω * r ^ 2 * 0) * (vt + α * Ω * r ^ 2 * vphi) +
            0 * vr + α ^ 2 * r ^ 2 * 0 * vphi + 0 * vz := by
            dsimp only [A]
            ring
        _ < 0 := hfut
    linarith
  have hA_sq : (|α| * r * |vphi|) ^ 2 ≤ A ^ 2 := by
    have hnorm' : -A ^ 2 + vr ^ 2 + α ^ 2 * r ^ 2 * vphi ^ 2 + vz ^ 2 ≤ 0 := by
      calc -A ^ 2 + vr ^ 2 + α ^ 2 * r ^ 2 * vphi ^ 2 + vz ^ 2
          = -(vt + α * Ω * r ^ 2 * vphi) * (vt + α * Ω * r ^ 2 * vphi) +
              vr * vr + α ^ 2 * r ^ 2 * vphi * vphi + vz * vz := by
            dsimp only [A]
            ring
        _ ≤ 0 := hnorm
    have hvr : 0 ≤ vr ^ 2 := sq_nonneg vr
    have hvz : 0 ≤ vz ^ 2 := sq_nonneg vz
    have heq : (|α| * r * |vphi|) ^ 2 = α ^ 2 * r ^ 2 * vphi ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs, sq_abs]
    linarith
  have hA_ge : |α| * r * |vphi| ≤ A := by
    nlinarith [abs_nonneg α, hr_pos.le, abs_nonneg vphi, hA_pos.le]
  have hbound : |α * Ω * r ^ 2 * vphi| ≤ |α| * |Ω| * r ^ 2 * |vphi| := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos hr_pos]
  have hneg_ge : -(|α| * |Ω| * r ^ 2 * |vphi|) ≤ -(α * Ω * r ^ 2 * vphi) := by
    linarith [le_abs_self (α * Ω * r ^ 2 * vphi)]
  rcases eq_or_ne vphi 0 with hvphi0 | hvphi_ne
  · simpa [A, hvphi0] using hA_pos
  · have hα_pos : 0 < |α| := abs_pos.mpr hα
    have hvphi_pos : 0 < |vphi| := abs_pos.mpr hvphi_ne
    have hone_sub : 0 < 1 - |Ω| * r := sub_pos.mpr hr_sub
    have hprod : 0 < |α| * r * (1 - |Ω| * r) * |vphi| := by positivity
    have hvt_ge : |α| * r * (1 - |Ω| * r) * |vphi| ≤ vt := by
      calc |α| * r * (1 - |Ω| * r) * |vphi|
          = |α| * r * |vphi| - |α| * |Ω| * r ^ 2 * |vphi| := by ring
        _ ≤ A - α * Ω * r ^ 2 * vphi := by linarith
        _ = vt := by dsimp only [A]; ring
    exact lt_of_lt_of_le hprod hvt_ge

private theorem no_closed_futureCausalCurve_of_subcritical {α : ℝ} (hα : α ≠ 0) (Ω : ℝ)
    {γ : ℝ → srManifold} {a b : ℝ}
    (hγ : TauCeti.Manifold.IsFutureCausalCurveOn (somRaychaudhuriTimeOrientation hα Ω) γ a b)
    (hsub : ∀ t ∈ Icc a b, |Ω| * ((γ t).2.1 : ℝ) < 1) :
    γ a ≠ γ b := by
  intro hab
  have hstrict : (γ a).1 < (γ b).1 := by
    have hind : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b →
        TauCeti.Manifold.IsFutureCausalCurveOn (somRaychaudhuriTimeOrientation hα Ω) γ u v →
        (γ u).1 < (γ v).1 := by
      intro u v hau huv hvb hsub_curve
      refine hsub_curve.induction_on (P := fun x y ↦ a ≤ x → y ≤ b → (γ x).1 < (γ y).1)
        (fun x y hxy hsm hvel hax hyb ↦ ?_)
        (fun x z y hxz hzy ih₁ ih₂ hax hyb ↦
          (ih₁ hax (hzy.le.trans hyb)).trans (ih₂ (hax.trans hxz.le) hyb))
        hau hvb
      have hderiv : ∀ t ∈ Icc x y, 0 < derivWithin (fun s ↦ (γ s).1) (Icc x y) t := by
        intro t ht
        have ht_ab : t ∈ Icc a b := ⟨hax.trans ht.1, ht.2.trans hyb⟩
        have hmd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) srModel γ (Icc x y) t :=
          hsm.mdifferentiableOn (by simp) t ht
        have hf : MDifferentiableAt srModel 𝓘(ℝ) (Prod.fst : srManifold → ℝ) (γ t) :=
          (contMDiff_fst (n := ∞)).mdifferentiable (by simp) (γ t)
        have hmap := TauCeti.Manifold.curveVelocityWithin_map (I := srModel) (J := 𝓘(ℝ))
          (f := (Prod.fst : srManifold → ℝ)) hf (uniqueDiffOn_Icc hxy t ht) hmd
        have hfst : mfderiv srModel 𝓘(ℝ) (Prod.fst : srManifold → ℝ) (γ t)
            (TauCeti.Manifold.curveVelocityWithin srModel γ (Icc x y) t) =
            (TauCeti.Manifold.curveVelocityWithin srModel γ (Icc x y) t : ℝ × ℝ × ℝ × ℝ).1 := by
          rw [(hasMFDerivAt_fst (γ t)).mfderiv]
          rfl
        have hd_eq : derivWithin (fun s ↦ (γ s).1) (Icc x y) t =
            (TauCeti.Manifold.curveVelocityWithin srModel γ (Icc x y) t : ℝ × ℝ × ℝ × ℝ).1 := by
          rw [← TauCeti.Manifold.curveVelocityWithin_eq_derivWithin, ← hfst]
          exact hmap
        rw [hd_eq]
        exact sr_futureCausal_t_pos hα Ω (hsub t ht_ab) (hvel t ht)
      have hdiff : DifferentiableOn ℝ (fun s ↦ (γ s).1) (Icc x y) :=
        (contMDiffOn_iff_contDiffOn.mp (contMDiff_fst.comp_contMDiffOn hsm)).differentiableOn
          (by simp)
      have hmono := strictMonoOn_of_deriv_pos (convex_Icc x y) hdiff.continuousOn fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
        exact hderiv t (Ioo_subset_Icc_self ht)
      exact hmono (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) hxy
    exact hind a b le_rfl hγ.lt le_rfl hγ
  exact hstrict.ne (congrArg Prod.fst hab)

/-- At zero vorticity `Ω = 0`, the Som–Raychaudhuri cosmic string spacetime is causal: it admits
no closed future-pointing causal curves. -/
theorem isCausalSpacetime_somRaychaudhuriMetric_zero {α : ℝ} (hα : α ≠ 0) :
    TauCeti.Manifold.IsCausalSpacetime (somRaychaudhuriTimeOrientation hα 0) := by
  rw [TauCeti.Manifold.isCausalSpacetime_iff_no_closed_futureCausalCurve]
  intro γ a b hγ
  exact no_closed_futureCausalCurve_of_subcritical hα 0 hγ fun t _ ↦ by simp

/-- Inside the chronologically safe region `r < 1 / |Ω|`, no closed future-pointing causal curve
can stay entirely in `{p : srManifold | |Ω| * (p.2.1 : ℝ) < 1}`. -/
theorem somRaychaudhuri_no_closed_causalCurve_lt_criticalRadius {α : ℝ} (hα : α ≠ 0) (Ω : ℝ)
    {γ : ℝ → srManifold} {a b : ℝ}
    (hγ : TauCeti.Manifold.IsFutureCausalCurveOn (somRaychaudhuriTimeOrientation hα Ω) γ a b)
    (hsub : ∀ t ∈ Icc a b, |Ω| * ((γ t).2.1 : ℝ) < 1) :
    γ a ≠ γ b :=
  no_closed_futureCausalCurve_of_subcritical hα Ω hγ hsub

/-- For any nonzero vorticity `Ω ≠ 0` (and `α ≠ 0`), the Som–Raychaudhuri spacetime admits a
closed future-pointing timelike curve at radius `r₀ = 2 / |Ω| > r_c`, hence is not causal. -/
theorem not_isCausalSpacetime_somRaychaudhuriMetric {α Ω : ℝ} (hα : α ≠ 0) (hΩ : Ω ≠ 0) :
    ¬ TauCeti.Manifold.IsCausalSpacetime (somRaychaudhuriTimeOrientation hα Ω) := by
  rw [TauCeti.Manifold.isCausalSpacetime_iff_no_closed_futureCausalCurve]
  push Not
  let r₀ : ℝ := 2 / |Ω|
  have hΩ_pos : 0 < |Ω| := abs_pos.mpr hΩ
  have hr₀_pos : 0 < r₀ := by positivity
  let r₀pt : srRadialDomain := ⟨r₀, hr₀_pos⟩
  let σ : ℝ := if 0 < α * Ω then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by
    dsimp only [σ]
    split_ifs <;> norm_num
  have hσαΩ : σ * (α * Ω) = |α * Ω| := by
    dsimp only [σ]
    split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · push Not at h
      rw [neg_one_mul, abs_of_nonpos h]
  let γ : ℝ → srManifold := fun s ↦ (0, r₀pt, ((σ * s : ℝ) : AddCircle (2 * Real.pi)), 0)
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) srModel ∞ γ := by
    have hphi : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (fun s : ℝ ↦ ((σ * s : ℝ) : AddCircle (2 * Real.pi))) :=
      (AddCircle.contMDiff_coe (2 * Real.pi) ∞).comp (contDiff_const.mul contDiff_id).contMDiff
    exact contMDiff_const.prodMk (contMDiff_const.prodMk (hphi.prodMk contMDiff_const))
  refine ⟨γ, 0, 2 * Real.pi, ?_, ?_⟩
  · refine TauCeti.Manifold.IsFutureTimelikeCurve.isFutureCausalCurveOn
      ((TauCeti.Manifold.isFutureTimelikeCurve_iff _ _).mpr ⟨hγ_smooth, fun s ↦ ?_⟩)
      Real.two_pi_pos
    have hphi_deriv : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ)
        (fun x : ℝ ↦ ((σ * x : ℝ) : AddCircle (2 * Real.pi))) s
        ((1 : ℝ →L[ℝ] ℝ).smulRight σ) := by
      have hc : HasDerivAt (fun x : ℝ ↦ σ * x) σ s := by
        simpa using (hasDerivAt_id s).const_mul σ
      have hcomp := (AddCircle.hasMFDerivAt_coe (2 * Real.pi) (σ * s)).comp s
        hc.hasFDerivAt.hasMFDerivAt
      refine hcomp.congr_mfderiv (ContinuousLinearMap.ext fun u ↦ ?_)
      rfl
    let vT : TangentSpace srModel (γ s) := ((0 : ℝ), (0 : ℝ), σ, (0 : ℝ))
    have hγ_deriv : HasMFDerivAt 𝓘(ℝ, ℝ) srModel γ s ((1 : ℝ →L[ℝ] ℝ).smulRight vT) := by
      have h34 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ).prod 𝓘(ℝ))
          (fun x : ℝ ↦ (((σ * x : ℝ) : AddCircle (2 * Real.pi)), (0 : ℝ))) s
          ((1 : ℝ →L[ℝ] ℝ).smulRight (σ, (0 : ℝ))) := by
        refine (hphi_deriv.prodMk (hasMFDerivAt_const (0 : ℝ) s)).congr_mfderiv
          (ContinuousLinearMap.ext fun u ↦ ?_)
        apply Prod.ext
        · rfl
        · change (0 : ℝ) = (1 : ℝ →L[ℝ] ℝ) u • (0 : ℝ)
          simp
      have h234 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ)))
          (fun x : ℝ ↦ (r₀pt, ((σ * x : ℝ) : AddCircle (2 * Real.pi)), (0 : ℝ))) s
          ((1 : ℝ →L[ℝ] ℝ).smulRight ((0 : ℝ), σ, (0 : ℝ))) := by
        refine ((hasMFDerivAt_const r₀pt s).prodMk h34).congr_mfderiv
          (ContinuousLinearMap.ext fun u ↦ ?_)
        apply Prod.ext
        · change (0 : ℝ) = (1 : ℝ →L[ℝ] ℝ) u • (0 : ℝ)
          simp
        · rfl
      refine ((hasMFDerivAt_const (0 : ℝ) s).prodMk h234).congr_mfderiv
        (ContinuousLinearMap.ext fun u ↦ ?_)
      apply Prod.ext
      · change (0 : ℝ) = (1 : ℝ →L[ℝ] ℝ) u • (0 : ℝ)
        simp
      · rfl
    have hvel : TauCeti.Manifold.curveVelocity srModel γ s = vT := by
      rw [← TauCeti.Manifold.curveVelocityWithin_univ]
      exact TauCeti.Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt
        hγ_deriv.hasMFDerivWithinAt uniqueDiffWithinAt_univ
    rw [TauCeti.Manifold.isFutureTimelikeVector_iff, hvel, somRaychaudhuriMetric_apply,
      somRaychaudhuriMetric_apply, somRaychaudhuriTimeOrientation_apply]
    refine ⟨?_, ?_⟩
    · change -(0 + α * Ω * r₀ ^ 2 * σ) * (0 + α * Ω * r₀ ^ 2 * σ) +
          0 * 0 + α ^ 2 * r₀ ^ 2 * σ * σ + 0 * 0 < 0
      have hval : -(0 + α * Ω * r₀ ^ 2 * σ) * (0 + α * Ω * r₀ ^ 2 * σ) +
            0 * 0 + α ^ 2 * r₀ ^ 2 * σ * σ + 0 * 0 = -(12 * α ^ 2 / Ω ^ 2) := by
        calc -(0 + α * Ω * r₀ ^ 2 * σ) * (0 + α * Ω * r₀ ^ 2 * σ) +
              0 * 0 + α ^ 2 * r₀ ^ 2 * σ * σ + 0 * 0
            = α ^ 2 * r₀ ^ 2 * (1 - Ω ^ 2 * r₀ ^ 2) * σ ^ 2 := by ring
          _ = α ^ 2 * r₀ ^ 2 * (1 - Ω ^ 2 * r₀ ^ 2) := by rw [hσ_sq, mul_one]
          _ = -(12 * α ^ 2 / Ω ^ 2) := by
              dsimp only [r₀]
              rw [div_pow, sq_abs]
              field_simp [hΩ]
              ring
      rw [hval]
      have hpos : 0 < 12 * α ^ 2 / Ω ^ 2 := by positivity
      linarith
    · change -(1 + α * Ω * r₀ ^ 2 * 0) * (0 + α * Ω * r₀ ^ 2 * σ) +
          0 * 0 + α ^ 2 * r₀ ^ 2 * 0 * σ + 0 * 0 < 0
      have hval : -(1 + α * Ω * r₀ ^ 2 * 0) * (0 + α * Ω * r₀ ^ 2 * σ) +
            0 * 0 + α ^ 2 * r₀ ^ 2 * 0 * σ + 0 * 0 = -(|α * Ω| * r₀ ^ 2) := by
        calc -(1 + α * Ω * r₀ ^ 2 * 0) * (0 + α * Ω * r₀ ^ 2 * σ) +
              0 * 0 + α ^ 2 * r₀ ^ 2 * 0 * σ + 0 * 0
            = -(σ * (α * Ω) * r₀ ^ 2) := by ring
          _ = -(|α * Ω| * r₀ ^ 2) := by rw [hσαΩ]
      rw [hval]
      have hpos : 0 < |α * Ω| * r₀ ^ 2 := by positivity
      linarith
  · simp only [γ, mul_zero, AddCircle.coe_zero]
    congr 1
    congr 1
    congr 1
    dsimp only [σ]
    split_ifs
    · rw [one_mul, AddCircle.coe_period]
    · rw [neg_one_mul, AddCircle.coe_neg, AddCircle.coe_period, neg_zero]

end Papers.arxiv_2208_00171

end
