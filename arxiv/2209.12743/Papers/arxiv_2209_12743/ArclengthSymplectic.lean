module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Misha Bialy, "Effective rigidity away from the boundary for centrally-symmetric billiards",
arXiv:2209.12743, https://arxiv.org/abs/2209.12743 (published in Ergodic Theory and Dynamical
Systems, https://doi.org/10.1017/etds.2023.70). Original paper copyright (c) 2022 Misha Bialy,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2209_12743.ArclengthBilliard
public import Papers.arxiv_2209_12743.BetweenRegion
public import Papers.arxiv_2209_12743.EffectiveRigidity

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Arclength Symplectic Equivalence and Coherent Orientation Rigidity

This module establishes the symplectic coordinate equivalence between $(p, \varphi)$ and
arclength Birkhoff coordinates $(\cos\delta, s)$, the generating differential
$T^*\lambda - \lambda = \cos\delta_1\,ds_1 - \cos\delta_0\,ds_0 = dL$ of the chord length, $C^2$
regularity of the $4$-periodic invariant curve parametrizations $\varphi(\psi)$ and $\psi(\varphi)$
(Corollary 2.3), and the dynamical rigidity criterion in arclength coordinates with coherent
orientation $ds > 0$ (Corollary 1.3) from Misha Bialy's paper *Effective rigidity
away from the boundary for centrally-symmetric billiards* (`arXiv:2209.12743`).

## Main declarations

- `Papers.arxiv_2209_12743.arclengthBirkhoffCoord`,
  `Papers.arxiv_2209_12743.arclengthBirkhoffCoord_angularToSymplectic`: arclength Birkhoff
  coordinates $(\cos\delta, s)$ on the billiard phase cylinder.
- `Papers.arxiv_2209_12743.arclengthActionPotential`,
  `Papers.arxiv_2209_12743.periodic_arclengthActionPotential_fst`,
  `Papers.arxiv_2209_12743.liouville_one_form_diff_eq_fderiv`,
  `Papers.arxiv_2209_12743.chordLengthGenFunc_generating_differential`: exact $1$-form relation
  $\cos\delta\,ds - p\,d\varphi = dF$ and generating differential $T^*\lambda - \lambda = dL$.
- `Papers.arxiv_2209_12743.det_fderiv_arclengthBirkhoffCoord`,
  `Papers.arxiv_2209_12743.injOn_arclengthBirkhoffCoord`,
  `Papers.arxiv_2209_12743.volume_image_arclengthBirkhoffCoord`: unit Jacobian determinant
  $\det D(\cos\delta, s) = 1$, injectivity, and Lebesgue measure equivalence on phase space.
- `Papers.arxiv_2209_12743.FourPeriodicInvariantCurve.contDiff_phiOfPsi_two`,
  `Papers.arxiv_2209_12743.FourPeriodicInvariantCurve.contDiff_psiOfPhi_two`: $C^2$ regularity of
  $\varphi(\psi)$ and $\psi(\varphi)$ along a $4$-periodic invariant curve (Corollary 2.3).
- `Papers.arxiv_2209_12743.isCircle_of_invariant_arclength_lineField`,
  `Papers.arxiv_2209_12743.circle_invariant_arclength_lineField`: **Corollary 1.3**
  with coherent orientation $ds > 0$ (established without even requiring measurability of `v`)
  and its concrete circular witness (which also checks measurability of `v`).

## Source correspondence

- Section 1 (symplectic coordinates $(\cos\delta, s)$, $T^*\lambda - \lambda = dL$, invariant
  measure $\mu$): `arclengthBirkhoffCoord`, `chordLengthGenFunc_generating_differential`,
  `det_fderiv_arclengthBirkhoffCoord`, `volume_image_arclengthBirkhoffCoord`.
- Section 1 (**Corollary 1.3**): `isCircle_of_invariant_arclength_lineField`
  (without requiring measurability of `v`), `circle_invariant_arclength_lineField` (also checking
  measurability on the circle witness).
- Subsection 2.1 & Corollary 2.3 ($d\lambda = d\beta$ via $F(\psi, \delta)$, $C^2$ smoothness):
  `arclengthActionPotential`, `liouville_one_form_diff_eq_fderiv`, `contDiff_phiOfPsi_two`,
  `contDiff_psiOfPhi_two`.
-/

@[expose] public section

namespace Papers.arxiv_2209_12743

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Real

/-! ### Part 1: Arclength Birkhoff Coordinates and Generating Differentials -/

/-- Canonical Birkhoff arclength coordinates `(cos δ, s)` on the billiard phase cylinder. -/
noncomputable def arclengthBirkhoffCoord (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos (Dynamics.angularOfSymplectic γ.h z).2, arclengthCoord γ z)

/-- Definitional unfolding of `arclengthBirkhoffCoord`. -/
theorem arclengthBirkhoffCoord_def (γ : Geometry.SupportConvexCurve) :
    arclengthBirkhoffCoord γ = fun z ↦
      (Real.cos (Dynamics.angularOfSymplectic γ.h z).2, arclengthCoord γ z) :=
  rfl

/-- Evaluation formula for `arclengthBirkhoffCoord`. -/
@[simp, grind =]
theorem arclengthBirkhoffCoord_apply (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) :
    arclengthBirkhoffCoord γ z =
      (Real.cos (Dynamics.angularOfSymplectic γ.h z).2, arclengthCoord γ z) :=
  rfl

/-- Pullback of `arclengthBirkhoffCoord` along `Dynamics.angularToSymplectic γ.h` on
`Dynamics.angularStrip`. -/
theorem arclengthBirkhoffCoord_angularToSymplectic (γ : Geometry.SupportConvexCurve)
    {ψ δ : ℝ} (hq : (ψ, δ) ∈ Dynamics.angularStrip) :
    arclengthBirkhoffCoord γ (Dynamics.angularToSymplectic γ.h (ψ, δ)) =
      (Real.cos δ, arclengthParam γ ψ) := by
  rw [arclengthBirkhoffCoord_apply, arclengthCoord_apply,
    Dynamics.angularOfSymplectic_angularToSymplectic γ.contDiff_h γ.radiusOfCurvature_pos hq]

/-- Action potential $F(\psi, \delta) = h'(\psi)\cos\delta + h(\psi)\sin\delta$ whose exterior
derivative is $\cos\delta\,ds - p\,d\varphi$. -/
noncomputable def arclengthActionPotential (γ : Geometry.SupportConvexCurve) (ψ δ : ℝ) : ℝ :=
  deriv γ.h ψ * Real.cos δ + γ.h ψ * Real.sin δ

/-- Definitional unfolding of `arclengthActionPotential`. -/
theorem arclengthActionPotential_def (γ : Geometry.SupportConvexCurve) :
    arclengthActionPotential γ = fun ψ δ ↦ deriv γ.h ψ * Real.cos δ + γ.h ψ * Real.sin δ :=
  rfl

/-- Evaluation formula for `arclengthActionPotential`. -/
@[simp, grind =]
theorem arclengthActionPotential_apply (γ : Geometry.SupportConvexCurve) (ψ δ : ℝ) :
    arclengthActionPotential γ ψ δ = deriv γ.h ψ * Real.cos δ + γ.h ψ * Real.sin δ :=
  rfl

/-- `arclengthActionPotential γ · δ` is `2π`-periodic in the outer normal angle `ψ`. -/
theorem periodic_arclengthActionPotential_fst (γ : Geometry.SupportConvexCurve) (δ : ℝ) :
    Function.Periodic (fun ψ ↦ arclengthActionPotential γ ψ δ) (2 * Real.pi) := fun ψ ↦ by
  simp only [arclengthActionPotential_apply, γ.periodic_deriv_h ψ, γ.periodic_h ψ]

/-- Exact Liouville $1$-form relation $\cos\delta\,\rho(\psi)\,d\psi - p\,(d\psi - d\delta) =
dF(\psi, \delta)$ at any `(ψ, δ) : ℝ × ℝ`. -/
theorem liouville_one_form_diff_eq_fderiv (γ : Geometry.SupportConvexCurve)
    {ψ δ : ℝ} (v : ℝ × ℝ) :
    Real.cos δ * γ.radiusOfCurvature ψ * v.1 -
        (Dynamics.angularToSymplectic γ.h (ψ, δ)).1 * (v.1 - v.2) =
      fderiv ℝ (fun q : ℝ × ℝ ↦ arclengthActionPotential γ q.1 q.2) (ψ, δ) v := by
  have hd0 : HasDerivAt γ.h (deriv γ.h ψ) ψ :=
    ((γ.contDiff_h.differentiable two_ne_zero) ψ).hasDerivAt
  have hd1 : HasDerivAt (deriv γ.h) (deriv (deriv γ.h) ψ) ψ :=
    (γ.contDiff_h.differentiable_deriv_two ψ).hasDerivAt
  have hdh_f := hd1.hasFDerivAt.comp (ψ, δ) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hh_f := hd0.hasFDerivAt.comp (ψ, δ) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hcos_f :=
    (Real.hasDerivAt_cos δ).hasFDerivAt.comp (ψ, δ) (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hsin_f :=
    (Real.hasDerivAt_sin δ).hasFDerivAt.comp (ψ, δ) (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hF_f : HasFDerivAt (fun q : ℝ × ℝ ↦ arclengthActionPotential γ q.1 q.2) _ (ψ, δ) :=
    (hdh_f.mul hcos_f).add (hh_f.mul hsin_f)
  rw [hF_f.fderiv]
  simp [Dynamics.angularToSymplectic_apply, Dynamics.bmMomentumP_apply,
    Geometry.SupportConvexCurve.radiusOfCurvature_apply]
  ring

/-- Section 1 generating differential $T^*\lambda - \lambda = \cos\delta_1\,ds_1 -
\cos\delta_0\,ds_0 = dL$ along any billiard step `z ∈ Dynamics.billiardPhaseSpace γ.h`. -/
theorem chordLengthGenFunc_generating_differential (γ : Geometry.SupportConvexCurve)
    {z : ℝ × ℝ} (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) (w : ℝ × ℝ) :
    Real.cos (Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMap γ.h z)).2 *
        fderiv ℝ (arclengthCoord γ) (Dynamics.billiardMap γ.h z)
          (fderiv ℝ (Dynamics.billiardMap γ.h) z w) -
      Real.cos (Dynamics.angularOfSymplectic γ.h z).2 *
        fderiv ℝ (arclengthCoord γ) z w =
      fderiv ℝ (fun y : ℝ × ℝ ↦
        chordLengthGenFunc γ (arclengthCoord γ y)
          (arclengthCoord γ (Dynamics.billiardMap γ.h y))) z w := by
  have hU_open := Dynamics.isOpen_billiardPhaseSpace γ.continuous_h
  have hTz : Dynamics.billiardMap γ.h z ∈ Dynamics.billiardPhaseSpace γ.h :=
    (Dynamics.bijOn_billiardMap γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos).mapsTo hz
  set s₀ : ℝ := arclengthCoord γ z
  set s₁ : ℝ := arclengthCoord γ (Dynamics.billiardMap γ.h z)
  have hs_mem : s₁ - s₀ ∈ Ioo 0 γ.perimeter := by
    dsimp only [s₀, s₁]
    rw [arclengthCoord_apply, arclengthCoord_apply]
    exact (chord_vec_eq_length_smul_unitTangent γ hz).2.2.1
  have hopen_strip : IsOpen {p : ℝ × ℝ | p.2 - p.1 ∈ Ioo 0 γ.perimeter} :=
    (continuous_snd.sub continuous_fst).isOpen_preimage _ isOpen_Ioo
  have hL_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ chordLengthGenFunc γ p.1 p.2) (s₀, s₁) :=
    ((contDiffOn_chordLengthGenFunc γ).contDiffAt
      (hopen_strip.mem_nhds hs_mem)).differentiableAt two_ne_zero
  have hL_e1 : fderiv ℝ (fun p : ℝ × ℝ ↦ chordLengthGenFunc γ p.1 p.2) (s₀, s₁) (1, 0) =
      -Real.cos (Dynamics.angularOfSymplectic γ.h z).2 := by
    have hcurve : HasDerivAt (fun u : ℝ ↦ (u, s₁)) ((1 : ℝ), (0 : ℝ)) s₀ :=
      (hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ s₁)
    have hcomp := hL_diff.hasFDerivAt.comp_hasDerivAt s₀ hcurve
    exact hcomp.unique (hasDerivAt_chordLengthGenFunc_fst_step γ hz)
  have hL_e2 : fderiv ℝ (fun p : ℝ × ℝ ↦ chordLengthGenFunc γ p.1 p.2) (s₀, s₁) (0, 1) =
      Real.cos (Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMap γ.h z)).2 := by
    have hcurve : HasDerivAt (fun u : ℝ ↦ (s₀, u)) ((0 : ℝ), (1 : ℝ)) s₁ :=
      (hasDerivAt_const s₁ s₀).prodMk (hasDerivAt_id s₁)
    have hcomp := hL_diff.hasFDerivAt.comp_hasDerivAt s₁ hcurve
    exact hcomp.unique (hasDerivAt_chordLengthGenFunc_snd_step γ hz)
  have hT_diff : DifferentiableAt ℝ (Dynamics.billiardMap γ.h) z :=
    (((Dynamics.contDiffOn_billiardMap γ.contDiff_h γ.radiusOfCurvature_pos).contDiffAt
      (hU_open.mem_nhds hz)).differentiableAt one_ne_zero)
  have hs₀_diff : DifferentiableAt ℝ (arclengthCoord γ) z :=
    (hasFDerivAt_arclengthCoord γ hz).1
  have hs₁_diff : DifferentiableAt ℝ (arclengthCoord γ) (Dynamics.billiardMap γ.h z) :=
    (hasFDerivAt_arclengthCoord γ hTz).1
  have hpair_diff : HasFDerivAt
      (fun y : ℝ × ℝ ↦ (arclengthCoord γ y, arclengthCoord γ (Dynamics.billiardMap γ.h y)))
      ((fderiv ℝ (arclengthCoord γ) z).prod
        ((fderiv ℝ (arclengthCoord γ) (Dynamics.billiardMap γ.h z)).comp
          (fderiv ℝ (Dynamics.billiardMap γ.h) z))) z :=
    hs₀_diff.hasFDerivAt.prodMk (hs₁_diff.hasFDerivAt.comp z hT_diff.hasFDerivAt)
  have hcomp_all := hL_diff.hasFDerivAt.comp z hpair_diff
  have hw_eval := DFunLike.congr_fun hcomp_all.fderiv w
  dsimp only [Function.comp_def] at hw_eval
  rw [hw_eval, ContinuousLinearMap.comp_apply]
  set u₁ : ℝ := fderiv ℝ (arclengthCoord γ) z w
  set u₂ : ℝ := fderiv ℝ (arclengthCoord γ) (Dynamics.billiardMap γ.h z)
    (fderiv ℝ (Dynamics.billiardMap γ.h) z w)
  have hdecomp : (u₁, u₂) = u₁ • ((1 : ℝ), (0 : ℝ)) + u₂ • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have harg_eq : ((fderiv ℝ (arclengthCoord γ) z).prod
      ((fderiv ℝ (arclengthCoord γ) (Dynamics.billiardMap γ.h z)).comp
        (fderiv ℝ (Dynamics.billiardMap γ.h) z))) w = (u₁, u₂) := rfl
  rw [harg_eq, hdecomp, map_add, map_smul, map_smul, hL_e1, hL_e2, smul_eq_mul, smul_eq_mul]
  ring

/-! ### Part 2: Symplectic Jacobian Determinant and Measure Equivalence -/

private lemma det_prod_clm (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    L.det = (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
    (Pi.basisFun ℝ (Fin 2)).map (LinearEquiv.finTwoArrow ℝ ℝ)
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hb0 : b 0 = (1, 0) := by
    simp [b, LinearEquiv.finTwoArrow, Pi.basisFun_apply]
  have hb1 : b 1 = (0, 1) := by
    simp [b, LinearEquiv.finTwoArrow, Pi.basisFun_apply]
  have hrepr : ∀ v : ℝ × ℝ, (b.repr v) 0 = v.1 ∧ (b.repr v) 1 = v.2 := by
    intro v
    constructor <;> simp [b, LinearEquiv.finTwoArrow]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hb0, hb1,
    (hrepr (L (1, 0))).1, (hrepr (L (1, 0))).2, (hrepr (L (0, 1))).1, (hrepr (L (0, 1))).2]

private lemma differentiableAt_arclengthBirkhoffCoord (γ : Geometry.SupportConvexCurve)
    {z : ℝ × ℝ} (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) :
    DifferentiableAt ℝ (arclengthBirkhoffCoord γ) z := by
  have hang_cd : ContDiffOn ℝ 1 (Dynamics.angularOfSymplectic γ.h)
      (Dynamics.billiardPhaseSpace γ.h) :=
    Dynamics.contDiffOn_angularOfSymplectic γ.contDiff_h γ.radiusOfCurvature_pos
  have hang_diff : DifferentiableAt ℝ (Dynamics.angularOfSymplectic γ.h) z :=
    (hang_cd.contDiffAt ((Dynamics.isOpen_billiardPhaseSpace γ.continuous_h).mem_nhds hz)
      ).differentiableAt one_ne_zero
  have hcos_diff : DifferentiableAt ℝ (fun w : ℝ × ℝ ↦
      Real.cos (Dynamics.angularOfSymplectic γ.h w).2) z :=
    (Real.differentiableAt_cos).comp z hang_diff.snd
  have hs_diff : DifferentiableAt ℝ (arclengthCoord γ) z :=
    (hasFDerivAt_arclengthCoord γ hz).1
  exact hcos_diff.prodMk hs_diff

/-- Unit Jacobian determinant $\det D(\cos\delta, s)(z) = 1$ at every point
`z ∈ Dynamics.billiardPhaseSpace γ.h`. -/
theorem det_fderiv_arclengthBirkhoffCoord (γ : Geometry.SupportConvexCurve)
    {z : ℝ × ℝ} (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) :
    (fderiv ℝ (arclengthBirkhoffCoord γ) z).det = 1 := by
  set q := Dynamics.angularOfSymplectic γ.h z
  obtain ⟨hq, hqz⟩ := Dynamics.angularToSymplectic_angularOfSymplectic
    γ.contDiff_h γ.radiusOfCurvature_pos hz
  let g : ℝ × ℝ → ℝ × ℝ := fun u ↦ (Real.cos u.2, arclengthParam γ u.1)
  let G' : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((-Real.sin q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (γ.radiusOfCurvature q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hfst : HasFDerivAt (fun u : ℝ × ℝ ↦ u.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun u : ℝ × ℝ ↦ u.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hasFDerivAt_snd
  have hg_fd : HasFDerivAt g G' q :=
    ((Real.hasDerivAt_cos q.2).comp_hasFDerivAt q hsnd).prodMk
      ((hasDerivAt_arclengthParam γ q.1).comp_hasFDerivAt q hfst)
  have hdet_G' : G'.det = γ.radiusOfCurvature q.1 * Real.sin q.2 := by
    rw [det_prod_clm]
    simp only [G', ContinuousLinearMap.prod_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  have hf_at : HasFDerivAt (arclengthBirkhoffCoord γ)
      (fderiv ℝ (arclengthBirkhoffCoord γ) z) (Dynamics.angularToSymplectic γ.h q) := by
    have hf := (differentiableAt_arclengthBirkhoffCoord γ hz).hasFDerivAt
    rwa [hqz]
  have hcomp_fd : HasFDerivAt (arclengthBirkhoffCoord γ ∘ Dynamics.angularToSymplectic γ.h)
      ((fderiv ℝ (arclengthBirkhoffCoord γ) z).comp (Dynamics.angularToSymplecticFDeriv γ.h q))
      q :=
    hf_at.comp q (Dynamics.hasFDerivAt_angularToSymplectic γ.contDiff_h q)
  have hev : arclengthBirkhoffCoord γ ∘ Dynamics.angularToSymplectic γ.h =ᶠ[𝓝 q] g := by
    filter_upwards [Dynamics.isOpen_angularStrip.mem_nhds hq] with u hu
    exact arclengthBirkhoffCoord_angularToSymplectic γ hu
  have hclm_eq :
      (fderiv ℝ (arclengthBirkhoffCoord γ) z).comp (Dynamics.angularToSymplecticFDeriv γ.h q) =
        G' :=
    hcomp_fd.unique (hg_fd.congr_of_eventuallyEq hev)
  have hdet_eq :
      ((fderiv ℝ (arclengthBirkhoffCoord γ) z).comp
        (Dynamics.angularToSymplecticFDeriv γ.h q)).det = G'.det :=
    congrArg ContinuousLinearMap.det hclm_eq
  have hdet_comp :
      ((fderiv ℝ (arclengthBirkhoffCoord γ) z).comp
        (Dynamics.angularToSymplecticFDeriv γ.h q)).det =
      (fderiv ℝ (arclengthBirkhoffCoord γ) z).det *
        (Dynamics.angularToSymplecticFDeriv γ.h q).det := by
    simp [ContinuousLinearMap.det, LinearMap.det_comp]
  rw [hdet_comp, Dynamics.det_angularToSymplecticFDeriv, hdet_G',
    Geometry.SupportConvexCurve.radiusOfCurvature_apply] at hdet_eq
  have hρ_pos : 0 < γ.h q.1 + deriv (deriv γ.h) q.1 := by
    rw [← Geometry.SupportConvexCurve.radiusOfCurvature_apply]
    exact γ.radiusOfCurvature_pos q.1
  have hsin_pos : 0 < Real.sin q.2 := Real.sin_pos_of_pos_of_lt_pi hq.1 hq.2
  have hprod_ne : (γ.h q.1 + deriv (deriv γ.h) q.1) * Real.sin q.2 ≠ 0 :=
    (mul_pos hρ_pos hsin_pos).ne'
  exact mul_right_cancel₀ hprod_ne (hdet_eq.trans (one_mul _).symm)

/-- `arclengthBirkhoffCoord γ` is injective on `Dynamics.billiardPhaseSpace γ.h`. -/
theorem injOn_arclengthBirkhoffCoord (γ : Geometry.SupportConvexCurve) :
    Set.InjOn (arclengthBirkhoffCoord γ) (Dynamics.billiardPhaseSpace γ.h) := by
  intro z₁ hz₁ z₂ hz₂ heq
  set q₁ := Dynamics.angularOfSymplectic γ.h z₁
  set q₂ := Dynamics.angularOfSymplectic γ.h z₂
  obtain ⟨hq₁, hqz₁⟩ := Dynamics.angularToSymplectic_angularOfSymplectic
    γ.contDiff_h γ.radiusOfCurvature_pos hz₁
  obtain ⟨hq₂, hqz₂⟩ := Dynamics.angularToSymplectic_angularOfSymplectic
    γ.contDiff_h γ.radiusOfCurvature_pos hz₂
  have hcos_eq : Real.cos q₁.2 = Real.cos q₂.2 := by
    simpa [arclengthBirkhoffCoord_apply] using congrArg Prod.fst heq
  have hs_eq : arclengthParam γ q₁.1 = arclengthParam γ q₂.1 := by
    simpa [arclengthBirkhoffCoord_apply, arclengthCoord_apply] using congrArg Prod.snd heq
  have hδ : q₁.2 = q₂.2 :=
    Real.injOn_cos (Ioo_subset_Icc_self hq₁) (Ioo_subset_Icc_self hq₂) hcos_eq
  have hψ : q₁.1 = q₂.1 := (strictMono_arclengthParam γ).injective hs_eq
  have hq_eq : Dynamics.angularOfSymplectic γ.h z₁ = Dynamics.angularOfSymplectic γ.h z₂ :=
    Prod.ext hψ hδ
  rw [← hqz₁, ← hqz₂, hq_eq]

/-- Lebesgue measure equivalence between `(p, φ)` and arclength Birkhoff coordinates
`(cos δ, s)`: for every measurable `S ⊆ Dynamics.billiardPhaseSpace γ.h`,
`volume (arclengthBirkhoffCoord γ '' S) = volume S`. -/
theorem volume_image_arclengthBirkhoffCoord (γ : Geometry.SupportConvexCurve)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (hS_sub : S ⊆ Dynamics.billiardPhaseSpace γ.h) :
    MeasureTheory.volume (arclengthBirkhoffCoord γ '' S) = MeasureTheory.volume S := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hinj : InjOn (arclengthBirkhoffCoord γ) S :=
    (injOn_arclengthBirkhoffCoord γ).mono hS_sub
  have hf' : ∀ z ∈ S,
      HasFDerivWithinAt (arclengthBirkhoffCoord γ)
        (fderiv ℝ (arclengthBirkhoffCoord γ) z) S z := fun z hz ↦
    (differentiableAt_arclengthBirkhoffCoord γ (hS_sub hz)).hasFDerivAt.hasFDerivWithinAt
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hS hf' hinj]
  have h1 : ∀ z ∈ S, ENNReal.ofReal |(fderiv ℝ (arclengthBirkhoffCoord γ) z).det| = 1 := by
    intro z hz
    rw [det_fderiv_arclengthBirkhoffCoord γ (hS_sub hz), abs_one, ENNReal.ofReal_one]
  rw [setLIntegral_congr_fun hS h1, setLIntegral_one]

/-! ### Part 3: $C^2$ Regularity of $\varphi(\psi)$ and $\psi(\varphi)$ (Corollary 2.3) -/

namespace FourPeriodicInvariantCurve

/-- **Corollary 2.3 ($C^2$ smoothness of $\varphi(\psi)$)**: for centrally symmetric `γ`,
`ContDiff ℝ 2 α.phiOfPsi`. -/
theorem contDiff_phiOfPsi_two {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) :
    ContDiff ℝ 2 α.phiOfPsi := by
  have hsub : α.phiOfPsi = fun ψ ↦ ψ - α.angleProfile ψ :=
    funext fun ψ ↦ (α.sub_angleProfile_eq ψ).symm
  rw [hsub]
  exact contDiff_id.sub (α.contDiff_angleProfile hcs)

/-- **Corollary 2.3 ($C^2$ smoothness of $\psi(\varphi)$)**: for centrally symmetric `γ`,
`ContDiff ℝ 2 α.psiOfPhi`. -/
theorem contDiff_psiOfPhi_two {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) :
    ContDiff ℝ 2 α.psiOfPhi := by
  have hφ_cd2 : ContDiff ℝ 2 α.phiOfPsi := α.contDiff_phiOfPsi_two hcs
  have hφ_pos := (α.contDiff_phiOfPsi hcs).2
  rw [contDiff_iff_contDiffAt]
  intro φ
  set ψ := α.psiOfPhi φ
  have hφ_at : α.phiOfPsi ψ = φ := α.phiOfPsi_psiOfPhi φ
  have hd_at : HasDerivAt α.phiOfPsi (deriv α.phiOfPsi ψ) ψ :=
    ((hφ_cd2.differentiable two_ne_zero) ψ).hasDerivAt
  have hne : deriv α.phiOfPsi ψ ≠ 0 := (hφ_pos ψ).ne'
  have hca := hφ_cd2.contDiffAt (x := ψ)
  let f' : ℝ ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv α.phiOfPsi ψ) hne)
  have hf : HasFDerivAt α.phiOfPsi (f' : ℝ →L[ℝ] ℝ) ψ := hd_at
  have hstrict := hca.hasStrictFDerivAt hf two_ne_zero
  have hloc := hca.to_localInverse hf two_ne_zero
  have hev : α.psiOfPhi =ᶠ[𝓝 φ] hca.localInverse hf two_ne_zero := by
    have hright : ∀ᶠ x in 𝓝 (α.phiOfPsi ψ),
        α.phiOfPsi (hca.localInverse hf two_ne_zero x) = x :=
      hstrict.eventually_right_inverse
    rw [hφ_at] at hright
    filter_upwards [hright] with x hx
    have hinv := congrArg α.psiOfPhi hx
    change α.psiOfPhi (α.phiOfPsi (hca.localInverse hf two_ne_zero x)) = α.psiOfPhi x at hinv
    rw [α.psiOfPhi_phiOfPsi] at hinv
    exact hinv.symm
  rw [← hφ_at]
  exact hloc.congr_of_eventuallyEq (hφ_at ▸ hev)

end FourPeriodicInvariantCurve

/-! ### Part 4: Corollary 1.3 with Coherent Orientation `ds > 0` -/

/-- **Corollary 1.3**: if the restriction of the billiard map $T$ to $\mathcal{B}$
preserves a field of oriented lines with orientation chosen coherently by $ds > 0$, then $\gamma$
is a circle. -/
theorem isCircle_of_invariant_arclength_lineField
    {γ : Geometry.SupportConvexCurve} (α : FourPeriodicInvariantCurve γ)
    (hcs : γ.IsCentrallySymmetric) {v : ℝ × ℝ → ℝ × ℝ}
    (hv_pos : ∀ z ∈ betweenRegion γ α,
      0 < fderiv ℝ (arclengthCoord γ) z (v z))
    (hv_inv : ∀ z ∈ betweenRegion γ α,
      ∃ c : ℝ, 0 < c ∧
        fderiv ℝ (Dynamics.billiardMap γ.h) z (v z) = c • v (Dynamics.billiardMap γ.h z)) :
    γ.IsCircle := by
  have hv_snd_pos : ∀ z ∈ betweenRegion γ α, 0 < (v z).2 := by
    intro z hz
    set z₀ := Dynamics.billiardMapInv γ.h z
    have hz₀U : z₀ ∈ Dynamics.billiardPhaseSpace γ.h :=
      (Dynamics.bijOn_billiardMapInv γ.contDiff_h γ.periodic_h
        γ.radiusOfCurvature_pos).mapsTo hz.1
    have hTz₀ : Dynamics.billiardMap γ.h z₀ = z :=
      Dynamics.billiardMap_billiardMapInv γ.contDiff_h γ.periodic_h
        γ.radiusOfCurvature_pos hz.1
    have hz₀B : z₀ ∈ betweenRegion γ α := (betweenRegion_invariant α z₀).mpr (hTz₀ ▸ hz)
    obtain ⟨c, hc_pos, hDT⟩ := hv_inv z₀ hz₀B
    rw [hTz₀] at hDT
    have hbridge := chordStepLength_mul_fderiv_billiardMap_snd γ hz₀U (v z₀)
    rw [hTz₀, hDT, map_smul, smul_eq_mul] at hbridge
    obtain ⟨hq₀, _⟩ := Dynamics.angularToSymplectic_angularOfSymplectic
      γ.contDiff_h γ.radiusOfCurvature_pos hz₀U
    obtain ⟨hq₁, _⟩ := Dynamics.angularToSymplectic_angularOfSymplectic
      γ.contDiff_h γ.radiusOfCurvature_pos hz.1
    have hℓ_pos : 0 < chordStepLength γ z₀ := by
      rw [chordStepLength_apply]
      exact (chord_vec_eq_length_smul_unitTangent γ hz₀U).2.2.2.1
    have hrhs_pos : 0 <
        fderiv ℝ (arclengthCoord γ) z₀ (v z₀) *
            Real.sin (Dynamics.angularOfSymplectic γ.h z₀).2 +
          c * fderiv ℝ (arclengthCoord γ) z (v z) *
            Real.sin (Dynamics.angularOfSymplectic γ.h z).2 :=
      add_pos
        (mul_pos (hv_pos z₀ hz₀B) (Real.sin_pos_of_pos_of_lt_pi hq₀.1 hq₀.2))
        (mul_pos (mul_pos hc_pos (hv_pos z hz)) (Real.sin_pos_of_pos_of_lt_pi hq₁.1 hq₁.2))
    rw [← hbridge] at hrhs_pos
    have hc_snd_pos : 0 < (c • v z).2 := pos_of_mul_pos_right hrhs_pos hℓ_pos.le
    simp only [Prod.smul_snd, smul_eq_mul] at hc_snd_pos
    exact pos_of_mul_pos_right hc_snd_pos hc_pos.le
  let w : ℝ × ℝ → ℝ := fun z ↦ (v z).1 / (v z).2
  have hv_decomp : ∀ z ∈ betweenRegion γ α, v z = (v z).2 • (w z, 1) := fun z hz ↦ by
    have hne : (v z).2 ≠ 0 := (hv_snd_pos z hz).ne'
    ext
    · simp only [Prod.smul_fst, smul_eq_mul, w]
      exact (mul_div_cancel₀ _ hne).symm
    · simp
  have hw_pos : ∀ z ∈ betweenRegion γ α,
      0 < (fderiv ℝ (Dynamics.billiardMap γ.h) z (w z, 1)).2 := by
    intro z hz
    have hTzB : Dynamics.billiardMap γ.h z ∈ betweenRegion γ α :=
      (betweenRegion_invariant α z).mp hz
    obtain ⟨c, hc_pos, hDT⟩ := hv_inv z hz
    rw [hv_decomp z hz, map_smul] at hDT
    have hsnd := congrArg Prod.snd hDT
    simp only [Prod.smul_snd, smul_eq_mul] at hsnd
    have hrhs_pos : 0 < c * (v (Dynamics.billiardMap γ.h z)).2 :=
      mul_pos hc_pos (hv_snd_pos _ hTzB)
    rw [← hsnd] at hrhs_pos
    exact pos_of_mul_pos_right hrhs_pos (hv_snd_pos z hz).le
  have hw_inv : ∀ z ∈ betweenRegion γ α,
      (fderiv ℝ (Dynamics.billiardMap γ.h) z (w z, 1)).1 =
        w (Dynamics.billiardMap γ.h z) *
          (fderiv ℝ (Dynamics.billiardMap γ.h) z (w z, 1)).2 := by
    intro z hz
    have hTzB : Dynamics.billiardMap γ.h z ∈ betweenRegion γ α :=
      (betweenRegion_invariant α z).mp hz
    obtain ⟨c, _, hDT⟩ := hv_inv z hz
    rw [hv_decomp z hz, hv_decomp _ hTzB, map_smul, smul_smul] at hDT
    have hfst := congrArg Prod.fst hDT
    have hsnd := congrArg Prod.snd hDT
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one] at hfst hsnd
    have hne : (v z).2 ≠ 0 := (hv_snd_pos z hz).ne'
    apply mul_left_cancel₀ hne
    calc (v z).2 * (fderiv ℝ (Dynamics.billiardMap γ.h) z (w z, 1)).1
        = c * (v (Dynamics.billiardMap γ.h z)).2 * w (Dynamics.billiardMap γ.h z) := hfst
      _ = (v z).2 * (fderiv ℝ (Dynamics.billiardMap γ.h) z (w z, 1)).2 *
            w (Dynamics.billiardMap γ.h z) := by rw [← hsnd]
      _ = (v z).2 * (w (Dynamics.billiardMap γ.h z) *
            (fderiv ℝ (Dynamics.billiardMap γ.h) z (w z, 1)).2) := by ring
  exact isCircle_of_invariant_nonvertical_lineField α hcs hw_pos hw_inv

/-- Non-vacuity witness for **Corollary 1.3**: on a circle of radius `r > 0`, the
constant horizontal angular vector field `v _ = (0, 1)` is measurable, satisfies `ds(v) > 0`, and
is strictly invariant (`DT(v) = 1 • v`) on `betweenRegion`. -/
theorem circle_invariant_arclength_lineField (r : ℝ) (hr : 0 < r) :
    let γ := Geometry.SupportConvexCurve.circle r hr
    let v : ℝ × ℝ → ℝ × ℝ := fun _ ↦ ((0 : ℝ), (1 : ℝ))
    Measurable v ∧
      (∀ z ∈ betweenRegion γ (circleFourPeriodicCurve r hr),
        0 < fderiv ℝ (arclengthCoord γ) z (v z)) ∧
      (∀ z ∈ betweenRegion γ (circleFourPeriodicCurve r hr),
        fderiv ℝ (Dynamics.billiardMap γ.h) z (v z) =
          (1 : ℝ) • v (Dynamics.billiardMap γ.h z)) := by
  set γ := Geometry.SupportConvexCurve.circle r hr
  let v : ℝ × ℝ → ℝ × ℝ := fun _ ↦ ((0 : ℝ), (1 : ℝ))
  have hdγ : deriv γ.h = fun _ ↦ (0 : ℝ) := funext fun t ↦ by
    change deriv (fun _ ↦ r) t = 0; exact deriv_const t r
  have hshift : ∀ z ∈ Dynamics.billiardPhaseSpace γ.h, ∀ t : ℝ,
      Dynamics.billiardMap γ.h (z.1, z.2 + t) =
        ((Dynamics.billiardMap γ.h z).1, (Dynamics.billiardMap γ.h z).2 + t) := by
    intro z hz t
    set q := Dynamics.angularOfSymplectic γ.h z
    obtain ⟨hq, hqz⟩ := Dynamics.angularToSymplectic_angularOfSymplectic
      γ.contDiff_h γ.radiusOfCurvature_pos hz
    have hq_shift : (q.1 + t, q.2) ∈ Dynamics.angularStrip := hq
    have hΦ_shift : Dynamics.angularToSymplectic γ.h (q.1 + t, q.2) = (z.1, z.2 + t) := by
      have hp : (Dynamics.angularToSymplectic γ.h q).1 = z.1 := congrArg Prod.fst hqz
      have hφ : (Dynamics.angularToSymplectic γ.h q).2 = z.2 := congrArg Prod.snd hqz
      simp only [Dynamics.angularToSymplectic_apply, Dynamics.bmMomentumP_apply,
        γ, Geometry.SupportConvexCurve.circle_h, hdγ] at hp hφ ⊢
      ext
      · exact hp
      · linarith
    rw [← hΦ_shift,
      Dynamics.billiardMap_angularToSymplectic γ.contDiff_h γ.radiusOfCurvature_pos hq_shift,
      ← hqz, Dynamics.billiardMap_angularToSymplectic γ.contDiff_h γ.radiusOfCurvature_pos hq]
    ext
    · simp only [Dynamics.angularToNextSymplectic_apply, Dynamics.bmMomentumPPrime_apply,
        γ, Geometry.SupportConvexCurve.circle_h, hdγ, zero_mul, add_zero]
      rfl
    · simp only [Dynamics.angularToNextSymplectic_apply]
      ring
  have hDT_v : ∀ z ∈ Dynamics.billiardPhaseSpace γ.h,
      fderiv ℝ (Dynamics.billiardMap γ.h) z (0, 1) = (1 : ℝ) • v (Dynamics.billiardMap γ.h z) := by
    intro z hz
    have hT_diff : DifferentiableAt ℝ (Dynamics.billiardMap γ.h) z :=
      (((Dynamics.contDiffOn_billiardMap γ.contDiff_h γ.radiusOfCurvature_pos).contDiffAt
        ((Dynamics.isOpen_billiardPhaseSpace γ.continuous_h).mem_nhds hz)).differentiableAt
        one_ne_zero)
    have hT0 : HasFDerivAt (Dynamics.billiardMap γ.h)
        (fderiv ℝ (Dynamics.billiardMap γ.h) z) (z.1, z.2 + 0) := by
      simpa using hT_diff.hasFDerivAt
    have hcurve : HasDerivAt (fun t : ℝ ↦ (z.1, z.2 + t)) ((0 : ℝ), (1 : ℝ)) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) z.1).prodMk
        ((hasDerivAt_const (0 : ℝ) z.2).add (hasDerivAt_id (0 : ℝ)))
    have hcomp : HasDerivAt (fun t : ℝ ↦ Dynamics.billiardMap γ.h (z.1, z.2 + t))
        (fderiv ℝ (Dynamics.billiardMap γ.h) z (0, 1)) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ ↦ (z.1, z.2 + t)) 0 hT0 hcurve
    have hrhs : HasDerivAt
        (fun t : ℝ ↦ ((Dynamics.billiardMap γ.h z).1, (Dynamics.billiardMap γ.h z).2 + t))
        ((0 : ℝ), (1 : ℝ)) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (Dynamics.billiardMap γ.h z).1).prodMk
        ((hasDerivAt_const (0 : ℝ) (Dynamics.billiardMap γ.h z).2).add (hasDerivAt_id (0 : ℝ)))
    have heq := (hcomp.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ (hshift z hz t).symm)).unique hrhs
    simpa [v] using heq
  refine ⟨measurable_const, fun z hz ↦ ?_, fun z hz ↦ hDT_v z hz.1⟩
  have hds := (hasFDerivAt_arclengthCoord γ hz.1).2 (0, 1)
  have hDT_snd : (fderiv ℝ (Dynamics.billiardMap γ.h) z (0, 1)).2 = 1 := by
    rw [hDT_v z hz.1]; simp [v]
  dsimp only [v]
  rw [hds, hDT_snd]
  dsimp only
  have hρ_pos : 0 < (Geometry.SupportConvexCurve.circle r hr).radiusOfCurvature
      (Dynamics.angularOfSymplectic γ.h z).1 :=
    (Geometry.SupportConvexCurve.circle r hr).radiusOfCurvature_pos _
  linarith

end Papers.arxiv_2209_12743
