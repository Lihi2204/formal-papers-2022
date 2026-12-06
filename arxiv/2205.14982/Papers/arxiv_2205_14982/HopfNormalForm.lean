module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debasmita Mukherjee, Sishu Shankar Muni,
   Hammed Olawale Fatoyinbo, "Dynamical Model of Mild Atherosclerosis: Applied Mathematical
   Aspects", arXiv:2205.14982, https://arxiv.org/abs/2205.14982. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.PlanarStability
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Planar Hopf Normal Form Coordinates and First Lyapunov Coefficient Infrastructure

Formalization of the planar Hopf normal-form coordinate transformation, Guckenheimer–Holmes /
MATCONT / Kuznetsov first Lyapunov coefficient infrastructure, third-order Taylor jet uniqueness,
and the radial Hopf benchmark of Mukherjee, Muni, and Fatoyinbo, *Dynamical Model of Mild
Atherosclerosis: Applied Mathematical Aspects* (`arXiv:2205.14982`), proved in Lean with standard
axioms.

## Main declarations

* **Planar Hopf normal-form coordinates and trajectory equivalence**: `hopfChart`, `hopfChartInv`,
  `hopfChart_zero`, `hopfChartInv_self`, `hopfChart_hopfChartInv`, `hopfChartInv_hopfChart`,
  `hopfLinearEquiv`, `hopfTransformedField`, `hasFDerivAt_hopfTransformedField_zero`,
  `isLocalForwardODESol_hopfTransformedField_iff`.
* **First Lyapunov coefficient and normal-form scaling**: `pderiv20`, `pderiv11`, `pderiv02`,
  `pderiv30`, `pderiv21`, `pderiv12`, `pderiv03`, `canonicalHopfCubicCoeff`,
  `planarHopfCubicCoeff`, `matcontHopfAlpha`, `kuznetsovFirstLyapunov`,
  `one_sub_div_pos_of_trace_zero`, `matcontHopfAlpha_pos_iff`, `matcontHopfAlpha_neg_iff`,
  `kuznetsovFirstLyapunov_pos_iff`, `kuznetsovFirstLyapunov_neg_iff`.
* **Radial Hopf normal-form benchmark**: `radialHopfField`, `radialHopfMatrix`,
  `planarHopfCubicCoeff_radialHopfField`, `matcontHopfAlpha_radialHopfField`,
  `kuznetsovFirstLyapunov_radialHopfField`, `pderiv_of_cubic_jet_add_pow_four`.

## Source correspondence

* `Athero.tex`:
  - Section 3.2 (Bifurcation analysis), first Lyapunov coefficient `α = Re(c₁(0))` at Hopf
    bifurcation: `hopfChart`, `hopfTransformedField`, `hasFDerivAt_hopfTransformedField_zero`,
    `isLocalForwardODESol_hopfTransformedField_iff`, `canonicalHopfCubicCoeff`,
    `planarHopfCubicCoeff`, `matcontHopfAlpha`, `kuznetsovFirstLyapunov`.
-/

public section

namespace Papers.arxiv_2205_14982

open Filter Matrix Metric ODE Polynomial Set
open scoped ContDiff NNReal Topology

/-! ### 1. Planar Hopf Coordinate Chart and Linearization at the Origin -/

/-- Canonical real Hopf coordinate chart mapping `(u, w)` near `(0, 0)` to physical coordinates
`(x₀ + u, y₀ - (a₁₁ / a₁₂) * u - (ω / a₁₂) * w)` near `q₀ = (x₀, y₀)`. -/
@[expose] noncomputable def hopfChart (q₀ : ℝ × ℝ) (a₁₁ a₁₂ om : ℝ) (uw : ℝ × ℝ) : ℝ × ℝ :=
  (q₀.1 + uw.1, q₀.2 - (a₁₁ / a₁₂) * uw.1 - (om / a₁₂) * uw.2)

/-- Defining equation for `hopfChart`. -/
theorem hopfChart_def (q₀ : ℝ × ℝ) (a₁₁ a₁₂ om : ℝ) (uw : ℝ × ℝ) :
    hopfChart q₀ a₁₁ a₁₂ om uw =
      (q₀.1 + uw.1, q₀.2 - (a₁₁ / a₁₂) * uw.1 - (om / a₁₂) * uw.2) := rfl

/-- Componentwise evaluation of `hopfChart`. -/
@[simp, grind =] theorem hopfChart_apply (q₀ : ℝ × ℝ) (a₁₁ a₁₂ om u w : ℝ) :
    hopfChart q₀ a₁₁ a₁₂ om (u, w) =
      (q₀.1 + u, q₀.2 - (a₁₁ / a₁₂) * u - (om / a₁₂) * w) := rfl

/-- `hopfChart` sends `(0, 0)` to `q₀`. -/
theorem hopfChart_zero (q₀ : ℝ × ℝ) (a₁₁ a₁₂ om : ℝ) :
    hopfChart q₀ a₁₁ a₁₂ om (0, 0) = q₀ := by
  ext <;> simp

/-- Inverse real Hopf coordinate chart mapping `(x, y)` near `q₀` to `(u, w)` near `(0, 0)`. -/
@[expose] noncomputable def hopfChartInv (q₀ : ℝ × ℝ) (a₁₁ a₁₂ om : ℝ) (xy : ℝ × ℝ) : ℝ × ℝ :=
  (xy.1 - q₀.1, -(a₁₁ / om) * (xy.1 - q₀.1) - (a₁₂ / om) * (xy.2 - q₀.2))

/-- Defining equation for `hopfChartInv`. -/
theorem hopfChartInv_def (q₀ : ℝ × ℝ) (a₁₁ a₁₂ om : ℝ) (xy : ℝ × ℝ) :
    hopfChartInv q₀ a₁₁ a₁₂ om xy =
      (xy.1 - q₀.1, -(a₁₁ / om) * (xy.1 - q₀.1) - (a₁₂ / om) * (xy.2 - q₀.2)) := rfl

/-- Componentwise evaluation of `hopfChartInv`. -/
@[simp, grind =] theorem hopfChartInv_apply (q₀ : ℝ × ℝ) (a₁₁ a₁₂ om x y : ℝ) :
    hopfChartInv q₀ a₁₁ a₁₂ om (x, y) =
      (x - q₀.1, -(a₁₁ / om) * (x - q₀.1) - (a₁₂ / om) * (y - q₀.2)) := rfl

/-- `hopfChartInv` sends `q₀` to `(0, 0)`. -/
theorem hopfChartInv_self (q₀ : ℝ × ℝ) (a₁₁ a₁₂ om : ℝ) :
    hopfChartInv q₀ a₁₁ a₁₂ om q₀ = (0, 0) := by
  ext <;> simp [hopfChartInv_def]

/-- Right-inverse identity `hopfChart ∘ hopfChartInv = id` whenever `a₁₂ ≠ 0` and `om ≠ 0`. -/
theorem hopfChart_hopfChartInv {q₀ : ℝ × ℝ} {a₁₁ a₁₂ om : ℝ}
    (ha₁₂ : a₁₂ ≠ 0) (hom : om ≠ 0) (xy : ℝ × ℝ) :
    hopfChart q₀ a₁₁ a₁₂ om (hopfChartInv q₀ a₁₁ a₁₂ om xy) = xy := by
  ext <;> simp only [hopfChart_def, hopfChartInv_def]
  · ring
  · field_simp [ha₁₂, hom]; ring

/-- Left-inverse identity `hopfChartInv ∘ hopfChart = id` whenever `a₁₂ ≠ 0` and `om ≠ 0`. -/
theorem hopfChartInv_hopfChart {q₀ : ℝ × ℝ} {a₁₁ a₁₂ om : ℝ}
    (ha₁₂ : a₁₂ ≠ 0) (hom : om ≠ 0) (uw : ℝ × ℝ) :
    hopfChartInv q₀ a₁₁ a₁₂ om (hopfChart q₀ a₁₁ a₁₂ om uw) = uw := by
  ext <;> simp only [hopfChart_def, hopfChartInv_def]
  · ring
  · field_simp [ha₁₂, hom]; ring

/-- Continuous linear equivalence between `(u, w)` and shifted `(x - x₀, y - y₀)` induced by the
Hopf coordinate transformation when `a₁₂ ≠ 0` and `om ≠ 0`. -/
noncomputable def hopfLinearEquiv (a₁₁ a₁₂ om : ℝ) (ha₁₂ : a₁₂ ≠ 0) (hom : om ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    (ODE.prodMatrixCLM (Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then -(a₁₁ / a₁₂) else -(om / a₁₂))))
    (ODE.prodMatrixCLM (Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then -(a₁₁ / om) else -(a₁₂ / om))))
    (fun uw ↦ by
      simp only [ODE.prodMatrixCLM_apply, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
      ext <;> dsimp only
      · ring
      · field_simp [ha₁₂, hom]; ring)
    (fun xy ↦ by
      simp only [ODE.prodMatrixCLM_apply, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
      ext <;> dsimp only
      · ring
      · field_simp [ha₁₂, hom]; ring)

private lemma hopfChart_eq_add_hopfLinearEquiv (q₀ : ℝ × ℝ) {a₁₁ a₁₂ om : ℝ}
    (ha₁₂ : a₁₂ ≠ 0) (hom : om ≠ 0) (uw : ℝ × ℝ) :
    hopfChart q₀ a₁₁ a₁₂ om uw = q₀ + hopfLinearEquiv a₁₁ a₁₂ om ha₁₂ hom uw := by
  simp only [hopfLinearEquiv, ContinuousLinearEquiv.equivOfInverse_apply, ODE.prodMatrixCLM_apply,
    Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  ext <;> simp only [hopfChart_def, Prod.fst_add, Prod.snd_add] <;> ring

private lemma hopfChartInv_eq_hopfLinearEquiv_symm (q₀ : ℝ × ℝ) {a₁₁ a₁₂ om : ℝ}
    (ha₁₂ : a₁₂ ≠ 0) (hom : om ≠ 0) (xy : ℝ × ℝ) :
    hopfChartInv q₀ a₁₁ a₁₂ om xy = (hopfLinearEquiv a₁₁ a₁₂ om ha₁₂ hom).symm (xy - q₀) := by
  rw [hopfLinearEquiv, ContinuousLinearEquiv.symm_equivOfInverse,
    ContinuousLinearEquiv.equivOfInverse_apply]
  simp only [ODE.prodMatrixCLM_apply, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  ext <;> simp only [hopfChartInv_def, Prod.fst_sub, Prod.snd_sub] <;> ring

/-- Transformed planar vector field in canonical Hopf coordinates `(u, w)`. -/
@[expose] noncomputable def hopfTransformedField (F : ℝ × ℝ → ℝ × ℝ) (q₀ : ℝ × ℝ) (a₁₁ a₁₂ om : ℝ)
    (uw : ℝ × ℝ) : ℝ × ℝ :=
  let xy := hopfChart q₀ a₁₁ a₁₂ om uw
  let v := F xy
  (v.1, -(a₁₁ * v.1 + a₁₂ * v.2) / om)

/-- Defining equation for `hopfTransformedField`. -/
theorem hopfTransformedField_def (F : ℝ × ℝ → ℝ × ℝ) (q₀ : ℝ × ℝ) (a₁₁ a₁₂ om : ℝ)
    (uw : ℝ × ℝ) :
    hopfTransformedField F q₀ a₁₁ a₁₂ om uw =
      let v := F (hopfChart q₀ a₁₁ a₁₂ om uw)
      (v.1, -(a₁₁ * v.1 + a₁₂ * v.2) / om) := rfl

/-- Componentwise evaluation of `hopfTransformedField`. -/
@[simp, grind =] theorem hopfTransformedField_apply (F : ℝ × ℝ → ℝ × ℝ) (q₀ : ℝ × ℝ)
    (a₁₁ a₁₂ om u w : ℝ) :
    hopfTransformedField F q₀ a₁₁ a₁₂ om (u, w) =
      let v := F (q₀.1 + u, q₀.2 - (a₁₁ / a₁₂) * u - (om / a₁₂) * w)
      (v.1, -(a₁₁ * v.1 + a₁₂ * v.2) / om) := rfl

/-- **Canonical Hopf linearization at the origin**: if `F q₀ = (0, 0)`,
`HasFDerivAt F (ODE.prodMatrixCLM J) q₀`, `J.trace = 0`, `0 < J.det`, and `J 0 1 ≠ 0`, then for
`om := Real.sqrt J.det` the transformed field vanishes at `(0, 0)` and has Jacobian
`[[0, -om], [om, 0]]` at `(0, 0)`. -/
theorem hasFDerivAt_hopfTransformedField_zero {F : ℝ × ℝ → ℝ × ℝ} {q₀ : ℝ × ℝ}
    {J : Matrix (Fin 2) (Fin 2) ℝ} (hF0 : F q₀ = (0, 0))
    (hF' : HasFDerivAt F (ODE.prodMatrixCLM J) q₀)
    (htr : J.trace = 0) (hdet : 0 < J.det) (h01 : J 0 1 ≠ 0) :
    let om := Real.sqrt J.det
    hopfTransformedField F q₀ (J 0 0) (J 0 1) om (0, 0) = (0, 0) ∧
      HasFDerivAt (hopfTransformedField F q₀ (J 0 0) (J 0 1) om)
        (ODE.prodMatrixCLM (Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then 0 else -om) else (if j = 0 then om else 0))) (0, 0) := by
  intro om
  have hom_pos : 0 < om := Real.sqrt_pos.mpr hdet
  have hom_ne : om ≠ 0 := hom_pos.ne'
  have hom_sq : om ^ 2 = J.det := Real.sq_sqrt hdet.le
  rw [Matrix.trace_fin_two] at htr
  rw [Matrix.det_fin_two] at hom_sq
  have hJ11 : J 1 1 = -J 0 0 := by linarith
  have h0 : hopfTransformedField F q₀ (J 0 0) (J 0 1) om (0, 0) = (0, 0) := by
    rw [hopfTransformedField_def, hopfChart_zero, hF0]
    ext <;> simp
  refine ⟨h0, ?_⟩
  let e := hopfLinearEquiv (J 0 0) (J 0 1) om h01 hom_ne
  have hchart_at : hopfChart q₀ (J 0 0) (J 0 1) om (0, 0) = q₀ := hopfChart_zero q₀ _ _ _
  have hchart_deriv :
      HasFDerivAt (hopfChart q₀ (J 0 0) (J 0 1) om) (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) := by
    rw [show hopfChart q₀ (J 0 0) (J 0 1) om = fun uw ↦ q₀ + e uw from
      funext (hopfChart_eq_add_hopfLinearEquiv q₀ h01 hom_ne)]
    exact ((hasFDerivAt_const q₀ (0, 0)).fun_add e.hasFDerivAt).congr_fderiv (zero_add _)
  have hF_comp : HasFDerivAt (fun uw ↦ F (hopfChart q₀ (J 0 0) (J 0 1) om uw))
      ((ODE.prodMatrixCLM J).comp (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) (0, 0) :=
    (hchart_at ▸ hF').comp (0, 0) hchart_deriv
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ODE.prodMatrixCLM (Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then -(J 0 0 / om) else -(J 0 1 / om)))
  have hfield_eq :
      hopfTransformedField F q₀ (J 0 0) (J 0 1) om =
        fun uw ↦ L (F (hopfChart q₀ (J 0 0) (J 0 1) om uw)) := by
    funext uw
    simp only [hopfTransformedField_def, L, ODE.prodMatrixCLM_apply, Matrix.of_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero]
    ext <;> dsimp only
    · ring
    · field_simp [hom_ne]; ring
  rw [hfield_eq]
  refine (L.hasFDerivAt.comp (0, 0) hF_comp).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨u, w⟩ ↦ ?_
  have h1 : (L ((ODE.prodMatrixCLM J) (e (u, w)))).1 = -om * w := by
    simp only [L, e, hopfLinearEquiv, ContinuousLinearEquiv.equivOfInverse_apply,
      ODE.prodMatrixCLM_apply, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    field_simp [h01]; ring
  have h2 : (L ((ODE.prodMatrixCLM J) (e (u, w)))).2 = om * u := by
    have hmul : J 0 0 ^ 2 + J 0 1 * J 1 0 + om ^ 2 = 0 := by
      rw [hom_sq, hJ11]; ring
    simp only [L, e, hopfLinearEquiv, ContinuousLinearEquiv.equivOfInverse_apply,
      ODE.prodMatrixCLM_apply, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [hJ11]
    have hsub : -(J 0 0 / om) * (J 0 0 * (1 * u + 0 * w) +
        J 0 1 * (-(J 0 0 / J 0 1) * u + -(om / J 0 1) * w)) +
        -(J 0 1 / om) * (J 1 0 * (1 * u + 0 * w) +
        -J 0 0 * (-(J 0 0 / J 0 1) * u + -(om / J 0 1) * w)) =
        om * u - (u / om) * (J 0 0 ^ 2 + J 0 1 * J 1 0 + om ^ 2) := by
      field_simp [h01, hom_ne]; ring
    rw [hsub, hmul, mul_zero, sub_zero]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ODE.prodMatrixCLM_apply, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  ext
  · exact h1.trans (by ring)
  · exact h2.trans (by ring)

/-- **Trajectory equivalence under the Hopf coordinate chart**: for `a₁₂ ≠ 0` and `om ≠ 0`, a path
`uw : ℝ → ℝ × ℝ` is a local forward ODE solution of `hopfTransformedField F q₀ a₁₁ a₁₂ om` on
`hopfChart q₀ a₁₁ a₁₂ om ⁻¹' Ω` starting at `uw₀` iff `t ↦ hopfChart q₀ a₁₁ a₁₂ om (uw t)`
is a local forward ODE solution of `F` on `Ω` starting at `hopfChart q₀ a₁₁ a₁₂ om uw₀`. -/
theorem isLocalForwardODESol_hopfTransformedField_iff {F : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)}
    {q₀ uw₀ : ℝ × ℝ} {a₁₁ a₁₂ om T : ℝ} (ha₁₂ : a₁₂ ≠ 0) (hom : om ≠ 0) (uw : ℝ → ℝ × ℝ) :
    IsLocalForwardODESol (hopfTransformedField F q₀ a₁₁ a₁₂ om)
      (hopfChart q₀ a₁₁ a₁₂ om ⁻¹' Ω) uw₀ T uw ↔
      IsLocalForwardODESol F Ω (hopfChart q₀ a₁₁ a₁₂ om uw₀) T
        (fun t ↦ hopfChart q₀ a₁₁ a₁₂ om (uw t)) := by
  let e := hopfLinearEquiv a₁₁ a₁₂ om ha₁₂ hom
  have he_chart : ∀ z : ℝ × ℝ, hopfChart q₀ a₁₁ a₁₂ om z = q₀ + e z :=
    hopfChart_eq_add_hopfLinearEquiv q₀ ha₁₂ hom
  have he_inv : ∀ z : ℝ × ℝ, hopfChartInv q₀ a₁₁ a₁₂ om z = e.symm (z - q₀) :=
    hopfChartInv_eq_hopfLinearEquiv_symm q₀ ha₁₂ hom
  have he_field : ∀ z : ℝ × ℝ,
      hopfTransformedField F q₀ a₁₁ a₁₂ om z = e.symm (F (hopfChart q₀ a₁₁ a₁₂ om z)) := fun z ↦ by
    rw [hopfTransformedField_def]
    dsimp only [e]
    rw [hopfLinearEquiv, ContinuousLinearEquiv.symm_equivOfInverse,
      ContinuousLinearEquiv.equivOfInverse_apply]
    simp only [ODE.prodMatrixCLM_apply, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    ext <;> dsimp only
    · ring
    · field_simp [hom]; ring
  simp only [isLocalForwardODESol_iff, mem_preimage]
  constructor
  · rintro ⟨hT, h0, hdom, hd⟩
    refine ⟨hT, by rw [h0], hdom, fun t ht ↦ ?_⟩
    rw [show (fun s ↦ hopfChart q₀ a₁₁ a₁₂ om (uw s)) = fun s ↦ q₀ + e (uw s) from
      funext fun s ↦ he_chart (uw s)]
    refine ((hasDerivWithinAt_const t (Icc 0 T) q₀).fun_add
      (e.hasFDerivAt.comp_hasDerivWithinAt t (hd t ht))).congr_deriv ?_
    rw [zero_add, he_field]
    exact e.apply_symm_apply _
  · rintro ⟨hT, h0, hdom, hd⟩
    refine ⟨hT, ?_, hdom, fun t ht ↦ ?_⟩
    · have h0' := congrArg (hopfChartInv q₀ a₁₁ a₁₂ om) h0
      simpa only [hopfChartInv_hopfChart ha₁₂ hom] using h0'
    · have hderiv_inv :
          HasDerivWithinAt (fun s ↦ e.symm (hopfChart q₀ a₁₁ a₁₂ om (uw s) - q₀))
            (e.symm (F (hopfChart q₀ a₁₁ a₁₂ om (uw t)))) (Icc 0 T) t :=
        e.symm.hasFDerivAt.comp_hasDerivWithinAt t ((hd t ht).sub_const q₀)
      rw [show (fun s ↦ e.symm (hopfChart q₀ a₁₁ a₁₂ om (uw s) - q₀)) = uw from by
        funext s; rw [← he_inv, hopfChartInv_hopfChart ha₁₂ hom]] at hderiv_inv
      rwa [he_field]

/-! ### 2. Partial Derivative Extractors and First Lyapunov Coefficients -/

/-- Second-order partial derivative `∂²_{uu} G(0, 0)` at the origin. -/
@[expose] noncomputable def pderiv20 (G : ℝ × ℝ → ℝ) : ℝ :=
  deriv (deriv (fun u ↦ G (u, 0))) 0

/-- Mixed second-order partial derivative `∂_u ∂_w G(0, 0)` at the origin. -/
@[expose] noncomputable def pderiv11 (G : ℝ × ℝ → ℝ) : ℝ :=
  deriv (fun u ↦ deriv (fun w ↦ G (u, w)) 0) 0

/-- Second-order partial derivative `∂²_{ww} G(0, 0)` at the origin. -/
@[expose] noncomputable def pderiv02 (G : ℝ × ℝ → ℝ) : ℝ :=
  deriv (deriv (fun w ↦ G (0, w))) 0

/-- Third-order partial derivative `∂³_{uuu} G(0, 0)` at the origin. -/
@[expose] noncomputable def pderiv30 (G : ℝ × ℝ → ℝ) : ℝ :=
  deriv (deriv (deriv (fun u ↦ G (u, 0)))) 0

/-- Mixed third-order partial derivative `∂²_{uu} ∂_w G(0, 0)` at the origin. -/
@[expose] noncomputable def pderiv21 (G : ℝ × ℝ → ℝ) : ℝ :=
  deriv (deriv (fun u ↦ deriv (fun w ↦ G (u, w)) 0)) 0

/-- Mixed third-order partial derivative `∂_u ∂²_{ww} G(0, 0)` at the origin. -/
@[expose] noncomputable def pderiv12 (G : ℝ × ℝ → ℝ) : ℝ :=
  deriv (fun u ↦ deriv (deriv (fun w ↦ G (u, w))) 0) 0

/-- Third-order partial derivative `∂³_{www} G(0, 0)` at the origin. -/
@[expose] noncomputable def pderiv03 (G : ℝ × ℝ → ℝ) : ℝ :=
  deriv (deriv (deriv (fun w ↦ G (0, w)))) 0

/-- Defining equation for `pderiv20`. -/
theorem pderiv20_def (G : ℝ × ℝ → ℝ) : pderiv20 G = deriv (deriv (fun u ↦ G (u, 0))) 0 := rfl

/-- Defining equation for `pderiv11`. -/
theorem pderiv11_def (G : ℝ × ℝ → ℝ) :
    pderiv11 G = deriv (fun u ↦ deriv (fun w ↦ G (u, w)) 0) 0 := rfl

/-- Defining equation for `pderiv02`. -/
theorem pderiv02_def (G : ℝ × ℝ → ℝ) : pderiv02 G = deriv (deriv (fun w ↦ G (0, w))) 0 := rfl

/-- Defining equation for `pderiv30`. -/
theorem pderiv30_def (G : ℝ × ℝ → ℝ) :
    pderiv30 G = deriv (deriv (deriv (fun u ↦ G (u, 0)))) 0 := rfl

/-- Defining equation for `pderiv21`. -/
theorem pderiv21_def (G : ℝ × ℝ → ℝ) :
    pderiv21 G = deriv (deriv (fun u ↦ deriv (fun w ↦ G (u, w)) 0)) 0 := rfl

/-- Defining equation for `pderiv12`. -/
theorem pderiv12_def (G : ℝ × ℝ → ℝ) :
    pderiv12 G = deriv (fun u ↦ deriv (deriv (fun w ↦ G (u, w))) 0) 0 := rfl

/-- Defining equation for `pderiv03`. -/
theorem pderiv03_def (G : ℝ × ℝ → ℝ) :
    pderiv03 G = deriv (deriv (deriv (fun w ↦ G (0, w)))) 0 := rfl

/-- Guckenheimer–Holmes (1983, Eq. 3.4.11) canonical cubic Hopf coefficient for a planar vector
field `G : ℝ × ℝ → ℝ × ℝ` in canonical Hopf coordinates with linear part `(-om * w, om * u)`. -/
@[expose] noncomputable def canonicalHopfCubicCoeff (G : ℝ × ℝ → ℝ × ℝ) (om : ℝ) : ℝ :=
  let G₁ := fun p ↦ (G p).1
  let G₂ := fun p ↦ (G p).2
  ((pderiv30 G₁ + pderiv12 G₁ + pderiv21 G₂ + pderiv03 G₂) +
    (pderiv11 G₁ * (pderiv20 G₁ + pderiv02 G₁) - pderiv11 G₂ * (pderiv20 G₂ + pderiv02 G₂) -
      pderiv20 G₁ * pderiv20 G₂ + pderiv02 G₁ * pderiv02 G₂) / om) / 16

/-- Defining equation for `canonicalHopfCubicCoeff`. -/
theorem canonicalHopfCubicCoeff_def (G : ℝ × ℝ → ℝ × ℝ) (om : ℝ) :
    canonicalHopfCubicCoeff G om =
      let G₁ := fun p ↦ (G p).1
      let G₂ := fun p ↦ (G p).2
      ((pderiv30 G₁ + pderiv12 G₁ + pderiv21 G₂ + pderiv03 G₂) +
        (pderiv11 G₁ * (pderiv20 G₁ + pderiv02 G₁) - pderiv11 G₂ * (pderiv20 G₂ + pderiv02 G₂) -
          pderiv20 G₁ * pderiv20 G₂ + pderiv02 G₁ * pderiv02 G₂) / om) / 16 := rfl

/-- Canonical cubic Hopf coefficient of a general planar vector field `F` at equilibrium `q₀` with
Hopf linearization matrix `J` (`J.trace = 0`, `0 < J.det`, `J 0 1 ≠ 0`). -/
@[expose] noncomputable def planarHopfCubicCoeff (F : ℝ × ℝ → ℝ × ℝ) (q₀ : ℝ × ℝ)
    (J : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  canonicalHopfCubicCoeff (hopfTransformedField F q₀ (J 0 0) (J 0 1) (Real.sqrt J.det))
    (Real.sqrt J.det)

/-- Defining equation for `planarHopfCubicCoeff`. -/
theorem planarHopfCubicCoeff_def (F : ℝ × ℝ → ℝ × ℝ) (q₀ : ℝ × ℝ)
    (J : Matrix (Fin 2) (Fin 2) ℝ) :
    planarHopfCubicCoeff F q₀ J =
      canonicalHopfCubicCoeff (hopfTransformedField F q₀ (J 0 0) (J 0 1) (Real.sqrt J.det))
        (Real.sqrt J.det) := rfl

/-- MATCONT normal-form real part `α = Re(c₁(0))` for a planar vector field `F` at equilibrium
`q₀` with Hopf linearization `J` (using unit-Euclidean right eigenvector normalization). -/
@[expose] noncomputable def matcontHopfAlpha (F : ℝ × ℝ → ℝ × ℝ) (q₀ : ℝ × ℝ)
    (J : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  4 * planarHopfCubicCoeff F q₀ J / (1 - J 1 0 / J 0 1)

/-- Defining equation for `matcontHopfAlpha`. -/
theorem matcontHopfAlpha_def (F : ℝ × ℝ → ℝ × ℝ) (q₀ : ℝ × ℝ) (J : Matrix (Fin 2) (Fin 2) ℝ) :
    matcontHopfAlpha F q₀ J = 4 * planarHopfCubicCoeff F q₀ J / (1 - J 1 0 / J 0 1) := rfl

/-- Kuznetsov first Lyapunov coefficient `l₁(0) = Re(c₁(0)) / ω₀` for a planar vector field `F`
at equilibrium `q₀` with Hopf linearization `J`. -/
@[expose] noncomputable def kuznetsovFirstLyapunov (F : ℝ × ℝ → ℝ × ℝ) (q₀ : ℝ × ℝ)
    (J : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  matcontHopfAlpha F q₀ J / Real.sqrt J.det

/-- Defining equation for `kuznetsovFirstLyapunov`. -/
theorem kuznetsovFirstLyapunov_def (F : ℝ × ℝ → ℝ × ℝ) (q₀ : ℝ × ℝ)
    (J : Matrix (Fin 2) (Fin 2) ℝ) :
    kuznetsovFirstLyapunov F q₀ J = matcontHopfAlpha F q₀ J / Real.sqrt J.det := rfl

/-- Whenever `J.trace = 0`, `0 < J.det`, and `J 0 1 ≠ 0`, the MATCONT eigenvector normalization
factor satisfies `1 - J 1 0 / J 0 1 = 1 + (J 0 0 ^ 2 + J.det) / J 0 1 ^ 2 > 0`. -/
theorem one_sub_div_pos_of_trace_zero {J : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : J.trace = 0) (hdet : 0 < J.det) (h01 : J 0 1 ≠ 0) :
    1 - J 1 0 / J 0 1 = 1 + (J 0 0 ^ 2 + J.det) / J 0 1 ^ 2 ∧ 0 < 1 - J 1 0 / J 0 1 := by
  rw [Matrix.trace_fin_two] at htr
  rw [Matrix.det_fin_two]
  have h11 : J 1 1 = -J 0 0 := by linarith
  have heq : 1 - J 1 0 / J 0 1 = 1 + (J 0 0 ^ 2 + (J 0 0 * J 1 1 - J 0 1 * J 1 0)) / J 0 1 ^ 2 := by
    rw [h11]; field_simp [h01]; ring
  rw [Matrix.det_fin_two] at hdet
  exact ⟨heq, by rw [heq]; positivity⟩

/-- Strict positivity equivalence between `matcontHopfAlpha` and `planarHopfCubicCoeff`. -/
theorem matcontHopfAlpha_pos_iff (F : ℝ × ℝ → ℝ × ℝ) (q₀ : ℝ × ℝ) {J : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : J.trace = 0) (hdet : 0 < J.det) (h01 : J 0 1 ≠ 0) :
    0 < matcontHopfAlpha F q₀ J ↔ 0 < planarHopfCubicCoeff F q₀ J := by
  have hden := (one_sub_div_pos_of_trace_zero htr hdet h01).2
  rw [matcontHopfAlpha_def, div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_left (by norm_num)]

/-- Strict negativity equivalence between `matcontHopfAlpha` and `planarHopfCubicCoeff`. -/
theorem matcontHopfAlpha_neg_iff (F : ℝ × ℝ → ℝ × ℝ) (q₀ : ℝ × ℝ) {J : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : J.trace = 0) (hdet : 0 < J.det) (h01 : J 0 1 ≠ 0) :
    matcontHopfAlpha F q₀ J < 0 ↔ planarHopfCubicCoeff F q₀ J < 0 := by
  have hden := (one_sub_div_pos_of_trace_zero htr hdet h01).2
  rw [matcontHopfAlpha_def, div_neg_iff]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · exfalso; linarith
    · linarith
  · intro h; exact Or.inr ⟨by linarith, hden⟩

/-- Strict positivity equivalence between `kuznetsovFirstLyapunov` and `planarHopfCubicCoeff`. -/
theorem kuznetsovFirstLyapunov_pos_iff (F : ℝ × ℝ → ℝ × ℝ) (q₀ : ℝ × ℝ)
    {J : Matrix (Fin 2) (Fin 2) ℝ} (htr : J.trace = 0) (hdet : 0 < J.det) (h01 : J 0 1 ≠ 0) :
    0 < kuznetsovFirstLyapunov F q₀ J ↔ 0 < planarHopfCubicCoeff F q₀ J := by
  rw [kuznetsovFirstLyapunov_def, div_pos_iff_of_pos_right (Real.sqrt_pos.mpr hdet)]
  exact matcontHopfAlpha_pos_iff F q₀ htr hdet h01

/-- Strict negativity equivalence between `kuznetsovFirstLyapunov` and `planarHopfCubicCoeff`. -/
theorem kuznetsovFirstLyapunov_neg_iff (F : ℝ × ℝ → ℝ × ℝ) (q₀ : ℝ × ℝ)
    {J : Matrix (Fin 2) (Fin 2) ℝ} (htr : J.trace = 0) (hdet : 0 < J.det) (h01 : J 0 1 ≠ 0) :
    kuznetsovFirstLyapunov F q₀ J < 0 ↔ planarHopfCubicCoeff F q₀ J < 0 := by
  have hsq : 0 < Real.sqrt J.det := Real.sqrt_pos.mpr hdet
  rw [kuznetsovFirstLyapunov_def, div_neg_iff]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · exfalso; linarith
    · exact (matcontHopfAlpha_neg_iff F q₀ htr hdet h01).mp h1
  · intro h
    exact Or.inr ⟨(matcontHopfAlpha_neg_iff F q₀ htr hdet h01).mpr h, hsq⟩

/-! ### 3. Third-Order Taylor Jet Uniqueness and Radial Hopf Benchmark -/

private lemma contDiffAt_deriv' {f : ℝ → ℝ} {m n : ℕ} {x : ℝ}
    (hf : ContDiffAt ℝ (n : ℕ∞ω) f x) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ (m : ℕ∞ω) (deriv f) x :=
  (hf.fderiv_right (m := m) (by exact_mod_cast hmn)).clm_apply contDiffAt_const

private lemma deriv_cubic_slice (c₀ c₁ c₂ c₃ : ℝ) :
    deriv (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3) =
      fun t : ℝ ↦ c₁ + (2 * c₂) * t + (3 * c₃) * t ^ 2 := by
  funext t
  have h1 : HasDerivAt (fun s : ℝ ↦ c₀ + c₁ * s) c₁ t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul c₁ |>.const_add c₀
  have h2 : HasDerivAt (fun s : ℝ ↦ c₂ * s ^ 2) (2 * c₂ * t) t :=
    ((hasDerivAt_pow 2 t).const_mul c₂).congr_deriv (by ring)
  have h3 : HasDerivAt (fun s : ℝ ↦ c₃ * s ^ 3) (3 * c₃ * t ^ 2) t :=
    ((hasDerivAt_pow 3 t).const_mul c₃).congr_deriv (by ring)
  exact ((h1.add h2).add h3).deriv.trans (by ring)

private lemma deriv_quad_slice (b₀ b₁ b₂ : ℝ) :
    deriv (fun t : ℝ ↦ b₀ + b₁ * t + b₂ * t ^ 2) = fun t : ℝ ↦ b₁ + (2 * b₂) * t := by
  funext t
  have h1 : HasDerivAt (fun s : ℝ ↦ b₀ + b₁ * s) b₁ t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul b₁ |>.const_add b₀
  have h2 : HasDerivAt (fun s : ℝ ↦ b₂ * s ^ 2) (2 * b₂ * t) t :=
    ((hasDerivAt_pow 2 t).const_mul b₂).congr_deriv (by ring)
  exact (h1.add h2).deriv

private lemma deriv_linear_slice (a₀ a₁ : ℝ) :
    deriv (fun t : ℝ ↦ a₀ + a₁ * t) = fun _ : ℝ ↦ a₁ := by
  funext t
  simpa only [mul_one] using ((hasDerivAt_id' t).const_mul a₁ |>.const_add a₀).deriv

private lemma hasDerivAt_mul_pow_two_zero {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) :
    deriv (fun t : ℝ ↦ t ^ 2 * f t) 0 = 0 ∧
      deriv (deriv (fun t : ℝ ↦ t ^ 2 * f t)) 0 = 2 * f 0 := by
  have hd_near : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 f t := hf.eventually (by decide)
  have hd_eq : deriv (fun t : ℝ ↦ t ^ 2 * f t) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ 2 * t * f t + t ^ 2 * deriv f t := by
    filter_upwards [hd_near] with t ht
    have hft : DifferentiableAt ℝ f t := ht.differentiableAt (by decide)
    exact ((hasDerivAt_pow 2 t).mul hft.hasDerivAt).deriv.trans (by ring)
  have h0 : deriv (fun t : ℝ ↦ t ^ 2 * f t) 0 = 0 := by
    rw [hd_eq.eq_of_nhds]; ring
  have hf1 : DifferentiableAt ℝ (deriv f) 0 :=
    (contDiffAt_deriv' hf (m := 1) le_rfl).differentiableAt (by decide)
  have hf0 : DifferentiableAt ℝ f 0 := hf.differentiableAt (by decide)
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t * f t + t ^ 2 * deriv f t) (2 * f 0) 0 := by
    have ha := ((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul hf0.hasDerivAt
    have hb := (hasDerivAt_pow 2 (0 : ℝ)).mul hf1.hasDerivAt
    exact (ha.add hb).congr_deriv (by simp)
  exact ⟨h0, hd_eq.deriv_eq ▸ h2.deriv⟩

private lemma hasDerivAt_mul_pow_three_zero {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) :
    deriv (fun t : ℝ ↦ t ^ 3 * f t) 0 = 0 ∧
      deriv (deriv (fun t : ℝ ↦ t ^ 3 * f t)) 0 = 0 ∧
      deriv (deriv (deriv (fun t : ℝ ↦ t ^ 3 * f t))) 0 = 6 * f 0 := by
  have hd_near : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 f t := hf.eventually (by decide)
  have hd1_eq : deriv (fun t : ℝ ↦ t ^ 3 * f t) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ 2 * (3 * f t + t * deriv f t) := by
    filter_upwards [hd_near] with t ht
    have hft : DifferentiableAt ℝ f t := ht.differentiableAt (by decide)
    exact ((hasDerivAt_pow 3 t).mul hft.hasDerivAt).deriv.trans (by ring)
  have h0 : deriv (fun t : ℝ ↦ t ^ 3 * f t) 0 = 0 := by
    rw [hd1_eq.eq_of_nhds]; simp
  let g : ℝ → ℝ := fun t ↦ 3 * f t + t * deriv f t
  have hg : ContDiffAt ℝ 1 g 0 :=
    (contDiffAt_const.mul (hf.of_le (by norm_cast))).add
      (contDiffAt_id.mul (contDiffAt_deriv' hf (m := 1) le_rfl))
  have hg_near : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 g t := hg.eventually (by decide)
  have hd2_eq : deriv (deriv (fun t : ℝ ↦ t ^ 3 * f t)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ 2 * t * g t + t ^ 2 * deriv g t := by
    have hd12 : deriv (deriv (fun t : ℝ ↦ t ^ 3 * f t)) =ᶠ[𝓝 (0 : ℝ)]
        deriv (fun t : ℝ ↦ t ^ 2 * g t) := hd1_eq.deriv
    refine hd12.trans ?_
    filter_upwards [hg_near] with t ht
    exact ((hasDerivAt_pow 2 t).mul (ht.differentiableAt (by decide)).hasDerivAt).deriv.trans
      (by ring)
  have h1 : deriv (deriv (fun t : ℝ ↦ t ^ 3 * f t)) 0 = 0 := by
    rw [hd2_eq.eq_of_nhds]; simp
  have h2 : deriv (deriv (deriv (fun t : ℝ ↦ t ^ 3 * f t))) 0 = 6 * f 0 := by
    have hd2_g : deriv (deriv (fun t : ℝ ↦ t ^ 3 * f t)) =ᶠ[𝓝 (0 : ℝ)]
        deriv (fun t : ℝ ↦ t ^ 2 * g t) := hd1_eq.deriv
    have hdiff_g : ContDiffAt ℝ 2 (fun t : ℝ ↦ 3 * f t) 0 :=
      contDiffAt_const.mul hf
    have hprod_eq : (fun t : ℝ ↦ t ^ 2 * g t) =
        fun t : ℝ ↦ t ^ 2 * (3 * f t) + t ^ 3 * deriv f t := by
      funext t; dsimp [g]; ring
    have hf1 : ContDiffAt ℝ 1 (deriv f) 0 := contDiffAt_deriv' hf (m := 1) le_rfl
    have hf1_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 (deriv f) t := hf1.eventually (by decide)
    have hd_sum : deriv (fun t : ℝ ↦ t ^ 2 * g t) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ deriv (fun s ↦ s ^ 2 * (3 * f s)) t + deriv (fun s ↦ s ^ 3 * deriv f s) t := by
      filter_upwards [hd_near, hf1_ev] with t ht1 ht2
      rw [hprod_eq]
      have ha : DifferentiableAt ℝ (fun s ↦ s ^ 2 * (3 * f s)) t :=
        ((differentiableAt_pow 2).mul ((ht1.differentiableAt (by decide)).const_mul 3))
      have hb : DifferentiableAt ℝ (fun s ↦ s ^ 3 * deriv f s) t :=
        ((differentiableAt_pow 3).mul (ht2.differentiableAt (by decide)))
      exact deriv_fun_add ha hb
    have hd_cube : deriv (fun s : ℝ ↦ s ^ 3 * deriv f s) =ᶠ[𝓝 (0 : ℝ)]
        fun s : ℝ ↦ 3 * s ^ 2 * deriv f s + s ^ 3 * deriv (deriv f) s := by
      filter_upwards [hf1_ev] with s hs
      exact ((hasDerivAt_pow 3 s).mul (hs.differentiableAt (by decide)).hasDerivAt).deriv.trans
        (by ring)
    have hb' : HasDerivAt (fun s : ℝ ↦ s ^ 3 * deriv (deriv f) s) 0 0 := by
      have hd2_ev : ContinuousAt (deriv (deriv f)) 0 :=
        (contDiffAt_deriv' hf1 (m := 0) le_rfl).continuousAt
      have hcont : ContinuousAt (fun s : ℝ ↦ s ^ 2 * deriv (deriv f) s) 0 :=
        (continuous_pow 2).continuousAt.mul hd2_ev
      have hlim : Tendsto (fun s : ℝ ↦ slope (fun u ↦ u * (u ^ 2 * deriv (deriv f) u)) 0 s)
          (𝓝[≠] 0) (𝓝 0) := by
        have hev : (fun s : ℝ ↦ slope (fun u ↦ u * (u ^ 2 * deriv (deriv f) u)) 0 s) =ᶠ[𝓝[≠] 0]
            fun s : ℝ ↦ s ^ 2 * deriv (deriv f) s := by
          filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
          simp only [slope_def_field, zero_mul, sub_zero]
          field_simp [hs]
        exact (tendsto_congr' hev).mpr (by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds)
      exact (hasDerivAt_iff_tendsto_slope.mpr hlim).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by ring)
    have ha' : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2 * deriv f s) 0 0 := by
      have hdf0 : DifferentiableAt ℝ (deriv f) 0 := hf1.differentiableAt (by decide)
      have ha1 := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 3).fun_mul hdf0.hasDerivAt
      simpa using ha1
    have hrem2 : deriv (deriv (fun s : ℝ ↦ s ^ 3 * deriv f s)) 0 = 0 := by
      rw [hd_cube.deriv_eq]; exact (ha'.fun_add hb').deriv.trans (by ring)
    have hmain : deriv (deriv (fun s ↦ s ^ 2 * (3 * f s))) 0 = 6 * f 0 := by
      have htmp := (hasDerivAt_mul_pow_two_zero hdiff_g).2
      linarith
    have hadd_diff : DifferentiableAt ℝ (deriv (fun s ↦ s ^ 2 * (3 * f s))) 0 := by
      have h1' : ContDiffAt ℝ 2 (fun s ↦ s ^ 2 * (3 * f s)) 0 :=
        (contDiffAt_id.pow 2).mul hdiff_g
      exact (contDiffAt_deriv' h1' (m := 1) le_rfl).differentiableAt (by decide)
    have hadd_diff2 : DifferentiableAt ℝ (deriv (fun s ↦ s ^ 3 * deriv f s)) 0 :=
      hd_cube.differentiableAt_iff.mpr (ha'.differentiableAt.fun_add hb'.differentiableAt)
    rw [hd2_g.deriv_eq, hd_sum.deriv_eq, deriv_fun_add hadd_diff hadd_diff2, hmain, hrem2, add_zero]
  exact ⟨h0, h1, h2⟩

private lemma deriv_mul_pow_two_continuous_zero {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    deriv (fun t : ℝ ↦ t ^ 2 * g t) 0 = 0 := by
  have hlim : Tendsto (fun t : ℝ ↦ slope (fun u ↦ u * (u * g u)) 0 t) (𝓝[≠] 0) (𝓝 0) := by
    have hev : (fun t : ℝ ↦ slope (fun u ↦ u * (u * g u)) 0 t) =ᶠ[𝓝[≠] 0]
        fun t : ℝ ↦ t * g t := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      simp only [slope_def_field, zero_mul, sub_zero]
      field_simp [ht]
    have hcont : ContinuousAt (fun t : ℝ ↦ t * g t) 0 := continuousAt_id.fun_mul hg
    exact (tendsto_congr' hev).mpr (by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds)
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 * g t) 0 0 :=
    (hasDerivAt_iff_tendsto_slope.mpr hlim).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by ring)
  exact hd.deriv

private lemma deriv_w_of_rem {a40 a31 a22 a13 a04 : ℝ × ℝ → ℝ}
    (ha40 : ContDiffAt ℝ 3 a40 (0, 0)) (ha31 : ContDiffAt ℝ 3 a31 (0, 0))
    (ha22 : ContDiffAt ℝ 3 a22 (0, 0)) (ha13 : ContDiffAt ℝ 3 a13 (0, 0))
    (ha04 : ContDiffAt ℝ 3 a04 (0, 0)) :
    let R : ℝ × ℝ → ℝ := fun p ↦
      p.1 ^ 4 * a40 p + p.1 ^ 3 * p.2 * a31 p + p.1 ^ 2 * p.2 ^ 2 * a22 p +
        p.1 * p.2 ^ 3 * a13 p + p.2 ^ 4 * a04 p
    (∀ᶠ u in 𝓝 (0 : ℝ),
      deriv (fun w ↦ R (u, w)) 0 =
        u ^ 3 * (a31 (u, 0) + u * deriv (fun w ↦ a40 (u, w)) 0)) ∧
    (∀ᶠ u in 𝓝 (0 : ℝ),
      deriv (deriv (fun w ↦ R (u, w))) 0 =
        u ^ 2 * (2 * a22 (u, 0) + 2 * u * deriv (fun w ↦ a31 (u, w)) 0 +
          u ^ 2 * deriv (deriv (fun w ↦ a40 (u, w))) 0)) := by
  intro R
  have ha_ev : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)),
      ContDiffAt ℝ 3 a40 p ∧ ContDiffAt ℝ 3 a31 p ∧ ContDiffAt ℝ 3 a22 p ∧
        ContDiffAt ℝ 3 a13 p ∧ ContDiffAt ℝ 3 a04 p :=
    (ha40.eventually (by decide)).and ((ha31.eventually (by decide)).and
      ((ha22.eventually (by decide)).and ((ha13.eventually (by decide)).and
        (ha04.eventually (by decide)))))
  have hu_ev : ∀ᶠ u : ℝ in 𝓝 0,
      ContDiffAt ℝ 3 (fun w ↦ a40 (u, w)) 0 ∧ ContDiffAt ℝ 3 (fun w ↦ a31 (u, w)) 0 ∧
        ContDiffAt ℝ 3 (fun w ↦ a22 (u, w)) 0 ∧ ContDiffAt ℝ 3 (fun w ↦ a13 (u, w)) 0 ∧
        ContDiffAt ℝ 3 (fun w ↦ a04 (u, w)) 0 := by
    have htend : Tendsto (fun u : ℝ ↦ (u, (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [htend.eventually ha_ev] with u hu
    exact ⟨hu.1.comp 0 (contDiffAt_const.prodMk contDiffAt_id),
      hu.2.1.comp 0 (contDiffAt_const.prodMk contDiffAt_id),
      hu.2.2.1.comp 0 (contDiffAt_const.prodMk contDiffAt_id),
      hu.2.2.2.1.comp 0 (contDiffAt_const.prodMk contDiffAt_id),
      hu.2.2.2.2.comp 0 (contDiffAt_const.prodMk contDiffAt_id)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [hu_ev] with u ⟨h40, h31, h22, h13, h04⟩
    have d40 : HasDerivAt (fun w : ℝ ↦ u ^ 4 * a40 (u, w))
        (u ^ 4 * deriv (fun w ↦ a40 (u, w)) 0) 0 :=
      (h40.differentiableAt (by decide)).hasDerivAt.const_mul (u ^ 4)
    have d31 : HasDerivAt (fun w : ℝ ↦ u ^ 3 * w * a31 (u, w)) (u ^ 3 * a31 (u, 0)) 0 := by
      have ha := ((hasDerivAt_id' (0 : ℝ)).const_mul (u ^ 3)).mul
        (h31.differentiableAt (by decide)).hasDerivAt
      exact ha.congr_deriv (by ring)
    have d22 : HasDerivAt (fun w : ℝ ↦ u ^ 2 * w ^ 2 * a22 (u, w)) 0 0 := by
      have ha := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (u ^ 2)).mul
        (h22.differentiableAt (by decide)).hasDerivAt
      exact ha.congr_deriv (by simp)
    have d13 : HasDerivAt (fun w : ℝ ↦ u * w ^ 3 * a13 (u, w)) 0 0 := by
      have ha := ((hasDerivAt_pow 3 (0 : ℝ)).const_mul u).mul
        (h13.differentiableAt (by decide)).hasDerivAt
      exact ha.congr_deriv (by simp)
    have d04 : HasDerivAt (fun w : ℝ ↦ w ^ 4 * a04 (u, w)) 0 0 := by
      have ha := (hasDerivAt_pow 4 (0 : ℝ)).mul
        (h04.differentiableAt (by decide)).hasDerivAt
      exact ha.congr_deriv (by simp)
    exact ((((d40.add d31).add d22).add d13).add d04).deriv.trans (by ring)
  · filter_upwards [hu_ev] with u ⟨h40, h31, h22, h13, h04⟩
    have h40_c2 : ContDiffAt ℝ 2 (fun w ↦ u ^ 4 * a40 (u, w)) 0 :=
      contDiffAt_const.mul (h40.of_le (by decide))
    have d2_40 : deriv (deriv (fun w ↦ u ^ 4 * a40 (u, w))) 0 =
        u ^ 4 * deriv (deriv (fun w ↦ a40 (u, w))) 0 := by
      rw [show deriv (fun w ↦ u ^ 4 * a40 (u, w)) =
        fun w ↦ u ^ 4 * deriv (fun s ↦ a40 (u, s)) w from
          funext fun w ↦ deriv_const_mul_field (u ^ 4)]
      exact deriv_const_mul_field (u ^ 4)
    have d2_31 : deriv (deriv (fun w ↦ u ^ 3 * w * a31 (u, w))) 0 =
        2 * u ^ 3 * deriv (fun w ↦ a31 (u, w)) 0 := by
      have h31_ev : ∀ᶠ w in 𝓝 (0 : ℝ), ContDiffAt ℝ 3 (fun s ↦ a31 (u, s)) w :=
        h31.eventually (by decide)
      have hd1 : deriv (fun w ↦ u ^ 3 * w * a31 (u, w)) =ᶠ[𝓝 (0 : ℝ)]
          fun w : ℝ ↦ u ^ 3 * a31 (u, w) + u ^ 3 * w * deriv (fun s ↦ a31 (u, s)) w := by
        filter_upwards [h31_ev] with w hw
        exact (((hasDerivAt_id' w).const_mul (u ^ 3)).mul
          (hw.differentiableAt (by decide)).hasDerivAt).deriv.trans (by ring)
      have hda : HasDerivAt (fun w ↦ u ^ 3 * a31 (u, w))
          (u ^ 3 * deriv (fun w ↦ a31 (u, w)) 0) 0 :=
        (h31.differentiableAt (by decide)).hasDerivAt.const_mul (u ^ 3)
      have hdb : HasDerivAt (fun w ↦ u ^ 3 * w * deriv (fun s ↦ a31 (u, s)) w)
          (u ^ 3 * deriv (fun w ↦ a31 (u, w)) 0) 0 := by
        have hdf1 : DifferentiableAt ℝ (deriv (fun s ↦ a31 (u, s))) 0 :=
          (contDiffAt_deriv' h31 (m := 2) le_rfl).differentiableAt (by decide)
        exact (((hasDerivAt_id' 0).const_mul (u ^ 3)).mul hdf1.hasDerivAt).congr_deriv (by ring)
      rw [hd1.deriv_eq, (hda.fun_add hdb).deriv]; ring
    have d2_22 : deriv (deriv (fun w ↦ u ^ 2 * w ^ 2 * a22 (u, w))) 0 =
        2 * u ^ 2 * a22 (u, 0) := by
      rw [show (fun w ↦ u ^ 2 * w ^ 2 * a22 (u, w)) =
        fun w : ℝ ↦ w ^ 2 * (u ^ 2 * a22 (u, w)) from funext fun w ↦ by ring]
      rw [(hasDerivAt_mul_pow_two_zero (contDiffAt_const.mul (h22.of_le (by decide)))).2]; ring
    have d2_13 : deriv (deriv (fun w ↦ u * w ^ 3 * a13 (u, w))) 0 = 0 := by
      rw [show (fun w ↦ u * w ^ 3 * a13 (u, w)) =
        fun w : ℝ ↦ w ^ 3 * (u * a13 (u, w)) from funext fun w ↦ by ring]
      exact (hasDerivAt_mul_pow_three_zero (contDiffAt_const.mul (h13.of_le (by decide)))).2.1
    have d2_04 : deriv (deriv (fun w ↦ w ^ 4 * a04 (u, w))) 0 = 0 := by
      rw [show (fun w ↦ w ^ 4 * a04 (u, w)) =
        fun w : ℝ ↦ w ^ 3 * (w * a04 (u, w)) from funext fun w ↦ by ring]
      exact (hasDerivAt_mul_pow_three_zero (contDiffAt_id.mul (h04.of_le (by decide)))).2.1
    have hsum_d1 : deriv (fun w ↦ R (u, w)) =ᶠ[𝓝 (0 : ℝ)]
        fun w ↦ deriv (fun s ↦ u ^ 4 * a40 (u, s)) w +
          deriv (fun s ↦ u ^ 3 * s * a31 (u, s)) w +
          deriv (fun s ↦ u ^ 2 * s ^ 2 * a22 (u, s)) w +
          deriv (fun s ↦ u * s ^ 3 * a13 (u, s)) w +
          deriv (fun s ↦ s ^ 4 * a04 (u, s)) w := by
      have h_ev' : ∀ᶠ w in 𝓝 (0 : ℝ),
          DifferentiableAt ℝ (fun s ↦ u ^ 4 * a40 (u, s)) w ∧
          DifferentiableAt ℝ (fun s ↦ u ^ 3 * s * a31 (u, s)) w ∧
          DifferentiableAt ℝ (fun s ↦ u ^ 2 * s ^ 2 * a22 (u, s)) w ∧
          DifferentiableAt ℝ (fun s ↦ u * s ^ 3 * a13 (u, s)) w ∧
          DifferentiableAt ℝ (fun s ↦ s ^ 4 * a04 (u, s)) w := by
        filter_upwards [h40.eventually (by decide), h31.eventually (by decide),
          h22.eventually (by decide), h13.eventually (by decide),
          h04.eventually (by decide)] with w w40 w31 w22 w13 w04
        exact ⟨(w40.differentiableAt (by decide)).const_mul _,
          ((differentiableAt_id.const_mul _).mul (w31.differentiableAt (by decide))),
          (((differentiableAt_pow 2).const_mul _).mul (w22.differentiableAt (by decide))),
          (((differentiableAt_pow 3).const_mul _).mul (w13.differentiableAt (by decide))),
          ((differentiableAt_pow 4).mul (w04.differentiableAt (by decide)))⟩
      filter_upwards [h_ev'] with w ⟨w40, w31, w22, w13, w04⟩
      dsimp only [R]
      rw [deriv_fun_add (((w40.fun_add w31).fun_add w22).fun_add w13) w04,
        deriv_fun_add ((w40.fun_add w31).fun_add w22) w13,
        deriv_fun_add (w40.fun_add w31) w22, deriv_fun_add w40 w31]
    have hd_d1 : ∀ f : ℝ → ℝ, ContDiffAt ℝ 2 f 0 → DifferentiableAt ℝ (deriv f) 0 := fun f hf ↦
      (contDiffAt_deriv' hf (m := 1) le_rfl).differentiableAt (by decide)
    have hd_40 : DifferentiableAt ℝ (deriv (fun s ↦ u ^ 4 * a40 (u, s))) 0 :=
      hd_d1 _ h40_c2
    have hd_31 : DifferentiableAt ℝ (deriv (fun s ↦ u ^ 3 * s * a31 (u, s))) 0 :=
      hd_d1 _ ((contDiffAt_const.mul contDiffAt_id).mul (h31.of_le (by decide)))
    have hd_22 : DifferentiableAt ℝ (deriv (fun s ↦ u ^ 2 * s ^ 2 * a22 (u, s))) 0 :=
      hd_d1 _ ((contDiffAt_const.mul (contDiffAt_id.pow 2)).mul (h22.of_le (by decide)))
    have hd_13 : DifferentiableAt ℝ (deriv (fun s ↦ u * s ^ 3 * a13 (u, s))) 0 :=
      hd_d1 _ ((contDiffAt_const.mul (contDiffAt_id.pow 3)).mul (h13.of_le (by decide)))
    have hd_04 : DifferentiableAt ℝ (deriv (fun s ↦ s ^ 4 * a04 (u, s))) 0 :=
      hd_d1 _ ((contDiffAt_id.pow 4).mul (h04.of_le (by decide)))
    rw [hsum_d1.deriv_eq,
      deriv_fun_add (((hd_40.fun_add hd_31).fun_add hd_22).fun_add hd_13) hd_04,
      deriv_fun_add ((hd_40.fun_add hd_31).fun_add hd_22) hd_13,
      deriv_fun_add (hd_40.fun_add hd_31) hd_22, deriv_fun_add hd_40 hd_31,
      d2_40, d2_31, d2_22, d2_13, d2_04]
    ring

private lemma contDiffAt_slice_deriv_w {f : ℝ × ℝ → ℝ} {k : ℕ}
    (hf : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) f (0, 0)) :
    ContDiffAt ℝ (k : ℕ∞ω) (fun u : ℝ ↦ deriv (fun w ↦ f (u, w)) 0) 0 := by
  have heq : (fun u : ℝ ↦ deriv (fun w ↦ f (u, w)) 0) =ᶠ[𝓝 0]
      fun u : ℝ ↦ fderiv ℝ f (u, 0) (0, 1) := by
    have htend : Tendsto (fun u : ℝ ↦ (u, (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    have hev : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) f p :=
      hf.eventually (by simp)
    filter_upwards [htend.eventually hev] with u hu
    have hdiff : DifferentiableAt ℝ f (u, 0) :=
      hu.differentiableAt (by exact_mod_cast Nat.succ_ne_zero k)
    have hline : HasDerivAt (fun w : ℝ ↦ (u, w)) ((0 : ℝ), (1 : ℝ)) (0 : ℝ) :=
      (hasDerivAt_const (0 : ℝ) u).prodMk (hasDerivAt_id' (0 : ℝ))
    exact (hdiff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline).deriv
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  have hf' : ContDiffAt ℝ (k : ℕ∞ω) (fderiv ℝ f) (0, 0) :=
    hf.fderiv_right (m := (k : ℕ∞ω)) (by exact_mod_cast le_rfl)
  have hmk : ContDiffAt ℝ (k : ℕ∞ω) (fun u : ℝ ↦ (u, (0 : ℝ))) 0 :=
    contDiffAt_id.prodMk (contDiffAt_const (c := (0 : ℝ)))
  have hcomp : ContDiffAt ℝ (k : ℕ∞ω) (fun u : ℝ ↦ fderiv ℝ f (u, (0 : ℝ))) 0 :=
    ContDiffAt.comp (0 : ℝ) (g := fderiv ℝ f) (f := fun u : ℝ ↦ (u, (0 : ℝ))) hf' hmk
  exact hcomp.clm_apply contDiffAt_const

private lemma contDiffAt_slice_deriv2_w {f : ℝ × ℝ → ℝ} {k : ℕ}
    (hf : ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) f (0, 0)) :
    ContDiffAt ℝ (k : ℕ∞ω) (fun u : ℝ ↦ deriv (deriv (fun w ↦ f (u, w))) 0) 0 := by
  have heq : (fun u : ℝ ↦ deriv (deriv (fun w ↦ f (u, w))) 0) =ᶠ[𝓝 0]
      fun u : ℝ ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ f p (0, 1)) (u, 0) (0, 1) := by
    have htend : Tendsto (fun u : ℝ ↦ (u, (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    have hne_top : ((k + 2 : ℕ) : ℕ∞ω) ≠ (↑(⊤ : ℕ∞) : ℕ∞ω) := by
      intro h
      have : ((k + 2 : ℕ) : ℕ∞) = ⊤ := WithTop.coe_eq_coe.mp h
      exact ENat.natCast_ne_top (k + 2) this
    have hev : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) f p :=
      hf.eventually (by exact_mod_cast hne_top)
    filter_upwards [htend.eventually hev] with u hu
    have hu_ev : ∀ᶠ w in 𝓝 (0 : ℝ), ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) f (u, w) := by
      have htend_w : Tendsto (fun w : ℝ ↦ (u, w)) (𝓝 0) (𝓝 (u, 0)) :=
        tendsto_const_nhds.prodMk_nhds tendsto_id
      exact htend_w.eventually (hu.eventually (by exact_mod_cast hne_top))
    have hd1_eq : deriv (fun w ↦ f (u, w)) =ᶠ[𝓝 0]
        fun w : ℝ ↦ fderiv ℝ f (u, w) (0, 1) := by
      filter_upwards [hu_ev] with w hw
      have hline : HasDerivAt (fun s : ℝ ↦ (u, s)) ((0 : ℝ), (1 : ℝ)) w :=
        (hasDerivAt_const w u).prodMk (hasDerivAt_id' w)
      have hne0 : ((k + 2 : ℕ) : ℕ∞ω) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
      exact ((hw.differentiableAt hne0).hasFDerivAt.comp_hasDerivAt w hline).deriv
    rw [hd1_eq.deriv_eq]
    have hg1 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ f p (0, 1)) (u, 0) :=
      ((hu.fderiv_right (m := ((k + 1 : ℕ) : ℕ∞ω))
        (by exact_mod_cast le_rfl)).clm_apply
        contDiffAt_const).differentiableAt (by exact_mod_cast Nat.succ_ne_zero k)
    have hline0 : HasDerivAt (fun s : ℝ ↦ (u, s)) ((0 : ℝ), (1 : ℝ)) (0 : ℝ) :=
      (hasDerivAt_const (0 : ℝ) u).prodMk (hasDerivAt_id' (0 : ℝ))
    exact (hg1.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline0).deriv
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  have hf1 : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) (fun p : ℝ × ℝ ↦ fderiv ℝ f p (0, 1)) (0, 0) :=
    (hf.fderiv_right (m := ((k + 1 : ℕ) : ℕ∞ω))
      (by exact_mod_cast le_rfl)).clm_apply contDiffAt_const
  have hf2 : ContDiffAt ℝ (k : ℕ∞ω)
      (fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ f p (0, 1))) (0, 0) :=
    hf1.fderiv_right (m := (k : ℕ∞ω)) (by exact_mod_cast le_rfl)
  have hmk : ContDiffAt ℝ (k : ℕ∞ω) (fun u : ℝ ↦ (u, (0 : ℝ))) 0 :=
    contDiffAt_id.prodMk (contDiffAt_const (c := (0 : ℝ)))
  have hcomp : ContDiffAt ℝ (k : ℕ∞ω)
      (fun u : ℝ ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ f p (0, 1)) (u, (0 : ℝ))) 0 :=
    ContDiffAt.comp (0 : ℝ)
      (g := fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ f p (0, 1)))
      (f := fun u : ℝ ↦ (u, (0 : ℝ))) hf2 hmk
  exact hcomp.clm_apply contDiffAt_const

/-- **Third-order planar Taylor jet uniqueness**: if a function `g : ℝ × ℝ → ℝ` agrees in a
neighborhood of `(0, 0)` with a cubic polynomial `P₃(u, w)` plus a remainder of order `≥ 4` with
`ContDiffAt ℝ 3` coefficients `a₄₀, a₃₁, a₂₂, a₁₃, a₀₄` at `(0, 0)`, then all seven 2nd- and
3rd-order partial derivatives of `g` at `(0, 0)` equal the corresponding cubic polynomial
coefficients. -/
theorem pderiv_of_cubic_jet_add_pow_four (g : ℝ × ℝ → ℝ)
    (c₀₀ c₁₀ c₀₁ c₂₀ c₁₁ c₀₂ c₃₀ c₂₁ c₁₂ c₀₃ : ℝ)
    (a₄₀ a₃₁ a₂₂ a₁₃ a₀₄ : ℝ × ℝ → ℝ)
    (ha₄₀ : ContDiffAt ℝ 3 a₄₀ (0, 0)) (ha₃₁ : ContDiffAt ℝ 3 a₃₁ (0, 0))
    (ha₂₂ : ContDiffAt ℝ 3 a₂₂ (0, 0)) (ha₁₃ : ContDiffAt ℝ 3 a₁₃ (0, 0))
    (ha₀₄ : ContDiffAt ℝ 3 a₀₄ (0, 0))
    (hg : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), g p =
      (c₀₀ + c₁₀ * p.1 + c₀₁ * p.2 + c₂₀ * p.1 ^ 2 + c₁₁ * p.1 * p.2 + c₀₂ * p.2 ^ 2 +
        c₃₀ * p.1 ^ 3 + c₂₁ * p.1 ^ 2 * p.2 + c₁₂ * p.1 * p.2 ^ 2 + c₀₃ * p.2 ^ 3) +
      (p.1 ^ 4 * a₄₀ p + p.1 ^ 3 * p.2 * a₃₁ p + p.1 ^ 2 * p.2 ^ 2 * a₂₂ p +
        p.1 * p.2 ^ 3 * a₁₃ p + p.2 ^ 4 * a₀₄ p)) :
    pderiv20 g = 2 * c₂₀ ∧ pderiv11 g = c₁₁ ∧ pderiv02 g = 2 * c₀₂ ∧
      pderiv30 g = 6 * c₃₀ ∧ pderiv21 g = 2 * c₂₁ ∧ pderiv12 g = 2 * c₁₂ ∧
      pderiv03 g = 6 * c₀₃ := by
  let P₃ : ℝ × ℝ → ℝ := fun p ↦
    c₀₀ + c₁₀ * p.1 + c₀₁ * p.2 + c₂₀ * p.1 ^ 2 + c₁₁ * p.1 * p.2 + c₀₂ * p.2 ^ 2 +
      c₃₀ * p.1 ^ 3 + c₂₁ * p.1 ^ 2 * p.2 + c₁₂ * p.1 * p.2 ^ 2 + c₀₃ * p.2 ^ 3
  let R : ℝ × ℝ → ℝ := fun p ↦
    p.1 ^ 4 * a₄₀ p + p.1 ^ 3 * p.2 * a₃₁ p + p.1 ^ 2 * p.2 ^ 2 * a₂₂ p +
      p.1 * p.2 ^ 3 * a₁₃ p + p.2 ^ 4 * a₀₄ p
  have hR_c3 : ContDiffAt ℝ 3 R (0, 0) :=
    (((((contDiffAt_fst.pow 4).mul ha₄₀).add
      (((contDiffAt_fst.pow 3).mul contDiffAt_snd).mul ha₃₁)).add
      (((contDiffAt_fst.pow 2).mul (contDiffAt_snd.pow 2)).mul ha₂₂)).add
      ((contDiffAt_fst.mul (contDiffAt_snd.pow 3)).mul ha₁₃)).add
      ((contDiffAt_snd.pow 4).mul ha₀₄)
  have hu_tend : Tendsto (fun u : ℝ ↦ (u, (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hw_tend : Tendsto (fun w : ℝ ↦ ((0 : ℝ), w)) (𝓝 0) (𝓝 (0, 0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hg_u : (fun u : ℝ ↦ g (u, 0)) =ᶠ[𝓝 0]
      fun u ↦ (c₀₀ + c₁₀ * u + c₂₀ * u ^ 2 + c₃₀ * u ^ 3) + u ^ 3 * (u * a₄₀ (u, 0)) := by
    filter_upwards [hu_tend.eventually hg] with u hu
    rw [hu]; ring
  have ha₄₀_u : ContDiffAt ℝ 2 (fun u : ℝ ↦ u * a₄₀ (u, 0)) 0 := by
    have ha40_c2 : ContDiffAt ℝ 2 a₄₀ (0, 0) := ha₄₀.of_le (by decide)
    have hcomp : ContDiffAt ℝ 2 (fun u : ℝ ↦ a₄₀ (u, (0 : ℝ))) 0 :=
      ContDiffAt.comp (0 : ℝ) (g := a₄₀) (f := fun u : ℝ ↦ (u, (0 : ℝ))) ha40_c2
        (contDiffAt_id.prodMk (contDiffAt_const (c := (0 : ℝ))))
    exact contDiffAt_id.mul hcomp
  have hP_u : ContDiffAt ℝ 3 (fun u : ℝ ↦ c₀₀ + c₁₀ * u + c₂₀ * u ^ 2 + c₃₀ * u ^ 3) 0 := by
    fun_prop
  have hR_u : ContDiffAt ℝ 3 (fun u : ℝ ↦ u ^ 3 * (u * a₄₀ (u, 0))) 0 := by
    have hcomp : ContDiffAt ℝ 3 (fun u : ℝ ↦ a₄₀ (u, (0 : ℝ))) 0 :=
      ContDiffAt.comp (0 : ℝ) (g := a₄₀) (f := fun u : ℝ ↦ (u, (0 : ℝ))) ha₄₀
        (contDiffAt_id.prodMk (contDiffAt_const (c := (0 : ℝ))))
    exact (contDiffAt_id.pow 3).mul (contDiffAt_id.mul hcomp)
  have hd_P_u : deriv (fun u : ℝ ↦ c₀₀ + c₁₀ * u + c₂₀ * u ^ 2 + c₃₀ * u ^ 3) =
      fun u ↦ c₁₀ + 2 * c₂₀ * u + 3 * c₃₀ * u ^ 2 := by
    funext u; exact congrFun (deriv_cubic_slice c₀₀ c₁₀ c₂₀ c₃₀) u
  have hd2_P_u : deriv (deriv (fun u : ℝ ↦ c₀₀ + c₁₀ * u + c₂₀ * u ^ 2 + c₃₀ * u ^ 3)) =
      fun u ↦ 2 * c₂₀ + 6 * c₃₀ * u := by
    rw [hd_P_u]; funext u; rw [deriv_quad_slice]; ring
  have hd_u_split : deriv (fun u : ℝ ↦ g (u, 0)) =ᶠ[𝓝 0]
      fun u ↦ deriv (fun s ↦ c₀₀ + c₁₀ * s + c₂₀ * s ^ 2 + c₃₀ * s ^ 3) u +
        deriv (fun s ↦ s ^ 3 * (s * a₄₀ (s, 0))) u := by
    refine hg_u.deriv.trans ?_
    filter_upwards [(hP_u.eventually (by decide)).and (hR_u.eventually (by decide))] with u ⟨hp, hr⟩
    exact deriv_fun_add (hp.differentiableAt (by decide)) (hr.differentiableAt (by decide))
  have hR_u_derivs := hasDerivAt_mul_pow_three_zero ha₄₀_u
  have hp20 : pderiv20 g = 2 * c₂₀ := by
    rw [pderiv20_def, hd_u_split.deriv_eq]
    have hP1 : DifferentiableAt ℝ
        (deriv (fun s ↦ c₀₀ + c₁₀ * s + c₂₀ * s ^ 2 + c₃₀ * s ^ 3)) 0 :=
      (contDiffAt_deriv' hP_u (m := 2) le_rfl).differentiableAt (by decide)
    have hR1 : DifferentiableAt ℝ (deriv (fun s ↦ s ^ 3 * (s * a₄₀ (s, 0)))) 0 :=
      (contDiffAt_deriv' hR_u (m := 2) le_rfl).differentiableAt (by decide)
    rw [deriv_fun_add hP1 hR1, hd2_P_u, hR_u_derivs.2.1]; ring
  have hp30 : pderiv30 g = 6 * c₃₀ := by
    rw [pderiv30_def]
    have hd2_u_split : deriv (deriv (fun u : ℝ ↦ g (u, 0))) =ᶠ[𝓝 0]
        fun u ↦ deriv (deriv (fun s ↦ c₀₀ + c₁₀ * s + c₂₀ * s ^ 2 + c₃₀ * s ^ 3)) u +
          deriv (deriv (fun s ↦ s ^ 3 * (s * a₄₀ (s, 0)))) u := by
      refine hd_u_split.deriv.trans ?_
      filter_upwards [((contDiffAt_deriv' hP_u (m := 2) le_rfl).eventually (by decide)).and
        ((contDiffAt_deriv' hR_u (m := 2) le_rfl).eventually (by decide))] with u ⟨hp, hr⟩
      exact deriv_fun_add (hp.differentiableAt (by decide)) (hr.differentiableAt (by decide))
    rw [hd2_u_split.deriv_eq]
    have hP2 : DifferentiableAt ℝ
        (deriv (deriv (fun s ↦ c₀₀ + c₁₀ * s + c₂₀ * s ^ 2 + c₃₀ * s ^ 3))) 0 :=
      (contDiffAt_deriv' (contDiffAt_deriv' hP_u (m := 2) le_rfl)
        (m := 1) le_rfl).differentiableAt (by decide)
    have hR2 : DifferentiableAt ℝ (deriv (deriv (fun s ↦ s ^ 3 * (s * a₄₀ (s, 0))))) 0 :=
      (contDiffAt_deriv' (contDiffAt_deriv' hR_u (m := 2) le_rfl)
        (m := 1) le_rfl).differentiableAt (by decide)
    rw [deriv_fun_add hP2 hR2, hd2_P_u, deriv_linear_slice, hR_u_derivs.2.2]; simp
  have hg_w : (fun w : ℝ ↦ g (0, w)) =ᶠ[𝓝 0]
      fun w ↦ (c₀₀ + c₀₁ * w + c₀₂ * w ^ 2 + c₀₃ * w ^ 3) + w ^ 3 * (w * a₀₄ (0, w)) := by
    filter_upwards [hw_tend.eventually hg] with w hw
    rw [hw]; ring
  have ha₀₄_w : ContDiffAt ℝ 2 (fun w : ℝ ↦ w * a₀₄ (0, w)) 0 := by
    have ha04_c2 : ContDiffAt ℝ 2 a₀₄ (0, 0) := ha₀₄.of_le (by decide)
    have hcomp : ContDiffAt ℝ 2 (fun w : ℝ ↦ a₀₄ ((0 : ℝ), w)) 0 :=
      ContDiffAt.comp (0 : ℝ) (g := a₀₄) (f := fun w : ℝ ↦ ((0 : ℝ), w)) ha04_c2
        ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id)
    exact contDiffAt_id.mul hcomp
  have hP_w : ContDiffAt ℝ 3 (fun w : ℝ ↦ c₀₀ + c₀₁ * w + c₀₂ * w ^ 2 + c₀₃ * w ^ 3) 0 := by
    fun_prop
  have hR_w : ContDiffAt ℝ 3 (fun w : ℝ ↦ w ^ 3 * (w * a₀₄ (0, w))) 0 := by
    have hcomp : ContDiffAt ℝ 3 (fun w : ℝ ↦ a₀₄ ((0 : ℝ), w)) 0 :=
      ContDiffAt.comp (0 : ℝ) (g := a₀₄) (f := fun w : ℝ ↦ ((0 : ℝ), w)) ha₀₄
        ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id)
    exact (contDiffAt_id.pow 3).mul (contDiffAt_id.mul hcomp)
  have hd_P_w : deriv (fun w : ℝ ↦ c₀₀ + c₀₁ * w + c₀₂ * w ^ 2 + c₀₃ * w ^ 3) =
      fun w ↦ c₀₁ + 2 * c₀₂ * w + 3 * c₀₃ * w ^ 2 := by
    funext w; exact congrFun (deriv_cubic_slice c₀₀ c₀₁ c₀₂ c₀₃) w
  have hd2_P_w : deriv (deriv (fun w : ℝ ↦ c₀₀ + c₀₁ * w + c₀₂ * w ^ 2 + c₀₃ * w ^ 3)) =
      fun w ↦ 2 * c₀₂ + 6 * c₀₃ * w := by
    rw [hd_P_w]; funext w; rw [deriv_quad_slice]; ring
  have hd_w_split : deriv (fun w : ℝ ↦ g (0, w)) =ᶠ[𝓝 0]
      fun w ↦ deriv (fun s ↦ c₀₀ + c₀₁ * s + c₀₂ * s ^ 2 + c₀₃ * s ^ 3) w +
        deriv (fun s ↦ s ^ 3 * (s * a₀₄ (0, s))) w := by
    refine hg_w.deriv.trans ?_
    filter_upwards [(hP_w.eventually (by decide)).and (hR_w.eventually (by decide))] with w ⟨hp, hr⟩
    exact deriv_fun_add (hp.differentiableAt (by decide)) (hr.differentiableAt (by decide))
  have hR_w_derivs := hasDerivAt_mul_pow_three_zero ha₀₄_w
  have hp02 : pderiv02 g = 2 * c₀₂ := by
    rw [pderiv02_def, hd_w_split.deriv_eq]
    have hP1 : DifferentiableAt ℝ
        (deriv (fun s ↦ c₀₀ + c₀₁ * s + c₀₂ * s ^ 2 + c₀₃ * s ^ 3)) 0 :=
      (contDiffAt_deriv' hP_w (m := 2) le_rfl).differentiableAt (by decide)
    have hR1 : DifferentiableAt ℝ (deriv (fun s ↦ s ^ 3 * (s * a₀₄ (0, s)))) 0 :=
      (contDiffAt_deriv' hR_w (m := 2) le_rfl).differentiableAt (by decide)
    rw [deriv_fun_add hP1 hR1, hd2_P_w, hR_w_derivs.2.1]; ring
  have hp03 : pderiv03 g = 6 * c₀₃ := by
    rw [pderiv03_def]
    have hd2_w_split : deriv (deriv (fun w : ℝ ↦ g (0, w))) =ᶠ[𝓝 0]
        fun w ↦ deriv (deriv (fun s ↦ c₀₀ + c₀₁ * s + c₀₂ * s ^ 2 + c₀₃ * s ^ 3)) w +
          deriv (deriv (fun s ↦ s ^ 3 * (s * a₀₄ (0, s)))) w := by
      refine hd_w_split.deriv.trans ?_
      filter_upwards [((contDiffAt_deriv' hP_w (m := 2) le_rfl).eventually (by decide)).and
        ((contDiffAt_deriv' hR_w (m := 2) le_rfl).eventually (by decide))] with w ⟨hp, hr⟩
      exact deriv_fun_add (hp.differentiableAt (by decide)) (hr.differentiableAt (by decide))
    rw [hd2_w_split.deriv_eq]
    have hP2 : DifferentiableAt ℝ
        (deriv (deriv (fun s ↦ c₀₀ + c₀₁ * s + c₀₂ * s ^ 2 + c₀₃ * s ^ 3))) 0 :=
      (contDiffAt_deriv' (contDiffAt_deriv' hP_w (m := 2) le_rfl)
        (m := 1) le_rfl).differentiableAt (by decide)
    have hR2 : DifferentiableAt ℝ (deriv (deriv (fun s ↦ s ^ 3 * (s * a₀₄ (0, s))))) 0 :=
      (contDiffAt_deriv' (contDiffAt_deriv' hR_w (m := 2) le_rfl)
        (m := 1) le_rfl).differentiableAt (by decide)
    rw [deriv_fun_add hP2 hR2, hd2_P_w, deriv_linear_slice, hR_w_derivs.2.2]; simp
  obtain ⟨hrw1, hrw2⟩ := deriv_w_of_rem ha₄₀ ha₃₁ ha₂₂ ha₁₃ ha₀₄
  rcases _root_.mem_nhds_iff.mp hg with ⟨U, hU_eq, hU_open, h0U⟩
  have hR_ev : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), ContDiffAt ℝ 3 R p := hR_c3.eventually (by decide)
  have hu_good : ∀ᶠ u : ℝ in 𝓝 0, (u, (0 : ℝ)) ∈ U ∧ ContDiffAt ℝ 3 R (u, 0) :=
    hu_tend.eventually (Eventually.and (hU_open.mem_nhds h0U) hR_ev)
  have hgw1 : (fun u : ℝ ↦ deriv (fun w ↦ g (u, w)) 0) =ᶠ[𝓝 0]
      fun u ↦ (c₀₁ + c₁₁ * u + c₂₁ * u ^ 2) +
        u ^ 3 * (a₃₁ (u, 0) + u * deriv (fun w ↦ a₄₀ (u, w)) 0) := by
    filter_upwards [hu_good, hrw1] with u ⟨huU, huR⟩ hru
    have hnear : (fun w : ℝ ↦ g (u, w)) =ᶠ[𝓝 0] fun w ↦ P₃ (u, w) + R (u, w) := by
      have hwt : Tendsto (fun w : ℝ ↦ (u, w)) (𝓝 0) (𝓝 (u, 0)) :=
        tendsto_const_nhds.prodMk_nhds tendsto_id
      filter_upwards [hwt.eventually (hU_open.mem_nhds huU)] with w hw
      exact hU_eq hw
    have hP_w1 : HasDerivAt (fun w : ℝ ↦ P₃ (u, w)) (c₀₁ + c₁₁ * u + c₂₁ * u ^ 2) 0 := by
      have hh : (fun w : ℝ ↦ P₃ (u, w)) = fun w ↦
          (c₀₀ + c₁₀ * u + c₂₀ * u ^ 2 + c₃₀ * u ^ 3) +
            (c₀₁ + c₁₁ * u + c₂₁ * u ^ 2) * w + (c₀₂ + c₁₂ * u) * w ^ 2 + c₀₃ * w ^ 3 := by
        funext w; dsimp only [P₃]; ring
      rw [hh]
      have hd_p : DifferentiableAt ℝ (fun w : ℝ ↦
          (c₀₀ + c₁₀ * u + c₂₀ * u ^ 2 + c₃₀ * u ^ 3) +
            (c₀₁ + c₁₁ * u + c₂₁ * u ^ 2) * w + (c₀₂ + c₁₂ * u) * w ^ 2 + c₀₃ * w ^ 3) 0 := by
        fun_prop
      simpa [deriv_cubic_slice] using hd_p.hasDerivAt
    have hR_w1 : DifferentiableAt ℝ (fun w : ℝ ↦ R (u, w)) 0 := by
      have hcomp : ContDiffAt ℝ 3 (fun w : ℝ ↦ R (u, w)) 0 :=
        ContDiffAt.comp (0 : ℝ) (g := R) (f := fun w : ℝ ↦ (u, w)) huR
          ((contDiffAt_const (c := u)).prodMk contDiffAt_id)
      exact hcomp.differentiableAt (by decide)
    rw [hnear.deriv_eq, deriv_fun_add hP_w1.differentiableAt hR_w1, hP_w1.deriv, hru]
  have hrem_w1_c2 : ContDiffAt ℝ 2
      (fun u : ℝ ↦ a₃₁ (u, 0) + u * deriv (fun w ↦ a₄₀ (u, w)) 0) 0 := by
    have ha31_c2 : ContDiffAt ℝ 2 a₃₁ (0, 0) := ha₃₁.of_le (by decide)
    have hcomp : ContDiffAt ℝ 2 (fun u : ℝ ↦ a₃₁ (u, (0 : ℝ))) 0 :=
      ContDiffAt.comp (0 : ℝ) (g := a₃₁) (f := fun u : ℝ ↦ (u, (0 : ℝ))) ha31_c2
        (contDiffAt_id.prodMk (contDiffAt_const (c := (0 : ℝ))))
    exact hcomp.add (contDiffAt_id.mul (contDiffAt_slice_deriv_w (k := 2) ha₄₀))
  have hrem_w1_derivs := hasDerivAt_mul_pow_three_zero hrem_w1_c2
  have hP_q_c2 : ContDiffAt ℝ 2 (fun u : ℝ ↦ c₀₁ + c₁₁ * u + c₂₁ * u ^ 2) 0 := by fun_prop
  have hR_w1_c2 : ContDiffAt ℝ 2
      (fun u : ℝ ↦ u ^ 3 * (a₃₁ (u, 0) + u * deriv (fun w ↦ a₄₀ (u, w)) 0)) 0 :=
    (contDiffAt_id.pow 3).mul hrem_w1_c2
  have hp11 : pderiv11 g = c₁₁ := by
    rw [pderiv11_def, hgw1.deriv_eq, deriv_fun_add (hP_q_c2.differentiableAt (by decide))
      (hR_w1_c2.differentiableAt (by decide)), deriv_quad_slice, hrem_w1_derivs.1]
    ring
  have hp21 : pderiv21 g = 2 * c₂₁ := by
    rw [pderiv21_def]
    have hd_gw1 : deriv (fun u : ℝ ↦ deriv (fun w ↦ g (u, w)) 0) =ᶠ[𝓝 0]
        fun u ↦ deriv (fun s ↦ c₀₁ + c₁₁ * s + c₂₁ * s ^ 2) u +
          deriv (fun s ↦ s ^ 3 * (a₃₁ (s, 0) + s * deriv (fun w ↦ a₄₀ (s, w)) 0)) u := by
      refine hgw1.deriv.trans ?_
      filter_upwards [(hP_q_c2.eventually (by decide)).and (hR_w1_c2.eventually (by decide))] with
        u ⟨hp, hr⟩
      exact deriv_fun_add (hp.differentiableAt (by decide)) (hr.differentiableAt (by decide))
    rw [hd_gw1.deriv_eq]
    have hP1 : DifferentiableAt ℝ (deriv (fun s ↦ c₀₁ + c₁₁ * s + c₂₁ * s ^ 2)) 0 :=
      (contDiffAt_deriv' hP_q_c2 (m := 1) le_rfl).differentiableAt (by decide)
    have hR1 : DifferentiableAt ℝ
        (deriv (fun s ↦ s ^ 3 * (a₃₁ (s, 0) + s * deriv (fun w ↦ a₄₀ (s, w)) 0))) 0 :=
      (contDiffAt_deriv' hR_w1_c2 (m := 1) le_rfl).differentiableAt (by decide)
    rw [deriv_fun_add hP1 hR1, deriv_quad_slice, deriv_linear_slice, hrem_w1_derivs.2.1]; simp
  have hgw2 : (fun u : ℝ ↦ deriv (deriv (fun w ↦ g (u, w))) 0) =ᶠ[𝓝 0]
      fun u ↦ (2 * c₀₂ + 2 * c₁₂ * u) +
        u ^ 2 * (2 * a₂₂ (u, 0) + 2 * u * deriv (fun w ↦ a₃₁ (u, w)) 0 +
          u ^ 2 * deriv (deriv (fun w ↦ a₄₀ (u, w))) 0) := by
    filter_upwards [hu_good, hrw2] with u ⟨huU, huR⟩ hru2
    have hnear : (fun w : ℝ ↦ g (u, w)) =ᶠ[𝓝 0] fun w ↦ P₃ (u, w) + R (u, w) := by
      have hwt : Tendsto (fun w : ℝ ↦ (u, w)) (𝓝 0) (𝓝 (u, 0)) :=
        tendsto_const_nhds.prodMk_nhds tendsto_id
      filter_upwards [hwt.eventually (hU_open.mem_nhds huU)] with w hw
      exact hU_eq hw
    have hP_c2 : ContDiffAt ℝ 2 (fun w : ℝ ↦ P₃ (u, w)) 0 := by
      dsimp only [P₃]; fun_prop
    have hR_c2 : ContDiffAt ℝ 2 (fun w : ℝ ↦ R (u, w)) 0 :=
      ContDiffAt.comp (0 : ℝ) (g := R) (f := fun w : ℝ ↦ (u, w)) (huR.of_le (by decide))
        ((contDiffAt_const (c := u)).prodMk contDiffAt_id)
    have hd1_near : deriv (fun w ↦ g (u, w)) =ᶠ[𝓝 0]
        fun w ↦ deriv (fun s ↦ P₃ (u, s)) w + deriv (fun s ↦ R (u, s)) w := by
      refine hnear.deriv.trans ?_
      filter_upwards [(hP_c2.eventually (by decide)).and (hR_c2.eventually (by decide))] with
        w ⟨hp, hr⟩
      exact deriv_fun_add (hp.differentiableAt (by decide)) (hr.differentiableAt (by decide))
    have hP_d1 : DifferentiableAt ℝ (deriv (fun s ↦ P₃ (u, s))) 0 :=
      (contDiffAt_deriv' hP_c2 (m := 1) le_rfl).differentiableAt (by decide)
    have hR_d1 : DifferentiableAt ℝ (deriv (fun s ↦ R (u, s))) 0 :=
      (contDiffAt_deriv' hR_c2 (m := 1) le_rfl).differentiableAt (by decide)
    have hP_d2 : deriv (deriv (fun w ↦ P₃ (u, w))) 0 = 2 * c₀₂ + 2 * c₁₂ * u := by
      have hh : (fun w : ℝ ↦ P₃ (u, w)) = fun w ↦
          (c₀₀ + c₁₀ * u + c₂₀ * u ^ 2 + c₃₀ * u ^ 3) +
            (c₀₁ + c₁₁ * u + c₂₁ * u ^ 2) * w + (c₀₂ + c₁₂ * u) * w ^ 2 + c₀₃ * w ^ 3 := by
        funext w; dsimp only [P₃]; ring
      rw [hh, deriv_cubic_slice, deriv_quad_slice]; ring
    rw [hd1_near.deriv_eq, deriv_fun_add hP_d1 hR_d1, hP_d2, hru2]
  have hrem_w2_cont : ContinuousAt
      (fun u : ℝ ↦ 2 * a₂₂ (u, 0) + 2 * u * deriv (fun w ↦ a₃₁ (u, w)) 0 +
        u ^ 2 * deriv (deriv (fun w ↦ a₄₀ (u, w))) 0) 0 := by
    have ha22_cont : ContinuousAt (fun u : ℝ ↦ a₂₂ (u, (0 : ℝ))) 0 :=
      ContinuousAt.comp (x := (0 : ℝ)) (g := a₂₂) (f := fun u : ℝ ↦ (u, (0 : ℝ)))
        ha₂₂.continuousAt (continuousAt_id.prodMk (continuousAt_const (y := (0 : ℝ))))
    have ha31_cont : ContinuousAt (fun u : ℝ ↦ deriv (fun w ↦ a₃₁ (u, w)) 0) 0 :=
      (contDiffAt_slice_deriv_w (k := 2) ha₃₁).continuousAt
    have ha40_cont : ContinuousAt (fun u : ℝ ↦ deriv (deriv (fun w ↦ a₄₀ (u, w))) 0) 0 :=
      (contDiffAt_slice_deriv2_w (k := 1) ha₄₀).continuousAt
    exact ((continuousAt_const.fun_mul ha22_cont).fun_add
      ((continuousAt_const.fun_mul continuousAt_id).fun_mul ha31_cont)).fun_add
      ((continuous_pow 2).continuousAt.fun_mul ha40_cont)
  have hP_l_diff : DifferentiableAt ℝ (fun u : ℝ ↦ 2 * c₀₂ + 2 * c₁₂ * u) 0 := by fun_prop
  have hR_w2_diff : DifferentiableAt ℝ
      (fun u : ℝ ↦ u ^ 2 * (2 * a₂₂ (u, 0) + 2 * u * deriv (fun w ↦ a₃₁ (u, w)) 0 +
        u ^ 2 * deriv (deriv (fun w ↦ a₄₀ (u, w))) 0)) 0 := by
    let tail : ℝ → ℝ := fun t ↦ 2 * a₂₂ (t, 0) + 2 * t * deriv (fun w ↦ a₃₁ (t, w)) 0 +
      t ^ 2 * deriv (deriv (fun w ↦ a₄₀ (t, w))) 0
    have hlim : Tendsto (fun t : ℝ ↦ slope (fun s ↦ s * (s * tail s)) 0 t) (𝓝[≠] 0) (𝓝 0) := by
      have hev : (fun t : ℝ ↦ slope (fun s ↦ s * (s * tail s)) 0 t) =ᶠ[𝓝[≠] 0]
          fun t ↦ t * tail t := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
        simp only [slope_def_field, zero_mul, sub_zero]
        field_simp [ht]
      have hcont : ContinuousAt (fun t : ℝ ↦ t * tail t) 0 := continuousAt_id.fun_mul hrem_w2_cont
      exact (tendsto_congr' hev).mpr (by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds)
    exact ((hasDerivAt_iff_tendsto_slope.mpr hlim).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by dsimp only [tail]; ring)).differentiableAt
  have hp12 : pderiv12 g = 2 * c₁₂ := by
    rw [pderiv12_def, hgw2.deriv_eq, deriv_fun_add hP_l_diff hR_w2_diff, deriv_linear_slice,
      deriv_mul_pow_two_continuous_zero hrem_w2_cont, add_zero]
  exact ⟨hp20, hp11, hp02, hp30, hp21, hp12, hp03⟩

/-- Canonical radial Hopf normal-form vector field
`(-om * w + c * u * (u ^ 2 + w ^ 2), om * u + c * w * (u ^ 2 + w ^ 2))`. -/
@[expose] def radialHopfField (om c : ℝ) (uw : ℝ × ℝ) : ℝ × ℝ :=
  (-om * uw.2 + c * uw.1 * (uw.1 ^ 2 + uw.2 ^ 2),
    om * uw.1 + c * uw.2 * (uw.1 ^ 2 + uw.2 ^ 2))

/-- Defining equation for `radialHopfField`. -/
theorem radialHopfField_def (om c : ℝ) (uw : ℝ × ℝ) :
    radialHopfField om c uw =
      (-om * uw.2 + c * uw.1 * (uw.1 ^ 2 + uw.2 ^ 2),
        om * uw.1 + c * uw.2 * (uw.1 ^ 2 + uw.2 ^ 2)) := rfl

/-- Componentwise evaluation of `radialHopfField`. -/
@[simp, grind =] theorem radialHopfField_apply (om c u w : ℝ) :
    radialHopfField om c (u, w) =
      (-om * w + c * u * (u ^ 2 + w ^ 2), om * u + c * w * (u ^ 2 + w ^ 2)) := rfl

/-- Linearization matrix `[[0, -om], [om, 0]]` of `radialHopfField om c` at `(0, 0)`. -/
@[expose] def radialHopfMatrix (om : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 0 else -om) else (if j = 0 then om else 0)

/-- Defining equation for `radialHopfMatrix`. -/
theorem radialHopfMatrix_def (om : ℝ) :
    radialHopfMatrix om = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 0 else -om) else (if j = 0 then om else 0) := rfl

/-- Trace and determinant of `radialHopfMatrix om`. -/
theorem radialHopfMatrix_trace_det (om : ℝ) :
    (radialHopfMatrix om).trace = 0 ∧ (radialHopfMatrix om).det = om ^ 2 ∧
      radialHopfMatrix om 0 0 = 0 ∧ radialHopfMatrix om 0 1 = -om ∧
      radialHopfMatrix om 1 0 = om := by
  simp [radialHopfMatrix_def, Matrix.trace_fin_two, Matrix.det_fin_two]; ring

/-- Benchmark evaluation: `planarHopfCubicCoeff` of `radialHopfField om c` at `(0, 0)` equals `c`
for all `om > 0`. -/
theorem planarHopfCubicCoeff_radialHopfField {om : ℝ} (hom : 0 < om) (c : ℝ) :
    planarHopfCubicCoeff (radialHopfField om c) (0, 0) (radialHopfMatrix om) = c := by
  have htr_det := radialHopfMatrix_trace_det om
  have hsqrt : Real.sqrt (radialHopfMatrix om).det = om := by
    rw [htr_det.2.1, Real.sqrt_sq hom.le]
  rw [planarHopfCubicCoeff_def, hsqrt, htr_det.2.2.1, htr_det.2.2.2.1]
  have hfield : hopfTransformedField (radialHopfField om c) (0, 0) 0 (-om) om =
      radialHopfField om c := by
    funext ⟨u, w⟩
    simp only [hopfTransformedField_apply, radialHopfField_apply]
    ext <;> dsimp only
    · rw [show (0 : ℝ) + u = u by ring, show (0 : ℝ) - 0 / (-om) * u - om / (-om) * w = w by
        field_simp [hom.ne']; ring]
    · rw [show (0 : ℝ) + u = u by ring, show (0 : ℝ) - 0 / (-om) * u - om / (-om) * w = w by
        field_simp [hom.ne']; ring]
      field_simp [hom.ne']; ring
  rw [hfield, canonicalHopfCubicCoeff_def]
  have hp1 : ∀ p : ℝ × ℝ, (radialHopfField om c p).1 =
      (0 + 0 * p.1 + (-om) * p.2 + 0 * p.1 ^ 2 + 0 * p.1 * p.2 + 0 * p.2 ^ 2 +
        c * p.1 ^ 3 + 0 * p.1 ^ 2 * p.2 + c * p.1 * p.2 ^ 2 + 0 * p.2 ^ 3) +
      (p.1 ^ 4 * 0 + p.1 ^ 3 * p.2 * 0 + p.1 ^ 2 * p.2 ^ 2 * 0 +
        p.1 * p.2 ^ 3 * 0 + p.2 ^ 4 * 0) := fun p ↦ by
    dsimp only [radialHopfField]; ring
  have hp2 : ∀ p : ℝ × ℝ, (radialHopfField om c p).2 =
      (0 + om * p.1 + 0 * p.2 + 0 * p.1 ^ 2 + 0 * p.1 * p.2 + 0 * p.2 ^ 2 +
        0 * p.1 ^ 3 + c * p.1 ^ 2 * p.2 + 0 * p.1 * p.2 ^ 2 + c * p.2 ^ 3) +
      (p.1 ^ 4 * 0 + p.1 ^ 3 * p.2 * 0 + p.1 ^ 2 * p.2 ^ 2 * 0 +
        p.1 * p.2 ^ 3 * 0 + p.2 ^ 4 * 0) := fun p ↦ by
    dsimp only [radialHopfField]; ring
  have j1 := pderiv_of_cubic_jet_add_pow_four (fun p ↦ (radialHopfField om c p).1)
    0 0 (-om) 0 0 0 c 0 c 0 0 0 0 0 0
    contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_const
    (Eventually.of_forall hp1)
  have j2 := pderiv_of_cubic_jet_add_pow_four (fun p ↦ (radialHopfField om c p).2)
    0 om 0 0 0 0 0 c 0 c 0 0 0 0 0
    contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_const
    (Eventually.of_forall hp2)
  dsimp only
  rw [j1.1, j1.2.1, j1.2.2.1, j1.2.2.2.1, j1.2.2.2.2.2.1,
    j2.1, j2.2.1, j2.2.2.1, j2.2.2.2.2.1, j2.2.2.2.2.2.2]
  field_simp [hom.ne']; ring

/-- Benchmark evaluation: `matcontHopfAlpha` of `radialHopfField om c` equals `2 * c` (`om > 0`). -/
theorem matcontHopfAlpha_radialHopfField {om : ℝ} (hom : 0 < om) (c : ℝ) :
    matcontHopfAlpha (radialHopfField om c) (0, 0) (radialHopfMatrix om) = 2 * c := by
  have htr_det := radialHopfMatrix_trace_det om
  rw [matcontHopfAlpha_def, planarHopfCubicCoeff_radialHopfField hom c, htr_det.2.2.2.1,
    htr_det.2.2.2.2]
  field_simp [hom.ne']; ring

/-- Benchmark evaluation: `kuznetsovFirstLyapunov` of `radialHopfField om c` equals `2 * c / om`
(`om > 0`), negative in the supercritical case `c < 0` and positive in the subcritical case
`c > 0`. -/
theorem kuznetsovFirstLyapunov_radialHopfField {om : ℝ} (hom : 0 < om) (c : ℝ) :
    kuznetsovFirstLyapunov (radialHopfField om c) (0, 0) (radialHopfMatrix om) = 2 * c / om := by
  have htr_det := radialHopfMatrix_trace_det om
  have hsqrt : Real.sqrt (radialHopfMatrix om).det = om := by
    rw [htr_det.2.1, Real.sqrt_sq hom.le]
  rw [kuznetsovFirstLyapunov_def, matcontHopfAlpha_radialHopfField hom c, hsqrt]

end Papers.arxiv_2205_14982

end
