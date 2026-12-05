module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Mustafa, "PDM Klein-Gordon particles in
   G\"odel-type Som-Raychaudhuri cosmic string spacetime background", arXiv:2204.13298 (v1),
   https://arxiv.org/abs/2204.13298, DOI: https://doi.org/10.1140/epjp/s13360-022-03630-6.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_13298.Spacetime
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# General PDM Klein–Gordon Equation on Som–Raychaudhuri Spacetime

Formalizes Section 4 (Eqs. (20)–(27)) and the position-dependent mass (PDM) effective potential
instantiations in §4.1 (Eqs. (28)–(29)) and §4.4 (Eqs. (50)–(51)) of O. Mustafa,
*PDM Klein-Gordon particles in Gödel-type Som-Raychaudhuri cosmic string spacetime background*,
`arXiv:2204.13298v1` (`main.tex`):

1. Operators (`Eqs. (20)–(25)`): `gaugeCovariantDeriv`, `pdmShift`, `pdmShiftVec`,
   `pdmCovariantDeriv`, `pdmKleinGordonOp`, and `srGeneralPDMKGOp`.
2. Erratum #3 disproof (`pdmKleinGordonOp_literal_ne_general`, `5 ≠ -1` for `sOut = sIn = 1`) and
   repair (`pdmKleinGordonOp_srMetric_repaired_eq_general`, `sOut = 1`, `sIn = -1`).
3. Effective potential `pdmEffPotential` (`M(r)`, `Eq. (27)`), radial identity
   `pdm_radDeriv_identity`, and separation equivalence `pdmKleinGordon_sep_iff_radialEq`
   (`Eq. (26)`).
4. Explicit PDM potentials for `f(r) = exp(4 β r)` (`Eq. (29)`) and `f(r) = exp(2 ξ E r^2)`
   (`Eq. (51)`).

## Main declarations

* `gaugeCovariantDeriv`, `pdmShift`, `pdmShiftVec`, `pdmCovariantDeriv`, `pdmKleinGordonOp`,
  `srGeneralPDMKGOp`.
* `pdmKleinGordonOp_literal_ne_general`, `pdmKleinGordonOp_srMetric_repaired_eq`,
  `pdmKleinGordonOp_srMetric_repaired_eq_general`.
* `pdmEffPotential`, `pdmEffPotential_eq_shift`, `pdm_radDeriv_identity`, `pdmRadialAnsatz`,
  `pdmKleinGordon_sep_iff_radialEq`.
* `pdmShift_exp_four_mul`, `pdmEffPotential_exp_four_mul`, `pdmShift_exp_two_mul_sq`,
  `pdmEffPotential_exp_two_mul_sq`.

## Source correspondence (`main.tex`)

* Eqs. `\eqref{EM-KG eq}`–`\eqref{covariant derivatives}` (lines 402–453): `gaugeCovariantDeriv`,
  `pdmShift`, `pdmShiftVec`, `pdmCovariantDeriv`, `pdmKleinGordonOp`, `srGeneralPDMKGOp`,
  `pdmKleinGordonOp_literal_ne_general`, `pdmKleinGordonOp_srMetric_repaired_eq`,
  `pdmKleinGordonOp_srMetric_repaired_eq_general`.
* Eqs. `\eqref{PDM-KG1}`–`\eqref{M(r)}` (lines 461–474): `pdmEffPotential`,
  `pdm_radDeriv_identity`, `pdmRadialAnsatz`, `pdmKleinGordon_sep_iff_radialEq`.
* Eqs. `\eqref{f(r)-Coulomb}`–`\eqref{M(r)-Coulomb}` (lines 488–494): `pdmShift_exp_four_mul`,
  `pdmEffPotential_exp_four_mul`.
* Eqs. `\eqref{PDM KG-oscillator}`–`\eqref{Oscillator PDM}` (lines 710–715):
  `pdmShift_exp_two_mul_sq`, `pdmEffPotential_exp_two_mul_sq`.

## Formalization Notes

* Eq. `\eqref{EM-KG eq1}` (lines 433–436) applies the same `\tilde{D}_μ = ∂_μ + \mathcal{F}_μ -`
  `i e A_μ` both inside and outside, whereas `Eq. \eqref{General-PDM-KG}` (lines 439–442) uses
  the symmetric Mustafa–Mazharimousavi ordering (`\tilde{D}_+` outside, `\tilde{D}_-` inside).
  Formalized with counterexample `pdmKleinGordonOp_literal_ne_general` (`5 ≠ -1`) and repair
  `pdmKleinGordonOp_srMetric_repaired_eq_general`.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_13298

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Gauge-Covariant and PDM-Covariant Differential Operators -/

/-- Gauge-covariant derivative `D_μ Ψ(x) = ∂_μ Ψ(x) - i e A_μ(x) Ψ(x)` (`Eq. \eqref{EM-KG eq}`).
-/
def gaugeCovariantDeriv (e : ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (μ : Fin 4)
    (Ψ : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  coordPartial μ Ψ x - Complex.I * (e * A μ x : ℂ) * Ψ x

theorem gaugeCovariantDeriv_def (e : ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (μ : Fin 4)
    (Ψ : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) :
    gaugeCovariantDeriv e A μ Ψ x =
      coordPartial μ Ψ x - Complex.I * (e * A μ x : ℂ) * Ψ x := by rfl

/-- Radial position-dependent mass (PDM) shift `\mathcal{F}_r(r) = f'(r) / (4 f(r))`
(`Eq. \eqref{f(r)}`). -/
def pdmShift (f : ℝ → ℝ) (r : ℝ) : ℝ := deriv f r / (4 * f r)

theorem pdmShift_def (f : ℝ → ℝ) (r : ℝ) : pdmShift f r = deriv f r / (4 * f r) := by rfl

/-- Spacetime PDM deformation covector `\mathcal{F}_μ = (0, \mathcal{F}_r, 0, 0)`
(`Eq. \eqref{f(r)}`). -/
def pdmShiftVec (f : ℝ → ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  if μ = 1 then pdmShift f (x 1) else 0

theorem pdmShiftVec_def (f : ℝ → ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    pdmShiftVec f μ x = if μ = 1 then pdmShift f (x 1) else 0 := by rfl

@[simp] theorem pdmShiftVec_zero (f : ℝ → ℝ) (x : Fin 4 → ℝ) : pdmShiftVec f 0 x = 0 := by rfl
@[simp] theorem pdmShiftVec_one (f : ℝ → ℝ) (x : Fin 4 → ℝ) :
    pdmShiftVec f 1 x = pdmShift f (x 1) := by rfl
@[simp] theorem pdmShiftVec_two (f : ℝ → ℝ) (x : Fin 4 → ℝ) : pdmShiftVec f 2 x = 0 := by rfl
@[simp] theorem pdmShiftVec_three (f : ℝ → ℝ) (x : Fin 4 → ℝ) : pdmShiftVec f 3 x = 0 := by rfl

/-- PDM gauge-covariant derivative
`\tilde{D}_μ^{(s)} Ψ(x) = ∂_μ Ψ(x) + s \mathcal{F}_μ(x) Ψ(x) - i e A_μ(x) Ψ(x)`, with
`s = +1` for `\tilde{D}_+` and `s = -1` for `\tilde{D}_-` (`Eqs. \eqref{EM-KG eq1}` and
`\eqref{General-PDM-KG}`). -/
def pdmCovariantDeriv (e : ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (f : ℝ → ℝ) (s : ℝ)
    (μ : Fin 4) (Ψ : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  coordPartial μ Ψ x + (s * pdmShiftVec f μ x : ℂ) * Ψ x - Complex.I * (e * A μ x : ℂ) * Ψ x

theorem pdmCovariantDeriv_def (e : ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (f : ℝ → ℝ) (s : ℝ)
    (μ : Fin 4) (Ψ : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) :
    pdmCovariantDeriv e A f s μ Ψ x =
      coordPartial μ Ψ x + (s * pdmShiftVec f μ x : ℂ) * Ψ x -
        Complex.I * (e * A μ x : ℂ) * Ψ x := by rfl

theorem pdmCovariantDeriv_eq_gaugeCovariantDeriv_add (e : ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (f : ℝ → ℝ) (s : ℝ) (μ : Fin 4) (Ψ : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) :
    pdmCovariantDeriv e A f s μ Ψ x =
      gaugeCovariantDeriv e A μ Ψ x + (s * pdmShiftVec f μ x : ℂ) * Ψ x := by
  rw [pdmCovariantDeriv_def, gaugeCovariantDeriv_def]; ring

/-- Covariant PDM Klein–Gordon wave operator
`(1 / √(-g)) \tilde{D}_μ^{(s_out)} (√(-g) g^{μν} \tilde{D}_ν^{(s_in)} Ψ)`
(`Eq. \eqref{EM-KG eq1}` for `sOut = sIn = 1`; symmetric Mustafa–Mazharimousavi ordering for
`sOut = 1`, `sIn = -1`). -/
def pdmKleinGordonOp (gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (sqrtNegDet : (Fin 4 → ℝ) → ℝ) (e : ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (f : ℝ → ℝ) (sOut sIn : ℝ) (Ψ : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  ((sqrtNegDet x : ℂ))⁻¹ *
    ∑ μ : Fin 4, pdmCovariantDeriv e A f sOut μ
      (fun y ↦ ∑ ν : Fin 4,
        ((sqrtNegDet y * gInv y μ ν : ℝ) : ℂ) * pdmCovariantDeriv e A f sIn ν Ψ y) x

theorem pdmKleinGordonOp_def (gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (sqrtNegDet : (Fin 4 → ℝ) → ℝ) (e : ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (f : ℝ → ℝ) (sOut sIn : ℝ) (Ψ : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) :
    pdmKleinGordonOp gInv sqrtNegDet e A f sOut sIn Ψ x =
      ((sqrtNegDet x : ℂ))⁻¹ *
        ∑ μ : Fin 4, pdmCovariantDeriv e A f sOut μ
          (fun y ↦ ∑ ν : Fin 4,
            ((sqrtNegDet y * gInv y μ ν : ℝ) : ℂ) * pdmCovariantDeriv e A f sIn ν Ψ y) x := by
  rfl

/-- Explicit cylindrical-coordinate expansion of the LHS differential operator in
`Eq. \eqref{General-PDM-KG}`:
`-D_t² Ψ + (1/r) D_r (r [D_r - \mathcal{F}_r] Ψ) + (Ω r D_t - (1/(α r)) D_φ)² Ψ + D_z² Ψ`
`+ \mathcal{F}_r (D_r - \mathcal{F}_r) Ψ`. -/
def srGeneralPDMKGOp (α Ω e : ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (f : ℝ → ℝ)
    (Ψ : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  (-gaugeCovariantDeriv e A 0 (gaugeCovariantDeriv e A 0 Ψ) x) +
    ((1 / x 1 : ℝ) : ℂ) * gaugeCovariantDeriv e A 1
      (fun y ↦ (y 1 : ℂ) * (gaugeCovariantDeriv e A 1 Ψ y -
        (pdmShift f (y 1) : ℂ) * Ψ y)) x +
    (((Ω * x 1 : ℝ) : ℂ) * gaugeCovariantDeriv e A 0
      (fun y ↦ ((Ω * y 1 : ℝ) : ℂ) * gaugeCovariantDeriv e A 0 Ψ y -
        ((1 / (α * y 1) : ℝ) : ℂ) * gaugeCovariantDeriv e A 2 Ψ y) x -
      ((1 / (α * x 1) : ℝ) : ℂ) * gaugeCovariantDeriv e A 2
        (fun y ↦ ((Ω * y 1 : ℝ) : ℂ) * gaugeCovariantDeriv e A 0 Ψ y -
          ((1 / (α * y 1) : ℝ) : ℂ) * gaugeCovariantDeriv e A 2 Ψ y) x) +
    gaugeCovariantDeriv e A 3 (gaugeCovariantDeriv e A 3 Ψ) x +
    (pdmShift f (x 1) : ℂ) *
      (gaugeCovariantDeriv e A 1 Ψ x - (pdmShift f (x 1) : ℂ) * Ψ x)

theorem srGeneralPDMKGOp_def (α Ω e : ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (f : ℝ → ℝ)
    (Ψ : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) :
    srGeneralPDMKGOp α Ω e A f Ψ x =
      (-gaugeCovariantDeriv e A 0 (gaugeCovariantDeriv e A 0 Ψ) x) +
        ((1 / x 1 : ℝ) : ℂ) * gaugeCovariantDeriv e A 1
          (fun y ↦ (y 1 : ℂ) * (gaugeCovariantDeriv e A 1 Ψ y -
            (pdmShift f (y 1) : ℂ) * Ψ y)) x +
        (((Ω * x 1 : ℝ) : ℂ) * gaugeCovariantDeriv e A 0
          (fun y ↦ ((Ω * y 1 : ℝ) : ℂ) * gaugeCovariantDeriv e A 0 Ψ y -
            ((1 / (α * y 1) : ℝ) : ℂ) * gaugeCovariantDeriv e A 2 Ψ y) x -
          ((1 / (α * x 1) : ℝ) : ℂ) * gaugeCovariantDeriv e A 2
            (fun y ↦ ((Ω * y 1 : ℝ) : ℂ) * gaugeCovariantDeriv e A 0 Ψ y -
              ((1 / (α * y 1) : ℝ) : ℂ) * gaugeCovariantDeriv e A 2 Ψ y) x) +
        gaugeCovariantDeriv e A 3 (gaugeCovariantDeriv e A 3 Ψ) x +
        (pdmShift f (x 1) : ℂ) *
          (gaugeCovariantDeriv e A 1 Ψ x - (pdmShift f (x 1) : ℂ) * Ψ x) := by rfl

/-! ### 2. Private Calculus Helpers -/

private lemma coordPartial_congr_nhds {μ : Fin 4} {Φ₁ Φ₂ : (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ}
    (h : Φ₁ =ᶠ[𝓝 x] Φ₂) : coordPartial μ Φ₁ x = coordPartial μ Φ₂ x := by
  rw [coordPartial_def, coordPartial_def, h.fderiv_eq]

private lemma coordPartial_const (μ : Fin 4) (c : ℂ) (x : Fin 4 → ℝ) :
    coordPartial μ (fun _ ↦ c) x = 0 := by
  rw [coordPartial_of_hasFDerivAt (hasFDerivAt_const c x)]; rfl

private lemma differentiableAt_radial_ofReal {g : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hg : DifferentiableAt ℝ g (x 1)) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ (g (y 1) : ℂ)) x := by
  have h : (fun y : Fin 4 → ℝ ↦ (g (y 1) : ℂ)) =
      (fun t : ℝ ↦ (g t : ℂ)) ∘
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1 := rfl
  rw [h]
  exact (Complex.ofRealCLM.differentiableAt.comp (x 1) hg).comp x
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).differentiableAt

private lemma differentiableAt_radial_mul {g : ℝ → ℝ} {Φ : (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ}
    (hg : DifferentiableAt ℝ g (x 1)) (hΦ : DifferentiableAt ℝ Φ x) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ (g (y 1) : ℂ) * Φ y) x :=
  (differentiableAt_radial_ofReal hg).fun_mul hΦ

private lemma coordPartial_radial_ofReal (μ : Fin 4) {g : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hg : DifferentiableAt ℝ g (x 1)) :
    coordPartial μ (fun y : Fin 4 → ℝ ↦ (g (y 1) : ℂ)) x =
      if μ = 1 then ((deriv g (x 1) : ℝ) : ℂ) else 0 := by
  have hgc : HasDerivAt (fun t : ℝ ↦ (g t : ℂ)) ((deriv g (x 1) : ℝ) : ℂ) (x 1) :=
    hg.hasDerivAt.ofReal_comp
  rw [coordPartial_comp_coord hgc.differentiableAt, hgc.deriv]

private lemma differentiableAt_coordPartial_of_contDiffAt {Ψ : (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ}
    (hΨ : ContDiffAt ℝ 2 Ψ x) (ν : Fin 4) : DifferentiableAt ℝ (coordPartial ν Ψ) x := by
  let ev : ((Fin 4 → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (Pi.single ν (1 : ℝ))
  have hfn : coordPartial ν Ψ = ev ∘ fderiv ℝ Ψ := funext fun y ↦ coordPartial_def ν Ψ y
  rw [hfn]
  exact ev.differentiableAt.comp x
    ((hΨ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))

private lemma differentiableAt_deriv_of_contDiffAt {f : ℝ → ℝ} {r : ℝ}
    (hf : ContDiffAt ℝ 2 f r) : DifferentiableAt ℝ (deriv f) r := by
  let ev : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  have hfn : deriv f = ev ∘ fderiv ℝ f :=
    funext fun t ↦ (fderiv_apply_one_eq_deriv : fderiv ℝ f t 1 = deriv f t).symm
  rw [hfn]
  exact ev.differentiableAt.comp r
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))

private lemma differentiableAt_pdmShift {f : ℝ → ℝ} {r : ℝ} (hf : ContDiffAt ℝ 2 f r)
    (hf_ne : f r ≠ 0) : DifferentiableAt ℝ (pdmShift f) r := by
  have hfn : pdmShift f = fun t ↦ deriv f t / (4 * f t) := funext fun t ↦ pdmShift_def f t
  rw [hfn]
  exact (differentiableAt_deriv_of_contDiffAt hf).fun_div
    ((hf.differentiableAt (by norm_num)).const_mul (4 : ℝ))
    (mul_ne_zero four_ne_zero hf_ne)

private lemma hasDerivAt_pdmShift {f : ℝ → ℝ} {r : ℝ} (hf : ContDiffAt ℝ 2 f r)
    (hf_ne : f r ≠ 0) : HasDerivAt (pdmShift f)
      ((deriv (deriv f) r * (4 * f r) - deriv f r * (4 * deriv f r)) / (4 * f r) ^ 2) r := by
  have hfn : pdmShift f = fun t ↦ deriv f t / (4 * f t) := funext fun t ↦ pdmShift_def f t
  rw [hfn]
  exact (differentiableAt_deriv_of_contDiffAt hf).hasDerivAt.fun_div
    (((hf.differentiableAt (by norm_num)).hasDerivAt).const_mul (4 : ℝ))
    (mul_ne_zero four_ne_zero hf_ne)

private lemma gaugeCovariantDeriv_congr_nhds (e : ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (μ : Fin 4) {Φ₁ Φ₂ : (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ} (h : Φ₁ =ᶠ[𝓝 x] Φ₂) :
    gaugeCovariantDeriv e A μ Φ₁ x = gaugeCovariantDeriv e A μ Φ₂ x := by
  rw [gaugeCovariantDeriv_def, gaugeCovariantDeriv_def, coordPartial_congr_nhds h, h.eq_of_nhds]

private lemma gaugeCovariantDeriv_add (e : ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (μ : Fin 4)
    {Φ₁ Φ₂ : (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ}
    (h₁ : DifferentiableAt ℝ Φ₁ x) (h₂ : DifferentiableAt ℝ Φ₂ x) :
    gaugeCovariantDeriv e A μ (fun y ↦ Φ₁ y + Φ₂ y) x =
      gaugeCovariantDeriv e A μ Φ₁ x + gaugeCovariantDeriv e A μ Φ₂ x := by
  rw [gaugeCovariantDeriv_def, gaugeCovariantDeriv_def, gaugeCovariantDeriv_def,
    coordPartial_add μ h₁ h₂]; ring

private lemma gaugeCovariantDeriv_sub (e : ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (μ : Fin 4)
    {Φ₁ Φ₂ : (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ}
    (h₁ : DifferentiableAt ℝ Φ₁ x) (h₂ : DifferentiableAt ℝ Φ₂ x) :
    gaugeCovariantDeriv e A μ (fun y ↦ Φ₁ y - Φ₂ y) x =
      gaugeCovariantDeriv e A μ Φ₁ x - gaugeCovariantDeriv e A μ Φ₂ x := by
  rw [gaugeCovariantDeriv_def, gaugeCovariantDeriv_def, gaugeCovariantDeriv_def,
    coordPartial_sub μ h₁ h₂]; ring

private lemma gaugeCovariantDeriv_const_mul (e : ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (μ : Fin 4) (c : ℂ) {Φ : (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ}
    (hΦ : DifferentiableAt ℝ Φ x) :
    gaugeCovariantDeriv e A μ (fun y ↦ c * Φ y) x = c * gaugeCovariantDeriv e A μ Φ x := by
  rw [gaugeCovariantDeriv_def, gaugeCovariantDeriv_def, coordPartial_const_mul μ c hΦ]; ring

private lemma gaugeCovariantDeriv_radial_mul (e : ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ)
    {μ : Fin 4} (hμ : μ ≠ 1) {g : ℝ → ℝ} {Φ : (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ}
    (hg : DifferentiableAt ℝ g (x 1)) (hΦ : DifferentiableAt ℝ Φ x) :
    gaugeCovariantDeriv e A μ (fun y ↦ (g (y 1) : ℂ) * Φ y) x =
      (g (x 1) : ℂ) * gaugeCovariantDeriv e A μ Φ x := by
  rw [gaugeCovariantDeriv_def, gaugeCovariantDeriv_def,
    coordPartial_mul μ (differentiableAt_radial_ofReal hg) hΦ,
    coordPartial_radial_ofReal μ hg, ite_eq_right_iff.mpr fun h ↦ (hμ h).elim]; ring

private lemma differentiableAt_gaugeCovariantDeriv_radial {e : ℝ}
    {A : Fin 4 → (Fin 4 → ℝ) → ℝ} {V Aφ : ℝ → ℝ} {Ψ : (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ}
    (hx : x ∈ srOpen) (hV : DifferentiableAt ℝ V (x 1)) (hAφ : DifferentiableAt ℝ Aφ (x 1))
    (hA0 : ∀ y ∈ srChart, e * A 0 y = V (y 1)) (hA1 : ∀ y ∈ srChart, A 1 y = 0)
    (hA2 : ∀ y ∈ srChart, A 2 y = Aφ (y 1)) (hA3 : ∀ y ∈ srChart, A 3 y = 0)
    (hΨ : ContDiffAt ℝ 2 Ψ x) (ν : Fin 4) :
    DifferentiableAt ℝ (gaugeCovariantDeriv e A ν Ψ) x := by
  have hmem : ∀ᶠ y in 𝓝 x, y ∈ srChart :=
    isOpen_srChart.mem_nhds (mem_srChart_iff.mpr (mem_srOpen_iff.mp hx))
  have hΨd : DifferentiableAt ℝ Ψ x := hΨ.differentiableAt (by norm_num)
  have heA : DifferentiableAt ℝ (fun y ↦ (e * A ν y : ℂ)) x :=
    match ν with
    | 0 => (differentiableAt_radial_ofReal hV).congr_of_eventuallyEq
        (hmem.mono fun y hy ↦ by dsimp only; rw [← Complex.ofReal_mul, hA0 y hy])
    | 1 => (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq
        (hmem.mono fun y hy ↦ by simp [hA1 y hy])
    | 2 => (differentiableAt_radial_ofReal (hAφ.const_mul e)).congr_of_eventuallyEq
        (hmem.mono fun y hy ↦ by dsimp only; rw [← Complex.ofReal_mul, hA2 y hy])
    | 3 => (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq
        (hmem.mono fun y hy ↦ by simp [hA3 y hy])
  have hfn : gaugeCovariantDeriv e A ν Ψ =
      fun y ↦ coordPartial ν Ψ y - (Complex.I * (e * A ν y : ℂ)) * Ψ y :=
    funext fun y ↦ gaugeCovariantDeriv_def e A ν Ψ y
  rw [hfn]
  exact (differentiableAt_coordPartial_of_contDiffAt hΨ ν).fun_sub
    ((heA.const_mul Complex.I).fun_mul hΨd)

private lemma gaugeCovariantDeriv_comm_radial {e : ℝ} {A : Fin 4 → (Fin 4 → ℝ) → ℝ}
    {V Aφ : ℝ → ℝ} {Ψ : (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ} (hx : x ∈ srOpen)
    (hV : DifferentiableAt ℝ V (x 1)) (hAφ : DifferentiableAt ℝ Aφ (x 1))
    (hA0 : ∀ y ∈ srChart, e * A 0 y = V (y 1)) (hA2 : ∀ y ∈ srChart, A 2 y = Aφ (y 1))
    (hΨ : ContDiffAt ℝ 2 Ψ x) :
    gaugeCovariantDeriv e A 0 (gaugeCovariantDeriv e A 2 Ψ) x =
      gaugeCovariantDeriv e A 2 (gaugeCovariantDeriv e A 0 Ψ) x := by
  have hmem : ∀ᶠ y in 𝓝 x, y ∈ srChart :=
    isOpen_srChart.mem_nhds (mem_srChart_iff.mpr (mem_srOpen_iff.mp hx))
  have hΨd : DifferentiableAt ℝ Ψ x := hΨ.differentiableAt (by norm_num)
  have heA0 : (fun y ↦ (e * A 0 y : ℂ)) =ᶠ[𝓝 x] fun y ↦ (V (y 1) : ℂ) :=
    hmem.mono fun y hy ↦ by dsimp only; rw [← Complex.ofReal_mul, hA0 y hy]
  have heA2 : (fun y ↦ (e * A 2 y : ℂ)) =ᶠ[𝓝 x] fun y ↦ ((e * Aφ (y 1) : ℝ) : ℂ) :=
    hmem.mono fun y hy ↦ by dsimp only; rw [← Complex.ofReal_mul, hA2 y hy]
  have hd0 := (differentiableAt_radial_ofReal hV).congr_of_eventuallyEq heA0
  have hd2 := (differentiableAt_radial_ofReal (hAφ.const_mul e)).congr_of_eventuallyEq heA2
  have hc02 : coordPartial 2 (fun y ↦ (e * A 0 y : ℂ)) x = 0 := by
    rw [coordPartial_congr_nhds heA0, coordPartial_radial_ofReal 2 hV]; simp
  have hc20 : coordPartial 0 (fun y ↦ (e * A 2 y : ℂ)) x = 0 := by
    rw [coordPartial_congr_nhds heA2, coordPartial_radial_ofReal 0 (hAφ.const_mul e)]; simp
  have hdD0 : gaugeCovariantDeriv e A 0 Ψ =
      fun y ↦ coordPartial 0 Ψ y - (Complex.I * (e * A 0 y : ℂ)) * Ψ y :=
    funext fun y ↦ gaugeCovariantDeriv_def e A 0 Ψ y
  have hdD2 : gaugeCovariantDeriv e A 2 Ψ =
      fun y ↦ coordPartial 2 Ψ y - (Complex.I * (e * A 2 y : ℂ)) * Ψ y :=
    funext fun y ↦ gaugeCovariantDeriv_def e A 2 Ψ y
  rw [hdD0, hdD2, gaugeCovariantDeriv_def, gaugeCovariantDeriv_def,
    coordPartial_sub 0 (differentiableAt_coordPartial_of_contDiffAt hΨ 2)
      ((hd2.const_mul Complex.I).fun_mul hΨd),
    coordPartial_sub 2 (differentiableAt_coordPartial_of_contDiffAt hΨ 0)
      ((hd0.const_mul Complex.I).fun_mul hΨd),
    coordPartial_mul 0 (hd2.const_mul Complex.I) hΨd,
    coordPartial_mul 2 (hd0.const_mul Complex.I) hΨd,
    coordPartial_const_mul 0 Complex.I hd2, coordPartial_const_mul 2 Complex.I hd0,
    hc20, hc02, coordPartial_comm hΨ 0 2]; ring

/-! ### 3. Erratum #3 Disproof (`Eq. (23)`) and Repaired Equivalence (`Eq. (24)`) -/

/-- Radial PDM shift for `f(r) = exp(4 β r)`: `\mathcal{F}_r(r) = β` (`Eq. \eqref{M(r)-Coulomb}`).
-/
theorem pdmShift_exp_four_mul (β r : ℝ) :
    pdmShift (fun t ↦ Real.exp (4 * β * t)) r = β := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (4 * β * t))
      (4 * β * Real.exp (4 * β * r)) r :=
    (((hasDerivAt_id r).const_mul (4 * β)).exp).congr_deriv (by dsimp; ring)
  rw [pdmShift_def, hd.deriv]
  field_simp [(Real.exp_pos (4 * β * r)).ne']

/-- **Erratum #3 Disproof (`Eq. \eqref{EM-KG eq1}` vs `Eq. \eqref{General-PDM-KG}`)**:
Applying the literal `Eq. \eqref{EM-KG eq1}` ordering (`sOut = 1`, `sIn = 1`) on the
Som–Raychaudhuri metric with `A = 0`, `f(r) = exp(4 r)`, `Ψ(t, r, φ, z) = r`, and
`x = srCoordPt 0 1 0 0` evaluates to `5`, whereas `srGeneralPDMKGOp` evaluates to `-1`. -/
theorem pdmKleinGordonOp_literal_ne_general (α Ω : ℝ) (hα : α ≠ 0) :
    pdmKleinGordonOp (srInvMetric α Ω) (fun y ↦ α * y 1) 0 0 (fun r ↦ Real.exp (4 * r)) 1 1
        (fun y ↦ (y 1 : ℂ)) (srCoordPt 0 1 0 0) ≠
      srGeneralPDMKGOp α Ω 0 0 (fun r ↦ Real.exp (4 * r)) (fun y ↦ (y 1 : ℂ))
        (srCoordPt 0 1 0 0) := by
  let f : ℝ → ℝ := fun r ↦ Real.exp (4 * r)
  let Ψ : (Fin 4 → ℝ) → ℂ := fun y ↦ (y 1 : ℂ)
  let x : Fin 4 → ℝ := srCoordPt 0 1 0 0
  let term : Fin 4 → (Fin 4 → ℝ) → ℂ := fun μ y ↦ ∑ ν : Fin 4,
    ((α * y 1 * srInvMetric α Ω y μ ν : ℝ) : ℂ) * pdmCovariantDeriv 0 0 f 1 ν Ψ y
  have hf_shift : ∀ r, pdmShift f r = 1 := fun r ↦ by simpa [f] using pdmShift_exp_four_mul 1 r
  have hΨ_part (ν : Fin 4) (y : Fin 4 → ℝ) :
      coordPartial ν Ψ y = if ν = 1 then 1 else 0 := by
    simpa [Ψ] using coordPartial_radial_ofReal ν (g := fun t : ℝ ↦ t) differentiableAt_id
  have hIn (ν : Fin 4) (y : Fin 4 → ℝ) :
      pdmCovariantDeriv 0 0 f 1 ν Ψ y = if ν = 1 then 1 + (y 1 : ℂ) else 0 := by
    rw [pdmCovariantDeriv_def]; fin_cases ν <;> simp [hΨ_part, hf_shift, Ψ]
  have hInner (μ : Fin 4) (y : Fin 4 → ℝ) :
      term μ y = if μ = 1 then (α : ℂ) * (y 1 : ℂ) * (1 + (y 1 : ℂ)) else 0 := by
    fin_cases μ <;> simp [term, srInvMetric_def, hIn, mul_assoc]
  have hOut1 : pdmCovariantDeriv 0 0 f 1 1 (term 1) x = 5 * (α : ℂ) := by
    have hfn : term 1 = fun y ↦ ((α * y 1 * (1 + y 1) : ℝ) : ℂ) := by
      ext y; rw [hInner 1 y]; simp [mul_assoc]
    have hg : HasDerivAt (fun t : ℝ ↦ α * t * (1 + t)) (α * (1 + 2 * x 1)) (x 1) :=
      (((hasDerivAt_id (x 1)).const_mul α).fun_mul
        ((hasDerivAt_id (x 1)).const_add 1)).congr_deriv (by dsimp; ring)
    rw [pdmCovariantDeriv_def, hfn, coordPartial_radial_ofReal 1 hg.differentiableAt, hg.deriv]
    simp [hf_shift, x]; ring
  have hOut_ne (μ : Fin 4) (hμ : μ ≠ 1) : pdmCovariantDeriv 0 0 f 1 μ (term μ) x = 0 := by
    have hfn : term μ = fun _ ↦ (0 : ℂ) := by
      ext y; rw [hInner μ y, ite_eq_right_iff.mpr fun h ↦ (hμ h).elim]
    rw [pdmCovariantDeriv_def, hfn, coordPartial_const]; simp
  have hLHS : pdmKleinGordonOp (srInvMetric α Ω) (fun y ↦ α * y 1) 0 0 f 1 1 Ψ x = 5 := by
    rw [pdmKleinGordonOp_def, Fin.sum_univ_four]
    change ((α * x 1 : ℝ) : ℂ)⁻¹ * (pdmCovariantDeriv 0 0 f 1 0 (term 0) x +
      pdmCovariantDeriv 0 0 f 1 1 (term 1) x + pdmCovariantDeriv 0 0 f 1 2 (term 2) x +
      pdmCovariantDeriv 0 0 f 1 3 (term 3) x) = 5
    rw [hOut_ne 0 (by decide), hOut1, hOut_ne 2 (by decide), hOut_ne 3 (by decide)]
    simp only [zero_add, add_zero, srCoordPt_one, mul_one, x]
    field_simp [Complex.ofReal_ne_zero.mpr hα]
  have hD (μ : Fin 4) (y : Fin 4 → ℝ) :
      gaugeCovariantDeriv 0 0 μ Ψ y = if μ = 1 then 1 else 0 := by
    rw [gaugeCovariantDeriv_def]; simp [hΨ_part]
  have h1 : gaugeCovariantDeriv 0 0 1 (fun y ↦ (y 1 : ℂ) *
      (gaugeCovariantDeriv 0 0 1 Ψ y - (pdmShift f (y 1) : ℂ) * Ψ y)) x = -1 := by
    have hfn : (fun y : Fin 4 → ℝ ↦ (y 1 : ℂ) * (gaugeCovariantDeriv 0 0 1 Ψ y -
        (pdmShift f (y 1) : ℂ) * Ψ y)) = fun y ↦ ((y 1 * (1 - y 1) : ℝ) : ℂ) := by
      ext y; simp [hD, hf_shift, Ψ]
    have hg : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 - 2 * x 1) (x 1) :=
      ((hasDerivAt_id (x 1)).fun_mul
        ((hasDerivAt_const (x 1) (1 : ℝ)).fun_sub (hasDerivAt_id (x 1)))).congr_deriv
        (by dsimp; ring)
    rw [gaugeCovariantDeriv_def, hfn, coordPartial_radial_ofReal 1 hg.differentiableAt, hg.deriv]
    simp [x]; norm_num
  have h03 (μ : Fin 4) (hμ : μ ≠ 1) :
      gaugeCovariantDeriv 0 0 μ (gaugeCovariantDeriv 0 0 μ Ψ) x = 0 := by
    have hfn : gaugeCovariantDeriv 0 0 μ Ψ = fun _ ↦ (0 : ℂ) := funext fun y ↦ by simp [hD, hμ]
    rw [gaugeCovariantDeriv_def, hfn, coordPartial_const]; simp
  have hrot : (fun y ↦ ((Ω * y 1 : ℝ) : ℂ) * gaugeCovariantDeriv 0 0 0 Ψ y -
      ((1 / (α * y 1) : ℝ) : ℂ) * gaugeCovariantDeriv 0 0 2 Ψ y) = fun _ ↦ (0 : ℂ) :=
    funext fun y ↦ by simp [hD]
  have hRHS : srGeneralPDMKGOp α Ω 0 0 f Ψ x = -1 := by
    rw [srGeneralPDMKGOp_def, h03 0 (by decide), h03 3 (by decide), hrot, h1,
      gaugeCovariantDeriv_def, gaugeCovariantDeriv_def, coordPartial_const, coordPartial_const]
    simp [hD, hf_shift, Ψ, x]
  rw [hLHS, hRHS]; norm_num

/-- Operator identity for the repaired Mustafa–Mazharimousavi ordering (`sOut = 1`, `sIn = -1`)
on the Som–Raychaudhuri spacetime: `pdmKleinGordonOp` equals `srGeneralPDMKGOp`
(`Eq. \eqref{General-PDM-KG}`). -/
theorem pdmKleinGordonOp_srMetric_repaired_eq
    {α Ω e : ℝ} (hα : α ≠ 0) {A : Fin 4 → (Fin 4 → ℝ) → ℝ} {V Aφ : ℝ → ℝ}
    {f : ℝ → ℝ} {Ψ : (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ} (hx : x ∈ srOpen)
    (hV : DifferentiableAt ℝ V (x 1)) (hAφ : DifferentiableAt ℝ Aφ (x 1))
    (hA0 : ∀ y ∈ srChart, e * A 0 y = V (y 1)) (hA1 : ∀ y ∈ srChart, A 1 y = 0)
    (hA2 : ∀ y ∈ srChart, A 2 y = Aφ (y 1)) (hA3 : ∀ y ∈ srChart, A 3 y = 0)
    (hf : ContDiffAt ℝ 2 f (x 1)) (hf_pos : 0 < f (x 1))
    (hΨ : ContDiffAt ℝ 2 Ψ x) :
    pdmKleinGordonOp (srInvMetric α Ω) (fun y ↦ α * y 1) e A f 1 (-1) Ψ x =
      srGeneralPDMKGOp α Ω e A f Ψ x := by
  have hr_ne : x 1 ≠ 0 := (mem_srOpen_iff.mp hx).ne'
  have hΨd : DifferentiableAt ℝ Ψ x := hΨ.differentiableAt (by norm_num)
  have hd_D (ν : Fin 4) :=
    differentiableAt_gaugeCovariantDeriv_radial hx hV hAφ hA0 hA1 hA2 hA3 hΨ ν
  have hd_rad : DifferentiableAt ℝ
      (fun y ↦ gaugeCovariantDeriv e A 1 Ψ y - (pdmShift f (y 1) : ℂ) * Ψ y) x :=
    (hd_D 1).fun_sub
      ((differentiableAt_radial_ofReal (differentiableAt_pdmShift hf hf_pos.ne')).fun_mul hΨd)
  have hd_c00 : DifferentiableAt ℝ (fun t : ℝ ↦ α * t * (Ω ^ 2 * t ^ 2 - 1)) (x 1) :=
    (differentiableAt_id.const_mul α).fun_mul
      (((differentiableAt_id.pow 2).const_mul (Ω ^ 2)).sub_const 1)
  have hd_Or : DifferentiableAt ℝ (fun t : ℝ ↦ Ω * t) (x 1) := differentiableAt_id.const_mul Ω
  have hd_invAr : DifferentiableAt ℝ (fun t : ℝ ↦ 1 / (α * t)) (x 1) :=
    (differentiableAt_const (1 : ℝ)).fun_div (differentiableAt_id.const_mul α)
      (mul_ne_zero hα hr_ne)
  have hd_c22 : DifferentiableAt ℝ (fun t : ℝ ↦ α * t * (1 / (α ^ 2 * t ^ 2))) (x 1) :=
    (differentiableAt_id.const_mul α).fun_mul ((differentiableAt_const (1 : ℝ)).fun_div
      ((differentiableAt_id.pow 2).const_mul (α ^ 2))
      (mul_ne_zero (pow_ne_zero 2 hα) (pow_ne_zero 2 hr_ne)))
  have hIn_eq (ν : Fin 4) (y : Fin 4 → ℝ) : pdmCovariantDeriv e A f (-1) ν Ψ y =
      if ν = 1 then gaugeCovariantDeriv e A 1 Ψ y - (pdmShift f (y 1) : ℂ) * Ψ y
      else gaugeCovariantDeriv e A ν Ψ y := by
    rw [pdmCovariantDeriv_eq_gaugeCovariantDeriv_add]
    fin_cases ν <;> simp [sub_eq_add_neg, neg_mul]
  let term : Fin 4 → (Fin 4 → ℝ) → ℂ := fun μ y ↦ ∑ ν : Fin 4,
    ((α * y 1 * srInvMetric α Ω y μ ν : ℝ) : ℂ) * pdmCovariantDeriv e A f (-1) ν Ψ y
  have hT0 : pdmCovariantDeriv e A f 1 0 (term 0) x = (α : ℂ) * (x 1 : ℂ) *
      (((Ω ^ 2 * (x 1) ^ 2 - 1 : ℝ) : ℂ) *
          gaugeCovariantDeriv e A 0 (gaugeCovariantDeriv e A 0 Ψ) x -
        ((Ω / α : ℝ) : ℂ) * gaugeCovariantDeriv e A 0 (gaugeCovariantDeriv e A 2 Ψ) x) := by
    have hfn : term 0 = fun y ↦ ((α * y 1 * (Ω ^ 2 * (y 1) ^ 2 - 1) : ℝ) : ℂ) *
        gaugeCovariantDeriv e A 0 Ψ y -
        ((Ω * y 1 : ℝ) : ℂ) * gaugeCovariantDeriv e A 2 Ψ y := by
      ext y; simp [term, Fin.sum_univ_four, srInvMetric_def, hIn_eq]
      field_simp [hα]; ring
    rw [pdmCovariantDeriv_eq_gaugeCovariantDeriv_add, pdmShiftVec_zero]
    simp_rw [hfn]; simp only [mul_zero, Complex.ofReal_zero, zero_mul, add_zero]
    rw [gaugeCovariantDeriv_sub e A 0 (differentiableAt_radial_mul hd_c00 (hd_D 0))
        (differentiableAt_radial_mul hd_Or (hd_D 2)),
      gaugeCovariantDeriv_radial_mul e A (by decide) hd_c00 (hd_D 0),
      gaugeCovariantDeriv_radial_mul e A (by decide) hd_Or (hd_D 2)]
    push_cast; field_simp [hα]
  have hT1 : pdmCovariantDeriv e A f 1 1 (term 1) x = (α : ℂ) * (gaugeCovariantDeriv e A 1
      (fun y ↦ (y 1 : ℂ) * (gaugeCovariantDeriv e A 1 Ψ y - (pdmShift f (y 1) : ℂ) * Ψ y)) x +
      (x 1 : ℂ) * (pdmShift f (x 1) : ℂ) *
        (gaugeCovariantDeriv e A 1 Ψ x - (pdmShift f (x 1) : ℂ) * Ψ x)) := by
    have hfn : term 1 = fun y ↦ (α : ℂ) * ((y 1 : ℂ) *
        (gaugeCovariantDeriv e A 1 Ψ y - (pdmShift f (y 1) : ℂ) * Ψ y)) := by
      ext y; simp [term, Fin.sum_univ_four, srInvMetric_def, hIn_eq]; ring
    rw [pdmCovariantDeriv_eq_gaugeCovariantDeriv_add, pdmShiftVec_one]; simp_rw [hfn]
    rw [gaugeCovariantDeriv_const_mul e A 1 (α : ℂ)
      (differentiableAt_radial_mul (g := fun t : ℝ ↦ t) differentiableAt_id hd_rad)]
    push_cast; ring
  have hT2 : pdmCovariantDeriv e A f 1 2 (term 2) x = (α : ℂ) * (x 1 : ℂ) *
      (-((Ω / α : ℝ) : ℂ) * gaugeCovariantDeriv e A 2 (gaugeCovariantDeriv e A 0 Ψ) x +
        ((1 / (α ^ 2 * (x 1) ^ 2) : ℝ) : ℂ) *
          gaugeCovariantDeriv e A 2 (gaugeCovariantDeriv e A 2 Ψ) x) := by
    have hfn : term 2 = fun y ↦ ((-(Ω * y 1) : ℝ) : ℂ) * gaugeCovariantDeriv e A 0 Ψ y +
        ((α * y 1 * (1 / (α ^ 2 * (y 1) ^ 2)) : ℝ) : ℂ) * gaugeCovariantDeriv e A 2 Ψ y := by
      ext y
      simp only [term, Fin.sum_univ_four, srInvMetric_def, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, mul_zero, Complex.ofReal_zero, zero_mul,
        add_zero, hIn_eq]
      simp only [Fin.reduceEq, ↓reduceIte, mul_neg]
      have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
      congr 1
      push_cast; field_simp [hαc]
    have hd_negOr : DifferentiableAt ℝ (fun t : ℝ ↦ -(Ω * t)) (x 1) := hd_Or.fun_neg
    rw [pdmCovariantDeriv_eq_gaugeCovariantDeriv_add, pdmShiftVec_two]
    simp_rw [hfn]; simp only [mul_zero, Complex.ofReal_zero, zero_mul, add_zero]
    rw [gaugeCovariantDeriv_add e A 2 (differentiableAt_radial_mul hd_negOr (hd_D 0))
        (differentiableAt_radial_mul hd_c22 (hd_D 2)),
      gaugeCovariantDeriv_radial_mul e A (by decide) hd_negOr (hd_D 0),
      gaugeCovariantDeriv_radial_mul e A (by decide) hd_c22 (hd_D 2)]
    push_cast; field_simp [hα, hr_ne]
  have hT3 : pdmCovariantDeriv e A f 1 3 (term 3) x =
      (α : ℂ) * (x 1 : ℂ) * gaugeCovariantDeriv e A 3 (gaugeCovariantDeriv e A 3 Ψ) x := by
    have hfn : term 3 = fun y ↦ ((α * y 1 : ℝ) : ℂ) * gaugeCovariantDeriv e A 3 Ψ y := by
      ext y; simp [term, Fin.sum_univ_four, srInvMetric_def, hIn_eq]
    rw [pdmCovariantDeriv_eq_gaugeCovariantDeriv_add, pdmShiftVec_three]
    simp_rw [hfn]; simp only [mul_zero, Complex.ofReal_zero, zero_mul, add_zero]
    rw [gaugeCovariantDeriv_radial_mul e A (by decide) (g := fun t : ℝ ↦ α * t)
      (differentiableAt_id.const_mul α) (hd_D 3)]
    push_cast; ring
  have hrot_expand :
      ((Ω * x 1 : ℝ) : ℂ) * gaugeCovariantDeriv e A 0
        (fun y ↦ ((Ω * y 1 : ℝ) : ℂ) * gaugeCovariantDeriv e A 0 Ψ y -
          ((1 / (α * y 1) : ℝ) : ℂ) * gaugeCovariantDeriv e A 2 Ψ y) x -
      ((1 / (α * x 1) : ℝ) : ℂ) * gaugeCovariantDeriv e A 2
        (fun y ↦ ((Ω * y 1 : ℝ) : ℂ) * gaugeCovariantDeriv e A 0 Ψ y -
          ((1 / (α * y 1) : ℝ) : ℂ) * gaugeCovariantDeriv e A 2 Ψ y) x =
      ((Ω ^ 2 * (x 1) ^ 2 : ℝ) : ℂ) * gaugeCovariantDeriv e A 0 (gaugeCovariantDeriv e A 0 Ψ) x -
        2 * ((Ω / α : ℝ) : ℂ) * gaugeCovariantDeriv e A 0 (gaugeCovariantDeriv e A 2 Ψ) x +
        ((1 / (α ^ 2 * (x 1) ^ 2) : ℝ) : ℂ) *
          gaugeCovariantDeriv e A 2 (gaugeCovariantDeriv e A 2 Ψ) x := by
    rw [gaugeCovariantDeriv_sub e A 0 (differentiableAt_radial_mul hd_Or (hd_D 0))
        (differentiableAt_radial_mul hd_invAr (hd_D 2)),
      gaugeCovariantDeriv_sub e A 2 (differentiableAt_radial_mul hd_Or (hd_D 0))
        (differentiableAt_radial_mul hd_invAr (hd_D 2)),
      gaugeCovariantDeriv_radial_mul e A (by decide) hd_Or (hd_D 0),
      gaugeCovariantDeriv_radial_mul e A (by decide) hd_invAr (hd_D 2),
      gaugeCovariantDeriv_radial_mul e A (by decide) hd_Or (hd_D 0),
      gaugeCovariantDeriv_radial_mul e A (by decide) hd_invAr (hd_D 2),
      gaugeCovariantDeriv_comm_radial hx hV hAφ hA0 hA2 hΨ]
    push_cast; field_simp [hα, hr_ne]; ring
  rw [pdmKleinGordonOp_def, srGeneralPDMKGOp_def, Fin.sum_univ_four]
  change ((α * x 1 : ℝ) : ℂ)⁻¹ * (pdmCovariantDeriv e A f 1 0 (term 0) x +
    pdmCovariantDeriv e A f 1 1 (term 1) x + pdmCovariantDeriv e A f 1 2 (term 2) x +
    pdmCovariantDeriv e A f 1 3 (term 3) x) = _
  rw [hT0, hT1, hT2, hT3, hrot_expand, gaugeCovariantDeriv_comm_radial hx hV hAφ hA0 hA2 hΨ]
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hrc : (x 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
  push_cast; field_simp [hαc, hrc]; ring

/-- **Erratum #3 Repair (`Eq. \eqref{EM-KG eq1}` vs `Eq. \eqref{General-PDM-KG}`)**:
With the symmetric Mustafa–Mazharimousavi ordering (`sOut = 1`, `sIn = -1`), the covariant PDM
Klein–Gordon equation on the Som–Raychaudhuri metric holds if and only if
`Eq. \eqref{General-PDM-KG}` holds. -/
theorem pdmKleinGordonOp_srMetric_repaired_eq_general
    {α Ω e m : ℝ} (hα : α ≠ 0) {A : Fin 4 → (Fin 4 → ℝ) → ℝ} {V Aφ S : ℝ → ℝ}
    {f : ℝ → ℝ} {Ψ : (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ} (hx : x ∈ srOpen)
    (hV : DifferentiableAt ℝ V (x 1)) (hAφ : DifferentiableAt ℝ Aφ (x 1))
    (hA0 : ∀ y ∈ srChart, e * A 0 y = V (y 1)) (hA1 : ∀ y ∈ srChart, A 1 y = 0)
    (hA2 : ∀ y ∈ srChart, A 2 y = Aφ (y 1)) (hA3 : ∀ y ∈ srChart, A 3 y = 0)
    (hf : ContDiffAt ℝ 2 f (x 1)) (hf_pos : 0 < f (x 1))
    (hΨ : ContDiffAt ℝ 2 Ψ x) :
    pdmKleinGordonOp (srInvMetric α Ω) (fun y ↦ α * y 1) e A f 1 (-1) Ψ x =
        (((m + S (x 1)) ^ 2 : ℝ) : ℂ) * Ψ x ↔
      srGeneralPDMKGOp α Ω e A f Ψ x - (((m + S (x 1)) ^ 2 : ℝ) : ℂ) * Ψ x = 0 := by
  rw [pdmKleinGordonOp_srMetric_repaired_eq hα hx hV hAφ hA0 hA1 hA2 hA3 hf hf_pos hΨ,
    sub_eq_zero]

/-! ### 4. Effective PDM Potential and Radial Reduction (Eqs. (26)–(27)) -/

/-- Effective position-dependent mass potential (`Eq. \eqref{M(r)}`):
`M(r) = -(3/16) (f'(r)/f(r))² + (1/4) (f''(r)/f(r)) + f'(r)/(4 r f(r))`. -/
def pdmEffPotential (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(3 / 16 : ℝ) * (deriv f r / f r) ^ 2 + (1 / 4 : ℝ) * (deriv (deriv f) r / f r) +
    deriv f r / (4 * r * f r)

theorem pdmEffPotential_def (f : ℝ → ℝ) (r : ℝ) :
    pdmEffPotential f r =
      -(3 / 16 : ℝ) * (deriv f r / f r) ^ 2 + (1 / 4 : ℝ) * (deriv (deriv f) r / f r) +
        deriv f r / (4 * r * f r) := by rfl

theorem pdmEffPotential_eq_shift {f : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hf : ContDiffAt ℝ 2 f r) (hf_ne : f r ≠ 0) :
    pdmEffPotential f r = pdmShift f r ^ 2 + deriv (pdmShift f) r + pdmShift f r / r := by
  rw [pdmEffPotential_def, pdmShift_def, (hasDerivAt_pdmShift hf hf_ne).deriv]
  field_simp [hf_ne, hr]; ring

/-- Radial derivative reduction identity (`Eqs. \eqref{General-PDM-KG}`–`\eqref{M(r)}`):
for `r > 0`, `f > 0` `C²` at `r`, and `R` `C²` at `r`, letting `ψ(t) = R(t)/√t` and
`u(t) = ψ'(t) - \mathcal{F}_r(t) ψ(t)`,
`(1/r) (r u)'(r) + \mathcal{F}_r(r) u(r) = (R''(r) + (1/(4 r²) - M(r)) R(r)) / √r`. -/
theorem pdm_radDeriv_identity {f R : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : ContDiffAt ℝ 2 f r) (hf_pos : 0 < f r) (hR : ContDiffAt ℝ 2 R r) :
    let ψ : ℝ → ℝ := fun t ↦ R t / Real.sqrt t
    let u : ℝ → ℝ := fun t ↦ deriv ψ t - pdmShift f t * ψ t
    (1 / r) * deriv (fun t ↦ t * u t) r + pdmShift f r * u r =
      (deriv (deriv R) r + (1 / (4 * r ^ 2) - pdmEffPotential f r) * R r) / Real.sqrt r := by
  intro ψ u
  have hs_ne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hs2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
  have hR_nhds : ∀ᶠ t in 𝓝 r, DifferentiableAt ℝ R t :=
    ((hR.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono
      fun _ ht ↦ ht.differentiableAt (by simp)
  have hψ_deriv_nhds : ∀ᶠ t in 𝓝 r,
      t * deriv ψ t = Real.sqrt t * deriv R t - R t / (2 * Real.sqrt t) := by
    filter_upwards [hR_nhds, Ioi_mem_nhds hr] with t htR htpos
    have hts_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr htpos).ne'
    have hts2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt htpos.le
    have hd_sqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := by
      simpa using (hasDerivAt_id t).sqrt htpos.ne'
    have hd_ψ := htR.hasDerivAt.fun_div hd_sqrt hts_ne
    rw [hd_ψ.deriv]; field_simp [htpos.ne', hts_ne]; rw [hts2]
  have hd_s : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt r)) r := by
    simpa using (hasDerivAt_id r).sqrt hr.ne'
  have hd_tψ' : HasDerivAt (fun t ↦ t * deriv ψ t)
      (Real.sqrt r * deriv (deriv R) r + R r / (4 * r * Real.sqrt r)) r := by
    refine ((hd_s.fun_mul (differentiableAt_deriv_of_contDiffAt hR).hasDerivAt).fun_sub
      ((hR.differentiableAt (by norm_num)).hasDerivAt.fun_div (hd_s.const_mul (2 : ℝ))
        (mul_ne_zero two_ne_zero hs_ne))).congr_of_eventuallyEq hψ_deriv_nhds |>.congr_deriv ?_
    field_simp [hr.ne', hs_ne]; rw [hs2]; ring
  have hd_ψr : HasDerivAt ψ (deriv R r / Real.sqrt r - R r / (2 * r * Real.sqrt r)) r := by
    refine ((hR.differentiableAt (by norm_num)).hasDerivAt.fun_div hd_s hs_ne).congr_deriv ?_
    field_simp [hr.ne', hs_ne]; rw [hs2]; ring
  have hd_prod : HasDerivAt (fun t ↦ t * (pdmShift f t * ψ t))
      (pdmShift f r * ψ r + r * (deriv (pdmShift f) r * ψ r + pdmShift f r * deriv ψ r)) r := by
    refine ((hasDerivAt_id r).fun_mul
      ((differentiableAt_pdmShift hf hf_pos.ne').hasDerivAt.fun_mul hd_ψr)).congr_deriv ?_
    dsimp only [id]; rw [hd_ψr.deriv]; ring
  have hd_tu : HasDerivAt (fun t ↦ t * u t)
      (Real.sqrt r * deriv (deriv R) r + R r / (4 * r * Real.sqrt r) -
        (pdmShift f r * ψ r +
          r * (deriv (pdmShift f) r * ψ r + pdmShift f r * deriv ψ r))) r := by
    have heq : (fun t ↦ t * u t) = fun t ↦ t * deriv ψ t - t * (pdmShift f t * ψ t) := by
      ext t; simp [u]; ring
    rw [heq]; exact hd_tψ'.sub hd_prod
  rw [hd_tu.deriv, pdmEffPotential_eq_shift hr.ne' hf hf_pos.ne']
  simp only [ψ, u]; field_simp [hr.ne', hs_ne]; rw [hs2]; ring

/-- Separated cylindrical Klein–Gordon ansatz
`\Psi(t, r, \varphi, z) = \exp(i (\ell \varphi + k_z z - E t)) R(r) / \sqrt{r}`
(`Eq. \eqref{Psi}`). -/
def pdmRadialAnsatz (ℓ kz E : ℝ) (R : ℝ → ℝ) (x : Fin 4 → ℝ) : ℂ :=
  Complex.exp (Complex.I * ((ℓ : ℂ) * (x 2 : ℂ) + (kz : ℂ) * (x 3 : ℂ) -
    (E : ℂ) * (x 0 : ℂ))) * ((R (x 1) / Real.sqrt (x 1) : ℝ) : ℂ)

theorem pdmRadialAnsatz_def (ℓ kz E : ℝ) (R : ℝ → ℝ) (x : Fin 4 → ℝ) :
    pdmRadialAnsatz ℓ kz E R x =
      Complex.exp (Complex.I * ((ℓ : ℂ) * (x 2 : ℂ) + (kz : ℂ) * (x 3 : ℂ) -
        (E : ℂ) * (x 0 : ℂ))) * ((R (x 1) / Real.sqrt (x 1) : ℝ) : ℂ) := by rfl

private def srPhase (ℓ kz E : ℝ) (x : Fin 4 → ℝ) : ℂ :=
  Complex.exp (Complex.I * ((ℓ : ℂ) * (x 2 : ℂ) + (kz : ℂ) * (x 3 : ℂ) - (E : ℂ) * (x 0 : ℂ)))

private def srPhaseLin (ℓ kz E : ℝ) : (Fin 4 → ℝ) →L[ℝ] ℂ :=
  Complex.I • ((ℓ : ℂ) • (Complex.ofRealCLM.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2)) +
    (kz : ℂ) • (Complex.ofRealCLM.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3)) -
    (E : ℂ) • (Complex.ofRealCLM.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0)))

private lemma srPhase_eq (ℓ kz E : ℝ) (x : Fin 4 → ℝ) :
    srPhase ℓ kz E x = Complex.exp (srPhaseLin ℓ kz E x) := by
  simp only [srPhase, srPhaseLin, smul_apply, sub_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply,
    smul_eq_mul]

private lemma contDiffAt_srPhase (ℓ kz E : ℝ) (n : ℕ∞ω) (x : Fin 4 → ℝ) :
    ContDiffAt ℝ n (srPhase ℓ kz E) x := by
  have hfn : srPhase ℓ kz E = Complex.exp ∘ srPhaseLin ℓ kz E := funext (srPhase_eq ℓ kz E)
  rw [hfn]
  exact ((Complex.contDiff_exp (𝕜 := ℝ)).of_le le_top).contDiffAt.comp x
    (srPhaseLin ℓ kz E).contDiff.contDiffAt

private lemma coordPartial_srPhase (ℓ kz E : ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    coordPartial μ (srPhase ℓ kz E) x =
      (if μ = 0 then -Complex.I * (E : ℂ)
       else if μ = 1 then 0
       else if μ = 2 then Complex.I * (ℓ : ℂ)
       else Complex.I * (kz : ℂ)) * srPhase ℓ kz E x := by
  have hfn : srPhase ℓ kz E = Complex.exp ∘ srPhaseLin ℓ kz E := funext (srPhase_eq ℓ kz E)
  have hfderiv : HasFDerivAt (srPhase ℓ kz E) (srPhase ℓ kz E x • srPhaseLin ℓ kz E) x := by
    rw [hfn]
    exact ((Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ).comp x
      (srPhaseLin ℓ kz E).hasFDerivAt |>.congr_fderiv (by ext v; simp [mul_comm])
  rw [coordPartial_of_hasFDerivAt hfderiv]
  simp only [smul_apply, smul_eq_mul, srPhaseLin, sub_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply]
  fin_cases μ <;> simp <;> ring

private lemma coordPartial_srPhase_mul_radial (ℓ kz E : ℝ) (μ : Fin 4) {g : ℝ → ℝ}
    {x : Fin 4 → ℝ} (hg : DifferentiableAt ℝ g (x 1)) :
    coordPartial μ (fun y ↦ srPhase ℓ kz E y * (g (y 1) : ℂ)) x =
      coordPartial μ (srPhase ℓ kz E) x * (g (x 1) : ℂ) +
        (if μ = 1 then srPhase ℓ kz E x * ((deriv g (x 1) : ℝ) : ℂ) else 0) := by
  rw [coordPartial_mul μ ((contDiffAt_srPhase ℓ kz E 2 x).differentiableAt (by norm_num))
      (differentiableAt_radial_ofReal hg),
    coordPartial_radial_ofReal μ hg]
  split_ifs <;> ring

/-- Separation of variables (`Eq. \eqref{PDM-KG1}`): on `srOpen` (`r = x 1 > 0`), for radial
potentials `e * A_t = V(r)`, `A_r = 0`, `A_φ = Aφ(r)`, `A_z = 0`, and `C²` `f > 0` and `R`,
the repaired PDM Klein–Gordon equation for `pdmRadialAnsatz ℓ kz E R` holds if and only if
`R(r)` solves the radial ODE (`Eq. \eqref{PDM-KG1}`). -/
theorem pdmKleinGordon_sep_iff_radialEq
    {α Ω e ℓ kz E m : ℝ} (hα : α ≠ 0) {A : Fin 4 → (Fin 4 → ℝ) → ℝ} {V Aφ S : ℝ → ℝ}
    {f R : ℝ → ℝ} {x : Fin 4 → ℝ} (hx : x ∈ srOpen)
    (hV : DifferentiableAt ℝ V (x 1)) (hAφ : DifferentiableAt ℝ Aφ (x 1))
    (hA0 : ∀ y ∈ srChart, e * A 0 y = V (y 1)) (hA1 : ∀ y ∈ srChart, A 1 y = 0)
    (hA2 : ∀ y ∈ srChart, A 2 y = Aφ (y 1)) (hA3 : ∀ y ∈ srChart, A 3 y = 0)
    (hf : ContDiffAt ℝ 2 f (x 1)) (hf_pos : 0 < f (x 1))
    (hR : ContDiffAt ℝ 2 R (x 1)) :
    pdmKleinGordonOp (srInvMetric α Ω) (fun y ↦ α * y 1) e A f 1 (-1)
        (pdmRadialAnsatz ℓ kz E R) x =
        (((m + S (x 1)) ^ 2 : ℝ) : ℂ) * pdmRadialAnsatz ℓ kz E R x ↔
      deriv (deriv R) (x 1) +
        (1 / (4 * (x 1) ^ 2) + (E + V (x 1)) ^ 2 -
          (Ω * (x 1) * (E + V (x 1)) + (ℓ - e * Aφ (x 1)) / (α * (x 1))) ^ 2 -
          pdmEffPotential f (x 1) - kz ^ 2 - (m + S (x 1)) ^ 2) * R (x 1) = 0 := by
  have hr : 0 < x 1 := mem_srOpen_iff.mp hx
  have hmem : ∀ᶠ y in 𝓝 x, y ∈ srChart := isOpen_srChart.mem_nhds (mem_srChart_iff.mpr hr)
  let ψ : ℝ → ℝ := fun t ↦ R t / Real.sqrt t
  let Φ : (Fin 4 → ℝ) → ℂ := pdmRadialAnsatz ℓ kz E R
  have hψ_cd : ContDiffAt ℝ 2 ψ (x 1) :=
    hR.div (contDiffAt_id.sqrt hr.ne') (Real.sqrt_pos.mpr hr).ne'
  have hψ_rad_cd : ContDiffAt ℝ 2 (fun y : Fin 4 → ℝ ↦ (ψ (y 1) : ℂ)) x :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp (x 1) hψ_cd).comp x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).contDiff.contDiffAt
  have hΨ_eq : Φ = fun y ↦ srPhase ℓ kz E y * (ψ (y 1) : ℂ) := rfl
  have hΨ_cd : ContDiffAt ℝ 2 Φ x := by
    rw [hΨ_eq]; exact (contDiffAt_srPhase ℓ kz E 2 x).mul hψ_rad_cd
  rw [pdmKleinGordonOp_srMetric_repaired_eq_general hα hx hV hAφ hA0 hA1 hA2 hA3 hf hf_pos hΨ_cd]
  have hψ_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ ψ (y 1) :=
    (continuous_apply 1).continuousAt.eventually
      (((hψ_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono
        fun _ ht ↦ ht.differentiableAt (by simp))
  have hD0_nhds : gaugeCovariantDeriv e A 0 Φ =ᶠ[𝓝 x]
      fun y ↦ (-Complex.I) * (((E + V (y 1) : ℝ) : ℂ) * Φ y) := by
    filter_upwards [hmem, hψ_nhds] with y hy hyψ
    rw [gaugeCovariantDeriv_def, hΨ_eq, coordPartial_srPhase_mul_radial ℓ kz E 0 hyψ,
      coordPartial_srPhase, ← Complex.ofReal_mul, hA0 y hy]; simp; ring
  have hD1_nhds : gaugeCovariantDeriv e A 1 Φ =ᶠ[𝓝 x]
      fun y ↦ srPhase ℓ kz E y * ((deriv ψ (y 1) : ℝ) : ℂ) := by
    filter_upwards [hmem, hψ_nhds] with y hy hyψ
    rw [gaugeCovariantDeriv_def, hΨ_eq, coordPartial_srPhase_mul_radial ℓ kz E 1 hyψ,
      coordPartial_srPhase]; simp [hA1 y hy]
  have hD2_nhds : gaugeCovariantDeriv e A 2 Φ =ᶠ[𝓝 x]
      fun y ↦ Complex.I * (((ℓ - e * Aφ (y 1) : ℝ) : ℂ) * Φ y) := by
    filter_upwards [hmem, hψ_nhds] with y hy hyψ
    rw [gaugeCovariantDeriv_def, hΨ_eq, coordPartial_srPhase_mul_radial ℓ kz E 2 hyψ,
      coordPartial_srPhase, ← Complex.ofReal_mul, hA2 y hy]; simp; ring
  have hD3_nhds : gaugeCovariantDeriv e A 3 Φ =ᶠ[𝓝 x]
      fun y ↦ (Complex.I * (kz : ℂ)) * Φ y := by
    filter_upwards [hmem, hψ_nhds] with y hy hyψ
    rw [gaugeCovariantDeriv_def, hΨ_eq, coordPartial_srPhase_mul_radial ℓ kz E 3 hyψ,
      coordPartial_srPhase]; simp [hA3 y hy]; ring
  have hΨ_d : DifferentiableAt ℝ Φ x := hΨ_cd.differentiableAt (by norm_num)
  have hD00 : gaugeCovariantDeriv e A 0 (gaugeCovariantDeriv e A 0 Φ) x =
      -(((E + V (x 1)) ^ 2 : ℝ) : ℂ) * Φ x := by
    rw [gaugeCovariantDeriv_congr_nhds e A 0 hD0_nhds,
      gaugeCovariantDeriv_const_mul e A 0 (-Complex.I)
        (differentiableAt_radial_mul (hV.const_add E) hΨ_d),
      gaugeCovariantDeriv_radial_mul e A (by decide) (hV.const_add E) hΨ_d, hD0_nhds.eq_of_nhds]
    calc _ = Complex.I ^ 2 * (((E + V (x 1) : ℝ) : ℂ) ^ 2 * Φ x) := by ring
      _ = -(((E + V (x 1)) ^ 2 : ℝ) : ℂ) * Φ x := by rw [Complex.I_sq]; push_cast; ring
  let gRot : ℝ → ℝ := fun t ↦ Ω * t * (E + V t) + (ℓ - e * Aφ t) / (α * t)
  have hgRot : DifferentiableAt ℝ gRot (x 1) :=
    ((differentiableAt_id.const_mul Ω).fun_mul (hV.const_add E)).fun_add
      (((differentiableAt_const ℓ).fun_sub (hAφ.const_mul e)).fun_div
        (differentiableAt_id.const_mul α) (mul_ne_zero hα hr.ne'))
  have hRot_nhds : (fun y ↦ ((Ω * y 1 : ℝ) : ℂ) * gaugeCovariantDeriv e A 0 Φ y -
        ((1 / (α * y 1) : ℝ) : ℂ) * gaugeCovariantDeriv e A 2 Φ y) =ᶠ[𝓝 x]
      fun y ↦ (-Complex.I) * ((gRot (y 1) : ℂ) * Φ y) := by
    filter_upwards [hD0_nhds, hD2_nhds] with y hy0 hy2
    rw [hy0, hy2]; dsimp [gRot]; push_cast; ring
  have hRot_apply (μ : Fin 4) (hμ : μ ≠ 1) :
      gaugeCovariantDeriv e A μ (fun y ↦ ((Ω * y 1 : ℝ) : ℂ) * gaugeCovariantDeriv e A 0 Φ y -
        ((1 / (α * y 1) : ℝ) : ℂ) * gaugeCovariantDeriv e A 2 Φ y) x =
      (-Complex.I) * ((gRot (x 1) : ℂ) * gaugeCovariantDeriv e A μ Φ x) := by
    rw [gaugeCovariantDeriv_congr_nhds e A μ hRot_nhds,
      gaugeCovariantDeriv_const_mul e A μ (-Complex.I) (differentiableAt_radial_mul hgRot hΨ_d),
      gaugeCovariantDeriv_radial_mul e A hμ hgRot hΨ_d]
  have hRot02 :
      ((Ω * x 1 : ℝ) : ℂ) * gaugeCovariantDeriv e A 0 (fun y ↦ ((Ω * y 1 : ℝ) : ℂ) *
          gaugeCovariantDeriv e A 0 Φ y -
        ((1 / (α * y 1) : ℝ) : ℂ) * gaugeCovariantDeriv e A 2 Φ y) x -
      ((1 / (α * x 1) : ℝ) : ℂ) * gaugeCovariantDeriv e A 2 (fun y ↦ ((Ω * y 1 : ℝ) : ℂ) *
          gaugeCovariantDeriv e A 0 Φ y -
        ((1 / (α * y 1) : ℝ) : ℂ) * gaugeCovariantDeriv e A 2 Φ y) x =
      -((gRot (x 1) ^ 2 : ℝ) : ℂ) * Φ x := by
    rw [hRot_apply 0 (by decide), hRot_apply 2 (by decide),
      hD0_nhds.eq_of_nhds, hD2_nhds.eq_of_nhds]
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
    have hrc : (x 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    calc _ = Complex.I ^ 2 * ((gRot (x 1) : ℂ) ^ 2 * Φ x) := by
          dsimp [gRot]; push_cast; field_simp [hαc, hrc]; ring
      _ = -((gRot (x 1) ^ 2 : ℝ) : ℂ) * Φ x := by rw [Complex.I_sq]; push_cast; ring
  have hD33 : gaugeCovariantDeriv e A 3 (gaugeCovariantDeriv e A 3 Φ) x =
      -((kz ^ 2 : ℝ) : ℂ) * Φ x := by
    rw [gaugeCovariantDeriv_congr_nhds e A 3 hD3_nhds,
      gaugeCovariantDeriv_const_mul e A 3 (Complex.I * (kz : ℂ)) hΨ_d, hD3_nhds.eq_of_nhds]
    calc _ = Complex.I ^ 2 * ((kz : ℂ) ^ 2 * Φ x) := by ring
      _ = -((kz ^ 2 : ℝ) : ℂ) * Φ x := by rw [Complex.I_sq]; push_cast; ring
  let u : ℝ → ℝ := fun t ↦ deriv ψ t - pdmShift f t * ψ t
  let radIn : (Fin 4 → ℝ) → ℂ := fun y ↦
    gaugeCovariantDeriv e A 1 Φ y - (pdmShift f (y 1) : ℂ) * Φ y
  have htu_d : DifferentiableAt ℝ (fun t ↦ t * u t) (x 1) :=
    differentiableAt_id.fun_mul ((differentiableAt_deriv_of_contDiffAt hψ_cd).fun_sub
      ((differentiableAt_pdmShift hf hf_pos.ne').fun_mul (hψ_cd.differentiableAt (by norm_num))))
  have hrad_nhds : (fun y ↦ (y 1 : ℂ) * radIn y) =ᶠ[𝓝 x]
      fun y ↦ srPhase ℓ kz E y * ((y 1 * u (y 1) : ℝ) : ℂ) := by
    filter_upwards [hD1_nhds] with y hy1
    dsimp only [radIn]; rw [hy1, hΨ_eq]; simp [u]; ring
  have hrad_comb :
      ((1 / x 1 : ℝ) : ℂ) * gaugeCovariantDeriv e A 1 (fun y ↦ (y 1 : ℂ) * radIn y) x +
      (pdmShift f (x 1) : ℂ) * radIn x = srPhase ℓ kz E x * (((deriv (deriv R) (x 1) +
        (1 / (4 * (x 1) ^ 2) - pdmEffPotential f (x 1)) * R (x 1)) /
          Real.sqrt (x 1) : ℝ) : ℂ) := by
    have hD1_rad : gaugeCovariantDeriv e A 1 (fun y ↦ (y 1 : ℂ) * radIn y) x =
        srPhase ℓ kz E x * ((deriv (fun t ↦ t * u t) (x 1) : ℝ) : ℂ) := by
      rw [gaugeCovariantDeriv_congr_nhds e A 1 hrad_nhds, gaugeCovariantDeriv_def,
        coordPartial_srPhase_mul_radial ℓ kz E 1 htu_d, coordPartial_srPhase]
      simp [hA1 x (mem_srChart_iff.mpr hr)]
    have hrad_x : radIn x = srPhase ℓ kz E x * (u (x 1) : ℂ) := by
      dsimp only [radIn]; rw [hD1_nhds.eq_of_nhds, hΨ_eq]; simp [u]; ring
    have hid := pdm_radDeriv_identity hr hf hf_pos hR
    dsimp only at hid
    rw [hD1_rad, hrad_x, show ((1 / x 1 : ℝ) : ℂ) * (srPhase ℓ kz E x *
        ((deriv (fun t ↦ t * u t) (x 1) : ℝ) : ℂ)) +
        (pdmShift f (x 1) : ℂ) * (srPhase ℓ kz E x * (u (x 1) : ℂ)) =
        srPhase ℓ kz E x * (((1 / x 1 * deriv (fun t ↦ t * u t) (x 1) +
          pdmShift f (x 1) * u (x 1) : ℝ) : ℂ)) by push_cast; ring, ← hid]
  have hs_ne : (Real.sqrt (x 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne'
  have hsum : srGeneralPDMKGOp α Ω e A f Φ x - (((m + S (x 1)) ^ 2 : ℝ) : ℂ) * Φ x =
      (srPhase ℓ kz E x / (Real.sqrt (x 1) : ℂ)) *
        ((deriv (deriv R) (x 1) + (1 / (4 * (x 1) ^ 2) + (E + V (x 1)) ^ 2 -
          (Ω * (x 1) * (E + V (x 1)) + (ℓ - e * Aφ (x 1)) / (α * (x 1))) ^ 2 -
          pdmEffPotential f (x 1) - kz ^ 2 - (m + S (x 1)) ^ 2) * R (x 1) : ℝ) : ℂ) := by
    rw [srGeneralPDMKGOp_def]
    change (-gaugeCovariantDeriv e A 0 (gaugeCovariantDeriv e A 0 Φ) x) +
      ((1 / x 1 : ℝ) : ℂ) * gaugeCovariantDeriv e A 1 (fun y ↦ (y 1 : ℂ) * radIn y) x + _ +
      gaugeCovariantDeriv e A 3 (gaugeCovariantDeriv e A 3 Φ) x +
      (pdmShift f (x 1) : ℂ) * radIn x - (((m + S (x 1)) ^ 2 : ℝ) : ℂ) * Φ x = _
    rw [hD00, hRot02, hD33]
    calc _ = (((1 / x 1 : ℝ) : ℂ) * gaugeCovariantDeriv e A 1 (fun y ↦ (y 1 : ℂ) * radIn y) x +
            (pdmShift f (x 1) : ℂ) * radIn x) +
            (((E + V (x 1)) ^ 2 - gRot (x 1) ^ 2 - kz ^ 2 - (m + S (x 1)) ^ 2 : ℝ) : ℂ) *
              Φ x := by push_cast; ring
      _ = _ := by
          rw [hrad_comb, hΨ_eq]
          dsimp [ψ, gRot]; push_cast; field_simp [hs_ne]; ring
  have hfac_ne : srPhase ℓ kz E x / (Real.sqrt (x 1) : ℂ) ≠ 0 :=
    div_ne_zero (Complex.exp_ne_zero _) hs_ne
  rw [hsum, mul_eq_zero, or_iff_right hfac_ne, Complex.ofReal_eq_zero]

/-! ### 5. PDM Potential Instantiations (§4.1 and §4.4) -/

/-- Effective PDM potential for `f(r) = exp(4 β r)`: `M(r) = β² + β / r`
(`Eq. \eqref{M(r)-Coulomb}`). -/
theorem pdmEffPotential_exp_four_mul (β : ℝ) {r : ℝ} (hr : 0 < r) :
    pdmEffPotential (fun t ↦ Real.exp (4 * β * t)) r = β ^ 2 + β / r := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (4 * β * t)
  have hf_cd : ContDiff ℝ ∞ f :=
    Real.contDiff_exp.comp ((contDiff_const (c := 4 * β)).mul contDiff_id)
  have hshift : pdmShift f = fun _ ↦ β := funext (pdmShift_exp_four_mul β)
  rw [pdmEffPotential_eq_shift hr.ne' (hf_cd.contDiffAt.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞))
    (Real.exp_pos _).ne', hshift]
  simp

/-- Radial PDM shift for `f(r) = exp(2 ξ E r²)`: `\mathcal{F}_r(r) = ξ E r`
(`Eqs. \eqref{PDM KG-oscillator}`–`\eqref{Oscillator PDM}`). -/
theorem pdmShift_exp_two_mul_sq (ξ E r : ℝ) :
    pdmShift (fun t ↦ Real.exp (2 * ξ * E * t ^ 2)) r = ξ * E * r := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * ξ * E * t ^ 2))
      (4 * ξ * E * r * Real.exp (2 * ξ * E * r ^ 2)) r :=
    (((hasDerivAt_pow 2 r).const_mul (2 * ξ * E)).exp).congr_deriv (by dsimp; ring)
  rw [pdmShift_def, hd.deriv]
  field_simp [(Real.exp_pos (2 * ξ * E * r ^ 2)).ne']

/-- Effective PDM potential for `f(r) = exp(2 ξ E r²)`: `M(r) = E² ξ² r² + 2 E ξ`
(`Eq. \eqref{Oscillator PDM}`). -/
theorem pdmEffPotential_exp_two_mul_sq (ξ E : ℝ) {r : ℝ} (hr : 0 < r) :
    pdmEffPotential (fun t ↦ Real.exp (2 * ξ * E * t ^ 2)) r =
      E ^ 2 * ξ ^ 2 * r ^ 2 + 2 * E * ξ := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (2 * ξ * E * t ^ 2)
  have hf_cd : ContDiff ℝ ∞ f :=
    Real.contDiff_exp.comp ((contDiff_const (c := 2 * ξ * E)).mul (contDiff_id.pow 2))
  have hshift : pdmShift f = fun t ↦ ξ * E * t := funext (pdmShift_exp_two_mul_sq ξ E)
  have hd_shift : HasDerivAt (fun t : ℝ ↦ ξ * E * t) (ξ * E) r := by
    simpa using (hasDerivAt_id r).const_mul (ξ * E)
  rw [pdmEffPotential_eq_shift hr.ne' (hf_cd.contDiffAt.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞))
    (Real.exp_pos _).ne', hshift, hd_shift.deriv]
  field_simp [hr.ne']; ring

end Papers.arxiv_2204_13298

end
