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

public import PaperLib.Analysis.ODE.LaguerreSturmLiouville
public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Papers.arxiv_2204_13298.Spacetime

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Klein–Gordon Oscillators in Som–Raychaudhuri and Pseudo-Gödel Spacetimes

Formalizes Sections 2 and 3 (the Klein–Gordon oscillator on the Gödel-type Som–Raychaudhuri
cosmic string spacetime, exact Laguerre–Sturm radial eigenfunctions, energy quantization and the
negative-frequency normalizability repair, and pseudo-Gödel SR-type invariance and isospectrality)
of O. Mustafa, *PDM Klein-Gordon particles in Gödel-type Som-Raychaudhuri cosmic string spacetime
background*, `arXiv:2204.13298v1` (`main.tex`, lines 221–395),
under standard Lean axioms:

1. Separation ansatz `srSepAnsatz`, radial ansatz `srRadialAnsatz`, spectral parameter
   `srOscLambda`, reduction of `kleinGordonOp (srInvMetric α Ω)` to Eq. (5)
   (`kleinGordonOp_srMetric_srSepAnsatz`), and equivalence with `Eq. \eqref{KG-SR radial eq}`
   (`kleinGordonOp_srMetric_eq_m2_iff_radialODE`).
2. Exact half-line Laguerre–Sturm eigenfunctions `srOscRadialEigenfun` from canonical
   `ODE.laguerreSturmFunction`, solving `Eqs. \eqref{2D lambda}`–`\eqref{2D R(r)}`, unit
   `L²((0, ∞))` normalization and boundary decay for `ω > 0`, and non-normalizability for `ω < 0`.
3. Literal Eq. `\eqref{KG-SR energy}` (`srOscEnergyLiteral`), naive `ω = Ω * E` quantization
   identity, counterexample showing `s = -1` gives `ω < 0` and a non-`L²` mode, and sharp repair
   `srOscEnergySharp` (`ω = |Ω * E| > 0`) with unit-norm solvability, charge-conjugation symmetry
   `ℓ ↦ -ℓ`, and zero-vorticity rest-mass limit `±|m|`.
4. Pseudo-Gödel SR-type reduction (`kleinGordonOp_pseudoSrMetric_srSepAnsatz`) and exact
   invariance and isospectrality under `r̃ = √(Q(r)) * r` (`pseudoSr_isospectrality_radODE`,
   `pseudoSr_isospectrality_eigenfun`).

## Main declarations

* `srSepAnsatz`, `srRadialAnsatz`, `srOscLambda`, `kleinGordonOp_srMetric_srSepAnsatz`,
  `kleinGordonOp_srMetric_eq_m2_iff_radialODE`.
* `srOscRadialEigenfun`, `srOscRadialEigenfun_norm_sq_eq_one`,
  `exists_pos_srOscRadialEigenfun_ne_zero`, `srOscRadialEigenfun_solves_radialODE`,
  `kleinGordonOp_srMetric_srOscRadialEigenfun`, `not_integrableOn_exp_pos_r_sq_Ioi`.
* `srOscEnergyLiteral`, `srOscEnergySharp`, `srOscEnergyLiteral_solves_quantization`,
  `srOscEnergyLiteral_neg_nonnormalizable_counterexample`, `srOscEnergySharp_quantization`,
  `srOscEnergySharp_charge_conjugation_symm`, `srOscEnergySharp_zero_vorticity_rest_limit`.
* `pseudoSrRadialAnsatz`, `kleinGordonOp_pseudoSrMetric_srSepAnsatz`,
  `pseudoSr_isospectrality_radODE`, `pseudoSr_isospectrality_eigenfun`.

## Source correspondence (`main.tex`)

* Eqs. `\eqref{KG-ST eq}`–`\eqref{KG-SR parameters}` (lines 227–255): `srSepAnsatz`,
  `srRadialAnsatz`, `srOscLambda`, `kleinGordonOp_srMetric_srSepAnsatz`,
  `kleinGordonOp_srMetric_eq_m2_iff_radialODE`.
* Eqs. `\eqref{2D lambda}`–`\eqref{2D R(r)}` (lines 266–275): `srOscRadialEigenfun`,
  `srOscRadialEigenfun_solves_radialODE`, `srOscRadialEigenfun_norm_sq_eq_one`,
  `not_integrableOn_exp_pos_r_sq_Ioi`.
* Eq. `\eqref{KG-SR energy}` (lines 279–291): `srOscEnergyLiteral`, `srOscEnergySharp`,
  `srOscEnergyLiteral_neg_nonnormalizable_counterexample`, `srOscEnergySharp_quantization`,
  `srOscEnergySharp_charge_conjugation_symm`, `srOscEnergySharp_zero_vorticity_rest_limit`.
* Eqs. `\eqref{Psi1}`–`\eqref{KG-SR radial eq1}` (lines 359–395): `pseudoSrRadialAnsatz`,
  `kleinGordonOp_pseudoSrMetric_srSepAnsatz`, `pseudoSr_isospectrality_radODE`,
  `pseudoSr_isospectrality_eigenfun`.

## Formalization notes

* Eq. `\eqref{KG-SR energy}` (lines 279–282) substitutes `\tilde\omega = +\Omega E` into
  Eq. `\eqref{2D lambda}` for both `±` branches; for `Ω > 0` the `−` branch produces `E < 0` with
  `\tilde\omega = \Omega E < 0`, yielding an unbounded non-`L²` radial mode and breaking
  charge-conjugation symmetry `ℓ ↦ -ℓ`. Using `\tilde\omega = |\Omega E| > 0` gives
  `srOscEnergySharp` (`srOscEnergyLiteral_neg_nonnormalizable_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2204_13298

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Separation Ansatz and Effective Spectral Parameter -/

/-- Separated Klein–Gordon ansatz `exp(i (ℓ φ + k_z z - E t)) * ψ(r)` on `(t, r, φ, z)`. -/
def srSepAnsatz (E kz ℓ : ℝ) (ψ : ℝ → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  Complex.exp (Complex.I * (ℓ * x 2 + kz * x 3 - E * x 0)) * ψ (x 1)

theorem srSepAnsatz_def (E kz ℓ : ℝ) (ψ : ℝ → ℂ) (x : Fin 4 → ℝ) :
    srSepAnsatz E kz ℓ ψ x =
      Complex.exp (Complex.I * (ℓ * x 2 + kz * x 3 - E * x 0)) * ψ (x 1) := by rfl

/-- Reduced radial Klein–Gordon ansatz `exp(i (ℓ φ + k_z z - E t)) * (R(r) / √r)`. -/
def srRadialAnsatz (E kz ℓ : ℝ) (R : ℝ → ℝ) (x : Fin 4 → ℝ) : ℂ :=
  srSepAnsatz E kz ℓ (fun r ↦ (R r / Real.sqrt r : ℂ)) x

theorem srRadialAnsatz_eq (E kz ℓ : ℝ) (R : ℝ → ℝ) :
    srRadialAnsatz E kz ℓ R = srSepAnsatz E kz ℓ (fun r ↦ (R r / Real.sqrt r : ℂ)) := by rfl

theorem srRadialAnsatz_def (E kz ℓ : ℝ) (R : ℝ → ℝ) (x : Fin 4 → ℝ) :
    srRadialAnsatz E kz ℓ R x =
      srSepAnsatz E kz ℓ (fun r ↦ (R r / Real.sqrt r : ℂ)) x := by rfl

theorem srRadialAnsatz_apply (E kz ℓ : ℝ) (R : ℝ → ℝ) (x : Fin 4 → ℝ) :
    srRadialAnsatz E kz ℓ R x =
      Complex.exp (Complex.I * (ℓ * x 2 + kz * x 3 - E * x 0)) *
        (R (x 1) / Real.sqrt (x 1) : ℂ) := by rfl

/-- Effective radial eigenvalue parameter `λ = E² - 2 (ℓ / α) Ω E - k_z² - m²`. -/
def srOscLambda (E kz m ℓ α Ω : ℝ) : ℝ :=
  E ^ 2 - 2 * (ℓ / α) * Ω * E - kz ^ 2 - m ^ 2

theorem srOscLambda_def (E kz m ℓ α Ω : ℝ) :
    srOscLambda E kz m ℓ α Ω = E ^ 2 - 2 * (ℓ / α) * Ω * E - kz ^ 2 - m ^ 2 := by rfl

/-! ### 2. Private Calculus Helpers for Coordinate Partials and `R(r) / √r` -/

private def srPhase (E kz ℓ : ℝ) (x : Fin 4 → ℝ) : ℂ :=
  Complex.exp (Complex.I * (ℓ * x 2 + kz * x 3 - E * x 0))

private lemma srPhase_ne_zero (E kz ℓ : ℝ) (x : Fin 4 → ℝ) : srPhase E kz ℓ x ≠ 0 :=
  Complex.exp_ne_zero _

private def srPhaseLin (E kz ℓ : ℝ) : (Fin 4 → ℝ) →L[ℝ] ℂ :=
  Complex.I • (Complex.ofRealCLM.comp
    (ℓ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2 +
      kz • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3 -
      E • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0))

private lemma srPhase_eq_exp (E kz ℓ : ℝ) (y : Fin 4 → ℝ) :
    srPhase E kz ℓ y = Complex.exp (srPhaseLin E kz ℓ y) := by
  simp only [srPhase, srPhaseLin, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
    add_apply, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  congr 1; push_cast; ring

private lemma differentiableAt_srPhase (E kz ℓ : ℝ) (x : Fin 4 → ℝ) :
    DifferentiableAt ℝ (srPhase E kz ℓ) x := by
  rw [show srPhase E kz ℓ = fun y ↦ Complex.exp (srPhaseLin E kz ℓ y) from
    funext (srPhase_eq_exp E kz ℓ)]
  exact ((Complex.hasDerivAt_exp (srPhaseLin E kz ℓ x)).differentiableAt.restrictScalars ℝ).comp
    x (srPhaseLin E kz ℓ).differentiableAt

private lemma coordPartial_srPhase (E kz ℓ : ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    coordPartial μ (srPhase E kz ℓ) x =
      (match μ with
        | 0 => -Complex.I * (E : ℂ)
        | 1 => 0
        | 2 => Complex.I * (ℓ : ℂ)
        | 3 => Complex.I * (kz : ℂ)) * srPhase E kz ℓ x := by
  have hexp : HasFDerivAt (fun y ↦ Complex.exp (srPhaseLin E kz ℓ y))
      (((ContinuousLinearMap.toSpanSingleton ℂ
        (Complex.exp (srPhaseLin E kz ℓ x))).restrictScalars ℝ).comp (srPhaseLin E kz ℓ)) x :=
    ((Complex.hasDerivAt_exp (srPhaseLin E kz ℓ x)).hasFDerivAt.restrictScalars ℝ).comp x
      (srPhaseLin E kz ℓ).hasFDerivAt
  nth_rw 1 [show srPhase E kz ℓ = fun y ↦ Complex.exp (srPhaseLin E kz ℓ y) from
    funext (srPhase_eq_exp E kz ℓ)]
  rw [coordPartial_of_hasFDerivAt hexp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    ← srPhase_eq_exp]
  fin_cases μ <;> simp [srPhaseLin, smul_apply, sub_apply, add_apply]

private lemma coordPartial_srPhase_mul (E kz ℓ : ℝ) (μ : Fin 4) {G : ℝ → ℂ} {x : Fin 4 → ℝ}
    (hG : DifferentiableAt ℝ G (x 1)) :
    coordPartial μ (fun y ↦ srPhase E kz ℓ y * G (y 1)) x =
      match μ with
        | 0 => (-Complex.I * (E : ℂ)) * srPhase E kz ℓ x * G (x 1)
        | 1 => srPhase E kz ℓ x * deriv G (x 1)
        | 2 => (Complex.I * (ℓ : ℂ)) * srPhase E kz ℓ x * G (x 1)
        | 3 => (Complex.I * (kz : ℂ)) * srPhase E kz ℓ x * G (x 1) := by
  have hGy : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ G (y 1)) x :=
    hG.comp x (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).differentiableAt
  rw [coordPartial_mul μ (differentiableAt_srPhase E kz ℓ x) hGy,
    coordPartial_srPhase E kz ℓ μ x, coordPartial_comp_coord hG]
  fin_cases μ <;> simp

private lemma kleinGordonOp_congr_nhds {gInv₁ gInv₂ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    {s₁ s₂ : (Fin 4 → ℝ) → ℝ} {Ψ : (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ}
    (hg : gInv₁ =ᶠ[𝓝 x] gInv₂) (hs : s₁ =ᶠ[𝓝 x] s₂) :
    kleinGordonOp gInv₁ s₁ Ψ x = kleinGordonOp gInv₂ s₂ Ψ x := by
  rw [kleinGordonOp_def, kleinGordonOp_def, hs.eq_of_nhds]
  congr 1; refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [coordPartial_def, coordPartial_def]
  have hev : (fun y ↦ ∑ ν : Fin 4, ((s₁ y * gInv₁ y μ ν : ℝ) : ℂ) * coordPartial ν Ψ y) =ᶠ[𝓝 x]
      fun y ↦ ∑ ν : Fin 4, ((s₂ y * gInv₂ y μ ν : ℝ) : ℂ) * coordPartial ν Ψ y := by
    filter_upwards [hg, hs] with y hy_g hy_s; simp [hy_g, hy_s]
  rw [hev.fderiv_eq]

private lemma contDiffAt_eventually_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {r₀ : ℝ} (hf : ContDiffAt ℝ 2 f r₀) :
    (∀ᶠ r in 𝓝 r₀, DifferentiableAt ℝ f r) ∧ DifferentiableAt ℝ (deriv f) r₀ := by
  have hd : ∀ᶠ r in 𝓝 r₀, DifferentiableAt ℝ f r :=
    (hf.eventually (by simp)).mono fun _ hx ↦ hx.differentiableAt (by simp)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) r₀ :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  exact ⟨hd, (ContinuousLinearMap.apply ℝ F (1 : ℝ)).differentiableAt.comp r₀ hdf⟩

private lemma radialDivSqrt_derivs {R : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hR : ContDiffAt ℝ 2 R r) :
    deriv (fun t : ℝ ↦ ((R t / Real.sqrt t : ℝ) : ℂ)) r =
      (((deriv R r - R r / (2 * r)) / Real.sqrt r : ℝ) : ℂ) ∧
    deriv (deriv (fun t : ℝ ↦ ((R t / Real.sqrt t : ℝ) : ℂ))) r +
        (1 / (r : ℂ)) * deriv (fun t : ℝ ↦ ((R t / Real.sqrt t : ℝ) : ℂ)) r =
      (((deriv (deriv R) r + (1 / 4 : ℝ) * R r / r ^ 2) / Real.sqrt r : ℝ) : ℂ) := by
  obtain ⟨hR_ev, hR'_diff⟩ := contDiffAt_eventually_deriv hR
  have hsne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hd_step : ∀ {t : ℝ}, 0 < t → DifferentiableAt ℝ R t →
      HasDerivAt (fun u : ℝ ↦ ((R u / Real.sqrt u : ℝ) : ℂ))
        ((((deriv R t - R t / (2 * t)) / Real.sqrt t : ℝ) : ℂ)) t := by
    intro t ht hRt
    have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    refine (hRt.hasDerivAt.div (Real.hasDerivAt_sqrt ht.ne') hst).ofReal_comp.congr_deriv ?_
    congr 1; field_simp [hst, ht.ne']; rw [Real.sq_sqrt ht.le]; ring
  have hd1 := hd_step hr hR_ev.self_of_nhds
  have hev_deriv : deriv (fun u : ℝ ↦ ((R u / Real.sqrt u : ℝ) : ℂ)) =ᶠ[𝓝 r]
      fun t : ℝ ↦ (((deriv R t - R t / (2 * t)) / Real.sqrt t : ℝ) : ℂ) := by
    filter_upwards [Ioi_mem_nhds hr, hR_ev] with t ht hRt; exact (hd_step ht hRt).deriv
  have hd_div2t : HasDerivAt (fun t : ℝ ↦ R t / (2 * t))
      ((deriv R r * (2 * r) - R r * 2) / (2 * r) ^ 2) r :=
    hR_ev.self_of_nhds.hasDerivAt.div ((hasDerivAt_id r).const_mul 2 |>.congr_deriv (by ring))
      (by positivity)
  have hd2_real : HasDerivAt (fun t : ℝ ↦ (deriv R t - R t / (2 * t)) / Real.sqrt t)
      (((deriv (deriv R) r - (deriv R r * (2 * r) - R r * 2) / (2 * r) ^ 2) * Real.sqrt r -
        (deriv R r - R r / (2 * r)) * (1 / (2 * Real.sqrt r))) / Real.sqrt r ^ 2) r :=
    (hR'_diff.hasDerivAt.sub hd_div2t).div (Real.hasDerivAt_sqrt hr.ne') hsne
  refine ⟨hd1.deriv, ?_⟩
  rw [hd1.deriv, hev_deriv.deriv_eq, hd2_real.ofReal_comp.deriv]; push_cast
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hsc : (Real.sqrt r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsne
  have hsqc : (Real.sqrt r : ℂ) ^ 2 = (r : ℂ) := by exact_mod_cast Real.sq_sqrt hr.le
  field_simp [hrc, hsc]; rw [hsqc]; ring

/-! ### 3. Section 3 Pseudo-Gödel & Section 2 Som–Raychaudhuri KG Reduction -/

/-- Exact radial separation of the covariant Klein–Gordon operator on the pseudo-Gödel
Som–Raychaudhuri spacetime for any positive differentiable metric coefficients `f, g` and `C²`
radial profile `ψ`. -/
theorem kleinGordonOp_pseudoSrMetric_srSepAnsatz (E kz m ℓ α Ω : ℝ) (hα : α ≠ 0)
    {f g : ℝ → ℝ} {ψ : ℝ → ℂ} {x : Fin 4 → ℝ} (hx : x ∈ srOpen)
    (hf_pos : 0 < f (x 1)) (hg_pos : 0 < g (x 1))
    (hf_diff : DifferentiableAt ℝ f (x 1)) (hg_diff : DifferentiableAt ℝ g (x 1))
    (hψ : ContDiffAt ℝ 2 ψ (x 1)) :
    kleinGordonOp (pseudoSrInvMetric α Ω f g)
        (fun y ↦ α * Real.sqrt (f (y 1) * g (y 1))) (srSepAnsatz E kz ℓ ψ) x =
      ((Real.sqrt (g (x 1) * f (x 1)) : ℂ)⁻¹ *
          deriv (fun r ↦ (Real.sqrt (g r / f r) : ℂ) * deriv ψ r) (x 1) +
        ((srOscLambda E kz m ℓ α Ω - (ℓ / α) ^ 2 / g (x 1) -
          (Ω * E) ^ 2 * g (x 1) : ℝ) : ℂ) * ψ (x 1) +
        (m : ℂ) ^ 2 * ψ (x 1)) *
        Complex.exp (Complex.I * (ℓ * x 2 + kz * x 3 - E * x 0)) := by
  have hx1 : 0 < x 1 := mem_srOpen_iff.mp hx
  obtain ⟨hψ_ev, hψ'_diff⟩ := contDiffAt_eventually_deriv hψ
  have hf_ev : ∀ᶠ r in 𝓝 (x 1), 0 < f r := hf_diff.continuousAt.eventually (Ioi_mem_nhds hf_pos)
  have hg_ev : ∀ᶠ r in 𝓝 (x 1), 0 < g r := hg_diff.continuousAt.eventually (Ioi_mem_nhds hg_pos)
  have hproj1 : ContinuousAt (fun y : Fin 4 → ℝ ↦ y 1) x := (continuous_apply 1).continuousAt
  have hΨ_eq : srSepAnsatz E kz ℓ ψ = fun y ↦ srPhase E kz ℓ y * ψ (y 1) := rfl
  let A₀ : ℝ → ℂ := fun r ↦ ((α * Real.sqrt (f r * g r) : ℝ) : ℂ) *
    (((Ω ^ 2 * g r - 1 : ℝ) : ℂ) * (-Complex.I * (E : ℂ)) +
      ((-(Ω / α) : ℝ) : ℂ) * (Complex.I * (ℓ : ℂ))) * ψ r
  let A₁ : ℝ → ℂ := fun r ↦ (α : ℂ) * ((Real.sqrt (g r / f r) : ℝ) : ℂ) * deriv ψ r
  let A₂ : ℝ → ℂ := fun r ↦ ((α * Real.sqrt (f r * g r) : ℝ) : ℂ) *
    (((-(Ω / α) : ℝ) : ℂ) * (-Complex.I * (E : ℂ)) +
      ((1 / (α ^ 2 * g r) : ℝ) : ℂ) * (Complex.I * (ℓ : ℂ))) * ψ r
  let A₃ : ℝ → ℂ := fun r ↦ ((α * Real.sqrt (f r * g r) : ℝ) : ℂ) * (Complex.I * (kz : ℂ)) * ψ r
  have hS_ev : ∀ μ : Fin 4,
      (fun y : Fin 4 → ℝ ↦ ∑ ν : Fin 4,
        ((α * Real.sqrt (f (y 1) * g (y 1)) * pseudoSrInvMetric α Ω f g y μ ν : ℝ) : ℂ) *
          coordPartial ν (srSepAnsatz E kz ℓ ψ) y) =ᶠ[𝓝 x]
      fun y ↦ srPhase E kz ℓ y *
        (match μ with | 0 => A₀ | 1 => A₁ | 2 => A₂ | 3 => A₃) (y 1) := by
    intro μ
    filter_upwards [hproj1.eventually hψ_ev, hproj1.eventually hf_ev,
      hproj1.eventually hg_ev] with y hyψ hyf hyg
    rw [hΨ_eq]
    simp only [Fin.sum_univ_four, coordPartial_srPhase_mul E kz ℓ _ hyψ]
    fin_cases μ
    · simp [pseudoSrInvMetric_def, A₀]; ring
    · have hsqeq : Real.sqrt (f (y 1) * g (y 1)) * (f (y 1))⁻¹ =
          Real.sqrt (g (y 1) / f (y 1)) := by
        rw [Real.sqrt_mul hyf.le, Real.sqrt_div hyg.le]
        have hsf : Real.sqrt (f (y 1)) ≠ 0 := (Real.sqrt_pos.mpr hyf).ne'
        field_simp [hsf, hyf.ne']; rw [Real.sq_sqrt hyf.le]
      have hsqc : (Real.sqrt (f (y 1) * g (y 1)) : ℂ) * (f (y 1) : ℂ)⁻¹ =
          (Real.sqrt (g (y 1) / f (y 1)) : ℂ) := by exact_mod_cast hsqeq
      simp only [pseudoSrInvMetric_def, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.mk_one, mul_zero,
        Complex.ofReal_zero, zero_mul, zero_add, add_zero, Complex.ofReal_mul, one_div,
        Complex.ofReal_inv, A₁]
      rw [mul_assoc (α : ℂ), hsqc]
      ring
    · simp [pseudoSrInvMetric_def, A₂]; ring
    · simp [pseudoSrInvMetric_def, A₃]; ring
  have hfg_pos : 0 < f (x 1) * g (x 1) := mul_pos hf_pos hg_pos
  have hc_fg : DifferentiableAt ℝ (fun r ↦ ((α * Real.sqrt (f r * g r) : ℝ) : ℂ)) (x 1) :=
    Complex.ofRealCLM.differentiableAt.comp (x 1)
      (((hf_diff.mul hg_diff).sqrt hfg_pos.ne').const_mul α)
  have hc_gf : DifferentiableAt ℝ (fun r ↦ ((Real.sqrt (g r / f r) : ℝ) : ℂ)) (x 1) :=
    Complex.ofRealCLM.differentiableAt.comp (x 1)
      ((hg_diff.div hf_diff hf_pos.ne').sqrt (div_pos hg_pos hf_pos).ne')
  have hψx : DifferentiableAt ℝ ψ (x 1) := hψ_ev.self_of_nhds
  have hdA₀ : DifferentiableAt ℝ A₀ (x 1) := by
    have hg1 : DifferentiableAt ℝ (fun r ↦ ((Ω ^ 2 * g r - 1 : ℝ) : ℂ)) (x 1) :=
      Complex.ofRealCLM.differentiableAt.comp (x 1) ((hg_diff.const_mul _).sub_const 1)
    exact (hc_fg.mul ((hg1.mul_const _).add_const _)).mul hψx
  have hdA₁ : DifferentiableAt ℝ A₁ (x 1) := (hc_gf.const_mul _).mul hψ'_diff
  have hdA₂ : DifferentiableAt ℝ A₂ (x 1) := by
    have hg2 : DifferentiableAt ℝ (fun r ↦ ((1 / (α ^ 2 * g r) : ℝ) : ℂ)) (x 1) :=
      Complex.ofRealCLM.differentiableAt.comp (x 1)
        ((differentiableAt_const 1).div (hg_diff.const_mul _)
          (mul_ne_zero (pow_ne_zero 2 hα) hg_pos.ne'))
    exact (hc_fg.mul ((differentiableAt_const _).add (hg2.mul_const _))).mul hψx
  have hdA₃ : DifferentiableAt ℝ A₃ (x 1) := (hc_fg.mul_const _).mul hψx
  have hsum_cp : (∑ μ : Fin 4, coordPartial μ (fun y ↦ ∑ ν : Fin 4,
      ((α * Real.sqrt (f (y 1) * g (y 1)) * pseudoSrInvMetric α Ω f g y μ ν : ℝ) : ℂ) *
        coordPartial ν (srSepAnsatz E kz ℓ ψ) y) x) =
      ∑ μ : Fin 4, coordPartial μ (fun y ↦ srPhase E kz ℓ y *
        (match μ with | 0 => A₀ | 1 => A₁ | 2 => A₂ | 3 => A₃) (y 1)) x :=
    Finset.sum_congr rfl fun μ _ ↦ by
      rw [coordPartial_def, coordPartial_def, (hS_ev μ).fderiv_eq]
  rw [kleinGordonOp_def, hsum_cp, Fin.sum_univ_four,
    coordPartial_srPhase_mul E kz ℓ 0 hdA₀, coordPartial_srPhase_mul E kz ℓ 1 hdA₁,
    coordPartial_srPhase_mul E kz ℓ 2 hdA₂, coordPartial_srPhase_mul E kz ℓ 3 hdA₃]
  have hdA₁_eq : deriv A₁ (x 1) =
      (α : ℂ) * deriv (fun r ↦ (Real.sqrt (g r / f r) : ℂ) * deriv ψ r) (x 1) := by
    have hfn : A₁ = fun r ↦ (α : ℂ) * (((Real.sqrt (g r / f r) : ℝ) : ℂ) * deriv ψ r) :=
      funext fun r ↦ mul_assoc _ _ _
    rw [hfn]; exact ((hc_gf.mul hψ'_diff).hasDerivAt.const_mul (α : ℂ)).deriv
  rw [hdA₁_eq]
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hsqrtc : (Real.sqrt (f (x 1) * g (x 1)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hfg_pos).ne'
  have hgc : (g (x 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg_pos.ne'
  dsimp only [A₀, A₂, A₃]
  rw [mul_comm (g (x 1)) (f (x 1)), srOscLambda_def]
  change _ = _ * srPhase E kz ℓ x
  push_cast; field_simp [hαc, hsqrtc, hgc]; ring_nf; rw [Complex.I_sq]; ring

/-- Exact radial separation of the covariant Klein–Gordon operator on the Som–Raychaudhuri
spacetime. -/
theorem kleinGordonOp_srMetric_srSepAnsatz (E kz m ℓ α Ω : ℝ) (hα : α ≠ 0)
    {ψ : ℝ → ℂ} {x : Fin 4 → ℝ} (hx : x ∈ srOpen) (hψ : ContDiffAt ℝ 2 ψ (x 1)) :
    kleinGordonOp (srInvMetric α Ω) (fun y ↦ α * y 1) (srSepAnsatz E kz ℓ ψ) x =
      (deriv (deriv ψ) (x 1) + (1 / (x 1 : ℂ)) * deriv ψ (x 1) +
        ((srOscLambda E kz m ℓ α Ω - (ℓ / α) ^ 2 / (x 1) ^ 2 -
          (Ω * E) ^ 2 * (x 1) ^ 2 : ℝ) : ℂ) * ψ (x 1) + (m : ℂ) ^ 2 * ψ (x 1)) *
        Complex.exp (Complex.I * (ℓ * x 2 + kz * x 3 - E * x 0)) := by
  have hx1 : 0 < x 1 := mem_srOpen_iff.mp hx
  have hgInv_eq : srInvMetric α Ω = pseudoSrInvMetric α Ω (fun _ ↦ 1) (fun r ↦ r ^ 2) := by
    ext y i j; fin_cases i <;> fin_cases j <;> simp [srInvMetric_def, pseudoSrInvMetric_def]
  have hs_eq : (fun y : Fin 4 → ℝ ↦ α * y 1) =ᶠ[𝓝 x]
      fun y ↦ α * Real.sqrt ((fun _ : ℝ ↦ (1 : ℝ)) (y 1) * (fun r : ℝ ↦ r ^ 2) (y 1)) := by
    filter_upwards [isOpen_srChart.mem_nhds (mem_srChart_iff.mpr hx1)] with y hy
    rw [one_mul, Real.sqrt_sq (le_of_lt (mem_srChart_iff.mp hy))]
  rw [hgInv_eq, kleinGordonOp_congr_nhds EventuallyEq.rfl hs_eq,
    kleinGordonOp_pseudoSrMetric_srSepAnsatz E kz m ℓ α Ω hα (f := fun _ ↦ 1) (g := fun r ↦ r ^ 2)
      hx zero_lt_one (sq_pos_of_pos hx1) (differentiableAt_const 1)
      (differentiableAt_id.pow 2) hψ]
  obtain ⟨_, hψ'_diff⟩ := contDiffAt_eventually_deriv hψ
  have hsqrt1 : Real.sqrt ((x 1) ^ 2 * 1) = x 1 := by rw [mul_one, Real.sqrt_sq hx1.le]
  have hrad_ev : (fun r : ℝ ↦ (Real.sqrt (r ^ 2 / 1) : ℂ) * deriv ψ r) =ᶠ[𝓝 (x 1)]
      fun r ↦ (r : ℂ) * deriv ψ r := by
    filter_upwards [Ioi_mem_nhds hx1] with r hr; rw [div_one, Real.sqrt_sq hr.le]
  have hrad_deriv : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * deriv ψ r)
      ((1 : ℂ) * deriv ψ (x 1) + (x 1 : ℂ) * deriv (deriv ψ) (x 1)) (x 1) :=
    (Complex.ofRealCLM.hasFDerivAt.hasDerivAt.congr_deriv (by simp)).mul hψ'_diff.hasDerivAt
  rw [hsqrt1, hrad_ev.deriv_eq, hrad_deriv.deriv]
  field_simp [Complex.ofReal_ne_zero.mpr hx1.ne']; ring

/-- Equivalence between the 4D covariant Klein–Gordon eigenvalue equation for `srRadialAnsatz` on
the Som–Raychaudhuri spacetime and the 1D radial oscillator ODE. -/
theorem kleinGordonOp_srMetric_eq_m2_iff_radialODE (E kz m ℓ α Ω : ℝ) (hα : α ≠ 0)
    {R : ℝ → ℝ} {x : Fin 4 → ℝ} (hx : x ∈ srOpen) (hR : ContDiffAt ℝ 2 R (x 1)) :
    kleinGordonOp (srInvMetric α Ω) (fun y ↦ α * y 1) (srRadialAnsatz E kz ℓ R) x =
        (m : ℂ) ^ 2 * srRadialAnsatz E kz ℓ R x ↔
      deriv (deriv R) (x 1) + (srOscLambda E kz m ℓ α Ω -
        ((ℓ / α) ^ 2 - 1 / 4) / (x 1) ^ 2 - (Ω * E) ^ 2 * (x 1) ^ 2) * R (x 1) = 0 := by
  have hx1 : 0 < x 1 := mem_srOpen_iff.mp hx
  have hψ_cd : ContDiffAt ℝ 2 (fun r : ℝ ↦ ((R r / Real.sqrt r : ℝ) : ℂ)) (x 1) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (x 1)
      (hR.div ((Real.contDiffAt_sqrt hx1.ne').of_le le_top) (Real.sqrt_pos.mpr hx1).ne')
  rw [srRadialAnsatz_eq]; simp_rw [← Complex.ofReal_div]
  rw [kleinGordonOp_srMetric_srSepAnsatz E kz m ℓ α Ω hα hx hψ_cd]
  obtain ⟨_, hrad⟩ := radialDivSqrt_derivs hx1 hR
  change _ * srPhase E kz ℓ x =
    (m : ℂ) ^ 2 * (srPhase E kz ℓ x * ((R (x 1) / Real.sqrt (x 1) : ℝ) : ℂ)) ↔ _
  rw [← sub_eq_zero]
  have hfac : (deriv (deriv (fun r : ℝ ↦ ((R r / Real.sqrt r : ℝ) : ℂ))) (x 1) +
          (1 / (x 1 : ℂ)) * deriv (fun r : ℝ ↦ ((R r / Real.sqrt r : ℝ) : ℂ)) (x 1) +
          ((srOscLambda E kz m ℓ α Ω - (ℓ / α) ^ 2 / (x 1) ^ 2 -
            (Ω * E) ^ 2 * (x 1) ^ 2 : ℝ) : ℂ) * ((R (x 1) / Real.sqrt (x 1) : ℝ) : ℂ) +
          (m : ℂ) ^ 2 * ((R (x 1) / Real.sqrt (x 1) : ℝ) : ℂ)) * srPhase E kz ℓ x -
        (m : ℂ) ^ 2 * (srPhase E kz ℓ x * ((R (x 1) / Real.sqrt (x 1) : ℝ) : ℂ)) =
      (((deriv (deriv R) (x 1) + (srOscLambda E kz m ℓ α Ω -
        ((ℓ / α) ^ 2 - 1 / 4) / (x 1) ^ 2 - (Ω * E) ^ 2 * (x 1) ^ 2) * R (x 1)) /
          Real.sqrt (x 1) : ℝ) : ℂ) * srPhase E kz ℓ x := by
    rw [hrad]; push_cast; ring
  rw [hfac, mul_eq_zero, or_iff_left (srPhase_ne_zero E kz ℓ x), Complex.ofReal_eq_zero,
    div_eq_zero_iff, or_iff_left (Real.sqrt_pos.mpr hx1).ne']

/-! ### 4. Exact Laguerre–Sturm Radial Eigenfunctions and Normalizability -/

/-- Exact normalized half-line radial eigenfunction built from canonical
`ODE.laguerreSturmFunction`. -/
def srOscRadialEigenfun (ω lTilde : ℝ) (nr : ℕ) (r : ℝ) : ℝ :=
  ODE.laguerreSturmFunction ω |lTilde| nr r

theorem srOscRadialEigenfun_def (ω lTilde : ℝ) (nr : ℕ) (r : ℝ) :
    srOscRadialEigenfun ω lTilde nr r = ODE.laguerreSturmFunction ω |lTilde| nr r := by rfl

/-- Smoothness (`C^∞`) of `srOscRadialEigenfun` on `(0, ∞)`. -/
theorem contDiffOn_srOscRadialEigenfun (ω lTilde : ℝ) (nr : ℕ) :
    ContDiffOn ℝ ⊤ (srOscRadialEigenfun ω lTilde nr) (Set.Ioi 0) :=
  ODE.contDiffOn_laguerreSturmFunction ω |lTilde| nr

/-- `C²` regularity of `srOscRadialEigenfun` at any `r > 0`. -/
theorem contDiffAt_srOscRadialEigenfun (ω lTilde : ℝ) (nr : ℕ) {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ 2 (srOscRadialEigenfun ω lTilde nr) r :=
  ((contDiffOn_srOscRadialEigenfun ω lTilde nr).contDiffAt (Ioi_mem_nhds hr)).of_le le_top

/-- `L²((0, ∞))` integrability of `(srOscRadialEigenfun ω lTilde nr) ^ 2` when `ω > 0`. -/
theorem integrableOn_srOscRadialEigenfun_sq {ω : ℝ} (hω : 0 < ω) (lTilde : ℝ) (nr : ℕ) :
    IntegrableOn (fun r : ℝ ↦ srOscRadialEigenfun ω lTilde nr r ^ 2) (Set.Ioi 0) := by
  simpa only [sq, srOscRadialEigenfun_def] using
    ODE.integrableOn_laguerreSturmFunction_mul hω (by linarith [abs_nonneg lTilde]) nr nr

/-- Unit `L²((0, ∞))` normalization `∫_{0}^{∞} |R(r)|² dr = 1` of `srOscRadialEigenfun` when
`ω > 0`. -/
theorem srOscRadialEigenfun_norm_sq_eq_one {ω : ℝ} (hω : 0 < ω) (lTilde : ℝ) (nr : ℕ) :
    ∫ r in Set.Ioi (0 : ℝ), srOscRadialEigenfun ω lTilde nr r ^ 2 = 1 :=
  ODE.integral_laguerreSturmFunction_sq hω (by linarith [abs_nonneg lTilde]) nr

/-- Non-vanishing of `srOscRadialEigenfun ω lTilde nr` on `(0, ∞)` when `ω > 0`. -/
theorem exists_pos_srOscRadialEigenfun_ne_zero {ω : ℝ} (hω : 0 < ω) (lTilde : ℝ) (nr : ℕ) :
    ∃ r₀ ∈ Set.Ioi (0 : ℝ), srOscRadialEigenfun ω lTilde nr r₀ ≠ 0 := by
  by_contra hzero
  push Not at hzero
  have hint0 : ∫ r in Set.Ioi (0 : ℝ), srOscRadialEigenfun ω lTilde nr r ^ 2 = 0 :=
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by rw [hzero r hr]; norm_num
  linarith [srOscRadialEigenfun_norm_sq_eq_one hω lTilde nr]

/-- Exact solution property and non-triviality of `srOscRadialEigenfun` for the radial oscillator
ODE when `0 < ω`, `ω² = (Ω * E)²`, and `λ = 2 ω (2 n_r + |ℓ / α| + 1)`. -/
theorem srOscRadialEigenfun_solves_radialODE (E kz m ℓ α Ω ω : ℝ) (nr : ℕ)
    (hω_pos : 0 < ω) (hω : ω ^ 2 = (Ω * E) ^ 2)
    (hlam : srOscLambda E kz m ℓ α Ω = 2 * ω * (2 * (nr : ℝ) + |ℓ / α| + 1))
    {r : ℝ} (hr : 0 < r) :
    (deriv (deriv (srOscRadialEigenfun ω (ℓ / α) nr)) r +
      (srOscLambda E kz m ℓ α Ω - ((ℓ / α) ^ 2 - 1 / 4) / r ^ 2 -
        (Ω * E) ^ 2 * r ^ 2) * srOscRadialEigenfun ω (ℓ / α) nr r = 0) ∧
      (∃ r₀ ∈ Set.Ioi (0 : ℝ), srOscRadialEigenfun ω (ℓ / α) nr r₀ ≠ 0) := by
  refine ⟨?_, exists_pos_srOscRadialEigenfun_ne_zero hω_pos (ℓ / α) nr⟩
  have hode := ODE.laguerreSturmFunction_ode ω |ℓ / α| nr hr
  rw [sq_abs] at hode
  rw [show srOscRadialEigenfun ω (ℓ / α) nr = ODE.laguerreSturmFunction ω |ℓ / α| nr from rfl,
    hlam, ← hω]
  linear_combination -hode

/-- Full 4D covariant Klein–Gordon solution theorem and non-triviality on `srOpen` for
`srRadialAnsatz` with `srOscRadialEigenfun` when `0 < ω`. -/
theorem kleinGordonOp_srMetric_srOscRadialEigenfun (E kz m ℓ α Ω ω : ℝ) (nr : ℕ)
    (hα : α ≠ 0) (hω_pos : 0 < ω) (hω : ω ^ 2 = (Ω * E) ^ 2)
    (hlam : srOscLambda E kz m ℓ α Ω = 2 * ω * (2 * (nr : ℝ) + |ℓ / α| + 1))
    {x : Fin 4 → ℝ} (hx : x ∈ srOpen) :
    kleinGordonOp (srInvMetric α Ω) (fun y ↦ α * y 1)
        (srRadialAnsatz E kz ℓ (srOscRadialEigenfun ω (ℓ / α) nr)) x =
      (m : ℂ) ^ 2 * srRadialAnsatz E kz ℓ (srOscRadialEigenfun ω (ℓ / α) nr) x ∧
      (∃ y ∈ srOpen, srRadialAnsatz E kz ℓ (srOscRadialEigenfun ω (ℓ / α) nr) y ≠ 0) := by
  obtain ⟨hode, r₀, hr₀, hR₀⟩ :=
    srOscRadialEigenfun_solves_radialODE E kz m ℓ α Ω ω nr hω_pos hω hlam (mem_srOpen_iff.mp hx)
  refine ⟨(kleinGordonOp_srMetric_eq_m2_iff_radialODE E kz m ℓ α Ω hα hx
    (contDiffAt_srOscRadialEigenfun ω (ℓ / α) nr (mem_srOpen_iff.mp hx))).mpr hode, ?_⟩
  refine ⟨srCoordPt 0 r₀ 0 0, by simpa using hr₀, ?_⟩
  rw [srRadialAnsatz_apply, srCoordPt_one]
  exact mul_ne_zero (Complex.exp_ne_zero _)
    (div_ne_zero (Complex.ofReal_ne_zero.mpr hR₀)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr₀).ne'))

/-- Decay to `0` at `+∞` of `srOscRadialEigenfun` when `ω > 0`. -/
theorem tendsto_srOscRadialEigenfun_atTop {ω : ℝ} (hω : 0 < ω) (lTilde : ℝ) (nr : ℕ) :
    Tendsto (srOscRadialEigenfun ω lTilde nr) atTop (𝓝 0) :=
  ODE.tendsto_laguerreSturmFunction_atTop hω |lTilde| nr

/-- Decay to `0` at `0⁺` of `srOscRadialEigenfun`. -/
theorem tendsto_srOscRadialEigenfun_zero_right (ω lTilde : ℝ) (nr : ℕ) :
    Tendsto (srOscRadialEigenfun ω lTilde nr) (𝓝[>] 0) (𝓝 0) :=
  ODE.tendsto_laguerreSturmFunction_zero_right ω (by linarith [abs_nonneg lTilde]) nr

/-- Unbounded growth at `+∞` of `r ^ a * exp (-(1 / 2) * ω * r²)` whenever `ω < 0`. -/
theorem tendsto_rpow_mul_exp_neg_half_mul_sq_atTop {ω : ℝ} (hω : ω < 0) (a : ℝ) :
    Tendsto (fun r : ℝ ↦ r ^ a * Real.exp (-(1 / 2) * ω * r ^ 2)) atTop atTop := by
  have hdec : Tendsto (fun r : ℝ ↦ r ^ (-a) * Real.exp (-(-ω / 2) * r ^ 2)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-a / 2) (-ω / 2)
          (by linarith)).comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      simp only [Function.comp_apply]
      rw [← Real.rpow_two r, ← Real.rpow_mul hr.le, show (2 : ℝ) * (-a / 2) = -a by ring,
        Real.rpow_two]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      exact mul_pos (Real.rpow_pos_of_pos hr _) (Real.exp_pos _)
  refine (tendsto_inv_nhdsGT_zero.comp hdec).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  simp only [Function.comp_apply, mul_inv, ← Real.rpow_neg hr.le, neg_neg]
  rw [← Real.exp_neg]; congr 1; congr 1; ring

/-- Non-normalizability in `L²((0, ∞))` of the negative-`ω` Gaussian radial profile
`r ^ a * exp (-(1 / 2) * ω * r²)` for any `ω < 0` and any `a : ℝ`, showing that square
integrability selects `ω = |Ω * E| > 0`. -/
theorem not_integrableOn_exp_pos_r_sq_Ioi {ω : ℝ} (hω : ω < 0) (a : ℝ) :
    ¬ IntegrableOn (fun r : ℝ ↦ (r ^ a * Real.exp (-(1 / 2) * ω * r ^ 2)) ^ 2)
        (Set.Ioi 0) := by
  intro hint
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_rpow_mul_exp_neg_half_mul_sq_atTop hω a).eventually (eventually_ge_atTop (1 : ℝ)))
  have hint_Ioi : IntegrableOn (fun r : ℝ ↦ (r ^ a * Real.exp (-(1 / 2) * ω * r ^ 2)) ^ 2)
      (Set.Ioi (max M 1)) :=
    hint.mono_set fun r hr ↦ lt_of_le_of_lt (le_trans zero_le_one (le_max_right M 1)) hr
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi (max M 1)) := by
    refine hint_Ioi.mono' aestronglyMeasurable_const
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_)
    have hge1 := hM r (le_trans (le_max_left M 1) hr.le)
    rw [Real.norm_of_nonneg zero_le_one]; nlinarith
  rw [integrableOn_const_iff] at hconst_int; simp at hconst_int

/-! ### 5. Energy Spectrum, Normalizability Disproof, and Sharp Repair -/

/-- Literal energy formula obtained by substituting `ω = +Ω * E` into the radial eigenvalue
quantization condition (`s = ±1`). -/
def srOscEnergyLiteral (nr : ℕ) (ℓ α Ω m kz s : ℝ) : ℝ :=
  Ω * (2 * nr + |ℓ / α| + ℓ / α + 1) +
    s * Real.sqrt (Ω ^ 2 * (2 * nr + |ℓ / α| + ℓ / α + 1) ^ 2 + m ^ 2 + kz ^ 2)

theorem srOscEnergyLiteral_def (nr : ℕ) (ℓ α Ω m kz s : ℝ) :
    srOscEnergyLiteral nr ℓ α Ω m kz s =
      Ω * (2 * nr + |ℓ / α| + ℓ / α + 1) +
        s * Real.sqrt (Ω ^ 2 * (2 * nr + |ℓ / α| + ℓ / α + 1) ^ 2 + m ^ 2 + kz ^ 2) := by rfl

/-- Sharp normalizable energy spectrum selected by `ω = |Ω * E| > 0`, restoring both positive
(`posBranch = true`) and negative (`posBranch = false`) square-integrable branches and exact
charge-conjugation symmetry `ℓ ↦ -ℓ`. -/
def srOscEnergySharp (nr : ℕ) (ℓ α Ω m kz : ℝ) (posBranch : Bool) : ℝ :=
  if posBranch then
    |Ω| * (2 * nr + |ℓ / α| + 1) + ℓ / α * Ω +
      Real.sqrt ((|Ω| * (2 * nr + |ℓ / α| + 1) + ℓ / α * Ω) ^ 2 + m ^ 2 + kz ^ 2)
  else
    -(|Ω| * (2 * nr + |ℓ / α| + 1)) + ℓ / α * Ω -
      Real.sqrt ((|Ω| * (2 * nr + |ℓ / α| + 1) - ℓ / α * Ω) ^ 2 + m ^ 2 + kz ^ 2)

theorem srOscEnergySharp_def (nr : ℕ) (ℓ α Ω m kz : ℝ) (posBranch : Bool) :
    srOscEnergySharp nr ℓ α Ω m kz posBranch = if posBranch then
        |Ω| * (2 * nr + |ℓ / α| + 1) + ℓ / α * Ω +
          Real.sqrt ((|Ω| * (2 * nr + |ℓ / α| + 1) + ℓ / α * Ω) ^ 2 + m ^ 2 + kz ^ 2)
      else -(|Ω| * (2 * nr + |ℓ / α| + 1)) + ℓ / α * Ω -
          Real.sqrt ((|Ω| * (2 * nr + |ℓ / α| + 1) - ℓ / α * Ω) ^ 2 + m ^ 2 + kz ^ 2) := by rfl

@[simp] theorem srOscEnergySharp_true (nr : ℕ) (ℓ α Ω m kz : ℝ) :
    srOscEnergySharp nr ℓ α Ω m kz true =
      |Ω| * (2 * nr + |ℓ / α| + 1) + ℓ / α * Ω +
        Real.sqrt ((|Ω| * (2 * nr + |ℓ / α| + 1) + ℓ / α * Ω) ^ 2 + m ^ 2 + kz ^ 2) := by rfl

@[simp] theorem srOscEnergySharp_false (nr : ℕ) (ℓ α Ω m kz : ℝ) :
    srOscEnergySharp nr ℓ α Ω m kz false =
      -(|Ω| * (2 * nr + |ℓ / α| + 1)) + ℓ / α * Ω -
        Real.sqrt ((|Ω| * (2 * nr + |ℓ / α| + 1) - ℓ / α * Ω) ^ 2 + m ^ 2 + kz ^ 2) := by rfl

/-- The literal energy formula solves `λ = 2 (Ω E) (2 n_r + |ℓ / α| + 1)` identically for both
signs `s = ±1` (`s² = 1`). -/
theorem srOscEnergyLiteral_solves_quantization (nr : ℕ) (ℓ α Ω m kz : ℝ) {s : ℝ}
    (hs : s ^ 2 = 1) :
    srOscLambda (srOscEnergyLiteral nr ℓ α Ω m kz s) kz m ℓ α Ω =
      2 * (Ω * srOscEnergyLiteral nr ℓ α Ω m kz s) * (2 * (nr : ℝ) + |ℓ / α| + 1) := by
  rw [srOscLambda_def, srOscEnergyLiteral_def]
  set b : ℝ := Ω * (2 * (nr : ℝ) + |ℓ / α| + ℓ / α + 1)
  have hb2 : Ω ^ 2 * (2 * (nr : ℝ) + |ℓ / α| + ℓ / α + 1) ^ 2 = b ^ 2 := by dsimp [b]; ring
  rw [hb2]
  set d : ℝ := Real.sqrt (b ^ 2 + m ^ 2 + kz ^ 2)
  have hsq : d ^ 2 = b ^ 2 + m ^ 2 + kz ^ 2 := Real.sq_sqrt (by positivity)
  linear_combination d ^ 2 * hs + hsq

private lemma abs_mul_le_shift (nr : ℕ) (ℓ α Ω : ℝ) :
    |ℓ / α * Ω| ≤ |Ω| * (2 * (nr : ℝ) + |ℓ / α| + 1) := by
  rw [abs_mul, mul_comm |ℓ / α| |Ω|]
  exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) nr]) (abs_nonneg Ω)

/-- Nonnegativity of the `posBranch = true` sharp energy. -/
theorem srOscEnergySharp_nonneg_of_true (nr : ℕ) (ℓ α Ω m kz : ℝ) :
    0 ≤ srOscEnergySharp nr ℓ α Ω m kz true := by
  rw [srOscEnergySharp_true]
  linarith [(abs_le.mp (abs_mul_le_shift nr ℓ α Ω)).1,
    Real.sqrt_nonneg ((|Ω| * (2 * (nr : ℝ) + |ℓ / α| + 1) + ℓ / α * Ω) ^ 2 + m ^ 2 + kz ^ 2)]

/-- Nonpositivity of the `posBranch = false` sharp energy. -/
theorem srOscEnergySharp_nonpos_of_false (nr : ℕ) (ℓ α Ω m kz : ℝ) :
    srOscEnergySharp nr ℓ α Ω m kz false ≤ 0 := by
  rw [srOscEnergySharp_false]
  linarith [(abs_le.mp (abs_mul_le_shift nr ℓ α Ω)).2,
    Real.sqrt_nonneg ((|Ω| * (2 * (nr : ℝ) + |ℓ / α| + 1) - ℓ / α * Ω) ^ 2 + m ^ 2 + kz ^ 2)]

/-- Strict positivity of `ω = |Ω * E|` for every sharp energy mode when `Ω ≠ 0`. -/
theorem srOscEnergySharp_freq_pos (nr : ℕ) (ℓ α : ℝ) {Ω : ℝ} (hΩ : Ω ≠ 0) (m kz : ℝ)
    (posBranch : Bool) :
    0 < |Ω * srOscEnergySharp nr ℓ α Ω m kz posBranch| := by
  have hΩpos : 0 < |Ω| := abs_pos.mpr hΩ
  have hnr : (0 : ℝ) ≤ (nr : ℝ) := Nat.cast_nonneg nr
  have hgap : |Ω| ≤ |Ω| * (2 * (nr : ℝ) + |ℓ / α| + 1) - |ℓ / α * Ω| := by
    rw [abs_mul, mul_comm |ℓ / α| |Ω|]; nlinarith
  cases posBranch
  · have hE : srOscEnergySharp nr ℓ α Ω m kz false ≤ -|Ω| := by
      rw [srOscEnergySharp_false]
      linarith [le_abs_self (ℓ / α * Ω),
        Real.sqrt_nonneg ((|Ω| * (2 * (nr : ℝ) + |ℓ / α| + 1) - ℓ / α * Ω) ^ 2 + m ^ 2 + kz ^ 2)]
    rw [abs_mul, abs_of_nonpos (le_trans hE (by linarith))]; exact mul_pos hΩpos (by linarith)
  · have hE : |Ω| ≤ srOscEnergySharp nr ℓ α Ω m kz true := by
      rw [srOscEnergySharp_true]
      linarith [neg_le_abs (ℓ / α * Ω),
        Real.sqrt_nonneg ((|Ω| * (2 * (nr : ℝ) + |ℓ / α| + 1) + ℓ / α * Ω) ^ 2 + m ^ 2 + kz ^ 2)]
    rw [abs_mul, abs_of_nonneg (le_trans hΩpos.le hE)]
    exact mul_pos hΩpos (lt_of_lt_of_le hΩpos hE)

/-- The sharp spectrum solves the normalizable radial quantization condition
`λ = 2 |Ω * E| (2 n_r + |ℓ / α| + 1)` on both `posBranch = true` and `posBranch = false`. -/
theorem srOscEnergySharp_quantization (nr : ℕ) (ℓ α Ω m kz : ℝ) (posBranch : Bool) :
    srOscLambda (srOscEnergySharp nr ℓ α Ω m kz posBranch) kz m ℓ α Ω =
      2 * |Ω * srOscEnergySharp nr ℓ α Ω m kz posBranch| * (2 * (nr : ℝ) + |ℓ / α| + 1) := by
  cases posBranch
  · set b : ℝ := |Ω| * (2 * (nr : ℝ) + |ℓ / α| + 1) - ℓ / α * Ω
    set d : ℝ := Real.sqrt (b ^ 2 + m ^ 2 + kz ^ 2)
    have hE : srOscEnergySharp nr ℓ α Ω m kz false = -(b + d) := by
      rw [srOscEnergySharp_false]; dsimp [b, d]; ring
    have hfreq : |Ω * srOscEnergySharp nr ℓ α Ω m kz false| = |Ω| * (b + d) := by
      rw [abs_mul, abs_of_nonpos (srOscEnergySharp_nonpos_of_false nr ℓ α Ω m kz), hE]; ring
    have hsq : d ^ 2 = b ^ 2 + m ^ 2 + kz ^ 2 := Real.sq_sqrt (by positivity)
    rw [srOscLambda_def, hfreq, hE]; linear_combination hsq
  · set b : ℝ := |Ω| * (2 * (nr : ℝ) + |ℓ / α| + 1) + ℓ / α * Ω
    set d : ℝ := Real.sqrt (b ^ 2 + m ^ 2 + kz ^ 2)
    have hfreq : |Ω * srOscEnergySharp nr ℓ α Ω m kz true| = |Ω| * (b + d) := by
      rw [abs_mul, abs_of_nonneg (srOscEnergySharp_nonneg_of_true nr ℓ α Ω m kz),
        srOscEnergySharp_true]
    have hsq : d ^ 2 = b ^ 2 + m ^ 2 + kz ^ 2 := Real.sq_sqrt (by positivity)
    rw [srOscLambda_def, hfreq, srOscEnergySharp_true]; linear_combination hsq

/-- Explicit counterexample and repair for the literal `s = -1` negative-energy branch:
at `n_r = 0, ℓ = 0, α = 1, Ω = 1, m = 1, k_z = 0`, the literal energy `1 - √2 < 0` yields
`ω = Ω * E < 0` and a non-`L²` radial mode, whereas `srOscEnergySharp ... false = -1 - √2`
yields `ω = |Ω * E| = 1 + √2 > 0` and a unit-norm `srOscRadialEigenfun` mode. -/
theorem srOscEnergyLiteral_neg_nonnormalizable_counterexample :
    let ELit := srOscEnergyLiteral 0 0 1 1 1 0 (-1)
    let ESharp := srOscEnergySharp 0 0 1 1 1 0 false
    ELit = 1 - Real.sqrt 2 ∧ ELit < 0 ∧
      ¬ IntegrableOn (fun r : ℝ ↦
          (r ^ (1 / 2 : ℝ) * Real.exp (-(1 / 2) * (1 * ELit) * r ^ 2)) ^ 2)
        (Set.Ioi 0) ∧
      ESharp = -1 - Real.sqrt 2 ∧ ESharp < 0 ∧
      |1 * ESharp| = 1 + Real.sqrt 2 ∧ 0 < |1 * ESharp| ∧
      ∫ r in Set.Ioi (0 : ℝ), srOscRadialEigenfun |1 * ESharp| (0 / 1) 0 r ^ 2 = 1 := by
  dsimp only
  have hELit : srOscEnergyLiteral 0 0 1 1 1 0 (-1) = 1 - Real.sqrt 2 := by
    rw [srOscEnergyLiteral_def]; norm_num; ring
  have hESharp : srOscEnergySharp 0 0 1 1 1 0 false = -1 - Real.sqrt 2 := by
    rw [srOscEnergySharp_false]; norm_num
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hESharp_neg : srOscEnergySharp 0 0 1 1 1 0 false < 0 := by linarith
  have hfreq_eq : |1 * srOscEnergySharp 0 0 1 1 1 0 false| = 1 + Real.sqrt 2 := by
    rw [one_mul, abs_of_neg hESharp_neg, hESharp]; ring
  have hfreq_pos : 0 < |1 * srOscEnergySharp 0 0 1 1 1 0 false| := by linarith
  refine ⟨hELit, by linarith,
    not_integrableOn_exp_pos_r_sq_Ioi
      (by linarith : 1 * srOscEnergyLiteral 0 0 1 1 1 0 (-1) < 0) (1 / 2),
    hESharp, hESharp_neg, hfreq_eq, hfreq_pos,
    srOscRadialEigenfun_norm_sq_eq_one hfreq_pos (0 / 1) 0⟩

/-- Full 4D covariant Klein–Gordon solvability and unit `L²` radial normalization for every
sharp energy branch when `Ω ≠ 0` and `α ≠ 0`. -/
theorem srOscRadialEigenfun_srOscEnergySharp_solves_and_norm (nr : ℕ) (ℓ α Ω m kz : ℝ)
    (hα : α ≠ 0) (hΩ : Ω ≠ 0) (posBranch : Bool) :
    let E := srOscEnergySharp nr ℓ α Ω m kz posBranch
    let ω := |Ω * E|
    0 < ω ∧
      (∫ r in Set.Ioi (0 : ℝ), srOscRadialEigenfun ω (ℓ / α) nr r ^ 2 = 1) ∧
      ∀ {x : Fin 4 → ℝ}, x ∈ srOpen →
        kleinGordonOp (srInvMetric α Ω) (fun y ↦ α * y 1)
            (srRadialAnsatz E kz ℓ (srOscRadialEigenfun ω (ℓ / α) nr)) x =
          (m : ℂ) ^ 2 * srRadialAnsatz E kz ℓ (srOscRadialEigenfun ω (ℓ / α) nr) x := by
  dsimp only
  have hωpos := srOscEnergySharp_freq_pos nr ℓ α hΩ m kz posBranch
  refine ⟨hωpos, srOscRadialEigenfun_norm_sq_eq_one hωpos (ℓ / α) nr, fun hx ↦ ?_⟩
  exact (kleinGordonOp_srMetric_srOscRadialEigenfun _ kz m ℓ α Ω _ nr hα hωpos (sq_abs _)
    (srOscEnergySharp_quantization nr ℓ α Ω m kz posBranch) hx).1

/-- Exact charge-conjugation symmetry `E₋(-ℓ) = -E₊(ℓ)` of the sharp energy spectrum. -/
theorem srOscEnergySharp_charge_conjugation_symm (nr : ℕ) (ℓ α Ω m kz : ℝ) :
    srOscEnergySharp nr (-ℓ) α Ω m kz false = -srOscEnergySharp nr ℓ α Ω m kz true := by
  rw [srOscEnergySharp_false, srOscEnergySharp_true, neg_div, abs_neg]; ring_nf

/-- Zero-vorticity rest-mass limit (`Ω = 0`, `k_z = 0`): the sharp spectrum collapses to
`±|m|`. -/
theorem srOscEnergySharp_zero_vorticity_rest_limit (nr : ℕ) (ℓ α m : ℝ) :
    srOscEnergySharp nr ℓ α 0 m 0 true = |m| ∧
      srOscEnergySharp nr ℓ α 0 m 0 false = -|m| := by
  rw [srOscEnergySharp_true, srOscEnergySharp_false]; simp [Real.sqrt_sq_eq_abs]

/-! ### 6. Section 3 Pseudo-Gödel SR-Type Radial Reduction and Isospectrality -/

/-- Transformed radial Klein–Gordon ansatz `exp(i (ℓ φ + k_z z - E t)) * R(r̃(r)) / √(r̃(r))`
for the pseudo-Gödel SR-type metric. -/
def pseudoSrRadialAnsatz (E kz ℓ : ℝ) (Q R : ℝ → ℝ) (x : Fin 4 → ℝ) : ℂ :=
  srSepAnsatz E kz ℓ
    (fun r ↦ (R (pseudoSrRadTransf Q r) / Real.sqrt (pseudoSrRadTransf Q r) : ℂ)) x

theorem pseudoSrRadialAnsatz_eq (E kz ℓ : ℝ) (Q R : ℝ → ℝ) :
    pseudoSrRadialAnsatz E kz ℓ Q R =
      srSepAnsatz E kz ℓ
        (fun r ↦ (R (pseudoSrRadTransf Q r) / Real.sqrt (pseudoSrRadTransf Q r) : ℂ)) := by rfl

theorem pseudoSrRadialAnsatz_def (E kz ℓ : ℝ) (Q R : ℝ → ℝ) (x : Fin 4 → ℝ) :
    pseudoSrRadialAnsatz E kz ℓ Q R x = srSepAnsatz E kz ℓ
      (fun r ↦ (R (pseudoSrRadTransf Q r) / Real.sqrt (pseudoSrRadTransf Q r) : ℂ)) x := by rfl

theorem pseudoSrRadialAnsatz_eq_srRadialAnsatz (E kz ℓ : ℝ) (Q R : ℝ → ℝ) (x : Fin 4 → ℝ) :
    pseudoSrRadialAnsatz E kz ℓ Q R x =
      srRadialAnsatz E kz ℓ R (srCoordPt (x 0) (pseudoSrRadTransf Q (x 1)) (x 2) (x 3)) := by
  simp only [pseudoSrRadialAnsatz_def, srRadialAnsatz_def, srSepAnsatz_def,
    srCoordPt_zero, srCoordPt_one, srCoordPt_two, srCoordPt_three]

private lemma contDiffAt_pseudoSrRadTransf {Q : ℝ → ℝ} (hQ_pos : ∀ r > 0, 0 < Q r)
    (hQ_diff : ContDiffOn ℝ 2 Q (Set.Ioi 0)) {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ 2 (pseudoSrRadTransf Q) r := by
  have hsqrt : ContDiffAt ℝ 2 (fun t ↦ Real.sqrt (Q t)) r :=
    ((Real.contDiffAt_sqrt (hQ_pos r hr).ne').of_le le_top).comp r
      (hQ_diff.contDiffAt (Ioi_mem_nhds hr))
  rw [show pseudoSrRadTransf Q = fun t ↦ Real.sqrt (Q t) * t from
    funext (pseudoSrRadTransf_def Q)]
  exact hsqrt.mul contDiffAt_id

/-- **Invariance and isospectrality theorem**: under `r̃(r) = √(Q(r)) * r`,
`g = pseudoSrMetricG Q`, and `f = pseudoSrMetricF Q`, the 4D covariant Klein–Gordon equation on
the pseudo-Gödel SR-type metric is equivalent to the invariant radial oscillator ODE at
`r̃ = pseudoSrRadTransf Q (x 1)`. -/
theorem pseudoSr_isospectrality_radODE (E kz m ℓ α Ω : ℝ) (hα : α ≠ 0)
    {Q R : ℝ → ℝ} {x : Fin 4 → ℝ} (hx : x ∈ srOpen)
    (hQ_pos : ∀ r > 0, 0 < Q r) (hQ_diff : ContDiffOn ℝ 2 Q (Set.Ioi 0))
    (hrTilde_pos : ∀ r > 0, 0 < deriv (pseudoSrRadTransf Q) r)
    (hR : ContDiffAt ℝ 2 R (pseudoSrRadTransf Q (x 1))) :
    kleinGordonOp (pseudoSrInvMetric α Ω (pseudoSrMetricF Q) (pseudoSrMetricG Q))
        (fun y ↦ α * Real.sqrt (pseudoSrMetricF Q (y 1) * pseudoSrMetricG Q (y 1)))
        (pseudoSrRadialAnsatz E kz ℓ Q R) x =
        (m : ℂ) ^ 2 * pseudoSrRadialAnsatz E kz ℓ Q R x ↔
      deriv (deriv R) (pseudoSrRadTransf Q (x 1)) +
        (srOscLambda E kz m ℓ α Ω -
          ((ℓ / α) ^ 2 - 1 / 4) / (pseudoSrRadTransf Q (x 1)) ^ 2 -
          (Ω * E) ^ 2 * (pseudoSrRadTransf Q (x 1)) ^ 2) *
          R (pseudoSrRadTransf Q (x 1)) = 0 := by
  have hx1 : 0 < x 1 := mem_srOpen_iff.mp hx
  let rTilde := pseudoSrRadTransf Q
  let f := pseudoSrMetricF Q
  let g := pseudoSrMetricG Q
  let phi : ℝ → ℝ := fun s ↦ R s / Real.sqrt s
  let ψ₀ : ℝ → ℝ := fun r ↦ phi (rTilde r)
  let ψ : ℝ → ℂ := fun r ↦ (ψ₀ r : ℂ)
  have hrT_pos : ∀ {r : ℝ}, 0 < r → 0 < rTilde r := fun {r} hr ↦ by
    change 0 < pseudoSrRadTransf Q r; rw [pseudoSrRadTransf_def]
    exact mul_pos (Real.sqrt_pos.mpr (hQ_pos r hr)) hr
  have hf_eq : ∀ {r : ℝ}, 0 < r → f r = deriv rTilde r ^ 2 := fun {r} hr ↦ by
    have hd := (hasDerivAt_pseudoSrRadTransf (hQ_pos r hr)
      ((hQ_diff.contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by simp))).deriv
    dsimp [f, rTilde]; rw [pseudoSrMetricF_def, hd, mul_pow, Real.sq_sqrt (hQ_pos r hr).le]
  have hg_eq : ∀ {r : ℝ}, 0 < r → g r = rTilde r ^ 2 := fun {r} hr ↦
    (pseudoSrRadTransf_sq (hQ_pos r hr).le).symm
  have hf_pos : 0 < f (x 1) := by rw [hf_eq hx1]; exact sq_pos_of_pos (hrTilde_pos (x 1) hx1)
  have hg_pos : 0 < g (x 1) := by rw [hg_eq hx1]; exact sq_pos_of_pos (hrT_pos hx1)
  have hrT_cd : ContDiffAt ℝ 2 rTilde (x 1) := contDiffAt_pseudoSrRadTransf hQ_pos hQ_diff hx1
  obtain ⟨hrT_ev, _⟩ := contDiffAt_eventually_deriv hrT_cd
  obtain ⟨hQ_ev, hQ'_diff⟩ := contDiffAt_eventually_deriv (hQ_diff.contDiffAt (Ioi_mem_nhds hx1))
  have hf_diff : DifferentiableAt ℝ f (x 1) := by
    rw [show f = fun r ↦ Q r * (1 + deriv Q r / (2 * Q r) * r) ^ 2 from
      funext (pseudoSrMetricF_def Q)]
    exact hQ_ev.self_of_nhds.mul (((differentiableAt_const 1).add ((hQ'_diff.div
      (hQ_ev.self_of_nhds.const_mul 2) (mul_ne_zero two_ne_zero (hQ_pos (x 1) hx1).ne')).mul
      differentiableAt_id)).pow 2)
  have hg_diff : DifferentiableAt ℝ g (x 1) := by
    rw [show g = fun r ↦ Q r * r ^ 2 from funext (pseudoSrMetricG_def Q)]
    exact hQ_ev.self_of_nhds.mul (differentiableAt_id.pow 2)
  have hs0_pos : 0 < rTilde (x 1) := hrT_pos hx1
  have hphi_cd : ContDiffAt ℝ 2 phi (rTilde (x 1)) :=
    hR.div ((Real.contDiffAt_sqrt hs0_pos.ne').of_le le_top) (Real.sqrt_pos.mpr hs0_pos).ne'
  obtain ⟨hphi_ev, hphi'_diff⟩ := contDiffAt_eventually_deriv hphi_cd
  have hψ_cd : ContDiffAt ℝ 2 ψ (x 1) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (x 1) (hphi_cd.comp (x 1) hrT_cd)
  have hkg := kleinGordonOp_pseudoSrMetric_srSepAnsatz E kz m ℓ α Ω hα hx hf_pos hg_pos
    hf_diff hg_diff hψ_cd
  have hprod_ev : (fun r : ℝ ↦ (Real.sqrt (g r / f r) : ℂ) * deriv ψ r) =ᶠ[𝓝 (x 1)]
      fun r ↦ ((rTilde r * deriv phi (rTilde r) : ℝ) : ℂ) := by
    filter_upwards [Ioi_mem_nhds hx1, hrT_ev,
      hrT_cd.continuousAt.eventually hphi_ev] with r hr hrT_d hphi_d
    have hrt'_p : 0 < deriv rTilde r := hrTilde_pos r hr
    have hgf_eq : Real.sqrt (g r / f r) = rTilde r / deriv rTilde r := by
      rw [hg_eq hr, hf_eq hr, ← div_pow, Real.sqrt_sq (div_pos (hrT_pos hr) hrt'_p).le]
    have hd_ψ : deriv ψ r = ((deriv phi (rTilde r) * deriv rTilde r : ℝ) : ℂ) :=
      (HasDerivAt.comp (h₂ := phi) r hphi_d.hasDerivAt hrT_d.hasDerivAt).ofReal_comp.deriv
    rw [hgf_eq, hd_ψ, ← Complex.ofReal_mul]; congr 1; field_simp [hrt'_p.ne']
  have hd_chain : HasDerivAt (fun r : ℝ ↦ ((rTilde r * deriv phi (rTilde r) : ℝ) : ℂ))
      (((deriv rTilde (x 1) * deriv phi (rTilde (x 1)) +
        rTilde (x 1) * (deriv (deriv phi) (rTilde (x 1)) * deriv rTilde (x 1)) : ℝ) : ℂ))
      (x 1) := by
    have hd_s : HasDerivAt (fun s : ℝ ↦ s * deriv phi s)
        (1 * deriv phi (rTilde (x 1)) + rTilde (x 1) * deriv (deriv phi) (rTilde (x 1)))
        (rTilde (x 1)) := (hasDerivAt_id (rTilde (x 1))).mul hphi'_diff.hasDerivAt
    exact (HasDerivAt.comp (h₂ := fun s : ℝ ↦ s * deriv phi s) (x 1) hd_s
      hrT_ev.self_of_nhds.hasDerivAt).ofReal_comp.congr_deriv (by congr 1; ring)
  have hderiv_outer : deriv (fun r : ℝ ↦ (Real.sqrt (g r / f r) : ℂ) * deriv ψ r) (x 1) =
      (((deriv phi (rTilde (x 1)) + rTilde (x 1) * deriv (deriv phi) (rTilde (x 1))) *
        deriv rTilde (x 1) : ℝ) : ℂ) := by
    rw [hprod_ev.deriv_eq, hd_chain.deriv]; congr 1; ring
  have hsqrt_gf : Real.sqrt (g (x 1) * f (x 1)) = rTilde (x 1) * deriv rTilde (x 1) := by
    rw [hg_eq hx1, hf_eq hx1, ← mul_pow,
      Real.sqrt_sq (mul_pos hs0_pos (hrTilde_pos (x 1) hx1)).le]
  have hphi_derivs :
      deriv (deriv phi) (rTilde (x 1)) + (rTilde (x 1))⁻¹ * deriv phi (rTilde (x 1)) =
        (deriv (deriv R) (rTilde (x 1)) + (1 / 4 : ℝ) * R (rTilde (x 1)) / (rTilde (x 1)) ^ 2) /
          Real.sqrt (rTilde (x 1)) := by
    obtain ⟨_, hrad⟩ := radialDivSqrt_derivs hs0_pos hR
    have hd2_phi : deriv (deriv (fun t : ℝ ↦ ((phi t : ℝ) : ℂ))) (rTilde (x 1)) =
        ((deriv (deriv phi) (rTilde (x 1)) : ℝ) : ℂ) := by
      rw [Filter.EventuallyEq.deriv_eq (hphi_ev.mono fun t ht ↦ ht.hasDerivAt.ofReal_comp.deriv)]
      exact hphi'_diff.hasDerivAt.ofReal_comp.deriv
    rw [hd2_phi, hphi_ev.self_of_nhds.hasDerivAt.ofReal_comp.deriv, one_div] at hrad
    norm_cast at hrad
  rw [pseudoSrRadialAnsatz_eq]; simp_rw [← Complex.ofReal_div]
  change kleinGordonOp (pseudoSrInvMetric α Ω f g)
      (fun y ↦ α * Real.sqrt (f (y 1) * g (y 1))) (srSepAnsatz E kz ℓ ψ) x =
      (m : ℂ) ^ 2 * (srPhase E kz ℓ x * ((phi (rTilde (x 1)) : ℝ) : ℂ)) ↔ _
  rw [hkg, hderiv_outer, hsqrt_gf, hg_eq hx1, ← sub_eq_zero]
  have hrt'_c : ((deriv rTilde (x 1) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hrTilde_pos (x 1) hx1).ne'
  have hradial_c : ((rTilde (x 1) * deriv rTilde (x 1) : ℝ) : ℂ)⁻¹ *
      (((deriv phi (rTilde (x 1)) + rTilde (x 1) * deriv (deriv phi) (rTilde (x 1))) *
        deriv rTilde (x 1) : ℝ) : ℂ) =
      (((deriv (deriv R) (rTilde (x 1)) +
        (1 / 4 : ℝ) * R (rTilde (x 1)) / (rTilde (x 1)) ^ 2) /
        Real.sqrt (rTilde (x 1)) : ℝ) : ℂ) := by
    rw [← hphi_derivs]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hs0_pos.ne', hrt'_c]; ring
  have hfac : (((rTilde (x 1) * deriv rTilde (x 1) : ℝ) : ℂ)⁻¹ *
          (((deriv phi (rTilde (x 1)) + rTilde (x 1) * deriv (deriv phi) (rTilde (x 1))) *
            deriv rTilde (x 1) : ℝ) : ℂ) +
          ((srOscLambda E kz m ℓ α Ω - (ℓ / α) ^ 2 / (rTilde (x 1)) ^ 2 -
            (Ω * E) ^ 2 * (rTilde (x 1)) ^ 2 : ℝ) : ℂ) * ((phi (rTilde (x 1)) : ℝ) : ℂ) +
          (m : ℂ) ^ 2 * ((phi (rTilde (x 1)) : ℝ) : ℂ)) * srPhase E kz ℓ x -
        (m : ℂ) ^ 2 * (srPhase E kz ℓ x * ((phi (rTilde (x 1)) : ℝ) : ℂ)) =
      (((deriv (deriv R) (rTilde (x 1)) + (srOscLambda E kz m ℓ α Ω -
          ((ℓ / α) ^ 2 - 1 / 4) / (rTilde (x 1)) ^ 2 -
          (Ω * E) ^ 2 * (rTilde (x 1)) ^ 2) * R (rTilde (x 1))) /
            Real.sqrt (rTilde (x 1)) : ℝ) : ℂ) * srPhase E kz ℓ x := by
    rw [hradial_c]; dsimp [phi]; push_cast; ring
  dsimp only [ψ, ψ₀]; change _ * srPhase E kz ℓ x - _ = 0 ↔ _
  rw [hfac, mul_eq_zero, or_iff_left (srPhase_ne_zero E kz ℓ x), Complex.ofReal_eq_zero,
    div_eq_zero_iff, or_iff_left (Real.sqrt_pos.mpr hs0_pos).ne']

/-- Exact isospectrality witness: every sharp Som–Raychaudhuri radial eigenfunction
`srOscRadialEigenfun |Ω * E| (ℓ / α) nr` lifted via `r̃ = √(Q(r)) * r` solves the pseudo-Gödel
SR-type Klein–Gordon equation at the exact same energy `E = srOscEnergySharp nr ℓ α Ω m kz` and
has unit radial `L²((0, ∞))` norm. -/
theorem pseudoSr_isospectrality_eigenfun (nr : ℕ) (ℓ α Ω m kz : ℝ)
    (hα : α ≠ 0) (hΩ : Ω ≠ 0) (posBranch : Bool)
    {Q : ℝ → ℝ} (hQ_pos : ∀ r > 0, 0 < Q r) (hQ_diff : ContDiffOn ℝ 2 Q (Set.Ioi 0))
    (hrTilde_pos : ∀ r > 0, 0 < deriv (pseudoSrRadTransf Q) r)
    {x : Fin 4 → ℝ} (hx : x ∈ srOpen) :
    let E := srOscEnergySharp nr ℓ α Ω m kz posBranch
    let ω := |Ω * E|
    0 < ω ∧
      (∫ r in Set.Ioi (0 : ℝ), srOscRadialEigenfun ω (ℓ / α) nr r ^ 2 = 1) ∧
      kleinGordonOp (pseudoSrInvMetric α Ω (pseudoSrMetricF Q) (pseudoSrMetricG Q))
          (fun y ↦ α * Real.sqrt (pseudoSrMetricF Q (y 1) * pseudoSrMetricG Q (y 1)))
          (pseudoSrRadialAnsatz E kz ℓ Q (srOscRadialEigenfun ω (ℓ / α) nr)) x =
        (m : ℂ) ^ 2 *
          pseudoSrRadialAnsatz E kz ℓ Q (srOscRadialEigenfun ω (ℓ / α) nr) x := by
  dsimp only
  have hωpos := srOscEnergySharp_freq_pos nr ℓ α hΩ m kz posBranch
  have hs0_pos : 0 < pseudoSrRadTransf Q (x 1) := by
    rw [pseudoSrRadTransf_def]
    exact mul_pos (Real.sqrt_pos.mpr (hQ_pos (x 1) (mem_srOpen_iff.mp hx))) (mem_srOpen_iff.mp hx)
  refine ⟨hωpos, srOscRadialEigenfun_norm_sq_eq_one hωpos (ℓ / α) nr, ?_⟩
  rw [pseudoSr_isospectrality_radODE _ kz m ℓ α Ω hα hx hQ_pos hQ_diff hrTilde_pos
    (contDiffAt_srOscRadialEigenfun _ (ℓ / α) nr hs0_pos)]
  exact (srOscRadialEigenfun_solves_radialODE _ kz m ℓ α Ω _ nr hωpos (sq_abs _)
    (srOscEnergySharp_quantization nr ℓ α Ω m kz posBranch) hs0_pos).1

/-- Collapse of the pseudo-Gödel radial ansatz and metric coefficients to the standard
Som–Raychaudhuri radial ansatz when `Q ≡ 1`. -/
theorem pseudoSrRadialAnsatz_collapse (E kz ℓ : ℝ) (R : ℝ → ℝ) (x : Fin 4 → ℝ) :
    pseudoSrRadTransf (fun _ ↦ 1) (x 1) = x 1 ∧
      pseudoSrMetricF (fun _ ↦ 1) (x 1) = 1 ∧
      pseudoSrMetricG (fun _ ↦ 1) (x 1) = (x 1) ^ 2 ∧
      pseudoSrRadialAnsatz E kz ℓ (fun _ ↦ 1) R x = srRadialAnsatz E kz ℓ R x := by
  have hrT : pseudoSrRadTransf (fun _ ↦ 1) (x 1) = x 1 := by
    rw [pseudoSrRadTransf_def, Real.sqrt_one, one_mul]
  refine ⟨hrT, by rw [pseudoSrMetricF_def]; simp, by rw [pseudoSrMetricG_def, one_mul], ?_⟩
  rw [pseudoSrRadialAnsatz_eq_srRadialAnsatz, hrT, srCoordPt_eta]

end Papers.arxiv_2204_13298

end
