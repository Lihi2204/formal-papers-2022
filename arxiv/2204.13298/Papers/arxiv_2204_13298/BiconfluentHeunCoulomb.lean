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

public import PaperLib.Analysis.QDifference.HeunODE
public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Papers.arxiv_2204_13298.KGOscillator
public import Papers.arxiv_2204_13298.PDMGeneral

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Biconfluent Heun Solutions for PDM Klein–Gordon Coulombic Particles (§4.1 & §4.3)

Formalizes Sections 4.1, 4.3, and §5 Remarks 1 and 3 of O. Mustafa,
*PDM Klein-Gordon particles in Gödel-type Som-Raychaudhuri cosmic string spacetime background*,
`arXiv:2204.13298v1` (`main.tex`, lines 481–570 and 645–703),
under standard Lean axioms.

## Main declarations

* `coulombVecPot`, `coulombScalarPot`, `magPhiPot`, `coulombFourPot`, `pdmCoulombBTilde`,
  `pdmCoulombL2`, `pdmCoulombLambdaTilde`, `pdmCoulombBetaTilde`.
* `pdmKleinGordon_coulomb_iff_radialODE`, `pdmKleinGordon_coulombFourPot_iff_radialODE`,
  `pdmCoulomb_literal_linear_ne_exact`.
* `bheAlpha'`, `bheBeta'`, `bheGamma'`, `bheDelta'`, `bheRadialProfile`, `bhePolyRadialProfile`,
  `bheRadialProfile_solves_ode_of_isBiconfluentHeun`, `bheRadialProfile_solves_fernandez_ode`,
  `isBiconfluentHeunODESolOn_poly_deg_eq`, `isBiconfluentHeunODESolOn_poly_gamma'_eq`,
  `isBiconfluentHeunODESolOn_const_one_iff`, `isBiconfluentHeunODESolOn_const_one_ces_iff`,
  `genLaguerre_eval_solves_isBiconfluentHeunODESolOn`, `integrableOn_bhePolyRadialProfile_sq`,
  `pdmKleinGordon_coulomb_ces_zero_eigenfun`, `pdmKleinGordon_coulomb_ces_zero_witness`.
* `pdmCoulombEnergyLit`, `pdmCoulombEnergySharp`, `pdmCoulombEnergySharp_quantization`,
  `pdmCoulombEnergySharp_freq_pos`, `pdmCoulombEnergyLit_neg_discriminant_counterexample`,
  `pdmCoulombEnergyLit_neg_nonnormalizable_counterexample`,
  `pdmCoulombEnergy_zero_vorticity_non_collapse`.
* `pdmMixedCoulombL2`, `pdmCoulombL2_diag`, `pdmKleinGordon_mixedCoulomb_iff_radialODE`,
  `pdmMixedCoulombEnergyLit`, `pdmMixedCoulombEnergySharp`,
  `pdmMixedCoulombEnergySharp_quantization`,
  `pdmMixedCoulombEnergyLit_neg_discriminant_counterexample`.

## Source correspondence (`main.tex`)

* Eqs. `\eqref{f(r)-Coulomb}`–`\eqref{betas}` (lines 488–516): Coulomb potentials/parameters,
  `pdmKleinGordon_coulomb_iff_radialODE`, and `pdmCoulomb_literal_linear_ne_exact`.
* Eqs. `\eqref{PDM-KG Coulomb psi(r)}`–`\eqref{Fernandez}` (lines 520–570): Ronveaux BHE bridge,
  Fernández link, polynomial termination, `nr = 0` CES equivalence, Laguerre limit, `L²`
  integrability, and 4D PDM-KG ground-state eigenfunction.
* Eq. `\eqref{PDM-KG Coulomb E}` & §5 Remark 1 (lines 539–557, 820–831): `pdmCoulombEnergyLit`,
  `pdmCoulombEnergySharp`, Erratum #4b disproofs, and zero-vorticity non-collapse.
* §4.3 Eqs. `\eqref{KG-Coulomb 1}`–`\eqref{Coulomb 1 energy}` & §5 Remark 3 (lines 648–702,
  840–845): `pdmMixedCoulomb*`.

## Formalization Notes

* **Erratum #4** (`Eq. \eqref{KG-Coulomb}`, lines 499–502): literal linear term
  `-2 E Ω (Ω β₁ + \tilde{B}) r` differs from the exact `-2 E Ω (Ω β₁ - \tilde{B}) r`
  (`pdmCoulomb_literal_linear_ne_exact`).
* **Erratum #4b** (`Eqs. \eqref{PDM-KG parameters}`, `\eqref{PDM-KG Coulomb E}`,
  `\eqref{KG-Coulomb 1}`–`\eqref{Coulomb 1 energy}`, lines 528–543, 654–696): the `+ \tilde{B}`
  error introduces `-4 Ω β₁ \tilde{B}` inside the energy discriminant (negative, e.g. `-2 < 0`,
  at `β₁ = β₂ = \tilde{B} = 1`), and `\tilde{\omega} = Ω E` makes negative-energy modes
  non-normalizable. Using `±(Ω β₁ - \tilde{B})` and `\tilde{\omega} = |Ω E| > 0` fixes both.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_13298

open Filter MeasureTheory Polynomial Set
open scoped Topology

/-! ### 1. Coulombic Potentials and Spectral Parameters (§4.1 Eqs. (28)–(32)) -/

/-- Lorentz 4-vector Coulomb potential `V(r) = β₁ / r`. -/
def coulombVecPot (β₁ r : ℝ) : ℝ := β₁ / r
/-- Definitional unfolding of `coulombVecPot`. -/
theorem coulombVecPot_def (β₁ r : ℝ) : coulombVecPot β₁ r = β₁ / r := by rfl

/-- Lorentz scalar Coulomb potential `S(r) = β₂ / r`. -/
def coulombScalarPot (β₂ r : ℝ) : ℝ := β₂ / r
/-- Definitional unfolding of `coulombScalarPot`. -/
theorem coulombScalarPot_def (β₂ r : ℝ) : coulombScalarPot β₂ r = β₂ / r := by rfl

/-- Azimuthal magnetic vector potential component `A_φ(r) = B₀ r / 2`. -/
def magPhiPot (B₀ r : ℝ) : ℝ := B₀ * r / 2
/-- Definitional unfolding of `magPhiPot`. -/
theorem magPhiPot_def (B₀ r : ℝ) : magPhiPot B₀ r = B₀ * r / 2 := by rfl

/-- Electromagnetic 4-vector potential `A_μ` with `e A₀ = β₁ / r`, `A₁ = 0`, `A₂ = B₀ r / 2`,
`A₃ = 0`. -/
def coulombFourPot (e β₁ B₀ : ℝ) : Fin 4 → (Fin 4 → ℝ) → ℝ := fun μ y ↦
  match μ with | 0 => coulombVecPot β₁ (y 1) / e | 1 => 0 | 2 => magPhiPot B₀ (y 1) | 3 => 0

/-- Definitional unfolding of `coulombFourPot`. -/
theorem coulombFourPot_def (e β₁ B₀ : ℝ) (μ : Fin 4) (y : Fin 4 → ℝ) :
    coulombFourPot e β₁ B₀ μ y = match μ with
      | 0 => coulombVecPot β₁ (y 1) / e | 1 => 0 | 2 => magPhiPot B₀ (y 1) | 3 => 0 := by rfl

/-- Temporal component of `coulombFourPot`. -/
@[simp] theorem coulombFourPot_zero (e β₁ B₀ : ℝ) (y : Fin 4 → ℝ) :
    coulombFourPot e β₁ B₀ 0 y = coulombVecPot β₁ (y 1) / e := by rfl
/-- Radial component of `coulombFourPot`. -/
@[simp] theorem coulombFourPot_one (e β₁ B₀ : ℝ) (y : Fin 4 → ℝ) :
    coulombFourPot e β₁ B₀ 1 y = 0 := by rfl
/-- Azimuthal component of `coulombFourPot`. -/
@[simp] theorem coulombFourPot_two (e β₁ B₀ : ℝ) (y : Fin 4 → ℝ) :
    coulombFourPot e β₁ B₀ 2 y = magPhiPot B₀ (y 1) := by rfl
/-- Axial component of `coulombFourPot`. -/
@[simp] theorem coulombFourPot_three (e β₁ B₀ : ℝ) (y : Fin 4 → ℝ) :
    coulombFourPot e β₁ B₀ 3 y = 0 := by rfl

/-- Reduced magnetic field parameter `\tilde{B} = e B₀ / (2 α)`. -/
def pdmCoulombBTilde (e B₀ α : ℝ) : ℝ := e * B₀ / (2 * α)
/-- Definitional unfolding of `pdmCoulombBTilde`. -/
theorem pdmCoulombBTilde_def (e B₀ α : ℝ) : pdmCoulombBTilde e B₀ α = e * B₀ / (2 * α) := by rfl

/-- Effective centrifugal parameter `\mathcal{L}² = (ℓ / α)² - β₁² + β₂²`. -/
def pdmCoulombL2 (ℓ α β₁ β₂ : ℝ) : ℝ := (ℓ / α) ^ 2 - β₁ ^ 2 + β₂ ^ 2
/-- Definitional unfolding of `pdmCoulombL2`. -/
theorem pdmCoulombL2_def (ℓ α β₁ β₂ : ℝ) :
    pdmCoulombL2 ℓ α β₁ β₂ = (ℓ / α) ^ 2 - β₁ ^ 2 + β₂ ^ 2 := by rfl

/-- Effective constant radial eigenvalue parameter `\tilde{\lambda}` (`Eq. \eqref{lambdat}`). -/
def pdmCoulombLambdaTilde (E kz m lTilde Ω β β₁ BTilde : ℝ) : ℝ :=
  E ^ 2 - kz ^ 2 - m ^ 2 - BTilde ^ 2 - Ω ^ 2 * β₁ ^ 2 - β ^ 2 -
    2 * lTilde * Ω * E + 2 * Ω * BTilde * β₁
/-- Definitional unfolding of `pdmCoulombLambdaTilde`. -/
theorem pdmCoulombLambdaTilde_def (E kz m lTilde Ω β β₁ BTilde : ℝ) :
    pdmCoulombLambdaTilde E kz m lTilde Ω β β₁ BTilde =
      E ^ 2 - kz ^ 2 - m ^ 2 - BTilde ^ 2 - Ω ^ 2 * β₁ ^ 2 - β ^ 2 -
        2 * lTilde * Ω * E + 2 * Ω * BTilde * β₁ := by rfl

/-- Effective Coulombic `1/r` coefficient `\tilde{\beta}` (`Eq. \eqref{betas}`). -/
def pdmCoulombBetaTilde (E m lTilde Ω β β₁ β₂ BTilde : ℝ) : ℝ :=
  -β - 2 * m * β₂ + 2 * E * β₁ + 2 * lTilde * BTilde - 2 * lTilde * Ω * β₁
/-- Definitional unfolding of `pdmCoulombBetaTilde`. -/
theorem pdmCoulombBetaTilde_def (E m lTilde Ω β β₁ β₂ BTilde : ℝ) :
    pdmCoulombBetaTilde E m lTilde Ω β β₁ β₂ BTilde =
      -β - 2 * m * β₂ + 2 * E * β₁ + 2 * lTilde * BTilde - 2 * lTilde * Ω * β₁ := by rfl

/-! ### 2. 4D PDM-KG Separation to Radial ODE and Erratum #4 (§4.1 Eq. (30)) -/

/-- Exact separation equivalence for the 4D covariant PDM Klein–Gordon equation with
`f(r) = exp(4 β r)`, `V(r) = β₁ / r`, `S(r) = β₂ / r`, and `A_φ(r) = B₀ r / 2` on `srOpen`,
yielding linear term `-2 E Ω (Ω β₁ - \tilde{B}) r`. -/
theorem pdmKleinGordon_coulomb_iff_radialODE
    {α Ω e ℓ kz E m β β₁ β₂ B₀ : ℝ} (hα : α ≠ 0)
    {A : Fin 4 → (Fin 4 → ℝ) → ℝ} {R : ℝ → ℝ} {x : Fin 4 → ℝ} (hx : x ∈ srOpen)
    (hA0 : ∀ y ∈ srChart, e * A 0 y = coulombVecPot β₁ (y 1))
    (hA1 : ∀ y ∈ srChart, A 1 y = 0)
    (hA2 : ∀ y ∈ srChart, A 2 y = magPhiPot B₀ (y 1))
    (hA3 : ∀ y ∈ srChart, A 3 y = 0)
    (hR : ContDiffAt ℝ 2 R (x 1)) :
    pdmKleinGordonOp (srInvMetric α Ω) (fun y ↦ α * y 1) e A
        (fun t ↦ Real.exp (4 * β * t)) 1 (-1) (pdmRadialAnsatz ℓ kz E R) x =
        (((m + coulombScalarPot β₂ (x 1)) ^ 2 : ℝ) : ℂ) * pdmRadialAnsatz ℓ kz E R x ↔
      deriv (deriv R) (x 1) +
        (-(pdmCoulombL2 ℓ α β₁ β₂ - 1 / 4) / (x 1) ^ 2 - (Ω * E) ^ 2 * (x 1) ^ 2 -
          2 * E * Ω * (Ω * β₁ - pdmCoulombBTilde e B₀ α) * x 1 +
          pdmCoulombBetaTilde E m (ℓ / α) Ω β β₁ β₂ (pdmCoulombBTilde e B₀ α) / x 1 +
          pdmCoulombLambdaTilde E kz m (ℓ / α) Ω β β₁ (pdmCoulombBTilde e B₀ α)) *
          R (x 1) = 0 := by
  have hr : 0 < x 1 := mem_srOpen_iff.mp hx
  have hV : DifferentiableAt ℝ (coulombVecPot β₁) (x 1) :=
    (differentiableAt_const β₁).div differentiableAt_id hr.ne'
  have hAφ : DifferentiableAt ℝ (magPhiPot B₀) (x 1) :=
    (differentiableAt_id.const_mul B₀).div_const 2
  have hf : ContDiffAt ℝ 2 (fun t ↦ Real.exp (4 * β * t)) (x 1) :=
    ((Real.contDiff_exp.comp ((contDiff_const (c := 4 * β)).mul contDiff_id)).contDiffAt).of_le
      le_top
  rw [pdmKleinGordon_sep_iff_radialEq hα hx hV hAφ hA0 hA1 hA2 hA3 hf (Real.exp_pos _) hR,
    pdmEffPotential_exp_four_mul β hr]
  have hid :
      1 / (4 * (x 1) ^ 2) + (E + coulombVecPot β₁ (x 1)) ^ 2 -
          (Ω * x 1 * (E + coulombVecPot β₁ (x 1)) +
            (ℓ - e * magPhiPot B₀ (x 1)) / (α * x 1)) ^ 2 -
          (β ^ 2 + β / x 1) - kz ^ 2 - (m + coulombScalarPot β₂ (x 1)) ^ 2 =
        -(pdmCoulombL2 ℓ α β₁ β₂ - 1 / 4) / (x 1) ^ 2 - (Ω * E) ^ 2 * (x 1) ^ 2 -
          2 * E * Ω * (Ω * β₁ - pdmCoulombBTilde e B₀ α) * x 1 +
          pdmCoulombBetaTilde E m (ℓ / α) Ω β β₁ β₂ (pdmCoulombBTilde e B₀ α) / x 1 +
          pdmCoulombLambdaTilde E kz m (ℓ / α) Ω β β₁ (pdmCoulombBTilde e B₀ α) := by
    rw [coulombVecPot_def, coulombScalarPot_def, magPhiPot_def, pdmCoulombBTilde_def,
      pdmCoulombL2_def, pdmCoulombBetaTilde_def, pdmCoulombLambdaTilde_def]
    field_simp [hα, hr.ne']; ring
  rw [hid]

/-- Specialization of `pdmKleinGordon_coulomb_iff_radialODE` to `coulombFourPot e β₁ B₀` for
`e ≠ 0`. -/
theorem pdmKleinGordon_coulombFourPot_iff_radialODE
    {α Ω e ℓ kz E m β β₁ β₂ B₀ : ℝ} (hα : α ≠ 0) (he : e ≠ 0)
    {R : ℝ → ℝ} {x : Fin 4 → ℝ} (hx : x ∈ srOpen) (hR : ContDiffAt ℝ 2 R (x 1)) :
    pdmKleinGordonOp (srInvMetric α Ω) (fun y ↦ α * y 1) e (coulombFourPot e β₁ B₀)
        (fun t ↦ Real.exp (4 * β * t)) 1 (-1) (pdmRadialAnsatz ℓ kz E R) x =
        (((m + coulombScalarPot β₂ (x 1)) ^ 2 : ℝ) : ℂ) * pdmRadialAnsatz ℓ kz E R x ↔
      deriv (deriv R) (x 1) +
        (-(pdmCoulombL2 ℓ α β₁ β₂ - 1 / 4) / (x 1) ^ 2 - (Ω * E) ^ 2 * (x 1) ^ 2 -
          2 * E * Ω * (Ω * β₁ - pdmCoulombBTilde e B₀ α) * x 1 +
          pdmCoulombBetaTilde E m (ℓ / α) Ω β β₁ β₂ (pdmCoulombBTilde e B₀ α) / x 1 +
          pdmCoulombLambdaTilde E kz m (ℓ / α) Ω β β₁ (pdmCoulombBTilde e B₀ α)) *
          R (x 1) = 0 :=
  pdmKleinGordon_coulomb_iff_radialODE hα hx
    (fun y _ ↦ by simp [mul_div_cancel₀ _ he]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) hR

/-- **Erratum #4 Disproof (`Eq. \eqref{KG-Coulomb}`)**: literal `-2 E Ω (Ω β₁ + \tilde{B}) r`
differs from exact `-2 E Ω (Ω β₁ - \tilde{B}) r` whenever `E, Ω, \tilde{B}, r ≠ 0`. At `x =`
`srCoordPt 0 1 0 0 ∈ srOpen` with `R ≡ 1`, `α=Ω=E=β₁=m=1, e=2, B₀=1, β₂=β=ℓ=0, kz=3/2`,
`R ≡ 1` solves the exact 4D PDM-KG PDE while the literal Eq. (30) LHS evaluates to `-4`. -/
theorem pdmCoulomb_literal_linear_ne_exact :
    (∀ {E Ω β₁ BTilde r : ℝ}, E ≠ 0 → Ω ≠ 0 → BTilde ≠ 0 → r ≠ 0 →
      -(2 * E * Ω * (Ω * β₁ + BTilde) * r) ≠ -(2 * E * Ω * (Ω * β₁ - BTilde) * r)) ∧
    (let x := srCoordPt 0 1 0 0
     let R : ℝ → ℝ := fun _ ↦ 1
     let BTilde := pdmCoulombBTilde 2 1 1
     x ∈ srOpen ∧
     pdmKleinGordonOp (srInvMetric 1 1) (fun y ↦ 1 * y 1) 2 (coulombFourPot 2 1 1)
         (fun t ↦ Real.exp (4 * 0 * t)) 1 (-1) (pdmRadialAnsatz 0 (3 / 2) 1 R) x =
       (((1 + coulombScalarPot 0 (x 1)) ^ 2 : ℝ) : ℂ) * pdmRadialAnsatz 0 (3 / 2) 1 R x ∧
     deriv (deriv R) (x 1) +
       (-(pdmCoulombL2 0 1 1 0 - 1 / 4) / (x 1) ^ 2 - (1 * 1) ^ 2 * (x 1) ^ 2 -
         2 * 1 * 1 * (1 * 1 + BTilde) * x 1 +
         pdmCoulombBetaTilde 1 1 (0 / 1) 1 0 1 0 BTilde / x 1 +
         pdmCoulombLambdaTilde 1 (3 / 2) 1 (0 / 1) 1 0 1 BTilde) * R (x 1) = -4) := by
  refine ⟨fun {E Ω β₁ BTilde r} hE hΩ hB hr heq ↦ ?_, by simp, ?_, ?_⟩
  · have hdiff : -4 * E * Ω * BTilde * r = 0 := by linear_combination heq
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by norm_num) hE) hΩ) hB) hr) hdiff
  · rw [pdmKleinGordon_coulombFourPot_iff_radialODE one_ne_zero two_ne_zero (by simp)
      contDiffAt_const]
    simp [srCoordPt_one, pdmCoulombL2_def, pdmCoulombBTilde_def, pdmCoulombBetaTilde_def,
      pdmCoulombLambdaTilde_def]; norm_num
  · simp [srCoordPt_one, pdmCoulombL2_def, pdmCoulombBTilde_def, pdmCoulombBetaTilde_def,
      pdmCoulombLambdaTilde_def]; norm_num

/-! ### 3. Biconfluent Heun Bridge, Polynomial Termination, and `L²` Integrability -/

/-- Ronveaux biconfluent Heun parameter `α' = 2 |L|`. -/
def bheAlpha' (L : ℝ) : ℝ := 2 * |L|
/-- Definitional unfolding of `bheAlpha'`. -/
theorem bheAlpha'_def (L : ℝ) : bheAlpha' L = 2 * |L| := by rfl

/-- Ronveaux biconfluent Heun parameter `β' = 2 σ / √ω`. -/
def bheBeta' (σ ω : ℝ) : ℝ := 2 * σ / Real.sqrt ω
/-- Definitional unfolding of `bheBeta'`. -/
theorem bheBeta'_def (σ ω : ℝ) : bheBeta' σ ω = 2 * σ / Real.sqrt ω := by rfl

/-- Ronveaux biconfluent Heun parameter `γ' = (λ + σ²) / ω`. -/
def bheGamma' (lam σ ω : ℝ) : ℝ := (lam + σ ^ 2) / ω
/-- Definitional unfolding of `bheGamma'`. -/
theorem bheGamma'_def (lam σ ω : ℝ) : bheGamma' lam σ ω = (lam + σ ^ 2) / ω := by rfl

/-- Ronveaux biconfluent Heun parameter `δ' = -2 \tilde{\beta} / √ω`. -/
def bheDelta' (betaTilde ω : ℝ) : ℝ := -(2 * betaTilde / Real.sqrt ω)
/-- Definitional unfolding of `bheDelta'`. -/
theorem bheDelta'_def (betaTilde ω : ℝ) :
    bheDelta' betaTilde ω = -(2 * betaTilde / Real.sqrt ω) := by rfl

/-- Complexified radial profile `r ^ (|L| + 1/2) * exp(-(ω r² / 2 + σ r)) * y(√(2 ω) r)`. -/
def bheRadialProfile (L ω σ : ℝ) (y : ℂ → ℂ) (r : ℂ) : ℂ :=
  r ^ ((|L| + 1 / 2 : ℝ) : ℂ) * Complex.exp (-((ω : ℂ) * r ^ 2 / 2 + (σ : ℂ) * r)) *
    y ((Real.sqrt (2 * ω) : ℂ) * r)

/-- Definitional unfolding of `bheRadialProfile`. -/
theorem bheRadialProfile_def (L ω σ : ℝ) (y : ℂ → ℂ) (r : ℂ) :
    bheRadialProfile L ω σ y r =
      r ^ ((|L| + 1 / 2 : ℝ) : ℂ) * Complex.exp (-((ω : ℂ) * r ^ 2 / 2 + (σ : ℂ) * r)) *
        y ((Real.sqrt (2 * ω) : ℂ) * r) := by rfl

/-- Real polynomial-Ansatz radial profile `r ^ (|L| + 1/2) * exp(-(ω/2) r² - σ r) * P(√ω r)`.
-/
def bhePolyRadialProfile (L ω σ : ℝ) (P : ℝ[X]) (r : ℝ) : ℝ :=
  r ^ (|L| + 1 / 2) * Real.exp (-(ω / 2) * r ^ 2 - σ * r) * P.eval (Real.sqrt ω * r)

/-- Definitional unfolding of `bhePolyRadialProfile`. -/
theorem bhePolyRadialProfile_def (L ω σ : ℝ) (P : ℝ[X]) (r : ℝ) :
    bhePolyRadialProfile L ω σ P r =
      r ^ (|L| + 1 / 2) * Real.exp (-(ω / 2) * r ^ 2 - σ * r) *
        P.eval (Real.sqrt ω * r) := by rfl

private lemma isOpen_re_pos : IsOpen {z : ℂ | 0 < z.re} :=
  isOpen_lt continuous_const Complex.continuous_re

private lemma bheRadialProfile_solves_complex_ode_on
    {α' β' γ' δ' L ω σ : ℝ} (hω : 0 < ω)
    (hα' : α' = 2 * |L|) (hβ' : β' = 2 * σ / Real.sqrt ω)
    {y : ℂ → ℂ}
    (hy : ODE.IsBiconfluentHeunODESolOn
      (-(((γ' - α' - 2) / 2 : ℝ) : ℂ)) ((1 + α' : ℝ) : ℂ)
      ((β' / Real.sqrt 2 : ℝ) : ℂ)
      (-(((δ' + (1 + α') * β') / (2 * Real.sqrt 2) : ℝ) : ℂ))
      y {z : ℂ | 0 < z.re}) :
    let lam : ℝ := ω * γ' - σ ^ 2
    let betaTilde : ℝ := -(Real.sqrt ω * δ' / 2)
    ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1) (fun _ ↦ 0)
      (fun z ↦ -(((L ^ 2 - 1 / 4 : ℝ) : ℂ) / z ^ 2) - (ω : ℂ) ^ 2 * z ^ 2 -
        2 * (ω : ℂ) * (σ : ℂ) * z + (betaTilde : ℂ) / z + (lam : ℂ))
      (bheRadialProfile L ω σ y) {z : ℂ | 0 < z.re} := by
  intro lam betaTilde z hz
  have hz_pos : 0 < z.re := hz
  have hz_ne : z ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hz_pos; exact lt_irrefl 0 hz_pos
  have hc_pos : 0 < Real.sqrt (2 * ω) := Real.sqrt_pos.mpr (by positivity)
  set c : ℂ := (Real.sqrt (2 * ω) : ℂ)
  set ν : ℂ := ((|L| + 1 / 2 : ℝ) : ℂ)
  let PE : ℂ → ℂ := fun w ↦ w ^ ν * Complex.exp (-((ω : ℂ) * w ^ 2 / 2 + (σ : ℂ) * w))
  let u : ℂ → ℂ := fun w ↦ ν / w - ((ω : ℂ) * w + (σ : ℂ))
  have hPE_deriv : ∀ {w : ℂ}, 0 < w.re → HasDerivAt PE (u w * PE w) w := by
    intro w hw
    have hw0 : w ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hw; exact lt_irrefl 0 hw
    have hpow : HasDerivAt (fun t : ℂ ↦ t ^ ν) ((ν / w) * w ^ ν) w := by
      refine (Complex.hasStrictDerivAt_cpow_const
        (Complex.mem_slitPlane_iff.mpr (Or.inl hw))).hasDerivAt.congr_deriv ?_
      rw [Complex.cpow_sub _ _ hw0, Complex.cpow_one]; ring
    have hexp : HasDerivAt (fun t : ℂ ↦ -((ω : ℂ) * t ^ 2 / 2 + (σ : ℂ) * t))
        (-((ω : ℂ) * w + (σ : ℂ))) w := by
      have hp : HasDerivAt (fun t : ℂ ↦ t ^ 2) (2 * w) w := by
        simpa using hasDerivAt_pow 2 w
      refine (((hp.const_mul (ω : ℂ)).div_const 2).add
        (by simpa using (hasDerivAt_id w).const_mul (σ : ℂ))).neg.congr_deriv ?_; ring
    refine (hpow.mul hexp.cexp).congr_deriv ?_; dsimp only [PE, u]; ring
  have hPE_ev : deriv PE =ᶠ[𝓝 z] fun w ↦ u w * PE w := by
    filter_upwards [isOpen_re_pos.mem_nhds hz_pos] with w hw; exact (hPE_deriv hw).deriv
  have hu_deriv : HasDerivAt u (-ν / z ^ 2 - (ω : ℂ)) z := by
    have h1 : HasDerivAt (fun w : ℂ ↦ ν / w) (-ν / z ^ 2) z := by
      simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv hz_ne).const_mul ν
    have h2 : HasDerivAt (fun w : ℂ ↦ (ω : ℂ) * w + (σ : ℂ)) (ω : ℂ) z := by
      simpa using ((hasDerivAt_id z).const_mul (ω : ℂ)).add_const (σ : ℂ)
    exact h1.sub h2
  have hPE_d2 : HasDerivAt (deriv PE) (((-ν / z ^ 2 - (ω : ℂ)) + u z ^ 2) * PE z) z :=
    ((hu_deriv.mul (hPE_deriv hz_pos)).congr_of_eventuallyEq hPE_ev).congr_deriv (by ring)
  have hY_deriv : ∀ {w : ℂ}, 0 < w.re →
      HasDerivAt (fun t : ℂ ↦ y (c * t)) (c * deriv y (c * w)) w := by
    intro w hw
    have hre : 0 < (c * w).re := by simpa [c, Complex.mul_re] using mul_pos hc_pos hw
    have hy1 := (hy (c * w)
      ⟨hre, fun h ↦ by rw [h, Complex.zero_re] at hre; exact lt_irrefl 0 hre⟩).1
    exact (hy1.hasDerivAt.comp w (by simpa using (hasDerivAt_id w).const_mul c)).congr_deriv
      (mul_comm _ _)
  have hY_ev : deriv (fun t : ℂ ↦ y (c * t)) =ᶠ[𝓝 z] fun w ↦ c * deriv y (c * w) := by
    filter_upwards [isOpen_re_pos.mem_nhds hz_pos] with w hw; exact (hY_deriv hw).deriv
  have hcz_re : 0 < (c * z).re := by simpa [c, Complex.mul_re] using mul_pos hc_pos hz_pos
  obtain ⟨_, hy2, hyode⟩ :=
    hy (c * z) ⟨hcz_re, fun h ↦ by rw [h, Complex.zero_re] at hcz_re; exact lt_irrefl 0 hcz_re⟩
  have hY_d2 : HasDerivAt (deriv (fun t : ℂ ↦ y (c * t))) (c ^ 2 * deriv (deriv y) (c * z)) z :=
    ((hy2.hasDerivAt.comp z (by simpa using (hasDerivAt_id z).const_mul c)).const_mul
      c).congr_of_eventuallyEq hY_ev |>.congr_deriv (by ring)
  have hR_deriv : ∀ {w : ℂ}, 0 < w.re → HasDerivAt (bheRadialProfile L ω σ y)
      (u w * PE w * y (c * w) + PE w * (c * deriv y (c * w))) w := fun hw ↦
    (hPE_deriv hw).mul (hY_deriv hw)
  have hR_ev : deriv (bheRadialProfile L ω σ y) =ᶠ[𝓝 z]
      fun w ↦ deriv PE w * y (c * w) + PE w * deriv (fun t ↦ y (c * t)) w := by
    filter_upwards [isOpen_re_pos.mem_nhds hz_pos] with w hw
    rw [(hR_deriv hw).deriv, (hPE_deriv hw).deriv, (hY_deriv hw).deriv]
  have hR_d2 : HasDerivAt (deriv (bheRadialProfile L ω σ y))
      ((((-ν / z ^ 2 - (ω : ℂ)) + u z ^ 2) * PE z) * y (c * z) +
        2 * (u z * PE z) * (c * deriv y (c * z)) +
        PE z * (c ^ 2 * deriv (deriv y) (c * z))) z := by
    refine ((hPE_d2.mul (hY_deriv hz_pos)).add
      ((hPE_deriv hz_pos).mul hY_d2)).congr_of_eventuallyEq hR_ev |>.congr_deriv ?_
    rw [(hPE_deriv hz_pos).deriv, (hY_deriv hz_pos).deriv]; ring
  refine ⟨(hR_deriv hz_pos).differentiableAt, hR_d2.differentiableAt, ?_⟩
  rw [(hR_deriv hz_pos).deriv, hR_d2.deriv]
  have hc2 : c ^ 2 = (2 * ω : ℂ) := by dsimp [c]; norm_cast; exact Real.sq_sqrt (by positivity)
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hsqω : (Real.sqrt ω : ℂ) ^ 2 = (ω : ℂ) := by norm_cast; exact Real.sq_sqrt hω.le
  have hsq2_3 : (Real.sqrt 2 : ℂ) ^ 3 = 2 * (Real.sqrt 2 : ℂ) := by rw [pow_succ, hsq2]
  have hsqω_3 : (Real.sqrt ω : ℂ) ^ 3 = (ω : ℂ) * (Real.sqrt ω : ℂ) := by rw [pow_succ, hsqω]
  have hL2 : ((|L| : ℝ) : ℂ) ^ 2 = (L : ℂ) ^ 2 := by exact_mod_cast sq_abs L
  have hc_eq : c = (Real.sqrt 2 : ℂ) * (Real.sqrt ω : ℂ) := by
    dsimp [c]; rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num)]
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hsqrtω_ne : (Real.sqrt ω : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hω).ne'
  have hωc_ne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  have hPE_cancel : PE z * (c ^ 2 * (1 * deriv (deriv y) (c * z) +
      (-(c * z) - ((β' / Real.sqrt 2 : ℝ) : ℂ) + ((1 + α' : ℝ) : ℂ) / (c * z)) *
        deriv y (c * z) + (-(-(((γ' - α' - 2) / 2 : ℝ) : ℂ)) +
      (-(((δ' + (1 + α') * β') / (2 * Real.sqrt 2) : ℝ) : ℂ)) / (c * z)) * y (c * z))) = 0 := by
    dsimp only at hyode; rw [hyode, mul_zero, mul_zero]
  have hbig :
      1 * ((((-ν / z ^ 2 - (ω : ℂ)) + u z ^ 2) * PE z) * y (c * z) +
            2 * (u z * PE z) * (c * deriv y (c * z)) + PE z * (c ^ 2 * deriv (deriv y) (c * z))) +
        0 * (u z * PE z * y (c * z) + PE z * (c * deriv y (c * z))) +
        (-(((L ^ 2 - 1 / 4 : ℝ) : ℂ) / z ^ 2) - (ω : ℂ) ^ 2 * z ^ 2 -
          2 * (ω : ℂ) * (σ : ℂ) * z + (betaTilde : ℂ) / z + (lam : ℂ)) * (PE z * y (c * z)) =
      PE z * (c ^ 2 * (1 * deriv (deriv y) (c * z) +
        (-(c * z) - ((β' / Real.sqrt 2 : ℝ) : ℂ) + ((1 + α' : ℝ) : ℂ) / (c * z)) *
          deriv y (c * z) + (-(-(((γ' - α' - 2) / 2 : ℝ) : ℂ)) +
        (-(((δ' + (1 + α') * β') / (2 * Real.sqrt 2) : ℝ) : ℂ)) / (c * z)) * y (c * z))) := by
    dsimp only [lam, betaTilde]; rw [hα', hβ']; simp only [u, ν]; push_cast
    rw [hc2, hc_eq]; field_simp [hz_ne, hsqrt2_ne, hsqrtω_ne, hωc_ne]
    ring_nf; rw [hsq2, hsq2_3, hsqω, hsqω_3, hL2]; ring
  change 1 * ((((-ν / z ^ 2 - (ω : ℂ)) + u z ^ 2) * PE z) * y (c * z) +
      2 * (u z * PE z) * (c * deriv y (c * z)) + PE z * (c ^ 2 * deriv (deriv y) (c * z))) +
    0 * (u z * PE z * y (c * z) + PE z * (c * deriv y (c * z))) +
    (-(((L ^ 2 - 1 / 4 : ℝ) : ℂ) / z ^ 2) - (ω : ℂ) ^ 2 * z ^ 2 -
      2 * (ω : ℂ) * (σ : ℂ) * z + (betaTilde : ℂ) / z + (lam : ℂ)) * (PE z * y (c * z)) = 0
  rw [hbig, hPE_cancel]

/-- Pointwise radial ODE bridge on `(0, ∞)`: if `0 < ω`, `α' = 2 |L|`, `β' = 2 σ / √ω`, and `y`
solves `ODE.IsBiconfluentHeunODESolOn` on `{z | 0 < z.re}`, then for `r > 0`,
`bheRadialProfile L ω σ y (r : ℂ)` solves the complexified radial ODE with
`lam = ω * γ' - σ²` and `betaTilde = -(√ω * δ' / 2)`. -/
theorem bheRadialProfile_solves_ode_of_isBiconfluentHeun
    {α' β' γ' δ' L ω σ : ℝ} (hω : 0 < ω)
    (hα' : α' = 2 * |L|) (hβ' : β' = 2 * σ / Real.sqrt ω)
    {y : ℂ → ℂ}
    (hy : ODE.IsBiconfluentHeunODESolOn
      (-(((γ' - α' - 2) / 2 : ℝ) : ℂ)) ((1 + α' : ℝ) : ℂ)
      ((β' / Real.sqrt 2 : ℝ) : ℂ)
      (-(((δ' + (1 + α') * β') / (2 * Real.sqrt 2) : ℝ) : ℂ))
      y {z : ℂ | 0 < z.re})
    {r : ℝ} (hr : 0 < r) :
    let lam : ℝ := ω * γ' - σ ^ 2
    let betaTilde : ℝ := -(Real.sqrt ω * δ' / 2)
    DifferentiableAt ℂ (bheRadialProfile L ω σ y) (r : ℂ) ∧
      DifferentiableAt ℂ (deriv (bheRadialProfile L ω σ y)) (r : ℂ) ∧
      deriv (deriv (bheRadialProfile L ω σ y)) (r : ℂ) +
        (-(((L ^ 2 - 1 / 4 : ℝ) : ℂ) / (r : ℂ) ^ 2) - (ω : ℂ) ^ 2 * (r : ℂ) ^ 2 -
          2 * (ω : ℂ) * (σ : ℂ) * (r : ℂ) + (betaTilde : ℂ) / (r : ℂ) + (lam : ℂ)) *
          bheRadialProfile L ω σ y (r : ℂ) = 0 := by
  obtain ⟨hd1, hd2, heq⟩ :=
    bheRadialProfile_solves_complex_ode_on hω hα' hβ' hy (r : ℂ) (by simpa using hr)
  refine ⟨hd1, hd2, ?_⟩; dsimp only at heq ⊢; simpa using heq

/-- Bridge to Fernández (`Eq. \eqref{Fernandez}`): for `0 < A`, setting `ω = √A` and
`σ = B / (2 √A)`, any solution `y` of BHE on `{z | 0 < z.re}` yields a solution of
`R'' + (-(L² - 1/4)/r² - A r² - B r + C/r + E_F) R = 0` for `r > 0`. -/
theorem bheRadialProfile_solves_fernandez_ode
    {L A B C E_F : ℝ} (hA : 0 < A) {y : ℂ → ℂ}
    (hy :
      let ω := Real.sqrt A; let σ := B / (2 * ω)
      let α' := bheAlpha' L; let β' := bheBeta' σ ω
      let γ' := bheGamma' E_F σ ω; let δ' := bheDelta' C ω
      ODE.IsBiconfluentHeunODESolOn
        (-(((γ' - α' - 2) / 2 : ℝ) : ℂ)) ((1 + α' : ℝ) : ℂ)
        ((β' / Real.sqrt 2 : ℝ) : ℂ)
        (-(((δ' + (1 + α') * β') / (2 * Real.sqrt 2) : ℝ) : ℂ))
        y {z : ℂ | 0 < z.re})
    {r : ℝ} (hr : 0 < r) :
    let R := bheRadialProfile L (Real.sqrt A) (B / (2 * Real.sqrt A)) y
    deriv (deriv R) (r : ℂ) +
      (-(((L ^ 2 - 1 / 4 : ℝ) : ℂ) / (r : ℂ) ^ 2) - (A : ℂ) * (r : ℂ) ^ 2 -
        (B : ℂ) * (r : ℂ) + (C : ℂ) / (r : ℂ) + (E_F : ℂ)) * R (r : ℂ) = 0 := by
  have hωpos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hsqrtω : Real.sqrt (Real.sqrt A) ≠ 0 := (Real.sqrt_pos.mpr hωpos).ne'
  obtain ⟨_, _, heq⟩ := bheRadialProfile_solves_ode_of_isBiconfluentHeun hωpos
    (bheAlpha'_def L) (bheBeta'_def (B / (2 * Real.sqrt A)) (Real.sqrt A)) hy hr
  dsimp only at heq ⊢
  have hsqA : (Real.sqrt A : ℂ) ^ 2 = (A : ℂ) := by exact_mod_cast Real.sq_sqrt hA.le
  have h2ωσ : 2 * (Real.sqrt A : ℂ) * ((B / (2 * Real.sqrt A) : ℝ) : ℂ) = (B : ℂ) := by
    push_cast; field_simp [hωpos.ne']
  have hlam : ((Real.sqrt A * bheGamma' E_F (B / (2 * Real.sqrt A)) (Real.sqrt A) -
      (B / (2 * Real.sqrt A)) ^ 2 : ℝ) : ℂ) = (E_F : ℂ) := by
    rw [bheGamma'_def]; push_cast; field_simp [hωpos.ne']; ring
  have hbeta : ((-(Real.sqrt (Real.sqrt A) *
      bheDelta' C (Real.sqrt A) / 2) : ℝ) : ℂ) = (C : ℂ) := by
    rw [bheDelta'_def]; push_cast; field_simp [hsqrtω]
  rwa [hsqA, h2ωσ, hlam, hbeta] at heq

/-- Necessary polynomial termination degree: any nonzero polynomial `P : ℂ[X]` solving
`ODE.IsBiconfluentHeunODESolOn α_H γ_H δ_H B_H` on `{z | 0 < z.re}` satisfies
`α_H = -(P.natDegree : ℂ)`. -/
theorem isBiconfluentHeunODESolOn_poly_deg_eq {α_H γ_H δ_H B_H : ℂ} {P : ℂ[X]} (hP : P ≠ 0)
    (hsol : ODE.IsBiconfluentHeunODESolOn α_H γ_H δ_H B_H (fun z ↦ P.eval z) {z | 0 < z.re}) :
    α_H = -(P.natDegree : ℂ) := by
  let Q : ℂ[X] := X * P.derivative.derivative +
    (-X ^ 2 - C δ_H * X + C γ_H) * P.derivative + (-C α_H * X + C B_H) * P
  have hQ_eval : ∀ z : ℂ, 0 < z.re → Q.eval z = 0 := by
    intro z hz
    have hz0 : z ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hz; exact lt_irrefl 0 hz
    obtain ⟨_, _, hode⟩ := hsol z ⟨hz, hz0⟩
    have hfn : deriv (fun w ↦ P.eval w) = fun w ↦ P.derivative.eval w :=
      funext fun w ↦ (P.hasDerivAt w).deriv
    have hd1 : deriv (fun w ↦ P.eval w) z = P.derivative.eval z := (P.hasDerivAt z).deriv
    have hd2 : deriv (deriv (fun w ↦ P.eval w)) z = P.derivative.derivative.eval z := by
      rw [hfn]; exact (P.derivative.hasDerivAt z).deriv
    rw [hd1, hd2] at hode
    have hmul : z * (1 * P.derivative.derivative.eval z +
        (-z - δ_H + γ_H / z) * P.derivative.eval z +
        (-α_H + B_H / z) * P.eval z) = Q.eval z := by
      dsimp only [Q]; simp only [eval_add, eval_mul, eval_sub, eval_neg, eval_pow, eval_X, eval_C]
      field_simp [hz0]
    rw [← hmul, hode, mul_zero]
  have hQ_zero : Q = 0 := Polynomial.eq_zero_of_infinite_isRoot Q <|
    Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ))
      (fun a b hab ↦ by exact_mod_cast Nat.succ.inj (Nat.cast_injective hab))
      fun n ↦ hQ_eval ((n + 1 : ℕ) : ℂ) (by norm_cast; positivity)
  let n : ℕ := P.natDegree
  have hp1_sq : (-X ^ 2 * P.derivative).coeff (n + 1) = -(n : ℂ) * P.leadingCoeff := by
    rw [neg_mul, coeff_neg]
    cases hn : P.natDegree with
    | zero => rw [Polynomial.eq_C_of_natDegree_eq_zero hn, Polynomial.derivative_C]; simp [n, hn]
    | succ m =>
      rw [show n = m + 1 from hn, show m + 1 + 1 = m + 2 by ring, coeff_X_pow_mul',
        coeff_derivative, leadingCoeff, hn]; push_cast; ring
  have hsum : Q.coeff (n + 1) = -((n : ℂ) + α_H) * P.leadingCoeff := by
    have hQ_eq : Q = X * P.derivative.derivative + (-X ^ 2 * P.derivative +
        C (-δ_H) * (X * P.derivative) + C γ_H * P.derivative) +
        (C (-α_H) * (X * P) + C B_H * P) := by
      dsimp only [Q]; simp only [map_neg]; ring
    have hlt1 : P.coeff (n + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hlt2 : P.coeff (n + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hQ_eq, coeff_add, coeff_add, coeff_add, coeff_add, coeff_add, hp1_sq, coeff_X_mul,
      coeff_derivative, coeff_derivative, coeff_C_mul, coeff_X_mul, coeff_derivative, coeff_C_mul,
      coeff_derivative, coeff_C_mul, coeff_X_mul, leadingCoeff, coeff_C_mul, hlt1, hlt2]
    ring
  rw [hQ_zero, coeff_zero] at hsum
  have hfac := (mul_eq_zero.mp hsum.symm).resolve_right (leadingCoeff_ne_zero.mpr hP)
  linear_combination -hfac

/-- Corollary of `isBiconfluentHeunODESolOn_poly_deg_eq` in Ronveaux parameter `γ'`:
a nonzero polynomial solution of degree `N` forces `γ' = 2 * (N + 1) + α'`. -/
theorem isBiconfluentHeunODESolOn_poly_gamma'_eq {α' β' γ' δ' : ℝ} {P : ℂ[X]} (hP : P ≠ 0)
    (hsol : ODE.IsBiconfluentHeunODESolOn
      (-(((γ' - α' - 2) / 2 : ℝ) : ℂ)) ((1 + α' : ℝ) : ℂ)
      ((β' / Real.sqrt 2 : ℝ) : ℂ)
      (-(((δ' + (1 + α') * β') / (2 * Real.sqrt 2) : ℝ) : ℂ))
      (fun z ↦ P.eval z) {z | 0 < z.re}) :
    γ' = 2 * ((P.natDegree : ℝ) + 1) + α' := by
  have hre := congrArg Complex.re (isBiconfluentHeunODESolOn_poly_deg_eq hP hsol)
  simp only [Complex.neg_re, Complex.ofReal_re, Complex.natCast_re] at hre; linarith

/-- Conditional exact solvability characterization at `nr = 0` (`y ≡ 1`): `y ≡ 1` solves
`ODE.IsBiconfluentHeunODESolOn α_H γ_H δ_H B_H` on `{z | 0 < z.re}` iff `α_H = 0 ∧ B_H = 0`. -/
theorem isBiconfluentHeunODESolOn_const_one_iff (α_H γ_H δ_H B_H : ℂ) :
    ODE.IsBiconfluentHeunODESolOn α_H γ_H δ_H B_H (fun _ ↦ 1) {z | 0 < z.re} ↔
      α_H = 0 ∧ B_H = 0 := by
  have hderiv : deriv (fun _ : ℂ ↦ (1 : ℂ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
  constructor
  · intro h
    have h1 := (h 1 ⟨by norm_num, one_ne_zero⟩).2.2
    have h2 := (h 2 ⟨by norm_num, two_ne_zero⟩).2.2
    rw [hderiv, deriv_const] at h1 h2
    simp only [mul_zero, add_zero, zero_add, mul_one, div_one] at h1 h2
    have hB : B_H = 0 := by linear_combination 2 * (h1 - h2)
    exact ⟨by linear_combination -h1 + hB, hB⟩
  · rintro ⟨rfl, rfl⟩ z _
    refine ⟨differentiableAt_const 1, ?_, ?_⟩
    · rw [hderiv]; exact differentiableAt_const 0
    · rw [hderiv, deriv_const]; simp

/-- Conditional exact solvability in Ronveaux parameters at `nr = 0`: `y ≡ 1` solves BHE on
`{z | 0 < z.re}` iff BOTH `γ' = 2 + α'` AND `δ' + (1 + α') * β' = 0` hold. -/
theorem isBiconfluentHeunODESolOn_const_one_ces_iff (α' β' γ' δ' : ℝ) :
    ODE.IsBiconfluentHeunODESolOn
        (-(((γ' - α' - 2) / 2 : ℝ) : ℂ)) ((1 + α' : ℝ) : ℂ)
        ((β' / Real.sqrt 2 : ℝ) : ℂ)
        (-(((δ' + (1 + α') * β') / (2 * Real.sqrt 2) : ℝ) : ℂ))
        (fun _ ↦ 1) {z | 0 < z.re} ↔
      γ' = 2 + α' ∧ δ' + (1 + α') * β' = 0 := by
  have hsq2_ne : Real.sqrt 2 ≠ 0 := by positivity
  rw [isBiconfluentHeunODESolOn_const_one_iff]
  simp only [neg_eq_zero, Complex.ofReal_eq_zero, div_eq_zero_iff, mul_eq_zero,
    OfNat.ofNat_ne_zero, hsq2_ne, or_false]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩

/-- Pure-oscillator generalized Laguerre limit (`β' = δ' = 0`): for `a : ℂ` and `nr : ℕ`,
`z ↦ (Polynomial.genLaguerre ℂ a nr).eval (z ^ 2 / 2)` solves
`ODE.IsBiconfluentHeunODESolOn (-(2 * nr)) (1 + 2 * a) 0 0` on `{z | 0 < z.re}`. -/
theorem genLaguerre_eval_solves_isBiconfluentHeunODESolOn (a : ℂ) (nr : ℕ) :
    ODE.IsBiconfluentHeunODESolOn (-(2 * (nr : ℂ))) (1 + 2 * a) 0 0
      (fun z : ℂ ↦ (Polynomial.genLaguerre ℂ a nr).eval (z ^ 2 / 2)) {z | 0 < z.re} := by
  let L := Polynomial.genLaguerre ℂ a nr
  have hq : ∀ w : ℂ, HasDerivAt (fun t : ℂ ↦ t ^ 2 / 2) w w := fun w ↦ by
    refine ((hasDerivAt_pow 2 w).div_const 2).congr_deriv ?_; simp
  have hderiv : ∀ w : ℂ, HasDerivAt (fun t : ℂ ↦ L.eval (t ^ 2 / 2))
      (w * L.derivative.eval (w ^ 2 / 2)) w := fun w ↦ by
    change HasDerivAt ((fun u ↦ L.eval u) ∘ fun t : ℂ ↦ t ^ 2 / 2) _ w
    exact ((L.hasDerivAt (w ^ 2 / 2)).comp w (hq w)).congr_deriv (mul_comm _ _)
  have hderiv_fn : deriv (fun t : ℂ ↦ L.eval (t ^ 2 / 2)) =
      fun w ↦ w * L.derivative.eval (w ^ 2 / 2) := funext fun w ↦ (hderiv w).deriv
  intro z hz
  have hz0 : z ≠ 0 := by simpa using hz.2
  have hd2 : HasDerivAt (fun w : ℂ ↦ w * L.derivative.eval (w ^ 2 / 2))
      (L.derivative.eval (z ^ 2 / 2) + z ^ 2 * L.derivative.derivative.eval (z ^ 2 / 2)) z := by
    have hL' : HasDerivAt (fun t : ℂ ↦ L.derivative.eval (t ^ 2 / 2))
        (z * L.derivative.derivative.eval (z ^ 2 / 2)) z := by
      change HasDerivAt ((fun u ↦ L.derivative.eval u) ∘ fun t : ℂ ↦ t ^ 2 / 2) _ z
      exact ((L.derivative.hasDerivAt (z ^ 2 / 2)).comp z (hq z)).congr_deriv (mul_comm _ _)
    refine ((hasDerivAt_id z).mul hL').congr_deriv ?_; dsimp only [id]; ring
  refine ⟨(hderiv z).differentiableAt, ?_, ?_⟩
  · rw [hderiv_fn]; exact hd2.differentiableAt
  · rw [hderiv_fn, hd2.deriv]
    have hode := congrArg (Polynomial.eval (z ^ 2 / 2)) (Polynomial.genLaguerre_ode ℂ a nr)
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_zero] at hode
    have halg : 1 * (L.derivative.eval (z ^ 2 / 2) +
          z ^ 2 * L.derivative.derivative.eval (z ^ 2 / 2)) +
        (-z - 0 + (1 + 2 * a) / z) * (z * L.derivative.eval (z ^ 2 / 2)) +
        (-(-(2 * (nr : ℂ))) + 0 / z) * L.eval (z ^ 2 / 2) =
        2 * ((z ^ 2 / 2) * L.derivative.derivative.eval (z ^ 2 / 2) +
          (a + 1 - z ^ 2 / 2) * L.derivative.eval (z ^ 2 / 2) +
          (nr : ℂ) * L.eval (z ^ 2 / 2)) := by
      field_simp [hz0]; ring
    rw [halg, hode, mul_zero]

private lemma integrableOn_rpow_mul_exp_quad {ω : ℝ} (hω : 0 < ω) (σ a : ℝ) (ha : -1 < a) :
    IntegrableOn (fun r : ℝ ↦ r ^ a * Real.exp (-ω * r ^ 2 - 2 * σ * r)) (Set.Ioi 0) := by
  let C : ℝ := Real.exp ((1 - 2 * σ) ^ 2 / (4 * ω))
  have h0 : IntegrableOn (fun r : ℝ ↦ Real.exp (-r) * r ^ a) (Set.Ioi 0) :=
    (Real.GammaIntegral_convergent (s := a + 1) (by linarith)).congr_fun
      (fun r _ ↦ by rw [add_sub_cancel_right]) measurableSet_Ioi
  have hmeas : AEStronglyMeasurable
      (fun r : ℝ ↦ r ^ a * Real.exp (-ω * r ^ 2 - 2 * σ * r))
      (volume.restrict (Set.Ioi 0)) :=
    ContinuousOn.aestronglyMeasurable
      ((continuousOn_id.rpow_const fun r hr ↦ Or.inl (ne_of_gt hr)).mul
        (Real.continuous_exp.comp ((continuous_const.mul (continuous_pow 2)).sub
          (continuous_const.mul continuous_id))).continuousOn) measurableSet_Ioi
  refine (h0.const_mul C).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  have hbound : -ω * r ^ 2 - 2 * σ * r ≤ (1 - 2 * σ) ^ 2 / (4 * ω) - r := by
    have hsq : 0 ≤ ω * (r - (1 - 2 * σ) / (2 * ω)) ^ 2 := mul_nonneg hω.le (sq_nonneg _)
    have hid : (1 - 2 * σ) ^ 2 / (4 * ω) - r - (-ω * r ^ 2 - 2 * σ * r) =
        ω * (r - (1 - 2 * σ) / (2 * ω)) ^ 2 := by field_simp [hω.ne']; ring
    linarith
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_pos _).le)]
  calc r ^ a * Real.exp (-ω * r ^ 2 - 2 * σ * r)
      ≤ r ^ a * Real.exp ((1 - 2 * σ) ^ 2 / (4 * ω) - r) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hbound) (Real.rpow_nonneg hr.le _)
    _ = C * (Real.exp (-r) * r ^ a) := by
        rw [sub_eq_add_neg, Real.exp_add]; dsimp [C]; ring

/-- Half-line `L²((0, ∞))` square-integrability of `bhePolyRadialProfile L ω σ P` for every
`0 < ω`, `L σ : ℝ`, and polynomial `P : ℝ[X]`. -/
theorem integrableOn_bhePolyRadialProfile_sq {ω : ℝ} (hω : 0 < ω) (L σ : ℝ) (P : ℝ[X]) :
    IntegrableOn (fun r : ℝ ↦ bhePolyRadialProfile L ω σ P r ^ 2) (Set.Ioi 0) := by
  let Q : ℝ[X] := P ^ 2
  have hsum : IntegrableOn (fun r : ℝ ↦ ∑ k ∈ Finset.range (Q.natDegree + 1),
      (Q.coeff k * (Real.sqrt ω) ^ k) *
        (r ^ (2 * |L| + 1 + (k : ℝ)) * Real.exp (-ω * r ^ 2 - 2 * σ * r))) (Set.Ioi 0) := by
    induction Finset.range (Q.natDegree + 1) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((integrableOn_rpow_mul_exp_quad hω σ (2 * |L| + 1 + (a : ℝ))
        (by linarith [abs_nonneg L, Nat.cast_nonneg (α := ℝ) a])).const_mul _).add ih
  refine hsum.congr_fun (fun r (hr : 0 < r) ↦ ?_) measurableSet_Ioi
  have hpow : (r ^ (|L| + 1 / 2)) ^ 2 = r ^ (2 * |L| + 1) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hr.le]; congr 1; ring
  have hexp : Real.exp (-(ω / 2) * r ^ 2 - σ * r) ^ 2 = Real.exp (-ω * r ^ 2 - 2 * σ * r) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hQ : P.eval (Real.sqrt ω * r) ^ 2 =
      ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k * (Real.sqrt ω) ^ k * r ^ k := by
    rw [← eval_pow, show P ^ 2 = Q from rfl, Q.eval_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [mul_pow]; ring
  rw [bhePolyRadialProfile_def, mul_pow, mul_pow, hpow, hexp, hQ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.rpow_add hr, Real.rpow_natCast]; ring

private lemma not_integrableOn_bhe_neg_omega {ω : ℝ} (hω : ω < 0) (σ a : ℝ) :
    ¬ IntegrableOn (fun r : ℝ ↦ (r ^ a * Real.exp (-(1 / 2) * ω * r ^ 2 - σ * r)) ^ 2)
        (Set.Ioi 0) := by
  intro hint
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp
    ((tendsto_rpow_mul_exp_neg_half_mul_sq_atTop (by linarith : ω / 2 < 0) a).eventually
      (eventually_ge_atTop (1 : ℝ)))
  let M : ℝ := max M₁ (max 1 (4 * |σ| / (-ω)))
  have hM_pos : 0 < M :=
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) (le_max_right _ _))
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi M) := by
    refine (hint.mono_set fun r hr ↦ lt_trans hM_pos hr).mono' aestronglyMeasurable_const
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : M < r) ↦ ?_)
    have hr_pos : 0 < r := lt_trans hM_pos hr
    have h1 : 1 ≤ r ^ a * Real.exp (-(1 / 2) * (ω / 2) * r ^ 2) :=
      hM₁ r (le_trans (le_max_left _ _) hr.le)
    have hM2 : 4 * |σ| / (-ω) ≤ r :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hr.le
    have hσ_le : σ * r ≤ (-ω / 4) * r ^ 2 := by
      have h2 : |σ| ≤ (-ω / 4) * r := by rw [div_le_iff₀ (neg_pos.mpr hω)] at hM2; linarith
      calc σ * r ≤ |σ| * r := mul_le_mul_of_nonneg_right (le_abs_self σ) hr_pos.le
        _ ≤ (-ω / 4) * r * r := mul_le_mul_of_nonneg_right h2 hr_pos.le
        _ = (-ω / 4) * r ^ 2 := by ring
    have hle : 1 ≤ r ^ a * Real.exp (-(1 / 2) * ω * r ^ 2 - σ * r) :=
      h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
        (Real.rpow_nonneg hr_pos.le _))
    rw [Real.norm_of_nonneg zero_le_one]; nlinarith
  rw [integrableOn_const_iff] at hconst_int; simp at hconst_int

private lemma real_second_deriv_eq_of_complex {F : ℂ → ℂ} {R : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hF : ∀ t : ℝ, 0 < t → DifferentiableAt ℂ F (t : ℂ))
    (hF' : DifferentiableAt ℂ (deriv F) (r : ℂ))
    (heq : ∀ t : ℝ, 0 < t → F (t : ℂ) = (R t : ℂ)) :
    deriv (deriv R) r = (deriv (deriv F) (r : ℂ)).re := by
  have hd1 : ∀ t : ℝ, 0 < t → HasDerivAt (fun s : ℝ ↦ (R s : ℂ)) (deriv F (t : ℂ)) t :=
    fun t ht ↦ (hF t ht).hasDerivAt.comp_ofReal.congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦ (heq s hs).symm)
  have hR_deriv : ∀ t : ℝ, 0 < t → ((deriv R t : ℝ) : ℂ) = deriv F (t : ℂ) := fun t ht ↦ by
    have hre : HasDerivAt R ((deriv F (t : ℂ)).re) t :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd1 t ht)).congr_deriv rfl
    have him : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) ((deriv F (t : ℂ)).im) t :=
      ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd1 t ht)).congr_deriv
        rfl).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have him0 : (deriv F (t : ℂ)).im = 0 := ((hasDerivAt_const t (0 : ℝ)).unique him).symm
    rw [hre.deriv]; exact Complex.ext rfl him0.symm
  have hd2_c : HasDerivAt (fun s : ℝ ↦ ((deriv R s : ℝ) : ℂ)) (deriv (deriv F) (r : ℂ)) r :=
    hF'.hasDerivAt.comp_ofReal.congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds hr) fun s hs ↦ hR_deriv s hs)
  exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hd2_c).congr_deriv rfl).deriv

/-! ### 4. Energy Spectrum, Erratum #4b, Non-Collapse, and §4.3 Equally Mixed Case -/

/-- Literal energy formula Eq. `\eqref{PDM-KG Coulomb E}` from literal sign `+ \tilde{B}` and
`ω = Ω E` (`s = ±1`). -/
def pdmCoulombEnergyLit (nr : ℕ) (ℓ α Ω m kz β β₁ β₂ BTilde s : ℝ) : ℝ :=
  let L := Real.sqrt (pdmCoulombL2 ℓ α β₁ β₂)
  Ω * (2 * nr + L + ℓ / α + 1) + s * Real.sqrt
    (Ω ^ 2 * (2 * nr + L + ℓ / α + 1) ^ 2 + m ^ 2 + kz ^ 2 + β ^ 2 - 4 * Ω * β₁ * BTilde)

/-- Definitional unfolding of `pdmCoulombEnergyLit`. -/
theorem pdmCoulombEnergyLit_def (nr : ℕ) (ℓ α Ω m kz β β₁ β₂ BTilde s : ℝ) :
    pdmCoulombEnergyLit nr ℓ α Ω m kz β β₁ β₂ BTilde s =
      Ω * (2 * nr + Real.sqrt (pdmCoulombL2 ℓ α β₁ β₂) + ℓ / α + 1) + s * Real.sqrt
        (Ω ^ 2 * (2 * nr + Real.sqrt (pdmCoulombL2 ℓ α β₁ β₂) + ℓ / α + 1) ^ 2 +
          m ^ 2 + kz ^ 2 + β ^ 2 - 4 * Ω * β₁ * BTilde) := by rfl

/-- Repaired normalizable energy spectrum selected by the exact linear term `±(Ω β₁ - \tilde{B})`
and `ω = |Ω * E| > 0` (`posBranch = true/false`). -/
def pdmCoulombEnergySharp (nr : ℕ) (ℓ α Ω m kz β β₁ β₂ : ℝ) (posBranch : Bool) : ℝ :=
  let L := Real.sqrt (pdmCoulombL2 ℓ α β₁ β₂)
  if posBranch then |Ω| * (2 * nr + L + 1) + ℓ / α * Ω +
      Real.sqrt ((|Ω| * (2 * nr + L + 1) + ℓ / α * Ω) ^ 2 + m ^ 2 + kz ^ 2 + β ^ 2)
  else -(|Ω| * (2 * nr + L + 1)) + ℓ / α * Ω -
      Real.sqrt ((|Ω| * (2 * nr + L + 1) - ℓ / α * Ω) ^ 2 + m ^ 2 + kz ^ 2 + β ^ 2)

/-- Definitional unfolding of `pdmCoulombEnergySharp`. -/
theorem pdmCoulombEnergySharp_def (nr : ℕ) (ℓ α Ω m kz β β₁ β₂ : ℝ) (posBranch : Bool) :
    pdmCoulombEnergySharp nr ℓ α Ω m kz β β₁ β₂ posBranch =
      let L := Real.sqrt (pdmCoulombL2 ℓ α β₁ β₂)
      if posBranch then |Ω| * (2 * nr + L + 1) + ℓ / α * Ω +
          Real.sqrt ((|Ω| * (2 * nr + L + 1) + ℓ / α * Ω) ^ 2 + m ^ 2 + kz ^ 2 + β ^ 2)
      else -(|Ω| * (2 * nr + L + 1)) + ℓ / α * Ω -
          Real.sqrt ((|Ω| * (2 * nr + L + 1) - ℓ / α * Ω) ^ 2 + m ^ 2 + kz ^ 2 + β ^ 2) := by
  rfl

/-- Evaluation of `pdmCoulombEnergySharp` on the positive branch (`posBranch = true`). -/
@[simp] theorem pdmCoulombEnergySharp_true (nr : ℕ) (ℓ α Ω m kz β β₁ β₂ : ℝ) :
    pdmCoulombEnergySharp nr ℓ α Ω m kz β β₁ β₂ true =
      |Ω| * (2 * nr + Real.sqrt (pdmCoulombL2 ℓ α β₁ β₂) + 1) + ℓ / α * Ω +
        Real.sqrt ((|Ω| * (2 * nr + Real.sqrt (pdmCoulombL2 ℓ α β₁ β₂) + 1) + ℓ / α * Ω) ^ 2 +
          m ^ 2 + kz ^ 2 + β ^ 2) := by rfl

/-- Evaluation of `pdmCoulombEnergySharp` on the negative branch (`posBranch = false`). -/
@[simp] theorem pdmCoulombEnergySharp_false (nr : ℕ) (ℓ α Ω m kz β β₁ β₂ : ℝ) :
    pdmCoulombEnergySharp nr ℓ α Ω m kz β β₁ β₂ false =
      -(|Ω| * (2 * nr + Real.sqrt (pdmCoulombL2 ℓ α β₁ β₂) + 1)) + ℓ / α * Ω -
        Real.sqrt ((|Ω| * (2 * nr + Real.sqrt (pdmCoulombL2 ℓ α β₁ β₂) + 1) - ℓ / α * Ω) ^ 2 +
          m ^ 2 + kz ^ 2 + β ^ 2) := by rfl

/-- Nonnegativity of `pdmCoulombEnergySharp` on `posBranch = true`. -/
theorem pdmCoulombEnergySharp_nonneg_of_true (nr : ℕ) (ℓ α Ω m kz β β₁ β₂ : ℝ) :
    0 ≤ pdmCoulombEnergySharp nr ℓ α Ω m kz β β₁ β₂ true := by
  rw [pdmCoulombEnergySharp_true]
  set b := |Ω| * (2 * (nr : ℝ) + Real.sqrt (pdmCoulombL2 ℓ α β₁ β₂) + 1) + ℓ / α * Ω
  have hb : |b| ≤ Real.sqrt (b ^ 2 + m ^ 2 + kz ^ 2 + β ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg m, sq_nonneg kz, sq_nonneg β])
  linarith [neg_le_abs b]

/-- Nonpositivity of `pdmCoulombEnergySharp` on `posBranch = false`. -/
theorem pdmCoulombEnergySharp_nonpos_of_false (nr : ℕ) (ℓ α Ω m kz β β₁ β₂ : ℝ) :
    pdmCoulombEnergySharp nr ℓ α Ω m kz β β₁ β₂ false ≤ 0 := by
  rw [pdmCoulombEnergySharp_false]
  set b := |Ω| * (2 * (nr : ℝ) + Real.sqrt (pdmCoulombL2 ℓ α β₁ β₂) + 1) - ℓ / α * Ω
  have hb : |b| ≤ Real.sqrt (b ^ 2 + m ^ 2 + kz ^ 2 + β ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg m, sq_nonneg kz, sq_nonneg β])
  have heq :
      -(|Ω| * (2 * (nr : ℝ) + Real.sqrt (pdmCoulombL2 ℓ α β₁ β₂) + 1)) + ℓ / α * Ω = -b := by
    dsimp [b]; ring
  rw [heq]; linarith [neg_le_abs b]

/-- Strict positivity of `ω = |Ω * E|` for the sharp spectrum when `Ω ≠ 0` and either
`0 < m² + kz² + β²` or `|ℓ / α * Ω| < |Ω| * (2 nr + √(L²) + 1)`. -/
theorem pdmCoulombEnergySharp_freq_pos (nr : ℕ) (ℓ α : ℝ) {Ω : ℝ} (hΩ : Ω ≠ 0)
    (m kz β β₁ β₂ : ℝ) (posBranch : Bool)
    (hpos : 0 < m ^ 2 + kz ^ 2 + β ^ 2 ∨
      |ℓ / α * Ω| < |Ω| * (2 * (nr : ℝ) + Real.sqrt (pdmCoulombL2 ℓ α β₁ β₂) + 1)) :
    0 < |Ω * pdmCoulombEnergySharp nr ℓ α Ω m kz β β₁ β₂ posBranch| := by
  have hE_ne : pdmCoulombEnergySharp nr ℓ α Ω m kz β β₁ β₂ posBranch ≠ 0 := by
    cases posBranch
    · rw [pdmCoulombEnergySharp_false]
      set b := |Ω| * (2 * (nr : ℝ) + Real.sqrt (pdmCoulombL2 ℓ α β₁ β₂) + 1) - ℓ / α * Ω
      have heq :
          -(|Ω| * (2 * (nr : ℝ) + Real.sqrt (pdmCoulombL2 ℓ α β₁ β₂) + 1)) + ℓ / α * Ω = -b := by
        dsimp [b]; ring
      rw [heq]
      rcases hpos with hc | hgap
      · have hlt : |b| < Real.sqrt (b ^ 2 + m ^ 2 + kz ^ 2 + β ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
        linarith [neg_le_abs b]
      · have hb : 0 < b := by linarith [le_abs_self (ℓ / α * Ω)]
        have hr : b ≤ Real.sqrt (b ^ 2 + m ^ 2 + kz ^ 2 + β ^ 2) := by
          have h1 : |b| ≤ Real.sqrt (b ^ 2 + m ^ 2 + kz ^ 2 + β ^ 2) := by
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (by linarith [sq_nonneg m, sq_nonneg kz, sq_nonneg β])
          exact (le_abs_self b).trans h1
        linarith
    · rw [pdmCoulombEnergySharp_true]
      set b := |Ω| * (2 * (nr : ℝ) + Real.sqrt (pdmCoulombL2 ℓ α β₁ β₂) + 1) + ℓ / α * Ω
      rcases hpos with hc | hgap
      · have hlt : |b| < Real.sqrt (b ^ 2 + m ^ 2 + kz ^ 2 + β ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
        linarith [neg_le_abs b]
      · have hb : 0 < b := by linarith [neg_le_abs (ℓ / α * Ω)]
        have hr : b ≤ Real.sqrt (b ^ 2 + m ^ 2 + kz ^ 2 + β ^ 2) := by
          have h1 : |b| ≤ Real.sqrt (b ^ 2 + m ^ 2 + kz ^ 2 + β ^ 2) := by
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (by linarith [sq_nonneg m, sq_nonneg kz, sq_nonneg β])
          exact (le_abs_self b).trans h1
        linarith
  rw [abs_mul]; exact mul_pos (abs_pos.mpr hΩ) (abs_pos.mpr hE_ne)

/-- Sharp quantization identity: for both `posBranch = true` and `false`,
`\tilde{\lambda}(E) + (Ω β₁ - \tilde{B})² = 2 |Ω E| (2 nr + √(L²) + 1)`. -/
theorem pdmCoulombEnergySharp_quantization (nr : ℕ) (ℓ α Ω m kz β β₁ β₂ BTilde : ℝ)
    (posBranch : Bool) :
    let E := pdmCoulombEnergySharp nr ℓ α Ω m kz β β₁ β₂ posBranch
    pdmCoulombLambdaTilde E kz m (ℓ / α) Ω β β₁ BTilde + (Ω * β₁ - BTilde) ^ 2 =
      2 * |Ω * E| * (2 * (nr : ℝ) + Real.sqrt (pdmCoulombL2 ℓ α β₁ β₂) + 1) := by
  dsimp only
  cases posBranch
  · set b := |Ω| * (2 * (nr : ℝ) + Real.sqrt (pdmCoulombL2 ℓ α β₁ β₂) + 1) - ℓ / α * Ω
    set d := Real.sqrt (b ^ 2 + m ^ 2 + kz ^ 2 + β ^ 2)
    have hE : pdmCoulombEnergySharp nr ℓ α Ω m kz β β₁ β₂ false = -(b + d) := by
      rw [pdmCoulombEnergySharp_false]; dsimp [b, d]; ring
    have hfreq : |Ω * pdmCoulombEnergySharp nr ℓ α Ω m kz β β₁ β₂ false| = |Ω| * (b + d) := by
      have hnp := pdmCoulombEnergySharp_nonpos_of_false nr ℓ α Ω m kz β β₁ β₂
      rw [abs_mul, abs_of_nonpos hnp, hE]; ring
    have hsq : d ^ 2 = b ^ 2 + m ^ 2 + kz ^ 2 + β ^ 2 := Real.sq_sqrt (by positivity)
    rw [pdmCoulombLambdaTilde_def, hfreq, hE]; linear_combination hsq
  · set b := |Ω| * (2 * (nr : ℝ) + Real.sqrt (pdmCoulombL2 ℓ α β₁ β₂) + 1) + ℓ / α * Ω
    set d := Real.sqrt (b ^ 2 + m ^ 2 + kz ^ 2 + β ^ 2)
    have hfreq : |Ω * pdmCoulombEnergySharp nr ℓ α Ω m kz β β₁ β₂ true| = |Ω| * (b + d) := by
      rw [abs_mul, abs_of_nonneg (pdmCoulombEnergySharp_nonneg_of_true nr ℓ α Ω m kz β β₁ β₂),
        pdmCoulombEnergySharp_true]
    have hsq : d ^ 2 = b ^ 2 + m ^ 2 + kz ^ 2 + β ^ 2 := Real.sq_sqrt (by positivity)
    rw [pdmCoulombLambdaTilde_def, hfreq, pdmCoulombEnergySharp_true]; linear_combination hsq

/-- Exact `nr = 0` 4D covariant PDM-KG PDE solution and `L²((0, ∞))` integrability under the
exact conditional exact solvability constraint `\tilde{\beta} = (2 √(L²) + 1) σ`. -/
theorem pdmKleinGordon_coulomb_ces_zero_eigenfun
    {α Ω e ℓ kz m β β₁ β₂ B₀ : ℝ} (hα : α ≠ 0) (he : e ≠ 0) (hΩ : Ω ≠ 0) (posBranch : Bool)
    (hL2 : 0 ≤ pdmCoulombL2 ℓ α β₁ β₂)
    (hpos : 0 < m ^ 2 + kz ^ 2 + β ^ 2 ∨
      |ℓ / α * Ω| < |Ω| * (Real.sqrt (pdmCoulombL2 ℓ α β₁ β₂) + 1))
    (hces :
      let BTilde := pdmCoulombBTilde e B₀ α
      let E := pdmCoulombEnergySharp 0 ℓ α Ω m kz β β₁ β₂ posBranch
      let σ := if 0 ≤ Ω * E then Ω * β₁ - BTilde else -(Ω * β₁ - BTilde)
      pdmCoulombBetaTilde E m (ℓ / α) Ω β β₁ β₂ BTilde =
        (2 * Real.sqrt (pdmCoulombL2 ℓ α β₁ β₂) + 1) * σ) :
    let L := Real.sqrt (pdmCoulombL2 ℓ α β₁ β₂)
    let BTilde := pdmCoulombBTilde e B₀ α
    let E := pdmCoulombEnergySharp 0 ℓ α Ω m kz β β₁ β₂ posBranch
    let ω := |Ω * E|
    let σ := if 0 ≤ Ω * E then Ω * β₁ - BTilde else -(Ω * β₁ - BTilde)
    let R := bhePolyRadialProfile L ω σ 1
    IntegrableOn (fun r : ℝ ↦ R r ^ 2) (Set.Ioi 0) ∧
      ∀ {x : Fin 4 → ℝ}, x ∈ srOpen →
        pdmKleinGordonOp (srInvMetric α Ω) (fun y ↦ α * y 1) e (coulombFourPot e β₁ B₀)
            (fun t ↦ Real.exp (4 * β * t)) 1 (-1) (pdmRadialAnsatz ℓ kz E R) x =
          (((m + coulombScalarPot β₂ (x 1)) ^ 2 : ℝ) : ℂ) * pdmRadialAnsatz ℓ kz E R x := by
  dsimp only
  set L := Real.sqrt (pdmCoulombL2 ℓ α β₁ β₂)
  set BTilde := pdmCoulombBTilde e B₀ α
  set E := pdmCoulombEnergySharp 0 ℓ α Ω m kz β β₁ β₂ posBranch
  set ω := |Ω * E|
  set σ := if 0 ≤ Ω * E then Ω * β₁ - BTilde else -(Ω * β₁ - BTilde)
  set R := bhePolyRadialProfile L ω σ 1
  have hωpos : 0 < ω := pdmCoulombEnergySharp_freq_pos 0 ℓ α hΩ m kz β β₁ β₂ posBranch
    (by simpa using hpos)
  refine ⟨integrableOn_bhePolyRadialProfile_sq hωpos L σ 1, fun {x} hx ↦ ?_⟩
  have hr : 0 < x 1 := mem_srOpen_iff.mp hx
  have hR_cd : ContDiffAt ℝ 2 R (x 1) := by
    have h1 : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ (|L| + 1 / 2)) (x 1) :=
      ((contDiffOn_id.rpow_const_of_ne fun _ ht ↦ ht.out.ne').contDiffAt
        (Ioi_mem_nhds hr)).of_le le_top
    have h2 : ContDiffAt ℝ 2 (fun t : ℝ ↦ Real.exp (-(ω / 2) * t ^ 2 - σ * t)) (x 1) :=
      (Real.contDiff_exp.comp (((contDiff_const (c := -(ω / 2))).mul
        (contDiff_id.pow 2)).sub ((contDiff_const (c := σ)).mul contDiff_id))).contDiffAt.of_le
          le_top
    have hR_eq : R = fun t : ℝ ↦ t ^ (|L| + 1 / 2) * Real.exp (-(ω / 2) * t ^ 2 - σ * t) := by
      ext t; simp [R, bhePolyRadialProfile_def]
    rw [hR_eq]; exact h1.mul h2
  rw [pdmKleinGordon_coulombFourPot_iff_radialODE hα he hx hR_cd]
  set lamTilde := pdmCoulombLambdaTilde E kz m (ℓ / α) Ω β β₁ BTilde
  set betaTilde := pdmCoulombBetaTilde E m (ℓ / α) Ω β β₁ β₂ BTilde
  have hL_abs : |L| = L := abs_of_nonneg (Real.sqrt_nonneg _)
  have hL_sq : L ^ 2 = pdmCoulombL2 ℓ α β₁ β₂ := Real.sq_sqrt hL2
  have hσ_sq : σ ^ 2 = (Ω * β₁ - BTilde) ^ 2 := by dsimp [σ]; split_ifs <;> ring
  have hωσ : ω * σ = E * Ω * (Ω * β₁ - BTilde) := by
    dsimp [ω, σ]; split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.mp h)]; ring
  have hγ' : bheGamma' lamTilde σ ω = 2 + bheAlpha' L := by
    have hquant := pdmCoulombEnergySharp_quantization 0 ℓ α Ω m kz β β₁ β₂ BTilde posBranch
    rw [bheGamma'_def, bheAlpha'_def, hL_abs, hσ_sq]
    have hq' : lamTilde + (Ω * β₁ - BTilde) ^ 2 = 2 * ω * (L + 1) := by
      simpa [E, ω, lamTilde, L] using hquant
    rw [hq']; field_simp [hωpos.ne']; ring
  have hδ' : bheDelta' betaTilde ω + (1 + bheAlpha' L) * bheBeta' σ ω = 0 := by
    rw [bheDelta'_def, bheAlpha'_def, bheBeta'_def, hL_abs]
    rw [show betaTilde = (2 * L + 1) * σ from hces]
    field_simp [(Real.sqrt_pos.mpr hωpos).ne']; ring
  have hcplx := bheRadialProfile_solves_complex_ode_on hωpos (bheAlpha'_def L) (bheBeta'_def σ ω)
    ((isBiconfluentHeunODESolOn_const_one_ces_iff (bheAlpha' L) (bheBeta' σ ω)
      (bheGamma' lamTilde σ ω) (bheDelta' betaTilde ω)).mpr ⟨hγ', hδ'⟩)
  have hF_eq : ∀ t : ℝ, 0 < t → bheRadialProfile L ω σ (fun _ ↦ 1) (t : ℂ) = (R t : ℂ) := by
    intro t ht
    rw [bheRadialProfile_def, show R t = bhePolyRadialProfile L ω σ 1 t from rfl,
      bhePolyRadialProfile_def]
    simp only [eval_one, mul_one, Complex.ofReal_mul, Complex.ofReal_cpow ht.le,
      Complex.ofReal_exp]
    congr 2; push_cast; ring
  have hd2_eq := real_second_deriv_eq_of_complex hr
    (fun t ht ↦ (hcplx (t : ℂ) (by simpa using ht)).1)
    (hcplx (x 1 : ℂ) (by simpa using hr)).2.1 hF_eq
  have hode_re := congrArg Complex.re (hcplx (x 1 : ℂ) (by simpa using hr)).2.2
  have hlam_eq : ω * bheGamma' lamTilde σ ω - σ ^ 2 = lamTilde := by
    rw [bheGamma'_def]; field_simp [hωpos.ne']; ring
  have hbeta_eq : -(Real.sqrt ω * bheDelta' betaTilde ω / 2) = betaTilde := by
    rw [bheDelta'_def]; field_simp [(Real.sqrt_pos.mpr hωpos).ne']
  rw [hF_eq (x 1) hr, hlam_eq, hbeta_eq] at hode_re
  dsimp only at hode_re
  have hreal_c :
      -((L ^ 2 - 1 / 4) / (x 1) ^ 2) - ω ^ 2 * (x 1) ^ 2 - 2 * ω * σ * x 1 +
          betaTilde / x 1 + lamTilde =
        -(pdmCoulombL2 ℓ α β₁ β₂ - 1 / 4) / (x 1) ^ 2 - (Ω * E) ^ 2 * (x 1) ^ 2 -
          2 * E * Ω * (Ω * β₁ - BTilde) * x 1 + betaTilde / x 1 + lamTilde := by
    rw [hL_sq, show ω ^ 2 = (Ω * E) ^ 2 from sq_abs _]; linear_combination -2 * x 1 * hωσ
  have hre_lhs :
      (1 * deriv (deriv (bheRadialProfile L ω σ fun _ ↦ 1)) (x 1 : ℂ) +
        0 * deriv (bheRadialProfile L ω σ fun _ ↦ 1) (x 1 : ℂ) +
        (-(((L ^ 2 - 1 / 4 : ℝ) : ℂ) / (x 1 : ℂ) ^ 2) - (ω : ℂ) ^ 2 * (x 1 : ℂ) ^ 2 -
          2 * (ω : ℂ) * (σ : ℂ) * (x 1 : ℂ) + (betaTilde : ℂ) / (x 1 : ℂ) +
          (lamTilde : ℂ)) * (R (x 1) : ℂ)).re =
      deriv (deriv R) (x 1) +
        (-(pdmCoulombL2 ℓ α β₁ β₂ - 1 / 4) / (x 1) ^ 2 - (Ω * E) ^ 2 * (x 1) ^ 2 -
          2 * E * Ω * (Ω * β₁ - BTilde) * x 1 + betaTilde / x 1 + lamTilde) * R (x 1) := by
    rw [one_mul, zero_mul, add_zero, Complex.add_re, ← hd2_eq]
    have hc : (-(((L ^ 2 - 1 / 4 : ℝ) : ℂ) / (x 1 : ℂ) ^ 2) - (ω : ℂ) ^ 2 * (x 1 : ℂ) ^ 2 -
        2 * (ω : ℂ) * (σ : ℂ) * (x 1 : ℂ) + (betaTilde : ℂ) / (x 1 : ℂ) + (lamTilde : ℂ)) =
        ((-(pdmCoulombL2 ℓ α β₁ β₂ - 1 / 4) / (x 1) ^ 2 - (Ω * E) ^ 2 * (x 1) ^ 2 -
          2 * E * Ω * (Ω * β₁ - BTilde) * x 1 + betaTilde / x 1 + lamTilde : ℝ) : ℂ) := by
      rw [← hreal_c]; push_cast; ring
    rw [hc, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← hre_lhs]; simpa using hode_re

/-- Explicit integer-parameter non-vacuity witness for `pdmKleinGordon_coulomb_ces_zero_eigenfun`:
`ℓ = 0, α = 1, Ω = 1, m = 8, kz = 0, β = 4, β₁ = 1, β₂ = 1, e = 2, B₀ = 1` gives `E = 10`,
`σ = 0`, `\tilde{\beta} = 0`, solving the 4D covariant PDM-KG PDE with `L²` integrability. -/
theorem pdmKleinGordon_coulomb_ces_zero_witness :
    let E := pdmCoulombEnergySharp 0 0 1 1 8 0 4 1 1 true
    let BTilde := pdmCoulombBTilde 2 1 1
    let R := bhePolyRadialProfile (Real.sqrt (pdmCoulombL2 0 1 1 1)) |1 * E|
      (if 0 ≤ 1 * E then 1 * 1 - BTilde else -(1 * 1 - BTilde)) 1
    E = 10 ∧ IntegrableOn (fun r : ℝ ↦ R r ^ 2) (Set.Ioi 0) ∧
      ∀ {x : Fin 4 → ℝ}, x ∈ srOpen →
        pdmKleinGordonOp (srInvMetric 1 1) (fun y ↦ 1 * y 1) 2 (coulombFourPot 2 1 1)
            (fun t ↦ Real.exp (4 * 4 * t)) 1 (-1) (pdmRadialAnsatz 0 0 E R) x =
          (((8 + coulombScalarPot 1 (x 1)) ^ 2 : ℝ) : ℂ) * pdmRadialAnsatz 0 0 E R x := by
  have hE : pdmCoulombEnergySharp 0 0 1 1 8 0 4 1 1 true = 10 := by
    rw [pdmCoulombEnergySharp_true, pdmCoulombL2_def]; norm_num
    rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  exact ⟨hE, pdmKleinGordon_coulomb_ces_zero_eigenfun (α := 1) (Ω := 1) (e := 2) (ℓ := 0)
    (kz := 0) (m := 8) (β := 4) (β₁ := 1) (β₂ := 1) (B₀ := 1)
    one_ne_zero two_ne_zero one_ne_zero true (by simp [pdmCoulombL2_def]) (Or.inl (by norm_num))
    (by dsimp only; rw [hE]
        simp [pdmCoulombBetaTilde_def, pdmCoulombBTilde_def, pdmCoulombL2_def]
        norm_num)⟩

/-- **Erratum #4b Counterexample 1 (Negative Discriminant)**: at `nr = 0, ℓ = 0, α = 1, Ω = 1,`
`m = 1, kz = 0, β = 0, β₁ = 1, β₂ = 1, BTilde = 1`, the literal Eq. `\eqref{PDM-KG Coulomb E}`
radicand equals `-2 < 0` (literal `pdmCoulombEnergyLit` collapses to `1` and fails quantization),
whereas `pdmCoulombEnergySharp` gives `1 + √2` and `-1 - √2`. -/
theorem pdmCoulombEnergyLit_neg_discriminant_counterexample :
    let L := Real.sqrt (pdmCoulombL2 0 1 1 1)
    let radLit := (1 : ℝ) ^ 2 * (2 * 0 + L + 0 / 1 + 1) ^ 2 + 1 ^ 2 + 0 ^ 2 + 0 ^ 2 -
      4 * 1 * 1 * 1
    let ELit := pdmCoulombEnergyLit 0 0 1 1 1 0 0 1 1 1 1
    let ESharpPos := pdmCoulombEnergySharp 0 0 1 1 1 0 0 1 1 true
    let ESharpNeg := pdmCoulombEnergySharp 0 0 1 1 1 0 0 1 1 false
    radLit = -2 ∧ radLit < 0 ∧ ELit = 1 ∧
      pdmCoulombLambdaTilde ELit 0 1 (0 / 1) 1 0 1 1 + (1 * 1 - 1) ^ 2 ≠
        2 * |1 * ELit| * (2 * (0 : ℝ) + L + 1) ∧
      ESharpPos = 1 + Real.sqrt 2 ∧ ESharpNeg = -1 - Real.sqrt 2 ∧
      0 < |1 * ESharpPos| ∧ 0 < |1 * ESharpNeg| := by
  dsimp only
  have hL : pdmCoulombL2 0 1 1 1 = 0 := by simp [pdmCoulombL2_def]
  have hrad : (1 : ℝ) ^ 2 * (2 * 0 + Real.sqrt (pdmCoulombL2 0 1 1 1) + 0 / 1 + 1) ^ 2 +
      1 ^ 2 + 0 ^ 2 + 0 ^ 2 - 4 * 1 * 1 * 1 = -2 := by rw [hL]; norm_num
  have hELit : pdmCoulombEnergyLit 0 0 1 1 1 0 0 1 1 1 1 = 1 := by
    rw [pdmCoulombEnergyLit_def, hL]; norm_num [Real.sqrt_eq_zero_of_nonpos]
  have hESPos : pdmCoulombEnergySharp 0 0 1 1 1 0 0 1 1 true = 1 + Real.sqrt 2 := by
    rw [pdmCoulombEnergySharp_true, hL]; norm_num
  have hESNeg : pdmCoulombEnergySharp 0 0 1 1 1 0 0 1 1 false = -1 - Real.sqrt 2 := by
    rw [pdmCoulombEnergySharp_false, hL]; norm_num
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  refine ⟨hrad, by linarith, hELit, ?_, hESPos, hESNeg, ?_, ?_⟩
  · rw [hELit, hL, pdmCoulombLambdaTilde_def]; norm_num
  · rw [hESPos]; exact abs_pos.mpr (by linarith)
  · rw [hESNeg]; exact abs_pos.mpr (by linarith)

/-- **Erratum #4b Counterexample 2 (Non-Normalizable Negative-`ω` Branch)**: at `nr = 0, ℓ = 0,`
`α = 1, Ω = 1, m = 1, kz = 0, β = 0, β₁ = 1, β₂ = 1, BTilde = 0, s = -1`, literal `1 - √2 < 0`
gives `ω = Ω * ELit < 0` and a non-`L²` mode, whereas `pdmCoulombEnergySharp ... false = -1 - √2`
gives `ω = |Ω * ESharp| = 1 + √2 > 0` and an `L²` mode. -/
theorem pdmCoulombEnergyLit_neg_nonnormalizable_counterexample :
    let ELit := pdmCoulombEnergyLit 0 0 1 1 1 0 0 1 1 0 (-1)
    let ESharp := pdmCoulombEnergySharp 0 0 1 1 1 0 0 1 1 false
    let L := Real.sqrt (pdmCoulombL2 0 1 1 1)
    ELit = 1 - Real.sqrt 2 ∧ 1 * ELit < 0 ∧
      ¬ IntegrableOn (fun r : ℝ ↦
          (r ^ (|L| + 1 / 2) * Real.exp (-(1 / 2) * (1 * ELit) * r ^ 2 - (1 * 1) * r)) ^ 2)
        (Set.Ioi 0) ∧
      ESharp = -1 - Real.sqrt 2 ∧ 0 < |1 * ESharp| ∧
      IntegrableOn (fun r : ℝ ↦ bhePolyRadialProfile L |1 * ESharp| (-(1 * 1)) 1 r ^ 2)
        (Set.Ioi 0) := by
  dsimp only
  have hL : pdmCoulombL2 0 1 1 1 = 0 := by simp [pdmCoulombL2_def]
  have hELit : pdmCoulombEnergyLit 0 0 1 1 1 0 0 1 1 0 (-1) = 1 - Real.sqrt 2 := by
    rw [pdmCoulombEnergyLit_def, hL]; norm_num; ring
  have hESharp : pdmCoulombEnergySharp 0 0 1 1 1 0 0 1 1 false = -1 - Real.sqrt 2 := by
    rw [pdmCoulombEnergySharp_false, hL]; norm_num
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hω_pos : 0 < |1 * pdmCoulombEnergySharp 0 0 1 1 1 0 0 1 1 false| := by
    rw [hESharp]; exact abs_pos.mpr (by linarith)
  have hlit_neg : 1 * pdmCoulombEnergyLit 0 0 1 1 1 0 0 1 1 0 (-1) < 0 := by linarith
  exact ⟨hELit, by linarith,
    not_integrableOn_bhe_neg_omega hlit_neg (1 * 1)
      (|Real.sqrt (pdmCoulombL2 0 1 1 1)| + 1 / 2),
    hESharp, hω_pos, integrableOn_bhePolyRadialProfile_sq hω_pos _ (-(1 * 1)) 1⟩

/-- Zero-vorticity non-collapse (§4.1 / §5 Remark 1): at `Ω = 0`, `pdmCoulombEnergySharp`
collapses to `± √(m² + kz² + β²)`, independent of `nr, β₁, β₂, ℓ, α`. -/
theorem pdmCoulombEnergy_zero_vorticity_non_collapse (nr : ℕ) (ℓ α m kz β β₁ β₂ : ℝ) :
    pdmCoulombEnergySharp nr ℓ α 0 m kz β β₁ β₂ true = Real.sqrt (m ^ 2 + kz ^ 2 + β ^ 2) ∧
      pdmCoulombEnergySharp nr ℓ α 0 m kz β β₁ β₂ false =
        -Real.sqrt (m ^ 2 + kz ^ 2 + β ^ 2) := by
  rw [pdmCoulombEnergySharp_true, pdmCoulombEnergySharp_false]; simp

/-- Reduction of the §4.1 Coulombic PDM-KG energies and eigenfunctions back to the §2
Klein–Gordon oscillator (`srOscEnergySharp` and `srOscRadialEigenfun`) when
`β = β₁ = β₂ = \tilde{B} = 0` (`Eqs. \eqref{PDM-KG Coulomb psi(r)}`–`\eqref{PDM-KG Coulomb E}`).
-/
theorem pdmCoulomb_oscillator_limit (nr : ℕ) (ℓ α Ω m kz : ℝ) (posBranch : Bool)
    {ω : ℝ} (hω : 0 ≤ ω) (r : ℝ) :
    pdmCoulombEnergySharp nr ℓ α Ω m kz 0 0 0 posBranch =
        srOscEnergySharp nr ℓ α Ω m kz posBranch ∧
      srOscRadialEigenfun ω (ℓ / α) nr r =
        Real.sqrt (2 * ω ^ (1 + |ℓ / α|) * (nr.factorial : ℝ) /
            Real.Gamma (nr + |ℓ / α| + 1)) *
          bhePolyRadialProfile |ℓ / α| ω 0 ((Polynomial.genLaguerre ℝ |ℓ / α| nr).comp (X ^ 2))
            r := by
  refine ⟨?_, ?_⟩
  · cases posBranch
    · rw [pdmCoulombEnergySharp_false, srOscEnergySharp_false, pdmCoulombL2_def]
      simp [Real.sqrt_sq_eq_abs]
    · rw [pdmCoulombEnergySharp_true, srOscEnergySharp_true, pdmCoulombL2_def]
      simp [Real.sqrt_sq_eq_abs]
  · rw [srOscRadialEigenfun_def, ODE.laguerreSturmFunction_def, bhePolyRadialProfile_def]
    simp only [abs_abs, zero_mul, sub_zero, eval_comp, eval_pow, eval_X, mul_pow,
      Real.sq_sqrt hω]
    rw [show (1 / 2 : ℝ) + |ℓ / α| = |ℓ / α| + 1 / 2 by ring,
      show -(1 / 2 : ℝ) * ω * r ^ 2 = -(ω / 2) * r ^ 2 by ring]
    ring

/-- Equally mixed (§4.3) centrifugal parameter `\tilde{\ell}² = (ℓ / α)²`. -/
def pdmMixedCoulombL2 (ℓ α : ℝ) : ℝ := (ℓ / α) ^ 2
/-- Definitional unfolding of `pdmMixedCoulombL2`. -/
theorem pdmMixedCoulombL2_def (ℓ α : ℝ) : pdmMixedCoulombL2 ℓ α = (ℓ / α) ^ 2 := by rfl

/-- Reduction `pdmCoulombL2 ℓ α β₀ β₀ = pdmMixedCoulombL2 ℓ α` (`Eq. \eqref{KG-Coulomb 1}`). -/
@[simp] theorem pdmCoulombL2_diag (ℓ α β₀ : ℝ) :
    pdmCoulombL2 ℓ α β₀ β₀ = pdmMixedCoulombL2 ℓ α := by
  rw [pdmCoulombL2_def, pdmMixedCoulombL2_def]; ring

/-- Section 4.3 separation equivalence for equally mixed potentials `V = S = β₀ / r`
(`Eq. \eqref{KG-Coulomb 1}`). -/
theorem pdmKleinGordon_mixedCoulomb_iff_radialODE
    {α Ω e ℓ kz E m β β₀ B₀ : ℝ} (hα : α ≠ 0) (he : e ≠ 0)
    {R : ℝ → ℝ} {x : Fin 4 → ℝ} (hx : x ∈ srOpen) (hR : ContDiffAt ℝ 2 R (x 1)) :
    pdmKleinGordonOp (srInvMetric α Ω) (fun y ↦ α * y 1) e (coulombFourPot e β₀ B₀)
        (fun t ↦ Real.exp (4 * β * t)) 1 (-1) (pdmRadialAnsatz ℓ kz E R) x =
        (((m + coulombScalarPot β₀ (x 1)) ^ 2 : ℝ) : ℂ) * pdmRadialAnsatz ℓ kz E R x ↔
      deriv (deriv R) (x 1) +
        (-(pdmMixedCoulombL2 ℓ α - 1 / 4) / (x 1) ^ 2 - (Ω * E) ^ 2 * (x 1) ^ 2 -
          2 * E * Ω * (Ω * β₀ - pdmCoulombBTilde e B₀ α) * x 1 +
          pdmCoulombBetaTilde E m (ℓ / α) Ω β β₀ β₀ (pdmCoulombBTilde e B₀ α) / x 1 +
          pdmCoulombLambdaTilde E kz m (ℓ / α) Ω β β₀ (pdmCoulombBTilde e B₀ α)) *
          R (x 1) = 0 := by
  simpa only [pdmCoulombL2_diag] using
    pdmKleinGordon_coulombFourPot_iff_radialODE hα he hx hR (β₁ := β₀) (β₂ := β₀)

/-- Section 4.3 literal energy formula (`Eq. \eqref{Coulomb 1 energy}`). -/
def pdmMixedCoulombEnergyLit (nr : ℕ) (ℓ α Ω m kz β β₀ BTilde s : ℝ) : ℝ :=
  pdmCoulombEnergyLit nr ℓ α Ω m kz β β₀ β₀ BTilde s
/-- Definitional unfolding of `pdmMixedCoulombEnergyLit`. -/
theorem pdmMixedCoulombEnergyLit_def (nr : ℕ) (ℓ α Ω m kz β β₀ BTilde s : ℝ) :
    pdmMixedCoulombEnergyLit nr ℓ α Ω m kz β β₀ BTilde s =
      pdmCoulombEnergyLit nr ℓ α Ω m kz β β₀ β₀ BTilde s := by rfl

/-- Explicit expansion of `pdmMixedCoulombEnergyLit` with `√((ℓ / α)²) = |ℓ / α|`. -/
theorem pdmMixedCoulombEnergyLit_eq (nr : ℕ) (ℓ α Ω m kz β β₀ BTilde s : ℝ) :
    pdmMixedCoulombEnergyLit nr ℓ α Ω m kz β β₀ BTilde s =
      Ω * (2 * nr + |ℓ / α| + ℓ / α + 1) +
        s * Real.sqrt (Ω ^ 2 * (2 * nr + |ℓ / α| + ℓ / α + 1) ^ 2 + m ^ 2 + kz ^ 2 + β ^ 2 -
          4 * Ω * β₀ * BTilde) := by
  rw [pdmMixedCoulombEnergyLit_def, pdmCoulombEnergyLit_def, pdmCoulombL2_diag,
    pdmMixedCoulombL2_def, Real.sqrt_sq_eq_abs]

/-- Section 4.3 repaired normalizable energy spectrum (`β₁ = β₂ = β₀`). -/
def pdmMixedCoulombEnergySharp (nr : ℕ) (ℓ α Ω m kz β β₀ : ℝ) (posBranch : Bool) : ℝ :=
  pdmCoulombEnergySharp nr ℓ α Ω m kz β β₀ β₀ posBranch
/-- Definitional unfolding of `pdmMixedCoulombEnergySharp`. -/
theorem pdmMixedCoulombEnergySharp_def (nr : ℕ) (ℓ α Ω m kz β β₀ : ℝ) (posBranch : Bool) :
    pdmMixedCoulombEnergySharp nr ℓ α Ω m kz β β₀ posBranch =
      pdmCoulombEnergySharp nr ℓ α Ω m kz β β₀ β₀ posBranch := by rfl

/-- Explicit expansion of `pdmMixedCoulombEnergySharp` with `√((ℓ / α)²) = |ℓ / α|`. -/
theorem pdmMixedCoulombEnergySharp_eq (nr : ℕ) (ℓ α Ω m kz β β₀ : ℝ) (posBranch : Bool) :
    pdmMixedCoulombEnergySharp nr ℓ α Ω m kz β β₀ posBranch =
      if posBranch then
        |Ω| * (2 * nr + |ℓ / α| + 1) + ℓ / α * Ω +
          Real.sqrt ((|Ω| * (2 * nr + |ℓ / α| + 1) + ℓ / α * Ω) ^ 2 + m ^ 2 + kz ^ 2 + β ^ 2)
      else
        -(|Ω| * (2 * nr + |ℓ / α| + 1)) + ℓ / α * Ω -
          Real.sqrt
            ((|Ω| * (2 * nr + |ℓ / α| + 1) - ℓ / α * Ω) ^ 2 + m ^ 2 + kz ^ 2 + β ^ 2) := by
  rw [pdmMixedCoulombEnergySharp_def, pdmCoulombEnergySharp_def, pdmCoulombL2_diag,
    pdmMixedCoulombL2_def, Real.sqrt_sq_eq_abs]

/-- Quantization identity for `pdmMixedCoulombEnergySharp`. -/
theorem pdmMixedCoulombEnergySharp_quantization (nr : ℕ) (ℓ α Ω m kz β β₀ BTilde : ℝ)
    (posBranch : Bool) :
    let E := pdmMixedCoulombEnergySharp nr ℓ α Ω m kz β β₀ posBranch
    pdmCoulombLambdaTilde E kz m (ℓ / α) Ω β β₀ BTilde + (Ω * β₀ - BTilde) ^ 2 =
      2 * |Ω * E| * (2 * (nr : ℝ) + |ℓ / α| + 1) := by
  simpa [pdmMixedCoulombEnergySharp_def, pdmCoulombL2_diag, pdmMixedCoulombL2_def,
    Real.sqrt_sq_eq_abs] using
    pdmCoulombEnergySharp_quantization nr ℓ α Ω m kz β β₀ β₀ BTilde posBranch

/-- Section 4.3 Erratum #4b counterexample (`β₀ = 1, BTilde = 1`): literal
`Eq. \eqref{Coulomb 1 energy}` produces radicand `-2 < 0`, whereas `pdmMixedCoulombEnergySharp`
gives `1 + √2` and `-1 - √2`. -/
theorem pdmMixedCoulombEnergyLit_neg_discriminant_counterexample :
    let radLit := (1 : ℝ) ^ 2 * (2 * 0 + |(0 : ℝ) / 1| + 0 / 1 + 1) ^ 2 + 1 ^ 2 + 0 ^ 2 + 0 ^ 2 -
      4 * 1 * 1 * 1
    radLit = -2 ∧ radLit < 0 ∧
      pdmMixedCoulombEnergyLit 0 0 1 1 1 0 0 1 1 1 = 1 ∧
      pdmMixedCoulombEnergySharp 0 0 1 1 1 0 0 1 true = 1 + Real.sqrt 2 ∧
      pdmMixedCoulombEnergySharp 0 0 1 1 1 0 0 1 false = -1 - Real.sqrt 2 := by
  dsimp only
  have hc := pdmCoulombEnergyLit_neg_discriminant_counterexample
  rw [pdmMixedCoulombEnergyLit_def, pdmMixedCoulombEnergySharp_def,
    pdmMixedCoulombEnergySharp_def]
  simp only [pdmCoulombL2_def, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, abs_zero] at hc ⊢
  exact ⟨by norm_num, by norm_num, hc.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1⟩

end Papers.arxiv_2204_13298

end
