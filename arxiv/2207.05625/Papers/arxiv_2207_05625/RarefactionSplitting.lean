module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A.C. Alvarez, J. Bruining, D. Marchesin,
   "Nonlinear wave interactions in geochemical modeling", arXiv:2207.05625 (arXiv:2207.05625v2),
   https://arxiv.org/abs/2207.05625, DOI: https://doi.org/10.1016/j.jde.2022.12.034. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2207_05625.CompositionalFlow
public import Papers.arxiv_2207_05625.EigenpairLifting

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Rock-Adsorption Coupling, Darcy-Velocity Splitting, and Rarefaction Quadrature

Formalization of the first half of Section 6 (`Surfacecomplexx1.tex`, lines 729–758) of
A. C. Alvarez, J. Bruining, and D. Marchesin, *Nonlinear wave interactions in geochemical
modeling* (`arXiv:2207.05625v2`), proved under standard Lean axioms:

1. **Stationary vs. nonconstant rock-adsorption splitting**: contrast between the stationary
   adsorption regime (`𝒜₁ = 0`, `ℬ₁ = 0`, reducing the chemical generalized eigenproblem to the
   composition-only pencil `𝒜(y) - Λ ℬ(y)`) and nonconstant rock adsorption where `elimTau ≠ 0`
   couples water saturation `s` and fractional flow `f(s, y)` into `𝒜₁` and `ℬ₁`.
2. **Darcy-velocity decoupling and rarefaction integral curves**: degree-`1` homogeneity of
   `rightLiftCoeffA` and degree-`0` homogeneity of `rightLiftCoeffB` in Darcy velocity `u` at
   `chemicalSpeed φ f s y u Λ`, canonical rarefaction integral-curve predicates for the
   Buckley–Leverett saturation family (`\mathcal{R}_s`) and chemical families (`\mathcal{R}_Λ`),
   bridges to the full `(m + 2) × (m + 2)` characteristic eigenproblem `pencilMatrix *ᵥ dU = 0`,
   and the inflection-surface barrier preventing `\mathcal{R}_s` from crossing `s = s^*(y)`.
3. **Exponential quadrature along chemical rarefactions**: decoupled `(s(ξ), y(ξ))` coordinate
   ODEs, autonomous linear Darcy-velocity ODE `du/dξ = g(ξ) u(ξ)`, exact exponential quadrature
   `u(ξ) = u(ξ₀) exp(∫_{ξ₀}^ξ g(η) dη)`, converse differentiation, small-integral perturbation
   control, and intended-domain `m = 1` geochemical witnesses at physical porosity `φ = 1 / 2`.

## Main declarations

- `Papers.arxiv_2207_05625.chemPencil_stationary_rr`,
  `Papers.arxiv_2207_05625.chemMatA1_ne_zero_of_elimTau_ne_zero`,
  `Papers.arxiv_2207_05625.chemMatB1_ne_zero_of_elimTau_ne_zero`: stationary rock-adsorption
  reduction versus nonvanishing saturation-coupled adsorption matrices `𝒜₁` and `ℬ₁`.
- `Papers.arxiv_2207_05625.chemicalLiftCoeffG`, `Papers.arxiv_2207_05625.chemicalLiftCoeffB`,
  `Papers.arxiv_2207_05625.rightLiftCoeffA_chemicalSpeed_eq_mul`,
  `Papers.arxiv_2207_05625.rightLiftCoeffB_chemicalSpeed_eq`,
  `Papers.arxiv_2207_05625.rightLiftMatrix_chemicalSpeed_mulVec_zero`,
  `Papers.arxiv_2207_05625.rightLiftMatrix_chemicalSpeed_mulVec_last`: velocity-free lift
  coefficients `g_Λ^{n+1}(s, y)` and `g_Λ^1(s, y)` and exact Darcy-velocity scaling identities.
- `Papers.arxiv_2207_05625.IsSaturationRarefactionCurve`,
  `Papers.arxiv_2207_05625.IsSaturationContactCurve`,
  `Papers.arxiv_2207_05625.IsSaturationRarefactionCurve.pencilMatrix_mulVec_tangent_eq_zero`,
  `Papers.arxiv_2207_05625.IsSaturationRarefactionCurve.not_cross_sStar`,
  `Papers.arxiv_2207_05625.IsChemicalRarefactionCurve`,
  `Papers.arxiv_2207_05625.IsChemicalContactCurve`,
  `Papers.arxiv_2207_05625.IsChemicalRarefactionCurve.pencilMatrix_mulVec_tangent_eq_zero`,
  `Papers.arxiv_2207_05625.IsChemicalContactCurve.pencilMatrix_mulVec_tangent_eq_zero`:
  saturation and chemical rarefaction/contact integral-curve predicates, full characteristic
  eigenproblem bridges, and S-shaped inflection barrier.
- `Papers.arxiv_2207_05625.darcyVelocity_eq_mul_exp_integral_of_chemicalODE`,
  `Papers.arxiv_2207_05625.hasDerivAt_mul_exp_integral`,
  `Papers.arxiv_2207_05625.abs_darcyVelocity_sub_le_of_integral_le`,
  `Papers.arxiv_2207_05625.exists_nonconstant_adsorption_coupling_witness`,
  `Papers.arxiv_2207_05625.exists_chemicalODE_exponential_quadrature_witness`: exponential
  quadrature, small-exponent perturbation bound, and physical-domain `m = 1` witnesses.

## Source correspondence

- Stationary vs. nonconstant rock adsorption (`Surfacecomplexx1.tex`, lines 731–737):
  `chemPencil_stationary_rr`, `chemMatA1_ne_zero_of_elimTau_ne_zero`,
  `chemMatB1_ne_zero_of_elimTau_ne_zero`, `exists_nonconstant_adsorption_coupling_witness`.
- Rarefaction eigenproblem Eqs. (48)–(49), velocity-split ODE system
  Eq. (63), and exponential quadrature Eq. (64) (`Surfacecomplexx1.tex`,
  lines 286–290, 738–758): `chemicalLiftCoeffG`, `chemicalLiftCoeffB`,
  `rightLiftCoeffA_chemicalSpeed_eq_mul`, `rightLiftCoeffB_chemicalSpeed_eq`,
  `rightLiftMatrix_chemicalSpeed_mulVec_zero`, `rightLiftMatrix_chemicalSpeed_mulVec_last`,
  `IsSaturationRarefactionCurve`, `IsSaturationContactCurve`,
  `IsSaturationRarefactionCurve.pencilMatrix_mulVec_tangent_eq_zero`,
  `IsSaturationRarefactionCurve.not_cross_sStar`, `IsChemicalRarefactionCurve`,
  `IsChemicalContactCurve`,
  `IsChemicalRarefactionCurve.pencilMatrix_mulVec_tangent_eq_zero`,
  `IsChemicalRarefactionCurve.hasDerivWithinAt_s`,
  `IsChemicalRarefactionCurve.hasDerivWithinAt_y`,
  `IsChemicalRarefactionCurve.hasDerivWithinAt_u`,
  `IsChemicalContactCurve.pencilMatrix_mulVec_tangent_eq_zero`,
  `IsChemicalContactCurve.hasDerivWithinAt_s`,
  `IsChemicalContactCurve.hasDerivWithinAt_y`,
  `IsChemicalContactCurve.hasDerivWithinAt_u`,
  `darcyVelocity_eq_mul_exp_integral_of_chemicalODE`, `hasDerivAt_mul_exp_integral`,
  `abs_darcyVelocity_sub_le_of_integral_le`,
  `exists_chemicalODE_exponential_quadrature_witness`.

## Formalization Notes

- In Eqs. (63)–(64) (`Surfacecomplexx1.tex`, lines 745–753), the text writes
  both `s(0) = s^-, y(0) = y^-, u(0) = u^-` and "`u = u^-` at `ξ = ξ^-`" with lower integral
  limit `ξ^- = λ(s^-, y^-, u^-)`; `darcyVelocity_eq_mul_exp_integral_of_chemicalODE`
  parameterizes the initial wave-speed coordinate cleanly by `ξ₀ ∈ I` with initial value
  `u(ξ₀)` (recovering either `ξ₀ = ξ^-` or `ξ₀ = 0`) and uses the repaired eigenvector lift
  `rightLiftCoeffA` from `EigenpairLifting`.
-/

public noncomputable section

namespace Papers.arxiv_2207_05625

open Filter Matrix MeasureTheory Set Topology

/-! ### Stationary vs. Nonconstant Rock Adsorption Splitting -/

section RockAdsorptionSplitting

variable {m : ℕ} (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
  (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (s : ℝ) (y : EuclideanSpace ℝ (Fin m)) (u : ℝ)

/-- Under stationary rock adsorption `∀ j, fderiv ℝ (fun z ↦ rr z j) y = 0`, the reduced
chemical generalized eigenproblem at `chemicalSpeed` reduces identically to the saturation-free
composition-only pencil `chemMatA - Λ • chemMatB`. -/
theorem chemPencil_stationary_rr (hφ : φ ≠ 0) (hu : u ≠ 0) {Λ : ℝ} (hsΛ : s ≠ Λ)
    (hsf : s ≠ f s y) (hrr : ∀ j, fderiv ℝ (fun z ↦ rr z j) y = 0) (v : Fin m → ℝ) :
    reducedBlockMatrix φ rw ro rr f s y u (chemicalSpeed φ f s y u Λ) *ᵥ v = 0 ↔
      (chemMatA φ rw ro y - Λ • chemMatB φ rw ro y) *ᵥ v = 0 :=
  reducedBlockMatrix_chemicalSpeed_mulVec_eq_zero_iff_of_fderiv_eq_zero
    (rw := rw) (ro := ro) (f := f) (s := s) hφ hu hsΛ hsf hrr v

/-- Nonconstant rock adsorption couples saturation `s` and fractional flow `f(s, y)` into the
reduced chemical matrix `chemMatA1` whenever `elimTau ≠ 0`, `f s y ≠ 0`, and `s ≠ f s y`. -/
theorem chemMatA1_ne_zero_of_elimTau_ne_zero {l r : Fin m}
    (htau : elimTau φ rw ro rr y l.succ.castSucc r ≠ 0)
    (hf0 : f s y ≠ 0) (hsf : s ≠ f s y) :
    chemMatA1 φ rw ro rr f s y ≠ 0 := by
  intro hzero
  have h := congrFun (congrFun hzero l) r
  rw [chemMatA1_apply, Matrix.zero_apply, mul_eq_zero] at h
  rcases h with hdiv | hτ
  · exact hf0 ((div_eq_zero_iff.mp (neg_eq_zero.mp hdiv)).resolve_right (sub_ne_zero.mpr hsf))
  · exact htau hτ

/-- Nonconstant rock adsorption couples saturation `s` and fractional flow `f(s, y)` into
`chemMatB1` whenever `elimTau ≠ 0` and `s ≠ f s y`. -/
theorem chemMatB1_ne_zero_of_elimTau_ne_zero {l r : Fin m}
    (htau : elimTau φ rw ro rr y l.succ.castSucc r ≠ 0) (hsf : s ≠ f s y) :
    chemMatB1 φ rw ro rr f s y ≠ 0 := by
  intro hzero
  have h := congrFun (congrFun hzero l) r
  rw [chemMatB1_apply, Matrix.zero_apply, mul_eq_zero] at h
  rcases h with hdiv | hτ
  · have hinv : (1 : ℝ) / (s - f s y) = 0 := neg_eq_zero.mp hdiv
    rw [one_div, inv_eq_zero] at hinv
    exact (sub_ne_zero.mpr hsf) hinv
  · exact htau hτ

end RockAdsorptionSplitting

/-! ### Velocity Homogeneity of Lifted Chemical Eigenvectors -/

section VelocitySplitting

variable {m : ℕ} (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
  (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (s : ℝ) (y : EuclideanSpace ℝ (Fin m)) (Λ : ℝ)

/-- Velocity-normalized chemical rarefaction coefficient `g_Λ^{n+1}(s, y)` representing the last
coordinate `r_Λ^{n+1}(s, y, u) / u` of the lifted chemical right eigenvector, independent of Darcy
velocity `u`. -/
def chemicalLiftCoeffG (k : Fin m) : ℝ :=
  -(elimGamma rw ro y (Fin.last (m + 1)) k * (Λ * (s - f s y) / (s - Λ)) +
      elimVarrho rw ro y (Fin.last (m + 1)) k * ((1 - Λ) * (s - f s y) / (s - Λ)) -
      elimPi φ rw ro rr y (Fin.last (m + 1)) k * ((f s y - Λ) / (φ * (s - Λ)))) /
    elimNu rw ro y (Fin.last (m + 1))

/-- Definitional unfolding of `chemicalLiftCoeffG`. -/
theorem chemicalLiftCoeffG_def (k : Fin m) :
    chemicalLiftCoeffG φ rw ro rr f s y Λ k =
      -(elimGamma rw ro y (Fin.last (m + 1)) k * (Λ * (s - f s y) / (s - Λ)) +
          elimVarrho rw ro y (Fin.last (m + 1)) k * ((1 - Λ) * (s - f s y) / (s - Λ)) -
          elimPi φ rw ro rr y (Fin.last (m + 1)) k * ((f s y - Λ) / (φ * (s - Λ)))) /
        elimNu rw ro y (Fin.last (m + 1)) := by rfl

/-- Velocity-normalized saturation coordinate `g_Λ^1(s, y)` representing the first coordinate
`r_Λ^1(s, y, u)` of the lifted chemical right eigenvector, independent of Darcy velocity `u`. -/
def chemicalLiftCoeffB (k : Fin m) : ℝ :=
  -((fderiv ℝ (fun z ↦ rw z 0) y (EuclideanSpace.single k 1) * (Λ * (s - f s y) / (s - Λ)) +
      fderiv ℝ (fun z ↦ ro z 0) y (EuclideanSpace.single k 1) *
        ((1 - Λ) * (s - f s y) / (s - Λ)) -
      (1 - φ) * fderiv ℝ (fun z ↦ rr z 0) y (EuclideanSpace.single k 1) *
        ((f s y - Λ) / (φ * (s - Λ))) +
      rhoJump rw ro y 0 * fderiv ℝ (f s) y (EuclideanSpace.single k 1)) +
      fluxBaseMap rw ro f s y 0 * chemicalLiftCoeffG φ rw ro rr f s y Λ k) /
    (rhoJump rw ro y 0 * (deriv (fun t ↦ f t y) s - (f s y - Λ) / (s - Λ)))

/-- Definitional unfolding of `chemicalLiftCoeffB`. -/
theorem chemicalLiftCoeffB_def (k : Fin m) :
    chemicalLiftCoeffB φ rw ro rr f s y Λ k =
      -((fderiv ℝ (fun z ↦ rw z 0) y (EuclideanSpace.single k 1) * (Λ * (s - f s y) / (s - Λ)) +
          fderiv ℝ (fun z ↦ ro z 0) y (EuclideanSpace.single k 1) *
            ((1 - Λ) * (s - f s y) / (s - Λ)) -
          (1 - φ) * fderiv ℝ (fun z ↦ rr z 0) y (EuclideanSpace.single k 1) *
            ((f s y - Λ) / (φ * (s - Λ))) +
          rhoJump rw ro y 0 * fderiv ℝ (f s) y (EuclideanSpace.single k 1)) +
          fluxBaseMap rw ro f s y 0 * chemicalLiftCoeffG φ rw ro rr f s y Λ k) /
        (rhoJump rw ro y 0 * (deriv (fun t ↦ f t y) s - (f s y - Λ) / (s - Λ))) := by rfl

/-- Exact scaling identity `rightLiftCoeffA(λ_Λ) = u * chemicalLiftCoeffG` when `φ ≠ 0` and
`s ≠ Λ`. -/
theorem rightLiftCoeffA_chemicalSpeed_eq_mul {φ s Λ : ℝ} (u : ℝ) (hφ : φ ≠ 0) (hsΛ : s ≠ Λ)
    (k : Fin m) :
    rightLiftCoeffA φ rw ro rr f s y u (chemicalSpeed φ f s y u Λ) k =
      u * chemicalLiftCoeffG φ rw ro rr f s y Λ k := by
  have hsub : s - Λ ≠ 0 := sub_ne_zero.mpr hsΛ
  rw [rightLiftCoeffA_def, chemicalLiftCoeffG_def, xi2_chemicalSpeed f y u hφ hsΛ,
    xi3_chemicalSpeed f y u hφ hsΛ, chemicalSpeed_def]
  field_simp [hφ, hsub]

/-- Exact Darcy-velocity independence `rightLiftCoeffB(λ_Λ) = chemicalLiftCoeffB` whenever
`φ ≠ 0`, `u ≠ 0`, and `s ≠ Λ`. -/
theorem rightLiftCoeffB_chemicalSpeed_eq {φ s u Λ : ℝ} (hφ : φ ≠ 0) (hu : u ≠ 0) (hsΛ : s ≠ Λ)
    (k : Fin m) :
    rightLiftCoeffB φ rw ro rr f s y u (chemicalSpeed φ f s y u Λ) k =
      chemicalLiftCoeffB φ rw ro rr f s y Λ k := by
  have hsub : s - Λ ≠ 0 := sub_ne_zero.mpr hsΛ
  rw [rightLiftCoeffB_def, chemicalLiftCoeffB_def, pencilMatrix_middle,
    rightLiftCoeffA_chemicalSpeed_eq_mul rw ro rr f y u hφ hsΛ k,
    xi1_def, xi2_chemicalSpeed f y u hφ hsΛ, xi3_chemicalSpeed f y u hφ hsΛ, chemicalSpeed_def]
  have hdiv : u * (deriv (fun t ↦ f t y) s - (f s y - Λ) / (s - Λ)) =
      u * deriv (fun t ↦ f t y) s - φ * (u / φ * ((f s y - Λ) / (s - Λ))) := by
    field_simp [hφ]
  rw [← hdiv]
  rcases ne_or_eq (deriv (fun t ↦ f t y) s - (f s y - Λ) / (s - Λ)) 0 with hne | h0
  · field_simp [hφ, hsub, hu, hne]
  · simp [h0]

/-- Along any reduced eigenvector `v : Fin m → ℝ`, the first coordinate of
`rightLiftMatrix *ᵥ v` at `λ_Λ` depends only on `(s, y, v)` and not on `u`. -/
theorem rightLiftMatrix_chemicalSpeed_mulVec_zero {φ s u Λ : ℝ} (hφ : φ ≠ 0) (hu : u ≠ 0)
    (hsΛ : s ≠ Λ) (v : Fin m → ℝ) :
    (rightLiftMatrix φ rw ro rr f s y u (chemicalSpeed φ f s y u Λ) *ᵥ v) 0 =
      ∑ k : Fin m, chemicalLiftCoeffB φ rw ro rr f s y Λ k * v k := by
  rw [rightLiftMatrix_mulVec, stateVec_zero]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [rightLiftCoeffB_chemicalSpeed_eq rw ro rr f y hφ hu hsΛ k]

/-- Along any reduced eigenvector `v : Fin m → ℝ`, the last coordinate of
`rightLiftMatrix *ᵥ v` at `λ_Λ` factors as `u * ∑ k, g_Λ^{n+1}_k(s, y) v_k`. -/
theorem rightLiftMatrix_chemicalSpeed_mulVec_last {φ s Λ : ℝ} (u : ℝ) (hφ : φ ≠ 0) (hsΛ : s ≠ Λ)
    (v : Fin m → ℝ) :
    (rightLiftMatrix φ rw ro rr f s y u (chemicalSpeed φ f s y u Λ) *ᵥ v) (Fin.last (m + 1)) =
      u * ∑ k : Fin m, chemicalLiftCoeffG φ rw ro rr f s y Λ k * v k := by
  rw [rightLiftMatrix_mulVec, stateVec_last, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [rightLiftCoeffA_chemicalSpeed_eq_mul rw ro rr f y u hφ hsΛ k, mul_assoc]

end VelocitySplitting

/-! ### Rarefaction Integral Curves, Eigenproblem Bridges, and Exponential Quadrature -/

section RarefactionODEs

variable {m : ℕ}

/-- Integral curve predicate for a saturation rarefaction wave `\mathcal{R}_s`: on an
order-connected interval `I`, `(s, y, u)` is differentiable within `I` with tangent `(c, 0, 0)`
(`c ≠ 0`) and strictly increasing `saturationSpeed`. -/
def IsSaturationRarefactionCurve (φ : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (I : Set ℝ) (γ : ℝ → StateSpace m) : Prop :=
  I.OrdConnected ∧
  (∀ ξ ∈ I, ∃ c : ℝ, c ≠ 0 ∧ HasDerivWithinAt γ (c, 0, 0) I ξ) ∧
  StrictMonoOn (fun ξ ↦ saturationSpeed φ f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2) I

/-- Definitional characterization of `IsSaturationRarefactionCurve`. -/
theorem isSaturationRarefactionCurve_def (φ : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (I : Set ℝ) (γ : ℝ → StateSpace m) :
    IsSaturationRarefactionCurve φ f I γ ↔
      I.OrdConnected ∧ (∀ ξ ∈ I, ∃ c : ℝ, c ≠ 0 ∧ HasDerivWithinAt γ (c, 0, 0) I ξ) ∧
      StrictMonoOn (fun ξ ↦ saturationSpeed φ f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2) I := by rfl

@[simp, grind =]
theorem isSaturationRarefactionCurve_iff (φ : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (I : Set ℝ) (γ : ℝ → StateSpace m) :
    IsSaturationRarefactionCurve φ f I γ ↔
      I.OrdConnected ∧ (∀ ξ ∈ I, ∃ c : ℝ, c ≠ 0 ∧ HasDerivWithinAt γ (c, 0, 0) I ξ) ∧
      StrictMonoOn (fun ξ ↦ saturationSpeed φ f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2) I := by rfl

private def stateCLM_s (m : ℕ) : StateSpace m →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m) × ℝ)

private def stateCLM_y (m : ℕ) : StateSpace m →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m) × ℝ))

private def stateCLM_u (m : ℕ) : StateSpace m →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m) × ℝ))

/-- Composition `y(ξ)` is constant along any saturation rarefaction curve on an order-connected
interval `I`. -/
theorem IsSaturationRarefactionCurve.y_const {φ : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {I : Set ℝ} {γ : ℝ → StateSpace m} (hγ : IsSaturationRarefactionCurve φ f I γ)
    {ξ₀ ξ₁ : ℝ} (h₀ : ξ₀ ∈ I) (h₁ : ξ₁ ∈ I) : (γ ξ₁).2.1 = (γ ξ₀).2.1 := by
  have hderiv : ∀ ξ ∈ I, HasDerivWithinAt (fun t ↦ (γ t).2.1) 0 I ξ := fun ξ hξ ↦ by
    obtain ⟨c, _, hc⟩ := hγ.2.1 ξ hξ
    exact (stateCLM_y m).hasFDerivAt.comp_hasDerivWithinAt ξ hc
  have hle := hγ.1.convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
    (fun _ _ ↦ norm_zero.le) h₀ h₁
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

/-- Darcy velocity `u(ξ)` is constant along any saturation rarefaction curve on `I`. -/
theorem IsSaturationRarefactionCurve.u_const {φ : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {I : Set ℝ} {γ : ℝ → StateSpace m} (hγ : IsSaturationRarefactionCurve φ f I γ)
    {ξ₀ ξ₁ : ℝ} (h₀ : ξ₀ ∈ I) (h₁ : ξ₁ ∈ I) : (γ ξ₁).2.2 = (γ ξ₀).2.2 := by
  have hderiv : ∀ ξ ∈ I, HasDerivWithinAt (fun t ↦ (γ t).2.2) 0 I ξ := fun ξ hξ ↦ by
    obtain ⟨c, _, hc⟩ := hγ.2.1 ξ hξ
    exact (stateCLM_u m).hasFDerivAt.comp_hasDerivWithinAt ξ hc
  have hle := hγ.1.convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
    (fun _ _ ↦ norm_zero.le) h₀ h₁
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

/-- Saturation `s(ξ)` is continuous along any saturation rarefaction curve on `I`. -/
theorem IsSaturationRarefactionCurve.continuousOn_s {φ : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {I : Set ℝ} {γ : ℝ → StateSpace m}
    (hγ : IsSaturationRarefactionCurve φ f I γ) :
    ContinuousOn (fun t ↦ (γ t).1) I := fun ξ hξ ↦ by
  obtain ⟨c, _, hc⟩ := hγ.2.1 ξ hξ
  exact ((stateCLM_s m).hasFDerivAt.comp_hasDerivWithinAt ξ hc).continuousWithinAt

/-- Eigenproblem tangent bridge along `\mathcal{R}_s`: when `φ ≠ 0`, at every `ξ ∈ I` the
saturation rarefaction curve admits a nonzero tangent `(c, 0, 0)` within `I` whose coordinate
vector `stateVec c 0 0` lies in the right kernel of `pencilMatrix` at `saturationSpeed`. -/
theorem IsSaturationRarefactionCurve.pencilMatrix_mulVec_tangent_eq_zero {φ : ℝ}
    (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {I : Set ℝ} {γ : ℝ → StateSpace m}
    (hγ : IsSaturationRarefactionCurve φ f I γ) (hφ : φ ≠ 0) {ξ : ℝ} (hξ : ξ ∈ I) :
    ∃ c : ℝ, c ≠ 0 ∧ HasDerivWithinAt γ (c, 0, 0) I ξ ∧
      pencilMatrix φ rw ro rr f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2
        (saturationSpeed φ f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2) *ᵥ stateVec c 0 0 = 0 := by
  obtain ⟨c, hc0, hc⟩ := hγ.2.1 ξ hξ
  refine ⟨c, hc0, hc, ?_⟩
  have hvec : (stateVec c (0 : Fin m → ℝ) 0 : Fin (m + 2) → ℝ) = c • saturationEigenvector m := by
    ext j; revert j
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ']
    refine ⟨by simp, fun k ↦ ?_, by simp [(Fin.last_pos).ne']⟩
    rw [Fin.succ_castSucc, stateVec_middle]
    simp
  rw [hvec, mulVec_smul, pencilMatrix_mulVec_saturationEigenvector rw ro rr f (γ ξ).1 (γ ξ).2.1
    (γ ξ).2.2 hφ, smul_zero]

/-- No saturation rarefaction curve of a compositional S-shaped fractional flow can cross both
sides of the inflection surface `s = s^*(y)` when `u / φ > 0`: if `s(ξ₀)` and `s(ξ₂)` lie on
opposite sides of `s^*(y₀)` with `(γ ξ₂).1 ∈ (0, 1)`, the continuous saturation curve attains
`s^*(y₀)` at an intermediate `ξ₁ ∈ [ξ₀, ξ₂)` where `λ_s` achieves a strict maximum, contradicting
strict monotonicity of `λ_s` along the rarefaction. -/
theorem IsSaturationRarefactionCurve.not_cross_sStar {φ : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {sStar : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : IsParamSShapedFlow f sStar) {I : Set ℝ} {γ : ℝ → StateSpace m}
    (hγ : IsSaturationRarefactionCurve φ f I γ) {ξ₀ ξ₂ : ℝ}
    (h₀ : ξ₀ ∈ I) (h₂ : ξ₂ ∈ I) (h02 : ξ₀ ≤ ξ₂) (hpos : 0 < (γ ξ₀).2.2 / φ)
    (hs₂ : (γ ξ₂).1 ∈ Ioo 0 1)
    (hopp : ((γ ξ₀).1 < sStar (γ ξ₀).2.1 ∧ sStar (γ ξ₀).2.1 < (γ ξ₂).1) ∨
      (sStar (γ ξ₀).2.1 < (γ ξ₀).1 ∧ (γ ξ₂).1 < sStar (γ ξ₀).2.1)) : False := by
  set y₀ := (γ ξ₀).2.1
  have hcont : ContinuousOn (fun t ↦ (γ t).1) (Icc ξ₀ ξ₂) :=
    hγ.continuousOn_s.mono (fun t ht ↦ hγ.1.out h₀ h₂ ht)
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ : ∃ ξ₁ ∈ Icc ξ₀ ξ₂, (γ ξ₁).1 = sStar y₀ := by
    rcases hopp with ⟨hlt0, hlt2⟩ | ⟨hgt0, hgt2⟩
    · exact intermediate_value_Icc h02 hcont ⟨hlt0.le, hlt2.le⟩
    · exact intermediate_value_Icc' h02 hcont ⟨hgt2.le, hgt0.le⟩
  have hne2 : (γ ξ₂).1 ≠ sStar y₀ := by
    rcases hopp with ⟨_, hlt2⟩ | ⟨_, hgt2⟩
    · exact hlt2.ne'
    · exact hgt2.ne
  have hξ₁_lt : ξ₁ < ξ₂ := lt_of_le_of_ne hξ₁_mem.2 fun h ↦ hne2 (h ▸ hξ₁_eq)
  have hξ₁ : ξ₁ ∈ I := hγ.1.out h₀ h₂ hξ₁_mem
  have hlam12 : saturationSpeed φ f (γ ξ₁).1 (γ ξ₁).2.1 (γ ξ₁).2.2 <
      saturationSpeed φ f (γ ξ₂).1 (γ ξ₂).2.1 (γ ξ₂).2.2 := hγ.2.2 hξ₁ h₂ hξ₁_lt
  rw [hγ.y_const h₀ hξ₁, hγ.u_const h₀ hξ₁, hγ.y_const h₀ h₂, hγ.u_const h₀ h₂, hξ₁_eq] at hlam12
  simp only [saturationSpeed_def] at hlam12
  have hderiv_lt : deriv (fun t ↦ f t y₀) (γ ξ₂).1 < deriv (fun t ↦ f t y₀) (sStar y₀) :=
    (hf.apply y₀).deriv_lt_deriv_inflection hs₂ hne2
  have hmul : (γ ξ₀).2.2 / φ * deriv (fun t ↦ f t y₀) (γ ξ₂).1 <
      (γ ξ₀).2.2 / φ * deriv (fun t ↦ f t y₀) (sStar y₀) :=
    mul_lt_mul_of_pos_left hderiv_lt hpos
  exact hlam12.not_ge hmul.le

/-- Constant-speed contact integral curve predicate for the saturation family: on an
order-connected interval `I`, `(s, y, u)` is differentiable within `I` with tangent `(c, 0, 0)`
(`c ≠ 0`) and constant `saturationSpeed` equal to `σ`. -/
def IsSaturationContactCurve (φ : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (I : Set ℝ) (γ : ℝ → StateSpace m) (σ : ℝ) : Prop :=
  I.OrdConnected ∧
  (∀ ξ ∈ I, ∃ c : ℝ, c ≠ 0 ∧ HasDerivWithinAt γ (c, 0, 0) I ξ) ∧
  (∀ ξ ∈ I, saturationSpeed φ f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2 = σ)

/-- Definitional characterization of `IsSaturationContactCurve`. -/
theorem isSaturationContactCurve_def (φ : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (I : Set ℝ) (γ : ℝ → StateSpace m) (σ : ℝ) :
    IsSaturationContactCurve φ f I γ σ ↔
      I.OrdConnected ∧ (∀ ξ ∈ I, ∃ c : ℝ, c ≠ 0 ∧ HasDerivWithinAt γ (c, 0, 0) I ξ) ∧
      (∀ ξ ∈ I, saturationSpeed φ f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2 = σ) := by rfl

/-- Composition `y(ξ)` is constant along any saturation contact curve on an order-connected
interval `I`. -/
theorem IsSaturationContactCurve.y_const {φ : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {I : Set ℝ} {γ : ℝ → StateSpace m} {σ : ℝ}
    (hγ : IsSaturationContactCurve φ f I γ σ)
    {ξ₀ ξ₁ : ℝ} (h₀ : ξ₀ ∈ I) (h₁ : ξ₁ ∈ I) : (γ ξ₁).2.1 = (γ ξ₀).2.1 := by
  have hderiv : ∀ ξ ∈ I, HasDerivWithinAt (fun t ↦ (γ t).2.1) 0 I ξ := fun ξ hξ ↦ by
    obtain ⟨c, _, hc⟩ := hγ.2.1 ξ hξ
    exact (stateCLM_y m).hasFDerivAt.comp_hasDerivWithinAt ξ hc
  have hle := hγ.1.convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
    (fun _ _ ↦ norm_zero.le) h₀ h₁
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

/-- Darcy velocity `u(ξ)` is constant along any saturation contact curve on `I`. -/
theorem IsSaturationContactCurve.u_const {φ : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {I : Set ℝ} {γ : ℝ → StateSpace m} {σ : ℝ}
    (hγ : IsSaturationContactCurve φ f I γ σ)
    {ξ₀ ξ₁ : ℝ} (h₀ : ξ₀ ∈ I) (h₁ : ξ₁ ∈ I) : (γ ξ₁).2.2 = (γ ξ₀).2.2 := by
  have hderiv : ∀ ξ ∈ I, HasDerivWithinAt (fun t ↦ (γ t).2.2) 0 I ξ := fun ξ hξ ↦ by
    obtain ⟨c, _, hc⟩ := hγ.2.1 ξ hξ
    exact (stateCLM_u m).hasFDerivAt.comp_hasDerivWithinAt ξ hc
  have hle := hγ.1.convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
    (fun _ _ ↦ norm_zero.le) h₀ h₁
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

/-- Chemical rarefaction curve predicate for `\mathcal{R}_Λ`: on an order-connected interval `I`,
`(s, y, u)` is differentiable within `I` with tangent belonging to the lifted right-eigenvector
image `rightLiftMatrix *ᵥ v ξ` of a reduced nullvector `v ξ`, and strictly increasing
characteristic speed `chemicalSpeed φ f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2 (Λ (γ ξ).1 (γ ξ).2.1)`. -/
def IsChemicalRarefactionCurve (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (I : Set ℝ)
    (γ : ℝ → StateSpace m) (v : ℝ → Fin m → ℝ) : Prop :=
  I.OrdConnected ∧
  (∀ ξ ∈ I, ∃ dγ : StateSpace m, HasDerivWithinAt γ dγ I ξ ∧
    dγ.2.1 = WithLp.toLp 2 (v ξ) ∧
    stateVec dγ.1 dγ.2.1 dγ.2.2 =
      rightLiftMatrix φ rw ro rr f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2
        (chemicalSpeed φ f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2 (Λ (γ ξ).1 (γ ξ).2.1)) *ᵥ v ξ) ∧
  (∀ ξ ∈ I, ((chemMatA φ rw ro (γ ξ).2.1 + chemMatA1 φ rw ro rr f (γ ξ).1 (γ ξ).2.1) -
    Λ (γ ξ).1 (γ ξ).2.1 •
      (chemMatB φ rw ro (γ ξ).2.1 + chemMatB1 φ rw ro rr f (γ ξ).1 (γ ξ).2.1)) *ᵥ v ξ = 0) ∧
  StrictMonoOn
    (fun ξ ↦ chemicalSpeed φ f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2 (Λ (γ ξ).1 (γ ξ).2.1)) I

/-- Definitional characterization of `IsChemicalRarefactionCurve`. -/
theorem isChemicalRarefactionCurve_def (φ : ℝ)
    (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (I : Set ℝ)
    (γ : ℝ → StateSpace m) (v : ℝ → Fin m → ℝ) :
    IsChemicalRarefactionCurve φ rw ro rr f Λ I γ v ↔
      I.OrdConnected ∧
      (∀ ξ ∈ I, ∃ dγ : StateSpace m, HasDerivWithinAt γ dγ I ξ ∧
        dγ.2.1 = WithLp.toLp 2 (v ξ) ∧
        stateVec dγ.1 dγ.2.1 dγ.2.2 =
          rightLiftMatrix φ rw ro rr f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2
            (chemicalSpeed φ f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2
              (Λ (γ ξ).1 (γ ξ).2.1)) *ᵥ v ξ) ∧
      (∀ ξ ∈ I, ((chemMatA φ rw ro (γ ξ).2.1 + chemMatA1 φ rw ro rr f (γ ξ).1 (γ ξ).2.1) -
        Λ (γ ξ).1 (γ ξ).2.1 •
          (chemMatB φ rw ro (γ ξ).2.1 + chemMatB1 φ rw ro rr f (γ ξ).1 (γ ξ).2.1)) *ᵥ
            v ξ = 0) ∧
      StrictMonoOn
        (fun ξ ↦ chemicalSpeed φ f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2 (Λ (γ ξ).1 (γ ξ).2.1)) I := by
  rfl

@[simp, grind =]
theorem isChemicalRarefactionCurve_iff (φ : ℝ)
    (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (I : Set ℝ)
    (γ : ℝ → StateSpace m) (v : ℝ → Fin m → ℝ) :
    IsChemicalRarefactionCurve φ rw ro rr f Λ I γ v ↔
      I.OrdConnected ∧
      (∀ ξ ∈ I, ∃ dγ : StateSpace m, HasDerivWithinAt γ dγ I ξ ∧
        dγ.2.1 = WithLp.toLp 2 (v ξ) ∧
        stateVec dγ.1 dγ.2.1 dγ.2.2 =
          rightLiftMatrix φ rw ro rr f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2
            (chemicalSpeed φ f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2
              (Λ (γ ξ).1 (γ ξ).2.1)) *ᵥ v ξ) ∧
      (∀ ξ ∈ I, ((chemMatA φ rw ro (γ ξ).2.1 + chemMatA1 φ rw ro rr f (γ ξ).1 (γ ξ).2.1) -
        Λ (γ ξ).1 (γ ξ).2.1 •
          (chemMatB φ rw ro (γ ξ).2.1 + chemMatB1 φ rw ro rr f (γ ξ).1 (γ ξ).2.1)) *ᵥ
            v ξ = 0) ∧
      StrictMonoOn
        (fun ξ ↦ chemicalSpeed φ f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2 (Λ (γ ξ).1 (γ ξ).2.1)) I := by
  rfl

/-- Eigenproblem tangent bridge along `\mathcal{R}_Λ`: at any `ξ ∈ I` with nondegenerate pivots,
the chemical rarefaction curve admits a tangent vector `dγ` within `I` with middle component `v ξ`
whose coordinate vector `stateVec dγ.1 dγ.2.1 dγ.2.2` annihilates `pencilMatrix` at
`chemicalSpeed`. -/
theorem IsChemicalRarefactionCurve.pencilMatrix_mulVec_tangent_eq_zero {φ : ℝ}
    {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {I : Set ℝ}
    {γ : ℝ → StateSpace m} {v : ℝ → Fin m → ℝ}
    (hγ : IsChemicalRarefactionCurve φ rw ro rr f Λ I γ v)
    {ξ : ℝ} (hξ : ξ ∈ I) (hφ : φ ≠ 0) (hu : (γ ξ).2.2 ≠ 0)
    (hsΛ : (γ ξ).1 ≠ Λ (γ ξ).1 (γ ξ).2.1)
    (hsf : (γ ξ).1 ≠ f (γ ξ).1 (γ ξ).2.1)
    (hρ : rhoJump rw ro (γ ξ).2.1 0 ≠ 0)
    (hν : elimNu rw ro (γ ξ).2.1 (Fin.last (m + 1)) ≠ 0)
    (hξ₁ : xi1 φ f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2
      (chemicalSpeed φ f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2 (Λ (γ ξ).1 (γ ξ).2.1)) ≠ 0) :
    ∃ dγ : StateSpace m, HasDerivWithinAt γ dγ I ξ ∧
      dγ.2.1 = WithLp.toLp 2 (v ξ) ∧
      pencilMatrix φ rw ro rr f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2
        (chemicalSpeed φ f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2 (Λ (γ ξ).1 (γ ξ).2.1)) *ᵥ
          stateVec dγ.1 dγ.2.1 dγ.2.2 = 0 := by
  obtain ⟨dγ, hdγ, hy, hlift⟩ := hγ.2.1 ξ hξ
  refine ⟨dγ, hdγ, hy, ?_⟩
  rw [hlift]
  exact pencilMatrix_chemicalSpeed_mulVec_rightLiftMatrix_eq_zero hφ hu hsΛ hsf hρ hν hξ₁
    (hγ.2.2.1 ξ hξ)

/-- Along any chemical rarefaction curve with `φ ≠ 0`, `u(ξ) ≠ 0`, and `s(ξ) ≠ Λ(s(ξ), y(ξ))`,
saturation `s(ξ)` satisfies the velocity-decoupled ODE
`ds/dξ = ∑ k, chemicalLiftCoeffB ... k * v ξ k`. -/
theorem IsChemicalRarefactionCurve.hasDerivWithinAt_s {φ : ℝ}
    {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {I : Set ℝ}
    {γ : ℝ → StateSpace m} {v : ℝ → Fin m → ℝ}
    (hγ : IsChemicalRarefactionCurve φ rw ro rr f Λ I γ v)
    (hφ : φ ≠ 0) {ξ : ℝ} (hξ : ξ ∈ I) (hu : (γ ξ).2.2 ≠ 0)
    (hsΛ : (γ ξ).1 ≠ Λ (γ ξ).1 (γ ξ).2.1) :
    HasDerivWithinAt (fun t ↦ (γ t).1)
      (∑ k : Fin m, chemicalLiftCoeffB φ rw ro rr f (γ ξ).1 (γ ξ).2.1
        (Λ (γ ξ).1 (γ ξ).2.1) k * v ξ k) I ξ := by
  obtain ⟨dγ, hdγ, _, hlift⟩ := hγ.2.1 ξ hξ
  have hs : HasDerivWithinAt (fun t ↦ (γ t).1) dγ.1 I ξ :=
    (stateCLM_s m).hasFDerivAt.comp_hasDerivWithinAt ξ hdγ
  have hzero := congrFun hlift 0
  rw [stateVec_zero, rightLiftMatrix_chemicalSpeed_mulVec_zero rw ro rr f (γ ξ).2.1
    hφ hu hsΛ (v ξ)] at hzero
  rwa [← hzero]

/-- Along any chemical rarefaction curve, chemical composition `y(ξ)` satisfies the
velocity-decoupled ODE `dy/dξ = WithLp.toLp 2 (v ξ)`. -/
theorem IsChemicalRarefactionCurve.hasDerivWithinAt_y {φ : ℝ}
    {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {I : Set ℝ}
    {γ : ℝ → StateSpace m} {v : ℝ → Fin m → ℝ}
    (hγ : IsChemicalRarefactionCurve φ rw ro rr f Λ I γ v) {ξ : ℝ} (hξ : ξ ∈ I) :
    HasDerivWithinAt (fun t ↦ (γ t).2.1) (WithLp.toLp 2 (v ξ)) I ξ := by
  obtain ⟨dγ, hdγ, hy, _⟩ := hγ.2.1 ξ hξ
  rw [← hy]
  exact (stateCLM_y m).hasFDerivAt.comp_hasDerivWithinAt ξ hdγ

/-- Along any chemical rarefaction curve where `φ ≠ 0` and `s(ξ) ≠ Λ(s(ξ), y(ξ))`, the Darcy
velocity satisfies the autonomous linear ODE `du/dξ = g(ξ) * u(ξ)` with velocity-free rate
`g(ξ) = ∑ k, chemicalLiftCoeffG ... k * v ξ k`. -/
theorem IsChemicalRarefactionCurve.hasDerivWithinAt_u {φ : ℝ}
    {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {I : Set ℝ}
    {γ : ℝ → StateSpace m} {v : ℝ → Fin m → ℝ}
    (hγ : IsChemicalRarefactionCurve φ rw ro rr f Λ I γ v)
    (hφ : φ ≠ 0) (hsΛ : ∀ ξ ∈ I, (γ ξ).1 ≠ Λ (γ ξ).1 (γ ξ).2.1)
    {ξ : ℝ} (hξ : ξ ∈ I) :
    HasDerivWithinAt (fun t ↦ (γ t).2.2)
      ((∑ k : Fin m, chemicalLiftCoeffG φ rw ro rr f (γ ξ).1 (γ ξ).2.1
        (Λ (γ ξ).1 (γ ξ).2.1) k * v ξ k) * (γ ξ).2.2) I ξ := by
  obtain ⟨dγ, hdγ, _, hlift⟩ := hγ.2.1 ξ hξ
  have hu : HasDerivWithinAt (fun t ↦ (γ t).2.2) dγ.2.2 I ξ :=
    (stateCLM_u m).hasFDerivAt.comp_hasDerivWithinAt ξ hdγ
  have heq : dγ.2.2 =
      (∑ k : Fin m, chemicalLiftCoeffG φ rw ro rr f (γ ξ).1 (γ ξ).2.1
        (Λ (γ ξ).1 (γ ξ).2.1) k * v ξ k) * (γ ξ).2.2 := by
    have hlast := congrFun hlift (Fin.last (m + 1))
    rw [stateVec_last, rightLiftMatrix_chemicalSpeed_mulVec_last rw ro rr f
      (γ ξ).2.1 (γ ξ).2.2 hφ (hsΛ ξ hξ) (v ξ)] at hlast
    linarith
  rwa [← heq]

/-- Exponential quadrature formula along chemical rarefactions: if `γ` satisfies
`IsChemicalRarefactionCurve` on an order-connected set `I` with continuous rate
`g(ξ) = ∑ k, chemicalLiftCoeffG ... k * v ξ k`, `φ ≠ 0`, and `s(ξ) ≠ Λ(s(ξ), y(ξ))`, then for
every `ξ₀, ξ ∈ I`,
`u(ξ) = u(ξ₀) * Real.exp (∫ η in ξ₀..ξ, ∑ k, chemicalLiftCoeffG ... k * v η k)`. -/
theorem darcyVelocity_eq_mul_exp_integral_of_chemicalODE {φ : ℝ}
    {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {I : Set ℝ}
    {γ : ℝ → StateSpace m} {v : ℝ → Fin m → ℝ}
    (hγ : IsChemicalRarefactionCurve φ rw ro rr f Λ I γ v)
    (hφ : φ ≠ 0) (hsΛ : ∀ ξ ∈ I, (γ ξ).1 ≠ Λ (γ ξ).1 (γ ξ).2.1)
    (hg : ContinuousOn (fun ξ ↦
      ∑ k : Fin m, chemicalLiftCoeffG φ rw ro rr f (γ ξ).1 (γ ξ).2.1
        (Λ (γ ξ).1 (γ ξ).2.1) k * v ξ k) I)
    {ξ₀ ξ : ℝ} (h₀ : ξ₀ ∈ I) (hξ : ξ ∈ I) :
    (γ ξ).2.2 = (γ ξ₀).2.2 *
      Real.exp (∫ η in ξ₀..ξ,
        ∑ k : Fin m, chemicalLiftCoeffG φ rw ro rr f (γ η).1 (γ η).2.1
          (Λ (γ η).1 (γ η).2.1) k * v η k) := by
  have hode : ∀ t ∈ I, HasDerivWithinAt (fun τ ↦ (γ τ).2.2)
      ((∑ k : Fin m, chemicalLiftCoeffG φ rw ro rr f (γ t).1 (γ t).2.1
        (Λ (γ t).1 (γ t).2.1) k * v t k) • (γ t).2.2) I t := fun t ht ↦ by
    simpa only [smul_eq_mul] using hγ.hasDerivWithinAt_u hφ hsΛ ht
  simpa only [smul_eq_mul, mul_comm (γ ξ₀).2.2] using
    TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul hγ.1 hg hode h₀ hξ

/-- Constant-speed chemical contact integral curve predicate for linearly degenerate `\mathcal{R}_Λ`
fields: on an order-connected interval `I`, `(s, y, u)` is differentiable within `I` with tangent
belonging to `rightLiftMatrix *ᵥ v ξ` of a reduced nullvector `v ξ`, and constant characteristic
speed `chemicalSpeed φ f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2 (Λ (γ ξ).1 (γ ξ).2.1) = σ` on `I`. -/
def IsChemicalContactCurve (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (I : Set ℝ)
    (γ : ℝ → StateSpace m) (v : ℝ → Fin m → ℝ) (σ : ℝ) : Prop :=
  I.OrdConnected ∧
  (∀ ξ ∈ I, ∃ dγ : StateSpace m, HasDerivWithinAt γ dγ I ξ ∧
    dγ.2.1 = WithLp.toLp 2 (v ξ) ∧
    stateVec dγ.1 dγ.2.1 dγ.2.2 =
      rightLiftMatrix φ rw ro rr f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2
        (chemicalSpeed φ f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2 (Λ (γ ξ).1 (γ ξ).2.1)) *ᵥ v ξ) ∧
  (∀ ξ ∈ I, ((chemMatA φ rw ro (γ ξ).2.1 + chemMatA1 φ rw ro rr f (γ ξ).1 (γ ξ).2.1) -
    Λ (γ ξ).1 (γ ξ).2.1 •
      (chemMatB φ rw ro (γ ξ).2.1 + chemMatB1 φ rw ro rr f (γ ξ).1 (γ ξ).2.1)) *ᵥ v ξ = 0) ∧
  (∀ ξ ∈ I, chemicalSpeed φ f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2 (Λ (γ ξ).1 (γ ξ).2.1) = σ)

/-- Definitional characterization of `IsChemicalContactCurve`. -/
theorem isChemicalContactCurve_def (φ : ℝ)
    (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (I : Set ℝ)
    (γ : ℝ → StateSpace m) (v : ℝ → Fin m → ℝ) (σ : ℝ) :
    IsChemicalContactCurve φ rw ro rr f Λ I γ v σ ↔
      I.OrdConnected ∧
      (∀ ξ ∈ I, ∃ dγ : StateSpace m, HasDerivWithinAt γ dγ I ξ ∧
        dγ.2.1 = WithLp.toLp 2 (v ξ) ∧
        stateVec dγ.1 dγ.2.1 dγ.2.2 =
          rightLiftMatrix φ rw ro rr f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2
            (chemicalSpeed φ f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2
              (Λ (γ ξ).1 (γ ξ).2.1)) *ᵥ v ξ) ∧
      (∀ ξ ∈ I, ((chemMatA φ rw ro (γ ξ).2.1 + chemMatA1 φ rw ro rr f (γ ξ).1 (γ ξ).2.1) -
        Λ (γ ξ).1 (γ ξ).2.1 •
          (chemMatB φ rw ro (γ ξ).2.1 + chemMatB1 φ rw ro rr f (γ ξ).1 (γ ξ).2.1)) *ᵥ
            v ξ = 0) ∧
      (∀ ξ ∈ I, chemicalSpeed φ f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2 (Λ (γ ξ).1 (γ ξ).2.1) = σ) := by
  rfl

/-- Eigenproblem tangent bridge along a chemical contact curve: at any `ξ ∈ I` with nondegenerate
pivots, the tangent vector `dγ` within `I` annihilates `pencilMatrix` at `chemicalSpeed`. -/
theorem IsChemicalContactCurve.pencilMatrix_mulVec_tangent_eq_zero {φ : ℝ}
    {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {I : Set ℝ}
    {γ : ℝ → StateSpace m} {v : ℝ → Fin m → ℝ} {σ : ℝ}
    (hγ : IsChemicalContactCurve φ rw ro rr f Λ I γ v σ)
    {ξ : ℝ} (hξ : ξ ∈ I) (hφ : φ ≠ 0) (hu : (γ ξ).2.2 ≠ 0)
    (hsΛ : (γ ξ).1 ≠ Λ (γ ξ).1 (γ ξ).2.1)
    (hsf : (γ ξ).1 ≠ f (γ ξ).1 (γ ξ).2.1)
    (hρ : rhoJump rw ro (γ ξ).2.1 0 ≠ 0)
    (hν : elimNu rw ro (γ ξ).2.1 (Fin.last (m + 1)) ≠ 0)
    (hξ₁ : xi1 φ f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2
      (chemicalSpeed φ f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2 (Λ (γ ξ).1 (γ ξ).2.1)) ≠ 0) :
    ∃ dγ : StateSpace m, HasDerivWithinAt γ dγ I ξ ∧
      dγ.2.1 = WithLp.toLp 2 (v ξ) ∧
      pencilMatrix φ rw ro rr f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2
        (chemicalSpeed φ f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2 (Λ (γ ξ).1 (γ ξ).2.1)) *ᵥ
          stateVec dγ.1 dγ.2.1 dγ.2.2 = 0 := by
  obtain ⟨dγ, hdγ, hy, hlift⟩ := hγ.2.1 ξ hξ
  refine ⟨dγ, hdγ, hy, ?_⟩
  rw [hlift]
  exact pencilMatrix_chemicalSpeed_mulVec_rightLiftMatrix_eq_zero hφ hu hsΛ hsf hρ hν hξ₁
    (hγ.2.2.1 ξ hξ)

/-- Along any chemical contact curve with `φ ≠ 0`, `u(ξ) ≠ 0`, and `s(ξ) ≠ Λ(s(ξ), y(ξ))`,
saturation `s(ξ)` satisfies `ds/dξ = ∑ k, chemicalLiftCoeffB ... k * v ξ k`. -/
theorem IsChemicalContactCurve.hasDerivWithinAt_s {φ : ℝ}
    {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {I : Set ℝ}
    {γ : ℝ → StateSpace m} {v : ℝ → Fin m → ℝ} {σ : ℝ}
    (hγ : IsChemicalContactCurve φ rw ro rr f Λ I γ v σ)
    (hφ : φ ≠ 0) {ξ : ℝ} (hξ : ξ ∈ I) (hu : (γ ξ).2.2 ≠ 0)
    (hsΛ : (γ ξ).1 ≠ Λ (γ ξ).1 (γ ξ).2.1) :
    HasDerivWithinAt (fun t ↦ (γ t).1)
      (∑ k : Fin m, chemicalLiftCoeffB φ rw ro rr f (γ ξ).1 (γ ξ).2.1
        (Λ (γ ξ).1 (γ ξ).2.1) k * v ξ k) I ξ := by
  obtain ⟨dγ, hdγ, _, hlift⟩ := hγ.2.1 ξ hξ
  have hs : HasDerivWithinAt (fun t ↦ (γ t).1) dγ.1 I ξ :=
    (stateCLM_s m).hasFDerivAt.comp_hasDerivWithinAt ξ hdγ
  have hzero := congrFun hlift 0
  rw [stateVec_zero, rightLiftMatrix_chemicalSpeed_mulVec_zero rw ro rr f (γ ξ).2.1
    hφ hu hsΛ (v ξ)] at hzero
  rwa [← hzero]

/-- Along any chemical contact curve, composition `y(ξ)` satisfies
`dy/dξ = WithLp.toLp 2 (v ξ)`. -/
theorem IsChemicalContactCurve.hasDerivWithinAt_y {φ : ℝ}
    {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {I : Set ℝ}
    {γ : ℝ → StateSpace m} {v : ℝ → Fin m → ℝ} {σ : ℝ}
    (hγ : IsChemicalContactCurve φ rw ro rr f Λ I γ v σ) {ξ : ℝ} (hξ : ξ ∈ I) :
    HasDerivWithinAt (fun t ↦ (γ t).2.1) (WithLp.toLp 2 (v ξ)) I ξ := by
  obtain ⟨dγ, hdγ, hy, _⟩ := hγ.2.1 ξ hξ
  rw [← hy]
  exact (stateCLM_y m).hasFDerivAt.comp_hasDerivWithinAt ξ hdγ

/-- Along any chemical contact curve with `φ ≠ 0` and `s(ξ) ≠ Λ(s(ξ), y(ξ))`, Darcy velocity
satisfies `du/dξ = (∑ k, chemicalLiftCoeffG ... k * v ξ k) * u(ξ)`. -/
theorem IsChemicalContactCurve.hasDerivWithinAt_u {φ : ℝ}
    {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {I : Set ℝ}
    {γ : ℝ → StateSpace m} {v : ℝ → Fin m → ℝ} {σ : ℝ}
    (hγ : IsChemicalContactCurve φ rw ro rr f Λ I γ v σ)
    (hφ : φ ≠ 0) (hsΛ : ∀ ξ ∈ I, (γ ξ).1 ≠ Λ (γ ξ).1 (γ ξ).2.1)
    {ξ : ℝ} (hξ : ξ ∈ I) :
    HasDerivWithinAt (fun t ↦ (γ t).2.2)
      ((∑ k : Fin m, chemicalLiftCoeffG φ rw ro rr f (γ ξ).1 (γ ξ).2.1
        (Λ (γ ξ).1 (γ ξ).2.1) k * v ξ k) * (γ ξ).2.2) I ξ := by
  obtain ⟨dγ, hdγ, _, hlift⟩ := hγ.2.1 ξ hξ
  have hu : HasDerivWithinAt (fun t ↦ (γ t).2.2) dγ.2.2 I ξ :=
    (stateCLM_u m).hasFDerivAt.comp_hasDerivWithinAt ξ hdγ
  have heq : dγ.2.2 =
      (∑ k : Fin m, chemicalLiftCoeffG φ rw ro rr f (γ ξ).1 (γ ξ).2.1
        (Λ (γ ξ).1 (γ ξ).2.1) k * v ξ k) * (γ ξ).2.2 := by
    have hlast := congrFun hlift (Fin.last (m + 1))
    rw [stateVec_last, rightLiftMatrix_chemicalSpeed_mulVec_last rw ro rr f
      (γ ξ).2.1 (γ ξ).2.2 hφ (hsΛ ξ hξ) (v ξ)] at hlast
    linarith
  rwa [← heq]

/-- Converse exponential quadrature differentiation identity: defining
`u(ξ) = u₀ * Real.exp (∫ η in ξ₀..ξ, g η)` for any continuous scalar rate `g` solves
`du/dξ = u(ξ) * g(ξ)` at every `ξ`. -/
theorem hasDerivAt_mul_exp_integral {g : ℝ → ℝ} (hg : Continuous g) (ξ₀ u₀ ξ : ℝ) :
    HasDerivAt (fun τ ↦ u₀ * Real.exp (∫ η in ξ₀..τ, g η))
      ((u₀ * Real.exp (∫ η in ξ₀..ξ, g η)) * g ξ) ξ := by
  have hI : HasDerivAt (fun τ ↦ ∫ η in ξ₀..τ, g η) (g ξ) ξ :=
    (intervalIntegral.integral_hasStrictDerivAt_right (hg.intervalIntegrable ξ₀ ξ)
      (hg.stronglyMeasurableAtFilter volume (𝓝 ξ)) hg.continuousAt).hasDerivAt
  refine (hI.exp.const_mul u₀).congr_deriv ?_
  ring

/-- Exponential perturbation bound: when `|γ| ≤ ε`, the Darcy velocity variation satisfies
`|u₀ * Real.exp γ - u₀| ≤ |u₀| * (Real.exp ε - 1)`. -/
theorem abs_darcyVelocity_sub_le_of_integral_le {u₀ γ ε : ℝ} (hγ : |γ| ≤ ε) :
    |u₀ * Real.exp γ - u₀| ≤ |u₀| * (Real.exp ε - 1) := by
  rw [show u₀ * Real.exp γ - u₀ = u₀ * (Real.exp γ - 1) by ring, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg u₀)
  have h1 : γ ≤ ε := (abs_le.mp hγ).2
  have h2 : -ε ≤ γ := (abs_le.mp hγ).1
  have hε : 0 ≤ ε := (abs_nonneg γ).trans hγ
  rw [abs_le]
  constructor
  · have hpos : Real.exp (-ε) ≤ Real.exp γ := Real.exp_le_exp.mpr h2
    have hlow : 1 - Real.exp ε ≤ Real.exp (-ε) - 1 := by
      have hmul : Real.exp ε * Real.exp (-ε) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hge1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
      nlinarith [Real.exp_pos ε, sq_nonneg (Real.exp ε - 1)]
    linarith
  · linarith [Real.exp_le_exp.mpr h1]

end RarefactionODEs

/-! ### Physical-Domain Witnesses for Adsorption Coupling and Exponential Quadrature -/

section Witnesses

private lemma fderiv_coord0_linear (y : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) y
      (EuclideanSpace.single 0 1) = 1 := by
  let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ proj₀ z) proj₀ y := proj₀.hasFDerivAt
  have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) = ⇑proj₀ := rfl
  rw [heq, hd.fderiv]; simp [proj₀]

/-- Intended-domain witness for nonconstant rock adsorption coupling at porosity `φ = 1 / 2`:
for `cubicBuckleyLeverett` (`IsParamSShapedFlow`) and interior saturation `s = 1 / 4 ∈ (0, 1)`,
`elimTau` is nonzero at `y = 0` and both `chemMatA1` and `chemMatB1` are nonzero, preventing
reduction of the chemical eigenproblem to `y`-only matrices. -/
theorem exists_nonconstant_adsorption_coupling_witness :
    ∃ (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ)
      (f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)),
      0 < φ ∧ φ < 1 ∧ (∃ sStar, IsParamSShapedFlow f sStar) ∧ s ∈ Ioo 0 1 ∧
      elimTau φ rw ro rr y (1 : Fin 3) 0 ≠ 0 ∧
      chemMatA1 φ rw ro rr f s y ≠ 0 ∧
      chemMatB1 φ rw ro rr f s y ≠ 0 := by
  let φ : ℝ := 1 / 2
  let rw : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ := fun _ ↦ stateVec 1 0 0
  let ro : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ := fun _ ↦ stateVec 0 0 1
  let rr : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ :=
    fun z ↦ stateVec 0 (fun _ ↦ z.ofLp 0) (z.ofLp 0)
  let f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun t _ ↦ ConservationLaw.cubicBuckleyLeverett t
  let s : ℝ := 1 / 4
  let y : EuclideanSpace ℝ (Fin 1) := 0
  have h1 : (1 : Fin 3) = (0 : Fin 1).succ.castSucc := rfl
  have hτ : elimTau φ rw ro rr y (0 : Fin 1).succ.castSucc 0 = 1 / 2 := by
    simp only [elimTau_def, elimPi_def, elimNu_def, rhoJump_def, φ, rw, ro, rr, y,
      stateVec_zero, stateVec_middle, stateVec_last, sub_zero, mul_one, one_mul, mul_zero]
    rw [fderiv_coord0_linear y]
    norm_num
  refine ⟨φ, rw, ro, rr, f, s, y, by norm_num [φ], by norm_num [φ],
    ⟨fun _ ↦ 1 / 2, fun _ ↦ ConservationLaw.isSShapedFlow_cubicBuckleyLeverett⟩,
    ⟨by norm_num [s], by norm_num [s]⟩, ?_, ?_, ?_⟩
  · rw [h1, hτ]; norm_num
  · exact chemMatA1_ne_zero_of_elimTau_ne_zero φ rw ro rr f s y (l := 0) (r := 0)
      (by rw [hτ]; norm_num)
      (by norm_num [f, s, ConservationLaw.cubicBuckleyLeverett_def])
      (by norm_num [f, s, ConservationLaw.cubicBuckleyLeverett_def])
  · exact chemMatB1_ne_zero_of_elimTau_ne_zero φ rw ro rr f s y (l := 0) (r := 0)
      (by rw [hτ]; norm_num)
      (by norm_num [f, s, ConservationLaw.cubicBuckleyLeverett_def])

/-- Explicit `m = 1` (`Fin 3`) chemical rarefaction ODE and exponential quadrature witness at
physical porosity `φ = 1 / 2` with `IsParamSShapedFlow` (`cubicBuckleyLeverett`):
`s(ξ) = 1 / 4 ∈ (0, 1)`, `y(ξ) = e₀ • (ξ - 1 / 2)`, `u(ξ) = exp (2 * (ξ - 1 / 2))` solves
`IsChemicalRarefactionCurve` on `Icc (1 / 2) 1` at `Λ(s, y) = 0` with reduced eigenvector `v = 1`,
`g_0^{n+1} = 2`, full characteristic eigenproblem tangent annihilation, and explicit quadrature
`u(ξ) = u(1 / 2) * exp (∫ η in (1 / 2)..ξ, 2)` with `u(1 / 2) = 1` and `u(1) = exp 1`. -/
theorem exists_chemicalODE_exponential_quadrature_witness :
    ∃ (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ)
      (f Λ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (γ : ℝ → StateSpace 1) (v : ℝ → Fin 1 → ℝ),
      0 < φ ∧ φ < 1 ∧ (∃ sStar, IsParamSShapedFlow f sStar) ∧
      IsChemicalRarefactionCurve φ rw ro rr f Λ (Icc (1 / 2) 1) γ v ∧
      (∀ ξ ∈ Icc (1 / 2) 1, ∃ dγ : StateSpace 1,
        HasDerivWithinAt γ dγ (Icc (1 / 2) 1) ξ ∧
        pencilMatrix φ rw ro rr f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2
          (chemicalSpeed φ f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2 (Λ (γ ξ).1 (γ ξ).2.1)) *ᵥ
            stateVec dγ.1 dγ.2.1 dγ.2.2 = 0) ∧
      (∀ ξ ∈ Icc (1 / 2) 1,
        (γ ξ).2.2 = (γ (1 / 2)).2.2 *
          Real.exp (∫ η in (1 / 2)..ξ,
            ∑ k : Fin 1, chemicalLiftCoeffG φ rw ro rr f (γ η).1 (γ η).2.1
              (Λ (γ η).1 (γ η).2.1) k * v η k)) ∧
      (γ 1).2.2 = Real.exp 1 ∧ (γ (1 / 2)).2.2 = 1 := by
  let φ : ℝ := 1 / 2
  let rw : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ := fun _ ↦ stateVec (-27) 0 0
  let ro : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ :=
    fun z ↦ stateVec 5 0 (Real.exp (-(9 / 2) * z.ofLp 0))
  let rr : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ := fun _ _ ↦ 0
  let f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun t _ ↦ ConservationLaw.cubicBuckleyLeverett t
  let Λ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
  let γ : ℝ → StateSpace 1 := fun ξ ↦
    (1 / 4, WithLp.toLp 2 (fun _ : Fin 1 ↦ ξ - 1 / 2), Real.exp (2 * (ξ - 1 / 2)))
  let v : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
  have hf_val (ξ : ℝ) : f (γ ξ).1 (γ ξ).2.1 = 5 / 32 := by
    norm_num [f, γ, ConservationLaw.cubicBuckleyLeverett_def]
  have hfderiv (ξ : ℝ) : deriv (fun t ↦ f t (γ ξ).2.1) (1 / 4) = 9 / 8 := by
    change deriv ConservationLaw.cubicBuckleyLeverett (1 / 4) = 9 / 8
    norm_num [ConservationLaw.deriv_cubicBuckleyLeverett]
  have hro_last_deriv (y : EuclideanSpace ℝ (Fin 1)) :
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-(9 / 2) * z.ofLp 0)) y
        (EuclideanSpace.single 0 1) = -(9 / 2) * Real.exp (-(9 / 2) * y.ofLp 0) := by
    let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
    have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ -(9 / 2 : ℝ) * proj₀ z)
        ((-(9 / 2 : ℝ)) • proj₀) y := proj₀.hasFDerivAt.const_mul (-(9 / 2 : ℝ))
    have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-(9 / 2) * z.ofLp 0)) =
        fun z ↦ Real.exp (-(9 / 2 : ℝ) * proj₀ z) := rfl
    rw [heq, hlin.exp.fderiv]
    simp [proj₀]; ring
  have hcoeffG (ξ : ℝ) :
      chemicalLiftCoeffG φ rw ro rr f (γ ξ).1 (γ ξ).2.1 (Λ (γ ξ).1 (γ ξ).2.1) 0 = 2 := by
    simp only [chemicalLiftCoeffG_def, hf_val ξ, φ, γ, Λ, rw, ro, rr, elimGamma_def,
      elimVarrho_def, elimPi_def, elimNu_def, rhoJump_def, stateVec_zero, stateVec_last,
      fderiv_const_apply, zero_apply, sub_zero, zero_mul]
    rw [hro_last_deriv]
    set E := Real.exp (-(9 / 2) * (WithLp.toLp 2 (fun _ : Fin 1 ↦ ξ - 1 / 2)).ofLp 0)
    have hE : E ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hE]; ring
  have hcoeffB (ξ : ℝ) :
      chemicalLiftCoeffB φ rw ro rr f (γ ξ).1 (γ ξ).2.1 (Λ (γ ξ).1 (γ ξ).2.1) 0 = 0 := by
    rw [chemicalLiftCoeffB_def, hf_val ξ, hcoeffG ξ]
    dsimp only [φ, γ, Λ, rw, ro, rr, f]
    simp only [fderiv_const_apply, zero_apply, mul_zero, add_zero, sub_zero, zero_mul, zero_div,
      fluxBaseMap_def, rhoJump_def, stateVec_zero]
    norm_num [ConservationLaw.cubicBuckleyLeverett_def, ConservationLaw.deriv_cubicBuckleyLeverett]
  have hdγ (ξ : ℝ) :
      HasDerivAt γ (0, WithLp.toLp 2 (fun _ : Fin 1 ↦ 1), 2 * Real.exp (2 * (ξ - 1 / 2))) ξ := by
    have hy' : HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t - 1 / 2))
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)) ξ := by
      let u₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)
      have heq : (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t - 1 / 2)) =
          fun t : ℝ ↦ (t - 1 / 2) • u₁ := by ext t k; simp [u₁]
      rw [heq]
      simpa [u₁] using (((hasDerivAt_id' ξ).sub_const (1 / 2 : ℝ)).smul_const u₁)
    have hu' : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * (t - 1 / 2)))
        (2 * Real.exp (2 * (ξ - 1 / 2))) ξ := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 2 * (t - 1 / 2)) 2 ξ := by
        simpa using ((hasDerivAt_id' ξ).sub_const (1 / 2 : ℝ)).const_mul 2
      simpa [mul_comm] using hlin.exp
    exact (hasDerivAt_const ξ (1 / 4 : ℝ)).prodMk (hy'.prodMk hu')
  have hφ0 : φ ≠ 0 := by norm_num [φ]
  have hcurve : IsChemicalRarefactionCurve φ rw ro rr f Λ (Icc (1 / 2) 1) γ v := by
    refine ⟨ordConnected_Icc, fun ξ _ ↦ ?_, fun ξ _ ↦ ?_, ?_⟩
    · refine ⟨(0, WithLp.toLp 2 (fun _ : Fin 1 ↦ 1), 2 * Real.exp (2 * (ξ - 1 / 2))),
        (hdγ ξ).hasDerivWithinAt, rfl, ?_⟩
      ext j; revert j
      rw [Fin.forall_fin_succ, Fin.forall_fin_succ']
      refine ⟨?_, fun k ↦ ?_, ?_⟩
      · rw [stateVec_zero, rightLiftMatrix_chemicalSpeed_mulVec_zero rw ro rr f
          (γ ξ).2.1 hφ0 (Real.exp_pos _).ne' (by norm_num [γ, Λ]) (v ξ), Fin.sum_univ_one]
        simp [hcoeffB ξ]
      · rw [Subsingleton.elim k 0, Fin.succ_castSucc, stateVec_middle,
          rightLiftMatrix_mulVec, stateVec_middle]
      · simp only [Fin.succ_last, stateVec_last]
        rw [rightLiftMatrix_chemicalSpeed_mulVec_last rw ro rr f
          (γ ξ).2.1 (γ ξ).2.2 hφ0 (by norm_num [γ, Λ]) (v ξ), Fin.sum_univ_one, hcoeffG ξ]
        simp only [γ, v, Fin.isValue, mul_one]; ring
    · ext l; rw [Subsingleton.elim l 0, Pi.zero_apply, mulVec, dotProduct, Fin.sum_univ_one]
      simp only [Matrix.sub_apply, Matrix.add_apply, chemMatA_apply, chemMatA1_apply,
        elimVarsigma_def, elimTau_def, elimVarrho_def, elimPi_def, elimNu_def, rhoJump_def,
        φ, Λ, rw, ro, rr, γ, v, stateVec_zero, stateVec_middle, stateVec_last, fderiv_const_apply,
        zero_apply, zero_smul]
      norm_num
    · intro a _ b _ hab
      simp only [chemicalSpeed_def, hf_val a, hf_val b, φ, γ, Λ, sub_zero]
      have hpos : (0 : ℝ) < (5 / 32 : ℝ) / (1 / 4 : ℝ) := by norm_num
      have hexp : Real.exp (2 * (a - 1 / 2)) / (1 / 2) < Real.exp (2 * (b - 1 / 2)) / (1 / 2) := by
        linarith [Real.exp_lt_exp.mpr (show 2 * (a - 1 / 2) < 2 * (b - 1 / 2) by linarith)]
      exact mul_lt_mul_of_pos_right hexp hpos
  have hpencil : ∀ ξ ∈ Icc (1 / 2 : ℝ) 1, ∃ dγ : StateSpace 1,
      HasDerivWithinAt γ dγ (Icc (1 / 2) 1) ξ ∧
      pencilMatrix φ rw ro rr f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2
        (chemicalSpeed φ f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2 (Λ (γ ξ).1 (γ ξ).2.1)) *ᵥ
          stateVec dγ.1 dγ.2.1 dγ.2.2 = 0 := by
    intro ξ hξ
    have hν : elimNu rw ro (γ ξ).2.1 (Fin.last 2) ≠ 0 := by
      simp only [elimNu_def, rw, ro, stateVec_zero, stateVec_last, zero_mul, sub_zero]
      exact mul_ne_zero (by norm_num) (Real.exp_pos _).ne'
    have hξ₁ : xi1 φ f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2
        (chemicalSpeed φ f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2 (Λ (γ ξ).1 (γ ξ).2.1)) ≠ 0 := by
      rw [xi1_def, chemicalSpeed_def, hf_val ξ]
      have hfd : deriv (fun t ↦ f t (γ ξ).2.1) (γ ξ).1 = 9 / 8 := hfderiv ξ
      rw [hfd]; simp only [φ, γ, Λ]
      have hexp : Real.exp (2 * (ξ - 1 / 2)) ≠ 0 := (Real.exp_pos _).ne'
      intro h0; apply hexp; linarith
    obtain ⟨dγ, hd, _, hp⟩ := hcurve.pencilMatrix_mulVec_tangent_eq_zero hξ hφ0
      (Real.exp_pos _).ne' (by norm_num [γ, Λ]) (by rw [hf_val ξ]; norm_num [γ])
      (by norm_num [rhoJump_def, rw, ro]) hν hξ₁
    exact ⟨dγ, hd, hp⟩
  have hquad : ∀ ξ ∈ Icc (1 / 2 : ℝ) 1,
      (γ ξ).2.2 = (γ (1 / 2)).2.2 *
        Real.exp (∫ η in (1 / 2)..ξ,
          ∑ k : Fin 1, chemicalLiftCoeffG φ rw ro rr f (γ η).1 (γ η).2.1
            (Λ (γ η).1 (γ η).2.1) k * v η k) := by
    intro ξ hξ
    refine darcyVelocity_eq_mul_exp_integral_of_chemicalODE hcurve hφ0
      (fun t _ ↦ by norm_num [γ, Λ]) ?_ (left_mem_Icc.mpr (by norm_num)) hξ
    have heq : (fun t ↦
        ∑ k : Fin 1, chemicalLiftCoeffG φ rw ro rr f (γ t).1 (γ t).2.1
          (Λ (γ t).1 (γ t).2.1) k * v t k) = fun _ ↦ (2 : ℝ) := by
      ext t; rw [Fin.sum_univ_one, hcoeffG t]; simp [v]
    rw [heq]; exact continuousOn_const
  exact ⟨φ, rw, ro, rr, f, Λ, γ, v, by norm_num [φ], by norm_num [φ],
    ⟨fun _ ↦ 1 / 2, fun _ ↦ ConservationLaw.isSShapedFlow_cubicBuckleyLeverett⟩,
    hcurve, hpencil, hquad, by simp only [γ]; norm_num, by simp [γ]⟩

end Witnesses

end Papers.arxiv_2207_05625
