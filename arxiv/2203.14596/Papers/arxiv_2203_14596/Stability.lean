module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Bourgeois, Pascal Tremblin, Samuel
   Kokh, Thomas Padioleau, "Recasting an operator splitting solver into a standard finite volume
   flux-based algorithm. The case of a Lagrange-Projection-type method for gas dynamics",
   arXiv:2203.14596v2, https://arxiv.org/abs/2203.14596v2. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14596.EOS
public import Papers.arxiv_2203_14596.Schemes
public import Papers.arxiv_2203_14596.SchemesExtensions
public import Papers.arxiv_2203_14596.PressureRiemann

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability of the Pressure Substep, Advection Substep, Full FSLP, and MUSCL Schemes

Formalization of the admissibility preservation and discrete entropy stability results of
Bourgeois–Tremblin–Kokh–Padioleau, *Recasting an operator splitting solver into a standard finite
volume flux-based algorithm. The case of a Lagrange-Projection-type method for gas dynamics*
(`arXiv:2203.14596`), covering Sections 5.3, 5.4, 5.5, and 6.2. Companion counterexamples and
non-degenerate intended-domain witnesses live in `Papers.«arxiv-2203.14596».StabilityWitnesses`.

## Main declarations

* Bridge identities: `Papers.«arxiv-2203.14596».interfaceVel_eq_rpUStar`,
  `Papers.«arxiv-2203.14596».interfacePress_eq_rpPiStarTheta`,
  `Papers.«arxiv-2203.14596».interfaceVelAt_eq_rpUStar`,
  `Papers.«arxiv-2203.14596».interfacePressAt_eq_rpPiStarTheta`.
* Pressure substep stability (Section 5.3):
  `Papers.«arxiv-2203.14596».pressureStep_eq_convexCombo`,
  `Papers.«arxiv-2203.14596».pressureStep_stability`.
* Advection substep stability (Section 5.4):
  `Papers.«arxiv-2203.14596».uPos`, `Papers.«arxiv-2203.14596».uNeg`,
  `Papers.«arxiv-2203.14596».advectionStepState_eq_linearCombo`,
  `Papers.«arxiv-2203.14596».advectionStep_admissible`,
  `Papers.«arxiv-2203.14596».advection_specific_convexCombo`,
  `Papers.«arxiv-2203.14596».advectionStep_entropy_ineq`.
* Full FSLP scheme stability (Section 5.5):
  `Papers.«arxiv-2203.14596».fslp_stability`.
* Second-order MUSCL–FSLP admissibility (Section 6.2):
  `Papers.«arxiv-2203.14596».musclFslpStep_admissible`,
  `Papers.«arxiv-2203.14596».musclFslpStep_conservative_admissible`.

## Source correspondence

Corresponds to `main.tex`:
* Section 5.3 ("Stability of the pressure step", `\label{pressure CFL}`,
  `\label{prop:stab pressure}`, `\label{ineq pressure}`): `pressureStep_eq_convexCombo` and
  `pressureStep_stability`.
* Section 5.4 ("Stability of the advection step", `\label{CFL Advection}`,
  `\label{prop:stab advection}`, `\label{eq: positive combination advection}`,
  `\label{advection entropy}`): `uPos`, `uNeg`, `advectionStepState_eq_linearCombo`,
  `advectionStep_admissible`, `advection_specific_convexCombo`, and `advectionStep_entropy_ineq`.
* Section 5.5 ("Stability of the FSLP method", `\label{entropy inequality bla}`):
  `fslp_stability`.
* Section 6.2 ("Extension to higher order", `\label{eq:O2}`, `\label{CFL unsplit 2}`):
  `musclFslpStep_admissible` and `musclFslpStep_conservative_admissible`.

## Formalization notes

* In Section 5.3 (`\label{prop:stab pressure}`) and Section 5.5, the hypothesis `\eqref{def a}`
  ($a_{j+1/2} = K \max(\rho_j c_j, \rho_{j+1} c_{j+1})$ with $K > 1$) is stated as sufficient
  for the pressure-step subcharacteristic condition; in fact `K = 11 / 10` can fail the
  subcharacteristic bound across a strong compression wave and violate total discrete entropy
  (`StabilityWitnesses.lean`, `not_pressureStep_entropy_without_subchar`). The theorem
  `pressureStep_stability` assumes the full interval subcharacteristic condition directly on `a j`.
* In Section 5.4 (`\label{CFL Advection}`) and Section 4 (`\label{CFL unsplit}`), the printed
  advection CFL condition swaps the interface indices inside the maximum, writing
  $(u^*_{j-1/2})^+ - (u^*_{j+1/2})^-$ instead of $(u^*_{j+1/2})^+ - (u^*_{j-1/2})^-$. The
  printed condition allows negative densities (`StabilityWitnesses.lean`,
  `not_advectionStep_pos_of_printed_cfl`), whereas the repaired bound
  $(u^*_{j+1/2})^+ - (u^*_{j-1/2})^-$ ensures positivity and entropy stability
  (`advectionStep_admissible`, `advectionStep_entropy_ineq`, `fslp_stability`).
* In Section 5.5, the proof sets $\alpha c_j = (1 - \alpha) v_j = v_j + c_j$, omitting the
  factor $1$ on the right-hand side and leaving $\alpha$ undefined when $v_{\max} = 0$, and later
  writes $\rho_j^{n+1} = (\rho_j^A + \rho_j^P) / 2$ instead of the general $\alpha$-combination.
  The theorem `fslp_stability` picks $\alpha = (1 + (\Delta t / \Delta x) c_{\max} -
  (\Delta t / \Delta x) v_{\max}) / 2 \in (0, 1)$, which works uniformly for all $v_{\max} \ge 0$.
* In Section 6.2 (`\label{eq:O2}`, `\label{CFL unsplit 2}`), primitive-variable minmod
  reconstruction breaks cell-average midpoint conservation and can produce negative total/internal
  energy under the half-CFL condition (`StabilityWitnesses.lean`,
  `not_primMusclFslpStep_admissible_of_half_cfl`), and componentwise conservative minmod can
  reconstruct non-admissible traces without an explicit trace-admissibility check
  (`not_musclStateLeft_admissible_of_admissible`); `musclFslpStep_admissible` and
  `musclFslpStep_conservative_admissible` state the sharp midpoint, trace-admissibility, and
  subdivided-grid half-CFL conditions.
-/

@[expose] public section

namespace Papers.arxiv_2203_14596

open Set

/-! ### Private convexity and arithmetic helpers -/

private lemma convex_convexCombo3 {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Set E} (hD : Convex ℝ D) {xL x0 xR : E} (hxL : xL ∈ D) (hx0 : x0 ∈ D) (hxR : xR ∈ D)
    {wL w0 wR : ℝ} (hwL : 0 ≤ wL) (hw0 : 0 ≤ w0) (hwR : 0 ≤ wR) (hsum : wL + w0 + wR = 1) :
    wL • xL + w0 • x0 + wR • xR ∈ D := by
  rcases eq_or_lt_of_le (add_nonneg hwL hwR) with hs0 | hspos
  · have hL0 : wL = 0 := by linarith
    have hR0 : wR = 0 := by linarith
    have hw0_1 : w0 = 1 := by linarith
    simpa [hL0, hR0, hw0_1] using hx0
  · have hxLR : (wL / (wL + wR)) • xL + (wR / (wL + wR)) • xR ∈ D := by
      refine hD hxL hxR (div_nonneg hwL hspos.le) (div_nonneg hwR hspos.le) ?_
      rw [← add_div, div_self hspos.ne']
    have hrew : wL • xL + w0 • x0 + wR • xR =
        (wL + wR) • ((wL / (wL + wR)) • xL + (wR / (wL + wR)) • xR) + w0 • x0 := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hspos.ne',
        mul_div_cancel₀ _ hspos.ne']
      abel
    rw [hrew]
    exact hD hxLR hx0 hspos.le hw0 (by linarith)

private lemma concaveOn_convexCombo3 {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Set E} {f : E → ℝ} (hf : ConcaveOn ℝ D f) {xL x0 xR : E}
    (hxL : xL ∈ D) (hx0 : x0 ∈ D) (hxR : xR ∈ D) {wL w0 wR : ℝ}
    (hwL : 0 ≤ wL) (hw0 : 0 ≤ w0) (hwR : 0 ≤ wR) (hsum : wL + w0 + wR = 1) :
    wL * f xL + w0 * f x0 + wR * f xR ≤ f (wL • xL + w0 • x0 + wR • xR) := by
  rcases eq_or_lt_of_le (add_nonneg hwL hwR) with hs0 | hspos
  · have hL0 : wL = 0 := by linarith
    have hR0 : wR = 0 := by linarith
    have hw0_1 : w0 = 1 := by linarith
    simp [hL0, hR0, hw0_1]
  · have hxLR : (wL / (wL + wR)) • xL + (wR / (wL + wR)) • xR ∈ D := by
      refine hf.1 hxL hxR (div_nonneg hwL hspos.le) (div_nonneg hwR hspos.le) ?_
      rw [← add_div, div_self hspos.ne']
    have h1 := hf.2 hxL hxR (div_nonneg hwL hspos.le) (div_nonneg hwR hspos.le)
      (by rw [← add_div, div_self hspos.ne'])
    have h2 := hf.2 hxLR hx0 hspos.le hw0 (by linarith)
    have hrew : wL • xL + w0 • x0 + wR • xR =
        (wL + wR) • ((wL / (wL + wR)) • xL + (wR / (wL + wR)) • xR) + w0 • x0 := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hspos.ne',
        mul_div_cancel₀ _ hspos.ne']
      abel
    rw [hrew]
    have h1' : wL * f xL + wR * f xR ≤
        (wL + wR) * f ((wL / (wL + wR)) • xL + (wR / (wL + wR)) • xR) := by
      have hm := mul_le_mul_of_nonneg_left h1 hspos.le
      simp only [smul_eq_mul] at hm
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hspos.ne',
        ← mul_assoc, mul_div_cancel₀ _ hspos.ne'] at hm
      exact hm
    simp only [smul_eq_mul] at h2
    linarith

private lemma internalEnergyDensity_mul_state {ρ u E : ℝ} (hρ : ρ ≠ 0) :
    internalEnergyDensity (ρ, ρ * u, ρ * E) = ρ * (E - u ^ 2 / 2) := by
  rw [internalEnergyDensity_mk]
  field_simp [hρ]

private lemma admissibleSet_mul_state {ρ u E : ℝ} (hρ : 0 < ρ) (he : 0 < E - u ^ 2 / 2) :
    (ρ, ρ * u, ρ * E) ∈ admissibleSet := by
  rw [mem_admissibleSet_iff, internalEnergyDensity_mul_state hρ.ne']
  exact ⟨hρ, mul_pos hρ he⟩

private lemma entropyFunctional_mul_state (eos : WeylEOS) {ρ τ u E : ℝ} (hρ : 0 < ρ) :
    entropyFunctional eos (ρ, ρ * τ, ρ * u, ρ * E) = ρ * eos.sEOS τ (E - u ^ 2 / 2) := by
  rw [entropyFunctional_mk, mul_div_cancel_left₀ _ hρ.ne',
    internalEnergyDensity_mul_state hρ.ne', mul_div_cancel_left₀ _ hρ.ne']

private lemma entropyFunctional_unit_vol (eos : WeylEOS) (U : ℝ × ℝ × ℝ) :
    entropyFunctional eos (U.1, 1, U.2.1, U.2.2) = U.1 * stateEntropy eos U := by
  rw [entropyFunctional_mk, stateEntropy_def, specificInternalEnergy_def]

/-! ### 1. Bridge lemmas between `Schemes` and `PressureRiemann` -/

/-- Identification of the finite-volume interface velocity `interfaceVel` with the approximate
Riemann solver intermediate velocity `rpUStar`. -/
theorem interfaceVel_eq_rpUStar (uL uR pL pR ρL ρR φL φR a : ℝ) :
    interfaceVel uL uR pL pR ρL ρR φL φR a =
      rpUStar uL pL ρL φL uR pR ρR φR a := by
  rw [interfaceVel_def, rpUStar_def, rpPiJump_def]
  ring

/-- Identification of the finite-volume interface pressure `interfacePress` with the low-Mach
approximate Riemann solver pressure `rpPiStarTheta`. -/
theorem interfacePress_eq_rpPiStarTheta (uL uR pL pR a θ : ℝ) :
    interfacePress uL uR pL pR a θ = rpPiStarTheta uL pL uR pR a θ := rfl

/-- Interface-indexed identification of `interfaceVelAt` with `rpUStar`. -/
theorem interfaceVelAt_eq_rpUStar (U : ℤ → ℝ × ℝ × ℝ) (p φ a : ℤ → ℝ) (k : ℤ) :
    interfaceVelAt U p φ a k =
      rpUStar (velocity (U k)) (p k) (U k).1 (φ k) (velocity (U (k + 1))) (p (k + 1))
        (U (k + 1)).1 (φ (k + 1)) (a k) :=
  interfaceVel_eq_rpUStar _ _ _ _ _ _ _ _ _

/-- Interface-indexed identification of `interfacePressAt` with `rpPiStarTheta`. -/
theorem interfacePressAt_eq_rpPiStarTheta (U : ℤ → ℝ × ℝ × ℝ) (p a θ : ℤ → ℝ) (k : ℤ) :
    interfacePressAt U p a θ k =
      rpPiStarTheta (velocity (U k)) (p k) (velocity (U (k + 1))) (p (k + 1)) (a k) (θ k) :=
  rfl

/-! ### 2. Stability of the pressure step (Section 5.3) -/

/-- Convex-combination decomposition of the pressure-substep update
$(\rho_j^P, (\rho\mathcal{T})_j^P, (\rho u)_j^P, (\rho E)_j^P)$ in terms of the cell-$j$ initial
state and the adjacent $\theta$-modified approximate Riemann star states at interfaces $j - 1$
and $j$ under the pressure CFL condition. -/
theorem pressureStep_eq_convexCombo {α dt dx : ℝ}
    (hα : 0 < α) (hdt : 0 < dt) (hdx : 0 < dx)
    (U : ℤ → ℝ × ℝ × ℝ) (p φ a θ : ℤ → ℝ) (j : ℤ)
    (hρ : 0 < (U j).1) (haL : 0 < a (j - 1)) (haR : 0 < a j)
    (hcflL : α⁻¹ * (dt / dx) *
      max (1 / (U (j - 1)).1) (1 / (U (j - 1 + 1)).1) * a (j - 1) ≤ 1 / 2)
    (hcflR : α⁻¹ * (dt / dx) *
      max (1 / (U j).1) (1 / (U (j + 1)).1) * a j ≤ 1 / 2) :
    let uL := interfaceVelAt U p φ a (j - 1)
    let uR := interfaceVelAt U p φ a j
    let UP := pressureStepState α dt dx U p φ a θ j
    let rhoTauP := pressureStepRhoTau α dt dx uL uR
    let wL : ℝ := α⁻¹ * (dt / dx) * a (j - 1) / (U j).1
    let wR : ℝ := α⁻¹ * (dt / dx) * a j / (U j).1
    let w0 : ℝ := 1 - wL - wR
    let tauStarL := rpTauRStar (U (j - 1)).1 (velocity (U (j - 1))) (p (j - 1)) (φ (j - 1))
      (U j).1 (velocity (U j)) (p j) (φ j) (a (j - 1))
    let uStarL := rpURStarTheta (velocity (U (j - 1))) (p (j - 1)) (U (j - 1)).1 (φ (j - 1))
      (velocity (U j)) (p j) (U j).1 (φ j) (a (j - 1)) (θ (j - 1))
    let eStarL := rpERStarTheta (velocity (U (j - 1))) (p (j - 1)) (U (j - 1)).1 (φ (j - 1))
      (velocity (U j)) (specificTotalEnergy (U j)) (p j) (U j).1 (φ j) (a (j - 1)) (θ (j - 1))
    let tauStarR := rpTauLStar (U j).1 (velocity (U j)) (p j) (φ j)
      (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j)
    let uStarR := rpULStarTheta (velocity (U j)) (p j) (U j).1 (φ j)
      (velocity (U (j + 1))) (p (j + 1)) (U (j + 1)).1 (φ (j + 1)) (a j) (θ j)
    let eStarR := rpELStarTheta (velocity (U j)) (specificTotalEnergy (U j)) (p j) (U j).1
      (φ j) (velocity (U (j + 1))) (p (j + 1)) (U (j + 1)).1 (φ (j + 1)) (a j) (θ j)
    0 ≤ wL ∧ 0 ≤ w0 ∧ 0 ≤ wR ∧ wL + w0 + wR = 1 ∧
      ((U j).1, rhoTauP, UP.2.1, UP.2.2) =
        wL • ((U j).1, (U j).1 * tauStarL, (U j).1 * uStarL, (U j).1 * eStarL) +
          w0 • ((U j).1, 1, (U j).2.1, (U j).2.2) +
          wR • ((U j).1, (U j).1 * tauStarR, (U j).1 * uStarR, (U j).1 * eStarR) := by
  dsimp only
  have hfac : 0 ≤ α⁻¹ * (dt / dx) := by positivity
  have hwL : 0 ≤ α⁻¹ * (dt / dx) * a (j - 1) / (U j).1 := by positivity
  have hwR : 0 ≤ α⁻¹ * (dt / dx) * a j / (U j).1 := by positivity
  have hwL_le : α⁻¹ * (dt / dx) * a (j - 1) / (U j).1 ≤ 1 / 2 := by
    rw [sub_add_cancel] at hcflL
    have hmax : 1 / (U j).1 ≤ max (1 / (U (j - 1)).1) (1 / (U j).1) := le_max_right _ _
    have hle : α⁻¹ * (dt / dx) * (1 / (U j).1) * a (j - 1) ≤
        α⁻¹ * (dt / dx) * max (1 / (U (j - 1)).1) (1 / (U j).1) * a (j - 1) := by
      gcongr
    have heq : α⁻¹ * (dt / dx) * a (j - 1) / (U j).1 =
        α⁻¹ * (dt / dx) * (1 / (U j).1) * a (j - 1) := by ring
    linarith
  have hwR_le : α⁻¹ * (dt / dx) * a j / (U j).1 ≤ 1 / 2 := by
    have hmax : 1 / (U j).1 ≤ max (1 / (U j).1) (1 / (U (j + 1)).1) := le_max_left _ _
    have hle : α⁻¹ * (dt / dx) * (1 / (U j).1) * a j ≤
        α⁻¹ * (dt / dx) * max (1 / (U j).1) (1 / (U (j + 1)).1) * a j := by
      gcongr
    have heq : α⁻¹ * (dt / dx) * a j / (U j).1 =
        α⁻¹ * (dt / dx) * (1 / (U j).1) * a j := by ring
    linarith
  refine ⟨hwL, by linarith, hwR, by ring, ?_⟩
  have hjm : j - 1 + 1 = j := sub_add_cancel j 1
  have hm_eq : (U j).2.1 = (U j).1 * velocity (U j) := by
    rw [velocity_def]; field_simp [hρ.ne']
  have hE_eq : (U j).2.2 = (U j).1 * specificTotalEnergy (U j) := by
    rw [specificTotalEnergy_def]; field_simp [hρ.ne']
  simp only [pressureStepRhoTau_def, pressureStepState_def, acousticInterfaceFlux_def,
    cellGravitySource_def, interfaceGravityFlux_def, interfaceVelAt_eq_rpUStar,
    interfacePressAt_eq_rpPiStarTheta, hjm, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk,
    smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  ext <;> dsimp only
  · ring
  · simp only [rpTauRStar_def, rpTauLStar_def]
    field_simp [hρ.ne', haL.ne', haR.ne']
    ring
  · rw [hm_eq]
    simp only [rpURStarTheta_def, rpULStarTheta_def, rpPiStarTheta_def, rpUStar_def, rpPiJump_def]
    field_simp [hρ.ne', haL.ne', haR.ne']
    ring
  · rw [hE_eq]
    simp only [rpERStarTheta_def, rpELStarTheta_def, rpERStar_def, rpELStar_def,
      rpPiRStar_def, rpPiLStar_def, rpPiStar_def, rpPiStarTheta_def, rpUStar_def, rpPiJump_def]
    field_simp [hρ.ne', haL.ne', haR.ne']
    ring

private lemma rp_cell_entropy (eos : WeylEOS)
    {U : ℤ → ℝ × ℝ × ℝ} {p φ a θ : ℤ → ℝ} (k : ℤ)
    (hk : U k ∈ admissibleSet) (hk1 : U (k + 1) ∈ admissibleSet)
    (hpk : p k = statePressure eos (U k)) (hpk1 : p (k + 1) = statePressure eos (U (k + 1)))
    (hak : 0 < a k)
    (hτk :
      0 < rpTauLStar (U k).1 (velocity (U k)) (p k) (φ k)
          (U (k + 1)).1 (velocity (U (k + 1))) (p (k + 1)) (φ (k + 1)) (a k) ∧
        0 < rpTauRStar (U k).1 (velocity (U k)) (p k) (φ k)
          (U (k + 1)).1 (velocity (U (k + 1))) (p (k + 1)) (φ (k + 1)) (a k))
    (hsubLk : ∀ τ ∈ Set.uIcc (1 / (U k).1)
        (rpTauLStar (U k).1 (velocity (U k)) (p k) (φ k)
          (U (k + 1)).1 (velocity (U (k + 1))) (p (k + 1)) (φ (k + 1)) (a k)),
      -eos.dpdTau τ (stateEntropy eos (U k)) ≤ a k ^ 2)
    (hsubRk : ∀ τ ∈ Set.uIcc (1 / (U (k + 1)).1)
        (rpTauRStar (U k).1 (velocity (U k)) (p k) (φ k)
          (U (k + 1)).1 (velocity (U (k + 1))) (p (k + 1)) (φ (k + 1)) (a k)),
      -eos.dpdTau τ (stateEntropy eos (U (k + 1))) ≤ a k ^ 2)
    (hCoLk : (1 - θ k) ^ 2 * (velocity (U (k + 1)) - velocity (U k)) ^ 2 / 8 ≤
      (eos.pEOS (rpTauLStar (U k).1 (velocity (U k)) (p k) (φ k)
          (U (k + 1)).1 (velocity (U (k + 1))) (p (k + 1)) (φ (k + 1)) (a k))
          (stateEntropy eos (U k)) -
        rpPiLStar (velocity (U k)) (p k) (U k).1 (φ k)
          (velocity (U (k + 1))) (p (k + 1)) (U (k + 1)).1 (φ (k + 1)) (a k)) ^ 2 /
        (2 * a k ^ 2))
    (hCoRk : (1 - θ k) ^ 2 * (velocity (U (k + 1)) - velocity (U k)) ^ 2 / 8 ≤
      (eos.pEOS (rpTauRStar (U k).1 (velocity (U k)) (p k) (φ k)
          (U (k + 1)).1 (velocity (U (k + 1))) (p (k + 1)) (φ (k + 1)) (a k))
          (stateEntropy eos (U (k + 1))) -
        rpPiRStar (velocity (U k)) (p k) (U k).1 (φ k)
          (velocity (U (k + 1))) (p (k + 1)) (U (k + 1)).1 (φ (k + 1)) (a k)) ^ 2 /
        (2 * a k ^ 2)) :
    let tauL := rpTauLStar (U k).1 (velocity (U k)) (p k) (φ k)
      (U (k + 1)).1 (velocity (U (k + 1))) (p (k + 1)) (φ (k + 1)) (a k)
    let tauR := rpTauRStar (U k).1 (velocity (U k)) (p k) (φ k)
      (U (k + 1)).1 (velocity (U (k + 1))) (p (k + 1)) (φ (k + 1)) (a k)
    let uLTh := rpULStarTheta (velocity (U k)) (p k) (U k).1 (φ k)
      (velocity (U (k + 1))) (p (k + 1)) (U (k + 1)).1 (φ (k + 1)) (a k) (θ k)
    let uRTh := rpURStarTheta (velocity (U k)) (p k) (U k).1 (φ k)
      (velocity (U (k + 1))) (p (k + 1)) (U (k + 1)).1 (φ (k + 1)) (a k) (θ k)
    let eLTh := rpELStarTheta (velocity (U k)) (specificTotalEnergy (U k)) (p k) (U k).1
      (φ k) (velocity (U (k + 1))) (p (k + 1)) (U (k + 1)).1 (φ (k + 1)) (a k) (θ k) -
      uLTh ^ 2 / 2
    let eRTh := rpERStarTheta (velocity (U k)) (p k) (U k).1 (φ k)
      (velocity (U (k + 1))) (specificTotalEnergy (U (k + 1))) (p (k + 1)) (U (k + 1)).1
      (φ (k + 1)) (a k) (θ k) - uRTh ^ 2 / 2
    0 < eLTh ∧ 0 < eRTh ∧
      stateEntropy eos (U k) ≤ eos.sEOS tauL eLTh ∧
      stateEntropy eos (U (k + 1)) ≤ eos.sEOS tauR eRTh := by
  have hek : 0 < specificTotalEnergy (U k) - velocity (U k) ^ 2 / 2 := by
    rw [← specificInternalEnergy_eq hk.1.ne']
    exact specificInternalEnergy_pos hk
  have hek1 : 0 < specificTotalEnergy (U (k + 1)) - velocity (U (k + 1)) ^ 2 / 2 := by
    rw [← specificInternalEnergy_eq hk1.1.ne']
    exact specificInternalEnergy_pos hk1
  have hsk : stateEntropy eos (U k) =
      eos.sEOS (1 / (U k).1) (specificTotalEnergy (U k) - velocity (U k) ^ 2 / 2) := by
    rw [stateEntropy_def, specificInternalEnergy_eq hk.1.ne']
  have hsk1 : stateEntropy eos (U (k + 1)) =
      eos.sEOS (1 / (U (k + 1)).1)
        (specificTotalEnergy (U (k + 1)) - velocity (U (k + 1)) ^ 2 / 2) := by
    rw [stateEntropy_def, specificInternalEnergy_eq hk1.1.ne']
  have hpk_eq : p k = eos.pEOS (1 / (U k).1)
      (eos.sEOS (1 / (U k).1) (specificTotalEnergy (U k) - velocity (U k) ^ 2 / 2)) := by
    rw [hpk, statePressure_def, hsk]
  have hpk1_eq : p (k + 1) = eos.pEOS (1 / (U (k + 1)).1)
      (eos.sEOS (1 / (U (k + 1)).1)
        (specificTotalEnergy (U (k + 1)) - velocity (U (k + 1)) ^ 2 / 2)) := by
    rw [hpk1, statePressure_def, hsk1]
  rw [hsk] at hsubLk hCoLk
  rw [hsk1] at hsubRk hCoRk
  have hmain := rp_modified_positivity_and_entropy eos hk.1 hk1.1 hak hek hek1 hpk_eq hpk1_eq
    hτk.1 hτk.2 hsubLk hsubRk hCoLk hCoRk
  dsimp only at hmain ⊢
  rw [hsk, hsk1]
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1⟩

private lemma pressureStep_stability_cell (eos : WeylEOS) {α dt dx : ℝ}
    (hα : 0 < α) (hdt : 0 < dt) (hdx : 0 < dx)
    {U : ℤ → ℝ × ℝ × ℝ} {p φ a θ : ℤ → ℝ} (j : ℤ)
    (hU : ∀ k, U k ∈ admissibleSet)
    (hp : ∀ k, p k = statePressure eos (U k))
    (ha : ∀ k, 0 < a k)
    (hτ : ∀ k,
      0 < rpTauLStar (U k).1 (velocity (U k)) (p k) (φ k)
          (U (k + 1)).1 (velocity (U (k + 1))) (p (k + 1)) (φ (k + 1)) (a k) ∧
        0 < rpTauRStar (U k).1 (velocity (U k)) (p k) (φ k)
          (U (k + 1)).1 (velocity (U (k + 1))) (p (k + 1)) (φ (k + 1)) (a k))
    (hsubL : ∀ k, ∀ τ ∈ Set.uIcc (1 / (U k).1)
        (rpTauLStar (U k).1 (velocity (U k)) (p k) (φ k)
          (U (k + 1)).1 (velocity (U (k + 1))) (p (k + 1)) (φ (k + 1)) (a k)),
      -eos.dpdTau τ (stateEntropy eos (U k)) ≤ a k ^ 2)
    (hsubR : ∀ k, ∀ τ ∈ Set.uIcc (1 / (U (k + 1)).1)
        (rpTauRStar (U k).1 (velocity (U k)) (p k) (φ k)
          (U (k + 1)).1 (velocity (U (k + 1))) (p (k + 1)) (φ (k + 1)) (a k)),
      -eos.dpdTau τ (stateEntropy eos (U (k + 1))) ≤ a k ^ 2)
    (hCoL : ∀ k, (1 - θ k) ^ 2 * (velocity (U (k + 1)) - velocity (U k)) ^ 2 / 8 ≤
      (eos.pEOS (rpTauLStar (U k).1 (velocity (U k)) (p k) (φ k)
          (U (k + 1)).1 (velocity (U (k + 1))) (p (k + 1)) (φ (k + 1)) (a k))
          (stateEntropy eos (U k)) -
        rpPiLStar (velocity (U k)) (p k) (U k).1 (φ k)
          (velocity (U (k + 1))) (p (k + 1)) (U (k + 1)).1 (φ (k + 1)) (a k)) ^ 2 /
        (2 * a k ^ 2))
    (hCoR : ∀ k, (1 - θ k) ^ 2 * (velocity (U (k + 1)) - velocity (U k)) ^ 2 / 8 ≤
      (eos.pEOS (rpTauRStar (U k).1 (velocity (U k)) (p k) (φ k)
          (U (k + 1)).1 (velocity (U (k + 1))) (p (k + 1)) (φ (k + 1)) (a k))
          (stateEntropy eos (U (k + 1))) -
        rpPiRStar (velocity (U k)) (p k) (U k).1 (φ k)
          (velocity (U (k + 1))) (p (k + 1)) (U (k + 1)).1 (φ (k + 1)) (a k)) ^ 2 /
        (2 * a k ^ 2))
    (hcflL : α⁻¹ * (dt / dx) *
      max (1 / (U (j - 1)).1) (1 / (U (j - 1 + 1)).1) * a (j - 1) ≤ 1 / 2)
    (hcflR : α⁻¹ * (dt / dx) *
      max (1 / (U j).1) (1 / (U (j + 1)).1) * a j ≤ 1 / 2) :
    pressureStepState α dt dx U p φ a θ j ∈ admissibleSet ∧
      0 < pressureStepRhoTau α dt dx (interfaceVelAt U p φ a (j - 1))
        (interfaceVelAt U p φ a j) / (U j).1 ∧
      0 ≤ (pressureStepState α dt dx U p φ a θ j).1 *
          eos.sEOS (pressureStepRhoTau α dt dx (interfaceVelAt U p φ a (j - 1))
            (interfaceVelAt U p φ a j) / (U j).1)
            (specificInternalEnergy (pressureStepState α dt dx U p φ a θ j)) -
        (U j).1 * stateEntropy eos (U j) := by
  have hj := hU j
  have hjm : j - 1 + 1 = j := sub_add_cancel j 1
  have hcvx := pressureStep_eq_convexCombo hα hdt hdx U p φ a θ j hj.1 (ha (j - 1)) (ha j)
    hcflL hcflR
  dsimp only at hcvx
  rcases hcvx with ⟨hwL, hw0, hwR, hsum, hZ⟩
  have hrpL := rp_cell_entropy eos (j - 1) (hU (j - 1)) (hU (j - 1 + 1))
    (hp (j - 1)) (hp (j - 1 + 1)) (ha (j - 1)) (hτ (j - 1)) (hsubL (j - 1)) (hsubR (j - 1))
    (hCoL (j - 1)) (hCoR (j - 1))
  have hrpR := rp_cell_entropy eos j (hU j) (hU (j + 1)) (hp j) (hp (j + 1)) (ha j)
    (hτ j) (hsubL j) (hsubR j) (hCoL j) (hCoR j)
  dsimp only at hrpL hrpR
  rw [hjm] at hrpL
  rcases hrpL with ⟨_, heStarL, _, hsStarL⟩
  rcases hrpR with ⟨heStarR, _, hsStarR, _⟩
  have htauStarL : 0 < rpTauRStar (U (j - 1)).1 (velocity (U (j - 1))) (p (j - 1)) (φ (j - 1))
      (U j).1 (velocity (U j)) (p j) (φ j) (a (j - 1)) := by
    simpa [hjm] using (hτ (j - 1)).2
  have htauStarR : 0 < rpTauLStar (U j).1 (velocity (U j)) (p j) (φ j)
      (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j) := (hτ j).1
  have hUP_eq : pressureStepState α dt dx U p φ a θ j =
      (α⁻¹ * (dt / dx) * a (j - 1) / (U j).1) •
        ((U j).1,
          (U j).1 * rpURStarTheta (velocity (U (j - 1))) (p (j - 1)) (U (j - 1)).1 (φ (j - 1))
            (velocity (U j)) (p j) (U j).1 (φ j) (a (j - 1)) (θ (j - 1)),
          (U j).1 * rpERStarTheta (velocity (U (j - 1))) (p (j - 1)) (U (j - 1)).1 (φ (j - 1))
            (velocity (U j)) (specificTotalEnergy (U j)) (p j) (U j).1 (φ j) (a (j - 1))
            (θ (j - 1))) +
      (1 - α⁻¹ * (dt / dx) * a (j - 1) / (U j).1 -
        α⁻¹ * (dt / dx) * a j / (U j).1) • U j +
      (α⁻¹ * (dt / dx) * a j / (U j).1) •
        ((U j).1,
          (U j).1 * rpULStarTheta (velocity (U j)) (p j) (U j).1 (φ j)
            (velocity (U (j + 1))) (p (j + 1)) (U (j + 1)).1 (φ (j + 1)) (a j) (θ j),
          (U j).1 * rpELStarTheta (velocity (U j)) (specificTotalEnergy (U j)) (p j) (U j).1
            (φ j) (velocity (U (j + 1))) (p (j + 1)) (U (j + 1)).1 (φ (j + 1)) (a j) (θ j)) := by
    have h1 := congrArg Prod.fst hZ
    have h3 := congrArg (fun x ↦ x.2.2.1) hZ
    have h4 := congrArg (fun x ↦ x.2.2.2) hZ
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h1 h3 h4 ⊢
    ext
    · simpa [pressureStepState_fst] using h1
    · exact h3
    · exact h4
  have hUStarL : ((U j).1,
      (U j).1 * rpURStarTheta (velocity (U (j - 1))) (p (j - 1)) (U (j - 1)).1 (φ (j - 1))
        (velocity (U j)) (p j) (U j).1 (φ j) (a (j - 1)) (θ (j - 1)),
      (U j).1 * rpERStarTheta (velocity (U (j - 1))) (p (j - 1)) (U (j - 1)).1 (φ (j - 1))
        (velocity (U j)) (specificTotalEnergy (U j)) (p j) (U j).1 (φ j) (a (j - 1))
        (θ (j - 1))) ∈ admissibleSet :=
    admissibleSet_mul_state hj.1 heStarL
  have hUStarR : ((U j).1,
      (U j).1 * rpULStarTheta (velocity (U j)) (p j) (U j).1 (φ j)
        (velocity (U (j + 1))) (p (j + 1)) (U (j + 1)).1 (φ (j + 1)) (a j) (θ j),
      (U j).1 * rpELStarTheta (velocity (U j)) (specificTotalEnergy (U j)) (p j) (U j).1
        (φ j) (velocity (U (j + 1))) (p (j + 1)) (U (j + 1)).1 (φ (j + 1)) (a j) (θ j)) ∈
      admissibleSet :=
    admissibleSet_mul_state hj.1 heStarR
  have hUP_adm : pressureStepState α dt dx U p φ a θ j ∈ admissibleSet := by
    rw [hUP_eq]
    exact convex_convexCombo3 convex_admissibleSet hUStarL hj hUStarR hwL hw0 hwR hsum
  have hrhoTau_pos : 0 < pressureStepRhoTau α dt dx (interfaceVelAt U p φ a (j - 1))
      (interfaceVelAt U p φ a j) := by
    have h2 := congrArg (fun x ↦ x.2.1) hZ
    simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul] at h2
    rw [h2]
    have hpos1 : 0 < (U j).1 * rpTauRStar (U (j - 1)).1 (velocity (U (j - 1))) (p (j - 1))
        (φ (j - 1)) (U j).1 (velocity (U j)) (p j) (φ j) (a (j - 1)) :=
      mul_pos hj.1 htauStarL
    have hpos3 : 0 < (U j).1 * rpTauLStar (U j).1 (velocity (U j)) (p j) (φ j)
        (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j) :=
      mul_pos hj.1 htauStarR
    rcases eq_or_lt_of_le hw0 with hw0_0 | hw0_pos
    · have hwLR : α⁻¹ * (dt / dx) * a (j - 1) / (U j).1 +
          α⁻¹ * (dt / dx) * a j / (U j).1 = 1 := by linarith
      rcases eq_or_lt_of_le hwL with hwL0 | hwLpos
      · have hwR1 : α⁻¹ * (dt / dx) * a j / (U j).1 = 1 := by linarith
        nlinarith [mul_pos (by positivity : 0 < α⁻¹ * (dt / dx) * a j / (U j).1) hpos3]
      · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos hwLpos hpos1)
          (mul_nonneg hw0 zero_le_one)) (mul_nonneg hwR hpos3.le)
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos (mul_nonneg hwL hpos1.le) (by simpa using hw0_pos))
        (mul_nonneg hwR hpos3.le)
  have hZ_dom : ∀ {ρ τ u E : ℝ}, 0 < ρ → 0 < τ → 0 < E - u ^ 2 / 2 →
      (ρ, ρ * τ, ρ * u, ρ * E) ∈ {Z : ℝ × ℝ × ℝ × ℝ |
        0 < Z.1 ∧ 0 < Z.2.1 ∧ 0 < internalEnergyDensity (Z.1, Z.2.2.1, Z.2.2.2)} := by
    intro ρ τ u E hρ' hτ' he'
    refine ⟨hρ', mul_pos hρ' hτ', ?_⟩
    rw [internalEnergyDensity_mul_state hρ'.ne']
    exact mul_pos hρ' he'
  have hZL_mem := hZ_dom hj.1 htauStarL heStarL
  have hZR_mem := hZ_dom hj.1 htauStarR heStarR
  have hZ0_mem : ((U j).1, 1, (U j).2.1, (U j).2.2) ∈ {Z : ℝ × ℝ × ℝ × ℝ |
      0 < Z.1 ∧ 0 < Z.2.1 ∧ 0 < internalEnergyDensity (Z.1, Z.2.2.1, Z.2.2.2)} :=
    ⟨hj.1, one_pos, hj.2⟩
  have hconc := concaveOn_convexCombo3 (concaveOn_entropyFunctional eos)
    hZL_mem hZ0_mem hZR_mem hwL hw0 hwR hsum
  rw [← hZ] at hconc
  have hevalL : entropyFunctional eos ((U j).1,
      (U j).1 * rpTauRStar (U (j - 1)).1 (velocity (U (j - 1))) (p (j - 1)) (φ (j - 1))
        (U j).1 (velocity (U j)) (p j) (φ j) (a (j - 1)),
      (U j).1 * rpURStarTheta (velocity (U (j - 1))) (p (j - 1)) (U (j - 1)).1 (φ (j - 1))
        (velocity (U j)) (p j) (U j).1 (φ j) (a (j - 1)) (θ (j - 1)),
      (U j).1 * rpERStarTheta (velocity (U (j - 1))) (p (j - 1)) (U (j - 1)).1 (φ (j - 1))
        (velocity (U j)) (specificTotalEnergy (U j)) (p j) (U j).1 (φ j) (a (j - 1))
        (θ (j - 1))) =
      (U j).1 * eos.sEOS (rpTauRStar (U (j - 1)).1 (velocity (U (j - 1))) (p (j - 1)) (φ (j - 1))
        (U j).1 (velocity (U j)) (p j) (φ j) (a (j - 1)))
        (rpERStarTheta (velocity (U (j - 1))) (p (j - 1)) (U (j - 1)).1 (φ (j - 1))
          (velocity (U j)) (specificTotalEnergy (U j)) (p j) (U j).1 (φ j) (a (j - 1))
          (θ (j - 1)) -
        rpURStarTheta (velocity (U (j - 1))) (p (j - 1)) (U (j - 1)).1 (φ (j - 1))
          (velocity (U j)) (p j) (U j).1 (φ j) (a (j - 1)) (θ (j - 1)) ^ 2 / 2) :=
    entropyFunctional_mul_state eos hj.1
  have hevalR : entropyFunctional eos ((U j).1,
      (U j).1 * rpTauLStar (U j).1 (velocity (U j)) (p j) (φ j)
        (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j),
      (U j).1 * rpULStarTheta (velocity (U j)) (p j) (U j).1 (φ j)
        (velocity (U (j + 1))) (p (j + 1)) (U (j + 1)).1 (φ (j + 1)) (a j) (θ j),
      (U j).1 * rpELStarTheta (velocity (U j)) (specificTotalEnergy (U j)) (p j) (U j).1
        (φ j) (velocity (U (j + 1))) (p (j + 1)) (U (j + 1)).1 (φ (j + 1)) (a j) (θ j)) =
      (U j).1 * eos.sEOS (rpTauLStar (U j).1 (velocity (U j)) (p j) (φ j)
        (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j))
        (rpELStarTheta (velocity (U j)) (specificTotalEnergy (U j)) (p j) (U j).1
          (φ j) (velocity (U (j + 1))) (p (j + 1)) (U (j + 1)).1 (φ (j + 1)) (a j) (θ j) -
        rpULStarTheta (velocity (U j)) (p j) (U j).1 (φ j)
          (velocity (U (j + 1))) (p (j + 1)) (U (j + 1)).1 (φ (j + 1)) (a j) (θ j) ^ 2 / 2) :=
    entropyFunctional_mul_state eos hj.1
  have heval0 : entropyFunctional eos ((U j).1, 1, (U j).2.1, (U j).2.2) =
      (U j).1 * stateEntropy eos (U j) :=
    entropyFunctional_unit_vol eos (U j)
  have hevalP : entropyFunctional eos ((U j).1,
      pressureStepRhoTau α dt dx (interfaceVelAt U p φ a (j - 1))
        (interfaceVelAt U p φ a j),
      (pressureStepState α dt dx U p φ a θ j).2.1,
      (pressureStepState α dt dx U p φ a θ j).2.2) =
      (pressureStepState α dt dx U p φ a θ j).1 *
        eos.sEOS (pressureStepRhoTau α dt dx (interfaceVelAt U p φ a (j - 1))
          (interfaceVelAt U p φ a j) / (U j).1)
          (specificInternalEnergy (pressureStepState α dt dx U p φ a θ j)) := by
    have hmk : ((U j).1, (pressureStepState α dt dx U p φ a θ j).2.1,
        (pressureStepState α dt dx U p φ a θ j).2.2) =
        pressureStepState α dt dx U p φ a θ j := by
      ext <;> simp [pressureStepState_fst]
    rw [entropyFunctional_mk, hmk, specificInternalEnergy_def, pressureStepState_fst]
  rw [hevalL, hevalR, heval0, hevalP] at hconc
  have hlow : (U j).1 * stateEntropy eos (U j) ≤
      (α⁻¹ * (dt / dx) * a (j - 1) / (U j).1) * ((U j).1 * eos.sEOS
        (rpTauRStar (U (j - 1)).1 (velocity (U (j - 1))) (p (j - 1)) (φ (j - 1))
          (U j).1 (velocity (U j)) (p j) (φ j) (a (j - 1)))
        (rpERStarTheta (velocity (U (j - 1))) (p (j - 1)) (U (j - 1)).1 (φ (j - 1))
          (velocity (U j)) (specificTotalEnergy (U j)) (p j) (U j).1 (φ j) (a (j - 1))
          (θ (j - 1)) -
        rpURStarTheta (velocity (U (j - 1))) (p (j - 1)) (U (j - 1)).1 (φ (j - 1))
          (velocity (U j)) (p j) (U j).1 (φ j) (a (j - 1)) (θ (j - 1)) ^ 2 / 2)) +
      (1 - α⁻¹ * (dt / dx) * a (j - 1) / (U j).1 - α⁻¹ * (dt / dx) * a j / (U j).1) *
        ((U j).1 * stateEntropy eos (U j)) +
      (α⁻¹ * (dt / dx) * a j / (U j).1) * ((U j).1 * eos.sEOS
        (rpTauLStar (U j).1 (velocity (U j)) (p j) (φ j)
          (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j))
        (rpELStarTheta (velocity (U j)) (specificTotalEnergy (U j)) (p j) (U j).1
          (φ j) (velocity (U (j + 1))) (p (j + 1)) (U (j + 1)).1 (φ (j + 1)) (a j) (θ j) -
        rpULStarTheta (velocity (U j)) (p j) (U j).1 (φ j)
          (velocity (U (j + 1))) (p (j + 1)) (U (j + 1)).1 (φ (j + 1)) (a j) (θ j) ^ 2 / 2)) := by
    have hL_ge := mul_le_mul_of_nonneg_left hsStarL (mul_nonneg hwL hj.1.le)
    have hR_ge := mul_le_mul_of_nonneg_left hsStarR (mul_nonneg hwR hj.1.le)
    have hid : (U j).1 * stateEntropy eos (U j) =
        (α⁻¹ * (dt / dx) * a (j - 1) / (U j).1) * ((U j).1 * stateEntropy eos (U j)) +
        (1 - α⁻¹ * (dt / dx) * a (j - 1) / (U j).1 - α⁻¹ * (dt / dx) * a j / (U j).1) *
          ((U j).1 * stateEntropy eos (U j)) +
        (α⁻¹ * (dt / dx) * a j / (U j).1) * ((U j).1 * stateEntropy eos (U j)) := by ring
    linarith
  exact ⟨hUP_adm, div_pos hrhoTau_pos hj.1, by linarith⟩

/-- Admissibility preservation and discrete entropy inequality for the pressure substep
`pressureStepState` under positivity of the Riemann specific volumes, the subcharacteristic
condition, the low-Mach compatibility inequality, and the pressure CFL bound. -/
theorem pressureStep_stability (eos : WeylEOS) {α dt dx : ℝ}
    (hα : 0 < α) (hdt : 0 < dt) (hdx : 0 < dx)
    {U : ℤ → ℝ × ℝ × ℝ} {p φ a θ : ℤ → ℝ}
    (hU : ∀ j, U j ∈ admissibleSet)
    (hp : ∀ j, p j = statePressure eos (U j))
    (ha : ∀ j, 0 < a j)
    (hτ : ∀ j,
      0 < rpTauLStar (U j).1 (velocity (U j)) (p j) (φ j)
          (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j) ∧
        0 < rpTauRStar (U j).1 (velocity (U j)) (p j) (φ j)
          (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j))
    (hsubL : ∀ j, ∀ τ ∈ Set.uIcc (1 / (U j).1)
        (rpTauLStar (U j).1 (velocity (U j)) (p j) (φ j)
          (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j)),
      -eos.dpdTau τ (stateEntropy eos (U j)) ≤ a j ^ 2)
    (hsubR : ∀ j, ∀ τ ∈ Set.uIcc (1 / (U (j + 1)).1)
        (rpTauRStar (U j).1 (velocity (U j)) (p j) (φ j)
          (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j)),
      -eos.dpdTau τ (stateEntropy eos (U (j + 1))) ≤ a j ^ 2)
    (hCoL : ∀ j, (1 - θ j) ^ 2 * (velocity (U (j + 1)) - velocity (U j)) ^ 2 / 8 ≤
      (eos.pEOS (rpTauLStar (U j).1 (velocity (U j)) (p j) (φ j)
          (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j))
          (stateEntropy eos (U j)) -
        rpPiLStar (velocity (U j)) (p j) (U j).1 (φ j)
          (velocity (U (j + 1))) (p (j + 1)) (U (j + 1)).1 (φ (j + 1)) (a j)) ^ 2 /
        (2 * a j ^ 2))
    (hCoR : ∀ j, (1 - θ j) ^ 2 * (velocity (U (j + 1)) - velocity (U j)) ^ 2 / 8 ≤
      (eos.pEOS (rpTauRStar (U j).1 (velocity (U j)) (p j) (φ j)
          (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j))
          (stateEntropy eos (U (j + 1))) -
        rpPiRStar (velocity (U j)) (p j) (U j).1 (φ j)
          (velocity (U (j + 1))) (p (j + 1)) (U (j + 1)).1 (φ (j + 1)) (a j)) ^ 2 /
        (2 * a j ^ 2))
    (hcfl : ∀ j, α⁻¹ * (dt / dx) *
      max (1 / (U j).1) (1 / (U (j + 1)).1) * a j ≤ 1 / 2) :
    (∀ j, pressureStepState α dt dx U p φ a θ j ∈ admissibleSet ∧
      0 < pressureStepRhoTau α dt dx (interfaceVelAt U p φ a (j - 1))
        (interfaceVelAt U p φ a j) / (U j).1) ∧
      ∃ qDelta : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ, (∀ W, qDelta W W = 0) ∧
        ∀ j, 0 ≤ (pressureStepState α dt dx U p φ a θ j).1 *
            eos.sEOS (pressureStepRhoTau α dt dx (interfaceVelAt U p φ a (j - 1))
              (interfaceVelAt U p φ a j) / (U j).1)
              (specificInternalEnergy (pressureStepState α dt dx U p φ a θ j)) -
          (U j).1 * stateEntropy eos (U j) +
          α⁻¹ * (dt / dx) * (qDelta (U j) (U (j + 1)) - qDelta (U (j - 1)) (U j)) := by
  have hcell : ∀ j : ℤ,
      pressureStepState α dt dx U p φ a θ j ∈ admissibleSet ∧
        0 < pressureStepRhoTau α dt dx (interfaceVelAt U p φ a (j - 1))
          (interfaceVelAt U p φ a j) / (U j).1 ∧
        0 ≤ (pressureStepState α dt dx U p φ a θ j).1 *
            eos.sEOS (pressureStepRhoTau α dt dx (interfaceVelAt U p φ a (j - 1))
              (interfaceVelAt U p φ a j) / (U j).1)
              (specificInternalEnergy (pressureStepState α dt dx U p φ a θ j)) -
          (U j).1 * stateEntropy eos (U j) := fun j ↦
    pressureStep_stability_cell eos hα hdt hdx j hU hp ha hτ hsubL hsubR hCoL hCoR
      (hcfl (j - 1)) (hcfl j)
  refine ⟨fun j ↦ ⟨(hcell j).1, (hcell j).2.1⟩, fun _ _ ↦ 0, fun _ ↦ rfl, fun j ↦ ?_⟩
  simpa using (hcell j).2.2

/-! ### 3. Stability of the advection step (Section 5.4) -/

/-- Positive part $u^+ = \max(u, 0)$ of a scalar interface velocity. -/
def uPos (x : ℝ) : ℝ := max x 0

/-- Definitional unfolding of `uPos`. -/
theorem uPos_def (x : ℝ) : uPos x = max x 0 := rfl

/-- Negative part $u^- = \min(u, 0)$ of a scalar interface velocity. -/
def uNeg (x : ℝ) : ℝ := min x 0

/-- Definitional unfolding of `uNeg`. -/
theorem uNeg_def (x : ℝ) : uNeg x = min x 0 := rfl

/-- Nonnegativity of `uPos`. -/
@[simp] theorem uPos_nonneg (x : ℝ) : 0 ≤ uPos x := le_max_right x 0

/-- Nonpositivity of `uNeg`. -/
@[simp] theorem uNeg_nonpos (x : ℝ) : uNeg x ≤ 0 := min_le_right x 0

/-- Decomposition $u^+ + u^- = u$. -/
@[simp, grind =] theorem uPos_add_uNeg (x : ℝ) : uPos x + uNeg x = x := by
  simp [uPos_def, uNeg_def]

private lemma smul_upwindSelect_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u : ℝ) (a b : E) :
    u • upwindSelect u a b = uPos u • a + uNeg u • b := by
  rw [upwindSelect_def, uPos_def, uNeg_def]
  split_ifs with h
  · rw [max_eq_left h, min_eq_right h, zero_smul, add_zero]
  · have hlt : u < 0 := lt_of_not_ge h
    rw [max_eq_right hlt.le, min_eq_left hlt.le, zero_smul, zero_add]

/-- Positive linear-combination decomposition of the advection-substep state
`advectionStepState` under the repaired advection CFL condition
$\frac{1}{1-\alpha}\frac{\Delta t}{\Delta x}((u_{j+1/2}^*)^+ - (u_{j-1/2}^*)^-) < 1$. -/
theorem advectionStepState_eq_linearCombo {α dt dx : ℝ}
    (hα : α < 1) (hdt : 0 ≤ dt) (hdx : 0 < dx)
    (U : ℤ → ℝ × ℝ × ℝ) (uStar : ℤ → ℝ) (j : ℤ)
    (hcfl : (1 - α)⁻¹ * (dt / dx) * (uPos (uStar j) - uNeg (uStar (j - 1))) < 1) :
    let r := (1 - α)⁻¹ * (dt / dx)
    let cL := r * uPos (uStar (j - 1))
    let c0 := 1 - r * (uPos (uStar j) - uNeg (uStar (j - 1)))
    let cR := -(r * uNeg (uStar j))
    0 ≤ cL ∧ 0 < c0 ∧ 0 ≤ cR ∧
      advectionStepState α dt dx U uStar j = cL • U (j - 1) + c0 • U j + cR • U (j + 1) := by
  dsimp only
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hr : 0 ≤ (1 - α)⁻¹ * (dt / dx) := by positivity
  have hcL : 0 ≤ (1 - α)⁻¹ * (dt / dx) * uPos (uStar (j - 1)) :=
    mul_nonneg hr (uPos_nonneg _)
  have hcR : 0 ≤ -((1 - α)⁻¹ * (dt / dx) * uNeg (uStar j)) :=
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hr (uNeg_nonpos _))
  refine ⟨hcL, sub_pos.mpr hcfl, hcR, ?_⟩
  rw [advectionStepState_def, smul_upwindSelect_eq (uStar j),
    smul_upwindSelect_eq (uStar (j - 1))]
  ext <;> simp <;> ring

private lemma advectionStepRhoTau_eq_sum_coeffs (α dt dx : ℝ) (uStar : ℤ → ℝ) (j : ℤ) :
    advectionStepRhoTau α dt dx (uStar (j - 1)) (uStar j) =
      (1 - α)⁻¹ * (dt / dx) * uPos (uStar (j - 1)) +
        (1 - (1 - α)⁻¹ * (dt / dx) * (uPos (uStar j) - uNeg (uStar (j - 1)))) +
        -((1 - α)⁻¹ * (dt / dx) * uNeg (uStar j)) := by
  rw [advectionStepRhoTau_def]
  have hL := uPos_add_uNeg (uStar (j - 1))
  have hR := uPos_add_uNeg (uStar j)
  conv_lhs => rw [← hL, ← hR]
  ring

private lemma advectionStep_admissible_cell {α dt dx : ℝ}
    (hα : α < 1) (hdt : 0 ≤ dt) (hdx : 0 < dx)
    {U : ℤ → ℝ × ℝ × ℝ} {uStar : ℤ → ℝ} (j : ℤ)
    (hU : ∀ k, U k ∈ admissibleSet)
    (hcflj : (1 - α)⁻¹ * (dt / dx) * (uPos (uStar j) - uNeg (uStar (j - 1))) < 1) :
    advectionStepState α dt dx U uStar j ∈ admissibleSet ∧
      0 < advectionStepRhoTau α dt dx (uStar (j - 1)) (uStar j) /
        (advectionStepState α dt dx U uStar j).1 := by
  rcases advectionStepState_eq_linearCombo hα hdt hdx U uStar j hcflj with
    ⟨hcL, hc0, hcR, hUA⟩
  set cL := (1 - α)⁻¹ * (dt / dx) * uPos (uStar (j - 1))
  set c0 := 1 - (1 - α)⁻¹ * (dt / dx) * (uPos (uStar j) - uNeg (uStar (j - 1)))
  set cR := -((1 - α)⁻¹ * (dt / dx) * uNeg (uStar j))
  have hS_pos : 0 < cL + c0 + cR := by linarith
  have hnorm_mem :
      (cL / (cL + c0 + cR)) • U (j - 1) + (c0 / (cL + c0 + cR)) • U j +
          (cR / (cL + c0 + cR)) • U (j + 1) ∈ admissibleSet := by
    refine convex_convexCombo3 convex_admissibleSet (hU (j - 1)) (hU j) (hU (j + 1))
      (div_nonneg hcL hS_pos.le) (div_nonneg hc0.le hS_pos.le) (div_nonneg hcR hS_pos.le) ?_
    rw [← add_div, ← add_div, div_self hS_pos.ne']
  have hrew : advectionStepState α dt dx U uStar j =
      (cL + c0 + cR) • ((cL / (cL + c0 + cR)) • U (j - 1) +
        (c0 / (cL + c0 + cR)) • U j + (cR / (cL + c0 + cR)) • U (j + 1)) := by
    rw [hUA, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
      mul_div_cancel₀ _ hS_pos.ne', mul_div_cancel₀ _ hS_pos.ne',
      mul_div_cancel₀ _ hS_pos.ne']
  have hUA_adm : advectionStepState α dt dx U uStar j ∈ admissibleSet := by
    rw [hrew, mem_admissibleSet_iff, internalEnergyDensity_def]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine ⟨mul_pos hS_pos hnorm_mem.1, ?_⟩
    have hnorm_e := hnorm_mem.2
    rw [internalEnergyDensity_def] at hnorm_e
    have hid : (cL + c0 + cR) * ((cL / (cL + c0 + cR)) • U (j - 1) +
        (c0 / (cL + c0 + cR)) • U j + (cR / (cL + c0 + cR)) • U (j + 1)).2.2 -
        ((cL + c0 + cR) * ((cL / (cL + c0 + cR)) • U (j - 1) +
          (c0 / (cL + c0 + cR)) • U j + (cR / (cL + c0 + cR)) • U (j + 1)).2.1) ^ 2 /
        (2 * ((cL + c0 + cR) * ((cL / (cL + c0 + cR)) • U (j - 1) +
          (c0 / (cL + c0 + cR)) • U j + (cR / (cL + c0 + cR)) • U (j + 1)).1)) =
        (cL + c0 + cR) *
          (((cL / (cL + c0 + cR)) • U (j - 1) +
            (c0 / (cL + c0 + cR)) • U j + (cR / (cL + c0 + cR)) • U (j + 1)).2.2 -
          ((cL / (cL + c0 + cR)) • U (j - 1) +
            (c0 / (cL + c0 + cR)) • U j + (cR / (cL + c0 + cR)) • U (j + 1)).2.1 ^ 2 /
          (2 * ((cL / (cL + c0 + cR)) • U (j - 1) +
            (c0 / (cL + c0 + cR)) • U j + (cR / (cL + c0 + cR)) • U (j + 1)).1)) := by
      field_simp [hS_pos.ne', hnorm_mem.1.ne']
    rw [hid]
    exact mul_pos hS_pos hnorm_e
  have hrhoTau_pos : 0 < advectionStepRhoTau α dt dx (uStar (j - 1)) (uStar j) := by
    rw [advectionStepRhoTau_eq_sum_coeffs]; exact hS_pos
  exact ⟨hUA_adm, div_pos hrhoTau_pos hUA_adm.1⟩

/-- Admissibility preservation of the advection substep `advectionStepState` and positivity of
the specific volume $\mathcal{T}_j^A = (\rho\mathcal{T})_j^A / \rho_j^A$ under the repaired
advection CFL condition. -/
theorem advectionStep_admissible {α dt dx : ℝ}
    (hα : α < 1) (hdt : 0 ≤ dt) (hdx : 0 < dx)
    {U : ℤ → ℝ × ℝ × ℝ} {uStar : ℤ → ℝ}
    (hU : ∀ j, U j ∈ admissibleSet)
    (hcfl : ∀ j, (1 - α)⁻¹ * (dt / dx) * (uPos (uStar j) - uNeg (uStar (j - 1))) < 1) :
    ∀ j, advectionStepState α dt dx U uStar j ∈ admissibleSet ∧
      0 < advectionStepRhoTau α dt dx (uStar (j - 1)) (uStar j) /
        (advectionStepState α dt dx U uStar j).1 := fun j ↦
  advectionStep_admissible_cell hα hdt hdx j hU (hcfl j)

/-- Convex-combination identity for the advection-substep specific variables $(u_j^A, E_j^A, 1,
\mathcal{T}_j^A)$ with weights $\lambda_j^{(-1)}, \lambda_j^{(0)}, \lambda_j^{(+1)}$. -/
theorem advection_specific_convexCombo {α dt dx : ℝ}
    (hα : α < 1) (hdt : 0 ≤ dt) (hdx : 0 < dx)
    {U : ℤ → ℝ × ℝ × ℝ} {uStar : ℤ → ℝ}
    (hρ : ∀ k, 0 < (U k).1) (j : ℤ)
    (hcfl : (1 - α)⁻¹ * (dt / dx) * (uPos (uStar j) - uNeg (uStar (j - 1))) < 1) :
    let UA := advectionStepState α dt dx U uStar j
    let r := (1 - α)⁻¹ * (dt / dx)
    let cL := r * uPos (uStar (j - 1))
    let c0 := 1 - r * (uPos (uStar j) - uNeg (uStar (j - 1)))
    let cR := -(r * uNeg (uStar j))
    let lamL := cL * ((U (j - 1)).1 / UA.1)
    let lam0 := c0 * ((U j).1 / UA.1)
    let lamR := cR * ((U (j + 1)).1 / UA.1)
    let tauA := advectionStepRhoTau α dt dx (uStar (j - 1)) (uStar j) / UA.1
    0 < UA.1 ∧ 0 ≤ lamL ∧ 0 < lam0 ∧ 0 ≤ lamR ∧ lamL + lam0 + lamR = 1 ∧
      velocity UA = lamL * velocity (U (j - 1)) + lam0 * velocity (U j) +
        lamR * velocity (U (j + 1)) ∧
      specificTotalEnergy UA = lamL * specificTotalEnergy (U (j - 1)) +
        lam0 * specificTotalEnergy (U j) + lamR * specificTotalEnergy (U (j + 1)) ∧
      tauA = lamL * (1 / (U (j - 1)).1) + lam0 * (1 / (U j).1) + lamR * (1 / (U (j + 1)).1) ∧
      (1 : ℝ) = lamL * 1 + lam0 * 1 + lamR * 1 := by
  rcases advectionStepState_eq_linearCombo hα hdt hdx U uStar j hcfl with
    ⟨hcL, hc0, hcR, hUA⟩
  dsimp only at hcL hc0 hcR hUA ⊢
  set cL := (1 - α)⁻¹ * (dt / dx) * uPos (uStar (j - 1))
  set c0 := 1 - (1 - α)⁻¹ * (dt / dx) * (uPos (uStar j) - uNeg (uStar (j - 1)))
  set cR := -((1 - α)⁻¹ * (dt / dx) * uNeg (uStar j))
  have hρA_eq : (advectionStepState α dt dx U uStar j).1 =
      cL * (U (j - 1)).1 + c0 * (U j).1 + cR * (U (j + 1)).1 := by
    have h1 := congrArg Prod.fst hUA
    simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using h1
  have hρA_pos : 0 < (advectionStepState α dt dx U uStar j).1 := by
    rw [hρA_eq]
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (mul_nonneg hcL (hρ (j - 1)).le) (mul_pos hc0 (hρ j)))
      (mul_nonneg hcR (hρ (j + 1)).le)
  have hlamL : 0 ≤ cL * ((U (j - 1)).1 / (advectionStepState α dt dx U uStar j).1) :=
    mul_nonneg hcL (div_pos (hρ (j - 1)) hρA_pos).le
  have hlam0 : 0 < c0 * ((U j).1 / (advectionStepState α dt dx U uStar j).1) :=
    mul_pos hc0 (div_pos (hρ j) hρA_pos)
  have hlamR : 0 ≤ cR * ((U (j + 1)).1 / (advectionStepState α dt dx U uStar j).1) :=
    mul_nonneg hcR (div_pos (hρ (j + 1)) hρA_pos).le
  have hsum1 : cL * ((U (j - 1)).1 / (advectionStepState α dt dx U uStar j).1) +
      c0 * ((U j).1 / (advectionStepState α dt dx U uStar j).1) +
      cR * ((U (j + 1)).1 / (advectionStepState α dt dx U uStar j).1) = 1 := by
    field_simp [hρA_pos.ne']
    linarith [hρA_eq]
  have hm_eq : (advectionStepState α dt dx U uStar j).2.1 =
      cL * (U (j - 1)).2.1 + c0 * (U j).2.1 + cR * (U (j + 1)).2.1 := by
    have h2 := congrArg (fun x ↦ x.2.1) hUA
    simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using h2
  have hE_eq : (advectionStepState α dt dx U uStar j).2.2 =
      cL * (U (j - 1)).2.2 + c0 * (U j).2.2 + cR * (U (j + 1)).2.2 := by
    have h3 := congrArg (fun x ↦ x.2.2) hUA
    simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using h3
  refine ⟨hρA_pos, hlamL, hlam0, hlamR, hsum1, ?_, ?_, ?_, by linarith⟩
  · simp only [velocity_def, hm_eq]
    field_simp [hρA_pos.ne', (hρ (j - 1)).ne', (hρ j).ne', (hρ (j + 1)).ne']
  · simp only [specificTotalEnergy_def, hE_eq]
    field_simp [hρA_pos.ne', (hρ (j - 1)).ne', (hρ j).ne', (hρ (j + 1)).ne']
  · rw [advectionStepRhoTau_eq_sum_coeffs]
    change (cL + c0 + cR) / (advectionStepState α dt dx U uStar j).1 = _
    field_simp [hρA_pos.ne', (hρ (j - 1)).ne', (hρ j).ne', (hρ (j + 1)).ne']

private lemma advectionStep_entropy_ineq_cell (eos : WeylEOS) {α dt dx : ℝ}
    (hα : α < 1) (hdt : 0 ≤ dt) (hdx : 0 < dx)
    {U : ℤ → ℝ × ℝ × ℝ} {uStar : ℤ → ℝ} (j : ℤ)
    (hU : ∀ k, U k ∈ admissibleSet)
    (hcflj : (1 - α)⁻¹ * (dt / dx) * (uPos (uStar j) - uNeg (uStar (j - 1))) < 1) :
    0 ≤ (advectionStepState α dt dx U uStar j).1 *
        eos.sEOS (advectionStepRhoTau α dt dx (uStar (j - 1)) (uStar j) /
          (advectionStepState α dt dx U uStar j).1)
          (specificInternalEnergy (advectionStepState α dt dx U uStar j)) -
        (U j).1 * stateEntropy eos (U j) +
        (1 - α)⁻¹ * (dt / dx) *
          (uStar j * upwindSelect (uStar j) ((U j).1 * stateEntropy eos (U j))
              ((U (j + 1)).1 * stateEntropy eos (U (j + 1))) -
            uStar (j - 1) * upwindSelect (uStar (j - 1))
              ((U (j - 1)).1 * stateEntropy eos (U (j - 1)))
              ((U j).1 * stateEntropy eos (U j))) := by
  have hcvx := advection_specific_convexCombo hα hdt hdx (fun k ↦ (hU k).1) j hcflj
  dsimp only at hcvx
  rcases hcvx with ⟨hρA, hlamL, hlam0, hlamR, hsum, huA, hEA, htauA, -⟩
  have hUA_adm := (advectionStep_admissible_cell hα hdt hdx j hU hcflj).1
  have hdom : ∀ k : ℤ, (1 / (U k).1, velocity (U k), specificTotalEnergy (U k)) ∈
      {W : ℝ × ℝ × ℝ | 0 < W.1 ∧ 0 < W.2.2 - W.2.1 ^ 2 / 2} := fun k ↦ by
    refine ⟨div_pos one_pos (hU k).1, ?_⟩
    rw [← specificInternalEnergy_eq (hU k).1.ne']
    exact specificInternalEnergy_pos (hU k)
  have hconc := concaveOn_convexCombo3 (strictConcaveOn_specificEntropyConservative eos).concaveOn
    (hdom (j - 1)) (hdom j) (hdom (j + 1)) hlamL hlam0.le hlamR hsum
  have htriple :
      (advectionStepRhoTau α dt dx (uStar (j - 1)) (uStar j) /
          (advectionStepState α dt dx U uStar j).1,
        velocity (advectionStepState α dt dx U uStar j),
        specificTotalEnergy (advectionStepState α dt dx U uStar j)) =
      ((1 - α)⁻¹ * (dt / dx) * uPos (uStar (j - 1)) *
          ((U (j - 1)).1 / (advectionStepState α dt dx U uStar j).1)) •
          (1 / (U (j - 1)).1, velocity (U (j - 1)), specificTotalEnergy (U (j - 1))) +
        ((1 - (1 - α)⁻¹ * (dt / dx) * (uPos (uStar j) - uNeg (uStar (j - 1)))) *
          ((U j).1 / (advectionStepState α dt dx U uStar j).1)) •
          (1 / (U j).1, velocity (U j), specificTotalEnergy (U j)) +
        (-((1 - α)⁻¹ * (dt / dx) * uNeg (uStar j)) *
          ((U (j + 1)).1 / (advectionStepState α dt dx U uStar j).1)) •
          (1 / (U (j + 1)).1, velocity (U (j + 1)), specificTotalEnergy (U (j + 1))) := by
    ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    · exact htauA
    · exact huA
    · exact hEA
  rw [← htriple] at hconc
  simp only [specificEntropyConservative_mk] at hconc
  rw [← specificInternalEnergy_eq hρA.ne',
    ← specificInternalEnergy_eq (hU (j - 1)).1.ne',
    ← specificInternalEnergy_eq (hU j).1.ne',
    ← specificInternalEnergy_eq (hU (j + 1)).1.ne',
    ← stateEntropy_def, ← stateEntropy_def, ← stateEntropy_def] at hconc
  have hmul := mul_le_mul_of_nonneg_left hconc hρA.le
  have hupwR : uStar j * upwindSelect (uStar j) ((U j).1 * stateEntropy eos (U j))
      ((U (j + 1)).1 * stateEntropy eos (U (j + 1))) =
      uPos (uStar j) * ((U j).1 * stateEntropy eos (U j)) +
        uNeg (uStar j) * ((U (j + 1)).1 * stateEntropy eos (U (j + 1))) :=
    smul_upwindSelect_eq (uStar j) _ _
  have hupwL : uStar (j - 1) * upwindSelect (uStar (j - 1))
      ((U (j - 1)).1 * stateEntropy eos (U (j - 1))) ((U j).1 * stateEntropy eos (U j)) =
      uPos (uStar (j - 1)) * ((U (j - 1)).1 * stateEntropy eos (U (j - 1))) +
        uNeg (uStar (j - 1)) * ((U j).1 * stateEntropy eos (U j)) :=
    smul_upwindSelect_eq (uStar (j - 1)) _ _
  rw [hupwR, hupwL]
  have hcancel :
      (advectionStepState α dt dx U uStar j).1 *
          (((1 - α)⁻¹ * (dt / dx) * uPos (uStar (j - 1)) *
              ((U (j - 1)).1 / (advectionStepState α dt dx U uStar j).1)) *
              stateEntropy eos (U (j - 1)) +
            ((1 - (1 - α)⁻¹ * (dt / dx) * (uPos (uStar j) - uNeg (uStar (j - 1)))) *
              ((U j).1 / (advectionStepState α dt dx U uStar j).1)) *
              stateEntropy eos (U j) +
            (-((1 - α)⁻¹ * (dt / dx) * uNeg (uStar j)) *
              ((U (j + 1)).1 / (advectionStepState α dt dx U uStar j).1)) *
              stateEntropy eos (U (j + 1))) =
        (U j).1 * stateEntropy eos (U j) -
          (1 - α)⁻¹ * (dt / dx) *
            (uPos (uStar j) * ((U j).1 * stateEntropy eos (U j)) +
              uNeg (uStar j) * ((U (j + 1)).1 * stateEntropy eos (U (j + 1))) -
              (uPos (uStar (j - 1)) * ((U (j - 1)).1 * stateEntropy eos (U (j - 1))) +
                uNeg (uStar (j - 1)) * ((U j).1 * stateEntropy eos (U j)))) := by
    field_simp [hρA.ne']
    ring
  linarith

/-- Discrete entropy inequality for the advection substep `advectionStepState` under the repaired
advection CFL condition. -/
theorem advectionStep_entropy_ineq (eos : WeylEOS) {α dt dx : ℝ}
    (hα : α < 1) (hdt : 0 ≤ dt) (hdx : 0 < dx)
    {U : ℤ → ℝ × ℝ × ℝ} {uStar : ℤ → ℝ}
    (hU : ∀ j, U j ∈ admissibleSet)
    (hcfl : ∀ j, (1 - α)⁻¹ * (dt / dx) * (uPos (uStar j) - uNeg (uStar (j - 1))) < 1) :
    ∀ j, 0 ≤ (advectionStepState α dt dx U uStar j).1 *
        eos.sEOS (advectionStepRhoTau α dt dx (uStar (j - 1)) (uStar j) /
          (advectionStepState α dt dx U uStar j).1)
          (specificInternalEnergy (advectionStepState α dt dx U uStar j)) -
        (U j).1 * stateEntropy eos (U j) +
        (1 - α)⁻¹ * (dt / dx) *
          (uStar j * upwindSelect (uStar j) ((U j).1 * stateEntropy eos (U j))
              ((U (j + 1)).1 * stateEntropy eos (U (j + 1))) -
            uStar (j - 1) * upwindSelect (uStar (j - 1))
              ((U (j - 1)).1 * stateEntropy eos (U (j - 1)))
              ((U j).1 * stateEntropy eos (U j))) := fun j ↦
  advectionStep_entropy_ineq_cell eos hα hdt hdx j hU (hcfl j)

/-! ### 4. Stability of the full FSLP method (Section 5.5) -/

/-- Main admissibility preservation and discrete entropy stability theorem for the FSLP scheme
`fslpStep` under positivity of the Riemann specific volumes, the interval subcharacteristic
condition on $a_{j+1/2}$, the low-Mach compatibility inequalities, and the cellwise combined
acoustic-advection CFL condition. -/
theorem fslp_stability (eos : WeylEOS) {dt dx : ℝ}
    (hdt : 0 < dt) (hdx : 0 < dx)
    {U : ℤ → ℝ × ℝ × ℝ} {p φ a θ : ℤ → ℝ}
    (hU : ∀ j, U j ∈ admissibleSet)
    (hp : ∀ j, p j = statePressure eos (U j))
    (ha : ∀ j, 0 < a j)
    (hτ : ∀ j,
      0 < rpTauLStar (U j).1 (velocity (U j)) (p j) (φ j)
          (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j) ∧
        0 < rpTauRStar (U j).1 (velocity (U j)) (p j) (φ j)
          (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j))
    (hsubL : ∀ j, ∀ τ ∈ Set.uIcc (1 / (U j).1)
        (rpTauLStar (U j).1 (velocity (U j)) (p j) (φ j)
          (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j)),
      -eos.dpdTau τ (stateEntropy eos (U j)) ≤ a j ^ 2)
    (hsubR : ∀ j, ∀ τ ∈ Set.uIcc (1 / (U (j + 1)).1)
        (rpTauRStar (U j).1 (velocity (U j)) (p j) (φ j)
          (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j)),
      -eos.dpdTau τ (stateEntropy eos (U (j + 1))) ≤ a j ^ 2)
    (hCoL : ∀ j, (1 - θ j) ^ 2 * (velocity (U (j + 1)) - velocity (U j)) ^ 2 / 8 ≤
      (eos.pEOS (rpTauLStar (U j).1 (velocity (U j)) (p j) (φ j)
          (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j))
          (stateEntropy eos (U j)) -
        rpPiLStar (velocity (U j)) (p j) (U j).1 (φ j)
          (velocity (U (j + 1))) (p (j + 1)) (U (j + 1)).1 (φ (j + 1)) (a j)) ^ 2 /
        (2 * a j ^ 2))
    (hCoR : ∀ j, (1 - θ j) ^ 2 * (velocity (U (j + 1)) - velocity (U j)) ^ 2 / 8 ≤
      (eos.pEOS (rpTauRStar (U j).1 (velocity (U j)) (p j) (φ j)
          (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j))
          (stateEntropy eos (U (j + 1))) -
        rpPiRStar (velocity (U j)) (p j) (U j).1 (φ j)
          (velocity (U (j + 1))) (p (j + 1)) (U (j + 1)).1 (φ (j + 1)) (a j)) ^ 2 /
        (2 * a j ^ 2))
    (hcfl : ∀ j, (dt / dx) *
      (2 * max (max (1 / (U (j - 1)).1) (1 / (U j).1) * a (j - 1))
          (max (1 / (U j).1) (1 / (U (j + 1)).1) * a j) +
        (uPos (interfaceVelAt U p φ a j) - uNeg (interfaceVelAt U p φ a (j - 1)))) < 1) :
    (∀ j, fslpStep dt dx U p φ a θ j ∈ admissibleSet) ∧
      ∃ qDelta : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ, (∀ W, qDelta W W = 0) ∧
        ∀ j,
          let Q := fun k ↦
            interfaceVelAt U p φ a k *
              upwindSelect (interfaceVelAt U p φ a k)
                ((U k).1 * stateEntropy eos (U k))
                ((U (k + 1)).1 * stateEntropy eos (U (k + 1))) +
              qDelta (U k) (U (k + 1))
          0 ≤ (fslpStep dt dx U p φ a θ j).1 *
              stateEntropy eos (fslpStep dt dx U p φ a θ j) -
            (U j).1 * stateEntropy eos (U j) + (dt / dx) * (Q j - Q (j - 1)) := by
  have hcell : ∀ j : ℤ,
      fslpStep dt dx U p φ a θ j ∈ admissibleSet ∧
        0 ≤ (fslpStep dt dx U p φ a θ j).1 *
            stateEntropy eos (fslpStep dt dx U p φ a θ j) -
          (U j).1 * stateEntropy eos (U j) +
          (dt / dx) *
            (interfaceVelAt U p φ a j *
                upwindSelect (interfaceVelAt U p φ a j)
                  ((U j).1 * stateEntropy eos (U j))
                  ((U (j + 1)).1 * stateEntropy eos (U (j + 1))) -
              interfaceVelAt U p φ a (j - 1) *
                upwindSelect (interfaceVelAt U p φ a (j - 1))
                  ((U (j - 1)).1 * stateEntropy eos (U (j - 1)))
                  ((U j).1 * stateEntropy eos (U j))) := by
    intro j
    let cj : ℝ := 2 * max (max (1 / (U (j - 1)).1) (1 / (U j).1) * a (j - 1))
      (max (1 / (U j).1) (1 / (U (j + 1)).1) * a j)
    let vj : ℝ := uPos (interfaceVelAt U p φ a j) - uNeg (interfaceVelAt U p φ a (j - 1))
    let α : ℝ := (1 + (dt / dx) * cj - (dt / dx) * vj) / 2
    have hc_pos : 0 < cj := by
      have hterm : 0 < max (1 / (U j).1) (1 / (U (j + 1)).1) * a j :=
        mul_pos (lt_of_lt_of_le (div_pos one_pos (hU j).1) (le_max_left _ _)) (ha j)
      have hmax : max (1 / (U j).1) (1 / (U (j + 1)).1) * a j ≤ cj / 2 := by
        dsimp [cj]
        linarith [le_max_right (max (1 / (U (j - 1)).1) (1 / (U j).1) * a (j - 1))
          (max (1 / (U j).1) (1 / (U (j + 1)).1) * a j)]
      linarith
    have hv_nonneg : 0 ≤ vj := sub_nonneg.mpr (le_trans (uNeg_nonpos _) (uPos_nonneg _))
    have hdt_dx_pos : 0 < dt / dx := div_pos hdt hdx
    have hxc_pos : 0 < (dt / dx) * cj := mul_pos hdt_dx_pos hc_pos
    have hxv_nonneg : 0 ≤ (dt / dx) * vj := mul_nonneg hdt_dx_pos.le hv_nonneg
    have hgap : 0 < 1 - (dt / dx) * (cj + vj) := sub_pos.mpr (hcfl j)
    have hxc_lt_α : (dt / dx) * cj < α := by dsimp [α]; linarith
    have hα_pos : 0 < α := lt_trans hxc_pos hxc_lt_α
    have hxv_lt_1α : (dt / dx) * vj < 1 - α := by dsimp [α]; linarith
    have h1α_pos : 0 < 1 - α := lt_of_le_of_lt hxv_nonneg hxv_lt_1α
    have hα_lt : α < 1 := sub_pos.mp h1α_pos
    have hcflPL : α⁻¹ * (dt / dx) *
        max (1 / (U (j - 1)).1) (1 / (U (j - 1 + 1)).1) * a (j - 1) ≤ 1 / 2 := by
      rw [sub_add_cancel]
      have hj_le : max (1 / (U (j - 1)).1) (1 / (U j).1) * a (j - 1) ≤ cj / 2 := by
        dsimp [cj]
        linarith [le_max_left (max (1 / (U (j - 1)).1) (1 / (U j).1) * a (j - 1))
          (max (1 / (U j).1) (1 / (U (j + 1)).1) * a j)]
      have hmul : α⁻¹ * (dt / dx) * (max (1 / (U (j - 1)).1) (1 / (U j).1) * a (j - 1)) ≤
          α⁻¹ * (dt / dx) * (cj / 2) := mul_le_mul_of_nonneg_left hj_le (by positivity)
      have hc_le : α⁻¹ * (dt / dx) * (cj / 2) ≤ 1 / 2 := by
        rw [show α⁻¹ * (dt / dx) * (cj / 2) = ((dt / dx) * cj / α) / 2 by ring]
        exact div_le_div_of_nonneg_right ((div_le_one hα_pos).mpr hxc_lt_α.le) (by norm_num)
      linarith
    have hcflPR : α⁻¹ * (dt / dx) *
        max (1 / (U j).1) (1 / (U (j + 1)).1) * a j ≤ 1 / 2 := by
      have hj_le : max (1 / (U j).1) (1 / (U (j + 1)).1) * a j ≤ cj / 2 := by
        dsimp [cj]
        linarith [le_max_right (max (1 / (U (j - 1)).1) (1 / (U j).1) * a (j - 1))
          (max (1 / (U j).1) (1 / (U (j + 1)).1) * a j)]
      have hmul : α⁻¹ * (dt / dx) * (max (1 / (U j).1) (1 / (U (j + 1)).1) * a j) ≤
          α⁻¹ * (dt / dx) * (cj / 2) := mul_le_mul_of_nonneg_left hj_le (by positivity)
      have hc_le : α⁻¹ * (dt / dx) * (cj / 2) ≤ 1 / 2 := by
        rw [show α⁻¹ * (dt / dx) * (cj / 2) = ((dt / dx) * cj / α) / 2 by ring]
        exact div_le_div_of_nonneg_right ((div_le_one hα_pos).mpr hxc_lt_α.le) (by norm_num)
      linarith
    have hA_cfl : (1 - α)⁻¹ * (dt / dx) *
        (uPos (interfaceVelAt U p φ a j) - uNeg (interfaceVelAt U p φ a (j - 1))) < 1 := by
      rw [show (1 - α)⁻¹ * (dt / dx) *
          (uPos (interfaceVelAt U p φ a j) - uNeg (interfaceVelAt U p φ a (j - 1))) =
          ((dt / dx) * vj) / (1 - α) by dsimp [vj]; ring]
      exact (div_lt_one h1α_pos).mpr hxv_lt_1α
    obtain ⟨hP_adm, hrhoTauP_pos, hP_ent⟩ :=
      pressureStep_stability_cell eos hα_pos hdt hdx j hU hp ha hτ hsubL hsubR hCoL hCoR
        hcflPL hcflPR
    obtain ⟨hA_adm, hrhoTauA_pos⟩ :=
      advectionStep_admissible_cell hα_lt hdt.le hdx j hU hA_cfl
    have hA_ent := advectionStep_entropy_ineq_cell eos hα_lt hdt.le hdx j hU hA_cfl
    have hcomb := convex_comb_pressure_advection_eq_fslp hα_pos.ne' h1α_pos.ne' dt dx U p φ a θ j
    have hfslp_adm : fslpStep dt dx U p φ a θ j ∈ admissibleSet := by
      rw [← hcomb.1]
      exact convex_admissibleSet hP_adm hA_adm hα_pos.le h1α_pos.le (by ring)
    let UP := pressureStepState α dt dx U p φ a θ j
    let UA := advectionStepState α dt dx U (interfaceVelAt U p φ a) j
    let rhoTauP := pressureStepRhoTau α dt dx (interfaceVelAt U p φ a (j - 1))
      (interfaceVelAt U p φ a j)
    let rhoTauA := advectionStepRhoTau α dt dx (interfaceVelAt U p φ a (j - 1))
      (interfaceVelAt U p φ a j)
    let ZP : ℝ × ℝ × ℝ × ℝ := (UP.1, rhoTauP, UP.2.1, UP.2.2)
    let ZA : ℝ × ℝ × ℝ × ℝ := (UA.1, rhoTauA, UA.2.1, UA.2.2)
    have hUP_fst : UP.1 = (U j).1 := pressureStepState_fst α dt dx U p φ a θ j
    have hZP_mem : ZP ∈ {Z : ℝ × ℝ × ℝ × ℝ |
        0 < Z.1 ∧ 0 < Z.2.1 ∧ 0 < internalEnergyDensity (Z.1, Z.2.2.1, Z.2.2.2)} := by
      refine ⟨hP_adm.1, ?_, hP_adm.2⟩
      have hr := mul_pos hrhoTauP_pos (hU j).1
      rwa [div_mul_cancel₀ _ (hU j).1.ne'] at hr
    have hZA_mem : ZA ∈ {Z : ℝ × ℝ × ℝ × ℝ |
        0 < Z.1 ∧ 0 < Z.2.1 ∧ 0 < internalEnergyDensity (Z.1, Z.2.2.1, Z.2.2.2)} := by
      refine ⟨hA_adm.1, ?_, hA_adm.2⟩
      have hr := mul_pos hrhoTauA_pos hA_adm.1
      rwa [div_mul_cancel₀ _ hA_adm.1.ne'] at hr
    have hZ_comb : α • ZP + (1 - α) • ZA =
        ((fslpStep dt dx U p φ a θ j).1, 1,
          (fslpStep dt dx U p φ a θ j).2.1, (fslpStep dt dx U p φ a θ j).2.2) := by
      have h1 := congrArg Prod.fst hcomb.1
      have h3 := congrArg (fun x ↦ x.2.1) hcomb.1
      have h4 := congrArg (fun x ↦ x.2.2) hcomb.1
      simp only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
        at h1 h3 h4 ⊢
      ext
      · exact h1
      · exact hcomb.2
      · exact h3
      · exact h4
    have hconc := (concaveOn_entropyFunctional eos).2 hZP_mem hZA_mem hα_pos.le h1α_pos.le
      (by ring)
    rw [hZ_comb, entropyFunctional_unit_vol eos (fslpStep dt dx U p φ a θ j)] at hconc
    simp only [smul_eq_mul] at hconc
    have hevalP : entropyFunctional eos ZP =
        UP.1 * eos.sEOS (rhoTauP / (U j).1) (specificInternalEnergy UP) := by
      rw [entropyFunctional_mk, specificInternalEnergy_def]
      change UP.1 * eos.sEOS (rhoTauP / UP.1) (internalEnergyDensity UP / UP.1) = _
      rw [← hUP_fst]
    have hevalA : entropyFunctional eos ZA =
        UA.1 * eos.sEOS (rhoTauA / UA.1) (specificInternalEnergy UA) := by
      rw [entropyFunctional_mk, specificInternalEnergy_def]
    rw [hevalP, hevalA] at hconc
    have hPm := mul_le_mul_of_nonneg_left hP_ent hα_pos.le
    have hAm := mul_le_mul_of_nonneg_left hA_ent h1α_pos.le
    have hcancelA : (1 - α) * ((1 - α)⁻¹ * (dt / dx) *
        (interfaceVelAt U p φ a j * upwindSelect (interfaceVelAt U p φ a j)
            ((U j).1 * stateEntropy eos (U j)) ((U (j + 1)).1 * stateEntropy eos (U (j + 1))) -
          interfaceVelAt U p φ a (j - 1) * upwindSelect (interfaceVelAt U p φ a (j - 1))
            ((U (j - 1)).1 * stateEntropy eos (U (j - 1))) ((U j).1 * stateEntropy eos (U j)))) =
        (dt / dx) * (interfaceVelAt U p φ a j * upwindSelect (interfaceVelAt U p φ a j)
            ((U j).1 * stateEntropy eos (U j)) ((U (j + 1)).1 * stateEntropy eos (U (j + 1))) -
          interfaceVelAt U p φ a (j - 1) * upwindSelect (interfaceVelAt U p φ a (j - 1))
            ((U (j - 1)).1 * stateEntropy eos (U (j - 1))) ((U j).1 * stateEntropy eos (U j))) := by
      field_simp [h1α_pos.ne']
    rw [mul_zero] at hPm
    rw [mul_zero, mul_add, hcancelA] at hAm
    exact ⟨hfslp_adm, by linarith⟩
  refine ⟨fun j ↦ (hcell j).1, fun _ _ ↦ 0, fun _ ↦ rfl, fun j ↦ ?_⟩
  simpa using (hcell j).2

/-! ### 5. Admissibility of the second-order MUSCL–FSLP method (Section 6.2) -/

/-- Admissibility preservation of the second-order MUSCL–FSLP update `musclFslpStep` under the
half-CFL condition: applying `fslp_stability` on the subdivided grid of spacing $\Delta x / 2$
with interior parameter $\theta_{\mathrm{int}} \equiv 1$ yields admissibility of both half-cell
updates at $2j$ and $2j + 1$, and convexity of `admissibleSet` then preserves admissibility of
their midpoint `musclFslpStep`. -/
theorem musclFslpStep_admissible (eos : WeylEOS) {dt dx : ℝ}
    (hdt : 0 < dt) (hdx : 0 < dx)
    {U Uminus Uplus : ℤ → ℝ × ℝ × ℝ} {pminus pplus φ aFace θFace aInt : ℤ → ℝ}
    (hmid : ∀ j, (1 / 2 : ℝ) • Uminus j + (1 / 2 : ℝ) • Uplus j = U j)
    (hUminus : ∀ j, Uminus j ∈ admissibleSet)
    (hUplus : ∀ j, Uplus j ∈ admissibleSet)
    (hpminus : ∀ j, pminus j = statePressure eos (Uminus j))
    (hpplus : ∀ j, pplus j = statePressure eos (Uplus j))
    (haFace : ∀ j, 0 < aFace j) (haInt : ∀ j, 0 < aInt j)
    (hτ : ∀ k,
      let V := subgridState Uminus Uplus
      let q := subgridScalar pminus pplus
      let ψ := subgridCellConst φ
      let aSub := subgridFaceParam aFace aInt
      0 < rpTauLStar (V k).1 (velocity (V k)) (q k) (ψ k)
          (V (k + 1)).1 (velocity (V (k + 1))) (q (k + 1)) (ψ (k + 1)) (aSub k) ∧
        0 < rpTauRStar (V k).1 (velocity (V k)) (q k) (ψ k)
          (V (k + 1)).1 (velocity (V (k + 1))) (q (k + 1)) (ψ (k + 1)) (aSub k))
    (hsubL : ∀ k,
      let V := subgridState Uminus Uplus
      let q := subgridScalar pminus pplus
      let ψ := subgridCellConst φ
      let aSub := subgridFaceParam aFace aInt
      ∀ τ ∈ Set.uIcc (1 / (V k).1)
          (rpTauLStar (V k).1 (velocity (V k)) (q k) (ψ k)
            (V (k + 1)).1 (velocity (V (k + 1))) (q (k + 1)) (ψ (k + 1)) (aSub k)),
        -eos.dpdTau τ (stateEntropy eos (V k)) ≤ aSub k ^ 2)
    (hsubR : ∀ k,
      let V := subgridState Uminus Uplus
      let q := subgridScalar pminus pplus
      let ψ := subgridCellConst φ
      let aSub := subgridFaceParam aFace aInt
      ∀ τ ∈ Set.uIcc (1 / (V (k + 1)).1)
          (rpTauRStar (V k).1 (velocity (V k)) (q k) (ψ k)
            (V (k + 1)).1 (velocity (V (k + 1))) (q (k + 1)) (ψ (k + 1)) (aSub k)),
        -eos.dpdTau τ (stateEntropy eos (V (k + 1))) ≤ aSub k ^ 2)
    (hCoL : ∀ j,
      (1 - θFace j) ^ 2 * (velocity (Uminus (j + 1)) - velocity (Uplus j)) ^ 2 / 8 ≤
        (eos.pEOS (rpTauLStar (Uplus j).1 (velocity (Uplus j)) (pplus j) (φ j)
            (Uminus (j + 1)).1 (velocity (Uminus (j + 1))) (pminus (j + 1)) (φ (j + 1))
            (aFace j)) (stateEntropy eos (Uplus j)) -
          rpPiLStar (velocity (Uplus j)) (pplus j) (Uplus j).1 (φ j)
            (velocity (Uminus (j + 1))) (pminus (j + 1)) (Uminus (j + 1)).1 (φ (j + 1))
            (aFace j)) ^ 2 / (2 * aFace j ^ 2))
    (hCoR : ∀ j,
      (1 - θFace j) ^ 2 * (velocity (Uminus (j + 1)) - velocity (Uplus j)) ^ 2 / 8 ≤
        (eos.pEOS (rpTauRStar (Uplus j).1 (velocity (Uplus j)) (pplus j) (φ j)
            (Uminus (j + 1)).1 (velocity (Uminus (j + 1))) (pminus (j + 1)) (φ (j + 1))
            (aFace j)) (stateEntropy eos (Uminus (j + 1))) -
          rpPiRStar (velocity (Uplus j)) (pplus j) (Uplus j).1 (φ j)
            (velocity (Uminus (j + 1))) (pminus (j + 1)) (Uminus (j + 1)).1 (φ (j + 1))
            (aFace j)) ^ 2 / (2 * aFace j ^ 2))
    (hcfl : ∀ k,
      let V := subgridState Uminus Uplus
      let q := subgridScalar pminus pplus
      let ψ := subgridCellConst φ
      let aSub := subgridFaceParam aFace aInt
      (dt / dx) *
        (2 * max (max (1 / (V (k - 1)).1) (1 / (V k).1) * aSub (k - 1))
            (max (1 / (V k).1) (1 / (V (k + 1)).1) * aSub k) +
          (uPos (interfaceVelAt V q ψ aSub k) - uNeg (interfaceVelAt V q ψ aSub (k - 1)))) <
        1 / 2) :
    ∀ j, musclFslpStep dt dx U Uminus Uplus pminus pplus φ aFace θFace j ∈ admissibleSet := by
  let θInt : ℤ → ℝ := fun _ ↦ 1
  let V := subgridState Uminus Uplus
  let q := subgridScalar pminus pplus
  let ψ := subgridCellConst φ
  let aSub := subgridFaceParam aFace aInt
  let θSub := subgridFaceParam θFace θInt
  have hV : ∀ k, V k ∈ admissibleSet := fun k ↦ by
    dsimp only [V]
    rw [subgridState_def]
    split_ifs
    · exact hUminus (k / 2)
    · exact hUplus (k / 2)
  have hq : ∀ k, q k = statePressure eos (V k) := fun k ↦ by
    dsimp only [V, q]
    rw [subgridState_def, subgridScalar_def]
    split_ifs
    · exact hpminus (k / 2)
    · exact hpplus (k / 2)
  have haSub : ∀ k, 0 < aSub k := fun k ↦ by
    dsimp only [aSub]
    rw [subgridFaceParam_def]
    split_ifs
    · exact haInt (k / 2)
    · exact haFace (k / 2)
  have hCoL_sub : ∀ k,
      (1 - θSub k) ^ 2 * (velocity (V (k + 1)) - velocity (V k)) ^ 2 / 8 ≤
        (eos.pEOS (rpTauLStar (V k).1 (velocity (V k)) (q k) (ψ k)
            (V (k + 1)).1 (velocity (V (k + 1))) (q (k + 1)) (ψ (k + 1)) (aSub k))
            (stateEntropy eos (V k)) -
          rpPiLStar (velocity (V k)) (q k) (V k).1 (ψ k)
            (velocity (V (k + 1))) (q (k + 1)) (V (k + 1)).1 (ψ (k + 1)) (aSub k)) ^ 2 /
          (2 * aSub k ^ 2) := fun k ↦ by
    by_cases heven : k % 2 = 0
    · have hθk : θSub k = 1 := by simp [θSub, subgridFaceParam_def, heven, θInt]
      rw [hθk, sub_self]
      norm_num
      positivity
    · let j := k / 2
      have hk_eq : k = 2 * j + 1 := by omega
      have h1 : (k + 1) % 2 = 0 := by omega
      have h2 : (k + 1) / 2 = j + 1 := by omega
      have hVk : V k = Uplus j := by simp [V, subgridState_def, heven, j]
      have hVk1 : V (k + 1) = Uminus (j + 1) := by simp [V, subgridState_def, h1, h2]
      have hqk : q k = pplus j := by simp [q, subgridScalar_def, heven, j]
      have hqk1 : q (k + 1) = pminus (j + 1) := by simp [q, subgridScalar_def, h1, h2]
      have hψk : ψ k = φ j := by simp [ψ, subgridCellConst_def, j]
      have hψk1 : ψ (k + 1) = φ (j + 1) := by simp [ψ, subgridCellConst_def, h2]
      have hak : aSub k = aFace j := by simp [aSub, subgridFaceParam_def, heven, j]
      have hθk : θSub k = θFace j := by simp [θSub, subgridFaceParam_def, heven, j]
      rw [hVk, hVk1, hqk, hqk1, hψk, hψk1, hak, hθk]
      exact hCoL j
  have hCoR_sub : ∀ k,
      (1 - θSub k) ^ 2 * (velocity (V (k + 1)) - velocity (V k)) ^ 2 / 8 ≤
        (eos.pEOS (rpTauRStar (V k).1 (velocity (V k)) (q k) (ψ k)
            (V (k + 1)).1 (velocity (V (k + 1))) (q (k + 1)) (ψ (k + 1)) (aSub k))
            (stateEntropy eos (V (k + 1))) -
          rpPiRStar (velocity (V k)) (q k) (V k).1 (ψ k)
            (velocity (V (k + 1))) (q (k + 1)) (V (k + 1)).1 (ψ (k + 1)) (aSub k)) ^ 2 /
          (2 * aSub k ^ 2) := fun k ↦ by
    by_cases heven : k % 2 = 0
    · have hθk : θSub k = 1 := by simp [θSub, subgridFaceParam_def, heven, θInt]
      rw [hθk, sub_self]
      norm_num
      positivity
    · let j := k / 2
      have h1 : (k + 1) % 2 = 0 := by omega
      have h2 : (k + 1) / 2 = j + 1 := by omega
      have hVk : V k = Uplus j := by simp [V, subgridState_def, heven, j]
      have hVk1 : V (k + 1) = Uminus (j + 1) := by simp [V, subgridState_def, h1, h2]
      have hqk : q k = pplus j := by simp [q, subgridScalar_def, heven, j]
      have hqk1 : q (k + 1) = pminus (j + 1) := by simp [q, subgridScalar_def, h1, h2]
      have hψk : ψ k = φ j := by simp [ψ, subgridCellConst_def, j]
      have hψk1 : ψ (k + 1) = φ (j + 1) := by simp [ψ, subgridCellConst_def, h2]
      have hak : aSub k = aFace j := by simp [aSub, subgridFaceParam_def, heven, j]
      have hθk : θSub k = θFace j := by simp [θSub, subgridFaceParam_def, heven, j]
      rw [hVk, hVk1, hqk, hqk1, hψk, hψk1, hak, hθk]
      exact hCoR j
  have hcfl_sub : ∀ k, (dt / (dx / 2)) *
      (2 * max (max (1 / (V (k - 1)).1) (1 / (V k).1) * aSub (k - 1))
          (max (1 / (V k).1) (1 / (V (k + 1)).1) * aSub k) +
        (uPos (interfaceVelAt V q ψ aSub k) - uNeg (interfaceVelAt V q ψ aSub (k - 1)))) < 1 :=
    fun k ↦ by
      have hk := hcfl k
      dsimp only at hk
      have heq : dt / (dx / 2) = 2 * (dt / dx) := by ring
      rw [heq]
      linarith
  have hstab := (fslp_stability eos hdt (half_pos hdx) hV hq haSub
    hτ hsubL hsubR hCoL_sub hCoR_sub hcfl_sub).1
  intro j
  rw [musclFslpStep_eq_midpoint dt dx U Uminus Uplus pminus pplus φ aFace θFace aInt θInt j
    (hmid j)]
  exact convex_admissibleSet (hstab (2 * j)) (hstab (2 * j + 1)) (by norm_num) (by norm_num)
    (by norm_num)

/-- Conservative MUSCL specialization of `musclFslpStep_admissible` using `musclStateLeft`
and `musclStateRight`, discharging the cell-average midpoint condition automatically via
`musclStateLeft_midpoint_musclStateRight`. -/
theorem musclFslpStep_conservative_admissible (eos : WeylEOS) {dt dx : ℝ}
    (hdt : 0 < dt) (hdx : 0 < dx)
    {U : ℤ → ℝ × ℝ × ℝ} {pminus pplus φ aFace θFace aInt : ℤ → ℝ}
    (hUminus : ∀ j, musclStateLeft U j ∈ admissibleSet)
    (hUplus : ∀ j, musclStateRight U j ∈ admissibleSet)
    (hpminus : ∀ j, pminus j = statePressure eos (musclStateLeft U j))
    (hpplus : ∀ j, pplus j = statePressure eos (musclStateRight U j))
    (haFace : ∀ j, 0 < aFace j) (haInt : ∀ j, 0 < aInt j)
    (hτ : ∀ k,
      let V := subgridState (musclStateLeft U) (musclStateRight U)
      let q := subgridScalar pminus pplus
      let ψ := subgridCellConst φ
      let aSub := subgridFaceParam aFace aInt
      0 < rpTauLStar (V k).1 (velocity (V k)) (q k) (ψ k)
          (V (k + 1)).1 (velocity (V (k + 1))) (q (k + 1)) (ψ (k + 1)) (aSub k) ∧
        0 < rpTauRStar (V k).1 (velocity (V k)) (q k) (ψ k)
          (V (k + 1)).1 (velocity (V (k + 1))) (q (k + 1)) (ψ (k + 1)) (aSub k))
    (hsubL : ∀ k,
      let V := subgridState (musclStateLeft U) (musclStateRight U)
      let q := subgridScalar pminus pplus
      let ψ := subgridCellConst φ
      let aSub := subgridFaceParam aFace aInt
      ∀ τ ∈ Set.uIcc (1 / (V k).1)
          (rpTauLStar (V k).1 (velocity (V k)) (q k) (ψ k)
            (V (k + 1)).1 (velocity (V (k + 1))) (q (k + 1)) (ψ (k + 1)) (aSub k)),
        -eos.dpdTau τ (stateEntropy eos (V k)) ≤ aSub k ^ 2)
    (hsubR : ∀ k,
      let V := subgridState (musclStateLeft U) (musclStateRight U)
      let q := subgridScalar pminus pplus
      let ψ := subgridCellConst φ
      let aSub := subgridFaceParam aFace aInt
      ∀ τ ∈ Set.uIcc (1 / (V (k + 1)).1)
          (rpTauRStar (V k).1 (velocity (V k)) (q k) (ψ k)
            (V (k + 1)).1 (velocity (V (k + 1))) (q (k + 1)) (ψ (k + 1)) (aSub k)),
        -eos.dpdTau τ (stateEntropy eos (V (k + 1))) ≤ aSub k ^ 2)
    (hCoL : ∀ j,
      (1 - θFace j) ^ 2 *
          (velocity (musclStateLeft U (j + 1)) - velocity (musclStateRight U j)) ^ 2 / 8 ≤
        (eos.pEOS (rpTauLStar (musclStateRight U j).1 (velocity (musclStateRight U j))
            (pplus j) (φ j) (musclStateLeft U (j + 1)).1
            (velocity (musclStateLeft U (j + 1))) (pminus (j + 1)) (φ (j + 1)) (aFace j))
            (stateEntropy eos (musclStateRight U j)) -
          rpPiLStar (velocity (musclStateRight U j)) (pplus j) (musclStateRight U j).1 (φ j)
            (velocity (musclStateLeft U (j + 1))) (pminus (j + 1))
            (musclStateLeft U (j + 1)).1 (φ (j + 1)) (aFace j)) ^ 2 / (2 * aFace j ^ 2))
    (hCoR : ∀ j,
      (1 - θFace j) ^ 2 *
          (velocity (musclStateLeft U (j + 1)) - velocity (musclStateRight U j)) ^ 2 / 8 ≤
        (eos.pEOS (rpTauRStar (musclStateRight U j).1 (velocity (musclStateRight U j))
            (pplus j) (φ j) (musclStateLeft U (j + 1)).1
            (velocity (musclStateLeft U (j + 1))) (pminus (j + 1)) (φ (j + 1)) (aFace j))
            (stateEntropy eos (musclStateLeft U (j + 1))) -
          rpPiRStar (velocity (musclStateRight U j)) (pplus j) (musclStateRight U j).1 (φ j)
            (velocity (musclStateLeft U (j + 1))) (pminus (j + 1))
            (musclStateLeft U (j + 1)).1 (φ (j + 1)) (aFace j)) ^ 2 / (2 * aFace j ^ 2))
    (hcfl : ∀ k,
      let V := subgridState (musclStateLeft U) (musclStateRight U)
      let q := subgridScalar pminus pplus
      let ψ := subgridCellConst φ
      let aSub := subgridFaceParam aFace aInt
      (dt / dx) *
        (2 * max (max (1 / (V (k - 1)).1) (1 / (V k).1) * aSub (k - 1))
            (max (1 / (V k).1) (1 / (V (k + 1)).1) * aSub k) +
          (uPos (interfaceVelAt V q ψ aSub k) - uNeg (interfaceVelAt V q ψ aSub (k - 1)))) <
        1 / 2) :
    ∀ j, musclFslpStep dt dx U (musclStateLeft U) (musclStateRight U)
      pminus pplus φ aFace θFace j ∈ admissibleSet :=
  musclFslpStep_admissible eos hdt hdx (musclStateLeft_midpoint_musclStateRight U)
    hUminus hUplus hpminus hpplus haFace haInt hτ hsubL hsubR hCoL hCoR hcfl

end Papers.arxiv_2203_14596
