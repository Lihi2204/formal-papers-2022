module

/- Source paper attribution (adapted work):
   Title: Mathematical analysis and numerical simulation of the Guyer–Krumhansl heat equation
   Creators: A. J. A. Ramos, R. Kovács, M. M. Freitas, and D. S. Almeida Júnior
   Source: arXiv:2207.05716 (2022-07-12), https://arxiv.org/abs/2207.05716
   Copyright: Copyright © 2022 A. J. A. Ramos, R. Kovács, M. M. Freitas, D. S. Almeida Júnior
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Papers.arxiv_2207_05716.Defs
public import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
public import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic

/-!
# Semigroup Well-Posedness and Continuous Energy Dissipation for the Guyer–Krumhansl System

Formalization of Section 3 of A. J. A. Ramos, R. Kovács, M. M. Freitas, and D. S. Almeida Júnior,
*Mathematical analysis and numerical simulation of the Guyer–Krumhansl heat equation*
(`arXiv:2207.05716`, `2022-07-12`):

1. **Operator `𝒜` and domain `D(𝒜)`**:
   `D(𝒜) = { (u, v) ∈ ℋ | v ∈ H₀¹(0, l), μ² v_x - k u ∈ H¹(0, l) }` and
   `𝒜(u, v) = (-(ρ c)⁻¹ v_x, τ_q⁻¹ (-v + (μ² v_x - k u)_x))`.
2. **Dissipativity and density**:
   exact identity `⟪𝒜 U, U⟫_ℋ = -k⁻¹ ‖v‖² - (μ² / k) ‖v_x‖² ≤ 0` (, repaired
   to nonstrict `≤ 0`), and density of `D(𝒜)` in `ℋ` via `C_c^∞(0, l) × C_c^∞(0, l)`.
3. **Maximal dissipativity via Lax–Milgram** (–):
   bounded coercive bilinear form `ℬ` on `𝒱 = L²(0, l) × H₀¹(0, l)` giving surjectivity of
   `λ I - 𝒜 : D(𝒜) → ℋ` for all `λ > 0`.
4. **Lumer–Phillips contraction semigroup and Theorem **:
   generation of `gkSemigroup p`, existence and uniqueness of mild solutions for `U₀ ∈ ℋ` and
   classical solutions for `U₀ ∈ D(𝒜)`, and the continuous energy dissipation law
    (`(d/dt) E(t) = -k⁻¹ ‖q‖² - (μ² / k) ‖q_x‖² ≤ 0`).

## Main declarations

* `Papers.arxiv_2207_05716.IsInGKDomain`, `Papers.arxiv_2207_05716.gkDomainSubmodule`,
  `Papers.arxiv_2207_05716.gkDomainFlux`, `Papers.arxiv_2207_05716.gkDomainStress`,
  `Papers.arxiv_2207_05716.gkOperator`.
* `Papers.arxiv_2207_05716.inner_gkOperator_self`,
  `Papers.arxiv_2207_05716.isDissipative_gkOperator`, `Papers.arxiv_2207_05716.dense_gkDomain`.
* `Papers.arxiv_2207_05716.gkResolventBilin`,
  `Papers.arxiv_2207_05716.isCoercive_gkResolventBilin`,
  `Papers.arxiv_2207_05716.gkOperator_smul_sub_surjective`,
  `Papers.arxiv_2207_05716.isMDissipative_gkOperator`.
* `Papers.arxiv_2207_05716.gkSemigroup`, `Papers.arxiv_2207_05716.gkSemigroup_generator`,
  `Papers.arxiv_2207_05716.gkOrbit`, `Papers.arxiv_2207_05716.norm_gkOrbit_sub_le`,
  `Papers.arxiv_2207_05716.continuousOn_gkOperator_gkOrbit`,
  `Papers.arxiv_2207_05716.gk_wellPosed_mild`,
  `Papers.arxiv_2207_05716.gk_wellPosed_classical`,
  `Papers.arxiv_2207_05716.gk_wellPosed`,
  `Papers.arxiv_2207_05716.hasDerivWithinAt_functionalEnergy_gkOrbit`,
  `Papers.arxiv_2207_05716.functionalEnergy_gkOrbit_antitone`.

## Source correspondence

Anchored to `GK_model_V10.tex`:
* Section 3 (`lines 228–345`): , ,
  , Theorem , , –.

## Formalization notes

See `Errata.lean` and `README.md` for the strict `< 0` vs nonstrict `≤ 0` discrepancy in
 (line 234) and  (line 283).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2207_05716

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### 1. Operator Domain `D(𝒜)` and Differential Operator `𝒜` -/

/-- Membership predicate for `D(𝒜)`:
`U = (u, v) ∈ ℋ` satisfies `v ∈ H₀¹(0, l)` and `μ² v_x - k u ∈ H¹(0, l)`. -/
def IsInGKDomain (p : GKParams) (U : PhaseSpace p) : Prop :=
  ∃ (v : H10On p.l) (w : H1On p.l),
    TauCeti.W1p0.valueL v = U.flux ∧
    TauCeti.W1p.value w = p.muSq • TauCeti.W1p0.gradientL v - p.k • U.temp

theorem isInGKDomain_iff (p : GKParams) (U : PhaseSpace p) :
    IsInGKDomain p U ↔
      ∃ (v : H10On p.l) (w : H1On p.l),
        TauCeti.W1p0.valueL v = U.flux ∧
        TauCeti.W1p.value w = p.muSq • TauCeti.W1p0.gradientL v - p.k • U.temp :=
  Iff.rfl

/-- `D(𝒜)` as a linear subspace of `PhaseSpace p`. -/
def gkDomainSubmodule (p : GKParams) : Submodule ℝ (PhaseSpace p) where
  carrier := { U | IsInGKDomain p U }
  zero_mem' := ⟨0, 0, by simp, by
    have h0 : TauCeti.W1p.value (0 : H1On p.l) = 0 := by
      rw [← TauCeti.W1p.valueL_apply, map_zero]
    simp [h0]⟩
  add_mem' := by
    rintro U₁ U₂ ⟨v₁, w₁, hv₁, hw₁⟩ ⟨v₂, w₂, hv₂, hw₂⟩
    refine ⟨v₁ + v₂, w₁ + w₂, ?_, ?_⟩
    · simp [hv₁, hv₂]
    · have hwa : TauCeti.W1p.value (w₁ + w₂) = TauCeti.W1p.value w₁ + TauCeti.W1p.value w₂ := by
        rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply,
          TauCeti.W1p.valueL_apply]
      rw [hwa, hw₁, hw₂, PhaseSpace.add_temp, map_add, smul_add, smul_add]
      abel
  smul_mem' := by
    rintro r U ⟨v, w, hv, hw⟩
    refine ⟨r • v, r • w, ?_, ?_⟩
    · simp [hv]
    · have hws : TauCeti.W1p.value (r • w) = r • TauCeti.W1p.value w := by
        rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
      rw [hws, hw, PhaseSpace.smul_temp, map_smul, smul_sub, smul_comm r p.muSq, smul_comm r p.k]

@[simp]
theorem mem_gkDomainSubmodule_iff {p : GKParams} (U : PhaseSpace p) :
    U ∈ gkDomainSubmodule p ↔ IsInGKDomain p U :=
  Iff.rfl

/-- Canonical `H₀¹(0, l)` flux representative of `U ∈ D(𝒜)`. -/
def gkDomainFlux {p : GKParams} (U : gkDomainSubmodule p) : H10On p.l :=
  U.2.choose

/-- Canonical `H¹(0, l)` stress representative `w = μ² v_x - k u` of `U ∈ D(𝒜)`. -/
def gkDomainStress {p : GKParams} (U : gkDomainSubmodule p) : H1On p.l :=
  U.2.choose_spec.choose

theorem valueL_gkDomainFlux {p : GKParams} (U : gkDomainSubmodule p) :
    TauCeti.W1p0.valueL (gkDomainFlux U) = (U : PhaseSpace p).flux :=
  U.2.choose_spec.choose_spec.1

@[simp]
theorem value_gkDomainStress {p : GKParams} (U : gkDomainSubmodule p) :
    TauCeti.W1p.value (gkDomainStress U) =
      p.muSq • TauCeti.W1p0.gradientL (gkDomainFlux U) - p.k • (U : PhaseSpace p).temp :=
  U.2.choose_spec.choose_spec.2

theorem gkDomainFlux_eq_of_valueL {p : GKParams} (U : gkDomainSubmodule p) {v : H10On p.l}
    (hv : TauCeti.W1p0.valueL v = (U : PhaseSpace p).flux) :
    gkDomainFlux U = v :=
  H10On.ext_value ((valueL_gkDomainFlux U).trans hv.symm)

theorem gkDomainStress_eq_of_value {p : GKParams} (U : gkDomainSubmodule p) {w : H1On p.l}
    (hw : TauCeti.W1p.value w =
      p.muSq • TauCeti.W1p0.gradientL (gkDomainFlux U) - p.k • (U : PhaseSpace p).temp) :
    gkDomainStress U = w :=
  H1On.ext_value ((value_gkDomainStress U).trans hw.symm)

private lemma gkDomainFlux_add {p : GKParams} (U V : gkDomainSubmodule p) :
    gkDomainFlux (U + V) = gkDomainFlux U + gkDomainFlux V := by
  apply H10On.ext_value
  rw [valueL_gkDomainFlux, map_add, valueL_gkDomainFlux, valueL_gkDomainFlux]
  rfl

private lemma gkDomainFlux_smul {p : GKParams} (r : ℝ) (U : gkDomainSubmodule p) :
    gkDomainFlux (r • U) = r • gkDomainFlux U := by
  apply H10On.ext_value
  rw [valueL_gkDomainFlux, map_smul, valueL_gkDomainFlux]
  rfl

private lemma gkDomainStress_add {p : GKParams} (U V : gkDomainSubmodule p) :
    gkDomainStress (U + V) = gkDomainStress U + gkDomainStress V := by
  apply H1On.ext_value
  have hadd : TauCeti.W1p.value (gkDomainStress U + gkDomainStress V) =
      TauCeti.W1p.value (gkDomainStress U) + TauCeti.W1p.value (gkDomainStress V) := by
    rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
  rw [value_gkDomainStress, hadd, value_gkDomainStress, value_gkDomainStress, gkDomainFlux_add,
    map_add, smul_add, Submodule.coe_add, PhaseSpace.add_temp, smul_add]
  abel

private lemma gkDomainStress_smul {p : GKParams} (r : ℝ) (U : gkDomainSubmodule p) :
    gkDomainStress (r • U) = r • gkDomainStress U := by
  apply H1On.ext_value
  have hsmul : TauCeti.W1p.value (r • gkDomainStress U) =
      r • TauCeti.W1p.value (gkDomainStress U) := by
    rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
  rw [value_gkDomainStress, hsmul, value_gkDomainStress, gkDomainFlux_smul, map_smul,
    Submodule.coe_smul_of_tower, PhaseSpace.smul_temp, smul_sub, smul_comm r p.muSq,
    smul_comm r p.k]

/-- The unbounded Guyer–Krumhansl differential operator
`𝒜 : D(𝒜) ⊂ ℋ → ℋ`:
`𝒜(u, v) = (-(ρ c)⁻¹ v_x, τ_q⁻¹ (-v + (μ² v_x - k u)_x))`. -/
def gkOperator (p : GKParams) : PhaseSpace p →ₗ.[ℝ] PhaseSpace p where
  domain := gkDomainSubmodule p
  toFun :=
    { toFun := fun U ↦
        ⟨(-(p.ρ * p.c)⁻¹) • TauCeti.W1p0.gradientL (gkDomainFlux U),
          p.tauQ⁻¹ • (-(U : PhaseSpace p).flux + TauCeti.W1p.gradient (gkDomainStress U))⟩
      map_add' := fun U V ↦ by
        ext1
        · change (-(p.ρ * p.c)⁻¹) • TauCeti.W1p0.gradientL (gkDomainFlux (U + V)) = _
          rw [gkDomainFlux_add, map_add, smul_add]
          rfl
        · change p.tauQ⁻¹ •
              (-(U + V : PhaseSpace p).flux + TauCeti.W1p.gradient (gkDomainStress (U + V))) = _
          rw [gkDomainStress_add, TauCeti.W1p.gradient_add, PhaseSpace.add_flux, neg_add]
          change p.tauQ⁻¹ • _ =
            p.tauQ⁻¹ • (-(U : PhaseSpace p).flux + TauCeti.W1p.gradient (gkDomainStress U)) +
            p.tauQ⁻¹ • (-(V : PhaseSpace p).flux + TauCeti.W1p.gradient (gkDomainStress V))
          rw [← smul_add]
          congr 1
          abel
      map_smul' := fun r U ↦ by
        ext1
        · change (-(p.ρ * p.c)⁻¹) • TauCeti.W1p0.gradientL (gkDomainFlux (r • U)) = _
          rw [gkDomainFlux_smul, map_smul, smul_comm]
          rfl
        · change p.tauQ⁻¹ •
              (-(r • U : PhaseSpace p).flux + TauCeti.W1p.gradient (gkDomainStress (r • U))) = _
          have hg : TauCeti.W1p.gradient (r • gkDomainStress U) =
              r • TauCeti.W1p.gradient (gkDomainStress U) := by
            rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
          rw [gkDomainStress_smul, hg, PhaseSpace.smul_flux, ← smul_neg, ← smul_add, smul_comm]
          rfl }

@[simp]
theorem gkOperator_domain (p : GKParams) :
    (gkOperator p).domain = gkDomainSubmodule p := rfl

@[simp]
theorem gkOperator_apply_temp {p : GKParams} (U : (gkOperator p).domain) :
    (gkOperator p U).temp = (-(p.ρ * p.c)⁻¹) • TauCeti.W1p0.gradientL (gkDomainFlux U) := rfl

@[simp]
theorem gkOperator_apply_flux {p : GKParams} (U : (gkOperator p).domain) :
    (gkOperator p U).flux =
      p.tauQ⁻¹ • (-(U : PhaseSpace p).flux + TauCeti.W1p.gradient (gkDomainStress U)) := rfl

/-! ### 2. Dissipativity and Density of `D(𝒜)` -/

/-- Exact energy dissipation inner-product identity (, repaired to `≤ 0`):
`⟪𝒜 U, U⟫_ℋ = -(1 / k) ‖v‖² - (μ² / k) ‖v_x‖²` for every `U = (u, v) ∈ D(𝒜)`. -/
theorem inner_gkOperator_self {p : GKParams} (U : (gkOperator p).domain) :
    ⟪gkOperator p U, (U : PhaseSpace p)⟫_ℝ =
      -(1 / p.k) * ‖(U : PhaseSpace p).flux‖ ^ 2 -
        (p.muSq / p.k) * ‖TauCeti.W1p0.gradientL (gkDomainFlux U)‖ ^ 2 := by
  let u : L2On p.l := (U : PhaseSpace p).temp
  let v : L2On p.l := (U : PhaseSpace p).flux
  let vf : H10On p.l := gkDomainFlux U
  let ws : H1On p.l := gkDomainStress U
  have hv_eq : TauCeti.W1p0.valueL vf = v := valueL_gkDomainFlux U
  have hws_eq : TauCeti.W1p.value ws = p.muSq • TauCeti.W1p0.gradientL vf - p.k • u :=
    value_gkDomainStress U
  have hibp : ⟪TauCeti.W1p.gradient ws, v⟫_ℝ =
      -⟪TauCeti.W1p.value ws, TauCeti.W1p0.gradientL vf⟫_ℝ := by
    rw [← hv_eq]
    exact integral_gradient_mul_value_eq_neg p.l_pos ws vf
  have hibp' : ⟪TauCeti.W1p.gradient ws, v⟫_ℝ =
      -(p.muSq * ‖TauCeti.W1p0.gradientL vf‖ ^ 2 -
        p.k * ⟪u, TauCeti.W1p0.gradientL vf⟫_ℝ) := by
    rw [hibp, hws_eq, inner_sub_left, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have ht1 : ⟪(-(p.ρ * p.c)⁻¹) • TauCeti.W1p0.gradientL vf, u⟫_ℝ =
      (-(p.ρ * p.c)⁻¹) * ⟪TauCeti.W1p0.gradientL vf, u⟫_ℝ := by
    rw [inner_smul_left, RCLike.conj_to_real]
  have ht2 : ⟪p.tauQ⁻¹ • (-v + TauCeti.W1p.gradient ws), v⟫_ℝ =
      p.tauQ⁻¹ * (-‖v‖ ^ 2 + ⟪TauCeti.W1p.gradient ws, v⟫_ℝ) := by
    rw [inner_smul_left, RCLike.conj_to_real, inner_add_left, inner_neg_left,
      real_inner_self_eq_norm_sq]
  have hinner : ⟪gkOperator p U, (U : PhaseSpace p)⟫_ℝ =
      p.ρ * p.c * (-(p.ρ * p.c)⁻¹ * ⟪TauCeti.W1p0.gradientL vf, u⟫_ℝ) +
        (p.tauQ / p.k) * (p.tauQ⁻¹ * (-‖v‖ ^ 2 + ⟪TauCeti.W1p.gradient ws, v⟫_ℝ)) :=
    (PhaseSpace.inner_eq (gkOperator p U) (U : PhaseSpace p)).trans
      (congrArg₂ (fun x y ↦ p.ρ * p.c * x + (p.tauQ / p.k) * y) ht1 ht2)
  have hcomm : ⟪TauCeti.W1p0.gradientL vf, u⟫_ℝ = ⟪u, TauCeti.W1p0.gradientL vf⟫_ℝ :=
    real_inner_comm _ _
  have hrho : p.ρ ≠ 0 := p.rho_pos.ne'
  have hc : p.c ≠ 0 := p.c_pos.ne'
  have htau : p.tauQ ≠ 0 := p.tauQ_pos.ne'
  have hk : p.k ≠ 0 := p.k_pos.ne'
  have halg : ∀ a b c : ℝ,
      p.ρ * p.c * (-(p.ρ * p.c)⁻¹ * a) +
        (p.tauQ / p.k) * (p.tauQ⁻¹ * (-b + -(p.muSq * c - p.k * a))) =
      -(1 / p.k) * b - (p.muSq / p.k) * c := fun a b c ↦ by
    field_simp [hrho, hc, htau, hk]
    ring
  have h1 : p.ρ * p.c * (-(p.ρ * p.c)⁻¹ * ⟪TauCeti.W1p0.gradientL vf, u⟫_ℝ) +
        (p.tauQ / p.k) * (p.tauQ⁻¹ * (-‖v‖ ^ 2 + ⟪TauCeti.W1p.gradient ws, v⟫_ℝ)) =
      p.ρ * p.c * (-(p.ρ * p.c)⁻¹ * ⟪u, TauCeti.W1p0.gradientL vf⟫_ℝ) +
        (p.tauQ / p.k) * (p.tauQ⁻¹ * (-‖v‖ ^ 2 +
          -(p.muSq * ‖TauCeti.W1p0.gradientL vf‖ ^ 2 -
            p.k * ⟪u, TauCeti.W1p0.gradientL vf⟫_ℝ))) := by
    rw [hcomm, hibp']
  exact (hinner.trans h1).trans
    (halg ⟪u, TauCeti.W1p0.gradientL vf⟫_ℝ (‖v‖ ^ 2) (‖TauCeti.W1p0.gradientL vf‖ ^ 2))

/-- Nonpositivity of `⟪𝒜 U, U⟫_ℋ` for every `U ∈ D(𝒜)`. -/
theorem inner_gkOperator_self_nonpos {p : GKParams} (U : (gkOperator p).domain) :
    ⟪gkOperator p U, (U : PhaseSpace p)⟫_ℝ ≤ 0 := by
  rw [inner_gkOperator_self]
  have h1 : 0 ≤ (1 / p.k) * ‖(U : PhaseSpace p).flux‖ ^ 2 :=
    mul_nonneg (one_div_nonneg.mpr p.k_pos.le) (sq_nonneg _)
  have h2 : 0 ≤ (p.muSq / p.k) * ‖TauCeti.W1p0.gradientL (gkDomainFlux U)‖ ^ 2 :=
    mul_nonneg (div_nonneg p.muSq_pos.le p.k_pos.le) (sq_nonneg _)
  linarith

/-- The Guyer–Krumhansl operator `𝒜` is dissipative on `ℋ`. -/
theorem isDissipative_gkOperator (p : GKParams) :
    TauCeti.Semigroups.IsDissipative (gkOperator p) :=
  (TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos (gkOperator p)).mpr
    fun U ↦ inner_gkOperator_self_nonpos U

/-- Smooth compactly supported pairs `(φ, ψ) ∈ C_c^∞(0, l) × C_c^∞(0, l)` belong to `D(𝒜)`. -/
theorem testFunction_pair_mem_gkDomain (p : GKParams) (φ ψ : 𝓓(gkInterval p.l, ℝ)) :
    (⟨TauCeti.testFunctionLp 2 φ, TauCeti.testFunctionLp 2 ψ⟩ : PhaseSpace p) ∈
      gkDomainSubmodule p := by
  let v : H10On p.l :=
    ⟨TauCeti.W1p.ofTestFunctionₗ volume (gkInterval p.l) 2 ψ,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩
  let uH1 : H1On p.l := TauCeti.W1p.ofTestFunctionₗ volume (gkInterval p.l) 2 φ
  let dψ : 𝓓(gkInterval p.l, ℝ) := TestFunction.lineDerivCLM ℝ (1 : ℝ) ψ
  let dψH1 : H1On p.l := TauCeti.W1p.ofTestFunctionₗ volume (gkInterval p.l) 2 dψ
  refine ⟨v, p.muSq • dψH1 - p.k • uH1, ?_, ?_⟩
  · rw [TauCeti.W1p0.valueL_apply]
    exact TauCeti.W1p.value_ofTestFunctionₗ ψ
  · have hval_sub : TauCeti.W1p.value (p.muSq • dψH1 - p.k • uH1) =
        p.muSq • TauCeti.W1p.value dψH1 - p.k • TauCeti.W1p.value uH1 := by
      rw [← TauCeti.W1p.valueL_apply, map_sub, map_smul, map_smul,
        TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
    rw [hval_sub]
    have hu : TauCeti.W1p.value uH1 = TauCeti.testFunctionLp 2 φ :=
      TauCeti.W1p.value_ofTestFunctionₗ φ
    have hdv : TauCeti.W1p.value dψH1 = TauCeti.W1p0.gradientL v := by
      rw [TauCeti.W1p0.gradientL_apply]
      change TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume (gkInterval p.l) 2 dψ) =
        TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume (gkInterval p.l) 2 ψ)
      rw [TauCeti.W1p.value_ofTestFunctionₗ, TauCeti.W1p.gradient_ofTestFunctionₗ]
      apply Lp.ext
      filter_upwards [TauCeti.testFunctionLp_apply_ae 2 dψ,
        TauCeti.gradientTestFunctionLp_apply_ae 2 ψ] with x hx1 hx2
      rw [hx1, hx2]
      have hld : (dψ : ℝ → ℝ) x = lineDeriv ℝ (ψ : ℝ → ℝ) x 1 :=
        TestFunction.lineDerivCLM_apply_of_le le_top
      rw [hld, TauCeti.lineDeriv_one]
      have hgrad : _root_.gradient (ψ : ℝ → ℝ) x = deriv (ψ : ℝ → ℝ) x := by
        have hd := ((ψ.contDiff.of_le (by simp)).differentiable one_ne_zero x).hasDerivAt
        have hg := (hasGradientAt_iff_hasFDerivAt.mpr hd.hasFDerivAt).gradient
        simpa [InnerProductSpace.toDual_symm_apply] using hg
      exact hgrad.symm
    rw [hu, hdv]

private lemma denseRange_testFunctionLp_two (l : ℝ) :
    DenseRange (TauCeti.testFunctionLp (mu := volume) (Omega := gkInterval l) 2) := by
  have hbase := TauCeti.W1p0.denseRange_valueL_two (mu := volume) (Omega := gkInterval l)
  rw [DenseRange] at hbase ⊢
  rw [dense_iff_closure_eq] at hbase ⊢
  rw [← Set.univ_subset_iff, ← hbase]
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨v, rfl⟩
  have hv_mem : (v : H1On l) ∈ closure (Set.range (TauCeti.W1p.ofTestFunctionₗ volume
      (gkInterval l) 2)) := by
    rw [← TauCeti.coe_w1p0Submodule]
    exact v.2
  have hmem : TauCeti.W1p.valueL (v : H1On l) ∈
      closure (TauCeti.W1p.valueL ''
        Set.range (TauCeti.W1p.ofTestFunctionₗ volume (gkInterval l) 2)) :=
    image_closure_subset_closure_image TauCeti.W1p.valueL.continuous ⟨(v : H1On l), hv_mem, rfl⟩
  rw [TauCeti.W1p0.valueL_apply, ← TauCeti.W1p.valueL_apply]
  refine closure_mono ?_ hmem
  rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
  exact ⟨φ, by rw [TauCeti.W1p.valueL_apply, TauCeti.W1p.value_ofTestFunctionₗ]⟩

/-- The domain `D(𝒜)` is dense in `PhaseSpace p`. -/
theorem dense_gkDomain (p : GKParams) :
    Dense ((gkOperator p).domain : Set (PhaseSpace p)) := by
  have hd := denseRange_testFunctionLp_two p.l
  rw [Metric.dense_iff]
  intro U ε hε
  let C : ℝ := Real.sqrt (p.ρ * p.c) + Real.sqrt (p.tauQ / p.k)
  have hC : 0 < C := add_pos (Real.sqrt_pos.mpr p.rho_mul_c_pos)
    (Real.sqrt_pos.mpr p.tauQ_div_k_pos)
  have hδ : 0 < ε / (2 * C) := div_pos hε (by positivity)
  obtain ⟨u', hu', ⟨φ, rfl⟩⟩ := Metric.dense_iff.mp hd U.temp (ε / (2 * C)) hδ
  obtain ⟨v', hv', ⟨ψ, rfl⟩⟩ := Metric.dense_iff.mp hd U.flux (ε / (2 * C)) hδ
  let W : PhaseSpace p := ⟨TauCeti.testFunctionLp 2 φ, TauCeti.testFunctionLp 2 ψ⟩
  refine ⟨W, ?_, testFunction_pair_mem_gkDomain p φ ψ⟩
  rw [Metric.mem_ball, dist_eq_norm] at hu' hv' ⊢
  have hnorm_le : ‖W - U‖ ≤
      Real.sqrt (p.ρ * p.c) * ‖W.temp - U.temp‖ +
        Real.sqrt (p.tauQ / p.k) * ‖W.flux - U.flux‖ := by
    have hsq : ‖W - U‖ ^ 2 ≤
        (Real.sqrt (p.ρ * p.c) * ‖W.temp - U.temp‖ +
          Real.sqrt (p.tauQ / p.k) * ‖W.flux - U.flux‖) ^ 2 := by
      rw [PhaseSpace.norm_sq_eq, PhaseSpace.sub_temp, PhaseSpace.sub_flux, add_sq, mul_pow,
        mul_pow, Real.sq_sqrt p.rho_mul_c_pos.le, Real.sq_sqrt p.tauQ_div_k_pos.le]
      have hcross : 0 ≤ 2 * (Real.sqrt (p.ρ * p.c) * ‖W.temp - U.temp‖) *
          (Real.sqrt (p.tauQ / p.k) * ‖W.flux - U.flux‖) := by positivity
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  have h1 : Real.sqrt (p.ρ * p.c) * ‖W.temp - U.temp‖ <
      Real.sqrt (p.ρ * p.c) * (ε / (2 * C)) :=
    mul_lt_mul_of_pos_left hu' (Real.sqrt_pos.mpr p.rho_mul_c_pos)
  have h2 : Real.sqrt (p.tauQ / p.k) * ‖W.flux - U.flux‖ <
      Real.sqrt (p.tauQ / p.k) * (ε / (2 * C)) :=
    mul_lt_mul_of_pos_left hv' (Real.sqrt_pos.mpr p.tauQ_div_k_pos)
  have hsum : Real.sqrt (p.ρ * p.c) * (ε / (2 * C)) +
      Real.sqrt (p.tauQ / p.k) * (ε / (2 * C)) = ε / 2 := by
    have hCne : C ≠ 0 := hC.ne'
    calc Real.sqrt (p.ρ * p.c) * (ε / (2 * C)) + Real.sqrt (p.tauQ / p.k) * (ε / (2 * C))
        = C * (ε / (2 * C)) := by ring
      _ = ε / 2 := by field_simp [hCne]
  linarith

/-! ### 3. Lax–Milgram Variational Formulation and Maximal Dissipativity -/

/-- The continuous bilinear form `ℬ : 𝒱 →L[ℝ] 𝒱 →L[ℝ] ℝ` associated with `(λ I - 𝒜) U = F`:
`ℬ((u, v), (ũ, ṽ)) = λ ρ c ⟪u, ũ⟫ + k⁻¹ (1 + λ τ_q) ⟪v, ṽ⟫ + ⟪v_x, ũ⟫ + k⁻¹ ⟪μ² v_x - k u, ṽ_x⟫`.
-/
def gkResolventBilin (p : GKParams) (lam : ℝ) : VarSpace p →L[ℝ] VarSpace p →L[ℝ] ℝ :=
  let pair (L₁ L₂ : VarSpace p →L[ℝ] L2On p.l) : VarSpace p →L[ℝ] VarSpace p →L[ℝ] ℝ :=
    (((innerSL ℝ (E := L2On p.l)).comp L₁).flip.comp L₂).flip
  (lam * p.ρ * p.c) • pair (VarSpace.tempL p) (VarSpace.tempL p) +
    ((1 / p.k) * (1 + lam * p.tauQ)) •
      pair (VarSpace.fluxValueL p) (VarSpace.fluxValueL p) +
    pair (VarSpace.fluxGradL p) (VarSpace.tempL p) +
    (p.muSq / p.k) • pair (VarSpace.fluxGradL p) (VarSpace.fluxGradL p) -
    pair (VarSpace.tempL p) (VarSpace.fluxGradL p)

/-- Explicit inner-product expansion of `gkResolventBilin p lam` matching . -/
theorem gkResolventBilin_apply (p : GKParams) (lam : ℝ) (U V : VarSpace p) :
    gkResolventBilin p lam U V =
      lam * p.ρ * p.c * ⟪U.temp, V.temp⟫_ℝ +
        (1 / p.k) * (1 + lam * p.tauQ) *
          ⟪TauCeti.W1p0.valueL U.flux, TauCeti.W1p0.valueL V.flux⟫_ℝ +
        ⟪TauCeti.W1p0.gradientL U.flux, V.temp⟫_ℝ +
        (1 / p.k) *
          ⟪p.muSq • TauCeti.W1p0.gradientL U.flux - p.k • U.temp,
            TauCeti.W1p0.gradientL V.flux⟫_ℝ := by
  have hL : gkResolventBilin p lam U V =
      lam * p.ρ * p.c * ⟪U.temp, V.temp⟫_ℝ +
        (1 / p.k) * (1 + lam * p.tauQ) *
          ⟪TauCeti.W1p0.valueL U.flux, TauCeti.W1p0.valueL V.flux⟫_ℝ +
        ⟪TauCeti.W1p0.gradientL U.flux, V.temp⟫_ℝ +
        (p.muSq / p.k) * ⟪TauCeti.W1p0.gradientL U.flux, TauCeti.W1p0.gradientL V.flux⟫_ℝ -
        ⟪U.temp, TauCeti.W1p0.gradientL V.flux⟫_ℝ := by
    simp only [gkResolventBilin, sub_apply, add_apply, smul_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      VarSpace.tempL_apply, VarSpace.fluxValueL_apply, VarSpace.fluxGradL_apply, smul_eq_mul]
  let gU : L2On p.l := TauCeti.W1p0.gradientL U.flux
  let gV : L2On p.l := TauCeti.W1p0.gradientL V.flux
  have hsub : ⟪p.muSq • gU - p.k • U.temp, gV⟫_ℝ =
      p.muSq * ⟪gU, gV⟫_ℝ - p.k * ⟪U.temp, gV⟫_ℝ := by
    rw [inner_sub_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
  rw [hL]
  change _ = _ + (1 / p.k) * ⟪p.muSq • gU - p.k • U.temp, gV⟫_ℝ
  rw [hsub]
  have hk : p.k ≠ 0 := p.k_pos.ne'
  field_simp [hk]
  ring

/-- Coercivity of `gkResolventBilin p lam` on `VarSpace p` for every `λ > 0`. -/
theorem isCoercive_gkResolventBilin (p : GKParams) {lam : ℝ} (hlam : 0 < lam) :
    IsCoercive (gkResolventBilin p lam) := by
  let C : ℝ := min (lam * p.ρ * p.c) (min ((1 / p.k) * (1 + lam * p.tauQ)) (1 / p.k))
  have hC1_pos : 0 < lam * p.ρ * p.c := mul_pos (mul_pos hlam p.rho_pos) p.c_pos
  have hC2_pos : 0 < (1 / p.k) * (1 + lam * p.tauQ) :=
    mul_pos (one_div_pos.mpr p.k_pos) (add_pos zero_lt_one (mul_pos hlam p.tauQ_pos))
  have hC3_pos : 0 < 1 / p.k := one_div_pos.mpr p.k_pos
  have hC : 0 < C := lt_min hC1_pos (lt_min hC2_pos hC3_pos)
  refine ⟨C, hC, fun U ↦ ?_⟩
  let u : L2On p.l := U.temp
  let v : L2On p.l := TauCeti.W1p0.valueL U.flux
  let g : L2On p.l := TauCeti.W1p0.gradientL U.flux
  have hdiag : gkResolventBilin p lam U U =
      lam * p.ρ * p.c * ‖u‖ ^ 2 +
        (1 / p.k) * (1 + lam * p.tauQ) * ‖v‖ ^ 2 +
        (p.muSq / p.k) * ‖g‖ ^ 2 := by
    have h1 := gkResolventBilin_apply p lam U U
    change gkResolventBilin p lam U U =
      lam * p.ρ * p.c * ⟪u, u⟫_ℝ +
        (1 / p.k) * (1 + lam * p.tauQ) * ⟪v, v⟫_ℝ +
        ⟪g, u⟫_ℝ + (1 / p.k) * ⟪p.muSq • g - p.k • u, g⟫_ℝ at h1
    rw [h1, inner_sub_left, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm g u]
    have hk : p.k ≠ 0 := p.k_pos.ne'
    field_simp [hk]
    ring
  rw [hdiag, mul_assoc, ← sq, VarSpace.norm_sq_eq]
  change C * (‖u‖ ^ 2 + ‖v‖ ^ 2 + p.muSq * ‖g‖ ^ 2) ≤ _
  have hC1 : C ≤ lam * p.ρ * p.c := min_le_left _ _
  have hC2 : C ≤ (1 / p.k) * (1 + lam * p.tauQ) := (min_le_right _ _).trans (min_le_left _ _)
  have hC3 : C ≤ 1 / p.k := (min_le_right _ _).trans (min_le_right _ _)
  have h3 : C * p.muSq ≤ p.muSq / p.k := by
    calc C * p.muSq ≤ (1 / p.k) * p.muSq := mul_le_mul_of_nonneg_right hC3 p.muSq_pos.le
      _ = p.muSq / p.k := by ring
  nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖v‖, sq_nonneg ‖g‖]

/-- The bounded linear functional `𝒢 : 𝒱 →L[ℝ] ℝ` associated with `F = (f₁, f₂) ∈ ℋ`: `𝒢(ũ, ṽ)
= ρ c ⟪f₁, ũ⟫ + (τ_q / k) ⟪f₂, ṽ⟫`. -/
def gkResolventFunctional (p : GKParams) (F : PhaseSpace p) : VarSpace p →L[ℝ] ℝ :=
  (p.ρ * p.c) • ((innerSL ℝ F.temp).comp (VarSpace.tempL p)) +
    (p.tauQ / p.k) • ((innerSL ℝ F.flux).comp (VarSpace.fluxValueL p))

theorem gkResolventFunctional_apply (p : GKParams) (F : PhaseSpace p) (V : VarSpace p) :
    gkResolventFunctional p F V =
      p.ρ * p.c * ⟪F.temp, V.temp⟫_ℝ +
        (p.tauQ / p.k) * ⟪F.flux, TauCeti.W1p0.valueL V.flux⟫_ℝ := by
  simp [gkResolventFunctional, smul_eq_mul]

private lemma inner_testFunctionLp_eq {l : ℝ} (g : L2On l) (φ : 𝓓(gkInterval l, ℝ)) :
    ⟪g, TauCeti.testFunctionLp (mu := volume) (Omega := gkInterval l) 2 φ⟫_ℝ =
      ∫ x in (gkInterval l : Set ℝ), (φ : ℝ → ℝ) x * g x := by
  rw [L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := gkInterval l) 2 φ]
    with x hx
  rw [hx, RCLike.inner_apply, starRingEnd_apply, star_trivial]

private lemma inner_gradientTestFunctionLp_eq {l : ℝ} (σ : L2On l) (φ : 𝓓(gkInterval l, ℝ)) :
    ⟪σ, TauCeti.gradientTestFunctionLp (mu := volume) (Omega := gkInterval l) 2 φ⟫_ℝ =
      ∫ x in (gkInterval l : Set ℝ), deriv (φ : ℝ → ℝ) x * σ x := by
  rw [L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume)
      (Omega := gkInterval l) 2 φ] with x hx
  rw [hx, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  have hgrad : _root_.gradient (φ : ℝ → ℝ) x = deriv (φ : ℝ → ℝ) x := by
    have hd := ((φ.contDiff.of_le (by simp)).differentiable one_ne_zero x).hasDerivAt
    have hg := (hasGradientAt_iff_hasFDerivAt.mpr hd.hasFDerivAt).gradient
    simpa [InnerProductSpace.toDual_symm_apply] using hg
  rw [hgrad]

private lemma valueL_ofTestFunction_eq {l : ℝ} (φ : 𝓓(gkInterval l, ℝ)) :
    TauCeti.W1p0.valueL
        (⟨TauCeti.W1p.ofTestFunctionₗ volume (gkInterval l) 2 φ,
          TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ : H10On l) =
      TauCeti.testFunctionLp 2 φ := by
  rw [TauCeti.W1p0.valueL_apply]
  exact TauCeti.W1p.value_ofTestFunctionₗ φ

private lemma gradientL_ofTestFunction_eq {l : ℝ} (φ : 𝓓(gkInterval l, ℝ)) :
    TauCeti.W1p0.gradientL
        (⟨TauCeti.W1p.ofTestFunctionₗ volume (gkInterval l) 2 φ,
          TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ : H10On l) =
      TauCeti.gradientTestFunctionLp 2 φ := by
  rw [TauCeti.W1p0.gradientL_apply]
  exact TauCeti.W1p.gradient_ofTestFunctionₗ φ

private lemma testFunction_pair_of_weak_eq {l : ℝ} (σ g : L2On l)
    (hweak : ∀ vt : H10On l,
      ⟪σ, TauCeti.W1p0.gradientL vt⟫_ℝ = -⟪g, TauCeti.W1p0.valueL vt⟫_ℝ) :
    ∀ φ : 𝓓(gkInterval l, ℝ),
      ∫ x in (gkInterval l : Set ℝ), deriv (φ : ℝ → ℝ) x * σ x =
        -∫ x in (gkInterval l : Set ℝ), (φ : ℝ → ℝ) x * g x := by
  intro φ
  let vt : H10On l :=
    ⟨TauCeti.W1p.ofTestFunctionₗ volume (gkInterval l) 2 φ,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  have hL : ⟪σ, TauCeti.W1p0.gradientL vt⟫_ℝ =
      ∫ x in (gkInterval l : Set ℝ), deriv (φ : ℝ → ℝ) x * σ x :=
    (congrArg (⟪σ, ·⟫_ℝ) (gradientL_ofTestFunction_eq φ)).trans
      (inner_gradientTestFunctionLp_eq σ φ)
  have hR : ⟪g, TauCeti.W1p0.valueL vt⟫_ℝ =
      ∫ x in (gkInterval l : Set ℝ), (φ : ℝ → ℝ) x * g x :=
    (congrArg (⟪g, ·⟫_ℝ) (valueL_ofTestFunction_eq φ)).trans
      (inner_testFunctionLp_eq g φ)
  exact hL.symm.trans ((hweak vt).trans (congrArg Neg.neg hR))

private lemma solve_gkResolvent_temp_eq (p : GKParams) (lam : ℝ) (u : L2On p.l)
    (v : H10On p.l) (ft : L2On p.l)
    (heq1 : (lam * p.ρ * p.c) • u + TauCeti.W1p0.gradientL v = (p.ρ * p.c) • ft) :
    lam • u - (-(p.ρ * p.c)⁻¹) • TauCeti.W1p0.gradientL v = ft := by
  rw [neg_smul, sub_neg_eq_add]
  have hrc : p.ρ * p.c ≠ 0 := p.rho_mul_c_pos.ne'
  have hmul := congrArg ((p.ρ * p.c)⁻¹ • ·) heq1
  rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hrc, one_smul] at hmul
  have hcoeff : (p.ρ * p.c)⁻¹ * (lam * p.ρ * p.c) = lam := by
    rw [show (p.ρ * p.c)⁻¹ * (lam * p.ρ * p.c) =
        (p.ρ * p.c)⁻¹ * (p.ρ * p.c) * lam by ring, inv_mul_cancel₀ hrc, one_mul]
  rwa [hcoeff] at hmul

private lemma solve_gkResolvent_flux_eq (p : GKParams) (lam : ℝ) (v ff : L2On p.l) :
    lam • v - p.tauQ⁻¹ • (-v + ((1 + lam * p.tauQ) • v - p.tauQ • ff)) = ff := by
  have htau : p.tauQ ≠ 0 := p.tauQ_pos.ne'
  have hsimp : -v + ((1 + lam * p.tauQ) • v - p.tauQ • ff) =
      (lam * p.tauQ) • v - p.tauQ • ff := by
    rw [add_smul, one_smul]
    abel
  rw [hsimp, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ htau, one_smul]
  have hcoeff : p.tauQ⁻¹ * (lam * p.tauQ) = lam := by
    rw [show p.tauQ⁻¹ * (lam * p.tauQ) = p.tauQ⁻¹ * p.tauQ * lam by ring,
      inv_mul_cancel₀ htau, one_mul]
  rw [hcoeff]
  abel

private lemma gkOperator_smul_sub_apply_eq (p : GKParams) (lam : ℝ)
    (u : L2On p.l) (v : H10On p.l) (w : H1On p.l) (F : PhaseSpace p)
    (hw_val : TauCeti.W1p.value w = p.muSq • TauCeti.W1p0.gradientL v - p.k • u)
    (heq1 : (lam * p.ρ * p.c) • u + TauCeti.W1p0.gradientL v = (p.ρ * p.c) • F.temp)
    (hw_grad : TauCeti.W1p.gradient w =
      (1 + lam * p.tauQ) • TauCeti.W1p0.valueL v - p.tauQ • F.flux) :
    let U : PhaseSpace p := ⟨u, TauCeti.W1p0.valueL v⟩
    let hUdom : U ∈ (gkOperator p).domain := ⟨v, w, rfl, hw_val⟩
    lam • U - gkOperator p ⟨U, hUdom⟩ = F := by
  intro U hUdom
  have hflux_eq : gkDomainFlux ⟨U, hUdom⟩ = v :=
    gkDomainFlux_eq_of_valueL ⟨U, hUdom⟩ rfl
  have hstress_eq : gkDomainStress ⟨U, hUdom⟩ = w :=
    gkDomainStress_eq_of_value ⟨U, hUdom⟩ (by rw [hflux_eq]; exact hw_val)
  ext1
  · change lam • u - (-(p.ρ * p.c)⁻¹) • TauCeti.W1p0.gradientL (gkDomainFlux ⟨U, hUdom⟩) = F.temp
    rw [hflux_eq]
    exact solve_gkResolvent_temp_eq p lam u v F.temp heq1
  · change lam • TauCeti.W1p0.valueL v -
        p.tauQ⁻¹ • (-TauCeti.W1p0.valueL v + TauCeti.W1p.gradient (gkDomainStress ⟨U, hUdom⟩)) =
      F.flux
    rw [hstress_eq, hw_grad]
    exact solve_gkResolvent_flux_eq p lam (TauCeti.W1p0.valueL v) F.flux

/-- Surjectivity of `λ I - 𝒜 : D(𝒜) → ℋ` for every `λ > 0` via Lax–Milgram
(–). -/
theorem gkOperator_smul_sub_surjective (p : GKParams) {lam : ℝ} (hlam : 0 < lam) :
    Function.Surjective fun U : (gkOperator p).domain ↦
      lam • (U : PhaseSpace p) - gkOperator p U := by
  intro F
  obtain ⟨UV, hvar⟩ : ∃ UV : VarSpace p,
      ∀ V : VarSpace p, gkResolventBilin p lam UV V = gkResolventFunctional p F V := by
    let hcoerc := isCoercive_gkResolventBilin p hlam
    let gRiesz : VarSpace p :=
      (InnerProductSpace.toDual ℝ (VarSpace p)).symm (gkResolventFunctional p F)
    refine ⟨hcoerc.continuousLinearEquivOfBilin.symm gRiesz, fun V ↦ ?_⟩
    rw [← hcoerc.continuousLinearEquivOfBilin_apply]
    simp only [ContinuousLinearEquiv.apply_symm_apply, gRiesz,
      InnerProductSpace.toDual_symm_apply]
  -- Equation (eq.01b): test against (ũ, 0)
  have heq1 : (lam * p.ρ * p.c) • UV.temp + TauCeti.W1p0.gradientL UV.flux =
      (p.ρ * p.c) • F.temp := by
    have horth : ∀ ut : L2On p.l,
        ⟪(lam * p.ρ * p.c) • UV.temp + TauCeti.W1p0.gradientL UV.flux - (p.ρ * p.c) • F.temp,
          ut⟫_ℝ = 0 := by
      intro ut
      have hv := hvar ⟨ut, 0⟩
      rw [gkResolventBilin_apply, gkResolventFunctional_apply] at hv
      have h0v : TauCeti.W1p0.valueL (0 : H10On p.l) = 0 := map_zero _
      have h0g : TauCeti.W1p0.gradientL (0 : H10On p.l) = 0 := map_zero _
      rw [h0v, h0g, inner_zero_right, inner_zero_right, inner_zero_right] at hv
      rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
        RCLike.conj_to_real, RCLike.conj_to_real]
      linarith
    have hzero := inner_self_eq_zero.mp (horth _)
    exact sub_eq_zero.mp hzero
  -- Equation (eq.02b): test against (0, ṽ)
  let σ : L2On p.l := p.muSq • TauCeti.W1p0.gradientL UV.flux - p.k • UV.temp
  let g : L2On p.l := (1 + lam * p.tauQ) • TauCeti.W1p0.valueL UV.flux - p.tauQ • F.flux
  have hweak_σ : ∀ vt : H10On p.l,
      ⟪σ, TauCeti.W1p0.gradientL vt⟫_ℝ = -⟪g, TauCeti.W1p0.valueL vt⟫_ℝ := by
    intro vt
    have hv := hvar ⟨0, vt⟩
    rw [gkResolventBilin_apply, gkResolventFunctional_apply] at hv
    simp only [inner_zero_right, mul_zero, zero_add, add_zero] at hv
    let vv : L2On p.l := TauCeti.W1p0.valueL vt
    let gv : L2On p.l := TauCeti.W1p0.gradientL vt
    have h1 : ⟪g, vv⟫_ℝ =
        (1 + lam * p.tauQ) * ⟪TauCeti.W1p0.valueL UV.flux, vv⟫_ℝ - p.tauQ * ⟪F.flux, vv⟫_ℝ := by
      dsimp only [g]
      rw [inner_sub_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real]
    have hk : p.k ≠ 0 := p.k_pos.ne'
    have hmul : p.k * ((1 / p.k) * (1 + lam * p.tauQ) * ⟪TauCeti.W1p0.valueL UV.flux, vv⟫_ℝ +
        (1 / p.k) * ⟪σ, gv⟫_ℝ) = p.k * ((p.tauQ / p.k) * ⟪F.flux, vv⟫_ℝ) :=
      congrArg (p.k * ·) hv
    have hL : p.k * ((1 / p.k) * (1 + lam * p.tauQ) * ⟪TauCeti.W1p0.valueL UV.flux, vv⟫_ℝ +
        (1 / p.k) * ⟪σ, gv⟫_ℝ) =
        (1 + lam * p.tauQ) * ⟪TauCeti.W1p0.valueL UV.flux, vv⟫_ℝ + ⟪σ, gv⟫_ℝ := by
      field_simp [hk]
    have hR : p.k * ((p.tauQ / p.k) * ⟪F.flux, vv⟫_ℝ) = p.tauQ * ⟪F.flux, vv⟫_ℝ := by
      field_simp [hk]
    change ⟪σ, gv⟫_ℝ = -⟪g, vv⟫_ℝ
    linarith
  have hpair := testFunction_pair_of_weak_eq σ g hweak_σ
  obtain ⟨w, hw_val, hw_grad⟩ := exists_h1On_of_testFunction σ g hpair
  exact ⟨⟨⟨UV.temp, TauCeti.W1p0.valueL UV.flux⟩, ⟨UV.flux, w, rfl, hw_val⟩⟩,
    gkOperator_smul_sub_apply_eq p lam UV.temp UV.flux w F hw_val heq1 hw_grad⟩

/-- The Guyer–Krumhansl operator `𝒜` is m-dissipative on `ℋ`. -/
theorem isMDissipative_gkOperator (p : GKParams) :
    TauCeti.Semigroups.IsMDissipative (gkOperator p) :=
  (isDissipative_gkOperator p).isMDissipative one_pos (gkOperator_smul_sub_surjective p one_pos)

/-! ### 4. Lumer–Phillips Contraction Semigroup, Well-Posedness, and Energy Law -/

/-- The strongly continuous contraction semigroup `e^{t 𝒜}` generated by `gkOperator p` on
`PhaseSpace p` via the Lumer–Phillips theorem (Theorem ). -/
def gkSemigroup (p : GKParams) : TauCeti.Semigroups.ContractionSemigroup (PhaseSpace p) :=
  (isMDissipative_gkOperator p).yosidaLimitSemigroup (dense_gkDomain p)

/-- The infinitesimal generator of `gkSemigroup p` is exactly `gkOperator p`. -/
@[simp]
theorem gkSemigroup_generator (p : GKParams) :
    (gkSemigroup p).toStronglyContinuousSemigroup.generator = gkOperator p :=
  (isMDissipative_gkOperator p).yosidaLimitSemigroup_generator (dense_gkDomain p)

/-- The semigroup operator domain of `gkSemigroup p` equals `gkDomainSubmodule p`. -/
@[simp]
theorem gkSemigroup_domain (p : GKParams) :
    (gkSemigroup p).toStronglyContinuousSemigroup.domain = gkDomainSubmodule p := by
  rw [← (gkSemigroup p).toStronglyContinuousSemigroup.generator_domain, gkSemigroup_generator,
    gkOperator_domain]

/-- Time-evolution orbit `t ↦ e^{t 𝒜} U₀` on `PhaseSpace p`. -/
def gkOrbit (p : GKParams) (U₀ : PhaseSpace p) (t : ℝ) : PhaseSpace p :=
  (gkSemigroup p).toStronglyContinuousSemigroup.realOperator t U₀

theorem gkOrbit_def (p : GKParams) (U₀ : PhaseSpace p) (t : ℝ) :
    gkOrbit p U₀ t = (gkSemigroup p).toStronglyContinuousSemigroup.realOperator t U₀ := rfl

@[simp]
theorem gkOrbit_zero (p : GKParams) (U₀ : PhaseSpace p) :
    gkOrbit p U₀ 0 = U₀ :=
  (gkSemigroup p).toStronglyContinuousSemigroup.realOperator_zero_apply U₀

/-- Contraction bound `‖e^{t 𝒜} U₀‖_ℋ ≤ ‖U₀‖_ℋ` for every `t : ℝ`. -/
theorem norm_gkOrbit_le (p : GKParams) (U₀ : PhaseSpace p) (t : ℝ) :
    ‖gkOrbit p U₀ t‖ ≤ ‖U₀‖ := by
  rw [gkOrbit_def]
  have hcontr := (gkSemigroup p).contracting_real t
  calc ‖(gkSemigroup p).toStronglyContinuousSemigroup.realOperator t U₀‖
      ≤ ‖(gkSemigroup p).toStronglyContinuousSemigroup.realOperator t‖ * ‖U₀‖ :=
        ContinuousLinearMap.le_opNorm _ U₀
    _ ≤ 1 * ‖U₀‖ := mul_le_mul_of_nonneg_right hcontr (norm_nonneg U₀)
    _ = ‖U₀‖ := one_mul _

/-- Domain invariance: if `U₀ ∈ D(𝒜)`, then `e^{t 𝒜} U₀ ∈ D(𝒜)` for all `t : ℝ`. -/
theorem gkOrbit_mem_domain {p : GKParams} {U₀ : PhaseSpace p}
    (hU₀ : U₀ ∈ (gkOperator p).domain) (t : ℝ) :
    gkOrbit p U₀ t ∈ (gkOperator p).domain := by
  rw [gkOrbit_def, gkOperator_domain, ← gkSemigroup_domain]
  exact (gkSemigroup p).toStronglyContinuousSemigroup.realOperator_mem_domain
    (by rw [gkSemigroup_domain]; exact hU₀)

private lemma linearPMap_eq_apply {X : Type*} [AddCommGroup X] [Module ℝ X]
    {A B : X →ₗ.[ℝ] X} (hAB : A = B) {x : X} (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) :
    A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  subst hAB
  rfl

/-- Commutation of the semigroup with `𝒜` on `D(𝒜)`: `𝒜 (e^{t 𝒜} U₀) = e^{t 𝒜} (𝒜 U₀)`. -/
theorem gkOperator_gkOrbit {p : GKParams} (U₀ : (gkOperator p).domain) (t : ℝ) :
    gkOperator p ⟨gkOrbit p U₀ t, gkOrbit_mem_domain U₀.2 t⟩ =
      gkOrbit p (gkOperator p U₀) t := by
  let S := (gkSemigroup p).toStronglyContinuousSemigroup
  have hgen : S.generator = gkOperator p := gkSemigroup_generator p
  have hdom : (U₀ : PhaseSpace p) ∈ S.domain := by
    rw [gkSemigroup_domain]
    exact U₀.2
  have hcomm := S.realOperator_generator_map (s := t) ⟨(U₀ : PhaseSpace p), hdom⟩
  have hL : gkOperator p ⟨gkOrbit p U₀ t, gkOrbit_mem_domain U₀.2 t⟩ =
      S.generator ⟨S.realOperator t (U₀ : PhaseSpace p),
        by rw [S.generator_domain]; exact S.realOperator_mem_domain hdom⟩ :=
    linearPMap_eq_apply hgen.symm _ _
  have hR : gkOperator p U₀ = S.generator ⟨(U₀ : PhaseSpace p),
      by rw [S.generator_domain]; exact hdom⟩ :=
    linearPMap_eq_apply hgen.symm _ _
  rw [hL, hcomm, ← hR]
  rfl

/-- **Theorem  (Part 1 — Mild / Weak Well-Posedness)**:
for every `U₀ ∈ ℋ`, the Cauchy problem `U_t = 𝒜 U`, `U(0) = U₀` admits a unique mild solution
`U(t) = e^{t 𝒜} U₀ ∈ C([0, ∞); ℋ)` on `[0, ∞)`. -/
theorem gk_wellPosed_mild (p : GKParams) (U₀ : PhaseSpace p) :
    TauCeti.Semigroups.IsMildSolution (gkOperator p) U₀ (gkOrbit p U₀) ∧
      ∀ V : ℝ → PhaseSpace p,
        TauCeti.Semigroups.IsMildSolution (gkOperator p) U₀ V →
          EqOn V (gkOrbit p U₀) (Ici 0) := by
  have hgen := gkSemigroup_generator p
  have hmild : TauCeti.Semigroups.IsMildSolution (gkOperator p) U₀ (gkOrbit p U₀) := by
    rw [← hgen]
    exact (gkSemigroup p).toStronglyContinuousSemigroup.isMildSolution_realOperator U₀
  refine ⟨hmild, fun V hV ↦ ?_⟩
  rw [← hgen] at hV hmild
  exact hV.unique hmild

/-- **Theorem  (Part 2 — Classical Well-Posedness)**:
for every `U₀ ∈ D(𝒜)`, the orbit `U(t) = e^{t 𝒜} U₀` is the unique classical solution of
`U_t = 𝒜 U`, `U(0) = U₀` in `C¹([0, ∞); ℋ) ∩ C([0, ∞); D(𝒜))`. -/
theorem gk_wellPosed_classical (p : GKParams) (U₀ : (gkOperator p).domain) :
    TauCeti.Semigroups.IsClassicalSolution (gkOperator p) (U₀ : PhaseSpace p)
        (gkOrbit p (U₀ : PhaseSpace p)) ∧
      ∀ V : ℝ → PhaseSpace p,
        TauCeti.Semigroups.IsClassicalSolution (gkOperator p) (U₀ : PhaseSpace p) V →
          EqOn V (gkOrbit p (U₀ : PhaseSpace p)) (Ici 0) := by
  let x : PhaseSpace p := U₀
  have hgen := gkSemigroup_generator p
  have hdom : x ∈ (gkSemigroup p).toStronglyContinuousSemigroup.domain := by
    rw [gkSemigroup_domain]
    exact U₀.2
  have hclass : TauCeti.Semigroups.IsClassicalSolution (gkOperator p) x (gkOrbit p x) := by
    rw [← hgen]
    exact (gkSemigroup p).toStronglyContinuousSemigroup.isClassicalSolution_realOperator
      ⟨x, hdom⟩
  refine ⟨hclass, fun V hV ↦ ?_⟩
  change TauCeti.Semigroups.IsClassicalSolution (gkOperator p) x V at hV
  rw [← hgen] at hV hclass
  exact hV.unique hclass

/-- Continuous differentiability of `t ↦ gkOrbit p U₀ t` on `[0, ∞)` with derivative
`𝒜 (gkOrbit p U₀ t)`. -/
theorem hasDerivWithinAt_gkOrbit {p : GKParams} (U₀ : (gkOperator p).domain)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (gkOrbit p (U₀ : PhaseSpace p))
      (gkOperator p ⟨gkOrbit p (U₀ : PhaseSpace p) t, gkOrbit_mem_domain U₀.2 t⟩) (Ici 0) t :=
  (gk_wellPosed_classical p U₀).1.hasDerivWithinAt ht

/-- **Continuous energy dissipation law** (, repaired to nonstrict `≤ 0`):
for every `U₀ ∈ D(𝒜)` and `t ≥ 0`,
`(d/dt) E(e^{t 𝒜} U₀) = -(1 / k) ‖q(t)‖² - (μ² / k) ‖q_x(t)‖² ≤ 0`. -/
theorem hasDerivWithinAt_functionalEnergy_gkOrbit {p : GKParams} (U₀ : (gkOperator p).domain)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ functionalEnergy p (gkOrbit p (U₀ : PhaseSpace p) s))
      (-(1 / p.k) * ‖(gkOrbit p (U₀ : PhaseSpace p) t).flux‖ ^ 2 -
        (p.muSq / p.k) *
          ‖TauCeti.W1p0.gradientL
            (gkDomainFlux ⟨gkOrbit p (U₀ : PhaseSpace p) t, gkOrbit_mem_domain U₀.2 t⟩)‖ ^ 2)
      (Ici 0) t := by
  have hd := hasDerivWithinAt_gkOrbit U₀ ht
  have hinner := hd.inner ℝ hd
  have hhalf := hinner.const_mul (1 / 2 : ℝ)
  have hfun : (fun s ↦ functionalEnergy p (gkOrbit p (U₀ : PhaseSpace p) s)) =
      fun s ↦ (1 / 2 : ℝ) *
        ⟪gkOrbit p (U₀ : PhaseSpace p) s, gkOrbit p (U₀ : PhaseSpace p) s⟫_ℝ := by
    ext s
    rw [functionalEnergy_def, real_inner_self_eq_norm_sq]
  rw [hfun]
  refine hhalf.congr_deriv ?_
  rw [real_inner_comm (gkOrbit p (U₀ : PhaseSpace p) t), ← two_mul, ← mul_assoc,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul, real_inner_comm]
  exact inner_gkOperator_self ⟨gkOrbit p (U₀ : PhaseSpace p) t, gkOrbit_mem_domain U₀.2 t⟩

/-- The functional energy `E(e^{t 𝒜} U₀)` is nonincreasing on `[0, ∞)` for every `U₀ ∈ ℋ`. -/
theorem functionalEnergy_gkOrbit_antitone (p : GKParams) (U₀ : PhaseSpace p) :
    AntitoneOn (fun t ↦ functionalEnergy p (gkOrbit p U₀ t)) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  dsimp only
  rw [functionalEnergy_def, functionalEnergy_def]
  have hsub : 0 ≤ t₂ - t₁ := sub_nonneg.mpr hle
  have hsg : gkOrbit p U₀ t₂ = gkOrbit p (gkOrbit p U₀ t₁) (t₂ - t₁) := by
    rw [gkOrbit_def, gkOrbit_def, gkOrbit_def,
      ← (gkSemigroup p).toStronglyContinuousSemigroup.realOperator_add_apply (t₂ - t₁) t₁ hsub ht₁,
      sub_add_cancel]
  rw [hsg]
  have hle_norm : ‖gkOrbit p (gkOrbit p U₀ t₁) (t₂ - t₁)‖ ≤ ‖gkOrbit p U₀ t₁‖ :=
    norm_gkOrbit_le p (gkOrbit p U₀ t₁) (t₂ - t₁)
  nlinarith [sq_nonneg ‖gkOrbit p (gkOrbit p U₀ t₁) (t₂ - t₁)‖, norm_nonneg (gkOrbit p U₀ t₁),
    norm_nonneg (gkOrbit p (gkOrbit p U₀ t₁) (t₂ - t₁))]

/-- Continuous dependence on initial data via contraction linearity:
`‖e^{t 𝒜} U₀ - e^{t 𝒜} V₀‖_ℋ ≤ ‖U₀ - V₀‖_ℋ` for all `U₀, V₀ ∈ ℋ` and `t : ℝ`. -/
theorem norm_gkOrbit_sub_le (p : GKParams) (U₀ V₀ : PhaseSpace p) (t : ℝ) :
    ‖gkOrbit p U₀ t - gkOrbit p V₀ t‖ ≤ ‖U₀ - V₀‖ := by
  have hsub : gkOrbit p U₀ t - gkOrbit p V₀ t = gkOrbit p (U₀ - V₀) t := by
    rw [gkOrbit_def, gkOrbit_def, gkOrbit_def, map_sub]
  rw [hsub]
  exact norm_gkOrbit_le p (U₀ - V₀) t

/-- Continuity of `t ↦ 𝒜 (e^{t 𝒜} U₀)` in `ℋ` on `[0, ∞)` for `U₀ ∈ D(𝒜)`, witnessing
`U ∈ C([0, ∞); D(𝒜))` in the graph norm. -/
theorem continuousOn_gkOperator_gkOrbit (p : GKParams) (U₀ : (gkOperator p).domain) :
    ContinuousOn
      (fun t ↦ gkOperator p ⟨gkOrbit p (U₀ : PhaseSpace p) t, gkOrbit_mem_domain U₀.2 t⟩)
      (Ici 0) := by
  have hfun : (fun t ↦ gkOperator p ⟨gkOrbit p (U₀ : PhaseSpace p) t, gkOrbit_mem_domain U₀.2 t⟩) =
      gkOrbit p (gkOperator p U₀) :=
    funext fun t ↦ gkOperator_gkOrbit U₀ t
  rw [hfun]
  exact (gk_wellPosed_mild p (gkOperator p U₀)).1.continuousOn

/-- **Theorem  (Unified Well-Posedness)**:
combines mild well-posedness (existence, continuity in `ℋ`, uniqueness, and continuous dependence
on initial data for `U₀ ∈ ℋ`) with classical well-posedness (existence in `C¹([0, ∞); ℋ)`,
continuity of `t ↦ 𝒜 (U(t))` in `ℋ` for the graph norm on `D(𝒜)`, and uniqueness for
`U₀ ∈ D(𝒜)`). -/
theorem gk_wellPosed (p : GKParams) :
    (∀ U₀ : PhaseSpace p,
      TauCeti.Semigroups.IsMildSolution (gkOperator p) U₀ (gkOrbit p U₀) ∧
        ContinuousOn (gkOrbit p U₀) (Ici 0) ∧
        (∀ V, TauCeti.Semigroups.IsMildSolution (gkOperator p) U₀ V →
          EqOn V (gkOrbit p U₀) (Ici 0)) ∧
        ∀ V₀ t, ‖gkOrbit p U₀ t - gkOrbit p V₀ t‖ ≤ ‖U₀ - V₀‖) ∧
    (∀ U₀ : (gkOperator p).domain,
      TauCeti.Semigroups.IsClassicalSolution (gkOperator p) (U₀ : PhaseSpace p)
          (gkOrbit p (U₀ : PhaseSpace p)) ∧
        ContinuousOn
          (fun t ↦ gkOperator p ⟨gkOrbit p (U₀ : PhaseSpace p) t, gkOrbit_mem_domain U₀.2 t⟩)
          (Ici 0) ∧
        ∀ V, TauCeti.Semigroups.IsClassicalSolution (gkOperator p) (U₀ : PhaseSpace p) V →
          EqOn V (gkOrbit p (U₀ : PhaseSpace p)) (Ici 0)) := by
  refine ⟨fun U₀ ↦ ?_, fun U₀ ↦ ?_⟩
  · have hm := gk_wellPosed_mild p U₀
    exact ⟨hm.1, hm.1.continuousOn, hm.2, fun V₀ t ↦ norm_gkOrbit_sub_le p U₀ V₀ t⟩
  · have hc := gk_wellPosed_classical p U₀
    exact ⟨hc.1, continuousOn_gkOperator_gkOrbit p U₀, hc.2⟩

end Papers.arxiv_2207_05716
