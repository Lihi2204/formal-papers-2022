module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Zougheib, Toufic El Arwadi, Mohammad
   El-Hindi, "Energy decay analysis for Porous elastic system with microtemperature : A second
   spectrum approach", arXiv:2205.04337, https://arxiv.org/abs/2205.04337. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_04337.FiniteElement
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Fully Discrete Backward-Euler Finite Element Scheme `(NP)` and Discrete Energy Decay

Section 4 (`main.tex:525-627`) of `arXiv:2205.04337v1` under standard Lean axioms: uniform time
grid `timeGrid`, backward difference `backwardDiff`, fully discrete scheme `(NP)`
(`IsDiscreteStepNP`, `DiscreteTrajectoryNP`) on `(femSubspace P hs)^5` with unconditional unique
solvability (`exists_unique_discreteStepNP`), discrete energy `discreteEnergy`, discrete first-eq.
compatibility (`IsDiscreteEq1Compatible`, `IsDiscreteStateCompatible`), exact dissipation law
`discreteEnergy_sub_div_eq`, sharp repaired decay theorems, and closed-form counterexamples.
- `main.tex:540-554` -> `timeGrid`, `backwardDiff`, `IsDiscreteStepNP`, `discreteEnergy_eq`
- `main.tex:555-627` (Proposition 1) -> `IsDiscreteEq1Compatible`, `discreteEnergy_sub_div_eq`,
  `discreteEnergy_diff_lt_zero_iff`, `discreteTrajectoryNP_energy_diff_nonpos_of_two_le`,
  `discreteTrajectoryNP_energy_diff_nonpos_of_compatible`
- **Formalization notes** (`main.tex:555-558`, `arXiv:2205.04337v1`): Proposition 1 claims
  `(E_n - E_{n-1}) / Δt < 0` for `n = 0, ..., N`. First, `E_{-1}` is undefined at `n = 0`, and
  `init = 0` gives `(E_1 - E_0) / Δt = 0` (`counterexample_discreteEnergy_zero_equilibrium`).
  Second, `(n2.6)` (`main.tex:605-617`) uses step-`(n - 1)` discrete Eq. 1, automatic for `n ≥ 2`
  (`IsDiscreteStepNP.isDiscreteStateCompatible`) but requiring `IsDiscreteStateCompatible` at
  `n = 1`; without it (`s = 2`, `Δt = 1`, `init = (ψ₁, 0, 0, 0, 0)`),
  `(E_1 - E_0) / Δt = 62088 / 169 > 0` (`counterexample_discreteEnergy_incompatible_step_one`).
-/
public section
noncomputable section
namespace Papers.arxiv_2205_04337
open scoped InnerProductSpace
attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup
attribute [local instance] TauCeti.W1p0.instInnerProductSpace

/-! ### Uniform time grid and backward-Euler difference operator -/

/-- Uniform time grid `t_n = n * Δt`. -/
@[expose] def timeGrid (Δt : ℝ) (n : ℕ) : ℝ := (n : ℝ) * Δt
theorem timeGrid_def (Δt : ℝ) (n : ℕ) : timeGrid Δt n = (n : ℝ) * Δt := rfl
@[simp] theorem timeGrid_zero (Δt : ℝ) : timeGrid Δt 0 = 0 := by simp [timeGrid_def]
/-- Successor step identity `t_{n+1} = t_n + Δt`. -/
theorem timeGrid_succ (Δt : ℝ) (n : ℕ) : timeGrid Δt (n + 1) = timeGrid Δt n + Δt := by
  simp only [timeGrid_def, Nat.cast_add, Nat.cast_one]; ring
@[simp] theorem timeGrid_succ_sub (Δt : ℝ) (n : ℕ) : timeGrid Δt (n + 1) - timeGrid Δt n = Δt := by
  rw [timeGrid_succ, add_sub_cancel_left]

/-- Backward-Euler difference quotient `σ f^n = Δt⁻¹ • (curr - prev)`. -/
@[expose] def backwardDiff {E : Type*} [AddCommGroup E] [Module ℝ E] (Δt : ℝ) (curr prev : E) : E :=
  Δt⁻¹ • (curr - prev)
theorem backwardDiff_def {E : Type*} [AddCommGroup E] [Module ℝ E] (Δt : ℝ) (curr prev : E) :
    backwardDiff Δt curr prev = Δt⁻¹ • (curr - prev) := rfl
@[simp] theorem backwardDiff_self {E : Type*} [AddCommGroup E] [Module ℝ E] (Δt : ℝ) (x : E) :
    backwardDiff Δt x x = 0 := by rw [backwardDiff_def, sub_self, smul_zero]
/-- Continuous linear maps commute with `backwardDiff`. -/
theorem map_backwardDiff {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] (L : E →L[ℝ] F) (Δt : ℝ) (curr prev : E) :
    L (backwardDiff Δt curr prev) = backwardDiff Δt (L curr) (L prev) := by
  rw [backwardDiff_def, map_smul, map_sub, backwardDiff_def]
@[simp] theorem coe_backwardDiff_submodule {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Submodule ℝ E) (Δt : ℝ) (curr prev : ↥W) :
    ((backwardDiff Δt curr prev : ↥W) : E) = backwardDiff Δt (curr : E) (prev : E) := by
  rw [backwardDiff_def, Submodule.coe_smul_of_tower, Submodule.coe_sub, backwardDiff_def]
/-- Reconstruction identity `curr = prev + Δt • backwardDiff Δt curr prev` when `Δt ≠ 0`. -/
theorem eq_add_smul_backwardDiff {E : Type*} [AddCommGroup E] [Module ℝ E] {Δt : ℝ}
    (hΔt : Δt ≠ 0) (curr prev : E) : curr = prev + Δt • backwardDiff Δt curr prev := by
  rw [backwardDiff_def, smul_smul, mul_inv_cancel₀ hΔt, one_smul, add_sub_cancel]
private lemma eq_sub_smul_backwardDiff {E : Type*} [AddCommGroup E] [Module ℝ E] {Δt : ℝ}
    (hΔt : Δt ≠ 0) (curr prev : E) : prev = curr - Δt • backwardDiff Δt curr prev := by
  nth_rw 1 [eq_add_smul_backwardDiff hΔt curr prev]; rw [add_sub_cancel_right]
/-- Vanishing characterization `backwardDiff Δt curr prev = 0 ↔ curr = prev` for `Δt ≠ 0`. -/
theorem backwardDiff_eq_zero_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {Δt : ℝ}
    (hΔt : Δt ≠ 0) (curr prev : E) : backwardDiff Δt curr prev = 0 ↔ curr = prev := by
  rw [backwardDiff_def, smul_eq_zero, inv_eq_zero]; simp [hΔt, sub_eq_zero]
/-- Discrete polarization `⟪σ f^n, f^n⟫ = (‖f^n‖² - ‖f^{n-1}‖²)/(2 Δt) + (Δt/2) ‖σ f^n‖²`. -/
theorem inner_backwardDiff_curr {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Δt : ℝ} (hΔt : Δt ≠ 0) (curr prev : H) :
    ⟪backwardDiff Δt curr prev, curr⟫_ℝ =
      (‖curr‖ ^ 2 - ‖prev‖ ^ 2) / (2 * Δt) + (Δt / 2) * ‖backwardDiff Δt curr prev‖ ^ 2 := by
  have hnorm : ‖prev‖ ^ 2 = ‖curr‖ ^ 2 - 2 * Δt * ⟪backwardDiff Δt curr prev, curr⟫_ℝ +
      Δt ^ 2 * ‖backwardDiff Δt curr prev‖ ^ 2 := by
    nth_rw 1 [eq_sub_smul_backwardDiff hΔt curr prev]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right,
      real_inner_comm curr]; ring
  rw [hnorm]; field_simp [hΔt]; ring
/-- Discrete product rule `⟪b₁, σ a⟫ + ⟪a₁, σ b⟫ = (⟪a₁, b₁⟫ - ⟪a₀, b₀⟫)/Δt + Δt ⟪σ a, σ b⟫`. -/
theorem inner_backwardDiff_cross {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Δt : ℝ} (hΔt : Δt ≠ 0) (a₁ a₀ b₁ b₀ : H) :
    ⟪b₁, backwardDiff Δt a₁ a₀⟫_ℝ + ⟪a₁, backwardDiff Δt b₁ b₀⟫_ℝ =
      (⟪a₁, b₁⟫_ℝ - ⟪a₀, b₀⟫_ℝ) / Δt + Δt * ⟪backwardDiff Δt a₁ a₀, backwardDiff Δt b₁ b₀⟫_ℝ := by
  have hinner : ⟪a₀, b₀⟫_ℝ = ⟪a₁, b₁⟫_ℝ - Δt * ⟪a₁, backwardDiff Δt b₁ b₀⟫_ℝ -
      Δt * ⟪b₁, backwardDiff Δt a₁ a₀⟫_ℝ +
      Δt ^ 2 * ⟪backwardDiff Δt a₁ a₀, backwardDiff Δt b₁ b₀⟫_ℝ := by
    nth_rw 1 [eq_sub_smul_backwardDiff hΔt a₁ a₀]; nth_rw 1 [eq_sub_smul_backwardDiff hΔt b₁ b₀]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right]
    simp only [conj_trivial]; rw [real_inner_comm (backwardDiff Δt a₁ a₀) b₁]; ring
  rw [hinner]; field_simp [hΔt]; ring

/-! ### Discrete state space `(S_h^0)^5` and discrete energy `E_n` -/

/-- Discrete 5-component finite element state `(u_h^n, û_h^n, z_h^n, φ_h^n, w_h^n)` in
`(femSubspace P hs)^5`. -/
abbrev DiscreteState (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) : Type :=
  ↥(femSubspace P hs) × ↥(femSubspace P hs) × ↥(femSubspace P hs) ×
    ↥(femSubspace P hs) × ↥(femSubspace P hs)
/-- Canonical linear embedding of `DiscreteState P hs` into `PhaseSpaceH P.l`. -/
@[expose] def discreteToPhaseSpace (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (S : DiscreteState P hs) : PhaseSpaceH P.l :=
  ((S.1 : BeamH10 P.l), (S.2.1 : BeamH10 P.l), h10ValL P.l (S.2.2.1 : BeamH10 P.l),
    (S.2.2.2.1 : BeamH10 P.l), h10ValL P.l (S.2.2.2.2 : BeamH10 P.l))
theorem discreteToPhaseSpace_def (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (S : DiscreteState P hs) : discreteToPhaseSpace P hs S =
      ((S.1 : BeamH10 P.l), (S.2.1 : BeamH10 P.l), h10ValL P.l (S.2.2.1 : BeamH10 P.l),
        (S.2.2.2.1 : BeamH10 P.l), h10ValL P.l (S.2.2.2.2 : BeamH10 P.l)) := rfl
@[simp] theorem discreteToPhaseSpace_zero (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) :
    discreteToPhaseSpace P hs 0 = 0 := by
  simp only [discreteToPhaseSpace_def, Prod.fst_zero, Prod.snd_zero, ZeroMemClass.coe_zero,
    map_zero]; rfl
/-- Injectivity of `discreteToPhaseSpace P hs`. -/
theorem discreteToPhaseSpace_injective (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) :
    Function.Injective (discreteToPhaseSpace P hs) := by
  rintro ⟨u₁, v₁, z₁, φ₁, w₁⟩ ⟨u₂, v₂, z₂, φ₂, w₂⟩ h
  simp only [discreteToPhaseSpace_def, Prod.mk.injEq] at h; rcases h with ⟨hu, hv, hz, hφ, hw⟩
  exact Prod.ext (Subtype.ext hu) (Prod.ext (Subtype.ext hv)
    (Prod.ext (Subtype.ext (h10ValL_injective P.l hz))
      (Prod.ext (Subtype.ext hφ) (Subtype.ext (h10ValL_injective P.l hw)))))
/-- Completed-square discrete energy `E_n` of `S : DiscreteState P hs`. -/
@[expose] def discreteEnergy (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (S : DiscreteState P hs) : ℝ := energy P (discreteToPhaseSpace P hs S)
theorem discreteEnergy_def (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (S : DiscreteState P hs) : discreteEnergy P hs S = energy P (discreteToPhaseSpace P hs S) := rfl
/-- Unfactored quadratic form of the discrete energy `E_n`. -/
@[expose] def discreteEnergyQuadratic (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (S : DiscreteState P hs) : ℝ := energyQuadratic P (discreteToPhaseSpace P hs S)
theorem discreteEnergyQuadratic_def (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (S : DiscreteState P hs) :
    discreteEnergyQuadratic P hs S = energyQuadratic P (discreteToPhaseSpace P hs S) := rfl
/-- Explicit unfactored quadratic expansion of `discreteEnergyQuadratic`. -/
theorem discreteEnergyQuadratic_eq (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (S : DiscreteState P hs) : discreteEnergyQuadratic P hs S = (1 / 2 : ℝ) * (
      P.ρ * ‖h10ValL P.l (S.2.1 : BeamH10 P.l)‖ ^ 2 + P.μ * ‖h10GradL P.l (S.1 : BeamH10 P.l)‖ ^ 2 +
      P.δ * ‖h10GradL P.l (S.2.2.2.1 : BeamH10 P.l)‖ ^ 2 +
      P.ξ * ‖h10ValL P.l (S.2.2.2.1 : BeamH10 P.l)‖ ^ 2 +
      (P.J * P.ρ / P.b) * ‖h10ValL P.l (S.2.2.1 : BeamH10 P.l)‖ ^ 2 +
      (P.J * P.μ / P.b) * ‖h10GradL P.l (S.2.1 : BeamH10 P.l)‖ ^ 2 +
      P.α * ‖h10ValL P.l (S.2.2.2.2 : BeamH10 P.l)‖ ^ 2 +
      2 * P.b * ⟪h10GradL P.l (S.1 : BeamH10 P.l), h10ValL P.l (S.2.2.2.1 : BeamH10 P.l)⟫_ℝ) := by
  rw [discreteEnergyQuadratic_def, discreteToPhaseSpace_def, energyQuadratic_def]
/-- Explicit completed-square formula for `discreteEnergy`. -/
theorem discreteEnergy_eq (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (S : DiscreteState P hs) :
    discreteEnergy P hs S = (1 / 2 : ℝ) * (P.ρ * ‖h10ValL P.l (S.2.1 : BeamH10 P.l)‖ ^ 2 +
      (P.J * P.ρ / P.b) * ‖h10ValL P.l (S.2.2.1 : BeamH10 P.l)‖ ^ 2 +
      (P.μ - P.b ^ 2 / P.ξ) * ‖h10GradL P.l (S.1 : BeamH10 P.l)‖ ^ 2 +
      (P.J * P.μ / P.b) * ‖h10GradL P.l (S.2.1 : BeamH10 P.l)‖ ^ 2 +
      P.δ * ‖h10GradL P.l (S.2.2.2.1 : BeamH10 P.l)‖ ^ 2 +
      ‖(P.b / Real.sqrt P.ξ) • h10GradL P.l (S.1 : BeamH10 P.l) +
          Real.sqrt P.ξ • h10ValL P.l (S.2.2.2.1 : BeamH10 P.l)‖ ^ 2 +
      P.α * ‖h10ValL P.l (S.2.2.2.2 : BeamH10 P.l)‖ ^ 2) := by
  rw [discreteEnergy_def, discreteToPhaseSpace_def, energy_def]
/-- Algebraic equivalence `discreteEnergyQuadratic = discreteEnergy`. -/
theorem discreteEnergyQuadratic_eq_discreteEnergy (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (S : DiscreteState P hs) : discreteEnergyQuadratic P hs S = discreteEnergy P hs S :=
  energyQuadratic_eq_energy P (discreteToPhaseSpace P hs S)
@[simp] theorem discreteEnergy_zero (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) :
    discreteEnergy P hs 0 = 0 := by rw [discreteEnergy_def, discreteToPhaseSpace_zero, energy_zero]
/-- Nonnegativity `0 ≤ discreteEnergy P hs S` for every discrete state `S`. -/
theorem discreteEnergy_nonneg (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (S : DiscreteState P hs) : 0 ≤ discreteEnergy P hs S :=
  energy_nonneg P (discreteToPhaseSpace P hs S)
/-- Strict positive-definiteness `discreteEnergy P hs S = 0 ↔ S = 0`. -/
theorem discreteEnergy_eq_zero_iff (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (S : DiscreteState P hs) : discreteEnergy P hs S = 0 ↔ S = 0 := by
  rw [discreteEnergy_def, energy_eq_zero_iff, ← discreteToPhaseSpace_zero P hs,
    (discreteToPhaseSpace_injective P hs).eq_iff]
/-- Strict positivity `0 < discreteEnergy P hs S ↔ S ≠ 0`. -/
theorem discreteEnergy_pos_iff (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (S : DiscreteState P hs) : 0 < discreteEnergy P hs S ↔ S ≠ 0 :=
  ⟨fun hpos h0 ↦ by subst h0; simp at hpos, fun hne ↦ lt_of_le_of_ne (discreteEnergy_nonneg P hs S)
     (fun h0 ↦ hne ((discreteEnergy_eq_zero_iff P hs S).mp h0.symm))⟩

/-! ### Fully discrete backward-Euler FEM scheme `(NP)` and unique solvability -/

/-- Discrete first-equation compatibility
`ρ ⟪z_h, ū_h⟫ + μ ⟪u_{hx}, ū_{hx}⟫ + b ⟪φ_h, ū_{hx}⟫ = 0` (`∀ ū_h ∈ femSubspace P hs`). -/
@[expose] def IsDiscreteEq1Compatible (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (triple : BeamH10 P.l × BeamH10 P.l × BeamH10 P.l) : Prop :=
  ∀ u_bar ∈ femSubspace P hs, P.ρ * ⟪h10ValL P.l triple.2.1, h10ValL P.l u_bar⟫_ℝ +
    P.μ * ⟪h10GradL P.l triple.1, h10GradL P.l u_bar⟫_ℝ +
    P.b * ⟪h10ValL P.l triple.2.2, h10GradL P.l u_bar⟫_ℝ = 0
theorem isDiscreteEq1Compatible_iff (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (triple : BeamH10 P.l × BeamH10 P.l × BeamH10 P.l) :
    IsDiscreteEq1Compatible P hs triple ↔ ∀ u_bar ∈ femSubspace P hs,
      P.ρ * ⟪h10ValL P.l triple.2.1, h10ValL P.l u_bar⟫_ℝ +
        P.μ * ⟪h10GradL P.l triple.1, h10GradL P.l u_bar⟫_ℝ +
        P.b * ⟪h10ValL P.l triple.2.2, h10GradL P.l u_bar⟫_ℝ = 0 := Iff.rfl
/-- Discrete first-equation compatibility specialized to a full 5-tuple `S : DiscreteState P hs`. -/
@[expose] def IsDiscreteStateCompatible (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (S : DiscreteState P hs) : Prop :=
  IsDiscreteEq1Compatible P hs ((S.1 : BeamH10 P.l), (S.2.2.1 : BeamH10 P.l),
    (S.2.2.2.1 : BeamH10 P.l))
theorem isDiscreteStateCompatible_iff (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (S : DiscreteState P hs) : IsDiscreteStateCompatible P hs S ↔
      IsDiscreteEq1Compatible P hs ((S.1 : BeamH10 P.l), (S.2.2.1 : BeamH10 P.l),
        (S.2.2.2.1 : BeamH10 P.l)) := Iff.rfl
/-- Zero state satisfies `IsDiscreteStateCompatible`. -/
theorem isDiscreteStateCompatible_zero (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) :
    IsDiscreteStateCompatible P hs 0 := fun _ _ ↦ by
  simp only [Prod.fst_zero, Prod.snd_zero, ZeroMemClass.coe_zero, map_zero, inner_zero_left,
    mul_zero, add_zero]

/-- Single backward-Euler variational step of the fully discrete scheme `(NP)` linking `prev` and
`curr` in `(femSubspace P hs)^5`. -/
structure IsDiscreteStepNP (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (prev curr : DiscreteState P hs) : Prop where
  /-- Velocity kinematic relation `û_h^n = (u_h^n - u_h^{n-1}) / Δt`. -/
  kinematic_u : curr.2.1 = backwardDiff Δt curr.1 prev.1
  /-- Acceleration kinematic relation `z_h^n = (û_h^n - û_h^{n-1}) / Δt`. -/
  kinematic_uHat : curr.2.2.1 = backwardDiff Δt curr.2.1 prev.2.1
  /-- First discrete variational equation of `(NP)`. -/
  eq1 : ∀ u_bar ∈ femSubspace P hs,
    P.ρ * ⟪h10ValL P.l (backwardDiff Δt (curr.2.1 : BeamH10 P.l) (prev.2.1 : BeamH10 P.l)),
        h10ValL P.l u_bar⟫_ℝ + P.μ * ⟪h10GradL P.l (curr.1 : BeamH10 P.l), h10GradL P.l u_bar⟫_ℝ +
      P.b * ⟪h10ValL P.l (curr.2.2.2.1 : BeamH10 P.l), h10GradL P.l u_bar⟫_ℝ = 0
  /-- Second discrete variational equation of `(NP)`. -/
  eq2 : ∀ φ_bar ∈ femSubspace P hs,
    P.J * ⟪h10ValL P.l (backwardDiff Δt (curr.2.1 : BeamH10 P.l) (prev.2.1 : BeamH10 P.l)),
        h10GradL P.l φ_bar⟫_ℝ +
      P.δ * ⟪h10GradL P.l (curr.2.2.2.1 : BeamH10 P.l), h10GradL P.l φ_bar⟫_ℝ +
      P.b * ⟪h10GradL P.l (curr.1 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ +
      P.ξ * ⟪h10ValL P.l (curr.2.2.2.1 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ +
      P.d * ⟪h10GradL P.l (curr.2.2.2.2 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ = 0
  /-- Third discrete variational equation of `(NP)`. -/
  eq3 : ∀ w_bar ∈ femSubspace P hs,
    P.α * ⟪h10ValL P.l (backwardDiff Δt (curr.2.2.2.2 : BeamH10 P.l) (prev.2.2.2.2 : BeamH10 P.l)),
        h10ValL P.l w_bar⟫_ℝ +
      P.κ * ⟪h10GradL P.l (curr.2.2.2.2 : BeamH10 P.l), h10GradL P.l w_bar⟫_ℝ +
      P.d * ⟪h10GradL P.l (backwardDiff Δt (curr.2.2.2.1 : BeamH10 P.l)
        (prev.2.2.2.1 : BeamH10 P.l)), h10ValL P.l w_bar⟫_ℝ +
      P.k * ⟪h10ValL P.l (curr.2.2.2.2 : BeamH10 P.l), h10ValL P.l w_bar⟫_ℝ = 0
/-- Every computed state `curr` of `(NP)` automatically satisfies `IsDiscreteStateCompatible`. -/
theorem IsDiscreteStepNP.isDiscreteStateCompatible {P : PorousCoefficients} {s : ℕ} {hs : 2 ≤ s}
    {Δt : ℝ} {prev curr : DiscreteState P hs} (h : IsDiscreteStepNP P hs Δt prev curr) :
    IsDiscreteStateCompatible P hs curr := fun u_bar hu_bar ↦ by
  dsimp only; rw [h.kinematic_uHat, coe_backwardDiff_submodule]; exact h.eq1 u_bar hu_bar
/-- Zero equilibrium satisfies `IsDiscreteStepNP P hs Δt 0 0` for every `Δt : ℝ`. -/
theorem isDiscreteStepNP_zero (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ) :
    IsDiscreteStepNP P hs Δt 0 0 := by
  refine ⟨by simp, by simp, ?_, ?_, ?_⟩ <;> intro _ _ <;>
    simp only [Prod.fst_zero, Prod.snd_zero, ZeroMemClass.coe_zero, backwardDiff_self, map_zero,
      inner_zero_left, mul_zero, add_zero]

private abbrev StepTriple (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) : Type :=
  ↥(femSubspace P hs) × ↥(femSubspace P hs) × ↥(femSubspace P hs)
private def stepHomogBilin (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ) :
    StepTriple P hs →ₗ[ℝ] Module.Dual ℝ (StepTriple P hs) :=
  LinearMap.mk₂ ℝ (fun x y ↦
      ((P.ρ / Δt ^ 2) * ⟪h10ValL P.l (x.1 : BeamH10 P.l), h10ValL P.l (y.1 : BeamH10 P.l)⟫_ℝ +
        P.μ * ⟪h10GradL P.l (x.1 : BeamH10 P.l), h10GradL P.l (y.1 : BeamH10 P.l)⟫_ℝ +
        P.b * ⟪h10ValL P.l (x.2.1 : BeamH10 P.l), h10GradL P.l (y.1 : BeamH10 P.l)⟫_ℝ) +
      ((P.J / Δt ^ 2) * ⟪h10ValL P.l (x.1 : BeamH10 P.l), h10GradL P.l (y.2.1 : BeamH10 P.l)⟫_ℝ +
        P.δ * ⟪h10GradL P.l (x.2.1 : BeamH10 P.l), h10GradL P.l (y.2.1 : BeamH10 P.l)⟫_ℝ +
        P.b * ⟪h10GradL P.l (x.1 : BeamH10 P.l), h10ValL P.l (y.2.1 : BeamH10 P.l)⟫_ℝ +
        P.ξ * ⟪h10ValL P.l (x.2.1 : BeamH10 P.l), h10ValL P.l (y.2.1 : BeamH10 P.l)⟫_ℝ +
        P.d * ⟪h10GradL P.l (x.2.2 : BeamH10 P.l), h10ValL P.l (y.2.1 : BeamH10 P.l)⟫_ℝ) +
      ((P.α / Δt) * ⟪h10ValL P.l (x.2.2 : BeamH10 P.l), h10ValL P.l (y.2.2 : BeamH10 P.l)⟫_ℝ +
        P.κ * ⟪h10GradL P.l (x.2.2 : BeamH10 P.l), h10GradL P.l (y.2.2 : BeamH10 P.l)⟫_ℝ +
        (P.d / Δt) * ⟪h10GradL P.l (x.2.1 : BeamH10 P.l), h10ValL P.l (y.2.2 : BeamH10 P.l)⟫_ℝ +
        P.k * ⟪h10ValL P.l (x.2.2 : BeamH10 P.l), h10ValL P.l (y.2.2 : BeamH10 P.l)⟫_ℝ))
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add,
      inner_add_left]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, map_smul,
      inner_smul_left, conj_trivial]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add,
      inner_add_right]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, map_smul,
      inner_smul_right]; ring)
private def stepRhsFunctional (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (prev : DiscreteState P hs) : Module.Dual ℝ (StepTriple P hs) where
  toFun y :=
    let r_z : BeamH10 P.l := (Δt ^ 2)⁻¹ • (prev.1 : BeamH10 P.l) + Δt⁻¹ • (prev.2.1 : BeamH10 P.l)
    P.ρ * ⟪h10ValL P.l r_z, h10ValL P.l (y.1 : BeamH10 P.l)⟫_ℝ +
      P.J * ⟪h10ValL P.l r_z, h10GradL P.l (y.2.1 : BeamH10 P.l)⟫_ℝ +
      (P.α / Δt) * ⟪h10ValL P.l (prev.2.2.2.2 : BeamH10 P.l), h10ValL P.l (y.2.2 : BeamH10 P.l)⟫_ℝ +
      (P.d / Δt) * ⟪h10GradL P.l (prev.2.2.2.1 : BeamH10 P.l), h10ValL P.l (y.2.2 : BeamH10 P.l)⟫_ℝ
  map_add' _ _ := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add, inner_add_right]; ring
  map_smul' _ _ := by
    simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, map_smul, inner_smul_right,
      RingHom.id_apply, smul_eq_mul]; ring
private lemma inner_grad_val_add_eq_zero {l : ℝ} (hl : 0 < l) (a b : BeamH10 l) :
    ⟪h10GradL l b, h10ValL l a⟫_ℝ + ⟪h10GradL l a, h10ValL l b⟫_ℝ = 0 := by
  rw [real_inner_comm (h10ValL l a) (h10GradL l b), inner_h10Val_h10Grad_eq_neg hl a b,
    neg_add_cancel]
private lemma discreteEnergy_uφw_eq (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u φ w : ↥(femSubspace P hs)) :
    discreteEnergy P hs (u, 0, 0, φ, w) = (1 / 2 : ℝ) * (
      P.ρ * 0 + P.μ * ‖h10GradL P.l (u : BeamH10 P.l)‖ ^ 2 +
      P.δ * ‖h10GradL P.l (φ : BeamH10 P.l)‖ ^ 2 + P.ξ * ‖h10ValL P.l (φ : BeamH10 P.l)‖ ^ 2 +
      (P.J * P.ρ / P.b) * 0 + (P.J * P.μ / P.b) * 0 +
      P.α * ‖h10ValL P.l (w : BeamH10 P.l)‖ ^ 2 +
      2 * P.b * ⟪h10GradL P.l (u : BeamH10 P.l), h10ValL P.l (φ : BeamH10 P.l)⟫_ℝ) := by
  have h := (discreteEnergyQuadratic_eq_discreteEnergy P hs (u, 0, 0, φ, w)).symm.trans
    (discreteEnergyQuadratic_eq P hs (u, 0, 0, φ, w))
  simpa only [ZeroMemClass.coe_zero, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] using h
private lemma stepHomog_algebra {ρ J b μ δ ξ d α κ k Δt E0 vu gu gφ vφ vw gw : ℝ}
    {ip1 ip2 ip3 ip4 ip5 : ℝ} (hρ : 0 < ρ) (hJ : 0 < J) (hb : 0 < b) (hμ : 0 < μ)
    (hκ : 0 < κ) (hk : 0 < k) (hΔt : 0 < Δt) (hE_nn : 0 ≤ E0)
    (hvu : 0 ≤ vu) (hgu : 0 ≤ gu) (hgw : 0 ≤ gw) (hvw : 0 ≤ vw)
    (hE0 : E0 = (1 / 2 : ℝ) * (ρ * 0 + μ * gu + δ * gφ + ξ * vφ + (J * ρ / b) * 0 +
      (J * μ / b) * 0 + α * vw + 2 * b * ip2))
    (h1 : (ρ / Δt ^ 2) * vu + μ * gu + b * ip1 = 0)
    (h2 : (J / Δt ^ 2) * ip3 + δ * gφ + b * ip2 + ξ * vφ + d * ip4 = 0)
    (h3 : (α / Δt) * vw + κ * gw + (d / Δt) * ip5 + k * vw = 0)
    (hibp_uφ : ip3 + ip1 = 0) (hcomm : ip2 = ip1) (hibp_φw : ip4 + ip5 = 0) : E0 = 0 := by
  have hcr : b * ip3 = (ρ / Δt ^ 2) * vu + μ * gu := by linear_combination -h1 + b * hibp_uφ
  have hcr' : ip3 = (ρ / (b * Δt ^ 2)) * vu + (μ / b) * gu := by
    apply mul_left_cancel₀ hb.ne'; rw [hcr]; field_simp [hb.ne']
  have h3s : α * vw + Δt * κ * gw + d * ip5 + Δt * k * vw = 0 := by
    have hm := congrArg (fun t ↦ Δt * t) h3; rw [mul_zero] at hm; rw [← hm]; field_simp [hΔt.ne']
  have hsum : 2 * E0 + ((ρ / Δt ^ 2 + (J / Δt ^ 2) * (ρ / (b * Δt ^ 2))) * vu +
      ((J / Δt ^ 2) * (μ / b)) * gu + Δt * κ * gw + Δt * k * vw) = 0 := by
    subst hE0 hcr' hcomm; linear_combination h1 + h2 + h3s - d * hibp_φw
  have hex : 0 ≤ (ρ / Δt ^ 2 + (J / Δt ^ 2) * (ρ / (b * Δt ^ 2))) * vu +
      ((J / Δt ^ 2) * (μ / b)) * gu + Δt * κ * gw + Δt * k * vw := by positivity
  linarith
private lemma stepHomogBilin_injective (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) {Δt : ℝ}
    (hΔt : 0 < Δt) : Function.Injective (stepHomogBilin P hs Δt) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨u, φ, w⟩ hker
  rw [LinearMap.mem_ker] at hker
  have h1 := LinearMap.congr_fun hker (u, 0, 0)
  have h2 := LinearMap.congr_fun hker (0, φ, 0)
  have h3 := LinearMap.congr_fun hker (0, 0, w)
  simp only [stepHomogBilin, LinearMap.mk₂_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero,
    map_zero, inner_zero_right, mul_zero, add_zero, real_inner_self_eq_norm_sq] at h1
  simp only [stepHomogBilin, LinearMap.mk₂_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero,
    map_zero, inner_zero_right, mul_zero, add_zero, zero_add, real_inner_self_eq_norm_sq] at h2 h3
  have hibp_uφ : ⟪h10ValL P.l (u : BeamH10 P.l), h10GradL P.l (φ : BeamH10 P.l)⟫_ℝ +
      ⟪h10ValL P.l (φ : BeamH10 P.l), h10GradL P.l (u : BeamH10 P.l)⟫_ℝ = 0 := by
    rw [inner_h10Val_h10Grad_eq_neg P.l_pos (u : BeamH10 P.l) (φ : BeamH10 P.l),
      real_inner_comm (h10ValL P.l (φ : BeamH10 P.l)), neg_add_cancel]
  have hE0 := stepHomog_algebra P.ρ_pos P.J_pos P.b_pos P.μ_pos P.κ_pos P.k_pos hΔt
    (discreteEnergy_nonneg P hs (u, 0, 0, φ, w)) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
    (sq_nonneg _) (discreteEnergy_uφw_eq P hs u φ w) h1 h2 h3 hibp_uφ (real_inner_comm _ _)
    (inner_grad_val_add_eq_zero P.l_pos (φ : BeamH10 P.l) (w : BeamH10 P.l))
  have hS0 : (u, (0 : ↥(femSubspace P hs)), (0 : ↥(femSubspace P hs)), φ, w) = 0 :=
    (discreteEnergy_eq_zero_iff P hs _).mp hE0
  exact congrArg (fun x : DiscreteState P hs ↦ (x.1, x.2.2.2.1, x.2.2.2.2)) hS0
private lemma stepTriple_iff_stepHomogBilin_eq (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (Δt : ℝ) (prev : DiscreteState P hs) (u φ w : ↥(femSubspace P hs)) :
    IsDiscreteStepNP P hs Δt prev
        (u, backwardDiff Δt u prev.1, backwardDiff Δt (backwardDiff Δt u prev.1) prev.2.1, φ, w) ↔
      stepHomogBilin P hs Δt (u, φ, w) = stepRhsFunctional P hs Δt prev := by
  set r_z : BeamH10 P.l := (Δt ^ 2)⁻¹ • (prev.1 : BeamH10 P.l) + Δt⁻¹ • (prev.2.1 : BeamH10 P.l)
  have hz_decomp : backwardDiff Δt (backwardDiff Δt (u : BeamH10 P.l) (prev.1 : BeamH10 P.l))
      (prev.2.1 : BeamH10 P.l) = (Δt ^ 2)⁻¹ • (u : BeamH10 P.l) - r_z := by
    simp only [backwardDiff_def, r_z, smul_sub, smul_smul, ← mul_inv, sq]; abel
  have hφ_decomp : backwardDiff Δt (φ : BeamH10 P.l) (prev.2.2.2.1 : BeamH10 P.l) =
      Δt⁻¹ • (φ : BeamH10 P.l) - Δt⁻¹ • (prev.2.2.2.1 : BeamH10 P.l) := smul_sub _ _ _
  have hw_decomp : backwardDiff Δt (w : BeamH10 P.l) (prev.2.2.2.2 : BeamH10 P.l) =
      Δt⁻¹ • (w : BeamH10 P.l) - Δt⁻¹ • (prev.2.2.2.2 : BeamH10 P.l) := smul_sub _ _ _
  constructor
  · intro hstep; refine LinearMap.ext fun ⟨u_bar, φ_bar, w_bar⟩ ↦ ?_
    have e1 := hstep.eq1 _ u_bar.2; have e2 := hstep.eq2 _ φ_bar.2; have e3 := hstep.eq3 _ w_bar.2
    simp only [coe_backwardDiff_submodule, hz_decomp, hφ_decomp, hw_decomp, map_sub, map_smul,
      inner_sub_left, inner_smul_left, conj_trivial] at e1 e2 e3
    simp only [stepHomogBilin, LinearMap.mk₂_apply, stepRhsFunctional, LinearMap.coe_mk,
      AddHom.coe_mk, div_eq_mul_inv]; linarith
  · intro heq
    refine ⟨rfl, rfl, fun u_bar hu_bar ↦ ?_, fun φ_bar hφ_bar ↦ ?_, fun w_bar hw_bar ↦ ?_⟩
    · have h := LinearMap.congr_fun heq (⟨u_bar, hu_bar⟩, 0, 0)
      simp only [stepHomogBilin, LinearMap.mk₂_apply, stepRhsFunctional, LinearMap.coe_mk,
        AddHom.coe_mk, ZeroMemClass.coe_zero, map_zero, inner_zero_right, mul_zero, add_zero,
        div_eq_mul_inv] at h
      simp only [coe_backwardDiff_submodule, hz_decomp, map_sub, map_smul, inner_sub_left,
        inner_smul_left, conj_trivial]; linarith
    · have h := LinearMap.congr_fun heq (0, ⟨φ_bar, hφ_bar⟩, 0)
      simp only [stepHomogBilin, LinearMap.mk₂_apply, stepRhsFunctional, LinearMap.coe_mk,
        AddHom.coe_mk, ZeroMemClass.coe_zero, map_zero, inner_zero_right, mul_zero, add_zero,
        zero_add, div_eq_mul_inv] at h
      simp only [coe_backwardDiff_submodule, hz_decomp, map_sub, map_smul, inner_sub_left,
        inner_smul_left, conj_trivial]; linarith
    · have h := LinearMap.congr_fun heq (0, 0, ⟨w_bar, hw_bar⟩)
      simp only [stepHomogBilin, LinearMap.mk₂_apply, stepRhsFunctional, LinearMap.coe_mk,
        AddHom.coe_mk, ZeroMemClass.coe_zero, map_zero, inner_zero_right, mul_zero, add_zero,
        zero_add, div_eq_mul_inv] at h
      simp only [hφ_decomp, hw_decomp, map_sub, map_smul, inner_sub_left, inner_smul_left,
        conj_trivial]; linarith

/-- **Unconditional unique solvability of each backward-Euler step of `(NP)`**: for every `Δt > 0`
and every `prev ∈ (femSubspace P hs)^5`, there exists a unique `curr ∈ (femSubspace P hs)^5`
satisfying `IsDiscreteStepNP P hs Δt prev curr`. -/
theorem exists_unique_discreteStepNP (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) {Δt : ℝ}
    (hΔt : 0 < Δt) (prev : DiscreteState P hs) :
    ∃! curr : DiscreteState P hs, IsDiscreteStepNP P hs Δt prev curr := by
  have hinj := stepHomogBilin_injective P hs hΔt
  obtain ⟨⟨u, φ, w⟩, hsol⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hinj (stepRhsFunctional P hs Δt prev)
  let v := backwardDiff Δt u prev.1; let z := backwardDiff Δt v prev.2.1
  refine ⟨(u, v, z, φ, w), (stepTriple_iff_stepHomogBilin_eq P hs Δt prev u φ w).mpr hsol, ?_⟩
  rintro ⟨u', v', z', φ', w'⟩ hstep'
  have hv' : v' = backwardDiff Δt u' prev.1 := hstep'.kinematic_u
  have hz' : z' = backwardDiff Δt v' prev.2.1 := hstep'.kinematic_uHat; subst hv'; subst hz'
  have htri := hinj (((stepTriple_iff_stepHomogBilin_eq P hs Δt prev u' φ' w').mp hstep').trans
    hsol.symm)
  simp only [Prod.mk.injEq] at htri; rcases htri with ⟨rfl, rfl, rfl⟩; rfl
/-- Canonical single-step backward-Euler evolution operator `prev ↦ curr` of scheme `(NP)`. -/
def nextDiscreteStepNP (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) {Δt : ℝ} (hΔt : 0 < Δt)
    (prev : DiscreteState P hs) : DiscreteState P hs :=
  (exists_unique_discreteStepNP P hs hΔt prev).choose
/-- `nextDiscreteStepNP P hs hΔt prev` satisfies `IsDiscreteStepNP P hs Δt prev`. -/
theorem nextDiscreteStepNP_spec (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) {Δt : ℝ}
    (hΔt : 0 < Δt) (prev : DiscreteState P hs) :
    IsDiscreteStepNP P hs Δt prev (nextDiscreteStepNP P hs hΔt prev) :=
  (exists_unique_discreteStepNP P hs hΔt prev).choose_spec.1
/-- Uniqueness characterization `curr = nextDiscreteStepNP P hs hΔt prev`. -/
theorem eq_nextDiscreteStepNP (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) {Δt : ℝ}
    (hΔt : 0 < Δt) {prev curr : DiscreteState P hs}
    (hstep : IsDiscreteStepNP P hs Δt prev curr) : curr = nextDiscreteStepNP P hs hΔt prev :=
  (exists_unique_discreteStepNP P hs hΔt prev).choose_spec.2 curr hstep
/-- Multi-step trajectory predicate for `(NP)` on `n = 0, ..., N`. -/
@[expose] def DiscreteTrajectoryNP (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ) (N : ℕ)
    (init : DiscreteState P hs) (seq : ℕ → DiscreteState P hs) : Prop :=
  seq 0 = init ∧ ∀ n < N, IsDiscreteStepNP P hs Δt (seq n) (seq (n + 1))
theorem discreteTrajectoryNP_iff (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ) (N : ℕ)
    (init : DiscreteState P hs) (seq : ℕ → DiscreteState P hs) :
    DiscreteTrajectoryNP P hs Δt N init seq ↔
      seq 0 = init ∧ ∀ n < N, IsDiscreteStepNP P hs Δt (seq n) (seq (n + 1)) := Iff.rfl
/-- Canonical iterated trajectory sequence `(nextDiscreteStepNP P hs hΔt)^[n] init`. -/
@[expose] def discreteTrajectorySeq (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) {Δt : ℝ}
    (hΔt : 0 < Δt) (init : DiscreteState P hs) (n : ℕ) : DiscreteState P hs :=
  (nextDiscreteStepNP P hs hΔt)^[n] init
@[simp] theorem discreteTrajectorySeq_zero (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) {Δt : ℝ}
    (hΔt : 0 < Δt) (init : DiscreteState P hs) :
    discreteTrajectorySeq P hs hΔt init 0 = init := rfl
/-- Step recursion for `discreteTrajectorySeq`. -/
theorem discreteTrajectorySeq_succ (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) {Δt : ℝ}
    (hΔt : 0 < Δt) (init : DiscreteState P hs) (n : ℕ) :
    discreteTrajectorySeq P hs hΔt init (n + 1) =
      nextDiscreteStepNP P hs hΔt (discreteTrajectorySeq P hs hΔt init n) :=
  Function.iterate_succ_apply' (nextDiscreteStepNP P hs hΔt) n init
/-- `discreteTrajectorySeq` solves `DiscreteTrajectoryNP` on `[0, N]` for every `N : ℕ`. -/
theorem discreteTrajectoryNP_discreteTrajectorySeq (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    {Δt : ℝ} (hΔt : 0 < Δt) (N : ℕ) (init : DiscreteState P hs) :
    DiscreteTrajectoryNP P hs Δt N init (discreteTrajectorySeq P hs hΔt init) :=
  ⟨rfl, fun n _ ↦ by rw [discreteTrajectorySeq_succ]; exact nextDiscreteStepNP_spec P hs hΔt _⟩
/-- Unconditional existence and uniqueness (for `0 ≤ n ≤ N`) of discrete trajectories of `(NP)`. -/
theorem exists_discreteTrajectoryNP (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) {Δt : ℝ}
    (hΔt : 0 < Δt) (N : ℕ) (init : DiscreteState P hs) :
    ∃ seq : ℕ → DiscreteState P hs, DiscreteTrajectoryNP P hs Δt N init seq ∧
      ∀ seq', DiscreteTrajectoryNP P hs Δt N init seq' → ∀ n ≤ N, seq' n = seq n := by
  refine ⟨discreteTrajectorySeq P hs hΔt init,
    discreteTrajectoryNP_discreteTrajectorySeq P hs hΔt N init, fun seq' hseq' n hn ↦ ?_⟩
  induction n with
  | zero => exact hseq'.1
  | succ m ih => rw [discreteTrajectorySeq_succ, ← ih (by omega)]
                 exact eq_nextDiscreteStepNP P hs hΔt (hseq'.2 m (by omega))

/-! ### Exact discrete dissipation law, repaired decay theorems, and counterexamples -/

private lemma inner_backwardDiff_curr_of_eq {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Δt : ℝ} (hΔt : Δt ≠ 0) (curr prev d : H)
    (hd : d = backwardDiff Δt curr prev) :
    ⟪d, curr⟫_ℝ = (1 / 2 : ℝ) * ((‖curr‖ ^ 2 - ‖prev‖ ^ 2) / Δt) + (Δt / 2) * ‖d‖ ^ 2 := by
  subst hd; rw [inner_backwardDiff_curr hΔt curr prev]; ring
private lemma map_coe_backwardDiff {P : PorousCoefficients} {s : ℕ} {hs : 2 ≤ s}
    (L : BeamH10 P.l →L[ℝ] BeamL2 P.l) (Δt : ℝ) {x x₁ x₀ : ↥(femSubspace P hs)}
    (hx : x = backwardDiff Δt x₁ x₀) :
    L (x : BeamH10 P.l) = backwardDiff Δt (L (x₁ : BeamH10 P.l)) (L (x₀ : BeamH10 P.l)) := by
  rw [hx, coe_backwardDiff_submodule, map_backwardDiff]
private lemma stepNP_jTerm_eq (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    {u₀ v₀ z₀ φ₀ w₀ u₁ v₁ z₁ φ₁ w₁ : ↥(femSubspace P hs)}
    (hstep : IsDiscreteStepNP P hs Δt (u₀, v₀, z₀, φ₀, w₀) (u₁, v₁, z₁, φ₁, w₁))
    (hcompat : IsDiscreteStateCompatible P hs (u₀, v₀, z₀, φ₀, w₀)) :
    let φHat₁ : ↥(femSubspace P hs) := backwardDiff Δt φ₁ φ₀
    let zHat₁ : ↥(femSubspace P hs) := backwardDiff Δt z₁ z₀
    P.J * ⟪h10ValL P.l (backwardDiff Δt (v₁ : BeamH10 P.l) (v₀ : BeamH10 P.l)),
        h10GradL P.l (φHat₁ : BeamH10 P.l)⟫_ℝ =
      (P.J * P.ρ / P.b) * ⟪h10ValL P.l (zHat₁ : BeamH10 P.l), h10ValL P.l (z₁ : BeamH10 P.l)⟫_ℝ +
        (P.J * P.μ / P.b) *
          ⟪h10GradL P.l (v₁ : BeamH10 P.l), h10GradL P.l (z₁ : BeamH10 P.l)⟫_ℝ := by
  intro φHat₁ zHat₁
  have hbd_v : backwardDiff Δt (v₁ : BeamH10 P.l) (v₀ : BeamH10 P.l) = (z₁ : BeamH10 P.l) :=
    (coe_backwardDiff_submodule (femSubspace P hs) Δt v₁ v₀).symm.trans
      (congrArg Subtype.val hstep.kinematic_uHat.symm)
  have e1_curr_z := hstep.eq1 (z₁ : BeamH10 P.l) z₁.2
  have e1_prev_z := hcompat (z₁ : BeamH10 P.l) z₁.2; dsimp only at e1_curr_z e1_prev_z
  rw [hbd_v] at e1_curr_z ⊢; have hb_ne := P.b_pos.ne'
  have e1_diff_z : P.ρ * ⟪h10ValL P.l (zHat₁ : BeamH10 P.l), h10ValL P.l (z₁ : BeamH10 P.l)⟫_ℝ +
      P.μ * ⟪h10GradL P.l (v₁ : BeamH10 P.l), h10GradL P.l (z₁ : BeamH10 P.l)⟫_ℝ +
      P.b * ⟪h10ValL P.l (φHat₁ : BeamH10 P.l), h10GradL P.l (z₁ : BeamH10 P.l)⟫_ℝ = 0 := by
    rw [map_coe_backwardDiff (h10ValL P.l) Δt (rfl : zHat₁ = _),
      map_coe_backwardDiff (h10GradL P.l) Δt hstep.kinematic_u,
      map_coe_backwardDiff (h10ValL P.l) Δt (rfl : φHat₁ = _), backwardDiff_def, backwardDiff_def,
      backwardDiff_def]
    simp only [inner_smul_left, inner_sub_left, conj_trivial]
    linear_combination Δt⁻¹ * (e1_curr_z - e1_prev_z)
  have hibp : ⟪h10ValL P.l (φHat₁ : BeamH10 P.l), h10GradL P.l (z₁ : BeamH10 P.l)⟫_ℝ =
      -⟪h10ValL P.l (z₁ : BeamH10 P.l), h10GradL P.l (φHat₁ : BeamH10 P.l)⟫_ℝ := by
    rw [inner_h10Val_h10Grad_eq_neg P.l_pos (φHat₁ : BeamH10 P.l) (z₁ : BeamH10 P.l),
      real_inner_comm (h10ValL P.l (z₁ : BeamH10 P.l))]
  apply mul_left_cancel₀ hb_ne
  rw [show P.b * ((P.J * P.ρ / P.b) *
          ⟪h10ValL P.l (zHat₁ : BeamH10 P.l), h10ValL P.l (z₁ : BeamH10 P.l)⟫_ℝ +
        (P.J * P.μ / P.b) * ⟪h10GradL P.l (v₁ : BeamH10 P.l), h10GradL P.l (z₁ : BeamH10 P.l)⟫_ℝ) =
      P.J * (P.ρ * ⟪h10ValL P.l (zHat₁ : BeamH10 P.l), h10ValL P.l (z₁ : BeamH10 P.l)⟫_ℝ +
        P.μ * ⟪h10GradL P.l (v₁ : BeamH10 P.l), h10GradL P.l (z₁ : BeamH10 P.l)⟫_ℝ) by
      field_simp [hb_ne] ]
  linear_combination -P.J * (e1_diff_z - P.b * hibp)
private lemma discreteEnergy_eq_quadratic_tuple (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u v z φ w : ↥(femSubspace P hs)) :
    discreteEnergy P hs (u, v, z, φ, w) = (1 / 2 : ℝ) * (
      P.ρ * ‖h10ValL P.l (v : BeamH10 P.l)‖ ^ 2 + P.μ * ‖h10GradL P.l (u : BeamH10 P.l)‖ ^ 2 +
      P.δ * ‖h10GradL P.l (φ : BeamH10 P.l)‖ ^ 2 + P.ξ * ‖h10ValL P.l (φ : BeamH10 P.l)‖ ^ 2 +
      (P.J * P.ρ / P.b) * ‖h10ValL P.l (z : BeamH10 P.l)‖ ^ 2 +
      (P.J * P.μ / P.b) * ‖h10GradL P.l (v : BeamH10 P.l)‖ ^ 2 +
      P.α * ‖h10ValL P.l (w : BeamH10 P.l)‖ ^ 2 +
      2 * P.b * ⟪h10GradL P.l (u : BeamH10 P.l), h10ValL P.l (φ : BeamH10 P.l)⟫_ℝ) :=
  (discreteEnergyQuadratic_eq_discreteEnergy P hs (u, v, z, φ, w)).symm.trans
    (discreteEnergyQuadratic_eq P hs (u, v, z, φ, w))
private lemma dissipation_ring {ρ J b μ δ ξ d α κ k Δt E₁ E₀ Ediff : ℝ}
    {nv₁ nv₀ ngu₁ ngu₀ ngφ₁ ngφ₀ nvφ₁ nvφ₀ nz₁ nz₀ ngv₁ ngv₀ nvw₁ nvw₀ : ℝ}
    {ngφHat nvφHat nzHat ngz₁ nvwHat ngw₁ ip_u₁φ₁ ip_u₀φ₀ ip_vφHat : ℝ}
    {a_ρv a_μu a_Jv a_zz a_vz a_δφ a_ξφ a_αw a_κw a_dφw a_kw : ℝ}
    {ip_φ₁v₁ ip_u₁φHat ip_w₁φHat ip_φHatw₁ : ℝ}
    (hE₁ : E₁ = (1 / 2 : ℝ) * (ρ * nv₁ + μ * ngu₁ + δ * ngφ₁ + ξ * nvφ₁ + (J * ρ / b) * nz₁ +
      (J * μ / b) * ngv₁ + α * nvw₁ + 2 * b * ip_u₁φ₁))
    (hE₀ : E₀ = (1 / 2 : ℝ) * (ρ * nv₀ + μ * ngu₀ + δ * ngφ₀ + ξ * nvφ₀ + (J * ρ / b) * nz₀ +
      (J * μ / b) * ngv₀ + α * nvw₀ + 2 * b * ip_u₀φ₀))
    (hEd : Ediff = (1 / 2 : ℝ) * (ρ * nz₁ + μ * ngv₁ + δ * ngφHat + ξ * nvφHat +
      (J * ρ / b) * nzHat + (J * μ / b) * ngz₁ + α * nvwHat + 2 * b * ip_vφHat))
    (e1 : ρ * a_ρv + μ * a_μu + b * ip_φ₁v₁ = 0)
    (h_ρv : a_ρv = (1 / 2 : ℝ) * ((nv₁ - nv₀) / Δt) + (Δt / 2) * nz₁)
    (h_μu : a_μu = (1 / 2 : ℝ) * ((ngu₁ - ngu₀) / Δt) + (Δt / 2) * ngv₁)
    (e2 : J * a_Jv + δ * a_δφ + b * ip_u₁φHat + ξ * a_ξφ + d * ip_w₁φHat = 0)
    (hJ : J * a_Jv = (J * ρ / b) * a_zz + (J * μ / b) * a_vz)
    (h_zz : a_zz = (1 / 2 : ℝ) * ((nz₁ - nz₀) / Δt) + (Δt / 2) * nzHat)
    (h_vz : a_vz = (1 / 2 : ℝ) * ((ngv₁ - ngv₀) / Δt) + (Δt / 2) * ngz₁)
    (h_δφ : a_δφ = (1 / 2 : ℝ) * ((ngφ₁ - ngφ₀) / Δt) + (Δt / 2) * ngφHat)
    (h_ξφ : a_ξφ = (1 / 2 : ℝ) * ((nvφ₁ - nvφ₀) / Δt) + (Δt / 2) * nvφHat)
    (e3 : α * a_αw + κ * a_κw + d * a_dφw + k * a_kw = 0) (h_dc : ip_w₁φHat + ip_φHatw₁ = 0)
    (h_αw : a_αw = (1 / 2 : ℝ) * ((nvw₁ - nvw₀) / Δt) + (Δt / 2) * nvwHat)
    (h_κw : a_κw = ngw₁) (h_dφw : a_dφw = ip_φHatw₁) (h_kw : a_kw = nvw₁)
    (h_bc : ip_φ₁v₁ + ip_u₁φHat = (ip_u₁φ₁ - ip_u₀φ₀) / Δt + Δt * ip_vφHat) :
    (E₁ - E₀) / Δt = -Δt * Ediff - κ * ngw₁ - k * nvw₁ := by
  subst hE₁ hE₀ hEd h_ρv h_μu h_zz h_vz h_δφ h_ξφ h_αw h_κw h_dφw h_kw
  linear_combination e1 + e2 - hJ + e3 - d * h_dc - b * h_bc
private lemma discreteEnergy_sub_div_eq_aux (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) {Δt : ℝ}
    (hΔt : Δt ≠ 0) (u₀ v₀ z₀ φ₀ w₀ u₁ v₁ z₁ φ₁ w₁ φHat₁ wHat₁ zHat₁ : ↥(femSubspace P hs))
    (hφHat : φHat₁ = backwardDiff Δt φ₁ φ₀) (hwHat : wHat₁ = backwardDiff Δt w₁ w₀)
    (hzHat : zHat₁ = backwardDiff Δt z₁ z₀)
    (hstep : IsDiscreteStepNP P hs Δt (u₀, v₀, z₀, φ₀, w₀) (u₁, v₁, z₁, φ₁, w₁))
    (hJ_term : P.J * ⟪h10ValL P.l (backwardDiff Δt (v₁ : BeamH10 P.l) (v₀ : BeamH10 P.l)),
        h10GradL P.l (φHat₁ : BeamH10 P.l)⟫_ℝ =
      (P.J * P.ρ / P.b) * ⟪h10ValL P.l (zHat₁ : BeamH10 P.l), h10ValL P.l (z₁ : BeamH10 P.l)⟫_ℝ +
        (P.J * P.μ / P.b) * ⟪h10GradL P.l (v₁ : BeamH10 P.l), h10GradL P.l (z₁ : BeamH10 P.l)⟫_ℝ) :
    (discreteEnergy P hs (u₁, v₁, z₁, φ₁, w₁) - discreteEnergy P hs (u₀, v₀, z₀, φ₀, w₀)) / Δt =
      -Δt * discreteEnergy P hs (backwardDiff Δt (u₁, v₁, z₁, φ₁, w₁) (u₀, v₀, z₀, φ₀, w₀)) -
        P.κ * ‖h10GradL P.l (w₁ : BeamH10 P.l)‖ ^ 2 -
        P.k * ‖h10ValL P.l (w₁ : BeamH10 P.l)‖ ^ 2 := by
  have hdiff_state : backwardDiff Δt (u₁, v₁, z₁, φ₁, w₁) (u₀, v₀, z₀, φ₀, w₀) =
      (v₁, z₁, zHat₁, φHat₁, wHat₁) := Prod.ext hstep.kinematic_u.symm
    (Prod.ext hstep.kinematic_uHat.symm (Prod.ext hzHat.symm (Prod.ext hφHat.symm hwHat.symm)))
  have hbd {x₁ x₀ xHat : ↥(femSubspace P hs)} (hx : xHat = backwardDiff Δt x₁ x₀) :
      backwardDiff Δt (x₁ : BeamH10 P.l) (x₀ : BeamH10 P.l) = (xHat : BeamH10 P.l) :=
    (coe_backwardDiff_submodule (femSubspace P hs) Δt x₁ x₀).symm.trans
      (congrArg Subtype.val hx.symm)
  have ibd_c {x₁ x₀ xHat : ↥(femSubspace P hs)} (L : BeamH10 P.l →L[ℝ] BeamL2 P.l)
      (hx : xHat = backwardDiff Δt x₁ x₀) :=
    inner_backwardDiff_curr_of_eq hΔt _ _ _ (map_coe_backwardDiff L Δt hx)
  have h_ρv := (congrArg (fun x ↦ ⟪h10ValL P.l x, h10ValL P.l (v₁ : BeamH10 P.l)⟫_ℝ)
    (hbd hstep.kinematic_uHat)).trans (ibd_c (h10ValL P.l) hstep.kinematic_uHat)
  have h_αw := (congrArg (fun x ↦ ⟪h10ValL P.l x, h10ValL P.l (w₁ : BeamH10 P.l)⟫_ℝ)
    (hbd hwHat)).trans (ibd_c (h10ValL P.l) hwHat)
  exact dissipation_ring (discreteEnergy_eq_quadratic_tuple P hs u₁ v₁ z₁ φ₁ w₁)
    (discreteEnergy_eq_quadratic_tuple P hs u₀ v₀ z₀ φ₀ w₀)
    ((congrArg (discreteEnergy P hs) hdiff_state).trans
      (discreteEnergy_eq_quadratic_tuple P hs v₁ z₁ zHat₁ φHat₁ wHat₁))
    (hstep.eq1 (v₁ : BeamH10 P.l) v₁.2) h_ρv
    ((real_inner_comm _ _).trans (ibd_c (h10GradL P.l) hstep.kinematic_u))
    (hstep.eq2 (φHat₁ : BeamH10 P.l) φHat₁.2) hJ_term (ibd_c (h10ValL P.l) hzHat)
    ((real_inner_comm _ _).trans (ibd_c (h10GradL P.l) hstep.kinematic_uHat))
    ((real_inner_comm _ _).trans (ibd_c (h10GradL P.l) hφHat))
    ((real_inner_comm _ _).trans (ibd_c (h10ValL P.l) hφHat))
    (hstep.eq3 (w₁ : BeamH10 P.l) w₁.2)
    (inner_grad_val_add_eq_zero P.l_pos (φHat₁ : BeamH10 P.l) (w₁ : BeamH10 P.l)) h_αw
    (real_inner_self_eq_norm_sq _)
    (congrArg (fun x ↦ ⟪h10GradL P.l x, h10ValL P.l (w₁ : BeamH10 P.l)⟫_ℝ) (hbd hφHat))
    (real_inner_self_eq_norm_sq _) (by
      rw [map_coe_backwardDiff (h10GradL P.l) Δt hstep.kinematic_u,
        map_coe_backwardDiff (h10ValL P.l) Δt hφHat]
      exact inner_backwardDiff_cross hΔt _ _ _ _)

/-- **Exact discrete energy dissipation identity** for `(NP)`: whenever `prev` satisfies discrete
first-equation compatibility (`IsDiscreteStateCompatible P hs prev`) and `Δt ≠ 0`,
`(E_n - E_{n-1}) / Δt = -Δt * E((curr - prev) / Δt) - κ ‖w_{hx}^n‖² - k ‖w_h^n‖²`. -/
theorem discreteEnergy_sub_div_eq (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) {Δt : ℝ}
    (hΔt : Δt ≠ 0) {prev curr : DiscreteState P hs} (hstep : IsDiscreteStepNP P hs Δt prev curr)
    (hcompat : IsDiscreteStateCompatible P hs prev) :
    (discreteEnergy P hs curr - discreteEnergy P hs prev) / Δt =
      -Δt * discreteEnergy P hs (backwardDiff Δt curr prev) -
        P.κ * ‖h10GradL P.l (curr.2.2.2.2 : BeamH10 P.l)‖ ^ 2 -
        P.k * ‖h10ValL P.l (curr.2.2.2.2 : BeamH10 P.l)‖ ^ 2 := by
  rcases prev with ⟨u₀, v₀, z₀, φ₀, w₀⟩; rcases curr with ⟨u₁, v₁, z₁, φ₁, w₁⟩
  exact discreteEnergy_sub_div_eq_aux P hs hΔt u₀ v₀ z₀ φ₀ w₀ u₁ v₁ z₁ φ₁ w₁
    (backwardDiff Δt φ₁ φ₀) (backwardDiff Δt w₁ w₀) (backwardDiff Δt z₁ z₀) rfl rfl rfl hstep
    (stepNP_jTerm_eq P hs Δt hstep hcompat)
/-- Non-positivity `(E_n - E_{n-1}) / Δt ≤ 0` of a single step under `IsDiscreteStateCompatible`. -/
theorem discreteEnergy_diff_nonpos_of_compatible (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    {Δt : ℝ} (hΔt : 0 < Δt) {prev curr : DiscreteState P hs}
    (hstep : IsDiscreteStepNP P hs Δt prev curr) (hcompat : IsDiscreteStateCompatible P hs prev) :
    (discreteEnergy P hs curr - discreteEnergy P hs prev) / Δt ≤ 0 := by
  rw [discreteEnergy_sub_div_eq P hs hΔt.ne' hstep hcompat]
  linarith [mul_nonneg hΔt.le (discreteEnergy_nonneg P hs (backwardDiff Δt curr prev)),
    mul_nonneg P.κ_pos.le (sq_nonneg ‖h10GradL P.l (curr.2.2.2.2 : BeamH10 P.l)‖),
    mul_nonneg P.k_pos.le (sq_nonneg ‖h10ValL P.l (curr.2.2.2.2 : BeamH10 P.l)‖)]
/-- Monotonicity `E_n ≤ E_{n-1}` of discrete energy across a compatible step. -/
theorem discreteEnergy_le_of_compatible (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) {Δt : ℝ}
    (hΔt : 0 < Δt) {prev curr : DiscreteState P hs} (hstep : IsDiscreteStepNP P hs Δt prev curr)
    (hcompat : IsDiscreteStateCompatible P hs prev) :
    discreteEnergy P hs curr ≤ discreteEnergy P hs prev := by
  have h := discreteEnergy_diff_nonpos_of_compatible P hs hΔt hstep hcompat
  rw [div_nonpos_iff] at h; rcases h with ⟨_, hbad⟩ | ⟨hle, _⟩ <;> linarith

private lemma nonpos_sum_eq_zero {t a b c : ℝ} (hta : 0 ≤ t * a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : -t * a - b - c = 0) : t * a = 0 ∧ c = 0 := ⟨by linarith, by linarith⟩
private lemma stat_energy_ring {ρ J b μ δ ξ α E0 gu gφ vφ ip1 ip2 : ℝ}
    (hE0 : E0 = (1 / 2 : ℝ) * (ρ * 0 + μ * gu + δ * gφ + ξ * vφ + (J * ρ / b) * 0 +
      (J * μ / b) * 0 + α * 0 + 2 * b * ip2))
    (e1 : μ * gu + b * ip1 = 0) (e2 : δ * gφ + b * ip2 + ξ * vφ = 0) (hcomm : ip2 = ip1) :
    E0 = 0 := by subst hE0 hcomm; linear_combination (1 / 2 : ℝ) * (e1 + e2)
/-- **Single-step strict discrete energy decay characterization**: for `Δt > 0` and a compatible
state `prev`, strict decay `(E_n - E_{n-1}) / Δt < 0` holds if and only if `prev ≠ 0`. -/
theorem discreteEnergy_diff_lt_zero_iff (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) {Δt : ℝ}
    (hΔt : 0 < Δt) {prev curr : DiscreteState P hs} (hstep : IsDiscreteStepNP P hs Δt prev curr)
    (hcompat : IsDiscreteStateCompatible P hs prev) :
    (discreteEnergy P hs curr - discreteEnergy P hs prev) / Δt < 0 ↔ prev ≠ 0 := by
  constructor
  · intro hlt h0; subst h0
    have hc0 := (exists_unique_discreteStepNP P hs hΔt 0).unique hstep
      (isDiscreteStepNP_zero P hs Δt)
    subst hc0; simp at hlt
  · intro hne
    refine lt_of_le_of_ne (discreteEnergy_diff_nonpos_of_compatible P hs hΔt hstep hcompat) ?_
    intro heq0; rw [discreteEnergy_sub_div_eq P hs hΔt.ne' hstep hcompat] at heq0
    obtain ⟨h10, h30⟩ := nonpos_sum_eq_zero
      (mul_nonneg hΔt.le (discreteEnergy_nonneg P hs (backwardDiff Δt curr prev)))
      (mul_nonneg P.κ_pos.le (sq_nonneg ‖h10GradL P.l (curr.2.2.2.2 : BeamH10 P.l)‖))
      (mul_nonneg P.k_pos.le (sq_nonneg ‖h10ValL P.l (curr.2.2.2.2 : BeamH10 P.l)‖)) heq0
    have hcp : curr = prev := (backwardDiff_eq_zero_iff hΔt.ne' curr prev).mp
      ((discreteEnergy_eq_zero_iff P hs _).mp ((mul_eq_zero.mp h10).resolve_left hΔt.ne'))
    have hw_val0 : h10ValL P.l (curr.2.2.2.2 : BeamH10 P.l) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h30).resolve_left P.k_pos.ne'))
    have hw0 : curr.2.2.2.2 = 0 :=
      Subtype.ext (h10ValL_injective P.l (hw_val0.trans (map_zero _).symm))
    have hv0 : curr.2.1 = 0 := by rw [hstep.kinematic_u, hcp, backwardDiff_self]
    have hz0 : curr.2.2.1 = 0 := by rw [hstep.kinematic_uHat, hcp, backwardDiff_self]
    rcases curr with ⟨u₁, v₁, z₁, φ₁, w₁⟩; subst hcp; subst hw0; subst hv0; subst hz0
    have e1_u := hstep.eq1 (u₁ : BeamH10 P.l) u₁.2
    have e2_φ := hstep.eq2 (φ₁ : BeamH10 P.l) φ₁.2
    simp only [backwardDiff_self, map_zero, inner_zero_left, mul_zero, zero_add,
      real_inner_self_eq_norm_sq] at e1_u
    simp only [backwardDiff_self, ZeroMemClass.coe_zero, map_zero, inner_zero_left, mul_zero,
      zero_add, add_zero, real_inner_self_eq_norm_sq] at e2_φ
    have hEuφ : discreteEnergy P hs (u₁, 0, 0, φ₁, 0) = (1 / 2 : ℝ) * (
        P.ρ * 0 + P.μ * ‖h10GradL P.l (u₁ : BeamH10 P.l)‖ ^ 2 +
        P.δ * ‖h10GradL P.l (φ₁ : BeamH10 P.l)‖ ^ 2 +
        P.ξ * ‖h10ValL P.l (φ₁ : BeamH10 P.l)‖ ^ 2 + (P.J * P.ρ / P.b) * 0 +
        (P.J * P.μ / P.b) * 0 + P.α * 0 +
        2 * P.b * ⟪h10GradL P.l (u₁ : BeamH10 P.l), h10ValL P.l (φ₁ : BeamH10 P.l)⟫_ℝ) := by
      simpa only [ZeroMemClass.coe_zero, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow] using discreteEnergy_uφw_eq P hs u₁ φ₁ 0
    exact hne ((discreteEnergy_eq_zero_iff P hs _).mp
      (stat_energy_ring hEuφ e1_u e2_φ (real_inner_comm _ _)))

/-- **Unconditional discrete energy decay for steps `n ≥ 2`**: for every trajectory `seq` of `(NP)`
with `Δt > 0`, `(E_n - E_{n-1}) / Δt ≤ 0` holds for all `2 ≤ n ≤ N`. -/
theorem discreteTrajectoryNP_energy_diff_nonpos_of_two_le (P : PorousCoefficients) {s : ℕ}
    (hs : 2 ≤ s) {Δt : ℝ} (hΔt : 0 < Δt) {N : ℕ} {init : DiscreteState P hs}
    {seq : ℕ → DiscreteState P hs} (htraj : DiscreteTrajectoryNP P hs Δt N init seq)
    {n : ℕ} (hn2 : 2 ≤ n) (hnN : n ≤ N) :
    (discreteEnergy P hs (seq n) - discreteEnergy P hs (seq (n - 1))) / Δt ≤ 0 := by
  have hprev : IsDiscreteStepNP P hs Δt (seq (n - 2)) (seq (n - 1)) := by
    convert htraj.2 (n - 2) (by omega) using 2; omega
  have hcurr : IsDiscreteStepNP P hs Δt (seq (n - 1)) (seq n) := by
    convert htraj.2 (n - 1) (by omega) using 2; omega
  exact discreteEnergy_diff_nonpos_of_compatible P hs hΔt hcurr hprev.isDiscreteStateCompatible
/-- **Discrete energy decay for all steps `1 ≤ n ≤ N` under compatible initial data**. -/
theorem discreteTrajectoryNP_energy_diff_nonpos_of_compatible (P : PorousCoefficients) {s : ℕ}
    (hs : 2 ≤ s) {Δt : ℝ} (hΔt : 0 < Δt) {N : ℕ} {init : DiscreteState P hs}
    {seq : ℕ → DiscreteState P hs} (htraj : DiscreteTrajectoryNP P hs Δt N init seq)
    (hinit : IsDiscreteStateCompatible P hs init) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    (discreteEnergy P hs (seq n) - discreteEnergy P hs (seq (n - 1))) / Δt ≤ 0 := by
  rcases eq_or_lt_of_le hn1 with rfl | hgt1
  · exact discreteEnergy_diff_nonpos_of_compatible P hs hΔt (htraj.2 0 (by omega)) (htraj.1 ▸ hinit)
  · exact discreteTrajectoryNP_energy_diff_nonpos_of_two_le P hs hΔt htraj (by omega) hnN

/-- **Equilibrium counterexample to unguarded strict discrete energy decay**: from `init = 0`,
every `(NP)` trajectory satisfies `(E_1 - E_0) / Δt = 0` (`¬ ((E_1 - E_0) / Δt < 0)`). -/
theorem counterexample_discreteEnergy_zero_equilibrium (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    {Δt : ℝ} (hΔt : 0 < Δt) {N : ℕ} (hN : 1 ≤ N) :
    ∃ init : DiscreteState P hs, IsDiscreteStateCompatible P hs init ∧
      (∃ seq : ℕ → DiscreteState P hs, DiscreteTrajectoryNP P hs Δt N init seq) ∧
      ∀ seq : ℕ → DiscreteState P hs, DiscreteTrajectoryNP P hs Δt N init seq →
        (discreteEnergy P hs (seq 1) - discreteEnergy P hs (seq 0)) / Δt = 0 ∧
        ¬ ((discreteEnergy P hs (seq 1) - discreteEnergy P hs (seq 0)) / Δt < 0) := by
  obtain ⟨seq₀, htraj₀, -⟩ := exists_discreteTrajectoryNP P hs hΔt N 0
  refine ⟨0, isDiscreteStateCompatible_zero P hs, ⟨seq₀, htraj₀⟩, fun seq htraj ↦ ?_⟩
  have hseq1 : seq 1 = 0 := (exists_unique_discreteStepNP P hs hΔt 0).unique
    (htraj.1 ▸ htraj.2 0 hN) (isDiscreteStepNP_zero P hs Δt)
  rw [htraj.1, hseq1]; simp

/-- Admissible porous-elastic parameter instance (`μ * ξ - b ^ 2 = 3 / 4 > 0`) exhibiting strict
step-`1` energy growth under incompatible initial data. -/
@[expose] def counterexamplePorousCoefficients : PorousCoefficients :=
  ⟨1, 100, 1 / 2, 1, 1, 1, 1, 1, 1, 1, 1,
   by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
   by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private lemma mem_femSubspace_two_iff (P : PorousCoefficients) (u : BeamH10 P.l) :
    u ∈ femSubspace P (le_rfl : 2 ≤ 2) ↔
      ∃ c : ℝ, u = c • hatBasisH10 P (le_rfl : 2 ≤ 2) ⟨0, by omega⟩ := by
  have hspan : femSubspace P (le_rfl : 2 ≤ 2) =
      Submodule.span ℝ {hatBasisH10 P (le_rfl : 2 ≤ 2) ⟨0, by omega⟩} := by
    rw [femSubspace_def]; congr 1; ext x; simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by
        rw [show i = ⟨0, by omega⟩ from Fin.ext (by omega)] at hi; exact hi.symm,
      fun hx ↦ ⟨⟨0, by omega⟩, hx.symm⟩⟩
  rw [hspan, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩
private lemma inner_val_grad_eq_zero_of_mem_femSubspace_two (P : PorousCoefficients)
    {u v : BeamH10 P.l} (hu : u ∈ femSubspace P (le_rfl : 2 ≤ 2))
    (hv : v ∈ femSubspace P (le_rfl : 2 ≤ 2)) : ⟪h10ValL P.l u, h10GradL P.l v⟫_ℝ = 0 := by
  rcases (mem_femSubspace_two_iff P u).mp hu with ⟨a, rfl⟩
  rcases (mem_femSubspace_two_iff P v).mp hv with ⟨c, rfl⟩
  rw [map_smul, map_smul, inner_smul_left, inner_smul_right, conj_trivial,
    inner_h10Val_h10Grad_self P.l_pos, mul_zero, mul_zero]
private lemma discreteEnergy_smul_single (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (ψ : ↥(femSubspace P hs)) (a b c : ℝ) :
    discreteEnergy P hs (a • ψ, b • ψ, c • ψ, 0, 0) = (1 / 2 : ℝ) * (
      P.ρ * (b ^ 2 * ‖h10ValL P.l (ψ : BeamH10 P.l)‖ ^ 2) +
      P.μ * (a ^ 2 * ‖h10GradL P.l (ψ : BeamH10 P.l)‖ ^ 2) +
      (P.J * P.ρ / P.b) * (c ^ 2 * ‖h10ValL P.l (ψ : BeamH10 P.l)‖ ^ 2) +
      (P.J * P.μ / P.b) * (b ^ 2 * ‖h10GradL P.l (ψ : BeamH10 P.l)‖ ^ 2)) := by
  rw [← discreteEnergyQuadratic_eq_discreteEnergy, discreteEnergyQuadratic_eq]
  simp only [ZeroMemClass.coe_zero, SetLike.val_smul, map_zero, map_smul, norm_zero, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, inner_zero_right]; ring
private lemma lincomb3_eq_zero {ρ μ b x y z tx ty : ℝ} (hx : x = tx) (hy : y = ty) (hz : z = 0)
    (h : ρ * tx + μ * ty = 0) : ρ * x + μ * y + b * z = 0 := by
  subst hx hy hz; linear_combination h
private lemma lincomb5_eq_zero {c₁ c₂ c₃ c₄ c₅ x₁ x₂ x₃ x₄ x₅ : ℝ}
    (h₁ : x₁ = 0) (h₂ : x₂ = 0) (h₃ : x₃ = 0) (h₄ : x₄ = 0) (h₅ : x₅ = 0) :
    c₁ * x₁ + c₂ * x₂ + c₃ * x₃ + c₄ * x₄ + c₅ * x₅ = 0 := by
  subst h₁ h₂ h₃ h₄ h₅; ring
private lemma backwardDiff_one_zero_symm {E : Type*} [AddCommGroup E] [Module ℝ E] (x : E) :
    x = backwardDiff 1 x 0 := by rw [backwardDiff_def, sub_zero, inv_one, one_smul]
private lemma sub_one_smul_eq_backwardDiff_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : ℝ) (x : E) : (a - 1) • x = backwardDiff 1 (a • x) x := by
  rw [backwardDiff_def, inv_one, one_smul, sub_smul, one_smul]
private lemma isDiscreteStepNP_two_single (P : PorousCoefficients) {hs2 : 2 ≤ 2}
    (ψ₁ : ↥(femSubspace P hs2)) (hψ₁ : (ψ₁ : BeamH10 P.l) = hatBasisH10 P hs2 ⟨0, by omega⟩) (a : ℝ)
    (ha : P.ρ * ((a - 1) * ((2 / 3 : ℝ) * meshStep P 2)) + P.μ * (a * (2 / meshStep P 2)) = 0) :
    IsDiscreteStepNP P hs2 1 (ψ₁, 0, 0, 0, 0) (a • ψ₁, (a - 1) • ψ₁, (a - 1) • ψ₁, 0, 0) := by
  let ψ₀ : BeamH10 P.l := hatBasisH10 P hs2 ⟨0, by omega⟩
  have hbd_v : backwardDiff 1 (((a - 1) • ψ₁ : ↥(femSubspace P hs2)) : BeamH10 P.l)
      ((0 : ↥(femSubspace P hs2)) : BeamH10 P.l) = (a - 1) • ψ₀ := by
    rw [ZeroMemClass.coe_zero, ← backwardDiff_one_zero_symm, SetLike.val_smul, hψ₁]
  have iz0 (L : BeamH10 P.l →L[ℝ] BeamL2 P.l) (y : BeamL2 P.l) :
      ⟪L ((0 : ↥(femSubspace P hs2)) : BeamH10 P.l), y⟫_ℝ = 0 := by
    rw [ZeroMemClass.coe_zero, map_zero, inner_zero_left]
  refine ⟨sub_one_smul_eq_backwardDiff_one a ψ₁, backwardDiff_one_zero_symm ((a - 1) • ψ₁),
    ?_, ?_, fun _ _ ↦ by
      dsimp only; rw [ZeroMemClass.coe_zero, backwardDiff_self, map_zero, map_zero,
        inner_zero_left, inner_zero_left]; ring⟩
  · intro u_bar hu_bar; rcases (mem_femSubspace_two_iff P u_bar).mp hu_bar with ⟨c, rfl⟩
    refine lincomb3_eq_zero (tx := c * ((a - 1) * ((2 / 3 : ℝ) * meshStep P 2)))
      (ty := c * (a * (2 / meshStep P 2))) ?_ ?_ (iz0 _ _) (by linear_combination c * ha)
    · rw [hbd_v, map_smul, map_smul, inner_smul_left, inner_smul_right, conj_trivial,
        real_inner_self_eq_norm_sq, norm_h10Val_hatBasisH10_sq P hs2]; ring
    · rw [SetLike.val_smul, hψ₁, map_smul, map_smul, inner_smul_left, inner_smul_right,
        conj_trivial, real_inner_self_eq_norm_sq, norm_h10Grad_hatBasisH10_sq P hs2]; ring
  · intro φ_bar hφ_bar
    refine lincomb5_eq_zero ?_ (iz0 _ _) ?_ (iz0 _ _) (iz0 _ _)
    · rw [hbd_v]; exact inner_val_grad_eq_zero_of_mem_femSubspace_two P
        (Submodule.smul_mem _ _ (hatBasisH10_mem_femSubspace P hs2 ⟨0, by omega⟩)) hφ_bar
    · rw [real_inner_comm]
      exact inner_val_grad_eq_zero_of_mem_femSubspace_two P hφ_bar (Submodule.smul_mem _ _ ψ₁.2)

/-- **Step-`1` strict energy increase counterexample for incompatible initial data**: on
`P = counterexamplePorousCoefficients`, `s = 2`, and `Δt = 1`, starting from
`init = (ψ₁, 0, 0, 0, 0)` (violating discrete first-equation compatibility at `n = 0`), every
trajectory `seq` of `(NP)` with `N ≥ 1` satisfies `(E_1 - E_0) / Δt = 62088 / 169 > 0`. -/
theorem counterexample_discreteEnergy_incompatible_step_one {N : ℕ} (hN : 1 ≤ N) :
    let P := counterexamplePorousCoefficients; let hs2 : 2 ≤ 2 := le_rfl
    let ψ₁ : ↥(femSubspace P hs2) :=
      ⟨hatBasisH10 P hs2 ⟨0, by omega⟩, hatBasisH10_mem_femSubspace P hs2 ⟨0, by omega⟩⟩
    let init : DiscreteState P hs2 := (ψ₁, 0, 0, 0, 0)
    ¬ IsDiscreteStateCompatible P hs2 init ∧
    (∃ seq : ℕ → DiscreteState P hs2, DiscreteTrajectoryNP P hs2 1 N init seq) ∧
    ∀ seq : ℕ → DiscreteState P hs2, DiscreteTrajectoryNP P hs2 1 N init seq →
      (discreteEnergy P hs2 (seq 1) - discreteEnergy P hs2 (seq 0)) / (1 : ℝ) = 62088 / 169 ∧
      0 < (discreteEnergy P hs2 (seq 1) - discreteEnergy P hs2 (seq 0)) / (1 : ℝ) := by
  intro P hs2 ψ₁ init
  have hρ : P.ρ = 1 := rfl; have hμ : P.μ = 1 := rfl
  have hJ : P.J = 100 := rfl; have hb : P.b = 1 / 2 := rfl
  have hψ₁ : (ψ₁ : BeamH10 P.l) = hatBasisH10 P hs2 ⟨0, by omega⟩ := rfl
  have hstep_val : meshStep P 2 = 1 / 2 := by
    rw [meshStep_eq]; change (1 : ℝ) / (2 : ℝ) = 1 / 2; rfl
  have hval_sq : ‖h10ValL P.l (ψ₁ : BeamH10 P.l)‖ ^ 2 = 1 / 3 := by
    rw [hψ₁, norm_h10Val_hatBasisH10_sq P hs2, hstep_val]; norm_num
  have hgrad_sq : ‖h10GradL P.l (ψ₁ : BeamH10 P.l)‖ ^ 2 = 4 := by
    rw [hψ₁, norm_h10Grad_hatBasisH10_sq P hs2, hstep_val]; norm_num
  have hincompat : ¬ IsDiscreteStateCompatible P hs2 init := by
    intro hcomp; have h := hcomp (ψ₁ : BeamH10 P.l) ψ₁.2
    dsimp only [IsDiscreteStateCompatible, IsDiscreteEq1Compatible, init] at h
    rw [ZeroMemClass.coe_zero, map_zero, inner_zero_left, inner_zero_left, mul_zero, mul_zero,
      zero_add, add_zero, real_inner_self_eq_norm_sq, hgrad_sq, hμ] at h; linarith
  have hstep1 : IsDiscreteStepNP P hs2 1 init
      ((1 / 13 : ℝ) • ψ₁, (-12 / 13 : ℝ) • ψ₁, (-12 / 13 : ℝ) • ψ₁, 0, 0) := by
    rw [show (-12 / 13 : ℝ) = (1 / 13 : ℝ) - 1 by norm_num]
    exact isDiscreteStepNP_two_single P ψ₁ hψ₁ (1 / 13) (by rw [hstep_val, hρ, hμ]; norm_num)
  have hE0 : discreteEnergy P hs2 init = 2 := by
    rw [show init = ((1 : ℝ) • ψ₁, (0 : ℝ) • ψ₁, (0 : ℝ) • ψ₁, 0, 0) by simp [init],
      discreteEnergy_smul_single P hs2 ψ₁ 1 0 0, hval_sq, hgrad_sq, hρ, hμ, hJ, hb]; norm_num
  have hE1 : discreteEnergy P hs2
      ((1 / 13 : ℝ) • ψ₁, (-12 / 13 : ℝ) • ψ₁, (-12 / 13 : ℝ) • ψ₁, 0, 0) = 62426 / 169 := by
    rw [discreteEnergy_smul_single P hs2 ψ₁ (1 / 13) (-12 / 13) (-12 / 13), hval_sq, hgrad_sq,
      hρ, hμ, hJ, hb]; norm_num
  obtain ⟨seq₀, htraj₀, -⟩ := exists_discreteTrajectoryNP P hs2 zero_lt_one N init
  refine ⟨hincompat, ⟨seq₀, htraj₀⟩, fun seq htraj ↦ ?_⟩
  have hseq1 := (exists_unique_discreteStepNP P hs2 zero_lt_one init).unique
    (htraj.1 ▸ htraj.2 0 (by omega)) hstep1
  rw [htraj.1, hseq1, hE0, hE1]; constructor <;> norm_num

end Papers.arxiv_2205_04337
