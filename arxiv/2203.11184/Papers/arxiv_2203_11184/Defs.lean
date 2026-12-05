module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Abgrall, Pratik Rai, Florent Renac, "A
   discontinuous Galerkin spectral element method for a nonconservative compressible
   multicomponent flow model", arXiv:2203.11184, https://arxiv.org/abs/2203.11184, DOI:
   https://doi.org/10.1016/j.jcp.2022.111693. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.1 (Core Definitions): SG-Gamma State, Mixture EOS, and Admissible Set

Formalization of the foundational definitions and thermodynamic identities from Section 2.1 of
Abgrall, Rai, Renac (`arXiv:2203.11184`):
- The multicomponent stiffened-gas gamma model state vector `u ∈ ℝ^{d + 4}` (`Fin (d + 4) → ℝ`),
  consisting of mixture density `ρ`, momentum `ρv`, total energy `ρE`, and EOS parameters `Γ, Π`.
- The mixture stiffened-gas equation of state (`mixtureEOSParams`,
  `mixtureEOS_of_thermalEquilibrium`), velocity, `γ`, `p_∞`, internal energy `ρe`, pressure `p`,
  sound speed `c`, and inverse thermal factor `ζ`.
- Concavity of internal energy density `ρe(u)` on `{u | 0 < density u}`
  (`concaveOn_internalEnergyDensity`).
- The admissible set `Ω_GM` (`Admissible`, `admissibleSet`), together with its non-vacuity and
  non-convexity (`admissible_nonempty`, `not_convex_admissibleSet`).
-/

public section

namespace Papers.arxiv_2203_11184

noncomputable section

open scoped Matrix

/-! ### State Vector Accessors and Constructor -/

/-- Mixture density `ρ` (component `0` of `u : Fin (d + 4) → ℝ`). -/
def density {d : ℕ} (u : Fin (d + 4) → ℝ) : ℝ :=
  u ⟨0, Nat.zero_lt_succ (d + 3)⟩

/-- Mixture momentum `ρv : Fin d → ℝ` (components `1 .. d` of `u`). -/
def momentum {d : ℕ} (u : Fin (d + 4) → ℝ) (i : Fin d) : ℝ :=
  u ⟨i.1 + 1, by omega⟩

/-- Mixture total energy density `ρE` (component `d + 1` of `u`). -/
def totalEnergy {d : ℕ} (u : Fin (d + 4) → ℝ) : ℝ :=
  u ⟨d + 1, by omega⟩

/-- EOS parameter `Γ = 1 / (γ - 1)` (component `d + 2` of `u`). -/
def gammaParam {d : ℕ} (u : Fin (d + 4) → ℝ) : ℝ :=
  u ⟨d + 2, by omega⟩

/-- EOS parameter `Π = γ p_∞ / (γ - 1)` (component `d + 3` of `u`). -/
def piParam {d : ℕ} (u : Fin (d + 4) → ℝ) : ℝ :=
  u ⟨d + 3, by omega⟩

/-- Assemble a state vector `u ∈ ℝ^{d + 4}` from `(ρ, ρv, ρE, Γ, Π)`. -/
def mkState {d : ℕ} (ρ : ℝ) (ρv : Fin d → ℝ) (ρE Γ piP : ℝ) : Fin (d + 4) → ℝ
  | ⟨0, _⟩ => ρ
  | ⟨k + 1, _⟩ =>
      if h : k < d then ρv ⟨k, h⟩
      else if k = d then ρE
      else if k = d + 1 then Γ
      else piP

lemma density_def {d : ℕ} (u : Fin (d + 4) → ℝ) :
    density u = u ⟨0, Nat.zero_lt_succ (d + 3)⟩ := by rfl

lemma momentum_def {d : ℕ} (u : Fin (d + 4) → ℝ) (i : Fin d) :
    momentum u i = u ⟨i.1 + 1, by omega⟩ := by rfl

lemma totalEnergy_def {d : ℕ} (u : Fin (d + 4) → ℝ) :
    totalEnergy u = u ⟨d + 1, by omega⟩ := by rfl

lemma gammaParam_def {d : ℕ} (u : Fin (d + 4) → ℝ) :
    gammaParam u = u ⟨d + 2, by omega⟩ := by rfl

lemma piParam_def {d : ℕ} (u : Fin (d + 4) → ℝ) :
    piParam u = u ⟨d + 3, by omega⟩ := by rfl

@[simp]
lemma density_mkState {d : ℕ} (ρ : ℝ) (ρv : Fin d → ℝ) (ρE Γ piP : ℝ) :
    density (mkState ρ ρv ρE Γ piP) = ρ := by rfl

@[simp]
lemma momentum_mkState {d : ℕ} (ρ : ℝ) (ρv : Fin d → ℝ) (ρE Γ piP : ℝ) (i : Fin d) :
    momentum (mkState ρ ρv ρE Γ piP) i = ρv i := by
  simp [momentum, mkState, i.isLt]

@[simp]
lemma totalEnergy_mkState {d : ℕ} (ρ : ℝ) (ρv : Fin d → ℝ) (ρE Γ piP : ℝ) :
    totalEnergy (mkState ρ ρv ρE Γ piP) = ρE := by
  simp [totalEnergy, mkState]

@[simp]
lemma gammaParam_mkState {d : ℕ} (ρ : ℝ) (ρv : Fin d → ℝ) (ρE Γ piP : ℝ) :
    gammaParam (mkState ρ ρv ρE Γ piP) = Γ := by
  simp [gammaParam, mkState]

@[simp]
lemma piParam_mkState {d : ℕ} (ρ : ℝ) (ρv : Fin d → ℝ) (ρE Γ piP : ℝ) :
    piParam (mkState ρ ρv ρE Γ piP) = piP := by
  simp [piParam, mkState]

@[simp]
lemma density_add {d : ℕ} (u w : Fin (d + 4) → ℝ) :
    density (u + w) = density u + density w := by rfl

@[simp]
lemma momentum_add {d : ℕ} (u w : Fin (d + 4) → ℝ) (i : Fin d) :
    momentum (u + w) i = momentum u i + momentum w i := by rfl

@[simp]
lemma totalEnergy_add {d : ℕ} (u w : Fin (d + 4) → ℝ) :
    totalEnergy (u + w) = totalEnergy u + totalEnergy w := by rfl

@[simp]
lemma gammaParam_add {d : ℕ} (u w : Fin (d + 4) → ℝ) :
    gammaParam (u + w) = gammaParam u + gammaParam w := by rfl

@[simp]
lemma piParam_add {d : ℕ} (u w : Fin (d + 4) → ℝ) :
    piParam (u + w) = piParam u + piParam w := by rfl

@[simp]
lemma density_sub {d : ℕ} (u w : Fin (d + 4) → ℝ) :
    density (u - w) = density u - density w := by rfl

@[simp]
lemma momentum_sub {d : ℕ} (u w : Fin (d + 4) → ℝ) (i : Fin d) :
    momentum (u - w) i = momentum u i - momentum w i := by rfl

@[simp]
lemma totalEnergy_sub {d : ℕ} (u w : Fin (d + 4) → ℝ) :
    totalEnergy (u - w) = totalEnergy u - totalEnergy w := by rfl

@[simp]
lemma gammaParam_sub {d : ℕ} (u w : Fin (d + 4) → ℝ) :
    gammaParam (u - w) = gammaParam u - gammaParam w := by rfl

@[simp]
lemma piParam_sub {d : ℕ} (u w : Fin (d + 4) → ℝ) :
    piParam (u - w) = piParam u - piParam w := by rfl

@[simp]
lemma density_smul {d : ℕ} (c : ℝ) (u : Fin (d + 4) → ℝ) :
    density (c • u) = c * density u := by rfl

@[simp]
lemma momentum_smul {d : ℕ} (c : ℝ) (u : Fin (d + 4) → ℝ) (i : Fin d) :
    momentum (c • u) i = c * momentum u i := by rfl

@[simp]
lemma totalEnergy_smul {d : ℕ} (c : ℝ) (u : Fin (d + 4) → ℝ) :
    totalEnergy (c • u) = c * totalEnergy u := by rfl

@[simp]
lemma gammaParam_smul {d : ℕ} (c : ℝ) (u : Fin (d + 4) → ℝ) :
    gammaParam (c • u) = c * gammaParam u := by rfl

@[simp]
lemma piParam_smul {d : ℕ} (c : ℝ) (u : Fin (d + 4) → ℝ) :
    piParam (c • u) = c * piParam u := by rfl

@[simp]
lemma density_zero {d : ℕ} : density (0 : Fin (d + 4) → ℝ) = 0 := by rfl

@[simp]
lemma momentum_zero {d : ℕ} (i : Fin d) : momentum (0 : Fin (d + 4) → ℝ) i = 0 := by rfl

@[simp]
lemma totalEnergy_zero {d : ℕ} : totalEnergy (0 : Fin (d + 4) → ℝ) = 0 := by rfl

@[simp]
lemma gammaParam_zero {d : ℕ} : gammaParam (0 : Fin (d + 4) → ℝ) = 0 := by rfl

@[simp]
lemma piParam_zero {d : ℕ} : piParam (0 : Fin (d + 4) → ℝ) = 0 := by rfl

lemma state_ext {d : ℕ} {u w : Fin (d + 4) → ℝ}
    (hρ : density u = density w)
    (hρv : momentum u = momentum w)
    (hρE : totalEnergy u = totalEnergy w)
    (hΓ : gammaParam u = gammaParam w)
    (hPi : piParam u = piParam w) : u = w := by
  ext ⟨k, hk⟩
  rcases k with _ | k
  · exact hρ
  · by_cases hkd : k < d
    · simpa [momentum] using congrFun hρv ⟨k, hkd⟩
    · by_cases hk1 : k = d
      · subst hk1
        exact hρE
      · by_cases hk2 : k = d + 1
        · subst hk2
          exact hΓ
        · have hk3 : k = d + 2 := by omega
          subst hk3
          exact hPi

@[simp]
lemma mkState_eta {d : ℕ} (u : Fin (d + 4) → ℝ) :
    mkState (density u) (momentum u) (totalEnergy u) (gammaParam u) (piParam u) = u := by
  apply state_ext
  · simp
  · ext i; simp
  · simp
  · simp
  · simp

lemma forall_fin_add_four {d : ℕ} {P : Fin (d + 4) → Prop}
    (h0 : P ⟨0, Nat.zero_lt_succ (d + 3)⟩)
    (hm : ∀ i : Fin d, P ⟨i.1 + 1, by omega⟩)
    (hE : P ⟨d + 1, by omega⟩)
    (hΓ : P ⟨d + 2, by omega⟩)
    (hPi : P ⟨d + 3, by omega⟩) : ∀ j : Fin (d + 4), P j := by
  intro ⟨k, hk⟩
  rcases k with _ | k
  · exact h0
  · by_cases hkd : k < d
    · exact hm ⟨k, hkd⟩
    · by_cases hk1 : k = d
      · subst hk1; exact hE
      · by_cases hk2 : k = d + 1
        · subst hk2; exact hΓ
        · have hk3 : k = d + 2 := by omega
          subst hk3; exact hPi

lemma sum_fin_add_four {d : ℕ} (f : Fin (d + 4) → ℝ) :
    (∑ j : Fin (d + 4), f j) =
      f ⟨0, Nat.zero_lt_succ (d + 3)⟩ + (∑ i : Fin d, f ⟨i.1 + 1, by omega⟩) +
        f ⟨d + 1, by omega⟩ + f ⟨d + 2, by omega⟩ + f ⟨d + 3, by omega⟩ := by
  rw [Fin.sum_univ_succ]
  have hs : ∀ g : Fin (d + 3) → ℝ,
      (∑ j : Fin (d + 3), g j) =
        (∑ i : Fin d, g ⟨i.1, by omega⟩) +
          g ⟨d, by omega⟩ + g ⟨d + 1, by omega⟩ + g ⟨d + 2, by omega⟩ := by
    intro g
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    rfl
  have h0 : f 0 = f ⟨0, by omega⟩ := by rfl
  have hs' := hs (fun j => f j.succ)
  dsimp only [Fin.succ] at hs'
  have h1 : ∀ j : Fin (d + 3), f j.succ = f ⟨j.1 + 1, by omega⟩ := fun _ => rfl
  have h2 : f ⟨d + 1 + 1, by omega⟩ = f ⟨d + 2, by omega⟩ := by rfl
  have h3 : f ⟨d + 2 + 1, by omega⟩ = f ⟨d + 3, by omega⟩ := by rfl
  simp_rw [h1]
  rw [hs', h0, h2, h3]
  ring

lemma mkState_add {d : ℕ} (a₀ b₀ : ℝ) (a b : Fin d → ℝ) (aE bE aΓ bΓ aPi bPi : ℝ) :
    mkState a₀ a aE aΓ aPi + mkState b₀ b bE bΓ bPi =
      mkState (a₀ + b₀) (a + b) (aE + bE) (aΓ + bΓ) (aPi + bPi) := by
  apply state_ext
  · simp
  · ext i; simp
  · simp
  · simp
  · simp

lemma mkState_sub {d : ℕ} (a₀ b₀ : ℝ) (a b : Fin d → ℝ) (aE bE aΓ bΓ aPi bPi : ℝ) :
    mkState a₀ a aE aΓ aPi - mkState b₀ b bE bΓ bPi =
      mkState (a₀ - b₀) (a - b) (aE - bE) (aΓ - bΓ) (aPi - bPi) := by
  apply state_ext
  · simp
  · ext i; simp
  · simp
  · simp
  · simp

lemma mkState_smul {d : ℕ} (c a₀ : ℝ) (a : Fin d → ℝ) (aE aΓ aPi : ℝ) :
    c • mkState a₀ a aE aΓ aPi =
      mkState (c * a₀) (c • a) (c * aE) (c * aΓ) (c * aPi) := by
  apply state_ext
  · simp
  · ext i; simp
  · simp
  · simp
  · simp

@[simp]
lemma mkState_zero {d : ℕ} :
    mkState (0 : ℝ) (0 : Fin d → ℝ) 0 0 0 = 0 := by
  apply state_ext
  · simp
  · ext i; simp
  · simp
  · simp
  · simp

lemma dotProduct_mkState {d : ℕ} (a₀ : ℝ) (a : Fin d → ℝ) (aE aΓ aPi : ℝ)
    (b₀ : ℝ) (b : Fin d → ℝ) (bE bΓ bPi : ℝ) :
    mkState a₀ a aE aΓ aPi ⬝ᵥ mkState b₀ b bE bΓ bPi =
      a₀ * b₀ + (a ⬝ᵥ b) + aE * bE + aΓ * bΓ + aPi * bPi := by
  rw [dotProduct, sum_fin_add_four]
  have hmid : (∑ i : Fin d,
      mkState a₀ a aE aΓ aPi ⟨i.1 + 1, by omega⟩ *
      mkState b₀ b bE bΓ bPi ⟨i.1 + 1, by omega⟩) = a ⬝ᵥ b := by
    rw [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mkState, i.isLt]
  rw [hmid]
  simp [mkState]

/-- Canonical unit vector `e_Γ = (0, 0, 0, 1, 0)ᵀ` in `ℝ^{d + 4}`. -/
def eGamma (d : ℕ) : Fin (d + 4) → ℝ :=
  mkState 0 0 0 1 0

/-- Canonical unit vector `e_Π = (0, 0, 0, 0, 1)ᵀ` in `ℝ^{d + 4}`. -/
def ePi (d : ℕ) : Fin (d + 4) → ℝ :=
  mkState 0 0 0 0 1

lemma eGamma_def (d : ℕ) : eGamma d = mkState 0 0 0 1 0 := by rfl

lemma ePi_def (d : ℕ) : ePi d = mkState 0 0 0 0 1 := by rfl

@[simp]
lemma density_eGamma (d : ℕ) : density (eGamma d) = 0 := by rfl

@[simp]
lemma momentum_eGamma (d : ℕ) (i : Fin d) : momentum (eGamma d) i = 0 := by
  simp [eGamma]

@[simp]
lemma totalEnergy_eGamma (d : ℕ) : totalEnergy (eGamma d) = 0 := by
  simp [eGamma]

@[simp]
lemma gammaParam_eGamma (d : ℕ) : gammaParam (eGamma d) = 1 := by
  simp [eGamma]

@[simp]
lemma piParam_eGamma (d : ℕ) : piParam (eGamma d) = 0 := by
  simp [eGamma]

@[simp]
lemma density_ePi (d : ℕ) : density (ePi d) = 0 := by rfl

@[simp]
lemma momentum_ePi (d : ℕ) (i : Fin d) : momentum (ePi d) i = 0 := by
  simp [ePi]

@[simp]
lemma totalEnergy_ePi (d : ℕ) : totalEnergy (ePi d) = 0 := by
  simp [ePi]

@[simp]
lemma gammaParam_ePi (d : ℕ) : gammaParam (ePi d) = 0 := by
  simp [ePi]

@[simp]
lemma piParam_ePi (d : ℕ) : piParam (ePi d) = 1 := by
  simp [ePi]

/-! ### Stiffened-Gas Mixture EOS and Thermodynamic Quantities -/

/-- Partial pressure of a single stiffened-gas component `(γ_i - 1) ρ_i e_i - γ_i p_{∞,i}`
(eq. (2)). -/
def stiffenedGasPartialPressure (γi pInfi ρi ei : ℝ) : ℝ :=
  (γi - 1) * ρi * ei - γi * pInfi

/-- Mixture EOS parameters `(Γ, Π)` from void fractions `α_i`, adiabatic indices `γ_i`, and
stiffened-gas constants `p_{∞,i}` (eq. (4)). -/
def mixtureEOSParams {n_s : ℕ} (α γ pInfi : Fin n_s → ℝ) : ℝ × ℝ :=
  (∑ i : Fin n_s, α i / (γ i - 1), ∑ i : Fin n_s, α i * γ i * pInfi i / (γ i - 1))

lemma stiffenedGasPartialPressure_def (γi pInfi ρi ei : ℝ) :
    stiffenedGasPartialPressure γi pInfi ρi ei = (γi - 1) * ρi * ei - γi * pInfi := by rfl

lemma mixtureEOSParams_def {n_s : ℕ} (α γ pInfi : Fin n_s → ℝ) :
    mixtureEOSParams α γ pInfi =
      (∑ i : Fin n_s, α i / (γ i - 1), ∑ i : Fin n_s, α i * γ i * pInfi i / (γ i - 1)) := by rfl

/-- Under thermal equilibrium `e_i = C_{v,i} T + p_{∞,i} / ρ_i` and common pressure `p_i = p`,
the mixture EOS `p Γ + Π = ρ e` and `ρ e = ρ C_v T + ∑ α_i p_{∞,i}` hold (eq. (3)). -/
theorem mixtureEOS_of_thermalEquilibrium {n_s : ℕ}
    (α ρ_i e_i Cv_i γ pInfi : Fin n_s → ℝ) (T p : ℝ)
    (hγ : ∀ i, 1 < γ i) (hρi : ∀ i, ρ_i i ≠ 0)
    (he : ∀ i, e_i i = Cv_i i * T + pInfi i / ρ_i i)
    (hp : ∀ i, stiffenedGasPartialPressure (γ i) (pInfi i) (ρ_i i) (e_i i) = p) :
    let Γ := (mixtureEOSParams α γ pInfi).1
    let piP := (mixtureEOSParams α γ pInfi).2
    let ρe := ∑ i : Fin n_s, α i * ρ_i i * e_i i
    let ρCv := ∑ i : Fin n_s, α i * ρ_i i * Cv_i i
    p * Γ + piP = ρe ∧ ρe = ρCv * T + ∑ i : Fin n_s, α i * pInfi i := by
  dsimp only
  constructor
  · rw [mixtureEOSParams, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hgi : γ i - 1 ≠ 0 := sub_ne_zero.mpr (hγ i).ne'
    have hpi := hp i
    rw [stiffenedGasPartialPressure] at hpi
    field_simp [hgi]
    rw [← hpi]
    ring
  · simp_rw [he, Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hri := hρi i
    field_simp [hri]

/-- Mixture velocity `v = (ρv) / ρ`. -/
def velocity {d : ℕ} (u : Fin (d + 4) → ℝ) (i : Fin d) : ℝ :=
  momentum u i / density u

/-- Effective ratio of specific heats `γ = 1 + Γ⁻¹` (eq. (4)). -/
def gammaOfGamma (Γ : ℝ) : ℝ :=
  1 + Γ⁻¹

/-- Effective ratio of specific heats `γ(u) = 1 + Γ⁻¹` for state `u`. -/
def gamma {d : ℕ} (u : Fin (d + 4) → ℝ) : ℝ :=
  gammaOfGamma (gammaParam u)

/-- Effective stiffened-gas pressure parameter `p_∞ = Π / (Γ + 1)` (eq. (4)). -/
def pInfOfParams (Γ piP : ℝ) : ℝ :=
  piP / (Γ + 1)

/-- Effective stiffened-gas pressure parameter `p_∞(u) = Π / (Γ + 1)` for state `u`. -/
def pInf {d : ℕ} (u : Fin (d + 4) → ℝ) : ℝ :=
  pInfOfParams (gammaParam u) (piParam u)

/-- Mixture internal energy density `ρe(u) = ρE - ‖ρv‖² / (2 ρ)`. -/
def internalEnergyDensity {d : ℕ} (u : Fin (d + 4) → ℝ) : ℝ :=
  totalEnergy u - (∑ i : Fin d, (momentum u i) ^ 2) / (2 * density u)

/-- Mixture specific internal energy `e(u) = ρe(u) / ρ`. -/
def specificInternalEnergy {d : ℕ} (u : Fin (d + 4) → ℝ) : ℝ :=
  internalEnergyDensity u / density u

/-- Mixture pressure `p(u) = (ρe(u) - Π) / Γ` (eq. (3)). -/
def pressure {d : ℕ} (u : Fin (d + 4) → ℝ) : ℝ :=
  (internalEnergyDensity u - piParam u) / gammaParam u

/-- Mixture sound speed `c(u) = √(γ (γ - 1) (ρe - p_∞) / ρ)` (eq. (5)). -/
def soundSpeed {d : ℕ} (u : Fin (d + 4) → ℝ) : ℝ :=
  Real.sqrt (gamma u * (gamma u - 1) * (internalEnergyDensity u - pInf u) / density u)

/-- Mixture inverse thermal factor `ζ = (γ - 1) C_v ρ / (p + p_∞)` (eq. (11)). -/
def zeta {d : ℕ} (Cv : ℝ) (u : Fin (d + 4) → ℝ) : ℝ :=
  (gamma u - 1) * Cv * density u / (pressure u + pInf u)

lemma velocity_def {d : ℕ} (u : Fin (d + 4) → ℝ) (i : Fin d) :
    velocity u i = momentum u i / density u := by rfl

lemma gammaOfGamma_def (Γ : ℝ) : gammaOfGamma Γ = 1 + Γ⁻¹ := by rfl

lemma gamma_def {d : ℕ} (u : Fin (d + 4) → ℝ) : gamma u = gammaOfGamma (gammaParam u) := by rfl

lemma pInfOfParams_def (Γ piP : ℝ) : pInfOfParams Γ piP = piP / (Γ + 1) := by rfl

lemma pInf_def {d : ℕ} (u : Fin (d + 4) → ℝ) :
    pInf u = pInfOfParams (gammaParam u) (piParam u) := by rfl

lemma internalEnergyDensity_def {d : ℕ} (u : Fin (d + 4) → ℝ) :
    internalEnergyDensity u =
      totalEnergy u - (∑ i : Fin d, (momentum u i) ^ 2) / (2 * density u) := by rfl

lemma specificInternalEnergy_def {d : ℕ} (u : Fin (d + 4) → ℝ) :
    specificInternalEnergy u = internalEnergyDensity u / density u := by rfl

lemma pressure_def {d : ℕ} (u : Fin (d + 4) → ℝ) :
    pressure u = (internalEnergyDensity u - piParam u) / gammaParam u := by rfl

lemma soundSpeed_def {d : ℕ} (u : Fin (d + 4) → ℝ) :
    soundSpeed u =
      Real.sqrt (gamma u * (gamma u - 1) * (internalEnergyDensity u - pInf u) / density u) := by rfl

lemma zeta_def {d : ℕ} (Cv : ℝ) (u : Fin (d + 4) → ℝ) :
    zeta Cv u = (gamma u - 1) * Cv * density u / (pressure u + pInf u) := by rfl

lemma gamma_sub_one {d : ℕ} (u : Fin (d + 4) → ℝ) :
    gamma u - 1 = (gammaParam u)⁻¹ := by
  simp [gamma, gammaOfGamma]

lemma gamma_eq_add_one_div {d : ℕ} {u : Fin (d + 4) → ℝ} (hΓ : gammaParam u ≠ 0) :
    gamma u = (gammaParam u + 1) / gammaParam u := by
  simp only [gamma, gammaOfGamma]
  field_simp [hΓ]

lemma internalEnergyDensity_eq_sub_velocity {d : ℕ} {u : Fin (d + 4) → ℝ} (hρ : density u ≠ 0) :
    internalEnergyDensity u =
      totalEnergy u - (1 / 2 : ℝ) * density u * (velocity u ⬝ᵥ velocity u) := by
  rw [internalEnergyDensity, dotProduct]
  have hsum : (∑ i : Fin d, velocity u i * velocity u i) =
      (∑ i : Fin d, (momentum u i) ^ 2) / (density u ^ 2) := by
    simp_rw [velocity, div_mul_div_comm, ← sq, ← Finset.sum_div]
  rw [hsum]
  field_simp [hρ]

lemma totalEnergy_eq_internal_add_kinetic {d : ℕ} {u : Fin (d + 4) → ℝ} (hρ : density u ≠ 0) :
    totalEnergy u =
      internalEnergyDensity u + (1 / 2 : ℝ) * density u * (velocity u ⬝ᵥ velocity u) := by
  linarith [internalEnergyDensity_eq_sub_velocity hρ]

lemma pressure_add_pInf_eq {d : ℕ} {u : Fin (d + 4) → ℝ}
    (hΓ0 : gammaParam u ≠ 0) (hΓ1 : gammaParam u + 1 ≠ 0) :
    pressure u + pInf u = (internalEnergyDensity u - pInf u) / gammaParam u := by
  simp only [pressure, pInf, pInfOfParams]
  field_simp [hΓ0, hΓ1]
  ring

lemma internalEnergyDensity_eq_pressure_mul_gammaParam {d : ℕ} {u : Fin (d + 4) → ℝ}
    (hΓ : gammaParam u ≠ 0) :
    internalEnergyDensity u = pressure u * gammaParam u + piParam u := by
  rw [pressure]
  field_simp [hΓ]
  ring

lemma pressure_eq_stiffened {d : ℕ} {u : Fin (d + 4) → ℝ}
    (hΓ0 : gammaParam u ≠ 0) (hΓ1 : gammaParam u + 1 ≠ 0) :
    pressure u = (gamma u - 1) * internalEnergyDensity u - gamma u * pInf u := by
  rw [pressure, gamma_sub_one, gamma_eq_add_one_div hΓ0, pInf, pInfOfParams]
  field_simp [hΓ0, hΓ1]

lemma soundSpeed_eq_sqrt_pressure {d : ℕ} {u : Fin (d + 4) → ℝ}
    (hΓ0 : gammaParam u ≠ 0) (hΓ1 : gammaParam u + 1 ≠ 0) :
    soundSpeed u = Real.sqrt (gamma u * (pressure u + pInf u) / density u) := by
  rw [soundSpeed, pressure_add_pInf_eq hΓ0 hΓ1, gamma_sub_one]
  congr 1
  field_simp [hΓ0]

/-! ### Admissible State Set `Ω_GM` (`Admissible`) -/

/-- Set of admissible states `Ω_GM = {u : ρ > 0, ρe > p_∞, Γ > 0, Π ≥ 0}` (eq. (4)). -/
def Admissible {d : ℕ} (u : Fin (d + 4) → ℝ) : Prop :=
  0 < density u ∧ pInf u < internalEnergyDensity u ∧ 0 < gammaParam u ∧ 0 ≤ piParam u

/-- Set-theoretic carrier `Ω_GM` for use with `SummationByParts` flux predicates. -/
def admissibleSet (d : ℕ) : Set (Fin (d + 4) → ℝ) :=
  {u | Admissible u}

lemma admissible_def {d : ℕ} (u : Fin (d + 4) → ℝ) :
    Admissible u =
      (0 < density u ∧ pInf u < internalEnergyDensity u ∧ 0 < gammaParam u ∧ 0 ≤ piParam u) := by
  rfl

lemma admissible_iff {d : ℕ} {u : Fin (d + 4) → ℝ} :
    Admissible u ↔
      0 < density u ∧ pInf u < internalEnergyDensity u ∧ 0 < gammaParam u ∧ 0 ≤ piParam u := by
  rfl

@[simp]
lemma mem_admissibleSet_iff {d : ℕ} {u : Fin (d + 4) → ℝ} :
    u ∈ admissibleSet d ↔ Admissible u := by
  rfl

namespace Admissible

lemma density_pos {d : ℕ} {u : Fin (d + 4) → ℝ} (h : Admissible u) : 0 < density u := h.1

lemma density_ne_zero {d : ℕ} {u : Fin (d + 4) → ℝ} (h : Admissible u) :
    density u ≠ 0 := h.1.ne'

lemma pInf_lt_internalEnergyDensity {d : ℕ} {u : Fin (d + 4) → ℝ} (h : Admissible u) :
    pInf u < internalEnergyDensity u := h.2.1

lemma gammaParam_pos {d : ℕ} {u : Fin (d + 4) → ℝ} (h : Admissible u) :
    0 < gammaParam u := h.2.2.1

lemma gammaParam_ne_zero {d : ℕ} {u : Fin (d + 4) → ℝ} (h : Admissible u) :
    gammaParam u ≠ 0 := h.2.2.1.ne'

lemma gammaParam_add_one_pos {d : ℕ} {u : Fin (d + 4) → ℝ} (h : Admissible u) :
    0 < gammaParam u + 1 := by linarith [h.gammaParam_pos]

lemma piParam_nonneg {d : ℕ} {u : Fin (d + 4) → ℝ} (h : Admissible u) : 0 ≤ piParam u := h.2.2.2

lemma pInf_nonneg {d : ℕ} {u : Fin (d + 4) → ℝ} (h : Admissible u) : 0 ≤ pInf u :=
  div_nonneg h.piParam_nonneg h.gammaParam_add_one_pos.le

lemma internalEnergyDensity_pos {d : ℕ} {u : Fin (d + 4) → ℝ} (h : Admissible u) :
    0 < internalEnergyDensity u := lt_of_le_of_lt h.pInf_nonneg h.pInf_lt_internalEnergyDensity

lemma specificInternalEnergy_pos {d : ℕ} {u : Fin (d + 4) → ℝ} (h : Admissible u) :
    0 < specificInternalEnergy u :=
  div_pos h.internalEnergyDensity_pos h.density_pos

lemma gamma_gt_one {d : ℕ} {u : Fin (d + 4) → ℝ} (h : Admissible u) : 1 < gamma u := by
  have hi : 0 < (gammaParam u)⁻¹ := inv_pos.mpr h.gammaParam_pos
  linarith [show gamma u = 1 + (gammaParam u)⁻¹ by rfl]

lemma pressure_add_pInf_pos {d : ℕ} {u : Fin (d + 4) → ℝ} (h : Admissible u) :
    0 < pressure u + pInf u := by
  rw [pressure_add_pInf_eq h.gammaParam_ne_zero h.gammaParam_add_one_pos.ne']
  exact div_pos (sub_pos.mpr h.pInf_lt_internalEnergyDensity) h.gammaParam_pos

lemma soundSpeed_pos {d : ℕ} {u : Fin (d + 4) → ℝ} (h : Admissible u) : 0 < soundSpeed u := by
  rw [soundSpeed_eq_sqrt_pressure h.gammaParam_ne_zero h.gammaParam_add_one_pos.ne']
  refine Real.sqrt_pos.mpr (div_pos (mul_pos ?_ h.pressure_add_pInf_pos) h.density_pos)
  linarith [h.gamma_gt_one]

lemma zeta_pos {d : ℕ} {Cv : ℝ} (hCv : 0 < Cv) {u : Fin (d + 4) → ℝ} (h : Admissible u) :
    0 < zeta Cv u := by
  rw [zeta]
  refine div_pos (mul_pos (mul_pos ?_ hCv) h.density_pos) h.pressure_add_pInf_pos
  linarith [h.gamma_gt_one]

end Admissible

/-- Non-vacuity of `Ω_GM` in every dimension `d : ℕ`. -/
theorem admissible_nonempty (d : ℕ) : (admissibleSet d).Nonempty := by
  refine ⟨mkState 1 0 1 1 0, ?_⟩
  refine ⟨by simp, ?_, by simp, by simp⟩
  simp [pInf, pInfOfParams, internalEnergyDensity]

/-- `Ω_GM` is not convex when `Γ` and `Π` may vary independently: the midpoint of two valid
stiffened-gas states `(ρ=1, v=0, ρE=2, Γ=99, Π=190)` (`p_∞ = 1.9 < 2`) and
`(ρ=1, v=0, ρE=1/10, Γ=1, Π=0)` (`p_∞ = 0 < 1/10`) has `ρe = 21/20 < 95/51 = p_∞`. -/
theorem not_convex_admissibleSet (d : ℕ) : ¬ Convex ℝ (admissibleSet d) := by
  intro hconv
  let u₁ : Fin (d + 4) → ℝ := mkState 1 0 2 99 190
  let u₂ : Fin (d + 4) → ℝ := mkState 1 0 (1 / 10 : ℝ) 1 0
  have hu₁ : u₁ ∈ admissibleSet d := by
    refine ⟨by simp [u₁], ?_, by simp [u₁], by simp [u₁]⟩
    simp only [u₁, pInf, pInfOfParams, gammaParam_mkState, piParam_mkState,
      internalEnergyDensity, totalEnergy_mkState, momentum_mkState, density_mkState,
      Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, zero_div, sub_zero]
    norm_num
  have hu₂ : u₂ ∈ admissibleSet d := by
    refine ⟨by simp [u₂], ?_, by simp [u₂], by simp [u₂]⟩
    simp only [u₂, pInf, pInfOfParams, gammaParam_mkState, piParam_mkState,
      internalEnergyDensity, totalEnergy_mkState, momentum_mkState, density_mkState,
      Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, zero_div, sub_zero]
    norm_num
  have hmid := hconv hu₁ hu₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hlt := hmid.pInf_lt_internalEnergyDensity
  have hmom : ∀ i : Fin d, momentum ((1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂) i = 0 := by
    intro i; simp [u₁, u₂]
  have hp : pInf ((1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂) = 95 / 51 := by
    simp only [pInf, pInfOfParams, gammaParam_add, gammaParam_smul, piParam_add, piParam_smul,
      u₁, u₂, gammaParam_mkState, piParam_mkState]
    norm_num
  have he : internalEnergyDensity ((1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂) = 21 / 20 := by
    simp only [internalEnergyDensity, totalEnergy_add, totalEnergy_smul,
      density_add, density_smul, u₁, u₂, totalEnergy_mkState, density_mkState, hmom,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      zero_div, sub_zero]
    norm_num
  linarith

@[simp]
lemma velocity_mkState {d : ℕ} (ρ : ℝ) (ρv : Fin d → ℝ) (ρE Γ piP : ℝ) (i : Fin d) :
    velocity (mkState ρ ρv ρE Γ piP) i = ρv i / ρ := by
  simp [velocity]

lemma momentum_eq_density_mul_velocity {d : ℕ} {u : Fin (d + 4) → ℝ} (hρ : density u ≠ 0)
    (i : Fin d) :
    momentum u i = density u * velocity u i := by
  rw [velocity, mul_div_cancel₀ _ hρ]

lemma internalEnergyDensity_eq_sub_dotProduct {d : ℕ} (u : Fin (d + 4) → ℝ) :
    internalEnergyDensity u =
      totalEnergy u - (momentum u ⬝ᵥ momentum u) / (2 * density u) := by
  rw [internalEnergyDensity, dotProduct]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Concavity of the mixture internal energy density `ρe(u) = ρE - ‖ρv‖² / (2 ρ)` on the
half-space `{u | 0 < density u}` (used in Section 6 & 7 Jensen bounds). -/
theorem concaveOn_internalEnergyDensity (d : ℕ) :
    ConcaveOn ℝ {u : Fin (d + 4) → ℝ | 0 < density u} internalEnergyDensity := by
  refine ⟨?_, ?_⟩
  · intro u₁ hu₁ u₂ hu₂ a b ha hb hab
    change 0 < density (a • u₁ + b • u₂)
    rw [density_add, density_smul, density_smul]
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hu₂
    · have h1 : 0 < a * density u₁ := mul_pos ha' hu₁
      have h2 : 0 ≤ b * density u₂ := mul_nonneg hb (le_of_lt hu₂)
      linarith
  · intro u₁ hu₁ u₂ hu₂ a b ha hb hab
    have hρ₁ : 0 < density u₁ := hu₁
    have hρ₂ : 0 < density u₂ := hu₂
    have hρab : 0 < a * density u₁ + b * density u₂ := by
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hρ₂
      · nlinarith
    have hid : internalEnergyDensity (a • u₁ + b • u₂) -
        (a * internalEnergyDensity u₁ + b * internalEnergyDensity u₂) =
        (a * b / (2 * density u₁ * density u₂ * (a * density u₁ + b * density u₂))) *
          ∑ i : Fin d, (density u₂ * momentum u₁ i - density u₁ * momentum u₂ i) ^ 2 := by
      simp only [internalEnergyDensity, totalEnergy_add, totalEnergy_smul, density_add,
        density_smul, momentum_add, momentum_smul]
      rw [Finset.mul_sum]
      have hsum : a * ((∑ i : Fin d, momentum u₁ i ^ 2) / (2 * density u₁)) +
          b * ((∑ i : Fin d, momentum u₂ i ^ 2) / (2 * density u₂)) -
          (∑ i : Fin d, (a * momentum u₁ i + b * momentum u₂ i) ^ 2) /
            (2 * (a * density u₁ + b * density u₂)) =
          ∑ i : Fin d, (a * b / (2 * density u₁ * density u₂ *
            (a * density u₁ + b * density u₂))) *
              (density u₂ * momentum u₁ i - density u₁ * momentum u₂ i) ^ 2 := by
        simp_rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        field_simp [hρ₁.ne', hρ₂.ne', hρab.ne']
        ring
      calc
        (a * totalEnergy u₁ + b * totalEnergy u₂ -
            (∑ i : Fin d, (a * momentum u₁ i + b * momentum u₂ i) ^ 2) /
              (2 * (a * density u₁ + b * density u₂))) -
          (a * (totalEnergy u₁ - (∑ i : Fin d, momentum u₁ i ^ 2) / (2 * density u₁)) +
            b * (totalEnergy u₂ - (∑ i : Fin d, momentum u₂ i ^ 2) / (2 * density u₂)))
          = a * ((∑ i : Fin d, momentum u₁ i ^ 2) / (2 * density u₁)) +
              b * ((∑ i : Fin d, momentum u₂ i ^ 2) / (2 * density u₂)) -
              (∑ i : Fin d, (a * momentum u₁ i + b * momentum u₂ i) ^ 2) /
                (2 * (a * density u₁ + b * density u₂)) := by ring
        _ = _ := hsum
    have hnonneg : 0 ≤ (a * b / (2 * density u₁ * density u₂ * (a * density u₁ + b * density u₂))) *
        ∑ i : Fin d, (density u₂ * momentum u₁ i - density u₁ * momentum u₂ i) ^ 2 := by
      refine mul_nonneg (div_nonneg (mul_nonneg ha hb) (by positivity)) ?_
      exact Finset.sum_nonneg fun i _ => sq_nonneg _
    simp only [smul_eq_mul]
    linarith [hid, hnonneg]

end

end Papers.arxiv_2203_11184
