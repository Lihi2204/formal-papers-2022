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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2203_11184.Defs
public import Papers.arxiv_2203_11184.HyperbolicSystem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.2: Entropy Pair, Concavity, Gibbs Relation, and Smooth Entropy Conservation

Formalization of Section 2.2 of Abgrall, Rai, Renac (`arXiv:2203.11184`, eqs. (8)–(12)):
- Specific mixture entropy `s(τ, e, C_v, Γ, Π)` (`specificEntropy`, `specificEntropyState`),
  mathematical entropy `η = -ρ s`, and entropy flux `q = -ρ s v`.
- Reformulations in terms of `(p + p_∞) / ρ^γ` and `ζ`.
- Strict concavity of `(τ, e) ↦ s(τ, e, C_v, Γ, Π)` on `{ (τ, e) | 0 < τ ∧ p_∞ τ < e }`
  (`strictConcaveOn_specificEntropy`).
- Pure-phase entropy variables `ϑ`, potential `ψ`, Gibbs relation
  (`hasDerivAt_specificEntropy_purePhase`, `hasDerivAt_entropy_purePhase`), partial derivatives,
  and smooth entropy conservation (`hasDerivAt_specificEntropy_eulerian`,
  `smooth_entropy_conservation`).
-/

public section

namespace Papers.arxiv_2203_11184

noncomputable section

open scoped Matrix

/-! ### Entropy Pair, Variables, and Potential -/

/-- Specific mixture entropy `s(τ, e, C_v, Γ, Π)` (eq. (9)). -/
def specificEntropy (τ e Cv Γ piP : ℝ) : ℝ :=
  Cv * (Real.log (e - piP / (Γ + 1) * τ) + Γ⁻¹ * Real.log τ - Real.log Γ)

/-- Specific mixture entropy `s(u)` evaluated at a state `u` with specific heat `Cv`. -/
def specificEntropyState {d : ℕ} (Cv : ℝ) (u : Fin (d + 4) → ℝ) : ℝ :=
  specificEntropy (density u)⁻¹ (specificInternalEnergy u) Cv (gammaParam u) (piParam u)

/-- Mathematical entropy `η(u) = -ρ s(u)` (eq. (8)). -/
def entropy {d : ℕ} (Cv : ℝ) (u : Fin (d + 4) → ℝ) : ℝ :=
  -density u * specificEntropyState Cv u

/-- Directional mathematical entropy flux `q_dir(u) = -ρ s(u) v_dir` (eq. (8)). -/
def entropyFlux {d : ℕ} (Cv : ℝ) (u : Fin (d + 4) → ℝ) (dir : Fin d) : ℝ :=
  -density u * specificEntropyState Cv u * velocity u dir

/-- Mathematical entropy flux vector `q(u) = -ρ s(u) v`. -/
def entropyFluxVec {d : ℕ} (Cv : ℝ) (u : Fin (d + 4) → ℝ) : Fin d → ℝ :=
  fun dir => entropyFlux Cv u dir

/-- Entropy variables `ϑ(u)` for pure phases (eq. (12)). -/
def entropyVars {d : ℕ} (Cv : ℝ) (u : Fin (d + 4) → ℝ) : Fin (d + 4) → ℝ :=
  mkState
    (gamma u * Cv - specificEntropyState Cv u - zeta Cv u * (velocity u ⬝ᵥ velocity u) / 2)
    (zeta Cv u • velocity u)
    (-zeta Cv u)
    0
    0

/-- Entropy potential `ψ_dir(u) = ((γ - 1) C_v ρ - p_∞ ζ) v_dir = f_dir(u)ᵀ ϑ(u) - q_dir(u)`. -/
def entropyPotential {d : ℕ} (Cv : ℝ) (u : Fin (d + 4) → ℝ) (dir : Fin d) : ℝ :=
  ((gamma u - 1) * Cv * density u - pInf u * zeta Cv u) * velocity u dir

lemma specificEntropy_def (τ e Cv Γ piP : ℝ) :
    specificEntropy τ e Cv Γ piP =
      Cv * (Real.log (e - piP / (Γ + 1) * τ) + Γ⁻¹ * Real.log τ - Real.log Γ) := by rfl

lemma specificEntropyState_def {d : ℕ} (Cv : ℝ) (u : Fin (d + 4) → ℝ) :
    specificEntropyState Cv u =
      specificEntropy (density u)⁻¹ (specificInternalEnergy u) Cv (gammaParam u)
        (piParam u) := by
  rfl

lemma entropy_def {d : ℕ} (Cv : ℝ) (u : Fin (d + 4) → ℝ) :
    entropy Cv u = -density u * specificEntropyState Cv u := by rfl

lemma entropyFlux_def {d : ℕ} (Cv : ℝ) (u : Fin (d + 4) → ℝ) (dir : Fin d) :
    entropyFlux Cv u dir = -density u * specificEntropyState Cv u * velocity u dir := by rfl

lemma entropyFluxVec_def {d : ℕ} (Cv : ℝ) (u : Fin (d + 4) → ℝ) :
    entropyFluxVec Cv u = fun dir => entropyFlux Cv u dir := by rfl

lemma entropyVars_def {d : ℕ} (Cv : ℝ) (u : Fin (d + 4) → ℝ) :
    entropyVars Cv u =
      mkState (gamma u * Cv - specificEntropyState Cv u -
          zeta Cv u * (velocity u ⬝ᵥ velocity u) / 2)
        (zeta Cv u • velocity u) (-zeta Cv u) 0 0 := by rfl

lemma entropyPotential_def {d : ℕ} (Cv : ℝ) (u : Fin (d + 4) → ℝ) (dir : Fin d) :
    entropyPotential Cv u dir =
      ((gamma u - 1) * Cv * density u - pInf u * zeta Cv u) * velocity u dir := by rfl

lemma specificEntropyState_eq_log_pressure {d : ℕ} {Cv : ℝ} {u : Fin (d + 4) → ℝ}
    (hu : Admissible u) :
    specificEntropyState Cv u =
      Cv * (Real.log (pressure u + pInf u) - gamma u * Real.log (density u)) := by
  have hρ := hu.density_pos
  have hΓ := hu.gammaParam_pos
  have hΓ1 := hu.gammaParam_add_one_pos
  have hpp := hu.pressure_add_pInf_pos
  have heq : specificInternalEnergy u - piParam u / (gammaParam u + 1) * (density u)⁻¹ =
      gammaParam u * (pressure u + pInf u) / density u := by
    rw [specificInternalEnergy_def, pressure_add_pInf_eq hΓ.ne' hΓ1.ne', pInf_def, pInfOfParams_def]
    field_simp [hρ.ne', hΓ.ne', hΓ1.ne']
  rw [specificEntropyState, specificEntropy, heq]
  have hlog1 : Real.log (gammaParam u * (pressure u + pInf u) / density u) =
      Real.log (gammaParam u) + Real.log (pressure u + pInf u) - Real.log (density u) := by
    rw [Real.log_div (mul_pos hΓ hpp).ne' hρ.ne', Real.log_mul hΓ.ne' hpp.ne']
  have hlog2 : Real.log (density u)⁻¹ = -Real.log (density u) := Real.log_inv (density u)
  rw [hlog1, hlog2, gamma_def, gammaOfGamma_def]
  congr 1
  ring

lemma specificEntropyState_eq_log_zeta {d : ℕ} {Cv : ℝ} (hCv : 0 < Cv) {u : Fin (d + 4) → ℝ}
    (hu : Admissible u) :
    specificEntropyState Cv u =
      -Cv * Real.log (zeta Cv u) - (gamma u - 1) * Cv * Real.log (density u) +
        Cv * Real.log ((gamma u - 1) * Cv) := by
  rw [specificEntropyState_eq_log_pressure hu]
  have hρ := hu.density_pos
  have hpp := hu.pressure_add_pInf_pos
  have hg : 0 < gamma u - 1 := by linarith [hu.gamma_gt_one]
  have hnum : 0 < (gamma u - 1) * Cv * density u := mul_pos (mul_pos hg hCv) hρ
  have hlog : Real.log (zeta Cv u) =
      Real.log ((gamma u - 1) * Cv) + Real.log (density u) - Real.log (pressure u + pInf u) := by
    rw [zeta_def, Real.log_div hnum.ne' hpp.ne', Real.log_mul (mul_pos hg hCv).ne' hρ.ne']
  rw [hlog]
  ring

lemma specificEntropyState_eq_log_pressure_div_rpow {d : ℕ} {Cv : ℝ} {u : Fin (d + 4) → ℝ}
    (hu : Admissible u) :
    specificEntropyState Cv u =
      Cv * Real.log ((pressure u + pInf u) / (density u) ^ (gamma u)) := by
  rw [specificEntropyState_eq_log_pressure hu]
  have hρ := hu.density_pos
  have hpp := hu.pressure_add_pInf_pos
  rw [Real.log_div hpp.ne' (Real.rpow_pos_of_pos hρ (gamma u)).ne',
    Real.log_rpow hρ (gamma u)]

/-- Strict concavity of `(τ, e) ↦ s(τ, e, C_v, Γ, Π)` on `{ (τ, e) | 0 < τ ∧ p_∞ τ < e }`
(Section 2.2). -/
theorem strictConcaveOn_specificEntropy {Cv Γ piP : ℝ} (hCv : 0 < Cv) (hΓ : 0 < Γ) :
    StrictConcaveOn ℝ {p : ℝ × ℝ | 0 < p.1 ∧ piP / (Γ + 1) * p.1 < p.2}
      (fun p => specificEntropy p.1 p.2 Cv Γ piP) := by
  let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ piP / (Γ + 1) * p.1 < p.2}
  have hD_conv : Convex ℝ D := by
    rintro ⟨τ₁, e₁⟩ ⟨hτ₁, he₁⟩ ⟨τ₂, e₂⟩ ⟨hτ₂, he₂⟩ a b ha hb hab
    refine ⟨?_, ?_⟩
    · change 0 < a * τ₁ + b * τ₂
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hτ₂
      · have : 0 < a * τ₁ := mul_pos ha' hτ₁
        have : 0 ≤ b * τ₂ := mul_nonneg hb (le_of_lt hτ₂)
        linarith
    · change piP / (Γ + 1) * (a * τ₁ + b * τ₂) < a * e₁ + b * e₂
      have h1 : a * (piP / (Γ + 1) * τ₁) ≤ a * e₁ := mul_le_mul_of_nonneg_left he₁.le ha
      have h2 : b * (piP / (Γ + 1) * τ₂) ≤ b * e₂ := mul_le_mul_of_nonneg_left he₂.le hb
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using he₂
      · have : a * (piP / (Γ + 1) * τ₁) < a * e₁ := mul_lt_mul_of_pos_left he₁ ha'
        nlinarith
  let f₁ : ℝ × ℝ → ℝ := fun p => Real.log (p.2 - piP / (Γ + 1) * p.1)
  let f₂ : ℝ × ℝ → ℝ := fun p => Γ⁻¹ * Real.log p.1
  have hf₁ : ConcaveOn ℝ D f₁ := by
    refine ⟨hD_conv, fun x hx y hy a b ha hb hab => ?_⟩
    have hx' : x.2 - piP / (Γ + 1) * x.1 ∈ Set.Ioi (0 : ℝ) := sub_pos.mpr hx.2
    have hy' : y.2 - piP / (Γ + 1) * y.1 ∈ Set.Ioi (0 : ℝ) := sub_pos.mpr hy.2
    have hlog := strictConcaveOn_log_Ioi.concaveOn.2 hx' hy' ha hb hab
    have hlin : (a • x + b • y).2 - piP / (Γ + 1) * (a • x + b • y).1 =
        a • (x.2 - piP / (Γ + 1) * x.1) + b • (y.2 - piP / (Γ + 1) * y.1) := by
      simp [smul_eq_mul]; ring
    dsimp only [f₁]
    rw [hlin]
    exact hlog
  have hf₂ : ConcaveOn ℝ D f₂ := by
    refine ⟨hD_conv, fun x hx y hy a b ha hb hab => ?_⟩
    have hlog := strictConcaveOn_log_Ioi.concaveOn.2 hx.1 hy.1 ha hb hab
    have hm := mul_le_mul_of_nonneg_left hlog (inv_pos.mpr hΓ).le
    dsimp only [f₂]
    simp only [Prod.fst_add, smul_eq_mul] at hm ⊢
    convert hm using 1; ring
  refine ⟨hD_conv, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hx1 : x.1 ∈ Set.Ioi (0 : ℝ) := hx.1
  have hy1 : y.1 ∈ Set.Ioi (0 : ℝ) := hy.1
  have hx2 : x.2 - piP / (Γ + 1) * x.1 ∈ Set.Ioi (0 : ℝ) := sub_pos.mpr hx.2
  have hy2 : y.2 - piP / (Γ + 1) * y.1 ∈ Set.Ioi (0 : ℝ) := sub_pos.mpr hy.2
  have hsum :
      a * (f₁ x + f₂ x) + b * (f₁ y + f₂ y) < f₁ (a • x + b • y) + f₂ (a • x + b • y) := by
    by_cases h1 : x.1 = y.1
    · have hdiff2 : x.2 - piP / (Γ + 1) * x.1 ≠ y.2 - piP / (Γ + 1) * y.1 := by
        intro heq
        apply hxy
        rw [h1] at heq
        ext
        · exact h1
        · linarith
      have hs := strictConcaveOn_log_Ioi.2 hx2 hy2 hdiff2 ha hb hab
      have hlin : (a • x + b • y).2 - piP / (Γ + 1) * (a • x + b • y).1 =
          a • (x.2 - piP / (Γ + 1) * x.1) + b • (y.2 - piP / (Γ + 1) * y.1) := by
        simp [smul_eq_mul]; ring
      have hs' : a * f₁ x + b * f₁ y < f₁ (a • x + b • y) := by
        dsimp only [f₁]
        rw [hlin]
        exact hs
      have hc : a * f₂ x + b * f₂ y ≤ f₂ (a • x + b • y) := by
        simpa [smul_eq_mul] using hf₂.2 hx hy ha.le hb.le hab
      linarith
    · have hs := strictConcaveOn_log_Ioi.2 hx1 hy1 h1 ha hb hab
      have hs' : a * f₂ x + b * f₂ y < f₂ (a • x + b • y) := by
        have hm := mul_lt_mul_of_pos_left hs (inv_pos.mpr hΓ)
        dsimp only [f₂]
        simp only [Prod.fst_add, smul_eq_mul] at hm ⊢
        convert hm using 1; ring
      have hc : a * f₁ x + b * f₁ y ≤ f₁ (a • x + b • y) := by
        simpa [smul_eq_mul] using hf₁.2 hx hy ha.le hb.le hab
      linarith
  have hcst : a * Real.log Γ + b * Real.log Γ = Real.log Γ := by
    calc
      a * Real.log Γ + b * Real.log Γ = (a + b) * Real.log Γ := by ring
      _ = Real.log Γ := by rw [hab, one_mul]
  have hlt := mul_lt_mul_of_pos_left (show a * (f₁ x + f₂ x - Real.log Γ) +
      b * (f₁ y + f₂ y - Real.log Γ) <
      f₁ (a • x + b • y) + f₂ (a • x + b • y) - Real.log Γ by linarith) hCv
  dsimp only [f₁, f₂] at hlt
  simp only [specificEntropy, smul_eq_mul]
  convert hlt using 1; ring

lemma entropyPotential_eq_dot_sub {d : ℕ} {Cv : ℝ} {u : Fin (d + 4) → ℝ}
    (hu : Admissible u) (dir : Fin d) :
    entropyVars Cv u ⬝ᵥ physFlux dir u - entropyFlux Cv u dir = entropyPotential Cv u dir := by
  have hρ := hu.density_ne_zero
  have hΓ := hu.gammaParam_ne_zero
  have hΓ1 := hu.gammaParam_add_one_pos.ne'
  rw [entropyVars, physFlux_def, dotProduct_mkState, entropyFlux, entropyPotential]
  have hdot : (zeta Cv u • velocity u) ⬝ᵥ
      (fun i => momentum u i * velocity u dir + if i = dir then pressure u else 0) =
      zeta Cv u * density u * (velocity u ⬝ᵥ velocity u) * velocity u dir +
        zeta Cv u * velocity u dir * pressure u := by
    rw [dotProduct]
    simp only [Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [velocity_def]
      field_simp [hρ]
    · simp [mul_ite]
  rw [hdot, totalEnergy_eq_internal_add_kinetic hρ,
    internalEnergyDensity_eq_pressure_mul_gammaParam hΓ]
  have hz : zeta Cv u * (pressure u + pInf u) = (gamma u - 1) * Cv * density u := by
    rw [zeta_def]
    exact div_mul_cancel₀ _ hu.pressure_add_pInf_pos.ne'
  have hmom : momentum u dir = density u * velocity u dir :=
    momentum_eq_density_mul_velocity hρ dir
  calc
    (gamma u * Cv - specificEntropyState Cv u - zeta Cv u * (velocity u ⬝ᵥ velocity u) / 2) *
        momentum u dir +
      (zeta Cv u * density u * (velocity u ⬝ᵥ velocity u) * velocity u dir +
        zeta Cv u * velocity u dir * pressure u) +
      (-zeta Cv u) * ((pressure u * gammaParam u + piParam u +
        1 / 2 * density u * (velocity u ⬝ᵥ velocity u) + pressure u) * velocity u dir) +
      0 * 0 + 0 * 0 - (-density u * specificEntropyState Cv u * velocity u dir)
      = ((gamma u * Cv * density u - zeta Cv u * (pressure u * gammaParam u + piParam u)) *
          velocity u dir) := by
        rw [hmom]
        ring
    _ = ((gamma u - 1) * Cv * density u - pInf u * zeta Cv u) * velocity u dir := by
        have hrel : gamma u * Cv * density u - zeta Cv u * (pressure u * gammaParam u + piParam u) =
            (gamma u - 1) * Cv * density u - pInf u * zeta Cv u := by
          have h2 : zeta Cv u * (pressure u * gammaParam u + piParam u) =
              zeta Cv u * (pressure u + pInf u) * gammaParam u + zeta Cv u * pInf u := by
            rw [pInf_def, pInfOfParams_def]
            field_simp [hΓ1]
            ring
          have h3 : (gammaParam u)⁻¹ * Cv * density u * gammaParam u = Cv * density u := by
            field_simp [hΓ]
          have hg : gamma u = (gammaParam u)⁻¹ + 1 := by
            rw [gamma_def, gammaOfGamma_def]; ring
          rw [h2, hz, gamma_sub_one, h3, hg]
          ring
        rw [hrel]

/-! ### Pure-Phase Gibbs Relation, Partial Derivatives, and Smooth Entropy Conservation -/

/-- Pure-phase Gibbs relation `d s = (ρ C_v / (ρ e - p_∞)) (d e - (p / ρ²) d ρ)` (eq. (10)). -/
theorem hasDerivAt_specificEntropy_purePhase
    {Cv Γ piP : ℝ} (hΓ : 0 < Γ)
    {ρ e : ℝ → ℝ} {ρ' e' t : ℝ}
    (hρ : HasDerivAt ρ ρ' t) (he : HasDerivAt e e' t)
    (hρpos : 0 < ρ t) (hppos : piP / (Γ + 1) < ρ t * e t) :
    let pInfVal := piP / (Γ + 1)
    let p := (ρ t * e t - piP) / Γ
    HasDerivAt (fun s => specificEntropy (ρ s)⁻¹ (e s) Cv Γ piP)
      ((ρ t * Cv / (ρ t * e t - pInfVal)) * (e' - p / (ρ t) ^ 2 * ρ')) t := by
  dsimp only
  have hΓ1 : 0 < Γ + 1 := by linarith
  have hτ : HasDerivAt (fun s => (ρ s)⁻¹) (-ρ' / (ρ t) ^ 2) t :=
    hρ.fun_inv hρpos.ne'
  have harg : 0 < e t - piP / (Γ + 1) * (ρ t)⁻¹ := by
    have : (e t - piP / (Γ + 1) * (ρ t)⁻¹) * ρ t = ρ t * e t - piP / (Γ + 1) := by
      field_simp [hρpos.ne']
    exact pos_of_mul_pos_left (by linarith) hρpos.le
  have harg_deriv : HasDerivAt (fun s => e s - piP / (Γ + 1) * (ρ s)⁻¹)
      (e' - piP / (Γ + 1) * (-ρ' / (ρ t) ^ 2)) t :=
    he.fun_sub (hτ.const_mul (piP / (Γ + 1)))
  have hlog1 : HasDerivAt (fun s => Real.log (e s - piP / (Γ + 1) * (ρ s)⁻¹))
      ((e' - piP / (Γ + 1) * (-ρ' / (ρ t) ^ 2)) / (e t - piP / (Γ + 1) * (ρ t)⁻¹)) t :=
    harg_deriv.log harg.ne'
  have hlog2 : HasDerivAt (fun s => Real.log (ρ s)⁻¹) ((-ρ' / (ρ t) ^ 2) / (ρ t)⁻¹) t :=
    hτ.log (inv_pos.mpr hρpos).ne'
  have hcomb : HasDerivAt
      (fun s => specificEntropy (ρ s)⁻¹ (e s) Cv Γ piP)
      (Cv * ((e' - piP / (Γ + 1) * (-ρ' / (ρ t) ^ 2)) / (e t - piP / (Γ + 1) * (ρ t)⁻¹) +
        Γ⁻¹ * ((-ρ' / (ρ t) ^ 2) / (ρ t)⁻¹))) t := by
    have hsum : HasDerivAt
        (fun s => Real.log (e s - piP / (Γ + 1) * (ρ s)⁻¹) +
          Γ⁻¹ * Real.log (ρ s)⁻¹ - Real.log Γ)
        ((e' - piP / (Γ + 1) * (-ρ' / (ρ t) ^ 2)) / (e t - piP / (Γ + 1) * (ρ t)⁻¹) +
          Γ⁻¹ * ((-ρ' / (ρ t) ^ 2) / (ρ t)⁻¹)) t :=
      (hlog1.fun_add (hlog2.const_mul Γ⁻¹)).sub_const (Real.log Γ)
    have hmul := hsum.const_mul Cv
    have heq : (fun s => specificEntropy (ρ s)⁻¹ (e s) Cv Γ piP) =
        (fun s => Cv * (Real.log (e s - piP / (Γ + 1) * (ρ s)⁻¹) +
          Γ⁻¹ * Real.log (ρ s)⁻¹ - Real.log Γ)) := by
      ext s; rfl
    rw [heq]
    exact hmul
  let dDen := ρ t * e t - piP / (Γ + 1)
  have hdDen : dDen ≠ 0 := sub_ne_zero.mpr hppos.ne'
  have harg_eq : e t - piP / (Γ + 1) * (ρ t)⁻¹ = dDen / ρ t := by
    dsimp only [dDen]
    field_simp [hρpos.ne']
  have hpi_eq : piP = (Γ + 1) * (ρ t * e t - dDen) := by
    dsimp only [dDen]
    field_simp [hΓ1.ne']
    ring
  have hderiv_eq : Cv * ((e' - piP / (Γ + 1) * (-ρ' / (ρ t) ^ 2)) /
        (e t - piP / (Γ + 1) * (ρ t)⁻¹) +
      Γ⁻¹ * ((-ρ' / (ρ t) ^ 2) / (ρ t)⁻¹)) =
      (ρ t * Cv / (ρ t * e t - piP / (Γ + 1))) *
        (e' - ((ρ t * e t - piP) / Γ) / (ρ t) ^ 2 * ρ') := by
    have h1 : ρ t * e t - piP / (Γ + 1) = dDen := by rfl
    rw [harg_eq, h1, hpi_eq]
    field_simp [hρpos.ne', hΓ.ne', hΓ1.ne', hdDen]
    ring
  rwa [hderiv_eq] at hcomb

private lemma entropy_deriv_algebra
    {Cv Γ piP ρ₀ ρ' E E' S₁ S₂ s₀ : ℝ}
    (hρ : ρ₀ ≠ 0) (hΓ : Γ ≠ 0) (hΓ1 : Γ + 1 ≠ 0) (hd : E - piP / (Γ + 1) ≠ 0) :
    ((1 + Γ⁻¹) * Cv - s₀ - (ρ₀ * Cv / (E - piP / (Γ + 1))) * (S₂ / ρ₀ ^ 2) / 2) * ρ' +
        (ρ₀ * Cv / (E - piP / (Γ + 1))) * S₁ / ρ₀ +
        -(ρ₀ * Cv / (E - piP / (Γ + 1))) * E' =
      (-ρ') * s₀ +
        (-ρ₀) * ((ρ₀ * Cv / (E - piP / (Γ + 1))) *
          (((E' - (2 * S₁ * (2 * ρ₀) - S₂ * (2 * ρ')) / (2 * ρ₀) ^ 2) * ρ₀ - E * ρ') /
              ρ₀ ^ 2 -
            ((E - piP) / Γ) / ρ₀ ^ 2 * ρ')) := by
  let dDen := E - piP / (Γ + 1)
  have hdDen : dDen ≠ 0 := hd
  have hpi : piP = (Γ + 1) * (E - dDen) := by
    dsimp only [dDen]
    field_simp [hΓ1]
    ring
  rw [show E - piP / (Γ + 1) = dDen from rfl, hpi]
  field_simp [hρ, hΓ, hΓ1, hdDen]
  ring

/-- Directional chain rule for mathematical entropy `η(u) = -ρ s(u)` along any differentiable
pure-phase path `(ρ, ρv, ρE)` with constant `(Γ, Π, C_v)`, establishing `dη/dt = ϑ · du/dt`
(eq. (12)). -/
theorem hasDerivAt_entropy_purePhase {d : ℕ}
    {Cv Γ piP : ℝ} (hΓ : 0 < Γ)
    {ρ ρE : ℝ → ℝ} {ρv : ℝ → Fin d → ℝ}
    {ρ' ρE' t : ℝ} {ρv' : Fin d → ℝ}
    (hρ : HasDerivAt ρ ρ' t) (hρv : ∀ i, HasDerivAt (fun s => ρv s i) (ρv' i) t)
    (hρE : HasDerivAt ρE ρE' t)
    (hu : Admissible (mkState (ρ t) (ρv t) (ρE t) Γ piP)) :
    let u := fun s => mkState (ρ s) (ρv s) (ρE s) Γ piP
    let u' := mkState ρ' ρv' ρE' 0 0
    HasDerivAt (fun s => entropy Cv (u s)) (entropyVars Cv (u t) ⬝ᵥ u') t := by
  dsimp only
  have hρpos : 0 < ρ t := by simpa using hu.density_pos
  have hρne : ρ t ≠ 0 := hρpos.ne'
  have hΓ1 : 0 < Γ + 1 := by linarith
  have hsum_sq : HasDerivAt (fun s => ∑ i : Fin d, (ρv s i) ^ 2)
      (∑ i : Fin d, 2 * ρv t i * ρv' i) t :=
    HasDerivAt.fun_sum fun i _ => by
      have hp := (hρv i).fun_pow 2
      have hpeq : (↑(2 : ℕ) : ℝ) * ρv t i ^ (2 - 1) * ρv' i = 2 * ρv t i * ρv' i := by
        simp
      rwa [hpeq] at hp
  have he_dens :
      HasDerivAt (fun s => internalEnergyDensity (mkState (ρ s) (ρv s) (ρE s) Γ piP))
        (ρE' - ((∑ i : Fin d, 2 * ρv t i * ρv' i) * (2 * ρ t) -
          (∑ i : Fin d, (ρv t i) ^ 2) * (2 * ρ')) / (2 * ρ t) ^ 2) t := by
    have hdiv := hsum_sq.fun_div (hρ.const_mul 2) (mul_ne_zero two_ne_zero hρne)
    have heq : (fun s => internalEnergyDensity (mkState (ρ s) (ρv s) (ρE s) Γ piP)) =
        (fun s => ρE s - (∑ i : Fin d, (ρv s i) ^ 2) / (2 * ρ s)) := by
      ext s; rw [internalEnergyDensity_def]; simp
    rw [heq]
    exact hρE.fun_sub hdiv
  have he_spec :
      HasDerivAt (fun s => specificInternalEnergy (mkState (ρ s) (ρv s) (ρE s) Γ piP))
        (((ρE' - ((∑ i : Fin d, 2 * ρv t i * ρv' i) * (2 * ρ t) -
          (∑ i : Fin d, (ρv t i) ^ 2) * (2 * ρ')) / (2 * ρ t) ^ 2) * ρ t -
          internalEnergyDensity (mkState (ρ t) (ρv t) (ρE t) Γ piP) * ρ') / (ρ t) ^ 2) t := by
    have heq : (fun s => specificInternalEnergy (mkState (ρ s) (ρv s) (ρE s) Γ piP)) =
        (fun s => internalEnergyDensity (mkState (ρ s) (ρv s) (ρE s) Γ piP) / ρ s) := by
      ext s; rw [specificInternalEnergy_def]; simp
    rw [heq]
    exact he_dens.fun_div hρ hρne
  have hinf : piP / (Γ + 1) <
      ρ t * specificInternalEnergy (mkState (ρ t) (ρv t) (ρE t) Γ piP) := by
    rw [specificInternalEnergy_def, density_mkState, mul_div_cancel₀ _ hρne]
    simpa [pInf_def, pInfOfParams_def] using hu.pInf_lt_internalEnergyDensity
  have hs := hasDerivAt_specificEntropy_purePhase (Cv := Cv) hΓ hρ he_spec hρpos hinf
  have hη : HasDerivAt
      (fun s => -(ρ s) * specificEntropy (ρ s)⁻¹
        (specificInternalEnergy (mkState (ρ s) (ρv s) (ρE s) Γ piP)) Cv Γ piP)
      ((-ρ') * specificEntropy (ρ t)⁻¹
          (specificInternalEnergy (mkState (ρ t) (ρv t) (ρE t) Γ piP)) Cv Γ piP +
        (-ρ t) * ((ρ t * Cv / (ρ t * specificInternalEnergy (mkState (ρ t) (ρv t) (ρE t) Γ piP) -
          piP / (Γ + 1))) *
          ((((ρE' - ((∑ i : Fin d, 2 * ρv t i * ρv' i) * (2 * ρ t) -
            (∑ i : Fin d, (ρv t i) ^ 2) * (2 * ρ')) / (2 * ρ t) ^ 2) * ρ t -
            internalEnergyDensity (mkState (ρ t) (ρv t) (ρE t) Γ piP) * ρ') / (ρ t) ^ 2) -
          ((ρ t * specificInternalEnergy (mkState (ρ t) (ρv t) (ρE t) Γ piP) - piP) / Γ) /
            (ρ t) ^ 2 * ρ'))) t :=
    (hρ.fun_neg).fun_mul hs
  have hfun_eq : (fun s => entropy Cv (mkState (ρ s) (ρv s) (ρE s) Γ piP)) =
      (fun s => -(ρ s) * specificEntropy (ρ s)⁻¹
        (specificInternalEnergy (mkState (ρ s) (ρv s) (ρE s) Γ piP)) Cv Γ piP) := by
    ext s; simp [entropy, specificEntropyState]
  have hval_eq : entropyVars Cv (mkState (ρ t) (ρv t) (ρE t) Γ piP) ⬝ᵥ mkState ρ' ρv' ρE' 0 0 =
      (-ρ') * specificEntropy (ρ t)⁻¹
          (specificInternalEnergy (mkState (ρ t) (ρv t) (ρE t) Γ piP)) Cv Γ piP +
        (-ρ t) * ((ρ t * Cv / (ρ t * specificInternalEnergy (mkState (ρ t) (ρv t) (ρE t) Γ piP) -
          piP / (Γ + 1))) *
          ((((ρE' - ((∑ i : Fin d, 2 * ρv t i * ρv' i) * (2 * ρ t) -
            (∑ i : Fin d, (ρv t i) ^ 2) * (2 * ρ')) / (2 * ρ t) ^ 2) * ρ t -
            internalEnergyDensity (mkState (ρ t) (ρv t) (ρE t) Γ piP) * ρ') / (ρ t) ^ 2) -
          ((ρ t * specificInternalEnergy (mkState (ρ t) (ρv t) (ρE t) Γ piP) - piP) / Γ) /
            (ρ t) ^ 2 * ρ')) := by
    rw [entropyVars, dotProduct_mkState]
    have hdot_v : (zeta Cv (mkState (ρ t) (ρv t) (ρE t) Γ piP) •
        velocity (mkState (ρ t) (ρv t) (ρE t) Γ piP)) ⬝ᵥ ρv' =
        zeta Cv (mkState (ρ t) (ρv t) (ρE t) Γ piP) *
          (∑ i : Fin d, ρv t i * ρv' i) / ρ t := by
      rw [dotProduct, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, velocity_def, density_mkState, momentum_mkState]
      ring
    have hvv : velocity (mkState (ρ t) (ρv t) (ρE t) Γ piP) ⬝ᵥ
        velocity (mkState (ρ t) (ρv t) (ρE t) Γ piP) =
        (∑ i : Fin d, (ρv t i) ^ 2) / (ρ t) ^ 2 := by
      rw [dotProduct, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [velocity_def, density_mkState, momentum_mkState, sq]
      ring
    rw [hdot_v, hvv]
    have he_den_pos :
        0 < internalEnergyDensity (mkState (ρ t) (ρv t) (ρE t) Γ piP) - piP / (Γ + 1) := by
      have := hu.pInf_lt_internalEnergyDensity
      simpa [pInf_def, pInfOfParams_def] using sub_pos.mpr this
    have hz_eq : zeta Cv (mkState (ρ t) (ρv t) (ρE t) Γ piP) =
        ρ t * Cv / (internalEnergyDensity (mkState (ρ t) (ρv t) (ρE t) Γ piP) -
          piP / (Γ + 1)) := by
      have hp_eq := pressure_add_pInf_eq (u := mkState (ρ t) (ρv t) (ρE t) Γ piP)
        (by simp [hΓ.ne']) (by simp [hΓ1.ne'])
      rw [zeta_def]
      simp only [gammaParam_mkState, pInf_def, pInfOfParams_def, piParam_mkState] at hp_eq ⊢
      rw [hp_eq, gamma_sub_one, gammaParam_mkState, density_mkState]
      field_simp [hΓ.ne', he_den_pos.ne']
    have hsp_eq : ρ t * specificInternalEnergy (mkState (ρ t) (ρv t) (ρE t) Γ piP) =
        internalEnergyDensity (mkState (ρ t) (ρv t) (ρE t) Γ piP) := by
      rw [specificInternalEnergy_def, density_mkState, mul_div_cancel₀ _ hρne]
    have hsum_two : (∑ i : Fin d, 2 * ρv t i * ρv' i) = 2 * ∑ i : Fin d, ρv t i * ρv' i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hz_eq, hsp_eq, hsum_two]
    simp only [density_mkState, gammaParam_mkState, piParam_mkState, specificEntropyState_def,
      gamma_def, gammaOfGamma_def, zero_mul, add_zero]
    exact entropy_deriv_algebra hρne hΓ.ne' hΓ1.ne' he_den_pos.ne'
  rw [hfun_eq, hval_eq]
  exact hη

/-- Partial derivative `∂_τ s(τ, e, C_v, Γ, Π)` at an admissible `(τ, e)`. -/
theorem hasDerivAt_specificEntropy_tau {τ e Cv Γ piP : ℝ}
    (hτ : 0 < τ) (he : piP / (Γ + 1) * τ < e) :
    HasDerivAt (fun x => specificEntropy x e Cv Γ piP)
      (Cv * (Γ⁻¹ / τ - (piP / (Γ + 1)) / (e - piP / (Γ + 1) * τ))) τ := by
  have hsub : HasDerivAt (fun x => e - piP / (Γ + 1) * x) (-(piP / (Γ + 1))) τ := by
    simpa using ((hasDerivAt_id τ).const_mul (piP / (Γ + 1))).const_sub e
  have hlog1 : HasDerivAt (fun x => Real.log (e - piP / (Γ + 1) * x))
      ((-(piP / (Γ + 1))) / (e - piP / (Γ + 1) * τ)) τ :=
    hsub.log (sub_pos.mpr he).ne'
  have hlog2 : HasDerivAt (fun x => Real.log x) τ⁻¹ τ := by
    simpa [one_div] using (hasDerivAt_id τ).log hτ.ne'
  have hsum : HasDerivAt
      (fun x => Real.log (e - piP / (Γ + 1) * x) + Γ⁻¹ * Real.log x - Real.log Γ)
      ((-(piP / (Γ + 1))) / (e - piP / (Γ + 1) * τ) + Γ⁻¹ * τ⁻¹) τ :=
    (hlog1.fun_add (hlog2.const_mul Γ⁻¹)).sub_const (Real.log Γ)
  have hmul := hsum.const_mul Cv
  have heq : (fun x => specificEntropy x e Cv Γ piP) =
      (fun x => Cv * (Real.log (e - piP / (Γ + 1) * x) + Γ⁻¹ * Real.log x - Real.log Γ)) := by
    ext x; rfl
  rw [heq]
  convert hmul using 1
  ring

/-- Partial derivative `∂_e s(τ, e, C_v, Γ, Π)` at an admissible `(τ, e)`. -/
theorem hasDerivAt_specificEntropy_e {τ e Cv Γ piP : ℝ}
    (he : piP / (Γ + 1) * τ < e) :
    HasDerivAt (fun x => specificEntropy τ x Cv Γ piP) (Cv / (e - piP / (Γ + 1) * τ)) e := by
  have hsub : HasDerivAt (fun x => x - piP / (Γ + 1) * τ) 1 e :=
    (hasDerivAt_id e).sub_const (piP / (Γ + 1) * τ)
  have hlog1 : HasDerivAt (fun x => Real.log (x - piP / (Γ + 1) * τ))
      (1 / (e - piP / (Γ + 1) * τ)) e :=
    hsub.log (sub_pos.mpr he).ne'
  have hsum := hlog1.add_const (Γ⁻¹ * Real.log τ - Real.log Γ)
  have hmul := hsum.const_mul Cv
  have heq : (fun x => specificEntropy τ x Cv Γ piP) =
      (fun x => Cv * (Real.log (x - piP / (Γ + 1) * τ) +
        (Γ⁻¹ * Real.log τ - Real.log Γ))) := by
    ext x; simp only [specificEntropy]; ring
  rw [heq]
  convert hmul using 1
  ring

/-- Smooth Lagrangian entropy conservation: along any smooth pure-phase flow `(ρ, e)` with
constant `(C_v, Γ, Π)` satisfying `D_t τ = τ div_v` (`τ = ρ⁻¹`) and `D_t e = -τ p div_v`,
the specific entropy satisfies `D_t s = 0` (Section 2.2, eq. between (9) and (10)). -/
theorem hasDerivAt_specificEntropy_eulerian
    {Cv Γ piP div_v : ℝ} (hΓ : 0 < Γ)
    {ρ e : ℝ → ℝ} {t : ℝ}
    (hτ : HasDerivAt (fun s => (ρ s)⁻¹) ((ρ t)⁻¹ * div_v) t)
    (he : HasDerivAt e (-(ρ t)⁻¹ * (((ρ t * e t - piP) / Γ) * div_v)) t)
    (hρpos : 0 < ρ t) (hppos : piP / (Γ + 1) < ρ t * e t) :
    HasDerivAt (fun s => specificEntropy (ρ s)⁻¹ (e s) Cv Γ piP) 0 t := by
  have hρ_inv_inv : HasDerivAt (fun s => ((ρ s)⁻¹)⁻¹)
      (-((ρ t)⁻¹ * div_v) / ((ρ t)⁻¹) ^ 2) t :=
    hτ.fun_inv (inv_pos.mpr hρpos).ne'
  have hρ_eq : (fun s => ((ρ s)⁻¹)⁻¹) = ρ := by ext s; exact inv_inv (ρ s)
  rw [hρ_eq] at hρ_inv_inv
  have hs := hasDerivAt_specificEntropy_purePhase (Cv := Cv) hΓ hρ_inv_inv he hρpos hppos
  dsimp only at hs
  have hzero : (ρ t * Cv / (ρ t * e t - piP / (Γ + 1))) *
      (-(ρ t)⁻¹ * (((ρ t * e t - piP) / Γ) * div_v) -
        ((ρ t * e t - piP) / Γ) / (ρ t) ^ 2 * (-((ρ t)⁻¹ * div_v) / ((ρ t)⁻¹) ^ 2)) = 0 := by
    field_simp [hρpos.ne', hΓ.ne']
    ring
  rwa [hzero] at hs

/-- Smooth entropy conservation identity `D_t s = ∂_τ s D_t τ + ∂_e s D_t e = 0` evaluated at any
admissible state `u ∈ Ω_GM` (Section 2.2, eq. between (9) and (10)). -/
theorem smooth_entropy_conservation {d : ℕ} (Cv div_v : ℝ) {u : Fin (d + 4) → ℝ}
    (hu : Admissible u) :
    let τ := (density u)⁻¹
    let e := specificInternalEnergy u
    let p := pressure u
    let ds_dτ := Cv * ((gammaParam u)⁻¹ / τ - pInf u / (e - pInf u * τ))
    let ds_de := Cv / (e - pInf u * τ)
    HasDerivAt (fun x => specificEntropy x e Cv (gammaParam u) (piParam u)) ds_dτ τ ∧
    HasDerivAt (fun x => specificEntropy τ x Cv (gammaParam u) (piParam u)) ds_de e ∧
    (τ * div_v) * ds_dτ + (-τ * p * div_v) * ds_de = 0 := by
  dsimp only
  have hρ := hu.density_pos
  have hτ : 0 < (density u)⁻¹ := inv_pos.mpr hρ
  have hΓ := hu.gammaParam_pos
  have hΓ1 := hu.gammaParam_add_one_pos
  have hinf : piParam u / (gammaParam u + 1) * (density u)⁻¹ < specificInternalEnergy u := by
    have hlt := hu.pInf_lt_internalEnergyDensity
    rw [pInf_def, pInfOfParams_def] at hlt
    rw [specificInternalEnergy_def]
    have heq : piParam u / (gammaParam u + 1) * (density u)⁻¹ =
        (piParam u / (gammaParam u + 1)) / density u := by ring
    rw [heq]
    exact div_lt_div_of_pos_right hlt hρ
  refine ⟨?_, ?_, ?_⟩
  · simpa [pInf_def, pInfOfParams_def] using
      hasDerivAt_specificEntropy_tau (Cv := Cv) hτ hinf
  · simpa [pInf_def, pInfOfParams_def] using
      hasDerivAt_specificEntropy_e (Cv := Cv) hinf
  · have hpi : piParam u = (gammaParam u + 1) * pInf u := by
      rw [pInf_def, pInfOfParams_def]
      field_simp [hΓ1.ne']
    have hp : pressure u = (density u * specificInternalEnergy u - piParam u) / gammaParam u := by
      rw [pressure_def, specificInternalEnergy_def, mul_div_cancel₀ _ hρ.ne']
    have hdDen : specificInternalEnergy u - pInf u * (density u)⁻¹ ≠ 0 := by
      have : pInf u * (density u)⁻¹ < specificInternalEnergy u := by
        simpa [pInf_def, pInfOfParams_def] using hinf
      exact (sub_pos.mpr this).ne'
    have hdDen3 : density u * specificInternalEnergy u - pInf u ≠ 0 := by
      have hlt := hu.pInf_lt_internalEnergyDensity
      rw [specificInternalEnergy_def, mul_div_cancel₀ _ hρ.ne']
      linarith
    rw [hp, hpi]
    field_simp [hρ.ne', hΓ.ne', hΓ1.ne', hdDen, hdDen3]
    ring

end

end Papers.arxiv_2203_11184
