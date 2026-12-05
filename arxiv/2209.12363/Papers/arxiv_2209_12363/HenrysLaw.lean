module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram de Piro, "Equilibria in
   Electrochemistry and Maximal Rates of Reaction", arXiv:2209.12363,
   https://arxiv.org/abs/2209.12363. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Papers.arxiv_2209_12363.Defs
public import Papers.arxiv_2209_12363.IdealThermo
public import Papers.arxiv_2209_12363.Paths
public import Papers.arxiv_2209_12363.IdealErrorAndRates

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dilute Solutions: Henry's Law Solutes and Raoult's Law Solvent

Formalization of Section `\label{henryssolutesidealsolvent}` (`main.tex` lines 2386–2596) of
Tristram de Piro, *Equilibria in Electrochemistry and Maximal Rates of Reaction*
(`arXiv:2209.12363`) under standard Lean axioms.

## Main declarations

* `henrySoluteError_decomp`, `raoultSolventError_decomp`, `henryRaoultError`: Henry/Raoult
  decompositions and combined two-variable error.
* `henrys3_dynamicEq_iff`, `henrys3_dynamicEq_iff_of_pos_neg`, `henrys5_gibbs`,
  `henrys6_equivalences`, `henrys6_activityQuotient_stdPressure`, `henrys7_vantHoff_eqPath`,
  `henrys7_vantHoff_levelSetD`, `henrys7_vantHoff_levelSetD_of_err_zero`,
  `henrys8_eqlines_eps_ne_zero`, `henrys8_eqlines_eps_ne_zero_paths`,
  `henrys8_eqlines_eps_eq_zero`, `henrys9_grad_eps_ne_zero`, `henrys9_grad_eps_eq_zero`,
  `henrys9_maximal_direction_option`, `henrys9_integralCurve_and_ode`:
  interacting-solvent Henry/Raoult theorems (`\label{henrys3}`–`\label{henrys9}`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2209_12363

open Real (exp log cos sin sqrt)
open Function (uncurry)

-- ## Section 5: Henry's Law Solutes, Raoult's Law Solvent, and Solvent Interaction

section HenrysLawAndRaoultDecomp

/-- Algebraic Henry's-law solute error decomposition (`Definition \label{catalyzers2}`). -/
theorem henrySoluteError_decomp {μ μ_g0 μ_std μ_H P_i P₀ k x x_std R T : ℝ}
    (hx : 0 < x) (hx_std : 0 < x_std) (hk : 0 < k) (hP₀ : 0 < P₀)
    (hHenry : P_i = k * x) (hGas : μ = μ_g0 + R * T * log (P_i / P₀))
    (hHdef : μ_H = μ_g0 + R * T * log (k / P₀)) (hStd : μ_std = μ_H + R * T * log x_std) :
    μ = μ_H + R * T * log x ∧ μ = μ_std + R * T * log x + (-R * T * log x_std) ∧
    -R * T * log x_std = μ_H - μ_std ∧
    (μ_g0 = μ_std → -R * T * log x_std = R * T * log (k / P₀)) ∧
    μ = μ_std + R * T * log (x / x_std) := by
  have h1 : μ = μ_H + R * T * log x := by
    rw [hGas, hHenry, mul_comm k x, mul_div_assoc, Real.log_mul hx.ne' (div_pos hk hP₀).ne', hHdef]
    ring
  have h2 : μ = μ_std + R * T * log (x / x_std) := by
    rw [Real.log_div hx.ne' hx_std.ne']; linarith
  exact ⟨h1, by linarith, by linarith, fun hEq ↦ by linarith, h2⟩

/-- Algebraic Raoult's-law solvent error decomposition (`Definition \label{catalyzers2}`). -/
theorem raoultSolventError_decomp {μ₀ μ_g₀ μ₀_std P₀_vap P₀_star P₀_ref x₀ R T P P' : ℝ}
    {μ_star : ℝ → ℝ → ℝ} (hx₀ : 0 < x₀) (hPs : 0 < P₀_star) (hPr : 0 < P₀_ref)
    (hRaoult : P₀_vap = P₀_star * x₀) (hGas : μ₀ = μ_g₀ + R * T * log (P₀_vap / P₀_ref))
    (hStar : μ_star T P₀_star = μ_g₀ + R * T * log (P₀_star / P₀_ref))
    (hSol : μ₀ = μ₀_std + R * T * log (P₀_vap / P₀_ref))
    (hP' : μ_star T P' = μ₀_std - (μ_star T P₀_star - μ_star T P)) :
    let θ := μ_star T P₀_star - μ_star T P; let δ := μ_star T P - μ_star T P'
    μ₀ = μ_star T P + R * T * log x₀ + θ ∧
    μ_star T P = μ₀_std + R * T * log (P₀_star / P₀_ref) - θ ∧
    μ₀ = μ₀_std + R * T * log x₀ + δ := by
  intro θ δ
  have h1 : μ₀ = μ_star T P₀_star + R * T * log x₀ := by
    rw [hGas, hRaoult, mul_comm P₀_star x₀, mul_div_assoc,
      Real.log_mul hx₀.ne' (div_pos hPs hPr).ne', hStar]; ring
  have h2 : R * T * log x₀ = R * T * log (P₀_vap / P₀_ref) - R * T * log (P₀_star / P₀_ref) := by
    rw [hRaoult, mul_comm P₀_star x₀, mul_div_assoc, Real.log_mul hx₀.ne' (div_pos hPs hPr).ne']
    ring
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Combined Henry/Raoult two-variable error term $\varepsilon(T, P) = \nu_0 \gamma_0(P) +
\sum_{i} \nu_i \kappa_i(T)$ (`Lemma \label{henrys5}`). -/
def henryRaoultError {ι : Type*} [Fintype ι] (ν : Option ι → ℝ) (γ₀ : ℝ → ℝ) (κ : ι → ℝ → ℝ)
    (T P : ℝ) : ℝ := ν none * γ₀ P + ∑ i : ι, ν (some i) * κ i T

theorem henryRaoultError_def {ι : Type*} [Fintype ι] (ν : Option ι → ℝ) (γ₀ : ℝ → ℝ)
    (κ : ι → ℝ → ℝ) (T P : ℝ) :
    henryRaoultError ν γ₀ κ T P = ν none * γ₀ P + ∑ i : ι, ν (some i) * κ i T := rfl

@[simp, grind =]
theorem henryRaoultError_apply {ι : Type*} [Fintype ι] (ν : Option ι → ℝ) (γ₀ : ℝ → ℝ)
    (κ : ι → ℝ → ℝ) (T P : ℝ) :
    henryRaoultError ν γ₀ κ T P = ν none * γ₀ P + ∑ i : ι, ν (some i) * κ i T := rfl

end HenrysLawAndRaoultDecomp

section GradientRearrangeHelpers

/-- Rearranged two-variable gradient and `dP/dT` ratio (`\varepsilon \neq 0`). -/
theorem grad_twoVar_eps_ne_zero_rearranged {Q ε₂ : ℝ → ℝ → ℝ}
    {eps R P₀ T P dεT dεP : ℝ} (hR : R ≠ 0) (hP₀ : 0 < P₀) (hT : 0 < T) (hP : 0 < P)
    (hQ : ∀ T' > 0, ∀ P' > 0, Q T' P' = (P' / P₀) ^ (eps / (R * T')) *
      exp (-ε₂ T' P' / (R * T'))) (hεT : HasDerivAt (fun t ↦ ε₂ t P) dεT T)
    (hεP : HasDerivAt (fun p ↦ ε₂ T p) dεP P) :
    let factor := (P / P₀) ^ (eps / (R * T)) * exp (-ε₂ T P / (R * T))
    partialFst (uncurry Q) (T, P) =
      (-eps * log (P / P₀) / (R * T ^ 2) + ε₂ T P / (R * T ^ 2) - dεT / (R * T)) * factor ∧
    partialSnd (uncurry Q) (T, P) = (eps / (R * T * P) - dεP / (R * T)) * factor ∧
    partialSnd (uncurry Q) (T, P) / partialFst (uncurry Q) (T, P) =
      (eps * T - P * T * dεP) / (-eps * P * log (P / P₀) + P * ε₂ T P - P * T * dεT) := by
  intro factor
  obtain ⟨h1, h2⟩ := grad_Q_twoVar_eps_ne_zero hR hP₀ hT hP hQ hεT hεP
  have h3 := grad_Q_twoVar_ratio_eq hR hP₀ hT hP hQ hεT hεP
  refine ⟨by rw [h1]; congr 1; field_simp [hR, hT.ne']; ring,
    by rw [h2]; congr 1; field_simp [hR, hT.ne', hP.ne'], ?_⟩
  rw [h3]; by_cases hd : -T * dεT - eps * log (P / P₀) + ε₂ T P = 0
  · have hd' : -eps * P * log (P / P₀) + P * ε₂ T P - P * T * dεT = 0 := by
      linear_combination P * hd
    rw [hd, hd', div_zero, div_zero]
  · have hd' : -eps * P * log (P / P₀) + P * ε₂ T P - P * T * dεT ≠ 0 := fun h ↦ hd <|
      (mul_eq_zero.mp (by linear_combination h :
        P * (-T * dεT - eps * log (P / P₀) + ε₂ T P) = 0)).resolve_left hP.ne'
    field_simp [hP.ne', hd, hd']; ring

/-- Rearranged two-variable gradient and `dP/dT` ratio (`\varepsilon = 0`). -/
theorem grad_twoVar_eps_eq_zero_rearranged {Q ε₂ : ℝ → ℝ → ℝ}
    {R T P dεT dεP : ℝ} (hR : R ≠ 0) (hT : 0 < T) (hQ : ∀ T' > 0, ∀ P' : ℝ,
      Q T' P' = exp (-ε₂ T' P' / (R * T'))) (hεT : HasDerivAt (fun t ↦ ε₂ t P) dεT T)
    (hεP : HasDerivAt (fun p ↦ ε₂ T p) dεP P) : partialFst (uncurry Q) (T, P) =
      (ε₂ T P / (R * T ^ 2) - dεT / (R * T)) * exp (-ε₂ T P / (R * T)) ∧
    partialSnd (uncurry Q) (T, P) = (-dεP / (R * T)) * exp (-ε₂ T P / (R * T)) ∧
    partialSnd (uncurry Q) (T, P) / partialFst (uncurry Q) (T, P) =
      (-T * dεP) / (ε₂ T P - T * dεT) := by
  obtain ⟨h1, h2⟩ := grad_Q_twoVar_eps_eq_zero hR hT hQ hεT hεP
  refine ⟨by rw [h1]; congr 1; field_simp [hR, hT.ne']; ring, h2, ?_⟩
  rw [h1, h2]; by_cases hd : ε₂ T P - T * dεT = 0
  · have hd' : -T * dεT + ε₂ T P = 0 := by linarith
    rw [hd, hd']; simp
  · rw [show -T * dεT + ε₂ T P = ε₂ T P - T * dεT by ring]
    field_simp [hR, hT.ne', hd, (Real.exp_pos (-ε₂ T P / (R * T))).ne']

end GradientRearrangeHelpers

section HenrysLawLemmas
variable {ι : Type*} [Fintype ι]

/-- `Lemma \label{henrys3}`: dynamic equilibrium characterization over `Option ι`. -/
theorem henrys3_dynamicEq_iff {ν : Option ι → ℝ} {Q : ℝ → ℝ → ℝ}
    {γ : ℝ → ℝ × ℝ × (Option ι → ℝ)} (hγ : IsFeasiblePath ν Q γ)
    (hnc : ν = 0 ∨ ¬ ∃ k : ℝ, ∀ i, (γ 0).2.2 i = k * ν i) : (IsDynamicEquilibriumPath ν Q γ ↔
      ∃ f > 0, ∀ t ∈ Icc (0 : ℝ) 1, ((γ t).1, (γ t).2.1) ∈ levelSetC Q f) ∧
    ((∃ f > 0, ∀ t ∈ Icc (0 : ℝ) 1, ((γ t).1, (γ t).2.1) ∈ levelSetC Q f) ↔
      ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (fun s ↦ Q (γ s).1 (γ s).2.1) (Icc 0 1) t = 0) :=
  isDynamicEqPath_iff_mem_levelSetC_iff_deriv_eq_zero hγ hnc

/-- `Lemma \label{henrys3}` when `ν : Option ι → ℝ` has positive and negative entries. -/
theorem henrys3_dynamicEq_iff_of_pos_neg {ν : Option ι → ℝ} {Q : ℝ → ℝ → ℝ}
    {γ : ℝ → ℝ × ℝ × (Option ι → ℝ)} (hγ : IsFeasiblePath ν Q γ)
    (hpq : ∃ p q : Option ι, 0 < ν p ∧ ν q < 0) : (IsDynamicEquilibriumPath ν Q γ ↔
      ∃ f > 0, ∀ t ∈ Icc (0 : ℝ) 1, ((γ t).1, (γ t).2.1) ∈ levelSetC Q f) ∧
    ((∃ f > 0, ∀ t ∈ Icc (0 : ℝ) 1, ((γ t).1, (γ t).2.1) ∈ levelSetC Q f) ↔
      ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (fun s ↦ Q (γ s).1 (γ s).2.1) (Icc 0 1) t = 0) :=
  isDynamicEqPath_iff_of_pos_neg hγ hpq

/-- `Lemma \label{henrys5}`: extent derivative with interacting solvent and Henry/Raoult errors. -/
theorem henrys5_gibbs [DecidableEq ι] (G : ℝ × ℝ × (Option ι → ℝ) → ℝ) (ν : Option ι → ℝ)
    (P₀ T P : ℝ) (n₀ μ₀ x : Option ι → ℝ) (γ₀ : ℝ → ℝ) (κ : ι → ℝ → ℝ) (R ξ : ℝ)
    (hG : DifferentiableAt ℝ (fun m : Option ι → ℝ ↦ G (T, P, m)) (fun j ↦ n₀ j + ξ * ν j))
    (hG₀ : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun m : Option ι → ℝ ↦ G (T, P₀, m))
      (fun j ↦ n₀ j + t * ν j)) (hμ₀_pot : chemPotential G none (T, P, fun j ↦ n₀ j + ξ * ν j) =
      idealChemPotential (μ₀ none) R T (x none) + γ₀ P) (hμ_sol : ∀ i : ι, chemPotential G (some i)
      (T, P, fun j ↦ n₀ j + ξ * ν j) = idealChemPotential (μ₀ (some i)) R T (x (some i)) + κ i T)
    (hμ₀ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, chemPotential G i (T, P₀, fun j ↦ n₀ j + t * ν j) = μ₀ i)
    (hx : ∀ i, 0 < x i) : extentDeriv G ν T P n₀ ξ = stdGibbsChange G ν P₀ T n₀ +
      R * T * log (activityQuotient x ν) + henryRaoultError ν γ₀ κ T P := by
  let err : Option ι → ℝ → ℝ → ℝ := fun k t p ↦ Option.elim k (γ₀ p) (fun i ↦ κ i t)
  have herr : ∑ k : Option ι, ν k * err k T P = henryRaoultError ν γ₀ κ T P := by
    rw [Fintype.sum_option, henryRaoultError_def]; rfl
  rw [← herr]; exact idealError_extentDeriv_eq_twoVar G ν P₀ T P n₀ μ₀ x err R ξ hG hG₀
    (fun k ↦ Option.casesOn k hμ₀_pot hμ_sol) hμ₀ hx

/-- `Lemma \label{henrys6}`: equilibrium equivalences with Henry/Raoult error `ε(T, P)`. -/
theorem henrys6_equivalences {dGdξ Q E : ℝ → ℝ → ℝ} {dG₀ E₀ γ₀ : ℝ → ℝ} {κ : ι → ℝ → ℝ}
    {ν : Option ι → ℝ} {R F T P P₀ : ℝ} (hR : R ≠ 0) (hT : T ≠ 0) (hF : F ≠ 0) (hQ_pos :
      0 < Q T P) (hQ₀ : Q T P₀ = exp (-henryRaoultError ν γ₀ κ T P₀ / (R * T))) (hGibbs : ∀ P',
      dGdξ T P' = dG₀ T + R * T * log (Q T P') + henryRaoultError ν γ₀ κ T P') (hEl_P : dGdξ T P +
      2 * E T P * F = 0) (hEl_P₀ : dGdξ T P₀ + 2 * E₀ T * F = 0) : let ε := henryRaoultError ν γ₀ κ
    (IsChemicalEquilibrium dGdξ T P₀ ↔ dG₀ T = 0) ∧ (IsChemicalEquilibrium dGdξ T P₀ ∧
      IsChemicalEquilibrium dGdξ T P → Q T P = exp (-ε T P / (R * T)) ∧ E T P = E₀ T) ∧ (Q T P =
      exp (-ε T P / (R * T)) ∧ IsChemicalEquilibrium dGdξ T P₀ → IsChemicalEquilibrium dGdξ T P) ∧
    (IsChemicalEquilibrium dGdξ T P ↔ Q T P = exp ((-dG₀ T - ε T P) / (R * T))) :=
  idealError_equivalences_twoVar hR hT hF two_ne_zero hQ_pos hQ₀ hGibbs hEl_P hEl_P₀

/-- Standard-pressure quotient formula from `Lemma \label{henrys6}`. -/
theorem henrys6_activityQuotient_stdPressure {ν μ₀ x₀ : Option ι → ℝ} {γ₀ : ℝ → ℝ}
    {κ : ι → ℝ → ℝ} {R T P₀ : ℝ} (hR : R ≠ 0) (hT : T ≠ 0) (hx : ∀ i, 0 < x₀ i)
    (hμ₀ : idealChemPotential (μ₀ none) R T (x₀ none) + γ₀ P₀ = μ₀ none) (hμ_sol : ∀ i : ι,
      idealChemPotential (μ₀ (some i)) R T (x₀ (some i)) + κ i T = μ₀ (some i)) :
    activityQuotient x₀ ν = exp (-henryRaoultError ν γ₀ κ T P₀ / (R * T)) := by
  let err : Option ι → ℝ := fun k ↦ Option.elim k (γ₀ P₀) (fun i ↦ κ i T)
  have herr : ∑ k : Option ι, ν k * err k = henryRaoultError ν γ₀ κ T P₀ := by
    rw [Fintype.sum_option, henryRaoultError_def]; rfl
  rw [← herr]
  exact activityQuotient_at_stdPressure_with_error hR hT hx (fun k ↦ Option.casesOn k hμ₀ hμ_sol)

/-- `Lemma \label{henrys7}` (eq. path): van 't Hoff and Gibbs–Helmholtz with `henryRaoultError`. -/
theorem henrys7_vantHoff_eqPath {Q : ℝ → ℝ → ℝ} {dG₀ dS₀ dH₀ P γ₀ : ℝ → ℝ} {κ : ι → ℝ → ℝ}
    {ν : Option ι → ℝ} {R T₁ T₂ : ℝ} (hR : R ≠ 0) (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0)
    (hQ₁ : 0 < Q T₁ (P T₁)) (hQ₂ : 0 < Q T₂ (P T₂)) (hT_ne : ∀ T ∈ uIcc T₁ T₂, T ≠ 0)
    (hdG : ∀ T ∈ uIcc T₁ T₂, HasDerivAt dG₀ (-dS₀ T) T) (hH : ∀ T ∈ uIcc T₁ T₂,
      dH₀ T = dG₀ T + T * dS₀ T) (hH_cont : ContinuousOn dH₀ (uIcc T₁ T₂)) (hEq₁ : dG₀ T₁ +
      R * T₁ * log (Q T₁ (P T₁)) + henryRaoultError ν γ₀ κ T₁ (P T₁) = 0) (hEq₂ : dG₀ T₂ + R * T₂ *
      log (Q T₂ (P T₂)) + henryRaoultError ν γ₀ κ T₂ (P T₂) = 0) : let ε := henryRaoultError ν γ₀ κ
    log (Q T₂ (P T₂) / Q T₁ (P T₁)) = (1 / R) * (∫ T in T₁..T₂, dH₀ T / T ^ 2) +
      (1 / R) * (ε T₁ (P T₁) / T₁ - ε T₂ (P T₂) / T₂) ∧
    dG₀ T₂ / T₂ - dG₀ T₁ / T₁ = -∫ T in T₁..T₂, dH₀ T / T ^ 2 :=
  idealError_vantHoff_eqPath_twoVar hR hT₁ hT₂ hQ₁ hQ₂ hT_ne hdG hH hH_cont hEq₁ hEq₂

/-- `Lemma \label{henrys7}` on level set $D_c$ (repaired with `- log (Q T₁ P₀)`). -/
theorem henrys7_vantHoff_levelSetD {dGdξ Q : ℝ → ℝ → ℝ} {dG₀ dS₀ dH₀ γ₀ : ℝ → ℝ}
    {κ : ι → ℝ → ℝ} {ν : Option ι → ℝ} {c R T₁ P₀ T₂ P : ℝ} (hR : R ≠ 0) (hT₁ : T₁ ≠ 0)
    (hT₂ : T₂ ≠ 0) (hQ₂ : 0 < Q T₂ P) (hT_ne : ∀ T ∈ uIcc T₁ T₂, T ≠ 0) (hdG : ∀ T ∈ uIcc T₁ T₂,
      HasDerivAt dG₀ (-dS₀ T) T) (hH : ∀ T ∈ uIcc T₁ T₂, dH₀ T = dG₀ T + T * dS₀ T) (hH_cont :
      ContinuousOn dH₀ (uIcc T₁ T₂)) (hD₁ : (T₁, P₀) ∈ levelSetD dGdξ c) (hD₂ : (T₂, P) ∈
      levelSetD dGdξ c) (hQ₀ : Q T₁ P₀ = exp (-henryRaoultError ν γ₀ κ T₁ P₀ / (R * T₁)))
    (hGibbs₁ : dGdξ T₁ P₀ = dG₀ T₁ + R * T₁ * log (Q T₁ P₀) + henryRaoultError ν γ₀ κ T₁ P₀)
    (hGibbs₂ : dGdξ T₂ P = dG₀ T₂ + R * T₂ * log (Q T₂ P) + henryRaoultError ν γ₀ κ T₂ P) :
    let ε := henryRaoultError ν γ₀ κ; log (Q T₂ P / Q T₁ P₀) = (1 / R) *
      (∫ T in T₁..T₂, (dH₀ T - c) / T ^ 2) - (ε T₂ P / (R * T₂) - ε T₁ P₀ / (R * T₁)) ∧
    (dG₀ T₂ - dG₀ T₁) / T₂ = -∫ T in T₁..T₂, (dH₀ T - c) / T ^ 2 :=
  idealError_levelSetD_log_ratio_integral_twoVar hR hT₁ hT₂ hQ₂ hT_ne hdG hH hH_cont hD₁ hD₂
    hQ₀ hGibbs₁ hGibbs₂

/-- Specialization of `henrys7_vantHoff_levelSetD` when `ε(T₁, P₀) = 0`. -/
theorem henrys7_vantHoff_levelSetD_of_err_zero {dGdξ Q : ℝ → ℝ → ℝ} {dG₀ dS₀ dH₀ γ₀ : ℝ → ℝ}
    {κ : ι → ℝ → ℝ} {ν : Option ι → ℝ} {c R T₁ P₀ T₂ P : ℝ} (hR : R ≠ 0) (hT₁ : T₁ ≠ 0)
    (hT₂ : T₂ ≠ 0) (hQ₂ : 0 < Q T₂ P) (hT_ne : ∀ T ∈ uIcc T₁ T₂, T ≠ 0) (hdG : ∀ T ∈ uIcc T₁ T₂,
      HasDerivAt dG₀ (-dS₀ T) T) (hH : ∀ T ∈ uIcc T₁ T₂, dH₀ T = dG₀ T + T * dS₀ T) (hH_cont :
      ContinuousOn dH₀ (uIcc T₁ T₂)) (hD₁ : (T₁, P₀) ∈ levelSetD dGdξ c) (hD₂ : (T₂, P) ∈
      levelSetD dGdξ c) (hQ₀ : Q T₁ P₀ = exp (-henryRaoultError ν γ₀ κ T₁ P₀ / (R * T₁)))
    (hε₀ : henryRaoultError ν γ₀ κ T₁ P₀ = 0) (hGibbs₁ : dGdξ T₁ P₀ = dG₀ T₁ + R * T₁ *
      log (Q T₁ P₀) + henryRaoultError ν γ₀ κ T₁ P₀) (hGibbs₂ : dGdξ T₂ P = dG₀ T₂ + R * T₂ *
      log (Q T₂ P) + henryRaoultError ν γ₀ κ T₂ P) : log (Q T₂ P) =
      (1 / R) * (∫ T in T₁..T₂, (dH₀ T - c) / T ^ 2) - henryRaoultError ν γ₀ κ T₂ P / (R * T₂) :=
  idealError_levelSetD_log_eq_of_err_zero hR hT₁ hT₂ hQ₂ hT_ne hdG hH hH_cont hD₁ hD₂ hQ₀ hε₀
    hGibbs₁ hGibbs₂

/-- `Lemma \label{henrys8}` ($\varepsilon \neq 0$): equilibrium-line reduction and `Q(T₂, P')`. -/
theorem henrys8_eqlines_eps_ne_zero {dGdξ Q : ℝ → ℝ → ℝ} {dG₀ dS₀ γ₀ : ℝ → ℝ} {κ : ι → ℝ → ℝ}
    {ν : Option ι → ℝ} {lam eps β sig dH₀ R P₀ T₁ : ℝ} (hR : R ≠ 0) (hP₀ : 0 < P₀) (hT₁ :
      0 < T₁) (hForm : ∀ T > 0, ∀ P > 0, dGdξ T P = lam + eps * log P + β * T + sig * log T)
    (hQ₀ : ∀ T > 0, Q T P₀ = exp (-henryRaoultError ν γ₀ κ T P₀ / (R * T))) (hQ_pos : ∀ T > 0,
      ∀ P > 0, 0 < Q T P) (hGibbs : ∀ T > 0, ∀ P > 0, dGdξ T P = dG₀ T + R * T * log (Q T P) +
      henryRaoultError ν γ₀ κ T P) (hdG : ∀ T > 0, HasDerivAt dG₀ (-dS₀ T) T) (hH : ∀ T > 0,
      dH₀ = dG₀ T + T * dS₀ T) : sig = 0 ∧ lam + eps * log P₀ = dH₀ ∧ β = (dG₀ T₁ - dH₀) / T₁ ∧
    (∀ T₂ > 0, ∀ P' > 0,
      Q T₂ P' = exp ((eps * log (P' / P₀) - henryRaoultError ν γ₀ κ T₂ P') / (R * T₂))) :=
  idealError_eqlines_eps_ne_zero_twoVar hR hP₀ hT₁ hForm hQ₀ hQ_pos hGibbs hdG hH

/-- `Lemma \label{henrys8}` ($\varepsilon \neq 0$): equilibrium paths (repaired `/(R * T₁)`). -/
theorem henrys8_eqlines_eps_ne_zero_paths {dGdξ Q : ℝ → ℝ → ℝ} {γ₀ : ℝ → ℝ} {κ : ι → ℝ → ℝ}
    {ν : Option ι → ℝ} {lam eps β R P₀ T₁ P' c : ℝ} (hP₀ : 0 < P₀) (hP' : 0 < P')
    (hQ : Q T₁ P' = exp ((eps * log (P' / P₀) - henryRaoultError ν γ₀ κ T₁ P') / (R * T₁)))
    (hdGdξ : dGdξ T₁ P' = lam + eps * log P' + β * T₁) : (Q T₁ P' = c ↔
      (P' / P₀) ^ (eps / (R * T₁)) = c * exp (henryRaoultError ν γ₀ κ T₁ P' / (R * T₁))) ∧
    (dGdξ T₁ P' = c ↔ lam + eps * log P' + β * T₁ = c) :=
  idealError_eqlines_eps_ne_zero_paths_twoVar hP₀ hP' hQ hdGdξ

/-- `Lemma \label{henrys8}` ($\varepsilon = 0$, repaired with `sig * log T₁`). -/
theorem henrys8_eqlines_eps_eq_zero {dGdξ Q : ℝ → ℝ → ℝ} {dG₀ γ₀ : ℝ → ℝ} {κ : ι → ℝ → ℝ}
    {ν : Option ι → ℝ} {lam β sig R P₀ T₁ P' c : ℝ} (hR : R ≠ 0) (hP₀ : 0 < P₀) (hT₁ : 0 < T₁)
    (hP' : 0 < P') (hForm : ∀ P > 0, dGdξ T₁ P = lam + β * T₁ + sig * log T₁) (hQ₀ : Q T₁ P₀ =
      exp (-henryRaoultError ν γ₀ κ T₁ P₀ / (R * T₁))) (hQ_pos : 0 < Q T₁ P') (hGibbs : ∀ P > 0,
      dGdξ T₁ P = dG₀ T₁ + R * T₁ * log (Q T₁ P) + henryRaoultError ν γ₀ κ T₁ P) :
    let ε := henryRaoultError ν γ₀ κ
    Q T₁ P' = exp (-ε T₁ P' / (R * T₁)) ∧ (Q T₁ P' = c ↔ exp (-ε T₁ P' / (R * T₁)) = c) ∧
    (dGdξ T₁ P' = c ↔ lam + β * T₁ + sig * log T₁ = c) :=
  idealError_eqlines_eps_eq_zero_twoVar hR hP₀ hT₁ hP' hForm hQ₀ hQ_pos hGibbs

private lemma henryRaoultError_hasDerivAt_T {ν : Option ι → ℝ} {γ₀ : ℝ → ℝ} {κ : ι → ℝ → ℝ}
    {dκ : ι → ℝ} {T P : ℝ} (hκ : ∀ i, HasDerivAt (κ i) (dκ i) T) :
    HasDerivAt (fun t ↦ henryRaoultError ν γ₀ κ t P) (∑ i : ι, ν (some i) * dκ i) T := by
  simp_rw [henryRaoultError_apply]
  exact ((hasDerivAt_const T _).fun_add
    (HasDerivAt.fun_sum fun i _ ↦ (hκ i).const_mul _)).congr_deriv (zero_add _)

private lemma henryRaoultError_hasDerivAt_P {ν : Option ι → ℝ} {γ₀ : ℝ → ℝ} {κ : ι → ℝ → ℝ}
    {dγ₀ T P : ℝ} (hγ₀ : HasDerivAt γ₀ dγ₀ P) :
    HasDerivAt (fun p ↦ henryRaoultError ν γ₀ κ T p) (ν none * dγ₀) P := by
  simp_rw [henryRaoultError_apply]
  exact ((hγ₀.const_mul _).fun_add (hasDerivAt_const P _)).congr_deriv (add_zero _)

/-- `Lemma \label{henrys9}` ($\varepsilon \neq 0$): gradient and $dP/dT$ ratio (`\label{henrys9}`,
repaired `eps / (R * T * P)` without spurious `P₀`). -/
theorem henrys9_grad_eps_ne_zero {Q : ℝ → ℝ → ℝ} {γ₀ : ℝ → ℝ} {κ : ι → ℝ → ℝ}
    {ν : Option ι → ℝ} {dκ : ι → ℝ} {dγ₀ eps R P₀ T P : ℝ} (hR : R ≠ 0) (hP₀ : 0 < P₀)
    (hT : 0 < T) (hP : 0 < P) (hQ : ∀ T' > 0, ∀ P' > 0, Q T' P' = (P' / P₀) ^ (eps / (R * T')) *
      exp (-henryRaoultError ν γ₀ κ T' P' / (R * T'))) (hκ : ∀ i, HasDerivAt (κ i) (dκ i) T)
    (hγ₀ : HasDerivAt γ₀ dγ₀ P) : let ε := henryRaoultError ν γ₀ κ
    let dεT := ∑ i : ι, ν (some i) * dκ i; let dεP := ν none * dγ₀
    let factor := (P / P₀) ^ (eps / (R * T)) * exp (-ε T P / (R * T))
    partialFst (uncurry Q) (T, P) =
      (-eps * log (P / P₀) / (R * T ^ 2) + ε T P / (R * T ^ 2) - dεT / (R * T)) * factor ∧
    partialSnd (uncurry Q) (T, P) = (eps / (R * T * P) - dεP / (R * T)) * factor ∧
    partialSnd (uncurry Q) (T, P) / partialFst (uncurry Q) (T, P) =
      (eps * T - P * T * dεP) / (-eps * P * log (P / P₀) + P * ε T P - P * T * dεT) :=
  grad_twoVar_eps_ne_zero_rearranged hR hP₀ hT hP hQ
    (henryRaoultError_hasDerivAt_T hκ) (henryRaoultError_hasDerivAt_P hγ₀)

/-- `Lemma \label{henrys9}` ($\varepsilon = 0$): gradient and $dP/dT$ ratio. -/
theorem henrys9_grad_eps_eq_zero {Q : ℝ → ℝ → ℝ} {γ₀ : ℝ → ℝ} {κ : ι → ℝ → ℝ}
    {ν : Option ι → ℝ} {dκ : ι → ℝ} {dγ₀ R T P : ℝ} (hR : R ≠ 0) (hT : 0 < T)
    (hQ : ∀ T' > 0, ∀ P' : ℝ, Q T' P' = exp (-henryRaoultError ν γ₀ κ T' P' / (R * T')))
    (hκ : ∀ i, HasDerivAt (κ i) (dκ i) T) (hγ₀ : HasDerivAt γ₀ dγ₀ P) :
    let ε := henryRaoultError ν γ₀ κ; let dεT := ∑ i : ι, ν (some i) * dκ i
    let dεP := ν none * dγ₀; partialFst (uncurry Q) (T, P) =
      (ε T P / (R * T ^ 2) - dεT / (R * T)) * exp (-ε T P / (R * T)) ∧
    partialSnd (uncurry Q) (T, P) = (-dεP / (R * T)) * exp (-ε T P / (R * T)) ∧
    partialSnd (uncurry Q) (T, P) / partialFst (uncurry Q) (T, P) =
      (-T * dεP) / (ε T P - T * dεT) :=
  grad_twoVar_eps_eq_zero_rearranged hR hT hQ
    (henryRaoultError_hasDerivAt_T hκ) (henryRaoultError_hasDerivAt_P hγ₀)

/-- `Lemma \label{henrys9}`: maximal reaction rate direction parallel to $\nabla Q$ (`Option ι`). -/
theorem henrys9_maximal_direction_option {ν : Option ι → ℝ} {Q : ℝ → ℝ → ℝ}
    {γ : ℝ → ℝ × ℝ × (Option ι → ℝ)} {Ω : Set (ℝ × ℝ)} {ξ : ℝ → ℝ} {ξ' lam θ : ℝ}
    (hγ : IsFeasiblePath ν Q γ) (hΩ : IsOpen Ω) (hQ_cd : ContDiffOn ℝ 1 (uncurry Q) Ω)
    (hp₀ : ((γ 0).1, (γ 0).2.1) ∈ Ω) (hlam : 0 < lam)
    (hT' : HasDerivWithinAt (fun t ↦ (γ t).1) (lam * cos θ) (Icc 0 1) 0)
    (hP' : HasDerivWithinAt (fun t ↦ (γ t).2.1) (lam * sin θ) (Icc 0 1) 0) (hξ0 : ξ 0 = 0)
    (hξ_eq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, (γ t).2.2 i = (γ 0).2.2 i + ξ t * ν i)
    (hξ' : HasDerivWithinAt ξ ξ' (Icc 0 1) 0) (hν : ν ≠ 0) (hnc : ¬ ∃ k : ℝ, ∀ i,
      (γ 0).2.2 i = k * ν i) (hnorm : 1 < sqrt (partialFst (uncurry Q) ((γ 0).1, (γ 0).2.1) ^ 2 +
      partialSnd (uncurry Q) ((γ 0).1, (γ 0).2.1) ^ 2)) :
    let g := (partialFst (uncurry Q) ((γ 0).1, (γ 0).2.1),
      partialSnd (uncurry Q) ((γ 0).1, (γ 0).2.1))
    let S := (∑ i : Option ι, ν i ^ 2 / (γ 0).2.2 i) -
      (∑ i : Option ι, ν i) ^ 2 / (∑ i : Option ι, (γ 0).2.2 i)
    |ξ'| ≤ lam * sqrt (g.1 ^ 2 + g.2 ^ 2) / (Q (γ 0).1 (γ 0).2.1 * S) ∧ (|ξ'| = lam *
      sqrt (g.1 ^ 2 + g.2 ^ 2) / (Q (γ 0).1 (γ 0).2.1 * S) ↔ (cos θ, sin θ) =
      (sqrt (g.1 ^ 2 + g.2 ^ 2))⁻¹ • g ∨ (cos θ, sin θ) = -((sqrt (g.1 ^ 2 + g.2 ^ 2))⁻¹ • g)) := by
  have hg_ne : (partialFst (uncurry Q) ((γ 0).1, (γ 0).2.1),
      partialSnd (uncurry Q) ((γ 0).1, (γ 0).2.1)) ≠ 0 := by
    intro h0; have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0
    simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2; rw [h1, h2] at hnorm; norm_num at hnorm
  exact maximal_reaction_direction_parallel hγ hΩ hQ_cd hp₀ hlam hT' hP' hξ0 hξ_eq hξ' hν hnc hg_ne

/-- `Lemma \label{henrys9}`: local gradient integral curve for $\nabla Q$ and $dP/dT$ ODE ratio. -/
theorem henrys9_integralCurve_and_ode {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {Q : ℝ → ℝ → ℝ}
    (hQ_cd : ContDiffOn ℝ 2 (uncurry Q) Ω) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Ω) :
    ∃ T P : ℝ → ℝ, T 0 = p₀.1 ∧ P 0 = p₀.2 ∧ ∃ δ > 0, ∀ t ∈ Ioo (-δ) δ, (T t, P t) ∈ Ω ∧
      HasDerivAt T (partialFst (uncurry Q) (T t, P t)) t ∧ HasDerivAt P (partialSnd (uncurry Q)
      (T t, P t)) t ∧ deriv P t / deriv T t = partialSnd (uncurry Q) (T t, P t) /
      partialFst (uncurry Q) (T t, P t) := by
  obtain ⟨T, P, hT0, hP0, δ, hδ, h⟩ := exists_maximalReaction_curve hΩ hQ_cd hp₀
  refine ⟨T, P, hT0, hP0, δ, hδ, fun t ht ↦ ?_⟩
  obtain ⟨hm, hdT, hdP⟩ := h t ht; exact ⟨hm, hdT, hdP, by rw [hdT.deriv, hdP.deriv]⟩

end HenrysLawLemmas

end Papers.arxiv_2209_12363
