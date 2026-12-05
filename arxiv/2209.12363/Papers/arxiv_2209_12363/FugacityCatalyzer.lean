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
public import Papers.arxiv_2209_12363.HenrysLaw

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dilute Solutions with Fugacity and Catalyzer Electrochemistry (`nₑ = 4`)

Formalization of Sections `\label{fug}` (`main.tex` lines 2597–2808) and
`\label{electrochemistry}` (`main.tex` lines 2809–2868) of Tristram de Piro, *Equilibria in
Electrochemistry and Maximal Rates of Reaction* (`arXiv:2209.12363`) under standard Lean axioms.

## Main declarations

* `fugacitySolventError`, `fugacitySoluteError`, `fugacityCombinedError`,
  `fugacitySoluteError_decomp`, `fugacitySolventError_decomp`: fugacity error definitions and
  algebraic decompositions.
* `fugacity3_dynamicEq_iff`, `fugacity5_gibbs`, `fugacity6_equivalences`,
  `fugacity7_vantHoff_eqPath`, `fugacity7_vantHoff_levelSetD`,
  `fugacity7_vantHoff_levelSetD_of_err_zero`, `fugacity8_eqlines_eps_ne_zero`,
  `fugacity8_eqlines_eps_ne_zero_paths`, `fugacity8_eqlines_eps_eq_zero`,
  `fugacity9_grad_eps_ne_zero`, `fugacity9_grad_eps_eq_zero`,
  `fugacity9_maximal_direction_option`, `fugacity9_integralCurve_and_ode`:
  activity quotient `Z` theorems (`\label{fugacity3}`–`\label{fugacity9}`).
* `catalyzer_extentDeriv_cell`, `catalyzer_nernst`, `catalyzer_delta`, `catalyzer_allt`,
  `catalyzer_alltelectrical`, `catalyzer_strategy_synthesis`: four-electron catalyzer cell
  electrochemistry (`\label{efi1}`–`\label{efi4}`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2209_12363

open Real (exp log cos sin sqrt)
open Function (uncurry)

-- ## Section 6: Fugacity and Solvent Interaction

section FugacityDecompAndLemmas

/-- Fugacity-corrected solvent error $\phi_0(T, P) = R T \ln(\gamma_0(T, P)) + \delta_0(P)$
(`Definition \label{catalyzers3}`). -/
noncomputable def fugacitySolventError (γ₀ : ℝ → ℝ → ℝ) (δ₀ : ℝ → ℝ) (R T P : ℝ) : ℝ :=
  R * T * log (γ₀ T P) + δ₀ P

theorem fugacitySolventError_def (γ₀ : ℝ → ℝ → ℝ) (δ₀ : ℝ → ℝ) (R T P : ℝ) :
    fugacitySolventError γ₀ δ₀ R T P = R * T * log (γ₀ T P) + δ₀ P := rfl

@[simp, grind =]
theorem fugacitySolventError_apply (γ₀ : ℝ → ℝ → ℝ) (δ₀ : ℝ → ℝ) (R T P : ℝ) :
    fugacitySolventError γ₀ δ₀ R T P = R * T * log (γ₀ T P) + δ₀ P := rfl

/-- Fugacity-corrected solute error $\psi_i(T, P) = R T \ln(\gamma_i(T, P)) + \kappa_i(T)$
(`Definition \label{catalyzers3}`). -/
noncomputable def fugacitySoluteError {ι : Type*} (γ : ι → ℝ → ℝ → ℝ) (κ : ι → ℝ → ℝ)
    (R : ℝ) (i : ι) (T P : ℝ) : ℝ := R * T * log (γ i T P) + κ i T

theorem fugacitySoluteError_def {ι : Type*} (γ : ι → ℝ → ℝ → ℝ) (κ : ι → ℝ → ℝ)
    (R : ℝ) (i : ι) (T P : ℝ) :
    fugacitySoluteError γ κ R i T P = R * T * log (γ i T P) + κ i T := rfl

@[simp, grind =]
theorem fugacitySoluteError_apply {ι : Type*} (γ : ι → ℝ → ℝ → ℝ) (κ : ι → ℝ → ℝ)
    (R : ℝ) (i : ι) (T P : ℝ) :
    fugacitySoluteError γ κ R i T P = R * T * log (γ i T P) + κ i T := rfl

/-- Combined fugacity error $\varepsilon(T, P) = \nu_0 \phi_0(T, P) + \sum_i \nu_i \psi_i(T, P)$
(`Lemma \label{fugacity5}`). -/
noncomputable def fugacityCombinedError {ι : Type*} [Fintype ι] (ν : Option ι → ℝ) (R : ℝ)
    (γ₀ : ℝ → ℝ → ℝ) (δ₀ : ℝ → ℝ) (γ : ι → ℝ → ℝ → ℝ) (κ : ι → ℝ → ℝ) (T P : ℝ) : ℝ :=
  ν none * fugacitySolventError γ₀ δ₀ R T P + ∑ i : ι, ν (some i) * fugacitySoluteError γ κ R i T P

theorem fugacityCombinedError_def {ι : Type*} [Fintype ι] (ν : Option ι → ℝ) (R : ℝ)
    (γ₀ : ℝ → ℝ → ℝ) (δ₀ : ℝ → ℝ) (γ : ι → ℝ → ℝ → ℝ) (κ : ι → ℝ → ℝ) (T P : ℝ) :
    fugacityCombinedError ν R γ₀ δ₀ γ κ T P =
      ν none * fugacitySolventError γ₀ δ₀ R T P +
        ∑ i : ι, ν (some i) * fugacitySoluteError γ κ R i T P := rfl

@[simp, grind =]
theorem fugacityCombinedError_apply {ι : Type*} [Fintype ι] (ν : Option ι → ℝ) (R : ℝ)
    (γ₀ : ℝ → ℝ → ℝ) (δ₀ : ℝ → ℝ) (γ : ι → ℝ → ℝ → ℝ) (κ : ι → ℝ → ℝ) (T P : ℝ) :
    fugacityCombinedError ν R γ₀ δ₀ γ κ T P =
      ν none * fugacitySolventError γ₀ δ₀ R T P +
        ∑ i : ι, ν (some i) * fugacitySoluteError γ κ R i T P := rfl

/-- Algebraic fugacity solute decomposition (`Definition \label{catalyzers3}`). -/
theorem fugacitySoluteError_decomp {μ μ_g0 μ_std μ_H P_i P₀ k x γ γx_std δ δ_std R T : ℝ}
    (hx : 0 < x) (hγ : 0 < γ) (hγx_std : 0 < γx_std) (hδ : 0 < δ) (hδ_std : 0 < δ_std)
    (hk : 0 < k) (hP₀ : 0 < P₀) (hHenry : P_i = k * x * γ) (hGas : μ = μ_g0 + R * T *
      log (δ * P_i / P₀)) (hHdef : μ_H = μ_g0 + R * T * log (k / P₀)) (hStd : μ_std = μ_H +
      R * T * log γx_std + R * T * log δ_std) :
    let κ := -R * T * log γx_std + R * T * (log δ - log δ_std)
    μ = μ_H + R * T * log (γ * x) + R * T * log δ ∧ μ = μ_std + R * T * log (γ * x) + κ ∧
    κ = μ_H - μ_std + R * T * log δ_std + R * T * log (δ / δ_std) ∧
    (μ_g0 = μ_std → κ = R * T * log (k * δ / P₀)) ∧
    μ = μ_std + R * T * log x + (R * T * log γ + κ) ∧
    μ = μ_std + R * T * log (γ * x / γx_std) + R * T * log (δ / δ_std) := by
  intro κ
  have h1 : μ = μ_H + R * T * log (γ * x) + R * T * log δ := by
    rw [hGas, hHenry, show δ * (k * x * γ) / P₀ = (γ * x) * (k / P₀) * δ by ring,
      Real.log_mul (mul_pos (mul_pos hγ hx) (div_pos hk hP₀)).ne' hδ.ne',
      Real.log_mul (mul_pos hγ hx).ne' (div_pos hk hP₀).ne', hHdef]; ring
  have h2 : μ = μ_std + R * T * log (γ * x) + κ := by linarith
  have h3 : κ = μ_H - μ_std + R * T * log δ_std + R * T * log (δ / δ_std) := by
    rw [Real.log_div hδ.ne' hδ_std.ne']; simp only [κ]; linarith
  have h4 : μ_g0 = μ_std → κ = R * T * log (k * δ / P₀) := fun heq ↦ by
    rw [h3, hHdef, heq, Real.log_div hδ.ne' hδ_std.ne',
      show k * δ / P₀ = (k / P₀) * δ by ring, Real.log_mul (div_pos hk hP₀).ne' hδ.ne']; ring
  have h6 : μ = μ_std + R * T * log (γ * x / γx_std) + R * T * log (δ / δ_std) := by
    rw [Real.log_div (mul_pos hγ hx).ne' hγx_std.ne', Real.log_div hδ.ne' hδ_std.ne', h2]
    simp only [κ]; ring
  exact ⟨h1, h2, h3, h4, by rw [h2, Real.log_mul hγ.ne' hx.ne']; ring, h6⟩

/-- Algebraic fugacity solvent decomposition (`Definition \label{catalyzers3}`). -/
theorem fugacitySolventError_decomp {μ₀ μ_g₀ μ₀_std P₀_vap P₀_star P₀_ref x₀ γ₀ δ_gas σ : ℝ}
    {R T P P' : ℝ} {μ_star : ℝ → ℝ → ℝ} (hx₀ : 0 < x₀) (hγ₀ : 0 < γ₀) (hPs : 0 < P₀_star)
    (hPr : 0 < P₀_ref) (hδg : 0 < δ_gas) (hRaoult : P₀_vap = γ₀ * P₀_star * x₀)
    (hGas : μ₀ = μ_g₀ + R * T * log (δ_gas * P₀_vap / P₀_ref))
    (hStar : μ_star T P₀_star + σ = μ_g₀ + R * T * log (δ_gas * P₀_star / P₀_ref))
    (hSol : μ₀ = μ₀_std + R * T * log (δ_gas * P₀_vap / P₀_ref))
    (hP' : μ_star T P' = μ₀_std - (μ_star T P₀_star - μ_star T P + σ)) :
    let θ := μ_star T P₀_star - μ_star T P + σ; let δ₀ := μ_star T P - μ_star T P'
    μ₀ = μ_star T P + R * T * log (γ₀ * x₀) + θ ∧
    μ_star T P = μ₀_std + R * T * log (δ_gas * P₀_star / P₀_ref) - θ ∧
    μ₀ = μ₀_std + R * T * log (γ₀ * x₀) + δ₀ ∧
    μ₀ = μ₀_std + R * T * log x₀ + (R * T * log γ₀ + δ₀) := by
  intro θ δ₀
  have h1 : μ₀ = μ_star T P₀_star + σ + R * T * log (γ₀ * x₀) := by
    rw [hGas, hRaoult, show δ_gas * (γ₀ * P₀_star * x₀) / P₀_ref =
        (γ₀ * x₀) * (δ_gas * P₀_star / P₀_ref) by ring,
      Real.log_mul (mul_pos hγ₀ hx₀).ne' (div_pos (mul_pos hδg hPs) hPr).ne', hStar]; ring
  have h2 : R * T * log (γ₀ * x₀) =
      R * T * log (δ_gas * P₀_vap / P₀_ref) - R * T * log (δ_gas * P₀_star / P₀_ref) := by
    rw [hRaoult, show δ_gas * (γ₀ * P₀_star * x₀) / P₀_ref =
        (γ₀ * x₀) * (δ_gas * P₀_star / P₀_ref) by ring,
      Real.log_mul (mul_pos hγ₀ hx₀).ne' (div_pos (mul_pos hδg hPs) hPr).ne']; ring
  have h3 : μ₀ = μ₀_std + R * T * log (γ₀ * x₀) + δ₀ := by linarith
  exact ⟨by linarith, by linarith, h3, by rw [h3, Real.log_mul hγ₀.ne' hx₀.ne']; ring⟩

section FugacityLemmas
variable {ι : Type*} [Fintype ι]

/-- `Lemma \label{fugacity3}`: dynamic equilibrium characterization for `Z` on `Option ι`. -/
theorem fugacity3_dynamicEq_iff {ν : Option ι → ℝ} {Z : ℝ → ℝ → ℝ}
    {γ : ℝ → ℝ × ℝ × (Option ι → ℝ)} (hγ : IsFeasiblePath ν Z γ)
    (hnc : ν = 0 ∨ ¬ ∃ k : ℝ, ∀ i, (γ 0).2.2 i = k * ν i) : (IsDynamicEquilibriumPath ν Z γ ↔
      ∃ f > 0, ∀ t ∈ Icc (0 : ℝ) 1, ((γ t).1, (γ t).2.1) ∈ levelSetC Z f) ∧
    ((∃ f > 0, ∀ t ∈ Icc (0 : ℝ) 1, ((γ t).1, (γ t).2.1) ∈ levelSetC Z f) ↔
      ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (fun s ↦ Z (γ s).1 (γ s).2.1) (Icc 0 1) t = 0) :=
  henrys3_dynamicEq_iff hγ hnc

/-- `Lemma \label{fugacity5}`: extent derivative with `Z` and fugacity errors $\phi_0, \psi_i$. -/
theorem fugacity5_gibbs [DecidableEq ι] (G : ℝ × ℝ × (Option ι → ℝ) → ℝ) (ν : Option ι → ℝ)
    (P₀ T P : ℝ) (n₀ μ₀ x : Option ι → ℝ) (γ₀ : ℝ → ℝ → ℝ) (δ₀ : ℝ → ℝ) (γ_sol : ι → ℝ → ℝ → ℝ)
    (κ : ι → ℝ → ℝ) (R ξ : ℝ) (hG : DifferentiableAt ℝ (fun m : Option ι → ℝ ↦ G (T, P, m))
      (fun j ↦ n₀ j + ξ * ν j)) (hG₀ : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
      (fun m : Option ι → ℝ ↦ G (T, P₀, m)) (fun j ↦ n₀ j + t * ν j)) (hμ₀_pot : chemPotential G
      none (T, P, fun j ↦ n₀ j + ξ * ν j) = idealChemPotential (μ₀ none) R T (x none) +
      fugacitySolventError γ₀ δ₀ R T P) (hμ_sol : ∀ i : ι, chemPotential G (some i)
      (T, P, fun j ↦ n₀ j + ξ * ν j) = idealChemPotential (μ₀ (some i)) R T (x (some i)) +
      fugacitySoluteError γ_sol κ R i T P) (hμ₀ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, chemPotential G i
      (T, P₀, fun j ↦ n₀ j + t * ν j) = μ₀ i) (hx : ∀ i, 0 < x i) : extentDeriv G ν T P n₀ ξ =
      stdGibbsChange G ν P₀ T n₀ + R * T * log (activityQuotient x ν) +
        fugacityCombinedError ν R γ₀ δ₀ γ_sol κ T P := by
  let err : Option ι → ℝ → ℝ → ℝ := fun k t p ↦
    Option.elim k (fugacitySolventError γ₀ δ₀ R t p) (fun i ↦ fugacitySoluteError γ_sol κ R i t p)
  have herr : ∑ k : Option ι, ν k * err k T P = fugacityCombinedError ν R γ₀ δ₀ γ_sol κ T P := by
    rw [Fintype.sum_option, fugacityCombinedError_def]; rfl
  rw [← herr]; exact idealError_extentDeriv_eq_twoVar G ν P₀ T P n₀ μ₀ x err R ξ hG hG₀
    (fun k ↦ Option.casesOn k hμ₀_pot hμ_sol) hμ₀ hx

/-- `Lemma \label{fugacity6}`: equilibrium equivalences with `fugacityCombinedError`. -/
theorem fugacity6_equivalences {dGdξ Z E : ℝ → ℝ → ℝ} {dG₀ E₀ δ₀ : ℝ → ℝ} {γ₀ : ℝ → ℝ → ℝ}
    {γ_sol : ι → ℝ → ℝ → ℝ} {κ : ι → ℝ → ℝ} {ν : Option ι → ℝ} {R F T P P₀ : ℝ} (hR : R ≠ 0)
    (hT : T ≠ 0) (hF : F ≠ 0) (hZ_pos : 0 < Z T P) (hZ₀ : Z T P₀ =
      exp (-fugacityCombinedError ν R γ₀ δ₀ γ_sol κ T P₀ / (R * T))) (hGibbs : ∀ P', dGdξ T P' =
      dG₀ T + R * T * log (Z T P') + fugacityCombinedError ν R γ₀ δ₀ γ_sol κ T P') (hEl_P :
      dGdξ T P + 2 * E T P * F = 0) (hEl_P₀ : dGdξ T P₀ + 2 * E₀ T * F = 0) :
    let ε := fugacityCombinedError ν R γ₀ δ₀ γ_sol κ
    (IsChemicalEquilibrium dGdξ T P₀ ↔ dG₀ T = 0) ∧ (IsChemicalEquilibrium dGdξ T P₀ ∧
      IsChemicalEquilibrium dGdξ T P → Z T P = exp (-ε T P / (R * T)) ∧ E T P = E₀ T) ∧
    (Z T P = exp (-ε T P / (R * T)) ∧ IsChemicalEquilibrium dGdξ T P₀ →
      IsChemicalEquilibrium dGdξ T P) ∧
    (IsChemicalEquilibrium dGdξ T P ↔ Z T P = exp ((-dG₀ T - ε T P) / (R * T))) :=
  idealError_equivalences_twoVar hR hT hF two_ne_zero hZ_pos hZ₀ hGibbs hEl_P hEl_P₀

/-- `Lemma \label{fugacity7}` (equilibrium path): van 't Hoff and Gibbs–Helmholtz for `Z`. -/
theorem fugacity7_vantHoff_eqPath {Z : ℝ → ℝ → ℝ} {dG₀ dS₀ dH₀ P δ₀ : ℝ → ℝ} {γ₀ : ℝ → ℝ → ℝ}
    {γ_sol : ι → ℝ → ℝ → ℝ} {κ : ι → ℝ → ℝ} {ν : Option ι → ℝ} {R T₁ T₂ : ℝ} (hR : R ≠ 0)
    (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) (hZ₁ : 0 < Z T₁ (P T₁)) (hZ₂ : 0 < Z T₂ (P T₂)) (hT_ne :
      ∀ T ∈ uIcc T₁ T₂, T ≠ 0) (hdG : ∀ T ∈ uIcc T₁ T₂, HasDerivAt dG₀ (-dS₀ T) T) (hH : ∀ T ∈
      uIcc T₁ T₂, dH₀ T = dG₀ T + T * dS₀ T) (hH_cont : ContinuousOn dH₀ (uIcc T₁ T₂)) (hEq₁ :
      dG₀ T₁ + R * T₁ * log (Z T₁ (P T₁)) + fugacityCombinedError ν R γ₀ δ₀ γ_sol κ T₁ (P T₁) = 0)
    (hEq₂ : dG₀ T₂ + R * T₂ * log (Z T₂ (P T₂)) + fugacityCombinedError ν R γ₀ δ₀ γ_sol κ T₂
      (P T₂) = 0) : let ε := fugacityCombinedError ν R γ₀ δ₀ γ_sol κ
    log (Z T₂ (P T₂) / Z T₁ (P T₁)) = (1 / R) * (∫ T in T₁..T₂, dH₀ T / T ^ 2) +
      (1 / R) * (ε T₁ (P T₁) / T₁ - ε T₂ (P T₂) / T₂) ∧
    dG₀ T₂ / T₂ - dG₀ T₁ / T₁ = -∫ T in T₁..T₂, dH₀ T / T ^ 2 :=
  idealError_vantHoff_eqPath_twoVar hR hT₁ hT₂ hZ₁ hZ₂ hT_ne hdG hH hH_cont hEq₁ hEq₂

/-- `Lemma \label{fugacity7}` on level set $D_c$ (repaired with `- log (Z T₁ P₀)`). -/
theorem fugacity7_vantHoff_levelSetD {dGdξ Z : ℝ → ℝ → ℝ} {dG₀ dS₀ dH₀ δ₀ : ℝ → ℝ}
    {γ₀ : ℝ → ℝ → ℝ} {γ_sol : ι → ℝ → ℝ → ℝ} {κ : ι → ℝ → ℝ} {ν : Option ι → ℝ}
    {c R T₁ P₀ T₂ P : ℝ} (hR : R ≠ 0) (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) (hZ₂ : 0 < Z T₂ P)
    (hT_ne : ∀ T ∈ uIcc T₁ T₂, T ≠ 0) (hdG : ∀ T ∈ uIcc T₁ T₂, HasDerivAt dG₀ (-dS₀ T) T)
    (hH : ∀ T ∈ uIcc T₁ T₂, dH₀ T = dG₀ T + T * dS₀ T) (hH_cont : ContinuousOn dH₀ (uIcc T₁ T₂))
    (hD₁ : (T₁, P₀) ∈ levelSetD dGdξ c) (hD₂ : (T₂, P) ∈ levelSetD dGdξ c) (hZ₀ : Z T₁ P₀ =
      exp (-fugacityCombinedError ν R γ₀ δ₀ γ_sol κ T₁ P₀ / (R * T₁))) (hGibbs₁ : dGdξ T₁ P₀ =
      dG₀ T₁ + R * T₁ * log (Z T₁ P₀) + fugacityCombinedError ν R γ₀ δ₀ γ_sol κ T₁ P₀)
    (hGibbs₂ : dGdξ T₂ P =
      dG₀ T₂ + R * T₂ * log (Z T₂ P) + fugacityCombinedError ν R γ₀ δ₀ γ_sol κ T₂ P) :
    let ε := fugacityCombinedError ν R γ₀ δ₀ γ_sol κ; log (Z T₂ P / Z T₁ P₀) = (1 / R) *
      (∫ T in T₁..T₂, (dH₀ T - c) / T ^ 2) - (ε T₂ P / (R * T₂) - ε T₁ P₀ / (R * T₁)) ∧
    (dG₀ T₂ - dG₀ T₁) / T₂ = -∫ T in T₁..T₂, (dH₀ T - c) / T ^ 2 :=
  idealError_levelSetD_log_ratio_integral_twoVar hR hT₁ hT₂ hZ₂ hT_ne hdG hH hH_cont hD₁ hD₂
    hZ₀ hGibbs₁ hGibbs₂

/-- Specialization of `fugacity7_vantHoff_levelSetD` when `ε(T₁, P₀) = 0`. -/
theorem fugacity7_vantHoff_levelSetD_of_err_zero {dGdξ Z : ℝ → ℝ → ℝ} {dG₀ dS₀ dH₀ δ₀ : ℝ → ℝ}
    {γ₀ : ℝ → ℝ → ℝ} {γ_sol : ι → ℝ → ℝ → ℝ} {κ : ι → ℝ → ℝ} {ν : Option ι → ℝ}
    {c R T₁ P₀ T₂ P : ℝ} (hR : R ≠ 0) (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) (hZ₂ : 0 < Z T₂ P)
    (hT_ne : ∀ T ∈ uIcc T₁ T₂, T ≠ 0) (hdG : ∀ T ∈ uIcc T₁ T₂, HasDerivAt dG₀ (-dS₀ T) T)
    (hH : ∀ T ∈ uIcc T₁ T₂, dH₀ T = dG₀ T + T * dS₀ T) (hH_cont : ContinuousOn dH₀ (uIcc T₁ T₂))
    (hD₁ : (T₁, P₀) ∈ levelSetD dGdξ c) (hD₂ : (T₂, P) ∈ levelSetD dGdξ c) (hZ₀ : Z T₁ P₀ =
      exp (-fugacityCombinedError ν R γ₀ δ₀ γ_sol κ T₁ P₀ / (R * T₁)))
    (hε₀ : fugacityCombinedError ν R γ₀ δ₀ γ_sol κ T₁ P₀ = 0) (hGibbs₁ : dGdξ T₁ P₀ = dG₀ T₁ +
      R * T₁ * log (Z T₁ P₀) + fugacityCombinedError ν R γ₀ δ₀ γ_sol κ T₁ P₀) (hGibbs₂ :
      dGdξ T₂ P = dG₀ T₂ + R * T₂ * log (Z T₂ P) + fugacityCombinedError ν R γ₀ δ₀ γ_sol κ T₂ P) :
    log (Z T₂ P) = (1 / R) * (∫ T in T₁..T₂, (dH₀ T - c) / T ^ 2) -
      fugacityCombinedError ν R γ₀ δ₀ γ_sol κ T₂ P / (R * T₂) :=
  idealError_levelSetD_log_eq_of_err_zero hR hT₁ hT₂ hZ₂ hT_ne hdG hH hH_cont hD₁ hD₂ hZ₀ hε₀
    hGibbs₁ hGibbs₂

/-- `Lemma \label{fugacity8}` ($\varepsilon \neq 0$): equilibrium-line reduction and `Z(T₂, P')`. -/
theorem fugacity8_eqlines_eps_ne_zero {dGdξ Z : ℝ → ℝ → ℝ} {dG₀ dS₀ δ₀ : ℝ → ℝ}
    {γ₀ : ℝ → ℝ → ℝ} {γ_sol : ι → ℝ → ℝ → ℝ} {κ : ι → ℝ → ℝ} {ν : Option ι → ℝ}
    {lam eps β sig dH₀ R P₀ T₁ : ℝ} (hR : R ≠ 0) (hP₀ : 0 < P₀) (hT₁ : 0 < T₁) (hForm : ∀ T > 0,
      ∀ P > 0, dGdξ T P = lam + eps * log P + β * T + sig * log T) (hZ₀ : ∀ T > 0, Z T P₀ =
      exp (-fugacityCombinedError ν R γ₀ δ₀ γ_sol κ T P₀ / (R * T))) (hZ_pos : ∀ T > 0, ∀ P > 0,
      0 < Z T P) (hGibbs : ∀ T > 0, ∀ P > 0, dGdξ T P = dG₀ T + R * T * log (Z T P) +
      fugacityCombinedError ν R γ₀ δ₀ γ_sol κ T P) (hdG : ∀ T > 0, HasDerivAt dG₀ (-dS₀ T) T)
    (hH : ∀ T > 0, dH₀ = dG₀ T + T * dS₀ T) : sig = 0 ∧ lam + eps * log P₀ = dH₀ ∧
    β = (dG₀ T₁ - dH₀) / T₁ ∧ (∀ T₂ > 0, ∀ P' > 0, Z T₂ P' =
      exp ((eps * log (P' / P₀) - fugacityCombinedError ν R γ₀ δ₀ γ_sol κ T₂ P') / (R * T₂))) :=
  idealError_eqlines_eps_ne_zero_twoVar hR hP₀ hT₁ hForm hZ₀ hZ_pos hGibbs hdG hH

/-- `Lemma \label{fugacity8}` ($\varepsilon \neq 0$, repaired `/(R * T₁)`): equilibrium paths. -/
theorem fugacity8_eqlines_eps_ne_zero_paths {dGdξ Z : ℝ → ℝ → ℝ} {δ₀ : ℝ → ℝ} {γ₀ : ℝ → ℝ → ℝ}
    {γ_sol : ι → ℝ → ℝ → ℝ} {κ : ι → ℝ → ℝ} {ν : Option ι → ℝ} {lam eps β R P₀ T₁ P' c : ℝ}
    (hP₀ : 0 < P₀) (hP' : 0 < P') (hZ : Z T₁ P' =
      exp ((eps * log (P' / P₀) - fugacityCombinedError ν R γ₀ δ₀ γ_sol κ T₁ P') / (R * T₁)))
    (hdGdξ : dGdξ T₁ P' = lam + eps * log P' + β * T₁) : (Z T₁ P' = c ↔ (P' / P₀) ^
      (eps / (R * T₁)) = c * exp (fugacityCombinedError ν R γ₀ δ₀ γ_sol κ T₁ P' / (R * T₁))) ∧
    (dGdξ T₁ P' = c ↔ lam + eps * log P' + β * T₁ = c) :=
  idealError_eqlines_eps_ne_zero_paths_twoVar hP₀ hP' hZ hdGdξ

/-- `Lemma \label{fugacity8}` ($\varepsilon = 0$, repaired with `sig * log T₁`). -/
theorem fugacity8_eqlines_eps_eq_zero {dGdξ Z : ℝ → ℝ → ℝ} {dG₀ δ₀ : ℝ → ℝ} {γ₀ : ℝ → ℝ → ℝ}
    {γ_sol : ι → ℝ → ℝ → ℝ} {κ : ι → ℝ → ℝ} {ν : Option ι → ℝ} {lam β sig R P₀ T₁ P' c : ℝ}
    (hR : R ≠ 0) (hP₀ : 0 < P₀) (hT₁ : 0 < T₁) (hP' : 0 < P') (hForm : ∀ P > 0,
      dGdξ T₁ P = lam + β * T₁ + sig * log T₁) (hZ₀ : Z T₁ P₀ =
      exp (-fugacityCombinedError ν R γ₀ δ₀ γ_sol κ T₁ P₀ / (R * T₁))) (hZ_pos : 0 < Z T₁ P')
    (hGibbs : ∀ P > 0, dGdξ T₁ P = dG₀ T₁ + R * T₁ * log (Z T₁ P) +
      fugacityCombinedError ν R γ₀ δ₀ γ_sol κ T₁ P) :
    let ε := fugacityCombinedError ν R γ₀ δ₀ γ_sol κ
    Z T₁ P' = exp (-ε T₁ P' / (R * T₁)) ∧ (Z T₁ P' = c ↔ exp (-ε T₁ P' / (R * T₁)) = c) ∧
    (dGdξ T₁ P' = c ↔ lam + β * T₁ + sig * log T₁ = c) :=
  idealError_eqlines_eps_eq_zero_twoVar hR hP₀ hT₁ hP' hForm hZ₀ hZ_pos hGibbs

/-- `Lemma \label{fugacity9}` ($\varepsilon \neq 0$): gradient of `Z` and $dP/dT$ ratio (repaired
`eps / (R * T * P)` without spurious `P₀`). -/
theorem fugacity9_grad_eps_ne_zero {Z : ℝ → ℝ → ℝ} {δ₀ : ℝ → ℝ} {γ₀ : ℝ → ℝ → ℝ}
    {γ_sol : ι → ℝ → ℝ → ℝ} {κ : ι → ℝ → ℝ} {ν : Option ι → ℝ} {eps R P₀ T P dεT dεP : ℝ}
    (hR : R ≠ 0) (hP₀ : 0 < P₀) (hT : 0 < T) (hP : 0 < P) (hZ : ∀ T' > 0, ∀ P' > 0, Z T' P' =
      (P' / P₀) ^ (eps / (R * T')) * exp (-fugacityCombinedError ν R γ₀ δ₀ γ_sol κ T' P' /
        (R * T'))) (hεT : HasDerivAt (fun t ↦ fugacityCombinedError ν R γ₀ δ₀ γ_sol κ t P) dεT T)
    (hεP : HasDerivAt (fun p ↦ fugacityCombinedError ν R γ₀ δ₀ γ_sol κ T p) dεP P) :
    let ε := fugacityCombinedError ν R γ₀ δ₀ γ_sol κ
    let factor := (P / P₀) ^ (eps / (R * T)) * exp (-ε T P / (R * T))
    partialFst (uncurry Z) (T, P) =
      (-eps * log (P / P₀) / (R * T ^ 2) + ε T P / (R * T ^ 2) - dεT / (R * T)) * factor ∧
    partialSnd (uncurry Z) (T, P) = (eps / (R * T * P) - dεP / (R * T)) * factor ∧
    partialSnd (uncurry Z) (T, P) / partialFst (uncurry Z) (T, P) =
      (eps * T - P * T * dεP) / (-eps * P * log (P / P₀) + P * ε T P - P * T * dεT) :=
  grad_twoVar_eps_ne_zero_rearranged hR hP₀ hT hP hZ hεT hεP

/-- `Lemma \label{fugacity9}` ($\varepsilon = 0$): gradient of `Z` and $dP/dT$ ratio. -/
theorem fugacity9_grad_eps_eq_zero {Z : ℝ → ℝ → ℝ} {δ₀ : ℝ → ℝ} {γ₀ : ℝ → ℝ → ℝ}
    {γ_sol : ι → ℝ → ℝ → ℝ} {κ : ι → ℝ → ℝ} {ν : Option ι → ℝ} {R T P dεT dεP : ℝ} (hR : R ≠ 0)
    (hT : 0 < T) (hZ : ∀ T' > 0, ∀ P' : ℝ,
      Z T' P' = exp (-fugacityCombinedError ν R γ₀ δ₀ γ_sol κ T' P' / (R * T')))
    (hεT : HasDerivAt (fun t ↦ fugacityCombinedError ν R γ₀ δ₀ γ_sol κ t P) dεT T)
    (hεP : HasDerivAt (fun p ↦ fugacityCombinedError ν R γ₀ δ₀ γ_sol κ T p) dεP P) :
    let ε := fugacityCombinedError ν R γ₀ δ₀ γ_sol κ; partialFst (uncurry Z) (T, P) =
      (ε T P / (R * T ^ 2) - dεT / (R * T)) * exp (-ε T P / (R * T)) ∧
    partialSnd (uncurry Z) (T, P) = (-dεP / (R * T)) * exp (-ε T P / (R * T)) ∧
    partialSnd (uncurry Z) (T, P) / partialFst (uncurry Z) (T, P) =
      (-T * dεP) / (ε T P - T * dεT) :=
  grad_twoVar_eps_eq_zero_rearranged hR hT hZ hεT hεP

/-- `Lemma \label{fugacity9}`: maximal reaction rate direction parallel to $\nabla Z$. -/
theorem fugacity9_maximal_direction_option {ν : Option ι → ℝ} {Z : ℝ → ℝ → ℝ}
    {γ : ℝ → ℝ × ℝ × (Option ι → ℝ)} {Ω : Set (ℝ × ℝ)} {ξ : ℝ → ℝ} {ξ' lam θ : ℝ}
    (hγ : IsFeasiblePath ν Z γ) (hΩ : IsOpen Ω) (hZ_cd : ContDiffOn ℝ 1 (uncurry Z) Ω)
    (hp₀ : ((γ 0).1, (γ 0).2.1) ∈ Ω) (hlam : 0 < lam)
    (hT' : HasDerivWithinAt (fun t ↦ (γ t).1) (lam * cos θ) (Icc 0 1) 0)
    (hP' : HasDerivWithinAt (fun t ↦ (γ t).2.1) (lam * sin θ) (Icc 0 1) 0) (hξ0 : ξ 0 = 0)
    (hξ_eq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, (γ t).2.2 i = (γ 0).2.2 i + ξ t * ν i)
    (hξ' : HasDerivWithinAt ξ ξ' (Icc 0 1) 0) (hν : ν ≠ 0) (hnc : ¬ ∃ k : ℝ, ∀ i,
      (γ 0).2.2 i = k * ν i) (hnorm : 1 < sqrt (partialFst (uncurry Z) ((γ 0).1, (γ 0).2.1) ^ 2 +
      partialSnd (uncurry Z) ((γ 0).1, (γ 0).2.1) ^ 2)) :
    let g := (partialFst (uncurry Z) ((γ 0).1, (γ 0).2.1),
      partialSnd (uncurry Z) ((γ 0).1, (γ 0).2.1))
    let S := (∑ i : Option ι, ν i ^ 2 / (γ 0).2.2 i) -
      (∑ i : Option ι, ν i) ^ 2 / (∑ i : Option ι, (γ 0).2.2 i)
    |ξ'| ≤ lam * sqrt (g.1 ^ 2 + g.2 ^ 2) / (Z (γ 0).1 (γ 0).2.1 * S) ∧ (|ξ'| = lam *
      sqrt (g.1 ^ 2 + g.2 ^ 2) / (Z (γ 0).1 (γ 0).2.1 * S) ↔ (cos θ, sin θ) =
      (sqrt (g.1 ^ 2 + g.2 ^ 2))⁻¹ • g ∨ (cos θ, sin θ) = -((sqrt (g.1 ^ 2 + g.2 ^ 2))⁻¹ • g)) :=
  henrys9_maximal_direction_option hγ hΩ hZ_cd hp₀ hlam hT' hP' hξ0 hξ_eq hξ' hν hnc hnorm

/-- `Lemma \label{fugacity9}`: local gradient integral curve for $\nabla Z$ and $dP/dT$ ODE. -/
theorem fugacity9_integralCurve_and_ode {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {Z : ℝ → ℝ → ℝ}
    (hZ_cd : ContDiffOn ℝ 2 (uncurry Z) Ω) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Ω) :
    ∃ T P : ℝ → ℝ, T 0 = p₀.1 ∧ P 0 = p₀.2 ∧ ∃ δ > 0, ∀ t ∈ Ioo (-δ) δ, (T t, P t) ∈ Ω ∧
      HasDerivAt T (partialFst (uncurry Z) (T t, P t)) t ∧ HasDerivAt P (partialSnd (uncurry Z)
      (T t, P t)) t ∧ deriv P t / deriv T t = partialSnd (uncurry Z) (T t, P t) /
      partialFst (uncurry Z) (T t, P t) :=
  henrys9_integralCurve_and_ode hΩ hZ_cd hp₀

end FugacityLemmas

end FugacityDecompAndLemmas

-- ## Section 7: Catalyzer Electrochemistry (`nₑ = 4`)

section CatalyzerElectrochemistry

private lemma four_ne_zero : (4 : ℝ) ≠ 0 := by norm_num

/-- Four-electron catalyzer cell decomposition of $(\partial G / \partial \xi)_{T,P}$ using
`electrochemInternalEnergy` and uncharged species `Option ι` (including interacting solvent). -/
theorem catalyzer_extentDeriv_cell {ι' ι : Type*} [Fintype ι'] [Fintype ι] [DecidableEq ι']
    [DecidableEq ι] (Uchem V S : ℝ × ℝ × (ι' ⊕ Option ι → ℝ) → ℝ) (φ : ι' → ℝ)
    (F : ℝ) (z : ι' → ℝ) (ν : ι' ⊕ Option ι → ℝ) (T P : ℝ) (n₀ : ι' ⊕ Option ι → ℝ)
    (ξ : ℝ) (eL eR : ι') (hne : eL ≠ eR)
    (hG : DifferentiableAt ℝ (fun m ↦ gibbsEnergy Uchem V S (T, P, m)) (fun k ↦ n₀ k + ξ * ν k))
    (hzL : z eL = -1) (hzR : z eR = -1) (hνL : ν (Sum.inl eL) = 4) (hνR : ν (Sum.inl eR) = -4)
    (hν0 : ∀ j, j ≠ eL → j ≠ eR → ν (Sum.inl j) = 0)
    (heChem : chemPotential (gibbsEnergy Uchem V S) (Sum.inl eL) (T, P, fun k ↦ n₀ k + ξ * ν k) =
      chemPotential (gibbsEnergy Uchem V S) (Sum.inl eR) (T, P, fun k ↦ n₀ k + ξ * ν k)) :
    extentDeriv (gibbsEnergy (electrochemInternalEnergy Uchem φ F z) V S) ν T P n₀ ξ =
      (∑ k : Option ι, ν (Sum.inr k) *
        chemPotential (gibbsEnergy Uchem V S) (Sum.inr k) (T, P, fun j ↦ n₀ j + ξ * ν j)) +
      4 * (φ eR - φ eL) * F :=
  extentDeriv_electrochem_cell Uchem V S φ F z ν T P n₀ ξ eL eR hne 4 hG hzL hzR hνL hνR hν0 heChem

/-- `Lemma \label{efi1}`: Nernst equation for 4-electron catalyzers. -/
theorem catalyzer_nernst {dG_chem Z E ε : ℝ → ℝ → ℝ} {dG₀ E₀ : ℝ → ℝ} {R F T P P₀ : ℝ}
    (hR : R ≠ 0) (hT : T ≠ 0) (hF : F ≠ 0) (hZ₀ : Z T P₀ = exp (-ε T P₀ / (R * T)))
    (hEl_P : dG_chem T P + 4 * E T P * F = 0) (hEl_P₀ : dG_chem T P₀ + 4 * E₀ T * F = 0)
    (hGibbs : dG_chem T P = dG₀ T + R * T * log (Z T P) + ε T P)
    (hGibbs₀ : dG_chem T P₀ = dG₀ T + R * T * log (Z T P₀) + ε T P₀) :
    E T P - E₀ T = -(R * T * log (Z T P)) / (4 * F) - ε T P / (4 * F) :=
  idealError_nernst_general hR hT four_ne_zero hF hZ₀ hEl_P hEl_P₀ hGibbs hGibbs₀

/-- `Lemma \label{efi2}`: $\Delta G^\circ = 4 F (E - E^\circ)$ at joint equilibrium. -/
theorem catalyzer_delta {dG_chem Z E ε : ℝ → ℝ → ℝ} {dG₀ E₀ : ℝ → ℝ} {R F T P P₀ : ℝ}
    (hR : R ≠ 0) (hT : T ≠ 0) (hF : F ≠ 0) (hZ₀ : Z T P₀ = exp (-ε T P₀ / (R * T)))
    (hEl_P : dG_chem T P + 4 * E T P * F = 0) (hEl_P₀ : dG_chem T P₀ + 4 * E₀ T * F = 0)
    (hGibbs : dG_chem T P = dG₀ T + R * T * log (Z T P) + ε T P)
    (hGibbs₀ : dG_chem T P₀ = dG₀ T + R * T * log (Z T P₀) + ε T P₀)
    (hChem : IsChemicalEquilibrium dG_chem T P) : dG₀ T = 4 * F * (E T P - E₀ T) :=
  idealError_stdGibbsChange_eq_nernst_diff hR hT four_ne_zero hF hZ₀ hEl_P hEl_P₀ hGibbs hGibbs₀
    hChem

/-- `Lemma \label{efi3}`: when $\varepsilon = 0$, total extent derivative equality holds iff
$E(T_1, P_1) = E(T_1, P_1^\circ) = E^\circ(T_1)$. -/
theorem catalyzer_allt {dGdξ dG_chem E : ℝ → ℝ → ℝ} {E₀ : ℝ → ℝ}
    {lam β sig F T₁ P₁ P₀ : ℝ} (hF : F ≠ 0) (hP₁ : 0 < P₁) (hP₀ : 0 < P₀)
    (hForm : ∀ P > 0, dG_chem T₁ P = lam + β * T₁ + sig * log T₁)
    (hEl_P : dGdξ T₁ P₁ = dG_chem T₁ P₁ + 4 * E T₁ P₁ * F)
    (hEl_P₀ : dGdξ T₁ P₀ = dG_chem T₁ P₀ + 4 * E T₁ P₀ * F) (hE₀ : E T₁ P₀ = E₀ T₁) :
    dGdξ T₁ P₁ = dGdξ T₁ P₀ ↔ E T₁ P₁ = E T₁ P₀ ∧ E T₁ P₀ = E₀ T₁ := by
  have h1 := extentDeriv_eq_iff_potential_eq_of_ne_zero (E₀ := fun _ ↦ E T₁ P₀) four_ne_zero hF
    ((hForm P₁ hP₁).trans (hForm P₀ hP₀).symm) hEl_P hEl_P₀
  exact ⟨fun h ↦ ⟨h1.mp h, hE₀⟩, fun ⟨h, _⟩ ↦ h1.mpr h⟩

/-- `Lemma \label{efi4}`: general 4-electron electrochemical potential difference relation. -/
theorem catalyzer_alltelectrical {dGdξ dG_chem Z E ε : ℝ → ℝ → ℝ} {dG₀ E₀ : ℝ → ℝ}
    {R F T₁ P₁ P₀ : ℝ} (hR : R ≠ 0) (hT₁ : 0 < T₁) (hZ₀ : Z T₁ P₀ = exp (-ε T₁ P₀ / (R * T₁)))
    (hEl_P : dGdξ T₁ P₁ = dG_chem T₁ P₁ + 4 * E T₁ P₁ * F)
    (hEl_P₀ : dGdξ T₁ P₀ = dG_chem T₁ P₀ + 4 * E₀ T₁ * F)
    (hGibbs : dG_chem T₁ P₁ = dG₀ T₁ + R * T₁ * log (Z T₁ P₁) + ε T₁ P₁)
    (hGibbs₀ : dG_chem T₁ P₀ = dG₀ T₁ + R * T₁ * log (Z T₁ P₀) + ε T₁ P₀) :
    4 * F * (E T₁ P₁ - E₀ T₁) =
      dGdξ T₁ P₁ - dGdξ T₁ P₀ - R * T₁ * log (Z T₁ P₁) - ε T₁ P₁ :=
  idealError_electrochem_potential_diff hR hT₁.ne' hZ₀ hEl_P hEl_P₀ hGibbs hGibbs₀

/-- `Remark \label{strategy}`: combined determination of $(\partial G/\partial \xi)_{T_1, P_1} -
(\partial G/\partial \xi)_{T_1, P_1^\circ}$ along a dynamic equilibrium path `Z(T₁, P₁) = c` and
via the `Z(T₁, P₁)` formula with `fugacityCombinedError`. -/
theorem catalyzer_strategy_synthesis {ι : Type*} [Fintype ι] {dGdξ dG_chem Z E : ℝ → ℝ → ℝ}
    {dG₀ E₀ δ₀ : ℝ → ℝ} {γ₀ : ℝ → ℝ → ℝ} {γ_sol : ι → ℝ → ℝ → ℝ} {κ : ι → ℝ → ℝ}
    {ν : Option ι → ℝ} {R F T₁ P₁ P₀ eps c : ℝ} (hR : R ≠ 0) (hT₁ : 0 < T₁)
    (hZ₀ : Z T₁ P₀ = exp (-fugacityCombinedError ν R γ₀ δ₀ γ_sol κ T₁ P₀ / (R * T₁)))
    (hEl_P : dGdξ T₁ P₁ = dG_chem T₁ P₁ + 4 * E T₁ P₁ * F)
    (hEl_P₀ : dGdξ T₁ P₀ = dG_chem T₁ P₀ + 4 * E₀ T₁ * F) (hGibbs : dG_chem T₁ P₁ =
      dG₀ T₁ + R * T₁ * log (Z T₁ P₁) + fugacityCombinedError ν R γ₀ δ₀ γ_sol κ T₁ P₁)
    (hGibbs₀ : dG_chem T₁ P₀ =
      dG₀ T₁ + R * T₁ * log (Z T₁ P₀) + fugacityCombinedError ν R γ₀ δ₀ γ_sol κ T₁ P₀)
    (hDyn : Z T₁ P₁ = c) (hZ_form : Z T₁ P₁ =
      exp ((eps * log (P₁ / P₀) - fugacityCombinedError ν R γ₀ δ₀ γ_sol κ T₁ P₁) / (R * T₁))) :
    let ε := fugacityCombinedError ν R γ₀ δ₀ γ_sol κ
    dGdξ T₁ P₁ - dGdξ T₁ P₀ = 4 * F * (E T₁ P₁ - E₀ T₁) + R * T₁ * log c + ε T₁ P₁ ∧
    dGdξ T₁ P₁ - dGdξ T₁ P₀ = 4 * F * (E T₁ P₁ - E₀ T₁) + eps * log (P₁ / P₀) := by
  intro ε; have hdiff := catalyzer_alltelectrical hR hT₁ hZ₀ hEl_P hEl_P₀ hGibbs hGibbs₀
  refine ⟨by rw [← hDyn]; linarith, ?_⟩
  rw [hZ_form, Real.log_exp, mul_div_cancel₀ _ (mul_ne_zero hR hT₁.ne')] at hdiff; linarith

end CatalyzerElectrochemistry

end Papers.arxiv_2209_12363
