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

public import Papers.arxiv_2209_12363.Defs
public import Papers.arxiv_2209_12363.IdealThermo
public import Papers.arxiv_2209_12363.Paths
public import Papers.arxiv_2209_12363.IdealErrorAndRates

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dilute Solutions Without and With Solvent Interaction

Formalization of Section `\label{errorterms2}` (`\label{proofs}`,
`main.tex` lines 2069–2370) of Tristram de Piro, *Equilibria in Electrochemistry and Maximal Rates
of Reaction* (`arXiv:2209.12363`) under standard Lean axioms.

## Main declarations

* `diluteNoInteract_nernst`, `diluteNoInteract_gibbs`, `diluteNoInteract_gibbs_option`,
  `diluteNoInteract_delta`, `diluteNoInteract_equivalences`, `diluteNoInteract_stdPressure_one`,
  `diluteNoInteract_vantHoff_eqPath`, `diluteNoInteract_vantHoff_const_enthalpy`,
  `diluteNoInteract_levelSetD`, `diluteNoInteract_levelSetD_const_enthalpy`,
  `diluteNoInteract_eqlines_eps_ne_zero`, `diluteNoInteract_eqlines_eps_ne_zero_paths`,
  `diluteNoInteract_eqlines_eps_eq_zero`: non-interacting solvent results.
* `activityQuotient_option`, `diluteInteract_extentDeriv_eq`, `diluteInteract_equivalences`:
  interacting-solvent `Option ι` lifting.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2209_12363

open Real (exp log)

private lemma integral_const_div_sq' {c T₁ T₂ : ℝ} (hT : ∀ T ∈ uIcc T₁ T₂, T ≠ 0) :
    (∫ T in T₁..T₂, c / T ^ 2) = c * (1 / T₁ - 1 / T₂) := by
  have hi : IntervalIntegrable (fun T : ℝ ↦ c / T ^ 2) volume T₁ T₂ := (continuousOn_const.div
    (continuousOn_id.pow 2) fun T ht ↦ pow_ne_zero 2 (hT T ht)).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun T ↦ -c * T⁻¹) (fun T ht ↦
    (((hasDerivAt_id' T).fun_inv (hT T ht)).const_mul (-c)).congr_deriv
      (by field_simp [hT T ht])) hi]; ring

-- ## Section 4: Dilute Solutions

section DiluteNoInteractionProofs

/-- Modified Nernst equation for non-interacting solvent. -/
theorem diluteNoInteract_nernst {dG_chem Q E a₀ : ℝ → ℝ → ℝ} {dG₀ E₀ : ℝ → ℝ}
    {R F T P P₀ : ℝ} (hF : F ≠ 0) (hQ : 0 < Q T P) (ha₀ : 0 < a₀ T P) (ha₀₀ : 0 < a₀ T P₀)
    (hQ₀ : Q T P₀ = 1) (hEl_P : dG_chem T P + 2 * E T P * F = 0)
    (hEl_P₀ : dG_chem T P₀ + 2 * E₀ T * F = 0) (hGibbs : dG_chem T P = dG₀ T + R * T *
      log (Q T P / a₀ T P)) (hGibbs₀ : dG_chem T P₀ = dG₀ T + R * T * log (Q T P₀ / a₀ T P₀)) :
    E T P - E₀ T = -(R * T * log (Q T P)) / (2 * F) + R * T * log (a₀ T P / a₀ T P₀) / (2 * F) := by
  have hG : dG_chem T P = dG₀ T + R * T * log (Q T P) + (-R * T * log (a₀ T P)) := by
    rw [hGibbs, Real.log_div hQ.ne' ha₀.ne']; ring
  have hG₀ : dG_chem T P₀ = dG₀ T + (-R * T * log (a₀ T P₀)) := by
    rw [hGibbs₀, hQ₀, Real.log_div one_ne_zero ha₀₀.ne', Real.log_one]; ring
  rw [nernst_general (ε := fun t p ↦ -R * t * log (a₀ t p)) two_ne_zero hF hEl_P hEl_P₀ hG hG₀,
    Real.log_div ha₀.ne' ha₀₀.ne']; ring

/-- Modified Gibbs extent derivative for non-interacting solvent. -/
theorem diluteNoInteract_gibbs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ℝ × ℝ × (ι → ℝ) → ℝ) (ν : ι → ℝ) (P₀ T P : ℝ) (n₀ μ₀ a : ι → ℝ) (a₀ R ξ : ℝ)
    (hG : DifferentiableAt ℝ (fun m : ι → ℝ ↦ G (T, P, m)) (fun j ↦ n₀ j + ξ * ν j))
    (hG₀ : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun m : ι → ℝ ↦ G (T, P₀, m))
      (fun j ↦ n₀ j + t * ν j)) (hμ : ∀ i, chemPotential G i (T, P, fun j ↦ n₀ j + ξ * ν j) =
      idealChemPotential (μ₀ i) R T (a i)) (hμ₀ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, chemPotential G i
      (T, P₀, fun j ↦ n₀ j + t * ν j) = μ₀ i) (ha : ∀ i, 0 < a i) (ha₀ : 0 < a₀) :
    extentDeriv G ν T P n₀ ξ =
      stdGibbsChange G ν P₀ T n₀ + R * T * log (solventActivityQuotient a₀ a ν / a₀) := by
  rw [solventActivityQuotient_def, mul_div_cancel_left₀ _ ha₀.ne']
  exact extentDeriv_eq_stdGibbsChange_add_log G ν P₀ T P n₀ μ₀ a R ξ hG hG₀ hμ hμ₀ ha

/-- Modified Gibbs extent derivative on `Option ι` (`ν none = 0`). -/
theorem diluteNoInteract_gibbs_option {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ℝ × ℝ × (Option ι → ℝ) → ℝ) (ν : Option ι → ℝ) (P₀ T P : ℝ) (n₀ μ₀ a : Option ι → ℝ)
    (R ξ : ℝ) (hν₀ : ν none = 0) (hG : DifferentiableAt ℝ (fun m : Option ι → ℝ ↦ G (T, P, m))
      (fun j ↦ n₀ j + ξ * ν j)) (hG₀ : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
      (fun m : Option ι → ℝ ↦ G (T, P₀, m)) (fun j ↦ n₀ j + t * ν j)) (hμ : ∀ i, chemPotential G i
      (T, P, fun j ↦ n₀ j + ξ * ν j) = idealChemPotential (μ₀ i) R T (a i)) (hμ₀ : ∀ t ∈
      Icc (0 : ℝ) 1, ∀ i, chemPotential G i (T, P₀, fun j ↦ n₀ j + t * ν j) = μ₀ i)
    (ha : ∀ i, 0 < a i) : extentDeriv G ν T P n₀ ξ = stdGibbsChange G ν P₀ T n₀ +
      R * T * log (solventActivityQuotient (a none) (fun i ↦ a (some i))
        (fun i ↦ ν (some i)) / a none) := by
  rw [solventActivityQuotient_def, mul_div_cancel_left₀ _ (ha none).ne',
    extentDeriv_eq_stdGibbsChange_add_log G ν P₀ T P n₀ μ₀ a R ξ hG hG₀ hμ hμ₀ ha]
  congr 2; rw [activityQuotient_def, Fintype.prod_option, hν₀, Real.rpow_zero, one_mul]; rfl

/-- Modified $\Delta G^\circ = 2 F (E - E^\circ) + R T \ln(a_0(T, P^\circ))$. -/
theorem diluteNoInteract_delta {dG_chem Q E a₀ : ℝ → ℝ → ℝ} {dG₀ E₀ : ℝ → ℝ}
    {R F T P P₀ : ℝ} (hF : F ≠ 0) (hQ : 0 < Q T P) (ha₀ : 0 < a₀ T P) (ha₀₀ : 0 < a₀ T P₀)
    (hQ₀ : Q T P₀ = 1) (hEl_P : dG_chem T P + 2 * E T P * F = 0) (hEl_P₀ : dG_chem T P₀ +
      2 * E₀ T * F = 0) (hGibbs : dG_chem T P = dG₀ T + R * T * log (Q T P / a₀ T P))
    (hGibbs₀ : dG_chem T P₀ = dG₀ T + R * T * log (Q T P₀ / a₀ T P₀))
    (hChem : IsChemicalEquilibrium dG_chem T P) :
    dG₀ T = 2 * F * (E T P - E₀ T) + R * T * log (a₀ T P₀) := by
  have hN := diluteNoInteract_nernst hF hQ ha₀ ha₀₀ hQ₀ hEl_P hEl_P₀ hGibbs hGibbs₀
  rw [isChemicalEquilibrium_def, hGibbs, Real.log_div hQ.ne' ha₀.ne'] at hChem
  rw [hN, Real.log_div ha₀.ne' ha₀₀.ne']; field_simp [hF]; linarith

/-- Modified equilibrium equivalences for non-interacting solvent. -/
theorem diluteNoInteract_equivalences {dG_chem Q E a₀ : ℝ → ℝ → ℝ} {dG₀ E₀ : ℝ → ℝ}
    {R F T P P₀ : ℝ} (hR : R ≠ 0) (hT : T ≠ 0) (hF : F ≠ 0) (hQ : 0 < Q T P)
    (ha₀ : 0 < a₀ T P) (ha₀₀ : 0 < a₀ T P₀) (hQ₀ : Q T P₀ = 1)
    (hGibbs : ∀ P', 0 < a₀ T P' → dG_chem T P' = dG₀ T + R * T * log (Q T P' / a₀ T P'))
    (hEl_P : dG_chem T P + 2 * E T P * F = 0) (hEl_P₀ : dG_chem T P₀ + 2 * E₀ T * F = 0) :
    (IsChemicalEquilibrium dG_chem T P₀ ↔ dG₀ T = R * T * log (a₀ T P₀)) ∧
    (IsChemicalEquilibrium dG_chem T P₀ ∧ IsChemicalEquilibrium dG_chem T P →
      Q T P = a₀ T P / a₀ T P₀ ∧ E T P = E₀ T) ∧ (Q T P = a₀ T P / a₀ T P₀ ∧
      IsChemicalEquilibrium dG_chem T P₀ → IsChemicalEquilibrium dG_chem T P) ∧
    (IsChemicalEquilibrium dG_chem T P ↔ Q T P = a₀ T P * exp (-dG₀ T / (R * T))) := by
  have hRT := mul_ne_zero hR hT
  have hG₀ : dG_chem T P₀ = dG₀ T - R * T * log (a₀ T P₀) := by
    rw [hGibbs P₀ ha₀₀, hQ₀, Real.log_div one_ne_zero ha₀₀.ne', Real.log_one, zero_sub]; ring
  have hG : dG_chem T P = dG₀ T + R * T * log (Q T P) - R * T * log (a₀ T P) := by
    rw [hGibbs P ha₀, Real.log_div hQ.ne' ha₀.ne']; ring
  refine ⟨by rw [isChemicalEquilibrium_def, hG₀, sub_eq_zero], ?_, ?_, ?_⟩
  · rintro ⟨hP₀, hP⟩; rw [isChemicalEquilibrium_def, hG₀, sub_eq_zero] at hP₀
    rw [isChemicalEquilibrium_def, hG, hP₀] at hP
    have hlog : log (Q T P) = log (a₀ T P / a₀ T P₀) := by
      rw [Real.log_div ha₀.ne' ha₀₀.ne']
      exact mul_left_cancel₀ hRT (by linarith : R * T * log (Q T P) = R * T * (log (a₀ T P) -
        log (a₀ T P₀)))
    have hQ_eq := Real.log_injOn_pos hQ (div_pos ha₀ ha₀₀) hlog
    have hN := diluteNoInteract_nernst hF hQ ha₀ ha₀₀ hQ₀ hEl_P hEl_P₀ (hGibbs P ha₀)
      (hGibbs P₀ ha₀₀)
    rw [hQ_eq] at hN; exact ⟨hQ_eq, by rw [← sub_eq_zero, hN]; ring⟩
  · rintro ⟨hQ_eq, hP₀⟩; rw [isChemicalEquilibrium_def, hG₀, sub_eq_zero] at hP₀
    rw [isChemicalEquilibrium_def, hG, hP₀, hQ_eq, Real.log_div ha₀.ne' ha₀₀.ne']; ring
  · rw [isChemicalEquilibrium_def, hG]; refine ⟨fun h ↦ ?_, fun h ↦ by
      rw [h, Real.log_mul ha₀.ne' (Real.exp_pos _).ne', Real.log_exp]; field_simp [hRT]; ring⟩
    have hl : log (Q T P / a₀ T P) = -dG₀ T / (R * T) := by
      rw [Real.log_div hQ.ne' ha₀.ne']
      exact eq_div_of_mul_eq hRT (by linear_combination h)
    rw [mul_comm (a₀ T P), ← div_eq_iff ha₀.ne', ← Real.exp_log (div_pos hQ ha₀), hl]

/-- When $a_0 = 1$ and $a_i = 1$, `solventActivityQuotient a₀ a ν = 1`. -/
theorem diluteNoInteract_stdPressure_one {ι : Type*} [Fintype ι] {a₀ : ℝ} {a ν : ι → ℝ}
    (ha₀ : a₀ = 1) (ha : ∀ i, a i = 1) : solventActivityQuotient a₀ a ν = 1 := by
  simp [solventActivityQuotient_def, ha₀, funext ha]

/-- Modified van 't Hoff and Gibbs–Helmholtz on an eq. path. -/
theorem diluteNoInteract_vantHoff_eqPath {Q a₀ : ℝ → ℝ → ℝ} {dG₀ dS₀ dH₀ P : ℝ → ℝ}
    {R T₁ T₂ : ℝ} (hR : R ≠ 0) (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) (hQ₁ : 0 < Q T₁ (P T₁))
    (hQ₂ : 0 < Q T₂ (P T₂)) (ha₁ : 0 < a₀ T₁ (P T₁)) (ha₂ : 0 < a₀ T₂ (P T₂)) (hT_ne : ∀ T ∈
      uIcc T₁ T₂, T ≠ 0) (hdG : ∀ T ∈ uIcc T₁ T₂, HasDerivAt dG₀ (-dS₀ T) T) (hH : ∀ T ∈
      uIcc T₁ T₂, dH₀ T = dG₀ T + T * dS₀ T) (hH_cont : ContinuousOn dH₀ (uIcc T₁ T₂))
    (hEq₁ : dG₀ T₁ + R * T₁ * log (Q T₁ (P T₁) / a₀ T₁ (P T₁)) = 0)
    (hEq₂ : dG₀ T₂ + R * T₂ * log (Q T₂ (P T₂) / a₀ T₂ (P T₂)) = 0) :
    log (Q T₂ (P T₂) / Q T₁ (P T₁)) = (1 / R) * (∫ T in T₁..T₂, dH₀ T / T ^ 2) +
      log (a₀ T₂ (P T₂) / a₀ T₁ (P T₁)) ∧
    dG₀ T₂ / T₂ - dG₀ T₁ / T₁ = -∫ T in T₁..T₂, dH₀ T / T ^ 2 := by
  have h1 : dG₀ T₁ + R * T₁ * log (Q T₁ (P T₁)) + (-R * T₁ * log (a₀ T₁ (P T₁))) = 0 := by
    rw [Real.log_div hQ₁.ne' ha₁.ne'] at hEq₁; linarith
  have h2 : dG₀ T₂ + R * T₂ * log (Q T₂ (P T₂)) + (-R * T₂ * log (a₀ T₂ (P T₂))) = 0 := by
    rw [Real.log_div hQ₂.ne' ha₂.ne'] at hEq₂; linarith
  obtain ⟨hv, hg⟩ := idealError_vantHoff_eqPath_twoVar (ε₂ := fun t p ↦ -R * t * log (a₀ t p))
    hR hT₁ hT₂ hQ₁ hQ₂ hT_ne hdG hH hH_cont h1 h2
  refine ⟨?_, hg⟩; rw [hv, Real.log_div ha₂.ne' ha₁.ne']; field_simp [hR, hT₁, hT₂]; ring

/-- Constant-enthalpy van 't Hoff and Gibbs–Helmholtz on an eq. path. -/
theorem diluteNoInteract_vantHoff_const_enthalpy {Q a₀ : ℝ → ℝ → ℝ} {dG₀ dS₀ P : ℝ → ℝ}
    {dH₀ R T₁ T₂ : ℝ} (hR : R ≠ 0) (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) (hQ₁ : 0 < Q T₁ (P T₁))
    (hQ₂ : 0 < Q T₂ (P T₂)) (ha₁ : 0 < a₀ T₁ (P T₁)) (ha₂ : 0 < a₀ T₂ (P T₂))
    (hT_ne : ∀ T ∈ uIcc T₁ T₂, T ≠ 0) (hdG : ∀ T ∈ uIcc T₁ T₂, HasDerivAt dG₀ (-dS₀ T) T)
    (hH : ∀ T ∈ uIcc T₁ T₂, dH₀ = dG₀ T + T * dS₀ T) (hEq₁ : dG₀ T₁ + R * T₁ *
      log (Q T₁ (P T₁) / a₀ T₁ (P T₁)) = 0) (hEq₂ : dG₀ T₂ + R * T₂ *
      log (Q T₂ (P T₂) / a₀ T₂ (P T₂)) = 0) : log (Q T₂ (P T₂) / Q T₁ (P T₁)) =
      -(dH₀ / R) * (1 / T₂ - 1 / T₁) + log (a₀ T₂ (P T₂) / a₀ T₁ (P T₁)) ∧
    dG₀ T₂ / T₂ - dG₀ T₁ / T₁ = dH₀ * (1 / T₂ - 1 / T₁) ∧
    dG₀ T₁ = (T₁ / T₂) * dG₀ T₂ - (T₁ / T₂ - 1) * dH₀ := by
  have h1 : dG₀ T₁ + R * T₁ * log (Q T₁ (P T₁)) + (-R * T₁ * log (a₀ T₁ (P T₁))) = 0 := by
    rw [Real.log_div hQ₁.ne' ha₁.ne'] at hEq₁; linarith
  have h2 : dG₀ T₂ + R * T₂ * log (Q T₂ (P T₂)) + (-R * T₂ * log (a₀ T₂ (P T₂))) = 0 := by
    rw [Real.log_div hQ₂.ne' ha₂.ne'] at hEq₂; linarith
  obtain ⟨hv, hg, hl⟩ := idealError_vantHoff_const_enthalpy_twoVar
    (ε₂ := fun t p ↦ -R * t * log (a₀ t p)) hR hT₁ hT₂ hQ₁ hQ₂ hT_ne hdG hH h1 h2
  refine ⟨?_, hg, hl⟩; rw [hv, Real.log_div ha₂.ne' ha₁.ne']; field_simp [hR, hT₁, hT₂]; ring

/-- Level-set $D_c$ equations for non-interacting solvent. -/
theorem diluteNoInteract_levelSetD {dGdξ Q a₀ : ℝ → ℝ → ℝ} {dG₀ dS₀ dH₀ : ℝ → ℝ}
    {c R T₁ P₀ T₂ P : ℝ} (hR : R ≠ 0) (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) (hQ₂ : 0 < Q T₂ P)
    (ha₁ : 0 < a₀ T₁ P₀) (ha₂ : 0 < a₀ T₂ P) (hT_ne : ∀ T ∈ uIcc T₁ T₂, T ≠ 0)
    (hdG : ∀ T ∈ uIcc T₁ T₂, HasDerivAt dG₀ (-dS₀ T) T) (hH : ∀ T ∈ uIcc T₁ T₂,
      dH₀ T = dG₀ T + T * dS₀ T) (hH_cont : ContinuousOn dH₀ (uIcc T₁ T₂)) (hD₁ : (T₁, P₀) ∈
      levelSetD dGdξ c) (hD₂ : (T₂, P) ∈ levelSetD dGdξ c) (hQ₀ : Q T₁ P₀ = 1) (hGibbs₁ :
      dGdξ T₁ P₀ = dG₀ T₁ + R * T₁ * log (Q T₁ P₀ / a₀ T₁ P₀)) (hGibbs₂ : dGdξ T₂ P = dG₀ T₂ +
      R * T₂ * log (Q T₂ P / a₀ T₂ P)) : c = dG₀ T₁ - R * T₁ * log (a₀ T₁ P₀) ∧
    Q T₂ P = exp ((dG₀ T₁ - dG₀ T₂) / (R * T₂)) * a₀ T₁ P₀ ^ (-T₁ / T₂) * a₀ T₂ P ∧
    log (Q T₂ P) = (1 / R) * (∫ T in T₁..T₂, (dH₀ T - c) / T ^ 2) + log (a₀ T₂ P / a₀ T₁ P₀) ∧
    (dG₀ T₂ - dG₀ T₁) / T₂ =
      (-∫ T in T₁..T₂, (dH₀ T - c) / T ^ 2) + R * (1 - T₁ / T₂) * log (a₀ T₁ P₀) := by
  let ε : ℝ → ℝ → ℝ := fun t p ↦ -R * t * log (a₀ t p)
  have hG₁ : dGdξ T₁ P₀ = dG₀ T₁ + R * T₁ * log (Q T₁ P₀) + ε T₁ P₀ := by
    rw [hGibbs₁, hQ₀, Real.log_div one_ne_zero ha₁.ne', Real.log_one]; simp [ε]
  have hG₂ : dGdξ T₂ P = dG₀ T₂ + R * T₂ * log (Q T₂ P) + ε T₂ P := by
    rw [hGibbs₂, Real.log_div hQ₂.ne' ha₂.ne']; simp [ε]; ring
  have hc := levelSetD_stdGibbsChange_eq hD₁ hQ₀ hG₁
  have hQ_eq := levelSetD_activityQuotient_eq hR hT₂ hQ₂ hD₁ hD₂ hQ₀ hG₁ hG₂
  have hVH := levelSetD_vantHoff_integral_with_error hR hT₁ hT₂ hQ₂ hT_ne hdG hH hH_cont hD₁
    hD₂ hQ₀ hG₁ hG₂
  have hi (f : ℝ → ℝ) (hf : ContinuousOn f (uIcc T₁ T₂)) :
      IntervalIntegrable (fun T ↦ f T / T ^ 2) volume T₁ T₂ :=
    (hf.div (continuousOn_id.pow 2) fun T ht ↦ pow_ne_zero 2 (hT_ne T ht)).intervalIntegrable
  have hsub : (∫ T in T₁..T₂, (dH₀ T - c) / T ^ 2) =
      -(dG₀ T₂ / T₂ - dG₀ T₁ / T₁) - c * (1 / T₁ - 1 / T₂) := by
    simp_rw [sub_div]; rw [intervalIntegral.integral_sub (hi dH₀ hH_cont)
      (hi _ continuousOn_const), integral_const_div_sq' hT_ne,
      neg_eq_iff_eq_neg.mp (gibbsHelmholtz_integral hT_ne hdG hH hH_cont).symm]
  refine ⟨by simpa [ε, sub_eq_add_neg, mul_assoc] using hc, ?_, ?_, ?_⟩
  · rw [hQ_eq, show (dG₀ T₁ + ε T₁ P₀ - dG₀ T₂ - ε T₂ P) / (R * T₂) = (dG₀ T₁ - dG₀ T₂) /
        (R * T₂) + log (a₀ T₁ P₀) * (-T₁ / T₂) + log (a₀ T₂ P) by
        simp only [ε]; field_simp [hR, hT₂]; ring,
      Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos ha₁, Real.exp_log ha₂]
  · rw [hVH, Real.log_div ha₂.ne' ha₁.ne']; simp only [ε]; field_simp [hR, hT₁, hT₂]; ring
  · rw [hsub, hc]; simp only [ε]; field_simp [hT₁, hT₂]; ring

/-- Constant-enthalpy level-set $D_c$ equations for non-interacting solvent. -/
theorem diluteNoInteract_levelSetD_const_enthalpy {dGdξ Q a₀ : ℝ → ℝ → ℝ} {dG₀ dS₀ : ℝ → ℝ}
    {dH₀ c R T₁ P₀ T₂ P : ℝ} (hR : R ≠ 0) (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) (hQ₂ : 0 < Q T₂ P)
    (ha₁ : 0 < a₀ T₁ P₀) (ha₂ : 0 < a₀ T₂ P) (hT_ne : ∀ T ∈ uIcc T₁ T₂, T ≠ 0)
    (hdG : ∀ T ∈ uIcc T₁ T₂, HasDerivAt dG₀ (-dS₀ T) T) (hH : ∀ T ∈ uIcc T₁ T₂,
      dH₀ = dG₀ T + T * dS₀ T) (hD₁ : (T₁, P₀) ∈ levelSetD dGdξ c) (hD₂ : (T₂, P) ∈
      levelSetD dGdξ c) (hQ₀ : Q T₁ P₀ = 1) (hGibbs₁ : dGdξ T₁ P₀ = dG₀ T₁ + R * T₁ *
      log (Q T₁ P₀ / a₀ T₁ P₀)) (hGibbs₂ : dGdξ T₂ P = dG₀ T₂ + R * T₂ *
      log (Q T₂ P / a₀ T₂ P)) : log (Q T₂ P) = -((dH₀ - c) / R) * (1 / T₂ - 1 / T₁) +
      log (a₀ T₂ P / a₀ T₁ P₀) ∧ (dG₀ T₂ - dG₀ T₁) / T₂ =
      (dH₀ - c) * (1 / T₂ - 1 / T₁) + R * (1 - T₁ / T₂) * log (a₀ T₁ P₀) ∧
    dG₀ T₁ = (T₁ / T₂) * dG₀ T₂ - dH₀ * (T₁ / T₂ - 1) := by
  obtain ⟨_, _, h3, h4⟩ := diluteNoInteract_levelSetD hR hT₁ hT₂ hQ₂ ha₁ ha₂ hT_ne hdG hH
    continuousOn_const hD₁ hD₂ hQ₀ hGibbs₁ hGibbs₂
  rw [integral_const_div_sq' hT_ne] at h3 h4
  exact ⟨by rw [h3]; ring, by rw [h4]; ring,
    by linarith [stdGibbsChange_linear_const_enthalpy hT₁ hT₂ hT_ne hdG hH]⟩

/-- Equilibrium lines ($\varepsilon \neq 0$) for non-interacting solvent. -/
theorem diluteNoInteract_eqlines_eps_ne_zero {dGdξ Q a₀ : ℝ → ℝ → ℝ} {dG₀ dS₀ : ℝ → ℝ}
    {lam eps β sig dH₀ R P₀ T₁ : ℝ} (hR : R ≠ 0) (hP₀ : 0 < P₀) (hT₁ : 0 < T₁)
    (hForm : ∀ T > 0, ∀ P > 0, dGdξ T P = lam + eps * log P + β * T + sig * log T)
    (hQ₀ : ∀ T > 0, Q T P₀ = 1) (hQ_pos : ∀ T > 0, ∀ P > 0, 0 < Q T P)
    (ha₀_pos : ∀ T > 0, ∀ P > 0, 0 < a₀ T P)
    (hGibbs : ∀ T > 0, ∀ P > 0, dGdξ T P = dG₀ T + R * T * log (Q T P / a₀ T P))
    (hdG : ∀ T > 0, HasDerivAt dG₀ (-dS₀ T) T) (hH : ∀ T > 0, dH₀ = dG₀ T + T * dS₀ T) :
    (∀ T₂ > 0, ∀ P' > 0,
      Q T₂ P' = exp (eps * log (P' / P₀) / (R * T₂)) * a₀ T₂ P' / a₀ T₂ P₀) ∧
    (∀ c₀ > 0, (∀ T > 0, a₀ T P₀ = c₀) → sig = 0 ∧ lam + eps * log P₀ = dH₀ ∧
      β = (dG₀ T₁ - dH₀) / T₁ - R * log c₀) := by
  refine ⟨fun T₂ hT₂ P' hP' ↦ ?_, fun c₀ hc₀_pos hc₀ ↦ ?_⟩
  · have h1 : dGdξ T₂ P' - dGdξ T₂ P₀ = eps * (log P' - log P₀) := by
      linarith [hForm T₂ hT₂ P' hP', hForm T₂ hT₂ P₀ hP₀]
    have ha' := ha₀_pos T₂ hT₂ P' hP'
    have ha₀ := ha₀_pos T₂ hT₂ P₀ hP₀
    have hq' := hQ_pos T₂ hT₂ P' hP'
    rw [hGibbs T₂ hT₂ P' hP', hGibbs T₂ hT₂ P₀ hP₀, hQ₀ T₂ hT₂] at h1
    have hlog : log (Q T₂ P' * a₀ T₂ P₀ / a₀ T₂ P') = eps * log (P' / P₀) / (R * T₂) := by
      have hsub : log (Q T₂ P' / a₀ T₂ P') - log (1 / a₀ T₂ P₀) =
          eps * log (P' / P₀) / (R * T₂) := by
        rw [Real.log_div hP'.ne' hP₀.ne']
        exact eq_div_of_mul_eq (mul_ne_zero hR hT₂.ne') (by linarith)
      rw [Real.log_div (mul_pos hq' ha₀).ne' ha'.ne', Real.log_mul hq'.ne' ha₀.ne']
      rw [Real.log_div hq'.ne' ha'.ne', Real.log_div one_ne_zero ha₀.ne', Real.log_one,
        zero_sub] at hsub
      linarith
    have hexp := congrArg exp hlog
    rw [Real.exp_log (div_pos (mul_pos hq' ha₀) ha')] at hexp
    exact eq_div_of_mul_eq ha₀.ne' ((div_eq_iff ha'.ne').mp hexp)
  · let Q_eff : ℝ → ℝ → ℝ := fun T P ↦ Q T P * c₀ / a₀ T P
    let dG_eff : ℝ → ℝ := fun T ↦ dG₀ T - R * T * log c₀
    let dS_eff : ℝ → ℝ := fun T ↦ dS₀ T + R * log c₀
    have hQe₀ (T) (hT : 0 < T) : Q_eff T P₀ = 1 := by
      simp [Q_eff, hQ₀ T hT, hc₀ T hT, hc₀_pos.ne']
    have hQe_pos (T) (hT : 0 < T) (P) (hP : 0 < P) : 0 < Q_eff T P :=
      div_pos (mul_pos (hQ_pos T hT P hP) hc₀_pos) (ha₀_pos T hT P hP)
    have hGeff (T) (hT : 0 < T) (P) (hP : 0 < P) :
        dGdξ T P = dG_eff T + R * T * log (Q_eff T P) := by
      have hdiv := div_pos (hQ_pos T hT P hP) (ha₀_pos T hT P hP)
      rw [hGibbs T hT P hP, show Q_eff T P = (Q T P / a₀ T P) * c₀ by simp [Q_eff]; ring,
        Real.log_mul hdiv.ne' hc₀_pos.ne']
      dsimp [dG_eff]; ring
    have hdGeff (T) (hT : 0 < T) : HasDerivAt dG_eff (-dS_eff T) T := by
      have hlin : HasDerivAt (fun t ↦ R * t * log c₀) (R * log c₀) T := by
        simpa [mul_assoc] using (((hasDerivAt_id' T).const_mul (R * log c₀)).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by ring))
      exact ((hdG T hT).fun_sub hlin).congr_deriv (by dsimp [dS_eff]; ring)
    obtain ⟨hsig, hlam, hβ, _⟩ := eqlines_eps_ne_zero (dH₀ := dH₀) hR hP₀ hT₁ hForm hQe₀
      hQe_pos hGeff hdGeff fun T hT ↦ by dsimp [dG_eff, dS_eff]; linarith [hH T hT]
    refine ⟨hsig, hlam, ?_⟩
    rw [hβ]; dsimp [dG_eff]; field_simp [hT₁.ne']; ring

/-- Dynamic/quasi-chemical paths ($\varepsilon \neq 0$, non-interacting solvent). -/
theorem diluteNoInteract_eqlines_eps_ne_zero_paths {dGdξ Q a₀ : ℝ → ℝ → ℝ}
    {lam eps β R P₀ T₂ P' c : ℝ} (hP₀ : 0 < P₀) (hP' : 0 < P')
    (hQ : Q T₂ P' = exp (eps * log (P' / P₀) / (R * T₂)) * a₀ T₂ P' / a₀ T₂ P₀)
    (hdGdξ : dGdξ T₂ P' = lam + eps * log P' + β * T₂) :
    (Q T₂ P' = c ↔ (a₀ T₂ P' / a₀ T₂ P₀) * (P' / P₀) ^ (eps / (R * T₂)) = c) ∧
    (dGdξ T₂ P' = c ↔ lam + eps * log P' + β * T₂ = c) := by
  refine ⟨?_, by rw [hdGdξ]⟩; rw [hQ, Real.rpow_def_of_pos (div_pos hP' hP₀),
    show log (P' / P₀) * (eps / (R * T₂)) = eps * log (P' / P₀) / (R * T₂) by ring]
  rw [show exp (eps * log (P' / P₀) / (R * T₂)) * a₀ T₂ P' / a₀ T₂ P₀ =
    (a₀ T₂ P' / a₀ T₂ P₀) * exp (eps * log (P' / P₀) / (R * T₂)) by ring]

/-- Equilibrium lines ($\varepsilon = 0$) for non-interacting solvent. -/
theorem diluteNoInteract_eqlines_eps_eq_zero {dGdξ Q a₀ : ℝ → ℝ → ℝ} {dG₀ : ℝ → ℝ}
    {lam β sig R P₀ T₁ P' c : ℝ} (hR : R ≠ 0) (hP₀ : 0 < P₀) (hT₁ : 0 < T₁) (hP' : 0 < P')
    (hForm : ∀ P > 0, dGdξ T₁ P = lam + β * T₁ + sig * log T₁) (hQ₀ : Q T₁ P₀ = 1)
    (hQ_pos : 0 < Q T₁ P') (ha₀₀ : 0 < a₀ T₁ P₀) (ha₀' : 0 < a₀ T₁ P')
    (hGibbs : ∀ P > 0, dGdξ T₁ P = dG₀ T₁ + R * T₁ * log (Q T₁ P / a₀ T₁ P)) :
    Q T₁ P' = a₀ T₁ P' / a₀ T₁ P₀ ∧ (Q T₁ P' = c ↔ a₀ T₁ P' / a₀ T₁ P₀ = c) ∧
    (dGdξ T₁ P' = c ↔ lam + β * T₁ + sig * log T₁ = c) := by
  have h1 := (hForm P' hP').trans (hForm P₀ hP₀).symm
  rw [hGibbs P' hP', hGibbs P₀ hP₀, hQ₀] at h1
  have hlog : log (Q T₁ P' / a₀ T₁ P') = log (1 / a₀ T₁ P₀) := by
    have h2 := (mul_eq_zero.mp (by linarith :
      R * T₁ * (log (Q T₁ P' / a₀ T₁ P') - log (1 / a₀ T₁ P₀)) = 0)).resolve_left
      (mul_ne_zero hR hT₁.ne')
    linarith
  have hdiv := Real.log_injOn_pos (div_pos hQ_pos ha₀') (div_pos one_pos ha₀₀) hlog
  have hQ_eq : Q T₁ P' = a₀ T₁ P' / a₀ T₁ P₀ := by
    field_simp [ha₀'.ne', ha₀₀.ne'] at hdiv ⊢; exact hdiv
  exact ⟨hQ_eq, by rw [hQ_eq], by rw [hForm P' hP']⟩

end DiluteNoInteractionProofs

section DiluteInteractionProofs2

/-- Splitting an `Option ι` activity quotient into solvent (`none`) and solute (`some i`)
(`Lemma \label{proofs2}`). -/
theorem activityQuotient_option {ι : Type*} [Fintype ι] (a ν : Option ι → ℝ) :
    activityQuotient a ν =
      a none ^ ν none * activityQuotient (fun i ↦ a (some i)) (fun i ↦ ν (some i)) := by
  rw [activityQuotient_def, Fintype.prod_option, activityQuotient_def]

/-- Ideal extent derivative with interacting solvent via `Option ι`. -/
theorem diluteInteract_extentDeriv_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ℝ × ℝ × (Option ι → ℝ) → ℝ) (ν : Option ι → ℝ) (P₀ T P : ℝ) (n₀ μ₀ a : Option ι → ℝ)
    (R ξ : ℝ) (hG : DifferentiableAt ℝ (fun m : Option ι → ℝ ↦ G (T, P, m))
      (fun j ↦ n₀ j + ξ * ν j)) (hG₀ : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
      (fun m : Option ι → ℝ ↦ G (T, P₀, m)) (fun j ↦ n₀ j + t * ν j)) (hμ : ∀ i, chemPotential G i
      (T, P, fun j ↦ n₀ j + ξ * ν j) = idealChemPotential (μ₀ i) R T (a i)) (hμ₀ : ∀ t ∈
      Icc (0 : ℝ) 1, ∀ i, chemPotential G i (T, P₀, fun j ↦ n₀ j + t * ν j) = μ₀ i)
    (ha : ∀ i, 0 < a i) : extentDeriv G ν T P n₀ ξ = stdGibbsChange G ν P₀ T n₀ +
      R * T * log (a none ^ ν none *
        activityQuotient (fun i ↦ a (some i)) (fun i ↦ ν (some i))) := by
  rw [← activityQuotient_option]
  exact extentDeriv_eq_stdGibbsChange_add_log G ν P₀ T P n₀ μ₀ a R ξ hG hG₀ hμ hμ₀ ha

/-- Ideal chemical/electrochemical equivalences lifted to `Option ι`. -/
theorem diluteInteract_equivalences {ι : Type*} [Fintype ι] {dG_chem E : ℝ → ℝ → ℝ}
    {dG₀ E₀ : ℝ → ℝ} {a : ℝ → ℝ → Option ι → ℝ} {ν : Option ι → ℝ} {R F T P P₀ : ℝ}
    (hR : R ≠ 0) (hT : T ≠ 0) (hF : F ≠ 0) (ha : ∀ P' i, 0 < a T P' i)
    (ha₀ : ∀ i, a T P₀ i = 1) (hGibbs : ∀ P', dG_chem T P' = dG₀ T +
      R * T * log (activityQuotient (a T P') ν)) (hEl_P : dG_chem T P + 2 * E T P * F = 0)
    (hEl_P₀ : dG_chem T P₀ + 2 * E₀ T * F = 0) :
    (IsChemicalEquilibrium dG_chem T P₀ ↔ dG₀ T = 0) ∧ (IsChemicalEquilibrium dG_chem T P₀ ∧
      IsChemicalEquilibrium dG_chem T P → activityQuotient (a T P) ν = 1 ∧ E T P = E₀ T) ∧
    (activityQuotient (a T P) ν = 1 ∧ IsChemicalEquilibrium dG_chem T P₀ →
      IsChemicalEquilibrium dG_chem T P) ∧
    (IsChemicalEquilibrium dG_chem T P ↔ activityQuotient (a T P) ν = exp (-dG₀ T / (R * T))) := by
  let Q : ℝ → ℝ → ℝ := fun t p ↦ activityQuotient (a t p) ν
  have hQ₀ : Q T P₀ = 1 := by simp [Q, activityQuotient_def, ha₀]
  have hQ_pos : 0 < Q T P := activityQuotient_pos (ha P) ν
  obtain ⟨h1, h2, h3⟩ := equivalences_standardCell hR hT hF hQ_pos hQ₀ hGibbs hEl_P hEl_P₀
  exact ⟨h1, h2, h3, chemEq_iff_activityQuotient_eq_exp hR hT hQ_pos (hGibbs P)⟩

end DiluteInteractionProofs2

end Papers.arxiv_2209_12363
