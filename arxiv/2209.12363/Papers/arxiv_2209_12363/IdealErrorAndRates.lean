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

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Ideal-Solution Error Terms, Reaction Rates, and Electrochemistry

Formalization of the `C_c'` fixed-`T` corollary (`chemEq_on_levelSetC_iff_const_T`), Section 2
(`\label{errorterms}`, `main.tex` L1106–1892), and Section 3 (`\label{idealelectrochemistry}`,
`main.tex` L1893–2068) of Tristram de Piro, *Equilibria in Electrochemistry and Maximal Rates of
Reaction* (`arXiv:2209.12363`) under standard Lean axioms: ideal-solution Raoult and pressure error
decomposition (`\label{ideal2}`, `μ_star_eq_of_raoult`, `μ_star_eq_std_of_raoult`), Gibbs extent
and equilibrium equivalences, van 't Hoff and
Gibbs–Helmholtz on `D_c`, equilibrium lines, gradients, maximal reaction rate directions, and
Picard–Lindelöf integral
curves, and electrochemistry (`\label{nernst2}`, `extentDeriv_eq_iff_potential_eq_of_ne_zero`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2209_12363

open Real (exp log cos sin sqrt)
open Function (uncurry)

-- ## Section 1 Completion: Fixed-Temperature Corollary of \label{standardpressure2}

/-- Forward fixed-`T` implication on `C' ⊆ levelSetC Q c` without assuming nonemptiness on `D`. -/
theorem chemEq_on_levelSetC_imp_const_T {dGdξ : ℝ → ℝ → ℝ} {dG₀ : ℝ → ℝ} {R c : ℝ}
    {Q : ℝ → ℝ → ℝ} {C' : Set (ℝ × ℝ)} (hC' : C' ⊆ levelSetC Q c) (hT : ∀ p ∈ C', 0 < p.1)
    (hdG : ∀ p ∈ C', dGdξ p.1 p.2 = dG₀ p.1 + R * p.1 * log (Q p.1 p.2))
    (hinj : InjOn (fun T ↦ dG₀ T / T) (Ioi 0))
    (hche : ∀ p ∈ C', IsChemicalEquilibrium dGdξ p.1 p.2) : ∃ T₀ : ℝ, ∀ p ∈ C', p.1 = T₀ := by
  rcases C'.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨1, fun _ h ↦ False.elim h⟩
  · have hp₀_val : dG₀ p₀.1 / p₀.1 = -(R * log c) :=
      (chemEq_on_levelSetC_iff hC' hT hdG).mp hche p₀ hp₀
    exact ⟨p₀.1, fun p hp ↦ hinj (hT p hp) (hT p₀ hp₀)
      (((chemEq_on_levelSetC_iff hC' hT hdG).mp hche p hp).trans hp₀_val.symm)⟩

/-- Fixed-`T` equilibrium characterization on `C' ⊆ levelSetC Q c`. -/
theorem chemEq_on_levelSetC_iff_const_T {dGdξ : ℝ → ℝ → ℝ} {dG₀ : ℝ → ℝ} {R c : ℝ}
    {Q : ℝ → ℝ → ℝ} {C' : Set (ℝ × ℝ)} (hC' : C' ⊆ levelSetC Q c) (hT : ∀ p ∈ C', 0 < p.1)
    (hdG : ∀ p ∈ C', dGdξ p.1 p.2 = dG₀ p.1 + R * p.1 * log (Q p.1 p.2))
    (hinj : InjOn (fun T ↦ dG₀ T / T) (Ioi 0))
    (hp₀ : ∃ p₀ ∈ C', IsChemicalEquilibrium dGdξ p₀.1 p₀.2) :
    (∀ p ∈ C', IsChemicalEquilibrium dGdξ p.1 p.2) ↔ ∃ T₀ : ℝ, ∀ p ∈ C', p.1 = T₀ := by
  obtain ⟨p₀, hp₀_mem, hp₀_eq⟩ := hp₀; have hp₀_val : dG₀ p₀.1 / p₀.1 = -(R * log c) := by
    have h1 := hdG p₀ hp₀_mem; rw [(isChemicalEquilibrium_def dGdξ _ _).mp hp₀_eq,
      mem_levelSetC.mp (hC' hp₀_mem)] at h1; field_simp [(hT p₀ hp₀_mem).ne']; linarith
  rw [chemEq_on_levelSetC_iff hC' hT hdG]; exact ⟨fun h ↦ ⟨p₀.1, fun p hp ↦ hinj (hT p hp)
    (hT p₀ hp₀_mem) ((h p hp).trans hp₀_val.symm)⟩, fun ⟨T₀, hT₀⟩ p hp ↦ by
      rw [hT₀ p hp, ← hT₀ p₀ hp₀_mem, hp₀_val]⟩

-- ## Section 2: Remark \label{ideal2}

section IdealErrorDecomp
/-- Ideal Raoult-law chemical potential formula (`Remark \label{ideal2}`, exact case). -/
theorem μ_star_eq_of_raoult {μ₀ μ_star R T P_i P_star P₀ x : ℝ} (hx : 0 < x) (hPs : 0 < P_star)
    (hP₀ : 0 < P₀) (hSol : μ_star + R * T * log x = μ₀ + R * T * log (P_i / P₀))
    (hRaoult : P_i = x * P_star) : μ_star = μ₀ + R * T * log (P_star / P₀) := by
  rw [hRaoult, mul_div_assoc, Real.log_mul hx.ne' (div_pos hPs hP₀).ne', mul_add] at hSol; linarith

/-- When $P_i^* = P^\circ$, the exact ideal Raoult identity yields $\mu_i^* = \mu_i^\circ$. -/
theorem μ_star_eq_std_of_raoult {μ₀ μ_star R T P_i P₀ x : ℝ} (hx : 0 < x) (hP₀ : 0 < P₀)
    (hSol : μ_star + R * T * log x = μ₀ + R * T * log (P_i / P₀)) (hRaoult : P_i = x * P₀) :
    μ_star = μ₀ := by simpa using μ_star_eq_of_raoult hx hP₀ hP₀ hSol hRaoult

/-- Ideal chemical potential with Raoult and $P'$ errors (`Remark \label{ideal2}`). -/
theorem chemPotential_ideal_add_error_of_raoult {μ₀ μ_g μ R T P_i P_star P₀ x P P' : ℝ}
    {μ_star : ℝ → ℝ → ℝ} (hIdeal : μ = μ_star T P + R * T * log x)
    (hGas_i : μ = μ_g + R * T * log (P_i / P₀))
    (hGas_star : μ_star T P_star = μ_g + R * T * log (P_star / P₀))
    (hSol : μ = μ₀ + R * T * log (P_i / P₀))
    (hP' : μ_star T P' = μ₀ + (μ_star T P - μ_star T P_star)) :
    R * T * log x = R * T * log (P_i / P₀) - R * T * log (P_star / P₀) - (μ_star T P -
      μ_star T P_star) ∧ μ_star T P = μ₀ + R * T * log (P_star / P₀) + (μ_star T P -
      μ_star T P_star) ∧ 2 * μ_star T P - μ_star T P_star - μ_star T P' = (μ_star T P -
      μ_star T P_star) + (μ_star T P - μ_star T P') ∧ μ = μ₀ + R * T * log x +
      (2 * μ_star T P - μ_star T P_star - μ_star T P') :=
  ⟨by linarith, by linarith, by ring, by linarith⟩

/-- Liquid pressure integral for pure-component chemical potential (`Remark \label{ideal2}`). -/
theorem μ_star_sub_eq_integral {ι : Type*} {G V : ℝ × ℝ × (ι → ℝ) → ℝ} {μ_star : ℝ → ℝ → ℝ}
    {T P₁ P₂ n_amt : ℝ} {n : ι → ℝ} (hn : n_amt ≠ 0) (hμ₁ : μ_star T P₁ = G (T, P₁, n) / n_amt)
    (hμ₂ : μ_star T P₂ = G (T, P₂, n) / n_amt)
    (hG : ∀ P ∈ uIcc P₁ P₂, HasDerivAt (fun p ↦ G (T, p, n)) (V (T, P, n)) P)
    (hV_cont : ContinuousOn (fun p ↦ V (T, p, n)) (uIcc P₁ P₂)) :
    μ_star T P₂ - μ_star T P₁ = (1 / n_amt) * ∫ p in P₁..P₂, V (T, p, n) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hV_cont.intervalIntegrable, hμ₁, hμ₂]
  field_simp

/-- Constant molar volume approximation $\mu_i^*(T, P_2) - \mu_i^*(T, P_1) = V_{m,i}(P_2 - P_1)$. -/
theorem μ_star_sub_eq_molarVol_mul {ι : Type*} {G V : ℝ × ℝ × (ι → ℝ) → ℝ} {μ_star : ℝ → ℝ → ℝ}
    {T P₁ P₂ n_amt V_m : ℝ} {n : ι → ℝ} (hn : n_amt ≠ 0)
    (hμ₁ : μ_star T P₁ = G (T, P₁, n) / n_amt) (hμ₂ : μ_star T P₂ = G (T, P₂, n) / n_amt)
    (hG : ∀ P ∈ uIcc P₁ P₂, HasDerivAt (fun p ↦ G (T, p, n)) (V (T, P, n)) P)
    (hV_const : ∀ P ∈ uIcc P₁ P₂, V (T, P, n) = n_amt * V_m) :
    μ_star T P₂ - μ_star T P₁ = V_m * (P₂ - P₁) := by
  rw [μ_star_sub_eq_integral hn hμ₁ hμ₂ hG (continuousOn_const.congr hV_const),
    intervalIntegral.integral_congr hV_const, intervalIntegral.integral_const]; simp; field_simp
end IdealErrorDecomp

-- ## Lemmas \label{gibbs2} and \label{equivalences2}

section GibbsAndEquivalencesError
/-- `Lemma \label{gibbs2}` (two-variable error $\varepsilon_2(T, P)$). -/
theorem idealError_extentDeriv_eq_twoVar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ℝ × ℝ × (ι → ℝ) → ℝ) (ν : ι → ℝ) (P₀ T P : ℝ) (n₀ μ₀ a : ι → ℝ) (γ₂ : ι → ℝ → ℝ → ℝ)
    (R ξ : ℝ) (hG : DifferentiableAt ℝ (fun m : ι → ℝ ↦ G (T, P, m)) (fun j ↦ n₀ j + ξ * ν j))
    (hG₀ : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun m : ι → ℝ ↦ G (T, P₀, m))
      (fun j ↦ n₀ j + t * ν j)) (hμ : ∀ i, chemPotential G i (T, P, fun j ↦ n₀ j + ξ * ν j) =
      idealChemPotential (μ₀ i) R T (a i) + γ₂ i T P) (hμ₀ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i,
      chemPotential G i (T, P₀, fun j ↦ n₀ j + t * ν j) = μ₀ i) (ha : ∀ i, 0 < a i) :
    extentDeriv G ν T P n₀ ξ = stdGibbsChange G ν P₀ T n₀ + R * T * log (activityQuotient a ν) +
      ∑ i : ι, ν i * γ₂ i T P := extentDeriv_eq_stdGibbsChange_add_log_add_error G ν P₀ T P n₀ μ₀
    (fun i ↦ γ₂ i T P) a R ξ hG hG₀ hμ hμ₀ ha

/-- `Lemma \label{gibbs2}` (pressure-only error $\varepsilon(P)$). -/
theorem idealError_extentDeriv_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ℝ × ℝ × (ι → ℝ) → ℝ) (ν : ι → ℝ) (P₀ T P : ℝ) (n₀ μ₀ a : ι → ℝ) (γ : ι → ℝ → ℝ)
    (R ξ : ℝ) (hG : DifferentiableAt ℝ (fun m : ι → ℝ ↦ G (T, P, m)) (fun j ↦ n₀ j + ξ * ν j))
    (hG₀ : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun m : ι → ℝ ↦ G (T, P₀, m))
      (fun j ↦ n₀ j + t * ν j)) (hμ : ∀ i, chemPotential G i (T, P, fun j ↦ n₀ j + ξ * ν j) =
      idealChemPotential (μ₀ i) R T (a i) + γ i P) (hμ₀ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i,
      chemPotential G i (T, P₀, fun j ↦ n₀ j + t * ν j) = μ₀ i) (ha : ∀ i, 0 < a i) :
    extentDeriv G ν T P n₀ ξ = stdGibbsChange G ν P₀ T n₀ + R * T * log (activityQuotient a ν) +
      ∑ i : ι, ν i * γ i P := idealError_extentDeriv_eq_twoVar G ν P₀ T P n₀ μ₀ a
    (fun i _ p ↦ γ i p) R ξ hG hG₀ hμ hμ₀ ha

/-- Chemical equilibrium characterization with two-variable error $\varepsilon_2(T, P)$. -/
theorem chemEq_iff_activityQuotient_eq_exp_with_error {dGdξ Q ε₂ : ℝ → ℝ → ℝ} {dG₀ : ℝ → ℝ}
    {R T P : ℝ} (hR : R ≠ 0) (hT : T ≠ 0) (hQ : 0 < Q T P)
    (hdGdξ : dGdξ T P = dG₀ T + R * T * log (Q T P) + ε₂ T P) :
    IsChemicalEquilibrium dGdξ T P ↔ Q T P = exp ((-dG₀ T - ε₂ T P) / (R * T)) := by
  rw [isChemicalEquilibrium_def, hdGdξ]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Real.log_exp]; field_simp [hR, hT]; ring⟩
  rw [← Real.exp_log hQ]; congr 1; exact eq_div_of_mul_eq (mul_ne_zero hR hT) (by linarith)

/-- Standard-pressure activity quotient (`Lemma \label{equivalences2}`, 6th claim). -/
theorem activityQuotient_at_stdPressure_with_error {ι : Type*} [Fintype ι] {ν μ₀ a γ : ι → ℝ}
    {R T : ℝ} (hR : R ≠ 0) (hT : T ≠ 0) (ha : ∀ i, 0 < a i)
    (hμ : ∀ i, idealChemPotential (μ₀ i) R T (a i) + γ i = μ₀ i) :
    activityQuotient a ν = exp (-(∑ i : ι, ν i * γ i) / (R * T)) := by
  have h_each (i : ι) : log (a i) = -γ i / (R * T) := by
    have hi := hμ i; rw [idealChemPotential_def] at hi
    exact eq_div_of_mul_eq (mul_ne_zero hR hT) (by linarith)
  rw [← Real.exp_log (activityQuotient_pos ha ν), log_activityQuotient ha ν]
  simp_rw [h_each, mul_div_assoc', ← Finset.sum_div, mul_neg, Finset.sum_neg_distrib]

/-- `Lemma \label{equivalences2}` (two-variable error $\varepsilon_2(T, P)$ and $n_e \neq 0$). -/
theorem idealError_equivalences_twoVar {dGdξ Q E ε₂ : ℝ → ℝ → ℝ} {dG₀ E₀ : ℝ → ℝ}
    {R F nₑ T P P₀ : ℝ} (hR : R ≠ 0) (hT : T ≠ 0) (hF : F ≠ 0) (hnₑ : nₑ ≠ 0)
    (hQ_pos : 0 < Q T P) (hQ₀ : Q T P₀ = exp (-ε₂ T P₀ / (R * T)))
    (hGibbs : ∀ P', dGdξ T P' = dG₀ T + R * T * log (Q T P') + ε₂ T P')
    (hEl_P : dGdξ T P + nₑ * E T P * F = 0) (hEl_P₀ : dGdξ T P₀ + nₑ * E₀ T * F = 0) :
    (IsChemicalEquilibrium dGdξ T P₀ ↔ dG₀ T = 0) ∧ (IsChemicalEquilibrium dGdξ T P₀ ∧
      IsChemicalEquilibrium dGdξ T P → Q T P = exp (-ε₂ T P / (R * T)) ∧ E T P = E₀ T) ∧
    (Q T P = exp (-ε₂ T P / (R * T)) ∧ IsChemicalEquilibrium dGdξ T P₀ →
      IsChemicalEquilibrium dGdξ T P) ∧ (IsChemicalEquilibrium dGdξ T P ↔
        Q T P = exp ((-dG₀ T - ε₂ T P) / (R * T))) := by
  have hRT := mul_ne_zero hR hT; have hG₀ : dGdξ T P₀ = dG₀ T := by
    rw [hGibbs P₀, hQ₀, Real.log_exp]; field_simp [hRT]; ring
  refine ⟨by simp [isChemicalEquilibrium_def, hG₀], ?_, ?_,
    chemEq_iff_activityQuotient_eq_exp_with_error hR hT hQ_pos (hGibbs P)⟩
  · rintro ⟨hP₀, hP⟩; rw [isChemicalEquilibrium_def, hG₀] at hP₀
    rw [isChemicalEquilibrium_def] at hP; refine ⟨?_, sub_eq_zero.mp ((mul_eq_zero.mp (by
      linarith : nₑ * F * (E T P - E₀ T) = 0)).resolve_left (mul_ne_zero hnₑ hF))⟩
    rw [← Real.exp_log hQ_pos]; congr 1; exact eq_div_of_mul_eq hRT (by linarith [hGibbs P])
  · rintro ⟨hQP, hP₀⟩; rw [isChemicalEquilibrium_def, hG₀] at hP₀
    rw [isChemicalEquilibrium_def, hGibbs P, hP₀, hQP, Real.log_exp]; field_simp [hRT]; ring

/-- `Lemma \label{equivalences2}` (pressure-only error $\varepsilon(P)$, $n_e = 2$). -/
theorem idealError_equivalences {dGdξ Q E : ℝ → ℝ → ℝ} {dG₀ E₀ ε : ℝ → ℝ} {R F T P P₀ : ℝ}
    (hR : R ≠ 0) (hT : T ≠ 0) (hF : F ≠ 0) (hQ_pos : 0 < Q T P) (hQ₀ : Q T P₀ = exp (-ε P₀ /
      (R * T))) (hGibbs : ∀ P', dGdξ T P' = dG₀ T + R * T * log (Q T P') + ε P')
    (hEl_P : dGdξ T P + 2 * E T P * F = 0) (hEl_P₀ : dGdξ T P₀ + 2 * E₀ T * F = 0) :
    (IsChemicalEquilibrium dGdξ T P₀ ↔ dG₀ T = 0) ∧ (IsChemicalEquilibrium dGdξ T P₀ ∧
      IsChemicalEquilibrium dGdξ T P → Q T P = exp (-ε P / (R * T)) ∧ E T P = E₀ T) ∧
    (Q T P = exp (-ε P / (R * T)) ∧ IsChemicalEquilibrium dGdξ T P₀ →
      IsChemicalEquilibrium dGdξ T P) ∧ (IsChemicalEquilibrium dGdξ T P ↔
        Q T P = exp ((-dG₀ T - ε P) / (R * T))) :=
  idealError_equivalences_twoVar (ε₂ := fun _ p ↦ ε p) hR hT hF two_ne_zero hQ_pos hQ₀
    hGibbs hEl_P hEl_P₀
end GibbsAndEquivalencesError

-- ## Lemma \label{van't Hoff,Gibbs-Helmholtz2}

section VantHoffAndGibbsHelmholtzError
private lemma integral_const_div_sq' {c T₁ T₂ : ℝ} (hT : ∀ T ∈ uIcc T₁ T₂, T ≠ 0) :
    (∫ T in T₁..T₂, c / T ^ 2) = c * (1 / T₁ - 1 / T₂) := by
  have hi : IntervalIntegrable (fun T : ℝ ↦ c / T ^ 2) volume T₁ T₂ := (continuousOn_const.div
    (continuousOn_id.pow 2) fun T ht ↦ pow_ne_zero 2 (hT T ht)).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun T ↦ -c * T⁻¹) (fun T ht ↦
    (((hasDerivAt_id' T).fun_inv (hT T ht)).const_mul (-c)).congr_deriv
      (by field_simp [hT T ht])) hi]; ring

/-- `Lemma \label{van't Hoff,Gibbs-Helmholtz2}` (equilibrium path, two-variable error). -/
theorem idealError_vantHoff_eqPath_twoVar {Q ε₂ : ℝ → ℝ → ℝ} {dG₀ dS₀ dH₀ P : ℝ → ℝ} {R T₁ T₂ : ℝ}
    (hR : R ≠ 0) (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) (hQ₁ : 0 < Q T₁ (P T₁)) (hQ₂ : 0 < Q T₂ (P T₂))
    (hT_ne : ∀ T ∈ uIcc T₁ T₂, T ≠ 0) (hdG : ∀ T ∈ uIcc T₁ T₂, HasDerivAt dG₀ (-dS₀ T) T)
    (hH : ∀ T ∈ uIcc T₁ T₂, dH₀ T = dG₀ T + T * dS₀ T) (hH_cont : ContinuousOn dH₀ (uIcc T₁ T₂))
    (hEq₁ : dG₀ T₁ + R * T₁ * log (Q T₁ (P T₁)) + ε₂ T₁ (P T₁) = 0) (hEq₂ : dG₀ T₂ + R * T₂ *
      log (Q T₂ (P T₂)) + ε₂ T₂ (P T₂) = 0) : log (Q T₂ (P T₂) / Q T₁ (P T₁)) = (1 / R) *
      (∫ T in T₁..T₂, dH₀ T / T ^ 2) + (1 / R) * (ε₂ T₁ (P T₁) / T₁ - ε₂ T₂ (P T₂) / T₂) ∧
    dG₀ T₂ / T₂ - dG₀ T₁ / T₁ = -∫ T in T₁..T₂, dH₀ T / T ^ 2 :=
  ⟨vantHoff_integral_with_error (Q := fun T ↦ Q T (P T)) (ε := fun T ↦ ε₂ T (P T))
    hR hT₁ hT₂ hQ₁ hQ₂ hT_ne hdG hH hH_cont hEq₁ hEq₂, gibbsHelmholtz_integral hT_ne hdG hH hH_cont⟩

/-- Constant-enthalpy van 't Hoff and Gibbs–Helmholtz on an eq. path ($\varepsilon_2$). -/
theorem idealError_vantHoff_const_enthalpy_twoVar {Q ε₂ : ℝ → ℝ → ℝ} {dG₀ dS₀ P : ℝ → ℝ}
    {dH₀ R T₁ T₂ : ℝ} (hR : R ≠ 0) (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) (hQ₁ : 0 < Q T₁ (P T₁))
    (hQ₂ : 0 < Q T₂ (P T₂)) (hT_ne : ∀ T ∈ uIcc T₁ T₂, T ≠ 0) (hdG : ∀ T ∈ uIcc T₁ T₂,
      HasDerivAt dG₀ (-dS₀ T) T) (hH : ∀ T ∈ uIcc T₁ T₂, dH₀ = dG₀ T + T * dS₀ T)
    (hEq₁ : dG₀ T₁ + R * T₁ * log (Q T₁ (P T₁)) + ε₂ T₁ (P T₁) = 0) (hEq₂ : dG₀ T₂ + R * T₂ *
      log (Q T₂ (P T₂)) + ε₂ T₂ (P T₂) = 0) : log (Q T₂ (P T₂) / Q T₁ (P T₁)) = -(dH₀ / R) *
      (1 / T₂ - 1 / T₁) + (1 / R) * (ε₂ T₁ (P T₁) / T₁ - ε₂ T₂ (P T₂) / T₂) ∧
    dG₀ T₂ / T₂ - dG₀ T₁ / T₁ = dH₀ * (1 / T₂ - 1 / T₁) ∧
    dG₀ T₁ = (T₁ / T₂) * dG₀ T₂ - (T₁ / T₂ - 1) * dH₀ := by
  have h1 := (idealError_vantHoff_eqPath_twoVar hR hT₁ hT₂ hQ₁ hQ₂ hT_ne hdG hH
    continuousOn_const hEq₁ hEq₂).1; rw [integral_const_div_sq' hT_ne] at h1
  exact ⟨by rw [h1]; ring, gibbsHelmholtz_const_enthalpy hT_ne hdG hH,
    stdGibbsChange_linear_const_enthalpy hT₁ hT₂ hT_ne hdG hH⟩

/-- `Lemma \label{van't Hoff,Gibbs-Helmholtz2}` (eq. path, pressure-only $\varepsilon$). -/
theorem idealError_vantHoff_eqPath {Q : ℝ → ℝ → ℝ} {dG₀ dS₀ dH₀ ε P : ℝ → ℝ} {R T₁ T₂ : ℝ}
    (hR : R ≠ 0) (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) (hQ₁ : 0 < Q T₁ (P T₁)) (hQ₂ : 0 < Q T₂ (P T₂))
    (hT_ne : ∀ T ∈ uIcc T₁ T₂, T ≠ 0) (hdG : ∀ T ∈ uIcc T₁ T₂, HasDerivAt dG₀ (-dS₀ T) T)
    (hH : ∀ T ∈ uIcc T₁ T₂, dH₀ T = dG₀ T + T * dS₀ T) (hH_cont : ContinuousOn dH₀ (uIcc T₁ T₂))
    (hEq₁ : dG₀ T₁ + R * T₁ * log (Q T₁ (P T₁)) + ε (P T₁) = 0) (hEq₂ : dG₀ T₂ + R * T₂ *
      log (Q T₂ (P T₂)) + ε (P T₂) = 0) : log (Q T₂ (P T₂) / Q T₁ (P T₁)) = (1 / R) *
      (∫ T in T₁..T₂, dH₀ T / T ^ 2) + (1 / R) * (ε (P T₁) / T₁ - ε (P T₂) / T₂) ∧
    dG₀ T₂ / T₂ - dG₀ T₁ / T₁ = -∫ T in T₁..T₂, dH₀ T / T ^ 2 :=
  idealError_vantHoff_eqPath_twoVar (ε₂ := fun _ p ↦ ε p) hR hT₁ hT₂ hQ₁ hQ₂ hT_ne
    hdG hH hH_cont hEq₁ hEq₂

/-- Level set $D_c$ at $(T_1, P^\circ)$ gives $c = \Delta G^\circ(T_1)$ ($\varepsilon_2$). -/
theorem idealError_levelSetD_const_eq_twoVar {dGdξ Q ε₂ : ℝ → ℝ → ℝ} {dG₀ : ℝ → ℝ} {c R T₁ P₀ : ℝ}
    (hR : R ≠ 0) (hT₁ : T₁ ≠ 0) (hD₁ : (T₁, P₀) ∈ levelSetD dGdξ c)
    (hQ₀ : Q T₁ P₀ = exp (-ε₂ T₁ P₀ / (R * T₁)))
    (hGibbs₁ : dGdξ T₁ P₀ = dG₀ T₁ + R * T₁ * log (Q T₁ P₀) + ε₂ T₁ P₀) : c = dG₀ T₁ := by
  rw [mem_levelSetD] at hD₁; rw [← hD₁, hGibbs₁, hQ₀, Real.log_exp]; field_simp [hR, hT₁]; ring

/-- Activity quotient $Q(T_2, P)$ on $D_c$ ($\varepsilon_2$). -/
theorem idealError_levelSetD_Q_eq_twoVar {dGdξ Q ε₂ : ℝ → ℝ → ℝ} {dG₀ : ℝ → ℝ}
    {c R T₁ P₀ T₂ P : ℝ} (hR : R ≠ 0) (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) (hQ₂ : 0 < Q T₂ P)
    (hD₁ : (T₁, P₀) ∈ levelSetD dGdξ c) (hD₂ : (T₂, P) ∈ levelSetD dGdξ c)
    (hQ₀ : Q T₁ P₀ = exp (-ε₂ T₁ P₀ / (R * T₁))) (hGibbs₁ : dGdξ T₁ P₀ = dG₀ T₁ + R * T₁ *
      log (Q T₁ P₀) + ε₂ T₁ P₀) (hGibbs₂ : dGdξ T₂ P = dG₀ T₂ + R * T₂ * log (Q T₂ P) + ε₂ T₂ P) :
    Q T₂ P = exp ((dG₀ T₁ - dG₀ T₂ - ε₂ T₂ P) / (R * T₂)) := by
  rw [mem_levelSetD] at hD₂; rw [← Real.exp_log hQ₂]; congr 1; exact eq_div_of_mul_eq
    (mul_ne_zero hR hT₂) (by linarith [idealError_levelSetD_const_eq_twoVar hR hT₁ hD₁ hQ₀ hGibbs₁])

/-- Repaired level-set $D_c$ van 't Hoff and Gibbs–Helmholtz integrals ($\varepsilon_2$). -/
theorem idealError_levelSetD_log_ratio_integral_twoVar {dGdξ Q ε₂ : ℝ → ℝ → ℝ}
    {dG₀ dS₀ dH₀ : ℝ → ℝ} {c R T₁ P₀ T₂ P : ℝ} (hR : R ≠ 0) (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0)
    (hQ₂ : 0 < Q T₂ P) (hT_ne : ∀ T ∈ uIcc T₁ T₂, T ≠ 0)
    (hdG : ∀ T ∈ uIcc T₁ T₂, HasDerivAt dG₀ (-dS₀ T) T)
    (hH : ∀ T ∈ uIcc T₁ T₂, dH₀ T = dG₀ T + T * dS₀ T) (hH_cont : ContinuousOn dH₀ (uIcc T₁ T₂))
    (hD₁ : (T₁, P₀) ∈ levelSetD dGdξ c) (hD₂ : (T₂, P) ∈ levelSetD dGdξ c) (hQ₀ : Q T₁ P₀ =
      exp (-ε₂ T₁ P₀ / (R * T₁))) (hGibbs₁ : dGdξ T₁ P₀ = dG₀ T₁ + R * T₁ * log (Q T₁ P₀) +
      ε₂ T₁ P₀) (hGibbs₂ : dGdξ T₂ P = dG₀ T₂ + R * T₂ * log (Q T₂ P) + ε₂ T₂ P) :
    log (Q T₂ P / Q T₁ P₀) = (1 / R) * (∫ T in T₁..T₂, (dH₀ T - c) / T ^ 2) - (ε₂ T₂ P / (R * T₂) -
      ε₂ T₁ P₀ / (R * T₁)) ∧ (dG₀ T₂ - dG₀ T₁) / T₂ = -∫ T in T₁..T₂, (dH₀ T - c) / T ^ 2 := by
  have hc := idealError_levelSetD_const_eq_twoVar hR hT₁ hD₁ hQ₀ hGibbs₁
  have hi (f : ℝ → ℝ) (hf : ContinuousOn f (uIcc T₁ T₂)) :
      IntervalIntegrable (fun T ↦ f T / T ^ 2) volume T₁ T₂ := (hf.div (continuousOn_id.pow 2)
    fun T ht ↦ pow_ne_zero 2 (hT_ne T ht)).intervalIntegrable
  have hint : (∫ T in T₁..T₂, (dH₀ T - c) / T ^ 2) =
      -(dG₀ T₂ / T₂ - dG₀ T₁ / T₁) - c * (1 / T₁ - 1 / T₂) := by
    simp_rw [sub_div]; rw [intervalIntegral.integral_sub (hi dH₀ hH_cont)
      (hi _ continuousOn_const), integral_const_div_sq' hT_ne,
      neg_eq_iff_eq_neg.mp (gibbsHelmholtz_integral hT_ne hdG hH hH_cont).symm]
  refine ⟨?_, by rw [hint, hc]; field_simp [hT₁, hT₂]; ring⟩
  rw [Real.log_div hQ₂.ne' (hQ₀ ▸ Real.exp_pos _).ne', idealError_levelSetD_Q_eq_twoVar hR hT₁
    hT₂ hQ₂ hD₁ hD₂ hQ₀ hGibbs₁ hGibbs₂, Real.log_exp, hQ₀, Real.log_exp, hint, hc]
  field_simp [hR, hT₁, hT₂]; ring

/-- Case $\varepsilon_2(T_1, P^\circ) = 0$ of `idealError_levelSetD_log_ratio_integral_twoVar`. -/
theorem idealError_levelSetD_log_eq_of_err_zero {dGdξ Q ε₂ : ℝ → ℝ → ℝ} {dG₀ dS₀ dH₀ : ℝ → ℝ}
    {c R T₁ P₀ T₂ P : ℝ} (hR : R ≠ 0) (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) (hQ₂ : 0 < Q T₂ P)
    (hT_ne : ∀ T ∈ uIcc T₁ T₂, T ≠ 0) (hdG : ∀ T ∈ uIcc T₁ T₂, HasDerivAt dG₀ (-dS₀ T) T)
    (hH : ∀ T ∈ uIcc T₁ T₂, dH₀ T = dG₀ T + T * dS₀ T) (hH_cont : ContinuousOn dH₀ (uIcc T₁ T₂))
    (hD₁ : (T₁, P₀) ∈ levelSetD dGdξ c) (hD₂ : (T₂, P) ∈ levelSetD dGdξ c) (hQ₀ : Q T₁ P₀ =
      exp (-ε₂ T₁ P₀ / (R * T₁))) (hε₀ : ε₂ T₁ P₀ = 0) (hGibbs₁ : dGdξ T₁ P₀ = dG₀ T₁ + R * T₁ *
      log (Q T₁ P₀) + ε₂ T₁ P₀) (hGibbs₂ : dGdξ T₂ P = dG₀ T₂ + R * T₂ * log (Q T₂ P) + ε₂ T₂ P) :
    log (Q T₂ P) = (1 / R) * (∫ T in T₁..T₂, (dH₀ T - c) / T ^ 2) - ε₂ T₂ P / (R * T₂) := by
  simpa [hQ₀, hε₀] using (idealError_levelSetD_log_ratio_integral_twoVar hR hT₁ hT₂ hQ₂ hT_ne
    hdG hH hH_cont hD₁ hD₂ hQ₀ hGibbs₁ hGibbs₂).1

/-- Pressure-only specialization of `idealError_levelSetD_log_ratio_integral_twoVar`. -/
theorem idealError_levelSetD_log_ratio_integral {dGdξ Q : ℝ → ℝ → ℝ} {dG₀ dS₀ dH₀ ε : ℝ → ℝ}
    {c R T₁ P₀ T₂ P : ℝ} (hR : R ≠ 0) (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) (hQ₂ : 0 < Q T₂ P)
    (hT_ne : ∀ T ∈ uIcc T₁ T₂, T ≠ 0) (hdG : ∀ T ∈ uIcc T₁ T₂, HasDerivAt dG₀ (-dS₀ T) T)
    (hH : ∀ T ∈ uIcc T₁ T₂, dH₀ T = dG₀ T + T * dS₀ T) (hH_cont : ContinuousOn dH₀ (uIcc T₁ T₂))
    (hD₁ : (T₁, P₀) ∈ levelSetD dGdξ c) (hD₂ : (T₂, P) ∈ levelSetD dGdξ c) (hQ₀ : Q T₁ P₀ =
      exp (-ε P₀ / (R * T₁))) (hGibbs₁ : dGdξ T₁ P₀ = dG₀ T₁ + R * T₁ * log (Q T₁ P₀) + ε P₀)
    (hGibbs₂ : dGdξ T₂ P = dG₀ T₂ + R * T₂ * log (Q T₂ P) + ε P) :
    log (Q T₂ P / Q T₁ P₀) = (1 / R) * (∫ T in T₁..T₂, (dH₀ T - c) / T ^ 2) - (ε P / (R * T₂) -
      ε P₀ / (R * T₁)) ∧ (dG₀ T₂ - dG₀ T₁) / T₂ = -∫ T in T₁..T₂, (dH₀ T - c) / T ^ 2 :=
  idealError_levelSetD_log_ratio_integral_twoVar (ε₂ := fun _ p ↦ ε p) hR hT₁ hT₂ hQ₂
    hT_ne hdG hH hH_cont hD₁ hD₂ hQ₀ hGibbs₁ hGibbs₂

/-- Constant-enthalpy level-set $D_c$ equations with two-variable error $\varepsilon_2$. -/
theorem idealError_levelSetD_const_enthalpy_eqs_twoVar {dGdξ Q ε₂ : ℝ → ℝ → ℝ} {dG₀ dS₀ : ℝ → ℝ}
    {dH₀ c R T₁ P₀ T₂ P : ℝ} (hR : R ≠ 0) (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) (hQ₂ : 0 < Q T₂ P)
    (hT_ne : ∀ T ∈ uIcc T₁ T₂, T ≠ 0) (hdG : ∀ T ∈ uIcc T₁ T₂, HasDerivAt dG₀ (-dS₀ T) T)
    (hH : ∀ T ∈ uIcc T₁ T₂, dH₀ = dG₀ T + T * dS₀ T) (hD₁ : (T₁, P₀) ∈ levelSetD dGdξ c)
    (hD₂ : (T₂, P) ∈ levelSetD dGdξ c) (hQ₀ : Q T₁ P₀ = exp (-ε₂ T₁ P₀ / (R * T₁)))
    (hGibbs₁ : dGdξ T₁ P₀ = dG₀ T₁ + R * T₁ * log (Q T₁ P₀) + ε₂ T₁ P₀)
    (hGibbs₂ : dGdξ T₂ P = dG₀ T₂ + R * T₂ * log (Q T₂ P) + ε₂ T₂ P) :
    log (Q T₂ P / Q T₁ P₀) = -((dH₀ - c) / R) * (1 / T₂ - 1 / T₁) - (ε₂ T₂ P / (R * T₂) -
      ε₂ T₁ P₀ / (R * T₁)) ∧ (dG₀ T₂ - dG₀ T₁) / T₂ = (dH₀ - c) * (1 / T₂ - 1 / T₁) ∧
    dG₀ T₁ = (T₁ / T₂) * dG₀ T₂ - dH₀ * (T₁ / T₂ - 1) := by
  obtain ⟨h1, h2⟩ := idealError_levelSetD_log_ratio_integral_twoVar hR hT₁ hT₂ hQ₂ hT_ne hdG
    hH continuousOn_const hD₁ hD₂ hQ₀ hGibbs₁ hGibbs₂; rw [integral_const_div_sq' hT_ne] at h1 h2
  exact ⟨by rw [h1]; ring, by rw [h2]; ring,
    by linarith [stdGibbsChange_linear_const_enthalpy hT₁ hT₂ hT_ne hdG hH]⟩

/-- Pressure-only constant-enthalpy level-set $D_c$ equations. -/
theorem idealError_levelSetD_const_enthalpy_eqs {dGdξ Q : ℝ → ℝ → ℝ} {dG₀ dS₀ ε : ℝ → ℝ}
    {dH₀ c R T₁ P₀ T₂ P : ℝ} (hR : R ≠ 0) (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) (hQ₂ : 0 < Q T₂ P)
    (hT_ne : ∀ T ∈ uIcc T₁ T₂, T ≠ 0) (hdG : ∀ T ∈ uIcc T₁ T₂, HasDerivAt dG₀ (-dS₀ T) T)
    (hH : ∀ T ∈ uIcc T₁ T₂, dH₀ = dG₀ T + T * dS₀ T) (hD₁ : (T₁, P₀) ∈ levelSetD dGdξ c)
    (hD₂ : (T₂, P) ∈ levelSetD dGdξ c) (hQ₀ : Q T₁ P₀ = exp (-ε P₀ / (R * T₁)))
    (hGibbs₁ : dGdξ T₁ P₀ = dG₀ T₁ + R * T₁ * log (Q T₁ P₀) + ε P₀)
    (hGibbs₂ : dGdξ T₂ P = dG₀ T₂ + R * T₂ * log (Q T₂ P) + ε P) :
    log (Q T₂ P / Q T₁ P₀) = -((dH₀ - c) / R) * (1 / T₂ - 1 / T₁) - (ε P / (R * T₂) -
      ε P₀ / (R * T₁)) ∧ (dG₀ T₂ - dG₀ T₁) / T₂ = (dH₀ - c) * (1 / T₂ - 1 / T₁) ∧
    dG₀ T₁ = (T₁ / T₂) * dG₀ T₂ - dH₀ * (T₁ / T₂ - 1) :=
  idealError_levelSetD_const_enthalpy_eqs_twoVar (ε₂ := fun _ p ↦ ε p) hR hT₁ hT₂ hQ₂
    hT_ne hdG hH hD₁ hD₂ hQ₀ hGibbs₁ hGibbs₂
end VantHoffAndGibbsHelmholtzError

-- ## Lemma \label{eqlines2}

section EquilibriumLinesError
/-- Linearity of $\Delta G^\circ$ on a compact interval avoiding $0$ (`Lemma \label{eqlines2}`). -/
theorem idealError_stdGibbsChange_linear_on_Icc {dG₀ dS₀ : ℝ → ℝ} {dH₀ T₁ a b : ℝ}
    (h0 : (0 : ℝ) ∉ Icc a b) (hT₁_mem : T₁ ∈ Icc a b) (hdG : ∀ T ∈ Icc a b,
      HasDerivAt dG₀ (-dS₀ T) T) (hH : ∀ T ∈ Icc a b, dH₀ = dG₀ T + T * dS₀ T) :
    ∀ T₂ ∈ Icc a b, dG₀ T₂ = T₂ * ((dG₀ T₁ - dH₀) / T₁) + dH₀ :=
  stdGibbsChange_linear_on_Icc h0 hT₁_mem hdG hH

/-- `Lemma \label{eqlines2}` ($\varepsilon \neq 0$, two-variable error $\varepsilon_2$). -/
theorem idealError_eqlines_eps_ne_zero_twoVar {dGdξ Q ε₂ : ℝ → ℝ → ℝ} {dG₀ dS₀ : ℝ → ℝ}
    {lam eps β sig dH₀ R P₀ T₁ : ℝ} (hR : R ≠ 0) (hP₀ : 0 < P₀) (hT₁ : 0 < T₁)
    (hForm : ∀ T > 0, ∀ P > 0, dGdξ T P = lam + eps * log P + β * T + sig * log T)
    (hQ₀ : ∀ T > 0, Q T P₀ = exp (-ε₂ T P₀ / (R * T))) (hQ_pos : ∀ T > 0, ∀ P > 0, 0 < Q T P)
    (hGibbs : ∀ T > 0, ∀ P > 0, dGdξ T P = dG₀ T + R * T * log (Q T P) + ε₂ T P)
    (hdG : ∀ T > 0, HasDerivAt dG₀ (-dS₀ T) T) (hH : ∀ T > 0, dH₀ = dG₀ T + T * dS₀ T) :
    sig = 0 ∧ lam + eps * log P₀ = dH₀ ∧ β = (dG₀ T₁ - dH₀) / T₁ ∧ (∀ T₂ > 0, ∀ P' > 0,
      Q T₂ P' = exp ((eps * log (P' / P₀) - ε₂ T₂ P') / (R * T₂))) := by
  let Q_eff : ℝ → ℝ → ℝ := fun T P ↦ Q T P * exp (ε₂ T P / (R * T))
  have hQ_eff₀ (T) (hT : 0 < T) : Q_eff T P₀ = 1 := by
    simp [Q_eff, hQ₀ T hT, ← Real.exp_add, neg_div]
  have hGibbs_eff T (hT : 0 < T) P (hP : 0 < P) : dGdξ T P = dG₀ T + R * T * log (Q_eff T P) := by
    rw [hGibbs T hT P hP, show log (Q_eff T P) = log (Q T P) + ε₂ T P / (R * T) by
      simp [Q_eff, Real.log_mul (hQ_pos T hT P hP).ne' (Real.exp_pos _).ne']]
    field_simp [hR, hT.ne']; ring
  obtain ⟨hsig, hlam, hβ, hQeff⟩ := eqlines_eps_ne_zero hR hP₀ hT₁ hForm hQ_eff₀
    (fun T hT P hP ↦ mul_pos (hQ_pos T hT P hP) (Real.exp_pos _)) hGibbs_eff hdG hH
  refine ⟨hsig, hlam, hβ, fun T₂ hT₂ P' hP' ↦ (mul_left_inj' (Real.exp_pos
    (ε₂ T₂ P' / (R * T₂))).ne').mp ?_⟩
  rw [show Q T₂ P' * exp (ε₂ T₂ P' / (R * T₂)) = exp (eps * log (P' / P₀) / (R * T₂)) from
    hQeff T₂ hT₂ P' hP', ← Real.exp_add]; congr 1; ring

/-- `Lemma \label{eqlines2}` ($\varepsilon \neq 0$, pressure-only error $\varepsilon(P)$). -/
theorem idealError_eqlines_eps_ne_zero {dGdξ Q : ℝ → ℝ → ℝ} {dG₀ dS₀ ε : ℝ → ℝ}
    {lam eps β sig dH₀ R P₀ T₁ : ℝ} (hR : R ≠ 0) (hP₀ : 0 < P₀) (hT₁ : 0 < T₁)
    (hForm : ∀ T > 0, ∀ P > 0, dGdξ T P = lam + eps * log P + β * T + sig * log T)
    (hQ₀ : ∀ T > 0, Q T P₀ = exp (-ε P₀ / (R * T))) (hQ_pos : ∀ T > 0, ∀ P > 0, 0 < Q T P)
    (hGibbs : ∀ T > 0, ∀ P > 0, dGdξ T P = dG₀ T + R * T * log (Q T P) + ε P) (hdG : ∀ T > 0,
      HasDerivAt dG₀ (-dS₀ T) T) (hH : ∀ T > 0, dH₀ = dG₀ T + T * dS₀ T) : sig = 0 ∧
    lam + eps * log P₀ = dH₀ ∧ β = (dG₀ T₁ - dH₀) / T₁ ∧ (∀ T₂ > 0, ∀ P' > 0, Q T₂ P' =
      exp ((eps * log (P' / P₀) - ε P') / (R * T₂))) := idealError_eqlines_eps_ne_zero_twoVar
    (ε₂ := fun _ p ↦ ε p) hR hP₀ hT₁ hForm hQ₀ hQ_pos hGibbs hdG hH

/-- Dynamic/quasi-chemical equilibrium paths for $\varepsilon \neq 0$ (`Lemma \label{eqlines2}`). -/
theorem idealError_eqlines_eps_ne_zero_paths_twoVar {dGdξ Q ε₂ : ℝ → ℝ → ℝ}
    {lam eps β R P₀ T₁ P' c : ℝ} (hP₀ : 0 < P₀) (hP' : 0 < P')
    (hQ : Q T₁ P' = exp ((eps * log (P' / P₀) - ε₂ T₁ P') / (R * T₁)))
    (hdGdξ : dGdξ T₁ P' = lam + eps * log P' + β * T₁) : (Q T₁ P' = c ↔ (P' / P₀) ^ (eps /
      (R * T₁)) = c * exp (ε₂ T₁ P' / (R * T₁))) ∧ (dGdξ T₁ P' = c ↔ lam + eps * log P' +
      β * T₁ = c) := by
  refine ⟨?_, by rw [hdGdξ]⟩; rw [hQ, Real.rpow_def_of_pos (div_pos hP' hP₀),
    show (eps * log (P' / P₀) - ε₂ T₁ P') / (R * T₁) = log (P' / P₀) * (eps / (R * T₁)) +
      -(ε₂ T₁ P' / (R * T₁)) by ring, Real.exp_add, Real.exp_neg, ← div_eq_mul_inv,
    div_eq_iff (Real.exp_pos _).ne']

/-- Pressure-only dynamic and quasi-chemical equilibrium paths for $\varepsilon \neq 0$. -/
theorem idealError_eqlines_eps_ne_zero_paths {dGdξ Q : ℝ → ℝ → ℝ} {ε : ℝ → ℝ}
    {lam eps β R P₀ T₁ P' c : ℝ} (hP₀ : 0 < P₀) (hP' : 0 < P')
    (hQ : Q T₁ P' = exp ((eps * log (P' / P₀) - ε P') / (R * T₁)))
    (hdGdξ : dGdξ T₁ P' = lam + eps * log P' + β * T₁) : (Q T₁ P' = c ↔ (P' / P₀) ^ (eps /
      (R * T₁)) = c * exp (ε P' / (R * T₁))) ∧ (dGdξ T₁ P' = c ↔ lam + eps * log P' +
      β * T₁ = c) := idealError_eqlines_eps_ne_zero_paths_twoVar (ε₂ := fun _ p ↦ ε p) hP₀ hP'
    hQ hdGdξ

/-- `Lemma \label{eqlines2}` ($\varepsilon = 0$, two-variable error $\varepsilon_2$). -/
theorem idealError_eqlines_eps_eq_zero_twoVar {dGdξ Q ε₂ : ℝ → ℝ → ℝ} {dG₀ : ℝ → ℝ}
    {lam β sig R P₀ T₁ P' c : ℝ} (hR : R ≠ 0) (hP₀ : 0 < P₀) (hT₁ : 0 < T₁) (hP' : 0 < P')
    (hForm : ∀ P > 0, dGdξ T₁ P = lam + β * T₁ + sig * log T₁) (hQ₀ : Q T₁ P₀ = exp (-ε₂ T₁ P₀ /
      (R * T₁))) (hQ_pos : 0 < Q T₁ P') (hGibbs : ∀ P > 0, dGdξ T₁ P = dG₀ T₁ + R * T₁ *
      log (Q T₁ P) + ε₂ T₁ P) : Q T₁ P' = exp (-ε₂ T₁ P' / (R * T₁)) ∧ (Q T₁ P' = c ↔
      exp (-ε₂ T₁ P' / (R * T₁)) = c) ∧ (dGdξ T₁ P' = c ↔ lam + β * T₁ + sig * log T₁ = c) := by
  have hRT₁ := mul_ne_zero hR hT₁.ne'; have h1 := (hForm P' hP').trans (hForm P₀ hP₀).symm
  rw [hGibbs P' hP', hGibbs P₀ hP₀, hQ₀, Real.log_exp, mul_div_cancel₀ _ hRT₁] at h1
  have hQeq : Q T₁ P' = exp (-ε₂ T₁ P' / (R * T₁)) := by
    rw [← Real.exp_log hQ_pos]; congr 1; exact eq_div_of_mul_eq hRT₁ (by linarith)
  exact ⟨hQeq, by rw [hQeq], by rw [hForm P' hP']⟩

/-- `Lemma \label{eqlines2}` ($\varepsilon = 0$, pressure-only error $\varepsilon(P)$). -/
theorem idealError_eqlines_eps_eq_zero {dGdξ Q : ℝ → ℝ → ℝ} {dG₀ ε : ℝ → ℝ}
    {lam β sig R P₀ T₁ P' c : ℝ} (hR : R ≠ 0) (hP₀ : 0 < P₀) (hT₁ : 0 < T₁) (hP' : 0 < P')
    (hForm : ∀ P > 0, dGdξ T₁ P = lam + β * T₁ + sig * log T₁) (hQ₀ : Q T₁ P₀ = exp (-ε P₀ /
      (R * T₁))) (hQ_pos : 0 < Q T₁ P') (hGibbs : ∀ P > 0, dGdξ T₁ P = dG₀ T₁ + R * T₁ *
      log (Q T₁ P) + ε P) : Q T₁ P' = exp (-ε P' / (R * T₁)) ∧ (Q T₁ P' = c ↔
      exp (-ε P' / (R * T₁)) = c) ∧ (dGdξ T₁ P' = c ↔ lam + β * T₁ + sig * log T₁ = c) :=
  idealError_eqlines_eps_eq_zero_twoVar (ε₂ := fun _ p ↦ ε p) hR hP₀ hT₁ hP' hForm hQ₀ hQ_pos hGibbs
end EquilibriumLinesError

-- ## Lemma \label{rates} and Remark \label{atmospheric}

section GradientsAndRates
private lemma rpow_mul_exp_eq {eps R T P P₀ e : ℝ} (hR : R ≠ 0) (hT : T ≠ 0) (hP : 0 < P)
    (hP₀ : 0 < P₀) : (P / P₀) ^ (eps / (R * T)) * exp (-e / (R * T)) =
    exp ((eps * log (P / P₀) - e) / (R * T)) := by
  rw [Real.rpow_def_of_pos (div_pos hP hP₀), ← Real.exp_add]; congr 1; field_simp [hR, hT]; ring

private lemma hasDerivAt_log_div_const {P₀ P : ℝ} (hP₀ : 0 < P₀) (hP : 0 < P) :
    HasDerivAt (fun p ↦ log (p / P₀)) P⁻¹ P := (((hasDerivAt_id' P).div_const P₀).log
  (div_pos hP hP₀).ne').congr_deriv (by field_simp [hP₀.ne', hP.ne'])

private lemma exists_const_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f 0 t) : ∃ c : ℝ, ∀ t ∈ Ioo a b, f t = c :=
  ⟨f ((a + b) / 2), fun t ht ↦ isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo a b).isPreconnected
    (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ (hf s hs).deriv)
    ht ⟨by linarith, by linarith⟩⟩

/-- Gradient of $Q$ (`Lemma \label{rates}`, $\varepsilon \neq 0$, error $\varepsilon_2$). -/
theorem grad_Q_twoVar_eps_ne_zero {Q ε₂ : ℝ → ℝ → ℝ} {eps R P₀ T P dεT dεP : ℝ} (hR : R ≠ 0)
    (hP₀ : 0 < P₀) (hT : 0 < T) (hP : 0 < P) (hQ : ∀ T' > 0, ∀ P' > 0, Q T' P' = (P' / P₀) ^
      (eps / (R * T')) * exp (-ε₂ T' P' / (R * T'))) (hεT : HasDerivAt (fun t ↦ ε₂ t P) dεT T)
    (hεP : HasDerivAt (fun p ↦ ε₂ T p) dεP P) : partialFst (uncurry Q) (T, P) = ((-T * dεT -
      eps * log (P / P₀) + ε₂ T P) / (R * T ^ 2)) * ((P / P₀) ^ (eps / (R * T)) * exp (-ε₂ T P /
      (R * T))) ∧ partialSnd (uncurry Q) (T, P) = ((eps / P - dεP) / (R * T)) * ((P / P₀) ^
      (eps / (R * T)) * exp (-ε₂ T P / (R * T))) := by
  have hE := (rpow_mul_exp_eq (eps := eps) (e := ε₂ T P) hR hT.ne' hP hP₀).symm
  have hdT := (((((hasDerivAt_const T (eps * log (P / P₀))).fun_sub hεT).fun_div
    ((hasDerivAt_id' T).const_mul R) (mul_ne_zero hR hT.ne')).exp).congr_of_eventuallyEq
      (show (fun t ↦ Q t P) =ᶠ[𝓝 T] _ by
        filter_upwards [Ioi_mem_nhds hT] with t ht
        rw [hQ t ht P hP, rpow_mul_exp_eq hR ht.ne' hP hP₀])).deriv
  have hdP := ((((((hasDerivAt_log_div_const hP₀ hP).const_mul eps).fun_sub hεP).div_const
    (R * T)).exp).congr_of_eventuallyEq (show (fun p ↦ Q T p) =ᶠ[𝓝 P] _ by
      filter_upwards [Ioi_mem_nhds hP] with p hp
      rw [hQ T hT p hp, rpow_mul_exp_eq hR hT.ne' hp hP₀])).deriv
  refine ⟨by
      rw [partialFst_def]; change deriv (fun t ↦ Q t P) T = _; rw [hdT, hE]
      field_simp [hR, hT.ne']; ring,
    by
      rw [partialSnd_def]; change deriv (fun p ↦ Q T p) P = _; rw [hdP, hE]
      field_simp [hR, hT.ne', hP.ne']⟩

/-- Gradient of $Q(T, P) = e^{-\varepsilon_2(T, P) / (R T)}$ ($\varepsilon = 0$, two-variable). -/
theorem grad_Q_twoVar_eps_eq_zero {Q ε₂ : ℝ → ℝ → ℝ} {R T P dεT dεP : ℝ} (hR : R ≠ 0) (hT : 0 < T)
    (hQ : ∀ T' > 0, ∀ P' : ℝ, Q T' P' = exp (-ε₂ T' P' / (R * T')))
    (hεT : HasDerivAt (fun t ↦ ε₂ t P) dεT T) (hεP : HasDerivAt (fun p ↦ ε₂ T p) dεP P) :
    partialFst (uncurry Q) (T, P) = ((-T * dεT + ε₂ T P) / (R * T ^ 2)) * exp (-ε₂ T P / (R * T)) ∧
    partialSnd (uncurry Q) (T, P) = (-dεP / (R * T)) * exp (-ε₂ T P / (R * T)) := by
  have hdT := (((hεT.fun_neg.fun_div ((hasDerivAt_id' T).const_mul R)
    (mul_ne_zero hR hT.ne')).exp).congr_of_eventuallyEq (show (fun t ↦ Q t P) =ᶠ[𝓝 T] _ by
      filter_upwards [Ioi_mem_nhds hT] with t ht; exact hQ t ht P)).deriv
  have hdP := ((hεP.fun_neg.div_const (R * T)).exp.congr_of_eventuallyEq
    (Eventually.of_forall fun p ↦ hQ T hT p)).deriv
  refine ⟨by
      rw [partialFst_def]; change deriv (fun t ↦ Q t P) T = _; rw [hdT]
      field_simp [hR, hT.ne']; ring,
    by rw [partialSnd_def]; change deriv (fun p ↦ Q T p) P = _; rw [hdP]; field_simp [hR, hT.ne']⟩

/-- Ratio $(\partial Q / \partial P) / (\partial Q / \partial T)$ (`Lemma \label{rates}`). -/
theorem grad_Q_twoVar_ratio_eq {Q ε₂ : ℝ → ℝ → ℝ} {eps R P₀ T P dεT dεP : ℝ} (hR : R ≠ 0)
    (hP₀ : 0 < P₀) (hT : 0 < T) (hP : 0 < P) (hQ : ∀ T' > 0, ∀ P' > 0, Q T' P' = (P' / P₀) ^
      (eps / (R * T')) * exp (-ε₂ T' P' / (R * T'))) (hεT : HasDerivAt (fun t ↦ ε₂ t P) dεT T)
    (hεP : HasDerivAt (fun p ↦ ε₂ T p) dεP P) :
    partialSnd (uncurry Q) (T, P) / partialFst (uncurry Q) (T, P) =
      T * (eps / P - dεP) / (-T * dεT - eps * log (P / P₀) + ε₂ T P) := by
  obtain ⟨h1, h2⟩ := grad_Q_twoVar_eps_ne_zero hR hP₀ hT hP hQ hεT hεP
  by_cases hd : -T * dεT - eps * log (P / P₀) + ε₂ T P = 0
  · rw [h1, hd]; simp
  · rw [h2, h1]; field_simp [hR, hT.ne', hP.ne', hd,
      (mul_pos (Real.rpow_pos_of_pos (div_pos hP hP₀) _) (Real.exp_pos _)).ne']

/-- Gradient and $dP/dT$ ratio for $\varepsilon \neq 0$ with pressure-only $\varepsilon(P)$. -/
theorem grad_Q_error_eps_ne_zero {Q : ℝ → ℝ → ℝ} {ε : ℝ → ℝ} {eps R P₀ T P ε' : ℝ} (hR : R ≠ 0)
    (hP₀ : 0 < P₀) (hT : 0 < T) (hP : 0 < P) (hQ : ∀ T' > 0, ∀ P' > 0, Q T' P' = (P' / P₀) ^
      (eps / (R * T')) * exp (-ε P' / (R * T'))) (hε : HasDerivAt ε ε' P) :
    partialFst (uncurry Q) (T, P) = ((-eps * log (P / P₀) + ε P) / (R * T ^ 2)) * ((P / P₀) ^
      (eps / (R * T)) * exp (-ε P / (R * T))) ∧ partialSnd (uncurry Q) (T, P) = ((eps / P -
      ε') / (R * T)) * ((P / P₀) ^ (eps / (R * T)) * exp (-ε P / (R * T))) ∧ partialSnd
      (uncurry Q) (T, P) / partialFst (uncurry Q) (T, P) = T * (eps / P - ε') /
      (-eps * log (P / P₀) + ε P) := by
  have ht := hasDerivAt_const T (ε P)
  obtain ⟨h1, h2⟩ := grad_Q_twoVar_eps_ne_zero (ε₂ := fun _ p ↦ ε p) hR hP₀ hT hP hQ ht hε
  have h3 := grad_Q_twoVar_ratio_eq (ε₂ := fun _ p ↦ ε p) hR hP₀ hT hP hQ ht hε
  simp only [mul_zero, zero_sub, ← neg_mul] at h1 h3; exact ⟨h1, h2, h3⟩

/-- Gradient of $Q(T, P) = (P / P^\circ)^{\varepsilon / (R T)}$ when $\varepsilon(P) = 0$. -/
theorem grad_Q_error_zero_eps {Q : ℝ → ℝ → ℝ} {eps R P₀ T P : ℝ} (hR : R ≠ 0) (hP₀ : 0 < P₀)
    (hT : 0 < T) (hP : 0 < P) (hQ : ∀ T' > 0, ∀ P' > 0, Q T' P' = (P' / P₀) ^ (eps / (R * T'))) :
    partialFst (uncurry Q) (T, P) = (-eps * log (P / P₀) / (R * T ^ 2)) *
      (P / P₀) ^ (eps / (R * T)) ∧ partialSnd (uncurry Q) (T, P) = (eps / (R * T * P)) *
      (P / P₀) ^ (eps / (R * T)) := by
  have h := grad_Q_error_eps_ne_zero (ε := fun _ ↦ 0) (ε' := 0) hR hP₀ hT hP
    (fun T' hT' P' hP' ↦ by simpa using hQ T' hT' P' hP') (hasDerivAt_const P 0)
  exact ⟨by simpa using h.1, by simpa [div_div, mul_comm, mul_left_comm, mul_assoc] using h.2.1⟩

/-- Gradient and $dP/dT$ ratio for $\varepsilon = 0$ and pressure-only $\varepsilon(P)$. -/
theorem grad_Q_error_eps_zero {Q : ℝ → ℝ → ℝ} {ε : ℝ → ℝ} {R T P ε' : ℝ} (hR : R ≠ 0) (hT : 0 < T)
    (hQ : ∀ T' > 0, ∀ P' : ℝ, Q T' P' = exp (-ε P' / (R * T'))) (hε : HasDerivAt ε ε' P) :
    partialFst (uncurry Q) (T, P) = (ε P / (R * T ^ 2)) * exp (-ε P / (R * T)) ∧
    partialSnd (uncurry Q) (T, P) = (-ε' / (R * T)) * exp (-ε P / (R * T)) ∧
    partialSnd (uncurry Q) (T, P) / partialFst (uncurry Q) (T, P) = -(ε' * T) / ε P := by
  obtain ⟨h1, h2⟩ := grad_Q_twoVar_eps_eq_zero (ε₂ := fun _ p ↦ ε p) hR hT hQ
    (hasDerivAt_const T (ε P)) hε
  simp only [mul_zero, zero_add] at h1; refine ⟨h1, h2, ?_⟩; by_cases hεP : ε P = 0
  · simp [h1, hεP]
  · rw [h2, h1]; field_simp [hR, hT.ne', hεP, (Real.exp_pos (-ε P / (R * T))).ne']

/-- Reaction extent rate along a feasible path at velocity $\lambda (\cos\theta, \sin\theta)$. -/
theorem extentRate_eq_grad_dot_div {ι : Type*} [Fintype ι] {ν : ι → ℝ} {Q : ℝ → ℝ → ℝ}
    {γ : ℝ → ℝ × ℝ × (ι → ℝ)} {Ω : Set (ℝ × ℝ)} {ξ : ℝ → ℝ} {ξ' lam θ : ℝ}
    (hγ : IsFeasiblePath ν Q γ) (hΩ : IsOpen Ω) (hQ_cd : ContDiffOn ℝ 1 (uncurry Q) Ω)
    (hp₀ : ((γ 0).1, (γ 0).2.1) ∈ Ω) (hT' : HasDerivWithinAt (fun t ↦ (γ t).1)
      (lam * cos θ) (Icc 0 1) 0) (hP' : HasDerivWithinAt (fun t ↦ (γ t).2.1) (lam * sin θ)
      (Icc 0 1) 0) (hξ0 : ξ 0 = 0) (hξ_eq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, (γ t).2.2 i =
      (γ 0).2.2 i + ξ t * ν i) (hξ' : HasDerivWithinAt ξ ξ' (Icc 0 1) 0) (hν : ν ≠ 0)
    (hnc : ¬ ∃ k : ℝ, ∀ i, (γ 0).2.2 i = k * ν i) : ξ' = lam * (partialFst (uncurry Q)
      ((γ 0).1, (γ 0).2.1) * cos θ + partialSnd (uncurry Q) ((γ 0).1, (γ 0).2.1) * sin θ) /
      (Q (γ 0).1 (γ 0).2.1 * ((∑ i : ι, ν i ^ 2 / (γ 0).2.2 i) - (∑ i : ι, ν i) ^ 2 /
        (∑ i : ι, (γ 0).2.2 i))) := by
  have hν_ne : Nonempty ι := let ⟨i₀, _⟩ := Function.ne_iff.mp hν; ⟨i₀⟩
  have hn₀ := (hγ.2.1 0 (left_mem_Icc.mpr zero_le_one)).2.2
  have hQ₀ := hγ.2.2.2 0 (left_mem_Icc.mpr zero_le_one)
  have hLHS : HasDerivWithinAt (fun t ↦ Q (γ t).1 (γ t).2.1) (lam * (partialFst (uncurry Q)
      ((γ 0).1, (γ 0).2.1) * cos θ + partialSnd (uncurry Q) ((γ 0).1, (γ 0).2.1) * sin θ))
      (Icc 0 1) 0 := by
    have hf := ((hQ_cd.hasFDerivAt_of_partial_real hΩ hp₀).hasFDerivWithinAt.comp 0
      (hT'.prodMk hP') (mapsTo_univ _ _)).hasDerivWithinAt
    exact hf.congr_deriv (by simp [smul_eq_mul]; ring)
  have hRHS : HasDerivWithinAt (fun t ↦ Q (γ t).1 (γ t).2.1)
      (Q (γ 0).1 (γ 0).2.1 * ((∑ i : ι, ν i ^ 2 / (γ 0).2.2 i) -
        (∑ i : ι, ν i) ^ 2 / (∑ i : ι, (γ 0).2.2 i)) * ξ') (Icc 0 1) 0 := by
    have hg := (hasDerivAt_activityQuotient_moleFraction (n₀ := (γ 0).2.2) (ν := ν) (ξ := 0)
      (by simpa using hn₀)).comp_hasDerivWithinAt_of_eq 0 hξ' hξ0.symm
    exact (hg.congr (fun t ht ↦ by rw [hγ.2.2.2 t ht]; congr 2; ext i; exact hξ_eq t ht i)
      (by simp [hξ0, hQ₀])).congr_deriv (by simp [hQ₀])
  have hud := uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one)
  exact eq_div_of_mul_eq (mul_pos (hQ₀ ▸ activityQuotient_pos (moleFraction_pos hn₀) ν)
    (sum_sq_div_sub_sq_sum_div_pos hn₀ hν hnc)).ne'
      (by linarith [(hLHS.derivWithin hud).symm.trans (hRHS.derivWithin hud)])

/-- Maximal reaction rate bound and parallel-gradient optimality (`Lemma \label{rates}`). -/
theorem maximal_reaction_direction_parallel {ι : Type*} [Fintype ι] {ν : ι → ℝ} {Q : ℝ → ℝ → ℝ}
    {γ : ℝ → ℝ × ℝ × (ι → ℝ)} {Ω : Set (ℝ × ℝ)} {ξ : ℝ → ℝ} {ξ' lam θ : ℝ}
    (hγ : IsFeasiblePath ν Q γ) (hΩ : IsOpen Ω) (hQ_cd : ContDiffOn ℝ 1 (uncurry Q) Ω)
    (hp₀ : ((γ 0).1, (γ 0).2.1) ∈ Ω) (hlam : 0 < lam) (hT' : HasDerivWithinAt (fun t ↦ (γ t).1)
      (lam * cos θ) (Icc 0 1) 0) (hP' : HasDerivWithinAt (fun t ↦ (γ t).2.1) (lam * sin θ)
      (Icc 0 1) 0) (hξ0 : ξ 0 = 0) (hξ_eq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, (γ t).2.2 i =
      (γ 0).2.2 i + ξ t * ν i) (hξ' : HasDerivWithinAt ξ ξ' (Icc 0 1) 0) (hν : ν ≠ 0)
    (hnc : ¬ ∃ k : ℝ, ∀ i, (γ 0).2.2 i = k * ν i) (hg_ne : (partialFst (uncurry Q)
      ((γ 0).1, (γ 0).2.1), partialSnd (uncurry Q) ((γ 0).1, (γ 0).2.1)) ≠ 0) :
    let g : ℝ × ℝ := (partialFst (uncurry Q) ((γ 0).1, (γ 0).2.1), partialSnd (uncurry Q)
      ((γ 0).1, (γ 0).2.1))
    let S : ℝ := (∑ i : ι, ν i ^ 2 / (γ 0).2.2 i) - (∑ i : ι, ν i) ^ 2 / (∑ i : ι, (γ 0).2.2 i)
    |ξ'| ≤ lam * sqrt (g.1 ^ 2 + g.2 ^ 2) / (Q (γ 0).1 (γ 0).2.1 * S) ∧ (|ξ'| = lam *
      sqrt (g.1 ^ 2 + g.2 ^ 2) / (Q (γ 0).1 (γ 0).2.1 * S) ↔ (cos θ, sin θ) =
      (sqrt (g.1 ^ 2 + g.2 ^ 2))⁻¹ • g ∨
      (cos θ, sin θ) = -((sqrt (g.1 ^ 2 + g.2 ^ 2))⁻¹ • g)) := by
  intro g S; have hν_ne : Nonempty ι := let ⟨i₀, _⟩ := Function.ne_iff.mp hν; ⟨i₀⟩
  have hn₀ := (hγ.2.1 0 (left_mem_Icc.mpr zero_le_one)).2.2
  have hQS := mul_pos ((hγ.2.2.2 0 (left_mem_Icc.mpr zero_le_one)).symm ▸
    activityQuotient_pos (moleFraction_pos hn₀) ν) (sum_sq_div_sub_sq_sum_div_pos hn₀ hν hnc)
  rw [show |ξ'| = lam * |g.1 * cos θ + g.2 * sin θ| / (Q (γ 0).1 (γ 0).2.1 * S) by
    rw [extentRate_eq_grad_dot_div hγ hΩ hQ_cd hp₀ hT' hP' hξ0 hξ_eq hξ' hν hnc,
      abs_div, abs_mul, abs_of_pos hlam, abs_of_pos hQS]]
  refine ⟨div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (inner_unit_abs_le_norm g θ) hlam.le) hQS.le, ?_⟩
  simp_rw [div_eq_mul_inv]; exact (mul_left_inj' (inv_ne_zero hQS.ne')).trans
    ((mul_right_inj' hlam.ne').trans (inner_unit_abs_eq_norm_iff hg_ne θ))

/-- Implicit integral curve for $\nabla Q$ ($\varepsilon \neq 0$, `Lemma \label{rates}`). -/
theorem integralCurve_implicit_of_eps_ne_zero {T P ε ε' F : ℝ → ℝ} {eps R P₀ a b : ℝ}
    (hab : a < b) (hR : R ≠ 0) (hT_pos : ∀ t ∈ Ioo a b, 0 < T t) (hP_pos : ∀ t ∈ Ioo a b, 0 < P t)
    (hT_d : ∀ t ∈ Ioo a b, HasDerivAt T (((-eps * log (P t / P₀) + ε (P t)) /
      (R * T t ^ 2)) * ((P t / P₀) ^ (eps / (R * T t)) * exp (-ε (P t) / (R * T t)))) t)
    (hP_d : ∀ t ∈ Ioo a b, HasDerivAt P (((eps / P t - ε' (P t)) / (R * T t)) *
      ((P t / P₀) ^ (eps / (R * T t)) * exp (-ε (P t) / (R * T t)))) t)
    (hden : ∀ t ∈ Ioo a b, P t * ε' (P t) - eps ≠ 0)
    (hF : ∀ t ∈ Ioo a b, HasDerivAt F ((eps * P t * log (P t / P₀) - P t * ε (P t)) /
      (P t * ε' (P t) - eps)) (P t)) : ∃ c : ℝ, ∀ t ∈ Ioo a b, F (P t) = T t ^ 2 / 2 + c := by
  obtain ⟨c, hc⟩ := exists_const_of_hasDerivAt_zero (f := fun s ↦ F (P s) - T s ^ 2 / 2) hab
    fun t ht ↦ (((hF t ht).comp t (hP_d t ht)).fun_sub (((hT_d t ht).fun_pow 2).div_const
      2)).congr_deriv (by
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        field_simp [hR, (hT_pos t ht).ne', (hP_pos t ht).ne', hden t ht]; ring)
  exact ⟨c, fun t ht ↦ by linarith [hc t ht]⟩

/-- Implicit integral curve when $\varepsilon(P) = 0$ (`Lemma \label{rates}`). -/
theorem integralCurve_implicit_of_zero_error {T P : ℝ → ℝ} {eps R P₀ a b : ℝ} (hab : a < b)
    (hR : R ≠ 0) (hP₀ : 0 < P₀) (hT_pos : ∀ t ∈ Ioo a b, 0 < T t) (hP_pos : ∀ t ∈ Ioo a b, 0 < P t)
    (hT_d : ∀ t ∈ Ioo a b, HasDerivAt T ((-eps * log (P t / P₀) / (R * T t ^ 2)) *
      (P t / P₀) ^ (eps / (R * T t))) t) (hP_d : ∀ t ∈ Ioo a b, HasDerivAt P
      ((eps / (R * T t * P t)) * (P t / P₀) ^ (eps / (R * T t))) t) :
    ∃ c : ℝ, ∀ t ∈ Ioo a b, P t ^ 2 * (log (P t) / 2 - log P₀ / 2 - 1 / 4) + T t ^ 2 / 2 = c := by
  refine exists_const_of_hasDerivAt_zero (f := fun s ↦ P s ^ 2 * (log (P s) / 2 - log P₀ / 2 -
    1 / 4) + T s ^ 2 / 2) hab fun t ht ↦ ?_
  have hlog := ((((hP_d t ht).log (hP_pos t ht).ne').div_const 2).sub_const (log P₀ / 2)).sub_const
    (1 / 4)
  refine ((((hP_d t ht).fun_pow 2).fun_mul hlog).fun_add
    (((hT_d t ht).fun_pow 2).div_const 2)).congr_deriv (by
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      rw [Real.log_div (hP_pos t ht).ne' hP₀.ne']; field_simp [hR, (hT_pos t ht).ne',
        (hP_pos t ht).ne']; ring)

/-- Implicit integral curve when $\varepsilon = 0$ (`Lemma \label{rates}`). -/
theorem integralCurve_implicit_of_eps_zero {T P ε ε' F : ℝ → ℝ} {R a b : ℝ} (hab : a < b)
    (hR : R ≠ 0) (hT_pos : ∀ t ∈ Ioo a b, 0 < T t)
    (hT_d : ∀ t ∈ Ioo a b, HasDerivAt T ((ε (P t) / (R * T t ^ 2)) * exp (-ε (P t) / (R * T t))) t)
    (hP_d : ∀ t ∈ Ioo a b, HasDerivAt P ((-ε' (P t) / (R * T t)) * exp (-ε (P t) / (R * T t))) t)
    (hden : ∀ t ∈ Ioo a b, ε' (P t) ≠ 0)
    (hF : ∀ t ∈ Ioo a b, HasDerivAt F (ε (P t) / ε' (P t)) (P t)) :
    ∃ c : ℝ, ∀ t ∈ Ioo a b, F (P t) + T t ^ 2 / 2 = c :=
  exists_const_of_hasDerivAt_zero (f := fun s ↦ F (P s) + T s ^ 2 / 2) hab fun t ht ↦
    (((hF t ht).comp t (hP_d t ht)).fun_add (((hT_d t ht).fun_pow 2).div_const 2)).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
          field_simp [hR, (hT_pos t ht).ne', hden t ht]; ring)

/-- Local Picard–Lindelöf existence of an integral curve for $\nabla Q$ (`Lemma \label{rates}`). -/
theorem exists_maximalReaction_curve {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {Q : ℝ → ℝ → ℝ}
    (hQ_cd : ContDiffOn ℝ 2 (uncurry Q) Ω) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Ω) :
    ∃ T P : ℝ → ℝ, T 0 = p₀.1 ∧ P 0 = p₀.2 ∧ ∃ δ > 0, ∀ t ∈ Ioo (-δ) δ, (T t, P t) ∈ Ω ∧
      HasDerivAt T (partialFst (uncurry Q) (T t, P t)) t ∧
      HasDerivAt P (partialSnd (uncurry Q) (T t, P t)) t := by
  have hQ_cd' : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) (uncurry Q) Ω := hQ_cd.of_le (by norm_num)
  have hG_at := ((hQ_cd'.partialFst hΩ).prodMk (hQ_cd'.partialSnd hΩ)).contDiffAt
    (hΩ.mem_nhds hp₀)
  obtain ⟨α, hα0, δ, hδ_pos, hα⟩ :=
    hG_at.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ p₀ hp₀
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.continuousAt_iff.mp
    (hα 0 (by simp [hδ_pos])).continuousAt r hr_pos
  refine ⟨fun t ↦ (α t).1, fun t ↦ (α t).2, congrArg Prod.fst hα0, congrArg Prod.snd hα0,
    min δ δ₁, lt_min hδ_pos hδ₁_pos, fun t ht ↦ ?_⟩
  have ht_δ : t ∈ Ioo (0 - δ) (0 + δ) :=
    ⟨by linarith [ht.1, min_le_left δ δ₁], by linarith [ht.2, min_le_left δ δ₁]⟩
  have ht_δ₁ : dist t 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1, min_le_right δ δ₁], by linarith [ht.2, min_le_right δ δ₁]⟩
  exact ⟨hr_sub (hα0 ▸ hδ₁_sub ht_δ₁), (hα t ht_δ).fst, (hα t ht_δ).snd⟩

/-- $P^\circ$-dependence of maximal curves ($\varepsilon(P) = 0$, `Remark \label{atmospheric}`). -/
theorem maximalReaction_depends_on_stdPressure {eps R P₀₁ P₀₂ T P : ℝ} (hR : R ≠ 0) (heps : eps ≠ 0)
    (hT : 0 < T) (hP : 0 < P) (hP₀₁ : 0 < P₀₁) (hP₀₂ : 0 < P₀₂) (hne : P₀₁ ≠ P₀₂) :
    ((-eps * log (P₀₁ / P₀₁) / (R * T ^ 2)) * (P₀₁ / P₀₁) ^ (eps / (R * T)) = 0 ∧
     (-eps * log (P₀₁ / P₀₂) / (R * T ^ 2)) * (P₀₁ / P₀₂) ^ (eps / (R * T)) ≠ 0) ∧
    (P ≠ P₀₁ → P ≠ P₀₂ → -(T / (P * log (P / P₀₁))) ≠ -(T / (P * log (P / P₀₂)))) := by
  have hlog_ne (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) : log (x / y) ≠ 0 := fun h0 ↦
    (Real.log_eq_zero.mp h0).elim (fun h ↦ (div_pos hx hy).ne' h) fun h ↦ h.elim
      (fun h ↦ hxy ((div_eq_one_iff_eq hy.ne').mp h)) fun h ↦ by linarith [div_pos hx hy]
  refine ⟨⟨by simp, mul_ne_zero (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr heps)
    (hlog_ne P₀₁ P₀₂ hP₀₁ hP₀₂ hne)) (mul_ne_zero hR (pow_ne_zero 2 hT.ne')))
    (Real.rpow_pos_of_pos (div_pos hP₀₁ hP₀₂) _).ne'⟩, fun h1 h2 heq ↦ hne ?_⟩
  have hdiv := Real.log_injOn_pos (div_pos hP hP₀₁) (div_pos hP hP₀₂) (by
    have heq' : T / (P * log (P / P₀₁)) = T / (P * log (P / P₀₂)) := by linarith
    field_simp [hT.ne', hP.ne', hlog_ne P P₀₁ hP hP₀₁ h1, hlog_ne P P₀₂ hP hP₀₂ h2] at heq'
    linarith)
  field_simp [hP₀₁.ne', hP₀₂.ne'] at hdiv; exact hdiv.symm
end GradientsAndRates

-- ## Section 3: Electrochemistry with Error Terms and Ideal Solution

section IdealElectrochemistryError
/-- Generalized Nernst equation with error $\varepsilon_2$ and $n_e \neq 0$. -/
theorem idealError_nernst_general {dG_chem Q E ε₂ : ℝ → ℝ → ℝ} {dG₀ E₀ : ℝ → ℝ}
    {R F nₑ T P P₀ : ℝ} (hR : R ≠ 0) (hT : T ≠ 0) (hnₑ : nₑ ≠ 0) (hF : F ≠ 0)
    (hQ₀ : Q T P₀ = exp (-ε₂ T P₀ / (R * T))) (hEl_P : dG_chem T P + nₑ * E T P * F = 0)
    (hEl_P₀ : dG_chem T P₀ + nₑ * E₀ T * F = 0) (hGibbs : dG_chem T P = dG₀ T + R * T *
      log (Q T P) + ε₂ T P) (hGibbs₀ : dG_chem T P₀ = dG₀ T + R * T * log (Q T P₀) + ε₂ T P₀) :
    E T P - E₀ T = -(R * T * log (Q T P)) / (nₑ * F) - ε₂ T P / (nₑ * F) := by
  have hG₀ : dG_chem T P₀ = dG₀ T := by
    rw [hGibbs₀, hQ₀, Real.log_exp]; field_simp [mul_ne_zero hR hT]; ring
  rw [← sub_div]; exact eq_div_of_mul_eq (mul_ne_zero hnₑ hF) (by linarith)

/-- Standard-cell Nernst equation with pressure-only error $\varepsilon(P)$. -/
theorem nernst_standardCell_with_error {dG_chem Q E : ℝ → ℝ → ℝ} {dG₀ E₀ ε : ℝ → ℝ}
    {R F T P P₀ : ℝ} (hR : R ≠ 0) (hT : T ≠ 0) (hF : F ≠ 0) (hQ₀ : Q T P₀ = exp (-ε P₀ /
      (R * T))) (hEl_P : dG_chem T P + 2 * E T P * F = 0) (hEl_P₀ : dG_chem T P₀ +
      2 * E₀ T * F = 0) (hGibbs : dG_chem T P = dG₀ T + R * T * log (Q T P) + ε P)
    (hGibbs₀ : dG_chem T P₀ = dG₀ T + R * T * log (Q T P₀) + ε P₀) : E T P - E₀ T =
      -(R * T * log (Q T P)) / (2 * F) - ε P / (2 * F) := idealError_nernst_general
    (ε₂ := fun _ p ↦ ε p) hR hT two_ne_zero hF hQ₀ hEl_P hEl_P₀ hGibbs hGibbs₀

/-- Generalized $\Delta G^\circ = n_e F (E - E^\circ)$ at equilibrium. -/
theorem idealError_stdGibbsChange_eq_nernst_diff {dG_chem Q E ε₂ : ℝ → ℝ → ℝ} {dG₀ E₀ : ℝ → ℝ}
    {R F nₑ T P P₀ : ℝ} (hR : R ≠ 0) (hT : T ≠ 0) (hnₑ : nₑ ≠ 0) (hF : F ≠ 0)
    (hQ₀ : Q T P₀ = exp (-ε₂ T P₀ / (R * T))) (hEl_P : dG_chem T P + nₑ * E T P * F = 0)
    (hEl_P₀ : dG_chem T P₀ + nₑ * E₀ T * F = 0) (hGibbs : dG_chem T P = dG₀ T + R * T *
      log (Q T P) + ε₂ T P) (hGibbs₀ : dG_chem T P₀ = dG₀ T + R * T * log (Q T P₀) + ε₂ T P₀)
    (hChem : IsChemicalEquilibrium dG_chem T P) : dG₀ T = nₑ * F * (E T P - E₀ T) := by
  rw [isChemicalEquilibrium_def] at hChem
  rw [idealError_nernst_general hR hT hnₑ hF hQ₀ hEl_P hEl_P₀ hGibbs hGibbs₀]
  field_simp [hnₑ, hF]; linarith

/-- Standard-cell $\Delta G^\circ = 2 F (E - E^\circ)$ with $\varepsilon(P)$. -/
theorem stdGibbsChange_eq_nernst_diff_with_error {dG_chem Q E : ℝ → ℝ → ℝ} {dG₀ E₀ ε : ℝ → ℝ}
    {R F T P P₀ : ℝ} (hR : R ≠ 0) (hT : T ≠ 0) (hF : F ≠ 0) (hQ₀ : Q T P₀ = exp (-ε P₀ /
      (R * T))) (hEl_P : dG_chem T P + 2 * E T P * F = 0) (hEl_P₀ : dG_chem T P₀ +
      2 * E₀ T * F = 0) (hGibbs : dG_chem T P = dG₀ T + R * T * log (Q T P) + ε P)
    (hGibbs₀ : dG_chem T P₀ = dG₀ T + R * T * log (Q T P₀) + ε P₀)
    (hChem : IsChemicalEquilibrium dG_chem T P) : dG₀ T = 2 * F * (E T P - E₀ T) :=
  idealError_stdGibbsChange_eq_nernst_diff (ε₂ := fun _ p ↦ ε p) hR hT two_ne_zero hF hQ₀
    hEl_P hEl_P₀ hGibbs hGibbs₀ hChem

/-- Extent-derivative vs. potential equality (`\label{allt2}`, $n_e \neq 0$). -/
theorem extentDeriv_eq_iff_potential_eq_of_ne_zero {dGdξ dG_chem E : ℝ → ℝ → ℝ} {E₀ : ℝ → ℝ}
    {nₑ F T₁ P₁ P₀ : ℝ} (hnₑ : nₑ ≠ 0) (hF : F ≠ 0) (hP_indep : dG_chem T₁ P₁ = dG_chem T₁ P₀)
    (hEl_P : dGdξ T₁ P₁ = dG_chem T₁ P₁ + nₑ * E T₁ P₁ * F) (hEl_P₀ : dGdξ T₁ P₀ = dG_chem T₁ P₀ +
      nₑ * E₀ T₁ * F) : dGdξ T₁ P₁ = dGdξ T₁ P₀ ↔ E T₁ P₁ = E₀ T₁ := by
  rw [hEl_P, hEl_P₀, hP_indep, add_left_cancel_iff, mul_left_inj' hF, mul_right_inj' hnₑ]

/-- Standard-cell `Lemma \label{allt2}` ($\varepsilon = 0$): extent derivative vs. $E$. -/
theorem extentDeriv_eq_iff_potential_eq_of_eps_zero_with_error {dGdξ dG_chem E : ℝ → ℝ → ℝ}
    {E₀ : ℝ → ℝ} {lam β sig F T₁ P₁ P₀ : ℝ} (hF : F ≠ 0) (hP₁ : 0 < P₁) (hP₀ : 0 < P₀)
    (hForm : ∀ P > 0, dG_chem T₁ P = lam + β * T₁ + sig * log T₁) (hEl_P : dGdξ T₁ P₁ =
      dG_chem T₁ P₁ + 2 * E T₁ P₁ * F) (hEl_P₀ : dGdξ T₁ P₀ = dG_chem T₁ P₀ + 2 * E T₁ P₀ * F)
    (hE₀ : E T₁ P₀ = E₀ T₁) : dGdξ T₁ P₁ = dGdξ T₁ P₀ ↔ E T₁ P₁ = E T₁ P₀ ∧ E T₁ P₀ = E₀ T₁ := by
  have h1 := extentDeriv_eq_iff_potential_eq_of_ne_zero (E₀ := fun _ ↦ E T₁ P₀) two_ne_zero hF
    ((hForm P₁ hP₁).trans (hForm P₀ hP₀).symm) hEl_P hEl_P₀
  exact ⟨fun h ↦ ⟨h1.mp h, hE₀⟩, fun ⟨h, _⟩ ↦ h1.mpr h⟩

/-- General electrochemical potential difference ($\varepsilon_2$). -/
theorem idealError_electrochem_potential_diff {dGdξ dG_chem Q E ε₂ : ℝ → ℝ → ℝ} {dG₀ E₀ : ℝ → ℝ}
    {R F nₑ T₁ P₁ P₀ : ℝ} (hR : R ≠ 0) (hT₁ : T₁ ≠ 0) (hQ₀ : Q T₁ P₀ = exp (-ε₂ T₁ P₀ / (R * T₁)))
    (hEl_P : dGdξ T₁ P₁ = dG_chem T₁ P₁ + nₑ * E T₁ P₁ * F)
    (hEl_P₀ : dGdξ T₁ P₀ = dG_chem T₁ P₀ + nₑ * E₀ T₁ * F)
    (hGibbs : dG_chem T₁ P₁ = dG₀ T₁ + R * T₁ * log (Q T₁ P₁) + ε₂ T₁ P₁)
    (hGibbs₀ : dG_chem T₁ P₀ = dG₀ T₁ + R * T₁ * log (Q T₁ P₀) + ε₂ T₁ P₀) :
    nₑ * F * (E T₁ P₁ - E₀ T₁) = dGdξ T₁ P₁ - dGdξ T₁ P₀ - R * T₁ * log (Q T₁ P₁) - ε₂ T₁ P₁ := by
  have hG₀ : dG_chem T₁ P₀ = dG₀ T₁ := by
    rw [hGibbs₀, hQ₀, Real.log_exp]; field_simp [mul_ne_zero hR hT₁]; ring
  linarith

/-- Standard-cell potential difference ($\varepsilon(P)$). -/
theorem electrochem_potential_diff_standardCell_with_error {dGdξ dG_chem Q E : ℝ → ℝ → ℝ}
    {dG₀ E₀ ε : ℝ → ℝ} {R F T₁ P₁ P₀ : ℝ} (hR : R ≠ 0) (hT₁ : T₁ ≠ 0) (hQ₀ : Q T₁ P₀ = exp (-ε P₀ /
      (R * T₁))) (hEl_P : dGdξ T₁ P₁ = dG_chem T₁ P₁ + 2 * E T₁ P₁ * F)
    (hEl_P₀ : dGdξ T₁ P₀ = dG_chem T₁ P₀ + 2 * E₀ T₁ * F) (hGibbs : dG_chem T₁ P₁ = dG₀ T₁ +
      R * T₁ * log (Q T₁ P₁) + ε P₁) (hGibbs₀ : dG_chem T₁ P₀ = dG₀ T₁ + R * T₁ * log (Q T₁ P₀) +
      ε P₀) : 2 * F * (E T₁ P₁ - E₀ T₁) = dGdξ T₁ P₁ - dGdξ T₁ P₀ - R * T₁ * log (Q T₁ P₁) -
      ε P₁ := idealError_electrochem_potential_diff (ε₂ := fun _ p ↦ ε p) hR hT₁ hQ₀ hEl_P
    hEl_P₀ hGibbs hGibbs₀
end IdealElectrochemistryError

end Papers.arxiv_2209_12363
