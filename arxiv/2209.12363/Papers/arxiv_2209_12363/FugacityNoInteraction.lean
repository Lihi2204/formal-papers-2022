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
public import Papers.arxiv_2209_12363.DiluteNoInteraction

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dilute Solutions with Fugacity and No Solvent Interaction; Final Electrochemistry

Formalization of Sections `\label{fug1}` (`main.tex` lines 3099–3256) and `\label{final}`
(`main.tex` lines 3258–3317) of Tristram de Piro, *Equilibria in Electrochemistry and Maximal
Rates of Reaction* (`arXiv:2209.12363`) under standard Lean axioms.

## Main declarations

* `fugacityNoInt_isDynamicEqPath_iff_W`, `fugacityNoInt_isDynamicEqPath_iff_const_b₀`,
  `fugacityNoInt_isDynamicEqPath_iff_Z`, `fugacityNoInt_ideal_standardCell_equiv`,
  `fugacityNoInt_ideal_eqlines_eps_zero`, `fugacityNoInt_Z_ideal_standardCell`,
  `fugacityNoInt_Z_ideal_vantHoff`, `fugacityNoInt_Z_ideal_eqlines`,
  `fugacityNoInt_extentDeriv_eq`, `fugacityNoInt_equivalences`,
  `fugacityNoInt_vantHoff_and_levelSetD`, `fugacityNoInt_eqlines_eps_ne_zero`,
  `fugacityNoInt_eqlines_eps_eq_zero`, `fugacityNoInt_grad_W_eps_ne_zero`,
  `fugacityNoInt_grad_W_eps_eq_zero`: fixed-solvent fugacity results for $W$ and $Z$
  (`\label{fugacity2nointeraction}`–`\label{fugacity9nointeraction}`).
* `noInteraction_extentDeriv_electrochem_cell`, `efi11_nernst_standardCell`,
  `efi21_stdGibbsChange_eq_nernst_diff`, `efi31_extentDeriv_eq_iff_potential_eq`,
  `efi41_electrochem_potential_diff`, `fugacityNoInt_strategy_synthesis`: standard-cell
  electrochemistry (`nₑ = 2`) and strategy synthesis with $W$ (`\label{efi11}`–`\label{efi41}`).
-/

@[expose] public section

namespace Papers.arxiv_2209_12363

open Filter MeasureTheory Set
open Real (exp log)
open Function (uncurry)
open scoped Topology

-- ## Section 4: Dilute Solutions with Fugacity and No Solvent Interaction

section FugacityNoInteraction
/-- `Lemma \label{fugacity2nointeraction}`: unconditional 3-way equivalence for $W$. -/
theorem fugacityNoInt_isDynamicEqPath_iff_W {ι : Type*} [Fintype ι] {ν : ι → ℝ} {W : ℝ → ℝ → ℝ}
    {γ : ℝ → ℝ × ℝ × ℝ × (ι → ℝ)} (hγ : IsSolventFeasiblePath false ν W γ) :
    (IsSolventDynamicEquilibriumPath false ν W γ ↔ ∃ f > 0, ∀ t ∈ Icc (0 : ℝ) 1, ((γ t).1,
      (γ t).2.1) ∈ levelSetC W f) ∧ ((∃ f > 0, ∀ t ∈ Icc (0 : ℝ) 1, ((γ t).1, (γ t).2.1) ∈
      levelSetC W f) ↔ ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (fun s ↦ W (γ s).1 (γ s).2.1) (Icc 0 1)
      t = 0) := noInteraction_isDynamicEqPath_iff_W hγ

/-- `Lemma \label{fugacity1}`: unconditional 3-way eq. for constant $b_0 > 0$, $Z = b_0 W$. -/
theorem fugacityNoInt_isDynamicEqPath_iff_const_b₀ {ι : Type*} [Fintype ι] {ν : ι → ℝ} {b₀ : ℝ}
    (hb₀ : 0 < b₀) {Z W : ℝ → ℝ → ℝ} (hZ : ∀ T P, Z T P = b₀ * W T P) {γ : ℝ → ℝ × ℝ × ℝ ×
    (ι → ℝ)} (hγ : IsSolventFeasiblePath false ν W γ) : (IsSolventDynamicEquilibriumPath false ν
      W γ ↔ ∃ f > 0, ∀ t ∈ Icc (0 : ℝ) 1, ((γ t).1, (γ t).2.1) ∈ levelSetC Z f) ∧ ((∃ f > 0, ∀ t ∈
      Icc (0 : ℝ) 1, ((γ t).1, (γ t).2.1) ∈ levelSetC Z f) ↔ ∀ t ∈ Icc (0 : ℝ) 1, derivWithin
      (fun s ↦ Z (γ s).1 (γ s).2.1) (Icc 0 1) t = 0) :=
  noInteraction_isDynamicEqPath_iff_const_a₀ hb₀ hZ hγ

/-- `Lemma \label{fugacity2}`: unconditional 3-way equivalence for $Z = x_0 W$. -/
theorem fugacityNoInt_isDynamicEqPath_iff_Z {ι : Type*} [Fintype ι] {ν : ι → ℝ} {Z : ℝ → ℝ → ℝ}
    {γ : ℝ → ℝ × ℝ × ℝ × (ι → ℝ)} (hγ : IsSolventFeasiblePath true ν Z γ) :
    (IsSolventDynamicEquilibriumPath true ν Z γ ↔ ∃ f > 0, ∀ t ∈ Icc (0 : ℝ) 1, ((γ t).1,
      (γ t).2.1) ∈ levelSetC Z f) ∧ ((∃ f > 0, ∀ t ∈ Icc (0 : ℝ) 1, ((γ t).1, (γ t).2.1) ∈
      levelSetC Z f) ↔ ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (fun s ↦ Z (γ s).1 (γ s).2.1) (Icc 0 1)
      t = 0) := noInteraction_isDynamicEqPath_iff_Q hγ

/-- `Lemma \label{fugacity4nointeraction}`: unapproximated standard-cell equivalences for $W$. -/
theorem fugacityNoInt_ideal_standardCell_equiv {dG_chem W E : ℝ → ℝ → ℝ} {dG₀ E₀ : ℝ → ℝ}
    {R F T P P₀ : ℝ} (hR : R ≠ 0) (hT : T ≠ 0) (hF : F ≠ 0) (hW_pos : 0 < W T P)
    (hW₀ : W T P₀ = 1) (hGibbs : ∀ P', dG_chem T P' = dG₀ T + R * T * log (W T P'))
    (hEl_P : dG_chem T P + 2 * E T P * F = 0) (hEl_P₀ : dG_chem T P₀ + 2 * E₀ T * F = 0) :
    (E T P - E₀ T = -(R * T * log (W T P)) / (2 * F)) ∧ (IsChemicalEquilibrium dG_chem T P₀ ↔
      dG₀ T = 0) ∧ (IsChemicalEquilibrium dG_chem T P₀ ∧ IsChemicalEquilibrium dG_chem T P →
      W T P = 1 ∧ E T P = E₀ T) ∧ (W T P = 1 ∧ IsChemicalEquilibrium dG_chem T P₀ →
      IsChemicalEquilibrium dG_chem T P) ∧ (IsChemicalEquilibrium dG_chem T P → dG₀ T = 2 * F *
      (E T P - E₀ T)) := noInteraction_ideal_standardCell_equiv hR hT hF hW_pos hW₀ hGibbs hEl_P
  hEl_P₀

/-- `Lemma \label{fugacity4nointeraction}`: $W \equiv 1$ and dynamic eq. when $\varepsilon = 0$. -/
theorem fugacityNoInt_ideal_eqlines_eps_zero {ι : Type*} [Fintype ι] {ν : ι → ℝ}
    {dGdξ W : ℝ → ℝ → ℝ} {dG₀ : ℝ → ℝ} {R P₀ : ℝ} (hR : R ≠ 0) (hP₀ : 0 < P₀) (hP_indep : ∀ T > 0,
      ∀ P > 0, dGdξ T P = dGdξ T P₀) (hW₀ : ∀ T > 0, W T P₀ = 1) (hW_pos : ∀ T > 0, ∀ P > 0,
      0 < W T P) (hGibbs : ∀ T > 0, ∀ P > 0, dGdξ T P = dG₀ T + R * T * log (W T P)) :
    (∀ T > 0, ∀ P > 0, W T P = 1) ∧ (∀ γ : ℝ → ℝ × ℝ × ℝ × (ι → ℝ), IsSolventFeasiblePath false
      ν W γ → IsSolventDynamicEquilibriumPath false ν W γ) :=
  noInteraction_ideal_eqlines_eps_zero hR hP₀ hP_indep hW₀ hW_pos hGibbs

/-- `Lemma \label{fugacity4}`: unapproximated standard-cell relations for $Z = x_0 W$. -/
theorem fugacityNoInt_Z_ideal_standardCell {dG_chem Z b₀ E : ℝ → ℝ → ℝ} {dG₀ E₀ : ℝ → ℝ}
    {R F T P P₀ : ℝ} (hR : R ≠ 0) (hT : T ≠ 0) (hF : F ≠ 0) (hZ_pos : 0 < Z T P) (hb₀_pos : 0 <
      b₀ T P) (hb₀₀_pos : 0 < b₀ T P₀) (hZ₀ : Z T P₀ = 1) (hGibbs : ∀ P', dG_chem T P' = dG₀ T +
      R * T * log (Z T P' / b₀ T P')) (hEl_P : dG_chem T P + 2 * E T P * F = 0) (hEl_P₀ : dG_chem T
      P₀ + 2 * E₀ T * F = 0) : (E T P - E₀ T = -(R * T * log (Z T P)) / (2 * F) + R * T *
      log (b₀ T P / b₀ T P₀) / (2 * F)) ∧ (IsChemicalEquilibrium dG_chem T P → dG₀ T = 2 * F *
      (E T P - E₀ T) + R * T * log (b₀ T P₀)) ∧ (IsChemicalEquilibrium dG_chem T P₀ ↔ dG₀ T =
      R * T * log (b₀ T P₀)) ∧ (IsChemicalEquilibrium dG_chem T P₀ ∧ IsChemicalEquilibrium dG_chem T
      P → Z T P = b₀ T P / b₀ T P₀ ∧ E T P = E₀ T) ∧ (Z T P = b₀ T P / b₀ T P₀ ∧
      IsChemicalEquilibrium dG_chem T P₀ → IsChemicalEquilibrium dG_chem T P) ∧
    (IsChemicalEquilibrium dG_chem T P ↔ Z T P = b₀ T P * exp (-dG₀ T / (R * T))) :=
  noInteraction_Q_ideal_standardCell hR hT hF hZ_pos hb₀_pos hb₀₀_pos hZ₀ hGibbs hEl_P hEl_P₀

/-- `Lemma \label{fugacity4}` (van 't Hoff & Gibbs–Helmholtz on $D_c$ & eq. paths for $Z$). -/
theorem fugacityNoInt_Z_ideal_vantHoff {dGdξ Z b₀ : ℝ → ℝ → ℝ} {dG₀ dS₀ dH₀ P_eq : ℝ → ℝ}
    {c R T₁ P₀ T₂ P : ℝ} (hR : R ≠ 0) (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) (hZ₁ : 0 < Z T₁ P₀)
    (hZ₂ : 0 < Z T₂ P) (hb₁ : 0 < b₀ T₁ P₀) (hb₂ : 0 < b₀ T₂ P) (hZ_eq₁ : 0 < Z T₁ (P_eq T₁))
    (hZ_eq₂ : 0 < Z T₂ (P_eq T₂)) (hb_eq₁ : 0 < b₀ T₁ (P_eq T₁)) (hb_eq₂ : 0 < b₀ T₂ (P_eq T₂))
    (hT_ne : ∀ T ∈ uIcc T₁ T₂, T ≠ 0) (hdG : ∀ T ∈ uIcc T₁ T₂, HasDerivAt dG₀ (-dS₀ T) T)
    (hH : ∀ T ∈ uIcc T₁ T₂, dH₀ T = dG₀ T + T * dS₀ T) (hH_cont : ContinuousOn dH₀ (uIcc T₁ T₂))
    (hEq₁ : dG₀ T₁ + R * T₁ * log (Z T₁ (P_eq T₁) / b₀ T₁ (P_eq T₁)) = 0) (hEq₂ : dG₀ T₂ + R * T₂ *
      log (Z T₂ (P_eq T₂) / b₀ T₂ (P_eq T₂)) = 0) (hD₁ : (T₁, P₀) ∈ levelSetD dGdξ c) (hD₂ :
      (T₂, P) ∈ levelSetD dGdξ c) (hZ₀ : Z T₁ P₀ = 1) (hGibbs₁ : dGdξ T₁ P₀ = dG₀ T₁ + R * T₁ *
      log (Z T₁ P₀ / b₀ T₁ P₀)) (hGibbs₂ : dGdξ T₂ P = dG₀ T₂ + R * T₂ * log (Z T₂ P / b₀ T₂ P)) :
    (log (Z T₂ (P_eq T₂) / Z T₁ (P_eq T₁)) = (1 / R) * (∫ T in T₁..T₂, dH₀ T / T ^ 2) +
      log (b₀ T₂ (P_eq T₂) / b₀ T₁ (P_eq T₁))) ∧ (c = dG₀ T₁ - R * T₁ * log (b₀ T₁ P₀)) ∧
    (Z T₂ P = exp ((dG₀ T₁ - dG₀ T₂) / (R * T₂)) * b₀ T₁ P₀ ^ (-T₁ / T₂) * b₀ T₂ P) ∧
    (log (Z T₂ P / Z T₁ P₀) = (1 / R) * (∫ T in T₁..T₂, (dH₀ T - c) / T ^ 2) +
      log (b₀ T₂ P / b₀ T₁ P₀)) ∧ ((dG₀ T₂ - dG₀ T₁) / T₂ = -(∫ T in T₁..T₂, (dH₀ T - c) /
      T ^ 2) + R * (1 - T₁ / T₂) * log (b₀ T₁ P₀)) := noInteraction_Q_ideal_vantHoff hR hT₁ hT₂
  hZ₁ hZ₂ hb₁ hb₂ hZ_eq₁ hZ_eq₂ hb_eq₁ hb_eq₂ hT_ne hdG hH hH_cont hEq₁ hEq₂ hD₁ hD₂ hZ₀
  hGibbs₁ hGibbs₂

/-- `Lemma \label{fugacity4}` (equilibrium lines for $Z = x_0 W$). -/
theorem fugacityNoInt_Z_ideal_eqlines {dGdξ Z b₀ : ℝ → ℝ → ℝ} {dG₀ dS₀ : ℝ → ℝ}
    {lam eps β sig dH₀ R P₀ T₁ : ℝ} (hR : R ≠ 0) (hP₀ : 0 < P₀) (hT₁ : 0 < T₁)
    (hZ₀ : ∀ T > 0, Z T P₀ = 1) (hZ_pos : ∀ T > 0, ∀ P > 0, 0 < Z T P) (hb_pos : ∀ T > 0, ∀ P > 0,
      0 < b₀ T P) (hGibbs : ∀ T > 0, ∀ P > 0, dGdξ T P = dG₀ T + R * T * log (Z T P / b₀ T P)) :
    ((∀ T > 0, ∀ P > 0, dGdξ T P = lam + eps * log P + β * T + sig * log T) →
      (∀ T₂ > 0, ∀ P' > 0, Z T₂ P' =
        exp (eps * log (P' / P₀) / (R * T₂)) * b₀ T₂ P' / b₀ T₂ P₀) ∧
      ((∀ T > 0, HasDerivAt dG₀ (-dS₀ T) T) → (∀ T > 0, dH₀ = dG₀ T + T * dS₀ T) → ∀ c₀ > 0,
        (∀ T > 0, b₀ T P₀ = c₀) →
        sig = 0 ∧ lam + eps * log P₀ = dH₀ ∧ β = (dG₀ T₁ - dH₀) / T₁ - R * log c₀)) ∧
    ((∀ P > 0, dGdξ T₁ P = lam + β * T₁ + sig * log T₁) →
      ∀ P' > 0, Z T₁ P' = b₀ T₁ P' / b₀ T₁ P₀) :=
  noInteraction_Q_ideal_eqlines hR hP₀ hT₁ hZ₀ hZ_pos hb_pos hGibbs

/-- `Lemma \label{fugacity5nointeraction}`: $(\partial G/\partial\xi)_{T,P}$, $\varepsilon(T,P)$. -/
theorem fugacityNoInt_extentDeriv_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ℝ × ℝ × (Option ι → ℝ) → ℝ) (ν : ι → ℝ) (P₀ T P : ℝ) (n₀ : Option ι → ℝ) (μ₀ b : ι → ℝ)
    (ψ : ι → ℝ → ℝ → ℝ) (R ξ : ℝ) (hG : DifferentiableAt ℝ (fun m : Option ι → ℝ ↦ G (T, P, m))
      (fun k ↦ n₀ k + ξ * Option.elim' 0 ν k)) (hG₀ : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
      (fun m : Option ι → ℝ ↦ G (T, P₀, m)) (fun k ↦ n₀ k + t * Option.elim' 0 ν k))
    (hμ : ∀ i : ι, chemPotential G (some i) (T, P, fun k ↦ n₀ k + ξ * Option.elim' 0 ν k) =
      idealChemPotential (μ₀ i) R T (b i) + ψ i T P) (hμ₀ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i : ι,
      chemPotential G (some i) (T, P₀, fun k ↦ n₀ k + t * Option.elim' 0 ν k) = μ₀ i) (hb : ∀ i,
      0 < b i) : extentDeriv G (Option.elim' 0 ν) T P n₀ ξ = stdGibbsChange G (Option.elim' 0 ν)
      P₀ T n₀ + R * T * log (activityQuotient b ν) + ∑ i : ι, ν i * ψ i T P :=
  noInteraction_extentDeriv_eq_twoVar G ν P₀ T P n₀ μ₀ b ψ R ξ hG hG₀ hμ hμ₀ hb

/-- `Lemma \label{fugacity6nointeraction}`: eq. equivalences for $W$ with $\varepsilon(T,P)$. -/
theorem fugacityNoInt_equivalences {ι : Type*} [Fintype ι] {dGdξ W E ε : ℝ → ℝ → ℝ}
    {dG₀ E₀ : ℝ → ℝ} {ν μ₀ b : ι → ℝ} {ψ : ι → ℝ → ℝ → ℝ} {R F T P P₀ : ℝ} (hR : R ≠ 0)
    (hT : T ≠ 0) (hF : F ≠ 0) (hW_pos : 0 < W T P) (hb : ∀ i, 0 < b i) (hε₀ : ε T P₀ =
      ∑ i : ι, ν i * ψ i T P₀) (hW₀ : W T P₀ = exp (-ε T P₀ / (R * T))) (hμ₀ : ∀ i,
      idealChemPotential (μ₀ i) R T (b i) + ψ i T P₀ = μ₀ i) (hGibbs : ∀ P', dGdξ T P' = dG₀ T +
      R * T * log (W T P') + ε T P') (hEl_P : dGdξ T P + 2 * E T P * F = 0) (hEl_P₀ : dGdξ T P₀ +
      2 * E₀ T * F = 0) : activityQuotient b ν = exp (-ε T P₀ / (R * T)) ∧ (IsChemicalEquilibrium
      dGdξ T P₀ ↔ dG₀ T = 0) ∧ (IsChemicalEquilibrium dGdξ T P₀ ∧ IsChemicalEquilibrium dGdξ T P →
      W T P = exp (-ε T P / (R * T)) ∧ E T P = E₀ T) ∧ (W T P = exp (-ε T P / (R * T)) ∧
      IsChemicalEquilibrium dGdξ T P₀ → IsChemicalEquilibrium dGdξ T P) ∧ (IsChemicalEquilibrium
      dGdξ T P ↔ W T P = exp ((-dG₀ T - ε T P) / (R * T))) := ⟨hε₀ ▸
  activityQuotient_at_stdPressure_with_error hR hT hb hμ₀, idealError_equivalences_twoVar hR hT hF
    two_ne_zero hW_pos hW₀ hGibbs hEl_P hEl_P₀⟩

/-- `Lemma \label{fugacity7nointeraction}`: van 't Hoff & Gibbs–Helmholtz on eq. paths & $D_c$. -/
theorem fugacityNoInt_vantHoff_and_levelSetD {dGdξ W ε : ℝ → ℝ → ℝ}
    {dG₀ dS₀ dH₀ P_eq : ℝ → ℝ} {c R T₁ P₀ T₂ P : ℝ} (hR : R ≠ 0) (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0)
    (hW_eq₁ : 0 < W T₁ (P_eq T₁)) (hW_eq₂ : 0 < W T₂ (P_eq T₂)) (hW₂ : 0 < W T₂ P) (hT_ne :
      ∀ T ∈ uIcc T₁ T₂, T ≠ 0) (hdG : ∀ T ∈ uIcc T₁ T₂, HasDerivAt dG₀ (-dS₀ T) T) (hH : ∀ T ∈
      uIcc T₁ T₂, dH₀ T = dG₀ T + T * dS₀ T) (hH_cont : ContinuousOn dH₀ (uIcc T₁ T₂)) (hEq₁ :
      dG₀ T₁ + R * T₁ * log (W T₁ (P_eq T₁)) + ε T₁ (P_eq T₁) = 0) (hEq₂ : dG₀ T₂ + R * T₂ *
      log (W T₂ (P_eq T₂)) + ε T₂ (P_eq T₂) = 0) (hD₁ : (T₁, P₀) ∈ levelSetD dGdξ c) (hD₂ : (T₂, P)
      ∈ levelSetD dGdξ c) (hW₀ : W T₁ P₀ = exp (-ε T₁ P₀ / (R * T₁))) (hGibbs₁ : dGdξ T₁ P₀ = dG₀ T₁
      + R * T₁ * log (W T₁ P₀) + ε T₁ P₀) (hGibbs₂ : dGdξ T₂ P = dG₀ T₂ + R * T₂ * log (W T₂ P) +
      ε T₂ P) : (log (W T₂ (P_eq T₂) / W T₁ (P_eq T₁)) = (1 / R) * (∫ T in T₁..T₂, dH₀ T / T ^ 2) +
      (1 / R) * (ε T₁ (P_eq T₁) / T₁ - ε T₂ (P_eq T₂) / T₂) ∧ dG₀ T₂ / T₂ - dG₀ T₁ / T₁ =
      -∫ T in T₁..T₂, dH₀ T / T ^ 2) ∧ (W T₂ P = exp ((dG₀ T₁ - dG₀ T₂ - ε T₂ P) / (R * T₂)) ∧
      c = dG₀ T₁ ∧ log (W T₂ P / W T₁ P₀) = (1 / R) * (∫ T in T₁..T₂, (dH₀ T - c) / T ^ 2) -
      (ε T₂ P / (R * T₂) - ε T₁ P₀ / (R * T₁)) ∧ (dG₀ T₂ - dG₀ T₁) / T₂ =
      -∫ T in T₁..T₂, (dH₀ T - c) / T ^ 2) := ⟨idealError_vantHoff_eqPath_twoVar hR hT₁ hT₂
  hW_eq₁ hW_eq₂ hT_ne hdG hH hH_cont hEq₁ hEq₂, idealError_levelSetD_Q_eq_twoVar hR hT₁ hT₂ hW₂
  hD₁ hD₂ hW₀ hGibbs₁ hGibbs₂, idealError_levelSetD_const_eq_twoVar hR hT₁ hD₁ hW₀ hGibbs₁,
  idealError_levelSetD_log_ratio_integral_twoVar hR hT₁ hT₂ hW₂ hT_ne hdG hH hH_cont hD₁ hD₂
    hW₀ hGibbs₁ hGibbs₂⟩

/-- `Lemma \label{fugacity8nointeraction}` ($\varepsilon \neq 0$, dynamic-path exponent). -/
theorem fugacityNoInt_eqlines_eps_ne_zero {dGdξ W ε : ℝ → ℝ → ℝ} {dG₀ dS₀ : ℝ → ℝ}
    {lam eps β sig dH₀ R P₀ T₁ : ℝ} (hR : R ≠ 0) (hP₀ : 0 < P₀) (hT₁ : 0 < T₁) (hForm : ∀ T > 0,
      ∀ P > 0, dGdξ T P = lam + eps * log P + β * T + sig * log T) (hW₀ : ∀ T > 0, W T P₀ =
      exp (-ε T P₀ / (R * T))) (hW_pos : ∀ T > 0, ∀ P > 0, 0 < W T P) (hGibbs : ∀ T > 0, ∀ P > 0,
      dGdξ T P = dG₀ T + R * T * log (W T P) + ε T P) (hdG : ∀ T > 0, HasDerivAt dG₀ (-dS₀ T) T)
    (hH : ∀ T > 0, dH₀ = dG₀ T + T * dS₀ T) : sig = 0 ∧ lam + eps * log P₀ = dH₀ ∧ β = (dG₀ T₁ -
      dH₀) / T₁ ∧ (∀ T₂ > 0, ∀ P' > 0, W T₂ P' = exp ((eps * log (P' / P₀) - ε T₂ P') / (R * T₂)))
    ∧ (∀ P' > 0, ∀ c : ℝ, (W T₁ P' = c ↔ (P' / P₀) ^ (eps / (R * T₁)) = c * exp (ε T₁ P' /
      (R * T₁))) ∧ (dGdξ T₁ P' = c ↔ lam + eps * log P' + β * T₁ = c)) := by
  obtain ⟨hsig, hlam, hβ, hW⟩ :=
    idealError_eqlines_eps_ne_zero_twoVar hR hP₀ hT₁ hForm hW₀ hW_pos hGibbs hdG hH
  exact ⟨hsig, hlam, hβ, hW, fun P' hP' c ↦ idealError_eqlines_eps_ne_zero_paths_twoVar hP₀ hP'
    (hW T₁ hT₁ P' hP') (by simp [hForm T₁ hT₁ P' hP', hsig])⟩

/-- `Lemma \label{fugacity8nointeraction}` ($\varepsilon = 0$, repaired quasi-chemical path). -/
theorem fugacityNoInt_eqlines_eps_eq_zero {dGdξ W ε : ℝ → ℝ → ℝ} {dG₀ : ℝ → ℝ}
    {lam β sig R P₀ T₁ P' c : ℝ} (hR : R ≠ 0) (hP₀ : 0 < P₀) (hT₁ : 0 < T₁) (hP' : 0 < P')
    (hForm : ∀ P > 0, dGdξ T₁ P = lam + β * T₁ + sig * log T₁) (hW₀ : W T₁ P₀ = exp (-ε T₁ P₀ /
      (R * T₁))) (hW_pos : 0 < W T₁ P') (hGibbs : ∀ P > 0, dGdξ T₁ P = dG₀ T₁ + R * T₁ *
      log (W T₁ P) + ε T₁ P) : W T₁ P' = exp (-ε T₁ P' / (R * T₁)) ∧ (W T₁ P' = c ↔ exp (-ε T₁ P' /
      (R * T₁)) = c) ∧ (dGdξ T₁ P' = c ↔ lam + β * T₁ + sig * log T₁ = c) :=
  idealError_eqlines_eps_eq_zero_twoVar hR hP₀ hT₁ hP' hForm hW₀ hW_pos hGibbs

/-- `Lemma \label{fugacity9nointeraction}` ($\varepsilon \neq 0$): $\nabla W$ and $dP/dT$. -/
theorem fugacityNoInt_grad_W_eps_ne_zero {W ε : ℝ → ℝ → ℝ} {eps R P₀ T P dεT dεP : ℝ} (hR : R ≠ 0)
    (hP₀ : 0 < P₀) (hT : 0 < T) (hP : 0 < P) (hW : ∀ T' > 0, ∀ P' > 0, W T' P' = (P' / P₀) ^
      (eps / (R * T')) * exp (-ε T' P' / (R * T'))) (hεT : HasDerivAt (fun t ↦ ε t P) dεT T)
    (hεP : HasDerivAt (fun p ↦ ε T p) dεP P) : partialFst (uncurry W) (T, P) = ((-T * dεT -
      eps * log (P / P₀) + ε T P) / (R * T ^ 2)) * ((P / P₀) ^ (eps / (R * T)) * exp (-ε T P /
      (R * T))) ∧ partialSnd (uncurry W) (T, P) = ((eps / P - dεP) / (R * T)) * ((P / P₀) ^
      (eps / (R * T)) * exp (-ε T P / (R * T))) ∧ partialSnd (uncurry W) (T, P) / partialFst
      (uncurry W) (T, P) = (eps * T - P * T * dεP) / (-eps * P * log (P / P₀) + P * ε T P -
      P * T * dεT) := by
  obtain ⟨h1, h2⟩ := grad_Q_twoVar_eps_ne_zero hR hP₀ hT hP hW hεT hεP
  exact ⟨h1, h2, by rw [grad_Q_twoVar_ratio_eq hR hP₀ hT hP hW hεT hεP]; field_simp [hP.ne']; ring⟩

/-- `Lemma \label{fugacity9nointeraction}` ($\varepsilon = 0$): $\nabla W(T, P)$ (correcting
the source `grad(Z)(W, P)` typo) and $dP/dT$ ODE ratio. -/
theorem fugacityNoInt_grad_W_eps_eq_zero {W ε : ℝ → ℝ → ℝ} {R T P dεT dεP : ℝ} (hR : R ≠ 0)
    (hT : 0 < T) (hW : ∀ T' > 0, ∀ P' : ℝ, W T' P' = exp (-ε T' P' / (R * T'))) (hεT : HasDerivAt
      (fun t ↦ ε t P) dεT T) (hεP : HasDerivAt (fun p ↦ ε T p) dεP P) : partialFst (uncurry W)
      (T, P) = ((-T * dεT + ε T P) / (R * T ^ 2)) * exp (-ε T P / (R * T)) ∧ partialSnd
      (uncurry W) (T, P) = (-dεP / (R * T)) * exp (-ε T P / (R * T)) ∧ partialSnd (uncurry W)
      (T, P) / partialFst (uncurry W) (T, P) = (-T * dεP) / (ε T P - T * dεT) := by
  obtain ⟨h1, h2⟩ := grad_Q_twoVar_eps_eq_zero hR hT hW hεT hεP; refine ⟨h1, h2, ?_⟩
  by_cases hd : ε T P - T * dεT = 0
  · rw [h1, show -T * dεT + ε T P = 0 by linarith, hd]; simp
  · rw [h2, h1, show -T * dεT + ε T P = ε T P - T * dεT by ring]
    field_simp [hR, hT.ne', hd, (Real.exp_pos (-ε T P / (R * T))).ne']
end FugacityNoInteraction

-- ## Section 5: Standard-Cell Electrochemistry with Fugacity and No Interaction

section FinalElectrochemistry
/-- Microscopic `(c+1)`-species standard-cell decomposition (`\label{final}`, fixed solvent). -/
theorem noInteraction_extentDeriv_electrochem_cell {ι' ι : Type*} [Fintype ι'] [Fintype ι]
    [DecidableEq ι'] [DecidableEq ι] (Uchem V S : ℝ × ℝ × (ι' ⊕ Option ι → ℝ) → ℝ)
    (φ : ι' → ℝ) (F : ℝ) (z : ι' → ℝ) (ν_ch : ι' → ℝ) (ν_sol : ι → ℝ) (T P : ℝ)
    (n₀ : ι' ⊕ Option ι → ℝ) (ξ : ℝ) (eL eR : ι') (hne : eL ≠ eR) (nₑ : ℝ) (hG :
      DifferentiableAt ℝ (fun m ↦ gibbsEnergy Uchem V S (T, P, m)) (fun k ↦ n₀ k + ξ *
      Sum.elim ν_ch (Option.elim' 0 ν_sol) k)) (hzL : z eL = -1) (hzR : z eR = -1)
    (hνL : ν_ch eL = nₑ) (hνR : ν_ch eR = -nₑ) (hν0 : ∀ j, j ≠ eL → j ≠ eR → ν_ch j = 0)
    (heChem : chemPotential (gibbsEnergy Uchem V S) (Sum.inl eL) (T, P, fun k ↦ n₀ k + ξ *
      Sum.elim ν_ch (Option.elim' 0 ν_sol) k) = chemPotential (gibbsEnergy Uchem V S) (Sum.inl eR)
      (T, P, fun k ↦ n₀ k + ξ * Sum.elim ν_ch (Option.elim' 0 ν_sol) k)) :
    extentDeriv (gibbsEnergy (electrochemInternalEnergy Uchem φ F z) V S) (Sum.elim ν_ch
      (Option.elim' 0 ν_sol)) T P n₀ ξ = (∑ i : ι, ν_sol i * chemPotential (gibbsEnergy Uchem V S)
      (Sum.inr (some i)) (T, P, fun k ↦ n₀ k + ξ * Sum.elim ν_ch (Option.elim' 0 ν_sol) k)) +
      nₑ * (φ eR - φ eL) * F := by
  rw [extentDeriv_electrochem_cell Uchem V S φ F z (Sum.elim ν_ch (Option.elim' 0 ν_sol)) T P n₀ ξ
    eL eR hne nₑ hG hzL hzR hνL hνR hν0 heChem, Fintype.sum_option]; simp

/-- `Lemma \label{efi11}`: standard-cell Nernst equation ($n_e = 2$) with $W$ & $\varepsilon$. -/
theorem efi11_nernst_standardCell {dG_chem W E ε : ℝ → ℝ → ℝ} {dG₀ E₀ : ℝ → ℝ} {R F T P P₀ : ℝ}
    (hR : R ≠ 0) (hT : T ≠ 0) (hF : F ≠ 0) (hW₀ : W T P₀ = exp (-ε T P₀ / (R * T))) (hEl_P :
      dG_chem T P + 2 * E T P * F = 0) (hEl_P₀ : dG_chem T P₀ + 2 * E₀ T * F = 0) (hGibbs :
      dG_chem T P = dG₀ T + R * T * log (W T P) + ε T P) (hGibbs₀ : dG_chem T P₀ = dG₀ T + R * T *
      log (W T P₀) + ε T P₀) : E T P - E₀ T = -(R * T * log (W T P)) / (2 * F) - ε T P /
      (2 * F) := idealError_nernst_general hR hT two_ne_zero hF hW₀ hEl_P hEl_P₀ hGibbs hGibbs₀

/-- `Lemma \label{efi21}`: standard-cell $\Delta G^\circ = 2 F (E - E^\circ)$ at equilibrium. -/
theorem efi21_stdGibbsChange_eq_nernst_diff {dG_chem W E ε : ℝ → ℝ → ℝ} {dG₀ E₀ : ℝ → ℝ}
    {R F T P P₀ : ℝ} (hR : R ≠ 0) (hT : T ≠ 0) (hF : F ≠ 0) (hW₀ : W T P₀ = exp (-ε T P₀ /
      (R * T))) (hEl_P : dG_chem T P + 2 * E T P * F = 0) (hEl_P₀ : dG_chem T P₀ + 2 * E₀ T * F =
      0) (hGibbs : dG_chem T P = dG₀ T + R * T * log (W T P) + ε T P) (hGibbs₀ : dG_chem T P₀ =
      dG₀ T + R * T * log (W T P₀) + ε T P₀) (hChem : IsChemicalEquilibrium dG_chem T P) : dG₀ T =
      2 * F * (E T P - E₀ T) := idealError_stdGibbsChange_eq_nernst_diff hR hT two_ne_zero hF hW₀
  hEl_P hEl_P₀ hGibbs hGibbs₀ hChem

/-- `Lemma \label{efi31}`: when $\varepsilon = 0$, $P$-indep. of extent deriv. vs. potential. -/
theorem efi31_extentDeriv_eq_iff_potential_eq {dGdξ dG_chem E : ℝ → ℝ → ℝ} {E₀ : ℝ → ℝ}
    {lam β sig F T₁ P₁ P₀ : ℝ} (hF : F ≠ 0) (hP₁ : 0 < P₁) (hP₀ : 0 < P₀) (hForm : ∀ P > 0,
      dG_chem T₁ P = lam + β * T₁ + sig * log T₁) (hEl_P : dGdξ T₁ P₁ = dG_chem T₁ P₁ + 2 *
      E T₁ P₁ * F) (hEl_P₀ : dGdξ T₁ P₀ = dG_chem T₁ P₀ + 2 * E T₁ P₀ * F) (hE₀ : E T₁ P₀ = E₀ T₁) :
    dGdξ T₁ P₁ = dGdξ T₁ P₀ ↔ E T₁ P₁ = E T₁ P₀ ∧ E T₁ P₀ = E₀ T₁ :=
  extentDeriv_eq_iff_potential_eq_of_eps_zero_with_error hF hP₁ hP₀ hForm hEl_P hEl_P₀ hE₀

/-- `Lemma \label{efi41}`: standard-cell electrochemical potential difference with $W$ (not $Z$). -/
theorem efi41_electrochem_potential_diff {dGdξ dG_chem W E ε : ℝ → ℝ → ℝ} {dG₀ E₀ : ℝ → ℝ}
    {R F T₁ P₁ P₀ : ℝ} (hR : R ≠ 0) (hT₁ : T₁ ≠ 0) (hW₀ : W T₁ P₀ = exp (-ε T₁ P₀ / (R * T₁)))
    (hEl_P : dGdξ T₁ P₁ = dG_chem T₁ P₁ + 2 * E T₁ P₁ * F) (hEl_P₀ : dGdξ T₁ P₀ = dG_chem T₁ P₀ +
      2 * E₀ T₁ * F) (hGibbs : dG_chem T₁ P₁ = dG₀ T₁ + R * T₁ * log (W T₁ P₁) + ε T₁ P₁)
    (hGibbs₀ : dG_chem T₁ P₀ = dG₀ T₁ + R * T₁ * log (W T₁ P₀) + ε T₁ P₀) :
    2 * F * (E T₁ P₁ - E₀ T₁) = dGdξ T₁ P₁ - dGdξ T₁ P₀ - R * T₁ * log (W T₁ P₁) - ε T₁ P₁ :=
  idealError_electrochem_potential_diff hR hT₁ hW₀ hEl_P hEl_P₀ hGibbs hGibbs₀

/-- `Remark \label{strategy}` (Section 10, `main.tex:3313–3316`): determination of
$(\partial G/\partial \xi)_{T_1, P_1} - (\partial G/\partial \xi)_{T_1, P_1^\circ}$ along a
dynamic equilibrium path `W(T₁, P₁) = c` via `efi41`, `fugacity8nointeraction`, and the solute
fugacity error term `∑ ν i * ψ i T P`. -/
theorem fugacityNoInt_strategy_synthesis {ι : Type*} [Fintype ι] {dGdξ dG_chem W E : ℝ → ℝ → ℝ}
    {dG₀ E₀ : ℝ → ℝ} {ψ : ι → ℝ → ℝ → ℝ} {ν : ι → ℝ} {R F T₁ P₁ P₀ eps c : ℝ}
    (hR : R ≠ 0) (hT₁ : 0 < T₁) (hW₀ : W T₁ P₀ = exp (-(∑ i : ι, ν i * ψ i T₁ P₀) / (R * T₁)))
    (hEl_P : dGdξ T₁ P₁ = dG_chem T₁ P₁ + 2 * E T₁ P₁ * F)
    (hEl_P₀ : dGdξ T₁ P₀ = dG_chem T₁ P₀ + 2 * E₀ T₁ * F)
    (hGibbs : dG_chem T₁ P₁ = dG₀ T₁ + R * T₁ * log (W T₁ P₁) + ∑ i : ι, ν i * ψ i T₁ P₁)
    (hGibbs₀ : dG_chem T₁ P₀ = dG₀ T₁ + R * T₁ * log (W T₁ P₀) + ∑ i : ι, ν i * ψ i T₁ P₀)
    (hDyn : W T₁ P₁ = c)
    (hW_form : W T₁ P₁ = exp ((eps * log (P₁ / P₀) - ∑ i : ι, ν i * ψ i T₁ P₁) / (R * T₁))) :
    let ε := fun t p ↦ ∑ i : ι, ν i * ψ i t p
    dGdξ T₁ P₁ - dGdξ T₁ P₀ = 2 * F * (E T₁ P₁ - E₀ T₁) + R * T₁ * log c + ε T₁ P₁ ∧
    dGdξ T₁ P₁ - dGdξ T₁ P₀ = 2 * F * (E T₁ P₁ - E₀ T₁) + eps * log (P₁ / P₀) := by
  intro ε
  have hdiff := efi41_electrochem_potential_diff (ε := ε) hR hT₁.ne' hW₀ hEl_P hEl_P₀ hGibbs hGibbs₀
  refine ⟨by rw [← hDyn]; linarith, ?_⟩
  rw [hW_form, Real.log_exp, mul_div_cancel₀ _ (mul_ne_zero hR hT₁.ne')] at hdiff; linarith
end FinalElectrochemistry

end Papers.arxiv_2209_12363
