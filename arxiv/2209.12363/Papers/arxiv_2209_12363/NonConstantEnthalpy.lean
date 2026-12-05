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
public import Papers.arxiv_2209_12363.IdealErrorAndRates

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Non-Constant Enthalpy and Kirchhoff's Law

Formalization of Section `\label{enthalpy}` (`Lemma \label{constancy}`, `main.tex` lines
3318–3418) of Tristram de Piro, *Equilibria in Electrochemistry and Maximal Rates of Reaction*
(`arXiv:2209.12363`) under standard Lean axioms.

## Main declarations

* `mixtureHeatCap`, `kirchhoffRemainder`, `gibbsHelmholtzRemainder`: law-of-mixtures heat
  capacity change $C(m_{\mathrm{mix}}, T)$, enthalpy deviation $v$, and Gibbs–Helmholtz
  correction $w$.
* `constPressure_enthalpy_hasDerivAt`, `kirchhoff_law_of_mixtures`,
  `kirchhoff_stdEnthalpyChange_eq`: first-law constant-pressure derivative and Kirchhoff's formula.
* `nonconstEnthalpy_gibbsHelmholtz_exact`, `nonconstEnthalpy_gibbsHelmholtz_kirchhoff`,
  `nonconstEnthalpy_error_levelSetD`, `nonconstEnthalpy_dilute_gibbsHelmholtz`: exact
  non-constant-enthalpy Gibbs–Helmholtz and level-set $D_c$ identities.
* `abs_kirchhoffRemainder_le_of_bounds`, `abs_gibbsHelmholtzRemainder_le_of_continuousOn`,
  `tendsto_enthalpy_error_zero`, `nonconstEnthalpy_eqlines_deviations`,
  `limit_eqlines_coefficients`, `limit_activityQuotient_ratio`: effective $m_{\mathrm{mix}}$
  bounds and $m_{\mathrm{mix}} \to \infty$ convergence of equilibrium lines and $\nabla Q$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2209_12363

-- ## Section 11: Non-Constant Enthalpy and Kirchhoff's Law

section NonConstantEnthalpy

variable {ι : Type*}

/-- Heat capacity change of a mixture after 1 mole of reaction by the law of mixtures:
$C(m_{\mathrm{mix}}, T) = -\frac{1}{m_{\mathrm{mix}}} \sum_i \nu_i m_{i,\mathrm{mol}} C_i(T)$. -/
noncomputable def mixtureHeatCap [Fintype ι] (ν m_mol : ι → ℝ) (C : ι → ℝ → ℝ)
    (m_mix T : ℝ) : ℝ := -(1 / m_mix) * ∑ i : ι, ν i * m_mol i * C i T

theorem mixtureHeatCap_def [Fintype ι] (ν m_mol : ι → ℝ) (C : ι → ℝ → ℝ) (m_mix T : ℝ) :
    mixtureHeatCap ν m_mol C m_mix T = -(1 / m_mix) * ∑ i : ι, ν i * m_mol i * C i T := rfl

@[simp, grind =]
theorem mixtureHeatCap_apply [Fintype ι] (ν m_mol : ι → ℝ) (C : ι → ℝ → ℝ) (m_mix T : ℝ) :
    mixtureHeatCap ν m_mol C m_mix T = -(1 / m_mix) * ∑ i : ι, ν i * m_mol i * C i T := rfl

/-- Kirchhoff enthalpy deviation $v(T_0, T) = \int_{T_0}^{T} C(m_{\mathrm{mix}}, s)\,ds$. -/
noncomputable def kirchhoffRemainder [Fintype ι] (ν m_mol : ι → ℝ) (C : ι → ℝ → ℝ)
    (T₀ m_mix T : ℝ) : ℝ := ∫ s in T₀..T, mixtureHeatCap ν m_mol C m_mix s

theorem kirchhoffRemainder_def [Fintype ι] (ν m_mol : ι → ℝ) (C : ι → ℝ → ℝ) (T₀ m_mix T : ℝ) :
    kirchhoffRemainder ν m_mol C T₀ m_mix T =
      ∫ s in T₀..T, mixtureHeatCap ν m_mol C m_mix s := rfl

@[simp, grind =]
theorem kirchhoffRemainder_apply [Fintype ι] (ν m_mol : ι → ℝ) (C : ι → ℝ → ℝ)
    (T₀ m_mix T : ℝ) : kirchhoffRemainder ν m_mol C T₀ m_mix T =
      ∫ s in T₀..T, mixtureHeatCap ν m_mol C m_mix s := rfl

/-- Gibbs–Helmholtz enthalpy-variation correction
$w(T_1, T_2) = T_1 \int_{T_1}^{T_2} \frac{v(s)}{s^2}\,ds$. -/
noncomputable def gibbsHelmholtzRemainder [Fintype ι] (ν m_mol : ι → ℝ) (C : ι → ℝ → ℝ)
    (T₀ m_mix T₁ T₂ : ℝ) : ℝ :=
  T₁ * ∫ s in T₁..T₂, kirchhoffRemainder ν m_mol C T₀ m_mix s / s ^ 2

theorem gibbsHelmholtzRemainder_def [Fintype ι] (ν m_mol : ι → ℝ) (C : ι → ℝ → ℝ)
    (T₀ m_mix T₁ T₂ : ℝ) : gibbsHelmholtzRemainder ν m_mol C T₀ m_mix T₁ T₂ =
      T₁ * ∫ s in T₁..T₂, kirchhoffRemainder ν m_mol C T₀ m_mix s / s ^ 2 := rfl

@[simp, grind =]
theorem gibbsHelmholtzRemainder_apply [Fintype ι] (ν m_mol : ι → ℝ) (C : ι → ℝ → ℝ)
    (T₀ m_mix T₁ T₂ : ℝ) : gibbsHelmholtzRemainder ν m_mol C T₀ m_mix T₁ T₂ =
      T₁ * ∫ s in T₁..T₂, kirchhoffRemainder ν m_mol C T₀ m_mix s / s ^ 2 := rfl

/-- Constant-pressure first-law identity $(\partial H / \partial T)_{P,n} = dQ/dT$. -/
theorem constPressure_enthalpy_hasDerivAt {U V : ℝ × ℝ × (ι → ℝ) → ℝ} {P₀ : ℝ} {n : ι → ℝ}
    {T dQ' V' : ℝ} (hU : HasDerivAt (fun t ↦ U (t, P₀, n)) (dQ' - P₀ * V') T)
    (hV : HasDerivAt (fun t ↦ V (t, P₀, n)) V' T) :
    HasDerivAt (fun t ↦ enthalpy U V (t, P₀, n)) dQ' T := by
  simp_rw [enthalpy_apply]; exact (hU.fun_add (hV.const_mul P₀)).congr_deriv (by ring)

/-- Law of mixtures for heat capacity change (`(N)` in `Lemma \label{constancy}`). -/
theorem kirchhoff_law_of_mixtures [Fintype ι] {ν m_in m_fin n_in n_fin m_molec m_mol : ι → ℝ}
    {C : ι → ℝ → ℝ} {m_mix N_A T C_in C_fin : ℝ}
    (hCin : C_in = (1 / m_mix) * ∑ i : ι, m_in i * C i T)
    (hCfin : C_fin = (1 / m_mix) * ∑ i : ι, m_fin i * C i T)
    (hm_in : ∀ i, m_in i = N_A * n_in i * m_molec i)
    (hm_fin : ∀ i, m_fin i = N_A * n_fin i * m_molec i)
    (hn : ∀ i, n_fin i = n_in i - ν i) (hmol : ∀ i, m_mol i = N_A * m_molec i) :
    C_fin - C_in = mixtureHeatCap ν m_mol C m_mix T := by
  rw [hCfin, hCin, ← mul_sub, mixtureHeatCap_def, neg_mul, ← mul_neg]
  congr 1; simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, hm_fin, hm_in, hn, hmol]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Kirchhoff's formula for $\Delta H^\circ(m_{\mathrm{mix}}, T)$ (`(M)` and `(N)`). -/
theorem kirchhoff_stdEnthalpyChange_eq [Fintype ι] {dH₀ C_mix : ℝ → ℝ} {ν m_mol : ι → ℝ}
    {C : ι → ℝ → ℝ} {m_mix T₀ T : ℝ} (hdH : ∀ s ∈ uIcc T₀ T, HasDerivAt dH₀ (C_mix s) s)
    (hC_cont : ContinuousOn C_mix (uIcc T₀ T))
    (hC_eq : ∀ s ∈ uIcc T₀ T, C_mix s = mixtureHeatCap ν m_mol C m_mix s) :
    dH₀ T = dH₀ T₀ + kirchhoffRemainder ν m_mol C T₀ m_mix T ∧
      kirchhoffRemainder ν m_mol C T₀ m_mix T =
        -(1 / m_mix) * ∫ s in T₀..T, ∑ i : ι, ν i * m_mol i * C i s := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hdH hC_cont.intervalIntegrable
  rw [intervalIntegral.integral_congr hC_eq] at hFTC
  refine ⟨by rw [kirchhoffRemainder_def]; linarith, ?_⟩
  simp_rw [kirchhoffRemainder_def, mixtureHeatCap_def, intervalIntegral.integral_const_mul]

/-- Factoring `-(1 / m_mix)` out of `kirchhoffRemainder`. -/
theorem kirchhoffRemainder_factor [Fintype ι] (ν m_mol : ι → ℝ) (C : ι → ℝ → ℝ)
    (T₀ m_mix T : ℝ) : kirchhoffRemainder ν m_mol C T₀ m_mix T =
      -(1 / m_mix) * ∫ s in T₀..T, ∑ i : ι, ν i * m_mol i * C i s := by
  simp_rw [kirchhoffRemainder_def, mixtureHeatCap_def, intervalIntegral.integral_const_mul]

/-- Factoring `-(1 / m_mix)` out of `gibbsHelmholtzRemainder`. -/
theorem gibbsHelmholtzRemainder_factor [Fintype ι] (ν m_mol : ι → ℝ) (C : ι → ℝ → ℝ)
    (T₀ m_mix T₁ T₂ : ℝ) : gibbsHelmholtzRemainder ν m_mol C T₀ m_mix T₁ T₂ = -(1 / m_mix) *
      (T₁ * ∫ s in T₁..T₂, (∫ u in T₀..s, ∑ i : ι, ν i * m_mol i * C i u) / s ^ 2) := by
  simp_rw [gibbsHelmholtzRemainder_def, kirchhoffRemainder_factor, mul_div_assoc,
    intervalIntegral.integral_const_mul]; ring

private lemma integral_add_div_sq {dH_ref : ℝ} {v : ℝ → ℝ} {T₁ T₂ : ℝ}
    (hT : ∀ T ∈ uIcc T₁ T₂, T ≠ 0) (hv : ContinuousOn v (uIcc T₁ T₂)) :
    (∫ T in T₁..T₂, (dH_ref + v T) / T ^ 2) =
      dH_ref * (1 / T₁ - 1 / T₂) + ∫ T in T₁..T₂, v T / T ^ 2 := by
  have hc : IntervalIntegrable (fun T : ℝ ↦ dH_ref / T ^ 2) volume T₁ T₂ :=
    (continuousOn_const.div (continuousOn_id.pow 2) fun T ht ↦ pow_ne_zero 2 (hT T ht))
      |>.intervalIntegrable
  have hvi : IntervalIntegrable (fun T : ℝ ↦ v T / T ^ 2) volume T₁ T₂ :=
    (hv.div (continuousOn_id.pow 2) fun T ht ↦ pow_ne_zero 2 (hT T ht)).intervalIntegrable
  have hc_int : (∫ T in T₁..T₂, dH_ref / T ^ 2) = dH_ref * (1 / T₁ - 1 / T₂) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun T ↦ -dH_ref * T⁻¹) (fun T ht ↦
      (((hasDerivAt_id' T).fun_inv (hT T ht)).const_mul (-dH_ref)).congr_deriv
        (by field_simp [hT T ht])) hc]; ring
  simp_rw [add_div]; rw [intervalIntegral.integral_add hc hvi, hc_int]

/-- Exact non-constant-enthalpy Gibbs–Helmholtz identities (`Lemma \label{constancy}`). -/
theorem nonconstEnthalpy_gibbsHelmholtz_exact {dG₀ dS₀ v : ℝ → ℝ} {dH_ref T₁ T₂ : ℝ}
    (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) (hT_ne : ∀ T ∈ uIcc T₁ T₂, T ≠ 0)
    (hdG : ∀ T ∈ uIcc T₁ T₂, HasDerivAt dG₀ (-dS₀ T) T)
    (hH : ∀ T ∈ uIcc T₁ T₂, dH_ref + v T = dG₀ T + T * dS₀ T)
    (hv_cont : ContinuousOn v (uIcc T₁ T₂)) :
    (dG₀ T₂ / T₂ - dG₀ T₁ / T₁ = dH_ref * (1 / T₂ - 1 / T₁) - ∫ T in T₁..T₂, v T / T ^ 2) ∧
    ((dG₀ T₂ - dG₀ T₁) / T₂ =
      (dH_ref - dG₀ T₁) * (1 / T₂ - 1 / T₁) - ∫ T in T₁..T₂, v T / T ^ 2) ∧
    (dG₀ T₁ = (T₁ / T₂) * dG₀ T₂ - dH_ref * (T₁ / T₂ - 1) + T₁ * ∫ T in T₁..T₂, v T / T ^ 2) := by
  have hgh := gibbsHelmholtz_integral (dH₀ := fun T ↦ dH_ref + v T) hT_ne hdG hH
    (continuousOn_const.add hv_cont)
  rw [integral_add_div_sq hT_ne hv_cont] at hgh
  have h1 : dG₀ T₂ / T₂ - dG₀ T₁ / T₁ =
      dH_ref * (1 / T₂ - 1 / T₁) - ∫ T in T₁..T₂, v T / T ^ 2 := by linarith
  refine ⟨h1, ?_, ?_⟩ <;> · field_simp [hT₁, hT₂] at h1 ⊢; linarith

private lemma continuousOn_sum_heatCap [Fintype ι] {ν m_mol : ι → ℝ} {C : ι → ℝ → ℝ}
    {S : Set ℝ} (hC : ∀ i, ContinuousOn (C i) S) :
    ContinuousOn (fun s ↦ ∑ i : ι, ν i * m_mol i * C i s) S := by
  classical
  have hfin : ∀ s : Finset ι, ContinuousOn (fun t ↦ ∑ i ∈ s, ν i * m_mol i * C i t) S := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [continuousOn_const]
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]; exact (continuousOn_const.mul (hC a)).add ih
  exact hfin Finset.univ

private lemma continuousOn_intervalIntegral_Icc {g : ℝ → ℝ} {a b T₀ : ℝ}
    (hT₀ : T₀ ∈ Icc a b) (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (fun t ↦ ∫ s in T₀..t, g s) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg (g T₀)) (hM T₀ hT₀)
  intro x hx
  refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ⟨ε / (M + 1), div_pos hε (by linarith), ?_⟩
  intro y hy hdist
  rw [Real.dist_eq, intervalIntegral.integral_interval_sub_left
    ((hg.mono ((convex_Icc a b).ordConnected.uIcc_subset hT₀ hy)).intervalIntegrable)
    ((hg.mono ((convex_Icc a b).ordConnected.uIcc_subset hT₀ hx)).intervalIntegrable)]
  have hbound : |∫ s in x..y, g s| ≤ M * |y - x| := by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const (a := x)
      (b := y) (f := g) fun s hs ↦ hM s ((convex_Icc a b).ordConnected.uIcc_subset hx hy
        (uIoc_subset_uIcc hs))
  rw [Real.dist_eq] at hdist; have hpos : 0 < ε / (M + 1) := div_pos hε (by linarith)
  calc |∫ s in x..y, g s| ≤ M * |y - x| := hbound
    _ ≤ M * (ε / (M + 1)) := by nlinarith [abs_nonneg (y - x)]
    _ < (M + 1) * (ε / (M + 1)) := by nlinarith
    _ = ε := mul_div_cancel₀ _ (by linarith)

private lemma continuousOn_kirchhoffRemainder [Fintype ι] {ν m_mol : ι → ℝ} {C : ι → ℝ → ℝ}
    {T₀ m_mix T₁ T₂ : ℝ}
    (hC : ∀ i, ContinuousOn (C i) (Icc (min T₀ (min T₁ T₂)) (max T₀ (max T₁ T₂)))) :
    ContinuousOn (kirchhoffRemainder ν m_mol C T₀ m_mix) (uIcc T₁ T₂) := by
  have hsub₁ : uIcc T₁ T₂ ⊆ Icc (min T₀ (min T₁ T₂)) (max T₀ (max T₁ T₂)) :=
    (convex_Icc _ _).ordConnected.uIcc_subset
      ⟨min_le_of_right_le (min_le_left _ _), le_max_of_le_right (le_max_left _ _)⟩
      ⟨min_le_of_right_le (min_le_right _ _), le_max_of_le_right (le_max_right _ _)⟩
  rw [show kirchhoffRemainder ν m_mol C T₀ m_mix =
      fun t ↦ -(1 / m_mix) * ∫ s in T₀..t, ∑ i : ι, ν i * m_mol i * C i s from
    funext fun t ↦ kirchhoffRemainder_factor ν m_mol C T₀ m_mix t]
  exact (continuousOn_const.mul (continuousOn_intervalIntegral_Icc
    ⟨min_le_left _ _, le_max_left _ _⟩ (continuousOn_sum_heatCap hC))).mono hsub₁

/-- Kirchhoff specialization of `nonconstEnthalpy_gibbsHelmholtz_exact`. -/
theorem nonconstEnthalpy_gibbsHelmholtz_kirchhoff [Fintype ι] {dG₀ dS₀ : ℝ → ℝ}
    {ν m_mol : ι → ℝ} {C : ι → ℝ → ℝ} {dH_ref T₀ m_mix T₁ T₂ : ℝ} (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0)
    (hT_ne : ∀ T ∈ uIcc T₁ T₂, T ≠ 0) (hdG : ∀ T ∈ uIcc T₁ T₂, HasDerivAt dG₀ (-dS₀ T) T)
    (hH : ∀ T ∈ uIcc T₁ T₂, dH_ref + kirchhoffRemainder ν m_mol C T₀ m_mix T = dG₀ T + T * dS₀ T)
    (hC : ∀ i, ContinuousOn (C i) (Icc (min T₀ (min T₁ T₂)) (max T₀ (max T₁ T₂)))) :
    dG₀ T₁ = (T₁ / T₂) * dG₀ T₂ - dH_ref * (T₁ / T₂ - 1) +
      gibbsHelmholtzRemainder ν m_mol C T₀ m_mix T₁ T₂ := by
  simpa [gibbsHelmholtzRemainder_def] using
    (nonconstEnthalpy_gibbsHelmholtz_exact hT₁ hT₂ hT_ne hdG hH
      (continuousOn_kirchhoffRemainder hC)).2.2

/-- Non-constant-enthalpy level-set $D_c$ equations with two-variable error $\varepsilon_2$. -/
theorem nonconstEnthalpy_error_levelSetD {dGdξ Q ε₂ : ℝ → ℝ → ℝ} {dG₀ dS₀ v : ℝ → ℝ}
    {dH_ref c R T₁ P₀ T₂ P : ℝ} (hR : R ≠ 0) (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0)
    (hQ₂ : 0 < Q T₂ P) (hT_ne : ∀ T ∈ uIcc T₁ T₂, T ≠ 0)
    (hdG : ∀ T ∈ uIcc T₁ T₂, HasDerivAt dG₀ (-dS₀ T) T)
    (hH : ∀ T ∈ uIcc T₁ T₂, dH_ref + v T = dG₀ T + T * dS₀ T)
    (hv_cont : ContinuousOn v (uIcc T₁ T₂))
    (hD₁ : (T₁, P₀) ∈ levelSetD dGdξ c) (hD₂ : (T₂, P) ∈ levelSetD dGdξ c)
    (hQ₀ : Q T₁ P₀ = Real.exp (-ε₂ T₁ P₀ / (R * T₁)))
    (hGibbs₁ : dGdξ T₁ P₀ = dG₀ T₁ + R * T₁ * Real.log (Q T₁ P₀) + ε₂ T₁ P₀)
    (hGibbs₂ : dGdξ T₂ P = dG₀ T₂ + R * T₂ * Real.log (Q T₂ P) + ε₂ T₂ P) :
    Real.log (Q T₂ P / Q T₁ P₀) = -((dH_ref - c) / R) * (1 / T₂ - 1 / T₁) +
      (1 / R) * (∫ T in T₁..T₂, v T / T ^ 2) - (ε₂ T₂ P / (R * T₂) - ε₂ T₁ P₀ / (R * T₁)) ∧
    (dG₀ T₂ - dG₀ T₁) / T₂ = (dH_ref - c) * (1 / T₂ - 1 / T₁) - ∫ T in T₁..T₂, v T / T ^ 2 ∧
    dG₀ T₁ = (T₁ / T₂) * dG₀ T₂ - dH_ref * (T₁ / T₂ - 1) + T₁ * ∫ T in T₁..T₂, v T / T ^ 2 := by
  obtain ⟨hlog, hdiff⟩ := idealError_levelSetD_log_ratio_integral_twoVar
    (dH₀ := fun T ↦ dH_ref + v T) hR hT₁ hT₂ hQ₂ hT_ne hdG hH
    (continuousOn_const.add hv_cont) hD₁ hD₂ hQ₀ hGibbs₁ hGibbs₂
  have hv_int : (∫ T in T₁..T₂, (dH_ref + v T - c) / T ^ 2) =
      (dH_ref - c) * (1 / T₁ - 1 / T₂) + ∫ T in T₁..T₂, v T / T ^ 2 := by
    rw [show (fun T ↦ (dH_ref + v T - c) / T ^ 2) = fun T ↦ ((dH_ref - c) + v T) / T ^ 2 from
      funext fun T ↦ by ring, integral_add_div_sq hT_ne hv_cont]
  rw [hv_int] at hlog hdiff
  exact ⟨by rw [hlog]; ring, by rw [hdiff]; ring,
    (nonconstEnthalpy_gibbsHelmholtz_exact hT₁ hT₂ hT_ne hdG hH hv_cont).2.2⟩

/-- Non-constant-enthalpy dilute-solvent level-set $D_c$ equations (`Lemma \label{proofs}`). -/
theorem nonconstEnthalpy_dilute_gibbsHelmholtz {dGdξ Q a₀ : ℝ → ℝ → ℝ} {dG₀ dS₀ v : ℝ → ℝ}
    {dH_ref c R T₁ P₀ T₂ P : ℝ} (hR : R ≠ 0) (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0)
    (ha₀₁ : 0 < a₀ T₁ P₀) (ha₀₂ : 0 < a₀ T₂ P)
    (hT_ne : ∀ T ∈ uIcc T₁ T₂, T ≠ 0) (hdG : ∀ T ∈ uIcc T₁ T₂, HasDerivAt dG₀ (-dS₀ T) T)
    (hH : ∀ T ∈ uIcc T₁ T₂, dH_ref + v T = dG₀ T + T * dS₀ T)
    (hv_cont : ContinuousOn v (uIcc T₁ T₂))
    (hD₁ : (T₁, P₀) ∈ levelSetD dGdξ c) (hD₂ : (T₂, P) ∈ levelSetD dGdξ c) (hQ₀ : Q T₁ P₀ = 1)
    (hGibbs₁ : dGdξ T₁ P₀ = dG₀ T₁ + R * T₁ * Real.log (Q T₁ P₀) - R * T₁ * Real.log (a₀ T₁ P₀))
    (hGibbs₂ : dGdξ T₂ P = dG₀ T₂ + R * T₂ * Real.log (Q T₂ P) - R * T₂ * Real.log (a₀ T₂ P)) :
    Real.log (Q T₂ P) = -((dH_ref - c) / R) * (1 / T₂ - 1 / T₁) +
      (1 / R) * (∫ T in T₁..T₂, v T / T ^ 2) + Real.log (a₀ T₂ P / a₀ T₁ P₀) ∧
    (dG₀ T₂ - dG₀ T₁) / T₂ = (dH_ref - c) * (1 / T₂ - 1 / T₁) +
      R * (1 - T₁ / T₂) * Real.log (a₀ T₁ P₀) - ∫ T in T₁..T₂, v T / T ^ 2 ∧
    dG₀ T₁ = (T₁ / T₂) * dG₀ T₂ - dH_ref * (T₁ / T₂ - 1) + T₁ * ∫ T in T₁..T₂, v T / T ^ 2 := by
  have hc : c = dG₀ T₁ - R * T₁ * Real.log (a₀ T₁ P₀) := by
    rw [mem_levelSetD] at hD₁; rw [← hD₁, hGibbs₁, hQ₀, Real.log_one, mul_zero, add_zero]
  obtain ⟨_, h2, h3⟩ := nonconstEnthalpy_gibbsHelmholtz_exact hT₁ hT₂ hT_ne hdG hH hv_cont
  have h2' : (dG₀ T₂ - dG₀ T₁) / T₂ = (dH_ref - c) * (1 / T₂ - 1 / T₁) +
      R * (1 - T₁ / T₂) * Real.log (a₀ T₁ P₀) - ∫ T in T₁..T₂, v T / T ^ 2 := by
    rw [h2, hc]; field_simp [hT₁, hT₂]; ring
  have hD₂' : dG₀ T₂ + R * T₂ * Real.log (Q T₂ P) - R * T₂ * Real.log (a₀ T₂ P) = c := by
    rw [mem_levelSetD] at hD₂; linarith [hD₂, hGibbs₂]
  have hlog_raw : Real.log (Q T₂ P) = (-(dG₀ T₂ - dG₀ T₁) - R * T₁ * Real.log (a₀ T₁ P₀) +
      R * T₂ * Real.log (a₀ T₂ P)) / (R * T₂) := eq_div_of_mul_eq (mul_ne_zero hR hT₂) (by linarith)
  have hlog : Real.log (Q T₂ P) = -((dH_ref - c) / R) * (1 / T₂ - 1 / T₁) +
      (1 / R) * (∫ T in T₁..T₂, v T / T ^ 2) + Real.log (a₀ T₂ P / a₀ T₁ P₀) := by
    rw [hlog_raw, Real.log_div ha₀₂.ne' ha₀₁.ne',
      show -(dG₀ T₂ - dG₀ T₁) - R * T₁ * Real.log (a₀ T₁ P₀) + R * T₂ * Real.log (a₀ T₂ P) =
        -T₂ * ((dG₀ T₂ - dG₀ T₁) / T₂) - R * T₁ * Real.log (a₀ T₁ P₀) +
          R * T₂ * Real.log (a₀ T₂ P) by field_simp [hT₂], h2']
    field_simp [hR, hT₁, hT₂]; ring
  exact ⟨hlog, h2', h3⟩

/-- Effective bound on `kirchhoffRemainder` from heat capacity bounds on `uIcc T₀ T`. -/
theorem abs_kirchhoffRemainder_le_of_bounds [Fintype ι] (ν m_mol : ι → ℝ) {C : ι → ℝ → ℝ}
    (M : ι → ℝ) (T₀ m_mix T : ℝ) (hM : ∀ i, ∀ s ∈ uIcc T₀ T, |C i s| ≤ M i) :
    |kirchhoffRemainder ν m_mol C T₀ m_mix T| ≤
      |m_mix|⁻¹ * (|T - T₀| * ∑ i : ι, |ν i * m_mol i| * M i) := by
  rw [kirchhoffRemainder_factor, abs_mul, abs_neg, one_div, abs_inv]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg m_mix))
  have hbound : ∀ s ∈ Ι T₀ T, ‖∑ i : ι, ν i * m_mol i * C i s‖ ≤
      ∑ i : ι, |ν i * m_mol i| * M i := fun s hs ↦
    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hM i s (uIoc_subset_uIcc hs)) (abs_nonneg _)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs] at hint; linarith [hint, mul_comm (∑ i : ι, |ν i * m_mol i| * M i) |T - T₀|]

/-- Effective bound on `gibbsHelmholtzRemainder` from `ContinuousOn` heat capacities. -/
theorem abs_gibbsHelmholtzRemainder_le_of_continuousOn [Fintype ι] (ν m_mol : ι → ℝ)
    {C : ι → ℝ → ℝ} (T₀ T₁ T₂ : ℝ) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hC : ∀ i, ContinuousOn (C i) (Icc (min T₀ (min T₁ T₂)) (max T₀ (max T₁ T₂)))) :
    ∃ K ≥ 0, ∀ m_mix : ℝ, |gibbsHelmholtzRemainder ν m_mol C T₀ m_mix T₁ T₂| ≤ K * |m_mix|⁻¹ := by
  let f : ℝ → ℝ := fun s ↦ (∫ u in T₀..s, ∑ i : ι, ν i * m_mol i * C i u) / s ^ 2
  have hsub : uIcc T₁ T₂ ⊆ Icc (min T₀ (min T₁ T₂)) (max T₀ (max T₁ T₂)) :=
    (convex_Icc _ _).ordConnected.uIcc_subset
      ⟨min_le_of_right_le (min_le_left _ _), le_max_of_le_right (le_max_left _ _)⟩
      ⟨min_le_of_right_le (min_le_right _ _), le_max_of_le_right (le_max_right _ _)⟩
  have hf_cont : ContinuousOn f (uIcc T₁ T₂) :=
    ((continuousOn_intervalIntegral_Icc ⟨min_le_left _ _, le_max_left _ _⟩
      (continuousOn_sum_heatCap hC)).mono hsub).div (continuousOn_id.pow 2) fun s hs ↦
      pow_ne_zero 2 (by rcases mem_uIcc.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith)
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hf_cont
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg (f T₁)) (hM T₁ left_mem_uIcc)
  refine ⟨|T₁| * (M * |T₂ - T₁|), by positivity, fun m_mix ↦ ?_⟩
  rw [gibbsHelmholtzRemainder_factor, abs_mul, abs_neg, one_div, abs_inv, abs_mul]
  have hint_le : |∫ s in T₁..T₂, f s| ≤ M * |T₂ - T₁| := by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const (a := T₁)
      (b := T₂) (f := f) fun s hs ↦ hM s (uIoc_subset_uIcc hs)
  calc |m_mix|⁻¹ * (|T₁| * |∫ s in T₁..T₂, f s|) ≤ |m_mix|⁻¹ * (|T₁| * (M * |T₂ - T₁|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_le (abs_nonneg _))
          (inv_nonneg.mpr (abs_nonneg _))
    _ = |T₁| * (M * |T₂ - T₁|) * |m_mix|⁻¹ := by ring

/-- Explicit $m_{\mathrm{mix}} \to \infty$ convergence of both `kirchhoffRemainder` and
`gibbsHelmholtzRemainder` to `0` (`Lemma \label{constancy}`). -/
theorem tendsto_enthalpy_error_zero [Fintype ι] (ν m_mol : ι → ℝ) {C : ι → ℝ → ℝ}
    (T₀ T₁ T₂ : ℝ) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hC : ∀ i, ContinuousOn (C i) (Icc (min T₀ (min T₁ T₂)) (max T₀ (max T₁ T₂)))) :
    Tendsto (fun m_mix ↦ kirchhoffRemainder ν m_mol C T₀ m_mix T₁) atTop (𝓝 0) ∧
      Tendsto (fun m_mix ↦ gibbsHelmholtzRemainder ν m_mol C T₀ m_mix T₁ T₂) atTop (𝓝 0) := by
  have hinv : Tendsto (fun m_mix : ℝ ↦ |m_mix|⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_abs_atTop_atTop.comp tendsto_id)
  have hT₁_sub : uIcc T₀ T₁ ⊆ Icc (min T₀ (min T₁ T₂)) (max T₀ (max T₁ T₂)) :=
    (convex_Icc _ _).ordConnected.uIcc_subset ⟨min_le_left _ _, le_max_left _ _⟩
      ⟨min_le_of_right_le (min_le_left _ _), le_max_of_le_right (le_max_left _ _)⟩
  choose M hMb using fun i : ι ↦ isCompact_uIcc.exists_bound_of_continuousOn ((hC i).mono hT₁_sub)
  let K₁ : ℝ := |T₁ - T₀| * ∑ i : ι, |ν i * m_mol i| * M i
  have h1 : Tendsto (fun m_mix ↦ kirchhoffRemainder ν m_mol C T₀ m_mix T₁) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun m_mix ↦ ?_) (by simpa using hinv.mul_const K₁)
    rw [Real.norm_eq_abs]; exact abs_kirchhoffRemainder_le_of_bounds ν m_mol M T₀ m_mix T₁ hMb
  obtain ⟨_, _, hK₂⟩ := abs_gibbsHelmholtzRemainder_le_of_continuousOn ν m_mol T₀ T₁ T₂ hT₁ hT₂ hC
  exact ⟨h1, tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun m_mix ↦ by simpa [Real.norm_eq_abs] using hK₂ m_mix)
    (by simpa using tendsto_const_nhds.mul hinv)⟩

/-- Exact deviation formulas for `(lam, eps, β, sig)` and `Q` under `dH_ref + v T` and
residual `r T P = dGdξ T P - (lam + eps * log P + β * T + sig * log T)`. -/
theorem nonconstEnthalpy_eqlines_deviations {dGdξ Q ε₂ : ℝ → ℝ → ℝ} {dG₀ dS₀ v : ℝ → ℝ}
    {r : ℝ → ℝ → ℝ} {lam eps β sig dH_ref R P₀ T₁ : ℝ} (hR : R ≠ 0) (hP₀ : 0 < P₀) (hT₁ : 0 < T₁)
    (hForm : ∀ T > 0, ∀ P > 0,
      dGdξ T P = lam + eps * Real.log P + β * T + sig * Real.log T + r T P)
    (hQ₀ : ∀ T > 0, Q T P₀ = Real.exp (-ε₂ T P₀ / (R * T)))
    (hQ_pos : ∀ T > 0, ∀ P > 0, 0 < Q T P)
    (hGibbs : ∀ T > 0, ∀ P > 0, dGdξ T P = dG₀ T + R * T * Real.log (Q T P) + ε₂ T P)
    (hdG : ∀ T > 0, HasDerivAt dG₀ (-dS₀ T) T)
    (hH : ∀ T > 0, dH_ref + v T = dG₀ T + T * dS₀ T) (hv_cont : ContinuousOn v (Ioi 0)) :
    let E : ℝ → ℝ := fun T ↦ T * ∫ s in T₁..T, v s / s ^ 2
    let E_tot : ℝ → ℝ := fun T ↦ E T + r T P₀
    sig = (2 * E_tot 1 - 3 * E_tot 2 + E_tot 4) / Real.log 2 ∧
    (lam + eps * Real.log P₀) - dH_ref = E_tot 4 - 2 * E_tot 2 ∧
    β - (dG₀ T₁ - dH_ref) / T₁ = -(E_tot 1 - 2 * E_tot 2 + E_tot 4) ∧
    (∀ T₂ > 0, ∀ P' > 0, Q T₂ P' =
      Real.exp ((eps * Real.log (P' / P₀) - ε₂ T₂ P') / (R * T₂)) *
        Real.exp (((E_tot 4 - 2 * E_tot 2) - (E_tot 1 - 2 * E_tot 2 + E_tot 4) * T₂ +
          sig * Real.log T₂ + E T₂ + r T₂ P') / (R * T₂))) := by
  intro E E_tot
  have hdG₀_eq : ∀ T > 0, dG₀ T = T * ((dG₀ T₁ - dH_ref) / T₁) + dH_ref - E T := fun T hT ↦ by
    have hsub : uIcc T₁ T ⊆ Ioi 0 := (convex_Ioi (0 : ℝ)).ordConnected.uIcc_subset hT₁ hT
    have hgh := (nonconstEnthalpy_gibbsHelmholtz_exact hT₁.ne' hT.ne' (fun s hs ↦ (hsub hs).ne')
      (fun s hs ↦ hdG s (hsub hs)) (fun s hs ↦ hH s (hsub hs)) (hv_cont.mono hsub)).2.2
    have hE : T₁ * ∫ s in T₁..T, v s / s ^ 2 = (T₁ / T) * E T := by
      simp only [E]; field_simp [hT.ne']
    rw [hE] at hgh; field_simp [hT₁.ne', hT.ne'] at hgh ⊢; linarith
  have heq : ∀ T > 0, ((dG₀ T₁ - dH_ref) / T₁ - β) * T + (dH_ref - (lam + eps * Real.log P₀)) -
      E_tot T = sig * Real.log T := fun T hT ↦ by
    have h1 := hGibbs T hT P₀ hP₀
    rw [hQ₀ T hT, Real.log_exp, mul_div_cancel₀ _ (mul_ne_zero hR hT.ne')] at h1
    dsimp only [E_tot]; linarith [hForm T hT P₀ hP₀, hdG₀_eq T hT]
  have heq1 := heq 1 one_pos; rw [Real.log_one, mul_zero] at heq1
  have heq2 := heq 2 two_pos; have heq4 := heq 4 (by norm_num)
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat] at heq4
  have hsig : sig = (2 * E_tot 1 - 3 * E_tot 2 + E_tot 4) / Real.log 2 :=
    eq_div_of_mul_eq (Real.log_pos (by norm_num)).ne' (by linarith)
  have hlam : (lam + eps * Real.log P₀) - dH_ref = E_tot 4 - 2 * E_tot 2 := by linarith
  have hβ : β - (dG₀ T₁ - dH_ref) / T₁ = -(E_tot 1 - 2 * E_tot 2 + E_tot 4) := by linarith
  refine ⟨hsig, hlam, hβ, fun T₂ hT₂ P' hP' ↦ ?_⟩
  have hG2 := hGibbs T₂ hT₂ P' hP'; rw [hForm T₂ hT₂ P' hP', hdG₀_eq T₂ hT₂] at hG2
  have hlogQ : Real.log (Q T₂ P') =
      ((eps * Real.log (P' / P₀) - ε₂ T₂ P') +
        ((E_tot 4 - 2 * E_tot 2) - (E_tot 1 - 2 * E_tot 2 + E_tot 4) * T₂ +
          sig * Real.log T₂ + E T₂ + r T₂ P')) / (R * T₂) := by
    refine eq_div_of_mul_eq (mul_ne_zero hR hT₂.ne') ?_
    rw [Real.log_div hP'.ne' hP₀.ne']; linear_combination -hG2 + T₂ * hβ + hlam
  rw [← Real.exp_log (hQ_pos T₂ hT₂ P' hP'), hlogQ, add_div, Real.exp_add]

private lemma continuousOn_kirchhoffRemainder_Ioi [Fintype ι] {ν m_mol : ι → ℝ}
    {C : ι → ℝ → ℝ} {T₀ m_mix : ℝ} (hT₀ : 0 < T₀) (hC : ∀ i, ContinuousOn (C i) (Ioi 0)) :
    ContinuousOn (kirchhoffRemainder ν m_mol C T₀ m_mix) (Ioi 0) := fun T hT ↦ by
  have hcont : ContinuousOn (mixtureHeatCap ν m_mol C m_mix) (Ioi 0) :=
    continuousOn_const.mul (continuousOn_sum_heatCap hC)
  rw [show kirchhoffRemainder ν m_mol C T₀ m_mix =
      fun t ↦ ∫ s in T₀..t, mixtureHeatCap ν m_mol C m_mix s from
    funext fun t ↦ kirchhoffRemainder_def ν m_mol C T₀ m_mix t]
  exact (intervalIntegral.integral_hasDerivAt_right
    ((hcont.mono ((convex_Ioi (0 : ℝ)).ordConnected.uIcc_subset hT₀ hT)).intervalIntegrable)
    (hcont.stronglyMeasurableAtFilter isOpen_Ioi T hT)
    (hcont.continuousAt (isOpen_Ioi.mem_nhds hT))).continuousAt.continuousWithinAt

private lemma tendsto_kirchhoff_E_zero [Fintype ι] {ν m_mol : ι → ℝ} (C : ι → ℝ → ℝ)
    (T₀ T₁ T : ℝ) : Tendsto (fun m ↦ T *
      ∫ s in T₁..T, kirchhoffRemainder ν m_mol C T₀ m s / s ^ 2) atTop (𝓝 0) := by
  have hinv : Tendsto (fun m : ℝ ↦ -(1 / m)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_id).neg
  let c : ℝ := T * ∫ s in T₁..T, (∫ u in T₀..s, ∑ i : ι, ν i * m_mol i * C i u) / s ^ 2
  have heq : ∀ m : ℝ, T * ∫ s in T₁..T, kirchhoffRemainder ν m_mol C T₀ m s / s ^ 2 =
      -(1 / m) * c := fun m ↦ by
    simp_rw [kirchhoffRemainder_factor, mul_div_assoc, intervalIntegral.integral_const_mul]
    dsimp only [c]; ring
  simp_rw [heq]; simpa using hinv.mul_const c

/-- Effective $m_{\mathrm{mix}} \to \infty$ convergence of equilibrium-line coefficients
`(lam, β, sig)` and `Q` to the constant-$\Delta H^\circ$ formulas (`Lemma \label{constancy}` and
Section `\label{path}` limit $\lambda \to \Delta H^{\circ,\mathrm{ref}} -
\varepsilon\ln P^\circ$). -/
theorem limit_eqlines_coefficients [Fintype ι] {dGdξ Q r : ℝ → ℝ → ℝ → ℝ} {ε₂ : ℝ → ℝ → ℝ}
    {dG₀ dS₀ : ℝ → ℝ → ℝ} {lam eps β sig : ℝ → ℝ} {ν m_mol : ι → ℝ} {C : ι → ℝ → ℝ}
    {dH_ref dG_ref₁ eps_lim R P₀ T₀ T₁ : ℝ} (hR : R ≠ 0) (hP₀ : 0 < P₀) (hT₀ : 0 < T₀)
    (hT₁ : 0 < T₁) (hC : ∀ i, ContinuousOn (C i) (Ioi 0))
    (hForm : ∀ m > 0, ∀ T > 0, ∀ P > 0,
      dGdξ m T P = lam m + eps m * Real.log P + β m * T + sig m * Real.log T + r m T P)
    (hr_lim : ∀ T > 0, ∀ P > 0, Tendsto (fun m ↦ r m T P) atTop (𝓝 0))
    (hQ₀ : ∀ m > 0, ∀ T > 0, Q m T P₀ = Real.exp (-ε₂ T P₀ / (R * T)))
    (hQ_pos : ∀ m > 0, ∀ T > 0, ∀ P > 0, 0 < Q m T P)
    (hGibbs : ∀ m > 0, ∀ T > 0, ∀ P > 0,
      dGdξ m T P = dG₀ m T + R * T * Real.log (Q m T P) + ε₂ T P)
    (hdG : ∀ m > 0, ∀ T > 0, HasDerivAt (dG₀ m) (-dS₀ m T) T)
    (hH : ∀ m > 0, ∀ T > 0,
      dH_ref + kirchhoffRemainder ν m_mol C T₀ m T = dG₀ m T + T * dS₀ m T)
    (hdG_lim : Tendsto (fun m ↦ dG₀ m T₁) atTop (𝓝 dG_ref₁))
    (heps_lim : Tendsto eps atTop (𝓝 eps_lim)) :
    Tendsto sig atTop (𝓝 0) ∧
      Tendsto (fun m ↦ lam m + eps m * Real.log P₀) atTop (𝓝 dH_ref) ∧
      Tendsto lam atTop (𝓝 (dH_ref - eps_lim * Real.log P₀)) ∧
      Tendsto β atTop (𝓝 ((dG_ref₁ - dH_ref) / T₁)) ∧
      (∀ T₂ > 0, ∀ P' > 0, Tendsto (fun m ↦ Q m T₂ P') atTop
        (𝓝 (Real.exp ((eps_lim * Real.log (P' / P₀) - ε₂ T₂ P') / (R * T₂))))) := by
  let E : ℝ → ℝ → ℝ := fun m T ↦ T * ∫ s in T₁..T, kirchhoffRemainder ν m_mol C T₀ m s / s ^ 2
  let E_tot : ℝ → ℝ → ℝ := fun m T ↦ E m T + r m T P₀
  have hE_lim (T : ℝ) : Tendsto (fun m ↦ E m T) atTop (𝓝 0) := tendsto_kirchhoff_E_zero C T₀ T₁ T
  have hEt_lim (T : ℝ) (hT : 0 < T) : Tendsto (fun m ↦ E_tot m T) atTop (𝓝 0) := by
    simpa using (hE_lim T).add (hr_lim T hT P₀ hP₀)
  have hdev (m : ℝ) (hm : 0 < m) :=
    nonconstEnthalpy_eqlines_deviations hR hP₀ hT₁ (hForm m hm) (hQ₀ m hm) (hQ_pos m hm)
      (hGibbs m hm) (hdG m hm) (hH m hm) (continuousOn_kirchhoffRemainder_Ioi hT₀ hC)
  have hsig : Tendsto sig atTop (𝓝 0) := by
    have h0 := ((((hEt_lim 1 one_pos).const_mul 2).sub ((hEt_lim 2 two_pos).const_mul 3)).add
      (hEt_lim 4 (by norm_num))).div_const (Real.log 2)
    simp only [mul_zero, sub_zero, add_zero, zero_div] at h0
    exact Tendsto.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun m hm ↦ (hdev m hm).1.symm) h0
  have hlam_sum : Tendsto (fun m ↦ lam m + eps m * Real.log P₀) atTop (𝓝 dH_ref) := by
    have h0 := (tendsto_const_nhds (x := dH_ref)).add
      ((hEt_lim 4 (by norm_num)).sub ((hEt_lim 2 two_pos).const_mul 2))
    rw [mul_zero, sub_zero, add_zero] at h0
    exact Tendsto.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun m hm ↦
      by linarith [(hdev m hm).2.1] :
        (fun m ↦ dH_ref + (E_tot m 4 - 2 * E_tot m 2)) =ᶠ[atTop] _) h0
  have hlam : Tendsto lam atTop (𝓝 (dH_ref - eps_lim * Real.log P₀)) := by
    rw [show lam = fun m ↦ (lam m + eps m * Real.log P₀) - eps m * Real.log P₀ from
      funext fun m ↦ by ring]
    exact hlam_sum.sub (heps_lim.mul_const (Real.log P₀))
  have hβ : Tendsto β atTop (𝓝 ((dG_ref₁ - dH_ref) / T₁)) := by
    have h0 := ((hdG_lim.sub_const dH_ref).div_const T₁).sub
      (((hEt_lim 1 one_pos).sub ((hEt_lim 2 two_pos).const_mul 2)).add (hEt_lim 4 (by norm_num)))
    rw [mul_zero, sub_zero, add_zero, sub_zero] at h0
    exact Tendsto.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun m hm ↦
      by linarith [(hdev m hm).2.2.1] : (fun m ↦ (dG₀ m T₁ - dH_ref) / T₁ -
        (E_tot m 1 - 2 * E_tot m 2 + E_tot m 4)) =ᶠ[atTop] _) h0
  refine ⟨hsig, hlam_sum, hlam, hβ, fun T₂ hT₂ P' hP' ↦ Tendsto.congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun m hm ↦ ((hdev m hm).2.2.2 T₂ hT₂ P' hP').symm) ?_⟩
  have h1 := Real.continuous_exp.continuousAt.tendsto.comp
    (((heps_lim.mul_const (Real.log (P' / P₀))).sub_const (ε₂ T₂ P')).div_const (R * T₂))
  have harg : Tendsto (fun m ↦ (((E_tot m 4 - 2 * E_tot m 2) -
      (E_tot m 1 - 2 * E_tot m 2 + E_tot m 4) * T₂ + sig m * Real.log T₂ +
      E m T₂ + r m T₂ P') / (R * T₂))) atTop (𝓝 0) := by
    have h0 := ((((((hEt_lim 4 (by norm_num)).sub ((hEt_lim 2 two_pos).const_mul 2)).sub
      ((((hEt_lim 1 one_pos).sub ((hEt_lim 2 two_pos).const_mul 2)).add
        (hEt_lim 4 (by norm_num))).mul_const T₂)).add
      (hsig.mul_const (Real.log T₂))).add (hE_lim T₂)).add (hr_lim T₂ hT₂ P' hP')).div_const
      (R * T₂)
    simpa only [mul_zero, zero_mul, sub_zero, add_zero, zero_div] using h0
  have h2 : Tendsto (fun m ↦ Real.exp (((E_tot m 4 - 2 * E_tot m 2) -
      (E_tot m 1 - 2 * E_tot m 2 + E_tot m 4) * T₂ + sig m * Real.log T₂ +
      E m T₂ + r m T₂ P') / (R * T₂))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp harg
  simpa only [Function.comp_def, mul_one] using h1.mul h2

/-- Effective $m_{\mathrm{mix}} \to \infty$ convergence of $\nabla Q$ and the maximal-reaction
slope ratio $(\partial Q / \partial P) / (\partial Q / \partial T)$ (`Lemma \label{constancy}`). -/
theorem limit_activityQuotient_ratio [Fintype ι] {dGdξ Q r : ℝ → ℝ → ℝ → ℝ} {ε₂ : ℝ → ℝ → ℝ}
    {dG₀ dS₀ : ℝ → ℝ → ℝ} {lam eps β sig drT drP : ℝ → ℝ} {ν m_mol : ι → ℝ} {C : ι → ℝ → ℝ}
    {dH_ref dG_ref₁ eps_lim R P₀ T₀ T₁ T₂ P' dεT dεP : ℝ} (hR : R ≠ 0) (hP₀ : 0 < P₀)
    (hT₀ : 0 < T₀) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hP' : 0 < P')
    (hC : ∀ i, ContinuousOn (C i) (Ioi 0))
    (hForm : ∀ m > 0, ∀ T > 0, ∀ P > 0,
      dGdξ m T P = lam m + eps m * Real.log P + β m * T + sig m * Real.log T + r m T P)
    (hr_lim : ∀ T > 0, ∀ P > 0, Tendsto (fun m ↦ r m T P) atTop (𝓝 0))
    (hrT : ∀ m > 0, HasDerivAt (fun t ↦ r m t P') (drT m) T₂)
    (hrP : ∀ m > 0, HasDerivAt (fun p ↦ r m T₂ p) (drP m) P')
    (hdrT_lim : Tendsto drT atTop (𝓝 0)) (hdrP_lim : Tendsto drP atTop (𝓝 0))
    (hQ₀ : ∀ m > 0, ∀ T > 0, Q m T P₀ = Real.exp (-ε₂ T P₀ / (R * T)))
    (hQ_pos : ∀ m > 0, ∀ T > 0, ∀ P > 0, 0 < Q m T P)
    (hGibbs : ∀ m > 0, ∀ T > 0, ∀ P > 0,
      dGdξ m T P = dG₀ m T + R * T * Real.log (Q m T P) + ε₂ T P)
    (hdG : ∀ m > 0, ∀ T > 0, HasDerivAt (dG₀ m) (-dS₀ m T) T)
    (hH : ∀ m > 0, ∀ T > 0,
      dH_ref + kirchhoffRemainder ν m_mol C T₀ m T = dG₀ m T + T * dS₀ m T)
    (hdG_lim : Tendsto (fun m ↦ dG₀ m T₁) atTop (𝓝 dG_ref₁))
    (heps_lim : Tendsto eps atTop (𝓝 eps_lim))
    (hεT : HasDerivAt (fun t ↦ ε₂ t P') dεT T₂) (hεP : HasDerivAt (fun p ↦ ε₂ T₂ p) dεP P') :
    let Q_lim := Real.exp ((eps_lim * Real.log (P' / P₀) - ε₂ T₂ P') / (R * T₂))
    let gT_lim := ((-T₂ * dεT - eps_lim * Real.log (P' / P₀) + ε₂ T₂ P') / (R * T₂ ^ 2)) * Q_lim
    let gP_lim := ((eps_lim / P' - dεP) / (R * T₂)) * Q_lim
    Tendsto (fun m ↦ partialFst (Function.uncurry (Q m)) (T₂, P')) atTop (𝓝 gT_lim) ∧
      Tendsto (fun m ↦ partialSnd (Function.uncurry (Q m)) (T₂, P')) atTop (𝓝 gP_lim) ∧
      (-T₂ * dεT - eps_lim * Real.log (P' / P₀) + ε₂ T₂ P' ≠ 0 →
        Tendsto (fun m ↦ partialSnd (Function.uncurry (Q m)) (T₂, P') /
          partialFst (Function.uncurry (Q m)) (T₂, P')) atTop
          (𝓝 (T₂ * (eps_lim / P' - dεP) /
            (-T₂ * dεT - eps_lim * Real.log (P' / P₀) + ε₂ T₂ P')))) := by
  intro Q_lim gT_lim gP_lim
  obtain ⟨hsig_lim, _, _, _, hQ_lim⟩ :=
    limit_eqlines_coefficients hR hP₀ hT₀ hT₁ hC hForm hr_lim hQ₀ hQ_pos hGibbs hdG hH hdG_lim
      heps_lim
  let E : ℝ → ℝ → ℝ := fun m T ↦ T * ∫ s in T₁..T, kirchhoffRemainder ν m_mol C T₀ m s / s ^ 2
  let E_tot : ℝ → ℝ → ℝ := fun m T ↦ E m T + r m T P₀
  have hE_lim (T : ℝ) : Tendsto (fun m ↦ E m T) atTop (𝓝 0) := tendsto_kirchhoff_E_zero C T₀ T₁ T
  have hEt_lim (T : ℝ) (hT : 0 < T) : Tendsto (fun m ↦ E_tot m T) atTop (𝓝 0) := by
    simpa using (hE_lim T).add (hr_lim T hT P₀ hP₀)
  have hv_cont m :=
    continuousOn_kirchhoffRemainder_Ioi (ν := ν) (m_mol := m_mol) (m_mix := m) hT₀ hC
  have hv_lim : Tendsto (fun m ↦ kirchhoffRemainder ν m_mol C T₀ m T₂) atTop (𝓝 0) := by
    have hinv : Tendsto (fun m : ℝ ↦ -(1 / m)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_id).neg
    simp_rw [kirchhoffRemainder_factor]; simpa using hinv.mul_const _
  have hdev (m : ℝ) (hm : 0 < m) := nonconstEnthalpy_eqlines_deviations hR hP₀ hT₁ (hForm m hm)
    (hQ₀ m hm) (hQ_pos m hm) (hGibbs m hm) (hdG m hm) (hH m hm) (hv_cont m)
  have hFst_eq (m : ℝ) (hm : 0 < m) : partialFst (Function.uncurry (Q m)) (T₂, P') =
      ((-T₂ * dεT - eps m * Real.log (P' / P₀) + ε₂ T₂ P' - (E_tot m 4 - 2 * E_tot m 2) +
        sig m * (1 - Real.log T₂) + (T₂ * drT m - r m T₂ P') +
        kirchhoffRemainder ν m_mol C T₀ m T₂) / (R * T₂ ^ 2)) * Q m T₂ P' := by
    let b₁ := E_tot m 4 - 2 * E_tot m 2; let b₂ := -(E_tot m 1 - 2 * E_tot m 2 + E_tot m 4)
    let L : ℝ → ℝ := fun t ↦ (eps m * Real.log (P' / P₀) - ε₂ t P' + b₁ + sig m * Real.log t +
      r m t P') / (R * t) + b₂ / R + (1 / R) * ∫ s in T₁..t, kirchhoffRemainder ν m_mol C T₀ m s /
        s ^ 2
    have hL_eq : (fun t ↦ Q m t P') =ᶠ[𝓝 T₂] fun t ↦ Real.exp (L t) := by
      filter_upwards [Ioi_mem_nhds hT₂] with t ht
      rw [(hdev m hm).2.2.2 t ht P' hP', ← Real.exp_add]
      congr 1; dsimp only [L, E, E_tot, b₁, b₂]; field_simp [hR, ht.ne']; ring
    have hnum : HasDerivAt (fun t ↦ eps m * Real.log (P' / P₀) - ε₂ t P' + b₁ +
        sig m * Real.log t + r m t P') (-dεT + sig m * T₂⁻¹ + drT m) T₂ :=
      (((((hasDerivAt_const T₂ (eps m * Real.log (P' / P₀))).fun_sub hεT).add_const b₁).fun_add
        ((Real.hasDerivAt_log hT₂.ne').const_mul (sig m))).fun_add (hrT m hm)).congr_deriv
        (by ring)
    have hdiv1 := hnum.fun_div (show HasDerivAt (fun t ↦ R * t) R T₂ from
      by simpa using (hasDerivAt_id' T₂).const_mul R) (mul_ne_zero hR hT₂.ne')
    let f : ℝ → ℝ := fun s ↦ kirchhoffRemainder ν m_mol C T₀ m s / s ^ 2
    have hfc : ContinuousOn f (Ioi 0) :=
      (hv_cont m).div (continuousOn_id.pow 2) fun s hs ↦ pow_ne_zero 2 hs.ne'
    have hint_d : HasDerivAt (fun t ↦ ∫ s in T₁..t, f s) (f T₂) T₂ :=
      intervalIntegral.integral_hasDerivAt_right
        ((hfc.mono ((convex_Ioi (0 : ℝ)).ordConnected.uIcc_subset hT₁ hT₂)).intervalIntegrable)
        (hfc.stronglyMeasurableAtFilter isOpen_Ioi T₂ hT₂)
        (hfc.continuousAt (isOpen_Ioi.mem_nhds hT₂))
    have hLd : HasDerivAt L ((-T₂ * dεT - eps m * Real.log (P' / P₀) + ε₂ T₂ P' - b₁ +
        sig m * (1 - Real.log T₂) + (T₂ * drT m - r m T₂ P') +
        kirchhoffRemainder ν m_mol C T₀ m T₂) / (R * T₂ ^ 2)) T₂ := by
      refine ((hdiv1.add_const (b₂ / R)).fun_add (hint_d.const_mul (1 / R))).congr_deriv ?_
      dsimp only [f]; field_simp [hR, hT₂.ne']; ring
    have hdQ := (hLd.exp).congr_of_eventuallyEq hL_eq
    rw [partialFst_def]; change deriv (fun t ↦ Q m t P') T₂ = _
    rw [hdQ.deriv, hL_eq.eq_of_nhds]; ring
  have hSnd_eq (m : ℝ) (hm : 0 < m) : partialSnd (Function.uncurry (Q m)) (T₂, P') =
      ((eps m / P' - dεP + drP m) / (R * T₂)) * Q m T₂ P' := by
    let tail := ((E_tot m 4 - 2 * E_tot m 2) - (E_tot m 1 - 2 * E_tot m 2 + E_tot m 4) * T₂ +
      sig m * Real.log T₂ + E m T₂) / (R * T₂)
    have hL_eq : (fun p ↦ Q m T₂ p) =ᶠ[𝓝 P'] fun p ↦
        Real.exp ((eps m * Real.log (p / P₀) - ε₂ T₂ p + r m T₂ p) / (R * T₂) + tail) := by
      filter_upwards [Ioi_mem_nhds hP'] with p hp
      rw [(hdev m hm).2.2.2 T₂ hT₂ p hp, ← Real.exp_add]
      congr 1; dsimp only [tail]; ring
    have hlogp : HasDerivAt (fun p ↦ Real.log (p / P₀)) P'⁻¹ P' :=
      (((hasDerivAt_id' P').div_const P₀).log (div_pos hP' hP₀).ne').congr_deriv
        (by field_simp [hP₀.ne', hP'.ne'])
    have hdP := ((((((hlogp.const_mul (eps m)).fun_sub hεP).fun_add (hrP m hm)).div_const
      (R * T₂)).add_const tail).exp).congr_of_eventuallyEq hL_eq
    rw [partialSnd_def]; change deriv (fun p ↦ Q m T₂ p) P' = _
    rw [hdP.deriv, hL_eq.eq_of_nhds]; field_simp [hR, hT₂.ne', hP'.ne']
  have hFst_lim : Tendsto (fun m ↦ partialFst (Function.uncurry (Q m)) (T₂, P')) atTop
      (𝓝 gT_lim) := by
    refine Tendsto.congr' (EventuallyEq.symm ((eventually_gt_atTop (0 : ℝ)).mono hFst_eq)) ?_
    have hnum : Tendsto (fun m ↦ -T₂ * dεT - eps m * Real.log (P' / P₀) + ε₂ T₂ P' -
        (E_tot m 4 - 2 * E_tot m 2) + sig m * (1 - Real.log T₂) +
        (T₂ * drT m - r m T₂ P') + kirchhoffRemainder ν m_mol C T₀ m T₂) atTop
        (𝓝 (-T₂ * dεT - eps_lim * Real.log (P' / P₀) + ε₂ T₂ P')) := by
      have hdr : Tendsto (fun m ↦ T₂ * drT m - r m T₂ P') atTop (𝓝 0) := by
        simpa using (hdrT_lim.const_mul T₂).sub (hr_lim T₂ hT₂ P' hP')
      have h0 := ((((((tendsto_const_nhds (x := -T₂ * dεT)).sub
        (heps_lim.mul_const (Real.log (P' / P₀)))).add_const (ε₂ T₂ P')).sub
        ((hEt_lim 4 (by norm_num)).sub ((hEt_lim 2 two_pos).const_mul 2))).add
        (hsig_lim.mul_const (1 - Real.log T₂))).add hdr).add hv_lim
      simpa only [mul_zero, sub_zero, zero_mul, add_zero] using h0
    exact (hnum.div_const (R * T₂ ^ 2)).mul (hQ_lim T₂ hT₂ P' hP')
  have hSnd_lim : Tendsto (fun m ↦ partialSnd (Function.uncurry (Q m)) (T₂, P')) atTop
      (𝓝 gP_lim) := by
    refine Tendsto.congr' (EventuallyEq.symm ((eventually_gt_atTop (0 : ℝ)).mono hSnd_eq)) ?_
    have hnum := (((heps_lim.div_const P').sub_const dεP).add hdrP_lim).div_const (R * T₂)
    simpa only [add_zero] using hnum.mul (hQ_lim T₂ hT₂ P' hP')
  refine ⟨hFst_lim, hSnd_lim, fun hne ↦ ?_⟩
  have hgT_ne : gT_lim ≠ 0 :=
    mul_ne_zero (div_ne_zero hne (mul_ne_zero hR (pow_ne_zero 2 hT₂.ne'))) (Real.exp_pos _).ne'
  have hratio : gP_lim / gT_lim = T₂ * (eps_lim / P' - dεP) /
      (-T₂ * dεT - eps_lim * Real.log (P' / P₀) + ε₂ T₂ P') := by
    dsimp only [gP_lim, gT_lim, Q_lim]; field_simp [hR, hT₂.ne', hne, (Real.exp_pos _).ne']
  rw [← hratio]; exact hSnd_lim.div hFst_lim hgT_ne

end NonConstantEnthalpy

end Papers.arxiv_2209_12363
