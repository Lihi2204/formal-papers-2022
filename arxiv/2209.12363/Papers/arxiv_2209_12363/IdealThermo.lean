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
public import PaperLib.Analysis.Calculus.PlanarPartial

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Ideal-Solution Thermodynamics and Electrochemistry

Formalization of Section `\label{idealised}` (`main.tex` lines 170–870) of Tristram de Piro,
*Equilibria in Electrochemistry and Maximal Rates of Reaction* (`arXiv:2209.12363`), proving:

* Gibbs differential (`gibbsEnergy_hasFDerivAt`, `gibbsEnergy_deriv_along_path`),
* extent (`extentDeriv_eq_sum_chemPotential`, `extentDeriv_eq_stdGibbsChange_add_log`,
  `chemEq_iff_activityQuotient_eq_exp`, `equivalences_standardCell`, `nernst_standardCell`,
  `stdGibbsChange_eq_nernst_diff`), van 't Hoff (`gibbsHelmholtz_integral`,
  `gibbsHelmholtz_const_enthalpy`, `vantHoff_integral_with_error`, `levelSetD_const_enthalpy_eqs`),
* lines/roots (`eqlines_eps_ne_zero`, `eqlines_eps_eq_zero`, `exists_temp_eq_zero_of_log_linear`,
  `chemEqLocus_vertical_of_temp_eq_zero`, `unique_or_two_roots_of_log_linear`),
* cells (`extentDeriv_eq_iff_potential_eq_of_eps_zero`, `electrochem_potential_diff_with_error`,
  `electrochem_potential_diff_general`)
  under standard Lean axioms.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2209_12363

private lemma hasDerivAt_update_slice {ι : Type*} [Finite ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    {n : ι → ℝ} (hf : DifferentiableAt ℝ f n) (i : ι) :
    HasDerivAt (fun x ↦ f (Function.update n i x)) ((fderiv ℝ f n) (Pi.single i 1)) (n i) := by
  obtain ⟨_⟩ := nonempty_fintype ι
  simp_rw [show ∀ x : ℝ, Function.update n i x = n + (x - n i) • Pi.single i (1 : ℝ) from
    fun x ↦ by ext j; by_cases h : j = i <;> simp [h]]
  have hid : HasDerivAt (fun x : ℝ ↦ n + (x - n i) • Pi.single i (1 : ℝ))
      (Pi.single i (1 : ℝ)) (n i) := by
    simpa using (((hasDerivAt_id' (n i)).sub_const (n i)).smul_const _).const_add n
  have hf' : HasFDerivAt f (fderiv ℝ f n) (n + (n i - n i) • Pi.single i (1 : ℝ)) := by
    simpa using hf.hasFDerivAt
  exact hf'.comp_hasDerivAt (n i) hid

section GibbsDifferential
variable {ι : Type*}
/-- Temperature partial derivative $(\partial G / \partial T)_{P,n} = -S$ from the first law. -/
theorem gibbsEnergy_hasDerivAt_T {U V S : ℝ × ℝ × (ι → ℝ) → ℝ} {T₀ P : ℝ} {n : ι → ℝ}
    {V' S' : ℝ} (hU : HasDerivAt (fun T ↦ U (T, P, n)) (T₀ * S' - P * V') T₀)
    (hV : HasDerivAt (fun T ↦ V (T, P, n)) V' T₀) (hS : HasDerivAt (fun T ↦ S (T, P, n)) S' T₀) :
    HasDerivAt (fun T ↦ gibbsEnergy U V S (T, P, n)) (-S (T₀, P, n)) T₀ := by
  simp_rw [gibbsEnergy_apply]; exact ((hU.fun_add (hV.const_mul P)).fun_sub
    ((hasDerivAt_id' T₀).fun_mul hS)).congr_deriv (by ring)

/-- Pressure partial derivative $(\partial G / \partial P)_{T,n} = V$ from the first law. -/
theorem gibbsEnergy_hasDerivAt_P {U V S : ℝ × ℝ × (ι → ℝ) → ℝ} {T P₀ : ℝ} {n : ι → ℝ}
    {V' S' : ℝ} (hU : HasDerivAt (fun P ↦ U (T, P, n)) (T * S' - P₀ * V') P₀)
    (hV : HasDerivAt (fun P ↦ V (T, P, n)) V' P₀) (hS : HasDerivAt (fun P ↦ S (T, P, n)) S' P₀) :
    HasDerivAt (fun P ↦ gibbsEnergy U V S (T, P, n)) (V (T, P₀, n)) P₀ := by
  simp_rw [gibbsEnergy_apply]; exact ((hU.fun_add ((hasDerivAt_id' P₀).fun_mul hV)).fun_sub
    (hS.const_mul T)).congr_deriv (by ring)

/-- Total Fréchet differential $dG = -S\,dT + V\,dP + \sum_i \mu_i\,dn_i$ on `ℝ × ℝ × (ι → ℝ)`. -/
theorem gibbsEnergy_hasFDerivAt [Fintype ι] [DecidableEq ι] {U V S : ℝ × ℝ × (ι → ℝ) → ℝ}
    {Lu Lv Ls : ℝ × ℝ × (ι → ℝ) →L[ℝ] ℝ} {p : ℝ × ℝ × (ι → ℝ)} (hU : HasFDerivAt U Lu p)
    (hV : HasFDerivAt V Lv p) (hS : HasFDerivAt S Ls p)
    (hLawT : Lu (1, 0, 0) = p.1 * Ls (1, 0, 0) - p.2.1 * Lv (1, 0, 0))
    (hLawP : Lu (0, 1, 0) = p.1 * Ls (0, 1, 0) - p.2.1 * Lv (0, 1, 0)) :
    HasFDerivAt (gibbsEnergy U V S) (-S p • ContinuousLinearMap.fst ℝ ℝ (ℝ × (ι → ℝ)) +
      V p • ((ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _)) +
      ∑ i : ι, chemPotential (gibbsEnergy U V S) i p • ((ContinuousLinearMap.proj (R := ℝ) i).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _)))) p := by
  let pP := (ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × (ι → ℝ)))
  let LG := Lu + (p.2.1 • Lv + V p • pP) - (p.1 • Ls + S p • ContinuousLinearMap.fst ℝ ℝ _)
  have hG : HasFDerivAt (gibbsEnergy U V S) LG p := by
    rw [show gibbsEnergy U V S = fun q ↦ U q + q.2.1 * V q - q.1 * S q from
      funext (gibbsEnergy_def U V S)]
    exact (hU.fun_add ((hasFDerivAt_fst.comp p hasFDerivAt_snd).fun_mul hV)).fun_sub
      (hasFDerivAt_fst.fun_mul hS)
  have hT_eq : LG (1, 0, 0) = -S p := by simp [LG, pP, hLawT]
  have hP_eq : LG (0, 1, 0) = V p := by simp [LG, pP, hLawP]; ring
  have hn_eq : ∀ i : ι, LG (0, 0, Pi.single i 1) = chemPotential (gibbsEnergy U V S) i p :=
    fun i ↦ by
      have hγn : HasDerivAt (fun x : ℝ ↦ (p.1, p.2.1, Function.update p.2.2 i x))
          ((0 : ℝ), (0 : ℝ), Pi.single i (1 : ℝ)) (p.2.2 i) := by
        simp_rw [show ∀ x : ℝ, Function.update p.2.2 i x = p.2.2 + (x - p.2.2 i) •
          Pi.single i (1 : ℝ) from fun x ↦ by ext j; by_cases h : j = i <;> simp [h]]
        exact (hasDerivAt_const _ p.1).prodMk ((hasDerivAt_const _ p.2.1).prodMk (by
          simpa using (((hasDerivAt_id' (p.2.2 i)).sub_const (p.2.2 i)).smul_const
            (Pi.single i (1 : ℝ))).const_add p.2.2))
      have hG' : HasFDerivAt (gibbsEnergy U V S) LG
          (p.1, p.2.1, Function.update p.2.2 i (p.2.2 i)) := by simpa using hG
      rw [chemPotential_def, ← (hG'.comp_hasDerivAt (p.2.2 i) hγn).deriv]; rfl
  convert hG using 1; apply ContinuousLinearMap.ext; rintro ⟨dT, dP, dn⟩
  rw [show (dT, dP, dn) = dT • (1, 0, 0) + dP • (0, 1, 0) + ∑ i, dn i • (0, 0, Pi.single i 1) by
    ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, hT_eq, hP_eq, hn_eq]
  simp [mul_comm, Pi.single_apply]

/-- Differential of Gibbs energy along a differentiable thermodynamic path. -/
theorem gibbsEnergy_deriv_along_path [Fintype ι] [DecidableEq ι] {U V S : ℝ × ℝ × (ι → ℝ) → ℝ}
    {Lu Lv Ls : ℝ × ℝ × (ι → ℝ) →L[ℝ] ℝ} {T P : ℝ → ℝ} {n : ℝ → ι → ℝ} {t T' P' : ℝ}
    {n' : ι → ℝ} (hU : HasFDerivAt U Lu (T t, P t, n t)) (hV : HasFDerivAt V Lv (T t, P t, n t))
    (hS : HasFDerivAt S Ls (T t, P t, n t)) (hLawT : Lu (1, 0, 0) = T t * Ls (1, 0, 0) -
      P t * Lv (1, 0, 0)) (hLawP : Lu (0, 1, 0) = T t * Ls (0, 1, 0) - P t * Lv (0, 1, 0))
    (hT : HasDerivAt T T' t) (hP : HasDerivAt P P' t)
    (hn : ∀ i, HasDerivAt (fun s ↦ n s i) (n' i) t) : HasDerivAt (fun s ↦
      gibbsEnergy U V S (T s, P s, n s)) (-S (T t, P t, n t) * T' + V (T t, P t, n t) * P' +
        ∑ i : ι, chemPotential (gibbsEnergy U V S) i (T t, P t, n t) * n' i) t := by
  simpa [Function.comp_def, smul_eq_mul] using (gibbsEnergy_hasFDerivAt hU hV hS hLawT
    hLawP).comp_hasDerivAt t (hT.prodMk (hP.prodMk (hasDerivAt_pi.mpr hn)))
end GibbsDifferential

section GibbsAndEquivalences
variable {ι : Type*}
/-- Reaction extent derivative $(\partial G / \partial \xi)_{T,P} = \sum_i \nu_i \mu_i$. -/
theorem extentDeriv_eq_sum_chemPotential [Fintype ι] [DecidableEq ι] (G : ℝ × ℝ × (ι → ℝ) → ℝ)
    (ν : ι → ℝ) (T P : ℝ) (n₀ : ι → ℝ) (ξ : ℝ)
    (hG : DifferentiableAt ℝ (fun m : ι → ℝ ↦ G (T, P, m)) (fun i ↦ n₀ i + ξ * ν i)) :
    extentDeriv G ν T P n₀ ξ =
      ∑ i : ι, ν i * chemPotential G i (T, P, fun j ↦ n₀ j + ξ * ν j) := by
  set n : ι → ℝ := fun j ↦ n₀ j + ξ * ν j
  have hpath : HasDerivAt (fun t j ↦ n₀ j + t * ν j) ν ξ := hasDerivAt_pi.mpr fun j ↦ by
    simpa using (hasDerivAt_const ξ (n₀ j)).fun_add ((hasDerivAt_id' ξ).mul_const (ν j))
  have hcomp : HasDerivAt (fun t ↦ G (T, P, fun j ↦ n₀ j + t * ν j))
      ((fderiv ℝ (fun m : ι → ℝ ↦ G (T, P, m)) n) ν) ξ := by
    simpa [Function.comp_def] using hG.hasFDerivAt.comp_hasDerivAt ξ hpath
  rw [extentDeriv_def, hcomp.deriv]
  conv_lhs => rw [show ν = ∑ i : ι, ν i • Pi.single i (1 : ℝ) by
    ext j; simp [Finset.sum_apply, Pi.single_apply]]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [chemPotential_def, (hasDerivAt_update_slice hG i).deriv]

/-- Standard Gibbs change $\Delta G^\circ(T) = \sum_i \nu_i \mu_i^\circ(T)$ on $[0, 1]$. -/
theorem stdGibbsChange_eq_sum_mul [Fintype ι] [DecidableEq ι] (G : ℝ × ℝ × (ι → ℝ) → ℝ)
    (ν : ι → ℝ) (P₀ T : ℝ) (n₀ μ₀ : ι → ℝ) (hG : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ
      (fun m : ι → ℝ ↦ G (T, P₀, m)) (fun j ↦ n₀ j + ξ * ν j)) (hμ : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      ∀ i, chemPotential G i (T, P₀, fun j ↦ n₀ j + ξ * ν j) = μ₀ i) :
    stdGibbsChange G ν P₀ T n₀ = ∑ i : ι, ν i * μ₀ i := by
  have hcongr : Set.EqOn (extentDeriv G ν T P₀ n₀) (fun _ ↦ ∑ i : ι, ν i * μ₀ i)
      (Set.uIcc 0 1) := fun ξ hξ ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hξ
    rw [extentDeriv_eq_sum_chemPotential G ν T P₀ n₀ ξ (hG ξ hξ)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hμ ξ hξ i]
  rw [stdGibbsChange_def, intervalIntegral.integral_congr hcongr]; simp

/-- Algebraic ideal chemical potential sum with error terms. -/
theorem sum_mul_idealChemPotential_add_error [Fintype ι] (ν μ₀ γ a : ι → ℝ) (R T : ℝ)
    (ha : ∀ i, 0 < a i) : ∑ i : ι, ν i * (idealChemPotential (μ₀ i) R T (a i) + γ i) =
      (∑ i : ι, ν i * μ₀ i) + R * T * Real.log (activityQuotient a ν) + ∑ i : ι, ν i * γ i := by
  simp_rw [idealChemPotential_def, mul_add, Finset.sum_add_distrib, log_activityQuotient ha ν,
    Finset.mul_sum]; exact congrArg (· + _) (congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring))

/-- Reaction extent derivative with error terms:
$(\partial G / \partial \xi)_{T,P} = \Delta G^\circ + R T \ln Q + \sum_i \nu_i \gamma_i$. -/
theorem extentDeriv_eq_stdGibbsChange_add_log_add_error [Fintype ι] [DecidableEq ι]
    (G : ℝ × ℝ × (ι → ℝ) → ℝ) (ν : ι → ℝ) (P₀ T P : ℝ) (n₀ μ₀ γ a : ι → ℝ) (R ξ : ℝ)
    (hG : DifferentiableAt ℝ (fun m : ι → ℝ ↦ G (T, P, m)) (fun j ↦ n₀ j + ξ * ν j))
    (hG₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun m : ι → ℝ ↦ G (T, P₀, m))
      (fun j ↦ n₀ j + t * ν j)) (hμ : ∀ i, chemPotential G i (T, P, fun j ↦ n₀ j + ξ * ν j) =
      idealChemPotential (μ₀ i) R T (a i) + γ i) (hμ₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i,
      chemPotential G i (T, P₀, fun j ↦ n₀ j + t * ν j) = μ₀ i) (ha : ∀ i, 0 < a i) :
    extentDeriv G ν T P n₀ ξ = stdGibbsChange G ν P₀ T n₀ +
      R * T * Real.log (activityQuotient a ν) + ∑ i : ι, ν i * γ i := by
  rw [extentDeriv_eq_sum_chemPotential G ν T P n₀ ξ hG,
    stdGibbsChange_eq_sum_mul G ν P₀ T n₀ μ₀ hG₀ hμ₀]; simp_rw [hμ]
  exact sum_mul_idealChemPotential_add_error ν μ₀ γ a R T ha

/-- Ideal extent derivative $(\partial G / \partial \xi)_{T,P} = \Delta G^\circ + R T \ln Q$. -/
theorem extentDeriv_eq_stdGibbsChange_add_log [Fintype ι] [DecidableEq ι]
    (G : ℝ × ℝ × (ι → ℝ) → ℝ) (ν : ι → ℝ) (P₀ T P : ℝ) (n₀ μ₀ a : ι → ℝ) (R ξ : ℝ)
    (hG : DifferentiableAt ℝ (fun m : ι → ℝ ↦ G (T, P, m)) (fun j ↦ n₀ j + ξ * ν j))
    (hG₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun m : ι → ℝ ↦ G (T, P₀, m))
      (fun j ↦ n₀ j + t * ν j)) (hμ : ∀ i, chemPotential G i (T, P, fun j ↦ n₀ j + ξ * ν j) =
      idealChemPotential (μ₀ i) R T (a i)) (hμ₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i,
      chemPotential G i (T, P₀, fun j ↦ n₀ j + t * ν j) = μ₀ i) (ha : ∀ i, 0 < a i) :
    extentDeriv G ν T P n₀ ξ = stdGibbsChange G ν P₀ T n₀ +
      R * T * Real.log (activityQuotient a ν) := by
  simpa using extentDeriv_eq_stdGibbsChange_add_log_add_error G ν P₀ T P n₀ μ₀ 0 a R ξ hG hG₀
    (fun i ↦ by simpa using hμ i) hμ₀ ha

/-- Ideal chemical potential $\mu_i = \mu_i^\circ$ holds iff $a_i = 1$ ($R, T \neq 0, a_i > 0$). -/
theorem idealChemPotential_eq_self_iff_one {μ₀ R T a : ℝ} (hR : R ≠ 0) (hT : T ≠ 0) (ha : 0 < a) :
    idealChemPotential μ₀ R T a = μ₀ ↔ a = 1 := by
  rw [idealChemPotential_def]; refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  rcases Real.log_eq_zero.mp ((mul_eq_zero.mp (by linarith : R * T * Real.log a = 0)).resolve_left
    (mul_ne_zero hR hT)) with h0 | h1 | hm1 <;> first | exact h1 | linarith

/-- Chemical equilibrium characterization $Q(T, P) = e^{-\Delta G^\circ(T) / (R T)}$. -/
theorem chemEq_iff_activityQuotient_eq_exp {dGdξ Q : ℝ → ℝ → ℝ} {dG₀ : ℝ → ℝ} {R T P : ℝ}
    (hR : R ≠ 0) (hT : T ≠ 0) (hQ : 0 < Q T P) (hdGdξ : dGdξ T P = dG₀ T + R * T * Real.log
      (Q T P)) : IsChemicalEquilibrium dGdξ T P ↔ Q T P = Real.exp (-dG₀ T / (R * T)) := by
  rw [isChemicalEquilibrium_def, hdGdξ]; refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [h, Real.log_exp]; field_simp; ring⟩
  rw [← Real.exp_log hQ]; congr 1; exact eq_div_of_mul_eq (mul_ne_zero hR hT) (by linarith)
end GibbsAndEquivalences

section Electrochemistry
variable {ι' ι : Type*}
/-- Chemical potential of a charged species splits as $\mu_{j,\mathrm{chem}} + \phi_j F z_j$. -/
theorem chemPotential_electrochem_inl [Fintype ι'] [DecidableEq ι'] [DecidableEq ι]
    (Uchem V S : ℝ × ℝ × (ι' ⊕ ι → ℝ) → ℝ) (φ : ι' → ℝ) (F : ℝ) (z : ι' → ℝ)
    (p : ℝ × ℝ × (ι' ⊕ ι → ℝ)) (j : ι') (hG : DifferentiableAt ℝ (fun x ↦ gibbsEnergy Uchem V S
      (p.1, p.2.1, Function.update p.2.2 (Sum.inl j) x)) (p.2.2 (Sum.inl j))) :
    chemPotential (gibbsEnergy (electrochemInternalEnergy Uchem φ F z) V S) (Sum.inl j) p =
      chemPotential (gibbsEnergy Uchem V S) (Sum.inl j) p + φ j * F * z j := by
  rw [chemPotential_def, chemPotential_def]
  set C : ℝ := ∑ k ∈ Finset.univ.erase j, φ k * F * z k * p.2.2 (Sum.inl k)
  rw [show (fun x ↦ gibbsEnergy (electrochemInternalEnergy Uchem φ F z) V S (p.1, p.2.1,
      Function.update p.2.2 (Sum.inl j) x)) = fun x ↦ gibbsEnergy Uchem V S (p.1, p.2.1,
      Function.update p.2.2 (Sum.inl j) x) + (φ j * F * z j * x + C) from funext fun x ↦ by
    rw [gibbsEnergy_electrochemInternalEnergy, electrostaticEnergy_def, ← Finset.add_sum_erase _ _
      (Finset.mem_univ j)]; simp only [Function.update_self, C]; congr 2; exact Finset.sum_congr
      rfl fun k hk ↦ by rw [Function.update_of_ne (by simpa using (Finset.mem_erase.mp hk).1)]]
  exact (hG.hasDerivAt.fun_add (by simpa using
    ((hasDerivAt_id' (p.2.2 (Sum.inl j))).const_mul (φ j * F * z j)).add_const C)).deriv

/-- Chemical potential of an uncharged species is unaffected by the electrostatic potential. -/
theorem chemPotential_electrochem_inr [Fintype ι'] [DecidableEq ι'] [DecidableEq ι]
    (Uchem V S : ℝ × ℝ × (ι' ⊕ ι → ℝ) → ℝ) (φ : ι' → ℝ) (F : ℝ) (z : ι' → ℝ)
    (p : ℝ × ℝ × (ι' ⊕ ι → ℝ)) (i : ι) :
    chemPotential (gibbsEnergy (electrochemInternalEnergy Uchem φ F z) V S) (Sum.inr i) p =
      chemPotential (gibbsEnergy Uchem V S) (Sum.inr i) p := by
  rw [chemPotential_def, chemPotential_def, show (fun x ↦ gibbsEnergy (electrochemInternalEnergy
    Uchem φ F z) V S (p.1, p.2.1, Function.update p.2.2 (Sum.inr i) x)) = fun x ↦ gibbsEnergy Uchem
    V S (p.1, p.2.1, Function.update p.2.2 (Sum.inr i) x) + electrostaticEnergy φ F z p.2.2 from
    funext fun x ↦ by rw [gibbsEnergy_electrochemInternalEnergy]; simp [electrostaticEnergy_def],
    deriv_add_const]

/-- Cell reaction decomposition $(\partial G / \partial \xi)_{T,P} =
(\partial G_{\mathrm{chem}'} / \partial \xi)_{T,P} + n_e E F$. -/
theorem extentDeriv_electrochem_cell [Fintype ι'] [Fintype ι] [DecidableEq ι'] [DecidableEq ι]
    (Uchem V S : ℝ × ℝ × (ι' ⊕ ι → ℝ) → ℝ) (φ : ι' → ℝ) (F : ℝ) (z : ι' → ℝ) (ν : ι' ⊕ ι → ℝ)
    (T P : ℝ) (n₀ : ι' ⊕ ι → ℝ) (ξ : ℝ) (eL eR : ι') (hne : eL ≠ eR) (nₑ : ℝ) (hG :
      DifferentiableAt ℝ (fun m ↦ gibbsEnergy Uchem V S (T, P, m)) (fun k ↦ n₀ k + ξ * ν k))
    (hzL : z eL = -1) (hzR : z eR = -1) (hνL : ν (Sum.inl eL) = nₑ) (hνR : ν (Sum.inl eR) = -nₑ)
    (hν0 : ∀ j, j ≠ eL → j ≠ eR → ν (Sum.inl j) = 0)
    (heChem : chemPotential (gibbsEnergy Uchem V S) (Sum.inl eL) (T, P, fun k ↦ n₀ k + ξ * ν k) =
      chemPotential (gibbsEnergy Uchem V S) (Sum.inl eR) (T, P, fun k ↦ n₀ k + ξ * ν k)) :
    extentDeriv (gibbsEnergy (electrochemInternalEnergy Uchem φ F z) V S) ν T P n₀ ξ =
      (∑ i : ι, ν (Sum.inr i) * chemPotential (gibbsEnergy Uchem V S) (Sum.inr i)
        (T, P, fun k ↦ n₀ k + ξ * ν k)) + nₑ * (φ eR - φ eL) * F := by
  set n : ι' ⊕ ι → ℝ := fun k ↦ n₀ k + ξ * ν k
  have hGel : DifferentiableAt ℝ (fun m ↦ gibbsEnergy (electrochemInternalEnergy Uchem φ F z)
      V S (T, P, m)) n := by simpa only [gibbsEnergy_electrochemInternalEnergy,
    electrostaticEnergy_def] using hG.fun_add (DifferentiableAt.fun_sum fun j _ ↦
      (differentiableAt_apply (Sum.inl j) n).const_mul _)
  have hGslice (j : ι') : DifferentiableAt ℝ (fun x ↦ gibbsEnergy Uchem V S
      (T, P, Function.update n (Sum.inl j) x)) (n (Sum.inl j)) :=
    (hasDerivAt_update_slice hG (Sum.inl j)).differentiableAt
  rw [extentDeriv_eq_sum_chemPotential _ ν T P n₀ ξ hGel, Fintype.sum_sum_type]
  have hc : (∑ j : ι', ν (Sum.inl j) * chemPotential (gibbsEnergy (electrochemInternalEnergy
      Uchem φ F z) V S) (Sum.inl j) (T, P, n)) = nₑ * (φ eR - φ eL) * F := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ eL), ← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ eR⟩), Finset.sum_eq_zero fun j hj ↦
      mul_eq_zero_of_left (hν0 j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        (Finset.mem_erase.mp hj).1) _, add_zero, chemPotential_electrochem_inl _ _ _ _ _ _ _ _
      (hGslice eL), chemPotential_electrochem_inl _ _ _ _ _ _ _ _ (hGslice eR), hνL, hνR, hzL,
      hzR, heChem]; ring
  rw [hc, add_comm]; simp_rw [chemPotential_electrochem_inr]; rfl

/-- Generalized Nernst equation for nonzero electron count $n_e$ and error terms $\varepsilon$. -/
theorem nernst_general {dG_chem Q E ε : ℝ → ℝ → ℝ} {dG₀ E₀ : ℝ → ℝ} {R F nₑ T P P₀ : ℝ}
    (hnₑ : nₑ ≠ 0) (hF : F ≠ 0) (hEl_P : dG_chem T P + nₑ * E T P * F = 0)
    (hEl_P₀ : dG_chem T P₀ + nₑ * E₀ T * F = 0) (hGibbs : dG_chem T P = dG₀ T + R * T *
      Real.log (Q T P) + ε T P) (hGibbs₀ : dG_chem T P₀ = dG₀ T + ε T P₀) :
    E T P - E₀ T = -(R * T * Real.log (Q T P) + ε T P - ε T P₀) / (nₑ * F) :=
  eq_div_of_mul_eq (mul_ne_zero hnₑ hF) (by linarith)

/-- Standard-cell Nernst equation ($n_e = 2$, $\varepsilon = 0$):
$E(T, P) - E^\circ(T) = -\frac{R T \ln Q(T, P)}{2 F}$. -/
theorem nernst_standardCell {dG_chem Q E : ℝ → ℝ → ℝ} {dG₀ E₀ : ℝ → ℝ} {R F T P P₀ : ℝ}
    (hF : F ≠ 0) (hEl_P : dG_chem T P + 2 * E T P * F = 0) (hEl_P₀ : dG_chem T P₀ + 2 * E₀ T * F =
      0) (hGibbs : dG_chem T P = dG₀ T + R * T * Real.log (Q T P)) (hGibbs₀ : dG_chem T P₀ =
      dG₀ T) : E T P - E₀ T = -(R * T * Real.log (Q T P)) / (2 * F) :=
  eq_div_of_mul_eq (mul_ne_zero two_ne_zero hF) (by linarith)

/-- Standard Gibbs change from cell potentials: $\Delta G^\circ(T) = 2 F (E - E^\circ)$. -/
theorem stdGibbsChange_eq_nernst_diff {dG_chem Q E : ℝ → ℝ → ℝ} {dG₀ E₀ : ℝ → ℝ} {R F T P P₀ : ℝ}
    (hF : F ≠ 0) (hEl_P : dG_chem T P + 2 * E T P * F = 0) (hEl_P₀ : dG_chem T P₀ +
      2 * E₀ T * F = 0) (hGibbs : dG_chem T P = dG₀ T + R * T * Real.log (Q T P)) (hGibbs₀ :
      dG_chem T P₀ = dG₀ T) (hChem : IsChemicalEquilibrium dG_chem T P) :
    dG₀ T = 2 * F * (E T P - E₀ T) := by
  rw [isChemicalEquilibrium_def] at hChem; rw [nernst_standardCell hF hEl_P hEl_P₀ hGibbs hGibbs₀]
  field_simp; linarith

/-- Standard-cell equilibrium equivalences at $(T, P^\circ)$ and $(T, P)$. -/
theorem equivalences_standardCell {dG_chem Q E : ℝ → ℝ → ℝ} {dG₀ E₀ : ℝ → ℝ} {R F T P P₀ : ℝ}
    (hR : R ≠ 0) (hT : T ≠ 0) (hF : F ≠ 0) (hQ_pos : 0 < Q T P) (hQ₀ : Q T P₀ = 1)
    (hGibbs : ∀ P', dG_chem T P' = dG₀ T + R * T * Real.log (Q T P')) (hEl_P : dG_chem T P + 2 *
      E T P * F = 0) (hEl_P₀ : dG_chem T P₀ + 2 * E₀ T * F = 0) : (IsChemicalEquilibrium dG_chem T
      P₀ ↔ dG₀ T = 0) ∧ (IsChemicalEquilibrium dG_chem T P₀ ∧ IsChemicalEquilibrium dG_chem T P →
      Q T P = 1 ∧ E T P = E₀ T) ∧ (Q T P = 1 ∧ IsChemicalEquilibrium dG_chem T P₀ →
      IsChemicalEquilibrium dG_chem T P) := by
  have hG₀ : dG_chem T P₀ = dG₀ T := by simp [hGibbs P₀, hQ₀]
  refine ⟨by simp [isChemicalEquilibrium_def, hG₀], ?_,
    fun _ ↦ by simp_all [isChemicalEquilibrium_def]⟩
  rintro ⟨hP₀, hP⟩; rw [isChemicalEquilibrium_def, hG₀] at hP₀
  rw [isChemicalEquilibrium_def, hGibbs P, hP₀, zero_add] at hP
  have hQ1 : Q T P = 1 := by rcases Real.log_eq_zero.mp ((mul_eq_zero.mp hP).resolve_left
    (mul_ne_zero hR hT)) with h | h | h <;> first | exact h | linarith
  have hN := nernst_standardCell hF hEl_P hEl_P₀ (hGibbs P) hG₀
  simp only [hQ1, Real.log_one, mul_zero, neg_zero, zero_div] at hN; exact ⟨hQ1, by linarith⟩
end Electrochemistry

-- ## van 't Hoff and Gibbs–Helmholtz Equations
private lemma integral_const_div_sq {c T₁ T₂ : ℝ} (hT : ∀ T ∈ Set.uIcc T₁ T₂, T ≠ 0) :
    (∫ T in T₁..T₂, c / T ^ 2) = c * (1 / T₁ - 1 / T₂) := by
  have hi : IntervalIntegrable (fun T : ℝ ↦ c / T ^ 2) volume T₁ T₂ := (continuousOn_const.div
    (continuousOn_id.pow 2) fun T ht ↦ pow_ne_zero 2 (hT T ht)).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun T ↦ -c * T⁻¹) (fun T ht ↦
    (((hasDerivAt_id' T).fun_inv (hT T ht)).const_mul (-c)).congr_deriv (by field_simp [hT T ht]))
    hi]; ring

private lemma integral_sub_const_div_sq {dH₀ : ℝ → ℝ} {c T₁ T₂ : ℝ}
    (hT : ∀ T ∈ Set.uIcc T₁ T₂, T ≠ 0) (hH : ContinuousOn dH₀ (Set.uIcc T₁ T₂)) :
    (∫ T in T₁..T₂, (dH₀ T - c) / T ^ 2) =
      (∫ T in T₁..T₂, dH₀ T / T ^ 2) - c * (1 / T₁ - 1 / T₂) := by
  have hc : IntervalIntegrable (fun T : ℝ ↦ c / T ^ 2) volume T₁ T₂ := (continuousOn_const.div
    (continuousOn_id.pow 2) fun T ht ↦ pow_ne_zero 2 (hT T ht)).intervalIntegrable
  have hHi : IntervalIntegrable (fun T ↦ dH₀ T / T ^ 2) volume T₁ T₂ :=
    (hH.div (continuousOn_id.pow 2) fun T ht ↦ pow_ne_zero 2 (hT T ht)).intervalIntegrable
  simp_rw [sub_div]; rw [intervalIntegral.integral_sub hHi hc, integral_const_div_sq hT]

/-- Euler reciprocity $(\partial \mu_i / \partial T)_{P,n} = -(\partial S / \partial n_i)$. -/
theorem deriv_chemPotential_T_eq_neg_partialS {ι : Type*} [DecidableEq ι]
    {G S : ℝ × ℝ × (ι → ℝ) → ℝ} {P : ℝ} {n : ι → ℝ} {i : ι} {T : ℝ} (hT : T ∈ Set.Ioi (0 : ℝ))
    (hG2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ G (q.1, P, Function.update n i q.2)) (Set.Ioi (0 : ℝ) ×ˢ
      Set.univ)) (hGT : ∀ q ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ, partialFst (fun r : ℝ × ℝ ↦
      G (r.1, P, Function.update n i r.2)) q = -S (q.1, P, Function.update n i q.2)) :
    deriv (fun t ↦ chemPotential G i (t, P, n)) T =
      -deriv (fun x ↦ S (T, P, Function.update n i x)) (n i) := by
  let F : ℝ × ℝ → ℝ := fun q ↦ G (q.1, P, Function.update n i q.2)
  rw [show deriv (fun t ↦ chemPotential G i (t, P, n)) T = partialFst (partialSnd F) (T, n i) by
    simp only [partialFst_def, partialSnd_def, chemPotential_def, F],
    partialFst_partialSnd_eq_partialSnd_partialFst (isOpen_Ioi.prod isOpen_univ) hG2
      (p := (T, n i)) ⟨hT, Set.mem_univ _⟩, partialSnd_congrOn (isOpen_Ioi.prod isOpen_univ)
      (p := (T, n i)) ⟨hT, Set.mem_univ _⟩ (F := partialFst F) hGT, partialSnd_neg, partialSnd_def]

/-- Gibbs–Helmholtz differential identity $(\Delta G^\circ / T)' = -\Delta H^\circ / T^2$. -/
theorem gibbsHelmholtz_deriv {dG₀ : ℝ → ℝ} {T dS₀ dH₀ : ℝ} (hT : T ≠ 0)
    (hdG : HasDerivAt dG₀ (-dS₀) T) (hH : dH₀ = dG₀ T + T * dS₀) :
    HasDerivAt (fun t ↦ dG₀ t / t) (-dH₀ / T ^ 2) T := by
  refine (hdG.fun_div (hasDerivAt_id' T) hT).congr_deriv ?_; rw [hH]; simp; ring

/-- Integral Gibbs–Helmholtz equation. -/
theorem gibbsHelmholtz_integral {dG₀ dS₀ dH₀ : ℝ → ℝ} {T₁ T₂ : ℝ} (hT_ne : ∀ T ∈ Set.uIcc T₁ T₂,
    T ≠ 0) (hdG : ∀ T ∈ Set.uIcc T₁ T₂, HasDerivAt dG₀ (-dS₀ T) T) (hH : ∀ T ∈ Set.uIcc T₁ T₂,
    dH₀ T = dG₀ T + T * dS₀ T) (hH_cont : ContinuousOn dH₀ (Set.uIcc T₁ T₂)) :
    dG₀ T₂ / T₂ - dG₀ T₁ / T₁ = -∫ T in T₁..T₂, dH₀ T / T ^ 2 := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun T hT ↦ gibbsHelmholtz_deriv (hT_ne T hT) (hdG T hT) (hH T hT))
    ((hH_cont.neg.div (continuousOn_id.pow 2) fun T ht ↦
      pow_ne_zero 2 (hT_ne T ht)).intervalIntegrable)
  simp_rw [neg_div, intervalIntegral.integral_neg] at hFTC; linarith

/-- Constant-enthalpy Gibbs–Helmholtz equation. -/
theorem gibbsHelmholtz_const_enthalpy {dG₀ dS₀ : ℝ → ℝ} {dH₀ T₁ T₂ : ℝ}
    (hT_ne : ∀ T ∈ Set.uIcc T₁ T₂, T ≠ 0) (hdG : ∀ T ∈ Set.uIcc T₁ T₂, HasDerivAt dG₀ (-dS₀ T) T)
    (hH : ∀ T ∈ Set.uIcc T₁ T₂, dH₀ = dG₀ T + T * dS₀ T) :
    dG₀ T₂ / T₂ - dG₀ T₁ / T₁ = dH₀ * (1 / T₂ - 1 / T₁) := by
  rw [gibbsHelmholtz_integral hT_ne hdG hH continuousOn_const, integral_const_div_sq hT_ne]; ring

/-- Linear relation for $\Delta G^\circ$ when $\Delta H^\circ$ is constant. -/
theorem stdGibbsChange_linear_const_enthalpy {dG₀ dS₀ : ℝ → ℝ} {dH₀ T₁ T₂ : ℝ} (hT₁ : T₁ ≠ 0)
    (hT₂ : T₂ ≠ 0) (hT_ne : ∀ T ∈ Set.uIcc T₁ T₂, T ≠ 0) (hdG : ∀ T ∈ Set.uIcc T₁ T₂,
      HasDerivAt dG₀ (-dS₀ T) T) (hH : ∀ T ∈ Set.uIcc T₁ T₂, dH₀ = dG₀ T + T * dS₀ T) :
    dG₀ T₁ = (T₁ / T₂) * dG₀ T₂ - (T₁ / T₂ - 1) * dH₀ := by
  have h := gibbsHelmholtz_const_enthalpy hT_ne hdG hH; field_simp at h ⊢; linarith

/-- van 't Hoff integral equation with general error term $\varepsilon(T)$. -/
theorem vantHoff_integral_with_error {Q dG₀ dS₀ dH₀ ε : ℝ → ℝ} {R T₁ T₂ : ℝ} (hR : R ≠ 0)
    (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) (hQ₁ : 0 < Q T₁) (hQ₂ : 0 < Q T₂) (hT_ne : ∀ T ∈ Set.uIcc T₁ T₂,
      T ≠ 0) (hdG : ∀ T ∈ Set.uIcc T₁ T₂, HasDerivAt dG₀ (-dS₀ T) T) (hH : ∀ T ∈ Set.uIcc T₁ T₂,
      dH₀ T = dG₀ T + T * dS₀ T) (hH_cont : ContinuousOn dH₀ (Set.uIcc T₁ T₂))
    (hEq₁ : dG₀ T₁ + R * T₁ * Real.log (Q T₁) + ε T₁ = 0) (hEq₂ : dG₀ T₂ + R * T₂ *
      Real.log (Q T₂) + ε T₂ = 0) : Real.log (Q T₂ / Q T₁) = (1 / R) * (∫ T in T₁..T₂, dH₀ T /
      T ^ 2) + (1 / R) * (ε T₁ / T₁ - ε T₂ / T₂) := by
  have hlog : ∀ T ≠ 0, dG₀ T + R * T * Real.log (Q T) + ε T = 0 → Real.log (Q T) =
      -(dG₀ T + ε T) / (R * T) := fun T hT h ↦ eq_div_of_mul_eq (mul_ne_zero hR hT) (by linarith)
  rw [Real.log_div hQ₂.ne' hQ₁.ne', hlog T₂ hT₂ hEq₂, hlog T₁ hT₁ hEq₁, show -(dG₀ T₂ + ε T₂) /
      (R * T₂) - -(dG₀ T₁ + ε T₁) / (R * T₁) = (1 / R) * (-(dG₀ T₂ / T₂ - dG₀ T₁ / T₁) +
      (ε T₁ / T₁ - ε T₂ / T₂)) by field_simp; ring,
    gibbsHelmholtz_integral hT_ne hdG hH hH_cont, neg_neg, mul_add]

/-- Ideal van 't Hoff integral equation along chemical equilibrium ($\varepsilon = 0$). -/
theorem vantHoff_integral {Q dG₀ dS₀ dH₀ : ℝ → ℝ} {R T₁ T₂ : ℝ} (hR : R ≠ 0) (hT₁ : T₁ ≠ 0)
    (hT₂ : T₂ ≠ 0) (hQ₁ : 0 < Q T₁) (hQ₂ : 0 < Q T₂) (hT_ne : ∀ T ∈ Set.uIcc T₁ T₂, T ≠ 0)
    (hdG : ∀ T ∈ Set.uIcc T₁ T₂, HasDerivAt dG₀ (-dS₀ T) T) (hH : ∀ T ∈ Set.uIcc T₁ T₂,
      dH₀ T = dG₀ T + T * dS₀ T) (hH_cont : ContinuousOn dH₀ (Set.uIcc T₁ T₂)) (hEq₁ : dG₀ T₁ +
      R * T₁ * Real.log (Q T₁) = 0) (hEq₂ : dG₀ T₂ + R * T₂ * Real.log (Q T₂) = 0) :
    Real.log (Q T₂ / Q T₁) = (1 / R) * ∫ T in T₁..T₂, dH₀ T / T ^ 2 := by
  simpa using vantHoff_integral_with_error (ε := fun _ ↦ 0) hR hT₁ hT₂ hQ₁ hQ₂ hT_ne hdG hH
    hH_cont (by simpa using hEq₁) (by simpa using hEq₂)

/-- Constant-enthalpy van 't Hoff equation along chemical equilibrium. -/
theorem vantHoff_const_enthalpy {Q dG₀ dS₀ : ℝ → ℝ} {dH₀ R T₁ T₂ : ℝ} (hR : R ≠ 0) (hT₁ : T₁ ≠ 0)
    (hT₂ : T₂ ≠ 0) (hQ₁ : 0 < Q T₁) (hQ₂ : 0 < Q T₂) (hT_ne : ∀ T ∈ Set.uIcc T₁ T₂, T ≠ 0)
    (hdG : ∀ T ∈ Set.uIcc T₁ T₂, HasDerivAt dG₀ (-dS₀ T) T) (hH : ∀ T ∈ Set.uIcc T₁ T₂,
      dH₀ = dG₀ T + T * dS₀ T) (hEq₁ : dG₀ T₁ + R * T₁ * Real.log (Q T₁) = 0) (hEq₂ : dG₀ T₂ +
      R * T₂ * Real.log (Q T₂) = 0) : Real.log (Q T₂ / Q T₁) = -(dH₀ / R) * (1 / T₂ - 1 / T₁) := by
  rw [vantHoff_integral hR hT₁ hT₂ hQ₁ hQ₂ hT_ne hdG hH continuousOn_const hEq₁ hEq₂,
    integral_const_div_sq hT_ne]; ring

/-- Level value on `D_c` intersecting $P = P^\circ$ at $(T_1, P^\circ)$. -/
theorem levelSetD_stdGibbsChange_eq {dGdξ Q ε : ℝ → ℝ → ℝ} {dG₀ : ℝ → ℝ} {c R T₁ P₀ : ℝ}
    (hD₁ : (T₁, P₀) ∈ levelSetD dGdξ c) (hQ₀ : Q T₁ P₀ = 1) (hGibbs₁ : dGdξ T₁ P₀ =
      dG₀ T₁ + R * T₁ * Real.log (Q T₁ P₀) + ε T₁ P₀) : c = dG₀ T₁ + ε T₁ P₀ := by
  rw [mem_levelSetD] at hD₁; rw [← hD₁, hGibbs₁, hQ₀, Real.log_one, mul_zero, add_zero]

/-- Activity quotient on `D_c` intersecting $P = P^\circ$ at $(T_1, P^\circ)$. -/
theorem levelSetD_activityQuotient_eq {dGdξ Q ε : ℝ → ℝ → ℝ} {dG₀ : ℝ → ℝ} {c R T₁ P₀ T₂ P : ℝ}
    (hR : R ≠ 0) (hT₂ : T₂ ≠ 0) (hQ₂ : 0 < Q T₂ P) (hD₁ : (T₁, P₀) ∈ levelSetD dGdξ c)
    (hD₂ : (T₂, P) ∈ levelSetD dGdξ c) (hQ₀ : Q T₁ P₀ = 1) (hGibbs₁ : dGdξ T₁ P₀ = dG₀ T₁ +
      R * T₁ * Real.log (Q T₁ P₀) + ε T₁ P₀) (hGibbs₂ : dGdξ T₂ P = dG₀ T₂ + R * T₂ *
      Real.log (Q T₂ P) + ε T₂ P) :
    Q T₂ P = Real.exp ((dG₀ T₁ + ε T₁ P₀ - dG₀ T₂ - ε T₂ P) / (R * T₂)) := by
  have hc := levelSetD_stdGibbsChange_eq hD₁ hQ₀ hGibbs₁; rw [mem_levelSetD] at hD₂
  rw [← Real.exp_log hQ₂]; congr 1; exact eq_div_of_mul_eq (mul_ne_zero hR hT₂) (by linarith)

/-- Level-set `D_c` van 't Hoff integral equation with general error term $\varepsilon$. -/
theorem levelSetD_vantHoff_integral_with_error {dGdξ Q ε : ℝ → ℝ → ℝ} {dG₀ dS₀ dH₀ : ℝ → ℝ}
    {c R T₁ P₀ T₂ P : ℝ} (hR : R ≠ 0) (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) (hQ₂ : 0 < Q T₂ P)
    (hT_ne : ∀ T ∈ Set.uIcc T₁ T₂, T ≠ 0) (hdG : ∀ T ∈ Set.uIcc T₁ T₂, HasDerivAt dG₀ (-dS₀ T) T)
    (hH : ∀ T ∈ Set.uIcc T₁ T₂, dH₀ T = dG₀ T + T * dS₀ T) (hH_cont : ContinuousOn dH₀
      (Set.uIcc T₁ T₂)) (hD₁ : (T₁, P₀) ∈ levelSetD dGdξ c) (hD₂ : (T₂, P) ∈ levelSetD dGdξ c)
    (hQ₀ : Q T₁ P₀ = 1) (hGibbs₁ : dGdξ T₁ P₀ = dG₀ T₁ + R * T₁ * Real.log (Q T₁ P₀) + ε T₁ P₀)
    (hGibbs₂ : dGdξ T₂ P = dG₀ T₂ + R * T₂ * Real.log (Q T₂ P) + ε T₂ P) :
    Real.log (Q T₂ P) = (1 / R) * (∫ T in T₁..T₂, (dH₀ T - c) / T ^ 2) -
      (ε T₂ P / (R * T₂) - ε T₁ P₀ / (R * T₁)) := by
  rw [levelSetD_activityQuotient_eq hR hT₂ hQ₂ hD₁ hD₂ hQ₀ hGibbs₁ hGibbs₂, Real.log_exp,
    integral_sub_const_div_sq hT_ne hH_cont, show (∫ T in T₁..T₂, dH₀ T / T ^ 2) = -(dG₀ T₂ / T₂ -
      dG₀ T₁ / T₁) by linarith [gibbsHelmholtz_integral hT_ne hdG hH hH_cont],
    levelSetD_stdGibbsChange_eq hD₁ hQ₀ hGibbs₁]; field_simp; ring

/-- Ideal level-set `D_c` van 't Hoff integral equation ($\varepsilon = 0$). -/
theorem levelSetD_vantHoff_integral {dGdξ Q : ℝ → ℝ → ℝ} {dG₀ dS₀ dH₀ : ℝ → ℝ}
    {c R T₁ P₀ T₂ P : ℝ} (hR : R ≠ 0) (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) (hQ₂ : 0 < Q T₂ P)
    (hT_ne : ∀ T ∈ Set.uIcc T₁ T₂, T ≠ 0) (hdG : ∀ T ∈ Set.uIcc T₁ T₂, HasDerivAt dG₀ (-dS₀ T) T)
    (hH : ∀ T ∈ Set.uIcc T₁ T₂, dH₀ T = dG₀ T + T * dS₀ T) (hH_cont : ContinuousOn dH₀
      (Set.uIcc T₁ T₂)) (hD₁ : (T₁, P₀) ∈ levelSetD dGdξ c) (hD₂ : (T₂, P) ∈ levelSetD dGdξ c)
    (hQ₀ : Q T₁ P₀ = 1) (hGibbs₁ : dGdξ T₁ P₀ = dG₀ T₁ + R * T₁ * Real.log (Q T₁ P₀)) (hGibbs₂ :
      dGdξ T₂ P = dG₀ T₂ + R * T₂ * Real.log (Q T₂ P)) : Real.log (Q T₂ P) = (1 / R) * ∫ T in
      T₁..T₂, (dH₀ T - c) / T ^ 2 := by
  simpa using levelSetD_vantHoff_integral_with_error (ε := fun _ _ ↦ 0) hR hT₁ hT₂ hQ₂ hT_ne hdG
    hH hH_cont hD₁ hD₂ hQ₀ (by simpa using hGibbs₁) (by simpa using hGibbs₂)

/-- Ideal level-set `D_c` Gibbs–Helmholtz integral equation. -/
theorem levelSetD_gibbsHelmholtz_integral {dGdξ Q : ℝ → ℝ → ℝ} {dG₀ dS₀ dH₀ : ℝ → ℝ}
    {c R T₁ P₀ T₂ : ℝ} (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) (hT_ne : ∀ T ∈ Set.uIcc T₁ T₂, T ≠ 0)
    (hdG : ∀ T ∈ Set.uIcc T₁ T₂, HasDerivAt dG₀ (-dS₀ T) T) (hH : ∀ T ∈ Set.uIcc T₁ T₂,
      dH₀ T = dG₀ T + T * dS₀ T) (hH_cont : ContinuousOn dH₀ (Set.uIcc T₁ T₂)) (hD₁ : (T₁, P₀) ∈
      levelSetD dGdξ c) (hQ₀ : Q T₁ P₀ = 1) (hGibbs₁ : dGdξ T₁ P₀ = dG₀ T₁ + R * T₁ *
      Real.log (Q T₁ P₀)) : (dG₀ T₂ - dG₀ T₁) / T₂ = -∫ T in T₁..T₂, (dH₀ T - c) / T ^ 2 := by
  have hc : c = dG₀ T₁ := by
    simpa using levelSetD_stdGibbsChange_eq (ε := fun _ _ ↦ 0) hD₁ hQ₀ (by simpa using hGibbs₁)
  rw [integral_sub_const_div_sq hT_ne hH_cont, neg_sub, show (∫ T in T₁..T₂, dH₀ T / T ^ 2) =
    -(dG₀ T₂ / T₂ - dG₀ T₁ / T₁) by linarith [gibbsHelmholtz_integral hT_ne hdG hH hH_cont], hc]
  field_simp; ring

/-- Constant-enthalpy level-set `D_c` van 't Hoff, Gibbs–Helmholtz, and linear $\Delta G^\circ$. -/
theorem levelSetD_const_enthalpy_eqs {dGdξ Q : ℝ → ℝ → ℝ} {dG₀ dS₀ : ℝ → ℝ}
    {dH₀ c R T₁ P₀ T₂ P : ℝ} (hR : R ≠ 0) (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) (hQ₂ : 0 < Q T₂ P)
    (hT_ne : ∀ T ∈ Set.uIcc T₁ T₂, T ≠ 0) (hdG : ∀ T ∈ Set.uIcc T₁ T₂, HasDerivAt dG₀ (-dS₀ T) T)
    (hH : ∀ T ∈ Set.uIcc T₁ T₂, dH₀ = dG₀ T + T * dS₀ T) (hD₁ : (T₁, P₀) ∈ levelSetD dGdξ c)
    (hD₂ : (T₂, P) ∈ levelSetD dGdξ c) (hQ₀ : Q T₁ P₀ = 1) (hGibbs₁ : dGdξ T₁ P₀ = dG₀ T₁ +
      R * T₁ * Real.log (Q T₁ P₀)) (hGibbs₂ : dGdξ T₂ P = dG₀ T₂ + R * T₂ * Real.log (Q T₂ P)) :
    Real.log (Q T₂ P) = -((dH₀ - c) / R) * (1 / T₂ - 1 / T₁) ∧ (dG₀ T₂ - dG₀ T₁) / T₂ =
      (dH₀ - c) * (1 / T₂ - 1 / T₁) ∧ dG₀ T₁ = (T₁ / T₂) * dG₀ T₂ - dH₀ * (T₁ / T₂ - 1) :=
  ⟨by rw [levelSetD_vantHoff_integral hR hT₁ hT₂ hQ₂ hT_ne hdG hH continuousOn_const hD₁ hD₂ hQ₀
      hGibbs₁ hGibbs₂, integral_const_div_sq hT_ne]; ring,
   by rw [levelSetD_gibbsHelmholtz_integral hT₁ hT₂ hT_ne hdG hH continuousOn_const hD₁ hQ₀ hGibbs₁,
      integral_const_div_sq hT_ne]; ring,
   by linarith [stdGibbsChange_linear_const_enthalpy hT₁ hT₂ hT_ne hdG hH]⟩

-- ## Equilibrium Lines and Structural Log-Linear Form
private lemma eq_const_on_Ioi {f : ℝ → ℝ} (hf : ∀ t > 0, HasDerivAt f 0 t) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) : f a = f b := isOpen_Ioi.is_const_of_deriv_eq_zero
  (convex_Ioi (0 : ℝ)).isPreconnected (fun t ht ↦ (hf t ht).differentiableAt.differentiableWithinAt)
  (fun t ht ↦ (hf t ht).deriv) ha hb

private lemma mem_uIcc_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Set.uIcc a b) :
    0 < t := by rcases Set.mem_uIcc.mp ht with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-- On `Icc a b` avoiding `0`, $\Delta G^\circ$ is affine when $\Delta H^\circ$ is constant. -/
theorem stdGibbsChange_linear_on_Icc {dG₀ dS₀ : ℝ → ℝ} {dH₀ T₁ a b : ℝ} (h0 : (0 : ℝ) ∉ Set.Icc a b)
    (hT₁_mem : T₁ ∈ Set.Icc a b) (hdG : ∀ T ∈ Set.Icc a b, HasDerivAt dG₀ (-dS₀ T) T)
    (hH : ∀ T ∈ Set.Icc a b, dH₀ = dG₀ T + T * dS₀ T) :
    ∀ T₂ ∈ Set.Icc a b, dG₀ T₂ = T₂ * ((dG₀ T₁ - dH₀) / T₁) + dH₀ := fun T₂ hT₂ ↦ by
  have hsub := (convex_Icc a b).ordConnected.uIcc_subset hT₂ hT₁_mem
  rw [stdGibbsChange_linear_const_enthalpy (fun h ↦ h0 (h ▸ hT₂)) (fun h ↦ h0 (h ▸ hT₁_mem))
    (fun T hT h0T ↦ h0 (h0T ▸ hsub hT)) (fun T hT ↦ hdG T (hsub hT))
    (fun T hT ↦ hH T (hsub hT))]; field_simp; ring

/-- Structural log-linear decomposition on $\mathbb{R}_{>0}^2$ from planar partial derivatives. -/
theorem exists_log_linear_of_partial_eq {F : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {β γ : ℝ}
    (hF : ContDiffOn ℝ 1 F (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)))
    (hFst : ∀ T > 0, ∀ P > 0, partialFst F (T, P) = β + (γ - g T) / T)
    (hSnd : ∀ T > 0, ∀ P > 0, P * partialSnd F (T, P) = g T) : ∃ lam eps sig : ℝ, ∀ T > 0,
      ∀ P > 0, F (T, P) = lam + eps * Real.log P + β * T + sig * Real.log T := by
  have hOpen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
  have h1 : ∀ T > 0, ∀ P > 0, F (T, P) = F (T, 1) + g T * Real.log P := fun T hT P hP ↦ by
    have hd : ∀ p > (0 : ℝ), HasDerivAt (fun r ↦ F (T, r) - g T * Real.log r) 0 p := fun p hp ↦ by
      refine ((hF.differentiableAt_snd hOpen le_rfl (p := (T, p)) ⟨hT, hp⟩).hasDerivAt.fun_sub
        ((Real.hasDerivAt_log hp.ne').const_mul (g T))).congr_deriv ?_
      rw [← partialSnd_def, ← hSnd T hT p hp]; field_simp [hp.ne']; ring
    have heq := eq_const_on_Ioi hd hP one_pos; simp at heq; linarith
  have hg_const : ∀ T > 0, g T = g 1 := fun T hT ↦ by
    have hd : ∀ t > (0 : ℝ), HasDerivAt (fun s ↦ F (s, Real.exp 1) - F (s, 1)) 0 t :=
        fun t ht ↦ ((hF.differentiableAt_fst hOpen le_rfl (p := (t, Real.exp 1))
          ⟨ht, Real.exp_pos 1⟩).hasDerivAt.fun_sub (hF.differentiableAt_fst hOpen le_rfl
          (p := (t, 1)) ⟨ht, one_pos⟩).hasDerivAt).congr_deriv (by
      rw [← partialFst_def, ← partialFst_def, hFst t ht _ (Real.exp_pos 1), hFst t ht _ one_pos,
        sub_self])
    have heq := eq_const_on_Ioi hd hT one_pos; have hTe := h1 T hT _ (Real.exp_pos 1)
    have h1e := h1 1 one_pos _ (Real.exp_pos 1); rw [Real.log_exp, mul_one] at hTe h1e; linarith
  set eps := g 1; set sig := γ - eps; set lam := F (1, 1) - β
  have hh : ∀ T > 0, F (T, 1) - (β * T + sig * Real.log T) = lam := fun T hT ↦ by
    have hd : ∀ t > (0 : ℝ), HasDerivAt (fun s ↦ F (s, 1) - (β * s + sig * Real.log s)) 0 t :=
        fun t ht ↦ by
      have hl : HasDerivAt (fun s ↦ β * s + sig * Real.log s) (β + sig * t⁻¹) t :=
        (((hasDerivAt_id' t).const_mul β).fun_add
          ((Real.hasDerivAt_log ht.ne').const_mul sig)).congr_deriv (by ring)
      refine ((hF.differentiableAt_fst hOpen le_rfl (p := (t, 1))
        ⟨ht, one_pos⟩).hasDerivAt.fun_sub hl).congr_deriv ?_
      rw [← partialFst_def, hFst t ht 1 one_pos, hg_const t ht]; simp [sig, div_eq_mul_inv]
    simpa [lam] using eq_const_on_Ioi hd hT one_pos
  exact ⟨lam, eps, sig, fun T hT P hP ↦ by
    rw [h1 T hT P hP, hg_const T hT]; dsimp [eps]; linarith [hh T hT]⟩

/-- Temperature partial derivative of `dGdξ` from the ideal-gas / latent-heat entropy formula. -/
theorem partialFst_extentDeriv_of_entropy {ι : Type*} [Fintype ι] {dGdξ : ℝ × ℝ → ℝ}
    {μ : ι → ℝ × ℝ → ℝ} {Sbar k : ι → ℝ → ℝ} {ν m ρ : ι → ℝ} {N_A k_B T P : ℝ}
    (hdGdξ : ∀ T' P', dGdξ (T', P') = ∑ i : ι, ν i * μ i (T', P'))
    (hμT : ∀ i, HasDerivAt (fun t ↦ μ i (t, P)) (-Sbar i T) T)
    (hS : ∀ i, Sbar i T = (3 / 2 : ℝ) * (N_A * k_B) - N_A * m i * ρ i / T + k i T / T) :
    partialFst dGdξ (T, P) = -(3 / 2 : ℝ) * (N_A * k_B) * (∑ i : ι, ν i) +
      (N_A * (∑ i : ι, ν i * (m i * ρ i)) - ∑ i : ι, ν i * k i T) / T := by
  have hd : HasDerivAt (fun t ↦ dGdξ (t, P)) (∑ i : ι, ν i * (-Sbar i T)) T := by
    simp_rw [hdGdξ]; exact HasDerivAt.fun_sum fun i _ ↦ (hμT i).const_mul (ν i)
  rw [partialFst_def, hd.deriv]; simp_rw [hS, show ∀ i : ι, ν i * -((3 / 2 : ℝ) * (N_A * k_B) -
    N_A * m i * ρ i / T + k i T / T) = (-(3 / 2 : ℝ) * (N_A * k_B)) * ν i + (N_A *
      (ν i * (m i * ρ i)) - ν i * k i T) / T from fun i ↦ by ring, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Pressure partial derivative of `dGdξ` from partial molar volumes $P \sum \nu_i \bar{V}_i$. -/
theorem partialSnd_extentDeriv_of_volume {ι : Type*} [Fintype ι]
    {dGdξ : ℝ × ℝ → ℝ} {μ Vbar : ι → ℝ × ℝ → ℝ} {g : ℝ → ℝ} {ν : ι → ℝ} {T P : ℝ}
    (hdGdξ : ∀ T' P', dGdξ (T', P') = ∑ i : ι, ν i * μ i (T', P'))
    (hμP : ∀ i, HasDerivAt (fun p' ↦ μ i (T, p')) (Vbar i (T, P)) P)
    (hV : P * ∑ i : ι, ν i * Vbar i (T, P) = g T) : P * partialSnd dGdξ (T, P) = g T := by
  have hd : HasDerivAt (fun p' ↦ dGdξ (T, p')) (∑ i : ι, ν i * Vbar i (T, P)) P := by
    simp_rw [hdGdξ]; exact HasDerivAt.fun_sum fun i _ ↦ (hμP i).const_mul (ν i)
  rw [partialSnd_def, hd.deriv, hV]

/-- Reduction when $\varepsilon \neq 0$: $\sigma = 0$, $\lambda + \varepsilon \ln P^\circ =
\Delta H^\circ$, $\beta = (\Delta G^\circ(T_1) - \Delta H^\circ)/T_1$, and formula for $Q$. -/
theorem eqlines_eps_ne_zero {dGdξ Q : ℝ → ℝ → ℝ} {dG₀ dS₀ : ℝ → ℝ}
    {lam eps β sig dH₀ R P₀ T₁ : ℝ} (hR : R ≠ 0) (hP₀ : 0 < P₀) (hT₁ : 0 < T₁)
    (hForm : ∀ T > 0, ∀ P > 0, dGdξ T P = lam + eps * Real.log P + β * T + sig * Real.log T)
    (hQ₀ : ∀ T > 0, Q T P₀ = 1) (hQ_pos : ∀ T > 0, ∀ P > 0, 0 < Q T P)
    (hGibbs : ∀ T > 0, ∀ P > 0, dGdξ T P = dG₀ T + R * T * Real.log (Q T P))
    (hdG : ∀ T > 0, HasDerivAt dG₀ (-dS₀ T) T) (hH : ∀ T > 0, dH₀ = dG₀ T + T * dS₀ T) :
    sig = 0 ∧ lam + eps * Real.log P₀ = dH₀ ∧ β = (dG₀ T₁ - dH₀) / T₁ ∧
    (∀ T₂ > 0, ∀ P' > 0, Q T₂ P' = Real.exp (eps * Real.log (P' / P₀) / (R * T₂))) := by
  have hdG₀ : ∀ T > 0, dG₀ T = T * ((dG₀ T₁ - dH₀) / T₁) + dH₀ := fun T hT ↦ by
    rw [stdGibbsChange_linear_const_enthalpy hT.ne' hT₁.ne'
      (fun t ht ↦ (mem_uIcc_pos hT hT₁ ht).ne') (fun t ht ↦ hdG t (mem_uIcc_pos hT hT₁ ht))
      (fun t ht ↦ hH t (mem_uIcc_pos hT hT₁ ht))]; field_simp; ring
  have heq : ∀ T > 0, ((dG₀ T₁ - dH₀) / T₁ - β) * T + (dH₀ - (lam + eps * Real.log P₀)) =
      sig * Real.log T := fun T hT ↦ by
    linarith [hGibbs T hT P₀ hP₀, hForm T hT P₀ hP₀, hdG₀ T hT,
      show R * T * Real.log (Q T P₀) = 0 by rw [hQ₀ T hT, Real.log_one, mul_zero]]
  have heq1 := heq 1 one_pos; rw [Real.log_one, mul_zero] at heq1
  have heq2 := heq 2 two_pos; have heq4 := heq 4 (by norm_num)
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at heq4; norm_num at heq4
  have hsig : sig = 0 := (mul_eq_zero.mp (by linarith)).resolve_right (Real.log_pos one_lt_two).ne'
  refine ⟨hsig, by linarith, by linarith, fun T₂ hT₂ P' hP' ↦ ?_⟩
  have hG2 := hGibbs T₂ hT₂ P' hP'
  rw [hForm T₂ hT₂ P' hP', hsig, zero_mul, add_zero, hdG₀ T₂ hT₂,
    ← (by linarith : β = (dG₀ T₁ - dH₀) / T₁)] at hG2
  rw [← Real.exp_log (hQ_pos T₂ hT₂ P' hP')]; congr 1
  exact eq_div_of_mul_eq (mul_ne_zero hR hT₂.ne') (by rw [Real.log_div hP'.ne' hP₀.ne']; linarith)

/-- Dynamic and quasi-chemical equilibrium equations when $\varepsilon \neq 0, \sigma = 0$. -/
theorem eqlines_eps_ne_zero_paths {dGdξ Q : ℝ → ℝ → ℝ} {lam eps β R P₀ T₂ P' c : ℝ}
    (hP₀ : 0 < P₀) (hP' : 0 < P') (hQ : Q T₂ P' = Real.exp (eps * Real.log (P' / P₀) / (R * T₂)))
    (hdGdξ : dGdξ T₂ P' = lam + eps * Real.log P' + β * T₂) :
    (Q T₂ P' = c ↔ (P' / P₀) ^ (eps / (R * T₂)) = c) ∧
    (dGdξ T₂ P' = c ↔ lam + eps * Real.log P' + β * T₂ = c) := ⟨by
  rw [hQ, Real.rpow_def_of_pos (div_pos hP' hP₀),
    show eps * Real.log (P' / P₀) / (R * T₂) = Real.log (P' / P₀) * (eps / (R * T₂)) by ring],
  by rw [hdGdξ]⟩

/-- When $\varepsilon = 0$, $Q(T_1, P) = 1$ for all $P > 0$ and $T = T_1$ supports a constant-`n`
straight-line feasible dynamic and quasi-chemical equilibrium path. -/
theorem eqlines_eps_eq_zero {ι : Type*} [Fintype ι] {dGdξ Q : ℝ → ℝ → ℝ} {dG₀ : ℝ → ℝ}
    {ν n₀ : ι → ℝ} {R P₀ P₁ T₁ : ℝ} (hR : R ≠ 0) (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hT₁ : 0 < T₁)
    (hP_indep : ∀ P > 0, dGdξ T₁ P = dGdξ T₁ P₀) (hQ₀ : Q T₁ P₀ = 1) (hQ_pos : ∀ P > 0, 0 < Q T₁ P)
    (hGibbs : ∀ P > 0, dGdξ T₁ P = dG₀ T₁ + R * T₁ * Real.log (Q T₁ P)) (hn₀ : ∀ i, 0 < n₀ i)
    (hQ_n₀ : activityQuotient (moleFraction n₀) ν = 1) : (∀ P > 0, Q T₁ P = 1) ∧
    ∃ γ : ℝ → ℝ × ℝ × (ι → ℝ), IsStraightLineFeasiblePath ν Q P₀ T₁ P₁ γ ∧
      IsDynamicEquilibriumPath ν Q γ ∧ IsQuasiChemicalEquilibriumPath dGdξ ν Q γ := by
  have hQ1 : ∀ P > 0, Q T₁ P = 1 := fun P hP ↦ by
    have h1 := hP_indep P hP
    rw [hGibbs P hP, hGibbs P₀ hP₀, hQ₀, Real.log_one, mul_zero, add_zero] at h1
    rcases Real.log_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_left
      (mul_ne_zero hR hT₁.ne')) with h | h | h <;> first | exact h | linarith [hQ_pos P hP]
  set γ : ℝ → ℝ × ℝ × (ι → ℝ) := fun t ↦ (T₁, (1 - t) * P₀ + t * P₁, n₀)
  have hP_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (1 - t) * P₀ + t * P₁ := fun t ht ↦ ht.1.eq_or_lt.elim
    (fun h ↦ by simpa [← h] using hP₀) fun ht0 ↦
      add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hP₀.le) (mul_pos ht0 hP₁)
  have hrate0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, derivWithin (fun s ↦ (γ s).2.2 i) (Set.Icc 0 1) t =
      0 := fun t ht i ↦ (hasDerivWithinAt_const t (Set.Icc 0 1) (n₀ i)).derivWithin
    (uniqueDiffOn_Icc zero_lt_one t ht)
  have hfeas : IsFeasiblePath ν Q γ := ⟨fun t _ ↦ (differentiableWithinAt_const T₁).prodMk
    ((((differentiableWithinAt_const 1).sub differentiableWithinAt_id).mul_const P₀ |>.add
      (differentiableWithinAt_id.mul_const P₁)).prodMk (differentiableWithinAt_const n₀)),
    fun t ht ↦ ⟨hT₁, hP_pos t ht, hn₀⟩, fun t ht ↦ ⟨0, fun i ↦ by rw [hrate0 t ht i, mul_zero]⟩,
    fun t ht ↦ by rw [hQ1 _ (hP_pos t ht), hQ_n₀]⟩
  exact ⟨hQ1, γ, ⟨hfeas, by simp [γ], by simp [γ], by simp [γ], by simp [γ], fun _ _ ↦ rfl⟩,
    ⟨hfeas, hrate0⟩, ⟨hfeas, dGdξ T₁ P₀, fun t ht ↦ hP_indep _ (hP_pos t ht)⟩⟩

-- ## Temperature Roots and Combined Electrochemical Relations
private lemma continuousOn_logLinear (l b s : ℝ) {a c : ℝ} (ha : 0 < a) :
    ContinuousOn (fun T ↦ l + b * T + s * Real.log T) (Set.Icc a c) :=
  (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).add
    (continuousOn_const.mul (Real.continuousOn_log.mono fun _ hT ↦ (lt_of_lt_of_le ha hT.1).ne'))

private lemma logLinear_upper_root {l b s : ℝ} (hb : 0 < b) (hs : s < 0)
    (hmin : l - s + s * Real.log (-s / b) ≤ 0) : ∃ T₀ ≥ -s / b,
    l + b * T₀ + s * Real.log T₀ = 0 ∧ (l - s + s * Real.log (-s / b) < 0 → -s / b < T₀) := by
  let t1 := -s / b; have ht1 : 0 < t1 := div_pos (neg_pos.mpr hs) hb
  let u := max (t1 + 1) ((|l| + 2 * (-s) + 1) / b); have hu_ge : t1 + 1 ≤ u := le_max_left _ _
  have hbt1 : b * t1 = -s := by dsimp only [t1]; field_simp [hb.ne']
  have hbu : |l| + 2 * (-s) + 1 ≤ b * u := (by field_simp [hb.ne'] : |l| + 2 * (-s) + 1 =
    b * ((|l| + 2 * (-s) + 1) / b)).trans_le (mul_le_mul_of_nonneg_left (le_max_right _ _) hb.le)
  have hslog : 2 * s * Real.log u ≥ 2 * s * (u - 1) :=
    mul_le_mul_of_nonpos_left (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
  have hquad : |l| + 1 ≤ u * (b * u + 2 * s) := (le_mul_of_one_le_left (by positivity)
    (by linarith)).trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have hfu : 0 < l + b * u ^ 2 + s * Real.log (u ^ 2) := by
    rw [Real.log_pow, Nat.cast_ofNat, show s * (2 * Real.log u) = 2 * s * Real.log u by ring]
    nlinarith [neg_abs_le l]
  obtain ⟨T₀, hTm, hTeq⟩ := intermediate_value_Icc (by nlinarith : t1 ≤ u ^ 2)
    (continuousOn_logLinear l b s ht1) ⟨by linarith, hfu.le⟩
  exact ⟨T₀, hTm.1, hTeq, fun hlt ↦ lt_of_le_of_ne hTm.1 fun h ↦ by rw [← h] at hTeq; linarith⟩

/-- Existence of a positive root $T_0 > 0$ to $\lambda + \beta T + \sigma \ln T = 0$ in cases
`(i)`–`(iv)`. -/
theorem exists_temp_eq_zero_of_log_linear {lam β sig : ℝ}
    (hcase : (0 < β ∧ 0 < sig) ∨ (β < 0 ∧ sig < 0) ∨
      (0 < β ∧ sig < 0 ∧ lam - sig + sig * Real.log (-sig / β) ≤ 0) ∨
      (β < 0 ∧ 0 < sig ∧ 0 ≤ lam - sig + sig * Real.log (-sig / β))) :
    ∃ T₀ > 0, lam + β * T₀ + sig * Real.log T₀ = 0 := by
  have hpos1 : ∀ l b s : ℝ, 0 < b → 0 < s → ∃ T₀ > 0, l + b * T₀ + s * Real.log T₀ = 0 :=
      fun l b s hb hs ↦ by
    let T_low := Real.exp (-(|l| + b + 1) / s); let T_high := max 1 ((|l| + 1) / b)
    have hTl_le : T_low ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hs.le)
    have hTh_ge : 1 ≤ T_high := le_max_left 1 _
    have hl2 : s * Real.log T_low = -(|l| + b + 1) := by rw [Real.log_exp]; field_simp [hs.ne']
    have hh1 : |l| + 1 ≤ b * T_high := (by field_simp [hb.ne'] : |l| + 1 = b * ((|l| + 1) / b))
      |>.trans_le (mul_le_mul_of_nonneg_left (le_max_right 1 _) hb.le)
    have hfa : l + b * T_low + s * Real.log T_low ≤ 0 := by
      linarith [mul_le_mul_of_nonneg_left hTl_le hb.le, le_abs_self l]
    have hfc : 0 ≤ l + b * T_high + s * Real.log T_high := by
      linarith [mul_nonneg hs.le (Real.log_nonneg hTh_ge), neg_abs_le l]
    obtain ⟨T₀, hTm, hTeq⟩ := intermediate_value_Icc (hTl_le.trans hTh_ge)
      (continuousOn_logLinear l b s (Real.exp_pos _)) ⟨hfa, hfc⟩
    exact ⟨T₀, lt_of_lt_of_le (Real.exp_pos _) hTm.1, hTeq⟩
  rcases hcase with ⟨hb, hs⟩ | ⟨hb, hs⟩ | ⟨hb, hs, hmin⟩ | ⟨hb, hs, hmax⟩
  · exact hpos1 lam β sig hb hs
  · obtain ⟨T₀, hT₀, h⟩ := hpos1 (-lam) (-β) (-sig) (neg_pos.mpr hb) (neg_pos.mpr hs)
    exact ⟨T₀, hT₀, by linarith⟩
  · obtain ⟨T₀, hTm, hTeq, _⟩ := logLinear_upper_root hb hs hmin
    exact ⟨T₀, lt_of_lt_of_le (div_pos (neg_pos.mpr hs) hb) hTm, hTeq⟩
  · obtain ⟨T₀, hTm, hTeq, _⟩ := logLinear_upper_root (l := -lam) (neg_pos.mpr hb)
      (neg_lt_zero.mpr hs) (by rw [show -(-sig) / -β = -sig / β by ring]; linarith)
    exact ⟨T₀, lt_of_lt_of_le (div_pos hs (neg_pos.mpr hb))
      (by rw [show -(-sig) / -β = sig / -β by ring] at hTm; exact hTm), by linarith⟩

/-- Uniqueness of the positive root when $\beta$ and $\sigma$ have the same strict sign. -/
theorem unique_temp_eq_zero_of_same_sign {lam β sig T₁ T₂ : ℝ} (hsign : (0 < β ∧ 0 < sig) ∨
    (β < 0 ∧ sig < 0)) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (h1 : lam + β * T₁ + sig * Real.log T₁ = 0)
    (h2 : lam + β * T₂ + sig * Real.log T₂ = 0) : T₁ = T₂ := by
  by_contra hne; wlog hlt : T₁ < T₂ generalizing T₁ T₂
  · exact this hT₂ hT₁ h2 h1 (Ne.symm hne) ((ne_iff_lt_or_gt.mp hne).resolve_left hlt)
  rcases hsign with ⟨hb, hs⟩ | ⟨hb, hs⟩
  · linarith [mul_lt_mul_of_pos_left hlt hb, mul_lt_mul_of_pos_left (Real.log_lt_log hT₁ hlt) hs]
  · linarith [mul_lt_mul_of_neg_left hlt hb, mul_lt_mul_of_neg_left (Real.log_lt_log hT₁ hlt) hs]

/-- A root $T_0 > 0$ of $\lambda + \beta T + \sigma \ln T = 0$ defines a vertical chemical
equilibrium line $\{T_0\} \times (0, \infty) \subseteq D$ (`Lemma \label{electrical}`). -/
theorem chemEqLocus_vertical_of_temp_eq_zero {dGdξ : ℝ → ℝ → ℝ} {lam β sig T₀ : ℝ}
    (hForm : ∀ T > 0, ∀ P > 0, dGdξ T P = lam + β * T + sig * Real.log T) (hT₀ : 0 < T₀)
    (hroot : lam + β * T₀ + sig * Real.log T₀ = 0) : {T₀} ×ˢ Set.Ioi (0 : ℝ) ⊆ chemEqLocus dGdξ :=
  fun p hp ↦ by rw [mem_chemEqLocus, isChemicalEquilibrium_def, hp.1, hForm T₀ hT₀ p.2 hp.2, hroot]

private lemma logLinear_eq_at_min {l b s x : ℝ} (hb : 0 < b) (hs : s < 0) (hx : 0 < x)
    (h0 : l - s + s * Real.log (-s / b) = 0) (hx0 : l + b * x + s * Real.log x = 0) :
    x = -s / b := by
  by_contra hne; have ht1 : 0 < -s / b := div_pos (neg_pos.mpr hs) hb
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hx ht1) fun hq ↦
    hne ((div_eq_one_iff_eq ht1.ne').mp hq)
  rw [Real.log_div hx.ne' ht1.ne'] at hlog; have hmul := mul_lt_mul_of_neg_left hlog hs
  have h1 : s * (x / (-s / b) - 1) = -b * x - s := by
    rw [mul_sub_one, div_div_eq_mul_div, div_neg, show s * -(x * b / s) = -(x * b * (s / s)) by
      ring, div_self hs.ne]; ring
  linarith

private lemma logLinear_two_roots {l b s : ℝ} (hb : 0 < b) (hs : s < 0)
    (hlt : l - s + s * Real.log (-s / b) < 0) : ∃ T_lo T_hi : ℝ, 0 < T_lo ∧ T_lo < -s / b ∧
    -s / b < T_hi ∧ l + b * T_lo + s * Real.log T_lo = 0 ∧
    l + b * T_hi + s * Real.log T_hi = 0 := by
  let t1 := -s / b; have ht1 : 0 < t1 := div_pos (neg_pos.mpr hs) hb
  have hbt1 : b * t1 = -s := by dsimp [t1]; field_simp [hb.ne']
  have hm : l + b * t1 + s * Real.log t1 < 0 := by dsimp only [t1]; linarith
  let a := min (t1 / 2) (Real.exp (-(|l| + 1) / (-s)))
  have ha_pos : 0 < a := lt_min (by linarith) (Real.exp_pos _)
  have hs_log_a : |l| + 1 ≤ s * Real.log a := by
    have h := mul_le_mul_of_nonpos_left ((Real.log_le_log ha_pos
      (min_le_right _ _)).trans_eq (Real.log_exp _)) hs.le
    rw [neg_div_neg_eq, mul_div_cancel₀ _ hs.ne] at h; exact h
  obtain ⟨T_lo, hTm, hTlo_eq⟩ := intermediate_value_Icc' (lt_of_le_of_lt (min_le_left _ _)
    (by linarith)).le (continuousOn_logLinear l b s ha_pos)
    ⟨hm.le, by linarith [mul_pos hb ha_pos, neg_abs_le l]⟩
  obtain ⟨T_hi, _, hThi_eq, hThi_gt⟩ := logLinear_upper_root hb hs hlt.le
  exact ⟨T_lo, T_hi, lt_of_lt_of_le ha_pos hTm.1, lt_of_le_of_ne hTm.2
    (fun h ↦ by rw [h] at hTlo_eq; linarith), hThi_gt hlt, hTlo_eq, hThi_eq⟩

/-- In cases `(iii)` and `(iv)` of `Lemma \label{electrical}` (`main.tex:806–814`), equality at
$T_1 = -\sigma/\beta$ gives a unique positive root, while strict inequality gives two distinct
positive roots $0 < T_{\mathrm{lo}} < -\sigma/\beta < T_{\mathrm{hi}}$. -/
theorem unique_or_two_roots_of_log_linear {lam β sig : ℝ}
    (hsign : (0 < β ∧ sig < 0) ∨ (β < 0 ∧ 0 < sig)) :
    let T₁ := -sig / β
    (lam - sig + sig * Real.log T₁ = 0 → (lam + β * T₁ + sig * Real.log T₁ = 0 ∧
      ∀ T > 0, lam + β * T + sig * Real.log T = 0 → T = T₁)) ∧
    (((0 < β ∧ sig < 0 ∧ lam - sig + sig * Real.log T₁ < 0) ∨
      (β < 0 ∧ 0 < sig ∧ 0 < lam - sig + sig * Real.log T₁)) →
      ∃ T_lo T_hi : ℝ, 0 < T_lo ∧ T_lo < T₁ ∧ T₁ < T_hi ∧
        lam + β * T_lo + sig * Real.log T_lo = 0 ∧ lam + β * T_hi + sig * Real.log T_hi = 0) := by
  intro T₁
  have hbT₁ : β * T₁ = -sig := by dsimp [T₁]; field_simp [hsign.elim (·.1.ne') (·.1.ne)]
  refine ⟨fun h0 ↦ ⟨by linarith, fun T hT hroot ↦ ?_⟩, fun hc ↦ ?_⟩
  · rcases hsign with ⟨hb, hs⟩ | ⟨hb, hs⟩
    · exact logLinear_eq_at_min hb hs hT h0 hroot
    · rw [show T₁ = -(-sig) / -β by ring]
      exact logLinear_eq_at_min (l := -lam) (neg_pos.mpr hb) (neg_lt_zero.mpr hs) hT
        (by rw [show -(-sig) / -β = T₁ by ring]; linarith) (by linarith)
  · rcases hc with ⟨hb, hs, hlt⟩ | ⟨hb, hs, hgt⟩
    · exact logLinear_two_roots hb hs hlt
    · obtain ⟨T_lo, T_hi, h1, h2, h3, h4, h5⟩ := logLinear_two_roots (l := -lam)
        (neg_pos.mpr hb) (neg_lt_zero.mpr hs) (by rw [show -(-sig) / -β = T₁ by ring]; linarith)
      exact ⟨T_lo, T_hi, h1, by rw [show -(-sig) / -β = T₁ by ring] at h2; exact h2,
        by rw [show -(-sig) / -β = T₁ by ring] at h3; exact h3, by linarith, by linarith⟩

/-- For $\varepsilon = 0$ and pressure-independent $dG_{\mathrm{chem}}$, equality of total extent
derivatives at $(T_1, P_1)$ and $(T_1, P_1^\circ)$ holds iff $E(T_1, P_1) = E^\circ(T_1)$. -/
theorem extentDeriv_eq_iff_potential_eq_of_eps_zero {dGdξ dG_chem E : ℝ → ℝ → ℝ}
    {E₀ : ℝ → ℝ} {F T₁ P₁ P₀ : ℝ} (hF : F ≠ 0) (hP_indep : dG_chem T₁ P₁ = dG_chem T₁ P₀)
    (hEl_P : dGdξ T₁ P₁ = dG_chem T₁ P₁ + 2 * E T₁ P₁ * F)
    (hEl_P₀ : dGdξ T₁ P₀ = dG_chem T₁ P₀ + 2 * E₀ T₁ * F) :
    dGdξ T₁ P₁ = dGdξ T₁ P₀ ↔ E T₁ P₁ = E₀ T₁ := by
  rw [hEl_P, hEl_P₀, hP_indep, add_left_cancel_iff, mul_left_inj' hF, mul_right_inj' two_ne_zero]

/-- General electrochemical potential difference formula with optional error terms. -/
theorem electrochem_potential_diff_with_error {dGdξ dG_chem Q E ε : ℝ → ℝ → ℝ}
    {dG₀ E₀ : ℝ → ℝ} {R F nₑ T₁ P₁ P₀ : ℝ} (hEl_P : dGdξ T₁ P₁ = dG_chem T₁ P₁ + nₑ * E T₁ P₁ * F)
    (hEl_P₀ : dGdξ T₁ P₀ = dG_chem T₁ P₀ + nₑ * E₀ T₁ * F)
    (hGibbs : dG_chem T₁ P₁ = dG₀ T₁ + R * T₁ * Real.log (Q T₁ P₁) + ε T₁ P₁)
    (hGibbs₀ : dG_chem T₁ P₀ = dG₀ T₁ + ε T₁ P₀) : nₑ * F * (E T₁ P₁ - E₀ T₁) =
      dGdξ T₁ P₁ - dGdξ T₁ P₀ - R * T₁ * Real.log (Q T₁ P₁) - (ε T₁ P₁ - ε T₁ P₀) := by linarith

/-- Standard-cell electrochemical potential difference formula ($n_e = 2$, $\varepsilon = 0$). -/
theorem electrochem_potential_diff_general {dGdξ dG_chem Q E : ℝ → ℝ → ℝ} {dG₀ E₀ : ℝ → ℝ}
    {R F T₁ P₁ P₀ : ℝ} (hEl_P : dGdξ T₁ P₁ = dG_chem T₁ P₁ + 2 * E T₁ P₁ * F)
    (hEl_P₀ : dGdξ T₁ P₀ = dG_chem T₁ P₀ + 2 * E₀ T₁ * F)
    (hGibbs : dG_chem T₁ P₁ = dG₀ T₁ + R * T₁ * Real.log (Q T₁ P₁))
    (hGibbs₀ : dG_chem T₁ P₀ = dG₀ T₁) : 2 * F * (E T₁ P₁ - E₀ T₁) =
      dGdξ T₁ P₁ - dGdξ T₁ P₀ - R * T₁ * Real.log (Q T₁ P₁) := by linarith
end Papers.arxiv_2209_12363
