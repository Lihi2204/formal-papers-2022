module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Nikolaev, "Borel Summability for
   Nonlinear Differential Systems on Characteristic Domains", arXiv:2201.04526 (v4),
   https://arxiv.org/abs/2201.04526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.GevreyBorel.BorelDisc
public import Papers.arxiv_2201_04526.BorelResummation
public import Papers.arxiv_2201_04526.CharacteristicFlow
public import Papers.arxiv_2201_04526.FormalComposition
public import Papers.arxiv_2201_04526.GevreyResummation
public import Papers.arxiv_2201_04526.NormalForm
public import Papers.arxiv_2201_04526.NormalisedSystemDefs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases
import Papers.arxiv_2201_04526.AnalyticCriterionAux
import Papers.arxiv_2201_04526.CharacteristicResummation

/-!
# Proposition 2: Analytic and Polynomial Coefficient Criteria

Formalizes Proposition 2 (, `project.tex:840-905`) of `arXiv:2201.04526v4`,
together with the complex-flow bound for `V a` and concrete non-vacuity witnesses:

- `proposition2_analytic_criterion`: local uniform Borel summability, exact holomorphic Borel
  resummation, uniform Gevrey-1 expansion, and Nevanlinna uniqueness on `U` when `H = Λ⁻¹ F`
  extends holomorphically and uniformly boundedly to `U × ball 0 ρ × ball 0 R` and `V a` is
  uniformly bounded on `U`.
- `proposition2_polynomial_criterion`: specialization to polynomials in `ℏ` and `y` with uniformly
  bounded holomorphic coefficients on `U`.
- `va_uniform_bound_of_complex_flow` and `proposition2_complex_flow_criterion`: deducing the
  uniform `V a` bound from uniform boundedness of `H` on a larger domain `D` containing uniform
  complex-time flow discs `|u| < τ`.
- `proposition2_witness`: concrete `N = 2` non-polynomial analytic and polynomial witnesses on a
  proper open target `Y ≠ Set.univ`.
-/

public section

namespace Papers.arxiv_2201_04526

open Asymptotics Filter Metric Set Topology
open scoped BigOperators Complex

section MainProposition2

/-- **Proposition 2 (Analytic Coefficient Criterion)** (,
`project.tex:840-902`): for a singularly perturbed system in normal form on
`X ×ˢ borelDisc 0 r ×ˢ Y` and a common forward-invariant domain `U ⊆ X`, if `V a` is uniformly
bounded on `U` and `H = Λ⁻¹ F` extends holomorphically and uniformly boundedly to
`U ×ˢ ball 0 ρ ×ˢ ball 0 R`, then
the unique formal solution `f_hat` with `f_hat 0 = 0` is locally uniformly Borel summable on `U`,
its Borel resummation `f` defines an exact holomorphic solution on `U ×ˢ borelDisc 0 r₀` for some
`0 < r₀ < r`, and on each relatively compact open `U₀ ⋐ U`, `f` is the unique holomorphic map
admitting `f_hat` as uniform Gevrey-1 expansion. -/
theorem proposition2_analytic_criterion {N : ℕ} {X U : Set ℂ} {Y : Set (Fin N → ℂ)}
    {r ρ R M_H : ℝ} (hX : IsOpen X) (hY : IsOpen Y) (hr : 0 < r) (hρ : 0 < ρ) (hR : 0 < R)
    (hRY : Metric.ball (0 : Fin N → ℂ) R ⊆ Y)
    {F_an : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ}
    {F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ} {lam : Fin N → ℂ → ℂ}
    (hsys : IsSingularlyPerturbedSystem X (Asymptotics.borelDisc 0 r) Y F_an F_ser)
    (hNF : IsNormalForm X Y F_ser lam)
    (hU : IsCommonForwardInvariantDomain X lam U)
    (hVa_bd : ∃ B_va > (0 : ℝ), ∀ x ∈ U, ∀ i : Fin N,
      ‖(lam i x)⁻¹ * deriv (fun u ↦ normalFormOrderOneCoeff F_ser lam u i) x‖ ≤ B_va)
    {H_ext : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ} (hMH : 0 < M_H)
    (hH_diff : DifferentiableOn ℂ H_ext
      (U ×ˢ (Metric.ball (0 : ℂ) ρ ×ˢ Metric.ball (0 : Fin N → ℂ) R)))
    (hH_bd : ∀ p ∈ U ×ˢ (Metric.ball (0 : ℂ) ρ ×ˢ Metric.ball (0 : Fin N → ℂ) R),
      ‖H_ext p‖ ≤ M_H)
    (hH_eq : Set.EqOn H_ext (normalisedHAn F_an lam)
      (U ×ˢ ((Asymptotics.borelDisc 0 r ∩ Metric.ball (0 : ℂ) ρ) ×ˢ
        Metric.ball (0 : Fin N → ℂ) R))) :
    ∃ f_hat : ℕ → ℂ → Fin N → ℂ,
      IsFormalSolution U Y F_ser f_hat ∧
      (∀ x ∈ U, f_hat 0 x = 0) ∧
      (∀ g_hat : ℕ → ℂ → Fin N → ℂ,
        IsFormalSolution U Y F_ser g_hat → (∀ x ∈ U, g_hat 0 x = 0) →
          ∀ n : ℕ, Set.EqOn (g_hat n) (f_hat n) U) ∧
      IsLocallyUniformlyBorelSummable U f_hat ∧
      ∃ r₀ > (0 : ℝ), r₀ < r ∧ ∃ f : ℂ → ℂ → Fin N → ℂ,
        DifferentiableOn ℂ (Function.uncurry f) (U ×ˢ Asymptotics.borelDisc 0 r₀) ∧
        (∀ x ∈ U, ∀ ℏ ∈ Asymptotics.borelDisc 0 r₀, f x ℏ ∈ Y) ∧
        (∀ x ∈ U, ∀ ℏ ∈ Asymptotics.borelDisc 0 r₀,
          ℏ • deriv (fun u ↦ f u ℏ) x = F_an (x, ℏ, f x ℏ)) ∧
        (∀ U₀ : Set ℂ, IsOpen U₀ → IsCompact (closure U₀) → closure U₀ ⊆ U →
          (∀ x ∈ U₀, ∀ ℏ ∈ Asymptotics.borelDisc 0 r₀,
            f x ℏ = borelResummation U₀ f_hat x ℏ) ∧
          HasUniformGevrey1Param U₀ (Asymptotics.borelDisc 0 r₀) f f_hat ∧
          ∀ f' : ℂ → ℂ → Fin N → ℂ,
            DifferentiableOn ℂ (Function.uncurry f') (U₀ ×ˢ Asymptotics.borelDisc 0 r₀) →
            HasUniformGevrey1Param U₀ (Asymptotics.borelDisc 0 r₀) f' f_hat →
            ∀ x ∈ U₀, ∀ ℏ ∈ Asymptotics.borelDisc 0 r₀, f' x ℏ = f x ℏ) := by
  have hF_diff : ∀ k, DifferentiableOn ℂ (F_ser k) (X ×ˢ Y) := hsys.2.2.2.2.2.1
  have hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) X := fun i ↦ (hNF.2.1 i).1
  have hlam_ne : ∀ i, ∀ x ∈ X, lam i x ≠ 0 := fun i ↦ (hNF.2.1 i).2
  have hU_open : IsOpen U := hU.1
  have hU_sub : U ⊆ X := hU.2.1
  let a := normalFormOrderOneCoeff F_ser lam
  have ha_diff : DifferentiableOn ℂ a U :=
    (differentiableOn_normalFormOrderOneCoeff hNF.1 hlam_diff hlam_ne (hF_diff 1)).mono hU_sub
  obtain ⟨R₁, hR₁, r₁, hr₁, hr₁_le_r, ρ₁, _, ha_bd, hmap, hdisc_ball, hGan_diff, hGser_diff,
      hG_asymp, hG_gev⟩ :=
    exists_normalisedReduction_gevrey hX hY hr hρ hR hRY hsys hNF hU hVa_bd hMH hH_diff hH_bd hH_eq
  let G_an := normalisedReductionGAn F_an F_ser lam
  let G_ser := normalisedReductionGSer F_ser lam
  have hU_self : IsCommonForwardInvariantDomain U lam U :=
    ⟨hU_open, Subset.rfl, fun i ↦ ⟨hU_open, Subset.rfl, (hU.2.2 i).2.2⟩⟩
  obtain ⟨_, r₀', hr₀', hr₀'_lt, _, _, hρ₀_lt, g, hg_diff, hg_bd, hg_pde, hg_U₀⟩ :=
    exact_common_forward_invariant_existence_and_uniqueness hU_open Metric.isOpen_ball hR₁
      Subset.rfl hr₁ (fun i ↦ (hlam_diff i).mono hU_sub)
      (fun i x hx ↦ hlam_ne i x (hU_sub hx)) hGan_diff hGser_diff hU_self hG_gev
  let g_ser := normalisedFormalCoeff G_ser lam
  let r₀ : ℝ := r₀' / 2
  have hr₀ : 0 < r₀ := half_pos hr₀'
  have hr₀_lt_r₀' : r₀ < r₀' := half_lt_self hr₀'
  have hr₀_lt_r : r₀ < r := hr₀_lt_r₀'.trans (hr₀'_lt.trans_le hr₁_le_r)
  let f_hat := normalisedReductionLift F_ser lam g_ser
  let f : ℂ → ℂ → Fin N → ℂ := fun x ℏ ↦ ℏ • (a x + g x ℏ)
  have hr₁_cl : (0 : ℂ) ∈ closure (Asymptotics.borelDisc 0 r₁ \ {0}) := by
    rw [Set.sdiff_singleton_eq_self fun h0 ↦ (Asymptotics.mem_borelDisc_iff.mp h0).1 rfl]
    exact Asymptotics.zero_mem_closure_borelDisc hr₁
  have hNormSys : IsNormalisedSystem U (Asymptotics.borelDisc 0 r₁)
      (Metric.ball (0 : Fin N → ℂ) R₁) lam G_an G_ser :=
    ⟨hU_open, Metric.isOpen_ball, Metric.mem_ball_self hR₁, Asymptotics.isOpen_borelDisc 0 r₁,
      hr₁_cl, fun i ↦ ⟨(hlam_diff i).mono hU_sub, fun x hx ↦ hlam_ne i x (hU_sub hx)⟩,
      hGan_diff, hGser_diff, hG_asymp⟩
  have hf_hat_sol : IsFormalSolution U Y F_ser f_hat :=
    (normalisedReduction_isFormalSolution_iff hX hU_open hY Metric.isOpen_ball
      (Metric.mem_ball_self hR₁) hU_sub hF_diff hNF g_ser).mp hNormSys.unique_formal_solution.1
  have hf_hat_zero : ∀ x ∈ U, f_hat 0 x = 0 := fun _ _ ↦ normalisedReductionLift_zero _ _ _ _
  have hf_hat_uniq : ∀ g_hat : ℕ → ℂ → Fin N → ℂ,
      IsFormalSolution U Y F_ser g_hat → (∀ x ∈ U, g_hat 0 x = 0) →
        ∀ n : ℕ, Set.EqOn (g_hat n) (f_hat n) U := fun g_hat hg_hat hg0 ↦
    IsFormalSolution.eqOn_of_eqOn_zero hU_sub hF_diff hg_hat hf_hat_sol
      (fun x hx ↦ by rw [hg0 x hx]; exact (hNF.isRegularPoint (hU_sub hx)).2.2.2)
      (fun x hx ↦ by rw [hg0 x hx, hf_hat_zero x hx])
  have hf_diff : DifferentiableOn ℂ (Function.uncurry f) (U ×ˢ Asymptotics.borelDisc 0 r₀) :=
    differentiableOn_snd.smul ((ha_diff.comp
      (differentiableOn_fst (s := U ×ˢ Asymptotics.borelDisc 0 r₀)) fun _ hp ↦ hp.1).add
      (hg_diff.mono (Set.prod_mono Subset.rfl (Asymptotics.borelDisc_mono hr₀ hr₀_lt_r₀'.le))))
  have hf_mem_ball : ∀ x ∈ U, ∀ ℏ ∈ Asymptotics.borelDisc 0 r₀,
      f x ℏ ∈ Metric.ball (0 : Fin N → ℂ) R := fun x hx ℏ hℏ ↦ by
    have hℏ_r₀' := Asymptotics.borelDisc_mono hr₀ hr₀_lt_r₀'.le hℏ
    have hℏ_ρ₁ := hdisc_ball (Asymptotics.borelDisc_mono hr₀' hr₀'_lt.le hℏ_r₀')
    have hg_mem : g x ℏ ∈ Metric.ball (0 : Fin N → ℂ) R₁ := by
      rw [Metric.mem_ball, dist_zero_right]; exact (hg_bd x hx ℏ hℏ_r₀').trans_lt hρ₀_lt
    exact hmap x hx ℏ hℏ_ρ₁ (g x ℏ) hg_mem
  have hf_ode : ∀ x ∈ U, ∀ ℏ ∈ Asymptotics.borelDisc 0 r₀,
      ℏ • deriv (fun u ↦ f u ℏ) x = F_an (x, ℏ, f x ℏ) := fun x hx ℏ hℏ ↦ by
    have hℏ_r₀' := Asymptotics.borelDisc_mono hr₀ hr₀_lt_r₀'.le hℏ
    have ha_at : DifferentiableAt ℂ a x := ha_diff.differentiableAt (hU_open.mem_nhds hx)
    have hg_at : DifferentiableAt ℂ (fun u ↦ g u ℏ) x :=
      (hg_diff.comp (differentiableOn_id.prodMk (differentiableOn_const ℏ))
        fun u hu ↦ ⟨hu, hℏ_r₀'⟩).differentiableAt (hU_open.mem_nhds hx)
    refine (normalisedReduction_exact_iff (Asymptotics.mem_borelDisc_iff.mp hℏ).1
      (fun i ↦ hlam_ne i x (hU_sub hx)) ha_at hg_at).mpr ?_
    ext i
    have hproj : deriv (fun u ↦ g u ℏ) x i = deriv (fun u ↦ g u ℏ i) x :=
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ) i).hasFDerivAt.comp_hasDerivAt
        x hg_at.hasDerivAt).deriv).symm
    have hpde := congrArg (lam i x * ·) (hg_pde x hx ℏ hℏ_r₀' i)
    rw [Pi.smul_apply, smul_eq_mul, hproj]
    calc ℏ * deriv (fun u ↦ g u ℏ i) x
        = lam i x * (ℏ * (lam i x)⁻¹ * deriv (fun u ↦ g u ℏ i) x) := by
          field_simp [hlam_ne i x (hU_sub hx)]
      _ = lam i x * (g x ℏ i + ℏ * G_an (x, ℏ, g x ℏ) i) := hpde
  have hf_U₀ : ∀ U₀ : Set ℂ, IsOpen U₀ → IsCompact (closure U₀) → closure U₀ ⊆ U →
      (∀ x ∈ U₀, ∀ ℏ ∈ Asymptotics.borelDisc 0 r₀, f x ℏ = borelResummation U₀ f_hat x ℏ) ∧
      HasUniformGevrey1Param U₀ (Asymptotics.borelDisc 0 r₀) f f_hat ∧
      ∀ f' : ℂ → ℂ → Fin N → ℂ,
        DifferentiableOn ℂ (Function.uncurry f') (U₀ ×ˢ Asymptotics.borelDisc 0 r₀) →
        HasUniformGevrey1Param U₀ (Asymptotics.borelDisc 0 r₀) f' f_hat →
        ∀ x ∈ U₀, ∀ ℏ ∈ Asymptotics.borelDisc 0 r₀, f' x ℏ = f x ℏ := by
    intro U₀ hU₀_open hU₀_cpt hU₀_sub
    have hU₀_subU : U₀ ⊆ U := subset_closure.trans hU₀_sub
    have hf_gev0' : HasUniformGevrey1Param U₀ (Asymptotics.borelDisc 0 r₀') f f_hat :=
      hasUniformGevrey1Param_normalisedReductionLift_borelDisc' hr₀'
        (fun x hx ↦ ha_bd x (hU₀_subU hx)) (hg_U₀ U₀ hU₀_open hU₀_cpt hU₀_sub).2.1
    have hf_diff0' : DifferentiableOn ℂ (Function.uncurry f)
        (U₀ ×ˢ Asymptotics.borelDisc 0 r₀') :=
      ((differentiableOn_snd (s := U₀ ×ˢ Asymptotics.borelDisc 0 r₀')).smul
        ((ha_diff.comp (differentiableOn_fst (s := U₀ ×ˢ Asymptotics.borelDisc 0 r₀'))
          fun _ hp ↦ hU₀_subU hp.1).add
          (hg_diff.mono (Set.prod_mono hU₀_subU Subset.rfl))))
    have hf_gev0 : HasUniformGevrey1Param U₀ (Asymptotics.borelDisc 0 r₀) f f_hat :=
      hf_gev0'.mono Subset.rfl (Asymptotics.borelDisc_mono hr₀ hr₀_lt_r₀'.le)
    refine ⟨fun x hx ℏ hℏ ↦ by
        rw [borelResummation_eq_dir]
        exact eq_borelResummationDir_of_hasUniformGevrey1Param hU₀_open hr₀' hf_diff0' hf_gev0'
          x hx ℏ hℏ,
      hf_gev0, fun f' hf'_diff hf'_gev ↦ nevanlinna_uniqueness_param_prod hr₀ hf'_diff
        (hf_diff.mono (Set.prod_mono hU₀_subU Subset.rfl)) hf'_gev hf_gev0⟩
  have hf_loc_borel : IsLocallyUniformlyBorelSummable U f_hat :=
    isLocallyUniformlyBorelSummable_iff.mpr
      (isLocallyUniformlyBorelSummableDir_of_hasUniformGevrey1Param
        fun U₀ hU₀_open hU₀_cpt hU₀_sub ↦
          ⟨r₀, hr₀, hf_diff.mono (Set.prod_mono (subset_closure.trans hU₀_sub) Subset.rfl),
            (hf_U₀ U₀ hU₀_open hU₀_cpt hU₀_sub).2.1⟩)
  exact ⟨f_hat, hf_hat_sol, hf_hat_zero, hf_hat_uniq, hf_loc_borel, r₀, hr₀, hr₀_lt_r, f,
    hf_diff, fun x hx ℏ hℏ ↦ hRY (hf_mem_ball x hx ℏ hℏ), hf_ode, hf_U₀⟩

/-- **Proposition 2 (Polynomial Coefficient Criterion)** (,
`project.tex:852-857`): if `H = Λ⁻¹ F` agrees on `U ×ˢ (borelDisc 0 r ×ˢ ball 0 R)` with a
polynomial in `ℏ` and `y` whose `x`-coefficients are holomorphic and uniformly bounded on `U`, and
`V a` is uniformly bounded on `U`,
  then all conclusions of `proposition2_analytic_criterion` hold. -/
theorem proposition2_polynomial_criterion {N : ℕ} {X U : Set ℂ} {Y : Set (Fin N → ℂ)}
    {r R : ℝ} (hX : IsOpen X) (hY : IsOpen Y) (hr : 0 < r) (hR : 0 < R)
    (hRY : Metric.ball (0 : Fin N → ℂ) R ⊆ Y)
    {F_an : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ}
    {F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ} {lam : Fin N → ℂ → ℂ}
    (hsys : IsSingularlyPerturbedSystem X (Asymptotics.borelDisc 0 r) Y F_an F_ser)
    (hNF : IsNormalForm X Y F_ser lam)
    (hU : IsCommonForwardInvariantDomain X lam U)
    (hVa_bd : ∃ B_va > (0 : ℝ), ∀ x ∈ U, ∀ i : Fin N,
      ‖(lam i x)⁻¹ * deriv (fun u ↦ normalFormOrderOneCoeff F_ser lam u i) x‖ ≤ B_va)
    (K : ℕ) (S_m : Finset (Fin N → ℕ))
    (H_coeff : ℕ → (Fin N → ℕ) → ℂ → Fin N → ℂ)
    (hcoeff_diff : ∀ k ∈ Finset.range (K + 1), ∀ α ∈ S_m, DifferentiableOn ℂ (H_coeff k α) U)
    (hcoeff_bd : ∃ B_H > (0 : ℝ), ∀ k ∈ Finset.range (K + 1), ∀ α ∈ S_m, ∀ x ∈ U,
      ‖H_coeff k α x‖ ≤ B_H)
    (hH_poly : ∀ x ∈ U, ∀ ℏ ∈ Asymptotics.borelDisc 0 r, ∀ y ∈ Metric.ball (0 : Fin N → ℂ) R,
      normalisedHAn F_an lam (x, ℏ, y) =
        ∑ k ∈ Finset.range (K + 1), ∑ α ∈ S_m,
          (ℏ ^ k * ∏ i : Fin N, y i ^ α i) • H_coeff k α x) :
    ∃ f_hat : ℕ → ℂ → Fin N → ℂ,
      IsFormalSolution U Y F_ser f_hat ∧
      (∀ x ∈ U, f_hat 0 x = 0) ∧
      (∀ g_hat : ℕ → ℂ → Fin N → ℂ,
        IsFormalSolution U Y F_ser g_hat → (∀ x ∈ U, g_hat 0 x = 0) →
          ∀ n : ℕ, Set.EqOn (g_hat n) (f_hat n) U) ∧
      IsLocallyUniformlyBorelSummable U f_hat ∧
      ∃ r₀ > (0 : ℝ), r₀ < r ∧ ∃ f : ℂ → ℂ → Fin N → ℂ,
        DifferentiableOn ℂ (Function.uncurry f) (U ×ˢ Asymptotics.borelDisc 0 r₀) ∧
        (∀ x ∈ U, ∀ ℏ ∈ Asymptotics.borelDisc 0 r₀, f x ℏ ∈ Y) ∧
        (∀ x ∈ U, ∀ ℏ ∈ Asymptotics.borelDisc 0 r₀,
          ℏ • deriv (fun u ↦ f u ℏ) x = F_an (x, ℏ, f x ℏ)) ∧
        (∀ U₀ : Set ℂ, IsOpen U₀ → IsCompact (closure U₀) → closure U₀ ⊆ U →
          (∀ x ∈ U₀, ∀ ℏ ∈ Asymptotics.borelDisc 0 r₀,
            f x ℏ = borelResummation U₀ f_hat x ℏ) ∧
          HasUniformGevrey1Param U₀ (Asymptotics.borelDisc 0 r₀) f f_hat ∧
          ∀ f' : ℂ → ℂ → Fin N → ℂ,
            DifferentiableOn ℂ (Function.uncurry f') (U₀ ×ˢ Asymptotics.borelDisc 0 r₀) →
            HasUniformGevrey1Param U₀ (Asymptotics.borelDisc 0 r₀) f' f_hat →
            ∀ x ∈ U₀, ∀ ℏ ∈ Asymptotics.borelDisc 0 r₀, f' x ℏ = f x ℏ) := by
  obtain ⟨B_H, hBH_pos, hBH_bd⟩ := hcoeff_bd
  let H_ext : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ := fun p ↦
    ∑ k ∈ Finset.range (K + 1), ∑ α ∈ S_m,
      (p.2.1 ^ k * ∏ i : Fin N, p.2.2 i ^ α i) • H_coeff k α p.1
  let dom := U ×ˢ (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : Fin N → ℂ) R)
  have hH_diff : DifferentiableOn ℂ H_ext dom := by
    refine DifferentiableOn.fun_sum fun k hk ↦ DifferentiableOn.fun_sum fun α hα ↦ ?_
    have h_snd : Differentiable ℂ (fun p : ℂ × ℂ × (Fin N → ℂ) ↦ p.2) := differentiable_snd
    have hℏ : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin N → ℂ) ↦ p.2.1) dom :=
      (differentiable_fst.comp h_snd).differentiableOn
    have hY_d : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin N → ℂ) ↦ p.2.2) dom :=
      (differentiable_snd.comp h_snd).differentiableOn
    have hy : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin N → ℂ) ↦ ∏ i : Fin N,
        p.2.2 i ^ α i) dom := by
      have hgen (S : Finset (Fin N)) : DifferentiableOn ℂ
          (fun p : ℂ × ℂ × (Fin N → ℂ) ↦ ∏ i ∈ S, p.2.2 i ^ α i) dom := by
        induction S using Finset.induction with
        | empty => simp [differentiableOn_const]
        | @insert i S hi ih =>
          have h_i : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin N → ℂ) ↦ p.2.2 i ^ α i) dom :=
            ((differentiableOn_pi.mp hY_d) i).pow (α i)
          convert h_i.mul ih using 2 with p
          exact Finset.prod_insert hi
      simpa using hgen Finset.univ
    exact ((hℏ.pow k).mul hy).smul
      ((hcoeff_diff k hk α hα).comp (differentiableOn_fst (s := dom)) fun _ hp ↦ hp.1)
  let M_deg : ℕ := S_m.sup fun α ↦ ∑ i : Fin N, α i
  let R' : ℝ := max R 1
  have hR'1 : 1 ≤ R' := le_max_right R 1
  let M_H : ℝ := ((K + 1 : ℝ) * (S_m.card : ℝ) * R' ^ M_deg * B_H) + 1
  have hMH_pos : 0 < M_H := by positivity
  have hH_bd : ∀ p ∈ dom, ‖H_ext p‖ ≤ M_H := fun p hp ↦ by
    have hℏ_le : ‖p.2.1‖ ≤ 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using (Metric.ball_subset_closedBall hp.2.1)
    have hy_le : ‖p.2.2‖ ≤ R' :=
      (by simpa [Metric.mem_ball, dist_zero_right] using hp.2.2 : ‖p.2.2‖ < R).le.trans
        (le_max_left R 1)
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range (K + 1), ‖∑ α ∈ S_m,
            (p.2.1 ^ k * ∏ i : Fin N, p.2.2 i ^ α i) • H_coeff k α p.1‖
        ≤ ∑ k ∈ Finset.range (K + 1), ∑ α ∈ S_m, R' ^ M_deg * B_H := by
          refine Finset.sum_le_sum fun k hk ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum
            fun α hα ↦ ?_)
          rw [norm_smul, norm_mul, norm_pow, norm_prod]
          have hpow : ‖p.2.1‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hℏ_le
          have hprod : (∏ i : Fin N, ‖p.2.2 i ^ α i‖) ≤ R' ^ M_deg := by
            calc ∏ i : Fin N, ‖p.2.2 i ^ α i‖
                = ∏ i : Fin N, ‖p.2.2 i‖ ^ α i :=
                  Finset.prod_congr rfl fun i _ ↦ norm_pow _ _
              _ ≤ ∏ i : Fin N, R' ^ α i := by
                  gcongr with i
                  exact (norm_le_pi_norm p.2.2 i).trans hy_le
              _ = R' ^ ∑ i : Fin N, α i := by rw [Finset.prod_pow_eq_pow_sum]
              _ ≤ R' ^ M_deg := pow_le_pow_right₀ hR'1 (Finset.le_sup hα)
          have hcoef := hBH_bd k hk α hα p.1 hp.1
          calc ‖p.2.1‖ ^ k * (∏ i : Fin N, ‖p.2.2 i ^ α i‖) * ‖H_coeff k α p.1‖
              ≤ 1 * R' ^ M_deg * B_H := by gcongr
            _ = R' ^ M_deg * B_H := by rw [one_mul]
      _ = (K + 1 : ℝ) * (S_m.card : ℝ) * R' ^ M_deg * B_H := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ M_H := by dsimp [M_H]; linarith
  exact proposition2_analytic_criterion hX hY hr zero_lt_one hR hRY hsys hNF hU hVa_bd
    hMH_pos hH_diff hH_bd fun p hp ↦ (hH_poly p.1 hp.1 p.2.1 hp.2.1.1 p.2.2 hp.2.2).symm

/-- **Uniform `V a` bound from complex-time characteristic flows** (`project.tex:904-905`):
if `a` is holomorphic and uniformly bounded by `B_a` on `D`, and from every `x ∈ U` each flow
`V_i = (lam i)⁻¹ ∂_x` has a complex-time integral curve on `ball 0 τ` (`τ > 0` uniform in `x`)
remaining in `D`, then Cauchy's estimate gives `‖(lam i x)⁻¹ ∂_x a_i(x)‖ ≤ 2 B_a / τ` on `U`. -/
theorem va_uniform_bound_of_complex_flow {N : ℕ} {D U : Set ℂ} {lam : Fin N → ℂ → ℂ}
    {a : ℂ → Fin N → ℂ} {B_a τ : ℝ} (hD : IsOpen D) (ha_diff : DifferentiableOn ℂ a D)
    (ha_bd : ∀ z ∈ D, ‖a z‖ ≤ B_a) (hτ : 0 < τ)
    (hflow : ∀ x ∈ U, ∀ i : Fin N, ∃ γ : ℂ → ℂ, γ 0 = x ∧
      ∀ u ∈ Metric.ball (0 : ℂ) τ, γ u ∈ D ∧ HasDerivAt γ (lam i (γ u))⁻¹ u) :
    ∀ x ∈ U, ∀ i : Fin N,
      ‖(lam i x)⁻¹ * deriv (fun u ↦ a u i) x‖ ≤ 2 * B_a / τ := by
  intro x hx i
  obtain ⟨γ, hγ0, hγ⟩ := hflow x hx i
  have hcb : Metric.closedBall (0 : ℂ) (τ / 2) ⊆ Metric.ball (0 : ℂ) τ :=
    Metric.closedBall_subset_ball (half_lt_self hτ)
  have hcomp_diff : DifferentiableOn ℂ (fun u ↦ a (γ u) i)
      (Metric.closedBall (0 : ℂ) (τ / 2)) :=
    ((differentiableOn_pi.mp ha_diff) i).comp
      (fun u hu ↦ (hγ u (hcb hu)).2.differentiableAt.differentiableWithinAt)
      fun u hu ↦ (hγ u (hcb hu)).1
  have hcomp_bd : ∀ u ∈ Metric.closedBall (0 : ℂ) (τ / 2), ‖a (γ u) i‖ ≤ B_a := fun u hu ↦
    (norm_le_pi_norm (a (γ u)) i).trans (ha_bd (γ u) (hγ u (hcb hu)).1)
  have hca := norm_iteratedDeriv_le_of_closedBall (half_pos hτ) hcomp_diff hcomp_bd 1
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) τ := Metric.mem_ball_self hτ
  have hxD : x ∈ D := hγ0 ▸ (hγ 0 h0_mem).1
  have hγ_at0 : HasDerivAt γ (lam i x)⁻¹ 0 := by
    have h1 := (hγ 0 h0_mem).2; rwa [hγ0] at h1
  have ha_at : HasDerivAt (fun z ↦ a z i) (deriv (fun z ↦ a z i) x) x :=
    ((differentiableOn_pi.mp ha_diff i).differentiableAt (hD.mem_nhds hxD)).hasDerivAt
  have hcomp_at : HasDerivAt (fun u ↦ a (γ u) i) (deriv (fun z ↦ a z i) x * (lam i x)⁻¹) 0 :=
    ha_at.comp_of_eq 0 hγ_at0 hγ0.symm
  have hderiv_eq : iteratedDeriv 1 (fun u ↦ a (γ u) i) 0 =
      (lam i x)⁻¹ * deriv (fun u ↦ a u i) x := by
    rw [iteratedDeriv_one, hcomp_at.deriv, mul_comm]
  rw [hderiv_eq] at hca
  exact hca.trans_eq (by simp; ring)

/-- **Proposition 2 (Complex-Flow Criterion)** (, `project.tex:904-905`):
if `H = Λ⁻¹ F` extends holomorphically and uniformly boundedly to `D ×ˢ ball 0 ρ ×ˢ ball 0 R` for
a larger spatial domain `D ⊇ U`, and each complex-time flow curve from `x ∈ U` remains in `D` on
a uniform disc `ball 0 τ`, then all conclusions of `proposition2_analytic_criterion` hold. -/
theorem proposition2_complex_flow_criterion {N : ℕ} {X D U : Set ℂ} {Y : Set (Fin N → ℂ)}
    {r ρ R M_H τ : ℝ} (hX : IsOpen X) (hD : IsOpen D) (hY : IsOpen Y)
    (hDX : D ⊆ X) (hUD : U ⊆ D)
    (hr : 0 < r) (hρ : 0 < ρ) (hR : 0 < R) (hRY : Metric.ball (0 : Fin N → ℂ) R ⊆ Y)
    {F_an : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ}
    {F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ} {lam : Fin N → ℂ → ℂ}
    (hsys : IsSingularlyPerturbedSystem X (Asymptotics.borelDisc 0 r) Y F_an F_ser)
    (hNF : IsNormalForm X Y F_ser lam)
    (hU : IsCommonForwardInvariantDomain X lam U)
    {H_ext : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ} (hMH : 0 < M_H)
    (hH_diff : DifferentiableOn ℂ H_ext
      (D ×ˢ (Metric.ball (0 : ℂ) ρ ×ˢ Metric.ball (0 : Fin N → ℂ) R)))
    (hH_bd : ∀ p ∈ D ×ˢ (Metric.ball (0 : ℂ) ρ ×ˢ Metric.ball (0 : Fin N → ℂ) R),
      ‖H_ext p‖ ≤ M_H)
    (hH_eq : Set.EqOn H_ext (normalisedHAn F_an lam)
      (D ×ˢ ((Asymptotics.borelDisc 0 r ∩ Metric.ball (0 : ℂ) ρ) ×ˢ
        Metric.ball (0 : Fin N → ℂ) R)))
    (hτ : 0 < τ)
    (hflow : ∀ x ∈ U, ∀ i : Fin N, ∃ γ : ℂ → ℂ, γ 0 = x ∧
      ∀ u ∈ Metric.ball (0 : ℂ) τ, γ u ∈ D ∧ HasDerivAt γ (lam i (γ u))⁻¹ u) :
    ∃ f_hat : ℕ → ℂ → Fin N → ℂ,
      IsFormalSolution U Y F_ser f_hat ∧
      (∀ x ∈ U, f_hat 0 x = 0) ∧
      (∀ g_hat : ℕ → ℂ → Fin N → ℂ,
        IsFormalSolution U Y F_ser g_hat → (∀ x ∈ U, g_hat 0 x = 0) →
          ∀ n : ℕ, Set.EqOn (g_hat n) (f_hat n) U) ∧
      IsLocallyUniformlyBorelSummable U f_hat ∧
      ∃ r₀ > (0 : ℝ), r₀ < r ∧ ∃ f : ℂ → ℂ → Fin N → ℂ,
        DifferentiableOn ℂ (Function.uncurry f) (U ×ˢ Asymptotics.borelDisc 0 r₀) ∧
        (∀ x ∈ U, ∀ ℏ ∈ Asymptotics.borelDisc 0 r₀, f x ℏ ∈ Y) ∧
        (∀ x ∈ U, ∀ ℏ ∈ Asymptotics.borelDisc 0 r₀,
          ℏ • deriv (fun u ↦ f u ℏ) x = F_an (x, ℏ, f x ℏ)) ∧
        (∀ U₀ : Set ℂ, IsOpen U₀ → IsCompact (closure U₀) → closure U₀ ⊆ U →
          (∀ x ∈ U₀, ∀ ℏ ∈ Asymptotics.borelDisc 0 r₀,
            f x ℏ = borelResummation U₀ f_hat x ℏ) ∧
          HasUniformGevrey1Param U₀ (Asymptotics.borelDisc 0 r₀) f f_hat ∧
          ∀ f' : ℂ → ℂ → Fin N → ℂ,
            DifferentiableOn ℂ (Function.uncurry f') (U₀ ×ˢ Asymptotics.borelDisc 0 r₀) →
            HasUniformGevrey1Param U₀ (Asymptotics.borelDisc 0 r₀) f' f_hat →
            ∀ x ∈ U₀, ∀ ℏ ∈ Asymptotics.borelDisc 0 r₀, f' x ℏ = f x ℏ) := by
  have hF_diff : ∀ k, DifferentiableOn ℂ (F_ser k) (X ×ˢ Y) := hsys.2.2.2.2.2.1
  have hAsymp := hsys.2.2.2.2.2.2
  have hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) X := fun i ↦ (hNF.2.1 i).1
  have hlam_ne : ∀ i, ∀ x ∈ X, lam i x ≠ 0 := fun i ↦ (hNF.2.1 i).2
  have ha_diff : DifferentiableOn ℂ (normalFormOrderOneCoeff F_ser lam) D :=
    (differentiableOn_normalFormOrderOneCoeff hNF.1 hlam_diff hlam_ne (hF_diff 1)).mono hDX
  have ha_bd : ∀ z ∈ D, ‖normalFormOrderOneCoeff F_ser lam z‖ ≤ 2 * M_H / ρ :=
    norm_orderOneCoeff_le_of_H_ext hD hDX hr hρ hR hRY hlam_diff hlam_ne hAsymp
      hMH hH_diff hH_bd hH_eq
  have hVa_bd : ∃ B_va > (0 : ℝ), ∀ x ∈ U, ∀ i : Fin N,
      ‖(lam i x)⁻¹ * deriv (fun u ↦ normalFormOrderOneCoeff F_ser lam u i) x‖ ≤ B_va :=
    ⟨2 * (2 * M_H / ρ) / τ, by positivity,
      va_uniform_bound_of_complex_flow hD ha_diff ha_bd hτ hflow⟩
  exact proposition2_analytic_criterion hX hY hr hρ hR hRY hsys hNF hU hVa_bd hMH
    (hH_diff.mono (Set.prod_mono hUD Subset.rfl))
    (fun p hp ↦ hH_bd p ⟨hUD hp.1, hp.2⟩) (fun p hp ↦ hH_eq ⟨hUD hp.1, hp.2⟩)

end MainProposition2

section Witness

private lemma norm_inv_add_one_le {c : ℝ} {x : ℂ} (hc : -(1 / 2 : ℝ) ≤ c) (hx : c < x.re) :
    ‖(x + 1)⁻¹‖ ≤ 2 ∧ x + 1 ≠ 0 := by
  have hre : (1 / 2 : ℝ) < (x + 1).re := by
    simp only [Complex.add_re, Complex.one_re]; linarith
  have hnorm : (1 / 2 : ℝ) ≤ ‖x + 1‖ := hre.le.trans (Complex.re_le_norm _)
  refine ⟨?_, norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hnorm)⟩
  rw [norm_inv]; exact (inv_anti₀ (by norm_num) hnorm).trans_eq (by norm_num)

private lemma norm_one_sub_ge_of_half {h : ℂ} (hh : ‖h‖ < 1 / 2) :
    1 - h ≠ 0 ∧ ‖(1 - h)⁻¹‖ ≤ 2 := by
  have h1 : (1 / 2 : ℝ) < ‖1 - h‖ := by
    have := norm_sub_norm_le (1 : ℂ) h; simp only [norm_one] at this; linarith
  have hpos : (0 : ℝ) < ‖1 - h‖ := lt_trans (by norm_num) h1
  refine ⟨norm_pos_iff.mp hpos, ?_⟩
  rw [norm_inv]; exact (inv_anti₀ (by norm_num) h1.le).trans_eq (by norm_num)

private lemma inv_one_sub_sub_geom {h : ℂ} (hh : 1 - h ≠ 0) (m : ℕ) :
    (1 - h)⁻¹ - ∑ k ∈ Finset.range m, h ^ k = h ^ m * (1 - h)⁻¹ := by
  have hmul : (1 - h) * ((1 - h)⁻¹ - ∑ k ∈ Finset.range m, h ^ k) = h ^ m := by
    rw [mul_sub, mul_inv_cancel₀ hh, mul_comm (1 - h), geom_sum_mul_neg]; ring
  calc (1 - h)⁻¹ - ∑ k ∈ Finset.range m, h ^ k
      = ((1 - h) * ((1 - h)⁻¹ - ∑ k ∈ Finset.range m, h ^ k)) * (1 - h)⁻¹ := by field_simp [hh]
    _ = h ^ m * (1 - h)⁻¹ := by rw [hmul]

/-- Concrete `N = 2` non-vacuity witness for Proposition 2 (`proposition2_analytic_criterion`,
`proposition2_complex_flow_criterion`, and `proposition2_polynomial_criterion`) on the nonempty
common forward-invariant domain `U = {x | 0 < x.re ∧ 0 < x.im}` and proper open target
`Y = ball 0 1 ≠ Set.univ`, including a non-polynomial analytic system with `(1 ∓ ℏ)⁻¹` terms and
a polynomial system. -/
theorem proposition2_witness :
    let U : Set ℂ := {x : ℂ | 0 < x.re ∧ 0 < x.im}
    let Y : Set (Fin 2 → ℂ) := Metric.ball (0 : Fin 2 → ℂ) 1
    let F_an : ℂ × ℂ × (Fin 2 → ℂ) → Fin 2 → ℂ := fun p ↦
      ![p.2.2 0 + p.2.2 1 ^ 2 + (p.1 + 1)⁻¹ * p.2.1 * (1 - p.2.1)⁻¹,
        -Complex.I * (p.2.2 1 + (p.1 + 1)⁻¹ * p.2.1 * (1 + p.2.1)⁻¹)]
    let F_ser : ℕ → ℂ × (Fin 2 → ℂ) → Fin 2 → ℂ
      | 0 => fun p ↦ ![p.2 0 + p.2 1 ^ 2, -Complex.I * p.2 1]
      | k + 1 => fun p ↦ ![(p.1 + 1)⁻¹, -Complex.I * ((-1 : ℂ) ^ k * (p.1 + 1)⁻¹)]
    let F_an_poly : ℂ × ℂ × (Fin 2 → ℂ) → Fin 2 → ℂ := fun p ↦
      ![p.2.2 0 + p.2.2 1 ^ 2 + p.2.1, -Complex.I * (p.2.2 1 + p.2.1)]
    let F_ser_poly : ℕ → ℂ × (Fin 2 → ℂ) → Fin 2 → ℂ
      | 0 => fun p ↦ ![p.2 0 + p.2 1 ^ 2, -Complex.I * p.2 1]
      | 1 => fun _ ↦ ![1, -Complex.I]
      | _ + 2 => fun _ ↦ 0
    U.Nonempty ∧ Y ≠ Set.univ ∧
      (¬ ∃ P : Polynomial ℂ, ∀ ℏ ∈ Asymptotics.borelDisc 0 (1 / 2),
        F_an (0, ℏ, 0) 0 = P.eval ℏ) ∧
      (∃ f_hat : ℕ → ℂ → Fin 2 → ℂ,
        IsFormalSolution U Y F_ser f_hat ∧ IsLocallyUniformlyBorelSummable U f_hat ∧
        ∃ r₀ > (0 : ℝ), r₀ < 1 / 2 ∧ ∃ f : ℂ → ℂ → Fin 2 → ℂ,
          DifferentiableOn ℂ (Function.uncurry f) (U ×ˢ Asymptotics.borelDisc 0 r₀) ∧
          (∀ x ∈ U, ∀ ℏ ∈ Asymptotics.borelDisc 0 r₀, f x ℏ ∈ Y) ∧
          (∀ x ∈ U, ∀ ℏ ∈ Asymptotics.borelDisc 0 r₀,
            ℏ • deriv (fun u ↦ f u ℏ) x = F_an (x, ℏ, f x ℏ))) ∧
      (∃ f_hat : ℕ → ℂ → Fin 2 → ℂ,
        IsFormalSolution U Y F_ser_poly f_hat ∧ IsLocallyUniformlyBorelSummable U f_hat ∧
        ∃ r₀ > (0 : ℝ), r₀ < 1 / 2 ∧ ∃ f : ℂ → ℂ → Fin 2 → ℂ,
          DifferentiableOn ℂ (Function.uncurry f) (U ×ˢ Asymptotics.borelDisc 0 r₀) ∧
          (∀ x ∈ U, ∀ ℏ ∈ Asymptotics.borelDisc 0 r₀, f x ℏ ∈ Y) ∧
          (∀ x ∈ U, ∀ ℏ ∈ Asymptotics.borelDisc 0 r₀,
            ℏ • deriv (fun u ↦ f u ℏ) x = F_an_poly (x, ℏ, f x ℏ))) := by
  intro U Y F_an F_ser F_an_poly F_ser_poly
  let X : Set ℂ := {x : ℂ | -(1 / 2 : ℝ) < x.re}
  let D : Set ℂ := {x : ℂ | -(1 / 4 : ℝ) < x.re}
  let lam : Fin 2 → ℂ → ℂ := ![fun _ ↦ (1 : ℂ), fun _ ↦ -Complex.I]
  have hX_open : IsOpen X := isOpen_lt continuous_const Complex.continuous_re
  have hD_open : IsOpen D := isOpen_lt continuous_const Complex.continuous_re
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hDX : D ⊆ X := fun _ hx ↦ by dsimp [D, X] at hx ⊢; linarith
  have hUD : U ⊆ D := fun _ hx ↦ by dsimp [U, D] at hx ⊢; linarith [hx.1]
  have hUX : U ⊆ X := hUD.trans hDX
  have hU_ne : U.Nonempty := ⟨1 + Complex.I, by simp [U]⟩
  have hY_ne : Y ≠ Set.univ := fun hY ↦ by
    have hmem : (fun _ : Fin 2 ↦ (2 : ℂ)) ∈ Y := hY ▸ Set.mem_univ _
    simp [Y, Metric.mem_ball, dist_zero_right] at hmem
  have hnonpoly : ¬ ∃ P : Polynomial ℂ, ∀ ℏ ∈ Asymptotics.borelDisc 0 (1 / 2),
      F_an (0, ℏ, 0) 0 = P.eval ℏ := by
    rintro ⟨P, hP⟩
    let Q : Polynomial ℂ := (1 - Polynomial.X) * P - Polynomial.X
    have hQ_root (n : ℕ) : (1 / ((n + 3 : ℕ) : ℂ)) ∈ Q.roots := by
      let z : ℂ := 1 / ((n + 3 : ℕ) : ℂ)
      have hz_mem : z ∈ Asymptotics.borelDisc 0 (1 / 2) := by
        rw [Asymptotics.mem_borelDisc_iff]
        refine ⟨one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega)), ?_⟩
        simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_div, div_inv_eq_mul,
          one_mul, Complex.natCast_re, z]
        have : (3 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 3 n
        linarith
      have h1z := (norm_one_sub_ge_of_half
        (Asymptotics.norm_lt_of_mem_borelDisc (by norm_num) hz_mem)).1
      have hPz := hP z hz_mem
      simp only [F_an, Matrix.cons_val_zero, Pi.zero_apply, zero_add, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, inv_one, one_mul] at hPz
      refine Polynomial.mem_roots'.mpr ⟨fun hQ0 ↦ by
        simpa [Q] using congrArg (Polynomial.eval (1 : ℂ)) hQ0, ?_⟩
      change Q.eval z = 0
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
        Polynomial.eval_X]
      rw [← hPz]; field_simp [h1z]; ring
    have hinj : Function.Injective (fun n : ℕ ↦ (1 / ((n + 3 : ℕ) : ℂ))) := fun a b hab ↦ by
      have h1 : ((a + 3 : ℕ) : ℂ) = ((b + 3 : ℕ) : ℂ) := by simpa using congrArg (·⁻¹) hab
      exact Nat.add_right_cancel (Nat.cast_injective h1)
    have hcard : Q.roots.card + 1 ≤ Q.roots.card := by
      calc Q.roots.card + 1
          = (Finset.range (Q.roots.card + 1)).card := (Finset.card_range _).symm
        _ = ((Finset.range (Q.roots.card + 1)).image
              (fun n : ℕ ↦ (1 / ((n + 3 : ℕ) : ℂ)))).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ Q.roots.toFinset.card := Finset.card_le_card fun z hz ↦ by
            obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hz
            exact Multiset.mem_toFinset.mpr (hQ_root n)
        _ ≤ Q.roots.card := Multiset.toFinset_card_le _
    omega
  have hlam_diff : ∀ i : Fin 2, DifferentiableOn ℂ (lam i) X := fun i ↦ by
    fin_cases i <;> exact differentiableOn_const _
  have hlam_ne : ∀ i : Fin 2, ∀ x ∈ X, lam i x ≠ 0 :=
    Fin.forall_fin_two.mpr ⟨fun _ _ ↦ one_ne_zero, fun _ _ ↦ neg_ne_zero.mpr Complex.I_ne_zero⟩
  have hU_common : IsCommonForwardInvariantDomain X lam U := by
    refine ⟨hU_open, hUX, fun i ↦ ?_⟩; fin_cases i
    · change IsForwardInvariantDomain X (fun _ ↦ (1 : ℂ)) U
      rw [isForwardInvariantDomain_const_iff hU_open hUX]
      intro x hx t ht; exact ⟨by simp; linarith [hx.1, ht], by simp; linarith [hx.2]⟩
    · change IsForwardInvariantDomain X (fun _ ↦ -Complex.I) U
      rw [isForwardInvariantDomain_const_iff hU_open hUX]
      intro x hx t ht
      have hinvI : (-Complex.I)⁻¹ = Complex.I := by rw [inv_neg, Complex.inv_I, neg_neg]
      rw [hinvI]; exact ⟨by simp; linarith [hx.1], by simp; linarith [hx.2, ht]⟩
  have hS_cl : (0 : ℂ) ∈ closure (Asymptotics.borelDisc 0 (1 / 2) \ {0}) := by
    have hsdiff : Asymptotics.borelDisc 0 (1 / 2) \ {0} = Asymptotics.borelDisc 0 (1 / 2) :=
      Set.sdiff_singleton_eq_self fun h0 ↦ (Asymptotics.mem_borelDisc_iff.mp h0).1 rfl
    rw [hsdiff]; exact Asymptotics.zero_mem_closure_borelDisc (by norm_num)
  have hxinv_diff : DifferentiableOn ℂ (fun x : ℂ ↦ (x + 1)⁻¹) X :=
    (differentiableOn_id.add (differentiableOn_const 1)).inv
      fun x hx ↦ (norm_inv_add_one_le (by norm_num) hx).2
  have hFan_diff : DifferentiableOn ℂ F_an
      (X ×ˢ (Asymptotics.borelDisc 0 (1 / 2) ×ˢ Y)) := by
    let dom := X ×ˢ (Asymptotics.borelDisc 0 (1 / 2) ×ˢ Y)
    have hx_inv : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin 2 → ℂ) ↦ (p.1 + 1)⁻¹) dom :=
      hxinv_diff.comp differentiableOn_fst fun _ hp ↦ hp.1
    have h_snd : Differentiable ℂ (fun p : ℂ × ℂ × (Fin 2 → ℂ) ↦ p.2) := differentiable_snd
    have hℏ : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin 2 → ℂ) ↦ p.2.1) dom :=
      (differentiable_fst.comp h_snd).differentiableOn
    have hY_d : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin 2 → ℂ) ↦ p.2.2) dom :=
      (differentiable_snd.comp h_snd).differentiableOn
    have hy0 := (differentiableOn_pi.mp hY_d) 0
    have hy1 := (differentiableOn_pi.mp hY_d) 1
    have h1m := ((differentiableOn_const 1).sub hℏ).inv fun (p : ℂ × ℂ × (Fin 2 → ℂ)) hp ↦
      (norm_one_sub_ge_of_half (Asymptotics.norm_lt_of_mem_borelDisc (by norm_num) hp.2.1)).1
    have h1p := ((differentiableOn_const 1).add hℏ).inv fun (p : ℂ × ℂ × (Fin 2 → ℂ)) hp ↦ by
      have hh : ‖-p.2.1‖ < 1 / 2 := by
        rw [norm_neg]; exact Asymptotics.norm_lt_of_mem_borelDisc (by norm_num) hp.2.1
      simpa [sub_neg_eq_add] using (norm_one_sub_ge_of_half hh).1
    refine differentiableOn_pi.mpr fun i ↦ ?_; fin_cases i
    · exact (hy0.add (hy1.pow 2)).add ((hx_inv.mul hℏ).mul h1m)
    · exact (hy1.add ((hx_inv.mul hℏ).mul h1p)).const_mul (-Complex.I)
  have hFser_diff : ∀ k, DifferentiableOn ℂ (F_ser k) (X ×ˢ Y) := fun k ↦ by
    let dom := X ×ˢ Y
    have hx_inv := hxinv_diff.comp (differentiableOn_fst (s := dom)) fun _ hp ↦ hp.1
    have h_snd : DifferentiableOn ℂ (fun p : ℂ × (Fin 2 → ℂ) ↦ p.2) dom := differentiableOn_snd
    have hy0 := (differentiableOn_pi.mp h_snd) 0
    have hy1 := (differentiableOn_pi.mp h_snd) 1
    refine differentiableOn_pi.mpr fun i ↦ ?_
    cases k with
    | zero =>
      fin_cases i
      · exact hy0.add (hy1.pow 2)
      · exact hy1.const_mul (-Complex.I)
    | succ k =>
      fin_cases i
      · exact hx_inv
      · exact (hx_inv.const_mul ((-1 : ℂ) ^ k)).const_mul _
  have hAsymp : HasLocallyUniformAsymptoticExpansion X (Asymptotics.borelDisc 0 (1 / 2)) Y
      F_an F_ser := by
    intro x₀ hx₀ y₀ hy₀
    refine ⟨X, Y, hX_open, Metric.isOpen_ball, Subset.rfl, Subset.rfl, hx₀, hy₀, fun n ↦
      ⟨4, by norm_num, 1 / 2, by norm_num, fun x hx y hy h hh _ ↦ ?_⟩⟩
    have hx_bd := (norm_inv_add_one_le (c := -(1 / 2 : ℝ)) (by norm_num) hx).1
    have hh_lt : ‖h‖ < 1 / 2 := Asymptotics.norm_lt_of_mem_borelDisc (by norm_num) hh.1
    have hy_lt : ‖y‖ < 1 := by simpa [Y, Metric.mem_ball, dist_zero_right] using hy
    have hy0_le : ‖y 0‖ ≤ 1 := ((norm_le_pi_norm y 0).trans_lt hy_lt).le
    have hy1_le : ‖y 1‖ ≤ 1 := ((norm_le_pi_norm y 1).trans_lt hy_lt).le
    have h1m := norm_one_sub_ge_of_half hh_lt
    have h1p := norm_one_sub_ge_of_half (h := -h) (by simpa [norm_neg] using hh_lt)
    rw [sub_neg_eq_add] at h1p
    have h1m2 : ‖(1 - h)⁻¹‖ ≤ 2 := h1m.2
    have h1p2 : ‖(1 + h)⁻¹‖ ≤ 2 := h1p.2
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    cases n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one]
      fin_cases i
      · change ‖y 0 + y 1 ^ 2 + (x + 1)⁻¹ * h * (1 - h)⁻¹‖ ≤ 4
        calc ‖y 0 + y 1 ^ 2 + (x + 1)⁻¹ * h * (1 - h)⁻¹‖
            ≤ ‖y 0‖ + ‖y 1‖ ^ 2 + ‖(x + 1)⁻¹‖ * ‖h‖ * ‖(1 - h)⁻¹‖ :=
              (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans_eq (by rw [norm_pow]))
                (by rw [norm_mul, norm_mul]))
          _ ≤ 1 + 1 ^ 2 + 2 * (1 / 2) * 2 := by gcongr
          _ = 4 := by norm_num
      · change ‖-Complex.I * (y 1 + (x + 1)⁻¹ * h * (1 + h)⁻¹)‖ ≤ 4
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
        calc ‖y 1 + (x + 1)⁻¹ * h * (1 + h)⁻¹‖
            ≤ ‖y 1‖ + ‖(x + 1)⁻¹‖ * ‖h‖ * ‖(1 + h)⁻¹‖ :=
              (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])
          _ ≤ 1 + 2 * (1 / 2) * 2 := by gcongr
          _ ≤ 4 := by norm_num
    | succ m =>
      have hdiff_coord : (F_an (x, h, y) - ∑ k ∈ Finset.range (m + 1), h ^ k • F_ser k (x, y)) i =
          F_an (x, h, y) i - ∑ k ∈ Finset.range (m + 1), h ^ k * F_ser k (x, y) i := by
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hdiff_coord, Finset.sum_range_succ']
      fin_cases i
      · change ‖F_an (x, h, y) 0 -
            ((∑ k ∈ Finset.range m, h ^ (k + 1) * F_ser (k + 1) (x, y) 0) +
              h ^ 0 * F_ser 0 (x, y) 0)‖ ≤ 4 * ‖h‖ ^ (m + 1)
        have hrew : F_an (x, h, y) 0 -
            ((∑ k ∈ Finset.range m, h ^ (k + 1) * F_ser (k + 1) (x, y) 0) +
              h ^ 0 * F_ser 0 (x, y) 0) =
            (x + 1)⁻¹ * h * ((1 - h)⁻¹ - ∑ k ∈ Finset.range m, h ^ k) := by
          simp only [F_an, F_ser, Matrix.cons_val_zero, pow_zero, one_mul]
          have hs : ∑ k ∈ Finset.range m, h ^ (k + 1) * (x + 1)⁻¹ =
              (x + 1)⁻¹ * h * ∑ k ∈ Finset.range m, h ^ k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by { rw [pow_succ']; ring }
          rw [hs]; ring
        rw [hrew, inv_one_sub_sub_geom h1m.1 m, norm_mul, norm_mul, norm_mul, norm_pow]
        calc ‖(x + 1)⁻¹‖ * ‖h‖ * (‖h‖ ^ m * ‖(1 - h)⁻¹‖) ≤ 2 * ‖h‖ * (‖h‖ ^ m * 2) := by gcongr
          _ = 4 * ‖h‖ ^ (m + 1) := by rw [pow_succ']; ring
      · change ‖F_an (x, h, y) 1 -
            ((∑ k ∈ Finset.range m, h ^ (k + 1) * F_ser (k + 1) (x, y) 1) +
              h ^ 0 * F_ser 0 (x, y) 1)‖ ≤ 4 * ‖h‖ ^ (m + 1)
        have hrew : F_an (x, h, y) 1 -
            ((∑ k ∈ Finset.range m, h ^ (k + 1) * F_ser (k + 1) (x, y) 1) +
              h ^ 0 * F_ser 0 (x, y) 1) =
            -Complex.I * ((x + 1)⁻¹ * h * ((1 + h)⁻¹ - ∑ k ∈ Finset.range m, (-h) ^ k)) := by
          rw [show F_an (x, h, y) 1 = -Complex.I * (y 1 + (x + 1)⁻¹ * h * (1 + h)⁻¹) from rfl,
            show F_ser 0 (x, y) 1 = -Complex.I * y 1 from rfl, pow_zero, one_mul]
          have hs : ∑ k ∈ Finset.range m, h ^ (k + 1) * F_ser (k + 1) (x, y) 1 =
              -Complex.I * ((x + 1)⁻¹ * h * ∑ k ∈ Finset.range m, (-h) ^ k) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [show F_ser (k + 1) (x, y) 1 = -Complex.I * ((-1 : ℂ) ^ k * (x + 1)⁻¹) from rfl,
              pow_succ', neg_eq_neg_one_mul h, mul_pow]
            ring
          rw [hs]; ring
        have hgeom := inv_one_sub_sub_geom (h := -h) (by simpa [sub_neg_eq_add] using h1p.1) m
        rw [sub_neg_eq_add] at hgeom
        rw [hrew, hgeom, norm_mul, show ‖-Complex.I‖ = 1 by simp, one_mul, norm_mul, norm_mul,
          norm_mul, norm_pow, norm_neg]
        have h1p2 : ‖(1 + h)⁻¹‖ ≤ 2 := h1p.2
        calc ‖(x + 1)⁻¹‖ * ‖h‖ * (‖h‖ ^ m * ‖(1 + h)⁻¹‖) ≤ 2 * ‖h‖ * (‖h‖ ^ m * 2) := by gcongr
          _ = 4 * ‖h‖ ^ (m + 1) := by rw [pow_succ']; ring
  have hNF_of_zero : ∀ F0 : ℂ × (Fin 2 → ℂ) → Fin 2 → ℂ,
      F0 = (fun p ↦ ![p.2 0 + p.2 1 ^ 2, -Complex.I * p.2 1]) →
      ∀ F' : ℕ → ℂ × (Fin 2 → ℂ) → Fin 2 → ℂ, F' 0 = F0 → IsNormalForm X Y F' lam := by
    intro F0 hF0 F' hF'0
    refine ⟨Metric.mem_ball_self one_pos, fun i ↦ ⟨hlam_diff i, hlam_ne i⟩,
      fun _ _ ↦ by ext i; rw [hF'0, hF0]; fin_cases i <;> simp, fun x _ v i ↦ ?_⟩
    let L : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
      ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0,
        (-Complex.I) • ContinuousLinearMap.proj 1]
    have hfd : HasFDerivAt (fun y : Fin 2 → ℂ ↦ F' 0 (x, y)) L 0 := by
      rw [hF'0, hF0, hasFDerivAt_pi]; intro j; fin_cases j
      · convert (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ)
          0).hasFDerivAt.add (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ)
            1).hasFDerivAt (x := (0 : Fin 2 → ℂ))).pow 2) using 1
        · rfl
        · simp
      · simpa [L] using ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ)
          1).hasFDerivAt (x := (0 : Fin 2 → ℂ))).const_mul (-Complex.I)
    rw [hfd.fderiv]; fin_cases i <;> simp [L, lam]
  have hNF := hNF_of_zero _ rfl F_ser rfl
  have hsys : IsSingularlyPerturbedSystem X (Asymptotics.borelDisc 0 (1 / 2)) Y F_an F_ser :=
    ⟨hX_open, Metric.isOpen_ball, Asymptotics.isOpen_borelDisc 0 (1 / 2), hS_cl,
      hFan_diff, hFser_diff, hAsymp⟩
  let H_ext := normalisedHAn F_an lam
  have hH_diff : DifferentiableOn ℂ H_ext
      (D ×ˢ (Metric.ball (0 : ℂ) (1 / 2) ×ˢ Metric.ball (0 : Fin 2 → ℂ) 1)) := by
    let dom := D ×ˢ (Metric.ball (0 : ℂ) (1 / 2) ×ˢ Metric.ball (0 : Fin 2 → ℂ) 1)
    have hx_inv := hxinv_diff.comp (differentiableOn_fst (s := dom)) fun _ hp ↦ hDX hp.1
    have h_snd : Differentiable ℂ (fun p : ℂ × ℂ × (Fin 2 → ℂ) ↦ p.2) := differentiable_snd
    have hℏ : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin 2 → ℂ) ↦ p.2.1) dom :=
      (differentiable_fst.comp h_snd).differentiableOn
    have hY_d : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin 2 → ℂ) ↦ p.2.2) dom :=
      (differentiable_snd.comp h_snd).differentiableOn
    have hy0 := (differentiableOn_pi.mp hY_d) 0
    have hy1 := (differentiableOn_pi.mp hY_d) 1
    have h1m := ((differentiableOn_const 1).sub hℏ).inv fun (p : ℂ × ℂ × (Fin 2 → ℂ)) hp ↦
      (norm_one_sub_ge_of_half (by simpa [Metric.mem_ball, dist_zero_right] using hp.2.1)).1
    have h1p := ((differentiableOn_const 1).add hℏ).inv fun (p : ℂ × ℂ × (Fin 2 → ℂ)) hp ↦ by
      have hh : ‖-p.2.1‖ < 1 / 2 := by
        rw [norm_neg]; simpa [Metric.mem_ball, dist_zero_right] using hp.2.1
      simpa [sub_neg_eq_add] using (norm_one_sub_ge_of_half hh).1
    rw [show H_ext = fun p i ↦ (lam i p.1)⁻¹ * F_an p i from
      funext fun p ↦ funext fun i ↦ normalisedHAn_apply F_an lam p i]
    refine differentiableOn_pi.mpr fun i ↦
      (((hlam_diff i).comp (differentiableOn_fst (s := dom)) fun _ hp ↦ hDX hp.1).inv
        fun _ hp ↦ hlam_ne i _ (hDX hp.1)).mul ?_
    fin_cases i
    · exact (hy0.add (hy1.pow 2)).add ((hx_inv.mul hℏ).mul h1m)
    · exact (hy1.add ((hx_inv.mul hℏ).mul h1p)).const_mul (-Complex.I)
  have hH_bd : ∀ p ∈ D ×ˢ (Metric.ball (0 : ℂ) (1 / 2) ×ˢ Metric.ball (0 : Fin 2 → ℂ) 1),
      ‖H_ext p‖ ≤ 4 := fun p hp ↦ by
    have hx_bd := (norm_inv_add_one_le (c := -(1 / 4 : ℝ)) (by norm_num) hp.1).1
    have hh_lt : ‖p.2.1‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hp.2.1
    have hy_lt : ‖p.2.2‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hp.2.2
    have hy0_le : ‖p.2.2 0‖ ≤ 1 := ((norm_le_pi_norm p.2.2 0).trans_lt hy_lt).le
    have hy1_le : ‖p.2.2 1‖ ≤ 1 := ((norm_le_pi_norm p.2.2 1).trans_lt hy_lt).le
    have h1m := (norm_one_sub_ge_of_half hh_lt).2
    have h1p := (norm_one_sub_ge_of_half (h := -p.2.1) (by simpa [norm_neg] using hh_lt)).2
    rw [sub_neg_eq_add] at h1p
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_; fin_cases i
    · have h0 : H_ext p 0 = p.2.2 0 + p.2.2 1 ^ 2 + (p.1 + 1)⁻¹ * p.2.1 * (1 - p.2.1)⁻¹ := by
        simp [H_ext, normalisedHAn_apply, F_an, lam]
      rw [show (H_ext p ((fun i ↦ i) ⟨0, by decide⟩)) = H_ext p 0 from rfl, h0]
      calc ‖p.2.2 0 + p.2.2 1 ^ 2 + (p.1 + 1)⁻¹ * p.2.1 * (1 - p.2.1)⁻¹‖
          ≤ ‖p.2.2 0‖ + ‖p.2.2 1‖ ^ 2 + ‖(p.1 + 1)⁻¹‖ * ‖p.2.1‖ * ‖(1 - p.2.1)⁻¹‖ :=
            (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans_eq (by rw [norm_pow]))
              (by rw [norm_mul, norm_mul]))
        _ ≤ 1 + 1 ^ 2 + 2 * (1 / 2) * 2 := by gcongr
        _ = 4 := by norm_num
    · have h1 : H_ext p 1 = p.2.2 1 + (p.1 + 1)⁻¹ * p.2.1 * (1 + p.2.1)⁻¹ := by
        dsimp only [H_ext]; rw [normalisedHAn_apply]
        dsimp only [F_an, lam, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero), one_mul]
      rw [show (H_ext p ((fun i ↦ i) ⟨1, by decide⟩)) = H_ext p 1 from rfl, h1]
      calc ‖p.2.2 1 + (p.1 + 1)⁻¹ * p.2.1 * (1 + p.2.1)⁻¹‖
          ≤ ‖p.2.2 1‖ + ‖(p.1 + 1)⁻¹‖ * ‖p.2.1‖ * ‖(1 + p.2.1)⁻¹‖ :=
            (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])
        _ ≤ 1 + 2 * (1 / 2) * 2 := by gcongr
        _ ≤ 4 := by norm_num
  have hflow : ∀ x ∈ U, ∀ i : Fin 2, ∃ γ : ℂ → ℂ, γ 0 = x ∧
      ∀ u ∈ Metric.ball (0 : ℂ) (1 / 4), γ u ∈ D ∧ HasDerivAt γ (lam i (γ u))⁻¹ u := by
    intro x hx i; fin_cases i
    · refine ⟨fun u ↦ x + u, by simp, fun u hu ↦ ?_⟩
      have hu_lt : ‖u‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hu
      have hre : -(1 / 4 : ℝ) < (x + u).re := by
        simp only [Complex.add_re]; linarith [hx.1,
          (abs_lt.mp ((Complex.abs_re_le_norm u).trans_lt hu_lt)).1]
      exact ⟨hre, by simpa [lam] using (hasDerivAt_id u).const_add x⟩
    · refine ⟨fun u ↦ x + Complex.I * u, by simp, fun u hu ↦ ?_⟩
      have hu_lt : ‖u‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hu
      have hre : -(1 / 4 : ℝ) < (x + Complex.I * u).re := by
        have h1 : |(Complex.I * u).re| < 1 / 4 :=
          (Complex.abs_re_le_norm _).trans_lt (by simpa using hu_lt)
        simp only [Complex.add_re]; linarith [hx.1, (abs_lt.mp h1).1]
      have hinvI : (-Complex.I)⁻¹ = Complex.I := by rw [inv_neg, Complex.inv_I, neg_neg]
      exact ⟨hre, by simpa [lam, hinvI] using ((hasDerivAt_id u).const_mul Complex.I).const_add x⟩
  obtain ⟨f_hat, hf_sol, _, _, hf_borel, r₀, hr₀, hr₀_lt, f, hf_diff, hf_Y, hf_ode, _⟩ :=
    proposition2_complex_flow_criterion hX_open hD_open Metric.isOpen_ball hDX hUD
      (by norm_num) (by norm_num) one_pos Subset.rfl hsys hNF hU_common (by norm_num)
      hH_diff hH_bd (fun _ _ ↦ rfl) (by norm_num) hflow
  -- Polynomial witness
  have hFan_poly_diff : DifferentiableOn ℂ F_an_poly
      (X ×ˢ (Asymptotics.borelDisc 0 (1 / 2) ×ˢ Y)) := by
    refine differentiableOn_pi.mpr fun i ↦ ?_; fin_cases i <;> dsimp [F_an_poly] <;> fun_prop
  have hFser_poly_diff : ∀ k, DifferentiableOn ℂ (F_ser_poly k) (X ×ˢ Y) := fun k ↦ by
    refine differentiableOn_pi.mpr fun i ↦ ?_
    rcases k with _ | _ | _ <;> fin_cases i <;> dsimp [F_ser_poly] <;> fun_prop
  have hAsymp_poly : HasLocallyUniformAsymptoticExpansion X (Asymptotics.borelDisc 0 (1 / 2)) Y
      F_an_poly F_ser_poly := by
    intro x₀ hx₀ y₀ hy₀
    refine ⟨X, Y, hX_open, Metric.isOpen_ball, Subset.rfl, Subset.rfl, hx₀, hy₀, fun n ↦
      ⟨4, by norm_num, 1 / 2, by norm_num, fun x _ y hy h hh _ ↦ ?_⟩⟩
    have hh_lt : ‖h‖ < 1 / 2 := Asymptotics.norm_lt_of_mem_borelDisc (by norm_num) hh.1
    have hy_lt : ‖y‖ < 1 := by simpa [Y, Metric.mem_ball, dist_zero_right] using hy
    have hy0_le : ‖y 0‖ ≤ 1 := ((norm_le_pi_norm y 0).trans_lt hy_lt).le
    have hy1_le : ‖y 1‖ ≤ 1 := ((norm_le_pi_norm y 1).trans_lt hy_lt).le
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    rcases n with _ | _ | m
    · simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one]
      fin_cases i
      · change ‖y 0 + y 1 ^ 2 + h‖ ≤ 4
        have htri : ‖y 0 + y 1 ^ 2 + h‖ ≤ ‖y 0‖ + ‖y 1‖ ^ 2 + ‖h‖ := by
          calc ‖y 0 + y 1 ^ 2 + h‖ ≤ ‖y 0 + y 1 ^ 2‖ + ‖h‖ := norm_add_le _ _
            _ ≤ ‖y 0‖ + ‖y 1 ^ 2‖ + ‖h‖ := add_le_add (norm_add_le _ _) le_rfl
            _ = ‖y 0‖ + ‖y 1‖ ^ 2 + ‖h‖ := by rw [norm_pow]
        calc ‖y 0 + y 1 ^ 2 + h‖ ≤ ‖y 0‖ + ‖y 1‖ ^ 2 + ‖h‖ := htri
          _ ≤ 1 + 1 ^ 2 + 1 / 2 := by gcongr
          _ ≤ 4 := by norm_num
      · change ‖-Complex.I * (y 1 + h)‖ ≤ 4
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
        calc ‖y 1 + h‖ ≤ ‖y 1‖ + ‖h‖ := norm_add_le _ _
          _ ≤ 1 + 1 / 2 := by gcongr
          _ ≤ 4 := by norm_num
    · have hdiff : (F_an_poly (x, h, y) - ∑ k ∈ Finset.range 1, h ^ k • F_ser_poly k (x, y)) i =
          h * F_ser_poly 1 (x, y) i := by
        rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_range_one, pow_zero, one_smul]
        fin_cases i
        · simp [F_an_poly, F_ser_poly]
        · simp [F_an_poly, F_ser_poly]; ring
      rw [hdiff, norm_mul, pow_one, mul_comm 4 ‖h‖]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      fin_cases i
      · change ‖F_ser_poly 1 (x, y) 0‖ ≤ 4; simp [F_ser_poly]
      · change ‖F_ser_poly 1 (x, y) 1‖ ≤ 4; simp [F_ser_poly]
    · have hz : ∑ k ∈ Finset.range m, h ^ (k + 2) • F_ser_poly (k + 2) (x, y) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [F_ser_poly]
      have hzero : F_an_poly (x, h, y) - ∑ k ∈ Finset.range (m + 2), h ^ k • F_ser_poly k (x, y) =
          0 := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ', hz]
        ext j; fin_cases j <;> simp [F_an_poly, F_ser_poly] <;> ring
      rw [hzero, Pi.zero_apply, norm_zero]; positivity
  have hsys_poly : IsSingularlyPerturbedSystem X (Asymptotics.borelDisc 0 (1 / 2)) Y
      F_an_poly F_ser_poly :=
    ⟨hX_open, Metric.isOpen_ball, Asymptotics.isOpen_borelDisc 0 (1 / 2), hS_cl,
      hFan_poly_diff, hFser_poly_diff, hAsymp_poly⟩
  have hVa_poly : ∃ B_va > (0 : ℝ), ∀ x ∈ U, ∀ i : Fin 2,
      ‖(lam i x)⁻¹ * deriv (fun u ↦ normalFormOrderOneCoeff F_ser_poly lam u i) x‖ ≤ B_va := by
    refine ⟨1, one_pos, fun x _ i ↦ ?_⟩
    have hconst : (fun u ↦ normalFormOrderOneCoeff F_ser_poly lam u i) =
        fun _ ↦ -(lam i x)⁻¹ * F_ser_poly 1 (x, 0) i := by
      ext u; fin_cases i <;> simp [normalFormOrderOneCoeff_apply, F_ser_poly, lam]
    rw [hconst, deriv_const, mul_zero, norm_zero]; norm_num
  let α₀ : Fin 2 → ℕ := ![0, 0]; let α₁ : Fin 2 → ℕ := ![1, 0]
  let α₂ : Fin 2 → ℕ := ![0, 1]; let α₃ : Fin 2 → ℕ := ![0, 2]
  let S_m : Finset (Fin 2 → ℕ) := {α₀, α₁, α₂, α₃}
  let H_coeff : ℕ → (Fin 2 → ℕ) → ℂ → Fin 2 → ℂ := fun k α _ ↦
    if k = 0 then if α = α₁ then ![1, 0] else if α = α₂ then ![0, 1] else if α =
      α₃ then ![1, 0] else 0
    else if k = 1 ∧ α = α₀ then ![1, 1] else 0
  have hcoeff_diff : ∀ k ∈ Finset.range 2, ∀ α ∈ S_m, DifferentiableOn ℂ (H_coeff k α) U :=
    fun _ _ _ _ ↦ differentiableOn_const _
  have hcoeff_bd : ∃ B_H > (0 : ℝ), ∀ k ∈ Finset.range 2, ∀ α ∈ S_m, ∀ x ∈ U,
      ‖H_coeff k α x‖ ≤ B_H := ⟨2, by norm_num, fun k _ α _ _ _ ↦ by
    dsimp only [H_coeff]; split_ifs <;>
      exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j ↦ by fin_cases j <;> norm_num⟩
  have hH_poly : ∀ x ∈ U, ∀ ℏ ∈ Asymptotics.borelDisc 0 (1 / 2), ∀ y ∈ Y,
      normalisedHAn F_an_poly lam (x, ℏ, y) = ∑ k ∈ Finset.range 2, ∑ α ∈ S_m,
        (ℏ ^ k * ∏ i : Fin 2, y i ^ α i) • H_coeff k α x := fun x _ ℏ _ y _ ↦ by
    have hne1 : α₁ ≠ α₀ := fun h ↦ by have := congrFun h 0; simp [α₁, α₀] at this
    have hne20 : α₂ ≠ α₀ := fun h ↦ by have := congrFun h 1; simp [α₂, α₀] at this
    have hne21 : α₂ ≠ α₁ := fun h ↦ by have := congrFun h 0; simp [α₂, α₁] at this
    have hne30 : α₃ ≠ α₀ := fun h ↦ by have := congrFun h 1; simp [α₃, α₀] at this
    have hne31 : α₃ ≠ α₁ := fun h ↦ by have := congrFun h 0; simp [α₃, α₁] at this
    have hne32 : α₃ ≠ α₂ := fun h ↦ by have := congrFun h 1; simp [α₃, α₂] at this
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [S_m, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hne1.symm,
      hne20.symm, hne21.symm, hne30.symm, hne31.symm, hne32.symm, Finset.sum_singleton,
      or_self, not_false_eq_true]
    ext j; fin_cases j
    · simp [H_coeff, α₀, α₁, α₂, α₃, hne1, hne20, hne21, hne30, hne31, hne32,
        normalisedHAn_apply, F_an_poly, lam, Fin.prod_univ_two]
    · rw [show (normalisedHAn F_an_poly lam (x, ℏ, y) ((fun i ↦ i) ⟨1, by decide⟩)) =
          (lam 1 x)⁻¹ * F_an_poly (x, ℏ, y) 1 from normalisedHAn_apply F_an_poly lam _ 1]
      dsimp only [F_an_poly, lam, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero), one_mul]
      simp [H_coeff, α₀, α₁, α₂, α₃, hne1, hne20, hne21, hne30, hne31, hne32,
        Fin.prod_univ_two]
  obtain ⟨f_hat_p, hf_sol_p, _, _, hf_borel_p, r₀_p, hr₀_p, hr₀_p_lt, f_p, hf_diff_p, hf_Y_p,
      hf_ode_p, _⟩ :=
    proposition2_polynomial_criterion hX_open Metric.isOpen_ball (by norm_num) one_pos Subset.rfl
      hsys_poly (hNF_of_zero _ rfl F_ser_poly rfl) hU_common hVa_poly 1 S_m H_coeff hcoeff_diff
      hcoeff_bd hH_poly
  exact ⟨hU_ne, hY_ne, hnonpoly,
    ⟨f_hat, hf_sol, hf_borel, r₀, hr₀, hr₀_lt, f, hf_diff, hf_Y, hf_ode⟩,
    ⟨f_hat_p, hf_sol_p, hf_borel_p, r₀_p, hr₀_p, hr₀_p_lt, f_p, hf_diff_p, hf_Y_p, hf_ode_p⟩⟩

end Witness

end Papers.arxiv_2201_04526
