module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lassi Paunonen, Jukka-Pekka Humaloja, "On
   Robust Regulation of PDEs: from Abstract Methods to PDE Controllers", arXiv:2203.09871 (v2),
   https://arxiv.org/abs/2203.09871v2, DOI: https://doi.org/10.1109/CDC51059.2022.9993119.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09871.FeedbackOutputKernel

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Derived Output-Injection Regularity and Transfer Function on `FeedbackStabilizable`

Derives the output-injection observation/input-to-state regularity properties, resolvent
$\Lambda$-extension limit, and stabilized transfer function $P_L(\lambda)$ directly from the bare
`FeedbackStabilizable` hypotheses (`Assumption 2.1` and `Remark 2.2`):
- `FeedbackStabilizable.outputInjection_weak_unique`: uniqueness of weak solutions of
  $\dot{d} = (A + L C_\Lambda) d$.
- `FeedbackStabilizable.outputInjection_obsLambda_tendsto`: $\Lambda$-extension limit
  $r C_\Lambda R(r, A_L) x \to C_\Lambda x$ for $x \in D(C_\Lambda)$.
- `FeedbackStabilizable.transferFunPL` with `transferFunPL_spec`, `transferFunPL_tendsto`,
  and `transferFunPL_bound_atTop`.
- `FeedbackStabilizable.outputInjection_unforced_obs_l2`,
  `FeedbackStabilizable.outputInjection_stateInput_obs_l2`, and
  `FeedbackStabilizable.outputInjectionInputMap` with all admissibility and weak-PDE properties.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace NNReal ENNReal Topology

namespace Papers.arxiv_2203_09871

section GeneralHelpers

private theorem ofReal_smul_eq'' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℝ) (x : E) : (c : ℂ) • x = c • x :=
  algebraMap_smul ℂ c x

private theorem duhamelIntegral_zero_fun' {Z : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℂ Z] (S : TauCeti.Semigroups.StronglyContinuousSemigroup Z)
    (hS : S.IsComplexLinear) (t : ℝ) :
    duhamelIntegral S (fun _ ↦ (0 : Z)) t = 0 := by
  simpa only [zero_smul] using duhamelIntegral_smul S hS t 0 (fun _ ↦ (0 : Z))

private theorem linearPMap_apply_eq' {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {S T : X →ₗ.[ℂ] X} (hST : S = T) (x : S.domain) (y : T.domain) (hxy : (x : X) = (y : X)) :
    S x = T y := by
  subst hST
  exact congrArg S (Subtype.ext hxy)

private theorem uniform_bound_atTop_of_tendsto {U Y : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (f : ℝ → U →L[ℂ] Y) (L_lim : U →L[ℂ] Y)
    (htend : ∀ u : U, Tendsto (fun r : ℝ ↦ f r u) atTop (nhds (L_lim u))) :
    ∃ R0 M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, R0 ≤ r → ‖f r‖ ≤ M := by
  by_contra h
  push Not at h
  have hseq : ∀ n : ℕ, ∃ r : ℝ, (n : ℝ) ≤ r ∧ (n : ℝ) < ‖f r‖ := fun n ↦
    h (n : ℝ) (n : ℝ) (Nat.cast_nonneg n)
  choose r hr_ge hr_gt using hseq
  have hr_top : Tendsto r atTop atTop :=
    tendsto_atTop_mono hr_ge tendsto_natCast_atTop_atTop
  have hpt_bd : ∀ u : U, ∃ C : ℝ, ∀ n : ℕ, ‖f (r n) u‖ ≤ C := by
    intro u
    have hu : Tendsto (fun n : ℕ ↦ f (r n) u) atTop (nhds (L_lim u)) :=
      (htend u).comp hr_top
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hu) 1 zero_lt_one
    let S : Finset ℕ := Finset.range (N + 1)
    let M0 : ℝ := S.sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ fun n ↦ ‖f (r n) u‖
    refine ⟨max M0 (‖L_lim u‖ + 1), fun n ↦ ?_⟩
    by_cases hn : n ≤ N
    · exact (Finset.le_sup' (fun k ↦ ‖f (r k) u‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_left _ _)
    · have hge : N ≤ n := le_of_not_ge hn
      have hd := hN n hge
      rw [dist_eq_norm] at hd
      have htri := norm_sub_norm_le (f (r n) u) (L_lim u)
      exact (by linarith : ‖f (r n) u‖ ≤ ‖L_lim u‖ + 1).trans (le_max_right _ _)
  obtain ⟨C', hC'⟩ := banach_steinhaus (g := fun n : ℕ ↦ f (r n)) hpt_bd
  obtain ⟨N, hN⟩ := exists_nat_gt C'
  linarith [hC' N, hr_gt N]

end GeneralHelpers

namespace FeedbackStabilizable

variable {X U Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  {sys : RegularLinearSystem X U Y} (stab : FeedbackStabilizable sys)

/-! ### 1. Uniqueness of Weak Output-Injection Solutions -/

/-- **Uniqueness of weak solutions of $\dot{d} = (A + L C_\Lambda) d$**: any continuous curve $d$
on $[0, \infty)$ with $d(0) = d_0$ and $L^2_{\mathrm{loc}}$ observation $\Delta y = C_\Lambda d$
a.e. satisfying $\langle d(t) - d_0, \phi \rangle = \int_0^t (\langle d(s), A^* \phi \rangle +
\langle L \Delta y(s), \phi \rangle)\,ds$ for all $\phi \in D(A^*)$ coincides with $T_L(t) d_0$. -/
theorem outputInjection_weak_unique {d0 : X} {d : ℝ → X} {dy : ℝ → Y}
    (hd_cont : ContinuousOn d (Ici 0)) (hd0 : d 0 = d0) (hdy_l2 : MemL2Loc dy)
    (hdy_ae : ∀ᵐ s ∂(volume.restrict (Ioi 0)),
      ∃ hx : d s ∈ sys.obsLambda.domain, dy s = sys.obsLambda ⟨d s, hx⟩)
    (hweak : ∀ (t : ℝ) (phi : sys.generator.adjoint.domain), 0 ≤ t →
      ⟪d t - d0, (phi : X)⟫_ℂ =
        ∫ s in Ioc 0 t, (⟪d s, sys.generator.adjoint phi⟫_ℂ + ⟪stab.L (dy s), (phi : X)⟫_ℂ)) :
    ∀ {t : ℝ}, 0 ≤ t → d t = stab.outputInjectionSemigroup.realOperator t d0 := by
  have hf_L : MemL2Loc (fun s ↦ stab.L (dy s)) := hdy_l2.comp_clm stab.L
  have hd_duh : ∀ {s : ℝ}, 0 ≤ s →
      d s = sys.semigroup.realOperator s d0 +
        ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (stab.L (dy r)) := fun {s} hs ↦
    weak_solution_eq_duhamel sys.semigroup sys.isComplexLinear hd_cont hd0 hf_L hweak hs
  have hTL_weak : ∀ (t : ℝ) (psi : stab.outputInjectionGenerator.adjoint.domain), 0 ≤ t →
      ⟪d t - d0, (psi : X)⟫_ℂ =
        ∫ s in Ioc 0 t,
          (⟪d s, stab.outputInjectionGenerator.adjoint psi⟫_ℂ + ⟪(0 : X), (psi : X)⟫_ℂ) := by
    intro t psi ht
    obtain ⟨hDA, hgenA⟩ :=
      integral_mem_domain_of_weak (z0 := d0) sys.semigroup sys.isComplexLinear hd_cont hf_L
        hweak ht
    have hDA' : (∫ s in Ioc 0 t, d s) ∈ sys.generator.domain := hDA
    have hgenA' : sys.generator ⟨∫ s in Ioc 0 t, d s, hDA'⟩ =
        d t - d0 - ∫ s in Ioc 0 t, stab.L (dy s) := hgenA
    have hDC : (∫ s in Ioc 0 t, d s) ∈ sys.obsLambda.domain := sys.domain_le_obsLambda hDA'
    have hd_mild_eq : ∀ {s : ℝ}, 0 ≤ s →
        d s = sys.semigroup.realOperator s d0 +
          sys.controlChannel.inputMap s (fun _ ↦ (0 : U)) +
          ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (stab.L (dy r)) := fun {s} hs ↦ by
      rw [sys.controlChannel.inputMap_zero_fun, add_zero]
      exact hd_duh hs
    have hcongr_int : (∫ s in Ioc 0 t,
          (sys.semigroup.realOperator s d0 + sys.controlChannel.inputMap s (fun _ ↦ (0 : U)) +
            ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (stab.L (dy r)))) =
        ∫ s in Ioc 0 t, d s :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ (hd_mild_eq hs.1.le).symm
    have hDC' : (∫ s in Ioc 0 t,
        (sys.semigroup.realOperator s d0 + sys.controlChannel.inputMap s (fun _ ↦ (0 : U)) +
          ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (stab.L (dy r)))) ∈
        sys.obsLambda.domain := by
      rwa [hcongr_int]
    have hobs_int := sys.traj_obs_integral ht MemL2Loc.zero hf_L hdy_l2
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi, hdy_ae] with s hs_pos ⟨hx, hdys⟩
        have hms := hd_mild_eq hs_pos.le
        have hx' : (sys.semigroup.realOperator s d0 +
            sys.controlChannel.inputMap s (fun _ ↦ (0 : U)) +
            ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (stab.L (dy r))) ∈
            sys.obsLambda.domain := hms ▸ hx
        refine ⟨hx', ?_⟩
        simp only [map_zero, add_zero]
        exact hdys.trans (congrArg sys.obsLambda (Subtype.ext hms)))
      hDC'
    simp only [integral_zero, map_zero, add_zero] at hobs_int
    have hCD_eq : sys.obsLambda ⟨∫ s in Ioc 0 t, d s, hDC⟩ = ∫ s in Ioc 0 t, dy s :=
      (congrArg sys.obsLambda (Subtype.ext hcongr_int.symm)).trans hobs_int
    obtain ⟨hDAL, hgenAL⟩ := stab.outputInjection_generator_apply ⟨∫ s in Ioc 0 t, d s, hDA'⟩
    have hAL_val : stab.outputInjectionGenerator ⟨∫ s in Ioc 0 t, d s, hDAL⟩ = d t - d0 := by
      change stab.outputInjectionSemigroup.complexGenerator stab.outputInjection_isComplexLinear
          ⟨∫ s in Ioc 0 t, d s, hDAL⟩ = d t - d0
      rw [hgenAL]
      change sys.generator ⟨∫ s in Ioc 0 t, d s, hDA'⟩ +
          stab.L (sys.obsLambda ⟨∫ s in Ioc 0 t, d s, hDC⟩) = d t - d0
      rw [hgenA', hCD_eq, ← stab.L.integral_comp_comm (hdy_l2.integrableOn ht)]
      abel
    have hdense_AL : Dense (stab.outputInjectionGenerator.domain : Set X) := by
      rw [stab.outputInjectionGenerator_def,
        stab.outputInjectionSemigroup.complexGenerator_domain]
      exact stab.outputInjectionSemigroup.dense_complexDomain stab.outputInjection_isComplexLinear
    have hadj := congrArg (starRingEnd ℂ)
      (LinearPMap.adjoint_isFormalAdjoint hdense_AL psi ⟨∫ s in Ioc 0 t, d s, hDAL⟩)
    simp only [inner_conj_symm] at hadj
    rw [← hAL_val, ← hadj]
    have hint_d : IntegrableOn d (Ioc 0 t) volume :=
      ((hd_cont.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    simp only [inner_zero_left, add_zero]
    exact inner_integral_left hint_d _
  intro t ht
  have hduh_L := weak_solution_eq_duhamel stab.outputInjectionSemigroup
    stab.outputInjection_isComplexLinear hd_cont hd0 MemL2Loc.zero hTL_weak ht
  simpa only [duhamelIntegral_zero_fun' _ stab.outputInjection_isComplexLinear, add_zero]
    using hduh_L

/-! ### 2. $\Lambda$-Extension Limit and Transfer Function $P_L(\lambda)$ -/

private theorem exists_real_large_resolvent_inter :
    ∃ r0 : ℝ, 0 < r0 ∧
      (∀ r : ℝ, r0 ≤ r →
        (r : ℂ) ∈ LinearPMap.resolventSet sys.generator ∧
        (r : ℂ) ∈ LinearPMap.resolventSet stab.outputInjectionGenerator ∧
        ‖sys.obsResolvent (r : ℂ) ∘L stab.L‖ ≤ 1 / 2) := by
  obtain ⟨ω0, C_res, hC_nn, hA_bd⟩ := sys.obsResolvent_norm_le_div_sqrt
  obtain ⟨ωL, _, hbL⟩ := stab.outputInjectionSemigroup.existsGrowthBound
  let r_obs : ℝ := (2 * C_res * ‖stab.L‖ + 1) ^ 2
  let r0 : ℝ := max (max (max (2 * ω0 + 1) 1) (max ωL 0 + 1)) r_obs
  refine ⟨r0, lt_of_lt_of_le zero_lt_one
    ((le_max_right (2 * ω0 + 1) 1).trans ((le_max_left _ _).trans (le_max_left _ _))), ?_⟩
  intro r hr
  have hrA : (r : ℂ) ∈ LinearPMap.resolventSet sys.generator :=
    (hA_bd r ((le_max_left _ _).trans ((le_max_left _ _).trans hr))).1
  have hr_bd := (hA_bd r ((le_max_left _ _).trans ((le_max_left _ _).trans hr))).2
  have hωL_lt : ωL < ((r : ℂ)).re := by
    have h1 : max ωL 0 + 1 ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
    simp only [Complex.ofReal_re]
    linarith [le_max_left ωL 0]
  have hrAL : (r : ℂ) ∈ LinearPMap.resolventSet stab.outputInjectionGenerator := by
    rw [stab.outputInjectionGenerator_def]
    exact stab.outputInjectionSemigroup.mem_resolventSet_complexGenerator
      stab.outputInjection_isComplexLinear hbL hωL_lt
  have hr_robs : r_obs ≤ r := (le_max_right _ _).trans hr
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr_robs
  have hsqrt_ge : 2 * C_res * ‖stab.L‖ + 1 ≤ Real.sqrt r := by
    have h1 := Real.sqrt_le_sqrt hr_robs
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hop : ‖sys.obsResolvent (r : ℂ) ∘L stab.L‖ ≤ 1 / 2 := by
    calc ‖sys.obsResolvent (r : ℂ) ∘L stab.L‖
        ≤ ‖sys.obsResolvent (r : ℂ)‖ * ‖stab.L‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (C_res / Real.sqrt r) * ‖stab.L‖ :=
            mul_le_mul_of_nonneg_right hr_bd (norm_nonneg _)
      _ = (C_res * ‖stab.L‖) / Real.sqrt r := by ring
      _ ≤ (C_res * ‖stab.L‖) / (2 * C_res * ‖stab.L‖ + 1) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_ge
      _ ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
  exact ⟨hrA, hrAL, hop⟩

private theorem one_sub_comp_norm_inv_bound {T : Y →L[ℂ] Y} (hT : ‖T‖ ≤ 1 / 2) :
    ∃ inv : Y →L[ℂ] Y,
      (∀ y : Y, inv y - T (inv y) = y) ∧
      (∀ y : Y, inv (y - T y) = y) ∧
      ‖inv‖ ≤ 2 := by
  have hT_lt : ‖T‖ < 1 := lt_of_le_of_lt hT (by norm_num)
  have hu : IsUnit (1 - T) := IsUnit.one_sub_of_norm_lt_one (x := T) hT_lt
  let inv : Y →L[ℂ] Y := (hu.unit⁻¹ : (Y →L[ℂ] Y)ˣ).val
  have hleft : inv ∘L (1 - T) = 1 := Units.inv_mul hu.unit
  have hright : (1 - T) ∘L inv = 1 := Units.mul_inv hu.unit
  refine ⟨inv, ?_, ?_, ?_⟩
  · intro y
    have h := congrArg (fun op : Y →L[ℂ] Y ↦ op y) hright
    simpa only [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self] using h
  · intro y
    have h := congrArg (fun op : Y →L[ℂ] Y ↦ op y) hleft
    simpa only [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self] using h
  · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y ↦ ?_
    have hy : inv y - T (inv y) = y := by
      have h := congrArg (fun op : Y →L[ℂ] Y ↦ op y) hright
      simpa only [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self] using h
    have hnorm : ‖inv y‖ - ‖T (inv y)‖ ≤ ‖y‖ := by
      conv_rhs => rw [← hy]
      exact norm_sub_norm_le _ _
    have hT_op : ‖T (inv y)‖ ≤ (1 / 2) * ‖inv y‖ :=
      (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
    linarith

/-- $\Lambda$-extension limit $\lim_{r \to +\infty} C_\Lambda (r R(r, A_L) x) = C_\Lambda x$ for
every $x \in D(C_\Lambda)$. -/
theorem outputInjection_obsLambda_tendsto (x : sys.obsLambda.domain) {ε : ℝ} (hε : 0 < ε) :
    ∃ R0 : ℝ, ∀ r : ℝ, R0 ≤ r →
      ∀ hr : (r : ℂ) ∈ LinearPMap.resolventSet stab.outputInjectionGenerator,
        ‖sys.obsLambda ⟨(r : ℂ) •
            LinearPMap.resolvent stab.outputInjectionGenerator (r : ℂ) (x : X),
            sys.obsLambda.domain.smul_mem _ (stab.outputInjection_domain_le_obsLambda
              (LinearPMap.resolvent_mem_domain hr (x : X)))⟩ -
          sys.obsLambda x‖ < ε := by
  obtain ⟨r0, _, hr0_spec⟩ := stab.exists_real_large_resolvent_inter
  have hlim_A : Tendsto (fun r : ℝ ↦
      sys.obsResolvent (r : ℂ) ((r : ℂ) • (x : X)) - sys.obsLambda x) atTop (nhds 0) := by
    have h := (sys.obsLambda_tendsto x).sub (tendsto_const_nhds (x := (sys.obsLambda x : Y)))
    simpa only [sub_self] using h
  obtain ⟨R1, hR1⟩ := (Metric.tendsto_atTop.mp hlim_A) (ε / 4) (by positivity)
  have hlim_op := sys.tendsto_norm_obsResolvent_atTop
  obtain ⟨R2, hR2⟩ := (Metric.tendsto_atTop.mp hlim_op)
    (ε / (4 * (‖stab.L (sys.obsLambda x)‖ + 1))) (by positivity)
  refine ⟨max r0 (max R1 R2), fun r hr hrAL ↦ ?_⟩
  have hrA := (hr0_spec r ((le_max_left _ _).trans hr)).1
  have hop := (hr0_spec r ((le_max_left _ _).trans hr)).2.2
  obtain ⟨inv, hinv_r, hinv_l, hinv_bd⟩ := one_sub_comp_norm_inv_bound hop
  let z : X := LinearPMap.resolvent stab.outputInjectionGenerator (r : ℂ) (x : X)
  have hzL : z ∈ stab.outputInjectionGenerator.domain :=
    LinearPMap.resolvent_mem_domain hrAL (x : X)
  have hzA : z ∈ sys.generator.domain := stab.outputInjection_domain_le_generator hzL
  have hzC : z ∈ sys.obsLambda.domain := sys.domain_le_obsLambda hzA
  obtain ⟨hzL', hAL_eq⟩ := stab.outputInjection_generator_apply ⟨z, hzA⟩
  have hgenL : stab.outputInjectionSemigroup.complexGenerator stab.outputInjection_isComplexLinear
      ⟨z, hzL'⟩ = stab.outputInjectionGenerator ⟨z, hzL⟩ :=
    linearPMap_apply_eq' stab.outputInjectionGenerator_def.symm ⟨z, hzL'⟩ ⟨z, hzL⟩ rfl
  have hres_AL : (r : ℂ) • z - stab.outputInjectionGenerator ⟨z, hzL⟩ = (x : X) := by
    rw [LinearPMap.apply_resolvent hrAL (x : X)]
    abel
  have hres_A : (r : ℂ) • z - sys.generator ⟨z, hzA⟩ =
      (x : X) + stab.L (sys.obsLambda ⟨z, hzC⟩) := by
    have hdiff : stab.outputInjectionGenerator ⟨z, hzL⟩ =
        sys.generator ⟨z, hzA⟩ + stab.L (sys.obsLambda ⟨z, hzC⟩) := by
      rw [← hgenL, hAL_eq]
    rw [← hres_AL, hdiff]
    abel
  have hz_eq : z = LinearPMap.resolvent sys.generator (r : ℂ)
      ((x : X) + stab.L (sys.obsLambda ⟨z, hzC⟩)) := by
    rw [← hres_A]
    exact (LinearPMap.resolvent_smul_sub_apply hrA ⟨z, hzA⟩).symm
  have hr_z_eq : (r : ℂ) • z = LinearPMap.resolvent sys.generator (r : ℂ)
      ((r : ℂ) • (x : X) + stab.L (sys.obsLambda ⟨(r : ℂ) • z,
        sys.obsLambda.domain.smul_mem _ hzC⟩)) := by
    calc (r : ℂ) • z
        = LinearPMap.resolvent sys.generator (r : ℂ)
            ((r : ℂ) • ((x : X) + stab.L (sys.obsLambda ⟨z, hzC⟩))) := by
              conv_lhs => rw [hz_eq, ← map_smul]
      _ = LinearPMap.resolvent sys.generator (r : ℂ)
            ((r : ℂ) • (x : X) +
              stab.L (sys.obsLambda ⟨(r : ℂ) • z, sys.obsLambda.domain.smul_mem _ hzC⟩)) := by
              congr 1
              have hsub : (⟨(r : ℂ) • z, sys.obsLambda.domain.smul_mem _ hzC⟩ :
                  sys.obsLambda.domain) = (r : ℂ) • ⟨z, hzC⟩ := rfl
              rw [hsub, sys.obsLambda.map_smul, map_smul, smul_add]
  let w_r : Y := sys.obsLambda ⟨(r : ℂ) • z,
    sys.obsLambda.domain.smul_mem _ (stab.outputInjection_domain_le_obsLambda hzL)⟩
  have hw_eq : w_r - (sys.obsResolvent (r : ℂ) ∘L stab.L) w_r =
      sys.obsResolvent (r : ℂ) ((r : ℂ) • (x : X)) := by
    have hdom_lhs : (⟨(r : ℂ) • z,
        sys.obsLambda.domain.smul_mem _ (stab.outputInjection_domain_le_obsLambda hzL)⟩ :
        sys.obsLambda.domain) =
        ⟨LinearPMap.resolvent sys.generator (r : ℂ) ((r : ℂ) • (x : X) + stab.L w_r),
          sys.domain_le_obsLambda (LinearPMap.resolvent_mem_domain hrA _)⟩ :=
      Subtype.ext hr_z_eq
    have hw_spec : w_r = sys.obsResolvent (r : ℂ) ((r : ℂ) • (x : X) + stab.L w_r) := by
      have hobs := (sys.obsResolvent_spec hrA ((r : ℂ) • (x : X) + stab.L w_r)).trans
        (congrArg sys.obsLambda (rfl : _ =
          (⟨LinearPMap.resolvent sys.generator (r : ℂ) ((r : ℂ) • (x : X) + stab.L w_r),
            sys.domain_le_obsLambda (LinearPMap.resolvent_mem_domain hrA _)⟩ :
            sys.obsLambda.domain)))
      change sys.obsLambda ⟨(r : ℂ) • z, _⟩ = _
      rw [hdom_lhs, ← hobs]
    conv_lhs => lhs; rw [hw_spec]
    rw [map_add, ContinuousLinearMap.comp_apply]
    abel
  have hw_inv : w_r = inv (sys.obsResolvent (r : ℂ) ((r : ℂ) • (x : X))) := by
    rw [← hw_eq]; exact (hinv_l w_r).symm
  have hdiff_id : w_r - sys.obsLambda x =
      inv ((sys.obsResolvent (r : ℂ) ((r : ℂ) • (x : X)) - sys.obsLambda x) +
        (sys.obsResolvent (r : ℂ) ∘L stab.L) (sys.obsLambda x)) := by
    rw [hw_inv]
    have hcx : inv (sys.obsLambda x - (sys.obsResolvent (r : ℂ) ∘L stab.L) (sys.obsLambda x)) =
        sys.obsLambda x := hinv_l (sys.obsLambda x)
    conv_lhs => rhs; rw [← hcx]
    rw [← map_sub]
    congr 1
    abel
  have hd1 := hR1 r ((le_max_left _ _).trans ((le_max_right _ _).trans hr))
  rw [dist_zero_right] at hd1
  have hd2 := hR2 r ((le_max_right _ _).trans ((le_max_right _ _).trans hr))
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hd2
  have hterm2 : ‖(sys.obsResolvent (r : ℂ) ∘L stab.L) (sys.obsLambda x)‖ < ε / 4 := by
    rw [ContinuousLinearMap.comp_apply]
    calc ‖sys.obsResolvent (r : ℂ) (stab.L (sys.obsLambda x))‖
        ≤ ‖sys.obsResolvent (r : ℂ)‖ * ‖stab.L (sys.obsLambda x)‖ :=
            (sys.obsResolvent (r : ℂ)).le_opNorm _
      _ < (ε / (4 * (‖stab.L (sys.obsLambda x)‖ + 1))) * (‖stab.L (sys.obsLambda x)‖ + 1) := by
            have hle : ‖stab.L (sys.obsLambda x)‖ ≤ ‖stab.L (sys.obsLambda x)‖ + 1 := by linarith
            calc ‖sys.obsResolvent (r : ℂ)‖ * ‖stab.L (sys.obsLambda x)‖
                ≤ ‖sys.obsResolvent (r : ℂ)‖ * (‖stab.L (sys.obsLambda x)‖ + 1) :=
                    mul_le_mul_of_nonneg_left hle (norm_nonneg _)
              _ < (ε / (4 * (‖stab.L (sys.obsLambda x)‖ + 1))) *
                    (‖stab.L (sys.obsLambda x)‖ + 1) :=
                    mul_lt_mul_of_pos_right hd2 (by positivity)
      _ = ε / 4 := by
            have hpos : ‖stab.L (sys.obsLambda x)‖ + 1 ≠ 0 := by positivity
            field_simp [hpos]
  change ‖w_r - sys.obsLambda x‖ < ε
  rw [hdiff_id]
  calc ‖inv ((sys.obsResolvent (r : ℂ) ((r : ℂ) • (x : X)) - sys.obsLambda x) +
        (sys.obsResolvent (r : ℂ) ∘L stab.L) (sys.obsLambda x))‖
      ≤ ‖inv‖ * ‖(sys.obsResolvent (r : ℂ) ((r : ℂ) • (x : X)) - sys.obsLambda x) +
          (sys.obsResolvent (r : ℂ) ∘L stab.L) (sys.obsLambda x)‖ := inv.le_opNorm _
    _ ≤ 2 * (‖sys.obsResolvent (r : ℂ) ((r : ℂ) • (x : X)) - sys.obsLambda x‖ +
          ‖(sys.obsResolvent (r : ℂ) ∘L stab.L) (sys.obsLambda x)‖) :=
          mul_le_mul hinv_bd (norm_add_le _ _) (norm_nonneg _) (by norm_num)
    _ < 2 * (ε / 4 + ε / 4) := by linarith
    _ = ε := by ring

private noncomputable def invOneSubObsL (r : ℝ) : Y →L[ℂ] Y :=
  let hop := (exists_real_large_resolvent_inter stab).choose_spec.2
  if hr : (exists_real_large_resolvent_inter stab).choose ≤ r then
    (one_sub_comp_norm_inv_bound (hop r hr).2.2).choose
  else 0

private theorem invOneSubObsL_spec {r : ℝ}
    (hr : (exists_real_large_resolvent_inter stab).choose ≤ r) :
    (∀ y : Y, invOneSubObsL stab r y -
        (sys.obsResolvent (r : ℂ) ∘L stab.L) (invOneSubObsL stab r y) = y) ∧
      (∀ y : Y, invOneSubObsL stab r (y - (sys.obsResolvent (r : ℂ) ∘L stab.L) y) = y) ∧
      ‖invOneSubObsL stab r‖ ≤ 2 := by
  have hop := ((exists_real_large_resolvent_inter stab).choose_spec.2 r hr).2.2
  have hdef : invOneSubObsL stab r = (one_sub_comp_norm_inv_bound hop).choose := by
    simp only [invOneSubObsL, hr, ↓reduceDIte]
  rw [hdef]
  exact (one_sub_comp_norm_inv_bound hop).choose_spec

private noncomputable def plRealOp (r : ℝ) : U →L[ℂ] Y :=
  invOneSubObsL stab r ∘L sys.transferOp (r : ℂ)

private noncomputable def xLRealOp (r : ℝ) : U →L[ℂ] X :=
  let hr_spec := (exists_real_large_resolvent_inter stab).choose_spec.2
  if hr : (exists_real_large_resolvent_inter stab).choose ≤ r then
    sys.inputResolvent (hr_spec r hr).1 +
      LinearPMap.resolvent sys.generator (r : ℂ) ∘L (stab.L ∘L plRealOp stab r)
  else 0

private theorem xLRealOp_spec {r : ℝ}
    (hr : (exists_real_large_resolvent_inter stab).choose ≤ r) (u0 : U) :
    ∃ hx : xLRealOp stab r u0 ∈ sys.obsLambda.domain,
      plRealOp stab r u0 = sys.obsLambda ⟨xLRealOp stab r u0, hx⟩ + sys.feedthrough u0 ∧
      ∀ phi : sys.generator.adjoint.domain,
        starRingEnd ℂ (r : ℂ) * ⟪xLRealOp stab r u0, (phi : X)⟫_ℂ =
          ⟪xLRealOp stab r u0, sys.generator.adjoint phi⟫_ℂ +
            ⟪u0, sys.controlAdj phi⟫_ℂ +
            ⟪stab.L (sys.obsLambda ⟨xLRealOp stab r u0, hx⟩ + sys.feedthrough u0),
              (phi : X)⟫_ℂ := by
  have hr_spec := (exists_real_large_resolvent_inter stab).choose_spec.2 r hr
  have hrA := hr_spec.1
  have hx_eq : xLRealOp stab r u0 =
      sys.inputResolvent hrA u0 +
        LinearPMap.resolvent sys.generator (r : ℂ) (stab.L (plRealOp stab r u0)) := by
    simp only [xLRealOp, hr, ↓reduceDIte, add_apply, ContinuousLinearMap.comp_apply]
  obtain ⟨hx_inp, hP_inp⟩ := sys.transferOp_spec hrA u0 (sys.inputResolvent hrA u0)
    (sys.inputResolvent_weak hrA u0)
  have hx_res : LinearPMap.resolvent sys.generator (r : ℂ) (stab.L (plRealOp stab r u0)) ∈
      sys.obsLambda.domain :=
    sys.domain_le_obsLambda (LinearPMap.resolvent_mem_domain hrA _)
  have hx_dom : xLRealOp stab r u0 ∈ sys.obsLambda.domain :=
    hx_eq ▸ sys.obsLambda.domain.add_mem hx_inp hx_res
  have hinv_spec := invOneSubObsL_spec stab hr
  have hpl_eq : plRealOp stab r u0 =
      sys.obsLambda ⟨xLRealOp stab r u0, hx_dom⟩ + sys.feedthrough u0 := by
    have hsub : (⟨xLRealOp stab r u0, hx_dom⟩ : sys.obsLambda.domain) =
        ⟨sys.inputResolvent hrA u0, hx_inp⟩ +
          ⟨LinearPMap.resolvent sys.generator (r : ℂ) (stab.L (plRealOp stab r u0)), hx_res⟩ :=
      Subtype.ext hx_eq
    have hobs := (sys.obsResolvent_spec hrA (stab.L (plRealOp stab r u0))).trans
      (congrArg sys.obsLambda (rfl : _ =
        (⟨LinearPMap.resolvent sys.generator (r : ℂ) (stab.L (plRealOp stab r u0)), hx_res⟩ :
          sys.obsLambda.domain)))
    rw [hsub, sys.obsLambda.map_add, ← hobs, add_right_comm, ← hP_inp]
    have hsub_inv : plRealOp stab r u0 - (sys.obsResolvent (r : ℂ) ∘L stab.L) (plRealOp stab r u0) =
        sys.transferOp (r : ℂ) u0 := by
      dsimp only [plRealOp]
      rw [ContinuousLinearMap.comp_apply]
      exact hinv_spec.1 (sys.transferOp (r : ℂ) u0)
    rw [← hsub_inv, ContinuousLinearMap.comp_apply]
    abel
  refine ⟨hx_dom, hpl_eq, fun phi ↦ ?_⟩
  rw [← hpl_eq, hx_eq, inner_add_left, inner_add_left]
  have h1 := sys.inputResolvent_weak hrA u0 phi
  have h2 := LinearPMap.adjoint_isFormalAdjoint sys.dense_domain phi
    ⟨LinearPMap.resolvent sys.generator (r : ℂ) (stab.L (plRealOp stab r u0)),
      LinearPMap.resolvent_mem_domain hrA _⟩
  have h2' := congrArg (starRingEnd ℂ) h2
  simp only [inner_conj_symm] at h2'
  have hres_app : (r : ℂ) •
      LinearPMap.resolvent sys.generator (r : ℂ) (stab.L (plRealOp stab r u0)) -
      sys.generator ⟨LinearPMap.resolvent sys.generator (r : ℂ) (stab.L (plRealOp stab r u0)),
        LinearPMap.resolvent_mem_domain hrA _⟩ =
      stab.L (plRealOp stab r u0) := by
    rw [LinearPMap.apply_resolvent hrA (stab.L (plRealOp stab r u0))]
    abel
  have h2'' : starRingEnd ℂ (r : ℂ) *
      ⟪LinearPMap.resolvent sys.generator (r : ℂ) (stab.L (plRealOp stab r u0)), (phi : X)⟫_ℂ -
      ⟪LinearPMap.resolvent sys.generator (r : ℂ) (stab.L (plRealOp stab r u0)),
        sys.generator.adjoint phi⟫_ℂ =
      ⟪stab.L (plRealOp stab r u0), (phi : X)⟫_ℂ := by
    have hr_sub := congrArg (⟪·, (phi : X)⟫_ℂ) hres_app
    rw [inner_sub_left, inner_smul_left, ← h2'] at hr_sub
    exact hr_sub
  linear_combination h1 + h2''

private theorem obsLambdaR_AL_clm {lambda : ℂ}
    (hlambda : lambda ∈ LinearPMap.resolventSet stab.outputInjectionGenerator) :
    ∃ T : X →L[ℂ] Y, ∀ w : X,
      T w = sys.obsLambda ⟨LinearPMap.resolvent stab.outputInjectionGenerator lambda w,
        stab.outputInjection_domain_le_obsLambda (LinearPMap.resolvent_mem_domain hlambda w)⟩ := by
  obtain ⟨C_gr, hC_nn, hgr⟩ := stab.outputInjection_obsLambda_graph_bound
  let Rlam : X →L[ℂ] X := LinearPMap.resolvent stab.outputInjectionGenerator lambda
  let C_op : ℝ := C_gr * ((‖lambda‖ + 1) * ‖Rlam‖ + 1)
  have hC_nn' : 0 ≤ C_op := mul_nonneg hC_nn (by positivity)
  let f : X →ₗ[ℂ] Y :=
    { toFun := fun w ↦ sys.obsLambda ⟨Rlam w,
        stab.outputInjection_domain_le_obsLambda (LinearPMap.resolvent_mem_domain hlambda w)⟩
      map_add' := fun w1 w2 ↦ by
        have h : (⟨Rlam (w1 + w2),
            stab.outputInjection_domain_le_obsLambda (LinearPMap.resolvent_mem_domain hlambda _)⟩ :
            sys.obsLambda.domain) =
            ⟨Rlam w1, stab.outputInjection_domain_le_obsLambda
              (LinearPMap.resolvent_mem_domain hlambda w1)⟩ +
            ⟨Rlam w2, stab.outputInjection_domain_le_obsLambda
              (LinearPMap.resolvent_mem_domain hlambda w2)⟩ := Subtype.ext (map_add Rlam w1 w2)
        rw [h, sys.obsLambda.map_add]
      map_smul' := fun c w ↦ by
        have h : (⟨Rlam (c • w),
            stab.outputInjection_domain_le_obsLambda (LinearPMap.resolvent_mem_domain hlambda _)⟩ :
            sys.obsLambda.domain) =
            c • ⟨Rlam w, stab.outputInjection_domain_le_obsLambda
              (LinearPMap.resolvent_mem_domain hlambda w)⟩ := Subtype.ext (map_smul Rlam c w)
        rw [h, sys.obsLambda.map_smul]; rfl }
  refine ⟨LinearMap.mkContinuous f C_op fun w ↦ ?_, fun _ ↦ rfl⟩
  have hgw := hgr ⟨Rlam w, LinearPMap.resolvent_mem_domain hlambda w⟩
  have hAL : stab.outputInjectionGenerator ⟨Rlam w, LinearPMap.resolvent_mem_domain hlambda w⟩ =
      lambda • Rlam w - w :=
    LinearPMap.apply_resolvent hlambda w
  have hnorm_sum : ‖Rlam w‖ + ‖stab.outputInjectionGenerator
      ⟨Rlam w, LinearPMap.resolvent_mem_domain hlambda w⟩‖ ≤
      ((‖lambda‖ + 1) * ‖Rlam‖ + 1) * ‖w‖ := by
    rw [hAL]
    have htri := norm_sub_le (lambda • Rlam w) w
    rw [norm_smul] at htri
    have hRw := Rlam.le_opNorm w
    calc ‖Rlam w‖ + ‖lambda • Rlam w - w‖
        ≤ ‖Rlam w‖ + (‖lambda‖ * ‖Rlam w‖ + ‖w‖) := add_le_add le_rfl htri
      _ = (‖lambda‖ + 1) * ‖Rlam w‖ + ‖w‖ := by ring
      _ ≤ (‖lambda‖ + 1) * (‖Rlam‖ * ‖w‖) + 1 * ‖w‖ := by gcongr; norm_num
      _ = ((‖lambda‖ + 1) * ‖Rlam‖ + 1) * ‖w‖ := by ring
  calc ‖f w‖
      ≤ C_gr * (‖Rlam w‖ + ‖stab.outputInjectionGenerator
          ⟨Rlam w, LinearPMap.resolvent_mem_domain hlambda w⟩‖) := hgw
    _ ≤ C_gr * (((‖lambda‖ + 1) * ‖Rlam‖ + 1) * ‖w‖) :=
          mul_le_mul_of_nonneg_left hnorm_sum hC_nn
    _ = C_op * ‖w‖ := by dsimp [C_op]; ring

private noncomputable def transferFunPLAt (lambda : ℂ) : U →L[ℂ] Y :=
  let := Classical.propDecidable
  let r0 := (exists_real_large_resolvent_inter stab).choose
  if hlam : lambda ∈ LinearPMap.resolventSet stab.outputInjectionGenerator then
    plRealOp stab r0 +
      ((r0 : ℂ) - lambda) • ((obsLambdaR_AL_clm stab hlam).choose ∘L xLRealOp stab r0)
  else 0

/-- Stabilized output-injection transfer function
$P_L(\lambda) = (I - C_\Lambda R(\lambda, A_L) L)^{-1} P(\lambda)$ (extended via resolvent
identity to all $\lambda \in \rho(A_L)$), constructed from `FeedbackStabilizable`. -/
def transferFunPL (lambda : ℂ) : U →L[ℂ] Y :=
  transferFunPLAt stab lambda

/-- Weak characterization of $P_L(\lambda)$ on $\rho(A_L)$: whenever $x_\lambda \in D(C_\Lambda)$
solves $(\lambda - A_{-1} - L C_\Lambda) x_\lambda = (B + L D) u_0$ weakly against all
$\phi \in D(A^*)$, $P_L(\lambda) u_0 = C_\Lambda x_\lambda + D u_0$. -/
theorem transferFunPL_spec {lambda : ℂ}
    (hlambda : lambda ∈ LinearPMap.resolventSet stab.outputInjectionGenerator)
    (u0 : U) (x_lam : X) (hx : x_lam ∈ sys.obsLambda.domain)
    (hweak : ∀ phi : sys.generator.adjoint.domain,
      starRingEnd ℂ lambda * ⟪x_lam, (phi : X)⟫_ℂ =
        ⟪x_lam, sys.generator.adjoint phi⟫_ℂ + ⟪u0, sys.controlAdj phi⟫_ℂ +
          ⟪stab.L (sys.obsLambda ⟨x_lam, hx⟩ + sys.feedthrough u0), (phi : X)⟫_ℂ) :
    stab.transferFunPL lambda u0 = sys.obsLambda ⟨x_lam, hx⟩ + sys.feedthrough u0 := by
  let r0 := (exists_real_large_resolvent_inter stab).choose
  have hr0_spec := (exists_real_large_resolvent_inter stab).choose_spec.2 r0 le_rfl
  have hr0A := hr0_spec.1
  obtain ⟨hx0_dom, hpl0_eq, hweak0⟩ := xLRealOp_spec stab le_rfl u0
  let q0 : X := xLRealOp stab r0 u0
  let Rlam : X →L[ℂ] X := LinearPMap.resolvent stab.outputInjectionGenerator lambda
  let z_lam : X := Rlam q0
  have hz_dom : z_lam ∈ stab.outputInjectionGenerator.domain :=
    LinearPMap.resolvent_mem_domain hlambda q0
  have hzC : z_lam ∈ sys.obsLambda.domain := stab.outputInjection_domain_le_obsLambda hz_dom
  let x_ref : X := q0 + ((r0 : ℂ) - lambda) • z_lam
  have hx_ref_dom : x_ref ∈ sys.obsLambda.domain :=
    sys.obsLambda.domain.add_mem hx0_dom (sys.obsLambda.domain.smul_mem _ hzC)
  have hPL_val : stab.transferFunPL lambda u0 =
      sys.obsLambda ⟨x_ref, hx_ref_dom⟩ + sys.feedthrough u0 := by
    have hsub : (⟨x_ref, hx_ref_dom⟩ : sys.obsLambda.domain) =
        ⟨q0, hx0_dom⟩ + ((r0 : ℂ) - lambda) • ⟨z_lam, hzC⟩ := rfl
    dsimp [transferFunPL, transferFunPLAt]
    simp only [hlambda, ↓reduceDIte, add_apply, smul_apply, ContinuousLinearMap.comp_apply]
    change plRealOp stab r0 u0 +
        ((r0 : ℂ) - lambda) • (obsLambdaR_AL_clm stab hlambda).choose q0 = _
    have hpl0' : plRealOp stab r0 u0 = sys.obsLambda ⟨q0, hx0_dom⟩ + sys.feedthrough u0 := hpl0_eq
    have hobs := (obsLambdaR_AL_clm stab hlambda).choose_spec q0
    change (obsLambdaR_AL_clm stab hlambda).choose q0 = sys.obsLambda ⟨z_lam, hzC⟩ at hobs
    rw [hobs, hpl0', hsub, sys.obsLambda.map_add, sys.obsLambda.map_smul]
    abel
  have hweak_ref : ∀ phi : sys.generator.adjoint.domain,
      starRingEnd ℂ lambda * ⟪x_ref, (phi : X)⟫_ℂ =
        ⟪x_ref, sys.generator.adjoint phi⟫_ℂ + ⟪u0, sys.controlAdj phi⟫_ℂ +
          ⟪stab.L (sys.obsLambda ⟨x_ref, hx_ref_dom⟩ + sys.feedthrough u0), (phi : X)⟫_ℂ := by
    intro phi
    have hw0 : (r0 : ℂ) * ⟪q0, (phi : X)⟫_ℂ =
        ⟪q0, sys.generator.adjoint phi⟫_ℂ + ⟪u0, sys.controlAdj phi⟫_ℂ +
          ⟪stab.L (sys.obsLambda ⟨q0, hx0_dom⟩ + sys.feedthrough u0), (phi : X)⟫_ℂ := by
      have h := hweak0 phi
      simpa only [Complex.conj_ofReal] using h
    have hres_AL : stab.outputInjectionGenerator ⟨z_lam, hz_dom⟩ = lambda • z_lam - q0 :=
      LinearPMap.apply_resolvent hlambda q0
    have hwz := stab.outputInjection_generator_weak ⟨z_lam, hz_dom⟩ phi
    have hsub_z : (⟨(⟨z_lam, hz_dom⟩ : stab.outputInjectionGenerator.domain).1,
        stab.outputInjection_domain_le_obsLambda hz_dom⟩ : sys.obsLambda.domain) =
        ⟨z_lam, hzC⟩ := rfl
    have hlam_z : starRingEnd ℂ lambda * ⟪z_lam, (phi : X)⟫_ℂ =
        ⟪q0, (phi : X)⟫_ℂ + ⟪z_lam, sys.generator.adjoint phi⟫_ℂ +
          ⟪stab.L (sys.obsLambda ⟨z_lam, hzC⟩), (phi : X)⟫_ℂ := by
      have hh : lambda • z_lam = q0 + stab.outputInjectionGenerator ⟨z_lam, hz_dom⟩ := by
        rw [hres_AL]; abel
      have hin := congrArg (⟪·, (phi : X)⟫_ℂ) hh
      rw [inner_smul_left, inner_add_left, hwz] at hin
      change starRingEnd ℂ lambda * ⟪z_lam, (phi : X)⟫_ℂ =
        ⟪q0, (phi : X)⟫_ℂ + (⟪z_lam, sys.generator.adjoint phi⟫_ℂ +
          ⟪stab.L (sys.obsLambda ⟨(⟨z_lam, hz_dom⟩ :
            stab.outputInjectionGenerator.domain).1, _⟩), (phi : X)⟫_ℂ) at hin
      rw [hsub_z] at hin
      linear_combination hin
    have hx_ref_sub : (⟨x_ref, hx_ref_dom⟩ : sys.obsLambda.domain) =
        ⟨q0, hx0_dom⟩ + ((r0 : ℂ) - lambda) • ⟨z_lam, hzC⟩ := rfl
    have hCL_split : stab.L (sys.obsLambda ⟨x_ref, hx_ref_dom⟩ + sys.feedthrough u0) =
        stab.L (sys.obsLambda ⟨q0, hx0_dom⟩ + sys.feedthrough u0) +
          ((r0 : ℂ) - lambda) • stab.L (sys.obsLambda ⟨z_lam, hzC⟩) := by
      rw [hx_ref_sub, sys.obsLambda.map_add, sys.obsLambda.map_smul,
        show (sys.obsLambda ⟨q0, hx0_dom⟩ + ((r0 : ℂ) - lambda) • sys.obsLambda ⟨z_lam, hzC⟩) +
          sys.feedthrough u0 =
          (sys.obsLambda ⟨q0, hx0_dom⟩ + sys.feedthrough u0) +
          ((r0 : ℂ) - lambda) • sys.obsLambda ⟨z_lam, hzC⟩ by abel,
        map_add, map_smul]
    simp only [x_ref, hCL_split, inner_add_left, inner_smul_left, map_sub, Complex.conj_ofReal]
    linear_combination hw0 + ((r0 : ℂ) - starRingEnd ℂ lambda) * hlam_z
  have hdiff_zero : x_lam = x_ref := by
    let d : X := x_lam - x_ref
    have hdC : d ∈ sys.obsLambda.domain := sys.obsLambda.domain.sub_mem hx hx_ref_dom
    have hweak_d : ∀ phi : sys.generator.adjoint.domain,
        starRingEnd ℂ lambda * ⟪d, (phi : X)⟫_ℂ =
          ⟪d, sys.generator.adjoint phi⟫_ℂ + ⟪stab.L (sys.obsLambda ⟨d, hdC⟩), (phi : X)⟫_ℂ := by
      intro phi
      have hd_sub : (⟨d, hdC⟩ : sys.obsLambda.domain) = ⟨x_lam, hx⟩ - ⟨x_ref, hx_ref_dom⟩ := rfl
      have hLd : stab.L (sys.obsLambda ⟨d, hdC⟩) =
          stab.L (sys.obsLambda ⟨x_lam, hx⟩ + sys.feedthrough u0) -
            stab.L (sys.obsLambda ⟨x_ref, hx_ref_dom⟩ + sys.feedthrough u0) := by
        rw [hd_sub, sys.obsLambda.map_sub, ← map_sub]
        congr 1; abel
      simp only [d, inner_sub_left, hLd]
      linear_combination hweak phi - hweak_ref phi
    let rhs : X := ((r0 : ℂ) - lambda) • d + stab.L (sys.obsLambda ⟨d, hdC⟩)
    let z0 : X := LinearPMap.resolvent sys.generator (r0 : ℂ) rhs
    have hz0_dom : z0 ∈ sys.generator.domain := LinearPMap.resolvent_mem_domain hr0A rhs
    have hd_eq_z0 : d = z0 := by
      apply sub_eq_zero.mp
      apply (@inner_self_eq_zero ℂ).mp
      obtain ⟨phi, _, hphi⟩ := sys.adjoint_shift_right_inv hr0A (d - z0)
      change ⟪d - z0, d - z0⟫_ℂ = 0
      conv_lhs => rhs; rw [← hphi]
      rw [inner_sub_right, inner_smul_right,
        inner_sub_left (x := d) (y := z0), inner_sub_left (x := d) (y := z0)]
      have hz0_res : (r0 : ℂ) • z0 - sys.generator ⟨z0, hz0_dom⟩ = rhs := by
        rw [LinearPMap.apply_resolvent hr0A rhs]
        abel
      have hz0_adj := congrArg (starRingEnd ℂ)
        (LinearPMap.adjoint_isFormalAdjoint sys.dense_domain phi ⟨z0, hz0_dom⟩)
      simp only [inner_conj_symm] at hz0_adj
      have hz0_w : starRingEnd ℂ (r0 : ℂ) * ⟪z0, (phi : X)⟫_ℂ -
          ⟪z0, sys.generator.adjoint phi⟫_ℂ = ⟪rhs, (phi : X)⟫_ℂ := by
        have hh := congrArg (⟪·, (phi : X)⟫_ℂ) hz0_res
        rw [inner_sub_left, inner_smul_left, ← hz0_adj] at hh
        exact hh
      have hd_w : starRingEnd ℂ (r0 : ℂ) * ⟪d, (phi : X)⟫_ℂ -
          ⟪d, sys.generator.adjoint phi⟫_ℂ = ⟪rhs, (phi : X)⟫_ℂ := by
        simp only [rhs, inner_add_left, inner_smul_left, map_sub, Complex.conj_ofReal]
        linear_combination hweak_d phi
      linear_combination hd_w - hz0_w
    have hd_domA : d ∈ sys.generator.domain := hd_eq_z0 ▸ hz0_dom
    obtain ⟨hd_domAL, hAL_d⟩ := stab.outputInjection_generator_apply ⟨d, hd_domA⟩
    have hd_domAL' : (⟨d, hd_domA⟩ : sys.generator.domain).1 ∈
        stab.outputInjectionGenerator.domain := by
      rw [stab.outputInjectionGenerator_def]
      exact hd_domAL
    have hker_AL : stab.outputInjectionGenerator ⟨d, hd_domAL'⟩ = lambda • d := by
      have hge := linearPMap_apply_eq' stab.outputInjectionGenerator_def ⟨d, hd_domAL'⟩
        ⟨d, hd_domAL⟩ rfl
      rw [hge, hAL_d]
      have hAz0 : sys.generator ⟨d, hd_domA⟩ = (r0 : ℂ) • d - rhs := by
        have hsub : (⟨d, hd_domA⟩ : sys.generator.domain) = ⟨z0, hz0_dom⟩ := Subtype.ext hd_eq_z0
        rw [hsub, LinearPMap.apply_resolvent hr0A rhs]
        change (r0 : ℂ) • z0 - rhs = (r0 : ℂ) • d - rhs
        rw [← hd_eq_z0]
      change sys.generator ⟨d, hd_domA⟩ + stab.L (sys.obsLambda ⟨d, hdC⟩) = lambda • d
      rw [hAz0]
      dsimp only [rhs]
      rw [sub_smul]
      abel
    have hlam_sub : lambda • d - stab.outputInjectionGenerator ⟨d, hd_domAL'⟩ = 0 := by
      rw [hker_AL, sub_self]
    have hd0 := congrArg (LinearPMap.resolvent stab.outputInjectionGenerator lambda) hlam_sub
    rw [LinearPMap.resolvent_smul_sub_apply hlambda ⟨d, hd_domAL'⟩, map_zero] at hd0
    exact sub_eq_zero.mp hd0
  have hdom_sub : (⟨x_lam, hx⟩ : sys.obsLambda.domain) = ⟨x_ref, hx_ref_dom⟩ :=
    Subtype.ext hdiff_zero
  rw [hPL_val, hdom_sub]

/-- For every $u_0 \in U$, $\lim_{r \to +\infty} P_L(r) u_0 = D u_0$. -/
theorem transferFunPL_tendsto (u0 : U) :
    Tendsto (fun r : ℝ ↦ stab.transferFunPL (r : ℂ) u0) atTop (nhds (sys.feedthrough u0)) := by
  let r0 : ℝ := (exists_real_large_resolvent_inter stab).choose
  have hr0_spec := (exists_real_large_resolvent_inter stab).choose_spec.2
  have hreal_eq : ∀ r : ℝ, r0 ≤ r →
      stab.transferFunPL (r : ℂ) u0 = plRealOp stab r u0 := by
    intro r hr
    have hrAL := (hr0_spec r hr).2.1
    obtain ⟨hx_dom, hpl_eq, hweak⟩ := xLRealOp_spec stab hr u0
    rw [stab.transferFunPL_spec hrAL u0 (xLRealOp stab r u0) hx_dom hweak, ← hpl_eq]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R1, hR1⟩ := (Metric.tendsto_atTop.mp (sys.transferOp_tendsto u0)) (ε / 4) (by positivity)
  obtain ⟨R2, hR2⟩ := (Metric.tendsto_atTop.mp sys.tendsto_norm_obsResolvent_atTop)
    (ε / (4 * (‖stab.L (sys.feedthrough u0)‖ + 1))) (by positivity)
  refine ⟨max r0 (max R1 R2), fun r hr ↦ ?_⟩
  have hrr0 : r0 ≤ r := (le_max_left _ _).trans hr
  obtain ⟨_, hinv_l, hinv_bd⟩ := invOneSubObsL_spec stab hrr0
  let inv : Y →L[ℂ] Y := invOneSubObsL stab r
  have hdiff_id : stab.transferFunPL (r : ℂ) u0 - sys.feedthrough u0 =
      inv ((sys.transferOp (r : ℂ) u0 - sys.feedthrough u0) +
        (sys.obsResolvent (r : ℂ) ∘L stab.L) (sys.feedthrough u0)) := by
    rw [hreal_eq r hrr0]
    dsimp only [plRealOp]
    rw [ContinuousLinearMap.comp_apply]
    have hfx : inv (sys.feedthrough u0 -
        (sys.obsResolvent (r : ℂ) ∘L stab.L) (sys.feedthrough u0)) = sys.feedthrough u0 :=
      hinv_l (sys.feedthrough u0)
    conv_lhs => rhs; rw [← hfx]
    rw [← map_sub]
    congr 1; abel
  have hd1 := hR1 r ((le_max_left _ _).trans ((le_max_right _ _).trans hr))
  have hd2 := hR2 r ((le_max_right _ _).trans ((le_max_right _ _).trans hr))
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hd2
  have hterm2 : ‖(sys.obsResolvent (r : ℂ) ∘L stab.L) (sys.feedthrough u0)‖ < ε / 4 := by
    rw [ContinuousLinearMap.comp_apply]
    calc ‖sys.obsResolvent (r : ℂ) (stab.L (sys.feedthrough u0))‖
        ≤ ‖sys.obsResolvent (r : ℂ)‖ * ‖stab.L (sys.feedthrough u0)‖ :=
            (sys.obsResolvent (r : ℂ)).le_opNorm _
      _ ≤ ‖sys.obsResolvent (r : ℂ)‖ * (‖stab.L (sys.feedthrough u0)‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < (ε / (4 * (‖stab.L (sys.feedthrough u0)‖ + 1))) *
            (‖stab.L (sys.feedthrough u0)‖ + 1) :=
            mul_lt_mul_of_pos_right hd2 (by positivity)
      _ = ε / 4 := by
            have hpos : ‖stab.L (sys.feedthrough u0)‖ + 1 ≠ 0 := by positivity
            field_simp [hpos]
  rw [dist_eq_norm, hdiff_id]
  calc ‖inv ((sys.transferOp (r : ℂ) u0 - sys.feedthrough u0) +
        (sys.obsResolvent (r : ℂ) ∘L stab.L) (sys.feedthrough u0))‖
      ≤ ‖inv‖ * ‖(sys.transferOp (r : ℂ) u0 - sys.feedthrough u0) +
          (sys.obsResolvent (r : ℂ) ∘L stab.L) (sys.feedthrough u0)‖ := inv.le_opNorm _
    _ ≤ 2 * (‖sys.transferOp (r : ℂ) u0 - sys.feedthrough u0‖ +
          ‖(sys.obsResolvent (r : ℂ) ∘L stab.L) (sys.feedthrough u0)‖) :=
          mul_le_mul hinv_bd (norm_add_le _ _) (norm_nonneg _) (by norm_num)
    _ < 2 * (ε / 4 + ε / 4) := by
          linarith [dist_eq_norm (sys.transferOp (r : ℂ) u0) (sys.feedthrough u0) ▸ hd1]
    _ = ε := by ring

/-- Uniform operator-norm boundedness of $P_L(r)$ for large positive real $r$. -/
theorem transferFunPL_bound_atTop :
    ∃ R0 M_PL : ℝ, 0 ≤ M_PL ∧ ∀ r : ℝ, R0 ≤ r → ‖stab.transferFunPL (r : ℂ)‖ ≤ M_PL :=
  uniform_bound_atTop_of_tendsto (fun r : ℝ ↦ stab.transferFunPL (r : ℂ)) sys.feedthrough
    stab.transferFunPL_tendsto

end FeedbackStabilizable

end Papers.arxiv_2203_09871
