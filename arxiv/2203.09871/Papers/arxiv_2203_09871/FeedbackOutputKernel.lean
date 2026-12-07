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

public import Papers.arxiv_2203_09871.FeedbackStateDerived

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Analytical Estimates for Output-Injection Regularity on Regular Linear Systems

Two core analytical estimates depending only on `RegularLinearSystem` and `FeedbackStabilizable`:
1. `RegularLinearSystem.obsResolvent_norm_le_div_sqrt`: for sufficiently large real $r \in \rho(A)$,
   $\|C_\Lambda R(r, A)\| \le \sqrt{2} C_{\mathrm{obs}} M_A / \sqrt{r} \to 0$ as $r \to +\infty$.
2. `RegularLinearSystem.stateInput_obs_l2_small`: for any $\delta \in [0, 1]$ and
   $f \in L^2_{\mathrm{loc}}(0, \infty; X)$, the observation $y_f(t) = C_\Lambda \int_0^t T(t - s)
   f(s)\,ds$ satisfies $\|y_f\|_{L^2(0, \delta)}^2 \le \delta C_{\mathrm{obs}}^2
   \|f\|_{L^2(0, \delta)}^2$, yielding small-time contraction for the output-injection feedback
   equation $y = y_0 + K_\delta(L y)$.
3. `FeedbackStabilizable.outputInjection_domain_le_obsLambda`,
   `FeedbackStabilizable.outputInjection_generator_weak`, and closed-graph boundedness of
   $C_\Lambda$ on $D(A_L)$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2203_09871

section RegularKernelEstimates

variable {X U Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-! ### 1. Asymptotic Decay $\|C_\Lambda R(r, A)\| = O(r^{-1/2})$ -/

private theorem l2_cauchy_schwarz_on {E : Set ℝ} {g h : ℝ → ℝ}
    (hg : IntegrableOn (fun s ↦ g s ^ 2) E volume)
    (hh : IntegrableOn (fun s ↦ h s ^ 2) E volume)
    (hgh : IntegrableOn (fun s ↦ g s * h s) E volume) :
    (∫ s in E, g s * h s) ^ 2 ≤ (∫ s in E, g s ^ 2) * ∫ s in E, h s ^ 2 := by
  set G : ℝ := ∫ s in E, g s ^ 2
  set H : ℝ := ∫ s in E, h s ^ 2
  set GH : ℝ := ∫ s in E, g s * h s
  have hnonneg : ∀ a : ℝ, 0 ≤ a ^ 2 * G - 2 * a * GH + H := by
    intro a
    have hint_sq : 0 ≤ ∫ s in E, (a * g s - h s) ^ 2 :=
      integral_nonneg fun s ↦ sq_nonneg _
    have h1 : IntegrableOn (fun s ↦ a ^ 2 * g s ^ 2) E volume := hg.const_mul _
    have h2 : IntegrableOn (fun s ↦ 2 * a * (g s * h s)) E volume := hgh.const_mul _
    have h_add : (∫ s in E, (a ^ 2 * g s ^ 2 - 2 * a * (g s * h s)) + h s ^ 2) =
        (∫ s in E, a ^ 2 * g s ^ 2 - 2 * a * (g s * h s)) + ∫ s in E, h s ^ 2 :=
      integral_add (h1.sub h2) hh
    have h_sub : (∫ s in E, a ^ 2 * g s ^ 2 - 2 * a * (g s * h s)) =
        (∫ s in E, a ^ 2 * g s ^ 2) - ∫ s in E, 2 * a * (g s * h s) :=
      integral_sub h1 h2
    have hexp : (∫ s in E, (a * g s - h s) ^ 2) = a ^ 2 * G - 2 * a * GH + H := by
      have heq : (fun s ↦ (a * g s - h s) ^ 2) =
          fun s ↦ (a ^ 2 * g s ^ 2 - 2 * a * (g s * h s)) + h s ^ 2 :=
        funext fun s ↦ by ring
      rw [heq, h_add, h_sub, integral_const_mul, integral_const_mul]
    linarith
  have hG_nn : 0 ≤ G := integral_nonneg fun _ ↦ sq_nonneg _
  rcases hG_nn.eq_or_lt with hG0 | hG_pos
  · by_contra hlt
    push Not at hlt
    rw [← hG0, zero_mul] at hlt
    have hne : GH ≠ 0 := by intro h0; rw [h0] at hlt; norm_num at hlt
    have hbad := hnonneg ((H + 1) / (2 * GH))
    rw [← hG0, mul_zero, zero_sub] at hbad
    have hcancel : 2 * ((H + 1) / (2 * GH)) * GH = H + 1 := by field_simp
    linarith
  · have ha := hnonneg (GH / G)
    have hsim : (GH / G) ^ 2 * G - 2 * (GH / G) * GH + H = H - GH ^ 2 / G := by
      field_simp [hG_pos.ne']
      ring
    rw [hsim] at ha
    have hle : GH ^ 2 / G ≤ H := sub_nonneg.mp ha
    exact ((div_le_iff₀ hG_pos).mp hle).trans_eq (mul_comm _ _)

private theorem setIntegral_Ioc_split_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hf : IntegrableOn f (Ioc a c) volume) :
    (∫ t in Ioc a b, f t) + (∫ t in Ioc b c, f t) = ∫ t in Ioc a c, f t := by
  have hi := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (hf.mono_set (Ioc_subset_Ioc_right hbc)))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hbc).mpr
      (hf.mono_set (Ioc_subset_Ioc_left hab)))
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hbc,
    intervalIntegral.integral_of_le (hab.trans hbc)] at hi
  exact hi

private theorem setIntegral_shift_Ioc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (n : ℕ) :
    ∫ t in Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ), g t = ∫ τ in Ioc (0 : ℝ) 1, g (τ + (n : ℝ)) := by
  have hsub : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  have h := intervalIntegral.integral_comp_add_right g (n : ℝ) (a := (0 : ℝ)) (b := 1)
  rw [zero_add, add_comm (1 : ℝ) (n : ℝ), hsub] at h
  rw [intervalIntegral.integral_of_le (by linarith : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ)),
    intervalIntegral.integral_of_le zero_le_one] at h
  exact h.symm

private theorem obs_l2_interval_nat (sys : RegularLinearSystem X U Y)
    {C_obs : ℝ}
    (hunf : ∀ x0 : X, ∃ y : ℝ → Y, MemL2Loc y ∧
      (∀ᵐ t ∂(volume.restrict (Ioi 0)),
        ∃ hx : sys.semigroup.realOperator t x0 ∈ sys.obsLambda.domain,
        y t = sys.obsLambda ⟨sys.semigroup.realOperator t x0, hx⟩) ∧
      ∫ t in Ioc 0 1, ‖y t‖ ^ 2 ≤ C_obs ^ 2 * ‖x0‖ ^ 2)
    {ωA MA : ℝ} (hgrowth : sys.semigroup.HasGrowthBound ωA MA)
    (x0 : X) {y0 : ℝ → Y} (_hy0_l2 : MemL2Loc y0)
    (hy0_ae : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      ∃ hx : sys.semigroup.realOperator t x0 ∈ sys.obsLambda.domain,
        y0 t = sys.obsLambda ⟨sys.semigroup.realOperator t x0, hx⟩)
    (n : ℕ) :
    ∫ t in Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ), ‖y0 t‖ ^ 2 ≤
      (C_obs * MA * Real.exp (ωA * (n : ℝ)) * ‖x0‖) ^ 2 := by
  obtain ⟨yn, hyn_l2, hyn_ae, hyn_b⟩ := hunf (sys.semigroup.realOperator (n : ℝ) x0)
  have hy0_shift : ∀ᵐ τ ∂(volume.restrict (Ioi 0)),
      ∃ hx : sys.semigroup.realOperator (τ + (n : ℝ)) x0 ∈ sys.obsLambda.domain,
        y0 (τ + (n : ℝ)) = sys.obsLambda ⟨sys.semigroup.realOperator (τ + (n : ℝ)) x0, hx⟩ :=
    ae_restrict_Ioi_shift (Nat.cast_nonneg n) hy0_ae
  have hae_eq : ∀ᵐ τ ∂(volume.restrict (Ioc 0 1)), ‖y0 (τ + (n : ℝ))‖ ^ 2 = ‖yn τ‖ ^ 2 := by
    have hcomb :=
      (ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0) hy0_shift).and
      (ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0) hyn_ae)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hcomb] with τ hτ_mem hτ
    obtain ⟨⟨hx1, h1⟩, ⟨hx2, h2⟩⟩ := hτ
    have hsemi : sys.semigroup.realOperator (τ + (n : ℝ)) x0 =
        sys.semigroup.realOperator τ (sys.semigroup.realOperator (n : ℝ) x0) :=
      sys.semigroup.realOperator_add_apply τ (n : ℝ) hτ_mem.1.le (Nat.cast_nonneg n) x0
    have hsub : (⟨sys.semigroup.realOperator (τ + (n : ℝ)) x0, hx1⟩ : sys.obsLambda.domain) =
        ⟨sys.semigroup.realOperator τ (sys.semigroup.realOperator (n : ℝ) x0), hx2⟩ :=
      Subtype.ext hsemi
    have hyeq : y0 (τ + (n : ℝ)) = yn τ := by rw [h1, h2, hsub]
    rw [hyeq]
  have hshift := setIntegral_shift_Ioc (fun t ↦ ‖y0 t‖ ^ 2) n
  have hcongr : (∫ τ in Ioc (0 : ℝ) 1, ‖y0 (τ + (n : ℝ))‖ ^ 2) =
      ∫ τ in Ioc (0 : ℝ) 1, ‖yn τ‖ ^ 2 := setIntegral_congr_ae measurableSet_Ioc (by
    filter_upwards [ae_imp_of_ae_restrict hae_eq] with τ hτ hτm; exact hτ hτm)
  have hTn_norm : ‖sys.semigroup.realOperator (n : ℝ) x0‖ ≤
      MA * Real.exp (ωA * (n : ℝ)) * ‖x0‖ := by
    have hb := hgrowth.bound (n : ℝ) (Nat.cast_nonneg n)
    exact (sys.semigroup.realOperator (n : ℝ) x0 |> fun _ ↦
      (sys.semigroup.realOperator (n : ℝ)).le_opNorm x0).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg x0))
  have hsq_le : ‖sys.semigroup.realOperator (n : ℝ) x0‖ ^ 2 ≤
      (MA * Real.exp (ωA * (n : ℝ)) * ‖x0‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hTn_norm 2
  calc ∫ t in Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ), ‖y0 t‖ ^ 2
      = ∫ τ in Ioc (0 : ℝ) 1, ‖yn τ‖ ^ 2 := hshift.trans hcongr
    _ ≤ C_obs ^ 2 * ‖sys.semigroup.realOperator (n : ℝ) x0‖ ^ 2 := hyn_b
    _ ≤ C_obs ^ 2 * (MA * Real.exp (ωA * (n : ℝ)) * ‖x0‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le (sq_nonneg C_obs)
    _ = (C_obs * MA * Real.exp (ωA * (n : ℝ)) * ‖x0‖) ^ 2 := by ring

/-- Asymptotic $O(r^{-1/2})$ operator-norm decay of $C_\Lambda R(r, A)$ for large positive real
$r \in \rho(A)$ (`\cite[Prop.~5.1]{TucWei14}`). -/
theorem RegularLinearSystem.obsResolvent_norm_le_div_sqrt (sys : RegularLinearSystem X U Y) :
    ∃ ω0 C_res : ℝ, 0 ≤ C_res ∧ ∀ r : ℝ, max (2 * ω0 + 1) 1 ≤ r →
      (r : ℂ) ∈ LinearPMap.resolventSet sys.generator ∧
      ‖sys.obsResolvent (r : ℂ)‖ ≤ C_res / Real.sqrt r := by
  obtain ⟨ωA, MA, hgrowth⟩ := sys.semigroup.existsGrowthBound
  obtain ⟨C_obs, hCobs_nn, hunf⟩ := sys.unforced_obs_l2
  have hMA1 : 1 ≤ MA := hgrowth.one_le
  refine ⟨ωA, Real.sqrt 2 * C_obs * MA, by positivity, fun r hr ↦ ?_⟩
  have hr1 : 1 ≤ r := le_trans (le_max_right _ _) hr
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hr_2ω : 2 * ωA + 1 ≤ r := le_trans (le_max_left _ _) hr
  have hωA_lt_r : ωA < r := by
    by_cases h0 : ωA ≤ 0
    · linarith
    · linarith
  have hrA' :
      (r : ℂ) ∈ LinearPMap.resolventSet (sys.semigroup.complexGenerator sys.isComplexLinear) := by
    refine sys.semigroup.mem_resolventSet_complexGenerator sys.isComplexLinear hgrowth ?_
    simpa only [Complex.ofReal_re] using hωA_lt_r
  have hrA : (r : ℂ) ∈ LinearPMap.resolventSet sys.generator := by
    rw [sys.generator_def]; exact hrA'
  refine ⟨hrA, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x0 ↦ ?_⟩
  obtain ⟨y0, hy0_l2, hy0_ae, hy0_b⟩ := hunf x0
  have hbound_N : ∀ N : ℕ,
      ‖sys.obsResolvent (r : ℂ) x0 -
          Real.exp (-r * (N : ℝ)) • sys.obsResolvent (r : ℂ)
            (sys.semigroup.realOperator (N : ℝ) x0)‖ ≤
        Real.sqrt 2 * C_obs * MA / Real.sqrt r * ‖x0‖ := by
    intro N
    let G := sys.semigroup.complexGenerator sys.isComplexLinear
    let z : ℝ → X := fun s ↦ Real.exp (-r * s) • sys.semigroup.realOperator s x0
    let f : ℝ → X := fun s ↦ (-r * Real.exp (-r * s)) • sys.semigroup.realOperator s x0
    have hz_cont : ContinuousOn z (Ici 0) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
        (sys.semigroup.realOperator_continuousOn_Ici x0)
    have hf_cont : ContinuousOn f (Ici 0) :=
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn.smul
        (sys.semigroup.realOperator_continuousOn_Ici x0)
    have hf_l2 : MemL2Loc f := MemL2Loc.of_continuousOn hf_cont
    have hz_mild : ∀ s : ℝ, 0 ≤ s →
        z s = sys.semigroup.realOperator s x0 + duhamelIntegral sys.semigroup f s := by
      intro s hs
      have hcongr : duhamelIntegral sys.semigroup f s =
          ∫ τ in Ioc 0 s, (-r * Real.exp (-r * τ)) • sys.semigroup.realOperator s x0 := by
        refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
        dsimp only [f]
        rw [map_smul]
        have hadd : (s - τ) + τ = s := sub_add_cancel s τ
        have hsemi :=
          sys.semigroup.realOperator_add_apply (s - τ) τ (sub_nonneg.mpr hτ.2) hτ.1.le x0
        rw [hadd] at hsemi
        rw [hsemi]
      have hint_scalar : (∫ τ in Ioc 0 s, (-r * Real.exp (-r * τ)) •
          sys.semigroup.realOperator s x0) =
          (∫ τ in Ioc 0 s, (-r * Real.exp (-r * τ))) • sys.semigroup.realOperator s x0 :=
        integral_smul_const (fun τ ↦ -r * Real.exp (-r * τ)) _
      have hftc : ∫ τ in Ioc 0 s, (-r * Real.exp (-r * τ)) = Real.exp (-r * s) - 1 := by
        have hd : ∀ τ ∈ uIcc 0 s,
            HasDerivAt (fun u : ℝ ↦ Real.exp (-r * u)) (-r * Real.exp (-r * τ)) τ := by
          intro τ _
          have hl : HasDerivAt (fun u : ℝ ↦ -r * u) (-r) τ := by
            simpa using (hasDerivAt_id τ).const_mul (-r)
          convert hl.exp using 1; ring
        have hi : IntervalIntegrable (fun u : ℝ ↦ -r * Real.exp (-r * u)) volume 0 s :=
          (continuous_const.mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 s
        have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
        rw [intervalIntegral.integral_of_le hs, mul_zero, Real.exp_zero] at h1
        exact h1
      rw [hcongr, hint_scalar, hftc, sub_smul, one_smul]
      dsimp only [z]
      abel
    have hz_weak : ∀ (t : ℝ) (phi : G.adjoint.domain), 0 ≤ t →
        ⟪z t - x0, (phi : X)⟫_ℂ =
          ∫ s in Ioc 0 t, (⟪z s, G.adjoint phi⟫_ℂ + ⟪f s, (phi : X)⟫_ℂ) := by
      intro t phi ht
      have hT := realOperator_weak sys.semigroup sys.isComplexLinear x0 t phi ht
      have hD := duhamelIntegral_weak sys.semigroup sys.isComplexLinear hf_l2 t phi ht
      have hsub : z t - x0 =
          (sys.semigroup.realOperator t x0 - x0) + duhamelIntegral sys.semigroup f t := by
        rw [hz_mild t ht]; abel
      rw [hsub, inner_add_left, hT, hD]
      have hint_T : IntegrableOn (fun s ↦ sys.semigroup.realOperator s x0) (Ioc 0 t) volume :=
        ((sys.semigroup.realOperator_continuousOn_Ici x0 |>.mono
          Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hint_D : IntegrableOn (duhamelIntegral sys.semigroup f) (Ioc 0 t) volume :=
        ((duhamelIntegral_continuousOn sys.semigroup hf_l2 |>.mono
          Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hint_f : IntegrableOn f (Ioc 0 t) volume := hf_l2.integrableOn ht
      have hsum := (integral_add (integrable_inner_left hint_T (G.adjoint phi))
        ((integrable_inner_left hint_D (G.adjoint phi)).add
          (integrable_inner_left hint_f (phi : X)))).symm
      refine hsum.trans (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [hz_mild s hs.1.le, inner_add_left]
      ring
    have hint_dom := integral_mem_domain_of_weak sys.semigroup sys.isComplexLinear hz_cont hf_l2
      hz_weak (Nat.cast_nonneg N)
    obtain ⟨hmem_A, hgen_int⟩ := hint_dom
    have hf_eq : (∫ s in Ioc 0 (N : ℝ), f s) = (-r : ℝ) • ∫ s in Ioc 0 (N : ℝ), z s := by
      have heq : f = fun s ↦ (-r) • z s := funext fun s ↦ by
        dsimp only [f, z]; rw [smul_smul]
      rw [heq, integral_smul]
    have hr_sub_gen : (r : ℂ) • (∫ s in Ioc 0 (N : ℝ), z s) -
        G ⟨∫ s in Ioc 0 (N : ℝ), z s, hmem_A⟩ = x0 - z (N : ℝ) := by
      rw [hgen_int, hf_eq]
      have hc : (-r : ℝ) • ∫ s in Ioc 0 (N : ℝ), z s =
          (-(r : ℂ)) • ∫ s in Ioc 0 (N : ℝ), z s := by
        rw [neg_smul, ← algebraMap_smul ℂ r _, Complex.coe_algebraMap, neg_smul]
      rw [hc, neg_smul]
      abel
    have hres_eq : LinearPMap.resolvent G (r : ℂ) (x0 - z (N : ℝ)) =
        ∫ s in Ioc 0 (N : ℝ), z s := by
      rw [← hr_sub_gen]
      exact LinearPMap.resolvent_smul_sub_apply hrA' ⟨_, hmem_A⟩
    let y : ℝ → Y := fun s ↦ Real.exp (-r * s) • y0 s
    have hy_l2 : MemL2Loc y := by
      refine ⟨?_, fun T hT ↦ ?_⟩
      · exact ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).aestronglyMeasurable).smul hy0_l2.1
      · refine (hy0_l2.2 T hT).mono' ?_ ?_
        · have hm : AEStronglyMeasurable y (volume.restrict (Ioi 0)) :=
            ((Real.continuous_exp.comp
              (continuous_const.mul continuous_id :
                Continuous fun s : ℝ ↦ -r * s)).aestronglyMeasurable).smul hy0_l2.1
          exact (hm.norm.pow 2).mono_set (Ioc_subset_Ioi_self : Ioc 0 T ⊆ Ioi 0)
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
            mul_pow]
          have hle1 : Real.exp (-r * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
          have hsq1 : Real.exp (-r * s) ^ 2 ≤ 1 := by nlinarith [Real.exp_pos (-r * s)]
          nlinarith [sq_nonneg ‖y0 s‖]
    have hy_ae : ∀ᵐ s ∂(volume.restrict (Ioi 0)),
        ∃ hx : (sys.semigroup.realOperator s x0 + sys.controlChannel.inputMap s (fun _ ↦ 0) +
          ∫ τ in Ioc 0 s, sys.semigroup.realOperator (s - τ) (f τ)) ∈ sys.obsLambda.domain,
          y s = sys.obsLambda ⟨sys.semigroup.realOperator s x0 +
            sys.controlChannel.inputMap s (fun _ ↦ 0) +
            ∫ τ in Ioc 0 s, sys.semigroup.realOperator (s - τ) (f τ), hx⟩ +
            sys.feedthrough 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hy0_ae] with s hs0 hs_mem
      obtain ⟨hx0, hy0s⟩ := hs_mem
      have hs_nn : 0 ≤ s := le_of_lt hs0
      have hstate_eq : sys.semigroup.realOperator s x0 +
          sys.controlChannel.inputMap s (fun _ ↦ 0) +
          ∫ τ in Ioc 0 s, sys.semigroup.realOperator (s - τ) (f τ) =
          Real.exp (-r * s) • sys.semigroup.realOperator s x0 := by
        rw [sys.controlChannel.inputMap_zero_fun, add_zero]
        exact (hz_mild s hs_nn).symm
      have hx_eq : (sys.semigroup.realOperator s x0 +
          sys.controlChannel.inputMap s (fun _ ↦ 0) +
          ∫ τ in Ioc 0 s, sys.semigroup.realOperator (s - τ) (f τ)) ∈ sys.obsLambda.domain := by
        rw [hstate_eq]
        exact sys.obsLambda.domain.smul_mem (Real.exp (-r * s) : ℂ) hx0
      refine ⟨hx_eq, ?_⟩
      have hsub : (⟨sys.semigroup.realOperator s x0 +
          sys.controlChannel.inputMap s (fun _ ↦ 0) +
          ∫ τ in Ioc 0 s, sys.semigroup.realOperator (s - τ) (f τ), hx_eq⟩ :
          sys.obsLambda.domain) =
          (Real.exp (-r * s) : ℂ) • ⟨sys.semigroup.realOperator s x0, hx0⟩ :=
        Subtype.ext hstate_eq
      rw [hsub, sys.obsLambda.map_smul, map_zero, add_zero, ← hy0s]
      exact (algebraMap_smul ℂ (Real.exp (-r * s)) (y0 s)).symm
    have hmem_int : (∫ s in Ioc 0 (N : ℝ),
        sys.semigroup.realOperator s x0 + sys.controlChannel.inputMap s (fun _ ↦ 0) +
        ∫ τ in Ioc 0 s, sys.semigroup.realOperator (s - τ) (f τ)) ∈ sys.obsLambda.domain := by
      have heq : (∫ s in Ioc 0 (N : ℝ),
          sys.semigroup.realOperator s x0 + sys.controlChannel.inputMap s (fun _ ↦ 0) +
          ∫ τ in Ioc 0 s, sys.semigroup.realOperator (s - τ) (f τ)) =
          ∫ s in Ioc 0 (N : ℝ), z s := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        rw [sys.controlChannel.inputMap_zero_fun, add_zero]
        exact (hz_mild s hs.1.le).symm
      rw [heq]
      exact sys.domain_le_obsLambda hmem_A
    have htraj := sys.traj_obs_integral (Nat.cast_nonneg N) MemL2Loc.zero hf_l2 hy_l2 hy_ae hmem_int
    simp only [map_zero, integral_zero, add_zero] at htraj
    have heq_int : (∫ s in Ioc 0 (N : ℝ),
        sys.semigroup.realOperator s x0 + sys.controlChannel.inputMap s (fun _ ↦ 0) +
        ∫ τ in Ioc 0 s, sys.semigroup.realOperator (s - τ) (f τ)) =
        ∫ s in Ioc 0 (N : ℝ), z s := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [sys.controlChannel.inputMap_zero_fun, add_zero]
      exact (hz_mild s hs.1.le).symm
    have hsub_dom : (⟨∫ s in Ioc 0 (N : ℝ),
        sys.semigroup.realOperator s x0 + sys.controlChannel.inputMap s (fun _ ↦ 0) +
        ∫ τ in Ioc 0 s, sys.semigroup.realOperator (s - τ) (f τ), hmem_int⟩ :
        sys.obsLambda.domain) =
        ⟨LinearPMap.resolvent G (r : ℂ) (x0 - z (N : ℝ)),
          sys.domain_le_obsLambda (LinearPMap.resolvent_mem_domain hrA' _)⟩ := by
      apply Subtype.ext
      exact heq_int.trans hres_eq.symm
    rw [hsub_dom, ← sys.obsResolvent_spec hrA'] at htraj
    have hlhs_eq : sys.obsResolvent (r : ℂ) (x0 - z (N : ℝ)) =
        sys.obsResolvent (r : ℂ) x0 - Real.exp (-r * (N : ℝ)) •
          sys.obsResolvent (r : ℂ) (sys.semigroup.realOperator (N : ℝ) x0) := by
      have hsmul : sys.obsResolvent (r : ℂ) (Real.exp (-r * (N : ℝ)) •
          sys.semigroup.realOperator (N : ℝ) x0) =
          Real.exp (-r * (N : ℝ)) •
            sys.obsResolvent (r : ℂ) (sys.semigroup.realOperator (N : ℝ) x0) := by
        rw [← algebraMap_smul ℂ (Real.exp (-r * (N : ℝ))) _, map_smul, algebraMap_smul]
      dsimp only [z]
      rw [map_sub, hsmul]
    rw [hlhs_eq] at htraj
    rw [htraj]
    have hnorm_int : ‖∫ s in Ioc 0 (N : ℝ), y s‖ ≤ ∫ s in Ioc 0 (N : ℝ), ‖y s‖ :=
      norm_integral_le_integral_norm y
    have hy_norm_eq : (fun s ↦ ‖y s‖) =
        fun s ↦ Real.exp (-(r / 2) * s) * (Real.exp (-(r / 2) * s) * ‖y0 s‖) := by
      ext s
      simp only [y, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc,
        ← Real.exp_add]
      congr 2; ring
    have hg_int : IntegrableOn (fun s ↦ (Real.exp (-(r / 2) * s)) ^ 2) (Ioc 0 (N : ℝ)) volume :=
      ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).pow 2).continuousOn.integrableOn_compact
        isCompact_Icc |>.mono_set Ioc_subset_Icc_self
    have hh_int : IntegrableOn (fun s ↦ (Real.exp (-(r / 2) * s) * ‖y0 s‖) ^ 2)
        (Ioc 0 (N : ℝ)) volume := by
      have hm : AEStronglyMeasurable (fun s ↦ (Real.exp (-(r / 2) * s) * ‖y0 s‖) ^ 2)
          (volume.restrict (Ioc 0 (N : ℝ))) :=
        (((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
            (hy0_l2.1.mono_set
              (Ioc_subset_Ioi_self : Ioc 0 (N : ℝ) ⊆ Ioi 0)).norm).pow 2)
      refine (hy0_l2.integrableOn_norm_sq (Nat.cast_nonneg N)).mono' hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, ← Real.exp_nat_mul]
      have hexp : Real.exp (((2 : ℕ) : ℝ) * (-(r / 2) * s)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; push_cast; nlinarith [hs.1]
      exact mul_le_of_le_one_left (sq_nonneg _) hexp
    have hgh_int : IntegrableOn (fun s ↦ ‖y s‖) (Ioc 0 (N : ℝ)) volume :=
      (hy_l2.integrableOn (Nat.cast_nonneg N)).norm
    rw [hy_norm_eq] at hgh_int
    have hcs := l2_cauchy_schwarz_on hg_int hh_int hgh_int
    rw [← hy_norm_eq] at hcs
    have hI1 : (∫ s in Ioc 0 (N : ℝ), (Real.exp (-(r / 2) * s)) ^ 2) ≤ 1 / r := by
      have heq : (fun s ↦ (Real.exp (-(r / 2) * s)) ^ 2) = fun s ↦ Real.exp (-r * s) := by
        ext s; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [heq]
      have hd : ∀ s ∈ uIcc 0 (N : ℝ),
          HasDerivAt (fun u : ℝ ↦ -(Real.exp (-r * u) / r)) (Real.exp (-r * s)) s := by
        intro s _
        have hl : HasDerivAt (fun u : ℝ ↦ -r * u) (-r) s := by
          simpa using (hasDerivAt_id s).const_mul (-r)
        convert (hl.exp.div_const r).neg using 1
        field_simp
      have hi : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-r * u)) volume 0 (N : ℝ) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 _
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
      rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)] at h1
      rw [h1]
      simp only [mul_zero, Real.exp_zero, sub_neg_eq_add]
      have hnn : 0 ≤ Real.exp (-r * (N : ℝ)) / r := div_nonneg (Real.exp_pos _).le hr_pos.le
      linarith
    have hI2 : (∫ s in Ioc 0 (N : ℝ), (Real.exp (-(r / 2) * s) * ‖y0 s‖) ^ 2) ≤
        2 * (C_obs * MA * ‖x0‖) ^ 2 := by
      have heq : (fun s ↦ (Real.exp (-(r / 2) * s) * ‖y0 s‖) ^ 2) =
          fun s ↦ Real.exp (-r * s) * ‖y0 s‖ ^ 2 := by
        ext s; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      rw [heq]
      have hint_main : IntegrableOn (fun s ↦ Real.exp (-r * s) * ‖y0 s‖ ^ 2)
          (Ioc 0 (N : ℝ)) volume := by
        rw [← heq]; exact hh_int
      have hsum_step : ∀ k : ℕ, k ≤ N →
          ∫ s in Ioc 0 (k : ℝ), Real.exp (-r * s) * ‖y0 s‖ ^ 2 ≤
            (C_obs * MA * ‖x0‖) ^ 2 *
              ∑ n ∈ Finset.range k, (Real.exp (-(r - 2 * ωA))) ^ n := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          have hk_le : k ≤ N := Nat.le_of_succ_le hk
          have hsplit := setIntegral_Ioc_split_local
            (fun s ↦ Real.exp (-r * s) * ‖y0 s‖ ^ 2) (Nat.cast_nonneg k)
            (by linarith : (k : ℝ) ≤ k + 1)
            (hint_main.mono_set (Ioc_subset_Ioc_right (by exact_mod_cast hk)))
          have hsub_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          have hterm : ∫ s in Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ), Real.exp (-r * s) * ‖y0 s‖ ^ 2 ≤
              (C_obs * MA * ‖x0‖) ^ 2 * (Real.exp (-(r - 2 * ωA))) ^ k := by
            have hmono : ∫ s in Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ), Real.exp (-r * s) * ‖y0 s‖ ^ 2 ≤
                ∫ s in Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ), Real.exp (-r * (k : ℝ)) * ‖y0 s‖ ^ 2 := by
              refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun s hs ↦ ?_
              · exact hint_main.mono_set (Ioc_subset_Ioc (Nat.cast_nonneg k)
                  (by exact_mod_cast hk))
              · exact (hy0_l2.2 ((k + 1 : ℕ) : ℝ) (by positivity)).mono_set
                  (Ioc_subset_Ioc_left (Nat.cast_nonneg k)) |>.const_mul _
              · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                exact Real.exp_le_exp.mpr (by nlinarith [hs.1])
            rw [integral_const_mul] at hmono
            have hobs := obs_l2_interval_nat sys hunf hgrowth x0 hy0_l2 hy0_ae k
            have hle := hmono.trans (mul_le_mul_of_nonneg_left hobs (Real.exp_pos _).le)
            have hpow : Real.exp (-r * (k : ℝ)) *
                (C_obs * MA * Real.exp (ωA * (k : ℝ)) * ‖x0‖) ^ 2 =
                (C_obs * MA * ‖x0‖) ^ 2 * (Real.exp (-(r - 2 * ωA))) ^ k := by
              rw [mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
              have hre : Real.exp (-r * (k : ℝ)) * Real.exp (((2 : ℕ) : ℝ) * (ωA * (k : ℝ))) =
                  Real.exp ((k : ℝ) * -(r - 2 * ωA)) := by
                rw [← Real.exp_add]; congr 1; push_cast; ring
              calc Real.exp (-r * (k : ℝ)) *
                    (C_obs ^ 2 * MA ^ 2 *
                      Real.exp (((2 : ℕ) : ℝ) * (ωA * (k : ℝ))) * ‖x0‖ ^ 2)
                  = (C_obs * MA * ‖x0‖) ^ 2 *
                      (Real.exp (-r * (k : ℝ)) *
                        Real.exp (((2 : ℕ) : ℝ) * (ωA * (k : ℝ)))) := by ring
                _ = (C_obs * MA * ‖x0‖) ^ 2 * Real.exp ((k : ℝ) * -(r - 2 * ωA)) := by
                      rw [hre]
            exact hle.trans_eq hpow
          have hih := ih hk_le
          rw [Finset.sum_range_succ, mul_add]
          calc ∫ t in Ioc 0 ((k + 1 : ℕ) : ℝ), Real.exp (-r * t) * ‖y0 t‖ ^ 2
              = ∫ t in Ioc 0 ((k : ℝ) + 1), Real.exp (-r * t) * ‖y0 t‖ ^ 2 := by rw [hsub_cast]
            _ = (∫ t in Ioc 0 (k : ℝ), Real.exp (-r * t) * ‖y0 t‖ ^ 2) +
                  ∫ t in Ioc (k : ℝ) ((k : ℝ) + 1), Real.exp (-r * t) * ‖y0 t‖ ^ 2 :=
                  hsplit.symm
            _ = (∫ t in Ioc 0 (k : ℝ), Real.exp (-r * t) * ‖y0 t‖ ^ 2) +
                  ∫ t in Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ), Real.exp (-r * t) * ‖y0 t‖ ^ 2 := by
                  rw [hsub_cast]
            _ ≤ (C_obs * MA * ‖x0‖) ^ 2 * ∑ n ∈ Finset.range k, (Real.exp (-(r - 2 * ωA))) ^ n +
                  (C_obs * MA * ‖x0‖) ^ 2 * (Real.exp (-(r - 2 * ωA))) ^ k :=
                  add_le_add hih hterm
      have hgeom : ∑ n ∈ Finset.range N, (Real.exp (-(r - 2 * ωA))) ^ n ≤ 2 := by
        have hr_ge : 1 ≤ r - 2 * ωA := by linarith
        have hexp_le : Real.exp (-(r - 2 * ωA)) ≤ 1 / 2 := by
          have h1 : Real.exp (-(r - 2 * ωA)) ≤ Real.exp (-1) :=
            Real.exp_le_exp.mpr (by linarith)
          have h2 : Real.exp (-1 : ℝ) < 1 / 2 := by
            rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos 1) (by norm_num)]
            linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
          linarith
        have hpow_le : ∀ n : ℕ, (Real.exp (-(r - 2 * ωA))) ^ n ≤ (1 / 2 : ℝ) ^ n := fun n ↦
          pow_le_pow_left₀ (Real.exp_pos _).le hexp_le n
        have hsum_le : ∑ n ∈ Finset.range N, (Real.exp (-(r - 2 * ωA))) ^ n ≤
            ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n :=
          Finset.sum_le_sum fun n _ ↦ hpow_le n
        have hgeom_eq : ∀ M : ℕ, ∑ n ∈ Finset.range M, (1 / 2 : ℝ) ^ n =
            2 - 2 * (1 / 2 : ℝ) ^ M := by
          intro M
          induction M with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, ih, pow_succ]
            ring
        have hgN := hgeom_eq N
        linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) N]
      calc ∫ s in Ioc 0 (N : ℝ), Real.exp (-r * s) * ‖y0 s‖ ^ 2
          ≤ (C_obs * MA * ‖x0‖) ^ 2 *
              ∑ n ∈ Finset.range N, (Real.exp (-(r - 2 * ωA))) ^ n := hsum_step N le_rfl
        _ ≤ (C_obs * MA * ‖x0‖) ^ 2 * 2 :=
            mul_le_mul_of_nonneg_left hgeom (sq_nonneg _)
        _ = 2 * (C_obs * MA * ‖x0‖) ^ 2 := by ring
    have hprod_sq : (∫ s in Ioc 0 (N : ℝ), ‖y s‖) ^ 2 ≤
        (Real.sqrt 2 * C_obs * MA / Real.sqrt r * ‖x0‖) ^ 2 := by
      calc (∫ s in Ioc 0 (N : ℝ), ‖y s‖) ^ 2
          ≤ (∫ s in Ioc 0 (N : ℝ), (Real.exp (-(r / 2) * s)) ^ 2) *
              ∫ s in Ioc 0 (N : ℝ), (Real.exp (-(r / 2) * s) * ‖y0 s‖) ^ 2 := hcs
        _ ≤ (1 / r) * (2 * (C_obs * MA * ‖x0‖) ^ 2) :=
            mul_le_mul hI1 hI2 (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
        _ = (Real.sqrt 2 * C_obs * MA / Real.sqrt r * ‖x0‖) ^ 2 := by
            simp only [mul_pow, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2),
              Real.sq_sqrt hr_pos.le]
            ring
    have hsqrt := Real.sqrt_le_sqrt hprod_sq
    rw [Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt
    exact hnorm_int.trans hsqrt
  have htend : Tendsto (fun N : ℕ ↦
      Real.exp (-r * (N : ℝ)) • sys.obsResolvent (r : ℂ)
        (sys.semigroup.realOperator (N : ℝ) x0)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ N : ℕ,
        ‖Real.exp (-r * (N : ℝ)) • sys.obsResolvent (r : ℂ)
            (sys.semigroup.realOperator (N : ℝ) x0)‖ ≤
          (‖sys.obsResolvent (r : ℂ)‖ * MA * ‖x0‖) * (Real.exp (-(r - ωA))) ^ N := by
      intro N
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have h1 := (sys.obsResolvent (r : ℂ)).le_opNorm (sys.semigroup.realOperator (N : ℝ) x0)
      have h2 := (sys.semigroup.realOperator (N : ℝ)).le_opNorm x0 |>.trans
        (mul_le_mul_of_nonneg_right (hgrowth.bound (N : ℝ) (Nat.cast_nonneg N)) (norm_nonneg x0))
      have h3 := (mul_le_mul_of_nonneg_left h2 (norm_nonneg (sys.obsResolvent (r : ℂ))))
      have hle := mul_le_mul_of_nonneg_left (h1.trans h3) (Real.exp_pos (-r * (N : ℝ))).le
      refine hle.trans_eq ?_
      rw [← Real.exp_nat_mul]
      have hexp : Real.exp (-r * (N : ℝ)) * Real.exp (ωA * (N : ℝ)) =
          Real.exp ((N : ℝ) * -(r - ωA)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-r * (N : ℝ)) *
            (‖sys.obsResolvent (r : ℂ)‖ * (MA * Real.exp (ωA * (N : ℝ)) * ‖x0‖))
          = (‖sys.obsResolvent (r : ℂ)‖ * MA * ‖x0‖) *
              (Real.exp (-r * (N : ℝ)) * Real.exp (ωA * (N : ℝ))) := by ring
        _ = (‖sys.obsResolvent (r : ℂ)‖ * MA * ‖x0‖) * Real.exp ((N : ℝ) * -(r - ωA)) := by
            rw [hexp]
    have hexp_lt1 : Real.exp (-(r - ωA)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have ht0 : Tendsto (fun N : ℕ ↦ (‖sys.obsResolvent (r : ℂ)‖ * MA * ‖x0‖) *
        (Real.exp (-(r - ωA))) ^ N) atTop (nhds 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hexp_lt1))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht0
      (fun _ ↦ norm_nonneg _) hbound
  have hlim_norm : Tendsto (fun N : ℕ ↦
      ‖sys.obsResolvent (r : ℂ) x0 - Real.exp (-r * (N : ℝ)) • sys.obsResolvent (r : ℂ)
        (sys.semigroup.realOperator (N : ℝ) x0)‖) atTop
      (nhds ‖sys.obsResolvent (r : ℂ) x0‖) := by
    have hsub := (tendsto_const_nhds (x := sys.obsResolvent (r : ℂ) x0)).sub htend
    simpa only [sub_zero] using hsub.norm
  exact le_of_tendsto hlim_norm (Eventually.of_forall hbound_N)

/-- $\lim_{r \to +\infty} \|C_\Lambda R(r, A)\| = 0$. -/
theorem RegularLinearSystem.tendsto_norm_obsResolvent_atTop (sys : RegularLinearSystem X U Y) :
    Tendsto (fun r : ℝ ↦ ‖sys.obsResolvent (r : ℂ)‖) atTop (nhds 0) := by
  obtain ⟨ω0, C_res, hC_nn, hb⟩ := sys.obsResolvent_norm_le_div_sqrt
  have ht_div : Tendsto (fun r : ℝ ↦ C_res / Real.sqrt r) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_div
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (max (2 * ω0 + 1) 1)] with r hr
  exact (hb r hr).2

end RegularKernelEstimates

/-! ### 2. Small-Time State-Input Observation $L^2$ Bound -/

section SmallTimeStateInput

variable {X U Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

omit [InnerProductSpace ℂ Y] [CompleteSpace Y] in
private theorem l2_triangle_sq_le {E : Set ℝ} {a b c : ℝ → Y}
    (ha : IntegrableOn (fun t ↦ ‖a t‖ ^ 2) E volume)
    (hb : IntegrableOn (fun t ↦ ‖b t‖ ^ 2) E volume)
    (hc : IntegrableOn (fun t ↦ ‖c t‖ ^ 2) E volume)
    (hab_meas : IntegrableOn (fun t ↦ ‖a t‖ * ‖b t‖) E volume)
    (hceq : ∀ᵐ t ∂(volume.restrict E), c t = a t + b t) :
    Real.sqrt (∫ t in E, ‖c t‖ ^ 2) ≤
      Real.sqrt (∫ t in E, ‖a t‖ ^ 2) + Real.sqrt (∫ t in E, ‖b t‖ ^ 2) := by
  have hcs := l2_cauchy_schwarz_on ha hb hab_meas
  have hcs_sqrt : ∫ t in E, ‖a t‖ * ‖b t‖ ≤
      Real.sqrt (∫ t in E, ‖a t‖ ^ 2) * Real.sqrt (∫ t in E, ‖b t‖ ^ 2) := by
    have hsq := Real.sqrt_le_sqrt hcs
    rwa [Real.sqrt_sq (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq
  have hle_pt : ∀ᵐ t ∂(volume.restrict E),
      ‖c t‖ ^ 2 ≤ ‖a t‖ ^ 2 + 2 * (‖a t‖ * ‖b t‖) + ‖b t‖ ^ 2 := by
    filter_upwards [hceq] with t ht
    rw [ht]
    have htri := norm_add_le (a t) (b t)
    nlinarith [norm_nonneg (a t + b t), norm_nonneg (a t), norm_nonneg (b t)]
  have hint_rhs : IntegrableOn (fun t ↦ ‖a t‖ ^ 2 + 2 * (‖a t‖ * ‖b t‖) + ‖b t‖ ^ 2) E volume :=
    (ha.add (hab_meas.const_mul 2)).add hb
  have hint_le : ∫ t in E, ‖c t‖ ^ 2 ≤
      (Real.sqrt (∫ t in E, ‖a t‖ ^ 2) + Real.sqrt (∫ t in E, ‖b t‖ ^ 2)) ^ 2 := by
    calc ∫ t in E, ‖c t‖ ^ 2
        ≤ ∫ t in E, (‖a t‖ ^ 2 + 2 * (‖a t‖ * ‖b t‖) + ‖b t‖ ^ 2) :=
          integral_mono_ae hc hint_rhs hle_pt
      _ = (∫ t in E, ‖a t‖ ^ 2) + 2 * (∫ t in E, ‖a t‖ * ‖b t‖) + ∫ t in E, ‖b t‖ ^ 2 := by
          have h1 : (∫ t in E, (‖a t‖ ^ 2 + 2 * (‖a t‖ * ‖b t‖)) + ‖b t‖ ^ 2) =
              (∫ t in E, ‖a t‖ ^ 2 + 2 * (‖a t‖ * ‖b t‖)) + ∫ t in E, ‖b t‖ ^ 2 :=
            integral_add (ha.add (hab_meas.const_mul 2)) hb
          have h2 : (∫ t in E, ‖a t‖ ^ 2 + 2 * (‖a t‖ * ‖b t‖)) =
              (∫ t in E, ‖a t‖ ^ 2) + ∫ t in E, 2 * (‖a t‖ * ‖b t‖) :=
            integral_add ha (hab_meas.const_mul 2)
          rw [h1, h2, integral_const_mul]
      _ ≤ (∫ t in E, ‖a t‖ ^ 2) +
            2 * (Real.sqrt (∫ t in E, ‖a t‖ ^ 2) * Real.sqrt (∫ t in E, ‖b t‖ ^ 2)) +
            ∫ t in E, ‖b t‖ ^ 2 := by linarith
      _ = (Real.sqrt (∫ t in E, ‖a t‖ ^ 2) + Real.sqrt (∫ t in E, ‖b t‖ ^ 2)) ^ 2 := by
          rw [add_pow_two, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
            Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
          ring
  have hs := Real.sqrt_le_sqrt hint_le
  rwa [Real.sqrt_sq (by positivity)] at hs

omit [InnerProductSpace ℂ Y] [CompleteSpace Y] in
private theorem integrableOn_norm_mul_of_sq {E : Set ℝ} {a b : ℝ → Y}
    (ha_m : AEStronglyMeasurable a (volume.restrict E))
    (hb_m : AEStronglyMeasurable b (volume.restrict E))
    (ha : IntegrableOn (fun t ↦ ‖a t‖ ^ 2) E volume)
    (hb : IntegrableOn (fun t ↦ ‖b t‖ ^ 2) E volume) :
    IntegrableOn (fun t ↦ ‖a t‖ * ‖b t‖) E volume := by
  refine ((ha.add hb).const_mul (1 / 2)).mono' (ha_m.norm.mul hb_m.norm) ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  dsimp only [Pi.mul_apply, Pi.add_apply]
  nlinarith [sq_nonneg (‖a t‖ - ‖b t‖)]

omit [InnerProductSpace ℂ X] [CompleteSpace X] in
private theorem simpleFunc_memL2Loc (g : SimpleFunc ℝ X) : MemL2Loc (g : ℝ → X) := by
  refine ⟨g.aestronglyMeasurable, fun T hT ↦ ?_⟩
  let hne : g.range.Nonempty := ⟨g 0, SimpleFunc.mem_range.mpr ⟨0, rfl⟩⟩
  let M : ℝ := g.range.sup' hne fun v ↦ ‖v‖ ^ 2
  refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M)).mono'
    (g.aestronglyMeasurable.norm.pow 2) ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact Finset.le_sup' (fun v : X ↦ ‖v‖ ^ 2) (SimpleFunc.mem_range.mpr ⟨t, rfl⟩)

private theorem integrable_finset_sum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h_eq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [h_eq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] in
private theorem simpleFunc_decomp {E : Type*} [NormedAddCommGroup E]
    (g : SimpleFunc ℝ X) (F : ℝ → X → E) (t s : ℝ) :
    F (t - s) (g s) = ∑ v ∈ g.range, (g ⁻¹' {v}).indicator (fun r ↦ F (t - r) v) s := by
  classical
  have hmem : g s ∈ g.range := SimpleFunc.mem_range.mpr ⟨s, rfl⟩
  calc F (t - s) (g s)
      = ∑ v ∈ g.range, (if v = g s then F (t - s) v else 0) := by
          simp only [Finset.sum_ite_eq', hmem, ↓reduceIte]
    _ = ∑ v ∈ g.range, (g ⁻¹' {v}).indicator (fun r ↦ F (t - r) v) s := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases hs : v = g s
          · have hs' : s ∈ g ⁻¹' {v} := hs.symm
            rw [Set.indicator_of_mem hs']
            simp only [hs, ↓reduceIte]
          · have hs' : s ∉ g ⁻¹' {v} := fun h ↦ hs h.symm
            rw [Set.indicator_of_notMem hs']
            simp only [hs, ↓reduceIte]

private theorem simpleFunc_duhamel_obs_bound (sys : RegularLinearSystem X U Y)
    {C_obs : ℝ} (_hCobs_nn : 0 ≤ C_obs)
    (hunf : ∀ x0 : X, ∃ y : ℝ → Y, MemL2Loc y ∧
      (∀ᵐ t ∂(volume.restrict (Ioi 0)),
        ∃ hx : sys.semigroup.realOperator t x0 ∈ sys.obsLambda.domain,
          y t = sys.obsLambda ⟨sys.semigroup.realOperator t x0, hx⟩) ∧
      ∫ t in Ioc 0 1, ‖y t‖ ^ 2 ≤ C_obs ^ 2 * ‖x0‖ ^ 2)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ1 : δ ≤ 1)
    (g : SimpleFunc ℝ X) (hg_dom : ∀ v ∈ g.range, v ∈ sys.generator.domain) :
    ∃ yg : ℝ → Y, MemL2Loc yg ∧
      (∀ᵐ t ∂(volume.restrict (Ioc 0 δ)),
        ∃ hx : (∫ s in Ioc 0 t, sys.semigroup.realOperator (t - s) (g s)) ∈
          sys.obsLambda.domain,
          yg t = sys.obsLambda
            ⟨∫ s in Ioc 0 t, sys.semigroup.realOperator (t - s) (g s), hx⟩) ∧
      ∫ t in Ioc 0 δ, ‖yg t‖ ^ 2 ≤ δ * C_obs ^ 2 * ∫ s in Ioc 0 δ, ‖g s‖ ^ 2 := by
  classical
  obtain ⟨ωA, _, hbA⟩ := sys.semigroup.existsGrowthBound
  let lam0 : ℝ := max ωA 0 + 1
  have hlam0_re : ωA < ((lam0 : ℂ)).re := by simp [lam0]; linarith [le_max_left ωA 0]
  let G := sys.semigroup.complexGenerator sys.isComplexLinear
  have hG_eq : sys.generator = G := sys.generator_def
  have hlam0_res : (lam0 : ℂ) ∈ LinearPMap.resolventSet G :=
    sys.semigroup.mem_resolventSet_complexGenerator sys.isComplexLinear hbA hlam0_re
  let Rlam : X →L[ℂ] X := LinearPMap.resolvent G (lam0 : ℂ)
  let Clam : X →L[ℂ] Y := sys.obsResolvent (lam0 : ℂ)
  let Afun : X → X := fun v ↦
    if hv : v ∈ G.domain then G ⟨v, hv⟩ else 0
  let q_arg : ℝ → X → X := fun u v ↦
    (lam0 : ℂ) • sys.semigroup.realOperator u v - sys.semigroup.realOperator u (Afun v)
  let q_fun : ℝ → X → Y := fun u v ↦ Clam (q_arg u v)
  have horb_cont : ∀ v : X, Continuous (fun u : ℝ ↦ sys.semigroup.realOperator u v) :=
    fun v ↦ sys.semigroup.continuous_realOperator_apply v
  have hq_arg_cont : ∀ v : X, Continuous (fun u : ℝ ↦ q_arg u v) := fun v ↦
    (continuous_const.smul (horb_cont v)).sub (horb_cont (Afun v))
  have hq_cont : ∀ v : X, Continuous (fun u : ℝ ↦ q_fun u v) := fun v ↦
    Clam.continuous.comp (hq_arg_cont v)
  have hT_dom : ∀ (u : ℝ) {v : X}, v ∈ G.domain →
      sys.semigroup.realOperator u v ∈ G.domain := fun u {v} hv ↦ by
    have hv' : v ∈ G.domain := hv
    change v ∈ (sys.semigroup.complexGenerator sys.isComplexLinear).domain at hv'
    rw [sys.semigroup.complexGenerator_domain, sys.semigroup.mem_complexDomain_iff] at hv'
    change sys.semigroup.realOperator u v ∈
      (sys.semigroup.complexGenerator sys.isComplexLinear).domain
    rw [sys.semigroup.complexGenerator_domain, sys.semigroup.mem_complexDomain_iff]
    exact sys.semigroup.realOperator_mem_domain hv'
  have hT_gen : ∀ (u : ℝ) {v : X} (hv : v ∈ G.domain),
      G ⟨sys.semigroup.realOperator u v, hT_dom u hv⟩ =
        sys.semigroup.realOperator u (G ⟨v, hv⟩) := fun u {v} hv ↦ by
    have hv' : v ∈ G.domain := hv
    change v ∈ (sys.semigroup.complexGenerator sys.isComplexLinear).domain at hv'
    rw [sys.semigroup.complexGenerator_domain, sys.semigroup.mem_complexDomain_iff] at hv'
    change (sys.semigroup.complexGenerator sys.isComplexLinear) ⟨_, hT_dom u hv⟩ =
      sys.semigroup.realOperator u
        ((sys.semigroup.complexGenerator sys.isComplexLinear) ⟨v, hv⟩)
    rw [sys.semigroup.complexGenerator_apply,
      sys.semigroup.complexGenerator_apply sys.isComplexLinear ⟨v, hv⟩]
    exact sys.semigroup.realOperator_generator_map (s := u) ⟨v, hv'⟩
  have hRlam_q : ∀ (u : ℝ) {v : X}, v ∈ G.domain →
      Rlam (q_arg u v) = sys.semigroup.realOperator u v := fun u {v} hv ↦ by
    have hA : Afun v = G ⟨v, hv⟩ := by simp only [Afun, hv, ↓reduceDIte]
    have hq : q_arg u v = (lam0 : ℂ) • sys.semigroup.realOperator u v -
        G ⟨sys.semigroup.realOperator u v, hT_dom u hv⟩ := by
      dsimp [q_arg]; rw [hA, hT_gen u hv]
    rw [hq]
    exact LinearPMap.resolvent_smul_sub_apply hlam0_res ⟨_, hT_dom u hv⟩
  have hq_obs : ∀ (u : ℝ) {v : X} (hv : v ∈ G.domain),
      q_fun u v = sys.obsLambda ⟨sys.semigroup.realOperator u v,
        sys.domain_le_obsLambda (hT_dom u hv)⟩ := fun u {v} hv ↦ by
    dsimp [q_fun, Clam]
    rw [sys.obsResolvent_spec hlam0_res (q_arg u v)]
    exact congrArg sys.obsLambda (Subtype.ext (hRlam_q u hv))
  have hq_l2_v : ∀ v ∈ g.range, ∫ u in Ioc 0 1, ‖q_fun u v‖ ^ 2 ≤ C_obs ^ 2 * ‖v‖ ^ 2 := by
    intro v hv_mem
    have hv : v ∈ G.domain := by rw [← hG_eq]; exact hg_dom v hv_mem
    obtain ⟨yv, _, hy_ae, hy_bd⟩ := hunf v
    have hcongr : ∀ᵐ u ∂(volume.restrict (Ioc 0 1)), ‖q_fun u v‖ ^ 2 = ‖yv u‖ ^ 2 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0) hy_ae] with u hu
      obtain ⟨hx, hyeq⟩ := hu
      rw [hq_obs u hv, hyeq]
    calc ∫ u in Ioc 0 1, ‖q_fun u v‖ ^ 2
        = ∫ u in Ioc 0 1, ‖yv u‖ ^ 2 := integral_congr_ae hcongr
      _ ≤ C_obs ^ 2 * ‖v‖ ^ 2 := hy_bd
  have hint_q_arg : ∀ t : ℝ, 0 ≤ t →
      IntegrableOn (fun s ↦ q_arg (t - s) (g s)) (Ioc 0 t) volume := by
    intro t _
    have hfun : (fun s ↦ q_arg (t - s) (g s)) =
        fun s ↦ ∑ v ∈ g.range, (g ⁻¹' {v}).indicator (fun r ↦ q_arg (t - r) v) s :=
      funext fun s ↦ simpleFunc_decomp g q_arg t s
    rw [hfun]
    refine integrable_finset_sum' g.range fun v _ ↦ ?_
    have hc : Continuous (fun r : ℝ ↦ q_arg (t - r) v) :=
      (hq_arg_cont v).comp (continuous_const.sub continuous_id)
    exact ((hc.integrableOn_Icc (a := 0) (b := t)).mono_set Ioc_subset_Icc_self).indicator
      (g.measurableSet_fiber v)
  have hint_T : ∀ t : ℝ, 0 ≤ t →
      IntegrableOn (fun s ↦ sys.semigroup.realOperator (t - s) (g s)) (Ioc 0 t) volume := by
    intro t ht
    have hcongr : (fun s ↦ sys.semigroup.realOperator (t - s) (g s)) =
        fun s ↦ Rlam (q_arg (t - s) (g s)) :=
      funext fun s ↦ (hRlam_q (t - s) (by
        rw [← hG_eq]; exact hg_dom (g s) (SimpleFunc.mem_range.mpr ⟨s, rfl⟩))).symm
    rw [hcongr]
    exact Rlam.integrable_comp (hint_q_arg t ht)
  let yg : ℝ → Y := fun t ↦ ∫ s in Ioc 0 t, q_fun (t - s) (g s)
  have hy_prod_int : ∀ T : ℝ, 0 ≤ T →
      IntegrableOn (fun p : ℝ × ℝ ↦ q_fun (p.1 - p.2) (g p.2))
        (Ioc 0 T ×ˢ Ioc 0 T) (volume.prod volume) := by
    intro T _
    have hfun : (fun p : ℝ × ℝ ↦ q_fun (p.1 - p.2) (g p.2)) =
        fun p ↦ ∑ v ∈ g.range,
          (Prod.snd ⁻¹' (g ⁻¹' {v})).indicator (fun q : ℝ × ℝ ↦ q_fun (q.1 - q.2) v) p := by
      ext p; exact simpleFunc_decomp g q_fun p.1 p.2
    rw [hfun]
    refine integrable_finset_sum' g.range fun v _ ↦ ?_
    have hc : Continuous (fun q : ℝ × ℝ ↦ q_fun (q.1 - q.2) v) :=
      (hq_cont v).comp (continuous_fst.sub continuous_snd)
    have hcomp : IsCompact (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T) := isCompact_Icc.prod isCompact_Icc
    exact ((hc.continuousOn.integrableOn_compact hcomp).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).indicator
      ((g.measurableSet_fiber v).preimage measurable_snd)
  have hy_l2 : MemL2Loc yg := by
    let tri : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
    have htri_meas : MeasurableSet tri := measurableSet_le measurable_snd measurable_fst
    have hy_meas_on : ∀ T : ℝ, 0 < T → AEStronglyMeasurable yg (volume.restrict (Ioc 0 T)) := by
      intro T hT
      let μT : Measure ℝ := volume.restrict (Ioc 0 T)
      have hprod_eq : (μT.prod μT) = (volume.prod volume).restrict (Ioc 0 T ×ˢ Ioc 0 T) := by
        dsimp only [μT]; rw [Measure.prod_restrict]
      have hint_tri :
          Integrable (fun p : ℝ × ℝ ↦ tri.indicator (fun q ↦ q_fun (q.1 - q.2) (g q.2)) p)
          (μT.prod μT) := by
        rw [hprod_eq]
        exact (hy_prod_int T hT.le).integrable.indicator htri_meas
      have hleft := hint_tri.integral_prod_left
      refine hleft.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hset : Ioc 0 T ∩ Iic t = Ioc 0 t := by
        ext s; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
        exact ⟨fun ⟨⟨hs0, _⟩, hst⟩ ↦ ⟨hs0, hst⟩, fun ⟨hs0, hst⟩ ↦ ⟨⟨hs0, hst.trans ht.2⟩, hst⟩⟩
      have h_eq : ∀ s : ℝ, tri.indicator (fun q ↦ q_fun (q.1 - q.2) (g q.2)) (t, s) =
          (Iic t).indicator (fun s ↦ q_fun (t - s) (g s)) s := fun _ ↦ rfl
      simp_rw [h_eq]
      rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        inter_comm, hset]
    have h_iUnion : (Ioi (0 : ℝ)) = ⋃ n : ℕ, Ioc 0 ((n + 1 : ℕ) : ℝ) := by
      ext t; simp only [mem_Ioi, mem_iUnion, mem_Ioc]
      constructor
      · intro ht
        obtain ⟨n, hn⟩ := exists_nat_ge t
        exact ⟨n, ht, hn.trans (by exact_mod_cast Nat.le_succ n)⟩
      · rintro ⟨_, ht, _⟩; exact ht
    have hy_aesm : AEStronglyMeasurable yg (volume.restrict (Ioi 0)) := by
      rw [h_iUnion, aestronglyMeasurable_iUnion_iff]
      intro n
      exact hy_meas_on ((n + 1 : ℕ) : ℝ) (by positivity)
    refine ⟨hy_aesm, fun T hT ↦ ?_⟩
    have hy_bd_unif : ∃ M : ℝ, 0 ≤ M ∧ ∀ (t s : ℝ), t ∈ Ioc 0 T → s ∈ Ioc 0 t →
        ‖q_fun (t - s) (g s)‖ ≤ M := by
      have hmax : ∀ v : X, ∃ Mv : ℝ, 0 ≤ Mv ∧ ∀ u ∈ Icc 0 T, ‖q_fun u v‖ ≤ Mv := by
        intro v
        obtain ⟨Mv, hMv⟩ := (isCompact_Icc : IsCompact (Icc 0 T)).bddAbove_image
          ((hq_cont v).norm.continuousOn)
        refine ⟨max Mv 0, le_max_right _ _, fun u hu ↦ ?_⟩
        exact (hMv ⟨u, hu, rfl⟩).trans (le_max_left _ _)
      choose Mv hMv_nn hMv_bd using hmax
      have hg0_mem : g 0 ∈ g.range := SimpleFunc.mem_range.mpr ⟨0, rfl⟩
      let M : ℝ := g.range.sup' ⟨g 0, hg0_mem⟩ Mv
      refine ⟨M, (hMv_nn (g 0)).trans (Finset.le_sup' Mv hg0_mem), fun t s ht hs ↦ ?_⟩
      have hu : t - s ∈ Icc 0 T := ⟨sub_nonneg.mpr hs.2, by linarith [ht.2, hs.1]⟩
      exact (hMv_bd (g s) (t - s) hu).trans
        (Finset.le_sup' Mv (SimpleFunc.mem_range.mpr ⟨s, rfl⟩))
    obtain ⟨M, hM_nn, hM_bd⟩ := hy_bd_unif
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (T * M) ^ 2)).mono'
      ((hy_meas_on T hT).norm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hnorm : ‖yg t‖ ≤ T * M := by
      have hint_q : IntegrableOn (fun s ↦ q_fun (t - s) (g s)) (Ioc 0 t) volume :=
        Clam.integrable_comp (hint_q_arg t ht.1.le)
      have hle_const : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)), ‖q_fun (t - s) (g s)‖ ≤ M := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hM_bd t s ht hs
      have hmono := integral_mono_ae hint_q.norm
        (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M)) hle_const
      rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal ht.1.le, smul_eq_mul] at hmono
      calc ‖yg t‖
          ≤ ∫ s in Ioc 0 t, ‖q_fun (t - s) (g s)‖ := norm_integral_le_integral_norm _
        _ ≤ t * M := hmono
        _ ≤ T * M := mul_le_mul_of_nonneg_right ht.2 hM_nn
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hy_ae : ∀ᵐ t ∂(volume.restrict (Ioc 0 δ)),
      ∃ hx : (∫ s in Ioc 0 t, sys.semigroup.realOperator (t - s) (g s)) ∈
        sys.obsLambda.domain,
        yg t = sys.obsLambda
          ⟨∫ s in Ioc 0 t, sys.semigroup.realOperator (t - s) (g s), hx⟩ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hcomm_Rlam : (∫ s in Ioc 0 t, sys.semigroup.realOperator (t - s) (g s)) =
        Rlam (∫ s in Ioc 0 t, q_arg (t - s) (g s)) := by
      calc ∫ s in Ioc 0 t, sys.semigroup.realOperator (t - s) (g s)
          = ∫ s in Ioc 0 t, Rlam (q_arg (t - s) (g s)) :=
              setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
                (hRlam_q (t - s) (by
                  rw [← hG_eq]
                  exact hg_dom (g s) (SimpleFunc.mem_range.mpr ⟨s, rfl⟩))).symm
        _ = Rlam (∫ s in Ioc 0 t, q_arg (t - s) (g s)) :=
              Rlam.integral_comp_comm (hint_q_arg t ht.1.le)
    have hdom_x : (∫ s in Ioc 0 t, sys.semigroup.realOperator (t - s) (g s)) ∈
        sys.obsLambda.domain := by
      rw [hcomm_Rlam]
      exact sys.domain_le_obsLambda (LinearPMap.resolvent_mem_domain hlam0_res _)
    refine ⟨hdom_x, ?_⟩
    have hobs_eq : sys.obsLambda
        ⟨∫ s in Ioc 0 t, sys.semigroup.realOperator (t - s) (g s), hdom_x⟩ =
        Clam (∫ s in Ioc 0 t, q_arg (t - s) (g s)) := by
      dsimp [Clam]
      rw [sys.obsResolvent_spec hlam0_res]
      exact congrArg sys.obsLambda (Subtype.ext hcomm_Rlam)
    rw [hobs_eq]
    exact Clam.integral_comp_comm (hint_q_arg t ht.1.le)
  refine ⟨yg, hy_l2, hy_ae, ?_⟩
  let μδ : Measure ℝ := volume.restrict (Ioc 0 δ)
  let tri : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have htri_meas : MeasurableSet tri := measurableSet_le measurable_snd measurable_fst
  let K0 : ℝ × ℝ → ℝ := fun p ↦ ‖q_fun (p.1 - p.2) (g p.2)‖ ^ 2
  let K2 : ℝ → ℝ → ℝ := fun t s ↦ tri.indicator K0 (t, s)
  have hK0_int : Integrable K0 (μδ.prod μδ) := by
    have hprod_eq : (μδ.prod μδ) = (volume.prod volume).restrict (Ioc 0 δ ×ˢ Ioc 0 δ) := by
      dsimp only [μδ]; rw [Measure.prod_restrict]
    rw [hprod_eq]
    have hfun : K0 = fun p ↦ ∑ v ∈ g.range,
        (Prod.snd ⁻¹' (g ⁻¹' {v})).indicator (fun q : ℝ × ℝ ↦ ‖q_fun (q.1 - q.2) v‖ ^ 2) p := by
      ext p; change ‖q_fun (p.1 - p.2) (g p.2)‖ ^ 2 = _
      have hmem : g p.2 ∈ g.range := SimpleFunc.mem_range.mpr ⟨p.2, rfl⟩
      calc ‖q_fun (p.1 - p.2) (g p.2)‖ ^ 2
          = ∑ v ∈ g.range, (if v = g p.2 then ‖q_fun (p.1 - p.2) v‖ ^ 2 else 0) := by
              simp only [Finset.sum_ite_eq', hmem, ↓reduceIte]
        _ = ∑ v ∈ g.range, (Prod.snd ⁻¹' (g ⁻¹' {v})).indicator
              (fun q : ℝ × ℝ ↦ ‖q_fun (q.1 - q.2) v‖ ^ 2) p := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              by_cases hp : v = g p.2
              · have hp' : p ∈ Prod.snd ⁻¹' (g ⁻¹' {v}) := hp.symm
                rw [Set.indicator_of_mem hp']
                simp only [hp, ↓reduceIte]
              · have hp' : p ∉ Prod.snd ⁻¹' (g ⁻¹' {v}) := fun h ↦ hp h.symm
                rw [Set.indicator_of_notMem hp']
                simp only [hp, ↓reduceIte]
    rw [hfun]
    refine integrable_finset_sum' g.range fun v _ ↦ ?_
    have hc : Continuous (fun q : ℝ × ℝ ↦ ‖q_fun (q.1 - q.2) v‖ ^ 2) :=
      ((hq_cont v).comp (continuous_fst.sub continuous_snd)).norm.pow 2
    have hcomp : IsCompact (Icc (0 : ℝ) δ ×ˢ Icc (0 : ℝ) δ) := isCompact_Icc.prod isCompact_Icc
    exact ((hc.continuousOn.integrableOn_compact hcomp).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).indicator
      ((g.measurableSet_fiber v).preimage measurable_snd)
  have hK_int : Integrable (Function.uncurry K2) (μδ.prod μδ) := hK0_int.indicator htri_meas
  have hswap := MeasureTheory.integral_integral_swap (f := K2) hK_int
  have hpt_le : ∀ t ∈ Ioc 0 δ, ‖yg t‖ ^ 2 ≤ δ * ∫ s, K2 t s ∂μδ := by
    intro t ht
    have hint_qt : IntegrableOn (fun s ↦ q_fun (t - s) (g s)) (Ioc 0 t) volume :=
      Clam.integrable_comp (hint_q_arg t ht.1.le)
    have hint_sq : IntegrableOn (fun s ↦ ‖q_fun (t - s) (g s)‖ ^ 2) (Ioc 0 t) volume := by
      have hfun : (fun s ↦ ‖q_fun (t - s) (g s)‖ ^ 2) = fun s ↦
          ∑ v ∈ g.range, (g ⁻¹' {v}).indicator (fun r ↦ ‖q_fun (t - r) v‖ ^ 2) s := by
        ext s
        have hmem : g s ∈ g.range := SimpleFunc.mem_range.mpr ⟨s, rfl⟩
        calc ‖q_fun (t - s) (g s)‖ ^ 2
            = ∑ v ∈ g.range, (if v = g s then ‖q_fun (t - s) v‖ ^ 2 else 0) := by
                simp only [Finset.sum_ite_eq', hmem, ↓reduceIte]
          _ = ∑ v ∈ g.range, (g ⁻¹' {v}).indicator (fun r ↦ ‖q_fun (t - r) v‖ ^ 2) s := by
                refine Finset.sum_congr rfl fun v _ ↦ ?_
                by_cases hs : v = g s
                · have hs' : s ∈ g ⁻¹' {v} := hs.symm
                  rw [Set.indicator_of_mem hs']
                  simp only [hs, ↓reduceIte]
                · have hs' : s ∉ g ⁻¹' {v} := fun h ↦ hs h.symm
                  rw [Set.indicator_of_notMem hs']
                  simp only [hs, ↓reduceIte]
      rw [hfun]
      refine integrable_finset_sum' g.range fun v _ ↦ ?_
      have hc : Continuous (fun r : ℝ ↦ ‖q_fun (t - r) v‖ ^ 2) :=
        ((hq_cont v).comp (continuous_const.sub continuous_id)).norm.pow 2
      exact ((hc.integrableOn_Icc (a := 0) (b := t)).mono_set Ioc_subset_Icc_self).indicator
        (g.measurableSet_fiber v)
    have hind_t : (∫ s, K2 t s ∂μδ) = ∫ s in Ioc 0 t, ‖q_fun (t - s) (g s)‖ ^ 2 := by
      have hset : Ioc 0 δ ∩ Iic t = Ioc 0 t := by
        ext s; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
        exact ⟨fun ⟨⟨hs0, _⟩, hst⟩ ↦ ⟨hs0, hst⟩, fun ⟨hs0, hst⟩ ↦ ⟨⟨hs0, hst.trans ht.2⟩, hst⟩⟩
      have h_eq : ∀ s : ℝ, K2 t s = (Iic t).indicator (fun s ↦ K0 (t, s)) s := fun _ ↦ rfl
      simp_rw [h_eq]
      rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        inter_comm, hset]
    have hqt_norm' : IntegrableOn (fun s ↦ ‖q_fun (t - s) (g s)‖) (Ioc 0 t) volume :=
      hint_qt.norm
    have hqt_norm : IntegrableOn (fun s ↦ 1 * ‖q_fun (t - s) (g s)‖) (Ioc 0 t) volume := by
      simpa only [one_mul] using hqt_norm'
    have hcs := l2_cauchy_schwarz_on (E := Ioc 0 t)
      (g := fun _ ↦ (1 : ℝ)) (h := fun s ↦ ‖q_fun (t - s) (g s)‖)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hint_sq hqt_norm
    have hconst : (∫ _ in Ioc 0 t, (1 : ℝ) ^ 2) = t := by
      simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal ht.1.le]
    rw [hconst] at hcs
    have hcs' : (∫ s in Ioc 0 t, ‖q_fun (t - s) (g s)‖) ^ 2 ≤
        t * ∫ s in Ioc 0 t, ‖q_fun (t - s) (g s)‖ ^ 2 := by
      simpa only [one_mul] using hcs
    have hnorm_int := norm_integral_le_integral_norm
      (f := fun s ↦ q_fun (t - s) (g s)) (μ := volume.restrict (Ioc 0 t))
    rw [hind_t]
    calc ‖yg t‖ ^ 2
        ≤ (∫ s in Ioc 0 t, ‖q_fun (t - s) (g s)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_int 2
      _ ≤ t * ∫ s in Ioc 0 t, ‖q_fun (t - s) (g s)‖ ^ 2 := hcs'
      _ ≤ δ * ∫ s in Ioc 0 t, ‖q_fun (t - s) (g s)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right ht.2 (integral_nonneg fun _ ↦ sq_nonneg _)
  have hm := integral_mono_ae (hy_l2.integrableOn_norm_sq hδ_pos.le)
    (hK_int.integral_prod_left.const_mul δ)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hpt_le t ht)
  change (∫ t in Ioc 0 δ, ‖yg t‖ ^ 2) ≤ ∫ t, δ * (∫ s, K2 t s ∂μδ) ∂μδ at hm
  rw [integral_const_mul, hswap] at hm
  have hinner_le : ∀ s ∈ Ioc 0 δ, (∫ t, K2 t s ∂μδ) ≤ C_obs ^ 2 * ‖g s‖ ^ 2 := by
    intro s hs
    have hset : Ioc 0 δ ∩ Ici s = Icc s δ := by
      ext t; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      exact ⟨fun ⟨⟨_, htδ⟩, hst⟩ ↦ ⟨hst, htδ⟩,
        fun ⟨hst, htδ⟩ ↦ ⟨⟨lt_of_lt_of_le hs.1 hst, htδ⟩, hst⟩⟩
    have h_eq : ∀ t : ℝ, K2 t s = (Ici s).indicator (fun t ↦ K0 (t, s)) t := fun _ ↦ rfl
    simp_rw [h_eq]
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      inter_comm, hset, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hs.2]
    have hsh := intervalIntegral.integral_comp_add_right
      (fun t ↦ ‖q_fun (t - s) (g s)‖ ^ 2) s (a := 0) (b := δ - s)
    rw [zero_add, sub_add_cancel] at hsh
    rw [← hsh, intervalIntegral.integral_of_le (sub_nonneg.mpr hs.2)]
    have hcongr : (∫ u in Ioc 0 (δ - s), ‖q_fun (u + s - s) (g s)‖ ^ 2) =
        ∫ u in Ioc 0 (δ - s), ‖q_fun u (g s)‖ ^ 2 :=
      setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by rw [add_sub_cancel_right]
    rw [hcongr]
    have hint1 : IntegrableOn (fun u ↦ ‖q_fun u (g s)‖ ^ 2) (Ioc 0 1) volume :=
      (((hq_cont (g s)).norm.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hmono : (∫ u in Ioc 0 (δ - s), ‖q_fun u (g s)‖ ^ 2) ≤
        ∫ u in Ioc 0 1, ‖q_fun u (g s)‖ ^ 2 :=
      setIntegral_mono_set hint1 (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun u hu ↦ ⟨hu.1, by linarith [hu.2, hs.1, hδ1]⟩)
    exact hmono.trans (hq_l2_v (g s) (SimpleFunc.mem_range.mpr ⟨s, rfl⟩))
  have hm2 := integral_mono_ae hK_int.integral_prod_right
    (((simpleFunc_memL2Loc g).integrableOn_norm_sq hδ_pos.le).const_mul (C_obs ^ 2))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hinner_le s hs)
  rw [integral_const_mul] at hm2
  calc ∫ t in Ioc 0 δ, ‖yg t‖ ^ 2
      ≤ δ * ∫ s, (∫ t, K2 t s ∂μδ) ∂μδ := hm
    _ ≤ δ * (C_obs ^ 2 * ∫ s in Ioc 0 δ, ‖g s‖ ^ 2) := mul_le_mul_of_nonneg_left hm2 hδ_pos.le
    _ = δ * C_obs ^ 2 * ∫ s in Ioc 0 δ, ‖g s‖ ^ 2 := by ring

/-- Small-time $L^2(0, \delta)$ state-input observation admissibility bound: for every
$\delta \in [0, 1]$ and $f \in L^2_{\mathrm{loc}}(0, \infty; X)$,
$\|y_f\|_{L^2(0, \delta)}^2 \le \delta C_{\mathrm{obs}}^2 \|f\|_{L^2(0, \delta)}^2$. -/
theorem RegularLinearSystem.stateInput_obs_l2_small (sys : RegularLinearSystem X U Y) :
    ∃ C_obs : ℝ, 0 ≤ C_obs ∧ ∀ {δ : ℝ} {f : ℝ → X},
      0 ≤ δ → δ ≤ 1 → MemL2Loc f →
      ∃ yf : ℝ → Y, MemL2Loc yf ∧
        (∀ᵐ t ∂(volume.restrict (Ioc 0 δ)),
          ∃ hx : (∫ s in Ioc 0 t, sys.semigroup.realOperator (t - s) (f s)) ∈
            sys.obsLambda.domain,
            yf t = sys.obsLambda
              ⟨∫ s in Ioc 0 t, sys.semigroup.realOperator (t - s) (f s), hx⟩) ∧
        ∫ t in Ioc 0 δ, ‖yf t‖ ^ 2 ≤ δ * C_obs ^ 2 * ∫ s in Ioc 0 δ, ‖f s‖ ^ 2 := by
  obtain ⟨C_obs, hCobs_nn, hunf⟩ := sys.unforced_obs_l2
  obtain ⟨C_sio, hCsio_nn, hsio⟩ := sys.stateInput_obs_l2
  refine ⟨C_obs, hCobs_nn, fun {δ} {f} hδ_nn hδ1 hf ↦ ?_⟩
  obtain ⟨yf, hyf_l2, hyf_ae, _⟩ := hsio hf
  refine ⟨yf, hyf_l2, ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) hyf_ae, ?_⟩
  by_cases hδ0 : δ = 0
  · subst hδ0; simp
  have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nn (Ne.symm hδ0)
  have hsqrt_le : Real.sqrt (∫ t in Ioc 0 δ, ‖yf t‖ ^ 2) ≤
      Real.sqrt δ * C_obs * Real.sqrt (∫ s in Ioc 0 δ, ‖f s‖ ^ 2) := by
    refine le_of_forall_pos_le_add fun ε hε_pos ↦ ?_
    let μδ : Measure ℝ := volume.restrict (Ioc 0 δ)
    have hf_memLp : MemLp f 2 μδ :=
      (memLp_two_iff_integrable_sq_norm (hf.1.mono_set Ioc_subset_Ioi_self)).mpr
        (hf.integrableOn_norm_sq hδ_nn)
    let η0 : ℝ := ε / (C_sio + Real.sqrt δ * C_obs + 1)
    have hη0_pos : 0 < η0 := by positivity
    let η : ℝ := η0 / 2
    have hη_pos : 0 < η := by positivity
    obtain ⟨g0, hg0_err, _⟩ := hf_memLp.exists_simpleFunc_eLpNorm_sub_lt
      ENNReal.ofNat_ne_top (ENNReal.ofReal_pos.mpr hη_pos).ne'
    let η1 : ℝ := η / (Real.sqrt δ + 1)
    have hη1_pos : 0 < η1 := by positivity
    have happrox_ex : ∀ v : X, ∃ w ∈ sys.generator.domain,
        dist w v < η1 ∧ (v = 0 → w = 0) := by
      intro v
      by_cases hv0 : v = 0
      · subst hv0; exact ⟨0, sys.generator.domain.zero_mem, by simpa using hη1_pos, fun _ ↦ rfl⟩
      · obtain ⟨w, hw_ball, hw_dom⟩ := Metric.dense_iff.mp sys.dense_domain v η1 hη1_pos
        exact ⟨w, hw_dom, Metric.mem_ball.mp hw_ball, fun h ↦ absurd h hv0⟩
    let approx : X → X := fun v ↦ (happrox_ex v).choose
    let g : SimpleFunc ℝ X := g0.map approx
    have hg_dom : ∀ w ∈ g.range, w ∈ sys.generator.domain := by
      intro w hw
      rw [SimpleFunc.mem_range] at hw
      obtain ⟨s, rfl⟩ := hw
      exact (happrox_ex (g0 s)).choose_spec.1
    obtain ⟨yg, hyg_l2, hyg_ae, hyg_bd⟩ :=
      simpleFunc_duhamel_obs_bound sys hCobs_nn hunf hδ_pos hδ1 g hg_dom
    let d_fun : ℝ → X := (Ioc 0 δ).indicator (fun s ↦ f s - g s)
    have hf_sub_g_l2 : MemL2Loc (fun s ↦ f s - g s) := hf.sub (simpleFunc_memL2Loc g)
    have hd_l2 : MemL2Loc d_fun := by
      refine ⟨hf_sub_g_l2.1.indicator measurableSet_Ioc, fun T hT ↦ ?_⟩
      have hd_meas : AEStronglyMeasurable d_fun (volume.restrict (Ioc 0 T)) :=
        (hf_sub_g_l2.1.mono_set Ioc_subset_Ioi_self).indicator measurableSet_Ioc
      refine (hf_sub_g_l2.integrableOn_norm_sq hT.le).mono' (hd_meas.norm.pow 2) ?_
      filter_upwards with s
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hs : s ∈ Ioc 0 δ
      · simp [d_fun, hs]
      · simp [d_fun, hs]
    have hg0_sub : Real.sqrt (∫ s in Ioc 0 δ, ‖f s - g0 s‖ ^ 2) ≤ η := by
      have hf_sub_g0 : IntegrableOn (fun s ↦ ‖f s - g0 s‖ ^ 2) (Ioc 0 δ) volume :=
        (hf.sub (simpleFunc_memL2Loc g0)).integrableOn_norm_sq hδ_nn
      have hmeas_sub : AEStronglyMeasurable (fun s ↦ f s - g0 s) μδ :=
        (hf.1.mono_set Ioc_subset_Ioi_self).sub g0.aestronglyMeasurable
      have h_eq_lint : ENNReal.ofReal (∫ s in Ioc 0 δ, ‖f s - g0 s‖ ^ 2) =
          ∫⁻ s, ‖f s - g0 s‖ₑ ^ (2 : ℝ) ∂μδ := by
        rw [ofReal_integral_eq_lintegral_ofReal hf_sub_g0
          (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        refine lintegral_congr fun s ↦ ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
      have hel : (∫⁻ s, ‖f s - g0 s‖ₑ ^ (2 : ℝ) ∂μδ) ^ (1 / (2 : ℝ)) = eLpNorm (f - ⇑g0) 2 μδ :=
        (eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) two_ne_zero ENNReal.ofNat_ne_top
          hmeas_sub).symm
      have hrpow_lt := ENNReal.rpow_lt_rpow (hel ▸ hg0_err) (by norm_num : (0 : ℝ) < 2)
      rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one,
        ← h_eq_lint, ENNReal.rpow_two, ← ENNReal.ofReal_pow hη_pos.le] at hrpow_lt
      have hlt_real := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hrpow_lt
      have hle_sqrt := Real.sqrt_le_sqrt hlt_real.le
      rwa [Real.sqrt_sq hη_pos.le] at hle_sqrt
    have hg0_g : Real.sqrt (∫ s in Ioc 0 δ, ‖g0 s - g s‖ ^ 2) ≤ η := by
      have hint_g0g : IntegrableOn (fun s ↦ ‖g0 s - g s‖ ^ 2) (Ioc 0 δ) volume :=
        ((simpleFunc_memL2Loc g0).sub (simpleFunc_memL2Loc g)).integrableOn_norm_sq hδ_nn
      have hpt : ∀ s : ℝ, ‖g0 s - g s‖ ^ 2 ≤ η1 ^ 2 := fun s ↦ by
        have hlt : ‖g0 s - g s‖ < η1 := by
          change ‖g0 s - approx (g0 s)‖ < η1
          rw [norm_sub_rev, ← dist_eq_norm]
          exact (happrox_ex (g0 s)).choose_spec.2.1
        exact pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
      have hmono := integral_mono_ae hint_g0g
        (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := η1 ^ 2))
        (Eventually.of_forall hpt)
      rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal hδ_nn, smul_eq_mul] at hmono
      have hle_η : δ * η1 ^ 2 ≤ η ^ 2 := by
        have h1 : Real.sqrt δ * η1 ≤ η := by
          dsimp [η1]
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [Real.sqrt_nonneg δ]
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        simpa only [mul_pow, Real.sq_sqrt hδ_nn] using h2
      have hle_sqrt := Real.sqrt_le_sqrt (hmono.trans hle_η)
      rwa [Real.sqrt_sq hη_pos.le] at hle_sqrt
    have hfg_err : Real.sqrt (∫ s in Ioc 0 δ, ‖f s - g s‖ ^ 2) ≤ η0 := by
      have hm_f0 : AEStronglyMeasurable (fun s ↦ f s - g0 s) μδ :=
        (hf.1.mono_set (Ioc_subset_Ioi_self : Ioc 0 δ ⊆ Ioi 0)).sub g0.aestronglyMeasurable
      have hm_0g : AEStronglyMeasurable (fun s ↦ g0 s - g s) μδ :=
        g0.aestronglyMeasurable.sub g.aestronglyMeasurable
      have ha := (hf.sub (simpleFunc_memL2Loc g0)).integrableOn_norm_sq hδ_nn
      have hb := ((simpleFunc_memL2Loc g0).sub (simpleFunc_memL2Loc g)).integrableOn_norm_sq hδ_nn
      have hc := hf_sub_g_l2.integrableOn_norm_sq hδ_nn
      have htri := l2_triangle_sq_le ha hb hc (integrableOn_norm_mul_of_sq hm_f0 hm_0g ha hb)
        (Eventually.of_forall fun s ↦ by abel)
      calc Real.sqrt (∫ s in Ioc 0 δ, ‖f s - g s‖ ^ 2)
          ≤ Real.sqrt (∫ s in Ioc 0 δ, ‖f s - g0 s‖ ^ 2) +
              Real.sqrt (∫ s in Ioc 0 δ, ‖g0 s - g s‖ ^ 2) := htri
        _ ≤ η + η := add_le_add hg0_sub hg0_g
        _ = η0 := by dsimp [η]; ring
    have hg_le : Real.sqrt (∫ s in Ioc 0 δ, ‖g s‖ ^ 2) ≤
        Real.sqrt (∫ s in Ioc 0 δ, ‖f s‖ ^ 2) + η0 := by
      have hm_gf : AEStronglyMeasurable (fun s ↦ g s - f s) μδ :=
        g.aestronglyMeasurable.sub (hf.1.mono_set (Ioc_subset_Ioi_self : Ioc 0 δ ⊆ Ioi 0))
      have ha := hf.integrableOn_norm_sq hδ_nn
      have hb := ((simpleFunc_memL2Loc g).sub hf).integrableOn_norm_sq hδ_nn
      have hc := (simpleFunc_memL2Loc g).integrableOn_norm_sq hδ_nn
      have hb' : ∫ s in Ioc 0 δ, ‖g s - f s‖ ^ 2 = ∫ s in Ioc 0 δ, ‖f s - g s‖ ^ 2 :=
        setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by rw [norm_sub_rev]
      have htri := l2_triangle_sq_le ha hb hc
        (integrableOn_norm_mul_of_sq (hf.1.mono_set Ioc_subset_Ioi_self) hm_gf ha hb)
        (Eventually.of_forall fun s ↦ by abel)
      rw [hb'] at htri
      linarith
    obtain ⟨yd, hyd_l2, hyd_ae, hyd_bd⟩ := hsio hd_l2
    have hyd_small : Real.sqrt (∫ t in Ioc 0 δ, ‖yd t‖ ^ 2) ≤ C_sio * η0 := by
      have hmono_1 : ∫ t in Ioc 0 δ, ‖yd t‖ ^ 2 ≤ ∫ t in Ioc 0 1, ‖yd t‖ ^ 2 :=
        setIntegral_mono_set (hyd_l2.integrableOn_norm_sq zero_le_one)
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall fun t ht ↦ ⟨ht.1, ht.2.trans hδ1⟩)
      have hd_eq_1 : ∫ s in Ioc 0 1, ‖d_fun s‖ ^ 2 = ∫ s in Ioc 0 δ, ‖f s - g s‖ ^ 2 := by
        have hind_sq : ∀ s : ℝ,
            ‖d_fun s‖ ^ 2 = (Ioc 0 δ).indicator (fun s ↦ ‖f s - g s‖ ^ 2) s := by
          intro s; by_cases hs : s ∈ Ioc 0 δ <;> simp [d_fun, hs]
        simp_rw [hind_sq]
        have hinter : Ioc 0 1 ∩ Ioc 0 δ = Ioc 0 δ := by
          ext s; simp only [mem_inter_iff, mem_Ioc]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hδ1⟩, ⟨h1, h2⟩⟩⟩
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          inter_comm, hinter]
      have hle_sq := hmono_1.trans hyd_bd
      rw [hd_eq_1] at hle_sq
      have hsqrt_d := Real.sqrt_le_sqrt hle_sq
      rw [Real.sqrt_mul (sq_nonneg C_sio), Real.sqrt_sq hCsio_nn] at hsqrt_d
      exact hsqrt_d.trans (mul_le_mul_of_nonneg_left hfg_err hCsio_nn)
    have hyg_small : Real.sqrt (∫ t in Ioc 0 δ, ‖yg t‖ ^ 2) ≤
        Real.sqrt δ * C_obs * (Real.sqrt (∫ s in Ioc 0 δ, ‖f s‖ ^ 2) + η0) := by
      have hsqrt_g := Real.sqrt_le_sqrt hyg_bd
      have hmul_eq : δ * C_obs ^ 2 * ∫ s in Ioc 0 δ, ‖g s‖ ^ 2 =
          (Real.sqrt δ * C_obs * Real.sqrt (∫ s in Ioc 0 δ, ‖g s‖ ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hδ_nn,
          Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
      rw [hmul_eq, Real.sqrt_sq (by positivity)] at hsqrt_g
      exact hsqrt_g.trans (mul_le_mul_of_nonneg_left hg_le (by positivity))
    have hy_sum_ae : ∀ᵐ t ∂μδ, yf t = yd t + yg t := by
      have hyd_ae' :=
        ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioi_self : Ioc 0 δ ⊆ Ioi 0) hyd_ae
      have hyf_ae' :=
        ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioi_self : Ioc 0 δ ⊆ Ioi 0) hyf_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hyf_ae', hyd_ae', hyg_ae] with
        t ht h1 h2 h3
      obtain ⟨hxf, hyeqf⟩ := h1
      obtain ⟨hxd, hyeqd⟩ := h2
      obtain ⟨hxg, hyeqg⟩ := h3
      have hint_d := integrableOn_duhamel_integrand sys.semigroup hd_l2 ht.1.le
      have hint_g := integrableOn_duhamel_integrand sys.semigroup (simpleFunc_memL2Loc g) ht.1.le
      have hsplit : (∫ s in Ioc 0 t, sys.semigroup.realOperator (t - s) (f s)) =
          (∫ s in Ioc 0 t, sys.semigroup.realOperator (t - s) (d_fun s)) +
            ∫ s in Ioc 0 t, sys.semigroup.realOperator (t - s) (g s) := by
        rw [← integral_add hint_d hint_g]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        have hsδ : s ∈ Ioc 0 δ := ⟨hs.1, hs.2.trans ht.2⟩
        dsimp [d_fun]
        rw [Set.indicator_of_mem hsδ, ← map_add, sub_add_cancel]
      have hsub_dom : (⟨∫ s in Ioc 0 t, sys.semigroup.realOperator (t - s) (f s), hxf⟩ :
          sys.obsLambda.domain) = ⟨_, hxd⟩ + ⟨_, hxg⟩ := Subtype.ext hsplit
      rw [hyeqf, hyeqd, hyeqg, hsub_dom, sys.obsLambda.map_add]
    have hy_tri := l2_triangle_sq_le
      (hyd_l2.integrableOn_norm_sq hδ_nn) (hyg_l2.integrableOn_norm_sq hδ_nn)
      (hyf_l2.integrableOn_norm_sq hδ_nn)
      (integrableOn_norm_mul_of_sq (hyd_l2.1.mono_set Ioc_subset_Ioi_self)
        (hyg_l2.1.mono_set Ioc_subset_Ioi_self)
        (hyd_l2.integrableOn_norm_sq hδ_nn) (hyg_l2.integrableOn_norm_sq hδ_nn))
      hy_sum_ae
    have hε_eq : (C_sio + Real.sqrt δ * C_obs) * η0 ≤ ε := by
      have hle : C_sio + Real.sqrt δ * C_obs ≤ C_sio + Real.sqrt δ * C_obs + 1 := by linarith
      calc (C_sio + Real.sqrt δ * C_obs) * η0
          ≤ (C_sio + Real.sqrt δ * C_obs + 1) * η0 :=
              mul_le_mul_of_nonneg_right hle hη0_pos.le
        _ = ε := mul_div_cancel₀ ε (by positivity)
    rw [mul_add] at hyg_small
    rw [add_mul] at hε_eq
    linarith
  calc ∫ t in Ioc 0 δ, ‖yf t‖ ^ 2
      = Real.sqrt (∫ t in Ioc 0 δ, ‖yf t‖ ^ 2) ^ 2 :=
          (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
    _ ≤ (Real.sqrt δ * C_obs * Real.sqrt (∫ s in Ioc 0 δ, ‖f s‖ ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    _ = δ * C_obs ^ 2 * ∫ s in Ioc 0 δ, ‖f s‖ ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hδ_nn,
            Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

end SmallTimeStateInput

/-! ### 3. Derived Output-Injection Domain, Weak Generator, and Closed-Graph Bound -/

private theorem linearPMap_apply_eq' {E : Type*} [AddCommGroup E] [Module ℂ E]
    {T1 T2 : E →ₗ.[ℂ] E} (h : T1 = T2) (x : T1.domain) (y : T2.domain)
    (hx : (x : E) = (y : E)) : T1 x = T2 y := by
  subst h
  exact congrArg T1 (Subtype.ext hx)

namespace FeedbackStabilizable

variable {X U Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  {sys : RegularLinearSystem X U Y} (stab : FeedbackStabilizable sys)

/-- Domain inclusion $D(A_L) \subseteq D(C_\Lambda)$, derived from $D(A_L) \subseteq D(A)$
and $D(A) \subseteq D(C_\Lambda)$. -/
theorem outputInjection_domain_le_obsLambda :
    stab.outputInjectionGenerator.domain ≤ sys.obsLambda.domain :=
  stab.outputInjection_domain_le_generator.trans sys.domain_le_obsLambda

/-- Weak characterization of $A_L = A + L C_\Lambda$ on $D(A)$ against $\phi \in D(A^*)$:
$\langle A_L x, \phi \rangle = \langle x, A^* \phi \rangle +
\langle L C_\Lambda x, \phi \rangle$. -/
theorem outputInjection_generator_weak
    (x : stab.outputInjectionGenerator.domain) (phi : sys.generator.adjoint.domain) :
    ⟪stab.outputInjectionGenerator x, (phi : X)⟫_ℂ =
      ⟪(x : X), sys.generator.adjoint phi⟫_ℂ +
        ⟪stab.L (sys.obsLambda ⟨(x : X), stab.outputInjection_domain_le_obsLambda x.2⟩),
          (phi : X)⟫_ℂ := by
  have hxA : (x : X) ∈ sys.generator.domain := stab.outputInjection_domain_le_generator x.2
  obtain ⟨hxL, hAL⟩ := stab.outputInjection_generator_apply ⟨(x : X), hxA⟩
  have hgen : stab.outputInjectionGenerator x =
      stab.outputInjectionSemigroup.complexGenerator stab.outputInjection_isComplexLinear
        ⟨(x : X), hxL⟩ :=
    linearPMap_apply_eq' stab.outputInjectionGenerator_def x ⟨(x : X), hxL⟩ rfl
  rw [hgen, hAL, inner_add_left]
  have hadj := LinearPMap.adjoint_isFormalAdjoint sys.dense_domain phi ⟨(x : X), hxA⟩
  have hconj := congrArg (starRingEnd ℂ) hadj
  simp only [inner_conj_symm] at hconj
  rw [hconj]

/-- Closed-graph boundedness of $C_\Lambda$ with respect to the $A_L$-graph norm on $D(A_L)$. -/
theorem outputInjection_obsLambda_graph_bound :
    ∃ C_gr : ℝ, 0 ≤ C_gr ∧ ∀ x : stab.outputInjectionGenerator.domain,
      ‖sys.obsLambda ⟨(x : X), stab.outputInjection_domain_le_obsLambda x.2⟩‖ ≤
        C_gr * (‖(x : X)‖ + ‖stab.outputInjectionGenerator x‖) := by
  have h0_mem : (0 : ℂ) ∈ LinearPMap.resolventSet stab.outputInjectionGenerator := by
    simpa using stab.imaginary_mem_resolventSet_outputInjection 0
  let R0 : X →L[ℂ] X := LinearPMap.resolvent stab.outputInjectionGenerator 0
  have hR0_domA : ∀ w : X, R0 w ∈ sys.generator.domain := fun w ↦
    stab.outputInjection_domain_le_generator (LinearPMap.resolvent_mem_domain h0_mem w)
  let g_lin : X →ₗ[ℂ] X :=
    { toFun := fun w ↦ sys.generator ⟨R0 w, hR0_domA w⟩
      map_add' := fun w1 w2 ↦ by
        have h : (⟨R0 (w1 + w2), hR0_domA (w1 + w2)⟩ : sys.generator.domain) =
            ⟨R0 w1, hR0_domA w1⟩ + ⟨R0 w2, hR0_domA w2⟩ := Subtype.ext (map_add R0 w1 w2)
        rw [h, sys.generator.map_add]
      map_smul' := fun c w ↦ by
        have h : (⟨R0 (c • w), hR0_domA (c • w)⟩ : sys.generator.domain) =
            c • ⟨R0 w, hR0_domA w⟩ := Subtype.ext (map_smul R0 c w)
        rw [h, sys.generator.map_smul]; rfl }
  have hg_closed : IsClosed (g_lin.graph : Set (X × X)) := by
    have hpre : (g_lin.graph : Set (X × X)) =
        (fun p : X × X ↦ (R0 p.1, p.2)) ⁻¹' (sys.generator.graph : Set (X × X)) := by
      ext p
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_preimage,
        LinearPMap.mem_graph_iff]
      constructor
      · intro hp
        exact ⟨⟨R0 p.1, hR0_domA p.1⟩, rfl, hp.symm⟩
      · rintro ⟨y, hy1, hy2⟩
        have hyeq : y = ⟨R0 p.1, hR0_domA p.1⟩ := Subtype.ext hy1
        rw [← hy2, hyeq]
        rfl
    rw [hpre]
    exact sys.isClosed_generator.preimage
      ((R0.continuous.comp continuous_fst).prodMk continuous_snd)
  let AR0 : X →L[ℂ] X := ContinuousLinearMap.ofIsClosedGraph hg_closed
  obtain ⟨ωA, MA, hbA⟩ := sys.semigroup.existsGrowthBound
  let lam0 : ℝ := max ωA 0 + 1
  have hlam0_re : ωA < ((lam0 : ℂ)).re := by simp [lam0]; linarith [le_max_left ωA 0]
  let G := sys.semigroup.complexGenerator sys.isComplexLinear
  have hG_eq : sys.generator = G := sys.generator_def
  have hlam0_res : (lam0 : ℂ) ∈ LinearPMap.resolventSet G :=
    sys.semigroup.mem_resolventSet_complexGenerator sys.isComplexLinear hbA hlam0_re
  let C_Rlam : X →L[ℂ] Y := sys.obsResolvent (lam0 : ℂ)
  let C_gr : ℝ := ‖C_Rlam‖ * max (‖(lam0 : ℂ)‖) ‖AR0‖
  refine ⟨C_gr, by positivity, fun x ↦ ?_⟩
  have hxA : (x : X) ∈ sys.generator.domain := stab.outputInjection_domain_le_generator x.2
  have hxG : (x : X) ∈ G.domain := by rw [← hG_eq]; exact hxA
  have hR0_eq : R0 (-stab.outputInjectionGenerator x) = (x : X) := by
    simpa only [zero_smul, zero_sub] using LinearPMap.resolvent_smul_sub_apply h0_mem x
  have hAx_eq : G ⟨(x : X), hxG⟩ = -AR0 (stab.outputInjectionGenerator x) := by
    have hge : G ⟨(x : X), hxG⟩ = sys.generator ⟨(x : X), hxA⟩ :=
      linearPMap_apply_eq' hG_eq.symm ⟨(x : X), hxG⟩ ⟨(x : X), hxA⟩ rfl
    have hsub : (⟨(x : X), hxA⟩ : sys.generator.domain) =
        ⟨R0 (-stab.outputInjectionGenerator x), hR0_domA _⟩ := Subtype.ext hR0_eq.symm
    rw [hge, hsub]
    change g_lin (-stab.outputInjectionGenerator x) = _
    rw [map_neg]
    rfl
  have hRlam_eq : LinearPMap.resolvent G (lam0 : ℂ)
      ((lam0 : ℂ) • (x : X) - G ⟨(x : X), hxG⟩) = (x : X) :=
    LinearPMap.resolvent_smul_sub_apply hlam0_res ⟨(x : X), hxG⟩
  have hobs_eq : sys.obsLambda ⟨(x : X), stab.outputInjection_domain_le_obsLambda x.2⟩ =
      C_Rlam ((lam0 : ℂ) • (x : X) - G ⟨(x : X), hxG⟩) := by
    dsimp [C_Rlam]
    rw [sys.obsResolvent_spec hlam0_res]
    exact congrArg sys.obsLambda (Subtype.ext hRlam_eq.symm)
  rw [hobs_eq]
  have hnorm_arg : ‖(lam0 : ℂ) • (x : X) - G ⟨(x : X), hxG⟩‖ ≤
      max (‖(lam0 : ℂ)‖) ‖AR0‖ * (‖(x : X)‖ + ‖stab.outputInjectionGenerator x‖) := by
    rw [hAx_eq, sub_neg_eq_add]
    calc ‖(lam0 : ℂ) • (x : X) + AR0 (stab.outputInjectionGenerator x)‖
        ≤ ‖(lam0 : ℂ) • (x : X)‖ + ‖AR0 (stab.outputInjectionGenerator x)‖ := norm_add_le _ _
      _ ≤ ‖(lam0 : ℂ)‖ * ‖(x : X)‖ + ‖AR0‖ * ‖stab.outputInjectionGenerator x‖ := by
          rw [norm_smul]
          exact add_le_add le_rfl (AR0.le_opNorm _)
      _ ≤ max (‖(lam0 : ℂ)‖) ‖AR0‖ * ‖(x : X)‖ +
            max (‖(lam0 : ℂ)‖) ‖AR0‖ * ‖stab.outputInjectionGenerator x‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      _ = max (‖(lam0 : ℂ)‖) ‖AR0‖ * (‖(x : X)‖ + ‖stab.outputInjectionGenerator x‖) := by ring
  calc ‖C_Rlam ((lam0 : ℂ) • (x : X) - G ⟨(x : X), hxG⟩)‖
      ≤ ‖C_Rlam‖ * ‖(lam0 : ℂ) • (x : X) - G ⟨(x : X), hxG⟩‖ := C_Rlam.le_opNorm _
    _ ≤ ‖C_Rlam‖ *
          (max (‖(lam0 : ℂ)‖) ‖AR0‖ * (‖(x : X)‖ + ‖stab.outputInjectionGenerator x‖)) :=
        mul_le_mul_of_nonneg_left hnorm_arg (norm_nonneg _)
    _ = C_gr * (‖(x : X)‖ + ‖stab.outputInjectionGenerator x‖) := by dsimp [C_gr]; ring

end FeedbackStabilizable

end Papers.arxiv_2203_09871
