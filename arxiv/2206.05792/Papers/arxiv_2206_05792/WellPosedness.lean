module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid Berezansky, Elena Braverman,
   "Exponential stability for a system of second and first order delay differential equations",
   arXiv:2206.05792, https://arxiv.org/abs/2206.05792, DOI:
   https://doi.org/10.1016/j.aml.2022.108127. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05792.Defs

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Global Well-Posedness and Grönwall Stability for Coupled Delay Systems (`arXiv:2206.05792`)

Global existence, uniqueness, a.e. forcing invariance, local Grönwall perturbation bounds, and
source-errata counterexamples for the coupled linear delay system of Berezansky and Braverman
(`arXiv:2206.05792`).

## Main declarations & source correspondence
* `IsCoupledDelaySol.congr_forcing`: a.e. forcing invariance on `[t₀, ∞)`.
* `norm_sub_le_gronwall`, `eq_of_isCoupledDelaySol`: local Grönwall bound and global uniqueness.
* `coupledSol`, `isCoupledDelaySol_coupledSol`, `exists_isCoupledDelaySol`,
  `existsUnique_isCoupledDelaySol`: global existence and uniqueness (`main.tex:182–188`).
* `not_isUniformlyExpStableStrictLt_of_isAdmissible`,
  `not_isUniformlyExpStableStrictLt_of_constant_stable_eq`: Case-1 erratum counterexamples for the
  literal strict-inequality initial supremum `\sup_{t < t_0}` (`main.tex:195`).
* `exists_admissibleForcing_no_locallyAC_deriv_u`: Case-1 erratum counterexample showing `L^∞`
  forcing (`f₂ = 1_{[1, ∞)}`) need not yield locally AC `\dot{u}` (`main.tex:183`).
-/

public section

namespace Papers.arxiv_2206_05792

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. A.e. Forcing Invariance -/

section ForcingCongr

/-- Changing `f₁, f₂` on a null subset of `[t₀, ∞)` preserves `IsCoupledDelaySol`. -/
theorem IsCoupledDelaySol.congr_forcing {eq : CoupledDelayEq} {t₀ : ℝ}
    {φ₁ φ₂ ψ f₁ f₂ f₁' f₂' x u : ℝ → ℝ}
    (hsol : IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ f₁ f₂ x u)
    (hf₁ : f₁ =ᵐ[volume.restrict (Ici t₀)] f₁')
    (hf₂ : f₂ =ᵐ[volume.restrict (Ici t₀)] f₂') :
    IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ f₁' f₂' x u := by
  have hf₁' : f₁ =ᵐ[volume.restrict (Ioi t₀)] f₁' := by
    rwa [Measure.restrict_congr_set Ioi_ae_eq_Ici]
  have hf₂' : f₂ =ᵐ[volume.restrict (Ioi t₀)] f₂' := by
    rwa [Measure.restrict_congr_set Ioi_ae_eq_Ici]
  refine (isCoupledDelaySol_iff eq t₀ φ₁ φ₂ ψ f₁' f₂' x u).mpr
    ⟨fun _ ht ↦ hsol.x_eq_initial ht, fun _ ht ↦ hsol.u_eq_initial ht,
     hsol.locallyAC_x, hsol.locallyAC_vel, hsol.locallyAC_u,
     fun _ ht ↦ hsol.hasDerivWithinAt_x ht, ?_, ?_⟩
  · filter_upwards [hsol.ae_hasDerivAt_vel, hf₁'] with t hdt hft
    simpa only [← hft] using hdt
  · filter_upwards [hsol.ae_hasDerivAt_u, hf₂'] with t hdt hft
    simpa only [← hft] using hdt

end ForcingCongr

/-! ### 2. Local Grönwall Stability Bound and Uniqueness -/

section GronwallAndUniqueness

private noncomputable def sysLipConst (eq : CoupledDelayEq) : ℝ :=
  1 + essSupOn (Ici 0) eq.a₁ + essSupOn (Ici 0) eq.a₂ + essSupOn (Ici 0) eq.a₃ +
    essSupOn (Ici 0) eq.b₁ + essSupOn (Ici 0) eq.b₂

private lemma one_le_sysLipConst (eq : CoupledDelayEq) : 1 ≤ sysLipConst eq := by
  dsimp [sysLipConst]
  linarith [essSupOn_nonneg (Ici 0) eq.a₁, essSupOn_nonneg (Ici 0) eq.a₂,
    essSupOn_nonneg (Ici 0) eq.a₃, essSupOn_nonneg (Ici 0) eq.b₁, essSupOn_nonneg (Ici 0) eq.b₂]

private lemma abs_rhs₁_le (a₁ v a₂ x a₃ u f : ℝ) :
    |-a₁ * v - a₂ * x - a₃ * u + f| ≤ |a₁| * |v| + |a₂| * |x| + |a₃| * |u| + |f| := by
  have h1 := abs_add_le (-a₁ * v - a₂ * x - a₃ * u) f
  have h2 := abs_sub (-a₁ * v - a₂ * x) (a₃ * u)
  have h3 := abs_sub (-a₁ * v) (a₂ * x)
  simp only [abs_neg, abs_mul] at h1 h2 h3 ⊢; linarith

private lemma abs_rhs₂_le (b₁ u b₂ x f : ℝ) :
    |-b₁ * u - b₂ * x + f| ≤ |b₁| * |u| + |b₂| * |x| + |f| := by
  have h1 := abs_add_le (-b₁ * u - b₂ * x) f
  have h2 := abs_sub (-b₁ * u) (b₂ * x)
  simp only [abs_neg, abs_mul] at h1 h2 ⊢; linarith

private lemma eq_of_sum_abs_le_zero {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (h : |a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂| ≤ 0) : a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have h1 := abs_nonneg (a₁ - a₂); have h2 := abs_nonneg (b₁ - b₂); have h3 := abs_nonneg (c₁ - c₂)
  exact ⟨sub_eq_zero.mp (abs_eq_zero.mp (by linarith)),
    sub_eq_zero.mp (abs_eq_zero.mp (by linarith)),
    sub_eq_zero.mp (abs_eq_zero.mp (by linarith))⟩

private lemma memLp_top_integrableOn_Icc {f : ℝ → ℝ} {t₀ b : ℝ}
    (hf : MemLp f ∞ (volume.restrict (Ici t₀))) : IntegrableOn f (Icc t₀ b) volume := by
  have hf_icc := hf.mono_measure (Measure.restrict_mono (fun _ (ht : _ ∈ Icc t₀ b) ↦ ht.1) le_rfl)
  have _ : IsFiniteMeasure (volume.restrict (Icc t₀ b)) := ⟨by simp⟩
  exact memLp_one_iff_integrable.mp (hf_icc.mono_exponent le_top)

private lemma ae_abs_le_essSupOn_Ici_of_memLp {f : ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hf : MemLp f ∞ (volume.restrict (Ici 0))) :
    ∀ᵐ t ∂volume.restrict (Ici t₀), |f t| ≤ essSupOn (Ici 0) f :=
  (ae_abs_le_essSupOn_of_memLp hf).filter_mono
    (ae_mono (Measure.restrict_mono (Ici_subset_Ici.mpr ht₀) le_rfl))

private lemma intervalIntegrable_of_integrableOn_sub {f : ℝ → ℝ} {t₀ b t : ℝ}
    (hf : IntegrableOn f (Icc t₀ b) volume) (ht : t ∈ Icc t₀ b) :
    IntervalIntegrable f volume t₀ t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (hf.mono_set (Icc_subset_Icc_right ht.2))

private lemma integral_eq_of_isCoupledDelaySol {eq : CoupledDelayEq} {t₀ b : ℝ}
    {φ₁ φ₂ ψ f₁ f₂ x u : ℝ → ℝ} (hsol : IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ f₁ f₂ x u) :
    (∀ t ∈ Icc t₀ b, x t = φ₁ t₀ + ∫ s in t₀..t, vel φ₂ t₀ x s) ∧
    (∀ t ∈ Icc t₀ b, vel φ₂ t₀ x t = φ₂ t₀ + ∫ s in t₀..t,
      (-eq.a₁ s * vel φ₂ t₀ x (eq.h₁ s) - eq.a₂ s * x (eq.h₂ s) -
        eq.a₃ s * u (eq.h₃ s) + f₁ s)) ∧
    (∀ t ∈ Icc t₀ b, u t = ψ t₀ + ∫ s in t₀..t,
      (-eq.b₁ s * u (eq.g₁ s) - eq.b₂ s * x (eq.g₂ s) + f₂ s)) := by
  have h_of : ∀ {f rhs : ℝ → ℝ}, ODE.IsLocallyACOnIci f t₀ →
      (∀ᵐ s ∂volume.restrict (Ici t₀), HasDerivAt f (rhs s) s) →
      ∀ t ∈ Icc t₀ b, f t = f t₀ + ∫ s in t₀..t, rhs s := by
    intro f rhs h_ac h_ae t ht
    have hftc := h_ac.integral_deriv_eq_sub le_rfl ht.1
    have hae := h_ae.filter_mono
      (ae_mono (Measure.restrict_mono (fun _ (hs : _ ∈ Icc t₀ t) ↦ hs.1) le_rfl))
    have hcongr : ∀ᵐ s, s ∈ uIoc t₀ t → deriv f s = rhs s := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with s hs hst
      rw [uIoc_of_le ht.1] at hst; exact (hs (Ioc_subset_Icc_self hst)).deriv
    rw [intervalIntegral.integral_congr_ae hcongr] at hftc; linarith
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hftc := hsol.locallyAC_x.integral_deriv_eq_sub le_rfl ht.1
    have hcongr : ∀ᵐ s, s ∈ uIoc t₀ t → deriv x s = vel φ₂ t₀ x s :=
      Eventually.of_forall fun s hs ↦ by
        rw [uIoc_of_le ht.1] at hs; exact (hsol.hasDerivAt_x_of_gt hs.1).deriv
    rw [intervalIntegral.integral_congr_ae hcongr] at hftc; linarith [hsol.x_t₀]
  · simpa only [IsCoupledDelaySol.vel_t₀] using
      h_of hsol.locallyAC_vel hsol.ae_hasDerivAt_vel_Ici t ht
  · simpa only [hsol.u_t₀] using
      h_of hsol.locallyAC_u hsol.ae_hasDerivAt_u_Ici t ht

private lemma single_integral_gronwall_bound {eq : CoupledDelayEq} {t₀ b : ℝ}
    (heq : eq.IsAdmissible) (ht₀ : 0 ≤ t₀) (ht₀b : t₀ ≤ b)
    {φ₁ φ₂ ψ f₁ f₂ x v u : ℝ → ℝ}
    (hinit : IsAdmissibleInitial t₀ eq.maxDelay φ₁ φ₂ ψ)
    (hf : IsAdmissibleForcing t₀ f₁ f₂)
    (hx_cont : ContinuousOn x (Icc t₀ b))
    (hv_cont : ContinuousOn v (Icc t₀ b))
    (hu_cont : ContinuousOn u (Icc t₀ b))
    (hx_init : ∀ t ∈ Icc (t₀ - eq.maxDelay) t₀, x t = φ₁ t)
    (hv_init : ∀ t ∈ Icc (t₀ - eq.maxDelay) t₀, v t = φ₂ t)
    (hu_init : ∀ t ∈ Icc (t₀ - eq.maxDelay) t₀, u t = ψ t)
    (hx_int : ∀ t ∈ Icc t₀ b, x t = φ₁ t₀ + ∫ s in t₀..t, v s)
    (hv_int : ∀ t ∈ Icc t₀ b, v t = φ₂ t₀ + ∫ s in t₀..t,
      (-eq.a₁ s * v (eq.h₁ s) - eq.a₂ s * x (eq.h₂ s) - eq.a₃ s * u (eq.h₃ s) + f₁ s))
    (hu_int : ∀ t ∈ Icc t₀ b, u t = ψ t₀ + ∫ s in t₀..t,
      (-eq.b₁ s * u (eq.g₁ s) - eq.b₂ s * x (eq.g₂ s) + f₂ s)) :
    ∀ t ∈ Icc t₀ b, |x t| + |v t| + |u t| ≤
      ((1 + sysLipConst eq * (b - t₀)) * initSupNorm t₀ eq.maxDelay φ₁ φ₂ ψ +
        ∫ s in t₀..b, (|f₁ s| + |f₂ s|)) * Real.exp (sysLipConst eq * (t - t₀)) := by
  let K : ℝ := sysLipConst eq
  have hK0 : 0 ≤ K := zero_le_one.trans (one_le_sysLipConst eq)
  let M₀ : ℝ := initSupNorm t₀ eq.maxDelay φ₁ φ₂ ψ
  have hM₀ : 0 ≤ M₀ := initSupNorm_nonneg t₀ eq.maxDelay φ₁ φ₂ ψ
  let g : ℝ → ℝ := fun r ↦ |x r| + |v r| + |u r|
  have hg_bdd : BddAbove (g '' Icc t₀ b) :=
    isCompact_Icc.bddAbove_image ((hx_cont.abs.add hv_cont.abs).add hu_cont.abs)
  let G : ℝ → ℝ := fun t ↦ max M₀ (sSup (g '' Icc t₀ t))
  have hG_nonneg : ∀ t, 0 ≤ G t := fun t ↦ le_max_of_le_left hM₀
  have hG_mono : MonotoneOn G (Icc t₀ b) := fun t₁ ht₁ t₂ ht₂ h₁₂ ↦
    max_le_max le_rfl (csSup_le_csSup (hg_bdd.mono (image_mono (Icc_subset_Icc_right ht₂.2)))
      ⟨g t₀, ⟨t₀, ⟨le_rfl, ht₁.1⟩, rfl⟩⟩ (image_mono (Icc_subset_Icc_right h₁₂)))
  have hG_int : IntegrableOn G (Icc t₀ b) volume := hG_mono.integrableOn_isCompact isCompact_Icc
  have hg_le_G : ∀ r t, t ∈ Icc t₀ b → r ∈ Icc t₀ t → g r ≤ G t := fun r t ht hrt ↦
    le_max_of_le_right (le_csSup (hg_bdd.mono (image_mono (Icc_subset_Icc_right ht.2)))
      ⟨r, hrt, rfl⟩)
  have hf₁_int : IntegrableOn (fun s ↦ |f₁ s|) (Icc t₀ b) volume :=
    (memLp_top_integrableOn_Icc hf.memLp_f₁).abs
  have hf₂_int : IntegrableOn (fun s ↦ |f₂ s|) (Icc t₀ b) volume :=
    (memLp_top_integrableOn_Icc hf.memLp_f₂).abs
  have hf₁₂_int : IntegrableOn (fun s ↦ |f₁ s| + |f₂ s|) (Icc t₀ b) volume :=
    (hf₁_int.add hf₂_int).congr_fun (fun _ _ ↦ rfl) measurableSet_Icc
  let A : ℝ := (1 + K * (b - t₀)) * M₀ + ∫ s in t₀..b, (|f₁ s| + |f₂ s|)
  let H : ℝ → ℝ := fun t ↦ A + K * ∫ s in t₀..t, G s
  have hH_cont : ContinuousOn H (Icc t₀ b) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le ht₀b ▸ hG_int)
    rw [uIcc_of_le ht₀b] at hprim; exact continuousOn_const.add (continuousOn_const.mul hprim)
  have hinit_t₀ : |φ₁ t₀| + |φ₂ t₀| + |ψ t₀| ≤ M₀ :=
    hinit.abs_add_le_initSupNorm ⟨by linarith [heq.maxDelay_nonneg], le_rfl⟩
  have hM₀_le_scaled : M₀ ≤ (1 + K * (b - t₀)) * M₀ := by
    nlinarith [mul_nonneg hK0 (sub_nonneg.mpr ht₀b)]
  have hff_nn : 0 ≤ ∫ s in t₀..b, (|f₁ s| + |f₂ s|) :=
    intervalIntegral.integral_nonneg ht₀b fun _ _ ↦ by positivity
  have hG_le_H : ∀ t ∈ Icc t₀ b, G t ≤ H t := by
    intro t ht
    refine max_le ?_ (csSup_le ⟨g t₀, ⟨t₀, ⟨le_rfl, ht.1⟩, rfl⟩⟩ ?_)
    · have hint_nn : 0 ≤ ∫ s in t₀..t, G s :=
        intervalIntegral.integral_nonneg ht.1 fun s _ ↦ hG_nonneg s
      dsimp [H, A]; nlinarith
    · rintro _ ⟨r, hrt, rfl⟩
      have hrb : r ∈ Icc t₀ b := ⟨hrt.1, hrt.2.trans ht.2⟩
      have hv_i := intervalIntegrable_of_integrableOn_sub hv_cont.integrableOn_Icc hrb
      have hG_r := intervalIntegrable_of_integrableOn_sub hG_int hrb
      have hmeas_le : volume.restrict (Icc t₀ r) ≤ volume.restrict (Ici t₀) :=
        Measure.restrict_mono (fun _ (hs : _ ∈ Icc t₀ r) ↦ hs.1) le_rfl
      have hgx : ∀ z, |x z| ≤ g z := fun z ↦ by
        dsimp [g]; linarith [abs_nonneg (v z), abs_nonneg (u z)]
      have hgv : ∀ z, |v z| ≤ g z := fun z ↦ by
        dsimp [g]; linarith [abs_nonneg (x z), abs_nonneg (u z)]
      have hgu : ∀ z, |u z| ≤ g z := fun z ↦ by
        dsimp [g]; linarith [abs_nonneg (x z), abs_nonneg (v z)]
      have hdelay : ∀ {f φ : ℝ → ℝ} {y s : ℝ}, s ∈ Icc t₀ r → t₀ - eq.maxDelay ≤ y → y ≤ s →
          (∀ z ∈ Icc (t₀ - eq.maxDelay) t₀, f z = φ z) →
          (∀ z ∈ Icc (t₀ - eq.maxDelay) t₀, |φ z| ≤ M₀) →
          (∀ z, |f z| ≤ g z) → |f y| ≤ G s := fun {f φ y s} hsr hy0 hys hfeq hφ hfg ↦ by
        by_cases hyt₀ : y ≤ t₀
        · rw [hfeq y ⟨hy0, hyt₀⟩]; exact (hφ y ⟨hy0, hyt₀⟩).trans (le_max_left _ _)
        · exact (hfg y).trans (hg_le_G y s ⟨hsr.1, hsr.2.trans hrb.2⟩ ⟨(not_le.mp hyt₀).le, hys⟩)
      have hbound_x : |x r| ≤ |φ₁ t₀| + ∫ s in t₀..r, G s := by
        rw [hx_int r hrb]; refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        refine (Real.norm_eq_abs _ ▸ intervalIntegral.norm_integral_le_integral_norm hrt.1).trans ?_
        rw [intervalIntegral.integral_of_le hrt.1, intervalIntegral.integral_of_le hrt.1]
        refine setIntegral_mono_on hv_i.1.norm hG_r.1 measurableSet_Ioc fun s hs ↦ ?_
        have hsb := Ioc_subset_Icc_self hs
        simpa only [Real.norm_eq_abs] using (hgv s).trans
          (hg_le_G s s ⟨hsb.1, hsb.2.trans hrb.2⟩ ⟨hsb.1, le_rfl⟩)
      let Ca : ℝ := essSupOn (Ici 0) eq.a₁ + essSupOn (Ici 0) eq.a₂ + essSupOn (Ici 0) eq.a₃
      let Cb : ℝ := essSupOn (Ici 0) eq.b₁ + essSupOn (Ici 0) eq.b₂
      have hbound_v : |v r| ≤ |φ₂ t₀| + ∫ s in t₀..r, (Ca * G s + |f₁ s|) := by
        rw [hv_int r hrb]; refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        have hae := (ae_restrict_iff' measurableSet_Icc).mp
          (((ae_abs_le_essSupOn_Ici_of_memLp ht₀ heq.memLp_a₁).and
            ((ae_abs_le_essSupOn_Ici_of_memLp ht₀ heq.memLp_a₂).and
              (ae_abs_le_essSupOn_Ici_of_memLp ht₀ heq.memLp_a₃))).filter_mono
            (ae_mono hmeas_le))
        refine Real.norm_eq_abs _ ▸ intervalIntegral.norm_integral_le_of_norm_le hrt.1 ?_
          ((hG_r.const_mul Ca).add (intervalIntegrable_of_integrableOn_sub hf₁_int hrb))
        filter_upwards [hae] with s hs_ae hsr
        have hsr' := Ioc_subset_Icc_self hsr; obtain ⟨ha₁, ha₂, ha₃⟩ := hs_ae hsr'
        have hs0 := ht₀.trans hsr'.1; have hGs := hG_nonneg s
        have hv_le := hdelay hsr' (heq.t₀_sub_maxDelay_le_h₁ ht₀ hsr'.1) (heq.h₁_le_self hs0)
          hv_init (fun _ hz ↦ hinit.abs_φ₂_le_initSupNorm hz) hgv
        have hx_le := hdelay hsr' (heq.t₀_sub_maxDelay_le_h₂ ht₀ hsr'.1) (heq.h₂_le_self hs0)
          hx_init (fun _ hz ↦ hinit.abs_φ₁_le_initSupNorm hz) hgx
        have hu_le := hdelay hsr' (heq.t₀_sub_maxDelay_le_h₃ ht₀ hsr'.1) (heq.h₃_le_self hs0)
          hu_init (fun _ hz ↦ hinit.abs_ψ_le_initSupNorm hz) hgu
        rw [Real.norm_eq_abs]; refine (abs_rhs₁_le ..).trans ?_
        calc _ ≤ essSupOn (Ici 0) eq.a₁ * G s + essSupOn (Ici 0) eq.a₂ * G s +
                essSupOn (Ici 0) eq.a₃ * G s + |f₁ s| := by
              gcongr; all_goals exact essSupOn_nonneg _ _
          _ = Ca * G s + |f₁ s| := by dsimp [Ca]; ring
      have hbound_u : |u r| ≤ |ψ t₀| + ∫ s in t₀..r, (Cb * G s + |f₂ s|) := by
        rw [hu_int r hrb]; refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        have hae := (ae_restrict_iff' measurableSet_Icc).mp
          (((ae_abs_le_essSupOn_Ici_of_memLp ht₀ heq.memLp_b₁).and
            (ae_abs_le_essSupOn_Ici_of_memLp ht₀ heq.memLp_b₂)).filter_mono (ae_mono hmeas_le))
        refine Real.norm_eq_abs _ ▸ intervalIntegral.norm_integral_le_of_norm_le hrt.1 ?_
          ((hG_r.const_mul Cb).add (intervalIntegrable_of_integrableOn_sub hf₂_int hrb))
        filter_upwards [hae] with s hs_ae hsr
        have hsr' := Ioc_subset_Icc_self hsr; obtain ⟨hb₁, hb₂⟩ := hs_ae hsr'
        have hs0 := ht₀.trans hsr'.1; have hGs := hG_nonneg s
        have hu_le := hdelay hsr' (heq.t₀_sub_maxDelay_le_g₁ ht₀ hsr'.1) (heq.g₁_le_self hs0)
          hu_init (fun _ hz ↦ hinit.abs_ψ_le_initSupNorm hz) hgu
        have hx_le := hdelay hsr' (heq.t₀_sub_maxDelay_le_g₂ ht₀ hsr'.1) (heq.g₂_le_self hs0)
          hx_init (fun _ hz ↦ hinit.abs_φ₁_le_initSupNorm hz) hgx
        rw [Real.norm_eq_abs]; refine (abs_rhs₂_le ..).trans ?_
        calc _ ≤ essSupOn (Ici 0) eq.b₁ * G s + essSupOn (Ici 0) eq.b₂ * G s + |f₂ s| := by
              gcongr; all_goals exact essSupOn_nonneg _ _
          _ = Cb * G s + |f₂ s| := by dsimp [Cb]; ring
      have hG_r_le_t := intervalIntegral.integral_mono_interval le_rfl hrt.1 hrt.2
        (Eventually.of_forall hG_nonneg) (intervalIntegrable_of_integrableOn_sub hG_int ht)
      have hff_r_le_b := intervalIntegral.integral_mono_interval le_rfl hrb.1 hrb.2
        (Eventually.of_forall fun _ ↦ by positivity)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₀b).mpr hf₁₂_int)
      have hint_sum : (∫ s in t₀..r, G s) + (∫ s in t₀..r, (Ca * G s + |f₁ s|)) +
            (∫ s in t₀..r, (Cb * G s + |f₂ s|)) =
            K * (∫ s in t₀..r, G s) + ∫ s in t₀..r, (|f₁ s| + |f₂ s|) := by
        have hf₁_r := intervalIntegrable_of_integrableOn_sub hf₁_int hrb
        have hf₂_r := intervalIntegrable_of_integrableOn_sub hf₂_int hrb
        rw [intervalIntegral.integral_add (hG_r.const_mul Ca) hf₁_r,
          intervalIntegral.integral_add (hG_r.const_mul Cb) hf₂_r,
          intervalIntegral.integral_add hf₁_r hf₂_r,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        dsimp [K, sysLipConst, Ca, Cb]; ring
      dsimp [g, H, A]; linarith [mul_le_mul_of_nonneg_left hG_r_le_t hK0]
  have hH_gronwall : ∀ t ∈ Icc t₀ b, H t ≤ A + ∫ s in t₀..t, K * H s := fun t ht ↦ by
    have hK_H_int : IntervalIntegrable (fun s ↦ K * H s) volume t₀ t :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hH_cont.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc).const_mul K
    have hmono : (∫ s in t₀..t, K * G s) ≤ ∫ s in t₀..t, K * H s :=
      intervalIntegral.integral_mono_on ht.1
        ((intervalIntegrable_of_integrableOn_sub hG_int ht).const_mul K) hK_H_int
        fun s hs ↦ mul_le_mul_of_nonneg_left (hG_le_H s ⟨hs.1, hs.2.trans ht.2⟩) hK0
    dsimp only [H]; rw [← intervalIntegral.integral_const_mul]; linarith
  have hgronwall := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hH_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) (Eventually.of_forall fun _ ↦ hK0)
    hH_gronwall
  intro t ht
  have hexp : (∫ s in t₀..t, K) = K * (t - t₀) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  exact ((hg_le_G t t ht ⟨ht.1, le_rfl⟩).trans (hG_le_H t ht)).trans
    (by simpa only [hexp] using hgronwall t ht)

/-- **Global quantitative local Grönwall stability & perturbation bound** for solutions of the
coupled delay system on `[t₀, b]`. -/
theorem norm_sub_le_gronwall {eq : CoupledDelayEq} {t₀ b : ℝ}
    {φ₁ φ₂ ψ φ₁' φ₂' ψ' f₁ f₂ g₁ g₂ x₁ u₁ x₂ u₂ : ℝ → ℝ}
    (heq : eq.IsAdmissible) (ht₀ : 0 ≤ t₀) (ht₀b : t₀ ≤ b)
    (hinit₁ : IsAdmissibleInitial t₀ eq.maxDelay φ₁ φ₂ ψ)
    (hinit₂ : IsAdmissibleInitial t₀ eq.maxDelay φ₁' φ₂' ψ')
    (hf₁ : IsAdmissibleForcing t₀ f₁ f₂) (hf₂ : IsAdmissibleForcing t₀ g₁ g₂)
    (hsol₁ : IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ f₁ f₂ x₁ u₁)
    (hsol₂ : IsCoupledDelaySol eq t₀ φ₁' φ₂' ψ' g₁ g₂ x₂ u₂) :
    ∀ t ∈ Icc t₀ b,
      |x₁ t - x₂ t| + |vel φ₂ t₀ x₁ t - vel φ₂' t₀ x₂ t| + |u₁ t - u₂ t| ≤
        ((1 + (1 + essSupOn (Ici 0) eq.a₁ + essSupOn (Ici 0) eq.a₂ +
            essSupOn (Ici 0) eq.a₃ + essSupOn (Ici 0) eq.b₁ +
            essSupOn (Ici 0) eq.b₂) * (b - t₀)) *
          initSupNorm t₀ eq.maxDelay (φ₁ - φ₁') (φ₂ - φ₂') (ψ - ψ') +
          ∫ s in t₀..b, (|f₁ s - g₁ s| + |f₂ s - g₂ s|)) *
          Real.exp ((1 + essSupOn (Ici 0) eq.a₁ + essSupOn (Ici 0) eq.a₂ +
            essSupOn (Ici 0) eq.a₃ + essSupOn (Ici 0) eq.b₁ +
            essSupOn (Ici 0) eq.b₂) * (t - t₀)) := by
  have hsub := hsol₁.sub hsol₂; have hvel := hsol₁.vel_sub hsol₂
  obtain ⟨hx_int, hv_int, hu_int⟩ := integral_eq_of_isCoupledDelaySol (b := b) hsub
  have hbound := single_integral_gronwall_bound heq ht₀ ht₀b (hinit₁.sub hinit₂) (hf₁.sub hf₂)
    (hsub.continuousOn_x.mono fun _ ht ↦ ht.1) (hsub.continuousOn_vel.mono fun _ ht ↦ ht.1)
    (hsub.continuousOn_u.mono fun _ ht ↦ ht.1) (fun _ ht ↦ hsub.x_eq_initial ht.2)
    (fun _ ht ↦ vel_apply_of_le _ _ ht.2) (fun _ ht ↦ hsub.u_eq_initial ht.2)
    hx_int hv_int hu_int
  intro t ht; simpa only [Pi.sub_apply, hvel, sysLipConst] using hbound t ht

/-- **Global uniqueness** of Carathéodory solutions for the coupled delay differential system. -/
theorem eq_of_isCoupledDelaySol {eq : CoupledDelayEq} {t₀ : ℝ}
    {φ₁ φ₂ ψ f₁ f₂ x₁ u₁ x₂ u₂ : ℝ → ℝ}
    (heq : eq.IsAdmissible) (ht₀ : 0 ≤ t₀)
    (hinit : IsAdmissibleInitial t₀ eq.maxDelay φ₁ φ₂ ψ) (hf : IsAdmissibleForcing t₀ f₁ f₂)
    (hsol₁ : IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ f₁ f₂ x₁ u₁)
    (hsol₂ : IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ f₁ f₂ x₂ u₂) : x₁ = x₂ ∧ u₁ = u₂ := by
  suffices h : ∀ t : ℝ, x₁ t = x₂ t ∧ u₁ t = u₂ t from
    ⟨funext fun t ↦ (h t).1, funext fun t ↦ (h t).2⟩
  intro t; rcases le_or_gt t t₀ with ht | ht
  · exact ⟨(hsol₁.x_eq_initial ht).trans (hsol₂.x_eq_initial ht).symm,
      (hsol₁.u_eq_initial ht).trans (hsol₂.u_eq_initial ht).symm⟩
  · have hgr := norm_sub_le_gronwall heq ht₀ ht.le hinit hinit hf hf hsol₁ hsol₂ t ⟨ht.le, le_rfl⟩
    simp only [sub_self, initSupNorm_zero, mul_zero, abs_zero, add_zero,
      intervalIntegral.integral_zero, zero_mul] at hgr
    exact ⟨(eq_of_sum_abs_le_zero hgr).1, (eq_of_sum_abs_le_zero hgr).2.2⟩

end GronwallAndUniqueness

/-! ### 3. Bielecki Contraction, Interval Stitching, and Global Existence -/

section Existence

private lemma measurable_indicator_of_domRestrict {S : Set ℝ} (hS : MeasurableSet S)
    {φ : ℝ → ℝ} (hφ : Measurable (S.domRestrict φ)) : Measurable (S.indicator φ) := by
  classical
  intro U hU
  have heq : S.indicator φ ⁻¹' U =
      (Subtype.val '' (S.domRestrict φ ⁻¹' U)) ∪ (if (0 : ℝ) ∈ U then Sᶜ else ∅) := by
    ext x; by_cases hx : x ∈ S <;> by_cases h0 : (0 : ℝ) ∈ U <;> simp [hx, h0]
  rw [heq]
  refine ((MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr (hφ hU)).union ?_
  by_cases h0 : (0 : ℝ) ∈ U <;> simp [h0, hS.compl]

private noncomputable def delayExt (t₀ Δ : ℝ) (φ y : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s ≤ t₀ then (Icc (t₀ - Δ) t₀).indicator φ s else y s

private lemma delayExt_of_mem_Icc {t₀ Δ : ℝ} {φ y : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Icc (t₀ - Δ) t₀) : delayExt t₀ Δ φ y s = φ s := by
  simp [delayExt, hs.2, Set.indicator_of_mem hs]

private lemma delayExt_of_gt {t₀ Δ : ℝ} {φ y : ℝ → ℝ} {s : ℝ}
    (hs : t₀ < s) : delayExt t₀ Δ φ y s = y s := by
  simp [delayExt, not_le.mpr hs]

private lemma integrableOn_delayTerm {t₀ b Δ : ℝ} (ht₀ : 0 ≤ t₀)
    {a h φ y : ℝ → ℝ}
    (ha : MemLp a ∞ (volume.restrict (Ici 0)))
    (hh : AEMeasurable h (volume.restrict (Ici 0)))
    (hφ_meas : Measurable ((Icc (t₀ - Δ) t₀).domRestrict φ))
    (hφ_bdd : ∃ C : ℝ, ∀ s ∈ Icc (t₀ - Δ) t₀, |φ s| ≤ C)
    (hy_cont : Continuous y) (hy_bdd : ∃ D : ℝ, ∀ s : ℝ, |y s| ≤ D) :
    IntegrableOn (fun s ↦ a s * delayExt t₀ Δ φ y (h s)) (Icc t₀ b) volume := by
  obtain ⟨C, hC⟩ := hφ_bdd; obtain ⟨D, hD⟩ := hy_bdd
  have ha_int := memLp_top_integrableOn_Icc
    (b := b) (ha.mono_measure (Measure.restrict_mono (Ici_subset_Ici.mpr ht₀) le_rfl))
  have hh_ae := hh.mono_measure (Measure.restrict_mono
    (fun _ (hs : _ ∈ Icc t₀ b) ↦ ht₀.trans hs.1) le_rfl)
  have hm_delay : Measurable (delayExt t₀ Δ φ y) := Measurable.ite measurableSet_Iic
    (measurable_indicator_of_domRestrict measurableSet_Icc hφ_meas) hy_cont.measurable
  let M : ℝ := max (max C 0) D
  refine (ha_int.norm.const_mul M).mono'
    (ha_int.aestronglyMeasurable.mul (hm_delay.comp_aemeasurable hh_ae).aestronglyMeasurable)
    (Eventually.of_forall fun s ↦ ?_)
  have h_le : |delayExt t₀ Δ φ y (h s)| ≤ M := by
    by_cases hst : h s ≤ t₀
    · simp only [delayExt, hst, ↓reduceIte]
      by_cases hmem : h s ∈ Icc (t₀ - Δ) t₀
      · rw [Set.indicator_of_mem hmem]; exact (hC _ hmem).trans (by grind)
      · rw [Set.indicator_of_notMem hmem, abs_zero]
        exact (le_max_right _ _).trans (le_max_left _ _)
    · simp only [delayExt, hst, ↓reduceIte]; exact (hD _).trans (le_max_right _ _)
  rw [Real.norm_eq_abs, abs_mul, mul_comm M]; exact mul_le_mul_of_nonneg_left h_le (abs_nonneg _)

private lemma exists_bound_IccExtend {t₀ b : ℝ} (ht₀b : t₀ ≤ b) (f : C(Icc t₀ b, ℝ)) :
    ∃ D : ℝ, ∀ s : ℝ, |Set.IccExtend ht₀b f s| ≤ D := by
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Continuous.Icc_extend' f.continuous).continuousOn
  refine ⟨D, fun s ↦ ?_⟩
  have hmem : max t₀ (min b s) ∈ Icc t₀ b := ⟨le_max_left _ _, max_le ht₀b (min_le_left _ _)⟩
  have hle := hD (max t₀ (min b s)) hmem
  rw [Set.IccExtend_of_mem ht₀b _ hmem, Real.norm_eq_abs] at hle
  rwa [Set.IccExtend_apply]

private noncomputable def bieleckiScale {t₀ b : ℝ} (c : ℝ)
    (u : C(Icc t₀ b, ℝ × ℝ × ℝ)) : C(Icc t₀ b, ℝ × ℝ × ℝ) :=
  ⟨fun t ↦ Real.exp (c * ((t : ℝ) - t₀)) • u t,
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_subtype_val.sub continuous_const))).smul u.continuous⟩

private lemma bieleckiScale_neg_cancel {t₀ b : ℝ} (c : ℝ) (u : C(Icc t₀ b, ℝ × ℝ × ℝ)) :
    bieleckiScale c (bieleckiScale (-c) u) = u := by
  ext t <;> simp [bieleckiScale, smul_smul, ← Real.exp_add]

private noncomputable def extComp {t₀ b : ℝ} (ht₀b : t₀ ≤ b) (Δ : ℝ) (φ : ℝ → ℝ)
    (p : ℝ × ℝ × ℝ → ℝ) (z : C(Icc t₀ b, ℝ × ℝ × ℝ)) : ℝ → ℝ :=
  delayExt t₀ Δ φ (Set.IccExtend ht₀b (fun t ↦ p (z t)))

private lemma integrableOn_extComp {t₀ b Δ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀b : t₀ ≤ b)
    {a h φ : ℝ → ℝ} {p : ℝ × ℝ × ℝ → ℝ} (z : C(Icc t₀ b, ℝ × ℝ × ℝ))
    (ha : MemLp a ∞ (volume.restrict (Ici 0))) (hh : AEMeasurable h (volume.restrict (Ici 0)))
    (hφ_meas : Measurable ((Icc (t₀ - Δ) t₀).domRestrict φ))
    (hφ_bdd : ∃ C : ℝ, ∀ s ∈ Icc (t₀ - Δ) t₀, |φ s| ≤ C) (hp : Continuous p) :
    IntegrableOn (fun s ↦ a s * extComp ht₀b Δ φ p z (h s)) (Icc t₀ b) volume :=
  integrableOn_delayTerm ht₀ ha hh hφ_meas hφ_bdd
    (Continuous.Icc_extend' (hp.comp z.continuous))
    (exists_bound_IccExtend ht₀b ⟨fun t ↦ p (z t), hp.comp z.continuous⟩)

private noncomputable def picardRhs₁ (eq : CoupledDelayEq) {t₀ b : ℝ} (ht₀b : t₀ ≤ b)
    (φ₁ φ₂ ψ f₁ : ℝ → ℝ) (z : C(Icc t₀ b, ℝ × ℝ × ℝ)) (s : ℝ) : ℝ :=
  -eq.a₁ s * extComp ht₀b eq.maxDelay φ₂ (fun q ↦ q.2.1) z (eq.h₁ s) -
    eq.a₂ s * extComp ht₀b eq.maxDelay φ₁ (fun q ↦ q.1) z (eq.h₂ s) -
    eq.a₃ s * extComp ht₀b eq.maxDelay ψ (fun q ↦ q.2.2) z (eq.h₃ s) + f₁ s

private noncomputable def picardRhs₂ (eq : CoupledDelayEq) {t₀ b : ℝ} (ht₀b : t₀ ≤ b)
    (φ₁ ψ f₂ : ℝ → ℝ) (z : C(Icc t₀ b, ℝ × ℝ × ℝ)) (s : ℝ) : ℝ :=
  -eq.b₁ s * extComp ht₀b eq.maxDelay ψ (fun q ↦ q.2.2) z (eq.g₁ s) -
    eq.b₂ s * extComp ht₀b eq.maxDelay φ₁ (fun q ↦ q.1) z (eq.g₂ s) + f₂ s

private lemma integrableOn_picardRhs₁ {eq : CoupledDelayEq} {t₀ b : ℝ}
    (heq : eq.IsAdmissible) (ht₀ : 0 ≤ t₀) (ht₀b : t₀ ≤ b) {φ₁ φ₂ ψ f₁ f₂ : ℝ → ℝ}
    (hinit : IsAdmissibleInitial t₀ eq.maxDelay φ₁ φ₂ ψ) (hf : IsAdmissibleForcing t₀ f₁ f₂)
    (z : C(Icc t₀ b, ℝ × ℝ × ℝ)) :
    IntegrableOn (picardRhs₁ eq ht₀b φ₁ φ₂ ψ f₁ z) (Icc t₀ b) volume := by
  have h1 := (integrableOn_extComp ht₀ ht₀b z heq.memLp_a₁ heq.aemeasurable_h₁
    hinit.measurable_φ₂ hinit.bdd_φ₂ (continuous_fst.comp continuous_snd)).neg
  have h2 := integrableOn_extComp ht₀ ht₀b z heq.memLp_a₂ heq.aemeasurable_h₂
    hinit.measurable_φ₁ hinit.bdd_φ₁ continuous_fst
  have h3 := integrableOn_extComp ht₀ ht₀b z heq.memLp_a₃ heq.aemeasurable_h₃
    hinit.measurable_ψ hinit.bdd_ψ (continuous_snd.comp continuous_snd)
  exact (((h1.sub h2).sub h3).add (memLp_top_integrableOn_Icc hf.memLp_f₁)).congr_fun
    (fun _ _ ↦ by
      simp only [picardRhs₁, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, neg_mul]; rfl)
    measurableSet_Icc

private lemma integrableOn_picardRhs₂ {eq : CoupledDelayEq} {t₀ b : ℝ}
    (heq : eq.IsAdmissible) (ht₀ : 0 ≤ t₀) (ht₀b : t₀ ≤ b) {φ₁ φ₂ ψ f₁ f₂ : ℝ → ℝ}
    (hinit : IsAdmissibleInitial t₀ eq.maxDelay φ₁ φ₂ ψ) (hf : IsAdmissibleForcing t₀ f₁ f₂)
    (z : C(Icc t₀ b, ℝ × ℝ × ℝ)) :
    IntegrableOn (picardRhs₂ eq ht₀b φ₁ ψ f₂ z) (Icc t₀ b) volume := by
  have h1 := (integrableOn_extComp ht₀ ht₀b z heq.memLp_b₁ heq.aemeasurable_g₁
    hinit.measurable_ψ hinit.bdd_ψ (continuous_snd.comp continuous_snd)).neg
  have h2 := integrableOn_extComp ht₀ ht₀b z heq.memLp_b₂ heq.aemeasurable_g₂
    hinit.measurable_φ₁ hinit.bdd_φ₁ continuous_fst
  exact ((h1.sub h2).add (memLp_top_integrableOn_Icc hf.memLp_f₂)).congr_fun
    (fun _ _ ↦ by
      simp only [picardRhs₂, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, neg_mul]; rfl)
    measurableSet_Icc

private noncomputable def picardOp {eq : CoupledDelayEq} {t₀ b : ℝ}
    (heq : eq.IsAdmissible) (ht₀ : 0 ≤ t₀) (ht₀b : t₀ ≤ b)
    {φ₁ φ₂ ψ f₁ f₂ : ℝ → ℝ}
    (hinit : IsAdmissibleInitial t₀ eq.maxDelay φ₁ φ₂ ψ)
    (hf : IsAdmissibleForcing t₀ f₁ f₂)
    (z : C(Icc t₀ b, ℝ × ℝ × ℝ)) : C(Icc t₀ b, ℝ × ℝ × ℝ) :=
  ⟨fun t ↦
    (φ₁ t₀ + ∫ s in t₀..(t : ℝ), Set.IccExtend ht₀b (fun r ↦ (z r).2.1) s,
     φ₂ t₀ + ∫ s in t₀..(t : ℝ), picardRhs₁ eq ht₀b φ₁ φ₂ ψ f₁ z s,
     ψ t₀ + ∫ s in t₀..(t : ℝ), picardRhs₂ eq ht₀b φ₁ ψ f₂ z s), by
    have hprim : ∀ (c : ℝ) {g : ℝ → ℝ}, IntegrableOn g (Icc t₀ b) volume →
        Continuous fun t : Icc t₀ b ↦ c + ∫ s in t₀..(t : ℝ), g s := fun c g hg ↦ by
      have hc := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le ht₀b ▸ hg)
      rw [uIcc_of_le ht₀b] at hc
      exact continuous_const.add (hc.comp_continuous continuous_subtype_val Subtype.prop)
    exact (hprim (φ₁ t₀) (Continuous.Icc_extend' (continuous_fst.comp
        (continuous_snd.comp z.continuous))).continuousOn.integrableOn_Icc).prodMk
      ((hprim (φ₂ t₀) (integrableOn_picardRhs₁ heq ht₀ ht₀b hinit hf z)).prodMk
        (hprim (ψ t₀) (integrableOn_picardRhs₂ heq ht₀ ht₀b hinit hf z)))⟩

private noncomputable def bieleckiPicard {eq : CoupledDelayEq} {t₀ b : ℝ}
    (heq : eq.IsAdmissible) (ht₀ : 0 ≤ t₀) (ht₀b : t₀ ≤ b)
    {φ₁ φ₂ ψ f₁ f₂ : ℝ → ℝ}
    (hinit : IsAdmissibleInitial t₀ eq.maxDelay φ₁ φ₂ ψ)
    (hf : IsAdmissibleForcing t₀ f₁ f₂)
    (w : C(Icc t₀ b, ℝ × ℝ × ℝ)) : C(Icc t₀ b, ℝ × ℝ × ℝ) :=
  bieleckiScale (-(2 * sysLipConst eq))
    (picardOp heq ht₀ ht₀b hinit hf (bieleckiScale (2 * sysLipConst eq) w))

private lemma integral_exp_mul_sub {L t₀ t : ℝ} (hL : 0 < L) :
    (∫ s in t₀..t, Real.exp (L * (s - t₀))) = (Real.exp (L * (t - t₀)) - 1) / L := by
  have hd : ∀ s ∈ uIcc t₀ t,
      HasDerivAt (fun r ↦ Real.exp (L * (r - t₀)) / L) (Real.exp (L * (s - t₀))) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun r ↦ L * (r - t₀)) L s := by
      simpa using ((hasDerivAt_id s).sub_const t₀).const_mul L
    refine ((h1.exp).div_const L).congr_deriv ?_; field_simp [hL.ne']
  have hc : Continuous (fun r ↦ Real.exp (L * (r - t₀))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, Real.exp_zero]; ring

private lemma picard_exp_contraction {K C D t₀ t x₀ : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hK : 0 < K) (hCK : C ≤ K) (hD : 0 ≤ D) (ht : t₀ ≤ t)
    (hf₁ : IntervalIntegrable f₁ volume t₀ t) (hf₂ : IntervalIntegrable f₂ volume t₀ t)
    (hpt : ∀ᵐ s, s ∈ Ioc t₀ t → ‖f₁ s - f₂ s‖ ≤ C * (Real.exp (2 * K * (s - t₀)) * D)) :
    |(x₀ + ∫ s in t₀..t, f₁ s) - (x₀ + ∫ s in t₀..t, f₂ s)| ≤
      (1 / 2) * Real.exp (2 * K * (t - t₀)) * D := by
  have hE_int : IntervalIntegrable (fun s ↦ Real.exp (2 * K * (s - t₀)) * D) volume t₀ t :=
    ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.sub continuous_const))).mul continuous_const).intervalIntegrable _ _
  have hle := intervalIntegral.norm_integral_le_of_norm_le ht hpt (hE_int.const_mul C)
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const] at hle
  have hE_val : (∫ s in t₀..t, Real.exp (2 * K * (s - t₀))) ≤
      Real.exp (2 * K * (t - t₀)) / (2 * K) := by
    rw [integral_exp_mul_sub (by positivity : 0 < 2 * K)]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hf₁ hf₂]
  calc |∫ s in t₀..t, (f₁ s - f₂ s)|
    _ ≤ C * ((∫ s in t₀..t, Real.exp (2 * K * (s - t₀))) * D) := hle
    _ ≤ K * (Real.exp (2 * K * (t - t₀)) / (2 * K) * D) := by
        gcongr
        exact mul_nonneg (intervalIntegral.integral_nonneg ht fun _ _ ↦ Real.exp_nonneg _) hD
    _ = (1 / 2) * Real.exp (2 * K * (t - t₀)) * D := by field_simp [hK.ne']

private lemma contractingWith_bieleckiPicard {eq : CoupledDelayEq} {t₀ b : ℝ}
    (heq : eq.IsAdmissible) (ht₀ : 0 ≤ t₀) (ht₀b : t₀ ≤ b)
    {φ₁ φ₂ ψ f₁ f₂ : ℝ → ℝ}
    (hinit : IsAdmissibleInitial t₀ eq.maxDelay φ₁ φ₂ ψ)
    (hf : IsAdmissibleForcing t₀ f₁ f₂) :
    ContractingWith (1 / 2 : ℝ≥0) (bieleckiPicard heq ht₀ ht₀b hinit hf) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, ContinuousMap.dist_le (by positivity)]
  intro t
  let K : ℝ := sysLipConst eq; have hKpos : 0 < K := zero_lt_one.trans_le (one_le_sysLipConst eq)
  let L : ℝ := 2 * K; have hLpos : 0 < L := by dsimp [L]; positivity
  let z₁ := bieleckiScale L w₁; let z₂ := bieleckiScale L w₂
  have hz_diff : ∀ {r : ℝ} (hr : r ∈ Icc t₀ b),
      ‖z₁ ⟨r, hr⟩ - z₂ ⟨r, hr⟩‖ ≤ Real.exp (L * (r - t₀)) * dist w₁ w₂ := fun {r} hr ↦ by
    change ‖Real.exp (L * (r - t₀)) • w₁ ⟨r, hr⟩ - Real.exp (L * (r - t₀)) • w₂ ⟨r, hr⟩‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left
      (ContinuousMap.dist_apply_le_dist (f := w₁) (g := w₂) ⟨r, hr⟩) (Real.exp_nonneg _)
  have hp₁ : ∀ u v : ℝ × ℝ × ℝ, |u.1 - v.1| ≤ ‖u - v‖ := fun u v ↦
    (Prod.norm_def (u - v)) ▸ le_max_left _ _
  have hp₂ : ∀ u v : ℝ × ℝ × ℝ, |u.2.1 - v.2.1| ≤ ‖u - v‖ := fun _ _ ↦ by
    rw [Prod.norm_def, Prod.norm_def]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hp₃ : ∀ u v : ℝ × ℝ × ℝ, |u.2.2 - v.2.2| ≤ ‖u - v‖ := fun _ _ ↦ by
    rw [Prod.norm_def, Prod.norm_def]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hext_diff : ∀ {p : ℝ × ℝ × ℝ → ℝ} {φ : ℝ → ℝ} {s y : ℝ},
      (∀ u v, |p u - p v| ≤ ‖u - v‖) → s ∈ Icc t₀ (t : ℝ) → y ≤ s →
      |extComp ht₀b eq.maxDelay φ p z₁ y - extComp ht₀b eq.maxDelay φ p z₂ y| ≤
        Real.exp (L * (s - t₀)) * dist w₁ w₂ := fun {p φ s y} hp hs hys ↦ by
    by_cases hyt₀ : y ≤ t₀
    · simp only [extComp, delayExt, hyt₀, ↓reduceIte, sub_self, abs_zero]; positivity
    · have hyb : y ∈ Icc t₀ b := ⟨(not_le.mp hyt₀).le, hys.trans (hs.2.trans t.2.2)⟩
      simp only [extComp, delayExt_of_gt (not_le.mp hyt₀), Set.IccExtend_of_mem ht₀b _ hyb]
      have hmul : Real.exp (L * (y - t₀)) * dist w₁ w₂ ≤ Real.exp (L * (s - t₀)) * dist w₁ w₂ :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (sub_le_sub_right hys t₀) hLpos.le)) dist_nonneg
      exact (hp (z₁ ⟨y, hyb⟩) (z₂ ⟨y, hyb⟩)).trans ((hz_diff hyb).trans hmul)
  have hcomp1 : |(picardOp heq ht₀ ht₀b hinit hf z₁ t).1 -
      (picardOp heq ht₀ ht₀b hinit hf z₂ t).1| ≤
      (1 / 2) * Real.exp (L * ((t : ℝ) - t₀)) * dist w₁ w₂ := by
    refine picard_exp_contraction hKpos (one_le_sysLipConst eq) dist_nonneg t.2.1
      ((Continuous.Icc_extend' (continuous_fst.comp (continuous_snd.comp
        z₁.continuous))).intervalIntegrable _ _)
      ((Continuous.Icc_extend' (continuous_fst.comp (continuous_snd.comp
        z₂.continuous))).intervalIntegrable _ _) (Eventually.of_forall fun s hs ↦ ?_)
    have hsb : s ∈ Icc t₀ b := ⟨hs.1.le, hs.2.trans t.2.2⟩
    rw [Set.IccExtend_of_mem ht₀b _ hsb, Set.IccExtend_of_mem ht₀b _ hsb, Real.norm_eq_abs, one_mul]
    exact (hp₂ (z₁ ⟨s, hsb⟩) (z₂ ⟨s, hsb⟩)).trans (hz_diff hsb)
  have hmeas_le : volume.restrict (Icc t₀ (t : ℝ)) ≤ volume.restrict (Ici t₀) :=
    Measure.restrict_mono (fun _ (hs : _ ∈ Icc t₀ (t : ℝ)) ↦ hs.1) le_rfl
  let Ca : ℝ := essSupOn (Ici 0) eq.a₁ + essSupOn (Ici 0) eq.a₂ + essSupOn (Ici 0) eq.a₃
  let Cb : ℝ := essSupOn (Ici 0) eq.b₁ + essSupOn (Ici 0) eq.b₂
  have hCaK : Ca ≤ K := by
    dsimp [Ca, K, sysLipConst]
    linarith [essSupOn_nonneg (Ici 0) eq.b₁, essSupOn_nonneg (Ici 0) eq.b₂]
  have hCbK : Cb ≤ K := by
    dsimp [Cb, K, sysLipConst]
    linarith [essSupOn_nonneg (Ici 0) eq.a₁, essSupOn_nonneg (Ici 0) eq.a₂,
      essSupOn_nonneg (Ici 0) eq.a₃]
  have hcomp2 : |(picardOp heq ht₀ ht₀b hinit hf z₁ t).2.1 -
      (picardOp heq ht₀ ht₀b hinit hf z₂ t).2.1| ≤
      (1 / 2) * Real.exp (L * ((t : ℝ) - t₀)) * dist w₁ w₂ := by
    refine picard_exp_contraction hKpos hCaK dist_nonneg t.2.1
      (intervalIntegrable_of_integrableOn_sub
        (integrableOn_picardRhs₁ heq ht₀ ht₀b hinit hf z₁) t.2)
      (intervalIntegrable_of_integrableOn_sub
        (integrableOn_picardRhs₁ heq ht₀ ht₀b hinit hf z₂) t.2) ?_
    have hae := (ae_restrict_iff' measurableSet_Icc).mp
      (((ae_abs_le_essSupOn_Ici_of_memLp ht₀ heq.memLp_a₁).and
        ((ae_abs_le_essSupOn_Ici_of_memLp ht₀ heq.memLp_a₂).and
          (ae_abs_le_essSupOn_Ici_of_memLp ht₀ heq.memLp_a₃))).filter_mono (ae_mono hmeas_le))
    filter_upwards [hae] with s hs_ae hst
    have hst' := Ioc_subset_Icc_self hst; obtain ⟨ha₁, ha₂, ha₃⟩ := hs_ae hst'
    have hs0 := ht₀.trans hst'.1; let D := Real.exp (L * (s - t₀)) * dist w₁ w₂
    let e₁ z := extComp ht₀b eq.maxDelay φ₂ (fun q ↦ q.2.1) z (eq.h₁ s)
    let e₂ z := extComp ht₀b eq.maxDelay φ₁ (fun q ↦ q.1) z (eq.h₂ s)
    let e₃ z := extComp ht₀b eq.maxDelay ψ (fun q ↦ q.2.2) z (eq.h₃ s)
    have hd1 : |e₁ z₁ - e₁ z₂| ≤ D := hext_diff hp₂ hst' (heq.h₁_le_self hs0) (φ := φ₂)
    have hd2 : |e₂ z₁ - e₂ z₂| ≤ D := hext_diff hp₁ hst' (heq.h₂_le_self hs0) (φ := φ₁)
    have hd3 : |e₃ z₁ - e₃ z₂| ≤ D := hext_diff hp₃ hst' (heq.h₃_le_self hs0) (φ := ψ)
    have hrew : picardRhs₁ eq ht₀b φ₁ φ₂ ψ f₁ z₁ s - picardRhs₁ eq ht₀b φ₁ φ₂ ψ f₁ z₂ s =
        -eq.a₁ s * (e₁ z₁ - e₁ z₂) - eq.a₂ s * (e₂ z₁ - e₂ z₂) -
          eq.a₃ s * (e₃ z₁ - e₃ z₂) + 0 := by dsimp [picardRhs₁, e₁, e₂, e₃]; ring
    rw [Real.norm_eq_abs, hrew]; refine (abs_rhs₁_le ..).trans ?_; rw [abs_zero, add_zero]
    calc _ ≤ essSupOn (Ici 0) eq.a₁ * D + essSupOn (Ici 0) eq.a₂ * D +
            essSupOn (Ici 0) eq.a₃ * D := by gcongr; all_goals exact essSupOn_nonneg _ _
      _ = Ca * D := by dsimp [Ca]; ring
  have hcomp3 : |(picardOp heq ht₀ ht₀b hinit hf z₁ t).2.2 -
      (picardOp heq ht₀ ht₀b hinit hf z₂ t).2.2| ≤
      (1 / 2) * Real.exp (L * ((t : ℝ) - t₀)) * dist w₁ w₂ := by
    refine picard_exp_contraction hKpos hCbK dist_nonneg t.2.1
      (intervalIntegrable_of_integrableOn_sub
        (integrableOn_picardRhs₂ heq ht₀ ht₀b hinit hf z₁) t.2)
      (intervalIntegrable_of_integrableOn_sub
        (integrableOn_picardRhs₂ heq ht₀ ht₀b hinit hf z₂) t.2) ?_
    have hae := (ae_restrict_iff' measurableSet_Icc).mp
      (((ae_abs_le_essSupOn_Ici_of_memLp ht₀ heq.memLp_b₁).and
        (ae_abs_le_essSupOn_Ici_of_memLp ht₀ heq.memLp_b₂)).filter_mono (ae_mono hmeas_le))
    filter_upwards [hae] with s hs_ae hst
    have hst' := Ioc_subset_Icc_self hst; obtain ⟨hb₁, hb₂⟩ := hs_ae hst'
    have hs0 := ht₀.trans hst'.1; let D := Real.exp (L * (s - t₀)) * dist w₁ w₂
    let e₁ z := extComp ht₀b eq.maxDelay ψ (fun q ↦ q.2.2) z (eq.g₁ s)
    let e₂ z := extComp ht₀b eq.maxDelay φ₁ (fun q ↦ q.1) z (eq.g₂ s)
    have hd1 : |e₁ z₁ - e₁ z₂| ≤ D := hext_diff hp₃ hst' (heq.g₁_le_self hs0) (φ := ψ)
    have hd2 : |e₂ z₁ - e₂ z₂| ≤ D := hext_diff hp₁ hst' (heq.g₂_le_self hs0) (φ := φ₁)
    have hrew : picardRhs₂ eq ht₀b φ₁ ψ f₂ z₁ s - picardRhs₂ eq ht₀b φ₁ ψ f₂ z₂ s =
        -eq.b₁ s * (e₁ z₁ - e₁ z₂) - eq.b₂ s * (e₂ z₁ - e₂ z₂) + 0 := by
      dsimp [picardRhs₂, e₁, e₂]; ring
    rw [Real.norm_eq_abs, hrew]; refine (abs_rhs₂_le ..).trans ?_; rw [abs_zero, add_zero]
    calc _ ≤ essSupOn (Ici 0) eq.b₁ * D + essSupOn (Ici 0) eq.b₂ * D := by
          gcongr; all_goals exact essSupOn_nonneg _ _
      _ = Cb * D := by dsimp [Cb]; ring
  have hnorm_P : ‖picardOp heq ht₀ ht₀b hinit hf z₁ t - picardOp heq ht₀ ht₀b hinit hf z₂ t‖ ≤
      (1 / 2) * Real.exp (L * ((t : ℝ) - t₀)) * dist w₁ w₂ := by
    rw [Prod.norm_def, Prod.norm_def]; exact max_le hcomp1 (max_le hcomp2 hcomp3)
  rw [dist_eq_norm]
  change ‖Real.exp (-L * ((t : ℝ) - t₀)) • picardOp heq ht₀ ht₀b hinit hf z₁ t -
    Real.exp (-L * ((t : ℝ) - t₀)) • picardOp heq ht₀ ht₀b hinit hf z₂ t‖ ≤ _
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc Real.exp (-L * ((t : ℝ) - t₀)) *
        ‖picardOp heq ht₀ ht₀b hinit hf z₁ t - picardOp heq ht₀ ht₀b hinit hf z₂ t‖
    _ ≤ Real.exp (-L * ((t : ℝ) - t₀)) * ((1 / 2) * Real.exp (L * ((t : ℝ) - t₀)) * dist w₁ w₂) :=
        mul_le_mul_of_nonneg_left hnorm_P (Real.exp_nonneg _)
    _ = 1 / 2 * dist w₁ w₂ := by
        rw [← mul_assoc, mul_left_comm (Real.exp (-L * ((t : ℝ) - t₀))), ← Real.exp_add,
          show -L * ((t : ℝ) - t₀) + L * ((t : ℝ) - t₀) = 0 by ring, Real.exp_zero, mul_one]

private noncomputable def localSolMap {eq : CoupledDelayEq} {t₀ b : ℝ}
    (heq : eq.IsAdmissible) (ht₀ : 0 ≤ t₀) (ht₀b : t₀ ≤ b)
    {φ₁ φ₂ ψ f₁ f₂ : ℝ → ℝ}
    (hinit : IsAdmissibleInitial t₀ eq.maxDelay φ₁ φ₂ ψ)
    (hf : IsAdmissibleForcing t₀ f₁ f₂) : C(Icc t₀ b, ℝ × ℝ × ℝ) :=
  let _ : Nonempty C(Icc t₀ b, ℝ × ℝ × ℝ) := ⟨ContinuousMap.const _ (φ₁ t₀, φ₂ t₀, ψ t₀)⟩
  bieleckiScale (2 * sysLipConst eq)
    ((contractingWith_bieleckiPicard heq ht₀ ht₀b hinit hf).fixedPoint
      (bieleckiPicard heq ht₀ ht₀b hinit hf))

private lemma picardOp_localSolMap {eq : CoupledDelayEq} {t₀ b : ℝ}
    (heq : eq.IsAdmissible) (ht₀ : 0 ≤ t₀) (ht₀b : t₀ ≤ b)
    {φ₁ φ₂ ψ f₁ f₂ : ℝ → ℝ}
    (hinit : IsAdmissibleInitial t₀ eq.maxDelay φ₁ φ₂ ψ)
    (hf : IsAdmissibleForcing t₀ f₁ f₂) :
    picardOp heq ht₀ ht₀b hinit hf (localSolMap heq ht₀ ht₀b hinit hf) =
      localSolMap heq ht₀ ht₀b hinit hf := by
  let _ : Nonempty C(Icc t₀ b, ℝ × ℝ × ℝ) := ⟨ContinuousMap.const _ (φ₁ t₀, φ₂ t₀, ψ t₀)⟩
  have h1 := congrArg (bieleckiScale (2 * sysLipConst eq))
    ((contractingWith_bieleckiPicard heq ht₀ ht₀b hinit hf).fixedPoint_isFixedPt)
  simpa only [localSolMap, bieleckiPicard, bieleckiScale_neg_cancel] using h1

private lemma localSolMap_t₀ {eq : CoupledDelayEq} {t₀ b : ℝ}
    (heq : eq.IsAdmissible) (ht₀ : 0 ≤ t₀) (ht₀b : t₀ ≤ b)
    {φ₁ φ₂ ψ f₁ f₂ : ℝ → ℝ}
    (hinit : IsAdmissibleInitial t₀ eq.maxDelay φ₁ φ₂ ψ)
    (hf : IsAdmissibleForcing t₀ f₁ f₂) :
    localSolMap heq ht₀ ht₀b hinit hf ⟨t₀, left_mem_Icc.mpr ht₀b⟩ = (φ₁ t₀, φ₂ t₀, ψ t₀) := by
  have h := congrArg (fun u : C(Icc t₀ b, ℝ × ℝ × ℝ) ↦ u ⟨t₀, left_mem_Icc.mpr ht₀b⟩)
    (picardOp_localSolMap heq ht₀ ht₀b hinit hf).symm
  simpa [picardOp] using h

private noncomputable def localTriple {eq : CoupledDelayEq} {t₀ b : ℝ}
    (heq : eq.IsAdmissible) (ht₀ : 0 ≤ t₀) (ht₀b : t₀ ≤ b)
    {φ₁ φ₂ ψ f₁ f₂ : ℝ → ℝ}
    (hinit : IsAdmissibleInitial t₀ eq.maxDelay φ₁ φ₂ ψ)
    (hf : IsAdmissibleForcing t₀ f₁ f₂) (t : ℝ) : ℝ × ℝ × ℝ :=
  let z := localSolMap heq ht₀ ht₀b hinit hf
  (if t ≤ t₀ then φ₁ t else Set.IccExtend ht₀b (fun r ↦ (z r).1) t,
   if t ≤ t₀ then φ₂ t else Set.IccExtend ht₀b (fun r ↦ (z r).2.1) t,
   if t ≤ t₀ then ψ t else Set.IccExtend ht₀b (fun r ↦ (z r).2.2) t)

private lemma localTriple_spec {eq : CoupledDelayEq} {t₀ b : ℝ}
    (heq : eq.IsAdmissible) (ht₀ : 0 ≤ t₀) (ht₀b : t₀ ≤ b)
    {φ₁ φ₂ ψ f₁ f₂ : ℝ → ℝ}
    (hinit : IsAdmissibleInitial t₀ eq.maxDelay φ₁ φ₂ ψ)
    (hf : IsAdmissibleForcing t₀ f₁ f₂) :
    (∀ t ≤ t₀,
      (localTriple heq ht₀ ht₀b hinit hf t).1 = φ₁ t ∧
      (localTriple heq ht₀ ht₀b hinit hf t).2.1 = φ₂ t ∧
      (localTriple heq ht₀ ht₀b hinit hf t).2.2 = ψ t) ∧
    (∀ t (ht : t ∈ Icc t₀ b), localTriple heq ht₀ ht₀b hinit hf t =
      localSolMap heq ht₀ ht₀b hinit hf ⟨t, ht⟩) ∧
    (ContinuousOn (fun t ↦ (localTriple heq ht₀ ht₀b hinit hf t).1) (Icc t₀ b) ∧
     ContinuousOn (fun t ↦ (localTriple heq ht₀ ht₀b hinit hf t).2.1) (Icc t₀ b) ∧
     ContinuousOn (fun t ↦ (localTriple heq ht₀ ht₀b hinit hf t).2.2) (Icc t₀ b)) ∧
    (∀ t ∈ Icc t₀ b, (localTriple heq ht₀ ht₀b hinit hf t).1 =
      φ₁ t₀ + ∫ s in t₀..t, (localTriple heq ht₀ ht₀b hinit hf s).2.1) ∧
    (∀ t ∈ Icc t₀ b, (localTriple heq ht₀ ht₀b hinit hf t).2.1 = φ₂ t₀ + ∫ s in t₀..t,
      (-eq.a₁ s * (localTriple heq ht₀ ht₀b hinit hf (eq.h₁ s)).2.1 -
       eq.a₂ s * (localTriple heq ht₀ ht₀b hinit hf (eq.h₂ s)).1 -
       eq.a₃ s * (localTriple heq ht₀ ht₀b hinit hf (eq.h₃ s)).2.2 + f₁ s)) ∧
    (∀ t ∈ Icc t₀ b, (localTriple heq ht₀ ht₀b hinit hf t).2.2 = ψ t₀ + ∫ s in t₀..t,
      (-eq.b₁ s * (localTriple heq ht₀ ht₀b hinit hf (eq.g₁ s)).2.2 -
       eq.b₂ s * (localTriple heq ht₀ ht₀b hinit hf (eq.g₂ s)).1 + f₂ s)) ∧
    IntegrableOn (fun s ↦ -eq.a₁ s * (localTriple heq ht₀ ht₀b hinit hf (eq.h₁ s)).2.1 -
      eq.a₂ s * (localTriple heq ht₀ ht₀b hinit hf (eq.h₂ s)).1 -
      eq.a₃ s * (localTriple heq ht₀ ht₀b hinit hf (eq.h₃ s)).2.2 + f₁ s) (Icc t₀ b) volume ∧
    IntegrableOn (fun s ↦ -eq.b₁ s * (localTriple heq ht₀ ht₀b hinit hf (eq.g₁ s)).2.2 -
      eq.b₂ s * (localTriple heq ht₀ ht₀b hinit hf (eq.g₂ s)).1 + f₂ s) (Icc t₀ b) volume := by
  let z := localSolMap heq ht₀ ht₀b hinit hf
  have hfix := picardOp_localSolMap heq ht₀ ht₀b hinit hf
  have hzt₀ := localSolMap_t₀ heq ht₀ ht₀b hinit hf
  have hinit_eq : ∀ t ≤ t₀,
      (localTriple heq ht₀ ht₀b hinit hf t).1 = φ₁ t ∧
      (localTriple heq ht₀ ht₀b hinit hf t).2.1 = φ₂ t ∧
      (localTriple heq ht₀ ht₀b hinit hf t).2.2 = ψ t := fun t ht ↦ by simp [localTriple, ht]
  have hmem_eq : ∀ t (ht : t ∈ Icc t₀ b),
      localTriple heq ht₀ ht₀b hinit hf t = z ⟨t, ht⟩ := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | hlt
    · simp only [localTriple, le_rfl, ↓reduceIte]; exact hzt₀.symm
    · simp only [localTriple, not_le.mpr hlt, ↓reduceIte, Set.IccExtend_of_mem ht₀b _ ht]; rfl
  have hext : ∀ {y : ℝ}, t₀ - eq.maxDelay ≤ y → y ≤ b →
      extComp ht₀b eq.maxDelay φ₁ (fun q ↦ q.1) z y =
        (localTriple heq ht₀ ht₀b hinit hf y).1 ∧
      extComp ht₀b eq.maxDelay φ₂ (fun q ↦ q.2.1) z y =
        (localTriple heq ht₀ ht₀b hinit hf y).2.1 ∧
      extComp ht₀b eq.maxDelay ψ (fun q ↦ q.2.2) z y =
        (localTriple heq ht₀ ht₀b hinit hf y).2.2 := fun {y} hy0 hyb ↦ by
    by_cases hyt₀ : y ≤ t₀
    · simp [extComp, delayExt_of_mem_Icc ⟨hy0, hyt₀⟩,
        (hinit_eq y hyt₀).1, (hinit_eq y hyt₀).2.1, (hinit_eq y hyt₀).2.2]
    · have hym : y ∈ Icc t₀ b := ⟨(not_le.mp hyt₀).le, hyb⟩
      simp [extComp, delayExt_of_gt (not_le.mp hyt₀),
        Set.IccExtend_of_mem ht₀b _ hym, hmem_eq y hym, z]
  have hrhs₁_eq : ∀ s ∈ Icc t₀ b, picardRhs₁ eq ht₀b φ₁ φ₂ ψ f₁ z s =
      -eq.a₁ s * (localTriple heq ht₀ ht₀b hinit hf (eq.h₁ s)).2.1 -
      eq.a₂ s * (localTriple heq ht₀ ht₀b hinit hf (eq.h₂ s)).1 -
      eq.a₃ s * (localTriple heq ht₀ ht₀b hinit hf (eq.h₃ s)).2.2 + f₁ s := fun s hs ↦ by
    have hs0 := ht₀.trans hs.1; dsimp [picardRhs₁]
    rw [(hext (heq.t₀_sub_maxDelay_le_h₁ ht₀ hs.1) ((heq.h₁_le_self hs0).trans hs.2)).2.1,
      (hext (heq.t₀_sub_maxDelay_le_h₂ ht₀ hs.1) ((heq.h₂_le_self hs0).trans hs.2)).1,
      (hext (heq.t₀_sub_maxDelay_le_h₃ ht₀ hs.1) ((heq.h₃_le_self hs0).trans hs.2)).2.2]
  have hrhs₂_eq : ∀ s ∈ Icc t₀ b, picardRhs₂ eq ht₀b φ₁ ψ f₂ z s =
      -eq.b₁ s * (localTriple heq ht₀ ht₀b hinit hf (eq.g₁ s)).2.2 -
      eq.b₂ s * (localTriple heq ht₀ ht₀b hinit hf (eq.g₂ s)).1 + f₂ s := fun s hs ↦ by
    have hs0 := ht₀.trans hs.1; dsimp [picardRhs₂]
    rw [(hext (heq.t₀_sub_maxDelay_le_g₁ ht₀ hs.1) ((heq.g₁_le_self hs0).trans hs.2)).2.2,
      (hext (heq.t₀_sub_maxDelay_le_g₂ ht₀ hs.1) ((heq.g₂_le_self hs0).trans hs.2)).1]
  have hc_sub : ContinuousOn (fun t ↦ (localTriple heq ht₀ ht₀b hinit hf t)) (Icc t₀ b) :=
    (Continuous.Icc_extend' z.continuous).continuousOn.congr fun t ht ↦ by
      rw [Set.IccExtend_of_mem ht₀b _ ht, hmem_eq t ht]
  refine ⟨hinit_eq, hmem_eq, ⟨continuous_fst.comp_continuousOn hc_sub,
      continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn hc_sub),
      continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn hc_sub)⟩,
    fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_,
    (integrableOn_picardRhs₁ heq ht₀ ht₀b hinit hf z).congr_fun hrhs₁_eq measurableSet_Icc,
    (integrableOn_picardRhs₂ heq ht₀ ht₀b hinit hf z).congr_fun hrhs₂_eq measurableSet_Icc⟩
  · have hz := congrArg (fun m : C(Icc t₀ b, ℝ × ℝ × ℝ) ↦ (m ⟨t, ht⟩).1) hfix.symm
    rw [hmem_eq t ht]; refine hz.trans ?_; dsimp [picardOp]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs; have hsb : s ∈ Icc t₀ b := ⟨hs.1, hs.2.trans ht.2⟩
    rw [Set.IccExtend_of_mem ht₀b _ hsb, ← hmem_eq s hsb]
  · have hz := congrArg (fun m : C(Icc t₀ b, ℝ × ℝ × ℝ) ↦ (m ⟨t, ht⟩).2.1) hfix.symm
    rw [hmem_eq t ht]; refine hz.trans ?_; dsimp [picardOp]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs; exact hrhs₁_eq s ⟨hs.1, hs.2.trans ht.2⟩
  · have hz := congrArg (fun m : C(Icc t₀ b, ℝ × ℝ × ℝ) ↦ (m ⟨t, ht⟩).2.2) hfix.symm
    rw [hmem_eq t ht]; refine hz.trans ?_; dsimp [picardOp]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs; exact hrhs₂_eq s ⟨hs.1, hs.2.trans ht.2⟩

private lemma localSolMap_overlap {eq : CoupledDelayEq} {t₀ b₁ b₂ : ℝ}
    (heq : eq.IsAdmissible) (ht₀ : 0 ≤ t₀) (hb₁ : t₀ ≤ b₁) (hb₁₂ : b₁ ≤ b₂)
    {φ₁ φ₂ ψ f₁ f₂ : ℝ → ℝ}
    (hinit : IsAdmissibleInitial t₀ eq.maxDelay φ₁ φ₂ ψ)
    (hf : IsAdmissibleForcing t₀ f₁ f₂) :
    ∀ t (ht₁ : t ∈ Icc t₀ b₁),
      localSolMap heq ht₀ hb₁ hinit hf ⟨t, ht₁⟩ =
        localSolMap heq ht₀ (hb₁.trans hb₁₂) hinit hf ⟨t, ⟨ht₁.1, ht₁.2.trans hb₁₂⟩⟩ := by
  have hb₂ : t₀ ≤ b₂ := hb₁.trans hb₁₂
  obtain ⟨hi₁, hm₁, ⟨hx₁_c, hv₁_c, hu₁_c⟩, hx₁_int, hv₁_int, hu₁_int, hiv₁, hiu₁⟩ :=
    localTriple_spec heq ht₀ hb₁ hinit hf
  obtain ⟨hi₂, hm₂, ⟨hx₂_c, hv₂_c, hu₂_c⟩, hx₂_int, hv₂_int, hu₂_int, hiv₂, hiu₂⟩ :=
    localTriple_spec heq ht₀ hb₂ hinit hf
  let x₁ : ℝ → ℝ := fun t ↦ (localTriple heq ht₀ hb₁ hinit hf t).1
  let v₁ : ℝ → ℝ := fun t ↦ (localTriple heq ht₀ hb₁ hinit hf t).2.1
  let u₁ : ℝ → ℝ := fun t ↦ (localTriple heq ht₀ hb₁ hinit hf t).2.2
  let x₂ : ℝ → ℝ := fun t ↦ (localTriple heq ht₀ hb₂ hinit hf t).1
  let v₂ : ℝ → ℝ := fun t ↦ (localTriple heq ht₀ hb₂ hinit hf t).2.1
  let u₂ : ℝ → ℝ := fun t ↦ (localTriple heq ht₀ hb₂ hinit hf t).2.2
  have hsub : Icc t₀ b₁ ⊆ Icc t₀ b₂ := Icc_subset_Icc_right hb₁₂
  have hdiff_x : ∀ t ∈ Icc t₀ b₁, (x₁ - x₂) t = (0 : ℝ → ℝ) t₀ + ∫ s in t₀..t, (v₁ - v₂) s := by
    intro t ht
    have hv1 := intervalIntegrable_of_integrableOn_sub hv₁_c.integrableOn_Icc ht
    have hv2 := intervalIntegrable_of_integrableOn_sub (hv₂_c.mono hsub).integrableOn_Icc ht
    simp only [Pi.sub_apply, Pi.zero_apply, zero_add]; dsimp only [x₁, x₂]
    rw [hx₁_int t ht, hx₂_int t (hsub ht), add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub hv1 hv2]
  have hdiff_v : ∀ t ∈ Icc t₀ b₁, (v₁ - v₂) t = (0 : ℝ → ℝ) t₀ + ∫ s in t₀..t,
      (-eq.a₁ s * (v₁ - v₂) (eq.h₁ s) - eq.a₂ s * (x₁ - x₂) (eq.h₂ s) -
        eq.a₃ s * (u₁ - u₂) (eq.h₃ s) + (0 : ℝ → ℝ) s) := by
    intro t ht
    simp only [Pi.sub_apply, Pi.zero_apply, zero_add, add_zero]; dsimp only [v₁, v₂]
    rw [hv₁_int t ht, hv₂_int t (hsub ht), add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
      (intervalIntegrable_of_integrableOn_sub hiv₁ ht)
      (intervalIntegrable_of_integrableOn_sub (hiv₂.mono_set hsub) ht)]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      dsimp only [Pi.sub_apply, x₁, v₁, u₁, x₂, v₂, u₂]; ring
  have hdiff_u : ∀ t ∈ Icc t₀ b₁, (u₁ - u₂) t = (0 : ℝ → ℝ) t₀ + ∫ s in t₀..t,
      (-eq.b₁ s * (u₁ - u₂) (eq.g₁ s) - eq.b₂ s * (x₁ - x₂) (eq.g₂ s) + (0 : ℝ → ℝ) s) := by
    intro t ht
    simp only [Pi.sub_apply, Pi.zero_apply, zero_add, add_zero]; dsimp only [u₁, u₂]
    rw [hu₁_int t ht, hu₂_int t (hsub ht), add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
      (intervalIntegrable_of_integrableOn_sub hiu₁ ht)
      (intervalIntegrable_of_integrableOn_sub (hiu₂.mono_set hsub) ht)]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      dsimp only [Pi.sub_apply, x₁, u₁, x₂, u₂]; ring
  have hinit0 : ∀ {f₁ f₂ : ℝ → ℝ}, (∀ t ≤ t₀, f₁ t = f₂ t) →
      ∀ t ∈ Icc (t₀ - eq.maxDelay) t₀, (f₁ - f₂) t = (0 : ℝ → ℝ) t := fun hf _ ht ↦ by
    dsimp only [Pi.sub_apply, Pi.zero_apply]; rw [hf _ ht.2, sub_self]
  have hgr := single_integral_gronwall_bound heq ht₀ hb₁
    (isAdmissibleInitial_zero t₀ eq.maxDelay) (isAdmissibleForcing_zero t₀)
    (hx₁_c.sub (hx₂_c.mono hsub)) (hv₁_c.sub (hv₂_c.mono hsub)) (hu₁_c.sub (hu₂_c.mono hsub))
    (hinit0 fun t ht ↦ (hi₁ t ht).1.trans (hi₂ t ht).1.symm)
    (hinit0 fun t ht ↦ (hi₁ t ht).2.1.trans (hi₂ t ht).2.1.symm)
    (hinit0 fun t ht ↦ (hi₁ t ht).2.2.trans (hi₂ t ht).2.2.symm) hdiff_x hdiff_v hdiff_u
  intro t ht₁
  have hle0 := hgr t ht₁
  simp only [initSupNorm_zero, mul_zero, Pi.zero_apply, abs_zero, add_zero,
    intervalIntegral.integral_zero, zero_mul, Pi.sub_apply] at hle0
  obtain ⟨htx, htv, htu⟩ := eq_of_sum_abs_le_zero hle0
  rw [← hm₁ t ht₁, ← hm₂ t (hsub ht₁)]; exact Prod.ext htx (Prod.ext htv htu)

private noncomputable def stitchIdx (t₀ t : ℝ) : ℕ := Nat.floor (max (t - t₀) 0)

private lemma le_stitchUpper {t₀ t : ℝ} (ht : t₀ ≤ t) :
    t < t₀ + ((stitchIdx t₀ t : ℝ) + 1) := by
  have hfl : t - t₀ < (stitchIdx t₀ t : ℝ) + 1 := by
    simpa [stitchIdx, max_eq_left (sub_nonneg.mpr ht)] using Nat.lt_floor_add_one (max (t - t₀) 0)
  linarith

private lemma t₀_le_blockEnd (t₀ : ℝ) (N : ℕ) : t₀ ≤ t₀ + ((N : ℝ) + 1) := by
  have : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
  linarith

private noncomputable def coupledSolTriple {eq : CoupledDelayEq} {t₀ : ℝ}
    {φ₁ φ₂ ψ f₁ f₂ : ℝ → ℝ}
    (heq : eq.IsAdmissible) (ht₀ : 0 ≤ t₀)
    (hinit : IsAdmissibleInitial t₀ eq.maxDelay φ₁ φ₂ ψ)
    (hf : IsAdmissibleForcing t₀ f₁ f₂) (t : ℝ) : ℝ × ℝ × ℝ :=
  if h : t ≤ t₀ then (φ₁ t, φ₂ t, ψ t)
  else
    let N := stitchIdx t₀ t
    let ht_le := (not_le.mp h).le
    localSolMap heq ht₀ (t₀_le_blockEnd t₀ N) hinit hf ⟨t, ⟨ht_le, (le_stitchUpper ht_le).le⟩⟩

private lemma coupledSolTriple_eq_localTriple {eq : CoupledDelayEq} {t₀ : ℝ}
    {φ₁ φ₂ ψ f₁ f₂ : ℝ → ℝ}
    (heq : eq.IsAdmissible) (ht₀ : 0 ≤ t₀)
    (hinit : IsAdmissibleInitial t₀ eq.maxDelay φ₁ φ₂ ψ)
    (hf : IsAdmissibleForcing t₀ f₁ f₂) (N : ℕ) {t : ℝ}
    (ht : t ≤ t₀ + ((N : ℝ) + 1)) :
    coupledSolTriple heq ht₀ hinit hf t =
      localTriple heq ht₀ (t₀_le_blockEnd t₀ N) hinit hf t := by
  have hspec := localTriple_spec heq ht₀ (t₀_le_blockEnd t₀ N) hinit hf
  by_cases hle : t ≤ t₀
  · have hlt := hspec.1 t hle; simp only [coupledSolTriple, hle, ↓reduceDIte]
    exact Prod.ext hlt.1.symm (Prod.ext hlt.2.1.symm hlt.2.2.symm)
  · have hlt := not_le.mp hle; have htN : t ∈ Icc t₀ (t₀ + ((N : ℝ) + 1)) := ⟨hlt.le, ht⟩
    rw [hspec.2.1 t htN]; simp only [coupledSolTriple, hle, ↓reduceDIte]
    let N' := stitchIdx t₀ t; let M := max N N'
    have hNM : t₀ + ((N : ℝ) + 1) ≤ t₀ + ((M : ℝ) + 1) := by
      have : (N : ℝ) ≤ M := Nat.cast_le.mpr (le_max_left N N'); linarith
    have hN'M : t₀ + ((N' : ℝ) + 1) ≤ t₀ + ((M : ℝ) + 1) := by
      have : (N' : ℝ) ≤ M := Nat.cast_le.mpr (le_max_right N N'); linarith
    have h1 := localSolMap_overlap heq ht₀ (t₀_le_blockEnd t₀ N') hN'M hinit hf t
      ⟨hlt.le, (le_stitchUpper hlt.le).le⟩
    exact h1.trans (localSolMap_overlap heq ht₀ (t₀_le_blockEnd t₀ N) hNM hinit hf t htN).symm

/-- Canonical global Carathéodory solution `(x, u)` of the non-homogeneous coupled delay system
starting at `t₀`. -/
noncomputable def coupledSol {eq : CoupledDelayEq} {t₀ : ℝ} {φ₁ φ₂ ψ f₁ f₂ : ℝ → ℝ}
    (heq : eq.IsAdmissible) (ht₀ : 0 ≤ t₀)
    (hinit : IsAdmissibleInitial t₀ eq.maxDelay φ₁ φ₂ ψ)
    (hf : IsAdmissibleForcing t₀ f₁ f₂) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun t ↦ (coupledSolTriple heq ht₀ hinit hf t).1,
   fun t ↦ (coupledSolTriple heq ht₀ hinit hf t).2.2)

/-- The canonical function `coupledSol` is a global Carathéodory solution of the coupled delay
differential system. -/
theorem isCoupledDelaySol_coupledSol {eq : CoupledDelayEq} {t₀ : ℝ}
    {φ₁ φ₂ ψ f₁ f₂ : ℝ → ℝ}
    (heq : eq.IsAdmissible) (ht₀ : 0 ≤ t₀)
    (hinit : IsAdmissibleInitial t₀ eq.maxDelay φ₁ φ₂ ψ)
    (hf : IsAdmissibleForcing t₀ f₁ f₂) :
    IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ f₁ f₂
      (coupledSol heq ht₀ hinit hf).1 (coupledSol heq ht₀ hinit hf).2 := by
  let x := (coupledSol heq ht₀ hinit hf).1; let u := (coupledSol heq ht₀ hinit hf).2
  let v : ℝ → ℝ := fun t ↦ (coupledSolTriple heq ht₀ hinit hf t).2.1
  have hx_init : ∀ t ≤ t₀, x t = φ₁ t := fun t ht ↦ by simp [x, coupledSol, coupledSolTriple, ht]
  have hu_init : ∀ t ≤ t₀, u t = ψ t := fun t ht ↦ by simp [u, coupledSol, coupledSolTriple, ht]
  have hv_init : ∀ t ≤ t₀, v t = φ₂ t := fun t ht ↦ by simp [v, coupledSolTriple, ht]
  have hagree : ∀ N : ℕ, ∀ y ≤ t₀ + ((N : ℝ) + 1),
      x y = (localTriple heq ht₀ (t₀_le_blockEnd t₀ N) hinit hf y).1 ∧
      v y = (localTriple heq ht₀ (t₀_le_blockEnd t₀ N) hinit hf y).2.1 ∧
      u y = (localTriple heq ht₀ (t₀_le_blockEnd t₀ N) hinit hf y).2.2 := fun N y hy ↦ by
    have h := coupledSolTriple_eq_localTriple heq ht₀ hinit hf N hy
    exact ⟨congrArg Prod.fst h, congrArg (fun p ↦ p.2.1) h, congrArg (fun p ↦ p.2.2) h⟩
  have hx_int_N : ∀ (N : ℕ) (t : ℝ), t ∈ Icc t₀ (t₀ + ((N : ℝ) + 1)) →
      x t = φ₁ t₀ + ∫ s in t₀..t, v s := fun N t ht ↦ by
    have hsp := (localTriple_spec heq ht₀ (t₀_le_blockEnd t₀ N) hinit hf).2.2.2.1 t ht
    rw [(hagree N t ht.2).1, hsp]; congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs; exact (hagree N s (hs.2.trans ht.2)).2.1.symm
  have hx_deriv : ∀ t ≥ t₀, HasDerivWithinAt x (v t) (Ici t₀) t := by
    intro t ht; let N := stitchIdx t₀ t; have hltN : t < t₀ + ((N : ℝ) + 1) := le_stitchUpper ht
    let vc : ℝ → ℝ := Set.IccExtend (t₀_le_blockEnd t₀ N)
      (fun r ↦ (localSolMap heq ht₀ (t₀_le_blockEnd t₀ N) hinit hf r).2.1)
    have hvc_cont : Continuous vc := Continuous.Icc_extend' (continuous_fst.comp
      (continuous_snd.comp (localSolMap heq ht₀ (t₀_le_blockEnd t₀ N) hinit hf).continuous))
    have hderiv_vc : HasDerivWithinAt (fun r ↦ φ₁ t₀ + ∫ s in t₀..r, vc s) (vc t) (Ici t₀) t :=
      ((intervalIntegral.integral_hasDerivAt_right (hvc_cont.intervalIntegrable _ _)
        hvc_cont.stronglyMeasurable.stronglyMeasurableAtFilter
        hvc_cont.continuousAt).const_add (φ₁ t₀)).hasDerivWithinAt
    have hvc_eq : ∀ r ∈ Icc t₀ (t₀ + ((N : ℝ) + 1)), vc r = v r := fun r hr ↦ by
      have hm := (localTriple_spec heq ht₀ (t₀_le_blockEnd t₀ N) hinit hf).2.1 r hr
      rw [(hagree N r hr.2).2.1, hm]; exact Set.IccExtend_of_mem (t₀_le_blockEnd t₀ N) _ hr
    have hx_vc : ∀ r ∈ Icc t₀ (t₀ + ((N : ℝ) + 1)), x r = φ₁ t₀ + ∫ s in t₀..r, vc s :=
      fun r hr ↦ by
        rw [hx_int_N N r hr]; congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hr.1] at hs; exact (hvc_eq s ⟨hs.1, hs.2.trans hr.2⟩).symm
    rw [hvc_eq t ⟨ht, hltN.le⟩] at hderiv_vc
    refine hderiv_vc.congr_of_eventuallyEq (eventually_nhdsWithin_iff.mpr ?_)
      (hx_vc t ⟨ht, hltN.le⟩)
    filter_upwards [mem_nhds_iff.mpr ⟨Iio (t₀ + ((N : ℝ) + 1)), Subset.rfl, isOpen_Iio, hltN⟩]
      with r hr_lt hr_ge using hx_vc r ⟨hr_ge, hr_lt.le⟩
  have hvel_eq : vel φ₂ t₀ x = v := by
    ext t; by_cases hle : t ≤ t₀
    · rw [vel_apply_of_le φ₂ x hle, hv_init t hle]
    · have hgt := not_le.mp hle; rw [vel_eq_deriv_of_gt φ₂ x hgt]
      exact ((hx_deriv t hgt.le).hasDerivAt (Ici_mem_nhds hgt)).deriv
  have hblock_ac : ∀ N : ℕ,
      AbsolutelyContinuousOnInterval x t₀ (t₀ + ((N : ℝ) + 1)) ∧
      (AbsolutelyContinuousOnInterval v t₀ (t₀ + ((N : ℝ) + 1)) ∧
        ∀ᵐ t ∂volume.restrict (Icc t₀ (t₀ + ((N : ℝ) + 1))),
          HasDerivAt v (-eq.a₁ t * v (eq.h₁ t) - eq.a₂ t * x (eq.h₂ t) -
            eq.a₃ t * u (eq.h₃ t) + f₁ t) t) ∧
      (AbsolutelyContinuousOnInterval u t₀ (t₀ + ((N : ℝ) + 1)) ∧
        ∀ᵐ t ∂volume.restrict (Icc t₀ (t₀ + ((N : ℝ) + 1))),
          HasDerivAt u (-eq.b₁ t * u (eq.g₁ t) - eq.b₂ t * x (eq.g₂ t) + f₂ t) t) := by
    intro N; let bN := t₀ + ((N : ℝ) + 1); have hbN := t₀_le_blockEnd t₀ N
    obtain ⟨_, _, ⟨_, hvN_c, _⟩, _, hvN_int, huN_int, hivN, hiuN⟩ :=
      localTriple_spec heq ht₀ hbN hinit hf
    have hdelay_eq : ∀ s ∈ Icc t₀ bN,
        (-eq.a₁ s * (localTriple heq ht₀ hbN hinit hf (eq.h₁ s)).2.1 -
          eq.a₂ s * (localTriple heq ht₀ hbN hinit hf (eq.h₂ s)).1 -
          eq.a₃ s * (localTriple heq ht₀ hbN hinit hf (eq.h₃ s)).2.2 + f₁ s =
          -eq.a₁ s * v (eq.h₁ s) - eq.a₂ s * x (eq.h₂ s) - eq.a₃ s * u (eq.h₃ s) + f₁ s) ∧
        (-eq.b₁ s * (localTriple heq ht₀ hbN hinit hf (eq.g₁ s)).2.2 -
          eq.b₂ s * (localTriple heq ht₀ hbN hinit hf (eq.g₂ s)).1 + f₂ s =
          -eq.b₁ s * u (eq.g₁ s) - eq.b₂ s * x (eq.g₂ s) + f₂ s) := fun s hs ↦ by
      have hs0 := ht₀.trans hs.1
      rw [(hagree N _ ((heq.h₁_le_self hs0).trans hs.2)).2.1,
        (hagree N _ ((heq.h₂_le_self hs0).trans hs.2)).1,
        (hagree N _ ((heq.h₃_le_self hs0).trans hs.2)).2.2,
        (hagree N _ ((heq.g₁_le_self hs0).trans hs.2)).2.2,
        (hagree N _ ((heq.g₂_le_self hs0).trans hs.2)).1]; exact ⟨rfl, rfl⟩
    refine ⟨((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hbN (hvN_c.congr fun s hs ↦ (hagree N s hs.2).2.1).integrableOn_Icc).mpr
        fun t ht ↦ by rw [hx_init t₀ le_rfl]; exact hx_int_N N t ht).1, ?_, ?_⟩
    · refine (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hbN (hivN.congr_fun (fun s hs ↦ (hdelay_eq s hs).1) measurableSet_Icc)).mpr fun t ht ↦ ?_
      rw [hv_init t₀ le_rfl, (hagree N t ht.2).2.1, hvN_int t ht]; congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs; exact (hdelay_eq s ⟨hs.1, hs.2.trans ht.2⟩).1
    · refine (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hbN (hiuN.congr_fun (fun s hs ↦ (hdelay_eq s hs).2) measurableSet_Icc)).mpr fun t ht ↦ ?_
      rw [hu_init t₀ le_rfl, (hagree N t ht.2).2.2, huN_int t ht]; congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs; exact (hdelay_eq s ⟨hs.1, hs.2.trans ht.2⟩).2
  have lac_of_blocks : ∀ {f : ℝ → ℝ},
      (∀ N : ℕ, AbsolutelyContinuousOnInterval f t₀ (t₀ + ((N : ℝ) + 1))) →
      ODE.IsLocallyACOnIci f t₀ := fun hf p q hp hpq ↦ (hf (stitchIdx t₀ q)).mono (by
    rw [uIcc_of_le hpq, uIcc_of_le (t₀_le_blockEnd t₀ (stitchIdx t₀ q))]
    exact Icc_subset_Icc hp (le_stitchUpper (hp.trans hpq)).le)
  have hunion : Ici t₀ = ⋃ N : ℕ, Icc t₀ (t₀ + ((N : ℝ) + 1)) := by
    ext t; simp only [mem_Ici, mem_iUnion, mem_Icc]
    exact ⟨fun ht ↦ ⟨stitchIdx t₀ t, ht, (le_stitchUpper ht).le⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
  refine (isCoupledDelaySol_iff eq t₀ φ₁ φ₂ ψ f₁ f₂ x u).mpr
    ⟨hx_init, hu_init, lac_of_blocks fun N ↦ (hblock_ac N).1,
     hvel_eq ▸ lac_of_blocks fun N ↦ (hblock_ac N).2.1.1,
     lac_of_blocks fun N ↦ (hblock_ac N).2.2.1, fun t ht ↦ hvel_eq ▸ hx_deriv t ht, ?_, ?_⟩
  · rw [hvel_eq]
    exact ((MeasureTheory.ae_restrict_iUnion_iff _ _).mpr fun N ↦ (hblock_ac N).2.1.2).filter_mono
      (ae_mono (Measure.restrict_mono (hunion ▸ Ioi_subset_Ici_self) le_rfl))
  · exact ((MeasureTheory.ae_restrict_iUnion_iff _ _).mpr fun N ↦ (hblock_ac N).2.2.2).filter_mono
      (ae_mono (Measure.restrict_mono (hunion ▸ Ioi_subset_Ici_self) le_rfl))

/-- **Global existence** of Carathéodory solutions for the coupled delay differential system. -/
theorem exists_isCoupledDelaySol {eq : CoupledDelayEq} {t₀ : ℝ} {φ₁ φ₂ ψ f₁ f₂ : ℝ → ℝ}
    (heq : eq.IsAdmissible) (ht₀ : 0 ≤ t₀)
    (hinit : IsAdmissibleInitial t₀ eq.maxDelay φ₁ φ₂ ψ) (hf : IsAdmissibleForcing t₀ f₁ f₂) :
    ∃ x u : ℝ → ℝ, IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ f₁ f₂ x u :=
  ⟨_, _, isCoupledDelaySol_coupledSol heq ht₀ hinit hf⟩

/-- **Global existence and uniqueness** of Carathéodory solutions for the coupled delay
differential system. -/
theorem existsUnique_isCoupledDelaySol {eq : CoupledDelayEq} {t₀ : ℝ} {φ₁ φ₂ ψ f₁ f₂ : ℝ → ℝ}
    (heq : eq.IsAdmissible) (ht₀ : 0 ≤ t₀)
    (hinit : IsAdmissibleInitial t₀ eq.maxDelay φ₁ φ₂ ψ) (hf : IsAdmissibleForcing t₀ f₁ f₂) :
    ∃! p : (ℝ → ℝ) × (ℝ → ℝ), IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ f₁ f₂ p.1 p.2 :=
  ⟨coupledSol heq ht₀ hinit hf, isCoupledDelaySol_coupledSol heq ht₀ hinit hf, fun _ hq ↦ by
    have heq_xu := eq_of_isCoupledDelaySol heq ht₀ hinit hf hq
      (isCoupledDelaySol_coupledSol heq ht₀ hinit hf)
    exact Prod.ext heq_xu.1 heq_xu.2⟩

end Existence

/-! ### 4. Source Discrepancy Counterexamples (`main.tex:195` and `main.tex:183`) -/

section ErrataCounterexamples

/-- Every admissible coupled delay system fails the literal strict-inequality stability
predicate `IsUniformlyExpStableStrictLt` (`\sup_{t < t_0}`, `main.tex:195`) at `t₀ = 0, t = 0`
for `φ₁ = 1_{{0}}`, `φ₂ = 0`, `ψ = 0`. -/
theorem not_isUniformlyExpStableStrictLt_of_isAdmissible {eq : CoupledDelayEq}
    (heq : eq.IsAdmissible) : ¬ IsUniformlyExpStableStrictLt eq := by
  intro hstab; obtain ⟨M, hM, μ, hμ, hbound⟩ := (isUniformlyExpStableStrictLt_iff eq).mp hstab
  let φ₁ : ℝ → ℝ := ({(0 : ℝ)} : Set ℝ).indicator (fun _ ↦ (1 : ℝ))
  have hinit : IsAdmissibleInitial 0 eq.maxDelay φ₁ 0 0 :=
    (isAdmissibleInitial_iff 0 eq.maxDelay φ₁ 0 0).mpr
      ⟨(measurable_const.indicator (measurableSet_singleton 0)).comp measurable_subtype_coe,
        measurable_const, measurable_const,
        ⟨1, fun t _ ↦ by by_cases ht : t = 0 <;> simp [φ₁, ht]⟩,
        ⟨0, fun _ _ ↦ by simp⟩, ⟨0, fun _ _ ↦ by simp⟩⟩
  obtain ⟨x, u, hsol⟩ := exists_isCoupledDelaySol heq le_rfl hinit (isAdmissibleForcing_zero 0)
  have hle := hbound 0 le_rfl φ₁ 0 0 hinit x u hsol 0 le_rfl
  have hsup0 : initSupNormStrictLt 0 eq.maxDelay φ₁ 0 0 = 0 := by
    refine le_antisymm ?_ (initSupNormStrictLt_nonneg 0 eq.maxDelay φ₁ 0 0)
    rw [initSupNormStrictLt_def]
    exact Real.sSup_le (by rintro _ ⟨t, ht, rfl⟩; simp [φ₁, ht.2.ne]) le_rfl
  have hx0 : x 0 = 1 := by rw [hsol.x_eq_initial le_rfl]; simp [φ₁]
  rw [hsup0, mul_zero] at hle
  linarith [le_max_left |x 0| |u 0|, show (1 : ℝ) ≤ |x 0| by rw [hx0, abs_one]]

/-- Concrete constant-coefficient admissible coupled delay system satisfying `Theorem31Bounds`
and `Matrix.perronRoot (stabilityMatrix 0 eq) < 1` (with `a₃, b₂ ≠ 0` and positive delays)
that fails the literal `IsUniformlyExpStableStrictLt` definition (`main.tex:195`). -/
theorem not_isUniformlyExpStableStrictLt_of_constant_stable_eq :
    ∃ (eq : CoupledDelayEq) (α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ),
      eq.IsAdmissible ∧ Theorem31Bounds eq 0 α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ ∧
      Matrix.perronRoot (stabilityMatrix 0 eq) < 1 ∧ 0 < eq.τ₁ ∧ 0 < eq.τ₂ ∧ 0 < eq.σ₁ ∧
      (∀ t : ℝ, eq.a₃ t ≠ 0) ∧ (∀ t : ℝ, eq.b₂ t ≠ 0) ∧ ¬ IsUniformlyExpStableStrictLt eq := by
  obtain ⟨eq, α₁, A₁, α₂, A₂, A₃, β₁, B₁, B₂, heq, hb, hroot, hτ₁, hτ₂, hσ₁, ha₃, hb₂⟩ :=
    exists_admissible_theorem31Bounds_perronRoot_lt_one
  exact ⟨eq, α₁, A₁, α₂, A₂, A₃, β₁, B₁, B₂, heq, hb, hroot, hτ₁, hτ₂, hσ₁, ha₃, hb₂,
    not_isUniformlyExpStableStrictLt_of_isAdmissible heq⟩

/-- Case-1 counterexample for `main.tex:183`: for an admissible system with `L^∞` forcing
`f₂ = 1_{[1, ∞)}`, the unique Carathéodory solution `(0, max 0 (t - 1))` exists, whereas no
function `u` has locally absolutely continuous `deriv u` on `[0, ∞)` and `HasDerivAt u (f₂ t) t`
a.e. on `(0, ∞)`. -/
theorem exists_admissibleForcing_no_locallyAC_deriv_u :
    ∃ (eq : CoupledDelayEq) (f₁ f₂ : ℝ → ℝ),
      eq.IsAdmissible ∧ IsAdmissibleForcing 0 f₁ f₂ ∧
      (∃ x u : ℝ → ℝ, IsCoupledDelaySol eq 0 0 0 0 f₁ f₂ x u) ∧
      (¬ ∃ u : ℝ → ℝ, ODE.IsLocallyACOnIci (deriv u) 0 ∧
        ∀ᵐ t ∂volume.restrict (Ioi 0), HasDerivAt u (f₂ t) t) ∧
      (¬ ∃ x u : ℝ → ℝ, IsCoupledDelaySol eq 0 0 0 0 f₁ f₂ x u ∧
        ODE.IsLocallyACOnIci (deriv u) 0) := by
  let eq : CoupledDelayEq :=
    { a₁ := 0, a₂ := 0, a₃ := 0, b₁ := 0, b₂ := 0
      h₁ := id, h₂ := id, h₃ := id, g₁ := id, g₂ := id
      τ₁ := 0, τ₂ := 0, τ₃ := 0, σ₁ := 0, σ₂ := 0 }
  let f₂ : ℝ → ℝ := (Ici (1 : ℝ)).indicator (fun _ ↦ (1 : ℝ))
  have heq : eq.IsAdmissible := by
    have hm : AEMeasurable (id : ℝ → ℝ) (volume.restrict (Ici 0)) := measurable_id.aemeasurable
    have hb : ∀ t ≥ (0 : ℝ), 0 ≤ t - id t ∧ t - id t ≤ 0 := fun t _ ↦ by simp
    exact (eq.isAdmissible_iff).mpr ⟨MemLp.zero, MemLp.zero, MemLp.zero, MemLp.zero, MemLp.zero,
      hm, hm, hm, hm, hm, hb, hb, hb, hb, hb⟩
  have hf₂_meas : Measurable f₂ := measurable_const.indicator measurableSet_Ici
  have hf : IsAdmissibleForcing 0 0 f₂ := (isAdmissibleForcing_iff 0 0 f₂).mpr ⟨MemLp.zero,
    MemLp.mono (memLp_top_const (1 : ℝ)) hf₂_meas.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by by_cases ht : (1 : ℝ) ≤ t <;> simp [f₂, ht])⟩
  let u₀ : ℝ → ℝ := fun t ↦ max 0 (t - 1)
  have hu₀_deriv_off : ∀ t ∈ Ioi (0 : ℝ) \ {(1 : ℝ)}, HasDerivAt u₀ (f₂ t) t := fun t ⟨_, ht1⟩ ↦ by
    rcases lt_or_gt_of_ne (by simpa using ht1 : t ≠ 1) with hlt | hgt
    · dsimp [f₂]; rw [Set.indicator_of_notMem (not_le.mpr hlt)]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        exact max_eq_left (sub_nonpos.mpr (mem_Iio.mp hs).le))
    · dsimp [f₂]; rw [Set.indicator_of_mem hgt.le]
      exact ((hasDerivAt_id t).sub_const (1 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        exact max_eq_right (sub_nonneg.mpr (mem_Ioi.mp hs).le))
  have hu₀_loc_int : LocallyIntegrableOn f₂ (Ici 0) volume := fun t _ ↦
    ⟨Icc (t - 1) (t + 1), mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (sub_one_lt t) (lt_add_one t)),
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
        hf₂_meas.aestronglyMeasurable (Eventually.of_forall fun s ↦ by
          by_cases hs : (1 : ℝ) ≤ s <;> simp [f₂, hs])⟩
  have hno_u : ¬ ∃ u : ℝ → ℝ, ODE.IsLocallyACOnIci (deriv u) 0 ∧
      ∀ᵐ t ∂volume.restrict (Ioi 0), HasDerivAt u (f₂ t) t := by
    rintro ⟨u, hu_ac, hu_ae⟩
    have hlim : ∀ {c : ℝ},
        (∀ δ > 0, ∃ p q : ℝ, 0 < p ∧ p < q ∧ ∀ t ∈ Ioo p q, |t - 1| < δ ∧ f₂ t = c) →
        deriv u 1 = c := fun {c} hwin ↦ eq_of_forall_dist_le fun ε hε ↦ by
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.tendsto_nhdsWithin_nhds.mp (hu_ac.continuousOn 1 (by norm_num)) ε hε
      obtain ⟨p, q, hp0, hpq, hpq_prop⟩ := hwin δ hδ_pos
      have _ : (ae (volume.restrict (Ioo p q))).NeBot := ae_neBot.mpr (by simp [hpq])
      have hsub : Ioo p q ⊆ Ioi 0 := fun s hs ↦ hp0.trans hs.1
      obtain ⟨t, ht_deriv, ht_mem⟩ :=
        ((hu_ae.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))).and
          ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun _ h ↦ h))).exists
      obtain ⟨ht_dist, hft⟩ := hpq_prop t ht_mem
      have hdt := hδ (hsub ht_mem).le (by simpa only [Real.dist_eq] using ht_dist)
      rw [ht_deriv.deriv, hft, Real.dist_eq, abs_sub_comm] at hdt; exact hdt.le
    have h0_eq : deriv u 1 = 0 := hlim fun δ hδ ↦
      ⟨max (1 / 2) (1 - δ / 2), 1, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
        max_lt (by norm_num) (by linarith), fun t ht ↦
          ⟨by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr ht.2)]
              linarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2), ht.1],
           Set.indicator_of_notMem (not_le.mpr ht.2) _⟩⟩
    have h1_eq : deriv u 1 = 1 := hlim fun δ hδ ↦
      ⟨1, 1 + δ / 2, zero_lt_one, by linarith, fun t ht ↦
        ⟨by rw [abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2],
         Set.indicator_of_mem ht.1.le _⟩⟩
    linarith
  refine ⟨eq, 0, f₂, heq, hf, ⟨0, u₀, ?_⟩, hno_u, fun ⟨_, u, hsol, hu_ac⟩ ↦ hno_u ⟨u, hu_ac, ?_⟩⟩
  · have hu₀_ac := ODE.isLocallyACOnIci_of_hasDerivAt_off_countable
      (continuous_const.max (continuous_id.sub continuous_const)).continuousOn
      (Set.countable_singleton 1) hu₀_deriv_off hu₀_loc_int
    refine (isCoupledDelaySol_iff eq 0 0 0 0 0 f₂ 0 u₀).mpr
      ⟨fun _ _ ↦ rfl, fun t ht ↦ by simp [u₀, max_eq_left (by linarith : t - 1 ≤ 0)],
       ODE.isLocallyACOnIci_zero 0, ?_, hu₀_ac, ?_, ?_, ?_⟩
    · rw [vel_zero]; exact ODE.isLocallyACOnIci_zero 0
    · intro t _; rw [vel_zero]; exact hasDerivWithinAt_const t (Ici 0) (0 : ℝ)
    · rw [vel_zero]
      exact Eventually.of_forall fun t ↦ (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp [eq])
    · have hne1 : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), t ≠ 1 := by
        rw [ae_iff]; simp [measure_singleton]
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hne1] with t ht0 ht1
      simpa [eq] using hu₀_deriv_off t ⟨ht0, ht1⟩
  · filter_upwards [hsol.ae_hasDerivAt_u] with t ht; simpa [eq] using ht

end ErrataCounterexamples

end Papers.arxiv_2206_05792
