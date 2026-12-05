module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Ernö Csetnek, Mikhail A.
   Karapetyants, "A fast continuous time approach for non-smooth convex optimization with time
   scaling and Tikhonov regularization", arXiv:2207.12023, https://arxiv.org/abs/2207.12023.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12023.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2207_12023.MoreauTikhonov
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Section 3 Lyapunov Energy Calculus and Shared Solution Regularity for `arxiv-2207.12023`

Local absolute continuity, almost-everywhere derivative bounds, lower bounds, and
integrability lemmas for the Section 3 Lyapunov functional `energyQ` along strong global solutions
of `\eqref{Syst}` in Csetnek–Karapetyants (`arXiv:2207.12023`). Also collects shared Hilbert-space
regularity, interval-restricting, and `L¹` integrability lemmas reused across Sections 3–4.

## Main declarations

* `Papers.arxiv_2207_12023.isStrongGlobalSolution_derivWithin`: canonical velocity
  representation `dx = derivWithin x (Ici t₀)` for any strong global solution.
* `Papers.arxiv_2207_12023.isStrongGlobalSolution_mono_start`: tail restriction of a strong
  global solution from `[t₀, ∞)` to `[T, ∞)` (`t₀ ≤ T`).
* `Papers.arxiv_2207_12023.energyQ_ac_and_ae_deriv_le`: local absolute continuity and pre- and
  post-gradient-inequality a.e. derivative bounds for `energyQ`.
* `Papers.arxiv_2207_12023.energyQ_coeff_nonneg_of_condTbt`,
  `Papers.arxiv_2207_12023.energyQ_bddBelow_on`: positivity and lower bounds for `energyQ`.
* `Papers.arxiv_2207_12023.condA6_imp_condA6_0`: implication from `condA6` to `condA6_0`.

## Source correspondence

* `arXiv:2207.12023`, Section 3 (`\eqref{Energy_0}`,
  `\eqref{Energy_Pre}`, lines 300–406): `energyQ_ac_and_ae_deriv_le`, `energyQ_bddBelow_on`,
  `energyQ_coeff_nonneg_of_condTbt`, `condA6_imp_condA6_0`.

## Formalization Notes

* Section 1 states `α, β, t₀ > 0`, whereas all Section 3 estimates hold for `0 ≤ β` (including the
  first-order case `β = 0`).
* In the proof of `\eqref{Energy_Pre}` (line 372), condition `\eqref{tbt}` (`b(t₀) ≥ β / t₀`)
  implies `b(t) - β / t ≥ 0` on `[t₀, ∞)` rather than strict positivity at `t = t₀` when
  `b(t₀) = β / t₀`; the convex gradient inequality holds for all `b(t) - β / t ≥ 0`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2207_12023

section StrongSolutionRegularity

variable {H : Type*} [NormedAddCommGroup H]

/-- Almost every point of `Ici t₀` (with respect to Lebesgue measure) lies strictly above `t₀`. -/
theorem ae_Ici_gt (t₀ : ℝ) : ∀ᵐ t ∂volume.restrict (Ici t₀), t₀ < t := by
  have hne : ∀ᵐ t : ℝ, t ≠ t₀ := by simp [ae_iff, measure_singleton]
  rw [ae_restrict_iff' measurableSet_Ici]
  filter_upwards [hne] with t htne ht
  exact lt_of_le_of_ne ht (Ne.symm htne)

omit [NormedAddCommGroup H] in
/-- Any function `dx` satisfying `HasDerivWithinAt x (dx t) (Ici t₀) t` on `[t₀, ∞)` agrees on
`[t₀, ∞)` with `derivWithin x (Ici t₀)`. -/
theorem eqOn_derivWithin_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t₀ : ℝ} {x dx : ℝ → E} (hderiv : ∀ t ≥ t₀, HasDerivWithinAt x (dx t) (Ici t₀) t) :
    EqOn dx (derivWithin x (Ici t₀)) (Ici t₀) :=
  fun t ht ↦ ((hderiv t ht).derivWithin (uniqueDiffOn_Ici t₀ t ht)).symm

omit [NormedAddCommGroup H] in
/-- Restriction invariance of `derivWithin` on `[T, ∞) ⊆ [t₀, ∞)` for curves differentiable within
`Ici t₀` at all points of `[t₀, ∞)`. -/
theorem derivWithin_Ici_eq_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {t₀ T t : ℝ} (hT : t₀ ≤ T) (ht : T ≤ t)
    (hdiff : ∀ s ≥ t₀, DifferentiableWithinAt ℝ f (Ici t₀) s) :
    derivWithin f (Ici T) t = derivWithin f (Ici t₀) t := by
  rcases eq_or_lt_of_le hT with rfl | hT_gt
  · rfl
  · have ht_gt : t₀ < t := hT_gt.trans_le ht
    have hd : HasDerivAt f (derivWithin f (Ici t₀) t) t :=
      (hdiff t ht_gt.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds ht_gt)
    exact (hd.hasDerivWithinAt (s := Ici T)).derivWithin (uniqueDiffOn_Ici T t ht)

/-- Squared norm of a locally absolutely continuous curve in a normed group is absolutely
continuous on `[c, d]`. -/
theorem ac_norm_sq {f : ℝ → H} {c d : ℝ} (hf : AbsolutelyContinuousOnInterval f c d) :
    AbsolutelyContinuousOnInterval (fun t ↦ ‖f t‖ ^ 2) c d := by
  obtain ⟨R, hR⟩ := hf.exists_bound
  set R' : ℝ := max R 0
  have hR'_nn : 0 ≤ R' := le_max_right R 0
  have hlip : LipschitzOnWith ⟨2 * R', by positivity⟩ (fun u : H ↦ ‖u‖ ^ 2)
      {u : H | ‖u‖ ≤ R'} := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
    change dist (‖u‖ ^ 2) (‖v‖ ^ 2) ≤ (2 * R') * dist u v
    rw [Real.dist_eq, show ‖u‖ ^ 2 - ‖v‖ ^ 2 = (‖u‖ - ‖v‖) * (‖u‖ + ‖v‖) by ring,
      abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg v)), dist_eq_norm]
    have h1 := abs_norm_sub_norm_le u v
    have h2 : ‖u‖ + ‖v‖ ≤ 2 * R' := by linarith [mem_ofPred_eq.mp hu, mem_ofPred_eq.mp hv]
    nlinarith [norm_nonneg (u - v), add_nonneg (norm_nonneg u) (norm_nonneg v)]
  exact hlip.comp_absolutelyContinuousOnInterval (fun t ht ↦ (hR t ht).trans (le_max_left R 0)) hf

section InnerSpace

variable [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For any strong global solution `x` on `[t₀, ∞)`, the canonical within-domain derivative
`dx := derivWithin x (Ici t₀)` satisfies the initial velocity condition, continuity, local
absolute continuity, and the second-order dynamical system almost everywhere on `[t₀, ∞)`. -/
theorem isStrongGlobalSolution_derivWithin {Φ : H → EReal} {t₀ α β : ℝ} {lam b eps : ℝ → ℝ}
    {x₀ dx₀ : H} {x : ℝ → H} (hsol : IsStrongGlobalSolution Φ t₀ α β lam b eps x₀ dx₀ x) :
    let dx := derivWithin x (Ici t₀)
    x t₀ = x₀ ∧ dx t₀ = dx₀ ∧ ContinuousOn dx (Ici t₀) ∧
      (∀ t ≥ t₀, HasDerivWithinAt x (dx t) (Ici t₀) t) ∧
      (∀ c d, t₀ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval dx c d) ∧
      (∀ c d, t₀ ≤ c → c ≤ d →
        AbsolutelyContinuousOnInterval (fun t ↦ moreauGrad Φ (lam t) (x t)) c d) ∧
      ∃ ddx dg : ℝ → H,
        LocallyIntegrableOn ddx (Ici t₀) ∧
        LocallyIntegrableOn dg (Ici t₀) ∧
        (∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt dx (ddx t) t) ∧
        (∀ᵐ t ∂volume.restrict (Ici t₀),
          HasDerivAt (fun s ↦ moreauGrad Φ (lam s) (x s)) (dg t) t) ∧
        (∀ᵐ t ∂volume.restrict (Ici t₀),
          ddx t + (α / t) • dx t + β • dg t +
            b t • moreauGrad Φ (lam t) (x t) + eps t • x t = 0) := by
  intro dx
  rw [isStrongGlobalSolution_iff] at hsol
  obtain ⟨hx₀, dx_w, hdx₀, hdx_cont, hderiv, hdx_ac, hg_ac, ddx, dg,
    hddx_loc, hdg_loc, hddx, hdg, hode⟩ := hsol
  have heq : EqOn dx_w dx (Ici t₀) := eqOn_derivWithin_Ici hderiv
  refine ⟨hx₀, (heq le_rfl).symm.trans hdx₀, hdx_cont.congr heq.symm,
    fun t ht ↦ heq ht ▸ hderiv t ht,
    fun c d hc hcd ↦ (hdx_ac c d hc hcd).congr
      (heq.mono (uIcc_of_le hcd ▸ fun _ hs ↦ hc.trans hs.1)),
    hg_ac, ddx, dg, hddx_loc, hdg_loc, ?_, hdg, ?_⟩
  · filter_upwards [hddx, ae_Ici_gt t₀] with t hd ht
    exact hd.congr_of_eventuallyEq
      (Eventually.mono (Ici_mem_nhds ht) fun s hs ↦ (heq hs).symm)
  · filter_upwards [hode, ae_restrict_mem measurableSet_Ici] with t h ht
    rwa [← heq ht]

/-- Restriction of a strong global solution from `[t₀, ∞)` to any tail `[T, ∞)` (`t₀ ≤ T`). -/
theorem isStrongGlobalSolution_mono_start {Φ : H → EReal} {t₀ T α β : ℝ} {lam b eps : ℝ → ℝ}
    {x₀ dx₀ : H} {x : ℝ → H} (hT : t₀ ≤ T)
    (hsol : IsStrongGlobalSolution Φ t₀ α β lam b eps x₀ dx₀ x) :
    IsStrongGlobalSolution Φ T α β lam b eps (x T) (derivWithin x (Ici t₀) T) x := by
  obtain ⟨_, _, hdx_cont, hderiv_x, hdx_ac, hg_ac, ddx, dg,
    hddx_loc, hdg_loc, hddx, hdg, hode⟩ := isStrongGlobalSolution_derivWithin hsol
  have hsub : Ici T ⊆ Ici t₀ := Ici_subset_Ici.mpr hT
  refine ⟨rfl, derivWithin x (Ici t₀), rfl, hdx_cont.mono hsub,
    fun t ht ↦ (hderiv_x t (hT.trans ht)).mono hsub,
    fun c d hc hcd ↦ hdx_ac c d (hT.trans hc) hcd,
    fun c d hc hcd ↦ hg_ac c d (hT.trans hc) hcd,
    ddx, dg, hddx_loc.mono_set hsub, hdg_loc.mono_set hsub,
    ae_restrict_of_ae_restrict_of_subset hsub hddx,
    ae_restrict_of_ae_restrict_of_subset hsub hdg,
    ae_restrict_of_ae_restrict_of_subset hsub hode⟩

omit [CompleteSpace H] in
/-- A curve on `[t₀, ∞)` with continuous within-interval derivative is locally absolutely
continuous on every compact subinterval `[c, d] ⊆ [t₀, ∞)`. -/
theorem ac_solution_of_hasDerivWithinAt {t₀ : ℝ} {x dx : ℝ → H}
    (hdx_cont : ContinuousOn dx (Ici t₀))
    (hderiv : ∀ t ≥ t₀, HasDerivWithinAt x (dx t) (Ici t₀) t)
    {c d : ℝ} (hc : t₀ ≤ c) (hcd : c ≤ d) :
    AbsolutelyContinuousOnInterval x c d := by
  have hsub : uIcc c d ⊆ Ici t₀ := uIcc_of_le hcd ▸ fun _ hs ↦ hc.trans hs.1
  have hx_cont : ContinuousOn x (uIcc c d) := fun t ht ↦
    (hderiv t (hc.trans (uIcc_of_le hcd ▸ ht).1)).continuousWithinAt.mono
      (fun _ hs ↦ hc.trans (uIcc_of_le hcd ▸ hs).1)
  have hd : ∀ t ∈ Ioo (min c d) (max c d) \ (∅ : Set ℝ), HasDerivAt x (dx t) t := fun t ht ↦ by
    rw [min_eq_left hcd, max_eq_right hcd, sdiff_empty] at ht
    exact (hderiv t (hc.trans ht.1.le)).hasDerivAt (Ici_mem_nhds (hc.trans_lt ht.1))
  exact ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    hx_cont countable_empty hd (hdx_cont.mono hsub).intervalIntegrable

end InnerSpace

end StrongSolutionRegularity

section SharedHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Assembles `IntegrableOn f (Ici t₀)` from `IntervalIntegrable f volume t₀ T` and
`IntegrableOn f (Ici T)` when `t₀ ≤ T`. -/
theorem integrableOn_Ici_of_Icc_and_Ici {f : ℝ → ℝ} {t₀ T : ℝ} (hT : t₀ ≤ T)
    (hIcc : IntervalIntegrable f volume t₀ T) (hIci : IntegrableOn f (Ici T)) :
    IntegrableOn f (Ici t₀) := by
  have hIoi : IntegrableOn f (Ioi t₀) :=
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hIcc).union hIci).mono_set
      fun _ hx ↦ Ioi_subset_Ioc_union_Ici hx
  rwa [IntegrableOn, restrict_Ioi_eq_restrict_Ici] at hIoi

/-- Strong measurability of a locally interval-integrable function on `Ici T` (`t₀ ≤ T`). -/
theorem aestronglyMeasurable_of_intervalIntegrable_Ici {f : ℝ → ℝ} {t₀ T : ℝ} (hT : t₀ ≤ T)
    (hf_loc : ∀ c d, t₀ ≤ c → c ≤ d → IntervalIntegrable f volume c d) :
    AEStronglyMeasurable f (volume.restrict (Ici T)) := by
  have hfun : ∀ k : ℕ, IntegrableOn f (Ioc T (T + (k + 1 : ℕ))) := fun k ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
      (hf_loc T (T + (k + 1 : ℕ)) hT (by linarith))
  have hIoi : Ioi T = ⋃ k : ℕ, Ioc T (T + (k + 1 : ℕ)) := by
    ext x; simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    refine ⟨fun hx ↦ ?_, fun ⟨_, hk⟩ ↦ hk.1⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (x - T)
    exact ⟨k, hx, by linarith [show (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by push_cast; linarith]⟩
  have hm_oi : AEStronglyMeasurable f (volume.restrict (Ioi T)) := by
    rw [hIoi, aestronglyMeasurable_iUnion_iff]; exact fun k ↦ (hfun k).aestronglyMeasurable
  rwa [← restrict_Ioi_eq_restrict_Ici (μ := volume)]

/-- Tail comparison for `IntegrableOn f (Ici t₀)` from local interval integrability and a.e.
domination `0 ≤ f ≤ g` on `Ici T` (`t₀ ≤ T`). -/
theorem integrableOn_Ici_of_tail_le {f g : ℝ → ℝ} {t₀ T : ℝ} (hT : t₀ ≤ T)
    (hf_loc : ∀ c d, t₀ ≤ c → c ≤ d → IntervalIntegrable f volume c d)
    (hf_ae : ∀ᵐ t ∂volume.restrict (Ici T), 0 ≤ f t ∧ f t ≤ g t)
    (hg_int : IntegrableOn g (Ici t₀)) :
    IntegrableOn f (Ici t₀) := by
  have hf_T : IntegrableOn f (Ici T) := by
    refine (hg_int.mono_set (Ici_subset_Ici.mpr hT)).mono'
      (aestronglyMeasurable_of_intervalIntegrable_Ici hT hf_loc) ?_
    filter_upwards [hf_ae] with t ⟨h0, hle⟩
    rwa [Real.norm_of_nonneg h0]
  exact integrableOn_Ici_of_Icc_and_Ici hT (hf_loc t₀ T le_rfl hT) hf_T

/-- Interval integrability on `[c, d] ⊆ [t₀, ∞)` of a function continuous on `[t₀, ∞)`. -/
theorem intervalIntegrable_of_continuousOn {f : ℝ → ℝ} {t₀ c d : ℝ}
    (hf : ContinuousOn f (Ici t₀)) (hc : t₀ ≤ c) (hcd : c ≤ d) :
    IntervalIntegrable f volume c d :=
  (hf.mono (uIcc_of_le hcd ▸ fun _ hs ↦ hc.trans hs.1)).intervalIntegrable

/-- Interval integrability of `t ↦ g t * derivWithin f (Ici t₀) t` on `[c, d] ⊆ [t₀, ∞)` for
monotone differentiable `f` and continuous `g`. -/
theorem intervalIntegrable_mul_derivWithin {f g : ℝ → ℝ} {t₀ c d : ℝ}
    (hf_mono : MonotoneOn f (Ici t₀))
    (hf_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ f (Ici t₀) t)
    (hg : ContinuousOn g (Ici t₀)) (hc : t₀ ≤ c) (hcd : c ≤ d) :
    IntervalIntegrable (fun t ↦ g t * derivWithin f (Ici t₀) t) volume c d :=
  (monotoneOn_intervalIntegrable_derivWithin hf_mono hf_diff hc hcd).continuousOn_mul
    (hg.mono (uIcc_of_le hcd ▸ fun _ hs ↦ hc.trans hs.1))

/-- Extracts `L¹([t₀, ∞))` integrability of a nonnegative locally integrable term `g` from a
differential inequality `deriv f + g ≤ h` a.e. on `[T, ∞)` with `f` bounded below and `h ∈ L¹`. -/
theorem integrableOn_ae_bound_of_energyQ {f g h : ℝ → ℝ} {t₀ T : ℝ} (hT : t₀ ≤ T)
    (hf_ac : ∀ c d, t₀ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval f c d)
    (hf_bdd : BddBelow (f '' Ici T))
    (hg_loc : ∀ c d, t₀ ≤ c → c ≤ d → IntervalIntegrable g volume c d)
    (hg_nn : ∀ᵐ t ∂volume.restrict (Ici T), 0 ≤ g t)
    (hh_int : IntegrableOn h (Ici t₀))
    (hderiv : ∀ᵐ t ∂volume.restrict (Ici T), deriv f t + g t ≤ h t) :
    IntegrableOn g (Ici t₀) := by
  obtain ⟨m, hm⟩ := hf_bdd
  have hh_T : IntegrableOn h (Ici T) := hh_int.mono_set (Ici_subset_Ici.mpr hT)
  have hg_T : IntegrableOn g (Ici T) := by
    have hIoi_g : IntegrableOn g (Ioi T) := by
      refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (f T - m + ∫ s in Ici T, ‖h s‖) T
        (fun b ↦ ?_) tendsto_id ?_
      · by_cases hb : T ≤ b
        · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp (hg_loc T b hT hb)
        · change IntegrableOn g (Ioc T b); rw [Ioc_eq_empty (not_lt.mpr (le_of_not_ge hb))]
          exact integrableOn_empty
      · filter_upwards [eventually_ge_atTop T] with b hb
        have hfac := hf_ac T b hT hb; have hgi := hg_loc T b hT hb
        have hhi : IntegrableOn h (Ioc T b) := hh_T.mono_set (fun _ hs ↦ hs.1.le)
        have hint_le : ∫ s in T..b, (deriv f s + g s) ≤ ∫ s in T..b, h s :=
          intervalIntegral.integral_mono_ae_restrict hb (hfac.intervalIntegrable_deriv.add hgi)
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr hhi)
            (ae_restrict_of_ae_restrict_of_subset (fun _ hs ↦ hs.1) hderiv)
        rw [intervalIntegral.integral_add hfac.intervalIntegrable_deriv hgi,
          hfac.integral_deriv_eq_sub] at hint_le
        have hm_b : m ≤ f b := hm ⟨b, hb, rfl⟩
        have hnorm_g : (∫ s in T..b, ‖g s‖) = ∫ s in T..b, g s := by
          refine intervalIntegral.integral_congr_ae ?_
          have hnn_b : ∀ᵐ s ∂volume.restrict (Ioc T b), 0 ≤ g s :=
            ae_restrict_of_ae_restrict_of_subset (fun _ hs ↦ hs.1.le) hg_nn
          rw [ae_restrict_iff' measurableSet_Ioc] at hnn_b
          filter_upwards [hnn_b] with s hs hsmem
          exact Real.norm_of_nonneg (hs (uIoc_of_le hb ▸ hsmem))
        have hh_le_int : ∫ s in T..b, h s ≤ ∫ s in Ici T, ‖h s‖ := by
          rw [intervalIntegral.integral_of_le hb]
          exact (integral_mono hhi hhi.norm fun s ↦ by
            simpa only [Real.norm_eq_abs] using le_abs_self (h s)).trans
            (setIntegral_mono_set hh_T.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (Eventually.of_forall fun _ hs ↦ hs.1.le))
        change ∫ s in T..b, ‖g s‖ ≤ _
        rw [hnorm_g]; linarith
    rwa [IntegrableOn, restrict_Ioi_eq_restrict_Ici] at hIoi_g
  exact integrableOn_Ici_of_Icc_and_Ici hT (hg_loc t₀ T le_rfl hT) hg_T

/-- Continuity of `t ↦ Φ_{λ(t)}(x(t)) - phiStar` on `[t₀, ∞)`. -/
theorem continuousOn_moreauEnvelope_sub {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {t₀ phiStar : ℝ} {lam : ℝ → ℝ} {x dx : ℝ → H}
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (hlam_mono : MonotoneOn lam (Ici t₀))
    (hlam_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ lam (Ici t₀) t)
    (hdx_cont : ContinuousOn dx (Ici t₀))
    (hderiv_x : ∀ t ≥ t₀, HasDerivWithinAt x (dx t) (Ici t₀) t) :
    ContinuousOn (fun t ↦ TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - phiStar) (Ici t₀) := by
  intro t ht
  have hle : t₀ ≤ t + 1 := by linarith [show t₀ ≤ t from ht]
  have hcont_env : ContinuousOn (fun s ↦ TauCeti.moreauEnvelope Φ (lam s).toNNReal (x s))
      (uIcc t₀ (t + 1)) :=
    (absolutelyContinuousOnInterval_moreauEnvelope_comp hΦ hconv hlsc (hlam_pos t₀ le_rfl)
      (fun s hs ↦ hlam_mono le_rfl (uIcc_of_le hle ▸ hs).1 (uIcc_of_le hle ▸ hs).1)
      (monotoneOn_absolutelyContinuousOnInterval hlam_mono hlam_diff le_rfl hle)
      (ac_solution_of_hasDerivWithinAt hdx_cont hderiv_x le_rfl hle)).continuousOn
  have hcont : ContinuousOn (fun s ↦ TauCeti.moreauEnvelope Φ (lam s).toNNReal (x s) - phiStar)
      (Icc t₀ (t + 1)) := by
    rw [← uIcc_of_le hle]; exact hcont_env.sub continuousOn_const
  refine (hcont.continuousWithinAt ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin ?_
  rw [mem_nhdsWithin]
  exact ⟨Iio (t + 1), isOpen_Iio, by change t < t + 1; linarith, fun _ hs ↦ ⟨hs.2, hs.1.le⟩⟩

/-- Continuity of `t ↦ ∇ Φ_{λ(t)}(x(t))` on `[t₀, ∞)`. -/
theorem continuousOn_moreauGrad_comp {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {t₀ : ℝ} {lam : ℝ → ℝ} {x : ℝ → H} (hlam_pos : ∀ t ≥ t₀, 0 < lam t)
    (hlam_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ lam (Ici t₀) t)
    (hx_cont : ContinuousOn x (Ici t₀)) :
    ContinuousOn (fun t ↦ moreauGrad Φ (lam t) (x t)) (Ici t₀) :=
  (continuousOn_moreauGrad_uncurry hΦ hconv hlsc).comp
    ((monotoneOn_continuousOn_of_differentiableWithinAt hlam_diff).prodMk hx_cont)
    fun t ht ↦ ⟨hlam_pos t ht, mem_univ _⟩

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Condition `\eqref{tbt}` and monotonicity of `b` imply `β ≤ t * b t` for all `t ≥ t₀`. -/
theorem mul_b_ge_beta {t₀ β a : ℝ} {b : ℝ → ℝ} (ht₀ : 0 < t₀) (hβ : 0 ≤ β)
    (hb_mono : MonotoneOn b (Ici t₀)) (hTbt : condTbt t₀ β a b) {t : ℝ} (ht : t₀ ≤ t) :
    β ≤ t * b t := by
  have ht_pos : 0 < t := ht₀.trans_le ht
  calc β = t₀ * (β / t₀) := by field_simp
    _ ≤ t * (β / t₀) := mul_le_mul_of_nonneg_right ht (div_nonneg hβ ht₀.le)
    _ ≤ t * b t₀ := mul_le_mul_of_nonneg_left hTbt.1 ht_pos.le
    _ ≤ t * b t := mul_le_mul_of_nonneg_left (hb_mono le_rfl ht ht) ht_pos.le

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Nonpositivity of the quadratic `‖x(t)‖^2` coefficient under `\eqref{A_9}` for `2 ≤ q`. -/
theorem eps_deriv_coeff_nonpos {t₀ β a q : ℝ} {eps : ℝ → ℝ}
    (hA9 : condA9 t₀ β a eps) (heps_nonneg : ∀ t ≥ t₀, 0 ≤ eps t) (hq2 : 2 ≤ q)
    {t : ℝ} (ht_pos : 0 < t) (ht_ge : t₀ ≤ t) :
    (2 * (2 - q) * t * eps t + 2 * t ^ 2 * derivWithin eps (Ici t₀) t +
      a * β * t ^ 2 * eps t ^ 2) / 4 ≤ 0 := by
  have h1 : 2 * (2 - q) * t * eps t ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht_pos.le)
      (heps_nonneg t ht_ge)
  have h2 : t ^ 2 * (2 * derivWithin eps (Ici t₀) t + a * β * eps t ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (by linarith [hA9 t ht_ge])
  linarith

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- A locally absolutely continuous function `f : [t₀, ∞) → ℝ` converging to a finite limit `L`
is bounded above on `[t₀, ∞)` by a nonnegative constant `M`. -/
theorem bddAbove_on_Ici_of_ac_tendsto {f : ℝ → ℝ} {t₀ L : ℝ}
    (hac : ∀ c d, t₀ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval f c d)
    (hL : Tendsto f atTop (𝓝 L)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ t₀, f t ≤ M := by
  obtain ⟨T, hT_tail⟩ := Metric.tendsto_atTop.mp hL 1 zero_lt_one
  set T' : ℝ := max t₀ T
  have hT'_ge : t₀ ≤ T' := le_max_left _ _
  obtain ⟨m, _, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT'_ge)
    ((hac t₀ T' le_rfl hT'_ge).continuousOn.mono (uIcc_of_le hT'_ge ▸ Subset.rfl))
  refine ⟨max (max (f m) (L + 1)) 0, le_max_right _ _, fun t ht ↦ ?_⟩
  by_cases hle : t ≤ T'
  · exact (hm ⟨ht, hle⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  · have hd : dist (f t) L < 1 := hT_tail t ((le_max_right t₀ T).trans (le_of_not_ge hle))
    rw [Real.dist_eq] at hd
    exact (by linarith [(abs_lt.mp hd).2] : f t ≤ L + 1).trans
      ((le_max_right _ _).trans (le_max_left _ _))

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Condition `\eqref{A_6}` implies condition `\eqref{A_6_0}` when `0 < t₀` and `b` is
nonnegative on `[t₀, ∞)`. -/
theorem condA6_imp_condA6_0 {t₀ α β : ℝ} {b : ℝ → ℝ} (ht₀ : 0 < t₀)
    (hb_nonneg : ∀ t ≥ t₀, 0 ≤ b t) (hA6 : condA6 t₀ α β b) :
    condA6_0 t₀ α β b := by
  rw [condA6_iff] at hA6; rw [condA6_0_iff]
  obtain ⟨δ, hδ, hle⟩ := hA6
  exact fun t ht ↦ (mul_nonneg (mul_nonneg hδ.1.le (ht₀.trans_le ht).le) (hb_nonneg t ht)).trans
    (hle t ht)

omit [CompleteSpace H] in
/-- Young's inequality estimate used to decouple `-(β t^2 ε(t) ⟪x, g⟫)` in Lyapunov energy
derivatives (parameterized by `a ≥ 1`). -/
theorem young_moreauGrad_norm_sq {β a t epsVal : ℝ} (hβ : 0 ≤ β) (ha : 1 ≤ a) (x g : H) :
    -(β * t ^ 2 * epsVal * ⟪x, g⟫) ≤
      (β * t ^ 2 / a) * ‖g‖ ^ 2 + (a * β * t ^ 2 * epsVal ^ 2 / 4) * ‖x‖ ^ 2 := by
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  have hsq : 0 ≤ (β * t ^ 2 / a) * ‖g + ((a * epsVal) / 2) • x‖ ^ 2 := by positivity
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, real_inner_comm x g] at hsq
  have hmul : (β * t ^ 2 / a) * (‖g‖ ^ 2 + 2 * (a * epsVal / 2 * ⟪x, g⟫) +
      (a * epsVal / 2) ^ 2 * ‖x‖ ^ 2) = (β * t ^ 2 / a) * ‖g‖ ^ 2 + β * t ^ 2 * epsVal *
        ⟪x, g⟫ + (a * β * t ^ 2 * epsVal ^ 2 / 4) * ‖x‖ ^ 2 := by field_simp; ring
  rw [hmul] at hsq; linarith

end SharedHelpers

section EnergyQCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma tikhonov_grad_ineq {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {xStar : H} (hxStar : xStar ∈ argminSet Φ) {lamVal bVal epsVal β q t : ℝ}
    (hlam : 0 < lamVal) (hq : 0 ≤ q) (ht : 0 < t) (hbβ : 0 ≤ bVal - β / t) (x : H) :
    -(q * t * ⟪(bVal - β / t) • moreauGrad Φ lamVal x + epsVal • x, x - xStar⟫) ≤
      -(q * (t * bVal - β) * (TauCeti.moreauEnvelope Φ lamVal.toNNReal x - optimalValue Φ)) -
        (q * t * epsVal / 2) * ‖x‖ ^ 2 - q * t * (epsVal / 2) * ‖x - xStar‖ ^ 2 +
        q * t * (epsVal / 2) * ‖xStar‖ ^ 2 := by
  have hlam' : (0 : ℝ≥0) < lamVal.toNNReal := Real.toNNReal_pos.mpr hlam
  have hsand := (TauCeti.moreauEnvelope_sub_sandwich hΦ hconv hlsc hlam' x (xStar - x)).2.1
  rw [add_sub_cancel, moreauEnvelope_min_eq_optimalValue hΦ hconv hlsc hxStar hlam,
    Real.coe_toNNReal lamVal hlam.le, ← moreauGrad_eq_smul_sub_proximalMap hΦ hconv hlsc hlam x]
    at hsand
  have hnn : 0 ≤ ‖(x - TauCeti.proximalMap Φ lamVal.toNNReal x) -
      (xStar - TauCeti.proximalMap Φ lamVal.toNNReal xStar)‖ ^ 2 / (2 * lamVal) := by positivity
  have hconv_ineq : TauCeti.moreauEnvelope Φ lamVal.toNNReal x - optimalValue Φ ≤
      ⟪moreauGrad Φ lamVal x, x - xStar⟫ := by
    have hneg : ⟪moreauGrad Φ lamVal x, xStar - x⟫ = -⟪moreauGrad Φ lamVal x, x - xStar⟫ := by
      rw [← inner_neg_right, neg_sub]
    linarith
  have hmul1 : q * (t * bVal - β) *
      (TauCeti.moreauEnvelope Φ lamVal.toNNReal x - optimalValue Φ) ≤
      q * t * (bVal - β / t) * ⟪moreauGrad Φ lamVal x, x - xStar⟫ := by
    have ht_ne : t ≠ 0 := ht.ne'
    rw [show q * (t * bVal - β) = q * t * (bVal - β / t) by field_simp]
    exact mul_le_mul_of_nonneg_left hconv_ineq (mul_nonneg (mul_nonneg hq ht.le) hbβ)
  have hnorm_id : ‖xStar‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, x - xStar⟫ + ‖x - xStar‖ ^ 2 := by
    simpa only [sub_sub_cancel] using norm_sub_sq_real x (x - xStar)
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hmul2 : -(q * t * epsVal * ⟪x, x - xStar⟫) = -(q * t * epsVal / 2) * ‖x‖ ^ 2 -
      q * t * (epsVal / 2) * ‖x - xStar‖ ^ 2 + q * t * (epsVal / 2) * ‖xStar‖ ^ 2 := by
    rw [hnorm_id]; ring
  linarith [hmul1, hmul2]

private lemma energyQ_ac {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {t₀ α β q phiStar : ℝ} {lam b eps : ℝ → ℝ} {xStar : H} {x dx : ℝ → H}
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (hlam_mono : MonotoneOn lam (Ici t₀))
    (hlam_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ lam (Ici t₀) t)
    (hb_mono : MonotoneOn b (Ici t₀))
    (hb_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ b (Ici t₀) t)
    (heps_anti : AntitoneOn eps (Ici t₀))
    (heps_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ eps (Ici t₀) t)
    (hdx_cont : ContinuousOn dx (Ici t₀))
    (hderiv_x : ∀ t ≥ t₀, HasDerivWithinAt x (dx t) (Ici t₀) t)
    (hdx_ac : ∀ c d, t₀ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval dx c d)
    (hg_ac : ∀ c d, t₀ ≤ c → c ≤ d →
      AbsolutelyContinuousOnInterval (fun t ↦ moreauGrad Φ (lam t) (x t)) c d)
    {c d : ℝ} (hc : t₀ ≤ c) (hcd : c ≤ d) :
    AbsolutelyContinuousOnInterval (energyQ Φ α β q phiStar lam b eps xStar x dx) c d := by
  have hid : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ t) c d :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  have htsq : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ t ^ 2) c d :=
    (hid.mul hid).congr fun t _ ↦ (sq t).symm
  have hx_ac := ac_solution_of_hasDerivWithinAt hdx_cont hderiv_x hc hcd
  have henv_ac := absolutelyContinuousOnInterval_moreauEnvelope_comp hΦ hconv hlsc
    (hlam_pos t₀ le_rfl)
    (fun t ht ↦ hlam_mono le_rfl (hc.trans (uIcc_of_le hcd ▸ ht).1)
      (hc.trans (uIcc_of_le hcd ▸ ht).1))
    (monotoneOn_absolutelyContinuousOnInterval hlam_mono hlam_diff hc hcd) hx_ac
  have hc_phi : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ phiStar) c d :=
    (LipschitzWith.const phiStar).lipschitzOnWith.absolutelyContinuousOnInterval
  have hc_xs : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ xStar) c d :=
    (LipschitzWith.const xStar).lipschitzOnWith.absolutelyContinuousOnInterval
  have h1 := ((htsq.mul (monotoneOn_absolutelyContinuousOnInterval hb_mono hb_diff hc hcd)).sub
    (hid.const_mul (β * (q + 2 - α)))).mul (henv_ac.sub hc_phi)
  have h2 := ((htsq.mul
    (antitoneOn_absolutelyContinuousOnInterval heps_anti heps_diff hc hcd)).const_mul
    (2 : ℝ)⁻¹).mul (ac_norm_sq hx_ac)
  have hv_ac := ((hx_ac.sub hc_xs).const_smul q).add
      (hid.smul ((hdx_ac c d hc hcd).add ((hg_ac c d hc hcd).const_smul β)))
  have h3 := (ac_norm_sq hv_ac).const_mul (1 / 2)
  have h4 := (ac_norm_sq (hx_ac.sub hc_xs)).const_mul (q * (α - 1 - q) / 2)
  refine (((h1.add h2).add h3).add h4).congr fun t _ ↦ ?_
  rw [energyQ_apply]
  change ((t ^ 2 * b t - β * (q + 2 - α) * t) *
      (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - phiStar) +
      (2 : ℝ)⁻¹ * (t ^ 2 * eps t) * ‖x t‖ ^ 2) +
      (1 / 2) * ‖q • (x t - xStar) + t • (dx t + β • moreauGrad Φ (lam t) (x t))‖ ^ 2 +
      (q * (α - 1 - q) / 2) * ‖x t - xStar‖ ^ 2 = _
  ring

private lemma hasDerivAt_energyQ_eq {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {α β t lam' b' eps' : ℝ} (q phiStar : ℝ) {lam b eps : ℝ → ℝ} (xStar : H) {x dx : ℝ → H}
    {ddx dg : H} (ht : 0 < t) (hlam_pos : 0 < lam t)
    (hlam_d : HasDerivAt lam lam' t) (hb_d : HasDerivAt b b' t) (heps_d : HasDerivAt eps eps' t)
    (hx_d : HasDerivAt x (dx t) t) (hdx_d : HasDerivAt dx ddx t)
    (hg_d : HasDerivAt (fun s ↦ moreauGrad Φ (lam s) (x s)) dg t)
    (hode : ddx + (α / t) • dx t + β • dg + b t • moreauGrad Φ (lam t) (x t) + eps t • x t = 0) :
    HasDerivAt (energyQ Φ α β q phiStar lam b eps xStar x dx)
      ((2 * t * b t + t ^ 2 * b' - β * (q + 2 - α)) *
          (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - phiStar) +
        (q + 1 - α) * t * ‖dx t‖ ^ 2 -
        ((t ^ 2 * b t - β * (q + 2 - α) * t) * (lam' / 2) - β ^ 2 * t + β * t ^ 2 * b t) *
          ‖moreauGrad Φ (lam t) (x t)‖ ^ 2 +
        ((2 * t * eps t + t ^ 2 * eps') / 2) * ‖x t‖ ^ 2 -
        β * t ^ 2 * eps t * ⟪x t, moreauGrad Φ (lam t) (x t)⟫ -
        q * t * ⟪(b t - β / t) • moreauGrad Φ (lam t) (x t) + eps t • x t, x t - xStar⟫) t := by
  set g : ℝ → H := fun s ↦ moreauGrad Φ (lam s) (x s)
  have hid : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
  have htsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one] using hid.fun_pow 2
  have hc1 : HasDerivAt (fun s ↦ s ^ 2 * b s - β * (q + 2 - α) * s)
      (2 * t * b t + t ^ 2 * b' - β * (q + 2 - α)) t := by
    convert (htsq.fun_mul hb_d).fun_sub (hid.const_mul (β * (q + 2 - α))) using 1; ring
  have hd1 := hc1.mul
    ((hasDerivAt_moreauEnvelope_comp hΦ hconv hlsc hlam_d hlam_pos hx_d).sub_const phiStar)
  have hd2 := ((htsq.mul heps_d).div_const 2).mul hx_d.norm_sq
  have ht_ne : t ≠ 0 := ht.ne'
  have hv_d : HasDerivAt (fun s ↦ q • (x s - xStar) + s • (dx s + β • g s))
      ((q + 1 - α) • dx t + (β - t * b t) • g t - (t * eps t) • x t) t := by
    refine (((hx_d.sub_const xStar).const_smul q).add
      (hid.smul (hdx_d.add (hg_d.const_smul β)))).congr_deriv ?_
    have h0 : t • (ddx + (α / t) • dx t + β • dg + b t • g t + eps t • x t) = 0 := by
      rw [hode, smul_zero]
    have htsmul : t • (ddx + β • dg) =
        -(α • dx t + (t * b t) • g t + (t * eps t) • x t) := by
      refine eq_neg_of_add_eq_zero_left (Eq.trans ?_ h0)
      simp only [smul_add, smul_smul, mul_div_cancel₀ α ht_ne]; abel
    rw [one_smul]
    change q • dx t + (t • (ddx + β • dg) + (dx t + β • g t)) = _
    rw [htsmul]; module
  have hd3 := hv_d.norm_sq.const_mul (1 / 2 : ℝ)
  have hd4 := ((hx_d.sub_const xStar).norm_sq).const_mul (q * (α - 1 - q) / 2)
  refine ((((hd1.add hd2).add hd3).add hd4).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ (energyQ_apply ..).symm)).congr_deriv ?_
  set u := x t - xStar; set gt := g t
  have hbt : (β - t * b t) • gt - (t * eps t) • x t =
      (-t) • ((b t - β / t) • gt + eps t • x t) := by
    simp only [smul_add, smul_smul, show -t * (b t - β / t) = β - t * b t by field_simp; ring,
      show -t * eps t = -(t * eps t) by ring, neg_smul, ← sub_eq_add_neg]
  have hin_exp : ⟪q • u + t • (dx t + β • gt),
      (q + 1 - α) • dx t + (β - t * b t) • gt - (t * eps t) • x t⟫ =
      q * (q + 1 - α) * ⟪u, dx t⟫ + (q + 1 - α) * t * ‖dx t‖ ^ 2 +
        (β * (q + 2 - α) * t - t ^ 2 * b t) * ⟪gt, dx t⟫ +
        (β ^ 2 * t - β * t ^ 2 * b t) * ‖gt‖ ^ 2 -
        t ^ 2 * eps t * ⟪x t, dx t⟫ - β * t ^ 2 * eps t * ⟪x t, gt⟫ -
        q * t * ⟪(b t - β / t) • gt + eps t • x t, u⟫ := by
    rw [add_sub_assoc ((q + 1 - α) • dx t), inner_add_left, inner_add_right, inner_add_right, hbt,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm u ((b t - β / t) • gt + eps t • x t), ← hbt]
    simp only [inner_add_left, inner_add_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm (dx t) gt, real_inner_comm (dx t) (x t), real_inner_comm gt (x t)]
    ring
  dsimp only [g, gt, u] at hin_exp ⊢
  change _ + ((2 * t * eps t + t ^ 2 * eps') / 2 * ‖x t‖ ^ 2 + (t ^ 2 * eps t) / 2 *
    (2 * ⟪x t, dx t⟫)) + _ + _ = _
  rw [hin_exp]; ring

/-- Local absolute continuity and almost-everywhere time-derivative upper bounds for the Section 3
Lyapunov energy functional `energyQ` along any strong global solution `x`:
1. `energyQ` is locally absolutely continuous on `[t₀, ∞)`;
2. the pre-gradient-inequality derivative bound holds a.e. on `[t₀, ∞)` for every `q : ℝ`;
3. when `0 ≤ q` and `β / t₀ ≤ b t₀`, the post-gradient-inequality bound holds a.e. on `[t₀, ∞)`. -/
theorem energyQ_ac_and_ae_deriv_le {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {t₀ α β q a : ℝ} {lam b eps : ℝ → ℝ} {xStar x₀ dx₀ : H} {x : ℝ → H}
    (ht₀ : 0 < t₀) (hβ : 0 ≤ β) (ha : 1 ≤ a) (hxStar : xStar ∈ argminSet Φ)
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (hlam_mono : MonotoneOn lam (Ici t₀))
    (hlam_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ lam (Ici t₀) t)
    (hb_mono : MonotoneOn b (Ici t₀))
    (hb_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ b (Ici t₀) t)
    (heps_anti : AntitoneOn eps (Ici t₀))
    (heps_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ eps (Ici t₀) t)
    (hsol : IsStrongGlobalSolution Φ t₀ α β lam b eps x₀ dx₀ x) :
    let dx := derivWithin x (Ici t₀)
    (∀ c d, t₀ ≤ c → c ≤ d →
      AbsolutelyContinuousOnInterval (energyQ Φ α β q (optimalValue Φ) lam b eps xStar x dx) c d) ∧
    (∀ᵐ t ∂volume.restrict (Ici t₀),
      deriv (energyQ Φ α β q (optimalValue Φ) lam b eps xStar x dx) t ≤
        (2 * t * b t + t ^ 2 * derivWithin b (Ici t₀) t - β * (q + 2 - α)) *
            (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ) +
          (q + 1 - α) * t * ‖dx t‖ ^ 2 -
          ((t ^ 2 * b t - β * (q + 2 - α) * t) * (derivWithin lam (Ici t₀) t / 2) -
            β ^ 2 * t + β * t ^ 2 * (b t - 1 / a)) * ‖moreauGrad Φ (lam t) (x t)‖ ^ 2 +
          ((4 * t * eps t + 2 * t ^ 2 * derivWithin eps (Ici t₀) t +
            a * β * t ^ 2 * eps t ^ 2) / 4) * ‖x t‖ ^ 2 -
          q * t * ⟪(b t - β / t) • moreauGrad Φ (lam t) (x t) + eps t • x t, x t - xStar⟫) ∧
    (0 ≤ q → β / t₀ ≤ b t₀ →
      ∀ᵐ t ∂volume.restrict (Ici t₀),
        deriv (energyQ Φ α β q (optimalValue Φ) lam b eps xStar x dx) t ≤
          ((2 - q) * t * b t + t ^ 2 * derivWithin b (Ici t₀) t - β * (2 - α)) *
              (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ) +
            (q + 1 - α) * t * ‖dx t‖ ^ 2 -
            ((t ^ 2 * b t - β * (q + 2 - α) * t) * (derivWithin lam (Ici t₀) t / 2) -
              β ^ 2 * t + β * t ^ 2 * (b t - 1 / a)) * ‖moreauGrad Φ (lam t) (x t)‖ ^ 2 +
            ((2 * (2 - q) * t * eps t + 2 * t ^ 2 * derivWithin eps (Ici t₀) t +
              a * β * t ^ 2 * eps t ^ 2) / 4) * ‖x t‖ ^ 2 -
            q * t * (eps t / 2) * ‖x t - xStar‖ ^ 2 +
            q * t * (eps t / 2) * ‖xStar‖ ^ 2) := by
  intro dx
  obtain ⟨_, _, hdx_cont, hderiv_x, hdx_ac, hg_ac, ddx, dg, _, _, hddx, hdg, hode⟩ :=
    isStrongGlobalSolution_derivWithin hsol
  have hpre : ∀ᵐ t ∂volume.restrict (Ici t₀),
      deriv (energyQ Φ α β q (optimalValue Φ) lam b eps xStar x dx) t ≤
        (2 * t * b t + t ^ 2 * derivWithin b (Ici t₀) t - β * (q + 2 - α)) *
            (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ) +
          (q + 1 - α) * t * ‖dx t‖ ^ 2 -
          ((t ^ 2 * b t - β * (q + 2 - α) * t) * (derivWithin lam (Ici t₀) t / 2) -
            β ^ 2 * t + β * t ^ 2 * (b t - 1 / a)) * ‖moreauGrad Φ (lam t) (x t)‖ ^ 2 +
          ((4 * t * eps t + 2 * t ^ 2 * derivWithin eps (Ici t₀) t +
            a * β * t ^ 2 * eps t ^ 2) / 4) * ‖x t‖ ^ 2 -
          q * t * ⟪(b t - β / t) • moreauGrad Φ (lam t) (x t) + eps t • x t, x t - xStar⟫ := by
    filter_upwards [ae_Ici_gt t₀, hddx, hdg, hode] with t ht hddx_t hdg_t hode_t
    have hd := hasDerivAt_energyQ_eq hΦ hconv hlsc q (optimalValue Φ) xStar (ht₀.trans ht)
      (hlam_pos t ht.le) (monotoneOn_hasDerivAt_of_Ioi hlam_diff ht)
      (monotoneOn_hasDerivAt_of_Ioi hb_diff ht) (monotoneOn_hasDerivAt_of_Ioi heps_diff ht)
      ((hderiv_x t ht.le).hasDerivAt (Ici_mem_nhds ht)) hddx_t hdg_t hode_t
    dsimp only [dx]; rw [hd.deriv]
    have hyoung := young_moreauGrad_norm_sq hβ ha (t := t) (epsVal := eps t)
      (x t) (moreauGrad Φ (lam t) (x t))
    have hsplit : ((4 * t * eps t + 2 * t ^ 2 * derivWithin eps (Ici t₀) t +
        a * β * t ^ 2 * eps t ^ 2) / 4) * ‖x t‖ ^ 2 = ((2 * t * eps t + t ^ 2 *
        derivWithin eps (Ici t₀) t) / 2) * ‖x t‖ ^ 2 + (a * β * t ^ 2 * eps t ^ 2 / 4) *
        ‖x t‖ ^ 2 := by ring
    have hlam_sp : ((t ^ 2 * b t - β * (q + 2 - α) * t) * (derivWithin lam (Ici t₀) t / 2) -
          β ^ 2 * t + β * t ^ 2 * b t) * ‖moreauGrad Φ (lam t) (x t)‖ ^ 2 =
        ((t ^ 2 * b t - β * (q + 2 - α) * t) * (derivWithin lam (Ici t₀) t / 2) -
          β ^ 2 * t + β * t ^ 2 * (b t - 1 / a)) * ‖moreauGrad Φ (lam t) (x t)‖ ^ 2 +
        (β * t ^ 2 / a) * ‖moreauGrad Φ (lam t) (x t)‖ ^ 2 := by ring
    linarith [hyoung, hsplit, hlam_sp]
  refine ⟨fun c d hc hcd ↦ energyQ_ac hΦ hconv hlsc hlam_pos hlam_mono hlam_diff hb_mono hb_diff
    heps_anti heps_diff hdx_cont hderiv_x hdx_ac hg_ac hc hcd, hpre, fun hq hb_t₀ ↦ ?_⟩
  filter_upwards [hpre, ae_Ici_gt t₀] with t hpre_t ht
  have hbβ : 0 ≤ b t - β / t := by
    linarith [div_le_div_of_nonneg_left hβ ht₀ ht.le, hb_mono le_rfl ht.le ht.le]
  have htik := tikhonov_grad_ineq hΦ hconv hlsc hxStar (hlam_pos t ht.le) hq (ht₀.trans ht)
    hbβ (x t) (epsVal := eps t)
  have hphi : ((2 - q) * t * b t + t ^ 2 * derivWithin b (Ici t₀) t - β * (2 - α)) *
        (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ) =
      (2 * t * b t + t ^ 2 * derivWithin b (Ici t₀) t - β * (q + 2 - α)) *
        (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ) -
      q * (t * b t - β) * (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ) := by
    ring
  have heps : ((2 * (2 - q) * t * eps t + 2 * t ^ 2 * derivWithin eps (Ici t₀) t +
        a * β * t ^ 2 * eps t ^ 2) / 4) * ‖x t‖ ^ 2 = ((4 * t * eps t + 2 * t ^ 2 *
        derivWithin eps (Ici t₀) t + a * β * t ^ 2 * eps t ^ 2) / 4) * ‖x t‖ ^ 2 -
        (q * t * eps t / 2) * ‖x t‖ ^ 2 := by ring
  linarith [hpre_t, htik, hphi, heps]

/-- Nonnegativity of the `Φ_{λ(t)} - Φ^*` and `‖∇ Φ_{λ(t)}(x(t))‖^2` coefficients in
`energyQ` and its derivative for all `t ≥ max t₀ (β / (b t₀ - 1 / a))`. -/
theorem energyQ_coeff_nonneg_of_condTbt {t₀ α β q a : ℝ} {lam b : ℝ → ℝ}
    (ht₀ : 0 < t₀) (hβ : 0 ≤ β) (hq_ub : q ≤ α - 1)
    (hlam_mono : MonotoneOn lam (Ici t₀))
    (hb_mono : MonotoneOn b (Ici t₀)) (hTbt : condTbt t₀ β a b) :
    let tStar := max t₀ (β / (b t₀ - 1 / a))
    ∀ t ≥ tStar,
      0 ≤ t ^ 2 * b t - β * (q + 2 - α) * t ∧
      0 ≤ (t ^ 2 * b t - β * (q + 2 - α) * t) * (derivWithin lam (Ici t₀) t / 2) -
        β ^ 2 * t + β * t ^ 2 * (b t - 1 / a) := by
  intro tStar t ht
  have ht_ge : t₀ ≤ t := (le_max_left _ _).trans ht
  have ht_pos : 0 < t := ht₀.trans_le ht_ge
  have htb_ge := mul_b_ge_beta ht₀ hβ hb_mono hTbt ht_ge
  have hc1 : 0 ≤ t ^ 2 * b t - β * (q + 2 - α) * t := by
    have hβq : β * (q + 2 - α) ≤ β := mul_le_of_le_one_right hβ (by linarith)
    nlinarith [mul_nonneg ht_pos.le (by linarith : 0 ≤ t * b t - β)]
  refine ⟨hc1, ?_⟩
  have hba_t : β ≤ t * (b t₀ - 1 / a) :=
    (div_le_iff₀ (sub_pos.mpr hTbt.2)).mp ((le_max_right _ _).trans ht)
  have hc2 : 0 ≤ -(β ^ 2 * t) + β * t ^ 2 * (b t - 1 / a) := by
    have hbt_sub : 0 ≤ (b t - 1 / a) - (b t₀ - 1 / a) := by
      linarith [hb_mono le_rfl ht_ge ht_ge]
    nlinarith [mul_nonneg (mul_nonneg hβ ht_pos.le) (by linarith : 0 ≤ t * (b t₀ - 1 / a) - β),
      mul_nonneg (mul_nonneg hβ (sq_nonneg t)) hbt_sub]
  nlinarith [mul_nonneg hc1 (div_nonneg (monotoneOn_derivWithin_nonneg hlam_mono t) zero_le_two)]

/-- Componentwise lower bounds and `BddBelow` for `energyQ` on `[t₀, ∞)` when `0 ≤ q ≤ α - 1`. -/
theorem energyQ_bddBelow_on {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hne : (argminSet Φ).Nonempty) {t₀ α β q a : ℝ} {lam b eps : ℝ → ℝ}
    {xStar : H} {x dx : ℝ → H} (ht₀ : 0 < t₀) (hβ : 0 ≤ β) (hq_nn : 0 ≤ q) (hq_ub : q ≤ α - 1)
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (hb_mono : MonotoneOn b (Ici t₀))
    (heps_nonneg : ∀ t ≥ t₀, 0 ≤ eps t) (hTbt : condTbt t₀ β a b) :
    (∀ t ≥ t₀,
      (1 / 2) * ‖q • (x t - xStar) + t • (dx t + β • moreauGrad Φ (lam t) (x t))‖ ^ 2 ≤
        energyQ Φ α β q (optimalValue Φ) lam b eps xStar x dx t ∧
      (t ^ 2 * b t - β * (q + 2 - α) * t) *
          (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ) ≤
        energyQ Φ α β q (optimalValue Φ) lam b eps xStar x dx t ∧
      (q * (α - 1 - q) / 2) * ‖x t - xStar‖ ^ 2 ≤
        energyQ Φ α β q (optimalValue Φ) lam b eps xStar x dx t) ∧
    BddBelow (energyQ Φ α β q (optimalValue Φ) lam b eps xStar x dx '' Ici t₀) := by
  have hterm : ∀ t ≥ t₀,
      0 ≤ (t ^ 2 * b t - β * (q + 2 - α) * t) *
        (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ) ∧
      0 ≤ (t ^ 2 * eps t / 2) * ‖x t‖ ^ 2 ∧
      0 ≤ (1 / 2) * ‖q • (x t - xStar) + t • (dx t + β • moreauGrad Φ (lam t) (x t))‖ ^ 2 ∧
      0 ≤ (q * (α - 1 - q) / 2) * ‖x t - xStar‖ ^ 2 := fun t ht ↦ by
    have ht_pos : 0 < t := ht₀.trans_le ht
    have htb_ge := mul_b_ge_beta ht₀ hβ hb_mono hTbt ht
    have hβq : β * (q + 2 - α) ≤ β := mul_le_of_le_one_right hβ (by linarith)
    have hc1 : 0 ≤ t ^ 2 * b t - β * (q + 2 - α) * t :=
      by nlinarith [mul_nonneg ht_pos.le (by linarith : 0 ≤ t * b t - β)]
    have henv : 0 ≤ TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ :=
      sub_nonneg.mpr (optimalValue_le_moreauEnvelope hΦ hconv hlsc hne (hlam_pos t ht) (x t))
    have hαq : 0 ≤ α - 1 - q := by linarith
    exact ⟨mul_nonneg hc1 henv, mul_nonneg (by have := heps_nonneg t ht; positivity) (sq_nonneg _),
      by positivity, mul_nonneg (by positivity) (sq_nonneg _)⟩
  refine ⟨fun t ht ↦ ?_, ⟨0, ?_⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hterm t ht
    rw [energyQ_apply]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := hterm t ht
    rw [energyQ_apply]
    linarith

end EnergyQCalculus

end Papers.arxiv_2207_12023
