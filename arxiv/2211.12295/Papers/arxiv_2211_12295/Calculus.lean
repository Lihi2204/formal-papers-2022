module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Kitamura, "Semilinear wave
   equations of derivative type with characteristic weights in one space dimension",
   arXiv:2211.12295 (v2), https://arxiv.org/abs/2211.12295v2. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12295.Defs

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Space-Time Calculus for Characteristic-Weighted Wave Operators

This module establishes the integral-differential identities, continuity properties, and
first-order parametric Leibniz rules for `freeWave`, `duhamelOp`, `duhamelDtOp`, and
`duhamelDxOp`.

## Main declarations

* `Papers.arxiv_2211_12295.integral_freeWaveDt_eq_freeWave_sub`,
  `Papers.arxiv_2211_12295.integral_duhamelDtOp_eq_duhamelOp_on`,
  `Papers.arxiv_2211_12295.integral_duhamelDtOp_eq_duhamelOp`: Fundamental Theorem of Calculus
  and triangular Fubini identities relating the time-differentiated wave operators to `freeWave`
  and `duhamelOp`.
* `Papers.arxiv_2211_12295.continuousOn_duhamelDtOp`,
  `Papers.arxiv_2211_12295.continuousOn_duhamelDtOp_slice`,
  `Papers.arxiv_2211_12295.continuousOn_duhamelDxOp`: joint and slice continuity of the
  first-order weighted Duhamel operators.
* `Papers.arxiv_2211_12295.hasDerivAt_duhamelOp_space`,
  `Papers.arxiv_2211_12295.hasDerivAt_duhamelDtOp_space`,
  `Papers.arxiv_2211_12295.hasDerivAt_duhamelDxOp_space`,
  `Papers.arxiv_2211_12295.hasDerivWithinAt_duhamelDtOp_time`,
  `Papers.arxiv_2211_12295.hasDerivWithinAt_duhamelDxOp_time`: first-order spatial and temporal
  Leibniz differentiation formulas for `duhamelOp`, `duhamelDtOp`, and `duhamelDxOp`.

## Source correspondence

* Shunsuke Kitamura, "Semilinear wave equations of derivative type with characteristic weights
  in one space dimension", `arXiv:2211.12295v2`, Section 2.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_12295

open Filter Function MeasureTheory Set Topology intervalIntegral
open scoped ContDiff

/-! ### 1. Fundamental Theorem of Calculus and Fubini identities -/

section IntegralIdentities

private lemma continuous_waveLinearCombo {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (x : ℝ) :
    Continuous (fun s ↦ 2⁻¹ * (u (x + s) - u (x - s) + v (x + s) + v (x - s))) := by
  have hc1 : Continuous (fun s ↦ u (x + s)) := hu.comp (continuous_const.add continuous_id)
  have hc2 : Continuous (fun s ↦ u (x - s)) := hu.comp (continuous_const.sub continuous_id)
  have hc3 : Continuous (fun s ↦ v (x + s)) := hv.comp (continuous_const.add continuous_id)
  have hc4 : Continuous (fun s ↦ v (x - s)) := hv.comp (continuous_const.sub continuous_id)
  exact continuous_const.mul (((hc1.sub hc2).add hc3).add hc4)

/-- Integrating the time-differentiated free wave `freeWaveDt f g x s` from `0` to `t` recovers
`freeWave f g x t - f x` for `C¹` initial displacement `f` and continuous velocity `g`. -/
theorem integral_freeWaveDt_eq_freeWave_sub {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : Continuous g) (x t : ℝ) :
    ∫ s in (0 : ℝ)..t, freeWaveDt f g x s = freeWave f g x t - f x := by
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun r ↦ freeWave f g x r) (freeWaveDt f g x s) s := by
    intro s _
    refine (TauCeti.PDE.hasDerivAt_dAlembert_time hfd hg s x).congr_deriv ?_
    rw [freeWaveDt_def, smul_eq_mul, smul_eq_mul]
    ring
  have hcont : Continuous (fun s ↦ freeWaveDt f g x s) := by
    simpa only [freeWaveDt_def] using continuous_waveLinearCombo hf.continuous_deriv_one hg x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t),
    freeWave_zero_time]

private lemma integral_triangular_swap {G : ℝ → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hG : ContinuousOn (Function.uncurry G) (Set.Icc 0 t ×ˢ Set.Icc 0 t)) :
    (∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s, G s r) =
      ∫ r in (0 : ℝ)..t, ∫ s in r..t, G s r := by
  let K : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  let H : ℝ → ℝ → ℝ := fun s r ↦ K.indicator (Function.uncurry G) (s, r)
  have hK : MeasurableSet K := measurableSet_le measurable_snd measurable_fst
  have hint : IntegrableOn (Function.uncurry H) (Set.uIoc 0 t ×ˢ Set.uIoc 0 t) := by
    have hIcc : IntegrableOn (Function.uncurry G) (Set.Icc 0 t ×ˢ Set.Icc 0 t) :=
      hG.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hIoc : IntegrableOn (Function.uncurry G) (Set.uIoc 0 t ×ˢ Set.uIoc 0 t) := by
      rw [Set.uIoc_of_le ht]
      exact hIcc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    exact (hIoc.indicator hK).congr_fun (fun _ _ ↦ rfl)
      (measurableSet_uIoc.prod measurableSet_uIoc)
  have hlhs : (∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s, G s r) =
      ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..t, H s r := by
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [intervalIntegral.integral_of_le hs.1.le, intervalIntegral.integral_of_le ht]
    have hind : (fun r ↦ H s r) = (Set.Iic s).indicator (G s) := by
      ext r
      by_cases hr : r ≤ s <;> simp [H, K, hr]
    have hset : Set.Ioc 0 t ∩ Set.Iic s = Set.Ioc 0 s := by
      ext r
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hs.2⟩, h.2⟩⟩
    rw [hind, setIntegral_indicator (μ := volume) measurableSet_Iic, hset]
  have hrhs : (∫ r in (0 : ℝ)..t, ∫ s in (0 : ℝ)..t, H s r) =
      ∫ r in (0 : ℝ)..t, ∫ s in r..t, G s r := by
    conv_lhs => rw [intervalIntegral.integral_of_le ht]
    conv_rhs => rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    rw [intervalIntegral.integral_of_le ht]
    have hind : (fun s ↦ H s r) = (Set.Ici r).indicator (fun s ↦ G s r) := by
      ext s
      by_cases hs : r ≤ s <;> simp [H, K, hs]
    have hset : Set.Ioc 0 t ∩ Set.Ici r = Set.Icc r t := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hr.1.trans_le h.1, h.2⟩, h.1⟩⟩
    rw [hind, setIntegral_indicator (μ := volume) measurableSet_Ici, hset,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.2]
  rw [hlhs, MeasureTheory.intervalIntegral_intervalIntegral_swap hint, hrhs]

/-- Integrating `duhamelDtOp a b v x s` from `0` to `t` recovers `duhamelOp a b v x t` on
`ℝ × [0, T]` for any jointly continuous source `v` on `ℝ × [0, T]`. -/
theorem integral_duhamelDtOp_eq_duhamelOp_on {a b T : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T))
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∫ s in (0 : ℝ)..t, duhamelDtOp a b v x s = duhamelOp a b v x t := by
  let F : ℝ → ℝ → ℝ := fun z r ↦ v z r * charKernel a b z r
  have hF : ContinuousOn (Function.uncurry F) (Set.univ ×ˢ Set.Icc 0 T) :=
    hv.mul (contDiff_charKernel a b (n := 0)).continuous.continuousOn
  have hG1 : ContinuousOn (Function.uncurry fun s r ↦ F (x + s - r) r)
      (Set.Icc 0 t ×ˢ Set.Icc 0 t) :=
    hF.comp ((continuous_const.add continuous_fst |>.sub continuous_snd).prodMk continuous_snd
      |>.continuousOn) fun _ hp ↦ ⟨Set.mem_univ _, ⟨hp.2.1, hp.2.2.trans ht.2⟩⟩
  have hG2 : ContinuousOn (Function.uncurry fun s r ↦ F (x - s + r) r)
      (Set.Icc 0 t ×ˢ Set.Icc 0 t) :=
    hF.comp ((continuous_const.sub continuous_fst |>.add continuous_snd).prodMk continuous_snd
      |>.continuousOn) fun _ hp ↦ ⟨Set.mem_univ _, ⟨hp.2.1, hp.2.2.trans ht.2⟩⟩
  have hG1_swap : ContinuousOn (Function.uncurry fun r s ↦ F (x + s - r) r)
      (Set.Icc 0 t ×ˢ Set.Icc 0 t) :=
    hG1.comp (continuous_snd.prodMk continuous_fst).continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩
  have hG2_swap : ContinuousOn (Function.uncurry fun r s ↦ F (x - s + r) r)
      (Set.Icc 0 t ×ˢ Set.Icc 0 t) :=
    hG2.comp (continuous_snd.prodMk continuous_fst).continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩
  have hi1 : IntervalIntegrable
      (fun s ↦ 2⁻¹ * ∫ r in (0 : ℝ)..s, F (x + s - r) r) volume 0 t :=
    ((intervalIntegral.continuousOn_integral_upper_of_continuousOn hG1_swap
      ⟨le_rfl, ht.1⟩ continuousOn_id (fun _ hs ↦ hs)).const_mul 2⁻¹).intervalIntegrable_of_Icc ht.1
  have hi2 : IntervalIntegrable
      (fun s ↦ 2⁻¹ * ∫ r in (0 : ℝ)..s, F (x - s + r) r) volume 0 t :=
    ((intervalIntegral.continuousOn_integral_upper_of_continuousOn hG2_swap
      ⟨le_rfl, ht.1⟩ continuousOn_id (fun _ hs ↦ hs)).const_mul 2⁻¹).intervalIntegrable_of_Icc ht.1
  simp_rw [duhamelDtOp_def]
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_triangular_swap ht.1 hG1,
    integral_triangular_swap ht.1 hG2]
  have hsub1 : (∫ r in (0 : ℝ)..t, ∫ s in r..t, F (x + s - r) r) =
      ∫ r in (0 : ℝ)..t, ∫ y in x..(x + t - r), F y r := by
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    have hcomp :=
      intervalIntegral.integral_comp_add_right (fun y ↦ F y r) (x - r) (a := r) (b := t)
    have hfn : (fun s ↦ F (x + s - r) r) = fun s ↦ F (s + (x - r)) r := by
      ext s
      ring_nf
    rw [hfn, hcomp]
    congr 1 <;> ring
  have hsub2 : (∫ r in (0 : ℝ)..t, ∫ s in r..t, F (x - s + r) r) =
      ∫ r in (0 : ℝ)..t, ∫ y in (x - t + r)..x, F y r := by
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    have hcomp :=
      intervalIntegral.integral_comp_sub_left (fun y ↦ F y r) (x + r) (a := r) (b := t)
    have hfn : (fun s ↦ F (x - s + r) r) = fun s ↦ F (x + r - s) r := by
      ext s
      ring_nf
    have hxr : x + r - r = x := by ring
    have hxt : x + r - t = x - t + r := by ring
    rw [hfn, hcomp, hxr, hxt, intervalIntegral.integral_symm]
  have hFt : ContinuousOn (Function.uncurry F) (Set.Icc (x - t) (x + t) ×ˢ Set.Icc 0 t) :=
    hF.mono fun _ hp ↦ ⟨Set.mem_univ _, ⟨hp.2.1, hp.2.2.trans ht.2⟩⟩
  rw [hsub1, hsub2, ← mul_add, ← intervalIntegral.integral_add]
  · rw [duhamelOp_def, TauCeti.PDE.waveDuhamel_def, smul_eq_mul]
    congr 1
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hr
    have hslice : Continuous (fun y ↦ F y r) := by
      have hc := intervalIntegral.continuousOn_slice_left hF ⟨hr.1, hr.2.trans ht.2⟩
      rwa [continuousOn_univ] at hc
    rw [add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hslice.intervalIntegrable (x - t + r) x) (hslice.intervalIntegrable x (x + t - r))
  · refine (intervalIntegral.continuousOn_integral_of_continuousOn hFt continuousOn_const
      (by fun_prop : ContinuousOn (fun r : ℝ ↦ x + t - r) (Set.Icc 0 t))
      (fun _ _ ↦ ?_) (fun r hr ↦ ?_)).intervalIntegrable_of_Icc ht.1
    · exact ⟨by linarith [ht.1], by linarith [ht.1]⟩
    · rw [Set.mem_Icc] at hr
      exact ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩
  · refine (intervalIntegral.continuousOn_integral_of_continuousOn hFt
      (by fun_prop : ContinuousOn (fun r : ℝ ↦ x - t + r) (Set.Icc 0 t)) continuousOn_const
      (fun r hr ↦ ?_) (fun _ _ ↦ ?_)).intervalIntegrable_of_Icc ht.1
    · rw [Set.mem_Icc] at hr
      exact ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩
    · exact ⟨by linarith [ht.1], by linarith [ht.1]⟩

/-- Integrating `duhamelDtOp a b v x s` from `0` to `t` (`0 ≤ t`) recovers `duhamelOp a b v x t`
for any jointly continuous source `v`. -/
theorem integral_duhamelDtOp_eq_duhamelOp {a b : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : Continuous (Function.uncurry v)) {x t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, duhamelDtOp a b v x s = duhamelOp a b v x t :=
  integral_duhamelDtOp_eq_duhamelOp_on hv.continuousOn x ⟨ht, le_rfl⟩

end IntegralIdentities

/-! ### 2. Parametric continuity and first-order differentiation -/

section FirstOrderDifferentiation

private lemma continuousOn_intervalIntegral_param {M : ℝ → ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hM : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ M q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ Set.Icc 0 T ×ˢ Set.Icc 0 T)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.2, M p.1 p.2 s)
      (Set.univ ×ˢ Set.Icc 0 T) := by
  rintro ⟨x₀, t₀⟩ ⟨_, ht₀⟩
  let B : Set (ℝ × ℝ × ℝ) := Set.Icc (x₀ - 1) (x₀ + 1) ×ˢ Set.Icc 0 T ×ˢ Set.Icc 0 T
  have hB_comp : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hB_sub : B ⊆ Set.univ ×ˢ Set.Icc 0 T ×ˢ Set.Icc 0 T :=
    Set.prod_mono (Set.subset_univ _) (Set.prod_mono Subset.rfl Subset.rfl)
  obtain ⟨C, hC⟩ := hB_comp.exists_bound_of_continuousOn (hM.mono hB_sub)
  have hunif := Metric.uniformContinuousOn_iff.mp
    (hB_comp.uniformContinuousOn_of_continuous (hM.mono hB_sub))
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hT1 : 0 < T + 1 := by linarith
  have hC1 : 0 < C + 1 := by
    have hC0 : 0 ≤ C := (norm_nonneg _).trans
      (hC (x₀, t₀, 0) ⟨⟨by linarith, by linarith⟩, ht₀, ⟨le_rfl, hT⟩⟩)
    linarith
  obtain ⟨δ₁, hδ₁, hM_unif⟩ := hunif (ε / (2 * (T + 1))) (div_pos hε (by positivity))
  set δ : ℝ := min (min 1 δ₁) (ε / (2 * (C + 1)))
  have hδ : 0 < δ := lt_min (lt_min one_pos hδ₁) (div_pos hε (by positivity))
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨x, t⟩ ⟨_, ht⟩ hdist
  have hx_lt : |x - x₀| < δ := by
    simpa [Real.dist_eq] using (le_max_left (dist x x₀) (dist t t₀)).trans_lt hdist
  have ht_lt : |t - t₀| < δ := by
    simpa [Real.dist_eq] using (le_max_right (dist x x₀) (dist t t₀)).trans_lt hdist
  have hx_le1 : |x - x₀| ≤ 1 := hx_lt.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hx_Icc : x ∈ Set.Icc (x₀ - 1) (x₀ + 1) := by
    rw [abs_le] at hx_le1
    exact ⟨by linarith, by linarith⟩
  have hint_slice : ∀ (y r : ℝ) (hr : r ∈ Set.Icc 0 T) (u v : ℝ)
      (hu : u ∈ Set.Icc 0 T) (hv : v ∈ Set.Icc 0 T),
      IntervalIntegrable (fun s ↦ M y r s) volume u v := by
    intro y r hr u v hu hv
    have hcs : ContinuousOn (fun s ↦ M y r s) (Set.Icc 0 T) :=
      hM.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
        fun s hs ↦ ⟨Set.mem_univ _, hr, hs⟩
    exact (hcs.mono (Set.uIcc_subset_Icc hu hv)).intervalIntegrable
  have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hsplit : (∫ s in (0 : ℝ)..t, M x t s) - (∫ s in (0 : ℝ)..t₀, M x₀ t₀ s) =
      (∫ s in (0 : ℝ)..t₀, (M x t s - M x₀ t₀ s)) + ∫ s in t₀..t, M x t s := by
    rw [← (intervalIntegral.integral_add_adjacent_intervals
      (hint_slice x t ht 0 t₀ h0T ht₀) (hint_slice x t ht t₀ t ht₀ ht)), add_sub_right_comm,
      ← (intervalIntegral.integral_sub
        (hint_slice x t ht 0 t₀ h0T ht₀) (hint_slice x₀ t₀ ht₀ 0 t₀ h0T ht₀))]
  have h1 : ‖∫ s in (0 : ℝ)..t₀, (M x t s - M x₀ t₀ s)‖ ≤
      (ε / (2 * (T + 1))) * |t₀ - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    have hs_Icc : s ∈ Set.Icc 0 T :=
      Set.uIcc_subset_Icc h0T ht₀ (Set.uIoc_subset_uIcc hs)
    have hd12 : dist (x, t, s) (x₀, t₀, s) < δ₁ := by
      rw [Prod.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact (max_lt hx_lt ht_lt).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    rw [← dist_eq_norm]
    exact (hM_unif _ ⟨hx_Icc, ht, hs_Icc⟩ _ ⟨⟨by linarith, by linarith⟩, ht₀, hs_Icc⟩ hd12).le
  have h2 : ‖∫ s in t₀..t, M x t s‖ ≤ C * |t - t₀| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
      hC (x, t, s) ⟨hx_Icc, ht, Set.uIcc_subset_Icc ht₀ ht (Set.uIoc_subset_uIcc hs)⟩
  have hb1 : (ε / (2 * (T + 1))) * |t₀ - 0| < ε / 2 := by
    have ht0_le : |t₀ - 0| ≤ T := by
      rw [sub_zero, abs_of_nonneg ht₀.1]
      exact ht₀.2
    calc (ε / (2 * (T + 1))) * |t₀ - 0|
        ≤ (ε / (2 * (T + 1))) * T :=
          mul_le_mul_of_nonneg_left ht0_le (div_nonneg hε.le (by positivity))
      _ < (ε / (2 * (T + 1))) * (T + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by positivity))
      _ = ε / 2 := by field_simp [hT1.ne']
  have hb2 : C * |t - t₀| < ε / 2 := by
    calc C * |t - t₀|
        ≤ (C + 1) * |t - t₀| := by nlinarith [abs_nonneg (t - t₀)]
      _ < (C + 1) * (ε / (2 * (C + 1))) :=
          mul_lt_mul_of_pos_left (ht_lt.trans_le (min_le_right _ _)) hC1
      _ = ε / 2 := by field_simp [hC1.ne']
  rw [Real.dist_eq, hsplit]
  simpa [add_halves] using (norm_add_le (∫ s in (0 : ℝ)..t₀, (M x t s - M x₀ t₀ s))
    (∫ s in t₀..t, M x t s)).trans_lt (add_lt_add (h1.trans_lt hb1) (h2.trans_lt hb2))

private lemma continuousOn_charRayPlus {H : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hH : ContinuousOn (Function.uncurry H) (Set.univ ×ˢ Set.Icc 0 T)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.2, H (p.1 + p.2 - s) s)
      (Set.univ ×ˢ Set.Icc 0 T) :=
  continuousOn_intervalIntegral_param (M := fun x t s ↦ H (x + t - s) s) hT
    (hH.comp (((continuous_fst.add continuous_snd.fst).sub continuous_snd.snd).prodMk
      continuous_snd.snd).continuousOn fun _ hq ↦ ⟨Set.mem_univ _, hq.2.2⟩)

private lemma continuousOn_charRayMinus {H : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hH : ContinuousOn (Function.uncurry H) (Set.univ ×ˢ Set.Icc 0 T)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.2, H (p.1 - p.2 + s) s)
      (Set.univ ×ˢ Set.Icc 0 T) :=
  continuousOn_intervalIntegral_param (M := fun x t s ↦ H (x - t + s) s) hT
    (hH.comp (((continuous_fst.sub continuous_snd.fst).add continuous_snd.snd).prodMk
      continuous_snd.snd).continuousOn fun _ hq ↦ ⟨Set.mem_univ _, hq.2.2⟩)

/-- Joint continuity of `duhamelDtOp a b v` on `ℝ × [0, T]` when `0 ≤ T` and `v` is jointly
continuous on `ℝ × [0, T]`. -/
theorem continuousOn_duhamelDtOp {a b T : ℝ} (hT : 0 ≤ T) {v : ℝ → ℝ → ℝ}
    (hv : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T)) :
    ContinuousOn (Function.uncurry (duhamelDtOp a b v)) (Set.univ ×ˢ Set.Icc 0 T) := by
  have hF : ContinuousOn (Function.uncurry fun y s ↦ v y s * charKernel a b y s)
      (Set.univ ×ˢ Set.Icc 0 T) :=
    hv.mul (contDiff_charKernel a b (n := 0)).continuous.continuousOn
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ (2⁻¹ : ℝ) * ∫ s in (0 : ℝ)..p.2,
      v (p.1 + p.2 - s) s * charKernel a b (p.1 + p.2 - s) s) (Set.univ ×ˢ Set.Icc 0 T) :=
    continuousOn_const.mul (continuousOn_charRayPlus hT hF)
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ (2⁻¹ : ℝ) * ∫ s in (0 : ℝ)..p.2,
      v (p.1 - p.2 + s) s * charKernel a b (p.1 - p.2 + s) s) (Set.univ ×ˢ Set.Icc 0 T) :=
    continuousOn_const.mul (continuousOn_charRayMinus hT hF)
  refine (h1.add h2).congr fun p _ ↦ ?_
  rw [Pi.add_apply, Function.uncurry_apply_pair, duhamelDtOp_def]

/-- Time-slice continuity of `duhamelDtOp a b v x` on `[0, T]` for `0 ≤ T` and jointly
continuous `v` on `ℝ × [0, T]`. -/
theorem continuousOn_duhamelDtOp_slice {a b T : ℝ} (hT : 0 ≤ T) {v : ℝ → ℝ → ℝ}
    (hv : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T)) (x : ℝ) :
    ContinuousOn (fun r ↦ duhamelDtOp a b v x r) (Set.Icc 0 T) :=
  (continuousOn_duhamelDtOp hT hv).comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ hr ↦ ⟨Set.mem_univ x, hr⟩

/-- Joint continuity of `duhamelDxOp a b v` on `ℝ × [0, T]` when `0 ≤ T` and `v` is jointly
continuous on `ℝ × [0, T]`. -/
theorem continuousOn_duhamelDxOp {a b T : ℝ} (hT : 0 ≤ T) {v : ℝ → ℝ → ℝ}
    (hv : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T)) :
    ContinuousOn (Function.uncurry (duhamelDxOp a b v)) (Set.univ ×ˢ Set.Icc 0 T) := by
  have hF : ContinuousOn (Function.uncurry fun y s ↦ v y s * charKernel a b y s)
      (Set.univ ×ˢ Set.Icc 0 T) :=
    hv.mul (contDiff_charKernel a b (n := 0)).continuous.continuousOn
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ (2⁻¹ : ℝ) * ∫ s in (0 : ℝ)..p.2,
      v (p.1 + p.2 - s) s * charKernel a b (p.1 + p.2 - s) s) (Set.univ ×ˢ Set.Icc 0 T) :=
    continuousOn_const.mul (continuousOn_charRayPlus hT hF)
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ (2⁻¹ : ℝ) * ∫ s in (0 : ℝ)..p.2,
      v (p.1 - p.2 + s) s * charKernel a b (p.1 - p.2 + s) s) (Set.univ ×ˢ Set.Icc 0 T) :=
    continuousOn_const.mul (continuousOn_charRayMinus hT hF)
  refine (h1.sub h2).congr fun p _ ↦ ?_
  rw [Pi.sub_apply, Function.uncurry_apply_pair, duhamelDxOp_def]

/-- Spatial derivative of the weighted Duhamel operator `duhamelOp`: for jointly continuous
`v` and `0 ≤ t`, `y ↦ duhamelOp a b v y t` has derivative `duhamelDxOp a b v x t` at `x`. -/
theorem hasDerivAt_duhamelOp_space {a b : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : Continuous (Function.uncurry v)) {x t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun y ↦ duhamelOp a b v y t) (duhamelDxOp a b v x t) x := by
  let F : ℝ → ℝ → ℝ := fun z s ↦ v z s * charKernel a b z s
  have hF : Continuous (Function.uncurry F) :=
    hv.mul (contDiff_charKernel a b (n := 0)).continuous
  let I : ℝ → ℝ → ℝ := fun y s ↦ ∫ z in (y - t + s)..(y + t - s), F z s
  let F' : ℝ → ℝ → ℝ := fun y s ↦ F (y + t - s) s - F (y - t + s) s
  have hI_cont : ∀ y : ℝ, ContinuousOn (I y) (Set.Icc 0 t) := fun y ↦
    intervalIntegral.continuousOn_integral_of_continuousOn
      (hF.continuousOn.mono (Set.subset_univ _) :
        ContinuousOn (Function.uncurry F) (Set.Icc (y - t) (y + t) ×ˢ Set.Icc 0 t))
      (by fun_prop : ContinuousOn (fun s : ℝ ↦ y - t + s) (Set.Icc 0 t))
      (by fun_prop : ContinuousOn (fun s : ℝ ↦ y + t - s) (Set.Icc 0 t))
      (fun s hs ↦ ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩)
      (fun s hs ↦ ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩)
  have hdiff : ∀ s ∈ Set.Icc 0 t, ∀ y ∈ Set.Icc (x - 1) (x + 1),
      HasDerivAt (fun y' ↦ I y' s) (F' y s) y := by
    intro s hs y hy
    have hrm : ∀ᶠ y' in 𝓝 y, y' - t + s ∈ Set.Icc (x - 2 - t) (x + 2 + t) := by
      have ho : IsOpen ((fun y' : ℝ ↦ y' - t + s) ⁻¹' Set.Ioo (x - 2 - t) (x + 2 + t)) :=
        isOpen_Ioo.preimage ((continuous_id.sub continuous_const).add continuous_const)
      filter_upwards [ho.mem_nhds ⟨by linarith [hy.1, hs.1], by linarith [hy.2, hs.2, ht]⟩]
        with y' hy'
      exact Set.Ioo_subset_Icc_self hy'
    have hsm : ∀ᶠ y' in 𝓝 y, y' + t - s ∈ Set.Icc (x - 2 - t) (x + 2 + t) := by
      have ho : IsOpen ((fun y' : ℝ ↦ y' + t - s) ⁻¹' Set.Ioo (x - 2 - t) (x + 2 + t)) :=
        isOpen_Ioo.preimage ((continuous_id.add continuous_const).sub continuous_const)
      filter_upwards [ho.mem_nhds ⟨by linarith [hy.1, hs.2, ht], by linarith [hy.2, hs.1]⟩]
        with y' hy'
      exact Set.Ioo_subset_Icc_self hy'
    have hleib := intervalIntegral.hasDerivAt_integral_of_continuousOn
      (F := fun z _ ↦ F z s) (Ft := fun _ _ ↦ (0 : ℝ)) one_pos
      (hF.comp (continuous_fst.prodMk continuous_const)).continuousOn continuousOn_const
      (fun z _ _ _ ↦ hasDerivAt_const _ (F z s)) hrm hsm
      (((hasDerivAt_id y).sub_const t).add_const s)
      (((hasDerivAt_id y).add_const t).sub_const s)
    refine hleib.congr_deriv ?_
    simp [F']
  have hF'_cont : Continuous (Function.uncurry F') :=
    (hF.comp (((continuous_fst.add continuous_const).sub continuous_snd).prodMk continuous_snd)).sub
      (hF.comp (((continuous_fst.sub continuous_const).add continuous_snd).prodMk continuous_snd))
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'_cont.continuousOn
  have hout := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := I) (F' := F') (bound := fun _ ↦ C)
    (Icc_mem_nhds (show x - 1 < x by linarith) (show x < x + 1 by linarith))
    (Filter.Eventually.of_forall fun y ↦
      ((hI_cont y).mono
        (Set.uIoc_subset_uIcc.trans (Set.uIcc_of_le ht).subset)).aestronglyMeasurable
        (μ := volume) measurableSet_uIoc)
    ((hI_cont x).intervalIntegrable_of_Icc ht)
    ((hF'_cont.comp ((continuous_const (y := x)).prodMk continuous_id)).aestronglyMeasurable
      (μ := volume)).restrict
    (Filter.Eventually.of_forall fun s hs y hy ↦ by
      rw [Set.uIoc_of_le ht] at hs
      exact hC (y, s) ⟨hy, Set.Ioc_subset_Icc_self hs⟩)
    (intervalIntegrable_const (μ := volume))
    (Filter.Eventually.of_forall fun s hs y hy ↦ by
      rw [Set.uIoc_of_le ht] at hs
      exact hdiff s (Set.Ioc_subset_Icc_self hs) y hy)
  have hint1 : IntervalIntegrable (fun s ↦ F (x + t - s) s) volume 0 t :=
    (hF.comp (((continuous_const.add continuous_const).sub continuous_id).prodMk
      continuous_id)).intervalIntegrable 0 t
  have hint2 : IntervalIntegrable (fun s ↦ F (x - t + s) s) volume 0 t :=
    (hF.comp (((continuous_const.sub continuous_const).add continuous_id).prodMk
      continuous_id)).intervalIntegrable 0 t
  refine ((hout.2.const_mul 2⁻¹).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · rw [duhamelOp_def, TauCeti.PDE.waveDuhamel_def, smul_eq_mul]
  · simp_rw [F']
    rw [intervalIntegral.integral_sub hint1 hint2, duhamelDxOp_def]
    ring

private lemma hasDerivAt_charRay_shift {H Hy : ℝ → ℝ → ℝ} {T : ℝ}
    (hH : ContinuousOn (Function.uncurry H) (Set.univ ×ˢ Set.Icc 0 T))
    (hHy : ContinuousOn (Function.uncurry Hy) (Set.univ ×ˢ Set.Icc 0 T))
    (hderiv : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun z ↦ H z s) (Hy y s) y)
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (φ : ℝ → ℝ) (hφ : ContinuousOn φ (Set.Icc 0 t)) :
    HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..t, H (y + φ s) s)
      (∫ s in (0 : ℝ)..t, Hy (x + φ s) s) x := by
  have hF_cont : ∀ y : ℝ, ContinuousOn (fun s ↦ H (y + φ s) s) (Set.Icc 0 t) := fun y ↦
    hH.comp ((continuousOn_const.add hφ).prodMk continuousOn_id)
      fun s hs ↦ ⟨Set.mem_univ _, ⟨hs.1, hs.2.trans ht.2⟩⟩
  have hF'_cont : ContinuousOn (Function.uncurry fun y s ↦ Hy (y + φ s) s)
      (Set.Icc (x - 1) (x + 1) ×ˢ Set.Icc 0 t) := by
    have hsnd : ContinuousOn (fun p : ℝ × ℝ ↦ p.2) (Set.Icc (x - 1) (x + 1) ×ˢ Set.Icc 0 t) :=
      continuousOn_snd
    have hφ2 : ContinuousOn (fun p : ℝ × ℝ ↦ φ p.2) (Set.Icc (x - 1) (x + 1) ×ˢ Set.Icc 0 t) :=
      hφ.comp hsnd fun _ hp ↦ hp.2
    exact hHy.comp ((continuousOn_fst.add hφ2).prodMk hsnd)
      fun _ hp ↦ ⟨Set.mem_univ _, ⟨hp.2.1, hp.2.2.trans ht.2⟩⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'_cont
  have hslice_meas :
      AEStronglyMeasurable (fun s ↦ Hy (x + φ s) s) (volume.restrict (Set.uIoc 0 t)) := by
    have hc : ContinuousOn (fun s ↦ Hy (x + φ s) s) (Set.Icc 0 t) :=
      hF'_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs ↦ ⟨⟨by linarith, by linarith⟩, hs⟩
    exact (hc.mono (Set.uIoc_subset_uIcc.trans (Set.uIcc_of_le ht.1).subset)).aestronglyMeasurable
      measurableSet_uIoc
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y s ↦ H (y + φ s) s) (F' := fun y s ↦ Hy (y + φ s) s) (bound := fun _ ↦ C)
    (Icc_mem_nhds (show x - 1 < x by linarith) (show x < x + 1 by linarith))
    (Filter.Eventually.of_forall fun y ↦
      ((hF_cont y).mono
        (Set.uIoc_subset_uIcc.trans (Set.uIcc_of_le ht.1).subset)).aestronglyMeasurable
        measurableSet_uIoc)
    ((hF_cont x).intervalIntegrable_of_Icc ht.1) hslice_meas
    (Filter.Eventually.of_forall fun s hs y hy ↦ by
      rw [Set.uIoc_of_le ht.1] at hs
      exact hC (y, s) ⟨hy, Set.Ioc_subset_Icc_self hs⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun s hs y _ ↦ by
      rw [Set.uIoc_of_le ht.1] at hs
      have hd1 := (hderiv (y + φ s) s ⟨hs.1.le, hs.2.trans ht.2⟩).comp y
        ((hasDerivAt_id y).add_const (φ s))
      simpa [Function.comp_def] using hd1)).2

private lemma hasDerivWithinAt_charRay_linear_time {H Hy : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T) (σ : ℝ)
    (hH : ContinuousOn (Function.uncurry H) (Set.univ ×ˢ Set.Icc 0 T))
    (hHy : ContinuousOn (Function.uncurry Hy) (Set.univ ×ˢ Set.Icc 0 T))
    (hderiv : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun z ↦ H z s) (Hy y s) y)
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun r ↦ ∫ s in (0 : ℝ)..r, H (x + σ * (r - s)) s)
      (H x t + σ * ∫ s in (0 : ℝ)..t, Hy (x + σ * (t - s)) s) (Set.Icc 0 T) t := by
  have hF : ContinuousOn (Function.uncurry fun s r ↦ H (x + σ * (r - s)) s)
      (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
    hH.comp
      ((continuous_const.add (continuous_const.mul (continuous_snd.sub continuous_fst))).prodMk
        continuous_fst).continuousOn fun _ hp ↦ ⟨Set.mem_univ _, hp.1⟩
  have hFt : ContinuousOn (Function.uncurry fun s r ↦ σ * Hy (x + σ * (r - s)) s)
      (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
    continuousOn_const.mul (hHy.comp
      ((continuous_const.add (continuous_const.mul (continuous_snd.sub continuous_fst))).prodMk
        continuous_fst).continuousOn fun _ hp ↦ ⟨Set.mem_univ _, hp.1⟩)
  have hd : ∀ s ∈ Set.Icc 0 T, ∀ r ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun τ ↦ H (x + σ * (τ - s)) s)
        (σ * Hy (x + σ * (r - s)) s) (Set.Icc 0 T) r := by
    intro s hs r _
    have hinner : HasDerivAt (fun τ : ℝ ↦ x + σ * (τ - s)) σ r := by
      simpa using ((hasDerivAt_id r).sub_const s |>.const_mul σ |>.const_add x)
    exact ((hderiv (x + σ * (r - s)) s hs).comp r hinner).congr_deriv
      (mul_comm _ _) |>.hasDerivWithinAt
  have hleib := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
    hF hFt hd ⟨le_rfl, hT.le⟩ ht eventually_mem_nhdsWithin (hasDerivWithinAt_id t (Set.Icc 0 T))
  refine hleib.congr_deriv ?_
  simp only [sub_self, mul_zero, add_zero, mul_one, intervalIntegral.integral_const_mul]

private def charKernelMul (a b : ℝ) (v : ℝ → ℝ → ℝ) (y s : ℝ) : ℝ :=
  v y s * charKernel a b y s

private def duhamelWeightPlus (v : ℝ → ℝ → ℝ) (y s : ℝ) : ℝ :=
  v y s * (y / jBracket y) * ((s + jBracket y) / jBracket (s + jBracket y))

private def duhamelWeightMinus (v : ℝ → ℝ → ℝ) (y s : ℝ) : ℝ :=
  v y s * (y / jBracket y) * ((s - jBracket y) / jBracket (s - jBracket y))

private def charKernelMulDerivX (a b : ℝ) (v vx : ℝ → ℝ → ℝ) (y s : ℝ) : ℝ :=
  vx y s * charKernel a b y s -
    (1 + a) * duhamelWeightPlus v y s * charKernel (a + 1) b y s +
    (1 + b) * duhamelWeightMinus v y s * charKernel a (b + 1) y s

private lemma continuousOn_duhamelWeightMul {T : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T)) :
    ContinuousOn (Function.uncurry (duhamelWeightPlus v)) (Set.univ ×ˢ Set.Icc 0 T) ∧
      ContinuousOn (Function.uncurry (duhamelWeightMinus v)) (Set.univ ×ˢ Set.Icc 0 T) := by
  have hj : Continuous jBracket := (contDiff_jBracket (n := 0)).continuous
  have hjx : Continuous (fun p : ℝ × ℝ ↦ p.1 / jBracket p.1) :=
    continuous_fst.div (hj.comp continuous_fst) (fun _ ↦ jBracket_ne_zero _)
  have hjp : Continuous (fun p : ℝ × ℝ ↦ (p.2 + jBracket p.1) / jBracket (p.2 + jBracket p.1)) :=
    (continuous_snd.add (hj.comp continuous_fst)).div
      (hj.comp (continuous_snd.add (hj.comp continuous_fst))) (fun _ ↦ jBracket_ne_zero _)
  have hjm : Continuous (fun p : ℝ × ℝ ↦ (p.2 - jBracket p.1) / jBracket (p.2 - jBracket p.1)) :=
    (continuous_snd.sub (hj.comp continuous_fst)).div
      (hj.comp (continuous_snd.sub (hj.comp continuous_fst))) (fun _ ↦ jBracket_ne_zero _)
  exact ⟨(hv.mul hjx.continuousOn).mul hjp.continuousOn,
    (hv.mul hjx.continuousOn).mul hjm.continuousOn⟩

private lemma continuousOn_charKernelMul_and_derivX {a b T : ℝ} {v vx : ℝ → ℝ → ℝ}
    (hv : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T))
    (hvx : ContinuousOn (Function.uncurry vx) (Set.univ ×ˢ Set.Icc 0 T)) :
    ContinuousOn (Function.uncurry (charKernelMul a b v)) (Set.univ ×ˢ Set.Icc 0 T) ∧
      ContinuousOn (Function.uncurry (charKernelMulDerivX a b v vx))
        (Set.univ ×ˢ Set.Icc 0 T) := by
  obtain ⟨hw2, hw3⟩ := continuousOn_duhamelWeightMul hv
  have hk0 : Continuous (Function.uncurry (charKernel a b)) :=
    (contDiff_charKernel a b (n := 0)).continuous
  have hk1 : Continuous (Function.uncurry (charKernel (a + 1) b)) :=
    (contDiff_charKernel (a + 1) b (n := 0)).continuous
  have hk2 : Continuous (Function.uncurry (charKernel a (b + 1))) :=
    (contDiff_charKernel a (b + 1) (n := 0)).continuous
  exact ⟨hv.mul hk0.continuousOn, ((hvx.mul hk0.continuousOn).sub
    ((continuousOn_const.mul hw2).mul hk1.continuousOn)).add
    ((continuousOn_const.mul hw3).mul hk2.continuousOn)⟩

private lemma hasDerivAt_charKernelMul {a b : ℝ} {v vx : ℝ → ℝ → ℝ}
    {y s : ℝ} (hd : HasDerivAt (fun z ↦ v z s) (vx y s) y) :
    HasDerivAt (fun z ↦ charKernelMul a b v z s) (charKernelMulDerivX a b v vx y s) y := by
  refine (hd.mul (hasDerivAt_charKernel_fst a b y s)).congr_deriv ?_
  simp only [charKernelMulDerivX, duhamelWeightPlus, duhamelWeightMinus]
  ring

private lemma integral_charKernelMulDerivX_comp {a b T : ℝ} {v vx : ℝ → ℝ → ℝ}
    (hv : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T))
    (hvx : ContinuousOn (Function.uncurry vx) (Set.univ ×ˢ Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc 0 t)) :
    (∫ s in (0 : ℝ)..t, charKernelMulDerivX a b v vx (g s) s) =
      (∫ s in (0 : ℝ)..t, vx (g s) s * charKernel a b (g s) s) -
        (1 + a) * (∫ s in (0 : ℝ)..t,
          duhamelWeightPlus v (g s) s * charKernel (a + 1) b (g s) s) +
        (1 + b) * (∫ s in (0 : ℝ)..t,
          duhamelWeightMinus v (g s) s * charKernel a (b + 1) (g s) s) := by
  obtain ⟨hw2, hw3⟩ := continuousOn_duhamelWeightMul hv
  have int_comp : ∀ (u : ℝ → ℝ → ℝ) (c₁ c₂ : ℝ),
      ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 T) →
      IntervalIntegrable (fun s ↦ u (g s) s * charKernel c₁ c₂ (g s) s) volume 0 t := by
    intro u c₁ c₂ hu
    have hk : Continuous (Function.uncurry (charKernel c₁ c₂)) :=
      (contDiff_charKernel c₁ c₂ (n := 0)).continuous
    exact ((hu.mul hk.continuousOn).comp (hg.prodMk continuousOn_id)
      fun _ hs ↦ ⟨Set.mem_univ _, ⟨hs.1, hs.2.trans ht.2⟩⟩).intervalIntegrable_of_Icc ht.1
  have h1 := int_comp vx a b hvx
  have h2 := int_comp (duhamelWeightPlus v) (a + 1) b hw2
  have h3 := int_comp (duhamelWeightMinus v) a (b + 1) hw3
  have hfn : (fun s ↦ charKernelMulDerivX a b v vx (g s) s) =
      fun s ↦ vx (g s) s * charKernel a b (g s) s -
        (1 + a) * (duhamelWeightPlus v (g s) s * charKernel (a + 1) b (g s) s) +
        (1 + b) * (duhamelWeightMinus v (g s) s * charKernel a (b + 1) (g s) s) := by
    ext s
    simp only [charKernelMulDerivX]
    ring
  rw [hfn, intervalIntegral.integral_add (h1.sub (h2.const_mul (1 + a))) (h3.const_mul (1 + b)),
    intervalIntegral.integral_sub h1 (h2.const_mul (1 + a)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private lemma ray_charKernelMulDerivX_eq {a b T : ℝ} {v vx : ℝ → ℝ → ℝ}
    (hv : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T))
    (hvx : ContinuousOn (Function.uncurry vx) (Set.univ ×ˢ Set.Icc 0 T))
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (2⁻¹ * (∫ s in (0 : ℝ)..t, charKernelMulDerivX a b v vx (x + t - s) s) +
      2⁻¹ * (∫ s in (0 : ℝ)..t, charKernelMulDerivX a b v vx (x - t + s) s) =
        duhamelDtOp a b vx x t -
          (1 + a) * duhamelDtOp (a + 1) b (duhamelWeightPlus v) x t +
          (1 + b) * duhamelDtOp a (b + 1) (duhamelWeightMinus v) x t) ∧
    (2⁻¹ * (∫ s in (0 : ℝ)..t, charKernelMulDerivX a b v vx (x + t - s) s) -
      2⁻¹ * (∫ s in (0 : ℝ)..t, charKernelMulDerivX a b v vx (x - t + s) s) =
        duhamelDxOp a b vx x t -
          (1 + a) * duhamelDxOp (a + 1) b (duhamelWeightPlus v) x t +
          (1 + b) * duhamelDxOp a (b + 1) (duhamelWeightMinus v) x t) := by
  have hp := integral_charKernelMulDerivX_comp (a := a) (b := b) hv hvx ht
    (fun s ↦ x + t - s) (continuousOn_const.sub continuousOn_id)
  have hm := integral_charKernelMulDerivX_comp (a := a) (b := b) hv hvx ht
    (fun s ↦ x - t + s) (continuousOn_const.add continuousOn_id)
  constructor
  · rw [hp, hm, duhamelDtOp_def, duhamelDtOp_def, duhamelDtOp_def]
    ring
  · rw [hp, hm, duhamelDxOp_def, duhamelDxOp_def, duhamelDxOp_def]
    ring

private lemma hasDerivAt_charKernelMul_rays {a b T : ℝ} {v vx : ℝ → ℝ → ℝ}
    (hv : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T))
    (hvx : ContinuousOn (Function.uncurry vx) (Set.univ ×ˢ Set.Icc 0 T))
    (hderiv : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun z ↦ v z s) (vx y s) y)
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (fun y ↦ 2⁻¹ * ∫ s in (0 : ℝ)..t, charKernelMul a b v (y + t - s) s)
        (2⁻¹ * ∫ s in (0 : ℝ)..t, charKernelMulDerivX a b v vx (x + t - s) s) x ∧
      HasDerivAt (fun y ↦ 2⁻¹ * ∫ s in (0 : ℝ)..t, charKernelMul a b v (y - t + s) s)
        (2⁻¹ * ∫ s in (0 : ℝ)..t, charKernelMulDerivX a b v vx (x - t + s) s) x := by
  obtain ⟨hH, hHy⟩ := continuousOn_charKernelMul_and_derivX (a := a) (b := b) hv hvx
  have hd : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T,
      HasDerivAt (fun z ↦ charKernelMul a b v z s) (charKernelMulDerivX a b v vx y s) y :=
    fun y s hs ↦ hasDerivAt_charKernelMul (hderiv y s hs)
  have hp := (hasDerivAt_charRay_shift hH hHy hd x ht (fun s ↦ t - s)
    (continuousOn_const.sub continuousOn_id)).const_mul 2⁻¹
  have hm := (hasDerivAt_charRay_shift hH hHy hd x ht (fun s ↦ s - t)
    (continuousOn_id.sub continuousOn_const)).const_mul 2⁻¹
  refine ⟨hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_) |>.congr_deriv ?_,
    hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_) |>.congr_deriv ?_⟩
  · simp only [add_sub_assoc]
  · simp only [add_sub_assoc]
  · congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ by ring_nf
  · congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ by ring_nf

private lemma hasDerivWithinAt_charKernelMul_rays_time {a b T : ℝ} (hT : 0 < T) {v vx : ℝ → ℝ → ℝ}
    (hv : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T))
    (hvx : ContinuousOn (Function.uncurry vx) (Set.univ ×ˢ Set.Icc 0 T))
    (hderiv : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun z ↦ v z s) (vx y s) y)
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun r ↦ 2⁻¹ * ∫ s in (0 : ℝ)..r, charKernelMul a b v (x + r - s) s)
        (2⁻¹ * (charKernelMul a b v x t +
          ∫ s in (0 : ℝ)..t, charKernelMulDerivX a b v vx (x + t - s) s)) (Set.Icc 0 T) t ∧
      HasDerivWithinAt (fun r ↦ 2⁻¹ * ∫ s in (0 : ℝ)..r, charKernelMul a b v (x - r + s) s)
        (2⁻¹ * (charKernelMul a b v x t -
          ∫ s in (0 : ℝ)..t, charKernelMulDerivX a b v vx (x - t + s) s)) (Set.Icc 0 T) t := by
  obtain ⟨hH, hHy⟩ := continuousOn_charKernelMul_and_derivX (a := a) (b := b) hv hvx
  have hd : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T,
      HasDerivAt (fun z ↦ charKernelMul a b v z s) (charKernelMulDerivX a b v vx y s) y :=
    fun y s hs ↦ hasDerivAt_charKernelMul (hderiv y s hs)
  have hp := (hasDerivWithinAt_charRay_linear_time hT 1 hH hHy hd x ht).const_mul 2⁻¹
  have hm := (hasDerivWithinAt_charRay_linear_time hT (-1) hH hHy hd x ht).const_mul 2⁻¹
  refine ⟨by simpa [sub_eq_add_neg, add_assoc] using hp,
    (hm.congr (fun r _ ↦ ?_) ?_).congr_deriv ?_⟩
  · congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ by ring_nf
  · congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ by ring_nf
  · have h3 : (∫ s in (0 : ℝ)..t, charKernelMulDerivX a b v vx (x + -1 * (t - s)) s) =
        ∫ s in (0 : ℝ)..t, charKernelMulDerivX a b v vx (x - t + s) s :=
      intervalIntegral.integral_congr fun s _ ↦ by ring_nf
    rw [h3]
    ring

/-- Spatial derivative of `duhamelDtOp a b v` for a spatially differentiable family `v`. -/
theorem hasDerivAt_duhamelDtOp_space {a b T : ℝ} {v vx : ℝ → ℝ → ℝ}
    (hv : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T))
    (hvx : ContinuousOn (Function.uncurry vx) (Set.univ ×ˢ Set.Icc 0 T))
    (hderiv : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun z ↦ v z s) (vx y s) y)
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (fun y ↦ duhamelDtOp a b v y t)
      (duhamelDtOp a b vx x t -
        (1 + a) * duhamelDtOp (a + 1) b
          (fun y s ↦ v y s * (y / jBracket y) *
            ((s + jBracket y) / jBracket (s + jBracket y))) x t +
        (1 + b) * duhamelDtOp a (b + 1)
          (fun y s ↦ v y s * (y / jBracket y) *
            ((s - jBracket y) / jBracket (s - jBracket y))) x t)
      x := by
  obtain ⟨hp, hm⟩ := hasDerivAt_charKernelMul_rays (a := a) (b := b) hv hvx hderiv x ht
  exact ((hp.add hm).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ (duhamelDtOp_def a b v y t).symm)).congr_deriv
    (ray_charKernelMulDerivX_eq hv hvx x ht).1

/-- Spatial derivative of `duhamelDxOp a b v` for a spatially differentiable family `v`. -/
theorem hasDerivAt_duhamelDxOp_space {a b T : ℝ} {v vx : ℝ → ℝ → ℝ}
    (hv : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T))
    (hvx : ContinuousOn (Function.uncurry vx) (Set.univ ×ˢ Set.Icc 0 T))
    (hderiv : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun z ↦ v z s) (vx y s) y)
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (fun y ↦ duhamelDxOp a b v y t)
      (duhamelDxOp a b vx x t -
        (1 + a) * duhamelDxOp (a + 1) b
          (fun y s ↦ v y s * (y / jBracket y) *
            ((s + jBracket y) / jBracket (s + jBracket y))) x t +
        (1 + b) * duhamelDxOp a (b + 1)
          (fun y s ↦ v y s * (y / jBracket y) *
            ((s - jBracket y) / jBracket (s - jBracket y))) x t)
      x := by
  obtain ⟨hp, hm⟩ := hasDerivAt_charKernelMul_rays (a := a) (b := b) hv hvx hderiv x ht
  exact ((hp.sub hm).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ (duhamelDxOp_def a b v y t).symm)).congr_deriv
    (ray_charKernelMulDerivX_eq hv hvx x ht).2

/-- Temporal derivative within `[0, T]` of `duhamelDtOp a b v` for a spatially differentiable
family `v`. -/
theorem hasDerivWithinAt_duhamelDtOp_time {a b T : ℝ} (hT : 0 < T) {v vx : ℝ → ℝ → ℝ}
    (hv : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T))
    (hvx : ContinuousOn (Function.uncurry vx) (Set.univ ×ˢ Set.Icc 0 T))
    (hderiv : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun z ↦ v z s) (vx y s) y)
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun r ↦ duhamelDtOp a b v x r)
      (v x t * charKernel a b x t + duhamelDxOp a b vx x t -
        (1 + a) * duhamelDxOp (a + 1) b
          (fun y s ↦ v y s * (y / jBracket y) *
            ((s + jBracket y) / jBracket (s + jBracket y))) x t +
        (1 + b) * duhamelDxOp a (b + 1)
          (fun y s ↦ v y s * (y / jBracket y) *
            ((s - jBracket y) / jBracket (s - jBracket y))) x t)
      (Set.Icc 0 T) t := by
  obtain ⟨hp, hm⟩ :=
    hasDerivWithinAt_charKernelMul_rays_time hT (a := a) (b := b) hv hvx hderiv x ht
  refine ((hp.add hm).congr (fun r _ ↦ (duhamelDtOp_def a b v x r).symm)
    (duhamelDtOp_def a b v x t).symm).congr_deriv ?_
  have h1 : 2⁻¹ * (charKernelMul a b v x t +
      ∫ s in (0 : ℝ)..t, charKernelMulDerivX a b v vx (x + t - s) s) +
      2⁻¹ * (charKernelMul a b v x t -
        ∫ s in (0 : ℝ)..t, charKernelMulDerivX a b v vx (x - t + s) s) =
      v x t * charKernel a b x t +
        (2⁻¹ * (∫ s in (0 : ℝ)..t, charKernelMulDerivX a b v vx (x + t - s) s) -
          2⁻¹ * (∫ s in (0 : ℝ)..t, charKernelMulDerivX a b v vx (x - t + s) s)) := by
    simp only [charKernelMul]
    ring
  have hwp : duhamelWeightPlus v = fun y s ↦
      v y s * (y / jBracket y) * ((s + jBracket y) / jBracket (s + jBracket y)) := rfl
  have hwm : duhamelWeightMinus v = fun y s ↦
      v y s * (y / jBracket y) * ((s - jBracket y) / jBracket (s - jBracket y)) := rfl
  rw [h1, (ray_charKernelMulDerivX_eq hv hvx x ht).2, hwp, hwm]
  linarith

/-- Temporal derivative within `[0, T]` of `duhamelDxOp a b v` for a spatially differentiable
family `v`. -/
theorem hasDerivWithinAt_duhamelDxOp_time {a b T : ℝ} (hT : 0 < T) {v vx : ℝ → ℝ → ℝ}
    (hv : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T))
    (hvx : ContinuousOn (Function.uncurry vx) (Set.univ ×ˢ Set.Icc 0 T))
    (hderiv : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun z ↦ v z s) (vx y s) y)
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun r ↦ duhamelDxOp a b v x r)
      (duhamelDtOp a b vx x t -
        (1 + a) * duhamelDtOp (a + 1) b
          (fun y s ↦ v y s * (y / jBracket y) *
            ((s + jBracket y) / jBracket (s + jBracket y))) x t +
        (1 + b) * duhamelDtOp a (b + 1)
          (fun y s ↦ v y s * (y / jBracket y) *
            ((s - jBracket y) / jBracket (s - jBracket y))) x t)
      (Set.Icc 0 T) t := by
  obtain ⟨hp, hm⟩ :=
    hasDerivWithinAt_charKernelMul_rays_time hT (a := a) (b := b) hv hvx hderiv x ht
  refine ((hp.sub hm).congr (fun r _ ↦ (duhamelDxOp_def a b v x r).symm)
    (duhamelDxOp_def a b v x t).symm).congr_deriv ?_
  have h1 : 2⁻¹ * (charKernelMul a b v x t +
      ∫ s in (0 : ℝ)..t, charKernelMulDerivX a b v vx (x + t - s) s) -
      2⁻¹ * (charKernelMul a b v x t -
        ∫ s in (0 : ℝ)..t, charKernelMulDerivX a b v vx (x - t + s) s) =
      2⁻¹ * (∫ s in (0 : ℝ)..t, charKernelMulDerivX a b v vx (x + t - s) s) +
        2⁻¹ * (∫ s in (0 : ℝ)..t, charKernelMulDerivX a b v vx (x - t + s) s) := by
    ring
  have hwp : duhamelWeightPlus v = fun y s ↦
      v y s * (y / jBracket y) * ((s + jBracket y) / jBracket (s + jBracket y)) := rfl
  have hwm : duhamelWeightMinus v = fun y s ↦
      v y s * (y / jBracket y) * ((s - jBracket y) / jBracket (s - jBracket y)) := rfl
  rw [h1, (ray_charKernelMulDerivX_eq hv hvx x ht).1, hwp, hwm]

end FirstOrderDifferentiation

end Papers.arxiv_2211_12295

end
