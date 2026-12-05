module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruce Pell, Samantha Brozak, Tin Phan,
   Fuqing Wu, Yang Kuang, "The emergence of a virus variant: dynamics of a competition model
   with cross-immunity time-delay validated by wastewater surveillance data for COVID-19",
   arXiv:2209.07563 (v1), https://arxiv.org/abs/2209.07563v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07563.Defs

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Two-Dimensional Transient Competition Model: Well-Posedness, Equilibria, and Global Stability

Complete dynamical analysis of the two-dimensional transient competition system in Section 3 of
Pell, Brozak, Phan, Wu, and Kuang (`arXiv:2209.07563v1`) under standard Lean axioms: smoothness,
positivity/nonnegativity invariance, and global forward well-posedness on `[0, ∞)^2`; boundedness
for `1 < \tilde{R}_1 / \tilde{R}_2` and `I₂` blow-up for `\tilde{R}_1 / \tilde{R}_2 < 1`;
existence, uniqueness, Hurwitz local stability, and Chetaev saddle instability of $U_c$ and $U_1$;
global asymptotic stability of $U_c$ and $U_1$; the transient bifurcation curve; and concrete
regime witnesses.

## Main declarations

* Well-posedness & positivity: `hasFDerivAt_transientField`, `contDiff_transientField`,
  `transientField_local_nonneg`, `transientField_local_pos`, `transientField_fst_ge_mul_exp`,
  `isPositivelyInvariant_transientField_Ioi`, `isPositivelyInvariant_transientField_Ici`,
  `transientField_global_pos_of_fst_pos`, `existsUnique_globalForwardODESol_transientField`.
* Boundedness & blow-up: `transient_damping_pos_of_reprod_ratio_gt_one`,
  `transientField_sum_le_exp_of_reprod_ratio_gt_one`,
  `transientField_isBounded_of_reprod_ratio_gt_one`,
  `transientField_fst_ge_exp_of_reprod_ratio_lt_one`,
  `transientField_fst_unbounded_of_reprod_ratio_lt_one`.
* Equilibria & local stability: `transientField_transientCoexistenceEq_eq_zero`,
  `transientCoexistenceEq_mem_pos_iff`, `eq_transientCoexistenceEq_of_mem_pos`,
  `transientJacobian_transientCoexistenceEq_trace`, `transientJacobian_transientCoexistenceEq_det`,
  `isLocallyAsymptoticallyStable_transientCoexistenceEq`,
  `transientField_transientBoundaryEq_eq_zero`, `isLocallyAsymptoticallyStable_transientBoundaryEq`,
  `not_isLyapunovStable_transientBoundaryEq`.
* Global stability & bifurcation: `transientField_swap_eq_limitingPlanarField`,
  `tendsto_transientCoexistenceEq`, `isGloballyAsymptoticallyStableIn_transientCoexistenceEq`,
  `transientBoundaryGas_iff_margin_neg`,
  `isGloballyAsymptoticallyStableIn_transientBoundaryEq_of_margin_neg`,
  `isGloballyAsymptoticallyStableIn_transientBoundaryEq`,
  `transientCoexistenceMargin_pos_iff_bifurcationCurve`,
  `transientCoexistenceMargin_neg_iff_bifurcationCurve`,
  `transientCoexistenceMargin_eq_zero_iff_bifurcationCurve`, `transientModel_regime_witnesses`.

## Source correspondence

* `Draft6.tex` (`arXiv:2209.07563v1`), Section 3
  (`\label{sec:tran_model}`, L717–1002): `\label{th: positivity 2D}` (L733–773),
  `\label{prop: trans bounded}` / `\label{th: boundedness 2D}` (L774–788),
  `\label{thm: I2 unbounded}` (L789–803), `\label{th: Uc LAS}` (L821–845),
  `\label{th: U1 LAS}` (L846–874), `\label{thm: global stability Uc}` (L895–930),
  `\label{thm:U1gas}` (L934–973), `\label{eqn: bif curve trans}` (L983–987), Figure 5 (L975–980).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_07563

open Filter Matrix Metric ODE Set Topology
open scoped ContDiff

variable {d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ : ℝ}

/-! ### 1. Smoothness, Linearization, Positivity, and Global Well-Posedness -/

private lemma hasDerivAt_fst {p : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (hp : HasDerivAt p v t) :
    HasDerivAt (fun r ↦ (p r).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hp
private lemma hasDerivAt_snd {p : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (hp : HasDerivAt p v t) :
    HasDerivAt (fun r ↦ (p r).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hp
private lemma hasDerivWithinAt_fst {p : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (hp : HasDerivWithinAt p v s t) : HasDerivWithinAt (fun r ↦ (p r).1) v.1 s t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hp
private lemma hasDerivWithinAt_snd {p : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (hp : HasDerivWithinAt p v s t) : HasDerivWithinAt (fun r ↦ (p r).2) v.2 s t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hp

/-- Exact Fréchet derivative of `transientField` at `p = (I₂, Rₗ)` via `transientJacobian`. -/
theorem hasFDerivAt_transientField (d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀)
      (ODE.prodMatrixCLM (transientJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ p)) p := by
  have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
  have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
  rw [funext (transientField_def d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀), ODE.prodMatrixCLM_def]
  convert ((((h1.const_mul (β₂ * quasiSteadyS β₁ γ₁ d₁)).add ((h2.const_mul β₂).mul h1)).sub
    (h1.const_mul γ₂)).sub (h1.const_mul d₂)).prodMk
    (((hasFDerivAt_const (γ₁ * i₁₀) p).sub ((h2.const_mul β₂).mul h1)).sub (h2.const_mul d)) using 1
  · ext q <;> rfl
  · exact ContinuousLinearMap.ext fun v ↦ Prod.ext (by simp [transientJacobian_apply]; ring)
      (by simp [transientJacobian_apply]; ring)

/-- The transient planar vector field `transientField` is smooth of arbitrary order on `ℝ × ℝ`. -/
theorem contDiff_transientField (d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀) := by
  rw [funext (transientField_def d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀)]; fun_prop

private lemma locallyLipschitzOn_transientField (d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ : ℝ) :
    LocallyLipschitzOn univ (transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀) := fun _ _ ↦
  let ⟨K, U, hU, hK⟩ :=
    (contDiff_transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ (n := 1)).contDiffAt.exists_lipschitzOnWith
  ⟨K, U, nhdsWithin_le_nhds hU, hK⟩

private lemma transientField_fst_eq_mul_exp {T : ℝ} {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)}
    (hp : IsLocalForwardODESol (transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀) Ω p₀ T p)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (p t).1 = Real.exp (∫ u in (0 : ℝ)..t,
      (β₂ * quasiSteadyS β₁ γ₁ d₁ + β₂ * (p u).2 - γ₂ - d₂)) * p₀.1 := by
  let g : ℝ → ℝ := fun u ↦ β₂ * quasiSteadyS β₁ γ₁ d₁ + β₂ * (p u).2 - γ₂ - d₂
  have hg : ContinuousOn g (Icc 0 T) := ((continuousOn_const.add (continuousOn_const.mul
    (continuous_snd.comp_continuousOn hp.continuousOn))).sub continuousOn_const).sub
    continuousOn_const
  have hd' : ∀ u ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ (p s).1) (g u • (p u).1) (Icc 0 T) u :=
    fun _ hu ↦ (hasDerivWithinAt_fst (hp.hasDerivWithinAt hu)).congr_deriv (by simp [g]; ring)
  simpa only [hp.apply_zero, smul_eq_mul] using
    TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Icc hg hd'
      ⟨le_rfl, hp.nonneg⟩ ht

/-- Local forward trajectories of `transientField` starting in `[0, ∞)^2` remain in `[0, ∞)^2` on
`[0, T]` and satisfy `0 < Rₗ(t)` for all `t ∈ (0, T]`. -/
theorem transientField_local_nonneg {T : ℝ} {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ} (hd : 0 < d)
    (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hi₁₀ : 0 < i₁₀)
    (hp : IsLocalForwardODESol (transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀) univ p₀ T p)
    (hp₀ : p₀ ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :
    (∀ t ∈ Icc 0 T, p t ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ∧ (∀ t ∈ Ioc 0 T, 0 < (p t).2) := by
  have hx_nn : ∀ t ∈ Icc 0 T, 0 ≤ (p t).1 := fun t ht ↦ by
    rw [transientField_fst_eq_mul_exp hp ht]; exact mul_nonneg (Real.exp_pos _).le hp₀.1
  let g' : ℝ → ℝ := fun u ↦ β₂ * (p (projIcc 0 T hp.nonneg u)).1 + d
  have hg' : Continuous g' := (continuous_const.mul ((continuous_fst.comp_continuousOn
    hp.continuousOn).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    fun _ ↦ Subtype.mem _)).add continuous_const
  let G : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, g' u
  have hG_cont : Continuous G :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hg'.intervalIntegrable _ _) 0
  have hG_nn : ∀ s ≥ 0, 0 ≤ G s := fun s hs ↦ intervalIntegral.integral_nonneg hs fun u _ ↦
    add_nonneg (mul_nonneg hβ₂.le (hx_nn _ (Subtype.mem _))) hd.le
  have hy_int : ∀ t ∈ Icc 0 T, p₀.2 + γ₁ * i₁₀ * t ≤ Real.exp (G t) * (p t).2 := fun t ht ↦ by
    have hV := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
      (V := fun s ↦ γ₁ * i₁₀ * s - Real.exp (G s) * (p s).2)
      (V' := fun s ↦ γ₁ * i₁₀ * (1 - Real.exp (G s))) (a := 0) (b := T) (lam := 0)
      ((continuousOn_const.mul continuousOn_id).sub ((Real.continuous_exp.comp
        hG_cont).continuousOn.mul (continuous_snd.comp_continuousOn hp.continuousOn)))
      (fun s hs ↦ by
        have hG_d := ((hg'.integral_hasStrictDerivAt 0 s).hasDerivAt).hasDerivWithinAt (s := Ici s)
        have hgs : g' s = β₂ * (p s).1 + d := by
          simp only [g', projIcc_of_mem hp.nonneg (Ico_subset_Icc_self hs)]
        refine ((((hasDerivAt_id s).const_mul (γ₁ * i₁₀)).hasDerivWithinAt).sub
          (hG_d.exp.mul (hasDerivWithinAt_snd (hp.hasDerivWithinAt_Ici hs)))).congr_deriv ?_
        rw [hgs, transientField_snd]; ring)
      (fun s hs ↦ by
        simp only [zero_mul, neg_zero]
        nlinarith [Real.one_le_exp (hG_nn s hs.1), mul_pos hγ₁ hi₁₀]) ht
    simp only [G, intervalIntegral.integral_same, Real.exp_zero, one_mul, neg_zero, mul_zero,
      zero_mul, zero_sub, hp.apply_zero] at hV; linarith
  exact ⟨fun t ht ↦ ⟨hx_nn t ht, nonneg_of_mul_nonneg_right
    ((add_nonneg hp₀.2 (mul_nonneg (mul_pos hγ₁ hi₁₀).le ht.1)).trans (hy_int t ht))
    (Real.exp_pos _)⟩, fun t ht ↦ pos_of_mul_pos_right
    ((add_pos_of_nonneg_of_pos hp₀.2 (mul_pos (mul_pos hγ₁ hi₁₀) ht.1)).trans_le
      (hy_int t (Ioc_subset_Icc_self ht))) (Real.exp_pos _).le⟩

/-- Local strict positivity preservation on `[0, T]` for trajectories starting in `(0, ∞)^2`. -/
theorem transientField_local_pos {T : ℝ} {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ} (hd : 0 < d) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hi₁₀ : 0 < i₁₀)
    (hp : IsLocalForwardODESol (transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀) univ p₀ T p)
    (hp₀ : p₀ ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :
    ∀ t ∈ Icc 0 T, p t ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
  have hnn := transientField_local_nonneg hd hβ₂ hγ₁ hi₁₀ hp ⟨hp₀.1.le, hp₀.2.le⟩
  exact fun t ht ↦
    ⟨by rw [transientField_fst_eq_mul_exp hp ht]; exact mul_pos (Real.exp_pos _) hp₀.1,
     ht.1.eq_or_lt.elim (fun h0 ↦ by simpa [← h0, hp.apply_zero] using hp₀.2)
       fun hpos ↦ hnn.2 t ⟨hpos, ht.2⟩⟩

/-- Exponential lower bound `p₀.1 * exp (-(γ₂ + d₂) * t) ≤ (p t).1` on nonnegative trajectories. -/
theorem transientField_fst_ge_mul_exp {T : ℝ} {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ} (hd : 0 < d)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hd₁ : 0 < d₁) (hi₁₀ : 0 < i₁₀)
    (hp : IsLocalForwardODESol (transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀) univ p₀ T p)
    (hp₀ : p₀ ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    p₀.1 * Real.exp (-(γ₂ + d₂) * t) ≤ (p t).1 := by
  have hnn := (transientField_local_nonneg hd hβ₂ hγ₁ hi₁₀ hp hp₀).1
  have hsm : 0 < β₂ * quasiSteadyS β₁ γ₁ d₁ := by rw [quasiSteadyS_apply]; positivity
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun s ↦ -(p s).1)
    (V' := fun s ↦ -(transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ (p s)).1) (a := 0) (b := T)
    (lam := γ₂ + d₂) (continuous_fst.comp_continuousOn hp.continuousOn).neg
    (fun _ hs ↦ (hasDerivWithinAt_fst (hp.hasDerivWithinAt_Ici hs)).neg)
    (fun s hs ↦ by
      have hs_nn := hnn s (Ico_subset_Icc_self hs); rw [transientField_fst]
      nlinarith [mul_nonneg hsm.le hs_nn.1, mul_nonneg (mul_nonneg hβ₂.le hs_nn.2) hs_nn.1]) ht
  rw [hp.apply_zero, sub_zero, ← neg_mul] at hle; linarith

/-- The open positive quadrant `(0, ∞)^2` is positively invariant under `transientField`. -/
theorem isPositivelyInvariant_transientField_Ioi (hd : 0 < d) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁)
    (hi₁₀ : 0 < i₁₀) :
    ODE.IsPositivelyInvariant (transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀)
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
  fun _ hp hp₀ t ht ↦
    transientField_local_pos hd hβ₂ hγ₁ hi₁₀ (hp.restrict_Icc ht) hp₀ t ⟨ht, le_rfl⟩

/-- The closed nonnegative quadrant `[0, ∞)^2` is positively invariant under `transientField`. -/
theorem isPositivelyInvariant_transientField_Ici (hd : 0 < d) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁)
    (hi₁₀ : 0 < i₁₀) :
    ODE.IsPositivelyInvariant (transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀)
      (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :=
  fun _ hp hp₀ t ht ↦
    (transientField_local_nonneg hd hβ₂ hγ₁ hi₁₀ (hp.restrict_Icc ht) hp₀).1 t ⟨ht, le_rfl⟩

/-- Along any global trajectory with `0 < (p 0).1` and `0 ≤ (p 0).2`, `I₂(t) > 0` for `t ≥ 0` and
`Rₗ(t) > 0` for `t > 0`. -/
theorem transientField_global_pos_of_fst_pos {p : ℝ → ℝ × ℝ} (hd : 0 < d) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hi₁₀ : 0 < i₁₀)
    (hp : IsGlobalForwardODESol (transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀) univ (p 0) p)
    (hx₀ : 0 < (p 0).1) (hy₀ : 0 ≤ (p 0).2) :
    (∀ t ≥ 0, 0 < (p t).1) ∧ (∀ t > 0, 0 < (p t).2) :=
  ⟨fun t ht ↦ by
    rw [transientField_fst_eq_mul_exp (hp.restrict_Icc ht) ⟨ht, le_rfl⟩]
    exact mul_pos (Real.exp_pos _) hx₀,
   fun t ht ↦ (transientField_local_nonneg hd hβ₂ hγ₁ hi₁₀ (hp.restrict_Icc ht.le)
    ⟨hx₀.le, hy₀⟩).2 t ⟨ht, le_rfl⟩⟩

private lemma transientField_snd_le_affine_Ico {T : ℝ} {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ} (hd : 0 < d)
    (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hi₁₀ : 0 < i₁₀)
    (hp : IsForwardODESolIco (transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀) univ p₀ T p)
    (hp₀ : p₀ ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    (p t).2 ≤ p₀.2 * Real.exp (-d * t) + (γ₁ * i₁₀ / d) * (1 - Real.exp (-d * t)) ∧
      (p t).2 ≤ max p₀.2 (γ₁ * i₁₀ / d) := by
  have hnn : ∀ s ∈ Ico 0 T, p s ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := fun s hs ↦
    (transientField_local_nonneg hd hβ₂ hγ₁ hi₁₀ (hp.restrict_Icc hs.1 hs.2) hp₀).1 s ⟨hs.1, le_rfl⟩
  have haff := ODE.le_affine_exp_of_hasDerivWithinAt_le_Ico_zero (c := γ₁ * i₁₀) hd
    (show ContinuousOn (fun s ↦ (p s).2) (Ico 0 T) from
      continuous_snd.comp_continuousOn hp.continuousOn)
    (fun _ hs ↦ hasDerivWithinAt_snd (hp.hasDerivWithinAt_Ici hs))
    (fun s hs ↦ by
      have hs_nn := hnn s hs
      rw [transientField_snd]; nlinarith [mul_nonneg (mul_nonneg hβ₂.le hs_nn.2) hs_nn.1]) ht
  rw [hp.apply_zero] at haff; refine ⟨haff, haff.trans ?_⟩
  have he1 : Real.exp (-d * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
  nlinarith [Real.exp_pos (-d * t), le_max_left p₀.2 (γ₁ * i₁₀ / d),
    le_max_right p₀.2 (γ₁ * i₁₀ / d)]

/-- Unconditional global forward existence and uniqueness on `[0, ∞)^2`: every `p₀ ∈ [0, ∞)^2`
admits a global forward solution in `[0, ∞)^2`, unique on `[0, ∞)` among solutions in `ℝ × ℝ`. -/
theorem existsUnique_globalForwardODESol_transientField {p₀ : ℝ × ℝ} (hd : 0 < d) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hi₁₀ : 0 < i₁₀) (hp₀ : p₀ ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :
    ∃ p : ℝ → ℝ × ℝ,
      IsGlobalForwardODESol (transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀)
        (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) p₀ p ∧
      ∀ q : ℝ → ℝ × ℝ,
        IsGlobalForwardODESol (transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀) univ p₀ q →
        EqOn q p (Ici 0) := by
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ
    (locallyLipschitzOn_transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀) (mem_univ p₀) with
    ⟨p, hp, huniq⟩ | ⟨T_max, _, p, _, hp, _, hexit⟩
  · exact ⟨p, ⟨hp.apply_zero, fun t ht ↦ (transientField_local_nonneg hd hβ₂ hγ₁ hi₁₀
      (hp.restrict_Icc ht) hp₀).1 t ⟨ht, le_rfl⟩, hp.2.2⟩, huniq⟩
  · let M₂ : ℝ := max p₀.2 (γ₁ * i₁₀ / d)
    let C₁ : ℝ := max 0 (β₂ * quasiSteadyS β₁ γ₁ d₁ + β₂ * M₂ - γ₂ - d₂)
    obtain ⟨t₀, ht₀, hout⟩ := hexit (Icc 0 (p₀.1 * Real.exp (C₁ * T_max)) ×ˢ Icc 0 M₂)
      (isCompact_Icc.prod isCompact_Icc) (subset_univ _)
    refine False.elim (hout t₀ ⟨le_rfl, ht₀.2⟩ ?_)
    have hloc := hp.restrict_Icc ht₀.1 ht₀.2
    have hnn := (transientField_local_nonneg hd hβ₂ hγ₁ hi₁₀ hloc hp₀).1
    have hy_bd : ∀ s ∈ Ico 0 T_max, (p s).2 ≤ M₂ := fun s hs ↦
      (transientField_snd_le_affine_Ico hd hβ₂ hγ₁ hi₁₀ hp hp₀ hs).2
    have hx_le := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun s ↦ (p s).1)
      (V' := fun s ↦ (transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ (p s)).1) (a := 0) (b := t₀)
      (lam := -C₁) (continuous_fst.comp_continuousOn hloc.continuousOn)
      (fun _ hs ↦ hasDerivWithinAt_fst (hloc.hasDerivWithinAt_Ici hs))
      (fun s hs ↦ by
        have hs_nn := hnn s (Ico_subset_Icc_self hs); have hs_y := hy_bd s ⟨hs.1, hs.2.trans ht₀.2⟩
        have hC₁ : β₂ * quasiSteadyS β₁ γ₁ d₁ + β₂ * (p s).2 - γ₂ - d₂ ≤ C₁ :=
          (by nlinarith : β₂ * quasiSteadyS β₁ γ₁ d₁ + β₂ * (p s).2 - γ₂ - d₂ ≤
            β₂ * quasiSteadyS β₁ γ₁ d₁ + β₂ * M₂ - γ₂ - d₂).trans (le_max_right _ _)
        rw [transientField_fst, neg_neg]; linarith [mul_le_mul_of_nonneg_right hC₁ hs_nn.1])
      ⟨ht₀.1, le_rfl⟩
    rw [hp.apply_zero, sub_zero, neg_mul, neg_neg] at hx_le
    exact ⟨⟨(hnn t₀ ⟨ht₀.1, le_rfl⟩).1, hx_le.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht₀.2.le (le_max_left _ _))) hp₀.1)⟩,
      ⟨(hnn t₀ ⟨ht₀.1, le_rfl⟩).2, hy_bd t₀ ht₀⟩⟩

/-! ### 2. Boundedness When $\tilde{R}_1 / \tilde{R}_2 > 1$ and Unboundedness When $< 1$ -/

private lemma transient_damping_eq (β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0)
    (h₁ : d₁ + γ₁ ≠ 0) :
    γ₂ + d₂ - β₂ * quasiSteadyS β₁ γ₁ d₁ = (β₂ / transientReprodNum β₁ γ₁ d₁) *
      (transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂ - 1) := by
  rw [quasiSteadyS_apply, transientReprodNum_apply, transientReprodNum_apply]
  field_simp [hβ₁, hβ₂, h₁]; ring

/-- Positive strain-2 removal rate `0 < γ₂ + d₂ - β₂ * S_M` when `1 < \tilde{R}_1 / \tilde{R}_2`. -/
theorem transient_damping_pos_of_reprod_ratio_gt_one (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁)
    (hd₁ : 0 < d₁) (hr : 1 < transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂) :
    0 < γ₂ + d₂ - β₂ * quasiSteadyS β₁ γ₁ d₁ := by
  rw [transient_damping_eq β₁ β₂ γ₁ γ₂ d₁ d₂ hβ₁.ne' hβ₂.ne' (by positivity)]
  exact mul_pos (div_pos hβ₂ (by rw [transientReprodNum_apply]; positivity)) (sub_pos.mpr hr)

/-- Exponential upper bound and ceiling on `I₂(t) + Rₗ(t)` when `1 < \tilde{R}_1 / \tilde{R}_2`. -/
theorem transientField_sum_le_exp_of_reprod_ratio_gt_one {p : ℝ → ℝ × ℝ} (hd : 0 < d)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hd₁ : 0 < d₁) (hi₁₀ : 0 < i₁₀)
    (hr : 1 < transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂)
    (hp : IsGlobalForwardODESol (transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀) univ (p 0) p)
    (hp₀ : p 0 ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :
    let α := min (γ₂ + d₂ - β₂ * quasiSteadyS β₁ γ₁ d₁) d
    (∀ t ≥ 0, (p t).1 + (p t).2 ≤
      γ₁ * i₁₀ / α + ((p 0).1 + (p 0).2 - γ₁ * i₁₀ / α) * Real.exp (-α * t)) ∧
    (∀ t ≥ 0, (p t).1 + (p t).2 ≤ max ((p 0).1 + (p 0).2) (γ₁ * i₁₀ / α)) := by
  intro α
  have hα : 0 < α := lt_min (transient_damping_pos_of_reprod_ratio_gt_one hβ₁ hβ₂ hγ₁ hd₁ hr) hd
  have hnn := isPositivelyInvariant_transientField_Ici hd hβ₂ hγ₁ hi₁₀ p hp hp₀
  have hexp : ∀ t ≥ 0, (p t).1 + (p t).2 ≤
      γ₁ * i₁₀ / α + ((p 0).1 + (p 0).2 - γ₁ * i₁₀ / α) * Real.exp (-α * t) := fun t ht ↦ by
    have haff := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg (c := γ₁ * i₁₀) hα
      (show ContinuousOn (fun s ↦ (p s).1 + (p s).2) (Ici 0) from
        (continuous_fst.comp_continuousOn hp.continuousOn).add
          (continuous_snd.comp_continuousOn hp.continuousOn))
      (fun _ hs ↦ (hasDerivWithinAt_fst (hp.hasDerivWithinAt_Ici hs)).add
        (hasDerivWithinAt_snd (hp.hasDerivWithinAt_Ici hs)))
      (fun s hs ↦ by
        have hs_nn := hnn s hs
        have h1 := mul_le_mul_of_nonneg_right
          (min_le_left (γ₂ + d₂ - β₂ * quasiSteadyS β₁ γ₁ d₁) d) hs_nn.1
        have h2 := mul_le_mul_of_nonneg_right
          (min_le_right (γ₂ + d₂ - β₂ * quasiSteadyS β₁ γ₁ d₁) d) hs_nn.2
        rw [transientField_fst, transientField_snd]; dsimp [α]; linarith) ht
    linarith
  refine ⟨hexp, fun t ht ↦ (hexp t ht).trans ?_⟩
  have he1 : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  nlinarith [Real.exp_pos (-α * t), le_max_left ((p 0).1 + (p 0).2) (γ₁ * i₁₀ / α),
    le_max_right ((p 0).1 + (p 0).2) (γ₁ * i₁₀ / α)]

/-- Boundedness of both coordinates and `p '' [0, ∞)` when `1 < \tilde{R}_1 / \tilde{R}_2`. -/
theorem transientField_isBounded_of_reprod_ratio_gt_one {p : ℝ → ℝ × ℝ} (hd : 0 < d)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hd₁ : 0 < d₁) (hi₁₀ : 0 < i₁₀)
    (hr : 1 < transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂)
    (hp : IsGlobalForwardODESol (transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀) univ (p 0) p)
    (hp₀ : p 0 ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :
    BddAbove ((fun t ↦ (p t).1) '' Ici 0) ∧
      BddAbove ((fun t ↦ (p t).2) '' Ici 0) ∧ Bornology.IsBounded (p '' Ici 0) := by
  let B := max ((p 0).1 + (p 0).2) (γ₁ * i₁₀ / min (γ₂ + d₂ - β₂ * quasiSteadyS β₁ γ₁ d₁) d)
  have hsum : ∀ t ≥ 0, (p t).1 + (p t).2 ≤ B :=
    (transientField_sum_le_exp_of_reprod_ratio_gt_one hd hβ₁ hβ₂ hγ₁ hd₁ hi₁₀ hr hp hp₀).2
  have hnn := isPositivelyInvariant_transientField_Ici hd hβ₂ hγ₁ hi₁₀ p hp hp₀
  have hxB : ∀ t ≥ 0, (p t).1 ≤ B := fun t ht ↦ by
    linarith [hsum t ht, show 0 ≤ (p t).2 from (hnn t ht).2]
  have hyB : ∀ t ≥ 0, (p t).2 ≤ B := fun t ht ↦ by
    linarith [hsum t ht, show 0 ≤ (p t).1 from (hnn t ht).1]
  refine ⟨⟨B, by rintro _ ⟨t, ht, rfl⟩; exact hxB t ht⟩,
    ⟨B, by rintro _ ⟨t, ht, rfl⟩; exact hyB t ht⟩,
    (isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := B)).subset fun _ ⟨t, ht, hpt⟩ ↦ ?_⟩
  subst hpt; rw [mem_closedBall_zero_iff]; change max |(p t).1| |(p t).2| ≤ B
  rw [abs_of_nonneg (hnn t ht).1, abs_of_nonneg (hnn t ht).2]; exact max_le (hxB t ht) (hyB t ht)

/-- Exponential growth lower bound on `I₂(t)` when `\tilde{R}_1 / \tilde{R}_2 < 1`. -/
theorem transientField_fst_ge_exp_of_reprod_ratio_lt_one {p : ℝ → ℝ × ℝ} (hd : 0 < d)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hd₁ : 0 < d₁) (hi₁₀ : 0 < i₁₀)
    (hr : transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂ < 1)
    (hp : IsGlobalForwardODESol (transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀) univ (p 0) p)
    (hx₀ : 0 < (p 0).1) (hy₀ : 0 ≤ (p 0).2) :
    0 < (β₂ / transientReprodNum β₁ γ₁ d₁) *
        (1 - transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂) ∧
      ∀ t ≥ 0, (p 0).1 * Real.exp ((β₂ / transientReprodNum β₁ γ₁ d₁) *
        (1 - transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂) * t) ≤ (p t).1 := by
  let κ := (β₂ / transientReprodNum β₁ γ₁ d₁) *
    (1 - transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂)
  have hκ_eq : β₂ * quasiSteadyS β₁ γ₁ d₁ - γ₂ - d₂ = κ := by
    have h := transient_damping_eq β₁ β₂ γ₁ γ₂ d₁ d₂ hβ₁.ne' hβ₂.ne' (by positivity)
    dsimp [κ]; linarith
  have hnn := isPositivelyInvariant_transientField_Ici hd hβ₂ hγ₁ hi₁₀ p hp ⟨hx₀.le, hy₀⟩
  refine ⟨mul_pos (div_pos hβ₂ (by rw [transientReprodNum_apply]; positivity)) (sub_pos.mpr hr),
    fun t ht ↦ ?_⟩
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := fun s ↦ -(p s).1)
    (V' := fun s ↦ -(transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ (p s)).1) (a := 0) (lam := -κ)
    (continuous_fst.comp_continuousOn hp.continuousOn).neg
    (fun _ hs ↦ (hasDerivWithinAt_fst (hp.hasDerivWithinAt_Ici hs)).neg)
    (fun s hs ↦ by
      have hs_nn := hnn s hs
      have hlin : β₂ * quasiSteadyS β₁ γ₁ d₁ * (p s).1 - γ₂ * (p s).1 - d₂ * (p s).1 =
          κ * (p s).1 := by rw [← hκ_eq]; ring
      rw [transientField_fst, neg_neg]
      linarith [hlin, mul_nonneg (mul_nonneg hβ₂.le hs_nn.2) hs_nn.1]) ht
  rw [sub_zero, neg_neg] at hle; linarith

/-- Blow-up `I₂(t) → +∞` and unboundedness of `I₂` when `\tilde{R}_1 / \tilde{R}_2 < 1`. -/
theorem transientField_fst_unbounded_of_reprod_ratio_lt_one {p : ℝ → ℝ × ℝ} (hd : 0 < d)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hd₁ : 0 < d₁) (hi₁₀ : 0 < i₁₀)
    (hr : transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂ < 1)
    (hp : IsGlobalForwardODESol (transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀) univ (p 0) p)
    (hx₀ : 0 < (p 0).1) (hy₀ : 0 ≤ (p 0).2) :
    Tendsto (fun t ↦ (p t).1) atTop atTop ∧ ¬ BddAbove ((fun t ↦ (p t).1) '' Ici 0) := by
  obtain ⟨hκ, hge⟩ := transientField_fst_ge_exp_of_reprod_ratio_lt_one hd hβ₁ hβ₂ hγ₁ hd₁ hi₁₀
    hr hp hx₀ hy₀
  have hlim : Tendsto (fun t ↦ (p t).1) atTop atTop := tendsto_atTop_mono' atTop
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hge t ht)
    ((Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hκ tendsto_id)).const_mul_atTop hx₀)
  refine ⟨hlim, fun ⟨M, hM⟩ ↦ ?_⟩
  obtain ⟨t, ht0, htM⟩ := ((eventually_ge_atTop (0 : ℝ)).and (hlim.eventually_gt_atTop M)).exists
  exact htM.not_ge (hM ⟨t, ht0, rfl⟩)

/-! ### 3. Equilibria $U_c$ and $U_1$ and Local Stability / Saddle Instability -/

private lemma transientJacobian_coexistence_00 (d γ₂ d₂ i₁₀ : ℝ) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hd₁ : 0 < d₁) :
    transientJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂
      (transientCoexistenceEq d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀) 0 0 = 0 := by
  simp only [transientJacobian_apply, transientCoexistenceEq_snd, quasiSteadyS_apply,
    transientReprodNum_apply]
  field_simp [hβ₁.ne', hβ₂.ne', (by positivity : d₁ + γ₁ ≠ 0)]; ring

/-- `transientCoexistenceEq` is an equilibrium when `1 < \tilde{R}_1 / \tilde{R}_2`. -/
theorem transientField_transientCoexistenceEq_eq_zero (d i₁₀ : ℝ) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hd₁ : 0 < d₁)
    (hr : 1 < transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂) :
    transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀
      (transientCoexistenceEq d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀) = 0 := by
  have hratio : transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂ - 1 ≠ 0 :=
    (sub_pos.mpr hr).ne'
  ext
  · simp only [transientField_fst, transientCoexistenceEq_snd, Prod.fst_zero, quasiSteadyS_apply,
      transientReprodNum_apply]; field_simp [hβ₁.ne', hβ₂.ne', (by positivity : d₁ + γ₁ ≠ 0)]; ring
  · simp only [transientField_snd, transientCoexistenceEq_fst, transientCoexistenceEq_snd,
      Prod.snd_zero]; field_simp [hβ₁.ne', hβ₂.ne', (by positivity : d₁ + γ₁ ≠ 0), hratio]; ring

/-- Under `1 < \tilde{R}_1 / \tilde{R}_2`, `transientCoexistenceEq ∈ (0, ∞)^2` iff
`0 < transientCoexistenceMargin`. -/
theorem transientCoexistenceEq_mem_pos_iff (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁)
    (hd₁ : 0 < d₁) (hr : 1 < transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂) :
    transientCoexistenceEq d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ↔
      0 < transientCoexistenceMargin d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ := by
  have hratio : 0 < transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂ - 1 := sub_pos.mpr hr
  have hy : 0 < (transientCoexistenceEq d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀).2 := by
    rw [transientCoexistenceEq_snd]; positivity
  have hden : 0 < β₂ * (d₁ + γ₁) *
      (transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂ - 1) := by positivity
  simp only [mem_prod, mem_Ioi, transientCoexistenceEq_fst, ← transientCoexistenceMargin_apply,
    div_pos_iff_of_pos_right hden, hy, and_true]

/-- Uniqueness of the positive equilibrium of `transientField` in `(0, ∞)^2`. -/
theorem eq_transientCoexistenceEq_of_mem_pos {q : ℝ × ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hd₁ : 0 < d₁) (hq_pos : q ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
    (hq_eq : transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ q = 0) :
    1 < transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂ ∧
      0 < transientCoexistenceMargin d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ ∧
      q = transientCoexistenceEq d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ := by
  have hq1 : (transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ q).1 = 0 := by rw [hq_eq]; rfl
  have hq2 : (transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ q).2 = 0 := by rw [hq_eq]; rfl
  rw [transientField_fst] at hq1; rw [transientField_snd] at hq2
  have hlin : β₂ * q.2 = γ₂ + d₂ - β₂ * quasiSteadyS β₁ γ₁ d₁ :=
    (mul_eq_zero.mp (by
      linarith : (β₂ * quasiSteadyS β₁ γ₁ d₁ + β₂ * q.2 - γ₂ - d₂) * q.1 = 0)).elim
      (fun h ↦ by linarith) fun hx0 ↦ absurd hx0 hq_pos.1.ne'
  have hdamp := transient_damping_eq β₁ β₂ γ₁ γ₂ d₁ d₂ hβ₁.ne' hβ₂.ne' (by positivity)
  have hy_eq : q.2 = ((d₁ + γ₁) / β₁) *
      (transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂ - 1) := by
    have hr₁_eq : β₂ / transientReprodNum β₁ γ₁ d₁ = β₂ * ((d₁ + γ₁) / β₁) := by
      rw [transientReprodNum_apply]; field_simp [hβ₁.ne', (by positivity : d₁ + γ₁ ≠ 0)]
    rw [hdamp, hr₁_eq] at hlin; exact mul_left_cancel₀ hβ₂.ne' (by linarith)
  have hratio_pos : 0 < transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂ - 1 :=
    pos_of_mul_pos_right (hy_eq ▸ hq_pos.2) (by positivity)
  have hprod : β₂ * q.2 * q.1 = transientCoexistenceMargin d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ / β₁ := by
    have h1 : γ₁ * i₁₀ - d * q.2 = transientCoexistenceMargin d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ / β₁ := by
      rw [hy_eq, transientCoexistenceMargin_apply]; field_simp [hβ₁.ne']
    linarith
  have hM_pos : 0 < transientCoexistenceMargin d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ := by
    have hpos : 0 < β₂ * q.2 * q.1 := mul_pos (mul_pos hβ₂ hq_pos.2) hq_pos.1
    rwa [hprod, div_pos_iff_of_pos_right hβ₁] at hpos
  refine ⟨by linarith, hM_pos, Prod.ext ?_ (hy_eq.trans (transientCoexistenceEq_snd ..).symm)⟩
  rw [transientCoexistenceEq_fst, ← transientCoexistenceMargin_apply]; rw [hy_eq] at hprod
  have hden : β₂ * (d₁ + γ₁) *
      (transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂ - 1) ≠ 0 := by positivity
  field_simp [hβ₁.ne', hden] at hprod ⊢; linarith

/-- Explicit trace formula and negativity for `transientJacobian` at `transientCoexistenceEq`. -/
theorem transientJacobian_transientCoexistenceEq_trace (d : ℝ) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hd₁ : 0 < d₁) (hi₁₀ : 0 < i₁₀)
    (hr : 1 < transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂) :
    (transientJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂
        (transientCoexistenceEq d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀)).trace =
      -β₁ * γ₁ * i₁₀ / ((d₁ + γ₁) *
        (transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂ - 1)) ∧
    (transientJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂
        (transientCoexistenceEq d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀)).trace < 0 := by
  have hratio : 0 < transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂ - 1 := sub_pos.mpr hr
  have htr : (transientJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂
      (transientCoexistenceEq d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀)).trace =
      -β₁ * γ₁ * i₁₀ / ((d₁ + γ₁) *
        (transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂ - 1)) := by
    rw [Matrix.trace_fin_two, transientJacobian_coexistence_00 d γ₂ d₂ i₁₀ hβ₁ hβ₂ hγ₁ hd₁,
      zero_add]
    simp only [transientJacobian_apply, transientCoexistenceEq_fst]
    field_simp [hβ₂.ne', (by positivity : d₁ + γ₁ ≠ 0), hratio.ne']; ring
  exact ⟨htr, htr ▸ div_neg_of_neg_of_pos (by nlinarith [mul_pos (mul_pos hβ₁ hγ₁) hi₁₀])
    (by positivity)⟩

/-- Determinant formula and positivity for `transientJacobian` at `transientCoexistenceEq`. -/
theorem transientJacobian_transientCoexistenceEq_det (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁)
    (hd₁ : 0 < d₁) (hr : 1 < transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂)
    (hM : 0 < transientCoexistenceMargin d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀) :
    (transientJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂
        (transientCoexistenceEq d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀)).det =
      (β₂ / β₁) * transientCoexistenceMargin d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ ∧
    0 < (transientJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂
        (transientCoexistenceEq d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀)).det := by
  have hratio : 0 < transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂ - 1 := sub_pos.mpr hr
  have hdet : (transientJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂
      (transientCoexistenceEq d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀)).det =
      (β₂ / β₁) * transientCoexistenceMargin d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ := by
    rw [Matrix.det_fin_two, transientJacobian_coexistence_00 d γ₂ d₂ i₁₀ hβ₁ hβ₂ hγ₁ hd₁,
      zero_mul, zero_sub]
    simp only [transientJacobian_apply, transientCoexistenceEq_fst, transientCoexistenceEq_snd,
      ← transientCoexistenceMargin_apply]
    field_simp [hβ₁.ne', hβ₂.ne', (by positivity : d₁ + γ₁ ≠ 0), hratio.ne']
  exact ⟨hdet, by rw [hdet]; positivity⟩

/-- Local asymptotic stability of `transientCoexistenceEq` when `1 < \tilde{R}_1 / \tilde{R}_2` and
`0 < transientCoexistenceMargin`. -/
theorem isLocallyAsymptoticallyStable_transientCoexistenceEq (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hd₁ : 0 < d₁) (hi₁₀ : 0 < i₁₀)
    (hr : 1 < transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂)
    (hM : 0 < transientCoexistenceMargin d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀) :
    ODE.IsLocallyAsymptoticallyStable (transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀)
      (transientCoexistenceEq d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀) :=
  ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (transientField_transientCoexistenceEq_eq_zero d i₁₀ hβ₁ hβ₂ hγ₁ hd₁ hr)
    (hasFDerivAt_transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ _)
    (transientJacobian_transientCoexistenceEq_trace d hβ₁ hβ₂ hγ₁ hd₁ hi₁₀ hr).2
    (transientJacobian_transientCoexistenceEq_det hβ₁ hβ₂ hγ₁ hd₁ hr hM).2

private lemma transientField_boundary_eq_zero (β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ : ℝ) (hd : d ≠ 0) :
    transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ (transientBoundaryEq d γ₁ i₁₀) = 0 := by
  ext
  · simp [transientBoundaryEq_fst]
  · simp only [transientField_snd, transientBoundaryEq_fst, transientBoundaryEq_snd, Prod.snd_zero]
    field_simp [hd]; ring

/-- Unconditional existence and positive `Rₗ`-coordinate of `transientBoundaryEq`. -/
theorem transientField_transientBoundaryEq_eq_zero (β₁ β₂ γ₂ d₁ d₂ : ℝ) (hd : 0 < d)
    (hγ₁ : 0 < γ₁) (hi₁₀ : 0 < i₁₀) :
    transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ (transientBoundaryEq d γ₁ i₁₀) = 0 ∧
      0 < (transientBoundaryEq d γ₁ i₁₀).2 :=
  ⟨transientField_boundary_eq_zero β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ hd.ne',
    by rw [transientBoundaryEq_snd]; positivity⟩

private lemma transientJacobian_transientBoundaryEq_00 (γ₂ d₂ i₁₀ : ℝ) (hd : 0 < d) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hd₁ : 0 < d₁) :
    transientJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ (transientBoundaryEq d γ₁ i₁₀) 0 0 =
      (β₂ / (β₁ * d)) * transientCoexistenceMargin d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ := by
  have h₁ : d₁ + γ₁ ≠ 0 := by positivity
  have hdamp := transient_damping_eq β₁ β₂ γ₁ γ₂ d₁ d₂ hβ₁.ne' hβ₂.ne' h₁
  have hsub : β₂ * quasiSteadyS β₁ γ₁ d₁ + β₂ * (γ₁ * i₁₀ / d) - γ₂ - d₂ =
      -(γ₂ + d₂ - β₂ * quasiSteadyS β₁ γ₁ d₁) + β₂ * (γ₁ * i₁₀ / d) := by ring
  simp only [transientJacobian_apply, transientBoundaryEq_snd]
  rw [hsub, hdamp, transientCoexistenceMargin_apply, transientReprodNum_apply]
  field_simp [hd.ne', hβ₁.ne', h₁]; ring

private lemma transientJacobian_transientBoundaryEq_det (γ₂ d₂ i₁₀ : ℝ) (hd : 0 < d)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hd₁ : 0 < d₁) :
    (transientJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ (transientBoundaryEq d γ₁ i₁₀)).det =
      -(β₂ / β₁) * transientCoexistenceMargin d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ := by
  rw [Matrix.det_fin_two, transientJacobian_transientBoundaryEq_00 γ₂ d₂ i₁₀ hd hβ₁ hβ₂ hγ₁ hd₁]
  simp only [transientJacobian_apply, transientBoundaryEq_fst]; field_simp [hd.ne', hβ₁.ne']; ring

/-- Local asymptotic stability of `transientBoundaryEq` and nonexistence of positive equilibria when
`transientCoexistenceMargin < 0`. -/
theorem isLocallyAsymptoticallyStable_transientBoundaryEq (hd : 0 < d) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hd₁ : 0 < d₁)
    (hM : transientCoexistenceMargin d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ < 0) :
    ODE.IsLocallyAsymptoticallyStable (transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀)
      (transientBoundaryEq d γ₁ i₁₀) ∧
    ¬ ∃ q ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ q = 0 := by
  have htr : (transientJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ (transientBoundaryEq d γ₁ i₁₀)).trace < 0 := by
    rw [Matrix.trace_fin_two, transientJacobian_transientBoundaryEq_00 γ₂ d₂ i₁₀ hd hβ₁ hβ₂ hγ₁ hd₁]
    simp only [transientJacobian_apply, transientBoundaryEq_fst]
    nlinarith [show 0 < β₂ / (β₁ * d) by positivity]
  have hdet : 0 < (transientJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ (transientBoundaryEq d γ₁ i₁₀)).det := by
    rw [transientJacobian_transientBoundaryEq_det γ₂ d₂ i₁₀ hd hβ₁ hβ₂ hγ₁ hd₁]
    nlinarith [show 0 < β₂ / β₁ by positivity]
  refine ⟨ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (transientField_boundary_eq_zero β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ hd.ne')
    (hasFDerivAt_transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ _) htr hdet, ?_⟩
  rintro ⟨q, hq_pos, hq_eq⟩
  linarith [(eq_transientCoexistenceEq_of_mem_pos hβ₁ hβ₂ hγ₁ hd₁ hq_pos hq_eq).2.1]

/-- Saddle instability (`det < 0` and not Lyapunov stable) of `transientBoundaryEq` when
`0 < transientCoexistenceMargin`. -/
theorem not_isLyapunovStable_transientBoundaryEq (hd : 0 < d) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hd₁ : 0 < d₁) (hM : 0 < transientCoexistenceMargin d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀) :
    (transientJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ (transientBoundaryEq d γ₁ i₁₀)).det < 0 ∧
      ¬ ODE.IsLyapunovStable (transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀)
        (transientBoundaryEq d γ₁ i₁₀) := by
  have hdet : (transientJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ (transientBoundaryEq d γ₁ i₁₀)).det < 0 := by
    rw [transientJacobian_transientBoundaryEq_det γ₂ d₂ i₁₀ hd hβ₁ hβ₂ hγ₁ hd₁]
    nlinarith [show 0 < β₂ / β₁ by positivity]
  exact ⟨hdet, ODE.not_isLyapunovStable_of_contDiffAt_det_neg
    (transientField_boundary_eq_zero β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ hd.ne')
    (contDiff_transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ (n := 1)).contDiffAt
    (hasFDerivAt_transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ _) hdet⟩

/-! ### 4. Global Asymptotic Stability of $U_c$ and $U_1$ -/

/-- Coordinate swap `(I₂, Rₗ) ↦ (Rₗ, I₂)` conjugates `transientField` to `limitingPlanarField`. -/
theorem transientField_swap_eq_limitingPlanarField (d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ : ℝ) (p : ℝ × ℝ) :
    (transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ p).swap =
      limitingPlanarField (γ₁ * i₁₀) d β₂ (γ₂ + d₂ - β₂ * quasiSteadyS β₁ γ₁ d₁) p.swap := by
  ext <;> simp [transientField_fst, transientField_snd, limitingPlanarField_fst,
    limitingPlanarField_snd] <;> ring

private lemma abs_le_exp_sub_add_one (u : ℝ) : |u| ≤ (Real.exp u - 1 - u) + 1 := by
  rcases le_total u 0 with hu | hu
  · rw [abs_of_nonpos hu]; linarith [Real.exp_pos u]
  · rw [abs_of_nonneg hu]
    have h2 : (1 + u / 2) ^ 2 ≤ (Real.exp (u / 2)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (u / 2)]) 2
    have h3 : (Real.exp (u / 2)) ^ 2 = Real.exp u := by rw [← Real.exp_nat_mul]; congr 1; ring
    nlinarith [sq_nonneg (u / 2 - 1)]

/-- Every global trajectory of `transientField` starting in `(0, ∞) × [0, ∞)` converges to
`transientCoexistenceEq` if `1 < \tilde{R}_1 / \tilde{R}_2` and `0 < transientCoexistenceMargin`. -/
theorem tendsto_transientCoexistenceEq {p : ℝ → ℝ × ℝ} (hd : 0 < d) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hd₁ : 0 < d₁) (hi₁₀ : 0 < i₁₀)
    (hr : 1 < transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂)
    (hM : 0 < transientCoexistenceMargin d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀)
    (hp : IsGlobalForwardODESol (transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀) univ (p 0) p)
    (hx₀ : 0 < (p 0).1) (hy₀ : 0 ≤ (p 0).2) :
    Tendsto p atTop (𝓝 (transientCoexistenceEq d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀)) := by
  let uc := transientCoexistenceEq d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀
  have huc_pos : uc ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) :=
    (transientCoexistenceEq_mem_pos_iff hβ₁ hβ₂ hγ₁ hd₁ hr).mpr hM
  have hx_star : 0 < uc.1 := huc_pos.1; have hy_star : 0 < uc.2 := huc_pos.2
  have huc_eq := transientField_transientCoexistenceEq_eq_zero d i₁₀ hβ₁ hβ₂ hγ₁ hd₁ hr
  have heq1 : β₂ * quasiSteadyS β₁ γ₁ d₁ - γ₂ - d₂ = -β₂ * uc.2 := by
    have h1 : (transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ uc).1 = 0 := by rw [huc_eq]; rfl
    rw [transientField_fst] at h1
    exact (mul_eq_zero.mp (by
      linarith : (β₂ * quasiSteadyS β₁ γ₁ d₁ + β₂ * uc.2 - γ₂ - d₂) * uc.1 = 0)).elim
      (fun h ↦ by linarith) fun hx0 ↦ absurd hx0 hx_star.ne'
  have heq2 : γ₁ * i₁₀ = β₂ * uc.1 * uc.2 + d * uc.2 := by
    have h2 : (transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ uc).2 = 0 := by rw [huc_eq]; rfl
    rw [transientField_snd] at h2; linarith
  have hp_pos := transientField_global_pos_of_fst_pos hd hβ₂ hγ₁ hi₁₀ hp hx₀ hy₀
  let q : ℝ → ℝ × ℝ := fun t ↦ (Real.log ((p (t + 1)).1 / uc.1), Real.log ((p (t + 1)).2 / uc.2))
  let g : ℝ × ℝ → ℝ × ℝ := fun r ↦ (β₂ * uc.2 * (Real.exp r.2 - 1),
    (β₂ * uc.1 + d) * Real.exp (-r.2) - β₂ * uc.1 * Real.exp r.1 - d)
  let V : ℝ × ℝ → ℝ := fun r ↦ uc.1 * (Real.exp r.1 - 1 - r.1) + uc.2 * (Real.exp r.2 - 1 - r.2)
  let W : ℝ × ℝ → ℝ := fun r ↦ (β₂ * uc.1 + d) * uc.2 * Real.exp (-r.2) * (Real.exp r.2 - 1) ^ 2
  have hq_exp : ∀ t ≥ 0,
      uc.1 * Real.exp (q t).1 = (p (t + 1)).1 ∧ uc.2 * Real.exp (q t).2 = (p (t + 1)).2 := by
    intro t _; dsimp [q]
    rw [Real.exp_log (div_pos (hp_pos.1 _ (by linarith)) hx_star),
      Real.exp_log (div_pos (hp_pos.2 _ (by linarith)) hy_star)]
    exact ⟨mul_div_cancel₀ _ hx_star.ne', mul_div_cancel₀ _ hy_star.ne'⟩
  have hq_deriv : ∀ t ≥ 0, HasDerivAt q (g (q t)) t := fun t ht ↦ by
    have hp_s : HasDerivAt (fun s ↦ p (s + 1))
        (transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ (p (t + 1))) t := by
      simpa only [one_smul, Function.comp_def] using
        (hp.hasDerivAt (show 0 < t + 1 by linarith)).scomp t ((hasDerivAt_id' t).add_const 1)
    obtain ⟨hex, hey⟩ := hq_exp t ht
    refine ((((hasDerivAt_fst hp_s).div_const uc.1).log
      (div_pos (hp_pos.1 _ (by linarith)) hx_star).ne').congr_deriv ?_).prodMk
      ((((hasDerivAt_snd hp_s).div_const uc.2).log
      (div_pos (hp_pos.2 _ (by linarith)) hy_star).ne').congr_deriv ?_)
    · rw [transientField_fst, ← hex, ← hey]
      have h1 : β₂ * quasiSteadyS β₁ γ₁ d₁ * (uc.1 * Real.exp (q t).1) +
          β₂ * (uc.2 * Real.exp (q t).2) * (uc.1 * Real.exp (q t).1) -
          γ₂ * (uc.1 * Real.exp (q t).1) - d₂ * (uc.1 * Real.exp (q t).1) =
          (β₂ * quasiSteadyS β₁ γ₁ d₁ - γ₂ - d₂ + β₂ * uc.2 * Real.exp (q t).2) *
            (uc.1 * Real.exp (q t).1) := by ring
      rw [h1, heq1]; field_simp [hx_star.ne', (Real.exp_pos (q t).1).ne']; ring
    · rw [transientField_snd, heq2, ← hex, ← hey, Real.exp_neg]
      field_simp [hy_star.ne', (Real.exp_pos (q t).2).ne']
  have hV_deriv : ∀ t ≥ 0, HasDerivWithinAt (V ∘ q) (-W (q t)) (Ici t) t := fun t ht ↦ by
    have h1 := hasDerivAt_fst (hq_deriv t ht); have h2 := hasDerivAt_snd (hq_deriv t ht)
    refine ((((h1.exp.sub_const 1).sub h1).const_mul uc.1).add
      (((h2.exp.sub_const 1).sub h2).const_mul uc.2)).hasDerivWithinAt.congr_deriv ?_
    dsimp [g, W]; rw [Real.exp_neg]; field_simp [(Real.exp_pos (q t).2).ne']; ring
  have hbdd : Bornology.IsBounded {r : ℝ × ℝ | V r ≤ V (q 0)} := by
    let R := V (q 0) / min uc.1 uc.2 + 2
    refine (isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := R)).subset fun r (hr : V r ≤ V (q 0)) ↦ ?_
    rw [mem_closedBall_zero_iff]; change max |r.1| |r.2| ≤ R
    have hm : 0 < min uc.1 uc.2 := lt_min hx_star hy_star
    have he1 : 0 ≤ Real.exp r.1 - 1 - r.1 := by linarith [Real.add_one_le_exp r.1]
    have he2 : 0 ≤ Real.exp r.2 - 1 - r.2 := by linarith [Real.add_one_le_exp r.2]
    have hr1 : Real.exp r.1 - 1 - r.1 ≤ V (q 0) / min uc.1 uc.2 :=
      (le_div_iff₀ hm).mpr (by dsimp [V] at hr; nlinarith [min_le_left uc.1 uc.2])
    have hr2 : Real.exp r.2 - 1 - r.2 ≤ V (q 0) / min uc.1 uc.2 :=
      (le_div_iff₀ hm).mpr (by dsimp [V] at hr; nlinarith [min_le_right uc.1 uc.2])
    exact max_le (by dsimp [R]; linarith [abs_le_exp_sub_add_one r.1])
      (by dsimp [R]; linarith [abs_le_exp_sub_add_one r.2])
  have hq_lim : Tendsto q atTop (𝓝 (0, 0)) :=
    ODE.tendsto_of_lasalle_of_isBounded (by dsimp [g]; fun_prop) hq_deriv (by dsimp [V]; fun_prop)
      hbdd (by dsimp [W]; fun_prop) (fun _ ↦ by dsimp [W]; positivity) hV_deriv (fun _ _ ↦ le_rfl)
      fun z hz_d hz_in t ht ↦ by
        have hw_all : ∀ s ∈ Ici t, (z s).2 = 0 := fun s hs ↦ by
          have hfac : (β₂ * uc.1 + d) * uc.2 * Real.exp (-(z s).2) ≠ 0 := by positivity
          have hsq := (mul_eq_zero.mp (hz_in s (ht.trans hs)).2).resolve_left hfac
          exact Real.exp_injective (by rw [Real.exp_zero]; linarith [sq_eq_zero_iff.mp hsq])
        have hz2_d : HasDerivWithinAt (fun s ↦ (z s).2) (g (z t)).2 (Ici t) t :=
          hasDerivWithinAt_snd (hz_d t ht).hasDerivWithinAt
        have hz2_0 : HasDerivWithinAt (fun s ↦ (z s).2) 0 (Ici t) t :=
          (hasDerivWithinAt_const t (Ici t) (0 : ℝ)).congr hw_all (hw_all t le_rfl)
        have hg2_0 : (g (z t)).2 = 0 := (hz2_d.derivWithin (uniqueDiffWithinAt_Ici t)).symm.trans
          (hz2_0.derivWithin (uniqueDiffWithinAt_Ici t))
        dsimp [g] at hg2_0; rw [hw_all t le_rfl, neg_zero, Real.exp_zero] at hg2_0
        have hexp1 : Real.exp (z t).1 = 1 :=
          (mul_eq_zero.mp (by linarith : (β₂ * uc.1) * (1 - Real.exp (z t).1) = 0)).elim
            (fun h0 ↦ absurd h0 (by positivity)) fun h1 ↦ by linarith
        exact Prod.ext (Real.exp_injective (by rwa [Real.exp_zero])) (hw_all t le_rfl)
  have hΦ : Continuous (fun r : ℝ × ℝ ↦ (uc.1 * Real.exp r.1, uc.2 * Real.exp r.2)) := by fun_prop
  have hp_shift_lim : Tendsto (fun t ↦ p (t + 1)) atTop (𝓝 uc) := by
    have hcomp := (hΦ.tendsto (0, 0)).comp hq_lim; simp only [Real.exp_zero, mul_one] at hcomp
    exact hcomp.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
                           exact Prod.ext (hq_exp t ht).1 (hq_exp t ht).2)
  exact (hp_shift_lim.comp (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)).congr
    fun t ↦ by simp

/-- Global asymptotic stability of `transientCoexistenceEq` in `(0, ∞)^2` when
`1 < \tilde{R}_1 / \tilde{R}_2` and `0 < transientCoexistenceMargin`. -/
theorem isGloballyAsymptoticallyStableIn_transientCoexistenceEq (hd : 0 < d) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hd₁ : 0 < d₁) (hi₁₀ : 0 < i₁₀)
    (hr : 1 < transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂)
    (hM : 0 < transientCoexistenceMargin d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀) :
    ODE.IsGloballyAsymptoticallyStableIn (transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀)
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (transientCoexistenceEq d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀) :=
  ⟨(transientCoexistenceEq_mem_pos_iff hβ₁ hβ₂ hγ₁ hd₁ hr).mpr hM,
   (isLocallyAsymptoticallyStable_transientCoexistenceEq
     hβ₁ hβ₂ hγ₁ hd₁ hi₁₀ hr hM).isLyapunovStable,
   fun _ hp hp₀ ↦ tendsto_transientCoexistenceEq hd hβ₁ hβ₂ hγ₁ hd₁ hi₁₀ hr hM hp hp₀.1 hp₀.2.le⟩

/-- Equivalence between `β₂ * (γ₁ * i₁₀ / d) < γ₂ + d₂ - β₂ * S_M` and `margin < 0`. -/
theorem transientBoundaryGas_iff_margin_neg (hd : 0 < d) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hd₁ : 0 < d₁) :
    β₂ * (γ₁ * i₁₀ / d) < γ₂ + d₂ - β₂ * quasiSteadyS β₁ γ₁ d₁ ↔
      transientCoexistenceMargin d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ < 0 := by
  have hrel := transientJacobian_transientBoundaryEq_00 γ₂ d₂ i₁₀ hd hβ₁ hβ₂ hγ₁ hd₁
  simp only [transientJacobian_apply, transientBoundaryEq_snd] at hrel
  have hfac : 0 < β₂ / (β₁ * d) := by positivity
  refine ⟨fun h ↦ ?_, fun h ↦ by linarith [mul_neg_of_pos_of_neg hfac h]⟩
  exact ((mul_neg_iff.mp (by linarith :
    (β₂ / (β₁ * d)) * transientCoexistenceMargin d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ < 0)).resolve_right
    fun h2 ↦ absurd h2.1 hfac.not_gt).2

private lemma tendsto_exp_neg_mul_sub {r : ℝ} (t₀ : ℝ) (hr : 0 < r) :
    Tendsto (fun t : ℝ ↦ Real.exp (-r * (t - t₀))) atTop (𝓝 0) := by
  have hshift : Tendsto (fun t : ℝ ↦ t - t₀) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id).congr fun x ↦ (sub_eq_add_neg x t₀).symm
  simpa only [Function.comp_def, neg_mul] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hr hshift)

/-- Global asymptotic stability of `transientBoundaryEq` in `[0, ∞)^2` when `margin < 0`. -/
theorem isGloballyAsymptoticallyStableIn_transientBoundaryEq_of_margin_neg (hd : 0 < d)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hd₁ : 0 < d₁) (hi₁₀ : 0 < i₁₀)
    (hM : transientCoexistenceMargin d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ < 0) :
    ODE.IsGloballyAsymptoticallyStableIn (transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀)
      (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) (transientBoundaryEq d γ₁ i₁₀) := by
  have hb := (transientBoundaryGas_iff_margin_neg hd hβ₁ hβ₂ hγ₁ hd₁).mpr hM
  refine ⟨by simp only [mem_prod, mem_Ici, transientBoundaryEq_fst, transientBoundaryEq_snd,
      le_rfl, true_and]; positivity,
    (isLocallyAsymptoticallyStable_transientBoundaryEq hd hβ₁ hβ₂ hγ₁ hd₁ hM).1.isLyapunovStable,
    fun p hp hp₀ ↦ ?_⟩
  let a' := γ₁ * i₁₀; let b' := γ₂ + d₂ - β₂ * quasiSteadyS β₁ γ₁ d₁
  have hnn := isPositivelyInvariant_transientField_Ici hd hβ₂ hγ₁ hi₁₀ p hp hp₀
  have hy_le := fun t (ht : 0 ≤ t) ↦ transientField_snd_le_affine_Ico hd hβ₂ hγ₁ hi₁₀
    (hp.restrict_Ico (lt_add_of_le_of_pos ht zero_lt_one)) hp₀ ⟨ht, lt_add_one t⟩
  have hy_upper : ∀ t ≥ 0, (p t).2 ≤ a' / d + ((p 0).2 - a' / d) * Real.exp (-d * t) :=
    fun t ht ↦ by have haff := (hy_le t ht).1; dsimp [a']; linarith
  have hy_err_lim : Tendsto (fun t : ℝ ↦ ((p 0).2 - a' / d) * Real.exp (-d * t)) atTop (𝓝 0) := by
    simpa only [sub_zero, mul_zero] using tendsto_const_nhds.mul (tendsto_exp_neg_mul_sub 0 hd)
  let η : ℝ := (b' - β₂ * (a' / d)) / 2; have hη : 0 < η := by dsimp [η, a', b']; linarith
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp ((eventually_ge_atTop (0 : ℝ)).and
    ((tendsto_order.1 hy_err_lim).2 (η / β₂) (div_pos hη hβ₂)))
  have hT₀_nn : 0 ≤ T₀ := (hT₀ T₀ le_rfl).1
  have hx_decay : ∀ t ≥ T₀, (p t).1 ≤ (p T₀).1 * Real.exp (-η * (t - T₀)) := fun t ht ↦
    ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (show ContinuousOn (fun s ↦ (p s).1) (Ici T₀) from
        continuous_fst.comp_continuousOn (hp.continuousOn.mono (Ici_subset_Ici.mpr hT₀_nn)))
      (fun _ hs ↦ hasDerivWithinAt_fst (hp.hasDerivWithinAt_Ici (hT₀_nn.trans hs)))
      (fun s hs ↦ by
        have hs_nn := hnn s (hT₀_nn.trans hs)
        have hs_y : (p s).2 ≤ a' / d + η / β₂ := by
          linarith [hy_upper s (hT₀_nn.trans hs), (hT₀ s hs).2]
        have hrate : β₂ * (p s).2 - b' ≤ -η := by
          have h1 := mul_le_mul_of_nonneg_left hs_y hβ₂.le
          have h2 : β₂ * (a' / d + η / β₂) = β₂ * (a' / d) + η := by field_simp [hβ₂.ne']
          dsimp [η] at h2 ⊢; linarith
        have h3 := mul_le_mul_of_nonneg_right hrate hs_nn.1
        rw [transientField_fst]; dsimp [b'] at h3; linarith) ht
  have hx_lim : Tendsto (fun t ↦ (p t).1) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using
        (tendsto_const_nhds (x := (p T₀).1)).mul (tendsto_exp_neg_mul_sub T₀ hη))
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hnn t ht).1)
      (by filter_upwards [eventually_ge_atTop T₀] with t ht; exact hx_decay t ht)
  have hprod_lim : Tendsto (fun t ↦ β₂ * (p t).2 * (p t).1) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hx_lim.const_mul (β₂ * max (p 0).2 (a' / d)))
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          exact mul_nonneg (mul_nonneg hβ₂.le (hnn t ht).2) (hnn t ht).1)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hy_le t ht).2 hβ₂.le)
            (hnn t ht).1)
  have hy_lim : Tendsto (fun t ↦ (p t).2) atTop (𝓝 (a' / d)) := by
    refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun b hb_gt ↦ ?_⟩
    · let δ := a' / d - c; have hδ : 0 < δ := sub_pos.mpr hc
      obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp ((eventually_ge_atTop (0 : ℝ)).and
        ((tendsto_order.1 hprod_lim).2 (d * δ / 2) (by positivity)))
      have hT₁_nn : 0 ≤ T₁ := (hT₁ T₁ le_rfl).1
      have hlow_err : Tendsto
          (fun t : ℝ ↦ (a' / d - (p T₁).2 - δ / 2) * Real.exp (-d * (t - T₁))) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_const_nhds (x := _)).mul (tendsto_exp_neg_mul_sub T₁ hd)
      filter_upwards [eventually_ge_atTop T₁,
        (tendsto_order.1 hlow_err).2 (δ / 2) (half_pos hδ)] with t ht hl
      have haff := ODE.le_affine_exp_of_hasDerivWithinAt_le (c := d * δ / 2) hd
        (show ContinuousOn (fun s ↦ a' / d - (p s).2) (Ici T₁) from continuousOn_const.sub
          (continuous_snd.comp_continuousOn (hp.continuousOn.mono (Ici_subset_Ici.mpr hT₁_nn))))
        (fun s hs ↦ ((hasDerivWithinAt_const s (Ici s) (a' / d)).sub
          (hasDerivWithinAt_snd (hp.hasDerivWithinAt_Ici (hT₁_nn.trans hs)))).congr_deriv
          (zero_sub _))
        (fun s hs ↦ by
          rw [transientField_snd]; have h1 := (hT₁ s hs).2
          have h2 : d * (a' / d - (p s).2) = a' - d * (p s).2 := by field_simp [hd.ne']
          dsimp [a'] at h2; linarith) ht
      have h3 : d * δ / 2 / d = δ / 2 := by field_simp [hd.ne']
      rw [h3] at haff; dsimp [δ] at hl haff; linarith
    · filter_upwards [eventually_ge_atTop (0 : ℝ),
        (tendsto_order.1 hy_err_lim).2 (b - a' / d) (sub_pos.mpr hb_gt)] with t ht he
      linarith [hy_upper t ht]
  rw [transientBoundaryEq_def]; exact hx_lim.prodMk_nhds hy_lim

/-- Global asymptotic stability of `transientBoundaryEq` in `[0, ∞)^2` under
`β₂ * (γ₁ * i₁₀ / d) < γ₂ + d₂ - β₂ * S_M`. -/
theorem isGloballyAsymptoticallyStableIn_transientBoundaryEq (hd : 0 < d) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hd₁ : 0 < d₁) (hi₁₀ : 0 < i₁₀)
    (hb : β₂ * (γ₁ * i₁₀ / d) < γ₂ + d₂ - β₂ * quasiSteadyS β₁ γ₁ d₁) :
    ODE.IsGloballyAsymptoticallyStableIn (transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀)
      (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) (transientBoundaryEq d γ₁ i₁₀) :=
  isGloballyAsymptoticallyStableIn_transientBoundaryEq_of_margin_neg hd hβ₁ hβ₂ hγ₁ hd₁ hi₁₀
    ((transientBoundaryGas_iff_margin_neg hd hβ₁ hβ₂ hγ₁ hd₁).mp hb)

/-! ### 5. Transient Bifurcation Curve and Concrete Intended-Domain Witnesses -/

private lemma transientCoexistenceMargin_eq_mul_sub_bifurcationCurve (hd : 0 < d) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hi₁₀ : 0 < i₁₀) :
    let r₁ := transientReprodNum β₁ γ₁ d₁; let r₂ := transientReprodNum β₂ γ₂ d₂
    let D := (γ₁ * i₁₀ / d) * r₁ + 1
    0 < d * (d₁ + γ₁) * (D / r₂) ∧
      transientCoexistenceMargin d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ =
        d * (d₁ + γ₁) * (D / r₂) * (r₂ - transientBifurcationCurve d γ₁ i₁₀ r₁) := by
  intro r₁ r₂ D
  have hr₁ : 0 < r₁ := by dsimp [r₁]; rw [transientReprodNum_apply]; positivity
  have hr₂ : 0 < r₂ := by dsimp [r₂]; rw [transientReprodNum_apply]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨by positivity, ?_⟩
  rw [transientCoexistenceMargin_apply, transientBifurcationCurve_apply]
  dsimp [r₁, r₂, D]; rw [transientReprodNum_apply, transientReprodNum_apply]
  field_simp [hd.ne', (by positivity : d₁ + γ₁ ≠ 0), hr₂.ne', hD.ne']; ring

/-- Coexistence regime above `transientBifurcationCurve`. -/
theorem transientCoexistenceMargin_pos_iff_bifurcationCurve (hd : 0 < d) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hi₁₀ : 0 < i₁₀) :
    0 < transientCoexistenceMargin d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ ↔
      transientBifurcationCurve d γ₁ i₁₀ (transientReprodNum β₁ γ₁ d₁) <
        transientReprodNum β₂ γ₂ d₂ := by
  obtain ⟨hP, hfac⟩ :=
    transientCoexistenceMargin_eq_mul_sub_bifurcationCurve hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂ hi₁₀
  rw [hfac, mul_pos_iff_of_pos_left hP, sub_pos]

/-- Competitive-exclusion regime below `transientBifurcationCurve`. -/
theorem transientCoexistenceMargin_neg_iff_bifurcationCurve (hd : 0 < d) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hi₁₀ : 0 < i₁₀) :
    transientCoexistenceMargin d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ < 0 ↔
      transientReprodNum β₂ γ₂ d₂ <
        transientBifurcationCurve d γ₁ i₁₀ (transientReprodNum β₁ γ₁ d₁) := by
  obtain ⟨hP, hfac⟩ :=
    transientCoexistenceMargin_eq_mul_sub_bifurcationCurve hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂ hi₁₀
  rw [hfac, mul_neg_iff]
  exact ⟨fun h ↦ sub_neg.mp (h.resolve_right (fun hp ↦ absurd hp.1 hP.not_gt)).2,
    fun h ↦ Or.inl ⟨hP, sub_neg.mpr h⟩⟩

/-- Bifurcation locus equality along `transientBifurcationCurve`. -/
theorem transientCoexistenceMargin_eq_zero_iff_bifurcationCurve (hd : 0 < d) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hi₁₀ : 0 < i₁₀) :
    transientCoexistenceMargin d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ = 0 ↔
      transientReprodNum β₂ γ₂ d₂ =
        transientBifurcationCurve d γ₁ i₁₀ (transientReprodNum β₁ γ₁ d₁) := by
  obtain ⟨hP, hfac⟩ :=
    transientCoexistenceMargin_eq_mul_sub_bifurcationCurve hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂ hi₁₀
  rw [hfac, mul_eq_zero, sub_eq_zero]; exact ⟨fun h ↦ h.resolve_left hP.ne', Or.inr⟩

/-- Concrete non-vacuity witnesses on the phase-portrait base parameters (`i₁₀ = 40` for
coexistence and `i₁₀ = 7` for competitive exclusion, with both `\tilde{R}_1, \tilde{R}_2 < 1`). -/
theorem transientModel_regime_witnesses :
    let F := transientField (1 / 10) (3 / 100) (1 / 100) (1 / 10) (7 / 25) (1 / 10) (1 / 10)
    let M := transientCoexistenceMargin (1 / 10) (3 / 100) (1 / 100) (1 / 10) (7 / 25)
      (1 / 10) (1 / 10)
    transientReprodNum (3 / 100) (1 / 10) (1 / 10) < 1 ∧
    transientReprodNum (1 / 100) (7 / 25) (1 / 10) < 1 ∧
    1 < transientReprodNum (3 / 100) (1 / 10) (1 / 10) /
        transientReprodNum (1 / 100) (7 / 25) (1 / 10) ∧
    (0 < M 40 ∧ ODE.IsGloballyAsymptoticallyStableIn (F 40) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
        (transientCoexistenceEq (1 / 10) (3 / 100) (1 / 100) (1 / 10) (7 / 25)
          (1 / 10) (1 / 10) 40) ∧
      ¬ ODE.IsLyapunovStable (F 40) (transientBoundaryEq (1 / 10) (1 / 10) 40)) ∧
    (M 7 < 0 ∧ (1 / 100 : ℝ) * ((1 / 10) * 7 / (1 / 10)) <
        7 / 25 + 1 / 10 - (1 / 100) * quasiSteadyS (3 / 100) (1 / 10) (1 / 10) ∧
      ODE.IsGloballyAsymptoticallyStableIn (F 7) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))
        (transientBoundaryEq (1 / 10) (1 / 10) 7) ∧
      ¬ ∃ q ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), F 7 q = 0) := by
  intro F M
  have hr : 1 < transientReprodNum (3 / 100) (1 / 10) (1 / 10) /
      transientReprodNum (1 / 100) (7 / 25) (1 / 10) := by norm_num [transientReprodNum_apply]
  have hM_pos : 0 < M 40 := by
    dsimp [M]; norm_num [transientCoexistenceMargin_apply, transientReprodNum_apply]
  have hM_neg : M 7 < 0 := by
    dsimp [M]; norm_num [transientCoexistenceMargin_apply, transientReprodNum_apply]
  have hb_neg : (1 / 100 : ℝ) * ((1 / 10) * 7 / (1 / 10)) <
      7 / 25 + 1 / 10 - (1 / 100) * quasiSteadyS (3 / 100) (1 / 10) (1 / 10) := by
    norm_num [quasiSteadyS_apply]
  have hp1 : (0 : ℝ) < 1 / 10 := by norm_num
  have hp3 : (0 : ℝ) < 3 / 100 := by norm_num
  have hp2 : (0 : ℝ) < 1 / 100 := by norm_num
  exact ⟨by norm_num [transientReprodNum_apply], by norm_num [transientReprodNum_apply], hr,
    ⟨hM_pos, isGloballyAsymptoticallyStableIn_transientCoexistenceEq hp1 hp3 hp2 hp1 hp1
      (by norm_num) hr hM_pos,
      (not_isLyapunovStable_transientBoundaryEq hp1 hp3 hp2 hp1 hp1 hM_pos).2⟩,
    ⟨hM_neg, hb_neg,
      isGloballyAsymptoticallyStableIn_transientBoundaryEq hp1 hp3 hp2 hp1 hp1 (by norm_num) hb_neg,
      (isLocallyAsymptoticallyStable_transientBoundaryEq hp1 hp3 hp2 hp1 hp1 hM_neg).2⟩⟩

end Papers.arxiv_2209_07563

end
