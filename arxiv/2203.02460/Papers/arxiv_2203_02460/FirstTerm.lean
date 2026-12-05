module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nualart, Bhargobjyoti Saikia, "Error
   Distribution Of The Euler Approximation Scheme For Stochastic Volterra Integral Equations",
   arXiv:2203.02460, https://arxiv.org/abs/2203.02460. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02460.EulerRate
public import PaperLib.Probability.CentralLimitTheorem.StableConvergence
public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.StableSlutsky
import PaperLib.Probability.StochasticCalculus.StableMartingaleTransfer
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.BrownianMotion.Filtered
import TauCeti.Probability.BrownianMotion.Integral.Integrable
import TauCeti.Probability.Process.Filtration.Natural
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.TimeMeasure

/-!
# Singular First Term $N^{n,1}_t$: Exact Discretized Variance and Orthogonality

Defines the auxiliary singular Gaussian integral $N^{n,1}_t$ (`\eqref{ene}`, `main.tex:464`) and
modified first term $\widetilde{A}^n_t = \sigma(X_t) N^{n,1}_t$ (`\eqref{A2}`, `main.tex:304`),
and proves the exact discretized variance formula `\eqref{problem}` (`main.tex:472–479`) and its
limit $\kappa_1(\alpha)^2$, together with asymptotic orthogonality against Brownian increments
(`main.tex:481–491`) and across distinct evaluation times $0 \le t_1 < t_2$ (`main.tex:492–509`).
The stable/distributional limit `Proposition first_term`, boundary disproof at $t = 0$, and the
un-discretized Remark (`main.tex:514–520`) are formalized in `FirstTermLimit`.

## Main declarations

* `Papers.arxiv_2203_02460.etaGridNN`: nonnegative real Euler grid $\eta_n(t)$.
* `Papers.arxiv_2203_02460.N_n_1`, `Papers.arxiv_2203_02460.tildeA_firstTerm`: auxiliary
  singular integral $N^{n,1}_t$ and modified first error term $\widetilde{A}^n_t$.
* `Papers.arxiv_2203_02460.integral_psi1_sq_etaGrid_eq`,
  `Papers.arxiv_2203_02460.tendsto_integral_psi1_sq_etaGrid`,
  `Papers.arxiv_2203_02460.tendsto_integral_psi1_etaGrid_Icc`,
  `Papers.arxiv_2203_02460.tendsto_integral_psi1_etaGrid`,
  `Papers.arxiv_2203_02460.tendsto_integral_psi1_etaGrid_mul`: asymptotic variance and
  orthogonality estimates on the Euler grid.

## Source correspondence

* `main.tex` (`arXiv:2203.02460v1`):
  - Section 4.2 `\eqref{ene}` (`L464`): `N_n_1`.
  - Section 4.2 `\eqref{problem}` (`L472–479`): `integral_psi1_sq_etaGrid_eq`,
    `tendsto_integral_psi1_sq_etaGrid`.
  - Section 4.2 (`L481–509`): `tendsto_integral_psi1_etaGrid_Icc`,
    `tendsto_integral_psi1_etaGrid`, `tendsto_integral_psi1_etaGrid_mul`.
-/

namespace Papers.arxiv_2203_02460

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Discretized grid in `ℝ≥0` and definitions of `N_n_1` and `tildeA_firstTerm` -/

/-- Nonnegative Euler discretization grid
$\eta_n(t) = \lfloor n t \rfloor / n \in \mathbb{R}_{\ge 0}$. -/
def etaGridNN (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  ⟨etaGrid n (t : ℝ), etaGrid_nonneg n (t : ℝ)⟩

theorem etaGridNN_def (n : ℕ) (t : ℝ≥0) :
    etaGridNN n t = ⟨etaGrid n (t : ℝ), etaGrid_nonneg n (t : ℝ)⟩ := by rfl

@[simp]
theorem etaGridNN_coe (n : ℕ) (t : ℝ≥0) : (etaGridNN n t : ℝ) = etaGrid n (t : ℝ) := by rfl

@[simp]
theorem etaGridNN_zero (n : ℕ) : etaGridNN n 0 = 0 := by
  apply NNReal.eq
  simp

@[simp]
theorem etaGridNN_zero_step (t : ℝ≥0) : etaGridNN 0 t = 0 := by
  apply NNReal.eq
  simp

theorem etaGridNN_le {n : ℕ} (hn : 0 < n) (t : ℝ≥0) : etaGridNN n t ≤ t :=
  NNReal.coe_le_coe.mp (etaGrid_le hn t.coe_nonneg)

theorem etaGridNN_mono (n : ℕ) {s t : ℝ≥0} (hst : s ≤ t) : etaGridNN n s ≤ etaGridNN n t :=
  NNReal.coe_le_coe.mp (etaGrid_mono n (NNReal.coe_le_coe.mpr hst))

/-- Auxiliary normalized Gaussian integral `\eqref{ene}` (`main.tex:464`):
$N^{n,1}_t = n^{\alpha + 1/2} \int_0^t \psi_{n,1}(s, t)\,dW_s$. -/
def N_n_1 {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (n : ℕ) (α : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (n : ℝ) ^ (α + 1 / 2) *
    hW.itoIntegral (fun s _ ↦ if (s : ℝ) < (t : ℝ) then psi1 n α (s : ℝ) (t : ℝ) else 0) t ω

theorem N_n_1_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (n : ℕ) (α : ℝ) (t : ℝ≥0) (ω : Ω) :
    N_n_1 hW n α t ω = (n : ℝ) ^ (α + 1 / 2) *
      hW.itoIntegral (fun s _ ↦ if (s : ℝ) < (t : ℝ) then psi1 n α (s : ℝ) (t : ℝ) else 0) t ω := by
  rfl

@[simp]
theorem N_n_1_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (n : ℕ) (α : ℝ) (t : ℝ≥0) (ω : Ω) :
    N_n_1 hW n α t ω = (n : ℝ) ^ (α + 1 / 2) *
      hW.itoIntegral (fun s _ ↦ if (s : ℝ) < (t : ℝ) then psi1 n α (s : ℝ) (t : ℝ) else 0) t ω := by
  rfl

/-- Modified first error term `\eqref{A2}` (`main.tex:304`):
$\widetilde{A}^n_t = \sigma(X_t) N^{n,1}_t$. -/
def tildeA_firstTerm {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (n : ℕ) (α : ℝ) (σ : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  σ (X t ω) * N_n_1 hW n α t ω

theorem tildeA_firstTerm_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (n : ℕ) (α : ℝ) (σ : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    tildeA_firstTerm hW n α σ X t ω = σ (X t ω) * N_n_1 hW n α t ω := by rfl

@[simp]
theorem tildeA_firstTerm_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (n : ℕ) (α : ℝ) (σ : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    tildeA_firstTerm hW n α σ X t ω = σ (X t ω) * N_n_1 hW n α t ω := by rfl

/-! ### 2. Exact discretized variance `\eqref{problem}` and asymptotic covariances -/

private lemma intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hfg : ∀ s ∈ Ioo a b, f s = g s) :
    ∫ s in a..b, f s = ∫ s in a..b, g s := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioo hfg

private lemma intervalIntegral_eq_sum_etaGrid {n : ℕ} (hn : 0 < n) (N : ℕ) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 ((N : ℝ) / n)) :
    ∫ s in (0 : ℝ)..((N : ℝ) / n), f s =
      ∑ j ∈ Finset.range N, ∫ s in ((j : ℝ) / n)..(((j + 1 : ℕ) : ℝ) / n), f s := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) / n := by positivity
  let a : ℕ → ℝ := fun j ↦ (j : ℝ) / n
  have ha0 : a 0 = 0 := by simp [a]
  have haN : a N = (N : ℝ) / n := rfl
  have hint : ∀ j < N, IntervalIntegrable f volume (a j) (a (j + 1)) := fun j hj ↦ by
    refine hf.mono_set (uIcc_subset_uIcc ?_ ?_)
    · exact Set.mem_uIcc.mpr (Or.inl ⟨by positivity,
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hj.le) (Nat.cast_nonneg n)⟩)
    · exact Set.mem_uIcc.mpr (Or.inl ⟨by positivity,
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) (Nat.cast_nonneg n)⟩)
  simpa only [ha0, haN] using (intervalIntegral.sum_integral_adjacent_intervals hint).symm

private lemma mul_integral_etaCell_eq {n : ℕ} (hn : 0 < n) (j : ℕ) (f : ℝ → ℝ) :
    (n : ℝ) * ∫ s in ((j : ℝ) / n)..(((j + 1 : ℕ) : ℝ) / n), f ((n : ℝ) * s + -(j : ℝ)) =
      ∫ y in (0 : ℝ)..1, f y := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsub := intervalIntegral.mul_integral_comp_mul_add (a := (j : ℝ) / n)
    (b := ((j + 1 : ℕ) : ℝ) / n) (f := f) (c := (n : ℝ)) (d := -(j : ℝ))
  have ha0 : (n : ℝ) * ((j : ℝ) / n) + -(j : ℝ) = 0 := by field_simp [hn_pos.ne']; ring
  have hb1 : (n : ℝ) * (((j + 1 : ℕ) : ℝ) / n) + -(j : ℝ) = 1 := by
    push_cast; field_simp [hn_pos.ne']; ring
  rwa [ha0, hb1] at hsub

private lemma integral_psi1_sq_cell_eq {n : ℕ} (hn : 0 < n) {α : ℝ} {M j : ℕ} (hj : j < M) :
    (n : ℝ) ^ (2 * α + 1) *
        ∫ s in ((j : ℝ) / n)..(((j + 1 : ℕ) : ℝ) / n), psi1 n α s ((M : ℝ) / n) ^ 2 =
      kappa1Term α (M - 1 - j) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hj1 : ((j : ℝ) / n) ≤ ((j + 1 : ℕ) : ℝ) / n :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hn_pos.le
  let k : ℕ := M - 1 - j
  have hk_eq : M - j = k + 1 := by omega
  have hM_sub : ((M : ℝ) - (j : ℝ)) = ((k + 1 : ℕ) : ℝ) := by
    rw [← hk_eq, Nat.cast_sub hj.le]
  have hpow : (n : ℝ) ^ (2 * α + 1) = (n : ℝ) * (n : ℝ) ^ (2 * α) := by
    rw [add_comm (2 * α) 1, Real.rpow_add hn_pos, Real.rpow_one]
  have hcongr :
      ∫ s in ((j : ℝ) / n)..(((j + 1 : ℕ) : ℝ) / n),
          ((n : ℝ) ^ (2 * α) * psi1 n α s ((M : ℝ) / n) ^ 2) =
        ∫ s in ((j : ℝ) / n)..(((j + 1 : ℕ) : ℝ) / n),
          (((k + 1 : ℕ) : ℝ) ^ α -
            (((k + 1 : ℕ) : ℝ) - ((n : ℝ) * s + -(j : ℝ))) ^ α) ^ 2 := by
    refine intervalIntegral_congr_Ioo hj1 fun s hs ↦ ?_
    have heta : etaGrid n s = (j : ℝ) / n := etaGrid_eq_of_mem_Ico hn hs.1.le hs.2
    have hs_lt_M : s < (M : ℝ) / n :=
      hs.2.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hj) hn_pos.le)
    have hA_nn : 0 ≤ (M : ℝ) / n - (j : ℝ) / n :=
      sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hj.le) hn_pos.le)
    have hB_nn : 0 ≤ (M : ℝ) / n - s := sub_nonneg.mpr hs_lt_M.le
    have hn_sq : (n : ℝ) ^ (2 * α) = ((n : ℝ) ^ α) ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_mul hn_pos.le, mul_comm α 2]
    have hmulA : (n : ℝ) * ((M : ℝ) / n - (j : ℝ) / n) = ((k + 1 : ℕ) : ℝ) := by
      calc (n : ℝ) * ((M : ℝ) / n - (j : ℝ) / n)
          = (M : ℝ) - (j : ℝ) := by field_simp [hn_pos.ne']
        _ = ((k + 1 : ℕ) : ℝ) := hM_sub
    have hmulB :
        (n : ℝ) * ((M : ℝ) / n - s) = ((k + 1 : ℕ) : ℝ) - ((n : ℝ) * s + -(j : ℝ)) := by
      calc (n : ℝ) * ((M : ℝ) / n - s)
          = (M : ℝ) - (j : ℝ) - ((n : ℝ) * s - (j : ℝ)) := by
            field_simp [hn_pos.ne']; ring
        _ = ((k + 1 : ℕ) : ℝ) - ((n : ℝ) * s + -(j : ℝ)) := by rw [hM_sub]; ring
    rw [psi1_def, heta, hn_sq, ← mul_pow, mul_sub, ← Real.mul_rpow hn_pos.le hA_nn,
      ← Real.mul_rpow hn_pos.le hB_nn, hmulA, hmulB]
  rw [hpow, mul_assoc, ← intervalIntegral.integral_const_mul, hcongr]
  have hsub := mul_integral_etaCell_eq hn j
    (fun y : ℝ ↦ (((k + 1 : ℕ) : ℝ) ^ α - (((k + 1 : ℕ) : ℝ) - y) ^ α) ^ 2)
  exact hsub.trans (kappa1Term_def α k).symm

/-- Exact discretized variance identity `\eqref{problem}` (`main.tex:472–479`). -/
theorem integral_psi1_sq_etaGrid_eq {n : ℕ} (hn : 0 < n) {α t : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) :
    (n : ℝ) ^ (2 * α + 1) * ∫ s in (0 : ℝ)..etaGrid n t, psi1 n α s (etaGrid n t) ^ 2 =
      ∑ k ∈ Finset.range (Nat.floor ((n : ℝ) * t)), kappa1Term α k := by
  rw [etaGrid_of_pos hn t]
  have hint : IntervalIntegrable (fun s ↦ psi1 n α s ((Nat.floor ((n : ℝ) * t) : ℝ) / n) ^ 2)
      volume 0 ((Nat.floor ((n : ℝ) * t) : ℝ) / n) :=
    intervalIntegrable_psi1_sq hn hα_lo (by positivity)
  rw [intervalIntegral_eq_sum_etaGrid hn (Nat.floor ((n : ℝ) * t)) hint, Finset.mul_sum]
  have hsum :
      ∑ j ∈ Finset.range (Nat.floor ((n : ℝ) * t)),
          (n : ℝ) ^ (2 * α + 1) *
            ∫ s in ((j : ℝ) / n)..(((j + 1 : ℕ) : ℝ) / n),
              psi1 n α s ((Nat.floor ((n : ℝ) * t) : ℝ) / n) ^ 2 =
        ∑ j ∈ Finset.range (Nat.floor ((n : ℝ) * t)),
          kappa1Term α (Nat.floor ((n : ℝ) * t) - 1 - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact integral_psi1_sq_cell_eq hn (Finset.mem_range.mp hj)
  exact hsum.trans (Finset.sum_range_reflect (kappa1Term α) _)

private lemma tendsto_natFloor_mul_atTop {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ Nat.floor ((n : ℝ) * t)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  obtain ⟨N, hN⟩ := exists_nat_ge ((M : ℝ) / t)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hMn : (M : ℝ) ≤ (n : ℝ) * t := by
    calc (M : ℝ) = ((M : ℝ) / t) * t := (div_mul_cancel₀ (M : ℝ) ht.ne').symm
      _ ≤ (N : ℝ) * t := mul_le_mul_of_nonneg_right hN ht.le
      _ ≤ (n : ℝ) * t := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) ht.le
  exact Nat.le_floor hMn

/-- Limit of the discretized $L^2$-norm `\eqref{problem}` (`main.tex:480`): for $t > 0$,
$n^{2\alpha + 1} \int_0^{\eta_n(t)} \psi_{n,1}(s, \eta_n(t))^2\,ds \to \kappa_1^2(\alpha)$. -/
theorem tendsto_integral_psi1_sq_etaGrid {α t : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2) (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 * α + 1) *
        ∫ s in (0 : ℝ)..etaGrid n t, psi1 n α s (etaGrid n t) ^ 2)
      atTop (𝓝 (kappa1Sq α)) := by
  have hsum : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, kappa1Term α k) atTop (𝓝 (kappa1Sq α)) := by
    rw [kappa1Sq_def]
    exact (summable_kappa1Term hα_hi).hasSum.tendsto_sum_nat
  have hcomp : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (Nat.floor ((n : ℝ) * t)), kappa1Term α k)
      atTop (𝓝 (kappa1Sq α)) :=
    hsum.comp (tendsto_natFloor_mul_atTop ht)
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (integral_psi1_sq_etaGrid_eq hn hα_lo).symm

private lemma intervalIntegrable_abs_psi1 {n : ℕ} (hn : 0 < n) {α u : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) (hu : 0 ≤ u) :
    IntervalIntegrable (fun s ↦ |psi1 n α s u|) volume 0 u := by
  have hsq := intervalIntegrable_psi1_sq hn hα_lo hu
  refine ((intervalIntegrable_const (c := (1 : ℝ))).add hsq).mono_fun'
    (continuous_abs.measurable.comp (measurable_psi1 n α u)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s _
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  nlinarith [sq_nonneg (|psi1 n α s u| - 1), sq_abs (psi1 n α s u)]

private lemma intervalIntegrable_psi1 {n : ℕ} (hn : 0 < n) {α u : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) (hu : 0 ≤ u) :
    IntervalIntegrable (fun s ↦ psi1 n α s u) volume 0 u := by
  refine (intervalIntegrable_abs_psi1 hn hα_lo hu).mono_fun'
    (measurable_psi1 n α u).aestronglyMeasurable ?_
  filter_upwards with s
  rw [Real.norm_eq_abs]

private lemma intervalIntegrable_abs_kappa1_integrand {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (k : ℕ) :
    IntervalIntegrable (fun y : ℝ ↦ |((k + 1 : ℕ) : ℝ) ^ α - (((k + 1 : ℕ) : ℝ) - y) ^ α|)
      volume 0 1 := by
  have hsq := intervalIntegrable_kappa1Term hα_lo k
  have hm : Measurable (fun y : ℝ ↦ |((k + 1 : ℕ) : ℝ) ^ α - (((k + 1 : ℕ) : ℝ) - y) ^ α|) :=
    continuous_abs.measurable.comp
      (measurable_const.sub ((measurable_const.sub measurable_id).pow_const α))
  refine ((intervalIntegrable_const (c := (1 : ℝ))).add hsq).mono_fun'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with y _
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  nlinarith [sq_nonneg (|((k + 1 : ℕ) : ℝ) ^ α - (((k + 1 : ℕ) : ℝ) - y) ^ α| - 1),
    sq_abs (((k + 1 : ℕ) : ℝ) ^ α - (((k + 1 : ℕ) : ℝ) - y) ^ α)]

private lemma integral_abs_psi1_etaGrid_eq {n : ℕ} (hn : 0 < n) {α t : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) :
    (n : ℝ) ^ (α + 1 / 2) * ∫ s in (0 : ℝ)..etaGrid n t, |psi1 n α s (etaGrid n t)| =
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ k ∈ Finset.range (Nat.floor ((n : ℝ) * t)),
        ∫ y in (0 : ℝ)..1, |((k + 1 : ℕ) : ℝ) ^ α - (((k + 1 : ℕ) : ℝ) - y) ^ α| := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [etaGrid_of_pos hn t]
  let M : ℕ := Nat.floor ((n : ℝ) * t)
  have hint : IntervalIntegrable (fun s ↦ |psi1 n α s ((M : ℝ) / n)|) volume 0 ((M : ℝ) / n) :=
    intervalIntegrable_abs_psi1 hn hα_lo (by positivity)
  rw [intervalIntegral_eq_sum_etaGrid hn M hint, Finset.mul_sum]
  have hcell : ∀ j ∈ Finset.range M,
      (n : ℝ) ^ (α + 1 / 2) *
          ∫ s in ((j : ℝ) / n)..(((j + 1 : ℕ) : ℝ) / n), |psi1 n α s ((M : ℝ) / n)| =
        (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          ∫ y in (0 : ℝ)..1,
            |((M - 1 - j + 1 : ℕ) : ℝ) ^ α - (((M - 1 - j + 1 : ℕ) : ℝ) - y) ^ α| := by
    intro j hj
    have hjM : j < M := Finset.mem_range.mp hj
    have hj1 : ((j : ℝ) / n) ≤ ((j + 1 : ℕ) : ℝ) / n :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hn_pos.le
    let k : ℕ := M - 1 - j
    have hk_eq : M - j = k + 1 := by omega
    have hM_sub : ((M : ℝ) - (j : ℝ)) = ((k + 1 : ℕ) : ℝ) := by
      rw [← hk_eq, Nat.cast_sub hjM.le]
    have hpow : (n : ℝ) ^ (α + 1 / 2) = (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) * (n : ℝ) ^ α) := by
      calc (n : ℝ) ^ (α + 1 / 2)
          = (n : ℝ) ^ (-(1 / 2 : ℝ) + (1 + α)) := by congr 1; ring
        _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 + α) := Real.rpow_add hn_pos _ _
        _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ α) := by
            rw [Real.rpow_add hn_pos]
        _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) * (n : ℝ) ^ α) := by rw [Real.rpow_one]
    have hcongr :
        ∫ s in ((j : ℝ) / n)..(((j + 1 : ℕ) : ℝ) / n),
            ((n : ℝ) ^ α * |psi1 n α s ((M : ℝ) / n)|) =
          ∫ s in ((j : ℝ) / n)..(((j + 1 : ℕ) : ℝ) / n),
            |((k + 1 : ℕ) : ℝ) ^ α -
              (((k + 1 : ℕ) : ℝ) - ((n : ℝ) * s + -(j : ℝ))) ^ α| := by
      refine intervalIntegral_congr_Ioo hj1 fun s hs ↦ ?_
      have heta : etaGrid n s = (j : ℝ) / n := etaGrid_eq_of_mem_Ico hn hs.1.le hs.2
      have hs_lt_M : s < (M : ℝ) / n :=
        hs.2.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hjM) hn_pos.le)
      have hA_nn : 0 ≤ (M : ℝ) / n - (j : ℝ) / n :=
        sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hjM.le) hn_pos.le)
      have hB_nn : 0 ≤ (M : ℝ) / n - s := sub_nonneg.mpr hs_lt_M.le
      have hmulA : (n : ℝ) * ((M : ℝ) / n - (j : ℝ) / n) = ((k + 1 : ℕ) : ℝ) := by
        calc (n : ℝ) * ((M : ℝ) / n - (j : ℝ) / n)
            = (M : ℝ) - (j : ℝ) := by field_simp [hn_pos.ne']
          _ = ((k + 1 : ℕ) : ℝ) := hM_sub
      have hmulB :
          (n : ℝ) * ((M : ℝ) / n - s) = ((k + 1 : ℕ) : ℝ) - ((n : ℝ) * s + -(j : ℝ)) := by
        calc (n : ℝ) * ((M : ℝ) / n - s)
            = (M : ℝ) - (j : ℝ) - ((n : ℝ) * s - (j : ℝ)) := by
              field_simp [hn_pos.ne']; ring
          _ = ((k + 1 : ℕ) : ℝ) - ((n : ℝ) * s + -(j : ℝ)) := by rw [hM_sub]; ring
      rw [psi1_def, heta, ← abs_of_nonneg (Real.rpow_nonneg hn_pos.le α), ← abs_mul, mul_sub,
        ← Real.mul_rpow hn_pos.le hA_nn, ← Real.mul_rpow hn_pos.le hB_nn, hmulA, hmulB]
    have hsub := mul_integral_etaCell_eq hn j
      (fun y : ℝ ↦ |((k + 1 : ℕ) : ℝ) ^ α - (((k + 1 : ℕ) : ℝ) - y) ^ α|)
    calc (n : ℝ) ^ (α + 1 / 2) *
          ∫ s in ((j : ℝ) / n)..(((j + 1 : ℕ) : ℝ) / n), |psi1 n α s ((M : ℝ) / n)|
        = (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) * ((n : ℝ) ^ α *
            ∫ s in ((j : ℝ) / n)..(((j + 1 : ℕ) : ℝ) / n), |psi1 n α s ((M : ℝ) / n)|)) := by
          rw [hpow]; ring
      _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) *
            ∫ s in ((j : ℝ) / n)..(((j + 1 : ℕ) : ℝ) / n),
              ((n : ℝ) ^ α * |psi1 n α s ((M : ℝ) / n)|)) := by
          rw [← intervalIntegral.integral_const_mul]
      _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            ∫ y in (0 : ℝ)..1, |((k + 1 : ℕ) : ℝ) ^ α - (((k + 1 : ℕ) : ℝ) - y) ^ α| := by
          rw [hcongr, hsub]
  rw [Finset.sum_congr rfl hcell, ← Finset.mul_sum]
  congr 1
  exact Finset.sum_range_reflect
    (fun k ↦ ∫ y in (0 : ℝ)..1, |((k + 1 : ℕ) : ℝ) ^ α - (((k + 1 : ℕ) : ℝ) - y) ^ α|) M

private lemma rpow_sub_one_le_telescoping {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) ^ (q - 1) ≤ q⁻¹ * (((m + 1 : ℕ) : ℝ) ^ q - (m : ℝ) ^ q) := by
  have hlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ q) (Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :=
    continuousOn_id.rpow_const fun x _ ↦ Or.inr hq0.le
  have hdiff : ∀ x ∈ Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
      HasDerivAt (fun z : ℝ ↦ z ^ q) (q * x ^ (q - 1)) x := fun x hx ↦
    Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt (Nat.cast_nonneg m) hx.1).ne')
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ q)
    (fun x ↦ q * x ^ (q - 1)) hlt hcont hdiff
  have hc_pos : 0 < c := lt_of_le_of_lt (Nat.cast_nonneg m) hc_mem.1
  have hdenom : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
  rw [hdenom, div_one] at hc_eq
  have hc_le : ((m + 1 : ℕ) : ℝ) ^ (q - 1) ≤ c ^ (q - 1) :=
    Real.rpow_le_rpow_of_nonpos hc_pos hc_mem.2.le (sub_nonpos.mpr hq1)
  have hq_le : q * ((m + 1 : ℕ) : ℝ) ^ (q - 1) ≤ ((m + 1 : ℕ) : ℝ) ^ q - (m : ℝ) ^ q := by
    calc q * ((m + 1 : ℕ) : ℝ) ^ (q - 1) ≤ q * c ^ (q - 1) := mul_le_mul_of_nonneg_left hc_le hq0.le
      _ = ((m + 1 : ℕ) : ℝ) ^ q - (m : ℝ) ^ q := hc_eq
  calc ((m + 1 : ℕ) : ℝ) ^ (q - 1)
      = q⁻¹ * (q * ((m + 1 : ℕ) : ℝ) ^ (q - 1)) := by field_simp [hq0.ne']
    _ ≤ q⁻¹ * (((m + 1 : ℕ) : ℝ) ^ q - (m : ℝ) ^ q) :=
        mul_le_mul_of_nonneg_left hq_le (inv_nonneg.mpr hq0.le)

private lemma sum_abs_kappa1_le {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    (N : ℕ) :
    let q := max α (1 / 4 : ℝ)
    let C₀ := ∫ y in (0 : ℝ)..1, |((1 : ℕ) : ℝ) ^ α - (((1 : ℕ) : ℝ) - y) ^ α|
    ∑ k ∈ Finset.range N,
        ∫ y in (0 : ℝ)..1, |((k + 1 : ℕ) : ℝ) ^ α - (((k + 1 : ℕ) : ℝ) - y) ^ α| ≤
      C₀ + |α| * q⁻¹ * (N : ℝ) ^ q := by
  intro q C₀
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) (le_max_right α (1 / 4 : ℝ))
  have hq_lt1 : q < 1 := max_lt (by linarith) (by norm_num)
  have hα_le_q : α ≤ q := le_max_left _ _
  have hC₀_nn : 0 ≤ C₀ := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  cases N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, Real.zero_rpow hq0.ne',
      mul_zero, add_zero]
    exact hC₀_nn
  | succ N' =>
    rw [Finset.sum_range_succ']
    have hsucc : ∀ m ∈ Finset.range N',
        ∫ y in (0 : ℝ)..1,
            |((m + 1 + 1 : ℕ) : ℝ) ^ α - (((m + 1 + 1 : ℕ) : ℝ) - y) ^ α| ≤
          |α| * q⁻¹ * (((m + 1 : ℕ) : ℝ) ^ q - (m : ℝ) ^ q) := by
      intro m _
      have hint_m := intervalIntegrable_abs_kappa1_integrand hα_lo (m + 1)
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hm1_ge : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by norm_cast; omega
      have hmono := intervalIntegral_mono_Ioo zero_le_one hint_m
        (intervalIntegrable_const (c := |α| * ((m + 1 : ℕ) : ℝ) ^ (q - 1))) ?_
      · have hle_const : ∫ y in (0 : ℝ)..1,
            |((m + 1 + 1 : ℕ) : ℝ) ^ α - (((m + 1 + 1 : ℕ) : ℝ) - y) ^ α| ≤
            |α| * ((m + 1 : ℕ) : ℝ) ^ (q - 1) := by
          simpa using hmono
        refine hle_const.trans ?_
        calc |α| * ((m + 1 : ℕ) : ℝ) ^ (q - 1)
            ≤ |α| * (q⁻¹ * (((m + 1 : ℕ) : ℝ) ^ q - (m : ℝ) ^ q)) :=
              mul_le_mul_of_nonneg_left
                (rpow_sub_one_le_telescoping hq0 hq_lt1.le m) (abs_nonneg α)
          _ = |α| * q⁻¹ * (((m + 1 : ℕ) : ℝ) ^ q - (m : ℝ) ^ q) := by ring
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        have hmy_pos : 0 < ((m + 1 + 1 : ℕ) : ℝ) - y := by
          push_cast; linarith [hy.2, hm1_ge]
        have hm2_pos : (0 : ℝ) < ((m + 1 + 1 : ℕ) : ℝ) := by positivity
        have hmv := abs_rpow_sub_rpow_le' (α := α) (by linarith) hmy_pos hm2_pos
        rw [min_eq_left (by linarith [hy.1]), sub_sub_cancel, abs_of_nonneg hy.1.le] at hmv
        have hpow_my : (((m + 1 + 1 : ℕ) : ℝ) - y) ^ (α - 1) ≤ ((m + 1 : ℕ) : ℝ) ^ (α - 1) :=
          Real.rpow_le_rpow_of_nonpos hm1_pos (by push_cast; linarith [hy.2]) (by linarith)
        have hpow_q : ((m + 1 : ℕ) : ℝ) ^ (α - 1) ≤ ((m + 1 : ℕ) : ℝ) ^ (q - 1) :=
          Real.rpow_le_rpow_of_exponent_le hm1_ge (by linarith)
        calc |((m + 1 + 1 : ℕ) : ℝ) ^ α - (((m + 1 + 1 : ℕ) : ℝ) - y) ^ α|
            ≤ |α| * (((m + 1 + 1 : ℕ) : ℝ) - y) ^ (α - 1) * y := hmv
          _ ≤ |α| * ((m + 1 : ℕ) : ℝ) ^ (q - 1) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hpow_my.trans hpow_q) (abs_nonneg α))
                hy.2.le hy.1.le (mul_nonneg (abs_nonneg α) (Real.rpow_nonneg hm1_pos.le _))
          _ = |α| * ((m + 1 : ℕ) : ℝ) ^ (q - 1) := mul_one _
    have htel : ∑ m ∈ Finset.range N', (((m + 1 : ℕ) : ℝ) ^ q - (m : ℝ) ^ q) =
        (N' : ℝ) ^ q - (0 : ℝ) ^ q := by
      simpa only [Nat.cast_zero] using Finset.sum_range_sub (fun m : ℕ ↦ (m : ℝ) ^ q) N'
    have hsum_le : ∑ m ∈ Finset.range N',
          ∫ y in (0 : ℝ)..1,
            |((m + 1 + 1 : ℕ) : ℝ) ^ α - (((m + 1 + 1 : ℕ) : ℝ) - y) ^ α| ≤
        |α| * q⁻¹ * ((N' + 1 : ℕ) : ℝ) ^ q := by
      calc ∑ m ∈ Finset.range N',
              ∫ y in (0 : ℝ)..1,
                |((m + 1 + 1 : ℕ) : ℝ) ^ α - (((m + 1 + 1 : ℕ) : ℝ) - y) ^ α|
          ≤ ∑ m ∈ Finset.range N', |α| * q⁻¹ * (((m + 1 : ℕ) : ℝ) ^ q - (m : ℝ) ^ q) :=
            Finset.sum_le_sum hsucc
        _ = |α| * q⁻¹ * ∑ m ∈ Finset.range N', (((m + 1 : ℕ) : ℝ) ^ q - (m : ℝ) ^ q) :=
            (Finset.mul_sum _ _ _).symm
        _ = |α| * q⁻¹ * (N' : ℝ) ^ q := by rw [htel, Real.zero_rpow hq0.ne', sub_zero]
        _ ≤ |α| * q⁻¹ * ((N' + 1 : ℕ) : ℝ) ^ q := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg α) (inv_nonneg.mpr hq0.le))
            exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ N') hq0.le
    calc (∑ m ∈ Finset.range N',
            ∫ y in (0 : ℝ)..1,
              |((m + 1 + 1 : ℕ) : ℝ) ^ α - (((m + 1 + 1 : ℕ) : ℝ) - y) ^ α|) +
          C₀
        ≤ |α| * q⁻¹ * ((N' + 1 : ℕ) : ℝ) ^ q + C₀ := add_le_add hsum_le le_rfl
      _ = C₀ + |α| * q⁻¹ * ((N' + 1 : ℕ) : ℝ) ^ q := add_comm _ _

/-- Asymptotic orthogonality against Brownian increments on `[a, b]` (`main.tex:481–491`):
for $t \ge 0$ and $0 \le a \le b$,
$n^{\alpha + 1/2} \int_{a \wedge \eta_n(t)}^{b \wedge \eta_n(t)}
\psi_{n,1}(s, \eta_n(t))\,ds \to 0$. -/
theorem tendsto_integral_psi1_etaGrid_Icc {α : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2) {t a b : ℝ}
    (ht : 0 ≤ t) (ha : 0 ≤ a) (hab : a ≤ b) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α + 1 / 2) *
        ∫ s in min a (etaGrid n t)..min b (etaGrid n t), psi1 n α s (etaGrid n t))
      atTop (𝓝 0) := by
  let q : ℝ := max α (1 / 4 : ℝ)
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) (le_max_right α (1 / 4 : ℝ))
  have hq_lt : q < 1 / 2 := max_lt hα_hi (by norm_num)
  let C₀ : ℝ := ∫ y in (0 : ℝ)..1, |((1 : ℕ) : ℝ) ^ α - (((1 : ℕ) : ℝ) - y) ^ α|
  let B : ℕ → ℝ := fun n ↦
    C₀ * (n : ℝ) ^ (-(1 / 2 : ℝ)) + |α| * q⁻¹ * t ^ q * (n : ℝ) ^ (q - 1 / 2)
  have hB1 : Tendsto (fun n : ℕ ↦ C₀ * (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 (C₀ * 0)) :=
    tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop)
  have hB2 : Tendsto (fun n : ℕ ↦ |α| * q⁻¹ * t ^ q * (n : ℝ) ^ (q - 1 / 2))
      atTop (𝓝 (|α| * q⁻¹ * t ^ q * 0)) := by
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 - q))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hq_lt)).comp tendsto_natCast_atTop_atTop
    have heq : ∀ n : ℕ, (n : ℝ) ^ (q - 1 / 2) = (n : ℝ) ^ (-(1 / 2 - q)) := fun n ↦ by
      congr 1; ring
    simp_rw [heq]
    exact tendsto_const_nhds.mul hpow
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using hB1.add hB2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [neg_zero] using hB_lim.neg)
    hB_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have heta_nn : 0 ≤ etaGrid n t := etaGrid_nonneg n t
    have ha'_nn : 0 ≤ min a (etaGrid n t) := le_min ha heta_nn
    have ha'b' : min a (etaGrid n t) ≤ min b (etaGrid n t) := min_le_min_right _ hab
    have hb'_le : min b (etaGrid n t) ≤ etaGrid n t := min_le_right _ _
    have hint_abs := intervalIntegrable_abs_psi1 hn hα_lo heta_nn
    have habs_int :
        |∫ s in min a (etaGrid n t)..min b (etaGrid n t), psi1 n α s (etaGrid n t)| ≤
          ∫ s in (0 : ℝ)..etaGrid n t, |psi1 n α s (etaGrid n t)| := by
      calc |∫ s in min a (etaGrid n t)..min b (etaGrid n t), psi1 n α s (etaGrid n t)|
          ≤ ∫ s in min a (etaGrid n t)..min b (etaGrid n t), |psi1 n α s (etaGrid n t)| :=
            intervalIntegral.abs_integral_le_integral_abs ha'b'
        _ ≤ ∫ s in (0 : ℝ)..etaGrid n t, |psi1 n α s (etaGrid n t)| :=
            intervalIntegral.integral_mono_interval ha'_nn ha'b' hb'_le
              (ae_of_all _ fun _ ↦ abs_nonneg _) hint_abs
    have hfl_le : ((Nat.floor ((n : ℝ) * t) : ℝ)) ^ q ≤ t ^ q * (n : ℝ) ^ q := by
      calc ((Nat.floor ((n : ℝ) * t) : ℝ)) ^ q
          ≤ ((n : ℝ) * t) ^ q :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (mul_nonneg hn_pos.le ht)) hq0.le
        _ = (t * (n : ℝ)) ^ q := by rw [mul_comm]
        _ = t ^ q * (n : ℝ) ^ q := Real.mul_rpow ht hn_pos.le
    have hbd : |(n : ℝ) ^ (α + 1 / 2) *
          ∫ s in min a (etaGrid n t)..min b (etaGrid n t), psi1 n α s (etaGrid n t)| ≤ B n := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
      calc (n : ℝ) ^ (α + 1 / 2) *
            |∫ s in min a (etaGrid n t)..min b (etaGrid n t), psi1 n α s (etaGrid n t)|
          ≤ (n : ℝ) ^ (α + 1 / 2) *
              ∫ s in (0 : ℝ)..etaGrid n t, |psi1 n α s (etaGrid n t)| :=
            mul_le_mul_of_nonneg_left habs_int (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ k ∈ Finset.range (Nat.floor ((n : ℝ) * t)),
              ∫ y in (0 : ℝ)..1, |((k + 1 : ℕ) : ℝ) ^ α - (((k + 1 : ℕ) : ℝ) - y) ^ α| :=
            integral_abs_psi1_etaGrid_eq hn hα_lo
        _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) *
              (C₀ + |α| * q⁻¹ * ((Nat.floor ((n : ℝ) * t) : ℝ)) ^ q) :=
            mul_le_mul_of_nonneg_left
              (sum_abs_kappa1_le hα_lo hα_hi (Nat.floor ((n : ℝ) * t)))
              (Real.rpow_nonneg hn_pos.le _)
        _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (C₀ + |α| * q⁻¹ * (t ^ q * (n : ℝ) ^ q)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hfl_le
              (mul_nonneg (abs_nonneg α) (inv_nonneg.mpr hq0.le))))
              (Real.rpow_nonneg hn_pos.le _)
        _ = C₀ * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
              |α| * q⁻¹ * t ^ q * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ q) := by ring
        _ = B n := by
            have hnr : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ q = (n : ℝ) ^ (q - 1 / 2) := by
              rw [← Real.rpow_add hn_pos]; congr 1; ring
            rw [hnr]
    exact (abs_le.mp hbd).1
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have heta_nn : 0 ≤ etaGrid n t := etaGrid_nonneg n t
    have ha'_nn : 0 ≤ min a (etaGrid n t) := le_min ha heta_nn
    have ha'b' : min a (etaGrid n t) ≤ min b (etaGrid n t) := min_le_min_right _ hab
    have hb'_le : min b (etaGrid n t) ≤ etaGrid n t := min_le_right _ _
    have hint_abs := intervalIntegrable_abs_psi1 hn hα_lo heta_nn
    have habs_int :
        |∫ s in min a (etaGrid n t)..min b (etaGrid n t), psi1 n α s (etaGrid n t)| ≤
          ∫ s in (0 : ℝ)..etaGrid n t, |psi1 n α s (etaGrid n t)| := by
      calc |∫ s in min a (etaGrid n t)..min b (etaGrid n t), psi1 n α s (etaGrid n t)|
          ≤ ∫ s in min a (etaGrid n t)..min b (etaGrid n t), |psi1 n α s (etaGrid n t)| :=
            intervalIntegral.abs_integral_le_integral_abs ha'b'
        _ ≤ ∫ s in (0 : ℝ)..etaGrid n t, |psi1 n α s (etaGrid n t)| :=
            intervalIntegral.integral_mono_interval ha'_nn ha'b' hb'_le
              (ae_of_all _ fun _ ↦ abs_nonneg _) hint_abs
    have hfl_le : ((Nat.floor ((n : ℝ) * t) : ℝ)) ^ q ≤ t ^ q * (n : ℝ) ^ q := by
      calc ((Nat.floor ((n : ℝ) * t) : ℝ)) ^ q
          ≤ ((n : ℝ) * t) ^ q :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (mul_nonneg hn_pos.le ht)) hq0.le
        _ = (t * (n : ℝ)) ^ q := by rw [mul_comm]
        _ = t ^ q * (n : ℝ) ^ q := Real.mul_rpow ht hn_pos.le
    have hbd : |(n : ℝ) ^ (α + 1 / 2) *
          ∫ s in min a (etaGrid n t)..min b (etaGrid n t), psi1 n α s (etaGrid n t)| ≤ B n := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
      calc (n : ℝ) ^ (α + 1 / 2) *
            |∫ s in min a (etaGrid n t)..min b (etaGrid n t), psi1 n α s (etaGrid n t)|
          ≤ (n : ℝ) ^ (α + 1 / 2) *
              ∫ s in (0 : ℝ)..etaGrid n t, |psi1 n α s (etaGrid n t)| :=
            mul_le_mul_of_nonneg_left habs_int (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ k ∈ Finset.range (Nat.floor ((n : ℝ) * t)),
              ∫ y in (0 : ℝ)..1, |((k + 1 : ℕ) : ℝ) ^ α - (((k + 1 : ℕ) : ℝ) - y) ^ α| :=
          integral_abs_psi1_etaGrid_eq hn hα_lo
        _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) *
              (C₀ + |α| * q⁻¹ * ((Nat.floor ((n : ℝ) * t) : ℝ)) ^ q) :=
          mul_le_mul_of_nonneg_left
            (sum_abs_kappa1_le hα_lo hα_hi (Nat.floor ((n : ℝ) * t)))
            (Real.rpow_nonneg hn_pos.le _)
        _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (C₀ + |α| * q⁻¹ * (t ^ q * (n : ℝ) ^ q)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hfl_le
              (mul_nonneg (abs_nonneg α) (inv_nonneg.mpr hq0.le))))
              (Real.rpow_nonneg hn_pos.le _)
        _ = C₀ * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
              |α| * q⁻¹ * t ^ q * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ q) := by ring
        _ = B n := by
            have hnr : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ q = (n : ℝ) ^ (q - 1 / 2) := by
              rw [← Real.rpow_add hn_pos]; congr 1; ring
            rw [hnr]
    exact (abs_le.mp hbd).2

/-- Specialization of `tendsto_integral_psi1_etaGrid_Icc` to $[0, b]$ (`a = 0`). -/
theorem tendsto_integral_psi1_etaGrid {α : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2) {t b : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α + 1 / 2) *
        ∫ s in (0 : ℝ)..min b (etaGrid n t), psi1 n α s (etaGrid n t))
      atTop (𝓝 0) := by
  simpa only [min_eq_left (etaGrid_nonneg _ t)] using
    tendsto_integral_psi1_etaGrid_Icc hα_lo hα_hi ht le_rfl hb

private noncomputable def covTerm (α : ℝ) (d k : ℕ) : ℝ :=
  ∫ y in (0 : ℝ)..1,
    |((d + k + 1 : ℕ) : ℝ) ^ α - (((d + k + 1 : ℕ) : ℝ) - y) ^ α| *
      |((k + 1 : ℕ) : ℝ) ^ α - (((k + 1 : ℕ) : ℝ) - y) ^ α|

private lemma covTerm_integrand_le_Ioo {α : ℝ} (hα : α ≤ 1) (d k : ℕ) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    |((d + k + 1 : ℕ) : ℝ) ^ α - (((d + k + 1 : ℕ) : ℝ) - y) ^ α| *
        |((k + 1 : ℕ) : ℝ) ^ α - (((k + 1 : ℕ) : ℝ) - y) ^ α| ≤
      (((k + 1 : ℕ) : ℝ) ^ α - (((k + 1 : ℕ) : ℝ) - y) ^ α) ^ 2 := by
  have hs_lt : (d : ℝ) < ((d + k + 1 : ℕ) : ℝ) - y := by push_cast; linarith [hy.2]
  have hst : ((d + k + 1 : ℕ) : ℝ) - y ≤ ((d + k + 1 : ℕ) : ℝ) := by linarith [hy.1]
  have hle := abs_sub_rpow_sub_le_of_le hα (Nat.cast_nonneg d) hs_lt hst
  have h1 : ((d + k + 1 : ℕ) : ℝ) - (d : ℝ) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  have h2 : ((d + k + 1 : ℕ) : ℝ) - y - (d : ℝ) = ((k + 1 : ℕ) : ℝ) - y := by push_cast; ring
  rw [h1, h2] at hle
  simp only [sub_zero] at hle
  rw [← sq_abs (((k + 1 : ℕ) : ℝ) ^ α - (((k + 1 : ℕ) : ℝ) - y) ^ α), sq]
  exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

private lemma intervalIntegrable_covTerm {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    (d k : ℕ) :
    IntervalIntegrable (fun y : ℝ ↦
      |((d + k + 1 : ℕ) : ℝ) ^ α - (((d + k + 1 : ℕ) : ℝ) - y) ^ α| *
        |((k + 1 : ℕ) : ℝ) ^ α - (((k + 1 : ℕ) : ℝ) - y) ^ α|) volume 0 1 := by
  have hm1 : Measurable (fun y : ℝ ↦
      |((d + k + 1 : ℕ) : ℝ) ^ α - (((d + k + 1 : ℕ) : ℝ) - y) ^ α|) :=
    continuous_abs.measurable.comp
      (measurable_const.sub ((measurable_const.sub measurable_id).pow_const α))
  have hm2 : Measurable (fun y : ℝ ↦ |((k + 1 : ℕ) : ℝ) ^ α - (((k + 1 : ℕ) : ℝ) - y) ^ α|) :=
    continuous_abs.measurable.comp
      (measurable_const.sub ((measurable_const.sub measurable_id).pow_const α))
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (intervalIntegrable_kappa1Term hα_lo k)).mono' (hm1.mul hm2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
  exact covTerm_integrand_le_Ioo (by linarith) d k hy

private lemma covTerm_nonneg (α : ℝ) (d k : ℕ) : 0 ≤ covTerm α d k :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)

private lemma covTerm_le_kappa1Term {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    (d k : ℕ) : covTerm α d k ≤ kappa1Term α k := by
  rw [covTerm, kappa1Term_def]
  refine intervalIntegral_mono_Ioo zero_le_one (intervalIntegrable_covTerm hα_lo hα_hi d k)
    (intervalIntegrable_kappa1Term hα_lo k) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  exact covTerm_integrand_le_Ioo (by linarith) d k hy

private lemma tendsto_covTerm_atTop {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    (k : ℕ) {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) :
    Tendsto (fun n ↦ covTerm α (d n) k) atTop (𝓝 0) := by
  let I_k : ℝ := ∫ y in (0 : ℝ)..1, |((k + 1 : ℕ) : ℝ) ^ α - (((k + 1 : ℕ) : ℝ) - y) ^ α|
  have hI_k_nn : 0 ≤ I_k := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  have hpow : Tendsto (fun n ↦ |α| * ((d n : ℝ)) ^ (α - 1) * I_k) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (-(1 - α))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (sub_pos.mpr (by linarith))
    have h2 : Tendsto (fun n : ℕ ↦ ((d n : ℝ)) ^ (α - 1)) atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ ((d n : ℝ)) ^ (α - 1)) =
          fun n : ℕ ↦ ((d n : ℝ)) ^ (-(1 - α)) := by
        ext n; congr 1; ring
      rw [heq]
      exact h1.comp (tendsto_natCast_atTop_atTop.comp hd)
    simpa only [mul_zero, zero_mul] using (tendsto_const_nhds.mul h2).mul_const I_k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
    (.of_forall fun n ↦ covTerm_nonneg α (d n) k) ?_
  filter_upwards [hd (eventually_ge_atTop 1)] with n hdn
  have hd_pos : (0 : ℝ) < (d n : ℝ) := Nat.cast_pos.mpr hdn
  have hint_abs := (intervalIntegrable_abs_kappa1_integrand hα_lo k).const_mul
    (|α| * ((d n : ℝ)) ^ (α - 1))
  refine (intervalIntegral_mono_Ioo zero_le_one (intervalIntegrable_covTerm hα_lo hα_hi (d n) k)
    hint_abs ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have h1_pos : 0 < ((d n + k + 1 : ℕ) : ℝ) - y := by push_cast; linarith [hy.2]
    have h2_pos : 0 < ((d n + k + 1 : ℕ) : ℝ) := by positivity
    have hmv := abs_rpow_sub_rpow_le' (α := α) (by linarith) h1_pos h2_pos
    rw [min_eq_left (by linarith [hy.1]), sub_sub_cancel, abs_of_nonneg hy.1.le] at hmv
    have hd_le : (d n : ℝ) ≤ ((d n + k + 1 : ℕ) : ℝ) - y := by push_cast; linarith [hy.2]
    have hpow_le : (((d n + k + 1 : ℕ) : ℝ) - y) ^ (α - 1) ≤ ((d n : ℝ)) ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos hd_pos hd_le (by linarith)
    have hfac : |((d n + k + 1 : ℕ) : ℝ) ^ α - (((d n + k + 1 : ℕ) : ℝ) - y) ^ α| ≤
        |α| * ((d n : ℝ)) ^ (α - 1) := by
      calc |((d n + k + 1 : ℕ) : ℝ) ^ α - (((d n + k + 1 : ℕ) : ℝ) - y) ^ α|
          ≤ |α| * (((d n + k + 1 : ℕ) : ℝ) - y) ^ (α - 1) * y := hmv
        _ ≤ |α| * ((d n : ℝ)) ^ (α - 1) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (abs_nonneg α)) hy.2.le hy.1.le
              (mul_nonneg (abs_nonneg α) (Real.rpow_nonneg hd_pos.le _))
        _ = |α| * ((d n : ℝ)) ^ (α - 1) := mul_one _
    exact mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
  · rw [intervalIntegral.integral_const_mul, mul_assoc]

private lemma intervalIntegrable_psi1_mul {n : ℕ} (hn : 0 < n) {α u₁ u₂ : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) (hu₁ : 0 ≤ u₁) (hu₁₂ : u₁ ≤ u₂) :
    IntervalIntegrable (fun s ↦ psi1 n α s u₁ * psi1 n α s u₂) volume 0 u₁ := by
  have hi1 := intervalIntegrable_psi1_sq hn hα_lo hu₁
  have hi2 := (intervalIntegrable_psi1_sq hn hα_lo (hu₁.trans hu₁₂)).mono_set
    (uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨hu₁, hu₁₂⟩)))
  refine (hi1.add hi2).mono_fun'
    ((measurable_psi1 n α u₁).mul (measurable_psi1 n α u₂)).aestronglyMeasurable ?_
  filter_upwards with s
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|psi1 n α s u₁| - |psi1 n α s u₂|), sq_abs (psi1 n α s u₁),
    sq_abs (psi1 n α s u₂)]

private lemma abs_integral_psi1_mul_etaGrid_le {n : ℕ} (hn : 0 < n) {α t₁ t₂ : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) (_ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    let N₁ := Nat.floor ((n : ℝ) * t₁)
    let N₂ := Nat.floor ((n : ℝ) * t₂)
    |(n : ℝ) ^ (2 * α + 1) *
        ∫ s in (0 : ℝ)..etaGrid n t₁, psi1 n α s (etaGrid n t₁) * psi1 n α s (etaGrid n t₂)| ≤
      ∑ k ∈ Finset.range N₁, covTerm α (N₂ - N₁) k := by
  intro N₁ N₂
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN₁₂ : N₁ ≤ N₂ := Nat.floor_mono (mul_le_mul_of_nonneg_left ht₁₂ hn_pos.le)
  have heta₁ : etaGrid n t₁ = (N₁ : ℝ) / n := etaGrid_of_pos hn t₁
  have heta₂ : etaGrid n t₂ = (N₂ : ℝ) / n := etaGrid_of_pos hn t₂
  have heta₁_nn : 0 ≤ etaGrid n t₁ := etaGrid_nonneg n t₁
  have heta₁₂ : etaGrid n t₁ ≤ etaGrid n t₂ := etaGrid_mono n ht₁₂
  have hint_prod := intervalIntegrable_psi1_mul hn hα_lo heta₁_nn heta₁₂
  have hint_abs : IntervalIntegrable (fun s ↦ |psi1 n α s (etaGrid n t₁) *
      psi1 n α s (etaGrid n t₂)|) volume 0 (etaGrid n t₁) := hint_prod.abs
  have h1 : |(n : ℝ) ^ (2 * α + 1) *
        ∫ s in (0 : ℝ)..etaGrid n t₁, psi1 n α s (etaGrid n t₁) * psi1 n α s (etaGrid n t₂)| ≤
      (n : ℝ) ^ (2 * α + 1) *
        ∫ s in (0 : ℝ)..etaGrid n t₁, |psi1 n α s (etaGrid n t₁) * psi1 n α s (etaGrid n t₂)| := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs heta₁_nn)
      (Real.rpow_nonneg hn_pos.le _)
  refine h1.trans_eq ?_
  rw [heta₁, heta₂] at hint_abs ⊢
  rw [intervalIntegral_eq_sum_etaGrid hn N₁ hint_abs, Finset.mul_sum]
  have hcell : ∀ j ∈ Finset.range N₁,
      (n : ℝ) ^ (2 * α + 1) *
          ∫ s in ((j : ℝ) / n)..(((j + 1 : ℕ) : ℝ) / n),
            |psi1 n α s ((N₁ : ℝ) / n) * psi1 n α s ((N₂ : ℝ) / n)| =
        covTerm α (N₂ - N₁) (N₁ - 1 - j) := by
    intro j hj
    have hjN₁ : j < N₁ := Finset.mem_range.mp hj
    have hjN₂ : j < N₂ := lt_of_lt_of_le hjN₁ hN₁₂
    have hj1 : ((j : ℝ) / n) ≤ ((j + 1 : ℕ) : ℝ) / n :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hn_pos.le
    let k : ℕ := N₁ - 1 - j
    let d : ℕ := N₂ - N₁
    have hk_eq : N₁ - j = k + 1 := by omega
    have hdk_eq : N₂ - j = d + k + 1 := by omega
    have hN₁_sub : ((N₁ : ℝ) - (j : ℝ)) = ((k + 1 : ℕ) : ℝ) := by
      rw [← hk_eq, Nat.cast_sub hjN₁.le]
    have hN₂_sub : ((N₂ : ℝ) - (j : ℝ)) = ((d + k + 1 : ℕ) : ℝ) := by
      rw [← hdk_eq, Nat.cast_sub hjN₂.le]
    have hpow : (n : ℝ) ^ (2 * α + 1) = (n : ℝ) * ((n : ℝ) ^ α * (n : ℝ) ^ α) := by
      calc (n : ℝ) ^ (2 * α + 1)
          = (n : ℝ) ^ (1 + (α + α)) := by congr 1; ring
        _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (α + α) := Real.rpow_add hn_pos _ _
        _ = (n : ℝ) * ((n : ℝ) ^ α * (n : ℝ) ^ α) := by
            rw [Real.rpow_one, Real.rpow_add hn_pos]
    have hcongr :
        ∫ s in ((j : ℝ) / n)..(((j + 1 : ℕ) : ℝ) / n),
            ((n : ℝ) ^ α * (n : ℝ) ^ α *
              |psi1 n α s ((N₁ : ℝ) / n) * psi1 n α s ((N₂ : ℝ) / n)|) =
          ∫ s in ((j : ℝ) / n)..(((j + 1 : ℕ) : ℝ) / n),
            |((d + k + 1 : ℕ) : ℝ) ^ α -
                (((d + k + 1 : ℕ) : ℝ) - ((n : ℝ) * s + -(j : ℝ))) ^ α| *
              |((k + 1 : ℕ) : ℝ) ^ α -
                (((k + 1 : ℕ) : ℝ) - ((n : ℝ) * s + -(j : ℝ))) ^ α| := by
      refine intervalIntegral_congr_Ioo hj1 fun s hs ↦ ?_
      have heta : etaGrid n s = (j : ℝ) / n := etaGrid_eq_of_mem_Ico hn hs.1.le hs.2
      have hs_lt_N₁ : s < (N₁ : ℝ) / n :=
        hs.2.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hjN₁) hn_pos.le)
      have hs_lt_N₂ : s < (N₂ : ℝ) / n :=
        hs.2.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hjN₂) hn_pos.le)
      have hA₁ : 0 ≤ (N₁ : ℝ) / n - (j : ℝ) / n :=
        sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hjN₁.le) hn_pos.le)
      have hB₁ : 0 ≤ (N₁ : ℝ) / n - s := sub_nonneg.mpr hs_lt_N₁.le
      have hA₂ : 0 ≤ (N₂ : ℝ) / n - (j : ℝ) / n :=
        sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hjN₂.le) hn_pos.le)
      have hB₂ : 0 ≤ (N₂ : ℝ) / n - s := sub_nonneg.mpr hs_lt_N₂.le
      have hmulA₁ : (n : ℝ) * ((N₁ : ℝ) / n - (j : ℝ) / n) = ((k + 1 : ℕ) : ℝ) := by
        calc (n : ℝ) * ((N₁ : ℝ) / n - (j : ℝ) / n) = (N₁ : ℝ) - (j : ℝ) := by
              field_simp [hn_pos.ne']
          _ = ((k + 1 : ℕ) : ℝ) := hN₁_sub
      have hmulB₁ :
          (n : ℝ) * ((N₁ : ℝ) / n - s) = ((k + 1 : ℕ) : ℝ) - ((n : ℝ) * s + -(j : ℝ)) := by
        calc (n : ℝ) * ((N₁ : ℝ) / n - s) = (N₁ : ℝ) - (j : ℝ) - ((n : ℝ) * s - (j : ℝ)) := by
              field_simp [hn_pos.ne']; ring
          _ = ((k + 1 : ℕ) : ℝ) - ((n : ℝ) * s + -(j : ℝ)) := by rw [hN₁_sub]; ring
      have hmulA₂ : (n : ℝ) * ((N₂ : ℝ) / n - (j : ℝ) / n) = ((d + k + 1 : ℕ) : ℝ) := by
        calc (n : ℝ) * ((N₂ : ℝ) / n - (j : ℝ) / n) = (N₂ : ℝ) - (j : ℝ) := by
              field_simp [hn_pos.ne']
          _ = ((d + k + 1 : ℕ) : ℝ) := hN₂_sub
      have hmulB₂ :
          (n : ℝ) * ((N₂ : ℝ) / n - s) = ((d + k + 1 : ℕ) : ℝ) - ((n : ℝ) * s + -(j : ℝ)) := by
        calc (n : ℝ) * ((N₂ : ℝ) / n - s) = (N₂ : ℝ) - (j : ℝ) - ((n : ℝ) * s - (j : ℝ)) := by
              field_simp [hn_pos.ne']; ring
          _ = ((d + k + 1 : ℕ) : ℝ) - ((n : ℝ) * s + -(j : ℝ)) := by rw [hN₂_sub]; ring
      have hn_abs : |(n : ℝ) ^ α| = (n : ℝ) ^ α := abs_of_nonneg (Real.rpow_nonneg hn_pos.le α)
      have hf₁ : (n : ℝ) ^ α * |psi1 n α s ((N₁ : ℝ) / n)| =
          |((k + 1 : ℕ) : ℝ) ^ α - (((k + 1 : ℕ) : ℝ) - ((n : ℝ) * s + -(j : ℝ))) ^ α| := by
        rw [psi1_def, heta, ← hn_abs, ← abs_mul, mul_sub, ← Real.mul_rpow hn_pos.le hA₁,
          ← Real.mul_rpow hn_pos.le hB₁, hmulA₁, hmulB₁]
      have hf₂ : (n : ℝ) ^ α * |psi1 n α s ((N₂ : ℝ) / n)| =
          |((d + k + 1 : ℕ) : ℝ) ^ α -
            (((d + k + 1 : ℕ) : ℝ) - ((n : ℝ) * s + -(j : ℝ))) ^ α| := by
        rw [psi1_def, heta, ← hn_abs, ← abs_mul, mul_sub, ← Real.mul_rpow hn_pos.le hA₂,
          ← Real.mul_rpow hn_pos.le hB₂, hmulA₂, hmulB₂]
      rw [abs_mul]
      calc (n : ℝ) ^ α * (n : ℝ) ^ α *
            (|psi1 n α s ((N₁ : ℝ) / n)| * |psi1 n α s ((N₂ : ℝ) / n)|)
          = ((n : ℝ) ^ α * |psi1 n α s ((N₂ : ℝ) / n)|) *
              ((n : ℝ) ^ α * |psi1 n α s ((N₁ : ℝ) / n)|) := by ring
        _ = _ := by rw [hf₁, hf₂]
    have hsub := mul_integral_etaCell_eq hn j
      (fun y : ℝ ↦
        |((d + k + 1 : ℕ) : ℝ) ^ α - (((d + k + 1 : ℕ) : ℝ) - y) ^ α| *
          |((k + 1 : ℕ) : ℝ) ^ α - (((k + 1 : ℕ) : ℝ) - y) ^ α|)
    calc (n : ℝ) ^ (2 * α + 1) *
          ∫ s in ((j : ℝ) / n)..(((j + 1 : ℕ) : ℝ) / n),
            |psi1 n α s ((N₁ : ℝ) / n) * psi1 n α s ((N₂ : ℝ) / n)|
        = (n : ℝ) * ∫ s in ((j : ℝ) / n)..(((j + 1 : ℕ) : ℝ) / n),
            ((n : ℝ) ^ α * (n : ℝ) ^ α *
              |psi1 n α s ((N₁ : ℝ) / n) * psi1 n α s ((N₂ : ℝ) / n)|) := by
          rw [hpow, mul_assoc, ← intervalIntegral.integral_const_mul]
      _ = covTerm α d k := by rw [hcongr, hsub, covTerm]
  rw [Finset.sum_congr rfl hcell]
  exact Finset.sum_range_reflect (covTerm α (N₂ - N₁)) N₁

/-- Asymptotic cross-time orthogonality (`main.tex:492–509`): for $0 \le t_1 < t_2$,
$n^{2\alpha + 1} \int_0^{\eta_n(t_1)} \psi_{n,1}(s, \eta_n(t_1))
\psi_{n,1}(s, \eta_n(t_2))\,ds \to 0$. -/
theorem tendsto_integral_psi1_etaGrid_mul {α : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ < t₂) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 * α + 1) *
        ∫ s in (0 : ℝ)..etaGrid n t₁, psi1 n α s (etaGrid n t₁) * psi1 n α s (etaGrid n t₂))
      atTop (𝓝 0) := by
  let N₁ : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) * t₁)
  let N₂ : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) * t₂)
  let d : ℕ → ℕ := fun n ↦ N₂ n - N₁ n
  have hd_tendsto : Tendsto d atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨K, hK⟩ := exists_nat_ge (((M : ℝ) + 1) / (t₂ - t₁))
    refine ⟨K, fun n hn ↦ ?_⟩
    have hK_le : ((M : ℝ) + 1) / (t₂ - t₁) ≤ n := hK.trans (by exact_mod_cast hn)
    have hmul : (M : ℝ) + 1 ≤ (n : ℝ) * (t₂ - t₁) := (div_le_iff₀ (sub_pos.mpr ht₁₂)).mp hK_le
    have hfl1 : (N₁ n : ℝ) ≤ (n : ℝ) * t₁ := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) ht₁)
    have hfl2 : (n : ℝ) * t₂ < (N₂ n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hN₁₂ : N₁ n ≤ N₂ n :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left ht₁₂.le (Nat.cast_nonneg n))
    have hcast : (M : ℝ) < (N₂ n - N₁ n : ℕ) := by
      rw [Nat.cast_sub hN₁₂]; linarith
    exact_mod_cast hcast.le
  let f : ℕ → ℕ → ℝ := fun n k ↦ if k < N₁ n then covTerm α (d n) k else 0
  have hf_sum : Tendsto (fun n ↦ ∑' k : ℕ, f n k) atTop (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (summable_kappa1Term hα_hi) ?_ ?_
    · intro k
      have hck := tendsto_covTerm_atTop hα_lo hα_hi k hd_tendsto
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hck
        (fun n ↦ by dsimp only [f]; split_ifs <;> simp [covTerm_nonneg])
        (fun n ↦ by dsimp only [f]; split_ifs <;> simp [covTerm_nonneg])
    · filter_upwards with n k
      dsimp only [f]
      rw [Real.norm_eq_abs]
      split_ifs
      · rw [abs_of_nonneg (covTerm_nonneg _ _ _)]
        exact covTerm_le_kappa1Term hα_lo hα_hi (d n) k
      · simpa only [abs_zero] using kappa1Term_nonneg α k
  simp only [tsum_zero] at hf_sum
  have htsum_eq : ∀ n, ∑ k ∈ Finset.range (N₁ n), covTerm α (d n) k = ∑' k : ℕ, f n k := fun n ↦ by
    rw [tsum_eq_sum (s := Finset.range (N₁ n))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [f, Finset.mem_range.mp hk]
    · intro k hk
      simp [f, Finset.mem_range.not.mp hk]
  have h_upper : Tendsto (fun n ↦ ∑ k ∈ Finset.range (N₁ n), covTerm α (d n) k) atTop (𝓝 0) :=
    hf_sum.congr (fun n ↦ (htsum_eq n).symm)
  have hbd_ae : ∀ᶠ n : ℕ in atTop,
      |(n : ℝ) ^ (2 * α + 1) *
        ∫ s in (0 : ℝ)..etaGrid n t₁, psi1 n α s (etaGrid n t₁) * psi1 n α s (etaGrid n t₂)| ≤
          ∑ k ∈ Finset.range (N₁ n), covTerm α (d n) k := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact abs_integral_psi1_mul_etaGrid_le hn hα_lo ht₁ ht₁₂.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [neg_zero] using h_upper.neg)
    h_upper ?_ ?_
  · filter_upwards [hbd_ae] with n hn; exact (abs_le.mp hn).1
  · filter_upwards [hbd_ae] with n hn; exact (abs_le.mp hn).2

end

end

end Papers.arxiv_2203_02460

