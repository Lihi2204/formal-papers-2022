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

public import Papers.arxiv_2203_02460.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Appendix Singular Kernel Bounds for `arXiv:2203.02460`

Proves the pointwise power-difference monotonicity bounds and the three Appendix kernel $L^2$
lemmas from Nualart–Saikia (`arXiv:2203.02460v1`): `Lemma alpha1` (`\eqref{ineq1}`,
`\eqref{ineq2}`), `Lemma lema1`, and `Lemma lema2`.

## Main declarations

* `Papers.«arxiv-2203.02460».abs_rpow_sub_rpow_le'`: mean-value power-difference bound.
* `Papers.«arxiv-2203.02460».rpow_add_le_add_rpow`: subadditivity of $x \mapsto x^r$ on
  $r \in [0, 1]$.
* `Papers.«arxiv-2203.02460».abs_rpow_sub_etaGrid_le`: pointwise monotonicity of kernel differences
  under discretization $\eta_n(u) \le u$.
* `Papers.«arxiv-2203.02460».intervalIntegral_mono_Ioo`: interval-integral monotonicity from an
  `Ioo` almost-everywhere inequality.
* `Papers.«arxiv-2203.02460».intervalIntegrable_psi1_sq`,
  `Papers.«arxiv-2203.02460».intervalIntegrable_psi2_sq`: interval integrability of $\psi_{n,1}^2$
  and $\psi_{n,2}^2$.
* `Papers.«arxiv-2203.02460».alpha1_ineq1`, `Papers.«arxiv-2203.02460».alpha1_ineq2`: Appendix
  Lemma `alpha1` (`\eqref{ineq1}` and `\eqref{ineq2}`), valid uniformly for all $t \ge 0$.
* `Papers.«arxiv-2203.02460».lema2_psi1`: Appendix Lemma `lema2` (`main.tex:1905–1920`).
* `Papers.«arxiv-2203.02460».lema1_psi2`: Appendix Lemma `lema1` (`main.tex:1888–1903`).

## Source correspondence

* `main.tex` (`arXiv:2203.02460v1`):
  - `Lemma alpha1` (`\eqref{ineq1}`, `\eqref{ineq2}`, `L1837–1885`): `alpha1_ineq1`,
    `alpha1_ineq2`.
  - `Lemma lema1` (`L1888–1903`): `lema1_psi2`.
  - `Lemma lema2` (`L1905–1920`): `lema2_psi1`.
-/

namespace Papers.arxiv_2203_02460

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology Interval

/-! ### 1. Elementary kernel pointwise inequalities -/

theorem abs_rpow_sub_rpow_le' {α a b : ℝ} (hα : α ≤ 1) (ha : 0 < a) (hb : 0 < b) :
    |b ^ α - a ^ α| ≤ |α| * (min a b) ^ (α - 1) * |b - a| := by
  let s := Set.Icc (min a b) (max a b)
  have hderiv : ∀ x ∈ s, DifferentiableAt ℝ (fun t : ℝ ↦ t ^ α) x :=
    fun x hx ↦ Real.differentiableAt_rpow_const_of_ne α ((lt_min ha hb).trans_le hx.1).ne'
  have hbound : ∀ x ∈ s, ‖deriv (fun t : ℝ ↦ t ^ α) x‖ ≤ |α| * (min a b) ^ (α - 1) := by
    intro x hx
    have hx_pos : 0 < x := (lt_min ha hb).trans_le hx.1
    have hd := (Real.hasDerivAt_rpow_const (x := x) (p := α) (Or.inl hx_pos.ne')).deriv
    rw [hd, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (lt_min ha hb) hx.1 (sub_nonpos.mpr hα)) (abs_nonneg α)
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (min a b) (max a b)).norm_image_sub_le_of_norm_deriv_le hderiv hbound
      ⟨min_le_left a b, le_max_left a b⟩ ⟨min_le_right a b, le_max_right a b⟩

theorem rpow_add_le_add_rpow {r a b : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ r ≤ a ^ r + b ^ r := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp
  · rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | hab_pos
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      subst ha0; subst hb0
      simp [Real.zero_rpow hr_pos.ne']
    · have hfrac : ∀ x : ℝ, 0 ≤ x → x ≤ a + b → x / (a + b) ≤ (x / (a + b)) ^ r := fun x hx hle ↦ by
        rcases eq_or_lt_of_le hx with rfl | hx_pos
        · rw [zero_div, Real.zero_rpow hr_pos.ne']
        · have hx_le1 : x / (a + b) ≤ 1 := (div_le_one hab_pos).mpr hle
          have h1 := Real.rpow_le_rpow_of_exponent_ge (div_pos hx_pos hab_pos) hx_le1 hr1
          simpa only [Real.rpow_one] using h1
      have ha_le := hfrac a ha (le_add_of_nonneg_right hb)
      have hb_le := hfrac b hb (le_add_of_nonneg_left ha)
      have hsum : 1 ≤ (a / (a + b)) ^ r + (b / (a + b)) ^ r := by
        have : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab_pos.ne']
        linarith
      rw [Real.div_rpow ha hab_pos.le, Real.div_rpow hb hab_pos.le, ← add_div,
        le_div_iff₀ (Real.rpow_pos_of_pos hab_pos r), one_mul] at hsum
      exact hsum

theorem abs_sub_rpow_sub_le_of_le {α r u s t : ℝ} (hα : α ≤ 1)
    (hru : r ≤ u) (hus : u < s) (hst : s ≤ t) :
    |(t - r) ^ α - (s - r) ^ α| ≤ |(t - u) ^ α - (s - u) ^ α| := by
  rcases le_or_gt 0 α with hα0 | hα0
  · let f : ℝ → ℝ := fun x ↦ (t - x) ^ α - (s - x) ^ α
    have hf_mono : MonotoneOn f (Icc r u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc r u) ?_ ?_ ?_
      · refine ContinuousOn.sub ?_ ?_
        · exact (continuousOn_const.sub continuousOn_id).rpow_const fun x hx ↦
            Or.inl (by simp only [Pi.sub_apply, id_eq]; linarith [hx.2, hus, hst])
        · exact (continuousOn_const.sub continuousOn_id).rpow_const fun x hx ↦
            Or.inl (by simp only [Pi.sub_apply, id_eq]; linarith [hx.2, hus])
      · intro x hx
        have hx' : x ∈ Icc r u := interior_subset hx
        have hxs : 0 < s - x := by linarith [hx'.2, hus]
        have hxt : 0 < t - x := by linarith [hst]
        exact ((hasDerivAt_const x t).sub (hasDerivAt_id x) |>.rpow_const
          (Or.inl hxt.ne')).sub ((hasDerivAt_const x s).sub (hasDerivAt_id x) |>.rpow_const
            (Or.inl hxs.ne')) |>.differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : x ∈ Icc r u := interior_subset hx
        have hxs : 0 < s - x := by linarith [hx'.2, hus]
        have hxt : 0 < t - x := by linarith [hst]
        have hd1 : HasDerivAt (fun y : ℝ ↦ (t - y) ^ α) (-(α * (t - x) ^ (α - 1))) x := by
          have h := ((hasDerivAt_const x t).sub (hasDerivAt_id x)).rpow_const (p := α)
            (Or.inl hxt.ne')
          simpa [neg_mul] using h
        have hd2 : HasDerivAt (fun y : ℝ ↦ (s - y) ^ α) (-(α * (s - x) ^ (α - 1))) x := by
          have h := ((hasDerivAt_const x s).sub (hasDerivAt_id x)).rpow_const (p := α)
            (Or.inl hxs.ne')
          simpa [neg_mul] using h
        have hd : HasDerivAt (fun y : ℝ ↦ (t - y) ^ α - (s - y) ^ α)
            (-(α * (t - x) ^ (α - 1)) - -(α * (s - x) ^ (α - 1))) x := hd1.sub hd2
        change 0 ≤ deriv (fun y ↦ (t - y) ^ α - (s - y) ^ α) x
        rw [hd.deriv]
        have hpow : (t - x) ^ (α - 1) ≤ (s - x) ^ (α - 1) :=
          Real.rpow_le_rpow_of_nonpos hxs (by linarith [hst]) (sub_nonpos.mpr hα)
        have : 0 ≤ α * ((s - x) ^ (α - 1) - (t - x) ^ (α - 1)) :=
          mul_nonneg hα0 (sub_nonneg.mpr hpow)
        linarith
    have hfr : 0 ≤ f r :=
      sub_nonneg.mpr (Real.rpow_le_rpow (by linarith [hru, hus]) (by linarith [hst]) hα0)
    have hfu : 0 ≤ f u :=
      sub_nonneg.mpr (Real.rpow_le_rpow (by linarith [hus]) (by linarith [hst]) hα0)
    have hle := hf_mono ⟨le_rfl, hru⟩ ⟨hru, le_rfl⟩ hru
    change f r ≤ f u at hle
    rwa [abs_of_nonneg hfr, abs_of_nonneg hfu]
  · let f : ℝ → ℝ := fun x ↦ (s - x) ^ α - (t - x) ^ α
    have hf_mono : MonotoneOn f (Icc r u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc r u) ?_ ?_ ?_
      · refine ContinuousOn.sub ?_ ?_
        · exact (continuousOn_const.sub continuousOn_id).rpow_const fun x hx ↦
            Or.inl (by simp only [Pi.sub_apply, id_eq]; linarith [hx.2, hus])
        · exact (continuousOn_const.sub continuousOn_id).rpow_const fun x hx ↦
            Or.inl (by simp only [Pi.sub_apply, id_eq]; linarith [hx.2, hus, hst])
      · intro x hx
        have hx' : x ∈ Icc r u := interior_subset hx
        have hxs : 0 < s - x := by linarith [hx'.2, hus]
        have hxt : 0 < t - x := by linarith [hst]
        exact ((hasDerivAt_const x s).sub (hasDerivAt_id x) |>.rpow_const
          (Or.inl hxs.ne')).sub ((hasDerivAt_const x t).sub (hasDerivAt_id x) |>.rpow_const
            (Or.inl hxt.ne')) |>.differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : x ∈ Icc r u := interior_subset hx
        have hxs : 0 < s - x := by linarith [hx'.2, hus]
        have hxt : 0 < t - x := by linarith [hst]
        have hd1 : HasDerivAt (fun y : ℝ ↦ (s - y) ^ α) (-(α * (s - x) ^ (α - 1))) x := by
          have h := ((hasDerivAt_const x s).sub (hasDerivAt_id x)).rpow_const (p := α)
            (Or.inl hxs.ne')
          simpa [neg_mul] using h
        have hd2 : HasDerivAt (fun y : ℝ ↦ (t - y) ^ α) (-(α * (t - x) ^ (α - 1))) x := by
          have h := ((hasDerivAt_const x t).sub (hasDerivAt_id x)).rpow_const (p := α)
            (Or.inl hxt.ne')
          simpa [neg_mul] using h
        have hd : HasDerivAt (fun y : ℝ ↦ (s - y) ^ α - (t - y) ^ α)
            (-(α * (s - x) ^ (α - 1)) - -(α * (t - x) ^ (α - 1))) x := hd1.sub hd2
        change 0 ≤ deriv (fun y ↦ (s - y) ^ α - (t - y) ^ α) x
        rw [hd.deriv]
        have hpow : (t - x) ^ (α - 1) ≤ (s - x) ^ (α - 1) :=
          Real.rpow_le_rpow_of_nonpos hxs (by linarith [hst]) (sub_nonpos.mpr hα)
        have : 0 ≤ (-α) * ((s - x) ^ (α - 1) - (t - x) ^ (α - 1)) :=
          mul_nonneg (by linarith) (sub_nonneg.mpr hpow)
        linarith
    have hfr : 0 ≤ f r :=
      sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (by linarith [hru, hus]) (by linarith [hst])
        hα0.le)
    have hfu : 0 ≤ f u :=
      sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (by linarith [hus]) (by linarith [hst])
        hα0.le)
    have hle := hf_mono ⟨le_rfl, hru⟩ ⟨hru, le_rfl⟩ hru
    change f r ≤ f u at hle
    rw [abs_sub_comm ((t - r) ^ α), abs_sub_comm ((t - u) ^ α), abs_of_nonneg hfr,
      abs_of_nonneg hfu]
    exact hle

theorem abs_rpow_sub_etaGrid_le {n : ℕ} (hn : 0 < n) {α u s t : ℝ} (hα : α ≤ 1)
    (hu0 : 0 ≤ u) (hus : u < s) (hst : s ≤ t) :
    |(t - etaGrid n u) ^ α - (s - etaGrid n u) ^ α| ≤ |(t - u) ^ α - (s - u) ^ α| :=
  abs_sub_rpow_sub_le_of_le hα (etaGrid_le hn hu0) hus hst

/-! ### 2. Appendix Lemmas `alpha1`, `lema2`, and `lema1` -/

theorem measurable_psi1 (n : ℕ) (α t : ℝ) : Measurable (fun s ↦ psi1 n α s t) := by
  simp_rw [psi1_def]
  exact ((measurable_const.sub (measurable_etaGrid n)).pow_const α).sub
    ((measurable_const.sub measurable_id).pow_const α)

theorem measurable_psi2 (n : ℕ) (α s : ℝ) : Measurable (fun u ↦ psi2 n α u s) := by
  simp_rw [psi2_def]
  exact ((measurable_const.sub (measurable_etaGrid n)).pow_const α).sub
    ((measurable_const.sub (measurable_etaGrid n)).pow_const α)

theorem intervalIntegral_mono_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (hfg : ∀ᵐ x ∂(volume.restrict (Ioo a b)), f x ≤ g x) :
    ∫ x in a..b, f x ≤ ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hf)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hg) hfg

theorem intervalIntegrable_psi1_sq {n : ℕ} (hn : 0 < n) {α t : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ psi1 n α s t ^ 2) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht]
  let bound : ℝ → ℝ := fun s ↦ 4 * max (t ^ (2 * α)) 1 + 4 * (t - s) ^ (2 * α)
  have hint_bd : IntegrableOn bound (Ioo 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp
      (intervalIntegrable_const.add
        ((TauCeti.intervalIntegrable_sub_rpow (by linarith) 0 t).const_mul 4))
  refine hint_bd.mono' (((measurable_psi1 n α t).pow_const 2).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hs0 : 0 ≤ s := hs.1.le
  have hts_pos : 0 < t - s := sub_pos.mpr hs.2
  have hts : 0 ≤ t - s := hts_pos.le
  have hte : 0 ≤ t - etaGrid n s := sub_nonneg.mpr ((etaGrid_le hn hs0).trans hs.2.le)
  have hsq : psi1 n α s t ^ 2 ≤ 2 * (t - etaGrid n s) ^ (2 * α) + 2 * (t - s) ^ (2 * α) := by
    rw [psi1_def]
    have h1 : ((t - etaGrid n s) ^ α) ^ 2 = (t - etaGrid n s) ^ (2 * α) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hte, mul_comm α 2]
    have h2 : ((t - s) ^ α) ^ 2 = (t - s) ^ (2 * α) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hts, mul_comm α 2]
    nlinarith [sq_nonneg ((t - etaGrid n s) ^ α + (t - s) ^ α)]
  have hbd_eta : (t - etaGrid n s) ^ (2 * α) ≤ max (t ^ (2 * α)) 1 + (t - s) ^ (2 * α) := by
    by_cases hα0 : 0 ≤ α
    · have hle : (t - etaGrid n s) ^ (2 * α) ≤ t ^ (2 * α) :=
        Real.rpow_le_rpow hte (sub_le_self t (etaGrid_nonneg n s)) (by linarith)
      exact hle.trans ((le_max_left _ _).trans (le_add_of_nonneg_right (Real.rpow_nonneg hts _)))
    · push Not at hα0
      have hle : (t - etaGrid n s) ^ (2 * α) ≤ (t - s) ^ (2 * α) :=
        Real.rpow_le_rpow_of_nonpos hts_pos (sub_le_sub_left (etaGrid_le hn hs0) t) (by linarith)
      exact hle.trans (le_add_of_nonneg_left (le_trans zero_le_one (le_max_right _ _)))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  dsimp only [bound]
  have hmax : 0 ≤ max (t ^ (2 * α)) 1 := le_trans zero_le_one (le_max_right _ _)
  linarith [Real.rpow_nonneg hts (2 * α)]

private lemma summable_nat_succ_rpow' {p : ℝ} (hp : p < -1) :
    Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ p :=
  ((Real.summable_nat_rpow (p := p)).mpr hp).comp_injective Nat.succ_injective

/-- Appendix Lemma `alpha1`, first estimate `\eqref{ineq1}` (`main.tex:1841`), proved for all
$t \ge 0$ and $n \ge 1$. -/
theorem alpha1_ineq1 {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2) :
    ∃ C₁ > 0, ∀ n : ℕ, 0 < n → ∀ t : ℝ, 0 ≤ t →
      ∫ s in (0 : ℝ)..t, psi1 n α s t ^ 2 ≤ C₁ * (n : ℝ) ^ (-(2 * α + 1)) := by
  let S : ℝ := ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (2 * α - 2)
  have hS_sum : Summable fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ (2 * α - 2) :=
    summable_nat_succ_rpow' (by linarith)
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h2α1 : 0 < 2 * α + 1 := by linarith
  let C₁ : ℝ := 2 + 2 / (2 * α + 1) + 4 * (2 : ℝ) ^ (2 * α + 1) +
    (2 : ℝ) ^ (2 * α + 1) / (2 * α + 1) + α ^ 2 * S
  have hC₁ : 0 < C₁ := add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (sq_nonneg _) hS_nn)
  refine ⟨C₁, hC₁, fun n hn t ht ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases ht_le : t ≤ (n : ℝ)⁻¹
  · have hint_bd : IntervalIntegrable (fun s ↦ 2 * t ^ (2 * α) + 2 * (t - s) ^ (2 * α))
        volume 0 t :=
      intervalIntegrable_const.add
        ((TauCeti.intervalIntegrable_sub_rpow (by linarith) 0 t).const_mul 2)
    have hmono := intervalIntegral_mono_Ioo ht (intervalIntegrable_psi1_sq hn hα_lo ht) hint_bd ?_
    swap
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2.le
      have hs_lt : s < (n : ℝ)⁻¹ := hs.2.trans_le ht_le
      have heta0 : etaGrid n s = 0 := etaGrid_eq_zero_of_lt hn hs_lt
      rw [psi1_def, heta0, sub_zero]
      have h1 : (t ^ α) ^ 2 = t ^ (2 * α) := by
        rw [← Real.rpow_two, ← Real.rpow_mul ht, mul_comm α 2]
      have h2 : ((t - s) ^ α) ^ 2 = (t - s) ^ (2 * α) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hts, mul_comm α 2]
      nlinarith [sq_nonneg (t ^ α + (t - s) ^ α)]
    have hrhs_eq : ∫ s in (0 : ℝ)..t, (2 * t ^ (2 * α) + 2 * (t - s) ^ (2 * α)) =
        (2 + 2 / (2 * α + 1)) * t ^ (2 * α + 1) := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
          ((TauCeti.intervalIntegrable_sub_rpow (by linarith) 0 t).const_mul 2),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        intervalIntegral.integral_const_mul, TauCeti.integral_sub_rpow (by linarith) 0 t,
        sub_zero]
      have ht_pow : t * t ^ (2 * α) = t ^ (2 * α + 1) := by
        rcases ht.eq_or_lt with rfl | ht_pos
        · simp [Real.zero_rpow h2α1.ne']
        · rw [Real.rpow_add ht_pos, Real.rpow_one, mul_comm]
      calc t * (2 * t ^ (2 * α)) + 2 * (t ^ (2 * α + 1) / (2 * α + 1))
          = 2 * (t * t ^ (2 * α)) + 2 / (2 * α + 1) * t ^ (2 * α + 1) := by ring
        _ = (2 + 2 / (2 * α + 1)) * t ^ (2 * α + 1) := by rw [ht_pow]; ring
    have ht_pow_le : t ^ (2 * α + 1) ≤ (n : ℝ) ^ (-(2 * α + 1)) := by
      have h1 := Real.rpow_le_rpow ht ht_le h2α1.le
      rwa [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_mul hn_pos.le, neg_one_mul] at h1
    refine hmono.trans (hrhs_eq.le.trans ?_)
    have hcoeff : 2 + 2 / (2 * α + 1) ≤ C₁ := by
      dsimp only [C₁]
      have h_a : 0 ≤ 4 * (2 : ℝ) ^ (2 * α + 1) := by positivity
      have h_b : 0 ≤ (2 : ℝ) ^ (2 * α + 1) / (2 * α + 1) := by positivity
      have h_c : 0 ≤ α ^ 2 * S := mul_nonneg (sq_nonneg _) hS_nn
      linarith
    exact (mul_le_mul_of_nonneg_left ht_pow_le (by positivity)).trans
      (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hn_pos.le _))
  · push Not at ht_le
    let k : ℕ := Nat.floor ((n : ℝ) * t)
    have hk_ge1 : 1 ≤ k := Nat.floor_pos.mpr <| by
      calc (1 : ℝ) = (n : ℝ) * (n : ℝ)⁻¹ := (mul_inv_cancel₀ hn_pos.ne').symm
        _ ≤ (n : ℝ) * t := mul_le_mul_of_nonneg_left ht_le.le hn_pos.le
    let a : ℝ := ((k - 1 : ℕ) : ℝ) / n
    have ha0 : 0 ≤ a := by positivity
    have hkt_lo : (k : ℝ) ≤ (n : ℝ) * t := Nat.floor_le (mul_nonneg hn_pos.le ht)
    have hkt_hi : (n : ℝ) * t < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hat_le : a ≤ t := by
      rw [div_le_iff₀ hn_pos]
      have hcast : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le k 1)
      nlinarith
    have hta_le : t - a ≤ 2 / n := by
      have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk_ge1, Nat.cast_one]
      have hta_eq : t - a = ((n : ℝ) * t - ((k : ℝ) - 1)) / n := by
        dsimp only [a]; rw [hk1_cast]; field_simp [hn_pos.ne']
      rw [hta_eq, div_le_div_iff_of_pos_right hn_pos]
      linarith
    have hint_all := intervalIntegrable_psi1_sq hn hα_lo ht
    have ha_umem : a ∈ Set.uIcc 0 t := Set.mem_uIcc.mpr (Or.inl ⟨ha0, hat_le⟩)
    have hint1 : IntervalIntegrable (fun s ↦ psi1 n α s t ^ 2) volume 0 a :=
      hint_all.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc ha_umem)
    have hint2 : IntervalIntegrable (fun s ↦ psi1 n α s t ^ 2) volume a t :=
      hint_all.mono_set (uIcc_subset_uIcc ha_umem Set.right_mem_uIcc)
    have hsplit : ∫ s in (0 : ℝ)..t, psi1 n α s t ^ 2 =
        (∫ s in (0 : ℝ)..a, psi1 n α s t ^ 2) + ∫ s in a..t, psi1 n α s t ^ 2 :=
      (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
    have htail : ∫ s in a..t, psi1 n α s t ^ 2 ≤
        (4 * (2 : ℝ) ^ (2 * α + 1) + (2 : ℝ) ^ (2 * α + 1) / (2 * α + 1)) *
          (n : ℝ) ^ (-(2 * α + 1)) := by
      by_cases hα0 : 0 ≤ α
      · have hint_c : IntervalIntegrable (fun _ : ℝ ↦ 4 * (2 / (n : ℝ)) ^ (2 * α)) volume a t :=
          intervalIntegrable_const
        have hm := intervalIntegral_mono_Ioo hat_le hint2 hint_c ?_
        · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
          have hpow : (2 / (n : ℝ)) ^ (2 * α) = (2 : ℝ) ^ (2 * α) * (n : ℝ) ^ (-(2 * α)) := by
            rw [Real.div_rpow (by norm_num) hn_pos.le, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
          have hmul_le : (t - a) * (4 * (2 / (n : ℝ)) ^ (2 * α)) ≤
              (2 / n) * (4 * ((2 : ℝ) ^ (2 * α) * (n : ℝ) ^ (-(2 * α)))) := by
            rw [← hpow]
            exact mul_le_mul_of_nonneg_right hta_le (by positivity)
          have hpow_tot : (2 / (n : ℝ)) * (4 * ((2 : ℝ) ^ (2 * α) * (n : ℝ) ^ (-(2 * α)))) =
              4 * (2 : ℝ) ^ (2 * α + 1) * (n : ℝ) ^ (-(2 * α + 1)) := by
            have h2p : (2 : ℝ) * (2 : ℝ) ^ (2 * α) = (2 : ℝ) ^ (2 * α + 1) := by
              rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
            have hnp : (n : ℝ)⁻¹ * (n : ℝ) ^ (-(2 * α)) = (n : ℝ) ^ (-(2 * α + 1)) := by
              rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; ring_nf
            calc (2 / (n : ℝ)) * (4 * ((2 : ℝ) ^ (2 * α) * (n : ℝ) ^ (-(2 * α))))
                = 4 * ((2 : ℝ) * (2 : ℝ) ^ (2 * α)) * ((n : ℝ)⁻¹ * (n : ℝ) ^ (-(2 * α))) := by
                  ring
              _ = 4 * (2 : ℝ) ^ (2 * α + 1) * (n : ℝ) ^ (-(2 * α + 1)) := by rw [h2p, hnp]
          refine hm.trans (hmul_le.trans (hpow_tot.le.trans ?_))
          exact mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right (by positivity)) (Real.rpow_nonneg hn_pos.le _)
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hs0 : 0 ≤ s := ha0.trans hs.1.le
          have hts_nn : 0 ≤ t - s := sub_nonneg.mpr hs.2.le
          have hts_le : t - s ≤ 2 / n := by linarith [hs.1, hta_le]
          have ha_eta : etaGrid n a = a := etaGrid_natCast_div hn (k - 1)
          have heta_ge : a ≤ etaGrid n s := by
            simpa [ha_eta] using etaGrid_mono n hs.1.le
          have hte_nn : 0 ≤ t - etaGrid n s := sub_nonneg.mpr ((etaGrid_le hn hs0).trans hs.2.le)
          have hte_le : t - etaGrid n s ≤ 2 / n := by linarith [heta_ge, hta_le]
          have hp1 : (t - etaGrid n s) ^ (2 * α) ≤ (2 / (n : ℝ)) ^ (2 * α) :=
            Real.rpow_le_rpow hte_nn hte_le (by linarith)
          have hp2 : (t - s) ^ (2 * α) ≤ (2 / (n : ℝ)) ^ (2 * α) :=
            Real.rpow_le_rpow hts_nn hts_le (by linarith)
          have h1 : ((t - etaGrid n s) ^ α) ^ 2 = (t - etaGrid n s) ^ (2 * α) := by
            rw [← Real.rpow_two, ← Real.rpow_mul hte_nn, mul_comm α 2]
          have h2 : ((t - s) ^ α) ^ 2 = (t - s) ^ (2 * α) := by
            rw [← Real.rpow_two, ← Real.rpow_mul hts_nn, mul_comm α 2]
          rw [psi1_def]
          nlinarith [sq_nonneg ((t - etaGrid n s) ^ α + (t - s) ^ α)]
      · push Not at hα0
        have hint_r : IntervalIntegrable (fun s ↦ (t - s) ^ (2 * α)) volume a t :=
          TauCeti.intervalIntegrable_sub_rpow (by linarith) a t
        have hm := intervalIntegral_mono_Ioo hat_le hint2 hint_r ?_
        · rw [TauCeti.integral_sub_rpow (by linarith) a t] at hm
          have hpow_le : (t - a) ^ (2 * α + 1) ≤ (2 / (n : ℝ)) ^ (2 * α + 1) :=
            Real.rpow_le_rpow (sub_nonneg.mpr hat_le) hta_le h2α1.le
          have hdiv : (t - a) ^ (2 * α + 1) / (2 * α + 1) ≤
              (2 : ℝ) ^ (2 * α + 1) / (2 * α + 1) * (n : ℝ) ^ (-(2 * α + 1)) := by
            rw [Real.div_rpow (by norm_num) hn_pos.le, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
              at hpow_le
            calc (t - a) ^ (2 * α + 1) / (2 * α + 1)
                ≤ ((2 : ℝ) ^ (2 * α + 1) * (n : ℝ) ^ (-(2 * α + 1))) / (2 * α + 1) :=
                  div_le_div_of_nonneg_right hpow_le h2α1.le
              _ = (2 : ℝ) ^ (2 * α + 1) / (2 * α + 1) * (n : ℝ) ^ (-(2 * α + 1)) := by ring
          refine hm.trans (hdiv.trans ?_)
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
            (Real.rpow_nonneg hn_pos.le _)
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hts_pos : 0 < t - s := sub_pos.mpr hs.2
          have hs0 : 0 ≤ s := ha0.trans hs.1.le
          have hle_pow : (t - etaGrid n s) ^ α ≤ (t - s) ^ α :=
            Real.rpow_le_rpow_of_nonpos hts_pos (sub_le_sub_left (etaGrid_le hn hs0) t) hα0.le
          have hsub : 0 ≤ (t - s) ^ α - (t - etaGrid n s) ^ α := sub_nonneg.mpr hle_pow
          have hle_ts : (t - s) ^ α - (t - etaGrid n s) ^ α ≤ (t - s) ^ α := by
            have hnn_pow : 0 ≤ (t - etaGrid n s) ^ α :=
              Real.rpow_nonneg (hts_pos.le.trans (sub_le_sub_left (etaGrid_le hn hs0) t)) _
            linarith
          rw [psi1_def, show ((t - etaGrid n s) ^ α - (t - s) ^ α) ^ 2 =
              ((t - s) ^ α - (t - etaGrid n s) ^ α) ^ 2 by ring]
          have hsq := pow_le_pow_left₀ hsub hle_ts 2
          rwa [← Real.rpow_two ((t - s) ^ α), ← Real.rpow_mul hts_pos.le, mul_comm α 2] at hsq
    have hhead : ∫ s in (0 : ℝ)..a, psi1 n α s t ^ 2 ≤
        (α ^ 2 * S) * (n : ℝ) ^ (-(2 * α + 1)) := by
      have hi_mem : ∀ i ≤ k - 1, ((i : ℝ) / n) ∈ Set.uIcc 0 a := fun i hi ↦ by
        rw [Set.uIcc_of_le ha0]
        exact ⟨by positivity, (div_le_div_iff_of_pos_right hn_pos).mpr (by exact_mod_cast hi)⟩
      have hpart : ∀ i ∈ Finset.range (k - 1),
          ∫ s in ((i : ℝ) / n)..(((i + 1 : ℕ) : ℝ) / n), psi1 n α s t ^ 2 ≤
            α ^ 2 * ((k - (i + 1) : ℕ) : ℝ) ^ (2 * α - 2) * (n : ℝ) ^ (-(2 * α + 1)) := by
        intro i hi
        rw [Finset.mem_range] at hi
        have hin0 : 0 ≤ (i : ℝ) / n := by positivity
        have hi_lt : (i : ℝ) / n ≤ ((i + 1 : ℕ) : ℝ) / n :=
          div_le_div_of_nonneg_right (by push_cast; linarith) hn_pos.le
        have hint_i : IntervalIntegrable (fun s ↦ psi1 n α s t ^ 2) volume
            ((i : ℝ) / n) (((i + 1 : ℕ) : ℝ) / n) :=
          hint1.mono_set (uIcc_subset_uIcc (hi_mem i (by omega)) (hi_mem (i + 1) (by omega)))
        have hint_c : IntervalIntegrable
            (fun _ : ℝ ↦ α ^ 2 * ((k - (i + 1) : ℕ) : ℝ) ^ (2 * α - 2) * (n : ℝ) ^ (-(2 * α)))
            volume ((i : ℝ) / n) (((i + 1 : ℕ) : ℝ) / n) :=
          intervalIntegrable_const
        have hmi := intervalIntegral_mono_Ioo hi_lt hint_i hint_c ?_
        · rw [intervalIntegral.integral_const, smul_eq_mul] at hmi
          have hlen : (((i + 1 : ℕ) : ℝ) / n - (i : ℝ) / n) = (n : ℝ)⁻¹ := by
            push_cast; field_simp [hn_pos.ne']; ring
          rw [hlen] at hmi
          refine hmi.trans_eq ?_
          have hnp : (n : ℝ)⁻¹ * (n : ℝ) ^ (-(2 * α)) = (n : ℝ) ^ (-(2 * α + 1)) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; ring_nf
          calc (n : ℝ)⁻¹ * (α ^ 2 * ((k - (i + 1) : ℕ) : ℝ) ^ (2 * α - 2) * (n : ℝ) ^ (-(2 * α)))
              = α ^ 2 * ((k - (i + 1) : ℕ) : ℝ) ^ (2 * α - 2) *
                  ((n : ℝ)⁻¹ * (n : ℝ) ^ (-(2 * α))) := by ring
            _ = α ^ 2 * ((k - (i + 1) : ℕ) : ℝ) ^ (2 * α - 2) * (n : ℝ) ^ (-(2 * α + 1)) := by
                rw [hnp]
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hs0 : 0 ≤ s := hin0.trans hs.1.le
          have hk_ge_gap : ((k - (i + 1) : ℕ) : ℝ) / n ≤ t - s := by
            have hk_sub : ((k - (i + 1) : ℕ) : ℝ) = (k : ℝ) - ((i + 1 : ℕ) : ℝ) := by
              exact_mod_cast Nat.cast_sub (by omega : i + 1 ≤ k)
            rw [hk_sub]
            have hts1 : ((k : ℝ) - ((i + 1 : ℕ) : ℝ)) / n ≤ t - ((i + 1 : ℕ) : ℝ) / n := by
              rw [sub_div, sub_le_sub_iff_right, div_le_iff₀ hn_pos]
              linarith [hkt_lo]
            linarith [hs.2]
          have hgap_pos : 0 < ((k - (i + 1) : ℕ) : ℝ) / n := by
            have : 0 < k - (i + 1) := by omega
            exact div_pos (Nat.cast_pos.mpr this) hn_pos
          have hts_pos : 0 < t - s := hgap_pos.trans_le hk_ge_gap
          have hte_pos : 0 < t - etaGrid n s :=
            hts_pos.trans_le (sub_le_sub_left (etaGrid_le hn hs0) t)
          have hmvt := abs_rpow_sub_rpow_le' (by linarith : α ≤ 1) hts_pos hte_pos
          rw [min_eq_left (sub_le_sub_left (etaGrid_le hn hs0) t)] at hmvt
          have hsub_eq : |(t - etaGrid n s) - (t - s)| = s - etaGrid n s := by
            rw [show (t - etaGrid n s) - (t - s) = s - etaGrid n s by ring,
              abs_of_nonneg (self_sub_etaGrid_nonneg hn hs0)]
          rw [hsub_eq] at hmvt
          have hpow_le : (t - s) ^ (α - 1) ≤ (((k - (i + 1) : ℕ) : ℝ) / n) ^ (α - 1) :=
            Real.rpow_le_rpow_of_nonpos hgap_pos hk_ge_gap (by linarith)
          have hs_eta_le : s - etaGrid n s ≤ (n : ℝ)⁻¹ := self_sub_etaGrid_le_inv hn s
          have hbd : |psi1 n α s t| ≤
              |α| * (((k - (i + 1) : ℕ) : ℝ) / n) ^ (α - 1) * (n : ℝ)⁻¹ := by
            rw [psi1_def]
            refine hmvt.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (abs_nonneg α))
              hs_eta_le (self_sub_etaGrid_nonneg hn hs0) (by positivity))
          have hsq := pow_le_pow_left₀ (abs_nonneg _) hbd 2
          rw [sq_abs] at hsq
          refine hsq.trans_eq ?_
          have hdiv_p : ((((k - (i + 1) : ℕ) : ℝ) / n) ^ (α - 1)) ^ 2 =
              ((k - (i + 1) : ℕ) : ℝ) ^ (2 * α - 2) * (n : ℝ) ^ (2 - 2 * α) := by
            have hnn : 0 ≤ ((k - (i + 1) : ℕ) : ℝ) / n := hgap_pos.le
            rw [← Real.rpow_two, ← Real.rpow_mul hnn,
              Real.div_rpow (Nat.cast_nonneg _) hn_pos.le, div_eq_mul_inv,
              ← Real.rpow_neg hn_pos.le,
              show (α - 1) * 2 = 2 * α - 2 by ring,
              show -(2 * α - 2) = 2 - 2 * α by ring]
          have hn_p : (n : ℝ) ^ (2 - 2 * α) * ((n : ℝ)⁻¹) ^ 2 = (n : ℝ) ^ (-(2 * α)) := by
            rw [inv_pow, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_neg hn_pos.le,
              ← Real.rpow_add hn_pos]
            congr 1; norm_num; ring
          calc (|α| * (((k - (i + 1) : ℕ) : ℝ) / n) ^ (α - 1) * (n : ℝ)⁻¹) ^ 2
              = α ^ 2 * ((((k - (i + 1) : ℕ) : ℝ) / n) ^ (α - 1)) ^ 2 * ((n : ℝ)⁻¹) ^ 2 := by
                rw [mul_pow, mul_pow, sq_abs]
            _ = α ^ 2 * ((k - (i + 1) : ℕ) : ℝ) ^ (2 * α - 2) *
                  ((n : ℝ) ^ (2 - 2 * α) * ((n : ℝ)⁻¹) ^ 2) := by rw [hdiv_p]; ring
            _ = α ^ 2 * ((k - (i + 1) : ℕ) : ℝ) ^ (2 * α - 2) * (n : ℝ) ^ (-(2 * α)) := by
                rw [hn_p]
      have hsum_int : ∫ s in (0 : ℝ)..a, psi1 n α s t ^ 2 =
          ∑ i ∈ Finset.range (k - 1),
            ∫ s in ((i : ℝ) / n)..(((i + 1 : ℕ) : ℝ) / n), psi1 n α s t ^ 2 := by
        have h0_eq : ((0 : ℕ) : ℝ) / n = 0 := by simp
        have ha_eq : ((k - 1 : ℕ) : ℝ) / n = a := rfl
        have hsum := intervalIntegral.sum_integral_adjacent_intervals
          (f := fun s ↦ psi1 n α s t ^ 2) (a := fun i : ℕ ↦ (i : ℝ) / n) (n := k - 1)
          fun i hi ↦ hint1.mono_set
            (uIcc_subset_uIcc (hi_mem i (Nat.le_of_lt hi)) (hi_mem (i + 1) hi))
        rw [h0_eq, ha_eq] at hsum
        exact hsum.symm
      have hsum_le : ∑ i ∈ Finset.range (k - 1),
          ((k - (i + 1) : ℕ) : ℝ) ^ (2 * α - 2) ≤ S := by
        have hperm : ∑ i ∈ Finset.range (k - 1), ((k - (i + 1) : ℕ) : ℝ) ^ (2 * α - 2) =
            ∑ j ∈ Finset.range (k - 1), ((j + 1 : ℕ) : ℝ) ^ (2 * α - 2) := by
          refine Finset.sum_bij (fun i _ ↦ (k - 1) - 1 - i) (fun i hi ↦ ?_)
            (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun j hj ↦ ?_) (fun i hi ↦ ?_)
          · rw [Finset.mem_range] at hi ⊢; omega
          · rw [Finset.mem_range] at hi₁ hi₂; omega
          · rw [Finset.mem_range] at hj
            exact ⟨(k - 1) - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
          · rw [Finset.mem_range] at hi
            congr 2; omega
        rw [hperm]
        exact hS_sum.sum_le_tsum (Finset.range (k - 1)) fun j _ ↦
          Real.rpow_nonneg (Nat.cast_nonneg _) _
      calc ∫ s in (0 : ℝ)..a, psi1 n α s t ^ 2
          = ∑ i ∈ Finset.range (k - 1),
              ∫ s in ((i : ℝ) / n)..(((i + 1 : ℕ) : ℝ) / n), psi1 n α s t ^ 2 := hsum_int
        _ ≤ ∑ i ∈ Finset.range (k - 1),
              α ^ 2 * ((k - (i + 1) : ℕ) : ℝ) ^ (2 * α - 2) * (n : ℝ) ^ (-(2 * α + 1)) :=
            Finset.sum_le_sum hpart
        _ = α ^ 2 * (n : ℝ) ^ (-(2 * α + 1)) *
              ∑ i ∈ Finset.range (k - 1), ((k - (i + 1) : ℕ) : ℝ) ^ (2 * α - 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ α ^ 2 * (n : ℝ) ^ (-(2 * α + 1)) * S :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (α ^ 2 * S) * (n : ℝ) ^ (-(2 * α + 1)) := by ring
    rw [hsplit]
    calc (∫ s in (0 : ℝ)..a, psi1 n α s t ^ 2) + ∫ s in a..t, psi1 n α s t ^ 2
        ≤ (α ^ 2 * S) * (n : ℝ) ^ (-(2 * α + 1)) +
            (4 * (2 : ℝ) ^ (2 * α + 1) + (2 : ℝ) ^ (2 * α + 1) / (2 * α + 1)) *
              (n : ℝ) ^ (-(2 * α + 1)) := add_le_add hhead htail
      _ ≤ C₁ * (n : ℝ) ^ (-(2 * α + 1)) := by
          rw [← add_mul]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _)
          dsimp only [C₁]
          linarith [show (0 : ℝ) ≤ 2 + 2 / (2 * α + 1) by positivity]

/-- Appendix Lemma `alpha1`, second estimate `\eqref{ineq2}` (`main.tex:1846`), proved for all
$t \ge 0$, $\delta > 0$, and $n \ge 1$. -/
theorem alpha1_ineq2 {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2) :
    ∃ C₂ > 0, ∀ n : ℕ, 0 < n → ∀ δ : ℝ, 0 < δ → ∀ t : ℝ, 0 ≤ t →
      ∫ s in (0 : ℝ)..(max 0 (t - δ)), psi1 n α s t ^ 2 ≤
        C₂ * (n : ℝ) ^ (-(2 : ℝ)) * δ ^ (2 * α - 1) := by
  let C₂ : ℝ := max 1 (α ^ 2 / (1 - 2 * α))
  have hC₂ : 0 < C₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C₂, hC₂, fun n hn δ hδ t ht ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases htd : t ≤ δ
  · rw [max_eq_left (sub_nonpos.mpr htd), intervalIntegral.integral_same]
    positivity
  · push Not at htd
    rw [max_eq_right (sub_pos.mpr htd).le]
    have htd_nn : 0 ≤ t - δ := sub_nonneg.mpr htd.le
    have hint1 : IntervalIntegrable (fun s ↦ psi1 n α s t ^ 2) volume 0 (t - δ) :=
      (intervalIntegrable_psi1_sq hn hα_lo ht).mono_set
        (uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨htd_nn, by linarith⟩)))
    have hint2 : IntervalIntegrable (fun s ↦ α ^ 2 * (n : ℝ) ^ (-(2 : ℝ)) * (t - s) ^ (2 * α - 2))
        volume 0 (t - δ) := by
      refine ContinuousOn.intervalIntegrable_of_Icc htd_nn ?_
      have hcont : ContinuousOn (fun s : ℝ ↦ (t - s) ^ (2 * α - 2)) (Icc 0 (t - δ)) :=
        (continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
          Or.inl (by simp only [Pi.sub_apply, id_eq]; linarith [hs.2, hδ])
      exact continuousOn_const.mul hcont
    have hmono := intervalIntegral_mono_Ioo htd_nn hint1 hint2 ?_
    · rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (f := fun u ↦ u ^ (2 * α - 2)) t,
        sub_zero, sub_sub_cancel,
        integral_rpow (Or.inr ⟨by linarith, fun h0 ↦ by
          rw [uIcc_of_le htd.le] at h0; linarith [h0.1]⟩)] at hmono
      have h2α1_eq : 2 * α - 2 + 1 = 2 * α - 1 := by ring
      rw [h2α1_eq] at hmono
      have hsub_le : (t ^ (2 * α - 1) - δ ^ (2 * α - 1)) / (2 * α - 1) ≤
          δ ^ (2 * α - 1) / (1 - 2 * α) := by
        have hdenom : (0 : ℝ) < 1 - 2 * α := by linarith
        have htp : 0 ≤ t ^ (2 * α - 1) := Real.rpow_nonneg ht _
        rw [show (t ^ (2 * α - 1) - δ ^ (2 * α - 1)) / (2 * α - 1) =
            (δ ^ (2 * α - 1) - t ^ (2 * α - 1)) / (1 - 2 * α) by
          have : 2 * α - 1 = -(1 - 2 * α) := by ring
          rw [this, div_neg]; ring]
        exact div_le_div_of_nonneg_right (by linarith) hdenom.le
      refine hmono.trans ?_
      have hle_mul : α ^ 2 * (n : ℝ) ^ (-(2 : ℝ)) * (δ ^ (2 * α - 1) / (1 - 2 * α)) ≤
          C₂ * (n : ℝ) ^ (-(2 : ℝ)) * δ ^ (2 * α - 1) := by
        calc α ^ 2 * (n : ℝ) ^ (-(2 : ℝ)) * (δ ^ (2 * α - 1) / (1 - 2 * α))
            = (α ^ 2 / (1 - 2 * α)) * ((n : ℝ) ^ (-(2 : ℝ)) * δ ^ (2 * α - 1)) := by ring
          _ ≤ C₂ * ((n : ℝ) ^ (-(2 : ℝ)) * δ ^ (2 * α - 1)) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
          _ = C₂ * (n : ℝ) ^ (-(2 : ℝ)) * δ ^ (2 * α - 1) := by ring
      exact (mul_le_mul_of_nonneg_left hsub_le (by positivity)).trans hle_mul
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hs0 : 0 ≤ s := hs.1.le
      have hts_pos : 0 < t - s := by linarith [hs.2, hδ]
      have hte_pos : 0 < t - etaGrid n s := hts_pos.trans_le (sub_le_sub_left (etaGrid_le hn hs0) t)
      have hmvt := abs_rpow_sub_rpow_le' (by linarith : α ≤ 1) hts_pos hte_pos
      rw [min_eq_left (sub_le_sub_left (etaGrid_le hn hs0) t)] at hmvt
      have hsub_eq : |(t - etaGrid n s) - (t - s)| = s - etaGrid n s := by
        rw [show (t - etaGrid n s) - (t - s) = s - etaGrid n s by ring,
          abs_of_nonneg (self_sub_etaGrid_nonneg hn hs0)]
      rw [hsub_eq] at hmvt
      have hbd : |psi1 n α s t| ≤ |α| * (t - s) ^ (α - 1) * (n : ℝ)⁻¹ := by
        rw [psi1_def]
        exact hmvt.trans (mul_le_mul_of_nonneg_left (self_sub_etaGrid_le_inv hn s)
          (by positivity))
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hbd 2
      rw [sq_abs] at hsq
      refine hsq.trans_eq ?_
      have htp2 : ((t - s) ^ (α - 1)) ^ 2 = (t - s) ^ (2 * α - 2) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hts_pos.le]; congr 1; ring
      have hn2 : ((n : ℝ)⁻¹) ^ 2 = (n : ℝ) ^ (-(2 : ℝ)) := by
        rw [inv_pow, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_neg hn_pos.le]
        norm_num
      rw [mul_pow, mul_pow, sq_abs, htp2, hn2]; ring

/-- Appendix Lemma `lema2` (`main.tex:1905–1920`). -/
theorem lema2_psi1 {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2) :
    ∃ C > 0, ∀ n : ℕ, 0 < n → ∀ s : ℝ, 0 ≤ s →
      (n : ℝ) ^ (2 * α + 1) * ∫ u in (0 : ℝ)..s, psi1 n α u s ^ 2 ≤ C := by
  obtain ⟨C₁, hC₁, h_ineq1⟩ := alpha1_ineq1 hα_lo hα_hi
  refine ⟨C₁, hC₁, fun n hn s hs ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc (n : ℝ) ^ (2 * α + 1) * ∫ u in (0 : ℝ)..s, psi1 n α u s ^ 2
      ≤ (n : ℝ) ^ (2 * α + 1) * (C₁ * (n : ℝ) ^ (-(2 * α + 1))) :=
        mul_le_mul_of_nonneg_left (h_ineq1 n hn s hs) (Real.rpow_nonneg hn_pos.le _)
    _ = C₁ * ((n : ℝ) ^ (2 * α + 1) * (n : ℝ) ^ (-(2 * α + 1))) := by ring
    _ = C₁ := by rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, mul_one]

theorem intervalIntegrable_psi2_sq {n : ℕ} (hn : 0 < n) (α : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    IntervalIntegrable (fun u ↦ psi2 n α u s ^ 2) volume 0 (etaGrid n s) := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (etaGrid_nonneg n s)]
  by_cases heta0 : etaGrid n s = 0
  · rw [heta0, Ioo_self]; simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let B : ℝ := max ((n : ℝ) ^ (-α)) (s ^ α)
    let M : ℝ := (B + B) ^ 2
    have hm : AEStronglyMeasurable (fun u ↦ psi2 n α u s ^ 2)
        (volume.restrict (Ioo 0 (etaGrid n s))) :=
      ((measurable_psi2 n α s).pow_const 2).aestronglyMeasurable
    refine (integrableOn_const (by simp) (C := M)).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu0 : 0 ≤ u := hu.1.le
    have hle_sub := etaGrid_le_sub_of_lt hn hu0 hu.2
    have h_inv_le : (n : ℝ)⁻¹ ≤ etaGrid n s - etaGrid n u := by linarith
    have h_se : (n : ℝ)⁻¹ ≤ s - etaGrid n u :=
      h_inv_le.trans (sub_le_sub_right (etaGrid_le hn hs) _)
    have hbd_pow : ∀ x : ℝ, (n : ℝ)⁻¹ ≤ x → x ≤ s → x ^ α ≤ B := fun x hx1 hx2 ↦ by
      rcases le_or_gt 0 α with hα0 | hα0
      · exact (Real.rpow_le_rpow (le_trans (inv_nonneg.mpr hn_pos.le) hx1) hx2 hα0).trans
          (le_max_right _ _)
      · have hle := Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hn_pos) hx1 hα0.le
        rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_mul hn_pos.le, neg_one_mul] at hle
        exact hle.trans (le_max_left _ _)
    have hb1 := hbd_pow (s - etaGrid n u) h_se (sub_le_self s (etaGrid_nonneg n u))
    have hb2 := hbd_pow (etaGrid n s - etaGrid n u) h_inv_le
      ((sub_le_self (etaGrid n s) (etaGrid_nonneg n u)).trans (etaGrid_le hn hs))
    have h1_nn : 0 ≤ s - etaGrid n u := le_trans (inv_nonneg.mpr hn_pos.le) h_se
    have h2_nn : 0 ≤ etaGrid n s - etaGrid n u := le_trans (inv_nonneg.mpr hn_pos.le) h_inv_le
    have h_abs : |psi2 n α u s| ≤ B + B := by
      rw [psi2_def]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (Real.rpow_nonneg h1_nn _), abs_of_nonneg (Real.rpow_nonneg h2_nn _)]
      exact add_le_add hb1 hb2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h_abs 2
    rwa [sq_abs] at hsq

/-- Appendix Lemma `lema1` (`main.tex:1888–1903`). -/
theorem lema1_psi2 {α : ℝ} (hα_hi : α < 1 / 2) :
    ∃ C > 0, ∀ n : ℕ, 0 < n → ∀ s : ℝ, 0 ≤ s →
      (n : ℝ) ^ (2 * α + 1) * ∫ u in (0 : ℝ)..(etaGrid n s), psi2 n α u s ^ 2 ≤ C := by
  let S : ℝ := ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (2 * α - 2)
  have hS_sum : Summable fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ (2 * α - 2) :=
    summable_nat_succ_rpow' (by linarith)
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  let C : ℝ := α ^ 2 * S + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hS_nn) zero_lt_one
  refine ⟨C, hC, fun n hn s hs ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let k : ℕ := Nat.floor ((n : ℝ) * s)
  have heta_eq : etaGrid n s = (k : ℝ) / n := etaGrid_of_pos hn s
  rw [heta_eq]
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · rw [hk0, Nat.cast_zero, zero_div, intervalIntegral.integral_same, mul_zero]
    exact hC.le
  · have h_all : IntervalIntegrable (fun u ↦ psi2 n α u s ^ 2) volume 0 ((k : ℝ) / n) := by
      simpa [heta_eq] using intervalIntegrable_psi2_sq hn α hs
    have hi_mem : ∀ i ≤ k, ((i : ℝ) / n) ∈ Set.uIcc 0 ((k : ℝ) / n) := fun i hi ↦ by
      rw [Set.uIcc_of_le (by positivity)]
      exact ⟨by positivity, (div_le_div_iff_of_pos_right hn_pos).mpr (by exact_mod_cast hi)⟩
    have hsum_int : ∫ u in (0 : ℝ)..((k : ℝ) / n), psi2 n α u s ^ 2 =
        ∑ i ∈ Finset.range k,
          ∫ u in ((i : ℝ) / n)..(((i + 1 : ℕ) : ℝ) / n), psi2 n α u s ^ 2 := by
      have h0_eq : ((0 : ℕ) : ℝ) / n = 0 := by simp
      have hsum := intervalIntegral.sum_integral_adjacent_intervals
        (f := fun u ↦ psi2 n α u s ^ 2) (a := fun i : ℕ ↦ (i : ℝ) / n) (n := k)
        fun i hi ↦
          h_all.mono_set (uIcc_subset_uIcc (hi_mem i (Nat.le_of_lt hi)) (hi_mem (i + 1) hi))
      rw [h0_eq] at hsum
      exact hsum.symm
    have hpart : ∀ i ∈ Finset.range k,
        ∫ u in ((i : ℝ) / n)..(((i + 1 : ℕ) : ℝ) / n), psi2 n α u s ^ 2 ≤
          α ^ 2 * ((k - i : ℕ) : ℝ) ^ (2 * α - 2) * (n : ℝ) ^ (-(2 * α + 1)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hi_lt : (i : ℝ) / n ≤ ((i + 1 : ℕ) : ℝ) / n :=
        div_le_div_of_nonneg_right (by push_cast; linarith) hn_pos.le
      have hint_i : IntervalIntegrable (fun u ↦ psi2 n α u s ^ 2) volume
          ((i : ℝ) / n) (((i + 1 : ℕ) : ℝ) / n) :=
        h_all.mono_set (uIcc_subset_uIcc (hi_mem i (by omega)) (hi_mem (i + 1) (by omega)))
      have hint_c : IntervalIntegrable
          (fun _ : ℝ ↦ α ^ 2 * ((k - i : ℕ) : ℝ) ^ (2 * α - 2) * (n : ℝ) ^ (-(2 * α)))
          volume ((i : ℝ) / n) (((i + 1 : ℕ) : ℝ) / n) :=
        intervalIntegrable_const
      have hmi := intervalIntegral_mono_Ioo hi_lt hint_i hint_c ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hmi
        have hlen : (((i + 1 : ℕ) : ℝ) / n - (i : ℝ) / n) = (n : ℝ)⁻¹ := by
          push_cast; field_simp [hn_pos.ne']; ring
        rw [hlen] at hmi
        refine hmi.trans_eq ?_
        have hnp : (n : ℝ)⁻¹ * (n : ℝ) ^ (-(2 * α)) = (n : ℝ) ^ (-(2 * α + 1)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; ring_nf
        calc (n : ℝ)⁻¹ * (α ^ 2 * ((k - i : ℕ) : ℝ) ^ (2 * α - 2) * (n : ℝ) ^ (-(2 * α)))
            = α ^ 2 * ((k - i : ℕ) : ℝ) ^ (2 * α - 2) *
                ((n : ℝ)⁻¹ * (n : ℝ) ^ (-(2 * α))) := by ring
          _ = α ^ 2 * ((k - i : ℕ) : ℝ) ^ (2 * α - 2) * (n : ℝ) ^ (-(2 * α + 1)) := by rw [hnp]
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have heta_u : etaGrid n u = (i : ℝ) / n := etaGrid_eq_of_mem_Ico hn hu.1.le hu.2
        have hgap_pos : 0 < ((k - i : ℕ) : ℝ) / n :=
          div_pos (Nat.cast_pos.mpr (by omega)) hn_pos
        have h_sub_eq : (k : ℝ) / n - (i : ℝ) / n = ((k - i : ℕ) : ℝ) / n := by
          have : ((k - i : ℕ) : ℝ) = (k : ℝ) - (i : ℝ) := by exact_mod_cast Nat.cast_sub hi.le
          rw [this, sub_div]
        have h_eta_le : (k : ℝ) / n ≤ s := by simpa [heta_eq] using etaGrid_le hn hs
        have h_se : ((k - i : ℕ) : ℝ) / n ≤ s - etaGrid n u := by
          rw [heta_u, ← h_sub_eq]; linarith
        have h_ee : ((k - i : ℕ) : ℝ) / n = etaGrid n s - etaGrid n u := by
          rw [heta_eq, heta_u, h_sub_eq]
        have h1_pos : 0 < etaGrid n s - etaGrid n u := by linarith
        have h2_pos : 0 < s - etaGrid n u := by linarith
        have hmvt := abs_rpow_sub_rpow_le' (by linarith : α ≤ 1) h1_pos h2_pos
        rw [min_eq_left (sub_le_sub_right (etaGrid_le hn hs) _)] at hmvt
        have h_diff : |(s - etaGrid n u) - (etaGrid n s - etaGrid n u)| = s - etaGrid n s := by
          rw [show (s - etaGrid n u) - (etaGrid n s - etaGrid n u) = s - etaGrid n s by ring,
            abs_of_nonneg (self_sub_etaGrid_nonneg hn hs)]
        rw [h_diff] at hmvt
        have hpow_eq : (etaGrid n s - etaGrid n u) ^ (α - 1) =
            (((k - i : ℕ) : ℝ) / n) ^ (α - 1) := by rw [← h_ee]
        have hbd : |psi2 n α u s| ≤
            |α| * (((k - i : ℕ) : ℝ) / n) ^ (α - 1) * (n : ℝ)⁻¹ := by
          rw [psi2_def, ← hpow_eq]
          exact hmvt.trans (mul_le_mul_of_nonneg_left (self_sub_etaGrid_le_inv hn s)
            (by positivity))
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hbd 2
        rw [sq_abs] at hsq
        refine hsq.trans_eq ?_
        have hdiv_p : ((((k - i : ℕ) : ℝ) / n) ^ (α - 1)) ^ 2 =
            ((k - i : ℕ) : ℝ) ^ (2 * α - 2) * (n : ℝ) ^ (2 - 2 * α) := by
          rw [← Real.rpow_two, ← Real.rpow_mul hgap_pos.le,
            Real.div_rpow (Nat.cast_nonneg _) hn_pos.le, div_eq_mul_inv,
            ← Real.rpow_neg hn_pos.le,
            show (α - 1) * 2 = 2 * α - 2 by ring,
            show -(2 * α - 2) = 2 - 2 * α by ring]
        have hn_p : (n : ℝ) ^ (2 - 2 * α) * ((n : ℝ)⁻¹) ^ 2 = (n : ℝ) ^ (-(2 * α)) := by
          rw [inv_pow, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_neg hn_pos.le,
            ← Real.rpow_add hn_pos]
          congr 1; norm_num; ring
        calc (|α| * (((k - i : ℕ) : ℝ) / n) ^ (α - 1) * (n : ℝ)⁻¹) ^ 2
            = α ^ 2 * ((((k - i : ℕ) : ℝ) / n) ^ (α - 1)) ^ 2 * ((n : ℝ)⁻¹) ^ 2 := by
              rw [mul_pow, mul_pow, sq_abs]
          _ = α ^ 2 * ((k - i : ℕ) : ℝ) ^ (2 * α - 2) *
                ((n : ℝ) ^ (2 - 2 * α) * ((n : ℝ)⁻¹) ^ 2) := by rw [hdiv_p]; ring
          _ = α ^ 2 * ((k - i : ℕ) : ℝ) ^ (2 * α - 2) * (n : ℝ) ^ (-(2 * α)) := by rw [hn_p]
    have hsum_le : ∑ i ∈ Finset.range k, ((k - i : ℕ) : ℝ) ^ (2 * α - 2) ≤ S := by
      have hperm : ∑ i ∈ Finset.range k, ((k - i : ℕ) : ℝ) ^ (2 * α - 2) =
          ∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) ^ (2 * α - 2) := by
        refine Finset.sum_bij (fun i _ ↦ k - 1 - i) (fun i hi ↦ ?_)
          (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun j hj ↦ ?_) (fun i hi ↦ ?_)
        · rw [Finset.mem_range] at hi ⊢; omega
        · rw [Finset.mem_range] at hi₁ hi₂; omega
        · rw [Finset.mem_range] at hj
          exact ⟨k - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
        · rw [Finset.mem_range] at hi
          congr 2; omega
      rw [hperm]
      exact hS_sum.sum_le_tsum (Finset.range k) fun j _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hbd_int : ∫ u in (0 : ℝ)..((k : ℝ) / n), psi2 n α u s ^ 2 ≤
        (α ^ 2 * S) * (n : ℝ) ^ (-(2 * α + 1)) := by
      calc ∫ u in (0 : ℝ)..((k : ℝ) / n), psi2 n α u s ^ 2
          = ∑ i ∈ Finset.range k,
              ∫ u in ((i : ℝ) / n)..(((i + 1 : ℕ) : ℝ) / n), psi2 n α u s ^ 2 := hsum_int
        _ ≤ ∑ i ∈ Finset.range k,
              α ^ 2 * ((k - i : ℕ) : ℝ) ^ (2 * α - 2) * (n : ℝ) ^ (-(2 * α + 1)) :=
            Finset.sum_le_sum hpart
        _ = α ^ 2 * (n : ℝ) ^ (-(2 * α + 1)) *
              ∑ i ∈ Finset.range k, ((k - i : ℕ) : ℝ) ^ (2 * α - 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ α ^ 2 * (n : ℝ) ^ (-(2 * α + 1)) * S :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (α ^ 2 * S) * (n : ℝ) ^ (-(2 * α + 1)) := by ring
    calc (n : ℝ) ^ (2 * α + 1) * ∫ u in (0 : ℝ)..((k : ℝ) / n), psi2 n α u s ^ 2
        ≤ (n : ℝ) ^ (2 * α + 1) * ((α ^ 2 * S) * (n : ℝ) ^ (-(2 * α + 1))) :=
          mul_le_mul_of_nonneg_left hbd_int (Real.rpow_nonneg hn_pos.le _)
      _ = (α ^ 2 * S) * ((n : ℝ) ^ (2 * α + 1) * (n : ℝ) ^ (-(2 * α + 1))) := by ring
      _ = α ^ 2 * S := by rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ C := by dsimp only [C]; linarith

end

end

end Papers.arxiv_2203_02460
