module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Cazeaux, Drake Clark, Rebecca Engelke,
   Philip Kim, Mitchell Luskin, "Relaxation and domain wall structure of bilayer moire systems",
   arXiv:2211.12274 (v2), https://arxiv.org/abs/2211.12274. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Dimensional Domain Wall Soliton Profile

Formalization under standard Lean axioms of the one-dimensional domain wall boundary value
problem $\psi'' = U'(\psi)$ with $\psi(0) = 0$ and $\psi(t) \to \pm 1$ as $t \to \pm \infty$ for
symmetric double-well potentials $U : \mathbb{R} \to \mathbb{R}$.

## Main declarations
- `Papers.arxiv_2211_12274.IsDoubleWellPotential`: symmetric $C^2$ double-well potential with
  nondegenerate minima at $\pm 1$ where $U(\pm 1) = 0$ and $U''(\pm 1) = 1$.
- `Papers.arxiv_2211_12274.IsDomainWallKink`: centered $C^2$ kink solution of $\psi'' = U'(\psi)$
  connecting $-1$ at $-\infty$ to $+1$ at $+\infty$.
- `Papers.arxiv_2211_12274.existsUnique_domainWallKink`: existence and uniqueness of the
  domain wall kink under $C^2$ regularity of $U$.
- `Papers.arxiv_2211_12274.domainWallKink_asymptotics`: exponential asymptotic bounds
  $|\psi(t) \pm 1 \mp \kappa e^{\mp t}| \le C e^{\mp 2t}$ under $C^3$ regularity of $U$.
- `Papers.arxiv_2211_12274.allenCahnPotential`, `Papers.arxiv_2211_12274.allenCahnKink`:
  quartic Allen-Cahn double-well potential and hyperbolic tangent kink witness.
- `Papers.arxiv_2211_12274.sineGordonPotential`, `Papers.arxiv_2211_12274.sineGordonKink`:
  periodic sine-Gordon potential and Gudermannian kink witness.

## Source correspondence
- `arXiv:2211.12274v2` (`Revision.tex`, Section 3.2, equations `(eq:DW)` and Proposition
  `prop:dw`): existence and uniqueness of the centered kink profile (`existsUnique_domainWallKink`),
  exponential asymptotics (`domainWallKink_asymptotics`), and analytic Allen-Cahn and sine-Gordon
  soliton examples.

## Formalization Notes
- In `Revision.tex` Section 3.2 Proposition `prop:dw`, existence and uniqueness of the profile
  $\psi$ hold under the stated $C^2$ regularity hypothesis (`ContDiff ℝ 2 U`), whereas the
  exponential remainder estimate $|\psi(t) - 1 + \kappa e^{-t}| \le C e^{-2t}$ requires slightly
  stronger regularity at the minima $\pm 1$ (such as $C^3$ regularity `ContDiff ℝ 3 U` or Hölder
  continuity of $U''$ at $\pm 1$). For a $C^2$ potential behaving near $x = 1$ like
  $\frac{1}{2}(1-x)^2 + (1-x)^2 / |\ln(1-x)|$, the quadrature remainder integral
  $\int_0^1 ((2U(x))^{-1/2} - (1-x)^{-1})\,dx$ diverges and $1 - \psi(t)$ lacks a finite positive
  exponential prefactor $\kappa$.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_12274

open Filter MeasureTheory Set Topology
open scoped Interval

/-! ### Double-well potentials and domain wall kinks -/

/-- A normalized symmetric double-well potential `U : ℝ → ℝ`: even, `C^2`, globally
nonnegative with minima `U (±1) = 0`, strictly positive on `(-1, 1)`, and with unit second
derivative `U'' (±1) = 1` at both minima. -/
@[expose] def IsDoubleWellPotential (U : ℝ → ℝ) : Prop :=
  (∀ x, U (-x) = U x) ∧ ContDiff ℝ 2 U ∧ ((∀ x, 0 ≤ U x) ∧ U 1 = 0 ∧ U (-1) = 0) ∧
    (∀ x, -1 < x → x < 1 → 0 < U x) ∧ (deriv (deriv U) 1 = 1 ∧ deriv (deriv U) (-1) = 1)

theorem isDoubleWellPotential_def (U : ℝ → ℝ) :
    IsDoubleWellPotential U ↔ (∀ x, U (-x) = U x) ∧ ContDiff ℝ 2 U ∧
      ((∀ x, 0 ≤ U x) ∧ U 1 = 0 ∧ U (-1) = 0) ∧ (∀ x, -1 < x → x < 1 → 0 < U x) ∧
      (deriv (deriv U) 1 = 1 ∧ deriv (deriv U) (-1) = 1) :=
  Iff.rfl

@[simp, grind =]
theorem isDoubleWellPotential_iff (U : ℝ → ℝ) :
    IsDoubleWellPotential U ↔ (∀ x, U (-x) = U x) ∧ ContDiff ℝ 2 U ∧
      ((∀ x, 0 ≤ U x) ∧ U 1 = 0 ∧ U (-1) = 0) ∧ (∀ x, -1 < x → x < 1 → 0 < U x) ∧
      (deriv (deriv U) 1 = 1 ∧ deriv (deriv U) (-1) = 1) :=
  Iff.rfl

/-- A centered one-dimensional domain wall kink profile `ψ : ℝ → ℝ` for a potential
`U : ℝ → ℝ`: a `C^2` solution of `ψ'' = U'(ψ)` with `ψ 0 = 0` and `ψ(t) → ±1` as `t → ±∞`. -/
@[expose] def IsDomainWallKink (U ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 ψ ∧ (∀ t, deriv (deriv ψ) t = deriv U (ψ t)) ∧ ψ 0 = 0 ∧
    Tendsto ψ atTop (nhds 1) ∧ Tendsto ψ atBot (nhds (-1))

theorem isDomainWallKink_def (U ψ : ℝ → ℝ) :
    IsDomainWallKink U ψ ↔ ContDiff ℝ 2 ψ ∧ (∀ t, deriv (deriv ψ) t = deriv U (ψ t)) ∧
      ψ 0 = 0 ∧ Tendsto ψ atTop (nhds 1) ∧ Tendsto ψ atBot (nhds (-1)) :=
  Iff.rfl

@[simp, grind =]
theorem isDomainWallKink_iff (U ψ : ℝ → ℝ) :
    IsDomainWallKink U ψ ↔ ContDiff ℝ 2 ψ ∧ (∀ t, deriv (deriv ψ) t = deriv U (ψ t)) ∧
      ψ 0 = 0 ∧ Tendsto ψ atTop (nhds 1) ∧ Tendsto ψ atBot (nhds (-1)) :=
  Iff.rfl

/-! ### Elementary calculus helpers for double-well potentials -/

private lemma deriv_even_neg {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (heven : ∀ x, f (-x) = f x) (x : ℝ) : deriv f (-x) = -deriv f x := by
  have hcomp : HasDerivAt (fun y ↦ f (-y)) (deriv f (-x) * (-1)) x :=
    (hf (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
  rw [show (fun y ↦ f (-y)) = f from funext heven] at hcomp; linarith [hcomp.deriv]

private lemma exists_uIcc_eq {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) {c : ℝ}
    (hca : f a ≤ c) (hcb : c ≤ f b) : ∃ s ∈ [[a, b]], f s = c :=
  intermediate_value_uIcc hf.continuousOn ⟨min_le_of_left_le hca, le_max_of_le_right hcb⟩

private lemma intervalIntegrable_one_sub_inv {a y : ℝ} (hay : a ≤ y) (hy : y < 1) :
    IntervalIntegrable (fun x : ℝ ↦ (1 - x)⁻¹) volume a y := by
  refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hay]
  exact (continuous_const.sub continuous_id).continuousOn.inv₀
    fun x hx ↦ sub_ne_zero.mpr (by dsimp; linarith [hy, hx.2])

private lemma integral_one_sub_inv {a y : ℝ} (hay : a ≤ y) (hy : y < 1) :
    ∫ x in a..y, (1 - x)⁻¹ = Real.log (1 - a) - Real.log (1 - y) := by
  have hd : ∀ x ∈ uIcc a y, HasDerivAt (fun s ↦ -Real.log (1 - s)) (1 - x)⁻¹ x := fun x hx ↦ by
    rw [uIcc_of_le hay] at hx
    exact (((hasDerivAt_id x).const_sub 1).log
      (sub_ne_zero.mpr (by dsimp; linarith [hy, hx.2]))).neg.congr_deriv (by simp; field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (intervalIntegrable_one_sub_inv hay hy)]
  ring

private lemma doubleWell_deriv_one {U : ℝ → ℝ} (hU : IsDoubleWellPotential U) :
    deriv U 1 = 0 ∧ deriv U (-1) = 0 := by
  rcases hU with ⟨_, _, ⟨hnonneg, h1, hm1⟩, _, _⟩
  exact ⟨IsLocalMin.deriv_eq_zero (Eventually.of_forall fun x ↦ h1 ▸ hnonneg x),
    IsLocalMin.deriv_eq_zero (Eventually.of_forall fun x ↦ hm1 ▸ hnonneg x)⟩

private lemma doubleWell_upper_near_one {U : ℝ → ℝ} (hU : IsDoubleWellPotential U) :
    ∃ δ > 0, δ ≤ 1 / 2 ∧ ∀ x ∈ Icc (1 - δ) 1, U x ≤ 2 * (1 - x) ^ 2 := by
  obtain ⟨hd1, _⟩ := doubleWell_deriv_one hU
  rcases hU with ⟨_, hC2, ⟨_, h1, _⟩, _, ⟨hdd1, _⟩⟩
  have hU'1 : ContDiff ℝ 1 (deriv U) := (show ContDiff ℝ ((1 : ℕ∞) + 1) U from hC2).deriv'
  obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp hU'1.continuous_deriv_one.continuousAt 1 (by norm_num))
  refine ⟨min (r / 2) (1 / 2), lt_min (half_pos hr0) (by norm_num), min_le_right _ _, fun x hx ↦ ?_⟩
  have hU_diff := hC2.differentiable (by decide)
  have hU'_diff := hU'1.differentiable (by decide)
  have hdd_le : ∀ z ∈ Icc x 1, deriv (deriv U) z ≤ 2 := fun z hz ↦ by
    have hdist : dist z 1 < r := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hz.2), neg_sub]
      calc 1 - z ≤ 1 - x := sub_le_sub_left hz.1 1
        _ ≤ min (r / 2) (1 / 2) := sub_le_comm.mp hx.1
        _ ≤ r / 2 := min_le_left _ _
        _ < r := half_lt_self hr0
    have hdz := hr hdist; rw [Real.dist_eq, hdd1] at hdz; linarith [(abs_lt.mp hdz).2]
  have hd_bound : ∀ z ∈ Icc x 1, -deriv U z ≤ 2 * (1 - z) := fun z hz ↦ by
    rcases eq_or_lt_of_le hz.2 with rfl | hz1
    · simp [hd1]
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (deriv U) (deriv (deriv U)) hz1
        hU'_diff.continuous.continuousOn (fun w _ ↦ (hU'_diff w).hasDerivAt)
      rw [hd1, zero_sub, eq_div_iff (sub_ne_zero.mpr hz1.ne')] at hslope
      nlinarith [hdd_le ξ ⟨hz.1.trans hξ.1.le, hξ.2.le⟩, sub_pos.mpr hz1]
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · simp [h1]
  · obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope U (deriv U) hx1
      hU_diff.continuous.continuousOn (fun w _ ↦ (hU_diff w).hasDerivAt)
    rw [h1, zero_sub, eq_div_iff (sub_ne_zero.mpr hx1.ne')] at hslope
    have h1x : 0 < 1 - x := sub_pos.mpr hx1; have hzx : 1 - z ≤ 1 - x := sub_le_sub_left hz.1.le 1
    nlinarith [hd_bound z ⟨hz.1.le, hz.2.le⟩]

private lemma mvt_pow_bound {f f' : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hf' : ∀ w ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' w) w) (hf1 : f 1 = 0)
    {C : ℝ} (hC : 0 ≤ C) {k : ℕ} (hk : ∀ w ∈ Icc (0 : ℝ) 1, |f' w| ≤ C * (1 - w) ^ k) :
    ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ C * (1 - x) ^ (k + 1) := fun x hx ↦ by
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · simp [hf1]
  · obtain ⟨w, hw, hslope⟩ := exists_hasDerivAt_eq_slope f f' hx1
      (hf.mono (Icc_subset_Icc_left hx.1)) fun y hy ↦ hf' y ⟨hx.1.trans_lt hy.1, hy.2⟩
    rw [hf1, zero_sub, eq_div_iff (sub_ne_zero.mpr hx1.ne')] at hslope
    have h1x : 0 < 1 - x := sub_pos.mpr hx1
    calc |f x| = |f' w| * (1 - x) := by
          rw [← abs_neg (f x), ← hslope, abs_mul, abs_of_pos h1x, mul_comm]
      _ ≤ (C * (1 - w) ^ k) * (1 - x) :=
          mul_le_mul_of_nonneg_right (hk w ⟨hx.1.trans hw.1.le, hw.2.le⟩) h1x.le
      _ ≤ (C * (1 - x) ^ k) * (1 - x) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sub_nonneg.mpr hw.2.le) (by linarith [hw.1]) k) hC) h1x.le
      _ = C * (1 - x) ^ (k + 1) := by ring

private lemma doubleWell_taylor_three {U : ℝ → ℝ} (hU : IsDoubleWellPotential U)
    (hU3 : ContDiff ℝ 3 U) :
    ∃ M ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1, |U x - (1 - x) ^ 2 / 2| ≤ M * (1 - x) ^ 3 := by
  have hd1 : deriv U 1 = 0 := (doubleWell_deriv_one hU).1
  rcases hU with ⟨_, hU2, ⟨_, h1, _⟩, _, ⟨hdd1, _⟩⟩
  let R : ℝ → ℝ := fun x ↦ U x - (1 - x) ^ 2 / 2
  have hR3 : ContDiff ℝ 3 R :=
    hU3.sub ((contDiff_const.sub contDiff_id).pow 2 |>.div_const 2)
  have hR'2 : ContDiff ℝ 2 (deriv R) := (show ContDiff ℝ ((2 : ℕ∞) + 1) R from hR3).deriv'
  have hR''1 : ContDiff ℝ 1 (deriv (deriv R)) :=
    (show ContDiff ℝ ((1 : ℕ∞) + 1) (deriv R) from hR'2).deriv'
  have hR'_eq : ∀ x, deriv R x = deriv U x + (1 - x) := fun x ↦ by
    have h1' : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ 2 / 2) (-(1 - x)) x :=
      ((hasDerivAt_id x).const_sub 1 |>.pow 2).div_const 2 |>.congr_deriv (by norm_num; ring)
    exact ((hU3.differentiable (by decide) x).hasDerivAt.sub h1').congr_deriv (by ring) |>.deriv
  have hR'1 : deriv R 1 = 0 := by simp [hR'_eq, hd1]
  have hR''_eq : ∀ x, deriv (deriv R) x = deriv (deriv U) x - 1 := fun x ↦ by
    rw [show deriv R = fun y ↦ deriv U y + (1 - y) from funext hR'_eq]
    have hU'1 : ContDiff ℝ 1 (deriv U) := (show ContDiff ℝ ((1 : ℕ∞) + 1) U from hU2).deriv'
    exact ((hU'1.differentiable (by decide) x).hasDerivAt.add
      ((hasDerivAt_id x).const_sub 1)).congr_deriv (by ring) |>.deriv
  have hR''1_val : deriv (deriv R) 1 = 0 := by simp [hR''_eq, hdd1]
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
    hR''1.continuous_deriv_one.norm.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun x hx ↦ ?_⟩
  set M := max M₀ 0; have hM0 : 0 ≤ M := le_max_right M₀ 0
  have hM2 : ∀ z ∈ Icc (0 : ℝ) 1, |deriv (deriv R) z| ≤ M * (1 - z) := fun z hz ↦ by
    have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (C := M)
      (fun y _ ↦ hR''1.differentiable (by decide) y)
      (fun y hy ↦ (hM₀ ⟨y, hy, rfl⟩).trans (le_max_left M₀ 0))
      (convex_Icc 0 1) hz (right_mem_Icc.mpr zero_le_one)
    rwa [Real.norm_eq_abs, hR''1_val, zero_sub, abs_neg, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hz.2)] at hlip
  have hM1 : ∀ w ∈ Icc (0 : ℝ) 1, |deriv R w| ≤ M * (1 - w) ^ 2 :=
    mvt_pow_bound hR'2.continuous.continuousOn
      (fun y _ ↦ hR'2.differentiable (by decide) y |>.hasDerivAt) hR'1 hM0
      (by simpa using hM2)
  exact mvt_pow_bound hR3.continuous.continuousOn
    (fun y _ ↦ hR3.differentiable (by decide) y |>.hasDerivAt) (by simp [R, h1]) hM0 hM1 x hx

/-! ### Quadrature map and uniqueness -/

private def kinkQuadrature (U : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..y, (Real.sqrt (2 * U x))⁻¹

private lemma kinkQuadrature_neg {U : ℝ → ℝ} (heven : ∀ x, U (-x) = U x) (y : ℝ) :
    kinkQuadrature U (-y) = -kinkQuadrature U y := by
  simp only [kinkQuadrature]
  have hfun : (fun x ↦ (Real.sqrt (2 * U x))⁻¹) = fun x ↦ (Real.sqrt (2 * U (-x)))⁻¹ := by
    ext x; rw [heven x]
  rw [hfun, intervalIntegral.integral_comp_neg (f := fun x ↦ (Real.sqrt (2 * U x))⁻¹),
    neg_zero, neg_neg, intervalIntegral.integral_symm, ← hfun]

private lemma continuousOn_inv_sqrt_two_mul {U : ℝ → ℝ} (hU : IsDoubleWellPotential U) :
    ContinuousOn (fun x ↦ (Real.sqrt (2 * U x))⁻¹) (Ioo (-1) 1) := by
  rcases hU with ⟨_, hC2, _, hpos, _⟩
  exact ContinuousOn.inv₀ ((continuousOn_const.mul hC2.continuous.continuousOn).sqrt)
    fun x hx ↦ Real.sqrt_ne_zero'.mpr (mul_pos two_pos (hpos x hx.1 hx.2))

private lemma hasDerivAt_kinkQuadrature {U : ℝ → ℝ} (hU : IsDoubleWellPotential U)
    {y : ℝ} (hy : y ∈ Ioo (-1) 1) :
    HasDerivAt (kinkQuadrature U) (Real.sqrt (2 * U y))⁻¹ y := by
  let g : ℝ → ℝ := fun x ↦ (Real.sqrt (2 * U x))⁻¹
  have hg_cont : ContinuousOn g (Ioo (-1) 1) := continuousOn_inv_sqrt_two_mul hU
  let a : ℝ := (-1 + y) / 2; let b : ℝ := (y + 1) / 2
  have hay : a < y := by dsimp [a]; linarith [hy.1]
  have hyb : y < b := by dsimp [b]; linarith [hy.2]
  have hab_sub : Icc a b ⊆ Ioo (-1) 1 := fun z hz ↦ by
    dsimp [a, b] at hz; exact ⟨by linarith [hy.1, hz.1], by linarith [hy.2, hz.2]⟩
  have hint_0a : IntervalIntegrable g volume 0 a :=
    (hg_cont.mono ((convex_Ioo (-1) 1).ordConnected.uIcc_subset ⟨by norm_num, by norm_num⟩
      (hab_sub (left_mem_Icc.mpr (hay.trans hyb).le)))).intervalIntegrable
  have hint_ab : IntervalIntegrable g volume a b :=
    (hg_cont.mono hab_sub).intervalIntegrable_of_Icc (hay.trans hyb).le
  have hderiv_a : HasDerivAt (fun u ↦ ∫ x in a..u, g x) (g y) y := by
    refine intervalIntegral.integral_hasDerivAt_right (hint_ab.mono_set ?_)
      (hg_cont.stronglyMeasurableAtFilter isOpen_Ioo y hy)
      (hg_cont.continuousAt (Ioo_mem_nhds hy.1 hy.2))
    rw [uIcc_of_le hay.le, uIcc_of_le (hay.trans hyb).le]; exact Icc_subset_Icc_right hyb.le
  have heq : ∀ᶠ u in 𝓝 y, kinkQuadrature U u = (∫ x in (0 : ℝ)..a, g x) + ∫ x in a..u, g x := by
    filter_upwards [Ioo_mem_nhds hay hyb] with u hu
    have hau_sub : uIcc a u ⊆ Ioo (-1) 1 := (convex_Ioo (-1) 1).ordConnected.uIcc_subset
      (hab_sub (left_mem_Icc.mpr (hay.trans hyb).le)) (hab_sub ⟨hu.1.le, hu.2.le⟩)
    exact (intervalIntegral.integral_add_adjacent_intervals hint_0a
      (hg_cont.mono hau_sub).intervalIntegrable).symm
  exact (hderiv_a.const_add (∫ x in (0 : ℝ)..a, g x)).congr_of_eventuallyEq heq

private lemma strictMonoOn_kinkQuadrature {U : ℝ → ℝ} (hU : IsDoubleWellPotential U) :
    StrictMonoOn (kinkQuadrature U) (Ioo (-1) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo (-1) 1)
    (fun y hy ↦ (hasDerivAt_kinkQuadrature hU hy).continuousAt.continuousWithinAt) fun y hy ↦ ?_
  rw [interior_Ioo] at hy; rw [(hasDerivAt_kinkQuadrature hU hy).deriv]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos two_pos (hU.2.2.2.1 y hy.1 hy.2)))

private lemma tendsto_kinkQuadrature_one {U : ℝ → ℝ} (hU : IsDoubleWellPotential U) :
    Tendsto (kinkQuadrature U) (𝓝[<] 1) atTop := by
  obtain ⟨δ, hδ0, hδ12, hU_upper⟩ := doubleWell_upper_near_one hU
  let a : ℝ := 1 - δ
  have ha_mem : a ∈ Ioo (-1) 1 := ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have hg_cont := continuousOn_inv_sqrt_two_mul hU
  have hint_0a : IntervalIntegrable (fun x ↦ (Real.sqrt (2 * U x))⁻¹) volume 0 a :=
    (hg_cont.mono ((convex_Ioo (-1) 1).ordConnected.uIcc_subset
      ⟨by norm_num, by norm_num⟩ ha_mem)).intervalIntegrable
  have hlow : ∀ y ∈ Ico a 1,
      kinkQuadrature U a + (Real.log δ - Real.log (1 - y)) / 2 ≤ kinkQuadrature U y := by
    intro y hy
    have hint_ay : IntervalIntegrable (fun x ↦ (Real.sqrt (2 * U x))⁻¹) volume a y :=
      (hg_cont.mono ((convex_Ioo (-1) 1).ordConnected.uIcc_subset
        ha_mem ⟨by linarith [ha_mem.1, hy.1], hy.2⟩)).intervalIntegrable
    have hint_half : IntervalIntegrable (fun x : ℝ ↦ (2 * (1 - x))⁻¹) volume a y := by
      refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hy.1]
      exact (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn.inv₀
        fun x hx ↦ mul_ne_zero two_ne_zero (sub_ne_zero.mpr (by dsimp; linarith [hy.2, hx.2]))
    have hmono : (∫ x in a..y, (2 * (1 - x))⁻¹) ≤ ∫ x in a..y, (Real.sqrt (2 * U x))⁻¹ := by
      refine intervalIntegral.integral_mono_on hy.1 hint_half hint_ay fun x hx ↦ ?_
      have hsq : Real.sqrt (2 * U x) ≤ 2 * (1 - x) := by
        calc Real.sqrt (2 * U x) ≤ Real.sqrt ((2 * (1 - x)) ^ 2) :=
              Real.sqrt_le_sqrt (by linarith [hU_upper x ⟨hx.1, (hx.2.trans_lt hy.2).le⟩])
          _ = 2 * (1 - x) := Real.sqrt_sq (by linarith [hx.2.trans_lt hy.2])
      exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos two_pos
        (hU.2.2.2.1 x (by linarith [ha_mem.1, hx.1]) (hx.2.trans_lt hy.2)))) hsq
    have hsplit : kinkQuadrature U y = kinkQuadrature U a + ∫ x in a..y, (Real.sqrt (2 * U x))⁻¹ :=
      (intervalIntegral.integral_add_adjacent_intervals hint_0a hint_ay).symm
    have hhalf : ∫ x in a..y, (2 * (1 - x))⁻¹ = (Real.log δ - Real.log (1 - y)) / 2 := by
      rw [show (fun x : ℝ ↦ (2 * (1 - x))⁻¹) = fun x ↦ (2 : ℝ)⁻¹ * (1 - x)⁻¹ by ext x; field_simp,
        intervalIntegral.integral_const_mul, integral_one_sub_inv hy.1 hy.2,
        show 1 - a = δ by dsimp [a]; ring, div_eq_inv_mul]
    linarith
  have htend_log : Tendsto (fun y ↦ kinkQuadrature U a + (Real.log δ - Real.log (1 - y)) / 2)
      (𝓝[<] 1) atTop := by
    have hc : Continuous (fun y : ℝ ↦ 1 - y) := by fun_prop
    have h1y_cont : Tendsto (fun y : ℝ ↦ 1 - y) (𝓝[<] 1) (𝓝 0) := by
      simpa using (hc.continuousAt (x := 1)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    have h1y : Tendsto (fun y : ℝ ↦ 1 - y) (𝓝[<] 1) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨h1y_cont, Eventually.mono self_mem_nhdsWithin fun y (hy : y < 1) ↦ sub_pos.mpr hy⟩
    have hsub_top : Tendsto (fun y : ℝ ↦ Real.log δ - Real.log (1 - y)) (𝓝[<] 1) atTop := by
      simpa [sub_eq_add_neg] using tendsto_const_nhds.add_atTop
        (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1y))
    exact tendsto_const_nhds.add_atTop (hsub_top.atTop_div_const two_pos)
  exact tendsto_atTop_mono' (𝓝[<] 1) (Eventually.mono (Ico_mem_nhdsLT ha_mem.2) hlow) htend_log

private lemma tendsto_kinkQuadrature_neg_one {U : ℝ → ℝ} (hU : IsDoubleWellPotential U) :
    Tendsto (kinkQuadrature U) (𝓝[>] (-1)) atBot := by
  have hc : Continuous (fun y : ℝ ↦ -y) := by fun_prop
  have hcont : Tendsto (fun y : ℝ ↦ -y) (𝓝[>] (-1)) (𝓝 1) := by
    simpa using (hc.continuousAt (x := (-1 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (-1 : ℝ)))
  have hneg : Tendsto (fun y : ℝ ↦ -y) (𝓝[>] (-1)) (𝓝[<] 1) := tendsto_nhdsWithin_iff.mpr
    ⟨hcont, Eventually.mono self_mem_nhdsWithin fun y (hy : -1 < y) ↦ neg_lt.mpr hy⟩
  refine (tendsto_neg_atTop_atBot.comp ((tendsto_kinkQuadrature_one hU).comp hneg)).congr fun y ↦ ?_
  dsimp only [Function.comp_apply]; rw [kinkQuadrature_neg hU.1 y, neg_neg]

private lemma kink_energy_zero {U ψ : ℝ → ℝ} (hU : IsDoubleWellPotential U)
    (hψ : IsDomainWallKink U ψ) : ∀ t, (deriv ψ t) ^ 2 = 2 * U (ψ t) := by
  rcases hU with ⟨_, hU2, ⟨_, h1, _⟩, _, _⟩; rcases hψ with ⟨hψ2, hode, _, htTop, _⟩
  have hψ'1 : ContDiff ℝ 1 (deriv ψ) := (show ContDiff ℝ ((1 : ℕ∞) + 1) ψ from hψ2).deriv'
  have hψ_diff := hψ2.differentiable (by decide)
  have hψ'_diff := hψ'1.differentiable (by decide); have hU_diff := hU2.differentiable (by decide)
  let E : ℝ → ℝ := fun t ↦ (deriv ψ t) ^ 2 / 2 - U (ψ t)
  have hE_deriv : ∀ t, HasDerivAt E 0 t := fun t ↦ by
    have h1' : HasDerivAt (fun s ↦ (deriv ψ s) ^ 2 / 2) (deriv ψ t * deriv (deriv ψ) t) t :=
      (((hψ'_diff t).hasDerivAt.pow 2).div_const 2).congr_deriv (by norm_num; ring)
    have h2' : HasDerivAt (fun s ↦ U (ψ s)) (deriv U (ψ t) * deriv ψ t) t :=
      (hU_diff (ψ t)).hasDerivAt.comp t (hψ_diff t).hasDerivAt
    exact (h1'.sub h2').congr_deriv (by rw [hode t]; ring)
  have hE_const : ∀ t, E t = E 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hE_deriv s).differentiableAt)
      (fun s ↦ (hE_deriv s).deriv) t 0
  have hE0 : E 0 = 0 := by
    have hU_tend : Tendsto (fun t ↦ U (ψ t)) atTop (nhds 0) := by
      simpa [Function.comp_def, h1] using hU2.continuous.continuousAt.tendsto.comp htTop
    have hsq_tend : Tendsto (fun t ↦ (deriv ψ t) ^ 2) atTop (nhds (2 * E 0)) := by
      have hfun : (fun t ↦ (deriv ψ t) ^ 2) = fun t ↦ 2 * E 0 + 2 * U (ψ t) := by
        ext t; have hEt := hE_const t; dsimp [E] at hEt ⊢; linarith
      rw [hfun]; simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hU_tend)
    by_contra hne; rcases lt_or_gt_of_ne hne with hneg | hpos
    · linarith [ge_of_tendsto hsq_tend (Eventually.of_forall fun t ↦ sq_nonneg (deriv ψ t))]
    · obtain ⟨T₀, hT₀⟩ :=
        eventually_atTop.mp (hsq_tend (Ici_mem_nhds (by linarith : E 0 < 2 * E 0)))
      let c := Real.sqrt (E 0); have hc_pos : 0 < c := Real.sqrt_pos.mpr hpos
      have habs : ∀ t ≥ T₀, c ≤ |deriv ψ t| := fun t ht ↦ by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hT₀ t ht)
      have hsign : (∀ t ≥ T₀, c ≤ deriv ψ t) ∨ (∀ t ≥ T₀, deriv ψ t ≤ -c) := by
        rcases le_or_gt 0 (deriv ψ T₀) with hT0 | hT0
        · refine Or.inl fun t ht ↦ ?_
          rcases le_or_gt 0 (deriv ψ t) with ht' | ht'
          · simpa [abs_of_nonneg ht'] using habs t ht
          · obtain ⟨s, hs, hs0⟩ := exists_uIcc_eq hψ'1.continuous t T₀ ht'.le hT0
            have := habs s (by rw [uIcc_of_ge ht] at hs; exact hs.1)
            rw [hs0, abs_zero] at this; linarith
        · refine Or.inr fun t ht ↦ ?_
          rcases le_or_gt (deriv ψ t) 0 with ht' | ht'
          · have := habs t ht; rw [abs_of_nonpos ht'] at this; linarith
          · obtain ⟨s, hs, hs0⟩ := exists_uIcc_eq hψ'1.continuous T₀ t hT0.le ht'.le
            have := habs s (by rw [uIcc_of_le ht] at hs; exact hs.1)
            rw [hs0, abs_zero] at this; linarith
      have hgrow : Tendsto (fun t ↦ |ψ t - ψ T₀|) atTop atTop := by
        refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨T₀, fun t ht ↦ ?_⟩)
          (tendsto_const_nhds.pos_mul_atTop hc_pos
            (tendsto_atTop_add_const_right atTop (-T₀) tendsto_id))
        rcases eq_or_lt_of_le ht with rfl | hlt
        · simp
        · obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope ψ (deriv ψ) hlt
            hψ2.continuous.continuousOn (fun w _ ↦ (hψ_diff w).hasDerivAt)
          rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
          rcases hsign with hpos' | hneg'
          · exact (by nlinarith [hpos' s hs.1.le, sub_pos.mpr hlt] :
              c * (t - T₀) ≤ ψ t - ψ T₀).trans (le_abs_self _)
          · exact (by nlinarith [hneg' s hs.1.le, sub_pos.mpr hlt] :
              c * (t - T₀) ≤ -(ψ t - ψ T₀)).trans (neg_le_abs _)
      exact not_tendsto_atTop_of_tendsto_nhds ((htTop.sub_const (ψ T₀)).abs) hgrow
  intro t; have hEt := hE_const t; dsimp [E] at hEt hE0 ⊢; linarith

private lemma kink_ne_pm_one {U ψ : ℝ → ℝ} (hU2 : ContDiff ℝ 2 U) (hψ2 : ContDiff ℝ 2 ψ)
    (hode : ∀ t, deriv (deriv ψ) t = deriv U (ψ t))
    (henergy : ∀ t, (deriv ψ t) ^ 2 = 2 * U (ψ t))
    {c t₁ : ℝ} (hcU : U c = 0) (hcU' : deriv U c = 0) (ht₁ : ψ t₁ = c) :
    ∀ t, ψ t = c := by
  have hU'1 : ContDiff ℝ 1 (deriv U) := (show ContDiff ℝ ((1 : ℕ∞) + 1) U from hU2).deriv'
  have hψ_diff := hψ2.differentiable (by decide)
  have hψ'_diff := (show ContDiff ℝ ((1 : ℕ∞) + 1) ψ from hψ2).deriv'.differentiable (by decide)
  have hU'_diff := hU'1.differentiable (by decide)
  have hψ'_t₁ : deriv ψ t₁ = 0 := sq_eq_zero_iff.mp (by rw [henergy t₁, ht₁, hcU, mul_zero])
  have hray : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) → ∀ T ≥ 0, ψ (t₁ + σ * T) = c := by
    intro σ hσ T hT; have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    let Z : ℝ → ℝ × ℝ := fun τ ↦ (ψ (t₁ + σ * τ) - c, σ * deriv ψ (t₁ + σ * τ))
    let Z' : ℝ → ℝ × ℝ := fun τ ↦ (σ * deriv ψ (t₁ + σ * τ), deriv U (ψ (t₁ + σ * τ)))
    have hZ_deriv : ∀ τ, HasDerivAt Z (Z' τ) τ := fun τ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ t₁ + σ * s) σ τ :=
        ((hasDerivAt_id τ).const_mul σ).const_add t₁ |>.congr_deriv (by ring)
      have hz1 : HasDerivAt (fun s ↦ ψ (t₁ + σ * s) - c) (σ * deriv ψ (t₁ + σ * τ)) τ :=
        (((hψ_diff (t₁ + σ * τ)).hasDerivAt.comp τ hlin).sub_const c).congr_deriv (by ring)
      have hz2 : HasDerivAt (fun s ↦ σ * deriv ψ (t₁ + σ * s)) (deriv U (ψ (t₁ + σ * τ))) τ := by
        have hcomp := ((hψ'_diff (t₁ + σ * τ)).hasDerivAt.comp τ hlin).const_mul σ
        change HasDerivAt (fun s ↦ σ * deriv ψ (t₁ + σ * s)) _ τ at hcomp
        refine hcomp.congr_deriv ?_; rw [hode (t₁ + σ * τ)]
        calc σ * (deriv U (ψ (t₁ + σ * τ)) * σ) = (σ * σ) * deriv U (ψ (t₁ + σ * τ)) := by ring
          _ = deriv U (ψ (t₁ + σ * τ)) := by rw [hσ2, one_mul]
      exact hz1.prodMk hz2
    have hZ0 : Z 0 = 0 := by simp [Z, ht₁, hψ'_t₁]
    have hcont_ray : Continuous (fun τ : ℝ ↦ ψ (t₁ + σ * τ)) :=
      hψ2.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))
    obtain ⟨R₀, hR₀⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := T)).bddAbove_image hcont_ray.norm.continuousOn
    let R : ℝ := max R₀ |c|
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := -R) (b := R)).bddAbove_image
      hU'1.continuous_deriv_one.norm.continuousOn
    let K : ℝ := max 1 (max M₀ 0)
    have hbound : ∀ τ ∈ Ico 0 T, ‖Z' τ‖ ≤ K * ‖Z τ‖ := fun τ hτ ↦ by
      have hmem1 : ψ (t₁ + σ * τ) ∈ Icc (-R) R :=
        abs_le.mp ((hR₀ ⟨τ, Ico_subset_Icc_self hτ, rfl⟩).trans (le_max_left R₀ |c|))
      have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (C := max M₀ 0)
        (fun y _ ↦ hU'_diff y) (fun y hy ↦ (hM₀ ⟨y, hy, rfl⟩).trans (le_max_left M₀ 0))
        (convex_Icc (-R) R) (abs_le.mp (le_max_right R₀ |c|)) hmem1
      rw [hcU', sub_zero] at hlip
      have hnorm1 : ‖Z' τ‖ = max ‖(Z' τ).1‖ ‖(Z' τ).2‖ := Prod.norm_def _
      have hnormZ : ‖Z τ‖ = max ‖(Z τ).1‖ ‖(Z τ).2‖ := Prod.norm_def _
      rw [hnorm1, max_le_iff]; refine ⟨?_, ?_⟩
      · have hleZ : ‖(Z τ).2‖ ≤ ‖Z τ‖ := by rw [hnormZ]; exact le_max_right _ _
        calc ‖(Z' τ).1‖ = 1 * ‖(Z τ).2‖ := (one_mul _).symm
          _ ≤ K * ‖Z τ‖ :=
              mul_le_mul (le_max_left 1 (max M₀ 0)) hleZ (norm_nonneg _) (by positivity)
      · have hleZ : ‖(Z τ).1‖ ≤ ‖Z τ‖ := by rw [hnormZ]; exact le_max_left _ _
        calc ‖(Z' τ).2‖ ≤ max M₀ 0 * ‖(Z τ).1‖ := hlip
          _ ≤ K * ‖Z τ‖ :=
              mul_le_mul (le_max_right 1 (max M₀ 0)) hleZ (norm_nonneg _) (by positivity)
    have hZ_eq := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (fun τ _ ↦ (hZ_deriv τ).continuousAt.continuousWithinAt)
      (fun τ _ ↦ (hZ_deriv τ).hasDerivWithinAt) hZ0 hbound T (right_mem_Icc.mpr hT)
    exact sub_eq_zero.mp (congrArg Prod.fst hZ_eq)
  intro t; rcases le_or_gt t₁ t with ht | ht
  · simpa [add_sub_cancel] using hray 1 (Or.inl rfl) (t - t₁) (sub_nonneg.mpr ht)
  · have h := hray (-1) (Or.inr rfl) (t₁ - t) (sub_nonneg.mpr ht.le)
    have heq : t₁ + -1 * (t₁ - t) = t := by ring
    rwa [heq] at h

/-- Every domain wall kink `ψ` for a double-well potential `U` takes values strictly inside
`(-1, 1)`. -/
theorem domainWallKink_mem_Ioo {U ψ : ℝ → ℝ} (hU : IsDoubleWellPotential U)
    (hψ : IsDomainWallKink U ψ) : ∀ t, ψ t ∈ Ioo (-1) 1 := by
  have henergy := kink_energy_zero hU hψ; obtain ⟨hd1, hdm1⟩ := doubleWell_deriv_one hU
  rcases hU with ⟨_, hU2, ⟨_, h1, hm1⟩, _, _⟩; rcases hψ with ⟨hψ2, hode, h0, _, _⟩
  intro t; by_contra hmem; rw [mem_Ioo, not_and_or, not_lt, not_lt] at hmem
  rcases hmem with hle | hge
  · obtain ⟨t₁, _, ht₁⟩ := exists_uIcc_eq hψ2.continuous t 0 hle (by linarith)
    linarith [kink_ne_pm_one hU2 hψ2 hode henergy hm1 hdm1 ht₁ 0]
  · obtain ⟨t₁, _, ht₁⟩ := exists_uIcc_eq hψ2.continuous 0 t (by linarith) hge
    linarith [kink_ne_pm_one hU2 hψ2 hode henergy h1 hd1 ht₁ 0]

/-- Every domain wall kink `ψ` satisfies the first-order equation
`deriv ψ t = Real.sqrt (2 * U (ψ t))` for all `t : ℝ`. -/
theorem domainWallKink_deriv_eq_sqrt {U ψ : ℝ → ℝ} (hU : IsDoubleWellPotential U)
    (hψ : IsDomainWallKink U ψ) : ∀ t, deriv ψ t = Real.sqrt (2 * U (ψ t)) := by
  have henergy := kink_energy_zero hU hψ
  have hmem := domainWallKink_mem_Ioo hU hψ
  have hψ'1 : ContDiff ℝ 1 (deriv ψ) := (show ContDiff ℝ ((1 : ℕ∞) + 1) ψ from hψ.1).deriv'
  have hψ_diff := hψ.1.differentiable (by decide)
  have hpos_deriv : ∀ t, deriv ψ t ≠ 0 := fun t ht0 ↦ by
    have hsq := henergy t; rw [ht0, sq, mul_zero, eq_comm, mul_eq_zero] at hsq
    rcases hsq with h2 | hU0
    · norm_num at h2
    · exact (hU.2.2.2.1 (ψ t) (hmem t).1 (hmem t).2).ne' hU0
  have hderiv_pos : ∀ t, 0 < deriv ψ t := by
    have h0_pos : 0 < deriv ψ 0 := by
      by_contra hle
      have hlt0 : deriv ψ 0 < 0 := lt_of_le_of_ne (not_lt.mp hle) (hpos_deriv 0)
      have hall_neg : ∀ t ≥ 0, deriv ψ t < 0 := fun t ht ↦ by
        by_contra hge
        obtain ⟨s, _, hs⟩ := exists_uIcc_eq hψ'1.continuous 0 t hlt0.le (not_lt.mp hge)
        exact hpos_deriv s hs
      have hanti : ∀ t ≥ 0, ψ t ≤ ψ 0 := fun t ht ↦ by
        rcases eq_or_lt_of_le ht with rfl | hpos
        · exact le_rfl
        · obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope ψ (deriv ψ) hpos
            hψ.1.continuous.continuousOn (fun w _ ↦ (hψ_diff w).hasDerivAt)
          rw [eq_div_iff (sub_ne_zero.mpr hpos.ne')] at hslope
          nlinarith [hall_neg s hs.1.le, sub_pos.mpr hpos]
      have hconst0 : Tendsto (fun _ : ℝ ↦ ψ 0) atTop (nhds (ψ 0)) := tendsto_const_nhds
      have hlim : (1 : ℝ) ≤ ψ 0 :=
        le_of_tendsto_of_tendsto hψ.2.2.2.1 hconst0 (eventually_atTop.mpr ⟨0, hanti⟩)
      linarith [hψ.2.2.1]
    intro t; by_contra hle
    obtain ⟨s, _, hs⟩ := exists_uIcc_eq hψ'1.continuous t 0 (not_lt.mp hle) h0_pos.le
    exact hpos_deriv s hs
  intro t; rw [← Real.sqrt_sq (hderiv_pos t).le, henergy t]

private lemma kinkQuadrature_comp_kink {U ψ : ℝ → ℝ} (hU : IsDoubleWellPotential U)
    (hψ : IsDomainWallKink U ψ) : ∀ t, kinkQuadrature U (ψ t) = t := by
  have hmem := domainWallKink_mem_Ioo hU hψ; have hderiv := domainWallKink_deriv_eq_sqrt hU hψ
  have hψ_diff := hψ.1.differentiable (by decide)
  let F : ℝ → ℝ := fun t ↦ kinkQuadrature U (ψ t) - t
  have hF_deriv : ∀ t, HasDerivAt F 0 t := fun t ↦ by
    have h2 : HasDerivAt ψ (Real.sqrt (2 * U (ψ t))) t := by
      rw [← hderiv t]; exact (hψ_diff t).hasDerivAt
    have hne : Real.sqrt (2 * U (ψ t)) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (mul_pos two_pos (hU.2.2.2.1 (ψ t) (hmem t).1 (hmem t).2))
    exact (((hasDerivAt_kinkQuadrature hU (hmem t)).comp t h2).sub (hasDerivAt_id t)).congr_deriv
      (by rw [inv_mul_cancel₀ hne, sub_self])
  have hF_const : ∀ t, F t = F 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hF_deriv s).differentiableAt)
      (fun s ↦ (hF_deriv s).deriv) t 0
  have hF0 : F 0 = 0 := by simp [F, hψ.2.2.1, kinkQuadrature]
  intro t; have hFt := hF_const t; dsimp [F] at hFt; linarith

private lemma domainWallKink_unique {U ψ₁ ψ₂ : ℝ → ℝ} (hU : IsDoubleWellPotential U)
    (hψ₁ : IsDomainWallKink U ψ₁) (hψ₂ : IsDomainWallKink U ψ₂) : ψ₁ = ψ₂ := by
  ext t
  exact (strictMonoOn_kinkQuadrature hU).injOn (domainWallKink_mem_Ioo hU hψ₁ t)
    (domainWallKink_mem_Ioo hU hψ₂ t)
    (by rw [kinkQuadrature_comp_kink hU hψ₁ t, kinkQuadrature_comp_kink hU hψ₂ t])

/-! ### Existence of the domain wall kink -/

private lemma exists_domainWallKink {U : ℝ → ℝ} (hU : IsDoubleWellPotential U) :
    ∃ ψ, IsDomainWallKink U ψ := by
  have hmono := strictMonoOn_kinkQuadrature hU
  have hcont_T : ContinuousOn (kinkQuadrature U) (Ioo (-1) 1) := fun y hy ↦
    (hasDerivAt_kinkQuadrature hU hy).continuousAt.continuousWithinAt
  have hsurj : ∀ t : ℝ, ∃ y ∈ Ioo (-1) 1, kinkQuadrature U y = t := fun t ↦ by
    obtain ⟨a₀, ha₀, ha_lt⟩ := (nhdsGT_basis (-1)).tendsto_left_iff.mp
      (tendsto_kinkQuadrature_neg_one hU) (Iio t) (Iio_mem_atBot t)
    obtain ⟨b₀, hb₀, hb_gt⟩ := (nhdsLT_basis 1).tendsto_left_iff.mp
      (tendsto_kinkQuadrature_one hU) (Ioi t) (Ioi_mem_atTop t)
    let a : ℝ := (-1 + min a₀ 0) / 2; let b : ℝ := (max b₀ 0 + 1) / 2
    have hmin_gt : (-1 : ℝ) < min a₀ 0 := lt_min ha₀ (by norm_num)
    have hmax_lt : max b₀ 0 < (1 : ℝ) := max_lt hb₀ (by norm_num)
    have ha_Ioo : a ∈ Ioo (-1) 1 :=
      ⟨by dsimp [a]; linarith, by dsimp [a]; linarith [min_le_right a₀ 0]⟩
    have hb_Ioo : b ∈ Ioo (-1) 1 :=
      ⟨by dsimp [b]; linarith [le_max_right b₀ 0], by dsimp [b]; linarith⟩
    have ha_val : kinkQuadrature U a < t :=
      ha_lt ⟨by dsimp [a]; linarith, by dsimp [a]; linarith [min_le_left a₀ 0]⟩
    have hb_val : t < kinkQuadrature U b :=
      hb_gt ⟨by dsimp [b]; linarith [le_max_left b₀ 0], by dsimp [b]; linarith⟩
    have hab : a ≤ b := by by_contra hba; linarith [hmono hb_Ioo ha_Ioo (not_le.mp hba)]
    have hab_sub : Icc a b ⊆ Ioo (-1) 1 :=
      fun y hy ↦ ⟨ha_Ioo.1.trans_le hy.1, hy.2.trans_lt hb_Ioo.2⟩
    obtain ⟨y, hy_Icc, hy_eq⟩ :=
      intermediate_value_Icc hab (hcont_T.mono hab_sub) ⟨ha_val.le, hb_val.le⟩
    exact ⟨y, hab_sub hy_Icc, hy_eq⟩
  let ψ : ℝ → ℝ := fun t ↦ Classical.choose (hsurj t)
  have hψ_mem : ∀ t, ψ t ∈ Ioo (-1) 1 := fun t ↦ (Classical.choose_spec (hsurj t)).1
  have hTψ : ∀ t, kinkQuadrature U (ψ t) = t := fun t ↦ (Classical.choose_spec (hsurj t)).2
  have hψ_cont : Continuous ψ := by
    rw [continuous_iff_continuousAt]; intro t₀; rw [Metric.continuousAt_iff]; intro ε hε
    let y₀ := ψ t₀; have hy₀ := hψ_mem t₀
    let y₁ := max ((-1 + y₀) / 2) (y₀ - ε / 2); let y₂ := min ((y₀ + 1) / 2) (y₀ + ε / 2)
    have hy₁₀ : y₁ < y₀ := max_lt (by linarith [hy₀.1]) (by linarith)
    have hy₀₂ : y₀ < y₂ := lt_min (by linarith [hy₀.2]) (by linarith)
    have hy₁_mem : y₁ ∈ Ioo (-1) 1 :=
      ⟨lt_of_lt_of_le (by linarith [hy₀.1]) (le_max_left _ _), hy₁₀.trans hy₀.2⟩
    have hy₂_mem : y₂ ∈ Ioo (-1) 1 :=
      ⟨hy₀.1.trans hy₀₂, lt_of_le_of_lt (min_le_left _ _) (by linarith [hy₀.2])⟩
    have hT₁ : kinkQuadrature U y₁ < t₀ := hTψ t₀ ▸ hmono hy₁_mem hy₀ hy₁₀
    have hT₂ : t₀ < kinkQuadrature U y₂ := hTψ t₀ ▸ hmono hy₀ hy₂_mem hy₀₂
    refine ⟨min (t₀ - kinkQuadrature U y₁) (kinkQuadrature U y₂ - t₀),
      lt_min (sub_pos.mpr hT₁) (sub_pos.mpr hT₂), fun {t} ht ↦ ?_⟩
    rw [Real.dist_eq] at ht ⊢
    have ht1 : kinkQuadrature U y₁ < t := by
      linarith [(abs_lt.mp ht).1, min_le_left (t₀ - kinkQuadrature U y₁)
        (kinkQuadrature U y₂ - t₀)]
    have ht2 : t < kinkQuadrature U y₂ := by
      linarith [(abs_lt.mp ht).2, min_le_right (t₀ - kinkQuadrature U y₁)
        (kinkQuadrature U y₂ - t₀)]
    have hψ1 : y₁ < ψ t := by
      by_contra hle; linarith [hmono.monotoneOn (hψ_mem t) hy₁_mem (not_lt.mp hle), hTψ t]
    have hψ2 : ψ t < y₂ := by
      by_contra hle; linarith [hmono.monotoneOn hy₂_mem (hψ_mem t) (not_lt.mp hle), hTψ t]
    rw [abs_lt]
    exact ⟨by linarith [le_max_right ((-1 + y₀) / 2) (y₀ - ε / 2)],
      by linarith [min_le_right ((y₀ + 1) / 2) (y₀ + ε / 2)]⟩
  have hψ_deriv : ∀ t, HasDerivAt ψ (Real.sqrt (2 * U (ψ t))) t := fun t ↦ by
    have hne : (Real.sqrt (2 * U (ψ t)))⁻¹ ≠ 0 := inv_ne_zero
      (Real.sqrt_ne_zero'.mpr (mul_pos two_pos (hU.2.2.2.1 (ψ t) (hψ_mem t).1 (hψ_mem t).2)))
    have hinv := (hasDerivAt_kinkQuadrature hU (hψ_mem t)).of_local_left_inverse
      hψ_cont.continuousAt hne (Eventually.of_forall hTψ)
    rwa [inv_inv] at hinv
  have hψ_diff : Differentiable ℝ ψ := fun t ↦ (hψ_deriv t).differentiableAt
  have hψ'_eq : deriv ψ = fun t ↦ Real.sqrt (2 * U (ψ t)) := funext fun t ↦ (hψ_deriv t).deriv
  have hψ1 : ContDiff ℝ 1 ψ := by
    rw [contDiff_one_iff_deriv, hψ'_eq]
    exact ⟨hψ_diff, (continuous_const.mul (hU.2.1.continuous.comp hψ_cont)).sqrt⟩
  have hψ2 : ContDiff ℝ 2 ψ := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨hψ_diff, ⟨fun h ↦ by simp at h, ?_⟩⟩
    rw [hψ'_eq, contDiff_iff_contDiffAt]; intro t
    have h2U_pos : 2 * U (ψ t) ≠ 0 :=
      (mul_pos two_pos (hU.2.2.2.1 (ψ t) (hψ_mem t).1 (hψ_mem t).2)).ne'
    have hU1 : ContDiff ℝ 1 U := hU.2.1.of_le (by decide)
    exact (contDiffAt_const.mul (hU1.contDiffAt.comp t hψ1.contDiffAt)).sqrt h2U_pos
  have hode : ∀ t, deriv (deriv ψ) t = deriv U (ψ t) := fun t ↦ by
    rw [hψ'_eq]
    have h2U_pos : 0 < 2 * U (ψ t) :=
      mul_pos two_pos (hU.2.2.2.1 (ψ t) (hψ_mem t).1 (hψ_mem t).2)
    have hinner_d : HasDerivAt (fun s ↦ 2 * U (ψ s))
        (2 * (deriv U (ψ t) * Real.sqrt (2 * U (ψ t)))) t :=
      ((hU.2.1.differentiable (by decide) (ψ t)).hasDerivAt.comp t (hψ_deriv t)).const_mul 2
    have hcomp : HasDerivAt (fun s ↦ Real.sqrt (2 * U (ψ s)))
        (1 / (2 * Real.sqrt (2 * U (ψ t))) * (2 * (deriv U (ψ t) * Real.sqrt (2 * U (ψ t))))) t :=
      (Real.hasDerivAt_sqrt h2U_pos.ne').comp t hinner_d
    rw [hcomp.deriv]; have hne : Real.sqrt (2 * U (ψ t)) ≠ 0 := Real.sqrt_ne_zero'.mpr h2U_pos
    field_simp
  have h0 : ψ 0 = 0 := by
    have hT0 : kinkQuadrature U 0 = 0 := by simp [kinkQuadrature]
    exact hmono.injOn (hψ_mem 0) ⟨by norm_num, by norm_num⟩ (by rw [hTψ 0, hT0])
  have htTop_ψ : Tendsto ψ atTop (nhds 1) := by
    rw [Metric.tendsto_nhds]; intro ε hε; rw [eventually_atTop]
    let y := 1 - min (1 / 2) (ε / 2)
    have hy_mem : y ∈ Ioo (-1) 1 := ⟨by dsimp [y]; linarith [min_le_left (1 / 2) (ε / 2)],
      by dsimp [y]; linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hε)]⟩
    refine ⟨kinkQuadrature U y, fun t ht ↦ ?_⟩
    have hy_le : y ≤ ψ t := by
      by_contra hlt; linarith [hmono (hψ_mem t) hy_mem (not_le.mp hlt), hTψ t]
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [min_le_right (1 / 2) (ε / 2), show y = 1 - min (1 / 2) (ε / 2) from rfl],
      by linarith [(hψ_mem t).2]⟩
  have htBot_ψ : Tendsto ψ atBot (nhds (-1)) := by
    rw [Metric.tendsto_nhds]; intro ε hε; rw [eventually_atBot]
    let y := -1 + min (1 / 2) (ε / 2)
    have hy_mem : y ∈ Ioo (-1) 1 :=
      ⟨by dsimp [y]; linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hε)],
        by dsimp [y]; linarith [min_le_left (1 / 2) (ε / 2)]⟩
    refine ⟨kinkQuadrature U y, fun t ht ↦ ?_⟩
    have hψ_le : ψ t ≤ y := by
      by_contra hgt; linarith [hmono hy_mem (hψ_mem t) (not_le.mp hgt), hTψ t]
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [(hψ_mem t).1],
      by linarith [min_le_right (1 / 2) (ε / 2), show y = -1 + min (1 / 2) (ε / 2) from rfl]⟩
  exact ⟨ψ, ⟨hψ2, hode, h0, htTop_ψ, htBot_ψ⟩⟩

/-- Existence and uniqueness of the centered domain wall kink profile solving `ψ'' = U'(ψ)`
with `ψ 0 = 0` and `ψ(t) → ±1` as `t → ±∞` for any `C^2` double-well potential `U`. -/
theorem existsUnique_domainWallKink {U : ℝ → ℝ} (hU : IsDoubleWellPotential U) :
    ∃! ψ, IsDomainWallKink U ψ := by
  obtain ⟨ψ, hψ⟩ := exists_domainWallKink hU
  exact ⟨ψ, hψ, fun φ hφ ↦ domainWallKink_unique hU hφ hψ⟩

/-- Every domain wall kink `ψ` for a symmetric double-well potential `U` is odd:
`ψ (-t) = -ψ t` for all `t : ℝ`. -/
theorem domainWallKink_odd {U ψ : ℝ → ℝ} (hU : IsDoubleWellPotential U)
    (hψ : IsDomainWallKink U ψ) : ∀ t, ψ (-t) = -ψ t := by
  let φ : ℝ → ℝ := fun t ↦ -ψ (-t)
  have hψ_diff := hψ.1.differentiable (by decide)
  have hψ'_diff :=
    (show ContDiff ℝ ((1 : ℕ∞) + 1) ψ from hψ.1).deriv'.differentiable (by decide)
  have hφ : IsDomainWallKink U φ := by
    refine ⟨(hψ.1.comp contDiff_neg).neg, fun t ↦ ?_, by simp [φ, hψ.2.2.1],
      by simpa [φ] using (hψ.2.2.2.2.comp tendsto_neg_atTop_atBot).neg,
      by simpa [φ] using (hψ.2.2.2.1.comp tendsto_neg_atBot_atTop).neg⟩
    have hd1 : ∀ s, HasDerivAt φ (deriv ψ (-s)) s := fun s ↦
      (((hψ_diff (-s)).hasDerivAt.comp s (hasDerivAt_neg s)).neg).congr_deriv (by ring)
    rw [show deriv φ = fun s ↦ deriv ψ (-s) from funext fun s ↦ (hd1 s).deriv]
    have hd2 : HasDerivAt (fun s ↦ deriv ψ (-s)) (-deriv (deriv ψ) (-t)) t :=
      ((hψ'_diff (-t)).hasDerivAt.comp t (hasDerivAt_neg t)).congr_deriv (by ring)
    rw [hd2.deriv, hψ.2.1 (-t), ← deriv_even_neg (hU.2.1.differentiable (by decide)) hU.1]
  have heq := domainWallKink_unique hU hφ hψ
  intro t; have h := congrArg (fun f : ℝ → ℝ ↦ f (-t)) heq; dsimp [φ] at h; rw [neg_neg] at h
  linarith

/-! ### Exponential asymptotics under C^3 regularity -/

private lemma abs_exp_sub_one_le_exp_abs (z : ℝ) :
    |Real.exp z - 1| ≤ Real.exp |z| * |z| := by
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (fun _ _ ↦ Real.differentiableAt_exp)
    (fun u (hu : u ∈ Icc (-|z|) |z|) ↦ by
      rw [Real.norm_eq_abs, Real.deriv_exp, abs_of_pos (Real.exp_pos u)]
      exact Real.exp_le_exp.mpr hu.2)
    (convex_Icc (-|z|) |z|) ⟨neg_nonpos.mpr (abs_nonneg z), abs_nonneg z⟩
    ⟨neg_abs_le z, le_abs_self z⟩
  simpa using hlip

private lemma kink_asymptotic_remainder_props {U : ℝ → ℝ} (hU : IsDoubleWellPotential U)
    (hU3 : ContDiff ℝ 3 U) :
    let h : ℝ → ℝ := fun x ↦ (Real.sqrt (2 * U x))⁻¹ - (1 - x)⁻¹
    Measurable h ∧ ∃ B ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ B := by
  intro h
  refine ⟨(measurable_inv.comp (Real.continuous_sqrt.measurable.comp
      (hU.2.1.continuous.measurable.const_mul 2))).sub
      (measurable_inv.comp (continuous_const.sub continuous_id).measurable), ?_⟩
  obtain ⟨M, hM0, hM⟩ := doubleWell_taylor_three hU hU3
  set M₁ : ℝ := max 1 (2 * M)
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set δ : ℝ := (2 * M₁)⁻¹; have hδ_pos : 0 < δ := inv_pos.mpr (mul_pos two_pos hM₁_pos)
  have hIcc_sub : Icc (0 : ℝ) (1 - δ) ⊆ Ioo (-1) 1 :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2, hδ_pos]⟩
  have hcont_h : ContinuousOn h (Icc (0 : ℝ) (1 - δ)) :=
    ((continuousOn_inv_sqrt_two_mul hU).mono hIcc_sub).sub
      ((continuous_const.sub continuous_id).continuousOn.inv₀
        fun x hx ↦ sub_ne_zero.mpr (by dsimp; linarith [hx.2, hδ_pos]))
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1 - δ)).bddAbove_image hcont_h.norm
  set B : ℝ := max (max B₀ 0) (2 * Real.sqrt 2 * M)
  have hB0 : 0 ≤ B := le_trans (le_max_right B₀ 0) (le_max_left _ _)
  refine ⟨B, hB0, fun x hx ↦ ?_⟩
  rcases le_or_gt x (1 - δ) with hx_le | hx_gt
  · exact (hB₀ ⟨x, ⟨hx.1, hx_le⟩, rfl⟩).trans ((le_max_left B₀ 0).trans (le_max_left _ _))
  · rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
    · simp [h, hU.2.2.1.2.1, hB0]
    · set a : ℝ := 1 - x; have ha_pos : 0 < a := sub_pos.mpr hx_lt
      have h2Ma : 2 * M * a ≤ 1 / 2 := by
        calc 2 * M * a ≤ M₁ * a := mul_le_mul_of_nonneg_right (le_max_right _ _) ha_pos.le
          _ ≤ M₁ * (2 * M₁)⁻¹ := mul_le_mul_of_nonneg_left (by linarith) hM₁_pos.le
          _ = 1 / 2 := by field_simp
      have h2U_low : a ^ 2 / 2 ≤ 2 * U x := by
        have ht := (abs_sub_le_iff.mp (hM x hx)).2
        have : a ^ 2 / 2 - M * a ^ 3 ≤ U x := by linarith
        have : a ^ 2 / 2 ≤ a ^ 2 * (1 - 2 * M * a) := by nlinarith
        linarith
      set b : ℝ := Real.sqrt (2 * U x)
      have hb_pos : 0 < b :=
        Real.sqrt_pos.mpr (mul_pos two_pos (hU.2.2.2.1 x (by linarith [hx.1]) hx_lt))
      have hb_sq : b ^ 2 = 2 * U x := Real.sq_sqrt (mul_nonneg two_pos.le (hU.2.2.1.1 x))
      have hb_low : a / Real.sqrt 2 ≤ b := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ a / Real.sqrt 2)]
        exact Real.sqrt_le_sqrt (by rw [div_pow, Real.sq_sqrt two_pos.le]; exact h2U_low)
      have hab_pos : 0 < b * a * (a + b) := by positivity
      have hid : h x = (a ^ 2 - b ^ 2) / (b * a * (a + b)) := by
        change b⁻¹ - a⁻¹ = _; have hab_ne : a + b ≠ 0 := by positivity
        field_simp; ring
      have hnum : |a ^ 2 - b ^ 2| ≤ 2 * M * a ^ 3 := by
        rw [hb_sq, show a ^ 2 - 2 * U x = -2 * (U x - (1 - x) ^ 2 / 2) by dsimp [a]; ring,
          abs_mul, abs_neg, abs_of_pos two_pos]
        linarith [hM x hx]
      have hden : a ^ 3 / Real.sqrt 2 ≤ b * a * (a + b) := by
        have h1 : (a / Real.sqrt 2) * a * a ≤ b * a * (a + b) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hb_low ha_pos.le)
            (le_add_of_nonneg_right hb_pos.le) ha_pos.le (by positivity)
        linarith [show (a / Real.sqrt 2) * a * a = a ^ 3 / Real.sqrt 2 by ring]
      have hdiv : |h x| ≤ (2 * M * a ^ 3) / (a ^ 3 / Real.sqrt 2) := by
        rw [hid, abs_div, abs_of_pos hab_pos]
        exact div_le_div₀ (by positivity) hnum (by positivity) hden
      have hsimp : (2 * M * a ^ 3) / (a ^ 3 / Real.sqrt 2) = 2 * Real.sqrt 2 * M := by
        have ha3 : a ^ 3 ≠ 0 := pow_ne_zero 3 ha_pos.ne'
        have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos; field_simp
      exact hdiv.trans (hsimp.le.trans (le_max_right _ _))

private lemma kinkQuadrature_eq_integral_sub_log {U : ℝ → ℝ} (hU : IsDoubleWellPotential U)
    {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    kinkQuadrature U y =
      (∫ x in (0 : ℝ)..y, ((Real.sqrt (2 * U x))⁻¹ - (1 - x)⁻¹)) - Real.log (1 - y) := by
  have h0y_sub : uIcc 0 y ⊆ Ioo (-1) 1 := by
    rw [uIcc_of_le hy.1]; exact fun x hx ↦ ⟨by linarith [hx.1], hx.2.trans_lt hy.2⟩
  have hint1 : IntervalIntegrable (fun x ↦ (Real.sqrt (2 * U x))⁻¹) volume 0 y :=
    ((continuousOn_inv_sqrt_two_mul hU).mono h0y_sub).intervalIntegrable
  have hsub := intervalIntegral.integral_sub hint1 (intervalIntegrable_one_sub_inv hy.1 hy.2)
  have hftc := integral_one_sub_inv hy.1 hy.2
  rw [sub_zero, Real.log_one, zero_sub] at hftc
  change (∫ x in (0 : ℝ)..y, ((Real.sqrt (2 * U x))⁻¹ - (1 - x)⁻¹)) =
    kinkQuadrature U y - ∫ x in (0 : ℝ)..y, (1 - x)⁻¹ at hsub
  rw [hftc] at hsub; linarith

/-- Sharp exponential asymptotic bounds for the domain wall kink profile `ψ` of a `C^3`
double-well potential `U`: there exist constants `κ > 0` and `C > 0` such that
`|ψ t + 1 - κ * Real.exp t| ≤ C * Real.exp (2 * t)` and
`|ψ t - 1 + κ * Real.exp (-t)| ≤ C * Real.exp (-2 * t)` for all `t : ℝ`. -/
theorem domainWallKink_asymptotics {U ψ : ℝ → ℝ} (hU : IsDoubleWellPotential U)
    (hU3 : ContDiff ℝ 3 U) (hψ : IsDomainWallKink U ψ) :
    ∃ κ > 0, ∃ C > 0, ∀ t : ℝ,
      |ψ t + 1 - κ * Real.exp t| ≤ C * Real.exp (2 * t) ∧
        |ψ t - 1 + κ * Real.exp (-t)| ≤ C * Real.exp (-2 * t) := by
  let h : ℝ → ℝ := fun x ↦ (Real.sqrt (2 * U x))⁻¹ - (1 - x)⁻¹
  obtain ⟨hmeas, B, hB0, hB⟩ := kink_asymptotic_remainder_props hU hU3
  have hint_sub : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable h volume a b := by
    intro a b ha hab hb
    refine (intervalIntegrable_const (c := B)).mono_fun' hmeas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx ↦ ?_)
    rw [uIoc_of_le hab] at hx; exact hB x ⟨ha.trans hx.1.le, hx.2.trans hb⟩
  set κ : ℝ := Real.exp (∫ x in (0 : ℝ)..1, h x); have hκ_pos : 0 < κ := Real.exp_pos _
  have hmem := domainWallKink_mem_Ioo hU hψ; have hderiv := domainWallKink_deriv_eq_sqrt hU hψ
  have hquad := kinkQuadrature_comp_kink hU hψ
  have hψ_mono : StrictMono ψ := strictMono_of_deriv_pos fun t ↦ by
    rw [hderiv t]
    exact Real.sqrt_pos.mpr (mul_pos two_pos (hU.2.2.2.1 (ψ t) (hmem t).1 (hmem t).2))
  set I : ℝ → ℝ := fun t ↦ ∫ x in (ψ t)..1, h x
  have hright_nonneg : ∀ t ≥ 0,
      |ψ t - 1 + κ * Real.exp (-t)| ≤ (κ ^ 2 * B * Real.exp (2 * B)) * Real.exp (-2 * t) := by
    intro t ht
    have hψ_nonneg : 0 ≤ ψ t := hψ.2.2.1 ▸ hψ_mono.monotone ht; have hψ_lt1 : ψ t < 1 := (hmem t).2
    have hquad_eq := kinkQuadrature_eq_integral_sub_log hU ⟨hψ_nonneg, hψ_lt1⟩
    rw [hquad t] at hquad_eq
    have hsplit : (∫ x in (0 : ℝ)..1, h x) = (∫ x in (0 : ℝ)..(ψ t), h x) + I t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint_sub 0 (ψ t) le_rfl hψ_nonneg hψ_lt1.le)
        (hint_sub (ψ t) 1 hψ_nonneg hψ_lt1.le le_rfl)).symm
    have hlog_eq : Real.log (1 - ψ t) = -t + (∫ x in (0 : ℝ)..1, h x) - I t := by linarith
    have hexp_eq : 1 - ψ t = κ * Real.exp (-t) * Real.exp (-I t) := by
      rw [← Real.exp_log (sub_pos.mpr hψ_lt1), hlog_eq,
        show -t + (∫ x in (0 : ℝ)..1, h x) - I t = (∫ x in (0 : ℝ)..1, h x) + -t + -I t by ring,
        Real.exp_add, Real.exp_add]
    have hI_abs : |I t| ≤ B * (1 - ψ t) := by
      have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := h) hψ_lt1.le
      have hmono := intervalIntegral.integral_mono_on hψ_lt1.le
        (hint_sub (ψ t) 1 hψ_nonneg hψ_lt1.le le_rfl).abs intervalIntegrable_const
        fun x hx ↦ hB x ⟨hψ_nonneg.trans hx.1, hx.2⟩
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hmono; exact habs.trans hmono
    have hI_le_B : |I t| ≤ B := hI_abs.trans (mul_le_of_le_one_right hB0 (by linarith))
    have hexp_I_le : Real.exp (-I t) ≤ Real.exp B :=
      Real.exp_le_exp.mpr ((neg_le_abs (I t)).trans hI_le_B)
    have h1ψ_le : 1 - ψ t ≤ (κ * Real.exp B) * Real.exp (-t) := by
      rw [hexp_eq]
      calc κ * Real.exp (-t) * Real.exp (-I t) ≤ κ * Real.exp (-t) * Real.exp B := by gcongr
        _ = (κ * Real.exp B) * Real.exp (-t) := by ring
    have hI_exp : |I t| ≤ (B * κ * Real.exp B) * Real.exp (-t) := by
      calc |I t| ≤ B * (1 - ψ t) := hI_abs
        _ ≤ B * ((κ * Real.exp B) * Real.exp (-t)) := mul_le_mul_of_nonneg_left h1ψ_le hB0
        _ = (B * κ * Real.exp B) * Real.exp (-t) := by ring
    have hdiff_eq : ψ t - 1 + κ * Real.exp (-t) = κ * Real.exp (-t) * (1 - Real.exp (-I t)) :=
      by linarith [hexp_eq]
    rw [hdiff_eq, abs_mul, abs_of_pos (mul_pos hκ_pos (Real.exp_pos (-t))), abs_sub_comm]
    have hexp_sub :
        |Real.exp (-I t) - 1| ≤ Real.exp B * ((B * κ * Real.exp B) * Real.exp (-t)) := by
      calc |Real.exp (-I t) - 1| ≤ Real.exp |-I t| * |-I t| := abs_exp_sub_one_le_exp_abs (-I t)
        _ = Real.exp |I t| * |I t| := by rw [abs_neg]
        _ ≤ Real.exp B * ((B * κ * Real.exp B) * Real.exp (-t)) :=
            mul_le_mul (Real.exp_le_exp.mpr hI_le_B) hI_exp (abs_nonneg _) (Real.exp_pos B).le
    calc κ * Real.exp (-t) * |Real.exp (-I t) - 1|
        ≤ κ * Real.exp (-t) * (Real.exp B * ((B * κ * Real.exp B) * Real.exp (-t))) :=
          mul_le_mul_of_nonneg_left hexp_sub (mul_pos hκ_pos (Real.exp_pos (-t))).le
      _ = (κ ^ 2 * B * (Real.exp B * Real.exp B)) * (Real.exp (-t) * Real.exp (-t)) := by ring
      _ = (κ ^ 2 * B * Real.exp (2 * B)) * Real.exp (-2 * t) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  set C : ℝ := max 1 (max (κ ^ 2 * B * Real.exp (2 * B)) (2 + κ))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbound_pos : ∀ t : ℝ, |ψ t - 1 + κ * Real.exp (-t)| ≤ C * Real.exp (-2 * t) := by
    intro t; rcases le_or_gt 0 t with ht | ht
    · exact (hright_nonneg t ht).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
          (Real.exp_pos _).le)
    · have h1_exp1 : 1 ≤ Real.exp (-t) := Real.one_le_exp (by linarith)
      have hexp12 : Real.exp (-t) ≤ Real.exp (-2 * t) := Real.exp_le_exp.mpr (by linarith)
      have hψ_abs : |ψ t - 1| ≤ 2 :=
        abs_le.mpr ⟨by linarith [(hmem t).1], by linarith [(hmem t).2]⟩
      have htri := abs_add_le (ψ t - 1) (κ * Real.exp (-t))
      rw [abs_of_pos (mul_pos hκ_pos (Real.exp_pos (-t)))] at htri
      have h2C : 2 + κ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
      calc |ψ t - 1 + κ * Real.exp (-t)| ≤ 2 + κ * Real.exp (-t) := by linarith
        _ ≤ 2 * Real.exp (-2 * t) + κ * Real.exp (-2 * t) := by nlinarith
        _ = (2 + κ) * Real.exp (-2 * t) := by ring
        _ ≤ C * Real.exp (-2 * t) := mul_le_mul_of_nonneg_right h2C (Real.exp_pos _).le
  refine ⟨κ, hκ_pos, C, hC_pos, fun t ↦ ⟨?_, hbound_pos t⟩⟩
  have heq : ψ t + 1 - κ * Real.exp t = -(ψ (-t) - 1 + κ * Real.exp (-(-t))) := by
    rw [domainWallKink_odd hU hψ t, neg_neg]; ring
  rw [heq, abs_neg]; simpa [show -2 * (-t) = 2 * t by ring] using hbound_pos (-t)

/-! ### Concrete Allen-Cahn and sine-Gordon domain wall witnesses -/

/-- Quartic Allen-Cahn double-well potential `U(x) = (x^2 - 1)^2 / 8`. -/
@[expose] def allenCahnPotential (x : ℝ) : ℝ := (x ^ 2 - 1) ^ 2 / 8

/-- Explicit Allen-Cahn domain wall kink profile `ψ(t) = tanh(t / 2)`. -/
@[expose] def allenCahnKink (t : ℝ) : ℝ := Real.tanh (t / 2)

private lemma hasDerivAt_allenCahnPotential (x : ℝ) :
    HasDerivAt allenCahnPotential ((x ^ 3 - x) / 2) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 - 1) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).sub_const (1 : ℝ)
  exact ((h1.pow 2).div_const 8).congr_deriv (by norm_num; ring)

private lemma secondDeriv_allenCahnPotential (x : ℝ) :
    deriv (deriv allenCahnPotential) x = (3 * x ^ 2 - 1) / 2 := by
  rw [show deriv allenCahnPotential = fun y : ℝ ↦ (y ^ 3 - y) / 2 from
    funext fun y ↦ (hasDerivAt_allenCahnPotential y).deriv]
  exact ((hasDerivAt_pow 3 x).sub (hasDerivAt_id x)).div_const 2 |>.deriv

private lemma hasDerivAt_tanh_real (u : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh u ^ 2) u := by
  rw [show Real.tanh = fun x ↦ Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
  have hcosh : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  refine ((Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) hcosh).congr_deriv ?_
  dsimp only; field_simp

/-- `allenCahnPotential` is `C^3` (in fact smooth). -/
theorem contDiff_three_allenCahnPotential : ContDiff ℝ 3 allenCahnPotential := by
  unfold allenCahnPotential; fun_prop

/-- `allenCahnPotential` satisfies `IsDoubleWellPotential`. -/
theorem isDoubleWellPotential_allenCahnPotential : IsDoubleWellPotential allenCahnPotential := by
  rw [isDoubleWellPotential_iff]
  refine ⟨fun x ↦ by simp [allenCahnPotential],
    contDiff_three_allenCahnPotential.of_le (by decide),
    ⟨fun x ↦ by dsimp [allenCahnPotential]; positivity,
      by norm_num [allenCahnPotential], by norm_num [allenCahnPotential]⟩,
    fun x hx1 hx2 ↦ ?_, ⟨?_, ?_⟩⟩
  · have hxsq : x ^ 2 < 1 := by nlinarith
    have hne : x ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hxsq.ne
    dsimp [allenCahnPotential]; positivity
  · rw [secondDeriv_allenCahnPotential]; norm_num
  · rw [secondDeriv_allenCahnPotential]; norm_num

/-- `allenCahnKink` is a domain wall kink for `allenCahnPotential`. -/
theorem isDomainWallKink_allenCahnKink : IsDomainWallKink allenCahnPotential allenCahnKink := by
  rw [isDomainWallKink_iff]
  have hcd : ContDiff ℝ 2 allenCahnKink := by
    rw [show allenCahnKink = fun t ↦ Real.sinh (t / 2) / Real.cosh (t / 2) from
      funext fun t ↦ Real.tanh_eq_sinh_div_cosh (t / 2)]
    exact (Real.contDiff_sinh.comp (contDiff_id.div_const 2)).div
      (Real.contDiff_cosh.comp (contDiff_id.div_const 2)) fun t ↦ (Real.cosh_pos (t / 2)).ne'
  refine ⟨hcd, ?_, by simp [allenCahnKink], ?_, ?_⟩
  · intro t
    have hd1 : ∀ s, deriv allenCahnKink s = (1 - Real.tanh (s / 2) ^ 2) / 2 := fun s ↦
      ((hasDerivAt_tanh_real (s / 2)).comp s
        (by simpa using (hasDerivAt_id s).div_const (2 : ℝ))).congr_deriv (by ring) |>.deriv
    rw [show deriv allenCahnKink = fun s ↦ (1 - Real.tanh (s / 2) ^ 2) / 2 from funext hd1]
    have htanh : HasDerivAt (Real.tanh ∘ fun x : ℝ ↦ x / 2)
        ((1 - Real.tanh (t / 2) ^ 2) * 2⁻¹) t :=
      (hasDerivAt_tanh_real (t / 2)).comp t (by simpa using (hasDerivAt_id t).div_const (2 : ℝ))
    have hd2 : HasDerivAt (fun s ↦ (1 - Real.tanh (s / 2) ^ 2) / 2)
        ((Real.tanh (t / 2) ^ 3 - Real.tanh (t / 2)) / 2) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (htanh.pow 2)).div_const 2 |>.congr_deriv
        (by norm_num; ring)
    rw [hd2.deriv, (hasDerivAt_allenCahnPotential (allenCahnKink t)).deriv]; rfl
  · have htanh_top : Tendsto Real.tanh atTop (nhds 1) := by
      have heq : Real.tanh = fun u : ℝ ↦ (1 - Real.exp (-2 * u)) / (1 + Real.exp (-2 * u)) := by
        ext u; rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
          show Real.exp (-2 * u) = Real.exp (-u) / Real.exp u by rw [← Real.exp_sub]; ring_nf]
        have hexp : Real.exp u ≠ 0 := Real.exp_ne_zero u; field_simp
      rw [heq]
      have hexp_neg : Tendsto (fun u : ℝ ↦ Real.exp (-2 * u)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (by norm_num) tendsto_id)
      simpa [Pi.div_def] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_neg).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add hexp_neg) (by norm_num)
    exact htanh_top.comp (tendsto_id.atTop_div_const two_pos)
  · have htanh_bot : Tendsto Real.tanh atBot (nhds (-1)) := by
      have heq : Real.tanh = fun u : ℝ ↦ (Real.exp (2 * u) - 1) / (Real.exp (2 * u) + 1) := by
        ext u; rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
          show Real.exp (2 * u) = Real.exp u / Real.exp (-u) by rw [← Real.exp_sub]; ring_nf]
        have hexp : Real.exp (-u) ≠ 0 := Real.exp_ne_zero (-u); field_simp
      rw [heq]
      have hexp_pos : Tendsto (fun u : ℝ ↦ Real.exp (2 * u)) atBot (nhds 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_const_nhds.pos_mul_atBot two_pos tendsto_id)
      simpa [Pi.div_def] using (hexp_pos.sub (tendsto_const_nhds (x := (1 : ℝ)))).div
        (hexp_pos.add (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num)
    exact htanh_bot.comp (tendsto_id.atBot_div_const two_pos)

/-- Periodic sine-Gordon potential `U(x) = (1 + cos(π x)) / π^2`. -/
@[expose] def sineGordonPotential (x : ℝ) : ℝ := (1 + Real.cos (Real.pi * x)) / Real.pi ^ 2

/-- Explicit sine-Gordon domain wall kink profile `ψ(t) = (2 / π) arctan(sinh t)`. -/
@[expose] def sineGordonKink (t : ℝ) : ℝ := 2 / Real.pi * Real.arctan (Real.sinh t)

private lemma hasDerivAt_sineGordonPotential (x : ℝ) :
    HasDerivAt sineGordonPotential (-Real.sin (Real.pi * x) / Real.pi) x := by
  have hpi := Real.pi_ne_zero
  have hmul : HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have hcos : HasDerivAt (fun y : ℝ ↦ 1 + Real.cos (Real.pi * y))
      (-Real.sin (Real.pi * x) * Real.pi) x :=
    ((hasDerivAt_const x (1 : ℝ)).add ((Real.hasDerivAt_cos (Real.pi * x)).comp x hmul)).congr_deriv
      (by ring)
  exact (hcos.div_const (Real.pi ^ 2)).congr_deriv (by field_simp)

private lemma secondDeriv_sineGordonPotential (x : ℝ) :
    deriv (deriv sineGordonPotential) x = -Real.cos (Real.pi * x) := by
  have hpi := Real.pi_ne_zero
  rw [show deriv sineGordonPotential = fun y : ℝ ↦ -Real.sin (Real.pi * y) / Real.pi from
    funext fun y ↦ (hasDerivAt_sineGordonPotential y).deriv]
  have hmul : HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  exact (((Real.hasDerivAt_sin (Real.pi * x)).comp x hmul).neg.div_const Real.pi |>.congr_deriv
    (by field_simp)).deriv

/-- `sineGordonPotential` is `C^3` (in fact smooth). -/
theorem contDiff_three_sineGordonPotential : ContDiff ℝ 3 sineGordonPotential := by
  unfold sineGordonPotential; fun_prop

/-- `sineGordonPotential` satisfies `IsDoubleWellPotential`. -/
theorem isDoubleWellPotential_sineGordonPotential : IsDoubleWellPotential sineGordonPotential := by
  rw [isDoubleWellPotential_iff]
  refine ⟨fun x ↦ by simp [sineGordonPotential, mul_neg],
    contDiff_three_sineGordonPotential.of_le (by decide),
    ⟨fun x ↦ by
      have hcos : 0 ≤ 1 + Real.cos (Real.pi * x) := by linarith [Real.neg_one_le_cos (Real.pi * x)]
      dsimp [sineGordonPotential]; positivity,
      by simp [sineGordonPotential], by simp [sineGordonPotential]⟩,
    fun x hx1 hx2 ↦ ?_, ⟨?_, ?_⟩⟩
  · have hlt_pi : Real.pi * x < Real.pi := mul_lt_of_lt_one_right Real.pi_pos hx2
    have hgt_neg_pi : -Real.pi < Real.pi * x := by nlinarith [Real.pi_pos]
    have hcos_gt : -1 < Real.cos (Real.pi * x) := by
      rcases le_or_gt 0 (Real.pi * x) with hnonneg | hneg
      · rw [← Real.cos_pi]
        exact Real.strictAntiOn_cos ⟨hnonneg, hlt_pi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hlt_pi
      · rw [← Real.cos_neg (Real.pi * x), ← Real.cos_pi]
        exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨Real.pi_pos.le, le_rfl⟩
          (by linarith)
    have hnum_pos : 0 < 1 + Real.cos (Real.pi * x) := by linarith
    dsimp [sineGordonPotential]; positivity
  · rw [secondDeriv_sineGordonPotential]; simp
  · rw [secondDeriv_sineGordonPotential]; simp

/-- `sineGordonKink` is a domain wall kink for `sineGordonPotential`. -/
theorem isDomainWallKink_sineGordonKink : IsDomainWallKink sineGordonPotential sineGordonKink := by
  rw [isDomainWallKink_iff]; have hpi := Real.pi_ne_zero
  refine ⟨contDiff_const.mul (Real.contDiff_arctan.comp Real.contDiff_sinh), ?_,
    by simp [sineGordonKink], ?_, ?_⟩
  · intro t
    have hd1 : ∀ s, deriv sineGordonKink s = 2 / Real.pi * (Real.cosh s)⁻¹ := fun s ↦ by
      have hconst := ((Real.hasDerivAt_arctan (Real.sinh s)).comp s
        (Real.hasDerivAt_sinh s)).const_mul (2 / Real.pi)
      change HasDerivAt sineGordonKink
        (2 / Real.pi * (1 / (1 + Real.sinh s ^ 2) * Real.cosh s)) s at hconst
      rw [hconst.deriv]; have hcosh := (Real.cosh_pos s).ne'
      have hsq : (1 : ℝ) + Real.sinh s ^ 2 = Real.cosh s ^ 2 := by
        linarith [Real.cosh_sq_sub_sinh_sq s]
      rw [hsq, ← one_div]; field_simp
    rw [show deriv sineGordonKink = fun s ↦ 2 / Real.pi * (Real.cosh s)⁻¹ from funext hd1]
    have hd2 :=
      ((Real.hasDerivAt_cosh t).inv (Real.cosh_pos t).ne').const_mul (2 / Real.pi) |>.deriv
    change deriv (fun s ↦ 2 / Real.pi * (Real.cosh s)⁻¹) t = _ at hd2
    rw [hd2, (hasDerivAt_sineGordonPotential (sineGordonKink t)).deriv]
    have harg : Real.pi * sineGordonKink t = 2 * Real.arctan (Real.sinh t) := by
      dsimp [sineGordonKink]; field_simp
    rw [harg, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hsq : (1 : ℝ) + Real.sinh t ^ 2 = Real.cosh t ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq t]
    have hcosh := (Real.cosh_pos t).ne'
    rw [hsq, Real.sqrt_sq (Real.cosh_pos t).le]; field_simp
  · have hsinh_top : Tendsto Real.sinh atTop atTop := by
      rw [show Real.sinh = fun t : ℝ ↦ (Real.exp t - Real.exp (-t)) / 2 from funext Real.sinh_eq]
      have h1 : Tendsto (fun t : ℝ ↦ Real.exp t - 1) atTop atTop := by
        simpa [sub_eq_add_neg] using
          tendsto_atTop_add_const_right atTop (-1 : ℝ) Real.tendsto_exp_atTop
      exact (tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨0, fun t ht ↦ by
        linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)]⟩) h1).atTop_div_const two_pos
    have hmul := ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      hsinh_top).const_mul (2 / Real.pi)
    have heq1 : 2 / Real.pi * (Real.pi / 2) = 1 := by field_simp
    rwa [heq1] at hmul
  · have hsinh_bot : Tendsto Real.sinh atBot atBot := by
      rw [show Real.sinh = fun t : ℝ ↦ (Real.exp t - Real.exp (-t)) / 2 from funext Real.sinh_eq]
      have h1 : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-t)) atBot atBot := by
        simpa [sub_eq_add_neg] using (tendsto_const_nhds (x := (1 : ℝ))).add_atBot
          (tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop))
      exact (tendsto_atBot_mono' atBot (eventually_atBot.mpr ⟨0, fun t ht ↦ by
        linarith [Real.exp_le_one_iff.mpr ht]⟩) h1).atBot_div_const two_pos
    have hmul := ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp
      hsinh_bot).const_mul (2 / Real.pi)
    have heq1 : 2 / Real.pi * (-(Real.pi / 2)) = -1 := by field_simp
    rwa [heq1] at hmul

end Papers.arxiv_2211_12274

end
