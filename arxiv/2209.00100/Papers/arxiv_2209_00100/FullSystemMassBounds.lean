module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Emmanuel Jabin and Benoît Perthame,
   "Collective motion driven by nutrient consumption", arXiv:2209.00100 (staged 2022-08-31),
   https://arxiv.org/abs/2209.00100. Original paper copyright (c) 2022 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00100.FullSystemBounds

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2209_00100.BranchMollify

/-!
# Entropy Dissipation and Mass Bounds for the Full Reaction-Diffusion System

Uniform entropy dissipation (`\eqref{boundweps1}`, Lemma 3), uniform time-integral bound
(`\eqref{est:utimeint}`), and uniform $\varepsilon$-weighted total mass estimates
(`\eqref{bd:epsu}`) for classical solutions of the coupled parabolic-ODE system
(`arXiv:2209.00100`, Section 3).

## Main declarations

- `integral_entropyQTilde_sub_le`: uniform $O(\varepsilon)$ entropy gap bound
  on $\{w_\varepsilon \le w_{-,\varepsilon}^0\} \cap [-R, R]$ (`\eqref{boundweps1}`).
- `IsClassicalFullSol.integral_u_time_le`: uniform-in-$\varepsilon$ bound on
  $\int_0^T u_\varepsilon(t, x)\,dt$ (`\eqref{est:utimeint}`).
- `IsClassicalFullSol.eps_integral_u_shifted_interval_le`,
  `IsClassicalFullSol.eps_integral_u_interval_le`: uniform local mass bounds on
  $\varepsilon \int_{x_0 - R}^{x_0 + R} u_\varepsilon(T, x)\,dx$ and
  $\varepsilon \int_{-R}^R u_\varepsilon(T, x)\,dx$ (`\eqref{bd:epsu}`).
- `IsClassicalFullSol.eps_integral_u_space_le`: uniform global mass bound on
  $\varepsilon \int_{\mathbb{R}} u_\varepsilon(T, x)\,dx$ when
  $\int_{\mathbb{R}} \max(v_\varepsilon^0 - \mu, 0)\,dx \le C_0$ (`\eqref{bd:epsu}`).

## Source correspondence

Reference: `NutrientConsume_dim1_29_8.tex` (`arXiv:2209.00100`),
Section 3 (`\label{sec:full}`, lines 339--400).

- `\eqref{boundweps1}` — `integral_entropyQTilde_sub_le`.
- `\eqref{est:utimeint}` — `IsClassicalFullSol.integral_u_time_le`.
- `\eqref{bd:epsu}` — `IsClassicalFullSol.eps_integral_u_shifted_interval_le`,
  `IsClassicalFullSol.eps_integral_u_interval_le`,
  `IsClassicalFullSol.eps_integral_u_space_le`.

## Formalization notes

In `\eqref{bd:epsu}` (line 398), global-in-$\mathbb{R}$ uniform-in-$\varepsilon$ boundedness of
$\varepsilon \int_{\mathbb{R}} u_\varepsilon(t, x)\,dx$ requires the initial excess nutrient
$\int_{\mathbb{R}} \max(v_\varepsilon^0(x) - \mu, 0)\,dx \le C_0$ to be uniformly integrable.
-/

public section


namespace Papers.arxiv_2209_00100

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Interval NNReal Topology

noncomputable section

private lemma contDiff_two_deriv1 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) :=
  (contDiff_succ_iff_deriv.mp (hf : ContDiff ℝ (1 + 1) f)).2.2

private lemma contDiff_two_deriv2_cont {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (deriv (deriv f)) :=
  contDiff_zero.mp (contDiff_succ_iff_deriv.mp (contDiff_two_deriv1 hf : ContDiff ℝ (0 + 1) _)).2.2

/-- Twice-integrated by parts formula on $[a, b]$ when $\psi$ vanishes to first order at the
endpoints $\psi(a) = \psi(b) = \psi'(a) = \psi'(b) = 0$. -/
private lemma integral_deriv2_mul_eq_integral_mul_deriv2 {F ψ : ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (hψ : ContDiff ℝ 2 ψ) {a b : ℝ} (hab : a ≤ b)
    (hψa : ψ a = 0) (hψb : ψ b = 0) (hdψa : deriv ψ a = 0) (hdψb : deriv ψ b = 0) :
    (∫ x in a..b, deriv (deriv F) x * ψ x) = ∫ x in a..b, F x * deriv (deriv ψ) x := by
  let G : ℝ → ℝ := fun x ↦ deriv F x * ψ x - F x * deriv ψ x
  have hG_deriv : ∀ x, HasDerivAt G (deriv (deriv F) x * ψ x - F x * deriv (deriv ψ) x) x :=
    fun x ↦ by
      have hdF := (hF.differentiable (by norm_num) x).hasDerivAt
      have hd2F := ((contDiff_two_deriv1 hF).differentiable one_ne_zero x).hasDerivAt
      have hdψ := (hψ.differentiable (by norm_num) x).hasDerivAt
      have hd2ψ := ((contDiff_two_deriv1 hψ).differentiable one_ne_zero x).hasDerivAt
      exact ((hd2F.mul hdψ).sub (hdF.mul hd2ψ)).congr_deriv (by ring)
  have hi1 : IntervalIntegrable (fun x ↦ deriv (deriv F) x * ψ x) volume a b :=
    ((contDiff_two_deriv2_cont hF).mul hψ.continuous).intervalIntegrable a b
  have hi2 : IntervalIntegrable (fun x ↦ F x * deriv (deriv ψ) x) volume a b :=
    (hF.continuous.mul (contDiff_two_deriv2_cont hψ)).intervalIntegrable a b
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun x _ ↦ (hG_deriv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ hG_deriv x) (hi1.sub hi2)
  have hG0 : G b - G a = 0 := by simp [G, hψa, hψb, hdψa, hdψb]
  rw [hG0, intervalIntegral.integral_sub hi1 hi2, sub_eq_zero] at hftc
  exact hftc

/-- Smooth polynomial cutoff $\psi_R(x) = ((2R)^2 - x^2)^3 / (27 R^6)$ supported to order $2$
at $\pm 2R$ and satisfying $\psi_R \ge 1$ on $[-R, R]$. -/
private def polyCutoff (R x : ℝ) : ℝ := ((2 * R) ^ 2 - x ^ 2) ^ 3 / (27 * R ^ 6)

private lemma contDiff_polyCutoff (R : ℝ) : ContDiff ℝ 2 (polyCutoff R) := by
  unfold polyCutoff
  exact (((contDiff_const.sub (contDiff_id.pow 2)).pow 3).div_const _)

private lemma deriv_polyCutoff (R x : ℝ) :
    deriv (polyCutoff R) x = (-6 * x * ((2 * R) ^ 2 - x ^ 2) ^ 2) / (27 * R ^ 6) := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (2 * R) ^ 2 - y ^ 2) (-2 * x) x :=
    ((hasDerivAt_pow 2 x).const_sub ((2 * R) ^ 2)).congr_deriv (by ring)
  exact (((h1.fun_pow 3).div_const (27 * R ^ 6)).congr_deriv (by ring)).deriv

private lemma deriv2_polyCutoff (R x : ℝ) :
    deriv (deriv (polyCutoff R)) x =
      (6 * ((2 * R) ^ 2 - x ^ 2) * (5 * x ^ 2 - (2 * R) ^ 2)) / (27 * R ^ 6) := by
  have hfn : deriv (polyCutoff R) =
      fun y ↦ (-6 * y * ((2 * R) ^ 2 - y ^ 2) ^ 2) / (27 * R ^ 6) :=
    funext (deriv_polyCutoff R)
  rw [hfn]
  have hlin : HasDerivAt (fun y : ℝ ↦ -6 * y) (-6) x :=
    ((hasDerivAt_id x).const_mul (-6 : ℝ)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun y : ℝ ↦ (2 * R) ^ 2 - y ^ 2) (-2 * x) x :=
    ((hasDerivAt_pow 2 x).const_sub ((2 * R) ^ 2)).congr_deriv (by ring)
  exact (((hlin.fun_mul (h1.fun_pow 2)).div_const (27 * R ^ 6)).congr_deriv (by ring)).deriv

private lemma polyCutoff_properties {R : ℝ} (hR : 0 < R) :
    polyCutoff R (-2 * R) = 0 ∧ polyCutoff R (2 * R) = 0 ∧
    deriv (polyCutoff R) (-2 * R) = 0 ∧ deriv (polyCutoff R) (2 * R) = 0 ∧
    (∀ x ∈ Icc (-R) R, 1 ≤ polyCutoff R x) ∧
    (∀ x ∈ Icc (-2 * R) (2 * R),
      0 ≤ polyCutoff R x ∧ polyCutoff R x ≤ 3 ∧ |deriv (deriv (polyCutoff R)) x| ≤ 15 / R ^ 2) := by
  have hR6 : 0 < 27 * R ^ 6 := by positivity
  refine ⟨by simp [polyCutoff], by simp [polyCutoff],
    by rw [deriv_polyCutoff]; ring, by rw [deriv_polyCutoff]; ring, ?_, ?_⟩
  · intro x hx
    have hx2 : x ^ 2 ≤ R ^ 2 := by nlinarith [hx.1, hx.2]
    have hpow : (3 * R ^ 2) ^ 3 ≤ ((2 * R) ^ 2 - x ^ 2) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    rw [polyCutoff, one_le_div hR6]
    linarith [show (3 * R ^ 2) ^ 3 = 27 * R ^ 6 by ring]
  · intro x hx
    have hx2_le : x ^ 2 ≤ 4 * R ^ 2 := by nlinarith [hx.1, hx.2]
    have hbase_nn : 0 ≤ (2 * R) ^ 2 - x ^ 2 := by linarith [sq_nonneg x]
    have hbase_le : (2 * R) ^ 2 - x ^ 2 ≤ 4 * R ^ 2 := by linarith [sq_nonneg x]
    refine ⟨div_nonneg (pow_nonneg hbase_nn 3) hR6.le, ?_, ?_⟩
    · rw [polyCutoff, div_le_iff₀ hR6]
      have hpow : ((2 * R) ^ 2 - x ^ 2) ^ 3 ≤ (4 * R ^ 2) ^ 3 :=
        pow_le_pow_left₀ hbase_nn hbase_le 3
      linarith [show (4 * R ^ 2) ^ 3 = 64 * R ^ 6 by ring, show 0 < R ^ 6 by positivity]
    · rw [deriv2_polyCutoff, abs_div, abs_of_pos hR6, div_le_iff₀ hR6]
      have hmid : |5 * x ^ 2 - (2 * R) ^ 2| ≤ 16 * R ^ 2 :=
        abs_le.mpr ⟨by linarith [sq_nonneg x], by linarith⟩
      have habs : |6 * ((2 * R) ^ 2 - x ^ 2) * (5 * x ^ 2 - (2 * R) ^ 2)| ≤
          6 * (4 * R ^ 2) * (16 * R ^ 2) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_nonneg hbase_nn]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hbase_le (by norm_num)) hmid
          (abs_nonneg _) (by positivity)
      have hR2 : R ^ 2 ≠ 0 := (sq_pos_of_pos hR).ne'
      have hcalc : (15 / R ^ 2) * (27 * R ^ 6) = 405 * R ^ 4 := by field_simp [hR2]; ring
      linarith [show 6 * (4 * R ^ 2) * (16 * R ^ 2) = 384 * R ^ 4 by ring,
        show 0 < R ^ 4 by positivity]

/-- Smooth convex approximation $\eta_\varepsilon(z) = \frac{1}{2}(\sqrt{z^2 + \varepsilon^2} - z)$
of the negative part $z_- = \max(0, -z)$. -/
private def negMoll (ε z : ℝ) : ℝ := (Real.sqrt (z ^ 2 + ε ^ 2) - z) / 2

private lemma hasDerivAt_negMoll {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    HasDerivAt (negMoll ε) ((z / Real.sqrt (z ^ 2 + ε ^ 2) - 1) / 2) z := by
  have hp : 0 < Real.sqrt (z ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h1 : HasDerivAt (fun r : ℝ ↦ r ^ 2 + ε ^ 2) (2 * z) z :=
    ((hasDerivAt_pow 2 z).add_const (ε ^ 2)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun r : ℝ ↦ Real.sqrt (r ^ 2 + ε ^ 2))
      (z / Real.sqrt (z ^ 2 + ε ^ 2)) z :=
    (h1.sqrt (by positivity : z ^ 2 + ε ^ 2 ≠ 0)).congr_deriv (by field_simp)
  exact (h2.fun_sub (hasDerivAt_id z)).div_const 2

private lemma contDiff_negMoll {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 2 (negMoll ε) :=
  (((contDiff_id.pow 2).add contDiff_const |>.sqrt fun _ ↦ by positivity).sub
    contDiff_id).div_const 2

private lemma deriv2_negMoll_nonneg {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    0 ≤ deriv (deriv (negMoll ε)) z := by
  have hfn : deriv (negMoll ε) = fun r ↦ (r / Real.sqrt (r ^ 2 + ε ^ 2) - 1) / 2 :=
    funext fun r ↦ (hasDerivAt_negMoll hε r).deriv
  rw [hfn]
  have hp : 0 < Real.sqrt (z ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h1 : HasDerivAt (fun r : ℝ ↦ r ^ 2 + ε ^ 2) (2 * z) z :=
    ((hasDerivAt_pow 2 z).add_const (ε ^ 2)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun r : ℝ ↦ Real.sqrt (r ^ 2 + ε ^ 2))
      (z / Real.sqrt (z ^ 2 + ε ^ 2)) z :=
    (h1.sqrt (by positivity : z ^ 2 + ε ^ 2 ≠ 0)).congr_deriv (by field_simp)
  have hd : HasDerivAt (fun r ↦ (r / Real.sqrt (r ^ 2 + ε ^ 2) - 1) / 2)
      ((1 * Real.sqrt (z ^ 2 + ε ^ 2) - z * (z / Real.sqrt (z ^ 2 + ε ^ 2))) /
        Real.sqrt (z ^ 2 + ε ^ 2) ^ 2 / 2) z :=
    (((hasDerivAt_id z).fun_div h2 hp.ne').sub_const 1).div_const 2
  rw [hd.deriv]
  have hsq2 : Real.sqrt (z ^ 2 + ε ^ 2) ^ 2 = z ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hid2 : (1 * Real.sqrt (z ^ 2 + ε ^ 2) - z * (z / Real.sqrt (z ^ 2 + ε ^ 2))) /
      Real.sqrt (z ^ 2 + ε ^ 2) ^ 2 / 2 = ε ^ 2 / (2 * Real.sqrt (z ^ 2 + ε ^ 2) ^ 3) := by
    field_simp [hp.ne']; nlinarith [hsq2]
  rw [hid2]
  positivity

private lemma negMoll_bounds {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    0 ≤ negMoll ε z ∧ negMoll ε z ≤ |z| + ε ∧
    (z ≤ 0 → 1 / 2 ≤ -deriv (negMoll ε) z) ∧
    (0 < z → 0 ≤ -deriv (negMoll ε) z ∧ -deriv (negMoll ε) z * z ≤ ε / 4) := by
  have hp : 0 < Real.sqrt (z ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (z ^ 2 + ε ^ 2) ^ 2 = z ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hz_le_sq : |z| ≤ Real.sqrt (z ^ 2 + ε ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs z]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  have hsq_le : Real.sqrt (z ^ 2 + ε ^ 2) ≤ |z| + ε := by nlinarith [abs_nonneg z, sq_abs z]
  have hd_eq : -deriv (negMoll ε) z = (1 - z / Real.sqrt (z ^ 2 + ε ^ 2)) / 2 := by
    rw [(hasDerivAt_negMoll hε z).deriv]; ring
  refine ⟨by unfold negMoll; linarith [le_abs_self z],
    by unfold negMoll; linarith [neg_abs_le z, abs_nonneg z], ?_, ?_⟩
  · intro hz; rw [hd_eq]
    linarith [div_nonpos_of_nonpos_of_nonneg hz hp.le]
  · intro hz; rw [hd_eq]
    have hdiv_le : z / Real.sqrt (z ^ 2 + ε ^ 2) ≤ 1 := by
      rw [div_le_one hp]; linarith [le_abs_self z]
    refine ⟨by linarith, ?_⟩
    have hid : (1 - z / Real.sqrt (z ^ 2 + ε ^ 2)) / 2 * z =
        ε ^ 2 * z / (2 * Real.sqrt (z ^ 2 + ε ^ 2) * (Real.sqrt (z ^ 2 + ε ^ 2) + z)) := by
      have hne : Real.sqrt (z ^ 2 + ε ^ 2) + z ≠ 0 := by linarith
      field_simp [hp.ne', hne]; nlinarith [hsq]
    rw [hid]
    have hε_le : ε ≤ Real.sqrt (z ^ 2 + ε ^ 2) := by
      conv_lhs => rw [← Real.sqrt_sq hε.le]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z])
    have hden : 2 * ε * z ≤ Real.sqrt (z ^ 2 + ε ^ 2) * (Real.sqrt (z ^ 2 + ε ^ 2) + z) := by
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg ε]

private lemma entropyQTilde_lipschitz_le {μ M w₁ w₂ : ℝ} (hμ : 0 < μ) (hw₁ : w₁ ≤ M)
    (hw₂ : w₂ ≤ M) :
    |entropyQTilde μ w₁ - entropyQTilde μ w₂| ≤ (Real.exp M + μ) * |w₁ - w₂| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (C := Real.exp M + μ)
    (fun z _ ↦ (hasDerivAt_entropyQTilde μ z).differentiableAt)
    (fun z (hz : z ≤ M) ↦ by
      rw [Real.norm_eq_abs, (hasDerivAt_entropyQTilde μ z).deriv, abs_le]
      exact ⟨by linarith [Real.exp_pos z, Real.exp_pos M],
        by linarith [Real.exp_le_exp.mpr hz]⟩)
    (convex_Iic M) hw₁ hw₂
  simpa [Real.norm_eq_abs, abs_sub_comm] using hmvt

private lemma branchNegMoll_properties {ε μ C₀ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hμ : 0 < μ) (hC₀ : 0 < C₀) {v₀ : ℝ → ℝ} (hv₀_pos : ∀ x, 0 < v₀ x)
    (hv₀_c2 : ContDiff ℝ 2 v₀)
    (hw₀_bd : ∀ x, |deriv (fun y ↦ Real.log (v₀ y)) x| + |Real.log (v₀ x)| ≤ C₀) :
    let B_wn : ℝ := max C₀ ((Real.exp C₀ + μ * C₀) / μ)
    let L_wn : ℝ := branchNegLip μ C₀
    let wn : ℝ → ℝ := fun x ↦ branchNegOf μ (Real.log (v₀ x))
    let wn_minus : ℝ → ℝ := fun x ↦ branchMoll ε wn x - L_wn * ε
    ContDiff ℝ 2 wn_minus ∧
      (∀ x, |wn x| ≤ B_wn) ∧
      (∀ x, |wn_minus x| ≤ B_wn + 2 * L_wn) ∧
      (∀ x, wn x - 2 * L_wn * ε ≤ wn_minus x ∧ wn_minus x ≤ wn x) ∧
      (∀ x, ε * |deriv (deriv wn_minus) x| ≤ (105 / 2) * L_wn) := by
  intro B_wn L_wn wn wn_minus
  have hL_wn_pos : 0 < L_wn := branchNegLip_pos μ C₀
  have hwn_bd : ∀ x, |wn x| ≤ B_wn := fun x ↦ by
    obtain ⟨hlo, hhi⟩ := branchNegOf_log_bound hμ hC₀ hv₀_pos hv₀_c2 hw₀_bd x
    rw [abs_le]
    exact ⟨by linarith [le_max_right C₀ ((Real.exp C₀ + μ * C₀) / μ)],
      hhi.trans (le_max_left _ _)⟩
  have hwn_lip : ∀ x y, |wn x - wn y| ≤ L_wn * |x - y| :=
    branchNegOf_log_lipschitz hμ hC₀ hv₀_pos hv₀_c2 hw₀_bd
  have hm_c2 : ContDiff ℝ 2 (branchMoll ε wn) := contDiff_branchMoll hε hL_wn_pos.le hwn_lip
  refine ⟨hm_c2.sub contDiff_const, hwn_bd, ?_, ?_, ?_⟩
  · intro x
    have hm := abs_branchMoll_le_of_bdd hε hL_wn_pos.le hwn_lip hwn_bd x
    have h1 : |branchMoll ε wn x - L_wn * ε| ≤ |branchMoll ε wn x| + |L_wn * ε| :=
      abs_sub _ _
    have h2 : |L_wn * ε| ≤ L_wn := by
      rw [abs_of_pos (mul_pos hL_wn_pos hε)]
      calc L_wn * ε ≤ L_wn * 1 := mul_le_mul_of_nonneg_left hε1 hL_wn_pos.le
        _ = L_wn := mul_one L_wn
    dsimp only [wn_minus]
    linarith [hL_wn_pos]
  · intro x
    have ha := abs_le.mp (abs_branchMoll_sub_le hε hL_wn_pos.le hwn_lip x)
    dsimp only [wn_minus]
    constructor <;> linarith
  · intro x
    have hfn : deriv wn_minus = deriv (branchMoll ε wn) := funext fun y ↦ by
      dsimp only [wn_minus]
      exact ((hm_c2.differentiable (by norm_num)).differentiableAt.hasDerivAt.sub_const
        (L_wn * ε)).deriv
    rw [hfn]
    exact abs_deriv2_branchMoll_le hε hL_wn_pos.le hwn_lip x

private def wnegFn (ε : ℝ) (z : ℝ → ℝ) (x : ℝ) : ℝ := -deriv (negMoll ε) (z x)

private lemma wnegFn_props {ε : ℝ} (hε : 0 < ε) {z : ℝ → ℝ} (hz : Continuous z) :
    Continuous (wnegFn ε z) ∧ ∀ x, 0 ≤ wnegFn ε z x ∧ wnegFn ε z x ≤ 1 := by
  have hfn : wnegFn ε z = fun x ↦ -((z x / Real.sqrt (z x ^ 2 + ε ^ 2) - 1) / 2) :=
    funext fun x ↦ by dsimp only [wnegFn]; rw [(hasDerivAt_negMoll hε (z x)).deriv]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [hfn]
    have hne : ∀ x, Real.sqrt (z x ^ 2 + ε ^ 2) ≠ 0 := fun x ↦
      (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε))).ne'
    exact ((hz.div ((hz.pow 2).add continuous_const).sqrt hne).sub
      continuous_const |>.div_const 2).neg
  · rw [hfn]
    have hp : 0 < Real.sqrt (z x ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have habs : |z x| ≤ Real.sqrt (z x ^ 2 + ε ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs (z x)]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
    have hd1 : -1 ≤ z x / Real.sqrt (z x ^ 2 + ε ^ 2) := by
      rw [le_div_iff₀ hp]; linarith [neg_abs_le (z x)]
    have hd2 : z x / Real.sqrt (z x ^ 2 + ε ^ 2) ≤ 1 := by
      rw [div_le_one hp]; linarith [le_abs_self (z x)]
    constructor <;> linarith

private lemma integral_moll_test_le {ε μ C₀ R B_wn L_wn M₁ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hμ : 0 < μ) (hC₀ : 0 < C₀) (hR : 0 < R)
    (hL_wn : 0 ≤ L_wn) (hC₀_M₁ : C₀ ≤ M₁)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsClassicalFullSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀)
    (hM₁_lo : ∀ s ≥ 0, ∀ x, -M₁ ≤ fullLogV v s x)
    {wn_minus : ℝ → ℝ} (hwnm_c2 : ContDiff ℝ 2 wn_minus)
    (hwnm_bd : ∀ x, |wn_minus x| ≤ B_wn + 2 * L_wn)
    (hwnm_le : ∀ x, wn_minus x ≤ branchNegOf μ (Real.log (v₀ x)))
    (hd2wnm_bd : ∀ x, ε * |deriv (deriv wn_minus) x| ≤ (105 / 2) * L_wn)
    {t : ℝ} (ht_pos : 0 < t) :
    (∫ x in (-2 * R)..(2 * R),
      wnegFn ε (fun y ↦ fullLogV v t y - wn_minus y) x *
        (entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn_minus x)) *
        polyCutoff R x) ≤
      (3 * C₀ + 12 * R * (C₀ + (105 / 2) * L_wn) +
        60 / R * (M₁ + B_wn + 2 * L_wn + 1)) * ε := by
  have ht : 0 ≤ t := ht_pos.le
  have ⟨_, _, _, _, hv₀_c2, hu₀_bd, hu₀_int, hu₀_int_le,
    hv₀_pos, _, _, _, hdw₀_bd, hw₀_bd⟩ := hAssump
  let ψ : ℝ → ℝ := polyCutoff R
  obtain ⟨hψ_neg, hψ_pos, hdψ_neg, hdψ_pos, _, hψ_bd⟩ := polyCutoff_properties hR
  let z : ℝ → ℝ := fun x ↦ fullLogV v t x - wn_minus x
  have hw_c2 : ContDiff ℝ 2 (fullLogV v t) := h.contDiff_fullLogV_x hv₀_pos hv₀_c2 ht
  have hz_c2 : ContDiff ℝ 2 z := hw_c2.sub hwnm_c2
  have hw₀_le_all : ∀ x, Real.log (v₀ x) ≤ C₀ := fun x ↦
    (abs_le.mp (by
      linarith [hw₀_bd x, abs_nonneg (deriv (fun y ↦ Real.log (v₀ y)) x)] :
        |Real.log (v₀ x)| ≤ C₀)).2
  have hz_bd : ∀ x, |z x| ≤ M₁ + B_wn + 2 * L_wn := fun x ↦ by
    have hlo := hM₁_lo t ht x
    have hhi := (h.1.fullLogV_le_branchPosOf hε hμ (fun y ↦ (hu₀_bd y).1.le) hv₀_pos ht x).1
    have hwnm := abs_le.mp (hwnm_bd x)
    dsimp only [z]
    rw [abs_le]
    exact ⟨by linarith [hwnm.2], by linarith [hwnm.1, hw₀_le_all x]⟩
  have hd2z_eq : ∀ x, deriv (deriv z) x =
      deriv (deriv (fullLogV v t)) x - deriv (deriv wn_minus) x := fun x ↦ by
    have hfn : deriv z = fun y ↦ deriv (fullLogV v t) y - deriv wn_minus y := funext fun y ↦
      (((hw_c2.differentiable (by norm_num)).differentiableAt.hasDerivAt).fun_sub
        ((hwnm_c2.differentiable (by norm_num)).differentiableAt.hasDerivAt)).deriv
    rw [hfn]
    exact (((contDiff_two_deriv1 hw_c2).differentiable
      one_ne_zero).differentiableAt.hasDerivAt.fun_sub
      ((contDiff_two_deriv1 hwnm_c2).differentiable
        one_ne_zero).differentiableAt.hasDerivAt).deriv
  have hpde_ineq : ∀ x, ε ^ 2 * deriv (deriv z) x +
      (entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn_minus x)) ≤
      ε * u₀ x + (C₀ + (105 / 2) * L_wn) * ε := fun x ↦ by
    have hpde := h.fullLogV_fisherKPP_pde hε.ne' hv₀_pos hv₀_c2 ht_pos x
    have hQ_eq : entropyQTilde μ (branchNegOf μ (Real.log (v₀ x))) =
        entropyQTilde μ (Real.log (v₀ x)) :=
      entropyQTilde_branchNegOf hμ _
    have hQ_mono : entropyQTilde μ (branchNegOf μ (Real.log (v₀ x))) ≤
        entropyQTilde μ (wn_minus x) :=
      (strictAntiOn_entropyQTilde hμ).antitoneOn
        ((hwnm_le x).trans (branchNegOf_le_log μ _)) (branchNegOf_le_log μ _) (hwnm_le x)
    have hdt_le : ε * deriv (fun s ↦ fullLogV v s x) t ≤ 0 := by
      rw [(h.1.hasDerivAt_fullLogV_t hv₀_pos ht_pos x).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos hε.le
        (neg_nonpos.mpr (h.1.nonneg_u hε (fun y ↦ (hu₀_bd y).1.le) t ht x))
    have hd2_w₀ : ε ^ 2 * deriv (deriv (fun y ↦ Real.log (v₀ y))) x ≤ C₀ * ε := by
      calc ε ^ 2 * deriv (deriv (fun y ↦ Real.log (v₀ y))) x
          ≤ ε ^ 2 * |deriv (deriv (fun y ↦ Real.log (v₀ y))) x| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg ε)
        _ = (ε * |deriv (deriv (fun y ↦ Real.log (v₀ y))) x|) * ε := by ring
        _ ≤ C₀ * ε := mul_le_mul_of_nonneg_right (hdw₀_bd x) hε.le
    have hd2_wnm : -(ε ^ 2 * deriv (deriv wn_minus) x) ≤ (105 / 2) * L_wn * ε := by
      have hneg : -deriv (deriv wn_minus) x ≤ |deriv (deriv wn_minus) x| :=
        neg_le_abs (deriv (deriv wn_minus) x)
      calc -(ε ^ 2 * deriv (deriv wn_minus) x)
          = ε ^ 2 * (-deriv (deriv wn_minus) x) := by ring
        _ ≤ ε ^ 2 * |deriv (deriv wn_minus) x| :=
            mul_le_mul_of_nonneg_left hneg (sq_nonneg ε)
        _ = (ε * |deriv (deriv wn_minus) x|) * ε := by ring
        _ ≤ (105 / 2) * L_wn * ε := mul_le_mul_of_nonneg_right (hd2wnm_bd x) hε.le
    have hsplit : ε ^ 2 * (deriv (deriv (fullLogV v t)) x - deriv (deriv wn_minus) x) =
        ε ^ 2 * deriv (deriv (fullLogV v t)) x - ε ^ 2 * deriv (deriv wn_minus) x := by ring
    rw [hd2z_eq x, hsplit]
    linarith
  let F : ℝ → ℝ := fun x ↦ negMoll ε (z x)
  have hF_c2 : ContDiff ℝ 2 F := (contDiff_negMoll hε).comp hz_c2
  have hd2F_ge : ∀ x, wnegFn ε z x * deriv (deriv z) x ≥ -deriv (deriv F) x := fun x ↦ by
    have hfn : deriv F = fun y ↦ deriv (negMoll ε) (z y) * deriv z y := funext fun y ↦
      (((contDiff_negMoll hε).differentiable (by norm_num)).differentiableAt.hasDerivAt.comp y
        ((hz_c2.differentiable (by norm_num)).differentiableAt.hasDerivAt)).deriv
    have hd2 : deriv (deriv F) x =
        deriv (deriv (negMoll ε)) (z x) * deriv z x * deriv z x +
          deriv (negMoll ε) (z x) * deriv (deriv z) x := by
      rw [hfn]
      have h1 : HasDerivAt (fun y ↦ deriv (negMoll ε) (z y))
          (deriv (deriv (negMoll ε)) (z x) * deriv z x) x :=
        ((contDiff_two_deriv1 (contDiff_negMoll hε)).differentiable
          one_ne_zero).differentiableAt.hasDerivAt.comp x
            ((hz_c2.differentiable (by norm_num)).differentiableAt.hasDerivAt)
      have h2 : HasDerivAt (deriv z) (deriv (deriv z) x) x :=
        ((contDiff_two_deriv1 hz_c2).differentiable one_ne_zero).differentiableAt.hasDerivAt
      exact (h1.mul h2).deriv
    have h2nn : 0 ≤ deriv (deriv (negMoll ε)) (z x) * deriv z x * deriv z x := by
      have : deriv (deriv (negMoll ε)) (z x) * deriv z x * deriv z x =
          deriv (deriv (negMoll ε)) (z x) * (deriv z x) ^ 2 := by ring
      rw [this]
      exact mul_nonneg (deriv2_negMoll_nonneg hε (z x)) (sq_nonneg _)
    dsimp only [wnegFn]
    linarith
  obtain ⟨hwneg_cont, hwneg_bd⟩ := wnegFn_props hε hz_c2.continuous
  let wneg : ℝ → ℝ := wnegFn ε z
  let g : ℝ → ℝ := fun x ↦
    wneg x * (entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn_minus x)) * ψ x
  have hptwise : ∀ x ∈ Icc (-2 * R) (2 * R),
      g x ≤ 3 * ε * u₀ x + 3 * (C₀ + (105 / 2) * L_wn) * ε +
        ε ^ 2 * (deriv (deriv F) x * ψ x) := fun x hx ↦ by
    obtain ⟨hψ0, hψ3, _⟩ := hψ_bd x hx
    obtain ⟨hw0, hw1⟩ := hwneg_bd x
    have hwp : wneg x * ψ x ≤ 3 := by
      calc wneg x * ψ x ≤ 1 * 3 := mul_le_mul hw1 hψ3 hψ0 zero_le_one
        _ = 3 := one_mul 3
    have hmul := mul_le_mul_of_nonneg_left (hpde_ineq x) (mul_nonneg hw0 hψ0)
    have hF_term : -ε ^ 2 * deriv (deriv F) x * ψ x ≤
        wneg x * ψ x * (ε ^ 2 * deriv (deriv z) x) := by
      have h1 : ε ^ 2 * (-deriv (deriv F) x) * ψ x ≤
          ε ^ 2 * (wneg x * deriv (deriv z) x) * ψ x :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hd2F_ge x) (sq_nonneg ε)) hψ0
      linarith [show wneg x * ψ x * (ε ^ 2 * deriv (deriv z) x) =
        ε ^ 2 * (wneg x * deriv (deriv z) x) * ψ x by ring]
    have hrhs1 : wneg x * ψ x * (ε * u₀ x) ≤ 3 * ε * u₀ x := by
      calc wneg x * ψ x * (ε * u₀ x)
          ≤ 3 * (ε * u₀ x) := mul_le_mul_of_nonneg_right hwp (mul_nonneg hε.le (hu₀_bd x).1.le)
        _ = 3 * ε * u₀ x := by ring
    have hrhs2 : wneg x * ψ x * ((C₀ + (105 / 2) * L_wn) * ε) ≤
        3 * (C₀ + (105 / 2) * L_wn) * ε := by
      calc wneg x * ψ x * ((C₀ + (105 / 2) * L_wn) * ε)
          ≤ 3 * ((C₀ + (105 / 2) * L_wn) * ε) := mul_le_mul_of_nonneg_right hwp (by positivity)
        _ = 3 * (C₀ + (105 / 2) * L_wn) * ε := by ring
    dsimp only [g]
    linarith [show wneg x * ψ x * (ε ^ 2 * deriv (deriv z) x +
        (entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn_minus x))) =
      wneg x * ψ x * (ε ^ 2 * deriv (deriv z) x) +
        wneg x * (entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn_minus x)) * ψ x by ring,
      show wneg x * ψ x * (ε * u₀ x + (C₀ + (105 / 2) * L_wn) * ε) =
        wneg x * ψ x * (ε * u₀ x) + wneg x * ψ x * ((C₀ + (105 / 2) * L_wn) * ε) by ring]
  have hab : -2 * R ≤ 2 * R := by linarith
  have hg_cont : Continuous g :=
    (hwneg_cont.mul ((continuous_entropyQTilde μ).comp hw_c2.continuous |>.sub
      ((continuous_entropyQTilde μ).comp hwnm_c2.continuous))).mul
      (contDiff_polyCutoff R).continuous
  have hFψ_cont : Continuous (fun x ↦ deriv (deriv F) x * ψ x) :=
    (contDiff_two_deriv2_cont hF_c2).mul (contDiff_polyCutoff R).continuous
  have hu₀_int_2R : IntervalIntegrable u₀ volume (-2 * R) (2 * R) :=
    hu₀_int.intervalIntegrable
  have hrhs_int : IntervalIntegrable
      (fun x ↦ 3 * ε * u₀ x + 3 * (C₀ + (105 / 2) * L_wn) * ε +
        ε ^ 2 * (deriv (deriv F) x * ψ x))
      volume (-2 * R) (2 * R) :=
    ((hu₀_int_2R.const_mul (3 * ε)).add intervalIntegrable_const).add
      ((hFψ_cont.intervalIntegrable (-2 * R) (2 * R)).const_mul (ε ^ 2))
  have hmono := intervalIntegral.integral_mono_on hab (hg_cont.intervalIntegrable _ _)
    hrhs_int hptwise
  rw [intervalIntegral.integral_add
      ((hu₀_int_2R.const_mul (3 * ε)).add intervalIntegrable_const)
      ((hFψ_cont.intervalIntegrable (-2 * R) (2 * R)).const_mul (ε ^ 2)),
    intervalIntegral.integral_add (hu₀_int_2R.const_mul (3 * ε)) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hmono
  have hu₀_2R_le : (∫ x in (-2 * R)..(2 * R), u₀ x) ≤ C₀ := by
    rw [intervalIntegral.integral_of_le hab]
    exact (setIntegral_le_integral hu₀_int
      (ae_of_all _ fun y ↦ (hu₀_bd y).1.le)).trans hu₀_int_le
  have hibp := integral_deriv2_mul_eq_integral_mul_deriv2 hF_c2 (contDiff_polyCutoff R) hab
    hψ_neg hψ_pos hdψ_neg hdψ_pos
  have hF_bd_int : (∫ x in (-2 * R)..(2 * R), F x * deriv (deriv ψ) x) ≤
      60 / R * (M₁ + B_wn + 2 * L_wn + 1) := by
    have h1 : ∀ x ∈ Icc (-2 * R) (2 * R),
        F x * deriv (deriv ψ) x ≤ (M₁ + B_wn + 2 * L_wn + 1) * (15 / R ^ 2) := fun x hx ↦ by
      obtain ⟨hF0, hF_le⟩ := (negMoll_bounds hε (z x)).1, (negMoll_bounds hε (z x)).2.1
      have hF_m : F x ≤ M₁ + B_wn + 2 * L_wn + 1 := by
        dsimp only [F]; linarith [hz_bd x]
      have hd2ψ : deriv (deriv ψ) x ≤ 15 / R ^ 2 := (abs_le.mp (hψ_bd x hx).2.2).2
      have hdd2_nn : 0 ≤ 15 / R ^ 2 := by positivity
      calc F x * deriv (deriv ψ) x
          ≤ F x * (15 / R ^ 2) := mul_le_mul_of_nonneg_left hd2ψ hF0
        _ ≤ (M₁ + B_wn + 2 * L_wn + 1) * (15 / R ^ 2) :=
            mul_le_mul_of_nonneg_right hF_m hdd2_nn
    have h2 := intervalIntegral.integral_mono_on (μ := volume) hab
      ((hF_c2.continuous.mul
        (contDiff_two_deriv2_cont (contDiff_polyCutoff R))).intervalIntegrable _ _)
      intervalIntegrable_const h1
    simp only [Pi.mul_apply] at h2
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    have hRne : R ≠ 0 := hR.ne'
    have hcalc : (2 * R - -2 * R) * ((M₁ + B_wn + 2 * L_wn + 1) * (15 / R ^ 2)) =
        60 / R * (M₁ + B_wn + 2 * L_wn + 1) := by field_simp [hRne]; ring
    linarith
  have hM_tot_nn : 0 ≤ M₁ + B_wn + 2 * L_wn + 1 := by
    have hF0_0 : 0 ≤ F 0 := (negMoll_bounds hε (z 0)).1
    have hF0_le : F 0 ≤ M₁ + B_wn + 2 * L_wn + 1 := by
      have := (negMoll_bounds hε (z 0)).2.1
      dsimp only [F]; linarith [hz_bd 0]
    linarith
  have hε_sq : ε ^ 2 ≤ ε := by
    calc ε ^ 2 = ε * ε := sq ε
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hε1 hε.le
      _ = ε := one_mul ε
  have hF_eps : ε ^ 2 * (∫ x in (-2 * R)..(2 * R), deriv (deriv F) x * ψ x) ≤
      60 / R * (M₁ + B_wn + 2 * L_wn + 1) * ε := by
    rw [hibp]
    calc ε ^ 2 * (∫ x in (-2 * R)..(2 * R), F x * deriv (deriv ψ) x)
        ≤ ε ^ 2 * (60 / R * (M₁ + B_wn + 2 * L_wn + 1)) :=
          mul_le_mul_of_nonneg_left hF_bd_int (sq_nonneg ε)
      _ ≤ ε * (60 / R * (M₁ + B_wn + 2 * L_wn + 1)) :=
          mul_le_mul_of_nonneg_right hε_sq (by positivity)
      _ = 60 / R * (M₁ + B_wn + 2 * L_wn + 1) * ε := by ring
  have hu₀_term : 3 * ε * (∫ x in (-2 * R)..(2 * R), u₀ x) ≤ 3 * C₀ * ε := by
    calc 3 * ε * (∫ x in (-2 * R)..(2 * R), u₀ x)
        ≤ 3 * ε * C₀ := mul_le_mul_of_nonneg_left hu₀_2R_le (by positivity)
      _ = 3 * C₀ * ε := by ring
  have hconst_term : 3 * (C₀ + (105 / 2) * L_wn) * ((2 * R - -2 * R) • ε) =
      12 * R * (C₀ + (105 / 2) * L_wn) * ε := by
    rw [smul_eq_mul]; ring
  exact hmono.trans (by linarith)

private lemma integral_entropyQTilde_sub_pos_le {ε μ C₀ R B_wn L_wn L M₁ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hμ : 0 < μ) (hC₀ : 0 < C₀) (hR : 0 < R)
    (hL_wn : 0 ≤ L_wn) (hL : L = Real.exp C₀ + μ) (hC₀_M₁ : C₀ ≤ M₁)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsClassicalFullSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀)
    (hM₁_lo : ∀ s ≥ 0, ∀ x, -M₁ ≤ fullLogV v s x)
    {wn_minus : ℝ → ℝ} (hwnm_c2 : ContDiff ℝ 2 wn_minus)
    (hwnm_bd : ∀ x, |wn_minus x| ≤ B_wn + 2 * L_wn)
    (hwnm_range : ∀ x,
      branchNegOf μ (Real.log (v₀ x)) - 2 * L_wn * ε ≤ wn_minus x ∧
        wn_minus x ≤ branchNegOf μ (Real.log (v₀ x)))
    (hd2wnm_bd : ∀ x, ε * |deriv (deriv wn_minus) x| ≤ (105 / 2) * L_wn)
    {t : ℝ} (ht_pos : 0 < t) :
    (1 / 2) * (∫ x in (-R)..R,
      |entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (Real.log (v₀ x))| *
        Set.indicator (Iic (branchNegOf μ (Real.log (v₀ x)))) (fun _ ↦ (1 : ℝ))
          (fullLogV v t x)) ≤
      (3 * C₀ + 12 * R * (C₀ + (105 / 2) * L_wn) +
        60 / R * (M₁ + B_wn + 2 * L_wn + 1) + 3 * R * L + 2 * R * L * L_wn) * ε := by
  have ht : 0 ≤ t := ht_pos.le
  have ⟨_, _, _, _, hv₀_c2, hu₀_bd, _, _, hv₀_pos, _, _, _, _, hw₀_bd⟩ := hAssump
  have hL_pos : 0 < L := by rw [hL]; positivity
  let ψ : ℝ → ℝ := polyCutoff R
  obtain ⟨_, _, _, _, hψ_ge1, hψ_bd⟩ := polyCutoff_properties hR
  let wn : ℝ → ℝ := fun x ↦ branchNegOf μ (Real.log (v₀ x))
  let z : ℝ → ℝ := fun x ↦ fullLogV v t x - wn_minus x
  let wneg : ℝ → ℝ := wnegFn ε z
  let g : ℝ → ℝ := fun x ↦
    wneg x * (entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn_minus x)) * ψ x
  have hg_int_le : (∫ x in (-2 * R)..(2 * R), g x) ≤
      (3 * C₀ + 12 * R * (C₀ + (105 / 2) * L_wn) +
        60 / R * (M₁ + B_wn + 2 * L_wn + 1)) * ε :=
    integral_moll_test_le hε hε1 hμ hC₀ hR hL_wn hC₀_M₁ h hAssump hM₁_lo hwnm_c2 hwnm_bd
      (fun x ↦ (hwnm_range x).2) hd2wnm_bd ht_pos
  have hw_c2 : ContDiff ℝ 2 (fullLogV v t) := h.contDiff_fullLogV_x hv₀_pos hv₀_c2 ht
  have hz_c2 : ContDiff ℝ 2 z := hw_c2.sub hwnm_c2
  have hw₀_le_all : ∀ x, Real.log (v₀ x) ≤ C₀ := fun x ↦
    (abs_le.mp (by
      linarith [hw₀_bd x, abs_nonneg (deriv (fun y ↦ Real.log (v₀ y)) x)] :
        |Real.log (v₀ x)| ≤ C₀)).2
  have hwn_le_C₀ : ∀ x, wn x ≤ C₀ := fun x ↦
    (branchNegOf_log_bound hμ hC₀ hv₀_pos hv₀_c2 hw₀_bd x).2
  have hwnm_le_log : ∀ x, wn_minus x ≤ Real.log μ := fun x ↦
    (hwnm_range x).2.trans (branchNegOf_le_log μ _)
  have hwnm_le_C₀ : ∀ x, wn_minus x ≤ C₀ := fun x ↦
    (hwnm_range x).2.trans (hwn_le_C₀ x)
  obtain ⟨hwneg_cont, hwneg_bd⟩ := wnegFn_props hε hz_c2.continuous
  have hg_cont : Continuous g :=
    (hwneg_cont.mul ((continuous_entropyQTilde μ).comp hw_c2.continuous |>.sub
      ((continuous_entropyQTilde μ).comp hwnm_c2.continuous))).mul
      (contDiff_polyCutoff R).continuous
  let gpos : ℝ → ℝ := fun x ↦ g x + (3 / 4) * L * ε
  have hgpos_nn : ∀ x ∈ Icc (-2 * R) (2 * R), 0 ≤ gpos x := fun x hx ↦ by
    obtain ⟨hψ0, hψ3, _⟩ := hψ_bd x hx
    obtain ⟨hw0, _⟩ := hwneg_bd x
    dsimp only [gpos, g]
    rcases le_or_gt (z x) 0 with hz_le | hz_gt
    · have hw_le_wnm : fullLogV v t x ≤ wn_minus x := sub_nonpos.mp hz_le
      have hQ_ge : 0 ≤ entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn_minus x) := by
        rw [sub_nonneg]
        exact (strictAntiOn_entropyQTilde hμ).antitoneOn
          (hw_le_wnm.trans (hwnm_le_log x)) (hwnm_le_log x) hw_le_wnm
      have hg_nn : 0 ≤
          wneg x * (entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn_minus x)) * ψ x :=
        mul_nonneg (mul_nonneg hw0 hQ_ge) hψ0
      positivity
    · have hw_hi : fullLogV v t x ≤ C₀ :=
        (h.1.fullLogV_le_branchPosOf hε hμ (fun y ↦ (hu₀_bd y).1.le) hv₀_pos ht x).1.trans
          (hw₀_le_all x)
      have hlip : |entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn_minus x)| ≤ L * z x := by
        have h1 := entropyQTilde_lipschitz_le hμ hw_hi (hwnm_le_C₀ x)
        rw [← hL] at h1
        dsimp only [z] at hz_gt ⊢
        rwa [abs_of_pos hz_gt] at h1
      have hwz : wneg x * z x ≤ ε / 4 := (negMoll_bounds hε (z x)).2.2.2 hz_gt |>.2
      have habs_g :
          |wneg x * (entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn_minus x)) * ψ x| ≤
            (3 / 4) * L * ε := by
        rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg hψ0]
        calc wneg x * |entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn_minus x)| * ψ x
            ≤ wneg x * (L * z x) * 3 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hlip hw0) hψ3 hψ0 (by positivity)
          _ = 3 * L * (wneg x * z x) := by ring
          _ ≤ 3 * L * (ε / 4) := mul_le_mul_of_nonneg_left hwz (by positivity)
          _ = (3 / 4) * L * ε := by ring
      linarith [(abs_le.mp habs_g).1]
  have hdom_R : ∀ x ∈ Icc (-R) R,
      (1 / 2) * (|entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (Real.log (v₀ x))| *
        Set.indicator (Iic (wn x)) (fun _ ↦ (1 : ℝ)) (fullLogV v t x)) ≤
        gpos x + L * L_wn * ε := fun x hx ↦ by
    have hx2 : x ∈ Icc (-2 * R) (2 * R) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hψ1 : 1 ≤ ψ x := hψ_ge1 x hx
    have hQ_eq : entropyQTilde μ (wn x) = entropyQTilde μ (Real.log (v₀ x)) :=
      entropyQTilde_branchNegOf hμ _
    have hQ_diff : |entropyQTilde μ (wn_minus x) - entropyQTilde μ (wn x)| ≤ 2 * L * L_wn * ε := by
      have h1 := entropyQTilde_lipschitz_le hμ (hwnm_le_C₀ x) (hwn_le_C₀ x)
      rw [← hL] at h1
      have habs : |wn_minus x - wn x| ≤ 2 * L_wn * ε := by
        rw [abs_le]
        constructor <;> linarith [(hwnm_range x).1, (hwnm_range x).2, mul_nonneg hL_wn hε.le]
      calc |entropyQTilde μ (wn_minus x) - entropyQTilde μ (wn x)|
          ≤ L * |wn_minus x - wn x| := h1
        _ ≤ L * (2 * L_wn * ε) := mul_le_mul_of_nonneg_left habs hL_pos.le
        _ = 2 * L * L_wn * ε := by ring
    by_cases hw_mem : fullLogV v t x ∈ Iic (wn x)
    · rw [Set.indicator_of_mem hw_mem, mul_one]
      have hQ_ge_wn : 0 ≤ entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn x) := by
        rw [sub_nonneg]
        exact (strictAntiOn_entropyQTilde hμ).antitoneOn
          (hw_mem.trans (branchNegOf_le_log μ _)) (branchNegOf_le_log μ _) hw_mem
      have habs_eq : |entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (Real.log (v₀ x))| =
          entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn x) := by
        rw [← hQ_eq, abs_of_nonneg hQ_ge_wn]
      rw [habs_eq]
      rcases le_or_gt (fullLogV v t x) (wn_minus x) with hw_le_m | hm_lt_w
      · have hz_le : z x ≤ 0 := sub_nonpos.mpr hw_le_m
        have hw_half : 1 / 2 ≤ wneg x := (negMoll_bounds hε (z x)).2.2.1 hz_le
        have hQ_ge_m : 0 ≤ entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn_minus x) := by
          rw [sub_nonneg]
          exact (strictAntiOn_entropyQTilde hμ).antitoneOn
            (hw_le_m.trans (hwnm_le_log x)) (hwnm_le_log x) hw_le_m
        dsimp only [gpos, g]
        have h1 : (1 / 2) * (entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn_minus x)) ≤
            wneg x * (entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn_minus x)) * ψ x := by
          calc (1 / 2) * (entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn_minus x))
              ≤ wneg x * (entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn_minus x)) :=
                mul_le_mul_of_nonneg_right hw_half hQ_ge_m
            _ = wneg x * (entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn_minus x)) * 1 :=
                (mul_one _).symm
            _ ≤ wneg x * (entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn_minus x)) * ψ x :=
                mul_le_mul_of_nonneg_left hψ1 (mul_nonneg (hwneg_bd x).1 hQ_ge_m)
        have h2 : entropyQTilde μ (wn_minus x) - entropyQTilde μ (wn x) ≤ 2 * L * L_wn * ε :=
          (abs_le.mp hQ_diff).2
        linarith [show 0 ≤ (3 / 4) * L * ε by positivity]
      · have hw_hi : fullLogV v t x ≤ C₀ := hw_mem.trans (hwn_le_C₀ x)
        have hlip : |entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn x)| ≤
            2 * L * L_wn * ε := by
          have h1 := entropyQTilde_lipschitz_le hμ hw_hi (hwn_le_C₀ x)
          rw [← hL] at h1
          have habs : |fullLogV v t x - wn x| ≤ 2 * L_wn * ε := by
            rw [abs_le]
            constructor <;> linarith [(hwnm_range x).1, (mem_Iic.mp hw_mem), mul_nonneg hL_wn hε.le]
          calc |entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn x)|
              ≤ L * |fullLogV v t x - wn x| := h1
            _ ≤ L * (2 * L_wn * ε) := mul_le_mul_of_nonneg_left habs hL_pos.le
            _ = 2 * L * L_wn * ε := by ring
        have hhalf : (1 / 2) * (entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn x)) ≤
            L * L_wn * ε := by
          linarith [(abs_le.mp hlip).2]
        linarith [hgpos_nn x hx2]
    · rw [Set.indicator_of_notMem hw_mem, mul_zero, mul_zero]
      linarith [hgpos_nn x hx2, show 0 ≤ L * L_wn * ε by positivity]
  have hint_R : IntervalIntegrable
      (fun x ↦ (1 / 2) * (|entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (Real.log (v₀ x))| *
        Set.indicator (Iic (wn x)) (fun _ ↦ (1 : ℝ)) (fullLogV v t x)))
      volume (-R) R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have hbase_int : IntegrableOn
        (fun x ↦ |entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (Real.log (v₀ x))|)
        (Ioc (-R) R) volume :=
      ((((continuous_entropyQTilde μ).comp hw_c2.continuous).sub
        ((continuous_entropyQTilde μ).comp
          (hv₀_c2.continuous.log fun y ↦ (hv₀_pos y).ne'))).abs).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    let indFn : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) *
      Set.indicator (Iic (wn x)) (fun _ ↦ (1 : ℝ)) (fullLogV v t x)
    have hind_meas : AEStronglyMeasurable indFn (volume.restrict (Ioc (-R) R)) := by
      have hm : Measurable indFn := by
        have heq : indFn = fun x ↦ (1 / 2 : ℝ) * if fullLogV v t x ≤ wn x then 1 else 0 := by
          funext x; simp [indFn, Set.indicator_apply]
        rw [heq]
        have hwn_meas : Measurable wn :=
          (continuous_branchNegOf μ |>.comp
            (hv₀_c2.continuous.log fun y ↦ (hv₀_pos y).ne')).measurable
        exact measurable_const.mul (Measurable.ite
          (measurableSet_le hw_c2.continuous.measurable hwn_meas)
          measurable_const measurable_const)
      exact hm.aestronglyMeasurable
    have hbdd := hbase_int.bdd_mul (c := (1 / 2 : ℝ)) hind_meas
      (ae_of_all _ fun x ↦ by
        dsimp only [indFn]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        by_cases hm : fullLogV v t x ∈ Iic (wn x)
        · rw [Set.indicator_of_mem hm]; norm_num
        · rw [Set.indicator_of_notMem hm]; norm_num)
    exact hbdd.congr (ae_of_all _ fun x ↦ by dsimp only [indFn]; ring)
  have hgpos_cont : Continuous gpos := hg_cont.add continuous_const
  let gpos1 : ℝ → ℝ := fun x ↦ gpos x + L * L_wn * ε
  have hgpos1_cont : Continuous gpos1 := hgpos_cont.add continuous_const
  have hstep1 := intervalIntegral.integral_mono_on (by linarith : -R ≤ R) hint_R
    (hgpos1_cont.intervalIntegrable (-R) R) hdom_R
  have hstep1_add : (∫ x in (-R)..R, gpos1 x) =
      (∫ x in (-R)..R, gpos x) + 2 * R * L * L_wn * ε := by
    dsimp only [gpos1]
    rw [intervalIntegral.integral_add (hgpos_cont.intervalIntegrable (-R) R)
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hstep2 : (∫ x in (-R)..R, gpos x) ≤ ∫ x in (-2 * R)..(2 * R), gpos x := by
    rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R),
      intervalIntegral.integral_of_le (by linarith : -2 * R ≤ 2 * R)]
    exact setIntegral_mono_set
      (hgpos_cont.integrableOn_Ioc (μ := volume))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hgpos_nn x ⟨hx.1.le, hx.2⟩)
      (Eventually.of_forall fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hgpos_int : (∫ x in (-2 * R)..(2 * R), gpos x) =
      (∫ x in (-2 * R)..(2 * R), g x) + 3 * R * L * ε := by
    dsimp only [gpos]
    rw [intervalIntegral.integral_add (hg_cont.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_const_mul] at hstep1
  linarith

/-- Entropy dissipation estimate (`\label{lm:wbd}`, `\eqref{boundweps1}`): for every $R > 0$,
$\int_{-R}^R |\widetilde{Q}_\mu(w_\varepsilon(t, x)) - \widetilde{Q}_\mu(w_\varepsilon^0(x))|
\mathbf{1}_{\{w_\varepsilon \le w_{-,\varepsilon}^0\}}\,dx \le C_R \varepsilon$ uniformly for
all $t \ge 0$ and $0 < \varepsilon \le 1$. -/
theorem integral_entropyQTilde_sub_le {μ C₀ R : ℝ} (hμ : 0 < μ) (hC₀ : 0 < C₀) (hR : 0 < R) :
    ∃ CR > 0, ∀ {ε : ℝ}, ε ≤ 1 → ∀ {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ},
      IsClassicalFullSol ε μ u₀ v₀ u v → IsFullInitAssump ε μ C₀ u₀ v₀ →
      ∀ t ≥ 0,
        (∫ x in (-R)..R,
          |entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (Real.log (v₀ x))| *
            Set.indicator (Iic (branchNegOf μ (Real.log (v₀ x)))) (fun _ ↦ (1 : ℝ))
              (fullLogV v t x)) ≤ CR * ε := by
  let B_wn : ℝ := max C₀ ((Real.exp C₀ + μ * C₀) / μ)
  let L_wn : ℝ := branchNegLip μ C₀
  let L : ℝ := Real.exp C₀ + μ
  let B₀ : ℝ := Real.exp C₀ + μ * C₀ + 2 * C₀
  let M₁ : ℝ := max C₀ ((B₀ + 1) / μ)
  have hL_wn_pos : 0 < L_wn := branchNegLip_pos μ C₀
  have hL_pos : 0 < L := by positivity
  have hC₀_M₁ : C₀ ≤ M₁ := le_max_left _ _
  let CR : ℝ := 2 * (3 * C₀ + 12 * R * (C₀ + (105 / 2) * L_wn) +
    60 / R * (M₁ + B_wn + 2 * L_wn + 1) + 3 * R * L + 2 * R * L * L_wn) + 1
  refine ⟨CR, by positivity, fun {ε} hε1 {u₀ v₀ u v} h hAssump t ht ↦ ?_⟩
  have ⟨hε, _, _, _, hv₀_c2, _, _, _, hv₀_pos, _, _, _, _, hw₀_bd⟩ := hAssump
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hzero : ∀ x,
        |entropyQTilde μ (fullLogV v 0 x) - entropyQTilde μ (Real.log (v₀ x))| *
          Set.indicator (Iic (branchNegOf μ (Real.log (v₀ x)))) (fun _ ↦ (1 : ℝ))
            (fullLogV v 0 x) = 0 := fun x ↦ by
      simp [fullLogV_def, h.1.v_zero x]
    simp only [hzero, intervalIntegral.integral_zero]
    positivity
  obtain ⟨hwnm_c2, _, hwnm_bd, hwnm_range, hd2wnm_bd⟩ :=
    branchNegMoll_properties hε hε1 hμ hC₀ hv₀_pos hv₀_c2 hw₀_bd
  have hM₁_lo : ∀ s ≥ 0, ∀ x, -M₁ ≤ fullLogV v s x := fun s hs x ↦
    (h.fullLogV_lower_bound hε1 hAssump s hs x).1
  have hhalf := integral_entropyQTilde_sub_pos_le hε hε1 hμ hC₀ hR hL_wn_pos.le rfl hC₀_M₁
    h hAssump hM₁_lo hwnm_c2 hwnm_bd hwnm_range hd2wnm_bd ht_pos
  have hdouble : (∫ x in (-R)..R,
      |entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (Real.log (v₀ x))| *
        Set.indicator (Iic (branchNegOf μ (Real.log (v₀ x)))) (fun _ ↦ (1 : ℝ))
          (fullLogV v t x)) ≤
      2 * (3 * C₀ + 12 * R * (C₀ + (105 / 2) * L_wn) +
        60 / R * (M₁ + B_wn + 2 * L_wn + 1) + 3 * R * L + 2 * R * L * L_wn) * ε := by
    linarith
  have hCR_eq : CR * ε =
      2 * (3 * C₀ + 12 * R * (C₀ + (105 / 2) * L_wn) +
        60 / R * (M₁ + B_wn + 2 * L_wn + 1) + 3 * R * L + 2 * R * L * L_wn) * ε + ε := by
    dsimp only [CR]; ring
  linarith [hε.le]

/-- Uniform time-integral bound (`\eqref{est:utimeint}`):
$\sup_{x \in \mathbb{R}} \int_0^T u_\varepsilon(t, x)\,dt \le C_0 + M_1$. -/
theorem IsClassicalFullSol.integral_u_time_le {ε μ C₀ : ℝ} (hε1 : ε ≤ 1)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsClassicalFullSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    (∫ t in (0 : ℝ)..T, u t x) ≤ C₀ + max C₀ ((Real.exp C₀ + μ * C₀ + 2 * C₀ + 1) / μ) := by
  have hw_lo := (h.fullLogV_lower_bound hε1 hAssump T hT x).1
  obtain ⟨_, _, _, _, _, _, _, _, hv₀_pos, _, _, _, _, hw₀_bd⟩ := hAssump
  have hw_eq := h.1.fullLogV_eq_sub_integral hv₀_pos hT x
  have hw₀_le : Real.log (v₀ x) ≤ C₀ := by
    have h1 := (abs_le.mp (by
      linarith [hw₀_bd x, abs_nonneg (deriv (fun y ↦ Real.log (v₀ y)) x)] :
        |Real.log (v₀ x)| ≤ C₀)).2
    exact h1
  linarith

private lemma polyCutoff_shifted_properties {R : ℝ} (hR : 0 < R) (x₀ : ℝ) :
    let ψ : ℝ → ℝ := fun x ↦ polyCutoff R (x - x₀)
    ContDiff ℝ 2 ψ ∧
      ψ (x₀ - 2 * R) = 0 ∧ ψ (x₀ + 2 * R) = 0 ∧
      deriv ψ (x₀ - 2 * R) = 0 ∧ deriv ψ (x₀ + 2 * R) = 0 ∧
      (∀ x ∈ Icc (x₀ - R) (x₀ + R), 1 ≤ ψ x) ∧
      (∀ x ∈ Icc (x₀ - 2 * R) (x₀ + 2 * R),
        0 ≤ ψ x ∧ ψ x ≤ 3 ∧ |deriv (deriv ψ) x| ≤ 15 / R ^ 2) := by
  intro ψ
  obtain ⟨hψ0_neg, hψ0_pos, hdψ0_neg, hdψ0_pos, hψ0_ge1, hψ0_bd⟩ := polyCutoff_properties hR
  have hψ_c2 : ContDiff ℝ 2 ψ := (contDiff_polyCutoff R).comp (contDiff_id.sub contDiff_const)
  have hdψ_eq : ∀ x, deriv ψ x = deriv (polyCutoff R) (x - x₀) := fun x ↦ by
    have h1 := ((contDiff_polyCutoff R).differentiable (by norm_num) (x - x₀)).hasDerivAt.comp x
      ((hasDerivAt_id x).sub_const x₀)
    simpa [ψ, Function.comp_def] using h1.deriv
  have hd2ψ_eq : ∀ x, deriv (deriv ψ) x = deriv (deriv (polyCutoff R)) (x - x₀) := fun x ↦ by
    have hfn : deriv ψ = fun y ↦ deriv (polyCutoff R) (y - x₀) := funext hdψ_eq
    rw [hfn]
    have h1 := ((contDiff_two_deriv1 (contDiff_polyCutoff R)).differentiable
      one_ne_zero (x - x₀)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const x₀)
    simpa [Function.comp_def] using h1.deriv
  refine ⟨hψ_c2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [ψ]; rw [show x₀ - 2 * R - x₀ = -2 * R by ring]; exact hψ0_neg
  · dsimp only [ψ]; rw [show x₀ + 2 * R - x₀ = 2 * R by ring]; exact hψ0_pos
  · rw [hdψ_eq, show x₀ - 2 * R - x₀ = -2 * R by ring]; exact hdψ0_neg
  · rw [hdψ_eq, show x₀ + 2 * R - x₀ = 2 * R by ring]; exact hdψ0_pos
  · intro x hx
    exact hψ0_ge1 (x - x₀) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx
    simpa [ψ, hd2ψ_eq x] using hψ0_bd (x - x₀) ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma integral_u_le_shifted_polyCutoff {ε μ : ℝ} (hε : 0 < ε) {u₀ v₀ : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (h : IsClassicalFullSol ε μ u₀ v₀ u v) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    {T R : ℝ} (hT : 0 ≤ T) (hR : 0 < R) (x₀ : ℝ) :
    (∫ x in (x₀ - R)..(x₀ + R), u T x) ≤
      ∫ x in (x₀ - 2 * R)..(x₀ + 2 * R), u T x * polyCutoff R (x - x₀) := by
  obtain ⟨hψ_c2, _, _, _, _, hψ_ge1, hψ_bd⟩ := polyCutoff_shifted_properties hR x₀
  have h1 := intervalIntegral.integral_mono_on (μ := volume) (by linarith : x₀ - R ≤ x₀ + R)
    ((h.2.1 T hT).continuous.intervalIntegrable (x₀ - R) (x₀ + R))
    (((h.2.1 T hT).continuous.mul hψ_c2.continuous).intervalIntegrable (x₀ - R) (x₀ + R))
    fun x hx ↦ by
      have hu_nn := h.1.nonneg_u hε hu₀_nn T hT x
      dsimp only [Pi.mul_apply]
      nlinarith [hψ_ge1 x hx]
  have h2 : (∫ x in (x₀ - R)..(x₀ + R), u T x * polyCutoff R (x - x₀)) ≤
      ∫ x in (x₀ - 2 * R)..(x₀ + 2 * R), u T x * polyCutoff R (x - x₀) := by
    rw [intervalIntegral.integral_of_le (by linarith : x₀ - R ≤ x₀ + R),
      intervalIntegral.integral_of_le (by linarith : x₀ - 2 * R ≤ x₀ + 2 * R)]
    exact setIntegral_mono_set
      (((h.2.1 T hT).continuous.mul hψ_c2.continuous).integrableOn_Ioc (μ := volume))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ mul_nonneg
        (h.1.nonneg_u hε hu₀_nn T hT x) (hψ_bd x ⟨hx.1.le, hx.2⟩).1)
      (Eventually.of_forall fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  exact h1.trans h2

private lemma integral_u_time_deriv2_mul_cutoff_le {ε μ C₀ : ℝ} (hε : 0 < ε)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsClassicalFullSol ε μ u₀ v₀ u v)
    (hu₀_nn : ∀ x, 0 ≤ u₀ x) {T R M₁ : ℝ} (hT : 0 ≤ T) (hR : 0 < R)
    (hu_t_le_all : ∀ x, (∫ s in (0 : ℝ)..T, u s x) ≤ C₀ + M₁) (x₀ : ℝ) :
    (∫ x in (x₀ - 2 * R)..(x₀ + 2 * R),
      (∫ s in (0 : ℝ)..T, deriv (deriv (u s)) x) * polyCutoff R (x - x₀)) ≤
      60 * (C₀ + M₁) / R := by
  let ψ : ℝ → ℝ := fun x ↦ polyCutoff R (x - x₀)
  obtain ⟨hψ_c2, hψ_neg, hψ_pos, hdψ_neg, hdψ_pos, _, hψ_bd⟩ :=
    polyCutoff_shifted_properties hR x₀
  have hab : x₀ - 2 * R ≤ x₀ + 2 * R := by linarith
  obtain ⟨M, hM0, hM⟩ := h.2.2.2.2.2.1 (T + 1) (by linarith)
  have hint_rpow : IntervalIntegrable (fun s : ℝ ↦ M * (s ^ (-1 / 2 : ℝ) + 1)) volume 0 T :=
    ((intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < -1 / 2)).add intervalIntegrable_const).const_mul M
  have hswap1 :
      (∫ x in (x₀ - 2 * R)..(x₀ + 2 * R), (∫ s in (0 : ℝ)..T, deriv (deriv (u s)) x) * ψ x) =
        ∫ s in (0 : ℝ)..T, ∫ x in (x₀ - 2 * R)..(x₀ + 2 * R), deriv (deriv (u s)) x * ψ x := by
    simp_rw [← intervalIntegral.integral_mul_const,
      intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hab]
    refine MeasureTheory.integral_integral_swap ?_
    have hdom : Integrable (fun p : ℝ × ℝ ↦ (3 : ℝ) * (M * (p.2 ^ (-1 / 2 : ℝ) + 1)))
        ((volume.restrict (Ioc (x₀ - 2 * R) (x₀ + 2 * R))).prod
          (volume.restrict (Ioc 0 T))) := by
      have h3 : Integrable (fun _ : ℝ ↦ (3 : ℝ))
          (volume.restrict (Ioc (x₀ - 2 * R) (x₀ + 2 * R))) :=
        (continuous_const.integrableOn_Ioc).integrable
      have hM_int : Integrable (fun s : ℝ ↦ M * (s ^ (-1 / 2 : ℝ) + 1))
          (volume.restrict (Ioc 0 T)) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hint_rpow).integrable
      exact h3.mul_prod hM_int
    have hcont2 : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (u p.2)) p.1 * ψ p.1)
        (Ioc (x₀ - 2 * R) (x₀ + 2 * R) ×ˢ Ioc 0 T) :=
      (h.2.2.2.2.1.comp continuous_swap.continuousOn
        (s := Ioc (x₀ - 2 * R) (x₀ + 2 * R) ×ˢ Ioc 0 T)
        fun p hp ↦ ⟨hp.2.1, mem_univ p.1⟩).mul
        (hψ_c2.continuous.comp continuous_fst).continuousOn
    refine hdom.mono' ?_ ?_
    · rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hcont2.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc)
    · rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦ ?_
      obtain ⟨hψ0, hψ3, _⟩ := hψ_bd p.1 (Ioc_subset_Icc_self hp.1)
      have hd2 := (hM p.2 ⟨hp.2.1, hp.2.2.trans (by linarith)⟩ p.1).2.1
      have hM_nn : 0 ≤ M * (p.2 ^ (-1 / 2 : ℝ) + 1) :=
        mul_nonneg hM0 (add_nonneg (Real.rpow_nonneg hp.2.1.le _) zero_le_one)
      rw [Real.norm_eq_abs, Function.uncurry_apply_pair, abs_mul, abs_of_nonneg hψ0]
      calc |deriv (deriv (u p.2)) p.1| * ψ p.1
          ≤ (M * (p.2 ^ (-1 / 2 : ℝ) + 1)) * 3 := mul_le_mul hd2 hψ3 hψ0 hM_nn
        _ = 3 * (M * (p.2 ^ (-1 / 2 : ℝ) + 1)) := by ring
  have hibp_s : ∀ s ∈ uIcc (0 : ℝ) T,
      (∫ x in (x₀ - 2 * R)..(x₀ + 2 * R), deriv (deriv (u s)) x * ψ x) =
        ∫ x in (x₀ - 2 * R)..(x₀ + 2 * R), u s x * deriv (deriv ψ) x := fun s hs ↦ by
    rw [uIcc_of_le hT] at hs
    exact integral_deriv2_mul_eq_integral_mul_deriv2 (h.2.1 s hs.1) hψ_c2 hab
      hψ_neg hψ_pos hdψ_neg hdψ_pos
  have hswap2 :
      (∫ s in (0 : ℝ)..T, ∫ x in (x₀ - 2 * R)..(x₀ + 2 * R), u s x * deriv (deriv ψ) x) =
        ∫ x in (x₀ - 2 * R)..(x₀ + 2 * R), (∫ s in (0 : ℝ)..T, u s x) * deriv (deriv ψ) x := by
    simp_rw [← intervalIntegral.integral_mul_const,
      intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hab]
    refine (MeasureTheory.integral_integral_swap ?_).symm
    rw [Measure.prod_restrict]
    have hcont2 : ContinuousOn (fun p : ℝ × ℝ ↦ u p.2 p.1 * deriv (deriv ψ) p.1)
        (Icc (x₀ - 2 * R) (x₀ + 2 * R) ×ˢ Icc 0 T) :=
      ((h.1.continuousOn_u.comp continuous_swap.continuousOn
        (s := Icc (x₀ - 2 * R) (x₀ + 2 * R) ×ˢ Icc 0 T)
        fun p hp ↦ ⟨hp.2.1, mem_univ p.1⟩)).mul
        ((contDiff_two_deriv2_cont hψ_c2).comp continuous_fst).continuousOn
    exact (hcont2.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [hswap1, intervalIntegral.integral_congr hibp_s, hswap2]
  have h1 : ∀ x ∈ Icc (x₀ - 2 * R) (x₀ + 2 * R),
      (∫ s in (0 : ℝ)..T, u s x) * deriv (deriv ψ) x ≤ (C₀ + M₁) * (15 / R ^ 2) := fun x hx ↦ by
    have hu_t_nn : 0 ≤ ∫ s in (0 : ℝ)..T, u s x :=
      intervalIntegral.integral_nonneg hT fun s hs ↦
        h.1.nonneg_u hε hu₀_nn s hs.1 x
    have hu_t_le := hu_t_le_all x
    have hd2ψ : deriv (deriv ψ) x ≤ 15 / R ^ 2 := (abs_le.mp (hψ_bd x hx).2.2).2
    have hdd2_nn : 0 ≤ 15 / R ^ 2 := by positivity
    nlinarith
  have hu_t_cont : Continuous (fun x ↦ ∫ s in (0 : ℝ)..T, u s x) := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    obtain ⟨M', hM'⟩ := h.1.exists_bound (by linarith : 0 < T + 1)
    exact intervalIntegral.continuousAt_of_dominated_interval
      (F := fun y s ↦ u s y)
      (Eventually.of_forall fun y ↦ by
        rw [Set.uIoc_of_le hT]
        exact ((h.1.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
          (s := Icc 0 T) fun s hs ↦ ⟨hs.1, mem_univ y⟩).aestronglyMeasurable
            measurableSet_Icc).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      (Eventually.of_forall fun y ↦ ae_of_all _ fun s hs ↦ by
        rw [Set.uIoc_of_le hT] at hs
        rw [Real.norm_eq_abs]
        exact (hM' s ⟨hs.1.le, hs.2.trans (by linarith)⟩ y).1)
      intervalIntegrable_const
      (ae_of_all _ fun s hs ↦ by
        rw [Set.uIoc_of_le hT] at hs
        exact (h.2.1 s hs.1.le).continuous.continuousAt)
  have h2 := intervalIntegral.integral_mono_on (μ := volume) hab
    ((hu_t_cont.mul (contDiff_two_deriv2_cont hψ_c2)).intervalIntegrable _ _)
    intervalIntegrable_const h1
  simp only [Pi.mul_apply] at h2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  have hRne : R ≠ 0 := hR.ne'
  have hcalc : ((x₀ + 2 * R) - (x₀ - 2 * R)) * ((C₀ + M₁) * (15 / R ^ 2)) =
      60 * (C₀ + M₁) / R := by
    field_simp [hRne]; ring
  exact h2.trans_eq hcalc

private lemma eps_u_pointwise_le {ε μ C₀ : ℝ} (hε : 0 < ε)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsClassicalFullSol ε μ u₀ v₀ u v)
    (hu₀_bd : ∀ x, 0 < u₀ x ∧ ε * u₀ x ≤ C₀) (hv₀_pos : ∀ x, 0 < v₀ x)
    (hw₀_abs : ∀ x, |Real.log (v₀ x)| ≤ C₀)
    {T M M₁ : ℝ} (hT : 0 ≤ T)
    (hw_lo_all : ∀ s ≥ 0, ∀ x, Real.exp (-M₁) ≤ v s x)
    (hM : ∀ s ∈ Ioc 0 (T + 1), ∀ x,
      |deriv (u s) x| ≤ M ∧
      |deriv (deriv (u s)) x| ≤ M * (s ^ (-1 / 2 : ℝ) + 1) ∧
      |deriv (fun r ↦ u r x) s| ≤ M * (s ^ (-1 / 2 : ℝ) + 1))
    (hint_rpow : IntervalIntegrable (fun s : ℝ ↦ M * (s ^ (-1 / 2 : ℝ) + 1)) volume 0 T)
    (x : ℝ) :
    ε * u T x ≤ ε * u₀ x +
      Real.exp (M₁ + C₀) * max (v₀ x - μ) 0 +
      ε ^ 2 * (∫ s in (0 : ℝ)..T, deriv (deriv (u s)) x) := by
  have huc : ContinuousOn (fun s ↦ u s x) (Icc 0 T) :=
    h.1.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
      (s := Icc 0 T) fun s hs ↦ ⟨hs.1, mem_univ x⟩
  have hvc : ContinuousOn (fun s ↦ v s x) (Icc 0 T) :=
    h.1.continuousOn_v.comp (continuous_id.prodMk continuous_const).continuousOn
      (s := Icc 0 T) fun s hs ↦ ⟨hs.1, mem_univ x⟩
  have hdt_uc : ContinuousOn (fun s ↦ deriv (fun r ↦ u r x) s) (Ioc 0 T) :=
    h.2.2.1.comp (continuous_id.prodMk continuous_const).continuousOn
      (s := Ioc 0 T) fun s hs ↦ ⟨hs.1, mem_univ x⟩
  have hdt_int : IntervalIntegrable (fun s ↦ deriv (fun r ↦ u r x) s) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hint_rpow).mono'
      (hdt_uc.aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (hM s ⟨hs.1, hs.2.trans (by linarith)⟩ x).2.2
  have hftc_u : (∫ s in (0 : ℝ)..T, deriv (fun r ↦ u r x) s) = u T x - u₀ x := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT huc
      (fun s hs ↦ (h.1.differentiableAt_u_t hs.1 x).hasDerivAt) hdt_int
    rwa [h.1.u_zero x] at h1
  have hftc_v : (∫ s in (0 : ℝ)..T, -(u s x * v s x)) = v T x - v₀ x := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hvc
      (fun s hs ↦ by
        have hd := (h.1.differentiableAt_v_t hs.1 x).hasDerivAt
        rwa [h.1.v_ode hs.1 x] at hd)
      ((huc.mul hvc).neg.intervalIntegrable_of_Icc hT)
    rwa [h.1.v_zero x] at h1
  have hpde_int : ε ^ 2 * (∫ s in (0 : ℝ)..T, deriv (deriv (u s)) x) =
      ε * (u T x - u₀ x) - (∫ s in (0 : ℝ)..T, u s x * (v s x - μ)) := by
    have heq : ∀ᵐ s ∂volume, s ∈ Ι (0 : ℝ) T →
        ε ^ 2 * deriv (deriv (u s)) x =
          ε * deriv (fun r ↦ u r x) s - u s x * (v s x - μ) :=
      ae_of_all _ fun s hs ↦ by
        rw [uIoc_of_le hT] at hs
        have hp := h.1.u_pde hs.1 x
        have hmul : ε ^ 2 * deriv (deriv (u s)) x = ε * (ε * deriv (deriv (u s)) x) := by ring
        have h1 : ε * (ε⁻¹ * u s x * (v s x - μ)) = u s x * (v s x - μ) := by
          field_simp [hε.ne']
        have hp' : ε * deriv (fun r ↦ u r x) s - ε * (ε * deriv (deriv (u s)) x) =
            ε * (ε⁻¹ * u s x * (v s x - μ)) := by
          simpa [mul_sub] using congr_arg (fun z ↦ ε * z) hp
        have h_sub : ε ^ 2 * deriv (deriv (u s)) x -
            (ε * deriv (fun r' ↦ u r' x) s - u s x * (v s x - μ)) = 0 := by
          linear_combination -hp' + hmul - h1
        exact sub_eq_zero.mp h_sub
    have hint1 : IntervalIntegrable (fun s ↦ ε * deriv (fun r ↦ u r x) s) volume 0 T :=
      hdt_int.const_mul ε
    have hint2 : IntervalIntegrable (fun s ↦ u s x * (v s x - μ)) volume 0 T :=
      (huc.mul (hvc.sub continuousOn_const)).intervalIntegrable_of_Icc hT
    have hcongr := intervalIntegral.integral_congr_ae heq
    rw [← intervalIntegral.integral_const_mul, hcongr, intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul, hftc_u]
  have hreac_le : (∫ s in (0 : ℝ)..T, u s x * (v s x - μ)) ≤
      Real.exp (M₁ + C₀) * max (v₀ x - μ) 0 := by
    rcases le_or_gt (v₀ x) μ with hv₀_le | hv₀_gt
    · have hnonpos : ∀ s ∈ Icc (0 : ℝ) T, u s x * (v s x - μ) ≤ 0 := fun s hs ↦ by
        have hu_nn := h.1.nonneg_u hε (fun y ↦ (hu₀_bd y).1.le) s hs.1 x
        have hv_le := h.1.v_le_v_zero hε (fun y ↦ (hu₀_bd y).1.le)
          (fun y ↦ (hv₀_pos y).le) s hs.1 x
        exact mul_nonpos_of_nonneg_of_nonpos hu_nn (by linarith)
      have hint_le : (∫ s in (0 : ℝ)..T, u s x * (v s x - μ)) ≤ 0 := by
        have h1 := intervalIntegral.integral_mono_on (μ := volume) hT
          ((huc.mul (hvc.sub continuousOn_const)).intervalIntegrable_of_Icc hT)
          intervalIntegrable_const hnonpos
        rwa [intervalIntegral.integral_zero] at h1
      have hexp_nn : 0 ≤ Real.exp (M₁ + C₀) * max (v₀ x - μ) 0 := by positivity
      linarith
    · have hdom : ∀ s ∈ Icc (0 : ℝ) T,
          u s x * (v s x - μ) ≤ Real.exp M₁ * (v₀ x - μ) * (u s x * v s x) := fun s hs ↦ by
        have hu_nn := h.1.nonneg_u hε (fun y ↦ (hu₀_bd y).1.le) s hs.1 x
        have hv_le := h.1.v_le_v_zero hε (fun y ↦ (hu₀_bd y).1.le)
          (fun y ↦ (hv₀_pos y).le) s hs.1 x
        have hv_lo : Real.exp (-M₁) ≤ v s x := hw_lo_all s hs.1 x
        have hu_le : u s x ≤ Real.exp M₁ * (u s x * v s x) := by
          have h1 : Real.exp (-M₁) * u s x ≤ u s x * v s x := by nlinarith
          calc u s x = Real.exp M₁ * (Real.exp (-M₁) * u s x) := by
                rw [Real.exp_neg]; field_simp
            _ ≤ Real.exp M₁ * (u s x * v s x) :=
                mul_le_mul_of_nonneg_left h1 (Real.exp_pos M₁).le
        have hsub_le : v s x - μ ≤ v₀ x - μ := by linarith
        calc u s x * (v s x - μ)
            ≤ u s x * (v₀ x - μ) := mul_le_mul_of_nonneg_left hsub_le hu_nn
          _ ≤ (Real.exp M₁ * (u s x * v s x)) * (v₀ x - μ) :=
              mul_le_mul_of_nonneg_right hu_le (by linarith)
          _ = Real.exp M₁ * (v₀ x - μ) * (u s x * v s x) := by ring
      have hint_lhs2 : IntervalIntegrable (fun s ↦ u s x * (v s x - μ)) volume 0 T :=
        (huc.mul (hvc.sub continuousOn_const)).intervalIntegrable_of_Icc hT
      have hint_rhs2 : IntervalIntegrable
          (fun s ↦ Real.exp M₁ * (v₀ x - μ) * (u s x * v s x)) volume 0 T :=
        ((huc.mul hvc).const_mul (Real.exp M₁ * (v₀ x - μ))).intervalIntegrable_of_Icc hT
      have hmono := intervalIntegral.integral_mono_on hT hint_lhs2 hint_rhs2 hdom
      rw [intervalIntegral.integral_const_mul] at hmono
      have huv_eq : (∫ s in (0 : ℝ)..T, u s x * v s x) = v₀ x - v T x := by
        have h1 : (∫ s in (0 : ℝ)..T, -(u s x * v s x)) = -(∫ s in (0 : ℝ)..T, u s x * v s x) :=
          intervalIntegral.integral_neg
        linarith
      rw [huv_eq] at hmono
      have hv₀_le : v₀ x ≤ Real.exp C₀ := by
        rw [← Real.exp_log (hv₀_pos x)]
        exact Real.exp_le_exp.mpr (abs_le.mp (hw₀_abs x)).2
      have hvT_nn : 0 ≤ v T x := (h.1.v_pos hv₀_pos T hT x).le
      have hmax : max (v₀ x - μ) 0 = v₀ x - μ := max_eq_left (by linarith)
      rw [hmax, Real.exp_add]
      calc (∫ s in (0 : ℝ)..T, u s x * (v s x - μ))
          ≤ Real.exp M₁ * (v₀ x - μ) * (v₀ x - v T x) := hmono
        _ ≤ Real.exp M₁ * (v₀ x - μ) * Real.exp C₀ :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = Real.exp M₁ * Real.exp C₀ * (v₀ x - μ) := by ring
  linarith

private lemma eps_integral_u_polyCutoff_le {ε μ C₀ : ℝ} (hε1 : ε ≤ 1)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsClassicalFullSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {T R : ℝ} (hT : 0 ≤ T) (hR : 0 < R)
    (x₀ : ℝ) :
    let B₀ : ℝ := Real.exp C₀ + μ * C₀ + 2 * C₀
    let M₁ : ℝ := max C₀ ((B₀ + 1) / μ)
    ε * (∫ x in (x₀ - 2 * R)..(x₀ + 2 * R), u T x * polyCutoff R (x - x₀)) ≤
      3 * C₀ * ε +
        3 * Real.exp (M₁ + C₀) * (∫ x in (x₀ - 2 * R)..(x₀ + 2 * R), max (v₀ x - μ) 0) +
        60 * (C₀ + M₁) * ε ^ 2 / R := by
  intro B₀ M₁
  have hw_lo_all := fun s hs x ↦ (h.fullLogV_lower_bound hε1 hAssump s hs x).2
  have hu_t_le_all := fun x ↦ h.integral_u_time_le hε1 hAssump hT x
  obtain ⟨hε, hμ, hC₀, _, hv₀_c2, hu₀_bd, hu₀_int, hu₀_int_le,
    hv₀_pos, _, _, _, _, hw₀_bd⟩ := hAssump
  have hM₁_nn : 0 ≤ M₁ := hC₀.le.trans (le_max_left _ _)
  let ψ : ℝ → ℝ := fun x ↦ polyCutoff R (x - x₀)
  obtain ⟨hψ_c2, _, _, _, _, _, hψ_bd⟩ := polyCutoff_shifted_properties hR x₀
  have hab : x₀ - 2 * R ≤ x₀ + 2 * R := by linarith
  have hw₀_abs : ∀ x, |Real.log (v₀ x)| ≤ C₀ := fun x ↦ by
    linarith [hw₀_bd x, abs_nonneg (deriv (fun y ↦ Real.log (v₀ y)) x)]
  obtain ⟨M, _, hM⟩ := h.2.2.2.2.2.1 (T + 1) (by linarith)
  have hint_rpow : IntervalIntegrable (fun s : ℝ ↦ M * (s ^ (-1 / 2 : ℝ) + 1)) volume 0 T :=
    ((intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < -1 / 2)).add intervalIntegrable_const).const_mul M
  have hptwise := eps_u_pointwise_le hε h hu₀_bd hv₀_pos hw₀_abs hT
    hw_lo_all hM hint_rpow
  have hd2_int_cont : Continuous (fun x ↦ ∫ s in (0 : ℝ)..T, deriv (deriv (u s)) x) := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    exact intervalIntegral.continuousAt_of_dominated_interval
      (F := fun y s ↦ deriv (deriv (u s)) y)
      (bound := fun s ↦ M * (s ^ (-1 / 2 : ℝ) + 1))
      (Eventually.of_forall fun y ↦ by
        rw [Set.uIoc_of_le hT]
        exact (h.2.2.2.2.1.comp (continuous_id.prodMk continuous_const).continuousOn
          (s := Ioc 0 T) fun s hs ↦ ⟨hs.1, mem_univ y⟩).aestronglyMeasurable
            measurableSet_Ioc)
      (Eventually.of_forall fun y ↦ ae_of_all _ fun s hs ↦ by
        rw [Set.uIoc_of_le hT] at hs
        rw [Real.norm_eq_abs]
        exact (hM s ⟨hs.1, hs.2.trans (by linarith)⟩ y).2.1)
      hint_rpow
      (ae_of_all _ fun s hs ↦ by
        rw [Set.uIoc_of_le hT] at hs
        exact (contDiff_two_deriv2_cont (h.2.1 s hs.1.le)).continuousAt)
  have hmul_ψ : ∀ x ∈ Icc (x₀ - 2 * R) (x₀ + 2 * R),
      ε * (u T x * ψ x) ≤ 3 * ε * u₀ x +
        3 * Real.exp (M₁ + C₀) * max (v₀ x - μ) 0 +
        ε ^ 2 * ((∫ s in (0 : ℝ)..T, deriv (deriv (u s)) x) * ψ x) := fun x hx ↦ by
    obtain ⟨hψ0, hψ3, _⟩ := hψ_bd x hx
    have h1 := mul_le_mul_of_nonneg_right (hptwise x) hψ0
    have h2 : ε * u₀ x * ψ x ≤ 3 * ε * u₀ x := by
      have : 0 ≤ ε * u₀ x := mul_nonneg hε.le (hu₀_bd x).1.le
      nlinarith
    have h3 : Real.exp (M₁ + C₀) * max (v₀ x - μ) 0 * ψ x ≤
        3 * Real.exp (M₁ + C₀) * max (v₀ x - μ) 0 := by
      have : 0 ≤ Real.exp (M₁ + C₀) * max (v₀ x - μ) 0 := by positivity
      nlinarith
    linarith [show ε * (u T x * ψ x) = ε * u T x * ψ x by ring,
      show ε ^ 2 * ((∫ s in (0 : ℝ)..T, deriv (deriv (u s)) x) * ψ x) =
        ε ^ 2 * (∫ s in (0 : ℝ)..T, deriv (deriv (u s)) x) * ψ x by ring]
  have hint_lhs : IntervalIntegrable (fun x ↦ ε * (u T x * ψ x))
      volume (x₀ - 2 * R) (x₀ + 2 * R) :=
    (((h.2.1 T hT).continuous.mul hψ_c2.continuous).intervalIntegrable _ _).const_mul ε
  have hint_max : IntervalIntegrable (fun x ↦ max (v₀ x - μ) 0)
      volume (x₀ - 2 * R) (x₀ + 2 * R) :=
    ((hv₀_c2.continuous.sub continuous_const).sup continuous_const).intervalIntegrable _ _
  have hint_d2ψ : IntervalIntegrable
      (fun x ↦ (∫ s in (0 : ℝ)..T, deriv (deriv (u s)) x) * ψ x)
      volume (x₀ - 2 * R) (x₀ + 2 * R) :=
    (hd2_int_cont.mul hψ_c2.continuous).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on hab hint_lhs
    (((hu₀_int.intervalIntegrable.const_mul (3 * ε)).add
      (hint_max.const_mul (3 * Real.exp (M₁ + C₀)))).add
      (hint_d2ψ.const_mul (ε ^ 2))) hmul_ψ
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add
      ((hu₀_int.intervalIntegrable.const_mul (3 * ε)).add
        (hint_max.const_mul (3 * Real.exp (M₁ + C₀))))
      (hint_d2ψ.const_mul (ε ^ 2)),
    intervalIntegral.integral_add (hu₀_int.intervalIntegrable.const_mul (3 * ε))
      (hint_max.const_mul (3 * Real.exp (M₁ + C₀))),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hmono
  have hu₀_le : 3 * ε * (∫ x in (x₀ - 2 * R)..(x₀ + 2 * R), u₀ x) ≤ 3 * C₀ * ε := by
    have h1 : (∫ x in (x₀ - 2 * R)..(x₀ + 2 * R), u₀ x) ≤ C₀ := by
      rw [intervalIntegral.integral_of_le hab]
      exact (setIntegral_le_integral hu₀_int
        (ae_of_all _ fun y ↦ (hu₀_bd y).1.le)).trans hu₀_int_le
    nlinarith [mul_pos (by norm_num : (0 : ℝ) < 3) hε]
  have hd2_bound := integral_u_time_deriv2_mul_cutoff_le hε h (fun y ↦ (hu₀_bd y).1.le) hT hR
    (fun x ↦ by simpa [B₀, M₁] using hu_t_le_all x) x₀
  have hd2_eps : ε ^ 2 * (∫ x in (x₀ - 2 * R)..(x₀ + 2 * R),
      (∫ s in (0 : ℝ)..T, deriv (deriv (u s)) x) * ψ x) ≤ 60 * (C₀ + M₁) * ε ^ 2 / R := by
    calc ε ^ 2 * (∫ x in (x₀ - 2 * R)..(x₀ + 2 * R),
          (∫ s in (0 : ℝ)..T, deriv (deriv (u s)) x) * ψ x)
        ≤ ε ^ 2 * (60 * (C₀ + M₁) / R) := mul_le_mul_of_nonneg_left hd2_bound (sq_nonneg ε)
      _ = 60 * (C₀ + M₁) * ε ^ 2 / R := by ring
  linarith

/-- Shifted local $\varepsilon$-weighted mass bound (`\eqref{bd:epsu}` on $[x_0 - R, x_0 + R]$):
for every $T \ge 0$, $R > 0$, and $x_0 \in \mathbb{R}$,
$\varepsilon \int_{x_0 - R}^{x_0 + R} u_\varepsilon(T, x)\,dx \le C_R(T)$ uniformly in
$0 < \varepsilon \le 1$ and $x_0 \in \mathbb{R}$. -/
theorem IsClassicalFullSol.eps_integral_u_shifted_interval_le {ε μ C₀ : ℝ} (hε1 : ε ≤ 1)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsClassicalFullSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {T R : ℝ} (hT : 0 ≤ T) (hR : 0 < R)
    (x₀ : ℝ) :
    let B₀ : ℝ := Real.exp C₀ + μ * C₀ + 2 * C₀
    let M₁ : ℝ := max C₀ ((B₀ + 1) / μ)
    ε * (∫ x in (x₀ - R)..(x₀ + R), u T x) ≤
      3 * C₀ + 12 * R * Real.exp (M₁ + 2 * C₀) + 60 * (C₀ + M₁) / R := by
  intro B₀ M₁
  have hcut := eps_integral_u_polyCutoff_le hε1 h hAssump hT hR x₀
  obtain ⟨hε, hμ, hC₀, _, hv₀_c2, hu₀_bd, _, _, hv₀_pos, _, _, _, _, hw₀_bd⟩ := hAssump
  have hM₁_nn : 0 ≤ M₁ := hC₀.le.trans (le_max_left _ _)
  dsimp only at hcut
  have hstep1 := integral_u_le_shifted_polyCutoff hε h (fun y ↦ (hu₀_bd y).1.le) hT hR x₀
  have hmax_int :
      (∫ x in (x₀ - 2 * R)..(x₀ + 2 * R), max (v₀ x - μ) 0) ≤ 4 * R * Real.exp C₀ := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume)
      (by linarith : x₀ - 2 * R ≤ x₀ + 2 * R)
      (((hv₀_c2.continuous.sub continuous_const).sup continuous_const).intervalIntegrable _ _)
      intervalIntegrable_const fun x _ ↦ by
        have hw₀_le : Real.log (v₀ x) ≤ C₀ :=
          (abs_le.mp (by
            linarith [hw₀_bd x, abs_nonneg (deriv (fun y ↦ Real.log (v₀ y)) x)] :
              |Real.log (v₀ x)| ≤ C₀)).2
        have hv₀_le : v₀ x ≤ Real.exp C₀ := by
          rw [← Real.exp_log (hv₀_pos x)]; exact Real.exp_le_exp.mpr hw₀_le
        have h1 : v₀ x - μ ≤ Real.exp C₀ := by linarith
        have h2 : (0 : ℝ) ≤ Real.exp C₀ := (Real.exp_pos C₀).le
        exact max_le h1 h2
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    dsimp only [Pi.sub_apply] at h1
    linarith [show ((x₀ + 2 * R) - (x₀ - 2 * R)) * Real.exp C₀ = 4 * R * Real.exp C₀ by ring]
  have hmul_R : ε * (∫ x in (x₀ - R)..(x₀ + R), u T x) ≤
      ε * (∫ x in (x₀ - 2 * R)..(x₀ + 2 * R), u T x * polyCutoff R (x - x₀)) :=
    mul_le_mul_of_nonneg_left hstep1 hε.le
  have hexp_eq : 3 * Real.exp (M₁ + C₀) * (4 * R * Real.exp C₀) =
      12 * R * Real.exp (M₁ + 2 * C₀) := by
    calc 3 * Real.exp (M₁ + C₀) * (4 * R * Real.exp C₀)
        = 12 * R * (Real.exp (M₁ + C₀) * Real.exp C₀) := by ring
      _ = 12 * R * Real.exp (M₁ + 2 * C₀) := by
          rw [← Real.exp_add, show (M₁ + C₀) + C₀ = M₁ + 2 * C₀ by ring]
  have hε_sq : ε ^ 2 ≤ 1 := by nlinarith
  have hd2_le : 60 * (C₀ + M₁) * ε ^ 2 / R ≤ 60 * (C₀ + M₁) / R :=
    div_le_div_of_nonneg_right (by nlinarith) hR.le
  have hmax_term : 3 * Real.exp (M₁ + C₀) *
      (∫ x in (x₀ - 2 * R)..(x₀ + 2 * R), max (v₀ x - μ) 0) ≤
      12 * R * Real.exp (M₁ + 2 * C₀) := by
    calc 3 * Real.exp (M₁ + C₀) * (∫ x in (x₀ - 2 * R)..(x₀ + 2 * R), max (v₀ x - μ) 0)
        ≤ 3 * Real.exp (M₁ + C₀) * (4 * R * Real.exp C₀) :=
          mul_le_mul_of_nonneg_left hmax_int (by positivity)
      _ = 12 * R * Real.exp (M₁ + 2 * C₀) := hexp_eq
  calc ε * (∫ x in (x₀ - R)..(x₀ + R), u T x)
      ≤ ε * (∫ x in (x₀ - 2 * R)..(x₀ + 2 * R), u T x * polyCutoff R (x - x₀)) := hmul_R
    _ ≤ 3 * C₀ * ε +
          3 * Real.exp (M₁ + C₀) * (∫ x in (x₀ - 2 * R)..(x₀ + 2 * R), max (v₀ x - μ) 0) +
          60 * (C₀ + M₁) * ε ^ 2 / R := hcut
    _ ≤ 3 * C₀ * 1 + 12 * R * Real.exp (M₁ + 2 * C₀) + 60 * (C₀ + M₁) / R := by
          gcongr
    _ = 3 * C₀ + 12 * R * Real.exp (M₁ + 2 * C₀) + 60 * (C₀ + M₁) / R := by ring

/-- Local $\varepsilon$-weighted mass bound (`\eqref{bd:epsu}` on $[-R, R]$): for every $T \ge 0$
and $R > 0$, $\varepsilon \int_{-R}^R u_\varepsilon(T, x)\,dx \le C_R(T)$ uniformly in
$0 < \varepsilon \le 1$. -/
theorem IsClassicalFullSol.eps_integral_u_interval_le {ε μ C₀ : ℝ} (hε1 : ε ≤ 1)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsClassicalFullSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {T R : ℝ} (hT : 0 ≤ T) (hR : 0 < R) :
    let B₀ : ℝ := Real.exp C₀ + μ * C₀ + 2 * C₀
    let M₁ : ℝ := max C₀ ((B₀ + 1) / μ)
    ε * (∫ x in (-R)..R, u T x) ≤
      3 * C₀ + 12 * R * Real.exp (M₁ + 2 * C₀) + 60 * (C₀ + M₁) / R := by
  simpa [zero_sub, zero_add] using
    h.eps_integral_u_shifted_interval_le hε1 hAssump hT hR 0

/-- Global $\varepsilon$-weighted total mass bound (`\eqref{bd:epsu}` on $\mathbb{R}$): when the
initial excess nutrient $\max(v_\varepsilon^0 - \mu, 0)$ is integrable with integral $\le C_0$,
$u_\varepsilon(T, \cdot) \in L^1(\mathbb{R})$ and
$\varepsilon \int_{\mathbb{R}} u_\varepsilon(T, x)\,dx \le 3 C_0 \varepsilon + 3 e^{M_1 + C_0} C_0$
for all $T \ge 0$ and $0 < \varepsilon \le 1$. -/
theorem IsClassicalFullSol.eps_integral_u_space_le {ε μ C₀ : ℝ} (hε1 : ε ≤ 1)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsClassicalFullSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀)
    (hv₀_int : Integrable (fun x ↦ max (v₀ x - μ) 0))
    (hv₀_int_le : (∫ x, max (v₀ x - μ) 0) ≤ C₀)
    {T : ℝ} (hT : 0 ≤ T) :
    let B₀ : ℝ := Real.exp C₀ + μ * C₀ + 2 * C₀
    let M₁ : ℝ := max C₀ ((B₀ + 1) / μ)
    Integrable (u T) ∧
      ε * (∫ x, u T x) ≤ 3 * C₀ * ε + 3 * Real.exp (M₁ + C₀) * C₀ := by
  intro B₀ M₁
  have hcut_all : ∀ R > 0,
      ε * (∫ x in (-2 * R)..(2 * R), u T x * polyCutoff R x) ≤
        3 * C₀ * ε + 3 * Real.exp (M₁ + C₀) * (∫ x in (-2 * R)..(2 * R), max (v₀ x - μ) 0) +
          60 * (C₀ + M₁) * ε ^ 2 / R := fun R hR ↦ by
    simpa [B₀, M₁, zero_sub, zero_add, sub_zero] using
      eps_integral_u_polyCutoff_le hε1 h hAssump hT hR 0
  obtain ⟨hε, hμ, hC₀, _, _, hu₀_bd, _, _, _, _, _, _, _, _⟩ := hAssump
  have hM₁_nn : 0 ≤ M₁ := hC₀.le.trans (le_max_left _ _)
  let K : ℝ := 3 * C₀ * ε + 3 * Real.exp (M₁ + C₀) * C₀
  have hK_nn : 0 ≤ K := by positivity
  let f : ℕ → ℝ → ℝ≥0∞ := fun n x ↦
    Set.indicator (Icc (-(n + 1 : ℝ)) (n + 1)) (fun y ↦ ENNReal.ofReal (ε * u T y)) x
  have hf_meas : ∀ n, Measurable (f n) := fun n ↦
    ((measurable_const.mul (h.2.1 T hT).continuous.measurable).ennreal_ofReal).indicator
      measurableSet_Icc
  have hf_mono : Monotone f := fun m n hmn x ↦ by
    dsimp only [f]
    by_cases hx : x ∈ Icc (-(m + 1 : ℝ)) (m + 1)
    · have hx' : x ∈ Icc (-(n + 1 : ℝ)) (n + 1) :=
        ⟨by linarith [hx.1, (Nat.cast_le.mpr hmn : (m : ℝ) ≤ n)],
         by linarith [hx.2, (Nat.cast_le.mpr hmn : (m : ℝ) ≤ n)]⟩
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
    · rw [Set.indicator_of_notMem hx]
      exact bot_le
  have hf_sup : (⨆ n, f n) = fun x ↦ ENNReal.ofReal (ε * u T x) := by
    ext x
    rw [iSup_apply]
    apply le_antisymm
    · exact iSup_le fun n ↦ Set.indicator_le_self _ _ x
    · obtain ⟨n, hn⟩ := exists_nat_gt |x|
      have hx_mem : x ∈ Icc (-(n + 1 : ℝ)) (n + 1) := by
        have habs := abs_lt.mp hn
        exact ⟨by linarith, by linarith⟩
      calc ENNReal.ofReal (ε * u T x) = f n x := by
            dsimp only [f]; rw [Set.indicator_of_mem hx_mem]
        _ ≤ ⨆ m, f m x := le_iSup (fun m ↦ f m x) n
  have hlint_n : ∀ n : ℕ, (∫⁻ x, f n x) ≤
      ENNReal.ofReal (K + 60 * (C₀ + M₁) * ε ^ 2 / (n + 1 : ℝ)) := fun n ↦ by
    let R : ℝ := n + 1
    have hR : 0 < R := by positivity
    have hcut := hcut_all R hR
    have hstep1 : (∫ x in (-R)..R, u T x) ≤
        ∫ x in (-2 * R)..(2 * R), u T x * polyCutoff R x := by
      simpa [zero_sub, zero_add, sub_zero] using
        integral_u_le_shifted_polyCutoff hε h (fun y ↦ (hu₀_bd y).1.le) hT hR 0
    have hmax_le : (∫ x in (-2 * R)..(2 * R), max (v₀ x - μ) 0) ≤ C₀ := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact (setIntegral_le_integral hv₀_int
        (ae_of_all _ fun y ↦ le_max_right _ _)).trans hv₀_int_le
    have hreal_le : ε * (∫ x in (-R)..R, u T x) ≤ K + 60 * (C₀ + M₁) * ε ^ 2 / R := by
      have hmul : ε * (∫ x in (-R)..R, u T x) ≤
          ε * (∫ x in (-2 * R)..(2 * R), u T x * polyCutoff R x) :=
        mul_le_mul_of_nonneg_left hstep1 hε.le
      have hmax_term : 3 * Real.exp (M₁ + C₀) * (∫ x in (-2 * R)..(2 * R), max (v₀ x - μ) 0) ≤
          3 * Real.exp (M₁ + C₀) * C₀ :=
        mul_le_mul_of_nonneg_left hmax_le (by positivity)
      dsimp only [K]
      linarith
    rw [lintegral_indicator measurableSet_Icc]
    have hset_eq : (∫⁻ x in Icc (-R) R, ENNReal.ofReal (ε * u T x)) =
        ENNReal.ofReal (∫ x in Icc (-R) R, ε * u T x) := by
      rw [ofReal_integral_eq_lintegral_ofReal
        (((h.2.1 T hT).continuous.const_mul ε).integrableOn_Icc)
        (ae_of_all _ fun x ↦ mul_nonneg hε.le (h.1.nonneg_u hε (fun y ↦ (hu₀_bd y).1.le) T hT x))]
    rw [hset_eq, ← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
      intervalIntegral.integral_const_mul]
    exact ENNReal.ofReal_le_ofReal hreal_le
  have hlint_tot : (∫⁻ x, ENNReal.ofReal (ε * u T x)) ≤ ENNReal.ofReal K := by
    have hsup_eq : (∫⁻ x, ENNReal.ofReal (ε * u T x)) = ∫⁻ x, ⨆ n, f n x :=
      lintegral_congr fun x ↦ (iSup_apply.symm.trans (congr_fun hf_sup x)).symm
    rw [hsup_eq, lintegral_iSup hf_meas hf_mono]
    refine iSup_le fun n ↦ ?_
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt (60 * (C₀ + M₁) * ε ^ 2 / (δ : ℝ))
    have hle_n₀ : (∫⁻ x, f n x) ≤ ∫⁻ x, f (max n n₀) x :=
      lintegral_mono fun x ↦ hf_mono (le_max_left n n₀) x
    have hR_pos : (0 : ℝ) < (max n n₀ : ℕ) + 1 := by positivity
    have hdiv_le : 60 * (C₀ + M₁) * ε ^ 2 / ((max n n₀ : ℕ) + 1 : ℝ) ≤ (δ : ℝ) := by
      rw [div_le_iff₀ hR_pos]
      have h1 : (n₀ : ℝ) ≤ (max n n₀ : ℕ) + 1 := by
        exact_mod_cast (le_max_right n n₀).trans (Nat.le_succ _)
      have h2 := (div_lt_iff₀ (NNReal.coe_pos.mpr hδ)).mp hn₀
      nlinarith [NNReal.coe_nonneg δ]
    calc (∫⁻ x, f n x) ≤ ∫⁻ x, f (max n n₀) x := hle_n₀
      _ ≤ ENNReal.ofReal (K + 60 * (C₀ + M₁) * ε ^ 2 / ((max n n₀ : ℕ) + 1 : ℝ)) :=
          hlint_n (max n n₀)
      _ ≤ ENNReal.ofReal (K + (δ : ℝ)) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal K + (δ : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add hK_nn (NNReal.coe_nonneg δ), ENNReal.ofReal_coe_nnreal]
  have hint_eps_u : Integrable (fun x ↦ ε * u T x) := by
    refine ⟨((h.2.1 T hT).continuous.const_mul ε).aestronglyMeasurable, ?_⟩
    have heq : (fun x ↦ ‖ε * u T x‖ₑ) = fun x ↦ ENNReal.ofReal (ε * u T x) :=
      funext fun x ↦ Real.eNorm_eq_ofReal
        (mul_nonneg hε.le (h.1.nonneg_u hε (fun y ↦ (hu₀_bd y).1.le) T hT x))
    rw [HasFiniteIntegral, heq]
    exact hlint_tot.trans_lt ENNReal.ofReal_lt_top
  have hint_u : Integrable (u T) := by
    simpa [inv_mul_cancel_left₀ hε.ne'] using hint_eps_u.const_mul ε⁻¹
  refine ⟨hint_u, ?_⟩
  rw [← integral_const_mul,
    ← ENNReal.toReal_ofReal (integral_nonneg fun x ↦
      mul_nonneg hε.le (h.1.nonneg_u hε (fun y ↦ (hu₀_bd y).1.le) T hT x)),
    ofReal_integral_eq_lintegral_ofReal hint_eps_u
      (ae_of_all _ fun x ↦ mul_nonneg hε.le (h.1.nonneg_u hε (fun y ↦ (hu₀_bd y).1.le) T hT x))]
  calc (∫⁻ x, ENNReal.ofReal (ε * u T x)).toReal
      ≤ (ENNReal.ofReal K).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_tot
    _ = K := ENNReal.toReal_ofReal hK_nn

end

end Papers.arxiv_2209_00100


