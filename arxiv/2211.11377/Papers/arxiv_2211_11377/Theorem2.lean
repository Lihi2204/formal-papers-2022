module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning-An Lai, Nico Michele Schiavone,
   "Lifespan estimates for the compressible Euler equations with damping via Orlicz spaces
   techniques", arXiv:2211.11377v1, https://arxiv.org/abs/2211.11377, DOI:
   https://doi.org/10.1007/s00028-023-00918-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2211_11377.EulerSystem
public import Papers.arxiv_2211_11377.FunctionalODE
public import Papers.arxiv_2211_11377.NonlinearEstimate
public import Papers.arxiv_2211_11377.TestFunction
public import Papers.arxiv_2211_11377.WaveReformulation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2211_11377.LocalExistence

/-!
# Theorem 2: Scale-Invariant Damping Lifespan Estimates (`arXiv:2211.11377v1`)

Formalization of Theorem 2 and Section 6 of Ning-An Lai and Nico Michele
Schiavone, *Lifespan estimates for the compressible Euler equations with damping via Orlicz spaces
techniques* (`arXiv:2211.11377v1`, `20221121_LaiSchiavone.tex`,
lines 1281–1322 and 2294–2508), proved under standard Lean axioms.

For spatial dimension $n \in \{1, 2\}$, adiabatic exponent $\gamma > 1$, scale-invariant damping
$\lambda = 1$, and $0 \le \mu \le 3 - n$, smooth compactly supported initial perturbations
satisfying the Yordanov–Zhang positivity conditions yield no global classical $C^1$ solution for
sufficiently small $\varepsilon > 0$, with lifespan $0 < T_\varepsilon < \infty$ satisfying
$T_\varepsilon \le C \varepsilon^{-2 / (3 - n - \mu)}$ in the subcritical regime
$0 \le \mu < 3 - n$ and $T_\varepsilon \le \exp(C \varepsilon^{-1})$ in the critical regime
$\mu = 3 - n$.

## Main declarations

* `Papers.arxiv_2211_11377.scaleInvMultiplierM`, `Papers.arxiv_2211_11377.critMultiplierL`,
  `Papers.arxiv_2211_11377.critMultiplierVarpi`,
  `Papers.arxiv_2211_11377.critMultiplierL_secondDeriv_identity`,
  `Papers.arxiv_2211_11377.critMultiplierL_integral_lower_bound`: scale-invariant multipliers
  $m(t) = (1 + t)^\mu$, $\ell(t) = \exp(-\frac{\mu(2-\mu)/8}{1+t})$,
  $\varpi(t) = (1 + t)\exp(\frac{\mu(2-\mu)/16}{1+t})$, and the division-free integration-by-parts
  lower bound `\eqref{eq:G3}`.
* `Papers.arxiv_2211_11377.liouvilleFunctional`,
  `Papers.arxiv_2211_11377.liouvilleTransform_secondOrder_ode`,
  `Papers.arxiv_2211_11377.liouvilleFunctional_nonlin_ode_lower_bound`,
  `Papers.arxiv_2211_11377.liouvilleFunctional_double_integral_lower_bound`,
  `Papers.arxiv_2211_11377.liouvilleFunctional_aux_reduction`: Liouville functional
  $G(t) = (1 + t)^{\mu/2} F(t)$, nonlinear differential inequality `\eqref{eq:G1}`,
  integrated lower bound `\eqref{eq:G4}`, and auxiliary reduction $\overline{G}(t)$.
* `Papers.arxiv_2211_11377.thm2`, `Papers.arxiv_2211_11377.thm2_subcritical`,
  `Papers.arxiv_2211_11377.thm2_critical`, `Papers.arxiv_2211_11377.thm2_undamped`,
  `Papers.arxiv_2211_11377.thm2_witness`: Theorem 2, subcritical/critical/undamped corollaries,
  and a concrete 2D smooth compactly supported witness.

## Source correspondence

* `\label{thm2}` (`1281–1300`): `thm2`, `thm2_subcritical`, `thm2_critical`.
* Remark `\label{rmk:undamped_optimality}` (`1304–1308`): `thm2_undamped`.
* Section 6 (`2294–2380`): `scaleInvMultiplierM`, `critMultiplierL`, `critMultiplierVarpi`,
  `critMultiplierL_secondDeriv_identity`, `critMultiplierL_integral_lower_bound`.
* `\eqref{eq:G1}`–`\eqref{eq:G4}` and $\overline{G}(t)$ (`2308–2507`): `liouvilleFunctional`,
  `liouvilleTransform_secondOrder_ode`, `liouvilleFunctional_nonlin_ode_lower_bound`,
  `liouvilleFunctional_double_integral_lower_bound`, `liouvilleFunctional_aux_reduction`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Interval

namespace Papers.arxiv_2211_11377

/-! ### 1. Scale-Invariant Multipliers `m`, `l`, and `ϖ` -/

section ScaleInvariantMultipliers

/-- Integrating multiplier `m(t) = (1 + t) ^ μ` for the scale-invariant damping coefficient
`d(t) = μ / (1 + t)` (`λ = 1`). -/
def scaleInvMultiplierM (μ t : ℝ) : ℝ := (1 + t) ^ μ

/-- Definitional unfolding of `scaleInvMultiplierM`. -/
theorem scaleInvMultiplierM_def (μ t : ℝ) : scaleInvMultiplierM μ t = (1 + t) ^ μ := rfl

/-- Initial value `scaleInvMultiplierM μ 0 = 1`. -/
@[simp, grind =]
theorem scaleInvMultiplierM_zero (μ : ℝ) : scaleInvMultiplierM μ 0 = 1 := by
  simp [scaleInvMultiplierM_def]

/-- Strict positivity of `scaleInvMultiplierM μ t` for `t > -1`. -/
theorem scaleInvMultiplierM_pos (μ : ℝ) {t : ℝ} (ht : -1 < t) :
    0 < scaleInvMultiplierM μ t :=
  Real.rpow_pos_of_pos (by linarith) μ

/-- ODE identity `m'(t) = d(t) m(t)` for `m(t) = (1 + t) ^ μ` and `d(t) = μ / (1 + t)`
(`t > -1`). -/
theorem hasDerivAt_scaleInvMultiplierM (μ : ℝ) {t : ℝ} (ht : -1 < t) :
    HasDerivAt (scaleInvMultiplierM μ)
      (eulerDampingCoeff μ 1 t * scaleInvMultiplierM μ t) t := by
  have h1t : (1 + t : ℝ) ≠ 0 := by linarith
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
  refine ((Real.hasDerivAt_rpow_const (p := μ) (Or.inl h1t)).comp t hlin).congr_deriv ?_
  rw [eulerDampingCoeff_def, scaleInvMultiplierM_def, Real.rpow_one, Real.rpow_sub_one h1t]
  ring

/-- Critical-regime exponential multiplier `l(t) = exp (-(μ * (2 - μ) / 8) / (1 + t))`. -/
def critMultiplierL (μ t : ℝ) : ℝ := Real.exp (-(μ * (2 - μ) / 8) / (1 + t))

/-- Definitional unfolding of `critMultiplierL`. -/
theorem critMultiplierL_def (μ t : ℝ) :
    critMultiplierL μ t = Real.exp (-(μ * (2 - μ) / 8) / (1 + t)) := rfl

/-- Initial value `l(0) = exp (-(μ * (2 - μ) / 8))`. -/
@[simp, grind =]
theorem critMultiplierL_zero (μ : ℝ) :
    critMultiplierL μ 0 = Real.exp (-(μ * (2 - μ) / 8)) := by
  simp [critMultiplierL_def]

/-- Strict positivity of `critMultiplierL μ t` for all `μ, t : ℝ`. -/
theorem critMultiplierL_pos (μ t : ℝ) : 0 < critMultiplierL μ t := Real.exp_pos _

/-- Two-sided bounds `\eqref{eq:mmbound}`: `0 < l(0) ≤ l(t) ≤ 1` for `0 ≤ μ ≤ 2` and `t ≥ 0`. -/
theorem critMultiplierL_bounds {μ t : ℝ} (hμ₀ : 0 ≤ μ) (hμ₂ : μ ≤ 2) (ht : 0 ≤ t) :
    0 < critMultiplierL μ 0 ∧ critMultiplierL μ 0 ≤ critMultiplierL μ t ∧
      critMultiplierL μ t ≤ 1 := by
  have hκ : 0 ≤ μ * (2 - μ) / 8 := by nlinarith
  have h1t : 0 < 1 + t := by linarith
  refine ⟨critMultiplierL_pos μ 0, ?_, ?_⟩
  · rw [critMultiplierL_zero, critMultiplierL_def, Real.exp_le_exp]
    have hdiv : (μ * (2 - μ) / 8) / (1 + t) ≤ μ * (2 - μ) / 8 :=
      div_le_self hκ (by linarith)
    rw [neg_div]; linarith
  · rw [critMultiplierL_def, Real.exp_le_one_iff, neg_div]
    exact neg_nonpos.mpr (div_nonneg hκ h1t.le)

/-- First derivative `l'(t) = (μ * (2 - μ) / 8) / (1 + t) ^ 2 * l(t)` for `t > -1`. -/
theorem hasDerivAt_critMultiplierL (μ : ℝ) {t : ℝ} (ht : -1 < t) :
    HasDerivAt (critMultiplierL μ)
      ((μ * (2 - μ) / 8) / (1 + t) ^ 2 * critMultiplierL μ t) t := by
  have h1t : (1 + t : ℝ) ≠ 0 := by linarith
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
  have harg : HasDerivAt (fun s : ℝ ↦ -(μ * (2 - μ) / 8) / (1 + s))
      ((μ * (2 - μ) / 8) / (1 + t) ^ 2) t :=
    ((hasDerivAt_const t (-(μ * (2 - μ) / 8))).div hlin h1t).congr_deriv (by ring)
  exact harg.exp.congr_deriv (by rw [critMultiplierL_def]; ring)

/-- Nonnegativity of `l'(t)` for `0 ≤ μ ≤ 2`. -/
theorem critMultiplierL_deriv_nonneg {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₂ : μ ≤ 2) (t : ℝ) :
    0 ≤ (μ * (2 - μ) / 8) / (1 + t) ^ 2 * critMultiplierL μ t :=
  mul_nonneg (div_nonneg (by nlinarith) (sq_nonneg _)) (critMultiplierL_pos μ t).le

/-- Second derivative `l''(t)` for `t > -1`. -/
theorem hasDerivAt_critMultiplierL_deriv (μ : ℝ) {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun s ↦ (μ * (2 - μ) / 8) / (1 + s) ^ 2 * critMultiplierL μ s)
      (((μ * (2 - μ) / 8) ^ 2 / (1 + t) ^ 4 - 2 * (μ * (2 - μ) / 8) / (1 + t) ^ 3) *
        critMultiplierL μ t) t := by
  have h1t : (1 + t : ℝ) ≠ 0 := by linarith
  have hsq : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 2) (2 * (1 + t)) t :=
    ((hasDerivAt_pow 2 (1 + t)).comp t ((hasDerivAt_id t).const_add 1)).congr_deriv (by ring)
  have hcoef : HasDerivAt (fun s : ℝ ↦ (μ * (2 - μ) / 8) / (1 + s) ^ 2)
      (-2 * (μ * (2 - μ) / 8) / (1 + t) ^ 3) t :=
    ((hasDerivAt_const t (μ * (2 - μ) / 8)).div hsq (pow_ne_zero 2 h1t)).congr_deriv
      (by field_simp [h1t]; ring)
  exact (hcoef.mul (hasDerivAt_critMultiplierL μ ht)).congr_deriv (by field_simp [h1t]; ring)

/-- Auxiliary multiplier `ϖ(t) = (1 + t) * exp ((μ * (2 - μ) / 16) / (1 + t))`. -/
def critMultiplierVarpi (μ t : ℝ) : ℝ := (1 + t) * Real.exp ((μ * (2 - μ) / 16) / (1 + t))

/-- Definitional unfolding of `critMultiplierVarpi`. -/
theorem critMultiplierVarpi_def (μ t : ℝ) :
    critMultiplierVarpi μ t = (1 + t) * Real.exp ((μ * (2 - μ) / 16) / (1 + t)) := rfl

/-- Strict positivity of `critMultiplierVarpi μ t` for `t > -1`. -/
theorem critMultiplierVarpi_pos (μ : ℝ) {t : ℝ} (ht : -1 < t) :
    0 < critMultiplierVarpi μ t :=
  mul_pos (by linarith) (Real.exp_pos _)

/-- Derivative `ϖ'(t) = (1 / (1 + t) - (μ * (2 - μ) / 16) / (1 + t) ^ 2) * ϖ(t)` for `t > -1`. -/
theorem hasDerivAt_critMultiplierVarpi (μ : ℝ) {t : ℝ} (ht : -1 < t) :
    HasDerivAt (critMultiplierVarpi μ)
      ((1 / (1 + t) - (μ * (2 - μ) / 16) / (1 + t) ^ 2) * critMultiplierVarpi μ t) t := by
  have h1t : (1 + t : ℝ) ≠ 0 := by linarith
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp ((μ * (2 - μ) / 16) / (1 + s)))
      (-(μ * (2 - μ) / 16) / (1 + t) ^ 2 * Real.exp ((μ * (2 - μ) / 16) / (1 + t))) t :=
    (((hasDerivAt_const t (μ * (2 - μ) / 16)).div hlin h1t).exp).congr_deriv
      (by dsimp only [Pi.div_apply]; ring)
  exact (hlin.mul hexp).congr_deriv (by rw [critMultiplierVarpi_def]; field_simp [h1t]; ring)

/-- Strict positivity of the logarithmic derivative `ϖ'(t) / ϖ(t)` for all `μ : ℝ` and `t ≥ 0`. -/
theorem critMultiplierVarpi_deriv_pos (μ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 < 1 / (1 + t) - (μ * (2 - μ) / 16) / (1 + t) ^ 2 := by
  have h1t : 0 < 1 + t := by linarith
  have hrew : 1 / (1 + t) - (μ * (2 - μ) / 16) / (1 + t) ^ 2 =
      (1 + t - μ * (2 - μ) / 16) / (1 + t) ^ 2 := by field_simp [h1t.ne']
  rw [hrew]
  exact div_pos (by nlinarith [sq_nonneg (μ - 1)]) (pow_pos h1t 2)

/-- Exact division-free identity `l''(t) + 2 (ϖ'(t) / ϖ(t)) l'(t) = 0`, valid for all `μ : ℝ`
(including `μ = 0` and `μ = 2`) and all `t > -1`. -/
theorem critMultiplierL_secondDeriv_identity (μ : ℝ) {t : ℝ} (ht : -1 < t) :
    (((μ * (2 - μ) / 8) ^ 2 / (1 + t) ^ 4 - 2 * (μ * (2 - μ) / 8) / (1 + t) ^ 3) *
      critMultiplierL μ t) +
    2 * (1 / (1 + t) - (μ * (2 - μ) / 16) / (1 + t) ^ 2) *
      ((μ * (2 - μ) / 8) / (1 + t) ^ 2 * critMultiplierL μ t) = 0 := by
  have h1t : (1 + t : ℝ) ≠ 0 := by linarith
  field_simp [h1t]
  ring

/-- Integral lower bound `\eqref{eq:G3}`: for `0 ≤ μ ≤ 2` and any nonnegative `C¹` function `G` on
`[0, T)`, `∫_0^t (l'' G + 2 l' G') ≥ -2 l'(0) G(0) = -(μ (2 - μ) / 4) l(0) G(0)`. -/
theorem critMultiplierL_integral_lower_bound {μ T t : ℝ} (hμ₀ : 0 ≤ μ) (hμ₂ : μ ≤ 2)
    (ht : t ∈ Ico 0 T) {G G' : ℝ → ℝ}
    (hG' : ∀ s ∈ Ico 0 T, HasDerivWithinAt G (G' s) (Ico 0 T) s)
    (hG'_cont : ContinuousOn G' (Ico 0 T))
    (hG_nn : ∀ s ∈ Ico 0 T, 0 ≤ G s) :
    let l' : ℝ → ℝ := fun s ↦ (μ * (2 - μ) / 8) / (1 + s) ^ 2 * critMultiplierL μ s
    let l'' : ℝ → ℝ := fun s ↦
      ((μ * (2 - μ) / 8) ^ 2 / (1 + s) ^ 4 - 2 * (μ * (2 - μ) / 8) / (1 + s) ^ 3) *
        critMultiplierL μ s;
    -(μ * (2 - μ) / 4) * critMultiplierL μ 0 * G 0 ≤
      ∫ s in (0 : ℝ)..t, (l'' s * G s + 2 * l' s * G' s) := by
  intro l' l''
  have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hG_cont : ContinuousOn G (Icc 0 t) := fun s hs ↦
    (hG' s (hsub hs)).continuousWithinAt.mono hsub
  have hl_cont : ContinuousOn (critMultiplierL μ) (Icc 0 t) := fun s hs ↦
    (hasDerivAt_critMultiplierL μ (by linarith [hs.1])).continuousAt.continuousWithinAt
  have hl'_cont : ContinuousOn l' (Icc 0 t) := fun s hs ↦
    (hasDerivAt_critMultiplierL_deriv μ (by linarith [hs.1])).continuousAt.continuousWithinAt
  have hl''_cont : ContinuousOn l'' (Icc 0 t) :=
    ((continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 4)
      fun s hs ↦ pow_ne_zero 4 (show (1 + s : ℝ) ≠ 0 by linarith [hs.1])).sub
      (continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 3)
        fun s hs ↦ pow_ne_zero 3 (show (1 + s : ℝ) ≠ 0 by linarith [hs.1]))).mul hl_cont
  let w : ℝ → ℝ := fun s ↦ 1 / (1 + s) - (μ * (2 - μ) / 16) / (1 + s) ^ 2
  have hw_cont : ContinuousOn w (Icc 0 t) :=
    (continuousOn_const.div (continuousOn_const.add continuousOn_id)
      fun s hs ↦ show (1 + s : ℝ) ≠ 0 by linarith [hs.1]).sub
      (continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
        fun s hs ↦ pow_ne_zero 2 (show (1 + s : ℝ) ≠ 0 by linarith [hs.1]))
  have htot_i : IntervalIntegrable (fun s ↦ 2 * l'' s * G s + 2 * l' s * G' s) volume 0 t :=
    (((continuousOn_const.mul hl''_cont).mul hG_cont).add
      ((continuousOn_const.mul hl'_cont).mul (hG'_cont.mono hsub))).intervalIntegrable_of_Icc ht.1
  have hpos_i : IntervalIntegrable (fun s ↦ 2 * w s * l' s * G s) volume 0 t :=
    (((continuousOn_const.mul hw_cont).mul hl'_cont).mul hG_cont).intervalIntegrable_of_Icc ht.1
  have hftc : ∫ s in (0 : ℝ)..t, (2 * l'' s * G s + 2 * l' s * G' s) =
      2 * l' t * G t - 2 * l' 0 * G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      ((continuousOn_const.mul hl'_cont).mul hG_cont)
      (fun s hs ↦ by
        have hsT : s ∈ Ico 0 T := hsub (Ioo_subset_Icc_self hs)
        have hd1 := (hasDerivAt_critMultiplierL_deriv μ (t := s) (by linarith [hs.1])).const_mul 2
        have hd2 := (hG' s hsT).hasDerivAt (Ico_mem_nhds hs.1 hsT.2)
        exact (hd1.mul hd2).congr_deriv (by dsimp only [l', l'']))
      htot_i
  have hsplit : ∫ s in (0 : ℝ)..t, (l'' s * G s + 2 * l' s * G' s) =
      (∫ s in (0 : ℝ)..t, (2 * l'' s * G s + 2 * l' s * G' s)) +
        ∫ s in (0 : ℝ)..t, 2 * w s * l' s * G s := by
    rw [← intervalIntegral.integral_add htot_i hpos_i]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hid := critMultiplierL_secondDeriv_identity μ (by linarith [hs.1] : -1 < s)
    dsimp only [l', l'', w] at hid ⊢
    linear_combination -G s * hid
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, 2 * w s * l' s * G s :=
    intervalIntegral.integral_nonneg ht.1 fun s hs ↦
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
        (critMultiplierVarpi_deriv_pos μ hs.1).le)
        (critMultiplierL_deriv_nonneg hμ₀ hμ₂ s)) (hG_nn s (hsub hs))
  have hbd_t : 0 ≤ 2 * l' t * G t :=
    mul_nonneg (mul_nonneg zero_le_two (critMultiplierL_deriv_nonneg hμ₀ hμ₂ t)) (hG_nn t ht)
  have hl'0 : -2 * l' 0 * G 0 = -(μ * (2 - μ) / 4) * critMultiplierL μ 0 * G 0 := by
    dsimp only [l']; ring
  linarith [hsplit, hftc, hint_nn, hbd_t, hl'0]

end ScaleInvariantMultipliers

/-! ### 2. Liouville Functional `G(t) = (1 + t)^{μ/2} F(t)` and Auxiliary Reduction -/

section LiouvilleFunctional

private lemma hasDerivWithinAt_integral_Ico_open {T t : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ico 0 T)) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun s ↦ ∫ r in (0 : ℝ)..s, f r) (f t) (Ico 0 T) t := by
  let T₀ : ℝ := (t + T) / 2
  have hT₀_lt : T₀ < T := by dsimp [T₀]; linarith [ht.2]
  have ht_lt : t < T₀ := by dsimp [T₀]; linarith [ht.2]
  have hf₀ : ContinuousOn f (Icc 0 T₀) := hf.mono fun s hs ↦ ⟨hs.1, hs.2.trans_lt hT₀_lt⟩
  have hae := hf₀.aestronglyMeasurable (μ := volume) measurableSet_Icc
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · have hmem : Icc 0 T₀ ∈ 𝓝[Ioi 0] 0 :=
      mem_of_superset (Ioo_mem_nhdsGT ht_lt) Ioo_subset_Icc_self
    exact (intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (b := 0) (s := Ici 0)
      (t := Ioi 0) IntervalIntegrable.refl
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hae hmem)
      ((hf₀ 0 (left_mem_Icc.mpr ht_lt.le)).mono_of_mem_nhdsWithin hmem)).mono Ico_subset_Ici_self
  · have hmem : Icc 0 T₀ ∈ 𝓝 t :=
      mem_of_superset (Ioo_mem_nhds ht_pos ht_lt) Ioo_subset_Icc_self
    exact (intervalIntegral.integral_hasDerivAt_right
      ((hf₀.mono (Icc_subset_Icc_right ht_lt.le)).intervalIntegrable_of_Icc ht_pos.le)
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hae hmem)
      (hf₀.continuousAt hmem)).hasDerivWithinAt

/-- Liouville-transformed density functional `G(t) = (1 + t) ^ (μ / 2) * F(t)`. -/
def liouvilleFunctional (n : ℕ) (μ : ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) : ℝ :=
  (1 + t) ^ (μ / 2) * yzFunctional n ρ t

/-- Definitional unfolding of `liouvilleFunctional`. -/
theorem liouvilleFunctional_def (n : ℕ) (μ : ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    liouvilleFunctional n μ ρ t = (1 + t) ^ (μ / 2) * yzFunctional n ρ t := rfl

/-- Initial value `G(0) = F(0)`. -/
@[simp, grind =]
theorem liouvilleFunctional_zero (n : ℕ) (μ : ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    liouvilleFunctional n μ ρ 0 = yzFunctional n ρ 0 := by
  simp [liouvilleFunctional_def]

/-- Exact second-order Liouville differential identity: for any `C²` function `F` on `[0, T)`,
setting `G(t) = (1 + t) ^ (μ / 2) * F(t)` transforms the scale-invariant damped operator into
`G'' + 2 G' + (μ (2 - μ) / 4) / (1 + t) ^ 2 * G = (1 + t) ^ (μ / 2) * (F'' + 2 F' + d (F' + F))`. -/
theorem liouvilleTransform_secondOrder_ode {μ T : ℝ} {F F' F'' : ℝ → ℝ}
    (hF' : ∀ t ∈ Ico 0 T, HasDerivWithinAt F (F' t) (Ico 0 T) t)
    (hF'' : ∀ t ∈ Ico 0 T, HasDerivWithinAt F' (F'' t) (Ico 0 T) t) :
    let G : ℝ → ℝ := fun t ↦ (1 + t) ^ (μ / 2) * F t
    let G' : ℝ → ℝ := fun t ↦ (μ / 2) * (1 + t) ^ (μ / 2 - 1) * F t + (1 + t) ^ (μ / 2) * F' t
    let G'' : ℝ → ℝ := fun t ↦
      (μ / 2) * (μ / 2 - 1) * (1 + t) ^ (μ / 2 - 2) * F t +
        μ * (1 + t) ^ (μ / 2 - 1) * F' t + (1 + t) ^ (μ / 2) * F'' t
    (∀ t ∈ Ico 0 T, HasDerivWithinAt G (G' t) (Ico 0 T) t) ∧
    (∀ t ∈ Ico 0 T, HasDerivWithinAt G' (G'' t) (Ico 0 T) t) ∧
    (∀ t ∈ Ico 0 T, G'' t + 2 * G' t + (μ * (2 - μ) / 4) / (1 + t) ^ 2 * G t =
      (1 + t) ^ (μ / 2) * (F'' t + 2 * F' t + eulerDampingCoeff μ 1 t * (F' t + F t))) := by
  intro G G' G''
  have hrpow : ∀ (a t : ℝ), 0 ≤ t →
      HasDerivAt (fun s : ℝ ↦ (1 + s) ^ a) (a * (1 + t) ^ (a - 1)) t := fun a t ht ↦
    ((Real.hasDerivAt_rpow_const (p := a) (Or.inl (by linarith : (1 + t : ℝ) ≠ 0))).comp t
      ((hasDerivAt_id t).const_add 1)).congr_deriv (mul_one _)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact ((hrpow (μ / 2) t ht.1).hasDerivWithinAt.mul (hF' t ht)).congr_deriv (by dsimp [G'])
  · have h1 := (((hrpow (μ / 2 - 1) t ht.1).const_mul (μ / 2)).hasDerivWithinAt).mul (hF' t ht)
    have h2 := (hrpow (μ / 2) t ht.1).hasDerivWithinAt.mul (hF'' t ht)
    exact (h1.add h2).congr_deriv (by
      dsimp only [G'']; rw [show μ / 2 - 1 - 1 = μ / 2 - 2 by ring]; ring)
  · have h1t : (1 + t : ℝ) ≠ 0 := by linarith [ht.1]
    have hp1 : (1 + t) ^ (μ / 2 - 1) = (1 + t) ^ (μ / 2) / (1 + t) :=
      Real.rpow_sub_one h1t (μ / 2)
    have hp2 : (1 + t) ^ (μ / 2 - 2) = (1 + t) ^ (μ / 2) / (1 + t) ^ 2 := by
      rw [show μ / 2 - 2 = (μ / 2 - 1) - 1 by ring, Real.rpow_sub_one h1t, hp1, div_div, sq]
    dsimp only [G, G', G'']
    rw [hp1, hp2, eulerDampingCoeff_def, Real.rpow_one]
    field_simp [h1t]
    ring

/-- Nonlinear Liouville ODE inequality `\eqref{eq:G1}` and strict positivity of `G(t)` for any
scale-invariant damped Euler solution (`λ = 1`, `μ ≥ 0`, `γ > 1`, `n ≥ 1`) with positive initial
functional quantities `F(0) > 0` and `F'(0) + F(0) > 0`. -/
theorem liouvilleFunctional_nonlin_ode_lower_bound {n : ℕ} (hn : 0 < n) {γ μ R : ℝ}
    (hγ : 1 < γ) (hμ₀ : 0 ≤ μ) (hR : 0 < R) :
    ∃ c_G > 0, ∀ ε T : ℝ,
      ∀ {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
        {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
        {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)},
      (∀ x, R < ‖x‖ → ρ₀ x = 0 ∧ u₀ x = 0) →
      IsDampedEulerSolution γ (1 / γ) 1 μ 1 ε T ρ₀ u₀ ρ u →
      0 < yzFunctional n ρ 0 → 0 < yzFunctionalDeriv n ρ 0 + yzFunctional n ρ 0 →
      ∃ G' G'' : ℝ → ℝ,
        (∀ t ∈ Ico 0 T, 0 < liouvilleFunctional n μ ρ t) ∧
        (∀ t ∈ Ico 0 T, HasDerivWithinAt (liouvilleFunctional n μ ρ) (G' t) (Ico 0 T) t) ∧
        (∀ t ∈ Ico 0 T, HasDerivWithinAt G' (G'' t) (Ico 0 T) t) ∧
        ContinuousOn G'' (Ico 0 T) ∧
        G' 0 = (μ / 2) * yzFunctional n ρ 0 + yzFunctionalDeriv n ρ 0 ∧
        (∀ t ∈ Ico 0 T,
          c_G * (1 + t ^ 2) ^ (-((n + μ - 1 : ℝ) / 4)) *
              effectiveUpsilon γ (liouvilleFunctional n μ ρ t) ≤
            G'' t + 2 * G' t + (μ * (2 - μ) / 4) / (1 + t) ^ 2 * liouvilleFunctional n μ ρ t) := by
  obtain ⟨c_nl, hc_nl, hnl⟩ := integral_eulerPressureRem_yzTestPsi_ge hn hγ hR
  obtain ⟨c_sup, hc_sup, hsup⟩ := effectiveUpsilon_supermultiplicative hγ
  obtain ⟨u₁, _, hu₁, _, hu_approx⟩ := orliczUpsilon_approx (lt_min hγ one_lt_two)
  set c_G : ℝ := c_nl * c_sup * u₁ * (2 : ℝ) ^ (-μ / 4)
  refine ⟨c_G, by positivity, fun ε T ρ₀ u₀ ρ u hsupp hsol hF0 hF'0 ↦ ?_⟩
  obtain ⟨hT, hρc, _, hρpos, _, _, _, _⟩ := isDampedEulerSolution_iff.mp hsol
  have hfsp := dampedEuler_finite_speed_of_propagation hγ hμ₀ hR hsupp hsol
  obtain ⟨hF_d, hF'_d, hF''_c, hode⟩ := yzFunctional_secondOrder_ode hγ hμ₀ hR hsupp hsol
  set F'' : ℝ → ℝ := fun t ↦
    yzNonlinRHS n γ ρ u t - 2 * yzFunctionalDeriv n ρ t -
      eulerDampingCoeff μ 1 t * (yzFunctionalDeriv n ρ t + yzFunctional n ρ t)
  have hF_pos : ∀ t ∈ Ico 0 T, 0 < yzFunctional n ρ t :=
    (multiplier_integral_lower_bound_and_pos hT hF_d hF'_d hF''_c
      (fun t ht ↦ (hasDerivAt_eulerDampingCoeff μ 1 (by linarith [ht.1])).continuousAt
        |>.continuousWithinAt)
      (fun t ht ↦ eulerDampingCoeff_nonneg hμ₀ (by linarith [ht.1]))
      (fun t ht ↦ scaleInvMultiplierM_pos μ (by linarith [ht.1]))
      (fun t ht ↦ (hasDerivAt_scaleInvMultiplierM μ (by linarith [ht.1])).hasDerivWithinAt)
      continuousOn_const (fun _ _ ↦ le_rfl)
      (fun t ht ↦ by
        rw [hode t ht]
        exact (integral_nonneg fun x ↦ mul_nonneg (eulerPressureRem_nonneg hγ
          (by linarith [hρpos t ht x])) (yzTestPsi_pos hn t x).le).trans
          (integral_eulerPressureRem_le_yzNonlinRHS hsol ht))
      hF0 (by linarith)).1
  obtain ⟨hG_d, hG'_d, hG_ode⟩ := liouvilleTransform_secondOrder_ode (μ := μ) hF_d hF'_d
  let G' : ℝ → ℝ := fun t ↦
    (μ / 2) * (1 + t) ^ (μ / 2 - 1) * yzFunctional n ρ t +
      (1 + t) ^ (μ / 2) * yzFunctionalDeriv n ρ t
  let G'' : ℝ → ℝ := fun t ↦
    (μ / 2) * (μ / 2 - 1) * (1 + t) ^ (μ / 2 - 2) * yzFunctional n ρ t +
      μ * (1 + t) ^ (μ / 2 - 1) * yzFunctionalDeriv n ρ t + (1 + t) ^ (μ / 2) * F'' t
  have hF_c : ContinuousOn (yzFunctional n ρ) (Ico 0 T) := fun t ht ↦ (hF_d t ht).continuousWithinAt
  have hF'_c : ContinuousOn (yzFunctionalDeriv n ρ) (Ico 0 T) := fun t ht ↦
    (hF'_d t ht).continuousWithinAt
  have hrpow_c : ∀ a : ℝ, ContinuousOn (fun t : ℝ ↦ (1 + t) ^ a) (Ico 0 T) := fun a ↦
    (continuousOn_const.add continuousOn_id).rpow_const fun t ht ↦
      Or.inl (show 1 + t ≠ 0 by linarith [ht.1])
  have hG''_c : ContinuousOn G'' (Ico 0 T) :=
    (((continuousOn_const.mul (hrpow_c (μ / 2 - 2))).mul hF_c).add
      ((continuousOn_const.mul (hrpow_c (μ / 2 - 1))).mul hF'_c)).add
      ((hrpow_c (μ / 2)).mul hF''_c)
  refine ⟨G', G'', fun t ht ↦ mul_pos (Real.rpow_pos_of_pos (by linarith [ht.1]) _) (hF_pos t ht),
    hG_d, hG'_d, hG''_c, by simp [G'], fun t ht ↦ ?_⟩
  have h1t : 0 < 1 + t := by linarith [ht.1]
  have h1t2 : 0 < 1 + t ^ 2 := by positivity
  have hρt_cont : Continuous (ρ t) :=
    continuousOn_univ.mp <| (hρc.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun x _ ↦ ⟨ht, mem_univ x⟩).congr
      fun _ _ ↦ rfl
  have hnl_t : c_nl * (1 + t ^ 2) ^ (-((n - 1 : ℝ) / 4)) *
        effectiveUpsilon γ (yzFunctional n ρ t) ≤ yzNonlinRHS n γ ρ u t := by
    rw [yzFunctional_def]
    exact (hnl t ht.1 (ρ t) hρt_cont (fun x ↦ (hρpos t ht x).le)
      (fun x hx ↦ (hfsp t ht x hx).1)).trans (integral_eulerPressureRem_le_yzNonlinRHS hsol ht)
  set p : ℝ := (1 + t) ^ (-μ / 2)
  have hp_pos : 0 < p := Real.rpow_pos_of_pos h1t _
  have hp_le : p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1]) (by linarith)
  have hup_p : u₁ * (1 + t) ^ (-μ) ≤ effectiveUpsilon γ p := by
    have h := (hu_approx p).1
    have hp_abs : |p| ≤ 1 := by rwa [abs_of_pos hp_pos]
    simp only [hp_abs, ↓reduceIte, sq_abs, ← effectiveUpsilon_def] at h
    refine le_trans (le_of_eq ?_) h
    dsimp only [p]
    rw [← Real.rpow_natCast ((1 + t) ^ (-μ / 2)) 2, ← Real.rpow_mul h1t.le]
    congr 2; push_cast; ring
  have hF_eq : p * liouvilleFunctional n μ ρ t = yzFunctional n ρ t := by
    dsimp only [p]
    rw [liouvilleFunctional_def, ← mul_assoc, ← Real.rpow_add h1t,
      show -μ / 2 + μ / 2 = 0 by ring, Real.rpow_zero, one_mul]
  have hsup_t : c_sup * u₁ * (1 + t) ^ (-μ) * effectiveUpsilon γ (liouvilleFunctional n μ ρ t) ≤
      effectiveUpsilon γ (yzFunctional n ρ t) := by
    have h1 := hsup p (liouvilleFunctional n μ ρ t)
    rw [hF_eq] at h1
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hup_p (effectiveUpsilon_nonneg hγ (liouvilleFunctional n μ ρ t)))
      hc_sup.le
    linarith
  have hpow_cmp : (2 : ℝ) ^ (-μ / 4) * (1 + t ^ 2) ^ (-μ / 4) ≤ (1 + t) ^ (-μ / 2) := by
    have h2t : (1 + t) ^ 2 ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_nonneg (1 - t)]
    have h := Real.rpow_le_rpow_of_nonpos (by positivity) h2t (by linarith : -μ / 4 ≤ 0)
    rw [Real.mul_rpow zero_le_two h1t2.le, ← Real.rpow_natCast (1 + t) 2,
      ← Real.rpow_mul h1t.le] at h
    simpa [show (2 : ℝ) * (-μ / 4) = -μ / 2 by ring] using h
  have hbrack : (1 + t ^ 2) ^ (-((n - 1 : ℝ) / 4)) * (1 + t ^ 2) ^ (-μ / 4) =
      (1 + t ^ 2) ^ (-((n + μ - 1 : ℝ) / 4)) := by
    rw [← Real.rpow_add h1t2]; congr 1; ring
  have hmul_mu : (1 + t) ^ (μ / 2) * (1 + t) ^ (-μ) = (1 + t) ^ (-μ / 2) := by
    rw [← Real.rpow_add h1t]; congr 1; ring
  have hstep1 : c_G * (1 + t ^ 2) ^ (-((n + μ - 1 : ℝ) / 4)) *
        effectiveUpsilon γ (liouvilleFunctional n μ ρ t) ≤
      c_nl * (1 + t) ^ (μ / 2) * (1 + t ^ 2) ^ (-((n - 1 : ℝ) / 4)) *
        effectiveUpsilon γ (yzFunctional n ρ t) := by
    have hA : c_G * (1 + t ^ 2) ^ (-((n + μ - 1 : ℝ) / 4)) =
        c_nl * (1 + t ^ 2) ^ (-((n - 1 : ℝ) / 4)) * (c_sup * u₁) *
          ((2 : ℝ) ^ (-μ / 4) * (1 + t ^ 2) ^ (-μ / 4)) := by
      rw [← hbrack]; dsimp only [c_G]; ring
    have hB : c_nl * (1 + t ^ 2) ^ (-((n - 1 : ℝ) / 4)) * (c_sup * u₁) * (1 + t) ^ (-μ / 2) *
          effectiveUpsilon γ (liouvilleFunctional n μ ρ t) =
        (c_nl * (1 + t) ^ (μ / 2) * (1 + t ^ 2) ^ (-((n - 1 : ℝ) / 4))) *
          (c_sup * u₁ * (1 + t) ^ (-μ) * effectiveUpsilon γ (liouvilleFunctional n μ ρ t)) := by
      linear_combination -(c_nl * (1 + t ^ 2) ^ (-((n - 1 : ℝ) / 4)) * (c_sup * u₁) *
        effectiveUpsilon γ (liouvilleFunctional n μ ρ t)) * hmul_mu
    calc
      c_G * (1 + t ^ 2) ^ (-((n + μ - 1 : ℝ) / 4)) *
            effectiveUpsilon γ (liouvilleFunctional n μ ρ t)
          = (c_nl * (1 + t ^ 2) ^ (-((n - 1 : ℝ) / 4)) * (c_sup * u₁)) *
              ((2 : ℝ) ^ (-μ / 4) * (1 + t ^ 2) ^ (-μ / 4)) *
              effectiveUpsilon γ (liouvilleFunctional n μ ρ t) := by rw [hA]
      _ ≤ (c_nl * (1 + t ^ 2) ^ (-((n - 1 : ℝ) / 4)) * (c_sup * u₁)) * (1 + t) ^ (-μ / 2) *
              effectiveUpsilon γ (liouvilleFunctional n μ ρ t) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_cmp (by positivity))
              (effectiveUpsilon_nonneg hγ _)
      _ = (c_nl * (1 + t) ^ (μ / 2) * (1 + t ^ 2) ^ (-((n - 1 : ℝ) / 4))) *
              (c_sup * u₁ * (1 + t) ^ (-μ) * effectiveUpsilon γ (liouvilleFunctional n μ ρ t)) := hB
      _ ≤ (c_nl * (1 + t) ^ (μ / 2) * (1 + t ^ 2) ^ (-((n - 1 : ℝ) / 4))) *
              effectiveUpsilon γ (yzFunctional n ρ t) :=
            mul_le_mul_of_nonneg_left hsup_t (by positivity)
  have hstep2 := mul_le_mul_of_nonneg_left hnl_t (Real.rpow_pos_of_pos h1t (μ / 2)).le
  have hG_eq : G'' t + 2 * G' t + (μ * (2 - μ) / 4) / (1 + t) ^ 2 * liouvilleFunctional n μ ρ t =
      (1 + t) ^ (μ / 2) * yzNonlinRHS n γ ρ u t := by
    have h := hG_ode t ht; dsimp only at h
    rw [liouvilleFunctional_def]; dsimp only [G', G'']
    rw [h, hode t ht]
  rw [hG_eq]
  linarith [hstep1, hstep2]

/-- Integrated lower bound `\eqref{eq:G4}` and consequent double-integral lower bound for `G`
obtained by multiplying the Liouville differential inequality by `critMultiplierL μ` and applying
`\eqref{eq:G3}` followed by the `exp (2 * t)` integrating factor. -/
theorem liouvilleFunctional_double_integral_lower_bound {μ T F0 F'0 : ℝ}
    (hμ₀ : 0 ≤ μ) (hμ₂ : μ ≤ 2) {G G' G'' q : ℝ → ℝ}
    (hG0 : G 0 = F0) (hG'0 : G' 0 = (μ / 2) * F0 + F'0)
    (hG_nn : ∀ t ∈ Ico 0 T, 0 ≤ G t)
    (hG' : ∀ t ∈ Ico 0 T, HasDerivWithinAt G (G' t) (Ico 0 T) t)
    (hG'' : ∀ t ∈ Ico 0 T, HasDerivWithinAt G' (G'' t) (Ico 0 T) t)
    (hG''_cont : ContinuousOn G'' (Ico 0 T))
    (hq_cont : ContinuousOn q (Ico 0 T)) (hq_nn : ∀ t ∈ Ico 0 T, 0 ≤ q t)
    (hineq : ∀ t ∈ Ico 0 T, q t ≤ G'' t + 2 * G' t + (μ * (2 - μ) / 4) / (1 + t) ^ 2 * G t) :
    let g₀ : ℝ := critMultiplierL μ 0 * (F'0 + F0 + ((μ ^ 2 + 2 * μ + 8) / 8) * F0)
    (∀ t ∈ Ico 0 T,
      g₀ + ∫ s in (0 : ℝ)..t, critMultiplierL μ s * q s ≤
        ((μ * (2 - μ) / 8) / (1 + t) ^ 2 * critMultiplierL μ t * G t +
          critMultiplierL μ t * G' t) + 2 * (critMultiplierL μ t * G t)) ∧
    (∀ t ∈ Ico 0 T,
      critMultiplierL μ 0 * F0 * Real.exp (-2 * t) + g₀ * ((1 - Real.exp (-2 * t)) / 2) +
        critMultiplierL μ 0 * Real.exp (-2 * t) *
          (∫ s in (0 : ℝ)..t, Real.exp (2 * s) * (∫ r in (0 : ℝ)..s, q r)) ≤ G t) := by
  intro g₀
  let l := critMultiplierL μ
  let l' : ℝ → ℝ := fun s ↦ (μ * (2 - μ) / 8) / (1 + s) ^ 2 * l s
  let l'' : ℝ → ℝ := fun s ↦
    ((μ * (2 - μ) / 8) ^ 2 / (1 + s) ^ 4 - 2 * (μ * (2 - μ) / 8) / (1 + s) ^ 3) * l s
  let lG : ℝ → ℝ := fun s ↦ l s * G s
  let lG' : ℝ → ℝ := fun s ↦ l' s * G s + l s * G' s
  let lG'' : ℝ → ℝ := fun s ↦ l'' s * G s + 2 * l' s * G' s + l s * G'' s
  have hG_c : ContinuousOn G (Ico 0 T) := fun s hs ↦ (hG' s hs).continuousWithinAt
  have hG'_c : ContinuousOn G' (Ico 0 T) := fun s hs ↦ (hG'' s hs).continuousWithinAt
  have hl_c : ContinuousOn l (Ico 0 T) := fun s hs ↦
    (hasDerivAt_critMultiplierL μ (by linarith [hs.1])).continuousAt.continuousWithinAt
  have hl'_c : ContinuousOn l' (Ico 0 T) := fun s hs ↦
    (hasDerivAt_critMultiplierL_deriv μ (by linarith [hs.1])).continuousAt.continuousWithinAt
  have hl''_c : ContinuousOn l'' (Ico 0 T) :=
    ((continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 4)
      fun s hs ↦ pow_ne_zero 4 (show (1 + s : ℝ) ≠ 0 by linarith [hs.1])).sub
      (continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 3)
        fun s hs ↦ pow_ne_zero 3 (show (1 + s : ℝ) ≠ 0 by linarith [hs.1]))).mul hl_c
  have hlG_d : ∀ s ∈ Ico 0 T, HasDerivWithinAt lG (lG' s) (Ico 0 T) s := fun s hs ↦
    ((hasDerivAt_critMultiplierL μ (by linarith [hs.1])).hasDerivWithinAt).mul (hG' s hs)
  have hlG'_d : ∀ s ∈ Ico 0 T, HasDerivWithinAt lG' (lG'' s) (Ico 0 T) s := fun s hs ↦ by
    have hd1 := ((hasDerivAt_critMultiplierL_deriv μ (by linarith [hs.1])).hasDerivWithinAt).mul
      (hG' s hs)
    have hd2 := ((hasDerivAt_critMultiplierL μ (by linarith [hs.1])).hasDerivWithinAt).mul
      (hG'' s hs)
    exact (hd1.add hd2).congr_deriv (by dsimp only [lG'']; ring)
  have hlG'_c : ContinuousOn lG' (Ico 0 T) := (hl'_c.mul hG_c).add (hl_c.mul hG'_c)
  have hlG''_c : ContinuousOn lG'' (Ico 0 T) :=
    ((hl''_c.mul hG_c).add ((continuousOn_const.mul hl'_c).mul hG'_c)).add (hl_c.mul hG''_cont)
  have hG4 : ∀ t ∈ Ico 0 T, g₀ + ∫ s in (0 : ℝ)..t, l s * q s ≤ lG' t + 2 * lG t := fun t ht ↦ by
    have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hi_lq : IntervalIntegrable (fun s ↦ l s * q s) volume 0 t :=
      ((hl_c.mul hq_cont).mono hsub).intervalIntegrable_of_Icc ht.1
    have hi_ibp : IntervalIntegrable (fun s ↦ l'' s * G s + 2 * l' s * G' s) volume 0 t :=
      (((hl''_c.mul hG_c).add ((continuousOn_const.mul hl'_c).mul hG'_c)).mono
        hsub).intervalIntegrable_of_Icc ht.1
    have hi_lhs : IntervalIntegrable (fun s ↦ lG'' s + 2 * lG' s) volume 0 t :=
      ((hlG''_c.add (continuousOn_const.mul hlG'_c)).mono hsub).intervalIntegrable_of_Icc ht.1
    have hftc : ∫ s in (0 : ℝ)..t, (lG'' s + 2 * lG' s) =
        (lG' t + 2 * lG t) - (lG' 0 + 2 * lG 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        ((hlG'_c.add (continuousOn_const.mul (hl_c.mul hG_c))).mono hsub)
        (fun s hs ↦ by
          have hsT := hsub (Ioo_subset_Icc_self hs)
          exact ((hlG'_d s hsT).hasDerivAt (Ico_mem_nhds hs.1 hsT.2)).add
            (((hlG_d s hsT).hasDerivAt (Ico_mem_nhds hs.1 hsT.2)).const_mul 2))
        hi_lhs
    have hmono := intervalIntegral.integral_mono_on ht.1 (hi_lq.add hi_ibp) hi_lhs fun s hs ↦ by
      have hsT := hsub hs
      have hmul := mul_le_mul_of_nonneg_left (hineq s hsT) (critMultiplierL_pos μ s).le
      dsimp only [l, l', l'', lG', lG''] at hmul ⊢
      linear_combination hmul
    have hG3 := critMultiplierL_integral_lower_bound hμ₀ hμ₂ ht hG' hG'_c hG_nn
    have hg0_eq : (lG' 0 + 2 * lG 0) - (μ * (2 - μ) / 4) * critMultiplierL μ 0 * G 0 = g₀ := by
      dsimp only [lG', lG, l', l, g₀]; rw [hG0, hG'0]; ring
    rw [intervalIntegral.integral_add hi_lq hi_ibp, hftc] at hmono
    dsimp only [l, l', l''] at hmono ⊢
    dsimp only at hG3
    linarith
  refine ⟨hG4, fun t ht ↦ ?_⟩
  have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have he2_c : ContinuousOn (fun s ↦ Real.exp (2 * s)) (Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hIq_c : ContinuousOn (fun s ↦ ∫ r in (0 : ℝ)..s, q r) (Icc 0 t) := fun s hs ↦
    (hasDerivWithinAt_integral_Ico_open hq_cont (hsub hs)).continuousWithinAt.mono hsub
  have hi_g0 : IntervalIntegrable (fun s ↦ g₀ * Real.exp (2 * s)) volume 0 t :=
    (continuousOn_const.mul he2_c).intervalIntegrable_of_Icc ht.1
  have hi_dbl : IntervalIntegrable
      (fun s ↦ critMultiplierL μ 0 * (Real.exp (2 * s) * ∫ r in (0 : ℝ)..s, q r)) volume 0 t :=
    (continuousOn_const.mul (he2_c.mul hIq_c)).intervalIntegrable_of_Icc ht.1
  have hi_rhs : IntervalIntegrable
      (fun s ↦ Real.exp (2 * s) * (lG' s + 2 * lG s)) volume 0 t :=
    (he2_c.mul ((hlG'_c.add (continuousOn_const.mul (hl_c.mul hG_c))).mono
      hsub)).intervalIntegrable_of_Icc ht.1
  have hexp_d : ∀ s : ℝ, HasDerivAt (fun τ ↦ Real.exp (2 * τ)) (2 * Real.exp (2 * s)) s :=
    fun s ↦ by simpa [mul_comm] using (((hasDerivAt_id s).const_mul 2).congr_deriv (mul_one 2)).exp
  have hftc_lhs : ∫ s in (0 : ℝ)..t, g₀ * Real.exp (2 * s) =
      g₀ * ((Real.exp (2 * t) - 1) / 2) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (continuousOn_const.mul (he2_c.div_const 2))
      (fun s _ ↦ (((hexp_d s).div_const 2).const_mul g₀).congr_deriv (by ring)) hi_g0
    dsimp only [Pi.mul_apply, Pi.div_apply] at h
    rw [h, mul_zero, Real.exp_zero]; ring
  have hftc_rhs : ∫ s in (0 : ℝ)..t, Real.exp (2 * s) * (lG' s + 2 * lG s) =
      Real.exp (2 * t) * lG t - lG 0 := by
    simpa [lG] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (he2_c.mul ((hl_c.mul hG_c).mono hsub))
      (fun s hs ↦ by
        have hsT := hsub (Ioo_subset_Icc_self hs)
        exact ((hexp_d s).mul ((hlG_d s hsT).hasDerivAt (Ico_mem_nhds hs.1 hsT.2))).congr_deriv
          (by ring))
      hi_rhs
  have hmono2 := intervalIntegral.integral_mono_on ht.1 (hi_g0.add hi_dbl) hi_rhs fun s hs ↦ by
    have hsT := hsub hs
    have hsub_s : Icc 0 s ⊆ Ico 0 T := fun r hr ↦ ⟨hr.1, hr.2.trans_lt hsT.2⟩
    have hql_le : critMultiplierL μ 0 * ∫ r in (0 : ℝ)..s, q r ≤
        ∫ r in (0 : ℝ)..s, l r * q r := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hs.1
        ((continuousOn_const.mul (hq_cont.mono hsub_s)).intervalIntegrable_of_Icc hs.1)
        (((hl_c.mul hq_cont).mono hsub_s).intervalIntegrable_of_Icc hs.1)
        fun r hr ↦ mul_le_mul_of_nonneg_right (critMultiplierL_bounds hμ₀ hμ₂ hr.1).2.1
          (hq_nn r (hsub_s hr))
    have h1 := mul_le_mul_of_nonneg_left (hG4 s hsT) (Real.exp_pos (2 * s)).le
    have h2 := mul_le_mul_of_nonneg_left hql_le (Real.exp_pos (2 * s)).le
    linarith
  rw [intervalIntegral.integral_add hi_g0 hi_dbl, hftc_lhs, intervalIntegral.integral_const_mul,
    hftc_rhs] at hmono2
  have hmul_e := mul_le_mul_of_nonneg_left hmono2 (Real.exp_pos (-2 * t)).le
  have hexp_cancel : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by
    rw [← Real.exp_add]; simp
  have hlG_le : lG t ≤ G t := by
    dsimp only [lG, l]
    exact mul_le_of_le_one_left (hG_nn t ht) (critMultiplierL_bounds hμ₀ hμ₂ ht.1).2.2
  have hsimp1 : Real.exp (-2 * t) * (Real.exp (2 * t) * lG t - lG 0) =
      lG t - critMultiplierL μ 0 * F0 * Real.exp (-2 * t) := by
    dsimp only [lG, l]; rw [hG0]; linear_combination lG t * hexp_cancel
  have hsimp2 : Real.exp (-2 * t) * (g₀ * ((Real.exp (2 * t) - 1) / 2)) =
      g₀ * ((1 - Real.exp (-2 * t)) / 2) := by
    linear_combination (g₀ / 2) * hexp_cancel
  rw [hsimp1] at hmul_e
  linarith [hsimp2, hlG_le]

/-- Auxiliary double-integral functional `\overline{G}(t)` (Section 6, lines 2461–2507): reduces
the Liouville differential inequality `\eqref{eq:G1}` to the damped second-order inequality
`(l(0) c_G) * (1 + t ^ 2) ^ (-p) * effectiveUpsilon γ (H t) ≤ H'' t + 2 * H' t` with
`H 0 = l(0) F(0) / 2` and `H' 0 = l(0) (F'(0) + F(0) + (μ (μ + 2) / 8) F(0)) > 0`. -/
theorem liouvilleFunctional_aux_reduction {μ γ T c_G p F0 F'0 : ℝ}
    (hγ : 1 < γ) (hμ₀ : 0 ≤ μ) (hμ₂ : μ ≤ 2) (hc_G : 0 < c_G)
    {G G' G'' : ℝ → ℝ} (hG0 : G 0 = F0) (hG'0 : G' 0 = (μ / 2) * F0 + F'0)
    (hF0 : 0 < F0) (hF'0 : 0 < F'0 + F0)
    (hG_pos : ∀ t ∈ Ico 0 T, 0 < G t)
    (hG' : ∀ t ∈ Ico 0 T, HasDerivWithinAt G (G' t) (Ico 0 T) t)
    (hG'' : ∀ t ∈ Ico 0 T, HasDerivWithinAt G' (G'' t) (Ico 0 T) t)
    (hG''_cont : ContinuousOn G'' (Ico 0 T))
    (hineq : ∀ t ∈ Ico 0 T,
      c_G * (1 + t ^ 2) ^ (-p) * effectiveUpsilon γ (G t) ≤
        G'' t + 2 * G' t + (μ * (2 - μ) / 4) / (1 + t) ^ 2 * G t) :
    ∃ H H' H'' : ℝ → ℝ,
      (∀ t ∈ Ico 0 T, 0 < H t ∧ H t ≤ G t) ∧
      H 0 = critMultiplierL μ 0 * F0 / 2 ∧
      H' 0 = critMultiplierL μ 0 * (F'0 + F0 + (μ * (μ + 2) / 8) * F0) ∧
      0 < H' 0 ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt H (H' t) (Ico 0 T) t) ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt H' (H'' t) (Ico 0 T) t) ∧
      (∀ t ∈ Ico 0 T,
        (critMultiplierL μ 0 * c_G) * (1 + t ^ 2) ^ (-p) * effectiveUpsilon γ (H t) ≤
          H'' t + 2 * H' t) := by
  let q_G : ℝ → ℝ := fun r ↦ c_G * (1 + r ^ 2) ^ (-p) * effectiveUpsilon γ (G r)
  have hG_c : ContinuousOn G (Ico 0 T) := fun t ht ↦ (hG' t ht).continuousWithinAt
  have hup_c : Continuous (effectiveUpsilon γ) := by
    have heq : effectiveUpsilon γ = orliczUpsilon (min γ 2) := funext (effectiveUpsilon_def γ)
    rw [heq]; exact (isNFunction_orliczUpsilon (lt_min hγ one_lt_two)).continuous
  have hqG_c : ContinuousOn q_G (Ico 0 T) :=
    (continuousOn_const.mul ((continuousOn_const.add (continuousOn_id.pow 2)).rpow_const
      fun r _ ↦ Or.inl (show 1 + r ^ 2 ≠ 0 by positivity))).mul (hup_c.comp_continuousOn hG_c)
  have hqG_nn : ∀ r ∈ Ico 0 T, 0 ≤ q_G r := fun r _ ↦
    mul_nonneg (mul_nonneg hc_G.le (Real.rpow_pos_of_pos (by positivity) _).le)
      (effectiveUpsilon_nonneg hγ _)
  have hG_lb := (liouvilleFunctional_double_integral_lower_bound hμ₀ hμ₂ hG0 hG'0
    (fun t ht ↦ (hG_pos t ht).le) hG' hG'' hG''_cont hqG_c hqG_nn hineq).2
  let l0 : ℝ := critMultiplierL μ 0
  have hl0 : 0 < l0 := critMultiplierL_pos μ 0
  let A₀ : ℝ := l0 * F0 / 2
  let B₀ : ℝ := l0 * (F'0 + F0 + ((μ ^ 2 + 2 * μ + 8) / 8) * F0)
  let q : ℝ → ℝ := fun r ↦ l0 * q_G r
  have hq_c : ContinuousOn q (Ico 0 T) := continuousOn_const.mul hqG_c
  let I₁ : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, q r
  have hI₁_d : ∀ s ∈ Ico 0 T, HasDerivWithinAt I₁ (q s) (Ico 0 T) s := fun s hs ↦
    hasDerivWithinAt_integral_Ico_open hq_c hs
  have heI₁_c : ContinuousOn (fun s ↦ Real.exp (2 * s) * I₁ s) (Ico 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (fun s hs ↦ (hI₁_d s hs).continuousWithinAt)
  let I₂ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (2 * s) * I₁ s
  have hI₂_d : ∀ t ∈ Ico 0 T, HasDerivWithinAt I₂ (Real.exp (2 * t) * I₁ t) (Ico 0 T) t :=
    fun t ht ↦ hasDerivWithinAt_integral_Ico_open heI₁_c ht
  let H : ℝ → ℝ := fun t ↦
    A₀ * Real.exp (-2 * t) + B₀ * ((1 - Real.exp (-2 * t)) / 2) + Real.exp (-2 * t) * I₂ t
  let H' : ℝ → ℝ := fun t ↦ B₀ + I₁ t - 2 * H t
  let H'' : ℝ → ℝ := fun t ↦ q t - 2 * H' t
  have hH_d : ∀ t ∈ Ico 0 T, HasDerivWithinAt H (H' t) (Ico 0 T) t := fun t ht ↦ by
    have hrew : H = fun s ↦ B₀ / 2 + Real.exp (-2 * s) * (A₀ - B₀ / 2 + I₂ s) :=
      funext fun s ↦ by dsimp only [H]; ring
    have hem : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
      simpa [mul_comm] using (((hasDerivAt_id t).const_mul (-2)).congr_deriv (mul_one (-2))).exp
    have hprod := hem.hasDerivWithinAt.mul
      ((hasDerivWithinAt_const t (Ico 0 T) (A₀ - B₀ / 2)).add (hI₂_d t ht))
    rw [hrew]
    refine ((hasDerivWithinAt_const t (Ico 0 T) (B₀ / 2)).add hprod).congr_deriv ?_
    have hexp : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by rw [← Real.exp_add]; simp
    dsimp only [H', H, Pi.add_apply]; linear_combination I₁ t * hexp
  have hH'_d : ∀ t ∈ Ico 0 T, HasDerivWithinAt H' (H'' t) (Ico 0 T) t := fun t ht ↦
    (((hasDerivWithinAt_const t (Ico 0 T) B₀).add (hI₁_d t ht)).sub
      ((hH_d t ht).const_mul 2)).congr_deriv (by dsimp only [H'']; ring)
  have hH0 : H 0 = A₀ := by simp [H, I₂]
  have hH'0_eq : H' 0 = l0 * (F'0 + F0 + (μ * (μ + 2) / 8) * F0) := by
    dsimp only [H']; rw [hH0]; simp only [I₁, intervalIntegral.integral_same]
    dsimp only [A₀, B₀]; ring
  have hH'0_pos : 0 < H' 0 := by
    rw [hH'0_eq]
    have hterm : 0 ≤ μ * (μ + 2) / 8 * F0 := by positivity
    exact mul_pos hl0 (by linarith)
  have hH_bounds : ∀ t ∈ Ico 0 T, 0 < H t ∧ H t ≤ G t := fun t ht ↦ by
    have hI₂_eq : I₂ t = l0 * ∫ s in (0 : ℝ)..t, Real.exp (2 * s) * ∫ r in (0 : ℝ)..s, q_G r := by
      dsimp only [I₂, I₁, q]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]; ring
    have hI₂_nn : 0 ≤ I₂ t := intervalIntegral.integral_nonneg ht.1 fun s hs ↦
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg hs.1 fun r hr ↦
        mul_nonneg hl0.le (hqG_nn r ⟨hr.1, (hr.2.trans hs.2).trans_lt ht.2⟩))
    have hB0_pos : 0 < B₀ := mul_pos hl0 (by nlinarith)
    have h1e_nn : 0 ≤ 1 - Real.exp (-2 * t) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [ht.1]))
    have hA0_pos : 0 < A₀ * Real.exp (-2 * t) :=
      mul_pos (div_pos (mul_pos hl0 hF0) two_pos) (Real.exp_pos _)
    refine ⟨by dsimp only [H]; nlinarith [Real.exp_pos (-2 * t)], ?_⟩
    have hlb := hG_lb t ht
    dsimp only [H]; rw [hI₂_eq]; dsimp only [A₀, B₀, l0] at hA0_pos ⊢
    linarith [hA0_pos]
  refine ⟨H, H', H'', hH_bounds, hH0, hH'0_eq, hH'0_pos, hH_d, hH'_d, fun t ht ↦ ?_⟩
  have hup_le : effectiveUpsilon γ (H t) ≤ effectiveUpsilon γ (G t) :=
    (strictMonoOn_effectiveUpsilon hγ).monotoneOn (hH_bounds t ht).1.le (hG_pos t ht).le
      (hH_bounds t ht).2
  have hode_H : H'' t + 2 * H' t = l0 * q_G t := by dsimp only [H'', q]; ring
  rw [hode_H]; dsimp only [q_G, l0]
  calc
    critMultiplierL μ 0 * c_G * (1 + t ^ 2) ^ (-p) * effectiveUpsilon γ (H t)
        ≤ critMultiplierL μ 0 * c_G * (1 + t ^ 2) ^ (-p) * effectiveUpsilon γ (G t) :=
          mul_le_mul_of_nonneg_left hup_le (by positivity)
    _ = critMultiplierL μ 0 * (c_G * (1 + t ^ 2) ^ (-p) * effectiveUpsilon γ (G t)) := by ring

end LiouvilleFunctional

/-! ### 3. Theorem 2, Corollaries, and Intended-Domain Witness -/

section Theorem2

/-- **Theorem 2 (`\label{thm2}`, `arXiv:2211.11377v1`)**: for $n \in \{1, 2\}$, $\gamma > 1$,
scale-invariant damping $\lambda = 1$, $0 \le \mu \le 3 - n$, and compactly supported smooth
initial perturbations $\rho_0, u_0 \in C_c^\infty(\mathbb{R}^n)$ satisfying
$0 < \int \rho_0 \varphi$ and $0 < \int u_0 \cdot \nabla\varphi$, there exist $\varepsilon_0 > 0$
and $C > 0$ such that for every $\varepsilon \in (0, \varepsilon_0]$, the lifespan satisfies
$0 < T_\varepsilon < \infty$ with upper bound $T_\varepsilon \le C \varepsilon^{-2/(3-n-\mu)}$
when $\mu < 3 - n$ and $T_\varepsilon \le \exp(C \varepsilon^{-1})$ when $\mu = 3 - n$. -/
theorem thm2 {n : ℕ} (hn : n ∈ ({1, 2} : Set ℕ)) {γ μ R : ℝ}
    (hγ : 1 < γ) (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 3 - (n : ℝ)) (hR : 0 < R)
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hρ₀ : ContDiff ℝ ∞ ρ₀) (hu₀ : ContDiff ℝ ∞ u₀)
    (hsupp : ∀ x, R < ‖x‖ → ρ₀ x = 0 ∧ u₀ x = 0)
    (hρ₀_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin n), ρ₀ x * yzTestPhi n x)
    (hu₀_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n,
      u₀ x i * fderiv ℝ (yzTestPhi n) x (EuclideanSpace.single i 1)) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Ioc 0 ε₀,
      (0 : WithTop ℝ) < eulerLifespan n γ (1 / γ) 1 μ 1 ε ρ₀ u₀ ∧
      eulerLifespan n γ (1 / γ) 1 μ 1 ε ρ₀ u₀ ≠ ⊤ ∧
      (∀ T > 0, ∀ ρ u, IsDampedEulerSolution γ (1 / γ) 1 μ 1 ε T ρ₀ u₀ ρ u →
        if μ < 3 - (n : ℝ) then T ≤ C * ε ^ (-(2 / (3 - (n : ℝ) - μ)))
        else T ≤ Real.exp (C * ε ^ (-1 : ℝ))) ∧
      eulerLifespan n γ (1 / γ) 1 μ 1 ε ρ₀ u₀ ≤
        if μ < 3 - (n : ℝ) then ↑(C * ε ^ (-(2 / (3 - (n : ℝ) - μ))))
        else ↑(Real.exp (C * ε ^ (-1 : ℝ))) := by
  have hn_pos : 0 < n := by rcases hn with rfl | rfl <;> omega
  have hμ₂ : μ ≤ 2 := by rcases hn with rfl | rfl <;> norm_num at hμ₁ <;> linarith
  set lam_LZ : ℝ := ((n : ℝ) + μ - 1) / 2
  have hlam₀ : 0 ≤ lam_LZ := by
    dsimp only [lam_LZ]; rcases hn with rfl | rfl <;> norm_num <;> linarith
  have hlam₁ : lam_LZ ≤ 1 := by dsimp only [lam_LZ]; linarith
  obtain ⟨ε_init, hε_init, hinit_pos⟩ :=
    exists_eps_yzFunctional_init_pos hρ₀.continuous hu₀.continuous hsupp hρ₀_pos hu₀_pos
  obtain ⟨ε_loc, hε_loc, hloc⟩ :=
    exists_eps_dampedEuler_local_existence (lam := 1) hγ hμ₀ hR hρ₀ hu₀ hsupp
  obtain ⟨c_G, hc_G, hG_ode⟩ := liouvilleFunctional_nonlin_ode_lower_bound hn_pos hγ hμ₀ hR
  obtain ⟨ε_LZ, hε_LZ, C_LZ, hC_LZ, hLZ⟩ := liZhou_lifespan_le_of_damped_two hlam₀ hlam₁
    (mul_pos (critMultiplierL_pos μ 0) hc_G) (isTwoPowerGrowth_effectiveUpsilon hγ)
  set I₀ : ℝ := ∫ x : EuclideanSpace ℝ (Fin n), ρ₀ x * yzTestPhi n x
  set k₀ : ℝ := critMultiplierL μ 0 * I₀ / 2
  have hk₀ : 0 < k₀ := div_pos (mul_pos (critMultiplierL_pos μ 0) hρ₀_pos) two_pos
  set ε₀ : ℝ := min (min ε_init (ε_loc / 2)) (ε_LZ / k₀)
  have hε₀ : 0 < ε₀ := lt_min (lt_min hε_init (half_pos hε_loc)) (div_pos hε_LZ hk₀)
  set C : ℝ :=
    if μ < 3 - (n : ℝ) then C_LZ * k₀ ^ (-(2 / (3 - (n : ℝ) - μ))) else C_LZ * k₀ ^ (-1 : ℝ)
  have hC : 0 < C := by
    dsimp only [C]; split_ifs <;> exact mul_pos hC_LZ (Real.rpow_pos_of_pos hk₀ _)
  refine ⟨ε₀, hε₀, C, hC, fun ε hε ↦ ?_⟩
  have hε_init_mem : ε ∈ Ioc 0 ε_init :=
    ⟨hε.1, hε.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hε_loc_mem : ε ∈ Ioo 0 ε_loc :=
    ⟨hε.1, lt_of_le_of_lt (hε.2.trans ((min_le_left _ _).trans (min_le_right _ _)))
      (half_lt_self hε_loc)⟩
  have hε_LZ_mem : k₀ * ε ∈ Ioc 0 ε_LZ :=
    ⟨mul_pos hk₀ hε.1, (mul_le_mul_of_nonneg_left (hε.2.trans (min_le_right _ _)) hk₀.le).trans_eq
      (mul_div_cancel₀ ε_LZ hk₀.ne')⟩
  obtain ⟨_, ⟨T_loc, hT_loc, ρ_loc, u_loc, hsol_loc⟩, hlife_pos⟩ := hloc ε hε_loc_mem
  have hT_bound : ∀ T > 0, ∀ ρ u, IsDampedEulerSolution γ (1 / γ) 1 μ 1 ε T ρ₀ u₀ ρ u →
      if μ < 3 - (n : ℝ) then T ≤ C * ε ^ (-(2 / (3 - (n : ℝ) - μ)))
      else T ≤ Real.exp (C * ε ^ (-1 : ℝ)) := fun T hT ρ u hsol ↦ by
    have hF0_eq : yzFunctional n ρ 0 = ε * I₀ := yzFunctional_zero hsol
    have hF0_pos : 0 < yzFunctional n ρ 0 := hF0_eq ▸ (hinit_pos ε hε_init_mem).1
    have hF'0_pos : 0 < yzFunctionalDeriv n ρ 0 + yzFunctional n ρ 0 :=
      (yzFunctional_init_deriv_add_eq hsupp hsol).symm ▸ (hinit_pos ε hε_init_mem).2
    obtain ⟨G', G'', hG_pos, hG_d, hG'_d, hG''_c, hG'0, hG_ineq⟩ :=
      hG_ode ε T hsupp hsol hF0_pos hF'0_pos
    obtain ⟨H, H', H'', _, hH0, _, hH'0_pos, hH_d, hH'_d, hH_ineq⟩ :=
      liouvilleFunctional_aux_reduction (p := lam_LZ / 2) hγ hμ₀ hμ₂ hc_G
        (liouvilleFunctional_zero n μ ρ) hG'0 hF0_pos hF'0_pos hG_pos hG_d hG'_d hG''_c
        (fun t ht ↦ by
          simpa only [lam_LZ, show ((n : ℝ) + μ - 1) / 2 / 2 = ((n : ℝ) + μ - 1) / 4 by ring] using
            hG_ineq t ht)
    have hH0_eq : H 0 = k₀ * ε := by rw [hH0, hF0_eq]; dsimp only [k₀]; ring
    have hraw := hLZ (k₀ * ε) hε_LZ_mem T hT H H' H'' hH_d hH'_d hH_ineq hH0_eq hH'0_pos.le
    by_cases hsub : μ < 3 - (n : ℝ)
    · have hlam_lt : lam_LZ < 1 := by dsimp only [lam_LZ]; linarith
      simp only [hlam_lt, ↓reduceIte] at hraw; simp only [hsub, ↓reduceIte]
      have h1 : 1 - lam_LZ = (3 - (n : ℝ) - μ) / 2 := by dsimp only [lam_LZ]; ring
      have hexp : -(1 / (1 - lam_LZ)) = -(2 / (3 - (n : ℝ) - μ)) := by rw [h1, one_div_div]
      rw [hexp, Real.mul_rpow hk₀.le hε.1.le, ← mul_assoc] at hraw
      simpa only [C, hsub, ↓reduceIte] using hraw
    · have hlam_nlt : ¬ lam_LZ < 1 := by dsimp only [lam_LZ]; linarith
      simp only [hlam_nlt, ↓reduceIte] at hraw; simp only [hsub, ↓reduceIte]
      rw [Real.mul_rpow hk₀.le hε.1.le, ← mul_assoc] at hraw
      simpa only [C, hsub, ↓reduceIte] using hraw
  have hlife_le : eulerLifespan n γ (1 / γ) 1 μ 1 ε ρ₀ u₀ ≤
      if μ < 3 - (n : ℝ) then ↑(C * ε ^ (-(2 / (3 - (n : ℝ) - μ))))
      else ↑(Real.exp (C * ε ^ (-1 : ℝ))) := by
    rw [eulerLifespan_def]
    refine csSup_le ⟨(T_loc : WithTop ℝ), T_loc, ⟨hT_loc, ρ_loc, u_loc, hsol_loc⟩, rfl⟩ ?_
    rintro _ ⟨T, ⟨hT, ρ, u, hsol⟩, rfl⟩
    have hbd := hT_bound T hT ρ u hsol
    split_ifs at hbd ⊢ <;> exact WithTop.coe_le_coe.mpr hbd
  have hlife_ne_top : eulerLifespan n γ (1 / γ) 1 μ 1 ε ρ₀ u₀ ≠ ⊤ :=
    ne_top_of_le_ne_top (by split_ifs <;> exact WithTop.coe_ne_top) hlife_le
  exact ⟨hlife_pos, hlife_ne_top, hT_bound, hlife_le⟩

/-- Subcritical specialization of `thm2` (`0 ≤ μ < 3 - n`): polynomial lifespan upper bound
`T_ε ≤ C * ε ^ (-(2 / (3 - n - μ)))`. -/
theorem thm2_subcritical {n : ℕ} (hn : n ∈ ({1, 2} : Set ℕ)) {γ μ R : ℝ}
    (hγ : 1 < γ) (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 3 - (n : ℝ)) (hR : 0 < R)
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hρ₀ : ContDiff ℝ ∞ ρ₀) (hu₀ : ContDiff ℝ ∞ u₀)
    (hsupp : ∀ x, R < ‖x‖ → ρ₀ x = 0 ∧ u₀ x = 0)
    (hρ₀_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin n), ρ₀ x * yzTestPhi n x)
    (hu₀_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n,
      u₀ x i * fderiv ℝ (yzTestPhi n) x (EuclideanSpace.single i 1)) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Ioc 0 ε₀,
      (0 : WithTop ℝ) < eulerLifespan n γ (1 / γ) 1 μ 1 ε ρ₀ u₀ ∧
      eulerLifespan n γ (1 / γ) 1 μ 1 ε ρ₀ u₀ ≠ ⊤ ∧
      (∀ T > 0, ∀ ρ u, IsDampedEulerSolution γ (1 / γ) 1 μ 1 ε T ρ₀ u₀ ρ u →
        T ≤ C * ε ^ (-(2 / (3 - (n : ℝ) - μ)))) ∧
      eulerLifespan n γ (1 / γ) 1 μ 1 ε ρ₀ u₀ ≤
        ↑(C * ε ^ (-(2 / (3 - (n : ℝ) - μ)))) := by
  obtain ⟨ε₀, hε₀, C, hC, hmain⟩ :=
    thm2 hn hγ hμ₀ hμ₁.le hR hρ₀ hu₀ hsupp hρ₀_pos hu₀_pos
  refine ⟨ε₀, hε₀, C, hC, fun ε hε ↦ ?_⟩
  obtain ⟨hpos, hne, hT, hle⟩ := hmain ε hε
  simp only [hμ₁, ↓reduceIte] at hT hle
  exact ⟨hpos, hne, hT, hle⟩

/-- Critical specialization of `thm2` (`μ = 3 - n`): exponential lifespan upper bound
`T_ε ≤ exp (C * ε ^ (-1))`. -/
theorem thm2_critical {n : ℕ} (hn : n ∈ ({1, 2} : Set ℕ)) {γ μ R : ℝ}
    (hγ : 1 < γ) (hμ : μ = 3 - (n : ℝ)) (hR : 0 < R)
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hρ₀ : ContDiff ℝ ∞ ρ₀) (hu₀ : ContDiff ℝ ∞ u₀)
    (hsupp : ∀ x, R < ‖x‖ → ρ₀ x = 0 ∧ u₀ x = 0)
    (hρ₀_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin n), ρ₀ x * yzTestPhi n x)
    (hu₀_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n,
      u₀ x i * fderiv ℝ (yzTestPhi n) x (EuclideanSpace.single i 1)) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Ioc 0 ε₀,
      (0 : WithTop ℝ) < eulerLifespan n γ (1 / γ) 1 μ 1 ε ρ₀ u₀ ∧
      eulerLifespan n γ (1 / γ) 1 μ 1 ε ρ₀ u₀ ≠ ⊤ ∧
      (∀ T > 0, ∀ ρ u, IsDampedEulerSolution γ (1 / γ) 1 μ 1 ε T ρ₀ u₀ ρ u →
        T ≤ Real.exp (C * ε ^ (-1 : ℝ))) ∧
      eulerLifespan n γ (1 / γ) 1 μ 1 ε ρ₀ u₀ ≤ ↑(Real.exp (C * ε ^ (-1 : ℝ))) := by
  have hμ₀ : 0 ≤ μ := by subst hμ; rcases hn with rfl | rfl <;> norm_num
  obtain ⟨ε₀, hε₀, C, hC, hmain⟩ :=
    thm2 hn hγ hμ₀ hμ.le hR hρ₀ hu₀ hsupp hρ₀_pos hu₀_pos
  refine ⟨ε₀, hε₀, C, hC, fun ε hε ↦ ?_⟩
  obtain ⟨hpos, hne, hT, hle⟩ := hmain ε hε
  simp only [show ¬ μ < 3 - (n : ℝ) by linarith, ↓reduceIte] at hT hle
  exact ⟨hpos, hne, hT, hle⟩

/-- Undamped specialization of `thm2` (`μ = 0`, Remark `\label{rmk:undamped_optimality}`):
for $n \in \{1, 2\}$ and any $\gamma > 1$, the undamped compressible Euler lifespan satisfies
$T_\varepsilon \le C \varepsilon^{-2 / (3 - n)}$. -/
theorem thm2_undamped {n : ℕ} (hn : n ∈ ({1, 2} : Set ℕ)) {γ R : ℝ}
    (hγ : 1 < γ) (hR : 0 < R)
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hρ₀ : ContDiff ℝ ∞ ρ₀) (hu₀ : ContDiff ℝ ∞ u₀)
    (hsupp : ∀ x, R < ‖x‖ → ρ₀ x = 0 ∧ u₀ x = 0)
    (hρ₀_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin n), ρ₀ x * yzTestPhi n x)
    (hu₀_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n,
      u₀ x i * fderiv ℝ (yzTestPhi n) x (EuclideanSpace.single i 1)) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Ioc 0 ε₀,
      (0 : WithTop ℝ) < eulerLifespan n γ (1 / γ) 1 0 1 ε ρ₀ u₀ ∧
      eulerLifespan n γ (1 / γ) 1 0 1 ε ρ₀ u₀ ≠ ⊤ ∧
      (∀ T > 0, ∀ ρ u, IsDampedEulerSolution γ (1 / γ) 1 0 1 ε T ρ₀ u₀ ρ u →
        T ≤ C * ε ^ (-(2 / (3 - (n : ℝ))))) ∧
      eulerLifespan n γ (1 / γ) 1 0 1 ε ρ₀ u₀ ≤ ↑(C * ε ^ (-(2 / (3 - (n : ℝ))))) := by
  have hμ₁ : (0 : ℝ) < 3 - (n : ℝ) := by rcases hn with rfl | rfl <;> norm_num
  simpa only [sub_zero] using
    thm2_subcritical hn hγ le_rfl hμ₁ hR hρ₀ hu₀ hsupp hρ₀_pos hu₀_pos

/-- Non-degenerate 2D intended-domain witness for `thm2`: constructs nontrivial smooth compactly
supported perturbations `ρ₀, u₀ ∈ C_c^∞(ℝ²)` supported in `closedBall 0 1` realizing positive
finite lifespan and exact `thm2` upper bounds at `γ = 5 / 3` in both the subcritical (`μ = 1 / 2`,
bound `C * ε ^ (-4)`) and critical (`μ = 1`, bound `exp (C * ε ^ (-1))`) regimes. -/
theorem thm2_witness :
    ∃ (ρ₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ ∞ ρ₀ ∧ ContDiff ℝ ∞ u₀ ∧
      (∀ x, (1 : ℝ) < ‖x‖ → ρ₀ x = 0 ∧ u₀ x = 0) ∧
      ρ₀ ≠ 0 ∧ u₀ ≠ 0 ∧
      (∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Ioc 0 ε₀,
        (0 : WithTop ℝ) < eulerLifespan 2 (5 / 3) (1 / (5 / 3)) 1 (1 / 2) 1 ε ρ₀ u₀ ∧
        eulerLifespan 2 (5 / 3) (1 / (5 / 3)) 1 (1 / 2) 1 ε ρ₀ u₀ ≠ ⊤ ∧
        (∀ T > 0, ∀ ρ u, IsDampedEulerSolution (5 / 3) (1 / (5 / 3)) 1 (1 / 2) 1 ε T ρ₀ u₀ ρ u →
          T ≤ C * ε ^ (-4 : ℝ)) ∧
        eulerLifespan 2 (5 / 3) (1 / (5 / 3)) 1 (1 / 2) 1 ε ρ₀ u₀ ≤
          ↑(C * ε ^ (-4 : ℝ))) ∧
      (∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Ioc 0 ε₀,
        (0 : WithTop ℝ) < eulerLifespan 2 (5 / 3) (1 / (5 / 3)) 1 1 1 ε ρ₀ u₀ ∧
        eulerLifespan 2 (5 / 3) (1 / (5 / 3)) 1 1 1 ε ρ₀ u₀ ≠ ⊤ ∧
        (∀ T > 0, ∀ ρ u, IsDampedEulerSolution (5 / 3) (1 / (5 / 3)) 1 1 1 ε T ρ₀ u₀ ρ u →
          T ≤ Real.exp (C * ε ^ (-1 : ℝ))) ∧
        eulerLifespan 2 (5 / 3) (1 / (5 / 3)) 1 1 1 ε ρ₀ u₀ ≤
          ↑(Real.exp (C * ε ^ (-1 : ℝ)))) := by
  obtain ⟨ρ₀, u₀, hρ₀, hu₀, hsupp, hρ₀_pos, hu₀_pos⟩ :=
    exists_datapositivity_bump (n := 2) (by decide) one_pos
  have hρ₀_ne : ρ₀ ≠ 0 := by intro h; simp [h] at hρ₀_pos
  have hu₀_ne : u₀ ≠ 0 := by intro h; simp [h] at hu₀_pos
  have h2mem : (2 : ℕ) ∈ ({1, 2} : Set ℕ) := by simp
  have hsub := thm2_subcritical h2mem (γ := 5 / 3) (μ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) one_pos hρ₀ hu₀ hsupp hρ₀_pos hu₀_pos
  have hcrit := thm2_critical h2mem (γ := 5 / 3) (μ := 1)
    (by norm_num) (by norm_num) one_pos hρ₀ hu₀ hsupp hρ₀_pos hu₀_pos
  have hexp : -(2 / (3 - ((2 : ℕ) : ℝ) - 1 / 2)) = (-4 : ℝ) := by norm_num
  rw [hexp] at hsub
  exact ⟨ρ₀, u₀, hρ₀, hu₀, hsupp, hρ₀_ne, hu₀_ne, hsub, hcrit⟩

end Theorem2

end Papers.arxiv_2211_11377

end
