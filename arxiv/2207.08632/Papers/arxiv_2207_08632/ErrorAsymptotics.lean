module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Berx, "Convergence acceleration for
   the BLUES function method", arXiv:2207.08632, https://arxiv.org/abs/2207.08632. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2207_08632.IterativeApproximants

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Polynomial

/-!
# Error Definitions and Long-Time Asymptotics for VIM and BLUES Approximants

This module formalizes the pointwise and base-10 logarithmic error definitions and the long-time
asymptotic error comparison between the variational iteration method (VIM) and the Beyond Linear
Use of Equation Superposition (BLUES) function method from Jonas Berx, *Convergence acceleration
for the BLUES function method* (`arXiv:2207.08632`).

## Main declarations

* **Error functionals**: `pointwiseError`, `logTenError`, `pointwiseError_nonneg`,
  `pointwiseError_eq_zero_iff`, `rpow_logTenError_eq`, and `logTenError_lt_logTenError_iff`.
* **Separable spatial-temporal error decompositions**: `pointwiseError_separable_vim` and
  `pointwiseError_separable_blues`.
* **Long-time BLUES convergence and exponential error decay ($a > 1$)**:
  `tendsto_pointwiseError_blues_poly`, `exists_exp_decay_pointwiseError_blues_poly`,
  `tendsto_pointwiseError_bluesPicardApprox`, `exists_exp_decay_pointwiseError_bluesPicardApprox`,
  `tendsto_pointwiseError_bluesMannSeq`, `exists_exp_decay_pointwiseError_bluesMannSeq`,
  `tendsto_pointwiseError_bluesIshikawaSeq`, `exists_exp_decay_pointwiseError_bluesIshikawaSeq`,
  `tendsto_pointwiseError_bluesHybridSeq`, `exists_exp_decay_pointwiseError_bluesHybridSeq`,
  `tendsto_logTenError_blues_poly`, `tendsto_logTenError_bluesPicardApprox`,
  `tendsto_logTenError_bluesMannSeq`, `tendsto_logTenError_bluesIshikawaSeq`, and
  `tendsto_logTenError_bluesHybridSeq`.
* **Long-time VIM divergence and BLUES-vs-VIM comparison ($a > 1$)**:
  `tendsto_pointwiseError_vim_poly_atTop`, `tendsto_logTenError_vim_poly_atTop`,
  `tendsto_pointwiseError_vimPicardApprox_atTop`, `tendsto_logTenError_vimPicardApprox_atTop`,
  `eventually_pointwiseError_blues_lt_vim_poly`, `eventually_logTenError_blues_lt_vim_poly`,
  `eventually_pointwiseError_bluesPicardApprox_lt_vimPicardApprox`,
  `eventually_logTenError_bluesPicardApprox_lt_vimPicardApprox`,
  `eventually_logTenError_bluesMannSeq_lt_vimPicardApprox`,
  `eventually_logTenError_bluesIshikawaSeq_lt_vimPicardApprox`, and
  `eventually_logTenError_bluesHybridSeq_lt_vimPicardApprox`.
* **Complete regime trichotomy ($a > 1$, $a = 1$, $a < 1$) and $a \le 1$ refutations**:
  `tendsto_pointwiseError_blues_poly_one` ($a = 1$),
  `tendsto_pointwiseError_blues_poly_of_lt_one` ($a < 1$),
  `tendsto_pointwiseError_blues_poly_zero_atTop` ($a = 0$),
  `not_tendsto_pointwiseError_blues_poly_of_le_one`,
  `not_tendsto_pointwiseError_bluesPicardApprox_of_le_one`,
  `not_tendsto_pointwiseError_bluesMannSeq_of_le_one`,
  `not_tendsto_pointwiseError_bluesIshikawaSeq_of_le_one`, and
  `not_tendsto_pointwiseError_bluesHybridSeq_of_le_one`.

## Source correspondence

`BLUES_convergence.tex`:
* Section 4: `\label{eq:ramos_VIM_errors}`
  (`logTenError`), caption of Figure `\label{fig:ramos_methods_VIM_solution}`, and the asymptotic
  comparison following Figure `\label{fig:ramos_methods_BLUES_solution}` (lines 339--340).
* Section 5: long-time exponential error decay of fixed-order BLUES
  approximants and long-time dominance of BLUES over VIM (lines 343--344).

## Source notes

* In Sections 4 and 5 (`BLUES_convergence.tex`, lines 339 and 343), the paper states without
  explicit restriction on the reaction parameter $a \in \mathbb{R}$ that for $t \to \infty$ all
  BLUES approximants converge and the error decreases exponentially in time at rate $a - 1$. That
  asymptotic behavior holds throughout the dissipative regime $a > 1$ studied in Section 4
  ($a = 2$), as proved in `tendsto_pointwiseError_blues_poly` and
  `exists_exp_decay_pointwiseError_blues_poly`, whereas for $a \le 1$ fixed-order BLUES
  approximants do not converge to $u_{\mathrm{ex}}(x, t)$ as $t \to \infty$: at $a = 1$ the error
  converges to $\mathrm{e}^{-x} > 0$ (`tendsto_pointwiseError_blues_poly_one`), and throughout the
  subcritical regime $a < 1$ the error diverges to $+\infty$
  (`tendsto_pointwiseError_blues_poly_of_lt_one`, specializing to
  `tendsto_pointwiseError_blues_poly_zero_atTop` at $a = 0$). Explicitly, for every $a \le 1$,
  non-convergence to $0$ is proved in `not_tendsto_pointwiseError_blues_poly_of_le_one` and for
  the four concrete schemes in `not_tendsto_pointwiseError_bluesPicardApprox_of_le_one`,
  `not_tendsto_pointwiseError_bluesMannSeq_of_le_one`,
  `not_tendsto_pointwiseError_bluesIshikawaSeq_of_le_one`, and
  `not_tendsto_pointwiseError_bluesHybridSeq_of_le_one`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_08632

open Filter Topology

/-! ### 1. Pointwise and Base-10 Logarithmic Error Functionals -/

/-- Pointwise absolute approximation error $|u_{\mathrm{ex}}(x, t) - u(x, t)|$ relative to the
exact solution `exactSol a`. -/
def pointwiseError (a : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  |exactSol a x t - u x t|

/-- Function-level defining formula for `pointwiseError`. -/
theorem pointwiseError_def (a : ℝ) (u : ℝ → ℝ → ℝ) :
    pointwiseError a u = fun x t ↦ |exactSol a x t - u x t| := rfl

/-- Pointwise evaluation formula for `pointwiseError`. -/
@[simp, grind =]
theorem pointwiseError_apply (a : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    pointwiseError a u x t = |exactSol a x t - u x t| := rfl

/-- Base-10 logarithmic error $E(x, t) = \log_{10} |u_{\mathrm{ex}}(x, t) - u(x, t)|$. -/
def logTenError (a : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  Real.logb 10 (pointwiseError a u x t)

/-- Function-level defining formula for `logTenError`. -/
theorem logTenError_def (a : ℝ) (u : ℝ → ℝ → ℝ) :
    logTenError a u = fun x t ↦ Real.logb 10 (pointwiseError a u x t) := rfl

/-- Pointwise evaluation formula for `logTenError`. -/
@[simp, grind =]
theorem logTenError_apply (a : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    logTenError a u x t = Real.logb 10 (pointwiseError a u x t) := rfl

/-- Pointwise error is everywhere nonnegative. -/
theorem pointwiseError_nonneg (a : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    0 ≤ pointwiseError a u x t :=
  abs_nonneg _

/-- Pointwise error vanishes if and only if the approximant matches `exactSol a` at $(x, t)$. -/
theorem pointwiseError_eq_zero_iff (a : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    pointwiseError a u x t = 0 ↔ u x t = exactSol a x t := by
  rw [pointwiseError_apply, abs_eq_zero, sub_eq_zero, eq_comm]

/-- Pointwise error is strictly positive whenever $u(x, t) \neq u_{\mathrm{ex}}(x, t)$. -/
theorem pointwiseError_pos_of_ne (a : ℝ) {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hne : u x t ≠ exactSol a x t) : 0 < pointwiseError a u x t :=
  lt_of_le_of_ne (pointwiseError_nonneg a u x t)
    (Ne.symm (mt (pointwiseError_eq_zero_iff a u x t).mp hne))

/-- Guarded exponential recovery $10^{E(x, t)} = |u_{\mathrm{ex}}(x, t) - u(x, t)|$ when the
approximant does not coincide with the exact solution at $(x, t)$. -/
theorem rpow_logTenError_eq (a : ℝ) {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hne : u x t ≠ exactSol a x t) :
    (10 : ℝ) ^ logTenError a u x t = pointwiseError a u x t :=
  (Real.logb_eq_iff_rpow_eq (by norm_num) (by norm_num)
    (pointwiseError_pos_of_ne a hne)).mp rfl

/-- Strict monotonicity equivalence between base-10 logarithmic errors and pointwise errors when
both approximations differ from `exactSol a` at $(x, t)$. -/
theorem logTenError_lt_logTenError_iff (a : ℝ) {u v : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : u x t ≠ exactSol a x t) (hv : v x t ≠ exactSol a x t) :
    logTenError a u x t < logTenError a v x t ↔
      pointwiseError a u x t < pointwiseError a v x t :=
  Real.logb_lt_logb_iff (by norm_num) (pointwiseError_pos_of_ne a hu)
    (pointwiseError_pos_of_ne a hv)

/-! ### 2. Separable Spatial-Temporal Error Decompositions -/

/-- Separable spatial-temporal factorization of `pointwiseError` for VIM-type profiles
$u(x, t) = \mathrm{e}^{-x} \varphi(t)$. -/
theorem pointwiseError_separable_vim (a : ℝ) (φ : ℝ → ℝ) (x t : ℝ) :
    pointwiseError a (fun y s ↦ Real.exp (-y) * φ s) x t =
      Real.exp (-x) * |Real.exp (-(a - 1) * t) - φ t| := by
  have hexact : exactSol a x t = Real.exp (-x) * Real.exp (-(a - 1) * t) := by
    rw [exactSol_apply, ← Real.exp_add]
    ring_nf
  rw [pointwiseError_apply, hexact, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos (-x))]

/-- Separable spatial-temporal factorization of `pointwiseError` for BLUES-type profiles
$u(x, t) = \mathrm{e}^{-a t - x} \psi(t)$. -/
theorem pointwiseError_separable_blues (a : ℝ) (ψ : ℝ → ℝ) (x t : ℝ) :
    pointwiseError a (fun y s ↦ Real.exp (-a * s - y) * ψ s) x t =
      Real.exp (-x) * |Real.exp (-(a - 1) * t) - Real.exp (-a * t) * ψ t| := by
  have hexact : exactSol a x t = Real.exp (-x) * Real.exp (-(a - 1) * t) := by
    rw [exactSol_apply, ← Real.exp_add]
    ring_nf
  have hmod : Real.exp (-a * t - x) * ψ t = Real.exp (-x) * (Real.exp (-a * t) * ψ t) := by
    rw [show -a * t - x = -x + -a * t by ring, Real.exp_add, mul_assoc]
  rw [pointwiseError_apply, hexact, hmod, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos (-x))]

/-! ### 3. Long-Time Convergence and Exponential Decay of BLUES Approximants ($a > 1$) -/

private theorem tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun t : ℝ ↦ -c * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
  exact Real.tendsto_exp_atBot.comp hlin

private theorem tendsto_pow_mul_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) (i : ℕ) :
    Tendsto (fun t : ℝ ↦ t ^ i * Real.exp (-c * t)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun u : ℝ ↦ (u ^ i * Real.exp (-u)) / c ^ i) atTop (𝓝 (0 / c ^ i)) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero i).div_const (c ^ i)
  rw [zero_div] at h0
  have hcomp : Tendsto (fun t : ℝ ↦ ((c * t) ^ i * Real.exp (-(c * t))) / c ^ i) atTop (𝓝 0) :=
    h0.comp (tendsto_id.const_mul_atTop hc)
  have hcongr : (fun t : ℝ ↦ t ^ i * Real.exp (-c * t)) =
      fun t : ℝ ↦ ((c * t) ^ i * Real.exp (-(c * t))) / c ^ i := by
    ext t
    rw [mul_pow, mul_assoc, neg_mul, mul_div_cancel_left₀ _ (pow_ne_zero i hc.ne')]
  rwa [hcongr]

private theorem tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ ∑ i ∈ s, f i t) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [← add_zero (0 : ℝ)]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem tendsto_poly_mul_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) (Q : Polynomial ℝ) :
    Tendsto (fun t : ℝ ↦ Real.exp (-c * t) * Q.eval t) atTop (𝓝 0) := by
  have hsum := tendsto_finset_sum_zero Q.support
    (fun i t ↦ Q.coeff i * (t ^ i * Real.exp (-c * t)))
    fun i _ ↦ by
      simpa using (tendsto_pow_mul_exp_neg_mul_atTop hc i).const_mul (Q.coeff i)
  have hcongr : (fun t : ℝ ↦ Real.exp (-c * t) * Q.eval t) =
      fun t : ℝ ↦ ∑ i ∈ Q.support, Q.coeff i * (t ^ i * Real.exp (-c * t)) := by
    ext t
    conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
    rw [← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    ring
  rwa [hcongr]

/-- In the dissipative regime $a > 1$, every modulated polynomial profile
$u(x, t) = \mathrm{e}^{-a t - x} Q(t)$ converges to `exactSol a x t` as $t \to +\infty$. -/
theorem tendsto_pointwiseError_blues_poly {a : ℝ} (ha : 1 < a) (Q : Polynomial ℝ) (x : ℝ) :
    Tendsto (fun t : ℝ ↦ pointwiseError a (fun y s ↦ Real.exp (-a * s - y) * Q.eval s) x t)
      atTop (𝓝 0) := by
  have ha1 : 0 < a - 1 := sub_pos.mpr ha
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hdiff : Tendsto
      (fun t : ℝ ↦ Real.exp (-(a - 1) * t) - Real.exp (-a * t) * Q.eval t)
      atTop (𝓝 (0 - 0)) :=
    (tendsto_exp_neg_mul_atTop ha1).sub (tendsto_poly_mul_exp_neg_mul_atTop ha0 Q)
  rw [sub_zero] at hdiff
  have habs : Tendsto
      (fun t : ℝ ↦ Real.exp (-x) * |Real.exp (-(a - 1) * t) - Real.exp (-a * t) * Q.eval t|)
      atTop (𝓝 (Real.exp (-x) * |0|)) :=
    hdiff.abs.const_mul (Real.exp (-x))
  rw [abs_zero, mul_zero] at habs
  simpa only [pointwiseError_separable_blues] using habs

/-- Sharp quantitative exponential decay rate $a - 1$ for BLUES polynomial approximants when
$a > 1$: there exist $C > 0$ and $T_0 \ge 0$ such that
$|u_{\mathrm{ex}}(x, t) - \mathrm{e}^{-a t - x} Q(t)| \le C \mathrm{e}^{-(a - 1) t}$ for all
$t \ge T_0$. -/
theorem exists_exp_decay_pointwiseError_blues_poly {a : ℝ} (ha : 1 < a)
    (Q : Polynomial ℝ) (x : ℝ) :
    ∃ C > 0, ∃ T₀ ≥ (0 : ℝ), ∀ t ≥ T₀,
      pointwiseError a (fun y s ↦ Real.exp (-a * s - y) * Q.eval s) x t ≤
        C * Real.exp (-(a - 1) * t) := by
  have ha1 : 0 < a - 1 := sub_pos.mpr ha
  have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-1 * t) * Q.eval t) atTop (𝓝 0) :=
    tendsto_poly_mul_exp_neg_mul_atTop zero_lt_one Q
  have hev : ∀ᶠ t : ℝ in atTop, |Real.exp (-1 * t) * Q.eval t| < 1 :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hlim).eventually (gt_mem_nhds zero_lt_one)
  rcases eventually_atTop.mp hev with ⟨T₁, hT₁⟩
  refine ⟨2 * Real.exp (-x), by positivity, max T₁ (1 / (a - 1)),
    le_trans (by positivity) (le_max_right _ _), fun t ht ↦ ?_⟩
  have ht1 : T₁ ≤ t := (le_max_left T₁ _).trans ht
  have hfac : Real.exp (-(a - 1) * t) - Real.exp (-a * t) * Q.eval t =
      Real.exp (-(a - 1) * t) * (1 - Real.exp (-1 * t) * Q.eval t) := by
    rw [mul_sub, mul_one, ← mul_assoc, ← Real.exp_add]
    ring_nf
  rw [pointwiseError_separable_blues, hfac, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hle : |1 - Real.exp (-1 * t) * Q.eval t| ≤ 2 := by
    calc
      |1 - Real.exp (-1 * t) * Q.eval t|
        ≤ |(1 : ℝ)| + |Real.exp (-1 * t) * Q.eval t| := abs_sub _ _
      _ ≤ 1 + 1 := by rw [abs_one]; gcongr; exact (hT₁ t ht1).le
      _ = 2 := by norm_num
  calc
    Real.exp (-x) * (Real.exp (-(a - 1) * t) * |1 - Real.exp (-1 * t) * Q.eval t|)
      ≤ Real.exp (-x) * (Real.exp (-(a - 1) * t) * 2) := by gcongr
    _ = (2 * Real.exp (-x)) * Real.exp (-(a - 1) * t) := by ring

/-- Every fixed-order Picard BLUES approximant converges to `exactSol a` as $t \to +\infty$
whenever $a > 1$. -/
theorem tendsto_pointwiseError_bluesPicardApprox {a : ℝ} (ha : 1 < a) (n : ℕ) (x : ℝ) :
    Tendsto (fun t : ℝ ↦ pointwiseError a (bluesPicardApprox a n) x t) atTop (𝓝 0) := by
  simpa only [bluesPicardApprox_def, bluesPicardPoly_eval] using
    tendsto_pointwiseError_blues_poly ha (bluesPicardPoly n) x

/-- Every fixed-order Mann BLUES approximant converges to `exactSol a` as $t \to +\infty$
whenever $a > 1$. -/
theorem tendsto_pointwiseError_bluesMannSeq {a : ℝ} (ha : 1 < a) (α : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    Tendsto (fun t : ℝ ↦ pointwiseError a (bluesMannSeq a α n) x t) atTop (𝓝 0) := by
  refine (tendsto_pointwiseError_blues_poly ha (bluesMannPoly α n) x).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [pointwiseError_apply, pointwiseError_apply, bluesMannSeq_eq_poly a α n x ht]

/-- Every fixed-order Ishikawa BLUES approximant converges to `exactSol a` as $t \to +\infty$
whenever $a > 1$. -/
theorem tendsto_pointwiseError_bluesIshikawaSeq {a : ℝ} (ha : 1 < a) (α β : ℕ → ℝ) (n : ℕ)
    (x : ℝ) :
    Tendsto (fun t : ℝ ↦ pointwiseError a (bluesIshikawaSeq a α β n) x t) atTop (𝓝 0) := by
  refine (tendsto_pointwiseError_blues_poly ha (bluesIshikawaPoly α β n) x).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [pointwiseError_apply, pointwiseError_apply, bluesIshikawaSeq_eq_poly a α β n x ht]

/-- Every fixed-order Hybrid Picard--Krasnoselskii BLUES approximant converges to `exactSol a`
as $t \to +\infty$ whenever $a > 1$. -/
theorem tendsto_pointwiseError_bluesHybridSeq {a : ℝ} (ha : 1 < a) (lam : ℝ) (n : ℕ) (x : ℝ) :
    Tendsto (fun t : ℝ ↦ pointwiseError a (bluesHybridSeq a lam n) x t) atTop (𝓝 0) := by
  refine (tendsto_pointwiseError_blues_poly ha (bluesHybridPoly lam n) x).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [pointwiseError_apply, pointwiseError_apply, bluesHybridSeq_eq_poly a lam n x ht]

/-- Quantitative exponential decay at rate $a - 1$ for fixed-order Picard BLUES approximants when
$a > 1$. -/
theorem exists_exp_decay_pointwiseError_bluesPicardApprox {a : ℝ} (ha : 1 < a) (n : ℕ) (x : ℝ) :
    ∃ C > 0, ∃ T₀ ≥ (0 : ℝ), ∀ t ≥ T₀,
      pointwiseError a (bluesPicardApprox a n) x t ≤ C * Real.exp (-(a - 1) * t) := by
  simpa only [bluesPicardApprox_def, bluesPicardPoly_eval] using
    exists_exp_decay_pointwiseError_blues_poly ha (bluesPicardPoly n) x

/-- Quantitative exponential decay at rate $a - 1$ for fixed-order Mann BLUES approximants when
$a > 1$. -/
theorem exists_exp_decay_pointwiseError_bluesMannSeq {a : ℝ} (ha : 1 < a) (α : ℕ → ℝ) (n : ℕ)
    (x : ℝ) :
    ∃ C > 0, ∃ T₀ ≥ (0 : ℝ), ∀ t ≥ T₀,
      pointwiseError a (bluesMannSeq a α n) x t ≤ C * Real.exp (-(a - 1) * t) := by
  rcases exists_exp_decay_pointwiseError_blues_poly ha (bluesMannPoly α n) x with
    ⟨C, hC, T₀, hT₀, hbound⟩
  refine ⟨C, hC, T₀, hT₀, fun t ht ↦ ?_⟩
  rw [pointwiseError_apply, bluesMannSeq_eq_poly a α n x (hT₀.trans ht)]
  exact hbound t ht

/-- Quantitative exponential decay at rate $a - 1$ for fixed-order Ishikawa BLUES approximants
when $a > 1$. -/
theorem exists_exp_decay_pointwiseError_bluesIshikawaSeq {a : ℝ} (ha : 1 < a) (α β : ℕ → ℝ)
    (n : ℕ) (x : ℝ) :
    ∃ C > 0, ∃ T₀ ≥ (0 : ℝ), ∀ t ≥ T₀,
      pointwiseError a (bluesIshikawaSeq a α β n) x t ≤ C * Real.exp (-(a - 1) * t) := by
  rcases exists_exp_decay_pointwiseError_blues_poly ha (bluesIshikawaPoly α β n) x with
    ⟨C, hC, T₀, hT₀, hbound⟩
  refine ⟨C, hC, T₀, hT₀, fun t ht ↦ ?_⟩
  rw [pointwiseError_apply, bluesIshikawaSeq_eq_poly a α β n x (hT₀.trans ht)]
  exact hbound t ht

/-- Quantitative exponential decay at rate $a - 1$ for fixed-order Hybrid Picard--Krasnoselskii
BLUES approximants when $a > 1$. -/
theorem exists_exp_decay_pointwiseError_bluesHybridSeq {a : ℝ} (ha : 1 < a) (lam : ℝ) (n : ℕ)
    (x : ℝ) :
    ∃ C > 0, ∃ T₀ ≥ (0 : ℝ), ∀ t ≥ T₀,
      pointwiseError a (bluesHybridSeq a lam n) x t ≤ C * Real.exp (-(a - 1) * t) := by
  rcases exists_exp_decay_pointwiseError_blues_poly ha (bluesHybridPoly lam n) x with
    ⟨C, hC, T₀, hT₀, hbound⟩
  refine ⟨C, hC, T₀, hT₀, fun t ht ↦ ?_⟩
  rw [pointwiseError_apply, bluesHybridSeq_eq_poly a lam n x (hT₀.trans ht)]
  exact hbound t ht

/-! ### 4. Long-Time VIM Divergence and Dominance of BLUES over VIM ($a > 1$) -/

private theorem tendsto_poly_abs_atTop {P : Polynomial ℝ} (hdeg : 0 < P.natDegree) :
    Tendsto (fun t : ℝ ↦ |P.eval t|) atTop atTop := by
  have hdeg' : 0 < P.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hdeg
  have hnorm : Tendsto (fun t : ℝ ↦ ‖t‖) atTop atTop := by
    simpa only [Real.norm_eq_abs] using tendsto_abs_atTop_atTop
  simpa only [Real.norm_eq_abs] using P.tendsto_norm_atTop hdeg' hnorm

/-- For $a > 1$ and any non-constant polynomial $P$, the pointwise error of the separable VIM
profile $\mathrm{e}^{-x} P(t)$ diverges to $+\infty$ as $t \to +\infty$. -/
theorem tendsto_pointwiseError_vim_poly_atTop {a : ℝ} (ha : 1 < a) {P : Polynomial ℝ}
    (hdeg : 0 < P.natDegree) (x : ℝ) :
    Tendsto (fun t : ℝ ↦ pointwiseError a (fun y s ↦ Real.exp (-y) * P.eval s) x t)
      atTop atTop := by
  have ha1 : 0 < a - 1 := sub_pos.mpr ha
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(a - 1) * t)) atTop (𝓝 0) :=
    tendsto_exp_neg_mul_atTop ha1
  have habsP : Tendsto (fun t : ℝ ↦ |P.eval t|) atTop atTop := tendsto_poly_abs_atTop hdeg
  have hinner : Tendsto (fun t : ℝ ↦ |Real.exp (-(a - 1) * t) - P.eval t|) atTop atTop := by
    refine tendsto_atTop_mono (fun t ↦ ?_) (habsP.atTop_add hexp.neg)
    have htri := abs_sub_le (P.eval t) (Real.exp (-(a - 1) * t)) 0
    simp only [sub_zero, abs_of_pos (Real.exp_pos _)] at htri
    rw [abs_sub_comm (P.eval t) (Real.exp (-(a - 1) * t))] at htri
    linarith
  simpa only [pointwiseError_separable_vim] using hinner.const_mul_atTop (Real.exp_pos (-x))

/-- For $a > 1$ and any non-constant polynomial $P$, the base-10 logarithmic error of
$\mathrm{e}^{-x} P(t)$ diverges to $+\infty$ as $t \to +\infty$. -/
theorem tendsto_logTenError_vim_poly_atTop {a : ℝ} (ha : 1 < a) {P : Polynomial ℝ}
    (hdeg : 0 < P.natDegree) (x : ℝ) :
    Tendsto (fun t : ℝ ↦ logTenError a (fun y s ↦ Real.exp (-y) * P.eval s) x t)
      atTop atTop := by
  rw [tendsto_atTop]
  intro b
  have hev := tendsto_atTop.mp (tendsto_pointwiseError_vim_poly_atTop ha hdeg x) ((10 : ℝ) ^ b)
  filter_upwards [hev] with t ht
  have hrpos : 0 < (10 : ℝ) ^ b := Real.rpow_pos_of_pos (by norm_num) b
  exact (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 10) (hrpos.trans_le ht)).mpr ht

private lemma coeff_sum_C_mul_X_pow (c : ℕ → ℝ) (s : Finset ℕ) (n : ℕ) :
    (∑ i ∈ s, Polynomial.C (c i) * Polynomial.X ^ i).coeff n = if n ∈ s then c n else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, ih]
    split_ifs <;> simp_all

private lemma vimPicardPoly_natDegree_pos {a : ℝ} (ha : 1 < a) {n : ℕ} (hn : 0 < n) :
    0 < (vimPicardPoly a n).natDegree := by
  have hdeg : (vimPicardPoly a n).natDegree = n := by
    rw [vimPicardPoly_eq_sum]
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i hi ↦ ?_)
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    · rw [coeff_sum_C_mul_X_pow]
      simp only [Finset.mem_range, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, ne_eq,
        div_eq_zero_iff, pow_eq_zero_iff', neg_eq_zero, sub_eq_zero, ha.ne', false_and,
        Nat.cast_eq_zero, Nat.factorial_ne_zero, or_self, not_false_eq_true]
  omega

/-- For $a > 1$ and every $n \ge 1$, the pointwise error of the $n$-th Picard VIM approximant
diverges to $+\infty$ as $t \to +\infty$. -/
theorem tendsto_pointwiseError_vimPicardApprox_atTop {a : ℝ} (ha : 1 < a) {n : ℕ} (hn : 0 < n)
    (x : ℝ) :
    Tendsto (fun t : ℝ ↦ pointwiseError a (vimPicardApprox a n) x t) atTop atTop := by
  simpa only [vimPicardApprox_def, vimPicardPoly_eval] using
    tendsto_pointwiseError_vim_poly_atTop ha (vimPicardPoly_natDegree_pos ha hn) x

/-- For $a > 1$, every BLUES polynomial approximant eventually achieves strictly smaller pointwise
error than every non-constant VIM polynomial approximant as $t \to +\infty$. -/
theorem eventually_pointwiseError_blues_lt_vim_poly {a : ℝ} (ha : 1 < a) (Q : Polynomial ℝ)
    {P : Polynomial ℝ} (hdeg : 0 < P.natDegree) (x : ℝ) :
    ∀ᶠ t : ℝ in atTop,
      pointwiseError a (fun y s ↦ Real.exp (-a * s - y) * Q.eval s) x t <
        pointwiseError a (fun y s ↦ Real.exp (-y) * P.eval s) x t := by
  have hblues : ∀ᶠ t : ℝ in atTop,
      pointwiseError a (fun y s ↦ Real.exp (-a * s - y) * Q.eval s) x t < 1 :=
    (tendsto_pointwiseError_blues_poly ha Q x).eventually (gt_mem_nhds zero_lt_one)
  have hvim : ∀ᶠ t : ℝ in atTop,
      1 < pointwiseError a (fun y s ↦ Real.exp (-y) * P.eval s) x t :=
    (tendsto_atTop.mp (tendsto_pointwiseError_vim_poly_atTop ha hdeg x) 2).mono fun t ht ↦ by
      linarith
  filter_upwards [hblues, hvim] with t hb hv
  exact hb.trans hv

private theorem eventually_poly_eval_ne_exp (Q : Polynomial ℝ) :
    ∀ᶠ t : ℝ in atTop, Q.eval t ≠ Real.exp t := by
  have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-1 * t) * Q.eval t) atTop (𝓝 0) :=
    tendsto_poly_mul_exp_neg_mul_atTop zero_lt_one Q
  have hev : ∀ᶠ t : ℝ in atTop, |Real.exp (-1 * t) * Q.eval t| < 1 :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hlim).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hev] with t ht heq
  rw [heq, neg_one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, abs_one] at ht
  exact lt_irrefl 1 ht

/-- In the dissipative regime $a > 1$, the base-10 logarithmic error of every BLUES polynomial
approximant tends to $-\infty$ as $t \to +\infty$. -/
theorem tendsto_logTenError_blues_poly {a : ℝ} (ha : 1 < a) (Q : Polynomial ℝ) (x : ℝ) :
    Tendsto (fun t : ℝ ↦ logTenError a (fun y s ↦ Real.exp (-a * s - y) * Q.eval s) x t)
      atTop atBot := by
  rw [tendsto_atBot]
  intro b
  have hrpos : 0 < (10 : ℝ) ^ b := Real.rpow_pos_of_pos (by norm_num) b
  have hsmall : ∀ᶠ t : ℝ in atTop,
      pointwiseError a (fun y s ↦ Real.exp (-a * s - y) * Q.eval s) x t < (10 : ℝ) ^ b :=
    (tendsto_pointwiseError_blues_poly ha Q x).eventually (gt_mem_nhds hrpos)
  filter_upwards [hsmall, eventually_poly_eval_ne_exp Q] with t ht hne
  have hpos : 0 < pointwiseError a (fun y s ↦ Real.exp (-a * s - y) * Q.eval s) x t := by
    apply pointwiseError_pos_of_ne
    intro heq
    rw [exactSol_apply] at heq
    have hmul := congrArg (fun z ↦ Real.exp (a * t + x) * z) heq
    rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add] at hmul
    have hexp1 : a * t + x + (-a * t - x) = 0 := by ring
    have hexp2 : a * t + x + -(x + (a - 1) * t) = t := by ring
    rw [hexp1, hexp2, Real.exp_zero, one_mul] at hmul
    exact hne hmul
  exact ((Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 10) hpos).mpr ht).le

/-- For $a > 1$, every BLUES polynomial approximant eventually achieves strictly smaller base-10
logarithmic error than every non-constant VIM polynomial approximant as $t \to +\infty$. -/
theorem eventually_logTenError_blues_lt_vim_poly {a : ℝ} (ha : 1 < a) (Q : Polynomial ℝ)
    {P : Polynomial ℝ} (hdeg : 0 < P.natDegree) (x : ℝ) :
    ∀ᶠ t : ℝ in atTop,
      logTenError a (fun y s ↦ Real.exp (-a * s - y) * Q.eval s) x t <
        logTenError a (fun y s ↦ Real.exp (-y) * P.eval s) x t := by
  have hblues : ∀ᶠ t : ℝ in atTop,
      logTenError a (fun y s ↦ Real.exp (-a * s - y) * Q.eval s) x t < 0 :=
    (tendsto_atBot.mp (tendsto_logTenError_blues_poly ha Q x) (-1)).mono fun t ht ↦ by linarith
  have hvim : ∀ᶠ t : ℝ in atTop,
      0 < logTenError a (fun y s ↦ Real.exp (-y) * P.eval s) x t :=
    (tendsto_atTop.mp (tendsto_logTenError_vim_poly_atTop ha hdeg x) 1).mono fun t ht ↦ by
      linarith
  filter_upwards [hblues, hvim] with t hb hv
  exact hb.trans hv

/-! ### 5. Regime Boundary and Subcritical Behavior ($a = 1$ and $a < 1$) -/

/-- At the critical parameter $a = 1$, every fixed-order BLUES polynomial approximant has
asymptotic error $\mathrm{e}^{-x} > 0$ as $t \to +\infty$ rather than converging to $0$. -/
theorem tendsto_pointwiseError_blues_poly_one (Q : Polynomial ℝ) (x : ℝ) :
    Tendsto (fun t : ℝ ↦ pointwiseError 1 (fun y s ↦ Real.exp (-1 * s - y) * Q.eval s) x t)
      atTop (𝓝 (Real.exp (-x))) := by
  have hlim : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-1 * t) * Q.eval t) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_poly_mul_exp_neg_mul_atTop zero_lt_one Q)
  rw [sub_zero] at hlim
  have habs : Tendsto (fun t : ℝ ↦ Real.exp (-x) * |1 - Real.exp (-1 * t) * Q.eval t|)
      atTop (𝓝 (Real.exp (-x) * |(1 : ℝ)|)) :=
    hlim.abs.const_mul (Real.exp (-x))
  rw [abs_one, mul_one] at habs
  have hcongr :
      (fun t : ℝ ↦ pointwiseError 1 (fun y s ↦ Real.exp (-1 * s - y) * Q.eval s) x t) =
        fun t : ℝ ↦ Real.exp (-x) * |1 - Real.exp (-1 * t) * Q.eval t| := by
    ext t
    rw [pointwiseError_separable_blues]
    simp
  rwa [hcongr]

/-- In the subcritical regime $a < 1$, the pointwise error of every fixed-order BLUES polynomial
approximant diverges to $+\infty$ as $t \to +\infty$. -/
theorem tendsto_pointwiseError_blues_poly_of_lt_one {a : ℝ} (ha : a < 1)
    (Q : Polynomial ℝ) (x : ℝ) :
    Tendsto (fun t : ℝ ↦ pointwiseError a (fun y s ↦ Real.exp (-a * s - y) * Q.eval s) x t)
      atTop atTop := by
  have ha1 : 0 < 1 - a := sub_pos.mpr ha
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp ((1 - a) * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha1)
  have h1 : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-1 * t) * Q.eval t) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_poly_mul_exp_neg_mul_atTop zero_lt_one Q)
  have hsub :
      Tendsto (fun t : ℝ ↦ Real.exp (-(a - 1) * t) - Real.exp (-a * t) * Q.eval t)
        atTop atTop := by
    rw [tendsto_atTop]
    intro b
    have hev1 : ∀ᶠ t : ℝ in atTop, 1 / 2 ≤ 1 - Real.exp (-1 * t) * Q.eval t :=
      (h1.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).mono fun t ht ↦ ht.le
    have hev2 : ∀ᶠ t : ℝ in atTop, max (2 * b) 0 ≤ Real.exp ((1 - a) * t) :=
      tendsto_atTop.mp hexp (max (2 * b) 0)
    filter_upwards [hev1, hev2] with t ht1 ht2
    have hprod : Real.exp (-(a - 1) * t) - Real.exp (-a * t) * Q.eval t =
        Real.exp ((1 - a) * t) * (1 - Real.exp (-1 * t) * Q.eval t) := by
      rw [mul_sub, mul_one, ← mul_assoc, ← Real.exp_add]
      ring_nf
    rw [hprod]
    have hhalf :
        Real.exp ((1 - a) * t) * (1 / 2) ≤
          Real.exp ((1 - a) * t) * (1 - Real.exp (-1 * t) * Q.eval t) :=
      mul_le_mul_of_nonneg_left ht1 (Real.exp_pos _).le
    linarith [le_max_left (2 * b) 0]
  have habs :
      Tendsto (fun t : ℝ ↦ Real.exp (-x) * |Real.exp (-(a - 1) * t) - Real.exp (-a * t) * Q.eval t|)
        atTop atTop :=
    (tendsto_abs_atTop_atTop.comp hsub).const_mul_atTop (Real.exp_pos (-x))
  simpa only [pointwiseError_separable_blues] using habs

/-- At $a = 0$, the pointwise error of every fixed-order BLUES polynomial approximant diverges to
$+\infty$ as $t \to +\infty$. -/
theorem tendsto_pointwiseError_blues_poly_zero_atTop (Q : Polynomial ℝ) (x : ℝ) :
    Tendsto (fun t : ℝ ↦ pointwiseError 0 (fun y s ↦ Real.exp (-0 * s - y) * Q.eval s) x t)
      atTop atTop :=
  tendsto_pointwiseError_blues_poly_of_lt_one zero_lt_one Q x

/-- For $a \le 1$, no modulated polynomial profile $\mathrm{e}^{-a t - x} Q(t)$ converges in
pointwise error to $0$ as $t \to +\infty$ (refuting the unrestricted $t \to \infty$ convergence
claims in Sections 4 and 5 of `arXiv:2207.08632`). -/
theorem not_tendsto_pointwiseError_blues_poly_of_le_one {a : ℝ} (ha : a ≤ 1)
    (Q : Polynomial ℝ) (x : ℝ) :
    ¬ Tendsto (fun t : ℝ ↦ pointwiseError a (fun y s ↦ Real.exp (-a * s - y) * Q.eval s) x t)
      atTop (𝓝 0) := by
  rcases eq_or_lt_of_le ha with rfl | hlt
  · intro hlim
    have heq := tendsto_nhds_unique hlim (tendsto_pointwiseError_blues_poly_one Q x)
    exact (Real.exp_pos (-x)).ne heq
  · intro hlim
    have hlt1 : ∀ᶠ t : ℝ in atTop,
        pointwiseError a (fun y s ↦ Real.exp (-a * s - y) * Q.eval s) x t < 1 :=
      hlim.eventually (gt_mem_nhds zero_lt_one)
    have hgt1 : ∀ᶠ t : ℝ in atTop,
        1 < pointwiseError a (fun y s ↦ Real.exp (-a * s - y) * Q.eval s) x t :=
      (tendsto_atTop.mp (tendsto_pointwiseError_blues_poly_of_lt_one hlt Q x) 2).mono
        fun _ ht ↦ by linarith
    obtain ⟨t, ht1, ht2⟩ := (hlt1.and hgt1).exists
    exact lt_irrefl 1 (ht2.trans ht1)

private lemma not_tendsto_pointwiseError_blues_congr {a : ℝ} (ha : a ≤ 1)
    (u : ℝ → ℝ → ℝ) (Q : Polynomial ℝ) (x : ℝ)
    (hcongr : ∀ t ≥ (0 : ℝ), u x t = Real.exp (-a * t - x) * Q.eval t) :
    ¬ Tendsto (fun t : ℝ ↦ pointwiseError a u x t) atTop (𝓝 0) := by
  intro hlim
  refine not_tendsto_pointwiseError_blues_poly_of_le_one ha Q x (hlim.congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [pointwiseError_apply, pointwiseError_apply, hcongr t ht]

/-- For $a \le 1$, no fixed-order Picard BLUES approximant converges in pointwise error to $0$ as
$t \to +\infty$. -/
theorem not_tendsto_pointwiseError_bluesPicardApprox_of_le_one {a : ℝ} (ha : a ≤ 1) (n : ℕ)
    (x : ℝ) :
    ¬ Tendsto (fun t : ℝ ↦ pointwiseError a (bluesPicardApprox a n) x t) atTop (𝓝 0) := by
  simpa only [bluesPicardApprox_def, bluesPicardPoly_eval] using
    not_tendsto_pointwiseError_blues_poly_of_le_one ha (bluesPicardPoly n) x

/-- For $a \le 1$, no fixed-order Mann BLUES approximant converges in pointwise error to $0$ as
$t \to +\infty$. -/
theorem not_tendsto_pointwiseError_bluesMannSeq_of_le_one {a : ℝ} (ha : a ≤ 1) (α : ℕ → ℝ)
    (n : ℕ) (x : ℝ) :
    ¬ Tendsto (fun t : ℝ ↦ pointwiseError a (bluesMannSeq a α n) x t) atTop (𝓝 0) :=
  not_tendsto_pointwiseError_blues_congr ha (bluesMannSeq a α n) (bluesMannPoly α n) x
    fun _ ht ↦ bluesMannSeq_eq_poly a α n x ht

/-- For $a \le 1$, no fixed-order Ishikawa BLUES approximant converges in pointwise error to $0$ as
$t \to +\infty$. -/
theorem not_tendsto_pointwiseError_bluesIshikawaSeq_of_le_one {a : ℝ} (ha : a ≤ 1)
    (α β : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    ¬ Tendsto (fun t : ℝ ↦ pointwiseError a (bluesIshikawaSeq a α β n) x t) atTop (𝓝 0) :=
  not_tendsto_pointwiseError_blues_congr ha (bluesIshikawaSeq a α β n)
    (bluesIshikawaPoly α β n) x fun _ ht ↦ bluesIshikawaSeq_eq_poly a α β n x ht

/-- For $a \le 1$, no fixed-order Hybrid Picard--Krasnoselskii BLUES approximant converges in
pointwise error to $0$ as $t \to +\infty$. -/
theorem not_tendsto_pointwiseError_bluesHybridSeq_of_le_one {a : ℝ} (ha : a ≤ 1) (lam : ℝ)
    (n : ℕ) (x : ℝ) :
    ¬ Tendsto (fun t : ℝ ↦ pointwiseError a (bluesHybridSeq a lam n) x t) atTop (𝓝 0) :=
  not_tendsto_pointwiseError_blues_congr ha (bluesHybridSeq a lam n) (bluesHybridPoly lam n) x
    fun _ ht ↦ bluesHybridSeq_eq_poly a lam n x ht

private lemma tendsto_logTenError_blues_congr {a : ℝ} (ha : 1 < a) (u : ℝ → ℝ → ℝ)
    (Q : Polynomial ℝ) (x : ℝ)
    (hcongr : ∀ t ≥ (0 : ℝ), u x t = Real.exp (-a * t - x) * Q.eval t) :
    Tendsto (fun t : ℝ ↦ logTenError a u x t) atTop atBot := by
  refine (tendsto_logTenError_blues_poly ha Q x).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [logTenError_apply, logTenError_apply, pointwiseError_apply, pointwiseError_apply,
    hcongr t ht]

/-- In the dissipative regime $a > 1$, the base-10 logarithmic error of every fixed-order Picard
BLUES approximant tends to $-\infty$ as $t \to +\infty$. -/
theorem tendsto_logTenError_bluesPicardApprox {a : ℝ} (ha : 1 < a) (n : ℕ) (x : ℝ) :
    Tendsto (fun t : ℝ ↦ logTenError a (bluesPicardApprox a n) x t) atTop atBot := by
  simpa only [bluesPicardApprox_def, bluesPicardPoly_eval] using
    tendsto_logTenError_blues_poly ha (bluesPicardPoly n) x

/-- In the dissipative regime $a > 1$, the base-10 logarithmic error of every fixed-order Mann
BLUES approximant tends to $-\infty$ as $t \to +\infty$. -/
theorem tendsto_logTenError_bluesMannSeq {a : ℝ} (ha : 1 < a) (α : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    Tendsto (fun t : ℝ ↦ logTenError a (bluesMannSeq a α n) x t) atTop atBot :=
  tendsto_logTenError_blues_congr ha (bluesMannSeq a α n) (bluesMannPoly α n) x
    fun _ ht ↦ bluesMannSeq_eq_poly a α n x ht

/-- In the dissipative regime $a > 1$, the base-10 logarithmic error of every fixed-order Ishikawa
BLUES approximant tends to $-\infty$ as $t \to +\infty$. -/
theorem tendsto_logTenError_bluesIshikawaSeq {a : ℝ} (ha : 1 < a) (α β : ℕ → ℝ) (n : ℕ)
    (x : ℝ) :
    Tendsto (fun t : ℝ ↦ logTenError a (bluesIshikawaSeq a α β n) x t) atTop atBot :=
  tendsto_logTenError_blues_congr ha (bluesIshikawaSeq a α β n) (bluesIshikawaPoly α β n) x
    fun _ ht ↦ bluesIshikawaSeq_eq_poly a α β n x ht

/-- In the dissipative regime $a > 1$, the base-10 logarithmic error of every fixed-order Hybrid
Picard--Krasnoselskii BLUES approximant tends to $-\infty$ as $t \to +\infty$. -/
theorem tendsto_logTenError_bluesHybridSeq {a : ℝ} (ha : 1 < a) (lam : ℝ) (n : ℕ) (x : ℝ) :
    Tendsto (fun t : ℝ ↦ logTenError a (bluesHybridSeq a lam n) x t) atTop atBot :=
  tendsto_logTenError_blues_congr ha (bluesHybridSeq a lam n) (bluesHybridPoly lam n) x
    fun _ ht ↦ bluesHybridSeq_eq_poly a lam n x ht

/-- For $a > 1$ and every $n \ge 1$, the base-10 logarithmic error of the $n$-th Picard VIM
approximant diverges to $+\infty$ as $t \to +\infty$. -/
theorem tendsto_logTenError_vimPicardApprox_atTop {a : ℝ} (ha : 1 < a) {n : ℕ} (hn : 0 < n)
    (x : ℝ) :
    Tendsto (fun t : ℝ ↦ logTenError a (vimPicardApprox a n) x t) atTop atTop := by
  simpa only [vimPicardApprox_def, vimPicardPoly_eval] using
    tendsto_logTenError_vim_poly_atTop ha (vimPicardPoly_natDegree_pos ha hn) x

/-- For $a > 1$, every fixed-order Picard BLUES approximant eventually achieves strictly smaller
pointwise error than every non-constant ($m \ge 1$) Picard VIM approximant as $t \to +\infty$. -/
theorem eventually_pointwiseError_bluesPicardApprox_lt_vimPicardApprox {a : ℝ} (ha : 1 < a)
    (n : ℕ) {m : ℕ} (hm : 0 < m) (x : ℝ) :
    ∀ᶠ t : ℝ in atTop,
      pointwiseError a (bluesPicardApprox a n) x t <
        pointwiseError a (vimPicardApprox a m) x t := by
  have hblues : ∀ᶠ t : ℝ in atTop, pointwiseError a (bluesPicardApprox a n) x t < 1 :=
    (tendsto_pointwiseError_bluesPicardApprox ha n x).eventually (gt_mem_nhds zero_lt_one)
  have hvim : ∀ᶠ t : ℝ in atTop, 1 < pointwiseError a (vimPicardApprox a m) x t :=
    (tendsto_atTop.mp (tendsto_pointwiseError_vimPicardApprox_atTop ha hm x) 2).mono
      fun _ ht ↦ by linarith
  filter_upwards [hblues, hvim] with _ hb hv
  exact hb.trans hv

private lemma eventually_logTenError_lt_vimPicardApprox {a : ℝ} (ha : 1 < a)
    {u : ℝ → ℝ → ℝ} {m : ℕ} (hm : 0 < m) (x : ℝ)
    (hu : Tendsto (fun t : ℝ ↦ logTenError a u x t) atTop atBot) :
    ∀ᶠ t : ℝ in atTop,
      logTenError a u x t < logTenError a (vimPicardApprox a m) x t := by
  have hblues : ∀ᶠ t : ℝ in atTop, logTenError a u x t < 0 :=
    (tendsto_atBot.mp hu (-1)).mono fun _ ht ↦ by linarith
  have hvim : ∀ᶠ t : ℝ in atTop, 0 < logTenError a (vimPicardApprox a m) x t :=
    (tendsto_atTop.mp (tendsto_logTenError_vimPicardApprox_atTop ha hm x) 1).mono
      fun _ ht ↦ by linarith
  filter_upwards [hblues, hvim] with _ hb hv
  exact hb.trans hv

/-- For $a > 1$, every fixed-order Picard BLUES approximant eventually achieves strictly smaller
base-10 logarithmic error than every non-constant ($m \ge 1$) Picard VIM approximant as
$t \to +\infty$. -/
theorem eventually_logTenError_bluesPicardApprox_lt_vimPicardApprox {a : ℝ} (ha : 1 < a)
    (n : ℕ) {m : ℕ} (hm : 0 < m) (x : ℝ) :
    ∀ᶠ t : ℝ in atTop,
      logTenError a (bluesPicardApprox a n) x t <
        logTenError a (vimPicardApprox a m) x t :=
  eventually_logTenError_lt_vimPicardApprox ha hm x (tendsto_logTenError_bluesPicardApprox ha n x)

/-- For $a > 1$, every fixed-order Mann BLUES approximant eventually achieves strictly smaller
base-10 logarithmic error than every non-constant ($m \ge 1$) Picard VIM approximant as
$t \to +\infty$. -/
theorem eventually_logTenError_bluesMannSeq_lt_vimPicardApprox {a : ℝ} (ha : 1 < a) (α : ℕ → ℝ)
    (n : ℕ) {m : ℕ} (hm : 0 < m) (x : ℝ) :
    ∀ᶠ t : ℝ in atTop,
      logTenError a (bluesMannSeq a α n) x t <
        logTenError a (vimPicardApprox a m) x t :=
  eventually_logTenError_lt_vimPicardApprox ha hm x (tendsto_logTenError_bluesMannSeq ha α n x)

/-- For $a > 1$, every fixed-order Ishikawa BLUES approximant eventually achieves strictly smaller
base-10 logarithmic error than every non-constant ($m \ge 1$) Picard VIM approximant as
$t \to +\infty$. -/
theorem eventually_logTenError_bluesIshikawaSeq_lt_vimPicardApprox {a : ℝ} (ha : 1 < a)
    (α β : ℕ → ℝ) (n : ℕ) {m : ℕ} (hm : 0 < m) (x : ℝ) :
    ∀ᶠ t : ℝ in atTop,
      logTenError a (bluesIshikawaSeq a α β n) x t <
        logTenError a (vimPicardApprox a m) x t :=
  eventually_logTenError_lt_vimPicardApprox ha hm x
    (tendsto_logTenError_bluesIshikawaSeq ha α β n x)

/-- For $a > 1$, every fixed-order Hybrid Picard--Krasnoselskii BLUES approximant eventually
achieves strictly smaller base-10 logarithmic error than every non-constant ($m \ge 1$) Picard VIM
approximant as $t \to +\infty$. -/
theorem eventually_logTenError_bluesHybridSeq_lt_vimPicardApprox {a : ℝ} (ha : 1 < a) (lam : ℝ)
    (n : ℕ) {m : ℕ} (hm : 0 < m) (x : ℝ) :
    ∀ᶠ t : ℝ in atTop,
      logTenError a (bluesHybridSeq a lam n) x t <
        logTenError a (vimPicardApprox a m) x t :=
  eventually_logTenError_lt_vimPicardApprox ha hm x (tendsto_logTenError_bluesHybridSeq ha lam n x)

end Papers.arxiv_2207_08632
