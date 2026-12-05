module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitri Martila, Stefan Groote, "Evaluation
   of the Gauss integral", arXiv:2202.12394 (v1), https://arxiv.org/abs/2202.12394, DOI:
   https://doi.org/10.3390/stats5020032. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12394.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2202_12394.BasicConcepts

/-!
# Global Maximum Analysis of the Leading-Order Pólya Gap $P_M(t) - P_m(t)$

This module formalizes the exact calculus analysis of the leading-order gap
$G(t) = P_M(t) - P_m(t) = \sqrt{1 - e^{-(2/\pi)t^2}} - \sqrt{1 - e^{-t^2/2}}$ on $\mathbb{R}$
(`gauss.tex` Section 2, line 130: "$P_M(t) - P_m(t)$ has a maximum of $0.0592$ at
$t = t_0 = 1.0668$"):

- Exact derivative formulas for $P_m(t)$, $P_M(t)$, and $G(t) = P_M(t) - P_m(t)$ on $t \ne 0$
  (and $(0, \infty)$), and strict unimodality on $[0, \infty)$ via the strictly decreasing
  log-derivative ratio $L(s) = \ln(4/\pi) - (4/\pi - 1)s -
  \frac{1}{2}\ln\frac{1 - e^{-(4/\pi)s}}{1 - e^{-s}}$ on $(0, \infty)$;
- Existence and uniqueness of the global maximizer $t^* \in (1.0667, 1.0669)$ on $[0, \infty)$
  (`StrictMonoOn` on $[0, t^*]$ and `StrictAntiOn` on $[t^*, \infty)$), and even-symmetry
  global optimality $G(t) \le G(t^*)$ for all $t \in \mathbb{R}$ (with strict inequality for
  $|t| \ne t^*$);
- Tight certified enclosure $0.05921 < G(t^*) < 0.05922$ (refining the paper's 4-decimal value
  $0.0592$, whose exact value is $0.059210255\ldots$ near $t^* \approx 1.0668436$);
- Benchmark evaluations at $t_0 = 1.0668$ (`benchmarkT0`) proving $t_0 < t^*$ and
  $0.059210 < G(t_0) < G(t^*) < 0.059211 < 0.05922$.

## Main declarations

- `Papers.«arxiv-2202.12394».polyaGap`: the leading-order gap $G(t) = P_M(t) - P_m(t)$.
- `Papers.«arxiv-2202.12394».hasDerivAt_polyaGap`: exact derivative of $G(t)$ for $t \ne 0$.
- `Papers.«arxiv-2202.12394».existsUnique_polyaGap_maximizer`: unique global maximizer
  $t^* \in (1.0667, 1.0669)$ on $[0, \infty)$ with `StrictMonoOn` on $[0, t^*]$, `StrictAntiOn`
  on $[t^*, \infty)$, global bound $G(t) \le G(t^*)$ on $\mathbb{R}$, and
  $0.05921 < G(t^*) < 0.05922$.
- `Papers.«arxiv-2202.12394».existsUnique_upperBoundPM_sub_lowerBoundPm_maximizer`: direct
  formulation in terms of `upperBoundPM t - lowerBoundPm t` on $\mathbb{R}$.
- `Papers.«arxiv-2202.12394».polyaGap_benchmarkT0_gt`,
  `Papers.«arxiv-2202.12394».polyaGap_benchmarkT0_lt`: $0.059210 < G(t_0) < 0.059211$.
-/

public section

namespace Papers.arxiv_2202_12394

open Real Set

/-- The leading-order Pólya bound gap $G(t) = P_M(t) - P_m(t)$ (`gauss.tex` line 130). -/
noncomputable def polyaGap (t : ℝ) : ℝ :=
  upperBoundPM t - lowerBoundPm t

theorem polyaGap_def (t : ℝ) :
    polyaGap t = upperBoundPM t - lowerBoundPm t := by rfl

@[simp]
theorem polyaGap_zero : polyaGap 0 = 0 := by
  rw [polyaGap_def]
  exact upperBoundPM_zero_sub_lowerBoundPm_zero

@[simp]
theorem polyaGap_neg (t : ℝ) : polyaGap (-t) = polyaGap t := by
  simp only [polyaGap_def, upperBoundPM_def, lowerBoundPm_def, neg_sq]

theorem polyaGap_nonneg (t : ℝ) : 0 ≤ polyaGap t := by
  rw [polyaGap_def, upperBoundPM_def, lowerBoundPm_def, sub_nonneg]
  refine sqrt_le_sqrt (sub_le_sub_left (exp_le_exp.mpr ?_) 1)
  have h12 : (1 / 2 : ℝ) ≤ 2 / π := by
    rw [div_le_div_iff₀ two_pos pi_pos]
    linarith [pi_lt_four]
  have hmul : (1 / 2 : ℝ) * t ^ 2 ≤ (2 / π) * t ^ 2 := mul_le_mul_of_nonneg_right h12 (sq_nonneg t)
  rw [show -t ^ 2 / 2 = -(t ^ 2 / 2) by ring, show -(2 / π) * t ^ 2 = -((2 / π) * t ^ 2) by ring]
  linarith

theorem polyaGap_pos {t : ℝ} (ht : t ≠ 0) : 0 < polyaGap t := by
  rw [polyaGap_def, upperBoundPM_def, lowerBoundPm_def, sub_pos]
  have hnonneg : 0 ≤ 1 - exp (-t ^ 2 / 2) := by
    rw [sub_nonneg, exp_le_one_iff]
    nlinarith [sq_nonneg t]
  refine sqrt_lt_sqrt hnonneg (sub_lt_sub_left (exp_lt_exp.mpr ?_) 1)
  have h12 : (1 / 2 : ℝ) < 2 / π := by
    rw [div_lt_div_iff₀ two_pos pi_pos]
    linarith [pi_lt_four]
  have hmul : (1 / 2 : ℝ) * t ^ 2 < (2 / π) * t ^ 2 :=
    mul_lt_mul_of_pos_right h12 (sq_pos_of_ne_zero ht)
  rw [show -t ^ 2 / 2 = -(t ^ 2 / 2) by ring, show -(2 / π) * t ^ 2 = -((2 / π) * t ^ 2) by ring]
  linarith

/-- Exact derivative of $P_m(t) = \sqrt{1 - e^{-t^2/2}}$ for $t \ne 0$. -/
theorem hasDerivAt_lowerBoundPm {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt lowerBoundPm (t * Real.exp (-t ^ 2 / 2) / (2 * lowerBoundPm t)) t := by
  have hrad : 0 < 1 - exp (-t ^ 2 / 2) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (by linarith [sq_pos_of_ne_zero ht]))
  have h1 : HasDerivAt (fun u : ℝ ↦ -u ^ 2 / 2) (-t) t :=
    (((hasDerivAt_pow 2 t).neg).div_const 2).congr_deriv (by ring)
  have h2 : HasDerivAt (fun u : ℝ ↦ 1 - exp (-u ^ 2 / 2)) (t * exp (-t ^ 2 / 2)) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub h1.exp).congr_deriv (by ring)
  rw [lowerBoundPm_def]
  exact ((h2.sqrt hrad.ne').congr_deriv (by ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u ↦ lowerBoundPm_def u)

/-- Exact derivative of $P_M(t) = \sqrt{1 - e^{-(2/\pi)t^2}}$ for $t \ne 0$. -/
theorem hasDerivAt_upperBoundPM {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt upperBoundPM
      ((2 / Real.pi) * t * Real.exp (-(2 / Real.pi) * t ^ 2) / upperBoundPM t) t := by
  have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  have hrad : 0 < 1 - exp (-(2 / π) * t ^ 2) := by
    refine sub_pos.mpr (exp_lt_one_iff.mpr ?_)
    have hpos : 0 < (2 / π) * t ^ 2 := by positivity
    linarith
  have h1 : HasDerivAt (fun u : ℝ ↦ -(2 / π) * u ^ 2) (-(4 / π) * t) t :=
    ((hasDerivAt_pow 2 t).const_mul (-(2 / π))).congr_deriv (by ring)
  have h2 : HasDerivAt (fun u : ℝ ↦ 1 - exp (-(2 / π) * u ^ 2))
      ((4 / π) * t * exp (-(2 / π) * t ^ 2)) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub h1.exp).congr_deriv (by ring)
  rw [upperBoundPM_def]
  exact ((h2.sqrt hrad.ne').congr_deriv (by ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u ↦ upperBoundPM_def u)

/-- Exact derivative of the leading-order Pólya gap $G(t) = P_M(t) - P_m(t)$ for $t \ne 0$. -/
theorem hasDerivAt_polyaGap {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt polyaGap
      ((2 / Real.pi) * t * Real.exp (-(2 / Real.pi) * t ^ 2) / upperBoundPM t -
        t * Real.exp (-t ^ 2 / 2) / (2 * lowerBoundPm t)) t := by
  exact ((hasDerivAt_upperBoundPM ht).sub (hasDerivAt_lowerBoundPm ht)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u ↦ polyaGap_def u)

/-- Derivative formula $\frac{\mathrm{d}}{\mathrm{d}t}(P_M(t) - P_m(t))$ for $t \ne 0$. -/
theorem deriv_polyaGap {t : ℝ} (ht : t ≠ 0) :
    deriv polyaGap t =
      (2 / Real.pi) * t * Real.exp (-(2 / Real.pi) * t ^ 2) / upperBoundPM t -
        t * Real.exp (-t ^ 2 / 2) / (2 * lowerBoundPm t) :=
  (hasDerivAt_polyaGap ht).deriv

/-! ### Auxiliary Calculus on $s = t^2 / 2 \in (0, \infty)$ -/

private noncomputable def auxK (x : ℝ) : ℝ :=
  x / (exp x - 1) + x / 2

private lemma hasDerivAt_auxK {x : ℝ} (hx : 0 < x) :
    HasDerivAt auxK
      (exp x * (exp x - exp (-x) - 2 * x) / (2 * (exp x - 1) ^ 2)) x := by
  have hden : exp x - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_exp_iff.mpr hx).ne'
  have hq : HasDerivAt (fun u : ℝ ↦ u / (exp u - 1))
      ((1 * (exp x - 1) - x * exp x) / (exp x - 1) ^ 2) x :=
    (hasDerivAt_id x).div ((hasDerivAt_exp x).sub_const 1) hden
  refine (hq.add ((hasDerivAt_id x).div_const 2)).congr_deriv ?_
  rw [exp_neg x]
  have hexp_pos : 0 < exp x := exp_pos x
  field_simp [hden, hexp_pos.ne']
  ring

private lemma exp_sub_exp_neg_sub_two_mul_pos {x : ℝ} (hx : 0 < x) :
    0 < exp x - exp (-x) - 2 * x := by
  let f : ℝ → ℝ := fun u ↦ exp u - exp (-u) - 2 * u
  have hd : ∀ u : ℝ, HasDerivAt f (exp u + exp (-u) - 2) u := fun u ↦ by
    have hn : HasDerivAt (fun v : ℝ ↦ exp (-v)) (-exp (-u)) u := by
      simpa using (hasDerivAt_neg u).exp
    exact (((hasDerivAt_exp u).sub hn).sub ((hasDerivAt_id u).const_mul 2)).congr_deriv (by ring)
  have hmono : StrictMonoOn f (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun u _ ↦ (hd u).continuousAt.continuousWithinAt) fun u hu ↦ ?_
    rw [interior_Ici, mem_Ioi] at hu
    rw [(hd u).deriv, exp_neg]
    have hpos : 0 < exp u := exp_pos u
    have hsq : 0 < (exp u - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr (one_lt_exp_iff.mpr hu))
    have hdiv : exp u + (exp u)⁻¹ - 2 = (exp u - 1) ^ 2 / exp u := by
      field_simp [hpos.ne']; ring
    rw [hdiv]
    exact div_pos hsq hpos
  have hf0 : f 0 = 0 := by simp [f]
  simpa [f, hf0] using hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx

private lemma strictMonoOn_auxK : StrictMonoOn auxK (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx ↦ (hasDerivAt_auxK (mem_Ioi.mp hx)).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioi, mem_Ioi] at hx
  rw [(hasDerivAt_auxK hx).deriv]
  exact div_pos (mul_pos (exp_pos x) (exp_sub_exp_neg_sub_two_mul_pos hx))
    (mul_pos two_pos (sq_pos_of_pos (sub_pos.mpr (one_lt_exp_iff.mpr hx))))

private noncomputable def gapS (s : ℝ) : ℝ :=
  sqrt (1 - exp (-(4 / π) * s)) - sqrt (1 - exp (-s))

private lemma polyaGap_eq_gapS (t : ℝ) : polyaGap t = gapS (t ^ 2 / 2) := by
  rw [polyaGap_def, gapS, upperBoundPM_def, lowerBoundPm_def]
  congr 2 <;> ring_nf

private noncomputable def logDerivRatio (s : ℝ) : ℝ :=
  log (4 / π) - (4 / π - 1) * s - (1 / 2 : ℝ) * log ((1 - exp (-(4 / π) * s)) / (1 - exp (-s)))

private lemma four_div_pi_gt_one : (1 : ℝ) < 4 / π :=
  (one_lt_div pi_pos).mpr pi_lt_four

private lemma hasDerivAt_gapS {s : ℝ} (hs : 0 < s) :
    HasDerivAt gapS
      ((4 / π) * exp (-(4 / π) * s) / (2 * sqrt (1 - exp (-(4 / π) * s))) -
        exp (-s) / (2 * sqrt (1 - exp (-s)))) s := by
  set a : ℝ := 4 / π
  have has : 0 < a * s := mul_pos (zero_lt_one.trans four_div_pi_gt_one) hs
  have hr1 : 0 < 1 - exp (-a * s) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hr2 : 0 < 1 - exp (-s) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hd1 : HasDerivAt (fun u : ℝ ↦ sqrt (1 - exp (-a * u)))
      (a * exp (-a * s) / (2 * sqrt (1 - exp (-a * s)))) s := by
    have hlin : HasDerivAt (fun u : ℝ ↦ -a * u) (-a) s :=
      ((hasDerivAt_id s).const_mul (-a)).congr_deriv (by ring)
    have hsub : HasDerivAt (fun u : ℝ ↦ 1 - exp (-a * u)) (a * exp (-a * s)) s :=
      ((hasDerivAt_const s (1 : ℝ)).sub hlin.exp).congr_deriv (by ring)
    exact (hsub.sqrt hr1.ne').congr_deriv (by ring)
  have hd2 : HasDerivAt (fun u : ℝ ↦ sqrt (1 - exp (-u)))
      (exp (-s) / (2 * sqrt (1 - exp (-s)))) s := by
    have hsub : HasDerivAt (fun u : ℝ ↦ 1 - exp (-u)) (exp (-s)) s :=
      ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_neg s).exp).congr_deriv (by ring)
    exact (hsub.sqrt hr2.ne').congr_deriv (by ring)
  have hsub := hd1.sub hd2
  refine hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)
  simp only [gapS, a, neg_mul, Pi.sub_apply]

private lemma hasDerivAt_logDerivRatio {s : ℝ} (hs : 0 < s) :
    HasDerivAt logDerivRatio
      (-(4 / π - 1) +
        (1 / 2 : ℝ) * (1 / (exp s - 1) - (4 / π) / (exp ((4 / π) * s) - 1))) s := by
  set a : ℝ := 4 / π
  have has : 0 < a * s := mul_pos (zero_lt_one.trans four_div_pi_gt_one) hs
  have h1 : 0 < 1 - exp (-a * s) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have h2 : 0 < 1 - exp (-s) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hd1 : HasDerivAt (fun u : ℝ ↦ 1 - exp (-a * u)) (a * exp (-a * s)) s := by
    have hlin : HasDerivAt (fun u : ℝ ↦ -a * u) (-a) s :=
      ((hasDerivAt_id s).const_mul (-a)).congr_deriv (by ring)
    exact ((hasDerivAt_const s (1 : ℝ)).sub hlin.exp).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun u : ℝ ↦ 1 - exp (-u)) (exp (-s)) s :=
    ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_neg s).exp).congr_deriv (by ring)
  have hlog := (hd1.div hd2 h2.ne').log (div_pos h1 h2).ne'
  have hlin : HasDerivAt (fun u : ℝ ↦ log a - (a - 1) * u) (-(a - 1)) s :=
    ((hasDerivAt_const s (log a)).sub ((hasDerivAt_id s).const_mul (a - 1))).congr_deriv (by ring)
  refine ((hlin.sub (hlog.const_mul (1 / 2 : ℝ))).congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u ↦ ?_)
  · have hd_es : exp s - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_exp_iff.mpr hs).ne'
    have hd_eas : exp (a * s) - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_exp_iff.mpr has).ne'
    change -(a - 1) - 1 / 2 *
        ((a * exp (-a * s) * (1 - exp (-s)) - (1 - exp (-a * s)) * exp (-s)) /
          (1 - exp (-s)) ^ 2 / ((1 - exp (-a * s)) / (1 - exp (-s)))) =
      -(a - 1) + 1 / 2 * (1 / (exp s - 1) - a / (exp (a * s) - 1))
    rw [exp_neg s, show exp (-a * s) = (exp (a * s))⁻¹ by rw [← exp_neg]; congr 1; ring]
    field_simp [h1.ne', h2.ne', hd_es, hd_eas, (exp_pos s).ne', (exp_pos (a * s)).ne']
    ring
  · dsimp only [logDerivRatio, a]
    simp only [Pi.sub_apply, Pi.div_apply, neg_mul]

private lemma strictAntiOn_logDerivRatio : StrictAntiOn logDerivRatio (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun s hs ↦ (hasDerivAt_logDerivRatio (mem_Ioi.mp hs)).continuousAt.continuousWithinAt)
    fun s hs ↦ ?_
  rw [interior_Ioi, mem_Ioi] at hs
  rw [(hasDerivAt_logDerivRatio hs).deriv]
  set a : ℝ := 4 / π
  have ha : 1 < a := four_div_pi_gt_one
  have hk := strictMonoOn_auxK (mem_Ioi.mpr hs) (mem_Ioi.mpr (mul_pos (zero_lt_one.trans ha) hs))
    (lt_mul_of_one_lt_left hs ha)
  dsimp only [auxK] at hk
  have hdiv := div_lt_div_of_pos_right hk hs
  have h1 : (s / (exp s - 1) + s / 2) / s = 1 / (exp s - 1) + 1 / 2 := by field_simp [hs.ne']
  have h2 : ((a * s) / (exp (a * s) - 1) + (a * s) / 2) / s = a / (exp (a * s) - 1) + a / 2 := by
    field_simp [hs.ne']
  rw [h1, h2] at hdiv
  linarith

private lemma deriv_gapS_sign_equiv {s : ℝ} (hs : 0 < s) :
    (0 < deriv gapS s ↔ 0 < logDerivRatio s) ∧
    (deriv gapS s = 0 ↔ logDerivRatio s = 0) ∧
    (deriv gapS s < 0 ↔ logDerivRatio s < 0) := by
  set a : ℝ := 4 / π
  have ha : 0 < a := by positivity
  have has : 0 < a * s := mul_pos ha hs
  have h1 : 0 < 1 - exp (-a * s) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have h2 : 0 < 1 - exp (-s) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hd : deriv gapS s =
      a * exp (-a * s) / (2 * sqrt (1 - exp (-a * s))) -
        exp (-s) / (2 * sqrt (1 - exp (-s))) :=
    (hasDerivAt_gapS hs).deriv
  set T₁ : ℝ := a * exp (-a * s) / (2 * sqrt (1 - exp (-a * s)))
  set T₂ : ℝ := exp (-s) / (2 * sqrt (1 - exp (-s)))
  have hT₂ : 0 < T₂ := by positivity
  have hexp_L : exp (logDerivRatio s) = T₁ / T₂ := by
    dsimp only [logDerivRatio, T₁, T₂]
    have hlog_sub :
        log a - (a - 1) * s - (1 / 2 : ℝ) * log ((1 - exp (-(a * s))) / (1 - exp (-s))) =
          log a + (-(a - 1) * s) - log (sqrt ((1 - exp (-a * s)) / (1 - exp (-s)))) := by
      rw [neg_mul, log_sqrt (div_pos h1 h2).le]
      ring
    rw [neg_mul, hlog_sub, exp_sub, exp_add, exp_log ha,
      exp_log (sqrt_pos.mpr (div_pos h1 h2)), sqrt_div h1.le,
      show exp (-(a - 1) * s) = exp (-a * s) / exp (-s) by rw [← exp_sub]; congr 1; ring]
    have hpi_ne : π ≠ 0 := pi_pos.ne'
    dsimp only [a]
    field_simp [hpi_ne, (exp_pos (-s)).ne']
  have hpos_iff : 0 < deriv gapS s ↔ 0 < logDerivRatio s := by
    rw [hd, sub_pos, ← one_lt_div hT₂, ← hexp_L, one_lt_exp_iff]
  have hneg_iff : deriv gapS s < 0 ↔ logDerivRatio s < 0 := by
    rw [hd, sub_neg, ← div_lt_one hT₂, ← hexp_L, exp_lt_one_iff]
  have heq_iff : deriv gapS s = 0 ↔ logDerivRatio s = 0 := by
    constructor <;> intro h
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [hneg_iff.mpr hlt]
      · linarith [hpos_iff.mpr hgt]
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [hneg_iff.mp hlt]
      · linarith [hpos_iff.mp hgt]
  exact ⟨hpos_iff, heq_iff, hneg_iff⟩

private lemma deriv_gapS_pos_iff_poly {s : ℝ} (hs : 0 < s) :
    0 < deriv gapS s ↔
      exp (-2 * s) * (1 - exp (-(4 / π) * s)) <
        (4 / π) ^ 2 * exp (-2 * (4 / π) * s) * (1 - exp (-s)) := by
  rw [(hasDerivAt_gapS hs).deriv, sub_pos]
  set a : ℝ := 4 / π
  have has : 0 < a * s := mul_pos (by positivity) hs
  have h1 : 0 < 1 - exp (-a * s) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have h2 : 0 < 1 - exp (-s) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  set A : ℝ := exp (-s) / (2 * sqrt (1 - exp (-s)))
  set B : ℝ := a * exp (-a * s) / (2 * sqrt (1 - exp (-a * s)))
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  have hsq : A < B ↔ A ^ 2 < B ^ 2 :=
    ⟨fun h ↦ sq_lt_sq.mpr (by rwa [abs_of_pos hA, abs_of_pos hB]),
     fun h ↦ by have := sq_lt_sq.mp h; rwa [abs_of_pos hA, abs_of_pos hB] at this⟩
  have hA2 : A ^ 2 = exp (-2 * s) / (4 * (1 - exp (-s))) := by
    dsimp only [A]; rw [div_pow, mul_pow, sq_sqrt h2.le, ← exp_nat_mul]
    congr 1; · congr 1; ring
    · norm_num
  have hB2 : B ^ 2 = a ^ 2 * exp (-2 * a * s) / (4 * (1 - exp (-a * s))) := by
    dsimp only [B]; rw [div_pow, mul_pow, mul_pow, sq_sqrt h1.le, ← exp_nat_mul]
    congr 1; · congr 1; congr 1; ring
    · norm_num
  rw [hsq, hA2, hB2, div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith

/-! ### Certified Numerical Sign & Value Enclosures at $1.0668$ and $1.0669$ -/

private noncomputable def sZero : ℝ := benchmarkT0 ^ 2 / 2
private noncomputable def sHi : ℝ := (1.0669 : ℝ) ^ 2 / 2

private lemma four_div_pi_bounds :
    (4 / 3.14159266 : ℝ) < 4 / π ∧ 4 / π < 4 / 3.14159265 := by
  have hpi_lo : (3.14159265 : ℝ) < π := lt_trans (by norm_num) pi_gt_d20
  have hpi_hi : π < (3.14159266 : ℝ) := lt_trans pi_lt_d20 (by norm_num)
  exact ⟨by gcongr, by gcongr⟩

private lemma logDerivRatio_sZero_pos : 0 < logDerivRatio sZero := by
  have hs : 0 < sZero := by rw [sZero, benchmarkT0_def]; norm_num
  rw [← (deriv_gapS_sign_equiv hs).1, deriv_gapS_pos_iff_poly hs]
  have ha_lo : (4 / 3.14159266 : ℝ) < 4 / π := four_div_pi_bounds.1
  have ha_hi : 4 / π < (4 / 3.14159265 : ℝ) := four_div_pi_bounds.2
  have hs_nn : 0 ≤ sZero := hs.le
  let u1 : ℝ := 2 * (4 / 3.14159265) * sZero
  have hu1_pos : 0 < u1 := by dsimp [u1]; positivity
  have h1 : (0.23479870 : ℝ) < exp (-2 * (4 / π) * sZero) := by
    have hv : (0.23479870 : ℝ) < expNegTaylorPoly (2 * 6) u1 := by
      dsimp only [u1]; rw [sZero, benchmarkT0_def]
      simp only [expNegTaylorPoly_def, show 2 * 6 = 12 by norm_num, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num
    exact hv.trans ((expNegTaylorPoly_even_lt_exp_neg 6 hu1_pos).trans
      (exp_lt_exp.mpr (by dsimp only [u1]; nlinarith)))
  have h2 : exp (-sZero) < (0.56607366 : ℝ) := by
    have hv : expNegTaylorPoly (2 * 4 + 1) sZero < (0.56607366 : ℝ) := by
      rw [sZero, benchmarkT0_def]
      simp only [expNegTaylorPoly_def, show 2 * 4 + 1 = 9 by norm_num, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num
    exact (exp_neg_lt_expNegTaylorPoly_odd 4 hs).trans hv
  have h3 : exp (-2 * sZero) < (0.32043950 : ℝ) := by
    have hv : expNegTaylorPoly (2 * 5 + 1) (2 * sZero) < (0.32043950 : ℝ) := by
      rw [sZero, benchmarkT0_def]
      simp only [expNegTaylorPoly_def, show 2 * 5 + 1 = 11 by norm_num, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num
    rw [show (-2 : ℝ) * sZero = -(2 * sZero) by ring]
    exact (exp_neg_lt_expNegTaylorPoly_odd 5 (mul_pos two_pos hs)).trans hv
  let u4 : ℝ := (4 / 3.14159265) * sZero
  have hu4_pos : 0 < u4 := by dsimp [u4]; positivity
  have h4 : (0.48456050 : ℝ) < exp (-(4 / π) * sZero) := by
    have hv : (0.48456050 : ℝ) < expNegTaylorPoly (2 * 5) u4 := by
      dsimp only [u4]; rw [sZero, benchmarkT0_def]
      simp only [expNegTaylorPoly_def, show 2 * 5 = 10 by norm_num, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num
    exact hv.trans ((expNegTaylorPoly_even_lt_exp_neg 5 hu4_pos).trans
      (exp_lt_exp.mpr (by dsimp only [u4]; nlinarith)))
  have h1pos : 0 < 1 - exp (-(4 / π) * sZero) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith [pi_pos]))
  have hlhs : exp (-2 * sZero) * (1 - exp (-(4 / π) * sZero)) <
      (0.32043950 : ℝ) * (1 - 0.48456050) :=
    mul_lt_mul'' h3 (by linarith) (exp_pos _).le h1pos.le
  have ha_sq : (4 / 3.14159266 : ℝ) ^ 2 < (4 / π) ^ 2 := by gcongr
  have hrhs1 : (4 / 3.14159266 : ℝ) ^ 2 * 0.23479870 < (4 / π) ^ 2 * exp (-2 * (4 / π) * sZero) :=
    mul_lt_mul'' ha_sq h1 (by positivity) (by norm_num)
  have hrhs2 : (4 / 3.14159266 : ℝ) ^ 2 * 0.23479870 * (1 - 0.56607366) <
      (4 / π) ^ 2 * exp (-2 * (4 / π) * sZero) * (1 - exp (-sZero)) :=
    mul_lt_mul'' hrhs1 (by linarith) (by positivity) (by norm_num)
  linarith

private lemma logDerivRatio_sHi_neg : logDerivRatio sHi < 0 := by
  have hs : 0 < sHi := by rw [sHi]; norm_num
  rw [← (deriv_gapS_sign_equiv hs).2.2, (hasDerivAt_gapS hs).deriv, sub_neg]
  have ha_lo : (4 / 3.14159266 : ℝ) < 4 / π := four_div_pi_bounds.1
  have ha_hi : 4 / π < (4 / 3.14159265 : ℝ) := four_div_pi_bounds.2
  have hs_nn : 0 ≤ sHi := hs.le
  let u1 : ℝ := 2 * (4 / 3.14159266) * sHi
  have hu1_pos : 0 < u1 := by dsimp [u1]; positivity
  have h1 : exp (-2 * (4 / π) * sHi) < (0.23473520 : ℝ) := by
    have hv : expNegTaylorPoly (2 * 6 + 1) u1 < (0.23473520 : ℝ) := by
      dsimp only [u1]; rw [sHi]
      simp only [expNegTaylorPoly_def, show 2 * 6 + 1 = 13 by norm_num, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num
    exact ((exp_lt_exp.mpr (by dsimp only [u1]; nlinarith)).trans
      (exp_neg_lt_expNegTaylorPoly_odd 6 hu1_pos)).trans hv
  have h2 : (0.56601320 : ℝ) < exp (-sHi) := by
    have hv : (0.56601320 : ℝ) < expNegTaylorPoly (2 * 5) sHi := by
      rw [sHi]
      simp only [expNegTaylorPoly_def, show 2 * 5 = 10 by norm_num, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num
    exact hv.trans (expNegTaylorPoly_even_lt_exp_neg 5 hs)
  have h3 : (0.32037000 : ℝ) < exp (-2 * sHi) := by
    have hv : (0.32037000 : ℝ) < expNegTaylorPoly (2 * 5) (2 * sHi) := by
      rw [sHi]
      simp only [expNegTaylorPoly_def, show 2 * 5 = 10 by norm_num, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num
    rw [show (-2 : ℝ) * sHi = -(2 * sHi) by ring]
    exact hv.trans (expNegTaylorPoly_even_lt_exp_neg 5 (mul_pos two_pos hs))
  let u4 : ℝ := (4 / 3.14159266) * sHi
  have hu4_pos : 0 < u4 := by dsimp [u4]; positivity
  have h4 : exp (-(4 / π) * sHi) < (0.48449475 : ℝ) := by
    have hv : expNegTaylorPoly (2 * 5 + 1) u4 < (0.48449475 : ℝ) := by
      dsimp only [u4]; rw [sHi]
      simp only [expNegTaylorPoly_def, show 2 * 5 + 1 = 11 by norm_num, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num
    exact ((exp_lt_exp.mpr (by dsimp only [u4]; nlinarith)).trans
      (exp_neg_lt_expNegTaylorPoly_odd 5 hu4_pos)).trans hv
  set a : ℝ := 4 / π
  have h1pos : 0 < 1 - exp (-a * sHi) := sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith [pi_pos]))
  have h2pos : 0 < 1 - exp (-sHi) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  set A : ℝ := a * exp (-a * sHi) / (2 * sqrt (1 - exp (-a * sHi)))
  set B : ℝ := exp (-sHi) / (2 * sqrt (1 - exp (-sHi)))
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  suffices hsq : A ^ 2 < B ^ 2 by
    have := sq_lt_sq.mp hsq; rwa [abs_of_pos hA, abs_of_pos hB] at this
  have hA2 : A ^ 2 = a ^ 2 * exp (-2 * a * sHi) / (4 * (1 - exp (-a * sHi))) := by
    dsimp only [A]; rw [div_pow, mul_pow, mul_pow, sq_sqrt h1pos.le, ← exp_nat_mul]
    congr 1; · congr 1; congr 1; ring
    · norm_num
  have hB2 : B ^ 2 = exp (-2 * sHi) / (4 * (1 - exp (-sHi))) := by
    dsimp only [B]; rw [div_pow, mul_pow, sq_sqrt h2pos.le, ← exp_nat_mul]
    congr 1; · congr 1; ring
    · norm_num
  rw [hA2, hB2, div_lt_div_iff₀ (by positivity) (by positivity)]
  have ha_sq : a ^ 2 < (4 / 3.14159265 : ℝ) ^ 2 := by gcongr
  have hnum1 : a ^ 2 * exp (-2 * a * sHi) < (4 / 3.14159265 : ℝ) ^ 2 * 0.23473520 :=
    mul_lt_mul'' ha_sq h1 (by positivity) (exp_pos _).le
  have hnum2 : a ^ 2 * exp (-2 * a * sHi) * (1 - exp (-sHi)) <
      (4 / 3.14159265 : ℝ) ^ 2 * 0.23473520 * (1 - 0.56601320) :=
    mul_lt_mul'' hnum1 (by linarith) (by positivity) h2pos.le
  have hrhs : (0.32037000 : ℝ) * (1 - 0.48449475) < exp (-2 * sHi) * (1 - exp (-a * sHi)) :=
    mul_lt_mul'' h3 (by linarith) (by norm_num) (by norm_num)
  linarith

/-- Certified 5-decimal enclosure $0.059210 < G(t_0) < 0.059211$ at $t_0 = 1.0668$
(`gauss.tex` line 130). -/
theorem polyaGap_benchmarkT0_bounds :
    (0.059210 : ℝ) < polyaGap benchmarkT0 ∧ polyaGap benchmarkT0 < 0.059211 := by
  have hs : 0 < sZero := by rw [sZero, benchmarkT0_def]; norm_num
  have hs_nn : 0 ≤ sZero := hs.le
  have ha_lo : (4 / 3.14159266 : ℝ) < 4 / π := four_div_pi_bounds.1
  have ha_hi : 4 / π < (4 / 3.14159265 : ℝ) := four_div_pi_bounds.2
  have he_lo : (0.56607362 : ℝ) < exp (-sZero) := by
    have hv : (0.56607362 : ℝ) < expNegTaylorPoly (2 * 5) sZero := by
      rw [sZero, benchmarkT0_def]
      simp only [expNegTaylorPoly_def, show 2 * 5 = 10 by norm_num, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num
    exact hv.trans (expNegTaylorPoly_even_lt_exp_neg 5 hs)
  have he_hi : exp (-sZero) < (0.56607364 : ℝ) := by
    have hv : expNegTaylorPoly (2 * 5 + 1) sZero < (0.56607364 : ℝ) := by
      rw [sZero, benchmarkT0_def]
      simp only [expNegTaylorPoly_def, show 2 * 5 + 1 = 11 by norm_num, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num
    exact (exp_neg_lt_expNegTaylorPoly_odd 5 hs).trans hv
  have hPm_lo : (0.6587308 : ℝ) < lowerBoundPm benchmarkT0 := by
    rw [lowerBoundPm_def, show -benchmarkT0 ^ 2 / 2 = -sZero by rw [sZero]; ring]
    exact lt_sqrt_of_sq_lt (by linarith)
  have hPm_hi : lowerBoundPm benchmarkT0 < (0.6587309 : ℝ) := by
    rw [lowerBoundPm_def, show -benchmarkT0 ^ 2 / 2 = -sZero by rw [sZero]; ring]
    exact (sqrt_lt' (by norm_num)).mpr (by linarith)
  let u_hi : ℝ := (4 / 3.14159265) * sZero
  let u_lo : ℝ := (4 / 3.14159266) * sZero
  have hea_lo : (0.48456051 : ℝ) < exp (-(4 / π) * sZero) := by
    have hv : (0.48456051 : ℝ) < expNegTaylorPoly (2 * 5) u_hi := by
      dsimp only [u_hi]; rw [sZero, benchmarkT0_def]
      simp only [expNegTaylorPoly_def, show 2 * 5 = 10 by norm_num, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num
    exact hv.trans ((expNegTaylorPoly_even_lt_exp_neg 5 (by dsimp [u_hi]; positivity)).trans
      (exp_lt_exp.mpr (by dsimp only [u_hi]; nlinarith)))
  have hea_hi : exp (-(4 / π) * sZero) < (0.48456054 : ℝ) := by
    have hv : expNegTaylorPoly (2 * 5 + 1) u_lo < (0.48456054 : ℝ) := by
      dsimp only [u_lo]; rw [sZero, benchmarkT0_def]
      simp only [expNegTaylorPoly_def, show 2 * 5 + 1 = 11 by norm_num, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num
    exact ((exp_lt_exp.mpr (by dsimp only [u_lo]; nlinarith)).trans
      (exp_neg_lt_expNegTaylorPoly_odd 5 (by dsimp [u_lo]; positivity))).trans hv
  have hPM_lo : (0.7179411 : ℝ) < upperBoundPM benchmarkT0 := by
    rw [upperBoundPM_def, show -(2 / π) * benchmarkT0 ^ 2 = -(4 / π) * sZero by rw [sZero]; ring]
    exact lt_sqrt_of_sq_lt (by linarith)
  have hPM_hi : upperBoundPM benchmarkT0 < (0.7179412 : ℝ) := by
    rw [upperBoundPM_def, show -(2 / π) * benchmarkT0 ^ 2 = -(4 / π) * sZero by rw [sZero]; ring]
    exact (sqrt_lt' (by norm_num)).mpr (by linarith)
  rw [polyaGap_def]
  exact ⟨by linarith, by linarith⟩

theorem polyaGap_benchmarkT0_gt : (0.059210 : ℝ) < polyaGap benchmarkT0 :=
  polyaGap_benchmarkT0_bounds.1

theorem polyaGap_benchmarkT0_lt : polyaGap benchmarkT0 < 0.059211 :=
  polyaGap_benchmarkT0_bounds.2

private lemma deriv_gapS_le_on_Icc {s : ℝ} (hs : s ∈ Icc sZero sHi) :
    deriv gapS s ≤ (0.00021 : ℝ) := by
  have hsZero_pos : 0 < sZero := by rw [sZero, benchmarkT0_def]; norm_num
  have hs_pos : 0 < s := lt_of_lt_of_le hsZero_pos hs.1
  have hsHi_pos : 0 < sHi := by rw [sHi]; norm_num
  rw [(hasDerivAt_gapS hs_pos).deriv]
  have ha_hi : 4 / π < (4 / 3.14159265 : ℝ) := four_div_pi_bounds.2
  have ha_lo : (4 / 3.14159266 : ℝ) < 4 / π := four_div_pi_bounds.1
  have hexp_as : exp (-(4 / π) * s) ≤ exp (-(4 / π) * sZero) := by
    refine exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_left hs.1 (by positivity : 0 ≤ 4 / π)
    linarith
  have hsqrt_as_le : sqrt (1 - exp (-(4 / π) * sZero)) ≤ sqrt (1 - exp (-(4 / π) * s)) :=
    sqrt_le_sqrt (sub_le_sub_left hexp_as 1)
  have hsqrt_as_pos : 0 < sqrt (1 - exp (-(4 / π) * sZero)) := by
    refine sqrt_pos.mpr (sub_pos.mpr (exp_lt_one_iff.mpr ?_))
    have : 0 < (4 / π) * sZero := by positivity
    linarith
  have ht1 : (4 / π) * exp (-(4 / π) * s) / (2 * sqrt (1 - exp (-(4 / π) * s))) ≤
      (4 / π) * exp (-(4 / π) * sZero) / (2 * sqrt (1 - exp (-(4 / π) * sZero))) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hexp_as (by positivity))
      (by positivity) (by linarith)
  have hexp_s : exp (-sHi) ≤ exp (-s) := exp_le_exp.mpr (by linarith [hs.2])
  have hsqrt_s_le : sqrt (1 - exp (-s)) ≤ sqrt (1 - exp (-sHi)) :=
    sqrt_le_sqrt (sub_le_sub_left hexp_s 1)
  have hsqrt_s_pos : 0 < sqrt (1 - exp (-s)) :=
    sqrt_pos.mpr (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith)))
  have ht2 : exp (-sHi) / (2 * sqrt (1 - exp (-sHi))) ≤ exp (-s) / (2 * sqrt (1 - exp (-s))) :=
    div_le_div₀ (exp_pos _).le hexp_s (by positivity) (by linarith)
  have hea_lo : (0.48456051 : ℝ) < exp (-(4 / π) * sZero) := by
    let u_hi : ℝ := (4 / 3.14159265) * sZero
    have hv : (0.48456051 : ℝ) < expNegTaylorPoly (2 * 5) u_hi := by
      dsimp only [u_hi]; rw [sZero, benchmarkT0_def]
      simp only [expNegTaylorPoly_def, show 2 * 5 = 10 by norm_num, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num
    refine hv.trans ((expNegTaylorPoly_even_lt_exp_neg 5 (by dsimp [u_hi]; positivity)).trans
      (exp_lt_exp.mpr ?_))
    dsimp only [u_hi]
    have := mul_lt_mul_of_pos_right ha_hi hsZero_pos
    linarith
  have hea_hi : exp (-(4 / π) * sZero) < (0.48456054 : ℝ) := by
    let u_lo : ℝ := (4 / 3.14159266) * sZero
    have hv : expNegTaylorPoly (2 * 5 + 1) u_lo < (0.48456054 : ℝ) := by
      dsimp only [u_lo]; rw [sZero, benchmarkT0_def]
      simp only [expNegTaylorPoly_def, show 2 * 5 + 1 = 11 by norm_num, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num
    refine (exp_lt_exp.mpr ?_).trans
      ((exp_neg_lt_expNegTaylorPoly_odd 5 (by dsimp [u_lo]; positivity)).trans hv)
    dsimp only [u_lo]
    have := mul_lt_mul_of_pos_right ha_lo hsZero_pos
    linarith
  have hPM_lo : (0.7179411 : ℝ) < sqrt (1 - exp (-(4 / π) * sZero)) :=
    lt_sqrt_of_sq_lt (by linarith)
  have ht1_num : (4 / π) * exp (-(4 / π) * sZero) / (2 * sqrt (1 - exp (-(4 / π) * sZero))) <
      (4 / 3.14159265 : ℝ) * 0.48456054 / (2 * 0.7179411) :=
    div_lt_div₀ (mul_lt_mul'' ha_hi hea_hi (by positivity) (exp_pos _).le)
      (by linarith) (by positivity) (by positivity)
  have hesHi_lo : (0.56601320 : ℝ) < exp (-sHi) := by
    have hv : (0.56601320 : ℝ) < expNegTaylorPoly (2 * 5) sHi := by
      rw [sHi]
      simp only [expNegTaylorPoly_def, show 2 * 5 = 10 by norm_num, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num
    exact hv.trans (expNegTaylorPoly_even_lt_exp_neg 5 hsHi_pos)
  have hPmHi_hi : sqrt (1 - exp (-sHi)) < (0.6587770 : ℝ) :=
    (sqrt_lt' (by norm_num)).mpr (by linarith)
  have ht2_num : (0.56601320 : ℝ) / (2 * 0.6587770) < exp (-sHi) / (2 * sqrt (1 - exp (-sHi))) :=
    div_lt_div₀ hesHi_lo (by linarith) (exp_pos _).le
      (mul_pos two_pos (sqrt_pos.mpr (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith)))))
  have hnum_lt : (4 / 3.14159265 : ℝ) * 0.48456054 / (2 * 0.7179411) -
      (0.56601320 : ℝ) / (2 * 0.6587770) ≤ (0.00021 : ℝ) := by norm_num
  linarith

/-! ### Global Maximum Existence, Uniqueness, and Tight Value Enclosure -/

/-- Existence and uniqueness of the global maximizer $t^* \in (1.0667, 1.0669)$ of
$G(t) = P_M(t) - P_m(t)$ on $[0, \infty)$ (with $t_0 = 1.0668 < t^*$), together with strict
monotonicity on $[0, t^*]$, strict antitonicity on $[t^*, \infty)$, global optimality
$G(t) \le G(t^*)$ for all $t \in \mathbb{R}$, and the certified value enclosure
$0.05921 < G(t^*) < 0.05922$ (`gauss.tex` Section 2, line 130). -/
theorem existsUnique_polyaGap_maximizer :
    ∃! tStar : ℝ, 0 ≤ tStar ∧
      (∀ t : ℝ, polyaGap t ≤ polyaGap tStar) ∧
      tStar ∈ Set.Ioo (1.0667 : ℝ) 1.0669 ∧
      benchmarkT0 < tStar ∧
      StrictMonoOn polyaGap (Set.Icc 0 tStar) ∧
      StrictAntiOn polyaGap (Set.Ici tStar) ∧
      polyaGap tStar ∈ Set.Ioo (0.05921 : ℝ) 0.05922 := by
  have hsZero_pos : 0 < sZero := by rw [sZero, benchmarkT0_def]; norm_num
  have hsZero_lt_sHi : sZero < sHi := by rw [sZero, sHi, benchmarkT0_def]; norm_num
  have hL_cont : ContinuousOn logDerivRatio (Icc sZero sHi) := fun s hs ↦
    (hasDerivAt_logDerivRatio (lt_of_lt_of_le hsZero_pos hs.1)).continuousAt.continuousWithinAt
  obtain ⟨sStar, hsStar_mem, hsStar_root⟩ := intermediate_value_Icc' hsZero_lt_sHi.le hL_cont
    ⟨logDerivRatio_sHi_neg.le, logDerivRatio_sZero_pos.le⟩
  have hsZero_lt_sStar : sZero < sStar := by
    rcases eq_or_lt_of_le hsStar_mem.1 with h | h
    · exfalso; rw [← h] at hsStar_root; linarith [logDerivRatio_sZero_pos]
    · exact h
  have hsStar_lt_sHi : sStar < sHi := by
    rcases eq_or_lt_of_le hsStar_mem.2 with h | h
    · exfalso; rw [h] at hsStar_root; linarith [logDerivRatio_sHi_neg]
    · exact h
  have hsStar_pos : 0 < sStar := hsZero_pos.trans hsZero_lt_sStar
  set tStar : ℝ := sqrt (2 * sStar)
  have htStar_pos : 0 < tStar := sqrt_pos.mpr (by linarith)
  have htStar_sq : tStar ^ 2 / 2 = sStar := by
    dsimp only [tStar]; rw [sq_sqrt (by linarith)]; ring
  have ht0_lt_tStar : benchmarkT0 < tStar := by
    have ht0_nn : 0 ≤ benchmarkT0 := by rw [benchmarkT0_def]; norm_num
    rw [← sqrt_sq ht0_nn]
    exact sqrt_lt_sqrt (sq_nonneg _) (by rw [sZero] at hsZero_lt_sStar; linarith)
  have htStar_lo : (1.0667 : ℝ) < tStar :=
    lt_trans (by rw [benchmarkT0_def]; norm_num) ht0_lt_tStar
  have htStar_hi : tStar < (1.0669 : ℝ) := by
    rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.0669)]
    exact sqrt_lt_sqrt (by linarith) (by rw [sHi] at hsStar_lt_sHi; linarith)
  have hgapS_cont_nonneg : ContinuousOn gapS (Ici 0) := fun s hs ↦ by
    rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hs_pos
    · exact ((Continuous.continuousAt (by fun_prop :
          Continuous fun u : ℝ ↦ sqrt (1 - exp (-(4 / π) * u)))).sub
        (Continuous.continuousAt (by fun_prop :
          Continuous fun u : ℝ ↦ sqrt (1 - exp (-u))))).continuousWithinAt
    · exact (hasDerivAt_gapS hs_pos).continuousAt.continuousWithinAt
  have hgapS_mono : StrictMonoOn gapS (Icc 0 sStar) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 sStar)
      (hgapS_cont_nonneg.mono Icc_subset_Ici_self) fun s hs ↦ ?_
    rw [interior_Icc, mem_Ioo] at hs
    rw [(deriv_gapS_sign_equiv hs.1).1, ← hsStar_root]
    exact strictAntiOn_logDerivRatio (mem_Ioi.mpr hs.1) (mem_Ioi.mpr hsStar_pos) hs.2
  have hgapS_anti : StrictAntiOn gapS (Ici sStar) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici sStar)
      (hgapS_cont_nonneg.mono (Ici_subset_Ici.mpr hsStar_pos.le)) fun s hs ↦ ?_
    rw [interior_Ici, mem_Ioi] at hs
    rw [(deriv_gapS_sign_equiv (hsStar_pos.trans hs)).2.2, ← hsStar_root]
    exact strictAntiOn_logDerivRatio (mem_Ioi.mpr hsStar_pos)
      (mem_Ioi.mpr (hsStar_pos.trans hs)) hs
  have hgap_mono : StrictMonoOn polyaGap (Icc 0 tStar) := fun a ha b hb hab ↦ by
    rw [polyaGap_eq_gapS, polyaGap_eq_gapS]
    exact hgapS_mono ⟨by positivity, by rw [← htStar_sq]; nlinarith [ha.1, ha.2]⟩
      ⟨by positivity, by rw [← htStar_sq]; nlinarith [hb.1, hb.2]⟩
      (by nlinarith [ha.1, ha.2, hb.1, hb.2])
  have hgap_anti : StrictAntiOn polyaGap (Ici tStar) := fun a ha b hb hab ↦ by
    rw [polyaGap_eq_gapS, polyaGap_eq_gapS]
    exact hgapS_anti (by rw [mem_Ici, ← htStar_sq]; nlinarith [mem_Ici.mp ha, htStar_pos])
      (by rw [mem_Ici, ← htStar_sq]; nlinarith [mem_Ici.mp hb, htStar_pos])
      (by nlinarith [mem_Ici.mp ha, mem_Ici.mp hb, htStar_pos])
  have hmax_nonneg : ∀ t : ℝ, 0 ≤ t → polyaGap t ≤ polyaGap tStar := fun t ht ↦ by
    rcases le_total t tStar with ht_le | ht_ge
    · exact hgap_mono.monotoneOn ⟨ht, ht_le⟩ ⟨htStar_pos.le, le_rfl⟩ ht_le
    · exact hgap_anti.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht_ge) ht_ge
  have hmax_all : ∀ t : ℝ, polyaGap t ≤ polyaGap tStar := fun t ↦ by
    rcases le_total 0 t with ht | ht
    · exact hmax_nonneg t ht
    · rw [← polyaGap_neg t]; exact hmax_nonneg (-t) (neg_nonneg.mpr ht)
  have hval_lo : (0.05921 : ℝ) < polyaGap tStar := by
    have ht0_nn : 0 ≤ benchmarkT0 := by rw [benchmarkT0_def]; norm_num
    have hlt := hgap_mono ⟨ht0_nn, ht0_lt_tStar.le⟩ ⟨htStar_pos.le, le_rfl⟩ ht0_lt_tStar
    linarith [polyaGap_benchmarkT0_gt]
  have hval_hi : polyaGap tStar < (0.05922 : ℝ) := by
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope gapS hsZero_lt_sStar
      (hgapS_cont_nonneg.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hsZero_pos.le)))
      (fun s hs ↦ (hasDerivAt_gapS (hsZero_pos.trans hs.1)).differentiableAt.differentiableWithinAt)
    have hc_le := deriv_gapS_le_on_Icc ⟨hc_mem.1.le, hc_mem.2.le.trans hsStar_lt_sHi.le⟩
    have hdiff_pos : 0 < sStar - sZero := sub_pos.mpr hsZero_lt_sStar
    have hdiff_lt : sStar - sZero < (0.00012 : ℝ) := by
      rw [sZero, benchmarkT0_def] at *; rw [sHi] at hsStar_lt_sHi; norm_num at *; linarith
    have hinc : gapS sStar - gapS sZero ≤ (0.00021 : ℝ) * (sStar - sZero) := by
      have hmul := mul_le_mul_of_nonneg_right hc_le hdiff_pos.le
      rwa [hc_eq, div_mul_cancel₀ _ hdiff_pos.ne'] at hmul
    have hs0_gap : gapS sZero = polyaGap benchmarkT0 := (polyaGap_eq_gapS benchmarkT0).symm
    rw [polyaGap_eq_gapS, htStar_sq]
    nlinarith [polyaGap_benchmarkT0_lt]
  refine ⟨tStar, ⟨htStar_pos.le, hmax_all, ⟨htStar_lo, htStar_hi⟩, ht0_lt_tStar,
    hgap_mono, hgap_anti, ⟨hval_lo, hval_hi⟩⟩, ?_⟩
  intro t' ⟨ht'_nonneg, ht'_max, _⟩
  rcases lt_trichotomy t' tStar with hlt | rfl | hgt
  · have hlt_gap := hgap_mono ⟨ht'_nonneg, hlt.le⟩ ⟨htStar_pos.le, le_rfl⟩ hlt
    linarith [ht'_max tStar]
  · rfl
  · have hlt_gap := hgap_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt
    linarith [ht'_max tStar]

/-- Direct global maximum existence and uniqueness on $\mathbb{R}$ stated for
`upperBoundPM t - lowerBoundPm t` (`gauss.tex` Section 2, line 130). -/
theorem existsUnique_upperBoundPM_sub_lowerBoundPm_maximizer :
    ∃! tStar : ℝ, 0 ≤ tStar ∧
      (∀ t : ℝ, upperBoundPM t - lowerBoundPm t ≤ upperBoundPM tStar - lowerBoundPm tStar) ∧
      tStar ∈ Set.Ioo (1.0667 : ℝ) 1.0669 ∧
      (0.05921 : ℝ) < upperBoundPM tStar - lowerBoundPm tStar ∧
      upperBoundPM tStar - lowerBoundPm tStar < 0.05922 := by
  obtain ⟨tStar, ⟨ht0, hmax, hmem, _, hmono, hanti, hval⟩, _⟩ := existsUnique_polyaGap_maximizer
  refine ⟨tStar, ⟨ht0, hmax, hmem, hval.1, hval.2⟩, fun t' ⟨ht'0, ht'max, _⟩ ↦ ?_⟩
  rcases lt_trichotomy t' tStar with hlt | rfl | hgt
  · have hlt_gap := hmono ⟨ht'0, hlt.le⟩ ⟨ht0, le_rfl⟩ hlt
    have hle := ht'max tStar
    rw [← polyaGap_def t', ← polyaGap_def tStar] at hle
    linarith
  · rfl
  · have hlt_gap := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt
    have hle := ht'max tStar
    rw [← polyaGap_def t', ← polyaGap_def tStar] at hle
    linarith

/-- Strict global optimality: for every $t \in \mathbb{R}$ with $|t| \ne t^*$,
$G(t) < G(t^*)$. -/
theorem polyaGap_lt_of_abs_ne {tStar t : ℝ}
    (htStar : 0 ≤ tStar)
    (hmono : StrictMonoOn polyaGap (Set.Icc 0 tStar))
    (hanti : StrictAntiOn polyaGap (Set.Ici tStar))
    (hne : |t| ≠ tStar) : polyaGap t < polyaGap tStar := by
  have heq_abs : polyaGap |t| = polyaGap t := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, polyaGap_neg]
  rw [← heq_abs]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hmono ⟨abs_nonneg t, hlt.le⟩ ⟨htStar, le_rfl⟩ hlt
  · exact hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt

/-- Sharp uniform upper bound $P_M(t) - P_m(t) < 0.05922$ for all $t \in \mathbb{R}$
(`gauss.tex` Section 2, line 130). -/
theorem upperBoundPM_sub_lowerBoundPm_lt_pointZeroFiveNineTwoTwo (t : ℝ) :
    upperBoundPM t - lowerBoundPm t < 0.05922 := by
  obtain ⟨tStar, ⟨_, hmax, _, _, _, _, hval⟩, _⟩ := existsUnique_polyaGap_maximizer
  exact lt_of_le_of_lt (hmax t) hval.2

/-- At $t_0 = 1.0668$, the Pólya gap already strictly exceeds the 4-decimal value $0.0592$
(`gauss.tex` lines 130, 142). -/
theorem not_polyaGap_le_pointZeroFiveNineTwo : ¬ (polyaGap benchmarkT0 ≤ 0.0592) := by
  linarith [polyaGap_benchmarkT0_gt]

/-- Refutation of the strict global claim $P_M(t) - P_m(t) < 0.0592$ (`gauss.tex` line 142),
witnessed at $t_0 = 1.0668$. -/
theorem not_forall_upperBoundPM_sub_lowerBoundPm_lt_pointZeroFiveNineTwo :
    ¬ (∀ t : ℝ, upperBoundPM t - lowerBoundPm t < 0.0592) := by
  intro h
  linarith [h benchmarkT0, polyaGap_def benchmarkT0, polyaGap_benchmarkT0_gt]

end Papers.arxiv_2202_12394
