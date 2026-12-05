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
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2202_12394.BasicConcepts

/-!
# Sections 2–3: Leading-Order Gap Bounds and Simple Exponential Extensions

Formalizes the leading-order Pólya gap bound $P_M(t) - P_m(t) < 0.06$ (`gauss.tex` lines 130,
142), benchmark evaluation bounds at $t_0 = 1.0668$, counterexamples to the rounded Section 2–3
error thresholds (`< 0.006`, `< 0.0033`, `< 0.00003`), and the general Section 3 $N$-exponential
bracketing inequalities ($N = 1, 2, 3$ and arbitrary $N \ge 1$) of Dmitri Martila and Stefan
Groote, *Evaluation of the Gauss integral* (`arXiv:2202.12394v1`).
-/

public section

namespace Papers.arxiv_2202_12394

open MeasureTheory ProbabilityTheory Real Set
open scoped Real NNReal Topology

private lemma four_div_pi_sub_one_bounds :
    (2732 / 10000 : ℝ) < 4 / π - 1 ∧ 4 / π - 1 < 2733 / 10000 := by
  refine ⟨?_, ?_⟩
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ pi_pos]
    calc ((2732 / 10000 : ℝ) + 1) * π < ((2732 / 10000 : ℝ) + 1) * 3.1416 := by
          gcongr; exact pi_lt_d4
      _ < 4 := by norm_num
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ pi_pos]
    calc (4 : ℝ) < (2733 / 10000 + 1) * 3.1415 := by norm_num
      _ < (2733 / 10000 + 1) * π := by gcongr; exact pi_gt_d4

private lemma mul_one_sub_exp_neg_le {a s : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hs : 0 ≤ s) :
    a * (1 - exp (-s)) ≤ 1 - exp (-a * s) := by
  let g : ℝ → ℝ := fun u ↦ (1 - exp (-a * u)) - a * (1 - exp (-u))
  have hderiv : ∀ u : ℝ, HasDerivAt g (a * (exp (-a * u) - exp (-u))) u := fun u ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - exp (-a * x)) (a * exp (-a * u)) u := by
      have hlin : HasDerivAt (fun x : ℝ ↦ -a * x) (-a) u :=
        ((hasDerivAt_id' u).const_mul (-a)).congr_deriv (by ring)
      exact ((hasDerivAt_const u (1 : ℝ)).sub hlin.exp).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ a * (1 - exp (-x))) (a * exp (-u)) u := by
      have hneg : HasDerivAt (fun x : ℝ ↦ -x) (-1) u := hasDerivAt_neg u
      exact (((hasDerivAt_const u (1 : ℝ)).sub hneg.exp).const_mul a).congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by ring)
  have hcont : ContinuousOn g (Ici 0) :=
    fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt
  have hmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
      (fun u _ ↦ (hderiv u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    rw [interior_Ici, mem_Ioi] at hu
    rw [(hderiv u).deriv]
    have hexp : exp (-u) ≤ exp (-a * u) := exp_le_exp.mpr (by nlinarith)
    exact mul_nonneg ha0 (sub_nonneg.mpr hexp)
  have hg0 := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
  dsimp only [g] at hg0
  simp only [mul_zero, neg_zero, exp_zero, sub_self] at hg0
  linarith

private lemma sqrt_one_add_ge {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 0.35) :
    1 + 0.46 * u ≤ sqrt (1 + u) := by
  refine le_sqrt_of_sq_le ?_
  have hdiff : (1 + u) - (1 + 0.46 * u) ^ 2 = u * (0.08 - 0.2116 * u) := by ring
  nlinarith [mul_nonneg hu0 (by linarith : 0 ≤ 0.08 - 0.2116 * u)]

private lemma one_sub_exp_neg_ge_sinh_poly {s : ℝ} (hs : 0 ≤ s) :
    exp (-s / 2) * (s + s ^ 3 / 24) ≤ 1 - exp (-s) := by
  let h : ℝ → ℝ := fun x ↦ exp x - exp (-x) - (2 * x + x ^ 3 / 3)
  have hderiv : ∀ x : ℝ, HasDerivAt h (exp x + exp (-x) - (2 + x ^ 2)) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ exp t - exp (-t)) (exp x + exp (-x)) x := by
      have hn := (hasDerivAt_neg x).exp
      exact ((hasDerivAt_exp x).sub hn).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t + t ^ 3 / 3) (2 + x ^ 2) x := by
      have hc : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x := by
        simpa using ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by ring)
      exact (((hasDerivAt_id' x).const_mul 2).add hc).congr_deriv (by ring)
    exact h1.sub h2
  have hcont : ContinuousOn h (Ici 0) :=
    fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt
  have hmono : MonotoneOn h (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Ici, mem_Ioi] at hx
    rw [(hderiv x).deriv]
    have hsum := Real.sum_le_exp_of_nonneg hx.le 4
    have hsum_eq : (∑ i ∈ Finset.range 4, x ^ i / (i.factorial : ℝ)) =
        1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num
    have hneg := expNegTaylorPoly_even_le_exp_neg 2 hx.le
    have hneg_eq : expNegTaylorPoly (2 * 2) x = 1 - x + x ^ 2 / 2 - x ^ 3 / 6 := by
      simp only [expNegTaylorPoly_def, show 2 * 2 = 4 by norm_num, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num; ring
    linarith
  have hu : 0 ≤ s / 2 := by positivity
  have hval := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
  dsimp only [h] at hval
  simp only [neg_zero, exp_zero, sub_self, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, add_zero] at hval
  have hmul : exp (-s / 2) * (2 * (s / 2) + (s / 2) ^ 3 / 3) ≤
      exp (-s / 2) * (exp (s / 2) - exp (-(s / 2))) :=
    mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
  have hleft : exp (-s / 2) * (2 * (s / 2) + (s / 2) ^ 3 / 3) =
      exp (-s / 2) * (s + s ^ 3 / 24) := by ring
  have hright : exp (-s / 2) * (exp (s / 2) - exp (-(s / 2))) = 1 - exp (-s) := by
    rw [mul_sub, ← exp_add, ← exp_add]
    have hz : -s / 2 + s / 2 = 0 := by ring
    have hs2 : -s / 2 + -(s / 2) = -s := by ring
    rw [hz, hs2, exp_zero]
  linarith

private noncomputable def gapE4 (s : ℝ) : ℝ :=
  1 - s + s ^ 2 / 2 - s ^ 3 / 6

private noncomputable def gapT4 (s : ℝ) : ℝ :=
  1 + 3 / 4 * s + (3 / 4 * s) ^ 2 / 2 + (3 / 4 * s) ^ 3 / 6 + (3 / 4 * s) ^ 4 / 24

private noncomputable def gapFactor (s : ℝ) : ℝ :=
  1 - (2733 / 10000 : ℝ) * s / 2 + ((2733 / 10000 : ℝ) * s) ^ 2 / 6

private lemma poly_gap_pos_le_one {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (2733 / 10000 : ℝ) ^ 2 * s * (gapFactor s) ^ 2 <
      (6 / 100 : ℝ) ^ 2 * (2 + (157 / 1250 : ℝ) * gapE4 s) ^ 2 *
        (1 + s ^ 2 / 24) * (gapT4 s) ^ 2 := by
  set Q : ℝ :=
    (6256542051369800899362047660061 / 128000000000000000000000000000000 : ℝ) +
    (3675532437280350595083784809 / 320000000000000000000000000000 : ℝ) * s +
    (68523595818417658355234907 / 12800000000000000000000000000 : ℝ) * s ^ 2 +
    (85767621119212476479169 / 64000000000000000000000000 : ℝ) * s ^ 3 +
    (91297298638627 / 393216000000000000 : ℝ) * s ^ 4
  set R : ℝ :=
    (492246933979516877972707152461811 / 1280000000000000000000000000000000000 : ℝ) * (1 - s) +
    (202388334665703497329163739380811 / 1280000000000000000000000000000000000 : ℝ) * s
  set tail : ℝ :=
    (114730893901 / 49152000000000000 : ℝ) * s ^ 6 * (1 - s ^ 2) +
    (19277263483 / 8192000000000000 : ℝ) * s ^ 6 * (1 - s ^ 3) +
    (83515273797 / 131072000000000000 : ℝ) * s ^ 6 * (1 - s ^ 4) +
    (1590972531 / 13107200000000000 : ℝ) * s ^ 6 * (1 - s ^ 5) +
    (213884397 / 32768000000000000 : ℝ) * s ^ 6 * (1 - s ^ 6) +
    (14718297127 / 512000000000000 : ℝ) * s ^ 7 +
    (4336497 / 32768000000000000 : ℝ) * s ^ 13 +
    (312130287 / 524288000000000000 : ℝ) * s ^ 14 +
    (13975983 / 262144000000000000 : ℝ) * s ^ 15 +
    (5989707 / 524288000000000000 : ℝ) * s ^ 16
  have hid : (6 / 100 : ℝ) ^ 2 * (2 + (157 / 1250 : ℝ) * gapE4 s) ^ 2 *
        (1 + s ^ 2 / 24) * (gapT4 s) ^ 2 -
      (2733 / 10000 : ℝ) ^ 2 * s * (gapFactor s) ^ 2 =
      (s - 57 / 100) ^ 2 * Q + R + tail := by
    dsimp only [gapE4, gapT4, gapFactor, Q, R, tail]
    ring
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  have h1s2 : 0 ≤ 1 - s ^ 2 := sub_nonneg.mpr (pow_le_one₀ hs0.le hs1)
  have h1s3 : 0 ≤ 1 - s ^ 3 := sub_nonneg.mpr (pow_le_one₀ hs0.le hs1)
  have h1s4 : 0 ≤ 1 - s ^ 4 := sub_nonneg.mpr (pow_le_one₀ hs0.le hs1)
  have h1s5 : 0 ≤ 1 - s ^ 5 := sub_nonneg.mpr (pow_le_one₀ hs0.le hs1)
  have h1s6 : 0 ≤ 1 - s ^ 6 := sub_nonneg.mpr (pow_le_one₀ hs0.le hs1)
  have hpos : 0 < (s - 57 / 100) ^ 2 * Q + R + tail := by
    dsimp only [Q, R, tail]
    positivity
  linarith

private lemma poly_gap_pos_ge_one {s : ℝ} (hs1 : 1 ≤ s) :
    (2733 / 10000 : ℝ) ^ 2 * s * (gapFactor s) ^ 2 <
      (6 / 100 : ℝ) ^ 2 * 4 * (1 + s ^ 2 / 24) * (gapT4 s) ^ 2 := by
  set u : ℝ := s - 1
  have hu : 0 ≤ u := sub_nonneg.mpr hs1
  set P : ℝ :=
    (39164235582628512609909 / 4000000000000000000000000 : ℝ) +
    (50153798144148653929659 / 800000000000000000000000 : ℝ) * u +
    (19250189465380134070017 / 200000000000000000000000 : ℝ) * u ^ 2 +
    (16938692865896997819159 / 400000000000000000000000 : ℝ) * u ^ 3 +
    (13977954899970024607659 / 800000000000000000000000 : ℝ) * u ^ 4 +
    (20149954732658108271159 / 4000000000000000000000000 : ℝ) * u ^ 5 +
    (2377431 / 2097152000 : ℝ) * u ^ 6 +
    (101817 / 524288000 : ℝ) * u ^ 7 +
    (4131 / 167772160 : ℝ) * u ^ 8 +
    (22599 / 10485760000 : ℝ) * u ^ 9 +
    (2187 / 20971520000 : ℝ) * u ^ 10
  have hid : (6 / 100 : ℝ) ^ 2 * 4 * (1 + s ^ 2 / 24) * (gapT4 s) ^ 2 -
      (2733 / 10000 : ℝ) ^ 2 * s * (gapFactor s) ^ 2 = P := by
    dsimp only [gapT4, gapFactor, P, u]
    ring
  have hpos : 0 < P := by
    dsimp only [P]
    positivity
  linarith

private lemma sqrt_gap_lt_pointZeroSix {s : ℝ} (hs : 0 < s) :
    sqrt (1 - exp (-(4 / π) * s)) - sqrt (1 - exp (-s)) < 0.06 := by
  set a₀ : ℝ := 2732 / 10000
  set a₁ : ℝ := 2733 / 10000
  set PM : ℝ := sqrt (1 - exp (-(4 / π) * s))
  set Pm : ℝ := sqrt (1 - exp (-s))
  have hpi := four_div_pi_sub_one_bounds
  have hexp_s_lt : exp (-s) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hexp_4pi_le : exp (-(4 / π) * s) ≤ exp (-s) :=
    exp_le_exp.mpr (by nlinarith [hpi.1])
  have hPm_pos : 0 < Pm := sqrt_pos.mpr (by linarith)
  have hPM_ge_Pm : Pm ≤ PM := sqrt_le_sqrt (by linarith)
  have hdiff_nonneg : 0 ≤ PM - Pm := sub_nonneg.mpr hPM_ge_Pm
  have hPM_nonneg_rad : 0 ≤ 1 - exp (-(4 / π) * s) := by linarith [exp_pos (-(4 / π) * s)]
  have hPm_nonneg_rad : 0 ≤ 1 - exp (-s) := by linarith
  have hprod_eq : (PM - Pm) * (PM + Pm) = exp (-s) - exp (-(4 / π) * s) := by
    dsimp only [PM, Pm]
    have hsq := mul_self_sub_mul_self (sqrt (1 - exp (-(4 / π) * s))) (sqrt (1 - exp (-s)))
    rw [← sq, ← sq, sq_sqrt hPM_nonneg_rad, sq_sqrt hPm_nonneg_rad] at hsq
    linarith
  have hnum : exp (-s) - exp (-(4 / π) * s) ≤ exp (-s) * a₁ * s * gapFactor s := by
    have hexp_le : exp (-(1 + a₁) * s) ≤ exp (-(4 / π) * s) :=
      exp_le_exp.mpr (by nlinarith [hpi.2])
    have hfac : exp (-s) - exp (-(1 + a₁) * s) = exp (-s) * (1 - exp (-(a₁ * s))) := by
      have heq : exp (-(1 + a₁) * s) = exp (-s) * exp (-(a₁ * s)) := by
        rw [← exp_add]; congr 1; ring
      rw [heq]; ring
    have htay := expNegTaylorPoly_even_le_exp_neg 2 (by positivity : 0 ≤ a₁ * s)
    have htay_eq : expNegTaylorPoly (2 * 2) (a₁ * s) =
        1 - a₁ * s + (a₁ * s) ^ 2 / 2 - (a₁ * s) ^ 3 / 6 := by
      simp only [expNegTaylorPoly_def, show 2 * 2 = 4 by norm_num, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num; ring
    rw [htay_eq] at htay
    have h1d : 1 - exp (-(a₁ * s)) ≤ (a₁ * s) * gapFactor s := by
      dsimp only [gapFactor, a₁] at *; linarith
    have hmul := mul_le_mul_of_nonneg_left h1d (exp_pos (-s)).le
    calc exp (-s) - exp (-(4 / π) * s)
        ≤ exp (-s) - exp (-(1 + a₁) * s) := by linarith
      _ = exp (-s) * (1 - exp (-(a₁ * s))) := hfac
      _ ≤ exp (-s) * ((a₁ * s) * gapFactor s) := hmul
      _ = exp (-s) * a₁ * s * gapFactor s := by ring
  have hT4_pos : 0 < gapT4 s := by dsimp only [gapT4]; positivity
  have hT4_le : gapT4 s ≤ exp (3 / 4 * s) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 3 / 4 * s) 5
    have hsum_eq : (∑ i ∈ Finset.range 5, (3 / 4 * s) ^ i / (i.factorial : ℝ)) = gapT4 s := by
      dsimp only [gapT4]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num
    linarith
  have hexp_inv4 : exp (-3 * s / 4) ≤ (gapT4 s)⁻¹ := by
    rw [show -3 * s / 4 = -(3 / 4 * s) by ring, exp_neg]
    exact inv_anti₀ hT4_pos hT4_le
  have hPm_ge : exp (-s / 4) * sqrt s * sqrt (1 + s ^ 2 / 24) ≤ Pm := by
    have hsinh := one_sub_exp_neg_ge_sinh_poly hs.le
    have hfac : exp (-s / 2) * (s + s ^ 3 / 24) = (exp (-s / 2) * s) * (1 + s ^ 2 / 24) := by ring
    dsimp only [Pm]
    have hsqrt_e : sqrt (exp (-s / 2)) = exp (-s / 4) := by
      rw [← exp_half (-s / 2)]; congr 1; ring
    calc exp (-s / 4) * sqrt s * sqrt (1 + s ^ 2 / 24)
        = sqrt (exp (-s / 2) * s) * sqrt (1 + s ^ 2 / 24) := by
          rw [sqrt_mul (exp_pos _).le, hsqrt_e]
      _ = sqrt ((exp (-s / 2) * s) * (1 + s ^ 2 / 24)) :=
          (sqrt_mul (mul_nonneg (exp_pos _).le hs.le) (1 + s ^ 2 / 24)).symm
      _ ≤ sqrt (1 - exp (-s)) := sqrt_le_sqrt (hfac ▸ hsinh)
  have hd_nonneg : 0 ≤ gapFactor s := by
    dsimp only [gapFactor]
    have hid : 1 - (2733 / 10000 : ℝ) * s / 2 + ((2733 / 10000 : ℝ) * s) ^ 2 / 6 =
        (1 - (2733 / 10000 : ℝ) * s / 4) ^ 2 +
          5 * ((2733 / 10000 : ℝ) * s) ^ 2 / 48 := by ring
    rw [hid]; positivity
  have hnum_split : exp (-s) * a₁ * s * gapFactor s =
      (exp (-s / 4) * sqrt s) * (exp (-3 * s / 4) * a₁ * sqrt s * gapFactor s) := by
    have hexp_split : exp (-s / 4) * exp (-3 * s / 4) = exp (-s) := by
      rw [← exp_add]; congr 1; ring
    have hs_split : sqrt s * sqrt s = s := mul_self_sqrt hs.le
    calc exp (-s) * a₁ * s * gapFactor s
        = (exp (-s / 4) * exp (-3 * s / 4)) * a₁ * (sqrt s * sqrt s) * gapFactor s := by
          rw [hexp_split, hs_split]
      _ = (exp (-s / 4) * sqrt s) *
            (exp (-3 * s / 4) * a₁ * sqrt s * gapFactor s) := by ring
  have hnum_T4 : exp (-3 * s / 4) * a₁ * sqrt s * gapFactor s ≤
      (gapT4 s)⁻¹ * a₁ * sqrt s * gapFactor s :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hexp_inv4 (by dsimp only [a₁]; norm_num))
        (sqrt_nonneg s))
      hd_nonneg
  have h1s_rad : 0 < 1 + s ^ 2 / 24 := by positivity
  by_cases hs1 : s ≤ 1
  · have he4_nonneg : 0 ≤ gapE4 s := by
      have hid : gapE4 s = (1 - s) + s ^ 2 * (3 - s) / 6 := by dsimp only [gapE4]; ring
      have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
      have h3s : 0 ≤ 3 - s := by linarith
      rw [hid]; positivity
    have he4_le : gapE4 s ≤ exp (-s) := by
      have htay := expNegTaylorPoly_even_le_exp_neg 2 hs.le
      have htay_eq : expNegTaylorPoly (2 * 2) s = gapE4 s := by
        dsimp only [gapE4]
        simp only [expNegTaylorPoly_def, show 2 * 2 = 4 by norm_num, Finset.sum_range_succ,
          Finset.range_zero, Finset.sum_empty, zero_add]
        norm_num; ring
      linarith
    have h2e4 : 0 < 2 + (157 / 1250 : ℝ) * gapE4 s := by linarith
    have hPM_rad_ge : (1 - exp (-s)) * (1 + a₀ * exp (-s)) ≤ 1 - exp (-(4 / π) * s) := by
      have hexp_le : exp (-(4 / π) * s) ≤ exp (-(1 + a₀) * s) :=
        exp_le_exp.mpr (by nlinarith [hpi.1])
      have heq : exp (-(1 + a₀) * s) = exp (-s) * exp (-a₀ * s) := by
        rw [← exp_add]; congr 1; ring
      have ha := mul_one_sub_exp_neg_le (by norm_num : (0 : ℝ) ≤ a₀)
        (by norm_num : a₀ ≤ 1) hs.le
      calc (1 - exp (-s)) * (1 + a₀ * exp (-s))
          = (1 - exp (-s)) + exp (-s) * (a₀ * (1 - exp (-s))) := by ring
        _ ≤ (1 - exp (-s)) + exp (-s) * (1 - exp (-a₀ * s)) := by gcongr
        _ = 1 - exp (-s) * exp (-a₀ * s) := by ring
        _ = 1 - exp (-(1 + a₀) * s) := by rw [heq]
        _ ≤ 1 - exp (-(4 / π) * s) := by linarith
    have hPM_ge : Pm * (1 + (157 / 1250 : ℝ) * exp (-s)) ≤ PM := by
      have hsqrt_rad : Pm * sqrt (1 + a₀ * exp (-s)) ≤ PM := by
        dsimp only [Pm, PM]; rw [← sqrt_mul hPm_nonneg_rad]
        exact sqrt_le_sqrt hPM_rad_ge
      have hu0 : 0 ≤ a₀ * exp (-s) := mul_nonneg (by norm_num) (exp_pos _).le
      have hu1 : a₀ * exp (-s) ≤ 0.35 := by
        have : a₀ * exp (-s) ≤ a₀ * 1 := mul_le_mul_of_nonneg_left hexp_s_lt.le (by norm_num)
        linarith [show a₀ * 1 ≤ 0.35 by dsimp only [a₀]; norm_num]
      have hsq1 : 1 + (157 / 1250 : ℝ) * exp (-s) ≤ sqrt (1 + a₀ * exp (-s)) := by
        have h1 := sqrt_one_add_ge hu0 hu1
        have hcoef : (157 / 1250 : ℝ) ≤ 0.46 * a₀ := by dsimp only [a₀]; norm_num
        nlinarith [exp_pos (-s)]
      exact (mul_le_mul_of_nonneg_left hsq1 hPm_pos.le).trans hsqrt_rad
    have hden_mid : Pm * (2 + (157 / 1250 : ℝ) * gapE4 s) ≤ PM + Pm := by
      have h1 : 2 + (157 / 1250 : ℝ) * gapE4 s ≤ 2 + (157 / 1250) * exp (-s) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hPm_pos.le
      linarith
    have hden : exp (-s / 4) * sqrt s * sqrt (1 + s ^ 2 / 24) *
        (2 + (157 / 1250 : ℝ) * gapE4 s) ≤ PM + Pm :=
      (mul_le_mul_of_nonneg_right hPm_ge h2e4.le).trans hden_mid
    have hcomb : (PM - Pm) * (exp (-s / 4) * sqrt s * sqrt (1 + s ^ 2 / 24) *
          (2 + (157 / 1250 : ℝ) * gapE4 s)) ≤
        (exp (-s / 4) * sqrt s) * ((gapT4 s)⁻¹ * a₁ * sqrt s * gapFactor s) := by
      have h1 := mul_le_mul_of_nonneg_left hden hdiff_nonneg
      rw [hprod_eq] at h1
      exact (h1.trans hnum).trans (hnum_split.symm ▸
        mul_le_mul_of_nonneg_left hnum_T4 (by positivity))
    have hcancel : (PM - Pm) * (sqrt (1 + s ^ 2 / 24) * (2 + (157 / 1250 : ℝ) * gapE4 s)) ≤
        (gapT4 s)⁻¹ * a₁ * sqrt s * gapFactor s := by
      have hpos_es : 0 < exp (-s / 4) * sqrt s := mul_pos (exp_pos _) (sqrt_pos.mpr hs)
      refine le_of_mul_le_mul_left ?_ hpos_es
      linarith [show (exp (-s / 4) * sqrt s) *
          ((PM - Pm) * (sqrt (1 + s ^ 2 / 24) * (2 + (157 / 1250 : ℝ) * gapE4 s))) =
        (PM - Pm) * (exp (-s / 4) * sqrt s * sqrt (1 + s ^ 2 / 24) *
          (2 + (157 / 1250 : ℝ) * gapE4 s)) by ring]
    have hclear : (PM - Pm) *
        (sqrt (1 + s ^ 2 / 24) * (2 + (157 / 1250 : ℝ) * gapE4 s) * gapT4 s) ≤
        a₁ * sqrt s * gapFactor s := by
      have hmul := mul_le_mul_of_nonneg_right hcancel hT4_pos.le
      have hrhs : (gapT4 s)⁻¹ * a₁ * sqrt s * gapFactor s * gapT4 s =
          a₁ * sqrt s * gapFactor s := by field_simp [hT4_pos.ne']
      linarith [show (PM - Pm) * (sqrt (1 + s ^ 2 / 24) *
          (2 + (157 / 1250 : ℝ) * gapE4 s)) * gapT4 s =
        (PM - Pm) * (sqrt (1 + s ^ 2 / 24) *
          (2 + (157 / 1250 : ℝ) * gapE4 s) * gapT4 s) by ring]
    have hsq := pow_le_pow_left₀
      (mul_nonneg hdiff_nonneg (mul_nonneg (mul_nonneg (sqrt_nonneg _) h2e4.le) hT4_pos.le))
      hclear 2
    have hlhs_sq : ((PM - Pm) *
        (sqrt (1 + s ^ 2 / 24) * (2 + (157 / 1250 : ℝ) * gapE4 s) * gapT4 s)) ^ 2 =
        (PM - Pm) ^ 2 *
          ((2 + (157 / 1250 : ℝ) * gapE4 s) ^ 2 * (1 + s ^ 2 / 24) * (gapT4 s) ^ 2) := by
      rw [mul_pow, mul_pow, mul_pow, sq_sqrt h1s_rad.le]; ring
    have hrhs_sq : (a₁ * sqrt s * gapFactor s) ^ 2 = a₁ ^ 2 * s * (gapFactor s) ^ 2 := by
      rw [mul_pow, mul_pow, sq_sqrt hs.le]
    rw [hlhs_sq, hrhs_sq] at hsq
    have hpoly := poly_gap_pos_le_one hs hs1
    have hden_pos : 0 < (2 + (157 / 1250 : ℝ) * gapE4 s) ^ 2 *
        (1 + s ^ 2 / 24) * (gapT4 s) ^ 2 :=
      mul_pos (mul_pos (pow_pos h2e4 2) h1s_rad) (pow_pos hT4_pos 2)
    have hlt_sq : (PM - Pm) ^ 2 < (0.06 : ℝ) ^ 2 := by
      refine lt_of_mul_lt_mul_right ?_ hden_pos.le
      calc (PM - Pm) ^ 2 *
            ((2 + (157 / 1250 : ℝ) * gapE4 s) ^ 2 * (1 + s ^ 2 / 24) * (gapT4 s) ^ 2)
          ≤ a₁ ^ 2 * s * (gapFactor s) ^ 2 := hsq
        _ < (6 / 100 : ℝ) ^ 2 * (2 + (157 / 1250 : ℝ) * gapE4 s) ^ 2 *
              (1 + s ^ 2 / 24) * (gapT4 s) ^ 2 := hpoly
        _ = (0.06 : ℝ) ^ 2 *
              ((2 + (157 / 1250 : ℝ) * gapE4 s) ^ 2 * (1 + s ^ 2 / 24) * (gapT4 s) ^ 2) := by
            norm_num; ring
    have habs := sq_lt_sq.mp hlt_sq
    rwa [abs_of_nonneg hdiff_nonneg, abs_of_nonneg (by norm_num)] at habs
  · push Not at hs1
    have hden : exp (-s / 4) * sqrt s * sqrt (1 + s ^ 2 / 24) * 2 ≤ PM + Pm := by
      have h2 := mul_le_mul_of_nonneg_right hPm_ge (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have hcomb : (PM - Pm) * (exp (-s / 4) * sqrt s * sqrt (1 + s ^ 2 / 24) * 2) ≤
        (exp (-s / 4) * sqrt s) * ((gapT4 s)⁻¹ * a₁ * sqrt s * gapFactor s) := by
      have h1 := mul_le_mul_of_nonneg_left hden hdiff_nonneg
      rw [hprod_eq] at h1
      exact (h1.trans hnum).trans (hnum_split.symm ▸
        mul_le_mul_of_nonneg_left hnum_T4 (by positivity))
    have hcancel : (PM - Pm) * (sqrt (1 + s ^ 2 / 24) * 2) ≤
        (gapT4 s)⁻¹ * a₁ * sqrt s * gapFactor s := by
      have hpos_es : 0 < exp (-s / 4) * sqrt s := mul_pos (exp_pos _) (sqrt_pos.mpr hs)
      refine le_of_mul_le_mul_left ?_ hpos_es
      linarith [show (exp (-s / 4) * sqrt s) * ((PM - Pm) * (sqrt (1 + s ^ 2 / 24) * 2)) =
        (PM - Pm) * (exp (-s / 4) * sqrt s * sqrt (1 + s ^ 2 / 24) * 2) by ring]
    have hclear : (PM - Pm) * (sqrt (1 + s ^ 2 / 24) * 2 * gapT4 s) ≤
        a₁ * sqrt s * gapFactor s := by
      have hmul := mul_le_mul_of_nonneg_right hcancel hT4_pos.le
      have hrhs : (gapT4 s)⁻¹ * a₁ * sqrt s * gapFactor s * gapT4 s =
          a₁ * sqrt s * gapFactor s := by field_simp [hT4_pos.ne']
      linarith [show (PM - Pm) * (sqrt (1 + s ^ 2 / 24) * 2) * gapT4 s =
        (PM - Pm) * (sqrt (1 + s ^ 2 / 24) * 2 * gapT4 s) by ring]
    have hsq := pow_le_pow_left₀
      (mul_nonneg hdiff_nonneg (mul_nonneg (mul_nonneg (sqrt_nonneg _) (by norm_num)) hT4_pos.le))
      hclear 2
    have hlhs_sq : ((PM - Pm) * (sqrt (1 + s ^ 2 / 24) * 2 * gapT4 s)) ^ 2 =
        (PM - Pm) ^ 2 * (4 * (1 + s ^ 2 / 24) * (gapT4 s) ^ 2) := by
      rw [mul_pow, mul_pow, mul_pow, sq_sqrt h1s_rad.le]; ring
    have hrhs_sq : (a₁ * sqrt s * gapFactor s) ^ 2 = a₁ ^ 2 * s * (gapFactor s) ^ 2 := by
      rw [mul_pow, mul_pow, sq_sqrt hs.le]
    rw [hlhs_sq, hrhs_sq] at hsq
    have hpoly := poly_gap_pos_ge_one hs1.le
    have hden_pos : 0 < 4 * (1 + s ^ 2 / 24) * (gapT4 s) ^ 2 :=
      mul_pos (mul_pos (by norm_num) h1s_rad) (pow_pos hT4_pos 2)
    have hlt_sq : (PM - Pm) ^ 2 < (0.06 : ℝ) ^ 2 := by
      refine lt_of_mul_lt_mul_right ?_ hden_pos.le
      calc (PM - Pm) ^ 2 * (4 * (1 + s ^ 2 / 24) * (gapT4 s) ^ 2)
          ≤ a₁ ^ 2 * s * (gapFactor s) ^ 2 := hsq
        _ < (6 / 100 : ℝ) ^ 2 * 4 * (1 + s ^ 2 / 24) * (gapT4 s) ^ 2 := hpoly
        _ = (0.06 : ℝ) ^ 2 * (4 * (1 + s ^ 2 / 24) * (gapT4 s) ^ 2) := by norm_num; ring
    have habs := sq_lt_sq.mp hlt_sq
    rwa [abs_of_nonneg hdiff_nonneg, abs_of_nonneg (by norm_num)] at habs

/-- Global leading-order width bound $P_M(t) - P_m(t) < 0.06$ for all $t \in \mathbb{R}$
(`gauss.tex` lines 130, 142). -/
theorem upperBoundPM_sub_lowerBoundPm_lt_pointZeroSix (t : ℝ) :
    upperBoundPM t - lowerBoundPm t < 0.06 := by
  by_cases ht : t = 0
  · rw [ht, upperBoundPM_zero_sub_lowerBoundPm_zero]; norm_num
  rw [upperBoundPM_def, lowerBoundPm_def,
    show -(2 / π) * t ^ 2 = -(4 / π) * (t ^ 2 / 2) by ring,
    show -t ^ 2 / 2 = -(t ^ 2 / 2) by ring]
  exact sqrt_gap_lt_pointZeroSix (by positivity : 0 < t ^ 2 / 2)

private lemma benchmarkT0_lowerBoundPm_bounds :
    (0.658730 : ℝ) < lowerBoundPm benchmarkT0 ∧ lowerBoundPm benchmarkT0 < 0.658732 := by
  have hu : (0 : ℝ) < benchmarkT0 ^ 2 / 2 := by rw [benchmarkT0_def]; norm_num
  have hlo := expNegTaylorPoly_even_lt_exp_neg 4 hu
  have hhi := exp_neg_lt_expNegTaylorPoly_odd 4 hu
  have hlo_val : (0.56607337 : ℝ) < expNegTaylorPoly (2 * 4) (benchmarkT0 ^ 2 / 2) := by
    rw [benchmarkT0_def]
    simp only [expNegTaylorPoly_def, show 2 * 4 = 8 by norm_num, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have hhi_val : expNegTaylorPoly (2 * 4 + 1) (benchmarkT0 ^ 2 / 2) < 0.56607366 := by
    rw [benchmarkT0_def]
    simp only [expNegTaylorPoly_def, show 2 * 4 + 1 = 9 by norm_num, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have hrad_lo : (0.658730 : ℝ) ^ 2 < 1 - exp (-benchmarkT0 ^ 2 / 2) := by
    rw [neg_div]; linarith
  have hrad_hi : 1 - exp (-benchmarkT0 ^ 2 / 2) < (0.658732 : ℝ) ^ 2 := by
    rw [neg_div]; linarith
  rw [lowerBoundPm_def]
  exact ⟨lt_sqrt_of_sq_lt hrad_lo, (sqrt_lt' (by norm_num)).mpr hrad_hi⟩

private lemma benchmarkT0_upperBoundPM_bounds :
    (0.717940 : ℝ) < upperBoundPM benchmarkT0 ∧ upperBoundPM benchmarkT0 < 0.717942 := by
  have hu_lo : (0.724512 : ℝ) < (2 / π) * benchmarkT0 ^ 2 := by
    rw [benchmarkT0_def]
    calc (0.724512 : ℝ) < (2 / 3.141593) * 1.0668 ^ 2 := by norm_num
      _ < (2 / π) * 1.0668 ^ 2 := by gcongr; exact pi_lt_d6
  have hu_hi : (2 / π) * benchmarkT0 ^ 2 < 0.724514 := by
    rw [benchmarkT0_def]
    calc (2 / π) * (1.0668 : ℝ) ^ 2 < (2 / 3.141592) * 1.0668 ^ 2 := by gcongr; exact pi_gt_d6
      _ < 0.724514 := by norm_num
  have hexp_lo : expNegTaylorPoly (2 * 5) 0.724514 < exp (-(2 / π) * benchmarkT0 ^ 2) := by
    have h1 := expNegTaylorPoly_even_lt_exp_neg 5 (by norm_num : (0 : ℝ) < 0.724514)
    have h2 : exp (-0.724514) < exp (-(2 / π) * benchmarkT0 ^ 2) :=
      exp_lt_exp.mpr (by linarith)
    exact h1.trans h2
  have hexp_hi : exp (-(2 / π) * benchmarkT0 ^ 2) < expNegTaylorPoly (2 * 5 + 1) 0.724512 := by
    have h1 : exp (-(2 / π) * benchmarkT0 ^ 2) < exp (-0.724512) :=
      exp_lt_exp.mpr (by linarith)
    have h2 := exp_neg_lt_expNegTaylorPoly_odd 5 (by norm_num : (0 : ℝ) < 0.724512)
    exact h1.trans h2
  have hlo_val : (0.48455999 : ℝ) < expNegTaylorPoly (2 * 5) 0.724514 := by
    simp only [expNegTaylorPoly_def, show 2 * 5 = 10 by norm_num, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have hhi_val : expNegTaylorPoly (2 * 5 + 1) 0.724512 < 0.48456100 := by
    simp only [expNegTaylorPoly_def, show 2 * 5 + 1 = 11 by norm_num, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have hrad_lo : (0.717940 : ℝ) ^ 2 < 1 - exp (-(2 / π) * benchmarkT0 ^ 2) := by linarith
  have hrad_hi : 1 - exp (-(2 / π) * benchmarkT0 ^ 2) < (0.717942 : ℝ) ^ 2 := by linarith
  rw [upperBoundPM_def]
  exact ⟨lt_sqrt_of_sq_lt hrad_lo, (sqrt_lt' (by norm_num)).mpr hrad_hi⟩

/-- Certified lower bound $0.0592 < P_M(t_0) - P_m(t_0)$ at $t_0 = 1.0668$
(`gauss.tex` line 130). -/
theorem benchmarkT0_gap_gt_pointZeroFiveNineTwo :
    (0.0592 : ℝ) < upperBoundPM benchmarkT0 - lowerBoundPm benchmarkT0 := by
  linarith [benchmarkT0_lowerBoundPm_bounds.2, benchmarkT0_upperBoundPM_bounds.1]

/-- Certified upper bound $P_M(t_0) - P_m(t_0) < 0.0593$ at $t_0 = 1.0668$
(`gauss.tex` line 130). -/
theorem benchmarkT0_gap_lt_pointZeroFiveNineThree :
    upperBoundPM benchmarkT0 - lowerBoundPm benchmarkT0 < 0.0593 := by
  linarith [benchmarkT0_lowerBoundPm_bounds.1, benchmarkT0_upperBoundPM_bounds.2]

private lemma gaussProb_eq_two_mul_inv_sqrt_two_pi_mul_integral (t : ℝ) :
    gaussProb t = 2 * ((sqrt (2 * π))⁻¹ * ∫ u in (0 : ℝ)..t, exp (-u ^ 2 / 2)) := by
  rw [gaussProb_eq_two_mul_integral_zero]; congr 1
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun x _ ↦ stdNormalDensity_apply x

private lemma gaussProb_lt_of_taylor_odd (m : ℕ) {t : ℝ} (ht : 0 < t) :
    gaussProb t < 2 * (0.3989422805 : ℝ) * gaussianTailTaylorPoly (2 * m + 1) t := by
  rw [gaussProb_eq_two_mul_inv_sqrt_two_pi_mul_integral, mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ two_pos
  exact mul_lt_mul'' inv_sqrt_two_pi_lt (integral_lt_gaussianTailTaylorPoly_odd m ht)
    (by positivity) (intervalIntegral.integral_nonneg ht.le fun _ _ ↦ (exp_pos _).le)

private lemma lt_gaussProb_of_taylor_even (m : ℕ) {t : ℝ} (ht : 0 < t)
    (hpoly : 0 ≤ gaussianTailTaylorPoly (2 * m) t) :
    2 * (0.3989422804 : ℝ) * gaussianTailTaylorPoly (2 * m) t < gaussProb t := by
  rw [gaussProb_eq_two_mul_inv_sqrt_two_pi_mul_integral, mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ two_pos
  exact mul_lt_mul'' inv_sqrt_two_pi_gt (gaussianTailTaylorPoly_even_lt_integral m ht)
    (by norm_num) hpoly

/-- Counterexample showing the empirical claim $|P(t) - P_M(t)| < 0.006$ fails at $t = 1.65$
(`gauss.tex` line 143). -/
theorem not_abs_gaussProb_sub_upperBoundPM_lt_pointZeroZeroSix :
    ¬ (|gaussProb 1.65 - upperBoundPM 1.65| < 0.006) := by
  have hp_tay := gaussProb_lt_of_taylor_odd 4 (by norm_num : (0 : ℝ) < 1.65)
  have hp_val : 2 * (0.3989422805 : ℝ) * gaussianTailTaylorPoly (2 * 4 + 1) 1.65 < 0.901060 := by
    simp only [gaussianTailTaylorPoly_def, show 2 * 4 + 1 = 9 by norm_num, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have hp : gaussProb 1.65 < 0.901060 := hp_tay.trans hp_val
  have hu : (1.73319 : ℝ) < (2 / π) * (1.65 : ℝ) ^ 2 := by
    calc (1.73319 : ℝ) < (2 / 3.141593) * 1.65 ^ 2 := by norm_num
      _ < (2 / π) * 1.65 ^ 2 := by gcongr; exact pi_lt_d6
  have hexp : exp (-(2 / π) * (1.65 : ℝ) ^ 2) < expNegTaylorPoly (2 * 4 + 1) 1.73319 := by
    have h1 : exp (-(2 / π) * (1.65 : ℝ) ^ 2) < exp (-1.73319) :=
      exp_lt_exp.mpr (by linarith)
    exact h1.trans (exp_neg_lt_expNegTaylorPoly_odd 4 (by norm_num))
  have htay : expNegTaylorPoly (2 * 4 + 1) 1.73319 < 0.177242 := by
    simp only [expNegTaylorPoly_def, show 2 * 4 + 1 = 9 by norm_num, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have hrad : (0.907060 : ℝ) ^ 2 < 1 - exp (-(2 / π) * (1.65 : ℝ) ^ 2) := by linarith
  have hPM : (0.907060 : ℝ) < upperBoundPM 1.65 := by
    rw [upperBoundPM_def]; exact lt_sqrt_of_sq_lt hrad
  intro h
  linarith [abs_lt.mp h]

/-! ### Section 3: Simple Extensions (`gauss.tex` lines 147–181) -/

/-- For $N = 1$, `gaussApprox 1 k t = gaussApprox1 (k 1) t` (`gauss.tex` Eq. (11), line 156). -/
theorem gaussApprox_one (k : ℕ → ℝ) (t : ℝ) : gaussApprox 1 k t = gaussApprox1 (k 1) t := by
  rw [gaussApprox_def, gaussApproxSq_def, gaussApprox1_def]; simp

/-- For $N = 2$, `gaussApprox 2 k t = gaussApprox2 (k 1) (k 2) t` (`gauss.tex` Eq. (12)). -/
theorem gaussApprox_two (k : ℕ → ℝ) (t : ℝ) : gaussApprox 2 k t = gaussApprox2 (k 1) (k 2) t := by
  rw [gaussApprox_def, gaussApproxSq_def, gaussApprox2_def]
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_pair (by decide)]; norm_num

/-- For $N = 3$, `gaussApprox 3 k t = gaussApprox3 (k 1) (k 2) (k 3) t` (`gauss.tex` Eq. (13)). -/
theorem gaussApprox_three (k : ℕ → ℝ) (t : ℝ) :
    gaussApprox 3 k t = gaussApprox3 (k 1) (k 2) (k 3) t := by
  rw [gaussApprox_def, gaussApproxSq_def, gaussApprox3_def]
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide), ← add_assoc]; norm_num

/-- Lower bound $P_m(t) \le P(k_1, \dots, k_N, t)$ when $1 \le k_n$ (`gauss.tex` lines 175–177). -/
theorem lowerBoundPm_le_gaussApprox {N : ℕ} (hN : 0 < N) {k : ℕ → ℝ}
    (hk : ∀ n ∈ Finset.Icc 1 N, 1 ≤ k n) (t : ℝ) : lowerBoundPm t ≤ gaussApprox N k t := by
  rw [lowerBoundPm_def, gaussApprox_def, gaussApproxSq_def]; refine sqrt_le_sqrt ?_
  have hsum : ∑ n ∈ Finset.Icc 1 N, exp (-(k n) ^ 2 * t ^ 2 / 2) ≤
      ∑ _n ∈ Finset.Icc 1 N, exp (-t ^ 2 / 2) := by
    refine Finset.sum_le_sum fun n hn ↦ exp_le_exp.mpr ?_
    have hkn : 1 ^ 2 ≤ (k n) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_one, abs_of_nonneg (zero_le_one.trans (hk n hn))]; exact hk n hn)
    nlinarith [sq_nonneg t]
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul] at hmul; linarith

/-- Upper bound $P(k_1, \dots, k_N, t) \le I(\sqrt{2}\,t)$ when $0 \le k_n \le \sqrt{2}$. -/
theorem gaussApprox_le_diskIntegral_sqrt_two {N : ℕ} (hN : 0 < N) {k : ℕ → ℝ}
    (hk0 : ∀ n ∈ Finset.Icc 1 N, 0 ≤ k n) (hk : ∀ n ∈ Finset.Icc 1 N, k n ≤ Real.sqrt 2)
    (t : ℝ) : gaussApprox N k t ≤ diskIntegral (Real.sqrt 2 * t) := by
  rw [gaussApprox_def, gaussApproxSq_def, diskIntegral_def]; refine sqrt_le_sqrt ?_
  have hsum : ∑ _n ∈ Finset.Icc 1 N, exp (-(sqrt 2 * t) ^ 2 / 2) ≤
      ∑ n ∈ Finset.Icc 1 N, exp (-(k n) ^ 2 * t ^ 2 / 2) := by
    refine Finset.sum_le_sum fun n hn ↦ exp_le_exp.mpr ?_
    have hkn : (k n) ^ 2 ≤ (sqrt 2) ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_nonneg (hk0 n hn), abs_of_nonneg (sqrt_nonneg 2)]; exact hk n hn)
    rw [mul_pow]; nlinarith [sq_nonneg t]
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul] at hmul; linarith

/-- The 1-exponential parameter $k_1 = 1.116$ lies in $(1, \sqrt{4/\pi})$ (`gauss.tex` Eq. (11)). -/
theorem section3_param_one_mem_Ioo : (1.116 : ℝ) ∈ Set.Ioo 1 (Real.sqrt (4 / Real.pi)) := by
  refine ⟨by norm_num, ?_⟩; rw [lt_sqrt (by norm_num), lt_div_iff₀ pi_pos]
  calc (1.116 : ℝ) ^ 2 * π < (1.116 : ℝ) ^ 2 * 3.1416 := by gcongr; exact pi_lt_d4
    _ < 4 := by norm_num

/-- The 2-exponential parameters $(1.01, 1.23345)$ lie in $(1, \sqrt{2})$ (`gauss.tex` Eq. (12)). -/
theorem section3_params_two_mem_Ioo :
    (1.01 : ℝ) ∈ Set.Ioo 1 (Real.sqrt 2) ∧ (1.23345 : ℝ) ∈ Set.Ioo 1 (Real.sqrt 2) := by
  refine ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩⟩ <;> · rw [lt_sqrt (by norm_num)]; norm_num

/-- The 3-exponential parameters $(1.02335, 1.05674, 1.28633)$ lie in $(1, \sqrt{2})$ (Eq. (13)). -/
theorem section3_params_three_mem_Ioo : (1.02335 : ℝ) ∈ Set.Ioo 1 (Real.sqrt 2) ∧
      (1.05674 : ℝ) ∈ Set.Ioo 1 (Real.sqrt 2) ∧ (1.28633 : ℝ) ∈ Set.Ioo 1 (Real.sqrt 2) := by
  refine ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩⟩ <;>
  · rw [lt_sqrt (by norm_num)]; norm_num

/-- Counterexample showing the empirical bound in Eq. (11) fails at $t = 0.6$ (`gauss.tex`
line 156). -/
theorem not_abs_gaussProb_sub_gaussApprox1_lt_pointZeroZeroThreeThree :
    ¬ (|gaussProb 0.6 - gaussApprox1 1.116 0.6| < 0.0033) := by
  have hpoly_nonneg : 0 ≤ gaussianTailTaylorPoly (2 * 3) 0.6 := by
    simp only [gaussianTailTaylorPoly_def, show 2 * 3 = 6 by norm_num, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have hp_tay := lt_gaussProb_of_taylor_even 3 (by norm_num : (0 : ℝ) < 0.6) hpoly_nonneg
  have hp_val : (0.451493 : ℝ) < 2 * 0.3989422804 * gaussianTailTaylorPoly (2 * 3) 0.6 := by
    simp only [gaussianTailTaylorPoly_def, show 2 * 3 = 6 by norm_num, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have hp : (0.451493 : ℝ) < gaussProb 0.6 := hp_val.trans hp_tay
  have hexp : expNegTaylorPoly (2 * 3) ((1.116 : ℝ) ^ 2 * 0.6 ^ 2 / 2) <
      exp (-(1.116 : ℝ) ^ 2 * 0.6 ^ 2 / 2) := by
    rw [show -(1.116 : ℝ) ^ 2 * 0.6 ^ 2 / 2 = -((1.116 : ℝ) ^ 2 * 0.6 ^ 2 / 2) by ring]
    exact expNegTaylorPoly_even_lt_exp_neg 3 (by norm_num)
  have htay : (0.799169 : ℝ) < expNegTaylorPoly (2 * 3) ((1.116 : ℝ) ^ 2 * 0.6 ^ 2 / 2) := by
    simp only [expNegTaylorPoly_def, show 2 * 3 = 6 by norm_num, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have ha1 : gaussApprox1 1.116 0.6 < 0.448150 := by
    rw [gaussApprox1_def]
    exact (sqrt_lt' (by norm_num)).mpr (by linarith)
  intro h
  linarith [abs_lt.mp h]

/-- Counterexample showing the empirical bound in Eq. (13) fails at $t = 0.42$ (`gauss.tex`
lines 167–168). -/
theorem not_abs_gaussProb_sub_gaussApprox3_lt_pointZeroZeroZeroThree :
    ¬ (|gaussProb 0.42 - gaussApprox3 1.02335 1.05674 1.28633 0.42| < 0.00003) := by
  have hpoly_nonneg : 0 ≤ gaussianTailTaylorPoly (2 * 3) 0.42 := by
    simp only [gaussianTailTaylorPoly_def, show 2 * 3 = 6 by norm_num, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have hp_tay := lt_gaussProb_of_taylor_even 3 (by norm_num : (0 : ℝ) < 0.42) hpoly_nonneg
  have hp_val : (0.3255145 : ℝ) <
      2 * 0.3989422804 * gaussianTailTaylorPoly (2 * 3) 0.42 := by
    simp only [gaussianTailTaylorPoly_def, show 2 * 3 = 6 by norm_num, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have hp : (0.3255145 : ℝ) < gaussProb 0.42 := hp_val.trans hp_tay
  have he1 : expNegTaylorPoly (2 * 3) ((1.02335 : ℝ) ^ 2 * 0.42 ^ 2 / 2) <
      exp (-(1.02335 : ℝ) ^ 2 * 0.42 ^ 2 / 2) := by
    rw [show -(1.02335 : ℝ) ^ 2 * 0.42 ^ 2 / 2 = -((1.02335 : ℝ) ^ 2 * 0.42 ^ 2 / 2) by ring]
    exact expNegTaylorPoly_even_lt_exp_neg 3 (by norm_num)
  have he2 : expNegTaylorPoly (2 * 3) ((1.05674 : ℝ) ^ 2 * 0.42 ^ 2 / 2) <
      exp (-(1.05674 : ℝ) ^ 2 * 0.42 ^ 2 / 2) := by
    rw [show -(1.05674 : ℝ) ^ 2 * 0.42 ^ 2 / 2 = -((1.05674 : ℝ) ^ 2 * 0.42 ^ 2 / 2) by ring]
    exact expNegTaylorPoly_even_lt_exp_neg 3 (by norm_num)
  have he3 : expNegTaylorPoly (2 * 3) ((1.28633 : ℝ) ^ 2 * 0.42 ^ 2 / 2) <
      exp (-(1.28633 : ℝ) ^ 2 * 0.42 ^ 2 / 2) := by
    rw [show -(1.28633 : ℝ) ^ 2 * 0.42 ^ 2 / 2 = -((1.28633 : ℝ) ^ 2 * 0.42 ^ 2 / 2) by ring]
    exact expNegTaylorPoly_even_lt_exp_neg 3 (by norm_num)
  have htay : 1 - (1 / 3 : ℝ) *
      (expNegTaylorPoly (2 * 3) ((1.02335 : ℝ) ^ 2 * 0.42 ^ 2 / 2) +
       expNegTaylorPoly (2 * 3) ((1.05674 : ℝ) ^ 2 * 0.42 ^ 2 / 2) +
       expNegTaylorPoly (2 * 3) ((1.28633 : ℝ) ^ 2 * 0.42 ^ 2 / 2)) < (0.3254835 : ℝ) ^ 2 := by
    simp only [expNegTaylorPoly_def, show 2 * 3 = 6 by norm_num, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have ha3 : gaussApprox3 1.02335 1.05674 1.28633 0.42 < 0.3254835 := by
    rw [gaussApprox3_def]
    exact (sqrt_lt' (by norm_num)).mpr (by linarith)
  intro h
  linarith [abs_lt.mp h]

end Papers.arxiv_2202_12394
