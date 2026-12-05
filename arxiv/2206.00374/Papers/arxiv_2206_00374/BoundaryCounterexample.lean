module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo R. Ferreira, "A note on forward
   iteration of inner functions", arXiv:2206.00374 (v1), https://arxiv.org/abs/2206.00374, DOI:
   https://doi.org/10.1112/blms.12779. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00374.LindenDivergence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Counterexample Disproving the Boundary-Divergence Claim of Ferreira's Example

Compiling counterexample disproving everywhere boundary divergence on `𝕋` for `\label{thm:ex}` in
G. R. Ferreira, *A note on forward iteration of inner functions* (`arXiv:2206.00374v1`). Re-exports
via `public import Papers.arxiv_2206_00374.LindenDivergence` all canonical definitions
(`Papers.arxiv_2206_00374.forwardComp`, `Papers.arxiv_2206_00374.ferreiraAngle`,
`Papers.arxiv_2206_00374.ferreiraZero`, `Papers.arxiv_2206_00374.ferreiraStepMap`), interior
convergence (`Papers.arxiv_2206_00374.tendstoLocallyUniformlyOn_ferreira_forwardComp`), and
Linden's repaired multiplicative theorem.

## Main declarations

- `Papers.arxiv_2206_00374.exists_counterexample_ferreira_thm_ex`: there exist `r : ℕ → ℝ` in
  `(0, 1)` with `∑ (1 - r_n) < ∞` and `∑ (1 - r_n) log (1 / (1 - r_n)) = ∞`, a holomorphic limit
  `B` of `forwardComp (ferreiraStepMap r)` on `ball (0 : ℂ) 1`, and `L : ℂ` with `‖L‖ = 1` such
  that both `forwardComp (ferreiraStepMap r) n 1 → L` and `lim_{ρ → 1⁻} B(ρ) = L`.

## Source correspondence

- `main.tex` (`\label{thm:ex}`, lines 131–139, 281–288): interior
  convergence `Papers.arxiv_2206_00374.tendstoLocallyUniformlyOn_ferreira_forwardComp` and
  boundary-divergence counterexample
  `Papers.arxiv_2206_00374.exists_counterexample_ferreira_thm_ex`.

## Formalization Notes

Item `\label{thm:ex}` (`main.tex`, lines 131–139) omits monotonicity
of `(r_n)` and conflates forward compositions `B_n = b_n ∘ ⋯ ∘ b_1` with multiplicative Blaschke
products; `Papers.arxiv_2206_00374.exists_counterexample_ferreira_thm_ex` satisfies every stated
hypothesis while both `B_n(1)` and `lim_{ρ → 1⁻} B(ρ)` converge to a common unimodular limit `L`.
-/

@[expose] public section

open Complex Set Metric Filter
open scoped ComplexConjugate Topology

namespace Papers.arxiv_2206_00374

section PhaseBAndLapConstruction
private lemma norm_exp_I_sub_one_le_two_pi_sub (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |2 * Real.pi - t| := by
  rw [show Complex.exp ((t : ℂ) * Complex.I) =
      Complex.exp (Complex.I * ((-(2 * Real.pi - t) : ℝ) : ℂ)) by
    rw [mul_comm Complex.I _, show ((-(2 * Real.pi - t) : ℝ) : ℂ) * Complex.I =
        (t : ℂ) * Complex.I - (2 * Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq
    ((Real.norm_eq_abs _).trans (abs_neg _))
private lemma norm_exp_I_sub_exp_eq (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ =
      ‖Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1‖ := by
  have hmul : Complex.exp ((b : ℂ) * Complex.I) *
      (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) =
      Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1; rw [show (b : ℂ) * Complex.I + ((a - b : ℝ) : ℂ) * Complex.I = (a : ℂ) * Complex.I by
      push_cast; ring]
  rw [← hmul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
private lemma norm_exp_I_sub_one_ge_of_mem {h α : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 4)
    (hα1 : 2 * h ≤ α) (hα2 : α ≤ 2 * Real.pi - 1 / 2) :
    h ≤ ‖Complex.exp ((α : ℂ) * Complex.I) - 1‖ := by
  rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos two_pos]
  have hpi := Real.pi_gt_three
  rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
  by_cases hmid : α / 2 ≤ Real.pi / 2
  · have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hmid (by linarith : h ≤ α / 2)
    have h2 := Real.sin_gt_sub_cube hh0; nlinarith [sq_nonneg h]
  · push Not at hmid; rw [← Real.sin_pi_sub (α / 2)]
    have h2 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith)
      (by linarith : 1 / 4 ≤ Real.pi - α / 2)
    have h3 := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 4); linarith
private lemma norm_exp_I_sub_one_add_I_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ‖Complex.exp ((u : ℂ) * Complex.I) - (1 + (u : ℂ) * Complex.I)‖ ≤ u ^ 2 := by
  have hcos : |Real.cos u - 1| ≤ u ^ 2 / 2 := by
    have heq : Real.cos u - 1 = -2 * Real.sin (u / 2) ^ 2 := by
      have h := Real.cos_two_mul' (u / 2); rw [show 2 * (u / 2) = u by ring] at h
      nlinarith [Real.sin_sq_add_cos_sq (u / 2)]
    rw [heq, abs_mul, abs_neg, abs_of_pos two_pos, abs_pow]
    have hs : |Real.sin (u / 2)| ≤ u / 2 :=
      (Real.abs_sin_le_abs).trans_eq (abs_of_nonneg (by linarith))
    nlinarith [abs_nonneg (Real.sin (u / 2))]
  have hsin : |Real.sin u - u| ≤ u ^ 2 / 2 := by
    have hge : u - u ^ 3 / 6 ≤ Real.sin u :=
      (eq_or_lt_of_le hu0).elim (fun h ↦ by simp [← h]) (fun h ↦ (Real.sin_gt_sub_cube h).le)
    rw [abs_le]; constructor <;> nlinarith [Real.sin_le hu0]
  have hdecomp : Complex.exp ((u : ℂ) * Complex.I) - (1 + (u : ℂ) * Complex.I) =
      ((Real.cos u - 1 : ℝ) : ℂ) + ((Real.sin u - u : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, add_zero, Complex.exp_ofReal_mul_I_re]
    · simp only [Complex.sub_im, Complex.add_im, Complex.one_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        add_zero, zero_add, Complex.exp_ofReal_mul_I_im]
  rw [hdecomp]
  exact (norm_add_le _ _).trans (by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]; linarith)
private lemma stepMap_rot {r : ℝ} (hr : 0 < r) (θ : ℝ) (z : ℂ) :
    let a := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let w := Complex.exp (-(θ : ℂ) * Complex.I) * z
    Complex.exp (-(θ : ℂ) * Complex.I) * (z * normalizedBlaschkeFactor a z) =
      w * (((r : ℂ) - w) / (1 - (r : ℂ) * w)) := by
  intro a w
  have ha_norm : ‖a‖ = r := by
    rw [show a = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) from rfl, norm_mul,
      Complex.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have ha0 : a ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  have hconj_exp : starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) =
      Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring_nf
  have hprod : Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [normalizedBlaschkeFactor_def, ite_eq_right ha0, ha_norm,
    show starRingEnd ℂ a = (r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) by
      simp [a, map_mul, Complex.conj_ofReal, hconj_exp],
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr.ne'),
    show 1 - (r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) * z = 1 - (r : ℂ) * w by dsimp [w]; ring]
  have hnum : Complex.exp (-(θ : ℂ) * Complex.I) * (a - z) = (r : ℂ) - w := by
    calc Complex.exp (-(θ : ℂ) * Complex.I) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - z)
        = (r : ℂ) * (Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I)) -
            Complex.exp (-(θ : ℂ) * Complex.I) * z := by ring
      _ = (r : ℂ) - w := by rw [hprod, mul_one]
  calc Complex.exp (-(θ : ℂ) * Complex.I) *
        (z * (Complex.exp (-(θ : ℂ) * Complex.I) * ((a - z) / (1 - (r : ℂ) * w))))
      = w * ((Complex.exp (-(θ : ℂ) * Complex.I) * (a - z)) / (1 - (r : ℂ) * w)) := by
        dsimp [w]; ring
    _ = w * (((r : ℂ) - w) / (1 - (r : ℂ) * w)) := by rw [hnum]
private lemma exp_ge_cube_div_six {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h; linarith
private lemma exp_neg_mul_le_six_div_sq {L : ℝ} (hL : 100 ≤ L) :
    Real.exp (-L) * L ≤ 6 / L ^ 2 := by
  have hδ : Real.exp (-L) ≤ 6 / L ^ 3 := by
    have := exp_ge_cube_div_six (by linarith : (0 : ℝ) ≤ L)
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos L) (by positivity)]
    nlinarith [sq_nonneg L]
  exact (mul_le_mul_of_nonneg_right hδ (by linarith)).trans_eq
    (by field_simp [show L ≠ 0 by linarith])
private lemma phaseB_im_bound {L δ h : ℝ} (hL : 100 ≤ L) (hδ_pos : 0 < δ)
    (hh_eq : h = δ * L) (hh_le : h ≤ 6 / L ^ 2) {w : ℂ} (hw_ball : w ∈ closedBall (0 : ℂ) 1)
    (hre : |(w - 1).re| ≤ (14 / 100 : ℝ) * h) (him_lo : (8 / 10 : ℝ) * h ≤ (w - 1).im)
    (him_hi : (w - 1).im ≤ (12 / 10 : ℝ) * h) (hnorm_hi : ‖w - 1‖ ≤ (14 / 10 : ℝ) * h) :
    (w * ((((1 - δ : ℝ) : ℂ) - w) / (1 - ((1 - δ : ℝ) : ℂ) * w))).im ≤ -1 / (2 * L) := by
  have hh_pos : 0 < h := by rw [hh_eq]; positivity
  have hh_small : h ≤ 1 / 1000 :=
    hh_le.trans ((div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by nlinarith : (10000 : ℝ) ≤ L ^ 2)).trans (by norm_num))
  have hδ_le_h : δ ≤ (1 / 100 : ℝ) * h := by nlinarith
  have hr_ge : (999 / 1000 : ℝ) ≤ 1 - δ := by linarith
  have hr_lt : 1 - δ < 1 := by linarith
  set ε : ℂ := w - 1
  set D : ℂ := 1 - ((1 - δ : ℝ) : ℂ) * w
  set N : ℂ := -(δ : ℂ) * w * (1 + w)
  have hD_ne : D ≠ 0 := by
    have h := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_closedBall_zero_iff.mp hw_ball)
      (by rw [Complex.norm_of_nonneg (by linarith)]; exact hr_lt : ‖((1 - δ : ℝ) : ℂ)‖ < 1)
    simpa [D, Complex.conj_ofReal] using h
  have hw'_sub : w * ((((1 - δ : ℝ) : ℂ) - w) / D) - w = N / D := by
    rw [← mul_div_assoc, div_sub' hD_ne]; congr 1; dsimp [N, D]; push_cast; ring
  have hD_eq : D = (δ : ℂ) - ((1 - δ : ℝ) : ℂ) * ε := by dsimp [D, ε]; push_cast; ring
  have hDre_abs : |D.re| ≤ (16 / 100 : ℝ) * h := by
    rw [show D.re = δ - (1 - δ) * ε.re by rw [hD_eq]; simp]
    have h1 := abs_sub δ ((1 - δ) * ε.re)
    rw [abs_of_pos hδ_pos, abs_mul, abs_of_pos (by linarith : 0 < 1 - δ)] at h1
    have h2 : (1 - δ) * |ε.re| ≤ 1 * ((14 / 100 : ℝ) * h) :=
      mul_le_mul hr_lt.le hre (abs_nonneg _) zero_le_one
    linarith
  have hDim_eq : D.im = -(1 - δ) * ε.im := by
    rw [hD_eq, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im]; ring
  have hDim_lo : -(12 / 10 : ℝ) * h ≤ D.im := by
    rw [hDim_eq]
    have h1 : (1 - δ) * ε.im ≤ 1 * ((12 / 10 : ℝ) * h) :=
      mul_le_mul hr_lt.le him_hi (by linarith) zero_le_one
    linarith
  have hDim_hi : D.im ≤ -(79 / 100 : ℝ) * h := by
    rw [hDim_eq]
    have h1 : (999 / 1000 : ℝ) * ((8 / 10 : ℝ) * h) ≤ (1 - δ) * ε.im :=
      mul_le_mul hr_ge him_lo (by linarith) (by linarith)
    linarith
  have hD_sq_le : Complex.normSq D ≤ (15 / 10 : ℝ) * h ^ 2 := by
    rw [Complex.normSq_apply]
    have hre2 : D.re * D.re ≤ ((16 / 100 : ℝ) * h) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hDre_abs 2; rwa [sq_abs, sq] at this
    have him2 : D.im * D.im ≤ ((12 / 10 : ℝ) * h) ^ 2 := by nlinarith
    nlinarith
  have hQ : w * (1 + w) = 2 + (3 * ε + ε ^ 2) := by dsimp [ε]; ring
  have hrem : ‖3 * ε + ε ^ 2‖ ≤ 1 / 100 := by
    have hε_sm : ‖ε‖ ≤ (14 / 10 : ℝ) * (1 / 1000) := hnorm_hi.trans (by linarith)
    exact (norm_add_le _ _).trans (by rw [norm_mul, norm_pow]; norm_num; nlinarith [norm_nonneg ε])
  have hQ_re : (199 / 100 : ℝ) ≤ (w * (1 + w)).re := by
    rw [show (w * (1 + w)).re = 2 + (3 * ε + ε ^ 2).re by rw [hQ]; simp]
    linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans hrem)).1]
  have hQ_im : |(w * (1 + w)).im| ≤ 1 / 100 := by
    rw [show (w * (1 + w)).im = (3 * ε + ε ^ 2).im by rw [hQ]; simp]
    exact (Complex.abs_im_le_norm _).trans hrem
  have hN_eq : N = -(δ : ℂ) * (w * (1 + w)) := by dsimp [N]; ring
  have hNre : N.re ≤ -(199 / 100 : ℝ) * δ := by
    have h1 : N.re = -δ * (w * (1 + w)).re := by
      rw [hN_eq, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
        Complex.ofReal_im]; ring
    rw [h1]; linarith [mul_le_mul_of_nonneg_left hQ_re hδ_pos.le]
  have hNim : |N.im| ≤ (1 / 100 : ℝ) * δ := by
    have h1 : N.im = -δ * (w * (1 + w)).im := by
      rw [hN_eq, Complex.mul_im, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
        Complex.ofReal_im]; ring
    rw [h1, abs_mul, abs_neg, abs_of_pos hδ_pos]
    exact (mul_le_mul_of_nonneg_left hQ_im hδ_pos.le).trans_eq (by ring)
  have hnum_le : N.im * D.re - N.re * D.im ≤ -(15 / 10 : ℝ) * δ * h := by
    have hprod : |N.im * D.re| ≤ ((1 / 100 : ℝ) * δ) * ((16 / 100 : ℝ) * h) := by
      rw [abs_mul]; exact mul_le_mul hNim hDre_abs (abs_nonneg _) (by positivity)
    have h1 := (abs_le.mp hprod).2
    have h2 : (199 / 100 : ℝ) * δ * ((79 / 100 : ℝ) * h) ≤ (-N.re) * (-D.im) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    have h3 : (-N.re) * (-D.im) = N.re * D.im := by ring
    have h4 : ((1 / 100 : ℝ) * δ) * ((16 / 100 : ℝ) * h) = (16 / 10000 : ℝ) * (δ * h) := by ring
    have h5 : (199 / 100 : ℝ) * δ * ((79 / 100 : ℝ) * h) = (15721 / 10000 : ℝ) * (δ * h) := by ring
    have hδh : 0 ≤ δ * h := mul_nonneg hδ_pos.le hh_pos.le
    linarith
  have hdiff_im : (N / D).im ≤ -1 / L := by
    rw [Complex.div_im, show N.im * D.re / Complex.normSq D - N.re * D.im / Complex.normSq D =
      (N.im * D.re - N.re * D.im) / Complex.normSq D by ring,
      div_le_iff₀ (Complex.normSq_pos.mpr hD_ne)]
    have h2 := mul_le_mul_of_nonpos_left hD_sq_le
      (by rw [neg_div]; exact neg_nonpos.mpr (by positivity) : -1 / L ≤ 0)
    have h3 : (-1 / L) * ((15 / 10 : ℝ) * h ^ 2) = -(15 / 10 : ℝ) * δ * h := by
      rw [hh_eq]; field_simp [show L ≠ 0 by linarith]
    linarith
  have hw_im : w.im ≤ 1 / (2 * L) := by
    have h1 : w.im = ε.im := by simp [ε]
    have h2 : (12 / 10 : ℝ) * (6 / L ^ 2) ≤ 1 / (2 * L) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  have hrew : (w * ((((1 - δ : ℝ) : ℂ) - w) / D)).im = w.im + (N / D).im := by
    have := congr_arg Complex.im hw'_sub; rw [Complex.sub_im] at this; linarith
  have hhalf : (1 / (2 * L) : ℝ) + (-1 / L) = -1 / (2 * L) := by ring
  linarith
private lemma phaseB_step_bounds {L u : ℝ} (hL : 100 ≤ L)
    (hu1 : (95 / 100 : ℝ) * (Real.exp (-L) * L) ≤ u)
    (hu2 : u ≤ (105 / 100 : ℝ) * (Real.exp (-L) * L))
    {w : ℂ} (hw_ball : w ∈ closedBall (0 : ℂ) 1)
    (hw_close : ‖w - Complex.exp ((u : ℂ) * Complex.I)‖ ≤ (1 / 8 : ℝ) * (Real.exp (-L) * L)) :
    let δ := Real.exp (-L); let r := 1 - δ
    let w' := w * (((r : ℂ) - w) / (1 - (r : ℂ) * w))
    ‖w' - w‖ ≤ 8 / L ∧ w'.im ≤ -1 / (2 * L) := by
  intro δ r w'
  have hδ_pos : 0 < δ := Real.exp_pos (-L); set h := δ * L
  have hh_pos : 0 < h := mul_pos hδ_pos (by linarith)
  have hh_le : h ≤ 6 / L ^ 2 := exp_neg_mul_le_six_div_sq hL
  have hh_small : h ≤ 1 / 1000 :=
    hh_le.trans ((div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by nlinarith : (10000 : ℝ) ≤ L ^ 2)).trans (by norm_num))
  have hδ_le_h : δ ≤ (1 / 100 : ℝ) * h := by nlinarith
  have hr_ge : (1 / 2 : ℝ) ≤ r := by dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hexp_approx : ‖Complex.exp ((u : ℂ) * Complex.I) - (1 + (u : ℂ) * Complex.I)‖ ≤
      (1 / 100 : ℝ) * h :=
    (norm_exp_I_sub_one_add_I_le (by linarith) (by linarith)).trans (by
      have : u ^ 2 ≤ (105 / 100 * h) ^ 2 := by nlinarith
      nlinarith)
  set ε : ℂ := w - 1
  have hε_close : ‖ε - (u : ℂ) * Complex.I‖ ≤ (14 / 100 : ℝ) * h := by
    have htri := norm_add_le (w - Complex.exp ((u : ℂ) * Complex.I))
      (Complex.exp ((u : ℂ) * Complex.I) - (1 + (u : ℂ) * Complex.I))
    rw [show (w - Complex.exp ((u : ℂ) * Complex.I)) +
        (Complex.exp ((u : ℂ) * Complex.I) - (1 + (u : ℂ) * Complex.I)) =
        ε - (u : ℂ) * Complex.I by dsimp [ε]; ring] at htri; linarith
  have hε_re : |ε.re| ≤ (14 / 100 : ℝ) * h := by
    rw [show |ε.re| = |(ε - (u : ℂ) * Complex.I).re| by simp]
    exact (Complex.abs_re_le_norm _).trans hε_close
  have hε_im_diff : |ε.im - u| ≤ (14 / 100 : ℝ) * h := by
    rw [show |ε.im - u| = |(ε - (u : ℂ) * Complex.I).im| by simp]
    exact (Complex.abs_im_le_norm _).trans hε_close
  have hε_im_lo : (8 / 10 : ℝ) * h ≤ ε.im := by linarith [(abs_le.mp hε_im_diff).1]
  have hε_im_hi : ε.im ≤ (12 / 10 : ℝ) * h := by linarith [(abs_le.mp hε_im_diff).2]
  have hε_norm_lo : (8 / 10 : ℝ) * h ≤ ‖ε‖ :=
    hε_im_lo.trans ((le_abs_self _).trans (Complex.abs_im_le_norm ε))
  have hε_norm_hi : ‖ε‖ ≤ (14 / 10 : ℝ) * h := by
    have h1 := Complex.norm_le_abs_re_add_abs_im ε
    have h2 : |ε.im| = ε.im := abs_of_nonneg (by linarith); linarith
  have hbound1 : ‖w' - w‖ ≤ 8 / L := by
    have hw_ne1 : w ≠ Complex.exp (((0 : ℝ) : ℂ) * Complex.I) := fun heq ↦ by
      rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at heq
      have h0 : ‖ε‖ = 0 := by simp [ε, heq]
      linarith
    have hstep := norm_mul_normalizedBlaschkeFactor_sub_le_of_ne_exp (r := r) hr_ge hr_lt
      0 (mem_closedBall_zero_iff.mp hw_ball) hw_ne1
    have hw'_eq : w * normalizedBlaschkeFactor
        ((r : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) w = w' := by
      simpa [w'] using stepMap_rot (by linarith : 0 < r) 0 w
    rw [hw'_eq, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      show 1 - r = δ by dsimp [r]; ring] at hstep
    exact hstep.trans (by
      rw [div_le_div_iff₀ (by linarith : 0 < ‖w - 1‖) (by linarith : 0 < L)]
      change 4 * δ * L ≤ 8 * ‖ε‖; nlinarith)
  exact ⟨hbound1, phaseB_im_bound hL hδ_pos rfl hh_le hw_ball hε_re hε_im_lo hε_im_hi hε_norm_hi⟩
private lemma lipschitz_step {r : ℕ → ℝ} {n : ℕ} (hr : r n ∈ Set.Ioo (0 : ℝ) 1)
    {z w : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (hw : w ∈ closedBall (0 : ℂ) 1) :
    ‖ferreiraStepMap r n z - ferreiraStepMap r n w‖ ≤ (1 + 2 / (1 - r n)) * ‖z - w‖ := by
  set a := ferreiraZero r n; have ha_norm : ‖a‖ = r n := norm_ferreiraZero hr.1.le
  have ha0 := ferreiraZero_ne_zero hr.1; have ha_lt : ‖a‖ < 1 := ha_norm.symm ▸ hr.2
  have hz_le := mem_closedBall_zero_iff.mp hz; have hw_le := mem_closedBall_zero_iff.mp hw
  have hden_ge : ∀ x : ℂ, ‖x‖ ≤ 1 → 1 - r n ≤ ‖1 - starRingEnd ℂ a * x‖ := fun x hx ↦ by
    have htri := norm_sub_le (1 - starRingEnd ℂ a * x) (-(starRingEnd ℂ a * x))
    rw [show (1 - starRingEnd ℂ a * x) - (-(starRingEnd ℂ a * x)) = 1 by ring,
      norm_one, norm_neg, norm_mul, norm_conj, ha_norm] at htri; nlinarith [hr.1]
  have hdz0 := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz_le ha_lt
  have hdw0 := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw_le ha_lt
  have hbf_diff : ‖normalizedBlaschkeFactor a z - normalizedBlaschkeFactor a w‖ ≤
      (2 / (1 - r n)) * ‖z - w‖ := by
    have hid : normalizedBlaschkeFactor a z - normalizedBlaschkeFactor a w =
        (starRingEnd ℂ a / (‖a‖ : ℂ)) * ((((‖a‖ ^ 2 - 1 : ℝ) : ℂ) * (z - w)) /
          ((1 - starRingEnd ℂ a * z) * (1 - starRingEnd ℂ a * w))) := by
      rw [normalizedBlaschkeFactor_def, ite_eq_right ha0, normalizedBlaschkeFactor_def,
        ite_eq_right ha0, ← mul_sub, div_sub_div _ _ hdz0 hdw0]
      congr 2
      have hcm : a * starRingEnd ℂ a = (‖a‖ : ℂ) ^ 2 := by rw [mul_comm]; exact Complex.conj_mul' a
      push_cast; linear_combination (z - w) * hcm
    have hunit : ‖starRingEnd ℂ a / (‖a‖ : ℂ)‖ = 1 := by
      rw [norm_div, norm_conj, Complex.norm_of_nonneg (norm_nonneg a),
        div_self (norm_ne_zero_iff.mpr ha0)]
    rw [hid, norm_mul, hunit, one_mul, norm_div, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, ha_norm, abs_of_nonpos (by nlinarith [hr.1, hr.2] : r n ^ 2 - 1 ≤ 0)]
    have hden2 : (1 - r n) ^ 2 ≤ ‖1 - starRingEnd ℂ a * z‖ * ‖1 - starRingEnd ℂ a * w‖ := by
      rw [sq]
      exact mul_le_mul (hden_ge z hz_le) (hden_ge w hw_le) (sub_nonneg.mpr hr.2.le) (norm_nonneg _)
    calc -(r n ^ 2 - 1) * ‖z - w‖ / (‖1 - starRingEnd ℂ a * z‖ * ‖1 - starRingEnd ℂ a * w‖)
        ≤ (2 * (1 - r n) * ‖z - w‖) / (1 - r n) ^ 2 :=
          div_le_div₀ (by nlinarith [norm_nonneg (z - w), hr.2])
            (mul_le_mul_of_nonneg_right (by nlinarith [hr.1, hr.2]) (norm_nonneg _))
            (pow_pos (sub_pos.mpr hr.2) 2) hden2
      _ = (2 / (1 - r n)) * ‖z - w‖ := by field_simp [(sub_pos.mpr hr.2).ne']
  rw [show ferreiraStepMap r n z - ferreiraStepMap r n w =
      (z - w) * normalizedBlaschkeFactor a z +
        w * (normalizedBlaschkeFactor a z - normalizedBlaschkeFactor a w) by
    simp only [ferreiraStepMap_def]; ring]
  have hbf_le := norm_normalizedBlaschkeFactor_le_one_of_le ha_lt hz_le
  calc ‖(z - w) * normalizedBlaschkeFactor a z +
          w * (normalizedBlaschkeFactor a z - normalizedBlaschkeFactor a w)‖
      ≤ ‖z - w‖ * ‖normalizedBlaschkeFactor a z‖ +
          ‖w‖ * ‖normalizedBlaschkeFactor a z - normalizedBlaschkeFactor a w‖ :=
        (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
    _ ≤ ‖z - w‖ * 1 + 1 * ((2 / (1 - r n)) * ‖z - w‖) := by gcongr
    _ = (1 + 2 / (1 - r n)) * ‖z - w‖ := by ring
private noncomputable def lipConst (r : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∏ i ∈ Finset.range (N + 1), (1 + 2 / (1 - r i))
private lemma one_le_lipConst {r : ℕ → ℝ} {N : ℕ} (hr : ∀ i ≤ N, r i ∈ Set.Ioo (0 : ℝ) 1) :
    1 ≤ lipConst r N :=
  Finset.one_le_prod₀ fun i hi ↦ by
    have := div_pos two_pos (sub_pos.mpr (hr i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).2)
    linarith
private lemma lipConst_mono {r : ℕ → ℝ} {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    (hr : ∀ i ≤ N₂, r i ∈ Set.Ioo (0 : ℝ) 1) : lipConst r N₁ ≤ lipConst r N₂ :=
  Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.range_mono (Nat.succ_le_succ hN))
    (fun i hi ↦ by
      have hi2 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hN
      have := div_pos two_pos (sub_pos.mpr (hr i hi2).2); linarith)
    (fun i hi _ ↦ by
      have := div_pos two_pos (sub_pos.mpr (hr i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).2)
      linarith)
private lemma lipschitz_iter {r : ℕ → ℝ} (N : ℕ) (hr : ∀ i ≤ N, r i ∈ Set.Ioo (0 : ℝ) 1)
    {z w : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (hw : w ∈ closedBall (0 : ℂ) 1) :
    ‖forwardComp (ferreiraStepMap r) N z - forwardComp (ferreiraStepMap r) N w‖ ≤
      lipConst r N * ‖z - w‖ := by
  induction N with
  | zero => simpa [lipConst] using lipschitz_step (hr 0 le_rfl) hz hw
  | succ k ih =>
    have hrk : ∀ i ≤ k, r i ∈ Set.Ioo (0 : ℝ) 1 := fun i hi ↦ hr i (Nat.le_succ_of_le hi)
    rw [forwardComp_succ, forwardComp_succ]
    calc ‖ferreiraStepMap r (k + 1) (forwardComp (ferreiraStepMap r) k z) -
            ferreiraStepMap r (k + 1) (forwardComp (ferreiraStepMap r) k w)‖
        ≤ (1 + 2 / (1 - r (k + 1))) *
            ‖forwardComp (ferreiraStepMap r) k z - forwardComp (ferreiraStepMap r) k w‖ :=
          lipschitz_step (hr (k + 1) le_rfl)
            (mem_closedBall_zero_iff.mpr ((norm_forwardComp_ferreiraStepMap_le hrk
              (mem_closedBall_zero_iff.mp hz)).trans (mem_closedBall_zero_iff.mp hz)))
            (mem_closedBall_zero_iff.mpr ((norm_forwardComp_ferreiraStepMap_le hrk
              (mem_closedBall_zero_iff.mp hw)).trans (mem_closedBall_zero_iff.mp hw)))
      _ ≤ (1 + 2 / (1 - r (k + 1))) * (lipConst r k * ‖z - w‖) :=
          mul_le_mul_of_nonneg_left (ih hrk)
            (by have := div_pos two_pos (sub_pos.mpr (hr (k + 1) le_rfl).2); linarith)
      _ = lipConst r (k + 1) * ‖z - w‖ := by
          have hlc : lipConst r (k + 1) = lipConst r k * (1 + 2 / (1 - r (k + 1))) := by
            dsimp [lipConst]; rw [Finset.prod_range_succ]
          rw [hlc]; ring
private lemma ferreiraAngle_congr {r₁ r₂ : ℕ → ℝ} {N : ℕ} (h : ∀ i ≤ N, r₁ i = r₂ i) :
    ∀ n ≤ N, ferreiraAngle r₁ n = ferreiraAngle r₂ n := fun n hn ↦
  Finset.sum_congr rfl fun i hi ↦ by
    rw [h i ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hn)]
private lemma iter_congr {r₁ r₂ : ℕ → ℝ} {N : ℕ} (h : ∀ i ≤ N, r₁ i = r₂ i) :
    ∀ n ≤ N, ∀ z : ℂ, forwardComp (ferreiraStepMap r₁) n z =
      forwardComp (ferreiraStepMap r₂) n z := by
  intro n hn; induction n with
  | zero => intro z; simp [ferreiraStepMap_def, ferreiraZero_def, h 0 (Nat.zero_le _),
      ferreiraAngle_congr h 0 (Nat.zero_le _)]
  | succ k ih =>
    intro z; rw [forwardComp_succ, forwardComp_succ, ih (Nat.le_of_succ_le hn) z]
    simp [ferreiraStepMap_def, ferreiraZero_def, h (k + 1) hn,
      ferreiraAngle_congr h (k + 1) hn]
private lemma exists_angle_in_Ioc {w : ℂ} (hw : ‖w‖ = 1) (θ₀ : ℝ) :
    ∃ φ : ℝ, Complex.exp ((φ : ℂ) * Complex.I) = w ∧ θ₀ < φ ∧ φ ≤ θ₀ + 2 * Real.pi := by
  set α := Complex.arg w
  have hexp_α : Complex.exp ((α : ℂ) * Complex.I) = w := by
    have h := Complex.norm_mul_exp_arg_mul_I w; rw [hw] at h; simpa [α] using h
  set m : ℤ := ⌊(θ₀ - α) / (2 * Real.pi)⌋ + 1; have h2pi : 0 < 2 * Real.pi := by positivity
  refine ⟨α + (m : ℝ) * (2 * Real.pi), ?_, ?_, ?_⟩
  · rw [show ((α + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
        (α : ℂ) * Complex.I + (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hexp_α]
  · have hlt : (θ₀ - α) / (2 * Real.pi) < (m : ℝ) := by
      dsimp [m]; push_cast; exact Int.lt_floor_add_one _
    linarith [(div_lt_iff₀ h2pi).mp hlt]
  · have hle : (m : ℝ) ≤ (θ₀ - α) / (2 * Real.pi) + 1 := by
      dsimp [m]; push_cast; linarith [Int.floor_le ((θ₀ - α) / (2 * Real.pi))]
    have hmul := mul_le_mul_of_nonneg_right hle h2pi.le
    rw [add_mul, div_mul_cancel₀ _ h2pi.ne'] at hmul; linarith
private abbrev LapState :=
  {p : ℕ × (ℕ → ℝ) × ℝ //
    (∀ n ≤ p.1, p.2.1 n ∈ Set.Ioo (0 : ℝ) 1) ∧
    (1 / 2 : ℝ) ≤ ‖forwardComp (ferreiraStepMap p.2.1) p.1 1 -
      Complex.exp ((ferreiraAngle p.2.1 p.1 : ℂ) * Complex.I)‖ ∧
    100 ≤ p.2.2}
private abbrev LapState.N (s : LapState) : ℕ := s.1.1
private abbrev LapState.rad (s : LapState) : ℕ → ℝ := s.1.2.1
private abbrev LapState.Lprev (s : LapState) : ℝ := s.1.2.2
private lemma LapState.hmem (s : LapState) : ∀ n ≤ s.N, s.rad n ∈ Set.Ioo (0 : ℝ) 1 := s.2.1
private lemma LapState.hinv (s : LapState) :
    (1 / 2 : ℝ) ≤ ‖forwardComp (ferreiraStepMap s.rad) s.N 1 -
      Complex.exp ((ferreiraAngle s.rad s.N : ℂ) * Complex.I)‖ := s.2.2.1
private lemma LapState.hLprev (s : LapState) : 100 ≤ s.Lprev := s.2.2.2
private lemma init_hinv :
    let rad : ℕ → ℝ := fun _ ↦ 1 / 2
    (1 / 2 : ℝ) ≤ ‖forwardComp (ferreiraStepMap rad) 0 1 -
      Complex.exp ((ferreiraAngle rad 0 : ℂ) * Complex.I)‖ := by
  intro rad; set θ₀ := ferreiraAngle rad 0
  have hθ₀_eq : θ₀ = (1 / 2 : ℝ) * Real.log 2 := by
    rw [show θ₀ = (1 - (1 / 2 : ℝ)) * Real.log (1 / (1 - (1 / 2 : ℝ))) from ferreiraAngle_zero rad]
    norm_num
  have hθ₀_pos : 0 < θ₀ := by rw [hθ₀_eq]; exact mul_pos (by norm_num) (Real.log_pos one_lt_two)
  have hθ₀_lt : θ₀ < 1 / 2 := by
    rw [hθ₀_eq]
    have : Real.log 2 < 1 := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log two_pos (by linarith [Real.exp_one_gt_d9])
    linarith
  set u := Complex.exp ((θ₀ : ℂ) * Complex.I); set v := Complex.exp (((-θ₀ : ℝ) : ℂ) * Complex.I)
  have hv_eq : v = Complex.exp (-(θ₀ : ℂ) * Complex.I) := by dsimp [v]; congr 1; push_cast; ring
  have hv_norm : ‖v‖ = 1 := Complex.norm_exp_ofReal_mul_I (-θ₀)
  have huv : v * u = 1 := by rw [hv_eq]; dsimp [u]; rw [← Complex.exp_add]; simp
  have hrot : v * (forwardComp (ferreiraStepMap rad) 0 1 - u) =
      v * (((1 / 2 : ℂ) - v) / (1 - (1 / 2 : ℂ) * v)) - 1 := by
    have h := stepMap_rot (by norm_num : (0 : ℝ) < 1 / 2) θ₀ 1
    simp only [mul_one, show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num] at h
    rw [mul_sub, huv, forwardComp_zero, ferreiraStepMap_def, ferreiraZero_def, hv_eq]
    have hrad0 : ((rad 0 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num [rad]
    rw [hrad0, one_mul]
    exact congr_arg (· - 1) (by simpa [θ₀] using h)
  rw [show ‖forwardComp (ferreiraStepMap rad) 0 1 - u‖ =
      ‖v * (((1 / 2 : ℂ) - v) / (1 - (1 / 2 : ℂ) * v)) - 1‖ by
    rw [← hrot, norm_mul, hv_norm, one_mul]]
  have hden_ne : (1 : ℂ) - (1 / 2 : ℂ) * v ≠ 0 := fun h0 ↦ by
    have := congr_arg norm (sub_eq_zero.mp h0)
    rw [norm_one, norm_mul, hv_norm, mul_one] at this; norm_num at this
  have hfrac : v * (((1 / 2 : ℂ) - v) / (1 - (1 / 2 : ℂ) * v)) - 1 =
      -(v * (u + v - 1)) / (1 - (1 / 2 : ℂ) * v) := by
    rw [← mul_div_assoc, div_sub' hden_ne]; congr 1; linear_combination huv
  rw [hfrac, norm_div, norm_neg, norm_mul, hv_norm, one_mul]
  have huv_real : u + v - 1 = (((2 * Real.cos θ₀ - 1 : ℝ)) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re, u, v,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]; ring
    · simp only [Complex.sub_im, Complex.add_im, Complex.one_im, Complex.ofReal_im, u, v,
        Complex.exp_ofReal_mul_I_im, Real.sin_neg]; ring
  have hcos_ge : 7 / 8 ≤ Real.cos θ₀ := by
    have hcos : Real.cos θ₀ = 1 - 2 * Real.sin (θ₀ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ₀ / 2); rw [show 2 * (θ₀ / 2) = θ₀ by ring] at h
      nlinarith [Real.sin_sq_add_cos_sq (θ₀ / 2)]
    have hs : |Real.sin (θ₀ / 2)| ≤ θ₀ / 2 :=
      (Real.abs_sin_le_abs).trans_eq (abs_of_pos (by linarith))
    nlinarith [sq_abs (Real.sin (θ₀ / 2)), abs_nonneg (Real.sin (θ₀ / 2))]
  have hnum_ge : (3 / 4 : ℝ) ≤ ‖u + v - 1‖ := by
    rw [huv_real, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
  have hden_le : ‖(1 : ℂ) - (1 / 2 : ℂ) * v‖ ≤ 3 / 2 :=
    (norm_sub_le _ _).trans (by rw [norm_one, norm_mul, hv_norm]; norm_num)
  rw [le_div_iff₀ (norm_pos_iff.mpr hden_ne)]; linarith
private noncomputable def initLapState : LapState :=
  ⟨(0, fun _ ↦ 1 / 2, 100), fun _ _ ↦ ⟨by norm_num, by norm_num⟩, init_hinv, le_rfl⟩
private noncomputable def lapL (k : ℕ) (s : LapState) : ℝ :=
  max (max (s.Lprev + 1) 100) (100 * (2 : ℝ) ^ k * lipConst s.rad s.N)
private noncomputable def lapH (k : ℕ) (s : LapState) : ℝ := Real.exp (-(lapL k s)) * lapL k s
private noncomputable def lapM (k : ℕ) (s : LapState) : ℝ :=
  max (lapL k s + 100) ((10 : ℝ) ^ 6 * (2 : ℝ) ^ k / (lapH k s) ^ 2)
private noncomputable def lapPhi (s : LapState) : ℝ :=
  (exists_angle_in_Ioc (norm_forwardComp_ferreiraStepMap_eq_one s.hmem norm_one)
    (ferreiraAngle s.rad s.N)).choose
private lemma lapPhi_spec (s : LapState) :
    Complex.exp ((lapPhi s : ℂ) * Complex.I) = forwardComp (ferreiraStepMap s.rad) s.N 1 ∧
      ferreiraAngle s.rad s.N < lapPhi s ∧ lapPhi s ≤ ferreiraAngle s.rad s.N + 2 * Real.pi :=
  (exists_angle_in_Ioc (norm_forwardComp_ferreiraStepMap_eq_one s.hmem norm_one)
    (ferreiraAngle s.rad s.N)).choose_spec
private lemma lapL_ge_100 (k : ℕ) (s : LapState) : 100 ≤ lapL k s :=
  (le_max_right _ _).trans (le_max_left _ _)
private lemma lapL_ge_prev (k : ℕ) (s : LapState) : s.Lprev + 1 ≤ lapL k s :=
  (le_max_left _ _).trans (le_max_left _ _)
private lemma lapL_ge_lip (k : ℕ) (s : LapState) :
    100 * (2 : ℝ) ^ k * lipConst s.rad s.N ≤ lapL k s := le_max_right _ _
private lemma lapL_ge_pow (k : ℕ) (s : LapState) : 100 * (2 : ℝ) ^ k ≤ lapL k s := by
  have h1 := one_le_lipConst s.hmem; have h2 := lapL_ge_lip k s
  nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) k]
private lemma lapH_pos (k : ℕ) (s : LapState) : 0 < lapH k s :=
  mul_pos (Real.exp_pos _) (by linarith [lapL_ge_100 k s])
private lemma lapH_le (k : ℕ) (s : LapState) : lapH k s ≤ 6 / (lapL k s) ^ 2 :=
  exp_neg_mul_le_six_div_sq (lapL_ge_100 k s)
private lemma lapH_le_small (k : ℕ) (s : LapState) : lapH k s ≤ 1 / 1000 :=
  (lapH_le k s).trans ((div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    (by nlinarith [lapL_ge_100 k s] : (10000 : ℝ) ≤ (lapL k s) ^ 2)).trans (by norm_num))
private lemma lapEta_le (k : ℕ) (s : LapState) :
    Real.exp (-(lapM k s)) * lapM k s ≤ (1 / 100 : ℝ) * lapH k s := by
  set L := lapL k s; set M := lapM k s; set t := M - L
  have hL := lapL_ge_100 k s
  have ht : 100 ≤ t := by have : L + 100 ≤ M := le_max_left _ _; linarith
  have hexp_t : 100 * (1 + t) ≤ Real.exp t := by
    have := exp_ge_cube_div_six (by linarith : (0 : ℝ) ≤ t); nlinarith [sq_nonneg t]
  have hratio : M / L ≤ 1 + t := by rw [div_le_iff₀ (by linarith : 0 < L)]; nlinarith
  have h1 : M * Real.exp (-M) = (M / L) * Real.exp (-t) * (L * Real.exp (-L)) := by
    rw [show -M = -t + (-L) by dsimp [t]; ring, Real.exp_add]; field_simp [show L ≠ 0 by linarith]
  have h2 : (M / L) * Real.exp (-t) ≤ 1 / 100 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos t)]; linarith
  calc Real.exp (-M) * M = (M / L) * Real.exp (-t) * (L * Real.exp (-L)) := by
        rw [mul_comm]; exact h1
    _ ≤ (1 / 100) * (L * Real.exp (-L)) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (1 / 100) * lapH k s := by dsimp [lapH, L]; ring
private lemma lapPhi_gap (s : LapState) :
    1 / 2 ≤ lapPhi s - ferreiraAngle s.rad s.N ∧
      lapPhi s - ferreiraAngle s.rad s.N ≤ 2 * Real.pi - 1 / 2 := by
  have hsp := lapPhi_spec s; have h1 := s.hinv; rw [← hsp.1, norm_exp_I_sub_exp_eq] at h1
  exact ⟨by have h2 : ‖Complex.exp (Complex.I *
                  ((lapPhi s - ferreiraAngle s.rad s.N : ℝ) : ℂ)) - 1‖ ≤
                |lapPhi s - ferreiraAngle s.rad s.N| :=
              (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq (Real.norm_eq_abs _)
            rw [mul_comm Complex.I _, abs_of_pos (sub_pos.mpr hsp.2.1)] at h2; linarith,
         by have h2 := norm_exp_I_sub_one_le_two_pi_sub (lapPhi s - ferreiraAngle s.rad s.N)
            rw [abs_of_nonneg (by linarith [hsp.2.2])] at h2; linarith⟩
private noncomputable def lapKA (k : ℕ) (s : LapState) : ℕ :=
  Nat.floor ((lapPhi s - 2 * lapH k s - ferreiraAngle s.rad s.N) /
    (Real.exp (-(lapM k s)) * lapM k s))
private noncomputable def lapKC (k : ℕ) (s : LapState) : ℕ :=
  Nat.ceil (1 / (Real.exp (-(lapM k s)) * lapM k s))
private noncomputable def lapNextRad (k : ℕ) (s : LapState) (n : ℕ) : ℝ :=
  if n ≤ s.N then s.rad n
  else if n ≤ s.N + lapKA k s then 1 - Real.exp (-(lapM k s))
  else if n = s.N + lapKA k s + 1 then 1 - Real.exp (-(lapL k s))
  else 1 - Real.exp (-(lapM k s))
private lemma lapNextRad_mem (k : ℕ) (s : LapState) (n : ℕ) :
    lapNextRad k s n ∈ Set.Ioo (0 : ℝ) 1 := by
  have hL := lapL_ge_100 k s
  have hM : 200 ≤ lapM k s := by have : lapL k s + 100 ≤ lapM k s := le_max_left _ _; linarith
  have hδL : Real.exp (-(lapL k s)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hδM : Real.exp (-(lapM k s)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  dsimp [lapNextRad]; split_ifs with h1
  · exact s.hmem n h1
  · exact ⟨by linarith, by linarith [Real.exp_pos (-(lapM k s))]⟩
  · exact ⟨by linarith, by linarith [Real.exp_pos (-(lapL k s))]⟩
  · exact ⟨by linarith, by linarith [Real.exp_pos (-(lapM k s))]⟩
private lemma one_sub_exp_neg_log (X : ℝ) :
    (1 - (1 - Real.exp (-X))) * Real.log (1 / (1 - (1 - Real.exp (-X)))) = Real.exp (-X) * X := by
  rw [show 1 - (1 - Real.exp (-X)) = Real.exp (-X) by ring, one_div, ← Real.exp_neg, neg_neg,
    Real.log_exp]
private lemma lapAngle_phaseA (k : ℕ) (s : LapState) :
    ∀ j ≤ lapKA k s, ferreiraAngle (lapNextRad k s) (s.N + j) =
      ferreiraAngle s.rad s.N + (j : ℝ) * (Real.exp (-(lapM k s)) * lapM k s) := by
  intro j hj; induction j with
  | zero => simp [ferreiraAngle_congr (r₁ := lapNextRad k s) (r₂ := s.rad)
      (fun i hi ↦ by dsimp [lapNextRad]; exact ite_eq_left hi) s.N le_rfl]
  | succ j ih =>
    rw [show s.N + (j + 1) = (s.N + j) + 1 by omega, ferreiraAngle_succ, ih (Nat.le_of_succ_le hj)]
    rw [show lapNextRad k s (s.N + j + 1) = 1 - Real.exp (-(lapM k s)) by
      dsimp [lapNextRad]; rw [ite_eq_right (by omega), ite_eq_left (by omega)],
      one_sub_exp_neg_log]; push_cast; ring
private lemma lapAngle_phaseB (k : ℕ) (s : LapState) :
    ferreiraAngle (lapNextRad k s) (s.N + lapKA k s + 1) =
      ferreiraAngle s.rad s.N + (lapKA k s : ℝ) * (Real.exp (-(lapM k s)) * lapM k s) +
        lapH k s := by
  rw [ferreiraAngle_succ, lapAngle_phaseA k s (lapKA k s) le_rfl,
    show lapNextRad k s (s.N + lapKA k s + 1) = 1 - Real.exp (-(lapL k s)) by
      dsimp [lapNextRad]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl],
    one_sub_exp_neg_log]; rfl
private lemma lapAngle_phaseC (k : ℕ) (s : LapState) :
    ∀ j ≤ lapKC k s, ferreiraAngle (lapNextRad k s) (s.N + lapKA k s + 1 + j) =
      ferreiraAngle (lapNextRad k s) (s.N + lapKA k s + 1) +
        (j : ℝ) * (Real.exp (-(lapM k s)) * lapM k s) := by
  intro j hj; induction j with
  | zero => simp
  | succ j ih =>
    rw [show s.N + lapKA k s + 1 + (j + 1) = (s.N + lapKA k s + 1 + j) + 1 by omega,
      ferreiraAngle_succ, ih (Nat.le_of_succ_le hj)]
    rw [show lapNextRad k s (s.N + lapKA k s + 1 + j + 1) = 1 - Real.exp (-(lapM k s)) by
      dsimp [lapNextRad]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)],
      one_sub_exp_neg_log]; push_cast; ring
private lemma lapM_ge_div_h_sq (k : ℕ) (s : LapState) :
    (10 : ℝ) ^ 6 / (lapH k s) ^ 2 ≤ lapM k s := by
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hh_pos := lapH_pos k s
  calc (10 : ℝ) ^ 6 / (lapH k s) ^ 2 = (10 : ℝ) ^ 6 * 1 / (lapH k s) ^ 2 := by ring
    _ ≤ (10 : ℝ) ^ 6 * (2 : ℝ) ^ k / (lapH k s) ^ 2 := by gcongr
    _ ≤ lapM k s := le_max_right _ _
private lemma lap_params_bounds (k : ℕ) (s : LapState) :
    let L := lapL k s; let h := lapH k s; let M := lapM k s
    let δM := Real.exp (-M); let ηM := δM * M
    (lapPhi s - 2 * h - ηM < ferreiraAngle s.rad s.N + (lapKA k s : ℝ) * ηM ∧
      ferreiraAngle s.rad s.N + (lapKA k s : ℝ) * ηM ≤ lapPhi s - 2 * h) ∧
    (lapKA k s : ℝ) * δM ≤ 7 / M ∧ (lapKA k s : ℝ) * (8 * δM / h) ≤ h / 40 ∧
    (1 : ℝ) ≤ (lapKC k s : ℝ) * ηM ∧ (lapKC k s : ℝ) * ηM < 1 + ηM ∧
    (lapKC k s : ℝ) * δM ≤ 2 / M ∧ (lapKC k s : ℝ) * (16 * L * δM) ≤ 1 / (4 * L) ∧
    δM < 1 / 2 := by
  intro L h M δM ηM
  have hL := lapL_ge_100 k s
  have hM_pos : 0 < M := by have : L + 100 ≤ M := le_max_left _ _; linarith
  have hh_pos := lapH_pos k s; have hh_le := lapH_le k s; have hh_small := lapH_le_small k s
  have hη_pos : 0 < ηM := mul_pos (Real.exp_pos _) hM_pos
  have hη_le := lapEta_le k s; have hgap := lapPhi_gap s; have hpi := Real.pi_lt_d2
  have hKA_bounds : lapPhi s - 2 * h - ηM < ferreiraAngle s.rad s.N + (lapKA k s : ℝ) * ηM ∧
      ferreiraAngle s.rad s.N + (lapKA k s : ℝ) * ηM ≤ lapPhi s - 2 * h := by
    have hpos : 0 ≤ (lapPhi s - 2 * h - ferreiraAngle s.rad s.N) / ηM :=
      div_nonneg (by linarith [hgap.1]) hη_pos.le
    have hfl1 : (lapKA k s : ℝ) ≤ (lapPhi s - 2 * h - ferreiraAngle s.rad s.N) / ηM :=
      Nat.floor_le hpos
    have hfl2 : (lapPhi s - 2 * h - ferreiraAngle s.rad s.N) / ηM < (lapKA k s : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    exact ⟨by have h1 := mul_lt_mul_of_pos_right hfl2 hη_pos
              rw [div_mul_cancel₀ _ hη_pos.ne', add_mul, one_mul] at h1; linarith,
           by have h1 := mul_le_mul_of_nonneg_right hfl1 hη_pos.le
              rw [div_mul_cancel₀ _ hη_pos.ne'] at h1; linarith⟩
  have hKA_tot : (lapKA k s : ℝ) * δM ≤ 7 / M := by
    rw [show (lapKA k s : ℝ) * δM = ((lapKA k s : ℝ) * ηM) / M by
      dsimp [ηM]; field_simp [hM_pos.ne']]
    exact div_le_div_of_nonneg_right (by linarith [hKA_bounds.2, hgap.2]) hM_pos.le
  have hMh2 : (10 : ℝ) ^ 6 ≤ M * h ^ 2 :=
    (div_le_iff₀ (pow_pos hh_pos 2)).mp (lapM_ge_div_h_sq k s)
  have hA_disp : (lapKA k s : ℝ) * (8 * δM / h) ≤ h / 40 := by
    rw [show (lapKA k s : ℝ) * (8 * δM / h) = (8 / h) * ((lapKA k s : ℝ) * δM) by ring]
    refine (mul_le_mul_of_nonneg_left hKA_tot (by positivity)).trans ?_
    rw [show (8 / h) * (7 / M) = 56 / (M * h) by ring,
      div_le_div_iff₀ (mul_pos hM_pos hh_pos) (by norm_num)]; nlinarith
  have hKC_bounds : (1 : ℝ) ≤ (lapKC k s : ℝ) * ηM ∧ (lapKC k s : ℝ) * ηM < 1 + ηM := by
    have hce1 : 1 / ηM ≤ (lapKC k s : ℝ) := Nat.le_ceil _
    have hce2 : (lapKC k s : ℝ) < 1 / ηM + 1 := Nat.ceil_lt_add_one (by positivity)
    exact ⟨by have h1 := mul_le_mul_of_nonneg_right hce1 hη_pos.le
              rwa [one_div_mul_cancel hη_pos.ne'] at h1,
           by have h1 := mul_lt_mul_of_pos_right hce2 hη_pos
              rwa [add_mul, one_div_mul_cancel hη_pos.ne', one_mul] at h1⟩
  have hKC_tot : (lapKC k s : ℝ) * δM ≤ 2 / M := by
    rw [show (lapKC k s : ℝ) * δM = ((lapKC k s : ℝ) * ηM) / M by
      dsimp [ηM]; field_simp [hM_pos.ne']]
    exact div_le_div_of_nonneg_right (by linarith [hKC_bounds.2]) hM_pos.le
  have hC_disp : (lapKC k s : ℝ) * (16 * L * δM) ≤ 1 / (4 * L) := by
    rw [show (lapKC k s : ℝ) * (16 * L * δM) = (16 * L) * ((lapKC k s : ℝ) * δM) by ring]
    have hLh : L * h ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hh_le (by linarith : 0 ≤ L)
      have h2 : L * (6 / L ^ 2) = 6 / L := by field_simp [show L ≠ 0 by linarith]
      have h3 : 6 / L ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have hML2 : (10 : ℝ) ^ 6 * L ^ 2 ≤ M := by
      have : L ^ 2 * h ^ 2 ≤ 1 := by nlinarith [mul_nonneg (by linarith : 0 ≤ L) hh_pos.le]
      nlinarith
    calc (16 * L) * ((lapKC k s : ℝ) * δM) ≤ (16 * L) * (2 / M) :=
          mul_le_mul_of_nonneg_left hKC_tot (by positivity)
      _ = 32 * L / M := by ring
      _ ≤ 1 / (4 * L) := by rw [div_le_div_iff₀ hM_pos (by positivity)]; nlinarith
  have hδM_lt : δM < 1 / 2 := by
    have hM100 : L + 100 ≤ M := le_max_left _ _
    have hexp : 2 < Real.exp M := by
      have := exp_ge_cube_div_six (by linarith : (0 : ℝ) ≤ M); nlinarith
    rw [show δM = (Real.exp M)⁻¹ by exact Real.exp_neg M, one_div]
    exact inv_strictAnti₀ two_pos hexp
  exact ⟨hKA_bounds, hKA_tot, hA_disp, hKC_bounds.1, hKC_bounds.2, hKC_tot, hC_disp, hδM_lt⟩
private lemma lap_phaseA_track (k : ℕ) (s : LapState) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (hstart : ‖forwardComp (ferreiraStepMap s.rad) s.N z -
      Complex.exp ((lapPhi s : ℂ) * Complex.I)‖ ≤ lapH k s / 10) :
    ∀ j ≤ lapKA k s,
      ‖forwardComp (ferreiraStepMap (lapNextRad k s)) (s.N + j) z -
        forwardComp (ferreiraStepMap s.rad) s.N z‖ ≤
          (j : ℝ) * (8 * Real.exp (-(lapM k s)) / lapH k s) := by
  intro j hj
  set r' := lapNextRad k s; set h := lapH k s; set M := lapM k s
  set δM := Real.exp (-M); set ηM := δM * M; set φ := lapPhi s
  have hp := lap_params_bounds k s; have hh_pos := lapH_pos k s
  have hh_small := lapH_le_small k s; have hgap := lapPhi_gap s
  have htraj_start : forwardComp (ferreiraStepMap r') s.N z =
      forwardComp (ferreiraStepMap s.rad) s.N z :=
    iter_congr (fun i hi ↦ by dsimp [r', lapNextRad]; exact ite_eq_left hi) s.N le_rfl z
  induction j with
  | zero => simp [htraj_start]
  | succ j ih =>
    have hj_le : j ≤ lapKA k s := Nat.le_of_succ_le hj; have hprev := ih hj_le
    have hstep_le : (j : ℝ) * (8 * δM / h) ≤ h / 40 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj_le) (by positivity)).trans hp.2.2.1
    have hclose_phi : ‖forwardComp (ferreiraStepMap r') (s.N + j) z -
        Complex.exp ((φ : ℂ) * Complex.I)‖ ≤ h / 8 := by
      have htri := norm_add_le
        (forwardComp (ferreiraStepMap r') (s.N + j) z - forwardComp (ferreiraStepMap s.rad) s.N z)
        (forwardComp (ferreiraStepMap s.rad) s.N z - Complex.exp ((φ : ℂ) * Complex.I))
      rw [sub_add_sub_cancel] at htri; linarith
    set θj := ferreiraAngle r' (s.N + j + 1)
    have hθj_eq : θj = ferreiraAngle s.rad s.N + ((j + 1 : ℕ) : ℝ) * ηM := by
      simpa [θj, Nat.add_assoc] using lapAngle_phaseA k s (j + 1) hj
    have hη_pos : 0 < ηM := mul_pos (Real.exp_pos _) (by
      have := lapL_ge_100 k s; have : lapL k s + 100 ≤ M := le_max_left _ _; linarith)
    have hsep_phi : h ≤ ‖Complex.exp ((φ : ℂ) * Complex.I) -
        Complex.exp ((θj : ℂ) * Complex.I)‖ := by
      rw [norm_exp_I_sub_exp_eq]
      have hj_nn : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * ηM := by positivity
      exact norm_exp_I_sub_one_ge_of_mem hh_pos (by linarith)
        (by have := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hη_pos.le; linarith [hp.1.2])
        (by linarith [hgap.2])
    have hsep : h / 2 ≤ ‖forwardComp (ferreiraStepMap r') (s.N + j) z -
        Complex.exp ((θj : ℂ) * Complex.I)‖ := by
      have htri := norm_add_le
        (Complex.exp ((φ : ℂ) * Complex.I) - forwardComp (ferreiraStepMap r') (s.N + j) z)
        (forwardComp (ferreiraStepMap r') (s.N + j) z - Complex.exp ((θj : ℂ) * Complex.I))
      rw [sub_add_sub_cancel, norm_sub_rev (Complex.exp ((φ : ℂ) * Complex.I))
        (forwardComp (ferreiraStepMap r') (s.N + j) z)] at htri; linarith
    have hne : forwardComp (ferreiraStepMap r') (s.N + j) z ≠
        Complex.exp ((θj : ℂ) * Complex.I) := fun heq ↦ by
      rw [heq, sub_self, norm_zero] at hsep; linarith
    have hrad : r' (s.N + j + 1) = 1 - δM := by
      dsimp [r', lapNextRad]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have hstep : ‖forwardComp (ferreiraStepMap r') (s.N + (j + 1)) z -
        forwardComp (ferreiraStepMap r') (s.N + j) z‖ ≤ 8 * δM / h := by
      rw [show s.N + (j + 1) = (s.N + j) + 1 by omega, forwardComp_succ,
        ferreiraStepMap_def, ferreiraZero_def, hrad]
      have hb := norm_mul_normalizedBlaschkeFactor_sub_le_of_ne_exp
        (by linarith [hp.2.2.2.2.2.2.2] : (1 / 2 : ℝ) ≤ 1 - δM)
        (by linarith [Real.exp_pos (-M)] : 1 - δM < 1) θj
        ((norm_forwardComp_ferreiraStepMap_le (fun i _ ↦ lapNextRad_mem k s i)
          (mem_closedBall_zero_iff.mp hz)).trans (mem_closedBall_zero_iff.mp hz)) hne
      rw [show 1 - (1 - δM) = δM by ring] at hb
      exact hb.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) hsep).trans_eq
        (by ring))
    have htri := norm_add_le
      (forwardComp (ferreiraStepMap r') (s.N + (j + 1)) z -
        forwardComp (ferreiraStepMap r') (s.N + j) z)
      (forwardComp (ferreiraStepMap r') (s.N + j) z - forwardComp (ferreiraStepMap s.rad) s.N z)
    rw [sub_add_sub_cancel] at htri; push_cast; linarith
private lemma lap_phaseC_track (k : ℕ) (s : LapState) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (him_NB : (Complex.exp (-((ferreiraAngle (lapNextRad k s) (s.N + lapKA k s + 1) : ℝ) : ℂ) *
      Complex.I) * forwardComp (ferreiraStepMap (lapNextRad k s)) (s.N + lapKA k s + 1) z).im ≤
        -1 / (2 * lapL k s)) :
    ∀ j ≤ lapKC k s,
      ‖forwardComp (ferreiraStepMap (lapNextRad k s)) (s.N + lapKA k s + 1 + j) z -
        forwardComp (ferreiraStepMap (lapNextRad k s)) (s.N + lapKA k s + 1) z‖ ≤
          (j : ℝ) * (16 * lapL k s * Real.exp (-(lapM k s))) := by
  intro j hj
  set r' := lapNextRad k s; set NB := s.N + lapKA k s + 1
  set L := lapL k s; set M := lapM k s; set δM := Real.exp (-M); set ηM := δM * M
  set θB := ferreiraAngle r' NB; set rot : ℂ := Complex.exp (((-θB : ℝ) : ℂ) * Complex.I)
  have hrot_eq : rot = Complex.exp (-(θB : ℂ) * Complex.I) := by
    dsimp [rot]; congr 1; push_cast; ring
  have hrot_norm : ‖rot‖ = 1 := Complex.norm_exp_ofReal_mul_I (-θB)
  have hL := lapL_ge_100 k s; have hp := lap_params_bounds k s
  have hη_le := lapEta_le k s; have hh_small := lapH_le_small k s
  have him_NB' : (rot * forwardComp (ferreiraStepMap r') NB z).im ≤ -1 / (2 * L) := by rwa [hrot_eq]
  induction j with
  | zero => simp
  | succ j ih =>
    have hj_le : j ≤ lapKC k s := Nat.le_of_succ_le hj; have hprev := ih hj_le
    have hstep_le : (j : ℝ) * (16 * L * δM) ≤ 1 / (4 * L) :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj_le) (by positivity)).trans hp.2.2.2.2.2.2.1
    have him_j : (rot * forwardComp (ferreiraStepMap r') (NB + j) z).im ≤ -1 / (4 * L) := by
      have hdiff : |(rot * forwardComp (ferreiraStepMap r') (NB + j) z -
          rot * forwardComp (ferreiraStepMap r') NB z).im| ≤ 1 / (4 * L) :=
        (Complex.abs_im_le_norm _).trans (by
          rw [← mul_sub, norm_mul, hrot_norm, one_mul]; exact hprev.trans hstep_le)
      have h2 := (abs_le.mp hdiff).2; rw [Complex.sub_im] at h2
      have : -1 / (2 * L) + 1 / (4 * L) = -1 / (4 * L) := by ring
      linarith
    set sj : ℝ := ((j + 1 : ℕ) : ℝ) * ηM
    have hθj_eq : ferreiraAngle r' (NB + j + 1) = θB + sj := by
      simpa [NB, θB, sj, Nat.add_assoc] using lapAngle_phaseC k s (j + 1) hj
    have hη_pos : 0 < ηM := mul_pos (Real.exp_pos _) (by
      have : L + 100 ≤ M := le_max_left _ _; linarith)
    have hsin_nn : 0 ≤ Real.sin sj :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by
        have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hη_pos.le
        linarith [hp.2.2.2.2.1, Real.pi_gt_three])
    have h14L : 1 / (4 * L) ≤
        Real.sin sj - (rot * forwardComp (ferreiraStepMap r') (NB + j) z).im := by
      have : -(-1 / (4 * L)) = 1 / (4 * L) := by ring
      linarith
    have hsep : 1 / (4 * L) ≤ ‖forwardComp (ferreiraStepMap r') (NB + j) z -
        Complex.exp ((ferreiraAngle r' (NB + j + 1) : ℂ) * Complex.I)‖ := by
      have hmul : rot * (forwardComp (ferreiraStepMap r') (NB + j) z -
          Complex.exp ((ferreiraAngle r' (NB + j + 1) : ℂ) * Complex.I)) =
          rot * forwardComp (ferreiraStepMap r') (NB + j) z -
            Complex.exp ((sj : ℂ) * Complex.I) := by
        rw [mul_sub, hθj_eq]; congr 1; dsimp [rot]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hpos_im : 0 ≤ Real.sin sj - (rot * forwardComp (ferreiraStepMap r') (NB + j) z).im :=
        (by positivity : (0 : ℝ) ≤ 1 / (4 * L)).trans h14L
      calc 1 / (4 * L) ≤ |(Complex.exp ((sj : ℂ) * Complex.I) -
              rot * forwardComp (ferreiraStepMap r') (NB + j) z).im| := by
            rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im, abs_of_nonneg hpos_im]; exact h14L
        _ ≤ ‖Complex.exp ((sj : ℂ) * Complex.I) -
              rot * forwardComp (ferreiraStepMap r') (NB + j) z‖ := Complex.abs_im_le_norm _
        _ = ‖forwardComp (ferreiraStepMap r') (NB + j) z -
              Complex.exp ((ferreiraAngle r' (NB + j + 1) : ℂ) * Complex.I)‖ := by
            rw [norm_sub_rev, ← hmul, norm_mul, hrot_norm, one_mul]
    have hne : forwardComp (ferreiraStepMap r') (NB + j) z ≠
        Complex.exp ((ferreiraAngle r' (NB + j + 1) : ℂ) * Complex.I) := fun heq ↦ by
      rw [heq, sub_self, norm_zero] at hsep
      have hpos : (0 : ℝ) < 1 / (4 * L) := by positivity
      linarith
    have hrad : r' (NB + j + 1) = 1 - δM := by
      dsimp [r', lapNextRad, NB]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    have hstep : ‖forwardComp (ferreiraStepMap r') (NB + (j + 1)) z -
        forwardComp (ferreiraStepMap r') (NB + j) z‖ ≤ 16 * L * δM := by
      rw [show NB + (j + 1) = (NB + j) + 1 by omega, forwardComp_succ,
        ferreiraStepMap_def, ferreiraZero_def, hrad]
      have hb := norm_mul_normalizedBlaschkeFactor_sub_le_of_ne_exp
        (by linarith [hp.2.2.2.2.2.2.2] : (1 / 2 : ℝ) ≤ 1 - δM)
        (by linarith [Real.exp_pos (-M)] : 1 - δM < 1) (ferreiraAngle r' (NB + j + 1))
        ((norm_forwardComp_ferreiraStepMap_le (fun i _ ↦ lapNextRad_mem k s i)
          (mem_closedBall_zero_iff.mp hz)).trans (mem_closedBall_zero_iff.mp hz)) hne
      rw [show 1 - (1 - δM) = δM by ring] at hb
      exact hb.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) hsep).trans_eq
        (by field_simp [show L ≠ 0 by linarith]; ring))
    have htri := norm_add_le
      (forwardComp (ferreiraStepMap r') (NB + (j + 1)) z -
        forwardComp (ferreiraStepMap r') (NB + j) z)
      (forwardComp (ferreiraStepMap r') (NB + j) z - forwardComp (ferreiraStepMap r') NB z)
    rw [sub_add_sub_cancel] at htri; push_cast; linarith
private lemma lap_track (k : ℕ) (s : LapState) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (hstart : ‖forwardComp (ferreiraStepMap s.rad) s.N z -
      Complex.exp ((lapPhi s : ℂ) * Complex.I)‖ ≤ lapH k s / 10) :
    let r' := lapNextRad k s; let N' := s.N + lapKA k s + 1 + lapKC k s
    (∀ n, s.N ≤ n → n ≤ N' →
      ‖forwardComp (ferreiraStepMap r') n z -
        forwardComp (ferreiraStepMap s.rad) s.N z‖ ≤ 9 / lapL k s) ∧
    (1 / 2 ≤ ‖forwardComp (ferreiraStepMap r') N' z -
      Complex.exp ((ferreiraAngle r' N' : ℂ) * Complex.I)‖) := by
  intro r' N'
  set L := lapL k s; set h := lapH k s; set M := lapM k s
  set δL := Real.exp (-L); set δM := Real.exp (-M); set ηM := δM * M
  set NA := s.N + lapKA k s; set NB := NA + 1; set θB := ferreiraAngle r' NB
  set rot : ℂ := Complex.exp (((-θB : ℝ) : ℂ) * Complex.I)
  have hrot_eq : rot = Complex.exp (-(θB : ℂ) * Complex.I) := by
    dsimp [rot]; congr 1; push_cast; ring
  have hrot_norm : ‖rot‖ = 1 := Complex.norm_exp_ofReal_mul_I (-θB)
  have hL := lapL_ge_100 k s; have hh_pos := lapH_pos k s; have hh_le := lapH_le k s
  have hh_small := lapH_le_small k s; have hη_le := lapEta_le k s; have hp := lap_params_bounds k s
  have hPhaseA := lap_phaseA_track k s hz hstart
  have hA_end : ‖forwardComp (ferreiraStepMap r') NA z -
      forwardComp (ferreiraStepMap s.rad) s.N z‖ ≤ h / 40 :=
    (hPhaseA (lapKA k s) le_rfl).trans hp.2.2.1
  have hθB_eq : θB = ferreiraAngle s.rad s.N + (lapKA k s : ℝ) * ηM + h := lapAngle_phaseB k s
  set uB : ℝ := lapPhi s - θB
  have huB_lo : (95 / 100 : ℝ) * h ≤ uB := by
    have : h ≤ uB := by dsimp [uB]; linarith [hp.1.2]
    linarith
  have huB_hi : uB ≤ (105 / 100 : ℝ) * h := by dsimp [uB]; linarith [hp.1.1]
  set wA_rot : ℂ := rot * forwardComp (ferreiraStepMap r') NA z
  have hwA_ball : wA_rot ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_mul, hrot_norm, one_mul]
    exact (norm_forwardComp_ferreiraStepMap_le (fun i _ ↦ lapNextRad_mem k s i)
      (mem_closedBall_zero_iff.mp hz)).trans (mem_closedBall_zero_iff.mp hz)
  have hwA_close : ‖wA_rot - Complex.exp ((uB : ℂ) * Complex.I)‖ ≤ (1 / 8 : ℝ) * h := by
    have hmul : rot * (forwardComp (ferreiraStepMap r') NA z -
        Complex.exp ((lapPhi s : ℂ) * Complex.I)) =
        wA_rot - Complex.exp ((uB : ℂ) * Complex.I) := by
      dsimp [wA_rot, rot, uB]; rw [mul_sub, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [← hmul, norm_mul, hrot_norm, one_mul]
    have htri := norm_add_le
      (forwardComp (ferreiraStepMap r') NA z - forwardComp (ferreiraStepMap s.rad) s.N z)
      (forwardComp (ferreiraStepMap s.rad) s.N z - Complex.exp ((lapPhi s : ℂ) * Complex.I))
    rw [sub_add_sub_cancel] at htri; linarith
  have hPB := phaseB_step_bounds hL huB_lo huB_hi hwA_ball hwA_close
  have hradB : r' NB = 1 - δL := by
    dsimp [r', lapNextRad, NB, NA]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have hwB_rot_eq : rot * forwardComp (ferreiraStepMap r') NB z =
      wA_rot * ((((1 - δL : ℝ) : ℂ) - wA_rot) / (1 - ((1 - δL : ℝ) : ℂ) * wA_rot)) := by
    have hδL_lt : δL < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h1 := stepMap_rot (by linarith : 0 < 1 - δL) θB (forwardComp (ferreiraStepMap r') NA z)
    have h2 : forwardComp (ferreiraStepMap r') NB z =
        forwardComp (ferreiraStepMap r') NA z * normalizedBlaschkeFactor
          (((1 - δL : ℝ) : ℂ) * Complex.exp ((θB : ℂ) * Complex.I))
          (forwardComp (ferreiraStepMap r') NA z) := by
      rw [show NB = NA + 1 from rfl, forwardComp_succ, ferreiraStepMap_def, ferreiraZero_def, hradB]
    rw [h2, hrot_eq]; simpa [wA_rot, hrot_eq] using h1
  have hPB_disp : ‖forwardComp (ferreiraStepMap r') NB z -
      forwardComp (ferreiraStepMap r') NA z‖ ≤ 8 / L := by
    calc ‖forwardComp (ferreiraStepMap r') NB z - forwardComp (ferreiraStepMap r') NA z‖
        = ‖rot * forwardComp (ferreiraStepMap r') NB z - wA_rot‖ := by
          rw [← mul_sub, norm_mul, hrot_norm, one_mul]
      _ ≤ 8 / L := by rw [hwB_rot_eq]; exact hPB.1
  have hPhaseC := lap_phaseC_track k s hz (by rw [← hrot_eq, hwB_rot_eq]; exact hPB.2)
  have hdisp_all : ∀ n, s.N ≤ n → n ≤ N' →
      ‖forwardComp (ferreiraStepMap r') n z -
        forwardComp (ferreiraStepMap s.rad) s.N z‖ ≤ 9 / L := by
    intro n hn1 hn2
    have hh_L : h / 40 ≤ 1 / (4 * L) := by
      have h1 : h * L ≤ 6 / L := by
        calc h * L ≤ (6 / L ^ 2) * L := mul_le_mul_of_nonneg_right hh_le (by linarith)
          _ = 6 / L := by field_simp [show L ≠ 0 by linarith]
      have h2 : 6 / L ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    by_cases hA : n ≤ NA
    · set j := n - s.N; have hj : j ≤ lapKA k s := by omega
      rw [show n = s.N + j by omega]
      have h1 := (hPhaseA j hj).trans
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj)
          (div_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hh_pos.le)).trans hp.2.2.1)
      have h2 : 1 / (4 * L) ≤ 9 / L := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith
    · push Not at hA; set j := n - NB; have hj : j ≤ lapKC k s := by omega
      rw [show n = NB + j by omega]
      have hCj := (hPhaseC j hj).trans
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (by positivity)).trans hp.2.2.2.2.2.2.1)
      have htri1 := norm_add_le
        (forwardComp (ferreiraStepMap r') (NB + j) z - forwardComp (ferreiraStepMap r') NB z)
        (forwardComp (ferreiraStepMap r') NB z - forwardComp (ferreiraStepMap s.rad) s.N z)
      have htri2 := norm_add_le
        (forwardComp (ferreiraStepMap r') NB z - forwardComp (ferreiraStepMap r') NA z)
        (forwardComp (ferreiraStepMap r') NA z - forwardComp (ferreiraStepMap s.rad) s.N z)
      rw [sub_add_sub_cancel] at htri1 htri2
      have hsum9 : 1 / (4 * L) + 8 / L + 1 / (4 * L) ≤ 9 / L := by
        rw [show (1 / (4 * L) + 8 / L + 1 / (4 * L) : ℝ) = (17 / 2) / L by ring]
        exact div_le_div_of_nonneg_right (by norm_num) (by linarith)
      linarith
  have hinv_end : (1 / 2 : ℝ) ≤ ‖forwardComp (ferreiraStepMap r') N' z -
      Complex.exp ((ferreiraAngle r' N' : ℂ) * Complex.I)‖ := by
    set sC : ℝ := (lapKC k s : ℝ) * ηM
    have hθN'_eq : ferreiraAngle r' N' = θB + sC := lapAngle_phaseC k s (lapKC k s) le_rfl
    have hmul : rot * (forwardComp (ferreiraStepMap r') N' z -
        Complex.exp ((ferreiraAngle r' N' : ℂ) * Complex.I)) =
        rot * forwardComp (ferreiraStepMap r') N' z - Complex.exp ((sC : ℂ) * Complex.I) := by
      rw [mul_sub, hθN'_eq]; congr 1; dsimp [rot]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [show ‖forwardComp (ferreiraStepMap r') N' z -
        Complex.exp ((ferreiraAngle r' N' : ℂ) * Complex.I)‖ =
        ‖rot * forwardComp (ferreiraStepMap r') N' z - Complex.exp ((sC : ℂ) * Complex.I)‖ by
      rw [← hmul, norm_mul, hrot_norm, one_mul]]
    have hclose1 : ‖rot * forwardComp (ferreiraStepMap r') N' z - 1‖ ≤ 1 / 5 := by
      have h1 : ‖rot * forwardComp (ferreiraStepMap r') N' z -
          rot * forwardComp (ferreiraStepMap r') NB z‖ ≤ 1 / (4 * L) := by
        rw [← mul_sub, norm_mul, hrot_norm, one_mul]
        exact (hPhaseC (lapKC k s) le_rfl).trans hp.2.2.2.2.2.2.1
      have h3 : ‖Complex.exp ((uB : ℂ) * Complex.I) - 1‖ ≤ uB := by
        have h := (Real.norm_exp_I_mul_ofReal_sub_one_le (x := uB)).trans_eq (Real.norm_eq_abs uB)
        rw [mul_comm Complex.I _, abs_of_pos (by linarith : 0 < uB)] at h; exact h
      have htri1 := norm_add_le
        (rot * forwardComp (ferreiraStepMap r') N' z - rot * forwardComp (ferreiraStepMap r') NB z)
        (rot * forwardComp (ferreiraStepMap r') NB z - 1)
      have htri2 := norm_add_le (rot * forwardComp (ferreiraStepMap r') NB z - wA_rot) (wA_rot - 1)
      have htri3 := norm_add_le (wA_rot - Complex.exp ((uB : ℂ) * Complex.I))
        (Complex.exp ((uB : ℂ) * Complex.I) - 1)
      rw [sub_add_sub_cancel] at htri1 htri2 htri3
      have hL100 : 1 / (4 * L) + 8 / L ≤ 9 / 100 := by
        rw [show (1 / (4 * L) + 8 / L : ℝ) = (33 / 4) / L by ring]
        exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL).trans (by norm_num)
      have hPB1 : ‖rot * forwardComp (ferreiraStepMap r') NB z - wA_rot‖ ≤ 8 / L := by
        rw [hwB_rot_eq]; exact hPB.1
      linarith
    have hexp_far : (9 / 10 : ℝ) ≤ ‖Complex.exp ((sC : ℂ) * Complex.I) - 1‖ := by
      rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos two_pos]
      have hsin_ge := Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_gt_three] : -(Real.pi / 2) ≤ 1 / 2)
        (by linarith [hp.2.2.2.2.1, Real.pi_gt_three] : sC / 2 ≤ Real.pi / 2)
        (by linarith [hp.2.2.2.1] : 1 / 2 ≤ sC / 2)
      have hsin_half := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 2)
      rw [abs_of_nonneg (by linarith)]; linarith
    have htri := norm_add_le
      (Complex.exp ((sC : ℂ) * Complex.I) - rot * forwardComp (ferreiraStepMap r') N' z)
      (rot * forwardComp (ferreiraStepMap r') N' z - 1)
    rw [sub_add_sub_cancel,
      norm_sub_rev (Complex.exp ((sC : ℂ) * Complex.I))
        (rot * forwardComp (ferreiraStepMap r') N' z)] at htri
    linarith
  exact ⟨hdisp_all, hinv_end⟩
private noncomputable def stepLap (k : ℕ) (s : LapState) : LapState :=
  ⟨(s.N + lapKA k s + 1 + lapKC k s, lapNextRad k s, lapL k s),
    fun n _ ↦ lapNextRad_mem k s n,
    (lap_track k s (mem_closedBall_zero_iff.mpr norm_one.le) (by
      rw [(lapPhi_spec s).1, sub_self, norm_zero]
      exact div_nonneg (lapH_pos k s).le (by norm_num))).2,
    lapL_ge_100 k s⟩
private noncomputable def lapSeq : ℕ → LapState
  | 0 => initLapState
  | k + 1 => stepLap k (lapSeq k)
private lemma lapSeq_N_lt (k : ℕ) : (lapSeq k).N < (lapSeq (k + 1)).N := by
  dsimp [lapSeq, stepLap, LapState.N]; omega
private lemma lapSeq_N_mono : StrictMono (fun k ↦ (lapSeq k).N) :=
  strictMono_nat_of_lt_succ lapSeq_N_lt
private lemma le_lapSeq_N (k : ℕ) : k ≤ (lapSeq k).N := lapSeq_N_mono.id_le k
private lemma lapSeq_rad_agree {k j : ℕ} (hkj : k ≤ j) :
    ∀ n ≤ (lapSeq k).N, (lapSeq j).rad n = (lapSeq k).rad n := by
  induction j, hkj using Nat.le_induction with
  | base => intro _ _; rfl
  | succ m hkm ih =>
    intro n hn; have hnm : n ≤ (lapSeq m).N := hn.trans (lapSeq_N_mono.monotone hkm)
    rw [show (lapSeq (m + 1)).rad n = (lapSeq m).rad n by
      dsimp [lapSeq, stepLap, lapNextRad, LapState.rad]; exact ite_eq_left hnm, ih n hn]
private noncomputable def counterexampleRad (n : ℕ) : ℝ := (lapSeq n).rad n
private lemma counterexampleRad_eq (k : ℕ) :
    ∀ n ≤ (lapSeq k).N, counterexampleRad n = (lapSeq k).rad n := by
  intro n hn; dsimp [counterexampleRad]
  rcases le_total n k with hnk | hkn
  · exact (lapSeq_rad_agree hnk n (le_lapSeq_N n)).symm
  · exact lapSeq_rad_agree hkn n hn
private lemma lapSeq_one_sub_sum (k : ℕ) :
    ∑ m ∈ Finset.Ioc (lapSeq k).N (lapSeq (k + 1)).N, (1 - counterexampleRad m) ≤
      2 * Real.exp (-(lapL k (lapSeq k))) := by
  set s := lapSeq k; set L := lapL k s; set h := lapH k s; set M := lapM k s
  set δL := Real.exp (-L); set δM := Real.exp (-M); set KA := lapKA k s; set KC := lapKC k s
  have hL := lapL_ge_100 k s
  have hM_pos : 0 < M := by have : L + 100 ≤ M := le_max_left _ _; linarith
  have hh_pos := lapH_pos k s; have hp := lap_params_bounds k s
  have hN1 : (lapSeq (k + 1)).N = s.N + KA + 1 + KC := rfl
  have hrad_next : ∀ m ≤ s.N + KA + 1 + KC, counterexampleRad m = lapNextRad k s m :=
    counterexampleRad_eq (k + 1)
  have hsum_eq : ∑ m ∈ Finset.Ioc s.N (s.N + KA + 1 + KC), (1 - counterexampleRad m) =
      (KA : ℝ) * δM + δL + (KC : ℝ) * δM := by
    have hIoc : Finset.Ioc s.N (s.N + KA + 1 + KC) =
        Finset.Ioc s.N (s.N + KA) ∪ {s.N + KA + 1} ∪
          Finset.Ioc (s.N + KA + 1) (s.N + KA + 1 + KC) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_union, Finset.mem_singleton]; omega
    have hd1 : Disjoint (Finset.Ioc s.N (s.N + KA)) {s.N + KA + 1} := by
      simp [Finset.disjoint_singleton_right]
    have hd2 : Disjoint (Finset.Ioc s.N (s.N + KA) ∪ {s.N + KA + 1})
        (Finset.Ioc (s.N + KA + 1) (s.N + KA + 1 + KC)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_Ioc, Finset.mem_singleton] at hx1 hx2; omega
    rw [hIoc, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
    have hA : ∑ m ∈ Finset.Ioc s.N (s.N + KA), (1 - counterexampleRad m) = (KA : ℝ) * δM := by
      have hcongr : ∀ m ∈ Finset.Ioc s.N (s.N + KA), 1 - counterexampleRad m = δM := fun m hm ↦ by
        simp only [Finset.mem_Ioc] at hm; rw [hrad_next m (by omega)]
        dsimp [lapNextRad]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; ring
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ioc,
        show s.N + KA - s.N = KA by omega, nsmul_eq_mul]
    have hB : 1 - counterexampleRad (s.N + KA + 1) = δL := by
      rw [hrad_next (s.N + KA + 1) (by omega)]
      dsimp [lapNextRad]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]; ring
    have hC : ∑ m ∈ Finset.Ioc (s.N + KA + 1) (s.N + KA + 1 + KC),
        (1 - counterexampleRad m) = (KC : ℝ) * δM := by
      have hcongr : ∀ m ∈ Finset.Ioc (s.N + KA + 1) (s.N + KA + 1 + KC),
          1 - counterexampleRad m = δM := fun m hm ↦ by
        simp only [Finset.mem_Ioc] at hm; rw [hrad_next m (by omega)]
        dsimp [lapNextRad]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; ring
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ioc,
        show s.N + KA + 1 + KC - (s.N + KA + 1) = KC by omega, nsmul_eq_mul]
    rw [hA, hB, hC]
  rw [hN1, hsum_eq]
  have h9M : 9 / M ≤ δL := by
    have hδL2 : δL * L ^ 2 ≤ 2 := by
      have := exp_ge_cube_div_six (by linarith : (0 : ℝ) ≤ L)
      rw [show δL = (Real.exp L)⁻¹ by exact Real.exp_neg L, inv_mul_eq_div,
        div_le_iff₀ (Real.exp_pos L)]; nlinarith
    have hMh2 : (10 : ℝ) ^ 6 ≤ M * h ^ 2 :=
      (div_le_iff₀ (pow_pos hh_pos 2)).mp (lapM_ge_div_h_sq k s)
    have hh2_eq : h ^ 2 = δL * (δL * L ^ 2) := by change (δL * L) ^ 2 = _; ring
    rw [div_le_iff₀ hM_pos]
    have h1 : (10 : ℝ) ^ 6 * δL ≤ M * δL * (δL * (δL * L ^ 2)) := by
      rw [← hh2_eq]; nlinarith [Real.exp_pos (-L)]
    have h2 : M * δL * (δL * (δL * L ^ 2)) ≤ 2 * (M * δL * δL) := by
      have hnn : 0 ≤ M * δL * δL := by positivity
      calc M * δL * (δL * (δL * L ^ 2)) = (M * δL * δL) * (δL * L ^ 2) := by ring
        _ ≤ (M * δL * δL) * 2 := mul_le_mul_of_nonneg_left hδL2 hnn
        _ = 2 * (M * δL * δL) := by ring
    have h4 : (10 : ℝ) ^ 6 ≤ 2 * (M * δL) := by nlinarith [Real.exp_pos (-L)]
    linarith
  have hKA_d : (KA : ℝ) * δM ≤ 7 / M := hp.2.1
  have hKC_d : (KC : ℝ) * δM ≤ 2 / M := hp.2.2.2.2.2.1
  have hsum9 : (7 / M : ℝ) + 2 / M = 9 / M := by ring
  linarith
private lemma geom_half_sum_le (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
  rw [show (((1 / 2 : ℝ) ^ n - 1) / (1 / 2 - 1) : ℝ) = 2 * (1 - (1 / 2 : ℝ) ^ n) by ring]; linarith
private lemma lapTail_sum_le (k M : ℕ) :
    ∑ m ∈ Finset.Ioc (lapSeq k).N M, (1 - counterexampleRad m) ≤
      4 * Real.exp (-(lapL k (lapSeq k))) := by
  have hmem_rad : ∀ m, counterexampleRad m ∈ Set.Ioo (0 : ℝ) 1 := fun m ↦
    (lapSeq m).hmem m (le_lapSeq_N m)
  have h1 : ∑ m ∈ Finset.Ioc (lapSeq k).N M, (1 - counterexampleRad m) ≤
      ∑ m ∈ Finset.Ioc (lapSeq k).N (lapSeq (k + M)).N, (1 - counterexampleRad m) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ioc_subset_Ioc_right ((le_lapSeq_N (k + M)).trans' (by omega)))
      fun m _ _ ↦ sub_nonneg.mpr (hmem_rad m).2.le
  have hsplit : ∀ j, ∑ m ∈ Finset.Ioc (lapSeq k).N (lapSeq (k + j)).N, (1 - counterexampleRad m) =
      ∑ i ∈ Finset.range j,
        ∑ m ∈ Finset.Ioc (lapSeq (k + i)).N (lapSeq (k + i + 1)).N, (1 - counterexampleRad m) := by
    intro j; induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hle := lapSeq_N_mono.monotone (Nat.le_add_right k j)
      have hlt := (lapSeq_N_lt (k + j)).le
      have hun : Finset.Ioc (lapSeq k).N (lapSeq (k + j + 1)).N =
          Finset.Ioc (lapSeq k).N (lapSeq (k + j)).N ∪
            Finset.Ioc (lapSeq (k + j)).N (lapSeq (k + j + 1)).N := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ioc (lapSeq k).N (lapSeq (k + j)).N)
          (Finset.Ioc (lapSeq (k + j)).N (lapSeq (k + j + 1)).N) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Ioc] at hx1 hx2; omega
      rw [show k + (j + 1) = k + j + 1 by omega, hun, Finset.sum_union hdisj]
  have hshift : ∀ j, Real.exp (-(lapL (k + j) (lapSeq (k + j)))) ≤
      (1 / 2 : ℝ) ^ j * Real.exp (-(lapL k (lapSeq k))) := by
    intro j; induction j with
    | zero => simp
    | succ j ih =>
      have hL : lapL (k + j) (lapSeq (k + j)) + 1 ≤ lapL (k + j + 1) (lapSeq (k + j + 1)) := by
        simpa [lapSeq, stepLap] using lapL_ge_prev (k + j + 1) (lapSeq (k + j + 1))
      have he1 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 1) two_pos]
        linarith [Real.exp_one_gt_d9]
      have hstep : Real.exp (-(lapL (k + j + 1) (lapSeq (k + j + 1)))) ≤
          (1 / 2 : ℝ) * Real.exp (-(lapL (k + j) (lapSeq (k + j)))) :=
        (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith) :
          Real.exp (-(lapL (k + j + 1) (lapSeq (k + j + 1)))) ≤
            Real.exp (-1) * Real.exp (-(lapL (k + j) (lapSeq (k + j))))).trans
          (mul_le_mul_of_nonneg_right he1 (Real.exp_pos _).le)
      rw [show k + (j + 1) = (k + j) + 1 by omega, pow_succ', mul_assoc]
      exact hstep.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  rw [hsplit M] at h1
  have h2 : ∑ i ∈ Finset.range M,
      ∑ m ∈ Finset.Ioc (lapSeq (k + i)).N (lapSeq (k + i + 1)).N, (1 - counterexampleRad m) ≤
      ∑ i ∈ Finset.range M, (2 * Real.exp (-(lapL k (lapSeq k)))) * (1 / 2 : ℝ) ^ i :=
    Finset.sum_le_sum fun i _ ↦ by linarith [lapSeq_one_sub_sum (k + i), hshift i]
  calc ∑ m ∈ Finset.Ioc (lapSeq k).N M, (1 - counterexampleRad m)
      ≤ (2 * Real.exp (-(lapL k (lapSeq k)))) * ∑ i ∈ Finset.range M, (1 / 2 : ℝ) ^ i :=
        (h1.trans h2).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * Real.exp (-(lapL k (lapSeq k)))) * 2 :=
        mul_le_mul_of_nonneg_left (geom_half_sum_le M) (by positivity)
    _ = 4 * Real.exp (-(lapL k (lapSeq k))) := by ring
private lemma lapScale_half (k : ℕ) :
    lapH (k + 1) (lapSeq (k + 1)) /
        (10 * lipConst (lapSeq (k + 1)).rad (lapSeq (k + 1)).N) ≤
      (1 / 2 : ℝ) * (lapH k (lapSeq k) / (10 * lipConst (lapSeq k).rad (lapSeq k).N)) := by
  have hmem : ∀ m, counterexampleRad m ∈ Set.Ioo (0 : ℝ) 1 := fun m ↦
    (lapSeq m).hmem m (le_lapSeq_N m)
  have hC_le : lipConst (lapSeq k).rad (lapSeq k).N ≤
      lipConst (lapSeq (k + 1)).rad (lapSeq (k + 1)).N := by
    have hcon : ∀ j, lipConst counterexampleRad (lapSeq j).N =
        lipConst (lapSeq j).rad (lapSeq j).N := fun j ↦
      Finset.prod_congr rfl fun i hi ↦ by
        rw [counterexampleRad_eq j i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    rw [← hcon k, ← hcon (k + 1)]; exact lipConst_mono (lapSeq_N_lt k).le fun i _ ↦ hmem i
  set L0 := lapL k (lapSeq k); set L1 := lapL (k + 1) (lapSeq (k + 1)); set t := L1 - L0
  have hL0 := lapL_ge_100 k (lapSeq k)
  have ht1 : 1 ≤ t := by
    have hprev := lapL_ge_prev (k + 1) (lapSeq (k + 1)); change L0 + 1 ≤ L1 at hprev; linarith
  have hexp_t : (1 + t / 100) * 2 ≤ Real.exp t := by
    have := exp_ge_cube_div_six (by linarith : (0 : ℝ) ≤ t); nlinarith [sq_nonneg t]
  have hH_half : lapH (k + 1) (lapSeq (k + 1)) ≤ (1 / 2 : ℝ) * lapH k (lapSeq k) := by
    have hratio : L1 / L0 ≤ 1 + t / 100 := by
      rw [div_le_iff₀ (by linarith : 0 < L0)]; have : L1 = L0 + t := by dsimp [t]; ring
      nlinarith
    have hrew : Real.exp (-L1) * L1 = (L1 / L0) * Real.exp (-t) * (Real.exp (-L0) * L0) := by
      rw [show -L1 = -t + (-L0) by dsimp [t]; ring, Real.exp_add]
      field_simp [show L0 ≠ 0 by linarith]
    have hfac : (L1 / L0) * Real.exp (-t) ≤ 1 / 2 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos t)]; linarith
    dsimp [lapH]; rw [hrew]; exact mul_le_mul_of_nonneg_right hfac (by positivity)
  have hC0 : 0 < 10 * lipConst (lapSeq k).rad (lapSeq k).N :=
    mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (one_le_lipConst (lapSeq k).hmem))
  have hC1 : 0 < 10 * lipConst (lapSeq (k + 1)).rad (lapSeq (k + 1)).N :=
    mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (one_le_lipConst (lapSeq (k + 1)).hmem))
  calc lapH (k + 1) (lapSeq (k + 1)) / (10 * lipConst (lapSeq (k + 1)).rad (lapSeq (k + 1)).N)
      ≤ ((1 / 2 : ℝ) * lapH k (lapSeq k)) /
          (10 * lipConst (lapSeq (k + 1)).rad (lapSeq (k + 1)).N) :=
        div_le_div_of_nonneg_right hH_half hC1.le
    _ ≤ ((1 / 2 : ℝ) * lapH k (lapSeq k)) / (10 * lipConst (lapSeq k).rad (lapSeq k).N) :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (lapH_pos k (lapSeq k)).le)
          hC0 (by linarith)
    _ = (1 / 2 : ℝ) * (lapH k (lapSeq k) / (10 * lipConst (lapSeq k).rad (lapSeq k).N)) := by ring
private lemma counterexampleRad_not_summable_frostman :
    ¬ Summable (fun n ↦ (1 - counterexampleRad n) * Real.log (1 / (1 - counterexampleRad n))) := by
  intro hsum
  have hr_mem : ∀ n, counterexampleRad n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦
    (lapSeq n).hmem n (le_lapSeq_N n)
  have hnn : ∀ n, 0 ≤ (1 - counterexampleRad n) * Real.log (1 / (1 - counterexampleRad n)) :=
    fun n ↦ mul_nonneg (sub_nonneg.mpr (hr_mem n).2.le)
      (Real.log_nonneg ((one_le_div (sub_pos.mpr (hr_mem n).2)).mpr (by linarith [(hr_mem n).1])))
  have hstep_ge : ∀ k : ℕ, (k : ℝ) ≤ ferreiraAngle counterexampleRad (lapSeq k).N := by
    intro k; induction k with
    | zero => simp only [Nat.cast_zero]; exact Finset.sum_nonneg fun i _ ↦ hnn i
    | succ k ih =>
      rw [ferreiraAngle_congr (counterexampleRad_eq (k + 1)) (lapSeq (k + 1)).N le_rfl]
      have h2 := lapAngle_phaseC k (lapSeq k) (lapKC k (lapSeq k)) le_rfl
      have h3 : ferreiraAngle counterexampleRad (lapSeq k).N ≤
          ferreiraAngle (lapNextRad k (lapSeq k)) ((lapSeq k).N + lapKA k (lapSeq k) + 1) := by
        rw [ferreiraAngle_congr (counterexampleRad_eq (k + 1)) (lapSeq k).N (lapSeq_N_lt k).le]
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun i hi _ ↦ ?_
        have hi_le : i ≤ (lapSeq (k + 1)).N := by
          have := Finset.mem_range.mp hi; dsimp [lapSeq, stepLap, LapState.N] at *; omega
        change 0 ≤ (1 - (lapSeq (k + 1)).rad i) * Real.log (1 / (1 - (lapSeq (k + 1)).rad i))
        rw [← counterexampleRad_eq (k + 1) i hi_le]; exact hnn i
      have hKC_ge : (1 : ℝ) ≤ (lapKC k (lapSeq k) : ℝ) *
          (Real.exp (-(lapM k (lapSeq k))) * lapM k (lapSeq k)) :=
        (lap_params_bounds k (lapSeq k)).2.2.2.1
      change (k + 1 : ℕ) ≤ ferreiraAngle (lapNextRad k (lapSeq k))
        ((lapSeq k).N + lapKA k (lapSeq k) + 1 + lapKC k (lapSeq k))
      push_cast; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt
    (∑' i, (1 - counterexampleRad i) * Real.log (1 / (1 - counterexampleRad i)))
  have hle : ferreiraAngle counterexampleRad (lapSeq k).N ≤
      ∑' i, (1 - counterexampleRad i) * Real.log (1 / (1 - counterexampleRad i)) :=
    hsum.sum_le_tsum (Finset.range ((lapSeq k).N + 1)) fun i _ ↦ hnn i
  linarith [hstep_ge k]
private lemma counterexampleRad_summable_one_sub : Summable (fun n ↦ 1 - counterexampleRad n) := by
  have hr_mem : ∀ n, counterexampleRad n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦
    (lapSeq n).hmem n (le_lapSeq_N n)
  refine summable_of_sum_range_le (fun n ↦ sub_nonneg.mpr (hr_mem n).2.le)
    (c := (1 - counterexampleRad 0) + 4 * Real.exp (-(lapL 0 (lapSeq 0)))) fun n ↦ ?_
  cases n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    have : 0 ≤ 1 - counterexampleRad 0 := sub_nonneg.mpr (hr_mem 0).2.le; positivity
  | succ m =>
    have hsplit : Finset.range (m + 1) = {0} ∪ Finset.Ioc 0 m := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioc]
      omega
    rw [hsplit, Finset.sum_union (by simp), Finset.sum_singleton]
    have htail : ∑ x ∈ Finset.Ioc 0 m, (1 - counterexampleRad x) ≤
        4 * Real.exp (-(lapL 0 (lapSeq 0))) := by
      simpa [lapSeq, initLapState, LapState.N] using lapTail_sum_le 0 m
    linarith
private lemma counterexampleRad_boundary_limit :
    ∃ L : ℂ, ‖L‖ = 1 ∧
      Tendsto (fun n ↦ forwardComp (ferreiraStepMap counterexampleRad) n 1) atTop (𝓝 L) ∧
      ∀ k : ℕ, ‖L - forwardComp (ferreiraStepMap counterexampleRad) (lapSeq k).N 1‖ ≤
        (1 / 2 : ℝ) ^ k := by
  let r := counterexampleRad
  have hr_mem : ∀ n, r n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦ (lapSeq n).hmem n (le_lapSeq_N n)
  let w : ℕ → ℂ := fun n ↦ forwardComp (ferreiraStepMap r) n 1
  have hlap_w : ∀ k, ∀ n, (lapSeq k).N ≤ n → n ≤ (lapSeq (k + 1)).N →
      ‖w n - w (lapSeq k).N‖ ≤ (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ k := fun k n hn1 hn2 ↦ by
    have htr := (lap_track k (lapSeq k) (mem_closedBall_zero_iff.mpr norm_one.le) (by
      rw [(lapPhi_spec (lapSeq k)).1, sub_self, norm_zero]
      exact div_nonneg (lapH_pos k (lapSeq k)).le (by norm_num))).1 n hn1 hn2
    rw [show w n = forwardComp (ferreiraStepMap (lapNextRad k (lapSeq k))) n 1 from
        iter_congr (counterexampleRad_eq (k + 1)) n hn2 1,
      show w (lapSeq k).N = forwardComp (ferreiraStepMap (lapSeq k).rad) (lapSeq k).N 1 from
        iter_congr (counterexampleRad_eq k) (lapSeq k).N le_rfl 1]
    calc ‖forwardComp (ferreiraStepMap (lapNextRad k (lapSeq k))) n 1 -
            forwardComp (ferreiraStepMap (lapSeq k).rad) (lapSeq k).N 1‖
        ≤ 9 / lapL k (lapSeq k) := htr
      _ ≤ 9 / (100 * (2 : ℝ) ^ k) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (lapL_ge_pow k (lapSeq k))
      _ ≤ (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ k := by
          rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [pow_pos (two_pos : (0 : ℝ) < 2) k]
  have htail_w : ∀ k, ∀ n ≥ (lapSeq k).N, ‖w n - w (lapSeq k).N‖ ≤ (1 / 2 : ℝ) ^ k := by
    intro k n hn
    have hchain : ∀ t, ‖w (lapSeq (k + t)).N - w (lapSeq k).N‖ ≤
        ∑ i ∈ Finset.range t, (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ (k + i) := fun t ↦ by
      induction t with
      | zero => simp
      | succ t iht =>
        rw [Finset.sum_range_succ, show k + (t + 1) = k + t + 1 by omega]
        have htri := norm_add_le
          (w (lapSeq (k + t + 1)).N - w (lapSeq (k + t)).N)
          (w (lapSeq (k + t)).N - w (lapSeq k).N)
        rw [sub_add_sub_cancel] at htri
        linarith [hlap_w (k + t) (lapSeq (k + t + 1)).N (lapSeq_N_lt _).le le_rfl]
    have hex : ∃ j, n ≤ (lapSeq (k + j + 1)).N := ⟨n, (le_lapSeq_N (k + n + 1)).trans' (by omega)⟩
    classical
    let j := Nat.find hex
    have hj_hi : n ≤ (lapSeq (k + j + 1)).N := Nat.find_spec hex
    have hj_lo : (lapSeq (k + j)).N ≤ n := by
      cases hj0 : j with
      | zero => simpa using hn
      | succ j' =>
        have hlt : ¬ n ≤ (lapSeq (k + j' + 1)).N := Nat.find_min hex (by omega : j' < j)
        rw [show k + (j' + 1) = k + j' + 1 by omega]; omega
    have htri := norm_add_le (w n - w (lapSeq (k + j)).N) (w (lapSeq (k + j)).N - w (lapSeq k).N)
    rw [sub_add_sub_cancel] at htri
    have hsum_le : ∑ i ∈ Finset.range (j + 1), (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ (k + i) ≤
        (1 / 2 : ℝ) ^ k := by
      rw [show ∑ i ∈ Finset.range (j + 1), (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ (k + i) =
          ((1 / 10 : ℝ) * (1 / 2 : ℝ) ^ k) * ∑ i ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_add]; ring]
      nlinarith [geom_half_sum_le (j + 1), pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]
    rw [Finset.sum_range_succ] at hsum_le
    linarith [hchain j, hlap_w (k + j) n hj_lo hj_hi]
  have hw_cauchy : CauchySeq w := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε two_pos) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨(lapSeq k).N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have htri := norm_add_le (w m - w (lapSeq k).N) (w (lapSeq k).N - w n)
    rw [sub_add_sub_cancel, norm_sub_rev (w (lapSeq k).N) (w n)] at htri
    linarith [htail_w k m hm, htail_w k n hn]
  obtain ⟨L, hL_tend⟩ := cauchySeq_tendsto_of_complete hw_cauchy
  have hL_norm : ‖L‖ = 1 := by
    have h1 : Tendsto (fun n ↦ ‖w n‖) atTop (𝓝 ‖L‖) :=
      (continuous_norm.continuousAt.tendsto).comp hL_tend
    rw [show (fun n ↦ ‖w n‖) = fun _ ↦ (1 : ℝ) from
      funext fun n ↦ norm_forwardComp_ferreiraStepMap_eq_one (fun i _ ↦ hr_mem i) norm_one] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  exact ⟨L, hL_norm, hL_tend, fun k ↦
    le_of_tendsto ((continuous_norm.continuousAt.tendsto).comp (hL_tend.sub tendsto_const_nhds))
      (eventually_atTop.mpr ⟨(lapSeq k).N, htail_w k⟩)⟩
private lemma counterexampleRad_radial_limit {B : ℂ → ℂ} {L : ℂ}
    (hloc : TendstoLocallyUniformlyOn (forwardComp (ferreiraStepMap counterexampleRad)) B
      atTop (ball (0 : ℂ) 1))
    (hL_close : ∀ k : ℕ, ‖L - forwardComp (ferreiraStepMap counterexampleRad) (lapSeq k).N 1‖ ≤
      (1 / 2 : ℝ) ^ k) :
    Tendsto (fun ρ : ℝ ↦ B (ρ : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 L) := by
  let r := counterexampleRad
  have hr_mem : ∀ n, r n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦ (lapSeq n).hmem n (le_lapSeq_N n)
  let a : ℕ → ℝ := fun k ↦ lapH k (lapSeq k) / (10 * lipConst (lapSeq k).rad (lapSeq k).N)
  have ha_pos : ∀ k, 0 < a k := fun k ↦ div_pos (lapH_pos k (lapSeq k))
    (mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (one_le_lipConst (lapSeq k).hmem)))
  have ha_pow : ∀ k, a k ≤ (1 / 2 : ℝ) ^ k * a 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_assoc]; exact (lapScale_half k).trans (by nlinarith)
  have ha0_lt1 : a 0 < 1 := by
    have h1 := lapH_le_small 0 (lapSeq 0); have h2 := one_le_lipConst (lapSeq 0).hmem
    dsimp [a]; rw [div_lt_one (by linarith)]; linarith
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 3))
    (by norm_num : (1 / 2 : ℝ) < 1)
  filter_upwards [Ioo_mem_nhdsLT (by linarith [ha_pos k₀] : 1 - a k₀ < 1)] with ρ hρ
  have ha_k0_le : a k₀ ≤ a 0 := (ha_pow k₀).trans
    (mul_le_of_le_one_left (ha_pos 0).le (pow_le_one₀ (by norm_num) (by norm_num)))
  have hρ_pos : 0 < ρ := by linarith [hρ.1]
  have hρ_ball : (ρ : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hρ_pos.le]; exact hρ.2
  have hρ_cb : (ρ : ℂ) ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hρ_ball
  have hex_k : ∃ m, a (m + 1) ≤ 1 - ρ := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one
      (div_pos (sub_pos.mpr hρ.2) (ha_pos 0)) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨m, (ha_pow (m + 1)).trans ?_⟩
    have hle : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ m :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m)
    nlinarith [(lt_div_iff₀ (ha_pos 0)).mp hm, ha_pos 0]
  classical
  let k := Nat.find hex_k
  have hk_lo : a (k + 1) ≤ 1 - ρ := Nat.find_spec hex_k
  have hk_hi : 1 - ρ < a k := by
    cases hk0 : k with
    | zero => linarith [hρ.1]
    | succ k' => exact lt_of_not_ge (Nat.find_min hex_k (by omega : k' < k))
  have hk_ge : k₀ ≤ k := by
    by_contra hlt; push Not at hlt
    have ha_mono : Antitone a := antitone_nat_of_succ_le fun m ↦
      (lapScale_half m).trans (by linarith [ha_pos m])
    linarith [ha_mono (Nat.succ_le_of_lt hlt), hρ.1]
  have hstart_ρ : ‖forwardComp (ferreiraStepMap (lapSeq k).rad) (lapSeq k).N (ρ : ℂ) -
      Complex.exp ((lapPhi (lapSeq k) : ℂ) * Complex.I)‖ ≤ lapH k (lapSeq k) / 10 := by
    rw [(lapPhi_spec (lapSeq k)).1]
    have hlip := lipschitz_iter (lapSeq k).N (lapSeq k).hmem
      hρ_cb (mem_closedBall_zero_iff.mpr norm_one.le)
    rw [show ‖(ρ : ℂ) - 1‖ = 1 - ρ by
      rw [show (ρ : ℂ) - 1 = (((ρ - 1 : ℝ)) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [hρ.2])]; ring] at hlip
    have hC_pos : 0 < 10 * lipConst (lapSeq k).rad (lapSeq k).N :=
      mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (one_le_lipConst (lapSeq k).hmem))
    linarith [(lt_div_iff₀ hC_pos).mp hk_hi]
  have htrack_ρ := (lap_track k (lapSeq k) hρ_cb hstart_ρ).1 (lapSeq (k + 1)).N
    (lapSeq_N_lt k).le le_rfl
  have hmid_ρ : ‖forwardComp (ferreiraStepMap r) (lapSeq (k + 1)).N (ρ : ℂ) -
      forwardComp (ferreiraStepMap r) (lapSeq k).N 1‖ ≤ (1 / 2 : ℝ) ^ k := by
    rw [show forwardComp (ferreiraStepMap r) (lapSeq (k + 1)).N (ρ : ℂ) =
        forwardComp (ferreiraStepMap (lapNextRad k (lapSeq k))) (lapSeq (k + 1)).N (ρ : ℂ) from
        iter_congr (counterexampleRad_eq (k + 1)) (lapSeq (k + 1)).N le_rfl _,
      show forwardComp (ferreiraStepMap r) (lapSeq k).N 1 =
          forwardComp (ferreiraStepMap (lapSeq k).rad) (lapSeq k).N 1 from
        iter_congr (counterexampleRad_eq k) (lapSeq k).N le_rfl 1,
      ← (lapPhi_spec (lapSeq k)).1]
    have htri := norm_add_le
      (forwardComp (ferreiraStepMap (lapNextRad k (lapSeq k))) (lapSeq (k + 1)).N (ρ : ℂ) -
        forwardComp (ferreiraStepMap (lapSeq k).rad) (lapSeq k).N (ρ : ℂ))
      (forwardComp (ferreiraStepMap (lapSeq k).rad) (lapSeq k).N (ρ : ℂ) -
        Complex.exp ((lapPhi (lapSeq k) : ℂ) * Complex.I))
    rw [sub_add_sub_cancel] at htri
    have hL100 := lapL_ge_100 k (lapSeq k)
    have h9L : 9 / lapL k (lapSeq k) ≤ (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ k := by
      calc 9 / lapL k (lapSeq k) ≤ 9 / (100 * (2 : ℝ) ^ k) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (lapL_ge_pow k (lapSeq k))
        _ ≤ (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ k := by
            rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            linarith [pow_pos (two_pos : (0 : ℝ) < 2) k]
    have hh10 : lapH k (lapSeq k) / 10 ≤ (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ k := by
      have h2 : 6 / (lapL k (lapSeq k)) ^ 2 ≤ 9 / lapL k (lapSeq k) := by
        rw [div_le_div_iff₀ (pow_pos (by linarith) 2) (by linarith)]; nlinarith
      have h3 : lapH k (lapSeq k) ≤ (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ k :=
        (lapH_le k (lapSeq k)).trans (h2.trans h9L)
      linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]
  have htail_ρ : ‖B (ρ : ℂ) - forwardComp (ferreiraStepMap r) (lapSeq (k + 1)).N (ρ : ℂ)‖ ≤
      (1 / 2 : ℝ) ^ (k + 1) := by
    refine le_of_tendsto ((continuous_norm.continuousAt.tendsto).comp
      ((hloc.tendsto_at hρ_ball).sub tendsto_const_nhds))
      (eventually_atTop.mpr ⟨(lapSeq (k + 1)).N, fun m hm ↦ ?_⟩)
    have hnorm_ρ : ‖(ρ : ℂ)‖ = ρ := Complex.norm_of_nonneg hρ_pos.le
    have h1 := norm_forwardComp_ferreiraStepMap_sub_le_sum hr_mem hm (hnorm_ρ.symm ▸ hρ.2)
    rw [hnorm_ρ] at h1
    set C1 := lipConst (lapSeq (k + 1)).rad (lapSeq (k + 1)).N
    set L1 := lapL (k + 1) (lapSeq (k + 1)); set δ1 := Real.exp (-L1)
    have hC1_pos : 0 < C1 := lt_of_lt_of_le zero_lt_one (one_le_lipConst (lapSeq (k + 1)).hmem)
    have hL1_pos : 0 < L1 := by linarith [lapL_ge_100 (k + 1) (lapSeq (k + 1))]
    have hδ1_pos : 0 < δ1 := Real.exp_pos (-L1)
    have h3 : (2 / (1 - ρ)) * (4 * δ1) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      calc (2 / (1 - ρ)) * (4 * δ1) = 8 * δ1 / (1 - ρ) := by ring
        _ ≤ 8 * δ1 / (δ1 * L1 / (10 * C1)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hk_lo
        _ = 80 * C1 / L1 := by field_simp [hδ1_pos.ne', hL1_pos.ne', hC1_pos.ne']; ring
        _ ≤ 80 * C1 / (100 * (2 : ℝ) ^ (k + 1) * C1) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (lapL_ge_lip (k + 1) (lapSeq (k + 1)))
        _ = (80 / 100 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by
            rw [one_div_pow]
            field_simp [hC1_pos.ne', (pow_pos (two_pos : (0 : ℝ) < 2) (k + 1)).ne']
        _ ≤ (1 / 2 : ℝ) ^ (k + 1) := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (k + 1)]
    exact h1.trans ((mul_le_mul_of_nonneg_left (lapTail_sum_le (k + 1) m)
      (div_nonneg zero_le_two (sub_nonneg.mpr hρ.2.le))).trans h3)
  rw [dist_eq_norm]
  have htri1 := norm_add_le
    (B (ρ : ℂ) - forwardComp (ferreiraStepMap r) (lapSeq (k + 1)).N (ρ : ℂ))
    (forwardComp (ferreiraStepMap r) (lapSeq (k + 1)).N (ρ : ℂ) - L)
  have htri2 := norm_add_le
    (forwardComp (ferreiraStepMap r) (lapSeq (k + 1)).N (ρ : ℂ) -
      forwardComp (ferreiraStepMap r) (lapSeq k).N 1)
    (forwardComp (ferreiraStepMap r) (lapSeq k).N 1 - L)
  rw [sub_add_sub_cancel] at htri1 htri2
  rw [norm_sub_rev (forwardComp (ferreiraStepMap r) (lapSeq k).N 1) L] at htri2
  have hpow_le : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ k₀ :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_ge
  have hpow_succ : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
  linarith [hL_close k]
/-- Compiling counterexample disproving the unguarded boundary-divergence claim for Ferreira's
Blaschke step sequence: there exist `r : ℕ → ℝ` in `(0, 1)` satisfying `∑ (1 - r_n) < ∞` and
`∑ (1 - r_n) log (1 / (1 - r_n)) = ∞`, a holomorphic limit `B : ℂ → ℂ` of the forward iterates
`forwardComp (ferreiraStepMap r)`, and a unimodular limit `L : ℂ` (`‖L‖ = 1`) such that both
`forwardComp (ferreiraStepMap r) n 1 → L` and the radial limit `B(ρ) → L` as `ρ → 1⁻`. -/
theorem exists_counterexample_ferreira_thm_ex :
    ∃ (r : ℕ → ℝ) (B : ℂ → ℂ) (L : ℂ),
      ‖L‖ = 1 ∧
      (∀ n, r n ∈ Set.Ioo (0 : ℝ) 1) ∧
      Summable (fun n ↦ 1 - r n) ∧
      ¬ Summable (fun n ↦ (1 - r n) * Real.log (1 / (1 - r n))) ∧
      TendstoLocallyUniformlyOn (forwardComp (ferreiraStepMap r)) B atTop (ball (0 : ℂ) 1) ∧
      Tendsto (fun n ↦ forwardComp (ferreiraStepMap r) n 1) atTop (𝓝 L) ∧
      Tendsto (fun ρ : ℝ ↦ B (ρ : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 L) := by
  have hr_mem : ∀ n, counterexampleRad n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦
    (lapSeq n).hmem n (le_lapSeq_N n)
  obtain ⟨B, _, _, _, _, _, hloc⟩ :=
    tendstoLocallyUniformlyOn_ferreira_forwardComp hr_mem counterexampleRad_summable_one_sub
  obtain ⟨L, hL_norm, hL_tend, hL_close⟩ := counterexampleRad_boundary_limit
  exact ⟨counterexampleRad, B, L, hL_norm, hr_mem, counterexampleRad_summable_one_sub,
    counterexampleRad_not_summable_frostman, hloc, hL_tend,
    counterexampleRad_radial_limit hloc hL_close⟩
end PhaseBAndLapConstruction
end Papers.arxiv_2206_00374
end
