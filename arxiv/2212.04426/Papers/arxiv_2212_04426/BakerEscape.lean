module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramanpreet Kaur, "Baker Domain for a
   transcendental skew-product", arXiv:2212.04426, https://arxiv.org/abs/2212.04426. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04426.BakerDomain

import PaperLib.Combinatorics.Analytic.AlgebraicSingularity
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Liouville

/-!
# Escape of the Baker Domain into the Absorbing Union

This module proves the inclusion $U \subseteq A = \bigcup_{n \in \mathbb{N}} F^{-n}(L)$ for the
Baker domain $U$ of `skewMap` from Section 2 of Ramanpreet Kaur, *Baker domain for a transcendental
skew-product* (`arXiv:2212.04426v1`, lines 115--116), under standard Lean axioms.

Because the paper's plurisubharmonic argument on $U \setminus A$ relies on non-plurisubharmonic
auxiliary functions and a broken inequality in Lemma 3 (`\label{l3}`), we establish $U \subseteq A$
directly by a one-variable complex-analytic escape argument for `skewSnd` (`w ↦ e^{-2w} + 2w + 1`):
Borel--Carathéodory bounds on the logarithmic derivative of `skewSnd^[n]` exclude persistent
$\mathrm{Re}(w_n) \le 1$, after which a cone estimate on `skewSnd^[k]` combined with
$z_m / w_m \to 1$ drives the orbit into `rightQuadrant ⊆ absorbingUnion`.

## Main declarations

* `Papers.arxiv_2212_04426.norm_deriv_skewSnd_ge_of_re_le_one`: derivative lower bound
  $2\sqrt{2} \le \|g'(w)\|$ whenever $\mathrm{Re}(g(w)) \le 1$.
* `Papers.arxiv_2212_04426.norm_logDeriv_skewSnd_iterate_le`: Borel--Carathéodory
  logarithmic-derivative estimate for holomorphic functions bounded below in norm by $1$ on a disk.
* `Papers.arxiv_2212_04426.exists_one_lt_re_skewSnd_iterate_of_mem_bakerDomain`: every point in
  `bakerDomain` eventually achieves $\mathrm{Re}(w_N) > 1$.
* `Papers.arxiv_2212_04426.cone_bound_skewSnd_iterate`: exponential real-part growth and linear
  cone bound $|\mathrm{Im}(w_k)| \le (|\mathrm{Im}(w_0)| + 1/4)\,\mathrm{Re}(w_k)$ for
  $\mathrm{Re}(w_0) > 1$.
* `Papers.arxiv_2212_04426.bakerDomain_subset_absorbingUnion`: proof of $U \subseteq A$.

## Source correspondence

* `main.tex`, Section 2, lines 115--116 (first inclusion of
  $U = A = \bigcup_{n \in \mathbb{N}} F^{-n}(L)$).

## Formalization notes

* None in this module; the direct escape proof bypasses the plurisubharmonic argument in lines
  118--154 of `arXiv:2212.04426v1`.
-/

public section
noncomputable section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2212_04426

/-! ### Derivative Lower Bound and Borel--Carathéodory Log-Derivative Estimate -/

private lemma hasDerivAt_skewSnd (w : ℂ) :
    HasDerivAt skewSnd (2 - 2 * Complex.exp (-2 * w)) w := by
  have hmul : HasDerivAt (fun ζ : ℂ ↦ (-2 : ℂ) * ζ) (-2) w := by
    simpa using (hasDerivAt_id w).const_mul (-2)
  have hlin : HasDerivAt (fun ζ : ℂ ↦ (2 : ℂ) * ζ) 2 w := by
    simpa using (hasDerivAt_id w).const_mul 2
  have hfun : HasDerivAt (fun ζ : ℂ ↦ Complex.exp (-2 * ζ) + 2 * ζ + 1)
      (2 - 2 * Complex.exp (-2 * w)) w :=
    ((hmul.cexp.add hlin).add_const 1).congr_deriv (by ring)
  exact hfun.congr_of_eventuallyEq (Eventually.of_forall skewSnd_def)

private lemma deriv_skewSnd (w : ℂ) :
    deriv skewSnd w = 2 - 2 * Complex.exp (-2 * w) :=
  (hasDerivAt_skewSnd w).deriv

/-- When $\mathrm{Re}(\mathrm{skewSnd}(w)) \le 1$, the derivative of `skewSnd` at $w$ satisfies
$2\sqrt{2} \le \|\mathrm{skewSnd}'(w)\|$. -/
theorem norm_deriv_skewSnd_ge_of_re_le_one {w : ℂ} (hw : (skewSnd w).re ≤ 1) :
    2 * Real.sqrt 2 ≤ ‖deriv skewSnd w‖ := by
  set u : ℂ := Complex.exp (-2 * w)
  have hu_norm : ‖u‖ = Real.exp (-2 * w.re) := by
    rw [Complex.norm_exp]
    simp [Complex.neg_re, Complex.re_ofNat]
  have hu_pos : 0 < ‖u‖ := by
    rw [hu_norm]
    exact Real.exp_pos _
  have hlog_u : Real.log ‖u‖ = -2 * w.re := by
    rw [hu_norm, Real.log_exp]
  have hskew_re : (skewSnd w).re = u.re + 2 * w.re + 1 := by
    rw [skewSnd_def]
    simp [u, Complex.add_re, Complex.mul_re]
  have hu_re_le : u.re ≤ Real.log ‖u‖ := by
    linarith
  have hlog_sq : 2 * Real.log ‖u‖ ≤ ‖u‖ ^ 2 - 1 := by
    have h2 : Real.log (‖u‖ ^ 2) = 2 * Real.log ‖u‖ := by
      rw [Real.log_pow]
      ring
    rw [← h2]
    exact Real.log_le_sub_one_of_pos (sq_pos_of_pos hu_pos)
  have hnorm_sq : 2 ≤ ‖1 - u‖ ^ 2 := by
    have hsq : ‖1 - u‖ ^ 2 = 1 - 2 * u.re + ‖u‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
      ring
    linarith
  have hsqrt : Real.sqrt 2 ≤ ‖1 - u‖ := by
    have hle := Real.sqrt_le_sqrt hnorm_sq
    rwa [Real.sqrt_sq (norm_nonneg _)] at hle
  have hderiv_eq : deriv skewSnd w = 2 * (1 - u) := by
    rw [deriv_skewSnd]
    dsimp only [u]
    ring
  rw [hderiv_eq, norm_mul, Complex.norm_ofNat]
  linarith

/-- Borel--Carathéodory logarithmic-derivative bound: if $f : \mathbb{C} \to \mathbb{C}$ is entire,
satisfies $1 \le \|f(w)\|$ on $B(w_0, R)$, and $2 \le \|f(w_0)\|$, then
$\|f'(w_0) / f(w_0)\| \le \frac{4}{R} \log \|f(w_0)\|$. -/
theorem norm_logDeriv_skewSnd_iterate_le {w₀ : ℂ} {R : ℝ} (hR : 0 < R) (f : ℂ → ℂ)
    (hf : Differentiable ℂ f) (hge : ∀ w ∈ Metric.ball w₀ R, 1 ≤ ‖f w‖)
    (hw₀ : 2 ≤ ‖f w₀‖) :
    ‖deriv f w₀ / f w₀‖ ≤ (4 / R) * Real.log ‖f w₀‖ := by
  have hfw₀_ne : f w₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hw₀
    linarith
  have hM_pos : 0 < Real.log ‖f w₀‖ := Real.log_pos (by linarith)
  let Q : ℂ → ℂ := fun x ↦ f (w₀ + x) / f w₀
  have hQ_diff : DifferentiableOn ℂ Q (Metric.ball 0 R) :=
    ((hf.comp (differentiable_id.const_add w₀)).div_const (f w₀)).differentiableOn
  have hQ_ne : ∀ x ∈ Metric.ball 0 R, Q x ≠ 0 := fun x hx ↦ by
    have hx' : w₀ + x ∈ Metric.ball w₀ R := by
      simpa [Metric.mem_ball, dist_eq_norm] using hx
    have h1 : 1 ≤ ‖f (w₀ + x)‖ := hge (w₀ + x) hx'
    have hne : f (w₀ + x) ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at h1
      linarith
    exact div_ne_zero hne hfw₀_ne
  have hQ0 : Q 0 = 1 := by
    simp [Q, div_self hfw₀_ne]
  let L : ℂ → ℂ := Complex.holomorphicLogOnBall Q 0
  have hL_exp : ∀ x ∈ Metric.ball 0 R, Complex.exp (L x) = Q x := fun x hx ↦
    Complex.exp_holomorphicLogOnBall hQ_diff hQ_ne (by simp [hQ0]) hx
  have hL_diff : DifferentiableOn ℂ L (Metric.ball 0 R) :=
    Complex.differentiableOn_holomorphicLogOnBall hQ_diff hQ_ne (by simp [hQ0])
  have hL0 : L 0 = 0 := Complex.holomorphicLogOnBall_zero Q 0
  have hdL_eq : deriv L 0 = deriv f w₀ / f w₀ := by
    have hL_at : DifferentiableAt ℂ L 0 :=
      hL_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))
    have hexpL : HasDerivAt (fun x ↦ Complex.exp (L x)) (deriv L 0) 0 := by
      simpa [hL0] using hL_at.hasDerivAt.cexp
    have hQ_deriv : HasDerivAt Q (deriv f w₀ / f w₀) 0 := by
      have hf_w₀ : HasDerivAt f (deriv f w₀) (w₀ + 0) := by
        simpa only [add_zero] using (hf w₀).hasDerivAt
      have hf_at : HasDerivAt (fun x ↦ f (w₀ + x)) (deriv f w₀ * 1) 0 :=
        hf_w₀.comp 0 ((hasDerivAt_id 0).const_add w₀)
      exact (hf_at.div_const (f w₀)).congr_deriv (by simp)
    have hev : Q =ᶠ[𝓝 0] fun x ↦ Complex.exp (L x) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR)] with x hx
      exact (hL_exp x hx).symm
    exact (hexpL.congr_of_eventuallyEq hev).unique hQ_deriv
  let ψ : ℂ → ℂ := fun x ↦ -L x
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 R) := hL_diff.neg
  have hψ0 : ψ 0 = 0 := by simp [ψ, hL0]
  have hψ_re : Set.MapsTo ψ (Metric.ball 0 R) {z | z.re ≤ Real.log ‖f w₀‖} := by
    intro x hx
    have hx' : w₀ + x ∈ Metric.ball w₀ R := by
      simpa [Metric.mem_ball, dist_eq_norm] using hx
    have h1 : 1 ≤ ‖f (w₀ + x)‖ := hge (w₀ + x) hx'
    have hnorm_exp : Real.exp (L x).re = ‖f (w₀ + x)‖ / ‖f w₀‖ := by
      rw [← Complex.norm_exp, hL_exp x hx, norm_div]
    have hre_eq : (L x).re = Real.log ‖f (w₀ + x)‖ - Real.log ‖f w₀‖ := by
      rw [← Real.log_exp (L x).re, hnorm_exp, Real.log_div (by linarith) (by linarith)]
    have hlog_nn : 0 ≤ Real.log ‖f (w₀ + x)‖ := Real.log_nonneg h1
    simp only [Set.mem_ofPred_eq, ψ, Complex.neg_re, hre_eq]
    linarith
  have hL_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) (R / 2), ‖L z‖ ≤ 2 * Real.log ‖f w₀‖ := by
    intro z hz
    have hznorm : ‖z‖ = R / 2 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hz_ball : z ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right, hznorm]
      linarith
    have hbc := Complex.borelCaratheodory_zero hM_pos hψ_diff hψ_re hR hz_ball hψ0
    have hsubR : R - R / 2 = R / 2 := by ring
    have hbound : 2 * Real.log ‖f w₀‖ * ‖z‖ / (R - ‖z‖) = 2 * Real.log ‖f w₀‖ := by
      rw [hznorm, hsubR]
      field_simp
    simpa [ψ, norm_neg, hbound] using hbc
  have hL_diffCl : DiffContOnCl ℂ L (Metric.ball 0 (R / 2)) := by
    have hsub : Metric.closedBall (0 : ℂ) (R / 2) ⊆ Metric.ball 0 R :=
      Metric.closedBall_subset_ball (half_lt_self hR)
    exact ⟨hL_diff.mono (Metric.ball_subset_ball (half_lt_self hR).le),
      hL_diff.continuousOn.mono (Metric.closure_ball_subset_closedBall.trans hsub)⟩
  have hderiv_bound := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hR)
    hL_diffCl hL_sphere
  have hdiv_eq : (2 * Real.log ‖f w₀‖) / (R / 2) = (4 / R) * Real.log ‖f w₀‖ := by
    field_simp
    norm_num
  rw [← hdL_eq]
  exact hderiv_bound.trans_eq hdiv_eq

/-! ### Log-Derivative Growth Contradiction on `bakerDomain` -/

private lemma five_halves_le_exp_one : (5 / 2 : ℝ) ≤ Real.exp 1 := by
  have hsum := Real.sum_le_exp_of_nonneg (zero_le_one' ℝ) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat] at hsum
  norm_num at hsum ⊢
  linarith

private lemma sq_le_hundred_mul_five_fourths_pow (k : ℕ) :
    (k : ℝ) ^ 2 ≤ 100 * (5 / 4 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k < 9
    · have hk_le : (k : ℝ) ≤ 8 := by exact_mod_cast (by omega : k ≤ 8)
      have hpow : (1 : ℝ) ≤ (5 / 4 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
      push_cast
      nlinarith
    · have hk9 : (9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 9 ≤ k)
      have hstep : ((k : ℝ) + 1) ^ 2 ≤ (5 / 4 : ℝ) * (k : ℝ) ^ 2 := by
        nlinarith
      have hpow : (5 / 4 : ℝ) ^ (k + 1) = (5 / 4 : ℝ) * (5 / 4 : ℝ) ^ k := by ring
      push_cast
      nlinarith

private lemma deriv_skewSnd_iterate_succ (n : ℕ) (w₀ : ℂ) :
    deriv (skewSnd^[n + 1]) w₀ = deriv skewSnd (skewSnd^[n] w₀) * deriv (skewSnd^[n]) w₀ := by
  have heq : (skewSnd^[n + 1]) = skewSnd ∘ (skewSnd^[n]) := Function.iterate_succ' skewSnd n
  rw [heq]
  exact (differentiable_skewSnd (skewSnd^[n] w₀)).hasDerivAt.comp w₀
    ((differentiable_skewSnd.iterate n w₀).hasDerivAt) |>.deriv

/-- Every point $p_0 \in U$ in the Baker domain has a forward iterate whose second coordinate
satisfies $\mathrm{Re}(\mathrm{skewSnd}^N(p_0.2)) > 1$. -/
theorem exists_one_lt_re_skewSnd_iterate_of_mem_bakerDomain {p₀ : ℂ × ℂ}
    (hp₀ : p₀ ∈ bakerDomain) : ∃ N : ℕ, 1 < (skewSnd^[N] p₀.2).re := by
  by_contra hnot
  push Not at hnot
  let z₀ : ℂ := p₀.1
  let w₀ : ℂ := p₀.2
  have hw₀_re : ∀ n : ℕ, (skewSnd^[n] w₀).re ≤ 1 := hnot
  obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.mp isFatouComponent_bakerDomain.isOpen p₀ hp₀
  let R : ℝ := r / 2
  have hR : 0 < R := half_pos hr
  let K : Set (ℂ × ℂ) := {z₀} ×ˢ Metric.closedBall w₀ R
  have hK_sub : K ⊆ bakerDomain := fun q ⟨hzq, hwq⟩ ↦ hball_sub <| Metric.mem_ball.mpr <| by
    have hz_eq : q.1 = z₀ := Set.mem_singleton_iff.mp hzq
    have h2 : dist q.2 p₀.2 ≤ r / 2 := Metric.mem_closedBall.mp hwq
    rw [Prod.dist_eq, hz_eq, dist_self z₀, max_eq_right dist_nonneg]
    linarith
  have hK_cpt : IsCompact K := isCompact_singleton.prod (isCompact_closedBall w₀ R)
  have hcoords := tendstoUniformlyOn_coords_of_embedCP2_oneOneZero
    isFatouComponent_bakerDomain.isOpen tendstoLocallyUniformlyOn_iterate_oneOneZero_bakerDomain
    hK_sub hK_cpt
  have hev_inv := (Metric.tendstoUniformlyOn_iff.mp hcoords.2.2.2.2) (1 / 100) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hcoords.1.and hev_inv)
  have hnorm_ge_100 : ∀ n ≥ N₀, ∀ w ∈ Metric.closedBall w₀ R, 100 ≤ ‖skewSnd^[n] w‖ :=
    fun n hn w hw ↦ by
      obtain ⟨hne, hinv⟩ := hN₀ n hn
      have hmem : (z₀, w) ∈ K := ⟨Set.mem_singleton z₀, hw⟩
      have hne2 : (skewMap^[n] (z₀, w)).2 ≠ 0 := (hne (z₀, w) hmem).2
      have hinv2 : dist (0 : ℂ) ((skewMap^[n] (z₀, w)).2)⁻¹ < 1 / 100 := hinv (z₀, w) hmem
      rw [skewMap_iterate_snd] at hne2 hinv2
      rw [dist_zero_left, norm_inv] at hinv2
      rw [inv_lt_comm₀ (norm_pos_iff.mpr hne2) (by norm_num)] at hinv2
      linarith
  let w : ℕ → ℂ := fun n ↦ skewSnd^[n] w₀
  let d : ℕ → ℝ := fun n ↦ ‖deriv (skewSnd^[n]) w₀‖
  let W : ℕ → ℝ := fun n ↦ ‖w n‖
  let D : ℕ → ℝ := fun n ↦ d n / W n
  let L : ℕ → ℝ := fun n ↦ Real.log (W n)
  have hderiv_step : ∀ n : ℕ, 2 * Real.sqrt 2 * d n ≤ d (n + 1) := fun n ↦ by
    have hre1 : (skewSnd (w n)).re ≤ 1 := by
      simpa only [w, Function.iterate_succ_apply'] using hw₀_re (n + 1)
    have hd_eq : d (n + 1) = ‖deriv skewSnd (w n)‖ * d n := by
      simp only [d, w, deriv_skewSnd_iterate_succ, norm_mul]
    rw [hd_eq]
    exact mul_le_mul_of_nonneg_right (norm_deriv_skewSnd_ge_of_re_le_one hre1) (norm_nonneg _)
  have hd_pos : ∀ n : ℕ, 0 < d n := fun n ↦ by
    induction n with
    | zero => simp [d]
    | succ n ih => exact (mul_pos (by positivity) ih).trans_le (hderiv_step n)
  have hsqrt_ge : (28 / 10 : ℝ) ≤ 2 * Real.sqrt 2 := by
    have h2 : (2 * Real.sqrt 2) ^ 2 = 8 := by
      calc
        (2 * Real.sqrt 2) ^ 2 = 4 * (Real.sqrt 2) ^ 2 := by ring
        _ = 4 * 2 := by rw [Real.sq_sqrt (by norm_num)]
        _ = 8 := by norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hd_step_rat : ∀ n : ℕ, (28 / 10 : ℝ) * d n ≤ d (n + 1) := fun n ↦
    (mul_le_mul_of_nonneg_right hsqrt_ge (norm_nonneg _)).trans (hderiv_step n)
  let C : ℝ := 4 / R
  have hC_pos : 0 < C := by positivity
  have hBC : ∀ n ≥ N₀, D n ≤ C * L n := fun n hn ↦ by
    have hball_ge : ∀ ζ ∈ Metric.ball w₀ R, 1 ≤ ‖skewSnd^[n] ζ‖ := fun ζ hζ ↦
      (by norm_num : (1 : ℝ) ≤ 100).trans
        (hnorm_ge_100 n hn ζ (Metric.ball_subset_closedBall hζ))
    have hw0_ge : 2 ≤ ‖skewSnd^[n] w₀‖ :=
      (by norm_num : (2 : ℝ) ≤ 100).trans
        (hnorm_ge_100 n hn w₀ (Metric.mem_closedBall_self hR.le))
    simpa only [D, d, L, W, w, norm_div] using norm_logDeriv_skewSnd_iterate_le hR (skewSnd^[n])
      (differentiable_skewSnd.iterate n) hball_ge hw0_ge
  have hW_ge : ∀ n ≥ N₀, 100 ≤ W n := fun n hn ↦
    hnorm_ge_100 n hn w₀ (Metric.mem_closedBall_self hR.le)
  have hD_pos : ∀ n ≥ N₀, 0 < D n := fun n hn ↦
    div_pos (hd_pos n) (by linarith [hW_ge n hn])
  have hD_growth : ∀ n ≥ N₀, (5 / 4 : ℝ) * D n ≤ D (n + 1) ∧
      ((18 / 211 : ℝ) * W n * D n ≤ D (n + 1) ∧ L (n + 1) ≤ (21 / 10 : ℝ) * W n ∨
        L (n + 1) ≤ L n + 1) := by
    intro n hn
    have hWn : 100 ≤ W n := hW_ge n hn
    have hWn1 : 100 ≤ W (n + 1) := hW_ge (n + 1) (by omega)
    let u : ℂ := Complex.exp (-2 * w n)
    let r_n : ℝ := ‖u‖
    have hrn_nn : 0 ≤ r_n := norm_nonneg u
    have hW_succ_le : W (n + 1) ≤ r_n + 2 * W n + 1 := by
      have hw_succ : w (n + 1) = u + 2 * w n + 1 := by
        dsimp only [w, u]; rw [Function.iterate_succ_apply', skewSnd_def]
      calc
        W (n + 1) = ‖u + 2 * w n + 1‖ := by rw [← hw_succ]
        _ ≤ ‖u + 2 * w n‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ (‖u‖ + ‖2 * w n‖) + 1 := by
          have h1 := norm_add_le u (2 * w n); simp only [norm_one]; linarith
        _ = r_n + 2 * W n + 1 := by simp only [r_n, W, norm_mul, Complex.norm_ofNat]
    by_cases hcase : r_n ≤ W n / 10
    · have hW_mul : W (n + 1) ≤ (211 / 100 : ℝ) * W n := by linarith
      have hD_next : (5 / 4 : ℝ) * D n ≤ D (n + 1) := by
        have hd1 : (28 / 10 : ℝ) * d n ≤ d (n + 1) := hd_step_rat n
        have hne : W n ≠ 0 := by linarith
        have hprod_le : (5 / 4 : ℝ) * D n * W (n + 1) ≤ d (n + 1) := by
          calc
            (5 / 4 : ℝ) * D n * W (n + 1)
                ≤ (5 / 4 : ℝ) * D n * ((211 / 100 : ℝ) * W n) := by gcongr
            _ = (5 * 211 / 400 : ℝ) * d n := by dsimp only [D]; field_simp [hne]; ring
            _ ≤ (28 / 10 : ℝ) * d n := by linarith [(hd_pos n).le]
            _ ≤ d (n + 1) := hd1
        exact (le_div_iff₀ (by linarith)).mpr hprod_le
      have hL_next : L (n + 1) ≤ L n + 1 := by
        have hlog_le : L (n + 1) ≤ Real.log ((211 / 100 : ℝ) * W n) :=
          Real.log_le_log (by linarith) hW_mul
        have hlog_split : Real.log ((211 / 100 : ℝ) * W n) = Real.log (211 / 100 : ℝ) + L n :=
          Real.log_mul (by norm_num) (by linarith)
        have hlog_211 : Real.log (211 / 100 : ℝ) ≤ 1 :=
          (Real.log_le_log (by norm_num) (by linarith [five_halves_le_exp_one])).trans_eq
            (Real.log_exp 1)
        linarith
      exact ⟨hD_next, Or.inr hL_next⟩
    · have hrn_gt : W n / 10 < r_n := lt_of_not_ge hcase
      have hrn_10 : 10 < r_n := by linarith
      have hW_mul : W (n + 1) ≤ (211 / 10 : ℝ) * r_n := by linarith
      have hderiv_lower : (9 / 5 : ℝ) * r_n ≤ ‖deriv skewSnd (w n)‖ := by
        have hrev : ‖2 * u‖ - ‖(2 : ℂ)‖ ≤ ‖2 * u - 2‖ := norm_sub_norm_le (2 * u) 2
        have heq_norm : ‖deriv skewSnd (w n)‖ = ‖2 * u - 2‖ := by
          rw [deriv_skewSnd, ← norm_neg (2 - 2 * u)]; congr 1; dsimp only [u]; ring
        have h2u : ‖2 * u‖ = 2 * r_n := by rw [norm_mul, Complex.norm_ofNat]
        rw [heq_norm]; simp only [Complex.norm_ofNat] at hrev; linarith
      have hd_lower : (9 / 5 : ℝ) * r_n * d n ≤ d (n + 1) := by
        have hd_eq : d (n + 1) = ‖deriv skewSnd (w n)‖ * d n := by
          simp only [d, w, deriv_skewSnd_iterate_succ, norm_mul]
        rw [hd_eq]; exact mul_le_mul_of_nonneg_right hderiv_lower (hd_pos n).le
      have hD_case2 : (18 / 211 : ℝ) * W n * D n ≤ D (n + 1) := by
        have hWn_ne : W n ≠ 0 := by linarith
        have hprod_le : (18 / 211 : ℝ) * W n * D n * W (n + 1) ≤ d (n + 1) := by
          calc
            (18 / 211 : ℝ) * W n * D n * W (n + 1)
                ≤ (18 / 211 : ℝ) * W n * D n * ((211 / 10 : ℝ) * r_n) := by gcongr
            _ = (9 / 5 : ℝ) * r_n * d n := by dsimp only [D]; field_simp [hWn_ne]; ring
            _ ≤ d (n + 1) := hd_lower
        exact (le_div_iff₀ (by linarith)).mpr hprod_le
      have hD_next : (5 / 4 : ℝ) * D n ≤ D (n + 1) :=
        (mul_le_mul_of_nonneg_right (by linarith : (5 / 4 : ℝ) ≤ (18 / 211 : ℝ) * W n)
          (hD_pos n hn).le).trans hD_case2
      have hL_next : L (n + 1) ≤ (21 / 10 : ℝ) * W n := by
        have hre_bound : -2 * (w n).re ≤ 2 * W n := by
          linarith [neg_le_abs (w n).re, Complex.abs_re_le_norm (w n)]
        have hrn_exp : r_n ≤ Real.exp (2 * W n) := by
          have hrn_eq : r_n = Real.exp (-2 * (w n).re) := by
            dsimp only [r_n, u]; rw [Complex.norm_exp]; simp [Complex.neg_re, Complex.re_ofNat]
          exact hrn_eq ▸ Real.exp_le_exp.mpr hre_bound
        have h211_exp : (211 / 10 : ℝ) ≤ Real.exp 4 := by
          have hpow4 : (5 / 2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := by
            gcongr; exact five_halves_le_exp_one
          have hexp4 : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
          linarith [show (211 / 10 : ℝ) ≤ (5 / 2 : ℝ) ^ 4 by norm_num]
        have hW_exp : W (n + 1) ≤ Real.exp (2 * W n + 4) := by
          calc
            W (n + 1) ≤ (211 / 10 : ℝ) * r_n := hW_mul
            _ ≤ Real.exp 4 * Real.exp (2 * W n) :=
              mul_le_mul h211_exp hrn_exp hrn_nn (Real.exp_pos 4).le
            _ = Real.exp (2 * W n + 4) := by rw [← Real.exp_add, add_comm]
        have hlog_le : L (n + 1) ≤ 2 * W n + 4 :=
          (Real.log_le_log (by linarith) hW_exp).trans_eq (Real.log_exp _)
        linarith
      exact ⟨hD_next, Or.inl ⟨hD_case2, hL_next⟩⟩
  have hD_pow : ∀ m ≥ N₀, ∀ k : ℕ, (5 / 4 : ℝ) ^ k * D m ≤ D (m + k) := fun m hm k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hpow : (5 / 4 : ℝ) ^ (k + 1) * D m = (5 / 4 : ℝ) * ((5 / 4 : ℝ) ^ k * D m) := by ring
      rw [← add_assoc, hpow]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (hD_growth (m + k) (by omega)).1
  have hD_N0_pos : 0 < D N₀ := hD_pos N₀ le_rfl
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (Real.sqrt (100 * (27 * C + 1) / D N₀))
  let N₁ : ℕ := N₀ + K₀
  have hD_big : ∀ n ≥ N₁, 27 * C < D n := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hk_gt : Real.sqrt (100 * (27 * C + 1) / D N₀) < (K₀ + k : ℝ) :=
      hK₀.trans_le (by exact_mod_cast Nat.le_add_right K₀ k)
    have hsq_gt : 100 * (27 * C + 1) / D N₀ < (K₀ + k : ℝ) ^ 2 := by
      have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (100 * (27 * C + 1) / D N₀)]) hk_gt
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have h100 : ((K₀ + k : ℕ) : ℝ) ^ 2 ≤ 100 * (5 / 4 : ℝ) ^ (K₀ + k) :=
      sq_le_hundred_mul_five_fourths_pow (K₀ + k)
    push_cast at h100
    have hdiv : 100 * (27 * C + 1) < (K₀ + k : ℝ) ^ 2 * D N₀ := (div_lt_iff₀ hD_N0_pos).mp hsq_gt
    have hD_ge := hD_pow N₀ le_rfl (K₀ + k)
    rw [add_assoc]
    nlinarith
  have hL_step : ∀ n ≥ N₁, L (n + 1) ≤ L n + 1 := fun n hn ↦ by
    rcases (hD_growth n (by omega)).2 with ⟨hD2, hL2⟩ | hL1
    · exfalso
      have hBC1 := hBC (n + 1) (by omega)
      have hCL : C * L (n + 1) ≤ C * ((21 / 10 : ℝ) * W n) :=
        mul_le_mul_of_nonneg_left hL2 hC_pos.le
      have hWn_pos : 0 < W n := by linarith [hW_ge n (by omega)]
      have hcomb : (18 / 211 : ℝ) * W n * D n ≤ C * ((21 / 10 : ℝ) * W n) :=
        hD2.trans (hBC1.trans hCL)
      have hcancel : (18 / 211 : ℝ) * D n ≤ (21 / 10 : ℝ) * C := by nlinarith
      linarith [hD_big n hn]
    · exact hL1
  have hL_add : ∀ k : ℕ, L (N₁ + k) ≤ L N₁ + (k : ℝ) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := hL_step (N₁ + k) (by omega)
      rw [← add_assoc]; push_cast; linarith
  have hD_N1_pos : 0 < D N₁ := hD_pos N₁ (by omega)
  let B : ℝ := max (L N₁) 0 + 1
  have hB_pos : 0 < B := by positivity
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (max 1 (100 * C * B / D N₁))
  have hK1_gt1 : (1 : ℝ) < (K₁ : ℝ) := (le_max_left _ _).trans_lt hK₁
  have hK1_gtB : 100 * C * B / D N₁ < (K₁ : ℝ) := (le_max_right _ _).trans_lt hK₁
  have hpow_le : (5 / 4 : ℝ) ^ K₁ * D N₁ ≤ C * (L N₁ + (K₁ : ℝ)) :=
    (hD_pow N₁ (by omega) K₁).trans
      ((hBC (N₁ + K₁) (by omega)).trans (mul_le_mul_of_nonneg_left (hL_add K₁) hC_pos.le))
  have hsq_le : (K₁ : ℝ) ^ 2 * D N₁ ≤ 100 * ((5 / 4 : ℝ) ^ K₁ * D N₁) := by
    have h1 := sq_le_hundred_mul_five_fourths_pow K₁; nlinarith
  have hright_le : C * (L N₁ + (K₁ : ℝ)) ≤ C * B * (K₁ : ℝ) := by
    have hL_le : L N₁ ≤ max (L N₁) 0 := le_max_left _ _
    have hmax_nn : 0 ≤ max (L N₁) 0 := le_max_right _ _
    have h1 : L N₁ + (K₁ : ℝ) ≤ B * (K₁ : ℝ) := by dsimp only [B]; nlinarith
    exact (mul_le_mul_of_nonneg_left h1 hC_pos.le).trans_eq (mul_assoc C B _).symm
  have hcontra : 100 * C * B * (K₁ : ℝ) < (K₁ : ℝ) ^ 2 * D N₁ := by
    have h1 : 100 * C * B < (K₁ : ℝ) * D N₁ := (div_lt_iff₀ hD_N1_pos).mp hK1_gtB; nlinarith
  linarith

/-! ### Cone Bound and Escape into `absorbingUnion` -/

private lemma norm_exp_neg_two_mul_lt_quarter {w : ℂ} (hw : 1 < w.re) :
    ‖Complex.exp (-2 * w)‖ < 1 / 4 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by
    simpa [one_add_one_eq_two] using Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
  have h2 : (4 : ℝ) < Real.exp 2 := by
    have hmul : (2 : ℝ) * 2 < Real.exp 1 * Real.exp 1 :=
      mul_lt_mul'' h1 h1 (by positivity) (by positivity)
    rw [← Real.exp_add, one_add_one_eq_two] at hmul; linarith
  have hexp_neg2 : Real.exp (-2) < 1 / 4 := by
    rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by positivity) h2
  rw [show (-2 : ℂ) * w = -(2 * w) by ring, Complex.norm_exp, Complex.neg_re]
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  exact (Real.exp_lt_exp.mpr (by linarith)).trans hexp_neg2

/-- For $\mathrm{Re}(w_0) > 1$ and every $k \in \mathbb{N}$, the iterate
$w_k = \mathrm{skewSnd}^k(w_0)$ satisfies $2^k \le \mathrm{Re}(w_k)$ and
$|\mathrm{Im}(w_k)| \le (|\mathrm{Im}(w_0)| + 1/4)\,\mathrm{Re}(w_k)$. -/
theorem cone_bound_skewSnd_iterate {w₀ : ℂ} (hw₀ : 1 < w₀.re) (k : ℕ) :
    (2 : ℝ) ^ k ≤ (skewSnd^[k] w₀).re ∧
      |(skewSnd^[k] w₀).im| ≤ (|w₀.im| + 1 / 4) * (skewSnd^[k] w₀).re := by
  have hre_all : ∀ j : ℕ, (2 : ℝ) ^ j ≤ (skewSnd^[j] w₀).re := fun j ↦ by
    have hpow := re_skewSnd_iterate_ge_two_pow hw₀ j
    have h1 : (2 : ℝ) ^ j * 1 ≤ (2 : ℝ) ^ j * w₀.re := by gcongr
    linarith
  have him_pow : |(skewSnd^[k] w₀).im| + 1 / 4 ≤ (|w₀.im| + 1 / 4) * (2 : ℝ) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hre_k : 1 < (skewSnd^[k] w₀).re := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        nlinarith [re_skewSnd_iterate_ge_two_pow hw₀ k]
      have hexp_im : |(Complex.exp (-2 * skewSnd^[k] w₀)).im| < 1 / 4 :=
        (Complex.abs_im_le_norm _).trans_lt (norm_exp_neg_two_mul_lt_quarter hre_k)
      have him_succ : (skewSnd^[k + 1] w₀).im =
          (Complex.exp (-2 * skewSnd^[k] w₀)).im + 2 * (skewSnd^[k] w₀).im := by
        rw [Function.iterate_succ_apply', skewSnd_def]
        simp [Complex.add_im, Complex.mul_im]
      have htri : |(skewSnd^[k + 1] w₀).im| ≤
          |(Complex.exp (-2 * skewSnd^[k] w₀)).im| + 2 * |(skewSnd^[k] w₀).im| := by
        rw [him_succ]
        calc
          |(Complex.exp (-2 * skewSnd^[k] w₀)).im + 2 * (skewSnd^[k] w₀).im|
              ≤ |(Complex.exp (-2 * skewSnd^[k] w₀)).im| + |2 * (skewSnd^[k] w₀).im| :=
                abs_add_le _ _
          _ = |(Complex.exp (-2 * skewSnd^[k] w₀)).im| + 2 * |(skewSnd^[k] w₀).im| := by
                rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      have hpow_succ : (|w₀.im| + 1 / 4) * (2 : ℝ) ^ (k + 1) =
          2 * ((|w₀.im| + 1 / 4) * (2 : ℝ) ^ k) := by ring
      linarith
  have hre : (2 : ℝ) ^ k ≤ (skewSnd^[k] w₀).re := hre_all k
  have him : |(skewSnd^[k] w₀).im| ≤ (|w₀.im| + 1 / 4) * (skewSnd^[k] w₀).re := by
    have hcoeff : 0 ≤ |w₀.im| + 1 / 4 := by positivity
    have hmul : (|w₀.im| + 1 / 4) * (2 : ℝ) ^ k ≤ (|w₀.im| + 1 / 4) * (skewSnd^[k] w₀).re :=
      mul_le_mul_of_nonneg_left hre hcoeff
    linarith
  exact ⟨hre, him⟩

/-- Every point of the Baker domain `bakerDomain` eventually enters `invariantSet`, i.e.,
`bakerDomain ⊆ absorbingUnion`. -/
theorem bakerDomain_subset_absorbingUnion : bakerDomain ⊆ absorbingUnion := by
  intro p₀ hp₀
  obtain ⟨N, hN⟩ := exists_one_lt_re_skewSnd_iterate_of_mem_bakerDomain hp₀
  let q₀ : ℂ × ℂ := skewMap^[N] p₀
  have hq0_re : 1 < q₀.2.re := by
    simpa only [q₀, skewMap_iterate_snd] using hN
  let K : ℝ := |q₀.2.im| + 5 / 4
  have hK_pos : 0 < K := by positivity
  have hratio_tend := (tendsto_embedCP2_oneOneZero_imp
    (tendstoLocallyUniformlyOn_iterate_oneOneZero_bakerDomain.tendsto_at hp₀)).2.1
  have hev_ne := (tendsto_embedCP2_oneOneZero_imp
    (tendstoLocallyUniformlyOn_iterate_oneOneZero_bakerDomain.tendsto_at hp₀)).1
  have hev_ball : ∀ᶠ m in atTop, ‖(skewMap^[m] p₀).1 / (skewMap^[m] p₀).2 - 1‖ < 1 / (2 * K) := by
    have hev := (Metric.tendsto_nhds.mp hratio_tend) (1 / (2 * K)) (by positivity)
    filter_upwards [hev] with m hm
    simpa [dist_eq_norm] using hm
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hev_ne.and hev_ball)
  let k : ℕ := max M 2
  let m : ℕ := N + k
  have hm_ge : M ≤ m := le_trans (le_max_left M 2) (Nat.le_add_left k N)
  have hk_ge2 : 2 ≤ k := le_max_right M 2
  obtain ⟨⟨_, hw_ne⟩, hratio_lt⟩ := hM m hm_ge
  have hcone := cone_bound_skewSnd_iterate hq0_re k
  have hm_snd : (skewMap^[m] p₀).2 = skewSnd^[k] q₀.2 := by
    dsimp only [m, q₀]
    rw [add_comm N k, Function.iterate_add_apply, skewMap_iterate_snd, skewMap_iterate_snd]
  rw [← hm_snd] at hcone
  have hw_re_ge4 : 4 ≤ (skewMap^[m] p₀).2.re := by
    have hpow4 : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
      calc
        (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk_ge2
    linarith [hcone.1]
  have hw_norm_le : ‖(skewMap^[m] p₀).2‖ ≤ K * (skewMap^[m] p₀).2.re := by
    have hre_abs : |(skewMap^[m] p₀).2.re| = (skewMap^[m] p₀).2.re :=
      abs_of_pos (by linarith)
    have htri := Complex.norm_le_abs_re_add_abs_im (skewMap^[m] p₀).2
    dsimp only [K]
    linarith [hcone.2]
  have hdiff_norm : ‖(skewMap^[m] p₀).1 - (skewMap^[m] p₀).2‖ ≤ (skewMap^[m] p₀).2.re / 2 := by
    have heq : (skewMap^[m] p₀).1 - (skewMap^[m] p₀).2 =
        ((skewMap^[m] p₀).1 / (skewMap^[m] p₀).2 - 1) * (skewMap^[m] p₀).2 := by
      field_simp [hw_ne]
    rw [heq, norm_mul]
    calc
      ‖(skewMap^[m] p₀).1 / (skewMap^[m] p₀).2 - 1‖ * ‖(skewMap^[m] p₀).2‖
          ≤ (1 / (2 * K)) * (K * (skewMap^[m] p₀).2.re) :=
            mul_le_mul hratio_lt.le hw_norm_le (norm_nonneg _) (by positivity)
      _ = (skewMap^[m] p₀).2.re / 2 := by
            field_simp [hK_pos.ne']
  have hdiff_re : -((skewMap^[m] p₀).2.re / 2) ≤
      ((skewMap^[m] p₀).1 - (skewMap^[m] p₀).2).re := by
    have habs : |((skewMap^[m] p₀).1 - (skewMap^[m] p₀).2).re| ≤
        ‖(skewMap^[m] p₀).1 - (skewMap^[m] p₀).2‖ := Complex.abs_re_le_norm _
    linarith [(abs_le.mp (habs.trans hdiff_norm)).1]
  have hz_re_gt1 : 1 < (skewMap^[m] p₀).1.re := by
    rw [Complex.sub_re] at hdiff_re
    linarith
  have hw_re_gt1 : 1 < (skewMap^[m] p₀).2.re := by linarith
  have hquad : skewMap^[m] p₀ ∈ rightQuadrant :=
    mem_rightQuadrant_iff.mpr ⟨hz_re_gt1, hw_re_gt1⟩
  obtain ⟨j, hj⟩ := mem_absorbingUnion_iff.mp (rightQuadrant_subset_absorbingUnion hquad)
  refine mem_absorbingUnion_iff.mpr ⟨j + m, ?_⟩
  simpa only [Function.iterate_add_apply] using hj

end Papers.arxiv_2212_04426
