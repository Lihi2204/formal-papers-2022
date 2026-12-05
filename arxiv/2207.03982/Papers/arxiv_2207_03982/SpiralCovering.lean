module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael W. Fisher, Gabriela Hug, Florian
   Dörfler, "Approximation by Simple Poles -- Part I: Density and Geometric Convergence Rate in
   Hardy Space", arXiv:2207.03982 (v1), https://arxiv.org/abs/2207.03982. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2207_03982.SpiralGeometry

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Archimedes Spiral Covering and Pole Selection (`arXiv:2207.03982v1`)

Consecutive spiral pole distance bounds and asymptotics, unit-disk covering within $4\pi c_m$ by
selected spiral poles, and the finite conjugate-symmetric spiral pole selection $\mathcal{P}_n$
(`spiralPoleSet n`) of cardinality $2n - 2$ with its contiguous-chain multi-pole covering bound
from Sections 3.3 and 4.3 of `arXiv:2207.03982v1`, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2207.03982».dist_spiralPole_one_neg_one_lt`,
  `Papers.«arxiv-2207.03982».dist_spiralPole_lt`: consecutive and conjugate-pair bounds.
- `Papers.«arxiv-2207.03982».tendsto_dist_spiralPole_atTop`,
  `Papers.«arxiv-2207.03982».tendsto_dist_spiralPole_outermost_div`,
  `Papers.«arxiv-2207.03982».tendsto_dist_spiralPole_outermost_zero`: asymptotic limits for
  consecutive and outermost spiral pole pairs.
- `Papers.«arxiv-2207.03982».exists_spiralPole_dist_lt`: unit-disk covering within $4\pi c_m$.
- `Papers.«arxiv-2207.03982».spiralPoleIndices`, `Papers.«arxiv-2207.03982».spiralPoleSet`,
  `Papers.«arxiv-2207.03982».card_spiralPoleSet`,
  `Papers.«arxiv-2207.03982».spiralPoleSet_nonempty`,
  `Papers.«arxiv-2207.03982».spiralPoleSet_subset_openUnitDisk`,
  `Papers.«arxiv-2207.03982».star_mem_spiralPoleSet_iff`,
  `Papers.«arxiv-2207.03982».two_pi_mul_spiralConst_two_mul_sub_two`,
  `Papers.«arxiv-2207.03982».exists_subset_spiralPoleSet_card_dist_lt`: finite pole family
  $\mathcal{P}_n$ and contiguous-chain covering of multiplicity $r \le 2n - 2$.

## Formalization notes

In `part1_v2.tex` (`\label{cor:poles}`, second display), the iterated limit
$\lim_{m \to \infty} \lim_{k \to m-1} d(p_k, p_{k+1}) = 2\pi c_m$ places $k$ in an inner limit to
$m - 1$ while $p_k$ depends on $m$ and $2\pi c_m \to 0$ as $m \to \infty$. Both well-posed limits
are formalized (`tendsto_dist_spiralPole_atTop` and `tendsto_dist_spiralPole_outermost_div`), plus
`tendsto_dist_spiralPole_outermost_zero` showing the unnormalized outermost distance tends to $0$.
-/

public section

noncomputable section

open Filter Topology

namespace Papers.arxiv_2207_03982

/-! ### Consecutive Pole Distance Bounds and Limits -/

section PoleDistances

/-- Consecutive positive spiral poles $p_k$ and $p_{k+1}$ ($k \ge 1$) have distance strictly less
than $2\pi c_m$. -/
theorem dist_spiralPole_succ_lt (m : ℕ) {k : ℕ} (hk1 : 1 ≤ k) :
    dist (spiralPole m k) (spiralPole m (k + 1)) < 2 * Real.pi * spiralConst m := by
  rw [← Real.sqrt_sq dist_nonneg,
    ← Real.sqrt_sq (mul_nonneg Real.two_pi_pos.le (spiralConst_pos m).le)]
  exact Real.sqrt_lt_sqrt (sq_nonneg _)
    (dist_spiralPole_succ_sq m k ▸ spiralPairDistSq_lt m (by exact_mod_cast hk1))

private lemma four_sqrt_pi_lt : 4 * Real.sqrt Real.pi < 5 / 2 * Real.pi := by
  rw [show 4 * Real.sqrt Real.pi = Real.sqrt (16 * Real.pi) by
    rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    Real.sqrt_lt' (by positivity)]
  nlinarith [Real.pi_gt_three]

/-- Distance between the innermost conjugate pair $p_1$ and $p_{-1}$ is strictly less than
$2\pi c_m$. -/
theorem dist_spiralPole_one_neg_one_lt (m : ℕ) :
    dist (spiralPole m 1) (spiralPole m (-1)) < 2 * Real.pi * spiralConst m := by
  have h1 : spiralPole m 1 = spiralPoint (spiralConst m) (spiralAngle 1) := by
    simp only [spiralPole_def, Int.reduceLE, ↓reduceIte, Int.natAbs_one]
  have hn1 : spiralPole m (-1) = star (spiralPoint (spiralConst m) (spiralAngle 1)) := by
    rw [show (-1 : ℤ) = -(1 : ℤ) from rfl, spiralPole_neg, h1]
  have hdiff : spiralPole m 1 - spiralPole m (-1) =
      ((2 * spiralRadius m 1 * Real.sin (spiralAngle 1) : ℝ) : ℂ) * Complex.I := by
    rw [h1, hn1, star_spiralPoint, spiralPoint_def, ← mul_sub, ← spiralConst_mul_spiralAngle m 1,
      mul_comm Complex.I, show (-Complex.I) * (spiralAngle 1 : ℂ) =
        ((-spiralAngle 1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hsq : dist (spiralPole m 1) (spiralPole m (-1)) ^ 2 =
      spiralRadius m 1 ^ 2 * (2 - 2 * Real.cos (2 * spiralAngle 1)) := by
    rw [dist_eq_norm, hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
      mul_one, sq_abs]
    have hcos : Real.cos (2 * spiralAngle 1) = 1 - 2 * Real.sin (spiralAngle 1) ^ 2 := by
      linarith [Real.cos_two_mul (spiralAngle 1), Real.sin_sq_add_cos_sq (spiralAngle 1)]
    calc (2 * spiralRadius m 1 * Real.sin (spiralAngle 1)) ^ 2
        = spiralRadius m 1 ^ 2 * (4 * Real.sin (spiralAngle 1) ^ 2) := by ring
      _ = spiralRadius m 1 ^ 2 * (2 - 2 * Real.cos (2 * spiralAngle 1)) := by rw [hcos]; ring
  have harg_hi : 2 * spiralAngle 1 - 2 * Real.pi < Real.pi / 2 := by
    rw [spiralAngle_def, Nat.cast_one, mul_one]; linarith [four_sqrt_pi_lt]
  have harg_lo : 0 < 2 * spiralAngle 1 - 2 * Real.pi := by
    have hgt : 2 * Real.pi < 4 * Real.sqrt Real.pi := by
      rw [show 4 * Real.sqrt Real.pi = Real.sqrt (16 * Real.pi) by
        rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)], Real.lt_sqrt (by positivity)]
      nlinarith [Real.pi_pos, Real.pi_lt_four]
    rw [spiralAngle_def, Nat.cast_one, mul_one]; linarith
  have hcos_pos : 0 < Real.cos (2 * spiralAngle 1) := by
    rw [show 2 * spiralAngle 1 = (2 * spiralAngle 1 - 2 * Real.pi) + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], harg_hi⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) / 2 + 1 := by positivity
  have hr1_sq : spiralRadius m 1 ^ 2 = 1 / ((m : ℝ) / 2 + 1) := by
    rw [spiralRadius_def, Nat.cast_one, Real.sq_sqrt (by positivity)]
  have hlt_sq : dist (spiralPole m 1) (spiralPole m (-1)) ^ 2 <
      (2 * Real.pi * spiralConst m) ^ 2 := by
    rw [hsq, hr1_sq, two_pi_mul_spiralConst_sq]
    calc (1 / ((m : ℝ) / 2 + 1)) * (2 - 2 * Real.cos (2 * spiralAngle 1))
        < (1 / ((m : ℝ) / 2 + 1)) * 2 :=
          mul_lt_mul_of_pos_left (by linarith) (one_div_pos.mpr hm_pos)
      _ < Real.pi / ((m : ℝ) / 2 + 1) := by
          rw [one_div_mul_eq_div]
          exact div_lt_div_of_pos_right (by linarith [Real.pi_gt_three]) hm_pos
  rw [← Real.sqrt_sq dist_nonneg,
    ← Real.sqrt_sq (mul_nonneg Real.two_pi_pos.le (spiralConst_pos m).le)]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq

/-- For every $m \in \mathbb{N}$ and $k \ge 1$, consecutive positive poles, consecutive negative
poles, and the innermost conjugate pair all have distance strictly less than $2\pi c_m$. -/
theorem dist_spiralPole_lt (m : ℕ) {k : ℕ} (hk1 : 1 ≤ k) :
    max (max (dist (spiralPole m k) (spiralPole m (k + 1)))
      (dist (spiralPole m (-k)) (spiralPole m (-(k + 1)))))
      (dist (spiralPole m 1) (spiralPole m (-1))) < 2 * Real.pi * spiralConst m := by
  have hpos_pair := dist_spiralPole_succ_lt m hk1
  have hneg_pair :
      dist (spiralPole m (-k)) (spiralPole m (-(k + 1))) < 2 * Real.pi * spiralConst m := by
    rw [spiralPole_neg m k, show (-(k + 1) : ℤ) = -((k : ℤ) + 1) by ring,
      spiralPole_neg m ((k : ℤ) + 1), dist_star_star]
    exact hpos_pair
  exact max_lt (max_lt hpos_pair hneg_pair) (dist_spiralPole_one_neg_one_lt m)

/-- For fixed $m$, consecutive spiral pole distances converge to $2\pi c_m$ as $k \to \infty$. -/
theorem tendsto_dist_spiralPole_atTop (m : ℕ) :
    Tendsto (fun k : ℕ ↦ dist (spiralPole m (k + 1)) (spiralPole m (k + 2)))
      atTop (𝓝 (2 * Real.pi * spiralConst m)) := by
  have h1 := (tendsto_spiralPairDistSq_atTop m).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have h2 : Tendsto (fun k : ℕ ↦ Real.sqrt (spiralPairDistSq m ((k + 1 : ℕ) : ℝ)))
      atTop (𝓝 (2 * Real.pi * spiralConst m)) := by
    simpa [Real.sqrt_sq (mul_nonneg Real.two_pi_pos.le (spiralConst_pos m).le)] using h1.sqrt
  refine h2.congr fun k ↦ ?_
  rw [(by congr 2 : dist (spiralPole m (k + 1)) (spiralPole m (k + 2)) =
    dist (spiralPole m ((k + 1 : ℕ) : ℕ)) (spiralPole m ((k + 1 : ℕ) + 1))),
    ← dist_spiralPole_succ_sq m (k + 1), Real.sqrt_sq dist_nonneg]

/-- Normalized outermost consecutive pole distance converges to $1$ as $n \to \infty$. -/
theorem tendsto_dist_spiralPole_outermost_div :
    Tendsto (fun n : ℕ ↦
        dist (spiralPole (2 * n) (n - 1)) (spiralPole (2 * n) n) /
          (2 * Real.pi * spiralConst (2 * n)))
      atTop (𝓝 1) := by
  have h0 : Tendsto (spiralPairDistSq 0) atTop (𝓝 Real.pi) := by
    have h := tendsto_spiralPairDistSq_atTop 0
    rwa [two_pi_mul_spiralConst_sq, Nat.cast_zero, zero_div, zero_add, div_one] at h
  have hcore : Tendsto (fun n : ℕ ↦ Real.sqrt (spiralPairDistSq 0 ((n - 1 : ℕ) : ℝ) / Real.pi))
      atTop (𝓝 (Real.sqrt (Real.pi / Real.pi))) := by
    refine ((h0.comp ?_).div_const Real.pi).sqrt
    rw [tendsto_atTop_atTop]; intro b; obtain ⟨N, hN⟩ := exists_nat_ge (b + 1)
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (le_trans (le_max_right N 1) hn), Nat.cast_one]
    linarith [le_trans hN (Nat.cast_le.mpr (le_trans (le_max_left N 1) hn))]
  rw [div_self Real.pi_ne_zero, Real.sqrt_one] at hcore
  refine hcore.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsucc : dist (spiralPole (2 * n) (n - 1)) (spiralPole (2 * n) n) ^ 2 =
      spiralPairDistSq (2 * n) ((n - 1 : ℕ) : ℝ) := by
    rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega,
      show (n : ℤ) = ((n - 1 : ℕ) : ℤ) + 1 by omega, dist_spiralPole_succ_sq (2 * n) (n - 1)]
  have hdiv_sq :
      (dist (spiralPole (2 * n) (n - 1)) (spiralPole (2 * n) n) /
        (2 * Real.pi * spiralConst (2 * n))) ^ 2 =
      spiralPairDistSq 0 ((n - 1 : ℕ) : ℝ) / Real.pi := by
    rw [div_pow, hsucc, spiralPairDistSq_eq_div, two_pi_mul_spiralConst_sq]
    field_simp [(by positivity : (0 : ℝ) < ((2 * n : ℕ) : ℝ) / 2 + 1).ne', Real.pi_ne_zero]
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg
    (mul_nonneg Real.two_pi_pos.le (spiralConst_pos _).le)), hdiv_sq]

/-- The spiral winding spacing $2\pi c_m$ converges to $0$ as $m \to \infty$. -/
theorem tendsto_two_pi_mul_spiralConst_atTop :
    Tendsto (fun m : ℕ ↦ 2 * Real.pi * spiralConst m) atTop (𝓝 0) := by
  have hden : Tendsto (fun m : ℕ ↦ (m : ℝ) / 2 + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_div_const two_pos).atTop_add tendsto_const_nhds
  have hsq : Tendsto (fun m : ℕ ↦ (2 * Real.pi * spiralConst m) ^ 2) atTop (𝓝 0) := by
    simpa only [two_pi_mul_spiralConst_sq] using tendsto_const_nhds.div_atTop hden
  have hsqrt := hsq.sqrt; rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun m ↦ Real.sqrt_sq (mul_nonneg Real.two_pi_pos.le (spiralConst_pos m).le)

/-- Unnormalized distance between the outermost consecutive spiral poles $p_{n-1}$ and $p_n$ for
$m = 2n$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_dist_spiralPole_outermost_zero :
    Tendsto (fun n : ℕ ↦ dist (spiralPole (2 * n) (n - 1)) (spiralPole (2 * n) n))
      atTop (𝓝 0) := by
  have hmul := tendsto_dist_spiralPole_outermost_div.mul
    (tendsto_two_pi_mul_spiralConst_atTop.comp (tendsto_id.const_mul_atTop' two_pos))
  rw [mul_zero] at hmul
  exact hmul.congr fun n ↦
    div_mul_cancel₀ _ (mul_pos Real.two_pi_pos (spiralConst_pos (2 * n))).ne'

end PoleDistances

/-! ### Unit-Disk Covering by Selected Poles -/

section DiskCovering

private lemma dist_spiralPoint_spiralAngle_one_lt {c θ : ℝ} (hc : 0 < c) (hθ0 : 0 ≤ θ)
    (hlt1 : θ < spiralAngle 1) :
    dist (spiralPoint c θ) (spiralPoint c (spiralAngle 1)) < 2 * Real.pi * c := by
  set θ₁ : ℝ := spiralAngle 1
  have hθ₁_pos : 0 < θ₁ := spiralAngle_pos one_pos
  have hsq_lt : dist (spiralPoint c θ) (spiralPoint c θ₁) ^ 2 < (2 * Real.pi * c) ^ 2 := by
    rw [dist_spiralPoint_sq, show θ - θ₁ = -(θ₁ - θ) by ring, Real.cos_neg]
    by_cases hgap : Real.pi / 2 ≤ θ₁ - θ
    · have h1 : θ ^ 2 + θ₁ ^ 2 - 2 * θ * θ₁ * Real.cos (θ₁ - θ) ≤ (θ + θ₁) ^ 2 := by
        nlinarith [Real.neg_one_le_cos (θ₁ - θ), mul_nonneg hθ0 hθ₁_pos.le]
      have h3 : 2 * θ₁ - Real.pi / 2 < 2 * Real.pi := by
        dsimp only [θ₁]; rw [spiralAngle_def, Nat.cast_one, mul_one]; linarith [four_sqrt_pi_lt]
      calc c ^ 2 * (θ ^ 2 + θ₁ ^ 2 - 2 * θ * θ₁ * Real.cos (θ₁ - θ))
          ≤ c ^ 2 * (θ + θ₁) ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ < c ^ 2 * (2 * Real.pi) ^ 2 :=
            mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith) (by linarith)) (sq_pos_of_pos hc)
        _ = (2 * Real.pi * c) ^ 2 := by ring
    · push Not at hgap
      have hcos_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith, hgap⟩
      have h1 : θ ^ 2 + θ₁ ^ 2 - 2 * θ * θ₁ * Real.cos (θ₁ - θ) ≤ 2 * θ₁ ^ 2 := by
        nlinarith [sq_le_sq' (by linarith) hlt1.le, mul_nonneg hθ0 hθ₁_pos.le]
      have h2 : 2 * θ₁ ^ 2 < (2 * Real.pi) ^ 2 := by
        dsimp only [θ₁]; rw [spiralAngle_def, Nat.cast_one, mul_one, mul_pow,
          Real.sq_sqrt Real.pi_pos.le]; nlinarith [Real.pi_gt_three]
      calc c ^ 2 * (θ ^ 2 + θ₁ ^ 2 - 2 * θ * θ₁ * Real.cos (θ₁ - θ))
          ≤ c ^ 2 * (2 * θ₁ ^ 2) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ < c ^ 2 * (2 * Real.pi) ^ 2 := mul_lt_mul_of_pos_left h2 (sq_pos_of_pos hc)
        _ = (2 * Real.pi * c) ^ 2 := by ring
  rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq (mul_nonneg Real.two_pi_pos.le hc.le)]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt

private lemma dist_spiralPoint_spiralAngle_lt {c θ : ℝ} {k : ℕ} (hc : 0 < c) (hk1 : 1 ≤ k)
    (hθk : spiralAngle k ≤ θ) (hθk1 : θ ≤ spiralAngle (k + 1))
    (hpair : dist (spiralPoint c (spiralAngle k)) (spiralPoint c (spiralAngle (k + 1))) <
      2 * Real.pi * c) :
    dist (spiralPoint c θ) (spiralPoint c (spiralAngle k)) < 2 * Real.pi * c := by
  set θ₀ : ℝ := spiralAngle k; set θ₁ : ℝ := spiralAngle (k + 1)
  have hθ₀_pos : 0 < θ₀ := spiralAngle_pos hk1
  have hgap_lt : θ₁ - θ₀ < Real.pi / 2 := by
    dsimp only [θ₀, θ₁]
    rw [spiralAngle_def, spiralAngle_def, Real.sqrt_mul Real.pi_pos.le,
      Real.sqrt_mul Real.pi_pos.le]
    have hdiff : Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) =
        1 / (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) := by
      have hsq : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
        have h_add : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg (k + 1)), Real.sq_sqrt (Nat.cast_nonneg k)]
      field_simp [(by positivity : Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) ≠ 0)]; linarith
    have hden_ge : Real.sqrt 2 + 1 ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) := by
      have h1 := Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ hk1 :
        (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
      have h2 := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hk1 : (1 : ℝ) ≤ k)
      linarith
    have hle_two := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * Real.sqrt Real.pi)
      (by positivity : 0 < Real.sqrt 2 + 1) hden_ge
    rw [← mul_one_div, ← hdiff] at hle_two
    have hlt_pi2 : 2 * Real.sqrt Real.pi / (Real.sqrt 2 + 1) < Real.pi / 2 := by
      have hsqrt2 : (7 / 5 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have h1 : (29 / 5 : ℝ) < (Real.sqrt 2 + 1) ^ 2 := by
        rw [show (Real.sqrt 2 + 1) ^ 2 = Real.sqrt 2 ^ 2 + 2 * Real.sqrt 2 + 1 by ring,
          Real.sq_sqrt (by norm_num)]; linarith
      have hsq : (4 : ℝ) ^ 2 < ((Real.sqrt 2 + 1) * Real.sqrt Real.pi) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]; nlinarith [Real.pi_gt_three]
      have hsqrt_pi := lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
      have hpi_pos := Real.sqrt_pos.mpr Real.pi_pos
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      calc 2 * Real.sqrt Real.pi * 2 = 4 * Real.sqrt Real.pi := by ring
        _ < (Real.sqrt 2 + 1) * Real.sqrt Real.pi * Real.sqrt Real.pi := by nlinarith
        _ = Real.pi * (Real.sqrt 2 + 1) := by
            rw [mul_assoc, Real.mul_self_sqrt Real.pi_pos.le]; ring
    linarith
  let φ : ℝ → ℝ := fun t ↦ c ^ 2 * (t ^ 2 + θ₀ ^ 2 - 2 * t * θ₀ * Real.cos (t - θ₀))
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
      (c ^ 2 * (2 * t - 2 * θ₀ * Real.cos (t - θ₀) + 2 * t * θ₀ * Real.sin (t - θ₀))) t :=
    fun t ↦ by
      have hcos := ((hasDerivAt_id' t).sub (hasDerivAt_const t θ₀)).cos
      have hmul := (((hasDerivAt_id' t).const_mul 2).mul_const θ₀).mul hcos
      have hpoly := (hasDerivAt_pow 2 t).add (hasDerivAt_const t (θ₀ ^ 2))
      convert (hpoly.sub hmul).const_mul (c ^ 2) using 1; dsimp only [Pi.sub_apply]; ring
  have hφ_mono : MonotoneOn φ (Set.Icc θ₀ θ₁) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc θ₀ θ₁) (by fun_prop)
      (fun t _ ↦ (hφ_deriv t).hasDerivWithinAt) fun t ht ↦ ?_
    rw [interior_Icc, Set.mem_Ioo] at ht
    have hsin_nn : 0 ≤ Real.sin (t - θ₀) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
    have hcos_le := Real.cos_le_one (t - θ₀)
    have ht_pos : 0 < t := lt_trans hθ₀_pos ht.1
    exact mul_nonneg (sq_nonneg _)
      (add_nonneg (by nlinarith : 0 ≤ 2 * t - 2 * θ₀ * Real.cos (t - θ₀))
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two ht_pos.le) hθ₀_pos.le) hsin_nn))
  have hsq_lt : dist (spiralPoint c θ) (spiralPoint c θ₀) ^ 2 < (2 * Real.pi * c) ^ 2 := by
    calc dist (spiralPoint c θ) (spiralPoint c θ₀) ^ 2 = φ θ := dist_spiralPoint_sq _ _ _
      _ ≤ φ θ₁ := hφ_mono ⟨hθk, hθk1⟩ ⟨hθk.trans hθk1, le_rfl⟩ hθk1
      _ = dist (spiralPoint c θ₀) (spiralPoint c θ₁) ^ 2 := by rw [dist_comm, dist_spiralPoint_sq]
      _ < (2 * Real.pi * c) ^ 2 := pow_lt_pow_left₀ hpair dist_nonneg two_ne_zero
  rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq (mul_nonneg Real.two_pi_pos.le hc.le)]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt

/-- Every point $z \in \mathbb{D}$ lies within distance $4\pi c_m$ of some selected spiral pole
$p_k$ ($1 \le k \le m / 2$, $m > 0$ even) satisfying $\|p_k\| \le \|z\|$ or $k = 1$. -/
theorem exists_spiralPole_dist_lt {m : ℕ} (hm_even : Even m) (hm_pos : 0 < m)
    {z : ℂ} (hz : z ∈ Complex.openUnitDisk) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m / 2 ∧ dist z (spiralPole m k) < 4 * Real.pi * spiralConst m ∧
      (‖spiralPole m k‖ ≤ ‖z‖ ∨ k = 1) := by
  obtain ⟨M, rfl⟩ := hm_even
  let c : ℝ := spiralConst (M + M)
  have hc : 0 < c := spiralConst_pos (M + M)
  obtain ⟨θ, hθ0, hnorm_le, hdist_pt⟩ := exists_spiralPoint_dist_lt hc z
  have hM_pos : 0 < M := by omega
  have hz_lt1 : ‖z‖ < 1 := Complex.mem_openUnitDisk_iff.mp hz
  have hθ_lt_top : θ < spiralAngle (M + 1) := by
    have hrad1 : c * spiralAngle (M + 1) = 1 := by
      dsimp only [c]; rw [spiralConst_mul_spiralAngle, spiralRadius_def,
        show ((M + 1 : ℕ) : ℝ) / (((M + M : ℕ) : ℝ) / 2 + 1) = 1 by
          push_cast; field_simp; ring, Real.sqrt_one]
    have hcθ_lt1 : c * θ < 1 :=
      (norm_spiralPoint_of_nonneg hc.le hθ0).symm ▸ lt_of_le_of_lt hnorm_le hz_lt1
    exact lt_of_mul_lt_mul_left (by linarith : c * θ < c * spiralAngle (M + 1)) hc.le
  by_cases hlt1 : θ < spiralAngle 1
  · refine ⟨1, le_rfl, by omega, ?_, Or.inr rfl⟩
    have hp1 : spiralPole (M + M) 1 = spiralPoint c (spiralAngle 1) := by simp [spiralPole_def, c]
    calc dist z (spiralPole (M + M) 1)
        ≤ dist z (spiralPoint c θ) + dist (spiralPoint c θ) (spiralPole (M + M) 1) :=
          dist_triangle _ _ _
      _ < 2 * Real.pi * c + 2 * Real.pi * c :=
          add_lt_add hdist_pt (hp1 ▸ dist_spiralPoint_spiralAngle_one_lt hc hθ0 hlt1)
      _ = 4 * Real.pi * c := by ring
  · push Not at hlt1
    have hden : 0 < 2 * Real.sqrt Real.pi := by positivity
    set y : ℝ := (θ / (2 * Real.sqrt Real.pi)) ^ 2; have hy0 : 0 ≤ y := sq_nonneg _
    have hy_ge1 : 1 ≤ y := by
      rw [spiralAngle_def, Nat.cast_one, mul_one] at hlt1; nlinarith [(one_le_div hden).mpr hlt1]
    have hy_lt : y < (M : ℝ) + 1 := by
      have hlt : θ / (2 * Real.sqrt Real.pi) < Real.sqrt ((M + 1 : ℕ) : ℝ) := by
        rw [div_lt_iff₀' hden]; rw [spiralAngle_def, Real.sqrt_mul Real.pi_pos.le] at hθ_lt_top
        linarith
      calc y < Real.sqrt ((M + 1 : ℕ) : ℝ) ^ 2 :=
            sq_lt_sq' (by linarith [div_nonneg hθ0 hden.le]) hlt
        _ = (M : ℝ) + 1 := by rw [Real.sq_sqrt (Nat.cast_nonneg (M + 1))]; push_cast; ring
    set k : ℕ := Nat.floor y; have hk1 : 1 ≤ k := Nat.le_floor (by exact_mod_cast hy_ge1)
    have hk_le_M : k ≤ M :=
      Nat.lt_succ_iff.mp (by exact_mod_cast lt_of_le_of_lt (Nat.floor_le hy0) hy_lt)
    have hθ_eq_y : θ = 2 * Real.sqrt (Real.pi * y) := by
      dsimp only [y]; rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq (div_nonneg hθ0 hden.le)]
      field_simp [hden.ne']
    have hθk_le : spiralAngle k ≤ θ := by
      rw [spiralAngle_def, hθ_eq_y]
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Nat.floor_le hy0) Real.pi_pos.le)) two_pos.le
    have hθ_le_k1 : θ ≤ spiralAngle (k + 1) := by
      rw [spiralAngle_def, hθ_eq_y]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_
        Real.pi_pos.le)) two_pos.le
      push_cast; exact (Nat.lt_floor_add_one y).le
    have hpk0 : spiralPole (M + M) k = spiralPoint c (spiralAngle k) := by simp [spiralPole_def, c]
    have hpk1 : spiralPole (M + M) (k + 1) = spiralPoint c (spiralAngle (k + 1)) := by
      simp only [spiralPole_def, (by positivity : (0 : ℤ) ≤ (k : ℤ) + 1), ↓reduceIte,
        (by omega : ((k : ℤ) + 1).natAbs = k + 1), c]
    have hpair : dist (spiralPoint c (spiralAngle k)) (spiralPoint c (spiralAngle (k + 1))) <
        2 * Real.pi * c := by rw [← hpk0, ← hpk1]; exact dist_spiralPole_succ_lt (M + M) hk1
    refine ⟨k, hk1, by omega, ?_, Or.inl ?_⟩
    · have hpt_lt := hpk0 ▸ dist_spiralPoint_spiralAngle_lt hc hk1 hθk_le hθ_le_k1 hpair
      calc dist z (spiralPole (M + M) k)
          ≤ dist z (spiralPoint c θ) + dist (spiralPoint c θ) (spiralPole (M + M) k) :=
            dist_triangle _ _ _
        _ < 2 * Real.pi * c + 2 * Real.pi * c := add_lt_add hdist_pt hpt_lt
        _ = 4 * Real.pi * c := by ring
    · simp only [norm_spiralPole, Int.natAbs_natCast, ← spiralConst_mul_spiralAngle]
      linarith [mul_le_mul_of_nonneg_left hθk_le hc.le,
        (norm_spiralPoint_of_nonneg hc.le hθ0).symm]

end DiskCovering

/-! ### Finite Spiral Pole Selection and Contiguous-Chain Covering -/

section SpiralPoleSelection

/-- Nonzero integer indices $\{-(n-1), \dots, -1, 1, \dots, n-1\}$ for the finite Archimedes
spiral pole selection of order $n$. -/
def spiralPoleIndices (n : ℕ) : Finset ℤ :=
  (Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1)).erase 0
/-- Defining equation for `spiralPoleIndices`. -/
theorem spiralPoleIndices_def (n : ℕ) :
    spiralPoleIndices n = (Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1)).erase 0 := by rfl

/-- Membership characterization for `spiralPoleIndices n`. -/
theorem mem_spiralPoleIndices_iff {n : ℕ} {k : ℤ} :
    k ∈ spiralPoleIndices n ↔ k ≠ 0 ∧ -((n : ℤ) - 1) ≤ k ∧ k ≤ (n : ℤ) - 1 := by
  rw [spiralPoleIndices_def, Finset.mem_erase, Finset.mem_Icc]

/-- Finite conjugate-symmetric set $\mathcal{P}_n$ of $2n - 2$ Archimedes spiral poles in the open
unit disk for integer $n \ge 2$. -/
def spiralPoleSet (n : ℕ) : Finset ℂ := by
  classical exact (spiralPoleIndices n).image (spiralPole (2 * n - 2))
/-- Defining equation for `spiralPoleSet` as the image of `spiralPoleIndices n`. -/
theorem spiralPoleSet_def [DecidableEq ℂ] (n : ℕ) :
    spiralPoleSet n = (spiralPoleIndices n).image (spiralPole (2 * n - 2)) := by
  ext p; simp only [spiralPoleSet, Finset.mem_image]

/-- Membership characterization for `spiralPoleSet n`. -/
@[simp, grind =]
theorem mem_spiralPoleSet_iff {n : ℕ} {p : ℂ} :
    p ∈ spiralPoleSet n ↔ ∃ k ∈ spiralPoleIndices n, spiralPole (2 * n - 2) k = p := by
  classical rw [spiralPoleSet_def, Finset.mem_image]

/-- For every integer $n \ge 2$, `spiralPoleSet n` contains exactly $2n - 2$ distinct poles. -/
theorem card_spiralPoleSet {n : ℕ} (hn : 2 ≤ n) : (spiralPoleSet n).card = 2 * n - 2 := by
  classical
  have hinj : Set.InjOn (spiralPole (2 * n - 2)) (spiralPoleIndices n : Set ℤ) :=
    (spiralPole_injOn (2 * n - 2)).mono fun k hk ↦
      (mem_spiralPoleIndices_iff.mp (Finset.mem_coe.mp hk)).1
  rw [spiralPoleSet_def, Finset.card_image_of_injOn hinj, spiralPoleIndices_def,
    Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), Int.card_Icc]; omega

/-- For every integer $n \ge 2$, `spiralPoleSet n` is nonempty. -/
theorem spiralPoleSet_nonempty {n : ℕ} (hn : 2 ≤ n) : (spiralPoleSet n).Nonempty :=
  Finset.card_pos.mp (by rw [card_spiralPoleSet hn]; omega)

/-- Every pole in `spiralPoleSet n` ($n \ge 2$) lies strictly inside the open unit disk. -/
theorem spiralPoleSet_subset_openUnitDisk {n : ℕ} (hn : 2 ≤ n) :
    (spiralPoleSet n : Set ℂ) ⊆ Complex.openUnitDisk := by
  intro p hp; obtain ⟨k, hk, rfl⟩ := mem_spiralPoleSet_iff.mp (Finset.mem_coe.mp hp)
  obtain ⟨_, hk_lo, hk_hi⟩ := mem_spiralPoleIndices_iff.mp hk
  have hsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Int.ofNat_sub (le_of_lt hn)
  exact spiralPole_mem_openUnitDisk (by omega)

/-- Closure of `spiralPoleSet n` under complex conjugation. -/
theorem star_mem_spiralPoleSet_iff (n : ℕ) (p : ℂ) :
    star p ∈ spiralPoleSet n ↔ p ∈ spiralPoleSet n := by
  suffices h : ∀ q : ℂ, q ∈ spiralPoleSet n → star q ∈ spiralPoleSet n from
    ⟨fun hp ↦ star_star p ▸ h (star p) hp, h p⟩
  intro q hq; obtain ⟨k, hk, rfl⟩ := mem_spiralPoleSet_iff.mp hq
  obtain ⟨hk0, hk_lo, hk_hi⟩ := mem_spiralPoleIndices_iff.mp hk
  exact mem_spiralPoleSet_iff.mpr
    ⟨-k, mem_spiralPoleIndices_iff.mpr ⟨neg_ne_zero.mpr hk0, by omega, by omega⟩,
      spiralPole_neg (2 * n - 2) k⟩

/-- Explicit formula $2\pi c_{2n-2} = \frac{\sqrt{\pi}}{n^{1/2}}$ for $n \ge 2$. -/
theorem two_pi_mul_spiralConst_two_mul_sub_two {n : ℕ} (hn : 2 ≤ n) :
    2 * Real.pi * spiralConst (2 * n - 2) = Real.sqrt Real.pi / (n : ℝ) ^ (1 / 2 : ℝ) := by
  have hcast : ((2 * n - 2 : ℕ) : ℝ) / 2 + 1 = (n : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * n)]; push_cast; ring
  rw [spiralConst_def, hcast, Real.sqrt_mul Real.pi_pos.le, ← Real.sqrt_eq_rpow]
  calc 2 * Real.pi * (1 / (2 * (Real.sqrt Real.pi * Real.sqrt (n : ℝ))))
      = (Real.sqrt Real.pi * Real.sqrt Real.pi) / (Real.sqrt Real.pi * Real.sqrt (n : ℝ)) := by
          rw [Real.mul_self_sqrt Real.pi_pos.le]; ring
    _ = Real.sqrt Real.pi / Real.sqrt (n : ℝ) :=
          mul_div_mul_left _ _ (Real.sqrt_ne_zero'.mpr Real.pi_pos)

private def spiralChainIdx (n i : ℕ) : ℤ :=
  if i < n - 1 then -((n : ℤ) - 1) + (i : ℤ) else (i : ℤ) - ((n : ℤ) - 2)

private lemma spiralChainIdx_of_lt {n i : ℕ} (h : i < n - 1) :
    spiralChainIdx n i = -((n : ℤ) - 1) + (i : ℤ) := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma spiralChainIdx_of_ge {n i : ℕ} (h : n - 1 ≤ i) :
    spiralChainIdx n i = (i : ℤ) - ((n : ℤ) - 2) :=
  ite_eq_right_iff.mpr fun hl ↦ absurd hl (not_lt.mpr h)

private lemma strictMono_spiralChainIdx (n : ℕ) : StrictMono (spiralChainIdx n) := by
  intro i j hij; dsimp only [spiralChainIdx]; split_ifs <;> omega

private lemma spiralChainIdx_mem {n i : ℕ} (hn : 2 ≤ n) (hi : i < 2 * n - 2) :
    spiralChainIdx n i ∈ spiralPoleIndices n := by
  rw [mem_spiralPoleIndices_iff]; dsimp only [spiralChainIdx]; split_ifs <;> omega

private lemma dist_spiralPole_spiralChainIdx_succ_lt {n i : ℕ} (hn : 2 ≤ n)
    (hi : i + 1 < 2 * n - 2) :
    dist (spiralPole (2 * n - 2) (spiralChainIdx n i))
      (spiralPole (2 * n - 2) (spiralChainIdx n (i + 1))) <
      2 * Real.pi * spiralConst (2 * n - 2) := by
  by_cases h1 : i + 1 < n - 1
  · set j : ℕ := n - 2 - i
    rw [show spiralChainIdx n i = -((j : ℤ) + 1) by rw [spiralChainIdx_of_lt (by omega)]; omega,
      show spiralChainIdx n (i + 1) = -(j : ℤ) by rw [spiralChainIdx_of_lt h1]; omega, dist_comm]
    exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _))
      (dist_spiralPole_lt (2 * n - 2) (by omega : 1 ≤ j))
  · by_cases h2 : i = n - 2
    · subst h2
      rw [show spiralChainIdx n (n - 2) = -1 by rw [spiralChainIdx_of_lt (by omega)]; omega,
        show spiralChainIdx n (n - 2 + 1) = 1 by rw [spiralChainIdx_of_ge (by omega)]; omega,
        dist_comm]
      exact dist_spiralPole_one_neg_one_lt (2 * n - 2)
    · set j : ℕ := i - (n - 2)
      rw [show spiralChainIdx n i = (j : ℤ) by rw [spiralChainIdx_of_ge (by omega)]; omega,
        show spiralChainIdx n (i + 1) = (j : ℤ) + 1 by rw [spiralChainIdx_of_ge (by omega)]; omega]
      exact dist_spiralPole_succ_lt (2 * n - 2) (by omega : 1 ≤ j)

private lemma dist_spiralPole_spiralChainIdx_add_le {n u : ℕ} (hn : 2 ≤ n) :
    ∀ d : ℕ, u + d < 2 * n - 2 → dist (spiralPole (2 * n - 2) (spiralChainIdx n u))
      (spiralPole (2 * n - 2) (spiralChainIdx n (u + d))) ≤
      (d : ℝ) * (2 * Real.pi * spiralConst (2 * n - 2))
  | 0, _ => by simp
  | d + 1, hd => by
      have htri : dist (spiralPole (2 * n - 2) (spiralChainIdx n u))
          (spiralPole (2 * n - 2) (spiralChainIdx n (u + (d + 1)))) ≤
          dist (spiralPole (2 * n - 2) (spiralChainIdx n u))
            (spiralPole (2 * n - 2) (spiralChainIdx n (u + d))) +
          dist (spiralPole (2 * n - 2) (spiralChainIdx n (u + d)))
            (spiralPole (2 * n - 2) (spiralChainIdx n (u + d + 1))) := by
        rw [Nat.add_assoc]; exact dist_triangle _ _ _
      have ih := dist_spiralPole_spiralChainIdx_add_le (u := u) hn d (by omega)
      have hsucc := (dist_spiralPole_spiralChainIdx_succ_lt (i := u + d) hn (by omega)).le
      push_cast; linarith

/-- For every $n \ge 2$, every $q \in \mathbb{D}$, and every multiplicity $1 \le r \le 2n - 2$,
`spiralPoleSet n` contains an $r$-element subset whose points all lie within distance
$(r + 1)(2\pi c_{2n-2})$ of $q$. -/
theorem exists_subset_spiralPoleSet_card_dist_lt {n : ℕ} (hn : 2 ≤ n)
    {q : ℂ} (hq : q ∈ Complex.openUnitDisk) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * n - 2) :
    ∃ A ⊆ spiralPoleSet n, A.card = r ∧
      ∀ p ∈ A, dist p q < ((r : ℝ) + 1) * (2 * Real.pi * spiralConst (2 * n - 2)) := by
  classical
  obtain ⟨k, hk1, hk2, hdist_q, _⟩ :=
    exists_spiralPole_dist_lt (m := 2 * n - 2) ⟨n - 1, by omega⟩ (by omega) hq
  set i₀ : ℕ := (n - 2) + k
  have hi₀_pole : spiralChainIdx n i₀ = (k : ℤ) := by rw [spiralChainIdx_of_ge (by omega)]; omega
  set a : ℕ := min i₀ ((2 * n - 2) - r); have ha_end : a + r ≤ 2 * n - 2 := by omega
  have hi₀_mem : i₀ ∈ Finset.Ico a (a + r) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  let f : ℕ → ℂ := fun i ↦ spiralPole (2 * n - 2) (spiralChainIdx n i)
  refine ⟨(Finset.Ico a (a + r)).image f, ?_, ?_, ?_⟩
  · intro p hp; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact mem_spiralPoleSet_iff.mpr ⟨spiralChainIdx n i,
      spiralChainIdx_mem hn (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 ha_end), rfl⟩
  · have hinj : Set.InjOn f (Finset.Ico a (a + r) : Set ℕ) := fun i hi j hj hij ↦ by
      have hi_m := spiralChainIdx_mem hn
        (lt_of_lt_of_le (Finset.mem_Ico.mp (Finset.mem_coe.mp hi)).2 ha_end)
      have hj_m := spiralChainIdx_mem hn
        (lt_of_lt_of_le (Finset.mem_Ico.mp (Finset.mem_coe.mp hj)).2 ha_end)
      exact (strictMono_spiralChainIdx n).injective (spiralPole_injOn (2 * n - 2)
        (mem_spiralPoleIndices_iff.mp hi_m).1 (mem_spiralPoleIndices_iff.mp hj_m).1 hij)
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]; omega
  · intro p hp; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    have hi_b := Finset.mem_Ico.mp hi; have hi₀_b := Finset.mem_Ico.mp hi₀_mem
    set C : ℝ := 2 * Real.pi * spiralConst (2 * n - 2)
    have hC_nn : 0 ≤ C := mul_nonneg Real.two_pi_pos.le (spiralConst_pos _).le
    have hstep : dist (f i) (f i₀) ≤ ((r : ℝ) - 1) * C := by
      set u : ℕ := min i i₀; set v : ℕ := max i i₀
      have hd := dist_spiralPole_spiralChainIdx_add_le hn (v - u) (u := u) (by omega)
      rw [Nat.add_sub_of_le (min_le_max (a := i) (b := i₀))] at hd
      have hfu : dist (f i) (f i₀) = dist (f u) (f v) := by
        dsimp only [u, v]; rcases le_total i i₀ with h | h
        · rw [min_eq_left h, max_eq_right h]
        · rw [min_eq_right h, max_eq_left h, dist_comm]
      have hle_r : ((v - u : ℕ) : ℝ) ≤ (r : ℝ) - 1 := by
        rw [← Nat.cast_one, ← Nat.cast_sub hr1]; exact_mod_cast (by omega : v - u ≤ r - 1)
      exact hfu ▸ le_trans hd (mul_le_mul_of_nonneg_right hle_r hC_nn)
    have hfi₀ : f i₀ = spiralPole (2 * n - 2) k := by dsimp only [f]; rw [hi₀_pole]
    have hdist_q' : dist (f i₀) q < 2 * C := by rw [hfi₀, dist_comm]; dsimp only [C]; linarith
    linarith [dist_triangle (f i) (f i₀) q]

end SpiralPoleSelection

end Papers.arxiv_2207_03982
