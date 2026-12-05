module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horatio Boedihardjo, Xi Geng, "On the lack
   of Gaussian tail for rough line integrals along fractional Brownian paths", arXiv:2206.12161,
   https://arxiv.org/abs/2206.12161, DOI: https://doi.org/10.1007/s00440-023-01242-4. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Weierstrass-Type Cameron–Martin Path: Regularity, Scaling, and Singularity

This module defines and analyzes the two-sided Weierstrass-type path
$$h_\alpha(t) = \sum_{n \in \mathbb{Z}} 2^{-n\alpha} \sin(2^n \pi t) = f_\alpha(t) + g_\alpha(t)$$
used in Boedihardjo–Geng (arXiv:2206.12161) for `α ∈ (0, 1)`, together with its dyadic tail
decomposition `g_\alpha = g_\alpha^0 + g_\alpha^M`, its scaling, Lipschitz, and `α`-Hölder
regularity, its singularity at the origin, and the uniform oscillation lower bound on unit
intervals `[k, k + 1]`.

## Main declarations

* `weierstrassLow`, `weierstrassHigh`, `weierstrassPath`, `weierstrassHighHead`,
  `weierstrassHighTail`: the low-frequency part `f_α`, high-frequency part `g_α`, full path
  `h_α = f_α + g_α`, and dyadic truncation `g_α^0`, `g_α^M`.
* `weierstrassPath_scale`: dyadic scaling `h_α(2^m t) = 2^(m α) h_α(t)` for `m : ℤ`.
* `weierstrassHigh_add_one`, `weierstrassHigh_add_nat`, `weierstrassHigh_add_int`: `1`-periodicity
  of `g_α`.
* `weierstrassLow_lipschitz_bound`, `weierstrassHigh_holder_bound`: global Lipschitz bound on
  `f_α` and global `α`-Hölder bound on `g_α`.
* `exists_pos_lt_weierstrassHigh_ge_mul`, `weierstrassHigh_limsup_ratio_eq_top`: singularity
  `limsup_{t → 0^+} |g_α(t)| / t = +∞` via the dyadic sequence `t = 2^(-m)`.
* `weierstrassOscInf`, `weierstrassPath_oscillation_pos`, `exists_weierstrassPath_osc_ge`:
  uniform positive lower bound on `inf_{k : ℕ} sup_{v₁, v₂ ∈ [0, 1]} |h_α(v₁ + k) - h_α(v₂ + k)|`.

## Source correspondence

Corresponds to `main.tex`:
* `\label{eq:Weierstrass}`, `\label{lem:WeiHol}`, `\label{eq:LipHol}`, `\label{eq:ScalehAlp}`:
  `weierstrassPath`, `weierstrassLow`, `weierstrassHigh`, `weierstrassLow_lipschitz_bound`,
  `weierstrassHigh_holder_bound`, `weierstrassHigh_add_one`, `weierstrassPath_scale`.
* `\label{lem:LowerHolder}`, `\label{eq:GAlpSing}`, `\label{eq:Jordan}`:
  `weierstrassHigh_dyadic_lower`, `exists_pos_lt_weierstrassHigh_ge_mul`,
  `weierstrassHigh_limsup_ratio_eq_top`.
* Section 3.2.2 unlabelled lemma (lines 741–747): `weierstrassPath_oscillation_pos`.

-/

@[expose] public section

open Filter Set Real
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2206_12161

/-! ### Definitions of the Weierstrass-type path and its decompositions -/

section Definitions

/-- Low-frequency part $f_\alpha(t) = \sum_{n=0}^{\infty} 2^{n\alpha} \sin(2^{-n} \pi t)
= \sum_{k=-\infty}^{0} 2^{-k\alpha} \sin(2^k \pi t)$ of the Weierstrass-type path. -/
noncomputable def weierstrassLow (α t : ℝ) : ℝ :=
  ∑' n : ℕ, (2 : ℝ) ^ ((n : ℝ) * α) * Real.sin ((2 : ℝ) ^ (-(n : ℝ)) * Real.pi * t)

/-- Definitional unfolding of `weierstrassLow`. -/
lemma weierstrassLow_def (α t : ℝ) :
    weierstrassLow α t =
      ∑' n : ℕ, (2 : ℝ) ^ ((n : ℝ) * α) * Real.sin ((2 : ℝ) ^ (-(n : ℝ)) * Real.pi * t) :=
  rfl

/-- High-frequency part $g_\alpha(t) = \sum_{n=1}^{\infty} 2^{-n\alpha} \sin(2^n \pi t)$
of the Weierstrass-type path. -/
noncomputable def weierstrassHigh (α t : ℝ) : ℝ :=
  ∑' n : ℕ, (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)) *
    Real.sin ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) * Real.pi * t)

/-- Definitional unfolding of `weierstrassHigh`. -/
lemma weierstrassHigh_def (α t : ℝ) :
    weierstrassHigh α t =
      ∑' n : ℕ, (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)) *
        Real.sin ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) * Real.pi * t) :=
  rfl

/-- Full two-sided Weierstrass-type path
$h_\alpha(t) = f_\alpha(t) + g_\alpha(t) = \sum_{n=-\infty}^{\infty} 2^{-n\alpha} \sin(2^n \pi t)$.
-/
noncomputable def weierstrassPath (α t : ℝ) : ℝ :=
  weierstrassLow α t + weierstrassHigh α t

/-- Definitional unfolding of `weierstrassPath`. -/
lemma weierstrassPath_def (α t : ℝ) :
    weierstrassPath α t = weierstrassLow α t + weierstrassHigh α t :=
  rfl

/-- Finite high-frequency head
$g_\alpha^0(t) = \sum_{n=1}^{M-1} 2^{-n\alpha} \sin(2^n \pi t)$. -/
noncomputable def weierstrassHighHead (α : ℝ) (M : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ico 1 M,
    (2 : ℝ) ^ (-((n : ℝ) * α)) * Real.sin ((2 : ℝ) ^ (n : ℝ) * Real.pi * t)

/-- Definitional unfolding of `weierstrassHighHead`. -/
lemma weierstrassHighHead_def (α : ℝ) (M : ℕ) (t : ℝ) :
    weierstrassHighHead α M t =
      ∑ n ∈ Finset.Ico 1 M,
        (2 : ℝ) ^ (-((n : ℝ) * α)) * Real.sin ((2 : ℝ) ^ (n : ℝ) * Real.pi * t) :=
  rfl

/-- Dyadic high-frequency tail
$g_\alpha^M(t) = \sum_{n=M}^{\infty} 2^{-n\alpha} \sin(2^n \pi t)$. -/
noncomputable def weierstrassHighTail (α : ℝ) (M : ℕ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, (2 : ℝ) ^ (-(((M + k : ℕ) : ℝ) * α)) *
    Real.sin ((2 : ℝ) ^ (((M + k : ℕ) : ℝ)) * Real.pi * t)

/-- Definitional unfolding of `weierstrassHighTail`. -/
lemma weierstrassHighTail_def (α : ℝ) (M : ℕ) (t : ℝ) :
    weierstrassHighTail α M t =
      ∑' k : ℕ, (2 : ℝ) ^ (-(((M + k : ℕ) : ℝ) * α)) *
        Real.sin ((2 : ℝ) ^ (((M + k : ℕ) : ℝ)) * Real.pi * t) :=
  rfl

/-- Low-frequency Lipschitz constant $L_\alpha = \pi / (1 - 2^{\alpha - 1})$. -/
noncomputable def weierstrassLowLipConst (α : ℝ) : ℝ :=
  Real.pi / (1 - (2 : ℝ) ^ (α - 1))

/-- Definitional unfolding of `weierstrassLowLipConst`. -/
lemma weierstrassLowLipConst_def (α : ℝ) :
    weierstrassLowLipConst α = Real.pi / (1 - (2 : ℝ) ^ (α - 1)) :=
  rfl

/-- High-frequency $\alpha$-Hölder constant
$L'_\alpha = 2 \cdot 2^\alpha \cdot (\pi / (2^{1-\alpha} - 1) + 1 / (1 - 2^{-\alpha}))$. -/
noncomputable def weierstrassHighHolderConst (α : ℝ) : ℝ :=
  2 * (2 : ℝ) ^ α * (Real.pi / ((2 : ℝ) ^ (1 - α) - 1) + 1 / (1 - (2 : ℝ) ^ (-α)))

/-- Definitional unfolding of `weierstrassHighHolderConst`. -/
lemma weierstrassHighHolderConst_def (α : ℝ) :
    weierstrassHighHolderConst α =
      2 * (2 : ℝ) ^ α * (Real.pi / ((2 : ℝ) ^ (1 - α) - 1) + 1 / (1 - (2 : ℝ) ^ (-α))) :=
  rfl

end Definitions

/-! ### Summability, periodicity, scaling, and regularity of `h_α` -/

section BasicProperties

private lemma two_rpow_pos (x : ℝ) : (0 : ℝ) < (2 : ℝ) ^ x :=
  Real.rpow_pos_of_pos two_pos x

private lemma two_rpow_lt_one_of_neg {x : ℝ} (hx : x < 0) : (2 : ℝ) ^ x < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hx

private lemma two_rpow_gt_one_of_pos {x : ℝ} (hx : 0 < x) : 1 < (2 : ℝ) ^ x :=
  Real.one_lt_rpow one_lt_two hx

/-- Positivity of `weierstrassLowLipConst α` for `α < 1`. -/
theorem weierstrassLowLipConst_pos {α : ℝ} (hα1 : α < 1) : 0 < weierstrassLowLipConst α := by
  rw [weierstrassLowLipConst_def]
  have hlt : (2 : ℝ) ^ (α - 1) < 1 := two_rpow_lt_one_of_neg (by linarith)
  exact div_pos Real.pi_pos (by linarith)

/-- Positivity of `weierstrassHighHolderConst α` for `0 < α < 1`. -/
theorem weierstrassHighHolderConst_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < weierstrassHighHolderConst α := by
  rw [weierstrassHighHolderConst_def]
  have h1 : 1 < (2 : ℝ) ^ (1 - α) := two_rpow_gt_one_of_pos (by linarith)
  have h2 : (2 : ℝ) ^ (-α) < 1 := two_rpow_lt_one_of_neg (by linarith)
  have hpos1 : 0 < Real.pi / ((2 : ℝ) ^ (1 - α) - 1) := div_pos Real.pi_pos (by linarith)
  have hpos2 : 0 < 1 / (1 - (2 : ℝ) ^ (-α)) := div_pos one_pos (by linarith)
  positivity

/-- Absolute summability of the low-frequency series defining `weierstrassLow α t` for `α < 1`. -/
theorem summable_weierstrassLow {α : ℝ} (hα1 : α < 1) (t : ℝ) :
    Summable fun n : ℕ ↦
      (2 : ℝ) ^ ((n : ℝ) * α) * Real.sin ((2 : ℝ) ^ (-(n : ℝ)) * Real.pi * t) := by
  have hr_nn : 0 ≤ (2 : ℝ) ^ (α - 1) := (two_rpow_pos _).le
  have hr_lt : (2 : ℝ) ^ (α - 1) < 1 := two_rpow_lt_one_of_neg (by linarith)
  have hgeom : Summable fun n : ℕ ↦ (Real.pi * |t|) * ((2 : ℝ) ^ (α - 1)) ^ n :=
    (summable_geometric_of_lt_one hr_nn hr_lt).mul_left (Real.pi * |t|)
  refine Summable.of_norm_bounded hgeom fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (two_rpow_pos _)]
  have hsin : |Real.sin ((2 : ℝ) ^ (-(n : ℝ)) * Real.pi * t)| ≤
      (2 : ℝ) ^ (-(n : ℝ)) * Real.pi * |t| := by
    calc |Real.sin ((2 : ℝ) ^ (-(n : ℝ)) * Real.pi * t)|
        ≤ |(2 : ℝ) ^ (-(n : ℝ)) * Real.pi * t| := Real.abs_sin_le_abs
      _ = (2 : ℝ) ^ (-(n : ℝ)) * Real.pi * |t| := by
            rw [abs_mul, abs_mul, abs_of_pos (two_rpow_pos _), abs_of_pos Real.pi_pos]
  calc (2 : ℝ) ^ ((n : ℝ) * α) * |Real.sin ((2 : ℝ) ^ (-(n : ℝ)) * Real.pi * t)|
      ≤ (2 : ℝ) ^ ((n : ℝ) * α) * ((2 : ℝ) ^ (-(n : ℝ)) * Real.pi * |t|) :=
          mul_le_mul_of_nonneg_left hsin (two_rpow_pos _).le
    _ = (Real.pi * |t|) * ((2 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(n : ℝ))) := by ring
    _ = (Real.pi * |t|) * ((2 : ℝ) ^ (α - 1)) ^ n := by
          rw [← Real.rpow_add two_pos, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
          congr 2; ring

/-- Absolute summability of the high-frequency series defining `weierstrassHigh α t` for `α > 0`.
-/
theorem summable_weierstrassHigh {α : ℝ} (hα0 : 0 < α) (t : ℝ) :
    Summable fun n : ℕ ↦
      (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)) *
        Real.sin ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) * Real.pi * t) := by
  have hr_nn : 0 ≤ (2 : ℝ) ^ (-α) := (two_rpow_pos _).le
  have hr_lt : (2 : ℝ) ^ (-α) < 1 := two_rpow_lt_one_of_neg (by linarith)
  have hgeom : Summable fun n : ℕ ↦ (2 : ℝ) ^ (-α) * ((2 : ℝ) ^ (-α)) ^ n :=
    (summable_geometric_of_lt_one hr_nn hr_lt).mul_left _
  refine Summable.of_norm_bounded hgeom fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (two_rpow_pos _)]
  calc (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)) *
        |Real.sin ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) * Real.pi * t)|
      ≤ (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (two_rpow_pos _).le
    _ = (2 : ℝ) ^ (-α) * ((2 : ℝ) ^ (-α)) ^ n := by
        rw [mul_one, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
        congr 1; push_cast; ring

/-- Absolute summability of the dyadic tail series `weierstrassHighTail α M t` for `α > 0`. -/
theorem summable_weierstrassHighTail {α : ℝ} (hα0 : 0 < α) (M : ℕ) (t : ℝ) :
    Summable fun k : ℕ ↦
      (2 : ℝ) ^ (-(((M + k : ℕ) : ℝ) * α)) *
        Real.sin ((2 : ℝ) ^ (((M + k : ℕ) : ℝ)) * Real.pi * t) := by
  have hr_nn : 0 ≤ (2 : ℝ) ^ (-α) := (two_rpow_pos _).le
  have hr_lt : (2 : ℝ) ^ (-α) < 1 := two_rpow_lt_one_of_neg (by linarith)
  have hgeom : Summable fun k : ℕ ↦ (2 : ℝ) ^ (-((M : ℝ) * α)) * ((2 : ℝ) ^ (-α)) ^ k :=
    (summable_geometric_of_lt_one hr_nn hr_lt).mul_left _
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (two_rpow_pos _)]
  calc (2 : ℝ) ^ (-(((M + k : ℕ) : ℝ) * α)) *
        |Real.sin ((2 : ℝ) ^ (((M + k : ℕ) : ℝ)) * Real.pi * t)|
      ≤ (2 : ℝ) ^ (-(((M + k : ℕ) : ℝ) * α)) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (two_rpow_pos _).le
    _ = (2 : ℝ) ^ (-((M : ℝ) * α)) * ((2 : ℝ) ^ (-α)) ^ k := by
        rw [mul_one, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
        congr 1; push_cast; ring

/-- Decomposition `g_α(t) = g_α^0(t) + g_α^M(t)` for every `M ≥ 1` and `α > 0`. -/
theorem weierstrassHigh_eq_head_add_tail {α : ℝ} (hα0 : 0 < α) {M : ℕ} (hM : 1 ≤ M) (t : ℝ) :
    weierstrassHigh α t = weierstrassHighHead α M t + weierstrassHighTail α M t := by
  rw [weierstrassHigh_def, weierstrassHighHead_def, weierstrassHighTail_def]
  have hsum := summable_weierstrassHigh hα0 t
  have hsplit := hsum.sum_add_tsum_nat_add (M - 1)
  rw [← hsplit]
  congr 1
  · refine Finset.sum_bij (fun n _ ↦ n + 1) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_range] at hn
      simp only [Finset.mem_Ico]
      omega
    · intro a _ b _ hab; omega
    · intro b hb
      simp only [Finset.mem_Ico] at hb
      exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro n _; rfl
  · refine tsum_congr fun k ↦ ?_
    have hk : k + (M - 1) + 1 = M + k := by omega
    rw [hk]

/-- `1`-periodicity of `weierstrassHigh`: `g_α(t + 1) = g_α(t)`. -/
theorem weierstrassHigh_add_one (α t : ℝ) :
    weierstrassHigh α (t + 1) = weierstrassHigh α t := by
  rw [weierstrassHigh_def, weierstrassHigh_def]
  refine tsum_congr fun n ↦ ?_
  congr 1
  have hexp : (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) * Real.pi * (t + 1) =
      (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) * Real.pi * t +
        ((2 ^ n : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [Real.rpow_natCast, pow_succ]
    push_cast; ring
  rw [hexp, Real.sin_add_nat_mul_two_pi]

/-- Integer-shift periodicity `g_α(t + k) = g_α(t)` for every `k : ℕ`. -/
theorem weierstrassHigh_add_nat (α t : ℝ) (k : ℕ) :
    weierstrassHigh α (t + k) = weierstrassHigh α t := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc, weierstrassHigh_add_one, ih]

/-- Integer-shift periodicity `g_α(t + k) = g_α(t)` for every `k : ℤ`. -/
theorem weierstrassHigh_add_int (α t : ℝ) (k : ℤ) :
    weierstrassHigh α (t + k) = weierstrassHigh α t := by
  rw [weierstrassHigh_def, weierstrassHigh_def]
  refine tsum_congr fun n ↦ ?_
  congr 1
  have hexp : (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) * Real.pi * (t + k) =
      (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) * Real.pi * t +
        ((k * (2 ^ n : ℕ) : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [Real.rpow_natCast, pow_succ]
    push_cast; ring
  rw [hexp, Real.sin_add_int_mul_two_pi]

/-- Value at zero: `f_α(0) = 0`. -/
@[simp] theorem weierstrassLow_zero (α : ℝ) : weierstrassLow α 0 = 0 := by
  simp [weierstrassLow_def]

/-- Value of `weierstrassHigh` at zero. -/
@[simp] theorem weierstrassHigh_zero (α : ℝ) : weierstrassHigh α 0 = 0 := by
  simp [weierstrassHigh_def]

/-- Value of `weierstrassPath` at zero. -/
@[simp] theorem weierstrassPath_zero (α : ℝ) : weierstrassPath α 0 = 0 := by
  simp [weierstrassPath_def]

/-- Single-step dyadic scaling `h_α(2t) = 2^α h_α(t)` for `0 < α < 1`. -/
theorem weierstrassPath_two_mul {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    weierstrassPath α (2 * t) = (2 : ℝ) ^ α * weierstrassPath α t := by
  have hlow_sum := summable_weierstrassLow hα1 (2 * t)
  have hhigh_sum := summable_weierstrassHigh hα0 t
  have hlow_split : weierstrassLow α (2 * t) =
      (2 : ℝ) ^ (((0 : ℕ) : ℝ) * α) *
        Real.sin ((2 : ℝ) ^ (-((0 : ℕ) : ℝ)) * Real.pi * (2 * t)) +
      ∑' n : ℕ, (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * α) *
        Real.sin ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) * Real.pi * (2 * t)) :=
    hlow_sum.tsum_eq_zero_add
  have hhigh_split : weierstrassHigh α t =
      (2 : ℝ) ^ (-(((0 + 1 : ℕ) : ℝ) * α)) *
        Real.sin ((2 : ℝ) ^ (((0 + 1 : ℕ) : ℝ)) * Real.pi * t) +
      ∑' n : ℕ, (2 : ℝ) ^ (-(((n + 1 + 1 : ℕ) : ℝ) * α)) *
        Real.sin ((2 : ℝ) ^ (((n + 1 + 1 : ℕ) : ℝ)) * Real.pi * t) :=
    hhigh_sum.tsum_eq_zero_add
  have hterm0 :
      (2 : ℝ) ^ (((0 : ℕ) : ℝ) * α) *
        Real.sin ((2 : ℝ) ^ (-((0 : ℕ) : ℝ)) * Real.pi * (2 * t)) =
      (2 : ℝ) ^ α *
        ((2 : ℝ) ^ (-(((0 + 1 : ℕ) : ℝ) * α)) *
          Real.sin ((2 : ℝ) ^ (((0 + 1 : ℕ) : ℝ)) * Real.pi * t)) := by
    simp only [Nat.cast_zero, zero_mul, neg_zero, Real.rpow_zero, one_mul, zero_add, Nat.cast_one,
      Real.rpow_one]
    have h1 : (2 : ℝ) ^ α * (2 : ℝ) ^ (-α) = 1 := by
      rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
    rw [← mul_assoc ((2 : ℝ) ^ α), h1, one_mul]
    congr 1; ring
  have hlow_shift :
      (∑' n : ℕ, (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * α) *
        Real.sin ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) * Real.pi * (2 * t))) =
      (2 : ℝ) ^ α * weierstrassLow α t := by
    rw [weierstrassLow_def, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hpow : (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * α) = (2 : ℝ) ^ α * (2 : ℝ) ^ ((n : ℝ) * α) := by
      rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
    have h2 : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) * 2 = (2 : ℝ) ^ (-(n : ℝ)) := by
      have h' : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (1 : ℝ) = (2 : ℝ) ^ (-(n : ℝ)) := by
        rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
      simpa using h'
    have harg : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) * Real.pi * (2 * t) =
        (2 : ℝ) ^ (-(n : ℝ)) * Real.pi * t := by
      calc (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) * Real.pi * (2 * t)
          = ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) * 2) * Real.pi * t := by ring
        _ = (2 : ℝ) ^ (-(n : ℝ)) * Real.pi * t := by rw [h2]
    rw [hpow, harg, mul_assoc]
  have hhigh_shift :
      weierstrassHigh α (2 * t) =
      (2 : ℝ) ^ α *
        ∑' n : ℕ, (2 : ℝ) ^ (-(((n + 1 + 1 : ℕ) : ℝ) * α)) *
          Real.sin ((2 : ℝ) ^ (((n + 1 + 1 : ℕ) : ℝ)) * Real.pi * t) := by
    rw [weierstrassHigh_def, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hpow : (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)) =
        (2 : ℝ) ^ α * (2 : ℝ) ^ (-(((n + 1 + 1 : ℕ) : ℝ) * α)) := by
      rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
    have h2 : (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) * 2 = (2 : ℝ) ^ (((n + 1 + 1 : ℕ) : ℝ)) := by
      have h' : (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (1 : ℝ) =
          (2 : ℝ) ^ (((n + 1 + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
      simpa using h'
    have harg : (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) * Real.pi * (2 * t) =
        (2 : ℝ) ^ (((n + 1 + 1 : ℕ) : ℝ)) * Real.pi * t := by
      calc (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) * Real.pi * (2 * t)
          = ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) * 2) * Real.pi * t := by ring
        _ = (2 : ℝ) ^ (((n + 1 + 1 : ℕ) : ℝ)) * Real.pi * t := by rw [h2]
    rw [hpow, harg, mul_assoc]
  rw [weierstrassPath_def, weierstrassPath_def, hlow_split, hhigh_split, hterm0, hlow_shift,
    hhigh_shift]
  ring

/-- Dyadic scaling identity `h_α(2^m t) = 2^(m α) h_α(t)` for every `m : ℤ` and `0 < α < 1`. -/
theorem weierstrassPath_scale {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m : ℤ) (t : ℝ) :
    weierstrassPath α ((2 : ℝ) ^ (m : ℝ) * t) =
      (2 : ℝ) ^ ((m : ℝ) * α) * weierstrassPath α t := by
  have hnat : ∀ n : ℕ, ∀ s : ℝ,
      weierstrassPath α ((2 : ℝ) ^ (n : ℝ) * s) =
        (2 : ℝ) ^ ((n : ℝ) * α) * weierstrassPath α s := by
    intro n
    induction n with
    | zero => intro s; simp
    | succ n ih =>
        intro s
        have hstep : (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) * s = 2 * ((2 : ℝ) ^ (n : ℝ) * s) := by
          rw [Nat.cast_succ, Real.rpow_add two_pos, Real.rpow_one]; ring
        rw [hstep, weierstrassPath_two_mul hα0 hα1, ih s, ← mul_assoc, ← Real.rpow_add two_pos]
        congr 2; push_cast; ring
  cases m with
  | ofNat n =>
      simpa using hnat n t
  | negSucc n =>
      have hpos := hnat (n + 1) ((2 : ℝ) ^ (Int.negSucc n : ℝ) * t)
      have hcancel :
          (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ (Int.negSucc n : ℝ) * t) = t := by
        rw [← mul_assoc, ← Real.rpow_add two_pos]
        have hexp : (((n + 1 : ℕ) : ℝ)) + (Int.negSucc n : ℝ) = 0 := by
          simp [Int.cast_negSucc]
        rw [hexp, Real.rpow_zero, one_mul]
      rw [hcancel] at hpos
      have hinv :
          (2 : ℝ) ^ ((Int.negSucc n : ℝ) * α) * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * α) = 1 := by
        rw [← Real.rpow_add two_pos]
        have hexp : (Int.negSucc n : ℝ) * α + (((n + 1 : ℕ) : ℝ) * α) = 0 := by
          simp [Int.cast_negSucc]; ring
        rw [hexp, Real.rpow_zero]
      calc weierstrassPath α ((2 : ℝ) ^ (Int.negSucc n : ℝ) * t)
          = ((2 : ℝ) ^ ((Int.negSucc n : ℝ) * α) * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * α)) *
              weierstrassPath α ((2 : ℝ) ^ (Int.negSucc n : ℝ) * t) := by rw [hinv, one_mul]
        _ = (2 : ℝ) ^ ((Int.negSucc n : ℝ) * α) *
              ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * α) *
                weierstrassPath α ((2 : ℝ) ^ (Int.negSucc n : ℝ) * t)) := by ring
        _ = (2 : ℝ) ^ ((Int.negSucc n : ℝ) * α) * weierstrassPath α t := by rw [← hpos]

/-- Global Lipschitz bound `|f_α(t) - f_α(s)| ≤ weierstrassLowLipConst α * |t - s|` for `α < 1`.
-/
theorem weierstrassLow_lipschitz_bound {α : ℝ} (hα1 : α < 1) (s t : ℝ) :
    |weierstrassLow α t - weierstrassLow α s| ≤ weierstrassLowLipConst α * |t - s| := by
  have ht := summable_weierstrassLow hα1 t
  have hs := summable_weierstrassLow hα1 s
  have hsub : weierstrassLow α t - weierstrassLow α s =
      ∑' n : ℕ, (2 : ℝ) ^ ((n : ℝ) * α) *
        (Real.sin ((2 : ℝ) ^ (-(n : ℝ)) * Real.pi * t) -
          Real.sin ((2 : ℝ) ^ (-(n : ℝ)) * Real.pi * s)) := by
    rw [weierstrassLow_def, weierstrassLow_def, ← ht.tsum_sub hs]
    refine tsum_congr fun n ↦ by ring
  rw [hsub]
  have hr_nn : 0 ≤ (2 : ℝ) ^ (α - 1) := (two_rpow_pos _).le
  have hr_lt : (2 : ℝ) ^ (α - 1) < 1 := two_rpow_lt_one_of_neg (by linarith)
  have hgeom : Summable fun n : ℕ ↦ (Real.pi * |t - s|) * ((2 : ℝ) ^ (α - 1)) ^ n :=
    (summable_geometric_of_lt_one hr_nn hr_lt).mul_left _
  have hterm : ∀ n : ℕ,
      ‖(2 : ℝ) ^ ((n : ℝ) * α) *
        (Real.sin ((2 : ℝ) ^ (-(n : ℝ)) * Real.pi * t) -
          Real.sin ((2 : ℝ) ^ (-(n : ℝ)) * Real.pi * s))‖ ≤
      (Real.pi * |t - s|) * ((2 : ℝ) ^ (α - 1)) ^ n := fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (two_rpow_pos _)]
    have hlip : |Real.sin ((2 : ℝ) ^ (-(n : ℝ)) * Real.pi * t) -
        Real.sin ((2 : ℝ) ^ (-(n : ℝ)) * Real.pi * s)| ≤
        (2 : ℝ) ^ (-(n : ℝ)) * Real.pi * |t - s| := by
      have h1 := Real.abs_sin_sub_sin_le ((2 : ℝ) ^ (-(n : ℝ)) * Real.pi * t)
        ((2 : ℝ) ^ (-(n : ℝ)) * Real.pi * s)
      calc |Real.sin ((2 : ℝ) ^ (-(n : ℝ)) * Real.pi * t) -
              Real.sin ((2 : ℝ) ^ (-(n : ℝ)) * Real.pi * s)|
          ≤ |(2 : ℝ) ^ (-(n : ℝ)) * Real.pi * t - (2 : ℝ) ^ (-(n : ℝ)) * Real.pi * s| := h1
        _ = |(2 : ℝ) ^ (-(n : ℝ)) * Real.pi * (t - s)| := by ring_nf
        _ = (2 : ℝ) ^ (-(n : ℝ)) * Real.pi * |t - s| := by
            rw [abs_mul, abs_mul, abs_of_pos (two_rpow_pos _), abs_of_pos Real.pi_pos]
    calc (2 : ℝ) ^ ((n : ℝ) * α) *
          |Real.sin ((2 : ℝ) ^ (-(n : ℝ)) * Real.pi * t) -
            Real.sin ((2 : ℝ) ^ (-(n : ℝ)) * Real.pi * s)|
        ≤ (2 : ℝ) ^ ((n : ℝ) * α) * ((2 : ℝ) ^ (-(n : ℝ)) * Real.pi * |t - s|) :=
            mul_le_mul_of_nonneg_left hlip (two_rpow_pos _).le
      _ = (Real.pi * |t - s|) * ((2 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(n : ℝ))) := by ring
      _ = (Real.pi * |t - s|) * ((2 : ℝ) ^ (α - 1)) ^ n := by
            rw [← Real.rpow_add two_pos, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
            congr 2; ring
  have hsum_norm : Summable fun n : ℕ ↦
      ‖(2 : ℝ) ^ ((n : ℝ) * α) *
        (Real.sin ((2 : ℝ) ^ (-(n : ℝ)) * Real.pi * t) -
          Real.sin ((2 : ℝ) ^ (-(n : ℝ)) * Real.pi * s))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hgeom
  have hbound : ‖∑' n : ℕ, (2 : ℝ) ^ ((n : ℝ) * α) *
      (Real.sin ((2 : ℝ) ^ (-(n : ℝ)) * Real.pi * t) -
        Real.sin ((2 : ℝ) ^ (-(n : ℝ)) * Real.pi * s))‖ ≤
      ∑' n : ℕ, (Real.pi * |t - s|) * ((2 : ℝ) ^ (α - 1)) ^ n :=
    (norm_tsum_le_tsum_norm hsum_norm).trans (Summable.tsum_le_tsum hterm hsum_norm hgeom)
  rw [Real.norm_eq_abs] at hbound
  refine hbound.trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt, weierstrassLowLipConst_def]
  ring

/-- Global uniform bound on `weierstrassHigh`: `|g_α(t)| ≤ 2^(-α) / (1 - 2^(-α))`. -/
theorem weierstrassHigh_abs_le {α : ℝ} (hα0 : 0 < α) (t : ℝ) :
    |weierstrassHigh α t| ≤ (2 : ℝ) ^ (-α) / (1 - (2 : ℝ) ^ (-α)) := by
  have hr_nn : 0 ≤ (2 : ℝ) ^ (-α) := (two_rpow_pos _).le
  have hr_lt : (2 : ℝ) ^ (-α) < 1 := two_rpow_lt_one_of_neg (by linarith)
  have hgeom : Summable fun n : ℕ ↦ (2 : ℝ) ^ (-α) * ((2 : ℝ) ^ (-α)) ^ n :=
    (summable_geometric_of_lt_one hr_nn hr_lt).mul_left _
  have hterm : ∀ n : ℕ,
      ‖(2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)) *
        Real.sin ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) * Real.pi * t)‖ ≤
      (2 : ℝ) ^ (-α) * ((2 : ℝ) ^ (-α)) ^ n := fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (two_rpow_pos _)]
    calc (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)) *
          |Real.sin ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) * Real.pi * t)|
        ≤ (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (two_rpow_pos _).le
      _ = (2 : ℝ) ^ (-α) * ((2 : ℝ) ^ (-α)) ^ n := by
            rw [mul_one, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
            congr 1; push_cast; ring
  have hsum_norm : Summable fun n : ℕ ↦
      ‖(2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)) *
        Real.sin ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) * Real.pi * t)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hgeom
  have hbound := (norm_tsum_le_tsum_norm hsum_norm).trans
    (Summable.tsum_le_tsum hterm hsum_norm hgeom)
  rw [Real.norm_eq_abs, ← weierstrassHigh_def] at hbound
  refine hbound.trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt]
  ring

private lemma weierstrassHigh_holder_aux {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {s t : ℝ} (h0 : 0 < t - s) (h1 : t - s ≤ 1) :
    |weierstrassHigh α t - weierstrassHigh α s| ≤
      weierstrassHighHolderConst α * (t - s) ^ α := by
  have ht := summable_weierstrassHigh hα0 t
  have hs := summable_weierstrassHigh hα0 s
  have hdiff : weierstrassHigh α t - weierstrassHigh α s =
      ∑' n : ℕ, (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)) *
        (2 * Real.sin ((2 : ℝ) ^ (n : ℝ) * Real.pi * (t - s)) *
          Real.cos ((2 : ℝ) ^ (n : ℝ) * Real.pi * (t + s))) := by
    rw [weierstrassHigh_def, weierstrassHigh_def, ← ht.tsum_sub hs]
    refine tsum_congr fun n ↦ ?_
    rw [← mul_sub]
    congr 1
    have hsin := Real.sin_sub_sin ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) * Real.pi * t)
      ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) * Real.pi * s)
    have hhalf : ∀ x : ℝ, ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) * Real.pi * x) / 2 =
        (2 : ℝ) ^ (n : ℝ) * Real.pi * x := fun x ↦ by
      rw [Nat.cast_succ, Real.rpow_add two_pos, Real.rpow_one]; ring
    rw [hsin]
    have h1' : ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) * Real.pi * t -
        (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) * Real.pi * s) / 2 =
        (2 : ℝ) ^ (n : ℝ) * Real.pi * (t - s) := by
      rw [← mul_sub, hhalf]
    have h2' : ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) * Real.pi * t +
        (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) * Real.pi * s) / 2 =
        (2 : ℝ) ^ (n : ℝ) * Real.pi * (t + s) := by
      rw [← mul_add, hhalf]
    rw [h1', h2']
  have hlog_nn : 0 ≤ -Real.logb 2 (t - s) := by
    have : Real.logb 2 (t - s) ≤ 0 := Real.logb_nonpos one_lt_two h0.le h1
    linarith
  set N : ℕ := ⌊-Real.logb 2 (t - s)⌋₊
  have hN_le : (N : ℝ) ≤ -Real.logb 2 (t - s) := Nat.floor_le hlog_nn
  have hN_gt : -Real.logb 2 (t - s) < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hts_le : t - s ≤ (2 : ℝ) ^ (-(N : ℝ)) := by
    have hle : Real.logb 2 (t - s) ≤ -(N : ℝ) := by linarith
    calc t - s = (2 : ℝ) ^ (Real.logb 2 (t - s)) := (Real.rpow_logb two_pos (by norm_num) h0).symm
      _ ≤ (2 : ℝ) ^ (-(N : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two hle
  have hts_gt : (2 : ℝ) ^ (-((N : ℝ) + 1)) < t - s := by
    have hlt : -((N : ℝ) + 1) < Real.logb 2 (t - s) := by linarith
    calc (2 : ℝ) ^ (-((N : ℝ) + 1))
        < (2 : ℝ) ^ (Real.logb 2 (t - s)) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt
      _ = t - s := Real.rpow_logb two_pos (by norm_num) h0
  have hsum_diff : Summable fun n : ℕ ↦
      (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)) *
        (2 * Real.sin ((2 : ℝ) ^ (n : ℝ) * Real.pi * (t - s)) *
          Real.cos ((2 : ℝ) ^ (n : ℝ) * Real.pi * (t + s))) := by
    have hr_nn : 0 ≤ (2 : ℝ) ^ (-α) := (two_rpow_pos _).le
    have hr_lt : (2 : ℝ) ^ (-α) < 1 := two_rpow_lt_one_of_neg (by linarith)
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hr_nn hr_lt).mul_left (2 * (2 : ℝ) ^ (-α))) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (two_rpow_pos _), abs_mul, abs_mul,
      abs_of_pos two_pos]
    have hcs : |Real.sin ((2 : ℝ) ^ (n : ℝ) * Real.pi * (t - s))| *
        |Real.cos ((2 : ℝ) ^ (n : ℝ) * Real.pi * (t + s))| ≤ 1 := by
      simpa using mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
        (abs_nonneg _) zero_le_one
    calc (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)) *
          (2 * |Real.sin ((2 : ℝ) ^ (n : ℝ) * Real.pi * (t - s))| *
            |Real.cos ((2 : ℝ) ^ (n : ℝ) * Real.pi * (t + s))|)
        = 2 * (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)) *
            (|Real.sin ((2 : ℝ) ^ (n : ℝ) * Real.pi * (t - s))| *
              |Real.cos ((2 : ℝ) ^ (n : ℝ) * Real.pi * (t + s))|) := by ring
      _ ≤ 2 * (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)) * 1 :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = 2 * (2 : ℝ) ^ (-α) * ((2 : ℝ) ^ (-α)) ^ n := by
            rw [mul_one, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, mul_assoc,
              ← Real.rpow_add two_pos]
            congr 2; push_cast; ring
  rw [hdiff, ← hsum_diff.sum_add_tsum_nat_add N]
  have hhead : |∑ n ∈ Finset.range N, (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)) *
      (2 * Real.sin ((2 : ℝ) ^ (n : ℝ) * Real.pi * (t - s)) *
        Real.cos ((2 : ℝ) ^ (n : ℝ) * Real.pi * (t + s)))| ≤
      2 * (Real.pi / ((2 : ℝ) ^ (1 - α) - 1)) * (2 : ℝ) ^ (-((N : ℝ) * α)) := by
    have hstep1 : |∑ n ∈ Finset.range N, (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)) *
        (2 * Real.sin ((2 : ℝ) ^ (n : ℝ) * Real.pi * (t - s)) *
          Real.cos ((2 : ℝ) ^ (n : ℝ) * Real.pi * (t + s)))| ≤
        ∑ n ∈ Finset.range N,
          2 * Real.pi * (t - s) * (2 : ℝ) ^ (-α) * ((2 : ℝ) ^ (1 - α)) ^ n := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
      rw [abs_mul, abs_of_pos (two_rpow_pos _), abs_mul, abs_mul, abs_of_pos two_pos]
      have hsin : |Real.sin ((2 : ℝ) ^ (n : ℝ) * Real.pi * (t - s))| ≤
          (2 : ℝ) ^ (n : ℝ) * Real.pi * (t - s) := by
        calc |Real.sin ((2 : ℝ) ^ (n : ℝ) * Real.pi * (t - s))|
            ≤ |(2 : ℝ) ^ (n : ℝ) * Real.pi * (t - s)| := Real.abs_sin_le_abs
          _ = (2 : ℝ) ^ (n : ℝ) * Real.pi * (t - s) :=
              abs_of_pos (by positivity)
      have hprod : |Real.sin ((2 : ℝ) ^ (n : ℝ) * Real.pi * (t - s))| *
          |Real.cos ((2 : ℝ) ^ (n : ℝ) * Real.pi * (t + s))| ≤
          (2 : ℝ) ^ (n : ℝ) * Real.pi * (t - s) := by
        calc _ ≤ ((2 : ℝ) ^ (n : ℝ) * Real.pi * (t - s)) * 1 :=
              mul_le_mul hsin (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
          _ = _ := mul_one _
      have h2eq : (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)) * (2 : ℝ) ^ (n : ℝ) =
          (2 : ℝ) ^ (-α) * ((2 : ℝ) ^ (1 - α)) ^ n := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
          ← Real.rpow_add two_pos]
        congr 1; push_cast; ring
      calc (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)) *
            (2 * |Real.sin ((2 : ℝ) ^ (n : ℝ) * Real.pi * (t - s))| *
              |Real.cos ((2 : ℝ) ^ (n : ℝ) * Real.pi * (t + s))|)
          = 2 * (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)) *
              (|Real.sin ((2 : ℝ) ^ (n : ℝ) * Real.pi * (t - s))| *
                |Real.cos ((2 : ℝ) ^ (n : ℝ) * Real.pi * (t + s))|) := by ring
        _ ≤ 2 * (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)) *
              ((2 : ℝ) ^ (n : ℝ) * Real.pi * (t - s)) :=
              mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = 2 * Real.pi * (t - s) *
              ((2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)) * (2 : ℝ) ^ (n : ℝ)) := by ring
        _ = 2 * Real.pi * (t - s) * ((2 : ℝ) ^ (-α) * ((2 : ℝ) ^ (1 - α)) ^ n) := by rw [h2eq]
        _ = 2 * Real.pi * (t - s) * (2 : ℝ) ^ (-α) * ((2 : ℝ) ^ (1 - α)) ^ n := by ring
    refine hstep1.trans ?_
    rw [← Finset.mul_sum]
    have hgt1 : 1 < (2 : ℝ) ^ (1 - α) := two_rpow_gt_one_of_pos (by linarith)
    have hgeom_sum : ∑ n ∈ Finset.range N, ((2 : ℝ) ^ (1 - α)) ^ n =
        (((2 : ℝ) ^ (1 - α)) ^ N - 1) / ((2 : ℝ) ^ (1 - α) - 1) :=
      eq_div_of_mul_eq (by linarith) (geom_sum_mul ((2 : ℝ) ^ (1 - α)) N)
    rw [hgeom_sum]
    have hnum_le : ((2 : ℝ) ^ (1 - α)) ^ N - 1 ≤ (2 : ℝ) ^ ((N : ℝ) * (1 - α)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, mul_comm]; linarith
    have h2neg : (2 : ℝ) ^ (-α) ≤ 1 := (two_rpow_lt_one_of_neg (by linarith)).le
    have hdenom_pos : 0 < (2 : ℝ) ^ (1 - α) - 1 := by linarith
    calc 2 * Real.pi * (t - s) * (2 : ℝ) ^ (-α) *
          ((((2 : ℝ) ^ (1 - α)) ^ N - 1) / ((2 : ℝ) ^ (1 - α) - 1))
        ≤ 2 * Real.pi * (2 : ℝ) ^ (-(N : ℝ)) * 1 *
            ((2 : ℝ) ^ ((N : ℝ) * (1 - α)) / ((2 : ℝ) ^ (1 - α) - 1)) := by
            have h1' : 0 ≤ (((2 : ℝ) ^ (1 - α)) ^ N - 1) / ((2 : ℝ) ^ (1 - α) - 1) := by
              rw [← hgeom_sum]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
            have h2' : 2 * Real.pi * (t - s) * (2 : ℝ) ^ (-α) ≤
                2 * Real.pi * (2 : ℝ) ^ (-(N : ℝ)) * 1 := by
              have ha : 2 * Real.pi * (t - s) ≤ 2 * Real.pi * (2 : ℝ) ^ (-(N : ℝ)) :=
                mul_le_mul_of_nonneg_left hts_le (by positivity)
              exact mul_le_mul ha h2neg (two_rpow_pos _).le (by positivity)
            exact mul_le_mul h2' (div_le_div_of_nonneg_right hnum_le hdenom_pos.le)
              h1' (by positivity)
      _ = 2 * (Real.pi / ((2 : ℝ) ^ (1 - α) - 1)) *
            ((2 : ℝ) ^ (-(N : ℝ)) * (2 : ℝ) ^ ((N : ℝ) * (1 - α))) := by ring
      _ = 2 * (Real.pi / ((2 : ℝ) ^ (1 - α) - 1)) * (2 : ℝ) ^ (-((N : ℝ) * α)) := by
            rw [← Real.rpow_add two_pos]; congr 2; ring
  have htail : |∑' k : ℕ, (2 : ℝ) ^ (-(((k + N + 1 : ℕ) : ℝ) * α)) *
      (2 * Real.sin ((2 : ℝ) ^ (((k + N : ℕ) : ℝ)) * Real.pi * (t - s)) *
        Real.cos ((2 : ℝ) ^ (((k + N : ℕ) : ℝ)) * Real.pi * (t + s)))| ≤
      2 * (1 / (1 - (2 : ℝ) ^ (-α))) * (2 : ℝ) ^ (-((N : ℝ) * α)) := by
    have hr_nn : 0 ≤ (2 : ℝ) ^ (-α) := (two_rpow_pos _).le
    have hr_lt : (2 : ℝ) ^ (-α) < 1 := two_rpow_lt_one_of_neg (by linarith)
    have hgeom : Summable fun k : ℕ ↦
        (2 * (2 : ℝ) ^ (-((N : ℝ) * α))) * ((2 : ℝ) ^ (-α)) ^ k :=
      (summable_geometric_of_lt_one hr_nn hr_lt).mul_left _
    have hterm : ∀ k : ℕ,
        ‖(2 : ℝ) ^ (-(((k + N + 1 : ℕ) : ℝ) * α)) *
          (2 * Real.sin ((2 : ℝ) ^ (((k + N : ℕ) : ℝ)) * Real.pi * (t - s)) *
            Real.cos ((2 : ℝ) ^ (((k + N : ℕ) : ℝ)) * Real.pi * (t + s)))‖ ≤
        (2 * (2 : ℝ) ^ (-((N : ℝ) * α))) * ((2 : ℝ) ^ (-α)) ^ k := fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (two_rpow_pos _), abs_mul, abs_mul,
        abs_of_pos two_pos]
      have hcs : |Real.sin ((2 : ℝ) ^ (((k + N : ℕ) : ℝ)) * Real.pi * (t - s))| *
          |Real.cos ((2 : ℝ) ^ (((k + N : ℕ) : ℝ)) * Real.pi * (t + s))| ≤ 1 := by
        simpa using mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
          (abs_nonneg _) zero_le_one
      calc (2 : ℝ) ^ (-(((k + N + 1 : ℕ) : ℝ) * α)) *
            (2 * |Real.sin ((2 : ℝ) ^ (((k + N : ℕ) : ℝ)) * Real.pi * (t - s))| *
              |Real.cos ((2 : ℝ) ^ (((k + N : ℕ) : ℝ)) * Real.pi * (t + s))|)
          = 2 * (2 : ℝ) ^ (-(((k + N + 1 : ℕ) : ℝ) * α)) *
              (|Real.sin ((2 : ℝ) ^ (((k + N : ℕ) : ℝ)) * Real.pi * (t - s))| *
                |Real.cos ((2 : ℝ) ^ (((k + N : ℕ) : ℝ)) * Real.pi * (t + s))|) := by ring
        _ ≤ 2 * (2 : ℝ) ^ (-(((k + N + 1 : ℕ) : ℝ) * α)) * 1 :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
        _ ≤ 2 * (2 : ℝ) ^ (-(((k + N : ℕ) : ℝ) * α)) := by
              rw [mul_one]
              refine mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) zero_le_two
              push_cast; linarith
        _ = (2 * (2 : ℝ) ^ (-((N : ℝ) * α))) * ((2 : ℝ) ^ (-α)) ^ k := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, mul_assoc,
                ← Real.rpow_add two_pos]
              congr 2; push_cast; ring
    have hsum_norm : Summable fun k : ℕ ↦
        ‖(2 : ℝ) ^ (-(((k + N + 1 : ℕ) : ℝ) * α)) *
          (2 * Real.sin ((2 : ℝ) ^ (((k + N : ℕ) : ℝ)) * Real.pi * (t - s)) *
            Real.cos ((2 : ℝ) ^ (((k + N : ℕ) : ℝ)) * Real.pi * (t + s)))‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hgeom
    have hbd := (norm_tsum_le_tsum_norm hsum_norm).trans
      (Summable.tsum_le_tsum hterm hsum_norm hgeom)
    rw [Real.norm_eq_abs] at hbd
    refine hbd.trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt]
    ring
  have hpow_le : (2 : ℝ) ^ (-((N : ℝ) * α)) ≤ (2 : ℝ) ^ α * (t - s) ^ α := by
    have h1' : (2 : ℝ) ^ (-((N : ℝ) + 1) * α) ≤ (t - s) ^ α := by
      rw [Real.rpow_mul two_pos.le]
      exact Real.rpow_le_rpow (two_rpow_pos _).le hts_gt.le hα0.le
    calc (2 : ℝ) ^ (-((N : ℝ) * α))
        = (2 : ℝ) ^ α * (2 : ℝ) ^ (-((N : ℝ) + 1) * α) := by
            rw [← Real.rpow_add two_pos]; congr 1; ring
      _ ≤ (2 : ℝ) ^ α * (t - s) ^ α := mul_le_mul_of_nonneg_left h1' (two_rpow_pos _).le
  have hcomb := (abs_add_le _ _).trans (add_le_add hhead htail)
  calc |∑ n ∈ Finset.range N, (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)) *
          (2 * Real.sin ((2 : ℝ) ^ (n : ℝ) * Real.pi * (t - s)) *
            Real.cos ((2 : ℝ) ^ (n : ℝ) * Real.pi * (t + s))) +
        ∑' k : ℕ, (2 : ℝ) ^ (-(((k + N + 1 : ℕ) : ℝ) * α)) *
          (2 * Real.sin ((2 : ℝ) ^ (((k + N : ℕ) : ℝ)) * Real.pi * (t - s)) *
            Real.cos ((2 : ℝ) ^ (((k + N : ℕ) : ℝ)) * Real.pi * (t + s)))|
      ≤ 2 * (Real.pi / ((2 : ℝ) ^ (1 - α) - 1) + 1 / (1 - (2 : ℝ) ^ (-α))) *
          (2 : ℝ) ^ (-((N : ℝ) * α)) := by linarith
    _ ≤ 2 * (Real.pi / ((2 : ℝ) ^ (1 - α) - 1) + 1 / (1 - (2 : ℝ) ^ (-α))) *
          ((2 : ℝ) ^ α * (t - s) ^ α) := by
          have hpos : 0 ≤ 2 * (Real.pi / ((2 : ℝ) ^ (1 - α) - 1) +
              1 / (1 - (2 : ℝ) ^ (-α))) := by
            have h1' : 1 < (2 : ℝ) ^ (1 - α) := two_rpow_gt_one_of_pos (by linarith)
            have h2' : (2 : ℝ) ^ (-α) < 1 := two_rpow_lt_one_of_neg (by linarith)
            have hp1 : 0 < Real.pi / ((2 : ℝ) ^ (1 - α) - 1) := div_pos Real.pi_pos (by linarith)
            have hp2 : 0 < 1 / (1 - (2 : ℝ) ^ (-α)) := div_pos one_pos (by linarith)
            positivity
          exact mul_le_mul_of_nonneg_left hpow_le hpos
    _ = weierstrassHighHolderConst α * (t - s) ^ α := by
          rw [weierstrassHighHolderConst_def]; ring

/-- Global $\alpha$-Hölder bound
`|g_α(t) - g_α(s)| ≤ weierstrassHighHolderConst α * |t - s| ^ α` for all `s, t : ℝ`
and `α ∈ (0, 1)`. -/
theorem weierstrassHigh_holder_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (s t : ℝ) :
    |weierstrassHigh α t - weierstrassHigh α s| ≤
      weierstrassHighHolderConst α * |t - s| ^ α := by
  wlog hle : s ≤ t generalizing s t
  · rw [abs_sub_comm (weierstrassHigh α t), abs_sub_comm t s]
    exact this t s (le_of_not_ge hle)
  rcases hle.eq_or_lt with rfl | hlt
  · simp [Real.zero_rpow hα0.ne']
  rw [abs_of_pos (sub_pos.mpr hlt)]
  by_cases h1 : t - s ≤ 1
  · exact weierstrassHigh_holder_aux hα0 hα1 (sub_pos.mpr hlt) h1
  · push Not at h1
    have hbd := (abs_sub _ _).trans
      (add_le_add (weierstrassHigh_abs_le hα0 t) (weierstrassHigh_abs_le hα0 s))
    have h2neg_le : (2 : ℝ) ^ (-α) ≤ 1 := (two_rpow_lt_one_of_neg (by linarith)).le
    have hdenom_pos : 0 < 1 - (2 : ℝ) ^ (-α) := by
      have := two_rpow_lt_one_of_neg (x := -α) (by linarith); linarith
    have hts_ge1 : (1 : ℝ) ≤ (t - s) ^ α := Real.one_le_rpow h1.le hα0.le
    have h2a_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ α := (two_rpow_gt_one_of_pos hα0).le
    have hpi_nn : 0 ≤ Real.pi / ((2 : ℝ) ^ (1 - α) - 1) := by
      have := two_rpow_gt_one_of_pos (x := 1 - α) (by linarith)
      exact div_nonneg Real.pi_pos.le (by linarith)
    calc |weierstrassHigh α t - weierstrassHigh α s|
        ≤ 2 * ((2 : ℝ) ^ (-α) / (1 - (2 : ℝ) ^ (-α))) := by linarith
      _ ≤ 2 * (1 / (1 - (2 : ℝ) ^ (-α))) := by gcongr
      _ ≤ 2 * (2 : ℝ) ^ α *
            (Real.pi / ((2 : ℝ) ^ (1 - α) - 1) + 1 / (1 - (2 : ℝ) ^ (-α))) := by
            have hinv_nn : 0 ≤ 1 / (1 - (2 : ℝ) ^ (-α)) := by positivity
            nlinarith
      _ = weierstrassHighHolderConst α * 1 := by rw [weierstrassHighHolderConst_def, mul_one]
      _ ≤ weierstrassHighHolderConst α * (t - s) ^ α :=
            mul_le_mul_of_nonneg_left hts_ge1 (weierstrassHighHolderConst_pos hα0 hα1).le

/-- Continuity of `weierstrassLow α` on `ℝ` for `α < 1`. -/
theorem continuous_weierstrassLow {α : ℝ} (hα1 : α < 1) : Continuous (weierstrassLow α) := by
  have hlip : LipschitzWith (weierstrassLowLipConst α).toNNReal (weierstrassLow α) :=
    LipschitzWith.of_dist_le_mul fun t s ↦ by
      rw [Real.dist_eq, Real.dist_eq,
        Real.coe_toNNReal _ (weierstrassLowLipConst_pos hα1).le]
      exact weierstrassLow_lipschitz_bound hα1 s t
  exact hlip.continuous

/-- Continuity of `weierstrassHigh α` on `ℝ` for `α ∈ (0, 1)`. -/
theorem continuous_weierstrassHigh {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Continuous (weierstrassHigh α) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  set C := weierstrassHighHolderConst α
  have hC : 0 < C := weierstrassHighHolderConst_pos hα0 hα1
  refine ⟨(ε / (2 * C)) ^ (1 / α), Real.rpow_pos_of_pos (by positivity) _, fun s hs ↦ ?_⟩
  rw [Real.dist_eq] at hs ⊢
  calc |weierstrassHigh α s - weierstrassHigh α t|
      ≤ C * |s - t| ^ α := weierstrassHigh_holder_bound hα0 hα1 t s
    _ ≤ C * ((ε / (2 * C)) ^ (1 / α)) ^ α := by gcongr
    _ = C * (ε / (2 * C)) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one]
    _ = ε / 2 := by field_simp [hC.ne']
    _ < ε := half_lt_self hε

/-- Continuity of `weierstrassPath α` on `ℝ` for `α ∈ (0, 1)`. -/
theorem continuous_weierstrassPath {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Continuous (weierstrassPath α) :=
  (continuous_weierstrassLow hα1).add (continuous_weierstrassHigh hα0 hα1)

/-- Combined increment bound
`|h_α(t) - h_α(s)| ≤ weierstrassLowLipConst α * |t - s| + weierstrassHighHolderConst α * |t - s|^α`.
-/
theorem weierstrassPath_increment_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (s t : ℝ) :
    |weierstrassPath α t - weierstrassPath α s| ≤
      weierstrassLowLipConst α * |t - s| + weierstrassHighHolderConst α * |t - s| ^ α := by
  have heq : weierstrassPath α t - weierstrassPath α s =
      (weierstrassLow α t - weierstrassLow α s) +
        (weierstrassHigh α t - weierstrassHigh α s) := by
    rw [weierstrassPath_def, weierstrassPath_def]; ring
  rw [heq]
  exact (abs_add_le _ _).trans
    (add_le_add (weierstrassLow_lipschitz_bound hα1 s t)
      (weierstrassHigh_holder_bound hα0 hα1 s t))

/-- Global Lipschitz bound on the finite high-frequency head `g_α^0`. -/
theorem weierstrassHighHead_lipschitz_bound (α : ℝ) (M : ℕ) (s t : ℝ) :
    |weierstrassHighHead α M t - weierstrassHighHead α M s| ≤
      (∑ n ∈ Finset.Ico 1 M, (2 : ℝ) ^ ((n : ℝ) * (1 - α)) * Real.pi) * |t - s| := by
  rw [weierstrassHighHead_def, weierstrassHighHead_def, ← Finset.sum_sub_distrib,
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  rw [← mul_sub, abs_mul, abs_of_pos (two_rpow_pos _)]
  have hlip : |Real.sin ((2 : ℝ) ^ (n : ℝ) * Real.pi * t) -
      Real.sin ((2 : ℝ) ^ (n : ℝ) * Real.pi * s)| ≤
      (2 : ℝ) ^ (n : ℝ) * Real.pi * |t - s| := by
    calc _ ≤ |(2 : ℝ) ^ (n : ℝ) * Real.pi * t - (2 : ℝ) ^ (n : ℝ) * Real.pi * s| :=
            Real.abs_sin_sub_sin_le _ _
      _ = |(2 : ℝ) ^ (n : ℝ) * Real.pi * (t - s)| := by ring_nf
      _ = (2 : ℝ) ^ (n : ℝ) * Real.pi * |t - s| := by
            rw [abs_mul, abs_mul, abs_of_pos (two_rpow_pos _), abs_of_pos Real.pi_pos]
  calc (2 : ℝ) ^ (-((n : ℝ) * α)) *
        |Real.sin ((2 : ℝ) ^ (n : ℝ) * Real.pi * t) -
          Real.sin ((2 : ℝ) ^ (n : ℝ) * Real.pi * s)|
      ≤ (2 : ℝ) ^ (-((n : ℝ) * α)) * ((2 : ℝ) ^ (n : ℝ) * Real.pi * |t - s|) :=
          mul_le_mul_of_nonneg_left hlip (two_rpow_pos _).le
    _ = ((2 : ℝ) ^ (-((n : ℝ) * α)) * (2 : ℝ) ^ (n : ℝ)) * Real.pi * |t - s| := by ring
    _ = (2 : ℝ) ^ ((n : ℝ) * (1 - α)) * Real.pi * |t - s| := by
          rw [← Real.rpow_add two_pos]; congr 3; ring

end BasicProperties

/-! ### Singularity at `0` and uniform oscillation lower bound -/

section SingularityAndOscillation

/-- Lower bound at dyadic points `t = 2^(-m)` (`m ≥ 2`):
`g_α(2^(-m)) ≥ 2^(-(m - 1) α)`. -/
theorem weierstrassHigh_dyadic_lower (α : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    (2 : ℝ) ^ (-(((m - 1 : ℕ) : ℝ) * α)) ≤ weierstrassHigh α ((2 : ℝ) ^ (-(m : ℝ))) := by
  rw [weierstrassHigh_def]
  have hvanish : ∀ n : ℕ, m - 1 ≤ n →
      (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)) *
        Real.sin ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) * Real.pi * (2 : ℝ) ^ (-(m : ℝ))) = 0 := by
    intro n hn
    have hsin0 :
        Real.sin ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) * Real.pi * (2 : ℝ) ^ (-(m : ℝ))) = 0 := by
      have hexp : (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) * Real.pi * (2 : ℝ) ^ (-(m : ℝ)) =
          ((2 ^ (n + 1 - m) : ℕ) : ℝ) * Real.pi := by
        rw [mul_right_comm, ← Real.rpow_add two_pos]
        have he : ((n + 1 : ℕ) : ℝ) + -(m : ℝ) = ((n + 1 - m : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [he, Real.rpow_natCast]; push_cast; rfl
      rw [hexp, Real.sin_nat_mul_pi]
    rw [hsin0, mul_zero]
  have htsum_eq : ∑' n : ℕ, (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)) *
      Real.sin ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) * Real.pi * (2 : ℝ) ^ (-(m : ℝ))) =
      ∑ n ∈ Finset.range (m - 1), (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)) *
        Real.sin ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) * Real.pi * (2 : ℝ) ^ (-(m : ℝ))) :=
    tsum_eq_sum fun n hn ↦ hvanish n (by simpa [Finset.mem_range] using hn)
  rw [htsum_eq]
  have hnonneg : ∀ n ∈ Finset.range (m - 1),
      0 ≤ (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)) *
        Real.sin ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) * Real.pi * (2 : ℝ) ^ (-(m : ℝ))) := by
    intro n hn
    simp only [Finset.mem_range] at hn
    refine mul_nonneg (two_rpow_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)
    rw [mul_right_comm, ← Real.rpow_add two_pos]
    have hle1 : (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) + -(m : ℝ)) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos one_le_two ?_
      have : n + 1 ≤ m := by omega
      have hcast : ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr this
      linarith
    nlinarith [Real.pi_pos]
  have hmem : m - 2 ∈ Finset.range (m - 1) := Finset.mem_range.mpr (by omega)
  have hsingle := Finset.single_le_sum hnonneg hmem
  refine le_trans ?_ hsingle
  have hidx : m - 2 + 1 = m - 1 := by omega
  rw [hidx]
  have harg : (2 : ℝ) ^ (((m - 1 : ℕ) : ℝ)) * Real.pi * (2 : ℝ) ^ (-(m : ℝ)) = Real.pi / 2 := by
    rw [mul_right_comm, ← Real.rpow_add two_pos]
    have he : ((m - 1 : ℕ) : ℝ) + -(m : ℝ) = -1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [he, Real.rpow_neg_one]; ring
  rw [harg, Real.sin_pi_div_two, mul_one]

/-- **Lemma (`lem:LowerHolder`)**: for every `α ∈ (0, 1)`, the ratio `|g_α(t)| / t` is unbounded
as `t → 0^+`: for every `C : ℝ` and `δ > 0`, there exists `t ∈ (0, δ)` with
`C * t ≤ |g_α(t)|`. -/
theorem exists_pos_lt_weierstrassHigh_ge_mul {α : ℝ} (hα1 : α < 1)
    (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t < δ ∧ C * t ≤ |weierstrassHigh α t| := by
  have hgrowth : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ ((m : ℝ) * (1 - α) + α)) atTop atTop := by
    have hpow : Tendsto (fun m : ℕ ↦ ((2 : ℝ) ^ (1 - α)) ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (two_rpow_gt_one_of_pos (by linarith))
    have hmul := hpow.atTop_mul_const (two_rpow_pos α)
    refine hmul.congr fun m ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
    congr 1; ring
  have hsmall : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℝ))) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
    refine h.congr fun m ↦ ?_
    rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_pow]
  have hev1 : ∀ᶠ m : ℕ in atTop, C ≤ (2 : ℝ) ^ ((m : ℝ) * (1 - α) + α) :=
    hgrowth.eventually_ge_atTop C
  have hev2 : ∀ᶠ m : ℕ in atTop, (2 : ℝ) ^ (-(m : ℝ)) < δ :=
    hsmall.eventually (gt_mem_nhds hδ)
  have hev3 : ∀ᶠ m : ℕ in atTop, 2 ≤ m := eventually_ge_atTop 2
  obtain ⟨m, hm1, hm2, hm3⟩ := (hev1.and (hev2.and hev3)).exists
  refine ⟨(2 : ℝ) ^ (-(m : ℝ)), two_rpow_pos _, hm2, ?_⟩
  have hlow := weierstrassHigh_dyadic_lower α hm3
  have hpos_g : 0 ≤ weierstrassHigh α ((2 : ℝ) ^ (-(m : ℝ))) :=
    (two_rpow_pos _).le.trans hlow
  rw [abs_of_nonneg hpos_g]
  calc C * (2 : ℝ) ^ (-(m : ℝ))
      ≤ (2 : ℝ) ^ ((m : ℝ) * (1 - α) + α) * (2 : ℝ) ^ (-(m : ℝ)) :=
          mul_le_mul_of_nonneg_right hm1 (two_rpow_pos _).le
    _ = (2 : ℝ) ^ (-(((m - 1 : ℕ) : ℝ) * α)) := by
          rw [← Real.rpow_add two_pos]
          congr 1; rw [Nat.cast_sub (by omega)]; push_cast; ring
    _ ≤ weierstrassHigh α ((2 : ℝ) ^ (-(m : ℝ))) := hlow

/-- `EReal`-valued `limsup` formulation of Lemma `lem:LowerHolder`:
`limsup_{t → 0^+} (|g_α(t)| / t : EReal) = ⊤`. -/
theorem weierstrassHigh_limsup_ratio_eq_top {α : ℝ} (hα1 : α < 1) :
    Filter.limsup (fun t : ℝ ↦ ((|weierstrassHigh α t| / t : ℝ) : EReal)) (𝓝[>] 0) = ⊤ := by
  refine eq_top_iff.mpr (le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_)
  induction b using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd hb (lt_irrefl _)
  | coe c =>
      refine Filter.le_limsup_of_frequently_le ?_
      rw [Filter.frequently_iff]
      intro U hU
      rw [mem_nhdsWithin] at hU
      obtain ⟨V, hV_open, h0V, hVsub⟩ := hU
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
      obtain ⟨t, ht0, htδ, hge⟩ := exists_pos_lt_weierstrassHigh_ge_mul hα1 c hδ
      have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htδ
      refine ⟨t, hVsub ⟨hball ht_ball, ht0⟩, ?_⟩
      exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ ht0).mpr hge)

/-- Uniform oscillation infimum
`osc_α := ⨅ k : ℕ, ⨆ v₁ ∈ [0, 1], ⨆ v₂ ∈ [0, 1], |h_α(v₁+k) - h_α(v₂+k)|`. -/
noncomputable def weierstrassOscInf (α : ℝ) : ℝ :=
  ⨅ k : ℕ, sSup ((fun p : ℝ × ℝ ↦ |weierstrassPath α (p.1 + k) - weierstrassPath α (p.2 + k)|) ''
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))

/-- Definitional unfolding of `weierstrassOscInf`. -/
lemma weierstrassOscInf_def (α : ℝ) :
    weierstrassOscInf α =
      ⨅ k : ℕ, sSup ((fun p : ℝ × ℝ ↦
        |weierstrassPath α (p.1 + k) - weierstrassPath α (p.2 + k)|) ''
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
  rfl

/-- Uniform oscillation lower bound of `weierstrassPath α` on unit intervals `[k, k + 1]`
(Section 3.2.2, unlabelled lemma lines 741–747):
`0 < weierstrassOscInf α` for every `α ∈ (0, 1)`. -/
theorem weierstrassPath_oscillation_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < weierstrassOscInf α := by
  rw [weierstrassOscInf_def]
  set L := weierstrassLowLipConst α
  have hL : 0 < L := weierstrassLowLipConst_pos hα1
  obtain ⟨v₀, hv₀0, hv₀1, hv₀_ge⟩ :=
    exists_pos_lt_weierstrassHigh_ge_mul hα1 (2 * L) zero_lt_one
  have hc_pos : 0 < L * v₀ := mul_pos hL hv₀0
  have hbound : ∀ k : ℕ, L * v₀ ≤
      sSup ((fun p : ℝ × ℝ ↦ |weierstrassPath α (p.1 + k) - weierstrassPath α (p.2 + k)|) ''
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) := by
    intro k
    have hbdd : BddAbove ((fun p : ℝ × ℝ ↦
        |weierstrassPath α (p.1 + k) - weierstrassPath α (p.2 + k)|) ''
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) := by
      refine ⟨L + 2 * ((2 : ℝ) ^ (-α) / (1 - (2 : ℝ) ^ (-α))), ?_⟩
      rintro _ ⟨⟨v₁, v₂⟩, ⟨hv₁, hv₂⟩, rfl⟩
      dsimp only
      have hdiff : weierstrassPath α (v₁ + k) - weierstrassPath α (v₂ + k) =
          (weierstrassLow α (v₁ + k) - weierstrassLow α (v₂ + k)) +
            (weierstrassHigh α (v₁ + k) - weierstrassHigh α (v₂ + k)) := by
        rw [weierstrassPath_def, weierstrassPath_def]; ring
      rw [hdiff]
      have h1 := weierstrassLow_lipschitz_bound hα1 (v₂ + k) (v₁ + k)
      have h1' : |v₁ + (k : ℝ) - (v₂ + (k : ℝ))| ≤ 1 := by
        rw [show v₁ + (k : ℝ) - (v₂ + (k : ℝ)) = v₁ - v₂ by ring]
        rw [abs_le]; constructor <;> linarith [hv₁.1, hv₁.2, hv₂.1, hv₂.2]
      have h2 := (abs_sub _ _).trans
        (add_le_add (weierstrassHigh_abs_le hα0 (v₁ + k)) (weierstrassHigh_abs_le hα0 (v₂ + k)))
      have h3 := (abs_add_le _ _).trans (add_le_add h1 h2)
      nlinarith
    have hlow_pt : L * v₀ ≤ |weierstrassPath α (v₀ + k) - weierstrassPath α (0 + k)| := by
      have hdiff : weierstrassPath α (v₀ + k) - weierstrassPath α (0 + k) =
          weierstrassHigh α v₀ + (weierstrassLow α (v₀ + k) - weierstrassLow α k) := by
        rw [weierstrassPath_def, weierstrassPath_def, zero_add, weierstrassHigh_add_nat,
          show (k : ℝ) = 0 + (k : ℝ) by ring, weierstrassHigh_add_nat, weierstrassHigh_zero]
        ring
      rw [hdiff]
      have hlip := weierstrassLow_lipschitz_bound hα1 (k : ℝ) (v₀ + k)
      rw [show v₀ + (k : ℝ) - (k : ℝ) = v₀ by ring, abs_of_pos hv₀0] at hlip
      have hrev := abs_sub_abs_le_abs_add (weierstrassHigh α v₀)
        (weierstrassLow α (v₀ + k) - weierstrassLow α k)
      linarith
    exact hlow_pt.trans
      (le_csSup hbdd ⟨(v₀, 0), ⟨⟨hv₀0.le, hv₀1.le⟩, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩)
  exact lt_of_lt_of_le hc_pos (le_ciInf hbound)

/-- For every `k : ℕ`, there exist `v̂, ṽ ∈ [0, 1]` attaining the maximum oscillation on `[k, k+1]`
and in particular `weierstrassOscInf α ≤ |h_α(v̂ + k) - h_α(ṽ + k)|`. -/
theorem exists_weierstrassPath_osc_ge {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) :
    ∃ v₁ ∈ Icc (0 : ℝ) 1, ∃ v₂ ∈ Icc (0 : ℝ) 1,
      weierstrassOscInf α ≤ |weierstrassPath α (v₁ + k) - weierstrassPath α (v₂ + k)| := by
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).Nonempty :=
    ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have hcont : ContinuousOn
      (fun p : ℝ × ℝ ↦ |weierstrassPath α (p.1 + k) - weierstrassPath α (p.2 + k)|)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    have h1 : Continuous fun p : ℝ × ℝ ↦ weierstrassPath α (p.1 + (k : ℝ)) :=
      (continuous_weierstrassPath hα0 hα1).comp (continuous_fst.add continuous_const)
    have h2 : Continuous fun p : ℝ × ℝ ↦ weierstrassPath α (p.2 + (k : ℝ)) :=
      (continuous_weierstrassPath hα0 hα1).comp (continuous_snd.add continuous_const)
    exact (h1.sub h2).abs.continuousOn
  obtain ⟨⟨v₁, v₂⟩, ⟨hv₁, hv₂⟩, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  refine ⟨v₁, hv₁, v₂, hv₂, ?_⟩
  have hle_sup : sSup ((fun p : ℝ × ℝ ↦
      |weierstrassPath α (p.1 + k) - weierstrassPath α (p.2 + k)|) ''
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) ≤
      |weierstrassPath α (v₁ + k) - weierstrassPath α (v₂ + k)| := by
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hmax hp
  have hbdd_below : BddBelow (Set.range fun j : ℕ ↦
      sSup ((fun p : ℝ × ℝ ↦ |weierstrassPath α (p.1 + j) - weierstrassPath α (p.2 + j)|) ''
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨j, rfl⟩
    apply Real.sSup_nonneg
    rintro _ ⟨_, _, rfl⟩
    exact abs_nonneg _
  rw [weierstrassOscInf_def]
  exact (ciInf_le hbdd_below k).trans hle_sup

end SingularityAndOscillation

end Papers.arxiv_2206_12161
