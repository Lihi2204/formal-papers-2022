module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Partial Skew Motzkin
   Paths", arXiv:2203.14999 (v1), https://arxiv.org/abs/2203.14999. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14999.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import PaperLib.RingTheory.PowerSeries.Sqrt

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bounded-Height Generating Functions and Exact Binet Formula

This module formalizes the algebraic part of Section 5 of Helmut Prodinger,
*Partial Skew Motzkin Paths* (`arXiv:2203.14999v1`, `main.tex:380-420`), working in the formal
power series ring `ℚ⟦X⟧` under standard Lean axioms:

- Bounded-height generating functions `fBoundedSeries`, `gBoundedSeries`, `hBoundedSeries`,
  `kBoundedSeries`, `sBoundedSeries` (`s[H]`), tail series `sGtSeries` (`s[>H]`), total height
  series `totalHeightSeries`, and the Section 5 bounded-height linear system.
- Two-variable reduction to the total layer series `totalBoundedSeries` (`S_j`), the constant-
  coefficient second-order recurrence for numerator and denominator polynomials `numPoly` and
  `denPoly`, and the exact rational identity `denPoly H * sBoundedSeries H = numPoly H`.
- The exact Binet closed form for `sBoundedSeries H` in terms of `W_ps`, `omega_ps`, `lam1_ps`,
  `lam2_ps`, `Ao_ps`, `Bo_ps`, `Au_ps`, and `Bu_ps`.
- The infinite-height limit `Au_ps * sm_ps = Ao_ps` and `2 * X ^ 2 * sm_ps = (1 - X) ^ 2 - W_ps`,
  the exact tail formula for `sGtSeries H`, and the positivity and simplified factorizations for
  `q_ps` and `b_ps` used in the analytic average-height asymptotics.
-/

public section

namespace Papers.arxiv_2203_14999

open PowerSeries

/-! ### Bounded-Height Generating Functions -/

/-- Formal generating function of bounded-height paths in layer `f` ending at level `j`. -/
noncomputable def fBoundedSeries (H j : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (fBoundedCount H n j : ℚ)

/-- Formal generating function of bounded-height paths in layer `g` ending at level `j`. -/
noncomputable def gBoundedSeries (H j : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (gBoundedCount H n j : ℚ)

/-- Formal generating function of bounded-height paths in layer `h` ending at level `j`. -/
noncomputable def hBoundedSeries (H j : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (hBoundedCount H n j : ℚ)

/-- Formal generating function of bounded-height paths in layer `k` ending at level `j`. -/
noncomputable def kBoundedSeries (H j : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (kBoundedCount H n j : ℚ)

/-- Generating function `s[H]` of skew Motzkin paths of height at most `H`. -/
noncomputable def sBoundedSeries (H : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (boundedSkewMotzkinCount H n : ℚ)

/-- Generating function `s[>H]` of skew Motzkin paths of height strictly greater than `H`. -/
noncomputable def sGtSeries (H : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (gtHeightSkewMotzkinCount H n : ℚ)

/-- Generating function of the total height sum over all skew Motzkin paths of length `n`. -/
noncomputable def totalHeightSeries : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (totalHeightSum n : ℚ)

/-- Generating function of all skew Motzkin paths (unbounded height). -/
noncomputable def sm_ps : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (skewMotzkinCount n : ℚ)

/-- Definitional expansion of `fBoundedSeries`. -/
theorem fBoundedSeries_def (H j : ℕ) :
    fBoundedSeries H j = PowerSeries.mk fun n => (fBoundedCount H n j : ℚ) := by rfl

/-- Definitional expansion of `gBoundedSeries`. -/
theorem gBoundedSeries_def (H j : ℕ) :
    gBoundedSeries H j = PowerSeries.mk fun n => (gBoundedCount H n j : ℚ) := by rfl

/-- Definitional expansion of `hBoundedSeries`. -/
theorem hBoundedSeries_def (H j : ℕ) :
    hBoundedSeries H j = PowerSeries.mk fun n => (hBoundedCount H n j : ℚ) := by rfl

/-- Definitional expansion of `kBoundedSeries`. -/
theorem kBoundedSeries_def (H j : ℕ) :
    kBoundedSeries H j = PowerSeries.mk fun n => (kBoundedCount H n j : ℚ) := by rfl

/-- Definitional expansion of `sBoundedSeries`. -/
theorem sBoundedSeries_def (H : ℕ) :
    sBoundedSeries H = PowerSeries.mk fun n => (boundedSkewMotzkinCount H n : ℚ) := by rfl

/-- Definitional expansion of `sGtSeries`. -/
theorem sGtSeries_def (H : ℕ) :
    sGtSeries H = PowerSeries.mk fun n => (gtHeightSkewMotzkinCount H n : ℚ) := by rfl

/-- Definitional expansion of `totalHeightSeries`. -/
theorem totalHeightSeries_def :
    totalHeightSeries = PowerSeries.mk fun n => (totalHeightSum n : ℚ) := by rfl

/-- Definitional expansion of `sm_ps`. -/
theorem sm_ps_def :
    sm_ps = PowerSeries.mk fun n => (skewMotzkinCount n : ℚ) := by rfl

/-- Coefficient extraction for `fBoundedSeries`. -/
@[simp] theorem coeff_fBoundedSeries (H j n : ℕ) :
    coeff n (fBoundedSeries H j) = (fBoundedCount H n j : ℚ) :=
  coeff_mk n _

/-- Coefficient extraction for `gBoundedSeries`. -/
@[simp] theorem coeff_gBoundedSeries (H j n : ℕ) :
    coeff n (gBoundedSeries H j) = (gBoundedCount H n j : ℚ) :=
  coeff_mk n _

/-- Coefficient extraction for `hBoundedSeries`. -/
@[simp] theorem coeff_hBoundedSeries (H j n : ℕ) :
    coeff n (hBoundedSeries H j) = (hBoundedCount H n j : ℚ) :=
  coeff_mk n _

/-- Coefficient extraction for `kBoundedSeries`. -/
@[simp] theorem coeff_kBoundedSeries (H j n : ℕ) :
    coeff n (kBoundedSeries H j) = (kBoundedCount H n j : ℚ) :=
  coeff_mk n _

/-- Coefficient extraction for `sBoundedSeries`. -/
@[simp] theorem coeff_sBoundedSeries (H n : ℕ) :
    coeff n (sBoundedSeries H) = (boundedSkewMotzkinCount H n : ℚ) :=
  coeff_mk n _

/-- Coefficient extraction for `sGtSeries`. -/
@[simp] theorem coeff_sGtSeries (H n : ℕ) :
    coeff n (sGtSeries H) = (gtHeightSkewMotzkinCount H n : ℚ) :=
  coeff_mk n _

/-- Coefficient extraction for `totalHeightSeries`. -/
@[simp] theorem coeff_totalHeightSeries (n : ℕ) :
    coeff n totalHeightSeries = (totalHeightSum n : ℚ) :=
  coeff_mk n _

/-- Coefficient extraction for `sm_ps`. -/
@[simp] theorem coeff_sm_ps (n : ℕ) :
    coeff n sm_ps = (skewMotzkinCount n : ℚ) :=
  coeff_mk n _

/-- Constant coefficient of `sm_ps` is `1`. -/
@[simp] theorem constantCoeff_sm_ps : constantCoeff sm_ps = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_sm_ps, skewMotzkinCount_zero]
  norm_num

/-- Boundary equation `f_0 = 1` for the bounded-height system. -/
theorem fBoundedSeries_zero (H : ℕ) : fBoundedSeries H 0 = 1 := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp

/-- Bounded-height layer `f` recurrence `f_{j+1} = X (f_j + g_j + h_j)` for `j < H`. -/
theorem fBoundedSeries_succ {H j : ℕ} (hj : j < H) :
    fBoundedSeries H (j + 1) =
      X * (fBoundedSeries H j + gBoundedSeries H j + hBoundedSeries H j) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp [coeff_succ_X_mul, fBoundedCount_succ_succ hj]

/-- Bounded-height layer `g` recurrence for `j < H`. -/
theorem gBoundedSeries_eq {H j : ℕ} (hj : j < H) :
    gBoundedSeries H j =
      X * (fBoundedSeries H (j + 1) + gBoundedSeries H (j + 1) +
        hBoundedSeries H (j + 1) + kBoundedSeries H (j + 1)) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp [coeff_succ_X_mul, gBoundedCount_succ hj]

/-- Top-level vanishing `g_H = 0` for the bounded-height system. -/
theorem gBoundedSeries_top (H : ℕ) : gBoundedSeries H H = 0 := by
  ext n
  simp [gBoundedCount_top]

/-- Bounded-height layer `h` recurrence for `j ≤ H`. -/
theorem hBoundedSeries_eq {H j : ℕ} (hj : j ≤ H) :
    hBoundedSeries H j =
      X * (fBoundedSeries H j + gBoundedSeries H j +
        hBoundedSeries H j + kBoundedSeries H j) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp [coeff_succ_X_mul, hBoundedCount_succ hj]

/-- Bounded-height layer `k` recurrence for `j < H`. -/
theorem kBoundedSeries_eq {H j : ℕ} (hj : j < H) :
    kBoundedSeries H j =
      X * (gBoundedSeries H (j + 1) + hBoundedSeries H (j + 1) + kBoundedSeries H (j + 1)) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp [coeff_succ_X_mul, kBoundedCount_succ hj]

/-- Top-level vanishing `k_H = 0` for the bounded-height system. -/
theorem kBoundedSeries_top (H : ℕ) : kBoundedSeries H H = 0 := by
  ext n
  simp [kBoundedCount_top]

/-- Decomposition `s[H] = 1 + g_0 + h_0 + k_0` of the bounded-height skew Motzkin series. -/
theorem sBoundedSeries_eq_sum (H : ℕ) :
    sBoundedSeries H =
      1 + gBoundedSeries H 0 + hBoundedSeries H 0 + kBoundedSeries H 0 := by
  rw [← fBoundedSeries_zero H]
  ext n
  simp [boundedSkewMotzkinCount_eq_sum]

/-- Partition of skew Motzkin paths by height `≤ H` versus `> H`. -/
theorem sBoundedSeries_add_sGtSeries (H : ℕ) :
    sBoundedSeries H + sGtSeries H = sm_ps := by
  ext n
  simp only [map_add, coeff_sBoundedSeries, coeff_sGtSeries, coeff_sm_ps]
  exact_mod_cast boundedSkewMotzkinCount_add_gtHeight H n

/-- Coefficientwise tail-sum formula for the total height generating function. -/
theorem coeff_totalHeightSeries_eq_sum (n : ℕ) :
    coeff n totalHeightSeries = ∑ H ∈ Finset.range n, coeff n (sGtSeries H) := by
  simp only [coeff_totalHeightSeries, coeff_sGtSeries]
  exact_mod_cast totalHeightSum_eq_sum_gtHeight n

/-! ### Two-Variable Reduction and Linear Recurrence -/

/-- Total generating function `S_j = f_j + g_j + h_j + k_j` at level `j` with height bound `H`. -/
noncomputable def totalBoundedSeries (H j : ℕ) : ℚ⟦X⟧ :=
  fBoundedSeries H j + gBoundedSeries H j + hBoundedSeries H j + kBoundedSeries H j

/-- Definitional expansion of `totalBoundedSeries`. -/
theorem totalBoundedSeries_def (H j : ℕ) :
    totalBoundedSeries H j =
      fBoundedSeries H j + gBoundedSeries H j + hBoundedSeries H j + kBoundedSeries H j := by rfl

/-- At level `0`, `totalBoundedSeries H 0` equals `sBoundedSeries H`. -/
theorem totalBoundedSeries_zero (H : ℕ) : totalBoundedSeries H 0 = sBoundedSeries H := by
  rw [totalBoundedSeries_def, fBoundedSeries_zero, sBoundedSeries_eq_sum]

/-- First eliminated equation `(1 - X^2) f_{j+1} = X S_j - X^2 S_{j+1}` for `j < H`. -/
theorem one_sub_X_sq_mul_fBoundedSeries_succ {H j : ℕ} (hj : j < H) :
    (1 - X ^ 2) * fBoundedSeries H (j + 1) =
      X * totalBoundedSeries H j - X ^ 2 * totalBoundedSeries H (j + 1) := by
  have hf := fBoundedSeries_succ hj
  have hk := kBoundedSeries_eq hj
  rw [totalBoundedSeries_def, totalBoundedSeries_def]
  linear_combination hf - X * hk

/-- Second eliminated equation `(1 - X) S_j = f_j + 2 X S_{j+1} - X f_{j+1}` for `j < H`. -/
theorem one_sub_X_mul_totalBoundedSeries {H j : ℕ} (hj : j < H) :
    (1 - X) * totalBoundedSeries H j =
      fBoundedSeries H j + 2 * X * totalBoundedSeries H (j + 1) -
        X * fBoundedSeries H (j + 1) := by
  have hg := gBoundedSeries_eq hj
  have hh := hBoundedSeries_eq hj.le
  have hk := kBoundedSeries_eq hj
  rw [totalBoundedSeries_def, totalBoundedSeries_def]
  linear_combination hg + hh + hk

/-- Boundary equation `(1 - X) S_H = f_H` at the maximum allowed height `j = H`. -/
theorem one_sub_X_mul_totalBoundedSeries_top (H : ℕ) :
    (1 - X) * totalBoundedSeries H H = fBoundedSeries H H := by
  have hg := gBoundedSeries_top H
  have hh := hBoundedSeries_eq (le_refl H)
  have hk := kBoundedSeries_top H
  rw [totalBoundedSeries_def]
  linear_combination hg + hh + hk

private theorem elim_f_succ {H j : ℕ} (hj : j < H) :
    (1 - X + X ^ 3) * totalBoundedSeries H j =
      (1 - X ^ 2) * fBoundedSeries H j + X * (2 - X ^ 2) * totalBoundedSeries H (j + 1) := by
  have h1 := one_sub_X_sq_mul_fBoundedSeries_succ hj
  have h2 := one_sub_X_mul_totalBoundedSeries hj
  linear_combination (1 - X ^ 2) * h2 - X * h1

/-- Constant-coefficient second-order recurrence for `S_j` when `1 ≤ j < H`. -/
theorem totalBoundedSeries_rec {H j : ℕ} (hj1 : 1 ≤ j) (hjH : j < H) :
    X * (2 - X ^ 2) * totalBoundedSeries H (j + 1) -
      (1 - X + X ^ 2 + X ^ 3) * totalBoundedSeries H j +
      X * totalBoundedSeries H (j - 1) = 0 := by
  have hprev : j - 1 + 1 = j := Nat.sub_add_cancel hj1
  have h1 := one_sub_X_sq_mul_fBoundedSeries_succ (H := H) (j := j - 1) (by omega)
  rw [hprev] at h1
  have h2 := elim_f_succ hjH
  linear_combination -h2 - h1

/-- Numerator sequence of `s[H]` satisfying the bounded-height second-order linear recurrence. -/
noncomputable def numPoly : ℕ → ℚ⟦X⟧
  | 0 => 1
  | 1 => 1 - X + X ^ 3
  | n + 2 => (1 - X + X ^ 2 + X ^ 3) * numPoly (n + 1) - (2 * X ^ 2 - X ^ 4) * numPoly n

/-- Denominator sequence of `s[H]` satisfying the bounded-height second-order linear recurrence. -/
noncomputable def denPoly : ℕ → ℚ⟦X⟧
  | 0 => 1 - X
  | 1 => 1 - 2 * X - X ^ 4
  | n + 2 => (1 - X + X ^ 2 + X ^ 3) * denPoly (n + 1) - (2 * X ^ 2 - X ^ 4) * denPoly n

/-- Base value `numPoly 0 = 1`. -/
@[simp] theorem numPoly_zero : numPoly 0 = 1 := by rfl

/-- Base value `numPoly 1 = 1 - X + X ^ 3`. -/
@[simp] theorem numPoly_one : numPoly 1 = 1 - X + X ^ 3 := by rfl

/-- Step formula for `numPoly (n + 2)`. -/
theorem numPoly_succ_succ (n : ℕ) :
    numPoly (n + 2) =
      (1 - X + X ^ 2 + X ^ 3) * numPoly (n + 1) - (2 * X ^ 2 - X ^ 4) * numPoly n := by rfl

/-- Base value `denPoly 0 = 1 - X`. -/
@[simp] theorem denPoly_zero : denPoly 0 = 1 - X := by rfl

/-- Base value `denPoly 1 = 1 - 2 * X - X ^ 4`. -/
@[simp] theorem denPoly_one : denPoly 1 = 1 - 2 * X - X ^ 4 := by rfl

/-- Step formula for `denPoly (n + 2)`. -/
theorem denPoly_succ_succ (n : ℕ) :
    denPoly (n + 2) =
      (1 - X + X ^ 2 + X ^ 3) * denPoly (n + 1) - (2 * X ^ 2 - X ^ 4) * denPoly n := by rfl

/-- The numerator sequence satisfies the homogeneous second-order linear recurrence. -/
theorem numPoly_rec (n : ℕ) :
    numPoly (n + 2) + (-1 + X - X ^ 2 - X ^ 3) * numPoly (n + 1) +
      (2 * X ^ 2 - X ^ 4) * numPoly n = 0 := by
  rw [numPoly_succ_succ]
  ring

/-- The denominator sequence satisfies the homogeneous second-order linear recurrence. -/
theorem denPoly_rec (n : ℕ) :
    denPoly (n + 2) + (-1 + X - X ^ 2 - X ^ 3) * denPoly (n + 1) +
      (2 * X ^ 2 - X ^ 4) * denPoly n = 0 := by
  rw [denPoly_succ_succ]
  ring

/-- Every `denPoly H` has constant coefficient `1`. -/
@[simp] theorem constantCoeff_denPoly (H : ℕ) : constantCoeff (denPoly H) = 1 := by
  induction H using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      rw [denPoly_succ_succ]
      simp [ih (k + 1) (by omega), ih k (by omega)]

private theorem X_pow_mul_totalBoundedSeries (H : ℕ) :
    ∀ k ≤ H, X ^ k * totalBoundedSeries H (H - k) = numPoly k * totalBoundedSeries H H := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    match k with
    | 0 => simp
    | 1 =>
      have h1 := one_sub_X_sq_mul_fBoundedSeries_succ (H := H) (j := H - 1) (by omega)
      have hsub : H - 1 + 1 = H := Nat.sub_add_cancel hk
      rw [hsub] at h1
      have htop := one_sub_X_mul_totalBoundedSeries_top H
      rw [pow_one, numPoly_one]
      linear_combination -(1 - X ^ 2) * htop - h1
    | m + 2 =>
      have hj1 : 1 ≤ H - (m + 1) := by omega
      have hjH : H - (m + 1) < H := by omega
      have hrec := totalBoundedSeries_rec (H := H) (j := H - (m + 1)) hj1 hjH
      have hplus : H - (m + 1) + 1 = H - m := by omega
      have hminus : H - (m + 1) - 1 = H - (m + 2) := by omega
      rw [hplus, hminus] at hrec
      have ih1 := ih (m + 1) (by omega) (by omega)
      have ih0 := ih m (by omega) (by omega)
      rw [numPoly_succ_succ]
      linear_combination X ^ (m + 1) * hrec + (1 - X + X ^ 2 + X ^ 3) * ih1 -
        (2 * X ^ 2 - X ^ 4) * ih0

private theorem numPoly_denPoly_relation (H : ℕ) :
    (1 - X + X ^ 3) * numPoly (H + 1) - (2 * X ^ 2 - X ^ 4) * numPoly H =
      (1 - X ^ 2) * denPoly (H + 1) := by
  induction H using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      rw [Nat.zero_add, numPoly_one, numPoly_zero, denPoly_one]
      ring
    | 1 =>
      rw [show (1 : ℕ) + 1 = 2 from rfl, numPoly_succ_succ 0, denPoly_succ_succ 0,
        numPoly_one, numPoly_zero, denPoly_one, denPoly_zero]
      ring
    | k + 2 =>
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      have hn3 := numPoly_succ_succ (k + 1)
      have hn2 := numPoly_succ_succ k
      have hd3 := denPoly_succ_succ (k + 1)
      linear_combination (1 - X + X ^ 2 + X ^ 3) * ih1 - (2 * X ^ 2 - X ^ 4) * ih0 +
        (1 - X + X ^ 3) * hn3 - (2 * X ^ 2 - X ^ 4) * hn2 - (1 - X ^ 2) * hd3

private theorem X_pow_mul_cancel {k : ℕ} {f g : ℚ⟦X⟧} (h : X ^ k * f = X ^ k * g) : f = g := by
  ext n
  have hc := congrArg (coeff (n + k)) h
  simpa [coeff_X_pow_mul'] using hc

private theorem isUnit_of_constantCoeff_ne_zero {f : ℚ⟦X⟧} (h : constantCoeff f ≠ 0) :
    IsUnit f :=
  isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)

/-- Exact rational representation `denPoly H * s[H] = numPoly H` for all height bounds `H`. -/
theorem denPoly_mul_sBoundedSeries (H : ℕ) :
    denPoly H * sBoundedSeries H = numPoly H := by
  rw [← totalBoundedSeries_zero]
  cases H with
  | zero =>
    rw [denPoly_zero, numPoly_zero, one_sub_X_mul_totalBoundedSeries_top 0, fBoundedSeries_zero]
  | succ m =>
    have h0 := elim_f_succ (H := m + 1) (j := 0) (Nat.zero_lt_succ m)
    rw [fBoundedSeries_zero, mul_one] at h0
    have htop0 := X_pow_mul_totalBoundedSeries (m + 1) (m + 1) (le_refl _)
    rw [Nat.sub_self] at htop0
    have htop1 := X_pow_mul_totalBoundedSeries (m + 1) m (Nat.le_succ m)
    have hsub1 : m + 1 - m = 1 := by omega
    rw [hsub1] at htop1
    have hcomb : ((1 - X + X ^ 3) * numPoly (m + 1) - (2 * X ^ 2 - X ^ 4) * numPoly m) *
        totalBoundedSeries (m + 1) (m + 1) = (1 - X ^ 2) * X ^ (m + 1) := by
      linear_combination X ^ (m + 1) * h0 - (1 - X + X ^ 3) * htop0 +
        (2 * X ^ 2 - X ^ 4) * htop1
    rw [numPoly_denPoly_relation m] at hcomb
    have hu : IsUnit (1 - X ^ 2 : ℚ⟦X⟧) := isUnit_of_constantCoeff_ne_zero (by simp)
    have hSH : denPoly (m + 1) * totalBoundedSeries (m + 1) (m + 1) = X ^ (m + 1) :=
      hu.mul_left_cancel (by linear_combination hcomb)
    have hmul : X ^ (m + 1) * (denPoly (m + 1) * totalBoundedSeries (m + 1) 0) =
        X ^ (m + 1) * numPoly (m + 1) := by
      linear_combination denPoly (m + 1) * htop0 + numPoly (m + 1) * hSH
    exact X_pow_mul_cancel hmul

/-! ### Exact Binet Closed Form -/

/-- Auxiliary polynomial `P(X) = X^3 + X^2 + 3X - 1` appearing in the Binet coefficients. -/
noncomputable def P_ps : ℚ⟦X⟧ := X ^ 3 + X ^ 2 + 3 * X - 1

/-- Auxiliary polynomial `Q(X) = X^3 - X^2 + 3X - 1` appearing in the Binet coefficients. -/
noncomputable def Q_ps : ℚ⟦X⟧ := X ^ 3 - X ^ 2 + 3 * X - 1

/-- Formal square root `W(X) = √((1 - X)(1 - 3X - X^2 - X^3))` with constant term `1`. -/
noncomputable def W_ps : ℚ⟦X⟧ :=
  posSqrt ((1 - X) * (1 - 3 * X - X ^ 2 - X ^ 3))

/-- Radical `ω(X) = (1 + X) W(X)` in the Binet formula. -/
noncomputable def omega_ps : ℚ⟦X⟧ := (1 + X) * W_ps

/-- Dominant characteristic root factor `λ₁ = 1 + X^3 + X^2 - X + ω`. -/
noncomputable def lam1_ps : ℚ⟦X⟧ := 1 + X ^ 3 + X ^ 2 - X + omega_ps

/-- Subdominant characteristic root factor `λ₂ = 1 + X^3 + X^2 - X - ω`. -/
noncomputable def lam2_ps : ℚ⟦X⟧ := 1 + X ^ 3 + X ^ 2 - X - omega_ps

/-- Binet numerator coefficient `A_o`. -/
noncomputable def Ao_ps : ℚ⟦X⟧ :=
  P_ps * (X + 1) + (X - 1) * omega_ps

/-- Binet numerator coefficient `B_o`. -/
noncomputable def Bo_ps : ℚ⟦X⟧ :=
  P_ps * (X + 1) - (X - 1) * omega_ps

/-- Binet denominator coefficient `A_u`, using `PowerSeries.mk 1 = (1 - X)⁻¹`. -/
noncomputable def Au_ps : ℚ⟦X⟧ :=
  (1 - X ^ 2) * P_ps + Q_ps * PowerSeries.mk 1 * omega_ps

/-- Binet denominator coefficient `B_u`, using `PowerSeries.mk 1 = (1 - X)⁻¹`. -/
noncomputable def Bu_ps : ℚ⟦X⟧ :=
  (1 - X ^ 2) * P_ps - Q_ps * PowerSeries.mk 1 * omega_ps

/-- Definitional expansion of `P_ps`. -/
theorem P_ps_def : P_ps = X ^ 3 + X ^ 2 + 3 * X - 1 := by rfl

/-- Definitional expansion of `Q_ps`. -/
theorem Q_ps_def : Q_ps = X ^ 3 - X ^ 2 + 3 * X - 1 := by rfl

/-- Definitional expansion of `W_ps`. -/
theorem W_ps_def : W_ps = posSqrt ((1 - X) * (1 - 3 * X - X ^ 2 - X ^ 3)) := by rfl

/-- Definitional expansion of `omega_ps`. -/
theorem omega_ps_def : omega_ps = (1 + X) * W_ps := by rfl

/-- Definitional expansion of `lam1_ps`. -/
theorem lam1_ps_def : lam1_ps = 1 + X ^ 3 + X ^ 2 - X + omega_ps := by rfl

/-- Definitional expansion of `lam2_ps`. -/
theorem lam2_ps_def : lam2_ps = 1 + X ^ 3 + X ^ 2 - X - omega_ps := by rfl

/-- Definitional expansion of `Ao_ps`. -/
theorem Ao_ps_def : Ao_ps = P_ps * (X + 1) + (X - 1) * omega_ps := by rfl

/-- Definitional expansion of `Bo_ps`. -/
theorem Bo_ps_def : Bo_ps = P_ps * (X + 1) - (X - 1) * omega_ps := by rfl

/-- Definitional expansion of `Au_ps`. -/
theorem Au_ps_def : Au_ps = (1 - X ^ 2) * P_ps + Q_ps * PowerSeries.mk 1 * omega_ps := by rfl

/-- Definitional expansion of `Bu_ps`. -/
theorem Bu_ps_def : Bu_ps = (1 - X ^ 2) * P_ps - Q_ps * PowerSeries.mk 1 * omega_ps := by rfl

private theorem one_sub_X_mul_mk_one : (1 - X : ℚ⟦X⟧) * PowerSeries.mk 1 = 1 := by
  ext n
  cases n with
  | zero => simp [sub_mul]
  | succ n =>
    simp [sub_mul, coeff_succ_X_mul]

/-- Constant coefficient of `P_ps` is `-1`. -/
@[simp] theorem constantCoeff_P_ps : constantCoeff P_ps = -1 := by
  simp [P_ps_def]

/-- Constant coefficient of `Q_ps` is `-1`. -/
@[simp] theorem constantCoeff_Q_ps : constantCoeff Q_ps = -1 := by
  simp [Q_ps_def]

/-- Constant coefficient of `W_ps` is `1`. -/
@[simp] theorem constantCoeff_W_ps : constantCoeff W_ps = 1 :=
  constantCoeff_posSqrt _

/-- Constant coefficient of `omega_ps` is `1`. -/
@[simp] theorem constantCoeff_omega_ps : constantCoeff omega_ps = 1 := by
  simp [omega_ps_def]

/-- Constant coefficient of `lam1_ps` is `2`. -/
@[simp] theorem constantCoeff_lam1_ps : constantCoeff lam1_ps = 2 := by
  rw [lam1_ps_def]
  simp only [map_add, map_sub, map_one, map_pow, constantCoeff_X, constantCoeff_omega_ps]
  norm_num

/-- Constant coefficient of `lam2_ps` is `0`. -/
@[simp] theorem constantCoeff_lam2_ps : constantCoeff lam2_ps = 0 := by
  rw [lam2_ps_def]
  simp only [map_add, map_sub, map_one, map_pow, constantCoeff_X, constantCoeff_omega_ps]
  norm_num

/-- Constant coefficient of `Au_ps` is `-2`. -/
@[simp] theorem constantCoeff_Au_ps : constantCoeff Au_ps = -2 := by
  rw [Au_ps_def]
  simp only [map_add, map_sub, map_mul, map_one, map_pow, constantCoeff_X, constantCoeff_P_ps,
    constantCoeff_Q_ps, constantCoeff_mk, constantCoeff_omega_ps, Pi.one_apply]
  norm_num

/-- `lam1_ps` is a unit in `ℚ⟦X⟧`. -/
theorem isUnit_lam1_ps : IsUnit lam1_ps :=
  isUnit_of_constantCoeff_ne_zero (by rw [constantCoeff_lam1_ps]; norm_num)

/-- `Au_ps` is a unit in `ℚ⟦X⟧`. -/
theorem isUnit_Au_ps : IsUnit Au_ps :=
  isUnit_of_constantCoeff_ne_zero (by rw [constantCoeff_Au_ps]; norm_num)

/-- Defining square identity `W_ps ^ 2 = (1 - X) * (1 - 3X - X^2 - X^3)`. -/
theorem W_ps_sq : W_ps ^ 2 = (1 - X) * (1 - 3 * X - X ^ 2 - X ^ 3) :=
  posSqrt_sq (by simp)

/-- Square identity `omega_ps ^ 2 = X^6 + 2X^5 + 3X^4 - 5X^2 - 2X + 1`. -/
theorem omega_ps_sq :
    omega_ps ^ 2 = X ^ 6 + 2 * X ^ 5 + 3 * X ^ 4 - 5 * X ^ 2 - 2 * X + 1 := by
  rw [omega_ps_def, mul_pow, W_ps_sq]
  ring

/-- Sum of the characteristic roots `λ₁ + λ₂ = 2 (1 - X + X^2 + X^3)`. -/
theorem lam1_ps_add_lam2_ps :
    lam1_ps + lam2_ps = 2 * (1 - X + X ^ 2 + X ^ 3) := by
  rw [lam1_ps_def, lam2_ps_def]
  ring

/-- Product of the characteristic roots `λ₁ λ₂ = 4 X^2 (2 - X^2)`. -/
theorem lam1_ps_mul_lam2_ps :
    lam1_ps * lam2_ps = 4 * X ^ 2 * (2 - X ^ 2) := by
  rw [lam1_ps_def, lam2_ps_def]
  linear_combination -omega_ps_sq

private theorem lam1_ps_sq :
    lam1_ps ^ 2 = 2 * (1 - X + X ^ 2 + X ^ 3) * lam1_ps - 4 * (2 * X ^ 2 - X ^ 4) := by
  linear_combination lam1_ps * lam1_ps_add_lam2_ps - lam1_ps_mul_lam2_ps

private theorem lam2_ps_sq :
    lam2_ps ^ 2 = 2 * (1 - X + X ^ 2 + X ^ 3) * lam2_ps - 4 * (2 * X ^ 2 - X ^ 4) := by
  linear_combination lam2_ps * lam1_ps_add_lam2_ps - lam1_ps_mul_lam2_ps

private theorem numBinet_eq (H : ℕ) :
    Ao_ps * lam1_ps ^ H + Bo_ps * lam2_ps ^ H =
      2 ^ (H + 1) * (P_ps * (X + 1)) * numPoly H := by
  induction H using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      rw [Ao_ps_def, Bo_ps_def, numPoly_zero]
      ring
    | 1 =>
      rw [Ao_ps_def, Bo_ps_def, lam1_ps_def, lam2_ps_def, P_ps_def, numPoly_one]
      linear_combination 2 * (X - 1) * omega_ps_sq
    | k + 2 =>
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      rw [numPoly_succ_succ]
      have h1 : lam1_ps ^ (k + 2) = lam1_ps ^ k * lam1_ps ^ 2 := by rw [← pow_add]
      have h2 : lam2_ps ^ (k + 2) = lam2_ps ^ k * lam2_ps ^ 2 := by rw [← pow_add]
      rw [h1, h2, lam1_ps_sq, lam2_ps_sq]
      linear_combination 2 * (1 - X + X ^ 2 + X ^ 3) * ih1 - 4 * (2 * X ^ 2 - X ^ 4) * ih0

private theorem denBinet_eq (H : ℕ) :
    Au_ps * lam1_ps ^ H + Bu_ps * lam2_ps ^ H =
      2 ^ (H + 1) * (P_ps * (X + 1)) * denPoly H := by
  induction H using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      rw [Au_ps_def, Bu_ps_def, denPoly_zero]
      ring
    | 1 =>
      have hu : IsUnit (1 - X : ℚ⟦X⟧) := isUnit_of_constantCoeff_ne_zero (by simp)
      refine hu.mul_left_cancel ?_
      rw [Au_ps_def, Bu_ps_def, lam1_ps_def, lam2_ps_def, P_ps_def, Q_ps_def, denPoly_one]
      linear_combination
        2 * (X ^ 3 - X ^ 2 + 3 * X - 1) * omega_ps ^ 2 * one_sub_X_mul_mk_one +
          2 * (X ^ 3 - X ^ 2 + 3 * X - 1) * omega_ps_sq
    | k + 2 =>
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      rw [denPoly_succ_succ]
      have h1 : lam1_ps ^ (k + 2) = lam1_ps ^ k * lam1_ps ^ 2 := by rw [← pow_add]
      have h2 : lam2_ps ^ (k + 2) = lam2_ps ^ k * lam2_ps ^ 2 := by rw [← pow_add]
      rw [h1, h2, lam1_ps_sq, lam2_ps_sq]
      linear_combination 2 * (1 - X + X ^ 2 + X ^ 3) * ih1 - 4 * (2 * X ^ 2 - X ^ 4) * ih0

/-- **Exact Binet closed form** for the bounded-height skew Motzkin generating function `s[H]`. -/
theorem binet_sBoundedSeries (H : ℕ) :
    (Au_ps * lam1_ps ^ H + Bu_ps * lam2_ps ^ H) * sBoundedSeries H =
      Ao_ps * lam1_ps ^ H + Bo_ps * lam2_ps ^ H := by
  rw [denBinet_eq, numBinet_eq, mul_assoc, denPoly_mul_sBoundedSeries]

/-- The Binet denominator has nonzero constant term `-(2 ^ (H + 1))`, so it is a unit in `ℚ⟦X⟧`
and uniquely determines `sBoundedSeries H`. -/
theorem constantCoeff_binet_den_ne_zero (H : ℕ) :
    constantCoeff (Au_ps * lam1_ps ^ H + Bu_ps * lam2_ps ^ H) ≠ 0 := by
  rw [denBinet_eq]
  simp only [map_mul, map_pow, map_add, map_one, map_ofNat, constantCoeff_P_ps, constantCoeff_X,
    constantCoeff_denPoly, zero_add, mul_one, mul_neg, neg_ne_zero]
  exact pow_ne_zero _ (by norm_num)

/-! ### Infinite-Height Limit, Tail Formula, and Positivity Identities -/

/-- Multiplicative inverse of `lam1_ps` in `ℚ⟦X⟧`. -/
private noncomputable def lam1Inv : ℚ⟦X⟧ :=
  invOfUnit lam1_ps (Units.mk0 (2 : ℚ) (by norm_num))

private theorem lam1_ps_mul_lam1Inv : lam1_ps * lam1Inv = 1 :=
  mul_invOfUnit lam1_ps (Units.mk0 (2 : ℚ) (by norm_num)) constantCoeff_lam1_ps

/-- Ratio `q = λ₂ / λ₁` of the two characteristic roots in `ℚ⟦X⟧`. -/
noncomputable def q_ps : ℚ⟦X⟧ :=
  lam2_ps * lam1Inv

/-- Definitional expansion of `q_ps`. -/
theorem q_ps_def :
    q_ps = lam2_ps * invOfUnit lam1_ps (Units.mk0 (2 : ℚ) (by norm_num)) := by rfl

/-- Defining relation `λ₁ q = λ₂`. -/
theorem lam1_ps_mul_q_ps : lam1_ps * q_ps = lam2_ps := by
  rw [q_ps, mul_left_comm, lam1_ps_mul_lam1Inv, mul_one]

/-- Divisibility identity `q_ps = X^2 * (4 * (2 - X^2) * lam1Inv ^ 2)`. -/
private theorem q_ps_eq_X_sq_mul : q_ps = X ^ 2 * (4 * (2 - X ^ 2) * lam1Inv ^ 2) := by
  have h1 : lam1_ps * lam2_ps = 4 * X ^ 2 * (2 - X ^ 2) := lam1_ps_mul_lam2_ps
  have h2 := lam1_ps_mul_lam1Inv
  rw [q_ps]
  linear_combination lam1Inv ^ 2 * h1 - lam2_ps * lam1Inv * h2

private theorem coeff_mul_q_ps_pow_eq_zero {f : ℚ⟦X⟧} {H n : ℕ} (hn : n < 2 * H) :
    coeff n (f * q_ps ^ H) = 0 := by
  have hpow : f * q_ps ^ H = X ^ (2 * H) * (f * (4 * (2 - X ^ 2) * lam1Inv ^ 2) ^ H) := by
    rw [q_ps_eq_X_sq_mul, mul_pow, ← pow_mul]
    ring
  rw [hpow, coeff_X_pow_mul']
  exact ite_eq_right_iff.mpr (by omega)

/-- **Infinite-height limit `s[∞] = A_o / A_u = SM`**: `Au_ps * sm_ps = Ao_ps`. -/
theorem Au_ps_mul_sm_ps : Au_ps * sm_ps = Ao_ps := by
  ext n
  let H := n + 1
  have hbinet := congrArg (· * lam1Inv ^ H) (binet_sBoundedSeries H)
  have hnorm : (Au_ps + Bu_ps * q_ps ^ H) * sBoundedSeries H = Ao_ps + Bo_ps * q_ps ^ H := by
    have h1 : lam1_ps ^ H * lam1Inv ^ H = 1 := by
      rw [← mul_pow, lam1_ps_mul_lam1Inv, one_pow]
    have h2 : lam2_ps ^ H * lam1Inv ^ H = q_ps ^ H := by
      rw [← mul_pow, q_ps]
    linear_combination hbinet - Au_ps * sBoundedSeries H * h1 -
      Bu_ps * sBoundedSeries H * h2 + Ao_ps * h1 + Bo_ps * h2
  have hc := congrArg (coeff n) hnorm
  simp only [add_mul, map_add] at hc
  have hz1 : coeff n ((Bu_ps * sBoundedSeries H) * q_ps ^ H) = 0 :=
    coeff_mul_q_ps_pow_eq_zero (by omega)
  have hz1' : coeff n (Bu_ps * q_ps ^ H * sBoundedSeries H) = 0 := by
    rwa [mul_right_comm] at hz1
  have hz2 : coeff n (Bo_ps * q_ps ^ H) = 0 :=
    coeff_mul_q_ps_pow_eq_zero (by omega)
  rw [hz1', hz2, add_zero, add_zero] at hc
  have hagree : coeff n (Au_ps * sBoundedSeries H) = coeff n (Au_ps * sm_ps) := by
    simp only [coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hle : p.2 ≤ H := by
      have hsum := Finset.mem_antidiagonal.mp hp
      omega
    have hgt : gtHeightSkewMotzkinCount H p.2 = 0 := gtHeightSkewMotzkinCount_eq_zero_of_ge hle
    have hcnt := boundedSkewMotzkinCount_add_gtHeight H p.2
    rw [hgt, add_zero] at hcnt
    simp [hcnt]
  rw [← hagree, hc]

/-- Closed-form algebraic equation `2 X^2 SM(X) = (1 - X)^2 - W(X)` for skew Motzkin paths. -/
theorem two_mul_X_sq_mul_sm_ps : 2 * X ^ 2 * sm_ps = (1 - X) ^ 2 - W_ps := by
  have halg : Au_ps * ((1 - X) ^ 2 - W_ps) = 2 * X ^ 2 * Ao_ps := by
    have hu : IsUnit (1 - X : ℚ⟦X⟧) := isUnit_of_constantCoeff_ne_zero (by simp)
    refine hu.mul_left_cancel ?_
    rw [Au_ps_def, Ao_ps_def, omega_ps_def, P_ps_def, Q_ps_def]
    linear_combination
      (X ^ 3 - X ^ 2 + 3 * X - 1) * (1 + X) * W_ps * ((1 - X) ^ 2 - W_ps) * one_sub_X_mul_mk_one -
        (1 + X) * (X ^ 3 - X ^ 2 + 3 * X - 1) * W_ps_sq
  refine isUnit_Au_ps.mul_left_cancel ?_
  linear_combination 2 * X ^ 2 * Au_ps_mul_sm_ps - halg

/-- **Exact tail formula** for `s[>H] = s[∞] - s[H]`. -/
theorem sGtSeries_binet (H : ℕ) :
    Au_ps * (Au_ps * lam1_ps ^ H + Bu_ps * lam2_ps ^ H) * sGtSeries H =
      (Ao_ps * Bu_ps - Au_ps * Bo_ps) * lam2_ps ^ H := by
  have hsum := sBoundedSeries_add_sGtSeries H
  have hbinet := binet_sBoundedSeries H
  have hsm := Au_ps_mul_sm_ps
  linear_combination
    Au_ps * (Au_ps * lam1_ps ^ H + Bu_ps * lam2_ps ^ H) * hsum +
      (Au_ps * lam1_ps ^ H + Bu_ps * lam2_ps ^ H) * hsm - Au_ps * hbinet

/-- Polynomial identity `(1 - X)^3 P(X) + Q(X)^2 = 4 X^4`. -/
theorem one_sub_X_cube_mul_P_ps_add_Q_ps_sq :
    (1 - X) ^ 3 * P_ps + Q_ps ^ 2 = 4 * X ^ 4 := by
  rw [P_ps_def, Q_ps_def]
  ring

/-- Factorization `A_u = (1 + X) (1 - X)⁻¹ W (Q - (1 - X) W)`. -/
theorem Au_ps_eq_factor :
    Au_ps = (1 + X) * PowerSeries.mk 1 * W_ps * (Q_ps - (1 - X) * W_ps) := by
  have hu : IsUnit (1 - X : ℚ⟦X⟧) := isUnit_of_constantCoeff_ne_zero (by simp)
  refine hu.mul_left_cancel ?_
  rw [Au_ps_def, omega_ps_def, P_ps_def, Q_ps_def]
  linear_combination
    (1 + X) * W_ps ^ 2 * (1 - X) * one_sub_X_mul_mk_one + (1 + X) * (1 - X) * W_ps_sq

/-- Factorization `B_u = -(1 + X) (1 - X)⁻¹ W (Q + (1 - X) W)`. -/
theorem Bu_ps_eq_factor :
    Bu_ps = -((1 + X) * PowerSeries.mk 1 * W_ps * (Q_ps + (1 - X) * W_ps)) := by
  have hu : IsUnit (1 - X : ℚ⟦X⟧) := isUnit_of_constantCoeff_ne_zero (by simp)
  refine hu.mul_left_cancel ?_
  rw [Bu_ps_def, omega_ps_def, P_ps_def, Q_ps_def]
  linear_combination
    (1 + X) * W_ps ^ 2 * (1 - X) * one_sub_X_mul_mk_one + (1 + X) * (1 - X) * W_ps_sq

/-- Determinant identity `A_o B_u - A_u B_o = 4 X^2 ((1 + X) (1 - X)⁻¹)^2 W^3`. -/
theorem Ao_ps_mul_Bu_ps_sub_Au_ps_mul_Bo_ps :
    Ao_ps * Bu_ps - Au_ps * Bo_ps =
      4 * X ^ 2 * ((1 + X) * PowerSeries.mk 1) ^ 2 * W_ps ^ 3 := by
  have hu : IsUnit ((1 - X : ℚ⟦X⟧) ^ 2) := (isUnit_of_constantCoeff_ne_zero (by simp)).pow 2
  refine hu.mul_left_cancel ?_
  rw [Ao_ps_def, Bo_ps_def, Au_ps_def, Bu_ps_def, omega_ps_def, P_ps_def, Q_ps_def]
  have h1 := one_sub_X_mul_mk_one
  have hsq : (1 - X : ℚ⟦X⟧) ^ 2 * (PowerSeries.mk 1) ^ 2 = 1 := by
    rw [← mul_pow, h1, one_pow]
  linear_combination
    -2 * (X ^ 3 + X ^ 2 + 3 * X - 1) * (X + 1) * (X ^ 3 - X ^ 2 + 3 * X - 1) * (1 + X) *
        W_ps * (1 - X) * h1 -
      4 * X ^ 2 * (1 + X) ^ 2 * W_ps ^ 3 * hsq -
      4 * X ^ 2 * (1 + X) ^ 2 * W_ps * W_ps_sq

/-- Nonnegative series `b_ps = ((1 - X) SM(X) - 1)^2` satisfying `A_u b = -B_u`. -/
noncomputable def b_ps : ℚ⟦X⟧ :=
  ((1 - X) * sm_ps - 1) ^ 2

/-- Definitional expansion of `b_ps`. -/
theorem b_ps_def : b_ps = ((1 - X) * sm_ps - 1) ^ 2 := by rfl

/-- Positivity-revealing identity `(2 - X^2) q = X^2 (1 + (1 + X) SM(X))^2`. -/
theorem two_sub_X_sq_mul_q_ps :
    (2 - X ^ 2) * q_ps = X ^ 2 * (1 + (1 + X) * sm_ps) ^ 2 := by
  have hlam2 : 2 * X ^ 2 * (1 + (1 + X) * sm_ps) = lam2_ps := by
    rw [lam2_ps_def, omega_ps_def]
    linear_combination (1 + X) * two_mul_X_sq_mul_sm_ps
  have hprod : 4 * X ^ 2 * lam1_ps * ((2 - X ^ 2) * q_ps) =
      4 * X ^ 2 * lam1_ps * (X ^ 2 * (1 + (1 + X) * sm_ps) ^ 2) := by
    have hq := lam1_ps_mul_q_ps
    have h12 := lam1_ps_mul_lam2_ps
    linear_combination
      4 * X ^ 2 * (2 - X ^ 2) * hq - lam2_ps * h12 -
        lam1_ps * (2 * X ^ 2 * (1 + (1 + X) * sm_ps) + lam2_ps) * hlam2
  have hstep1 : 4 * X ^ 2 * ((2 - X ^ 2) * q_ps) =
      4 * X ^ 2 * (X ^ 2 * (1 + (1 + X) * sm_ps) ^ 2) :=
    isUnit_lam1_ps.mul_left_cancel (by linear_combination hprod)
  have h4 : IsUnit (4 : ℚ⟦X⟧) :=
    isUnit_of_constantCoeff_ne_zero (by rw [map_ofNat]; norm_num)
  have hstep2 : X ^ 2 * ((2 - X ^ 2) * q_ps) =
      X ^ 2 * (X ^ 2 * (1 + (1 + X) * sm_ps) ^ 2) :=
    h4.mul_left_cancel (by linear_combination hstep1)
  exact X_pow_mul_cancel (k := 2) hstep2

/-- Algebraic relation `A_u b = -B_u`. -/
theorem Au_ps_mul_b_ps : Au_ps * b_ps = -Bu_ps := by
  have hu : 2 * X ^ 2 * ((1 - X) * sm_ps - 1) = -(Q_ps + (1 - X) * W_ps) := by
    rw [Q_ps_def]
    linear_combination (1 - X) * two_mul_X_sq_mul_sm_ps
  have hQ : (Q_ps - (1 - X) * W_ps) * (Q_ps + (1 - X) * W_ps) = 4 * X ^ 4 := by
    have hW := W_ps_sq
    rw [Q_ps_def]
    linear_combination -(1 - X) ^ 2 * hW
  have hb4 : 4 * X ^ 4 * ((Q_ps - (1 - X) * W_ps) * b_ps) =
      4 * X ^ 4 * (Q_ps + (1 - X) * W_ps) := by
    rw [b_ps_def]
    linear_combination
      (Q_ps - (1 - X) * W_ps) * (2 * X ^ 2 * ((1 - X) * sm_ps - 1) - (Q_ps + (1 - X) * W_ps)) *
          hu +
        (Q_ps + (1 - X) * W_ps) * hQ
  have h4 : IsUnit (4 : ℚ⟦X⟧) :=
    isUnit_of_constantCoeff_ne_zero (by rw [map_ofNat]; norm_num)
  have hQb : (Q_ps - (1 - X) * W_ps) * b_ps = Q_ps + (1 - X) * W_ps :=
    X_pow_mul_cancel (k := 4) (h4.mul_left_cancel (by linear_combination hb4))
  rw [Au_ps_eq_factor, Bu_ps_eq_factor]
  linear_combination (1 + X) * PowerSeries.mk 1 * W_ps * hQb

/-- Simplified algebraic tail identity for `s[>H]`. -/
theorem sGtSeries_simplified (H : ℕ) :
    (Q_ps - (1 - X) * W_ps) ^ 2 * (1 - b_ps * q_ps ^ H) * sGtSeries H =
      4 * X ^ 2 * W_ps * q_ps ^ H := by
  have htail := congrArg (· * lam1Inv ^ H) (sGtSeries_binet H)
  have h1 : lam1_ps ^ H * lam1Inv ^ H = 1 := by
    rw [← mul_pow, lam1_ps_mul_lam1Inv, one_pow]
  have h2 : lam2_ps ^ H * lam1Inv ^ H = q_ps ^ H := by
    rw [← mul_pow, q_ps]
  have hnorm : Au_ps ^ 2 * (1 - b_ps * q_ps ^ H) * sGtSeries H =
      (Ao_ps * Bu_ps - Au_ps * Bo_ps) * q_ps ^ H := by
    linear_combination htail - Au_ps ^ 2 * sGtSeries H * h1 -
      Au_ps * Bu_ps * sGtSeries H * h2 + (Ao_ps * Bu_ps - Au_ps * Bo_ps) * h2 -
      Au_ps * q_ps ^ H * sGtSeries H * Au_ps_mul_b_ps
  rw [Ao_ps_mul_Bu_ps_sub_Au_ps_mul_Bo_ps, Au_ps_eq_factor] at hnorm
  have hunit : IsUnit (((1 + X) * PowerSeries.mk 1 * W_ps) ^ 2) := by
    refine (isUnit_of_constantCoeff_ne_zero ?_).pow 2
    simp only [map_mul, map_add, map_one, constantCoeff_X, constantCoeff_mk, constantCoeff_W_ps,
      Pi.one_apply]
    norm_num
  exact hunit.mul_left_cancel (by linear_combination hnorm)

/-! ### Coefficient Positivity and Low-Degree Values for `q_ps` and `b_ps` -/

private theorem coeff_two_mul (n : ℕ) (f : ℚ⟦X⟧) :
    coeff n (2 * f) = 2 * coeff n f := by
  have h2 : (2 : ℚ⟦X⟧) = C 2 := (map_ofNat C 2).symm
  rw [h2, coeff_C_mul]

private theorem coeff_four_mul (n : ℕ) (f : ℚ⟦X⟧) :
    coeff n (4 * f) = 4 * coeff n f := by
  have h4 : (4 : ℚ⟦X⟧) = C 4 := (map_ofNat C 4).symm
  rw [h4, coeff_C_mul]

private theorem coeff_X_eq (n : ℕ) :
    coeff n (X : ℚ⟦X⟧) = if n = 1 then 1 else 0 := by
  simpa using coeff_X_pow (R := ℚ) n 1

private theorem coeff_mul_nonneg {f g : ℚ⟦X⟧}
    (hf : ∀ n, 0 ≤ coeff n f) (hg : ∀ n, 0 ≤ coeff n g) (n : ℕ) :
    0 ≤ coeff n (f * g) := by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hf p.1) (hg p.2)

private theorem coeff_sq_nonneg {f : ℚ⟦X⟧} (hf : ∀ n, 0 ≤ coeff n f) (n : ℕ) :
    0 ≤ coeff n (f ^ 2) := by
  rw [sq]
  exact coeff_mul_nonneg hf hf n

/-- Combinatorial identity `[X^n] ((1 - X) SM(X) - 1) = g_n(0) + k_n(0)`. -/
theorem coeff_one_sub_X_mul_sm_ps_sub_one (n : ℕ) :
    coeff n ((1 - X) * sm_ps - 1) = (gCount n 0 + kCount n 0 : ℚ) := by
  cases n with
  | zero =>
    simp [sub_mul]
  | succ n =>
    have hsm : skewMotzkinCount (n + 1) =
        skewMotzkinCount n + gCount (n + 1) 0 + kCount (n + 1) 0 := by
      have h1 := skewMotzkinCount_eq_partialZero (n + 1)
      have h2 := partialSkewMotzkinCount_eq_sum (n + 1) 0
      have h3 := fCount_succ_zero n
      have h4 := hCount_succ n 0
      have h5 := partialSkewMotzkinCount_eq_sum n 0
      have h6 := skewMotzkinCount_eq_partialZero n
      omega
    simp only [sub_mul, one_mul, map_sub, coeff_sm_ps, coeff_succ_X_mul, coeff_one,
      Nat.succ_ne_zero, ↓reduceIte, sub_zero]
    have hq : (skewMotzkinCount (n + 1) : ℚ) =
        (skewMotzkinCount n : ℚ) + (gCount (n + 1) 0 : ℚ) + (kCount (n + 1) 0 : ℚ) := by
      exact_mod_cast hsm
    linarith

/-- Every coefficient of `b_ps` is nonnegative. -/
theorem coeff_b_ps_nonneg (n : ℕ) : 0 ≤ coeff n b_ps := by
  rw [b_ps_def]
  refine coeff_sq_nonneg (fun k => ?_) n
  rw [coeff_one_sub_X_mul_sm_ps_sub_one]
  positivity

/-- Every coefficient of `q_ps` is nonnegative. -/
theorem coeff_q_ps_nonneg (n : ℕ) : 0 ≤ coeff n q_ps := by
  have h1 : ∀ k, 0 ≤ coeff k (1 + (1 + X) * sm_ps) := by
    intro k
    have hsm : ∀ m, 0 ≤ coeff m sm_ps := fun m => by rw [coeff_sm_ps]; positivity
    have h1X : ∀ m, 0 ≤ coeff m (1 + X : ℚ⟦X⟧) := by
      intro m
      rw [map_add, coeff_one, coeff_X_eq]
      split_ifs <;> norm_num
    rw [map_add]
    have hone : 0 ≤ coeff k (1 : ℚ⟦X⟧) := by
      rw [coeff_one]; split_ifs <;> norm_num
    exact add_nonneg hone (coeff_mul_nonneg h1X hsm k)
  have hT : ∀ k, 0 ≤ coeff k (X ^ 2 * (1 + (1 + X) * sm_ps) ^ 2) := by
    intro k
    rw [coeff_X_pow_mul']
    split_ifs
    · exact coeff_sq_nonneg h1 (k - 2)
    · exact le_rfl
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    have hc := congrArg (coeff k) two_sub_X_sq_mul_q_ps
    rw [sub_mul, map_sub, coeff_two_mul, coeff_X_pow_mul'] at hc
    split_ifs at hc with hk
    · have hlt : k - 2 < k := by omega
      have hprev := ih (k - 2) hlt
      have htk := hT k
      linarith
    · have htk := hT k
      linarith

private theorem coeff_W_ps_values :
    coeff 0 W_ps = 1 ∧ coeff 1 W_ps = -2 ∧ coeff 2 W_ps = -1 ∧
      coeff 3 W_ps = -2 ∧ coeff 4 W_ps = -4 ∧ coeff 5 W_ps = -10 := by
  have hsq : W_ps ^ 2 = 1 - 4 * X + 2 * X ^ 2 + X ^ 4 := by
    rw [W_ps_sq]; ring
  have hmul : ∀ n, coeff n (W_ps ^ 2) =
      ∑ i ∈ Finset.range (n + 1), coeff i W_ps * coeff (n - i) W_ps := by
    intro n
    rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hc0 : coeff 0 W_ps = 1 := coeff_zero_posSqrt _
  have hc1 : coeff 1 W_ps = -2 := by
    have h := congrArg (coeff 1) hsq
    rw [hmul 1, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.sub_self, Nat.sub_zero, hc0, map_add, map_sub, coeff_one, coeff_X_eq,
      coeff_X_pow, coeff_two_mul, coeff_four_mul] at h
    norm_num at h; linarith
  have hc2 : coeff 2 W_ps = -1 := by
    have h := congrArg (coeff 2) hsq
    rw [hmul 2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.sub_self, Nat.sub_zero, show 2 - 1 = 1 from rfl, hc0, hc1, map_add, map_sub,
      coeff_one, coeff_X_eq, coeff_X_pow, coeff_two_mul, coeff_four_mul] at h
    norm_num at h; linarith
  have hc3 : coeff 3 W_ps = -2 := by
    have h := congrArg (coeff 3) hsq
    rw [hmul 3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at h
    simp only [Nat.sub_self, Nat.sub_zero, show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl,
      hc0, hc1, hc2, map_add, map_sub, coeff_one, coeff_X_eq, coeff_X_pow, coeff_two_mul,
      coeff_four_mul] at h
    norm_num at h; linarith
  have hc4 : coeff 4 W_ps = -4 := by
    have h := congrArg (coeff 4) hsq
    rw [hmul 4, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.sub_self, Nat.sub_zero, show 4 - 1 = 3 from rfl, show 4 - 2 = 2 from rfl,
      show 4 - 3 = 1 from rfl, hc0, hc1, hc2, hc3, map_add, map_sub, coeff_one, coeff_X_eq,
      coeff_X_pow, coeff_two_mul, coeff_four_mul] at h
    norm_num at h; linarith
  have hc5 : coeff 5 W_ps = -10 := by
    have h := congrArg (coeff 5) hsq
    rw [hmul 5, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.sub_self, Nat.sub_zero, show 5 - 1 = 4 from rfl, show 5 - 2 = 3 from rfl,
      show 5 - 3 = 2 from rfl, show 5 - 4 = 1 from rfl, hc0, hc1, hc2, hc3, hc4, map_add,
      map_sub, coeff_one, coeff_X_eq, coeff_X_pow, coeff_two_mul, coeff_four_mul] at h
    norm_num at h; linarith
  exact ⟨hc0, hc1, hc2, hc3, hc4, hc5⟩

private theorem coeff_sm_ps_values :
    coeff 0 sm_ps = 1 ∧ coeff 1 sm_ps = 1 ∧ coeff 2 sm_ps = 2 ∧ coeff 3 sm_ps = 5 := by
  have ⟨_, _, _, hW3, hW4, hW5⟩ := coeff_W_ps_values
  have heq : 2 * (X ^ 2 * sm_ps) = 1 - 2 * X + X ^ 2 - W_ps := by
    linear_combination two_mul_X_sq_mul_sm_ps
  have hstep : ∀ n : ℕ, 2 * coeff n sm_ps =
      coeff (n + 2) (1 - 2 * X + X ^ 2 - W_ps) := by
    intro n
    have hc := congrArg (coeff (n + 2)) heq
    rw [coeff_two_mul, coeff_X_pow_mul'] at hc
    simpa using hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coeff_zero_eq_constantCoeff, constantCoeff_sm_ps]
  · have h := hstep 1
    simp only [map_sub, map_add, coeff_one, coeff_X_eq, coeff_X_pow, coeff_two_mul, hW3] at h
    norm_num [-coeff_sm_ps] at h; linarith
  · have h := hstep 2
    simp only [map_sub, map_add, coeff_one, coeff_X_eq, coeff_X_pow, coeff_two_mul, hW4] at h
    norm_num [-coeff_sm_ps] at h; linarith
  · have h := hstep 3
    simp only [map_sub, map_add, coeff_one, coeff_X_eq, coeff_X_pow, coeff_two_mul, hW5] at h
    norm_num [-coeff_sm_ps] at h; linarith

/-- Constant coefficient of `q_ps` is `0`. -/
theorem coeff_zero_q_ps : coeff 0 q_ps = 0 := by
  have hc := congrArg (coeff 0) two_sub_X_sq_mul_q_ps
  rw [sub_mul, map_sub, coeff_two_mul, coeff_X_pow_mul', coeff_X_pow_mul'] at hc
  norm_num at hc
  rw [coeff_zero_eq_constantCoeff]
  exact hc

/-- Linear coefficient of `q_ps` is `0`. -/
theorem coeff_one_q_ps : coeff 1 q_ps = 0 := by
  have hc := congrArg (coeff 1) two_sub_X_sq_mul_q_ps
  rw [sub_mul, map_sub, coeff_two_mul, coeff_X_pow_mul', coeff_X_pow_mul'] at hc
  norm_num at hc; linarith

/-- Quadratic coefficient `coeff 2 q_ps = 2`. -/
theorem coeff_two_q_ps : coeff 2 q_ps = 2 := by
  have ⟨h0, _, _, _⟩ := coeff_sm_ps_values
  have hc := congrArg (coeff 2) two_sub_X_sq_mul_q_ps
  rw [sub_mul, map_sub, coeff_two_mul, coeff_X_pow_mul', coeff_X_pow_mul'] at hc
  simp only [le_refl, ↓reduceIte, Nat.sub_self, coeff_zero_q_ps, sub_zero] at hc
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_one] at hc
  simp only [Nat.sub_zero, map_add, add_mul, one_mul, coeff_one, ↓reduceIte, coeff_zero_X_mul,
    add_zero, h0] at hc
  linarith

/-- Cubic coefficient `coeff 3 q_ps = 4`. -/
theorem coeff_three_q_ps : coeff 3 q_ps = 4 := by
  have ⟨h0, h1, _, _⟩ := coeff_sm_ps_values
  have hc := congrArg (coeff 3) two_sub_X_sq_mul_q_ps
  rw [sub_mul, map_sub, coeff_two_mul, coeff_X_pow_mul', coeff_X_pow_mul'] at hc
  simp only [show 2 ≤ 3 by omega, ↓reduceIte, show 3 - 2 = 1 from rfl, coeff_one_q_ps,
    sub_zero] at hc
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_one] at hc
  simp only [Nat.sub_self, Nat.sub_zero, map_add, add_mul, one_mul, coeff_one, ↓reduceIte,
    Nat.one_ne_zero, coeff_zero_X_mul, coeff_succ_X_mul, add_zero, h0, h1] at hc
  linarith

private theorem coeff_u_values :
    let u := (1 - X) * sm_ps - 1
    coeff 0 u = 0 ∧ coeff 1 u = 0 ∧ coeff 2 u = 1 ∧ coeff 3 u = 3 := by
  have ⟨h0, h1, h2, h3⟩ := coeff_sm_ps_values
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [sub_mul]
  · rw [sub_mul, one_mul, map_sub, map_sub, coeff_one, coeff_succ_X_mul, h0, h1]
    norm_num
  · rw [sub_mul, one_mul, map_sub, map_sub, coeff_one, coeff_succ_X_mul, h1, h2]
    norm_num
  · rw [sub_mul, one_mul, map_sub, map_sub, coeff_one, coeff_succ_X_mul, h2, h3]
    norm_num

/-- Degree-`4` coefficient `coeff 4 b_ps = 1`. -/
theorem coeff_four_b_ps : coeff 4 b_ps = 1 := by
  have ⟨hu0, hu1, hu2, _⟩ := coeff_u_values
  rw [b_ps_def, sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.sub_self, Nat.sub_zero, show 4 - 1 = 3 from rfl, show 4 - 2 = 2 from rfl,
    show 4 - 3 = 1 from rfl, hu0, hu1, hu2]
  norm_num

/-- Degree-`5` coefficient `coeff 5 b_ps = 6`. -/
theorem coeff_five_b_ps : coeff 5 b_ps = 6 := by
  have ⟨hu0, hu1, hu2, hu3⟩ := coeff_u_values
  rw [b_ps_def, sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_self, Nat.sub_zero, show 5 - 1 = 4 from rfl, show 5 - 2 = 3 from rfl,
    show 5 - 3 = 2 from rfl, show 5 - 4 = 1 from rfl, hu0, hu1, hu2, hu3]
  norm_num

end Papers.arxiv_2203_14999
