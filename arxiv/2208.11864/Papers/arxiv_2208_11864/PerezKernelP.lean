/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Navas, Ebner Pineda, Wilfredo O.
   Urbina, "Boundedness of the Gaussian Riesz Potentials on Gaussian variable Lebesgue spaces",
   arXiv:2208.11864, https://arxiv.org/abs/2208.11864. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11864.PerezMinimum
public import Papers.arxiv_2208_11864.LuxemburgNormAPI

/-!
# Dalmasso–Scotto Weight Transfer and Kernel $P(x, y)$ Maximal Bound

Formalizes the Dalmasso–Scotto exponential weight transfer (`exp_perezU_weight_transfer`) and the
dyadic-annulus Hardy–Littlewood maximal bound for the kernel
$P(x, y) = \|x + y\|^d e^{-\alpha_\infty \|x + y\| \|x - y\|}$
(`perezKernelP`, `perezKernelP_lintegral_le_maximal`, `perezKernelP_integral_le_maximal`) from
Section 2 (lines 986–1008) of Navas, Pineda, and Urbina (`arXiv:2208.11864`).

## Main declarations

- `Papers.«arxiv-2208.11864».perezKernelP`,
  `Papers.«arxiv-2208.11864».rpow_mul_exp_neg_le_const`,
  `Papers.«arxiv-2208.11864».integrable_rpow_mul_exp_neg_norm`,
  `Papers.«arxiv-2208.11864».exp_perezU_weight_transfer`,
  `Papers.«arxiv-2208.11864».perezKernelP_lintegral_le_maximal`,
  `Papers.«arxiv-2208.11864».perezKernelP_integral_le_maximal`.

## Source correspondence

- `main.tex`:
  - Section 2, lines 986–1008 (Dalmasso–Scotto 2017 Theorem 3.5): `perezKernelP`,
    `exp_perezU_weight_transfer`, `perezKernelP_lintegral_le_maximal`,
    `perezKernelP_integral_le_maximal`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2208_11864

open MeasureTheory MeasureTheory.VariableLebesgue Set
open scoped ENNReal

section PerezKernelP

variable {d : ℕ}

/-- Dalmasso–Scotto kernel $P(x, y) = \|x + y\|^d e^{-\alpha_\infty \|x + y\| \|x - y\|}$
(line 999). -/
@[expose] noncomputable def perezKernelP (d : ℕ) (αInf : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖x + y‖ ^ d * Real.exp (-αInf * ‖x + y‖ * ‖x - y‖)

/-- Definitional unfolding of `perezKernelP`. -/
lemma perezKernelP_def (d : ℕ) (αInf : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    perezKernelP d αInf x y = ‖x + y‖ ^ d * Real.exp (-αInf * ‖x + y‖ * ‖x - y‖) := rfl

private lemma exists_pInf_of_memPGammaInf [NeZero d] {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : MemPGammaInf p) {pMin pMax : ℝ} (hbd : ∀ x, p x ∈ Set.Icc pMin pMax) :
    ∃ pInf Cγ : ℝ, pMin ≤ pInf ∧ pInf ≤ pMax ∧ 0 < Cγ ∧
      ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 → |p x - pInf| ≤ Cγ / ‖x‖ ^ 2 := by
  obtain ⟨pInf, _, Cγ, hCγ, hdecay⟩ := memPGammaInf_iff.mp hp
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd_pos⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hstep : ∀ {δ : ℝ}, 0 < δ → ∃ z : EuclideanSpace ℝ (Fin d), |p z - pInf| < δ := by
    intro δ hδ
    set R := Real.sqrt (Cγ / δ) + 1
    have hR_pos : 0 < R := by positivity
    have hR_sq : Cγ / δ < R ^ 2 := by
      have : Real.sqrt (Cγ / δ) ^ 2 = Cγ / δ := Real.sq_sqrt (by positivity)
      nlinarith [Real.sqrt_nonneg (Cγ / δ)]
    have hnorm_Re : ‖R • e₀‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg hR_pos.le, he₀_norm, mul_one]
    have hne : R • e₀ ≠ 0 := by rw [← norm_ne_zero_iff, hnorm_Re]; exact hR_pos.ne'
    have h1 := hdecay (R • e₀) hne
    rw [hnorm_Re] at h1
    have h2 : Cγ / R ^ 2 < δ := by
      rw [div_lt_iff₀ (sq_pos_of_pos hR_pos)]; rw [div_lt_iff₀ hδ] at hR_sq; nlinarith
    exact ⟨R • e₀, h1.trans_lt h2⟩
  refine ⟨pInf, Cγ, ?_, ?_, hCγ, hdecay⟩
  · by_contra hlt; push Not at hlt
    obtain ⟨z, hz⟩ := hstep (show 0 < pMin - pInf by linarith)
    linarith [(hbd z).1, le_abs_self (p z - pInf)]
  · by_contra hlt; push Not at hlt
    obtain ⟨z, hz⟩ := hstep (show 0 < pInf - pMax by linarith)
    linarith [(hbd z).2, neg_le_abs (p z - pInf)]

/-- **Exponent weight transfer** (lines 986–1003): for
$p \in \mathcal{P}_{\gamma_d}^\infty$ with $1 < p_{\min} \le p(x) \le p_{\max}$ and
$0 < \epsilon < 1 / p'_\infty$,
$e^{-(1 - \epsilon)u(t_0; x, y)} e^{\|y\|^2 / p(y) - \|x\|^2 / p(x)} \le
C e^{-\alpha_\infty \|x + y\| \|x - y\|}$, where
$\alpha_\infty = \frac{1 - \epsilon}{2} - \left|\frac{1}{p_\infty} - \frac{1 - \epsilon}{2}\right|
> 0$. -/
theorem exp_perezU_weight_transfer [NeZero d] {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : MemPGammaInf p) {pMin pMax : ℝ} (hpMin : 1 < pMin)
    (hbd : ∀ x, p x ∈ Set.Icc pMin pMax) :
    ∃ pInf : ℝ, 1 < pInf ∧ ∀ {ε : ℝ}, 0 < ε → ε < 1 - 1 / pInf →
      0 < (1 - ε) / 2 - |1 / pInf - (1 - ε) / 2| ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (x y : EuclideanSpace ℝ (Fin d)),
        0 < perezB x y → x ≠ y →
          Real.exp (-(1 - ε) * perezU x y (perezT0 x y)) *
            Real.exp (‖y‖ ^ 2 / p y - ‖x‖ ^ 2 / p x) ≤
          C * Real.exp (-((1 - ε) / 2 - |1 / pInf - (1 - ε) / 2|) * ‖x + y‖ * ‖x - y‖) := by
  obtain ⟨pInf, Cγ, hpInf_lo, _, hCγ, hdecay⟩ := exists_pInf_of_memPGammaInf hp hbd
  have hpInf_gt1 : 1 < pInf := hpMin.trans_le hpInf_lo
  have hpMin_pos : 0 < pMin := zero_lt_one.trans hpMin
  have hpInf_pos : 0 < pInf := zero_lt_one.trans hpInf_gt1
  refine ⟨pInf, hpInf_gt1, fun {ε} hε0 hε_lt ↦ ?_⟩
  set αInf := (1 - ε) / 2 - |1 / pInf - (1 - ε) / 2|
  have hαInf_pos : 0 < αInf := by
    dsimp [αInf]
    rcases abs_cases (1 / pInf - (1 - ε) / 2) with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]; linarith
    · rw [h1]; have : 0 < 1 / pInf := one_div_pos.mpr hpInf_pos; linarith
  refine ⟨hαInf_pos, Real.exp (2 * Cγ / (pMin * pInf)), Real.exp_pos _, fun x y hb hxy ↦ ?_⟩
  have hwt_pt : ∀ z : EuclideanSpace ℝ (Fin d),
      |‖z‖ ^ 2 / p z - ‖z‖ ^ 2 / pInf| ≤ Cγ / (pMin * pInf) := by
    intro z
    by_cases hz0 : z = 0
    · subst hz0
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, sub_self, abs_zero]
      positivity
    · have hpz_pos : 0 < p z := hpMin_pos.trans_le (hbd z).1
      have hid : ‖z‖ ^ 2 / p z - ‖z‖ ^ 2 / pInf =
          ‖z‖ ^ 2 * ((pInf - p z) / (p z * pInf)) := by
        field_simp [hpz_pos.ne', hpInf_pos.ne']
      rw [hid, abs_mul, abs_of_nonneg (sq_nonneg _), abs_div, abs_sub_comm,
        abs_of_pos (mul_pos hpz_pos hpInf_pos)]
      have h1 : |p z - pInf| / (p z * pInf) ≤ (Cγ / ‖z‖ ^ 2) / (pMin * pInf) :=
        div_le_div₀ (by positivity) (hdecay z hz0) (mul_pos hpMin_pos hpInf_pos)
          (mul_le_mul_of_nonneg_right (hbd z).1 hpInf_pos.le)
      calc ‖z‖ ^ 2 * (|p z - pInf| / (p z * pInf))
          ≤ ‖z‖ ^ 2 * ((Cγ / ‖z‖ ^ 2) / (pMin * pInf)) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = Cγ / (pMin * pInf) := by
            field_simp [norm_ne_zero_iff.mpr hz0, hpMin_pos.ne', hpInf_pos.ne']
  have hwt_diff : ‖y‖ ^ 2 / p y - ‖x‖ ^ 2 / p x ≤
      2 * Cγ / (pMin * pInf) + (‖y‖ ^ 2 - ‖x‖ ^ 2) / pInf := by
    have hy_le : ‖y‖ ^ 2 / p y - ‖y‖ ^ 2 / pInf ≤ Cγ / (pMin * pInf) :=
      (le_abs_self _).trans (hwt_pt y)
    have hx_le : -(‖x‖ ^ 2 / p x - ‖x‖ ^ 2 / pInf) ≤ Cγ / (pMin * pInf) :=
      (neg_le_abs _).trans (hwt_pt x)
    have hsum : Cγ / (pMin * pInf) + Cγ / (pMin * pInf) = 2 * Cγ / (pMin * pInf) := by ring
    have heq : ‖y‖ ^ 2 / p y - ‖x‖ ^ 2 / p x =
        (‖y‖ ^ 2 / p y - ‖y‖ ^ 2 / pInf) + (-(‖x‖ ^ 2 / p x - ‖x‖ ^ 2 / pInf)) +
          (‖y‖ ^ 2 - ‖x‖ ^ 2) / pInf := by ring
    linarith
  have hcs : |‖y‖ ^ 2 - ‖x‖ ^ 2| ≤ ‖x + y‖ * ‖x - y‖ := by
    have hid : ‖y‖ ^ 2 - ‖x‖ ^ 2 = inner ℝ (y - x) (y + x) := by
      rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm x y]; ring
    rw [hid]
    calc |inner ℝ (y - x) (y + x)| ≤ ‖y - x‖ * ‖y + x‖ := abs_real_inner_le_norm _ _
      _ = ‖x + y‖ * ‖x - y‖ := by rw [norm_sub_rev, add_comm, mul_comm]
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  rw [perezU_perezT0_eq hb hxy, sqrt_perezA_sq_sub_perezB_sq_eq]
  have hcoeff_bd : (1 / pInf - (1 - ε) / 2) * (‖y‖ ^ 2 - ‖x‖ ^ 2) ≤
      |1 / pInf - (1 - ε) / 2| * (‖x + y‖ * ‖x - y‖) := by
    calc (1 / pInf - (1 - ε) / 2) * (‖y‖ ^ 2 - ‖x‖ ^ 2)
        ≤ |(1 / pInf - (1 - ε) / 2) * (‖y‖ ^ 2 - ‖x‖ ^ 2)| := le_abs_self _
      _ = |1 / pInf - (1 - ε) / 2| * |‖y‖ ^ 2 - ‖x‖ ^ 2| := abs_mul _ _
      _ ≤ |1 / pInf - (1 - ε) / 2| * (‖x + y‖ * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
  have hlin : -(1 - ε) * ((‖y‖ ^ 2 - ‖x‖ ^ 2) / 2 + ‖x - y‖ * ‖x + y‖ / 2) +
        (2 * Cγ / (pMin * pInf) + (‖y‖ ^ 2 - ‖x‖ ^ 2) / pInf) =
      2 * Cγ / (pMin * pInf) - ((1 - ε) / 2) * (‖x + y‖ * ‖x - y‖) +
        (1 / pInf - (1 - ε) / 2) * (‖y‖ ^ 2 - ‖x‖ ^ 2) := by ring
  dsimp [αInf]; nlinarith

private noncomputable def ballCube {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (r : ℝ) (hr : 0 < r) : AxisCube d :=
  ⟨x, 2 * r, by positivity⟩

private lemma norm_sub_le_mem_ballCube {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (hr : 0 < r) (hy : ‖y - x‖ ≤ r) : y ∈ (ballCube x r hr).toSet := by
  intro i; dsimp [ballCube]
  have hi : |(y - x) i| ≤ ‖y - x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) i
  calc |y i - x i| = |(y - x) i| := rfl
    _ ≤ ‖y - x‖ := hi
    _ ≤ r := hy
    _ = 2 * r / 2 := by ring

private lemma ballCube_volume {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (r : ℝ) (hr : 0 < r) : (ballCube x r hr).volume = (2 : ℝ) ^ d * r ^ d := by
  rw [AxisCube.volume_def]; simp [ballCube, mul_pow]

/-- Uniform bound $r^m e^{-\alpha r} \le C$ for $r \ge 0$, $m \ge 0$, and $\alpha > 0$. -/
lemma rpow_mul_exp_neg_le_const {m α : ℝ} (hm : 0 ≤ m) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r → r ^ m * Real.exp (-α * r) ≤ C := by
  obtain ⟨C, hC, hdec⟩ := exp_rpow_mul_exp_neg_sq_le (α := 2 * m) (c := α) (by positivity) hα
  refine ⟨C, hC, fun r hr ↦ ?_⟩
  have h1 := hdec (Real.sqrt r) (Real.sqrt_nonneg r)
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr
  have hrp : Real.sqrt r ^ (2 * m) = r ^ m := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr]; congr 1; ring
  rwa [hsq, hrp] at h1

/-- Lebesgue integrability of $z \mapsto \|z\|^m e^{-\alpha \|z\|}$ on $\mathbb{R}^d$ for $m \ge 0$
and $\alpha > 0$. -/
lemma integrable_rpow_mul_exp_neg_norm (d : ℕ) {m α : ℝ} (hm : 0 ≤ m) (hα : 0 < α) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ m * Real.exp (-α * ‖z‖)) volume := by
  obtain ⟨C₀, hC₀, hdec⟩ := rpow_mul_exp_neg_le_const (m := m + (d : ℝ) + 1) (α := α)
    (by positivity) hα
  let C : ℝ := max 1 C₀
  have hdom_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      (2 * C * (2 : ℝ) ^ ((d : ℝ) + 1)) * (1 + ‖z‖) ^ (-((d : ℝ) + 1))) volume :=
    (integrable_one_add_norm (E := EuclideanSpace ℝ (Fin d)) (μ := volume)
      (r := (d : ℝ) + 1) (by simp)).const_mul _
  refine hdom_int.mono' ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
  · exact ((continuous_norm.measurable.pow_const m).mul
      (Real.continuous_exp.comp
        (continuous_const.mul continuous_norm)).measurable).aestronglyMeasurable
  · have hnn : 0 ≤ ‖z‖ ^ m * Real.exp (-α * ‖z‖) := by positivity
    rw [Real.norm_of_nonneg hnn]
    have h1z : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    have hsum_le : (1 + ‖z‖) ^ ((d : ℝ) + 1) ≤
        (2 : ℝ) ^ ((d : ℝ) + 1) * (1 + ‖z‖ ^ ((d : ℝ) + 1)) := by
      have hbase : 1 + ‖z‖ ≤ 2 * max 1 ‖z‖ := by
        linarith [le_max_left (1 : ℝ) ‖z‖, le_max_right (1 : ℝ) ‖z‖]
      have hp1 := Real.rpow_le_rpow (by linarith) hbase (show 0 ≤ (d : ℝ) + 1 by positivity)
      rw [Real.mul_rpow zero_le_two (by positivity)] at hp1
      have hmax : (max 1 ‖z‖) ^ ((d : ℝ) + 1) ≤ 1 + ‖z‖ ^ ((d : ℝ) + 1) := by
        rcases le_total 1 ‖z‖ with hz1 | hz1
        · rw [max_eq_right hz1]
          linarith [Real.rpow_nonneg (norm_nonneg z) ((d : ℝ) + 1)]
        · rw [max_eq_left hz1, Real.one_rpow]
          linarith [Real.rpow_nonneg (norm_nonneg z) ((d : ℝ) + 1)]
      nlinarith [Real.rpow_pos_of_pos zero_lt_two ((d : ℝ) + 1)]
    have hm0 : ‖z‖ ^ m * Real.exp (-α * ‖z‖) ≤ C := by
      rcases le_total 1 ‖z‖ with hz1 | hz1
      · calc ‖z‖ ^ m * Real.exp (-α * ‖z‖)
            ≤ ‖z‖ ^ (m + (d : ℝ) + 1) * Real.exp (-α * ‖z‖) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le hz1 (by linarith)) (Real.exp_pos _).le
          _ ≤ C₀ := hdec ‖z‖ (norm_nonneg z)
          _ ≤ C := le_max_right _ _
      · calc ‖z‖ ^ m * Real.exp (-α * ‖z‖) ≤ 1 * 1 :=
              mul_le_mul (Real.rpow_le_one (norm_nonneg z) hz1 hm)
                (Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg z]))
                (Real.exp_pos _).le zero_le_one
          _ = 1 := mul_one 1
          _ ≤ C := le_max_left _ _
    have hm1 : ‖z‖ ^ (m + (d : ℝ) + 1) * Real.exp (-α * ‖z‖) ≤ C :=
      (hdec ‖z‖ (norm_nonneg z)).trans (le_max_right _ _)
    have hp_split : ‖z‖ ^ (m + (d : ℝ) + 1) = ‖z‖ ^ m * ‖z‖ ^ ((d : ℝ) + 1) := by
      by_cases hz0 : ‖z‖ = 0
      · simp [hz0, show m + (d : ℝ) + 1 ≠ 0 by positivity, show (d : ℝ) + 1 ≠ 0 by positivity]
      · rw [← Real.rpow_add (lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0))]; congr 1; ring
    have hprod : ‖z‖ ^ m * (1 + ‖z‖) ^ ((d : ℝ) + 1) * Real.exp (-α * ‖z‖) ≤
        2 * C * (2 : ℝ) ^ ((d : ℝ) + 1) := by
      calc ‖z‖ ^ m * (1 + ‖z‖) ^ ((d : ℝ) + 1) * Real.exp (-α * ‖z‖)
          ≤ ‖z‖ ^ m * ((2 : ℝ) ^ ((d : ℝ) + 1) * (1 + ‖z‖ ^ ((d : ℝ) + 1))) *
              Real.exp (-α * ‖z‖) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (by positivity))
              (Real.exp_pos _).le
        _ = (2 : ℝ) ^ ((d : ℝ) + 1) *
              (‖z‖ ^ m * Real.exp (-α * ‖z‖) + ‖z‖ ^ (m + (d : ℝ) + 1) * Real.exp (-α * ‖z‖)) := by
            rw [hp_split]; ring
        _ ≤ (2 : ℝ) ^ ((d : ℝ) + 1) * (C + C) :=
            mul_le_mul_of_nonneg_left (add_le_add hm0 hm1) (by positivity)
        _ = 2 * C * (2 : ℝ) ^ ((d : ℝ) + 1) := by ring
    have hrpow_pos : 0 < (1 + ‖z‖) ^ ((d : ℝ) + 1) := Real.rpow_pos_of_pos (by linarith) _
    rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, le_div_iff₀ hrpow_pos]
    nlinarith

/-- **Dyadic-annulus `lintegral` Hardy–Littlewood maximal bound for kernel $P(x, y)$**
(line 1006, Dalmasso–Scotto 2017 Theorem 3.5): unconditionally for every $x \in \mathbb{R}^d$
and every nonnegative function $h : \mathbb{R}^d \to \mathbb{R}$ (without requiring $h \in L^1$),
$\int_{E_x} P(x, y) h(y)\,dy \le C \, Mh(x)$ in `ℝ≥0∞`. -/
theorem perezKernelP_lintegral_le_maximal {αInf : ℝ} (hα : 0 < αInf) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ y, 0 ≤ h y) →
      (∫⁻ y in {y | 0 < perezB x y}, ENNReal.ofReal (perezKernelP d αInf x y * h y)) ≤
        ENNReal.ofReal C * hardyLittlewoodMaximal h x := by
  obtain ⟨C₁, hC₁, hdec1⟩ := rpow_mul_exp_neg_le_const (m := 2 * (d : ℝ) + 1) (α := αInf)
    (by positivity) hα
  let C : ℝ := (6 : ℝ) ^ d + 2 * ((16 : ℝ) ^ d * C₁)
  refine ⟨C, by positivity, fun x h hh_nn ↦ ?_⟩
  let R : ℝ := max 1 ‖x‖
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge1
  have hx_le_R : ‖x‖ ≤ R := le_max_right _ _
  let S : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦
    match n with
    | 0 => {y | 0 < perezB x y ∧ ‖y - x‖ ≤ 1 / R}
    | k + 1 => {y | 0 < perezB x y ∧ (2 : ℝ) ^ k / R < ‖y - x‖ ∧
        ‖y - x‖ ≤ (2 : ℝ) ^ (k + 1) / R}
  have hS_meas : ∀ n, MeasurableSet (S n) := by
    intro n; cases n with
    | zero =>
        exact (measurableSet_lt measurable_const
          ((continuous_const.inner continuous_id).measurable.const_mul (2 : ℝ))).inter
          (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet
    | succ k =>
        have hB_meas : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | 0 < perezB x y} :=
          measurableSet_lt measurable_const
            ((continuous_const.inner continuous_id).measurable.const_mul (2 : ℝ))
        have hlow_meas :
            MeasurableSet {y : EuclideanSpace ℝ (Fin d) | (2 : ℝ) ^ k / R < ‖y - x‖} :=
          (isOpen_lt
            (continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin d) ↦ (2 : ℝ) ^ k / R))
            (continuous_id.sub continuous_const).norm).measurableSet
        have hhi_meas :
            MeasurableSet {y : EuclideanSpace ℝ (Fin d) | ‖y - x‖ ≤ (2 : ℝ) ^ (k + 1) / R} :=
          (isClosed_le (continuous_id.sub continuous_const).norm
            (continuous_const :
              Continuous (fun _ : EuclideanSpace ℝ (Fin d) ↦ (2 : ℝ) ^ (k + 1) / R))).measurableSet
        exact hB_meas.inter (hlow_meas.inter hhi_meas)
  have hcover : {y | 0 < perezB x y} ⊆ ⋃ n : ℕ, S n := by
    intro y hy
    by_cases h0 : ‖y - x‖ ≤ 1 / R
    · exact Set.mem_iUnion.mpr ⟨0, hy, h0⟩
    · push Not at h0
      have hgt1 : 1 < R * ‖y - x‖ := by rw [div_lt_iff₀ hR_pos] at h0; linarith
      obtain ⟨N, hN⟩ := exists_nat_gt (R * ‖y - x‖)
      have hpow_ex : ∃ n : ℕ, R * ‖y - x‖ ≤ (2 : ℝ) ^ n :=
        ⟨N, hN.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le)⟩
      classical
      let m := Nat.find hpow_ex
      have hm_spec : R * ‖y - x‖ ≤ (2 : ℝ) ^ m := Nat.find_spec hpow_ex
      have hm_ne0 : m ≠ 0 := fun hm0 ↦ by rw [hm0, pow_zero] at hm_spec; linarith
      obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne0
      rw [hk_eq] at hm_spec
      have hk_lt : (2 : ℝ) ^ k < R * ‖y - x‖ := by
        by_contra hle; push Not at hle
        exact Nat.find_min hpow_ex (show k < m by omega) hle
      refine Set.mem_iUnion.mpr ⟨k + 1, hy, ?_, ?_⟩
      · rw [div_lt_iff₀ hR_pos, mul_comm]; exact hk_lt
      · rw [le_div_iff₀ hR_pos, mul_comm]; exact hm_spec
  have hcube_bound : ∀ {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
      {E : Set (EuclideanSpace ℝ (Fin d))} (hE_meas : MeasurableSet E)
      (hE : E ⊆ (ballCube x r hr).toSet)
      (hpt : ∀ y ∈ E, perezKernelP d αInf x y ≤ M),
      (∫⁻ y in E, ENNReal.ofReal (perezKernelP d αInf x y * h y)) ≤
        ENNReal.ofReal (M * ((2 : ℝ) ^ d * r ^ d)) * hardyLittlewoodMaximal h x := by
    intro r M hr hM E hE_meas hE hpt
    let Q := ballCube x r hr
    calc (∫⁻ y in E, ENNReal.ofReal (perezKernelP d αInf x y * h y))
        ≤ ∫⁻ y in E, ENNReal.ofReal (M * h y) :=
          setLIntegral_mono' hE_meas fun y hy ↦ ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (hpt y hy) (hh_nn y))
      _ ≤ ∫⁻ y in Q.toSet, ENNReal.ofReal (M * h y) := lintegral_mono_set hE
      _ = ∫⁻ y in Q.toSet, ENNReal.ofReal M * ENNReal.ofReal |h y| := by
          refine setLIntegral_congr_fun Q.measurableSet_toSet fun y _ ↦ ?_
          rw [abs_of_nonneg (hh_nn y), ENNReal.ofReal_mul hM]
      _ = ENNReal.ofReal M * ∫⁻ y in Q.toSet, ENNReal.ofReal |h y| :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal M * (ENNReal.ofReal Q.volume * cubeAverageENNReal Q
            (fun y ↦ ENNReal.ofReal |h y|)) := by
          rw [cubeAverageENNReal_def, ← mul_assoc (ENNReal.ofReal Q.volume),
            ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr Q.volume_pos).ne' ENNReal.ofReal_ne_top,
            one_mul]
      _ ≤ ENNReal.ofReal M * (ENNReal.ofReal Q.volume * hardyLittlewoodMaximal h x) := by
          rw [hardyLittlewoodMaximal_def, hardyLittlewoodMaximalENNReal_def]
          have havg_le : cubeAverageENNReal Q (fun y ↦ ENNReal.ofReal |h y|) ≤
              ⨆ (Q' : AxisCube d) (_ : x ∈ Q'.toSet),
                cubeAverageENNReal Q' (fun y ↦ ENNReal.ofReal |h y|) :=
            le_iSup₂ (f := fun (Q' : AxisCube d) (_ : x ∈ Q'.toSet) ↦
              cubeAverageENNReal Q' (fun y ↦ ENNReal.ofReal |h y|)) Q Q.center_mem_toSet
          gcongr
      _ = ENNReal.ofReal (M * ((2 : ℝ) ^ d * r ^ d)) * hardyLittlewoodMaximal h x := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hM, ballCube_volume]
  let w : ℕ → ℝ := fun n ↦ match n with
    | 0 => (6 : ℝ) ^ d
    | k + 1 => (16 : ℝ) ^ d * C₁ * (1 / 2 : ℝ) ^ k
  have hw_nn : ∀ n, 0 ≤ w n := fun n ↦ by cases n <;> dsimp [w] <;> positivity
  have hshell : ∀ n, (∫⁻ y in S n, ENNReal.ofReal (perezKernelP d αInf x y * h y)) ≤
      ENNReal.ofReal (w n) * hardyLittlewoodMaximal h x := by
    intro n; cases n with
    | zero =>
        have hr0 : 0 < 1 / R := by positivity
        have hM0 : 0 ≤ (3 : ℝ) ^ d * R ^ d := by positivity
        have hbound0 : (∫⁻ y in S 0, ENNReal.ofReal (perezKernelP d αInf x y * h y)) ≤
            ENNReal.ofReal (((3 : ℝ) ^ d * R ^ d) * ((2 : ℝ) ^ d * (1 / R) ^ d)) *
              hardyLittlewoodMaximal h x := by
          refine hcube_bound hr0 hM0 (hS_meas 0)
            (fun y hy ↦ norm_sub_le_mem_ballCube hr0 hy.2) (fun y hy ↦ ?_)
          have hyx1 : ‖y - x‖ ≤ 1 := hy.2.trans (div_le_one_of_le₀ hR_ge1 hR_pos.le)
          have hadd : ‖x + y‖ ≤ 3 * R := by
            calc ‖x + y‖ = ‖(2 : ℝ) • x + (y - x)‖ := by congr 1; rw [two_smul]; abel
              _ ≤ ‖(2 : ℝ) • x‖ + ‖y - x‖ := norm_add_le _ _
              _ = 2 * ‖x‖ + ‖y - x‖ := by rw [norm_smul, Real.norm_of_nonneg zero_le_two]
              _ ≤ 2 * R + 1 := by linarith
              _ ≤ 3 * R := by linarith
          rw [perezKernelP_def]
          calc ‖x + y‖ ^ d * Real.exp (-αInf * ‖x + y‖ * ‖x - y‖)
              ≤ (3 * R) ^ d * 1 :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hadd d)
                  (Real.exp_le_one_iff.mpr (by
                    have : 0 ≤ αInf * ‖x + y‖ * ‖x - y‖ := by positivity
                    linarith)) (Real.exp_pos _).le (by positivity)
            _ = (3 : ℝ) ^ d * R ^ d := by rw [mul_one, mul_pow]
        have heq0 : ((3 : ℝ) ^ d * R ^ d) * ((2 : ℝ) ^ d * (1 / R) ^ d) = w 0 := by
          dsimp [w]
          calc ((3 : ℝ) ^ d * R ^ d) * ((2 : ℝ) ^ d * (1 / R) ^ d)
              = (3 * 2 : ℝ) ^ d * (R * (1 / R)) ^ d := by rw [mul_pow, mul_pow]; ring
            _ = (6 : ℝ) ^ d := by rw [mul_one_div_cancel hR_pos.ne', one_pow, mul_one]; norm_num
        rwa [heq0] at hbound0
    | succ k =>
        have hrk : 0 < (2 : ℝ) ^ (k + 1) / R := by positivity
        let M : ℝ := (4 * (2 : ℝ) ^ k * R) ^ d * Real.exp (-αInf * (2 : ℝ) ^ k)
        have hMk : 0 ≤ M := by positivity
        have hboundk : (∫⁻ y in S (k + 1), ENNReal.ofReal (perezKernelP d αInf x y * h y)) ≤
            ENNReal.ofReal (M * ((2 : ℝ) ^ d * ((2 : ℝ) ^ (k + 1) / R) ^ d)) *
              hardyLittlewoodMaximal h x := by
          refine hcube_bound hrk hMk (hS_meas (k + 1))
            (fun y hy ↦ norm_sub_le_mem_ballCube hrk hy.2.2) (fun y hy ↦ ?_)
          have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
          have hadd_le : ‖x + y‖ ≤ 4 * (2 : ℝ) ^ k * R := by
            have h1 : 2 * R ≤ 2 * (2 : ℝ) ^ k * R := by nlinarith
            have h2 : (2 : ℝ) ^ (k + 1) / R ≤ 2 * (2 : ℝ) ^ k * R := by
              rw [div_le_iff₀ hR_pos, pow_succ]
              nlinarith [sq_nonneg R]
            calc ‖x + y‖ = ‖(2 : ℝ) • x + (y - x)‖ := by congr 1; rw [two_smul]; abel
              _ ≤ ‖(2 : ℝ) • x‖ + ‖y - x‖ := norm_add_le _ _
              _ = 2 * ‖x‖ + ‖y - x‖ := by rw [norm_smul, Real.norm_of_nonneg zero_le_two]
              _ ≤ 2 * R + (2 : ℝ) ^ (k + 1) / R := by linarith [hy.2.2]
              _ ≤ 4 * (2 : ℝ) ^ k * R := by linarith
          have hR_le_add : R ≤ ‖x + y‖ := by
            have hx_le := norm_le_norm_add_of_perezB_pos hy.1
            by_cases h1 : 1 ≤ ‖x + y‖
            · exact max_le h1 hx_le
            · push Not at h1
              have hsub_le : ‖y - x‖ ≤ ‖x + y‖ := by
                rw [norm_sub_rev]
                have hsq : ‖x - y‖ ^ 2 ≤ ‖x + y‖ ^ 2 := by
                  have := hy.1
                  linarith [perezA_sub_perezB_eq x y, perezA_add_perezB_eq x y]
                nlinarith [norm_nonneg (x - y), norm_nonneg (x + y)]
              have hR1 : R = 1 := max_eq_left (hx_le.trans h1.le)
              have hgt1 : 1 < ‖y - x‖ := by
                calc (1 : ℝ) ≤ (2 : ℝ) ^ k / 1 := by simpa using h2k_ge1
                  _ = (2 : ℝ) ^ k / R := by rw [hR1]
                  _ < ‖y - x‖ := hy.2.1
              linarith
          have hprod_ge : (2 : ℝ) ^ k ≤ ‖x + y‖ * ‖x - y‖ := by
            calc (2 : ℝ) ^ k = R * ((2 : ℝ) ^ k / R) := by field_simp [hR_pos.ne']
              _ ≤ ‖x + y‖ * ‖x - y‖ := by
                  rw [norm_sub_rev]
                  exact mul_le_mul hR_le_add hy.2.1.le (by positivity) (norm_nonneg _)
          rw [perezKernelP_def]
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hadd_le d)
            (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (by positivity)
        have hvol_le : M * ((2 : ℝ) ^ d * ((2 : ℝ) ^ (k + 1) / R) ^ d) ≤ w (k + 1) := by
          have hbase : (4 * (2 : ℝ) ^ k * R) * (2 * ((2 : ℝ) ^ (k + 1) / R)) =
              16 * ((2 : ℝ) ^ k) ^ 2 := by
            rw [pow_succ]; field_simp [hR_pos.ne']; ring
          have hpow_eq :
              (4 * (2 : ℝ) ^ k * R) ^ d * ((2 : ℝ) ^ d * ((2 : ℝ) ^ (k + 1) / R) ^ d) =
                (16 : ℝ) ^ d * ((2 : ℝ) ^ k) ^ (2 * d) := by
            calc (4 * (2 : ℝ) ^ k * R) ^ d * ((2 : ℝ) ^ d * ((2 : ℝ) ^ (k + 1) / R) ^ d)
                = ((4 * (2 : ℝ) ^ k * R) * (2 * ((2 : ℝ) ^ (k + 1) / R))) ^ d := by
                  rw [← mul_pow, ← mul_pow]
              _ = (16 * ((2 : ℝ) ^ k) ^ 2) ^ d := by rw [hbase]
              _ = (16 : ℝ) ^ d * ((2 : ℝ) ^ k) ^ (2 * d) := by rw [mul_pow, ← pow_mul, mul_comm 2 d]
          have hdec := hdec1 ((2 : ℝ) ^ k) (by positivity)
          have hrpow_id : ((2 : ℝ) ^ k) ^ (2 * (d : ℝ) + 1) =
              ((2 : ℝ) ^ k) ^ (2 * d) * (2 : ℝ) ^ k := by
            have hexp_eq : 2 * (d : ℝ) + 1 = (2 * d : ℕ) + (1 : ℝ) := by push_cast; ring
            rw [hexp_eq, Real.rpow_add_one (by positivity), Real.rpow_natCast]
          rw [hrpow_id] at hdec
          have hstep : ((2 : ℝ) ^ k) ^ (2 * d) * Real.exp (-αInf * (2 : ℝ) ^ k) ≤
              C₁ * (1 / 2 : ℝ) ^ k := by
            have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
            calc ((2 : ℝ) ^ k) ^ (2 * d) * Real.exp (-αInf * (2 : ℝ) ^ k)
                = (((2 : ℝ) ^ k) ^ (2 * d) * (2 : ℝ) ^ k * Real.exp (-αInf * (2 : ℝ) ^ k)) *
                    (1 / 2 : ℝ) ^ k := by
                  rw [one_div, inv_pow]; field_simp [h2k_pos.ne']
              _ ≤ C₁ * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_right hdec (by positivity)
          calc M * ((2 : ℝ) ^ d * ((2 : ℝ) ^ (k + 1) / R) ^ d)
              = ((4 * (2 : ℝ) ^ k * R) ^ d * ((2 : ℝ) ^ d * ((2 : ℝ) ^ (k + 1) / R) ^ d)) *
                  Real.exp (-αInf * (2 : ℝ) ^ k) := by dsimp [M]; ring
            _ = (16 : ℝ) ^ d * (((2 : ℝ) ^ k) ^ (2 * d) * Real.exp (-αInf * (2 : ℝ) ^ k)) := by
                  rw [hpow_eq]; ring
            _ ≤ (16 : ℝ) ^ d * (C₁ * (1 / 2 : ℝ) ^ k) :=
                  mul_le_mul_of_nonneg_left hstep (by positivity)
            _ = w (k + 1) := by dsimp [w]; ring
        exact hboundk.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hvol_le) _)
  have hw_sum : Summable w := by
    rw [← summable_nat_add_iff 1]
    exact (summable_geometric_two.mul_left ((16 : ℝ) ^ d * C₁))
  have hw_tsum : ∑' n : ℕ, w n = C := by
    rw [Summable.tsum_eq_zero_add hw_sum]
    have htail : ∑' k : ℕ, w (k + 1) = 2 * ((16 : ℝ) ^ d * C₁) := by
      dsimp [w]
      rw [tsum_mul_left, tsum_geometric_two]; ring
    rw [htail]
  calc (∫⁻ y in {y | 0 < perezB x y}, ENNReal.ofReal (perezKernelP d αInf x y * h y))
      ≤ ∫⁻ y in ⋃ n : ℕ, S n, ENNReal.ofReal (perezKernelP d αInf x y * h y) :=
        lintegral_mono_set hcover
    _ ≤ ∑' n : ℕ, ∫⁻ y in S n, ENNReal.ofReal (perezKernelP d αInf x y * h y) :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (w n) * hardyLittlewoodMaximal h x :=
        tsum_le_tsum hshell
    _ = (∑' n : ℕ, ENNReal.ofReal (w n)) * hardyLittlewoodMaximal h x := ENNReal.tsum_mul_right
    _ = ENNReal.ofReal (∑' n : ℕ, w n) * hardyLittlewoodMaximal h x := by
        rw [ENNReal.ofReal_tsum_of_nonneg hw_nn hw_sum]
    _ = ENNReal.ofReal C * hardyLittlewoodMaximal h x := by rw [hw_tsum]

/-- **Integrability and real-valued maximal bound for kernel $P(x, y)$** whenever
`hardyLittlewoodMaximal h x < ⊤` (e.g., a.e. when $h \in L^{p(\cdot)}(\mathbb{R}^d)$):
$\int_{E_x} P(x, y) h(y)\,dy \le C (Mh(x)).\mathrm{toReal}$. -/
theorem perezKernelP_integral_le_maximal {αInf : ℝ} (hα : 0 < αInf) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ y, 0 ≤ h y) → AEStronglyMeasurable h volume → hardyLittlewoodMaximal h x < ⊤ →
      Integrable (fun y ↦ perezKernelP d αInf x y * h y)
        (volume.restrict {y | 0 < perezB x y}) ∧
      (∫ y in {y | 0 < perezB x y}, perezKernelP d αInf x y * h y) ≤
        C * (hardyLittlewoodMaximal h x).toReal := by
  obtain ⟨C, hC, hlin⟩ := perezKernelP_lintegral_le_maximal (d := d) hα
  refine ⟨C, hC, fun x h hh_nn hh_meas hM_lt ↦ ?_⟩
  have hP_cont : Continuous (fun y ↦ perezKernelP d αInf x y) := by
    unfold perezKernelP
    exact ((continuous_const.add continuous_id).norm.pow d).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_const.add continuous_id).norm).mul
          (continuous_const.sub continuous_id).norm))
  have hP_nn : ∀ y, 0 ≤ perezKernelP d αInf x y := fun y ↦ by rw [perezKernelP_def]; positivity
  have hprod_meas : AEStronglyMeasurable (fun y ↦ perezKernelP d αInf x y * h y)
      (volume.restrict {y | 0 < perezB x y}) :=
    (hP_cont.aestronglyMeasurable.mul hh_meas).restrict
  have hlint_eq : (∫⁻ y in {y | 0 < perezB x y}, ‖perezKernelP d αInf x y * h y‖ₑ) =
      ∫⁻ y in {y | 0 < perezB x y}, ENNReal.ofReal (perezKernelP d αInf x y * h y) := by
    refine lintegral_congr fun y ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (hP_nn y) (hh_nn y))]
  have hlint_le := hlin x h hh_nn
  have hfin : HasFiniteIntegral (fun y ↦ perezKernelP d αInf x y * h y)
      (volume.restrict {y | 0 < perezB x y}) := by
    rw [hasFiniteIntegral_iff_eNorm, hlint_eq]
    exact hlint_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM_lt)
  have hint : Integrable (fun y ↦ perezKernelP d αInf x y * h y)
      (volume.restrict {y | 0 < perezB x y}) := ⟨hprod_meas, hfin⟩
  refine ⟨hint, ?_⟩
  have heq_of : ENNReal.ofReal (∫ y in {y | 0 < perezB x y}, perezKernelP d αInf x y * h y) =
      ∫⁻ y in {y | 0 < perezB x y}, ENNReal.ofReal (perezKernelP d αInf x y * h y) :=
    ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun y ↦ mul_nonneg (hP_nn y) (hh_nn y))
  have hle_of : ENNReal.ofReal (∫ y in {y | 0 < perezB x y}, perezKernelP d αInf x y * h y) ≤
      ENNReal.ofReal (C * (hardyLittlewoodMaximal h x).toReal) := by
    rw [heq_of, ENNReal.ofReal_mul hC.le, ENNReal.ofReal_toReal hM_lt.ne]
    exact hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le ENNReal.toReal_nonneg)).mp hle_of

end PerezKernelP

end Papers.arxiv_2208_11864
