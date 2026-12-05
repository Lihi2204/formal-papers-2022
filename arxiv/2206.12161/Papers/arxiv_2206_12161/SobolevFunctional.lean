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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.HolderNorm

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fractional Sobolev Variance Functional, Dyadic Piecewise Linear Interpolation, and Continuity

This module formalizes the deterministic functional-analytic ingredients of Boedihardjo–Geng
(arXiv:2206.12161):

1. **Dyadic piecewise linear interpolation** (`dyadicPLI`) and the Hölder convergence estimate
   `‖x^(m) - x‖_β ≤ 4 (2^(-m))^(γ - β) ‖x‖_γ` for `0 ≤ β < γ ≤ 1` (Lemma `lem:PLIHolder`).
2. **Fractional Sobolev variance functionals** `sobolevVarFunctional H φ x` (`I(x)`) and
   `sobolevTriFunctional H φ x` (`J(x)`), together with the uniform reduction bound
   `sup_{x} |I(x) - H(1 - 2H) J(x)| < ∞` (Lemma `lem:RedJ`).
3. **Hölder continuity of `J`** (Lemma `lem:CtyEstJ`): for `0 < δ < 2H - 1/2`,
   `max((1 + δ - 3H) / α, 0) < σ < 1`, `(1 - 2H) / (2α) < β < 1`, there exists `C > 0`
   such that
   `|J(u) - J(v)| ≤ C (‖u - v‖_{H-δ}^2 + ‖u - v‖_{H-δ} ‖v‖_α^σ + ‖u - v‖_{H-δ}^β ‖v‖_α^(2β))`
   whenever `‖u - v‖_{H-δ} ≤ 1`.
4. **Weibull exponent optimization** (Section 3.3, equations `\label{eq:TailIntegralSub}` and
   `\label{eq:S3Pf}`): the elementary calculus optimization of
   `f(r) = C₂ λ^2 / r + C₄ r^(2α / (1 - 2H))` and the equivalence
   `α > H + 1/2 ↔ 4α / (1 + 2α - 2H) > 1 + 2H`.

## Main declarations

* `holderSeminorm01`, `HasFiniteHolder01`: the `γ`-Hölder seminorm on `[0, 1]`.
* `dyadicPLI`, `dyadicPLI_holder_sub_bound`: dyadic piecewise linear interpolation and Lemma
  `lem:PLIHolder`.
* `sobolevVarFunctional`, `sobolevTriFunctional`, `sobolevVarFunctional_sub_tri_bound`:
  the functionals `I(x)` and `J(x)` and Lemma `lem:RedJ`.
* `sobolevTriFunctional_continuity_est`: Lemma `lem:CtyEstJ`.
* `weibull_exponent_iff`, `weibull_tail_optimization`: Step 3 optimization lemmas.

## Source correspondence

Corresponds to `main.tex`:
* `\label{lem:PLIHolder}`, `\label{eq:PLIHolder}`: `dyadicPLI`, `dyadicPLI_holder_sub_bound`.
* `\label{lem:RedJ}`, `\label{eq:JFunction}`, `\label{eq:J+B}`:
  `sobolevVarFunctional`, `sobolevTriFunctional`, `sobolevVarFunctional_sub_tri_bound`.
* `\label{lem:CtyEstJ}`, `\label{eq:DGBCons}`, `\label{eq:CtyEstJ}`:
  `sobolevTriFunctional_continuity_est`.
* Section `\label{subsec:Step3}`, `\label{eq:TailIntegralSub}`, `\label{eq:S3Pf}`:
  `weibull_exponent_iff`, `weibull_tail_optimization`.

-/

@[expose] public section

open Filter MeasureTheory Set Real
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2206_12161

/-! ### Hölder seminorm on `[0, 1]` and dyadic piecewise linear interpolation -/

section HolderAndPLI

/-- The `γ`-Hölder seminorm on `[0, 1]`:
`‖x‖_γ = sup { |x t - x s| / |t - s|^γ | s, t ∈ [0, 1], s ≠ t }`. -/
noncomputable def holderSeminorm01 (γ : ℝ) (x : ℝ → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
    s ≠ t ∧ r = |x t - x s| / |t - s| ^ γ}

/-- Definitional unfolding of `holderSeminorm01`. -/
lemma holderSeminorm01_def (γ : ℝ) (x : ℝ → ℝ) :
    holderSeminorm01 γ x =
      sSup {r : ℝ | ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
        s ≠ t ∧ r = |x t - x s| / |t - s| ^ γ} :=
  rfl

/-- Predicate that a path `x : ℝ → ℝ` has finite `γ`-Hölder seminorm on `[0, 1]`. -/
def HasFiniteHolder01 (γ : ℝ) (x : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    |x t - x s| ≤ C * |t - s| ^ γ

/-- Equivalence characterization of `HasFiniteHolder01`. -/
@[simp, grind =]
lemma hasFiniteHolder01_iff {γ : ℝ} {x : ℝ → ℝ} :
    HasFiniteHolder01 γ x ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        |x t - x s| ≤ C * |t - s| ^ γ :=
  Iff.rfl

/-- Nonnegativity of `holderSeminorm01`. -/
theorem holderSeminorm01_nonneg (γ : ℝ) (x : ℝ → ℝ) : 0 ≤ holderSeminorm01 γ x := by
  rw [holderSeminorm01_def]
  apply Real.sSup_nonneg
  rintro r ⟨s, _, t, _, _, rfl⟩
  exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)

/-- `holderSeminorm01 γ x ≤ C` whenever `|x t - x s| ≤ C * |t - s|^γ` on `[0, 1]`. -/
theorem holderSeminorm01_le {γ C : ℝ} {x : ℝ → ℝ}
    (hx : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |x t - x s| ≤ C * |t - s| ^ γ) :
    holderSeminorm01 γ x ≤ C := by
  rw [holderSeminorm01_def]
  refine csSup_le ?_ ?_
  · exact ⟨|x 1 - x 0| / |(1 : ℝ) - 0| ^ γ, 0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩,
      zero_ne_one, rfl⟩
  · rintro r ⟨s, hs, t, ht, hne, rfl⟩
    have hpos : 0 < |t - s| ^ γ :=
      Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne.symm)) γ
    exact (div_le_iff₀ hpos).mpr (hx s hs t ht)

/-- Pointwise increment bound from `HasFiniteHolder01`:
`|x t - x s| ≤ holderSeminorm01 γ x * |t - s|^γ` for `s, t ∈ [0, 1]`. -/
theorem HasFiniteHolder01.abs_sub_le {γ : ℝ} {x : ℝ → ℝ}
    (hx : HasFiniteHolder01 γ x) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    |x t - x s| ≤ holderSeminorm01 γ x * |t - s| ^ γ := by
  rcases eq_or_ne s t with rfl | hne
  · simp only [sub_self, abs_zero]
    exact mul_nonneg (holderSeminorm01_nonneg γ x) (Real.rpow_nonneg le_rfl γ)
  · obtain ⟨C, hC, hCx⟩ := hx
    have hbdd : BddAbove {r : ℝ | ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
        s ≠ t ∧ r = |x t - x s| / |t - s| ^ γ} := by
      refine ⟨C, ?_⟩
      rintro r ⟨a, ha, b, hb, hab, rfl⟩
      have hpos : 0 < |b - a| ^ γ :=
        Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hab.symm)) γ
      exact (div_le_iff₀ hpos).mpr (hCx a ha b hb)
    have hpos : 0 < |t - s| ^ γ :=
      Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne.symm)) γ
    have hmem : |x t - x s| / |t - s| ^ γ ∈
        {r : ℝ | ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
          s ≠ t ∧ r = |x t - x s| / |t - s| ^ γ} :=
      ⟨s, hs, t, ht, hne, rfl⟩
    exact (div_le_iff₀ hpos).mp (le_csSup hbdd hmem)

/-- Scaling of `holderSeminorm01`: `‖c • x‖_γ = |c| * ‖x‖_γ`. -/
theorem holderSeminorm01_const_mul {γ : ℝ} (c : ℝ) {x : ℝ → ℝ}
    (hx : HasFiniteHolder01 γ x) :
    holderSeminorm01 γ (fun t ↦ c * x t) = |c| * holderSeminorm01 γ x := by
  have hcx : HasFiniteHolder01 γ (fun t ↦ c * x t) := by
    obtain ⟨C, hC, hCx⟩ := hx
    refine ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, fun s hs t ht ↦ ?_⟩
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hCx s hs t ht) (abs_nonneg c)
  apply le_antisymm
  · refine holderSeminorm01_le fun s hs t ht ↦ ?_
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hx.abs_sub_le hs ht) (abs_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp [holderSeminorm01_nonneg]
    · have hinv : holderSeminorm01 γ x ≤ |c|⁻¹ * holderSeminorm01 γ (fun t ↦ c * x t) := by
        refine holderSeminorm01_le fun s hs t ht ↦ ?_
        have h1 := hcx.abs_sub_le hs ht
        rw [← mul_sub, abs_mul] at h1
        have hpos : 0 < |c| := abs_pos.mpr hc
        calc |x t - x s| = |c|⁻¹ * (|c| * |x t - x s|) := by field_simp [hpos.ne']
          _ ≤ |c|⁻¹ * (holderSeminorm01 γ (fun t ↦ c * x t) * |t - s| ^ γ) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos.le)
          _ = |c|⁻¹ * holderSeminorm01 γ (fun t ↦ c * x t) * |t - s| ^ γ := by ring
      have hpos : 0 < |c| := abs_pos.mpr hc
      calc |c| * holderSeminorm01 γ x
          ≤ |c| * (|c|⁻¹ * holderSeminorm01 γ (fun t ↦ c * x t)) :=
              mul_le_mul_of_nonneg_left hinv hpos.le
        _ = holderSeminorm01 γ (fun t ↦ c * x t) := by field_simp [hpos.ne']

/-- Any `γ`-Hölder function on `[0, 1]` with `γ > 1` is constant on `[0, 1]`. -/
theorem HasFiniteHolder01.const_of_one_lt {γ : ℝ} (hγ : 1 < γ) {x : ℝ → ℝ}
    (hx : HasFiniteHolder01 γ x) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    x t = x s := by
  obtain ⟨C, hC, hCx⟩ := hx
  have hzero : ∀ n : ℕ, 0 < n → |x t - x s| ≤ C * |t - s| ^ γ * (n : ℝ) ^ (1 - γ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let p : ℕ → ℝ := fun k ↦ s + (k : ℝ) / (n : ℝ) * (t - s)
    have hp_mem : ∀ k ≤ n, p k ∈ Icc (0 : ℝ) 1 := fun k hk ↦ by
      have hk_le : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk)
      have hk_nn : 0 ≤ (k : ℝ) / (n : ℝ) := by positivity
      dsimp only [p]
      constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2]
    have htele : x t - x s = ∑ k ∈ Finset.range n, (x (p (k + 1)) - x (p k)) := by
      have h := Finset.sum_range_sub (fun k ↦ x (p k)) n
      rw [h]
      have hp0 : p 0 = s := by simp [p]
      have hpn : p n = t := by simp [p, div_self hn_pos.ne']
      rw [hp0, hpn]
    rw [htele]
    calc |∑ k ∈ Finset.range n, (x (p (k + 1)) - x (p k))|
        ≤ ∑ k ∈ Finset.range n, |x (p (k + 1)) - x (p k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range n, C * (|t - s| / (n : ℝ)) ^ γ := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_lt : k < n := Finset.mem_range.mp hk
            have hstep := hCx (p k) (hp_mem k hk_lt.le) (p (k + 1)) (hp_mem (k + 1) hk_lt)
            have hdiff : |p (k + 1) - p k| = |t - s| / (n : ℝ) := by
              have : p (k + 1) - p k = (t - s) / (n : ℝ) := by
                dsimp only [p]; push_cast; field_simp [hn_pos.ne']; ring
              rw [this, abs_div, abs_of_pos hn_pos]
            rwa [hdiff] at hstep
      _ = (n : ℝ) * (C * (|t - s| / (n : ℝ)) ^ γ) := by simp
      _ = C * |t - s| ^ γ * (n : ℝ) ^ (1 - γ) := by
            rw [Real.div_rpow (abs_nonneg _) hn_pos.le]
            have hn_eq : (n : ℝ) / (n : ℝ) ^ γ = (n : ℝ) ^ (1 - γ) := by
              rw [Real.rpow_sub hn_pos, Real.rpow_one]
            calc (n : ℝ) * (C * (|t - s| ^ γ / (n : ℝ) ^ γ))
                = C * |t - s| ^ γ * ((n : ℝ) / (n : ℝ) ^ γ) := by ring
              _ = C * |t - s| ^ γ * (n : ℝ) ^ (1 - γ) := by rw [hn_eq]
  have hlim : Tendsto (fun n : ℕ ↦ C * |t - s| ^ γ * (n : ℝ) ^ (1 - γ)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - γ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < -(1 - γ))).comp tendsto_natCast_atTop_atTop
        |>.congr (fun n ↦ by simp)
    simpa using hpow.const_mul (C * |t - s| ^ γ)
  have hle0 : |x t - x s| ≤ 0 :=
    ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, fun n hn ↦ hzero n hn⟩)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

/-- The `m`-th dyadic piecewise linear interpolation `x^(m)` on `[0, 1]`, agreeing with `x` at all
dyadic points `k / 2^m` (`k = 0, …, 2^m`) and affine on each sub-interval
`[k / 2^m, (k + 1) / 2^m]`. For `t ≤ 0` it returns `x 0`, and for `t ≥ 1` it returns `x 1`. -/
noncomputable def dyadicPLI (m : ℕ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then x 0
  else if 1 ≤ t then x 1
  else
    let k : ℕ := ⌊t * (2 : ℝ) ^ m⌋₊
    let h : ℝ := (2 : ℝ) ^ (-(m : ℝ))
    let t0 : ℝ := (k : ℝ) * h
    let t1 : ℝ := ((k + 1 : ℕ) : ℝ) * h
    x t0 + (t - t0) / h * (x t1 - x t0)

/-- Value of `dyadicPLI m x` at `0`. -/
@[simp] theorem dyadicPLI_zero (m : ℕ) (x : ℝ → ℝ) : dyadicPLI m x 0 = x 0 := by
  simp [dyadicPLI]

/-- Value of `dyadicPLI m x` at `1`. -/
@[simp] theorem dyadicPLI_one (m : ℕ) (x : ℝ → ℝ) : dyadicPLI m x 1 = x 1 := by
  simp [dyadicPLI]

/-- Value of `dyadicPLI m x` on a dyadic sub-interval `[k * 2^(-m), (k + 1) * 2^(-m)]`
with `k < 2^m`. -/
theorem dyadicPLI_eq_linear_on {m k : ℕ} (hk : k < 2 ^ m) (x : ℝ → ℝ) {t : ℝ}
    (ht0 : (k : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) ≤ t)
    (ht1 : t ≤ ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) :
    dyadicPLI m x t =
      x ((k : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) +
        (t - (k : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) / (2 : ℝ) ^ (-(m : ℝ)) *
          (x (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) -
            x ((k : ℝ) * (2 : ℝ) ^ (-(m : ℝ)))) := by
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hh_pos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have hh_inv : (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ m = 1 := by
    rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_mul_cancel₀ h2m_pos.ne']
  rcases ht0.eq_or_lt with rfl | ht0_lt
  · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp [dyadicPLI]
    · have ht_pos : 0 < (k : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) := by positivity
      have ht_lt1 : (k : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) < 1 := by
        have hk' : (k : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast hk
        calc (k : ℝ) * (2 : ℝ) ^ (-(m : ℝ))
            < (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ)) := mul_lt_mul_of_pos_right hk' hh_pos
          _ = 1 := by rw [mul_comm, hh_inv]
      unfold dyadicPLI
      rw [ite_eq_right (not_le.mpr ht_pos), ite_eq_right (not_le.mpr ht_lt1)]
      have hmul : (k : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ m = (k : ℝ) := by
        rw [mul_assoc, hh_inv, mul_one]
      have hfl : ⌊(k : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ m⌋₊ = k := by
        rw [hmul, Nat.floor_natCast]
      dsimp only
      rw [hfl, sub_self, zero_div, zero_mul, add_zero]
  · rcases ht1.eq_or_lt with rfl | ht1_lt
    · by_cases hk1 : k + 1 = 2 ^ m
      · have h1 : ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) = 1 := by
          rw [hk1]; push_cast; rw [mul_comm, hh_inv]
        rw [h1, dyadicPLI_one]
        have hdiff : (1 - (k : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) / (2 : ℝ) ^ (-(m : ℝ)) = 1 := by
          rw [div_eq_iff hh_pos.ne', one_mul]
          have : (k : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) + (2 : ℝ) ^ (-(m : ℝ)) =
              ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) := by push_cast; ring
          linarith
        rw [hdiff, one_mul, add_sub_cancel]
      · have hk1_lt : k + 1 < 2 ^ m := lt_of_le_of_ne hk hk1
        have ht_pos : 0 < ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) := by positivity
        have ht_lt1 : ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) < 1 := by
          have hk' : ((k + 1 : ℕ) : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast hk1_lt
          calc ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ))
              < (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ)) := mul_lt_mul_of_pos_right hk' hh_pos
            _ = 1 := by rw [mul_comm, hh_inv]
        unfold dyadicPLI
        rw [ite_eq_right (not_le.mpr ht_pos), ite_eq_right (not_le.mpr ht_lt1)]
        have hmul :
            ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ m = ((k + 1 : ℕ) : ℝ) := by
          rw [mul_assoc, hh_inv, mul_one]
        have hfl : ⌊((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ m⌋₊ = k + 1 := by
          rw [hmul, Nat.floor_natCast]
        have hdiff : (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) -
            (k : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) / (2 : ℝ) ^ (-(m : ℝ)) = 1 := by
          rw [div_eq_iff hh_pos.ne']; push_cast; ring
        dsimp only
        rw [hfl, sub_self, zero_div, zero_mul, add_zero, hdiff, one_mul, add_sub_cancel]
    · have ht_pos : 0 < t := lt_of_le_of_lt (by positivity) ht0_lt
      have ht_lt1 : t < 1 := by
        have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hk
        calc t < ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) := ht1_lt
          _ ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ)) := mul_le_mul_of_nonneg_right hk1_le hh_pos.le
          _ = 1 := by rw [mul_comm, hh_inv]
      unfold dyadicPLI
      rw [ite_eq_right (not_le.mpr ht_pos), ite_eq_right (not_le.mpr ht_lt1)]
      have hge : (k : ℝ) ≤ t * (2 : ℝ) ^ m := by
        calc (k : ℝ) = (k : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ m := by
              rw [mul_assoc, hh_inv, mul_one]
          _ ≤ t * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_right ht0_lt.le h2m_pos.le
      have hlt : t * (2 : ℝ) ^ m < (k : ℝ) + 1 := by
        calc t * (2 : ℝ) ^ m
            < ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ m :=
              mul_lt_mul_of_pos_right ht1_lt h2m_pos
          _ = (k : ℝ) + 1 := by rw [mul_assoc, hh_inv, mul_one]; push_cast; ring
      have hfl : ⌊t * (2 : ℝ) ^ m⌋₊ = k := (Nat.floor_eq_iff (by positivity)).mpr ⟨hge, hlt⟩
      dsimp only
      rw [hfl]

/-- Agreement of `dyadicPLI m x` with `x` at all dyadic grid points `k * 2^(-m)` (`k ≤ 2^m`). -/
theorem dyadicPLI_dyadic_pt {m k : ℕ} (hk : k ≤ 2 ^ m) (x : ℝ → ℝ) :
    dyadicPLI m x ((k : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) = x ((k : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) := by
  rcases hk.eq_or_lt with rfl | hlt
  · have h1 : ((2 ^ m : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) = 1 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_neg two_pos.le, Real.rpow_natCast,
        mul_inv_cancel₀ (by positivity)]
    rw [h1, dyadicPLI_one]
  · have h := dyadicPLI_eq_linear_on hlt x le_rfl (by
      have hh : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℝ)) := Real.rpow_pos_of_pos two_pos _
      push_cast; nlinarith)
    rw [sub_self, zero_div, zero_mul, add_zero] at h
    exact h

private lemma dyadic_subinterval_exists (m : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ k : ℕ, k < 2 ^ m ∧
      (k : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) ≤ t ∧
      t ≤ ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) := by
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hh_pos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have hh_inv : (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ m = 1 := by
    rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_mul_cancel₀ h2m_pos.ne']
  rcases ht.2.eq_or_lt with rfl | ht1
  · refine ⟨2 ^ m - 1, Nat.sub_lt (by positivity) one_pos, ?_, ?_⟩
    · have hle : ((2 ^ m - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
        exact_mod_cast Nat.sub_le (2 ^ m) 1
      calc ((2 ^ m - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ))
          ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ)) := mul_le_mul_of_nonneg_right hle hh_pos.le
        _ = 1 := by rw [mul_comm, hh_inv]
    · have heq : 2 ^ m - 1 + 1 = 2 ^ m := Nat.sub_add_cancel (Nat.one_le_two_pow)
      rw [heq]; push_cast; rw [mul_comm, hh_inv]
  · set k : ℕ := ⌊t * (2 : ℝ) ^ m⌋₊
    have hk_lt : k < 2 ^ m := by
      refine (Nat.floor_lt (mul_nonneg ht.1 h2m_pos.le)).mpr ?_
      exact_mod_cast (mul_lt_of_lt_one_left h2m_pos ht1)
    refine ⟨k, hk_lt, ?_, ?_⟩
    · have hfl := Nat.floor_le (mul_nonneg ht.1 h2m_pos.le)
      calc (k : ℝ) * (2 : ℝ) ^ (-(m : ℝ))
          ≤ (t * (2 : ℝ) ^ m) * (2 : ℝ) ^ (-(m : ℝ)) := mul_le_mul_of_nonneg_right hfl hh_pos.le
        _ = t * ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ m) := by ring
        _ = t := by rw [hh_inv, mul_one]
    · have hfl := (Nat.lt_floor_add_one (t * (2 : ℝ) ^ m)).le
      calc t = t * ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ m) := by rw [hh_inv, mul_one]
        _ = (t * (2 : ℝ) ^ m) * (2 : ℝ) ^ (-(m : ℝ)) := by ring
        _ ≤ ((k : ℝ) + 1) * (2 : ℝ) ^ (-(m : ℝ)) := mul_le_mul_of_nonneg_right hfl hh_pos.le
        _ = ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) := by push_cast; rfl

private lemma dyadic_linear_piece_bound {β : ℝ} (γ : ℝ) {h δ Δ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hh : 0 < h) (hδ0 : 0 ≤ δ) (hδh : δ ≤ h) (hδΔ : δ ≤ Δ) :
    δ / h * h ^ γ ≤ h ^ (γ - β) * Δ ^ β := by
  rcases hδ0.eq_or_lt with rfl | hδ_pos
  · simp only [zero_div, zero_mul]
    exact mul_nonneg (Real.rpow_nonneg hh.le _) (Real.rpow_nonneg hδΔ _)
  have hratio_le1 : δ / h ≤ 1 := (div_le_one hh).mpr hδh
  have hratio_pow : δ / h ≤ (δ / h) ^ β := by
    have h1 := Real.rpow_le_rpow_of_exponent_ge (div_pos hδ_pos hh) hratio_le1 hβ1
    rwa [Real.rpow_one] at h1
  have hstep : (δ / h) ^ β * h ^ γ = δ ^ β * h ^ (γ - β) := by
    rw [Real.div_rpow hδ_pos.le hh.le, div_mul_eq_mul_div, mul_div_assoc, Real.rpow_sub hh]
  calc δ / h * h ^ γ
      ≤ (δ / h) ^ β * h ^ γ := mul_le_mul_of_nonneg_right hratio_pow (Real.rpow_nonneg hh.le γ)
    _ = δ ^ β * h ^ (γ - β) := hstep
    _ ≤ Δ ^ β * h ^ (γ - β) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hδ_pos.le hδΔ hβ0)
          (Real.rpow_nonneg hh.le (γ - β))
    _ = h ^ (γ - β) * Δ ^ β := mul_comm _ _

/-- **Lemma (`lem:PLIHolder`)**: for any `γ`-Hölder path `x` on `[0, 1]`, any `m : ℕ`, and any
`0 ≤ β < γ`, the `m`-th dyadic piecewise linear interpolation `x^(m)` satisfies
`‖x^(m) - x‖_β ≤ 4 * (2^(-m))^(γ - β) * ‖x‖_γ`. -/
theorem dyadicPLI_holder_sub_bound {γ β : ℝ} (hβ0 : 0 ≤ β) (hβγ : β < γ) (m : ℕ)
    {x : ℝ → ℝ} (hx : HasFiniteHolder01 γ x) :
    holderSeminorm01 β (fun t ↦ dyadicPLI m x t - x t) ≤
      4 * ((2 : ℝ) ^ (-(m : ℝ))) ^ (γ - β) * holderSeminorm01 γ x := by
  have hh_pos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℝ)) := Real.rpow_pos_of_pos two_pos _
  set h : ℝ := (2 : ℝ) ^ (-(m : ℝ))
  set M : ℝ := holderSeminorm01 γ x
  have hM0 : 0 ≤ M := holderSeminorm01_nonneg γ x
  by_cases hγ1 : 1 < γ
  · have hconst : ∀ t ∈ Icc (0 : ℝ) 1, x t = x 0 := fun t ht ↦
      hx.const_of_one_lt hγ1 ⟨le_rfl, zero_le_one⟩ ht
    have hpli_eq : ∀ t ∈ Icc (0 : ℝ) 1, dyadicPLI m x t = x t := fun t ht ↦ by
      obtain ⟨k, hk_lt, hk0, hk1⟩ := dyadic_subinterval_exists m ht
      rw [dyadicPLI_eq_linear_on hk_lt x hk0 hk1]
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hh_inv : h * (2 : ℝ) ^ m = 1 := by
        dsimp only [h]
        rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_mul_cancel₀ h2m_pos.ne']
      have hpt_mem : ∀ j : ℕ, j ≤ 2 ^ m → (j : ℝ) * h ∈ Icc (0 : ℝ) 1 := fun j hj ↦ by
        refine ⟨by positivity, ?_⟩
        have hj' : (j : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hj
        calc (j : ℝ) * h ≤ (2 : ℝ) ^ m * h := mul_le_mul_of_nonneg_right hj' hh_pos.le
          _ = 1 := by rw [mul_comm, hh_inv]
      rw [hconst _ (hpt_mem k hk_lt.le), hconst _ (hpt_mem (k + 1) hk_lt), hconst t ht]
      ring
    refine holderSeminorm01_le fun s hs t ht ↦ ?_
    rw [hpli_eq s hs, hpli_eq t ht, sub_self, sub_self, sub_self, abs_zero]
    positivity
  have hβ1 : β ≤ 1 := by linarith
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hh_inv : h * (2 : ℝ) ^ m = 1 := by
    dsimp only [h]; rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_mul_cancel₀ h2m_pos.ne']
  have hpt_mem : ∀ k : ℕ, k ≤ 2 ^ m → (k : ℝ) * h ∈ Icc (0 : ℝ) 1 := fun k hk ↦ by
    refine ⟨by positivity, ?_⟩
    have hk' : (k : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hk
    calc (k : ℝ) * h ≤ (2 : ℝ) ^ m * h := mul_le_mul_of_nonneg_right hk' hh_pos.le
      _ = 1 := by rw [mul_comm, hh_inv]
  refine holderSeminorm01_le fun s hs t ht ↦ ?_
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm (dyadicPLI m x t - x t), abs_sub_comm t s]
    exact this t ht s hs (le_of_not_ge hst)
  rcases hst.eq_or_lt with rfl | hst_lt
  · simp only [sub_self, abs_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
  rw [abs_of_pos (sub_pos.mpr hst_lt)]
  obtain ⟨ks, hks_lt, hks0, hks1⟩ := dyadic_subinterval_exists m hs
  obtain ⟨kt, hkt_lt, hkt0, hkt1⟩ := dyadic_subinterval_exists m ht
  have hs_lin := dyadicPLI_eq_linear_on hks_lt x hks0 hks1
  have ht_lin := dyadicPLI_eq_linear_on hkt_lt x hkt0 hkt1
  have hts_pos : 0 < t - s := sub_pos.mpr hst_lt
  by_cases hsame : ks = kt
  · subst hsame
    have hts_le_h : t - s ≤ h := by
      have : ((ks + 1 : ℕ) : ℝ) * h - (ks : ℝ) * h = h := by push_cast; ring
      linarith
    have hxm_diff : |dyadicPLI m x t - dyadicPLI m x s| ≤ h ^ (γ - β) * M * (t - s) ^ β := by
      have hdiff_eq : dyadicPLI m x t - dyadicPLI m x s =
          (t - s) / h * (x (((ks + 1 : ℕ) : ℝ) * h) - x ((ks : ℝ) * h)) := by
        rw [ht_lin, hs_lin]; ring
      rw [hdiff_eq, abs_mul, abs_of_pos (div_pos hts_pos hh_pos)]
      have hinc : |x (((ks + 1 : ℕ) : ℝ) * h) - x ((ks : ℝ) * h)| ≤ M * h ^ γ := by
        have hsub := hx.abs_sub_le (hpt_mem ks hks_lt.le) (hpt_mem (ks + 1) hks_lt)
        have hd : |((ks + 1 : ℕ) : ℝ) * h - (ks : ℝ) * h| = h := by
          rw [show ((ks + 1 : ℕ) : ℝ) * h - (ks : ℝ) * h = h by push_cast; ring, abs_of_pos hh_pos]
        rwa [hd] at hsub
      have hpiece := dyadic_linear_piece_bound γ hβ0 hβ1 hh_pos hts_pos.le hts_le_h le_rfl
      calc (t - s) / h * |x (((ks + 1 : ℕ) : ℝ) * h) - x ((ks : ℝ) * h)|
          ≤ (t - s) / h * (M * h ^ γ) := mul_le_mul_of_nonneg_left hinc (by positivity)
        _ = M * ((t - s) / h * h ^ γ) := by ring
        _ ≤ M * (h ^ (γ - β) * (t - s) ^ β) := mul_le_mul_of_nonneg_left hpiece hM0
        _ = h ^ (γ - β) * M * (t - s) ^ β := by ring
    have hx_diff : |x t - x s| ≤ h ^ (γ - β) * M * (t - s) ^ β := by
      have hsub := hx.abs_sub_le hs ht
      rw [abs_of_pos hts_pos] at hsub
      have hts_pow : (t - s) ^ γ = (t - s) ^ (γ - β) * (t - s) ^ β := by
        rw [← Real.rpow_add hts_pos]; congr 1; ring
      have hle : (t - s) ^ (γ - β) ≤ h ^ (γ - β) :=
        Real.rpow_le_rpow hts_pos.le hts_le_h (by linarith)
      calc |x t - x s| ≤ M * (t - s) ^ γ := hsub
        _ = M * ((t - s) ^ (γ - β) * (t - s) ^ β) := by rw [hts_pow]
        _ ≤ M * (h ^ (γ - β) * (t - s) ^ β) := by gcongr
        _ = h ^ (γ - β) * M * (t - s) ^ β := by ring
    have htri : |(dyadicPLI m x t - x t) - (dyadicPLI m x s - x s)| ≤
        |dyadicPLI m x t - dyadicPLI m x s| + |x t - x s| := by
      rw [show (dyadicPLI m x t - x t) - (dyadicPLI m x s - x s) =
        (dyadicPLI m x t - dyadicPLI m x s) - (x t - x s) by ring]
      exact abs_sub _ _
    linarith [mul_nonneg (mul_nonneg (Real.rpow_nonneg hh_pos.le (γ - β)) hM0)
      (Real.rpow_nonneg hts_pos.le β)]
  · have hks_lt_kt : ks < kt := by
      by_contra hge
      push Not at hge
      have hlt : kt < ks := lt_of_le_of_ne hge (Ne.symm hsame)
      have hk1 : ((kt + 1 : ℕ) : ℝ) ≤ (ks : ℝ) := by exact_mod_cast hlt
      have hle : t ≤ s := by
        calc t ≤ ((kt + 1 : ℕ) : ℝ) * h := hkt1
          _ ≤ (ks : ℝ) * h := mul_le_mul_of_nonneg_right hk1 hh_pos.le
          _ ≤ s := hks0
      linarith
    have hks1_le_kt : ((ks + 1 : ℕ) : ℝ) * h ≤ (kt : ℝ) * h := by
      have : ((ks + 1 : ℕ) : ℝ) ≤ (kt : ℝ) := by exact_mod_cast hks_lt_kt
      exact mul_le_mul_of_nonneg_right this hh_pos.le
    set tk : ℝ := ((ks + 1 : ℕ) : ℝ) * h
    set tl : ℝ := (kt : ℝ) * h
    have htk_mem : tk ∈ Icc (0 : ℝ) 1 := hpt_mem (ks + 1) hks_lt
    have htl_mem : tl ∈ Icc (0 : ℝ) 1 := hpt_mem kt hkt_lt.le
    have hs_tk : tk - s ≤ t - s := by linarith
    have hs_tk_nn : 0 ≤ tk - s := sub_nonneg.mpr hks1
    have hs_tk_h : tk - s ≤ h := by
      have : tk - (ks : ℝ) * h = h := by dsimp only [tk]; push_cast; ring
      linarith
    have htl_t : t - tl ≤ t - s := by linarith
    have htl_t_nn : 0 ≤ t - tl := sub_nonneg.mpr hkt0
    have htl_t_h : t - tl ≤ h := by
      have : ((kt + 1 : ℕ) : ℝ) * h - tl = h := by dsimp only [tl]; push_cast; ring
      linarith
    have hagree_k : dyadicPLI m x tk = x tk := dyadicPLI_dyadic_pt hks_lt x
    have hagree_l : dyadicPLI m x tl = x tl := dyadicPLI_dyadic_pt hkt_lt.le x
    have hdecomp : (dyadicPLI m x t - x t) - (dyadicPLI m x s - x s) =
        ((dyadicPLI m x t - dyadicPLI m x tl) - (x t - x tl)) +
          ((dyadicPLI m x tk - dyadicPLI m x s) - (x tk - x s)) := by
      rw [hagree_k, hagree_l]; ring
    have hraw_bound : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
        0 ≤ b - a → b - a ≤ h → b - a ≤ t - s →
        |x b - x a| ≤ h ^ (γ - β) * M * (t - s) ^ β := by
      intro a b ha hb hnn hleh hleΔ
      have hsub := hx.abs_sub_le ha hb
      rw [abs_of_nonneg hnn] at hsub
      rcases hnn.eq_or_lt with heq | hpos
      · rw [← heq, Real.zero_rpow (by linarith), mul_zero] at hsub
        exact hsub.trans (by positivity)
      · have hsplit : (b - a) ^ γ = (b - a) ^ (γ - β) * (b - a) ^ β := by
          rw [← Real.rpow_add hpos]; congr 1; ring
        have h1 : (b - a) ^ (γ - β) ≤ h ^ (γ - β) :=
          Real.rpow_le_rpow hpos.le hleh (by linarith)
        have h2 : (b - a) ^ β ≤ (t - s) ^ β :=
          Real.rpow_le_rpow hpos.le hleΔ hβ0
        calc |x b - x a| ≤ M * (b - a) ^ γ := hsub
          _ = M * ((b - a) ^ (γ - β) * (b - a) ^ β) := by rw [hsplit]
          _ ≤ M * (h ^ (γ - β) * (t - s) ^ β) :=
              mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity)) hM0
          _ = h ^ (γ - β) * M * (t - s) ^ β := by ring
    have hb1 : |x t - x tl| ≤ h ^ (γ - β) * M * (t - s) ^ β :=
      hraw_bound htl_mem ht htl_t_nn htl_t_h htl_t
    have hb3 : |x tk - x s| ≤ h ^ (γ - β) * M * (t - s) ^ β :=
      hraw_bound hs htk_mem hs_tk_nn hs_tk_h hs_tk
    have hb2 : |dyadicPLI m x t - dyadicPLI m x tl| ≤ h ^ (γ - β) * M * (t - s) ^ β := by
      have hdiff_eq : dyadicPLI m x t - dyadicPLI m x tl =
          (t - tl) / h * (x (((kt + 1 : ℕ) : ℝ) * h) - x tl) := by
        rw [ht_lin, hagree_l]; ring
      rw [hdiff_eq, abs_mul, abs_of_nonneg (div_nonneg htl_t_nn hh_pos.le)]
      have hinc : |x (((kt + 1 : ℕ) : ℝ) * h) - x tl| ≤ M * h ^ γ := by
        have hsub := hx.abs_sub_le htl_mem (hpt_mem (kt + 1) hkt_lt)
        have hd : |((kt + 1 : ℕ) : ℝ) * h - tl| = h := by
          rw [show ((kt + 1 : ℕ) : ℝ) * h - tl = h by dsimp only [tl]; push_cast; ring,
            abs_of_pos hh_pos]
        rwa [hd] at hsub
      have hpiece := dyadic_linear_piece_bound γ hβ0 hβ1 hh_pos htl_t_nn htl_t_h htl_t
      calc (t - tl) / h * |x (((kt + 1 : ℕ) : ℝ) * h) - x tl|
          ≤ (t - tl) / h * (M * h ^ γ) := mul_le_mul_of_nonneg_left hinc (by positivity)
        _ = M * ((t - tl) / h * h ^ γ) := by ring
        _ ≤ M * (h ^ (γ - β) * (t - s) ^ β) := mul_le_mul_of_nonneg_left hpiece hM0
        _ = h ^ (γ - β) * M * (t - s) ^ β := by ring
    have hb4 : |dyadicPLI m x tk - dyadicPLI m x s| ≤ h ^ (γ - β) * M * (t - s) ^ β := by
      have hdiff_eq : dyadicPLI m x tk - dyadicPLI m x s =
          (tk - s) / h * (x tk - x ((ks : ℝ) * h)) := by
        rw [hagree_k, hs_lin]
        have htk_eq : tk - (ks : ℝ) * h = h := by dsimp only [tk]; push_cast; ring
        have h1 : 1 - (s - (ks : ℝ) * h) / h = (tk - s) / h := by
          field_simp [hh_pos.ne']; linarith
        calc x tk - (x ((ks : ℝ) * h) + (s - (ks : ℝ) * h) / h * (x tk - x ((ks : ℝ) * h)))
            = (1 - (s - (ks : ℝ) * h) / h) * (x tk - x ((ks : ℝ) * h)) := by ring
          _ = (tk - s) / h * (x tk - x ((ks : ℝ) * h)) := by rw [h1]
      rw [hdiff_eq, abs_mul, abs_of_nonneg (div_nonneg hs_tk_nn hh_pos.le)]
      have hinc : |x tk - x ((ks : ℝ) * h)| ≤ M * h ^ γ := by
        have hsub := hx.abs_sub_le (hpt_mem ks hks_lt.le) htk_mem
        have hd : |tk - (ks : ℝ) * h| = h := by
          rw [show tk - (ks : ℝ) * h = h by dsimp only [tk]; push_cast; ring, abs_of_pos hh_pos]
        rwa [hd] at hsub
      have hpiece := dyadic_linear_piece_bound γ hβ0 hβ1 hh_pos hs_tk_nn hs_tk_h hs_tk
      calc (tk - s) / h * |x tk - x ((ks : ℝ) * h)|
          ≤ (tk - s) / h * (M * h ^ γ) := mul_le_mul_of_nonneg_left hinc (by positivity)
        _ = M * ((tk - s) / h * h ^ γ) := by ring
        _ ≤ M * (h ^ (γ - β) * (t - s) ^ β) := mul_le_mul_of_nonneg_left hpiece hM0
        _ = h ^ (γ - β) * M * (t - s) ^ β := by ring
    rw [hdecomp]
    have htri1 := abs_add_le ((dyadicPLI m x t - dyadicPLI m x tl) - (x t - x tl))
      ((dyadicPLI m x tk - dyadicPLI m x s) - (x tk - x s))
    have htri2 := abs_sub (dyadicPLI m x t - dyadicPLI m x tl) (x t - x tl)
    have htri3 := abs_sub (dyadicPLI m x tk - dyadicPLI m x s) (x tk - x s)
    linarith

end HolderAndPLI

/-! ### Fractional Sobolev variance functional `I(x)` and triangular functional `J(x)` -/

section SobolevFunctionals

/-- The fractional Sobolev conditional-variance functional on paths `x : ℝ → ℝ`:
$$I(x) = \frac{H(1 - 2H)}{2} \int_{\mathbb{R}^2}
  \frac{(\phi(x_t)\mathbf{1}_{[0,1]}(t) - \phi(x_s)\mathbf{1}_{[0,1]}(s))^2}{|t - s|^{2 - 2H}}\,
  ds\,dt.$$ -/
noncomputable def sobolevVarFunctional (H : ℝ) (φ x : ℝ → ℝ) : ℝ :=
  H * (1 - 2 * H) / 2 *
    ∫ p : ℝ × ℝ,
      ((Set.indicator (Icc (0 : ℝ) 1) (φ ∘ x) p.1 -
          Set.indicator (Icc (0 : ℝ) 1) (φ ∘ x) p.2) ^ 2) /
        |p.1 - p.2| ^ (2 - 2 * H)

/-- Definitional unfolding of `sobolevVarFunctional`. -/
lemma sobolevVarFunctional_def (H : ℝ) (φ x : ℝ → ℝ) :
    sobolevVarFunctional H φ x =
      H * (1 - 2 * H) / 2 *
        ∫ p : ℝ × ℝ,
          ((Set.indicator (Icc (0 : ℝ) 1) (φ ∘ x) p.1 -
              Set.indicator (Icc (0 : ℝ) 1) (φ ∘ x) p.2) ^ 2) /
            |p.1 - p.2| ^ (2 - 2 * H) :=
  rfl

/-- The triangular fractional Sobolev functional (`\label{eq:JFunction}`):
$$J(x) = \int_0^1 \int_0^t \frac{(\phi(x_t) - \phi(x_s))^2}{|t - s|^{2 - 2H}}\,ds\,dt.$$ -/
noncomputable def sobolevTriFunctional (H : ℝ) (φ x : ℝ → ℝ) : ℝ :=
  ∫ t in Ioo (0 : ℝ) 1, ∫ s in Ioo (0 : ℝ) t,
    (φ (x t) - φ (x s)) ^ 2 / |t - s| ^ (2 - 2 * H)

/-- Definitional unfolding of `sobolevTriFunctional`. -/
lemma sobolevTriFunctional_def (H : ℝ) (φ x : ℝ → ℝ) :
    sobolevTriFunctional H φ x =
      ∫ t in Ioo (0 : ℝ) 1, ∫ s in Ioo (0 : ℝ) t,
        (φ (x t) - φ (x s)) ^ 2 / |t - s| ^ (2 - 2 * H) :=
  rfl

/-- Nonnegativity of `sobolevTriFunctional`. -/
theorem sobolevTriFunctional_nonneg (H : ℝ) (φ x : ℝ → ℝ) :
    0 ≤ sobolevTriFunctional H φ x := by
  rw [sobolevTriFunctional_def]
  exact setIntegral_nonneg measurableSet_Ioo fun t _ ↦
    setIntegral_nonneg measurableSet_Ioo fun s _ ↦ by positivity

/-- Exact exterior tail integral `∫_{s < 0} (t - s)^(-(2 - 2H)) ds = t^(2H - 1) / (1 - 2H)`
for `0 < t` and `H < 1/2`. -/
private lemma integral_Iio_zero_rpow {H t : ℝ} (hH : H < 1 / 2) (ht : 0 < t) :
    ∫ s in Iio (0 : ℝ), ((t - s) ^ (2 - 2 * H))⁻¹ = t ^ (2 * H - 1) / (1 - 2 * H) := by
  have h1 : ∀ s ∈ Iio (0 : ℝ),
      ((t - s) ^ (2 - 2 * H))⁻¹ = (t - s) ^ (2 * H - 2) := fun s hs ↦ by
    have hpos : 0 < t - s := by linarith [mem_Iio.mp hs]
    rw [← Real.rpow_neg hpos.le]; congr 1; ring
  rw [setIntegral_congr_fun measurableSet_Iio h1]
  have hsub := MeasureTheory.integral_sub_left_eq_self
    (fun u ↦ (Ioi t).indicator (fun r ↦ r ^ (2 * H - 2)) u) volume t
  have hind : (fun s : ℝ ↦ (Ioi t).indicator (fun r ↦ r ^ (2 * H - 2)) (t - s)) =
      (Iio (0 : ℝ)).indicator (fun s ↦ (t - s) ^ (2 * H - 2)) := by
    ext s
    by_cases hs : s < 0
    · have ht_lt : t < t - s := by linarith
      simp [Set.indicator_of_mem (mem_Ioi.mpr ht_lt), Set.indicator_of_mem (mem_Iio.mpr hs)]
    · have hnot : ¬ t < t - s := by linarith
      simp [Set.indicator_of_notMem (show t - s ∉ Ioi t from hnot),
        Set.indicator_of_notMem (show s ∉ Iio (0 : ℝ) from hs)]
  rw [← integral_indicator measurableSet_Iio, ← hind, hsub, integral_indicator measurableSet_Ioi]
  rw [integral_Ioi_rpow_of_lt (by linarith : 2 * H - 2 < -1) ht]
  have h12 : 2 * H - 2 + 1 = 2 * H - 1 := by ring
  rw [h12]
  have hden : 2 * H - 1 = -(1 - 2 * H) := by ring
  rw [show -t ^ (2 * H - 1) / (2 * H - 1) = -t ^ (2 * H - 1) / -(1 - 2 * H) by rw [← hden],
    neg_div_neg_eq]

/-- Exact exterior tail integral `∫_{s > 1} (s - t)^(-(2 - 2H)) ds = (1 - t)^(2H - 1) / (1 - 2H)`
for `t < 1` and `H < 1/2`. -/
private lemma integral_Ioi_one_rpow {H t : ℝ} (hH : H < 1 / 2) (ht : t < 1) :
    ∫ s in Ioi (1 : ℝ), ((s - t) ^ (2 - 2 * H))⁻¹ = (1 - t) ^ (2 * H - 1) / (1 - 2 * H) := by
  have h1 : ∀ s ∈ Ioi (1 : ℝ),
      ((s - t) ^ (2 - 2 * H))⁻¹ = (s - t) ^ (2 * H - 2) := fun s hs ↦ by
    have hpos : 0 < s - t := by linarith [mem_Ioi.mp hs]
    rw [← Real.rpow_neg hpos.le]; congr 1; ring
  rw [setIntegral_congr_fun measurableSet_Ioi h1]
  have hsub := MeasureTheory.integral_sub_right_eq_self
    (fun u ↦ (Ioi (1 - t)).indicator (fun r ↦ r ^ (2 * H - 2)) u) (μ := volume) t
  have hind : (fun s : ℝ ↦ (Ioi (1 - t)).indicator (fun r ↦ r ^ (2 * H - 2)) (s - t)) =
      (Ioi (1 : ℝ)).indicator (fun s ↦ (s - t) ^ (2 * H - 2)) := by
    ext s
    by_cases hs : 1 < s
    · have ht_lt : 1 - t < s - t := by linarith
      simp [Set.indicator_of_mem (mem_Ioi.mpr ht_lt), Set.indicator_of_mem (mem_Ioi.mpr hs)]
    · have hnot : ¬ 1 - t < s - t := by linarith
      simp [Set.indicator_of_notMem (show s - t ∉ Ioi (1 - t) from hnot),
        Set.indicator_of_notMem (show s ∉ Ioi (1 : ℝ) from hs)]
  rw [← integral_indicator measurableSet_Ioi, ← hind, hsub, integral_indicator measurableSet_Ioi]
  rw [integral_Ioi_rpow_of_lt (by linarith : 2 * H - 2 < -1) (sub_pos.mpr ht)]
  have h12 : 2 * H - 2 + 1 = 2 * H - 1 := by ring
  rw [h12]
  have hden : 2 * H - 1 = -(1 - 2 * H) := by ring
  rw [show -(1 - t) ^ (2 * H - 1) / (2 * H - 1) =
      -(1 - t) ^ (2 * H - 1) / -(1 - 2 * H) by rw [← hden], neg_div_neg_eq]

/-- Uniform bound on the exterior boundary integral in Lemma `lem:RedJ`:
for `0 < H < 1/2` and any bounded measurable `φ` with `|φ y| ≤ M₀`,
`∫_{t ∈ (0, 1)} |φ(x t)|^2 * ((∫_{s < 0} + ∫_{s > 1}) |t - s|^(-(2 - 2H)) ds) dt`
is at most `M₀^2 / (H (1 - 2H))`. -/
theorem exterior_boundary_integral_le {H M₀ : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    {φ x : ℝ → ℝ} (hφ_bdd : ∀ y : ℝ, |φ y| ≤ M₀)
    (hmeas : AEStronglyMeasurable (fun t ↦ φ (x t)) (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∫ t in Ioo (0 : ℝ) 1,
      (φ (x t)) ^ 2 *
        ((∫ s in Iio (0 : ℝ), ((t - s) ^ (2 - 2 * H))⁻¹) +
          (∫ s in Ioi (1 : ℝ), ((s - t) ^ (2 - 2 * H))⁻¹)) ≤
    M₀ ^ 2 / (H * (1 - 2 * H)) := by
  have hcongr : EqOn
      (fun t ↦ (φ (x t)) ^ 2 *
        ((∫ s in Iio (0 : ℝ), ((t - s) ^ (2 - 2 * H))⁻¹) +
          (∫ s in Ioi (1 : ℝ), ((s - t) ^ (2 - 2 * H))⁻¹)))
      (fun t ↦ (φ (x t)) ^ 2 *
        (t ^ (2 * H - 1) / (1 - 2 * H) + (1 - t) ^ (2 * H - 1) / (1 - 2 * H)))
      (Ioo (0 : ℝ) 1) := fun t ht ↦ by
    dsimp only
    rw [integral_Iio_zero_rpow hH1 ht.1, integral_Ioi_one_rpow hH1 ht.2]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
  have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ (2 * H - 1)) (Ioo (0 : ℝ) 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (s := 2 * H - 1) (t := 1) zero_lt_one).mpr
      (by linarith)
  have hint2 : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (2 * H - 1)) (Ioo (0 : ℝ) 1) := by
    rw [← integrable_indicator_iff measurableSet_Ioo]
    have hint1_ind : Integrable ((Ioo (0 : ℝ) 1).indicator (fun r ↦ r ^ (2 * H - 1))) volume :=
      (integrable_indicator_iff measurableSet_Ioo).mpr hint1
    have hcomp := hint1_ind.comp_sub_left 1
    have hind : (fun t : ℝ ↦ (Ioo (0 : ℝ) 1).indicator (fun r ↦ r ^ (2 * H - 1)) (1 - t)) =
        (Ioo (0 : ℝ) 1).indicator (fun t ↦ (1 - t) ^ (2 * H - 1)) := by
      ext t
      by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · have h1t : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        simp [Set.indicator_of_mem ht, Set.indicator_of_mem h1t]
      · have h1t : 1 - t ∉ Ioo (0 : ℝ) 1 := fun h ↦ ht ⟨by linarith [h.2], by linarith [h.1]⟩
        simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem h1t]
    rwa [hind] at hcomp
  have hdom_int : IntegrableOn
      (fun t : ℝ ↦ M₀ ^ 2 * (t ^ (2 * H - 1) / (1 - 2 * H) + (1 - t) ^ (2 * H - 1) / (1 - 2 * H)))
      (Ioo (0 : ℝ) 1) :=
    ((hint1.div_const (1 - 2 * H)).add (hint2.div_const (1 - 2 * H))).const_mul (M₀ ^ 2)
  have hf_int : IntegrableOn
      (fun t : ℝ ↦ (φ (x t)) ^ 2 *
        (t ^ (2 * H - 1) / (1 - 2 * H) + (1 - t) ^ (2 * H - 1) / (1 - 2 * H)))
      (Ioo (0 : ℝ) 1) := by
    refine hdom_int.mono' ?_ ?_
    · exact (hmeas.pow 2).mul
        ((((measurable_id.pow_const (2 * H - 1)).div_const _).add
          (((measurable_const.sub measurable_id).pow_const
            (2 * H - 1)).div_const _)).aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hnn : 0 ≤ t ^ (2 * H - 1) / (1 - 2 * H) + (1 - t) ^ (2 * H - 1) / (1 - 2 * H) := by
        have h1 : 0 ≤ t ^ (2 * H - 1) := Real.rpow_nonneg ht.1.le _
        have h2 : 0 ≤ (1 - t) ^ (2 * H - 1) := Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _
        have h3 : 0 < 1 - 2 * H := by linarith
        positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hnn)]
      have hsq : (φ (x t)) ^ 2 ≤ M₀ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bdd (x t)) 2
      exact mul_le_mul_of_nonneg_right hsq hnn
  have hmono := setIntegral_mono_on hf_int hdom_int measurableSet_Ioo fun t ht ↦ by
    have hnn : 0 ≤ t ^ (2 * H - 1) / (1 - 2 * H) + (1 - t) ^ (2 * H - 1) / (1 - 2 * H) := by
      have h1 : 0 ≤ t ^ (2 * H - 1) := Real.rpow_nonneg ht.1.le _
      have h2 : 0 ≤ (1 - t) ^ (2 * H - 1) := Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _
      have h3 : 0 < 1 - 2 * H := by linarith
      positivity
    have hsq : (φ (x t)) ^ 2 ≤ M₀ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bdd (x t)) 2
    exact mul_le_mul_of_nonneg_right hsq hnn
  refine hmono.trans_eq ?_
  rw [integral_const_mul, integral_add (hint1.div_const _) (hint2.div_const _),
    integral_div, integral_div]
  have hval1 : ∫ t in Ioo (0 : ℝ) 1, t ^ (2 * H - 1) = 1 / (2 * H) := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < 2 * H - 1))]
    rw [show 2 * H - 1 + 1 = 2 * H by ring, Real.one_rpow,
      Real.zero_rpow (by linarith : 2 * H ≠ 0), sub_zero]
  have hval2 : ∫ t in Ioo (0 : ℝ) 1, (1 - t) ^ (2 * H - 1) = 1 / (2 * H) := by
    have hsub := MeasureTheory.integral_sub_left_eq_self
      (fun u ↦ (Ioo (0 : ℝ) 1).indicator (fun r ↦ r ^ (2 * H - 1)) u) volume 1
    have hind : (fun t : ℝ ↦ (Ioo (0 : ℝ) 1).indicator (fun r ↦ r ^ (2 * H - 1)) (1 - t)) =
        (Ioo (0 : ℝ) 1).indicator (fun t ↦ (1 - t) ^ (2 * H - 1)) := by
      ext t
      by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · have h1t : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        simp [Set.indicator_of_mem ht, Set.indicator_of_mem h1t]
      · have h1t : 1 - t ∉ Ioo (0 : ℝ) 1 := fun h ↦ ht ⟨by linarith [h.2], by linarith [h.1]⟩
        simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem h1t]
    rw [← integral_indicator measurableSet_Ioo, ← hind, hsub, integral_indicator measurableSet_Ioo,
      hval1]
  rw [hval1, hval2]
  have hH_ne : H ≠ 0 := hH0.ne'
  have h12H_ne : 1 - 2 * H ≠ 0 := by linarith
  field_simp [hH_ne, h12H_ne]
  ring

end SobolevFunctionals

/-! ### Step 3 Weibull exponent identity and optimization -/

section WeibullOptimization

/-- **Exponent equivalence (Section 3.3, line 1324)**: for `H < 1/2` and `α > 0`,
`α > H + 1/2 ↔ 4α / (1 + 2α - 2H) > 1 + 2H`. -/
theorem weibull_exponent_iff {H α : ℝ} (hH1 : H < 1 / 2) (hα0 : 0 < α) :
    H + 1 / 2 < α ↔ 1 + 2 * H < 4 * α / (1 + 2 * α - 2 * H) := by
  have hden : 0 < 1 + 2 * α - 2 * H := by linarith
  rw [lt_div_iff₀ hden]
  constructor <;> intro h <;> nlinarith

/-- For any `γ > 1 + 2H` (with `0 < H < 1/2`), there exists `α ∈ (H + 1/2, 1)` such that
`4α / (1 + 2α - 2H) ≤ γ`. -/
theorem exists_alpha_weibull_exponent_le {H γ : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hγ1 : 1 + 2 * H < γ) :
    ∃ α : ℝ, H + 1 / 2 < α ∧ α < 1 ∧ 4 * α / (1 + 2 * α - 2 * H) ≤ γ := by
  set γ' : ℝ := min γ ((1 + 2 * H + 4 / (3 - 2 * H)) / 2)
  have h32H : 0 < 3 - 2 * H := by linarith
  have hupper : 1 + 2 * H < 4 / (3 - 2 * H) := by
    rw [lt_div_iff₀ h32H]; nlinarith
  have hγ'1 : 1 + 2 * H < γ' := lt_min hγ1 (by linarith)
  have hγ'2 : γ' < 4 / (3 - 2 * H) := (min_le_right _ _).trans_lt (by linarith)
  have hγ'le : γ' ≤ γ := min_le_left _ _
  have hγ'lt2 : γ' < 2 := by
    have : 4 / (3 - 2 * H) < 2 := by rw [div_lt_iff₀ h32H]; linarith
    linarith
  have h42γ : 0 < 4 - 2 * γ' := by linarith
  set α : ℝ := γ' * (1 - 2 * H) / (4 - 2 * γ')
  refine ⟨α, ?_, ?_, ?_⟩
  · dsimp only [α]; rw [lt_div_iff₀ h42γ]; nlinarith
  · dsimp only [α]; rw [div_lt_iff₀ h42γ]
    have hmul : γ' * (3 - 2 * H) < 4 := (lt_div_iff₀ h32H).mp hγ'2
    linarith
  · have hden : 0 < 1 + 2 * α - 2 * H := by
      have hα_pos : 0 < α := div_pos (mul_pos (by linarith) (by linarith)) h42γ
      linarith
    have heq : 4 * α / (1 + 2 * α - 2 * H) = γ' := by
      rw [div_eq_iff hden.ne']
      have h42_ne : 4 - 2 * γ' ≠ 0 := h42γ.ne'
      have hα_mul : α * (4 - 2 * γ') = γ' * (1 - 2 * H) :=
        div_mul_cancel₀ _ h42_ne
      have hmul : 4 * α * (4 - 2 * γ') = γ' * (1 + 2 * α - 2 * H) * (4 - 2 * γ') := by
        calc 4 * α * (4 - 2 * γ')
            = 4 * (α * (4 - 2 * γ')) := by ring
          _ = 4 * (γ' * (1 - 2 * H)) := by rw [hα_mul]
          _ = γ' * ((1 - 2 * H) * (4 - 2 * γ') + 2 * (γ' * (1 - 2 * H))) := by ring
          _ = γ' * ((1 - 2 * H) * (4 - 2 * γ') + 2 * (α * (4 - 2 * γ'))) := by rw [← hα_mul]
          _ = γ' * (1 + 2 * α - 2 * H) * (4 - 2 * γ') := by ring
      exact mul_right_cancel₀ h42_ne hmul
    linarith

/-- **Step 3 optimization (`\label{eq:S3Pf}`)**: for `C₂ > 0`, `C₄ > 0`, `H < 1/2`, `α > 0`,
evaluating `f(r) = C₂ lam^2 / r + C₄ r^(2α / (1 - 2H))` at
`r_* = (C₂ (1 - 2H) lam^2 / (2α C₄))^((1 - 2H) / (1 + 2α - 2H))` yields
`f(r_*) = K * lam^(4α / (1 + 2α - 2H))` for an explicit constant `K > 0` independent of `lam > 0`.
-/
theorem weibull_tail_optimization {H α C₂ C₄ : ℝ} (hH1 : H < 1 / 2) (hα0 : 0 < α)
    (hC₂ : 0 < C₂) (hC₄ : 0 < C₄) :
    ∃ K > 0, ∀ lam > 0,
      let r : ℝ := (C₂ * (1 - 2 * H) * lam ^ 2 / (2 * α * C₄)) ^
        ((1 - 2 * H) / (1 + 2 * α - 2 * H))
      C₂ * lam ^ 2 / r + C₄ * r ^ (2 * α / (1 - 2 * H)) =
        K * lam ^ (4 * α / (1 + 2 * α - 2 * H)) := by
  have h12H : 0 < 1 - 2 * H := by linarith
  have hden : 0 < 1 + 2 * α - 2 * H := by linarith
  set A : ℝ := C₂ * (1 - 2 * H) / (2 * α * C₄)
  have hA : 0 < A := by positivity
  set p : ℝ := (1 - 2 * H) / (1 + 2 * α - 2 * H)
  set q : ℝ := 2 * α / (1 - 2 * H)
  set K : ℝ := C₂ * A ^ (-p) + C₄ * A ^ (p * q)
  refine ⟨K, by positivity, fun lam hlam ↦ ?_⟩
  intro r
  have hr_eq : r = A ^ p * lam ^ (2 * p) := by
    have hsplit : C₂ * (1 - 2 * H) * lam ^ 2 / (2 * α * C₄) = A * lam ^ 2 := by
      dsimp only [A]; ring
    dsimp only [r]
    change (C₂ * (1 - 2 * H) * lam ^ 2 / (2 * α * C₄)) ^ p = A ^ p * lam ^ (2 * p)
    rw [hsplit, Real.mul_rpow hA.le (sq_nonneg lam), ← Real.rpow_natCast lam 2,
      ← Real.rpow_mul hlam.le]
    push_cast; rfl
  have hexp1 : 2 - 2 * p = 4 * α / (1 + 2 * α - 2 * H) := by
    dsimp only [p]; field_simp [hden.ne']; ring
  have hexp2 : 2 * p * q = 4 * α / (1 + 2 * α - 2 * H) := by
    dsimp only [p, q]; field_simp [h12H.ne', hden.ne']; ring
  have hterm1 : C₂ * lam ^ 2 / r = C₂ * A ^ (-p) * lam ^ (4 * α / (1 + 2 * α - 2 * H)) := by
    rw [hr_eq, div_eq_mul_inv, mul_inv, ← Real.rpow_neg hA.le, ← Real.rpow_neg hlam.le,
      ← Real.rpow_natCast lam 2]
    calc C₂ * lam ^ (2 : ℝ) * (A ^ (-p) * lam ^ (-(2 * p)))
        = C₂ * A ^ (-p) * (lam ^ (2 : ℝ) * lam ^ (-(2 * p))) := by ring
      _ = C₂ * A ^ (-p) * lam ^ ((2 : ℝ) + -(2 * p)) := by rw [← Real.rpow_add hlam]
      _ = C₂ * A ^ (-p) * lam ^ (4 * α / (1 + 2 * α - 2 * H)) := by
            rw [← hexp1, sub_eq_add_neg]
  have hterm2 : C₄ * r ^ q = C₄ * A ^ (p * q) * lam ^ (4 * α / (1 + 2 * α - 2 * H)) := by
    rw [hr_eq, Real.mul_rpow (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hlam.le _),
      ← Real.rpow_mul hA.le, ← Real.rpow_mul hlam.le, hexp2]
    ring
  change C₂ * lam ^ 2 / r + C₄ * r ^ q = K * lam ^ (4 * α / (1 + 2 * α - 2 * H))
  rw [hterm1, hterm2]
  dsimp only [K]; ring

end WeibullOptimization

end Papers.arxiv_2206_12161
