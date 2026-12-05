module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MohammadTaghi Hajiaghayi, MohammadReza
   Khani, Debmalya Panigrahi, Max Springer, "Online Algorithms for the Santa Claus Problem",
   arXiv:2210.07333, https://arxiv.org/abs/2210.07333. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Log.SumExp

/-!
# Smoothed Minimum Function and Gradient Stability

This module formalizes the smoothed minimum function
`φ_ε(u) = -(1 / ε) * log (∑ i, exp (-ε * u i))`, its gradient
`∇φ_ε(u)_i = exp (-ε * u i) / ∑ j, exp (-ε * u j)`, and the analytic lemmas from §2.1 and
Appendix A.2 of Hajiaghayi, Khani, Panigrahi, and Springer (`arXiv:2210.07333`,
`main.tex:304, 334-351, 649-701`).

## Main definitions

- `Papers.arxiv_2210_07333.smoothMin`: smoothed minimum `φ_ε(u)`.
- `Papers.arxiv_2210_07333.smoothMinGrad`: softmax gradient `∇φ_ε(u)`.

## Main results

- `Papers.arxiv_2210_07333.hasDerivAt_smoothMin_update`: verifies that `smoothMinGrad ε u i`
  is the exact partial derivative `∂φ_ε/∂u_i` at `u`.
- `Papers.arxiv_2210_07333.smoothMin_bounds`, `Papers.arxiv_2210_07333.smoothMin_lt_min`:
  Lemma 2.3(a) (`lem:props`, `main.tex:337`), with `smoothMin_eq_min_of_one` recording exactness
  at `n = 1`.
- `Papers.arxiv_2210_07333.smoothMinGrad_stability`: Lemma 2.3(b) (`lem:props`, `main.tex:338`).
- `Papers.arxiv_2210_07333.smoothMin_sub_le`, `Papers.arxiv_2210_07333.smoothMin_add_ge`:
  Lemma 2.3(c) (`lem:props`, `main.tex:342`).
- `Papers.arxiv_2210_07333.smoothMin_increment_bounds` and
  `Papers.arxiv_2210_07333.grad_inner_ge_of_smoothMin_ge`: Lemma 2.4 (`lem:grad_bound`,
  `main.tex:349-351`).
-/

public section

namespace Papers.arxiv_2210_07333

open Finset

/-! ### Definitions and Basic Properties -/

/-- The smoothed minimum function `φ_ε(u) = -(1 / ε) * ln (∑ i, exp (-ε * u_i))`
(`main.tex:304, 335`). -/
noncomputable def smoothMin {n : ℕ} (ε : ℝ) (u : Fin n → ℝ) : ℝ :=
  -(1 / ε) * Real.log (∑ i : Fin n, Real.exp (-ε * u i))

/-- The gradient `∇φ_ε(u)` with `i`-th coordinate `exp (-ε * u_i) / ∑ j, exp (-ε * u_j)`
(`main.tex:670`). -/
noncomputable def smoothMinGrad {n : ℕ} (ε : ℝ) (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.exp (-ε * u i) / ∑ j : Fin n, Real.exp (-ε * u j)

theorem smoothMin_eq {n : ℕ} (ε : ℝ) (u : Fin n → ℝ) :
    smoothMin ε u = -(1 / ε) * Real.log (∑ i : Fin n, Real.exp (-ε * u i)) := by
  rfl

theorem smoothMinGrad_eq {n : ℕ} (ε : ℝ) (u : Fin n → ℝ) (i : Fin n) :
    smoothMinGrad ε u i = Real.exp (-ε * u i) / ∑ j : Fin n, Real.exp (-ε * u j) := by
  rfl

private theorem sum_exp_neg_pos {n : ℕ} [NeZero n] (ε : ℝ) (u : Fin n → ℝ) :
    0 < ∑ i : Fin n, Real.exp (-ε * u i) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- At the zero vector, `φ_ε(0) = -ln n / ε` (`main.tex:367`). -/
theorem smoothMin_zero {n : ℕ} (ε : ℝ) :
    smoothMin ε (0 : Fin n → ℝ) = -(Real.log n / ε) := by
  unfold smoothMin
  simp only [Pi.zero_apply, mul_zero, Real.exp_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-- Every coordinate of `∇φ_ε(u)` is strictly positive. -/
theorem smoothMinGrad_pos {n : ℕ} [NeZero n] (ε : ℝ) (u : Fin n → ℝ) (i : Fin n) :
    0 < smoothMinGrad ε u i :=
  div_pos (Real.exp_pos _) (sum_exp_neg_pos ε u)

/-- Every coordinate of `∇φ_ε(u)` is nonnegative. -/
theorem smoothMinGrad_nonneg {n : ℕ} [NeZero n] (ε : ℝ) (u : Fin n → ℝ) (i : Fin n) :
    0 ≤ smoothMinGrad ε u i :=
  (smoothMinGrad_pos ε u i).le

/-- The gradient `∇φ_ε(u)` lies on the probability simplex (`∇φ_ε(u) ∈ ℓ₁⁺`, `main.tex:391`). -/
theorem sum_smoothMinGrad {n : ℕ} [NeZero n] (ε : ℝ) (u : Fin n → ℝ) :
    ∑ i : Fin n, smoothMinGrad ε u i = 1 := by
  unfold smoothMinGrad
  rw [← Finset.sum_div]
  exact div_self (sum_exp_neg_pos ε u).ne'

/-- `φ_ε` is coordinatewise monotone non-decreasing for `ε > 0`. -/
theorem smoothMin_mono {n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 < ε) {u v : Fin n → ℝ}
    (huv : ∀ i, u i ≤ v i) :
    smoothMin ε u ≤ smoothMin ε v := by
  unfold smoothMin
  have hsum : ∑ i : Fin n, Real.exp (-ε * v i) ≤ ∑ i : Fin n, Real.exp (-ε * u i) :=
    Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr (by nlinarith [huv i])
  have hlog : Real.log (∑ i : Fin n, Real.exp (-ε * v i)) ≤
      Real.log (∑ i : Fin n, Real.exp (-ε * u i)) :=
    Real.log_le_log (sum_exp_neg_pos ε v) hsum
  have hneg : -(1 / ε) ≤ 0 := by
    have : 0 ≤ 1 / ε := by positivity
    linarith
  exact mul_le_mul_of_nonpos_left hlog hneg

/-- `φ_ε` is continuous on `Fin n → ℝ`. -/
@[fun_prop]
theorem continuous_smoothMin {n : ℕ} [NeZero n] (ε : ℝ) :
    Continuous (smoothMin (n := n) ε) := by
  unfold smoothMin
  refine continuous_const.mul (Continuous.log ?_ fun u ↦ (sum_exp_neg_pos ε u).ne')
  fun_prop

/-! ### Directional and Partial Derivatives -/

/-- Directional derivative of `φ_ε` along a line `t ↦ u + t • v` (`main.tex:690`). -/
theorem hasDerivAt_smoothMin_line {n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 < ε)
    (u v : Fin n → ℝ) (α : ℝ) :
    HasDerivAt (fun t : ℝ ↦ smoothMin ε (fun i ↦ u i + t * v i))
      (∑ i : Fin n, smoothMinGrad ε (fun j ↦ u j + α * v j) i * v i) α := by
  unfold smoothMin smoothMinGrad
  have hterm : ∀ i : Fin n,
      HasDerivAt (fun t : ℝ ↦ Real.exp (-ε * (u i + t * v i)))
        (Real.exp (-ε * (u i + α * v i)) * (-ε * v i)) α := by
    intro i
    have hlin : HasDerivAt (fun t : ℝ ↦ -ε * (u i + t * v i)) (-ε * v i) α := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t * v i) (1 * v i) α :=
        (hasDerivAt_id α).mul_const (v i)
      have h2 : HasDerivAt (fun t : ℝ ↦ u i + t * v i) (v i) α := by
        simpa using h1.const_add (u i)
      simpa using h2.const_mul (-ε)
    exact hlin.exp
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ i : Fin n, Real.exp (-ε * (u i + t * v i)))
      (∑ i : Fin n, Real.exp (-ε * (u i + α * v i)) * (-ε * v i)) α :=
    HasDerivAt.fun_sum fun i _ ↦ hterm i
  have hpos : (∑ i : Fin n, Real.exp (-ε * (u i + α * v i))) ≠ 0 :=
    (sum_exp_neg_pos ε (fun j ↦ u j + α * v j)).ne'
  have hlog : HasDerivAt
      (fun t : ℝ ↦ Real.log (∑ i : Fin n, Real.exp (-ε * (u i + t * v i))))
      ((∑ i : Fin n, Real.exp (-ε * (u i + α * v i)) * (-ε * v i)) /
        (∑ i : Fin n, Real.exp (-ε * (u i + α * v i)))) α :=
    hsum.log hpos
  have hmul := hlog.const_mul (-(1 / ε))
  convert hmul using 1
  have hε0 : ε ≠ 0 := hε.ne'
  simp only [div_mul_eq_mul_div]
  rw [← Finset.sum_div, mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp

/-- The `i`-th partial derivative of `φ_ε` at `u` equals `smoothMinGrad ε u i`
(`main.tex:670`). -/
theorem hasDerivAt_smoothMin_update {n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 < ε)
    (u : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ smoothMin ε (Function.update u i t)) (smoothMinGrad ε u i) (u i) := by
  let e : Fin n → ℝ := fun j ↦ if j = i then 1 else 0
  have hline := hasDerivAt_smoothMin_line hε (Function.update u i 0) e (u i)
  have hfun : (fun t : ℝ ↦ smoothMin ε (fun j ↦ Function.update u i 0 j + t * e j)) =
      (fun t : ℝ ↦ smoothMin ε (Function.update u i t)) := by
    funext t
    congr 1
    funext j
    by_cases hji : j = i
    · subst hji; simp [e]
    · simp [e, hji]
  have hpt : (fun j ↦ Function.update u i 0 j + u i * e j) = u := by
    funext j
    by_cases hji : j = i
    · subst hji; simp [e]
    · simp [e, hji]
  rw [hfun, hpt] at hline
  convert hline using 1
  simp [e]

/-! ### Lemma 2.3 (`lem:props`, `main.tex:334-344`) -/

/-- **Lemma 2.3(a)** (`lem:props`, `main.tex:337`): for all `n ≥ 1`, `u ∈ ℝⁿ`, and `ε > 0`,
`min_i u_i - (ln n) / ε ≤ φ_ε(u) ≤ min_i u_i`. -/
theorem smoothMin_bounds {n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 < ε) (u : Fin n → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty u - Real.log n / ε ≤ smoothMin ε u ∧
      smoothMin ε u ≤ Finset.univ.inf' Finset.univ_nonempty u := by
  set m := Finset.univ.inf' Finset.univ_nonempty u
  set f : Fin n → ℝ := fun i ↦ -ε * u i
  have hsup : Finset.univ.sup' Finset.univ_nonempty f = -ε * m := by
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty f fun i _ ↦ ?_
      have hm : m ≤ u i := Finset.inf'_le u (Finset.mem_univ i)
      dsimp [f]
      nlinarith
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty u
      have : f i₀ ≤ Finset.univ.sup' Finset.univ_nonempty f :=
        Finset.le_sup' f (Finset.mem_univ i₀)
      dsimp [f] at this
      rw [← hi₀] at this
      exact this
  have hshift :=
    Finset.log_sum_exp_eq_add_log_sum_exp_sub Finset.univ Finset.univ_nonempty f (-ε * m)
  have hlower : 1 ≤ ∑ i : Fin n, Real.exp (f i - (-ε * m)) := by
    rw [← hsup]
    exact Finset.one_le_sum_exp_sub_sup' Finset.univ Finset.univ_nonempty f
  have hupper : ∑ i : Fin n, Real.exp (f i - (-ε * m)) ≤ n := by
    rw [← hsup]
    simpa using Finset.sum_exp_sub_sup'_le_card Finset.univ Finset.univ_nonempty f
  have hlog_ge : 0 ≤ Real.log (∑ i : Fin n, Real.exp (f i - (-ε * m))) :=
    Real.log_nonneg hlower
  have hlog_le : Real.log (∑ i : Fin n, Real.exp (f i - (-ε * m))) ≤ Real.log n :=
    Real.log_le_log (by linarith) hupper
  have hphi : smoothMin ε u =
      m - Real.log (∑ i : Fin n, Real.exp (f i - (-ε * m))) / ε := by
    unfold smoothMin
    change -(1 / ε) * Real.log (∑ i : Fin n, Real.exp (f i)) = _
    rw [hshift]
    have hε0 : ε ≠ 0 := hε.ne'
    field_simp
    ring
  rw [hphi]
  constructor
  · have : Real.log (∑ i : Fin n, Real.exp (f i - (-ε * m))) / ε ≤ Real.log n / ε :=
      div_le_div_of_nonneg_right hlog_le hε.le
    linarith
  · have : 0 ≤ Real.log (∑ i : Fin n, Real.exp (f i - (-ε * m))) / ε :=
      div_nonneg hlog_ge hε.le
    linarith

/-- **Lemma 2.3(a), strict upper bound** (`lem:props`, `main.tex:337`): when `n ≥ 2`,
`φ_ε(u) < min_i u_i`. -/
theorem smoothMin_lt_min {n : ℕ} [NeZero n] (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (u : Fin n → ℝ) :
    smoothMin ε u < Finset.univ.inf' Finset.univ_nonempty u := by
  set m := Finset.univ.inf' Finset.univ_nonempty u
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty u
  let i₁ : Fin n := if i₀.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hi₁ : i₁ ≠ i₀ := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp [i₁] at hval
    by_cases h0 : i₀.val = 0
    · simp only [h0, ite_true] at hval
      omega
    · simp only [h0, ite_false] at hval
      exact h0 hval.symm
  have hlt : Real.exp (-ε * m) < ∑ i : Fin n, Real.exp (-ε * u i) := by
    have hsub : ({i₀, i₁} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum_ge : ∑ i ∈ ({i₀, i₁} : Finset (Fin n)), Real.exp (-ε * u i) ≤
        ∑ i : Fin n, Real.exp (-ε * u i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ (Real.exp_pos _).le
    rw [Finset.sum_pair hi₁.symm, ← hi₀] at hsum_ge
    linarith [Real.exp_pos (-ε * u i₁)]
  have hlog : -ε * m < Real.log (∑ i : Fin n, Real.exp (-ε * u i)) := by
    have := Real.log_lt_log (Real.exp_pos (-ε * m)) hlt
    simpa [Real.log_exp] using this
  unfold smoothMin
  have hneg : -(1 / ε) < 0 := by
    have : 0 < 1 / ε := by positivity
    linarith
  have hmul := mul_lt_mul_of_neg_left hlog hneg
  have hε0 : ε ≠ 0 := hε.ne'
  have hsimp : -(1 / ε) * (-ε * m) = m := by field_simp
  linarith

/-- Sharpness witness for Lemma 2.3(a) at `n = 1`: `φ_ε(u) = min_i u_i`, so the strict inequality
`<` in `main.tex:337` requires `n ≥ 2`. -/
theorem smoothMin_eq_min_of_one {ε : ℝ} (hε : 0 < ε) (u : Fin 1 → ℝ) :
    smoothMin ε u = Finset.univ.inf' Finset.univ_nonempty u := by
  unfold smoothMin
  have hε0 : ε ≠ 0 := hε.ne'
  simp only [Fin.sum_univ_one, Real.log_exp]
  have hinf : Finset.univ.inf' Finset.univ_nonempty u = u 0 := by
    apply le_antisymm
    · exact Finset.inf'_le u (Finset.mem_univ 0)
    · refine (Finset.le_inf'_iff Finset.univ_nonempty u).mpr fun i _ ↦ ?_
      rw [Fin.eq_zero i]
  rw [hinf]
  field_simp

/-- **Lemma 2.3(b)** (`lem:props`, `main.tex:338`): gradient stability under perturbations
`v ∈ [0, 1]ⁿ`, `∇φ_ε(u + v) ∈ [e^{-ε}, e^{ε}] · ∇φ_ε(u)`. -/
theorem smoothMinGrad_stability {n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 < ε)
    (u v : Fin n → ℝ) (hv : ∀ i, v i ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
    Real.exp (-ε) * smoothMinGrad ε u i ≤ smoothMinGrad ε (u + v) i ∧
      smoothMinGrad ε (u + v) i ≤ Real.exp ε * smoothMinGrad ε u i := by
  unfold smoothMinGrad
  have hden_u : 0 < ∑ j : Fin n, Real.exp (-ε * u j) := sum_exp_neg_pos ε u
  have hden_uv : 0 < ∑ j : Fin n, Real.exp (-ε * (u + v) j) := sum_exp_neg_pos ε (u + v)
  have hterm_le : ∀ j : Fin n,
      Real.exp (-ε * (u + v) j) ≤ Real.exp (-ε * u j) := by
    intro j
    apply Real.exp_le_exp.mpr
    simp only [Pi.add_apply]
    nlinarith [(hv j).1]
  have hterm_ge : ∀ j : Fin n,
      Real.exp (-ε) * Real.exp (-ε * u j) ≤ Real.exp (-ε * (u + v) j) := by
    intro j
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    simp only [Pi.add_apply]
    nlinarith [(hv j).2]
  have hden_le : ∑ j : Fin n, Real.exp (-ε * (u + v) j) ≤
      ∑ j : Fin n, Real.exp (-ε * u j) :=
    Finset.sum_le_sum fun j _ ↦ hterm_le j
  have hden_ge : Real.exp (-ε) * ∑ j : Fin n, Real.exp (-ε * u j) ≤
      ∑ j : Fin n, Real.exp (-ε * (u + v) j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ hterm_ge j
  constructor
  · calc Real.exp (-ε) * (Real.exp (-ε * u i) / ∑ j : Fin n, Real.exp (-ε * u j))
        = (Real.exp (-ε) * Real.exp (-ε * u i)) / ∑ j : Fin n, Real.exp (-ε * u j) := by ring
      _ ≤ Real.exp (-ε * (u + v) i) / ∑ j : Fin n, Real.exp (-ε * u j) :=
        div_le_div_of_nonneg_right (hterm_ge i) hden_u.le
      _ ≤ Real.exp (-ε * (u + v) i) / ∑ j : Fin n, Real.exp (-ε * (u + v) j) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le hden_uv hden_le
  · calc Real.exp (-ε * (u + v) i) / ∑ j : Fin n, Real.exp (-ε * (u + v) j)
        ≤ Real.exp (-ε * u i) / ∑ j : Fin n, Real.exp (-ε * (u + v) j) :=
        div_le_div_of_nonneg_right (hterm_le i) hden_uv.le
      _ ≤ Real.exp (-ε * u i) / (Real.exp (-ε) * ∑ j : Fin n, Real.exp (-ε * u j)) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (mul_pos (Real.exp_pos _) hden_u) hden_ge
      _ = Real.exp ε * (Real.exp (-ε * u i) / ∑ j : Fin n, Real.exp (-ε * u j)) := by
        rw [Real.exp_neg]
        field_simp

/-- **Lemma 2.3(c)** (`lem:props`, `main.tex:342`): `φ_ε(u - v) ≤ φ_ε(u) - φ_ε(v)` for all
`u, v ∈ ℝⁿ` and `ε > 0` (in particular whenever `u_i ≥ v_i` coordinatewise). -/
theorem smoothMin_sub_le {n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 < ε) (u v : Fin n → ℝ) :
    smoothMin ε (u - v) ≤ smoothMin ε u - smoothMin ε v := by
  set Su := ∑ i : Fin n, Real.exp (-ε * u i)
  set Sv := ∑ i : Fin n, Real.exp (-ε * v i)
  set Suv := ∑ i : Fin n, Real.exp (-ε * (u - v) i)
  have hSu : 0 < Su := sum_exp_neg_pos ε u
  have hSv : 0 < Sv := sum_exp_neg_pos ε v
  have hSuv : 0 < Suv := sum_exp_neg_pos ε (u - v)
  have hprod : Su ≤ Suv * Sv := by
    calc Su = ∑ i : Fin n, Real.exp (-ε * (u - v) i) * Real.exp (-ε * v i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Real.exp_add]
          congr 1
          simp only [Pi.sub_apply]
          ring
      _ ≤ ∑ i : Fin n, Real.exp (-ε * (u - v) i) * ∑ j : Fin n, Real.exp (-ε * v j) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun j ↦ Real.exp (-ε * v j))
              (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i))
            (Real.exp_pos _).le
      _ = Suv * Sv := by rw [← Finset.sum_mul]
  have hlog : Real.log Su ≤ Real.log Suv + Real.log Sv := by
    rw [← Real.log_mul hSuv.ne' hSv.ne']
    exact Real.log_le_log hSu hprod
  unfold smoothMin
  change -(1 / ε) * Real.log Suv ≤ -(1 / ε) * Real.log Su - -(1 / ε) * Real.log Sv
  have hinv : 0 < 1 / ε := by positivity
  nlinarith

/-- Superadditivity form of Lemma 2.3(c) used at `main.tex:372`:
`φ_ε(a) + φ_ε(b) ≤ φ_ε(a + b)`. -/
theorem smoothMin_add_ge {n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 < ε) (a b : Fin n → ℝ) :
    smoothMin ε a + smoothMin ε b ≤ smoothMin ε (a + b) := by
  have h := smoothMin_sub_le hε (a + b) b
  rw [add_sub_cancel_right] at h
  linarith

/-! ### Lemma 2.4 (`lem:grad_bound`, `main.tex:349-351`) -/

/-- Two-sided first-order increment estimate for `φ_ε(u + v) - φ_ε(u)` via the Mean Value Theorem
and Lemma 2.3(b) (`main.tex:690-691`). -/
theorem smoothMin_increment_bounds {n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 < ε)
    (u v : Fin n → ℝ) (hv : ∀ i, v i ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (-ε) * (∑ i : Fin n, smoothMinGrad ε u i * v i) ≤
        smoothMin ε (u + v) - smoothMin ε u ∧
      smoothMin ε (u + v) - smoothMin ε u ≤
        Real.exp ε * (∑ i : Fin n, smoothMinGrad ε u i * v i) := by
  let g : ℝ → ℝ := fun t ↦ smoothMin ε (fun i ↦ u i + t * v i)
  let g' : ℝ → ℝ := fun t ↦ ∑ i : Fin n, smoothMinGrad ε (fun j ↦ u j + t * v j) i * v i
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t :=
    fun t _ ↦ hasDerivAt_smoothMin_line hε u v t
  have hcont : ContinuousOn g (Set.Icc 0 1) := by
    have hcomp : Continuous g := (continuous_smoothMin ε).comp (by fun_prop)
    exact hcomp.continuousOn
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one hcont hderiv
  have hg0 : g 0 = smoothMin ε u := by
    simp [g]
  have hg1 : g 1 = smoothMin ε (u + v) := by
    simp only [g, one_mul]
    rfl
  have hdiff : smoothMin ε (u + v) - smoothMin ε u = g' c := by
    rw [← hg1, ← hg0]
    have := hslope
    simp only [sub_zero, div_one] at this
    exact this.symm
  have hcv : ∀ i, c * v i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    refine ⟨mul_nonneg hc.1.le (hv i).1, ?_⟩
    calc c * v i ≤ 1 * 1 := mul_le_mul hc.2.le (hv i).2 (hv i).1 zero_le_one
      _ = 1 := one_mul 1
  have hstab := smoothMinGrad_stability hε u (fun i ↦ c * v i) hcv
  rw [hdiff]
  constructor
  · calc Real.exp (-ε) * ∑ i : Fin n, smoothMinGrad ε u i * v i
        = ∑ i : Fin n, (Real.exp (-ε) * smoothMinGrad ε u i) * v i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i : Fin n, smoothMinGrad ε (u + fun j ↦ c * v j) i * v i :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hstab i).1 (hv i).1
      _ = g' c := rfl
  · calc g' c
        = ∑ i : Fin n, smoothMinGrad ε (u + fun j ↦ c * v j) i * v i := rfl
      _ ≤ ∑ i : Fin n, (Real.exp ε * smoothMinGrad ε u i) * v i :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hstab i).2 (hv i).1
      _ = Real.exp ε * ∑ i : Fin n, smoothMinGrad ε u i * v i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Lemma 2.4** (`lem:grad_bound`, `main.tex:349-351`): if `φ_ε(u + v) ≥ φ_ε(u + v')` for
`v, v' ∈ [0, 1]ⁿ`, then `⟨∇φ_ε(u), v⟩ ≥ e^{-2ε} ⟨∇φ_ε(u), v'⟩`. -/
theorem grad_inner_ge_of_smoothMin_ge {n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 < ε)
    (u v v' : Fin n → ℝ) (hv : ∀ i, v i ∈ Set.Icc (0 : ℝ) 1)
    (hv' : ∀ i, v' i ∈ Set.Icc (0 : ℝ) 1)
    (hge : smoothMin ε (u + v') ≤ smoothMin ε (u + v)) :
    Real.exp (-2 * ε) * (∑ i : Fin n, smoothMinGrad ε u i * v' i) ≤
      ∑ i : Fin n, smoothMinGrad ε u i * v i := by
  have hv_ub := (smoothMin_increment_bounds hε u v hv).2
  have hv'_lb := (smoothMin_increment_bounds hε u v' hv').1
  have h1 : Real.exp (-ε) * (∑ i : Fin n, smoothMinGrad ε u i * v' i) ≤
      Real.exp ε * (∑ i : Fin n, smoothMinGrad ε u i * v i) := by
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-ε)).le
  have hL : Real.exp (-ε) * (Real.exp (-ε) * ∑ i : Fin n, smoothMinGrad ε u i * v' i) =
      Real.exp (-2 * ε) * ∑ i : Fin n, smoothMinGrad ε u i * v' i := by
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hR : Real.exp (-ε) * (Real.exp ε * ∑ i : Fin n, smoothMinGrad ε u i * v i) =
      ∑ i : Fin n, smoothMinGrad ε u i * v i := by
    rw [← mul_assoc, ← Real.exp_add]
    simp
  linarith

end Papers.arxiv_2210_07333
