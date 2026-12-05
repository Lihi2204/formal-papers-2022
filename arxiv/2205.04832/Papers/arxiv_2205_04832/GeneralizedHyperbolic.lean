/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annalisa Iuorio, Christian Kuehn,
   "Single-spike solutions to the 1D shadow Gierer-Meinhardt problem", arXiv:2205.04832 (v1),
   https://arxiv.org/abs/2205.04832, DOI: https://doi.org/10.1016/j.aml.2022.108147. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Generalized Hyperbolic Ansatz for the 1D Shadow Gierer-Meinhardt Equation

Formalizes the Section 2 generalized hyperbolic function ansatz and parameter balancing leading
from `\eqref{eq:1pansatz}` to the exact single-spike formula `\eqref{eq:1psol}` in
Annalisa Iuorio and Christian Kuehn, *Single-spike solutions to the 1D shadow Gierer-Meinhardt
problem* (`arXiv:2205.04832v1`).

## Main declarations

* `Papers.arxiv_2205_04832.coshGen`, `Papers.arxiv_2205_04832.sinhGen`: generalized hyperbolic
  cosine and sine `(m a^(k ρ) ± q a^(-k ρ)) / 2` with `_def`/`_apply` APIs, positivity,
  fundamental identity, and asymptotics.
* `Papers.arxiv_2205_04832.spikeAnsatz`: Pandir--Ulusoy ansatz
  `A / (coshGen a m q k ρ) ^ s` (`\eqref{eq:1pansatz}`) with decay at `±∞`, `C^∞` regularity,
  first and second derivatives.
* `Papers.arxiv_2205_04832.secondDeriv_sub_add_rpow_spikeAnsatz`: direct ODE substitution
  (`lines 136`).
* `Papers.arxiv_2205_04832.secondDeriv_sub_add_rpow_spikeAnsatz_rearranged`: rearranged
  identity `\eqref{eq:1phalf}`.
* `Papers.arxiv_2205_04832.spikeAnsatz_forall_ode_iff_km`: balanced parameter equivalence
  `\eqref{eq:km}`.
* `Papers.arxiv_2205_04832.deriv_spikeAnsatz_eq_zero_iff_A`: peak amplitude formula
  `\eqref{eq:A}`.
* `Papers.arxiv_2205_04832.spikeAnsatz_eq_explicit_of_kmA`: cancellation of `q` yielding
  `\eqref{eq:1psol}`.

## Source correspondence

* Source file: `Arxiv_IK.tex`, Section 2 (`lines 128–167`).
* `\eqref{eq:1pansatz}` (`lines 130–132`): `Papers.arxiv_2205_04832.coshGen`,
  `Papers.arxiv_2205_04832.spikeAnsatz`, `Papers.arxiv_2205_04832.tendsto_spikeAnsatz_atTop`,
  `Papers.arxiv_2205_04832.tendsto_spikeAnsatz_atBot`.
* `line 136` & `\eqref{eq:1phalf}` (`lines 138–140`):
  `Papers.arxiv_2205_04832.secondDeriv_sub_add_rpow_spikeAnsatz`,
  `Papers.arxiv_2205_04832.secondDeriv_sub_add_rpow_spikeAnsatz_rearranged`.
* `lines 142–157` & `\eqref{eq:km}`: `Papers.arxiv_2205_04832.spikeAnsatz_balanced_iff`,
  `Papers.arxiv_2205_04832.spikeAnsatz_forall_ode_iff_km`,
  `Papers.arxiv_2205_04832.kmA_param_pos_and_m_eq`.
* `\eqref{eq:A}`, `line 162`, & `\eqref{eq:1psol}` (`lines 158–167`):
  `Papers.arxiv_2205_04832.deriv_spikeAnsatz_eq_zero_iff_A`,
  `Papers.arxiv_2205_04832.spikeAnsatz_eq_explicit_of_kmA`.

## Formalization Notes

None in Section 2's algebraic parameter balancing (`\eqref{eq:1pansatz}`–`\eqref{eq:1psol}`).
-/

public section

namespace Papers.arxiv_2205_04832

open Filter Topology

/-! ### 1. Generalized Hyperbolic Cosine, Sine, and Spike Ansatz -/

/-- Generalized hyperbolic cosine `\mathrm{cosh}_a(ρ) = (m a^(k ρ) + q a^(-k ρ)) / 2`. -/
noncomputable def coshGen (a m q k ρ : ℝ) : ℝ :=
  (m * a ^ (k * ρ) + q * a ^ (-k * ρ)) / 2

/-- Explicit functional defining formula for `Papers.arxiv_2205_04832.coshGen`. -/
theorem coshGen_def (a m q k : ℝ) :
    coshGen a m q k = fun ρ ↦ (m * a ^ (k * ρ) + q * a ^ (-k * ρ)) / 2 := by
  rfl

@[simp, grind =]
theorem coshGen_apply (a m q k ρ : ℝ) :
    coshGen a m q k ρ = (m * a ^ (k * ρ) + q * a ^ (-k * ρ)) / 2 := by
  rfl

/-- Generalized hyperbolic sine `\mathrm{sinh}_a(ρ) = (m a^(k ρ) - q a^(-k ρ)) / 2`. -/
noncomputable def sinhGen (a m q k ρ : ℝ) : ℝ :=
  (m * a ^ (k * ρ) - q * a ^ (-k * ρ)) / 2

/-- Explicit functional defining formula for `Papers.arxiv_2205_04832.sinhGen`. -/
theorem sinhGen_def (a m q k : ℝ) :
    sinhGen a m q k = fun ρ ↦ (m * a ^ (k * ρ) - q * a ^ (-k * ρ)) / 2 := by
  rfl

@[simp, grind =]
theorem sinhGen_apply (a m q k ρ : ℝ) :
    sinhGen a m q k ρ = (m * a ^ (k * ρ) - q * a ^ (-k * ρ)) / 2 := by
  rfl

/-- Generalized hyperbolic single-spike ansatz `\eqref{eq:1pansatz}`:
`u(ρ) = A / \mathrm{cosh}_a^s(ρ)`. -/
noncomputable def spikeAnsatz (A a m q k s ρ : ℝ) : ℝ :=
  A / coshGen a m q k ρ ^ s

/-- Explicit functional defining formula for `Papers.arxiv_2205_04832.spikeAnsatz`. -/
theorem spikeAnsatz_def (A a m q k s : ℝ) :
    spikeAnsatz A a m q k s = fun ρ ↦ A / coshGen a m q k ρ ^ s := by
  rfl

@[simp, grind =]
theorem spikeAnsatz_apply (A a m q k s ρ : ℝ) :
    spikeAnsatz A a m q k s ρ = A / coshGen a m q k ρ ^ s := by
  rfl

/-- Strict positivity of `coshGen a m q k` on `ℝ` for `0 < a, m, q`. -/
theorem coshGen_pos {a m q k ρ : ℝ} (ha : 0 < a) (hm : 0 < m) (hq : 0 < q) :
    0 < coshGen a m q k ρ := by
  have h1 : 0 < a ^ (k * ρ) := Real.rpow_pos_of_pos ha _
  have h2 : 0 < a ^ (-k * ρ) := Real.rpow_pos_of_pos ha _
  rw [coshGen_apply]
  positivity

/-- Strict positivity of `spikeAnsatz A a m q k s` on `ℝ` for `0 < A, a, m, q`. -/
theorem spikeAnsatz_pos {A a m q k s ρ : ℝ} (hA : 0 < A) (ha : 0 < a) (hm : 0 < m)
    (hq : 0 < q) : 0 < spikeAnsatz A a m q k s ρ := by
  rw [spikeAnsatz_apply]
  exact div_pos hA (Real.rpow_pos_of_pos (coshGen_pos ha hm hq) s)

/-- Exponential representation of `coshGen a m q k` for `0 < a`. -/
theorem coshGen_eq_exp {a m q k ρ : ℝ} (ha : 0 < a) :
    coshGen a m q k ρ =
      (m * Real.exp (k * Real.log a * ρ) + q * Real.exp (-k * Real.log a * ρ)) / 2 := by
  rw [coshGen_apply, Real.rpow_def_of_pos ha, Real.rpow_def_of_pos ha]
  ring_nf

/-- Exponential representation of `sinhGen a m q k` for `0 < a`. -/
theorem sinhGen_eq_exp {a m q k ρ : ℝ} (ha : 0 < a) :
    sinhGen a m q k ρ =
      (m * Real.exp (k * Real.log a * ρ) - q * Real.exp (-k * Real.log a * ρ)) / 2 := by
  rw [sinhGen_apply, Real.rpow_def_of_pos ha, Real.rpow_def_of_pos ha]
  ring_nf

/-- Fundamental generalized hyperbolic identity: `\mathrm{cosh}_a^2 - \mathrm{sinh}_a^2 = m q`. -/
theorem coshGen_sq_sub_sinhGen_sq {a m q k ρ : ℝ} (ha : 0 < a) :
    coshGen a m q k ρ ^ 2 - sinhGen a m q k ρ ^ 2 = m * q := by
  rw [coshGen_eq_exp ha, sinhGen_eq_exp ha]
  have hexp : Real.exp (k * Real.log a * ρ) * Real.exp (-k * Real.log a * ρ) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    ((m * Real.exp (k * Real.log a * ρ) + q * Real.exp (-k * Real.log a * ρ)) / 2) ^ 2 -
        ((m * Real.exp (k * Real.log a * ρ) - q * Real.exp (-k * Real.log a * ρ)) / 2) ^ 2
      = m * q * (Real.exp (k * Real.log a * ρ) * Real.exp (-k * Real.log a * ρ)) := by ring
    _ = m * q := by rw [hexp, mul_one]

/-- Reduction of `coshGen (exp 1) 1 1 1` to `Real.cosh`. -/
theorem coshGen_exp_symm (r : ℝ) : coshGen (Real.exp 1) 1 1 1 r = Real.cosh r := by
  rw [coshGen_apply, Real.exp_one_rpow, Real.exp_one_rpow, Real.cosh_eq]
  simp only [one_mul, neg_mul]

/-- Reduction of `sinhGen (exp 1) 1 1 1` to `Real.sinh`. -/
theorem sinhGen_exp_symm (r : ℝ) : sinhGen (Real.exp 1) 1 1 1 r = Real.sinh r := by
  rw [sinhGen_apply, Real.exp_one_rpow, Real.exp_one_rpow, Real.sinh_eq]
  simp only [one_mul, neg_mul]

/-- Shifted symmetry of `\mathrm{cosh}_e` after substituting `k = (p - 1) / 2` and
`m = e^(ρ* (1 - p)) q`. -/
theorem coshGen_even_shift (p q ρStar ρ : ℝ) :
    coshGen (Real.exp 1) (Real.exp (ρStar * (1 - p)) * q) q ((p - 1) / 2) ρ =
      q * Real.exp (((1 - p) / 2) * ρStar) * Real.cosh ((p - 1) / 2 * (ρ - ρStar)) := by
  rw [coshGen_apply, Real.exp_one_rpow, Real.exp_one_rpow, Real.cosh_eq]
  have h1 : Real.exp (ρStar * (1 - p)) * Real.exp ((p - 1) / 2 * ρ) =
      Real.exp (((1 - p) / 2) * ρStar) * Real.exp ((p - 1) / 2 * (ρ - ρStar)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (-((p - 1) / 2) * ρ) =
      Real.exp (((1 - p) / 2) * ρStar) * Real.exp (-((p - 1) / 2 * (ρ - ρStar))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    (Real.exp (ρStar * (1 - p)) * q * Real.exp ((p - 1) / 2 * ρ) +
        q * Real.exp (-((p - 1) / 2) * ρ)) / 2
      = (q * (Real.exp (ρStar * (1 - p)) * Real.exp ((p - 1) / 2 * ρ)) +
          q * Real.exp (-((p - 1) / 2) * ρ)) / 2 := by ring
    _ = _ := by rw [h1, h2]; ring

/-! ### 2. Asymptotic Decay at `±∞` (`line 132`) -/

/-- Decay as `ρ → +∞` under the sign constraints `m > 0`, `k log a > 0`, `s > 0` (`line 132`),
requiring no sign assumption on `q`. -/
theorem tendsto_spikeAnsatz_atTop {A a m q k s : ℝ} (ha : 0 < a) (hm : 0 < m)
    (hk : 0 < k * Real.log a) (hs : 0 < s) :
    Tendsto (spikeAnsatz A a m q k s) atTop (𝓝 0) := by
  have hmul : Tendsto (fun ρ : ℝ ↦ k * Real.log a * ρ) atTop atTop :=
    Tendsto.const_mul_atTop hk tendsto_id
  have hneg : Tendsto (fun ρ : ℝ ↦ -k * Real.log a * ρ) atTop atBot := by
    have h := tendsto_neg_atTop_atBot.comp hmul
    simpa [Function.comp_def, neg_mul] using h
  have hexp1 : Tendsto (fun ρ : ℝ ↦ Real.exp (k * Real.log a * ρ)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hmul
  have hexp2 : Tendsto (fun ρ : ℝ ↦ Real.exp (-k * Real.log a * ρ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hcosh : Tendsto (coshGen a m q k) atTop atTop := by
    have hfun : coshGen a m q k =
        fun ρ ↦ (m * Real.exp (k * Real.log a * ρ) + q * Real.exp (-k * Real.log a * ρ)) / 2 :=
      funext fun _ ↦ coshGen_eq_exp ha
    rw [hfun]
    exact (Tendsto.atTop_add (Tendsto.const_mul_atTop hm hexp1)
      (by simpa using hexp2.const_mul q)).atTop_div_const zero_lt_two
  have hpow : Tendsto (fun ρ : ℝ ↦ coshGen a m q k ρ ^ s) atTop atTop :=
    (tendsto_rpow_atTop hs).comp hcosh
  have hinv : Tendsto (fun ρ : ℝ ↦ (coshGen a m q k ρ ^ s)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hpow
  simpa only [spikeAnsatz_def, div_eq_mul_inv, mul_zero] using hinv.const_mul A

/-- Symmetric decay as `ρ → -∞` under `q > 0`, `k log a > 0`, `s > 0`. -/
theorem tendsto_spikeAnsatz_atBot {A a m q k s : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hk : 0 < k * Real.log a) (hs : 0 < s) :
    Tendsto (spikeAnsatz A a m q k s) atBot (𝓝 0) := by
  have hmul : Tendsto (fun ρ : ℝ ↦ k * Real.log a * ρ) atBot atBot :=
    Tendsto.const_mul_atBot hk tendsto_id
  have hneg : Tendsto (fun ρ : ℝ ↦ -k * Real.log a * ρ) atBot atTop := by
    have h := tendsto_neg_atBot_atTop.comp hmul
    simpa [Function.comp_def, neg_mul] using h
  have hexp1 : Tendsto (fun ρ : ℝ ↦ Real.exp (k * Real.log a * ρ)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hmul
  have hexp2 : Tendsto (fun ρ : ℝ ↦ Real.exp (-k * Real.log a * ρ)) atBot atTop :=
    Real.tendsto_exp_atTop.comp hneg
  have hcosh : Tendsto (coshGen a m q k) atBot atTop := by
    have hfun : coshGen a m q k =
        fun ρ ↦ (m * Real.exp (k * Real.log a * ρ) + q * Real.exp (-k * Real.log a * ρ)) / 2 :=
      funext fun _ ↦ coshGen_eq_exp ha
    rw [hfun]
    exact (Tendsto.add_atTop (by simpa using hexp1.const_mul m)
      (Tendsto.const_mul_atTop hq hexp2)).atTop_div_const zero_lt_two
  have hpow : Tendsto (fun ρ : ℝ ↦ coshGen a m q k ρ ^ s) atBot atTop :=
    (tendsto_rpow_atTop hs).comp hcosh
  have hinv : Tendsto (fun ρ : ℝ ↦ (coshGen a m q k ρ ^ s)⁻¹) atBot (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hpow
  simpa only [spikeAnsatz_def, div_eq_mul_inv, mul_zero] using hinv.const_mul A

/-! ### 3. Smoothness, First and Second Derivatives (`lines 134–140`) -/

/-- Global `C^∞` smoothness of `coshGen a m q k` for `0 < a`. -/
theorem contDiff_coshGen {a : ℝ} (ha : 0 < a) (m q k : ℝ) :
    ContDiff ℝ ⊤ (coshGen a m q k) := by
  have hfun : coshGen a m q k =
      fun ρ ↦ (m * Real.exp (k * Real.log a * ρ) + q * Real.exp (-k * Real.log a * ρ)) / 2 :=
    funext fun _ ↦ coshGen_eq_exp ha
  rw [hfun]
  fun_prop

/-- Global `C^∞` smoothness of `spikeAnsatz A a m q k s` for `0 < a, m, q`. -/
theorem contDiff_spikeAnsatz (A : ℝ) {a m q : ℝ} (ha : 0 < a) (hm : 0 < m) (hq : 0 < q)
    (k s : ℝ) : ContDiff ℝ ⊤ (spikeAnsatz A a m q k s) := by
  have hfun : spikeAnsatz A a m q k s = fun ρ ↦ A * (coshGen a m q k ρ) ^ (-s) := by
    ext ρ
    rw [spikeAnsatz_apply, div_eq_mul_inv, Real.rpow_neg (coshGen_pos ha hm hq).le]
  rw [hfun]
  exact contDiff_const.mul ((contDiff_coshGen ha m q k).rpow_const_of_ne
    fun ρ ↦ (coshGen_pos ha hm hq).ne')

/-- First derivative of `coshGen a m q k` (`k * log a * sinhGen a m q k ρ`). -/
theorem hasDerivAt_coshGen {a : ℝ} (ha : 0 < a) (m q k ρ : ℝ) :
    HasDerivAt (coshGen a m q k) (k * Real.log a * sinhGen a m q k ρ) ρ := by
  have hfun : coshGen a m q k =
      fun r ↦ (m * Real.exp (k * Real.log a * r) + q * Real.exp (-k * Real.log a * r)) / 2 :=
    funext fun _ ↦ coshGen_eq_exp ha
  rw [hfun, sinhGen_eq_exp ha]
  have hd1 := ((hasDerivAt_id' ρ).const_mul (k * Real.log a)).exp.const_mul m
  have hd2 := ((hasDerivAt_id' ρ).const_mul (-k * Real.log a)).exp.const_mul q
  refine ((hd1.add hd2).div_const 2).congr_deriv ?_
  ring

/-- First derivative of `sinhGen a m q k` (`k * log a * coshGen a m q k ρ`). -/
theorem hasDerivAt_sinhGen {a : ℝ} (ha : 0 < a) (m q k ρ : ℝ) :
    HasDerivAt (sinhGen a m q k) (k * Real.log a * coshGen a m q k ρ) ρ := by
  have hfun : sinhGen a m q k =
      fun r ↦ (m * Real.exp (k * Real.log a * r) - q * Real.exp (-k * Real.log a * r)) / 2 :=
    funext fun _ ↦ sinhGen_eq_exp ha
  rw [hfun, coshGen_eq_exp ha]
  have hd1 := ((hasDerivAt_id' ρ).const_mul (k * Real.log a)).exp.const_mul m
  have hd2 := ((hasDerivAt_id' ρ).const_mul (-k * Real.log a)).exp.const_mul q
  refine ((hd1.sub hd2).div_const 2).congr_deriv ?_
  ring

/-- First derivative of `spikeAnsatz A a m q k s` for `0 < a, m, q`. -/
theorem hasDerivAt_spikeAnsatz (A : ℝ) {a m q : ℝ} (ha : 0 < a) (hm : 0 < m) (hq : 0 < q)
    (k s ρ : ℝ) :
    HasDerivAt (spikeAnsatz A a m q k s)
      (-A * s * k * Real.log a * sinhGen a m q k ρ * coshGen a m q k ρ ^ (-s - 1)) ρ := by
  have hfun : spikeAnsatz A a m q k s = fun r ↦ A * coshGen a m q k r ^ (-s) := by
    ext r
    rw [spikeAnsatz_apply, div_eq_mul_inv, Real.rpow_neg (coshGen_pos ha hm hq).le]
  rw [hfun]
  have hpos : 0 < coshGen a m q k ρ := coshGen_pos ha hm hq
  have hd := (hasDerivAt_coshGen ha m q k ρ).rpow_const (Or.inl hpos.ne') (p := -s)
  refine (hd.const_mul A).congr_deriv ?_
  ring

/-- Value of `deriv (spikeAnsatz A a m q k s) ρ` for `0 < a, m, q`. -/
theorem deriv_spikeAnsatz (A : ℝ) {a m q : ℝ} (ha : 0 < a) (hm : 0 < m) (hq : 0 < q)
    (k s ρ : ℝ) :
    deriv (spikeAnsatz A a m q k s) ρ =
      -A * s * k * Real.log a * sinhGen a m q k ρ * coshGen a m q k ρ ^ (-s - 1) :=
  (hasDerivAt_spikeAnsatz A ha hm hq k s ρ).deriv

/-- Second derivative of `spikeAnsatz A a m q k s` via
`\mathrm{cosh}_a^2 - \mathrm{sinh}_a^2 = m q`. -/
theorem hasSecondDerivAt_spikeAnsatz (A : ℝ) {a m q : ℝ} (ha : 0 < a) (hm : 0 < m)
    (hq : 0 < q) (k s ρ : ℝ) :
    HasDerivAt (deriv (spikeAnsatz A a m q k s))
      (A * k ^ 2 * s * Real.log a ^ 2 * coshGen a m q k ρ ^ (-2 - s) *
        (s * coshGen a m q k ρ ^ 2 - m * q * (1 + s))) ρ := by
  have hfun : deriv (spikeAnsatz A a m q k s) =
      fun r ↦ -A * s * k * Real.log a * (sinhGen a m q k r * coshGen a m q k r ^ (-s - 1)) := by
    ext r
    rw [deriv_spikeAnsatz A ha hm hq k s r]
    ring
  rw [hfun]
  set c := coshGen a m q k ρ
  have hc : 0 < c := coshGen_pos ha hm hq
  have hpow := (hasDerivAt_coshGen ha m q k ρ).rpow_const (Or.inl hc.ne') (p := -s - 1)
  have hprod := ((hasDerivAt_sinhGen ha m q k ρ).mul hpow).const_mul (-A * s * k * Real.log a)
  refine hprod.congr_deriv ?_
  have hcsq : c ^ (-s - 1 - 1) = c ^ (-2 - s) := by ring_nf
  have hcpow : c ^ (-s - 1) = c ^ (-2 - s) * c := by
    have hadd := Real.rpow_add hc (-2 - s) 1
    rw [Real.rpow_one] at hadd
    rw [← hadd]
    ring_nf
  have hsq : sinhGen a m q k ρ ^ 2 = c ^ 2 - m * q := by
    linarith [coshGen_sq_sub_sinhGen_sq (a := a) (m := m) (q := q) (k := k) (ρ := ρ) ha]
  calc
    -A * s * k * Real.log a * (k * Real.log a * c * c ^ (-s - 1) +
        sinhGen a m q k ρ * (k * Real.log a * sinhGen a m q k ρ * (-s - 1) * c ^ (-s - 1 - 1)))
      = -A * s * k ^ 2 * Real.log a ^ 2 *
          (c * (c ^ (-2 - s) * c) + (-s - 1) * c ^ (-2 - s) * (c ^ 2 - m * q)) := by
          rw [hcsq, hcpow, ← hsq]
          ring
    _ = A * k ^ 2 * s * Real.log a ^ 2 * c ^ (-2 - s) * (s * c ^ 2 - m * q * (1 + s)) := by
          ring

/-! ### 4. ODE Substitution, Rearrangement `\eqref{eq:1phalf}`, and Parameter Balancing -/

/-- Line 136: exact ODE residual `u'' - u + u^p` for `u = spikeAnsatz A a m q k s`. -/
theorem secondDeriv_sub_add_rpow_spikeAnsatz {A a m q : ℝ} (hA : 0 < A) (ha : 0 < a)
    (hm : 0 < m) (hq : 0 < q) (k s p ρ : ℝ) :
    deriv (deriv (spikeAnsatz A a m q k s)) ρ - spikeAnsatz A a m q k s ρ +
        spikeAnsatz A a m q k s ρ ^ p =
      A * k ^ 2 * s * Real.log a ^ 2 * coshGen a m q k ρ ^ (-2 - s) *
          (s * coshGen a m q k ρ ^ 2 - m * q * (1 + s)) -
        A / coshGen a m q k ρ ^ s + A ^ p / coshGen a m q k ρ ^ (p * s) := by
  have hc : 0 < coshGen a m q k ρ := coshGen_pos ha hm hq
  have hsd := (hasSecondDerivAt_spikeAnsatz A ha hm hq k s ρ).deriv
  have hrpow : (A / coshGen a m q k ρ ^ s) ^ p = A ^ p / coshGen a m q k ρ ^ (p * s) := by
    rw [Real.div_rpow hA.le (Real.rpow_nonneg hc.le s), ← Real.rpow_mul hc.le, mul_comm s p]
  rw [hsd, spikeAnsatz_apply, hrpow]

/-- Line 140 (`\eqref{eq:1phalf}`): factored form of the ODE residual. -/
theorem secondDeriv_sub_add_rpow_spikeAnsatz_rearranged {A a m q : ℝ} (hA : 0 < A) (ha : 0 < a)
    (hm : 0 < m) (hq : 0 < q) (k s p ρ : ℝ) :
    deriv (deriv (spikeAnsatz A a m q k s)) ρ - spikeAnsatz A a m q k s ρ +
        spikeAnsatz A a m q k s ρ ^ p =
      A * coshGen a m q k ρ ^ (-s) *
        (-1 + A ^ (p - 1) * coshGen a m q k ρ ^ (-s * (p - 1)) +
          k ^ 2 * s * Real.log a ^ 2 * coshGen a m q k ρ ^ (-2 : ℝ) *
            (s * coshGen a m q k ρ ^ 2 - m * q * (1 + s))) := by
  rw [secondDeriv_sub_add_rpow_spikeAnsatz hA ha hm hq k s p ρ]
  set c := coshGen a m q k ρ
  have hc : 0 < c := coshGen_pos ha hm hq
  have hneg_s : c ^ (-s) = (c ^ s)⁻¹ := Real.rpow_neg hc.le s
  have h2s : c ^ ((-2 : ℝ) - s) = c ^ (-s) * c ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hc]; ring_nf
  have hAp : A ^ p = A * A ^ (p - 1) := by
    calc
      A ^ p = A ^ (1 + (p - 1)) := by ring_nf
      _ = A ^ (1 : ℝ) * A ^ (p - 1) := Real.rpow_add hA 1 (p - 1)
      _ = A * A ^ (p - 1) := by rw [Real.rpow_one]
  have hps : (c ^ (p * s))⁻¹ = c ^ (-s) * c ^ (-s * (p - 1)) := by
    rw [← Real.rpow_neg hc.le (p * s), ← Real.rpow_add hc]
    congr 1; ring
  calc
    A * k ^ 2 * s * Real.log a ^ 2 * c ^ ((-2 : ℝ) - s) * (s * c ^ 2 - m * q * (1 + s)) -
        A / c ^ s + A ^ p / c ^ (p * s)
      = A * k ^ 2 * s * Real.log a ^ 2 * (c ^ (-s) * c ^ (-2 : ℝ)) *
          (s * c ^ 2 - m * q * (1 + s)) - A * c ^ (-s) +
          (A * A ^ (p - 1)) * (c ^ (-s) * c ^ (-s * (p - 1))) := by
          rw [h2s, div_eq_mul_inv, ← hneg_s, div_eq_mul_inv, hAp, hps]
    _ = A * c ^ (-s) *
          (-1 + A ^ (p - 1) * c ^ (-s * (p - 1)) +
            k ^ 2 * s * Real.log a ^ 2 * c ^ (-2 : ℝ) * (s * c ^ 2 - m * q * (1 + s))) := by
          ring

/-- Line 144 balancing identity after setting `s = 2 / (p - 1)` and `a = Real.exp 1`. -/
theorem spikeAnsatz_balanced_iff {A m q k p ρ : ℝ} (hA : 0 < A) (hm : 0 < m) (hq : 0 < q)
    (hp : 1 < p) :
    deriv (deriv (spikeAnsatz A (Real.exp 1) m q k (2 / (p - 1)))) ρ -
        spikeAnsatz A (Real.exp 1) m q k (2 / (p - 1)) ρ +
        spikeAnsatz A (Real.exp 1) m q k (2 / (p - 1)) ρ ^ p = 0 ↔
      A * coshGen (Real.exp 1) m q k ρ ^ 2 * (4 * k ^ 2 - (p - 1) ^ 2) +
        (A ^ p * (p - 1) ^ 2 - 2 * A * k ^ 2 * m * q * (1 + p)) = 0 := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  set c := coshGen (Real.exp 1) m q k ρ
  have hc : 0 < c := coshGen_pos (Real.exp_pos 1) hm hq
  have hexp : -(2 / (p - 1)) * (p - 1) = (-2 : ℝ) := by field_simp [hp1]
  have hc2 : c ^ (-2 : ℝ) = (c ^ 2)⁻¹ := by
    rw [Real.rpow_neg hc.le 2, show (2 : ℝ) = (2 : ℕ) from rfl, Real.rpow_natCast]
  have hAp : A * A ^ (p - 1) = A ^ p := by
    calc
      A * A ^ (p - 1) = A ^ (1 : ℝ) * A ^ (p - 1) := by rw [Real.rpow_one]
      _ = A ^ (1 + (p - 1)) := (Real.rpow_add hA 1 (p - 1)).symm
      _ = A ^ p := by ring_nf
  have hre :
      deriv (deriv (spikeAnsatz A (Real.exp 1) m q k (2 / (p - 1)))) ρ -
          spikeAnsatz A (Real.exp 1) m q k (2 / (p - 1)) ρ +
          spikeAnsatz A (Real.exp 1) m q k (2 / (p - 1)) ρ ^ p =
        c ^ (-(2 / (p - 1))) * (c ^ 2)⁻¹ * (p - 1)⁻¹ ^ 2 *
          (A * c ^ 2 * (4 * k ^ 2 - (p - 1) ^ 2) +
            (A ^ p * (p - 1) ^ 2 - 2 * A * k ^ 2 * m * q * (1 + p))) := by
    rw [secondDeriv_sub_add_rpow_spikeAnsatz_rearranged hA (Real.exp_pos 1) hm hq,
      Real.log_exp, hexp, hc2]
    have hmul : A * c ^ (-(2 / (p - 1))) *
        (-1 + A ^ (p - 1) * (c ^ 2)⁻¹ +
          k ^ 2 * (2 / (p - 1)) * 1 ^ 2 * (c ^ 2)⁻¹ *
            (2 / (p - 1) * c ^ 2 - m * q * (1 + 2 / (p - 1)))) =
        c ^ (-(2 / (p - 1))) * (c ^ 2)⁻¹ * (p - 1)⁻¹ ^ 2 *
          (A * c ^ 2 * (4 * k ^ 2 - (p - 1) ^ 2) +
            (A * A ^ (p - 1) * (p - 1) ^ 2 - 2 * A * k ^ 2 * m * q * (1 + p))) := by
      have hc2ne : c ^ 2 ≠ 0 := (sq_pos_of_pos hc).ne'
      field_simp [hp1, hc2ne]
      ring
    rw [hmul, hAp]
  rw [hre]
  have hpre : c ^ (-(2 / (p - 1))) * (c ^ 2)⁻¹ * (p - 1)⁻¹ ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hc _).ne' (inv_ne_zero (sq_pos_of_pos hc).ne'))
      (pow_ne_zero 2 (inv_ne_zero hp1))
  exact mul_eq_zero.trans ⟨fun h ↦ h.resolve_left hpre, Or.inr⟩

/-- Lines 148–156 (`\eqref{eq:km}`): when `0 < k`, `0 < A`, `0 < m`, `0 < q`, `1 < p`, the
balanced ansatz satisfies the ODE on all of `ℝ` if and only if `k = (p - 1) / 2` and
`m = 2 * A ^ (p - 1) / (q * (p + 1))`. -/
theorem spikeAnsatz_forall_ode_iff_km {A m q k p : ℝ} (hA : 0 < A) (hm : 0 < m) (hq : 0 < q)
    (hk : 0 < k) (hp : 1 < p) :
    (∀ ρ : ℝ,
      deriv (deriv (spikeAnsatz A (Real.exp 1) m q k (2 / (p - 1)))) ρ -
        spikeAnsatz A (Real.exp 1) m q k (2 / (p - 1)) ρ +
        spikeAnsatz A (Real.exp 1) m q k (2 / (p - 1)) ρ ^ p = 0) ↔
      k = (p - 1) / 2 ∧ m = 2 * A ^ (p - 1) / (q * (p + 1)) := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hp1p : p + 1 ≠ 0 := by linarith
  have hAp : A ^ p = A * A ^ (p - 1) := by
    calc
      A ^ p = A ^ (1 + (p - 1)) := by ring_nf
      _ = A ^ (1 : ℝ) * A ^ (p - 1) := Real.rpow_add hA 1 (p - 1)
      _ = A * A ^ (p - 1) := by rw [Real.rpow_one]
  constructor
  · intro hall
    have h0 := (spikeAnsatz_balanced_iff hA hm hq hp).mp (hall 0)
    let ρ₁ : ℝ := Real.log (2 * (m + q) / m) / k
    have h1 := (spikeAnsatz_balanced_iff hA hm hq hp).mp (hall ρ₁)
    have hsub := sub_eq_zero.mpr (h1.trans h0.symm)
    have hfac :
        A * (coshGen (Real.exp 1) m q k ρ₁ ^ 2 - coshGen (Real.exp 1) m q k 0 ^ 2) *
          (4 * k ^ 2 - (p - 1) ^ 2) = 0 := by linarith [hsub]
    have hargpos : 0 < 2 * (m + q) / m := by positivity
    have hc0 : coshGen (Real.exp 1) m q k 0 = (m + q) / 2 := by
      simp only [coshGen_apply, mul_zero, Real.rpow_zero, mul_one]
    have hne : coshGen (Real.exp 1) m q k ρ₁ ≠ coshGen (Real.exp 1) m q k 0 := by
      have hexp1 : Real.exp 1 ^ (k * ρ₁) = 2 * (m + q) / m := by
        rw [Real.exp_one_rpow, mul_div_cancel₀ _ hk.ne', Real.exp_log hargpos]
      have hpos2 : 0 < q * Real.exp 1 ^ (-k * ρ₁) :=
        mul_pos hq (Real.rpow_pos_of_pos (Real.exp_pos 1) _)
      have hgt : coshGen (Real.exp 1) m q k 0 < coshGen (Real.exp 1) m q k ρ₁ := by
        rw [hc0, coshGen_apply, hexp1, mul_div_cancel₀ _ hm.ne']
        linarith
      exact hgt.ne'
    have hsqne : coshGen (Real.exp 1) m q k ρ₁ ^ 2 - coshGen (Real.exp 1) m q k 0 ^ 2 ≠ 0 := by
      intro hsq
      have hpos₀ : 0 < coshGen (Real.exp 1) m q k 0 := coshGen_pos (Real.exp_pos 1) hm hq
      have hpos₁ : 0 < coshGen (Real.exp 1) m q k ρ₁ := coshGen_pos (Real.exp_pos 1) hm hq
      have hprod : (coshGen (Real.exp 1) m q k ρ₁ - coshGen (Real.exp 1) m q k 0) *
          (coshGen (Real.exp 1) m q k ρ₁ + coshGen (Real.exp 1) m q k 0) = 0 := by
        linarith [hsq]
      exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (by linarith)))
    have hk2 : 4 * k ^ 2 - (p - 1) ^ 2 = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hA.ne' hsqne)
    have hkeq : k = (p - 1) / 2 := by
      have hdiff : (2 * k - (p - 1)) * (2 * k + (p - 1)) = 0 := by linarith [hk2]
      have hsumpos : 2 * k + (p - 1) > 0 := by linarith
      linarith [(mul_eq_zero.mp hdiff).resolve_right hsumpos.ne']
    have hC0 : A ^ p * (p - 1) ^ 2 - 2 * A * k ^ 2 * m * q * (1 + p) = 0 := by
      rw [hk2, mul_zero, zero_add] at h0; exact h0
    rw [hkeq, hAp] at hC0
    have hmeq : m = 2 * A ^ (p - 1) / (q * (p + 1)) := by
      have hm1 : A * (p - 1) ^ 2 / 2 * (q * (p + 1)) * m =
          A * (p - 1) ^ 2 / 2 * (2 * A ^ (p - 1)) := by
        linarith [hC0]
      have hc0ne : A * (p - 1) ^ 2 / 2 ≠ 0 := by positivity
      have hqm : q * (p + 1) * m = 2 * A ^ (p - 1) := mul_left_cancel₀ hc0ne (by linarith [hm1])
      field_simp [hq.ne', hp1p]
      linarith
    exact ⟨hkeq, hmeq⟩
  · rintro ⟨rfl, rfl⟩ ρ
    refine (spikeAnsatz_balanced_iff hA hm hq hp).mpr ?_
    have hk0 : 4 * ((p - 1) / 2) ^ 2 - (p - 1) ^ 2 = 0 := by ring
    have hc0 : A ^ p * (p - 1) ^ 2 -
        2 * A * ((p - 1) / 2) ^ 2 * (2 * A ^ (p - 1) / (q * (p + 1))) * q * (1 + p) = 0 := by
      rw [hAp]
      field_simp [hp1p, hq.ne']
      ring
    rw [hk0, hc0, mul_zero, zero_add]

/-! ### 5. Peak Condition `\eqref{eq:A}` and Cancellation of `q` (`\eqref{eq:1psol}`) -/

/-- Lines 158–160 (`\eqref{eq:A}`): with `k` and `m` from `\eqref{eq:km}`, the peak condition
`u'(ρ*) = 0` holds if and only if `A = e^(-ρ*) (2 / (q^2 (1 + p)))^(1 / (1 - p))`. -/
theorem deriv_spikeAnsatz_eq_zero_iff_A {A q p : ℝ} (hA : 0 < A) (hq : 0 < q) (hp : 1 < p)
    (ρStar : ℝ) :
    deriv (spikeAnsatz A (Real.exp 1) (2 * A ^ (p - 1) / (q * (p + 1))) q ((p - 1) / 2)
        (2 / (p - 1))) ρStar = 0 ↔
      A = Real.exp (-ρStar) * (2 / (q ^ 2 * (1 + p))) ^ (1 / (1 - p)) := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.ne
  have hm : 0 < 2 * A ^ (p - 1) / (q * (p + 1)) := by
    have : 0 < A ^ (p - 1) := Real.rpow_pos_of_pos hA _
    positivity
  rw [deriv_spikeAnsatz A (Real.exp_pos 1) hm hq ((p - 1) / 2) (2 / (p - 1)) ρStar,
    Real.log_exp]
  have hfac :
      -A * (2 / (p - 1)) * ((p - 1) / 2) * 1 *
          sinhGen (Real.exp 1) (2 * A ^ (p - 1) / (q * (p + 1))) q ((p - 1) / 2) ρStar *
          coshGen (Real.exp 1) (2 * A ^ (p - 1) / (q * (p + 1))) q ((p - 1) / 2) ρStar ^
            (-(2 / (p - 1)) - 1) =
        (-A) *
          (sinhGen (Real.exp 1) (2 * A ^ (p - 1) / (q * (p + 1))) q ((p - 1) / 2) ρStar *
            coshGen (Real.exp 1) (2 * A ^ (p - 1) / (q * (p + 1))) q ((p - 1) / 2) ρStar ^
              (-(2 / (p - 1)) - 1)) := by
    field_simp [hp1]
  have hpowne : coshGen (Real.exp 1) (2 * A ^ (p - 1) / (q * (p + 1))) q ((p - 1) / 2) ρStar ^
      (-(2 / (p - 1)) - 1) ≠ 0 :=
    (Real.rpow_pos_of_pos (coshGen_pos (Real.exp_pos 1) hm hq) _).ne'
  rw [hfac, mul_eq_zero, or_iff_right (neg_ne_zero.mpr hA.ne'), mul_eq_zero, or_iff_left hpowne,
    sinhGen_apply, Real.exp_one_rpow, Real.exp_one_rpow, div_eq_zero_iff, or_iff_left two_ne_zero,
    sub_eq_zero]
  have hcond :
      2 * A ^ (p - 1) / (q * (p + 1)) * Real.exp ((p - 1) / 2 * ρStar) =
        q * Real.exp (-((p - 1) / 2) * ρStar) ↔
      A ^ (p - 1) = (q ^ 2 * (1 + p) / 2) * Real.exp (-(p - 1) * ρStar) := by
    have hmul : Real.exp (-((p - 1) / 2) * ρStar) / Real.exp ((p - 1) / 2 * ρStar) =
        Real.exp (-(p - 1) * ρStar) := by
      rw [← Real.exp_sub]; congr 1; ring
    have hp1p : p + 1 ≠ 0 := by linarith
    constructor <;> intro h
    · have h' := congrArg (fun x ↦ x * (q * (p + 1) / (2 * Real.exp ((p - 1) / 2 * ρStar)))) h
      calc
        A ^ (p - 1) = q * (p + 1) / 2 * q *
            (Real.exp (-((p - 1) / 2) * ρStar) / Real.exp ((p - 1) / 2 * ρStar)) := by
            field_simp [hp1p, hq.ne', (Real.exp_pos _).ne'] at h' ⊢
            linarith [h']
        _ = (q ^ 2 * (1 + p) / 2) * Real.exp (-(p - 1) * ρStar) := by
            rw [hmul]; ring
    · calc
        2 * A ^ (p - 1) / (q * (p + 1)) * Real.exp ((p - 1) / 2 * ρStar)
          = 2 * ((q ^ 2 * (1 + p) / 2) * Real.exp (-(p - 1) * ρStar)) /
              (q * (p + 1)) * Real.exp ((p - 1) / 2 * ρStar) := by rw [h]
        _ = q * (Real.exp (-(p - 1) * ρStar) * Real.exp ((p - 1) / 2 * ρStar)) := by
            field_simp [hp1p, hq.ne']; ring
        _ = q * Real.exp (-((p - 1) / 2) * ρStar) := by
            rw [← Real.exp_add]; congr 2; ring
  have hrhs_pos : 0 < q ^ 2 * (1 + p) / 2 := by positivity
  have hrhs_inv : (q ^ 2 * (1 + p) / 2) ^ (1 / (p - 1)) =
      (2 / (q ^ 2 * (1 + p))) ^ (1 / (1 - p)) := by
    rw [← inv_div (2 : ℝ) (q ^ 2 * (1 + p)), Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity)]
    congr 1
    field_simp [hp1, h1p]
    ring
  have hexpr : (Real.exp (-(p - 1) * ρStar)) ^ (1 / (p - 1)) = Real.exp (-ρStar) := by
    rw [← Real.exp_mul]; congr 1; field_simp [hp1]
  rw [hcond]
  constructor
  · intro hAp
    calc
      A = (A ^ (p - 1)) ^ (1 / (p - 1)) := by
          rw [← Real.rpow_mul hA.le, mul_one_div_cancel hp1, Real.rpow_one]
      _ = ((q ^ 2 * (1 + p) / 2) * Real.exp (-(p - 1) * ρStar)) ^ (1 / (p - 1)) := by rw [hAp]
      _ = (q ^ 2 * (1 + p) / 2) ^ (1 / (p - 1)) * (Real.exp (-(p - 1) * ρStar)) ^ (1 / (p - 1)) :=
          Real.mul_rpow hrhs_pos.le (Real.exp_pos _).le
      _ = Real.exp (-ρStar) * (2 / (q ^ 2 * (1 + p))) ^ (1 / (1 - p)) := by
          rw [hrhs_inv, hexpr, mul_comm]
  · intro hAeq
    have hexp_inv : Real.exp (-ρStar) ^ (p - 1) = Real.exp (-(p - 1) * ρStar) := by
      rw [← Real.exp_mul]; congr 1; ring
    have hc_inv : ((2 / (q ^ 2 * (1 + p))) ^ (1 / (1 - p))) ^ (p - 1) = q ^ 2 * (1 + p) / 2 := by
      rw [← hrhs_inv, ← Real.rpow_mul hrhs_pos.le, one_div_mul_cancel hp1, Real.rpow_one]
    calc
      A ^ (p - 1) = (Real.exp (-ρStar) * (2 / (q ^ 2 * (1 + p))) ^ (1 / (1 - p))) ^ (p - 1) := by
          rw [hAeq]
      _ = Real.exp (-ρStar) ^ (p - 1) * ((2 / (q ^ 2 * (1 + p))) ^ (1 / (1 - p))) ^ (p - 1) :=
          Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) _)
      _ = (q ^ 2 * (1 + p) / 2) * Real.exp (-(p - 1) * ρStar) := by
          rw [hexp_inv, hc_inv, mul_comm]

/-- Line 157 & line 162: with `A` from `\eqref{eq:A}`, `m = e^(ρ* (1 - p)) q`, and the decay
quantities `m`, `k log e`, `s` are all strictly positive for any `1 < p` and `0 < q`. -/
theorem kmA_param_pos_and_m_eq {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (ρStar : ℝ) :
    let A := Real.exp (-ρStar) * (2 / (q ^ 2 * (1 + p))) ^ (1 / (1 - p))
    let k := (p - 1) / 2
    let m := 2 * A ^ (p - 1) / (q * (p + 1))
    let s := 2 / (p - 1)
    0 < A ∧ m = Real.exp (ρStar * (1 - p)) * q ∧ 0 < m ∧ 0 < k * Real.log (Real.exp 1) ∧ 0 < s := by
  intro A k m s
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.ne
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hposC : 0 < 2 / (q ^ 2 * (1 + p)) := by positivity
  have hApos : 0 < A := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hposC _)
  have hAp : A ^ (p - 1) = q ^ 2 * (1 + p) / 2 * Real.exp (-(p - 1) * ρStar) := by
    dsimp [A]
    rw [Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg hposC.le _),
      ← Real.exp_mul, ← Real.rpow_mul hposC.le,
      show (1 / (1 - p)) * (p - 1) = -1 by field_simp [hp1, h1p]; ring,
      Real.rpow_neg_one, inv_div, mul_comm (Real.exp (-ρStar * (p - 1)))]
    congr 2; ring
  have hmeq : m = Real.exp (ρStar * (1 - p)) * q := by
    dsimp [m]
    rw [hAp]
    have hp1p : p + 1 ≠ 0 := by linarith
    calc
      2 * (q ^ 2 * (1 + p) / 2 * Real.exp (-(p - 1) * ρStar)) / (q * (p + 1))
        = Real.exp (-(p - 1) * ρStar) * q := by field_simp [hq.ne', hp1p]; ring
      _ = Real.exp (ρStar * (1 - p)) * q := by congr 2; ring
  refine ⟨hApos, hmeq, by rw [hmeq]; positivity, ?_, by dsimp [s]; positivity⟩
  rw [Real.log_exp, mul_one]; dsimp [k]; positivity

/-- Line 163–166 (`\eqref{eq:1psol}`): substituting `a = e`, `s = 2 / (p - 1)`, and `(k, m, A)`
from `\eqref{eq:km}` and `\eqref{eq:A}` cancels `q` completely and yields `u_s(ρ)`. -/
theorem spikeAnsatz_eq_explicit_of_kmA {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (ρStar ρ : ℝ) :
    let A := Real.exp (-ρStar) * (2 / (q ^ 2 * (1 + p))) ^ (1 / (1 - p))
    let k := (p - 1) / 2
    let m := 2 * A ^ (p - 1) / (q * (p + 1))
    let s := 2 / (p - 1)
    spikeAnsatz A (Real.exp 1) m q k s ρ =
      ((1 + Real.cosh ((1 - p) * (ρ - ρStar))) / (1 + p)) ^ (1 / (1 - p)) := by
  intro A k m s
  obtain ⟨_, hmeq, _, _, _⟩ := kmA_param_pos_and_m_eq hp hq ρStar
  have hm_val : m = Real.exp (ρStar * (1 - p)) * q := hmeq
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.ne
  have hcosh_eq : coshGen (Real.exp 1) m q k ρ =
      q * Real.exp (((1 - p) / 2) * ρStar) * Real.cosh ((p - 1) / 2 * (ρ - ρStar)) := by
    rw [hm_val]; exact coshGen_even_shift p q ρStar ρ
  have hcosh_pos : 0 < Real.cosh ((p - 1) / 2 * (ρ - ρStar)) := Real.cosh_pos _
  have hqexp_pos : 0 < q * Real.exp (((1 - p) / 2) * ρStar) := by positivity
  have hA_split : (2 / (q ^ 2 * (1 + p))) ^ (1 / (1 - p)) =
      (2 / (1 + p)) ^ (1 / (1 - p)) * q ^ (2 / (p - 1)) := by
    have hinv : 2 / (q ^ 2 * (1 + p)) = (2 / (1 + p)) * (q ^ (-2 : ℝ)) := by
      have hsq : q ^ (-2 : ℝ) = (q ^ 2)⁻¹ := by
        rw [Real.rpow_neg hq.le 2, show (2 : ℝ) = (2 : ℕ) from rfl, Real.rpow_natCast]
      rw [hsq]
      field_simp [hq.ne', show (1 + p : ℝ) ≠ 0 by linarith]
    rw [hinv, Real.mul_rpow (by positivity) (Real.rpow_nonneg hq.le _), ← Real.rpow_mul hq.le]
    congr 2
    field_simp [hp1, h1p]
    ring
  have hden_split : (q * Real.exp (((1 - p) / 2) * ρStar) *
      Real.cosh ((p - 1) / 2 * (ρ - ρStar))) ^ (-(2 / (p - 1))) =
      q ^ (-(2 / (p - 1))) * Real.exp ρStar *
        (Real.cosh ((p - 1) / 2 * (ρ - ρStar)) ^ 2) ^ (1 / (1 - p)) := by
    rw [Real.mul_rpow hqexp_pos.le hcosh_pos.le, Real.mul_rpow hq.le (Real.exp_pos _).le,
      ← Real.exp_mul,
      show ((1 - p) / 2 * ρStar) * -(2 / (p - 1)) = ρStar by field_simp [hp1, h1p]; ring]
    have hcsq : Real.cosh ((p - 1) / 2 * (ρ - ρStar)) ^ (-(2 / (p - 1))) =
        (Real.cosh ((p - 1) / 2 * (ρ - ρStar)) ^ 2) ^ (1 / (1 - p)) := by
      rw [← Real.rpow_natCast (Real.cosh _) 2, ← Real.rpow_mul hcosh_pos.le]
      congr 1; field_simp [hp1, h1p]; ring
    rw [hcsq]
  have h1c : 1 + Real.cosh ((1 - p) * (ρ - ρStar)) =
      2 * Real.cosh ((p - 1) / 2 * (ρ - ρStar)) ^ 2 := by
    have h2 : (1 - p) * (ρ - ρStar) = 2 * (-((p - 1) / 2 * (ρ - ρStar))) := by ring
    rw [h2, Real.cosh_two_mul, Real.cosh_neg, Real.sinh_neg]
    linarith [Real.cosh_sq_sub_sinh_sq ((p - 1) / 2 * (ρ - ρStar))]
  rw [spikeAnsatz_apply, div_eq_mul_inv, ← Real.rpow_neg (coshGen_pos (Real.exp_pos 1)
      (by rw [hm_val]; positivity) hq).le, hcosh_eq, hden_split]
  dsimp [A]
  rw [hA_split]
  have hcancel_exp : Real.exp (-ρStar) * Real.exp ρStar = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hcancel_q : q ^ (2 / (p - 1)) * q ^ (-(2 / (p - 1))) = 1 := by
    rw [← Real.rpow_add hq, add_neg_cancel, Real.rpow_zero]
  calc
    Real.exp (-ρStar) * ((2 / (1 + p)) ^ (1 / (1 - p)) * q ^ (2 / (p - 1))) *
        (q ^ (-(2 / (p - 1))) * Real.exp ρStar *
          (Real.cosh ((p - 1) / 2 * (ρ - ρStar)) ^ 2) ^ (1 / (1 - p)))
      = (Real.exp (-ρStar) * Real.exp ρStar) * (q ^ (2 / (p - 1)) * q ^ (-(2 / (p - 1)))) *
          ((2 / (1 + p)) ^ (1 / (1 - p)) *
            (Real.cosh ((p - 1) / 2 * (ρ - ρStar)) ^ 2) ^ (1 / (1 - p))) := by ring
    _ = (2 / (1 + p) * Real.cosh ((p - 1) / 2 * (ρ - ρStar)) ^ 2) ^ (1 / (1 - p)) := by
          rw [hcancel_exp, hcancel_q, one_mul, one_mul,
            ← Real.mul_rpow (by positivity) (sq_nonneg _)]
    _ = ((1 + Real.cosh ((1 - p) * (ρ - ρStar))) / (1 + p)) ^ (1 / (1 - p)) := by
          rw [h1c]; congr 1; ring

end Papers.arxiv_2205_04832
