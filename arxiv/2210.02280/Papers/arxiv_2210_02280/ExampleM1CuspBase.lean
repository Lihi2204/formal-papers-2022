module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minoru Wakimoto, "Mock theta functions and
   indefinite modular forms II", arXiv:2210.02280, https://arxiv.org/abs/2210.02280. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Papers.arxiv_2210_02280.IndefiniteCoefficients

import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Cusp-Decay Infrastructure at $i\infty$ (Section 11)

This module provides reusable $i\infty$ cusp-decay bounds for single and double $q$-series and
ratios by $\eta(\tau)$ and $\eta(\tau)^2$, supporting Section 11 of Minoru Wakimoto, *Mock theta
functions and indefinite modular forms II* (`arXiv:2210.02280v2`).

## Main declarations

- `tendsto_cexp_mul_tsum_of_bound`: uniform $q^{-c} \sum' j$ decay at $i\infty$ from a strip bound
  above $1 \le \mathrm{Im}\,\tau$.
- `tendsto_div_eta_sq_of_numerator`, `tendsto_div_eta_of_numerator`: transfer of leading
  $q$-series asymptotics across division by $\eta(\tau)^2$ and $\eta(\tau)$.
- `tendsto_double_Ico_sub_single`, `tendsto_double_Icc_Ioo_sub_single`: remainder decay for the
  indefinite double sums of Section 11 after extracting a single $j_0$-slice.

## Source correspondence

Supports `main.tex` (`arXiv:2210.02280v2`), Section 11,
lines 5813--5936.

## Formalization Notes

None.
-/

public section

open Complex Filter
open scoped BigOperators Real Topology UpperHalfPlane

namespace Papers.arxiv_2210_02280

theorem summable_exp_neg_quad_abs_mul_nat_11 {a : ℝ} (ha : 0 < a) (B : ℝ) :
    Summable fun j : ℤ ↦
      ((j.natAbs + 1 : ℕ) : ℝ) * Real.exp (-a * (j : ℝ) ^ 2 + B * |(j : ℝ)|) := by
  let c : ℝ := a / 2
  have hc : 0 < c := half_pos ha
  have hbase : Summable fun j : ℤ ↦ (1 / c + 2) * Real.exp (-c * (j : ℝ) ^ 2 + B * |(j : ℝ)|) :=
    (summable_exp_neg_quad_abs hc B).mul_left (1 / c + 2)
  refine hbase.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_
  have hjabs : (j.natAbs : ℝ) = |(j : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have h1 : (j.natAbs : ℝ) + 1 ≤ (j : ℝ) ^ 2 + 2 := by
    rw [hjabs]; nlinarith [sq_abs (j : ℝ), sq_nonneg (|(j : ℝ)| - 1 / 2)]
  have h2 : (j : ℝ) ^ 2 ≤ Real.exp (c * (j : ℝ) ^ 2) / c := by
    have := Real.add_one_le_exp (c * (j : ℝ) ^ 2); rw [le_div_iff₀ hc]; linarith
  have h3 : (1 : ℝ) ≤ Real.exp (c * (j : ℝ) ^ 2) := Real.one_le_exp (by positivity)
  have h4 : ((j.natAbs + 1 : ℕ) : ℝ) ≤ (1 / c + 2) * Real.exp (c * (j : ℝ) ^ 2) := by
    calc
      ((j.natAbs + 1 : ℕ) : ℝ) = (j.natAbs : ℝ) + 1 := by push_cast; ring
      _ ≤ (j : ℝ) ^ 2 + 2 := h1
      _ ≤ Real.exp (c * (j : ℝ) ^ 2) / c + 2 * Real.exp (c * (j : ℝ) ^ 2) := by gcongr; linarith
      _ = (1 / c + 2) * Real.exp (c * (j : ℝ) ^ 2) := by ring
  calc
    ((j.natAbs + 1 : ℕ) : ℝ) * Real.exp (-a * (j : ℝ) ^ 2 + B * |(j : ℝ)|)
      ≤ ((1 / c + 2) * Real.exp (c * (j : ℝ) ^ 2)) *
          Real.exp (-a * (j : ℝ) ^ 2 + B * |(j : ℝ)|) := by gcongr
    _ = (1 / c + 2) * Real.exp (-c * (j : ℝ) ^ 2 + B * |(j : ℝ)|) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [c]; ring

theorem norm_cexp_two_pi_I_mul_real_11 (τ : ℂ) (x : ℝ) :
    ‖cexp (2 * π * I * τ * (x : ℂ))‖ = Real.exp (-2 * π * τ.im * x) := by
  rw [Complex.norm_exp, show 2 * π * I * τ * (x : ℂ) = (((2 * π * x : ℝ) : ℂ) * τ) * I by
    push_cast; ring, Complex.mul_I_re, Complex.im_ofReal_mul]
  ring_nf

private lemma exp_neg_quad_bound_exp {τ : ℂ} (hτ1 : 1 ≤ τ.im) {E δ B : ℝ}
    (hδ : δ ≤ E) (hB : B ≤ E) :
    Real.exp (-2 * π * τ.im * E) ≤
      Real.exp (-2 * π * δ * (τ.im - 1)) * Real.exp (-2 * π * B) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 : 0 ≤ (τ.im - 1) * (E - δ) := mul_nonneg (sub_nonneg.mpr hτ1) (sub_nonneg.mpr hδ)
  have h2 : 0 ≤ E - B := sub_nonneg.mpr hB
  nlinarith [Real.pi_pos, h1, h2]

theorem tendsto_cexp_mul_tsum_of_bound (c δ : ℝ) (hc : c < δ)
    (F : ℤ → ℂ → ℂ) (B : ℤ → ℝ) (hB_nn : ∀ j, 0 ≤ B j) (hB_sum : Summable B)
    (hbound : ∀ (τ : ℍ), 1 ≤ τ.im → ∀ j : ℤ,
      ‖F j (τ : ℂ)‖ ≤ Real.exp (-2 * π * δ * (τ.im - 1)) * B j) :
    Filter.Tendsto (fun τ : ℍ ↦
        cexp (-2 * π * I * (τ : ℂ) * (c : ℂ)) * ∑' j : ℤ, F j (τ : ℂ))
      UpperHalfPlane.atImInfty (nhds 0) := by
  let S : ℝ := ∑' j : ℤ, B j
  have hS_nn : 0 ≤ S := tsum_nonneg hB_nn
  have hdecay : Filter.Tendsto (fun τ : ℍ ↦
      (S * Real.exp (2 * π * δ)) * Real.exp (-2 * π * (δ - c) * τ.im))
      UpperHalfPlane.atImInfty (nhds 0) := by
    have him : Filter.Tendsto (fun τ : ℍ ↦ τ.im) UpperHalfPlane.atImInfty Filter.atTop :=
      Filter.tendsto_comap
    have harg : Filter.Tendsto (fun τ : ℍ ↦ -2 * π * (δ - c) * τ.im)
        UpperHalfPlane.atImInfty Filter.atBot :=
      him.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos])
    simpa using (Real.tendsto_exp_atBot.comp harg).const_mul (S * Real.exp (2 * π * δ))
  have hev : ∀ᶠ τ : ℍ in UpperHalfPlane.atImInfty, 1 ≤ τ.im :=
    (UpperHalfPlane.atImInfty_mem _).mpr ⟨1, fun _ h ↦ h⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdecay
  filter_upwards [hev] with τ hτ1
  have hnorm_sum : Summable fun j : ℤ ↦ ‖F j (τ : ℂ)‖ :=
    (hB_sum.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hbound τ hτ1)
  have hle_tsum : ‖∑' j : ℤ, F j (τ : ℂ)‖ ≤ Real.exp (-2 * π * δ * (τ.im - 1)) * S := by
    calc
      ‖∑' j : ℤ, F j (τ : ℂ)‖ ≤ ∑' j : ℤ, ‖F j (τ : ℂ)‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' j : ℤ, Real.exp (-2 * π * δ * (τ.im - 1)) * B j :=
          Summable.tsum_le_tsum (hbound τ hτ1) hnorm_sum (hB_sum.mul_left _)
      _ = Real.exp (-2 * π * δ * (τ.im - 1)) * S := tsum_mul_left
  have hnorm_q : ‖cexp (-2 * π * I * (τ : ℂ) * (c : ℂ))‖ = Real.exp (2 * π * c * τ.im) := by
    rw [show -2 * π * I * (τ : ℂ) * (c : ℂ) = 2 * π * I * (τ : ℂ) * ((-c : ℝ) : ℂ) by
        push_cast; ring, norm_cexp_two_pi_I_mul_real_11, UpperHalfPlane.coe_im]
    congr 1; ring
  rw [norm_mul, hnorm_q]
  calc
    Real.exp (2 * π * c * τ.im) * ‖∑' j : ℤ, F j (τ : ℂ)‖
      ≤ Real.exp (2 * π * c * τ.im) * (Real.exp (-2 * π * δ * (τ.im - 1)) * S) := by gcongr
    _ = (S * Real.exp (2 * π * δ)) *
          (Real.exp (2 * π * c * τ.im) * Real.exp (-2 * π * δ * τ.im)) := by
        rw [show -2 * π * δ * (τ.im - 1) = -2 * π * δ * τ.im + 2 * π * δ by ring, Real.exp_add]
        ring
    _ = (S * Real.exp (2 * π * δ)) * Real.exp (-2 * π * (δ - c) * τ.im) := by
        rw [← Real.exp_add]; congr 2; ring

theorem eta_tprod_tendsto_one :
    Filter.Tendsto (fun τ : ℍ ↦ ∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1)))
      UpperHalfPlane.atImInfty (nhds 1) := by
  have hq0 : Filter.Tendsto (fun τ : ℍ ↦ cexp (2 * π * I * (τ : ℂ)))
      UpperHalfPlane.atImInfty (nhds 0) := by
    simpa [Function.Periodic.qParam] using UpperHalfPlane.qParam_tendsto_atImInfty zero_lt_one
  simpa using TauCeti.tendsto_tprod_one_sub_pow_mul (w := fun _ ↦ (1 : ℂ)) hq0 (by simpa using hq0)

theorem tendsto_div_eta_sq_of_numerator {A : ℂ → ℂ} {c : ℝ} {L : ℂ}
    (hA : Filter.Tendsto (fun τ : ℍ ↦ cexp (-2 * π * I * (τ : ℂ) * (c : ℂ)) * A (τ : ℂ))
      UpperHalfPlane.atImInfty (nhds L)) :
    Filter.Tendsto (fun τ : ℍ ↦
        cexp (-2 * π * I * (τ : ℂ) * ((c - 1 / 12 : ℝ) : ℂ)) *
          (A (τ : ℂ) / ModularForm.eta (τ : ℂ) ^ 2))
      UpperHalfPlane.atImInfty (nhds L) := by
  have hq : Filter.Tendsto (fun τ : ℍ ↦
      (cexp (-2 * π * I * (τ : ℂ) * (c : ℂ)) * A (τ : ℂ)) /
        (∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1))) ^ 2)
      UpperHalfPlane.atImInfty (nhds L) := by
    simpa only [one_pow, div_one] using
      (show Filter.Tendsto (fun τ : ℍ ↦
        (cexp (-2 * π * I * (τ : ℂ) * (c : ℂ)) * A (τ : ℂ)) /
          (∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1))) ^ 2)
        UpperHalfPlane.atImInfty (nhds (L / (1 : ℂ) ^ 2)) from
        hA.div (eta_tprod_tendsto_one.pow 2) (by norm_num))
  refine hq.congr fun τ ↦ ?_
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, mul_pow]
  have hP_ne : (∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1))) ≠ 0 :=
    TauCeti.tprod_one_sub_pow_ne_zero (UpperHalfPlane.norm_exp_two_pi_I_lt_one τ)
  have hexp_ne : cexp (2 * π * I * (τ : ℂ) / 24) ≠ 0 := Complex.exp_ne_zero _
  have hmul :
      cexp (-2 * π * I * (τ : ℂ) * ((c - 1 / 12 : ℝ) : ℂ)) =
        cexp (-2 * π * I * (τ : ℂ) * (c : ℂ)) * cexp (2 * π * I * (τ : ℂ) / 24) ^ 2 := by
    rw [← Complex.exp_nat_mul, Nat.cast_ofNat, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hmul]
  field_simp [hP_ne, hexp_ne]

theorem tendsto_div_eta_of_numerator {A : ℂ → ℂ} {c : ℝ} {L : ℂ}
    (hA : Filter.Tendsto (fun τ : ℍ ↦ cexp (-2 * π * I * (τ : ℂ) * (c : ℂ)) * A (τ : ℂ))
      UpperHalfPlane.atImInfty (nhds L)) :
    Filter.Tendsto (fun τ : ℍ ↦
        cexp (-2 * π * I * (τ : ℂ) * ((c - 1 / 24 : ℝ) : ℂ)) *
          (A (τ : ℂ) / ModularForm.eta (τ : ℂ)))
      UpperHalfPlane.atImInfty (nhds L) := by
  have hq : Filter.Tendsto (fun τ : ℍ ↦
      (cexp (-2 * π * I * (τ : ℂ) * (c : ℂ)) * A (τ : ℂ)) /
        ∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1)))
      UpperHalfPlane.atImInfty (nhds L) := by
    simpa only [div_one] using
      (show Filter.Tendsto (fun τ : ℍ ↦
        (cexp (-2 * π * I * (τ : ℂ) * (c : ℂ)) * A (τ : ℂ)) /
          ∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1)))
        UpperHalfPlane.atImInfty (nhds (L / (1 : ℂ))) from
        hA.div eta_tprod_tendsto_one one_ne_zero)
  refine hq.congr fun τ ↦ ?_
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod]
  have hP_ne : (∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1))) ≠ 0 :=
    TauCeti.tprod_one_sub_pow_ne_zero (UpperHalfPlane.norm_exp_two_pi_I_lt_one τ)
  have hexp_ne : cexp (2 * π * I * (τ : ℂ) / 24) ≠ 0 := Complex.exp_ne_zero _
  have hmul :
      cexp (-2 * π * I * (τ : ℂ) * ((c - 1 / 24 : ℝ) : ℂ)) =
        cexp (-2 * π * I * (τ : ℂ) * (c : ℂ)) * cexp (2 * π * I * (τ : ℂ) / 24) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hmul]
  field_simp [hP_ne, hexp_ne]

private lemma finset_quad_norm_bound {τ : ℂ} (hτ1 : 1 ≤ τ.im) (E : ℤ → ℤ → ℝ)
    (δ c0 c1 c2 : ℝ) (j : ℤ) (R : Finset ℤ) (hcard : R.card ≤ j.natAbs + 1)
    (hδ : ∀ r ∈ R, δ ≤ E j r) (hB : ∀ r ∈ R, c0 * (j : ℝ) ^ 2 - c1 * |(j : ℝ)| - c2 ≤ E j r) :
    ‖∑ r ∈ R, (-1 : ℂ) ^ j * cexp (2 * π * I * τ * (E j r : ℂ))‖ ≤
      Real.exp (-2 * π * δ * (τ.im - 1)) *
        (Real.exp (2 * π * c2) *
          (((j.natAbs + 1 : ℕ) : ℝ) *
            Real.exp (-2 * π * c0 * (j : ℝ) ^ 2 + 2 * π * c1 * |(j : ℝ)|))) := by
  have hexp_nn1 : 0 ≤ Real.exp (-2 * π * δ * (τ.im - 1)) := (Real.exp_pos _).le
  have hexp_nn2 : 0 ≤ Real.exp (2 * π * c2) := (Real.exp_pos _).le
  have hexp_nn3 : 0 ≤ Real.exp (-2 * π * c0 * (j : ℝ) ^ 2 + 2 * π * c1 * |(j : ℝ)|) :=
    (Real.exp_pos _).le
  have hsingle (r : ℤ) (hr : r ∈ R) :
      ‖(-1 : ℂ) ^ j * cexp (2 * π * I * τ * (E j r : ℂ))‖ ≤
        Real.exp (-2 * π * δ * (τ.im - 1)) *
          (Real.exp (2 * π * c2) *
            Real.exp (-2 * π * c0 * (j : ℝ) ^ 2 + 2 * π * c1 * |(j : ℝ)|)) := by
    rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
      norm_cexp_two_pi_I_mul_real_11]
    refine (exp_neg_quad_bound_exp hτ1 (hδ r hr) (hB r hr)).trans_eq ?_
    congr 1
    rw [← Real.exp_add]
    congr 1
    ring
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ r ∈ R, ‖(-1 : ℂ) ^ j * cexp (2 * π * I * τ * (E j r : ℂ))‖
      ≤ ∑ _r ∈ R, Real.exp (-2 * π * δ * (τ.im - 1)) *
          (Real.exp (2 * π * c2) *
            Real.exp (-2 * π * c0 * (j : ℝ) ^ 2 + 2 * π * c1 * |(j : ℝ)|)) :=
        Finset.sum_le_sum hsingle
    _ = (R.card : ℝ) * (Real.exp (-2 * π * δ * (τ.im - 1)) *
          (Real.exp (2 * π * c2) *
            Real.exp (-2 * π * c0 * (j : ℝ) ^ 2 + 2 * π * c1 * |(j : ℝ)|))) := by
        simp [nsmul_eq_mul]
    _ ≤ _ := by
        have hcardR : (R.card : ℝ) ≤ ((j.natAbs + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
        have hmul :
            (R.card : ℝ) * (Real.exp (-2 * π * δ * (τ.im - 1)) * Real.exp (2 * π * c2)) ≤
              ((j.natAbs + 1 : ℕ) : ℝ) *
                (Real.exp (-2 * π * δ * (τ.im - 1)) * Real.exp (2 * π * c2)) :=
          mul_le_mul_of_nonneg_right hcardR (mul_nonneg hexp_nn1 hexp_nn2)
        calc
          (R.card : ℝ) * (Real.exp (-2 * π * δ * (τ.im - 1)) *
              (Real.exp (2 * π * c2) *
                Real.exp (-2 * π * c0 * (j : ℝ) ^ 2 + 2 * π * c1 * |(j : ℝ)|)))
            = (R.card : ℝ) * (Real.exp (-2 * π * δ * (τ.im - 1)) * Real.exp (2 * π * c2)) *
                Real.exp (-2 * π * c0 * (j : ℝ) ^ 2 + 2 * π * c1 * |(j : ℝ)|) := by ring
          _ ≤ ((j.natAbs + 1 : ℕ) : ℝ) *
                (Real.exp (-2 * π * δ * (τ.im - 1)) * Real.exp (2 * π * c2)) *
                Real.exp (-2 * π * c0 * (j : ℝ) ^ 2 + 2 * π * c1 * |(j : ℝ)|) :=
              mul_le_mul_of_nonneg_right hmul hexp_nn3
          _ = _ := by ring

private noncomputable def doubleIcoTerm (E : ℤ → ℤ → ℝ) (j : ℤ) (τ : ℂ) : ℂ :=
  (∑ r ∈ Finset.Ico (0 : ℤ) j, (-1 : ℂ) ^ j * cexp (2 * π * I * τ * (E j r : ℂ))) -
    ∑ r ∈ Finset.Ico j (0 : ℤ), (-1 : ℂ) ^ j * cexp (2 * π * I * τ * (E j r : ℂ))

private noncomputable def doubleIccIooTerm (E : ℤ → ℤ → ℝ) (j : ℤ) (τ : ℂ) : ℂ :=
  (∑ r ∈ Finset.Icc (0 : ℤ) j, (-1 : ℂ) ^ j * cexp (2 * π * I * τ * (E j r : ℂ))) -
    ∑ r ∈ Finset.Ioo j (0 : ℤ), (-1 : ℂ) ^ j * cexp (2 * π * I * τ * (E j r : ℂ))

private noncomputable def doubleTailBound (c0 c1 c2 : ℝ) (j : ℤ) : ℝ :=
  Real.exp (2 * π * c2) *
    (((j.natAbs + 1 : ℕ) : ℝ) * Real.exp (-2 * π * c0 * (j : ℝ) ^ 2 + 2 * π * c1 * |(j : ℝ)|))

theorem tendsto_double_Ico_sub_single {E : ℤ → ℤ → ℝ} {j0 : ℤ} {c δ c0 c1 c2 : ℝ}
    (hc : c < δ) (hc0 : 0 < c0)
    (hδ : ∀ j ≠ j0, ∀ r ∈ Finset.Ico (0 : ℤ) j ∪ Finset.Ico j (0 : ℤ), δ ≤ E j r)
    (hB : ∀ j ≠ j0, ∀ r ∈ Finset.Ico (0 : ℤ) j ∪ Finset.Ico j (0 : ℤ),
      c0 * (j : ℝ) ^ 2 - c1 * |(j : ℝ)| - c2 ≤ E j r) :
    Filter.Tendsto (fun τ : ℍ ↦
        cexp (-2 * π * I * (τ : ℂ) * (c : ℂ)) *
          ((∑' j : ℤ,
              ((∑ r ∈ Finset.Ico (0 : ℤ) j, (-1 : ℂ) ^ j *
                  cexp (2 * π * I * (τ : ℂ) * (E j r : ℂ))) -
                ∑ r ∈ Finset.Ico j (0 : ℤ), (-1 : ℂ) ^ j *
                  cexp (2 * π * I * (τ : ℂ) * (E j r : ℂ)))) -
            ((∑ r ∈ Finset.Ico (0 : ℤ) j0, (-1 : ℂ) ^ j0 *
                cexp (2 * π * I * (τ : ℂ) * (E j0 r : ℂ))) -
              ∑ r ∈ Finset.Ico j0 (0 : ℤ), (-1 : ℂ) ^ j0 *
                cexp (2 * π * I * (τ : ℂ) * (E j0 r : ℂ)))))
      UpperHalfPlane.atImInfty (nhds 0) := by
  have hB_nn : ∀ j, 0 ≤ doubleTailBound c0 c1 c2 j := fun _ ↦ by
    unfold doubleTailBound; positivity
  have hB_sum : Summable (doubleTailBound c0 c1 c2) := by
    refine ((summable_exp_neg_quad_abs_mul_nat_11
      (by positivity : 0 < 2 * π * c0) (2 * π * c1)).mul_left
      (Real.exp (2 * π * c2))).congr fun j ↦ ?_
    dsimp [doubleTailBound]
    congr 2; congr 1; ring
  let F : ℤ → ℂ → ℂ := fun j τ ↦ if j = j0 then 0 else doubleIcoTerm E j τ
  have hbound : ∀ (τ : ℍ), 1 ≤ τ.im → ∀ j : ℤ,
      ‖F j (τ : ℂ)‖ ≤ Real.exp (-2 * π * δ * (τ.im - 1)) * doubleTailBound c0 c1 c2 j := by
    intro τ hτ1 j
    by_cases hjj0 : j = j0
    · simp only [F, hjj0, ↓reduceIte, norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (hB_nn _)
    · simp only [F, hjj0, ↓reduceIte, doubleIcoTerm, doubleTailBound]
      by_cases hj : 0 ≤ j
      · rw [Finset.Ico_eq_empty (not_lt.mpr hj), Finset.sum_empty, sub_zero]
        exact finset_quad_norm_bound hτ1 E δ c0 c1 c2 j _
          (by rw [Int.card_Ico]; exact Int.toNat_le.mpr (by omega))
          (fun r hr ↦ hδ j hjj0 r (Finset.mem_union_left _ hr))
          (fun r hr ↦ hB j hjj0 r (Finset.mem_union_left _ hr))
      · rw [Finset.Ico_eq_empty (not_lt.mpr (le_of_not_ge hj)), Finset.sum_empty, zero_sub,
          norm_neg]
        exact finset_quad_norm_bound hτ1 E δ c0 c1 c2 j _
          (by rw [Int.card_Ico]; exact Int.toNat_le.mpr (by omega))
          (fun r hr ↦ hδ j hjj0 r (Finset.mem_union_right _ hr))
          (fun r hr ↦ hB j hjj0 r (Finset.mem_union_right _ hr))
  have hmain := tendsto_cexp_mul_tsum_of_bound c δ hc F (doubleTailBound c0 c1 c2)
    hB_nn hB_sum hbound
  have hev : ∀ᶠ τ : ℍ in UpperHalfPlane.atImInfty, 1 ≤ τ.im :=
    (UpperHalfPlane.atImInfty_mem _).mpr ⟨1, fun _ h ↦ h⟩
  refine hmain.congr' ?_
  filter_upwards [hev] with τ hτ1
  have hsF : Summable fun j : ℤ ↦ F j (τ : ℂ) :=
    Summable.of_norm ((hB_sum.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hbound τ hτ1))
  have hs0 : Summable fun j : ℤ ↦ if j = j0 then doubleIcoTerm E j0 (τ : ℂ) else 0 :=
    summable_of_ne_finset_zero (s := {j0}) fun j hj ↦ by simp [show j ≠ j0 by simpa using hj]
  have hterm_eq : (fun j : ℤ ↦ doubleIcoTerm E j (τ : ℂ)) =
      fun j ↦ F j (τ : ℂ) + (if j = j0 then doubleIcoTerm E j0 (τ : ℂ) else 0) := by
    ext j; by_cases h : j = j0 <;> simp [F, h]
  have hsub : (∑' j : ℤ, doubleIcoTerm E j (τ : ℂ)) - doubleIcoTerm E j0 (τ : ℂ) =
      ∑' j : ℤ, F j (τ : ℂ) := by
    rw [hterm_eq, hsF.tsum_add hs0, tsum_ite_eq, add_sub_cancel_right]
  exact congrArg (cexp (-2 * π * I * (τ : ℂ) * (c : ℂ)) * ·) hsub.symm

theorem tendsto_double_Icc_Ioo_sub_single {E : ℤ → ℤ → ℝ} {j0 : ℤ} {c δ c0 c1 c2 : ℝ}
    (hc : c < δ) (hc0 : 0 < c0)
    (hδ : ∀ j ≠ j0, ∀ r ∈ Finset.Icc (0 : ℤ) j ∪ Finset.Ioo j (0 : ℤ), δ ≤ E j r)
    (hB : ∀ j ≠ j0, ∀ r ∈ Finset.Icc (0 : ℤ) j ∪ Finset.Ioo j (0 : ℤ),
      c0 * (j : ℝ) ^ 2 - c1 * |(j : ℝ)| - c2 ≤ E j r) :
    Filter.Tendsto (fun τ : ℍ ↦
        cexp (-2 * π * I * (τ : ℂ) * (c : ℂ)) *
          ((∑' j : ℤ,
              ((∑ r ∈ Finset.Icc (0 : ℤ) j, (-1 : ℂ) ^ j *
                  cexp (2 * π * I * (τ : ℂ) * (E j r : ℂ))) -
                ∑ r ∈ Finset.Ioo j (0 : ℤ), (-1 : ℂ) ^ j *
                  cexp (2 * π * I * (τ : ℂ) * (E j r : ℂ)))) -
            ((∑ r ∈ Finset.Icc (0 : ℤ) j0, (-1 : ℂ) ^ j0 *
                cexp (2 * π * I * (τ : ℂ) * (E j0 r : ℂ))) -
              ∑ r ∈ Finset.Ioo j0 (0 : ℤ), (-1 : ℂ) ^ j0 *
                cexp (2 * π * I * (τ : ℂ) * (E j0 r : ℂ)))))
      UpperHalfPlane.atImInfty (nhds 0) := by
  have hB_nn : ∀ j, 0 ≤ doubleTailBound c0 c1 c2 j := fun _ ↦ by
    unfold doubleTailBound; positivity
  have hB_sum : Summable (doubleTailBound c0 c1 c2) := by
    refine ((summable_exp_neg_quad_abs_mul_nat_11
      (by positivity : 0 < 2 * π * c0) (2 * π * c1)).mul_left
      (Real.exp (2 * π * c2))).congr fun j ↦ ?_
    dsimp [doubleTailBound]
    congr 2; congr 1; ring
  let F : ℤ → ℂ → ℂ := fun j τ ↦ if j = j0 then 0 else doubleIccIooTerm E j τ
  have hbound : ∀ (τ : ℍ), 1 ≤ τ.im → ∀ j : ℤ,
      ‖F j (τ : ℂ)‖ ≤ Real.exp (-2 * π * δ * (τ.im - 1)) * doubleTailBound c0 c1 c2 j := by
    intro τ hτ1 j
    by_cases hjj0 : j = j0
    · simp only [F, hjj0, ↓reduceIte, norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (hB_nn _)
    · simp only [F, hjj0, ↓reduceIte, doubleIccIooTerm, doubleTailBound]
      by_cases hj : 0 ≤ j
      · rw [Finset.Ioo_eq_empty (by omega), Finset.sum_empty, sub_zero]
        exact finset_quad_norm_bound hτ1 E δ c0 c1 c2 j _
          (by rw [Int.card_Icc]; exact Int.toNat_le.mpr (by omega))
          (fun r hr ↦ hδ j hjj0 r (Finset.mem_union_left _ hr))
          (fun r hr ↦ hB j hjj0 r (Finset.mem_union_left _ hr))
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, zero_sub, norm_neg]
        exact finset_quad_norm_bound hτ1 E δ c0 c1 c2 j _
          (by rw [Int.card_Ioo]; exact Int.toNat_le.mpr (by omega))
          (fun r hr ↦ hδ j hjj0 r (Finset.mem_union_right _ hr))
          (fun r hr ↦ hB j hjj0 r (Finset.mem_union_right _ hr))
  have hmain := tendsto_cexp_mul_tsum_of_bound c δ hc F (doubleTailBound c0 c1 c2)
    hB_nn hB_sum hbound
  have hev : ∀ᶠ τ : ℍ in UpperHalfPlane.atImInfty, 1 ≤ τ.im :=
    (UpperHalfPlane.atImInfty_mem _).mpr ⟨1, fun _ h ↦ h⟩
  refine hmain.congr' ?_
  filter_upwards [hev] with τ hτ1
  have hsF : Summable fun j : ℤ ↦ F j (τ : ℂ) :=
    Summable.of_norm ((hB_sum.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hbound τ hτ1))
  have hs0 : Summable fun j : ℤ ↦ if j = j0 then doubleIccIooTerm E j0 (τ : ℂ) else 0 :=
    summable_of_ne_finset_zero (s := {j0}) fun j hj ↦ by simp [show j ≠ j0 by simpa using hj]
  have hterm_eq : (fun j : ℤ ↦ doubleIccIooTerm E j (τ : ℂ)) =
      fun j ↦ F j (τ : ℂ) + (if j = j0 then doubleIccIooTerm E j0 (τ : ℂ) else 0) := by
    ext j; by_cases h : j = j0 <;> simp [F, h]
  have hsub : (∑' j : ℤ, doubleIccIooTerm E j (τ : ℂ)) - doubleIccIooTerm E j0 (τ : ℂ) =
      ∑' j : ℤ, F j (τ : ℂ) := by
    rw [hterm_eq, hsF.tsum_add hs0, tsum_ite_eq, add_sub_cancel_right]
  exact congrArg (cexp (-2 * π * I * (τ : ℂ) * (c : ℂ)) * ·) hsub.symm

end Papers.arxiv_2210_02280
