module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parker Kuklinski, Michael Warnock, David A.
   Hague, "A Generalized Lerche-Newberger Formula", arXiv:2201.00630v1,
   https://arxiv.org/abs/2201.00630v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.AlternatingLogSeries
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Papers.arxiv_2201_00630.GeneralizedAnger
public import Papers.arxiv_2201_00630.LercheNewberger1D
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Physical Applications and Generalized Bessel Square Sums (Section 4)

Formalization of Section 4 (Eqs. (23)–(33) and Figure 3) of Parker Kuklinski, Michael Warnock,
and David A. Hague, "A Generalized Lerche-Newberger Formula", `arXiv:2201.00630`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `qubitTransitionRate`, `qubitMuPlus`, `qubitMuMinus`, `summable_qubitTransitionRate`,
  `qubitTransitionRate_partialFractions`, `qubitTransitionRate_closedForm`,
  `qubitTransitionRate_zero_drive`: Berns et al. persistent-qubit transition rate `W(ε, A)`
  (Eq. (23)), repaired partial-fraction splitting (Eq. (24)), and repaired closed-form Bessel
  expression (Eq. (25)).
* `erratum_eq24_counterexample`, `erratum_eq25_counterexample`: counterexamples refuting the
  literal prefactors `+i ω Δ² / 4` (Eq. (24)) and `i π ω Δ² / 4` (Eq. (25)) against the true
  prefactors `-i Δ² / (4 ω)` and `i π Δ² / (4 ω)`.
* `lerchUnaltKernel`, `eq27_lerch_pos`, `eq28_lerch_neg`, `tildeDeltaPlus`, `tildeDeltaMinus`,
  `genAngerSignDoubleIntegral`: unalternated Lerch kernel (Eqs. (27)–(28)), diagonal-split
  regions `Δ̃_±` (Fig. 3), and sign-weighted oscillatory integral `B_α(x, y)` (Eq. (32)).
* `genAnger_sq_lercheNewberger_eq29`, `genAnger_sq_lercheNewberger_eq30`,
  `tildeDelta_sum_integral`, `tildeDelta_sub_integral`, `genAnger_sq_lercheNewberger`,
  `genBessel2D_sq_lercheNewberger`, `erratum_eq33_counterexample`: double-integral evaluation
  (Eqs. (29)–(32)), repaired Eq. (33) with prefactor `π` (not `2 π`), and counterexample
  refuting the literal `2 π` factor.
-/

public section

namespace Papers.arxiv_2201_00630

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Interval

/-! ### 1. Driven Qubit Transition Rate (Eqs. (23)–(25) + Errata on Eqs. (24)–(25)) -/

/-- Persistent-qubit transition rate `W(ε, A)` from Berns et al. (Eq. (23)) with drive parameter
`x = A / ω`. -/
noncomputable def qubitTransitionRate (Δ Γ₂ ε ω A : ℝ) : ℝ :=
  (Δ ^ 2 / 2) * ∑' n : ℤ, Γ₂ * (Real.besselJ n (A / ω)) ^ 2 / ((ε - ω * n) ^ 2 + Γ₂ ^ 2)

/-- Definitional expansion of `qubitTransitionRate`. -/
theorem qubitTransitionRate_def (Δ Γ₂ ε ω A : ℝ) :
    qubitTransitionRate Δ Γ₂ ε ω A = (Δ ^ 2 / 2) *
      ∑' n : ℤ, Γ₂ * (Real.besselJ n (A / ω)) ^ 2 / ((ε - ω * n) ^ 2 + Γ₂ ^ 2) := by rfl

/-- Applied definitional expansion of `qubitTransitionRate`. -/
@[simp]
theorem qubitTransitionRate_apply (Δ Γ₂ ε ω A : ℝ) :
    qubitTransitionRate Δ Γ₂ ε ω A = (Δ ^ 2 / 2) *
      ∑' n : ℤ, Γ₂ * (Real.besselJ n (A / ω)) ^ 2 / ((ε - ω * n) ^ 2 + Γ₂ ^ 2) := by rfl

/-- Upper complex pole `μ_+ = (ε + i Γ₂) / ω` in the partial-fraction decomposition of Eq. (24).
-/
noncomputable def qubitMuPlus (Γ₂ ε ω : ℝ) : ℂ :=
  ((ε : ℂ) + Complex.I * (Γ₂ : ℂ)) / (ω : ℂ)

/-- Definitional expansion of `qubitMuPlus`. -/
theorem qubitMuPlus_def (Γ₂ ε ω : ℝ) :
    qubitMuPlus Γ₂ ε ω = ((ε : ℂ) + Complex.I * (Γ₂ : ℂ)) / (ω : ℂ) := by rfl

/-- Applied definitional expansion of `qubitMuPlus`. -/
@[simp]
theorem qubitMuPlus_apply (Γ₂ ε ω : ℝ) :
    qubitMuPlus Γ₂ ε ω = ((ε : ℂ) + Complex.I * (Γ₂ : ℂ)) / (ω : ℂ) := by rfl

/-- Lower complex pole `μ_- = (ε - i Γ₂) / ω` in the partial-fraction decomposition of Eq. (24).
-/
noncomputable def qubitMuMinus (Γ₂ ε ω : ℝ) : ℂ :=
  ((ε : ℂ) - Complex.I * (Γ₂ : ℂ)) / (ω : ℂ)

/-- Definitional expansion of `qubitMuMinus`. -/
theorem qubitMuMinus_def (Γ₂ ε ω : ℝ) :
    qubitMuMinus Γ₂ ε ω = ((ε : ℂ) - Complex.I * (Γ₂ : ℂ)) / (ω : ℂ) := by rfl

/-- Applied definitional expansion of `qubitMuMinus`. -/
@[simp]
theorem qubitMuMinus_apply (Γ₂ ε ω : ℝ) :
    qubitMuMinus Γ₂ ε ω = ((ε : ℂ) - Complex.I * (Γ₂ : ℂ)) / (ω : ℂ) := by rfl

/-- For `Γ₂ ≠ 0` and `ω ≠ 0`, `qubitMuPlus Γ₂ ε ω ∉ ℤ`. -/
theorem qubitMuPlus_not_int {Γ₂ : ℝ} (hΓ : Γ₂ ≠ 0) (ε : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    ∀ k : ℤ, qubitMuPlus Γ₂ ε ω ≠ k := by
  intro k hk
  have him := congrArg Complex.im hk
  rw [qubitMuPlus_apply,
    show ((ε : ℂ) + Complex.I * (Γ₂ : ℂ)) / (ω : ℂ) =
      (((ε / ω : ℝ) : ℂ) + ((Γ₂ / ω : ℝ) : ℂ) * Complex.I) by push_cast; ring] at him
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
    Complex.intCast_im] at him
  exact hΓ ((div_eq_zero_iff.mp him).resolve_right hω)

/-- For `Γ₂ ≠ 0` and `ω ≠ 0`, `qubitMuMinus Γ₂ ε ω ∉ ℤ`. -/
theorem qubitMuMinus_not_int {Γ₂ : ℝ} (hΓ : Γ₂ ≠ 0) (ε : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    ∀ k : ℤ, qubitMuMinus Γ₂ ε ω ≠ k := by
  intro k hk
  have him := congrArg Complex.im hk
  rw [qubitMuMinus_apply,
    show ((ε : ℂ) - Complex.I * (Γ₂ : ℂ)) / (ω : ℂ) =
      (((ε / ω : ℝ) : ℂ) - ((Γ₂ / ω : ℝ) : ℂ) * Complex.I) by push_cast; ring] at him
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_sub,
    Complex.intCast_im, neg_eq_zero] at him
  exact hΓ ((div_eq_zero_iff.mp him).resolve_right hω)

/-- Absolute summability of the transition-rate series in Eq. (23) when `Γ₂ ≠ 0`. -/
theorem summable_qubitTransitionRate {Γ₂ : ℝ} (hΓ : Γ₂ ≠ 0) (ε ω A : ℝ) :
    Summable fun n : ℤ ↦ Γ₂ * (Real.besselJ n (A / ω)) ^ 2 / ((ε - ω * n) ^ 2 + Γ₂ ^ 2) := by
  have hsq : Summable fun n : ℤ ↦ (Real.besselJ n (A / ω)) ^ 2 :=
    (Real.hasSum_besselJ_sq (A / ω)).summable
  have hdom : Summable fun n : ℤ ↦ (|Γ₂| / Γ₂ ^ 2) * (Real.besselJ n (A / ω)) ^ 2 :=
    hsq.mul_left _
  refine hdom.of_norm_bounded fun n ↦ ?_
  have hden_ge : Γ₂ ^ 2 ≤ (ε - ω * n) ^ 2 + Γ₂ ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
  have hden_pos : 0 < Γ₂ ^ 2 := sq_pos_of_ne_zero hΓ
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, sq_abs,
    abs_of_pos (lt_of_lt_of_le hden_pos hden_ge)]
  calc |Γ₂| * (Real.besselJ n (A / ω)) ^ 2 / ((ε - ω * n) ^ 2 + Γ₂ ^ 2)
      ≤ |Γ₂| * (Real.besselJ n (A / ω)) ^ 2 / Γ₂ ^ 2 :=
        div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (sq_nonneg _)) hden_pos hden_ge
    _ = (|Γ₂| / Γ₂ ^ 2) * (Real.besselJ n (A / ω)) ^ 2 := by ring

/-- Absolute summability of `J_n(z)^2 / (n - μ)` for any `z, μ : ℂ`. -/
theorem summable_besselJ_sq_div_sub (z μ : ℂ) :
    Summable fun n : ℤ ↦ (Complex.besselJ n z) ^ 2 / ((n : ℂ) - μ) := by
  have hsq : Summable fun n : ℤ ↦ ‖(Complex.besselJ n z) ^ 2‖ :=
    (Complex.hasSum_besselJ_sq z).summable.norm
  let R : ℤ := Nat.ceil (‖μ‖ + 1)
  let S : Finset ℤ := Finset.Icc (-R) R
  have h0S : (0 : ℤ) ∈ S := Finset.mem_Icc.mpr ⟨neg_nonpos.mpr (by positivity), by positivity⟩
  let D : ℝ := max 1 (S.sup' ⟨0, h0S⟩ fun n : ℤ ↦ ‖((n : ℂ) - μ)⁻¹‖)
  have hD (n : ℤ) : ‖((n : ℂ) - μ)⁻¹‖ ≤ D := by
    by_cases hn : n ∈ S
    · exact (Finset.le_sup' (fun k : ℤ ↦ ‖((k : ℂ) - μ)⁻¹‖) hn).trans (le_max_right _ _)
    · have hgt : ‖μ‖ + 1 < |(n : ℝ)| := by
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
        have hR : ‖μ‖ + 1 ≤ (R : ℝ) := Nat.le_ceil _
        rcases hn with hlt | hgt'
        · have : (n : ℝ) < -(R : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith [norm_nonneg μ])]; linarith
        · have : (R : ℝ) < (n : ℝ) := by exact_mod_cast hgt'
          rw [abs_of_nonneg (by linarith [norm_nonneg μ])]; linarith
      have hlow : 1 ≤ ‖(n : ℂ) - μ‖ := by
        have h := norm_sub_norm_le ((n : ℂ)) μ
        rw [Complex.norm_intCast] at h; linarith
      rw [norm_inv]
      exact (inv_le_one_of_one_le₀ hlow).trans (le_max_left _ _)
  refine (hsq.mul_left D).of_norm_bounded fun n ↦ ?_
  rw [div_eq_mul_inv, norm_mul, mul_comm D]
  exact mul_le_mul_of_nonneg_left (hD n) (norm_nonneg _)

/-- Exact termwise partial-fraction identity for the qubit transition rate (repairing Eq. (24) by
replacing `+i ω Δ² / 4` with `-i Δ² / (4 ω)`). -/
theorem qubit_partialFractions_term (Γ₂ ε : ℝ) (hΓ : Γ₂ ≠ 0) {ω : ℝ} (hω : ω ≠ 0) (n : ℤ) :
    (((Γ₂ : ℂ) / (((ε : ℂ) - (ω : ℂ) * n) ^ 2 + (Γ₂ : ℂ) ^ 2))) =
      (-Complex.I / (2 * (ω : ℂ))) *
        (1 / ((n : ℂ) - qubitMuPlus Γ₂ ε ω) - 1 / ((n : ℂ) - qubitMuMinus Γ₂ ε ω)) := by
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have h1 : (n : ℂ) - qubitMuPlus Γ₂ ε ω ≠ 0 := by
    intro h; exact qubitMuPlus_not_int hΓ ε hω n (sub_eq_zero.mp h).symm
  have h2 : (n : ℂ) - qubitMuMinus Γ₂ ε ω ≠ 0 := by
    intro h; exact qubitMuMinus_not_int hΓ ε hω n (sub_eq_zero.mp h).symm
  have hden : ((ε : ℂ) - (ω : ℂ) * n) ^ 2 + (Γ₂ : ℂ) ^ 2 =
      (ω : ℂ) ^ 2 * ((n : ℂ) - qubitMuPlus Γ₂ ε ω) * ((n : ℂ) - qubitMuMinus Γ₂ ε ω) := by
    simp only [qubitMuPlus_apply, qubitMuMinus_apply]
    field_simp [hωc]
    linear_combination (Γ₂ : ℂ) ^ 2 * Complex.I_sq
  rw [hden]
  field_simp [hωc, h1, h2]
  simp only [qubitMuPlus_apply, qubitMuMinus_apply]
  field_simp [hωc]
  ring_nf
  simp [Complex.I_sq]

/-- Repaired Eq. (24): partial-fraction decomposition of `qubitTransitionRate Δ Γ₂ ε ω A` with
the true prefactor `-i Δ² / (4 ω)` (replacing `+i ω Δ² / 4`). -/
theorem qubitTransitionRate_partialFractions (Δ : ℝ) {Γ₂ : ℝ} (hΓ : Γ₂ ≠ 0) (ε : ℝ)
    {ω : ℝ} (hω : ω ≠ 0) (A : ℝ) :
    (qubitTransitionRate Δ Γ₂ ε ω A : ℂ) =
      (-Complex.I * (Δ : ℂ) ^ 2 / (4 * (ω : ℂ))) *
        ((∑' n : ℤ, (Complex.besselJ n ((A / ω : ℝ) : ℂ)) ^ 2 /
            ((n : ℂ) - qubitMuPlus Γ₂ ε ω)) -
          ∑' n : ℤ, (Complex.besselJ n ((A / ω : ℝ) : ℂ)) ^ 2 /
            ((n : ℂ) - qubitMuMinus Γ₂ ε ω)) := by
  have hp := summable_besselJ_sq_div_sub ((A / ω : ℝ) : ℂ) (qubitMuPlus Γ₂ ε ω)
  have hm := summable_besselJ_sq_div_sub ((A / ω : ℝ) : ℂ) (qubitMuMinus Γ₂ ε ω)
  have hsum : (∑' n : ℤ, (Complex.besselJ n ((A / ω : ℝ) : ℂ)) ^ 2 /
        ((n : ℂ) - qubitMuPlus Γ₂ ε ω)) -
      (∑' n : ℤ, (Complex.besselJ n ((A / ω : ℝ) : ℂ)) ^ 2 /
        ((n : ℂ) - qubitMuMinus Γ₂ ε ω)) =
      ∑' n : ℤ, (Complex.besselJ n ((A / ω : ℝ) : ℂ)) ^ 2 *
        (1 / ((n : ℂ) - qubitMuPlus Γ₂ ε ω) - 1 / ((n : ℂ) - qubitMuMinus Γ₂ ε ω)) := by
    rw [← hp.tsum_sub hm]
    exact tsum_congr fun n ↦ by ring
  rw [qubitTransitionRate_apply, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_ofNat, Complex.ofReal_tsum, hsum, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
    Real.ofReal_besselJ_intCast n (A / ω), Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_intCast,
    show (Γ₂ : ℂ) * Complex.besselJ (n : ℂ) ((A : ℂ) / (ω : ℂ)) ^ 2 /
        (((ε : ℂ) - (ω : ℂ) * (n : ℂ)) ^ 2 + (Γ₂ : ℂ) ^ 2) =
      Complex.besselJ (n : ℂ) ((A : ℂ) / (ω : ℂ)) ^ 2 *
        ((Γ₂ : ℂ) / (((ε : ℂ) - (ω : ℂ) * (n : ℂ)) ^ 2 + (Γ₂ : ℂ) ^ 2)) by ring,
    qubit_partialFractions_term Γ₂ ε hΓ hω n]
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  field_simp [hωc]
  ring

private lemma tendsto_Icc_neg_to_pos_of_hasSum' {a : ℤ → ℂ} {L : ℂ} (h : HasSum a L) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N, a n) atTop (𝓝 L) := by
  refine h.comp ?_
  rw [SummationFilter.unconditional_filter, Filter.tendsto_atTop]
  refine fun s ↦ Filter.eventually_atTop.mpr ⟨s.sup Int.natAbs, fun N hN n hn ↦ ?_⟩
  rw [Finset.mem_Icc]; have hle := (Finset.le_sup (f := Int.natAbs) hn).trans hN; omega

private lemma tsum_besselJ_sq_div_sub {z : ℂ} (hz : z ≠ 0) {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) :
    ∑' n : ℤ, (Complex.besselJ n z) ^ 2 / ((n : ℂ) - μ) =
      -(Real.pi / Complex.sin (μ * Real.pi)) *
        Complex.besselJ μ z * Complex.besselJ (-μ) z := by
  have hneg_μ : ∀ k : ℤ, -μ ≠ k := fun k h ↦ hμ (-k) (by push_cast; linear_combination -h)
  have h1d := lercheNewberger_1d (α := 0) (β := 0) (μ := -μ) (by norm_num) hneg_μ
    zero_lt_one le_rfl hz
  have hsum := tendsto_Icc_neg_to_pos_of_hasSum'
    (summable_besselJ_sq_div_sub z μ).hasSum
  have hcongr : ∀ N : ℕ, ∑ n ∈ Finset.Icc (-(N : ℤ)) N, lercheTerm1D 0 0 (-μ) 1 z n =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (Complex.besselJ n z) ^ 2 / ((n : ℂ) - μ) := by
    intro N; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [lercheTerm1D_apply]
    simp only [Complex.ofReal_one, one_mul, zero_sub, zero_add, ← sub_eq_add_neg]
    rw [Complex.besselJ_neg_int, show (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * Complex.besselJ n z) *
        Complex.besselJ n z = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (Complex.besselJ n z) ^ 2 by ring,
      ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show n + n = 2 * n by ring, zpow_mul,
      show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul]
  simp_rw [hcongr] at h1d
  have heq := tendsto_nhds_unique hsum h1d
  simp only [Complex.ofReal_one, one_mul, zero_add, zero_sub, neg_mul, Complex.sin_neg,
    div_neg, neg_neg] at heq
  rw [heq]; ring

/-- Repaired Eq. (25): closed-form Bessel expression for `qubitTransitionRate Δ Γ₂ ε ω A` when
`Γ₂ ≠ 0`, `ω ≠ 0`, and `A ≠ 0` (so `x = A / ω ≠ 0`), replacing `ω` in the numerator with `1 / ω`.
-/
theorem qubitTransitionRate_closedForm (Δ : ℝ) {Γ₂ : ℝ} (hΓ : Γ₂ ≠ 0) (ε : ℝ)
    {ω : ℝ} (hω : ω ≠ 0) {A : ℝ} (hA : A ≠ 0) :
    (qubitTransitionRate Δ Γ₂ ε ω A : ℂ) =
      (Complex.I * (Real.pi : ℂ) * (Δ : ℂ) ^ 2 / (4 * (ω : ℂ))) *
        (Complex.besselJ (qubitMuPlus Γ₂ ε ω) ((A / ω : ℝ) : ℂ) *
            Complex.besselJ (-qubitMuPlus Γ₂ ε ω) ((A / ω : ℝ) : ℂ) /
            Complex.sin (qubitMuPlus Γ₂ ε ω * Real.pi) -
          Complex.besselJ (qubitMuMinus Γ₂ ε ω) ((A / ω : ℝ) : ℂ) *
            Complex.besselJ (-qubitMuMinus Γ₂ ε ω) ((A / ω : ℝ) : ℂ) /
            Complex.sin (qubitMuMinus Γ₂ ε ω * Real.pi)) := by
  have hx : ((A / ω : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero hA hω)
  rw [qubitTransitionRate_partialFractions Δ hΓ ε hω A,
    tsum_besselJ_sq_div_sub hx (qubitMuPlus_not_int hΓ ε hω),
    tsum_besselJ_sq_div_sub hx (qubitMuMinus_not_int hΓ ε hω)]
  ring

/-- Value of `qubitTransitionRate` at zero drive (`A = 0`): only the `n = 0` term survives. -/
theorem qubitTransitionRate_zero_drive (Δ Γ₂ ε ω : ℝ) :
    qubitTransitionRate Δ Γ₂ ε ω 0 = (Δ ^ 2 / 2) * (Γ₂ / (ε ^ 2 + Γ₂ ^ 2)) := by
  rw [qubitTransitionRate_apply, zero_div]
  have hterm (n : ℤ) : Γ₂ * (Real.besselJ n 0) ^ 2 / ((ε - ω * n) ^ 2 + Γ₂ ^ 2) =
      if n = 0 then Γ₂ / (ε ^ 2 + Γ₂ ^ 2) else 0 := by
    by_cases hn : n = 0
    · subst hn; simp [Real.besselJ_zero]
    · have h0 : Real.besselJ (n : ℝ) 0 = 0 := by
        rw [Real.besselJ_eq_re, Complex.ofReal_zero, Complex.besselJ_zero,
          ite_eq_right_iff.mpr (fun h ↦ absurd (Complex.ofReal_eq_zero.mp h)
            (Int.cast_ne_zero.mpr hn)),
          Complex.zero_re]
      simp [hn, h0]
  simp_rw [hterm, tsum_ite_eq]

private lemma besselJ_zero_one_pos : 0 < Real.besselJ 0 1 := by
  rw [show Real.besselJ (0 : ℝ) 1 =
      Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (1 * Real.sin θ - ((0 : ℤ) : ℝ) * θ) by
    simpa using Real.besselJ_int_eq_integral (0 : ℤ) 1]
  refine mul_pos (inv_pos.mpr Real.pi_pos) ?_
  have hcos1_pos : 0 < Real.cos 1 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hle : (∫ _ in (0 : ℝ)..Real.pi, Real.cos 1) ≤
      ∫ θ in (0 : ℝ)..Real.pi, Real.cos (1 * Real.sin θ - ((0 : ℤ) : ℝ) * θ) := by
    refine intervalIntegral.integral_mono_on Real.pi_pos.le intervalIntegrable_const
      ((by fun_prop : Continuous fun θ : ℝ ↦ Real.cos (1 * Real.sin θ - ((0 : ℤ) : ℝ) * θ)
        ).intervalIntegrable _ _)
      fun θ _ ↦ ?_
    simp only [one_mul, Int.cast_zero, zero_mul, sub_zero]
    rw [← Real.cos_abs (Real.sin θ)]
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _,
      (abs_le.mpr ⟨Real.neg_one_le_sin θ, Real.sin_le_one θ⟩).trans
        (by linarith [Real.pi_gt_three])⟩
      ⟨zero_le_one, by linarith [Real.pi_gt_three]⟩
      (abs_le.mpr ⟨Real.neg_one_le_sin θ, Real.sin_le_one θ⟩)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
  exact lt_of_lt_of_le (mul_pos Real.pi_pos hcos1_pos) hle

private lemma qubitTransitionRate_witness_pos : 0 < qubitTransitionRate 2 1 0 2 2 := by
  have hsum := summable_qubitTransitionRate one_ne_zero 0 2 2
  have hle := hsum.le_tsum (0 : ℤ) fun n _ ↦ by positivity
  simp only [Int.cast_zero, mul_zero, sub_zero, zero_pow two_ne_zero, zero_add, one_mul,
    show (2 : ℝ) / 2 = 1 by norm_num] at hle
  rw [qubitTransitionRate_apply, show (2 : ℝ) / 2 = 1 by norm_num]
  exact mul_pos (by norm_num)
    (lt_of_lt_of_le (sq_pos_of_pos besselJ_zero_one_pos) (by simpa using hle))

/-- Counterexample on `(Δ, Γ₂, ε, ω, A) = (2, 1, 0, 2, 2)` refuting the literal prefactor
`i ω Δ² / 4` of Eq. (24) against the true prefactor `-i Δ² / (4 ω)`. -/
theorem erratum_eq24_counterexample :
    let Δ : ℝ := 2; let Γ₂ : ℝ := 1; let ε : ℝ := 0; let ω : ℝ := 2; let A : ℝ := 2
    (qubitTransitionRate Δ Γ₂ ε ω A : ℂ) ≠
      (Complex.I * (ω : ℂ) * (Δ : ℂ) ^ 2 / 4) *
        ((∑' n : ℤ, (Complex.besselJ n ((A / ω : ℝ) : ℂ)) ^ 2 /
            ((n : ℂ) - qubitMuPlus Γ₂ ε ω)) -
          ∑' n : ℤ, (Complex.besselJ n ((A / ω : ℝ) : ℂ)) ^ 2 /
            ((n : ℂ) - qubitMuMinus Γ₂ ε ω)) := by
  dsimp only
  set S := (∑' n : ℤ, (Complex.besselJ n (((2 / 2 : ℝ) : ℂ))) ^ 2 /
      ((n : ℂ) - qubitMuPlus 1 0 2)) -
    ∑' n : ℤ, (Complex.besselJ n (((2 / 2 : ℝ) : ℂ))) ^ 2 /
      ((n : ℂ) - qubitMuMinus 1 0 2)
  have hrep := qubitTransitionRate_partialFractions 2 one_ne_zero 0 two_ne_zero 2
  change (qubitTransitionRate 2 1 0 2 2 : ℂ) = (-Complex.I * (2 : ℂ) ^ 2 / (4 * (2 : ℂ))) * S
    at hrep
  have hw_pos : 0 < qubitTransitionRate 2 1 0 2 2 := qubitTransitionRate_witness_pos
  have hlit : (Complex.I * ((2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) ^ 2 / 4) * S =
      -(4 : ℂ) * (qubitTransitionRate 2 1 0 2 2 : ℂ) := by
    rw [hrep]
    norm_num
    ring
  intro hbad
  rw [hlit] at hbad
  have h0 : (qubitTransitionRate 2 1 0 2 2 : ℂ) = 0 := by linear_combination hbad / 5
  exact hw_pos.ne' (Complex.ofReal_eq_zero.mp h0)

/-- Counterexample on `(Δ, Γ₂, ε, ω, A) = (2, 1, 0, 2, 2)` refuting the literal prefactor
`i π ω Δ² / 4` of Eq. (25) against the true prefactor `i π Δ² / (4 ω)`. -/
theorem erratum_eq25_counterexample :
    let Δ : ℝ := 2; let Γ₂ : ℝ := 1; let ε : ℝ := 0; let ω : ℝ := 2; let A : ℝ := 2
    (qubitTransitionRate Δ Γ₂ ε ω A : ℂ) ≠
      (Complex.I * (Real.pi : ℂ) * (ω : ℂ) * (Δ : ℂ) ^ 2 / 4) *
        (Complex.besselJ (qubitMuPlus Γ₂ ε ω) ((A / ω : ℝ) : ℂ) *
            Complex.besselJ (-qubitMuPlus Γ₂ ε ω) ((A / ω : ℝ) : ℂ) /
            Complex.sin (qubitMuPlus Γ₂ ε ω * Real.pi) -
          Complex.besselJ (qubitMuMinus Γ₂ ε ω) ((A / ω : ℝ) : ℂ) *
            Complex.besselJ (-qubitMuMinus Γ₂ ε ω) ((A / ω : ℝ) : ℂ) /
            Complex.sin (qubitMuMinus Γ₂ ε ω * Real.pi)) := by
  dsimp only
  set T := Complex.besselJ (qubitMuPlus 1 0 2) ((2 / 2 : ℝ) : ℂ) *
      Complex.besselJ (-qubitMuPlus 1 0 2) ((2 / 2 : ℝ) : ℂ) /
      Complex.sin (qubitMuPlus 1 0 2 * Real.pi) -
    Complex.besselJ (qubitMuMinus 1 0 2) ((2 / 2 : ℝ) : ℂ) *
      Complex.besselJ (-qubitMuMinus 1 0 2) ((2 / 2 : ℝ) : ℂ) /
      Complex.sin (qubitMuMinus 1 0 2 * Real.pi)
  have hrep := qubitTransitionRate_closedForm 2 one_ne_zero 0 two_ne_zero two_ne_zero
  change (qubitTransitionRate 2 1 0 2 2 : ℂ) =
    (Complex.I * (Real.pi : ℂ) * (2 : ℂ) ^ 2 / (4 * (2 : ℂ))) * T at hrep
  have hw_pos : 0 < qubitTransitionRate 2 1 0 2 2 := qubitTransitionRate_witness_pos
  have hlit : (Complex.I * (Real.pi : ℂ) * ((2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) ^ 2 / 4) * T =
      (4 : ℂ) * (qubitTransitionRate 2 1 0 2 2 : ℂ) := by
    rw [hrep]; norm_num; ring
  intro hbad
  rw [hlit] at hbad
  have h0 : (qubitTransitionRate 2 1 0 2 2 : ℂ) = 0 := by linear_combination -hbad / 3
  exact hw_pos.ne' (Complex.ofReal_eq_zero.mp h0)

/-! ### 2. Unalternated Lerch Kernel, Diagonal Regions, and Eq. (29) -/

/-- Piecewise limit kernel `g_μ(u)` of the unalternated Lerch exponential series
`∑_{n ∈ ℤ} exp(i n u) / (n + μ)` on `(-2π, 2π) \ {0}` (Eqs. (27)–(28)). -/
noncomputable def lerchUnaltKernel (μ : ℂ) (u : ℝ) : ℂ :=
  if 0 < u then
    Real.pi / Complex.sin (Real.pi * μ) * Complex.exp (Complex.I * μ * Real.pi) *
      Complex.exp (-Complex.I * μ * u)
  else
    Real.pi / Complex.sin (Real.pi * μ) * Complex.exp (-Complex.I * μ * Real.pi) *
      Complex.exp (-Complex.I * μ * u)

/-- Definitional expansion of `lerchUnaltKernel`. -/
theorem lerchUnaltKernel_def (μ : ℂ) :
    lerchUnaltKernel μ = fun u : ℝ ↦
      if 0 < u then
        Real.pi / Complex.sin (Real.pi * μ) * Complex.exp (Complex.I * μ * Real.pi) *
          Complex.exp (-Complex.I * μ * u)
      else
        Real.pi / Complex.sin (Real.pi * μ) * Complex.exp (-Complex.I * μ * Real.pi) *
          Complex.exp (-Complex.I * μ * u) := by rfl

/-- Applied definitional expansion of `lerchUnaltKernel`. -/
@[simp]
theorem lerchUnaltKernel_apply (μ : ℂ) (u : ℝ) :
    lerchUnaltKernel μ u =
      if 0 < u then
        Real.pi / Complex.sin (Real.pi * μ) * Complex.exp (Complex.I * μ * Real.pi) *
          Complex.exp (-Complex.I * μ * u)
      else
        Real.pi / Complex.sin (Real.pi * μ) * Complex.exp (-Complex.I * μ * Real.pi) *
          Complex.exp (-Complex.I * μ * u) := by rfl

/-- Eq. (27): unalternated Lerch exponential series on `(0, 2π)`. -/
theorem eq27_lerch_pos {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        Complex.exp (Complex.I * n * θ) / ((n : ℂ) + μ))
      atTop (𝓝 (Real.pi / Complex.sin (Real.pi * μ) * Complex.exp (Complex.I * μ * Real.pi) *
        Complex.exp (-Complex.I * μ * θ))) := by
  rw [show Real.pi / Complex.sin (Real.pi * μ) * Complex.exp (Complex.I * μ * Real.pi) *
      Complex.exp (-Complex.I * μ * θ) =
      Real.pi / Complex.sin (Real.pi * μ) * Complex.exp (-Complex.I * μ * (θ - Real.pi)) by
    rw [mul_assoc, ← Complex.exp_add]; congr 2; ring]
  exact (Fourier.tendsto_sum_div_add_mul_cexp_pos hμ hθ).congr fun N ↦
    Finset.sum_congr rfl fun n _ ↦ by ring

/-- Eq. (28): unalternated Lerch exponential series on `(-2π, 0)`. -/
theorem eq28_lerch_neg {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-2 * Real.pi) 0) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        Complex.exp (Complex.I * n * θ) / ((n : ℂ) + μ))
      atTop (𝓝 (Real.pi / Complex.sin (Real.pi * μ) * Complex.exp (-Complex.I * μ * Real.pi) *
        Complex.exp (-Complex.I * μ * θ))) := by
  rw [show Real.pi / Complex.sin (Real.pi * μ) * Complex.exp (-Complex.I * μ * Real.pi) *
      Complex.exp (-Complex.I * μ * θ) =
      Real.pi / Complex.sin (Real.pi * μ) * Complex.exp (-Complex.I * μ * (θ + Real.pi)) by
    rw [mul_assoc, ← Complex.exp_add]; congr 2; ring]
  exact (Fourier.tendsto_sum_div_add_mul_cexp_neg hμ hθ).congr fun N ↦
    Finset.sum_congr rfl fun n _ ↦ by ring

/-- Upper-right subregion `Δ̃_+` in `[-π, π]^2` where `0 < θ + φ` (Figure 3). -/
def tildeDeltaPlus : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | -Real.pi ≤ p.1 ∧ p.1 ≤ Real.pi ∧ -Real.pi ≤ p.2 ∧ p.2 ≤ Real.pi ∧ 0 < p.1 + p.2}

/-- Definitional expansion of `tildeDeltaPlus`. -/
theorem tildeDeltaPlus_def : tildeDeltaPlus = {p : ℝ × ℝ | -Real.pi ≤ p.1 ∧ p.1 ≤ Real.pi ∧
    -Real.pi ≤ p.2 ∧ p.2 ≤ Real.pi ∧ 0 < p.1 + p.2} := by rfl

/-- Membership characterization for `tildeDeltaPlus`. -/
@[simp]
theorem mem_tildeDeltaPlus {p : ℝ × ℝ} : p ∈ tildeDeltaPlus ↔ -Real.pi ≤ p.1 ∧ p.1 ≤ Real.pi ∧
    -Real.pi ≤ p.2 ∧ p.2 ≤ Real.pi ∧ 0 < p.1 + p.2 := by rfl

/-- Lower-left subregion `Δ̃_-` in `[-π, π]^2` where `θ + φ < 0` (Figure 3). -/
def tildeDeltaMinus : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | -Real.pi ≤ p.1 ∧ p.1 ≤ Real.pi ∧ -Real.pi ≤ p.2 ∧ p.2 ≤ Real.pi ∧ p.1 + p.2 < 0}

/-- Definitional expansion of `tildeDeltaMinus`. -/
theorem tildeDeltaMinus_def : tildeDeltaMinus = {p : ℝ × ℝ | -Real.pi ≤ p.1 ∧ p.1 ≤ Real.pi ∧
    -Real.pi ≤ p.2 ∧ p.2 ≤ Real.pi ∧ p.1 + p.2 < 0} := by rfl

/-- Membership characterization for `tildeDeltaMinus`. -/
@[simp]
theorem mem_tildeDeltaMinus {p : ℝ × ℝ} : p ∈ tildeDeltaMinus ↔ -Real.pi ≤ p.1 ∧ p.1 ≤ Real.pi ∧
    -Real.pi ≤ p.2 ∧ p.2 ≤ Real.pi ∧ p.1 + p.2 < 0 := by rfl

private lemma measurableSet_tildeDeltaPlus : MeasurableSet tildeDeltaPlus := by
  have heq : tildeDeltaPlus =
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) ∩
        {p : ℝ × ℝ | 0 < p.1 + p.2} := by
    ext p; simp only [mem_tildeDeltaPlus, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc,
      Set.mem_ofPred_eq, and_assoc]
  rw [heq]
  exact (measurableSet_Icc.prod measurableSet_Icc).inter
    (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))

private lemma measurableSet_tildeDeltaMinus : MeasurableSet tildeDeltaMinus := by
  have heq : tildeDeltaMinus =
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) ∩
        {p : ℝ × ℝ | p.1 + p.2 < 0} := by
    ext p; simp only [mem_tildeDeltaMinus, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc,
      Set.mem_ofPred_eq, and_assoc]
  rw [heq]
  exact (measurableSet_Icc.prod measurableSet_Icc).inter
    (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)

/-- Sign-weighted oscillatory double integral `B_α(x, y)` of Eq. (32):
`4π² B_α(x, y) = ∫_{-π}^π ∫_{-π}^π p_α(θ) p_α(φ) sgn(θ + φ) dθ dφ`. -/
noncomputable def genAngerSignDoubleIntegral {m : ℕ} (α : ℂ) (x y : Fin m → ℂ) : ℂ :=
  (4 * (Real.pi : ℂ) ^ 2)⁻¹ *
    ∫ p in Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi,
      genAngerIntegrand α x y p.1 * genAngerIntegrand α x y p.2 *
        ((SignType.sign (p.1 + p.2) : ℤ) : ℂ)

/-- Definitional expansion of `genAngerSignDoubleIntegral`. -/
theorem genAngerSignDoubleIntegral_def {m : ℕ} (α : ℂ) (x y : Fin m → ℂ) :
    genAngerSignDoubleIntegral α x y = (4 * (Real.pi : ℂ) ^ 2)⁻¹ *
      ∫ p in Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi,
        genAngerIntegrand α x y p.1 * genAngerIntegrand α x y p.2 *
          ((SignType.sign (p.1 + p.2) : ℤ) : ℂ) := by rfl

/-- Applied definitional expansion of `genAngerSignDoubleIntegral`. -/
@[simp]
theorem genAngerSignDoubleIntegral_apply {m : ℕ} (α : ℂ) (x y : Fin m → ℂ) :
    genAngerSignDoubleIntegral α x y = (4 * (Real.pi : ℂ) ^ 2)⁻¹ *
      ∫ p in Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi,
        genAngerIntegrand α x y p.1 * genAngerIntegrand α x y p.2 *
          ((SignType.sign (p.1 + p.2) : ℤ) : ℂ) := by rfl

private lemma continuous_genAngerIntegrand' {m : ℕ} (α : ℂ) (x y : Fin m → ℂ) :
    Continuous (genAngerIntegrand α x y) := by
  rw [genAngerIntegrand_def]
  refine Complex.continuous_exp.comp' (continuous_const.mul ((continuous_const.mul
    Complex.continuous_ofReal).sub ?_))
  rw [genAngerPhase_def]
  exact continuous_finsetSum _ fun k _ ↦ (continuous_const.mul
    (Complex.continuous_ofReal.comp (Real.continuous_sin.comp
      (continuous_const.mul continuous_id)))).add
    (continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))))

private lemma genAngerIntegrand_shift {m : ℕ} (α δ : ℂ) (x y : Fin m → ℂ) (θ : ℝ) :
    genAngerIntegrand (α + δ) x y θ =
      Complex.exp (Complex.I * δ * θ) * genAngerIntegrand α x y θ := by
  rw [genAngerIntegrand_apply, genAngerIntegrand_apply,
    show Complex.I * ((α + δ) * (θ : ℂ) - genAngerPhase x y θ) =
      Complex.I * δ * θ + Complex.I * (α * (θ : ℂ) - genAngerPhase x y θ) by ring,
    Complex.exp_add]

private lemma norm_genAngerIntegrand_bound {m : ℕ} (α : ℂ) (x y : Fin m → ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, ‖genAngerIntegrand α x y θ‖ ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_genAngerIntegrand' α x y).continuousOn
  exact ⟨max K 0, le_max_right _ _, fun θ hθ ↦ (hK θ hθ).trans (le_max_left _ _)⟩

private lemma summable_norm_genAnger_div {m : ℕ} (μ : ℂ) (x y : Fin m → ℂ) :
    Summable fun n : ℤ ↦ ‖genAnger (n : ℂ) x y / ((n : ℂ) + μ)‖ := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := genAnger_int_norm_le x y 2
  let R : ℤ := Nat.ceil (‖μ‖ + 1)
  let S : Finset ℤ := Finset.Icc (-R) R
  have h0S : (0 : ℤ) ∈ S := Finset.mem_Icc.mpr ⟨neg_nonpos.mpr (by positivity), by positivity⟩
  let D : ℝ := max 1 (S.sup' ⟨0, h0S⟩ fun n : ℤ ↦ ‖((n : ℂ) + μ)⁻¹‖)
  have hD (n : ℤ) : ‖((n : ℂ) + μ)⁻¹‖ ≤ D := by
    by_cases hn : n ∈ S
    · exact (Finset.le_sup' (fun k : ℤ ↦ ‖((k : ℂ) + μ)⁻¹‖) hn).trans (le_max_right _ _)
    · have hgt : ‖μ‖ + 1 < |(n : ℝ)| := by
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
        have hR : ‖μ‖ + 1 ≤ (R : ℝ) := Nat.le_ceil _
        rcases hn with hlt | hgt'
        · have : (n : ℝ) < -(R : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith [norm_nonneg μ])]; linarith
        · have : (R : ℝ) < (n : ℝ) := by exact_mod_cast hgt'
          rw [abs_of_nonneg (by linarith [norm_nonneg μ])]; linarith
      have hlow : 1 ≤ ‖(n : ℂ) + μ‖ := by
        have h := norm_sub_norm_le ((n : ℂ)) (-μ)
        rw [sub_neg_eq_add, norm_neg, Complex.norm_intCast] at h; linarith
      rw [norm_inv]
      exact (inv_le_one_of_one_le₀ hlow).trans (le_max_left _ _)
  have hdom : Summable fun n : ℤ ↦
      D * C₂ / (n : ℝ) ^ 2 + (if n = 0 then D * ‖genAnger 0 x y‖ else 0) :=
    ((Real.summable_one_div_int_pow.mpr one_lt_two).mul_left (D * C₂) |>.congr fun n ↦ by
      ring).add (summable_of_ne_finset_zero (s := ({0} : Finset ℤ)) fun n hn ↦ by
        simp at hn; simp [hn])
  refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [div_eq_mul_inv, norm_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Int.cast_zero, ↓reduceIte, zero_pow two_ne_zero, div_zero, zero_add]
    exact (mul_le_mul_of_nonneg_left (by simpa using hD 0) (norm_nonneg (genAnger 0 x y))).trans_eq
      (mul_comm _ _)
  · simp only [hn, ↓reduceIte, add_zero]
    have hsq : ((n : ℝ) ^ 2) = (|(n : ℤ)| : ℝ) ^ 2 := by
      exact (sq_abs (n : ℝ)).symm
    rw [show D * C₂ / (n : ℝ) ^ 2 = D * (C₂ / (|(n : ℤ)| : ℝ) ^ 2) by rw [hsq]; ring]
    exact (mul_le_mul (hC₂ n hn) (hD n) (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _)

private lemma summable_norm_genAnger_sq_div_aux {m : ℕ} (μ : ℂ) (x y : Fin m → ℂ) :
    Summable fun n : ℤ ↦ ‖genAnger (n : ℂ) x y ^ 2 / ((n : ℂ) + μ)‖ := by
  obtain ⟨M, _, hM⟩ := norm_genAngerIntegrand_bound (0 : ℂ) x y
  have h_unif (n : ℤ) : ‖genAnger (n : ℂ) x y‖ ≤ M := by
    rw [genAnger_apply, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    have hle : (-Real.pi : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
    have hint := (intervalIntegral.norm_integral_le_integral_norm hle).trans
      (intervalIntegral.integral_mono_on hle
        ((continuous_genAngerIntegrand' _ _ _).norm.intervalIntegrable _ _)
        (intervalIntegrable_const (μ := volume) (c := M)) fun θ hθ ↦ by
          rw [genAngerIntegrand_apply, show Complex.I * ((n : ℂ) * θ - genAngerPhase x y θ) =
              Complex.I * (n : ℂ) * θ + Complex.I * (0 * θ - genAngerPhase x y θ) by ring,
            Complex.exp_add, norm_mul,
            show Complex.I * (n : ℂ) * (θ : ℂ) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, ← genAngerIntegrand_apply]
          exact hM θ hθ)
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show Real.pi - -Real.pi = 2 * Real.pi by ring] at hint
    exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq
      (by field_simp [Real.pi_ne_zero])
  refine ((summable_norm_genAnger_div μ x y).mul_left M).of_norm_bounded fun n ↦ ?_
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_div, norm_pow, sq, mul_div_assoc, norm_div]
  exact mul_le_mul_of_nonneg_right (h_unif n) (by positivity)

/-- Summability of `∑_{n ∈ ℤ} A_n(x, y)² / (n + μ)` for `μ ∉ ℤ`. -/
theorem summable_genAnger_sq_div {m : ℕ} (μ : ℂ) (_hμ : ∀ k : ℤ, μ ≠ k) (x y : Fin m → ℂ) :
    Summable fun n : ℤ ↦ genAnger (n : ℂ) x y ^ 2 / ((n : ℂ) + μ) :=
  (summable_norm_genAnger_sq_div_aux μ x y).of_norm

private lemma sum_Icc_neg_to_pos' (f : ℤ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N, f n =
      f 0 + (∑ k ∈ Finset.Icc 1 N, f k) + ∑ k ∈ Finset.Icc 1 N, f (-(k : ℤ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ) = insert (-((N + 1 : ℕ) : ℤ))
        (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) N)) by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 N),
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 N)]
    push_cast; ring

private lemma ae_cos_add_sub_pi_ne_neg_one (θ : ℝ) :
    ∀ᵐ φ ∂volume, Real.cos (φ + θ - Real.pi) ≠ -1 := by
  have hsub : {φ : ℝ | Real.cos (φ + θ - Real.pi) = -1} ⊆
      Set.range (fun k : ℤ ↦ ((2 * k + 2 : ℤ) : ℝ) * Real.pi - θ) := by
    intro φ hφ; rw [Set.mem_ofPred_eq] at hφ
    have hsq : Real.cos (φ + θ - Real.pi) = 2 * Real.cos ((φ + θ - Real.pi) / 2) ^ 2 - 1 := by
      conv_lhs => rw [show φ + θ - Real.pi = 2 * ((φ + θ - Real.pi) / 2) by ring, Real.cos_two_mul]
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp (sq_eq_zero_iff.mp (by linarith))
    refine ⟨k, ?_⟩
    push_cast; linarith
  rw [ae_iff]; simp only [not_not]; exact ((Set.countable_range _).mono hsub).measure_zero volume

private lemma genAnger_sq_inner_interchange {m : ℕ} (μ : ℂ) (hμ : ∀ k : ℤ, μ ≠ k)
    (x y : Fin m → ℂ) {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    ∑' n : ℤ, Complex.exp (Complex.I * n * θ) * genAnger (n : ℂ) x y / ((n : ℂ) + μ) =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ φ in (-Real.pi)..Real.pi,
        genAngerIntegrand 0 x y φ * lerchUnaltKernel μ (φ + θ) := by
  let a : ℤ → ℂ := fun n ↦ Complex.exp (Complex.I * n * θ) * genAnger (n : ℂ) x y / ((n : ℂ) + μ)
  have ha_sum : Summable a :=
    ((summable_norm_genAnger_div μ x y).congr fun n ↦ by
      dsimp [a]; rw [mul_div_assoc, norm_mul,
        show Complex.I * (n : ℂ) * (θ : ℂ) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]).of_norm
  let G : ℕ → ℝ → ℂ := fun N φ ↦ (2 * (Real.pi : ℂ))⁻¹ * genAngerIntegrand 0 x y φ *
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
      Complex.exp (Complex.I * n * ((φ + θ : ℝ) : ℂ)) / ((n : ℂ) + μ)
  have hpart_int (N : ℕ) : ∑ n ∈ Finset.Icc (-(N : ℤ)) N, a n =
      ∫ φ in (-Real.pi)..Real.pi, G N φ := by
    have hint_n (n : ℤ) : a n = ∫ φ in (-Real.pi)..Real.pi,
        (2 * (Real.pi : ℂ))⁻¹ * genAngerIntegrand 0 x y φ *
          (Complex.exp (Complex.I * n * ((φ + θ : ℝ) : ℂ)) / ((n : ℂ) + μ)) := by
      rw [show a n = (Complex.exp (Complex.I * n * θ) / ((n : ℂ) + μ) *
              (2 * (Real.pi : ℂ))⁻¹) *
            ∫ φ in (-Real.pi)..Real.pi, genAngerIntegrand (n : ℂ) x y φ by
          rw [mul_assoc, ← genAnger_apply]; dsimp [a]; ring,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      rw [show genAngerIntegrand (n : ℂ) x y φ =
            Complex.exp (Complex.I * (n : ℂ) * φ) * genAngerIntegrand 0 x y φ by
          simpa using genAngerIntegrand_shift 0 (n : ℂ) x y φ,
        show Complex.I * (n : ℂ) * ((φ + θ : ℝ) : ℂ) =
          Complex.I * (n : ℂ) * θ + Complex.I * (n : ℂ) * φ by push_cast; ring, Complex.exp_add]
      ring
    simp_rw [hint_n]; rw [← intervalIntegral.integral_finsetSum]
    · exact intervalIntegral.integral_congr fun φ _ ↦ by dsimp [G]; rw [Finset.mul_sum]
    · exact fun n _ ↦ ((continuous_const.mul (continuous_genAngerIntegrand' 0 x y)).mul
        ((Complex.continuous_exp.comp' (by fun_prop)).div_const _)).intervalIntegrable _ _
  obtain ⟨K₀, _, hK₀⟩ := norm_genAngerIntegrand_bound (0 : ℂ) x y
  let K : ℝ := (2 * Real.pi)⁻¹ * K₀
  let Cμ : ℝ := ‖μ⁻¹‖ + (8 + 2 * Real.pi + 2 * Real.log 2 + Fourier.lerchRemainderNormSum μ +
    Fourier.lerchRemainderNormSum (-μ))
  let bound : ℝ → ℝ := fun φ ↦ K * (|Real.log (1 + Real.cos (φ + θ - Real.pi)) + Real.log 2| + Cμ)
  have hbound_int : IntervalIntegrable bound volume (-Real.pi) Real.pi := by
    have hsh := (Fourier.intervalIntegrable_abs_log_one_add_cos (-Real.pi + (θ - Real.pi))
      (Real.pi + (θ - Real.pi))).comp_add_right (θ - Real.pi)
    simp only [add_sub_cancel_right] at hsh
    exact ((hsh.congr fun φ ↦ by simp [add_sub_assoc]).add intervalIntegrable_const).const_mul K
  have hG_meas (N : ℕ) :
      AEStronglyMeasurable (G N) (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) :=
    ((continuous_const.mul (continuous_genAngerIntegrand' 0 x y)).mul (continuous_finsetSum _
      fun n _ ↦ (Complex.continuous_exp.comp' (by fun_prop)).div_const _)).aestronglyMeasurable
  have hG_bound (N : ℕ) : ∀ᵐ φ ∂volume, φ ∈ Set.uIoc (-Real.pi) Real.pi → ‖G N φ‖ ≤ bound φ :=
    (ae_cos_add_sub_pi_ne_neg_one θ).mono fun φ hcos hφ ↦ by
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hφ
      have hK_φ : ‖(2 * (Real.pi : ℂ))⁻¹ * genAngerIntegrand 0 x y φ‖ ≤ K := by
        rw [norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le]
        exact mul_le_mul_of_nonneg_left (hK₀ φ ⟨by linarith [hφ.1], hφ.2⟩) (by positivity)
      have h_id (n : ℤ) : Complex.exp (Complex.I * n * ((φ + θ : ℝ) : ℂ)) / ((n : ℂ) + μ) =
          (-1 : ℂ) ^ n / ((n : ℂ) + μ) *
            Complex.exp (Complex.I * n * ((φ + θ - Real.pi : ℝ) : ℂ)) := by
        rw [show Complex.I * (n : ℂ) * ((φ + θ : ℝ) : ℂ) =
            Complex.I * (n : ℂ) * ((Real.pi : ℂ)) +
            Complex.I * (n : ℂ) * ((φ + θ - Real.pi : ℝ) : ℂ) by push_cast; ring,
          Complex.exp_add, show Complex.I * (n : ℂ) * (Real.pi : ℂ) =
            (n : ℂ) * ((Real.pi : ℂ) * Complex.I) by ring,
          Complex.exp_int_mul, Complex.exp_pi_mul_I]; ring
      have hsplit := sum_Icc_neg_to_pos' (fun n : ℤ ↦ (-1 : ℂ) ^ n / ((n : ℂ) + μ) *
        Complex.exp (Complex.I * n * ((φ + θ - Real.pi : ℝ) : ℂ))) N
      simp only [Int.cast_zero, zero_add, zpow_zero, zero_mul, mul_zero, Complex.exp_zero,
        mul_one, one_div, zpow_natCast, Int.cast_natCast, Int.cast_neg] at hsplit
      have hp := Fourier.norm_sum_pos_neg_one_pow_div_add_mul_cexp_le_of_cos_ne hμ N hcos
      have hn := Fourier.norm_sum_neg_neg_one_pow_div_add_mul_cexp_le_of_cos_ne hμ N hcos
      simp only [Int.cast_natCast] at hn
      dsimp [G, bound]
      rw [Finset.sum_congr rfl fun n _ ↦ h_id n, norm_mul]
      refine mul_le_mul hK_φ (hsplit ▸ (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _)
        le_rfl).trans (by dsimp [Cμ]; linarith))) (norm_nonneg _) (by positivity)
  have hG_lim : ∀ᵐ φ ∂volume, φ ∈ Set.uIoc (-Real.pi) Real.pi → Tendsto (fun N : ℕ ↦ G N φ)
      atTop (𝓝 ((2 * (Real.pi : ℂ))⁻¹ * genAngerIntegrand 0 x y φ *
        lerchUnaltKernel μ (φ + θ))) := by
    have hae : ∀ᵐ φ ∂volume, φ ∉ ({-Real.pi, Real.pi, -θ} : Set ℝ) := by
      rw [ae_iff]; simp only [not_not]
      exact (by simp : ({-Real.pi, Real.pi, -θ} : Set ℝ).Countable).measure_zero _
    refine hae.mono fun φ hnot hφ ↦ ?_
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hφ
    obtain ⟨hne1, hne2, hne3⟩ : φ ≠ -Real.pi ∧ φ ≠ Real.pi ∧ φ ≠ -θ := by simpa [not_or] using hnot
    have hφ_Ioo : φ ∈ Set.Ioo (-Real.pi) Real.pi :=
      ⟨lt_of_le_of_ne (by linarith [hφ.1]) hne1.symm, lt_of_le_of_ne hφ.2 hne2⟩
    have hsum_ne : φ + θ ≠ 0 := fun h ↦ hne3 (eq_neg_of_add_eq_zero_left h)
    have htend_ker : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
          Complex.exp (Complex.I * n * ((φ + θ : ℝ) : ℂ)) / ((n : ℂ) + μ))
        atTop (𝓝 (lerchUnaltKernel μ (φ + θ))) := by
      rcases lt_or_gt_of_ne hsum_ne with hlt | hgt
      · rw [lerchUnaltKernel_apply, ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hlt.le h).elim)]
        exact eq28_lerch_neg hμ ⟨by linarith [hφ_Ioo.1, hθ.1], hlt⟩
      · rw [lerchUnaltKernel_apply, ite_eq_left_iff.mpr (fun h ↦ (h hgt).elim)]
        exact eq27_lerch_pos hμ ⟨hgt, by linarith [hφ_Ioo.2, hθ.2]⟩
    simpa [G] using tendsto_const_nhds.mul htend_ker
  have htend := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    bound (.of_forall hG_meas) (.of_forall hG_bound) hbound_int hG_lim
  simp_rw [← hpart_int] at htend
  rw [← intervalIntegral.integral_const_mul]
  have heq_lim : (∫ φ in (-Real.pi)..Real.pi, (2 * (Real.pi : ℂ))⁻¹ *
        (genAngerIntegrand 0 x y φ * lerchUnaltKernel μ (φ + θ))) =
      ∫ φ in (-Real.pi)..Real.pi,
        (2 * (Real.pi : ℂ))⁻¹ * genAngerIntegrand 0 x y φ * lerchUnaltKernel μ (φ + θ) :=
    intervalIntegral.integral_congr fun φ _ ↦ by ring
  rw [heq_lim]
  exact tendsto_nhds_unique (tendsto_Icc_neg_to_pos_of_hasSum' ha_sum.hasSum) htend

/-- Double-integral representation (Eq. (29)) of `∑_{n ∈ ℤ} A_n(x, y)² / (n + μ)`. -/
theorem genAnger_sq_lercheNewberger_eq29 {m : ℕ} (μ : ℂ) (hμ : ∀ k : ℤ, μ ≠ k)
    (x y : Fin m → ℂ) :
    ∑' n : ℤ, genAnger (n : ℂ) x y ^ 2 / ((n : ℂ) + μ) =
      (4 * (Real.pi : ℂ) ^ 2)⁻¹ *
        ∫ p in Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi,
          lerchUnaltKernel μ (p.2 + p.1) *
            genAngerIntegrand 0 x y p.1 * genAngerIntegrand 0 x y p.2 := by
  obtain ⟨K₀, _, hK₀⟩ := norm_genAngerIntegrand_bound (0 : ℂ) x y
  let K : ℝ := (2 * Real.pi)⁻¹ * K₀
  let c : ℤ → ℝ → ℂ := fun n θ ↦ (2 * (Real.pi : ℂ))⁻¹ * genAngerIntegrand 0 x y θ *
    (Complex.exp (Complex.I * n * θ) * genAnger (n : ℂ) x y / ((n : ℂ) + μ))
  have hnorm_bound (n : ℤ) : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (-Real.pi) Real.pi →
      ‖c n θ‖ ≤ K * ‖genAnger (n : ℂ) x y / ((n : ℂ) + μ)‖ := ae_of_all _ fun θ hθ ↦ by
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
    dsimp [c]; rw [norm_mul, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_div_assoc, norm_mul,
      show Complex.I * (n : ℂ) * (θ : ℂ) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hK₀ θ ⟨by linarith [hθ.1], hθ.2⟩) (by positivity)) (norm_nonneg _)
  have hs_n : Summable fun n : ℤ ↦ ‖genAnger (n : ℂ) x y / ((n : ℂ) + μ)‖ :=
    summable_norm_genAnger_div μ x y
  have hs_θ (θ : ℝ) : Summable fun n : ℤ ↦
      Complex.exp (Complex.I * n * θ) * genAnger (n : ℂ) x y / ((n : ℂ) + μ) :=
    (hs_n.congr fun n ↦ by
      rw [mul_div_assoc, norm_mul, show Complex.I * (n : ℂ) * (θ : ℂ) =
        (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]).of_norm
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence (F := c)
    (fun n _ ↦ K * ‖genAnger (n : ℂ) x y / ((n : ℂ) + μ)‖)
    (fun n ↦ ((continuous_const.mul (continuous_genAngerIntegrand' 0 x y)).mul
      (((Complex.continuous_exp.comp' (by fun_prop)).mul
        continuous_const).div_const _)).aestronglyMeasurable)
    hnorm_bound (ae_of_all _ fun _ _ ↦ hs_n.mul_left K) intervalIntegrable_const
    (ae_of_all _ fun θ _ ↦ (hs_θ θ).hasSum.mul_left _)
  have htsum_eq : ∑' n : ℤ, genAnger (n : ℂ) x y ^ 2 / ((n : ℂ) + μ) =
      ∫ θ in (-Real.pi)..Real.pi, (2 * (Real.pi : ℂ))⁻¹ * genAngerIntegrand 0 x y θ *
        ∑' n : ℤ, Complex.exp (Complex.I * n * θ) * genAnger (n : ℂ) x y / ((n : ℂ) + μ) := by
    refine (hdom.congr_fun fun n ↦ ?_).tsum_eq
    have hc_eq (θ : ℝ) : c n θ = (genAnger (n : ℂ) x y / ((n : ℂ) + μ) *
        (2 * (Real.pi : ℂ))⁻¹) * genAngerIntegrand (n : ℂ) x y θ := by
      dsimp [c]
      have hsh : Complex.exp (Complex.I * (n : ℂ) * θ) * genAngerIntegrand 0 x y θ =
          genAngerIntegrand (n : ℂ) x y θ := by
        simpa using (genAngerIntegrand_shift 0 (n : ℂ) x y θ).symm
      calc (2 * (Real.pi : ℂ))⁻¹ * genAngerIntegrand 0 x y θ *
            (Complex.exp (Complex.I * n * θ) * genAnger (n : ℂ) x y / ((n : ℂ) + μ))
          = (genAnger (n : ℂ) x y / ((n : ℂ) + μ) * (2 * (Real.pi : ℂ))⁻¹) *
              (Complex.exp (Complex.I * (n : ℂ) * θ) * genAngerIntegrand 0 x y θ) := by ring
        _ = (genAnger (n : ℂ) x y / ((n : ℂ) + μ) * (2 * (Real.pi : ℂ))⁻¹) *
              genAngerIntegrand (n : ℂ) x y θ := by rw [hsh]
    simp_rw [hc_eq, intervalIntegral.integral_const_mul, mul_assoc _ (2 * (Real.pi : ℂ))⁻¹,
      ← genAnger_apply]; ring
  rw [htsum_eq]
  have hle : (-Real.pi : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
  let S2 : Set (ℝ × ℝ) := Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi
  let F : ℝ × ℝ → ℂ := fun p ↦
    lerchUnaltKernel μ (p.2 + p.1) * genAngerIntegrand 0 x y p.1 * genAngerIntegrand 0 x y p.2
  have hK_meas : Measurable (lerchUnaltKernel μ) := by
    rw [lerchUnaltKernel_def]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (measurable_const.mul (Complex.continuous_exp.measurable.comp (by fun_prop)))
      (measurable_const.mul (Complex.continuous_exp.measurable.comp (by fun_prop)))
  have hF_meas : AEStronglyMeasurable F volume :=
    (((hK_meas.comp (measurable_snd.add measurable_fst)).mul
      ((continuous_genAngerIntegrand' 0 x y).measurable.comp measurable_fst)).mul
      ((continuous_genAngerIntegrand' 0 x y).measurable.comp measurable_snd)).aestronglyMeasurable
  let BK : ℝ := ‖Real.pi / Complex.sin (Real.pi * μ)‖ * Real.exp (‖μ‖ * (3 * Real.pi))
  have hF_int : IntegrableOn F S2 volume := by
    refine Measure.integrableOn_of_bounded ((isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
      hF_meas (M := BK * K₀ * K₀) ((ae_restrict_mem (measurableSet_Icc.prod
        measurableSet_Icc)).mono fun p hp ↦ ?_)
    simp only [Set.mem_prod, Set.mem_Icc] at hp
    have hu_abs : |p.2 + p.1| ≤ 2 * Real.pi := abs_le.mpr ⟨by linarith, by linarith⟩
    have hexp_le (v : ℝ) (hv : |v| ≤ 3 * Real.pi) :
        ‖Complex.exp (-Complex.I * μ * v)‖ ≤ Real.exp (‖μ‖ * (3 * Real.pi)) := by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
      simpa [norm_mul, Complex.norm_real] using mul_le_mul_of_nonneg_left hv (norm_nonneg μ)
    have hK_le : ‖lerchUnaltKernel μ (p.2 + p.1)‖ ≤ BK := by
      rw [lerchUnaltKernel_apply]; split_ifs
      · rw [mul_assoc (Real.pi / Complex.sin (Real.pi * μ)) (Complex.exp _) (Complex.exp _),
          ← Complex.exp_add, norm_mul,
          show Complex.I * μ * (Real.pi : ℂ) + -Complex.I * μ * ((p.2 + p.1 : ℝ) : ℂ) =
            -Complex.I * μ * (((p.2 + p.1) - Real.pi : ℝ) : ℂ) by push_cast; ring]
        exact mul_le_mul_of_nonneg_left (hexp_le _ ((abs_sub _ _).trans
          (by rw [abs_of_pos Real.pi_pos]; linarith))) (norm_nonneg _)
      · rw [mul_assoc (Real.pi / Complex.sin (Real.pi * μ)) (Complex.exp _) (Complex.exp _),
          ← Complex.exp_add, norm_mul,
          show -Complex.I * μ * (Real.pi : ℂ) + -Complex.I * μ * ((p.2 + p.1 : ℝ) : ℂ) =
            -Complex.I * μ * (((p.2 + p.1) + Real.pi : ℝ) : ℂ) by push_cast; ring]
        exact mul_le_mul_of_nonneg_left (hexp_le _ ((abs_add_le _ _).trans
          (by rw [abs_of_pos Real.pi_pos]; linarith))) (norm_nonneg _)
    dsimp [F]; rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul hK_le (hK₀ p.1 hp.1) (norm_nonneg _) (by positivity))
      (hK₀ p.2 hp.2) (norm_nonneg _) (by positivity)
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod F hF_int,
    ← MeasureTheory.integral_const_mul, MeasureTheory.integral_Icc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  rw [genAnger_sq_inner_interchange μ hμ x y hθ, intervalIntegral.integral_of_le hle,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have h4pi : (2 * (Real.pi : ℂ))⁻¹ * (2 * (Real.pi : ℂ))⁻¹ = (4 * (Real.pi : ℂ) ^ 2)⁻¹ := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]; ring
  rw [mul_assoc ((2 * (Real.pi : ℂ))⁻¹) (genAngerIntegrand 0 x y θ),
    mul_left_comm (genAngerIntegrand 0 x y θ) ((2 * (Real.pi : ℂ))⁻¹),
    ← mul_assoc ((2 * (Real.pi : ℂ))⁻¹) ((2 * (Real.pi : ℂ))⁻¹), h4pi]
  congr 1
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun φ _ ↦ ?_
  dsimp [F]; ring

/-! ### 3. Subregion Split, Repaired Eq. (33), and Counterexample -/

private lemma sin_pi_mul_ne_zero' {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) :
    Complex.sin (Real.pi * μ) ≠ 0 := fun h ↦ by
  rcases Complex.sin_eq_zero_iff.mp h with ⟨k, hk⟩
  exact hμ k (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    (hk.trans (mul_comm _ _)))

private lemma volume_prod_diag_eq_zero :
    (volume.prod volume) {p : ℝ × ℝ | p.1 + p.2 = 0} = 0 := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 = 0} :=
    measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const
  rw [Measure.prod_apply hm]
  have hslice (x : ℝ) : volume {y : ℝ | x + y = 0} = 0 := by
    rw [show {y : ℝ | x + y = 0} = {-x} by ext y; exact add_eq_zero_iff_eq_neg',
      Real.volume_singleton]
  simp [hslice]

private lemma integrableOn_genAngerIntegrand_prod {m : ℕ} (α : ℂ) (x y : Fin m → ℂ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ genAngerIntegrand α x y p.1 * genAngerIntegrand α x y p.2)
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) volume :=
  (((continuous_genAngerIntegrand' α x y).comp continuous_fst).mul
    ((continuous_genAngerIntegrand' α x y).comp continuous_snd)).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)

/-- Eq. (30): subregion splitting of `∑_{n ∈ ℤ} A_n(x, y)² / (n + μ)` over `Δ̃_±`. -/
theorem genAnger_sq_lercheNewberger_eq30 {m : ℕ} (μ : ℂ) (hμ : ∀ k : ℤ, μ ≠ k)
    (x y : Fin m → ℂ) :
    ∑' n : ℤ, genAnger (n : ℂ) x y ^ 2 / ((n : ℂ) + μ) =
      (1 / (4 * (Real.pi : ℂ) * Complex.sin (Real.pi * μ))) *
        (Complex.exp (Complex.I * μ * Real.pi) *
            (∫ p in tildeDeltaPlus,
              genAngerIntegrand (-μ) x y p.1 * genAngerIntegrand (-μ) x y p.2) +
          Complex.exp (-Complex.I * μ * Real.pi) *
            (∫ p in tildeDeltaMinus,
              genAngerIntegrand (-μ) x y p.1 * genAngerIntegrand (-μ) x y p.2)) := by
  let S : Set (ℝ × ℝ) := Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi
  let P : ℝ × ℝ → ℂ := fun p ↦ genAngerIntegrand (-μ) x y p.1 * genAngerIntegrand (-μ) x y p.2
  have hP_int : IntegrableOn P S volume := integrableOn_genAngerIntegrand_prod (-μ) x y
  have hdiag : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 + p.2 ≠ 0 :=
    ae_iff.mpr (by simpa [Measure.volume_eq_prod] using volume_prod_diag_eq_zero)
  have hae : ∀ᵐ p : ℝ × ℝ ∂volume, p ∈ S →
      lerchUnaltKernel μ (p.2 + p.1) * genAngerIntegrand 0 x y p.1 *
          genAngerIntegrand 0 x y p.2 =
        (Real.pi / Complex.sin (Real.pi * μ)) *
          (Complex.exp (Complex.I * μ * Real.pi) * tildeDeltaPlus.indicator P p +
            Complex.exp (-Complex.I * μ * Real.pi) * tildeDeltaMinus.indicator P p) := by
    refine hdiag.mono fun p hne hpS ↦ ?_
    have hP_eq : Complex.exp (-Complex.I * μ * ((p.2 + p.1 : ℝ) : ℂ)) *
        genAngerIntegrand 0 x y p.1 * genAngerIntegrand 0 x y p.2 = P p := by
      dsimp [P]
      nth_rw 1 [← zero_add (-μ)]
      nth_rw 2 [← zero_add (-μ)]
      rw [genAngerIntegrand_shift 0 (-μ) x y p.1, genAngerIntegrand_shift 0 (-μ) x y p.2,
        show -Complex.I * μ * ((p.2 + p.1 : ℝ) : ℂ) =
          Complex.I * (-μ) * p.1 + Complex.I * (-μ) * p.2 by push_cast; ring, Complex.exp_add]
      ring
    rcases lt_or_gt_of_ne (fun h : p.2 + p.1 = 0 ↦ hne (by linarith)) with hlt | hgt
    · rw [lerchUnaltKernel_apply, ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hlt.le h).elim),
        Set.indicator_of_notMem (s := tildeDeltaPlus) (fun h ↦ by linarith [h.2.2.2.2]),
        Set.indicator_of_mem (s := tildeDeltaMinus)
          ⟨hpS.1.1, hpS.1.2, hpS.2.1, hpS.2.2, by linarith⟩,
        mul_zero, zero_add,
        show Real.pi / Complex.sin (Real.pi * μ) * Complex.exp (-Complex.I * μ * Real.pi) *
            Complex.exp (-Complex.I * μ * ((p.2 + p.1 : ℝ) : ℂ)) *
            genAngerIntegrand 0 x y p.1 * genAngerIntegrand 0 x y p.2 =
          (Real.pi / Complex.sin (Real.pi * μ) * Complex.exp (-Complex.I * μ * Real.pi)) *
            (Complex.exp (-Complex.I * μ * ((p.2 + p.1 : ℝ) : ℂ)) *
              genAngerIntegrand 0 x y p.1 * genAngerIntegrand 0 x y p.2) by ring,
        hP_eq]; ring
    · rw [lerchUnaltKernel_apply, ite_eq_left_iff.mpr (fun h ↦ (h hgt).elim),
        Set.indicator_of_mem (s := tildeDeltaPlus)
          ⟨hpS.1.1, hpS.1.2, hpS.2.1, hpS.2.2, by linarith⟩,
        Set.indicator_of_notMem (s := tildeDeltaMinus) (fun h ↦ by linarith [h.2.2.2.2]),
        mul_zero, add_zero,
        show Real.pi / Complex.sin (Real.pi * μ) * Complex.exp (Complex.I * μ * Real.pi) *
            Complex.exp (-Complex.I * μ * ((p.2 + p.1 : ℝ) : ℂ)) *
            genAngerIntegrand 0 x y p.1 * genAngerIntegrand 0 x y p.2 =
          (Real.pi / Complex.sin (Real.pi * μ) * Complex.exp (Complex.I * μ * Real.pi)) *
            (Complex.exp (-Complex.I * μ * ((p.2 + p.1 : ℝ) : ℂ)) *
              genAngerIntegrand 0 x y p.1 * genAngerIntegrand 0 x y p.2) by ring,
        hP_eq]; ring
  have hI1 : IntegrableOn (fun p ↦ Complex.exp (Complex.I * μ * Real.pi) *
      tildeDeltaPlus.indicator P p) S volume :=
    (hP_int.indicator measurableSet_tildeDeltaPlus).const_mul _
  have hI2 : IntegrableOn (fun p ↦ Complex.exp (-Complex.I * μ * Real.pi) *
      tildeDeltaMinus.indicator P p) S volume :=
    (hP_int.indicator measurableSet_tildeDeltaMinus).const_mul _
  have hsub1 : tildeDeltaPlus ⊆ S := fun p hp ↦ ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2.1⟩⟩
  have hsub2 : tildeDeltaMinus ⊆ S := fun p hp ↦ ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2.1⟩⟩
  rw [genAnger_sq_lercheNewberger_eq29 μ hμ x y,
    MeasureTheory.setIntegral_congr_ae (measurableSet_Icc.prod measurableSet_Icc) hae,
    MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add hI1 hI2, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul,
    MeasureTheory.setIntegral_indicator measurableSet_tildeDeltaPlus,
    Set.inter_eq_self_of_subset_right hsub1,
    MeasureTheory.setIntegral_indicator measurableSet_tildeDeltaMinus,
    Set.inter_eq_self_of_subset_right hsub2]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  dsimp only [P]
  field_simp [hpi, sin_pi_mul_ne_zero' hμ]

/-- Eq. (31): sum of the `Δ̃_+` and `Δ̃_-` integrals equals `4 π² A_{-μ}(x, y)²`. -/
theorem tildeDelta_sum_integral {m : ℕ} (μ : ℂ) (x y : Fin m → ℂ) :
    (∫ p in tildeDeltaPlus,
        genAngerIntegrand (-μ) x y p.1 * genAngerIntegrand (-μ) x y p.2) +
      (∫ p in tildeDeltaMinus,
        genAngerIntegrand (-μ) x y p.1 * genAngerIntegrand (-μ) x y p.2) =
      4 * (Real.pi : ℂ) ^ 2 * genAnger (-μ) x y ^ 2 := by
  let S : Set (ℝ × ℝ) := Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi
  let P : ℝ × ℝ → ℂ := fun p ↦ genAngerIntegrand (-μ) x y p.1 * genAngerIntegrand (-μ) x y p.2
  have hP_int : IntegrableOn P S volume := integrableOn_genAngerIntegrand_prod (-μ) x y
  have hdiag : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 + p.2 ≠ 0 :=
    ae_iff.mpr (by simpa [Measure.volume_eq_prod] using volume_prod_diag_eq_zero)
  have hae : ∀ᵐ p : ℝ × ℝ ∂volume, p ∈ S →
      tildeDeltaPlus.indicator P p + tildeDeltaMinus.indicator P p = P p :=
    hdiag.mono fun p hne hpS ↦ by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [Set.indicator_of_notMem (s := tildeDeltaPlus) (fun h ↦ by linarith [h.2.2.2.2]),
          Set.indicator_of_mem (s := tildeDeltaMinus)
            ⟨hpS.1.1, hpS.1.2, hpS.2.1, hpS.2.2, hlt⟩, zero_add]
      · rw [Set.indicator_of_mem (s := tildeDeltaPlus)
            ⟨hpS.1.1, hpS.1.2, hpS.2.1, hpS.2.2, hgt⟩,
          Set.indicator_of_notMem (s := tildeDeltaMinus) (fun h ↦ by linarith [h.2.2.2.2]),
          add_zero]
  have hsub1 : tildeDeltaPlus ⊆ S := fun p hp ↦ ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2.1⟩⟩
  have hsub2 : tildeDeltaMinus ⊆ S := fun p hp ↦ ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2.1⟩⟩
  rw [← Set.inter_eq_self_of_subset_right hsub1, ← Set.inter_eq_self_of_subset_right hsub2,
    ← MeasureTheory.setIntegral_indicator measurableSet_tildeDeltaPlus,
    ← MeasureTheory.setIntegral_indicator measurableSet_tildeDeltaMinus,
    ← MeasureTheory.integral_add (hP_int.indicator measurableSet_tildeDeltaPlus)
      (hP_int.indicator measurableSet_tildeDeltaMinus),
    MeasureTheory.setIntegral_congr_ae (measurableSet_Icc.prod measurableSet_Icc) hae]
  have hprod : ∫ p in S, P p = (∫ θ in (-Real.pi)..Real.pi, genAngerIntegrand (-μ) x y θ) ^ 2 := by
    have hle : (-Real.pi : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
    dsimp [S, P]
    rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod_mul,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle, sq]
  have hA : ∫ θ in (-Real.pi)..Real.pi, genAngerIntegrand (-μ) x y θ =
      2 * (Real.pi : ℂ) * genAnger (-μ) x y := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [genAnger_apply]; field_simp [hpi]
  rw [hprod, hA]; ring

/-- Eq. (32): difference of the `Δ̃_+` and `Δ̃_-` integrals equals `4 π² B_{-μ}(x, y)`. -/
theorem tildeDelta_sub_integral {m : ℕ} (μ : ℂ) (x y : Fin m → ℂ) :
    (∫ p in tildeDeltaPlus,
        genAngerIntegrand (-μ) x y p.1 * genAngerIntegrand (-μ) x y p.2) -
      (∫ p in tildeDeltaMinus,
        genAngerIntegrand (-μ) x y p.1 * genAngerIntegrand (-μ) x y p.2) =
      4 * (Real.pi : ℂ) ^ 2 * genAngerSignDoubleIntegral (-μ) x y := by
  let S : Set (ℝ × ℝ) := Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi
  let P : ℝ × ℝ → ℂ := fun p ↦ genAngerIntegrand (-μ) x y p.1 * genAngerIntegrand (-μ) x y p.2
  have hP_int : IntegrableOn P S volume := integrableOn_genAngerIntegrand_prod (-μ) x y
  have hsub1 : tildeDeltaPlus ⊆ S := fun p hp ↦ ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2.1⟩⟩
  have hsub2 : tildeDeltaMinus ⊆ S := fun p hp ↦ ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2.1⟩⟩
  have heq : ∀ p ∈ S, tildeDeltaPlus.indicator P p - tildeDeltaMinus.indicator P p =
      P p * ((SignType.sign (p.1 + p.2) : ℤ) : ℂ) := fun p hpS ↦ by
    rcases lt_trichotomy (p.1 + p.2) 0 with hlt | heq0 | hgt
    · rw [Set.indicator_of_notMem (s := tildeDeltaPlus) (fun h ↦ by linarith [h.2.2.2.2]),
        Set.indicator_of_mem (s := tildeDeltaMinus)
          ⟨hpS.1.1, hpS.1.2, hpS.2.1, hpS.2.2, hlt⟩,
        sign_neg hlt]; simp [zero_sub]
    · rw [Set.indicator_of_notMem (s := tildeDeltaPlus) (fun h ↦ by linarith [h.2.2.2.2]),
        Set.indicator_of_notMem (s := tildeDeltaMinus) (fun h ↦ by linarith [h.2.2.2.2]),
        heq0, sign_zero]; simp
    · rw [Set.indicator_of_mem (s := tildeDeltaPlus)
          ⟨hpS.1.1, hpS.1.2, hpS.2.1, hpS.2.2, hgt⟩,
        Set.indicator_of_notMem (s := tildeDeltaMinus) (fun h ↦ by linarith [h.2.2.2.2]),
        sign_pos hgt]; simp [sub_zero]
  rw [← Set.inter_eq_self_of_subset_right hsub1, ← Set.inter_eq_self_of_subset_right hsub2,
    ← MeasureTheory.setIntegral_indicator measurableSet_tildeDeltaPlus,
    ← MeasureTheory.setIntegral_indicator measurableSet_tildeDeltaMinus,
    ← MeasureTheory.integral_sub (hP_int.indicator measurableSet_tildeDeltaPlus)
      (hP_int.indicator measurableSet_tildeDeltaMinus),
    MeasureTheory.setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) heq,
    genAngerSignDoubleIntegral_apply]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  dsimp only [P]
  field_simp [hpi]

/-- Repaired Eq. (33) for general `m`-dimensional generalized Anger functions:
`∑_{n ∈ ℤ} A_n(x, y)² / (n + μ) = π (cot(π μ) A_{-μ}(x, y)² + i B_{-μ}(x, y))`
(repairing the spurious `2 π` factor in the preprint). -/
theorem genAnger_sq_lercheNewberger {m : ℕ} (μ : ℂ) (hμ : ∀ k : ℤ, μ ≠ k) (x y : Fin m → ℂ) :
    ∑' n : ℤ, genAnger (n : ℂ) x y ^ 2 / ((n : ℂ) + μ) =
      Real.pi * (Complex.cot (Real.pi * μ) * genAnger (-μ) x y ^ 2 +
        Complex.I * genAngerSignDoubleIntegral (-μ) x y) := by
  let Ipos := ∫ p in tildeDeltaPlus,
    genAngerIntegrand (-μ) x y p.1 * genAngerIntegrand (-μ) x y p.2
  let Ineg := ∫ p in tildeDeltaMinus,
    genAngerIntegrand (-μ) x y p.1 * genAngerIntegrand (-μ) x y p.2
  have hsum : Ipos + Ineg = 4 * (Real.pi : ℂ) ^ 2 * genAnger (-μ) x y ^ 2 :=
    tildeDelta_sum_integral μ x y
  have hsub : Ipos - Ineg = 4 * (Real.pi : ℂ) ^ 2 * genAngerSignDoubleIntegral (-μ) x y :=
    tildeDelta_sub_integral μ x y
  have hexp_pos : Complex.exp (Complex.I * μ * Real.pi) =
      Complex.cos (Real.pi * μ) + Complex.I * Complex.sin (Real.pi * μ) := by
    rw [show Complex.I * μ * (Real.pi : ℂ) = (Real.pi * μ) * Complex.I by ring,
      Complex.exp_mul_I]; ring
  have hexp_neg : Complex.exp (-Complex.I * μ * Real.pi) =
      Complex.cos (Real.pi * μ) - Complex.I * Complex.sin (Real.pi * μ) := by
    rw [show -Complex.I * μ * (Real.pi : ℂ) = -(Real.pi * μ) * Complex.I by ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  have hcomb : Complex.exp (Complex.I * μ * Real.pi) * Ipos +
      Complex.exp (-Complex.I * μ * Real.pi) * Ineg =
      4 * (Real.pi : ℂ) ^ 2 * (Complex.cos (Real.pi * μ) * genAnger (-μ) x y ^ 2 +
        Complex.I * Complex.sin (Real.pi * μ) * genAngerSignDoubleIntegral (-μ) x y) := by
    rw [hexp_pos, hexp_neg]
    linear_combination Complex.cos (Real.pi * μ) * hsum +
      Complex.I * Complex.sin (Real.pi * μ) * hsub
  rw [genAnger_sq_lercheNewberger_eq30 μ hμ x y]
  change (1 / (4 * (Real.pi : ℂ) * Complex.sin (Real.pi * μ))) *
      (Complex.exp (Complex.I * μ * Real.pi) * Ipos +
        Complex.exp (-Complex.I * μ * Real.pi) * Ineg) = _
  rw [hcomb, Complex.cot]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi, sin_pi_mul_ne_zero' hμ]

/-- Repaired Eq. (33) specialized to the two-dimensional index `(1, 2)` generalized Bessel
function `J_n(x, y) = genBessel2D n x y`. -/
theorem genBessel2D_sq_lercheNewberger (μ : ℂ) (hμ : ∀ k : ℤ, μ ≠ k) (x y : ℂ) :
    ∑' n : ℤ, genBessel2D n x y ^ 2 / ((n : ℂ) + μ) =
      Real.pi * (Complex.cot (Real.pi * μ) * genAnger (-μ) ![x, y] 0 ^ 2 +
        Complex.I * genAngerSignDoubleIntegral (-μ) ![x, y] 0) := by
  simpa only [genAnger_two_zero_eq_genBessel2D] using
    genAnger_sq_lercheNewberger μ hμ ![x, y] 0

/-- Counterexample refuting the literal prefactor `2 π` in Eq. (33): at `x = 0, y = 0, μ = 1 / 2`,
the series evaluates to `2` (`B_{-1/2}(0, 0) = -2 i / π`), whereas the literal Eq. (33) formula
gives `4 ≠ 2`. -/
theorem erratum_eq33_counterexample (m : ℕ) :
    let x : Fin m → ℂ := 0; let y : Fin m → ℂ := 0; let μ : ℂ := 1 / 2
    (∑' n : ℤ, genAnger (n : ℂ) x y ^ 2 / ((n : ℂ) + μ) = 2) ∧
      (genAngerSignDoubleIntegral (-μ) x y = -(2 * Complex.I) / Real.pi) ∧
      (2 * Real.pi * (Complex.cot (Real.pi * μ) * genAnger (-μ) x y ^ 2 +
        Complex.I * genAngerSignDoubleIntegral (-μ) x y) = 4) ∧
      (∑' n : ℤ, genAnger (n : ℂ) x y ^ 2 / ((n : ℂ) + μ) ≠
        2 * Real.pi * (Complex.cot (Real.pi * μ) * genAnger (-μ) x y ^ 2 +
          Complex.I * genAngerSignDoubleIntegral (-μ) x y)) := by
  dsimp only
  have hlhs : ∑' n : ℤ, genAnger (n : ℂ) (0 : Fin m → ℂ) 0 ^ 2 / ((n : ℂ) + (1 / 2 : ℂ)) = 2 := by
    have hcongr (n : ℤ) : genAnger (n : ℂ) (0 : Fin m → ℂ) 0 ^ 2 / ((n : ℂ) + (1 / 2 : ℂ)) =
        if n = 0 then (2 : ℂ) else 0 := by
      rw [genAnger_int_zero_zero n]
      by_cases hn : n = 0
      · subst hn; norm_num
      · simp [hn]
    simp_rw [hcongr, tsum_ite_eq]
  have hμ : ∀ k : ℤ, (1 / 2 : ℂ) ≠ k := fun k hk ↦ by
    have : (1 : ℤ) = 2 * k := by exact_mod_cast (by linear_combination 2 * hk : (1 : ℂ) = 2 * k)
    omega
  have hcot : Complex.cot (Real.pi * (1 / 2 : ℂ)) = 0 := by
    rw [Complex.cot, show (Real.pi : ℂ) * (1 / 2 : ℂ) = Real.pi / 2 by ring,
      Complex.cos_pi_div_two, zero_div]
  have hrep := genAnger_sq_lercheNewberger (1 / 2 : ℂ) hμ (0 : Fin m → ℂ) 0
  rw [hlhs, hcot, zero_mul, zero_add] at hrep
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hB : genAngerSignDoubleIntegral (-(1 / 2 : ℂ)) (0 : Fin m → ℂ) 0 =
      -(2 * Complex.I) / Real.pi := by
    have h1 : Complex.I * 2 = -(Real.pi : ℂ) *
        genAngerSignDoubleIntegral (-(1 / 2 : ℂ)) (0 : Fin m → ℂ) 0 := by
      linear_combination Complex.I * hrep +
        (Real.pi : ℂ) * genAngerSignDoubleIntegral (-(1 / 2 : ℂ)) (0 : Fin m → ℂ) 0 *
          Complex.I_sq
    rw [eq_div_iff hpi]
    linear_combination h1
  have hlit : 2 * (Real.pi : ℂ) *
      (Complex.cot (Real.pi * (1 / 2 : ℂ)) * genAnger (-(1 / 2 : ℂ)) (0 : Fin m → ℂ) 0 ^ 2 +
        Complex.I * genAngerSignDoubleIntegral (-(1 / 2 : ℂ)) (0 : Fin m → ℂ) 0) = 4 := by
    rw [hcot, hB, zero_mul, zero_add]
    field_simp [hpi]
    ring_nf
    simp [Complex.I_sq]
  refine ⟨hlhs, hB, hlit, ?_⟩
  rw [hlhs, hlit]
  norm_num

end Papers.arxiv_2201_00630
