module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniket Das, Bernhard Schölkopf, Michael
   Muehlebach, "Sampling without Replacement Leads to Faster Rates in Finite-Sum Minimax
   Optimization", arXiv:2206.02953, https://arxiv.org/abs/2206.02953. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02953.Algorithms
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2206.02953`

Compiling Euclidean counterexamples verifying all standing and local hypotheses of
`arXiv:2206.02953` while refuting four unguarded statements in the preprint.

## Main declarations

- **Missing log-positivity threshold in GDA/PPM final rates**:
  `ce1Omega`, `ce1AlphaRR`, `ce1AlphaAS`, `ce1_gda_rr_counterexample`,
  `ce1_gda_so_counterexample`, `ce1_ppm_rr_counterexample`, `ce1_ppm_so_counterexample`,
  `ce1_gda_as_counterexample`, `ce1_ppm_as_counterexample`.
- **Missing `μ₁ ≤ l, μ₂ ≤ l` condition in AGDA-RR/AS**:
  `ce2Obj`, `ce2Gx`, `ce2Gy`, `ce2_isComponentSmooth`, `ce2_isTwoSidedPL`,
  `ce2_hasBoundedGradVariance`, `ce2_agda_one_epoch`, `ce2_agda_rr_counterexample`,
  `ce2_agda_as_counterexample`.
- **Missing initial Lyapunov threshold in AGDA-RR/AS**:
  `ce3Obj`, `ce3Gx`, `ce3Gy`, `ce3_isComponentSmooth`, `ce3_isTwoSidedPL`,
  `ce3_hasBoundedGradVariance`, `ce3_agda_rr_zero_stepsize_counterexample`,
  `ce3_agda_rr_counterexample`, `ce3_agda_as_counterexample`, `ce3_exp_log_step_fails`.
- **Factor-of-2 constant in `argmaxSet` Lipschitz stability**:
  `ce4Obj`, `ce4Gx`, `ce4Gy`, `ce4_hasLipschitzGrad`, `ce4_isTwoSidedPL`,
  `ce4_argmaxSet`, `ce4_argmax_lip_counterexample`.

## Source correspondence

Counterexamples correspond to compiled statements in `arXiv:2206.02953` (`neurips_2022.tex` and
`supplement.tex`):

- , ,
  , ,
  , : Counterexample 1.
- , ,
  : Counterexamples 2 and 3.
- : Counterexample 4.

## Formalization Notes

Four statement discrepancies in `arXiv:2206.02953` are documented and refuted below on genuine
Euclidean carriers.
-/

@[expose] public section

open Finset Set
open scoped RealInnerProductSpace NNReal

namespace Papers.arxiv_2206_02953

/-! ### Private Numerical, Permutation, and Smoothness Helpers -/

private theorem exp_neg_one_gt_third : (1 / 3 : ℝ) < Real.exp (-1) := by
  have hbound := Real.exp_bound (x := (1 : ℝ)) (n := 2) (by norm_num) (by omega)
  rw [abs_le] at hbound
  have hsum : ∑ m ∈ Finset.range 2, (1 : ℝ) ^ m / (m.factorial : ℝ) = 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  rw [hsum] at hbound
  have hexp_lt : Real.exp 1 < 3 := by
    have hrem : |(1 : ℝ)| ^ 2 * ((2 : ℕ).succ / ((2 : ℕ).factorial * (2 : ℕ))) = 3 / 4 := by
      norm_num
    linarith [hbound.2, hrem]
  rw [Real.exp_neg]
  exact one_div_lt_one_div_of_lt (Real.exp_pos 1) hexp_lt |>.trans_eq (by ring)

private theorem exp_neg_fifty_div_365_lt : Real.exp (-(50 : ℝ) / (365 * 1 ^ 3)) < 8 / 9 := by
  have h1 : (9 / 8 : ℝ) < Real.exp (1 / 8 : ℝ) := by
    have h := Real.add_one_lt_exp (by norm_num : (1 / 8 : ℝ) ≠ 0)
    linarith
  have h2 : Real.exp (-1 / 8 : ℝ) < 8 / 9 := by
    rw [show (-1 / 8 : ℝ) = -(1 / 8 : ℝ) by ring, Real.exp_neg]
    have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 9 / 8) h1
    simpa [one_div] using hinv.trans_eq (by norm_num)
  have hle : Real.exp (-(50 : ℝ) / (365 * 1 ^ 3)) ≤ Real.exp (-1 / 8 : ℝ) := by
    rw [Real.exp_le_exp]
    norm_num
  exact hle.trans_lt h2

private theorem sum_perm_fin_two {α : Type*} [AddCommMonoid α] (f : Equiv.Perm (Fin 2) → α) :
    (∑ τ : Equiv.Perm (Fin 2), f τ) = f 1 + f (Equiv.swap 0 1) := by
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h
    have h0 : (1 : Equiv.Perm (Fin 2)) 0 = Equiv.swap (0 : Fin 2) 1 0 :=
      congrFun (congrArg DFunLike.coe h) 0
    simp at h0
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
    rw [Finset.card_pair hne, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    decide
  rw [huniv, Finset.sum_pair hne]

private theorem unifExpect_nonneg {Ω : Type*} [Finite Ω] {f : Ω → ℝ}
    (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ unifExpect f := by
  let _ := Fintype.ofFinite Ω
  rw [unifExpect_real_eq]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun ω _ ↦ hf ω)

private theorem withLp_fst_hasFDerivAt (z : WithLp 2 (ℝ × ℝ)) :
    HasFDerivAt (fun w : WithLp 2 (ℝ × ℝ) ↦ (WithLp.ofLp w).1) (WithLp.fstL 2 ℝ ℝ ℝ) z :=
  (WithLp.fstL 2 ℝ ℝ ℝ).hasFDerivAt

private theorem withLp_snd_hasFDerivAt (z : WithLp 2 (ℝ × ℝ)) :
    HasFDerivAt (fun w : WithLp 2 (ℝ × ℝ) ↦ (WithLp.ofLp w).2) (WithLp.sndL 2 ℝ ℝ ℝ) z :=
  (WithLp.sndL 2 ℝ ℝ ℝ).hasFDerivAt

/-! ### Counterexample 1: Missing Log-Positivity Threshold in GDA and PPM Final Rates -/

section Counterexample1

/-- Two-component `1`-Lipschitz operator on `ℝ` with `avgOperator ce1Omega = id` and
`gradVarianceAt ce1Omega 0 = 100`. -/
noncomputable def ce1Omega : Fin 2 → ℝ → ℝ
  | 0, z => z + 10
  | 1, z => z - 10

/-- Each component of `ce1Omega` is `1`-Lipschitz. -/
theorem ce1Omega_lipschitzWith : ∀ i : Fin 2, LipschitzWith (1 : ℝ≥0) (ce1Omega i) := by
  intro i
  rw [lipschitzWith_iff_norm_sub_le]
  intro z₁ z₂
  fin_cases i <;> simp [ce1Omega]

/-- The average operator of `ce1Omega` is the identity on `ℝ`. -/
theorem ce1Omega_avgOperator : avgOperator ce1Omega = id := by
  ext z
  simp only [avgOperator_apply, Fin.sum_univ_two, ce1Omega, id_eq, smul_eq_mul]
  ring

/-- `avgOperator ce1Omega` is `1`-strongly monotone on `ℝ`. -/
theorem ce1Omega_isStronglyMonotone : IsStronglyMonotone 1 (avgOperator ce1Omega) := by
  rw [isStronglyMonotone_iff, ce1Omega_avgOperator]
  refine ⟨zero_lt_one, fun z₁ z₂ ↦ ?_⟩
  rw [id_eq, id_eq, one_mul, real_inner_self_eq_norm_sq]

/-- `0` is the root of `avgOperator ce1Omega`. -/
theorem ce1Omega_root : avgOperator ce1Omega 0 = 0 := by
  rw [ce1Omega_avgOperator, id_eq]

/-- The gradient variance of `ce1Omega` at `z* = 0` equals `100`. -/
theorem ce1Omega_gradVarianceAt : gradVarianceAt ce1Omega 0 = 100 := by
  rw [gradVarianceAt_def, Fin.sum_univ_two]
  simp only [ce1Omega, zero_add, zero_sub, Real.norm_eq_abs, abs_neg, abs_of_pos,
    show (0 : ℝ) < 10 by norm_num]
  norm_num

/-- `ce1Omega` also satisfies bounded gradient variance with constant `10`. -/
theorem ce1Omega_hasBoundedGradVariance : HasBoundedGradVariance 10 ce1Omega := by
  rw [hasBoundedGradVariance_iff]
  refine ⟨by norm_num, fun z ↦ ?_⟩
  rw [ce1Omega_avgOperator, Fin.sum_univ_two]
  simp only [ce1Omega, id_eq, add_sub_cancel_left, sub_sub_cancel_left]
  norm_num

/-- Paper's RR/SO step size formula evaluated on `ce1Omega` at `z₀ = 1 / 8`, `K = 1`. -/
noncomputable def ce1AlphaRR : ℝ :=
  min (1 / (5 * 2 * 1 ^ 2 : ℝ))
    (2 * Real.log (‖avgOperator ce1Omega (1 / 8 : ℝ)‖ * Real.sqrt 2 * 1 / 1) / (1 * 2 * 1))

/-- At `z₀ = 1 / 8`, `n = 2`, `K = 1`, `μ = 1`, the RR/SO logarithm argument lies below `e⁻¹`,
making the logarithm strictly less than `-1`. -/
theorem ce1_log_rr_lt_neg_one :
    Real.log (‖avgOperator ce1Omega (1 / 8 : ℝ)‖ * Real.sqrt 2 * 1 / 1) < -1 := by
  rw [ce1Omega_avgOperator, id_eq, Real.norm_of_nonneg (by norm_num)]
  have hpos : 0 < (1 / 8 : ℝ) * Real.sqrt 2 * 1 / 1 := by positivity
  rw [Real.log_lt_iff_lt_exp hpos]
  have hsqrt : (1 / 8 : ℝ) * Real.sqrt 2 * 1 / 1 < 1 / 3 := by
    have hsq : ((1 / 8 : ℝ) * Real.sqrt 2 * 1 / 1) ^ 2 < (1 / 3 : ℝ) ^ 2 := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc ((1 / 8 : ℝ) * Real.sqrt 2 * 1 / 1) ^ 2
          = Real.sqrt 2 ^ 2 / 64 := by ring
        _ = 2 / 64 := by rw [h2]
        _ < (1 / 3 : ℝ) ^ 2 := by norm_num
    nlinarith
  exact hsqrt.trans exp_neg_one_gt_third

/-- The paper's RR/SO step size `ce1AlphaRR` is strictly negative at `z₀ = 1 / 8`, `K = 1`. -/
theorem ce1AlphaRR_neg : ce1AlphaRR < 0 := by
  have hlog := ce1_log_rr_lt_neg_one
  have hright : 2 * Real.log (‖avgOperator ce1Omega (1 / 8 : ℝ)‖ * Real.sqrt 2 * 1 / 1) /
      (1 * 2 * 1) < 0 := by
    linarith
  exact min_lt_iff.2 (Or.inr hright)

/-- For any constant `c ≥ 8` (covering both `8` in GDA-RR/SO and `16` in PPM-RR/SO), the paper's
RR/SO final-rate right-hand side is strictly negative at `z₀ = 1 / 8`, `K = 1`. -/
theorem ce1_rr_rhs_neg (c : ℝ) (hc : 8 ≤ c) :
    2 * Real.exp (-(1 : ℝ) / (5 * 1 ^ 2)) * ‖(1 / 8 : ℝ) - 0‖ ^ 2 +
      (2 * 1 ^ 2 + c * 1 ^ 2 * gradVarianceAt ce1Omega 0 *
        (Real.log (‖avgOperator ce1Omega (1 / 8 : ℝ)‖ * Real.sqrt 2 * 1 / 1)) ^ 3) /
        (1 ^ 2 * 2 * 1 ^ 2) < 0 := by
  have hexp : Real.exp (-(1 : ℝ) / (5 * 1 ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    norm_num
  have hlog3 :
      (Real.log (‖avgOperator ce1Omega (1 / 8 : ℝ)‖ * Real.sqrt 2 * 1 / 1)) ^ 3 < -1 := by
    have hlog := ce1_log_rr_lt_neg_one
    nlinarith [sq_nonneg (Real.log (‖avgOperator ce1Omega (1 / 8 : ℝ)‖ * Real.sqrt 2 * 1 / 1))]
  have hvar : gradVarianceAt ce1Omega 0 = 100 := ce1Omega_gradVarianceAt
  have hnorm : ‖(1 / 8 : ℝ) - 0‖ ^ 2 = (1 / 64 : ℝ) := by norm_num
  rw [hvar, hnorm]
  have hfirst : 2 * Real.exp (-(1 : ℝ) / (5 * 1 ^ 2)) * (1 / 64 : ℝ) ≤ 2 * 1 * (1 / 64 : ℝ) := by
    gcongr
  have hsecond : c * 1 ^ 2 * 100 *
      (Real.log (‖avgOperator ce1Omega (1 / 8 : ℝ)‖ * Real.sqrt 2 * 1 / 1)) ^ 3 ≤ -800 := by
    nlinarith
  linarith

/-- GDA-RR counterexample at `z₀ = 1 / 8`, `K = 1`: for every step size `α : ℝ` (including
`ce1AlphaRR`), the claimed RR final-rate right-hand side is strictly less than the nonnegative
expected squared error. -/
theorem ce1_gda_rr_counterexample (α : ℝ) :
    2 * Real.exp (-(1 : ℝ) / (5 * 1 ^ 2)) * ‖(1 / 8 : ℝ) - 0‖ ^ 2 +
      (2 * 1 ^ 2 + 8 * 1 ^ 2 * gradVarianceAt ce1Omega 0 *
        (Real.log (‖avgOperator ce1Omega (1 / 8 : ℝ)‖ * Real.sqrt 2 * 1 / 1)) ^ 3) /
        (1 ^ 2 * 2 * 1 ^ 2) <
      unifExpect (fun τs : Fin 1 → Equiv.Perm (Fin 2) ↦
        ‖gdaWorRun ce1Omega α τs (1 / 8 : ℝ) - 0‖ ^ 2) :=
  (ce1_rr_rhs_neg 8 le_rfl).trans_le (unifExpect_nonneg fun _ ↦ sq_nonneg _)

/-- GDA-SO counterexample at `z₀ = 1 / 8`, `K = 1`: for every step size `α : ℝ`, the claimed SO
final-rate right-hand side is strictly less than the nonnegative expected squared error. -/
theorem ce1_gda_so_counterexample (α : ℝ) :
    2 * Real.exp (-(1 : ℝ) / (5 * 1 ^ 2)) * ‖(1 / 8 : ℝ) - 0‖ ^ 2 +
      (2 * 1 ^ 2 + 8 * 1 ^ 2 * gradVarianceAt ce1Omega 0 *
        (Real.log (‖avgOperator ce1Omega (1 / 8 : ℝ)‖ * Real.sqrt 2 * 1 / 1)) ^ 3) /
        (1 ^ 2 * 2 * 1 ^ 2) <
      unifExpect (fun τ : Equiv.Perm (Fin 2) ↦
        ‖gdaSoIter ce1Omega α τ (1 / 8 : ℝ) 1 - 0‖ ^ 2) :=
  (ce1_rr_rhs_neg 8 le_rfl).trans_le (unifExpect_nonneg fun _ ↦ sq_nonneg _)

/-- PPM-RR counterexample at `z₀ = 1 / 8`, `K = 1`: for every step size `α : ℝ`, both the
factor-`8` and factor-`16` RR final-rate right-hand sides are strictly less than the nonnegative
expected squared error. -/
theorem ce1_ppm_rr_counterexample (α : ℝ) :
    2 * Real.exp (-(1 : ℝ) / (5 * 1 ^ 2)) * ‖(1 / 8 : ℝ) - 0‖ ^ 2 +
      (2 * 1 ^ 2 + 8 * 1 ^ 2 * gradVarianceAt ce1Omega 0 *
        (Real.log (‖avgOperator ce1Omega (1 / 8 : ℝ)‖ * Real.sqrt 2 * 1 / 1)) ^ 3) /
        (1 ^ 2 * 2 * 1 ^ 2) <
      unifExpect (fun τs : Fin 1 → Equiv.Perm (Fin 2) ↦
        ‖ppmWorRun ce1Omega α τs (1 / 8 : ℝ) - 0‖ ^ 2) ∧
    2 * Real.exp (-(1 : ℝ) / (5 * 1 ^ 2)) * ‖(1 / 8 : ℝ) - 0‖ ^ 2 +
      (2 * 1 ^ 2 + 16 * 1 ^ 2 * gradVarianceAt ce1Omega 0 *
        (Real.log (‖avgOperator ce1Omega (1 / 8 : ℝ)‖ * Real.sqrt 2 * 1 / 1)) ^ 3) /
        (1 ^ 2 * 2 * 1 ^ 2) <
      unifExpect (fun τs : Fin 1 → Equiv.Perm (Fin 2) ↦
        ‖ppmWorRun ce1Omega α τs (1 / 8 : ℝ) - 0‖ ^ 2) :=
  ⟨(ce1_rr_rhs_neg 8 le_rfl).trans_le (unifExpect_nonneg fun _ ↦ sq_nonneg _),
   (ce1_rr_rhs_neg 16 (by norm_num)).trans_le (unifExpect_nonneg fun _ ↦ sq_nonneg _)⟩

/-- PPM-SO counterexample at `z₀ = 1 / 8`, `K = 1`: for every step size `α : ℝ`, both the
factor-`8` and factor-`16` SO final-rate right-hand sides are strictly less than the nonnegative
expected squared error. -/
theorem ce1_ppm_so_counterexample (α : ℝ) :
    2 * Real.exp (-(1 : ℝ) / (5 * 1 ^ 2)) * ‖(1 / 8 : ℝ) - 0‖ ^ 2 +
      (2 * 1 ^ 2 + 8 * 1 ^ 2 * gradVarianceAt ce1Omega 0 *
        (Real.log (‖avgOperator ce1Omega (1 / 8 : ℝ)‖ * Real.sqrt 2 * 1 / 1)) ^ 3) /
        (1 ^ 2 * 2 * 1 ^ 2) <
      unifExpect (fun τ : Equiv.Perm (Fin 2) ↦
        ‖ppmSoIter ce1Omega α τ (1 / 8 : ℝ) 1 - 0‖ ^ 2) ∧
    2 * Real.exp (-(1 : ℝ) / (5 * 1 ^ 2)) * ‖(1 / 8 : ℝ) - 0‖ ^ 2 +
      (2 * 1 ^ 2 + 16 * 1 ^ 2 * gradVarianceAt ce1Omega 0 *
        (Real.log (‖avgOperator ce1Omega (1 / 8 : ℝ)‖ * Real.sqrt 2 * 1 / 1)) ^ 3) /
        (1 ^ 2 * 2 * 1 ^ 2) <
      unifExpect (fun τ : Equiv.Perm (Fin 2) ↦
        ‖ppmSoIter ce1Omega α τ (1 / 8 : ℝ) 1 - 0‖ ^ 2) :=
  ⟨(ce1_rr_rhs_neg 8 le_rfl).trans_le (unifExpect_nonneg fun _ ↦ sq_nonneg _),
   (ce1_rr_rhs_neg 16 (by norm_num)).trans_le (unifExpect_nonneg fun _ ↦ sq_nonneg _)⟩

/-- Paper's AS step size formula evaluated on `ce1Omega` at `z₀ = 1 / 8`, `K = 1`. -/
noncomputable def ce1AlphaAS : ℝ :=
  min (1 / (5 * 2 * 1 ^ 2 : ℝ))
    (2 * Real.log (‖avgOperator ce1Omega (1 / 8 : ℝ)‖ * 1 / 1) / (1 * 2 * 1))

/-- At `z₀ = 1 / 8`, `K = 1`, `μ = 1`, the AS logarithm argument `1 / 8` satisfies
`log (1 / 8) < -1`. -/
theorem ce1_log_as_lt_neg_one :
    Real.log (‖avgOperator ce1Omega (1 / 8 : ℝ)‖ * 1 / 1) < -1 := by
  rw [ce1Omega_avgOperator, id_eq, Real.norm_of_nonneg (by norm_num)]
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  exact (by norm_num : (1 / 8 : ℝ) * 1 / 1 < 1 / 3).trans exp_neg_one_gt_third

/-- The paper's AS step size `ce1AlphaAS` is strictly negative at `z₀ = 1 / 8`, `K = 1`. -/
theorem ce1AlphaAS_neg : ce1AlphaAS < 0 := by
  have hlog := ce1_log_as_lt_neg_one
  have hright : 2 * Real.log (‖avgOperator ce1Omega (1 / 8 : ℝ)‖ * 1 / 1) / (1 * 2 * 1) < 0 := by
    linarith
  exact min_lt_iff.2 (Or.inr hright)

/-- For any constant `c ≥ 8` (covering `8`, `16`, and `24`), the paper's AS final-rate right-hand
side is strictly negative at `z₀ = 1 / 8`, `K = 1`. -/
theorem ce1_as_rhs_neg (c : ℝ) (hc : 8 ≤ c) :
    2 * Real.exp (-(1 : ℝ) / (5 * 1 ^ 2)) * ‖(1 / 8 : ℝ) - 0‖ ^ 2 +
      (2 * 1 ^ 2 + c * 1 ^ 2 * gradVarianceAt ce1Omega 0 *
        (Real.log (‖avgOperator ce1Omega (1 / 8 : ℝ)‖ * 1 / 1)) ^ 3) /
        (1 ^ 2 * 1 ^ 2) < 0 := by
  have hexp : Real.exp (-(1 : ℝ) / (5 * 1 ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    norm_num
  have hlog3 :
      (Real.log (‖avgOperator ce1Omega (1 / 8 : ℝ)‖ * 1 / 1)) ^ 3 < -1 := by
    have hlog := ce1_log_as_lt_neg_one
    nlinarith [sq_nonneg (Real.log (‖avgOperator ce1Omega (1 / 8 : ℝ)‖ * 1 / 1))]
  have hvar : gradVarianceAt ce1Omega 0 = 100 := ce1Omega_gradVarianceAt
  have hnorm : ‖(1 / 8 : ℝ) - 0‖ ^ 2 = (1 / 64 : ℝ) := by norm_num
  rw [hvar, hnorm]
  have hfirst : 2 * Real.exp (-(1 : ℝ) / (5 * 1 ^ 2)) * (1 / 64 : ℝ) ≤ 2 * 1 * (1 / 64 : ℝ) := by
    gcongr
  have hsecond : c * 1 ^ 2 * 100 *
      (Real.log (‖avgOperator ce1Omega (1 / 8 : ℝ)‖ * 1 / 1)) ^ 3 ≤ -800 := by
    nlinarith
  linarith

/-- GDA-AS counterexample at `z₀ = 1 / 8`, `K = 1`: for every step size `α : ℝ` and permutation
schedule `τs`, both the factor-`8` and factor-`24` AS final-rate right-hand sides are strictly less
than the nonnegative squared error. -/
theorem ce1_gda_as_counterexample (α : ℝ) (τs : Fin 1 → Equiv.Perm (Fin 2)) :
    2 * Real.exp (-(1 : ℝ) / (5 * 1 ^ 2)) * ‖(1 / 8 : ℝ) - 0‖ ^ 2 +
      (2 * 1 ^ 2 + 8 * 1 ^ 2 * gradVarianceAt ce1Omega 0 *
        (Real.log (‖avgOperator ce1Omega (1 / 8 : ℝ)‖ * 1 / 1)) ^ 3) /
        (1 ^ 2 * 1 ^ 2) <
      ‖gdaWorRun ce1Omega α τs (1 / 8 : ℝ) - 0‖ ^ 2 ∧
    2 * Real.exp (-(1 : ℝ) / (5 * 1 ^ 2)) * ‖(1 / 8 : ℝ) - 0‖ ^ 2 +
      (2 * 1 ^ 2 + 24 * 1 ^ 2 * gradVarianceAt ce1Omega 0 *
        (Real.log (‖avgOperator ce1Omega (1 / 8 : ℝ)‖ * 1 / 1)) ^ 3) /
        (1 ^ 2 * 1 ^ 2) <
      ‖gdaWorRun ce1Omega α τs (1 / 8 : ℝ) - 0‖ ^ 2 :=
  ⟨(ce1_as_rhs_neg 8 le_rfl).trans_le (sq_nonneg _),
   (ce1_as_rhs_neg 24 (by norm_num)).trans_le (sq_nonneg _)⟩

/-- PPM-AS counterexample at `z₀ = 1 / 8`, `K = 1`: for every step size `α : ℝ` and permutation
schedule `τs`, both the factor-`16` and factor-`24` AS final-rate right-hand sides are strictly
less than the nonnegative squared error. -/
theorem ce1_ppm_as_counterexample (α : ℝ) (τs : Fin 1 → Equiv.Perm (Fin 2)) :
    2 * Real.exp (-(1 : ℝ) / (5 * 1 ^ 2)) * ‖(1 / 8 : ℝ) - 0‖ ^ 2 +
      (2 * 1 ^ 2 + 16 * 1 ^ 2 * gradVarianceAt ce1Omega 0 *
        (Real.log (‖avgOperator ce1Omega (1 / 8 : ℝ)‖ * 1 / 1)) ^ 3) /
        (1 ^ 2 * 1 ^ 2) <
      ‖ppmWorRun ce1Omega α τs (1 / 8 : ℝ) - 0‖ ^ 2 ∧
    2 * Real.exp (-(1 : ℝ) / (5 * 1 ^ 2)) * ‖(1 / 8 : ℝ) - 0‖ ^ 2 +
      (2 * 1 ^ 2 + 24 * 1 ^ 2 * gradVarianceAt ce1Omega 0 *
        (Real.log (‖avgOperator ce1Omega (1 / 8 : ℝ)‖ * 1 / 1)) ^ 3) /
        (1 ^ 2 * 1 ^ 2) <
      ‖ppmWorRun ce1Omega α τs (1 / 8 : ℝ) - 0‖ ^ 2 :=
  ⟨(ce1_as_rhs_neg 16 (by norm_num)).trans_le (sq_nonneg _),
   (ce1_as_rhs_neg 24 (by norm_num)).trans_le (sq_nonneg _)⟩

end Counterexample1

/-! ### Counterexample 2: Missing `μ₁ ≤ l, μ₂ ≤ l` Condition in AGDA-RR and AGDA-AS -/

section Counterexample2

/-- Single-component quadratic objective `f₀(x, y) = x^2 / 2` on `WithLp 2 (ℝ × ℝ)`. -/
noncomputable def ce2Obj : Fin 1 → WithLp 2 (ℝ × ℝ) → ℝ :=
  fun _ z ↦ (WithLp.ofLp z).1 ^ 2 / 2

/-- Partial `x`-gradient `gx(x, y) = x` for `ce2Obj`. -/
noncomputable def ce2Gx : Fin 1 → WithLp 2 (ℝ × ℝ) → ℝ :=
  fun _ z ↦ (WithLp.ofLp z).1

/-- Partial `y`-gradient `gy(x, y) = 0` for `ce2Obj`. -/
noncomputable def ce2Gy : Fin 1 → WithLp 2 (ℝ × ℝ) → ℝ :=
  fun _ _ ↦ 0

/-- `ce2Obj` is `1`-component smooth with partial gradients `(ce2Gx, ce2Gy)`. -/
theorem ce2_isComponentSmooth : IsComponentSmooth 1 ce2Obj ce2Gx ce2Gy := by
  rw [isComponentSmooth_iff]
  intro i
  fin_cases i
  dsimp only
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨zero_le_one, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
  · have hd : HasFDerivAt (ce2Obj 0)
        ((WithLp.ofLp z).1 • WithLp.fstL 2 ℝ ℝ ℝ) z := by
      have hsq := ((withLp_fst_hasFDerivAt z).mul (withLp_fst_hasFDerivAt z)).const_mul (2⁻¹ : ℝ)
      convert hsq using 1
      · funext w
        simp only [ce2Obj, Pi.mul_apply, sq, div_eq_inv_mul]
      · ext v
        simp only [smul_apply, add_apply, WithLp.fstL_apply, smul_eq_mul]
        ring
    refine hd.congr_fderiv ?_
    ext v
    simp only [ce2Gx, ce2Gy, innerSL_apply_apply, WithLp.prod_inner_apply, smul_apply,
      WithLp.fstL_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial, WithLp.ofLp_fst]
    ring
  · have hsq : ‖WithLp.toLp 2 (ce2Gx 0 z₁, ce2Gy 0 z₁) -
        WithLp.toLp 2 (ce2Gx 0 z₂, ce2Gy 0 z₂)‖ ^ 2 ≤ (1 * ‖z₁ - z₂‖) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, one_pow, one_mul, WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd, ce2Gx, ce2Gy,
        sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        WithLp.ofLp_fst, Real.norm_eq_abs, sq_abs]
      exact le_add_of_nonneg_right (sq_nonneg _)
    change ‖WithLp.toLp 2 (ce2Gx 0 z₁, ce2Gy 0 z₁) -
        WithLp.toLp 2 (ce2Gx 0 z₂, ce2Gy 0 z₂)‖ ≤ 1 * ‖z₁ - z₂‖
    nlinarith [norm_nonneg (WithLp.toLp 2 (ce2Gx 0 z₁, ce2Gy 0 z₁) -
      WithLp.toLp 2 (ce2Gx 0 z₂, ce2Gy 0 z₂)), norm_nonneg (z₁ - z₂)]

/-- `avgObj ce2Obj` satisfies the two-sided PŁ condition with `μ₁ = 1` and `μ₂ = 100`
(so `μ₂ > l`). -/
theorem ce2_isTwoSidedPL :
    IsTwoSidedPL 1 100 (avgObj ce2Obj) (avgGradX ce2Gx) (avgGradY ce2Gy) := by
  rw [isTwoSidedPL_def]
  have havg : ∀ z, avgObj ce2Obj z = (WithLp.ofLp z).1 ^ 2 / 2 := by
    intro z
    simp [avgObj_apply, ce2Obj]
  have hmax : ∀ x : ℝ, (0 : ℝ) ∈ argmaxSet (avgObj ce2Obj) x := by
    intro x
    rw [mem_argmaxSet_iff]
    intro y'
    rw [havg, havg]
  have hmin : ∀ y : ℝ, (0 : ℝ) ∈
      {x : ℝ | IsMinOn (fun x' : ℝ ↦ avgObj ce2Obj (WithLp.toLp 2 (x', y))) Set.univ x} := by
    intro y
    change IsMinOn (fun x' : ℝ ↦ avgObj ce2Obj (WithLp.toLp 2 (x', y))) Set.univ 0
    rw [isMinOn_univ_iff]
    intro x'
    rw [havg, havg]
    simp only [zero_pow (by decide : 2 ≠ 0), zero_div]
    positivity
  refine ⟨by norm_num, by norm_num, fun x ↦ ⟨0, hmax x⟩, fun y ↦ ⟨0, hmin y⟩, ?_, ?_⟩
  · intro x y
    have hsInf :
        sInf ((fun x' : ℝ ↦ avgObj ce2Obj (WithLp.toLp 2 (x', y))) '' Set.univ) = 0 := by
      refine IsLeast.csInf_eq ⟨⟨0, Set.mem_univ 0, by
          dsimp only
          rw [havg]
          simp only [zero_pow (by decide : 2 ≠ 0), zero_div]⟩, ?_⟩
      rintro _ ⟨x', -, rfl⟩
      dsimp only
      rw [havg]
      positivity
    rw [hsInf, havg]
    simp only [avgGradX_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, Nat.cast_one, inv_one, one_smul, ce2Gx, Real.norm_eq_abs, sq_abs]
    linarith
  · intro x y
    rw [bestResponse_eq_of_mem_argmaxSet (hmax x), havg, havg]
    simp [avgGradY_apply, ce2Gy]

/-- `ce2Obj` has bounded gradient variance with `σ = 1 / 1000`
(indeed `0` variance since `n = 1`). -/
theorem ce2_hasBoundedGradVariance :
    HasBoundedGradVariance (1 / 1000) (fun i ↦ gradOperator (ce2Gx i) (ce2Gy i)) := by
  rw [hasBoundedGradVariance_iff]
  refine ⟨by norm_num, fun z ↦ ?_⟩
  simp only [avgOperator_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
    Finset.sum_singleton, Nat.cast_one, inv_one, one_smul, sub_self, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
  positivity

/-- Best response function for `avgObj ce2Obj` is `Φ(x) = x^2 / 2`. -/
theorem ce2_bestResponse (x : ℝ) : bestResponse (avgObj ce2Obj) x = x ^ 2 / 2 := by
  have hy : (0 : ℝ) ∈ argmaxSet (avgObj ce2Obj) x := by
    rw [mem_argmaxSet_iff]
    intro y'
    simp [avgObj_apply, ce2Obj]
  rw [bestResponse_eq_of_mem_argmaxSet hy]
  simp [avgObj_apply, ce2Obj]

/-- Minimum of `bestResponse (avgObj ce2Obj)` is `Φ* = 0`. -/
theorem ce2_bestResponseMin : bestResponseMin (avgObj ce2Obj) = 0 := by
  have hx : (0 : ℝ) ∈ argminBestResponse (avgObj ce2Obj) := by
    rw [mem_argminBestResponse_iff]
    intro x'
    rw [ce2_bestResponse, ce2_bestResponse]
    simp only [zero_pow (by decide : 2 ≠ 0), zero_div]
    positivity
  rw [bestResponseMin_eq_of_mem_argminBestResponse hx, ce2_bestResponse]
  norm_num

/-- For any `lam : ℝ`, the AGDA Lyapunov function for `avgObj ce2Obj` equals `x^2 / 2`. -/
theorem ce2_lyapunov (lam : ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    lyapunov (avgObj ce2Obj) lam z = (WithLp.ofLp z).1 ^ 2 / 2 := by
  rw [lyapunov_apply, ce2_bestResponse, ce2_bestResponseMin]
  simp [avgObj_apply, ce2Obj]

/-- One epoch of AGDA on `ce2Obj` from `z₀ = (1, 0)` with `α = 1 / (5 * η * 1 * 1)` where
`η = 73 / 20000` yields `V_λ(z₁) = (3927 / 73)^2 / 2 > 1400`. -/
theorem ce2_agda_one_epoch :
    let η : ℝ := 73 * 1 ^ 2 / (2 * 100 ^ 2)
    let α : ℝ := 1 / (5 * η * 1 * 1)
    let z₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
    let z₁ := agdaWorRun ce2Gx ce2Gy α (η * α) (fun _ : Fin 1 ↦ (1, 1)) z₀
    lyapunov (avgObj ce2Obj) (1 / 10) z₁ = (3927 / 73 : ℝ) ^ 2 / 2 ∧
      1400 < lyapunov (avgObj ce2Obj) (1 / 10) z₁ := by
  dsimp only
  have hz1 : (WithLp.ofLp (agdaWorRun ce2Gx ce2Gy (1 / (5 * (73 * 1 ^ 2 / (2 * 100 ^ 2)) * 1 * 1))
      (73 * 1 ^ 2 / (2 * 100 ^ 2) * (1 / (5 * (73 * 1 ^ 2 / (2 * 100 ^ 2)) * 1 * 1)))
      (fun _ : Fin 1 ↦ (1, 1)) (WithLp.toLp 2 (1, 0)))).1 = -3927 / 73 := by
    rw [agdaWorRun_succ, agdaWorRun_zero]
    have hepoch : ∀ (gx : Fin 1 → WithLp 2 (ℝ × ℝ) → ℝ) (gy : Fin 1 → WithLp 2 (ℝ × ℝ) → ℝ)
        (α β : ℝ) (p : Equiv.Perm (Fin 1) × Equiv.Perm (Fin 1)) (z : WithLp 2 (ℝ × ℝ)),
        (WithLp.ofLp (agdaEpoch gx gy α β p z)).1 =
          agdaXInner gx α p.1 (WithLp.ofLp z).1 (WithLp.ofLp z).2 1 := fun _ _ _ _ _ _ ↦ rfl
    rw [hepoch, agdaXInner_succ_of_lt _ _ _ _ _ (by omega), agdaXInner_zero]
    simp only [ce2Gx]
    norm_num
  rw [ce2_lyapunov, hz1]
  constructor
  · ring
  · norm_num

/-- AGDA-RR general-`α` counterexample on `ce2Obj` at `K = 1`, `α = 1 / (5 * η * n * l)`: the
claimed RHS is strictly negative and strictly exceeded by the expected Lyapunov value `> 1400`. -/
theorem ce2_agda_rr_counterexample :
    let η : ℝ := 73 * 1 ^ 2 / (2 * 100 ^ 2)
    let α : ℝ := 1 / (5 * η * 1 * 1)
    let z₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
    let rhs := (1 - 1 * 1 * α / 2) ^ 1 * lyapunov (avgObj ce2Obj) (1 / 10) z₀ +
      (42 / 100 : ℝ) * 1 * α ^ 2 * 1 ^ 2 * (1 / 1000) ^ 2 * (3 + η ^ 3) / 1
    rhs < 0 ∧
      rhs < unifExpect (fun ps : Fin 1 → Equiv.Perm (Fin 1) × Equiv.Perm (Fin 1) ↦
        lyapunov (avgObj ce2Obj) (1 / 10) (agdaWorRun ce2Gx ce2Gy α (η * α) ps z₀)) := by
  dsimp only
  have hV0 : lyapunov (avgObj ce2Obj) (1 / 10) (WithLp.toLp 2 (1, 0)) = 1 / 2 := by
    rw [ce2_lyapunov]
    simp
  have hrhs_neg :
      (1 - 1 * 1 * (1 / (5 * (73 * 1 ^ 2 / (2 * 100 ^ 2)) * 1 * 1)) / 2) ^ 1 *
          lyapunov (avgObj ce2Obj) (1 / 10) (WithLp.toLp 2 (1, 0)) +
        (42 / 100 : ℝ) * 1 * (1 / (5 * (73 * 1 ^ 2 / (2 * 100 ^ 2)) * 1 * 1)) ^ 2 *
          1 ^ 2 * (1 / 1000) ^ 2 * (3 + (73 * 1 ^ 2 / (2 * 100 ^ 2)) ^ 3) / 1 < 0 := by
    rw [hV0]
    norm_num
  have hconst : ∀ ps : Fin 1 → Equiv.Perm (Fin 1) × Equiv.Perm (Fin 1),
      ps = fun _ : Fin 1 ↦ (1, 1) := fun ps ↦ by
    funext i
    exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  have hexp :
      unifExpect (fun ps : Fin 1 → Equiv.Perm (Fin 1) × Equiv.Perm (Fin 1) ↦
        lyapunov (avgObj ce2Obj) (1 / 10)
          (agdaWorRun ce2Gx ce2Gy (1 / (5 * (73 * 1 ^ 2 / (2 * 100 ^ 2)) * 1 * 1))
            (73 * 1 ^ 2 / (2 * 100 ^ 2) * (1 / (5 * (73 * 1 ^ 2 / (2 * 100 ^ 2)) * 1 * 1)))
            ps (WithLp.toLp 2 (1, 0)))) =
      lyapunov (avgObj ce2Obj) (1 / 10)
        (agdaWorRun ce2Gx ce2Gy (1 / (5 * (73 * 1 ^ 2 / (2 * 100 ^ 2)) * 1 * 1))
          (73 * 1 ^ 2 / (2 * 100 ^ 2) * (1 / (5 * (73 * 1 ^ 2 / (2 * 100 ^ 2)) * 1 * 1)))
          (fun _ : Fin 1 ↦ (1, 1)) (WithLp.toLp 2 (1, 0))) := by
    have hfun : (fun ps : Fin 1 → Equiv.Perm (Fin 1) × Equiv.Perm (Fin 1) ↦
        lyapunov (avgObj ce2Obj) (1 / 10)
          (agdaWorRun ce2Gx ce2Gy (1 / (5 * (73 * 1 ^ 2 / (2 * 100 ^ 2)) * 1 * 1))
            (73 * 1 ^ 2 / (2 * 100 ^ 2) * (1 / (5 * (73 * 1 ^ 2 / (2 * 100 ^ 2)) * 1 * 1)))
            ps (WithLp.toLp 2 (1, 0)))) =
        fun _ ↦ lyapunov (avgObj ce2Obj) (1 / 10)
          (agdaWorRun ce2Gx ce2Gy (1 / (5 * (73 * 1 ^ 2 / (2 * 100 ^ 2)) * 1 * 1))
            (73 * 1 ^ 2 / (2 * 100 ^ 2) * (1 / (5 * (73 * 1 ^ 2 / (2 * 100 ^ 2)) * 1 * 1)))
            (fun _ : Fin 1 ↦ (1, 1)) (WithLp.toLp 2 (1, 0))) := by
      funext ps
      rw [hconst ps]
    rw [hfun, unifExpect_const]
  refine ⟨hrhs_neg, ?_⟩
  rw [hexp]
  exact hrhs_neg.trans (by linarith [ce2_agda_one_epoch.2])

/-- AGDA-AS general-`α` counterexample on `ce2Obj` at `K = 1`, `α = 1 / (5 * η * n * l)`: both the
`6 * ... * (3 + η^3)` and `2 * ... * (2 + 3 * η^3)` right-hand sides are strictly negative and
strictly exceeded by `V_λ(z₁) > 1400`. -/
theorem ce2_agda_as_counterexample :
    let η : ℝ := 73 * 1 ^ 2 / (2 * 100 ^ 2)
    let α : ℝ := 1 / (5 * η * 1 * 1)
    let z₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
    let z₁ := agdaWorRun ce2Gx ce2Gy α (η * α) (fun _ : Fin 1 ↦ (1, 1)) z₀
    let rhs₆ := (1 - 1 * 1 * α / 2) ^ 1 * lyapunov (avgObj ce2Obj) (1 / 10) z₀ +
      6 * 1 ^ 2 * α ^ 2 * 1 ^ 2 * (1 / 1000) ^ 2 * (3 + η ^ 3) / 1
    let rhs₂ := (1 - 1 * 1 * α / 2) ^ 1 * lyapunov (avgObj ce2Obj) (1 / 10) z₀ +
      2 * 1 ^ 2 * α ^ 2 * 1 ^ 2 * (1 / 1000) ^ 2 * (2 + 3 * η ^ 3) / 1
    rhs₆ < 0 ∧ rhs₂ < 0 ∧
      rhs₆ < lyapunov (avgObj ce2Obj) (1 / 10) z₁ ∧
      rhs₂ < lyapunov (avgObj ce2Obj) (1 / 10) z₁ := by
  dsimp only
  have hV0 : lyapunov (avgObj ce2Obj) (1 / 10) (WithLp.toLp 2 (1, 0)) = 1 / 2 := by
    rw [ce2_lyapunov]
    simp
  have hrhs₆ :
      (1 - 1 * 1 * (1 / (5 * (73 * 1 ^ 2 / (2 * 100 ^ 2)) * 1 * 1)) / 2) ^ 1 *
          lyapunov (avgObj ce2Obj) (1 / 10) (WithLp.toLp 2 (1, 0)) +
        6 * 1 ^ 2 * (1 / (5 * (73 * 1 ^ 2 / (2 * 100 ^ 2)) * 1 * 1)) ^ 2 *
          1 ^ 2 * (1 / 1000) ^ 2 * (3 + (73 * 1 ^ 2 / (2 * 100 ^ 2)) ^ 3) / 1 < 0 := by
    rw [hV0]
    norm_num
  have hrhs₂ :
      (1 - 1 * 1 * (1 / (5 * (73 * 1 ^ 2 / (2 * 100 ^ 2)) * 1 * 1)) / 2) ^ 1 *
          lyapunov (avgObj ce2Obj) (1 / 10) (WithLp.toLp 2 (1, 0)) +
        2 * 1 ^ 2 * (1 / (5 * (73 * 1 ^ 2 / (2 * 100 ^ 2)) * 1 * 1)) ^ 2 *
          1 ^ 2 * (1 / 1000) ^ 2 * (2 + 3 * (73 * 1 ^ 2 / (2 * 100 ^ 2)) ^ 3) / 1 < 0 := by
    rw [hV0]
    norm_num
  have hV1 : (0 : ℝ) < lyapunov (avgObj ce2Obj) (1 / 10)
      (agdaWorRun ce2Gx ce2Gy (1 / (5 * (73 * 1 ^ 2 / (2 * 100 ^ 2)) * 1 * 1))
        (73 * 1 ^ 2 / (2 * 100 ^ 2) * (1 / (5 * (73 * 1 ^ 2 / (2 * 100 ^ 2)) * 1 * 1)))
        (fun _ : Fin 1 ↦ (1, 1)) (WithLp.toLp 2 (1, 0))) := by
    linarith [ce2_agda_one_epoch.2]
  exact ⟨hrhs₆, hrhs₂, hrhs₆.trans hV1, hrhs₂.trans hV1⟩

end Counterexample2

/-! ### Counterexample 3: Missing Initial Lyapunov Threshold in AGDA-RR and AGDA-AS -/

section Counterexample3

/-- Two-component `1`-smooth `1`-SC-SC quadratic objective with variance `σ^2`. -/
noncomputable def ce3Obj (σ : ℝ) : Fin 2 → WithLp 2 (ℝ × ℝ) → ℝ :=
  fun i z ↦ ((WithLp.ofLp z).1 ^ 2 - (WithLp.ofLp z).2 ^ 2) / 2 +
    (if i = 0 then σ else -σ) * (WithLp.ofLp z).1

/-- Partial `x`-gradient of `ce3Obj σ`. -/
noncomputable def ce3Gx (σ : ℝ) : Fin 2 → WithLp 2 (ℝ × ℝ) → ℝ :=
  fun i z ↦ (WithLp.ofLp z).1 + (if i = 0 then σ else -σ)

/-- Partial `y`-gradient of `ce3Obj σ`. -/
noncomputable def ce3Gy : Fin 2 → WithLp 2 (ℝ × ℝ) → ℝ :=
  fun _ z ↦ -(WithLp.ofLp z).2

/-- `ce3Obj σ` is `1`-component smooth for every `σ : ℝ`. -/
theorem ce3_isComponentSmooth (σ : ℝ) : IsComponentSmooth 1 (ce3Obj σ) (ce3Gx σ) ce3Gy := by
  rw [isComponentSmooth_iff]
  intro i
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨zero_le_one, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
  · have hx := withLp_fst_hasFDerivAt z
    have hy := withLp_snd_hasFDerivAt z
    have hq := ((hx.mul hx).sub (hy.mul hy)).const_mul (2⁻¹ : ℝ)
    have hl := hx.const_mul (if i = 0 then σ else -σ)
    have hsum := hq.add hl
    convert hsum using 1
    · funext w
      simp only [ce3Obj, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, sq]
      ring
    · ext v
      simp only [innerSL_apply_apply, WithLp.prod_inner_apply, add_apply, sub_apply, smul_apply,
        WithLp.fstL_apply, WithLp.sndL_apply, WithLp.ofLp_fst,
        WithLp.ofLp_snd, ce3Gx, ce3Gy, RCLike.inner_apply, conj_trivial, smul_eq_mul]
      ring
  · have hsq : ‖WithLp.toLp 2 (ce3Gx σ i z₁, ce3Gy i z₁) -
        WithLp.toLp 2 (ce3Gx σ i z₂, ce3Gy i z₂)‖ ^ 2 ≤ (1 * ‖z₁ - z₂‖) ^ 2 := by
      rw [mul_pow, one_pow, one_mul, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      simp [ce3Gx, ce3Gy]
      ring_nf
      exact le_rfl
    nlinarith [norm_nonneg (WithLp.toLp 2 (ce3Gx σ i z₁, ce3Gy i z₁) -
      WithLp.toLp 2 (ce3Gx σ i z₂, ce3Gy i z₂)), norm_nonneg (z₁ - z₂)]

/-- `avgObj (ce3Obj σ)` satisfies the two-sided PŁ condition with `μ₁ = 1`, `μ₂ = 1`. -/
theorem ce3_isTwoSidedPL (σ : ℝ) :
    IsTwoSidedPL 1 1 (avgObj (ce3Obj σ)) (avgGradX (ce3Gx σ)) (avgGradY ce3Gy) := by
  rw [isTwoSidedPL_def]
  have havg : ∀ z, avgObj (ce3Obj σ) z = ((WithLp.ofLp z).1 ^ 2 - (WithLp.ofLp z).2 ^ 2) / 2 := by
    intro z
    simp [avgObj_apply, Fin.sum_univ_two, ce3Obj]
    ring
  have hmax : ∀ x : ℝ, (0 : ℝ) ∈ argmaxSet (avgObj (ce3Obj σ)) x := by
    intro x
    rw [mem_argmaxSet_iff]
    intro y'
    simp only [havg, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    linarith [sq_nonneg y']
  have hmin : ∀ y : ℝ, (0 : ℝ) ∈
      {x : ℝ | IsMinOn (fun x' : ℝ ↦ avgObj (ce3Obj σ) (WithLp.toLp 2 (x', y))) Set.univ x} := by
    intro y
    change IsMinOn (fun x' : ℝ ↦ avgObj (ce3Obj σ) (WithLp.toLp 2 (x', y))) Set.univ 0
    rw [isMinOn_univ_iff]
    intro x'
    simp only [havg, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub]
    linarith [sq_nonneg x']
  refine ⟨zero_lt_one, zero_lt_one, fun x ↦ ⟨0, hmax x⟩, fun y ↦ ⟨0, hmin y⟩, ?_, ?_⟩
  · intro x y
    have hsInf :
        sInf ((fun x' : ℝ ↦ avgObj (ce3Obj σ) (WithLp.toLp 2 (x', y))) '' Set.univ) =
          -y ^ 2 / 2 := by
      refine IsLeast.csInf_eq ⟨⟨0, Set.mem_univ 0, by dsimp only; rw [havg]; simp [neg_div]⟩, ?_⟩
      rintro _ ⟨x', -, rfl⟩
      simp only [havg]
      linarith [sq_nonneg x']
    rw [hsInf, havg]
    simp only [avgGradX_apply, Fin.sum_univ_two, Fin.isValue, ce3Gx, ↓reduceIte,
      one_ne_zero, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    linarith [show ((2 : ℝ)⁻¹ * (x + σ + (x + -σ))) ^ 2 = x ^ 2 by ring]
  · intro x y
    rw [bestResponse_eq_of_mem_argmaxSet (hmax x), havg, havg]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, avgGradY_apply, Fin.sum_univ_two, ce3Gy, smul_eq_mul,
      Real.norm_eq_abs, sq_abs]
    linarith [show ((2 : ℝ)⁻¹ * (-y + -y)) ^ 2 = y ^ 2 by ring]

/-- For `0 < σ`, `ce3Obj σ` has bounded gradient variance with constant `σ`. -/
theorem ce3_hasBoundedGradVariance {σ : ℝ} (hσ : 0 < σ) :
    HasBoundedGradVariance σ (fun i ↦ gradOperator (ce3Gx σ i) (ce3Gy i)) := by
  rw [hasBoundedGradVariance_iff]
  refine ⟨hσ, fun z ↦ ?_⟩
  have havg : avgOperator (fun i ↦ gradOperator (ce3Gx σ i) (ce3Gy i)) z =
      WithLp.toLp 2 ((WithLp.ofLp z).1, (WithLp.ofLp z).2) := by
    apply (WithLp.equiv 2 (ℝ × ℝ)).injective
    ext <;> simp [avgOperator_apply, gradOperator_apply, Fin.sum_univ_two, ce3Gx, ce3Gy] <;> ring
  rw [havg, Fin.sum_univ_two]
  have hn0 : ‖gradOperator (ce3Gx σ 0) (ce3Gy 0) z -
      WithLp.toLp 2 ((WithLp.ofLp z).1, (WithLp.ofLp z).2)‖ ^ 2 = σ ^ 2 := by
    rw [gradOperator_apply, WithLp.prod_norm_sq_eq_of_L2]
    simp [ce3Gx, ce3Gy]
  have hn1 : ‖gradOperator (ce3Gx σ 1) (ce3Gy 1) z -
      WithLp.toLp 2 ((WithLp.ofLp z).1, (WithLp.ofLp z).2)‖ ^ 2 = σ ^ 2 := by
    rw [gradOperator_apply, WithLp.prod_norm_sq_eq_of_L2]
    simp [ce3Gx, ce3Gy]
  rw [hn0, hn1]
  linarith

/-- Best response function for `avgObj (ce3Obj σ)` is `Φ(x) = x^2 / 2`. -/
theorem ce3_bestResponse (σ x : ℝ) : bestResponse (avgObj (ce3Obj σ)) x = x ^ 2 / 2 := by
  have hy : (0 : ℝ) ∈ argmaxSet (avgObj (ce3Obj σ)) x := by
    rw [mem_argmaxSet_iff]
    intro y'
    simp only [avgObj_apply, Fin.sum_univ_two, Fin.isValue, ce3Obj, ↓reduceIte, one_ne_zero]
    linarith [sq_nonneg y']
  rw [bestResponse_eq_of_mem_argmaxSet hy]
  simp only [avgObj_apply, Fin.sum_univ_two, Fin.isValue, ce3Obj, ↓reduceIte,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, one_ne_zero]
  ring

/-- Minimum of `bestResponse (avgObj (ce3Obj σ))` is `Φ* = 0`. -/
theorem ce3_bestResponseMin (σ : ℝ) : bestResponseMin (avgObj (ce3Obj σ)) = 0 := by
  have hx : (0 : ℝ) ∈ argminBestResponse (avgObj (ce3Obj σ)) := by
    rw [mem_argminBestResponse_iff]
    intro x'
    rw [ce3_bestResponse, ce3_bestResponse]
    linarith [sq_nonneg x']
  rw [bestResponseMin_eq_of_mem_argminBestResponse hx, ce3_bestResponse]
  norm_num

/-- On `(x, 0)`, the AGDA Lyapunov function for `avgObj (ce3Obj σ)` equals `x^2 / 2`. -/
theorem ce3_lyapunov_zero (σ lam x : ℝ) :
    lyapunov (avgObj (ce3Obj σ)) lam (WithLp.toLp 2 (x, 0)) = x ^ 2 / 2 := by
  rw [lyapunov_apply, ce3_bestResponse, ce3_bestResponseMin]
  simp only [sub_zero, avgObj_apply, Fin.sum_univ_two, Fin.isValue, ce3Obj,
    ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_ne_zero]
  ring

private theorem ce3_agdaEpoch_eq (σ α β x : ℝ) (p : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) :
    agdaEpoch (ce3Gx σ) ce3Gy α β p (WithLp.toLp 2 (x, 0)) =
      WithLp.toLp 2
        ((1 - α) ^ 2 * x + (if p.1 0 = 0 then 1 else -1) * α ^ 2 * σ, 0) := by
  have hdef : agdaEpoch (ce3Gx σ) ce3Gy α β p (WithLp.toLp 2 (x, 0)) =
      WithLp.toLp 2
        (agdaXInner (ce3Gx σ) α p.1 x 0 2,
          agdaYInner ce3Gy β p.2 (agdaXInner (ce3Gx σ) α p.1 x 0 2) 0 2) := rfl
  rw [hdef]
  have hy1 : ∀ x₁, agdaYInner ce3Gy β p.2 x₁ 0 2 = 0 := by
    intro x₁
    rw [agdaYInner_succ_of_lt _ _ _ _ _ (by omega), agdaYInner_succ_of_lt _ _ _ _ _ (by omega),
      agdaYInner_zero]
    simp [ce3Gy]
  have hx1 : agdaXInner (ce3Gx σ) α p.1 x 0 2 =
      (1 - α) ^ 2 * x + (if p.1 0 = 0 then 1 else -1) * α ^ 2 * σ := by
    rw [agdaXInner_succ_of_lt _ _ _ _ _ (by omega), agdaXInner_succ_of_lt _ _ _ _ _ (by omega),
      agdaXInner_zero]
    have hp : (p.1 0 = 0 ∧ p.1 1 = 1) ∨ (p.1 0 = 1 ∧ p.1 1 = 0) := by
      have hinj : p.1 0 ≠ p.1 1 := p.1.injective.ne (by decide)
      match h0 : p.1 0, h1 : p.1 1 with
      | ⟨0, _⟩, ⟨1, _⟩ => exact Or.inl ⟨rfl, rfl⟩
      | ⟨1, _⟩, ⟨0, _⟩ => exact Or.inr ⟨rfl, rfl⟩
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd (h0.trans h1.symm) hinj
      | ⟨1, _⟩, ⟨1, _⟩ => exact absurd (h0.trans h1.symm) hinj
    have hidx0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
    have hidx1 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
    rcases hp with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simp only [hidx0, hidx1, Fin.isValue, h0, h1, ↓reduceIte, ce3Gx, one_ne_zero]
      ring
    · simp only [hidx0, hidx1, Fin.isValue, h0, h1, one_ne_zero, ↓reduceIte, ce3Gx]
      ring
  rw [hy1, hx1]

private theorem ce3_agdaWorRun_snd_zero (σ α β x₀ : ℝ) :
    ∀ {K : ℕ} (ps : Fin K → Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)),
      (WithLp.ofLp (agdaWorRun (ce3Gx σ) ce3Gy α β ps (WithLp.toLp 2 (x₀, 0)))).2 = 0
  | 0, _ => by simp
  | K + 1, ps => by
    rw [agdaWorRun_succ]
    set prev := agdaWorRun (ce3Gx σ) ce3Gy α β (fun j ↦ ps j.castSucc) (WithLp.toLp 2 (x₀, 0))
    have hprev : (WithLp.ofLp prev).2 = 0 := ce3_agdaWorRun_snd_zero σ α β x₀ _
    have htoLp : prev = WithLp.toLp 2 ((WithLp.ofLp prev).1, 0) :=
      (WithLp.equiv 2 (ℝ × ℝ)).injective (Prod.ext rfl hprev)
    rw [htoLp, ce3_agdaEpoch_eq]

private theorem ce3_unifExpect_epoch (σ lam α β x : ℝ) :
    unifExpect (fun p : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) ↦
      lyapunov (avgObj (ce3Obj σ)) lam
        (agdaEpoch (ce3Gx σ) ce3Gy α β p (WithLp.toLp 2 (x, 0)))) =
      (1 - α) ^ 4 * (x ^ 2 / 2) + α ^ 4 * σ ^ 2 / 2 := by
  rw [unifExpect_real_eq]
  have hcard : (Fintype.card (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) : ℝ) = 4 := by
    simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
    norm_num
  rw [hcard, Fintype.sum_prod_type]
  simp only [ce3_agdaEpoch_eq, ce3_lyapunov_zero]
  simp only [sum_perm_fin_two, Equiv.Perm.one_apply, Equiv.swap_apply_left, Fin.isValue,
    ↓reduceIte, one_ne_zero]
  norm_num
  ring

private theorem ce3_unifExpect_rec (σ lam α β x₀ : ℝ) (K : ℕ) :
    unifExpect (fun ps : Fin (K + 1) → Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) ↦
      lyapunov (avgObj (ce3Obj σ)) lam
        (agdaWorRun (ce3Gx σ) ce3Gy α β ps (WithLp.toLp 2 (x₀, 0)))) =
      (1 - α) ^ 4 * unifExpect (fun ps : Fin K → Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) ↦
        lyapunov (avgObj (ce3Obj σ)) lam
          (agdaWorRun (ce3Gx σ) ce3Gy α β ps (WithLp.toLp 2 (x₀, 0)))) +
        α ^ 4 * σ ^ 2 / 2 := by
  rw [unifExpect_fin_succ]
  have hinner : ∀ prev : Fin K → Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2),
      unifExpect (fun last : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) ↦
        lyapunov (avgObj (ce3Obj σ)) lam
          (agdaWorRun (ce3Gx σ) ce3Gy α β (Fin.snoc prev last) (WithLp.toLp 2 (x₀, 0)))) =
      (1 - α) ^ 4 * lyapunov (avgObj (ce3Obj σ)) lam
          (agdaWorRun (ce3Gx σ) ce3Gy α β prev (WithLp.toLp 2 (x₀, 0))) +
        α ^ 4 * σ ^ 2 / 2 := by
    intro prev
    set zprev := agdaWorRun (ce3Gx σ) ce3Gy α β prev (WithLp.toLp 2 (x₀, 0))
    have hsnd : (WithLp.ofLp zprev).2 = 0 := ce3_agdaWorRun_snd_zero σ α β x₀ prev
    have hz : zprev = WithLp.toLp 2 ((WithLp.ofLp zprev).1, 0) :=
      (WithLp.equiv 2 (ℝ × ℝ)).injective (Prod.ext rfl hsnd)
    have hstep : ∀ last : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2),
        agdaWorRun (ce3Gx σ) ce3Gy α β (Fin.snoc prev last) (WithLp.toLp 2 (x₀, 0)) =
          agdaEpoch (ce3Gx σ) ce3Gy α β last (WithLp.toLp 2 ((WithLp.ofLp zprev).1, 0)) := by
      intro last
      rw [agdaWorRun_succ, Fin.snoc_last]
      have hcast : (fun j : Fin K ↦
          Fin.snoc (α := fun _ ↦ Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) prev last j.castSucc) =
          prev := by
        funext j
        simp [Fin.snoc_castSucc]
      rw [hcast]
      change agdaEpoch (ce3Gx σ) ce3Gy α β last zprev = _
      rw [← hz]
    simp only [hstep, ce3_unifExpect_epoch]
    rw [hz, ce3_lyapunov_zero]
  simp_rw [hinner]
  rw [unifExpect_add, unifExpect_const_mul, unifExpect_const]

private theorem ce3_unifExpect_ge (σ lam α β x₀ : ℝ) :
    ∀ K : ℕ,
      (1 - α) ^ (4 * K) * (x₀ ^ 2 / 2) ≤
        unifExpect (fun ps : Fin K → Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) ↦
          lyapunov (avgObj (ce3Obj σ)) lam
            (agdaWorRun (ce3Gx σ) ce3Gy α β ps (WithLp.toLp 2 (x₀, 0))))
  | 0 => by
    have hconst : (fun ps : Fin 0 → Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) ↦
        lyapunov (avgObj (ce3Obj σ)) lam
          (agdaWorRun (ce3Gx σ) ce3Gy α β ps (WithLp.toLp 2 (x₀, 0)))) =
        fun _ ↦ x₀ ^ 2 / 2 := by
      funext ps
      rw [agdaWorRun_zero, ce3_lyapunov_zero]
    rw [hconst, unifExpect_const, mul_zero, pow_zero, one_mul]
  | K + 1 => by
    rw [ce3_unifExpect_rec]
    have ih := ce3_unifExpect_ge σ lam α β x₀ K
    have h4 : (1 - α) ^ (4 * (K + 1)) = (1 - α) ^ 4 * (1 - α) ^ (4 * K) := by
      rw [Nat.mul_add, Nat.mul_one, pow_add, mul_comm]
    have hnonneg4 : 0 ≤ (1 - α) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
      exact sq_nonneg _
    have hterm : 0 ≤ α ^ 4 * σ ^ 2 / 2 := by
      have ha4 : 0 ≤ α ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
        exact sq_nonneg _
      positivity
    rw [h4, mul_assoc]
    linarith [mul_le_mul_of_nonneg_left ih hnonneg4]

private theorem ce3_unifExpect_ge_noise (σ lam α β x₀ : ℝ) :
    ∀ K : ℕ, 1 ≤ K →
      α ^ 4 * σ ^ 2 / 2 ≤
        unifExpect (fun ps : Fin K → Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) ↦
          lyapunov (avgObj (ce3Obj σ)) lam
            (agdaWorRun (ce3Gx σ) ce3Gy α β ps (WithLp.toLp 2 (x₀, 0))))
  | 0, h => by omega
  | K + 1, _ => by
    rw [ce3_unifExpect_rec]
    have hnonneg_base : 0 ≤ (1 - α) ^ (4 * K) * (x₀ ^ 2 / 2) := by
      have h4k : 0 ≤ (1 - α) ^ (4 * K) := by
        rw [show 4 * K = (2 * K) * 2 by omega, pow_mul]
        exact sq_nonneg _
      positivity
    have hnonneg4 : 0 ≤ (1 - α) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
      exact sq_nonneg _
    have he := hnonneg_base.trans (ce3_unifExpect_ge σ lam α β x₀ K)
    linarith [mul_nonneg hnonneg4 he]

private theorem ce3_rr_rhs_lt (V₀ c σ : ℝ)
    (hV₀ : V₀ = 1 / (Real.sqrt 2 * 50)) :
    Real.exp (-(50 : ℝ) / (365 * 1 ^ 3)) * V₀ +
      (1 + c * 1 ^ 8 * σ ^ 2 * (Real.log (V₀ * Real.sqrt 2 * 50)) ^ 2) /
        (1 * 2 * 50 ^ 2) < (91 / 100 : ℝ) * V₀ := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hlog_arg : V₀ * Real.sqrt 2 * 50 = 1 := by
    rw [hV₀]
    field_simp
  rw [hlog_arg, Real.log_one]
  have hexp_lt : Real.exp (-(50 : ℝ) / (365 * 1 ^ 3)) < 8 / 9 := exp_neg_fifty_div_365_lt
  have hV₀_pos : 0 < V₀ := by
    rw [hV₀]
    positivity
  have hsqrt_lt : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hV₀_gt : (1 / 100 : ℝ) < V₀ := by
    rw [hV₀]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hterm1 : Real.exp (-(50 : ℝ) / (365 * 1 ^ 3)) * V₀ < (8 / 9 : ℝ) * V₀ :=
    mul_lt_mul_of_pos_right hexp_lt hV₀_pos
  have hterm2 :
      (1 + c * 1 ^ 8 * σ ^ 2 * 0 ^ 2) / (1 * 2 * 50 ^ 2) < (1 / 50 : ℝ) * V₀ := by
    norm_num
    linarith
  linarith

/-- At `K = 50` and `V_λ(z₀) = 1 / (√2 · 50)` (`log = 0`), the paper's AGDA-RR step size
`α_rr` vanishes so the iterates stay at `z₀` and violate the claimed AGDA-RR bound for every
constant `c`. -/
theorem ce3_agda_rr_zero_stepsize_counterexample (c : ℝ) :
    let x₀ : ℝ := Real.sqrt (2 / (Real.sqrt 2 * 50))
    let z₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (x₀, 0)
    let V₀ : ℝ := lyapunov (avgObj (ce3Obj 1)) (1 / 10) z₀
    let α := min (1 / (5 * (73 / 2 : ℝ) * 2 * 1))
      (4 * Real.log (V₀ * Real.sqrt 2 * 50) / (1 * 2 * 50))
    V₀ = 1 / (Real.sqrt 2 * 50) ∧
      α = 0 ∧
      Real.exp (-(50 : ℝ) / (365 * 1 ^ 3)) * V₀ +
        (1 + c * 1 ^ 8 * 1 ^ 2 * (Real.log (V₀ * Real.sqrt 2 * 50)) ^ 2) /
          (1 * 2 * 50 ^ 2) <
        unifExpect (fun ps : Fin 50 → Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) ↦
          lyapunov (avgObj (ce3Obj 1)) (1 / 10)
            (agdaWorRun (ce3Gx 1) ce3Gy α ((73 / 2) * α) ps z₀)) := by
  dsimp only
  have hV₀ : lyapunov (avgObj (ce3Obj 1)) (1 / 10)
      (WithLp.toLp 2 (Real.sqrt (2 / (Real.sqrt 2 * 50)), 0)) =
      1 / (Real.sqrt 2 * 50) := by
    rw [ce3_lyapunov_zero, Real.sq_sqrt (by positivity)]
    ring
  have hlog : Real.log (lyapunov (avgObj (ce3Obj 1)) (1 / 10)
      (WithLp.toLp 2 (Real.sqrt (2 / (Real.sqrt 2 * 50)), 0)) * Real.sqrt 2 * 50) = 0 := by
    rw [hV₀]
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have h1 : (1 / (Real.sqrt 2 * 50)) * Real.sqrt 2 * 50 = 1 := by field_simp
    rw [h1, Real.log_one]
  have hα : min (1 / (5 * (73 / 2 : ℝ) * 2 * 1))
      (4 * Real.log (lyapunov (avgObj (ce3Obj 1)) (1 / 10)
        (WithLp.toLp 2 (Real.sqrt (2 / (Real.sqrt 2 * 50)), 0)) * Real.sqrt 2 * 50) /
        (1 * 2 * 50)) = 0 := by
    rw [hlog]
    norm_num
  refine ⟨hV₀, hα, ?_⟩
  rw [hα]
  have hrhs := ce3_rr_rhs_lt (lyapunov (avgObj (ce3Obj 1)) (1 / 10)
      (WithLp.toLp 2 (Real.sqrt (2 / (Real.sqrt 2 * 50)), 0))) c 1 hV₀
  have hge := ce3_unifExpect_ge 1 (1 / 10) 0 ((73 / 2) * 0)
    (Real.sqrt (2 / (Real.sqrt 2 * 50))) 50
  rw [sub_zero, one_pow, one_mul, Real.sq_sqrt (by positivity)] at hge
  have hV₀_pos : 0 < lyapunov (avgObj (ce3Obj 1)) (1 / 10)
      (WithLp.toLp 2 (Real.sqrt (2 / (Real.sqrt 2 * 50)), 0)) := by
    rw [hV₀]
    positivity
  have hx₀_eq : 2 / (Real.sqrt 2 * 50) / 2 = lyapunov (avgObj (ce3Obj 1)) (1 / 10)
      (WithLp.toLp 2 (Real.sqrt (2 / (Real.sqrt 2 * 50)), 0)) := by
    rw [hV₀]
    ring
  rw [hx₀_eq] at hge
  linarith

/-- Stronger AGDA-RR counterexample at `K = 50`, `σ = 10^9`, `V_λ(z₀) = 1 / (√2 · 50)`:
no step size `α : ℝ` and no constant `c : ℝ` satisfies the claimed `thm:agda-rr` /
`app-thm:agda-rr-convergence` final bound. -/
theorem ce3_agda_rr_counterexample (α c : ℝ) :
    let σ : ℝ := 10 ^ 9
    let x₀ : ℝ := Real.sqrt (2 / (Real.sqrt 2 * 50))
    let z₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (x₀, 0)
    let V₀ : ℝ := lyapunov (avgObj (ce3Obj σ)) (1 / 10) z₀
    Real.exp (-(50 : ℝ) / (365 * 1 ^ 3)) * V₀ +
      (1 + c * 1 ^ 8 * σ ^ 2 * (Real.log (V₀ * Real.sqrt 2 * 50)) ^ 2) /
        (1 * 2 * 50 ^ 2) <
      unifExpect (fun ps : Fin 50 → Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) ↦
        lyapunov (avgObj (ce3Obj σ)) (1 / 10)
          (agdaWorRun (ce3Gx σ) ce3Gy α ((73 / 2) * α) ps z₀)) := by
  dsimp only
  have hV₀ : lyapunov (avgObj (ce3Obj (10 ^ 9))) (1 / 10)
      (WithLp.toLp 2 (Real.sqrt (2 / (Real.sqrt 2 * 50)), 0)) =
      1 / (Real.sqrt 2 * 50) := by
    rw [ce3_lyapunov_zero, Real.sq_sqrt (by positivity)]
    ring
  have hV₀_pos : 0 < lyapunov (avgObj (ce3Obj (10 ^ 9))) (1 / 10)
      (WithLp.toLp 2 (Real.sqrt (2 / (Real.sqrt 2 * 50)), 0)) := by
    rw [hV₀]
    positivity
  have hx₀_eq : Real.sqrt (2 / (Real.sqrt 2 * 50)) ^ 2 / 2 =
      lyapunov (avgObj (ce3Obj (10 ^ 9))) (1 / 10)
        (WithLp.toLp 2 (Real.sqrt (2 / (Real.sqrt 2 * 50)), 0)) := by
    rw [Real.sq_sqrt (by positivity), hV₀]
    ring
  have hrhs := ce3_rr_rhs_lt _ c (10 ^ 9) hV₀
  by_cases hα0 : α < 0
  · have hge := ce3_unifExpect_ge (10 ^ 9) (1 / 10) α ((73 / 2) * α)
      (Real.sqrt (2 / (Real.sqrt 2 * 50))) 50
    rw [hx₀_eq] at hge
    have hpow : (1 : ℝ) ≤ (1 - α) ^ (4 * 50) := one_le_pow₀ (by linarith)
    have hV_le := mul_le_mul_of_nonneg_right hpow hV₀_pos.le
    rw [one_mul] at hV_le
    linarith
  · push Not at hα0
    by_cases hαs : α ≤ 1 / 4000
    · have hge := ce3_unifExpect_ge (10 ^ 9) (1 / 10) α ((73 / 2) * α)
        (Real.sqrt (2 / (Real.sqrt 2 * 50))) 50
      rw [hx₀_eq] at hge
      have hbern := one_add_mul_sub_le_pow (a := 1 - α) (by linarith) (4 * 50)
      have h95 : (95 / 100 : ℝ) ≤ (1 - α) ^ (4 * 50) := by
        have hlin : (95 / 100 : ℝ) ≤ 1 + ((4 * 50 : ℕ) : ℝ) * (1 - α - 1) := by
          push_cast
          linarith
        exact hlin.trans hbern
      have h95V := mul_le_mul_of_nonneg_right h95 hV₀_pos.le
      linarith
    · push Not at hαs
      have hge := ce3_unifExpect_ge_noise (10 ^ 9) (1 / 10) α ((73 / 2) * α)
        (Real.sqrt (2 / (Real.sqrt 2 * 50))) 50 (by omega)
      have hpow4 : (1 / 4000 : ℝ) ^ 4 < α ^ 4 := by
        gcongr
      have hnoise : (1 : ℝ) < α ^ 4 * (10 ^ 9 : ℝ) ^ 2 / 2 := by
        have hnum : (1 : ℝ) < (1 / 4000 : ℝ) ^ 4 * (10 ^ 9 : ℝ) ^ 2 / 2 := by norm_num
        have hmul := mul_lt_mul_of_pos_right hpow4 (by positivity : (0 : ℝ) < (10 ^ 9 : ℝ) ^ 2 / 2)
        linarith
      have hV₀_lt1 : lyapunov (avgObj (ce3Obj (10 ^ 9))) (1 / 10)
          (WithLp.toLp 2 (Real.sqrt (2 / (Real.sqrt 2 * 50)), 0)) < 1 := by
        rw [hV₀]
        have hsqrt_gt : 1 < Real.sqrt 2 := by
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
        exact (div_lt_one (by nlinarith)).2 (by nlinarith)
      linarith

private theorem ce3_as_id_run_lower {σ α β x₀ : ℝ} (hσ : 0 ≤ σ) (hx₀ : 0 ≤ x₀) :
    ∀ k : ℕ,
      let z := agdaWorRun (ce3Gx σ) ce3Gy α β (fun _ : Fin k ↦ (1, 1)) (WithLp.toLp 2 (x₀, 0))
      (WithLp.ofLp z).2 = 0 ∧
        (1 - α) ^ (2 * k) * x₀ ≤ (WithLp.ofLp z).1 ∧
        (1 ≤ k → α ^ 2 * σ ≤ (WithLp.ofLp z).1)
  | 0 => by
    simp [agdaWorRun_zero]
  | k + 1 => by
    dsimp only
    rw [agdaWorRun_succ]
    have ih := ce3_as_id_run_lower (σ := σ) (α := α) (β := β) (x₀ := x₀) hσ hx₀ k
    set zprev := agdaWorRun (ce3Gx σ) ce3Gy α β (fun _ : Fin k ↦ (1, 1))
      (WithLp.toLp 2 (x₀, 0))
    have hzprev : zprev = WithLp.toLp 2 ((WithLp.ofLp zprev).1, 0) :=
      (WithLp.equiv 2 (ℝ × ℝ)).injective (Prod.ext rfl ih.1)
    have hstep : agdaEpoch (ce3Gx σ) ce3Gy α β (1, 1) zprev =
        WithLp.toLp 2 ((1 - α) ^ 2 * (WithLp.ofLp zprev).1 + α ^ 2 * σ, 0) := by
      conv_lhs => rw [hzprev, ce3_agdaEpoch_eq]
      simp
    change (WithLp.ofLp (agdaEpoch (ce3Gx σ) ce3Gy α β (1, 1) zprev)).2 = 0 ∧ _
    rw [hstep]
    simp only [true_and]
    have hx_nonneg : 0 ≤ (WithLp.ofLp zprev).1 := by
      have h2k : 0 ≤ (1 - α) ^ (2 * k) := by rw [mul_comm, pow_mul]; exact sq_nonneg _
      exact (mul_nonneg h2k hx₀).trans ih.2.1
    have h2sq : 0 ≤ (1 - α) ^ 2 := sq_nonneg _
    have hnoise : 0 ≤ α ^ 2 * σ := mul_nonneg (sq_nonneg _) hσ
    refine ⟨?_, fun _ ↦ ?_⟩
    · have hpow : (1 - α) ^ (2 * (k + 1)) = (1 - α) ^ 2 * (1 - α) ^ (2 * k) := by
        rw [Nat.mul_add, Nat.mul_one, pow_add, mul_comm]
      rw [hpow, mul_assoc]
      linarith [mul_le_mul_of_nonneg_left ih.2.1 h2sq]
    · linarith [mul_nonneg h2sq hx_nonneg]

/-- AGDA-AS counterexample at `K = 50`, `σ = 10^9`, `V_λ(z₀) = 1 / 50` (`log = 0`):
no step size `α : ℝ` and no constant `cHat : ℝ` satisfies the claimed `thm:agda-rr` /
`app-thm:agda-as-convergence` worst-case bound over permutation schedules `ps`. -/
theorem ce3_agda_as_counterexample (α cHat : ℝ) :
    let σ : ℝ := 10 ^ 9
    let x₀ : ℝ := Real.sqrt (2 / 50)
    let z₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (x₀, 0)
    let V₀ : ℝ := lyapunov (avgObj (ce3Obj σ)) (1 / 10) z₀
    ∃ ps : Fin 50 → Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2),
      Real.exp (-(50 : ℝ) / (365 * 1 ^ 3)) * V₀ +
        (1 + cHat * 1 ^ 8 * σ ^ 2 * (Real.log (V₀ * 50)) ^ 2) /
          (1 * 50 ^ 2) <
        lyapunov (avgObj (ce3Obj σ)) (1 / 10)
          (agdaWorRun (ce3Gx σ) ce3Gy α ((73 / 2) * α) ps z₀) := by
  dsimp only
  refine ⟨fun _ ↦ (1, 1), ?_⟩
  have hV₀ : lyapunov (avgObj (ce3Obj (10 ^ 9))) (1 / 10)
      (WithLp.toLp 2 (Real.sqrt (2 / 50), 0)) = 1 / 50 := by
    rw [ce3_lyapunov_zero, Real.sq_sqrt (by norm_num)]
    norm_num
  have hlog : Real.log (lyapunov (avgObj (ce3Obj (10 ^ 9))) (1 / 10)
      (WithLp.toLp 2 (Real.sqrt (2 / 50), 0)) * 50) = 0 := by
    rw [hV₀]
    norm_num
  rw [hlog]
  have hrhs : Real.exp (-(50 : ℝ) / (365 * 1 ^ 3)) *
      lyapunov (avgObj (ce3Obj (10 ^ 9))) (1 / 10) (WithLp.toLp 2 (Real.sqrt (2 / 50), 0)) +
      (1 + cHat * 1 ^ 8 * (10 ^ 9 : ℝ) ^ 2 * 0 ^ 2) / (1 * 50 ^ 2) <
        (91 / 100 : ℝ) * (1 / 50) := by
    rw [hV₀]
    have hexp_lt := exp_neg_fifty_div_365_lt
    have hmul : Real.exp (-(50 : ℝ) / (365 * 1 ^ 3)) * (1 / 50) < (8 / 9 : ℝ) * (1 / 50) :=
      mul_lt_mul_of_pos_right hexp_lt (by norm_num)
    norm_num at hmul ⊢
    linarith
  have hrun := ce3_as_id_run_lower (σ := (10 ^ 9 : ℝ)) (α := α) (β := (73 / 2) * α)
    (x₀ := Real.sqrt (2 / 50)) (by positivity) (Real.sqrt_nonneg _) 50
  set z₁ := agdaWorRun (ce3Gx (10 ^ 9)) ce3Gy α ((73 / 2) * α)
    (fun _ : Fin 50 ↦ (1, 1)) (WithLp.toLp 2 (Real.sqrt (2 / 50), 0))
  have hz₁ : z₁ = WithLp.toLp 2 ((WithLp.ofLp z₁).1, 0) :=
    (WithLp.equiv 2 (ℝ × ℝ)).injective (Prod.ext rfl hrun.1)
  have hV₁ : lyapunov (avgObj (ce3Obj (10 ^ 9))) (1 / 10) z₁ = (WithLp.ofLp z₁).1 ^ 2 / 2 := by
    conv_lhs => rw [hz₁, ce3_lyapunov_zero]
  rw [hV₁]
  by_cases hα0 : α < 0
  · have hpow : (1 : ℝ) ≤ (1 - α) ^ (2 * 50) := one_le_pow₀ (by linarith)
    have hlow : Real.sqrt (2 / 50) ≤ (WithLp.ofLp z₁).1 := by
      have h1 : Real.sqrt (2 / 50) ≤ (1 - α) ^ (2 * 50) * Real.sqrt (2 / 50) :=
        le_mul_of_one_le_left (Real.sqrt_nonneg _) hpow
      exact h1.trans hrun.2.1
    have hsq : (1 / 50 : ℝ) ≤ (WithLp.ofLp z₁).1 ^ 2 / 2 := by
      have hsq' : Real.sqrt (2 / 50) ^ 2 ≤ (WithLp.ofLp z₁).1 ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hlow 2
      rw [Real.sq_sqrt (by norm_num)] at hsq'
      linarith
    linarith
  · push Not at hα0
    by_cases hαs : α ≤ 1 / 4000
    · have hbern := one_add_mul_sub_le_pow (a := 1 - α) (by linarith) (2 * 50)
      have h97 : (97 / 100 : ℝ) ≤ (1 - α) ^ (2 * 50) := by
        have hlin : (97 / 100 : ℝ) ≤ 1 + ((2 * 50 : ℕ) : ℝ) * (1 - α - 1) := by
          push_cast
          linarith
        exact hlin.trans hbern
      have hlow : (97 / 100 : ℝ) * Real.sqrt (2 / 50) ≤ (WithLp.ofLp z₁).1 :=
        (mul_le_mul_of_nonneg_right h97 (Real.sqrt_nonneg _)).trans hrun.2.1
      have hsq : (94 / 100 : ℝ) * (1 / 50) ≤ (WithLp.ofLp z₁).1 ^ 2 / 2 := by
        have hsq' : ((97 / 100 : ℝ) * Real.sqrt (2 / 50)) ^ 2 ≤ (WithLp.ofLp z₁).1 ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlow 2
        rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq'
        linarith
      linarith
    · push Not at hαs
      have hlow : α ^ 2 * (10 ^ 9 : ℝ) ≤ (WithLp.ofLp z₁).1 := hrun.2.2 (by omega)
      have hsq : (1 : ℝ) < (WithLp.ofLp z₁).1 ^ 2 / 2 := by
        have hpow4 : (1 / 4000 : ℝ) ^ 4 < α ^ 4 := by gcongr
        have hsq' : (α ^ 2 * (10 ^ 9 : ℝ)) ^ 2 ≤ (WithLp.ofLp z₁).1 ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlow 2
        have hnum : (1 : ℝ) < (1 / 4000 : ℝ) ^ 4 * (10 ^ 9 : ℝ) ^ 2 / 2 := by norm_num
        have hmul := mul_lt_mul_of_pos_right hpow4 (by positivity : (0 : ℝ) < (10 ^ 9 : ℝ) ^ 2 / 2)
        have heq : (α ^ 2 * (10 ^ 9 : ℝ)) ^ 2 / 2 = α ^ 4 * (10 ^ 9 : ℝ) ^ 2 / 2 := by ring
        linarith
      linarith

/-- Proof step `exp (-2 log (V √n K)) V ≤ 1 / (n K^2)` in `supplement.tex:1374` requires
`1 ≤ V`, failing at `V = 10⁻¹⁰`, `n = 1`, `K = 10¹¹` even though `1 < V √n K`. -/
theorem ce3_exp_log_step_fails :
    let V : ℝ := 1 / 10 ^ 10
    let n : ℕ := 1
    let K : ℕ := 10 ^ 11
    1 < V * Real.sqrt n * K ∧
      1 / ((n : ℝ) * (K : ℝ) ^ 2) < Real.exp (-2 * Real.log (V * Real.sqrt n * K)) * V := by
  dsimp only
  have harg : (1 / 10 ^ 10 : ℝ) * Real.sqrt (1 : ℕ) * (10 ^ 11 : ℕ) = 10 := by
    norm_num
  rw [harg]
  refine ⟨by norm_num, ?_⟩
  have hexp : Real.exp (-2 * Real.log 10) = 1 / 100 := by
    rw [show (-2 : ℝ) * Real.log 10 = -(Real.log 10 + Real.log 10) by ring, Real.exp_neg,
      Real.exp_add, Real.exp_log (by norm_num)]
    norm_num
  rw [hexp]
  norm_num

end Counterexample3

/-! ### Counterexample 4: Factor-of-2 Constant in `app-lem:2pl-argmax-lip` -/

section Counterexample4

/-- Saddle quadratic `F(x, y) = x^2 / 2 + 10 x y - y^2 / 2` on `WithLp 2 (ℝ × ℝ)`. -/
noncomputable def ce4Obj (z : WithLp 2 (ℝ × ℝ)) : ℝ :=
  (WithLp.ofLp z).1 ^ 2 / 2 + 10 * (WithLp.ofLp z).1 * (WithLp.ofLp z).2 -
    (WithLp.ofLp z).2 ^ 2 / 2

/-- Partial `x`-gradient `gx(x, y) = x + 10 y` of `ce4Obj`. -/
noncomputable def ce4Gx (z : WithLp 2 (ℝ × ℝ)) : ℝ :=
  (WithLp.ofLp z).1 + 10 * (WithLp.ofLp z).2

/-- Partial `y`-gradient `gy(x, y) = 10 x - y` of `ce4Obj`. -/
noncomputable def ce4Gy (z : WithLp 2 (ℝ × ℝ)) : ℝ :=
  10 * (WithLp.ofLp z).1 - (WithLp.ofLp z).2

/-- `ce4Obj` has `√101`-Lipschitz gradient `(ce4Gx, ce4Gy)` on `WithLp 2 (ℝ × ℝ)`. -/
theorem ce4_hasLipschitzGrad :
    TauCeti.HasLipschitzGrad (Real.sqrt 101) ce4Obj (fun z ↦ WithLp.toLp 2 (ce4Gx z, ce4Gy z)) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨Real.sqrt_nonneg _, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
  · have hx := withLp_fst_hasFDerivAt z
    have hy := withLp_snd_hasFDerivAt z
    have hq1 := (hx.mul hx).const_mul (2⁻¹ : ℝ)
    have hcross := (hx.const_mul 10).mul hy
    have hq2 := (hy.mul hy).const_mul (2⁻¹ : ℝ)
    have hsum := (hq1.add hcross).sub hq2
    convert hsum using 1
    · funext w
      simp only [ce4Obj, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, sq]
      ring
    · ext v
      simp only [innerSL_apply_apply, WithLp.prod_inner_apply, add_apply, sub_apply, smul_apply,
        WithLp.fstL_apply, WithLp.sndL_apply, WithLp.ofLp_fst,
        WithLp.ofLp_snd, ce4Gx, ce4Gy, RCLike.inner_apply, conj_trivial, smul_eq_mul]
      ring
  · have hsq : ‖WithLp.toLp 2 (ce4Gx z₁, ce4Gy z₁) - WithLp.toLp 2 (ce4Gx z₂, ce4Gy z₂)‖ ^ 2 ≤
        (Real.sqrt 101 * ‖z₁ - z₂‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), WithLp.prod_norm_sq_eq_of_L2,
        WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd,
        WithLp.ofLp_fst, WithLp.ofLp_snd, ce4Gx, ce4Gy, Real.norm_eq_abs, sq_abs]
      linarith [show
        ((WithLp.ofLp z₁).1 + 10 * (WithLp.ofLp z₁).2 -
            ((WithLp.ofLp z₂).1 + 10 * (WithLp.ofLp z₂).2)) ^ 2 +
          (10 * (WithLp.ofLp z₁).1 - (WithLp.ofLp z₁).2 -
            (10 * (WithLp.ofLp z₂).1 - (WithLp.ofLp z₂).2)) ^ 2 =
        101 * (((WithLp.ofLp z₁).1 - (WithLp.ofLp z₂).1) ^ 2 +
          ((WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2) ^ 2) by ring]
    nlinarith [norm_nonneg (WithLp.toLp 2 (ce4Gx z₁, ce4Gy z₁) -
      WithLp.toLp 2 (ce4Gx z₂, ce4Gy z₂)),
      mul_nonneg (Real.sqrt_nonneg 101) (norm_nonneg (z₁ - z₂))]

/-- For every `x : ℝ`, the unique inner maximizer of `ce4Obj (x, ·)` is `10 * x`. -/
theorem ce4_argmaxSet (x : ℝ) : argmaxSet ce4Obj x = {10 * x} := by
  ext y
  rw [mem_argmaxSet_iff, Set.mem_singleton_iff]
  constructor
  · intro hy
    have h10 := hy (10 * x)
    simp only [ce4Obj] at h10
    have hsq : (y - 10 * x) ^ 2 ≤ 0 := by linarith
    have h0 : y - 10 * x = 0 := sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))
    linarith
  · rintro rfl y'
    simp only [ce4Obj]
    linarith [sq_nonneg (y' - 10 * x)]

/-- `ce4Obj` satisfies the two-sided PŁ condition with `μ₁ = 1`, `μ₂ = 1`. -/
theorem ce4_isTwoSidedPL : IsTwoSidedPL 1 1 ce4Obj ce4Gx ce4Gy := by
  rw [isTwoSidedPL_def]
  have hmax : ∀ x : ℝ, (10 * x) ∈ argmaxSet ce4Obj x := fun x ↦ by
    rw [ce4_argmaxSet]
    exact Set.mem_singleton _
  have hmin : ∀ y : ℝ, (-10 * y) ∈
      {x : ℝ | IsMinOn (fun x' : ℝ ↦ ce4Obj (WithLp.toLp 2 (x', y))) Set.univ x} := by
    intro y
    change IsMinOn (fun x' : ℝ ↦ ce4Obj (WithLp.toLp 2 (x', y))) Set.univ (-10 * y)
    rw [isMinOn_univ_iff]
    intro x'
    simp only [ce4Obj]
    linarith [sq_nonneg (x' + 10 * y)]
  refine ⟨zero_lt_one, zero_lt_one, fun x ↦ ⟨10 * x, hmax x⟩, fun y ↦ ⟨-10 * y, hmin y⟩, ?_, ?_⟩
  · intro x y
    have hsInf :
        sInf ((fun x' : ℝ ↦ ce4Obj (WithLp.toLp 2 (x', y))) '' Set.univ) =
          -(101 / 2) * y ^ 2 := by
      refine IsLeast.csInf_eq ⟨⟨-10 * y, Set.mem_univ _, by simp [ce4Obj]; ring⟩, ?_⟩
      rintro _ ⟨x', -, rfl⟩
      simp only [ce4Obj]
      linarith [sq_nonneg (x' + 10 * y)]
    rw [hsInf]
    simp only [ce4Obj, ce4Gx, Real.norm_eq_abs, sq_abs]
    linarith [show 2 * 1 * (x ^ 2 / 2 + 10 * x * y - y ^ 2 / 2 - -(101 / 2) * y ^ 2) =
      (x + 10 * y) ^ 2 by ring]
  · intro x y
    rw [bestResponse_eq_of_mem_argmaxSet (hmax x)]
    simp only [ce4Obj, ce4Gy, Real.norm_eq_abs, sq_abs]
    linarith [show 2 * 1 * ((x ^ 2 / 2 + 10 * x * (10 * x) - (10 * x) ^ 2 / 2) -
        (x ^ 2 / 2 + 10 * x * y - y ^ 2 / 2)) = (10 * x - y) ^ 2 by ring]

/-- Counterexample to the `l / (2 μ₂)` constant in `app-lem:2pl-argmax-lip`: at `x₁ = 0`,
`x₂ = 1`, we have `0 ∈ argmaxSet ce4Obj 0`, while every `y₂ ∈ argmaxSet ce4Obj 1` has
`‖0 - y₂‖ = 10 > √101 / 2`. -/
theorem ce4_argmax_lip_counterexample :
    (0 : ℝ) ∈ argmaxSet ce4Obj 0 ∧
      ∀ y₂ ∈ argmaxSet ce4Obj 1, Real.sqrt 101 / (2 * 1) * ‖(0 : ℝ) - 1‖ < ‖(0 : ℝ) - y₂‖ := by
  refine ⟨?_, ?_⟩
  · rw [ce4_argmaxSet, mul_zero]
    exact Set.mem_singleton _
  · intro y₂ hy₂
    rw [ce4_argmaxSet, mul_one, Set.mem_singleton_iff] at hy₂
    subst hy₂
    have hsqrt : Real.sqrt 101 < 20 := by
      have hsq : Real.sqrt 101 ^ 2 < 20 ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg 101]
    norm_num
    linarith

end Counterexample4

end Papers.arxiv_2206_02953
