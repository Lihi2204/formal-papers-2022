module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "Applications of a class
   of transformations of complex sequences", arXiv:2212.13305, https://arxiv.org/abs/2212.13305.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13305.FourThreeBounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Papers.arxiv_2212_13305.MishevTransform
import PaperLib.Analysis.Complex.Carlson
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Carlson's Theorem and Domain Topology for the `₄F₃(-1)` Series

This module defines the closed-form Gamma ratio `fourThreeRHS`, establishes its holomorphy in each
parameter, proves the uniform closed-right-half-plane bounds for both `fourThreePairSum` and
`fourThreeRHS` (via Blaschke contraction and Euler's Beta integral), deduces the base identity on
`{n : ℂ | 0 ≤ n.re}` for real `0 < a` and `a + 1 < b` by Carlson's theorem, and provides the
connectedness and openness lemmas for punctured half-planes used in the analytic continuation.

## Main declarations

* `Papers.arxiv_2212_13305.fourThreeRHS`, `Papers.arxiv_2212_13305.fourThreeRHS_def`,
  `Papers.arxiv_2212_13305.fourThreeRHS_natCast`: closed-form Gamma ratio `(a + 1)_n / (b)_n`.
* `Papers.arxiv_2212_13305.differentiableOn_fourThreeRHS_n`,
  `Papers.arxiv_2212_13305.differentiableOn_fourThreeRHS_b`,
  `Papers.arxiv_2212_13305.differentiableOn_fourThreeRHS_a`: holomorphy of `fourThreeRHS`.
* `Papers.arxiv_2212_13305.fourThreePairSum_eq_rhs_of_real_pos`: base Carlson uniqueness step
  on `{n : ℂ | 0 ≤ n.re}` for real `0 < a`, `a + 1 < b`.
* `Papers.arxiv_2212_13305.isPreconnected_open_convex_diff_countable`,
  `Papers.arxiv_2212_13305.isOpen_forall_add_nat_ne_zero`: punctured-half-plane connectedness
  and pole-avoidance openness lemmas.

## Source correspondence

Carlson uniqueness step supporting `ComplexV8.tex`
(`arXiv:2212.13305`), Section 2 and Theorem `\label{threereal}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_13305

open Filter Finset Topology Metric Set MeasureTheory

/-! ### 1. Closed-Form Gamma Ratio and Holomorphy -/

/-- Closed-form Gamma ratio `(a + 1)_n / (b)_n = Γ(a + 1 + n) Γ(b) / (Γ(a + 1) Γ(b + n))`. -/
noncomputable def fourThreeRHS (a b n : ℂ) : ℂ :=
  Complex.Gamma (a + 1 + n) * Complex.Gamma b / (Complex.Gamma (a + 1) * Complex.Gamma (b + n))

/-- Definitional expansion of `fourThreeRHS`. -/
theorem fourThreeRHS_def (a b n : ℂ) :
    fourThreeRHS a b n =
      Complex.Gamma (a + 1 + n) * Complex.Gamma b /
        (Complex.Gamma (a + 1) * Complex.Gamma (b + n)) := by rfl

/-- At `n = (m : ℂ)`, `fourThreeRHS a b (m : ℂ)` agrees with `(a + 1)_m / (b)_m` when neither
`a + 1` nor `b` lies in `{0, -1, -2, …}`. -/
theorem fourThreeRHS_natCast {a b : ℂ}
    (ha1 : ∀ k : ℕ, a + 1 + (k : ℂ) ≠ 0) (hb : ∀ k : ℕ, b + (k : ℂ) ≠ 0) (m : ℕ) :
    fourThreeRHS a b (m : ℂ) =
      (ascPochhammer ℂ m).eval (a + 1) / (ascPochhammer ℂ m).eval b := by
  rw [fourThreeRHS_def]
  have ha1' : ∀ k : ℕ, a + 1 ≠ -(k : ℂ) := fun k hk ↦ ha1 k (by linear_combination hk)
  have hb' : ∀ k : ℕ, b ≠ -(k : ℂ) := fun k hk ↦ hb k (by linear_combination hk)
  have h1 := Complex.Gamma_add_nat_div_Gamma_eq (n := m) (a + 1) ha1'
  have h2 := Complex.Gamma_add_nat_div_Gamma_eq (n := m) b hb'
  have hga : Complex.Gamma (a + 1) ≠ 0 := Complex.Gamma_ne_zero ha1'
  have hgb : Complex.Gamma b ≠ 0 := Complex.Gamma_ne_zero hb'
  have hgb_m : Complex.Gamma (b + (m : ℂ)) ≠ 0 := Complex.Gamma_ne_zero fun k hk ↦
    hb (m + k) (by push_cast; linear_combination hk)
  rw [← h1, ← h2]
  field_simp [hga, hgb, hgb_m]

private lemma differentiableOn_gamma_of_forall {U : Set ℂ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hne : ∀ z ∈ U, ∀ m : ℕ, f z + (m : ℂ) ≠ 0) :
    DifferentiableOn ℂ (fun z ↦ Complex.Gamma (f z)) U := by
  intro z hz
  have hne' : ∀ m : ℕ, f z ≠ -(m : ℂ) := fun m hm ↦ hne z hz m (by linear_combination hm)
  exact (Complex.differentiableAt_Gamma (f z) hne').comp_differentiableWithinAt z (hf z hz)

/-- Holomorphy of `fourThreeRHS a b n` in `n` away from poles of `Γ(a + 1 + n)`. -/
theorem differentiableOn_fourThreeRHS_n {a b : ℂ} {U : Set ℂ}
    (han : ∀ n ∈ U, ∀ m : ℕ, 1 + a + n + (m : ℂ) ≠ 0) :
    DifferentiableOn ℂ (fun n ↦ fourThreeRHS a b n) U := by
  have heq : (fun n ↦ fourThreeRHS a b n) = fun n ↦
      Complex.Gamma (a + 1 + n) * Complex.Gamma b * (Complex.Gamma (a + 1))⁻¹ *
        (Complex.Gamma (b + n))⁻¹ := by
    funext n; rw [fourThreeRHS_def]; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [heq]
  have h1 : DifferentiableOn ℂ (fun n ↦ Complex.Gamma (a + 1 + n)) U :=
    differentiableOn_gamma_of_forall ((differentiableOn_const _).add differentiableOn_id)
      fun n hn m ↦ by convert han n hn m using 1; ring
  have h2 : DifferentiableOn ℂ (fun n ↦ (Complex.Gamma (b + n))⁻¹) U :=
    (Complex.differentiable_one_div_Gamma.comp (differentiable_const b |>.add differentiable_id))
      |>.differentiableOn
  exact ((h1.mul (differentiableOn_const _)).mul (differentiableOn_const _)).mul h2

/-- Holomorphy of `fourThreeRHS a b n` in `b` away from poles of `Γ(b)`. -/
theorem differentiableOn_fourThreeRHS_b {a n : ℂ} {U : Set ℂ}
    (hb : ∀ b ∈ U, ∀ m : ℕ, b + (m : ℂ) ≠ 0) :
    DifferentiableOn ℂ (fun b ↦ fourThreeRHS a b n) U := by
  have heq : (fun b ↦ fourThreeRHS a b n) = fun b ↦
      Complex.Gamma (a + 1 + n) * Complex.Gamma b * (Complex.Gamma (a + 1))⁻¹ *
        (Complex.Gamma (b + n))⁻¹ := by
    funext b; rw [fourThreeRHS_def]; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [heq]
  have h1 : DifferentiableOn ℂ (fun b ↦ Complex.Gamma b) U :=
    differentiableOn_gamma_of_forall differentiableOn_id hb
  have h2 : DifferentiableOn ℂ (fun b ↦ (Complex.Gamma (b + n))⁻¹) U :=
    (Complex.differentiable_one_div_Gamma.comp (differentiable_id.add (differentiable_const n)))
      |>.differentiableOn
  exact (((differentiableOn_const _).mul h1).mul (differentiableOn_const _)).mul h2

/-- Holomorphy of `fourThreeRHS a b n` in `a` away from poles of `Γ(a + 1 + n)`. -/
theorem differentiableOn_fourThreeRHS_a {b n : ℂ} {U : Set ℂ}
    (han : ∀ a ∈ U, ∀ m : ℕ, 1 + a + n + (m : ℂ) ≠ 0) :
    DifferentiableOn ℂ (fun a ↦ fourThreeRHS a b n) U := by
  have heq : (fun a ↦ fourThreeRHS a b n) = fun a ↦
      Complex.Gamma (a + 1 + n) * Complex.Gamma b * (Complex.Gamma (a + 1))⁻¹ *
        (Complex.Gamma (b + n))⁻¹ := by
    funext a; rw [fourThreeRHS_def]; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [heq]
  have h1 : DifferentiableOn ℂ (fun a ↦ Complex.Gamma (a + 1 + n)) U :=
    differentiableOn_gamma_of_forall
      ((differentiableOn_id.add (differentiableOn_const 1)).add (differentiableOn_const n))
      fun a ha m ↦ by convert han a ha m using 1; ring
  have h2 : DifferentiableOn ℂ (fun a ↦ (Complex.Gamma (a + 1))⁻¹) U :=
    (Complex.differentiable_one_div_Gamma.comp (differentiable_id.add (differentiable_const 1)))
      |>.differentiableOn
  exact ((h1.mul (differentiableOn_const _)).mul h2).mul (differentiableOn_const _)

/-! ### 2. Uniform Bounds on the Closed Right Half-Plane and Carlson's Theorem -/

private lemma norm_pochhammer_neg_div_add_le_one {a : ℝ} (ha : 0 < a) {n : ℂ} (hn : 0 ≤ n.re)
    (k : ℕ) :
    ‖(ascPochhammer ℂ k).eval (-n) / (ascPochhammer ℂ k).eval (1 + (a : ℂ) + n)‖ ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_div_mul_comm, norm_mul]
    have hstep : ‖(-n + (k : ℂ)) / (1 + (a : ℂ) + n + (k : ℂ))‖ ≤ 1 := by
      have hden_pos : 0 < ‖1 + (a : ℂ) + n + (k : ℂ)‖ := by
        refine norm_pos_iff.mpr fun h0 ↦ ?_
        have hre := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.natCast_re,
          Complex.zero_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [norm_div, div_le_one hden_pos]
      have hsq : ‖-n + (k : ℂ)‖ ^ 2 ≤ ‖1 + (a : ℂ) + n + (k : ℂ)‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
          Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.natCast_re, Complex.natCast_im, zero_add, add_zero]
        have hdiff :
            (1 + a + n.re + (k : ℝ)) ^ 2 - (-n.re + (k : ℝ)) ^ 2 =
              (1 + a + 2 * n.re) * (1 + a + 2 * (k : ℝ)) := by ring
        have hpos : 0 ≤ (1 + a + 2 * n.re) * (1 + a + 2 * (k : ℝ)) := by
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          positivity
        nlinarith
      nlinarith [norm_nonneg (-n + (k : ℂ)), norm_nonneg (1 + (a : ℂ) + n + (k : ℂ))]
    calc ‖(ascPochhammer ℂ k).eval (-n) / (ascPochhammer ℂ k).eval (1 + (a : ℂ) + n)‖ *
          ‖(-n + (k : ℂ)) / (1 + (a : ℂ) + n + (k : ℂ))‖
        ≤ 1 * 1 := mul_le_mul ih hstep (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

private lemma norm_fourThreeRHS_le_one {a b : ℝ} (ha : 0 < a) (hab : a + 1 < b)
    {n : ℂ} (hn : 0 ≤ n.re) :
    ‖fourThreeRHS (a : ℂ) (b : ℂ) n‖ ≤ 1 := by
  have hu_re : 0 < ((a : ℂ) + 1 + n).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re]; linarith
  have hv_re : 0 < ((b : ℂ) - (a : ℂ) - 1).re := by
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]; linarith
  have hu0_re : 0 < ((a : ℂ) + 1).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re]; linarith
  have hbeta_n := Complex.betaIntegral_eq_Gamma_mul_div ((a : ℂ) + 1 + n) ((b : ℂ) - (a : ℂ) - 1)
    hu_re hv_re
  have hbeta_0 := Complex.betaIntegral_eq_Gamma_mul_div ((a : ℂ) + 1) ((b : ℂ) - (a : ℂ) - 1)
    hu0_re hv_re
  have hsum_n : (a : ℂ) + 1 + n + ((b : ℂ) - (a : ℂ) - 1) = (b : ℂ) + n := by ring
  have hsum_0 : (a : ℂ) + 1 + ((b : ℂ) - (a : ℂ) - 1) = (b : ℂ) := by ring
  rw [hsum_n] at hbeta_n
  rw [hsum_0] at hbeta_0
  have hgv_ne : Complex.Gamma ((b : ℂ) - (a : ℂ) - 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos hv_re
  have hga1_ne : Complex.Gamma ((a : ℂ) + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hu0_re
  have hgb_ne : Complex.Gamma (b : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp only [Complex.ofReal_re]; linarith)
  have hgbn_ne : Complex.Gamma ((b : ℂ) + n) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.ofReal_re]; linarith)
  have hbeta0_ne : Complex.betaIntegral ((a : ℂ) + 1) ((b : ℂ) - (a : ℂ) - 1) ≠ 0 := by
    rw [hbeta_0]; exact div_ne_zero (mul_ne_zero hga1_ne hgv_ne) hgb_ne
  have hrhs_eq : fourThreeRHS (a : ℂ) (b : ℂ) n =
      Complex.betaIntegral ((a : ℂ) + 1 + n) ((b : ℂ) - (a : ℂ) - 1) /
        Complex.betaIntegral ((a : ℂ) + 1) ((b : ℂ) - (a : ℂ) - 1) := by
    rw [fourThreeRHS_def, hbeta_n, hbeta_0]
    field_simp [hgv_ne, hga1_ne, hgb_ne, hgbn_ne]
  rw [hrhs_eq, norm_div, div_le_one (norm_pos_iff.mpr hbeta0_ne)]
  let g : ℝ → ℝ := fun t ↦ t ^ a * (1 - t) ^ (b - a - 2)
  have hg_int : IntervalIntegrable g volume 0 1 := by
    have hconv0 := Complex.betaIntegral_convergent hu0_re hv_re
    have hre_int : IntervalIntegrable
        (fun x : ℝ ↦ ((x : ℂ) ^ (((a : ℂ) + 1) - 1) *
          (1 - (x : ℂ)) ^ (((b : ℂ) - (a : ℂ) - 1) - 1)).re) volume 0 1 :=
      ⟨hconv0.1.re, hconv0.2.re⟩
    refine hre_int.congr_uIoo fun t ht ↦ ?_
    rw [Set.uIoo_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
    have ht_pos : 0 < t := ht.1
    have ht1_pos : 0 < 1 - t := by linarith [ht.2]
    dsimp only [g]
    rw [show ((a : ℂ) + 1) - 1 = (a : ℂ) by ring,
      show ((b : ℂ) - (a : ℂ) - 1) - 1 = ((b - a - 2 : ℝ) : ℂ) by push_cast; ring,
      show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow ht_pos.le, ← Complex.ofReal_cpow ht1_pos.le]
    norm_cast
  have hnorm_beta0 :
      ‖Complex.betaIntegral ((a : ℂ) + 1) ((b : ℂ) - (a : ℂ) - 1)‖ = ∫ t in (0 : ℝ)..1, g t := by
    have hbeta0_real :
        Complex.betaIntegral ((a : ℂ) + 1) ((b : ℂ) - (a : ℂ) - 1) =
          ((Real.Gamma (a + 1) * Real.Gamma (b - a - 1) / Real.Gamma b : ℝ) : ℂ) := by
      rw [hbeta_0]
      push_cast
      rw [show (a : ℂ) + 1 = ((a + 1 : ℝ) : ℂ) by push_cast; rfl,
        show (b : ℂ) - (a : ℂ) - 1 = ((b - a - 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    have hpos : 0 < Real.Gamma (a + 1) * Real.Gamma (b - a - 1) / Real.Gamma b :=
      div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
        (Real.Gamma_pos_of_pos (by linarith))
    have hint_eq : Complex.betaIntegral ((a : ℂ) + 1) ((b : ℂ) - (a : ℂ) - 1) =
        ∫ t in (0 : ℝ)..1, ((g t : ℝ) : ℂ) := by
      change ∫ t in (0 : ℝ)..1,
          (t : ℂ) ^ (((a : ℂ) + 1) - 1) * (1 - (t : ℂ)) ^ (((b : ℂ) - (a : ℂ) - 1) - 1) =
        ∫ t in (0 : ℝ)..1, ((g t : ℝ) : ℂ)
      refine intervalIntegral.integral_congr_ae ?_
      have hne01 : ∀ᵐ t : ℝ, t ≠ 0 ∧ t ≠ 1 :=
        (ae_iff.mpr (by simp)).and (ae_iff.mpr (by simp))
      filter_upwards [hne01] with t ⟨ht0, ht1⟩ htI
      rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at htI
      have ht_pos : 0 < t := lt_of_le_of_ne htI.1.le (Ne.symm ht0)
      have ht1_pos : 0 < 1 - t := by linarith [lt_of_le_of_ne htI.2 ht1]
      dsimp only [g]
      rw [show ((a : ℂ) + 1) - 1 = (a : ℂ) by ring,
        show ((b : ℂ) - (a : ℂ) - 1) - 1 = ((b - a - 2 : ℝ) : ℂ) by push_cast; ring,
        show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow ht_pos.le, ← Complex.ofReal_cpow ht1_pos.le]
      push_cast; rfl
    rw [hbeta0_real, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    have hre_eq := congrArg Complex.re (hbeta0_real.symm.trans hint_eq)
    rw [Complex.ofReal_re, intervalIntegral.integral_ofReal, Complex.ofReal_re] at hre_eq
    exact hre_eq
  rw [hnorm_beta0]
  change ‖∫ t in (0 : ℝ)..1,
      (t : ℂ) ^ (((a : ℂ) + 1 + n) - 1) * (1 - (t : ℂ)) ^ (((b : ℂ) - (a : ℂ) - 1) - 1)‖ ≤
    ∫ t in (0 : ℝ)..1, g t
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ hg_int
  have hne01 : ∀ᵐ t : ℝ, t ≠ 0 ∧ t ≠ 1 := (ae_iff.mpr (by simp)).and (ae_iff.mpr (by simp))
  filter_upwards [hne01] with t ⟨ht0, ht1⟩ htI
  have ht_pos : 0 < t := lt_of_le_of_ne htI.1.le (Ne.symm ht0)
  have ht_le1 : t ≤ 1 := htI.2
  have ht1_pos : 0 < 1 - t := by linarith [lt_of_le_of_ne htI.2 ht1]
  rw [norm_mul, show ((a : ℂ) + 1 + n) - 1 = (a : ℂ) + n by ring,
    show ((b : ℂ) - (a : ℂ) - 1) - 1 = ((b - a - 2 : ℝ) : ℂ) by push_cast; ring,
    show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos ht_pos,
    Complex.norm_cpow_eq_rpow_re_of_pos ht1_pos]
  simp only [Complex.add_re, Complex.ofReal_re]
  dsimp only [g]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht1_pos.le _)
  exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le1 (by linarith)

/-- **Base Carlson uniqueness theorem**: for real `0 < a` and `a + 1 < b`, the identity
`fourThreePairSum a b n = fourThreeRHS a b n` holds on the entire closed right half-plane
`0 ≤ n.re`. -/
theorem fourThreePairSum_eq_rhs_of_real_pos {a b : ℝ} (ha : 0 < a) (hab : a + 1 < b)
    {n : ℂ} (hn : 0 ≤ n.re) :
    fourThreePairSum (a : ℂ) (b : ℂ) n = fourThreeRHS (a : ℂ) (b : ℂ) n := by
  let f : ℂ → ℂ := fun z ↦ fourThreePairSum (a : ℂ) (b : ℂ) z - fourThreeRHS (a : ℂ) (b : ℂ) z
  have hb_ne : ∀ m : ℕ, (b : ℂ) + (m : ℂ) ≠ 0 := fun m h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have ha2_ne : ∀ m : ℕ, (a : ℂ) / 2 + (m : ℂ) ≠ 0 := fun m h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.ofReal_re, Complex.natCast_re,
      Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  let U : Set ℂ := {z : ℂ | -(1 / 2 : ℝ) < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have han_U : ∀ z ∈ U, ∀ m : ℕ, 1 + (a : ℂ) + z + (m : ℂ) ≠ 0 := by
    intro z hz m h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.natCast_re,
      Complex.zero_re] at hre
    have : -(1 / 2 : ℝ) < z.re := hz
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hconv_U : ∀ z ∈ U, 0 < (2 * (b : ℂ) - (a : ℂ) + 2 * z).re := by
    intro z hz
    have : -(1 / 2 : ℝ) < z.re := hz
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    linarith
  have hf_diffU : DifferentiableOn ℂ f U :=
    (differentiableOn_fourThreePairSum_n hU_open hb_ne ha2_ne han_U hconv_U).sub
      (differentiableOn_fourThreeRHS_n han_U)
  have hf_cont : ContinuousOn f {z : ℂ | 0 ≤ z.re} :=
    hf_diffU.continuousOn.mono fun z (hz : 0 ≤ z.re) ↦ show -(1 / 2 : ℝ) < z.re by linarith
  have hf_diff : DifferentiableOn ℂ f {z : ℂ | 0 < z.re} :=
    hf_diffU.mono fun z (hz : 0 < z.re) ↦ show -(1 / 2 : ℝ) < z.re by linarith
  set n₀ : ℂ := -(((a : ℂ) + 1) / 2)
  have han₀ : ∀ m : ℕ, 1 + (a : ℂ) + n₀ + (m : ℂ) ≠ 0 := fun m h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [n₀, Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, Complex.one_re,
      Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hconv₀ : 1 < (2 * (b : ℂ) - (a : ℂ) + 2 * n₀).re := by
    simp only [n₀, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
      Complex.div_ofNat_re, Complex.one_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    linarith
  set δ₀ : ℝ := (2 * (b : ℂ) - (a : ℂ) + 2 * n₀).re
  obtain ⟨C₀, _, hbound₀⟩ := exists_norm_fourThreeTerm_le_on_compact
    (K := {((a : ℂ), (b : ℂ), n₀)}) isCompact_singleton (δ := δ₀) (by linarith)
    (by simpa using hb_ne) (by simpa using ha2_ne) (by simpa using han₀)
    (fun p hp ↦ by rw [mem_singleton_iff.mp hp])
  have hterm_le_n₀ : ∀ z : ℂ, 0 ≤ z.re → ∀ k : ℕ,
      ‖fourThreeTerm (a : ℂ) (b : ℂ) z k‖ ≤ ‖fourThreeTerm (a : ℂ) (b : ℂ) n₀ k‖ := by
    intro z hz k
    have hneg_eq : -n₀ = 1 + (a : ℂ) + n₀ := by simp only [n₀]; ring
    have hpn₀_ne : (ascPochhammer ℂ k).eval (1 + (a : ℂ) + n₀) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_forall_add_nat_ne_zero han₀ k
    have hfac : fourThreeTerm (a : ℂ) (b : ℂ) z k =
        fourThreeTerm (a : ℂ) (b : ℂ) n₀ k *
          ((ascPochhammer ℂ k).eval (-z) / (ascPochhammer ℂ k).eval (1 + (a : ℂ) + z)) := by
      rw [fourThreeTerm_def, fourThreeTerm_def, Hypergeometric.generalizedCoeff_def,
        Hypergeometric.generalizedCoeff_def, Fin.prod_univ_four, Fin.prod_univ_four,
        Fin.prod_univ_three, Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one, hneg_eq]
      field_simp [hpn₀_ne]
    rw [hfac, norm_mul]
    calc ‖fourThreeTerm (a : ℂ) (b : ℂ) n₀ k‖ *
          ‖(ascPochhammer ℂ k).eval (-z) / (ascPochhammer ℂ k).eval (1 + (a : ℂ) + z)‖
        ≤ ‖fourThreeTerm (a : ℂ) (b : ℂ) n₀ k‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_pochhammer_neg_div_add_le_one ha hz k) (norm_nonneg _)
      _ = ‖fourThreeTerm (a : ℂ) (b : ℂ) n₀ k‖ := mul_one _
  let M : ℕ → ℝ := fun k ↦ C₀ * ((k : ℝ) + 1) ^ (-δ₀)
  have hsum_maj : Summable M := by
    have h1 : Summable (fun k : ℕ ↦ ((k : ℝ)) ^ (-δ₀)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    have h2 := h1.comp_injective Nat.succ_injective
    exact (h2.mul_left C₀).congr fun k ↦ by
      simp only [M, Function.comp_apply, Nat.cast_succ]
  have hsum_pair_maj : Summable (fun j : ℕ ↦ M (2 * j) + M (2 * j + 1)) := by
    have hev : Summable (fun j : ℕ ↦ M (2 * j)) :=
      hsum_maj.comp_injective (fun _ _ h ↦ by omega)
    have hod : Summable (fun j : ℕ ↦ M (2 * j + 1)) :=
      hsum_maj.comp_injective (fun _ _ h ↦ by omega)
    exact hev.add hod
  have hf_bdd : ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ C := by
    refine ⟨(∑' j : ℕ, (M (2 * j) + M (2 * j + 1))) + 1, fun z hz ↦ ?_⟩
    have hpair_le : ∀ j : ℕ, ‖fourThreePairTerm (a : ℂ) (b : ℂ) z j‖ ≤
        M (2 * j) + M (2 * j + 1) := by
      intro j
      rw [fourThreePairTerm_def]
      calc ‖fourThreeTerm (a : ℂ) (b : ℂ) z (2 * j) - fourThreeTerm (a : ℂ) (b : ℂ) z (2 * j + 1)‖
          ≤ ‖fourThreeTerm (a : ℂ) (b : ℂ) z (2 * j)‖ +
              ‖fourThreeTerm (a : ℂ) (b : ℂ) z (2 * j + 1)‖ := norm_sub_le _ _
        _ ≤ ‖fourThreeTerm (a : ℂ) (b : ℂ) n₀ (2 * j)‖ +
              ‖fourThreeTerm (a : ℂ) (b : ℂ) n₀ (2 * j + 1)‖ :=
            add_le_add (hterm_le_n₀ z hz (2 * j)) (hterm_le_n₀ z hz (2 * j + 1))
        _ ≤ M (2 * j) + M (2 * j + 1) :=
            add_le_add (hbound₀ _ (mem_singleton _) _) (hbound₀ _ (mem_singleton _) _)
    have hsum_norm : Summable (fun j : ℕ ↦ ‖fourThreePairTerm (a : ℂ) (b : ℂ) z j‖) :=
      hsum_pair_maj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpair_le
    have hps_le : ‖fourThreePairSum (a : ℂ) (b : ℂ) z‖ ≤
        ∑' j : ℕ, (M (2 * j) + M (2 * j + 1)) := by
      rw [fourThreePairSum_def]
      exact (norm_tsum_le_tsum_norm hsum_norm).trans
        (hsum_norm.tsum_le_tsum hpair_le hsum_pair_maj)
    calc ‖f z‖ ≤ ‖fourThreePairSum (a : ℂ) (b : ℂ) z‖ + ‖fourThreeRHS (a : ℂ) (b : ℂ) z‖ :=
          norm_sub_le _ _
      _ ≤ (∑' j : ℕ, (M (2 * j) + M (2 * j + 1))) + 1 :=
          add_le_add hps_le (norm_fourThreeRHS_le_one ha hab hz)
  have hf_van : ∀ m : ℕ, 1 ≤ m → f (m : ℂ) = 0 := by
    intro m _
    dsimp only [f]
    have ha_ne : ∀ k : ℕ, (a : ℂ) ≠ -(k : ℂ) := fun k hk ↦ by
      have hre := congrArg Complex.re hk
      simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have ha1_ne : ∀ k : ℕ, (a : ℂ) + 1 + (k : ℂ) ≠ 0 := fun k hk ↦ by
      have hre := congrArg Complex.re hk
      simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.natCast_re,
        Complex.zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [fourThreePairSum_natCast, terminating_fourThree_eval_field ha_ne hb_ne m,
      fourThreeRHS_natCast ha1_ne hb_ne m, sub_self]
  have hzero := Complex.eq_zero_of_bounded_rightHalfPlane_of_vanish_nat
    hf_cont hf_diff hf_bdd hf_van n hn
  exact sub_eq_zero.mp hzero

/-! ### 3. Punctured-Half-Plane Connectedness and Pole-Avoidance Openness -/

/-- Removing any countable set from an open convex subset of `ℂ` leaves a preconnected set. -/
theorem isPreconnected_open_convex_diff_countable {H S : Set ℂ}
    (hH_open : IsOpen H) (hH_conv : Convex ℝ H) (hS : S.Countable) :
    IsPreconnected (H \ S) := by
  rcases (H \ S).eq_empty_or_nonempty with hempty | ⟨z₀, hz₀⟩
  · rw [hempty]; exact isPreconnected_empty
  have hpc : IsPathConnected (H \ S) := ⟨z₀, hz₀, fun z₁ hz₁ ↦ by
    by_cases heq : z₀ = z₁
    · subst heq; exact JoinedIn.refl hz₀
    set v : ℂ := z₁ - z₀
    have hv : v ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
    set m : ℂ := (z₀ + z₁) / 2
    set u : ℂ := Complex.I * v
    have hm_mem : m ∈ H := by
      have hsmul : (1 / 2 : ℝ) • z₀ + (1 / 2 : ℝ) • z₁ = m := by
        simp only [m, Complex.real_smul]; push_cast; ring
      rw [← hsmul]
      exact hH_conv hz₀.1 hz₁.1 (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hH_open m hm_mem
    set ε : ℝ := r / (‖u‖ + 1)
    have hε_pos : 0 < ε := div_pos hr_pos (by positivity)
    let p : ℝ → ℂ := fun t ↦ m + (t : ℂ) * u
    have hp_mem : ∀ t ∈ Ioo (-ε) ε, p t ∈ H := by
      intro t ht
      apply hr_sub
      rw [mem_ball, dist_eq_norm]
      have hdiff : p t - m = (t : ℂ) * u := by simp only [p]; ring
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have ht_lt : |t| < ε := abs_lt.mpr ht
      calc |t| * ‖u‖ ≤ |t| * (‖u‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
        _ < ε * (‖u‖ + 1) := mul_lt_mul_of_pos_right ht_lt (by positivity)
        _ = r := div_mul_cancel₀ r (by positivity)
    let φ : ℂ → ℝ := fun z ↦
      ((z - z₀) / v).im / (2 * min ((z - z₀) / v).re (1 - ((z - z₀) / v).re))
    have hφ_left : ∀ t : ℝ, ∀ z ∈ segment ℝ z₀ (p t), z ≠ z₀ → φ z = t := by
      intro t z hz hne
      rw [segment_eq_image] at hz
      rcases hz with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 fun h0 ↦ hne (by simp [← h0])
      have hdiv : ((1 - θ) • z₀ + θ • p t - z₀) / v =
          ((θ / 2 : ℝ) : ℂ) + ((θ * t : ℝ) : ℂ) * Complex.I := by
        have hnum : (1 - θ) • z₀ + θ • p t - z₀ =
            (((θ / 2 : ℝ) : ℂ) + ((θ * t : ℝ) : ℂ) * Complex.I) * v := by
          simp only [p, m, u, v, Complex.real_smul]
          push_cast; ring
        rw [hnum, mul_div_cancel_right₀ _ hv]
      dsimp only [φ]
      rw [hdiv]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, zero_add, add_zero]
      rw [min_eq_left (by linarith)]
      field_simp [hθ_pos.ne']
    have hφ_right : ∀ t : ℝ, ∀ z ∈ segment ℝ (p t) z₁, z ≠ z₁ → φ z = t := by
      intro t z hz hne
      rw [segment_eq_image] at hz
      rcases hz with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      have h1θ_pos : 0 < 1 - θ := by
        by_contra h
        have hθ_eq : θ = 1 := by linarith
        exact hne (by simp [hθ_eq])
      have hdiv : ((1 - θ) • p t + θ • z₁ - z₀) / v =
          (((1 + θ) / 2 : ℝ) : ℂ) + (((1 - θ) * t : ℝ) : ℂ) * Complex.I := by
        have hnum : (1 - θ) • p t + θ • z₁ - z₀ =
            ((((1 + θ) / 2 : ℝ) : ℂ) + (((1 - θ) * t : ℝ) : ℂ) * Complex.I) * v := by
          simp only [p, m, u, v, Complex.real_smul]
          push_cast; ring
        rw [hnum, mul_div_cancel_right₀ _ hv]
      dsimp only [φ]
      rw [hdiv]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, zero_add, add_zero]
      rw [min_eq_right (by linarith), show 2 * (1 - (1 + θ) / 2) = 1 - θ by ring]
      exact mul_div_cancel_left₀ t h1θ_pos.ne'
    have hexists_t : ∃ t ∈ Ioo (-ε) ε, t ∉ φ '' S := by
      by_contra hall
      push Not at hall
      have hsub : Ioo (-ε) ε ⊆ φ '' S := fun t ht ↦ hall t ht
      have hvol0 : volume (Ioo (-ε) ε) = 0 :=
        measure_mono_null hsub ((hS.image φ).measure_zero volume)
      rw [Real.volume_Ioo] at hvol0
      have hpos : (0 : ℝ) < ε - -ε := by linarith
      exact (ENNReal.ofReal_pos.mpr hpos).ne' hvol0
    obtain ⟨t, ht_Ioo, ht_nmem⟩ := hexists_t
    have hseg1 : segment ℝ z₀ (p t) ⊆ H \ S := by
      intro z hz
      refine ⟨hH_conv.segment_subset hz₀.1 (hp_mem t ht_Ioo) hz, fun hzS ↦ ?_⟩
      have hne : z ≠ z₀ := fun h ↦ hz₀.2 (h ▸ hzS)
      exact ht_nmem ⟨z, hzS, hφ_left t z hz hne⟩
    have hseg2 : segment ℝ (p t) z₁ ⊆ H \ S := by
      intro z hz
      refine ⟨hH_conv.segment_subset (hp_mem t ht_Ioo) hz₁.1 hz, fun hzS ↦ ?_⟩
      have hne : z ≠ z₁ := fun h ↦ hz₁.2 (h ▸ hzS)
      exact ht_nmem ⟨z, hzS, hφ_right t z hz hne⟩
    have hj1 : JoinedIn (H \ S) z₀ (p t) :=
      (((convex_segment z₀ (p t)).isPathConnected ⟨z₀, left_mem_segment ℝ z₀ (p t)⟩).joinedIn
        z₀ (left_mem_segment _ _ _) (p t) (right_mem_segment _ _ _)).mono hseg1
    have hj2 : JoinedIn (H \ S) (p t) z₁ :=
      (((convex_segment (p t) z₁).isPathConnected ⟨p t, left_mem_segment ℝ (p t) z₁⟩).joinedIn
        (p t) (left_mem_segment _ _ _) z₁ (right_mem_segment _ _ _)).mono hseg2
    exact hj1.trans hj2⟩
  exact hpc.isConnected.isPreconnected

/-- For a continuous function `f : ℂ → ℂ`, the locus `{z | ∀ m : ℕ, f z + m ≠ 0}` is open. -/
theorem isOpen_forall_add_nat_ne_zero {f : ℂ → ℂ} (hf : Continuous f) :
    IsOpen {z : ℂ | ∀ m : ℕ, f z + (m : ℂ) ≠ 0} := by
  rw [Metric.isOpen_iff]
  intro z₀ hz₀
  set N : ℕ := Nat.ceil (‖f z₀‖ + 2)
  have hN_ge : ‖f z₀‖ + 2 ≤ (N : ℝ) := Nat.le_ceil _
  have hfin_open : IsOpen {z : ℂ | ∀ m ∈ range N, f z + (m : ℂ) ≠ 0} := by
    have heq : {z : ℂ | ∀ m ∈ range N, f z + (m : ℂ) ≠ 0} =
        ⋂ m ∈ range N, {z : ℂ | f z + (m : ℂ) ≠ 0} := by ext z; simp
    rw [heq]
    exact isOpen_biInter_finset fun m _ ↦ isOpen_ne.preimage (hf.add continuous_const)
  have hball_open : IsOpen {z : ℂ | ‖f z - f z₀‖ < 1} :=
    isOpen_lt ((hf.sub continuous_const).norm) continuous_const
  have hopen := hfin_open.inter hball_open
  have hmem : z₀ ∈ {z : ℂ | ∀ m ∈ range N, f z + (m : ℂ) ≠ 0} ∩ {z : ℂ | ‖f z - f z₀‖ < 1} :=
    ⟨fun m _ ↦ hz₀ m, by simp⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen z₀ hmem
  refine ⟨r, hr_pos, fun z hz m ↦ ?_⟩
  have hzm := hr_sub hz
  by_cases hm : m < N
  · exact hzm.1 m (Finset.mem_range.mpr hm)
  · push Not at hm
    intro h0
    have hnorm : ‖f z‖ = (m : ℝ) := by
      have : f z = -(m : ℂ) := by linear_combination h0
      rw [this, norm_neg, Complex.norm_natCast]
    have htri : ‖f z‖ ≤ ‖f z - f z₀‖ + ‖f z₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (f z - f z₀) (f z₀)
    have hm_ge : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hlt : ‖f z - f z₀‖ < 1 := hzm.2
    linarith

end Papers.arxiv_2212_13305
