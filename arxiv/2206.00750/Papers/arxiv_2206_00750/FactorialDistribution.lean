module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Angelo, "A hidden signal in
   Hofstadter's $H$ sequence", arXiv:2206.00750 (v1), https://arxiv.org/abs/2206.00750. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00750.AdditionalApplications
public import Papers.arxiv_2206_00750.Defs
public import Papers.arxiv_2206_00750.ReplacementWeyl
public import TauCeti.Geometry.Manifold.Instances.AddCircle

import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Factorial-Sum Circle Distributions (Proposition 5.3)

This module completes Section 5 of Rodrigo Angelo's
*"A hidden signal in Hofstadter's $H$ sequence"* (`arXiv:2206.00750v1`) for the factorial-sum
sequence $f_n$ (OEIS A059590).

## Main declarations

- `Papers.arxiv_2206_00750.tendsto_empiricalCircleMeasure_factorialSum_inv_exp`: Proposition 5.3
  (convergence of $e^{-1} f_n \bmod 1$ to a non-uniform smooth distribution with explicit
  convergent product Fourier coefficients, exponential Fourier decay, and a $C^\infty$ nonnegative
  density on `UnitAddCircle`).
- `Papers.arxiv_2206_00750.not_tendsto_empiricalCircleMeasure_factorialSum_exp`: Proposition 5.3
  (non-convergence of $e f_n \bmod 1$).

## Source correspondence

Corresponds to `hofstadter_h.ver4.tex`, Section 5 (lines 760–797):
Proposition 5.3.

## Formalization Notes

None in this module.
-/

@[expose] public section

open scoped ContDiff ENNReal Manifold
open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2206_00750

/-! ### Dyadic Factorial-Sum Distributions -/

private noncomputable def factTailTerm (k m : ℕ) : ℝ :=
  ((k + 1).factorial : ℝ) / ((m + (k + 2)).factorial : ℝ)

private lemma factTailTerm_zero (k : ℕ) : factTailTerm k 0 = 1 / ((k : ℝ) + 2) := by
  dsimp [factTailTerm]; rw [zero_add, Nat.factorial_succ (k + 1)]
  have hne : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast; field_simp [hne]; ring

private lemma factTailTerm_succ (k m : ℕ) :
    factTailTerm k (m + 1) = factTailTerm k m / ((m : ℝ) + (k : ℝ) + 3) := by
  dsimp [factTailTerm]
  have hfac : (m + 1 + (k + 2)).factorial = (m + (k + 2) + 1) * (m + (k + 2)).factorial := by
    rw [show m + 1 + (k + 2) = (m + (k + 2)) + 1 by omega, Nat.factorial_succ]
  rw [hfac]
  have hne1 : ((m + (k + 2)).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne2 : ((m : ℝ) + (k : ℝ) + 3) ≠ 0 := by positivity
  push_cast; field_simp [hne1, hne2]; ring

private lemma factTailTerm_pos (k m : ℕ) : 0 < factTailTerm k m := by
  dsimp [factTailTerm]; positivity

private lemma factTailTerm_le_pow (k m : ℕ) :
    factTailTerm k m ≤ (1 / ((k : ℝ) + 2)) ^ (m + 1) := by
  induction m with
  | zero => simp [factTailTerm_zero]
  | succ m ih =>
    rw [factTailTerm_succ, pow_succ, div_eq_mul_inv]
    have hinv : ((m : ℝ) + (k : ℝ) + 3)⁻¹ ≤ 1 / ((k : ℝ) + 2) := by
      rw [one_div]; exact inv_anti₀ (by positivity) (by linarith)
    exact le_trans (mul_le_mul_of_nonneg_left hinv (factTailTerm_pos k m).le)
      (mul_le_mul_of_nonneg_right ih (by positivity))

private lemma factTailTerm_antitone (k : ℕ) : Antitone (factTailTerm k) :=
  antitone_nat_of_succ_le fun m ↦ by
    rw [factTailTerm_succ, div_le_iff₀ (by positivity)]
    have := (factTailTerm_pos k m).le; nlinarith

private lemma summable_factTailTerm (k : ℕ) : Summable (factTailTerm k) := by
  refine Summable.of_nonneg_of_le (fun m ↦ (factTailTerm_pos k m).le) (factTailTerm_le_pow k) ?_
  have hgeom : Summable (fun m : ℕ ↦ (1 / ((k : ℝ) + 2)) ^ m) :=
    summable_geometric_of_lt_one (by positivity) (by rw [div_lt_one (by positivity)]; linarith)
  simpa [pow_succ'] using hgeom.mul_left (1 / ((k : ℝ) + 2))

private lemma exp_one_factorial_decomp (k : ℕ) :
    ∃ (M : ℤ) (r : ℝ), ((k + 1).factorial : ℝ) * Real.exp 1 = (M : ℝ) + r ∧
      1 / ((k : ℝ) + 2) ≤ r ∧ r ≤ 1 / ((k : ℝ) + 1) := by
  let M : ℤ := ∑ j ∈ Finset.range (k + 2), (((k + 1).factorial / j.factorial : ℕ) : ℤ)
  let r : ℝ := ∑' m : ℕ, factTailTerm k m
  refine ⟨M, r, ?_, ?_, ?_⟩
  · have hexp : Real.exp 1 = (∑ j ∈ Finset.range (k + 2), (1 : ℝ) / (j.factorial : ℝ)) +
        ∑' m : ℕ, (1 : ℝ) / ((m + (k + 2)).factorial : ℝ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      simpa using ((Real.summable_pow_div_factorial 1).sum_add_tsum_nat_add (k + 2)).symm
    rw [hexp, mul_add, Finset.mul_sum]; congr 1
    · dsimp [M]; push_cast
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hdvd := Nat.factorial_dvd_factorial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      have hne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hmul : (((k + 1).factorial / j.factorial : ℕ) : ℝ) * (j.factorial : ℝ) =
          ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdvd
      rw [mul_one_div, div_eq_iff hne]; exact hmul.symm
    · dsimp [r, factTailTerm]; rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by ring
  · rw [← factTailTerm_zero k]
    exact (summable_factTailTerm k).le_tsum 0 (fun m _ ↦ (factTailTerm_pos k m).le)
  · have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2_pos : 0 < (k : ℝ) + 2 := by positivity
    have h0 : Summable (fun m : ℕ ↦ (1 / ((k : ℝ) + 2)) ^ m) :=
      summable_geometric_of_lt_one (by positivity) (by rw [div_lt_one hk2_pos]; linarith)
    have hgeom : Summable (fun m : ℕ ↦ (1 / ((k : ℝ) + 2)) ^ (m + 1)) := by
      simpa [pow_succ'] using h0.mul_left (1 / ((k : ℝ) + 2))
    refine ((summable_factTailTerm k).tsum_le_tsum (factTailTerm_le_pow k) hgeom).trans_eq ?_
    have h1 : (∑' m : ℕ, (1 / ((k : ℝ) + 2)) ^ (m + 1)) =
        (1 / ((k : ℝ) + 2)) * ∑' m : ℕ, (1 / ((k : ℝ) + 2)) ^ m := by
      rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by ring
    rw [h1, tsum_geometric_of_lt_one (by positivity) (by rw [div_lt_one hk2_pos]; linarith)]
    rw [show (1 : ℝ) - 1 / ((k : ℝ) + 2) = ((k : ℝ) + 1) / ((k : ℝ) + 2) by
      field_simp [hk2_pos.ne']; ring, inv_div]
    field_simp [hk1, hk2_pos.ne']

private lemma exp_neg_one_factorial_decomp (k : ℕ) :
    ∃ (N : ℤ) (s : ℝ), ((k + 1).factorial : ℝ) * Real.exp (-1) = (N : ℝ) + (-1 : ℝ) ^ k * s ∧
      1 / ((k : ℝ) + 3) ≤ s ∧ s ≤ 1 / ((k : ℝ) + 2) := by
  let N : ℤ := ∑ j ∈ Finset.range (k + 2),
    (-1 : ℤ) ^ j * (((k + 1).factorial / j.factorial : ℕ) : ℤ)
  let f : ℕ → ℝ := fun m ↦ (-1 : ℝ) ^ m * factTailTerm k m
  let s : ℝ := ∑' m : ℕ, f m
  have hf_sum : Summable f := (summable_factTailTerm k).of_norm_bounded fun m ↦ by
    simp [f, abs_of_pos (factTailTerm_pos k m)]
  refine ⟨N, s, ?_, ?_, ?_⟩
  · have hexp : Real.exp (-1) =
        (∑ j ∈ Finset.range (k + 2), (-1 : ℝ) ^ j / (j.factorial : ℝ)) +
        ∑' m : ℕ, (-1 : ℝ) ^ (m + (k + 2)) / ((m + (k + 2)).factorial : ℝ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      simpa using ((Real.summable_pow_div_factorial (-1)).sum_add_tsum_nat_add (k + 2)).symm
    rw [hexp, mul_add, Finset.mul_sum]; congr 1
    · dsimp [N]; push_cast
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hdvd := Nat.factorial_dvd_factorial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      have hne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hmul : (((k + 1).factorial / j.factorial : ℕ) : ℝ) * (j.factorial : ℝ) =
          ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdvd
      rw [mul_div_assoc', div_eq_iff hne]
      calc ((k + 1).factorial : ℝ) * (-1 : ℝ) ^ j
          = (((k + 1).factorial / j.factorial : ℕ) : ℝ) * (j.factorial : ℝ) *
              (-1 : ℝ) ^ j := by rw [hmul]
        _ = (-1 : ℝ) ^ j * (((k + 1).factorial / j.factorial : ℕ) : ℝ) *
              (j.factorial : ℝ) := by ring
    · dsimp [s, f, factTailTerm]; rw [← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      rw [pow_add, show (-1 : ℝ) ^ (k + 2) = (-1 : ℝ) ^ k * (-1) ^ 2 by rw [← pow_add]]
      norm_num; ring
  · have heven : Summable (fun m ↦ f (2 * m)) := hf_sum.comp_injective (fun _ _ h ↦ by omega)
    have hodd : Summable (fun m ↦ f (2 * m + 1)) := hf_sum.comp_injective (fun _ _ h ↦ by omega)
    have hterm_eq : ∀ m : ℕ, f (2 * m) + f (2 * m + 1) =
        factTailTerm k (2 * m) - factTailTerm k (2 * m + 1) := fun m ↦ by
      dsimp [f]; rw [pow_mul, pow_add]; norm_num; ring
    have hpair : s = ∑' m : ℕ, (factTailTerm k (2 * m) - factTailTerm k (2 * m + 1)) := by
      dsimp [s]; rw [← _root_.tsum_even_add_odd heven hodd, ← heven.tsum_add hodd]
      exact tsum_congr hterm_eq
    rw [hpair]
    have h0 : factTailTerm k 0 - factTailTerm k 1 = 1 / ((k : ℝ) + 3) := by
      rw [factTailTerm_succ, factTailTerm_zero]
      have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
      have hk3 : ((k : ℝ) + 3) ≠ 0 := by positivity
      field_simp [hk2, hk3]; ring
    have hsum_pair : Summable (fun m ↦ factTailTerm k (2 * m) - factTailTerm k (2 * m + 1)) :=
      (heven.add hodd).congr hterm_eq
    exact h0 ▸ hsum_pair.le_tsum 0 fun m _ ↦ sub_nonneg.mpr (factTailTerm_antitone k (by omega))
  · have hshift := hf_sum.sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one] at hshift
    have hf0 : f 0 = 1 / ((k : ℝ) + 2) := by simp [f, factTailTerm_zero]
    have hf1_sum : Summable (fun m ↦ f (m + 1)) := (summable_nat_add_iff 1).mpr hf_sum
    have heven1 : Summable (fun m ↦ f (2 * m + 1)) :=
      hf1_sum.comp_injective (fun _ _ h ↦ by omega)
    have hodd1 : Summable (fun m ↦ f (2 * m + 2)) :=
      hf1_sum.comp_injective (fun _ _ h ↦ by omega)
    have htail_nonpos : ∑' m : ℕ, f (m + 1) ≤ 0 := by
      have hpair1 : (∑' m : ℕ, f (m + 1)) =
          ∑' m : ℕ, -(factTailTerm k (2 * m + 1) - factTailTerm k (2 * m + 2)) := by
        rw [← _root_.tsum_even_add_odd (f := fun m ↦ f (m + 1)) heven1 hodd1,
          ← heven1.tsum_add hodd1]
        refine tsum_congr fun m ↦ ?_
        dsimp [f]; rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_add, pow_mul]
        norm_num; ring
      rw [hpair1]
      exact tsum_nonpos fun m ↦ neg_nonpos.mpr (sub_nonneg.mpr (factTailTerm_antitone k (by omega)))
    dsimp [s]; linarith

private lemma norm_fourier_eq_one (k : ℤ) (x : UnitAddCircle) :
    ‖(fourier k x : ℂ)‖ = 1 := by
  rw [fourier_apply]; exact Circle.norm_coe _

private lemma norm_one_sub_fourier_le (x : ℝ) :
    ‖(1 : ℂ) - fourier 1 (x : UnitAddCircle)‖ ≤ 2 * Real.pi * Real.distInt x := by
  have h : fourier 1 (x : UnitAddCircle) = CircleMethod.stdExp x := by
    rw [CircleMethod.stdExp_def, fourier_coe_apply]; simp
  rw [h, norm_sub_rev]; exact CircleMethod.norm_stdExp_sub_one_le_two_pi_mul_distInt x

private lemma distInt_zsmul_le (c : ℤ) (x : ℝ) :
    Real.distInt ((c : ℝ) * x) ≤ |(c : ℝ)| * Real.distInt x := by
  have h1 := Real.distInt_le_abs_sub_int ((c : ℝ) * x) (c * round x)
  have h2 : (c : ℝ) * x - ((c * round x : ℤ) : ℝ) = (c : ℝ) * (x - (round x : ℝ)) := by
    push_cast; ring
  rwa [h2, abs_mul, ← Real.distInt_def] at h1

private lemma distInt_eq_abs_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) :
    Real.distInt x = |x| := by
  refine le_antisymm (by simpa using Real.distInt_le_abs_sub_int x 0) ?_
  rw [Real.distInt_def]
  by_cases hz : round x = 0
  · simp [hz]
  · have h1 : (1 : ℝ) ≤ |(round x : ℝ)| := by exact_mod_cast Int.one_le_abs hz
    have h2 := abs_sub_abs_le_abs_sub (round x : ℝ) x
    rw [abs_sub_comm] at h2; linarith

private lemma distInt_factorial_inv_exp_aux (d : ℤ) (i : ℕ) :
    ∃ s : ℝ, 1 / ((i : ℝ) + 3) ≤ s ∧ s ≤ 1 / ((i : ℝ) + 2) ∧
      Real.distInt (Real.exp (-1) * ((i + 1).factorial : ℝ)) = s ∧
      ((d.natAbs : ℝ) * (1 / ((i : ℝ) + 2)) ≤ 1 / 2 →
        Real.distInt ((d : ℝ) * (Real.exp (-1) * ((i + 1).factorial : ℝ))) =
          (d.natAbs : ℝ) * s) := by
  obtain ⟨N, s, heq, hs_low, hs_up⟩ := exp_neg_one_factorial_decomp i
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_low
  have hs_half : s ≤ 1 / 2 := le_trans hs_up
    (one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) i]))
  have habs_s : |(-1 : ℝ) ^ i * s| = s := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hs_pos]
  have hdist_s : Real.distInt (Real.exp (-1) * ((i + 1).factorial : ℝ)) = s := by
    rw [show Real.exp (-1) * ((i + 1).factorial : ℝ) = (-1 : ℝ) ^ i * s + (N : ℝ) by linarith,
      Real.distInt_add_intCast, distInt_eq_abs_of_abs_le_half (habs_s.trans_le hs_half), habs_s]
  refine ⟨s, hs_low, hs_up, hdist_s, fun hup ↦ ?_⟩
  have habs_d : |(d : ℝ)| = (d.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have habs_prod : |(d : ℝ) * ((-1 : ℝ) ^ i * s)| = (d.natAbs : ℝ) * s := by
    rw [abs_mul, habs_d, habs_s]
  rw [show (d : ℝ) * (Real.exp (-1) * ((i + 1).factorial : ℝ)) =
      (d : ℝ) * ((-1 : ℝ) ^ i * s) + ((d * N : ℤ) : ℝ) by
        push_cast; linear_combination (d : ℝ) * heq,
    Real.distInt_add_intCast, distInt_eq_abs_of_abs_le_half (by
      rw [habs_prod]; exact le_trans (mul_le_mul_of_nonneg_left hs_up (Nat.cast_nonneg _)) hup),
    habs_prod]

private lemma distInt_factorial_inv_exp (k : ℕ) :
    1 / ((k : ℝ) + 3) ≤ Real.distInt (Real.exp (-1) * ((k + 1).factorial : ℝ)) ∧
      Real.distInt (Real.exp (-1) * ((k + 1).factorial : ℝ)) ≤ 1 / ((k : ℝ) + 2) := by
  obtain ⟨s, hl, hu, hd, _⟩ := distInt_factorial_inv_exp_aux 1 k
  rw [hd]; exact ⟨hl, hu⟩

private lemma four_mul_distInt_le_norm_one_sub_fourier (x : ℝ) :
    4 * Real.distInt x ≤ ‖(1 : ℂ) - fourier 1 (x : UnitAddCircle)‖ := by
  set r := x - (round x : ℝ)
  have heq : fourier 1 (x : UnitAddCircle) = fourier 1 (r : UnitAddCircle) := by
    congr 1; rw [QuotientAddGroup.eq_iff_sub_mem]; exact ⟨round x, by simp [r]⟩
  rw [heq, fourier_coe_apply]; simp only [Int.cast_one, Complex.ofReal_one, mul_one, div_one]
  have hsq : ‖(1 : ℂ) - Complex.exp (((2 * Real.pi * r : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
      4 * Real.sin (Real.pi * r) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
      Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub]
    have hcos : Real.cos (2 * Real.pi * r) = 1 - 2 * Real.sin (Real.pi * r) ^ 2 := by
      have hc2 := Real.cos_two_mul (Real.pi * r)
      have hcs := Real.cos_sq_add_sin_sq (Real.pi * r)
      rw [show 2 * (Real.pi * r) = 2 * Real.pi * r by ring] at hc2; linarith
    have hsin : Real.sin (2 * Real.pi * r) =
        2 * Real.sin (Real.pi * r) * Real.cos (Real.pi * r) := by
      have hs2 := Real.sin_two_mul (Real.pi * r)
      rwa [show 2 * (Real.pi * r) = 2 * Real.pi * r by ring] at hs2
    rw [hcos, hsin]
    linear_combination 4 * Real.sin (Real.pi * r) ^ 2 * Real.cos_sq_add_sin_sq (Real.pi * r)
  have hr_abs : |r| ≤ 1 / 2 := abs_sub_round x
  have hsin_ge : 2 * |r| ≤ |Real.sin (Real.pi * r)| := by
    have hj := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (abs_nonneg r))
      (by nlinarith [Real.pi_pos])
    rw [show (2 / Real.pi) * (Real.pi * |r|) = 2 * |r| by field_simp [Real.pi_pos.ne']] at hj
    have hpos : 0 ≤ Real.sin (Real.pi * |r|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
    rcases le_total 0 r with hr0 | hr0
    · rw [abs_of_nonneg hr0] at hj hpos ⊢; rwa [abs_of_nonneg hpos]
    · rw [abs_of_nonpos hr0] at hj hpos ⊢
      have hn : |Real.sin (Real.pi * r)| = Real.sin (Real.pi * (-r)) := by
        rw [show Real.pi * r = -(Real.pi * (-r)) by ring, Real.sin_neg, abs_neg,
          abs_of_nonneg hpos]
      rwa [hn]
  rw [← sq_le_sq₀ (mul_nonneg (by norm_num) (Real.distInt_nonneg _)) (norm_nonneg _),
    show (2 : ℂ) * Real.pi * Complex.I * (r : ℂ) =
      ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I by push_cast; ring, hsq, Real.distInt_def]
  have hsq_sin : (2 * |r|) ^ 2 ≤ Real.sin (Real.pi * r) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (by positivity) hsin_ge 2
  change (4 * |r|) ^ 2 ≤ 4 * Real.sin (Real.pi * r) ^ 2; linarith

private lemma norm_prod_le_one {ι : Type*} (s : Finset ι) (g : ι → ℂ)
    (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) : ‖∏ i ∈ s, g i‖ ≤ 1 :=
  norm_prod s g ▸ Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) hg

private lemma ge_of_tendsto_norm_le {α : Type*} [NormedAddCommGroup α] {f : ℕ → α} {L : α}
    (hlim : Tendsto f atTop (𝓝 L)) {B : ℝ} (hb : ∀ k, ‖f k‖ ≤ B) : ‖L‖ ≤ B :=
  le_of_tendsto' ((continuous_norm.tendsto L).comp hlim) hb

private lemma summable_inv_nat_add_sq (c : ℝ) (k : ℕ) :
    Summable (fun m : ℕ ↦ c / (((m : ℝ) + (k : ℝ)) ^ 2)) := by
  have h1 : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) ^ 2)) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
  simpa [div_eq_mul_inv, Nat.cast_add] using ((summable_nat_add_iff k).mpr h1).mul_left c

private lemma fourier_one_eq_exp_of_add_int {x r : ℝ} {M : ℤ} (h : x = r + (M : ℝ)) :
    fourier 1 (x : UnitAddCircle) = Complex.exp (((2 * Real.pi * r : ℝ) : ℂ) * Complex.I) := by
  have hcirc : (x : UnitAddCircle) = (r : UnitAddCircle) := by
    rw [h, QuotientAddGroup.eq_iff_sub_mem]; exact ⟨M, by simp⟩
  rw [hcirc, fourier_coe_apply]; simp only [Int.cast_one, Complex.ofReal_one, mul_one, div_one]
  congr 1; push_cast; ring

private lemma real_cos_two_pi_mul_eq (r : ℝ) :
    Real.cos (2 * Real.pi * r) = 1 - 2 * Real.sin (Real.pi * r) ^ 2 := by
  have hc2 := Real.cos_two_mul (Real.pi * r)
  have hcs := Real.cos_sq_add_sin_sq (Real.pi * r)
  rw [show 2 * (Real.pi * r) = 2 * Real.pi * r by ring] at hc2; linarith

private lemma not_fourier_one_eq_neg_one_of_sub {x r : ℝ} {M : ℤ} (h : x = r + (M : ℝ))
    (hr : 1 < 2 * r ∧ 2 * r < 2 ∨ -1 < 2 * r ∧ 2 * r < 1 ∧ r ≠ 0) :
    fourier 1 (x : UnitAddCircle) ≠ -1 := by
  intro hfour
  rw [fourier_one_eq_exp_of_add_int h,
    show (-1 : ℂ) = Complex.exp ((Real.pi : ℂ) * Complex.I) by simp [Complex.exp_pi_mul_I],
    Complex.exp_eq_exp_iff_exists_int] at hfour
  obtain ⟨k, hk⟩ := hfour
  have hkR : 2 * Real.pi * r = Real.pi + (k : ℝ) * (2 * Real.pi) := by
    have h1 := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
      Complex.im_ofNat] at h1
    linarith
  have hk_eq : 2 * r = 1 + 2 * (k : ℝ) :=
    mul_left_cancel₀ (show (2 * Real.pi : ℝ) ≠ 0 by positivity) (by linarith)
  rcases hr with ⟨hlo, hhi⟩ | ⟨hlo, hhi, _⟩
  · have : (0 : ℤ) < k := by exact_mod_cast (by linarith : (0 : ℝ) < k)
    have : 2 * k < 1 := by exact_mod_cast (by linarith : 2 * (k : ℝ) < 1)
    omega
  · have : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < k)
    have : k < 0 := by exact_mod_cast (by linarith : (k : ℝ) < 0)
    omega

private lemma tendsto_weylSum_of_tendsto_two_pow {b : ℕ → ℤ} {β : ℝ} {L : ℂ}
    (hlim_pow : Tendsto (fun k ↦ weylSum (fun j ↦ β * (replacementSeq (fun i ↦ 2 ^ i) b j : ℝ))
      (2 ^ k)) atTop (𝓝 L))
    (hlim_dist : Tendsto (fun k ↦ Real.distInt (β * (b k : ℝ))) atTop (𝓝 0)) :
    Tendsto (weylSum (fun j ↦ β * (replacementSeq (fun i ↦ 2 ^ i) b j : ℝ))) atTop (𝓝 L) := by
  have ha : StrictMono (fun i ↦ 2 ^ i) :=
    strictMono_nat_of_lt_succ fun i ↦ Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self i)
  set x : ℕ → ℂ := weylSum (fun j ↦ β * (replacementSeq (fun i ↦ 2 ^ i) b j : ℝ))
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hlim_pow (ε / 3) (by positivity)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp (hlim_dist.const_mul (2 * Real.pi))
    (ε / 3) (by positivity)
  set K : ℕ := max (max K₁ K₂) 1
  have h2K : 2 ≤ 2 ^ (K + 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ K + 1)
  have hbound : ∀ n : ℕ, 2 ^ (K + 1) ≤ n →
      ‖x n - L‖ ≤ ((2 ^ (K + 2) : ℕ) : ℝ) / (n : ℝ) + 2 * (ε / 3) := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hnK
      have hn2 : 2 ≤ n := h2K.trans hnK
      obtain ⟨hk_lt, hk_le⟩ := strictBaseIdx_spec ha (pow_zero 2) hn2
      set k := strictBaseIdx (fun i ↦ 2 ^ i) n
      have hkK : K ≤ k := by
        have := ha.lt_iff_lt.mp
          (lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self K)) (hnK.trans hk_le))
        omega
      set m : ℕ := n - 2 ^ k; have hm_pos : 0 < m := by omega
      have hrec := weylSum_replacementSeq_recurrence ha (pow_zero 2) b β hn2; dsimp [k] at hrec
      set c₁ : ℝ := (m : ℝ) / (n : ℝ); set c₂ : ℝ := ((2 ^ k : ℕ) : ℝ) / (n : ℝ)
      set u : ℂ := fourier 1 ((β * (b k : ℝ) : ℝ) : UnitAddCircle)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hc₁_nn : 0 ≤ c₁ := by positivity
      have hc₂_nn : 0 ≤ c₂ := by positivity
      have hc_sum : c₁ + c₂ = 1 := by
        dsimp [c₁, c₂, m]; rw [Nat.cast_sub hk_lt.le]; field_simp [hn_pos.ne']; ring
      have hdecomp : x n - L = (c₁ : ℂ) * (x m - L) + (c₂ : ℂ) * (x (2 ^ k) - L) +
          (c₁ : ℂ) * (u - 1) * x m := by
        have hL_eq : L = ((c₁ : ℂ) + (c₂ : ℂ)) * L := by
          have : (c₁ : ℂ) + (c₂ : ℂ) = 1 := by exact_mod_cast hc_sum
          rw [this, one_mul]
        have hx_eq : x n = (c₁ : ℂ) * u * x m + (c₂ : ℂ) * x (2 ^ k) := by
          dsimp [x, c₁, c₂, m, u]; push_cast; exact_mod_cast hrec
        rw [hx_eq]; (conv_lhs => rw [hL_eq]); ring
      have hu_le : ‖u - 1‖ ≤ ε / 3 := by
        have h1 := norm_sub_rev u 1 ▸ norm_one_sub_fourier_le (β * (b k : ℝ))
        have h2 := hK₂ k (by omega)
        rw [Real.dist_eq, mul_zero, sub_zero,
          abs_of_nonneg (mul_nonneg (by positivity) (Real.distInt_nonneg _))] at h2
        linarith
      have h2k_le : ‖x (2 ^ k) - L‖ ≤ ε / 3 := by
        have h1 := hK₁ k (by omega); rw [Complex.dist_eq] at h1; exact h1.le
      have hm_bound : c₁ * ‖x m - L‖ ≤
          ((2 ^ (K + 2) : ℕ) : ℝ) / (n : ℝ) + c₁ * (2 * (ε / 3)) := by
        by_cases hmK : 2 ^ (K + 1) ≤ m
        · have hmul : c₁ * (((2 ^ (K + 2) : ℕ) : ℝ) / (m : ℝ)) =
              ((2 ^ (K + 2) : ℕ) : ℝ) / (n : ℝ) := by
            dsimp [c₁]; field_simp [hn_pos.ne', (Nat.cast_pos.mpr hm_pos).ne']
          have h1 := mul_le_mul_of_nonneg_left (ih m (by omega) hmK) hc₁_nn
          rwa [mul_add, hmul] at h1
        · push Not at hmK
          have hxm_L : ‖x m - L‖ ≤ 2 :=
            ((norm_sub_le _ _).trans (add_le_add (norm_weylSum_le_one _ m)
              (ge_of_tendsto_norm_le hlim_pow fun j ↦ norm_weylSum_le_one _ _))).trans_eq
              (by norm_num)
          have hm_le2K : (m : ℝ) * 2 ≤ ((2 ^ (K + 2) : ℕ) : ℝ) := by
            have : 2 ^ (K + 2) = 2 ^ (K + 1) * 2 := by ring
            exact_mod_cast (by omega : m * 2 ≤ 2 ^ (K + 2))
          have h1 := mul_le_mul_of_nonneg_left hxm_L hc₁_nn
          have h2 : c₁ * 2 ≤ ((2 ^ (K + 2) : ℕ) : ℝ) / (n : ℝ) := by
            dsimp [c₁]; rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hm_le2K hn_pos.le
          have h3 : 0 ≤ c₁ * (2 * (ε / 3)) := by positivity
          linarith
      have htri : ‖x n - L‖ ≤ c₁ * ‖x m - L‖ + c₂ * ‖x (2 ^ k) - L‖ + c₁ * ‖u - 1‖ * ‖x m‖ := by
        rw [hdecomp]
        have h1 := norm_add_le ((c₁ : ℂ) * (x m - L) + (c₂ : ℂ) * (x (2 ^ k) - L))
          ((c₁ : ℂ) * (u - 1) * x m)
        have h2 := norm_add_le ((c₁ : ℂ) * (x m - L)) ((c₂ : ℂ) * (x (2 ^ k) - L))
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc₁_nn,
          Real.norm_of_nonneg hc₂_nn] at h1 h2; linarith
      have hterm3 : c₁ * ‖u - 1‖ * ‖x m‖ ≤ c₁ * (ε / 3) := by
        have := mul_le_mul_of_nonneg_left (norm_weylSum_le_one _ m : ‖x m‖ ≤ 1)
          (mul_nonneg hc₁_nn (norm_nonneg (u - 1)))
        have := mul_le_mul_of_nonneg_left hu_le hc₁_nn; linarith
      have hterm2 := mul_le_mul_of_nonneg_left h2k_le hc₂_nn
      have hc1_half : 2 * c₁ ≤ 1 := by
        dsimp [c₁]; rw [← mul_div_assoc, div_le_one hn_pos]
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        exact_mod_cast (by omega : 2 * m ≤ n)
      have hsum_eps : c₁ * (2 * (ε / 3)) + c₂ * (ε / 3) + c₁ * (ε / 3) ≤ 2 * (ε / 3) := by
        rw [show c₁ * (2 * (ε / 3)) + c₂ * (ε / 3) + c₁ * (ε / 3) =
          (2 * c₁ + (c₁ + c₂)) * (ε / 3) by ring, hc_sum]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((2 ^ (K + 2) : ℕ) : ℝ) / (ε / 3))
  refine ⟨max (2 ^ (K + 1)) (max 1 N₀), fun n hn ↦ ?_⟩; rw [Complex.dist_eq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv : ((2 ^ (K + 2) : ℕ) : ℝ) / (n : ℝ) < ε / 3 := by
    rw [div_lt_iff₀ hn_pos]
    have h1 := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (by omega : N₀ ≤ n))
    rw [div_lt_iff₀ (by positivity)] at h1; nlinarith
  linarith [hbound n (le_of_max_le_left hn)]

private lemma norm_exp_mul_I_sub_linear_le {t : ℝ} (ht : |t| ≤ 1) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - (1 + (t : ℂ) * Complex.I)‖ ≤ t ^ 2 := by
  have hcos : |Real.cos t - 1| ≤ t ^ 2 / 2 := by
    have hc2 := Real.cos_two_mul (t / 2); have hcs := Real.cos_sq_add_sin_sq (t / 2)
    rw [show 2 * (t / 2) = t by ring] at hc2
    rw [show Real.cos t - 1 = -(2 * Real.sin (t / 2) ^ 2) by linarith, abs_neg,
      abs_of_nonneg (by positivity)]
    have hsq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
      rw [← sq_abs, ← sq_abs (t / 2)]
      exact sq_le_sq.mpr (by simpa [abs_abs] using Real.abs_sin_le_abs (x := t / 2))
    linarith
  have hsin : |Real.sin t - t| ≤ t ^ 2 / 2 := by
    have hcube : |Real.sin t - t| ≤ |t| ^ 3 / 6 := by rw [abs_sub_comm]; exact Real.abs_sub_sin_le t
    have hpow3 : |t| ^ 3 ≤ t ^ 2 := by
      simpa [pow_succ, sq_abs] using mul_le_mul_of_nonneg_left ht (sq_nonneg |t|)
    linarith [show 0 ≤ |t| ^ 3 by positivity]
  have htri := Complex.norm_le_abs_re_add_abs_im
    (Complex.exp ((t : ℂ) * Complex.I) - (1 + (t : ℂ) * Complex.I))
  simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.add_re, Complex.one_re,
    Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
    sub_zero, add_zero, Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.add_im,
    Complex.one_im, Complex.mul_im, mul_one, zero_add] at htri
  linarith

private noncomputable def halfOnePlusFourier (x : ℝ) : ℂ :=
  (1 + fourier 1 (x : UnitAddCircle)) / 2

private lemma norm_halfOnePlusFourier_le_one (x : ℝ) : ‖halfOnePlusFourier x‖ ≤ 1 := by
  rw [halfOnePlusFourier, norm_div, Complex.norm_ofNat, div_le_one (by norm_num)]
  exact (norm_add_le _ _).trans_eq (by rw [norm_one, norm_fourier_eq_one]; norm_num)

private lemma prod_halfOnePlusFourier_pos_of_distInt_bound {y : ℕ → ℝ} {L : ℂ}
    (hlim : Tendsto (fun k ↦ ∏ i ∈ Finset.range k, halfOnePlusFourier (y i)) atTop (𝓝 L))
    (hne : ∀ i, 0 < ‖halfOnePlusFourier (y i)‖)
    {K₀ : ℕ} (hdist : ∀ i, K₀ ≤ i → Real.distInt (y i) ≤ 1 / ((i : ℝ) + 1))
    (hK₀ : 4 ≤ K₀) : 0 < ‖L‖ := by
  have htail_ge : ∀ i, K₀ ≤ i →
      Real.exp (-(Real.pi ^ 2 / (((i : ℝ) + 1) ^ 2))) ≤ ‖halfOnePlusFourier (y i)‖ := fun i hi ↦ by
    set r := y i - (round (y i) : ℝ)
    have hr_abs : |r| ≤ 1 / ((i : ℝ) + 1) := by simpa [Real.distInt_def, r] using hdist i hi
    have heq := fourier_one_eq_exp_of_add_int (show y i = r + (round (y i) : ℝ) by dsimp [r]; ring)
    have hnorm_sq : ‖halfOnePlusFourier (y i)‖ ^ 2 = 1 - Real.sin (Real.pi * r) ^ 2 := by
      rw [halfOnePlusFourier, heq, norm_div, Complex.norm_ofNat, div_pow, Complex.sq_norm,
        Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
        Complex.add_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_add]
      linear_combination (Real.cos_sq_add_sin_sq (2 * Real.pi * r) +
        2 * real_cos_two_pi_mul_eq r) / 4
    have hsin_sq : Real.sin (Real.pi * r) ^ 2 ≤ Real.pi ^ 2 / (((i : ℝ) + 1) ^ 2) := by
      have hsin_le : |Real.sin (Real.pi * r)| ≤ Real.pi * |r| := by
        simpa [abs_mul, abs_of_pos Real.pi_pos] using Real.abs_sin_le_abs (x := Real.pi * r)
      have hpir : Real.pi * |r| ≤ Real.pi / ((i : ℝ) + 1) := by
        rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left hr_abs Real.pi_pos.le
      simpa [sq_abs, div_pow] using pow_le_pow_left₀ (abs_nonneg _) (hsin_le.trans hpir) 2
    set u := Real.pi ^ 2 / (((i : ℝ) + 1) ^ 2)
    have hu_nn : 0 ≤ u := by positivity
    have hu_le : u ≤ 1 / 2 := by
      dsimp [u]; rw [div_le_iff₀ (by positivity)]
      have hi5 : (5 : ℝ) ≤ (i : ℝ) + 1 := by exact_mod_cast (by omega : 5 ≤ i + 1)
      nlinarith [Real.pi_pos, Real.pi_lt_d2]
    have hexp_sq : Real.exp (-u) ^ 2 ≤ 1 - u := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (-u) = -(2 * u) by push_cast; ring,
        ← Real.log_le_log_iff (Real.exp_pos _) (by linarith), Real.log_exp]
      have hlog1 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - u by linarith)
      have hinv_le : (1 - u)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have h1u : 1 - (1 - u)⁻¹ = -(u * (1 - u)⁻¹) := by
        field_simp [show 1 - u ≠ 0 by linarith]; ring
      nlinarith [mul_le_mul_of_nonneg_left hinv_le hu_nn]
    exact (sq_le_sq₀ (Real.exp_pos _).le (hne i).le).mp (by linarith)
  have hsumm := summable_inv_nat_add_sq (Real.pi ^ 2) 1; rw [Nat.cast_one] at hsumm
  let S : ℝ := ∑' i : ℕ, Real.pi ^ 2 / (((i : ℝ) + 1) ^ 2)
  let P0 : ℂ := ∏ i ∈ Finset.range K₀, halfOnePlusFourier (y i)
  have hP0_pos : 0 < ‖P0‖ := by dsimp [P0]; rw [norm_prod]; exact Finset.prod_pos fun i _ ↦ hne i
  have hP_ge : ∀ k, ‖P0‖ * Real.exp (-S) ≤
      ‖∏ i ∈ Finset.range k, halfOnePlusFourier (y i)‖ := fun k ↦ by
    by_cases hk : k ≤ K₀
    · have hprod_le : ‖P0‖ ≤ ‖∏ i ∈ Finset.range k, halfOnePlusFourier (y i)‖ := by
        dsimp [P0]; rw [norm_prod, norm_prod]
        exact Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.range_mono hk)
          (fun _ _ ↦ (hne _).le) (fun _ _ _ ↦ norm_halfOnePlusFourier_le_one _)
      have : Real.exp (-S) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (tsum_nonneg fun _ ↦ by positivity))
      nlinarith
    · push Not at hk
      rw [show ‖P0‖ = ∏ i ∈ Finset.range K₀, ‖halfOnePlusFourier (y i)‖ from norm_prod _ _,
        ← Finset.prod_range_mul_prod_Ico _ hk.le, norm_mul, norm_prod, norm_prod]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      have hprod_ge : Real.exp (-∑ i ∈ Finset.Ico K₀ k, Real.pi ^ 2 / (((i : ℝ) + 1) ^ 2)) ≤
          ∏ i ∈ Finset.Ico K₀ k, ‖halfOnePlusFourier (y i)‖ := by
        rw [← Finset.sum_neg_distrib, Real.exp_sum]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i hi ↦
          htail_ge i (Finset.mem_Ico.mp hi).1
      exact le_trans (Real.exp_le_exp.mpr (neg_le_neg
        (hsumm.sum_le_tsum (Finset.Ico K₀ k) fun _ _ ↦ by positivity))) hprod_ge
  exact lt_of_lt_of_le (mul_pos hP0_pos (Real.exp_pos _))
    (ge_of_tendsto' ((continuous_norm.tendsto L).comp hlim) hP_ge)

private lemma norm_invExpFactor_pair_sub_one_le {d : ℤ} (hd : d ≠ 0) :
    ∃ (C : ℝ) (M₀ : ℕ), 0 < C ∧ ∀ m : ℕ, M₀ ≤ m →
      ‖halfOnePlusFourier ((d : ℝ) * (Real.exp (-1) * ((2 * m + 1).factorial : ℝ))) *
        halfOnePlusFourier ((d : ℝ) * (Real.exp (-1) * ((2 * m + 2).factorial : ℝ))) - 1‖ ≤
        C / (((m : ℝ) + 1) ^ 2) := by
  let D : ℝ := |(d : ℝ)|; have hD_pos : 0 < D := abs_pos.mpr (Int.cast_ne_zero.mpr hd)
  let C : ℝ := 2 * Real.pi * D + 7 * Real.pi ^ 2 * D ^ 2
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * Real.pi * D + 2)
  refine ⟨C, M₀, by positivity, fun m hm ↦ ?_⟩
  obtain ⟨N₀, s₀, heq₀, hs₀_low, hs₀_up⟩ := exp_neg_one_factorial_decomp (2 * m)
  obtain ⟨N₁, s₁, heq₁, hs₁_low, hs₁_up⟩ := exp_neg_one_factorial_decomp (2 * m + 1)
  have hs₀_pos : 0 < s₀ := lt_of_lt_of_le (by positivity) hs₀_low
  have hs₁_pos : 0 < s₁ := lt_of_lt_of_le (by positivity) hs₁_low
  let θ₀ : ℝ := 2 * Real.pi * (d : ℝ) * s₀; let θ₁ : ℝ := -(2 * Real.pi * (d : ℝ) * s₁)
  have hf₀ : fourier 1 (((d : ℝ) * (Real.exp (-1) * (((2 * m + 1).factorial : ℝ))) : ℝ) :
      UnitAddCircle) = Complex.exp ((θ₀ : ℂ) * Complex.I) := by
    rw [show θ₀ = 2 * Real.pi * ((d : ℝ) * s₀) by dsimp [θ₀]; ring]
    refine fourier_one_eq_exp_of_add_int (M := d * N₀) ?_
    have : ((2 * m + 1).factorial : ℝ) * Real.exp (-1) = (N₀ : ℝ) + s₀ := by
      rw [heq₀, pow_mul]; norm_num
    push_cast; linear_combination (d : ℝ) * this
  have hf₁ : fourier 1 (((d : ℝ) * (Real.exp (-1) * (((2 * m + 2).factorial : ℝ))) : ℝ) :
      UnitAddCircle) = Complex.exp ((θ₁ : ℂ) * Complex.I) := by
    rw [show θ₁ = 2 * Real.pi * (-((d : ℝ) * s₁)) by dsimp [θ₁]; ring]
    refine fourier_one_eq_exp_of_add_int (M := d * N₁) ?_
    have : ((2 * m + 2).factorial : ℝ) * Real.exp (-1) = (N₁ : ℝ) - s₁ := by
      rw [heq₁, pow_add, pow_mul]; norm_num; ring
    push_cast; linear_combination (d : ℝ) * this
  have hm_ge : 2 * Real.pi * D + 2 < (m : ℝ) := lt_of_lt_of_le hM₀ (Nat.cast_le.mpr hm)
  have hθ₀_abs : |θ₀| ≤ (2 * Real.pi * D) / ((m : ℝ) + 1) := by
    dsimp [θ₀, D]
    rw [abs_mul, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_pos hs₀_pos, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left
      (hs₀_up.trans (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)))
      (by positivity)
  have hθ₁_abs : |θ₁| ≤ (2 * Real.pi * D) / ((m : ℝ) + 1) := by
    dsimp [θ₁, D]
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_pos hs₁_pos, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left
      (hs₁_up.trans (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)))
      (by positivity)
  let E₀ : ℂ := Complex.exp ((θ₀ : ℂ) * Complex.I) - (1 + (θ₀ : ℂ) * Complex.I)
  let E₁ : ℂ := Complex.exp ((θ₁ : ℂ) * Complex.I) - (1 + (θ₁ : ℂ) * Complex.I)
  have hE₀ := norm_exp_mul_I_sub_linear_le
    (hθ₀_abs.trans ((div_le_one (by positivity)).mpr (by linarith)))
  have hE₁ := norm_exp_mul_I_sub_linear_le
    (hθ₁_abs.trans ((div_le_one (by positivity)).mpr (by linarith)))
  let z₀ := halfOnePlusFourier ((d : ℝ) * (Real.exp (-1) * ((2 * m + 1).factorial : ℝ)))
  let z₁ := halfOnePlusFourier ((d : ℝ) * (Real.exp (-1) * ((2 * m + 2).factorial : ℝ)))
  have hprod_sub : z₀ * z₁ - 1 = (((θ₀ + θ₁) / 2 : ℝ) : ℂ) * Complex.I -
      (((θ₀ / 2) * (θ₁ / 2) : ℝ) : ℂ) + (E₀ / 2) * z₁ +
      (1 + ((θ₀ / 2 : ℝ) : ℂ) * Complex.I) * (E₁ / 2) := by
    have hz₀ : z₀ = 1 + ((θ₀ / 2 : ℝ) : ℂ) * Complex.I + E₀ / 2 := by
      dsimp [z₀, E₀]; rw [halfOnePlusFourier, hf₀]; push_cast; ring
    have hz₁ : z₁ = 1 + ((θ₁ / 2 : ℝ) : ℂ) * Complex.I + E₁ / 2 := by
      dsimp [z₁, E₁]; rw [halfOnePlusFourier, hf₁]; push_cast; ring
    rw [hz₀, hz₁]; clear_value E₀ E₁; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hs_diff : 0 ≤ s₀ - s₁ := by
    push_cast at hs₀_low hs₁_up
    rw [show (2 * (m : ℝ) + 1) + 2 = 2 * (m : ℝ) + 3 by ring] at hs₁_up
    linarith
  have hsum_abs : |θ₀ + θ₁| ≤ (2 * Real.pi * D) / (((m : ℝ) + 1) ^ 2) := by
    rw [show θ₀ + θ₁ = 2 * Real.pi * (d : ℝ) * (s₀ - s₁) by dsimp [θ₀, θ₁]; ring, abs_mul, abs_mul,
      abs_of_pos Real.two_pi_pos, abs_of_nonneg hs_diff]
    calc 2 * Real.pi * |(d : ℝ)| * (s₀ - s₁) = (2 * Real.pi * D) * (s₀ - s₁) := rfl
      _ ≤ (2 * Real.pi * D) * (1 / (((m : ℝ) + 1) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hpos1 : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
          have h2 : (1 : ℝ) / ((2 * m : ℕ) + 2 : ℝ) - 1 / ((2 * m + 1 : ℕ) + 3 : ℝ) ≤
              1 / (((m : ℝ) + 1) ^ 2) := by
            push_cast; rw [div_sub_div _ _ hpos1.ne' (by linarith),
              div_le_div_iff₀ (mul_pos hpos1 (by linarith)) (by positivity)]; nlinarith
          linarith
      _ = (2 * Real.pi * D) / (((m : ℝ) + 1) ^ 2) := by ring
  have hθ₀_sq : θ₀ ^ 2 ≤ (4 * Real.pi ^ 2 * D ^ 2) / (((m : ℝ) + 1) ^ 2) := by
    rw [← sq_abs θ₀]; refine (pow_le_pow_left₀ (abs_nonneg _) hθ₀_abs 2).trans_eq ?_
    rw [div_pow]; congr 1; ring
  have hθ₁_sq : θ₁ ^ 2 ≤ (4 * Real.pi ^ 2 * D ^ 2) / (((m : ℝ) + 1) ^ 2) := by
    rw [← sq_abs θ₁]; refine (pow_le_pow_left₀ (abs_nonneg _) hθ₁_abs 2).trans_eq ?_
    rw [div_pow]; congr 1; ring
  have hnorm_sum : ‖(((θ₀ + θ₁) / 2 : ℝ) : ℂ) * Complex.I‖ ≤
      (Real.pi * D) / (((m : ℝ) + 1) ^ 2) := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (div_le_div_of_nonneg_right hsum_abs (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
  have hnorm_cross : ‖(((θ₀ / 2) * (θ₁ / 2) : ℝ) : ℂ)‖ ≤
      (Real.pi ^ 2 * D ^ 2) / (((m : ℝ) + 1) ^ 2) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |θ₀| / 2 * (|θ₁| / 2)
        ≤ ((2 * Real.pi * D) / ((m : ℝ) + 1)) / 2 *
            (((2 * Real.pi * D) / ((m : ℝ) + 1)) / 2) := by gcongr
      _ = _ := by field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
  have hnorm_E₀ : ‖(E₀ / 2) * z₁‖ ≤ (2 * Real.pi ^ 2 * D ^ 2) / (((m : ℝ) + 1) ^ 2) := by
    rw [norm_mul, norm_div, Complex.norm_ofNat]
    calc ‖E₀‖ / 2 * ‖z₁‖ ≤ ((4 * Real.pi ^ 2 * D ^ 2) / (((m : ℝ) + 1) ^ 2)) / 2 * 1 := by
          gcongr; exacts [hE₀.trans hθ₀_sq, norm_halfOnePlusFourier_le_one _]
      _ = _ := by ring
  have hnorm_E₁ : ‖(1 + ((θ₀ / 2 : ℝ) : ℂ) * Complex.I) * (E₁ / 2)‖ ≤
      (4 * Real.pi ^ 2 * D ^ 2) / (((m : ℝ) + 1) ^ 2) := by
    have hpre : ‖(1 : ℂ) + ((θ₀ / 2 : ℝ) : ℂ) * Complex.I‖ ≤ 2 := by
      have htri := norm_add_le (1 : ℂ) (((θ₀ / 2 : ℝ) : ℂ) * Complex.I)
      rw [norm_one, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      linarith [le_trans hθ₀_abs ((div_le_one (by positivity)).mpr (by linarith))]
    rw [norm_mul, norm_div, Complex.norm_ofNat]
    calc ‖(1 : ℂ) + ((θ₀ / 2 : ℝ) : ℂ) * Complex.I‖ * (‖E₁‖ / 2)
        ≤ 2 * (((4 * Real.pi ^ 2 * D ^ 2) / (((m : ℝ) + 1) ^ 2)) / 2) := by
          gcongr; exact hE₁.trans hθ₁_sq
      _ = _ := by ring
  change ‖z₀ * z₁ - 1‖ ≤ _; rw [hprod_sub]
  have htri1 := norm_add_le
    ((((θ₀ + θ₁) / 2 : ℝ) : ℂ) * Complex.I - (((θ₀ / 2) * (θ₁ / 2) : ℝ) : ℂ) + (E₀ / 2) * z₁)
    ((1 + ((θ₀ / 2 : ℝ) : ℂ) * Complex.I) * (E₁ / 2))
  have htri2 := norm_add_le
    ((((θ₀ + θ₁) / 2 : ℝ) : ℂ) * Complex.I - (((θ₀ / 2) * (θ₁ / 2) : ℝ) : ℂ)) ((E₀ / 2) * z₁)
  have htri3 := norm_sub_le ((((θ₀ + θ₁) / 2 : ℝ) : ℂ) * Complex.I)
    (((θ₀ / 2) * (θ₁ / 2) : ℝ) : ℂ)
  have hsum_ineq : ‖(((θ₀ + θ₁) / 2 : ℝ) : ℂ) * Complex.I -
      (((θ₀ / 2) * (θ₁ / 2) : ℝ) : ℂ) + (E₀ / 2) * z₁ +
      (1 + ((θ₀ / 2 : ℝ) : ℂ) * Complex.I) * (E₁ / 2)‖ ≤
      (Real.pi * D + 7 * Real.pi ^ 2 * D ^ 2) / (((m : ℝ) + 1) ^ 2) := by
    rw [show (Real.pi * D + 7 * Real.pi ^ 2 * D ^ 2) / (((m : ℝ) + 1) ^ 2) =
      (Real.pi * D) / (((m : ℝ) + 1) ^ 2) + (Real.pi ^ 2 * D ^ 2) / (((m : ℝ) + 1) ^ 2) +
      (2 * Real.pi ^ 2 * D ^ 2) / (((m : ℝ) + 1) ^ 2) +
      (4 * Real.pi ^ 2 * D ^ 2) / (((m : ℝ) + 1) ^ 2) by ring]
    linarith
  exact hsum_ineq.trans (div_le_div_of_nonneg_right (by dsimp [C]; nlinarith [Real.pi_pos, hD_pos])
    (by positivity))

private noncomputable def invExpFactor (d : ℤ) (i : ℕ) : ℂ :=
  halfOnePlusFourier ((d : ℝ) * (Real.exp (-1) * ((i + 1).factorial : ℝ)))

private lemma tendsto_prod_invExpFactor (d : ℤ) :
    ∃ L : ℂ, Tendsto (fun k ↦ ∏ i ∈ Finset.range k, invExpFactor d i) atTop (𝓝 L) := by
  let P : ℕ → ℂ := fun k ↦ ∏ i ∈ Finset.range k, invExpFactor d i
  have hP_norm_le : ∀ k, ‖P k‖ ≤ 1 := fun k ↦
    norm_prod_le_one _ _ fun i _ ↦ norm_halfOnePlusFourier_le_one _
  by_cases hd : d = 0
  · subst hd; refine ⟨1, tendsto_const_nhds.congr fun k ↦ ?_⟩
    exact (Finset.prod_eq_one fun i _ ↦ by simp [invExpFactor, halfOnePlusFourier]).symm
  · obtain ⟨C, M₀, hC, hpair⟩ := norm_invExpFactor_pair_sub_one_le hd
    have hsumm := summable_inv_nat_add_sq C 1
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp
      (tendsto_sum_nat_add (fun m ↦ C / (((m : ℝ) + 1) ^ 2))) (ε / 3) (by positivity)
    obtain ⟨K₂, hK₂⟩ := exists_nat_gt ((2 * Real.pi * |(d : ℝ)|) / (ε / 3))
    refine ⟨max (2 * M₀) (max (2 * M₁) K₂), fun p hp q hq ↦ ?_⟩
    wlog hpq : p ≤ q generalizing p q
    · rw [dist_comm]; exact this q hq p hp (le_of_not_ge hpq)
    have hstep1 : ∀ k, K₂ ≤ k → ‖P (k + 1) - P k‖ < ε / 3 := fun k hk ↦ by
      rw [show P (k + 1) - P k = P k * (invExpFactor d k - 1) from by
        dsimp [P]; rw [Finset.prod_range_succ]; ring, norm_mul]
      have h1 : ‖invExpFactor d k - 1‖ ≤ Real.pi * |(d : ℝ)| / ((k : ℝ) + 2) := by
        rw [show invExpFactor d k - 1 = -(1 - fourier 1 (((d : ℝ) * (Real.exp (-1) *
          ((k + 1).factorial : ℝ)) : ℝ) : UnitAddCircle)) / 2 from by
            rw [invExpFactor, halfOnePlusFourier]; ring, norm_div, norm_neg, Complex.norm_ofNat]
        have hfour := norm_one_sub_fourier_le ((d : ℝ) * (Real.exp (-1) * ((k + 1).factorial : ℝ)))
        have hdist := le_trans (distInt_zsmul_le d (Real.exp (-1) * ((k + 1).factorial : ℝ)))
          (mul_le_mul_of_nonneg_left (distInt_factorial_inv_exp k).2 (abs_nonneg _))
        have hmul := mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ 2 * Real.pi)
        linarith [show 2 * Real.pi * (|(d : ℝ)| * (1 / ((k : ℝ) + 2))) / 2 =
          Real.pi * |(d : ℝ)| / ((k : ℝ) + 2) by ring]
      have h2 : Real.pi * |(d : ℝ)| / ((k : ℝ) + 2) < ε / 3 := by
        rw [div_lt_iff₀ (by positivity)]
        have hk_gt := lt_of_lt_of_le hK₂ (Nat.cast_le.mpr hk)
        rw [div_lt_iff₀ (by positivity)] at hk_gt; nlinarith [Real.pi_pos, abs_nonneg (d : ℝ)]
      have h3 := mul_le_mul_of_nonneg_right (hP_norm_le k) (norm_nonneg (invExpFactor d k - 1))
      linarith
    have hstep2 : ∀ m, max M₀ M₁ ≤ m →
        ‖P (2 * (m + 1)) - P (2 * m)‖ ≤ C / (((m : ℝ) + 1) ^ 2) := fun m hm ↦ by
      rw [show P (2 * (m + 1)) - P (2 * m) =
          P (2 * m) * (invExpFactor d (2 * m) * invExpFactor d (2 * m + 1) - 1) from by
        dsimp [P]; rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.prod_range_succ,
          Finset.prod_range_succ]; ring, norm_mul]
      have hpair_m := hpair m (le_trans (le_max_left M₀ M₁) hm)
      rw [show 2 * m + 2 = 2 * m + 1 + 1 by omega] at hpair_m
      exact (mul_le_mul_of_nonneg_right (hP_norm_le (2 * m)) (norm_nonneg _)).trans
        (by simpa only [one_mul, invExpFactor] using hpair_m)
    have heven_chain : ∀ a b : ℕ, max M₀ M₁ ≤ a → a ≤ b → ‖P (2 * b) - P (2 * a)‖ < ε / 3 :=
        fun a b ha hab ↦ by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
      have hsum_le : ‖P (2 * (a + t)) - P (2 * a)‖ ≤
          ∑ j ∈ Finset.range t, C / ((((a + j : ℕ) : ℝ) + 1) ^ 2) := by
        induction t with
        | zero => simp
        | succ t ih =>
          calc ‖P (2 * (a + (t + 1))) - P (2 * a)‖
              ≤ ‖P (2 * (a + (t + 1))) - P (2 * (a + t))‖ + ‖P (2 * (a + t)) - P (2 * a)‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ C / ((((a + t : ℕ) : ℝ) + 1) ^ 2) +
                  ∑ j ∈ Finset.range t, C / ((((a + j : ℕ) : ℝ) + 1) ^ 2) := by
                rw [show a + (t + 1) = (a + t) + 1 by omega]
                exact add_le_add (hstep2 (a + t) (by omega)) (ih (by omega))
            _ = ∑ j ∈ Finset.range (t + 1), C / ((((a + j : ℕ) : ℝ) + 1) ^ 2) := by
                rw [Finset.sum_range_succ, add_comm]
      have h1 := ((summable_nat_add_iff a).mpr hsumm).sum_le_tsum (Finset.range t)
        (fun _ _ ↦ by positivity)
      have h2 := hM₁ a (le_trans (le_max_right M₀ M₁) ha)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun j ↦ by positivity)] at h2
      have heq_sum : (∑ j ∈ Finset.range t, C / ((((a + j : ℕ) : ℝ) + 1) ^ 2)) =
          ∑ j ∈ Finset.range t, C / ((((j + a : ℕ) : ℝ) + 1) ^ 2) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [add_comm a j]
      linarith
    rw [Complex.dist_eq]; change ‖P p - P q‖ < ε; let a := (p + 1) / 2; let b := q / 2
    rcases show a ≤ b ∨ q ≤ p + 1 by omega with hab | hclose
    · have hpa : ‖P (2 * a) - P p‖ ≤ ε / 3 := by
        rcases Nat.even_or_odd p with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · rw [show a = m by omega, ← two_mul, sub_self, norm_zero]; positivity
        · rw [show 2 * a = (2 * m + 1) + 1 by omega]; exact (hstep1 (2 * m + 1) (by omega)).le
      have hqb : ‖P q - P (2 * b)‖ ≤ ε / 3 := by
        rcases Nat.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · rw [show b = m by omega, ← two_mul, sub_self, norm_zero]; positivity
        · rw [show 2 * b = 2 * m by omega]; exact (hstep1 (2 * m) (by omega)).le
      have hab_lt := heven_chain a b (by omega) hab
      have := norm_sub_le_norm_sub_add_norm_sub (P q) (P (2 * b)) (P p)
      have := norm_sub_le_norm_sub_add_norm_sub (P (2 * b)) (P (2 * a)) (P p)
      rw [norm_sub_rev (P p) (P q)]; linarith
    · rcases Nat.eq_or_lt_of_le hpq with rfl | hlt
      · simpa using hε
      · rw [show q = p + 1 by omega, norm_sub_rev]
        exact lt_trans (hstep1 p (by omega)) (by linarith)

private lemma norm_invExpProd_limit_le {d : ℤ} {L : ℂ}
    (hL : Tendsto (fun k ↦ ∏ i ∈ Finset.range k, invExpFactor d i) atTop (𝓝 L)) :
    ‖L‖ ≤ (4 / 3 : ℝ) ^ 10 * (3 / 4 : ℝ) ^ d.natAbs := by
  by_cases hm : d.natAbs < 10
  · have hL1 := ge_of_tendsto_norm_le hL fun k ↦
      norm_prod_le_one _ _ fun i _ ↦ norm_halfOnePlusFourier_le_one _
    have h1 : (3 / 4 : ℝ) ^ 10 ≤ (3 / 4 : ℝ) ^ d.natAbs :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm.le
    have h2 : (4 / 3 : ℝ) ^ 10 * (3 / 4 : ℝ) ^ 10 = 1 := by norm_num
    nlinarith [show (0 : ℝ) < (4 / 3 : ℝ) ^ 10 by positivity]
  · push Not at hm; set m : ℕ := d.natAbs
    have hfactor_le : ∀ i ∈ Finset.Ico (2 * m - 2) (3 * m - 2), ‖invExpFactor d i‖ ≤ 3 / 4 :=
        fun i hi ↦ by
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
      have hi_low : (2 * d.natAbs : ℝ) ≤ (i : ℝ) + 2 := by exact_mod_cast (by omega : 2 * m ≤ i + 2)
      have hi_up : (i : ℝ) + 3 ≤ 3 * d.natAbs := by exact_mod_cast (by omega : i + 3 ≤ 3 * m)
      have hup_half : (d.natAbs : ℝ) * (1 / ((i : ℝ) + 2)) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
      obtain ⟨s, hs_low, _, _, hdist_eq⟩ := distInt_factorial_inv_exp_aux d i
      have hdist_ge :
          1 / 3 ≤ Real.distInt ((d : ℝ) * (Real.exp (-1) * ((i + 1).factorial : ℝ))) := by
        rw [hdist_eq hup_half]
        have := mul_le_mul_of_nonneg_left hs_low (Nat.cast_nonneg d.natAbs)
        have : (1 : ℝ) / 3 ≤ (d.natAbs : ℝ) * (1 / ((i : ℝ) + 3)) := by
          rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
        linarith
      set u := fourier 1 (((d : ℝ) * (Real.exp (-1) * ((i + 1).factorial : ℝ)) : ℝ) : UnitAddCircle)
      have hsub_ge : 4 / 3 ≤ ‖(1 : ℂ) - u‖ := by
        linarith [four_mul_distInt_le_norm_one_sub_fourier
          ((d : ℝ) * (Real.exp (-1) * ((i + 1).factorial : ℝ)))]
      have hpara : ‖(1 : ℂ) + u‖ ^ 2 + ‖(1 : ℂ) - u‖ ^ 2 = 4 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub]
        have h2 : Complex.normSq u = 1 := by rw [← Complex.sq_norm, norm_fourier_eq_one]; norm_num
        simp [h2]; norm_num
      have hadd_sq : ‖(1 : ℂ) + u‖ ^ 2 ≤ 20 / 9 := by
        linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4 / 3) hsub_ge 2]
      change ‖((1 : ℂ) + u) / 2‖ ≤ 3 / 4; rw [norm_div, Complex.norm_ofNat]
      have hle : ‖(1 : ℂ) + u‖ ≤ 3 / 2 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by linarith)
      linarith
    have hPk_le : ∀ k, 3 * m ≤ k → ‖∏ i ∈ Finset.range k, invExpFactor d i‖ ≤ (3 / 4 : ℝ) ^ m :=
        fun k hk ↦ by
      rw [norm_prod]
      have hsub : Finset.Ico (2 * m - 2) (3 * m - 2) ⊆ Finset.range k := fun i hi ↦ by
        simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
      have h1 := Finset.prod_le_prod_of_subset_of_le_one₀ (f := fun i ↦ ‖invExpFactor d i‖) hsub
        (fun _ _ ↦ norm_nonneg _) (fun _ _ _ ↦ norm_halfOnePlusFourier_le_one _)
      have h2 := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfactor_le
      rw [Finset.prod_const, Nat.card_Ico, show 3 * m - 2 - (2 * m - 2) = m by omega] at h2
      exact le_trans h1 h2
    have hL_le : ‖L‖ ≤ (3 / 4 : ℝ) ^ m :=
      ge_of_tendsto_norm_le (hL.comp (tendsto_add_atTop_nat (3 * m)))
        fun k ↦ hPk_le (k + 3 * m) (by omega)
    have hC1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ 10 := one_le_pow₀ (by norm_num)
    nlinarith [show (0 : ℝ) ≤ (3 / 4 : ℝ) ^ m by positivity]

private lemma fourier_sub_apply (d : ℤ) (x y : UnitAddCircle) :
    (fourier d (x - y) : ℂ) = fourier d x * fourier (-d) y := by
  simp only [fourier_apply, sub_eq_add_neg, smul_add, smul_neg, AddCircle.toCircle_add,
    Circle.coe_mul, neg_smul]

private lemma card_filter_sub_eq_natAbs (N : ℕ) {d : ℤ}
    (hd : d ∈ Finset.Icc (-(N : ℤ)) N) :
    ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
      (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = d)).card = N + 1 - d.natAbs := by
  rw [Finset.mem_Icc] at hd; rw [← Finset.card_range (N + 1 - d.natAbs)]
  rcases Int.natAbs_eq d with hd_eq | hd_eq
  · refine Finset.card_bij (fun (p : ℕ × ℕ) _ ↦ p.2) (fun ⟨m, n⟩ hmn ↦ ?_)
      (fun ⟨m₁, n₁⟩ h₁ ⟨m₂, n₂⟩ h₂ heq ↦ ?_) (fun j hj ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmn ⊢; omega
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h₁ h₂
      ext <;> dsimp at heq <;> omega
    · rw [Finset.mem_range] at hj
      refine ⟨(j + d.natAbs, j), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  · refine Finset.card_bij (fun (p : ℕ × ℕ) _ ↦ p.1) (fun ⟨m, n⟩ hmn ↦ ?_)
      (fun ⟨m₁, n₁⟩ h₁ ⟨m₂, n₂⟩ h₂ heq ↦ ?_) (fun j hj ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmn ⊢; omega
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h₁ h₂
      ext <;> dsimp at heq <;> omega
    · rw [Finset.mem_range] at hj
      refine ⟨(j, j + d.natAbs), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega

private lemma fourier_term_contDiff (k : ℤ) (a : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ (fourier k (t : UnitAddCircle) : ℂ) * a) := by
  have hexp : (fun t : ℝ ↦ (fourier k (t : UnitAddCircle) : ℂ) * a) =
      fun t : ℝ ↦ Complex.exp ((2 * Real.pi * (k : ℂ) * Complex.I) * (t : ℂ)) * a := by
    ext t; simp only [fourier_coe_apply, Complex.ofReal_one, div_one]; congr 2; ring
  rw [hexp]
  exact (((Complex.contDiff_exp : ContDiff ℂ (⊤ : ℕ∞) Complex.exp).restrict_scalars ℝ).comp
    (contDiff_const.mul Complex.ofRealCLM.contDiff)).mul contDiff_const

private lemma fourier_term_iteratedDeriv (k : ℤ) (a : ℂ) (p : ℕ) :
    iteratedDeriv p (fun t : ℝ ↦ (fourier k (t : UnitAddCircle) : ℂ) * a) =
      fun t : ℝ ↦ (2 * Real.pi * Complex.I * (k : ℂ)) ^ p *
        ((fourier k (t : UnitAddCircle) : ℂ) * a) := by
  induction p with
  | zero => ext t; simp
  | succ p ih =>
    rw [iteratedDeriv_succ, ih]; ext t
    have h1 : HasDerivAt (fun s : ℝ ↦ (fourier k (s : UnitAddCircle) : ℂ) * a)
        (2 * Real.pi * Complex.I * (k : ℂ) * ((fourier k (t : UnitAddCircle) : ℂ) * a)) t := by
      simpa [div_one, mul_assoc] using (hasDerivAt_fourier (1 : ℝ) k t).mul_const a
    rw [(h1.const_mul ((2 * Real.pi * Complex.I * (k : ℂ)) ^ p)).deriv, pow_succ']; ring

private lemma fourierSeries_contMDiff {c : ℤ → ℂ} {r C : ℝ}
    (hc : ∀ k : ℤ, ‖c (-k)‖ ≤ C * r ^ k.natAbs)
    (hsum : ∀ p : ℕ, Summable (fun k : ℤ ↦ (k.natAbs : ℝ) ^ p * r ^ k.natAbs)) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) (∞ : ℕ∞ω)
      (fun x : UnitAddCircle ↦ (∑' k : ℤ, (fourier k x : ℂ) * c (-k)).re) := by
  let g : ℤ → ℝ → ℂ := fun k t ↦ (fourier k (t : UnitAddCircle) : ℂ) * c (-k)
  let v : ℕ → ℤ → ℝ := fun p k ↦ (C * (2 * Real.pi) ^ p) * ((k.natAbs : ℝ) ^ p * r ^ k.natAbs)
  have huC_cd : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ ∑' k : ℤ, g k t) :=
    contDiff_tsum (fun k ↦ fourier_term_contDiff k (c (-k)))
      (fun p _ ↦ by simpa [v, mul_assoc] using (hsum p).mul_left (C * (2 * Real.pi) ^ p))
      fun p k t _ ↦ by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, fourier_term_iteratedDeriv, norm_mul,
          norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast,
          ← Int.cast_abs, Int.abs_eq_natAbs, norm_mul, norm_fourier_eq_one, one_mul, mul_pow,
          Int.cast_natCast]
        have h1 := mul_le_mul_of_nonneg_left (hc k)
          (by positivity : 0 ≤ (2 * Real.pi) ^ p * (k.natAbs : ℝ) ^ p)
        simpa [v, mul_assoc, mul_left_comm, mul_comm] using h1
  have hu_cd : ContDiff ℝ (⊤ : ℕ∞)
      ((fun x : UnitAddCircle ↦ (∑' k : ℤ, (fourier k x : ℂ) * c (-k)).re) ∘
        ((↑) : ℝ → UnitAddCircle)) := Complex.reCLM.contDiff.comp huC_cd
  exact ((AddCircle.isLocalDiffeomorph_coe 1 (∞ : ℕ∞ω)).contMDiff_comp_iff
    QuotientAddGroup.mk_surjective le_rfl).mp (contMDiff_iff_contDiff.mpr hu_cd)

private lemma fejerKernel_integral_eq (μ : ProbabilityMeasure UnitAddCircle) (x₀ : UnitAddCircle)
    (N : ℕ) :
    ((∫ x, ‖∑ m ∈ Finset.range (N + 1), (fourier (m : ℤ) (x₀ - x) : ℂ)‖ ^ 2 /
      ((N : ℝ) + 1) ∂(μ : Measure UnitAddCircle) : ℝ) : ℂ) =
    ∑ d ∈ Finset.Icc (-(N : ℤ)) N,
      ((((N + 1 - d.natAbs : ℕ) : ℝ) / ((N : ℝ) + 1) : ℝ) : ℂ) *
        ((fourier d x₀ : ℂ) * ∫ y, (fourier (-d) y : ℂ) ∂(μ : Measure UnitAddCircle)) := by
  rw [← integral_complex_ofReal]
  have hpt : ∀ x : UnitAddCircle,
      ((‖∑ m ∈ Finset.range (N + 1), (fourier (m : ℤ) (x₀ - x) : ℂ)‖ ^ 2 /
        ((N : ℝ) + 1) : ℝ) : ℂ) =
      ∑ d ∈ Finset.Icc (-(N : ℤ)) N,
        ((((N + 1 - d.natAbs : ℕ) : ℝ) / ((N : ℝ) + 1) : ℝ) : ℂ) *
          ((fourier d x₀ : ℂ) * fourier (-d) x) := fun x ↦ by
    let S : ℂ := ∑ m ∈ Finset.range (N + 1), (fourier (m : ℤ) (x₀ - x) : ℂ)
    have hN0 : ((N : ℝ) + 1 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < (N : ℝ) + 1).ne'
    have hK_mul : ((N : ℝ) + 1 : ℂ) * (((‖S‖ ^ 2 / ((N : ℝ) + 1) : ℝ) : ℂ)) = (‖S‖ : ℂ) ^ 2 := by
      push_cast; field_simp [hN0]
    have hterm : ∀ m n : ℕ, (fourier (m : ℤ) (x₀ - x) : ℂ) *
        starRingEnd ℂ (fourier (n : ℤ) (x₀ - x)) =
        fourier ((m : ℤ) - (n : ℤ)) x₀ * fourier (-((m : ℤ) - (n : ℤ))) x := fun m n ↦ by
      rw [← fourier_neg, ← fourier_add, ← sub_eq_add_neg, fourier_sub_apply]
    have hS_sq : (‖S‖ : ℂ) ^ 2 = ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        ((fourier ((p.1 : ℤ) - (p.2 : ℤ)) x₀ : ℂ) * fourier (-((p.1 : ℤ) - (p.2 : ℤ))) x) := by
      rw [← Complex.mul_conj' S]; dsimp [S]; rw [map_sum, Finset.sum_mul]
      rw [Finset.sum_congr rfl fun m _ ↦ Finset.mul_sum _ _ _, ← Finset.sum_product']
      exact Finset.sum_congr rfl fun p _ ↦ hterm p.1 p.2
    have hmaps : ∀ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (p.1 : ℤ) - (p.2 : ℤ) ∈ Finset.Icc (-(N : ℤ)) N := fun p hp ↦ by
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp ⊢; omega
    have hfib := Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ))
      hmaps (fun p : ℕ × ℕ ↦
        (fourier ((p.1 : ℤ) - (p.2 : ℤ)) x₀ : ℂ) * fourier (-((p.1 : ℤ) - (p.2 : ℤ))) x)
    have hfib_eq : ∑ d ∈ Finset.Icc (-(N : ℤ)) N,
        ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
          (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = d),
          ((fourier ((p.1 : ℤ) - (p.2 : ℤ)) x₀ : ℂ) * fourier (-((p.1 : ℤ) - (p.2 : ℤ))) x) =
        ∑ d ∈ Finset.Icc (-(N : ℤ)) N,
          ((N + 1 - d.natAbs : ℕ) : ℂ) * ((fourier d x₀ : ℂ) * fourier (-d) x) :=
      Finset.sum_congr rfl fun d hd ↦ by
        have hin :
            ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
                (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = d),
              ((fourier ((p.1 : ℤ) - (p.2 : ℤ)) x₀ : ℂ) *
                fourier (-((p.1 : ℤ) - (p.2 : ℤ))) x) =
            ∑ _p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
                (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = d),
              ((fourier d x₀ : ℂ) * fourier (-d) x) :=
          Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
        rw [hin, Finset.sum_const, card_filter_sub_eq_natAbs N hd, nsmul_eq_mul]
    apply mul_left_cancel₀ hN0
    rw [hK_mul, hS_sq, ← hfib, hfib_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_; push_cast; field_simp [hN0]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun d _ ↦
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))]
  exact Finset.sum_congr rfl fun d _ ↦ by simp only [integral_const_mul]

private lemma fourierSeries_nonneg_of_fejer (μ : ProbabilityMeasure UnitAddCircle) {r C : ℝ}
    (hs0 : Summable (fun k : ℤ ↦ C * r ^ k.natAbs))
    (hbound : ∀ k : ℤ,
      ‖∫ x, (fourier (-k) x : ℂ) ∂(μ : Measure UnitAddCircle)‖ ≤ C * r ^ k.natAbs)
    (x₀ : UnitAddCircle) :
    0 ≤ (∑' k : ℤ,
      (fourier k x₀ : ℂ) * ∫ y, (fourier (-k) y : ℂ) ∂(μ : Measure UnitAddCircle)).re := by
  let a : ℤ → ℂ := fun d ↦
    (fourier d x₀ : ℂ) * ∫ y, (fourier (-d) y : ℂ) ∂(μ : Measure UnitAddCircle)
  let uC : ℂ := ∑' k : ℤ, a k
  let w : ℕ → ℤ → ℝ := fun N d ↦ ((N + 1 - d.natAbs : ℕ) : ℝ) / ((N : ℝ) + 1)
  let K : ℕ → UnitAddCircle → ℝ := fun N x ↦
    ‖∑ m ∈ Finset.range (N + 1), (fourier (m : ℤ) (x₀ - x) : ℂ)‖ ^ 2 / ((N : ℝ) + 1)
  have ha_bound : ∀ d : ℤ, ‖a d‖ ≤ C * r ^ d.natAbs := fun d ↦ by
    rw [show a d = (fourier d x₀ : ℂ) * ∫ y, (fourier (-d) y : ℂ) ∂(μ : Measure UnitAddCircle)
      from rfl, norm_mul, norm_fourier_eq_one, one_mul]
    exact hbound d
  have ha_sum : Summable a := hs0.of_norm_bounded ha_bound
  have hK_tendsto :
      Tendsto (fun N : ℕ ↦ ((∫ x, K N x ∂(μ : Measure UnitAddCircle) : ℝ) : ℂ)) atTop (𝓝 uC) := by
    simp_rw [show ∀ N, ((∫ x, K N x ∂(μ : Measure UnitAddCircle) : ℝ) : ℂ) =
      ∑ d ∈ Finset.Icc (-(N : ℤ)) N, (w N d : ℂ) * a d from fejerKernel_integral_eq μ x₀]
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨s₀, hs₀⟩ := Metric.tendsto_atTop.mp ha_sum.hasSum (ε / 3) (by positivity)
    obtain ⟨s₁, hs₁⟩ := Metric.tendsto_atTop.mp hs0.hasSum (ε / 6) (by positivity)
    let M : ℕ := ((s₀ ∪ s₁).image Int.natAbs).sup id
    have hs₀_sub : s₀ ⊆ Finset.Icc (-(M : ℤ)) M := fun d hd ↦ by
      have hle : d.natAbs ≤ M :=
        Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hd))
      rw [Finset.mem_Icc]; exact ⟨by omega, by omega⟩
    have hs₁_sub : s₁ ⊆ Finset.Icc (-(M : ℤ)) M := fun d hd ↦ by
      have hle : d.natAbs ≤ M :=
        Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hd))
      rw [Finset.mem_Icc]; exact ⟨by omega, by omega⟩
    have hfin_lim : Tendsto (fun N : ℕ ↦
        ∑ d ∈ Finset.Icc (-(M : ℤ)) M, (((w N d - 1 : ℝ) : ℂ) * a d)) atTop (𝓝 0) := by
      rw [← Finset.sum_const_zero]; refine tendsto_finsetSum _ fun d _ ↦ ?_
      have hw_lim : Tendsto (fun N : ℕ ↦ w N d) atTop (𝓝 1) := by
        have h1 : ∀ᶠ N : ℕ in atTop, w N d = 1 - (d.natAbs : ℝ) / ((N : ℝ) + 1) := by
          filter_upwards [eventually_ge_atTop d.natAbs] with N hN
          dsimp [w]; rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one, sub_div,
            div_self (by positivity : (N : ℝ) + 1 ≠ 0)]
        have hinv : Tendsto (fun N : ℕ ↦ (d.natAbs : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using
            (tendsto_const_nhds (x := (d.natAbs : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).congr' (h1.mono fun _ h ↦ h.symm)
      simpa using ((Complex.continuous_ofReal.continuousAt.tendsto.comp
        (hw_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))))).mul_const (a d)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hfin_lim (ε / 3) (by positivity)
    refine ⟨max M N₀, fun N hN ↦ ?_⟩
    have hMN : M ≤ N := le_trans (le_max_left _ _) hN
    have hsub_M : Finset.Icc (-(M : ℤ)) M ⊆ Finset.Icc (-(N : ℤ)) N :=
      Finset.Icc_subset_Icc (by omega) (by omega)
    let T : Finset ℤ := Finset.Icc (-(N : ℤ)) N \ Finset.Icc (-(M : ℤ)) M
    have hterm1 : ‖∑ d ∈ Finset.Icc (-(N : ℤ)) N, a d - uC‖ < ε / 3 := by
      simpa [Complex.dist_eq, uC] using hs₀ _ (hs₀_sub.trans hsub_M)
    have hterm2 : ‖∑ d ∈ Finset.Icc (-(M : ℤ)) M, (((w N d - 1 : ℝ) : ℂ) * a d)‖ < ε / 3 := by
      simpa [Complex.dist_eq] using hN₀ N (le_trans (le_max_right _ _) hN)
    have hsum_T : ∑ d ∈ T, C * r ^ d.natAbs < ε / 3 := by
      have hA := hs₁ s₁ subset_rfl; have hB := hs₁ (s₁ ∪ T) Finset.subset_union_left
      rw [Real.dist_eq] at hA hB
      have hdisj : Disjoint s₁ T :=
        Finset.disjoint_left.mpr fun d hd1 hdT ↦ (Finset.mem_sdiff.mp hdT).2 (hs₁_sub hd1)
      have heq := Finset.sum_union (f := fun d : ℤ ↦ C * r ^ d.natAbs) hdisj
      dsimp only at hA hB; linarith [(abs_lt.mp hA).1, (abs_lt.mp hB).2, heq]
    have hterm3 : ‖∑ d ∈ T, (((w N d - 1 : ℝ) : ℂ) * a d)‖ < ε / 3 := by
      calc ‖∑ d ∈ T, (((w N d - 1 : ℝ) : ℂ) * a d)‖
          ≤ ∑ d ∈ T, ‖(((w N d - 1 : ℝ) : ℂ) * a d)‖ := norm_sum_le _ _
        _ ≤ ∑ d ∈ T, C * r ^ d.natAbs := Finset.sum_le_sum fun d _ ↦ by
            have hw0 : 0 ≤ w N d := by dsimp [w]; positivity
            have hw1 : w N d ≤ 1 := by
              dsimp [w]; rw [div_le_one (by positivity)]
              exact_mod_cast (by omega : N + 1 - d.natAbs ≤ N + 1)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact (mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) (ha_bound d)
              (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        _ < ε / 3 := hsum_T
    have hsplit : ∑ d ∈ Finset.Icc (-(N : ℤ)) N, (w N d : ℂ) * a d - uC =
        (∑ d ∈ Finset.Icc (-(N : ℤ)) N, a d - uC) +
        (∑ d ∈ Finset.Icc (-(M : ℤ)) M, (((w N d - 1 : ℝ) : ℂ) * a d)) +
        (∑ d ∈ T, (((w N d - 1 : ℝ) : ℂ) * a d)) := by
      have hpart := Finset.sum_sdiff hsub_M (f := fun d ↦ (((w N d - 1 : ℝ) : ℂ) * a d))
      have hpart2 : ∑ d ∈ Finset.Icc (-(N : ℤ)) N, (((w N d - 1 : ℝ) : ℂ) * a d) =
          ∑ d ∈ Finset.Icc (-(N : ℤ)) N, (w N d : ℂ) * a d -
            ∑ d ∈ Finset.Icc (-(N : ℤ)) N, a d := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun d _ ↦ by push_cast; ring
      change (∑ d ∈ T, _) + (∑ d ∈ Finset.Icc (-(M : ℤ)) M, _) = _ at hpart
      linear_combination -hpart - hpart2
    rw [Complex.dist_eq, hsplit]
    have htri1 := norm_add_le ((∑ d ∈ Finset.Icc (-(N : ℤ)) N, a d - uC) +
      (∑ d ∈ Finset.Icc (-(M : ℤ)) M, (((w N d - 1 : ℝ) : ℂ) * a d)))
      (∑ d ∈ T, (((w N d - 1 : ℝ) : ℂ) * a d))
    have htri2 := norm_add_le (∑ d ∈ Finset.Icc (-(N : ℤ)) N, a d - uC)
      (∑ d ∈ Finset.Icc (-(M : ℤ)) M, (((w N d - 1 : ℝ) : ℂ) * a d))
    linarith
  exact ge_of_tendsto' (by
      simpa only [Function.comp_def, Complex.ofReal_re] using
        Complex.continuous_re.continuousAt.tendsto.comp hK_tendsto)
    fun N ↦ integral_nonneg fun x ↦ by dsimp [K]; positivity

private lemma exists_smooth_density_of_fourier_exp_decay (μ : ProbabilityMeasure UnitAddCircle)
    {r C : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hdecay : ∀ d : ℤ, ‖∫ x, fourier d x ∂(μ : Measure UnitAddCircle)‖ ≤ C * r ^ d.natAbs) :
    ∃ u : UnitAddCircle → ℝ, ContMDiff 𝓘(ℝ) 𝓘(ℝ) (∞ : ℕ∞ω) u ∧ (∀ x, 0 ≤ u x) ∧
      (μ : Measure UnitAddCircle) =
        AddCircle.haarAddCircle.withDensity (fun x ↦ ENNReal.ofReal (u x)) := by
  let c : ℤ → ℂ := fun k ↦ ∫ x, fourier k x ∂(μ : Measure UnitAddCircle)
  let uC : UnitAddCircle → ℂ := fun x ↦ ∑' k : ℤ, fourier k x * c (-k)
  let u : UnitAddCircle → ℝ := fun x ↦ (uC x).re
  have hsum_pow : ∀ p : ℕ, Summable (fun k : ℤ ↦ (k.natAbs : ℝ) ^ p * r ^ k.natAbs) := fun p ↦ by
    have hs := summable_pow_mul_geometric_of_norm_lt_one p
      ((Real.norm_of_nonneg hr.1.le).trans_lt hr.2)
    exact summable_int_iff_summable_nat_and_neg.mpr
      ⟨by simpa using hs, by simpa [Int.natAbs_neg] using hs⟩
  have hs0 : Summable (fun k : ℤ ↦ C * r ^ k.natAbs) := by simpa using (hsum_pow 0).mul_left C
  have hc_bound : ∀ k : ℤ, ‖c (-k)‖ ≤ C * r ^ k.natAbs := fun k ↦ by
    have h := hdecay (-k); rwa [Int.natAbs_neg] at h
  have hc_summ : Summable (fun k : ℤ ↦ ‖c (-k)‖) :=
    hs0.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hc_bound
  have hc_neg : ∀ k : ℤ, starRingEnd ℂ (c (-k)) = c k := fun k ↦ by
    dsimp [c]; rw [← integral_conj]; exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp)
  have huC_im : ∀ x : UnitAddCircle, (uC x).im = 0 := fun x ↦ by
    rw [← Complex.conj_eq_iff_im]
    calc starRingEnd ℂ (uC x)
        = ∑' k : ℤ, starRingEnd ℂ (fourier k x * c (-k)) := Complex.conjCLE.map_tsum
      _ = ∑' k : ℤ, fourier (-k) x * c k :=
          tsum_congr fun k ↦ by rw [map_mul, ← fourier_neg, hc_neg]
      _ = uC x := by
          simpa [uC] using Equiv.tsum_eq (Equiv.neg ℤ) (fun k : ℤ ↦ fourier k x * c (-k))
  have huC_eq : ∀ x : UnitAddCircle, ((u x : ℝ) : ℂ) = uC x := fun x ↦
    Complex.ext rfl (huC_im x).symm
  have hu_cmd : ContMDiff 𝓘(ℝ) 𝓘(ℝ) (∞ : ℕ∞ω) u := fourierSeries_contMDiff hc_bound hsum_pow
  have hu_nn : ∀ x₀ : UnitAddCircle, 0 ≤ u x₀ :=
    fun x₀ ↦ fourierSeries_nonneg_of_fejer μ hs0 hc_bound x₀
  let ν : Measure UnitAddCircle :=
    AddCircle.haarAddCircle.withDensity (fun x ↦ ENNReal.ofReal (u x))
  have hu_cont : Continuous u := hu_cmd.continuous
  have hν_fourier : ∀ d : ℤ, ∫ x, (fourier d x : ℂ) ∂ν = c d := fun d ↦ by
    have hm : Measurable (fun x ↦ ENNReal.ofReal (u x)) :=
      (ENNReal.continuous_ofReal.comp hu_cont).measurable
    have hlt : ∀ᵐ x ∂(AddCircle.haarAddCircle : Measure UnitAddCircle),
        ENNReal.ofReal (u x) < ⊤ := Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    change ∫ x, (fourier d x : ℂ)
      ∂(AddCircle.haarAddCircle.withDensity (fun x ↦ ENNReal.ofReal (u x))) = c d
    rw [integral_withDensity_eq_integral_toReal_smul hm hlt]
    have heq : ∫ x, (ENNReal.ofReal (u x)).toReal • (fourier d x : ℂ) ∂AddCircle.haarAddCircle =
        ∫ x, (fourier (-(-d)) x : ℂ) • uC x ∂AddCircle.haarAddCircle :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal (hu_nn x), Complex.real_smul, huC_eq x, neg_neg,
          smul_eq_mul, mul_comm])
    rw [heq]; change fourierCoeff uC (-d) = c d
    rw [show uC = (fun x ↦ ∑' k : ℤ, fourier k x • c (-k)) from by ext x; simp [uC, smul_eq_mul],
      fourierCoeff_tsum_fourier_smul (E := ℂ) (c := fun k ↦ c (-k)) hc_summ]
    dsimp only; rw [neg_neg]
  have hν_univ : ν Set.univ = 1 := by
    change (AddCircle.haarAddCircle.withDensity (fun x ↦ ENNReal.ofReal (u x))) Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (hu_cont.integrable_of_hasCompactSupport (.of_compactSpace _)) (Eventually.of_forall hu_nn)]
    have h1C : ((∫ x, u x ∂AddCircle.haarAddCircle : ℝ) : ℂ) = 1 := by
      rw [← integral_complex_ofReal]
      have hint : ∫ x, ((u x : ℝ) : ℂ) ∂AddCircle.haarAddCircle = c 0 := by
        rw [show (fun x : UnitAddCircle ↦ ((u x : ℝ) : ℂ)) =
            fun x ↦ (fourier (-(0 : ℤ)) x : ℂ) • uC x from by ext x; simp [huC_eq x]]
        change fourierCoeff uC (0 : ℤ) = c (-(0 : ℤ))
        rw [show uC = (fun x ↦ ∑' k : ℤ, fourier k x • c (-k)) from by
            ext x; simp [uC, smul_eq_mul],
          fourierCoeff_tsum_fourier_smul (E := ℂ) (c := fun k ↦ c (-k)) hc_summ]
      rw [hint]; simp [c]
    have h1R : ∫ x, u x ∂AddCircle.haarAddCircle = 1 :=
      Complex.ofReal_injective (by simpa using h1C)
    rw [h1R, ENNReal.ofReal_one]
  have : IsProbabilityMeasure ν := ⟨hν_univ⟩
  let νP : ProbabilityMeasure UnitAddCircle := ν.toProbabilityMeasure
  have hμ_eq_νP : μ = νP :=
    MeasureTheory.ProbabilityMeasure.ext_of_forall_integral_fourier_eq fun d ↦ by
      rw [MeasureTheory.Measure.coe_toProbabilityMeasure, hν_fourier d]
  exact ⟨u, hu_cmd, hu_nn,
    (congrArg (fun ρ : ProbabilityMeasure UnitAddCircle ↦ (ρ : Measure UnitAddCircle))
      hμ_eq_νP).trans (Measure.coe_toProbabilityMeasure _)⟩

/-- For $f_n$ the sequence of sums of distinct positive factorials (OEIS A059590), the empirical
distributions of $e^{-1} f_n \bmod 1$ converge weakly to a non-uniform smooth probability measure
$\mu$ on `UnitAddCircle` whose Fourier moments are given explicitly by the convergent infinite
products $\hat{\mu}(d) = \prod_{i=1}^\infty \frac{1 + e(d \cdot i! / e)}{2}$ and decay
exponentially ($|\hat{\mu}(d)| \le C r^{|d|}$ for some $r \in (0, 1)$ and $C > 0$). -/
theorem tendsto_empiricalCircleMeasure_factorialSum_inv_exp :
    ∃ μ : ProbabilityMeasure UnitAddCircle,
      Tendsto (empiricalCircleMeasure (fun n ↦ Real.exp (-1) * (factorialSum n : ℝ)))
        atTop (𝓝 μ) ∧
      μ ≠ AddCircle.haarAddCircle.toProbabilityMeasure ∧
      (∀ d : ℤ, Tendsto
        (fun k ↦ ∏ i ∈ Finset.range k, ((1 + fourier 1
          (((d : ℝ) * (Real.exp (-1) * ((i + 1).factorial : ℝ)) : ℝ) : UnitAddCircle)) / 2))
        atTop (𝓝 (∫ x, fourier d x ∂(μ : Measure UnitAddCircle)))) ∧
      (∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∀ d : ℤ,
        ‖∫ x, fourier d x ∂(μ : Measure UnitAddCircle)‖ ≤ C * r ^ d.natAbs) ∧
      (∃ u : UnitAddCircle → ℝ, ContMDiff 𝓘(ℝ) 𝓘(ℝ) (∞ : ℕ∞ω) u ∧ (∀ x, 0 ≤ u x) ∧
        (μ : Measure UnitAddCircle) =
          AddCircle.haarAddCircle.withDensity (fun x ↦ ENNReal.ofReal (u x))) := by
  have hP_conv := tendsto_prod_invExpFactor
  have hweyl_eq : ∀ (d : ℤ) (k : ℕ),
      weylSum (fun j ↦ ((d : ℝ) * Real.exp (-1)) *
        (replacementSeq (fun i ↦ 2 ^ i) (fun k ↦ ((k + 1).factorial : ℤ)) j : ℝ)) (2 ^ k) =
      ∏ i ∈ Finset.range k, invExpFactor d i := fun d k ↦ by
    rw [weylSum_two_pow_replacementSeq]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [invExpFactor, halfOnePlusFourier, Int.cast_natCast, mul_assoc]
  have hfourier_conv : ∀ d : ℤ, ∃ c : ℂ,
      Tendsto (fun n ↦ ∫ x, fourier d x ∂(empiricalCircleMeasure
        (fun j ↦ Real.exp (-1) * (factorialSum j : ℝ)) n : Measure UnitAddCircle))
        atTop (𝓝 c) := fun d ↦ by
    obtain ⟨L, hL⟩ := hP_conv d; refine ⟨L, ?_⟩
    have hdist_top : Tendsto (fun k : ℕ ↦ |(d : ℝ)| * (1 / ((k : ℝ) + 2))) atTop (𝓝 0) := by
      have hadd := tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
      simpa [one_div] using (tendsto_inv_atTop_zero.comp hadd).const_mul |(d : ℝ)|
    have hdist_lim : Tendsto
        (fun k ↦ Real.distInt (((d : ℝ) * Real.exp (-1)) * (((k + 1).factorial : ℤ) : ℝ)))
        atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ Real.distInt_nonneg _) (fun k ↦ by
        rw [Int.cast_natCast, mul_assoc]
        exact le_trans (distInt_zsmul_le d _)
          (mul_le_mul_of_nonneg_left (distInt_factorial_inv_exp k).2 (abs_nonneg _))) hdist_top
    have hweyl := tendsto_weylSum_of_tendsto_two_pow (b := fun k ↦ ((k + 1).factorial : ℤ))
      (β := (d : ℝ) * Real.exp (-1)) (L := L) (hL.congr fun k ↦ (hweyl_eq d k).symm) hdist_lim
    refine hweyl.congr' ?_; filter_upwards [eventually_ne_atTop 0] with n hn
    rw [integral_fourier_empiricalCircleMeasure _ d hn]
    congr 1; ext j; rw [factorialSum_def, realCast_replacementSeqNat]; ring
  obtain ⟨μ, hμ_lim, hμ_fourier⟩ :=
    tendsto_probabilityMeasure_of_forall_fourier_tendsto _ hfourier_conv
  have h2pow_mono : StrictMono (fun k : ℕ ↦ 2 ^ k) :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k)
  have hμ_int_eq : ∀ d : ℤ,
      ∫ x, fourier d x ∂(μ : Measure UnitAddCircle) = (hP_conv d).choose := fun d ↦ by
    obtain ⟨c, hc⟩ := hfourier_conv d
    have hsub1 := hc.comp h2pow_mono.tendsto_atTop
    have hsub2 : Tendsto (fun k ↦ ∫ x, fourier d x ∂(empiricalCircleMeasure
        (fun j ↦ Real.exp (-1) * (factorialSum j : ℝ)) (2 ^ k) : Measure UnitAddCircle))
        atTop (𝓝 (hP_conv d).choose) := (hP_conv d).choose_spec.congr fun k ↦ by
      rw [integral_fourier_empiricalCircleMeasure _ d (pow_ne_zero k (by omega))]
      have hfun_eq : (fun j ↦ (d : ℝ) * (Real.exp (-1) * (factorialSum j : ℝ))) =
          (fun j ↦ ((d : ℝ) * Real.exp (-1)) *
            (replacementSeq (fun i ↦ 2 ^ i) (fun k ↦ ((k + 1).factorial : ℤ)) j : ℝ)) := by
        ext j; rw [factorialSum_def, realCast_replacementSeqNat]; ring
      rw [hfun_eq]; exact (hweyl_eq d k).symm
    rw [tendsto_nhds_unique hsub1 hsub2] at hc; exact tendsto_nhds_unique (hμ_fourier d) hc
  have hdecay : ∀ d : ℤ, ‖∫ x, fourier d x ∂(μ : Measure UnitAddCircle)‖ ≤
      (4 / 3 : ℝ) ^ 10 * (3 / 4 : ℝ) ^ d.natAbs := fun d ↦ by
    rw [hμ_int_eq d]; exact norm_invExpProd_limit_le (hP_conv d).choose_spec
  refine ⟨μ, hμ_lim, ?_, fun d ↦ ?_,
      ⟨3 / 4, ⟨by norm_num, by norm_num⟩, (4 / 3 : ℝ) ^ 10, by positivity, hdecay⟩,
      exists_smooth_density_of_fourier_exp_decay μ ⟨by norm_num, by norm_num⟩ hdecay⟩
  · intro hhaar
    have hhaar_zero : ∫ x, fourier 1 x ∂(μ : Measure UnitAddCircle) = 0 := by
      rw [hhaar, MeasureTheory.Measure.coe_toProbabilityMeasure]
      simpa [fourierCoeff, fourier_zero, Pi.single_apply] using
        congrFun (fourierCoeff_fourier (T := (1 : ℝ)) 1) 0
    have hpos := prod_halfOnePlusFourier_pos_of_distInt_bound (hP_conv 1).choose_spec
      (fun i ↦ by
        rw [norm_pos_iff]; intro hzero; rw [halfOnePlusFourier] at hzero
        simp only [Int.cast_one, one_mul] at hzero
        obtain ⟨N, s, heq, hs_low, hs_up⟩ := exp_neg_one_factorial_decomp i
        have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_low
        have hs_lt_half : s < 1 / 2 := by
          rcases i with _ | i
          · have h2e : (2 : ℝ) < Real.exp 1 := by
              linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
            have heinv : Real.exp (-1) < 1 / 2 := by
              rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
            have heq0 : Real.exp (-1) = (N : ℝ) + s := by simpa using heq
            have : (-1 : ℤ) < N :=
              by exact_mod_cast (by linarith [Real.exp_pos (-1)] : (-1 : ℝ) < (N : ℝ))
            have : N < 1 := by exact_mod_cast (by linarith : (N : ℝ) < 1)
            have hN_eq : N = 0 := by omega
            rw [hN_eq] at heq0; push_cast at heq0; linarith
          · have hi3 : (2 : ℝ) < ((i + 1 : ℕ) : ℝ) + 2 := by exact_mod_cast (by omega : 2 < i + 3)
            exact hs_up.trans_lt ((one_div_lt_one_div (by positivity) (by norm_num)).mpr hi3)
        have hfour_neg1 :
            fourier 1 ((Real.exp (-1) * ((i + 1).factorial : ℝ) : ℝ) : UnitAddCircle) = -1 := by
          linear_combination 2 * hzero
        refine not_fourier_one_eq_neg_one_of_sub (r := (-1 : ℝ) ^ i * s) (M := N)
          (by linarith) (Or.inr ?_) hfour_neg1
        have habs : |(-1 : ℝ) ^ i * s| = s := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hs_pos]
        exact ⟨by linarith [(abs_lt.mp (by rw [habs]; exact hs_lt_half)).1],
          by linarith [(abs_lt.mp (by rw [habs]; exact hs_lt_half)).2],
          mul_ne_zero (pow_ne_zero _ (by norm_num)) hs_pos.ne'⟩)
      (K₀ := 4) (fun i _ ↦ by
        simp only [Int.cast_one, one_mul]
        exact le_trans (distInt_factorial_inv_exp i).2
          (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (i : ℝ) + 1) (by linarith))) le_rfl
    rw [← hμ_int_eq 1, hhaar_zero, norm_zero] at hpos; exact lt_irrefl 0 hpos
  · rw [hμ_int_eq d]; exact (hP_conv d).choose_spec

private lemma expFactor_norm_pos (i : ℕ) :
    0 < ‖halfOnePlusFourier (Real.exp 1 * ((i + 1).factorial : ℝ))‖ := by
  rw [norm_pos_iff]; intro hzero; rw [halfOnePlusFourier] at hzero
  obtain ⟨M, r, heq, hr_low, hr_up⟩ := exp_one_factorial_decomp i
  have hr_gt0 : 0 < r := lt_of_lt_of_le (by positivity) hr_low
  have hfour_neg1 :
      fourier 1 ((Real.exp 1 * ((i + 1).factorial : ℝ) : ℝ) : UnitAddCircle) = -1 := by
    linear_combination 2 * hzero
  refine not_fourier_one_eq_neg_one_of_sub (r := r) (M := M) (by linarith) ?_ hfour_neg1
  rcases i with _ | _ | i
  · have heq0 : Real.exp 1 = (M : ℝ) + r := by simpa using heq
    have : (1 : ℤ) < M := by exact_mod_cast (by linarith [Real.exp_one_gt_d9] : (1 : ℝ) < M)
    have : M < 3 := by exact_mod_cast (by linarith [Real.exp_one_lt_d9] : (M : ℝ) < 3)
    have hM_eq : M = 2 := by omega
    rw [hM_eq] at heq0; push_cast at heq0
    exact Or.inl ⟨by linarith [Real.exp_one_gt_d9], by linarith [Real.exp_one_lt_d9]⟩
  · have heq1 : 2 * Real.exp 1 = (M : ℝ) + r := by simpa [Nat.factorial] using heq
    have : (4 : ℤ) < M := by exact_mod_cast (by linarith [Real.exp_one_gt_d9] : (4 : ℝ) < M)
    have : M < 6 := by exact_mod_cast (by linarith [Real.exp_one_lt_d9] : (M : ℝ) < 6)
    have hM_eq : M = 5 := by omega
    rw [hM_eq] at heq1; push_cast at heq1
    exact Or.inr ⟨by linarith, by linarith [Real.exp_one_lt_d9], hr_gt0.ne'⟩
  · have hi3 : (2 : ℝ) < ((i + 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : 2 < i + 3)
    have hr_lt_half : r < 1 / 2 :=
      hr_up.trans_lt ((one_div_lt_one_div (by positivity) (by norm_num)).mpr hi3)
    exact Or.inr ⟨by linarith, by linarith, hr_gt0.ne'⟩

private lemma expProd_step_im_ge {u : ℂ} (hu_norm : ‖u‖ = 1) {K k : ℕ} (hK : 4 ≤ K) (hk : K ≤ k)
    {c : ℂ} (hc_ne0 : 0 < ‖c‖)
    (hw_re : ‖c‖ / 2 ≤ (u * ∏ i ∈ Finset.range k,
      halfOnePlusFourier (Real.exp 1 * ((i + 1).factorial : ℝ))).re) :
    (‖c‖ / ((k : ℝ) + 2)) - (2 * Real.pi ^ 2) / (((k : ℝ) + 1) ^ 2) ≤
      (u * ∏ i ∈ Finset.range (k + 1),
        halfOnePlusFourier (Real.exp 1 * ((i + 1).factorial : ℝ))).im -
      (u * ∏ i ∈ Finset.range k,
        halfOnePlusFourier (Real.exp 1 * ((i + 1).factorial : ℝ))).im := by
  let y : ℕ → ℝ := fun i ↦ Real.exp 1 * ((i + 1).factorial : ℝ)
  let z : ℕ → ℂ := fun i ↦ halfOnePlusFourier (y i)
  let wk : ℂ := u * ∏ i ∈ Finset.range k, z i; let wk1 : ℂ := u * ∏ i ∈ Finset.range (k + 1), z i
  obtain ⟨M, r, heq, hr_low, hr_up⟩ := exp_one_factorial_decomp k
  have hfour := fourier_one_eq_exp_of_add_int (show y k = r + (M : ℝ) by dsimp [y]; linarith)
  have hw_succ : wk1 = z k * wk := by dsimp [wk1, wk]; rw [Finset.prod_range_succ]; ring
  have hz_re : (z k).re = (1 + Real.cos (2 * Real.pi * r)) / 2 := by
    dsimp [z]; rw [halfOnePlusFourier, hfour]; simp [Complex.exp_re]
  have hz_im : (z k).im = Real.sin (2 * Real.pi * r) / 2 := by
    dsimp [z]; rw [halfOnePlusFourier, hfour]; simp [Complex.exp_im]
  have him_eq : wk1.im - wk.im =
      ((Real.cos (2 * Real.pi * r) - 1) / 2) * wk.im +
        (Real.sin (2 * Real.pi * r) / 2) * wk.re := by
    rw [hw_succ, Complex.mul_im, hz_re, hz_im]; ring
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr_low
  have hθ_le : 2 * Real.pi * r ≤ Real.pi / 2 := by
    have h1 : (5 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : 5 ≤ k + 1)
    have h2 : r ≤ 1 / 4 := le_trans hr_up (one_div_le_one_div_of_le (by norm_num) (by linarith))
    nlinarith [Real.pi_pos]
  have hsin_ge : Real.sin (2 * Real.pi * r) / 2 ≥ 2 / ((k : ℝ) + 2) := by
    have hj := Real.mul_le_sin (by positivity) hθ_le
    have h2pi : (2 / Real.pi) * (2 * Real.pi * r) = 4 * r := by field_simp [Real.pi_pos.ne']; ring
    have h4r := mul_le_mul_of_nonneg_left hr_low (by norm_num : (0 : ℝ) ≤ 4)
    rw [h2pi] at hj
    linarith [show (4 : ℝ) * (1 / ((k : ℝ) + 2)) = 2 * (2 / ((k : ℝ) + 2)) by ring]
  have hterm2 : ‖c‖ / ((k : ℝ) + 2) ≤ (Real.sin (2 * Real.pi * r) / 2) * wk.re := by
    have hsin_nn : 0 ≤ Real.sin (2 * Real.pi * r) / 2 := by
      linarith [show (0 : ℝ) ≤ 2 / ((k : ℝ) + 2) by positivity]
    linarith [mul_le_mul hsin_ge hw_re (by positivity) hsin_nn,
      show 2 / ((k : ℝ) + 2) * (‖c‖ / 2) = ‖c‖ / ((k : ℝ) + 2) by ring]
  have hcos_abs : |(Real.cos (2 * Real.pi * r) - 1) / 2| ≤
      (2 * Real.pi ^ 2) / (((k : ℝ) + 1) ^ 2) := by
    rw [real_cos_two_pi_mul_eq r,
      show (1 - 2 * Real.sin (Real.pi * r) ^ 2 - 1) / 2 = -(Real.sin (Real.pi * r) ^ 2) by ring,
      abs_neg, abs_of_nonneg (sq_nonneg _)]
    have hsq : Real.sin (Real.pi * r) ^ 2 ≤ (Real.pi * r) ^ 2 := by
      rw [← sq_abs, ← sq_abs (Real.pi * r)]
      exact sq_le_sq.mpr (by simpa [abs_abs] using Real.abs_sin_le_abs (x := Real.pi * r))
    have hpi_r : Real.pi * r ≤ Real.pi / ((k : ℝ) + 1) := by
      rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left hr_up Real.pi_pos.le
    have hr_sq : (Real.pi * r) ^ 2 ≤ Real.pi ^ 2 / (((k : ℝ) + 1) ^ 2) := by
      simpa [div_pow] using pow_le_pow_left₀ (by positivity) hpi_r 2
    exact (hsq.trans hr_sq).trans (div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos])
      (by positivity))
  have hw_norm : ‖wk‖ ≤ 1 := by
    dsimp [wk]; rw [norm_mul, hu_norm, one_mul]
    exact norm_prod_le_one _ _ fun i _ ↦ norm_halfOnePlusFourier_le_one _
  have hterm1 : -((2 * Real.pi ^ 2) / (((k : ℝ) + 1) ^ 2)) ≤
      ((Real.cos (2 * Real.pi * r) - 1) / 2) * wk.im := by
    have habs : |((Real.cos (2 * Real.pi * r) - 1) / 2) * wk.im| ≤
        (2 * Real.pi ^ 2) / (((k : ℝ) + 1) ^ 2) := by
      rw [abs_mul]
      exact (mul_le_mul hcos_abs (le_trans (Complex.abs_im_le_norm wk) hw_norm)
        (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    exact (abs_le.mp habs).1
  change _ ≤ wk1.im - wk.im; linarith [him_eq, hterm1, hterm2]

private lemma not_summable_inv_nat_add (m : ℕ) :
    ¬ Summable (fun j : ℕ ↦ (1 : ℝ) / (((m + j : ℕ) : ℝ) + 2)) := fun hs ↦ by
  have hs' : Summable (fun j : ℕ ↦ ((j + (m + 2) : ℕ) : ℝ)⁻¹) :=
    hs.congr fun j ↦ by rw [one_div]; congr 1; push_cast; ring
  exact Real.not_summable_one_div_natCast
    (by simpa [one_div] using (summable_nat_add_iff (m + 2)).mp hs')

/-- For $f_n$ the sequence of sums of distinct positive factorials (OEIS A059590), the empirical
distributions of $e f_n \bmod 1$ do not converge weakly to any probability measure on
`UnitAddCircle`. -/
theorem not_tendsto_empiricalCircleMeasure_factorialSum_exp :
    ¬ ∃ μ : ProbabilityMeasure UnitAddCircle,
      Tendsto (empiricalCircleMeasure (fun n ↦ Real.exp 1 * (factorialSum n : ℝ)))
        atTop (𝓝 μ) := by
  rintro ⟨μ, hμ⟩
  have hf1 :=
    (MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_fourier_tendsto.1 hμ) 1
  let y : ℕ → ℝ := fun i ↦ Real.exp 1 * ((i + 1).factorial : ℝ)
  let P : ℕ → ℂ := fun k ↦ ∏ i ∈ Finset.range k, halfOnePlusFourier (y i)
  set c : ℂ := ∫ x, fourier 1 x ∂(μ : Measure UnitAddCircle)
  have h2pow_mono : StrictMono (fun k : ℕ ↦ 2 ^ k) :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k)
  have hP_lim : Tendsto P atTop (𝓝 c) := by
    refine (hf1.comp h2pow_mono.tendsto_atTop).congr fun k ↦ ?_
    rw [Function.comp_apply, integral_fourier_empiricalCircleMeasure _ 1 (pow_ne_zero k (by omega))]
    have hfun_eq : (fun j ↦ ((1 : ℤ) : ℝ) * (Real.exp 1 * (factorialSum j : ℝ))) =
        (fun j ↦ Real.exp 1 * (replacementSeq (fun i ↦ 2 ^ i)
          (fun i ↦ ((i + 1).factorial : ℤ)) j : ℝ)) := by
      ext j; rw [Int.cast_one, one_mul, factorialSum_def, realCast_replacementSeqNat]
    rw [hfun_eq, weylSum_two_pow_replacementSeq]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [y, halfOnePlusFourier]
  have hc_ne0 : 0 < ‖c‖ := prod_halfOnePlusFourier_pos_of_distInt_bound hP_lim expFactor_norm_pos
    (K₀ := 4) (fun i _ ↦ by
      obtain ⟨M, r, heq, hr_low, hr_up⟩ := exp_one_factorial_decomp i
      rw [show y i = r + (M : ℝ) by dsimp [y]; linarith, Real.distInt_add_intCast]
      exact le_trans (Real.distInt_le_abs_sub_int r 0)
        (by simpa [abs_of_pos (lt_of_lt_of_le (by positivity) hr_low)] using hr_up)) le_rfl
  let u : ℂ := star c / (‖c‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_div, Complex.norm_real, RCLike.norm_conj,
      Real.norm_of_nonneg (norm_nonneg c), div_self hc_ne0.ne']
  let w : ℕ → ℂ := fun k ↦ u * P k
  have hw_lim : Tendsto w atTop (𝓝 ((‖c‖ : ℝ) : ℂ)) := by
    have huc : u * c = ((‖c‖ : ℝ) : ℂ) := by
      dsimp [u]; rw [div_mul_eq_mul_div, Complex.conj_mul']
      field_simp [Complex.ofReal_ne_zero.mpr hc_ne0.ne']
    rw [← huc]; exact hP_lim.const_mul u
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hw_lim (‖c‖ / 4) (by positivity)
  let K : ℕ := max K₁ 4
  have hw_re : ∀ k, K ≤ k → ‖c‖ / 2 ≤ (w k).re := fun k hk ↦ by
    have h1 := hK₁ k (le_trans (le_max_left K₁ 4) hk); rw [Complex.dist_eq] at h1
    have h2 : |(w k - ((‖c‖ : ℝ) : ℂ)).re| ≤ ‖w k - ((‖c‖ : ℝ) : ℂ)‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re, Complex.ofReal_re] at h2; linarith [(abs_le.mp (h2.trans h1.le)).1]
  have hw_im : ∀ k, K ≤ k → |(w k).im| ≤ ‖c‖ / 4 := fun k hk ↦ by
    have h1 := hK₁ k (le_trans (le_max_left K₁ 4) hk); rw [Complex.dist_eq] at h1
    have h2 : |(w k - ((‖c‖ : ℝ) : ℂ)).im| ≤ ‖w k - ((‖c‖ : ℝ) : ℂ)‖ := Complex.abs_im_le_norm _
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h2; exact h2.trans h1.le
  have hsumm2 := summable_inv_nat_add_sq (2 * Real.pi ^ 2) (K + 1)
  let B₂ : ℝ := ∑' j : ℕ, (2 * Real.pi ^ 2) / ((((K + j : ℕ) : ℝ) + 1) ^ 2)
  have hharm_bdd : ∀ M : ℕ, ‖c‖ * ∑ j ∈ Finset.range M, (1 : ℝ) / (((K + j : ℕ) : ℝ) + 2) ≤
      ‖c‖ / 2 + B₂ := fun M ↦ by
    have htele : ∑ j ∈ Finset.range M,
        ((‖c‖ / (((K + j : ℕ) : ℝ) + 2)) - (2 * Real.pi ^ 2) / ((((K + j : ℕ) : ℝ) + 1) ^ 2)) ≤
        (w (K + M)).im - (w K).im := by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, show K + (M + 1) = (K + M) + 1 by omega]
        linarith [expProd_step_im_ge hu_norm (le_max_right K₁ 4) (by omega) hc_ne0
          (hw_re (K + M) (by omega))]
    rw [Finset.sum_sub_distrib] at htele
    have hsum2_le : ∑ j ∈ Finset.range M,
        (2 * Real.pi ^ 2) / ((((K + j : ℕ) : ℝ) + 1) ^ 2) ≤ B₂ := by
      have h1 := hsumm2.sum_le_tsum (Finset.range M) (fun _ _ ↦ by positivity)
      rw [Finset.sum_congr rfl fun j _ ↦ show (2 * Real.pi ^ 2) / ((((K + j : ℕ) : ℝ) + 1) ^ 2) =
          (2 * Real.pi ^ 2) / (((j : ℝ) + ((K + 1 : ℕ) : ℝ)) ^ 2) by push_cast; ring,
        show B₂ = ∑' j : ℕ, (2 * Real.pi ^ 2) / (((j : ℝ) + ((K + 1 : ℕ) : ℝ)) ^ 2) from
          tsum_congr fun j ↦ by push_cast; ring]
      exact h1
    have hw_diff : (w (K + M)).im - (w K).im ≤ ‖c‖ / 2 := by
      linarith [(abs_le.mp (hw_im (K + M) (by omega))).2, (abs_le.mp (hw_im K le_rfl)).1]
    have hmul_eq : ∑ j ∈ Finset.range M, ‖c‖ / (((K + j : ℕ) : ℝ) + 2) =
        ‖c‖ * ∑ j ∈ Finset.range M, (1 : ℝ) / (((K + j : ℕ) : ℝ) + 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by rw [div_eq_mul_one_div]
    rw [hmul_eq] at htele; linarith
  exact not_summable_inv_nat_add K (summable_of_sum_range_le (fun _ ↦ by positivity) fun M ↦ by
    rw [le_div_iff₀ hc_ne0, mul_comm]; exact hharm_bdd M)

end Papers.arxiv_2206_00750
