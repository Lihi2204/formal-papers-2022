module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Walter Van Assche, Thomas Wolfs, "Multiple orthogonal polynomials associated with the exponential
integral", arXiv:2211.04858, https://arxiv.org/abs/2211.04858 (Stud. Appl. Math. 151 (2023),
no. 2, 411-449, DOI: 10.1111/sapm.12608). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2211_04858.AsymptoticZeroDist
public import Papers.arxiv_2211_04858.AsymptoticZeroDistEndpoint
public import Papers.arxiv_2211_04858.EmpiricalZeroMeasure
public import Papers.arxiv_2211_04858.TypeI
public import Papers.arxiv_2211_04858.TypeIBZeroAsymptotics

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Papers.arxiv_2211_04858.AsymptoticZeroDistCube
import Papers.arxiv_2211_04858.HypergeometricSeries
import Papers.arxiv_2211_04858.TypeIHypergeometric

/-!
# Complex-Root Bounds and Weak-Limit Refutation for Type I `B_{n₁, n₂}` (Section 3.4.2)

Formalizes complex-root localization bounds and the unconditional complex-measure weak-convergence
refutation for the scaled type I polynomials `B_{n₁, n₂}(-(n₁ + n₂) x)` in Section 3.4.2
(*Asymptotic zero distribution and largest zero*, line 756) of Van Assche and Wolfs,
*"Multiple orthogonal polynomials associated with the exponential integral"* (`arXiv:2211.04858`),
proved under standard Lean axioms:

1. **Explicit complex root bounds**: proves that every complex zero `z` of
   `B_{n₁, n₂}(-(n₁ + n₂) x)` satisfies `‖z‖ ≤ 16 * (n₁ + n₂)` once
   `2 * (|α| + |ν| + 1) ≤ n₁ + n₂` (valid even when `ν < -1`), and under the standing Nikishin
   parameter `-1 < ν` satisfies the sharp uniform bound
   `‖z‖ ≤ (4 * (n₂ - 1) + 2 * ν + 2) / (n₁ + n₂)`.
2. **Complex-root empirical measure and unconditional statement-discrepancy refutation**: defines
   `complexRootsEmpiricalMeasure`, `complexRootsEmpiricalProbMeasure`, and the pushforward
   `azdProbMeasureℂ` on `ℂ`, refutes weak convergence of `complexRootsEmpiricalProbMeasure` to
   `azdProbMeasureℂ` unconditionally for all `0 < q₂ ≤ 1 / 2` under `-1 < α`, `-1 < ν`,
   `-1 < α + ν`, `ν ∉ ℤ`, and exhibits a concrete existential counterexample sequence at
   `(q₁, q₂) = (1 / 2, 1 / 2)`.

## Main declarations

* `norm_le_sixteen_mul_N_of_mem_roots_scaledTypeIBPoly`,
  `norm_le_of_mem_complex_roots_scaledTypeIBPoly`.
* `complexRootsEmpiricalMeasure`, `complexRootsEmpiricalMeasure_def`,
  `isProbabilityMeasure_complexRootsEmpiricalMeasure`, `complexRootsEmpiricalProbMeasure`,
  `coe_complexRootsEmpiricalProbMeasure`, `azdProbMeasureℂ`, `azdProbMeasureℂ_def`,
  `not_tendsto_complexRootsEmpiricalProbMeasure_typeIB_of_pos`,
  `exists_counterexample_complex_typeIB_not_tendsto_azdMeasure_half`.

## Source correspondence

* `MOP_ExpInt_Rev.tex` (`arXiv:2211.04858`):
  - Section 3.4.2, type I `B_{n₁, n₂}(-n x)` remark (line 756): see Formalization notes below.

## Formalization notes

* Statement discrepancy at Section 3.4.2 (line 756): the remark asserts that the asymptotic zero
  distribution `ν` of `B_{n₁, n₂}(-n x)` coincides with `μ`. This fails unconditionally under the
  paper's standing hypotheses `-1 < α`, `-1 < ν`, `-1 < α + ν`, `ν ∉ ℤ` for every
  `0 < q₂ ≤ 1 / 2` with `q₁ + q₂ = 1`: the complex-root empirical probability measure of
  `B_{n₁, n₂}(-(n₁ + n₂) x)` on `ℂ` cannot converge weakly to the pushforward `azdProbMeasureℂ`
  of `azdMeasure`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04858

open Filter Finset MeasureTheory Polynomial
open scoped BoundedContinuousFunction ENNReal Topology

section TypeIBComplexZeroRefutation

private lemma sum_one_half_pow_sub (d : ℕ) :
    ∑ j ∈ range d, (1 / 2 : ℝ) ^ (d - j) = 1 - (1 / 2 : ℝ) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, pow_one]
    have hshift : ∑ j ∈ range d, (1 / 2 : ℝ) ^ (d + 1 - j) =
        (1 / 2 : ℝ) * ∑ j ∈ range d, (1 / 2 : ℝ) ^ (d - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjd : j < d := Finset.mem_range.mp hj
      rw [show d + 1 - j = (d - j) + 1 by omega, pow_succ']
    rw [hshift, ih, pow_succ']; ring

private lemma norm_le_of_coeff_pow_bound {P : ℝ[X]} {d : ℕ} {B₀ : ℝ} (hB₀ : 0 < B₀)
    (hdeg : P.natDegree = d) (hlead : P.leadingCoeff ≠ 0)
    (hbnd : ∀ j ≤ d, |P.coeff j| ≤ B₀ ^ (d - j) * |P.leadingCoeff|)
    {z : ℂ} (hz : z ∈ (P.map Complex.ofRealHom).roots) : ‖z‖ ≤ 2 * B₀ := by
  by_contra hgt
  push Not at hgt
  have hmap_ne : P.map Complex.ofRealHom ≠ 0 :=
    Polynomial.map_ne_zero (Polynomial.leadingCoeff_ne_zero.mp hlead)
  have heval : (P.map Complex.ofRealHom).eval z = 0 := (Polynomial.mem_roots hmap_ne).mp hz
  have hmap_deg : (P.map Complex.ofRealHom).natDegree = d := by
    rwa [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hmap_deg.le),
    Finset.sum_range_succ] at heval
  simp only [Polynomial.coeff_map, Complex.ofRealHom_eq_coe] at heval
  have htop : ((P.coeff d : ℝ) : ℂ) = ((P.leadingCoeff : ℝ) : ℂ) := by
    rw [← hdeg, Polynomial.leadingCoeff]
  rw [htop] at heval
  have htop_eq : ((P.leadingCoeff : ℝ) : ℂ) * z ^ d =
      -∑ j ∈ range d, ((P.coeff j : ℝ) : ℂ) * z ^ j := by linear_combination heval
  have hnorm_rhs : ‖-∑ j ∈ range d, ((P.coeff j : ℝ) : ℂ) * z ^ j‖ ≤
      ∑ j ∈ range d, |P.coeff j| * ‖z‖ ^ j := by
    rw [norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  have hterm : ∀ j ∈ range d,
      |P.coeff j| * ‖z‖ ^ j ≤ |P.leadingCoeff| * (‖z‖ ^ d * (1 / 2 : ℝ) ^ (d - j)) := by
    intro j hj
    have hjd : j < d := Finset.mem_range.mp hj
    have hB : B₀ ^ (d - j) ≤ (‖z‖ * (1 / 2 : ℝ)) ^ (d - j) :=
      pow_le_pow_left₀ hB₀.le (by linarith) _
    have hpow : (‖z‖ * (1 / 2 : ℝ)) ^ (d - j) * ‖z‖ ^ j = ‖z‖ ^ d * (1 / 2 : ℝ) ^ (d - j) := by
      rw [mul_pow, mul_right_comm, ← pow_add, Nat.sub_add_cancel hjd.le]
    calc |P.coeff j| * ‖z‖ ^ j
        ≤ (B₀ ^ (d - j) * |P.leadingCoeff|) * ‖z‖ ^ j := by gcongr; exact hbnd j hjd.le
      _ = |P.leadingCoeff| * (B₀ ^ (d - j) * ‖z‖ ^ j) := by ring
      _ ≤ |P.leadingCoeff| * ((‖z‖ * (1 / 2 : ℝ)) ^ (d - j) * ‖z‖ ^ j) := by gcongr
      _ = |P.leadingCoeff| * (‖z‖ ^ d * (1 / 2 : ℝ) ^ (d - j)) := by rw [hpow]
  have hchain : |P.leadingCoeff| * ‖z‖ ^ d ≤
      |P.leadingCoeff| * (‖z‖ ^ d * ∑ j ∈ range d, (1 / 2 : ℝ) ^ (d - j)) := by
    calc |P.leadingCoeff| * ‖z‖ ^ d
        = ‖((P.leadingCoeff : ℝ) : ℂ) * z ^ d‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      _ = ‖-∑ j ∈ range d, ((P.coeff j : ℝ) : ℂ) * z ^ j‖ := congrArg norm htop_eq
      _ ≤ ∑ j ∈ range d, |P.coeff j| * ‖z‖ ^ j := hnorm_rhs
      _ ≤ ∑ j ∈ range d, |P.leadingCoeff| * (‖z‖ ^ d * (1 / 2 : ℝ) ^ (d - j)) :=
          Finset.sum_le_sum hterm
      _ = |P.leadingCoeff| * (‖z‖ ^ d * ∑ j ∈ range d, (1 / 2 : ℝ) ^ (d - j)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hpos : 0 < |P.leadingCoeff| * ‖z‖ ^ d :=
    mul_pos (abs_pos.mpr hlead) (pow_pos (by linarith) d)
  have hchain' : (|P.leadingCoeff| * ‖z‖ ^ d) * 1 ≤
      (|P.leadingCoeff| * ‖z‖ ^ d) * ∑ j ∈ range d, (1 / 2 : ℝ) ^ (d - j) := by
    simpa [mul_assoc] using hchain
  have h1 : 1 ≤ ∑ j ∈ range d, (1 / 2 : ℝ) ^ (d - j) :=
    le_of_mul_le_mul_left hchain' hpos
  rw [sum_one_half_pow_sub] at h1
  have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ d := by positivity
  linarith

/-- **Explicit complex root bound**: for `-1 < α`, `-1 < α + ν`, `ν ∉ ℤ`, `2 ≤ n₂ ≤ n₁ + 1`, and
`2 * (|α| + |ν| + 1) ≤ n₁ + n₂`, every complex root `z` of `B_{n₁, n₂}(-(n₁ + n₂) x)` satisfies
`‖z‖ ≤ 16 * (n₁ + n₂)`. -/
theorem norm_le_sixteen_mul_N_of_mem_roots_scaledTypeIBPoly {α ν : ℝ} (hα : -1 < α)
    (hαν : -1 < α + ν) (hν : ∀ k : ℤ, ν ≠ k) {n₁ n₂ : ℕ} (hm : 2 ≤ n₂)
    (hmn : n₂ ≤ n₁ + 1) (hN_large : 2 * (|α| + |ν| + 1) ≤ ((n₁ + n₂ : ℕ) : ℝ))
    {A B : ℝ[X]} (hAB : IsNormalizedTypeIMOP α ν n₁ n₂ A B) {z : ℂ}
    (hz : z ∈ ((scaledTypeIBPoly B n₁ n₂).map Complex.ofRealHom).roots) :
    ‖z‖ ≤ 16 * (((n₁ + n₂ : ℕ) : ℝ)) := by
  set d : ℕ := n₂ - 1
  set N : ℕ := n₁ + n₂
  set a : Fin 2 → ℝ := ![-(n₂ : ℝ) + 1, (N : ℝ) + α + ν]
  set b : Fin 2 → ℝ := ![ν + 1, α + ν + 1]
  set H : ℝ[X] := hgPoly d a b
  have htypeI := ((IsNormalizedTypeIMOP_def α ν n₁ n₂ A B).mp hAB).1
  have hB_eq := scaledTypeIBPoly_eq_hgPoly hα hαν hν (by omega) hmn htypeI
  change scaledTypeIBPoly B n₁ n₂ = C (B.eval 0) * H.comp (C (N : ℝ) * X) at hB_eq
  have hdeg : (scaledTypeIBPoly B n₁ n₂).natDegree = d :=
    natDegree_scaledTypeIBPoly hα hαν (by omega) hmn hAB
  have hP0 : scaledTypeIBPoly B n₁ n₂ ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
    linarith
  let c : ℕ → ℝ := fun m ↦ Hypergeometric.generalizedCoeff a b 1 m * (N : ℝ) ^ m
  have hcoeff_eq : ∀ m ≤ d, (scaledTypeIBPoly B n₁ n₂).coeff m = B.eval 0 * c m := fun m hm_le ↦ by
    rw [hB_eq, coeff_C_mul, Polynomial.comp_C_mul_X_coeff]
    dsimp only [c, H, hgPoly_def]
    rw [finsetSum_coeff]
    simp_rw [coeff_C_mul_X_pow]
    rw [sum_eq_single m (fun r _ hrm ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hrm)
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hstep : ∀ m < d, |c m| ≤ (8 * (N : ℝ)) * |c (m + 1)| := by
    intro m hmd
    have hrel : c (m + 1) * (((m + 1 : ℕ) : ℝ) * (ν + 1 + (m : ℝ)) * (α + ν + 1 + (m : ℝ))) =
        c m * ((-(n₂ : ℝ) + 1 + (m : ℝ)) * ((N : ℝ) + α + ν + (m : ℝ)) * (N : ℝ)) := by
      dsimp only [c]
      rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
        Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
      simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
        ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hq0_ne : (ascPochhammer ℝ m).eval (ν + 1) ≠ 0 := by
        rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
        rintro ⟨r, -, hr⟩
        exact hν (-((r + 1 : ℕ) : ℤ)) (by push_cast; linarith)
      have hq1_ne : (ascPochhammer ℝ m).eval (α + ν + 1) ≠ 0 :=
        (ascPochhammer_pos m (α + ν + 1) (by linarith)).ne'
      have hq0_step : ν + 1 + (m : ℝ) ≠ 0 := fun hz ↦
        hν (-((m + 1 : ℕ) : ℤ)) (by push_cast; linarith)
      have hq1_step : α + ν + 1 + (m : ℝ) ≠ 0 := by
        linarith [Nat.cast_nonneg (α := ℝ) m]
      field_simp [hm_ne, hfac_ne, hq0_ne, hq1_ne, hq0_step, hq1_step]
    have hmN : ((m + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ N)
    have hm_le : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : m ≤ N)
    have hq0_le : |ν + 1 + (m : ℝ)| ≤ 2 * (N : ℝ) := by
      have h1 : |ν + 1 + (m : ℝ)| ≤ |ν| + 1 + (m : ℝ) := by
        calc |ν + 1 + (m : ℝ)| ≤ |ν + 1| + |(m : ℝ)| := abs_add_le _ _
          _ ≤ |ν| + 1 + (m : ℝ) := by
            rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
            linarith [abs_add_le ν 1, abs_of_pos (zero_lt_one : (0 : ℝ) < 1)]
      linarith [abs_nonneg α, hN_large]
    have hq1_le : |α + ν + 1 + (m : ℝ)| ≤ 2 * (N : ℝ) := by
      have h1 : |α + ν + 1 + (m : ℝ)| ≤ |α| + |ν| + 1 + (m : ℝ) := by
        calc |α + ν + 1 + (m : ℝ)| ≤ |α + ν + 1| + |(m : ℝ)| := abs_add_le _ _
          _ ≤ |α + ν| + 1 + (m : ℝ) := by
            rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
            linarith [abs_add_le (α + ν) 1, abs_of_pos (zero_lt_one : (0 : ℝ) < 1)]
          _ ≤ |α| + |ν| + 1 + (m : ℝ) := by linarith [abs_add_le α ν]
      linarith [hN_large]
    have hp0_ge : 1 ≤ |-(n₂ : ℝ) + 1 + (m : ℝ)| := by
      have hn2_eq : -(n₂ : ℝ) + 1 + (m : ℝ) = -(((d - m : ℕ) : ℝ)) := by
        dsimp only [d]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring
      rw [hn2_eq, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (by omega : 1 ≤ d - m)
    have hp1_ge : (N : ℝ) / 2 ≤ (N : ℝ) + α + ν + (m : ℝ) := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith [neg_abs_le α, neg_abs_le ν, hN_large]
    have hden_pos : 0 < 1 * ((N : ℝ) / 2) * (N : ℝ) := by positivity
    have habs_rel := congrArg abs hrel
    simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ ((m + 1 : ℕ) : ℝ)),
      abs_of_pos hN_pos, abs_of_pos (by linarith : 0 < (N : ℝ) + α + ν + (m : ℝ))] at habs_rel
    have hlhs_ge : |c m| * (1 * ((N : ℝ) / 2) * (N : ℝ)) ≤
        |c m| * (|-(n₂ : ℝ) + 1 + (m : ℝ)| * ((N : ℝ) + α + ν + (m : ℝ)) * (N : ℝ)) := by gcongr
    have hrhs_le : |c (m + 1)| *
        (((m + 1 : ℕ) : ℝ) * |ν + 1 + (m : ℝ)| * |α + ν + 1 + (m : ℝ)|) ≤
        |c (m + 1)| * ((N : ℝ) * (2 * (N : ℝ)) * (2 * (N : ℝ))) := by gcongr
    have h8_eq : |c (m + 1)| * ((N : ℝ) * (2 * (N : ℝ)) * (2 * (N : ℝ))) =
        (8 * (N : ℝ) * |c (m + 1)|) * (1 * ((N : ℝ) / 2) * (N : ℝ)) := by ring
    nlinarith
  have hind : ∀ r ≤ d, |c (d - r)| ≤ (8 * (N : ℝ)) ^ r * |c d| := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have h1 := hstep (d - (r + 1)) (by omega)
      have h2 : d - (r + 1) + 1 = d - r := by omega
      rw [h2] at h1
      calc |c (d - (r + 1))| ≤ (8 * (N : ℝ)) * |c (d - r)| := h1
        _ ≤ (8 * (N : ℝ)) * ((8 * (N : ℝ)) ^ r * |c d|) := by gcongr; exact ih (by omega)
        _ = (8 * (N : ℝ)) ^ (r + 1) * |c d| := by rw [pow_succ']; ring
  have hbnd : ∀ j ≤ d, |(scaledTypeIBPoly B n₁ n₂).coeff j| ≤
      (8 * (N : ℝ)) ^ (d - j) * |(scaledTypeIBPoly B n₁ n₂).leadingCoeff| := by
    intro j hj
    have hcj : |c j| ≤ (8 * (N : ℝ)) ^ (d - j) * |c d| := by
      have h := hind (d - j) (Nat.sub_le d j)
      rwa [Nat.sub_sub_self hj] at h
    rw [Polynomial.leadingCoeff, hdeg, hcoeff_eq j hj, hcoeff_eq d le_rfl,
      abs_mul (B.eval 0) (c j), abs_mul (B.eval 0) (c d)]
    calc |B.eval 0| * |c j| ≤ |B.eval 0| * ((8 * (N : ℝ)) ^ (d - j) * |c d|) := by gcongr
      _ = (8 * (N : ℝ)) ^ (d - j) * (|B.eval 0| * |c d|) := by ring
  calc ‖z‖ ≤ 2 * (8 * (N : ℝ)) :=
        norm_le_of_coeff_pow_bound (by positivity) hdeg (Polynomial.leadingCoeff_ne_zero.mpr hP0)
          hbnd hz
    _ = 16 * (N : ℝ) := by ring

/-- **Sharp complex-root localization bound under `-1 < ν`**: under the standing Nikishin
hypotheses `-1 < α`, `-1 < ν`, `-1 < α + ν`, `ν ∉ ℤ`, and `2 ≤ n₂ ≤ n₁ + 1`, every complex root
`z` of `B_{n₁, n₂}(-(n₁ + n₂) x)` satisfies
`‖z‖ ≤ (4 * (n₂ - 1) + 2 * ν + 2) / (n₁ + n₂)`. -/
theorem norm_le_of_mem_complex_roots_scaledTypeIBPoly {α ν : ℝ} (hα : -1 < α) (hν_gt : -1 < ν)
    (hαν : -1 < α + ν) (hν : ∀ k : ℤ, ν ≠ k) {n₁ n₂ : ℕ} (hm : 2 ≤ n₂) (hmn : n₂ ≤ n₁ + 1)
    {A B : ℝ[X]} (hAB : IsNormalizedTypeIMOP α ν n₁ n₂ A B) {z : ℂ}
    (hz : z ∈ ((scaledTypeIBPoly B n₁ n₂).map Complex.ofRealHom).roots) :
    ‖z‖ ≤ (4 * ((n₂ - 1 : ℕ) : ℝ) + 2 * ν + 2) / ((n₁ + n₂ : ℕ) : ℝ) := by
  have hsp := splits_scaledTypeIBPoly hα hν_gt hαν hν hm hmn hAB
  rw [hsp.roots_map Complex.ofRealHom, Multiset.mem_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  have hr_pos := pos_of_mem_roots_scaledTypeIBPoly hα hν_gt hαν hν hm hmn hAB hr
  have hr_le := le_of_mem_roots_scaledTypeIBPoly hα hν_gt hαν hν hm hmn hAB hr
  simpa [Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
    using hr_le

private lemma multiset_map_dirac_sum_univ_complex (s : Multiset ℂ) :
    (s.map Measure.dirac).sum Set.univ = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, add_apply, measure_univ, ih,
      Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_comm]

private lemma integral_multiset_map_dirac_sum_complex (s : Multiset ℂ) (f : ℂ → ℝ) :
    ∫ z, f z ∂(s.map Measure.dirac).sum = (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hf2 : Integrable f (s.map Measure.dirac).sum := by
      clear ih
      induction s using Multiset.induction_on with
      | empty => simp
      | cons b t iht =>
        rw [Multiset.map_cons, Multiset.sum_cons]
        exact (integrable_dirac eNorm_lt_top).add_measure iht
    rw [Multiset.map_cons, Multiset.sum_cons,
      integral_add_measure (integrable_dirac eNorm_lt_top) hf2, integral_dirac, ih,
      Multiset.map_cons, Multiset.sum_cons]

/-- Normalized empirical measure on `ℂ` of all complex roots (counted with multiplicity) of
`Q : ℝ[X]` (defaulting to `δ₀` if `Q` is constant). -/
def complexRootsEmpiricalMeasure (Q : ℝ[X]) : Measure ℂ :=
  let rts := (Q.map Complex.ofRealHom).roots
  if rts.card = 0 then Measure.dirac 0
  else ((rts.card : ℝ≥0∞)⁻¹) • (rts.map Measure.dirac).sum

/-- Definitional expansion of `complexRootsEmpiricalMeasure`. -/
theorem complexRootsEmpiricalMeasure_def (Q : ℝ[X]) :
    complexRootsEmpiricalMeasure Q =
      let rts := (Q.map Complex.ofRealHom).roots
      if rts.card = 0 then Measure.dirac 0
      else ((rts.card : ℝ≥0∞)⁻¹) • (rts.map Measure.dirac).sum := by
  rfl

/-- `complexRootsEmpiricalMeasure Q` is a probability measure on `ℂ`. -/
instance isProbabilityMeasure_complexRootsEmpiricalMeasure (Q : ℝ[X]) :
    IsProbabilityMeasure (complexRootsEmpiricalMeasure Q) := by
  constructor
  rw [complexRootsEmpiricalMeasure_def]
  dsimp only
  split_ifs with hc
  · simp
  · rw [smul_apply, smul_eq_mul, multiset_map_dirac_sum_univ_complex]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hc) (ENNReal.natCast_ne_top _)

/-- `complexRootsEmpiricalMeasure Q` packaged as a `ProbabilityMeasure ℂ`. -/
def complexRootsEmpiricalProbMeasure (Q : ℝ[X]) : ProbabilityMeasure ℂ :=
  ⟨complexRootsEmpiricalMeasure Q, inferInstance⟩

/-- Coercion of `complexRootsEmpiricalProbMeasure` to `Measure ℂ`. -/
@[simp]
theorem coe_complexRootsEmpiricalProbMeasure (Q : ℝ[X]) :
    (complexRootsEmpiricalProbMeasure Q : Measure ℂ) = complexRootsEmpiricalMeasure Q := by
  rfl

/-- Pushforward of `azdProbMeasure` along `Complex.ofReal : ℝ → ℂ` as a `ProbabilityMeasure ℂ`. -/
def azdProbMeasureℂ {q₁ q₂ : ℝ} (hq₂ : 0 ≤ q₂) (hq₂le : q₂ ≤ 1 / 2) (hq : q₁ + q₂ = 1) :
    ProbabilityMeasure ℂ :=
  (azdProbMeasure hq₂ hq₂le hq).map Complex.ofReal

/-- Definitional expansion of `azdProbMeasureℂ`. -/
theorem azdProbMeasureℂ_def {q₁ q₂ : ℝ} (hq₂ : 0 ≤ q₂) (hq₂le : q₂ ≤ 1 / 2) (hq : q₁ + q₂ = 1) :
    azdProbMeasureℂ hq₂ hq₂le hq = (azdProbMeasure hq₂ hq₂le hq).map Complex.ofReal := by
  rfl

/-- **Unconditional complex-root weak-limit refutation (`0 < q₂ ≤ 1 / 2`)**: under the standing
Nikishin hypotheses `-1 < α`, `-1 < ν`, `-1 < α + ν`, `ν ∉ ℤ`, the empirical probability measure
of the `n₂ - 1` complex zeros of `B_{n₁, n₂}(-(n₁ + n₂) x)` cannot converge weakly on `ℂ` to
`azdProbMeasureℂ hq₂.le hq₂le hq`. -/
theorem not_tendsto_complexRootsEmpiricalProbMeasure_typeIB_of_pos {α ν q₁ q₂ : ℝ}
    (hα : -1 < α) (hν_gt : -1 < ν) (hαν : -1 < α + ν) (hν : ∀ k : ℤ, ν ≠ k)
    (hq₂ : 0 < q₂) (hq₂le : q₂ ≤ 1 / 2) (hq : q₁ + q₂ = 1) (nSeq : ℕ → ℕ × ℕ)
    (hN : Tendsto (fun k ↦ (nSeq k).1 + (nSeq k).2) atTop atTop)
    (hq₂_lim : Tendsto (fun k ↦ ((nSeq k).2 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ))
      atTop (𝓝 q₂))
    (hm2 : ∀ᶠ k in atTop, 2 ≤ (nSeq k).2)
    (hmn : ∀ᶠ k in atTop, (nSeq k).2 ≤ (nSeq k).1 + 1)
    (A B : ℕ → ℝ[X])
    (hAB : ∀ k, IsNormalizedTypeIMOP α ν (nSeq k).1 (nSeq k).2 (A k) (B k)) :
    ¬ Tendsto (fun k ↦ complexRootsEmpiricalProbMeasure
        (scaledTypeIBPoly (B k) (nSeq k).1 (nSeq k).2))
      atTop (𝓝 (azdProbMeasureℂ hq₂.le hq₂le hq)) := by
  intro hlim
  set M : ℝ := 6
  let ψ : ℂ →ᵇ ℝ :=
    ⟨⟨fun z ↦ max (-M) (min z.re M), by fun_prop⟩, 2 * M, fun w z ↦ by
      have hre_dist : |w.re - z.re| ≤ dist w z := by
        rw [← Complex.sub_re, Complex.dist_eq]
        exact Complex.abs_re_le_norm (w - z)
      rw [Real.dist_eq, abs_sub_le_iff]
      constructor <;>
        linarith [le_max_left (-M) (min w.re M),
          max_le (by linarith : -M ≤ M) (min_le_right w.re M),
          le_max_left (-M) (min z.re M),
          max_le (by linarith : -M ≤ M) (min_le_right z.re M),
          (abs_sub_le_iff.mp hre_dist).1, (abs_sub_le_iff.mp hre_dist).2]⟩
  have hψ_eq : ∀ z : ℂ, ‖z‖ ≤ M → ψ z = z.re := fun z hz ↦ by
    have hre_le : z.re ≤ M := (Complex.re_le_norm z).trans hz
    have hneg_le : -M ≤ z.re := by linarith [(abs_le.mp ((Complex.abs_re_le_norm z).trans hz)).1]
    change max (-M) (min z.re M) = z.re
    rw [min_eq_left hre_le, max_eq_right hneg_le]
  have hψ_lim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) ψ
  have hazd_int :
      ∫ z : ℂ, ψ z ∂(azdProbMeasureℂ hq₂.le hq₂le hq : Measure ℂ) =
        ∫ x : ℝ, x ∂azdMeasure q₁ q₂ := by
    rw [azdProbMeasureℂ_def, ProbabilityMeasure.toMeasure_map, coe_azdProbMeasure,
      integral_map Complex.continuous_ofReal.aemeasurable ψ.continuous.aestronglyMeasurable]
    refine integral_eq_integral_azdMeasure_of_eqOn fun x hx ↦ ?_
    have hnorm : ‖(x : ℂ)‖ ≤ M := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1]
      exact hx.2.le.trans ((azdUpperEndpoint_le_four hq₂.le hq).trans (by norm_num [M]))
    simpa using hψ_eq (x : ℂ) hnorm
  rw [hazd_int, integral_id_azdMeasure hq₂.le hq₂le hq] at hψ_lim
  have hN_large : ∀ᶠ k in atTop, 2 * ν + 2 ≤ (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hN).eventually (eventually_ge_atTop (2 * ν + 2))
  have hev_mean : ∀ᶠ k in atTop,
      ∫ z : ℂ, ψ z ∂(complexRootsEmpiricalProbMeasure
        (scaledTypeIBPoly (B k) (nSeq k).1 (nSeq k).2) : Measure ℂ) =
      (((scaledTypeIBPoly (B k) (nSeq k).1 (nSeq k).2).map Complex.ofRealHom).roots.sum /
        (((nSeq k).2 - 1 : ℕ) : ℂ)).re := by
    filter_upwards [hm2, hmn, hN_large] with k hmk hmnk hNk
    set P := scaledTypeIBPoly (B k) (nSeq k).1 (nSeq k).2
    set rts := (P.map Complex.ofRealHom).roots
    have hdeg : P.natDegree = (nSeq k).2 - 1 :=
      natDegree_scaledTypeIBPoly hα hαν (by omega) hmnk (hAB k)
    have hcard : rts.card = (nSeq k).2 - 1 := by
      dsimp only [rts]
      rw [(IsAlgClosed.splits (P.map Complex.ofRealHom)).natDegree_eq_card_roots.symm,
        Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, hdeg]
    have hcard_ne : rts.card ≠ 0 := by omega
    rw [coe_complexRootsEmpiricalProbMeasure, complexRootsEmpiricalMeasure_def]
    dsimp only
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcard_ne), integral_smul_measure,
      integral_multiset_map_dirac_sum_complex, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      smul_eq_mul]
    have hmap_re : rts.map (fun z : ℂ ↦ ψ z) = rts.map Complex.re := by
      refine Multiset.map_congr rfl fun z hz ↦ hψ_eq z ?_
      have hz_le := norm_le_of_mem_complex_roots_scaledTypeIBPoly hα hν_gt hαν hν hmk hmnk
        (hAB k) hz
      have hN_pos : (0 : ℝ) < (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < (nSeq k).1 + (nSeq k).2)
      have hd_le_N : (((nSeq k).2 - 1 : ℕ) : ℝ) ≤ (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (nSeq k).2 - 1 ≤ (nSeq k).1 + (nSeq k).2)
      have hz_le5 : ‖z‖ ≤ 5 := hz_le.trans ((div_le_iff₀ hN_pos).mpr (by linarith))
      linarith
    have hre_sum : (rts.map Complex.re).sum = rts.sum.re :=
      (Complex.reLm.toAddMonoidHom.map_multiset_sum rts).symm
    rw [hmap_re, hre_sum, hcard, ← Complex.ofReal_natCast, Complex.div_ofReal_re, inv_mul_eq_div]
  have hC_lim := (Complex.continuous_re.tendsto _).comp
    (tendsto_typeIB_scaled_root_mean hα hαν hν hq₂.le nSeq hN hq₂_lim hm2 hmn A B hAB)
  have hre_lim : Tendsto (fun k ↦
      ∫ z : ℂ, ψ z ∂(complexRootsEmpiricalProbMeasure
        (scaledTypeIBPoly (B k) (nSeq k).1 (nSeq k).2) : Measure ℂ))
      atTop (𝓝 (q₂ ^ 2 / (1 + q₂))) := by
    rw [show q₂ ^ 2 / (1 + q₂) = ((q₂ ^ 2 / (1 + q₂) : ℝ) : ℂ).re from (Complex.ofReal_re _).symm]
    exact hC_lim.congr' (hev_mean.mono fun _ h ↦ h.symm)
  have heq := tendsto_nhds_unique hre_lim hψ_lim
  exact typeIB_mean_zero_ne_azdMeasure_mean hq₂.le hq₂le hq
    (heq.trans (integral_id_azdMeasure hq₂.le hq₂le hq).symm)

/-- Concrete unconditional counterexample witness refuting convergence of the complex-root
empirical measures of `scaledTypeIBPoly` to `azdProbMeasureℂ` at `(q₁, q₂) = (1 / 2, 1 / 2)`
with `α = 0`, `ν = 1 / 2`, and `nSeq k = (k + 2, k + 2)`. -/
theorem exists_counterexample_complex_typeIB_not_tendsto_azdMeasure_half :
    ∃ (α ν : ℝ) (_ : -1 < α) (_ : -1 < ν) (_ : -1 < α + ν) (_ : ∀ k : ℤ, ν ≠ k)
      (A B : ℕ → ℝ[X]),
      (∀ k, IsNormalizedTypeIMOP α ν (k + 2) (k + 2) (A k) (B k)) ∧
      ¬ Tendsto
          (fun k ↦ complexRootsEmpiricalProbMeasure (scaledTypeIBPoly (B k) (k + 2) (k + 2)))
          atTop
          (𝓝 (azdProbMeasureℂ (q₁ := 1 / 2) (q₂ := 1 / 2)
            (by norm_num) (by norm_num) (by norm_num))) := by
  obtain ⟨α, ν, hα, hν_gt, hαν, hν, A, B, hAB, -⟩ :=
    exists_counterexample_typeIB_not_tendsto_azdMeasure_half
  have hN : Tendsto (fun k : ℕ ↦ (k + 2) + (k + 2)) atTop atTop :=
    Filter.tendsto_atTop_mono (fun k ↦ by change k ≤ (k + 2) + (k + 2); omega) tendsto_id
  have hq₂_lim : Tendsto (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) / ((((k + 2) + (k + 2) : ℕ) : ℝ)))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    refine tendsto_const_nhds.congr fun k ↦ ?_
    have hk_ne : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hk_ne]
    ring
  refine ⟨α, ν, hα, hν_gt, hαν, hν, A, B, hAB, ?_⟩
  exact not_tendsto_complexRootsEmpiricalProbMeasure_typeIB_of_pos hα hν_gt hαν hν (q₁ := 1 / 2)
    (q₂ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (fun k ↦ (k + 2, k + 2)) hN hq₂_lim
    (Eventually.of_forall fun k ↦ by omega) (Eventually.of_forall fun k ↦ by omega) A B hAB

end TypeIBComplexZeroRefutation

end Papers.arxiv_2211_04858

end
