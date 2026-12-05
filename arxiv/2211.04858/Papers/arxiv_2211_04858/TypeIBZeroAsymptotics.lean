module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Walter Van Assche, Thomas Wolfs, "Multiple orthogonal polynomials associated with the exponential
integral", arXiv:2211.04858, https://arxiv.org/abs/2211.04858 (Stud. Appl. Math. 151 (2023),
no. 2, 411-449, DOI: 10.1111/sapm.12608). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2211_04858.AsymptoticZeroDist
public import Papers.arxiv_2211_04858.AsymptoticZeroDistEndpoint
public import Papers.arxiv_2211_04858.EmpiricalZeroMeasure
public import Papers.arxiv_2211_04858.HypergeometricSeries
public import Papers.arxiv_2211_04858.TypeI
public import Papers.arxiv_2211_04858.TypeII

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Papers.arxiv_2211_04858.AsymptoticZeroDistCube
import Papers.arxiv_2211_04858.Laguerre
import Papers.arxiv_2211_04858.TypeIHypergeometric
import Papers.arxiv_2211_04858.TypeIIZeros
import TauCeti.Probability.Distributions.MarchenkoPastur.Basic

/-!
# Type I `B_{n₁, n₂}` Scaled Zero Asymptotics and Real-Root Refutation (Section 3.4.2)

Formalizes the scaled Vieta root asymptotics, differential-operator representation, real-root
localization, and unconditional real-root weak-convergence refutation for the type I polynomials
`B_{n₁, n₂}(-(n₁ + n₂) x)` in Section 3.4.2 (*Asymptotic zero distribution and largest zero*,
line 756) of Van Assche and Wolfs, *"Multiple orthogonal polynomials associated with the
exponential integral"* (`arXiv:2211.04858`), proved under standard Lean axioms:

1. **Exact degree and Vieta mean zero of `B_{n₁, n₂}(-n x)`**: proves `B_{n₁, n₂}(-(n₁ + n₂) x)`
   has degree `n₂ - 1` and scaled Vieta mean zero converging to `q₂ ^ 2 / (1 + q₂)` (rather than
   `1 / (1 + q₂)` for `P_{n₁, n₂}`).
2. **Laguerre differential-operator representation and real-root localization**: under the
   standing parameters `-1 < α`, `-1 < ν`, `-1 < α + ν`, `ν ∉ ℤ`, proves
   `scaledTypeIBPoly B n₁ n₂` is a nonzero scalar multiple of
   `(typeIIDiffOp (α + ν) (n₁ + n₂ - 1) (genLaguerre ℝ ν (n₂ - 1))).comp (C (n₁ + n₂) * X)`,
   hence splits completely over `ℝ` with all roots in
   `(0, (4 * (n₂ - 1) + 2 * ν + 2) / (n₁ + n₂)]`.
3. **Real-root empirical measure and statement-discrepancy refutation**: defines
   `rootsEmpiricalMeasure` and `rootsEmpiricalProbMeasure`, establishes weak convergence to `δ₀`
   at `(q₁, q₂) = (1, 0)` with `n₂ = 2`, refutes weak convergence to `azdProbMeasure`
   unconditionally for all `0 < q₂ ≤ 1 / 2` under the paper's standing Nikishin hypotheses, and
   exhibits concrete existential counterexample sequences at `(q₁, q₂) = (1, 0)` and
   `(q₁, q₂) = (1 / 2, 1 / 2)`.

## Main declarations

* `scaledTypeIBPoly`, `scaledTypeIBPoly_def`, `scaledTypeIBPoly_eq_hgPoly`,
  `natDegree_scaledTypeIBPoly`, `typeIB_scaled_root_sum`, `tendsto_typeIB_scaled_root_mean`.
* `scaledTypeIBPoly_eq_const_mul_typeIIDiffOp_genLaguerre`, `splits_scaledTypeIBPoly`,
  `pos_of_mem_roots_scaledTypeIBPoly`, `le_of_mem_roots_scaledTypeIBPoly`.
* `rootsEmpiricalMeasure`, `rootsEmpiricalProbMeasure`,
  `tendsto_rootsEmpiricalProbMeasure_typeIB_one_zero`,
  `not_tendsto_rootsEmpiricalProbMeasure_typeIB_one_zero`,
  `exists_counterexample_typeIB_not_tendsto_azdMeasure_one_zero`,
  `typeIB_mean_zero_ne_azdMeasure_mean`,
  `not_tendsto_rootsEmpiricalProbMeasure_typeIB_of_pos`,
  `exists_counterexample_typeIB_not_tendsto_azdMeasure_half`,
  `splits_scaledTypeIBPoly_n2_eq`, `exists_splits_bdd_witness_typeIB_one_zero`.

## Source correspondence

* `MOP_ExpInt_Rev.tex` (`arXiv:2211.04858`), Section 3.4.2, type I
  `B_{n₁, n₂}(-n x)` remark (line 756): see Formalization notes below.

## Formalization notes

* Statement discrepancy at Section 3.4.2 (line 756): the remark asserts that the asymptotic zero
  distribution `ν` of `B_{n₁, n₂}(-n x)` coincides with `μ`. This fails for all `0 ≤ q₂ ≤ 1 / 2`
  with `q₁ + q₂ = 1`: `B_{n₁, n₂}` has degree `n₂ - 1`, its scaled first moment converges to
  `q₂ ^ 2 / (1 + q₂)` rather than `1 / (1 + q₂)`, at `(q₁, q₂) = (1, 0)` with `n₂ = 2` its
  empirical zero measure converges weakly to `δ₀` rather than `marchenkoPastur 1`, and for all
  `0 < q₂ ≤ 1 / 2` under `-1 < α`, `-1 < ν`, `-1 < α + ν`, `ν ∉ ℤ` its empirical zero measure
  cannot converge weakly to `azdProbMeasure`.
-/

public section
noncomputable section

namespace Papers.arxiv_2211_04858
open Filter Finset MeasureTheory Polynomial
open scoped BoundedContinuousFunction ENNReal Topology
section TypeIBZeroAsymptotics

/-- Scaled type I polynomial `B̃_{n₁, n₂}(x) = B(-(n₁ + n₂) x)` from line 756. -/
def scaledTypeIBPoly (B : ℝ[X]) (n₁ n₂ : ℕ) : ℝ[X] :=
  B.comp (C (-((n₁ + n₂ : ℕ) : ℝ)) * X)

/-- Definitional expansion of `scaledTypeIBPoly`. -/
theorem scaledTypeIBPoly_def (B : ℝ[X]) (n₁ n₂ : ℕ) :
    scaledTypeIBPoly B n₁ n₂ = B.comp (C (-((n₁ + n₂ : ℕ) : ℝ)) * X) := by
  rfl

/-- Explicit `hgPoly` representation of `scaledTypeIBPoly B n₁ n₂`. -/
theorem scaledTypeIBPoly_eq_hgPoly {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    (hν : ∀ k : ℤ, ν ≠ k) {n₁ n₂ : ℕ} (hm : 1 ≤ n₂) (hmn : n₂ ≤ n₁ + 1)
    {A B : ℝ[X]} (hAB : IsTypeIMOP α ν n₁ n₂ A B) :
    scaledTypeIBPoly B n₁ n₂ =
      C (B.eval 0) *
        (hgPoly (n₂ - 1) ![-(n₂ : ℝ) + 1, ((n₁ + n₂ : ℕ) : ℝ) + α + ν]
          ![ν + 1, α + ν + 1]).comp (C (((n₁ + n₂ : ℕ) : ℝ)) * X) := by
  refine Polynomial.funext fun x ↦ ?_
  rw [scaledTypeIBPoly_def, eval_comp, eval_mul, eval_C, eval_X,
    typeI_B_eq_terminatingGeneralized hα hαν hν hm hmn hAB, eval_mul, eval_C, eval_comp, eval_mul,
    eval_C, eval_X, eval_hgPoly_eq_terminatingGeneralized]
  congr 2; ring

/-- Exact degree `n₂ - 1` of `scaledTypeIBPoly B n₁ n₂` for normalized type I MOPs. -/
theorem natDegree_scaledTypeIBPoly {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n₁ n₂ : ℕ} (hm : 1 ≤ n₂) (hmn : n₂ ≤ n₁ + 1) {A B : ℝ[X]}
    (hAB : IsNormalizedTypeIMOP α ν n₁ n₂ A B) :
    (scaledTypeIBPoly B n₁ n₂).natDegree = n₂ - 1 := by
  rw [scaledTypeIBPoly_def, Polynomial.natDegree_comp,
    natDegree_right_of_isNormalizedTypeIMOP hα hαν hmn hm hAB]
  have hN_ne : -((n₁ + n₂ : ℕ) : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ ((n₁ + n₂ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n₁ + n₂)
    linarith
  rw [natDegree_C_mul_X _ hN_ne, mul_one]

private lemma typeIB_eval_zero_ne_zero {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    (hν : ∀ k : ℤ, ν ≠ k) {n₁ n₂ : ℕ} (hm : 2 ≤ n₂) (hmn : n₂ ≤ n₁ + 1)
    {A B : ℝ[X]} (hAB : IsNormalizedTypeIMOP α ν n₁ n₂ A B) :
    B.eval 0 ≠ 0 := by
  intro h0
  have htypeI := ((IsNormalizedTypeIMOP_def α ν n₁ n₂ A B).mp hAB).1
  have hB0 : B = 0 := Polynomial.funext fun x ↦ by
    rw [typeI_B_eq_2F2 hα hαν hν hmn (by omega) htypeI x, h0, zero_mul, eval_zero]
  have hdeg := natDegree_right_of_isNormalizedTypeIMOP hα hαν hmn (by omega) hAB
  rw [hB0, natDegree_zero] at hdeg
  omega

private lemma ascPochhammer_eval_neg_self_ne_zero (d : ℕ) :
    (ascPochhammer ℝ d).eval (-(d : ℝ)) ≠ 0 := by
  rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨r, hr, h⟩
  have h1 : ((r : ℝ)) = (d : ℝ) := by linarith
  exact hr.ne (Nat.cast_injective h1)

private lemma typeIB_nextCoeff_div_leadingCoeff {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    (hν : ∀ k : ℤ, ν ≠ k) {n₁ n₂ : ℕ} (hm : 2 ≤ n₂) (hmn : n₂ ≤ n₁ + 1)
    {A B : ℝ[X]} (hAB : IsNormalizedTypeIMOP α ν n₁ n₂ A B) :
    (scaledTypeIBPoly B n₁ n₂).nextCoeff / (scaledTypeIBPoly B n₁ n₂).leadingCoeff =
      -(((n₂ : ℝ) - 1) * ((n₂ : ℝ) + ν - 1) * ((n₂ : ℝ) + α + ν - 1) /
        (((n₁ + n₂ : ℕ) : ℝ) * (((n₁ + 2 * n₂ : ℕ) : ℝ) + α + ν - 2))) := by
  set d : ℕ := n₂ - 1
  set N : ℕ := n₁ + n₂
  have hd_pos : 1 ≤ d := by omega
  have hN_pos : 1 ≤ N := by omega
  have hB0 : B.eval 0 ≠ 0 := typeIB_eval_zero_ne_zero hα hαν hν hm hmn hAB
  set a : Fin 2 → ℝ := ![-(n₂ : ℝ) + 1, (N : ℝ) + α + ν]
  set b : Fin 2 → ℝ := ![ν + 1, α + ν + 1]
  set H : ℝ[X] := hgPoly d a b
  have htypeI := ((IsNormalizedTypeIMOP_def α ν n₁ n₂ A B).mp hAB).1
  have hB_eq := scaledTypeIBPoly_eq_hgPoly hα hαν hν (by omega) hmn htypeI
  change scaledTypeIBPoly B n₁ n₂ = C (B.eval 0) * H.comp (C (N : ℝ) * X) at hB_eq
  have hdeg : (scaledTypeIBPoly B n₁ n₂).natDegree = d :=
    natDegree_scaledTypeIBPoly hα hαν (by omega) hmn hAB
  rw [Polynomial.nextCoeff_of_natDegree_pos (by omega), Polynomial.leadingCoeff, hdeg, hB_eq,
    coeff_C_mul, coeff_C_mul, Polynomial.comp_C_mul_X_coeff, Polynomial.comp_C_mul_X_coeff]
  have hHc : ∀ k ≤ d, H.coeff k = Hypergeometric.generalizedCoeff a b 1 k := fun k hk ↦ by
    dsimp only [H, hgPoly_def]
    rw [finsetSum_coeff]
    simp_rw [coeff_C_mul_X_pow]
    rw [sum_eq_single k (fun r _ hrk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hrk)
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  rw [hHc (d - 1) (Nat.sub_le d 1), hHc d le_rfl]
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
    Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
  have ha0 : -(n₂ : ℝ) + 1 = -(d : ℝ) := by
    dsimp only [d]; rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
  rw [ha0]
  have hd_eq : d = (d - 1) + 1 := by omega
  have hdR : ((d - 1 : ℕ) : ℝ) = (n₂ : ℝ) - 2 := by
    rw [Nat.cast_sub hd_pos, Nat.cast_one]
    dsimp only [d]; rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
  have hP0 : (ascPochhammer ℝ d).eval (-(d : ℝ)) =
      -((ascPochhammer ℝ (d - 1)).eval (-(d : ℝ))) := by
    nth_rw 2 [hd_eq]
    rw [ascPochhammer_succ_eval,
      show -(d : ℝ) + ((d - 1 : ℕ) : ℝ) = -1 by
        rw [Nat.cast_sub hd_pos, Nat.cast_one]; ring]
    ring
  have hP1 : (ascPochhammer ℝ d).eval ((N : ℝ) + α + ν) =
      (ascPochhammer ℝ (d - 1)).eval ((N : ℝ) + α + ν) *
        (((n₁ + 2 * n₂ : ℕ) : ℝ) + α + ν - 2) := by
    nth_rw 1 [hd_eq]
    rw [ascPochhammer_succ_eval, hdR]
    congr 1; dsimp only [N]; push_cast; ring
  have hQ0 : (ascPochhammer ℝ d).eval (ν + 1) =
      (ascPochhammer ℝ (d - 1)).eval (ν + 1) * ((n₂ : ℝ) + ν - 1) := by
    nth_rw 1 [hd_eq]
    rw [ascPochhammer_succ_eval, hdR]
    congr 1; ring
  have hQ1 : (ascPochhammer ℝ d).eval (α + ν + 1) =
      (ascPochhammer ℝ (d - 1)).eval (α + ν + 1) * ((n₂ : ℝ) + α + ν - 1) := by
    nth_rw 1 [hd_eq]
    rw [ascPochhammer_succ_eval, hdR]
    congr 1; ring
  have hfac : (d.factorial : ℝ) = (d : ℝ) * ((d - 1).factorial : ℝ) := by
    nth_rw 1 [hd_eq]
    rw [Nat.factorial_succ, Nat.cast_mul, ← hd_eq]
  have hpowN : ((N : ℝ) ^ d) = (N : ℝ) * ((N : ℝ) ^ (d - 1)) := by
    nth_rw 1 [hd_eq]
    rw [pow_succ']
  have hp0_ne : (ascPochhammer ℝ (d - 1)).eval (-(d : ℝ)) ≠ 0 := fun hz ↦
    ascPochhammer_eval_neg_self_ne_zero d (by rw [hP0, hz, neg_zero])
  have hp1_ne : (ascPochhammer ℝ (d - 1)).eval ((N : ℝ) + α + ν) ≠ 0 := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
    exact (ascPochhammer_pos (d - 1) ((N : ℝ) + α + ν) (by linarith)).ne'
  have hq0_ne : (ascPochhammer ℝ (d - 1)).eval (ν + 1) ≠ 0 := by
    rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨r, -, hr⟩
    exact hν (-((r + 1 : ℕ) : ℤ)) (by push_cast; linarith)
  have hq1_ne : (ascPochhammer ℝ (d - 1)).eval (α + ν + 1) ≠ 0 :=
    (ascPochhammer_pos (d - 1) (α + ν + 1) (by linarith)).ne'
  have hf_ne : ((d - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (d - 1).factorial_ne_zero
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNp_ne : ((N : ℝ) ^ (d - 1)) ≠ 0 := pow_ne_zero _ hN_ne
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden_ne : (((n₁ + 2 * n₂ : ℕ) : ℝ) + α + ν - 2) ≠ 0 := by
    have : (5 : ℝ) ≤ ((n₁ + 2 * n₂ : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ n₁ + 2 * n₂)
    linarith
  have hnv_ne : ((n₂ : ℝ) + ν - 1) ≠ 0 := fun hz ↦
    hν (1 - (n₂ : ℤ)) (by push_cast; linarith)
  have hnav_ne : ((n₂ : ℝ) + α + ν - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hm
    linarith
  have hd_cast : (d : ℝ) = (n₂ : ℝ) - 1 := by
    dsimp only [d]; rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hP0, hP1, hQ0, hQ1, hfac, hpowN]
  field_simp [hB0, hp0_ne, hp1_ne, hq0_ne, hq1_ne, hf_ne, hN_ne, hNp_ne, hd_ne, hden_ne,
    hnv_ne, hnav_ne]
  rw [hd_cast]

/-- **Exact Vieta scaled root mean of `B_{n₁, n₂}(-n x)`**: for `-1 < α`, `-1 < α + ν`, `ν ∉ ℤ`,
and `2 ≤ n₂ ≤ n₁ + 1`, the average of the `n₂ - 1` complex zeros of `B_{n₁, n₂}(-(n₁ + n₂) x)`
equals `(n₂ + ν - 1)(n₂ + α + ν - 1) / ((n₁ + n₂)(n₁ + 2 n₂ + α + ν - 2))`. -/
theorem typeIB_scaled_root_sum {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    (hν : ∀ k : ℤ, ν ≠ k) {n₁ n₂ : ℕ} (hm : 2 ≤ n₂) (hmn : n₂ ≤ n₁ + 1)
    {A B : ℝ[X]} (hAB : IsNormalizedTypeIMOP α ν n₁ n₂ A B) :
    ((scaledTypeIBPoly B n₁ n₂).map Complex.ofRealHom).roots.sum / ((n₂ - 1 : ℕ) : ℂ) =
      ((((n₂ : ℝ) + ν - 1) * ((n₂ : ℝ) + α + ν - 1) /
        (((n₁ + n₂ : ℕ) : ℝ) * (((n₁ + 2 * n₂ : ℕ) : ℝ) + α + ν - 2)) : ℝ) : ℂ) := by
  set P := scaledTypeIBPoly B n₁ n₂
  have hsplits : (P.map Complex.ofRealHom).Splits := IsAlgClosed.splits _
  have hvieta := hsplits.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  rw [Polynomial.nextCoeff_map Complex.ofReal_injective,
    Polynomial.leadingCoeff_map_of_injective Complex.ofReal_injective] at hvieta
  have hdeg : P.natDegree = n₂ - 1 := natDegree_scaledTypeIBPoly hα hαν (by omega) hmn hAB
  have hP0 : P ≠ 0 := fun hz ↦ by rw [hz, natDegree_zero] at hdeg; omega
  have hlead : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hleadC : ((P.leadingCoeff : ℝ) : ℂ) ≠ 0 := by
    simpa [Complex.ofRealHom_eq_coe] using Complex.ofReal_ne_zero.mpr hlead
  have hdC_ne : ((n₂ - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrat := typeIB_nextCoeff_div_leadingCoeff hα hαν hν hm hmn hAB
  have hroots : (P.map Complex.ofRealHom).roots.sum =
      -((P.nextCoeff / P.leadingCoeff : ℝ) : ℂ) := by
    simp only [Complex.ofRealHom_eq_coe] at hvieta
    rw [Complex.ofReal_div, ← neg_div]
    exact eq_div_of_mul_eq hleadC (by rw [hvieta]; ring)
  rw [hroots, hrat, Complex.ofReal_neg, neg_neg, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_mul]
  have hd_cast : ((n₂ - 1 : ℕ) : ℝ) = (n₂ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [← hd_cast]
  push_cast
  field_simp [hdC_ne]

/-- **Asymptotic limit of the scaled mean zero of `B_{n₁, n₂}(-n x)`**: along any sequence
with `n₁ + n₂ → ∞`, `n₂ / (n₁ + n₂) → q₂`, `2 ≤ n₂ ≤ n₁ + 1` eventually, the scaled mean zero
of `B_{n₁, n₂}(-(n₁ + n₂) x)` converges to `q₂ ^ 2 / (1 + q₂)` (rather than `1 / (1 + q₂)`). -/
theorem tendsto_typeIB_scaled_root_mean {α ν q₂ : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    (hν : ∀ k : ℤ, ν ≠ k) (hq₂ : 0 ≤ q₂) (nSeq : ℕ → ℕ × ℕ)
    (hN : Tendsto (fun k ↦ (nSeq k).1 + (nSeq k).2) atTop atTop)
    (hq₂_lim : Tendsto (fun k ↦ ((nSeq k).2 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ))
      atTop (𝓝 q₂))
    (hm2 : ∀ᶠ k in atTop, 2 ≤ (nSeq k).2)
    (hmn : ∀ᶠ k in atTop, (nSeq k).2 ≤ (nSeq k).1 + 1)
    (A B : ℕ → ℝ[X])
    (hAB : ∀ k, IsNormalizedTypeIMOP α ν (nSeq k).1 (nSeq k).2 (A k) (B k)) :
    Tendsto (fun k ↦
        ((scaledTypeIBPoly (B k) (nSeq k).1 (nSeq k).2).map Complex.ofRealHom).roots.sum /
          (((nSeq k).2 - 1 : ℕ) : ℂ))
      atTop (𝓝 ((q₂ ^ 2 / (1 + q₂) : ℝ) : ℂ)) := by
  have hN_cast : Tendsto (fun k ↦ (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have h1 : Tendsto (fun k ↦ (ν - 1) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN_cast
  have h2 : Tendsto (fun k ↦ (α + ν - 1) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN_cast
  have h3 : Tendsto (fun k ↦ (α + ν - 2) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN_cast
  have hnum : Tendsto (fun k ↦
      (((nSeq k).2 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) +
        (ν - 1) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)) *
      (((nSeq k).2 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) +
        (α + ν - 1) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)))
      atTop (𝓝 ((q₂ + 0) * (q₂ + 0))) :=
    (hq₂_lim.add h1).mul (hq₂_lim.add h2)
  have hden : Tendsto (fun k ↦
      1 + ((nSeq k).2 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) +
        (α + ν - 2) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ))
      atTop (𝓝 (1 + q₂ + 0)) :=
    (tendsto_const_nhds.add hq₂_lim).add h3
  have hquot : Tendsto (fun k ↦
      ((((nSeq k).2 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) +
          (ν - 1) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)) *
        (((nSeq k).2 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) +
          (α + ν - 1) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ))) /
      (1 + ((nSeq k).2 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) +
        (α + ν - 2) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)))
      atTop (𝓝 (q₂ ^ 2 / (1 + q₂))) := by
    have hlim := hnum.div hden (by linarith)
    rwa [add_zero, ← sq, add_zero] at hlim
  have hC : Tendsto (fun k ↦
      ((((((nSeq k).2 : ℝ) + ν - 1) * (((nSeq k).2 : ℝ) + α + ν - 1) /
        ((((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) *
          ((((nSeq k).1 + 2 * (nSeq k).2 : ℕ) : ℝ) + α + ν - 2))) : ℝ) : ℂ))
      atTop (𝓝 ((q₂ ^ 2 / (1 + q₂) : ℝ) : ℂ)) := by
    refine (Complex.continuous_ofReal.tendsto (q₂ ^ 2 / (1 + q₂))).comp (hquot.congr' ?_)
    filter_upwards [hN (eventually_ge_atTop 1), hm2] with k hNk hmk
    set N : ℝ := (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)
    have hNpos : 0 < N := by dsimp only [N]; exact_mod_cast hNk
    have hsum : (nSeq k).1 + 2 * (nSeq k).2 = ((nSeq k).1 + (nSeq k).2) + (nSeq k).2 := by omega
    have hsumR : (((nSeq k).1 + 2 * (nSeq k).2 : ℕ) : ℝ) = N + ((nSeq k).2 : ℝ) := by
      rw [hsum]; dsimp only [N]; push_cast; ring
    have hDpos : 0 < (((nSeq k).1 + 2 * (nSeq k).2 : ℕ) : ℝ) + α + ν - 2 := by
      have : (3 : ℝ) ≤ (((nSeq k).1 + 2 * (nSeq k).2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 3 ≤ (nSeq k).1 + 2 * (nSeq k).2)
      linarith
    have hden2 : 1 + ((nSeq k).2 : ℝ) / N + (α + ν - 2) / N ≠ 0 := by
      have : 1 + ((nSeq k).2 : ℝ) / N + (α + ν - 2) / N =
          ((((nSeq k).1 + 2 * (nSeq k).2 : ℕ) : ℝ) + α + ν - 2) / N := by
        rw [hsumR]; field_simp [hNpos.ne']; ring
      rw [this]; exact div_ne_zero hDpos.ne' hNpos.ne'
    rw [hsumR]
    field_simp [hNpos.ne', hden2]
    ring
  refine hC.congr' ?_
  filter_upwards [hm2, hmn] with k hmk hmnk
  exact (typeIB_scaled_root_sum hα hαν hν hmk hmnk (hAB k)).symm

private lemma multiset_map_dirac_sum_apply (s : Multiset ℝ) {A : Set ℝ} (_hA : MeasurableSet A) :
    (s.map Measure.dirac).sum A = (s.map fun r ↦ Measure.dirac r A).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, add_apply, ih, Multiset.map_cons,
      Multiset.sum_cons]

private lemma multiset_map_dirac_sum_univ (s : Multiset ℝ) :
    (s.map Measure.dirac).sum Set.univ = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, add_apply, measure_univ, ih,
      Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_comm]

private lemma integral_multiset_map_dirac_sum (s : Multiset ℝ) (f : ℝ → ℝ) :
    ∫ y, f y ∂(s.map Measure.dirac).sum = (s.map f).sum := by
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

/-- Normalized empirical measure of the real roots of `Q : ℝ[X]` (defaulting to `δ₀` if `Q` has
no real roots). -/
def rootsEmpiricalMeasure (Q : ℝ[X]) : Measure ℝ :=
  if Q.roots.card = 0 then Measure.dirac 0
  else ((Q.roots.card : ℝ≥0∞)⁻¹) • (Q.roots.map Measure.dirac).sum

/-- Definitional expansion of `rootsEmpiricalMeasure`. -/
theorem rootsEmpiricalMeasure_def (Q : ℝ[X]) :
    rootsEmpiricalMeasure Q =
      if Q.roots.card = 0 then Measure.dirac 0
      else ((Q.roots.card : ℝ≥0∞)⁻¹) • (Q.roots.map Measure.dirac).sum := by
  rfl

/-- `rootsEmpiricalMeasure Q` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_rootsEmpiricalMeasure (Q : ℝ[X]) :
    IsProbabilityMeasure (rootsEmpiricalMeasure Q) := by
  constructor
  rw [rootsEmpiricalMeasure_def]
  split_ifs with hc
  · simp
  · rw [smul_apply, smul_eq_mul, multiset_map_dirac_sum_univ]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hc) (ENNReal.natCast_ne_top _)

/-- `rootsEmpiricalMeasure Q` packaged as a `ProbabilityMeasure ℝ`. -/
def rootsEmpiricalProbMeasure (Q : ℝ[X]) : ProbabilityMeasure ℝ :=
  ⟨rootsEmpiricalMeasure Q, inferInstance⟩

/-- Coercion of `rootsEmpiricalProbMeasure` to `Measure ℝ`. -/
@[simp]
theorem coe_rootsEmpiricalProbMeasure (Q : ℝ[X]) :
    (rootsEmpiricalProbMeasure Q : Measure ℝ) = rootsEmpiricalMeasure Q := by
  rfl

/-- When `Q.roots = {r}`, `rootsEmpiricalMeasure Q = Measure.dirac r`. -/
theorem rootsEmpiricalMeasure_of_roots_eq_singleton {Q : ℝ[X]} {r : ℝ} (hr : Q.roots = {r}) :
    rootsEmpiricalMeasure Q = Measure.dirac r := by
  rw [rootsEmpiricalMeasure_def, hr]; simp

/-- Exact real-root average for `rootsEmpiricalMeasure Q` when `1 ≤ Q.roots.card`. -/
theorem integral_id_rootsEmpiricalMeasure {Q : ℝ[X]} (hQ : 1 ≤ Q.roots.card) :
    ∫ x : ℝ, x ∂rootsEmpiricalMeasure Q = Q.roots.sum / (Q.roots.card : ℝ) := by
  rw [rootsEmpiricalMeasure_def, ite_eq_right_iff.mpr (by omega), integral_smul_measure,
    integral_multiset_map_dirac_sum, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    Multiset.map_id', div_eq_inv_mul]

/-- For `n₂ = 2` and `1 ≤ k`, the unique root of `B_{k, 2}(-(k + 2) x)` is
`(ν + 1)(α + ν + 1) / ((k + 2)(k + α + ν + 2))`. -/
theorem typeIB_scaled_roots_n2_eq {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    (hν : ∀ k : ℤ, ν ≠ k) {k : ℕ} (hk : 1 ≤ k) {A B : ℝ[X]}
    (hAB : IsNormalizedTypeIMOP α ν k 2 A B) :
    (scaledTypeIBPoly B k 2).roots =
      {((ν + 1) * (α + ν + 1)) / (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) + α + ν))} := by
  set P := scaledTypeIBPoly B k 2
  have hdeg : P.natDegree = 1 := natDegree_scaledTypeIBPoly hα hαν (by norm_num) (by omega) hAB
  have hP0 : P ≠ 0 := fun hz ↦ by rw [hz, natDegree_zero] at hdeg; omega
  have hlead : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hP_lin : P = C P.leadingCoeff * X + C (P.coeff 0) := by
    ext j
    rcases Nat.lt_trichotomy j 1 with hj0 | rfl | hj
    · obtain rfl : j = 0 := by omega
      simp
    · simp [Polynomial.leadingCoeff, hdeg]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hj)]
      simp only [coeff_add, coeff_C_mul, coeff_X_of_ne_one hj.ne', mul_zero, coeff_C]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
      ring
  have hr_eq : P.roots = {-(P.leadingCoeff⁻¹ * P.coeff 0)} := by
    conv_lhs => rw [hP_lin]
    exact Polynomial.roots_C_mul_X_add_C (P.coeff 0) hlead
  have hrat := typeIB_nextCoeff_div_leadingCoeff hα hαν hν (n₁ := k) (n₂ := 2) (by norm_num)
    (by omega) hAB
  have hPdeg_pos : 0 < (scaledTypeIBPoly B k 2).natDegree := by
    change 0 < P.natDegree; omega
  rw [Polynomial.nextCoeff_of_natDegree_pos hPdeg_pos, hdeg, Nat.sub_self] at hrat
  have hsim : -(P.leadingCoeff⁻¹ * P.coeff 0) =
      ((ν + 1) * (α + ν + 1)) / (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) + α + ν)) := by
    rw [show -(P.leadingCoeff⁻¹ * P.coeff 0) = -(P.coeff 0 / P.leadingCoeff) by ring, hrat,
      neg_neg]
    have hsum : ((k + 2 * 2 : ℕ) : ℝ) + α + ν - 2 = ((k + 2 : ℕ) : ℝ) + α + ν := by
      push_cast; ring
    rw [hsum]
    norm_num
    ring
  rwa [hsim] at hr_eq

/-- At `(q₁, q₂) = (1, 0)` with `n₂ = 2`, the empirical zero measures of `B_{k, 2}(-(k + 2) x)`
converge weakly to `Measure.dirac 0`. -/
theorem tendsto_rootsEmpiricalProbMeasure_typeIB_one_zero {α ν : ℝ} (hα : -1 < α)
    (hαν : -1 < α + ν) (hν : ∀ k : ℤ, ν ≠ k) (A B : ℕ → ℝ[X])
    (hAB : ∀ k, 1 ≤ k → IsNormalizedTypeIMOP α ν k 2 (A k) (B k)) :
    Tendsto (fun k : ℕ ↦ rootsEmpiricalProbMeasure (scaledTypeIBPoly (B k) k 2))
      atTop (𝓝 (Measure.dirac (0 : ℝ)).toProbabilityMeasure) := by
  let r : ℕ → ℝ := fun k ↦
    ((ν + 1) * (α + ν + 1)) / (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) + α + ν))
  have hr0 : Tendsto r atTop (𝓝 0) := by
    have hk_cast : Tendsto (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2)
    have hden1 : Tendsto (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) + α + ν) atTop atTop := by
      have h1 : Tendsto (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) + (α + ν)) atTop atTop :=
        hk_cast.atTop_add tendsto_const_nhds
      simpa [add_assoc] using h1
    have hden : Tendsto (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) + α + ν))
        atTop atTop :=
      hk_cast.atTop_mul_atTop₀ hden1
    exact tendsto_const_nhds.div_atTop hden
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hev : ∀ᶠ k in atTop,
      ∫ x : ℝ, f x ∂(rootsEmpiricalProbMeasure (scaledTypeIBPoly (B k) k 2) : Measure ℝ) =
        f (r k) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [coe_rootsEmpiricalProbMeasure,
      rootsEmpiricalMeasure_of_roots_eq_singleton
        (typeIB_scaled_roots_n2_eq hα hαν hν hk (hAB k hk)),
      integral_dirac]
  have hlim := f.continuous.continuousAt.tendsto.comp hr0
  simpa [Function.comp_def] using hlim.congr' (hev.mono fun _ h ↦ h.symm)

/-- **Statement-discrepancy refutation at `(q₁, q₂) = (1, 0)`**: the empirical zero measures of
`B_{k, 2}(-(k + 2) x)` do NOT converge weakly to `azdProbMeasure` (`marchenkoPastur 1`). -/
theorem not_tendsto_rootsEmpiricalProbMeasure_typeIB_one_zero {α ν : ℝ} (hα : -1 < α)
    (hαν : -1 < α + ν) (hν : ∀ k : ℤ, ν ≠ k) (A B : ℕ → ℝ[X])
    (hAB : ∀ k, 1 ≤ k → IsNormalizedTypeIMOP α ν k 2 (A k) (B k)) :
    ¬ Tendsto (fun k : ℕ ↦ rootsEmpiricalProbMeasure (scaledTypeIBPoly (B k) k 2))
      atTop (𝓝 (azdProbMeasure (q₁ := 1) (q₂ := 0) le_rfl (by norm_num) (by norm_num))) := by
  intro hlim
  have hdirac := tendsto_rootsEmpiricalProbMeasure_typeIB_one_zero hα hαν hν A B hAB
  have heq : (Measure.dirac (0 : ℝ)).toProbabilityMeasure =
      azdProbMeasure (q₁ := 1) (q₂ := 0) le_rfl (by norm_num) (by norm_num) :=
    tendsto_nhds_unique hdirac hlim
  have hmeas := congrArg (fun (μ : ProbabilityMeasure ℝ) ↦ (μ : Measure ℝ) {0}) heq
  rw [Measure.coe_toProbabilityMeasure, coe_azdProbMeasure, azdMeasure_one_zero_eq_marchenkoPastur,
    TauCeti.Probability.marchenkoPastur_singleton_zero 1, Measure.dirac_apply' _
      (measurableSet_singleton 0)] at hmeas
  simp at hmeas

/-- Concrete unconditional counterexample witness refuting convergence to `azdProbMeasure` at
`(q₁, q₂) = (1, 0)`. -/
theorem exists_counterexample_typeIB_not_tendsto_azdMeasure_one_zero :
    ∃ (α ν : ℝ) (_ : -1 < α) (_ : -1 < α + ν) (_ : ∀ k : ℤ, ν ≠ k) (A B : ℕ → ℝ[X]),
      (∀ k, 1 ≤ k → IsNormalizedTypeIMOP α ν k 2 (A k) (B k)) ∧
      Tendsto (fun k : ℕ ↦ rootsEmpiricalProbMeasure (scaledTypeIBPoly (B k) k 2))
        atTop (𝓝 (Measure.dirac (0 : ℝ)).toProbabilityMeasure) ∧
      ¬ Tendsto (fun k : ℕ ↦ rootsEmpiricalProbMeasure (scaledTypeIBPoly (B k) k 2))
        atTop (𝓝 (azdProbMeasure (q₁ := 1) (q₂ := 0) le_rfl (by norm_num) (by norm_num))) := by
  have hα : (-1 : ℝ) < 0 := by norm_num
  have hαν : (-1 : ℝ) < 0 + (1 / 2 : ℝ) := by norm_num
  have hνZ : ∀ k : ℤ, (1 / 2 : ℝ) ≠ k := fun k h ↦ by
    have h2 : (1 : ℤ) = 2 * k := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * (k : ℝ))
    omega
  have hν_nat : ∀ k : ℕ, (1 / 2 : ℝ) ≠ -((k + 1 : ℕ) : ℝ) := fun k h ↦
    hνZ (-((k + 1 : ℕ) : ℤ)) (by simpa using h)
  have hex : ∀ k : ℕ, 1 ≤ k → ∃ p : ℝ[X] × ℝ[X], IsNormalizedTypeIMOP 0 (1 / 2) k 2 p.1 p.2 :=
    fun k hk ↦ by
      obtain ⟨p, hp, -⟩ := existsUnique_isNormalizedTypeIMOP hα hαν hν_nat (n := k) (m := 2)
        (by omega) (by omega)
      exact ⟨p, hp⟩
  choose p hp using hex
  let A : ℕ → ℝ[X] := fun k ↦ if h : 1 ≤ k then (p k h).1 else 0
  let B : ℕ → ℝ[X] := fun k ↦ if h : 1 ≤ k then (p k h).2 else 0
  have hAB : ∀ k, 1 ≤ k → IsNormalizedTypeIMOP 0 (1 / 2) k 2 (A k) (B k) := fun k hk ↦ by
    simpa [A, B, hk] using hp k hk
  exact ⟨0, 1 / 2, hα, hαν, hνZ, A, B, hAB,
    tendsto_rootsEmpiricalProbMeasure_typeIB_one_zero hα hαν hνZ A B hAB,
    not_tendsto_rootsEmpiricalProbMeasure_typeIB_one_zero hα hαν hνZ A B hAB⟩

/-- **First-moment discrepancy**: for every `0 ≤ q₂ ≤ 1 / 2` with `q₁ + q₂ = 1`, the asymptotic
Vieta mean zero `q₂ ^ 2 / (1 + q₂)` of `B_{n₁, n₂}(-n x)` differs strictly from the first moment
`∫ x, x ∂azdMeasure q₁ q₂ = 1 / (1 + q₂)` of `azdMeasure q₁ q₂`. -/
theorem typeIB_mean_zero_ne_azdMeasure_mean {q₁ q₂ : ℝ} (hq₂ : 0 ≤ q₂) (hq₂le : q₂ ≤ 1 / 2)
    (hq : q₁ + q₂ = 1) :
    q₂ ^ 2 / (1 + q₂) ≠ ∫ x : ℝ, x ∂azdMeasure q₁ q₂ := by
  rw [integral_id_azdMeasure hq₂ hq₂le hq]
  intro heq
  have hpos : (0 : ℝ) < 1 + q₂ := by linarith
  have hsq : q₂ ^ 2 = 1 := by
    have := congrArg (· * (1 + q₂)) heq
    rwa [div_mul_cancel₀ _ hpos.ne', div_mul_cancel₀ _ hpos.ne'] at this
  nlinarith

private lemma coeff_hgPoly {p q : ℕ} (d : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ) (r : ℕ) :
    (hgPoly d a b).coeff r =
      if r ≤ d then Hypergeometric.generalizedCoeff a b 1 r else 0 := by
  rw [hgPoly_def, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  split_ifs with hr
  · rw [sum_eq_single r (fun k _ hkr ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hkr)
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

private lemma typeIIDiffOp_genLaguerre_eq_const_mul_hgPoly {α ν : ℝ} (hν_gt : -1 < ν)
    (hαν : -1 < α + ν) {n₁ n₂ : ℕ} (hm : 2 ≤ n₂) :
    typeIIDiffOp (α + ν) (n₁ + n₂ - 1) (genLaguerre ℝ ν (n₂ - 1)) =
      C (((ascPochhammer ℝ (n₂ - 1)).eval (ν + 1) *
          (ascPochhammer ℝ (n₁ + n₂ - 1)).eval (α + ν + 1)) /
          (((n₂ - 1).factorial : ℝ))) *
        hgPoly (n₂ - 1) ![-(n₂ : ℝ) + 1, ((n₁ + n₂ : ℕ) : ℝ) + α + ν] ![ν + 1, α + ν + 1] := by
  set d : ℕ := n₂ - 1
  set N : ℕ := n₁ + n₂
  have hν_ne : ∀ k : ℕ, ν + 1 + (k : ℝ) ≠ 0 := fun k ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hL : genLaguerre ℝ ν d =
      C ((ascPochhammer ℝ d).eval (ν + 1) / (d.factorial : ℝ)) *
        hgPoly d ![-(d : ℝ)] ![ν + 1] := by
    refine Polynomial.funext fun x ↦ ?_
    rw [genLaguerre_eq_1F1 ν d hν_ne x, eval_mul, eval_C, eval_hgPoly_eq_terminatingGeneralized]
  ext r
  rw [coeff_typeIIDiffOp, hL, coeff_C_mul, coeff_C_mul, coeff_hgPoly, coeff_hgPoly]
  split_ifs with hr
  · rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
      Fin.prod_univ_one, Fin.prod_univ_one, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
    have ha0 : -(n₂ : ℝ) + 1 = -(d : ℝ) := by
      dsimp only [d]; rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    have hcomm : (ascPochhammer ℝ (N - 1)).eval ((r : ℝ) + (α + ν) + 1) *
        (ascPochhammer ℝ r).eval (α + ν + 1) =
        (ascPochhammer ℝ (N - 1)).eval (α + ν + 1) *
        (ascPochhammer ℝ r).eval ((N : ℝ) + α + ν) := by
      have hadd : ∀ u v : ℕ, (ascPochhammer ℝ (u + v)).eval (α + ν + 1) =
          (ascPochhammer ℝ u).eval (α + ν + 1) *
          (ascPochhammer ℝ v).eval (α + ν + 1 + (u : ℝ)) := fun u v ↦ by
        rw [← ascPochhammer_mul, eval_mul, eval_comp, eval_add, eval_X, eval_natCast]
      have h1 := hadd r (N - 1)
      have h2 := hadd (N - 1) r
      rw [add_comm r (N - 1)] at h1
      have harg1 : α + ν + 1 + (r : ℝ) = (r : ℝ) + (α + ν) + 1 := by ring
      have harg2 : α + ν + 1 + ((N - 1 : ℕ) : ℝ) = (N : ℝ) + α + ν := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
      rw [harg1] at h1
      rw [harg2] at h2
      linarith
    have hdf : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
    have hrf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
    have hq0 : (ascPochhammer ℝ r).eval (ν + 1) ≠ 0 :=
      (ascPochhammer_pos r (ν + 1) (by linarith)).ne'
    have hq1 : (ascPochhammer ℝ r).eval (α + ν + 1) ≠ 0 :=
      (ascPochhammer_pos r (α + ν + 1) (by linarith)).ne'
    rw [ha0]
    field_simp [hdf, hrf, hq0, hq1]
    linear_combination
      (ascPochhammer ℝ d).eval (ν + 1) * (ascPochhammer ℝ r).eval (-(d : ℝ)) * hcomm
  · simp

/-- **Laguerre differential-operator identity for `scaledTypeIBPoly`**: under `-1 < α`, `-1 < ν`,
`-1 < α + ν`, `ν ∉ ℤ`, and `2 ≤ n₂ ≤ n₁ + 1`, `B_{n₁, n₂}(-(n₁ + n₂) x)` is a nonzero scalar
multiple of
`(typeIIDiffOp (α + ν) (n₁ + n₂ - 1) (genLaguerre ℝ ν (n₂ - 1))).comp (C (n₁ + n₂) * X)`. -/
theorem scaledTypeIBPoly_eq_const_mul_typeIIDiffOp_genLaguerre {α ν : ℝ} (hα : -1 < α)
    (hν_gt : -1 < ν) (hαν : -1 < α + ν) (hν : ∀ k : ℤ, ν ≠ k) {n₁ n₂ : ℕ} (hm : 2 ≤ n₂)
    (hmn : n₂ ≤ n₁ + 1) {A B : ℝ[X]} (hAB : IsNormalizedTypeIMOP α ν n₁ n₂ A B) :
    ∃ c : ℝ, c ≠ 0 ∧ scaledTypeIBPoly B n₁ n₂ =
      C c * (typeIIDiffOp (α + ν) (n₁ + n₂ - 1) (genLaguerre ℝ ν (n₂ - 1))).comp
        (C (((n₁ + n₂ : ℕ) : ℝ)) * X) := by
  set c₀ : ℝ :=
    ((ascPochhammer ℝ (n₂ - 1)).eval (ν + 1) *
      (ascPochhammer ℝ (n₁ + n₂ - 1)).eval (α + ν + 1)) / (((n₂ - 1).factorial : ℝ))
  have hc₀_pos : 0 < c₀ := by
    have h1 : 0 < (ascPochhammer ℝ (n₂ - 1)).eval (ν + 1) :=
      ascPochhammer_pos (n₂ - 1) (ν + 1) (by linarith)
    have h2 : 0 < (ascPochhammer ℝ (n₁ + n₂ - 1)).eval (α + ν + 1) :=
      ascPochhammer_pos (n₁ + n₂ - 1) (α + ν + 1) (by linarith)
    have h3 : (0 : ℝ) < (((n₂ - 1).factorial : ℝ)) :=
      Nat.cast_pos.mpr (n₂ - 1).factorial_pos
    exact div_pos (mul_pos h1 h2) h3
  have hB0 : B.eval 0 ≠ 0 := typeIB_eval_zero_ne_zero hα hαν hν hm hmn hAB
  have htypeI := ((IsNormalizedTypeIMOP_def α ν n₁ n₂ A B).mp hAB).1
  have hB_eq := scaledTypeIBPoly_eq_hgPoly hα hαν hν (by omega) hmn htypeI
  have hQ_eq := typeIIDiffOp_genLaguerre_eq_const_mul_hgPoly hν_gt hαν (n₁ := n₁) hm
  refine ⟨B.eval 0 * c₀⁻¹, mul_ne_zero hB0 (inv_ne_zero hc₀_pos.ne'), ?_⟩
  rw [hQ_eq, mul_comp, C_comp, ← mul_assoc, ← map_mul, mul_assoc, inv_mul_cancel₀ hc₀_pos.ne',
    mul_one]
  exact hB_eq

/-- Under the standing parameters `-1 < α`, `-1 < ν`, `-1 < α + ν`, `ν ∉ ℤ`, and
`2 ≤ n₂ ≤ n₁ + 1`, `scaledTypeIBPoly B n₁ n₂` splits completely over `ℝ`. -/
theorem splits_scaledTypeIBPoly {α ν : ℝ} (hα : -1 < α) (hν_gt : -1 < ν) (hαν : -1 < α + ν)
    (hν : ∀ k : ℤ, ν ≠ k) {n₁ n₂ : ℕ} (hm : 2 ≤ n₂) (hmn : n₂ ≤ n₁ + 1) {A B : ℝ[X]}
    (hAB : IsNormalizedTypeIMOP α ν n₁ n₂ A B) :
    (scaledTypeIBPoly B n₁ n₂).Splits := by
  obtain ⟨c, -, heq⟩ := scaledTypeIBPoly_eq_const_mul_typeIIDiffOp_genLaguerre hα hν_gt hαν hν
    hm hmn hAB
  rw [heq]
  have hN_ne : (((n₁ + n₂ : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdeg : (C (((n₁ + n₂ : ℕ) : ℝ)) * X).degree ≤ 1 := by
    rw [Polynomial.degree_C_mul_X hN_ne]
  exact (Polynomial.Splits.C c).mul
    ((splits_typeIIDiffOp_genLaguerre hν_gt hαν (n₂ - 1) (n₁ + n₂ - 1)).comp_of_degree_le_one
      hdeg)

private lemma mul_mem_roots_typeIIDiffOp_of_mem_roots_scaledTypeIBPoly {α ν : ℝ} (hα : -1 < α)
    (hν_gt : -1 < ν) (hαν : -1 < α + ν) (hν : ∀ k : ℤ, ν ≠ k) {n₁ n₂ : ℕ} (hm : 2 ≤ n₂)
    (hmn : n₂ ≤ n₁ + 1) {A B : ℝ[X]} (hAB : IsNormalizedTypeIMOP α ν n₁ n₂ A B) {r : ℝ}
    (hr : r ∈ (scaledTypeIBPoly B n₁ n₂).roots) :
    ((n₁ + n₂ : ℕ) : ℝ) * r ∈
      (typeIIDiffOp (α + ν) (n₁ + n₂ - 1) (genLaguerre ℝ ν (n₂ - 1))).roots := by
  obtain ⟨c, hc, heq⟩ := scaledTypeIBPoly_eq_const_mul_typeIIDiffOp_genLaguerre hα hν_gt hαν hν
    hm hmn hAB
  set Q := typeIIDiffOp (α + ν) (n₁ + n₂ - 1) (genLaguerre ℝ ν (n₂ - 1))
  rw [heq, Polynomial.roots_C_mul _ hc] at hr
  have hcomp_ne : Q.comp (C (((n₁ + n₂ : ℕ) : ℝ)) * X) ≠ 0 := fun h0 ↦ by
    rw [h0, roots_zero] at hr
    exact Multiset.notMem_zero r hr
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hcomp_ne (by simp [h0])
  have heval : Q.eval (((n₁ + n₂ : ℕ) : ℝ) * r) = 0 := by
    have h := (Polynomial.mem_roots hcomp_ne).mp hr
    simpa [IsRoot.def, eval_comp, eval_mul, eval_C, eval_X] using h
  exact (Polynomial.mem_roots hQ_ne).mpr heval

/-- Under `-1 < α`, `-1 < ν`, `-1 < α + ν`, `ν ∉ ℤ`, and `2 ≤ n₂ ≤ n₁ + 1`, every real root of
`scaledTypeIBPoly B n₁ n₂` is strictly positive. -/
theorem pos_of_mem_roots_scaledTypeIBPoly {α ν : ℝ} (hα : -1 < α) (hν_gt : -1 < ν)
    (hαν : -1 < α + ν) (hν : ∀ k : ℤ, ν ≠ k) {n₁ n₂ : ℕ} (hm : 2 ≤ n₂) (hmn : n₂ ≤ n₁ + 1)
    {A B : ℝ[X]} (hAB : IsNormalizedTypeIMOP α ν n₁ n₂ A B) {r : ℝ}
    (hr : r ∈ (scaledTypeIBPoly B n₁ n₂).roots) : 0 < r := by
  have hNr := pos_of_mem_roots_typeIIDiffOp_genLaguerre hν_gt hαν (n₂ - 1) (n₁ + n₂ - 1)
    (mul_mem_roots_typeIIDiffOp_of_mem_roots_scaledTypeIBPoly hα hν_gt hαν hν hm hmn hAB hr)
  have hN_pos : (0 : ℝ) < ((n₁ + n₂ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n₁ + n₂)
  exact pos_of_mul_pos_right hNr hN_pos.le

/-- Under `-1 < α`, `-1 < ν`, `-1 < α + ν`, `ν ∉ ℤ`, and `2 ≤ n₂ ≤ n₁ + 1`, every real root of
`scaledTypeIBPoly B n₁ n₂` is bounded above by `(4 * (n₂ - 1) + 2 * ν + 2) / (n₁ + n₂)`. -/
theorem le_of_mem_roots_scaledTypeIBPoly {α ν : ℝ} (hα : -1 < α) (hν_gt : -1 < ν)
    (hαν : -1 < α + ν) (hν : ∀ k : ℤ, ν ≠ k) {n₁ n₂ : ℕ} (hm : 2 ≤ n₂) (hmn : n₂ ≤ n₁ + 1)
    {A B : ℝ[X]} (hAB : IsNormalizedTypeIMOP α ν n₁ n₂ A B) {r : ℝ}
    (hr : r ∈ (scaledTypeIBPoly B n₁ n₂).roots) :
    r ≤ (4 * ((n₂ - 1 : ℕ) : ℝ) + 2 * ν + 2) / ((n₁ + n₂ : ℕ) : ℝ) := by
  have hNr := le_of_mem_roots_typeIIDiffOp_genLaguerre hν_gt hαν (by omega : 1 ≤ n₂ - 1)
    (n₁ + n₂ - 1)
    (mul_mem_roots_typeIIDiffOp_of_mem_roots_scaledTypeIBPoly hα hν_gt hαν hν hm hmn hAB hr)
  have hN_pos : (0 : ℝ) < ((n₁ + n₂ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n₁ + n₂)
  rw [le_div_iff₀ hN_pos, mul_comm]
  exact hNr

/-- **Unconditional real-root weak-limit refutation (`0 < q₂ ≤ 1 / 2`)**: under the standing
Nikishin hypotheses `-1 < α`, `-1 < ν`, `-1 < α + ν`, `ν ∉ ℤ`, the empirical zero measures of
`scaledTypeIBPoly (B k) (nSeq k).1 (nSeq k).2` cannot converge weakly to
`azdProbMeasure hq₂.le hq₂le hq`. -/
theorem not_tendsto_rootsEmpiricalProbMeasure_typeIB_of_pos {α ν q₁ q₂ : ℝ}
    (hα : -1 < α) (hν_gt : -1 < ν) (hαν : -1 < α + ν) (hν : ∀ k : ℤ, ν ≠ k)
    (hq₂ : 0 < q₂) (hq₂le : q₂ ≤ 1 / 2) (hq : q₁ + q₂ = 1) (nSeq : ℕ → ℕ × ℕ)
    (hN : Tendsto (fun k ↦ (nSeq k).1 + (nSeq k).2) atTop atTop)
    (hq₂_lim : Tendsto (fun k ↦ ((nSeq k).2 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ))
      atTop (𝓝 q₂))
    (hm2 : ∀ᶠ k in atTop, 2 ≤ (nSeq k).2)
    (hmn : ∀ᶠ k in atTop, (nSeq k).2 ≤ (nSeq k).1 + 1)
    (A B : ℕ → ℝ[X])
    (hAB : ∀ k, IsNormalizedTypeIMOP α ν (nSeq k).1 (nSeq k).2 (A k) (B k)) :
    ¬ Tendsto (fun k ↦ rootsEmpiricalProbMeasure (scaledTypeIBPoly (B k) (nSeq k).1 (nSeq k).2))
      atTop (𝓝 (azdProbMeasure hq₂.le hq₂le hq)) := by
  intro hlim
  set M : ℝ := 6
  let φ : ℝ →ᵇ ℝ :=
    ⟨⟨fun x ↦ max (-M) (min x M), by fun_prop⟩, 2 * M, fun x y ↦ by
      rw [Real.dist_eq, abs_sub_le_iff]
      constructor <;> linarith [le_max_left (-M) (min x M),
        max_le (by linarith : -M ≤ M) (min_le_right x M),
        le_max_left (-M) (min y M),
        max_le (by linarith : -M ≤ M) (min_le_right y M)]⟩
  have hφ_eq : ∀ x ∈ Set.Icc (-M) M, φ x = x := fun x hx ↦ by
    change max (-M) (min x M) = x
    rw [min_eq_left hx.2, max_eq_right hx.1]
  have hφ_lim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) φ
  have hazd_int :
      ∫ x : ℝ, φ x ∂(azdProbMeasure hq₂.le hq₂le hq : Measure ℝ) =
        ∫ x : ℝ, x ∂azdMeasure q₁ q₂ := by
    rw [coe_azdProbMeasure]
    exact integral_eq_integral_azdMeasure_of_eqOn fun x hx ↦
      hφ_eq x ⟨by linarith [hx.1],
        hx.2.le.trans ((azdUpperEndpoint_le_four hq₂.le hq).trans (by norm_num [M]))⟩
  rw [hazd_int, integral_id_azdMeasure hq₂.le hq₂le hq] at hφ_lim
  have hN_large : ∀ᶠ k in atTop, 2 * ν + 2 ≤ (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hN).eventually (eventually_ge_atTop (2 * ν + 2))
  have hev_mean : ∀ᶠ k in atTop,
      ∫ x : ℝ, φ x ∂(rootsEmpiricalProbMeasure
        (scaledTypeIBPoly (B k) (nSeq k).1 (nSeq k).2) : Measure ℝ) =
      (((scaledTypeIBPoly (B k) (nSeq k).1 (nSeq k).2).map Complex.ofRealHom).roots.sum /
        (((nSeq k).2 - 1 : ℕ) : ℂ)).re := by
    filter_upwards [hm2, hmn, hN_large] with k hmk hmnk hNk
    set P := scaledTypeIBPoly (B k) (nSeq k).1 (nSeq k).2
    have hsp : P.Splits := splits_scaledTypeIBPoly hα hν_gt hαν hν hmk hmnk (hAB k)
    have hdeg : P.natDegree = (nSeq k).2 - 1 :=
      natDegree_scaledTypeIBPoly hα hαν (by omega) hmnk (hAB k)
    have hcard : P.roots.card = (nSeq k).2 - 1 := by
      rw [← hdeg]; exact Polynomial.splits_iff_card_roots.mp hsp
    have hP0 : P ≠ 0 := fun hz ↦ by rw [hz, natDegree_zero] at hdeg; omega
    have hlead : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
    have hvietaR := hsp.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
    have hvietaC :=
      (IsAlgClosed.splits (P.map Complex.ofRealHom)).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
    rw [Polynomial.nextCoeff_map Complex.ofReal_injective,
      Polynomial.leadingCoeff_map_of_injective Complex.ofReal_injective] at hvietaC
    simp only [Complex.ofRealHom_eq_coe] at hvietaC
    have hleadC : ((P.leadingCoeff : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlead
    have hsum_eq : (P.map Complex.ofRealHom).roots.sum = ((P.roots.sum : ℝ) : ℂ) := by
      apply mul_left_cancel₀ (neg_ne_zero.mpr hleadC)
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← hvietaR, hvietaC, Complex.ofReal_neg]
    have hcongr : ∫ x : ℝ, φ x ∂(rootsEmpiricalProbMeasure P : Measure ℝ) =
        ∫ x : ℝ, x ∂rootsEmpiricalMeasure P := by
      rw [coe_rootsEmpiricalProbMeasure]
      refine integral_congr_ae ?_
      have hms : MeasurableSet {x : ℝ | ¬φ x = x} :=
        (isClosed_eq φ.continuous continuous_id).isOpen_compl.measurableSet
      rw [Filter.EventuallyEq, ae_iff, rootsEmpiricalMeasure_def,
        ite_eq_right_iff.mpr (by omega), smul_apply, smul_eq_mul,
        multiset_map_dirac_sum_apply _ hms]
      have h0 : (P.roots.map fun r ↦ Measure.dirac r {x | ¬φ x = x}).sum = 0 := by
        rw [Multiset.sum_eq_zero_iff]
        intro a ha
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ha
        rw [Measure.dirac_apply' _ hms]
        have hr_pos := pos_of_mem_roots_scaledTypeIBPoly hα hν_gt hαν hν hmk hmnk (hAB k) hr
        have hr_le := le_of_mem_roots_scaledTypeIBPoly hα hν_gt hαν hν hmk hmnk (hAB k) hr
        have hN_pos : (0 : ℝ) < (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < (nSeq k).1 + (nSeq k).2)
        have hd_le_N : (((nSeq k).2 - 1 : ℕ) : ℝ) ≤ (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : (nSeq k).2 - 1 ≤ (nSeq k).1 + (nSeq k).2)
        have hr_le5 : r ≤ 5 := hr_le.trans ((div_le_iff₀ hN_pos).mpr (by linarith))
        have hrM : r ∈ Set.Icc (-M) M := ⟨by linarith, by linarith⟩
        have hrn : r ∉ {x : ℝ | ¬φ x = x} := not_not.mpr (hφ_eq r hrM)
        rw [Set.indicator_of_notMem hrn]
      rw [h0, mul_zero]
    rw [hcongr, integral_id_rootsEmpiricalMeasure (by omega), hcard, hsum_eq,
      ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  have hC_lim := (Complex.continuous_re.tendsto _).comp
    (tendsto_typeIB_scaled_root_mean hα hαν hν hq₂.le nSeq hN hq₂_lim hm2 hmn A B hAB)
  have hre_lim : Tendsto (fun k ↦
      ∫ x : ℝ, φ x ∂(rootsEmpiricalProbMeasure
        (scaledTypeIBPoly (B k) (nSeq k).1 (nSeq k).2) : Measure ℝ))
      atTop (𝓝 (q₂ ^ 2 / (1 + q₂))) := by
    rw [show q₂ ^ 2 / (1 + q₂) = ((q₂ ^ 2 / (1 + q₂) : ℝ) : ℂ).re from (Complex.ofReal_re _).symm]
    exact hC_lim.congr' (hev_mean.mono fun _ h ↦ h.symm)
  have heq := tendsto_nhds_unique hre_lim hφ_lim
  exact typeIB_mean_zero_ne_azdMeasure_mean hq₂.le hq₂le hq
    (heq.trans (integral_id_azdMeasure hq₂.le hq₂le hq).symm)

/-- Concrete unconditional counterexample witness refuting convergence of the real-root empirical
measures of `scaledTypeIBPoly` to `azdProbMeasure` at `(q₁, q₂) = (1 / 2, 1 / 2)` with
`α = 0`, `ν = 1 / 2`, and `nSeq k = (k + 2, k + 2)`. -/
theorem exists_counterexample_typeIB_not_tendsto_azdMeasure_half :
    ∃ (α ν : ℝ) (_ : -1 < α) (_ : -1 < ν) (_ : -1 < α + ν) (_ : ∀ k : ℤ, ν ≠ k)
      (A B : ℕ → ℝ[X]),
      (∀ k, IsNormalizedTypeIMOP α ν (k + 2) (k + 2) (A k) (B k)) ∧
      ¬ Tendsto (fun k ↦ rootsEmpiricalProbMeasure (scaledTypeIBPoly (B k) (k + 2) (k + 2)))
        atTop
        (𝓝 (azdProbMeasure (q₁ := 1 / 2) (q₂ := 1 / 2)
          (by norm_num) (by norm_num) (by norm_num))) := by
  have hα : (-1 : ℝ) < 0 := by norm_num
  have hν_gt : (-1 : ℝ) < (1 / 2 : ℝ) := by norm_num
  have hαν : (-1 : ℝ) < 0 + (1 / 2 : ℝ) := by norm_num
  have hνZ : ∀ k : ℤ, (1 / 2 : ℝ) ≠ k := fun k h ↦ by
    have h2 : (1 : ℤ) = 2 * k := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * (k : ℝ))
    omega
  have hν_nat : ∀ k : ℕ, (1 / 2 : ℝ) ≠ -((k + 1 : ℕ) : ℝ) := fun k h ↦
    hνZ (-((k + 1 : ℕ) : ℤ)) (by simpa using h)
  have hex : ∀ k : ℕ, ∃ p : ℝ[X] × ℝ[X],
      IsNormalizedTypeIMOP 0 (1 / 2) (k + 2) (k + 2) p.1 p.2 := fun k ↦ by
    obtain ⟨p, hp, -⟩ := existsUnique_isNormalizedTypeIMOP hα hαν hν_nat (n := k + 2) (m := k + 2)
      (by omega) (by omega)
    exact ⟨p, hp⟩
  choose p hp using hex
  let A : ℕ → ℝ[X] := fun k ↦ (p k).1
  let B : ℕ → ℝ[X] := fun k ↦ (p k).2
  have hAB : ∀ k, IsNormalizedTypeIMOP 0 (1 / 2) (k + 2) (k + 2) (A k) (B k) := hp
  have hN : Tendsto (fun k : ℕ ↦ (k + 2) + (k + 2)) atTop atTop :=
    Filter.tendsto_atTop_mono (fun k ↦ by change k ≤ (k + 2) + (k + 2); omega) tendsto_id
  have hq₂_lim : Tendsto (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) / ((((k + 2) + (k + 2) : ℕ) : ℝ)))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    refine tendsto_const_nhds.congr fun k ↦ ?_
    have hk_ne : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hk_ne]
    ring
  refine ⟨0, 1 / 2, hα, hν_gt, hαν, hνZ, A, B, hAB, ?_⟩
  exact not_tendsto_rootsEmpiricalProbMeasure_typeIB_of_pos hα hν_gt hαν hνZ (q₁ := 1 / 2)
    (q₂ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (fun k ↦ (k + 2, k + 2)) hN hq₂_lim
    (Eventually.of_forall fun k ↦ by omega) (Eventually.of_forall fun k ↦ by omega) A B hAB

/-- For `n₂ = 2` and `1 ≤ k`, the degree-`1` polynomial `B_{k, 2}(-(k + 2) x)` splits over `ℝ`. -/
theorem splits_scaledTypeIBPoly_n2_eq {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    (hν : ∀ k : ℤ, ν ≠ k) {k : ℕ} (hk : 1 ≤ k) {A B : ℝ[X]}
    (hAB : IsNormalizedTypeIMOP α ν k 2 A B) :
    (scaledTypeIBPoly B k 2).Splits := by
  rw [Polynomial.splits_iff_card_roots,
    typeIB_scaled_roots_n2_eq hα hαν hν hk hAB, Multiset.card_singleton,
    natDegree_scaledTypeIBPoly hα hαν (by norm_num) (by omega) hAB]

/-- Explicit real-splitting and uniform root-bound witness in the limiting regime
`(q₁, q₂) = (1, 0)` along `nSeq k = (k + 1, 2)` with `R = |ν + 1| * |α + ν + 1| + 1` (valid
without requiring `-1 < ν`). -/
theorem exists_splits_bdd_witness_typeIB_one_zero {α ν : ℝ} (hα : -1 < α)
    (hαν : -1 < α + ν) (hν : ∀ k : ℤ, ν ≠ k) (A B : ℕ → ℝ[X])
    (hAB : ∀ k, 1 ≤ k → IsNormalizedTypeIMOP α ν k 2 (A k) (B k)) :
    ∃ R : ℝ,
      (∀ᶠ k in atTop, (scaledTypeIBPoly (B (k + 1)) (k + 1) 2).Splits) ∧
      (∀ᶠ k in atTop, ∀ r ∈ (scaledTypeIBPoly (B (k + 1)) (k + 1) 2).roots,
        r ∈ Set.Icc (-R) R) := by
  refine ⟨|ν + 1| * |α + ν + 1| + 1,
    Eventually.of_forall fun k ↦ splits_scaledTypeIBPoly_n2_eq hα hαν hν (by omega)
      (hAB (k + 1) (by omega)), ?_⟩
  refine Eventually.of_forall fun k r hr ↦ ?_
  rw [typeIB_scaled_roots_n2_eq hα hαν hν (by omega) (hAB (k + 1) (by omega)),
    Multiset.mem_singleton] at hr
  subst hr
  set d₁ : ℝ := ((k + 1 + 2 : ℕ) : ℝ)
  set d₂ : ℝ := d₁ + α + ν
  have hd₁ : 1 ≤ d₁ := by dsimp only [d₁]; exact_mod_cast (by omega : 1 ≤ k + 1 + 2)
  have hd₂ : 1 ≤ d₂ := by
    have : (3 : ℝ) ≤ d₁ := by dsimp only [d₁]; exact_mod_cast (by omega : 3 ≤ k + 1 + 2)
    dsimp only [d₂]; linarith
  have hden_ge : 1 ≤ d₁ * d₂ := by nlinarith
  have hden_pos : 0 < d₁ * d₂ := by linarith
  set r₀ : ℝ := ((ν + 1) * (α + ν + 1)) / (d₁ * d₂)
  have habs_le : |r₀| ≤ |ν + 1| * |α + ν + 1| + 1 := by
    dsimp only [r₀]
    rw [abs_div, abs_mul, abs_of_pos hden_pos]
    exact (div_le_self (by positivity) hden_ge).trans (by linarith)
  exact Set.mem_Icc.mpr ⟨by linarith [neg_abs_le r₀], (le_abs_self r₀).trans habs_le⟩

end TypeIBZeroAsymptotics
end Papers.arxiv_2211_04858
end
