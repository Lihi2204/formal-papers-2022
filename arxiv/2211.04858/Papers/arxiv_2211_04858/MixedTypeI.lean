module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Walter Van Assche, Thomas Wolfs, "Multiple orthogonal polynomials associated with the exponential
integral", arXiv:2211.04858, https://arxiv.org/abs/2211.04858 (Stud. Appl. Math. 151 (2023),
no. 2, 411-449, DOI: 10.1111/sapm.12608). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2211_04858.TypeI
public import Papers.arxiv_2211_04858.TypeIConvolution

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fintype.Sum
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Mixed Type Multiple Orthogonal Polynomials (First Family): Convolution and Rodrigues Formula

Formalizes Section 4.1.1 of Walter Van Assche and Thomas Wolfs, *"Multiple orthogonal polynomials
associated with the exponential integral"* (`arXiv:2211.04858`), proving every theorem under
standard Lean axioms:

1. **Core definitions**: `IsMixedTypeIMOP`, `mixedTypeIMellin`, and `mixedIConvFun`.
2. **Mellin transform, existence, proportionality, and uniqueness**: constructs `(A, B)` realizing
   `mixedTypeIMellin` for `n₂ ≤ n₁ + 1` and `n₁ + n₂ = m₁ + m₂ + 1`, proves proportionality of the
   Mellin transform of any `IsMixedTypeIMOP` pair when `α - β ∉ ℤ`, and proves uniqueness from the
   Mellin transform via `linearIndependent_exp_expIntegral_over_poly`.
3. **Mellin convolution representation (Line 886 discrepancy)**: evaluates `realMellin` of
   `mixedIConvFun` for `1 ≤ n₂`, identifies `typeIFun ν A B` with
   `(-1)^{m₁ + m₂} / (n₂ - 1)! * mixedIConvFun`, and refutes the literal `(-1)^{n₁ + n₂}` sign in
   the source paper.
4. **Rodrigues formula (Line 905 discrepancy)**: proves the nested Rodrigues formula
   `mixedTypeIFun_rodrigues` via `iteratedDeriv_pow_mul_exp_mul_expIntegral` and
   `laguerreRodriguesOp`, and refutes both the literal `(-1)^{n₁ + n₂}` sign and the omitted
   `(n₂ - 1)!` denominator factor in the source Rodrigues display.
5. **Canonical `MultipleOrthogonal` bridges**: connects the degenerate Type I (`m₂ = 0`) and
   Type II (`n₂ = 0`) regimes of `IsMixedTypeIMOP` to `Polynomial.IsTypeIMultipleOrthogonalOn`
   and `Polynomial.IsTypeIIMultipleOrthogonalOn` on `(0, ∞)`.

## Main declarations

* `IsMixedTypeIMOP`, `IsMixedTypeIMOP_def`, `mixedTypeIMellin`, `mixedTypeIMellin_def`,
  `mixedIConvFun`, `mixedIConvFun_def`, `mixedIConvFun_eq_integral_Ioi_one`.
* `exists_isMixedTypeIMOP_realMellin`, `realMellin_of_isMixedTypeIMOP`, `isMixedTypeIMOP_unique`.
* `continuousOn_mixedIConvFun`, `integrableOn_mixedIConvFun_mul_rpow`, `realMellin_mixedIConvFun`,
  `mixedTypeIFun_eq_mixedIConvFun`, `mixedI_conv_literal_counterexample`.
* `mixedTypeIFun_rodrigues`, `mixedI_rodrigues_literal_counterexample`,
  `mixedI_rodrigues_missing_factorial_counterexample`.
* `isTypeIMultipleOrthogonalOn_of_isMixedTypeIMOP_zero_right`,
  `isTypeIIMultipleOrthogonalOn_of_isMixedTypeIMOP_zero_left`.

## Source correspondence

Corresponds to `MOP_ExpInt_Rev.tex` (`arXiv:2211.04858`):
* Section 4.1, `\eqref{defF_MT}`–`\eqref{Mortho2}` (lines 829–837): `IsMixedTypeIMOP`, and
  degenerate Type I / Type II regimes (`m₂ = 0`, `n₂ = 0`, line 841):
  `isTypeIMultipleOrthogonalOn_of_isMixedTypeIMOP_zero_right`,
  `isTypeIIMultipleOrthogonalOn_of_isMixedTypeIMOP_zero_left`.
* Section 4.1.1, Lemma 4.1 `\label{mixedI_Mellin}` (lines 852–862):
  `mixedTypeIMellin`, `exists_isMixedTypeIMOP_realMellin`, `realMellin_of_isMixedTypeIMOP`,
  `isMixedTypeIMOP_unique`.
* Section 4.1.1, Theorem `\label{mixedI_conv}` (lines 881–894):
  `mixedIConvFun`, `realMellin_mixedIConvFun`, `mixedTypeIFun_eq_mixedIConvFun`,
  `mixedI_conv_literal_counterexample`.
* Section 4.1.1, Rodrigues Theorem (lines 903–917):
  `mixedTypeIFun_rodrigues`, `mixedI_rodrigues_literal_counterexample`,
  `mixedI_rodrigues_missing_factorial_counterexample`.

## Formalization notes

* Line 886 (`\label{mixedI_conv}`) prints prefactor `(-1)^{|\vec{n}|} / (n_2 - 1)!` instead of
  `(-1)^{|\vec{m}|} / (n_2 - 1)!` (because line 890 misquotes `LaguerreII_transf` with
  `(-1)^{|\vec{n}|}` instead of `(-1)^{|\vec{m}|}`). Since `|\vec{n}| = |\vec{m}| + 1`, the sign
  is opposite, refuted by `mixedI_conv_literal_counterexample`.
* Line 905 (Rodrigues formula) prints `(-1)^{|\vec{n}|} / (\nu + 1)_{n_2 - 1}` instead of
  `+1 / ((n_2 - 1)! (\nu + 1)_{n_2 - 1})`: the two `(-1)^{|\vec{m}|}` factors cancel to `+1`,
  and `(n_2 - 1)!` remains in the denominator. Both discrepancies are refuted in
  `mixedI_rodrigues_literal_counterexample` and `mixedI_rodrigues_missing_factorial_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04858

open Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology

/-! ### Core Definitions -/

section CoreDefs

/-- Mixed type I multiple orthogonality conditions for `(A, B)` with multi-indices `(n₁, n₂)`
and `(m₁, m₂)` against weights `(e^{-x}, E_{ν + 1}(x))` and `(x^α, x^β)`. -/
def IsMixedTypeIMOP (α β ν : ℝ) (n₁ n₂ m₁ m₂ : ℕ) (A B : ℝ[X]) : Prop :=
  A.degree < (n₁ : WithBot ℕ) ∧ B.degree < (n₂ : WithBot ℕ) ∧
    (∀ k < m₁, ∫ x in Ioi (0 : ℝ), typeIFun ν A B x * x ^ (α + (k : ℝ)) = 0) ∧
    (∀ k < m₂, ∫ x in Ioi (0 : ℝ), typeIFun ν A B x * x ^ (β + (k : ℝ)) = 0)

/-- Definitional unfolding of `IsMixedTypeIMOP`. -/
theorem IsMixedTypeIMOP_def (α β ν : ℝ) (n₁ n₂ m₁ m₂ : ℕ) (A B : ℝ[X]) :
    IsMixedTypeIMOP α β ν n₁ n₂ m₁ m₂ A B ↔
      A.degree < (n₁ : WithBot ℕ) ∧ B.degree < (n₂ : WithBot ℕ) ∧
        (∀ k < m₁, ∫ x in Ioi (0 : ℝ), typeIFun ν A B x * x ^ (α + (k : ℝ)) = 0) ∧
        (∀ k < m₂, ∫ x in Ioi (0 : ℝ), typeIFun ν A B x * x ^ (β + (k : ℝ)) = 0) := by
  rfl

/-- Canonical Mellin transform of the mixed type I function:
`Γ(s) / (s + ν)_{n₂} * (α + 1 - s)_{m₁} * (β + 1 - s)_{m₂}`. -/
def mixedTypeIMellin (α β ν : ℝ) (n₂ m₁ m₂ : ℕ) (s : ℝ) : ℝ :=
  Real.Gamma s / (ascPochhammer ℝ n₂).eval (s + ν) *
    (ascPochhammer ℝ m₁).eval (α + 1 - s) * (ascPochhammer ℝ m₂).eval (β + 1 - s)

/-- Definitional unfolding of `mixedTypeIMellin`. -/
theorem mixedTypeIMellin_def (α β ν : ℝ) (n₂ m₁ m₂ : ℕ) (s : ℝ) :
    mixedTypeIMellin α β ν n₂ m₁ m₂ s =
      Real.Gamma s / (ascPochhammer ℝ n₂).eval (s + ν) *
        (ascPochhammer ℝ m₁).eval (α + 1 - s) * (ascPochhammer ℝ m₂).eval (β + 1 - s) := by
  rfl

/-- Unnormalized mixed type I Mellin convolution integral for `1 ≤ n₂`:
`∫_x^∞ L_{m₁, m₂}^{(II | α, β)}(t) e^{-t} (1 - x/t)^{n₂ - 1} (x/t)^ν dt / t`. -/
def mixedIConvFun (α β ν : ℝ) (n₂ m₁ m₂ : ℕ) (x : ℝ) : ℝ :=
  ∫ t in Ioi x, (multiLaguerreII α β m₁ m₂).eval t * Real.exp (-t) *
    (1 - x / t) ^ (n₂ - 1) * (x / t) ^ ν / t

/-- Definitional unfolding of `mixedIConvFun`. -/
theorem mixedIConvFun_def (α β ν : ℝ) (n₂ m₁ m₂ : ℕ) (x : ℝ) :
    mixedIConvFun α β ν n₂ m₁ m₂ x =
      ∫ t in Ioi x, (multiLaguerreII α β m₁ m₂).eval t * Real.exp (-t) *
        (1 - x / t) ^ (n₂ - 1) * (x / t) ^ ν / t := by
  rfl

end CoreDefs

/-! ### Private Algebraic and Analytic Helpers -/

section Helpers

private lemma continuous_poly_eval (P : ℝ[X]) : Continuous (fun t : ℝ ↦ P.eval t) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp_rw [eval_add]; exact hp.add hq
  | monomial n a => simp_rw [eval_monomial]; exact continuous_const.mul (continuous_pow n)

private lemma poly_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := map_sum (Polynomial.lcoeff ℝ k) f s

private lemma degree_C_mul_le' (c : ℝ) (P : ℝ[X]) : (C c * P).degree ≤ P.degree :=
  (Polynomial.degree_mul_le (C c) P).trans (by simpa using add_le_add (degree_C_le (a := c)) le_rfl)

private lemma coeff_top_of_monic_degree {P : ℝ[X]} {d : ℕ} (hmon : P.Monic)
    (hdeg : P.degree = (d : WithBot ℕ)) : P.coeff d = 1 := by
  have hnd : P.natDegree = d := by
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero] at hdeg; exact_mod_cast hdeg
  rw [← hnd]; exact hmon.leadingCoeff

private lemma degree_prod_linear_add {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ j ∈ s, (X + C (f j))).degree = (s.card : WithBot ℕ) := by
  rw [Polynomial.degree_prod]; simp [Polynomial.degree_X_add_C]

private lemma degree_prod_linear_sub {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ j ∈ s, (X - C (f j))).degree = (s.card : WithBot ℕ) := by
  rw [Polynomial.degree_prod]; simp [Polynomial.degree_X_sub_C]

private lemma ascPochhammer_eval_pos_of_pos {r : ℝ} (hr : 0 < r) (k : ℕ) :
    0 < (ascPochhammer ℝ k).eval r := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by positivity)

private lemma ascPochhammer_eval_prod_range (r : ℝ) (m : ℕ) :
    (ascPochhammer ℝ m).eval r = ∏ j ∈ range m, (r + (j : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

private lemma ascPochhammer_comp_add_C (ν : ℝ) (m : ℕ) :
    (ascPochhammer ℝ m).comp (X + C ν) = ∏ j ∈ range m, (X + C (ν + (j : ℝ))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_right, mul_comp, ih, prod_range_succ]
    congr 1; simp [add_comp, X_comp, map_add, add_assoc]

private lemma ascPochhammer_comp_sub_X (c : ℝ) (d : ℕ) :
    (ascPochhammer ℝ d).comp (C c - X) =
      C ((-1 : ℝ) ^ d) * ∏ k ∈ range d, (X - C (c + (k : ℝ))) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [ascPochhammer_succ_right, mul_comp, ih, prod_range_succ]
    have hlin : (X + (d : ℝ[X])).comp (C c - X) = C (-1 : ℝ) * (X - C (c + (d : ℝ))) := by
      simp only [add_comp, X_comp, natCast_comp, map_add, map_neg, map_one, map_natCast]; ring
    rw [hlin, pow_succ, map_mul]; ring

private lemma gamma_add_nat_eq_poch {s : ℝ} (hs : 0 < s) (k : ℕ) :
    Real.Gamma (s + (k : ℝ)) = (ascPochhammer ℝ k).eval s * Real.Gamma s := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih,
      ascPochhammer_succ_eval]; ring

private lemma ascPochhammer_monic_real (k : ℕ) : (ascPochhammer ℝ k).Monic := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_right, ← map_natCast C k]; exact ih.mul (monic_X_add_C _)

private lemma ascPochhammer_degree_real (k : ℕ) :
    (ascPochhammer ℝ k).degree = (k : WithBot ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, ← map_natCast C k, Polynomial.degree_mul, ih,
      Polynomial.degree_X_add_C, Nat.cast_succ]

private lemma ascPochhammer_eval_neg_sub_ne_zero {ν : ℝ}
    (hν : ∀ k : ℕ, ν ≠ -((k + 1 : ℕ) : ℝ)) (l : ℕ) :
    (ascPochhammer ℝ l).eval (-(ν + (l : ℝ))) ≠ 0 := by
  rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨r, hr, hzero⟩
  have hcast : (((l - r - 1) + 1 : ℕ) : ℝ) = (l : ℝ) - (r : ℝ) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ l - r), Nat.cast_sub hr.le]
  exact hν (l - r - 1) (by linarith)

private lemma ascPochhammer_eval_add_one_ne_zero {ν : ℝ}
    (hν : ∀ k : ℕ, ν ≠ -((k + 1 : ℕ) : ℝ)) (k : ℕ) :
    (ascPochhammer ℝ k).eval (ν + 1) ≠ 0 := by
  rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨r, -, hzero⟩; exact hν r (by push_cast; linarith)

private lemma eval_eq_sum_range_of_degree_lt {P : ℝ[X]} {n : ℕ} (hP : P.degree < (n : WithBot ℕ))
    (x : ℝ) : P.eval x = ∑ k ∈ range n, P.coeff k * x ^ k := by
  rw [Polynomial.eval_eq_sum_range]
  by_cases h0 : P = 0
  · subst h0; simp
  · have hlt : P.natDegree < n := by
      rw [Polynomial.degree_eq_natDegree h0] at hP; exact_mod_cast hP
    refine sum_subset (range_mono hlt) fun k _ hk ↦ ?_
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range] at hk; omega), zero_mul]

private lemma exists_expand_ascPochhammer (n : ℕ) :
    ∀ U : ℝ[X], U.degree < (n : WithBot ℕ) →
      ∃ A : ℝ[X], A.degree = U.degree ∧ ∑ k ∈ range n, C (A.coeff k) * ascPochhammer ℝ k = U := by
  induction n with
  | zero =>
    intro U hU
    have hU0 : U = 0 := by
      ext m; exact (Polynomial.degree_lt_iff_coeff_zero U 0).mp hU m (Nat.zero_le m)
    exact ⟨0, by simp [hU0], by simp [hU0]⟩
  | succ n ih =>
    intro U hU
    set c : ℝ := U.coeff n
    set U' : ℝ[X] := U - C c * ascPochhammer ℝ n
    have hU'_deg : U'.degree < (n : WithBot ℕ) := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro m hm; simp only [U', coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le hm with rfl | hlt
      · rw [coeff_top_of_monic_degree (ascPochhammer_monic_real _) (ascPochhammer_degree_real _),
          mul_one, sub_self]
      · rw [(Polynomial.degree_lt_iff_coeff_zero U (n + 1)).mp hU m (by omega),
          Polynomial.coeff_eq_zero_of_degree_lt
            (by rw [ascPochhammer_degree_real]; exact Nat.cast_lt.mpr hlt),
          mul_zero, sub_zero]
    obtain ⟨A', hA'_deg, hA'_sum⟩ := ih U' hU'_deg
    have hA'_lt : A'.degree < (n : WithBot ℕ) := hA'_deg ▸ hU'_deg
    refine ⟨A' + C c * X ^ n, ?_, ?_⟩
    · by_cases hc : c = 0
      · simpa [hc, show U' = U by simp [U', hc]] using hA'_deg
      · have hcx : (C c * X ^ n).degree = (n : WithBot ℕ) := Polynomial.degree_C_mul_X_pow n hc
        have hcp : (C c * ascPochhammer ℝ n).degree = (n : WithBot ℕ) := by
          rw [Polynomial.degree_C_mul hc, ascPochhammer_degree_real]
        rw [Polynomial.degree_add_eq_right_of_degree_lt (hcx ▸ hA'_lt), hcx,
          show U = U' + C c * ascPochhammer ℝ n by simp [U'],
          Polynomial.degree_add_eq_right_of_degree_lt (hcp ▸ hU'_deg), hcp]
    · have hhead : ∑ k ∈ range n, C ((A' + C c * X ^ n).coeff k) * ascPochhammer ℝ k = U' := by
        rw [← hA'_sum]
        exact sum_congr rfl fun k hk ↦ by simp [(Finset.mem_range.mp hk).ne]
      have hlast : (A' + C c * X ^ n).coeff n = c := by
        rw [coeff_add, (Polynomial.degree_lt_iff_coeff_zero A' n).mp hA'_lt n le_rfl, zero_add,
          coeff_C_mul_X_pow]; simp
      rw [sum_range_succ, hhead, hlast]; simp [U']

private lemma prod_linear_dvd_of_eval_zero {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (hinj : Set.InjOn r s) (P : ℝ[X]) (hroot : ∀ i ∈ s, P.eval (r i) = 0) :
    (∏ i ∈ s, (X - C (r i))) ∣ P := by
  refine prod_dvd_of_coprime ?_ fun i hi ↦ Polynomial.dvd_iff_isRoot.mpr (hroot i hi)
  intro i hi j hj hij
  have hne : r j - r i ≠ 0 := sub_ne_zero.mpr fun h ↦ hij (hinj hi hj h.symm)
  refine ⟨C (r j - r i)⁻¹, -C (r j - r i)⁻¹, ?_⟩
  rw [show C (r j - r i)⁻¹ * (X - C (r i)) + -C (r j - r i)⁻¹ * (X - C (r j)) =
      C (r j - r i)⁻¹ * C (r j - r i) by rw [map_sub]; ring,
    ← map_mul, inv_mul_cancel₀ hne, map_one]

private lemma poly_mellin_kernel (P : ℝ[X]) {n : ℕ} (hP : P.degree < (n : WithBot ℕ))
    (K : ℝ → ℝ) (M : ℕ → ℝ) (s : ℝ)
    (hK : ∀ k ∈ range n,
      IntegrableOn (fun x : ℝ ↦ x ^ ((s + (k : ℝ)) - 1) * K x) (Ioi 0) ∧
        ∫ x in Ioi (0 : ℝ), x ^ ((s + (k : ℝ)) - 1) * K x = M k) :
    IntegrableOn (fun x : ℝ ↦ P.eval x * K x * x ^ (s - 1)) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), P.eval x * K x * x ^ (s - 1) = ∑ k ∈ range n, P.coeff k * M k := by
  have hpt : EqOn (fun x : ℝ ↦ P.eval x * K x * x ^ (s - 1))
      (fun x : ℝ ↦ ∑ k ∈ range n, P.coeff k * (x ^ ((s + (k : ℝ)) - 1) * K x)) (Ioi 0) :=
    fun x (hx : 0 < x) ↦ by
      dsimp only; rw [eval_eq_sum_range_of_degree_lt hP x, sum_mul, sum_mul]
      exact sum_congr rfl fun k _ ↦ by
        rw [← Real.rpow_natCast x k, show s + (k : ℝ) - 1 = (s - 1) + (k : ℝ) by ring,
          Real.rpow_add hx]; ring
  have hterm : ∀ k ∈ range n,
      IntegrableOn (fun x : ℝ ↦ P.coeff k * (x ^ ((s + (k : ℝ)) - 1) * K x)) (Ioi 0) :=
    fun k hk ↦ (hK k hk).1.const_mul _
  refine ⟨IntegrableOn.congr_fun (integrable_finsetSum _ hterm)
      (fun x hx ↦ (hpt hx).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_finsetSum _ hterm]
  exact sum_congr rfl fun k hk ↦ by rw [integral_const_mul, (hK k hk).2]

private lemma poly_mellin_exp_neg_range (A : ℝ[X]) {n : ℕ} (hA : A.degree < (n : WithBot ℕ))
    {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ ↦ A.eval x * Real.exp (-x) * x ^ (s - 1)) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), A.eval x * Real.exp (-x) * x ^ (s - 1) =
        Real.Gamma s * ∑ k ∈ range n, A.coeff k * (ascPochhammer ℝ k).eval s := by
  obtain ⟨hi, hv⟩ := poly_mellin_kernel A hA (fun x ↦ Real.exp (-x))
    (fun k ↦ Real.Gamma (s + (k : ℝ))) s fun k _ ↦
      ⟨integrableOn_rpow_mul_exp_neg (by positivity), integral_rpow_mul_exp_neg (by positivity)⟩
  refine ⟨hi, hv.trans ?_⟩
  rw [mul_sum]; exact sum_congr rfl fun k _ ↦ by rw [gamma_add_nat_eq_poch hs k]; ring

private lemma poly_mellin_expInt_range (B : ℝ[X]) {m : ℕ} (hB : B.degree < (m : WithBot ℕ))
    {ν s : ℝ} (hs : 0 < s) (hsν : 0 < s + ν) :
    IntegrableOn (fun x : ℝ ↦ B.eval x * expIntegral (ν + 1) x * x ^ (s - 1)) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), B.eval x * expIntegral (ν + 1) x * x ^ (s - 1) =
        Real.Gamma s * ∑ l ∈ range m,
          B.coeff l * (ascPochhammer ℝ l).eval s / (s + ν + (l : ℝ)) := by
  obtain ⟨hi, hv⟩ := poly_mellin_kernel B hB (expIntegral (ν + 1))
    (fun l ↦ Real.Gamma (s + (l : ℝ)) / (s + (l : ℝ) + ν)) s fun l _ ↦
      ⟨integrableOn_rpow_mul_expIntegral (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) l]),
        integral_rpow_mul_expIntegral (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) l])⟩
  refine ⟨hi, hv.trans ?_⟩
  rw [mul_sum]
  exact sum_congr rfl fun l _ ↦ by
    rw [gamma_add_nat_eq_poch hs l, show s + (l : ℝ) + ν = s + ν + (l : ℝ) by ring]; ring

private def mixedNumPoly (ν : ℝ) (n₁ n₂ : ℕ) (A B : ℝ[X]) : ℝ[X] :=
  (∑ k ∈ range n₁, C (A.coeff k) * ascPochhammer ℝ k) * ((ascPochhammer ℝ n₂).comp (X + C ν)) +
    ∑ l ∈ range n₂,
      C (B.coeff l) * ascPochhammer ℝ l * ∏ j ∈ (range n₂).erase l, (X + C (ν + (j : ℝ)))

private lemma realMellin_typeIFun_eq_mixedNumPoly (ν : ℝ) {n₁ n₂ : ℕ} {A B : ℝ[X]}
    (hA : A.degree < (n₁ : WithBot ℕ)) (hB : B.degree < (n₂ : WithBot ℕ))
    {s : ℝ} (hs : max 0 (-ν) < s) :
    realMellin (typeIFun ν A B) s =
      Real.Gamma s / (ascPochhammer ℝ n₂).eval (s + ν) * (mixedNumPoly ν n₁ n₂ A B).eval s := by
  have hs0 : 0 < s := (le_max_left 0 (-ν)).trans_lt hs
  have hsν : 0 < s + ν := by linarith [(le_max_right 0 (-ν)).trans_lt hs]
  obtain ⟨hIntA, hvalA⟩ := poly_mellin_exp_neg_range A hA hs0
  obtain ⟨hIntB, hvalB⟩ := poly_mellin_expInt_range B hB hs0 hsν
  have hM : realMellin (typeIFun ν A B) s =
      Real.Gamma s * ((∑ k ∈ range n₁, A.coeff k * (ascPochhammer ℝ k).eval s) +
        ∑ l ∈ range n₂, B.coeff l * (ascPochhammer ℝ l).eval s / (s + ν + (l : ℝ))) := by
    rw [realMellin_def, show ∫ x in Ioi (0 : ℝ), typeIFun ν A B x * x ^ (s - 1) =
          (∫ x in Ioi (0 : ℝ), A.eval x * Real.exp (-x) * x ^ (s - 1)) +
          ∫ x in Ioi (0 : ℝ), B.eval x * expIntegral (ν + 1) x * x ^ (s - 1) by
        rw [← integral_add hIntA hIntB]
        exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [typeIFun_def]; ring,
      hvalA, hvalB, mul_add]
  rw [hM, div_mul_eq_mul_div, eq_div_iff (ascPochhammer_eval_pos_of_pos hsν n₂).ne', mul_assoc]
  congr 1
  simp only [mixedNumPoly, eval_add, eval_mul, eval_finsetSum, eval_comp, eval_X, eval_C,
    eval_prod, add_mul]
  congr 1; rw [sum_mul]
  refine sum_congr rfl fun l hl ↦ ?_
  have hden : s + ν + (l : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) l]
  have hQsplit : (ascPochhammer ℝ n₂).eval (s + ν) =
      (s + ν + (l : ℝ)) * ∏ j ∈ (range n₂).erase l, (s + (ν + (j : ℝ))) := by
    rw [ascPochhammer_eval_prod_range, ← mul_prod_erase (range n₂) _ hl]
    congr 1; exact prod_congr rfl fun j _ ↦ by ring
  rw [hQsplit]; field_simp [hden]

private lemma degree_B_term_le (ν : ℝ) {n₂ l : ℕ} (hl : l ∈ range n₂) (c : ℝ) :
    (C c * ascPochhammer ℝ l * ∏ j ∈ (range n₂).erase l, (X + C (ν + (j : ℝ)))).degree ≤
      ((l + (n₂ - 1) : ℕ) : WithBot ℕ) := by
  refine (Polynomial.degree_mul_le _ _).trans ?_
  rw [degree_prod_linear_add, card_erase_of_mem hl, card_range, Nat.cast_add]
  exact add_le_add ((degree_C_mul_le' _ _).trans (ascPochhammer_degree_real l).le) le_rfl

private lemma degree_mixedNumPoly_le (ν : ℝ) {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁ + 1) (hnm : 1 ≤ n₁ + n₂)
    (A B : ℝ[X]) :
    (mixedNumPoly ν n₁ n₂ A B).degree ≤ ((n₁ + n₂ - 1 : ℕ) : WithBot ℕ) := by
  have hPA : (∑ k ∈ range n₁, C (A.coeff k) * ascPochhammer ℝ k).degree < (n₁ : WithBot ℕ) :=
    (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe n₁)).mpr fun k hk ↦
        (degree_C_mul_le' _ _).trans_lt (by
          rw [ascPochhammer_degree_real]; exact Nat.cast_lt.mpr (Finset.mem_range.mp hk)))
  have hQm_deg : ((ascPochhammer ℝ n₂).comp (X + C ν)).degree = (n₂ : WithBot ℕ) := by
    rw [ascPochhammer_comp_add_C, degree_prod_linear_add, card_range]
  have hterm1 : ((∑ k ∈ range n₁, C (A.coeff k) * ascPochhammer ℝ k) *
      ((ascPochhammer ℝ n₂).comp (X + C ν))).degree ≤ ((n₁ + n₂ - 1 : ℕ) : WithBot ℕ) := by
    by_cases h0 : (∑ k ∈ range n₁, C (A.coeff k) * ascPochhammer ℝ k) = 0
    · simp [h0]
    · rw [Polynomial.degree_mul, hQm_deg]
      have hlt : (∑ k ∈ range n₁, C (A.coeff k) * ascPochhammer ℝ k).natDegree < n₁ := by
        rw [Polynomial.degree_eq_natDegree h0] at hPA; exact_mod_cast hPA
      rw [Polynomial.degree_eq_natDegree h0, ← Nat.cast_add]
      exact Nat.cast_le.mpr (by omega)
  have hterm2 : (∑ l ∈ range n₂, C (B.coeff l) * ascPochhammer ℝ l *
      ∏ j ∈ (range n₂).erase l, (X + C (ν + (j : ℝ)))).degree ≤ ((n₁ + n₂ - 1 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun l hl ↦
      (degree_B_term_le ν hl _).trans (Nat.cast_le.mpr (by
        have := Finset.mem_range.mp hl; omega)))
  exact (Polynomial.degree_add_le _ _).trans (max_le hterm1 hterm2)

private lemma eval_mixedNumPoly_at_pole (ν : ℝ) (n₁ n₂ : ℕ) {l : ℕ} (hl : l < n₂) (A B : ℝ[X]) :
    (mixedNumPoly ν n₁ n₂ A B).eval (-(ν + (l : ℝ))) =
      B.coeff l * (ascPochhammer ℝ l).eval (-(ν + (l : ℝ))) *
        ∏ j ∈ (range n₂).erase l, ((j : ℝ) - (l : ℝ)) := by
  have hl_mem : l ∈ range n₂ := Finset.mem_range.mpr hl
  have hQm0 : ((ascPochhammer ℝ n₂).comp (X + C ν)).eval (-(ν + (l : ℝ))) = 0 := by
    rw [ascPochhammer_comp_add_C, eval_prod]; exact prod_eq_zero hl_mem (by simp)
  simp only [mixedNumPoly, eval_add, eval_mul, hQm0, mul_zero, zero_add, eval_finsetSum,
    eval_C, eval_prod, eval_X]
  rw [sum_eq_single l]
  · congr 1; exact prod_congr rfl fun j _ ↦ by ring
  · intro l' _ hl'
    rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm hl', hl_mem⟩) (by ring), mul_zero]
  · intro hnot; exact absurd hl_mem hnot

end Helpers

/-! ### Lemma 4.1: Mixed Type I Mellin Transform, Existence, and Uniqueness -/

section MixedTypeIMellin

/-- **Existence of a mixed type I MOP with canonical Mellin transform** (Lemma 4.1):
under `-1 < α, β, α + ν, β + ν`, `ν ∉ ℤ_{≤ -1}`, `n₂ ≤ n₁ + 1`, and `n₁ + n₂ = m₁ + m₂ + 1`,
there exists `(A, B)` satisfying `IsMixedTypeIMOP α β ν n₁ n₂ m₁ m₂ A B` with
`realMellin (typeIFun ν A B) s = mixedTypeIMellin α β ν n₂ m₁ m₂ s` for all `s > max 0 (-ν)`. -/
theorem exists_isMixedTypeIMOP_realMellin {α β ν : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hαν : -1 < α + ν) (hβν : -1 < β + ν) (hν : ∀ k : ℕ, ν ≠ -((k + 1 : ℕ) : ℝ))
    {n₁ n₂ m₁ m₂ : ℕ} (hn : n₂ ≤ n₁ + 1) (hnm : n₁ + n₂ = m₁ + m₂ + 1) :
    ∃ A B : ℝ[X], IsMixedTypeIMOP α β ν n₁ n₂ m₁ m₂ A B ∧
      ∀ s : ℝ, max 0 (-ν) < s →
        realMellin (typeIFun ν A B) s = mixedTypeIMellin α β ν n₂ m₁ m₂ s := by
  set Z : ℝ[X] :=
    (ascPochhammer ℝ m₁).comp (C (α + 1) - X) *
      (ascPochhammer ℝ m₂).comp (C (β + 1) - X) with hZ_def
  set Qm : ℝ[X] := (ascPochhammer ℝ n₂).comp (X + C ν) with hQm_def
  set b : ℕ → ℝ := fun l ↦
    Z.eval (-(ν + (l : ℝ))) /
      ((ascPochhammer ℝ l).eval (-(ν + (l : ℝ))) *
        ∏ j ∈ (range n₂).erase l, ((j : ℝ) - (l : ℝ))) with hb_def
  set B : ℝ[X] := ∑ l ∈ range n₂, C (b l) * X ^ l with hB_def
  have hB_deg : B.degree < (n₂ : WithBot ℕ) :=
    (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe n₂)).mpr fun l hl ↦
        (Polynomial.degree_C_mul_X_pow_le l (b l)).trans_lt
          (Nat.cast_lt.mpr (Finset.mem_range.mp hl)))
  have hB_coeff : ∀ l ∈ range n₂, B.coeff l = b l := fun l hl ↦ by
    rw [hB_def, poly_coeff_sum]; simp [hl]
  set QB : ℝ[X] := ∑ l ∈ range n₂,
    C (B.coeff l) * ascPochhammer ℝ l * ∏ j ∈ (range n₂).erase l, (X + C (ν + (j : ℝ)))
    with hQB_def
  have hZ_sub_roots : ∀ l ∈ range n₂, (Z - QB).eval (-(ν + (l : ℝ))) = 0 := by
    intro l hl; rw [eval_sub, sub_eq_zero]
    have hQB_val : QB.eval (-(ν + (l : ℝ))) =
        B.coeff l * (ascPochhammer ℝ l).eval (-(ν + (l : ℝ))) *
          ∏ j ∈ (range n₂).erase l, ((j : ℝ) - (l : ℝ)) := by
      simpa [mixedNumPoly, hQB_def] using
        eval_mixedNumPoly_at_pole ν n₁ n₂ (Finset.mem_range.mp hl) 0 B
    have hpoch_ne := ascPochhammer_eval_neg_sub_ne_zero hν l
    have hprod_ne : ∏ j ∈ (range n₂).erase l, ((j : ℝ) - (l : ℝ)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun j hj h0 ↦
        (mem_erase.mp hj).1 (Nat.cast_injective (sub_eq_zero.mp h0))
    rw [hQB_val, hB_coeff l hl, hb_def]; field_simp [hpoch_ne, hprod_ne]
  have hQm_eq : Qm = ∏ l ∈ range n₂, (X - C (-(ν + (l : ℝ)))) := by
    rw [hQm_def, ascPochhammer_comp_add_C]
    exact prod_congr rfl fun l _ ↦ by rw [map_neg, sub_neg_eq_add]
  obtain ⟨P, hP_eq⟩ : Qm ∣ (Z - QB) := by
    rw [hQm_eq]
    exact prod_linear_dvd_of_eval_zero (range n₂) (fun l : ℕ ↦ -(ν + (l : ℝ)))
      (fun i _ j _ h ↦ Nat.cast_injective (R := ℝ) (by dsimp only at h; linarith)) _ hZ_sub_roots
  have hP_deg : P.degree < (n₁ : WithBot ℕ) := by
    by_cases hP0 : P = 0
    · rw [hP0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n₁
    · have hdeg_comp : ∀ (c : ℝ) (d : ℕ),
          ((ascPochhammer ℝ d).comp (C c - X)).degree = (d : WithBot ℕ) := fun c d ↦ by
        rw [ascPochhammer_comp_sub_X, Polynomial.degree_C_mul (pow_ne_zero _ (by norm_num)),
          degree_prod_linear_sub, card_range]
      have hZ_deg : Z.degree = ((n₁ + n₂ - 1 : ℕ) : WithBot ℕ) := by
        rw [hZ_def, Polynomial.degree_mul, hdeg_comp, hdeg_comp, ← Nat.cast_add]
        exact_mod_cast (show m₁ + m₂ = n₁ + n₂ - 1 by omega)
      have hQB_deg : QB.degree ≤ ((n₁ + n₂ - 1 : ℕ) : WithBot ℕ) := by
        simpa [mixedNumPoly, hQB_def] using
          degree_mixedNumPoly_le ν hn (by omega) 0 B
      have hsub_deg : (Z - QB).degree ≤ ((n₁ + n₂ - 1 : ℕ) : WithBot ℕ) :=
        (Polynomial.degree_sub_le Z QB).trans (max_le hZ_deg.le hQB_deg)
      rw [hP_eq, Polynomial.degree_mul, show Qm.degree = (n₂ : WithBot ℕ) by
        rw [hQm_eq, degree_prod_linear_sub, card_range],
        Polynomial.degree_eq_natDegree hP0, ← Nat.cast_add] at hsub_deg
      have hle : n₂ + P.natDegree ≤ n₁ + n₂ - 1 := Nat.cast_le.mp hsub_deg
      rw [Polynomial.degree_eq_natDegree hP0]; exact_mod_cast (show P.natDegree < n₁ by omega)
  obtain ⟨A, hA_deg_eq, hA_sum⟩ := exists_expand_ascPochhammer n₁ P hP_deg
  have hA_deg : A.degree < (n₁ : WithBot ℕ) := hA_deg_eq ▸ hP_deg
  have hN : mixedNumPoly ν n₁ n₂ A B = Z := by
    dsimp only [mixedNumPoly]; rw [hA_sum, ← hQm_def, ← hQB_def, mul_comm P Qm, ← hP_eq]; ring
  have hM : ∀ s : ℝ, max 0 (-ν) < s →
      realMellin (typeIFun ν A B) s = mixedTypeIMellin α β ν n₂ m₁ m₂ s := fun s hs ↦ by
    rw [realMellin_typeIFun_eq_mixedNumPoly ν hA_deg hB_deg hs, hN, hZ_def, eval_mul, eval_comp,
      eval_comp, eval_sub, eval_sub, eval_C, eval_C, eval_X, mixedTypeIMellin_def]; ring
  refine ⟨A, B, ⟨hA_deg, hB_deg, fun k hk ↦ ?_, fun k hk ↦ ?_⟩, hM⟩
  · set s : ℝ := α + 1 + (k : ℝ) with hs_def
    have hs : max 0 (-ν) < s :=
      max_lt (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    rw [show ∫ x in Ioi (0 : ℝ), typeIFun ν A B x * x ^ (α + (k : ℝ)) =
          realMellin (typeIFun ν A B) s by
        rw [realMellin_def, show s - 1 = α + (k : ℝ) by rw [hs_def]; ring],
      hM s hs, mixedTypeIMellin_def, show α + 1 - s = -(k : ℝ) by rw [hs_def]; ring,
      ascPochhammer_eval_neg_natCast_of_lt hk, mul_zero, zero_mul]
  · set s : ℝ := β + 1 + (k : ℝ) with hs_def
    have hs : max 0 (-ν) < s :=
      max_lt (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    rw [show ∫ x in Ioi (0 : ℝ), typeIFun ν A B x * x ^ (β + (k : ℝ)) =
          realMellin (typeIFun ν A B) s by
        rw [realMellin_def, show s - 1 = β + (k : ℝ) by rw [hs_def]; ring],
      hM s hs, mixedTypeIMellin_def, show β + 1 - s = -(k : ℝ) by rw [hs_def]; ring,
      ascPochhammer_eval_neg_natCast_of_lt hk, mul_zero]

/-- Any pair `(A, B)` satisfying `IsMixedTypeIMOP` has Mellin transform proportional to
`mixedTypeIMellin` on `max 0 (-ν) < s` whenever `α - β ∉ ℤ`, `n₂ ≤ n₁ + 1`, and
`n₁ + n₂ = m₁ + m₂ + 1`. -/
theorem realMellin_of_isMixedTypeIMOP {α β ν : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hαν : -1 < α + ν) (hβν : -1 < β + ν) (hαβ : ∀ k : ℤ, α - β ≠ k)
    {n₁ n₂ m₁ m₂ : ℕ} (hn : n₂ ≤ n₁ + 1) (hnm : n₁ + n₂ = m₁ + m₂ + 1)
    {A B : ℝ[X]} (hAB : IsMixedTypeIMOP α β ν n₁ n₂ m₁ m₂ A B) :
    ∃ c : ℝ, ∀ s : ℝ, max 0 (-ν) < s →
      realMellin (typeIFun ν A B) s = c * mixedTypeIMellin α β ν n₂ m₁ m₂ s := by
  obtain ⟨hA, hB, horth1, horth2⟩ := hAB
  let r : Fin m₁ ⊕ Fin m₂ → ℝ :=
    Sum.elim (fun i ↦ α + 1 + (i : ℝ)) (fun j ↦ β + 1 + (j : ℝ))
  have hr_inj : Function.Injective r := by
    rintro (i₁ | j₁) (i₂ | j₂) h
    · exact congrArg Sum.inl (Fin.ext (by
        exact_mod_cast (by simpa [r] using h : (i₁ : ℝ) = (i₂ : ℝ))))
    · exfalso; refine hαβ ((j₂ : ℤ) - (i₁ : ℤ)) ?_
      have h' : α + 1 + (i₁ : ℝ) = β + 1 + (j₂ : ℝ) := by simpa [r] using h
      push_cast; linarith
    · exfalso; refine hαβ ((j₁ : ℤ) - (i₂ : ℤ)) ?_
      have h' : β + 1 + (j₁ : ℝ) = α + 1 + (i₂ : ℝ) := by simpa [r] using h
      push_cast; linarith
    · exact congrArg Sum.inr (Fin.ext (by
        exact_mod_cast (by simpa [r] using h : (j₁ : ℝ) = (j₂ : ℝ))))
  have hroots : ∀ z ∈ (univ : Finset (Fin m₁ ⊕ Fin m₂)),
      (mixedNumPoly ν n₁ n₂ A B).eval (r z) = 0 := by
    rintro (i | j) _
    · set s : ℝ := α + 1 + (i : ℝ) with hs_def
      have hs : max 0 (-ν) < s := max_lt
        (by linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)])
        (by linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)])
      have hm_eq := realMellin_typeIFun_eq_mixedNumPoly ν hA hB hs
      rw [show realMellin (typeIFun ν A B) s = 0 by
        rw [realMellin_def, show s - 1 = α + (i : ℝ) by rw [hs_def]; ring]
        exact horth1 i i.isLt] at hm_eq
      have hfac : Real.Gamma s / (ascPochhammer ℝ n₂).eval (s + ν) ≠ 0 :=
        div_ne_zero (Real.Gamma_pos_of_pos ((le_max_left 0 (-ν)).trans_lt hs)).ne'
          (ascPochhammer_eval_pos_of_pos (by linarith [(le_max_right 0 (-ν)).trans_lt hs]) n₂).ne'
      exact (mul_eq_zero.mp hm_eq.symm).resolve_left hfac
    · set s : ℝ := β + 1 + (j : ℝ) with hs_def
      have hs : max 0 (-ν) < s := max_lt
        (by linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)])
        (by linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)])
      have hm_eq := realMellin_typeIFun_eq_mixedNumPoly ν hA hB hs
      rw [show realMellin (typeIFun ν A B) s = 0 by
        rw [realMellin_def, show s - 1 = β + (j : ℝ) by rw [hs_def]; ring]
        exact horth2 j j.isLt] at hm_eq
      have hfac : Real.Gamma s / (ascPochhammer ℝ n₂).eval (s + ν) ≠ 0 :=
        div_ne_zero (Real.Gamma_pos_of_pos ((le_max_left 0 (-ν)).trans_lt hs)).ne'
          (ascPochhammer_eval_pos_of_pos (by linarith [(le_max_right 0 (-ν)).trans_lt hs]) n₂).ne'
      exact (mul_eq_zero.mp hm_eq.symm).resolve_left hfac
  obtain ⟨W, hW⟩ := prod_linear_dvd_of_eval_zero univ r (fun _ _ _ _ h ↦ hr_inj h) _ hroots
  have hprod_split : (∏ z : Fin m₁ ⊕ Fin m₂, (X - C (r z))) =
      (∏ k ∈ range m₁, (X - C (α + 1 + (k : ℝ)))) *
        (∏ l ∈ range m₂, (X - C (β + 1 + (l : ℝ)))) := by
    rw [Fintype.prod_sum_type]
    dsimp only [r, Sum.elim_inl, Sum.elim_inr]
    rw [Fin.prod_univ_eq_prod_range (fun k ↦ X - C (α + 1 + (k : ℝ))) m₁,
      Fin.prod_univ_eq_prod_range (fun l ↦ X - C (β + 1 + (l : ℝ))) m₂]
  have hW_deg : W.degree ≤ 0 := by
    by_cases hW0 : W = 0
    · simp [hW0]
    · have hNdeg := degree_mixedNumPoly_le ν hn (by omega) A B
      rw [hW, Polynomial.degree_mul, degree_prod_linear_sub, card_univ, Fintype.card_sum,
        Fintype.card_fin, Fintype.card_fin, Polynomial.degree_eq_natDegree hW0, ← Nat.cast_add]
        at hNdeg
      have hle : m₁ + m₂ + W.natDegree ≤ n₁ + n₂ - 1 := Nat.cast_le.mp hNdeg
      rw [Polynomial.degree_eq_natDegree hW0]; exact_mod_cast (show W.natDegree ≤ 0 by omega)
  have hWC : W = C (W.coeff 0) := Polynomial.eq_C_of_degree_le_zero hW_deg
  have hsign1 : (-1 : ℝ) ^ m₁ * (-1 : ℝ) ^ m₁ = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hsign2 : (-1 : ℝ) ^ m₂ * (-1 : ℝ) ^ m₂ = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  refine ⟨(-1 : ℝ) ^ (m₁ + m₂) * W.coeff 0, fun s hs ↦ ?_⟩
  rw [realMellin_typeIFun_eq_mixedNumPoly ν hA hB hs, hW, hprod_split, hWC, eval_mul, eval_mul,
    eval_C, eval_prod, eval_prod, mixedTypeIMellin_def]
  have hpoch1 : (ascPochhammer ℝ m₁).eval (α + 1 - s) =
      (-1 : ℝ) ^ m₁ * ∏ k ∈ range m₁, (s - (α + 1 + (k : ℝ))) := by
    have h := congrArg (Polynomial.eval s) (ascPochhammer_comp_sub_X (α + 1) m₁)
    simpa [eval_comp, eval_sub, eval_C, eval_X, eval_mul, eval_prod] using h
  have hpoch2 : (ascPochhammer ℝ m₂).eval (β + 1 - s) =
      (-1 : ℝ) ^ m₂ * ∏ l ∈ range m₂, (s - (β + 1 + (l : ℝ))) := by
    have h := congrArg (Polynomial.eval s) (ascPochhammer_comp_sub_X (β + 1) m₂)
    simpa [eval_comp, eval_sub, eval_C, eval_X, eval_mul, eval_prod] using h
  rw [hpoch1, hpoch2, pow_add]
  simp only [eval_sub, eval_X, eval_C, coeff_C_zero]
  have h12 : (-1 : ℝ) ^ m₁ * (-1 : ℝ) ^ m₂ * ((-1 : ℝ) ^ m₁ * (-1 : ℝ) ^ m₂) = 1 := by
    calc (-1 : ℝ) ^ m₁ * (-1 : ℝ) ^ m₂ * ((-1 : ℝ) ^ m₁ * (-1 : ℝ) ^ m₂)
        = ((-1 : ℝ) ^ m₁ * (-1 : ℝ) ^ m₁) * ((-1 : ℝ) ^ m₂ * (-1 : ℝ) ^ m₂) := by ring
      _ = 1 := by rw [hsign1, hsign2, one_mul]
  set P : ℝ := Real.Gamma s / (ascPochhammer ℝ n₂).eval (s + ν) *
    (((∏ k ∈ range m₁, (s - (α + 1 + (k : ℝ)))) *
      ∏ l ∈ range m₂, (s - (β + 1 + (l : ℝ)))) * W.coeff 0)
  calc
    P = P * 1 := (mul_one P).symm
    _ = P * ((-1 : ℝ) ^ m₁ * (-1 : ℝ) ^ m₂ * ((-1 : ℝ) ^ m₁ * (-1 : ℝ) ^ m₂)) :=
        congrArg (P * ·) h12.symm
    _ = _ := by dsimp only [P]; ring

/-- Uniqueness of `(A, B)` realizing `mixedTypeIMellin` on `max 0 (-ν) < s` when
`ν ∉ ℤ_{≤ -1}`. -/
theorem isMixedTypeIMOP_unique {α β ν : ℝ} {n₂ m₁ m₂ : ℕ}
    (hν : ∀ k : ℕ, ν ≠ -((k + 1 : ℕ) : ℝ)) {A B A' B' : ℝ[X]}
    (h1 : ∀ s : ℝ, max 0 (-ν) < s →
      realMellin (typeIFun ν A B) s = mixedTypeIMellin α β ν n₂ m₁ m₂ s)
    (h2 : ∀ s : ℝ, max 0 (-ν) < s →
      realMellin (typeIFun ν A' B') s = mixedTypeIMellin α β ν n₂ m₁ m₂ s) :
    A = A' ∧ B = B' := by
  have heq : EqOn (typeIFun ν A B) (typeIFun ν A' B') (Ioi 0) :=
    eqOn_Ioi_of_realMellin_eq (continuousOn_typeIFun ν A B) (continuousOn_typeIFun ν A' B')
      (fun _ hs ↦ integrableOn_typeIFun_mul_rpow ν A B hs)
      (fun _ hs ↦ integrableOn_typeIFun_mul_rpow ν A' B' hs)
      fun s hs ↦ (h1 s hs).trans (h2 s hs).symm
  have hlin := linearIndependent_exp_expIntegral_over_poly hν (A := A - A') (B := B - B')
    fun x hx ↦ by
      have h := heq hx
      rw [typeIFun_def, typeIFun_def] at h
      simp only [eval_sub]; linarith
  exact ⟨sub_eq_zero.mp hlin.1, sub_eq_zero.mp hlin.2⟩

end MixedTypeIMellin

/-! ### Mellin Convolution Representation and Rodrigues Formula -/

section MixedConvolutionAndRodrigues

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi_one (p : ℝ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun s : ℝ ↦ s ^ p * Real.exp (-(c * s))) (Ioi 1) := by
  have hdom : IntegrableOn (fun s : ℝ ↦ s ^ ((max p 0 + 1) - 1) * Real.exp (-(c * s))) (Ioi 1) :=
    Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := max p 0 + 1) (c := c) (a := 1)
      (by positivity) hc zero_le_one
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ p * Real.exp (-(c * s))) (Ioi 1) :=
    (continuousOn_id.rpow_const fun s (hs : 1 < s) ↦ Or.inl (zero_lt_one.trans hs).ne').mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
  have hs0 : 0 < s := zero_lt_one.trans hs
  rw [Real.norm_of_nonneg (by positivity), add_sub_cancel_right]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hs.le (le_max_left p 0))
    (Real.exp_pos _).le

private lemma poly_eval_abs_le_const_mul_rpow (P : ℝ[X]) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ R → ∀ s : ℝ, 1 < s →
      |P.eval (t * s)| ≤ C * s ^ (P.natDegree : ℝ) := by
  refine ⟨∑ k ∈ range (P.natDegree + 1), |P.coeff k| * R ^ k,
    sum_nonneg fun k _ ↦ by positivity, fun t ht htR s hs ↦ ?_⟩
  have hs0 : 0 < s := zero_lt_one.trans hs
  rw [Polynomial.eval_eq_sum_range, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk ↦ ?_)
  have hk_le : k ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [abs_mul, abs_pow, abs_of_pos (mul_pos ht hs0), mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (pow_le_pow_left₀ ht.le htR k)
      (by rw [← Real.rpow_natCast s k]
          exact Real.rpow_le_rpow_of_exponent_le hs.le (by exact_mod_cast hk_le))
      (pow_nonneg hs0.le k) (pow_nonneg (by linarith) k)) (abs_nonneg _)

private lemma continuousOn_rpow_poly_exp_beta (c ν : ℝ) (m : ℕ) (P : ℝ[X]) (t : ℝ) :
    ContinuousOn (fun s : ℝ ↦
      c * P.eval (t * s) * Real.exp (-(t * s)) * (1 - 1 / s) ^ m * s ^ (-(ν + 1))) (Ioi 1) :=
  (((continuousOn_const.mul
    ((continuous_poly_eval P).comp (continuous_const.mul continuous_id)).continuousOn).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).mul
    ((continuousOn_const.sub (continuousOn_const.div continuousOn_id
      fun s (hs : 1 < s) ↦ (zero_lt_one.trans hs).ne')).pow m)).mul
    (continuousOn_id.rpow_const fun s (hs : 1 < s) ↦ Or.inl (zero_lt_one.trans hs).ne')

private lemma norm_rpow_poly_exp_beta_le {a M C ε t s ν : ℝ} {m : ℕ} {P : ℝ[X]}
    (ha0 : 0 ≤ a) (haM : a ≤ M) (hC0 : 0 ≤ C) (hεt : ε ≤ t) (hs : 1 < s)
    (hP : |P.eval (t * s)| ≤ C * s ^ (P.natDegree : ℝ)) :
    ‖a * P.eval (t * s) * Real.exp (-(t * s)) * (1 - 1 / s) ^ m * s ^ (-(ν + 1))‖ ≤
      (M * C) * (s ^ ((P.natDegree : ℝ) - (ν + 1)) * Real.exp (-(ε * s))) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hM0 : 0 ≤ M := ha0.trans haM
  have h1s0 : 0 ≤ 1 - 1 / s := sub_nonneg.mpr ((div_le_one hs0).mpr hs.le)
  have h1sm : (1 - 1 / s) ^ m ≤ 1 := pow_le_one₀ h1s0 (by linarith [div_pos one_pos hs0])
  have hexp : Real.exp (-(t * s)) ≤ Real.exp (-(ε * s)) := Real.exp_le_exp.mpr (by nlinarith)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg ha0,
    abs_of_pos (Real.exp_pos _), abs_of_nonneg (pow_nonneg h1s0 m),
    abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
  calc a * |P.eval (t * s)| * Real.exp (-(t * s)) * (1 - 1 / s) ^ m * s ^ (-(ν + 1))
      ≤ M * (C * s ^ (P.natDegree : ℝ)) * Real.exp (-(ε * s)) * 1 * s ^ (-(ν + 1)) := by gcongr
    _ = (M * C) * (s ^ ((P.natDegree : ℝ) - (ν + 1)) * Real.exp (-(ε * s))) := by
        rw [show (P.natDegree : ℝ) - (ν + 1) = (P.natDegree : ℝ) + -(ν + 1) by ring,
          Real.rpow_add hs0]; ring

private lemma integrableOn_rpow_poly_exp_beta {c : ℝ} (hc : 0 ≤ c) (ν : ℝ) (m : ℕ) (P : ℝ[X])
    {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun s : ℝ ↦
      c * P.eval (x * s) * Real.exp (-(x * s)) * (1 - 1 / s) ^ m * s ^ (-(ν + 1))) (Ioi 1) := by
  obtain ⟨CP, hCP0, hCP⟩ := poly_eval_abs_le_const_mul_rpow P (R := max x 1) (le_max_right _ _)
  refine ((integrableOn_rpow_mul_exp_neg_mul_Ioi_one ((P.natDegree : ℝ) - (ν + 1))
    hx).const_mul (c * CP)).mono'
    ((continuousOn_rpow_poly_exp_beta c ν m P x).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
  exact norm_rpow_poly_exp_beta_le hc le_rfl hCP0 le_rfl hs (hCP x hx (le_max_left x 1) s hs)

private lemma hasDerivAt_integral_rpow_poly_exp (γ ν : ℝ) (m : ℕ) (P : ℝ[X])
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ s in Ioi (1 : ℝ),
        t ^ γ * P.eval (t * s) * Real.exp (-(t * s)) * (1 - 1 / s) ^ m * s ^ (-(ν + 1)))
      (∫ s in Ioi (1 : ℝ),
        x ^ (γ - 1) * (laguerreStepOp γ P).eval (x * s) * Real.exp (-(x * s)) *
          (1 - 1 / s) ^ m * s ^ (-(ν + 1))) x := by
  set ε : ℝ := x / 2 with hε_def
  have hε : 0 < ε := half_pos hx
  set Q : ℝ[X] := laguerreStepOp γ P with hQ_def
  obtain ⟨C, hC0, hC⟩ := poly_eval_abs_le_const_mul_rpow Q (le_max_right (x + ε) 1)
  set M : ℝ := max (ε ^ (γ - 1)) ((x + ε) ^ (γ - 1))
  let F : ℝ → ℝ → ℝ := fun t s ↦
    t ^ γ * P.eval (t * s) * Real.exp (-(t * s)) * (1 - 1 / s) ^ m * s ^ (-(ν + 1))
  let F' : ℝ → ℝ → ℝ := fun t s ↦
    t ^ (γ - 1) * Q.eval (t * s) * Real.exp (-(t * s)) * (1 - 1 / s) ^ m * s ^ (-(ν + 1))
  have hle : ∀ᵐ s ∂(volume.restrict (Ioi (1 : ℝ))), ∀ t ∈ Metric.ball x ε,
      ‖F' t s‖ ≤ (M * C) * (s ^ ((Q.natDegree : ℝ) - (ν + 1)) * Real.exp (-(ε * s))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s) t ht
    have habs : |t - x| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    have ht_lo : ε < t := by linarith [(abs_lt.mp habs).1, hε_def]
    have ht_hi : t < x + ε := by linarith [(abs_lt.mp habs).2]
    have ht0 : 0 < t := hε.trans ht_lo
    have hpow_le : t ^ (γ - 1) ≤ M := by
      rcases le_or_gt 0 (γ - 1) with hγ | hγ
      · exact (Real.rpow_le_rpow ht0.le ht_hi.le hγ).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hε ht_lo.le hγ.le).trans (le_max_left _ _)
    exact norm_rpow_poly_exp_beta_le (Real.rpow_pos_of_pos ht0 _).le hpow_le hC0 ht_lo.le hs
      (hC t ht0 (ht_hi.le.trans (le_max_left _ _)) s hs)
  have hdiff : ∀ᵐ s ∂(volume.restrict (Ioi (1 : ℝ))),
      ∀ t ∈ Metric.ball x ε, HasDerivAt (F · s) (F' t s) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _ t ht
    have ht0 : 0 < t := hε.trans (by
      have habs : |t - x| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      linarith [(abs_lt.mp habs).1, hε_def])
    have hd_lin : HasDerivAt (fun u : ℝ ↦ u * s) s t := by
      simpa using (hasDerivAt_id t).mul_const s
    have hd := ((((Real.hasDerivAt_rpow_const (p := γ) (Or.inl ht0.ne')).mul
      (by simpa [Function.comp_def] using (P.hasDerivAt (t * s)).comp t hd_lin)).mul
      (by simpa using hd_lin.neg.exp)).mul_const ((1 - 1 / s) ^ m)).mul_const (s ^ (-(ν + 1)))
    refine hd.congr_deriv ?_
    have hpow : t ^ γ = t * t ^ (γ - 1) := by
      conv_lhs => rw [show γ = 1 + (γ - 1) by ring]
      rw [Real.rpow_add ht0, Real.rpow_one]
    dsimp only [F']; rw [hQ_def]
    simp only [laguerreStepOp_def, Pi.mul_apply, eval_sub, eval_add, eval_mul, eval_C, eval_X,
      hpow]
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x hε)
    (Eventually.of_forall fun t ↦
      (continuousOn_rpow_poly_exp_beta (t ^ γ) ν m P t).aestronglyMeasurable measurableSet_Ioi)
    (integrableOn_rpow_poly_exp_beta (Real.rpow_pos_of_pos hx γ).le ν m P hx)
    ((continuousOn_rpow_poly_exp_beta (x ^ (γ - 1)) ν m Q x).aestronglyMeasurable measurableSet_Ioi)
    hle
    ((integrableOn_rpow_mul_exp_neg_mul_Ioi_one ((Q.natDegree : ℝ) - (ν + 1)) hε).const_mul (M * C))
    hdiff).2

private lemma iteratedDeriv_integral_rpow_poly_exp (γ ν : ℝ) (m k : ℕ) (P : ℝ[X])
    {x : ℝ} (hx : 0 < x) :
    iteratedDeriv k
      (fun t : ℝ ↦ ∫ s in Ioi (1 : ℝ),
        t ^ ((k : ℝ) + γ) * P.eval (t * s) * Real.exp (-(t * s)) *
          (1 - 1 / s) ^ m * s ^ (-(ν + 1))) x =
      ∫ s in Ioi (1 : ℝ),
        x ^ γ * (laguerreRodriguesOp γ k P).eval (x * s) * Real.exp (-(x * s)) *
          (1 - 1 / s) ^ m * s ^ (-(ν + 1)) := by
  induction k generalizing γ x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k
          (fun t : ℝ ↦ ∫ s in Ioi (1 : ℝ),
            t ^ (((k + 1 : ℕ) : ℝ) + γ) * P.eval (t * s) * Real.exp (-(t * s)) *
              (1 - 1 / s) ^ m * s ^ (-(ν + 1))) =ᶠ[𝓝 x]
        fun t : ℝ ↦ ∫ s in Ioi (1 : ℝ),
          t ^ (γ + 1) * (laguerreRodriguesOp (γ + 1) k P).eval (t * s) * Real.exp (-(t * s)) *
            (1 - 1 / s) ^ m * s ^ (-(ν + 1)) := by
      filter_upwards [eventually_gt_nhds hx] with t ht
      simpa only [show (((k + 1 : ℕ) : ℝ) + γ) = (k : ℝ) + (γ + 1) by push_cast; ring] using
        ih (γ + 1) ht
    rw [hev.deriv_eq, laguerreRodriguesOp_succ]
    have hd := hasDerivAt_integral_rpow_poly_exp (γ + 1) ν m (laguerreRodriguesOp (γ + 1) k P) hx
    rw [add_sub_cancel_right] at hd; exact hd.deriv

/-- Change-of-variables representation of `mixedIConvFun`: for `0 < x`,
`mixedIConvFun α β ν n₂ m₁ m₂ x =
  ∫ s in Ioi (1 : ℝ), L_{m₁, m₂}^{(II | α, β)}(x s) e^{-x s} (1 - 1/s)^{n₂ - 1} s^{-(ν + 1)}`. -/
theorem mixedIConvFun_eq_integral_Ioi_one (α β ν : ℝ) (n₂ m₁ m₂ : ℕ) {x : ℝ} (hx : 0 < x) :
    mixedIConvFun α β ν n₂ m₁ m₂ x =
      ∫ s in Ioi (1 : ℝ), (multiLaguerreII α β m₁ m₂).eval (x * s) * Real.exp (-(x * s)) *
        (1 - 1 / s) ^ (n₂ - 1) * s ^ (-(ν + 1)) := by
  rw [mixedIConvFun_def]
  have hcomp := integral_comp_mul_left_Ioi
    (fun t : ℝ ↦ (multiLaguerreII α β m₁ m₂).eval t * Real.exp (-t) *
      (1 - x / t) ^ (n₂ - 1) * (x / t) ^ ν / t) (1 : ℝ) hx
  rw [mul_one, smul_eq_mul] at hcomp
  have h1 := congrArg (x * ·) hcomp.symm
  rw [← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul] at h1
  rw [h1, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 1 < s) ↦ ?_
  have hs0 : 0 < s := zero_lt_one.trans hs
  rw [show x / (x * s) = 1 / s by field_simp [hx.ne', hs0.ne'], one_div, Real.inv_rpow hs0.le,
    ← Real.rpow_neg hs0.le]
  have hpow : s ^ (-ν) * s⁻¹ = s ^ (-(ν + 1)) := by
    rw [← Real.rpow_neg_one s, ← Real.rpow_add hs0]; congr 1; ring
  rw [← hpow]; field_simp [hx.ne', hs0.ne']

/-- Continuity of `mixedIConvFun α β ν n₂ m₁ m₂` on `(0, ∞)`. -/
theorem continuousOn_mixedIConvFun (α β ν : ℝ) (n₂ m₁ m₂ : ℕ) :
    ContinuousOn (mixedIConvFun α β ν n₂ m₁ m₂) (Ioi 0) := fun x hx ↦ by
  have hd := hasDerivAt_integral_rpow_poly_exp 0 ν (n₂ - 1) (multiLaguerreII α β m₁ m₂) hx
  have heq : (fun t : ℝ ↦ ∫ s in Ioi (1 : ℝ),
        t ^ (0 : ℝ) * (multiLaguerreII α β m₁ m₂).eval (t * s) * Real.exp (-(t * s)) *
          (1 - 1 / s) ^ (n₂ - 1) * s ^ (-(ν + 1))) =ᶠ[𝓝 x]
      mixedIConvFun α β ν n₂ m₁ m₂ := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    rw [mixedIConvFun_eq_integral_Ioi_one α β ν n₂ m₁ m₂ ht]; simp only [Real.rpow_zero, one_mul]
  exact (hd.continuousAt.congr heq).continuousWithinAt

private def mixedBetaDensity (ν : ℝ) (n₂ : ℕ) (u : ℝ) : ℝ :=
  if u ∈ Ioo (0 : ℝ) 1 then (1 - u) ^ (n₂ - 1) * u ^ ν else 0

private lemma mixedBetaDensity_mul_rpow_eqOn (ν : ℝ) {n₂ : ℕ} (hn₂ : 1 ≤ n₂) (s : ℝ) :
    EqOn (fun u : ℝ ↦ mixedBetaDensity ν n₂ u * u ^ (s - 1))
      ((Ioo (0 : ℝ) 1).indicator (fun u : ℝ ↦ u ^ ((s + ν) - 1) * (1 - u) ^ ((n₂ : ℝ) - 1)))
      (Ioi 0) := by
  intro u _
  by_cases hu : u ∈ Ioo (0 : ℝ) 1
  · simp only [mixedBetaDensity, hu, ↓reduceIte, indicator_of_mem]
    rw [show (n₂ : ℝ) - 1 = ((n₂ - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hn₂, Nat.cast_one],
      Real.rpow_natCast, mul_assoc, ← Real.rpow_add hu.1, mul_comm ((1 - u) ^ (n₂ - 1))]
    congr 2; ring
  · simp [mixedBetaDensity, hu]

private lemma integrableOn_mixedBetaDensity_mul_rpow (ν : ℝ) {n₂ : ℕ} (hn₂ : 1 ≤ n₂)
    {s : ℝ} (hsν : 0 < s + ν) :
    IntegrableOn (fun u : ℝ ↦ mixedBetaDensity ν n₂ u * u ^ (s - 1)) (Ioi 0) := by
  have hint_Ioo : IntegrableOn (fun u : ℝ ↦ u ^ ((s + ν) - 1) * (1 - u) ^ ((n₂ : ℝ) - 1))
      (Ioo 0 1) :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := s + ν) (b := (n₂ : ℝ))).mpr
      ⟨hsν, by exact_mod_cast hn₂⟩
  exact (((integrable_indicator_iff measurableSet_Ioo).mpr hint_Ioo).integrableOn).congr_fun
    (fun u hu ↦ (mixedBetaDensity_mul_rpow_eqOn ν hn₂ s hu).symm) measurableSet_Ioi

private lemma realMellin_mixedBetaDensity (ν : ℝ) {n₂ : ℕ} (hn₂ : 1 ≤ n₂)
    {s : ℝ} (hsν : 0 < s + ν) :
    realMellin (mixedBetaDensity ν n₂) s = ((n₂ - 1)! : ℝ) / (ascPochhammer ℝ n₂).eval (s + ν) := by
  rw [realMellin_def,
    setIntegral_congr_fun measurableSet_Ioi (mixedBetaDensity_mul_rpow_eqOn ν hn₂ s),
    setIntegral_indicator measurableSet_Ioo,
    show Ioi (0 : ℝ) ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 from inter_eq_right.mpr Ioo_subset_Ioi_self,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow hsν (by exact_mod_cast hn₂),
    ProbabilityTheory.beta_eq_betaIntegralReal _ _ hsν (by exact_mod_cast hn₂),
    show ((n₂ : ℝ) : ℂ) = ((n₂ - 1 : ℕ) : ℂ) + 1 by
      have : n₂ - 1 + 1 = n₂ := Nat.sub_add_cancel hn₂; exact_mod_cast this.symm,
    Complex.betaIntegral_eval_nat_add_one_right (by simpa using hsν) (n₂ - 1),
    Nat.sub_add_cancel hn₂,
    show (((n₂ - 1)! : ℂ) / ∏ j ∈ range n₂, (((s + ν : ℝ) : ℂ) + (j : ℂ))) =
        ((((n₂ - 1)! : ℝ) / ∏ j ∈ range n₂, ((s + ν) + (j : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re, ascPochhammer_eval_prod_range]

private lemma mellinConv_beta_multiLaguerreII_eq (α β ν : ℝ) (n₂ m₁ m₂ : ℕ) {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi (0 : ℝ), t⁻¹ *
      (mixedBetaDensity ν n₂ (x / t) * ((multiLaguerreII α β m₁ m₂).eval t * Real.exp (-t)))) =
      mixedIConvFun α β ν n₂ m₁ m₂ x := by
  rw [mixedIConvFun_def]
  have hEq : EqOn (fun t : ℝ ↦ t⁻¹ * (mixedBetaDensity ν n₂ (x / t) *
        ((multiLaguerreII α β m₁ m₂).eval t * Real.exp (-t))))
      ((Ioi x).indicator (fun t : ℝ ↦ (multiLaguerreII α β m₁ m₂).eval t * Real.exp (-t) *
        (1 - x / t) ^ (n₂ - 1) * (x / t) ^ ν / t)) (Ioi 0) := by
    intro t (ht : 0 < t)
    by_cases hxt : x < t
    · have hmem : x / t ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hx ht, (div_lt_one ht).mpr hxt⟩
      simp only [mixedBetaDensity, hmem, ↓reduceIte, indicator_of_mem (Set.mem_Ioi.mpr hxt)]
      field_simp [ht.ne']
    · have hnot : x / t ∉ Ioo (0 : ℝ) 1 := fun h ↦ hxt ((div_lt_one ht).mp h.2)
      simp [mixedBetaDensity, hnot, Set.mem_Ioi, hxt]
  rw [setIntegral_congr_fun measurableSet_Ioi hEq, setIntegral_indicator measurableSet_Ioi,
    show Ioi (0 : ℝ) ∩ Ioi x = Ioi x from inter_eq_right.mpr (Ioi_subset_Ioi hx.le)]

/-- Integrability of `x ↦ mixedIConvFun α β ν n₂ m₁ m₂ x * x ^ (s - 1)` on `(0, ∞)` for
`1 ≤ n₂` and `max 0 (-ν) < s`. -/
theorem integrableOn_mixedIConvFun_mul_rpow (α β ν : ℝ) {n₂ : ℕ} (hn₂ : 1 ≤ n₂) (m₁ m₂ : ℕ)
    {s : ℝ} (hs : max 0 (-ν) < s) :
    IntegrableOn (fun x : ℝ ↦ mixedIConvFun α β ν n₂ m₁ m₂ x * x ^ (s - 1)) (Ioi 0) := by
  have hs0 : 0 < s := (le_max_left 0 (-ν)).trans_lt hs
  have hsν : 0 < s + ν := by linarith [(le_max_right 0 (-ν)).trans_lt hs]
  let f : ℝ → ℝ := mixedBetaDensity ν n₂
  let g : ℝ → ℝ := fun t ↦ (multiLaguerreII α β m₁ m₂).eval t * Real.exp (-t)
  have hmc : ∀ {h : ℝ → ℝ}, IntegrableOn (fun x : ℝ ↦ h x * x ^ (s - 1)) (Ioi 0) →
      MellinConvergent (fun x : ℝ ↦ (h x : ℂ)) (s : ℂ) := fun {h} hh ↦ by
    have hhm : AEStronglyMeasurable h (volume.restrict (Ioi 0)) := by
      refine (hh.aestronglyMeasurable.mul ((continuousOn_id.rpow_const (p := 1 - s)
        fun x (hx : 0 < x) ↦ Or.inl hx.ne').aestronglyMeasurable measurableSet_Ioi)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      change h x * x ^ (s - 1) * x ^ (1 - s) = h x
      rw [mul_assoc, ← Real.rpow_add hx, show s - 1 + (1 - s) = 0 by ring, Real.rpow_zero, mul_one]
    rw [MellinConvergent, mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hhm)]
    exact IntegrableOn.congr_fun hh.norm (fun x (hx : 0 < x) ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx _), Complex.norm_real,
        Real.norm_eq_abs, Complex.ofReal_re, mul_comm]) measurableSet_Ioi
  have hconv := MeasureTheory.hasMellin_mellinMulConv
    (hmc (integrableOn_mixedBetaDensity_mul_rpow ν hn₂ hsν))
    (hmc (integrableOn_multiLaguerreII_mul_exp_neg_rpow α β m₁ m₂ hs0))
  have hpt : ∀ x > 0,
      MeasureTheory.mellinMulConv (fun t : ℝ ↦ (f t : ℂ)) (fun t : ℝ ↦ (g t : ℂ)) x =
        (mixedIConvFun α β ν n₂ m₁ m₂ x : ℂ) := fun x hx ↦ by
    rw [MeasureTheory.mellinMulConv_eq_integral,
      ← mellinConv_beta_multiLaguerreII_eq α β ν n₂ m₁ m₂ hx,
      show (fun t : ℝ ↦ t⁻¹ • ((f (x / t) : ℂ) * (g t : ℂ))) =
        fun t : ℝ ↦ ((t⁻¹ * (f (x / t) * g t) : ℝ) : ℂ) by
          funext t; simp only [f, g, Complex.real_smul, Complex.ofReal_mul]]
    exact integral_ofReal
  have h1 : IntegrableOn
      (fun x : ℝ ↦ ((mixedIConvFun α β ν n₂ m₁ m₂ x * x ^ (s - 1) : ℝ) : ℂ)) (Ioi 0) :=
    IntegrableOn.congr_fun hconv.1 (fun x (hx : 0 < x) ↦ by
      rw [hpt x hx, smul_eq_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_cpow hx.le, ← Complex.ofReal_mul, mul_comm]) measurableSet_Ioi
  exact IntegrableOn.congr_fun (Complex.reCLM.integrable_comp h1) (fun _ _ ↦ by simp)
    measurableSet_Ioi

/-- Mellin transform of `mixedIConvFun α β ν n₂ m₁ m₂` for `1 ≤ n₂` and `max 0 (-ν) < s`. -/
theorem realMellin_mixedIConvFun (α β ν : ℝ) {n₂ : ℕ} (hn₂ : 1 ≤ n₂) (m₁ m₂ : ℕ)
    {s : ℝ} (hs : max 0 (-ν) < s) :
    realMellin (mixedIConvFun α β ν n₂ m₁ m₂) s =
      (-1 : ℝ) ^ (m₁ + m₂) * ((n₂ - 1)! : ℝ) * mixedTypeIMellin α β ν n₂ m₁ m₂ s := by
  have hs0 : 0 < s := (le_max_left 0 (-ν)).trans_lt hs
  have hsν : 0 < s + ν := by linarith [(le_max_right 0 (-ν)).trans_lt hs]
  rw [realMellin_congr_Ioi (fun _ hx ↦ (mellinConv_beta_multiLaguerreII_eq α β ν n₂ m₁ m₂ hx).symm),
    realMellin_mellinMulConv (integrableOn_mixedBetaDensity_mul_rpow ν hn₂ hsν)
      (integrableOn_multiLaguerreII_mul_exp_neg_rpow α β m₁ m₂ hs0),
    realMellin_mixedBetaDensity ν hn₂ hsν, realMellin_def,
    mellin_multiLaguerreII_mul_exp_neg α β m₁ m₂ hs0, mixedTypeIMellin_def]; ring

/-- **Mellin convolution representation** of the mixed type I function (repaired prefactor
`(-1)^{m₁ + m₂} / (n₂ - 1)!`): for any `(A, B)` realizing `mixedTypeIMellin α β ν n₂ m₁ m₂` on
`max 0 (-ν) < s`, `1 ≤ n₂`, and `0 < x`,
`typeIFun ν A B x = (-1)^{m₁ + m₂} / (n₂ - 1)! * mixedIConvFun α β ν n₂ m₁ m₂ x`. -/
theorem mixedTypeIFun_eq_mixedIConvFun {α β ν : ℝ} {n₂ m₁ m₂ : ℕ} (hn₂ : 1 ≤ n₂)
    {A B : ℝ[X]}
    (hM : ∀ s : ℝ, max 0 (-ν) < s →
      realMellin (typeIFun ν A B) s = mixedTypeIMellin α β ν n₂ m₁ m₂ s)
    {x : ℝ} (hx : 0 < x) :
    typeIFun ν A B x =
      (-1 : ℝ) ^ (m₁ + m₂) / ((n₂ - 1)! : ℝ) * mixedIConvFun α β ν n₂ m₁ m₂ x := by
  refine eqOn_Ioi_of_realMellin_eq (continuousOn_typeIFun ν A B)
    (g := fun t ↦ (-1 : ℝ) ^ (m₁ + m₂) / ((n₂ - 1)! : ℝ) * mixedIConvFun α β ν n₂ m₁ m₂ t)
    (continuousOn_const.mul (continuousOn_mixedIConvFun α β ν n₂ m₁ m₂))
    (fun _ hs ↦ integrableOn_typeIFun_mul_rpow ν A B hs)
    (fun _ hs ↦ IntegrableOn.congr_fun
      ((integrableOn_mixedIConvFun_mul_rpow α β ν hn₂ m₁ m₂ hs).const_mul
        ((-1 : ℝ) ^ (m₁ + m₂) / ((n₂ - 1)! : ℝ)))
      (fun _ _ ↦ by ring) measurableSet_Ioi)
    (fun s hs ↦ ?_) hx
  rw [hM s hs, realMellin_const_mul, realMellin_mixedIConvFun α β ν hn₂ m₁ m₂ hs]
  have hsign : (-1 : ℝ) ^ (m₁ + m₂) * (-1 : ℝ) ^ (m₁ + m₂) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hfac : ((n₂ - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n₂ - 1).factorial_ne_zero
  field_simp [hfac]; linear_combination -mixedTypeIMellin α β ν n₂ m₁ m₂ s * hsign

/-- **Line 886 counterexample**: refutes the literal `(-1)^{n₁ + n₂} / (n₂ - 1)!` prefactor
printed in Theorem `\label{mixedI_conv}` (line 886 of `MOP_ExpInt_Rev.tex`) under all standing
assumptions (`-1 < α, β, ν, α + ν, β + ν`, `α - β ∉ ℤ`, `n₂ ≤ n₁ + 1`, `1 ≤ n₂`,
`n₁ + n₂ = m₁ + m₂ + 1`): at `α = 0, β = 1/2, ν = 0, n = (0, 1), m = (0, 0), A = 0, B = 1, x = 1`,
the function evaluates to `E₁(1) > 0` whereas the literal expression gives `-E₁(1) < 0`. -/
theorem mixedI_conv_literal_counterexample :
    ∃ (α β ν : ℝ) (n₁ n₂ m₁ m₂ : ℕ) (A B : ℝ[X]) (x : ℝ),
      -1 < α ∧ -1 < β ∧ -1 < ν ∧ -1 < α + ν ∧ -1 < β + ν ∧
      (∀ k : ℤ, α - β ≠ k) ∧ n₂ ≤ n₁ + 1 ∧ 1 ≤ n₂ ∧ n₁ + n₂ = m₁ + m₂ + 1 ∧
      IsMixedTypeIMOP α β ν n₁ n₂ m₁ m₂ A B ∧
      (∀ s : ℝ, max 0 (-ν) < s →
        realMellin (typeIFun ν A B) s = mixedTypeIMellin α β ν n₂ m₁ m₂ s) ∧
      0 < x ∧
      typeIFun ν A B x ≠
        (-1 : ℝ) ^ (n₁ + n₂) / ((n₂ - 1)! : ℝ) * mixedIConvFun α β ν n₂ m₁ m₂ x := by
  have hM0 : ∀ s : ℝ, max (0 : ℝ) (-0) < s →
      realMellin (typeIFun 0 0 1) s = mixedTypeIMellin 0 (1 / 2) 0 1 0 0 s := fun s hs ↦ by
    have hs0 : 0 < s := (le_max_left (0 : ℝ) (-0)).trans_lt hs
    have hfun : EqOn (typeIFun 0 0 1) (expIntegral (0 + 1)) (Ioi 0) := fun t _ ↦ by
      rw [typeIFun_def]; simp
    rw [realMellin_congr_Ioi hfun, realMellin_expIntegral hs0 (by linarith), mixedTypeIMellin_def]
    simp
  refine ⟨0, 1 / 2, 0, 0, 1, 0, 0, 0, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, by decide, by decide, by decide, ?_, hM0, by norm_num, ?_⟩
  · intro k hk
    have h2 : (2 : ℝ) * (k : ℝ) = -1 := by linarith
    have h2z : (2 : ℤ) * k = -1 := by exact_mod_cast h2
    omega
  · exact ⟨by simp, by simp, fun k hk ↦ by omega, fun k hk ↦ by omega⟩
  · have hpos : 0 < typeIFun 0 0 1 1 := by
      rw [typeIFun_def]; simp [expIntegral_pos 1 zero_lt_one]
    have hrep := mixedTypeIFun_eq_mixedIConvFun (α := 0) (β := 1 / 2) (ν := 0)
      (n₂ := 1) (m₁ := 0) (m₂ := 0) le_rfl hM0 zero_lt_one
    simp only [pow_zero, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one,
      one_mul, zero_add, pow_one] at hrep ⊢
    rw [← hrep]
    linarith

/-- **Rodrigues formula for mixed type I functions** (repaired prefactor
`+1 / ((n₂ - 1)! * (ν + 1)_{n₂ - 1})`): for `1 ≤ n₂`, `ν ∉ ℤ_{≤ -1}`, `(A, B)` realizing
`mixedTypeIMellin α β ν n₂ m₁ m₂` on `max 0 (-ν) < s`, and `0 < x`,
`typeIFun ν A B x =
  1 / ((n₂ - 1)! * (ν + 1)_{n₂ - 1}) * x^{-α} *
    d^{m₁}/dx^{m₁}[x^{m₁ + α - β} *
      d^{m₂}/dx^{m₂}[x^{m₂ + β} e^{-x} d^{n₂ - 1}/dx^{n₂ - 1}[x^{n₂ - 1} e^x E_{ν+1}(x)]]]`. -/
theorem mixedTypeIFun_rodrigues {α β ν : ℝ} {n₂ m₁ m₂ : ℕ} (hn₂ : 1 ≤ n₂)
    (hν : ∀ k : ℕ, ν ≠ -((k + 1 : ℕ) : ℝ)) {A B : ℝ[X]}
    (hM : ∀ s : ℝ, max 0 (-ν) < s →
      realMellin (typeIFun ν A B) s = mixedTypeIMellin α β ν n₂ m₁ m₂ s)
    {x : ℝ} (hx : 0 < x) :
    typeIFun ν A B x =
      1 / (((n₂ - 1)! : ℝ) * (ascPochhammer ℝ (n₂ - 1)).eval (ν + 1)) *
        x ^ (-α) * iteratedDeriv m₁ (fun t ↦ t ^ ((m₁ : ℝ) + α - β) *
          iteratedDeriv m₂ (fun u ↦ u ^ ((m₂ : ℝ) + β) * Real.exp (-u) *
            iteratedDeriv (n₂ - 1)
              (fun v ↦ v ^ (n₂ - 1) * (Real.exp v * expIntegral (ν + 1) v)) u) t) x := by
  let cν : ℝ := (ascPochhammer ℝ (n₂ - 1)).eval (ν + 1)
  let Q : ℝ[X] := laguerreRodriguesOp β m₂ 1
  have hinner_m₂ : (fun u : ℝ ↦ u ^ ((m₂ : ℝ) + β) * Real.exp (-u) *
        iteratedDeriv (n₂ - 1)
          (fun v ↦ v ^ (n₂ - 1) * (Real.exp v * expIntegral (ν + 1) v)) u) =ᶠ[𝓝 x]
      fun u ↦ cν * ∫ s in Ioi (1 : ℝ),
        u ^ ((m₂ : ℝ) + β) * (1 : ℝ[X]).eval (u * s) * Real.exp (-(u * s)) *
          (1 - 1 / s) ^ (n₂ - 1) * s ^ (-(ν + 1)) := by
    filter_upwards [eventually_gt_nhds hx] with u hu
    rw [iteratedDeriv_pow_mul_exp_mul_expIntegral ν (n₂ - 1) hu]
    have hexp : Real.exp (-u) * Real.exp u = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hre : u ^ ((m₂ : ℝ) + β) * Real.exp (-u) * (cν * Real.exp u *
          ∫ t in Ioi (1 : ℝ), Real.exp (-(u * t)) * (1 - 1 / t) ^ (n₂ - 1) * t ^ (-(ν + 1))) =
        cν * (u ^ ((m₂ : ℝ) + β) *
          ∫ s in Ioi (1 : ℝ), Real.exp (-(u * s)) * (1 - 1 / s) ^ (n₂ - 1) * s ^ (-(ν + 1))) := by
      linear_combination (u ^ ((m₂ : ℝ) + β) * cν *
        ∫ t in Ioi (1 : ℝ), Real.exp (-(u * t)) * (1 - 1 / t) ^ (n₂ - 1) * t ^ (-(ν + 1))) * hexp
    change u ^ ((m₂ : ℝ) + β) * Real.exp (-u) * (cν * Real.exp u *
        ∫ t in Ioi (1 : ℝ), Real.exp (-(u * t)) * (1 - 1 / t) ^ (n₂ - 1) * t ^ (-(ν + 1))) = _
    rw [hre, ← integral_const_mul]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      simp only [eval_one, mul_one]; ring
  have hinner_m₁ : (fun t : ℝ ↦ t ^ ((m₁ : ℝ) + α - β) *
        iteratedDeriv m₂ (fun u ↦ u ^ ((m₂ : ℝ) + β) * Real.exp (-u) *
          iteratedDeriv (n₂ - 1)
            (fun v ↦ v ^ (n₂ - 1) * (Real.exp v * expIntegral (ν + 1) v)) u) t) =ᶠ[𝓝 x]
      fun t ↦ cν * ∫ s in Ioi (1 : ℝ),
        t ^ ((m₁ : ℝ) + α) * Q.eval (t * s) * Real.exp (-(t * s)) *
          (1 - 1 / s) ^ (n₂ - 1) * s ^ (-(ν + 1)) := by
    filter_upwards [hinner_m₂.eventuallyEq_nhds, eventually_gt_nhds hx] with t h₂t ht
    rw [h₂t.iteratedDeriv_eq m₂, iteratedDeriv_const_mul_field,
      iteratedDeriv_integral_rpow_poly_exp β ν (n₂ - 1) m₂ 1 ht]
    have hpow : t ^ ((m₁ : ℝ) + α - β) * t ^ β = t ^ ((m₁ : ℝ) + α) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    have hpull : ∫ s in Ioi (1 : ℝ), t ^ β * Q.eval (t * s) * Real.exp (-(t * s)) *
          (1 - 1 / s) ^ (n₂ - 1) * s ^ (-(ν + 1)) =
        t ^ β * ∫ s in Ioi (1 : ℝ), Q.eval (t * s) * Real.exp (-(t * s)) *
          (1 - 1 / s) ^ (n₂ - 1) * s ^ (-(ν + 1)) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    rw [hpull, show t ^ ((m₁ : ℝ) + α - β) * (cν * (t ^ β *
          ∫ s in Ioi (1 : ℝ), Q.eval (t * s) * Real.exp (-(t * s)) *
            (1 - 1 / s) ^ (n₂ - 1) * s ^ (-(ν + 1)))) =
        cν * (t ^ ((m₁ : ℝ) + α) * ∫ s in Ioi (1 : ℝ),
          Q.eval (t * s) * Real.exp (-(t * s)) * (1 - 1 / s) ^ (n₂ - 1) * s ^ (-(ν + 1))) by
      linear_combination (cν * ∫ s in Ioi (1 : ℝ), Q.eval (t * s) * Real.exp (-(t * s)) *
        (1 - 1 / s) ^ (n₂ - 1) * s ^ (-(ν + 1))) * hpow]
    congr 1; rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [hinner_m₁.iteratedDeriv_eq m₁, iteratedDeriv_const_mul_field,
    iteratedDeriv_integral_rpow_poly_exp α ν (n₂ - 1) m₁ Q hx]
  have hlag : laguerreRodriguesOp α m₁ Q =
      C ((-1 : ℝ) ^ (m₁ + m₂)) * multiLaguerreII α β m₁ m₂ := by
    rw [multiLaguerreII_def, ← mul_assoc, ← map_mul, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
      one_pow, map_one, one_mul]
  have hpull : ∫ s in Ioi (1 : ℝ), x ^ α * (laguerreRodriguesOp α m₁ Q).eval (x * s) *
        Real.exp (-(x * s)) * (1 - 1 / s) ^ (n₂ - 1) * s ^ (-(ν + 1)) =
      (x ^ α * (-1 : ℝ) ^ (m₁ + m₂)) * mixedIConvFun α β ν n₂ m₁ m₂ x := by
    rw [mixedIConvFun_eq_integral_Ioi_one α β ν n₂ m₁ m₂ hx, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [hlag, eval_mul, eval_C]; ring
  rw [hpull, mixedTypeIFun_eq_mixedIConvFun hn₂ hM hx]
  have hxa : x ^ (-α) * x ^ α = 1 := by rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
  have hcν_ne : cν ≠ 0 := ascPochhammer_eval_add_one_ne_zero hν (n₂ - 1)
  have hfac_ne : ((n₂ - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n₂ - 1).factorial_ne_zero
  rw [show 1 / (((n₂ - 1)! : ℝ) * cν) * x ^ (-α) *
        (cν * (x ^ α * (-1 : ℝ) ^ (m₁ + m₂) * mixedIConvFun α β ν n₂ m₁ m₂ x)) =
      (1 / (((n₂ - 1)! : ℝ) * cν)) * (cν * (x ^ (-α) * x ^ α) *
        ((-1 : ℝ) ^ (m₁ + m₂) * mixedIConvFun α β ν n₂ m₁ m₂ x)) by ring,
    hxa, mul_one]
  field_simp [hcν_ne, hfac_ne]

/-- **Line 905 counterexample (sign discrepancy)**: refutes the literal
`(-1)^{n₁ + n₂} / (ν + 1)_{n₂ - 1}` prefactor in the Rodrigues formula (line 905 of
`MOP_ExpInt_Rev.tex`) under all standing assumptions: at `α = 0, β = 1/2, ν = 0, n = (0, 1)`,
`m = (0, 0), A = 0, B = 1, x = 1`, the literal formula evaluates to `-E₁(1) < 0` whereas
`typeIFun 0 0 1 1 = E₁(1) > 0`. -/
theorem mixedI_rodrigues_literal_counterexample :
    ∃ (α β ν : ℝ) (n₁ n₂ m₁ m₂ : ℕ) (A B : ℝ[X]) (x : ℝ),
      -1 < α ∧ -1 < β ∧ -1 < ν ∧ -1 < α + ν ∧ -1 < β + ν ∧
      (∀ k : ℤ, α - β ≠ k) ∧ n₂ ≤ n₁ + 1 ∧ 1 ≤ n₂ ∧ n₁ + n₂ = m₁ + m₂ + 1 ∧
      IsMixedTypeIMOP α β ν n₁ n₂ m₁ m₂ A B ∧
      (∀ s : ℝ, max 0 (-ν) < s →
        realMellin (typeIFun ν A B) s = mixedTypeIMellin α β ν n₂ m₁ m₂ s) ∧
      0 < x ∧
      typeIFun ν A B x ≠
        (-1 : ℝ) ^ (n₁ + n₂) / (ascPochhammer ℝ (n₂ - 1)).eval (ν + 1) *
          x ^ (-α) * iteratedDeriv m₁ (fun t ↦ t ^ ((m₁ : ℝ) + α - β) *
            iteratedDeriv m₂ (fun u ↦ u ^ ((m₂ : ℝ) + β) * Real.exp (-u) *
              iteratedDeriv (n₂ - 1)
                (fun v ↦ v ^ (n₂ - 1) * (Real.exp v * expIntegral (ν + 1) v)) u) t) x := by
  have hM0 : ∀ s : ℝ, max (0 : ℝ) (-0) < s →
      realMellin (typeIFun 0 0 1) s = mixedTypeIMellin 0 (1 / 2) 0 1 0 0 s := fun s hs ↦ by
    have hs0 : 0 < s := (le_max_left (0 : ℝ) (-0)).trans_lt hs
    have hfun : EqOn (typeIFun 0 0 1) (expIntegral (0 + 1)) (Ioi 0) := fun t _ ↦ by
      rw [typeIFun_def]; simp
    rw [realMellin_congr_Ioi hfun, realMellin_expIntegral hs0 (by linarith), mixedTypeIMellin_def]
    simp
  refine ⟨0, 1 / 2, 0, 0, 1, 0, 0, 0, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, by decide, by decide, by decide, ?_, hM0, by norm_num, ?_⟩
  · intro k hk
    have h2 : (2 : ℝ) * (k : ℝ) = -1 := by linarith
    have h2z : (2 : ℤ) * k = -1 := by exact_mod_cast h2
    omega
  · exact ⟨by simp, by simp, fun k hk ↦ by omega, fun k hk ↦ by omega⟩
  · have hpos : 0 < typeIFun 0 0 1 1 := by
      rw [typeIFun_def]; simp [expIntegral_pos 1 zero_lt_one]
    simp only [pow_one, Nat.sub_self, ascPochhammer_zero, eval_one, div_one, neg_zero,
      Real.rpow_zero, mul_one, Nat.cast_zero, zero_add, zero_sub, iteratedDeriv_zero,
      pow_zero, one_mul, one_div, Real.one_rpow]
    have hexp : Real.exp (-1) * Real.exp 1 = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hval : typeIFun 0 0 1 1 = expIntegral 1 1 := by rw [typeIFun_def]; simp
    rw [show -1 * (Real.exp (-1) * (Real.exp 1 * expIntegral 1 1)) =
        -(Real.exp (-1) * Real.exp 1 * expIntegral 1 1) by ring, hexp, one_mul, ← hval]
    linarith

/-- **Line 905 counterexample (missing `(n₂ - 1)!` denominator)**: even at an index where
`(-1)^{n₁ + n₂} = +1` (so the sign matches), the literal Rodrigues display on line 905 of
`MOP_ExpInt_Rev.tex` differs from `typeIFun` by `(n₂ - 1)! = 2` at `α = 0, β = 1/2, ν = 0`,
`n = (3, 3)`, `m = (5, 0)`. -/
theorem mixedI_rodrigues_missing_factorial_counterexample :
    ∃ (α β ν : ℝ) (n₁ n₂ m₁ m₂ : ℕ) (A B : ℝ[X]) (x : ℝ),
      -1 < α ∧ -1 < β ∧ -1 < ν ∧ -1 < α + ν ∧ -1 < β + ν ∧
      (∀ k : ℤ, α - β ≠ k) ∧ n₂ ≤ n₁ + 1 ∧ 1 ≤ n₂ ∧ n₁ + n₂ = m₁ + m₂ + 1 ∧
      IsMixedTypeIMOP α β ν n₁ n₂ m₁ m₂ A B ∧
      (∀ s : ℝ, max 0 (-ν) < s →
        realMellin (typeIFun ν A B) s = mixedTypeIMellin α β ν n₂ m₁ m₂ s) ∧
      (-1 : ℝ) ^ (n₁ + n₂) = 1 ∧ 0 < x ∧
      let rhs := (-1 : ℝ) ^ (n₁ + n₂) / (ascPochhammer ℝ (n₂ - 1)).eval (ν + 1) *
        x ^ (-α) * iteratedDeriv m₁ (fun t ↦ t ^ ((m₁ : ℝ) + α - β) *
          iteratedDeriv m₂ (fun u ↦ u ^ ((m₂ : ℝ) + β) * Real.exp (-u) *
            iteratedDeriv (n₂ - 1)
              (fun v ↦ v ^ (n₂ - 1) * (Real.exp v * expIntegral (ν + 1) v)) u) t) x
      typeIFun ν A B x ≠ rhs ∧ typeIFun ν A B x ≠ -rhs := by
  have hαβ : ∀ k : ℤ, (0 : ℝ) - 1 / 2 ≠ k := fun k hk ↦ by
    have h2z : (2 : ℤ) * k = -1 := by exact_mod_cast (by linarith : (2 : ℝ) * (k : ℝ) = -1)
    omega
  have hν : ∀ k : ℕ, (0 : ℝ) ≠ -((k + 1 : ℕ) : ℝ) := fun k hk ↦ by
    have : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    linarith
  obtain ⟨A, B, hAB, hM⟩ := exists_isMixedTypeIMOP_realMellin (α := 0) (β := 1 / 2) (ν := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hν (n₁ := 3) (n₂ := 3) (m₁ := 5)
    (m₂ := 0) (by decide) (by decide)
  have hm_pos : 0 < realMellin (typeIFun 0 A B) (1 / 2) := by
    rw [hM (1 / 2) (by norm_num), mixedTypeIMellin_def]
    simp only [zero_add, ascPochhammer_zero, eval_one, mul_one]
    exact mul_pos
      (div_pos (Real.Gamma_pos_of_pos (by norm_num))
        (ascPochhammer_eval_pos_of_pos (by norm_num) 3))
      (ascPochhammer_eval_pos_of_pos (by norm_num) 5)
  have hx_ne : ∃ x : ℝ, 0 < x ∧ typeIFun 0 A B x ≠ 0 := by
    by_contra h0
    push Not at h0
    have hz : realMellin (typeIFun 0 A B) (1 / 2) = 0 := by
      rw [realMellin_def, setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        rw [h0 x hx, zero_mul]]
    linarith
  obtain ⟨x, hx0, hfx⟩ := hx_ne
  refine ⟨0, 1 / 2, 0, 3, 3, 5, 0, A, B, x, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hαβ, by decide, by decide, by decide, hAB, hM, by norm_num, hx0, ?_⟩
  have hrod := mixedTypeIFun_rodrigues (n₂ := 3) (m₁ := 5) (m₂ := 0) (by decide) hν hM hx0
  have hfac2 : ((3 - 1)! : ℝ) = 2 := by norm_num
  have hp2 : (ascPochhammer ℝ (3 - 1)).eval ((0 : ℝ) + 1) ≠ 0 :=
    (ascPochhammer_eval_pos_of_pos (by norm_num) 2).ne'
  have hsign : (-1 : ℝ) ^ (3 + 3) = 1 := by norm_num
  rw [mul_assoc (1 / _), hfac2] at hrod
  have htwo : ∀ D : ℝ, (-1 : ℝ) ^ (3 + 3) / (ascPochhammer ℝ (3 - 1)).eval (0 + 1) * D =
      2 * (1 / (2 * (ascPochhammer ℝ (3 - 1)).eval (0 + 1)) * D) := fun D ↦ by
    rw [hsign]; field_simp [hp2]
  dsimp only
  rw [mul_assoc ((-1 : ℝ) ^ (3 + 3) / (ascPochhammer ℝ (3 - 1)).eval (0 + 1)), htwo, ← hrod]
  exact ⟨fun h ↦ hfx (by linarith), fun h ↦ hfx (by linarith)⟩

end MixedConvolutionAndRodrigues

/-! ### Canonical `MultipleOrthogonal` Bridges -/

section CanonicalMultipleOrthogonal

/-- Type I boundary reduction (`m₂ = 0`, Section 4.1, line 841 of `MOP_ExpInt_Rev.tex`):
for `-1 < α`, `-1 < α + ν`, and `n₁ + n₂ ≤ m₁ + 1`, any nonzero pair `(A, B)` satisfying
`IsMixedTypeIMOP α β ν n₁ n₂ m₁ 0 A B` defines a canonical
`Polynomial.IsTypeIMultipleOrthogonalOn` vector on `(0, ∞)` with weights
`![fun x ↦ x ^ α * Real.exp (-x), fun x ↦ x ^ α * expIntegral (ν + 1) x]` and multi-index
`![n₁, n₂]`. -/
theorem isTypeIMultipleOrthogonalOn_of_isMixedTypeIMOP_zero_right {α β ν : ℝ}
    (hα : -1 < α) (hαν : -1 < α + ν) {n₁ n₂ m₁ : ℕ}
    (hnm : n₁ + n₂ ≤ m₁ + 1) {A B : ℝ[X]}
    (hAB : IsMixedTypeIMOP α β ν n₁ n₂ m₁ 0 A B) (hne : A ≠ 0 ∨ B ≠ 0) :
    Polynomial.IsTypeIMultipleOrthogonalOn (Ioi (0 : ℝ))
      ![fun x : ℝ ↦ x ^ α * Real.exp (-x), fun x : ℝ ↦ x ^ α * expIntegral (ν + 1) x]
      ![n₁, n₂] ![A, B] := by
  obtain ⟨hA, hB, horth1, _⟩ := hAB
  have hmo := (isTypeIMultipleOrthogonalOn_iff_isTypeIMOP hα hαν n₁ n₂ A B).mpr
    ⟨hne, (IsTypeIMOP_def α ν n₁ n₂ A B).mpr ⟨hA, hB, fun k hk ↦ horth1 k (by omega)⟩⟩
  have hw : (![gammaWeight α, expIntWeight α ν] : Fin 2 → ℝ → ℝ) =
      ![fun x : ℝ ↦ x ^ α * Real.exp (-x), fun x : ℝ ↦ x ^ α * expIntegral (ν + 1) x] := by
    funext j; fin_cases j <;> funext x
    · exact gammaWeight_def α x
    · exact expIntWeight_def α ν x
  rwa [hw] at hmo

/-- Type II boundary reduction (`n₂ = 0`, Section 4.1, line 841 of `MOP_ExpInt_Rev.tex`):
for `-1 < α` and `-1 < β`, any nonzero polynomial `A` of degree at most `m₁ + m₂` in a pair
`(A, B)` satisfying `IsMixedTypeIMOP α β ν n₁ 0 m₁ m₂ A B` is Type II multiple orthogonal on
`(0, ∞)` with respect to weights
`![fun x ↦ x ^ α * Real.exp (-x), fun x ↦ x ^ β * Real.exp (-x)]` and multi-index
`![m₁, m₂]`. -/
theorem isTypeIIMultipleOrthogonalOn_of_isMixedTypeIMOP_zero_left {α β ν : ℝ}
    (hα : -1 < α) (hβ : -1 < β) {n₁ m₁ m₂ : ℕ} {A B : ℝ[X]}
    (hAB : IsMixedTypeIMOP α β ν n₁ 0 m₁ m₂ A B)
    (hAne : A ≠ 0) (hAdeg : A.natDegree ≤ m₁ + m₂) :
    Polynomial.IsTypeIIMultipleOrthogonalOn (Ioi (0 : ℝ))
      ![fun x : ℝ ↦ x ^ α * Real.exp (-x), fun x : ℝ ↦ x ^ β * Real.exp (-x)]
      ![m₁, m₂] A := by
  obtain ⟨_, hBdeg, horth1, horth2⟩ := hAB
  have hB0 : B = 0 := by
    ext m
    exact (Polynomial.degree_lt_iff_coeff_zero B 0).mp hBdeg m (Nat.zero_le m)
  have hfun_eq : ∀ x : ℝ, typeIFun ν A B x = A.eval x * Real.exp (-x) := fun x ↦ by
    rw [typeIFun_def, hB0, eval_zero, zero_mul, add_zero]
  refine
    { ne_zero := hAne
      natDegree_le := by simpa using hAdeg
      ortho := fun j k hk ↦ ?_ }
  fin_cases j
  · change k < m₁ at hk
    change MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ A.eval x * x ^ k * (x ^ α * Real.exp (-x))) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), A.eval x * x ^ k * (x ^ α * Real.exp (-x)) = 0
    have hs : max (0 : ℝ) (-0) < α + (k : ℝ) + 1 :=
      max_lt (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hint0 := integrableOn_typeIFun_mul_rpow 0 A 0 hs
    have hcongr : EqOn (fun x : ℝ ↦ A.eval x * x ^ k * (x ^ α * Real.exp (-x)))
        (fun x : ℝ ↦ typeIFun 0 A 0 x * x ^ (α + (k : ℝ) + 1 - 1)) (Ioi 0) :=
      fun x (hx : 0 < x) ↦ by
        dsimp only
        rw [typeIFun_def, eval_zero, zero_mul, add_zero, add_sub_cancel_right,
          ← Real.rpow_natCast x k, Real.rpow_add hx]
        ring
    refine ⟨hint0.congr_fun (fun x hx ↦ (hcongr hx).symm) measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_]
    · exact horth1 k hk
    · rw [hfun_eq, ← Real.rpow_natCast x k, Real.rpow_add hx]
      ring
  · change k < m₂ at hk
    change MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ A.eval x * x ^ k * (x ^ β * Real.exp (-x))) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), A.eval x * x ^ k * (x ^ β * Real.exp (-x)) = 0
    have hs : max (0 : ℝ) (-0) < β + (k : ℝ) + 1 :=
      max_lt (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hint0 := integrableOn_typeIFun_mul_rpow 0 A 0 hs
    have hcongr : EqOn (fun x : ℝ ↦ A.eval x * x ^ k * (x ^ β * Real.exp (-x)))
        (fun x : ℝ ↦ typeIFun 0 A 0 x * x ^ (β + (k : ℝ) + 1 - 1)) (Ioi 0) :=
      fun x (hx : 0 < x) ↦ by
        dsimp only
        rw [typeIFun_def, eval_zero, zero_mul, add_zero, add_sub_cancel_right,
          ← Real.rpow_natCast x k, Real.rpow_add hx]
        ring
    refine ⟨hint0.congr_fun (fun x hx ↦ (hcongr hx).symm) measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_]
    · exact horth2 k hk
    · rw [hfun_eq, ← Real.rpow_natCast x k, Real.rpow_add hx]
      ring

end CanonicalMultipleOrthogonal

end Papers.arxiv_2211_04858

end
