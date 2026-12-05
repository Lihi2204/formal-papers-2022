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
public import Papers.arxiv_2211_04858.Laguerre
public import Papers.arxiv_2211_04858.Weights

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Type I Multiple Orthogonal Polynomials: Definitions, Mellin Transform, Existence, and Uniqueness

Formalizes the core definitions and Mellin-transform characterization of Section 2.1 of Walter Van
Assche and Thomas Wolfs, *"Multiple orthogonal polynomials associated with the exponential
integral"* (`arXiv:2211.04858`):

1. **Core definitions**: `typeIFun`, `IsTypeIMOP`, `IsNonzeroTypeIMOP`, `IsNormalizedTypeIMOP`,
   `typeIMellin`, `typeINormConst`, `typeIConvFun`, and `typeINormFun`.
2. **Mellin transform, existence, uniqueness, and degrees**: determines `realMellin` of any
   (normalized) type I function for `m ≤ n + 1`, proves unique existence for all `ν ∉ ℤ_{≤ -1}`,
   establishes maximal degrees (`B.natDegree = m - 1` unconditionally and `A.natDegree = n - 1`
   whenever `m ≤ n` or `-1 < ν`), and exhibits a degree drop for `A` at `(n, m) = (2, 3)` when
   `ν < -1`.
3. **Canonical `MultipleOrthogonal` bridges**: characterizes `(A, B)` in terms of
   `Polynomial.IsTypeIMultipleOrthogonalOn` and `Polynomial.IsNormalTypeIOn` on `(0, ∞)` with
   weights `(gammaWeight α, expIntWeight α ν)`.

## Source correspondence

Corresponds to `MOP_ExpInt_Rev.tex` (`arXiv:2211.04858`):
* Section 2 (lines 140–152): `typeIFun`, `IsTypeIMOP`, `IsNonzeroTypeIMOP`,
  `IsNormalizedTypeIMOP`.
* Section 2.1, Lemma `\label{I_Mellin_lem}`, `\eqref{I_Mellin}`–`\eqref{I_norm_ct}`
  (lines 162–186): `typeIMellin`, `typeINormConst`, `realMellin_typeIFun_of_isNormalizedTypeIMOP`,
  `existsUnique_isNormalizedTypeIMOP`.

## Source note on degrees when `ν < -1`

In Section 1 (line 120), perfectness is established via the Nikishin representation for `-1 < ν`,
guaranteeing `A.natDegree = n - 1` and `B.natDegree = m - 1` for all `m ≤ n + 1`. When `ν < -1`
(`ν ∉ ℤ_{≤ -1}`), existence, uniqueness, and `B.natDegree = m - 1` hold for all `m ≤ n + 1`, and
`A.natDegree = n - 1` holds for all `m ≤ n`; on the superdiagonal `m = n + 1` (`n ≥ 2`),
`A.natDegree` can drop below `n - 1` when `(α + ν + n + 1)_{2n} = n! (ν + 1)_n`, as witnessed by
`typeI_degree_drop_counterexample` at `(n, m) = (2, 3)`, `α = (3 + √721) / 2`, `ν = -α`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04858

open Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology

/-! ### Core Definitions -/

section CoreDefs

/-- The type I function $F(x) = A(x) e^{-x} + B(x) E_{\nu + 1}(x)$ associated with `(A, B)`. -/
def typeIFun (ν : ℝ) (A B : ℝ[X]) (x : ℝ) : ℝ :=
  A.eval x * Real.exp (-x) + B.eval x * expIntegral (ν + 1) x

/-- Definitional unfolding of `typeIFun`. -/
theorem typeIFun_def (ν : ℝ) (A B : ℝ[X]) (x : ℝ) :
    typeIFun ν A B x = A.eval x * Real.exp (-x) + B.eval x * expIntegral (ν + 1) x := by rfl

/-- Type I multiple orthogonality condition for multi-index `(n, m)` with weights
`(x^α e^{-x}, x^α E_{ν + 1}(x))`. -/
def IsTypeIMOP (α ν : ℝ) (n m : ℕ) (A B : ℝ[X]) : Prop :=
  A.degree < (n : WithBot ℕ) ∧ B.degree < (m : WithBot ℕ) ∧
    ∀ k : ℕ, k + 1 < n + m → ∫ x in Ioi (0 : ℝ), typeIFun ν A B x * x ^ (α + (k : ℝ)) = 0

/-- Definitional unfolding of `IsTypeIMOP`. -/
theorem IsTypeIMOP_def (α ν : ℝ) (n m : ℕ) (A B : ℝ[X]) :
    IsTypeIMOP α ν n m A B ↔ A.degree < (n : WithBot ℕ) ∧ B.degree < (m : WithBot ℕ) ∧
      ∀ k : ℕ, k + 1 < n + m → ∫ x in Ioi (0 : ℝ), typeIFun ν A B x * x ^ (α + (k : ℝ)) = 0 := by
  rfl

/-- Normalized type I multiple orthogonal polynomial pair `(A, B)`. -/
def IsNormalizedTypeIMOP (α ν : ℝ) (n m : ℕ) (A B : ℝ[X]) : Prop :=
  IsTypeIMOP α ν n m A B ∧
    ∫ x in Ioi (0 : ℝ), typeIFun ν A B x * x ^ (α + ((n + m - 1 : ℕ) : ℝ)) = 1

/-- Definitional unfolding of `IsNormalizedTypeIMOP`. -/
theorem IsNormalizedTypeIMOP_def (α ν : ℝ) (n m : ℕ) (A B : ℝ[X]) :
    IsNormalizedTypeIMOP α ν n m A B ↔ IsTypeIMOP α ν n m A B ∧
      ∫ x in Ioi (0 : ℝ), typeIFun ν A B x * x ^ (α + ((n + m - 1 : ℕ) : ℝ)) = 1 := by rfl

/-- Unnormalized type I Mellin transform
$\hat{F}_{n,m}(s) = \frac{\Gamma(s)}{(s + \nu)_m} (\alpha + 1 - s)_{n + m - 1}$. -/
def typeIMellin (α ν : ℝ) (n m : ℕ) (s : ℝ) : ℝ :=
  Real.Gamma s / (ascPochhammer ℝ m).eval (s + ν) *
    (ascPochhammer ℝ (n + m - 1)).eval (α + 1 - s)

/-- Definitional unfolding of `typeIMellin`. -/
theorem typeIMellin_def (α ν : ℝ) (n m : ℕ) (s : ℝ) :
    typeIMellin α ν n m s = Real.Gamma s / (ascPochhammer ℝ m).eval (s + ν) *
      (ascPochhammer ℝ (n + m - 1)).eval (α + 1 - s) := by rfl

/-- Normalization constant $\mathcal{F}_{n,m}$ for the type I Mellin transform. -/
def typeINormConst (α ν : ℝ) (n m : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n + m - 1) * (ascPochhammer ℝ (n + 2 * m - 1)).eval (α + ν + 1) /
    (((n + m - 1)! : ℝ) * (ascPochhammer ℝ (n + m - 1)).eval (α + 1) *
      (ascPochhammer ℝ (n + m - 1)).eval (α + ν + 1) * Real.Gamma (α + 1))

/-- Definitional unfolding of `typeINormConst`. -/
theorem typeINormConst_def (α ν : ℝ) (n m : ℕ) :
    typeINormConst α ν n m =
      (-1 : ℝ) ^ (n + m - 1) * (ascPochhammer ℝ (n + 2 * m - 1)).eval (α + ν + 1) /
        (((n + m - 1)! : ℝ) * (ascPochhammer ℝ (n + m - 1)).eval (α + 1) *
          (ascPochhammer ℝ (n + m - 1)).eval (α + ν + 1) * Real.Gamma (α + 1)) := by rfl

/-- Unnormalized type I convolution integral for `1 ≤ m`. -/
def typeIConvFun (α ν : ℝ) (n m : ℕ) (x : ℝ) : ℝ :=
  ∫ t in Ioi x, (genLaguerre ℝ α (n + m - 1)).eval t * Real.exp (-t) *
    (1 - x / t) ^ (m - 1) * (x / t) ^ ν / t

/-- Definitional unfolding of `typeIConvFun`. -/
theorem typeIConvFun_def (α ν : ℝ) (n m : ℕ) (x : ℝ) :
    typeIConvFun α ν n m x = ∫ t in Ioi x, (genLaguerre ℝ α (n + m - 1)).eval t * Real.exp (-t) *
      (1 - x / t) ^ (m - 1) * (x / t) ^ ν / t := by rfl

/-- Normalized type I function $F_{n,m}^{(I)}(x)$ in Laguerre / convolution form. -/
def typeINormFun (α ν : ℝ) (n m : ℕ) (x : ℝ) : ℝ :=
  if m = 0 then
    ((n - 1)! : ℝ) * typeINormConst α ν n 0 * (genLaguerre ℝ α (n - 1)).eval x * Real.exp (-x)
  else
    ((n + m - 1)! : ℝ) * typeINormConst α ν n m * typeIConvFun α ν n m x / ((m - 1)! : ℝ)

/-- Definitional unfolding of `typeINormFun`. -/
theorem typeINormFun_def (α ν : ℝ) (n m : ℕ) (x : ℝ) :
    typeINormFun α ν n m x = if m = 0 then
        ((n - 1)! : ℝ) * typeINormConst α ν n 0 * (genLaguerre ℝ α (n - 1)).eval x * Real.exp (-x)
      else
        ((n + m - 1)! : ℝ) * typeINormConst α ν n m * typeIConvFun α ν n m x / ((m - 1)! : ℝ) := by
  rfl

/-- Explicit evaluation of `typeINormFun` when `m = 0`. -/
theorem typeINormFun_zero_right (α ν : ℝ) (n : ℕ) (x : ℝ) :
    typeINormFun α ν n 0 x = ((n - 1)! : ℝ) * typeINormConst α ν n 0 *
      (genLaguerre ℝ α (n - 1)).eval x * Real.exp (-x) := by simp [typeINormFun_def]

/-- Explicit evaluation of `typeINormFun` when `1 ≤ m`. -/
theorem typeINormFun_of_one_le (α ν : ℝ) (n : ℕ) {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    typeINormFun α ν n m x = ((n + m - 1)! : ℝ) * typeINormConst α ν n m *
      typeIConvFun α ν n m x / ((m - 1)! : ℝ) := by simp [typeINormFun_def, Nat.ne_of_gt hm]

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

private lemma monic_prod_linear_add {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ j ∈ s, (X + C (f j))).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_add_C (f j)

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

private lemma ascPochhammer_eval_lt {r₁ r₂ : ℝ} (h1 : 0 < r₁) (hlt : r₁ < r₂) {n : ℕ}
    (hn : 1 ≤ n) : (ascPochhammer ℝ n).eval r₁ < (ascPochhammer ℝ n).eval r₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn; induction k with
  | zero => simpa using hlt
  | succ k ih =>
    rw [ascPochhammer_succ_eval k.succ r₁, ascPochhammer_succ_eval k.succ r₂]
    exact mul_lt_mul'' ih (add_lt_add_of_lt_of_le hlt le_rfl)
      (ascPochhammer_eval_pos_of_pos h1 _).le (by positivity)

private lemma ascPochhammer_eval_add_nat (r : ℝ) (a b : ℕ) :
    (ascPochhammer ℝ (a + b)).eval r =
      (ascPochhammer ℝ a).eval r * (ascPochhammer ℝ b).eval (r + (a : ℝ)) := by
  rw [← ascPochhammer_mul, eval_mul, eval_comp, eval_add, eval_X, eval_natCast]

private lemma ascPochhammer_eval_neg_self (N : ℕ) :
    (ascPochhammer ℝ N).eval (-(N : ℝ)) = (-1 : ℝ) ^ N * (N ! : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one,
      Nat.cast_succ, show -((N : ℝ) + 1) + 1 = -(N : ℝ) by ring, ih, pow_succ,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]; ring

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

private lemma ascPochhammer_eval_neg_sub_eq (ν : ℝ) (l : ℕ) :
    (ascPochhammer ℝ l).eval (-(ν + (l : ℝ))) =
      (-1 : ℝ) ^ l * (ascPochhammer ℝ l).eval (ν + 1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    conv_lhs => rw [ascPochhammer_succ_left]
    rw [eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one,
      Nat.cast_succ, show -(ν + ((l : ℝ) + 1)) + 1 = -(ν + (l : ℝ)) by ring, ih,
      ascPochhammer_succ_eval, pow_succ]; ring

private lemma prod_range_sub (m : ℕ) :
    ∏ j ∈ range m, ((j : ℝ) - (m : ℝ)) = (-1 : ℝ) ^ m * (m ! : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ',
      prod_congr rfl fun k _ ↦ show (((k + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) = (k : ℝ) - (m : ℝ)
        by push_cast; ring,
      ih, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_zero, zero_sub]; ring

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

private lemma contDiffOn_expIntegral (ν : ℝ) (k : ℕ) :
    ContDiffOn ℝ k (expIntegral ν) (Ioi 0) := by
  induction k generalizing ν with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx ↦ (hasDerivAt_expIntegral ν hx).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx ↦ (hasDerivAt_expIntegral ν hx).differentiableAt.differentiableWithinAt,
      by simp, (ih (ν - 1)).neg.congr fun x hx ↦ (hasDerivAt_expIntegral ν hx).deriv⟩

/-- Smoothness (`ContDiffAt ℝ k`) of `expIntegral ν` at every `x > 0`. -/
theorem contDiffAt_expIntegral (ν : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ k (expIntegral ν) x :=
  (contDiffOn_expIntegral ν k).contDiffAt (isOpen_Ioi.mem_nhds hx)

/-- Continuity of `typeIFun ν A B` on `(0, ∞)`. -/
theorem continuousOn_typeIFun (ν : ℝ) (A B : ℝ[X]) :
    ContinuousOn (typeIFun ν A B) (Ioi 0) := fun _ hx ↦
  (((continuous_poly_eval A).mul (Real.continuous_exp.comp continuous_neg)).continuousAt.add
    ((continuous_poly_eval B).continuousAt.mul
      (hasDerivAt_expIntegral (ν + 1) hx).continuousAt)).continuousWithinAt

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

/-- Integrability of `x ↦ typeIFun ν A B x * x ^ (s - 1)` on `(0, ∞)` for `max 0 (-ν) < s`. -/
theorem integrableOn_typeIFun_mul_rpow (ν : ℝ) (A B : ℝ[X]) {s : ℝ} (hs : max 0 (-ν) < s) :
    IntegrableOn (fun x : ℝ ↦ typeIFun ν A B x * x ^ (s - 1)) (Ioi 0) := by
  have hs0 : 0 < s := (le_max_left 0 (-ν)).trans_lt hs
  have hsν : 0 < s + ν := by linarith [(le_max_right 0 (-ν)).trans_lt hs]
  have hA := (poly_mellin_exp_neg_range A
    (Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _)) hs0).1
  have hB := (poly_mellin_expInt_range B
    (Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _)) hs0 hsν).1
  exact IntegrableOn.congr_fun (hA.add hB)
    (fun x _ ↦ by simp only [typeIFun, Pi.add_apply]; ring) measurableSet_Ioi

private def typeINumPoly (ν : ℝ) (n m : ℕ) (A B : ℝ[X]) : ℝ[X] :=
  (∑ k ∈ range n, C (A.coeff k) * ascPochhammer ℝ k) * ((ascPochhammer ℝ m).comp (X + C ν)) +
    ∑ l ∈ range m,
      C (B.coeff l) * ascPochhammer ℝ l * ∏ j ∈ (range m).erase l, (X + C (ν + (j : ℝ)))

private lemma realMellin_typeIFun_eq_numPoly (ν : ℝ) {n m : ℕ} {A B : ℝ[X]}
    (hA : A.degree < (n : WithBot ℕ)) (hB : B.degree < (m : WithBot ℕ))
    {s : ℝ} (hs : max 0 (-ν) < s) :
    realMellin (typeIFun ν A B) s =
      Real.Gamma s / (ascPochhammer ℝ m).eval (s + ν) * (typeINumPoly ν n m A B).eval s := by
  have hs0 : 0 < s := (le_max_left 0 (-ν)).trans_lt hs
  have hsν : 0 < s + ν := by linarith [(le_max_right 0 (-ν)).trans_lt hs]
  obtain ⟨hIntA, hvalA⟩ := poly_mellin_exp_neg_range A hA hs0
  obtain ⟨hIntB, hvalB⟩ := poly_mellin_expInt_range B hB hs0 hsν
  have hM : realMellin (typeIFun ν A B) s =
      Real.Gamma s * ((∑ k ∈ range n, A.coeff k * (ascPochhammer ℝ k).eval s) +
        ∑ l ∈ range m, B.coeff l * (ascPochhammer ℝ l).eval s / (s + ν + (l : ℝ))) := by
    rw [realMellin_def, show ∫ x in Ioi (0 : ℝ), typeIFun ν A B x * x ^ (s - 1) =
          (∫ x in Ioi (0 : ℝ), A.eval x * Real.exp (-x) * x ^ (s - 1)) +
          ∫ x in Ioi (0 : ℝ), B.eval x * expIntegral (ν + 1) x * x ^ (s - 1) by
        rw [← integral_add hIntA hIntB]
        exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by dsimp only [typeIFun]; ring,
      hvalA, hvalB, mul_add]
  rw [hM, div_mul_eq_mul_div, eq_div_iff (ascPochhammer_eval_pos_of_pos hsν m).ne', mul_assoc]
  congr 1
  simp only [typeINumPoly, eval_add, eval_mul, eval_finsetSum, eval_comp, eval_X, eval_C,
    eval_prod, add_mul]
  congr 1; rw [sum_mul]
  refine sum_congr rfl fun l hl ↦ ?_
  have hden : s + ν + (l : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) l]
  have hQsplit : (ascPochhammer ℝ m).eval (s + ν) =
      (s + ν + (l : ℝ)) * ∏ j ∈ (range m).erase l, (s + (ν + (j : ℝ))) := by
    rw [ascPochhammer_eval_prod_range, ← mul_prod_erase (range m) _ hl]
    congr 1; exact prod_congr rfl fun j _ ↦ by ring
  rw [hQsplit]; field_simp [hden]

private lemma degree_B_term_le (ν : ℝ) {m l : ℕ} (hl : l ∈ range m) (c : ℝ) :
    (C c * ascPochhammer ℝ l * ∏ j ∈ (range m).erase l, (X + C (ν + (j : ℝ)))).degree ≤
      ((l + (m - 1) : ℕ) : WithBot ℕ) := by
  refine (Polynomial.degree_mul_le _ _).trans ?_
  rw [degree_prod_linear_add, card_erase_of_mem hl, card_range, Nat.cast_add]
  exact add_le_add ((degree_C_mul_le' _ _).trans (ascPochhammer_degree_real l).le) le_rfl

private lemma degree_typeINumPoly_le (ν : ℝ) {n m : ℕ} (hmn : m ≤ n + 1) (hnm : 1 ≤ n + m)
    (A B : ℝ[X]) :
    (typeINumPoly ν n m A B).degree ≤ ((n + m - 1 : ℕ) : WithBot ℕ) := by
  have hPA : (∑ k ∈ range n, C (A.coeff k) * ascPochhammer ℝ k).degree < (n : WithBot ℕ) :=
    (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun k hk ↦
        (degree_C_mul_le' _ _).trans_lt (by
          rw [ascPochhammer_degree_real]; exact Nat.cast_lt.mpr (Finset.mem_range.mp hk)))
  have hQm_deg : ((ascPochhammer ℝ m).comp (X + C ν)).degree = (m : WithBot ℕ) := by
    rw [ascPochhammer_comp_add_C, degree_prod_linear_add, card_range]
  have hterm1 : ((∑ k ∈ range n, C (A.coeff k) * ascPochhammer ℝ k) *
      ((ascPochhammer ℝ m).comp (X + C ν))).degree ≤ ((n + m - 1 : ℕ) : WithBot ℕ) := by
    by_cases h0 : (∑ k ∈ range n, C (A.coeff k) * ascPochhammer ℝ k) = 0
    · simp [h0]
    · rw [Polynomial.degree_mul, hQm_deg]
      have hlt : (∑ k ∈ range n, C (A.coeff k) * ascPochhammer ℝ k).natDegree < n := by
        rw [Polynomial.degree_eq_natDegree h0] at hPA; exact_mod_cast hPA
      rw [Polynomial.degree_eq_natDegree h0, ← Nat.cast_add]
      exact Nat.cast_le.mpr (by omega)
  have hterm2 : (∑ l ∈ range m, C (B.coeff l) * ascPochhammer ℝ l *
      ∏ j ∈ (range m).erase l, (X + C (ν + (j : ℝ)))).degree ≤ ((n + m - 1 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun l hl ↦
      (degree_B_term_le ν hl _).trans (Nat.cast_le.mpr (by
        have := Finset.mem_range.mp hl; omega)))
  exact (Polynomial.degree_add_le _ _).trans (max_le hterm1 hterm2)

private lemma eval_typeINumPoly_at_pole (ν : ℝ) (n m : ℕ) {l : ℕ} (hl : l < m) (A B : ℝ[X]) :
    (typeINumPoly ν n m A B).eval (-(ν + (l : ℝ))) =
      B.coeff l * (ascPochhammer ℝ l).eval (-(ν + (l : ℝ))) *
        ∏ j ∈ (range m).erase l, ((j : ℝ) - (l : ℝ)) := by
  have hl_mem : l ∈ range m := Finset.mem_range.mpr hl
  have hQm0 : ((ascPochhammer ℝ m).comp (X + C ν)).eval (-(ν + (l : ℝ))) = 0 := by
    rw [ascPochhammer_comp_add_C, eval_prod]; exact prod_eq_zero hl_mem (by simp)
  simp only [typeINumPoly, eval_add, eval_mul, hQm0, mul_zero, zero_add, eval_finsetSum,
    eval_C, eval_prod, eval_X]
  rw [sum_eq_single l]
  · congr 1; exact prod_congr rfl fun j _ ↦ by ring
  · intro l' _ hl'
    rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm hl', hl_mem⟩) (by ring), mul_zero]
  · intro hnot; exact absurd hl_mem hnot

private lemma coeff_top_typeINumPoly (ν : ℝ) {n m : ℕ} (hn : 1 ≤ n) (hmn : m ≤ n + 1)
    (A B : ℝ[X]) :
    (typeINumPoly ν n m A B).coeff (n + m - 1) =
      A.coeff (n - 1) + if m = n + 1 then B.coeff n else 0 := by
  set d : ℕ := n + m - 1 with hd_def
  have hQm_mon : ((ascPochhammer ℝ m).comp (X + C ν)).Monic := by
    rw [ascPochhammer_comp_add_C]; exact monic_prod_linear_add _ _
  have hQm_deg : ((ascPochhammer ℝ m).comp (X + C ν)).degree = (m : WithBot ℕ) := by
    rw [ascPochhammer_comp_add_C, degree_prod_linear_add, card_range]
  have hPA : ((∑ k ∈ range n, C (A.coeff k) * ascPochhammer ℝ k) *
      ((ascPochhammer ℝ m).comp (X + C ν))).coeff d = A.coeff (n - 1) := by
    rw [sum_mul, poly_coeff_sum, sum_eq_single (n - 1)]
    · rw [mul_assoc, coeff_C_mul]
      have hdeg : (ascPochhammer ℝ (n - 1) * ((ascPochhammer ℝ m).comp (X + C ν))).degree =
          (d : WithBot ℕ) := by
        rw [Polynomial.degree_mul, ascPochhammer_degree_real, hQm_deg, ← Nat.cast_add]
        exact_mod_cast (show n - 1 + m = d by omega)
      rw [coeff_top_of_monic_degree ((ascPochhammer_monic_real (n - 1)).mul hQm_mon) hdeg, mul_one]
    · intro k hk hkn
      have hlt : k < n - 1 := by rw [Finset.mem_range] at hk; omega
      refine Polynomial.coeff_eq_zero_of_degree_lt ((Polynomial.degree_mul_le _ _).trans_lt ?_)
      rw [hQm_deg]
      refine (add_le_add ((degree_C_mul_le' _ _).trans (ascPochhammer_degree_real k).le)
        le_rfl).trans_lt ?_
      rw [← Nat.cast_add]; exact Nat.cast_lt.mpr (by omega)
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hQB : (∑ l ∈ range m, C (B.coeff l) * ascPochhammer ℝ l *
      ∏ j ∈ (range m).erase l, (X + C (ν + (j : ℝ)))).coeff d =
      if m = n + 1 then B.coeff n else 0 := by
    split_ifs with hm_eq
    · rw [poly_coeff_sum, sum_eq_single n]
      · rw [mul_assoc, coeff_C_mul]
        have hdeg : (ascPochhammer ℝ n *
            ∏ j ∈ (range m).erase n, (X + C (ν + (j : ℝ)))).degree = (d : WithBot ℕ) := by
          rw [Polynomial.degree_mul, ascPochhammer_degree_real, degree_prod_linear_add,
            card_erase_of_mem (Finset.mem_range.mpr (by omega)), card_range, ← Nat.cast_add]
          exact_mod_cast (show n + (m - 1) = d by omega)
        rw [coeff_top_of_monic_degree
          ((ascPochhammer_monic_real n).mul (monic_prod_linear_add _ _)) hdeg, mul_one]
      · intro l hl hln
        have hlt : l < n := by rw [Finset.mem_range] at hl; omega
        exact Polynomial.coeff_eq_zero_of_degree_lt
          ((degree_B_term_le ν hl _).trans_lt (Nat.cast_lt.mpr (by omega)))
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · refine Polynomial.coeff_eq_zero_of_degree_lt ((Polynomial.degree_sum_le _ _).trans_lt
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun l hl ↦
          (degree_B_term_le ν hl _).trans_lt (Nat.cast_lt.mpr
            (show l + (m - 1) < n + m - 1 by have := Finset.mem_range.mp hl; omega))))
  simp only [typeINumPoly, coeff_add, hPA, hQB]

private lemma coeff_top_target_poly (α c : ℝ) (d : ℕ) :
    (C c * (ascPochhammer ℝ d).comp (C (α + 1) - X)).coeff d = c * (-1 : ℝ) ^ d := by
  rw [ascPochhammer_comp_sub_X, ← mul_assoc, ← map_mul, coeff_C_mul,
    coeff_top_of_monic_degree
      (Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C _)
      (by rw [degree_prod_linear_sub, card_range]), mul_one]

private lemma max_lt_add_nat_of_one_le {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {k : ℕ} (hk : 1 ≤ k) : max 0 (-ν) < α + (k : ℝ) :=
  max_lt (by linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk])
    (by linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk])

end Helpers

/-! ### Normalization Constant and Lemma 2.1 (Type I Mellin Transform) -/

section TypeIMellin

/-- Non-vanishing of `typeINormConst α ν n m` for `-1 < α` and `-1 < α + ν`. -/
theorem typeINormConst_ne_zero {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν) (n m : ℕ) :
    typeINormConst α ν n m ≠ 0 := by
  rw [typeINormConst_def]
  exact div_ne_zero
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) (ascPochhammer_eval_pos_of_pos (by linarith) _).ne')
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (n + m - 1).factorial_ne_zero)
      (ascPochhammer_eval_pos_of_pos (by linarith) _).ne')
      (ascPochhammer_eval_pos_of_pos (by linarith) _).ne')
      (Real.Gamma_pos_of_pos (by linarith)).ne')

/-- Reciprocal normalization identity:
`typeINormConst α ν n m * typeIMellin α ν n m (α + (n + m : ℕ)) = 1` for `1 ≤ n + m`. -/
theorem typeINormConst_mul_typeIMellin_norm {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n m : ℕ} (hnm : 1 ≤ n + m) :
    typeINormConst α ν n m * typeIMellin α ν n m (α + ((n + m : ℕ) : ℝ)) = 1 := by
  rw [typeINormConst_def, typeIMellin_def]
  set N : ℕ := n + m - 1
  have hN1 : ((n + m : ℕ) : ℝ) = (N : ℝ) + 1 := by
    have : N + 1 = n + m := Nat.sub_add_cancel hnm; exact_mod_cast this.symm
  have hG : Real.Gamma (α + ((n + m : ℕ) : ℝ)) =
      (ascPochhammer ℝ N).eval (α + 1) * Real.Gamma (α + 1) := by
    rw [hN1, show α + ((N : ℝ) + 1) = (α + 1) + (N : ℝ) by ring]
    exact gamma_add_nat_eq_poch (by linarith) N
  have hPoch : (ascPochhammer ℝ (n + 2 * m - 1)).eval (α + ν + 1) =
      (ascPochhammer ℝ N).eval (α + ν + 1) *
        (ascPochhammer ℝ m).eval (α + ((n + m : ℕ) : ℝ) + ν) := by
    rw [show n + 2 * m - 1 = N + m by omega, ascPochhammer_eval_add_nat, hN1]; congr 2; ring
  have hNeg : (ascPochhammer ℝ N).eval (α + 1 - (α + ((n + m : ℕ) : ℝ))) =
      (-1 : ℝ) ^ N * (N ! : ℝ) := by
    rw [hN1, show α + 1 - (α + ((N : ℝ) + 1)) = -(N : ℝ) by ring]
    exact ascPochhammer_eval_neg_self N
  have hsign : (-1 : ℝ) ^ N * (-1 : ℝ) ^ N = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have h3 : (N ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  have h4 : (ascPochhammer ℝ N).eval (α + 1) ≠ 0 :=
    (ascPochhammer_eval_pos_of_pos (by linarith) N).ne'
  have h5 : (ascPochhammer ℝ N).eval (α + ν + 1) ≠ 0 :=
    (ascPochhammer_eval_pos_of_pos (by linarith) N).ne'
  have h6 : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h7 : (ascPochhammer ℝ m).eval (α + ((n + m : ℕ) : ℝ) + ν) ≠ 0 :=
    (ascPochhammer_eval_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (n + m)]) m).ne'
  rw [hG, hPoch, hNeg]; field_simp [h3, h4, h5, h6, h7]; linear_combination hsign

private lemma typeINumPoly_eq_C_mul_of_isTypeIMOP {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n m : ℕ} (hmn : m ≤ n + 1) (hnm : 1 ≤ n + m) {A B : ℝ[X]}
    (hAB : IsTypeIMOP α ν n m A B) :
    ∃ c : ℝ, typeINumPoly ν n m A B =
      C c * (ascPochhammer ℝ (n + m - 1)).comp (C (α + 1) - X) := by
  obtain ⟨hA, hB, horth⟩ := hAB
  set d : ℕ := n + m - 1
  have hroots : ∀ k ∈ range d, (typeINumPoly ν n m A B).eval (α + 1 + (k : ℝ)) = 0 := by
    intro k hk
    have hkd : k + 1 < n + m := by rw [Finset.mem_range] at hk; omega
    set s : ℝ := α + 1 + (k : ℝ) with hs_def
    have hs : max 0 (-ν) < s := max_lt (by linarith [Nat.cast_nonneg (α := ℝ) k])
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hm_eq := realMellin_typeIFun_eq_numPoly ν hA hB hs
    rw [show realMellin (typeIFun ν A B) s = 0 by
      rw [realMellin_def, show s - 1 = α + (k : ℝ) by rw [hs_def]; ring]
      exact horth k hkd] at hm_eq
    have hfac : Real.Gamma s / (ascPochhammer ℝ m).eval (s + ν) ≠ 0 :=
      div_ne_zero (Real.Gamma_pos_of_pos ((le_max_left 0 (-ν)).trans_lt hs)).ne'
        (ascPochhammer_eval_pos_of_pos (by linarith [(le_max_right 0 (-ν)).trans_lt hs]) m).ne'
    exact (mul_eq_zero.mp hm_eq.symm).resolve_left hfac
  obtain ⟨W, hW⟩ := prod_linear_dvd_of_eval_zero (range d) (fun k : ℕ ↦ α + 1 + (k : ℝ))
    (fun i _ j _ h ↦ Nat.cast_injective (R := ℝ) (by dsimp only at h; linarith)) _ hroots
  have hW_deg : W.degree ≤ 0 := by
    by_cases hW0 : W = 0
    · simp [hW0]
    · have hNdeg := degree_typeINumPoly_le ν hmn hnm A B
      rw [hW, Polynomial.degree_mul, degree_prod_linear_sub, card_range,
        Polynomial.degree_eq_natDegree hW0, ← Nat.cast_add] at hNdeg
      have hle : d + W.natDegree ≤ d := Nat.cast_le.mp hNdeg
      rw [Polynomial.degree_eq_natDegree hW0]; exact_mod_cast (show W.natDegree ≤ 0 by omega)
  have hWC : W = C (W.coeff 0) := Polynomial.eq_C_of_degree_le_zero hW_deg
  have hsign : (-1 : ℝ) ^ d * (-1 : ℝ) ^ d = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  refine ⟨(-1 : ℝ) ^ d * W.coeff 0, ?_⟩
  rw [hW, ascPochhammer_comp_sub_X (α + 1) d, ← mul_assoc, ← map_mul,
    show (-1 : ℝ) ^ d * W.coeff 0 * (-1 : ℝ) ^ d = W.coeff 0 by
      linear_combination W.coeff 0 * hsign,
    mul_comm]
  conv_lhs => rw [hWC]

/-- Any type I multiple orthogonal polynomial pair `(A, B)` for `m ≤ n + 1` has Mellin transform
proportional to `typeIMellin α ν n m`. -/
theorem realMellin_typeIFun_of_isTypeIMOP {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n m : ℕ} (hmn : m ≤ n + 1) (hnm : 1 ≤ n + m) {A B : ℝ[X]}
    (hAB : IsTypeIMOP α ν n m A B) :
    ∃ c : ℝ, ∀ s : ℝ, max 0 (-ν) < s →
      realMellin (typeIFun ν A B) s = c * typeIMellin α ν n m s := by
  obtain ⟨c, hc⟩ := typeINumPoly_eq_C_mul_of_isTypeIMOP hα hαν hmn hnm hAB
  refine ⟨c, fun s hs ↦ ?_⟩
  rw [realMellin_typeIFun_eq_numPoly ν hAB.1 hAB.2.1 hs, hc, eval_mul, eval_C, eval_comp,
    eval_sub, eval_C, eval_X, typeIMellin_def]; ring

/-- The Mellin transform of any normalized type I function for `m ≤ n + 1` equals
`typeINormConst α ν n m * typeIMellin α ν n m s` for all `s > max 0 (-ν)`. -/
theorem realMellin_typeIFun_of_isNormalizedTypeIMOP {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n m : ℕ} (hmn : m ≤ n + 1) (hnm : 1 ≤ n + m) {A B : ℝ[X]}
    (hAB : IsNormalizedTypeIMOP α ν n m A B) {s : ℝ} (hs : max 0 (-ν) < s) :
    realMellin (typeIFun ν A B) s = typeINormConst α ν n m * typeIMellin α ν n m s := by
  obtain ⟨c, hc⟩ := realMellin_typeIFun_of_isTypeIMOP hα hαν hmn hnm hAB.1
  have h1 : realMellin (typeIFun ν A B) (α + ((n + m : ℕ) : ℝ)) = 1 := by
    rw [realMellin_def, show α + ((n + m : ℕ) : ℝ) - 1 = α + ((n + m - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub hnm, Nat.cast_one]; ring]
    exact hAB.2
  have hcn := hc (α + ((n + m : ℕ) : ℝ)) (max_lt_add_nat_of_one_le hα hαν hnm)
  rw [h1] at hcn
  have hinv := typeINormConst_mul_typeIMellin_norm hα hαν hnm
  have hc_eq : c = typeINormConst α ν n m := by
    linear_combination -c * hinv + typeINormConst α ν n m * hcn.symm
  rw [hc s hs, hc_eq]

private lemma typeINumPoly_eq_normConst_mul {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n m : ℕ} (hmn : m ≤ n + 1) (hnm : 1 ≤ n + m) {A B : ℝ[X]}
    (hAB : IsNormalizedTypeIMOP α ν n m A B) :
    typeINumPoly ν n m A B =
      C (typeINormConst α ν n m) * (ascPochhammer ℝ (n + m - 1)).comp (C (α + 1) - X) := by
  obtain ⟨c, hc⟩ := typeINumPoly_eq_C_mul_of_isTypeIMOP hα hαν hmn hnm hAB.1
  have hsn := max_lt_add_nat_of_one_le hα hαν hnm
  have h1 := realMellin_typeIFun_of_isNormalizedTypeIMOP hα hαν hmn hnm hAB hsn
  have h2 := realMellin_typeIFun_eq_numPoly ν hAB.1.1 hAB.1.2.1 hsn
  rw [hc, eval_mul, eval_C, eval_comp, eval_sub, eval_C, eval_X, ← mul_assoc,
    mul_comm _ c, mul_assoc, ← typeIMellin_def] at h2
  have hMne : typeIMellin α ν n m (α + ((n + m : ℕ) : ℝ)) ≠ 0 := fun hz ↦ by
    have := typeINormConst_mul_typeIMellin_norm hα hαν hnm
    rw [hz, mul_zero] at this; norm_num at this
  rwa [mul_right_cancel₀ hMne (h2.symm.trans h1)] at hc

/-- Unique existence of normalized type I multiple orthogonal polynomials `(A, B)` for all
`m ≤ n + 1`, `1 ≤ n + m`, `-1 < α`, `-1 < α + ν`, and `ν ∉ ℤ_{≤ -1}`. -/
theorem existsUnique_isNormalizedTypeIMOP {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    (hν : ∀ k : ℕ, ν ≠ -((k + 1 : ℕ) : ℝ)) {n m : ℕ} (hmn : m ≤ n + 1) (hnm : 1 ≤ n + m) :
    ∃! p : ℝ[X] × ℝ[X], IsNormalizedTypeIMOP α ν n m p.1 p.2 := by
  set d : ℕ := n + m - 1 with hd_def
  set Z : ℝ[X] := (ascPochhammer ℝ d).comp (C (α + 1) - X) with hZ_def
  set Qm : ℝ[X] := (ascPochhammer ℝ m).comp (X + C ν) with hQm_def
  set b : ℕ → ℝ := fun l ↦
    Z.eval (-(ν + (l : ℝ))) /
      ((ascPochhammer ℝ l).eval (-(ν + (l : ℝ))) *
        ∏ j ∈ (range m).erase l, ((j : ℝ) - (l : ℝ))) with hb_def
  set B₀ : ℝ[X] := ∑ l ∈ range m, C (b l) * X ^ l with hB₀_def
  have hB₀_deg : B₀.degree < (m : WithBot ℕ) :=
    (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun l hl ↦
        (Polynomial.degree_C_mul_X_pow_le l (b l)).trans_lt
          (Nat.cast_lt.mpr (Finset.mem_range.mp hl)))
  have hB₀_coeff : ∀ l ∈ range m, B₀.coeff l = b l := fun l hl ↦ by
    rw [hB₀_def, poly_coeff_sum]; simp [hl]
  set QB : ℝ[X] := ∑ l ∈ range m,
    C (B₀.coeff l) * ascPochhammer ℝ l * ∏ j ∈ (range m).erase l, (X + C (ν + (j : ℝ)))
    with hQB_def
  have hZ_sub_roots : ∀ l ∈ range m, (Z - QB).eval (-(ν + (l : ℝ))) = 0 := by
    intro l hl; rw [eval_sub, sub_eq_zero]
    have hQB_val : QB.eval (-(ν + (l : ℝ))) =
        B₀.coeff l * (ascPochhammer ℝ l).eval (-(ν + (l : ℝ))) *
          ∏ j ∈ (range m).erase l, ((j : ℝ) - (l : ℝ)) := by
      simpa [typeINumPoly, hQB_def] using
        eval_typeINumPoly_at_pole ν n m (Finset.mem_range.mp hl) 0 B₀
    have hpoch_ne := ascPochhammer_eval_neg_sub_ne_zero hν l
    have hprod_ne : ∏ j ∈ (range m).erase l, ((j : ℝ) - (l : ℝ)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun j hj h0 ↦
        (mem_erase.mp hj).1 (Nat.cast_injective (sub_eq_zero.mp h0))
    rw [hQB_val, hB₀_coeff l hl, hb_def]; field_simp [hpoch_ne, hprod_ne]
  have hQm_eq : Qm = ∏ l ∈ range m, (X - C (-(ν + (l : ℝ)))) := by
    rw [hQm_def, ascPochhammer_comp_add_C]
    exact prod_congr rfl fun l _ ↦ by rw [map_neg, sub_neg_eq_add]
  obtain ⟨P, hP_eq⟩ : Qm ∣ (Z - QB) := by
    rw [hQm_eq]
    exact prod_linear_dvd_of_eval_zero (range m) (fun l : ℕ ↦ -(ν + (l : ℝ)))
      (fun i _ j _ h ↦ Nat.cast_injective (R := ℝ) (by dsimp only at h; linarith)) _ hZ_sub_roots
  have hP_deg : P.degree < (n : WithBot ℕ) := by
    by_cases hP0 : P = 0
    · rw [hP0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
    · have hZ_deg : Z.degree = (d : WithBot ℕ) := by
        rw [hZ_def, ascPochhammer_comp_sub_X, Polynomial.degree_C_mul (pow_ne_zero _ (by norm_num)),
          degree_prod_linear_sub, card_range]
      have hQB_deg : QB.degree ≤ (d : WithBot ℕ) := by
        simpa [typeINumPoly, hQB_def, hd_def] using degree_typeINumPoly_le ν hmn hnm 0 B₀
      have hsub_deg : (Z - QB).degree ≤ (d : WithBot ℕ) :=
        (Polynomial.degree_sub_le Z QB).trans (max_le hZ_deg.le hQB_deg)
      rw [hP_eq, Polynomial.degree_mul, show Qm.degree = (m : WithBot ℕ) by
        rw [hQm_eq, degree_prod_linear_sub, card_range],
        Polynomial.degree_eq_natDegree hP0, ← Nat.cast_add] at hsub_deg
      have hle : m + P.natDegree ≤ d := Nat.cast_le.mp hsub_deg
      rw [Polynomial.degree_eq_natDegree hP0]; exact_mod_cast (show P.natDegree < n by omega)
  obtain ⟨A₀, hA₀_deg_eq, hA₀_sum⟩ := exists_expand_ascPochhammer n P hP_deg
  have hA₀_deg : A₀.degree < (n : WithBot ℕ) := hA₀_deg_eq ▸ hP_deg
  have hN₀ : typeINumPoly ν n m A₀ B₀ = Z := by
    dsimp only [typeINumPoly]; rw [hA₀_sum, ← hQm_def, ← hQB_def, mul_comm P Qm, ← hP_eq]; ring
  set c : ℝ := typeINormConst α ν n m
  set A : ℝ[X] := C c * A₀
  set B : ℝ[X] := C c * B₀
  have hA_deg : A.degree < (n : WithBot ℕ) := (degree_C_mul_le' c A₀).trans_lt hA₀_deg
  have hB_deg : B.degree < (m : WithBot ℕ) := (degree_C_mul_le' c B₀).trans_lt hB₀_deg
  have hM_AB : ∀ s : ℝ, max 0 (-ν) < s →
      realMellin (typeIFun ν A B) s = c * typeIMellin α ν n m s := fun s hs ↦ by
    have hfun : EqOn (typeIFun ν A B) (fun x ↦ c * typeIFun ν A₀ B₀ x) (Ioi 0) := fun x _ ↦ by
      simp only [typeIFun, A, B, eval_mul, eval_C]; ring
    rw [realMellin_congr_Ioi hfun, realMellin_const_mul,
      realMellin_typeIFun_eq_numPoly ν hA₀_deg hB₀_deg hs, hN₀, hZ_def, eval_comp, eval_sub,
      eval_C, eval_X, typeIMellin_def]
  have hNorm : IsNormalizedTypeIMOP α ν n m A B := by
    refine ⟨⟨hA_deg, hB_deg, fun k hk ↦ ?_⟩, ?_⟩
    · set s : ℝ := α + (k : ℝ) + 1 with hs_def
      have hs : max 0 (-ν) < s := max_lt (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (by linarith [Nat.cast_nonneg (α := ℝ) k])
      rw [show ∫ x in Ioi (0 : ℝ), typeIFun ν A B x * x ^ (α + (k : ℝ)) =
            realMellin (typeIFun ν A B) s by
          rw [realMellin_def, show s - 1 = α + (k : ℝ) by rw [hs_def]; ring],
        hM_AB s hs, typeIMellin_def, show α + 1 - s = -(k : ℝ) by rw [hs_def]; ring,
        ascPochhammer_eval_neg_natCast_of_lt (by omega : k < n + m - 1), mul_zero, mul_zero]
    · rw [show ∫ x in Ioi (0 : ℝ), typeIFun ν A B x * x ^ (α + ((n + m - 1 : ℕ) : ℝ)) =
            realMellin (typeIFun ν A B) (α + ((n + m : ℕ) : ℝ)) by
          rw [realMellin_def, show α + ((n + m : ℕ) : ℝ) - 1 = α + ((n + m - 1 : ℕ) : ℝ) by
            rw [Nat.cast_sub hnm, Nat.cast_one]; ring],
        hM_AB _ (max_lt_add_nat_of_one_le hα hαν hnm)]
      exact typeINormConst_mul_typeIMellin_norm hα hαν hnm
  refine ⟨(A, B), hNorm, ?_⟩
  rintro ⟨A', B'⟩ hNorm'
  have heq_fun : EqOn (typeIFun ν A' B') (typeIFun ν A B) (Ioi 0) :=
    eqOn_Ioi_of_realMellin_eq (continuousOn_typeIFun ν A' B') (continuousOn_typeIFun ν A B)
      (fun _ hs ↦ integrableOn_typeIFun_mul_rpow ν A' B' hs)
      (fun _ hs ↦ integrableOn_typeIFun_mul_rpow ν A B hs)
      (fun s hs ↦ by
        rw [realMellin_typeIFun_of_isNormalizedTypeIMOP hα hαν hmn hnm hNorm' hs,
          realMellin_typeIFun_of_isNormalizedTypeIMOP hα hαν hmn hnm hNorm hs])
  have hlin := linearIndependent_exp_expIntegral_over_poly hν (A := A' - A) (B := B' - B)
    fun x hx ↦ by have h := heq_fun hx; simp only [typeIFun, eval_sub] at h ⊢; linarith
  exact Prod.ext (sub_eq_zero.mp hlin.1) (sub_eq_zero.mp hlin.2)

/-- Maximal degree `B.natDegree = m - 1` of the second polynomial `B` in any normalized type I MOP
whenever `1 ≤ m`, `m ≤ n + 1`, `-1 < α`, and `-1 < α + ν`. -/
theorem natDegree_right_of_isNormalizedTypeIMOP {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n m : ℕ} (hmn : m ≤ n + 1) (hm : 1 ≤ m) {A B : ℝ[X]}
    (hAB : IsNormalizedTypeIMOP α ν n m A B) :
    B.natDegree = m - 1 := by
  have hc := typeINumPoly_eq_normConst_mul hα hαν hmn (by omega) hAB
  have hval := congrArg (Polynomial.eval (-(ν + ((m - 1 : ℕ) : ℝ)))) hc
  rw [eval_typeINumPoly_at_pole ν n m (by omega), eval_mul, eval_C, eval_comp, eval_sub,
    eval_C, eval_X] at hval
  have hB_coeff_ne : B.coeff (m - 1) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul, zero_mul] at hval
    exact mul_ne_zero (typeINormConst_ne_zero hα hαν n m)
      (ascPochhammer_eval_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (m - 1)]) _).ne'
      hval.symm
  have hlt : B.natDegree < m := by
    have hdeg := hAB.1.2.1
    rw [Polynomial.degree_eq_natDegree fun h0 ↦ hB_coeff_ne (by simp [h0])] at hdeg
    exact_mod_cast hdeg
  have hle : m - 1 ≤ B.natDegree := Polynomial.le_natDegree_of_ne_zero hB_coeff_ne
  omega

/-- Maximal degree `A.natDegree = n - 1` of the first polynomial `A` in any normalized type I MOP
whenever `1 ≤ n`, `m ≤ n + 1`, `-1 < α`, `-1 < α + ν`, and either `m ≤ n` or `-1 < ν`. -/
theorem natDegree_left_of_isNormalizedTypeIMOP {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n m : ℕ} (hmn : m ≤ n + 1) (hn : 1 ≤ n) (hreg : m ≤ n ∨ -1 < ν) {A B : ℝ[X]}
    (hAB : IsNormalizedTypeIMOP α ν n m A B) :
    A.natDegree = n - 1 := by
  have hc := typeINumPoly_eq_normConst_mul hα hαν hmn (by omega) hAB
  have hc_ne := typeINormConst_ne_zero hα hαν n m
  have htop := congrArg (fun P : ℝ[X] ↦ P.coeff (n + m - 1)) hc
  rw [coeff_top_typeINumPoly ν hn hmn, coeff_top_target_poly] at htop
  have hA_coeff_ne : A.coeff (n - 1) ≠ 0 := by
    by_cases hm_eq : m = n + 1
    · have hν_pos : -1 < ν := hreg.resolve_left (by omega)
      simp only [hm_eq, ↓reduceIte] at htop
      rw [show n + (n + 1) - 1 = 2 * n by omega, pow_mul, neg_one_sq, one_pow, mul_one] at htop
      have hval := congrArg (Polynomial.eval (-(ν + (n : ℝ)))) hc
      rw [eval_typeINumPoly_at_pole ν n m (by omega), eval_mul, eval_C, eval_comp, eval_sub,
        eval_C, eval_X, hm_eq,
        show (range (n + 1)).erase n = range n by ext j; simp [mem_erase, Finset.mem_range]; omega,
        prod_range_sub n, ascPochhammer_eval_neg_sub_eq,
        show α + 1 - -(ν + (n : ℝ)) = α + ν + (n : ℝ) + 1 by ring,
        show n + (n + 1) - 1 = 2 * n by omega] at hval
      have hsign_n : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hBn_eq : B.coeff n * ((ascPochhammer ℝ n).eval (ν + 1) * (n ! : ℝ)) =
          typeINormConst α ν n (n + 1) * (ascPochhammer ℝ (2 * n)).eval (α + ν + (n : ℝ) + 1) := by
        linear_combination hval -
          B.coeff n * (ascPochhammer ℝ n).eval (ν + 1) * (n ! : ℝ) * hsign_n
      have hgt_prod : (ascPochhammer ℝ n).eval (ν + 1) * (n ! : ℝ) <
          (ascPochhammer ℝ (2 * n)).eval (α + ν + (n : ℝ) + 1) := by
        rw [two_mul, ascPochhammer_eval_add_nat]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hfac : ∀ k : ℕ, (k ! : ℝ) = (ascPochhammer ℝ k).eval 1 := fun k ↦ by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Nat.factorial_succ, Nat.cast_mul, ih, ascPochhammer_succ_eval]; push_cast; ring
        have hp1 := ascPochhammer_eval_lt (by linarith : 0 < ν + 1)
          (by linarith : ν + 1 < α + ν + (n : ℝ) + 1) hn
        have hp2 := ascPochhammer_eval_lt (by norm_num : (0 : ℝ) < 1)
          (by linarith : (1 : ℝ) < α + ν + (n : ℝ) + 1 + (n : ℝ)) hn
        rw [← hfac n] at hp2
        exact mul_lt_mul'' hp1 hp2
          (ascPochhammer_eval_pos_of_pos (by linarith) n).le (by positivity)
      intro hAn0
      rw [hAn0, zero_add] at htop; rw [hm_eq] at hc_ne; rw [htop] at hBn_eq
      rcases mul_eq_zero.mp (show typeINormConst α ν n (n + 1) *
          ((ascPochhammer ℝ n).eval (ν + 1) * (n ! : ℝ) -
            (ascPochhammer ℝ (2 * n)).eval (α + ν + (n : ℝ) + 1)) = 0 by
          linear_combination hBn_eq) with h | h
      · exact hc_ne h
      · linarith
    · simp only [hm_eq, ↓reduceIte, add_zero] at htop
      rw [htop]; exact mul_ne_zero hc_ne (pow_ne_zero _ (by norm_num))
  have hlt : A.natDegree < n := by
    have hdeg := hAB.1.1
    rw [Polynomial.degree_eq_natDegree fun h0 ↦ hA_coeff_ne (by simp [h0])] at hdeg
    exact_mod_cast hdeg
  have hle : n - 1 ≤ A.natDegree := Polynomial.le_natDegree_of_ne_zero hA_coeff_ne
  omega

/-- Explicit degree drop on the superdiagonal `(n, m) = (2, 3)` when `ν < -1`: at
`α = (3 + √721) / 2` and `ν = -(3 + √721) / 2`, all standing assumptions `-1 < α`, `-1 < α + ν`,
and `ν ∉ ℤ` hold, yet the unique normalized type I pair `(A, B)` has `A.natDegree = 0 < 1`. -/
theorem typeI_degree_drop_counterexample :
    ∃ α ν : ℝ, -1 < α ∧ -1 < α + ν ∧ (∀ k : ℤ, ν ≠ k) ∧
      ∃ A B : ℝ[X], IsNormalizedTypeIMOP α ν 2 3 A B ∧ A.natDegree = 0 := by
  set u : ℝ := √(721 : ℝ) with hu_def
  set α : ℝ := (3 + u) / 2 with hα_def
  set ν : ℝ := -(3 + u) / 2 with hν_def
  have hu_sq : u ^ 2 = 721 := Real.sq_sqrt (by norm_num)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by norm_num)
  have hu_gt : 26 < u := by nlinarith
  have hu_lt : u < 27 := by nlinarith
  have hα : -1 < α := by rw [hα_def]; linarith
  have hαν : -1 < α + ν := by rw [hα_def, hν_def]; linarith
  have hνZ : ∀ k : ℤ, ν ≠ k := fun k hk ↦ by
    have h2 : u = -((2 * k + 3 : ℤ) : ℝ) := by rw [hν_def] at hk; push_cast; linarith
    have hpos : (26 : ℤ) < -(2 * k + 3) := by
      exact_mod_cast (show (26 : ℝ) < -((2 * k + 3 : ℤ) : ℝ) by linarith)
    have hlt : -(2 * k + 3) < (27 : ℤ) := by
      exact_mod_cast (show -((2 * k + 3 : ℤ) : ℝ) < (27 : ℝ) by linarith)
    omega
  have hν : ∀ k : ℕ, ν ≠ -((k + 1 : ℕ) : ℝ) := fun k h ↦
    hνZ (-((k + 1 : ℕ) : ℤ)) (by simpa using h)
  obtain ⟨⟨A, B⟩, hAB, -⟩ := existsUnique_isNormalizedTypeIMOP hα hαν hν (n := 2) (m := 3)
    (by decide) (by decide)
  dsimp only at hAB
  refine ⟨α, ν, hα, hαν, hνZ, A, B, hAB, ?_⟩
  have hc := typeINumPoly_eq_normConst_mul hα hαν (n := 2) (m := 3) (by decide) (by decide) hAB
  have hval := congrArg (Polynomial.eval (-(ν + ((2 : ℕ) : ℝ)))) hc
  rw [eval_typeINumPoly_at_pole ν 2 3 (by decide), eval_mul, eval_C, eval_comp, eval_sub,
    eval_C, eval_X,
    show ∏ j ∈ (range 3).erase 2, ((j : ℝ) - ((2 : ℕ) : ℝ)) = 2 by
      rw [show (range 3).erase 2 = {0, 1} by decide]; simp; ring,
    show (ascPochhammer ℝ 2).eval (-(ν + ((2 : ℕ) : ℝ))) = 180 by
      rw [ascPochhammer_succ_eval, ascPochhammer_one, eval_X, Nat.cast_ofNat, hν_def]
      nlinarith [hu_sq],
    show (ascPochhammer ℝ 4).eval (α + 1 - -(ν + ((2 : ℕ) : ℝ))) = 360 by
      rw [show α + 1 - -(ν + ((2 : ℕ) : ℝ)) = 3 by rw [hα_def, hν_def]; norm_num; ring]
      simp [ascPochhammer_succ_eval]; norm_num] at hval
  have htop := congrArg (fun P : ℝ[X] ↦ P.coeff 4) hc
  rw [show (4 : ℕ) = 2 + 3 - 1 by rfl, coeff_top_typeINumPoly ν (by decide) (by decide),
    coeff_top_target_poly] at htop
  have hA1 : A.coeff 1 = 0 := by norm_num at htop; linarith
  by_contra h0
  have hA_ne : A ≠ 0 := fun h ↦ h0 (by simp [h])
  have hlt : A.natDegree < 2 := by
    have hdeg := hAB.1.1; rw [Polynomial.degree_eq_natDegree hA_ne] at hdeg; exact_mod_cast hdeg
  exact Polynomial.leadingCoeff_ne_zero.mpr hA_ne
    (by rw [Polynomial.leadingCoeff, show A.natDegree = 1 by omega]; exact hA1)

end TypeIMellin

/-! ### Canonical `MultipleOrthogonal` Bridges -/

section CanonicalMultipleOrthogonal

/-- Nonzero type I multiple orthogonal polynomial pair `(A, B)` (Section 2, line 140 of
`MOP_ExpInt_Rev.tex`, where `(A, B) ≠ (0, 0)`). -/
def IsNonzeroTypeIMOP (α ν : ℝ) (n m : ℕ) (A B : ℝ[X]) : Prop :=
  (A ≠ 0 ∨ B ≠ 0) ∧ IsTypeIMOP α ν n m A B

/-- Definitional unfolding of `IsNonzeroTypeIMOP`. -/
theorem IsNonzeroTypeIMOP_def (α ν : ℝ) (n m : ℕ) (A B : ℝ[X]) :
    IsNonzeroTypeIMOP α ν n m A B ↔ (A ≠ 0 ∨ B ≠ 0) ∧ IsTypeIMOP α ν n m A B := by
  rfl

/-- Every normalized type I MOP pair `(A, B)` is nonzero (`A ≠ 0 ∨ B ≠ 0`). -/
theorem IsNormalizedTypeIMOP.ne_zero {α ν : ℝ} {n m : ℕ} {A B : ℝ[X]}
    (hAB : IsNormalizedTypeIMOP α ν n m A B) :
    A ≠ 0 ∨ B ≠ 0 := by
  by_contra h0
  push Not at h0
  have hnorm := hAB.2
  simp [typeIFun, h0.1, h0.2] at hnorm

/-- Every normalized type I MOP pair satisfies `IsNonzeroTypeIMOP`. -/
theorem IsNormalizedTypeIMOP.isNonzeroTypeIMOP {α ν : ℝ} {n m : ℕ} {A B : ℝ[X]}
    (hAB : IsNormalizedTypeIMOP α ν n m A B) :
    IsNonzeroTypeIMOP α ν n m A B :=
  ⟨hAB.ne_zero, hAB.1⟩

/-- Canonical Type-I linear form with weights `(gammaWeight α, expIntWeight α ν)` equals
`typeIFun ν A B x * x ^ α`. -/
theorem typeILinearForm_weights (α ν : ℝ) (A B : ℝ[X]) (x : ℝ) :
    Polynomial.typeILinearForm ![gammaWeight α, expIntWeight α ν] ![A, B] x =
      typeIFun ν A B x * x ^ α := by
  rw [Polynomial.typeILinearForm_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, gammaWeight_def, expIntWeight_def,
    typeIFun_def]
  ring

/-- Equivalence between `Polynomial.HasTypeIDegreeBound ![n, m] ![A, B]` and strict degree
bounds `A.degree < n ∧ B.degree < m`. -/
theorem hasTypeIDegreeBound_iff_degree_lt (n m : ℕ) (A B : ℝ[X]) :
    Polynomial.HasTypeIDegreeBound ![n, m] ![A, B] ↔
      A.degree < (n : WithBot ℕ) ∧ B.degree < (m : WithBot ℕ) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rcases eq_or_ne A 0 with rfl | hA
      · simp
      · rw [Polynomial.degree_eq_natDegree hA]
        exact Nat.cast_lt.mpr (Nat.lt_of_succ_le (h 0 (by simpa using hA)))
    · rcases eq_or_ne B 0 with rfl | hB
      · simp
      · rw [Polynomial.degree_eq_natDegree hB]
        exact Nat.cast_lt.mpr (Nat.lt_of_succ_le (h 1 (by simpa using hB)))
  · rintro ⟨hA, hB⟩ j hj
    fin_cases j
    · change A ≠ 0 at hj
      change A.natDegree + 1 ≤ n
      rw [Polynomial.degree_eq_natDegree hj] at hA
      exact Nat.succ_le_of_lt (Nat.cast_lt.mp hA)
    · change B ≠ 0 at hj
      change B.natDegree + 1 ≤ m
      rw [Polynomial.degree_eq_natDegree hj] at hB
      exact Nat.succ_le_of_lt (Nat.cast_lt.mp hB)

/-- Canonical bridge: for `-1 < α` and `-1 < α + ν`, `(A, B)` defines a Type-I multiple
orthogonal polynomial vector on `(0, ∞)` with weights `(gammaWeight α, expIntWeight α ν)`
and multi-index `(n, m)` if and only if `(A ≠ 0 ∨ B ≠ 0) ∧ IsTypeIMOP α ν n m A B`. -/
theorem isTypeIMultipleOrthogonalOn_iff_isTypeIMOP {α ν : ℝ} (hα : -1 < α)
    (hαν : -1 < α + ν) (n m : ℕ) (A B : ℝ[X]) :
    Polynomial.IsTypeIMultipleOrthogonalOn (Ioi (0 : ℝ))
        ![gammaWeight α, expIntWeight α ν] ![n, m] ![A, B] ↔
      (A ≠ 0 ∨ B ≠ 0) ∧ IsTypeIMOP α ν n m A B := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := h.exists_ne_zero
    have hne : A ≠ 0 ∨ B ≠ 0 := by
      fin_cases j
      · exact Or.inl (by simpa using hj)
      · exact Or.inr (by simpa using hj)
    obtain ⟨hA, hB⟩ := (hasTypeIDegreeBound_iff_degree_lt n m A B).mp h.degree_bound
    refine ⟨hne, hA, hB, fun k hk ↦ ?_⟩
    have hmom := (h.ortho k (by simpa using hk)).2
    refine (setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_).symm.trans hmom
    rw [typeILinearForm_weights, ← mul_assoc, mul_comm (x ^ k), mul_assoc,
      ← Real.rpow_natCast x k, ← Real.rpow_add hx]
    congr 2; ring
  · rintro ⟨hne, hA, hB, horth⟩
    refine
      { exists_ne_zero := ?_
        degree_bound := (hasTypeIDegreeBound_iff_degree_lt n m A B).mpr ⟨hA, hB⟩
        ortho := fun k hk ↦ ?_ }
    · rcases hne with hA0 | hB0
      · exact ⟨0, by simpa using hA0⟩
      · exact ⟨1, by simpa using hB0⟩
    · have hk' : k + 1 < n + m := by simpa using hk
      have hs : max 0 (-ν) < α + (k : ℝ) + 1 :=
        max_lt (by linarith [Nat.cast_nonneg (α := ℝ) k])
          (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hint0 := integrableOn_typeIFun_mul_rpow ν A B hs
      have hcongr : EqOn (fun x : ℝ ↦ x ^ k *
          Polynomial.typeILinearForm ![gammaWeight α, expIntWeight α ν] ![A, B] x)
          (fun x : ℝ ↦ typeIFun ν A B x * x ^ (α + (k : ℝ) + 1 - 1)) (Ioi 0) :=
        fun x (hx : 0 < x) ↦ by
          dsimp only
          rw [typeILinearForm_weights, add_sub_cancel_right, ← mul_assoc, mul_comm (x ^ k),
            mul_assoc, ← Real.rpow_natCast x k, ← Real.rpow_add hx]
          congr 2; ring
      refine ⟨hint0.congr_fun (fun x hx ↦ (hcongr hx).symm) measurableSet_Ioi, ?_⟩
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
      simpa only [add_sub_cancel_right] using horth k hk'

/-- Canonical bridge: for `-1 < α` and `-1 < α + ν`, `(A, B)` defines a Type-I multiple
orthogonal polynomial vector on `(0, ∞)` if and only if `IsNonzeroTypeIMOP α ν n m A B`. -/
theorem isTypeIMultipleOrthogonalOn_iff_isNonzeroTypeIMOP {α ν : ℝ} (hα : -1 < α)
    (hαν : -1 < α + ν) (n m : ℕ) (A B : ℝ[X]) :
    Polynomial.IsTypeIMultipleOrthogonalOn (Ioi (0 : ℝ))
        ![gammaWeight α, expIntWeight α ν] ![n, m] ![A, B] ↔
      IsNonzeroTypeIMOP α ν n m A B :=
  isTypeIMultipleOrthogonalOn_iff_isTypeIMOP hα hαν n m A B

/-- Canonical bridge: for `-1 < α`, `-1 < α + ν`, and `1 ≤ n + m`, `(A, B)` defines a normal
Type-I system on `(0, ∞)` with weights `(gammaWeight α, expIntWeight α ν)` and multi-index
`(n, m)` if and only if `IsNormalizedTypeIMOP α ν n m A B`. -/
theorem isNormalTypeIOn_iff_isNormalizedTypeIMOP {α ν : ℝ} (hα : -1 < α)
    (hαν : -1 < α + ν) {n m : ℕ} (hnm : 1 ≤ n + m) (A B : ℝ[X]) :
    Polynomial.IsNormalTypeIOn (Ioi (0 : ℝ))
        ![gammaWeight α, expIntWeight α ν] ![n, m] ![A, B] ↔
      IsNormalizedTypeIMOP α ν n m A B := by
  constructor
  · intro h
    have hmo : Polynomial.IsTypeIMultipleOrthogonalOn (Ioi (0 : ℝ))
        ![gammaWeight α, expIntWeight α ν] ![n, m] ![A, B] :=
      h.isTypeIMultipleOrthogonalOn
    have htypeI := ((isTypeIMultipleOrthogonalOn_iff_isTypeIMOP hα hαν n m A B).mp hmo).2
    refine ⟨htypeI, ?_⟩
    have htop := h.top_moment.2
    simp only [Polynomial.multiIndexNorm_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] at htop
    refine (setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_).symm.trans htop
    rw [typeILinearForm_weights, ← mul_assoc, mul_comm (x ^ (n + m - 1)), mul_assoc,
      ← Real.rpow_natCast x (n + m - 1), ← Real.rpow_add hx]
    congr 2; ring
  · intro hAB
    have hmo := (isTypeIMultipleOrthogonalOn_iff_isTypeIMOP hα hαν n m A B).mpr
      ⟨hAB.ne_zero, hAB.1⟩
    have hs : max 0 (-ν) < α + ((n + m - 1 : ℕ) : ℝ) + 1 :=
      max_lt (by linarith [Nat.cast_nonneg (α := ℝ) (n + m - 1)])
        (by linarith [Nat.cast_nonneg (α := ℝ) (n + m - 1)])
    have hint0 := integrableOn_typeIFun_mul_rpow ν A B hs
    have hcongr : EqOn (fun x : ℝ ↦ x ^ (n + m - 1) *
        Polynomial.typeILinearForm ![gammaWeight α, expIntWeight α ν] ![A, B] x)
        (fun x : ℝ ↦ typeIFun ν A B x * x ^ (α + ((n + m - 1 : ℕ) : ℝ) + 1 - 1)) (Ioi 0) :=
      fun x (hx : 0 < x) ↦ by
        dsimp only
        rw [typeILinearForm_weights, add_sub_cancel_right, ← mul_assoc,
          mul_comm (x ^ (n + m - 1)), mul_assoc, ← Real.rpow_natCast x (n + m - 1),
          ← Real.rpow_add hx]
        congr 2; ring
    refine
      { norm_pos := by simpa using hnm
        degree_bound := hmo.degree_bound
        ortho := hmo.ortho
        top_moment := ?_ }
    simp only [Polynomial.multiIndexNorm_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨hint0.congr_fun (fun x hx ↦ (hcongr hx).symm) measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    simpa only [add_sub_cancel_right] using hAB.2

/-- Every normalized type I MOP pair `(A, B)` induces a canonical `Polynomial.IsNormalTypeIOn`
system on `(0, ∞)` with weights `(gammaWeight α, expIntWeight α ν)`. -/
theorem IsNormalizedTypeIMOP.isNormalTypeIOn {α ν : ℝ} (hα : -1 < α)
    (hαν : -1 < α + ν) {n m : ℕ} (hnm : 1 ≤ n + m) {A B : ℝ[X]}
    (hAB : IsNormalizedTypeIMOP α ν n m A B) :
    Polynomial.IsNormalTypeIOn (Ioi (0 : ℝ))
      ![gammaWeight α, expIntWeight α ν] ![n, m] ![A, B] :=
  (isNormalTypeIOn_iff_isNormalizedTypeIMOP hα hαν hnm A B).mpr hAB

/-- Every normalized type I MOP pair `(A, B)` induces a canonical
`Polynomial.IsTypeIMultipleOrthogonalOn` system on `(0, ∞)` with weights
`(gammaWeight α, expIntWeight α ν)`. -/
theorem IsNormalizedTypeIMOP.isTypeIMultipleOrthogonalOn {α ν : ℝ} (hα : -1 < α)
    (hαν : -1 < α + ν) {n m : ℕ} {A B : ℝ[X]}
    (hAB : IsNormalizedTypeIMOP α ν n m A B) :
    Polynomial.IsTypeIMultipleOrthogonalOn (Ioi (0 : ℝ))
      ![gammaWeight α, expIntWeight α ν] ![n, m] ![A, B] :=
  (isTypeIMultipleOrthogonalOn_iff_isTypeIMOP hα hαν n m A B).mpr ⟨hAB.ne_zero, hAB.1⟩

end CanonicalMultipleOrthogonal

end Papers.arxiv_2211_04858

end
