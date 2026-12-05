module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Podolskii, Nikolay V. Proskurin,
   "Polynomial Threshold Functions for Decision Lists", arXiv:2207.09371,
   https://arxiv.org/abs/2207.09371, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2022.52. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Polynomial Threshold Functions and Decision Lists

This module defines the core mathematical objects of Podolskii and Proskurin,
*Polynomial Threshold Functions for Decision Lists* (`arXiv:2207.09371`), Sections 1–3:

* Polynomial $\ell_1$-weight `polyWeight` (`Polynomial`) and `mvPolyWeight` (`MvPolynomial`),
  corresponding to $|||p|||$ (Section 2, line 98).
* Integer polynomial threshold functions (`IsIntPTFOn`, `ComputesOn`) over subsets
  $S \subseteq \{0, 1\}^n$ (Section 1, lines 43–45), together with a bridge to
  `Cslib.BitString.IsPTF`.
* Pointwise $\varepsilon$-approximation (`EpsApproxOn`, `HasEpsApproxOn`) over subsets
  $S \subseteq \{0, 1\}^n$ (Section 2, lines 103–105).
* Hamming balls `hammingBall n k` ($\{0, 1\}^n_{\le k}$).
* Boolean literals (`Literal`), decision lists (`DecisionList`, Section 1, lines 55–61),
  modified decision lists (`ModifiedDecisionList`, Section 2, line 100), literal deduplication,
  and the $\mathrm{ODD\text{-}MAX\text{-}BIT}_n$ function (`oddMaxBit`, Section 3, lines 211–213).

## Main definitions

* `Papers.arxiv_2207_09371.polyWeight`, `Papers.arxiv_2207_09371.mvPolyWeight`
* `Papers.arxiv_2207_09371.hammingBall`
* `Papers.arxiv_2207_09371.ComputesOn`, `Papers.arxiv_2207_09371.IsIntPTFOn`
* `Papers.arxiv_2207_09371.EpsApproxOn`, `Papers.arxiv_2207_09371.HasEpsApproxOn`
* `Papers.arxiv_2207_09371.Literal`, `Papers.arxiv_2207_09371.DecisionList`,
  `Papers.arxiv_2207_09371.ModifiedDecisionList`
* `Papers.arxiv_2207_09371.oddMaxBit`
-/

public section

namespace Papers.arxiv_2207_09371

open Cslib Cslib.BitString Finset

/-! ### Univariate Polynomial Weight $|||p|||$ -/

section PolyWeightBasic

variable {R : Type*} [CommRing R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- The $\ell_1$-weight $|||p|||$ of a univariate polynomial, defined as the sum of absolute values
of its coefficients. -/
noncomputable def polyWeight (p : Polynomial R) : R :=
  ∑ k ∈ p.support, |p.coeff k|

theorem polyWeight_eq_sum_range (p : Polynomial R) {N : ℕ} (hN : p.natDegree < N) :
    polyWeight p = ∑ k ∈ Finset.range N, |p.coeff k| := by
  unfold polyWeight
  refine Finset.sum_subset (fun k hk => ?_) (fun k _ hk => ?_)
  · rw [Finset.mem_range]
    exact lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp k hk) hN
  · rw [Polynomial.notMem_support_iff.mp hk, abs_zero]

@[simp]
theorem polyWeight_zero : polyWeight (0 : Polynomial R) = 0 := by
  simp [polyWeight]

@[simp]
theorem polyWeight_C (c : R) : polyWeight (Polynomial.C c) = |c| := by
  by_cases hc : c = 0
  · subst hc; simp
  · simp [polyWeight, Polynomial.support_C hc]

theorem polyWeight_nonneg (p : Polynomial R) : 0 ≤ polyWeight p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

omit [IsOrderedAddMonoid R] in
@[simp]
theorem polyWeight_neg (p : Polynomial R) : polyWeight (-p) = polyWeight p := by
  simp [polyWeight, Polynomial.support_neg]

theorem polyWeight_add_le (p q : Polynomial R) :
    polyWeight (p + q) ≤ polyWeight p + polyWeight q := by
  set N := max p.natDegree q.natDegree + 1
  have hp : p.natDegree < N := by omega
  have hq : q.natDegree < N := by omega
  have hpq : (p + q).natDegree < N :=
    lt_of_le_of_lt (Polynomial.natDegree_add_le p q) (by omega)
  rw [polyWeight_eq_sum_range (p + q) hpq, polyWeight_eq_sum_range p hp,
    polyWeight_eq_sum_range q hq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Polynomial.coeff_add]
  exact abs_add_le _ _

theorem polyWeight_sub_le (p q : Polynomial R) :
    polyWeight (p - q) ≤ polyWeight p + polyWeight q := by
  rw [sub_eq_add_neg, ← polyWeight_neg q]
  exact polyWeight_add_le p (-q)

theorem polyWeight_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial R) :
    polyWeight (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyWeight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polyWeight_add_le _ _).trans (add_le_add le_rfl ih)

theorem polyWeight_monomial (k : ℕ) (c : R) :
    polyWeight (Polynomial.monomial k c) = |c| := by
  by_cases hc : c = 0
  · subst hc; simp
  · simp [polyWeight, Polynomial.support_monomial k hc]

theorem polyWeight_mul_X (p : Polynomial R) :
    polyWeight (p * Polynomial.X) = polyWeight p := by
  set N := p.natDegree + 2
  have hp : p.natDegree < p.natDegree + 1 := by omega
  have hpX : (p * Polynomial.X).natDegree < N := by
    have h1 := Polynomial.natDegree_mul_le (p := p) (q := Polynomial.X)
    have h2 : (Polynomial.X : Polynomial R).natDegree ≤ 1 := Polynomial.natDegree_X_le
    omega
  rw [polyWeight_eq_sum_range (p * Polynomial.X) hpX, polyWeight_eq_sum_range p hp,
    show N = (p.natDegree + 1) + 1 by omega, Finset.sum_range_succ']
  simp [Polynomial.coeff_mul_X]

theorem polyWeight_X_mul (p : Polynomial R) :
    polyWeight (Polynomial.X * p) = polyWeight p := by
  rw [mul_comm, polyWeight_mul_X]

theorem polyWeight_divX_le (p : Polynomial R) :
    polyWeight p.divX ≤ polyWeight p := by
  set N := p.natDegree + 1
  have hp : p.natDegree < N := by omega
  have hpd : p.divX.natDegree < N :=
    lt_of_le_of_lt Polynomial.natDegree_divX_le hp
  rw [polyWeight_eq_sum_range p.divX hpd,
    polyWeight_eq_sum_range p (by omega : p.natDegree < N + 1)]
  conv_rhs => rw [Finset.sum_range_succ']
  simp only [Polynomial.coeff_divX]
  exact le_add_of_nonneg_right (abs_nonneg (p.coeff 0))

end PolyWeightBasic

section PolyWeightRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

@[simp]
theorem polyWeight_one : polyWeight (1 : Polynomial R) = 1 := by
  simpa using polyWeight_C (1 : R)

@[simp]
theorem polyWeight_X : polyWeight (Polynomial.X : Polynomial R) = 1 := by
  simp [polyWeight, Polynomial.support_X]

theorem polyWeight_C_mul (c : R) (p : Polynomial R) :
    polyWeight (Polynomial.C c * p) = |c| * polyWeight p := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hsupp : (Polynomial.C c * p).support = p.support := by
      ext k
      simp [Polynomial.mem_support_iff, hc]
    rw [polyWeight, hsupp, polyWeight, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_C_mul, abs_mul]

theorem polyWeight_mul_le (p q : Polynomial R) :
    polyWeight (p * q) ≤ polyWeight p * polyWeight q := by
  conv_lhs => rw [p.as_sum_support, Finset.sum_mul]
  refine (polyWeight_sum_le (R := R) p.support
    (fun k => Polynomial.monomial k (p.coeff k) * q)).trans ?_
  rw [polyWeight, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have hmk : Polynomial.monomial k (p.coeff k) * q =
      Polynomial.C (p.coeff k) * (q * Polynomial.X ^ k) := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, mul_comm (Polynomial.X ^ k) q]
  rw [hmk, polyWeight_C_mul]
  have hpow : ∀ m : ℕ, polyWeight (q * Polynomial.X ^ m) = polyWeight q := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mul_assoc, polyWeight_mul_X, ih]
  rw [hpow k]

theorem polyWeight_pow_le (p : Polynomial R) (k : ℕ) :
    polyWeight (p ^ k) ≤ polyWeight p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (polyWeight_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ih (polyWeight_nonneg p))

theorem polyWeight_comp_le (p q : Polynomial R) :
    polyWeight (p.comp q) ≤ polyWeight p * max 1 (polyWeight q) ^ p.natDegree := by
  conv_lhs => rw [p.as_sum_support, Polynomial.sum_comp]
  refine (polyWeight_sum_le (R := R) p.support
    (fun k => (Polynomial.monomial k (p.coeff k)).comp q)).trans ?_
  rw [polyWeight, Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.pow_comp, Polynomial.X_comp, polyWeight_C_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hle : k ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp k hk
  calc polyWeight (q ^ k)
      ≤ polyWeight q ^ k := polyWeight_pow_le q k
    _ ≤ max 1 (polyWeight q) ^ k :=
        pow_le_pow_left₀ (polyWeight_nonneg q) (le_max_right 1 _) k
    _ ≤ max 1 (polyWeight q) ^ p.natDegree :=
        pow_le_pow_right₀ (le_max_left 1 _) hle

theorem polyWeight_map_intCast (p : Polynomial ℤ) :
    polyWeight (p.map (Int.castRingHom ℝ)) = ((polyWeight p : ℤ) : ℝ) := by
  have hsupp : (p.map (Int.castRingHom ℝ)).support = p.support := by
    ext k
    simp [Polynomial.mem_support_iff]
  rw [polyWeight, hsupp, polyWeight, Int.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Polynomial.coeff_map]

end PolyWeightRing

/-! ### Multivariate Polynomial Weight $|||p|||$ -/

section MvPolyWeightBasic

variable {σ R : Type*} [CommRing R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- The $\ell_1$-weight $|||p|||$ of a multivariate polynomial, defined as the sum of absolute
values of its coefficients. -/
noncomputable def mvPolyWeight (p : MvPolynomial σ R) : R :=
  ∑ m ∈ p.support, |p.coeff m|

theorem mvPolyWeight_eq_sum_of_support_subset (p : MvPolynomial σ R)
    {s : Finset (σ →₀ ℕ)} (hs : p.support ⊆ s) :
    mvPolyWeight p = ∑ m ∈ s, |p.coeff m| := by
  unfold mvPolyWeight
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.mp hm, abs_zero]

@[simp]
theorem mvPolyWeight_zero : mvPolyWeight (0 : MvPolynomial σ R) = 0 := by
  simp [mvPolyWeight]

@[simp]
theorem mvPolyWeight_C (c : R) : mvPolyWeight (MvPolynomial.C c : MvPolynomial σ R) = |c| := by
  classical
  by_cases hc : c = 0
  · subst hc; simp
  · have hsupp : (MvPolynomial.C c : MvPolynomial σ R).support = {0} := by
      ext m
      simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, Finset.mem_singleton]
      by_cases hm : 0 = m
      · subst hm; simp [hc]
      · simp [hm, Ne.symm hm]
    rw [mvPolyWeight, hsupp, Finset.sum_singleton, MvPolynomial.coeff_C]
    simp

theorem mvPolyWeight_nonneg (p : MvPolynomial σ R) : 0 ≤ mvPolyWeight p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

omit [IsOrderedAddMonoid R] in
@[simp]
theorem mvPolyWeight_neg (p : MvPolynomial σ R) : mvPolyWeight (-p) = mvPolyWeight p := by
  have hsupp : (-p).support = p.support := by
    ext m; simp [MvPolynomial.mem_support_iff]
  rw [mvPolyWeight, hsupp, mvPolyWeight]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp

theorem mvPolyWeight_add_le (p q : MvPolynomial σ R) :
    mvPolyWeight (p + q) ≤ mvPolyWeight p + mvPolyWeight q := by
  classical
  set s := p.support ∪ q.support
  have hp : p.support ⊆ s := Finset.subset_union_left
  have hq : q.support ⊆ s := Finset.subset_union_right
  have hpq : (p + q).support ⊆ s := MvPolynomial.support_add
  rw [mvPolyWeight_eq_sum_of_support_subset (p + q) hpq,
    mvPolyWeight_eq_sum_of_support_subset p hp,
    mvPolyWeight_eq_sum_of_support_subset q hq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  have hadd : (p + q).coeff m = p.coeff m + q.coeff m := by
    simp
  rw [hadd]
  exact abs_add_le _ _

theorem mvPolyWeight_sub_le (p q : MvPolynomial σ R) :
    mvPolyWeight (p - q) ≤ mvPolyWeight p + mvPolyWeight q := by
  rw [sub_eq_add_neg, ← mvPolyWeight_neg q]
  exact mvPolyWeight_add_le p (-q)

theorem mvPolyWeight_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R) :
    mvPolyWeight (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvPolyWeight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (mvPolyWeight_add_le _ _).trans (add_le_add le_rfl ih)

end MvPolyWeightBasic

section MvPolyWeightRing

variable {σ R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

@[simp]
theorem mvPolyWeight_one : mvPolyWeight (1 : MvPolynomial σ R) = 1 := by
  simpa using mvPolyWeight_C (σ := σ) (1 : R)

@[simp]
theorem mvPolyWeight_X (i : σ) : mvPolyWeight (MvPolynomial.X i : MvPolynomial σ R) = 1 := by
  classical
  rw [mvPolyWeight, MvPolynomial.support_X]
  simp

theorem mvPolyWeight_C_mul (c : R) (p : MvPolynomial σ R) :
    mvPolyWeight (MvPolynomial.C c * p) = |c| * mvPolyWeight p := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hsupp : (MvPolynomial.C c * p).support = p.support := by
      ext m
      simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, hc]
    rw [mvPolyWeight, hsupp, mvPolyWeight, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_C_mul, abs_mul]

private theorem mvPolyWeight_monomial_mul (d : σ →₀ ℕ) (c : R) (q : MvPolynomial σ R) :
    mvPolyWeight (MvPolynomial.monomial d c * q) = |c| * mvPolyWeight q := by
  classical
  by_cases hc : c = 0
  · subst hc; simp
  · have hsupp : (MvPolynomial.monomial d c * q).support =
        q.support.image (fun m => d + m) := by
      ext m
      simp only [MvPolynomial.mem_support_iff, Finset.mem_image]
      constructor
      · intro hm
        have h' := MvPolynomial.support_mul (MvPolynomial.monomial d c) q
          (MvPolynomial.mem_support_iff.mpr hm)
        have hmon : (MvPolynomial.monomial d c : MvPolynomial σ R).support = {d} := by
          ext k
          simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial, hc, eq_comm]
        rw [hmon] at h'
        rcases Finset.mem_add.mp h' with ⟨d', hd', m', hm', rfl⟩
        rw [Finset.mem_singleton.mp hd']
        exact ⟨m', MvPolynomial.mem_support_iff.mp hm', rfl⟩
      · rintro ⟨m', hm', rfl⟩
        rw [MvPolynomial.coeff_monomial_mul]
        exact mul_ne_zero hc hm'
    rw [mvPolyWeight, hsupp, Finset.sum_image (fun _ _ _ _ h => add_left_cancel h),
      mvPolyWeight, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_monomial_mul, abs_mul]

theorem mvPolyWeight_mul_le (p q : MvPolynomial σ R) :
    mvPolyWeight (p * q) ≤ mvPolyWeight p * mvPolyWeight q := by
  conv_lhs => rw [p.as_sum, Finset.sum_mul]
  refine (mvPolyWeight_sum_le (R := R) p.support
    (fun m => MvPolynomial.monomial m (p.coeff m) * q)).trans ?_
  rw [mvPolyWeight, Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [mvPolyWeight_monomial_mul]

theorem mvPolyWeight_pow_le (p : MvPolynomial σ R) (k : ℕ) :
    mvPolyWeight (p ^ k) ≤ mvPolyWeight p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (mvPolyWeight_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ih (mvPolyWeight_nonneg p))

/-- Composing a univariate polynomial `p` with a multivariate polynomial `q` satisfies
$|||p(q)||| \le |||p||| \cdot \max(1, |||q|||)^{\deg p}$ (cf. Section 3, lines 188–189). -/
theorem mvPolyWeight_aeval_le (p : Polynomial R) (q : MvPolynomial σ R) :
    mvPolyWeight (Polynomial.aeval q p) ≤
      polyWeight p * max 1 (mvPolyWeight q) ^ p.natDegree := by
  conv_lhs => rw [p.as_sum_support, map_sum]
  refine (mvPolyWeight_sum_le (R := R) p.support
    (fun k => Polynomial.aeval q (Polynomial.monomial k (p.coeff k)))).trans ?_
  rw [polyWeight, Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
    Polynomial.aeval_X, MvPolynomial.algebraMap_eq, mvPolyWeight_C_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hle : k ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp k hk
  calc mvPolyWeight (q ^ k)
      ≤ mvPolyWeight q ^ k := mvPolyWeight_pow_le q k
    _ ≤ max 1 (mvPolyWeight q) ^ k :=
        pow_le_pow_left₀ (mvPolyWeight_nonneg q) (le_max_right 1 _) k
    _ ≤ max 1 (mvPolyWeight q) ^ p.natDegree :=
        pow_le_pow_right₀ (le_max_left 1 _) hle

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Degree bound for composing a univariate polynomial `p` with a multivariate polynomial `q`. -/
theorem totalDegree_aeval_le (p : Polynomial R) (q : MvPolynomial σ R) :
    (Polynomial.aeval q p).totalDegree ≤ p.natDegree * q.totalDegree := by
  conv_lhs => rw [p.as_sum_support, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
    Polynomial.aeval_X, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_pow q k).trans ?_
  exact Nat.mul_le_mul_right _ (Polynomial.le_natDegree_of_mem_supp k hk)

theorem mvPolyWeight_map_intCast (p : MvPolynomial σ ℤ) :
    mvPolyWeight (MvPolynomial.map (Int.castRingHom ℝ) p) = ((mvPolyWeight p : ℤ) : ℝ) := by
  have hsupp : (MvPolynomial.map (Int.castRingHom ℝ) p).support = p.support := by
    ext m
    simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
  rw [mvPolyWeight, hsupp, mvPolyWeight, Int.cast_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [MvPolynomial.coeff_map]

/-- On any point of the Boolean cube `{0, 1}^σ`, the evaluation of `p` is bounded in absolute value
by its $\ell_1$-weight $|||p|||$. -/
theorem abs_eval_bitPoint_le_mvPolyWeight (p : MvPolynomial σ R) (x : σ → Bool) :
    |MvPolynomial.eval (bitPoint x) p| ≤ mvPolyWeight p := by
  rw [MvPolynomial.eval_eq, mvPolyWeight]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [abs_mul]
  have hprod : |m.prod fun i e => bitPoint (R := R) x i ^ e| ≤ 1 := by
    rw [Finsupp.prod, Finset.abs_prod]
    classical
    induction m.support using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha_le : |bitPoint (R := R) x a ^ m a| ≤ 1 := by
        rw [abs_pow]
        cases hxa : x a
        · simp only [bitPoint, bitVal, hxa, Bool.false_eq_true, ↓reduceIte, abs_zero]
          rcases eq_or_ne (m a) 0 with h0 | hne
          · simp [h0]
          · simp [zero_pow hne]
        · simp [bitPoint, bitVal, hxa]
      have hs_nonneg : 0 ≤ ∏ i ∈ s, |bitPoint (R := R) x i ^ m i| :=
        Finset.prod_nonneg fun _ _ => abs_nonneg _
      have := mul_le_mul ha_le ih hs_nonneg zero_le_one
      simpa using this
  exact mul_le_of_le_one_right (abs_nonneg _) hprod

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Evaluating `Polynomial.aeval q p` at `z` equals `p.eval (q.eval z)`. -/
theorem eval_aeval_eq (p : Polynomial R) (q : MvPolynomial σ R) (z : σ → R) :
    MvPolynomial.eval z (Polynomial.aeval q p) = p.eval (MvPolynomial.eval z q) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp [map_add, ih₁, ih₂]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [MvPolynomial.algebraMap_eq]

end MvPolyWeightRing

/-! ### Hamming Balls, Integer PTFs, and $\varepsilon$-Approximations -/

/-- The Hamming ball $\{0, 1\}^n_{\le k}$ of bit strings of weight at most `k`. -/
def hammingBall (n k : ℕ) : Set (BitString n) :=
  {x | weight x ≤ k}

theorem mem_hammingBall_iff {n k : ℕ} {x : BitString n} :
    x ∈ hammingBall n k ↔ weight x ≤ k :=
  Iff.rfl

theorem zero_mem_hammingBall (n k : ℕ) :
    (fun _ : Fin n => false) ∈ hammingBall n k := by
  simp [hammingBall, weight]

/-- A Boolean function `f` is computed on a domain `S ⊆ {0, 1}^n` by an integer polynomial `p`
if `signVal (f x) * p(x) > 0` for all `x ∈ S` (equivalently `f(x) = sign(p(x))` with `p(x) ≠ 0`,
Section 1, lines 43–45). -/
def ComputesOn {n : ℕ} (S : Set (BitString n)) (p : MvPolynomial (Fin n) ℤ)
    (f : BooleanFunction n) : Prop :=
  ∀ x ∈ S, 0 < signVal (f x) * ((MvPolynomial.eval (bitPoint x) p : ℤ) : ℝ)

theorem computesOn_iff {n : ℕ} {S : Set (BitString n)} {p : MvPolynomial (Fin n) ℤ}
    {f : BooleanFunction n} :
    ComputesOn S p f ↔
      ∀ x ∈ S, 0 < signVal (f x) * ((MvPolynomial.eval (bitPoint x) p : ℤ) : ℝ) := by
  rfl

/-- `f` has an integer polynomial threshold function (PTF) on `S ⊆ {0, 1}^n` of degree at most `d`
and weight at most `W` (Section 1, lines 43–45). -/
def IsIntPTFOn {n : ℕ} (S : Set (BitString n)) (d : ℕ) (W : ℝ)
    (f : BooleanFunction n) : Prop :=
  ∃ p : MvPolynomial (Fin n) ℤ,
    p.totalDegree ≤ d ∧ ((mvPolyWeight p : ℤ) : ℝ) ≤ W ∧ ComputesOn S p f

theorem isIntPTFOn_iff {n : ℕ} {S : Set (BitString n)} {d : ℕ} {W : ℝ}
    {f : BooleanFunction n} :
    IsIntPTFOn S d W f ↔
      ∃ p : MvPolynomial (Fin n) ℤ,
        p.totalDegree ≤ d ∧ ((mvPolyWeight p : ℤ) : ℝ) ≤ W ∧ ComputesOn S p f := by
  rfl

theorem IsIntPTFOn.mono_domain {n : ℕ} {S T : Set (BitString n)} {d : ℕ} {W : ℝ}
    {f : BooleanFunction n} (hST : S ⊆ T) (h : IsIntPTFOn T d W f) :
    IsIntPTFOn S d W f := by
  obtain ⟨p, hdeg, hwt, hcomp⟩ := h
  exact ⟨p, hdeg, hwt, fun x hx => hcomp x (hST hx)⟩

theorem IsIntPTFOn.mono_degree {n : ℕ} {S : Set (BitString n)} {d₁ d₂ : ℕ} {W : ℝ}
    {f : BooleanFunction n} (hd : d₁ ≤ d₂) (h : IsIntPTFOn S d₁ W f) :
    IsIntPTFOn S d₂ W f := by
  obtain ⟨p, hdeg, hwt, hcomp⟩ := h
  exact ⟨p, hdeg.trans hd, hwt, hcomp⟩

theorem IsIntPTFOn.mono_weight {n : ℕ} {S : Set (BitString n)} {d : ℕ} {W₁ W₂ : ℝ}
    {f : BooleanFunction n} (hW : W₁ ≤ W₂) (h : IsIntPTFOn S d W₁ f) :
    IsIntPTFOn S d W₂ f := by
  obtain ⟨p, hdeg, hwt, hcomp⟩ := h
  exact ⟨p, hdeg, hwt.trans hW, hcomp⟩

/-- Evaluating the real cast of an integer multivariate polynomial at a Boolean point equals the
real cast of its integer evaluation. -/
theorem eval_map_intCast_bitPoint {σ : Type*} (p : MvPolynomial σ ℤ) (x : σ → Bool) :
    MvPolynomial.eval (bitPoint x) (MvPolynomial.map (Int.castRingHom ℝ) p) =
      ((MvPolynomial.eval (bitPoint x) p : ℤ) : ℝ) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X, Int.cast_mul, ih]
    cases x i <;> simp [bitPoint, bitVal]

/-- Every integer PTF on the full cube `{0, 1}^n` of degree at most `d` is a `Cslib.BitString.IsPTF`
of degree at most `d`. -/
theorem IsIntPTFOn.to_cslib_isPTF {n d : ℕ} {W : ℝ} {f : BooleanFunction n}
    (h : IsIntPTFOn Set.univ d W f) : Cslib.BitString.IsPTF d f := by
  obtain ⟨p, hdeg, -, hcomp⟩ := h
  rw [Cslib.BitString.isPTF_iff]
  refine ⟨fun x => ((MvPolynomial.eval (bitPoint x) p : ℤ) : ℝ), ?_,
    fun x => hcomp x (Set.mem_univ x)⟩
  have hmem : (fun x : BitString n => ((MvPolynomial.eval (bitPoint x) p : ℤ) : ℝ)) ∈
      lowDegree ℝ (Fin n) d := by
    rw [lowDegree_eq_map_restrictTotalDegree]
    refine ⟨MvPolynomial.map (Int.castRingHom ℝ) p, ?_, ?_⟩
    · rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree]
      have hsupp : (MvPolynomial.map (Int.castRingHom ℝ) p).support ⊆ p.support := by
        intro m hm
        simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map,
          Int.coe_castRingHom, Int.cast_ne_zero] at hm
        exact MvPolynomial.mem_support_iff.mpr hm
      exact (Finset.sup_mono hsupp).trans hdeg
    · funext x
      have haev : ∀ q : MvPolynomial (Fin n) ℝ,
          MvPolynomial.aeval (fun i (y : BitString n) => bitVal ℝ (y i)) q x =
            MvPolynomial.eval (bitPoint x) q := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C a => simp
        | add q₁ q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
        | mul_X q i ih => simp [map_mul, ih, bitPoint]
      exact (haev _).trans (eval_map_intCast_bitPoint p x)
  exact fun S hS => fourierCoeff_eq_zero_of_mem_lowDegree hmem hS

/-- A real multivariate polynomial `p` $\varepsilon$-approximates a real-valued function `f` on
`S ⊆ {0, 1}^n` (Section 2, lines 103–105). -/
def EpsApproxOn {n : ℕ} (S : Set (BitString n)) (ε : ℝ) (p : MvPolynomial (Fin n) ℝ)
    (f : BitString n → ℝ) : Prop :=
  ∀ x ∈ S, |f x - MvPolynomial.eval (bitPoint x) p| ≤ ε

theorem epsApproxOn_iff {n : ℕ} {S : Set (BitString n)} {ε : ℝ} {p : MvPolynomial (Fin n) ℝ}
    {f : BitString n → ℝ} :
    EpsApproxOn S ε p f ↔ ∀ x ∈ S, |f x - MvPolynomial.eval (bitPoint x) p| ≤ ε := by
  rfl

/-- A real-valued function `f : {0, 1}^n → ℝ` can be $\varepsilon$-approximated on `S` by a
polynomial of degree at most `d` and weight at most `W`. -/
def HasEpsApproxOn {n : ℕ} (S : Set (BitString n)) (ε : ℝ) (d : ℕ) (W : ℝ)
    (f : BitString n → ℝ) : Prop :=
  ∃ p : MvPolynomial (Fin n) ℝ,
    p.totalDegree ≤ d ∧ mvPolyWeight p ≤ W ∧ EpsApproxOn S ε p f

theorem hasEpsApproxOn_iff {n : ℕ} {S : Set (BitString n)} {ε : ℝ} {d : ℕ} {W : ℝ}
    {f : BitString n → ℝ} :
    HasEpsApproxOn S ε d W f ↔
      ∃ p : MvPolynomial (Fin n) ℝ,
        p.totalDegree ≤ d ∧ mvPolyWeight p ≤ W ∧ EpsApproxOn S ε p f := by
  rfl

/-! ### Literals, Decision Lists, and Modified Decision Lists -/

/-- A Boolean literal on `n` variables: either an unnegated variable `x_i` (`negated = false`) or
its negation `¬x_i` (`negated = true`). -/
@[ext]
structure Literal (n : ℕ) where
  /-- The variable index. -/
  var : Fin n
  /-- Whether the variable is negated (`false` for `x_i`, `true` for `¬x_i`). -/
  negated : Bool
  deriving DecidableEq

/-- Evaluation of a literal on a Boolean input `x ∈ {0, 1}^n`. -/
def Literal.eval {n : ℕ} (ℓ : Literal n) (x : BitString n) : Bool :=
  if ℓ.negated then !x ℓ.var else x ℓ.var

@[simp]
theorem Literal.eval_mk_false {n : ℕ} (i : Fin n) (x : BitString n) :
    Literal.eval ⟨i, false⟩ x = x i := by
  rfl

@[simp]
theorem Literal.eval_mk_true {n : ℕ} (i : Fin n) (x : BitString n) :
    Literal.eval ⟨i, true⟩ x = !x i := by
  rfl

theorem Literal.eval_of_negated_false {n : ℕ} {ℓ : Literal n} (h : ℓ.negated = false)
    (x : BitString n) : ℓ.eval x = x ℓ.var := by
  simp [Literal.eval, h]

theorem Literal.eval_of_negated_true {n : ℕ} {ℓ : Literal n} (h : ℓ.negated = true)
    (x : BitString n) : ℓ.eval x = !x ℓ.var := by
  simp [Literal.eval, h]

/-- Arithmetization $\tilde{\ell}$ of a literal: $x_j$ if unnegated and $1 - x_j$ if negated
(Section 2, lines 90–96). -/
noncomputable def Literal.arith {n : ℕ} (R : Type*) [CommRing R] (ℓ : Literal n) :
    MvPolynomial (Fin n) R :=
  if ℓ.negated then 1 - MvPolynomial.X ℓ.var else MvPolynomial.X ℓ.var

theorem Literal.eval_arith {n : ℕ} {R : Type*} [CommRing R] (ℓ : Literal n) (x : BitString n) :
    MvPolynomial.eval (bitPoint x) (ℓ.arith R) = bitVal R (ℓ.eval x) := by
  unfold Literal.arith Literal.eval
  cases ℓ.negated <;> simp [bitPoint, bitVal_not]

theorem Literal.totalDegree_arith_le {n : ℕ} {R : Type*} [CommRing R] (ℓ : Literal n) :
    (ℓ.arith R).totalDegree ≤ 1 := by
  have hX : (MvPolynomial.X ℓ.var : MvPolynomial (Fin n) R).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
  unfold Literal.arith
  cases ℓ.negated
  · simpa using hX
  · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) hX)

theorem Literal.mvPolyWeight_arith_le {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (ℓ : Literal n) :
    mvPolyWeight (ℓ.arith R) ≤ 2 := by
  unfold Literal.arith
  cases ℓ.negated
  · simp only [Bool.false_eq_true, ↓reduceIte, mvPolyWeight_X]
    exact one_le_two
  · simp only [↓reduceIte]
    refine (mvPolyWeight_sub_le _ _).trans ?_
    simp only [mvPolyWeight_one, mvPolyWeight_X]
    exact le_of_eq (by ring)

theorem Literal.map_intCast_arith {n : ℕ} (ℓ : Literal n) :
    MvPolynomial.map (Int.castRingHom ℝ) (ℓ.arith ℤ) = ℓ.arith ℝ := by
  unfold Literal.arith
  cases ℓ.negated <;> simp

instance {n : ℕ} : Fintype (Literal n) :=
  Fintype.ofEquiv (Fin n × Bool)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun ℓ => (ℓ.var, ℓ.negated)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

theorem card_literal (n : ℕ) : Fintype.card (Literal n) = 2 * n := by
  have heq : Literal n ≃ Fin n × Bool :=
    { toFun := fun ℓ => (ℓ.var, ℓ.negated)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Fintype.card_congr heq, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- A single rule `(ℓ, b)` of a decision list, pairing a literal `ℓ` with a Boolean output `b`
(whose `±1` sign is `signVal b`). -/
@[ext]
structure Rule (n : ℕ) where
  /-- The guard literal. -/
  lit : Literal n
  /-- The output bit (interpreted as `signVal out ∈ {-1, 1}`). -/
  out : Bool
  deriving DecidableEq

/-- A decision list on `n` Boolean variables: a finite sequence of literal-output rules and a
default output bit (Section 1, lines 55–61). -/
@[ext]
structure DecisionList (n : ℕ) where
  /-- The ordered sequence of `(literal, output)` rules. -/
  rules : List (Rule n)
  /-- The default output bit when no rule literal is satisfied. -/
  defaultOut : Bool
  deriving DecidableEq

/-- Evaluate a list of rules on `x`, returning the output bit of the first satisfied literal,
or `none` if no literal is satisfied. -/
def evalRules {n : ℕ} : List (Rule n) → BitString n → Option Bool
  | [], _ => none
  | r :: rs, x => if r.lit.eval x then some r.out else evalRules rs x

@[simp]
theorem evalRules_nil {n : ℕ} (x : BitString n) : evalRules ([] : List (Rule n)) x = none := by
  rfl

@[simp]
theorem evalRules_cons {n : ℕ} (r : Rule n) (rs : List (Rule n)) (x : BitString n) :
    evalRules (r :: rs) x = if r.lit.eval x then some r.out else evalRules rs x := by
  rfl

/-- Evaluation of a decision list as a Boolean function `{0, 1}^n → Bool` (whose `±1` value is
`signVal (L.eval x)`). -/
def DecisionList.eval {n : ℕ} (L : DecisionList n) (x : BitString n) : Bool :=
  (evalRules L.rules x).getD L.defaultOut

theorem DecisionList.eval_of_evalRules_none {n : ℕ} {L : DecisionList n} {x : BitString n}
    (h : evalRules L.rules x = none) : L.eval x = L.defaultOut := by
  simp [DecisionList.eval, h]

theorem DecisionList.eval_of_evalRules_some {n : ℕ} {L : DecisionList n} {x : BitString n}
    {b : Bool} (h : evalRules L.rules x = some b) : L.eval x = b := by
  simp [DecisionList.eval, h]

/-- The length of a decision list is the number of its rules. -/
def DecisionList.length {n : ℕ} (L : DecisionList n) : ℕ :=
  L.rules.length

theorem DecisionList.length_eq_rules_length {n : ℕ} (L : DecisionList n) :
    L.length = L.rules.length := by
  rfl

/-- A modified decision list on `n` Boolean variables: a sequence of literal-output rules whose
default value when no literal is satisfied is `0` instead of `±1` (Section 2, line 100). -/
@[ext]
structure ModifiedDecisionList (n : ℕ) where
  /-- The ordered sequence of `(literal, output)` rules. -/
  rules : List (Rule n)
  deriving DecidableEq

/-- The length of a modified decision list is the number of its rules. -/
def ModifiedDecisionList.length {n : ℕ} (L : ModifiedDecisionList n) : ℕ :=
  L.rules.length

theorem ModifiedDecisionList.length_eq_rules_length {n : ℕ} (L : ModifiedDecisionList n) :
    L.length = L.rules.length := by
  rfl

/-- Signed integer value of a Boolean label matching `Cslib.BitString.signVal`:
`false ↦ 1`, `true ↦ -1`. -/
def signInt (b : Bool) : ℤ :=
  if b then -1 else 1

@[simp]
theorem signInt_false : signInt false = 1 := by
  rfl

@[simp]
theorem signInt_true : signInt true = -1 := by
  rfl

@[simp]
theorem signInt_cast (b : Bool) : (signInt b : ℝ) = signVal b := by
  cases b <;> simp [signInt, signVal]

@[simp]
theorem abs_signInt (b : Bool) : |signInt b| = 1 := by
  cases b <;> simp [signInt]

/-- Evaluation of a modified decision list in `{-1, 0, 1}` (as an integer): returns `signInt b`
for the first satisfied rule `(ℓ, b)`, or `0` if no rule literal is satisfied. -/
def ModifiedDecisionList.evalInt {n : ℕ} (L : ModifiedDecisionList n) (x : BitString n) : ℤ :=
  match evalRules L.rules x with
  | none => 0
  | some b => signInt b

theorem ModifiedDecisionList.evalInt_of_evalRules_none {n : ℕ} {L : ModifiedDecisionList n}
    {x : BitString n} (h : evalRules L.rules x = none) : L.evalInt x = 0 := by
  simp [ModifiedDecisionList.evalInt, h]

theorem ModifiedDecisionList.evalInt_of_evalRules_some {n : ℕ} {L : ModifiedDecisionList n}
    {x : BitString n} {b : Bool} (h : evalRules L.rules x = some b) :
    L.evalInt x = signInt b := by
  simp [ModifiedDecisionList.evalInt, h]

/-- Real-valued evaluation of a modified decision list in `{-1, 0, 1}`. -/
def ModifiedDecisionList.evalReal {n : ℕ} (L : ModifiedDecisionList n) (x : BitString n) : ℝ :=
  (L.evalInt x : ℝ)

theorem ModifiedDecisionList.evalReal_eq_cast {n : ℕ} (L : ModifiedDecisionList n)
    (x : BitString n) : L.evalReal x = (L.evalInt x : ℝ) := by
  rfl

theorem ModifiedDecisionList.evalReal_of_evalRules_none {n : ℕ} {L : ModifiedDecisionList n}
    {x : BitString n} (h : evalRules L.rules x = none) : L.evalReal x = 0 := by
  simp [ModifiedDecisionList.evalReal, ModifiedDecisionList.evalInt, h]

theorem ModifiedDecisionList.evalReal_of_evalRules_some {n : ℕ} {L : ModifiedDecisionList n}
    {x : BitString n} {b : Bool} (h : evalRules L.rules x = some b) :
    L.evalReal x = signVal b := by
  simp [ModifiedDecisionList.evalReal, ModifiedDecisionList.evalInt, h]

theorem ModifiedDecisionList.abs_evalReal_eq_one {n : ℕ} {L : ModifiedDecisionList n}
    {x : BitString n} (hx : L.evalInt x ≠ 0) : |L.evalReal x| = 1 := by
  unfold ModifiedDecisionList.evalReal
  unfold ModifiedDecisionList.evalInt at hx ⊢
  cases h : evalRules L.rules x with
  | none => simp [h] at hx
  | some b => simp

theorem evalRules_eq_none_iff {n : ℕ} (rs : List (Rule n)) (x : BitString n) :
    evalRules rs x = none ↔ ∀ r ∈ rs, r.lit.eval x = false := by
  induction rs with
  | nil => simp [evalRules]
  | cons r rs ih =>
    simp only [evalRules, List.mem_cons, forall_eq_or_imp]
    cases hr : r.lit.eval x <;> simp [ih]

theorem evalRules_append {n : ℕ} (rs₁ rs₂ : List (Rule n)) (x : BitString n) :
    evalRules (rs₁ ++ rs₂) x = (evalRules rs₁ x).or (evalRules rs₂ x) := by
  induction rs₁ with
  | nil => simp [evalRules]
  | cons r rs ih =>
    simp only [List.cons_append, evalRules]
    cases r.lit.eval x <;> simp [ih]

theorem ModifiedDecisionList.evalInt_eq_zero_iff {n : ℕ} (L : ModifiedDecisionList n)
    (x : BitString n) :
    L.evalInt x = 0 ↔ ∀ r ∈ L.rules, r.lit.eval x = false := by
  unfold ModifiedDecisionList.evalInt
  cases h : evalRules L.rules x with
  | none =>
    simpa using (evalRules_eq_none_iff L.rules x).mp h
  | some b =>
    constructor
    · intro hb; cases b <;> simp [signInt] at hb
    · intro hall
      have := (evalRules_eq_none_iff L.rules x).mpr hall
      rw [this] at h
      cases h

theorem ModifiedDecisionList.abs_evalInt_le_one {n : ℕ} (L : ModifiedDecisionList n)
    (x : BitString n) : |L.evalInt x| ≤ 1 := by
  unfold ModifiedDecisionList.evalInt
  cases evalRules L.rules x with
  | none => simp
  | some b => simp

/-! ### Deduplication of Decision List Rules -/

/-- Remove rules whose literal has already appeared earlier in the list. -/
def dedupRulesAux {n : ℕ} (seen : List (Literal n)) : List (Rule n) → List (Rule n)
  | [] => []
  | r :: rs =>
    if r.lit ∈ seen then dedupRulesAux seen rs
    else r :: dedupRulesAux (r.lit :: seen) rs

/-- Deduplicate rules by keeping only the first occurrence of each literal. -/
def dedupRules {n : ℕ} (rs : List (Rule n)) : List (Rule n) :=
  dedupRulesAux [] rs

private theorem evalRules_dedupRulesAux {n : ℕ} (seen : List (Literal n)) (rs : List (Rule n))
    (x : BitString n) (hseen : ∀ ℓ ∈ seen, ℓ.eval x = false) :
    evalRules (dedupRulesAux seen rs) x = evalRules rs x := by
  induction rs generalizing seen with
  | nil => rfl
  | cons r rs ih =>
    simp only [dedupRulesAux]
    by_cases hmem : r.lit ∈ seen
    · simp only [hmem, ↓reduceIte, evalRules, hseen r.lit hmem, Bool.false_eq_true]
      exact ih seen hseen
    · simp only [hmem, ↓reduceIte, evalRules]
      cases hrx : r.lit.eval x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ih (r.lit :: seen) fun ℓ hℓ => ?_
        rcases List.mem_cons.mp hℓ with rfl | hℓ'
        · exact hrx
        · exact hseen ℓ hℓ'
      · simp

/-- Deduplicating rules preserves rule evaluation on every input. -/
theorem evalRules_dedupRules {n : ℕ} (rs : List (Rule n)) (x : BitString n) :
    evalRules (dedupRules rs) x = evalRules rs x :=
  evalRules_dedupRulesAux [] rs x (by simp)

private theorem dedupRulesAux_length_le {n : ℕ} (seen : List (Literal n)) (rs : List (Rule n)) :
    (dedupRulesAux seen rs).length ≤ rs.length := by
  induction rs generalizing seen with
  | nil => simp [dedupRulesAux]
  | cons r rs ih =>
    unfold dedupRulesAux
    split_ifs
    · exact (ih seen).trans (Nat.le_succ _)
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (ih (r.lit :: seen))

/-- Deduplication never increases the length of a rule list. -/
theorem dedupRules_length_le {n : ℕ} (rs : List (Rule n)) :
    (dedupRules rs).length ≤ rs.length :=
  dedupRulesAux_length_le [] rs

private theorem dedupRulesAux_nodup {n : ℕ} (seen : List (Literal n)) (rs : List (Rule n)) :
    ((dedupRulesAux seen rs).map Rule.lit).Nodup ∧
      ∀ ℓ ∈ (dedupRulesAux seen rs).map Rule.lit, ℓ ∉ seen := by
  induction rs generalizing seen with
  | nil => simp [dedupRulesAux]
  | cons r rs ih =>
    unfold dedupRulesAux
    split_ifs with hmem
    · exact ih seen
    · obtain ⟨hnodup, hnotmem⟩ := ih (r.lit :: seen)
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.nodup_cons]
        exact ⟨fun h => hnotmem r.lit h (List.mem_cons_self), hnodup⟩
      · intro ℓ hℓ
        simp only [List.map_cons, List.mem_cons] at hℓ
        rcases hℓ with rfl | hℓ'
        · exact hmem
        · exact fun hs => hnotmem ℓ hℓ' (List.mem_cons_of_mem _ hs)

/-- Deduplicated rules have pairwise distinct literals. -/
theorem dedupRules_nodup_lit {n : ℕ} (rs : List (Rule n)) :
    ((dedupRules rs).map Rule.lit).Nodup :=
  (dedupRulesAux_nodup [] rs).1

/-- A deduplicated rule list on `n` variables has length at most `2 * n`. -/
theorem dedupRules_length_le_two_mul {n : ℕ} (rs : List (Rule n)) :
    (dedupRules rs).length ≤ 2 * n := by
  have hnd := dedupRules_nodup_lit rs
  have hle : ((dedupRules rs).map Rule.lit).length ≤ Fintype.card (Literal n) :=
    hnd.length_le_card
  simpa [List.length_map, card_literal] using hle

/-- Deduplicated modified decision list with identical semantics and length at most
`min L.length (2 * n)`. -/
def ModifiedDecisionList.dedup {n : ℕ} (L : ModifiedDecisionList n) : ModifiedDecisionList n :=
  ⟨dedupRules L.rules⟩

theorem ModifiedDecisionList.evalInt_dedup {n : ℕ} (L : ModifiedDecisionList n)
    (x : BitString n) : L.dedup.evalInt x = L.evalInt x := by
  simp [ModifiedDecisionList.dedup, ModifiedDecisionList.evalInt, evalRules_dedupRules]

theorem ModifiedDecisionList.evalReal_dedup {n : ℕ} (L : ModifiedDecisionList n)
    (x : BitString n) : L.dedup.evalReal x = L.evalReal x := by
  simp [ModifiedDecisionList.evalReal, L.evalInt_dedup]

theorem ModifiedDecisionList.length_dedup_le {n : ℕ} (L : ModifiedDecisionList n) :
    L.dedup.length ≤ L.length :=
  dedupRules_length_le L.rules

theorem ModifiedDecisionList.length_dedup_le_two_mul {n : ℕ} (L : ModifiedDecisionList n) :
    L.dedup.length ≤ 2 * n :=
  dedupRules_length_le_two_mul L.rules

theorem ModifiedDecisionList.nodup_dedup {n : ℕ} (L : ModifiedDecisionList n) :
    (L.dedup.rules.map Rule.lit).Nodup :=
  dedupRules_nodup_lit L.rules

/-! ### The $\mathrm{ODD\text{-}MAX\text{-}BIT}_n$ Function -/

/-- The $\mathrm{ODD\text{-}MAX\text{-}BIT}_n$ Boolean function (Section 3, lines 211–213):
on `x ∈ {0, 1}^n`, its sign `signVal (oddMaxBit n x)` equals `(-1)^i` where `i ∈ {1, ..., n}` is
the 1-based position of the rightmost `1` in `x`, and equals `1` if `x = 0^n`.
In `Bool` (with `signVal false = 1` and `signVal true = -1`), this is `true` iff the largest index
`j : Fin n` with `x j = true` has even 0-based index `j.1` (odd 1-based position `j.1 + 1`). -/
def oddMaxBit (n : ℕ) : BooleanFunction n := fun x =>
  let ones := Finset.univ.filter fun j : Fin n => x j = true
  if h : ones.Nonempty then decide (Even (ones.max' h).1) else false

theorem oddMaxBit_all_false (n : ℕ) :
    oddMaxBit n (fun _ => false) = false := by
  simp [oddMaxBit]

theorem signVal_oddMaxBit_all_false (n : ℕ) :
    signVal (oddMaxBit n (fun _ => false)) = 1 := by
  simp [oddMaxBit_all_false]

/-- If `j` is the largest index where `x j = true`, then `signVal (oddMaxBit n x) = (-1)^(j.1+1)`.
-/
theorem signVal_oddMaxBit_eq_of_rightmost {n : ℕ} {x : BitString n} {j : Fin n}
    (hj : x j = true) (hmax : ∀ i : Fin n, x i = true → i ≤ j) :
    signVal (oddMaxBit n x) = (-1 : ℝ) ^ (j.1 + 1) := by
  have hne : (Finset.univ.filter fun i : Fin n => x i = true).Nonempty :=
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  have hmax_eq : (Finset.univ.filter fun i : Fin n => x i = true).max' hne = j := by
    refine le_antisymm ?_ ?_
    · refine Finset.max'_le _ _ _ fun i hi => hmax i (Finset.mem_filter.mp hi).2
    · exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  unfold oddMaxBit
  simp only [hne, ↓reduceDIte, hmax_eq]
  by_cases he : Even j.1
  · simp only [he, decide_true, signVal_true]
    rw [pow_succ, he.neg_one_pow]
    ring
  · simp only [he, decide_false, signVal_false]
    have ho : Odd j.1 := Nat.not_even_iff_odd.mp he
    rw [pow_succ, ho.neg_one_pow]
    ring

/-- The explicit decision list of length `n` computing `oddMaxBit n` by checking variables in
reverse order `x_{n-1}, ..., x_0`. -/
def oddMaxBitDecisionList (n : ℕ) : DecisionList n where
  rules := (List.finRange n).reverse.map fun j =>
    ⟨⟨j, false⟩, decide (Even j.1)⟩
  defaultOut := false

theorem oddMaxBitDecisionList_length (n : ℕ) :
    (oddMaxBitDecisionList n).length = n := by
  simp [oddMaxBitDecisionList, DecisionList.length]

private theorem evalRules_map_lit_false {n : ℕ} (l : List (Fin n)) (x : BitString n) :
    evalRules (l.map fun j => ⟨⟨j, false⟩, decide (Even j.1)⟩) x =
      (l.find? fun j => x j).map fun j => decide (Even j.1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, evalRules_cons, Literal.eval_mk_false, List.find?_cons]
    cases x a <;> simp [ih]

/-- `oddMaxBitDecisionList n` computes `oddMaxBit n` on every input `x ∈ {0, 1}^n`. -/
theorem oddMaxBitDecisionList_eval (n : ℕ) (x : BitString n) :
    (oddMaxBitDecisionList n).eval x = oddMaxBit n x := by
  unfold DecisionList.eval oddMaxBitDecisionList
  rw [evalRules_map_lit_false]
  set ones := Finset.univ.filter fun j : Fin n => x j = true
  by_cases hne : ones.Nonempty
  · have hfind : ((List.finRange n).reverse.find? fun j => x j) = some (ones.max' hne) := by
      have hmem : ones.max' hne ∈ (List.finRange n).reverse := by
        simp [List.mem_finRange]
      have hpred : x (ones.max' hne) = true := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
      rw [List.find?_eq_some_iff_append]
      obtain ⟨l₁, l₂, hrev⟩ := List.append_of_mem hmem
      refine ⟨hpred, l₁, l₂, hrev, fun b hb => ?_⟩
      by_contra hxb
      have hxb' : x b = true := by cases h' : x b <;> simp_all
      have hle : b ≤ ones.max' hne :=
        Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hxb'⟩)
      have hgt : ones.max' hne < b := by
        have hpair : (List.finRange n).reverse.Pairwise (· > ·) := by
          rw [List.pairwise_reverse]
          exact List.pairwise_lt_finRange n
        rw [hrev] at hpair
        exact (List.pairwise_append.mp hpair).2.2 b hb (ones.max' hne) List.mem_cons_self
      exact not_lt_of_ge hle hgt
    rw [hfind]
    simp [oddMaxBit, ones, hne]
  · have hnone : ((List.finRange n).reverse.find? fun j => x j) = none := by
      rw [List.find?_eq_none]
      intro j _
      by_contra hj
      have hj' : x j = true := by cases h' : x j <;> simp_all
      exact hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj'⟩⟩
    rw [hnone]
    simp [oddMaxBit, ones, hne]

end Papers.arxiv_2207_09371
