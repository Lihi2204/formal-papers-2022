module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Dai, Lek-Heng Lim, "Rank-constrained
   Hyperbolic Programming", arXiv:2207.11299, https://arxiv.org/abs/2207.11299. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Constructions

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Hyperbolic Programming Foundations, Cones, Rank, and Canonical Models

This module formalizes the foundational definitions and structural theorems of hyperbolic
programming and rank-constrained hyperbolic programming from Section 4 of Zhen Dai and
Lek-Heng Lim, *Rank-constrained Hyperbolic Programming* (`arXiv:2207.11299`), under standard
Lean axioms.

## Main declarations

- **Hyperbolic polynomials, characteristic polynomials, and eigenvalues**:
  `hpCharPoly`, `eval_hpCharPoly`, `hpRankPoly`, `eval_hpRankPoly`, `IsHyperbolicInDir`,
  `IsHyperbolic`, `IsHyperbolicInDir.mul`, `IsHyperbolicInDir.finsetProd`, `hpEigenvalues`,
  `card_hpEigenvalues_eq_of_isHyperbolicInDir`, `mem_hpEigenvalues_iff`,
  `hpCharPoly_add_smul`, `hpEigenvalues_add_smul`, `hpEigenvalues_self`.
- **Hyperbolic cones, closure theorem, programs, and rank**:
  `hpMinEigenvalue`, `hyperbolicConeOpen`, `hyperbolicConeClosed`,
  `mem_hyperbolicConeOpen_iff_pos_hpMinEigenvalue`,
  `mem_hyperbolicConeClosed_iff_nonneg_hpMinEigenvalue`,
  `isClosed_hyperbolicConeClosed`, `closure_hyperbolicConeOpen_eq_closed`,
  `hpRank`, `hpRank_eq_countP_eigenvalues_ne_zero`,
  `IsHPFeasible`, `IsHPOptimal`, `IsRankHPFeasible`, `IsRankHPOptimal`.
- **Canonical special cases (LP, SDP, and homogeneous Lorentz product)**:
  `coordProdPoly`, `isHyperbolicInDir_coordProdPoly`,
  `mem_hyperbolicConeClosed_coordProdPoly_iff`, `hpRank_coordProdPoly`,
  `SymmUpperIdx`, `card_symmUpperIdx`, `symmMatrixSubmodule`, `symmCoordsEquiv`,
  `symmDetPoly`, `symmIdCoords`, `isHyperbolicInDir_symmDetPoly`,
  `mem_hyperbolicConeClosed_symmDetPoly_iff`, `hpRank_symmDetPoly_eq_rank`,
  `inhomogeneous_socp_poly_counterexample`,
  `lorentzProdPoly`, `lorentzDir`, `isHyperbolicInDir_lorentzProdPoly`,
  `mem_hyperbolicConeClosed_lorentzProdPoly_iff`, `hpRank_lorentzProdPoly`.

## Source correspondence

- `main.tex`, Section 4 preamble (lines 1050–1093):
  hyperbolic polynomials, characteristic polynomials, eigenvalues, hyperbolic cones
  $\Lambda_{++}$ and $\Lambda_+ = \mathrm{cl}(\Lambda_{++})$, hyperbolic programs, rank
  equivalence $\mathrm{rank}(x) = \deg p(e + t x)$, and the LP and SDP
  specializations.
- `main.tex`, Subsection 4.1.1 preamble (lines 1098–1163):
  second-order cone hyperbolic polynomial construction (`\eqref{eq:2}`), positive-root cone
  characterization, and closed-form Lorentz rank formula $\mathrm{rank}(z) = 2k - s(x) - e(x)$.

## Formalization notes

- In Subsection 4.1.1 (lines 1106–1113), writing $q_{i,j}(x) = a_{i,j}^\top x + b_{i,j}$ directly
  with inhomogeneous shifts $b_{i,j} \neq 0$ makes $p_i(x, y) = y_i^2 - \sum_j q_{i,j}(x)^2$
  inhomogeneous (and can satisfy $p_i(e) = 0$, e.g. $p_1(x, y) = y^2 - 1$ at $e = (0, 1)$,
  witnessed by `inhomogeneous_socp_poly_counterexample`). Modeling the polynomial on the genuine
  homogeneous Lorentz block variables $(u_i, y_i)$ (`lorentzProdPoly`) makes $p$ homogeneous of
  degree $2k$ with $p(e) = 1 \neq 0$, while substituting the affine map $u_i = A_i x + b_i$,
  $y_i = c_i^\top x + d_i$ via linear constraints recovers the exact SOCP problem and rank formula
  of the paper.
-/

@[expose] public section

open Filter Matrix Polynomial Set Topology
open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2207_11299

/-! ### 1. Homogeneous Line Restrictions, Characteristic Polynomials, and Eigenvalues -/

private lemma eq_of_forall_eval_eq (P Q : ℝ[X]) (h : ∀ t : ℝ, P.eval t = Q.eval t) : P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hinf : (Set.univ : Set ℝ) ⊆ ((P - Q).roots.toFinset : Set ℝ) := fun t _ ↦ by
    simp [Polynomial.mem_roots hsub, Polynomial.IsRoot, h t]
  exact Set.infinite_univ ((Finset.finite_toSet _).subset hinf)

private lemma eq_of_forall_ne_zero_eval_eq (P Q : ℝ[X])
    (h : ∀ t : ℝ, t ≠ 0 → P.eval t = Q.eval t) : P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hinf : (Set.univ \ ({0} : Set ℝ)).Infinite :=
    Set.Infinite.sdiff Set.infinite_univ (Set.finite_singleton 0)
  have hsub_set : Set.univ \ ({0} : Set ℝ) ⊆ ((P - Q).roots.toFinset : Set ℝ) := fun t ht ↦ by
    have ht0 : t ≠ 0 := by simpa using ht.2
    simp [Polynomial.mem_roots hsub, Polynomial.IsRoot, h t ht0]
  exact hinf ((Finset.finite_toSet _).subset hsub_set)

/-- Univariate line restriction `t ↦ p(a + t b)` of a multivariate polynomial `p`. -/
noncomputable def mvLinePoly {ι : Type*} (p : MvPolynomial ι ℝ) (a b : ι → ℝ) : ℝ[X] :=
  MvPolynomial.aeval (fun i ↦ Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) p

private lemma eval_mvLinePoly {ι : Type*} (p : MvPolynomial ι ℝ) (a b : ι → ℝ) (t : ℝ) :
    (mvLinePoly p a b).eval t = MvPolynomial.eval (a + t • b) p := by
  rw [mvLinePoly]
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp, smul_eq_mul, mul_comm (b i) t]

/-- Scaling homogeneity `p(t • x) = t ^ d * p(x)` for a degree-`d` homogeneous polynomial. -/
theorem eval_smul_of_isHomogeneous {ι : Type*} {p : MvPolynomial ι ℝ} {d : ℕ}
    (hp : p.IsHomogeneous d) (t : ℝ) (x : ι → ℝ) :
    MvPolynomial.eval (t • x) p = t ^ d * MvPolynomial.eval x p := by
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ ihp ihq => simp only [map_add, ihp, ihq, mul_add]
  | monomial m r hm =>
    have hdeg : (∑ i ∈ m.support, m i) = d := by
      simpa [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul] using hm
    simp only [MvPolynomial.eval_monomial, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
    ring

private lemma natDegree_linear_pow_le (a b : ℝ) (k : ℕ) :
    ((Polynomial.C a + Polynomial.C b * Polynomial.X) ^ k).natDegree ≤ k := by
  refine Polynomial.natDegree_pow_le.trans ?_
  have hlin : (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  simpa using Nat.mul_le_mul_left k hlin

private lemma coeff_top_linear_pow (a b : ℝ) (k : ℕ) :
    ((Polynomial.C a + Polynomial.C b * Polynomial.X) ^ k).coeff k = b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    set L := Polynomial.C a + Polynomial.C b * Polynomial.X
    have hR : (L ^ k).natDegree ≤ k := natDegree_linear_pow_le a b k
    have hL : L.natDegree ≤ 1 := by simpa [L] using natDegree_linear_pow_le a b 1
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_eq_single k]
    · have hL1 : L.coeff 1 = b := by simp [L]
      rw [show k + 1 - k = 1 by omega, ih, hL1]
    · intro j hj hjk
      have hj_le : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hL (by omega)), mul_zero]
      · exact absurd rfl hjk
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hR hgt), zero_mul]
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem

private lemma natDegree_prod_linear_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (m : ι → ℕ) :
    (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) ^ m i).natDegree ≤
      ∑ i ∈ s, m i :=
  (Polynomial.natDegree_prod_le s _).trans
    (Finset.sum_le_sum fun i _ ↦ natDegree_linear_pow_le (a i) (b i) (m i))

private lemma coeff_top_prod_linear {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (m : ι → ℕ) :
    (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) ^ m i).coeff
      (∑ i ∈ s, m i) = ∏ i ∈ s, b i ^ m i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rw [Finset.prod_insert his, Finset.sum_insert his, Finset.prod_insert his]
    have hP := natDegree_linear_pow_le (a i) (b i) (m i)
    have hQ := natDegree_prod_linear_le s a b m
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_eq_single (m i)]
    · rw [Nat.add_sub_cancel_left, coeff_top_linear_pow, ih]
    · intro j hj hne
      have hj_le : j ≤ m i + ∑ x ∈ s, m x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rcases lt_trichotomy j (m i) with hlt | rfl | hgt
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ (by omega)), mul_zero]
      · exact absurd rfl hne
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hgt), zero_mul]
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem

private lemma natDegree_mvLinePoly_le_and_coeff {ι : Type*} {p : MvPolynomial ι ℝ} {d : ℕ}
    (hp : p.IsHomogeneous d) (a b : ι → ℝ) :
    (mvLinePoly p a b).natDegree ≤ d ∧ (mvLinePoly p a b).coeff d = MvPolynomial.eval b p := by
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp [mvLinePoly]
  | add p q _ _ ihp ihq =>
    simp only [mvLinePoly, map_add] at ihp ihq ⊢
    exact ⟨(Polynomial.natDegree_add_le _ _).trans (max_le ihp.1 ihq.1),
      by rw [Polynomial.coeff_add, ihp.2, ihq.2]⟩
  | monomial m r hm =>
    have hdeg : (∑ i ∈ m.support, m i) = d := by
      simpa [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul] using hm
    have haeval : mvLinePoly (MvPolynomial.monomial m r) a b =
        Polynomial.C r * ∏ i ∈ m.support,
          (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) ^ m i := by
      simp [mvLinePoly, MvPolynomial.aeval_monomial, Finsupp.prod, Polynomial.algebraMap_eq]
    rw [haeval]
    refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans ?_, ?_⟩
    · simpa [hdeg] using natDegree_prod_linear_le m.support a b m
    · rw [Polynomial.coeff_C_mul, ← hdeg, coeff_top_prod_linear]
      simp [MvPolynomial.eval_monomial, Finsupp.prod]

/-- Continuity of multivariate polynomial evaluation on `ι → ℝ` for the product topology. -/
theorem continuous_eval_mvPolynomial {ι : Type*} (p : MvPolynomial ι ℝ) :
    Continuous (fun x : ι → ℝ ↦ MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa only [MvPolynomial.eval_C] using continuous_const
  | add p q hp hq =>
    have hfun : (fun x : ι → ℝ ↦ MvPolynomial.eval x (p + q)) =
        fun x ↦ MvPolynomial.eval x p + MvPolynomial.eval x q :=
      funext fun x ↦ map_add (MvPolynomial.eval x) p q
    exact hfun ▸ hp.add hq
  | mul_X p i hp =>
    have hfun : (fun x : ι → ℝ ↦ MvPolynomial.eval x (p * MvPolynomial.X i)) =
        fun x ↦ MvPolynomial.eval x p * x i :=
      funext fun x ↦ by simp [map_mul, MvPolynomial.eval_X]
    exact hfun ▸ hp.mul (continuous_apply i)

private lemma continuous_coeff_mvLinePoly {ι : Type*} (p : MvPolynomial ι ℝ) (e : ι → ℝ) (k : ℕ) :
    Continuous (fun x : ι → ℝ ↦ (mvLinePoly p x e).coeff k) := by
  have hall : ∀ m : ℕ, Continuous (fun x : ι → ℝ ↦ (mvLinePoly p x e).coeff m) := by
    induction p using MvPolynomial.induction_on with
    | C r =>
      intro m
      have hfun : (fun x : ι → ℝ ↦ (mvLinePoly (MvPolynomial.C r) x e).coeff m) =
          fun _ ↦ (Polynomial.C r : ℝ[X]).coeff m := funext fun _ ↦ by simp [mvLinePoly]
      exact hfun ▸ continuous_const
    | add p q ihp ihq =>
      intro m
      have hfun : (fun x : ι → ℝ ↦ (mvLinePoly (p + q) x e).coeff m) =
          fun x ↦ (mvLinePoly p x e).coeff m + (mvLinePoly q x e).coeff m :=
        funext fun _ ↦ by simp [mvLinePoly, map_add]
      exact hfun ▸ (ihp m).add (ihq m)
    | mul_X p i ihp =>
      intro m
      cases m with
      | zero =>
        have hfun : (fun x : ι → ℝ ↦ (mvLinePoly (p * MvPolynomial.X i) x e).coeff 0) =
            fun x ↦ (mvLinePoly p x e).coeff 0 * x i :=
          funext fun _ ↦ by simp [mvLinePoly, map_mul, mul_add]
        exact hfun ▸ (ihp 0).mul (continuous_apply i)
      | succ m =>
        have hfun : (fun x : ι → ℝ ↦ (mvLinePoly (p * MvPolynomial.X i) x e).coeff (m + 1)) =
            fun x ↦ (mvLinePoly p x e).coeff (m + 1) * x i +
              (mvLinePoly p x e).coeff m * e i := funext fun _ ↦ by
          simp only [mvLinePoly, map_mul, MvPolynomial.aeval_X]
          rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, ← mul_assoc,
            Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
        exact hfun ▸ ((ihp (m + 1)).mul (continuous_apply i)).add ((ihp m).mul continuous_const)
  exact hall k

/-- Characteristic polynomial $\lambda \mapsto p(x - \lambda e)$ of `x` with respect to `p` in
direction `e`. -/
noncomputable def hpCharPoly {ι : Type*} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) : ℝ[X] :=
  MvPolynomial.aeval (fun i ↦ Polynomial.C (x i) - Polynomial.C (e i) * Polynomial.X) p

/-- Definitional unfolding of `hpCharPoly`. -/
theorem hpCharPoly_def {ι : Type*} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) :
    hpCharPoly p e x =
      MvPolynomial.aeval (fun i ↦ Polynomial.C (x i) - Polynomial.C (e i) * Polynomial.X) p := rfl

private lemma hpCharPoly_eq_mvLinePoly {ι : Type*} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) :
    hpCharPoly p e x = mvLinePoly p x (-e) := by
  simp [hpCharPoly, mvLinePoly, sub_eq_add_neg, neg_mul]

/-- Evaluating `hpCharPoly p e x` at `lam` equals `MvPolynomial.eval (x - lam • e) p`. -/
@[simp, grind =]
theorem eval_hpCharPoly {ι : Type*} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) (lam : ℝ) :
    (hpCharPoly p e x).eval lam = MvPolynomial.eval (x - lam • e) p := by
  rw [hpCharPoly_eq_mvLinePoly, eval_mvLinePoly]; simp [sub_eq_add_neg]

/-- Multiplicativity of `hpCharPoly` in the polynomial argument. -/
@[simp, grind =]
theorem hpCharPoly_mul {ι : Type*} (p₁ p₂ : MvPolynomial ι ℝ) (e x : ι → ℝ) :
    hpCharPoly (p₁ * p₂) e x = hpCharPoly p₁ e x * hpCharPoly p₂ e x := map_mul _ p₁ p₂

/-- Finite-product compatibility of `hpCharPoly`. -/
theorem hpCharPoly_finsetProd {ι κ : Type*} (s : Finset κ) (f : κ → MvPolynomial ι ℝ)
    (e x : ι → ℝ) :
    hpCharPoly (∏ k ∈ s, f k) e x = ∏ k ∈ s, hpCharPoly (f k) e x := map_prod _ f s

/-- Rank-line polynomial $t \mapsto p(e + t x)$ used to define the hyperbolic rank of `x`. -/
noncomputable def hpRankPoly {ι : Type*} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) : ℝ[X] :=
  MvPolynomial.aeval (fun i ↦ Polynomial.C (e i) + Polynomial.C (x i) * Polynomial.X) p

/-- Definitional unfolding of `hpRankPoly`. -/
theorem hpRankPoly_def {ι : Type*} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) :
    hpRankPoly p e x =
      MvPolynomial.aeval (fun i ↦ Polynomial.C (e i) + Polynomial.C (x i) * Polynomial.X) p := rfl

/-- Evaluating `hpRankPoly p e x` at `t` equals `MvPolynomial.eval (e + t • x) p`. -/
@[simp, grind =]
theorem eval_hpRankPoly {ι : Type*} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) (t : ℝ) :
    (hpRankPoly p e x).eval t = MvPolynomial.eval (e + t • x) p := eval_mvLinePoly p e x t

/-- Multiplicativity of `hpRankPoly` in the polynomial argument. -/
@[simp, grind =]
theorem hpRankPoly_mul {ι : Type*} (p₁ p₂ : MvPolynomial ι ℝ) (e x : ι → ℝ) :
    hpRankPoly (p₁ * p₂) e x = hpRankPoly p₁ e x * hpRankPoly p₂ e x := map_mul _ p₁ p₂

/-- Finite-product compatibility of `hpRankPoly`. -/
theorem hpRankPoly_finsetProd {ι κ : Type*} (s : Finset κ) (f : κ → MvPolynomial ι ℝ)
    (e x : ι → ℝ) :
    hpRankPoly (∏ k ∈ s, f k) e x = ∏ k ∈ s, hpRankPoly (f k) e x := map_prod _ f s

/-- Degree upper bound `(hpCharPoly p e x).natDegree ≤ d` for degree-`d` homogeneous `p`. -/
theorem natDegree_hpCharPoly_le {ι : Type*} {p : MvPolynomial ι ℝ} {d : ℕ}
    (hp : p.IsHomogeneous d) (e x : ι → ℝ) :
    (hpCharPoly p e x).natDegree ≤ d :=
  hpCharPoly_eq_mvLinePoly p e x ▸ (natDegree_mvLinePoly_le_and_coeff hp x (-e)).1

/-- Top-degree coefficient `(hpCharPoly p e x).coeff d = (-1) ^ d * MvPolynomial.eval e p` for
degree-`d` homogeneous `p`. -/
theorem coeff_hpCharPoly_self {ι : Type*} {p : MvPolynomial ι ℝ} {d : ℕ}
    (hp : p.IsHomogeneous d) (e x : ι → ℝ) :
    (hpCharPoly p e x).coeff d = (-1) ^ d * MvPolynomial.eval e p := by
  rw [hpCharPoly_eq_mvLinePoly, (natDegree_mvLinePoly_le_and_coeff hp x (-e)).2]
  have hneg : (-e : ι → ℝ) = (-1 : ℝ) • e := funext fun _ ↦ by simp
  rw [hneg, eval_smul_of_isHomogeneous hp (-1) e]

/-- Nonvanishing of `hpCharPoly p e x` when `p` is homogeneous of degree `d` and `p(e) ≠ 0`. -/
theorem hpCharPoly_ne_zero {ι : Type*} {p : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hp : p.IsHomogeneous d) (he : MvPolynomial.eval e p ≠ 0) (x : ι → ℝ) :
    hpCharPoly p e x ≠ 0 := fun h0 ↦ by
  have hcoeff := coeff_hpCharPoly_self hp e x
  rw [h0, Polynomial.coeff_zero] at hcoeff
  exact mul_ne_zero (pow_ne_zero d (by norm_num)) he hcoeff.symm

/-- Exact degree `(hpCharPoly p e x).natDegree = d` for homogeneous `p` with `p(e) ≠ 0`. -/
theorem natDegree_hpCharPoly_eq {ι : Type*} {p : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hp : p.IsHomogeneous d) (he : MvPolynomial.eval e p ≠ 0) (x : ι → ℝ) :
    (hpCharPoly p e x).natDegree = d :=
  le_antisymm (natDegree_hpCharPoly_le hp e x) (Polynomial.le_natDegree_of_ne_zero <| by
    rw [coeff_hpCharPoly_self hp e x]; exact mul_ne_zero (pow_ne_zero d (by norm_num)) he)

/-- Leading coefficient `(hpCharPoly p e x).leadingCoeff = (-1) ^ d * MvPolynomial.eval e p` for
homogeneous `p` with `p(e) ≠ 0`. -/
theorem leadingCoeff_hpCharPoly {ι : Type*} {p : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hp : p.IsHomogeneous d) (he : MvPolynomial.eval e p ≠ 0) (x : ι → ℝ) :
    (hpCharPoly p e x).leadingCoeff = (-1) ^ d * MvPolynomial.eval e p := by
  rw [Polynomial.leadingCoeff, natDegree_hpCharPoly_eq hp he x, coeff_hpCharPoly_self hp e x]

/-- Degree upper bound `(hpRankPoly p e x).natDegree ≤ d` for degree-`d` homogeneous `p`. -/
theorem natDegree_hpRankPoly_le {ι : Type*} {p : MvPolynomial ι ℝ} {d : ℕ}
    (hp : p.IsHomogeneous d) (e x : ι → ℝ) :
    (hpRankPoly p e x).natDegree ≤ d := (natDegree_mvLinePoly_le_and_coeff hp e x).1

/-- Constant coefficient `(hpRankPoly p e x).coeff 0 = MvPolynomial.eval e p`. -/
@[simp, grind =]
theorem coeff_hpRankPoly_zero {ι : Type*} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) :
    (hpRankPoly p e x).coeff 0 = MvPolynomial.eval e p := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_hpRankPoly, zero_smul, add_zero]

/-- Nonvanishing of `hpRankPoly p e x` whenever `p(e) ≠ 0`. -/
theorem hpRankPoly_ne_zero {ι : Type*} {p : MvPolynomial ι ℝ} {e : ι → ℝ}
    (he : MvPolynomial.eval e p ≠ 0) (x : ι → ℝ) :
    hpRankPoly p e x ≠ 0 := fun h0 ↦ he (by simpa [h0] using (coeff_hpRankPoly_zero p e x).symm)

/-- A multivariate polynomial `p` is hyperbolic of degree `d` in direction `e` if `p` is
homogeneous of degree `d`, `p(e) ≠ 0`, and for every `x`, `t ↦ p(x - t e)` splits over `ℝ`. -/
def IsHyperbolicInDir {ι : Type*} (p : MvPolynomial ι ℝ) (d : ℕ) (e : ι → ℝ) : Prop :=
  p.IsHomogeneous d ∧ MvPolynomial.eval e p ≠ 0 ∧ ∀ x : ι → ℝ, (hpCharPoly p e x).Splits

/-- Definitional unfolding of `IsHyperbolicInDir`. -/
theorem isHyperbolicInDir_def {ι : Type*} (p : MvPolynomial ι ℝ) (d : ℕ) (e : ι → ℝ) :
    IsHyperbolicInDir p d e =
      (p.IsHomogeneous d ∧ MvPolynomial.eval e p ≠ 0 ∧
        ∀ x : ι → ℝ, (hpCharPoly p e x).Splits) := rfl

/-- Characterization of `IsHyperbolicInDir`. -/
@[simp, grind =]
theorem isHyperbolicInDir_iff {ι : Type*} (p : MvPolynomial ι ℝ) (d : ℕ) (e : ι → ℝ) :
    IsHyperbolicInDir p d e ↔
      p.IsHomogeneous d ∧ MvPolynomial.eval e p ≠ 0 ∧
        ∀ x : ι → ℝ, (hpCharPoly p e x).Splits := Iff.rfl

/-- A multivariate polynomial `p` is hyperbolic of degree `d` if it is hyperbolic in some
direction `e`. -/
def IsHyperbolic {ι : Type*} (p : MvPolynomial ι ℝ) (d : ℕ) : Prop :=
  ∃ e : ι → ℝ, IsHyperbolicInDir p d e

/-- Definitional unfolding of `IsHyperbolic`. -/
theorem isHyperbolic_def {ι : Type*} (p : MvPolynomial ι ℝ) (d : ℕ) :
    IsHyperbolic p d = (∃ e : ι → ℝ, IsHyperbolicInDir p d e) := rfl

/-- Characterization of `IsHyperbolic`. -/
@[simp, grind =]
theorem isHyperbolic_iff {ι : Type*} (p : MvPolynomial ι ℝ) (d : ℕ) :
    IsHyperbolic p d ↔ ∃ e : ι → ℝ, IsHyperbolicInDir p d e := Iff.rfl

/-- Product closure of hyperbolicity in a common direction `e`. -/
theorem IsHyperbolicInDir.mul {ι : Type*} {p₁ p₂ : MvPolynomial ι ℝ} {d₁ d₂ : ℕ} {e : ι → ℝ}
    (h₁ : IsHyperbolicInDir p₁ d₁ e) (h₂ : IsHyperbolicInDir p₂ d₂ e) :
    IsHyperbolicInDir (p₁ * p₂) (d₁ + d₂) e :=
  ⟨h₁.1.mul h₂.1, by rw [map_mul]; exact mul_ne_zero h₁.2.1 h₂.2.1,
    fun x ↦ hpCharPoly_mul p₁ p₂ e x ▸ (h₁.2.2 x).mul (h₂.2.2 x)⟩

/-- Finite-product closure of hyperbolicity in a common direction `e`. -/
theorem IsHyperbolicInDir.finsetProd {ι κ : Type*} (s : Finset κ) (f : κ → MvPolynomial ι ℝ)
    (d : κ → ℕ) (e : ι → ℝ) (hf : ∀ k ∈ s, IsHyperbolicInDir (f k) (d k) e) :
    IsHyperbolicInDir (∏ k ∈ s, f k) (∑ k ∈ s, d k) e := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨MvPolynomial.isHomogeneous_one ι ℝ, by simp,
      fun _ ↦ by simp [hpCharPoly, Polynomial.Splits.one]⟩
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- Multiset of eigenvalues of `x` with respect to `p` in direction `e`, defined as the real roots
(with multiplicity) of `hpCharPoly p e x`. -/
noncomputable def hpEigenvalues {ι : Type*} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) : Multiset ℝ :=
  (hpCharPoly p e x).roots

/-- Definitional unfolding of `hpEigenvalues`. -/
theorem hpEigenvalues_def {ι : Type*} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) :
    hpEigenvalues p e x = (hpCharPoly p e x).roots := rfl

/-- Under `IsHyperbolicInDir p d e`, every `x` has `d` real eigenvalues (counted with
multiplicity). -/
theorem card_hpEigenvalues_eq_of_isHyperbolicInDir {ι : Type*} {p : MvPolynomial ι ℝ} {d : ℕ}
    {e : ι → ℝ} (h : IsHyperbolicInDir p d e) (x : ι → ℝ) :
    (hpEigenvalues p e x).card = d := by
  rw [hpEigenvalues, ← (h.2.2 x).natDegree_eq_card_roots, natDegree_hpCharPoly_eq h.1 h.2.1 x]

/-- Membership in `hpEigenvalues p e x` is equivalent to `p(x - r • e) = 0` under
`IsHyperbolicInDir p d e`. -/
theorem mem_hpEigenvalues_iff {ι : Type*} {p : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (h : IsHyperbolicInDir p d e) (x : ι → ℝ) (r : ℝ) :
    r ∈ hpEigenvalues p e x ↔ MvPolynomial.eval (x - r • e) p = 0 := by
  rw [hpEigenvalues, Polynomial.mem_roots (hpCharPoly_ne_zero h.1 h.2.1 x), Polynomial.IsRoot,
    eval_hpCharPoly]

/-- Eigenvalues of a product of hyperbolic polynomials add as multisets. -/
theorem hpEigenvalues_mul {ι : Type*} {p₁ p₂ : MvPolynomial ι ℝ} {d₁ d₂ : ℕ} {e : ι → ℝ}
    (h₁ : IsHyperbolicInDir p₁ d₁ e) (h₂ : IsHyperbolicInDir p₂ d₂ e) (x : ι → ℝ) :
    hpEigenvalues (p₁ * p₂) e x = hpEigenvalues p₁ e x + hpEigenvalues p₂ e x := by
  rw [hpEigenvalues, hpCharPoly_mul, Polynomial.roots_mul
    (mul_ne_zero (hpCharPoly_ne_zero h₁.1 h₁.2.1 x) (hpCharPoly_ne_zero h₂.1 h₂.2.1 x))]
  rfl

/-- Eigenvalues of a finite product of hyperbolic polynomials equal the multiset bind of the factor
eigenvalues. -/
theorem hpEigenvalues_finsetProd {ι κ : Type*} (s : Finset κ) (f : κ → MvPolynomial ι ℝ)
    (d : κ → ℕ) {e : ι → ℝ} (hf : ∀ k ∈ s, IsHyperbolicInDir (f k) (d k) e) (x : ι → ℝ) :
    hpEigenvalues (∏ k ∈ s, f k) e x = s.val.bind fun k ↦ hpEigenvalues (f k) e x := by
  rw [hpEigenvalues, hpCharPoly_finsetProd, Polynomial.roots_prod]
  · rfl
  · rw [Finset.prod_ne_zero_iff]
    exact fun k hk ↦ hpCharPoly_ne_zero (hf k hk).1 (hf k hk).2.1 x

/-- Characteristic polynomial shift identity: shifting `x` by `c • e` composes `hpCharPoly p e x`
with `X - C c`. -/
theorem hpCharPoly_add_smul {ι : Type*} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) (c : ℝ) :
    hpCharPoly p e (x + c • e) = (hpCharPoly p e x).comp (Polynomial.X - Polynomial.C c) := by
  refine eq_of_forall_eval_eq _ _ fun t ↦ ?_
  rw [eval_hpCharPoly, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, eval_hpCharPoly]
  have hvec : x + c • e - t • e = x - (t - c) • e := funext fun i ↦ by
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hvec]

/-- Eigenvalue shift law: `hpEigenvalues p e (x + c • e)` adds `c` to every eigenvalue of `x`. -/
theorem hpEigenvalues_add_smul {ι : Type*} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) (c : ℝ) :
    hpEigenvalues p e (x + c • e) = (hpEigenvalues p e x).map (fun r ↦ r + c) := by
  rw [hpEigenvalues, hpEigenvalues, hpCharPoly_add_smul]
  have hlin : (Polynomial.X - Polynomial.C c : ℝ[X]) =
      Polynomial.C 1 * Polynomial.X + Polynomial.C (-c) := by simp [sub_eq_add_neg]
  rw [hlin, Polynomial.roots_comp_C_mul_X_add_C _ 1 (-c) isUnit_one]
  simp [sub_neg_eq_add]

/-- Membership form of the eigenvalue shift law. -/
theorem mem_hpEigenvalues_add_smul_iff {ι : Type*} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) (c r : ℝ) :
    r ∈ hpEigenvalues p e (x + c • e) ↔ r - c ∈ hpEigenvalues p e x := by
  rw [hpEigenvalues_add_smul, Multiset.mem_map]
  exact ⟨fun ⟨s, hs, hsr⟩ ↦ by simpa [← hsr] using hs, fun hs ↦ ⟨r - c, hs, by ring⟩⟩

/-- Characteristic polynomial at `e` itself: `hpCharPoly p e e = C (p e) * (1 - X)^d`. -/
theorem hpCharPoly_self {ι : Type*} {p : MvPolynomial ι ℝ} {d : ℕ} (hp : p.IsHomogeneous d)
    (e : ι → ℝ) :
    hpCharPoly p e e = Polynomial.C (MvPolynomial.eval e p) * (1 - Polynomial.X) ^ d := by
  refine eq_of_forall_eval_eq _ _ fun t ↦ ?_
  simp only [eval_hpCharPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  have hvec : e - t • e = (1 - t) • e := funext fun i ↦ by simp [sub_mul]
  rw [hvec, eval_smul_of_isHomogeneous hp (1 - t) e, mul_comm]

/-- At `x = e`, all `d` eigenvalues equal `1`. -/
theorem hpEigenvalues_self {ι : Type*} {p : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hp : p.IsHomogeneous d) (he : MvPolynomial.eval e p ≠ 0) :
    hpEigenvalues p e e = Multiset.replicate d 1 := by
  rw [hpEigenvalues, hpCharPoly_self hp e, Polynomial.roots_C_mul _ he]
  have h1 : (1 - Polynomial.X : ℝ[X]) = Polynomial.C (-1) * (Polynomial.X - Polynomial.C 1) :=
    eq_of_forall_eval_eq _ _ fun t ↦ by
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C]
      ring
  rw [h1, mul_pow, ← Polynomial.C_pow, Polynomial.roots_C_mul _ (pow_ne_zero d (by norm_num)),
    Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

/-! ### 2. Hyperbolic Cones, Closure Theorem, Hyperbolic Programs, and HP Rank -/

/-- Minimum eigenvalue $\lambda_{\min}(x)$ of `x` with respect to a hyperbolic polynomial `p` of
degree `d ≥ 1` in direction `e`. -/
noncomputable def hpMinEigenvalue {ι : Type*} {p : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (h : IsHyperbolicInDir p d e) (hd : 1 ≤ d) (x : ι → ℝ) : ℝ :=
  (hpEigenvalues p e x).toFinset.min' (by
    rw [Multiset.toFinset_nonempty]
    have hcard := card_hpEigenvalues_eq_of_isHyperbolicInDir h x
    exact Multiset.card_pos.mp (by omega))

/-- `hpMinEigenvalue h hd x` belongs to `hpEigenvalues p e x`. -/
theorem hpMinEigenvalue_mem {ι : Type*} {p : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (h : IsHyperbolicInDir p d e) (hd : 1 ≤ d) (x : ι → ℝ) :
    hpMinEigenvalue h hd x ∈ hpEigenvalues p e x :=
  Multiset.mem_toFinset.mp (Finset.min'_mem _ _)

/-- `hpMinEigenvalue h hd x` is a lower bound for all eigenvalues of `x`. -/
theorem hpMinEigenvalue_le {ι : Type*} {p : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (h : IsHyperbolicInDir p d e) (hd : 1 ≤ d) (x : ι → ℝ) {lam : ℝ}
    (hlam : lam ∈ hpEigenvalues p e x) :
    hpMinEigenvalue h hd x ≤ lam :=
  Finset.min'_le _ _ (Multiset.mem_toFinset.mpr hlam)

/-- Greatest-lower-bound characterization of `hpMinEigenvalue`. -/
theorem le_hpMinEigenvalue_iff {ι : Type*} {p : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (h : IsHyperbolicInDir p d e) (hd : 1 ≤ d) (x : ι → ℝ) (c : ℝ) :
    c ≤ hpMinEigenvalue h hd x ↔ ∀ lam ∈ hpEigenvalues p e x, c ≤ lam := by
  simp only [hpMinEigenvalue, Finset.le_min'_iff, Multiset.mem_toFinset]

/-- Strict lower-bound characterization of `hpMinEigenvalue`. -/
theorem lt_hpMinEigenvalue_iff {ι : Type*} {p : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (h : IsHyperbolicInDir p d e) (hd : 1 ≤ d) (x : ι → ℝ) (c : ℝ) :
    c < hpMinEigenvalue h hd x ↔ ∀ lam ∈ hpEigenvalues p e x, c < lam := by
  simp only [hpMinEigenvalue, Finset.lt_min'_iff, Multiset.mem_toFinset]

/-- Open hyperbolic cone $\Lambda_{++} = \{x \mid \forall \lambda \in \mathrm{eig}(x),\,
\lambda > 0\}$ of `p` in direction `e`. -/
def hyperbolicConeOpen {ι : Type*} (p : MvPolynomial ι ℝ) (e : ι → ℝ) : Set (ι → ℝ) :=
  {x | ∀ lam ∈ hpEigenvalues p e x, 0 < lam}

/-- Definitional unfolding of `hyperbolicConeOpen`. -/
theorem hyperbolicConeOpen_def {ι : Type*} (p : MvPolynomial ι ℝ) (e : ι → ℝ) :
    hyperbolicConeOpen p e = {x | ∀ lam ∈ hpEigenvalues p e x, 0 < lam} := rfl

/-- Membership characterization for `hyperbolicConeOpen`. -/
@[simp, grind =]
theorem mem_hyperbolicConeOpen_iff {ι : Type*} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) :
    x ∈ hyperbolicConeOpen p e ↔ ∀ lam ∈ hpEigenvalues p e x, 0 < lam := Iff.rfl

/-- Closed hyperbolic cone $\Lambda_+ = \{x \mid \forall \lambda \in \mathrm{eig}(x),\,
\lambda \ge 0\}$ of `p` in direction `e`. -/
def hyperbolicConeClosed {ι : Type*} (p : MvPolynomial ι ℝ) (e : ι → ℝ) : Set (ι → ℝ) :=
  {x | ∀ lam ∈ hpEigenvalues p e x, 0 ≤ lam}

/-- Definitional unfolding of `hyperbolicConeClosed`. -/
theorem hyperbolicConeClosed_def {ι : Type*} (p : MvPolynomial ι ℝ) (e : ι → ℝ) :
    hyperbolicConeClosed p e = {x | ∀ lam ∈ hpEigenvalues p e x, 0 ≤ lam} := rfl

/-- Membership characterization for `hyperbolicConeClosed`. -/
@[simp, grind =]
theorem mem_hyperbolicConeClosed_iff {ι : Type*} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) :
    x ∈ hyperbolicConeClosed p e ↔ ∀ lam ∈ hpEigenvalues p e x, 0 ≤ lam := Iff.rfl

/-- For `d ≥ 1`, `x ∈ hyperbolicConeOpen p e` iff `0 < hpMinEigenvalue h hd x`. -/
theorem mem_hyperbolicConeOpen_iff_pos_hpMinEigenvalue {ι : Type*} {p : MvPolynomial ι ℝ} {d : ℕ}
    {e : ι → ℝ} (h : IsHyperbolicInDir p d e) (hd : 1 ≤ d) (x : ι → ℝ) :
    x ∈ hyperbolicConeOpen p e ↔ 0 < hpMinEigenvalue h hd x :=
  (lt_hpMinEigenvalue_iff h hd x 0).symm

/-- For `d ≥ 1`, `x ∈ hyperbolicConeClosed p e` iff `0 ≤ hpMinEigenvalue h hd x`. -/
theorem mem_hyperbolicConeClosed_iff_nonneg_hpMinEigenvalue {ι : Type*} {p : MvPolynomial ι ℝ}
    {d : ℕ} {e : ι → ℝ} (h : IsHyperbolicInDir p d e) (hd : 1 ≤ d) (x : ι → ℝ) :
    x ∈ hyperbolicConeClosed p e ↔ 0 ≤ hpMinEigenvalue h hd x :=
  (le_hpMinEigenvalue_iff h hd x 0).symm

/-- Inclusion $\Lambda_{++} \subseteq \Lambda_+$. -/
theorem hyperbolicConeOpen_subset_closed {ι : Type*} (p : MvPolynomial ι ℝ) (e : ι → ℝ) :
    hyperbolicConeOpen p e ⊆ hyperbolicConeClosed p e :=
  fun _ hx lam hlam ↦ (hx lam hlam).le

/-- The hyperbolicity direction `e` lies in $\Lambda_{++}$. -/
theorem dir_mem_hyperbolicConeOpen {ι : Type*} {p : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (h : IsHyperbolicInDir p d e) :
    e ∈ hyperbolicConeOpen p e := by
  intro lam hlam
  rw [hpEigenvalues_self h.1 h.2.1] at hlam
  linarith [Multiset.eq_of_mem_replicate hlam]

/-- Perturbing any `x ∈ Λ_+` by `ε • e` with `ε > 0` lands strictly inside `Λ_{++}`. -/
theorem add_smul_mem_hyperbolicConeOpen_of_mem_closed {ι : Type*} (p : MvPolynomial ι ℝ)
    (e : ι → ℝ) {x : ι → ℝ} (hx : x ∈ hyperbolicConeClosed p e) {ε : ℝ} (hε : 0 < ε) :
    x + ε • e ∈ hyperbolicConeOpen p e := by
  intro lam hlam
  rw [mem_hpEigenvalues_add_smul_iff] at hlam
  linarith [hx (lam - ε) hlam]

private lemma coeff_nonneg_prod_X_add_C_of_nonneg (s : Multiset ℝ) (hs : ∀ r ∈ s, 0 ≤ r) :
    ∀ k : ℕ, 0 ≤ ((s.map fun r ↦ Polynomial.X + Polynomial.C r).prod).coeff k := by
  induction s using Multiset.induction_on with
  | empty =>
    intro k
    simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | cons r s ih =>
    intro k
    have hr : 0 ≤ r := hs r (Multiset.mem_cons_self r s)
    have ihs := ih fun a ha ↦ hs a (Multiset.mem_cons_of_mem ha)
    simp only [Multiset.map_cons, Multiset.prod_cons]
    set Q := (s.map fun a ↦ Polynomial.X + Polynomial.C a).prod
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    cases k with
    | zero =>
      have h0 : (Polynomial.X * Q).coeff 0 = 0 := by simp
      rw [h0, zero_add]; exact mul_nonneg hr (ihs 0)
    | succ k =>
      rw [mul_comm Polynomial.X Q, Polynomial.coeff_mul_X]
      exact add_nonneg (ihs k) (mul_nonneg hr (ihs (k + 1)))

private lemma normalized_mvLinePoly_eq_prod_X_add_C {ι : Type*} {p : MvPolynomial ι ℝ} {d : ℕ}
    {e : ι → ℝ} (h : IsHyperbolicInDir p d e) (x : ι → ℝ) :
    Polynomial.C (MvPolynomial.eval e p)⁻¹ * mvLinePoly p x e =
      ((hpEigenvalues p e x).map fun r ↦ Polynomial.X + Polynomial.C r).prod := by
  have hcomp : mvLinePoly p x e = (hpCharPoly p e x).comp (-Polynomial.X) := by
    refine eq_of_forall_eval_eq _ _ fun t ↦ ?_
    rw [eval_mvLinePoly, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
      eval_hpCharPoly]
    have hvec : x + t • e = x - (-t) • e := funext fun i ↦ by
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hvec]
  rw [hcomp]
  have hprod := (h.2.2 x).eq_prod_roots
  rw [leadingCoeff_hpCharPoly h.1 h.2.1 x] at hprod
  conv_lhs => rw [hprod]
  rw [Polynomial.mul_comp, Polynomial.C_comp, ← mul_assoc, ← Polynomial.C_mul]
  have hcard : (hpEigenvalues p e x).card = d := card_hpEigenvalues_eq_of_isHyperbolicInDir h x
  have hmult_comp :
      ∀ s : Multiset ℝ, ((s.map fun r ↦ Polynomial.X - Polynomial.C r).prod).comp (-Polynomial.X) =
        Polynomial.C ((-1 : ℝ) ^ s.card) *
          (s.map fun r ↦ Polynomial.X + Polynomial.C r).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.mul_comp, ih,
        Multiset.card_cons, pow_succ, Polynomial.C_mul]
      have hlin : (Polynomial.X - Polynomial.C r).comp (-Polynomial.X) =
          Polynomial.C (-1 : ℝ) * (Polynomial.X + Polynomial.C r) :=
        eq_of_forall_eval_eq _ _ fun t ↦ by
          simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_add]
          ring
      rw [hlin]; ring
  rw [← hpEigenvalues_def, hmult_comp (hpEigenvalues p e x), hcard, ← mul_assoc,
    ← Polynomial.C_mul]
  have hscalar : (MvPolynomial.eval e p)⁻¹ * ((-1 : ℝ) ^ d * MvPolynomial.eval e p) *
      (-1 : ℝ) ^ d = 1 := by
    have hpow : (-1 : ℝ) ^ d * (-1 : ℝ) ^ d = 1 := by rw [← mul_pow]; norm_num
    calc
      (MvPolynomial.eval e p)⁻¹ * ((-1 : ℝ) ^ d * MvPolynomial.eval e p) * (-1 : ℝ) ^ d
          = ((MvPolynomial.eval e p)⁻¹ * MvPolynomial.eval e p) *
              ((-1 : ℝ) ^ d * (-1 : ℝ) ^ d) := by ring
      _ = 1 * 1 := by rw [inv_mul_cancel₀ h.2.1, hpow]
      _ = 1 := mul_one 1
  rw [hscalar, Polynomial.C_1, one_mul]

/-- Algebraic coefficient characterization of $\Lambda_+$: `x ∈ Λ_+` iff all coefficients of
$R_x(t) = p(e)^{-1} p(x + t e)$ up to degree `d` are nonnegative. -/
theorem mem_hyperbolicConeClosed_iff_coeff_nonneg {ι : Type*} {p : MvPolynomial ι ℝ} {d : ℕ}
    {e : ι → ℝ} (h : IsHyperbolicInDir p d e) (x : ι → ℝ) :
    x ∈ hyperbolicConeClosed p e ↔
      ∀ k ≤ d, 0 ≤ (MvPolynomial.eval e p)⁻¹ * (mvLinePoly p x e).coeff k := by
  have hR := normalized_mvLinePoly_eq_prod_X_add_C h x
  set R : ℝ[X] := Polynomial.C (MvPolynomial.eval e p)⁻¹ * mvLinePoly p x e
  have hR_coeff : ∀ k, R.coeff k = (MvPolynomial.eval e p)⁻¹ * (mvLinePoly p x e).coeff k :=
    fun _ ↦ Polynomial.coeff_C_mul _
  simp_rw [← hR_coeff]
  constructor
  · intro hx k _
    rw [hR]; exact coeff_nonneg_prod_X_add_C_of_nonneg (hpEigenvalues p e x) hx k
  · intro hcoeff r hr
    by_contra hr_neg
    push Not at hr_neg
    have hpos : 0 < -r := by linarith
    have heval0 : R.eval (-r) = 0 := by
      rw [hR, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff]
      refine Multiset.mem_map.mpr ⟨Polynomial.X + Polynomial.C r, ?_, by simp⟩
      exact Multiset.mem_map.mpr ⟨r, hr, rfl⟩
    have hdeg_le : R.natDegree ≤ d :=
      (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_mvLinePoly_le_and_coeff h.1 x e).1
    have htop : R.coeff d = 1 := by
      rw [hR_coeff, (natDegree_mvLinePoly_le_and_coeff h.1 x e).2, inv_mul_cancel₀ h.2.1]
    have hsum : R.eval (-r) = ∑ k ∈ Finset.range (d + 1), R.coeff k * (-r) ^ k :=
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_le) (-r)
    have hterm_nonneg : ∀ k ∈ Finset.range (d + 1), 0 ≤ R.coeff k * (-r) ^ k := fun k hk ↦
      mul_nonneg (hcoeff k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (pow_nonneg hpos.le k)
    have hle_sum : R.coeff d * (-r) ^ d ≤ ∑ k ∈ Finset.range (d + 1), R.coeff k * (-r) ^ k :=
      Finset.single_le_sum hterm_nonneg (Finset.mem_range.mpr (Nat.lt_succ_self d))
    rw [htop, one_mul, ← hsum, heval0] at hle_sum
    linarith [pow_pos hpos d]

/-- Topological closedness of the hyperbolic cone $\Lambda_+$. -/
theorem isClosed_hyperbolicConeClosed {ι : Type*} {p : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (h : IsHyperbolicInDir p d e) :
    IsClosed (hyperbolicConeClosed p e) := by
  have heq : hyperbolicConeClosed p e =
      ⋂ k ∈ Finset.range (d + 1),
        {x : ι → ℝ | 0 ≤ (MvPolynomial.eval e p)⁻¹ * (mvLinePoly p x e).coeff k} := by
    ext x
    simp only [Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff, Set.mem_ofPred_eq]
    exact mem_hyperbolicConeClosed_iff_coeff_nonneg h x
  rw [heq]
  exact isClosed_biInter fun k _ ↦
    isClosed_le continuous_const (continuous_const.mul (continuous_coeff_mvLinePoly p e k))

/-- **Hyperbolic Cone Closure**: for any polynomial `p` that is hyperbolic of degree `d` in
direction `e`, the closure of the open hyperbolic cone $\Lambda_{++}$ equals $\Lambda_+$. -/
theorem closure_hyperbolicConeOpen_eq_closed {ι : Type*} {p : MvPolynomial ι ℝ} {d : ℕ}
    {e : ι → ℝ} (h : IsHyperbolicInDir p d e) :
    closure (hyperbolicConeOpen p e) = hyperbolicConeClosed p e := by
  refine Subset.antisymm
    (closure_minimal (hyperbolicConeOpen_subset_closed p e) (isClosed_hyperbolicConeClosed h)) ?_
  intro x hx
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend : Tendsto (fun n : ℕ ↦ x + ((n : ℝ) + 1)⁻¹ • e) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add (hinv.smul_const e)
  refine mem_closure_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
  exact add_smul_mem_hyperbolicConeOpen_of_mem_closed p e hx (by positivity)

/-- Hyperbolic rank $\mathrm{rank}(x) := \deg p(e + t x)$ of `x` with respect to `p` in
direction `e`. -/
noncomputable def hpRank {ι : Type*} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) : ℕ :=
  (hpRankPoly p e x).natDegree

/-- Definitional unfolding of `hpRank`. -/
theorem hpRank_def {ι : Type*} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) :
    hpRank p e x = (hpRankPoly p e x).natDegree := rfl

/-- Additivity of `hpRank` over products of polynomials satisfying `p₁(e) ≠ 0` and `p₂(e) ≠ 0`. -/
theorem hpRank_mul {ι : Type*} {p₁ p₂ : MvPolynomial ι ℝ} {e : ι → ℝ}
    (he₁ : MvPolynomial.eval e p₁ ≠ 0) (he₂ : MvPolynomial.eval e p₂ ≠ 0) (x : ι → ℝ) :
    hpRank (p₁ * p₂) e x = hpRank p₁ e x + hpRank p₂ e x := by
  rw [hpRank, hpRank, hpRank, hpRankPoly_mul,
    Polynomial.natDegree_mul (hpRankPoly_ne_zero he₁ x) (hpRankPoly_ne_zero he₂ x)]

/-- Additivity of `hpRank` over finite products of polynomials with `f k (e) ≠ 0`. -/
theorem hpRank_finsetProd {ι κ : Type*} (s : Finset κ) (f : κ → MvPolynomial ι ℝ) {e : ι → ℝ}
    (he : ∀ k ∈ s, MvPolynomial.eval e (f k) ≠ 0) (x : ι → ℝ) :
    hpRank (∏ k ∈ s, f k) e x = ∑ k ∈ s, hpRank (f k) e x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hpRank, hpRankPoly]
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has]
    have hprod_ne : MvPolynomial.eval e (∏ k ∈ s, f k) ≠ 0 := by
      rw [map_prod, Finset.prod_ne_zero_iff]
      exact fun k hk ↦ he k (Finset.mem_insert_of_mem hk)
    rw [hpRank_mul (he a (Finset.mem_insert_self a s)) hprod_ne x,
      ih (fun k hk ↦ he k (Finset.mem_insert_of_mem hk))]

/-- Reciprocal factorization of the rank-line polynomial: for `IsHyperbolicInDir p d e`,
$p(e + t x) = p(e) \prod_{\lambda \in \mathrm{eig}(x)} (1 + \lambda t)$. -/
theorem hpRankPoly_eq_C_mul_prod_eigenvalues {ι : Type*} {p : MvPolynomial ι ℝ} {d : ℕ}
    {e : ι → ℝ} (h : IsHyperbolicInDir p d e) (x : ι → ℝ) :
    hpRankPoly p e x =
      Polynomial.C (MvPolynomial.eval e p) *
        ((hpEigenvalues p e x).map fun r ↦ 1 + Polynomial.C r * Polynomial.X).prod := by
  refine eq_of_forall_ne_zero_eval_eq _ _ fun t ht ↦ ?_
  have hP_eval : (hpRankPoly p e x).eval t = t ^ d * (hpCharPoly p e x).eval (-t⁻¹) := by
    rw [eval_hpRankPoly, eval_hpCharPoly]
    have hvec : e + t • x = t • (x - (-t⁻¹) • e) := funext fun i ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [ht]; ring
    rw [hvec, eval_smul_of_isHomogeneous h.1 t]
  have hchar := (h.2.2 x).eq_prod_roots
  rw [leadingCoeff_hpCharPoly h.1 h.2.1 x, ← hpEigenvalues_def] at hchar
  rw [hP_eval, hchar, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod]
  have hcard : (hpEigenvalues p e x).card = d := card_hpEigenvalues_eq_of_isHyperbolicInDir h x
  have hprod_rel :
      ∀ s : Multiset ℝ, (-t) ^ s.card *
        (s.map (fun r ↦ (-t⁻¹) - r)).prod = (s.map (fun r ↦ 1 + r * t)).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      simp only [Multiset.card_cons, pow_succ, Multiset.map_cons, Multiset.prod_cons]
      have h1 : (-t) * (-t⁻¹ - r) = 1 + r * t := by field_simp [ht]; ring
      calc
        (-t) ^ s.card * (-t) * ((-t⁻¹ - r) * (s.map fun a ↦ -t⁻¹ - a).prod)
            = ((-t) * (-t⁻¹ - r)) * ((-t) ^ s.card * (s.map fun a ↦ -t⁻¹ - a).prod) := by ring
        _ = (1 + r * t) * (s.map fun a ↦ 1 + a * t).prod := by rw [h1, ih]
  have hmap_eval :
      (Multiset.map (Polynomial.eval (-t⁻¹))
        (Multiset.map (fun a ↦ Polynomial.X - Polynomial.C a) (hpEigenvalues p e x))).prod =
        ((hpEigenvalues p e x).map fun r ↦ -t⁻¹ - r).prod := by
    rw [Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun r _ ↦ by simp)
  have hQ_eval : (Polynomial.C (MvPolynomial.eval e p) *
      ((hpEigenvalues p e x).map fun r ↦ 1 + Polynomial.C r * Polynomial.X).prod).eval t =
      MvPolynomial.eval e p * ((hpEigenvalues p e x).map fun r ↦ 1 + r * t).prod := by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map]
    exact congrArg (MvPolynomial.eval e p * ·)
      (congrArg Multiset.prod (Multiset.map_congr rfl fun r _ ↦ by simp))
  rw [hmap_eval, hQ_eval, ← hprod_rel (hpEigenvalues p e x), hcard]
  have hpow : t ^ d * (-1 : ℝ) ^ d = (-t) ^ d := by rw [← mul_pow]; ring_nf
  calc
    t ^ d * ((-1 : ℝ) ^ d * MvPolynomial.eval e p *
        ((hpEigenvalues p e x).map fun r ↦ -t⁻¹ - r).prod)
        = MvPolynomial.eval e p * ((t ^ d * (-1 : ℝ) ^ d) *
            ((hpEigenvalues p e x).map fun r ↦ -t⁻¹ - r).prod) := by ring
    _ = MvPolynomial.eval e p * ((-t) ^ d *
            ((hpEigenvalues p e x).map fun r ↦ -t⁻¹ - r).prod) := by rw [hpow]

private lemma natDegree_prod_one_add_C_mul_X (s : Multiset ℝ) :
    ((s.map fun r ↦ 1 + Polynomial.C r * Polynomial.X).prod).natDegree =
      s.countP (fun r ↦ decide (r ≠ 0)) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.countP_cons]
    have hs_ne : (s.map fun a ↦ 1 + Polynomial.C a * Polynomial.X).prod ≠ 0 := by
      rw [Ne, Multiset.prod_eq_zero_iff]
      rintro hmem
      rcases Multiset.mem_map.mp hmem with ⟨a, _, h0⟩
      have hc0 : (1 + Polynomial.C a * Polynomial.X : ℝ[X]).coeff 0 = 0 := by rw [h0]; simp
      simp at hc0
    by_cases hr : r = 0
    · subst hr; simp [ih]
    · have hlin_ne : (1 + Polynomial.C r * Polynomial.X : ℝ[X]) ≠ 0 := fun h0 ↦ by
        have hc0 : (1 + Polynomial.C r * Polynomial.X : ℝ[X]).coeff 0 = 0 := by rw [h0]; simp
        simp at hc0
      have hlin_deg : (1 + Polynomial.C r * Polynomial.X : ℝ[X]).natDegree = 1 := by
        refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero ?_)
        · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        · have hc1 : (1 + Polynomial.C r * Polynomial.X : ℝ[X]).coeff 1 = r := by
            simp [Polynomial.coeff_one]
          rwa [hc1]
      rw [Polynomial.natDegree_mul hlin_ne hs_ne, hlin_deg, ih]
      simp [hr, Nat.add_comm]

/-- **Equivalence of HP Rank and Nonzero Eigenvalue Count**: for any polynomial `p` that is
hyperbolic of degree `d` in direction `e`, $\mathrm{rank}(x) = \deg p(e + t x)$ equals the number
of nonzero eigenvalues of `x` (counted with multiplicity). -/
theorem hpRank_eq_countP_eigenvalues_ne_zero {ι : Type*} {p : MvPolynomial ι ℝ} {d : ℕ}
    {e : ι → ℝ} (h : IsHyperbolicInDir p d e) (x : ι → ℝ) :
    hpRank p e x = (hpEigenvalues p e x).countP (fun lam ↦ decide (lam ≠ 0)) := by
  rw [hpRank, hpRankPoly_eq_C_mul_prod_eigenvalues h x,
    Polynomial.natDegree_C_mul h.2.1, natDegree_prod_one_add_C_mul_X]

/-- Upper bound `hpRank p e x ≤ d` for `IsHyperbolicInDir p d e`. -/
theorem hpRank_le_degree {ι : Type*} {p : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (h : IsHyperbolicInDir p d e) (x : ι → ℝ) :
    hpRank p e x ≤ d := natDegree_hpRankPoly_le h.1 e x

/-- Feasibility of `x : Fin n → ℝ` for the hyperbolic program $\min \{c^\top x \mid A x = b,\,
x \in \Lambda_+\}$. -/
def IsHPFeasible {m n : ℕ} (p : MvPolynomial (Fin n) ℝ) (e : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) : Prop :=
  A *ᵥ x = b ∧ x ∈ hyperbolicConeClosed p e

/-- Definitional unfolding of `IsHPFeasible`. -/
theorem isHPFeasible_def {m n : ℕ} (p : MvPolynomial (Fin n) ℝ) (e : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    IsHPFeasible p e A b x = (A *ᵥ x = b ∧ x ∈ hyperbolicConeClosed p e) := rfl

/-- Characterization of `IsHPFeasible`. -/
@[simp, grind =]
theorem isHPFeasible_iff {m n : ℕ} (p : MvPolynomial (Fin n) ℝ) (e : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    IsHPFeasible p e A b x ↔ A *ᵥ x = b ∧ x ∈ hyperbolicConeClosed p e := Iff.rfl

/-- Global optimality of `x : Fin n → ℝ` for the hyperbolic program $\min \{c^\top x \mid A x = b,\,
x \in \Lambda_+\}$. -/
def IsHPOptimal {m n : ℕ} (p : MvPolynomial (Fin n) ℝ) (e : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (x : Fin n → ℝ) : Prop :=
  IsHPFeasible p e A b x ∧ ∀ y : Fin n → ℝ, IsHPFeasible p e A b y → c ⬝ᵥ x ≤ c ⬝ᵥ y

/-- Definitional unfolding of `IsHPOptimal`. -/
theorem isHPOptimal_def {m n : ℕ} (p : MvPolynomial (Fin n) ℝ) (e : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (x : Fin n → ℝ) :
    IsHPOptimal p e A b c x =
      (IsHPFeasible p e A b x ∧ ∀ y : Fin n → ℝ, IsHPFeasible p e A b y → c ⬝ᵥ x ≤ c ⬝ᵥ y) := rfl

/-- Characterization of `IsHPOptimal`. -/
@[simp, grind =]
theorem isHPOptimal_iff {m n : ℕ} (p : MvPolynomial (Fin n) ℝ) (e : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (x : Fin n → ℝ) :
    IsHPOptimal p e A b c x ↔
      IsHPFeasible p e A b x ∧ ∀ y : Fin n → ℝ, IsHPFeasible p e A b y → c ⬝ᵥ x ≤ c ⬝ᵥ y :=
  Iff.rfl

/-- Feasibility of `x : Fin n → ℝ` for the rank-constrained hyperbolic program with bound `r`. -/
def IsRankHPFeasible {m n : ℕ} (p : MvPolynomial (Fin n) ℝ) (e : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (r : ℕ) (x : Fin n → ℝ) : Prop :=
  IsHPFeasible p e A b x ∧ hpRank p e x ≤ r

/-- Definitional unfolding of `IsRankHPFeasible`. -/
theorem isRankHPFeasible_def {m n : ℕ} (p : MvPolynomial (Fin n) ℝ) (e : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (r : ℕ) (x : Fin n → ℝ) :
    IsRankHPFeasible p e A b r x = (IsHPFeasible p e A b x ∧ hpRank p e x ≤ r) := rfl

/-- Characterization of `IsRankHPFeasible`. -/
@[simp, grind =]
theorem isRankHPFeasible_iff {m n : ℕ} (p : MvPolynomial (Fin n) ℝ) (e : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (r : ℕ) (x : Fin n → ℝ) :
    IsRankHPFeasible p e A b r x ↔ IsHPFeasible p e A b x ∧ hpRank p e x ≤ r := Iff.rfl

/-- Global optimality of `x : Fin n → ℝ` for the rank-constrained hyperbolic program with rank
bound `r`. -/
def IsRankHPOptimal {m n : ℕ} (p : MvPolynomial (Fin n) ℝ) (e : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (r : ℕ)
    (x : Fin n → ℝ) : Prop :=
  IsRankHPFeasible p e A b r x ∧
    ∀ y : Fin n → ℝ, IsRankHPFeasible p e A b r y → c ⬝ᵥ x ≤ c ⬝ᵥ y

/-- Definitional unfolding of `IsRankHPOptimal`. -/
theorem isRankHPOptimal_def {m n : ℕ} (p : MvPolynomial (Fin n) ℝ) (e : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (r : ℕ)
    (x : Fin n → ℝ) :
    IsRankHPOptimal p e A b c r x =
      (IsRankHPFeasible p e A b r x ∧
        ∀ y : Fin n → ℝ, IsRankHPFeasible p e A b r y → c ⬝ᵥ x ≤ c ⬝ᵥ y) := rfl

/-- Characterization of `IsRankHPOptimal`. -/
@[simp, grind =]
theorem isRankHPOptimal_iff {m n : ℕ} (p : MvPolynomial (Fin n) ℝ) (e : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (r : ℕ)
    (x : Fin n → ℝ) :
    IsRankHPOptimal p e A b c r x ↔
      IsRankHPFeasible p e A b r x ∧
        ∀ y : Fin n → ℝ, IsRankHPFeasible p e A b r y → c ⬝ᵥ x ≤ c ⬝ᵥ y := Iff.rfl

/-! ### 3. Canonical Special Case I: Linear Programming ($p(x) = \prod_i x_i$) -/

/-- Coordinate-product polynomial $p(x) = \prod_{i=1}^n x_i$ modeling linear programming as a
hyperbolic program in direction $\mathbf{1} = (1, \dots, 1)$. -/
noncomputable def coordProdPoly (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  ∏ i : Fin n, MvPolynomial.X i

/-- Definitional unfolding of `coordProdPoly`. -/
theorem coordProdPoly_def (n : ℕ) : coordProdPoly n = ∏ i : Fin n, MvPolynomial.X i := rfl

/-- Evaluating `coordProdPoly n` at `x` gives `∏ i, x i`. -/
@[simp, grind =]
theorem eval_coordProdPoly {n : ℕ} (x : Fin n → ℝ) :
    MvPolynomial.eval x (coordProdPoly n) = ∏ i : Fin n, x i := by
  simp [coordProdPoly, map_prod]

private lemma isHyperbolicInDir_coordX {n : ℕ} (i : Fin n) :
    IsHyperbolicInDir (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) 1 (fun _ ↦ 1) := by
  refine ⟨MvPolynomial.isHomogeneous_X ℝ i, by simp, fun x ↦ ?_⟩
  have hchar : hpCharPoly (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) (fun _ ↦ 1) x =
      -(Polynomial.X - Polynomial.C (x i)) :=
    eq_of_forall_eval_eq _ _ fun t ↦ by
      simp only [eval_hpCharPoly, MvPolynomial.eval_X, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        mul_one, Polynomial.eval_neg, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      ring
  rw [hchar]; exact (Polynomial.Splits.X_sub_C (x i)).neg

/-- Hyperbolicity of `coordProdPoly n` of degree `n` in direction `fun _ ↦ 1`. -/
theorem isHyperbolicInDir_coordProdPoly (n : ℕ) :
    IsHyperbolicInDir (coordProdPoly n) n (fun _ ↦ 1) := by
  have hprod := IsHyperbolicInDir.finsetProd (Finset.univ : Finset (Fin n))
    (fun i : Fin n ↦ (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)) (fun _ ↦ 1) (fun _ ↦ 1)
    (fun i _ ↦ isHyperbolicInDir_coordX i)
  simpa [coordProdPoly] using hprod

/-- Eigenvalues of `x` with respect to `coordProdPoly n` in direction `1` are its coordinates. -/
theorem hpEigenvalues_coordProdPoly {n : ℕ} (x : Fin n → ℝ) :
    hpEigenvalues (coordProdPoly n) (fun _ ↦ 1) x = Finset.univ.val.map x := by
  rw [coordProdPoly, hpEigenvalues_finsetProd Finset.univ _ (fun _ ↦ 1)
    (fun i _ ↦ isHyperbolicInDir_coordX i) x]
  have hsingle : ∀ i : Fin n,
      hpEigenvalues (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) (fun _ ↦ 1) x = {x i} := fun i ↦ by
    rw [hpEigenvalues]
    have hchar : hpCharPoly (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) (fun _ ↦ 1) x =
        Polynomial.C (-1 : ℝ) * (Polynomial.X - Polynomial.C (x i)) :=
      eq_of_forall_eval_eq _ _ fun t ↦ by
        simp only [eval_hpCharPoly, MvPolynomial.eval_X, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          mul_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
        ring
    rw [hchar, Polynomial.roots_C_mul _ (by norm_num), Polynomial.roots_X_sub_C]
  simp [hsingle]

/-- Under `coordProdPoly n`, $\Lambda_+$ is the nonnegative orthant $\{x \mid \forall i,\,
0 \le x_i\}$. -/
@[grind =]
theorem mem_hyperbolicConeClosed_coordProdPoly_iff {n : ℕ} (x : Fin n → ℝ) :
    x ∈ hyperbolicConeClosed (coordProdPoly n) (fun _ ↦ 1) ↔ ∀ i : Fin n, 0 ≤ x i := by
  simp [hyperbolicConeClosed, hpEigenvalues_coordProdPoly]

/-- Under `coordProdPoly n`, `hpRank` equals the support cardinality `#{i | x i ≠ 0}`. -/
theorem hpRank_coordProdPoly {n : ℕ} (x : Fin n → ℝ) :
    hpRank (coordProdPoly n) (fun _ ↦ 1) x = (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card := by
  rw [hpRank_eq_countP_eigenvalues_ne_zero (isHyperbolicInDir_coordProdPoly n) x,
    hpEigenvalues_coordProdPoly, Multiset.countP_map]
  simp [Finset.card_def, Finset.filter_val]

/-! ### 4. Canonical Special Case II: Semidefinite Programming ($p(X) = \det X$) -/

/-- Upper-triangular index type `{(i, j) : Fin n × Fin n | i ≤ j}` parametrizing symmetric
`n × n` matrices. -/
abbrev SymmUpperIdx (n : ℕ) : Type := {p : Fin n × Fin n // p.1 ≤ p.2}

/-- The upper-triangular index set `SymmUpperIdx n` has cardinality `n * (n + 1) / 2`. -/
theorem card_symmUpperIdx (n : ℕ) :
    Fintype.card (SymmUpperIdx n) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp [SymmUpperIdx]
  | succ n ih =>
    have hsplit : Fintype.card (SymmUpperIdx (n + 1)) =
        Fintype.card (SymmUpperIdx n) + (n + 1) := by
      let e : SymmUpperIdx (n + 1) ≃ SymmUpperIdx n ⊕ Fin (n + 1) :=
        { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦
            if hj : j = Fin.last n then Sum.inr i
            else
              have hjlt : (j : ℕ) < n := by
                have hne : (j : ℕ) ≠ n := fun h ↦ hj (Fin.ext h)
                omega
              Sum.inl ⟨(⟨i, Nat.lt_of_le_of_lt hij hjlt⟩, ⟨j, hjlt⟩), hij⟩
          invFun := fun s ↦ match s with
            | Sum.inl ⟨⟨i, j⟩, hij⟩ => ⟨(Fin.castSucc i, Fin.castSucc j), hij⟩
            | Sum.inr i => ⟨(i, Fin.last n), Fin.le_last i⟩
          left_inv := fun ⟨⟨i, j⟩, hij⟩ ↦ by
            by_cases hj : j = Fin.last n
            · subst hj; simp
            · simp only [hj, ↓reduceDIte]
              exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
          right_inv := fun s ↦ by
            cases s with
            | inl p =>
              rcases p with ⟨⟨i, j⟩, hij⟩
              simp [Fin.castSucc_ne_last j]
            | inr i => simp }
      simpa using Fintype.card_congr e
    rw [hsplit, ih]
    have heven : 2 ∣ n * (n + 1) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (2 * k + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    obtain ⟨m, hm⟩ := heven
    rw [hm, show (n + 1) * (n + 1 + 1) = 2 * (m + (n + 1)) by linarith,
      Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]

/-- The `ℝ`-submodule $\mathbb{S}^n$ of real symmetric `n × n` matrices. -/
def symmMatrixSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {X | X.IsSymm}
  add_mem' hA hB := hA.add hB
  zero_mem' := Matrix.isSymm_zero
  smul_mem' c _ hA := hA.smul c

/-- Reconstructing a symmetric matrix over `R` from its upper-triangular coordinates. -/
def symmMatrixOfCoords {n : ℕ} {R : Type*} (v : SymmUpperIdx n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if hij : i ≤ j then v ⟨(i, j), hij⟩ else v ⟨(j, i), le_of_not_ge hij⟩

/-- Symmetry of `symmMatrixOfCoords v`. -/
theorem isSymm_symmMatrixOfCoords {n : ℕ} {R : Type*} (v : SymmUpperIdx n → R) :
    (symmMatrixOfCoords v).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, symmMatrixOfCoords, Matrix.of_apply]
  by_cases hij : i ≤ j
  · by_cases hji : j ≤ i
    · have heq : i = j := le_antisymm hij hji
      subst heq; simp
    · simp [hij, hji]
  · simp [hij, le_of_not_ge hij]

/-- Canonical `ℝ`-linear equivalence between the symmetric-matrix space `symmMatrixSubmodule n` and
upper-triangular coordinate vectors `SymmUpperIdx n → ℝ`. -/
def symmCoordsEquiv (n : ℕ) : symmMatrixSubmodule n ≃ₗ[ℝ] (SymmUpperIdx n → ℝ) where
  toFun X p := X.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨symmMatrixOfCoords v, by exact isSymm_symmMatrixOfCoords v⟩
  left_inv X := by
    ext i j
    simp only [symmMatrixOfCoords, Matrix.of_apply]
    split_ifs with hij
    · rfl
    · exact (X.2.apply j i).symm
  right_inv v := by ext ⟨⟨i, j⟩, hij⟩; simp [symmMatrixOfCoords, hij]

/-- Evaluating `symmCoordsEquiv n X` on `p : SymmUpperIdx n` extracts `X.1 p.1.1 p.1.2`. -/
@[simp, grind =]
theorem symmCoordsEquiv_apply {n : ℕ} (X : symmMatrixSubmodule n) (p : SymmUpperIdx n) :
    symmCoordsEquiv n X p = X.1 p.1.1 p.1.2 := rfl

/-- Generic symmetric matrix of multivariate polynomial indeterminates over `SymmUpperIdx n`. -/
noncomputable def symmVarMatrix (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (SymmUpperIdx n) ℝ) :=
  symmMatrixOfCoords MvPolynomial.X

/-- Determinant polynomial $p(X) = \det X$ on the space of symmetric `n × n` matrices. -/
noncomputable def symmDetPoly (n : ℕ) : MvPolynomial (SymmUpperIdx n) ℝ := (symmVarMatrix n).det

/-- Definitional unfolding of `symmDetPoly`. -/
theorem symmDetPoly_def (n : ℕ) : symmDetPoly n = (symmVarMatrix n).det := rfl

/-- Upper-triangular coordinate vector of the `n × n` identity matrix $I_n$. -/
def symmIdCoords (n : ℕ) : SymmUpperIdx n → ℝ :=
  symmCoordsEquiv n ⟨(1 : Matrix (Fin n) (Fin n) ℝ), Matrix.isSymm_one⟩

/-- Definitional unfolding of `symmIdCoords`. -/
theorem symmIdCoords_def (n : ℕ) :
    symmIdCoords n = symmCoordsEquiv n ⟨(1 : Matrix (Fin n) (Fin n) ℝ), Matrix.isSymm_one⟩ := rfl

private lemma aeval_symmDetPoly {n : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (f : SymmUpperIdx n → A) :
    MvPolynomial.aeval f (symmDetPoly n) = (symmMatrixOfCoords f).det := by
  rw [symmDetPoly]
  change (MvPolynomial.aeval f).toRingHom (symmVarMatrix n).det = (symmMatrixOfCoords f).det
  rw [RingHom.map_det]
  congr 1; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, symmVarMatrix, symmMatrixOfCoords,
    Matrix.of_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  split_ifs <;> simp

/-- Evaluating `symmDetPoly n` on `v : SymmUpperIdx n → ℝ` computes `(symmMatrixOfCoords v).det`. -/
@[simp, grind =]
theorem eval_symmDetPoly {n : ℕ} (v : SymmUpperIdx n → ℝ) :
    MvPolynomial.eval v (symmDetPoly n) = (symmMatrixOfCoords v).det := aeval_symmDetPoly v

/-- Evaluating `symmDetPoly n` on `symmCoordsEquiv n X` recovers `X.1.det`. -/
@[grind =]
theorem eval_symmDetPoly_symmCoordsEquiv {n : ℕ} (X : symmMatrixSubmodule n) :
    MvPolynomial.eval (symmCoordsEquiv n X) (symmDetPoly n) = X.1.det := by
  rw [eval_symmDetPoly]
  exact congrArg Matrix.det (congrArg Subtype.val ((symmCoordsEquiv n).left_inv X))

/-- Homogeneity of `symmDetPoly n` of degree `n`. -/
theorem isHomogeneous_symmDetPoly (n : ℕ) : (symmDetPoly n).IsHomogeneous n := by
  rw [symmDetPoly, Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ n fun σ _ ↦ ?_
  have hsign : (Equiv.Perm.sign σ • ∏ i : Fin n, symmVarMatrix n (σ i) i) =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, symmVarMatrix n (σ i) i := by
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hsign]; refine MvPolynomial.IsHomogeneous.C_mul ?_ _
  have hprod := MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin n))
    (fun i : Fin n ↦ symmVarMatrix n (σ i) i) (fun _ ↦ 1) (fun i _ ↦ by
      simp only [symmVarMatrix, symmMatrixOfCoords, Matrix.of_apply]
      split_ifs <;> exact MvPolynomial.isHomogeneous_X ℝ _)
  simpa using hprod

/-- Relationship between `hpCharPoly (symmDetPoly n) (symmIdCoords n) v` and the matrix
characteristic polynomial `(symmMatrixOfCoords v).charpoly`. -/
theorem hpCharPoly_symmDetPoly_eq {n : ℕ} (v : SymmUpperIdx n → ℝ) :
    hpCharPoly (symmDetPoly n) (symmIdCoords n) v =
      Polynomial.C ((-1 : ℝ) ^ n) * (symmMatrixOfCoords v).charpoly := by
  rw [hpCharPoly, aeval_symmDetPoly]
  set M := symmMatrixOfCoords v
  have hmat : symmMatrixOfCoords (fun p : SymmUpperIdx n ↦
        Polynomial.C (v p) - Polynomial.C (symmIdCoords n p) * Polynomial.X) =
      (-1 : ℝ[X]) • M.charmatrix := by
    refine Matrix.ext fun i j ↦ ?_
    have hMij : M i j = if hij : i ≤ j then v ⟨(i, j), hij⟩ else v ⟨(j, i), le_of_not_ge hij⟩ := rfl
    simp only [symmMatrixOfCoords, Matrix.of_apply, symmIdCoords, symmCoordsEquiv_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.charmatrix_apply]
    by_cases hij : i ≤ j
    · simp only [hij, ↓reduceDIte] at hMij ⊢; rw [← hMij]
      by_cases heq : i = j
      · subst heq
        exact eq_of_forall_eval_eq _ _ fun t ↦ by
          simp only [Matrix.one_apply_eq, map_one, one_mul, Matrix.diagonal_apply_eq,
            Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_mul,
            Polynomial.eval_neg, Polynomial.eval_one]
          ring
      · rw [Matrix.one_apply_ne heq, Matrix.diagonal_apply_ne _ heq]; simp
    · have hne : i ≠ j := fun h ↦ hij (h ▸ le_rfl)
      simp only [hij, ↓reduceDIte] at hMij ⊢; rw [← hMij]
      rw [Matrix.one_apply_ne hne.symm, Matrix.diagonal_apply_ne _ hne]; simp
  rw [hmat, Matrix.det_smul, Fintype.card_fin, Matrix.charpoly]
  simp [Polynomial.C_pow]

/-- Hyperbolicity of `symmDetPoly n` of degree `n` in direction `symmIdCoords n`. -/
theorem isHyperbolicInDir_symmDetPoly (n : ℕ) :
    IsHyperbolicInDir (symmDetPoly n) n (symmIdCoords n) := by
  refine ⟨isHomogeneous_symmDetPoly n, ?_, fun v ↦ ?_⟩
  · rw [symmIdCoords, eval_symmDetPoly_symmCoordsEquiv, Matrix.det_one]; exact one_ne_zero
  · rw [hpCharPoly_symmDetPoly_eq]
    have hH : (symmMatrixOfCoords v).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmMatrixOfCoords v)
    exact (Polynomial.Splits.C _).mul hH.splits_charpoly

/-- HP eigenvalues of `symmCoordsEquiv n ⟨X, hX⟩` under `symmDetPoly n` coincide (as a multiset)
with `(Matrix.isHermitian_iff_isSymm.mpr hX).eigenvalues`. -/
theorem hpEigenvalues_symmDetPoly {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) :
    hpEigenvalues (symmDetPoly n) (symmIdCoords n) (symmCoordsEquiv n ⟨X, hX⟩) =
      Finset.univ.val.map (Matrix.isHermitian_iff_isSymm.mpr hX).eigenvalues := by
  have hinv : symmMatrixOfCoords (symmCoordsEquiv n ⟨X, hX⟩) = X :=
    congrArg Subtype.val ((symmCoordsEquiv n).left_inv ⟨X, hX⟩)
  rw [hpEigenvalues, hpCharPoly_symmDetPoly_eq, hinv,
    Polynomial.roots_C_mul _ (pow_ne_zero n (by norm_num))]
  have hH : X.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hX
  simpa using hH.roots_charpoly_eq_eigenvalues

/-- **SDP Cone Specialization**: for any real symmetric matrix `X`, its coordinate vector lies in
`hyperbolicConeClosed (symmDetPoly n) (symmIdCoords n)` if and only if `X.PosSemidef`. -/
theorem mem_hyperbolicConeClosed_symmDetPoly_iff {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsSymm) :
    symmCoordsEquiv n ⟨X, hX⟩ ∈ hyperbolicConeClosed (symmDetPoly n) (symmIdCoords n) ↔
      X.PosSemidef := by
  have hH : X.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hX
  rw [mem_hyperbolicConeClosed_iff, hpEigenvalues_symmDetPoly hX,
    hH.posSemidef_iff_eigenvalues_nonneg]
  simp [Pi.le_def]

/-- **SDP Rank Specialization**: for any real symmetric matrix `X`, its hyperbolic rank with
respect to `symmDetPoly n` in direction `symmIdCoords n` equals the matrix rank `X.rank`. -/
theorem hpRank_symmDetPoly_eq_rank {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) :
    hpRank (symmDetPoly n) (symmIdCoords n) (symmCoordsEquiv n ⟨X, hX⟩) = X.rank := by
  have hH : X.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hX
  rw [hpRank_eq_countP_eigenvalues_ne_zero (isHyperbolicInDir_symmDetPoly n),
    hpEigenvalues_symmDetPoly hX, hH.rank_eq_card_non_zero_eigs, Multiset.countP_map,
    Fintype.card_subtype]
  simp [Finset.card_def, Finset.filter_val]

/-! ### 5. Canonical Special Case III: Homogeneous Lorentz Product & Inhomogeneity Witness -/

/-- **Inhomogeneity Witness**: if an inhomogeneous second-order cone shift $b_1 = 1$ is substituted
directly into $p_1(x, y) = y^2 - (0 \cdot x + 1)^2 = y^2 - 1$ on $\mathbb{R}^2$ instead of
introducing homogeneous Lorentz block coordinates, the resulting polynomial is neither homogeneous
of any degree `d` nor nonzero at the direction $e = (0, 1)$. -/
theorem inhomogeneous_socp_poly_counterexample :
    let p₁ : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1 ^ 2 - 1
    let e : Fin 2 → ℝ := ![0, 1]
    (¬ ∃ d : ℕ, p₁.IsHomogeneous d) ∧ MvPolynomial.eval e p₁ = 0 := by
  intro p₁ e
  refine ⟨?_, by simp [p₁, e]⟩
  rintro ⟨d, hd⟩
  have hev0 := eval_smul_of_isHomogeneous hd 0 e
  have hlhs : MvPolynomial.eval ((0 : ℝ) • e) p₁ = -1 := by simp [p₁, e]
  have hrhs : MvPolynomial.eval e p₁ = 0 := by simp [p₁, e]
  rw [hlhs, hrhs, mul_zero] at hev0
  norm_num at hev0

/-- Single-block Lorentz quadratic polynomial $y_i^2 - \sum_{j=1}^{m_i} u_{i,j}^2$ on the disjoint
union of Lorentz blocks `Σ i : Fin k, Option (Fin (ms i))`, where `⟨i, none⟩` represents $y_i$ and
`⟨i, some j⟩` represents $u_{i,j}$. -/
noncomputable def lorentzBlockPoly {k : ℕ} (ms : Fin k → ℕ) (i : Fin k) :
    MvPolynomial (Σ i : Fin k, Option (Fin (ms i))) ℝ :=
  MvPolynomial.X ⟨i, none⟩ ^ 2 - ∑ j : Fin (ms i), MvPolynomial.X ⟨i, some j⟩ ^ 2

/-- Homogeneous degree-`2 * k` Lorentz-product polynomial
$p(z) = \prod_{i=1}^k \bigl(y_i^2 - \sum_{j=1}^{m_i} u_{i,j}^2\bigr)$. -/
noncomputable def lorentzProdPoly {k : ℕ} (ms : Fin k → ℕ) :
    MvPolynomial (Σ i : Fin k, Option (Fin (ms i))) ℝ :=
  ∏ i : Fin k, lorentzBlockPoly ms i

/-- Definitional unfolding of `lorentzProdPoly`. -/
theorem lorentzProdPoly_def {k : ℕ} (ms : Fin k → ℕ) :
    lorentzProdPoly ms =
      ∏ i : Fin k,
        (MvPolynomial.X ⟨i, none⟩ ^ 2 - ∑ j : Fin (ms i), MvPolynomial.X ⟨i, some j⟩ ^ 2) := rfl

/-- Canonical hyperbolicity direction for `lorentzProdPoly ms`, equal to `1` on each scalar slot
`⟨i, none⟩` ($y_i$) and `0` on each vector slot `⟨i, some j⟩` ($u_{i,j}$). -/
def lorentzDir {k : ℕ} (ms : Fin k → ℕ) : (Σ i : Fin k, Option (Fin (ms i))) → ℝ
  | ⟨_, none⟩ => 1
  | ⟨_, some _⟩ => 0

/-- Evaluation of `lorentzDir ms` on scalar slots. -/
@[simp, grind =]
theorem lorentzDir_none {k : ℕ} (ms : Fin k → ℕ) (i : Fin k) : lorentzDir ms ⟨i, none⟩ = 1 := rfl

/-- Evaluation of `lorentzDir ms` on vector slots. -/
@[simp, grind =]
theorem lorentzDir_some {k : ℕ} (ms : Fin k → ℕ) (i : Fin k) (j : Fin (ms i)) :
    lorentzDir ms ⟨i, some j⟩ = 0 := rfl

private lemma norm_sq_lorentz_slice {m : ℕ} (u : Fin m → ℝ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = ∑ j : Fin m, u j ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]

private lemma hpCharPoly_lorentzBlockPoly {k : ℕ} (ms : Fin k → ℕ) (i : Fin k)
    (z : (Σ i : Fin k, Option (Fin (ms i))) → ℝ) :
    let y := z ⟨i, none⟩
    let r := ‖WithLp.toLp 2 (fun j : Fin (ms i) ↦ z ⟨i, some j⟩)‖
    hpCharPoly (lorentzBlockPoly ms i) (lorentzDir ms) z =
      (Polynomial.X - Polynomial.C (y - r)) * (Polynomial.X - Polynomial.C (y + r)) := by
  intro y r
  have hr2 : r ^ 2 = ∑ j : Fin (ms i), z ⟨i, some j⟩ ^ 2 :=
    norm_sq_lorentz_slice (fun j ↦ z ⟨i, some j⟩)
  refine eq_of_forall_eval_eq _ _ fun t ↦ ?_
  simp only [eval_hpCharPoly, lorentzBlockPoly, map_sub, map_pow, map_sum,
    MvPolynomial.eval_X, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lorentzDir_none,
    lorentzDir_some, mul_one, mul_zero, sub_zero, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, y, ← hr2]
  ring

private lemma isHyperbolicInDir_lorentzBlockPoly {k : ℕ} (ms : Fin k → ℕ) (i : Fin k) :
    IsHyperbolicInDir (lorentzBlockPoly ms i) 2 (lorentzDir ms) := by
  refine ⟨?_, ?_, fun z ↦ ?_⟩
  · have hhead :
        (MvPolynomial.X ⟨i, none⟩ ^ 2 :
          MvPolynomial (Σ i : Fin k, Option (Fin (ms i))) ℝ).IsHomogeneous 2 := by
      simpa using (MvPolynomial.isHomogeneous_X ℝ
        (⟨i, none⟩ : Σ i : Fin k, Option (Fin (ms i)))).pow 2
    refine hhead.sub (MvPolynomial.IsHomogeneous.sum _ _ 2 fun j _ ↦ ?_)
    simpa using (MvPolynomial.isHomogeneous_X ℝ
      (⟨i, some j⟩ : Σ i : Fin k, Option (Fin (ms i)))).pow 2
  · have hev : MvPolynomial.eval (lorentzDir ms) (lorentzBlockPoly ms i) = 1 := by
      rw [lorentzBlockPoly, map_sub, map_pow, MvPolynomial.eval_X, lorentzDir_none, map_sum]
      have h0 : (∑ j : Fin (ms i),
          MvPolynomial.eval (lorentzDir ms) (MvPolynomial.X ⟨i, some j⟩ ^ 2)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [map_pow, MvPolynomial.eval_X, lorentzDir_some]; norm_num
      rw [h0]; norm_num
    rw [hev]; exact one_ne_zero
  · rw [hpCharPoly_lorentzBlockPoly ms i z]
    exact (Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)

/-- **Lorentz-Product Hyperbolicity**: `lorentzProdPoly ms` is hyperbolic of degree `2 * k` in
direction `lorentzDir ms`. -/
theorem isHyperbolicInDir_lorentzProdPoly {k : ℕ} (ms : Fin k → ℕ) :
    IsHyperbolicInDir (lorentzProdPoly ms) (2 * k) (lorentzDir ms) := by
  have hprod := IsHyperbolicInDir.finsetProd (Finset.univ : Finset (Fin k))
    (fun i : Fin k ↦ lorentzBlockPoly ms i) (fun _ ↦ 2) (lorentzDir ms)
    (fun i _ ↦ isHyperbolicInDir_lorentzBlockPoly ms i)
  have hdeg : (∑ _i : Fin k, 2) = 2 * k := by simp [Nat.mul_comm]
  rwa [hdeg] at hprod

private lemma hpEigenvalues_lorentzBlockPoly {k : ℕ} (ms : Fin k → ℕ) (i : Fin k)
    (z : (Σ i : Fin k, Option (Fin (ms i))) → ℝ) :
    let y := z ⟨i, none⟩
    let r := ‖WithLp.toLp 2 (fun j : Fin (ms i) ↦ z ⟨i, some j⟩)‖
    hpEigenvalues (lorentzBlockPoly ms i) (lorentzDir ms) z = {y - r, y + r} := by
  intro y r
  rw [hpEigenvalues, hpCharPoly_lorentzBlockPoly ms i z,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

/-- **Lorentz Cone Characterization**: `z` lies in the closed hyperbolic cone of
`lorentzProdPoly ms` in direction `lorentzDir ms` if and only if every block satisfies the
second-order cone inequality
$\|(z_{\langle i, \mathrm{some}\, j\rangle})_j\|_2 \le z_{\langle i, \mathrm{none}\rangle}$. -/
@[grind =]
theorem mem_hyperbolicConeClosed_lorentzProdPoly_iff {k : ℕ} (ms : Fin k → ℕ)
    (z : (Σ i : Fin k, Option (Fin (ms i))) → ℝ) :
    z ∈ hyperbolicConeClosed (lorentzProdPoly ms) (lorentzDir ms) ↔
      ∀ i : Fin k, ‖WithLp.toLp 2 (fun j : Fin (ms i) ↦ z ⟨i, some j⟩)‖ ≤ z ⟨i, none⟩ := by
  rw [mem_hyperbolicConeClosed_iff, lorentzProdPoly,
    hpEigenvalues_finsetProd Finset.univ _ (fun _ ↦ 2)
      (fun i _ ↦ isHyperbolicInDir_lorentzBlockPoly ms i) z]
  simp only [Multiset.mem_bind, Finset.mem_val, Finset.mem_univ, true_and, forall_exists_index]
  constructor
  · intro hz i
    set r := ‖WithLp.toLp 2 (fun j : Fin (ms i) ↦ z ⟨i, some j⟩)‖
    have hmem : z ⟨i, none⟩ - r ∈ hpEigenvalues (lorentzBlockPoly ms i) (lorentzDir ms) z := by
      rw [hpEigenvalues_lorentzBlockPoly]; exact Multiset.mem_cons_self _ _
    linarith [hz (z ⟨i, none⟩ - r) i hmem]
  · intro hz lam i hlam
    rw [hpEigenvalues_lorentzBlockPoly] at hlam
    set r := ‖WithLp.toLp 2 (fun j : Fin (ms i) ↦ z ⟨i, some j⟩)‖
    have hr_nonneg : 0 ≤ r := norm_nonneg _
    have hri : r ≤ z ⟨i, none⟩ := hz i
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hlam
    rcases hlam with rfl | rfl <;> linarith

private lemma hpRank_lorentzBlockPoly {k : ℕ} (ms : Fin k → ℕ) (i : Fin k)
    {z : (Σ i : Fin k, Option (Fin (ms i))) → ℝ}
    (hz : ‖WithLp.toLp 2 (fun j : Fin (ms i) ↦ z ⟨i, some j⟩)‖ ≤ z ⟨i, none⟩) :
    let y := z ⟨i, none⟩
    let r := ‖WithLp.toLp 2 (fun j : Fin (ms i) ↦ z ⟨i, some j⟩)‖
    hpRank (lorentzBlockPoly ms i) (lorentzDir ms) z =
      (if r = y then 0 else 1) + (if r = 0 ∧ y = 0 then 0 else 1) := by
  intro y r
  rw [hpRank_eq_countP_eigenvalues_ne_zero (isHyperbolicInDir_lorentzBlockPoly ms i) z]
  have heig : hpEigenvalues (lorentzBlockPoly ms i) (lorentzDir ms) z =
      (y - r) ::ₘ (y + r) ::ₘ 0 := hpEigenvalues_lorentzBlockPoly ms i z
  rw [heig, Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_zero, zero_add]
  have hr_nonneg : 0 ≤ r := norm_nonneg _
  have ht1 : (if decide (y - r ≠ 0) = true then 1 else 0) = if r = y then 0 else 1 := by
    simp only [decide_eq_true_eq]
    by_cases h : r = y
    · simp [h]
    · have hm : y - r ≠ 0 := fun h0 ↦ h (by linarith)
      simp [h, hm]
  have ht2 : (if decide (y + r ≠ 0) = true then 1 else 0) = if r = 0 ∧ y = 0 then 0 else 1 := by
    simp only [decide_eq_true_eq]
    by_cases h : r = 0 ∧ y = 0
    · simp [h]
    · have hm : y + r ≠ 0 := fun h0 ↦ h ⟨by linarith, by linarith⟩
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hm hn), ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]
  rw [ht1, ht2, Nat.add_comm]

/-- **Closed-Form Lorentz Rank Formula**: for any `z` in the closed Lorentz-product cone
`hyperbolicConeClosed (lorentzProdPoly ms) (lorentzDir ms)`, its hyperbolic rank equals
`2 * k - s(z) - e(z)`, where `s(z)` is the number of blocks at cone-boundary equality
`‖u_i‖ = y_i` and `e(z)` is the number of blocks where both `‖u_i‖ = 0` and `y_i = 0`. -/
theorem hpRank_lorentzProdPoly {k : ℕ} (ms : Fin k → ℕ)
    {z : (Σ i : Fin k, Option (Fin (ms i))) → ℝ}
    (hz : z ∈ hyperbolicConeClosed (lorentzProdPoly ms) (lorentzDir ms)) :
    hpRank (lorentzProdPoly ms) (lorentzDir ms) z =
      2 * k -
        (Finset.univ.filter fun i : Fin k ↦
          ‖WithLp.toLp 2 (fun j : Fin (ms i) ↦ z ⟨i, some j⟩)‖ = z ⟨i, none⟩).card -
        (Finset.univ.filter fun i : Fin k ↦
          ‖WithLp.toLp 2 (fun j : Fin (ms i) ↦ z ⟨i, some j⟩)‖ = 0 ∧ z ⟨i, none⟩ = 0).card := by
  have hz_cone := (mem_hyperbolicConeClosed_lorentzProdPoly_iff ms z).mp hz
  rw [lorentzProdPoly, hpRank_finsetProd Finset.univ _
    (fun i _ ↦ (isHyperbolicInDir_lorentzBlockPoly ms i).2.1) z]
  have hcomp : ∀ P : Fin k → Prop, [DecidablePred P] →
      (∑ i : Fin k, if P i then 0 else 1) + (Finset.univ.filter P).card = k := by
    intro P _
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ i : Fin k, (if P i then 0 else 1) + (if P i then 1 else 0) = 1 :=
      fun _ ↦ by split_ifs <;> omega
    calc
      (∑ i : Fin k, ((if P i then 0 else 1) + if P i then 1 else 0))
          = ∑ _i : Fin k, 1 := Finset.sum_congr rfl fun i _ ↦ h1 i
      _ = k := by simp
  have hsum : (∑ i : Fin k, hpRank (lorentzBlockPoly ms i) (lorentzDir ms) z) =
      (∑ i : Fin k,
        if ‖WithLp.toLp 2 (fun j : Fin (ms i) ↦ z ⟨i, some j⟩)‖ = z ⟨i, none⟩ then 0 else 1) +
      (∑ i : Fin k,
        if ‖WithLp.toLp 2 (fun j : Fin (ms i) ↦ z ⟨i, some j⟩)‖ = 0 ∧ z ⟨i, none⟩ = 0
        then 0 else 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hpRank_lorentzBlockPoly ms i (hz_cone i)
  have hS := hcomp (fun i : Fin k ↦
    ‖WithLp.toLp 2 (fun j : Fin (ms i) ↦ z ⟨i, some j⟩)‖ = z ⟨i, none⟩)
  have hE := hcomp (fun i : Fin k ↦
    ‖WithLp.toLp 2 (fun j : Fin (ms i) ↦ z ⟨i, some j⟩)‖ = 0 ∧ z ⟨i, none⟩ = 0)
  rw [hsum]; omega

end Papers.arxiv_2207_11299
