module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio Pita-Ruiz, "On bi-variate
   poly-Bernoulli polynomials", arXiv:2211.09278, https://arxiv.org/abs/2211.09278, DOI:
   https://doi.org/10.46298/cm.10327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2211_09278.PolyBernoulliBivar

import PaperLib.Algebra.Polynomial.FiniteDifference
import PaperLib.NumberTheory.BernoulliPolynomial.SunDuality
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Polynomial Identity Transfer and Univariate Poly-Bernoulli Identities

This module formalizes the first part of Section 3 of Claudio Pita-Ruiz, *On bi-variate
poly-Bernoulli polynomials* (`arXiv:2211.09278v1`), developing the $R$-linear umbral transfer
theorem (`Theorem \ref{Th1}`), its Hasse-derivative and Stirling-expansion proof, its $k = 1$
Bernoulli specialization, its two-variable umbral counterpart, and the univariate addition,
symmetry, and forward-difference identities over arbitrary commutative $\mathbb{Q}$-algebras $R$.

## Main declarations

- `Papers.arxiv_2211_09278.polyBernoulliUmbral`,
  `Papers.arxiv_2211_09278.polyBernoulliShiftOp`,
  `Papers.arxiv_2211_09278.sum_choose_pow_sub_eq_of_polynomial_eq`,
  `Papers.arxiv_2211_09278.polyBernoulli_poly_of_polynomial_eq`,
  `Papers.arxiv_2211_09278.polyBernoulli_of_polynomial_eq`,
  `Papers.arxiv_2211_09278.polyBernoulli_of_forall_eval_eq`,
  `Papers.arxiv_2211_09278.polyBernoulli_of_infinite_eval_eq`: $R$-linear umbral evaluation and
  polynomial shift operators on $R[X]$, Hasse-derivative coefficient transfer, and univariate
  polynomial identity transfer proved via generalized Stirling expansions.
- `Papers.arxiv_2211_09278.bernoulli_of_polynomial_eq`,
  `Papers.arxiv_2211_09278.bernoulli_of_forall_eval_eq`: classical $k = 1$ Bernoulli polynomial
  identity transfer.
- `Papers.arxiv_2211_09278.polyBernoulliBivarUmbral`,
  `Papers.arxiv_2211_09278.bivarPolyBernoulli_of_mvPolynomial_eq`,
  `Papers.arxiv_2211_09278.bivarPolyBernoulli_of_forall_eval_eq`,
  `Papers.arxiv_2211_09278.bivarPolyBernoulli_transfer_sub_range`: bivariate $R$-linear umbral
  functional on $\mathrm{MvPolynomial}\,(\mathrm{Fin}\,2)\,R$ and two-variable identity transfer.
- `Papers.arxiv_2211_09278.polyBernoulliUni_add_via_transfer`,
  `Papers.arxiv_2211_09278.sum_choose_pow_mul_polyBernoulliNum`,
  `Papers.arxiv_2211_09278.sum_choose_polyBernoulliUni_mul_num`,
  `Papers.arxiv_2211_09278.sum_choose_polyBernoulliUni_mul_num_symm`,
  `Papers.arxiv_2211_09278.sum_choose_polyBernoulliUni_add_one_mul_bernoulli`,
  `Papers.arxiv_2211_09278.sum_choose_sub_polyBernoulliUni_mul_bernoulli_succ`,
  `Papers.arxiv_2211_09278.sum_choose_sub_polyBernoulliUni_mul_bernoulli`: univariate addition,
  symmetry, and forward-difference binomial identities.

## Source correspondence

Source: `CiM_760_Pita_Ruiz.tex` (`arXiv:2211.09278v1`, Sec. 3,
lines 386--470):
- `Theorem \ref{Th1}`, `\eqref{3.1}`--`\eqref{3.2}`, and proof (L405--427):
  `sum_choose_pow_sub_eq_of_polynomial_eq`, `polyBernoulliUmbral`, `polyBernoulliShiftOp`,
  `polyBernoulli_poly_of_polynomial_eq`, `polyBernoulli_of_polynomial_eq`,
  `polyBernoulli_of_forall_eval_eq`, `polyBernoulli_of_infinite_eval_eq`,
  `bivarPolyBernoulli_of_mvPolynomial_eq`, `bivarPolyBernoulli_of_forall_eval_eq`,
  `bivarPolyBernoulli_transfer_sub_range`.
- Remark on $k = 1$ (L429--433): `bernoulli_of_polynomial_eq`, `bernoulli_of_forall_eval_eq`.
- `\eqref{3.3}`--`\eqref{3.8}`: `polyBernoulliUni_add_via_transfer`,
  `sum_choose_pow_mul_polyBernoulliNum`, `sum_choose_polyBernoulliUni_mul_num`,
  `sum_choose_polyBernoulliUni_mul_num_symm`, `sum_choose_polyBernoulliUni_add_one_mul_bernoulli`,
  `sum_choose_sub_polyBernoulliUni_mul_bernoulli_succ`,
  `sum_choose_sub_polyBernoulliUni_mul_bernoulli`.

## Formalization Notes

None.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2211_09278

/-! ### Helper Lemmas -/

section Helpers

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma eq_of_factorial_mul_eq (k : ℕ) {x y : R}
    (h : (k.factorial : R) * x = (k.factorial : R) * y) : x = y := by
  have hinv : algebraMap ℚ R (1 / (k.factorial : ℚ)) * (k.factorial : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one]
  have h' := congrArg (algebraMap ℚ R (1 / (k.factorial : ℚ)) * ·) h
  rwa [← mul_assoc, ← mul_assoc, hinv, one_mul, one_mul] at h'

private lemma poly_eq_zero_of_eval_nat_eq_zero {F : R[X]}
    (hF : ∀ m : ℕ, F.eval (m : R) = 0) : F = 0 := by
  by_contra hne
  have hlead := Polynomial.leadingCoeff_ne_zero.mpr hne
  have hdiff := (Polynomial.backwardDiff_iter_natDegree_eval F (F.natDegree : R)).symm
  have hzero : (backwardDiff (1 : R))^[F.natDegree] F.eval (F.natDegree : R) = 0 := by
    rw [backwardDiff_iter_eq_sum_range_ring]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [mul_one, ← Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
        hF (F.natDegree - j), mul_zero]
  rw [hzero] at hdiff
  exact hlead (eq_of_factorial_mul_eq F.natDegree (by simpa using hdiff))

private lemma mvPoly_eq_zero_of_eval_nat_eq_zero {F : MvPolynomial (Fin 2) R}
    (hF : ∀ m₁ m₂ : ℕ, MvPolynomial.aeval ![(m₁ : R), (m₂ : R)] F = 0) : F = 0 := by
  have hvar1 : ∀ m₂ : ℕ,
      MvPolynomial.aeval (R := R) ![(Polynomial.X : R[X]), Polynomial.C (m₂ : R)] F = 0 :=
    fun m₂ ↦ poly_eq_zero_of_eval_nat_eq_zero fun m₁ ↦ by
      have hcomp :
          (Polynomial.evalRingHom (m₁ : R)).comp (MvPolynomial.aeval (R := R)
              ![(Polynomial.X : R[X]), Polynomial.C (m₂ : R)]).toRingHom =
            (MvPolynomial.aeval (R := R) ![(m₁ : R), (m₂ : R)]).toRingHom := by
        apply MvPolynomial.ringHom_ext <;> intro i
        · simp
        · fin_cases i <;> simp
      have hpt := RingHom.congr_fun hcomp F
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, Polynomial.coe_evalRingHom] at hpt
      exact hpt.trans (hF m₁ m₂)
  ext d
  let S : Finset (Fin 2 →₀ ℕ) := F.support.filter (fun e ↦ e 0 = d 0)
  let G : R[X] := ∑ e ∈ S, C (F.coeff e) * (X : R[X]) ^ (e 1)
  have hGeval : ∀ y : R, G.eval y =
      (MvPolynomial.aeval (R := R) ![(Polynomial.X : R[X]), Polynomial.C y] F).coeff (d 0) := by
    intro y
    have hFsum := congrArg
      (fun p ↦ (MvPolynomial.aeval (R := R) ![(Polynomial.X : R[X]), Polynomial.C y] p).coeff
        (d 0))
      (MvPolynomial.as_sum F)
    rw [hFsum, map_sum, Polynomial.finsetSum_coeff, Polynomial.eval_finsetSum]
    simp only [S, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hmon : MvPolynomial.aeval (R := R) ![(Polynomial.X : R[X]), Polynomial.C y]
        (MvPolynomial.monomial e (F.coeff e)) =
          C (F.coeff e * y ^ (e 1)) * (X : R[X]) ^ (e 0) := by
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_finsuppProd,
        Finsupp.prod_of_support_subset e (Finset.subset_univ _) _ (fun _ _ ↦ by simp),
        Fin.prod_univ_two]
      simp only [map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Polynomial.algebraMap_eq, C_mul]
      ring
    rw [hmon, Polynomial.coeff_C_mul_X_pow]
    by_cases he : e 0 = d 0
    · simp [he]
    · simp [he, Ne.symm he]
  have hGcoeff := congrArg (fun p : R[X] ↦ p.coeff (d 1))
    (poly_eq_zero_of_eval_nat_eq_zero fun m₂ ↦ by rw [hGeval (m₂ : R), hvar1 m₂, coeff_zero])
  rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hGcoeff
  have hsum_single : (∑ e ∈ S, (C (F.coeff e) * (X : R[X]) ^ (e 1)).coeff (d 1)) = F.coeff d := by
    refine (Finset.sum_eq_single d ?_ ?_).trans (by simp)
    · intro e he hne
      rw [Polynomial.coeff_C_mul_X_pow]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (by
        ext i; fin_cases i
        · exact (Finset.mem_filter.mp he).2
        · exact h.symm) hne
    · intro hdmem
      have h0 := MvPolynomial.notMem_support_iff.mp fun hs ↦ hdmem (Finset.mem_filter.mpr ⟨hs, rfl⟩)
      rw [h0, map_zero, zero_mul, Polynomial.coeff_zero]
  rwa [hsum_single] at hGcoeff

omit [Algebra ℚ R] in
private lemma choose_mul_add_one_eq_succ {n j : ℕ} :
    ((n + 1).choose (j + 1) : R) * ((j + 1 : ℕ) : R) = ((n + 1 : ℕ) : R) * (n.choose j : R) := by
  simpa only [Nat.cast_mul] using
    congrArg (Nat.cast (R := R)) (Nat.add_one_mul_choose_eq n j).symm

private lemma polyBernoulliUni_C (k : ℤ) (r : ℕ) (y : R) :
    polyBernoulliUni k r (C y : R[X]) = C (polyBernoulliUni k r y) := by
  have h := (map_polyBernoulliUni (IsScalarTower.toAlgHom ℚ R R[X]) k r y).symm
  rwa [IsScalarTower.toAlgHom_apply, Polynomial.algebraMap_eq] at h

private lemma aeval_polyBernoulliUniPoly_X (k : ℤ) (r : ℕ) :
    Polynomial.aeval (X : R[X]) (polyBernoulliUniPoly k r) =
      (polyBernoulliUniPoly k r).map (algebraMap ℚ R) := by
  rw [Polynomial.aeval_def, IsScalarTower.algebraMap_eq ℚ R R[X], Polynomial.algebraMap_eq,
    ← Polynomial.eval₂_map, Polynomial.eval₂_C_X]

private lemma polyBernoulliUniPoly_map_comp_X_add_C (k : ℤ) (α : R) (r : ℕ) :
    ((polyBernoulliUniPoly k r).map (algebraMap ℚ R)).comp (X + C α) =
      polyBernoulliUni k r (X + C α) := by
  rw [← aeval_polyBernoulliUniPoly, Polynomial.aeval_def,
    IsScalarTower.algebraMap_eq ℚ R R[X], Polynomial.algebraMap_eq, ← Polynomial.eval₂_map]
  rfl

omit [Algebra ℚ R] in
private lemma eval_hasseDeriv_X_add_C_pow (j r : ℕ) (α x : R) :
    (Polynomial.hasseDeriv j ((X + C α : R[X]) ^ r)).eval x =
      (r.choose j : R) * (x + α) ^ (r - j) := by
  rw [← Polynomial.taylor_coeff, ← Polynomial.taylor_X_pow, Polynomial.taylor_taylor,
    Polynomial.taylor_X_pow, Polynomial.coeff_X_add_C_pow, mul_comm]

private lemma sum_mul_polyBernoulliUni_eq_stirling_double_sum
    (n : ℕ) (c : ℕ → R) (γ : R) (k : ℤ) :
    ∑ r ∈ Finset.range (n + 1), c r * polyBernoulliUni k r γ =
      ∑ l ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (∑ r ∈ Finset.range (n + 1), (r.choose j : R) * c r * γ ^ (r - j)) *
          (Nat.stirlingSecond j l : R) * (-1 : R) ^ l * (l.factorial : R) *
          algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k)) := by
  have hterm : ∀ r ∈ Finset.range (n + 1),
      c r * polyBernoulliUni k r γ =
        ∑ l ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          ((r.choose j : R) * c r * γ ^ (r - j)) *
            (Nat.stirlingSecond j l : R) * (-1 : R) ^ l * (l.factorial : R) *
            algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k)) := by
    intro r hr
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [polyBernoulliUni_def]
    have hext_l :
        ∑ l ∈ Finset.range (r + 1),
            uniGenStirlingSecond (1 : R) γ r l * (-1 : R) ^ l * (l.factorial : R) *
              algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k)) =
          ∑ l ∈ Finset.range (n + 1),
            uniGenStirlingSecond (1 : R) γ r l * (-1 : R) ^ l * (l.factorial : R) *
              algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k)) := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hlr ↦ ?_
      have hrl : r < l := by simp only [Finset.mem_range, not_lt] at hlr; omega
      rw [uniGenStirlingSecond_eq_zero_of_lt hrl, zero_mul, zero_mul, zero_mul]
    rw [hext_l, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have huni :
        uniGenStirlingSecond (1 : R) γ r l =
          ∑ j ∈ Finset.range (n + 1),
            (r.choose j : R) * γ ^ (r - j) * (Nat.stirlingSecond j l : R) := by
      rw [uniGenStirlingSecond_def, genStirlingSecond_eq_sum_stirlingSecond]
      have hsimp :
          ∑ j ∈ Finset.range (r + 1), ∑ j₂ ∈ Finset.range (0 + 1),
              (r.choose j : R) * (Nat.choose 0 j₂ : R) * γ ^ (r - j) * (0 : R) ^ (0 - j₂) *
                (Nat.stirlingSecond (j + j₂) l : R) =
            ∑ j ∈ Finset.range (r + 1),
              (r.choose j : R) * γ ^ (r - j) * (Nat.stirlingSecond j l : R) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_range_one]
        simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero, pow_zero, add_zero]
      rw [hsimp]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hjr ↦ ?_
      have hrj : r < j := by simp only [Finset.mem_range, not_lt] at hjr; omega
      rw [Nat.choose_eq_zero_of_lt hrj, Nat.cast_zero, zero_mul, zero_mul]
    rw [huni]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [Finset.sum_mul]

end Helpers

/-! ### Univariate Umbral Transfer and Theorem `Th1` -/

section UnivariateTransfer

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The $R$-linear poly-Bernoulli umbral evaluation functional
$\mathcal{L}_{B^{(k)}} : R[X] \to R$, sending each basis monomial $X^r$ to $B_r^{(k)}$ in $R$.
-/
noncomputable def polyBernoulliUmbral (k : ℤ) : R[X] →ₗ[R] R :=
  Polynomial.lsum fun r : ℕ ↦ LinearMap.toSpanSingleton R R (algebraMap ℚ R (polyBernoulliNum k r))

/-- Definitional unfolding of `polyBernoulliUmbral`. -/
theorem polyBernoulliUmbral_def (k : ℤ) :
    polyBernoulliUmbral (R := R) k =
      Polynomial.lsum fun r : ℕ ↦
        LinearMap.toSpanSingleton R R (algebraMap ℚ R (polyBernoulliNum k r)) := by
  rfl

/-- Evaluating `polyBernoulliUmbral k` on $c X^r$ yields $c B_r^{(k)}$ in $R$. -/
@[simp, grind =]
theorem polyBernoulliUmbral_monomial (k : ℤ) (r : ℕ) (c : R) :
    polyBernoulliUmbral k (monomial r c) = c * algebraMap ℚ R (polyBernoulliNum k r) := by
  simp [polyBernoulliUmbral, smul_eq_mul]

/-- Evaluating `polyBernoulliUmbral k` on $X^r \in R[X]$ yields $B_r^{(k)}$ in $R$. -/
@[simp, grind =]
theorem polyBernoulliUmbral_X_pow (k : ℤ) (r : ℕ) :
    polyBernoulliUmbral k (X ^ r : R[X]) = algebraMap ℚ R (polyBernoulliNum k r) := by
  rw [← monomial_one_right_eq_X_pow, polyBernoulliUmbral_monomial, one_mul]

/-- Evaluating `polyBernoulliUmbral k` on $X \in R[X]$ yields $B_1^{(k)}$ in $R$. -/
@[simp, grind =]
theorem polyBernoulliUmbral_X (k : ℤ) :
    polyBernoulliUmbral k (X : R[X]) = algebraMap ℚ R (polyBernoulliNum k 1) := by
  simpa using polyBernoulliUmbral_X_pow (R := R) k 1

/-- Evaluating `polyBernoulliUmbral k` on a constant polynomial $C(c)$ returns $c$. -/
@[simp, grind =]
theorem polyBernoulliUmbral_C (k : ℤ) (c : R) : polyBernoulliUmbral k (C c) = c := by
  rw [← monomial_zero_left, polyBernoulliUmbral_monomial, polyBernoulliNum_zero_right, map_one,
    mul_one]

/-- Evaluating `polyBernoulliUmbral k` on $1 \in R[X]$ returns $1 \in R$. -/
@[simp, grind =]
theorem polyBernoulliUmbral_one (k : ℤ) : polyBernoulliUmbral k (1 : R[X]) = 1 :=
  polyBernoulliUmbral_C k 1

/-- Evaluating `polyBernoulliUmbral k` on $(X + x)^r \in R[X]$ yields $B_r^{(k)}(x)$. -/
@[simp, grind =]
theorem polyBernoulliUmbral_X_add_C_pow (k : ℤ) (x : R) (r : ℕ) :
    polyBernoulliUmbral k ((X + C x) ^ r) = polyBernoulliUni k r x := by
  rw [add_pow, map_sum, polyBernoulliUni_eq_sum_polyBernoulliNum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← C_pow, ← C_eq_natCast, mul_assoc, mul_comm (X ^ j), ← C_mul, C_mul_X_pow_eq_monomial,
    polyBernoulliUmbral_monomial]
  ring

/-- Evaluating `polyBernoulliUmbral k` on $(x + X)^r \in R[X]$ yields $B_r^{(k)}(x)$. -/
@[simp, grind =]
theorem polyBernoulliUmbral_C_add_X_pow (k : ℤ) (x : R) (r : ℕ) :
    polyBernoulliUmbral k ((C x + X) ^ r) = polyBernoulliUni k r x := by
  rw [add_comm (C x) X, polyBernoulliUmbral_X_add_C_pow]

/-- The $R$-linear poly-Bernoulli polynomial shift operator $R[X] \to R[X]$, sending each basis
monomial $X^r$ to $B_r^{(k)}(X) \in R[X]$. -/
noncomputable def polyBernoulliShiftOp (k : ℤ) : R[X] →ₗ[R] R[X] :=
  Polynomial.lsum fun r : ℕ ↦
    LinearMap.toSpanSingleton R R[X] ((polyBernoulliUniPoly k r).map (algebraMap ℚ R))

/-- Definitional unfolding of `polyBernoulliShiftOp`. -/
theorem polyBernoulliShiftOp_def (k : ℤ) :
    polyBernoulliShiftOp (R := R) k =
      Polynomial.lsum fun r : ℕ ↦
        LinearMap.toSpanSingleton R R[X] ((polyBernoulliUniPoly k r).map (algebraMap ℚ R)) := by
  rfl

/-- Action of `polyBernoulliShiftOp k` on $c X^r$. -/
@[simp, grind =]
theorem polyBernoulliShiftOp_monomial (k : ℤ) (r : ℕ) (c : R) :
    polyBernoulliShiftOp k (monomial r c) =
      C c * (polyBernoulliUniPoly k r).map (algebraMap ℚ R) := by
  simp [polyBernoulliShiftOp, smul_eq_C_mul]

/-- Action of `polyBernoulliShiftOp k` on $X^r$. -/
@[simp, grind =]
theorem polyBernoulliShiftOp_X_pow (k : ℤ) (r : ℕ) :
    polyBernoulliShiftOp k (X ^ r : R[X]) = (polyBernoulliUniPoly k r).map (algebraMap ℚ R) := by
  rw [← monomial_one_right_eq_X_pow, polyBernoulliShiftOp_monomial, C_1, one_mul]

/-- Action of `polyBernoulliShiftOp k` on $X$. -/
@[simp, grind =]
theorem polyBernoulliShiftOp_X (k : ℤ) :
    polyBernoulliShiftOp k (X : R[X]) = (polyBernoulliUniPoly k 1).map (algebraMap ℚ R) := by
  simpa using polyBernoulliShiftOp_X_pow (R := R) k 1

/-- Action of `polyBernoulliShiftOp k` on a constant polynomial $C(c)$. -/
@[simp, grind =]
theorem polyBernoulliShiftOp_C (k : ℤ) (c : R) : polyBernoulliShiftOp k (C c) = C c := by
  rw [← monomial_zero_left, polyBernoulliShiftOp_monomial, polyBernoulliUniPoly_def]; simp

/-- Action of `polyBernoulliShiftOp k` on $1$. -/
@[simp, grind =]
theorem polyBernoulliShiftOp_one (k : ℤ) : polyBernoulliShiftOp k (1 : R[X]) = 1 :=
  polyBernoulliShiftOp_C k 1

/-- Action of `polyBernoulliShiftOp k` on $(X + \alpha)^r$ in $R[X]$. -/
@[simp, grind =]
theorem polyBernoulliShiftOp_X_add_C_pow (k : ℤ) (α : R) (r : ℕ) :
    polyBernoulliShiftOp k ((X + C α) ^ r) =
      ((polyBernoulliUniPoly k r).map (algebraMap ℚ R)).comp (X + C α) := by
  rw [add_pow, map_sum, polyBernoulliUniPoly_map_comp_X_add_C, polyBernoulliUni_add k r (X + C α) X]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← C_pow, ← C_eq_natCast, mul_assoc, mul_comm (X ^ j), ← C_mul, C_mul_X_pow_eq_monomial,
    polyBernoulliShiftOp_monomial, add_sub_cancel_left, ← aeval_polyBernoulliUniPoly,
    aeval_polyBernoulliUniPoly_X, C_mul, C_pow, C_eq_natCast]
  ring

/-- Evaluating `polyBernoulliShiftOp k P` at $x$ equals applying `polyBernoulliUmbral k` to
$P(X + x)$. -/
theorem eval_polyBernoulliShiftOp (k : ℤ) (P : R[X]) (x : R) :
    (polyBernoulliShiftOp k P).eval x = polyBernoulliUmbral k (P.comp (X + C x)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, eval_add, add_comp, hp, hq]
  | monomial r c =>
    rw [polyBernoulliShiftOp_monomial, eval_mul, eval_C, eval_map, ← aeval_def,
      aeval_polyBernoulliUniPoly, ← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp,
      ← smul_eq_C_mul, LinearMap.map_smul, polyBernoulliUmbral_X_add_C_pow, smul_eq_mul]

/-- Evaluating `polyBernoulliShiftOp k ((X + C α)^r)` at $x$ yields $B_r^{(k)}(x + \alpha)$. -/
@[grind =]
theorem eval_polyBernoulliShiftOp_X_add_C_pow (k : ℤ) (α x : R) (r : ℕ) :
    (polyBernoulliShiftOp k ((X + C α) ^ r)).eval x = polyBernoulliUni k r (x + α) := by
  rw [polyBernoulliShiftOp_X_add_C_pow, eval_comp, eval_add, eval_X, eval_C, eval_map,
    ← aeval_def, aeval_polyBernoulliUniPoly]

/-- `Polynomial.aeval` version of `eval_polyBernoulliShiftOp_X_add_C_pow`. -/
@[grind =]
theorem aeval_polyBernoulliShiftOp_X_add_C_pow (k : ℤ) (α x : R) (r : ℕ) :
    Polynomial.aeval x (polyBernoulliShiftOp k ((X + C α) ^ r)) =
      polyBernoulliUni k r (x + α) := by
  rw [Polynomial.coe_aeval_eq_eval, eval_polyBernoulliShiftOp_X_add_C_pow]

omit [Algebra ℚ R] in
/-- Hasse-derivative transfer for shifted polynomial expansions: a polynomial identity
$\sum_{r=0}^n a_r (X + \alpha)^r = \sum_{r=0}^n b_r (X + \beta)^r$ in $R[X]$ implies
$\sum_{r=0}^n \binom{r}{j} a_r (x + \alpha)^{r - j} =
\sum_{r=0}^n \binom{r}{j} b_r (x + \beta)^{r - j}$ for every $j \in \mathbb{N}$ and $x \in R$. -/
theorem sum_choose_pow_sub_eq_of_polynomial_eq (n j : ℕ) (a b : ℕ → R) (α β : R)
    (h : (∑ r ∈ Finset.range (n + 1), C (a r) * (X + C α) ^ r : R[X]) =
      ∑ r ∈ Finset.range (n + 1), C (b r) * (X + C β) ^ r) (x : R) :
    ∑ r ∈ Finset.range (n + 1), (r.choose j : R) * a r * (x + α) ^ (r - j) =
      ∑ r ∈ Finset.range (n + 1), (r.choose j : R) * b r * (x + β) ^ (r - j) := by
  have hd := congrArg (fun P : R[X] ↦ (Polynomial.hasseDeriv j P).eval x) h
  have hexp : ∀ (c : ℕ → R) (γ : R),
      (Polynomial.hasseDeriv j
          (∑ r ∈ Finset.range (n + 1), C (c r) * (X + C γ) ^ r : R[X])).eval x =
        ∑ r ∈ Finset.range (n + 1), (r.choose j : R) * c r * (x + γ) ^ (r - j) := by
    intro c γ
    rw [map_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← smul_eq_C_mul, LinearMap.map_smul, smul_eq_C_mul, eval_mul, eval_C,
      eval_hasseDeriv_X_add_C_pow]
    ring
  rwa [hexp a α, hexp b β] at hd

/-- Polynomial transfer in $R[X]$: a polynomial identity
$\sum_{r=0}^n a_r (X + \alpha)^r = \sum_{r=0}^n b_r (X + \beta)^r$ implies
$\sum_{r=0}^n a_r B_r^{(k)}(X + \alpha) = \sum_{r=0}^n b_r B_r^{(k)}(X + \beta)$ in $R[X]$. -/
theorem polyBernoulli_poly_of_polynomial_eq (n : ℕ) (a b : ℕ → R) (α β : R)
    (h : (∑ r ∈ Finset.range (n + 1), C (a r) * (X + C α) ^ r : R[X]) =
      ∑ r ∈ Finset.range (n + 1), C (b r) * (X + C β) ^ r) (k : ℤ) :
    (∑ r ∈ Finset.range (n + 1),
        C (a r) * ((polyBernoulliUniPoly k r).map (algebraMap ℚ R)).comp (X + C α)) =
      ∑ r ∈ Finset.range (n + 1),
        C (b r) * ((polyBernoulliUniPoly k r).map (algebraMap ℚ R)).comp (X + C β) := by
  simpa only [map_sum, ← smul_eq_C_mul, LinearMap.map_smul, polyBernoulliShiftOp_X_add_C_pow] using
    congrArg (polyBernoulliShiftOp k) h

/-- Univariate umbral transfer: a polynomial identity
$\sum_{r=0}^n a_r (X + \alpha)^r = \sum_{r=0}^n b_r (X + \beta)^r$ in $R[X]$ implies
$\sum_{r=0}^n a_r B_r^{(k)}(x + \alpha) = \sum_{r=0}^n b_r B_r^{(k)}(x + \beta)$, proved via
generalized Stirling expansion and Hasse-derivative coefficient transfer. -/
theorem polyBernoulli_of_polynomial_eq (n : ℕ) (a b : ℕ → R) (α β : R)
    (h : (∑ r ∈ Finset.range (n + 1), C (a r) * (X + C α) ^ r : R[X]) =
      ∑ r ∈ Finset.range (n + 1), C (b r) * (X + C β) ^ r) (k : ℤ) (x : R) :
    ∑ r ∈ Finset.range (n + 1), a r * polyBernoulliUni k r (x + α) =
      ∑ r ∈ Finset.range (n + 1), b r * polyBernoulliUni k r (x + β) := by
  rw [sum_mul_polyBernoulliUni_eq_stirling_double_sum,
    sum_mul_polyBernoulliUni_eq_stirling_double_sum]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_choose_pow_sub_eq_of_polynomial_eq n j a b α β h x]

/-- Univariate umbral transfer from pointwise evaluation over $R$. -/
theorem polyBernoulli_of_forall_eval_eq (n : ℕ) (a b : ℕ → R) (α β : R)
    (h : ∀ x : R, ∑ r ∈ Finset.range (n + 1), a r * (x + α) ^ r =
      ∑ r ∈ Finset.range (n + 1), b r * (x + β) ^ r) (k : ℤ) (x : R) :
    ∑ r ∈ Finset.range (n + 1), a r * polyBernoulliUni k r (x + α) =
      ∑ r ∈ Finset.range (n + 1), b r * polyBernoulliUni k r (x + β) :=
  polyBernoulli_of_polynomial_eq n a b α β (sub_eq_zero.mp <| poly_eq_zero_of_eval_nat_eq_zero
    fun m ↦ by simp only [eval_sub, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add,
      eval_X, h (m : R), sub_self]) k x

/-- Univariate umbral transfer from equality on an infinite subset $S \subseteq R$ when $R$ is an
integral domain. -/
theorem polyBernoulli_of_infinite_eval_eq [IsDomain R] (n : ℕ) (a b : ℕ → R) (α β : R)
    {S : Set R} (hS : S.Infinite)
    (h : ∀ x ∈ S, ∑ r ∈ Finset.range (n + 1), a r * (x + α) ^ r =
      ∑ r ∈ Finset.range (n + 1), b r * (x + β) ^ r) (k : ℤ) (x : R) :
    ∑ r ∈ Finset.range (n + 1), a r * polyBernoulliUni k r (x + α) =
      ∑ r ∈ Finset.range (n + 1), b r * polyBernoulliUni k r (x + β) := by
  classical
  refine polyBernoulli_of_polynomial_eq n a b α β (sub_eq_zero.mp ?_) k x
  by_contra hne
  let F : R[X] := (∑ r ∈ Finset.range (n + 1), C (a r) * (X + C α) ^ r : R[X]) -
    ∑ r ∈ Finset.range (n + 1), C (b r) * (X + C β) ^ r
  obtain ⟨y, hyS, hyroots⟩ := hS.exists_notMem_finset F.roots.toFinset
  exact hyroots (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (by
    simp only [Polynomial.IsRoot.def, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_pow,
      eval_add, eval_X, h y hyS, sub_self])))

/-- Classical $k = 1$ Bernoulli polynomial transfer: a polynomial identity
$\sum_{r=0}^n a_r (X + \alpha)^r = \sum_{r=0}^n b_r (X + \beta)^r$ in $R[X]$ implies
$\sum_{r=0}^n a_r B_r(x + \alpha) = \sum_{r=0}^n b_r B_r(x + \beta)$. -/
theorem bernoulli_of_polynomial_eq (n : ℕ) (a b : ℕ → R) (α β : R)
    (h : (∑ r ∈ Finset.range (n + 1), C (a r) * (X + C α) ^ r : R[X]) =
      ∑ r ∈ Finset.range (n + 1), C (b r) * (X + C β) ^ r) (x : R) :
    ∑ r ∈ Finset.range (n + 1), a r * Polynomial.aeval (x + α) (Polynomial.bernoulli r) =
      ∑ r ∈ Finset.range (n + 1), b r * Polynomial.aeval (x + β) (Polynomial.bernoulli r) := by
  simpa only [polyBernoulliUni_one_left] using
    polyBernoulli_of_polynomial_eq n a b α β h 1 x

/-- Classical $k = 1$ Bernoulli polynomial transfer from pointwise evaluation over $R$. -/
theorem bernoulli_of_forall_eval_eq (n : ℕ) (a b : ℕ → R) (α β : R)
    (h : ∀ x : R, ∑ r ∈ Finset.range (n + 1), a r * (x + α) ^ r =
      ∑ r ∈ Finset.range (n + 1), b r * (x + β) ^ r) (x : R) :
    ∑ r ∈ Finset.range (n + 1), a r * Polynomial.aeval (x + α) (Polynomial.bernoulli r) =
      ∑ r ∈ Finset.range (n + 1), b r * Polynomial.aeval (x + β) (Polynomial.bernoulli r) := by
  simpa only [polyBernoulliUni_one_left] using
    polyBernoulli_of_forall_eval_eq n a b α β h 1 x

end UnivariateTransfer

/-! ### Bivariate Umbral Transfer -/

section BivariateTransfer

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The $R$-linear bivariate poly-Bernoulli umbral functional
$\mathrm{MvPolynomial}\,(\mathrm{Fin}\,2)\,R \to R$, constructed by iterating
`polyBernoulliUmbral` in the two indeterminates. -/
noncomputable def polyBernoulliBivarUmbral (k₁ k₂ : ℤ) : MvPolynomial (Fin 2) R →ₗ[R] R :=
  (polyBernoulliUmbral (R := R) k₁).comp
    (((polyBernoulliUmbral (R := R[X]) k₂).restrictScalars R).comp
      (MvPolynomial.aeval (R := R)
        ![Polynomial.C (Polynomial.X : R[X]), (Polynomial.X : (R[X])[X])]).toLinearMap)

/-- Definitional unfolding of `polyBernoulliBivarUmbral`. -/
theorem polyBernoulliBivarUmbral_def (k₁ k₂ : ℤ) :
    polyBernoulliBivarUmbral (R := R) k₁ k₂ =
      (polyBernoulliUmbral (R := R) k₁).comp
        (((polyBernoulliUmbral (R := R[X]) k₂).restrictScalars R).comp
          (MvPolynomial.aeval (R := R)
            ![Polynomial.C (Polynomial.X : R[X]), (Polynomial.X : (R[X])[X])]).toLinearMap) := by
  rfl

/-- Evaluating `polyBernoulliBivarUmbral k₁ k₂` on `C c * P` pulls out the scalar `c`. -/
@[simp, grind =]
theorem polyBernoulliBivarUmbral_C_mul (k₁ k₂ : ℤ) (c : R) (P : MvPolynomial (Fin 2) R) :
    polyBernoulliBivarUmbral k₁ k₂ (MvPolynomial.C c * P) =
      c * polyBernoulliBivarUmbral k₁ k₂ P := by
  rw [← MvPolynomial.smul_eq_C_mul, LinearMap.map_smul, smul_eq_mul]

/-- Evaluating `polyBernoulliBivarUmbral k₁ k₂` on a constant `MvPolynomial.C c`. -/
@[simp, grind =]
theorem polyBernoulliBivarUmbral_C (k₁ k₂ : ℤ) (c : R) :
    polyBernoulliBivarUmbral k₁ k₂ (MvPolynomial.C c) = c := by
  simp [polyBernoulliBivarUmbral_def]

/-- Evaluating `polyBernoulliBivarUmbral k₁ k₂` on `1`. -/
@[simp, grind =]
theorem polyBernoulliBivarUmbral_one (k₁ k₂ : ℤ) :
    polyBernoulliBivarUmbral k₁ k₂ (1 : MvPolynomial (Fin 2) R) = 1 :=
  polyBernoulliBivarUmbral_C k₁ k₂ 1

/-- Evaluating `polyBernoulliBivarUmbral k₁ k₂` on $X_0^{r_1} X_1^{r_2}$ yields
$B_{r_1}^{(k_1)} B_{r_2}^{(k_2)}$ in $R$. -/
@[simp, grind =]
theorem polyBernoulliBivarUmbral_X_zero_pow_mul_X_one_pow (k₁ k₂ : ℤ) (r₁ r₂ : ℕ) :
    polyBernoulliBivarUmbral k₁ k₂
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ r₁ * MvPolynomial.X 1 ^ r₂) =
      algebraMap ℚ R (polyBernoulliNum k₁ r₁) * algebraMap ℚ R (polyBernoulliNum k₂ r₂) := by
  rw [polyBernoulliBivarUmbral_def, LinearMap.comp_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, LinearMap.restrictScalars_apply, map_mul, map_pow, map_pow,
    MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← Polynomial.C_pow]
  rw [← Polynomial.smul_eq_C_mul, LinearMap.map_smul, polyBernoulliUmbral_X_pow, smul_eq_mul,
    IsScalarTower.algebraMap_apply ℚ R R[X], Polynomial.algebraMap_eq, mul_comm (X ^ r₁),
    ← Polynomial.smul_eq_C_mul, LinearMap.map_smul, polyBernoulliUmbral_X_pow, smul_eq_mul]
  ring

/-- Evaluating `polyBernoulliBivarUmbral k₁ k₂` on
$(X_0 + \alpha_1)^{r_1} (X_1 + \alpha_2)^{r_2}$ yields
$B_{r_1}^{(k_1)}(\alpha_1) B_{r_2}^{(k_2)}(\alpha_2)$ in $R$. -/
@[simp, grind =]
theorem polyBernoulliBivarUmbral_X_zero_add_C_pow_mul (k₁ k₂ : ℤ) (α₁ α₂ : R) (r₁ r₂ : ℕ) :
    polyBernoulliBivarUmbral k₁ k₂
        (((MvPolynomial.X 0 : MvPolynomial (Fin 2) R) + MvPolynomial.C α₁) ^ r₁ *
          (MvPolynomial.X 1 + MvPolynomial.C α₂) ^ r₂) =
      polyBernoulliUni k₁ r₁ α₁ * polyBernoulliUni k₂ r₂ α₂ := by
  rw [polyBernoulliBivarUmbral_def, LinearMap.comp_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, LinearMap.restrictScalars_apply, map_mul, map_pow, map_pow,
    map_add, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, MvPolynomial.aeval_C]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h0 : Polynomial.C (Polynomial.X : R[X]) + (algebraMap R (R[X])[X]) α₁ =
      Polynomial.C ((Polynomial.X : R[X]) + Polynomial.C α₁) := by
    rw [IsScalarTower.algebraMap_apply R R[X] (R[X])[X], Polynomial.algebraMap_eq,
      Polynomial.algebraMap_eq, map_add]
  have h1 : (Polynomial.X : (R[X])[X]) + (algebraMap R (R[X])[X]) α₂ =
      Polynomial.X + Polynomial.C (Polynomial.C α₂) := by
    rw [IsScalarTower.algebraMap_apply R R[X] (R[X])[X], Polynomial.algebraMap_eq,
      Polynomial.algebraMap_eq]
  rw [h0, h1, ← Polynomial.C_pow, ← Polynomial.smul_eq_C_mul, LinearMap.map_smul,
    polyBernoulliUmbral_X_add_C_pow, smul_eq_mul, polyBernoulliUni_C,
    mul_comm ((X + C α₁) ^ r₁), ← Polynomial.smul_eq_C_mul, LinearMap.map_smul,
    polyBernoulliUmbral_X_add_C_pow, smul_eq_mul]
  ring

/-- Two-variable umbral transfer from a polynomial identity in
$\mathrm{MvPolynomial}\,(\mathrm{Fin}\,2)\,R$. -/
theorem bivarPolyBernoulli_of_mvPolynomial_eq (n₁ n₂ : ℕ) (a b : ℕ → ℕ → R) (α₁ α₂ β₁ β₂ : R)
    (h : (∑ r₁ ∈ Finset.range (n₁ + 1), ∑ r₂ ∈ Finset.range (n₂ + 1),
        MvPolynomial.C (a r₁ r₂) *
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) R) + MvPolynomial.C α₁) ^ r₁ *
          (MvPolynomial.X 1 + MvPolynomial.C α₂) ^ r₂) =
      ∑ r₁ ∈ Finset.range (n₁ + 1), ∑ r₂ ∈ Finset.range (n₂ + 1),
        MvPolynomial.C (b r₁ r₂) *
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) R) + MvPolynomial.C β₁) ^ r₁ *
          (MvPolynomial.X 1 + MvPolynomial.C β₂) ^ r₂)
    (k₁ k₂ : ℤ) (x₁ x₂ : R) :
    ∑ r₁ ∈ Finset.range (n₁ + 1), ∑ r₂ ∈ Finset.range (n₂ + 1),
        a r₁ r₂ * polyBernoulliUni k₁ r₁ (x₁ + α₁) * polyBernoulliUni k₂ r₂ (x₂ + α₂) =
      ∑ r₁ ∈ Finset.range (n₁ + 1), ∑ r₂ ∈ Finset.range (n₂ + 1),
        b r₁ r₂ * polyBernoulliUni k₁ r₁ (x₁ + β₁) * polyBernoulliUni k₂ r₂ (x₂ + β₂) := by
  let σ : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
    MvPolynomial.aeval ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) R) + MvPolynomial.C x₁,
      MvPolynomial.X 1 + MvPolynomial.C x₂]
  have hshift := congrArg (fun P ↦ polyBernoulliBivarUmbral k₁ k₂ (σ P)) h
  have hterm : ∀ (c : ℕ → ℕ → R) (γ₁ γ₂ : R),
      polyBernoulliBivarUmbral k₁ k₂ (σ (∑ r₁ ∈ Finset.range (n₁ + 1),
          ∑ r₂ ∈ Finset.range (n₂ + 1), MvPolynomial.C (c r₁ r₂) *
            ((MvPolynomial.X 0 : MvPolynomial (Fin 2) R) + MvPolynomial.C γ₁) ^ r₁ *
            (MvPolynomial.X 1 + MvPolynomial.C γ₂) ^ r₂)) =
        ∑ r₁ ∈ Finset.range (n₁ + 1), ∑ r₂ ∈ Finset.range (n₂ + 1),
          c r₁ r₂ * polyBernoulliUni k₁ r₁ (x₁ + γ₁) * polyBernoulliUni k₂ r₂ (x₂ + γ₂) := by
    intro c γ₁ γ₂
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    simp only [σ, map_mul, map_pow, map_add, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.algebraMap_eq]
    rw [mul_assoc, add_assoc (MvPolynomial.X 0), ← map_add, add_assoc (MvPolynomial.X 1),
      ← map_add, polyBernoulliBivarUmbral_C_mul, polyBernoulliBivarUmbral_X_zero_add_C_pow_mul,
      mul_assoc]
  rwa [hterm a α₁ α₂, hterm b β₁ β₂] at hshift

/-- Two-variable umbral transfer from pointwise evaluation over $R \times R$. -/
theorem bivarPolyBernoulli_of_forall_eval_eq (n₁ n₂ : ℕ) (a b : ℕ → ℕ → R) (α₁ α₂ β₁ β₂ : R)
    (h : ∀ x₁ x₂ : R, ∑ r₁ ∈ Finset.range (n₁ + 1), ∑ r₂ ∈ Finset.range (n₂ + 1),
        a r₁ r₂ * (x₁ + α₁) ^ r₁ * (x₂ + α₂) ^ r₂ =
      ∑ r₁ ∈ Finset.range (n₁ + 1), ∑ r₂ ∈ Finset.range (n₂ + 1),
        b r₁ r₂ * (x₁ + β₁) ^ r₁ * (x₂ + β₂) ^ r₂)
    (k₁ k₂ : ℤ) (x₁ x₂ : R) :
    ∑ r₁ ∈ Finset.range (n₁ + 1), ∑ r₂ ∈ Finset.range (n₂ + 1),
        a r₁ r₂ * polyBernoulliUni k₁ r₁ (x₁ + α₁) * polyBernoulliUni k₂ r₂ (x₂ + α₂) =
      ∑ r₁ ∈ Finset.range (n₁ + 1), ∑ r₂ ∈ Finset.range (n₂ + 1),
        b r₁ r₂ * polyBernoulliUni k₁ r₁ (x₁ + β₁) * polyBernoulliUni k₂ r₂ (x₂ + β₂) :=
  bivarPolyBernoulli_of_mvPolynomial_eq n₁ n₂ a b α₁ α₂ β₁ β₂ (sub_eq_zero.mp <|
    mvPoly_eq_zero_of_eval_nat_eq_zero fun m₁ m₂ ↦ by
      simp only [map_sub, map_sum, map_mul, map_pow, map_add, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Algebra.algebraMap_self, RingHom.id_apply, h (m₁ : R) (m₂ : R), sub_self]) k₁ k₂ x₁ x₂

/-- Reflected-index two-variable umbral transfer for double sums indexed by complementary
exponents $p_1 - j_1$ and $p_2 - j_2$. -/
theorem bivarPolyBernoulli_transfer_sub_range (p₁ p₂ : ℕ) (a b : ℕ → ℕ → R) (α₁ α₂ β₁ β₂ : R)
    (h : ∀ x₁ x₂ : R,
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        a j₁ j₂ * (x₁ + α₁) ^ (p₁ - j₁) * (x₂ + α₂) ^ (p₂ - j₂) =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        b j₁ j₂ * (x₁ + β₁) ^ (p₁ - j₁) * (x₂ + β₂) ^ (p₂ - j₂))
    (k₁ k₂ : ℤ) (x₁ x₂ : R) :
    ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        a j₁ j₂ * polyBernoulliUni k₁ (p₁ - j₁) (x₁ + α₁) *
          polyBernoulliUni k₂ (p₂ - j₂) (x₂ + α₂) =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        b j₁ j₂ * polyBernoulliUni k₁ (p₁ - j₁) (x₁ + β₁) *
          polyBernoulliUni k₂ (p₂ - j₂) (x₂ + β₂) := by
  have href : ∀ (f : ℕ → ℕ → R) (g₁ g₂ : ℕ → R),
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
          f j₁ j₂ * g₁ (p₁ - j₁) * g₂ (p₂ - j₂) =
        ∑ r₁ ∈ Finset.range (p₁ + 1), ∑ r₂ ∈ Finset.range (p₂ + 1),
          f (p₁ - r₁) (p₂ - r₂) * g₁ r₁ * g₂ r₂ := fun f g₁ g₂ ↦ by
    rw [← Finset.sum_range_reflect
      (fun r₁ ↦ ∑ r₂ ∈ Finset.range (p₂ + 1), f (p₁ - r₁) (p₂ - r₂) * g₁ r₁ * g₂ r₂) (p₁ + 1)]
    refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
    have hj₁p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
    rw [(by omega : p₁ + 1 - 1 - j₁ = p₁ - j₁), ← Finset.sum_range_reflect
      (fun r₂ ↦ f (p₁ - (p₁ - j₁)) (p₂ - r₂) * g₁ (p₁ - j₁) * g₂ r₂) (p₂ + 1)]
    refine Finset.sum_congr rfl fun j₂ hj₂ ↦ ?_
    have hj₂p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
    rw [(by omega : p₂ + 1 - 1 - j₂ = p₂ - j₂), Nat.sub_sub_self hj₁p, Nat.sub_sub_self hj₂p]
  rw [href a (fun r ↦ polyBernoulliUni k₁ r (x₁ + α₁)) (fun r ↦ polyBernoulliUni k₂ r (x₂ + α₂)),
    href b (fun r ↦ polyBernoulliUni k₁ r (x₁ + β₁)) (fun r ↦ polyBernoulliUni k₂ r (x₂ + β₂))]
  exact bivarPolyBernoulli_of_forall_eval_eq p₁ p₂
    (fun r₁ r₂ ↦ a (p₁ - r₁) (p₂ - r₂)) (fun r₁ r₂ ↦ b (p₁ - r₁) (p₂ - r₂)) α₁ α₂ β₁ β₂
    (fun y₁ y₂ ↦ by
      rw [← href a (fun r ↦ (y₁ + α₁) ^ r) (fun r ↦ (y₂ + α₂) ^ r),
        ← href b (fun r ↦ (y₁ + β₁) ^ r) (fun r ↦ (y₂ + β₂) ^ r)]; exact h y₁ y₂) k₁ k₂ x₁ x₂

end BivariateTransfer

/-! ### Univariate Addition, Symmetry, and Forward-Difference Identities -/

section UnivariateIdentities

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Addition formula for univariate poly-Bernoulli polynomials derived via umbral transfer. -/
theorem polyBernoulliUni_add_via_transfer (k : ℤ) (p : ℕ) (x y : R) :
    polyBernoulliUni k p x =
      ∑ j ∈ Finset.range (p + 1),
        (p.choose j : R) * (x - y) ^ (p - j) * polyBernoulliUni k j y := by
  let a : ℕ → R := fun r ↦ if r = p then 1 else 0
  let b : ℕ → R := fun r ↦ (p.choose r : R) * (x - y) ^ (p - r)
  have hpoly : (∑ r ∈ Finset.range (p + 1), C (a r) * (X + C x) ^ r : R[X]) =
      ∑ r ∈ Finset.range (p + 1), C (b r) * (X + C y) ^ r := by
    have hlhs : (∑ r ∈ Finset.range (p + 1), C (a r) * (X + C x) ^ r : R[X]) = (X + C x) ^ p := by
      rw [Finset.sum_congr rfl fun r _ ↦ show C (a r) * (X + C x) ^ r =
        if r = p then (X + C x) ^ p else 0 from by dsimp only [a]; split_ifs with h <;> simp [h]]
      simp
    have hrhs : (∑ r ∈ Finset.range (p + 1), C (b r) * (X + C y) ^ r : R[X]) = (X + C x) ^ p := by
      rw [show (X + C x : R[X]) = (X + C y) + C (x - y) from by rw [C_sub]; ring, add_pow]
      exact Finset.sum_congr rfl fun r _ ↦ by
        dsimp only [b]; rw [C_mul, C_pow, C_eq_natCast]; ring
    exact hlhs.trans hrhs.symm
  have htr := polyBernoulli_of_polynomial_eq p a b x y hpoly k 0
  simp only [zero_add] at htr
  rw [Finset.sum_congr rfl fun r _ ↦ show a r * polyBernoulliUni k r x =
    if r = p then polyBernoulliUni k p x else 0 from by
      dsimp only [a]; split_ifs with h <;> simp [h]] at htr
  simpa using htr

/-- Shifted binomial expansion identity for univariate poly-Bernoulli numbers and polynomials. -/
theorem sum_choose_pow_mul_polyBernoulliNum (k : ℤ) (p : ℕ) (x y : R) :
    ∑ j ∈ Finset.range (p + 1),
        (p.choose j : R) * x ^ (p - j) * algebraMap ℚ R (polyBernoulliNum k j) =
      ∑ j ∈ Finset.range (p + 1),
        (p.choose j : R) * (x - y) ^ (p - j) * polyBernoulliUni k j y := by
  rw [← polyBernoulliUni_eq_sum_polyBernoulliNum, ← polyBernoulliUni_add]

/-- Binomial product transfer identity for univariate poly-Bernoulli polynomials of orders $k_1$
and $k$. -/
theorem sum_choose_polyBernoulliUni_mul_num (k₁ k : ℤ) (p : ℕ) (x y : R) :
    ∑ j ∈ Finset.range (p + 1),
        (p.choose j : R) * polyBernoulliUni k₁ (p - j) x * algebraMap ℚ R (polyBernoulliNum k j) =
      ∑ j ∈ Finset.range (p + 1),
        (p.choose j : R) * polyBernoulliUni k₁ (p - j) (x - y) * polyBernoulliUni k j y := by
  let a : ℕ → R := fun r ↦ (p.choose (p - r) : R) * algebraMap ℚ R (polyBernoulliNum k (p - r))
  let b : ℕ → R := fun r ↦ (p.choose (p - r) : R) * polyBernoulliUni k (p - r) y
  have hpoly : (∑ r ∈ Finset.range (p + 1), C (a r) * (X + C 0) ^ r : R[X]) =
      ∑ r ∈ Finset.range (p + 1), C (b r) * (X + C (-y)) ^ r := by
    rw [← Finset.sum_range_reflect (fun j ↦ C (a j) * (X + C 0) ^ j) (p + 1),
      ← Finset.sum_range_reflect (fun j ↦ C (b j) * (X + C (-y)) ^ j) (p + 1)]
    have hL : ∀ j ∈ Finset.range (p + 1),
        C (a (p + 1 - 1 - j)) * (X + C 0) ^ (p + 1 - 1 - j) =
          (p.choose j : R[X]) * X ^ (p - j) * algebraMap ℚ R[X] (polyBernoulliNum k j) :=
      fun j hj ↦ by
        have hjp := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        dsimp only [a]
        rw [(by omega : p + 1 - 1 - j = p - j), Nat.sub_sub_self hjp]
        simp only [C_0, add_zero, C_mul, C_eq_natCast, IsScalarTower.algebraMap_apply ℚ R R[X],
          Polynomial.algebraMap_eq]
        ring
    have hR : ∀ j ∈ Finset.range (p + 1),
        C (b (p + 1 - 1 - j)) * (X + C (-y)) ^ (p + 1 - 1 - j) =
          (p.choose j : R[X]) * (X - C y) ^ (p - j) * polyBernoulliUni k j (C y) :=
      fun j hj ↦ by
        have hjp := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        dsimp only [b]
        rw [(by omega : p + 1 - 1 - j = p - j), Nat.sub_sub_self hjp]
        simp only [C_neg, ← sub_eq_add_neg, C_mul, C_eq_natCast, polyBernoulliUni_C]
        ring
    rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR]
    exact sum_choose_pow_mul_polyBernoulliNum k p (X : R[X]) (C y)
  have htr := polyBernoulli_of_polynomial_eq p a b 0 (-y) hpoly k₁ x
  rw [← Finset.sum_range_reflect (fun r ↦ a r * polyBernoulliUni k₁ r (x + 0)) (p + 1),
    ← Finset.sum_range_reflect (fun r ↦ b r * polyBernoulliUni k₁ r (x + -y)) (p + 1)] at htr
  refine (Finset.sum_congr rfl fun j hj ↦ ?_).symm.trans
    (htr.trans (Finset.sum_congr rfl fun j hj ↦ ?_))
  · have hjp := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    dsimp only [a]
    rw [(by omega : p + 1 - 1 - j = p - j), Nat.sub_sub_self hjp, add_zero]; ring
  · have hjp := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    dsimp only [b]
    rw [(by omega : p + 1 - 1 - j = p - j), Nat.sub_sub_self hjp, ← sub_eq_add_neg]; ring

/-- Symmetric binomial product identity between univariate poly-Bernoulli polynomials of orders
$k_1$ and $k$. -/
theorem sum_choose_polyBernoulliUni_mul_num_symm (k₁ k : ℤ) (p : ℕ) (x : R) :
    ∑ j ∈ Finset.range (p + 1),
        (p.choose j : R) * polyBernoulliUni k₁ (p - j) x * algebraMap ℚ R (polyBernoulliNum k j) =
      ∑ j ∈ Finset.range (p + 1),
        (p.choose j : R) * algebraMap ℚ R (polyBernoulliNum k₁ (p - j)) *
          polyBernoulliUni k j x := by
  simpa only [sub_self, polyBernoulliUni_zero] using sum_choose_polyBernoulliUni_mul_num k₁ k p x x

/-- Specialization of `sum_choose_polyBernoulliUni_mul_num_symm` at $k = 1$ and $x + 1$. -/
theorem sum_choose_polyBernoulliUni_add_one_mul_bernoulli (k₁ : ℤ) (p : ℕ) (x : R) :
    ∑ j ∈ Finset.range (p + 1),
        (p.choose j : R) * polyBernoulliUni k₁ (p - j) (x + 1) *
          algebraMap ℚ R (_root_.bernoulli j) =
      ∑ j ∈ Finset.range (p + 1),
        (p.choose j : R) * algebraMap ℚ R (polyBernoulliNum k₁ (p - j)) *
          Polynomial.aeval (x + 1) (Polynomial.bernoulli j) := by
  simpa only [polyBernoulliNum_one_left, polyBernoulliUni_one_left] using
    sum_choose_polyBernoulliUni_mul_num_symm k₁ 1 p (x + 1)

/-- Successor-degree forward-difference binomial identity for univariate poly-Bernoulli polynomials
paired with classical Bernoulli numbers, stated without natural-number truncated subtraction. -/
theorem sum_choose_sub_polyBernoulliUni_mul_bernoulli_succ (k₁ : ℤ) (p : ℕ) (x : R) :
    ∑ j ∈ Finset.range (p + 2),
        ((p + 1).choose j : R) *
          (polyBernoulliUni k₁ (p + 1 - j) (x + 1) - polyBernoulliUni k₁ (p + 1 - j) x) *
          algebraMap ℚ R (_root_.bernoulli j) =
      (p + 1 : R) * polyBernoulliUni k₁ p x := by
  have hsplit :
      (∑ j ∈ Finset.range (p + 2),
          ((p + 1).choose j : R) *
            (polyBernoulliUni k₁ (p + 1 - j) (x + 1) - polyBernoulliUni k₁ (p + 1 - j) x) *
            algebraMap ℚ R (_root_.bernoulli j)) =
        (∑ j ∈ Finset.range (p + 2),
            ((p + 1).choose j : R) * polyBernoulliUni k₁ (p + 1 - j) (x + 1) *
              algebraMap ℚ R (_root_.bernoulli j)) -
          ∑ j ∈ Finset.range (p + 2),
            ((p + 1).choose j : R) * polyBernoulliUni k₁ (p + 1 - j) x *
              algebraMap ℚ R (_root_.bernoulli j) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsymm := sum_choose_polyBernoulliUni_mul_num_symm k₁ 1 (p + 1) x
  simp only [polyBernoulliNum_one_left, polyBernoulliUni_one_left] at hsymm
  rw [hsplit, sum_choose_polyBernoulliUni_add_one_mul_bernoulli k₁ (p + 1) x, hsymm,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun j _ ↦ show
    ((p + 1).choose j : R) * algebraMap ℚ R (polyBernoulliNum k₁ (p + 1 - j)) *
        Polynomial.aeval (x + 1) (Polynomial.bernoulli j) -
      ((p + 1).choose j : R) * algebraMap ℚ R (polyBernoulliNum k₁ (p + 1 - j)) *
        Polynomial.aeval x (Polynomial.bernoulli j) =
      ((p + 1).choose j : R) * ((j : R) * x ^ (j - 1)) *
        algebraMap ℚ R (polyBernoulliNum k₁ (p + 1 - j)) from by
    rw [add_comm x 1, Polynomial.aeval_bernoulli_one_add]; ring]
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  rw [Finset.sum_congr rfl fun j _ ↦ show
    ((p + 1).choose (j + 1) : R) * (((j + 1 : ℕ) : R) * x ^ (j + 1 - 1)) *
        algebraMap ℚ R (polyBernoulliNum k₁ (p + 1 - (j + 1))) =
      ((p + 1 : ℕ) : R) *
        ((p.choose j : R) * x ^ j * algebraMap ℚ R (polyBernoulliNum k₁ (p - j))) from by
    rw [Nat.add_sub_cancel, Nat.add_sub_add_right, ← mul_assoc,
      mul_assoc ((p + 1).choose (j + 1) : R), ← mul_assoc ((p + 1).choose (j + 1) : R),
      choose_mul_add_one_eq_succ]; ring]
  rw [← Finset.mul_sum]
  have href :
      ∑ j ∈ Finset.range (p + 1),
          (p.choose j : R) * x ^ j * algebraMap ℚ R (polyBernoulliNum k₁ (p - j)) =
        ∑ j ∈ Finset.range (p + 1),
          (p.choose j : R) * x ^ (p - j) * algebraMap ℚ R (polyBernoulliNum k₁ j) := by
    rw [← Finset.sum_range_reflect
      (fun j ↦ (p.choose j : R) * x ^ (p - j) * algebraMap ℚ R (polyBernoulliNum k₁ j)) (p + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjp := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [(by omega : p + 1 - 1 - j = p - j), Nat.choose_symm hjp, Nat.sub_sub_self hjp]
  rw [href, ← polyBernoulliUni_eq_sum_polyBernoulliNum, Nat.cast_add_one]

/-- Forward-difference binomial identity for univariate poly-Bernoulli polynomials paired with
classical Bernoulli numbers. -/
theorem sum_choose_sub_polyBernoulliUni_mul_bernoulli (k₁ : ℤ) (p : ℕ) (x : R) :
    ∑ j ∈ Finset.range (p + 1),
        (p.choose j : R) * (polyBernoulliUni k₁ (p - j) (x + 1) - polyBernoulliUni k₁ (p - j) x) *
          algebraMap ℚ R (_root_.bernoulli j) =
      (p : R) * polyBernoulliUni k₁ (p - 1) x := by
  cases p with
  | zero => simp
  | succ n =>
    simpa only [Nat.cast_add_one, Nat.add_sub_cancel] using
      sum_choose_sub_polyBernoulliUni_mul_bernoulli_succ k₁ n x

end UnivariateIdentities

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete rational evaluations confirming non-vacuity and joint consistency of univariate
poly-Bernoulli polynomial transfer, classical Bernoulli polynomial transfer, and the
forward-difference binomial identity. -/
theorem exists_polynomialTransfer_part1_witness :
    (∑ r ∈ Finset.range 3,
        (if r = 2 then (1 : ℚ) else 0) * polyBernoulliUni (2 : ℤ) r ((1 / 3 : ℚ) + 1) =
      ∑ r ∈ Finset.range 3,
        ((2 : ℕ).choose r : ℚ) * polyBernoulliUni (2 : ℤ) r (1 / 3 : ℚ)) ∧
      (∑ r ∈ Finset.range 3,
          (if r = 2 then (1 : ℚ) else 0) *
            Polynomial.aeval ((1 / 3 : ℚ) + 1) (Polynomial.bernoulli r) =
        ∑ r ∈ Finset.range 3,
          ((2 : ℕ).choose r : ℚ) * Polynomial.aeval (1 / 3 : ℚ) (Polynomial.bernoulli r)) ∧
      (∑ j ∈ Finset.range 3,
          ((2 : ℕ).choose j : ℚ) *
            (polyBernoulliUni (2 : ℤ) (2 - j) (1 / 2 + 1 : ℚ) -
              polyBernoulliUni (2 : ℤ) (2 - j) (1 / 2 : ℚ)) *
            _root_.bernoulli j = 1 / 2) := by
  have heval : ∀ x : ℚ,
      ∑ r ∈ Finset.range 3, (if r = 2 then (1 : ℚ) else 0) * (x + 1) ^ r =
        ∑ r ∈ Finset.range 3, ((2 : ℕ).choose r : ℚ) * (x + 0) ^ r := fun x ↦ by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
    ring
  refine ⟨?_, ?_, ?_⟩
  · simpa only [add_zero] using
      polyBernoulli_of_forall_eval_eq 2 (fun r ↦ if r = 2 then (1 : ℚ) else 0)
        (fun r ↦ ((2 : ℕ).choose r : ℚ)) 1 0 heval 2 (1 / 3 : ℚ)
  · simpa only [add_zero] using
      bernoulli_of_forall_eval_eq 2 (fun r ↦ if r = 2 then (1 : ℚ) else 0)
        (fun r ↦ ((2 : ℕ).choose r : ℚ)) 1 0 heval (1 / 3 : ℚ)
  · have h := sum_choose_sub_polyBernoulliUni_mul_bernoulli (R := ℚ) 2 2 (1 / 2 : ℚ)
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
    rw [h, polyBernoulliUni_eq_sum_binom_pow]
    norm_num [Finset.sum_range_succ]

end Witnesses

end Papers.arxiv_2211_09278
