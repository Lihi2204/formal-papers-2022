module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
K. Mahesh Krishna, "C*-algebraic Casas-Alvero Conjecture", arXiv:2206.09197 (2022-06-18),
https://arxiv.org/abs/2206.09197v2. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import PaperLib.Algebra.Polynomial.CasasAlvero
public import Papers.arxiv_2206_09197.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The $C^*$-Algebraic Casas–Alvero Conjecture: Degree-2 Theorem and Single-Zero Theory

This module formalizes the classical Casas–Alvero recalls, the unconditional low-degree cases
(including Theorem 2.2 / `\ref{CHOLDS}`), and the unconditional all-degree proof of the stronger
single-common-zero $C^*$-algebraic condition for K. Mahesh Krishna, *C\*-algebraic Casas-Alvero
Conjecture* (`arXiv:2206.09197v2`, `CASAS_ALVERO.tex`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In `arXiv:2206.09197v2`, Conjecture 2.1 (`\ref{CALGEBRAICCASASALVERO}`) is the pairwise
common-zero condition (`CStarCasasAlveroNonUnitalAt`, `CStarCasasAlveroNonUnital`,
`CStarCasasAlveroUnitalAt`, `CStarCasasAlveroUnital` in `Papers.arxiv_2206_09197.Defs`): for
each `1 ≤ k ≤ n - 1`, $P$ and $P^{(k)}$ share a common zero $b_k \in A$. Theorem 2.2
(`\ref{CHOLDS}`) proves the degree-2 case unconditionally (`cstarCasasAlveroAt_two_unital`,
`cstarCasasAlveroAt_two_nonUnital`), while the stronger single-common-zero condition
(`CStarSingleZeroCasasAlvero*` in `Defs.lean`, where a single $b \in A$ annihilates all
derivatives $P^{(k)}$ for $0 \le k < n$) holds unconditionally across all degrees:

1. **Classical conjecture recalls (`Statements`)**:
   - Transparent recalls `Papers.arxiv_2206_09197.IsCasasAlvero`,
     `Papers.arxiv_2206_09197.CasasAlveroAt`, `Papers.arxiv_2206_09197.CasasAlveroConjecture`,
     and `Papers.arxiv_2206_09197.casasAlvero_deg_le_four` of the classical Casas–Alvero
     conjecture (`\ref{CASASALVERO}`) and Draisma–de Jong's low-degree theorem (`deg ≤ 4`).
2. **Base degrees and direct degree-2 theorem (`DegreeTwo` / `\ref{CHOLDS}`)**:
   - Proves the trivial base degrees `Papers.arxiv_2206_09197.cstarCasasAlveroAt_zero_unital`,
     `Papers.arxiv_2206_09197.cstarCasasAlveroAt_one_unital`, and
     `Papers.arxiv_2206_09197.cstarCasasAlveroAt_one_nonUnital`.
   - Proves `Papers.arxiv_2206_09197.eq_of_degree_two_common_zero`,
     `Papers.arxiv_2206_09197.degree_two_cstarCasasAlvero_nonUnital`,
     `Papers.arxiv_2206_09197.degree_two_cstarCasasAlvero_unital`,
     `Papers.arxiv_2206_09197.degree_two_poly_eq_X_sub_C_sq`,
     `Papers.arxiv_2206_09197.cstarCasasAlveroAt_two_nonUnital`, and
     `Papers.arxiv_2206_09197.cstarCasasAlveroAt_two_unital`, reproducing Krishna's midpoint
     substitution $c = (a + b)/2$, reduction to $(b - a)^2 = 0$, and commutative $C^*$-algebra
     cancellation.
3. **Single-common-zero theorem for all degrees (`SingleZeroAllDegrees`)**:
   - Proves `Papers.arxiv_2206_09197.eq_const_of_factorIterDeriv_eq_zero`,
     `Papers.arxiv_2206_09197.factorProd_eq_pow_of_common_zero`,
     `Papers.arxiv_2206_09197.poly_eq_X_sub_C_pow_of_common_zero`,
     `Papers.arxiv_2206_09197.cstarSingleZeroCasasAlvero_unital`,
     `Papers.arxiv_2206_09197.eq_const_of_nonUnitalFactorIterDeriv_eq_zero`,
     `Papers.arxiv_2206_09197.nonUnitalFactorProd_eq_pow_of_common_zero`,
     `Papers.arxiv_2206_09197.cstarSingleZeroCasasAlveroAt_zero_nonUnital`, and
     `Papers.arxiv_2206_09197.cstarSingleZeroCasasAlvero_nonUnital`, plus the implications
   `Papers.arxiv_2206_09197.cstarSingleZeroCasasAlveroUnitalAt_of_cstarCasasAlveroUnitalAt` and
   `Papers.arxiv_2206_09197.cstarSingleZeroCasasAlveroNonUnitalAt_of_cstarCasasAlveroNonUnitalAt`
     showing that the pairwise conjecture implies the single-common-zero condition.

## Main declarations

* `Papers.arxiv_2206_09197.IsCasasAlvero`, `Papers.arxiv_2206_09197.CasasAlveroAt`,
  `Papers.arxiv_2206_09197.CasasAlveroConjecture`,
  `Papers.arxiv_2206_09197.casasAlvero_deg_le_four`.
* `Papers.arxiv_2206_09197.eq_of_degree_two_common_zero`,
  `Papers.arxiv_2206_09197.degree_two_cstarCasasAlvero_nonUnital`,
  `Papers.arxiv_2206_09197.degree_two_cstarCasasAlvero_unital`,
  `Papers.arxiv_2206_09197.degree_two_poly_eq_X_sub_C_sq`,
  `Papers.arxiv_2206_09197.cstarCasasAlveroAt_zero_unital`,
  `Papers.arxiv_2206_09197.cstarCasasAlveroAt_one_unital`,
  `Papers.arxiv_2206_09197.cstarCasasAlveroAt_one_nonUnital`,
  `Papers.arxiv_2206_09197.cstarCasasAlveroAt_two_nonUnital`,
  `Papers.arxiv_2206_09197.cstarCasasAlveroAt_two_unital`.
* `Papers.arxiv_2206_09197.eq_const_of_factorIterDeriv_eq_zero`,
  `Papers.arxiv_2206_09197.factorProd_eq_pow_of_common_zero`,
  `Papers.arxiv_2206_09197.poly_eq_X_sub_C_pow_of_common_zero`,
  `Papers.arxiv_2206_09197.cstarSingleZeroCasasAlvero_unital`,
  `Papers.arxiv_2206_09197.eq_const_of_nonUnitalFactorIterDeriv_eq_zero`,
  `Papers.arxiv_2206_09197.nonUnitalFactorProd_eq_pow_of_common_zero`,
  `Papers.arxiv_2206_09197.cstarSingleZeroCasasAlveroAt_zero_nonUnital`,
  `Papers.arxiv_2206_09197.cstarSingleZeroCasasAlvero_nonUnital`,
  `Papers.arxiv_2206_09197.cstarSingleZeroCasasAlveroUnitalAt_of_cstarCasasAlveroUnitalAt`,
  `Papers.arxiv_2206_09197.cstarSingleZeroCasasAlveroNonUnitalAt_of_cstarCasasAlveroNonUnitalAt`.

## Source correspondence

* `CASAS_ALVERO.tex` (`arXiv:2206.09197v2`):
  * Section 1 (`\label{CASASALVERO}` and `\cite{DRAISMADEJONG}`, lines 96–102):
    `Papers.arxiv_2206_09197.IsCasasAlvero`, `Papers.arxiv_2206_09197.CasasAlveroAt`,
    `Papers.arxiv_2206_09197.CasasAlveroConjecture`,
    `Papers.arxiv_2206_09197.casasAlvero_deg_le_four`.
  * Section 2 (`\label{CALGEBRAICCASASALVERO}`, lines 110–112, and Abstract, line 88):
    `CStarCasasAlvero*` predicates in `Papers.arxiv_2206_09197.Defs`, with base degrees `0`
    and `1` proved in `Papers.arxiv_2206_09197.cstarCasasAlveroAt_zero_unital`,
    `Papers.arxiv_2206_09197.cstarCasasAlveroAt_one_unital`, and
    `Papers.arxiv_2206_09197.cstarCasasAlveroAt_one_nonUnital`; the stronger single-common-zero
    condition (`CStarSingleZeroCasasAlvero*`) holds across all degrees in
    `Papers.arxiv_2206_09197.cstarSingleZeroCasasAlvero_nonUnital` and
    `Papers.arxiv_2206_09197.cstarSingleZeroCasasAlvero_unital`.
  * Section 2 (`\label{CHOLDS}`, lines 113–123):
    `Papers.arxiv_2206_09197.eq_of_degree_two_common_zero`,
    `Papers.arxiv_2206_09197.degree_two_cstarCasasAlvero_nonUnital`,
    `Papers.arxiv_2206_09197.degree_two_cstarCasasAlvero_unital`,
    `Papers.arxiv_2206_09197.degree_two_poly_eq_X_sub_C_sq`,
    `Papers.arxiv_2206_09197.cstarCasasAlveroAt_two_nonUnital`,
    `Papers.arxiv_2206_09197.cstarCasasAlveroAt_two_unital`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_09197

open scoped Polynomial

universe u

/-! ### 1. Statements of the Classical Casas–Alvero Conjecture -/

section Statements

/-- Transparent recall of `Polynomial.IsCasasAlvero`. -/
abbrev IsCasasAlvero : ℂ[X] → Prop := Polynomial.IsCasasAlvero

/-- Transparent recall of `Polynomial.CasasAlveroAt`. -/
abbrev CasasAlveroAt : ℕ → Prop := Polynomial.CasasAlveroAt

/-- Transparent recall of the classical Casas–Alvero conjecture `Polynomial.CasasAlveroConjecture`.
-/
abbrev CasasAlveroConjecture : Prop := Polynomial.CasasAlveroConjecture

/-- Transparent recall of Draisma and de Jong's theorem that the classical Casas–Alvero conjecture
holds for all complex polynomials of degree at most `4`. -/
theorem casasAlvero_deg_le_four : ∀ n ≤ 4, CasasAlveroAt n :=
  Polynomial.casasAlvero_deg_le_four

end Statements

/-! ### 2. Base Degrees and Direct Degree-2 Theorem (`\ref{CHOLDS}`) -/

section DegreeTwo

/-- Degree-0 base case of `CStarCasasAlveroUnitalAt`. -/
theorem cstarCasasAlveroAt_zero_unital : CStarCasasAlveroUnitalAt.{u} 0 := by
  rw [cstarCasasAlveroUnitalAt_iff]
  intro A _ a _
  refine ⟨0, fun z ↦ ?_⟩
  simp

/-- Degree-1 base case of `CStarCasasAlveroUnitalAt`. -/
theorem cstarCasasAlveroAt_one_unital : CStarCasasAlveroUnitalAt.{u} 1 := by
  rw [cstarCasasAlveroUnitalAt_iff]
  intro A _ a _
  refine ⟨a 0, fun z ↦ ?_⟩
  simp [List.ofFn_succ]

/-- Degree-1 base case of `CStarCasasAlveroNonUnitalAt`. -/
theorem cstarCasasAlveroAt_one_nonUnital : CStarCasasAlveroNonUnitalAt.{u} 1 := by
  rw [cstarCasasAlveroNonUnitalAt_iff]
  intro A _ a _
  refine ⟨a 0, fun z ↦ ?_⟩
  simp [List.ofFn_succ]

/-- Direct degree-2 proof via Krishna's midpoint and square-zero reduction: in any (possibly
non-unital) commutative $C^*$-algebra, if `(c - a) * (c - b) = 0` and `(c - b) + (c - a) = 0`,
then `c = (2 : ℂ)⁻¹ • (a + b)`, `(b - a) * (b - a) = 0`, and hence `a = b`. -/
theorem eq_of_degree_two_common_zero {A : Type*} [NonUnitalCommCStarAlgebra A]
    {a b c : A} (hP : nonUnitalFactorProd [a, b] c = 0)
    (hPd : nonUnitalFactorDeriv [a, b] c = 0) : a = b := by
  rw [nonUnitalFactorProd_pair] at hP
  rw [nonUnitalFactorDeriv_pair] at hPd
  have hsum : c + c = a + b := by
    have h1 := congrArg (· + (a + b)) hPd
    simpa [add_assoc, add_left_comm, add_comm, sub_eq_add_neg] using h1
  have hc : c = (2 : ℂ)⁻¹ • (a + b) := by
    have h2 : (2 : ℂ) • c = a + b := by
      rw [two_smul]
      exact hsum
    calc
      c = ((2 : ℂ)⁻¹ * 2) • c := by norm_num
      _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • c) := mul_smul _ _ _
      _ = (2 : ℂ)⁻¹ • (a + b) := by rw [h2]
  have hca : (2 : ℂ) • (c - a) = b - a := by
    rw [hc, smul_sub, ← mul_smul]
    norm_num
    rw [two_smul]
    abel
  have hcb : (2 : ℂ) • (c - b) = -(b - a) := by
    rw [hc, smul_sub, ← mul_smul]
    norm_num
    rw [two_smul]
    abel
  have hsq : (b - a) * (b - a) = 0 := by
    have h22 : ((2 : ℂ) • (c - a)) * ((2 : ℂ) • (c - b)) = (b - a) * (-(b - a)) := by
      rw [hca, hcb]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_neg] at h22
    norm_num at h22
    have h4 : (b - a) * (b - a) = -((4 : ℂ) • ((c - a) * (c - b))) := by
      calc
        (b - a) * (b - a) = -(-((b - a) * (b - a))) := (neg_neg _).symm
        _ = -((4 : ℂ) • ((c - a) * (c - b))) := by rw [← h22]
    rw [h4, hP, smul_zero, neg_zero]
  exact (sub_eq_zero.mp ((sq_eq_zero_iff_eq_zero_of_nonUnitalCommCStar (b - a)).mp hsq)).symm

/-- Degree-2 $C^*$-algebraic Casas–Alvero theorem for possibly non-unital commutative
$C^*$-algebras. -/
theorem degree_two_cstarCasasAlvero_nonUnital {A : Type*} [NonUnitalCommCStarAlgebra A]
    (a : Fin 2 → A) (b : A) (hP : nonUnitalFactorProd (List.ofFn a) b = 0)
    (hPd : nonUnitalFactorDeriv (List.ofFn a) b = 0) :
    ∃ c : A, ∀ z : A, nonUnitalFactorProd (List.ofFn a) z = nonUnitalPow (z - c) 2 := by
  have hlist : List.ofFn a = [a 0, a 1] := by simp [List.ofFn_succ]
  rw [hlist] at hP hPd ⊢
  have ha : a 0 = a 1 := eq_of_degree_two_common_zero hP hPd
  refine ⟨a 0, fun z ↦ ?_⟩
  rw [ha, nonUnitalFactorProd_pair, nonUnitalPow_two]

/-- Degree-2 $C^*$-algebraic Casas–Alvero theorem for unital commutative $C^*$-algebras. -/
theorem degree_two_cstarCasasAlvero_unital {A : Type*} [CommCStarAlgebra A]
    (a : Fin 2 → A) (b : A) (hP : factorProd (List.ofFn a) b = 0)
    (hPd : factorDeriv (List.ofFn a) b = 0) :
    ∃ c : A, ∀ z : A, factorProd (List.ofFn a) z = (z - c) ^ 2 := by
  have hlist : List.ofFn a = [a 0, a 1] := by simp [List.ofFn_succ]
  have hP' : nonUnitalFactorProd [a 0, a 1] b = 0 := by
    rw [nonUnitalFactorProd_eq_factorProd (List.cons_ne_nil _ _) b, ← hlist]
    exact hP
  have hPd' : nonUnitalFactorDeriv [a 0, a 1] b = 0 := by
    rw [nonUnitalFactorDeriv_def, nonUnitalFactorIterDeriv_eq_factorIterDeriv (by simp) b,
      ← factorDeriv_def, ← hlist]
    exact hPd
  have ha : a 0 = a 1 := eq_of_degree_two_common_zero hP' hPd'
  refine ⟨a 0, fun z ↦ ?_⟩
  rw [hlist, ha, factorProd_pair, sq]

/-- Polynomial-ring identity in `A[X]` for the degree-2 unital $C^*$-algebraic Casas–Alvero
theorem: if `P(b) = 0` and `P'(b) = 0`, then `∏ j : Fin 2, (X - C (a j)) = (X - C c) ^ 2` for
some `c : A`. -/
theorem degree_two_poly_eq_X_sub_C_sq {A : Type*} [CommCStarAlgebra A]
    (a : Fin 2 → A) (b : A) (hP : factorProd (List.ofFn a) b = 0)
    (hPd : factorDeriv (List.ofFn a) b = 0) :
    ∃ c : A, (∏ j : Fin 2, (Polynomial.X - Polynomial.C (a j))) =
      (Polynomial.X - Polynomial.C c) ^ 2 := by
  rcases degree_two_cstarCasasAlvero_unital a b hP hPd with ⟨c, hc⟩
  exact ⟨c, (factorProd_eq_pow_iff_poly_eq a c).mp hc⟩

/-- Degree-2 case of `CStarCasasAlveroNonUnitalAt`. -/
theorem cstarCasasAlveroAt_two_nonUnital : CStarCasasAlveroNonUnitalAt.{u} 2 := by
  rw [cstarCasasAlveroNonUnitalAt_iff]
  intro A _ a hk
  rcases hk 1 le_rfl (by omega) with ⟨b, hb0, hb1⟩
  refine degree_two_cstarCasasAlvero_nonUnital a b hb0 ?_
  rw [nonUnitalFactorDeriv_def]
  exact hb1

/-- Degree-2 case of `CStarCasasAlveroUnitalAt`. -/
theorem cstarCasasAlveroAt_two_unital : CStarCasasAlveroUnitalAt.{u} 2 := by
  rw [cstarCasasAlveroUnitalAt_iff]
  intro A _ a hk
  rcases hk 1 le_rfl (by omega) with ⟨b, hb0, hb1⟩
  refine degree_two_cstarCasasAlvero_unital a b hb0 ?_
  rw [factorDeriv_def]
  exact hb1

end DegreeTwo

/-! ### 3. Unconditional Proof of the Single-Common-Zero Condition for All Degrees -/

section SingleZeroAllDegrees

private lemma eq_X_pow_of_monic_coeff_zero {n : ℕ} {Q : ℂ[X]} (hmon : Q.Monic)
    (hdeg : Q.natDegree = n) (hcoeff : ∀ k : ℕ, k < n → Q.coeff k = 0) :
    Q = Polynomial.X ^ n := by
  ext m
  rcases lt_trichotomy m n with hm | rfl | hm
  · rw [hcoeff m hm, Polynomial.coeff_X_pow]
    simp [hm.ne]
  · rw [← hdeg, Polynomial.coeff_natDegree, hmon.leadingCoeff, Polynomial.coeff_X_pow]
    simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hm), Polynomial.coeff_X_pow]
    simp [hm.ne']

/-- Over a unital commutative $C^*$-algebra `A`, if a single element `b : A` annihilates
`factorIterDeriv k (List.ofFn a) b` for all `k < n`, then every root factor `a j` equals `b`. -/
theorem eq_const_of_factorIterDeriv_eq_zero {A : Type*} [CommCStarAlgebra A]
    {n : ℕ} (a : Fin n → A) (b : A)
    (h : ∀ k : ℕ, k < n → factorIterDeriv k (List.ofFn a) b = 0) :
    ∀ j : Fin n, a j = b := by
  intro j
  refine sub_eq_zero.mp (eq_zero_of_forall_characterSpace_eq_zero (a j - b) fun χ ↦ ?_)
  let φ : A →ₐ[ℂ] ℂ := WeakDual.CharacterSpace.toAlgHom χ
  let P : ℂ[X] := ∏ i : Fin n, (Polynomial.X - Polynomial.C (φ (a i)))
  have hPmon : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
  have hPdeg : P.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _]
    simp
  let Q : ℂ[X] := Polynomial.taylor (φ b) P
  have hQmon : Q.Monic := (Polynomial.monic_taylor_iff (φ b) P).mpr hPmon
  have hQdeg : Q.natDegree = n := by rw [Polynomial.natDegree_taylor, hPdeg]
  have hQcoeff : ∀ k : ℕ, k < n → Q.coeff k = 0 := by
    intro k hk
    refine Polynomial.coeff_eq_zero_of_isRoot_iterate_derivative_zero ?_
    rw [Polynomial.iterate_derivative_taylor, Polynomial.isRoot_taylor_iff, zero_add,
      Polynomial.IsRoot]
    have hmap : factorIterDeriv k (List.ofFn (fun i ↦ φ (a i))) (φ b) =
        φ (factorIterDeriv k (List.ofFn a) b) := by
      have hlist : List.ofFn (fun i ↦ φ (a i)) = (List.ofFn a).map φ := by
        rw [List.map_ofFn]
        rfl
      rw [hlist, map_factorIterDeriv]
    rw [← factorIterDeriv_ofFn_eq_eval, hmap, h k hk, map_zero]
  have hQX : Q = Polynomial.X ^ n := eq_X_pow_of_monic_coeff_zero hQmon hQdeg hQcoeff
  have hPX : P = (Polynomial.X - Polynomial.C (φ b)) ^ n := by
    have hshift := congrArg (Polynomial.taylor (-φ b)) hQX
    simpa [Q, Polynomial.taylor_taylor, sub_eq_add_neg] using hshift
  have hPeval : P.eval (φ (a j)) = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  rw [hPX, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at hPeval
  have hdiff : φ (a j) - φ b = 0 := eq_zero_of_pow_eq_zero hPeval
  simpa [φ, map_sub] using hdiff

/-- Unconditional degree-`n` theorem for unital commutative $C^*$-algebras: if `b` annihilates all
derivatives of order `< n`, then `P(z) = (z - c)^n` on `A` for some `c : A`. -/
theorem factorProd_eq_pow_of_common_zero {A : Type*} [CommCStarAlgebra A]
    {n : ℕ} (a : Fin n → A) (b : A)
    (h : ∀ k : ℕ, k < n → factorIterDeriv k (List.ofFn a) b = 0) :
    ∃ c : A, ∀ z : A, factorProd (List.ofFn a) z = (z - c) ^ n := by
  have ha := eq_const_of_factorIterDeriv_eq_zero a b h
  refine ⟨b, fun z ↦ ?_⟩
  have hlist : List.ofFn a = List.replicate n b := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    simp [ha ⟨i, by simpa using hi1⟩]
  rw [hlist, factorProd_replicate]

/-- Polynomial-ring identity in `A[X]` for unital commutative $C^*$-algebras: if `b` annihilates
`factorIterDeriv k (List.ofFn a) b` for all `k < n`, then
`∏ j : Fin n, (Polynomial.X - Polynomial.C (a j)) = (Polynomial.X - Polynomial.C b) ^ n`. -/
theorem poly_eq_X_sub_C_pow_of_common_zero {A : Type*} [CommCStarAlgebra A]
    {n : ℕ} (a : Fin n → A) (b : A)
    (h : ∀ k : ℕ, k < n → factorIterDeriv k (List.ofFn a) b = 0) :
    (∏ j : Fin n, (Polynomial.X - Polynomial.C (a j))) =
      (Polynomial.X - Polynomial.C b) ^ n := by
  have ha := eq_const_of_factorIterDeriv_eq_zero a b h
  simp [ha]

/-- Unconditional proof of `CStarSingleZeroCasasAlveroUnital` for all degrees `n : ℕ`. -/
theorem cstarSingleZeroCasasAlvero_unital : CStarSingleZeroCasasAlveroUnital.{u} := by
  rw [cstarSingleZeroCasasAlveroUnital_iff]
  intro n
  rw [cstarSingleZeroCasasAlveroUnitalAt_iff]
  exact fun _ _ a b h ↦ factorProd_eq_pow_of_common_zero a b h

/-- Over any (possibly non-unital) commutative $C^*$-algebra `A`, if a single element `b : A`
annihilates `nonUnitalFactorIterDeriv k (List.ofFn a) b` for all `k < n`, then every root factor
`a j` equals `b`. -/
theorem eq_const_of_nonUnitalFactorIterDeriv_eq_zero {A : Type*}
    [NonUnitalCommCStarAlgebra A] {n : ℕ} (a : Fin n → A) (b : A)
    (h : ∀ k : ℕ, k < n → nonUnitalFactorIterDeriv k (List.ofFn a) b = 0) :
    ∀ j : Fin n, a j = b := by
  let inr : A → Unitization ℂ A := (↑)
  have hu : ∀ k : ℕ, k < n →
      factorIterDeriv k (List.ofFn (fun i ↦ inr (a i))) (inr b) = 0 := by
    intro k hk
    have hlist : List.ofFn (fun i ↦ inr (a i)) = (List.ofFn a).map inr := by
      rw [List.map_ofFn]
      rfl
    rw [hlist, ← inr_nonUnitalFactorIterDeriv_eq_factorIterDeriv (by simpa using hk) b,
      h k hk]
    rfl
  intro j
  exact Unitization.inr_injective (eq_const_of_factorIterDeriv_eq_zero (fun i ↦ inr (a i))
    (inr b) hu j)

/-- Unconditional theorem for possibly non-unital commutative $C^*$-algebras at positive degrees
`1 ≤ n`: if `b` annihilates all derivatives of order `< n`, then `P(z) = (z - c)^n` on `A` for
some `c : A`. -/
theorem nonUnitalFactorProd_eq_pow_of_common_zero {A : Type*}
    [NonUnitalCommCStarAlgebra A] {n : ℕ} (hn : 1 ≤ n) (a : Fin n → A) (b : A)
    (h : ∀ k : ℕ, k < n → nonUnitalFactorIterDeriv k (List.ofFn a) b = 0) :
    ∃ c : A, ∀ z : A, nonUnitalFactorProd (List.ofFn a) z = nonUnitalPow (z - c) n := by
  have ha := eq_const_of_nonUnitalFactorIterDeriv_eq_zero a b h
  refine ⟨b, fun z ↦ ?_⟩
  have hlist : List.ofFn a = List.replicate n b := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    simp [ha ⟨i, by simpa using hi1⟩]
  rw [hlist, nonUnitalFactorProd_replicate hn b z]

/-- Degree-0 case of `CStarSingleZeroCasasAlveroNonUnitalAt`. -/
theorem cstarSingleZeroCasasAlveroAt_zero_nonUnital :
    CStarSingleZeroCasasAlveroNonUnitalAt.{u} 0 := by
  rw [cstarSingleZeroCasasAlveroNonUnitalAt_iff]
  intro A _ a _ _
  refine ⟨0, fun z ↦ ?_⟩
  simp

/-- Unconditional proof of `CStarSingleZeroCasasAlveroNonUnital` for all positive degrees
`1 ≤ n`. -/
theorem cstarSingleZeroCasasAlvero_nonUnital : CStarSingleZeroCasasAlveroNonUnital.{u} := by
  rw [cstarSingleZeroCasasAlveroNonUnital_iff]
  intro n hn
  rw [cstarSingleZeroCasasAlveroNonUnitalAt_iff]
  exact fun _ _ a b h ↦ nonUnitalFactorProd_eq_pow_of_common_zero hn a b h

/-- The pairwise $C^*$-algebraic Casas–Alvero condition at degree `n` for unital commutative
$C^*$-algebras implies the corresponding single-common-zero condition. -/
theorem cstarSingleZeroCasasAlveroUnitalAt_of_cstarCasasAlveroUnitalAt {n : ℕ}
    (h : CStarCasasAlveroUnitalAt.{u} n) : CStarSingleZeroCasasAlveroUnitalAt.{u} n := by
  rw [cstarCasasAlveroUnitalAt_iff] at h
  rw [cstarSingleZeroCasasAlveroUnitalAt_iff]
  intro A _ a b hb
  refine h A a fun k hk1 hk2 ↦ ?_
  have hn : 0 < n := by omega
  refine ⟨b, ?_, hb k (by omega)⟩
  rw [← factorIterDeriv_zero]
  exact hb 0 hn

/-- For every positive degree `1 ≤ n`, the pairwise $C^*$-algebraic Casas–Alvero condition for
possibly non-unital commutative $C^*$-algebras implies the corresponding single-common-zero
condition. -/
theorem cstarSingleZeroCasasAlveroNonUnitalAt_of_cstarCasasAlveroNonUnitalAt {n : ℕ}
    (hn : 1 ≤ n) (h : CStarCasasAlveroNonUnitalAt.{u} n) :
    CStarSingleZeroCasasAlveroNonUnitalAt.{u} n := by
  rw [cstarCasasAlveroNonUnitalAt_iff] at h
  rw [cstarSingleZeroCasasAlveroNonUnitalAt_iff]
  intro A _ a b hb
  refine h A a fun k hk1 hk2 ↦ ?_
  refine ⟨b, ?_, hb k (by omega)⟩
  rw [← nonUnitalFactorIterDeriv_zero]
  exact hb 0 hn

end SingleZeroAllDegrees

end Papers.arxiv_2206_09197
