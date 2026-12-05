module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger, "A
   Linear Time, and Constant Space, Algorithm to Compute the Mixed Moments of the Multivariate
   Normal Distributions", arXiv:2202.09900, https://arxiv.org/abs/2202.09900. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2202_09900.GeneratingAndIBP

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Existence of Pure Polynomial-Coefficient Recurrences in Every Coordinate Direction

Formalizes the existence of pure coordinate-direction recurrences with polynomial coefficients in
`(m_1, ..., m_k)` for the mixed moments of any centered `k`-variate normal distribution (and,
more generally, for symbolic mixed moments `symMixedMoment C` of any symmetric matrix `C`),
corresponding to Ekhad and Zeilberger (`arXiv:2202.09900`, lines 130–132).

## Main declarations

- `Papers.arxiv_2202_09900.exists_pure_recurrence_symMixedMoment_field`: for any symmetric
  matrix `C : Matrix (Fin k) (Fin k) K` over a characteristic-zero field `K` and any coordinate
  direction `r : Fin k`, there exist `L : ℕ` and multivariate polynomials
  `P s : MvPolynomial (Fin k) K` (`s : Fin (L + 1)`) with `P (Fin.last L) ≠ 0` such that
  `∑ s, MvPolynomial.eval (fun i ↦ (m i : K)) (P s) *`
  `symMixedMoment C (Function.update m r (m r + s)) = 0` for all `m : Fin k → ℕ`.
- `Papers.arxiv_2202_09900.exists_pure_recurrence_symMixedMoment`: the corresponding result over
  any characteristic-zero commutative domain `R` (covering symbolic covariance polynomial rings
  such as `MvPolynomial σ ℚ`).
- `Papers.arxiv_2202_09900.exists_pure_recurrence_mixedMoment`: the corresponding pure
  recurrence existence for the analytic mixed moments `mixedMoment C` of any positive-semidefinite
  real covariance matrix `C`.

## Source correspondence

- `main.tex`: lines 130–132 (existence of pure recurrences with
  polynomial coefficients in `m_1, ..., m_k` in each discrete coordinate direction).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators Nat

namespace Papers.arxiv_2202_09900

section OperatorAlgebra

private lemma pderiv_coeToMvPowerSeries {K : Type*} [CommRing K] {k : ℕ}
    (r : Fin k) (P : MvPolynomial (Fin k) K) :
    MvPowerSeries.pderiv r (P : MvPowerSeries (Fin k) K) =
      ((MvPolynomial.pderiv r P : MvPolynomial (Fin k) K) : MvPowerSeries (Fin k) K) :=
  MvPowerSeries.pderiv_coe P

private noncomputable def linCombPoly {K : Type*} [CommRing K] {k : ℕ}
    (C : Matrix (Fin k) (Fin k) K) (i : Fin k) : MvPolynomial (Fin k) K :=
  ∑ j : Fin k, MvPolynomial.C (C i j) * MvPolynomial.X j

private noncomputable def polyDiffOp {K : Type*} [CommRing K] {k : ℕ}
    (C : Matrix (Fin k) (Fin k) K) (i : Fin k) :
    MvPolynomial (Fin k) K →ₗ[K] MvPolynomial (Fin k) K where
  toFun P := MvPolynomial.pderiv i P + linCombPoly C i * P
  map_add' P Q := by simp only [map_add, mul_add]; ring
  map_smul' a P := by
    simp only [RingHom.id_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq,
      MvPolynomial.pderiv_C_mul]
    ring

private noncomputable def polyEulerOp {K : Type*} [CommRing K] {k : ℕ}
    (C : Matrix (Fin k) (Fin k) K) (i : Fin k) :
    MvPolynomial (Fin k) K →ₗ[K] MvPolynomial (Fin k) K where
  toFun P := MvPolynomial.X i * polyDiffOp C i P
  map_add' P Q := by simp only [map_add, mul_add]
  map_smul' a P := by
    rw [map_smul]
    simp only [RingHom.id_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    ring

private lemma totalDegree_X_le {K : Type*} [CommRing K] {k : ℕ} (i : Fin k) :
    (MvPolynomial.X i : MvPolynomial (Fin k) K).totalDegree ≤ 1 := by
  rcases subsingleton_or_nontrivial K with _ | _
  · simp [Subsingleton.elim (MvPolynomial.X i : MvPolynomial (Fin k) K) 0]
  · exact (MvPolynomial.totalDegree_X i).le

private lemma totalDegree_linCombPoly_le {K : Type*} [CommRing K] {k : ℕ}
    (C : Matrix (Fin k) (Fin k) K) (i : Fin k) :
    (linCombPoly C i).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦ ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact totalDegree_X_le j)

private lemma totalDegree_pderiv_le {K : Type*} [CommRing K] {k : ℕ}
    (i : Fin k) (P : MvPolynomial (Fin k) K) :
    (MvPolynomial.pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  refine (Finset.sup_le fun d hd ↦ ?_)
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hd
  have hsup : d + Finsupp.single i 1 ∈ P.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0
    simp [h0] at hd
  have hle := MvPolynomial.le_totalDegree hsup
  have h1 : d.sum (fun _ n ↦ n) ≤ (d + Finsupp.single i 1).sum (fun _ n ↦ n) := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    exact Nat.le_add_right _ _
  exact h1.trans hle

private lemma totalDegree_polyDiffOp_le {K : Type*} [CommRing K] {k : ℕ}
    (C : Matrix (Fin k) (Fin k) K) (i : Fin k) (P : MvPolynomial (Fin k) K) :
    (polyDiffOp C i P).totalDegree ≤ P.totalDegree + 1 := by
  dsimp [polyDiffOp]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_pderiv_le i P).trans (Nat.le_succ _)
  · exact (MvPolynomial.totalDegree_mul _ _).trans
      ((Nat.add_le_add_right (totalDegree_linCombPoly_le C i) _).trans (by omega))

private lemma totalDegree_polyEulerOp_le {K : Type*} [CommRing K] {k : ℕ}
    (C : Matrix (Fin k) (Fin k) K) (i : Fin k) (P : MvPolynomial (Fin k) K) :
    (polyEulerOp C i P).totalDegree ≤ P.totalDegree + 2 := by
  dsimp [polyEulerOp]
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    have h1 := totalDegree_X_le (K := K) i
    have h2 := totalDegree_polyDiffOp_le C i P
    omega)

private lemma totalDegree_X_mul_le {K : Type*} [CommRing K] {k : ℕ}
    (r : Fin k) (P : MvPolynomial (Fin k) K) :
    (MvPolynomial.X r * P).totalDegree ≤ P.totalDegree + 1 := by
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    have h1 := totalDegree_X_le (K := K) r
    omega)

private lemma pderiv_coe_mul_mvExpQuad {K : Type*} [Field K] [CharZero K] {k : ℕ}
    {C : Matrix (Fin k) (Fin k) K} (hCsym : C.IsSymm) (i : Fin k)
    (P : MvPolynomial (Fin k) K) :
    MvPowerSeries.pderiv i ((P : MvPowerSeries (Fin k) K) * mvExpQuad C) =
      ((polyDiffOp C i P : MvPolynomial (Fin k) K) : MvPowerSeries (Fin k) K) * mvExpQuad C := by
  rw [Derivation.leibniz, pderiv_coeToMvPowerSeries, pderiv_mvExpQuad hCsym i]
  have hlin : ((linCombPoly C i : MvPolynomial (Fin k) K) : MvPowerSeries (Fin k) K) =
      ∑ j : Fin k, C i j • (MvPowerSeries.X j : MvPowerSeries (Fin k) K) := by
    rw [linCombPoly, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C, MvPolynomial.coe_X,
      MvPowerSeries.smul_eq_C_mul]
  change (P : MvPowerSeries (Fin k) K) •
        ((∑ j : Fin k, C i j • MvPowerSeries.X j) * mvExpQuad C) +
      mvExpQuad C •
        ((MvPolynomial.pderiv i P : MvPolynomial (Fin k) K) : MvPowerSeries (Fin k) K) =
    ((MvPolynomial.pderiv i P + linCombPoly C i * P : MvPolynomial (Fin k) K) :
      MvPowerSeries (Fin k) K) * mvExpQuad C
  rw [MvPolynomial.coe_add, MvPolynomial.coe_mul, hlin]
  simp only [smul_eq_mul]
  ring

private lemma euler_coe_mul_mvExpQuad {K : Type*} [Field K] [CharZero K] {k : ℕ}
    {C : Matrix (Fin k) (Fin k) K} (hCsym : C.IsSymm) (i : Fin k)
    (P : MvPolynomial (Fin k) K) :
    MvPowerSeries.X i * MvPowerSeries.pderiv i ((P : MvPowerSeries (Fin k) K) * mvExpQuad C) =
      ((polyEulerOp C i P : MvPolynomial (Fin k) K) : MvPowerSeries (Fin k) K) * mvExpQuad C := by
  rw [pderiv_coe_mul_mvExpQuad hCsym i P]
  dsimp [polyEulerOp]
  rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, mul_assoc]

private lemma coeff_X_mul_pderiv {K : Type*} [CommRing K] {k : ℕ}
    (i : Fin k) (G : MvPowerSeries (Fin k) K) (d : Fin k →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.X i * MvPowerSeries.pderiv i G) =
      (d i : K) * MvPowerSeries.coeff d G := by
  classical
  change MvPowerSeries.coeff d (MvPowerSeries.monomial (Finsupp.single i 1) 1 *
    MvPowerSeries.pderiv i G) = _
  rw [MvPowerSeries.coeff_monomial_mul, one_mul]
  by_cases hdi : d i = 0
  · have hnot : ¬ Finsupp.single i 1 ≤ d := by
      intro hle
      have h1 : 1 ≤ d i := by simpa using hle i
      omega
    simp [hdi, hnot]
  · have hle : Finsupp.single i 1 ≤ d := by
      intro j
      by_cases hj : j = i
      · subst hj; simpa using Nat.one_le_iff_ne_zero.mpr hdi
      · simp [Finsupp.single_eq_of_ne hj]
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hle).elim), MvPowerSeries.coeff_pderiv]
    have hsub : (d - Finsupp.single i 1) + Finsupp.single i 1 = d := by
      ext j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [hj]
    have hval : (((d - Finsupp.single i 1 : Fin k →₀ ℕ) i : K) + 1) = (d i : K) := by
      have h1 : 1 ≤ d i := Nat.one_le_iff_ne_zero.mpr hdi
      have hnat : (d - Finsupp.single i 1 : Fin k →₀ ℕ) i + 1 = d i := by
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      calc (((d - Finsupp.single i 1 : Fin k →₀ ℕ) i : K) + 1)
          = (((d - Finsupp.single i 1 : Fin k →₀ ℕ) i + 1 : ℕ) : K) := by push_cast; rfl
        _ = (d i : K) := by rw [hnat]
    rw [hsub, hval, mul_comm]

private lemma coeff_iterate_euler {K : Type*} [CommRing K] {k : ℕ}
    (i : Fin k) (n : ℕ) (G : MvPowerSeries (Fin k) K) (d : Fin k →₀ ℕ) :
    MvPowerSeries.coeff d ((fun H ↦ MvPowerSeries.X i * MvPowerSeries.pderiv i H)^[n] G) =
      (d i : K) ^ n * MvPowerSeries.coeff d G := by
  induction n generalizing G with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', coeff_X_mul_pderiv, ih]
    ring

private lemma coeff_iterate_pderiv {K : Type*} [CommRing K] {k : ℕ}
    (r : Fin k) (b : ℕ) (G : MvPowerSeries (Fin k) K) (d : Fin k →₀ ℕ) :
    MvPowerSeries.coeff d ((MvPowerSeries.pderiv r)^[b] G) =
      (∏ j ∈ Finset.range b, ((d r : K) + j + 1)) *
        MvPowerSeries.coeff (d + Finsupp.single r b) G := by
  induction b generalizing d with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply', MvPowerSeries.coeff_pderiv, ih,
      Finset.prod_range_succ']
    have hadd : (d + Finsupp.single r 1) + Finsupp.single r b = d + Finsupp.single r (b + 1) := by
      rw [add_assoc, ← Finsupp.single_add, add_comm 1 b]
    have hprod : (∏ j ∈ Finset.range b, (((d + Finsupp.single r 1 : Fin k →₀ ℕ) r : K) + j + 1)) =
        ∏ j ∈ Finset.range b, ((d r : K) + (j + 1 : ℕ) + 1) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Nat.cast_add,
        Nat.cast_one]
      ring
    rw [hadd, hprod]
    simp only [Nat.cast_zero, add_zero]
    ring

private lemma coeff_X_pow_mul {K : Type*} [CommRing K] {k : ℕ}
    (r : Fin k) (a : ℕ) (G : MvPowerSeries (Fin k) K) (d : Fin k →₀ ℕ) (ha : a ≤ d r) :
    MvPowerSeries.coeff d ((MvPowerSeries.X r) ^ a * G) =
      MvPowerSeries.coeff (d - Finsupp.single r a) G := by
  classical
  induction a generalizing d with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_assoc]
    change MvPowerSeries.coeff d (MvPowerSeries.monomial (Finsupp.single r 1) 1 *
      ((MvPowerSeries.X r) ^ a * G)) = _
    have hle : Finsupp.single r 1 ≤ d := by
      intro j
      by_cases hj : j = r
      · rw [hj, Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne hj]; exact Nat.zero_le _
    rw [MvPowerSeries.coeff_monomial_mul, one_mul, ite_eq_left_iff.mpr (fun h ↦ (h hle).elim)]
    have ha' : a ≤ (d - Finsupp.single r 1 : Fin k →₀ ℕ) r := by
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    rw [ih (d - Finsupp.single r 1) ha']
    congr 2
    ext j
    rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.tsub_apply]
    by_cases hj : j = r
    · rw [hj, Finsupp.single_eq_same, Finsupp.single_eq_same, Finsupp.single_eq_same]
      omega
    · rw [Finsupp.single_eq_of_ne hj, tsub_zero, Finsupp.single_eq_of_ne hj,
        Finsupp.single_eq_of_ne hj, tsub_zero]

private noncomputable def applyEulerTuple {K : Type*} [CommRing K] {k : ℕ}
    (C : Matrix (Fin k) (Fin k) K) (r : Fin k) (α : Fin k → ℕ)
    (P : MvPolynomial (Fin k) K) : MvPolynomial (Fin k) K :=
  (List.ofFn fun i : Fin k ↦ (i, α i)).foldr
    (fun ia acc ↦ if ia.1 = r then acc else (polyEulerOp C ia.1)^[ia.2] acc) P

private noncomputable def applyEulerTupleSeries {K : Type*} [CommRing K] {k : ℕ}
    (r : Fin k) (α : Fin k → ℕ) (G : MvPowerSeries (Fin k) K) : MvPowerSeries (Fin k) K :=
  (List.ofFn fun i : Fin k ↦ (i, α i)).foldr
    (fun ia acc ↦ if ia.1 = r then acc else
      (fun H ↦ MvPowerSeries.X ia.1 * MvPowerSeries.pderiv ia.1 H)^[ia.2] acc) G

private lemma totalDegree_iterate_polyEulerOp_le {K : Type*} [CommRing K] {k : ℕ}
    (C : Matrix (Fin k) (Fin k) K) (i : Fin k) (n : ℕ) (P : MvPolynomial (Fin k) K) :
    ((polyEulerOp C i)^[n] P).totalDegree ≤ P.totalDegree + 2 * n := by
  induction n generalizing P with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (polyEulerOp C i P)).trans (by
      have h := totalDegree_polyEulerOp_le C i P
      omega)

private lemma totalDegree_iterate_polyDiffOp_le {K : Type*} [CommRing K] {k : ℕ}
    (C : Matrix (Fin k) (Fin k) K) (i : Fin k) (n : ℕ) (P : MvPolynomial (Fin k) K) :
    ((polyDiffOp C i)^[n] P).totalDegree ≤ P.totalDegree + n := by
  induction n generalizing P with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (polyDiffOp C i P)).trans (by
      have h := totalDegree_polyDiffOp_le C i P
      omega)

private lemma totalDegree_X_pow_mul_le {K : Type*} [CommRing K] {k : ℕ}
    (r : Fin k) (a : ℕ) (P : MvPolynomial (Fin k) K) :
    ((MvPolynomial.X r) ^ a * P).totalDegree ≤ P.totalDegree + a := by
  induction a generalizing P with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_assoc]
    exact (totalDegree_X_mul_le r _).trans (by
      have h := ih P
      omega)

private lemma totalDegree_foldr_euler_le {K : Type*} [CommRing K] {k : ℕ}
    (C : Matrix (Fin k) (Fin k) K) (r : Fin k) (l : List (Fin k × ℕ))
    (P : MvPolynomial (Fin k) K) :
    (l.foldr (fun ia acc ↦
        if ia.1 = r then acc else (polyEulerOp C ia.1)^[ia.2] acc) P).totalDegree ≤
      P.totalDegree + 2 * (l.map (fun ia ↦ if ia.1 = r then 0 else ia.2)).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    split_ifs with h
    · exact ih.trans (by omega)
    · exact (totalDegree_iterate_polyEulerOp_le C hd.1 hd.2 _).trans (by omega)

private lemma totalDegree_applyEulerTuple_le {K : Type*} [CommRing K] {k : ℕ}
    (C : Matrix (Fin k) (Fin k) K) (r : Fin k) (α : Fin k → ℕ)
    (P : MvPolynomial (Fin k) K) :
    (applyEulerTuple C r α P).totalDegree ≤
      P.totalDegree + 2 * ∑ i ∈ Finset.univ.erase r, α i := by
  have hsum : (List.map (fun ia : Fin k × ℕ ↦ if ia.1 = r then 0 else ia.2)
      (List.ofFn fun i : Fin k ↦ (i, α i))).sum = ∑ i ∈ Finset.univ.erase r, α i := by
    rw [List.map_ofFn]
    have hcomp : (fun x : Fin k ↦ if x = r then 0 else α x) =
        fun x : Fin k ↦ if x ∈ Finset.univ.erase r then α x else 0 := by
      ext x
      by_cases hx : x = r <;> simp [hx]
    simp only [Function.comp_def, Fin.sum_ofFn]
    rw [Finset.sum_congr rfl fun x _ ↦ congrFun hcomp x, Finset.sum_ite_mem,
      Finset.univ_inter]
  exact (totalDegree_foldr_euler_le C r _ P).trans (by rw [hsum])

private lemma foldr_euler_coe_mul_mvExpQuad {K : Type*} [Field K] [CharZero K] {k : ℕ}
    {C : Matrix (Fin k) (Fin k) K} (hCsym : C.IsSymm) (r : Fin k)
    (l : List (Fin k × ℕ)) :
    l.foldr (fun ia acc ↦ if ia.1 = r then acc else
        (fun H ↦ MvPowerSeries.X ia.1 * MvPowerSeries.pderiv ia.1 H)^[ia.2] acc)
      (mvExpQuad C) =
      ((l.foldr (fun ia acc ↦ if ia.1 = r then acc else (polyEulerOp C ia.1)^[ia.2] acc)
        (1 : MvPolynomial (Fin k) K) : MvPolynomial (Fin k) K) : MvPowerSeries (Fin k) K) *
          mvExpQuad C := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    split_ifs with h
    · exact ih
    · rw [ih]
      clear ih
      set Q : MvPolynomial (Fin k) K :=
        tl.foldr (fun ia acc ↦ if ia.1 = r then acc else (polyEulerOp C ia.1)^[ia.2] acc) 1
      have hstep : ∀ n : ℕ,
          (fun H ↦ MvPowerSeries.X hd.1 * MvPowerSeries.pderiv hd.1 H)^[n]
            ((Q : MvPowerSeries (Fin k) K) * mvExpQuad C) =
          (((polyEulerOp C hd.1)^[n] Q : MvPolynomial (Fin k) K) : MvPowerSeries (Fin k) K) *
            mvExpQuad C := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihn,
            euler_coe_mul_mvExpQuad hCsym hd.1]
      exact hstep hd.2

private lemma applyEulerTupleSeries_eq {K : Type*} [Field K] [CharZero K] {k : ℕ}
    {C : Matrix (Fin k) (Fin k) K} (hCsym : C.IsSymm) (r : Fin k) (α : Fin k → ℕ) :
    applyEulerTupleSeries r α (mvExpQuad C) =
      ((applyEulerTuple C r α 1 : MvPolynomial (Fin k) K) : MvPowerSeries (Fin k) K) *
        mvExpQuad C :=
  foldr_euler_coe_mul_mvExpQuad hCsym r _

private lemma coeff_foldr_euler_series {K : Type*} [CommRing K] {k : ℕ}
    (r : Fin k) (l : List (Fin k × ℕ)) (G : MvPowerSeries (Fin k) K) (d : Fin k →₀ ℕ) :
    MvPowerSeries.coeff d
      (l.foldr (fun ia acc ↦ if ia.1 = r then acc else
        (fun H ↦ MvPowerSeries.X ia.1 * MvPowerSeries.pderiv ia.1 H)^[ia.2] acc) G) =
      (l.map (fun ia ↦ if ia.1 = r then 1 else (d ia.1 : K) ^ ia.2)).prod *
        MvPowerSeries.coeff d G := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons]
    split_ifs with h
    · simp [ih]
    · rw [coeff_iterate_euler, ih, mul_assoc]

private lemma coeff_applyEulerTupleSeries {K : Type*} [CommRing K] {k : ℕ}
    (r : Fin k) (α : Fin k → ℕ) (G : MvPowerSeries (Fin k) K) (d : Fin k →₀ ℕ) :
    MvPowerSeries.coeff d (applyEulerTupleSeries r α G) =
      (∏ i ∈ Finset.univ.erase r, (d i : K) ^ α i) * MvPowerSeries.coeff d G := by
  rw [applyEulerTupleSeries, coeff_foldr_euler_series, List.map_ofFn]
  congr 1
  simp only [Function.comp_def, Fin.prod_ofFn]
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ r)]
  simp only [↓reduceIte, mul_one]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hir : i ≠ r := (Finset.mem_erase.mp hi).1
  simp [hir]

private noncomputable def opPoly {K : Type*} [CommRing K] {k : ℕ}
    (C : Matrix (Fin k) (Fin k) K) (r : Fin k) (a b : ℕ) (α : Fin k → ℕ) :
    MvPolynomial (Fin k) K :=
  (MvPolynomial.X r) ^ a * (polyDiffOp C r)^[b] (applyEulerTuple C r α 1)

private noncomputable def opSeries {K : Type*} [CommRing K] {k : ℕ}
    (r : Fin k) (a b : ℕ) (α : Fin k → ℕ) (G : MvPowerSeries (Fin k) K) :
    MvPowerSeries (Fin k) K :=
  (MvPowerSeries.X r) ^ a * (MvPowerSeries.pderiv r)^[b] (applyEulerTupleSeries r α G)

private lemma opSeries_eq_opPoly_mul {K : Type*} [Field K] [CharZero K] {k : ℕ}
    {C : Matrix (Fin k) (Fin k) K} (hCsym : C.IsSymm) (r : Fin k) (a b : ℕ) (α : Fin k → ℕ) :
    opSeries r a b α (mvExpQuad C) =
      ((opPoly C r a b α : MvPolynomial (Fin k) K) : MvPowerSeries (Fin k) K) * mvExpQuad C := by
  dsimp [opSeries, opPoly]
  rw [applyEulerTupleSeries_eq hCsym r α]
  have hb : ∀ P : MvPolynomial (Fin k) K,
      (MvPowerSeries.pderiv r)^[b] ((P : MvPowerSeries (Fin k) K) * mvExpQuad C) =
        (((polyDiffOp C r)^[b] P : MvPolynomial (Fin k) K) : MvPowerSeries (Fin k) K) *
          mvExpQuad C := by
    induction b with
    | zero => intro P; simp
    | succ b ih =>
      intro P
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        pderiv_coe_mul_mvExpQuad hCsym r]
  rw [hb]
  rw [MvPolynomial.coe_mul, MvPolynomial.coe_pow, MvPolynomial.coe_X, mul_assoc]

private lemma totalDegree_opPoly_le {K : Type*} [CommRing K] {k : ℕ}
    (C : Matrix (Fin k) (Fin k) K) (r : Fin k) (a b : ℕ) (α : Fin k → ℕ) :
    (opPoly C r a b α).totalDegree ≤ a + b + 2 * ∑ i ∈ Finset.univ.erase r, α i := by
  dsimp [opPoly]
  refine (totalDegree_X_pow_mul_le r a _).trans ?_
  have h1 := totalDegree_iterate_polyDiffOp_le C r b (applyEulerTuple C r α 1)
  have h2 := totalDegree_applyEulerTuple_le C r α (1 : MvPolynomial (Fin k) K)
  simp only [MvPolynomial.totalDegree_one, zero_add] at h2
  omega

private lemma nat_factorial_sub_mul_prod {n a : ℕ} (ha : a ≤ n) :
    (n - a)! * (∏ j ∈ Finset.range a, (n - j)) = n ! := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.prod_range_succ, ← mul_assoc]
    have hle : a ≤ n := Nat.le_of_succ_le ha
    have hfac : (n - (a + 1))! * (n - a) = (n - a)! := by
      have hpos : n - a ≠ 0 := by omega
      have hpred : n - (a + 1) = (n - a) - 1 := by omega
      rw [hpred, mul_comm]
      exact Nat.mul_factorial_pred hpos
    have heq : (n - (a + 1))! * (∏ j ∈ Finset.range a, (n - j)) * (n - a) =
        ((n - (a + 1))! * (n - a)) * (∏ j ∈ Finset.range a, (n - j)) := by ring
    rw [heq, hfac, ih hle]

private lemma nat_factorial_add_prod {u b : ℕ} :
    u ! * (∏ j ∈ Finset.range b, (u + j + 1)) = (u + b)! := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih]
    have hadd : u + (b + 1) = (u + b) + 1 := by omega
    rw [hadd, Nat.factorial_succ (u + b)]
    ring

private lemma coeff_opSeries_mvExpQuad {K : Type*} [Field K] [CharZero K] {k : ℕ}
    (C : Matrix (Fin k) (Fin k) K) (r : Fin k) (M a b : ℕ) (ha : a ≤ M) (α : Fin k → ℕ)
    (m : Fin k → ℕ) :
    let mM : Fin k → ℕ := Function.update m r (m r + M)
    let d' : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm mM
    ((mM r)! : K) * (∏ i ∈ Finset.univ.erase r, ((m i)! : K)) *
        MvPowerSeries.coeff d' (opSeries r a b α (mvExpQuad C)) =
      (∏ j ∈ Finset.range a, ((m r + M - j : ℕ) : K)) *
        (∏ i ∈ Finset.univ.erase r, (m i : K) ^ α i) *
        symMixedMoment C (Function.update m r (m r + (M - a + b))) := by
  intro mM d'
  have hd'_r : d' r = m r + M := by simp [d', mM]
  have hd'_ne (i : Fin k) (hi : i ≠ r) : d' i = m i := by simp [d', mM, hi]
  have ha_d' : a ≤ d' r := by rw [hd'_r]; omega
  let e₀ : Fin k →₀ ℕ := d' - Finsupp.single r a
  let e : Fin k →₀ ℕ := e₀ + Finsupp.single r b
  have he_r : e r = m r + (M - a + b) := by
    simp only [e, e₀, Finsupp.coe_add, Pi.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
      hd'_r]
    omega
  have he_ne (i : Fin k) (hi : i ≠ r) : e i = m i := by
    simp [e, e₀, Finsupp.single_eq_of_ne hi, hd'_ne i hi]
  have he_fun : (e : Fin k → ℕ) = Function.update m r (m r + (M - a + b)) := by
    ext i
    by_cases hi : i = r
    · subst hi; simp [he_r]
    · simp [he_ne i hi, hi]
  have he₀_r : e₀ r = m r + M - a := by
    simp [e₀, hd'_r]
  rw [opSeries, coeff_X_pow_mul r a _ d' ha_d', coeff_iterate_pderiv r b _ e₀,
    coeff_applyEulerTupleSeries r α _ e, coeff_mvExpQuad_eq_symMixedMoment_div_factorial, he_fun]
  have hprod_e_all :
      (algebraMap ℚ K
          (∏ i : Fin k, ((Function.update m r (m r + (M - a + b)) i)! : ℚ))⁻¹) *
        ((∏ i ∈ Finset.univ.erase r, ((m i)! : K)) * ((e r)! : K)) = 1 := by
    have hprod_nat : (∏ i : Fin k, (Function.update m r (m r + (M - a + b)) i)!) =
        (∏ i ∈ Finset.univ.erase r, (m i)!) * (e r)! := by
      rw [← Finset.prod_erase_mul Finset.univ
        (fun i ↦ (Function.update m r (m r + (M - a + b)) i)!) (Finset.mem_univ r),
        Function.update_self, he_r]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    have hne : ((∏ i : Fin k, ((Function.update m r (m r + (M - a + b)) i)! : ℚ))) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hcast : ((∏ i ∈ Finset.univ.erase r, ((m i)! : K)) * ((e r)! : K)) =
        algebraMap ℚ K
          (∏ i : Fin k, ((Function.update m r (m r + (M - a + b)) i)! : ℚ)) := by
      have hrat : (∏ i : Fin k, ((Function.update m r (m r + (M - a + b)) i)! : ℚ)) =
          (((∏ i ∈ Finset.univ.erase r, (m i)!) * (e r)! : ℕ) : ℚ) := by
        rw [← hprod_nat, Nat.cast_prod]
      rw [hrat, map_natCast]
      simp
    rw [hcast, ← map_mul, inv_mul_cancel₀ hne, map_one]
  have hfac1 : ((mM r)! : K) =
      ((e₀ r)! : K) * ∏ j ∈ Finset.range a, ((m r + M - j : ℕ) : K) := by
    have h1 := nat_factorial_sub_mul_prod (n := m r + M) (a := a) (by omega)
    have h1' : (mM r)! = (e₀ r)! * ∏ j ∈ Finset.range a, (m r + M - j) := by
      simpa [mM, he₀_r] using h1.symm
    exact_mod_cast h1'
  have hfac2 : ((e₀ r)! : K) * (∏ j ∈ Finset.range b, ((e₀ r : K) + j + 1)) = ((e r)! : K) := by
    have h2 := nat_factorial_add_prod (u := e₀ r) (b := b)
    have h2' : (e₀ r)! * (∏ j ∈ Finset.range b, (e₀ r + j + 1)) = (e r)! := by
      have he_eq : e₀ r + b = e r := by rw [he₀_r, he_r]; omega
      simpa [he_eq] using h2
    exact_mod_cast h2'
  have hprod_other :
      (∏ i ∈ Finset.univ.erase r, (Function.update m r (m r + (M - a + b)) i : K) ^ α i) =
      ∏ i ∈ Finset.univ.erase r, (m i : K) ^ α i :=
    Finset.prod_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [hprod_other]
  calc ((mM r)! : K) * (∏ i ∈ Finset.univ.erase r, ((m i)! : K)) *
        ((∏ j ∈ Finset.range b, ((e₀ r : K) + j + 1)) *
          ((∏ i ∈ Finset.univ.erase r, (m i : K) ^ α i) *
            (symMixedMoment C (Function.update m r (m r + (M - a + b))) *
              algebraMap ℚ K
                (∏ i : Fin k, ((Function.update m r (m r + (M - a + b)) i)! : ℚ))⁻¹)))
      = (∏ j ∈ Finset.range a, ((m r + M - j : ℕ) : K)) *
          (∏ i ∈ Finset.univ.erase r, (m i : K) ^ α i) *
          symMixedMoment C (Function.update m r (m r + (M - a + b))) *
          (algebraMap ℚ K
              (∏ i : Fin k, ((Function.update m r (m r + (M - a + b)) i)! : ℚ))⁻¹ *
            ((∏ i ∈ Finset.univ.erase r, ((m i)! : K)) *
              (((e₀ r)! : K) * ∏ j ∈ Finset.range b, ((e₀ r : K) + j + 1)))) := by
        rw [hfac1]; ring
    _ = (∏ j ∈ Finset.range a, ((m r + M - j : ℕ) : K)) *
          (∏ i ∈ Finset.univ.erase r, (m i : K) ^ α i) *
          symMixedMoment C (Function.update m r (m r + (M - a + b))) := by
        rw [hfac2, hprod_e_all, mul_one]

end OperatorAlgebra

section ExistenceProof

private lemma card_ineq_pow {k : ℕ} (hk : 1 ≤ k) :
    let M : ℕ := (2 * k + 1) ^ k
    (2 * k * M + 1) ^ k < (M + 1) ^ (k + 1) := by
  intro M
  have hM_pos : 1 ≤ M := Nat.one_le_pow k (2 * k + 1) (by omega)
  have h1 : 2 * k * M + 1 ≤ (2 * k + 1) * M := by nlinarith
  have h2 : (2 * k * M + 1) ^ k ≤ ((2 * k + 1) * M) ^ k :=
    Nat.pow_le_pow_left h1 k
  have h3 : ((2 * k + 1) * M) ^ k = M ^ (k + 1) := by
    rw [mul_pow, pow_succ']
  have h4 : M ^ (k + 1) < (M + 1) ^ (k + 1) :=
    Nat.pow_lt_pow_left (Nat.lt_succ_self M) (by omega)
  exact lt_of_le_of_lt (h2.trans_eq h3) h4

private abbrev OpIdx (k M : ℕ) : Type :=
  Fin (M + 1) × Fin (M + 1) × (Fin k → Fin (M + 1))

private def opAlpha {k M : ℕ} (o : OpIdx k M) : Fin k → ℕ :=
  fun i ↦ (o.2.2 i : ℕ)

private lemma exists_nontrivial_op_relation {K : Type*} [Field K] {k : ℕ}
    (C : Matrix (Fin k) (Fin k) K) (r : Fin k) :
    let M : ℕ := (2 * k + 1) ^ k
    let SubIdx := { o : OpIdx k M // o.2.2 r = 0 }
    ∃ c : SubIdx → K,
      (∑ o : SubIdx, c o • opPoly C r (o.1.1 : ℕ) (o.1.2.1 : ℕ) (opAlpha o.1) = 0) ∧
      ∃ o₀ : SubIdx, c o₀ ≠ 0 := by
  intro M SubIdx
  have hk : 1 ≤ k := Nat.succ_le_of_lt (Fin.pos r)
  let D : ℕ := 2 * k * M
  let ExpIdx := Fin k → Fin (D + 1)
  let basisSet : Set (MvPolynomial (Fin k) K) :=
    Set.range fun e : ExpIdx ↦
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (e i : ℕ)) (1 : K)
  let W : Submodule K (MvPolynomial (Fin k) K) := Submodule.span K basisSet
  have hv_mem (o : SubIdx) :
      opPoly C r (o.1.1 : ℕ) (o.1.2.1 : ℕ) (opAlpha o.1) ∈ W := by
    have hdeg : (opPoly C r (o.1.1 : ℕ) (o.1.2.1 : ℕ) (opAlpha o.1)).totalDegree ≤ D := by
      refine (totalDegree_opPoly_le C r _ _ _).trans ?_
      have ha : (o.1.1 : ℕ) ≤ M := Nat.le_of_lt_succ o.1.1.isLt
      have hb : (o.1.2.1 : ℕ) ≤ M := Nat.le_of_lt_succ o.1.2.1.isLt
      have hsum : ∑ i ∈ Finset.univ.erase r, opAlpha o.1 i ≤ (k - 1) * M := by
        calc ∑ i ∈ Finset.univ.erase r, opAlpha o.1 i
            ≤ ∑ _i ∈ Finset.univ.erase r, M :=
              Finset.sum_le_sum fun i _ ↦ Nat.le_of_lt_succ (o.1.2.2 i).isLt
          _ = (Finset.univ.erase r : Finset (Fin k)).card * M := by simp
          _ = (k - 1) * M := by simp [Finset.card_erase_of_mem (Finset.mem_univ r)]
      have h2 : 2 * ∑ i ∈ Finset.univ.erase r, opAlpha o.1 i ≤ 2 * ((k - 1) * M) := by omega
      have hk1 : 2 * M + 2 * ((k - 1) * M) = D := by
        dsimp [D]
        have : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
        nth_rw 2 [this]
        ring
      omega
    rw [MvPolynomial.as_sum (p := opPoly C r (o.1.1 : ℕ) (o.1.2.1 : ℕ) (opAlpha o.1))]
    refine Submodule.sum_mem W fun d hd ↦ ?_
    rw [← mul_one ((opPoly C r (o.1.1 : ℕ) (o.1.2.1 : ℕ) (opAlpha o.1)).coeff d),
      ← smul_eq_mul, ← MvPolynomial.smul_monomial]
    refine Submodule.smul_mem W _ (Submodule.subset_span ?_)
    have hd_deg : ∀ i : Fin k, d i < D + 1 := by
      intro i
      have hle := MvPolynomial.le_totalDegree hd
      have hle_sum : d i ≤ d.sum (fun _ n ↦ n) := by
        have := Finsupp.single_le_sum (f := d) (g := fun _ n ↦ n) (fun _ _ ↦ Nat.zero_le _) i
        simpa [Finsupp.sum_single_index] using this
      exact Nat.lt_succ_of_le (hle_sum.trans (hle.trans hdeg))
    refine ⟨fun i ↦ ⟨d i, hd_deg i⟩, ?_⟩
    ext i
    simp
  let v : SubIdx → W := fun o ↦
    ⟨opPoly C r (o.1.1 : ℕ) (o.1.2.1 : ℕ) (opAlpha o.1), hv_mem o⟩
  have hfin : Finite basisSet := Set.finite_range _
  have hModFin : Module.Finite K W := FiniteDimensional.span_of_finite K hfin
  have hfinrank_W : Module.finrank K W ≤ (D + 1) ^ k := by
    classical
    refine (finrank_span_le_card (R := K) basisSet).trans ?_
    calc (basisSet.toFinset).card
        = (Finset.univ.image fun e : ExpIdx ↦
            MvPolynomial.monomial
              (Finsupp.equivFunOnFinite.symm fun i ↦ (e i : ℕ)) (1 : K)).card := by
          congr 1; ext x; simp [basisSet]
      _ ≤ (Finset.univ : Finset ExpIdx).card := Finset.card_image_le
      _ = (D + 1) ^ k := by simp [ExpIdx]
  have hcard_Sub : Fintype.card SubIdx = (M + 1) ^ (k + 1) := by
    let eraseSet : Finset (Fin k) := Finset.univ.erase r
    let eAlpha : { f : Fin k → Fin (M + 1) // f r = 0 } ≃ (eraseSet → Fin (M + 1)) :=
      { toFun f i := f.1 i.1
        invFun g := ⟨fun i ↦ if hi : i = r then 0 else
          g ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩, by simp⟩
        left_inv f := by
          ext i
          by_cases hi : i = r
          · subst hi; simp [f.2]
          · simp [hi]
        right_inv g := by
          ext i
          have hir : i.1 ≠ r := (Finset.mem_erase.mp i.2).1
          simp [hir] }
    let eSub : SubIdx ≃
        Fin (M + 1) × Fin (M + 1) × { f : Fin k → Fin (M + 1) // f r = 0 } :=
      { toFun o := (o.1.1, o.1.2.1, ⟨o.1.2.2, o.2⟩)
        invFun p := ⟨(p.1, p.2.1, p.2.2.1), p.2.2.2⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    rw [Fintype.card_congr eSub, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_congr eAlpha, Fintype.card_fin, Fintype.card_fun, Fintype.card_coe]
    have hcard_erase : eraseSet.card = k - 1 := by
      simp [eraseSet, Finset.card_erase_of_mem (Finset.mem_univ r)]
    rw [hcard_erase, Fintype.card_fin]
    have hpow : (M + 1) * ((M + 1) * (M + 1) ^ (k - 1)) = (M + 1) ^ (k + 1) := by
      calc (M + 1) * ((M + 1) * (M + 1) ^ (k - 1))
          = (M + 1) * ((M + 1) ^ (k - 1 + 1)) := by rw [← pow_succ']
        _ = (M + 1) * (M + 1) ^ k := by rw [Nat.sub_add_cancel hk]
        _ = (M + 1) ^ (k + 1) := (pow_succ' _ _).symm
    exact hpow
  have hlt : Module.finrank K W < Fintype.card SubIdx := by
    rw [hcard_Sub]
    exact lt_of_le_of_lt hfinrank_W (card_ineq_pow hk)
  have hnot_indep : ¬ LinearIndependent K v := fun hind ↦
    not_lt_of_ge hind.fintype_card_le_finrank hlt
  rw [Fintype.not_linearIndependent_iff] at hnot_indep
  obtain ⟨c, hc_sum, o₀, ho₀⟩ := hnot_indep
  refine ⟨c, ?_, o₀, ho₀⟩
  have hval := congrArg Subtype.val hc_sum
  simpa [v] using hval

private lemma fallingShiftPoly_prop {K : Type*} [CommRing K] [Nontrivial K] {k : ℕ}
    (r : Fin k) (M a : ℕ) :
    let Q : MvPolynomial (Fin k) K :=
      ∏ j ∈ Finset.range a, (MvPolynomial.X r + MvPolynomial.C ((M - j : ℕ) : K))
    Q.coeff (Finsupp.single r a) = 1 ∧
      ∀ d ∈ Q.support, d r ≤ a ∧ ∀ i : Fin k, i ≠ r → d i = 0 := by
  intro Q
  dsimp only [Q]
  clear Q
  induction a with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, Finsupp.single_zero]
    refine ⟨by simp, fun d hd ↦ ?_⟩
    rw [MvPolynomial.support_one, Finset.mem_singleton] at hd
    subst hd
    simp
  | succ a ih =>
    obtain ⟨hcoeff, hsupp⟩ := ih
    rw [Finset.prod_range_succ, mul_add]
    set Q := ∏ j ∈ Finset.range a, (MvPolynomial.X r + MvPolynomial.C ((M - j : ℕ) : K))
    have hcoeff_succ : Q.coeff (Finsupp.single r (a + 1)) = 0 := by
      by_contra hne
      have hmem : Finsupp.single r (a + 1) ∈ Q.support :=
        MvPolynomial.mem_support_iff.mpr hne
      have hle := (hsupp _ hmem).1
      simp at hle
    have hcoeff_mulX : (Q * MvPolynomial.X r).coeff (Finsupp.single r (a + 1)) =
        Q.coeff (Finsupp.single r a) := by
      have heq : Finsupp.single r (a + 1) = Finsupp.single r a + Finsupp.single r 1 := by
        rw [← Finsupp.single_add]
      rw [heq, MvPolynomial.coeff_mul_X]
    refine ⟨?_, ?_⟩
    · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hcoeff_mulX, hcoeff,
        MvPolynomial.C_eq_smul_one, mul_smul_comm, mul_one, MvPolynomial.coeff_smul,
        smul_eq_mul, hcoeff_succ, mul_zero, add_zero]
    · intro d hd
      classical
      have hmem := MvPolynomial.support_add hd
      rcases Finset.mem_union.mp hmem with h1 | h2
      · rw [MvPolynomial.support_mul_X] at h1
        obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp h1
        obtain ⟨her, hene⟩ := hsupp e he
        refine ⟨by simp; omega, fun i hi ↦ ?_⟩
        simp [Finsupp.single_eq_of_ne hi, hene i hi]
      · rw [MvPolynomial.C_eq_smul_one, mul_smul_comm, mul_one] at h2
        have h2' : d ∈ Q.support := MvPolynomial.support_smul h2
        obtain ⟨hdr, hdne⟩ := hsupp d h2'
        exact ⟨hdr.trans (Nat.le_succ _), hdne⟩

private lemma coeff_fallingShift_mul_otherMonomial {K : Type*} [CommRing K] [Nontrivial K]
    {k : ℕ} (r : Fin k) (M a a₁ : ℕ) (α α₁ : Fin k → ℕ) (ha : a ≤ a₁) :
    let Q : MvPolynomial (Fin k) K :=
      (∏ j ∈ Finset.range a, (MvPolynomial.X r + MvPolynomial.C ((M - j : ℕ) : K))) *
        ∏ i ∈ Finset.univ.erase r, (MvPolynomial.X i) ^ α i
    let e₁ : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm (Function.update α₁ r a₁)
    Q.coeff e₁ = if a = a₁ ∧ ∀ i ∈ Finset.univ.erase r, α i = α₁ i then 1 else 0 := by
  classical
  intro Q e₁
  set P_r : MvPolynomial (Fin k) K :=
    ∏ j ∈ Finset.range a, (MvPolynomial.X r + MvPolynomial.C ((M - j : ℕ) : K))
  let d_other : Fin k →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i ↦ if i = r then 0 else α i)
  have hother : (∏ i ∈ Finset.univ.erase r, (MvPolynomial.X i : MvPolynomial (Fin k) K) ^ α i) =
      MvPolynomial.monomial d_other 1 := by
    have heq : d_other = ∑ i ∈ Finset.univ.erase r, Finsupp.single i (α i) := by
      ext j
      simp only [d_other, Finsupp.equivFunOnFinite_symm_apply_apply, Finset.sum_apply']
      by_cases hj : j = r
      · subst hj
        simp only [↓reduceIte]
        symm
        exact Finset.sum_eq_zero fun x hx ↦ by
          have hxr : x ≠ j := (Finset.mem_erase.mp hx).1
          simp [Finsupp.single_eq_of_ne hxr.symm]
      · have hjmem : j ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
        simp only [hj, ↓reduceIte]
        rw [Finset.sum_eq_single j (fun x _ hxj ↦ by simp [Finsupp.single_eq_of_ne hxj.symm])
            (fun h ↦ (h hjmem).elim),
          Finsupp.single_eq_same]
    rw [heq, MvPolynomial.monomial_sum_one]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [MvPolynomial.X_pow_eq_monomial]
  have hQ : Q = P_r * MvPolynomial.monomial d_other 1 := by
    dsimp only [Q]; rw [hother]
  rw [hQ, MvPolynomial.coeff_mul]
  obtain ⟨hPr_coeff, hPr_supp⟩ := fallingShiftPoly_prop (K := K) r M a
  have hd_other_r : d_other r = 0 := by simp [d_other]
  have hd_other_ne (i : Fin k) (hi : i ≠ r) : d_other i = α i := by simp [d_other, hi]
  by_cases hcond : a = a₁ ∧ ∀ i ∈ Finset.univ.erase r, α i = α₁ i
  · obtain ⟨rfl, hα⟩ := hcond
    rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨rfl, hα⟩).elim)]
    have he₁_eq : Finsupp.single r a + d_other = e₁ := by
      ext i
      by_cases hi : i = r
      · subst hi; simp [e₁, hd_other_r]
      · simp [e₁, hd_other_ne i hi, hα i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩), hi]
    have hmem : (Finsupp.single r a, d_other) ∈ Finset.antidiagonal e₁ :=
      Finset.mem_antidiagonal.mpr he₁_eq
    rw [Finset.sum_eq_single (Finsupp.single r a, d_other) ?_ (fun h ↦ (h hmem).elim)]
    · rw [hPr_coeff, MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        mul_one]
    · rintro ⟨d, e⟩ hde hne
      rw [MvPolynomial.coeff_monomial]
      split_ifs with hed
      · subst hed
        exfalso
        apply hne
        have hsum := Finset.mem_antidiagonal.mp hde
        exact Prod.ext (add_right_cancel (hsum.trans he₁_eq.symm)) rfl
      · simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hcond h).elim)]
    refine Finset.sum_eq_zero fun ⟨d, e⟩ hde ↦ ?_
    rw [MvPolynomial.coeff_monomial]
    split_ifs with hed
    · subst hed
      by_cases hd0 : P_r.coeff d = 0
      · simp [hd0]
      · exfalso
        apply hcond
        have hd_mem : d ∈ P_r.support := MvPolynomial.mem_support_iff.mpr hd0
        obtain ⟨hdr, hdne⟩ := hPr_supp d hd_mem
        have heq := Finset.mem_antidiagonal.mp hde
        have hr_eq := congrArg (fun f : Fin k →₀ ℕ ↦ f r) heq
        simp only [Finsupp.coe_add, Pi.add_apply, hd_other_r, add_zero, e₁,
          Finsupp.equivFunOnFinite_symm_apply_apply, Function.update_self] at hr_eq
        have ha_eq : a = a₁ := by omega
        refine ⟨ha_eq, fun i hi ↦ ?_⟩
        have hir : i ≠ r := (Finset.mem_erase.mp hi).1
        have hi_eq := congrArg (fun f : Fin k →₀ ℕ ↦ f i) heq
        simp only [Finsupp.coe_add, Pi.add_apply, hdne i hir, zero_add, hd_other_ne i hir, e₁,
          Finsupp.equivFunOnFinite_symm_apply_apply, Function.update_of_ne hir] at hi_eq
        exact hi_eq
    · simp

private lemma trim_pure_recurrence {K : Type*} [CommRing K] {k : ℕ}
    (f : (Fin k → ℕ) → K) (r : Fin k) (N : ℕ)
    (P : Fin (N + 1) → MvPolynomial (Fin k) K)
    (hnonzero : ∃ s : Fin (N + 1), P s ≠ 0)
    (hrec : ∀ m : Fin k → ℕ,
      ∑ s : Fin (N + 1),
        MvPolynomial.eval (fun i ↦ (m i : K)) (P s) *
          f (Function.update m r (m r + s)) = 0) :
    ∃ (L : ℕ) (Q : Fin (L + 1) → MvPolynomial (Fin k) K),
      Q (Fin.last L) ≠ 0 ∧
      ∀ m : Fin k → ℕ,
        ∑ s : Fin (L + 1),
          MvPolynomial.eval (fun i ↦ (m i : K)) (Q s) *
            f (Function.update m r (m r + s)) = 0 := by
  classical
  let S : Finset (Fin (N + 1)) := Finset.univ.filter fun s ↦ P s ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨s, hs⟩ := hnonzero
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  let sMax : Fin (N + 1) := S.max' hS
  let L : ℕ := sMax.1
  have hLN : L ≤ N := Nat.le_of_lt_succ sMax.isLt
  let Q : Fin (L + 1) → MvPolynomial (Fin k) K := fun s ↦ P ⟨s.1, by omega⟩
  refine ⟨L, Q, ?_, ?_⟩
  · have hmem := Finset.max'_mem S hS
    exact (Finset.mem_filter.mp hmem).2
  · intro m
    have hsum :
        ∑ s : Fin (L + 1),
          MvPolynomial.eval (fun i ↦ (m i : K)) (Q s) * f (Function.update m r (m r + s)) =
        ∑ s : Fin (N + 1),
          MvPolynomial.eval (fun i ↦ (m i : K)) (P s) * f (Function.update m r (m r + s)) := by
      refine Finset.sum_bij_ne_zero (fun s _ _ ↦ ⟨s.1, by omega⟩)
        (fun _ _ _ ↦ Finset.mem_univ _)
        (fun a _ _ b _ _ h ↦ Fin.ext (Fin.mk.inj h)) ?_ (fun _ _ _ ↦ rfl)
      intro s _ hs_nz
      have hPs_nz : P s ≠ 0 := by
        intro h0
        simp [h0] at hs_nz
      have hs_mem : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hPs_nz⟩
      have hs_le : s ≤ sMax := Finset.le_max' S s hs_mem
      have hs_val : s.1 < L + 1 := Nat.lt_succ_of_le hs_le
      exact ⟨⟨s.1, hs_val⟩, Finset.mem_univ _, hs_nz, Fin.ext rfl⟩
    rw [hsum, hrec m]

/-- **Existence of Pure Recurrences in Every Coordinate Direction (Field Case)**:
for any symmetric matrix `C : Matrix (Fin k) (Fin k) K` over a characteristic-zero field `K`
and any coordinate direction `r : Fin k`, there exist a recurrence order `L : ℕ` and
polynomials `P : Fin (L + 1) → MvPolynomial (Fin k) K` with `P (Fin.last L) ≠ 0` such that
`∑ s, eval m (P s) * symMixedMoment C (m + s e_r) = 0` for all `m : Fin k → ℕ`. -/
theorem exists_pure_recurrence_symMixedMoment_field {K : Type*} [Field K] [CharZero K] {k : ℕ}
    {C : Matrix (Fin k) (Fin k) K} (hCsym : C.IsSymm) (r : Fin k) :
    ∃ (L : ℕ) (P : Fin (L + 1) → MvPolynomial (Fin k) K),
      P (Fin.last L) ≠ 0 ∧
      ∀ m : Fin k → ℕ,
        ∑ s : Fin (L + 1),
          MvPolynomial.eval (fun i ↦ (m i : K)) (P s) *
            symMixedMoment C (Function.update m r (m r + s)) = 0 := by
  classical
  let M : ℕ := (2 * k + 1) ^ k
  let SubIdx := { o : OpIdx k M // o.2.2 r = 0 }
  obtain ⟨c, hc_sum, o₀, hc_o₀⟩ := exists_nontrivial_op_relation C r
  let termPoly (o : SubIdx) : MvPolynomial (Fin k) K :=
    MvPolynomial.C (c o) *
      ((∏ j ∈ Finset.range (o.1.1 : ℕ),
          (MvPolynomial.X r + MvPolynomial.C ((M - j : ℕ) : K))) *
        ∏ i ∈ Finset.univ.erase r, (MvPolynomial.X i) ^ opAlpha o.1 i)
  let P₀ : Fin (2 * M + 1) → MvPolynomial (Fin k) K := fun s ↦
    ∑ o : SubIdx, if M - (o.1.1 : ℕ) + (o.1.2.1 : ℕ) = s.1 then termPoly o else 0
  have hrec₀ (m : Fin k → ℕ) :
      ∑ s : Fin (2 * M + 1),
        MvPolynomial.eval (fun i ↦ (m i : K)) (P₀ s) *
          symMixedMoment C (Function.update m r (m r + s)) = 0 := by
    have hseries_sum :
        ∑ o : SubIdx, c o • opSeries (r := r) (o.1.1 : ℕ) (o.1.2.1 : ℕ) (opAlpha o.1)
          (mvExpQuad C) = 0 := by
      have hrew : (∑ o : SubIdx, c o • opSeries (r := r) (o.1.1 : ℕ) (o.1.2.1 : ℕ)
            (opAlpha o.1) (mvExpQuad C)) =
          ((∑ o : SubIdx, c o • opPoly C r (o.1.1 : ℕ) (o.1.2.1 : ℕ) (opAlpha o.1) :
            MvPolynomial (Fin k) K) : MvPowerSeries (Fin k) K) * mvExpQuad C := by
        simp_rw [opSeries_eq_opPoly_mul hCsym, ← smul_mul_assoc]
        rw [← Finset.sum_mul]
        congr 1
        change _ = MvPolynomial.coeToMvPowerSeries.algHom K
          (∑ o : SubIdx, c o • opPoly C r (o.1.1 : ℕ) (o.1.2.1 : ℕ) (opAlpha o.1))
        rw [map_sum]
        refine Finset.sum_congr rfl fun o _ ↦ ?_
        rw [map_smul]
        rfl
      rw [hrew, hc_sum]
      change ((0 : MvPolynomial (Fin k) K) : MvPowerSeries (Fin k) K) * mvExpQuad C = 0
      simp
    let mM : Fin k → ℕ := Function.update m r (m r + M)
    let d' : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm mM
    let scale : K := ((Nat.factorial (mM r) : ℕ) : K) *
      (∏ i ∈ Finset.univ.erase r, ((Nat.factorial (m i) : ℕ) : K))
    have hcoeff0 : scale * MvPowerSeries.coeff d'
        (∑ o : SubIdx, c o • opSeries (r := r) (o.1.1 : ℕ) (o.1.2.1 : ℕ) (opAlpha o.1)
          (mvExpQuad C)) = 0 := by
      rw [hseries_sum, map_zero, mul_zero]
    rw [map_sum, Finset.mul_sum] at hcoeff0
    have hterm_eq (o : SubIdx) :
        scale * MvPowerSeries.coeff d'
          (c o • opSeries (r := r) (o.1.1 : ℕ) (o.1.2.1 : ℕ) (opAlpha o.1) (mvExpQuad C)) =
        MvPolynomial.eval (fun i ↦ (m i : K)) (termPoly o) *
          symMixedMoment C
            (Function.update m r (m r + (M - (o.1.1 : ℕ) + (o.1.2.1 : ℕ)))) := by
      rw [map_smul, smul_eq_mul,
        show scale * (c o * MvPowerSeries.coeff d'
          (opSeries (r := r) (o.1.1 : ℕ) (o.1.2.1 : ℕ) (opAlpha o.1) (mvExpQuad C))) =
        c o * (scale * MvPowerSeries.coeff d'
          (opSeries (r := r) (o.1.1 : ℕ) (o.1.2.1 : ℕ) (opAlpha o.1) (mvExpQuad C))) by ring,
        coeff_opSeries_mvExpQuad C r M (o.1.1 : ℕ) (o.1.2.1 : ℕ) (Nat.le_of_lt_succ o.1.1.isLt)
          (opAlpha o.1) m]
      have heval : MvPolynomial.eval (fun i ↦ (m i : K)) (termPoly o) =
          c o * ((∏ j ∈ Finset.range (o.1.1 : ℕ), ((m r + M - j : ℕ) : K)) *
            ∏ i ∈ Finset.univ.erase r, (m i : K) ^ opAlpha o.1 i) := by
        simp only [termPoly, map_mul, MvPolynomial.eval_C, map_prod, map_add, MvPolynomial.eval_X,
          map_pow]
        congr 2
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hle : j ≤ M := (Finset.mem_range.mp hj).le.trans (Nat.le_of_lt_succ o.1.1.isLt)
        rw [← Nat.cast_add, Nat.add_sub_assoc hle]
      rw [heval]
      ring
    simp_rw [hterm_eq] at hcoeff0
    have hgroup :
        (∑ s : Fin (2 * M + 1),
          MvPolynomial.eval (fun i ↦ (m i : K)) (P₀ s) *
            symMixedMoment C (Function.update m r (m r + s))) =
        ∑ o : SubIdx,
          MvPolynomial.eval (fun i ↦ (m i : K)) (termPoly o) *
            symMixedMoment C
              (Function.update m r (m r + (M - (o.1.1 : ℕ) + (o.1.2.1 : ℕ)))) := by
      simp_rw [P₀, map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      have hbound : M - (o.1.1 : ℕ) + (o.1.2.1 : ℕ) < 2 * M + 1 := by
        have h1 : (o.1.1 : ℕ) ≤ M := Nat.le_of_lt_succ o.1.1.isLt
        have h2 : (o.1.2.1 : ℕ) ≤ M := Nat.le_of_lt_succ o.1.2.1.isLt
        omega
      let so : Fin (2 * M + 1) := ⟨M - (o.1.1 : ℕ) + (o.1.2.1 : ℕ), hbound⟩
      rw [Finset.sum_eq_single so ?_ (fun h ↦ (h (Finset.mem_univ so)).elim)]
      · simp [so]
      · intro s _ hs
        have hne : M - (o.1.1 : ℕ) + (o.1.2.1 : ℕ) ≠ s.1 := fun h ↦ hs (Fin.ext h.symm)
        simp [hne]
    rw [hgroup]
    exact hcoeff0
  have hnonzero : ∃ s : Fin (2 * M + 1), P₀ s ≠ 0 := by
    have hbound₀ : M - (o₀.1.1 : ℕ) + (o₀.1.2.1 : ℕ) < 2 * M + 1 := by
      have h1 : (o₀.1.1 : ℕ) ≤ M := Nat.le_of_lt_succ o₀.1.1.isLt
      have h2 : (o₀.1.2.1 : ℕ) ≤ M := Nat.le_of_lt_succ o₀.1.2.1.isLt
      omega
    let s₀ : Fin (2 * M + 1) := ⟨M - (o₀.1.1 : ℕ) + (o₀.1.2.1 : ℕ), hbound₀⟩
    let T : Finset SubIdx :=
      Finset.univ.filter fun o ↦ c o ≠ 0 ∧ M - (o.1.1 : ℕ) + (o.1.2.1 : ℕ) = s₀.1
    have hT : T.Nonempty := ⟨o₀, Finset.mem_filter.mpr ⟨Finset.mem_univ o₀, hc_o₀, rfl⟩⟩
    obtain ⟨o₁, ho₁_mem, ho₁_max⟩ := T.exists_max_image (fun o ↦ (o.1.1 : ℕ)) hT
    have ho₁_props := (Finset.mem_filter.mp ho₁_mem).2
    let e₁ : Fin k →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm (Function.update (opAlpha o₁.1) r (o₁.1.1 : ℕ))
    refine ⟨s₀, fun h0 ↦ ?_⟩
    have hcoeff : (P₀ s₀).coeff e₁ = c o₁ := by
      dsimp only [P₀]
      rw [MvPolynomial.coeff_sum,
        Finset.sum_eq_single o₁ ?_ (fun h ↦ (h (Finset.mem_univ o₁)).elim)]
      · simp only [ho₁_props.2, ↓reduceIte, termPoly, MvPolynomial.C_mul', MvPolynomial.coeff_smul,
          smul_eq_mul]
        rw [coeff_fallingShift_mul_otherMonomial r M (o₁.1.1 : ℕ) (o₁.1.1 : ℕ) (opAlpha o₁.1)
          (opAlpha o₁.1) le_rfl, ite_eq_left_iff.mpr (fun h ↦ (h ⟨rfl, fun _ _ ↦ rfl⟩).elim),
          mul_one]
      · intro o _ hne
        by_cases hcond : M - (o.1.1 : ℕ) + (o.1.2.1 : ℕ) = s₀.1
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim)]
          by_cases hco : c o = 0
          · simp [termPoly, hco]
          · have ho_mem : o ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ o, hco, hcond⟩
            have ha_le : (o.1.1 : ℕ) ≤ (o₁.1.1 : ℕ) := ho₁_max o ho_mem
            simp only [termPoly, MvPolynomial.C_mul', MvPolynomial.coeff_smul, smul_eq_mul]
            rw [coeff_fallingShift_mul_otherMonomial r M (o.1.1 : ℕ) (o₁.1.1 : ℕ) (opAlpha o.1)
              (opAlpha o₁.1) ha_le]
            have hfalse : ¬ ((o.1.1 : ℕ) = (o₁.1.1 : ℕ) ∧
                ∀ i ∈ Finset.univ.erase r, opAlpha o.1 i = opAlpha o₁.1 i) := by
              rintro ⟨ha_eq, hα_eq⟩
              apply hne
              have hb_eq : o.1.2.1 = o₁.1.2.1 := by
                have h1 : (o.1.1 : ℕ) ≤ M := Nat.le_of_lt_succ o.1.1.isLt
                have h2 : (o₁.1.1 : ℕ) ≤ M := Nat.le_of_lt_succ o₁.1.1.isLt
                exact Fin.ext (by omega)
              have hα_ext : o.1.2.2 = o₁.1.2.2 := by
                ext i
                by_cases hir : i = r
                · subst hir; simp [o.2, o₁.2]
                · have heqi := hα_eq i (Finset.mem_erase.mpr ⟨hir, Finset.mem_univ i⟩)
                  simpa [opAlpha] using heqi
              exact Subtype.ext (Prod.ext (Fin.ext ha_eq) (Prod.ext hb_eq hα_ext))
            rw [ite_eq_right_iff.mpr (fun h ↦ (hfalse h).elim), mul_zero]
        · simp [hcond]
    rw [h0, AddMonoidAlgebra.coeff_zero] at hcoeff
    exact ho₁_props.1 hcoeff.symm
  exact trim_pure_recurrence (fun m ↦ symMixedMoment C m) r (2 * M) P₀ hnonzero hrec₀

/-- **Existence of Pure Recurrences in Every Coordinate Direction (Domain Case)**:
for any symmetric matrix `C : Matrix (Fin k) (Fin k) R` over a characteristic-zero commutative
domain `R` (including symbolic polynomial rings `MvPolynomial σ ℚ`) and any `r : Fin k`, there
exist a recurrence order `L : ℕ` and polynomials `P : Fin (L + 1) → MvPolynomial (Fin k) R` with
`P (Fin.last L) ≠ 0` such that
`∑ s, eval m (P s) * symMixedMoment C (m + s e_r) = 0` for all `m : Fin k → ℕ`. -/
theorem exists_pure_recurrence_symMixedMoment {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {k : ℕ} {C : Matrix (Fin k) (Fin k) R} (hCsym : C.IsSymm) (r : Fin k) :
    ∃ (L : ℕ) (P : Fin (L + 1) → MvPolynomial (Fin k) R),
      P (Fin.last L) ≠ 0 ∧
      ∀ m : Fin k → ℕ,
        ∑ s : Fin (L + 1),
          MvPolynomial.eval (fun i ↦ (m i : R)) (P s) *
            symMixedMoment C (Function.update m r (m r + s)) = 0 := by
  classical
  let K := FractionRing R
  have hCsymK : (C.map (algebraMap R K)).IsSymm := by
    ext i j; simp [hCsym.apply i j]
  obtain ⟨L, P, hPL, hrec⟩ :=
    exists_pure_recurrence_symMixedMoment_field hCsymK r
  let S : Finset K := Finset.univ.biUnion fun s : Fin (L + 1) ↦
    (P s).support.image fun d ↦ (P s).coeff d
  obtain ⟨b, hb⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (M := nonZeroDivisors R) (S := K) S
  have hcoeff_mem (s : Fin (L + 1)) (d : Fin k →₀ ℕ) (hd : d ∈ (P s).support) :
      (P s).coeff d ∈ S :=
    Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩
  let a (s : Fin (L + 1)) (d : Fin k →₀ ℕ) (hd : d ∈ (P s).support) : R :=
    (hb ((P s).coeff d) (hcoeff_mem s d hd)).choose
  have ha_spec (s : Fin (L + 1)) (d : Fin k →₀ ℕ) (hd : d ∈ (P s).support) :
      algebraMap R K (a s d hd) = algebraMap R K (b : R) * (P s).coeff d := by
    have h := (hb ((P s).coeff d) (hcoeff_mem s d hd)).choose_spec
    simpa [a, Algebra.smul_def] using h
  let Q : Fin (L + 1) → MvPolynomial (Fin k) R := fun s ↦
    ∑ d ∈ (P s).support.attach, MvPolynomial.monomial d.1 (a s d.1 d.2)
  have hQ_map (s : Fin (L + 1)) :
      MvPolynomial.map (algebraMap R K) (Q s) = MvPolynomial.C (algebraMap R K (b : R)) * P s := by
    dsimp only [Q]
    rw [map_sum]
    simp_rw [MvPolynomial.map_monomial, ha_spec]
    have hsum1 :
        (∑ d ∈ (P s).support.attach,
          MvPolynomial.monomial d.1 (algebraMap R K (b : R) * (P s).coeff d.1)) =
        ∑ d ∈ (P s).support,
          MvPolynomial.monomial d (algebraMap R K (b : R) * (P s).coeff d) :=
      Finset.sum_attach (P s).support
        (fun d ↦ MvPolynomial.monomial d (algebraMap R K (b : R) * (P s).coeff d))
    rw [hsum1]
    conv_rhs => rw [MvPolynomial.as_sum (p := P s), Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [MvPolynomial.C_mul_monomial]
  refine ⟨L, Q, ?_, ?_⟩
  · intro h0
    have hmap0 : MvPolynomial.map (algebraMap R K) (Q (Fin.last L)) = 0 := by rw [h0, map_zero]
    rw [hQ_map] at hmap0
    have hb_ne : (algebraMap R K (b : R)) ≠ 0 := by
      intro h0'
      have : (b : R) = 0 := IsFractionRing.injective R K (by simp [h0'])
      exact nonZeroDivisors.coe_ne_zero b this
    have hC_ne : MvPolynomial.C (σ := Fin k) (algebraMap R K (b : R)) ≠ 0 := by
      intro h0'
      exact hb_ne (MvPolynomial.C_eq_zero.mp h0')
    rcases mul_eq_zero.mp hmap0 with h1 | h2
    · exact hC_ne h1
    · exact hPL h2
  · intro m
    apply IsFractionRing.injective R K
    rw [map_zero, map_sum]
    have hterm (s : Fin (L + 1)) :
        algebraMap R K (MvPolynomial.eval (fun i ↦ (m i : R)) (Q s) *
          symMixedMoment C (Function.update m r (m r + s))) =
        algebraMap R K (b : R) * (MvPolynomial.eval (fun i ↦ (m i : K)) (P s) *
          symMixedMoment (C.map (algebraMap R K)) (Function.update m r (m r + s))) := by
      rw [map_mul, map_symMixedMoment (algebraMap R K)]
      have heval_map : algebraMap R K (MvPolynomial.eval (fun i ↦ (m i : R)) (Q s)) =
          MvPolynomial.eval (fun i ↦ algebraMap R K (m i : R))
            (MvPolynomial.map (algebraMap R K) (Q s)) :=
        MvPolynomial.map_eval (algebraMap R K) (fun i ↦ (m i : R)) (Q s)
      have heval_eq : MvPolynomial.eval (fun i ↦ algebraMap R K (m i : R))
          (MvPolynomial.map (algebraMap R K) (Q s)) =
          algebraMap R K (b : R) * MvPolynomial.eval (fun i ↦ (m i : K)) (P s) := by
        rw [hQ_map s, MvPolynomial.eval_mul, MvPolynomial.eval_C]
        simp
      rw [heval_map, heval_eq]
      ring
    simp_rw [hterm, ← Finset.mul_sum, hrec m, mul_zero]

/-- **Existence of Pure Recurrences in Every Coordinate Direction (Analytic Multivariate Normal)**:
for any positive-semidefinite real covariance matrix `C : Matrix (Fin k) (Fin k) ℝ` and any
coordinate direction `r : Fin k`, there exist a recurrence order `L : ℕ` and polynomials
`P : Fin (L + 1) → MvPolynomial (Fin k) ℝ` with `P (Fin.last L) ≠ 0` such that
`∑ s, eval m (P s) * mixedMoment C (m + s e_r) = 0` for all `m : Fin k → ℕ`. -/
theorem exists_pure_recurrence_mixedMoment {k : ℕ} {C : Matrix (Fin k) (Fin k) ℝ}
    (hC : C.PosSemidef) (r : Fin k) :
    ∃ (L : ℕ) (P : Fin (L + 1) → MvPolynomial (Fin k) ℝ),
      P (Fin.last L) ≠ 0 ∧
      ∀ m : Fin k → ℕ,
        ∑ s : Fin (L + 1),
          MvPolynomial.eval (fun i ↦ (m i : ℝ)) (P s) *
            mixedMoment C (Function.update m r (m r + s)) = 0 := by
  have hCsym : C.IsSymm := Matrix.isHermitian_iff_isSymm.mp hC.isHermitian
  obtain ⟨L, P, hPL, hrec⟩ := exists_pure_recurrence_symMixedMoment_field hCsym r
  refine ⟨L, P, hPL, fun m ↦ ?_⟩
  simpa [mixedMoment_eq_symMixedMoment hC] using hrec m

end ExistenceProof

end Papers.arxiv_2202_09900
