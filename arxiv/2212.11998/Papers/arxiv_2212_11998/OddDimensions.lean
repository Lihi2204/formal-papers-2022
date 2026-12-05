/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew J. S. Hamilton, "The Supergeometric
   Algebra", arXiv:2212.11998, https://arxiv.org/abs/2212.11998, DOI:
   https://doi.org/10.1007/s00006-022-01256-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Papers.arxiv_2212_11998.BrauerWeyl
public import TauCeti.LinearAlgebra.CliffordAlgebra.OddSplitting

import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.CliffordAlgebra.Reversal.Basic

/-!
# Odd-Dimensional Chiral Representation, Odd Splitting, Spinor Metrics, and Extra Symmetry

Formalizes odd-dimensional supergeometric algebras `N = 2 * n + 1`
(Hamilton, *The Supergeometric Algebra*, arXiv:2212.11998, Sections 2.4 and 4.1--4.2).

## Main declarations

- `Papers.arxiv_2212_11998.oddBasisVecMat`, `Papers.arxiv_2212_11998.oddMultivectorMat`,
  `Papers.arxiv_2212_11998.chiralBasisVecMat`: odd-dimensional and uniform all-`N` orthonormal
  gamma matrices and basis `p`-vectors.
- `Papers.arxiv_2212_11998.oddRepHom`, `Papers.arxiv_2212_11998.oddRealRepHom`,
  `Papers.arxiv_2212_11998.oddSpinMatrixRep`, `Papers.arxiv_2212_11998.oddCliffordEquivProd`,
  `Papers.arxiv_2212_11998.oddQuotAlgEquiv`: odd splitting, quotient algebra isomorphism modulo
  `\varkappa_{2n+1} = 1`, and unitary `Spin(2n + 1)` representation.
- `Papers.arxiv_2212_11998.oddSpinorMetric`, `Papers.arxiv_2212_11998.chiralSpinorMetric`,
  `Papers.arxiv_2212_11998.chiralAltSpinorMetric`: all-`N` standard and alternative spinor
  metrics, Tables 1--2, period-8 Cartan--Bott periodicity, and basis-spinor sign action.
- `Papers.arxiv_2212_11998.oddExtraSpinRotation`: the `2n` extra bivector rotations in
  `Spin(2n + 1)` and bivector count identity.

## Source correspondence

- `\label{oddN-sec}`, `\label{IiNodd}`: `oddPseudoscalarMat_eq`,
  `oddChiralOpMat_eq_one`, `oddCliffordEquivProd`, `oddQuotAlgEquiv`, `oddRepHom_ker`.
- `\label{oddsymmetry-sec}`: `oddExtraSpinRotation`, `oddRealRepHom_extraBivector`,
  `spinVectorAction_oddExtraSpinRotation_left`, `bivectorCount_odd_eq`.
- Table 1, Table 2, `\label{signpspinormetric}`:
  `chiralSpinorMetric`, `chiralAltSpinorMetric`, `period_eight_chiralSpinorMetric_mul_self`,
  `oddSpinorMetric_mulVec_basisSpinor`.

## Formalization Notes

Two odd-dimensional discrepancies in the compiled source are documented in
`README.md#formalization-notes` and proved
in `Errata`: (1) `\varepsilon_{2n+1} \bepsilon_a` acquires an extra sign `(-1)^(|down(a)|)` in
`\label{signpspinormetric}`; (2) `\varkappa_{2n+1} \varepsilon_{2n+1}` acquires `(-1)^n` relative
to `\label{altpspinormetricp}` and Appendix A `\label{egamma2}`.
-/

public section

namespace Papers.arxiv_2212_11998

open Complex Matrix
open scoped Matrix ComplexConjugate TensorProduct

private theorem anticommuting_prod_notMem {α : Type*} {n : ℕ}
    (f : α → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hanti : ∀ {a b}, a ≠ b → f a * f b = -(f b * f a)) {a : α} {l : List α} (ha : a ∉ l) :
    (l.map f).prod * f a = (-1 : ℂ) ^ l.length • (f a * (l.map f).prod) ∧
    f a * (l.map f).prod = (-1 : ℂ) ^ l.length • ((l.map f).prod * f a) := by
  have h1 : (l.map f).prod * f a = (-1 : ℂ) ^ l.length • (f a * (l.map f).prod) := by
    induction l with | nil => simp | cons b l ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, mul_assoc,
        ih fun h ↦ ha (by simp [h])]
      rw [mul_smul_comm, ← mul_assoc (f b), hanti fun e ↦ ha (by simp [e]), neg_mul, smul_neg,
        ← neg_one_smul ℂ, smul_smul, ← pow_succ', mul_assoc (f a)]
  exact ⟨h1, by simpa [smul_smul, ← mul_pow] using congrArg ((-1 : ℂ) ^ l.length • ·) h1.symm⟩

private theorem left_mul_anticommuting_prod_of_mem {α : Type*} {n : ℕ}
    (f : α → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hanti : ∀ {a b}, a ≠ b → f a * f b = -(f b * f a)) {c : α} {l : List α}
    (hl : l.Nodup) (hc : c ∈ l) :
    f c * (l.map f).prod = (-1 : ℂ) ^ (l.length - 1) • ((l.map f).prod * f c) := by
  induction l with | nil => simp at hc | cons a l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.add_sub_cancel]
    by_cases hca : c = a
    · subst hca
      rw [mul_assoc, (anticommuting_prod_notMem f hanti hl.1).2, mul_smul_comm, ← mul_assoc]
    · have hcl : c ∈ l := (List.mem_cons.mp hc).resolve_left hca
      have hlen : 1 ≤ l.length := List.length_pos_of_mem hcl
      rw [← mul_assoc, hanti hca, neg_mul, mul_assoc, ih hl.2 hcl, mul_smul_comm, ← mul_assoc,
        ← neg_one_smul ℂ, smul_smul, ← pow_succ', show l.length - 1 + 1 = l.length by omega]

private theorem anticommuting_list_reverse_props_odd {α : Type*} {n : ℕ}
    (f : α → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hsq : ∀ a, f a * f a = 1)
    (hanti : ∀ {a b}, a ≠ b → f a * f b = -(f b * f a)) (l : List α) (hl : l.Nodup) :
    (l.map f).prod * (l.reverse.map f).prod = 1 ∧
    (l.reverse.map f).prod = (-1 : ℂ) ^ (l.length / 2) • (l.map f).prod := by
  induction l with | nil => simp | cons a l ih =>
    rw [List.nodup_cons] at hl; obtain ⟨ih1, ih2⟩ := ih hl.2
    have hpow : (-1 : ℂ) ^ ((l.length + 1) / 2) =
        (-1 : ℂ) ^ l.length * (-1 : ℂ) ^ (l.length / 2) := by
      rcases Nat.even_or_odd' l.length with ⟨m, hm | hm⟩ <;> rw [hm] <;> simp [
        show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega, pow_succ,
        pow_mul]
    simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append,
      List.prod_append, List.map_nil, List.prod_nil, mul_one, List.length_cons]
    exact ⟨by rw [← mul_assoc (f a * _), mul_assoc (f a), ih1, mul_one, hsq],
      by rw [ih2, smul_mul_assoc, (anticommuting_prod_notMem f hanti hl.1).1, smul_smul,
        mul_comm ((-1 : ℂ) ^ (l.length / 2)), ← hpow]⟩

/-! ### 1. Odd-Dimensional Basis Vectors, Multivectors, and Uniform All-N Basis Vectors -/

/-- Orthonormal basis vector matrix `\bgamma_a` in odd dimension `2 * n + 1`: `evenBasisVecMat n`
for `a < 2 * n`, and `evenChiralOpMat n` for `a = 2 * n`. -/
def oddBasisVecMat (n : ℕ) (a : Fin (2 * n + 1)) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  if h : a.val < 2 * n then evenBasisVecMat n ⟨a.val, h⟩ else evenChiralOpMat n
theorem oddBasisVecMat_def (n : ℕ) (a : Fin (2 * n + 1)) : oddBasisVecMat n a =
    if h : a.val < 2 * n then evenBasisVecMat n ⟨a.val, h⟩ else evenChiralOpMat n := (rfl)
/-- Identification of `oddBasisVecMat n a` with `evenBasisVecMat n` for `a.val < 2 * n`. -/
theorem oddBasisVecMat_of_lt {n : ℕ} {a : Fin (2 * n + 1)} (ha : a.val < 2 * n) :
    oddBasisVecMat n a = evenBasisVecMat n ⟨a.val, ha⟩ := by
  rw [oddBasisVecMat_def]; split_ifs; rfl
@[simp] theorem oddBasisVecMat_castAdd (n : ℕ) (a : Fin (2 * n)) :
    oddBasisVecMat n (Fin.castAdd 1 a) = evenBasisVecMat n a := oddBasisVecMat_of_lt a.isLt
@[simp] theorem oddBasisVecMat_last (n : ℕ) :
    oddBasisVecMat n (Fin.last (2 * n)) = evenChiralOpMat n := by
  rw [oddBasisVecMat_def]; split_ifs with h <;> [exact absurd h (by simp); rfl]
@[simp] theorem oddBasisVecMat_mul_self (n : ℕ) (a : Fin (2 * n + 1)) :
    oddBasisVecMat n a * oddBasisVecMat n a = 1 := by rw [oddBasisVecMat_def]; split_ifs <;> simp
/-- Distinct odd-dimensional orthonormal basis vector matrices anticommute. -/
theorem oddBasisVecMat_anticomm (n : ℕ) {a b : Fin (2 * n + 1)} (hab : a ≠ b) :
    oddBasisVecMat n a * oddBasisVecMat n b = -(oddBasisVecMat n b * oddBasisVecMat n a) := by
  rw [oddBasisVecMat_def, oddBasisVecMat_def]; split_ifs with ha hb hb
  · exact evenBasisVecMat_anticomm n fun e ↦ hab (Fin.ext (Fin.mk.inj e))
  · rw [← neg_inj, neg_neg]; exact (evenChiralOpMat_mul_evenBasisVecMat n ⟨a.val, ha⟩).symm
  · exact evenChiralOpMat_mul_evenBasisVecMat n ⟨b.val, hb⟩
  · exact absurd (Fin.ext (by omega)) hab
@[simp] theorem oddBasisVecMat_map_conj (n : ℕ) (a : Fin (2 * n + 1)) :
    (oddBasisVecMat n a).map (starRingEnd ℂ) =
      if a.val % 2 = 0 then oddBasisVecMat n a else -(oddBasisVecMat n a) := by
  by_cases ha : a.val < 2 * n
  · rw [oddBasisVecMat_of_lt ha, evenBasisVecMat_map_conj]
  · obtain rfl : a = Fin.last (2 * n) := Fin.ext (by simp; omega); simp
@[simp] theorem oddBasisVecMat_transpose (n : ℕ) (a : Fin (2 * n + 1)) :
    (oddBasisVecMat n a)ᵀ =
      if a.val % 2 = 0 then oddBasisVecMat n a else -(oddBasisVecMat n a) := by
  by_cases ha : a.val < 2 * n
  · rw [oddBasisVecMat_of_lt ha, evenBasisVecMat_transpose]
  · obtain rfl : a = Fin.last (2 * n) := Fin.ext (by simp; omega); simp
@[simp] theorem oddBasisVecMat_conjTranspose (n : ℕ) (a : Fin (2 * n + 1)) :
    (oddBasisVecMat n a)ᴴ = oddBasisVecMat n a := by rw [oddBasisVecMat_def]; split_ifs <;> simp
/-- Every odd-dimensional orthonormal basis vector matrix is Hermitian. -/
theorem oddBasisVecMat_isHermitian (n : ℕ) (a : Fin (2 * n + 1)) :
    (oddBasisVecMat n a).IsHermitian := oddBasisVecMat_conjTranspose n a
/-- Every odd-dimensional orthonormal basis vector matrix is unitary. -/
theorem oddBasisVecMat_mem_unitary (n : ℕ) (a : Fin (2 * n + 1)) :
    oddBasisVecMat n a ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]; simp
/-- Trace of the even chiral operator `\varkappa_{2n}`: `1` for `n = 0`, and `0` for `n ≥ 1`. -/
theorem evenChiralOpMat_trace (n : ℕ) : (evenChiralOpMat n).trace = if n = 0 then 1 else 0 := by
  cases n <;> simp
/-- Trace of `oddBasisVecMat n a`: `1` only for `n = 0, a = 0` (`\gamma_1 = 1` in `N = 1`),
and `0` otherwise. -/
theorem oddBasisVecMat_trace (n : ℕ) (a : Fin (2 * n + 1)) :
    (oddBasisVecMat n a).trace = if a.val = 2 * n ∧ n = 0 then 1 else 0 := by
  by_cases ha : a.val < 2 * n
  · rw [oddBasisVecMat_of_lt ha, evenBasisVecMat_trace]; split_ifs with h <;> simp_all
  · obtain rfl : a = Fin.last (2 * n) := Fin.ext (by simp; omega); simp [evenChiralOpMat_trace]
/-- Determinant of `\varkappa_{2n}`: `-1` for `n = 1` (`N = 2`), and `1` otherwise. -/
theorem evenChiralOpMat_det (n : ℕ) : (evenChiralOpMat n).det = if n = 1 then -1 else 1 := by
  rcases n with _ | _ | k
  · simp
  · rw [evenChiralOpMat_succ, evenChiralOpMat_zero, blockMat_det_diag]; simp
  · have hev : Even (2 ^ (k + 1)) := Nat.even_pow.mpr ⟨even_two, Nat.succ_ne_zero k⟩
    rw [ite_eq_right_iff.mpr (by omega), evenChiralOpMat_succ, blockMat_det_diag, Matrix.det_neg,
      Fintype.card_fin, hev.neg_one_pow, one_mul, ← Matrix.det_mul, evenChiralOpMat_mul_self,
      Matrix.det_one]
/-- Determinant of `oddBasisVecMat n a`: `-1` for `n = 1` (`N = 3`), and `1` otherwise. -/
theorem oddBasisVecMat_det (n : ℕ) (a : Fin (2 * n + 1)) :
    (oddBasisVecMat n a).det = if n = 1 then -1 else 1 := by
  by_cases ha : a.val < 2 * n
  · rw [oddBasisVecMat_of_lt ha, evenBasisVecMat_det]
  · obtain rfl : a = Fin.last (2 * n) := Fin.ext (by simp; omega); simp [evenChiralOpMat_det]

/-- Matrix representing the ordered basis `p`-vector `\bgamma_A` in odd dimension `2 * n + 1`. -/
def oddMultivectorMat (n : ℕ) (s : Finset (Fin (2 * n + 1))) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := ((s.sort (· ≤ ·)).map (oddBasisVecMat n)).prod
/-- Reversed basis `p`-vector matrix `\tilde{\bgamma}_A` in odd dimension `2 * n + 1`. -/
def oddMultivectorRevMat (n : ℕ) (s : Finset (Fin (2 * n + 1))) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ((s.sort (· ≤ ·)).reverse.map (oddBasisVecMat n)).prod
theorem oddMultivectorMat_def (n : ℕ) (s : Finset (Fin (2 * n + 1))) :
    oddMultivectorMat n s = ((s.sort (· ≤ ·)).map (oddBasisVecMat n)).prod := (rfl)
theorem oddMultivectorRevMat_def (n : ℕ) (s : Finset (Fin (2 * n + 1))) :
    oddMultivectorRevMat n s = ((s.sort (· ≤ ·)).reverse.map (oddBasisVecMat n)).prod := (rfl)
@[simp] theorem oddMultivectorMat_empty (n : ℕ) : oddMultivectorMat n ∅ = 1 := by
  simp [oddMultivectorMat_def]
@[simp] theorem oddMultivectorMat_singleton (n : ℕ) (a : Fin (2 * n + 1)) :
    oddMultivectorMat n {a} = oddBasisVecMat n a := by simp [oddMultivectorMat_def]
/-- Sign relation `\tilde{\bgamma}_A = (-1)^{[p/2]} \bgamma_A` for odd-dimensional `p`-vectors. -/
theorem oddMultivectorRevMat_eq (n : ℕ) (s : Finset (Fin (2 * n + 1))) :
    oddMultivectorRevMat n s = (-1 : ℂ) ^ (s.card / 2) • oddMultivectorMat n s := by
  simpa [oddMultivectorRevMat_def, oddMultivectorMat_def] using
    (anticommuting_list_reverse_props_odd (oddBasisVecMat n) (oddBasisVecMat_mul_self n)
      (oddBasisVecMat_anticomm n) (s.sort (· ≤ ·)) (s.sort_nodup _)).2
@[simp] theorem oddMultivectorMat_mul_rev (n : ℕ) (s : Finset (Fin (2 * n + 1))) :
    oddMultivectorMat n s * oddMultivectorRevMat n s = 1 :=
  (anticommuting_list_reverse_props_odd (oddBasisVecMat n) (oddBasisVecMat_mul_self n)
    (oddBasisVecMat_anticomm n) (s.sort (· ≤ ·)) (s.sort_nodup _)).1
/-- Square of an odd-dimensional basis `p`-vector: `\bgamma_A^2 = (-1)^{[p/2]} \cdot 1`. -/
theorem oddMultivectorMat_mul_self (n : ℕ) (s : Finset (Fin (2 * n + 1))) :
    oddMultivectorMat n s * oddMultivectorMat n s = (-1 : ℂ) ^ (s.card / 2) • 1 := by
  have h := congrArg ((-1 : ℂ) ^ (s.card / 2) • ·) (oddMultivectorMat_mul_rev n s)
  rw [oddMultivectorRevMat_eq, mul_smul_comm, smul_smul, ← mul_pow] at h; simpa using h
@[simp] theorem oddMultivectorRevMat_mul (n : ℕ) (s : Finset (Fin (2 * n + 1))) :
    oddMultivectorRevMat n s * oddMultivectorMat n s = 1 := by
  rw [oddMultivectorRevMat_eq, smul_mul_assoc, oddMultivectorMat_mul_self, smul_smul, ← mul_pow]
  simp
/-- Every odd-dimensional orthonormal basis `p`-vector matrix is unitary. -/
theorem oddMultivectorMat_mem_unitary (n : ℕ) (s : Finset (Fin (2 * n + 1))) :
    oddMultivectorMat n s ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [oddMultivectorMat_def]; exact list_prod_mem fun M hM ↦ by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hM; exact oddBasisVecMat_mem_unitary n a
/-- Conjugate transpose `\bgamma_A^\dagger = (-1)^{[p/2]} \bgamma_A` in odd dimensions. -/
theorem oddMultivectorMat_conjTranspose (n : ℕ) (s : Finset (Fin (2 * n + 1))) :
    (oddMultivectorMat n s)ᴴ = (-1 : ℂ) ^ (s.card / 2) • oddMultivectorMat n s := by
  rw [← oddMultivectorRevMat_eq, oddMultivectorMat_def, oddMultivectorRevMat_def]
  induction s.sort (· ≤ ·) with | nil => simp | cons a l ih => simp [ih]
/-- Determinant of `oddMultivectorMat n s`: `-1` iff `n = 1` (`N = 3`) and `|s|` is odd. -/
theorem oddMultivectorMat_det (n : ℕ) (s : Finset (Fin (2 * n + 1))) :
    (oddMultivectorMat n s).det = if n = 1 ∧ Odd s.card then -1 else 1 := by
  have hprod : ∀ l : List (Fin (2 * n + 1)), ((l.map (oddBasisVecMat n)).prod).det =
      (if n = 1 then (-1 : ℂ) else 1) ^ l.length := fun l ↦ by
    induction l with | nil => simp | cons a l ih =>
      rw [List.map_cons, List.prod_cons, Matrix.det_mul, ih, oddBasisVecMat_det n a,
        List.length_cons, pow_succ']
  rw [oddMultivectorMat_def, hprod, Finset.length_sort]
  rcases eq_or_ne n 1 with rfl | hn <;>
    [rcases Nat.even_or_odd s.card with h | h <;> simp [h.neg_one_pow, h]; simp [hn]]

/-- The odd-dimensional pseudoscalar `I_{2n+1} = \prod_{a=0}^{2n} \bgamma_a`. -/
def oddPseudoscalarMat (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  oddMultivectorMat n Finset.univ
/-- The odd-dimensional chiral operator `\varkappa_{2n+1} = (-i)^n I_{2n+1}`. -/
def oddChiralOpMat (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (-Complex.I) ^ n • oddPseudoscalarMat n
theorem oddPseudoscalarMat_def (n : ℕ) :
    oddPseudoscalarMat n = oddMultivectorMat n Finset.univ := (rfl)
theorem oddChiralOpMat_def (n : ℕ) :
    oddChiralOpMat n = (-Complex.I) ^ n • oddPseudoscalarMat n := (rfl)
/-- Evaluation of `oddPseudoscalarMat`: `I_{2n+1} = i^n • 1`. -/
theorem oddPseudoscalarMat_eq (n : ℕ) : oddPseudoscalarMat n = Complex.I ^ n • 1 := by
  rw [oddPseudoscalarMat_def, oddMultivectorMat_def, Fin.sort_univ]
  have hfin : List.finRange (2 * n + 1) =
      (List.finRange (2 * n)).map (Fin.castAdd 1) ++ [Fin.last (2 * n)] := by
    refine List.ext_getElem (by simp) fun i h1 _ ↦ Fin.ext ?_
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using h1)) with hi | rfl
    · simp [hi]
    · rw [List.getElem_append_right (by simp)]; simp
  have hleft : ((List.finRange (2 * n)).map fun a ↦ oddBasisVecMat n (Fin.castAdd 1 a)).prod =
      evenPseudoscalarMat n := by
    rw [evenPseudoscalarMat_def, evenMultivectorMat_def, Fin.sort_univ]; congr 1; ext a; simp
  rw [hfin, List.map_append, List.prod_append, List.map_map, Function.comp_def, hleft]
  simp [evenPseudoscalarMat_eq]
/-- In odd dimension `2 * n + 1`, the chiral operator equals `1`. -/
@[simp] theorem oddChiralOpMat_eq_one (n : ℕ) : oddChiralOpMat n = 1 := by
  rw [oddChiralOpMat_def, oddPseudoscalarMat_eq, smul_smul, ← mul_pow]; simp
/-- Trace of `oddMultivectorMat`: `2^n` at `∅`, `i^n * 2^n` at `univ`, else `0`. -/
theorem oddMultivectorMat_trace (n : ℕ) (s : Finset (Fin (2 * n + 1))) :
    (oddMultivectorMat n s).trace = if s = ∅ then (2 : ℂ) ^ n
      else if s = Finset.univ then Complex.I ^ n * (2 : ℂ) ^ n else 0 := by
  split_ifs with hs0 hsu
  · subst hs0; simp [Matrix.trace_one]
  · subst hsu; rw [← oddPseudoscalarMat_def, oddPseudoscalarMat_eq, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul]; norm_cast
  · have h0 : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs0)
    obtain ⟨c, hc⟩ : ∃ c : Fin (2 * n + 1), oddBasisVecMat n c * oddMultivectorMat n s =
        -(oddMultivectorMat n s * oddBasisVecMat n c) := by
      rcases Nat.even_or_odd s.card with hev | hodd
      · obtain ⟨c, hc⟩ := Finset.card_pos.mp h0
        exact ⟨c, by rw [oddMultivectorMat_def, left_mul_anticommuting_prod_of_mem _
          (oddBasisVecMat_anticomm n) (s.sort_nodup _) ((s.mem_sort _).mpr hc),
          Finset.length_sort, (Nat.Even.sub_odd h0 hev odd_one).neg_one_pow, neg_one_smul]⟩
      · obtain ⟨c, hc⟩ : ∃ c, c ∉ s := by
          by_contra hall; push Not at hall; exact hsu (Finset.eq_univ_iff_forall.mpr hall)
        exact ⟨c, by rw [oddMultivectorMat_def, (anticommuting_prod_notMem _
          (oddBasisVecMat_anticomm n) (by simpa [Finset.mem_sort] using hc)).2,
          Finset.length_sort, hodd.neg_one_pow, neg_one_smul]⟩
    have htr : (oddMultivectorMat n s).trace = -(oddMultivectorMat n s).trace := by
      nth_rw 1 [← one_mul (oddMultivectorMat n s), ← oddBasisVecMat_mul_self n c]
      rw [mul_assoc, Matrix.trace_mul_comm, hc, neg_mul, mul_assoc, oddBasisVecMat_mul_self,
        mul_one, Matrix.trace_neg]
    exact (mul_eq_zero_iff_left two_ne_zero).mp (by linear_combination htr)

/-- Uniform all-`N` orthonormal basis vector matrix `\bgamma_a` in `2^(N/2)` dim. -/
def chiralBasisVecMat (N : ℕ) (a : Fin N) :
    Matrix (Fin (2 ^ (N / 2))) (Fin (2 ^ (N / 2))) ℂ :=
  if h : N % 2 = 0 then evenBasisVecMat (N / 2) ⟨a.val, by omega⟩
  else oddBasisVecMat (N / 2) ⟨a.val, by omega⟩
theorem chiralBasisVecMat_def (N : ℕ) (a : Fin N) : chiralBasisVecMat N a =
    if h : N % 2 = 0 then evenBasisVecMat (N / 2) ⟨a.val, by omega⟩
    else oddBasisVecMat (N / 2) ⟨a.val, by omega⟩ := (rfl)
/-- Restriction of `chiralBasisVecMat N a` to `evenBasisVecMat (N / 2)` when `N` is even. -/
theorem chiralBasisVecMat_of_even {N : ℕ} (hN : N % 2 = 0) (a : Fin N) :
    chiralBasisVecMat N a = evenBasisVecMat (N / 2) ⟨a.val, by omega⟩ := by
  rw [chiralBasisVecMat_def]; split_ifs; rfl
/-- Restriction of `chiralBasisVecMat N a` to `oddBasisVecMat (N / 2)` when `N` is odd. -/
theorem chiralBasisVecMat_of_odd {N : ℕ} (hN : N % 2 = 1) (a : Fin N) :
    chiralBasisVecMat N a = oddBasisVecMat (N / 2) ⟨a.val, by omega⟩ := by
  rw [chiralBasisVecMat_def]; split_ifs with h <;> [omega; rfl]
@[simp] theorem chiralBasisVecMat_mul_self (N : ℕ) (a : Fin N) :
    chiralBasisVecMat N a * chiralBasisVecMat N a = 1 := by
  rw [chiralBasisVecMat_def]; split_ifs <;> simp
/-- Distinct uniform all-`N` orthonormal basis vector matrices anticommute. -/
theorem chiralBasisVecMat_anticomm (N : ℕ) {a b : Fin N} (hab : a ≠ b) :
    chiralBasisVecMat N a * chiralBasisVecMat N b =
      -(chiralBasisVecMat N b * chiralBasisVecMat N a) := by
  rw [chiralBasisVecMat_def, chiralBasisVecMat_def]; split_ifs
  · exact evenBasisVecMat_anticomm _ fun e ↦ hab (Fin.ext (Fin.mk.inj e))
  · exact oddBasisVecMat_anticomm _ fun e ↦ hab (Fin.ext (Fin.mk.inj e))
@[simp] theorem chiralBasisVecMat_map_conj (N : ℕ) (a : Fin N) :
    (chiralBasisVecMat N a).map (starRingEnd ℂ) =
      if a.val % 2 = 0 then chiralBasisVecMat N a else -(chiralBasisVecMat N a) := by
  by_cases h : N % 2 = 0 <;>
    [rw [chiralBasisVecMat_of_even h, evenBasisVecMat_map_conj];
     rw [chiralBasisVecMat_of_odd (by omega), oddBasisVecMat_map_conj]]
@[simp] theorem chiralBasisVecMat_transpose (N : ℕ) (a : Fin N) :
    (chiralBasisVecMat N a)ᵀ =
      if a.val % 2 = 0 then chiralBasisVecMat N a else -(chiralBasisVecMat N a) := by
  by_cases h : N % 2 = 0 <;>
    [rw [chiralBasisVecMat_of_even h, evenBasisVecMat_transpose];
     rw [chiralBasisVecMat_of_odd (by omega), oddBasisVecMat_transpose]]
@[simp] theorem chiralBasisVecMat_conjTranspose (N : ℕ) (a : Fin N) :
    (chiralBasisVecMat N a)ᴴ = chiralBasisVecMat N a := by
  rw [chiralBasisVecMat_def]; split_ifs <;> simp
/-- Every uniform all-`N` orthonormal basis vector matrix is unitary. -/
theorem chiralBasisVecMat_mem_unitary (N : ℕ) (a : Fin N) :
    chiralBasisVecMat N a ∈ Matrix.unitaryGroup (Fin (2 ^ (N / 2))) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]; simp

/-! ### 2. Odd Representations, Quotient mod \varkappa_N = 1, and Odd Splitting -/

/-- Linear map sending `Fin (2 * n + 1) → ℂ` to combinations of `oddBasisVecMat n a`. -/
def oddVecLinear (n : ℕ) :
    (Fin (2 * n + 1) → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ where
  toFun v := ∑ a : Fin (2 * n + 1), v a • oddBasisVecMat n a
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]
theorem oddVecLinear_def (n : ℕ) (v : Fin (2 * n + 1) → ℂ) :
    oddVecLinear n v = ∑ a : Fin (2 * n + 1), v a • oddBasisVecMat n a := (rfl)
@[simp] theorem oddVecLinear_single (n : ℕ) (a : Fin (2 * n + 1)) (c : ℂ) :
    oddVecLinear n (Pi.single a c) = c • oddBasisVecMat n a := by
  rw [oddVecLinear_def, Finset.sum_eq_single a] <;> simp_all
/-- Clifford relation `(oddVecLinear n v)^2 = Q(v) • 1` enabling the lift to `Cl(2n+1, ℂ)`. -/
theorem oddVecLinear_mul_self (n : ℕ) (v : Fin (2 * n + 1) → ℂ) :
    oddVecLinear n v * oddVecLinear n v = algebraMap ℂ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
      (euclidComplexForm (2 * n + 1) v) := by
  rw [oddVecLinear_def, Algebra.algebraMap_eq_smul_one, euclidComplexForm_apply]
  have htwo : (2 : ℂ) • ((∑ a, v a • oddBasisVecMat n a) * (∑ b, v b • oddBasisVecMat n b)) =
      (2 : ℂ) • ((∑ i, v i * v i) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) := by
    rw [two_smul, Finset.sum_mul]; simp only [Finset.mul_sum, smul_mul_smul_comm]
    nth_rw 2 [Finset.sum_comm]; rw [← Finset.sum_add_distrib, smul_comm, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single a] <;>
      [simp only [← smul_add, oddBasisVecMat_mul_self, two_smul];
       (intro b _ hba; rw [mul_comm (v b), ← smul_add, oddBasisVecMat_anticomm n hba.symm,
         neg_add_cancel, smul_zero]); simp]
  simpa [smul_smul] using congrArg ((1 / 2 : ℂ) • ·) htwo

/-- Complex chiral representation of `CliffordAlgebra (euclidComplexForm (2 * n + 1))`. -/
noncomputable def oddRepHom (n : ℕ) :
    CliffordAlgebra (euclidComplexForm (2 * n + 1)) →ₐ[ℂ] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  CliffordAlgebra.lift (euclidComplexForm (2 * n + 1)) ⟨oddVecLinear n, oddVecLinear_mul_self n⟩
theorem oddRepHom_def (n : ℕ) : oddRepHom n = CliffordAlgebra.lift (euclidComplexForm (2 * n + 1))
    ⟨oddVecLinear n, oddVecLinear_mul_self n⟩ := (rfl)
/-- Action of `oddRepHom n` on a complex vector `ι v`. -/
theorem oddRepHom_ι (n : ℕ) (v : Fin (2 * n + 1) → ℂ) :
    oddRepHom n (CliffordAlgebra.ι (euclidComplexForm (2 * n + 1)) v) =
      ∑ a : Fin (2 * n + 1), v a • oddBasisVecMat n a := by
  rw [oddRepHom_def, CliffordAlgebra.lift_ι_apply, oddVecLinear_def]
@[simp] theorem oddRepHom_ι_single (n : ℕ) (a : Fin (2 * n + 1)) :
    oddRepHom n (CliffordAlgebra.ι (euclidComplexForm (2 * n + 1)) (Pi.single a 1)) =
      oddBasisVecMat n a := by rw [oddRepHom_def, CliffordAlgebra.lift_ι_apply]; simp
/-- Pseudoscalar volume element `I_{2n+1}` in odd complex Clifford algebra. -/
def volumeElemOdd (n : ℕ) : CliffordAlgebra (euclidComplexForm (2 * n + 1)) :=
  ((List.finRange (2 * n + 1)).map fun a ↦
    CliffordAlgebra.ι (euclidComplexForm (2 * n + 1)) (Pi.single a 1)).prod
theorem volumeElemOdd_def (n : ℕ) : volumeElemOdd n = ((List.finRange (2 * n + 1)).map fun a ↦
    CliffordAlgebra.ι (euclidComplexForm (2 * n + 1)) (Pi.single a 1)).prod := (rfl)
/-- Chiral element `\varkappa_{2n+1} = (-i)^n I_{2n+1}` in odd complex Clifford algebra. -/
def chiralElemOdd (n : ℕ) : CliffordAlgebra (euclidComplexForm (2 * n + 1)) :=
  (-Complex.I) ^ n • volumeElemOdd n
theorem chiralElemOdd_def (n : ℕ) : chiralElemOdd n = (-Complex.I) ^ n • volumeElemOdd n := (rfl)
@[simp] theorem oddRepHom_volumeElemOdd (n : ℕ) :
    oddRepHom n (volumeElemOdd n) = oddPseudoscalarMat n := by
  rw [volumeElemOdd_def, map_list_prod, List.map_map, oddPseudoscalarMat_def,
    oddMultivectorMat_def, Fin.sort_univ]; congr 2; ext; simp
@[simp] theorem oddRepHom_chiralElemOdd (n : ℕ) : oddRepHom n (chiralElemOdd n) = 1 := by
  rw [chiralElemOdd_def, map_smul, oddRepHom_volumeElemOdd, ← oddChiralOpMat_def,
    oddChiralOpMat_eq_one]

/-- Real chiral representation of `CliffordAlgebra (TauCeti.realCliffordForm (2 * n + 1) 0)`. -/
noncomputable def oddRealRepHom (n : ℕ) :
    CliffordAlgebra (TauCeti.realCliffordForm (2 * n + 1) 0) →ₐ[ℝ]
      Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ where
  toRingHom := (oddRepHom n).toRingHom.comp
    ((CliffordAlgebra.map (euclidRealToComplexIsometry (2 * n + 1)).toIsometry).toRingHom.comp
      (CliffordAlgebra.ofBaseChangeAux ℂ (TauCeti.realCliffordForm (2 * n + 1) 0)).toRingHom)
  commutes' r := by
    change oddRepHom n (CliffordAlgebra.map (euclidRealToComplexIsometry (2 * n + 1)).toIsometry
      (CliffordAlgebra.ofBaseChangeAux ℂ _ (algebraMap ℝ _ r))) = algebraMap ℝ _ r
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply ℝ ℂ (CliffordAlgebra _), AlgHom.commutes,
      AlgHom.commutes, ← IsScalarTower.algebraMap_apply ℝ ℂ (Matrix _ _ ℂ)]
theorem oddRealRepHom_apply (n : ℕ)
    (x : CliffordAlgebra (TauCeti.realCliffordForm (2 * n + 1) 0)) :
    oddRealRepHom n x = oddRepHom n (CliffordAlgebra.map
      (euclidRealToComplexIsometry (2 * n + 1)).toIsometry
      (CliffordAlgebra.ofBaseChangeAux ℂ (TauCeti.realCliffordForm (2 * n + 1) 0) x)) := (rfl)
/-- Action of `oddRealRepHom n` on a real vector `ι v`. -/
theorem oddRealRepHom_ι (n : ℕ) (v : Fin (2 * n + 1) → ℝ) :
    oddRealRepHom n (CliffordAlgebra.ι (TauCeti.realCliffordForm (2 * n + 1) 0) v) =
      ∑ a : Fin (2 * n + 1), (v a : ℂ) • oddBasisVecMat n a := by
  rw [oddRealRepHom_apply, CliffordAlgebra.ofBaseChangeAux_ι, CliffordAlgebra.map_apply_ι,
    QuadraticMap.IsometryEquiv.toIsometry_apply, euclidRealToComplexIsometry_tmul, oddRepHom_ι]
  simp
@[simp] theorem oddRealRepHom_ι_single (n : ℕ) (a : Fin (2 * n + 1)) :
    oddRealRepHom n (CliffordAlgebra.ι (TauCeti.realCliffordForm (2 * n + 1) 0) (Pi.single a 1)) =
      oddBasisVecMat n a := by rw [oddRealRepHom_ι, Finset.sum_eq_single a] <;> simp_all
@[simp] theorem oddRealRepHom_reverse (n : ℕ)
    (x : CliffordAlgebra (TauCeti.realCliffordForm (2 * n + 1) 0)) :
    oddRealRepHom n (CliffordAlgebra.reverse x) = (oddRealRepHom n x)ᴴ := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | ι v => simp [oddRealRepHom_ι, Matrix.conjTranspose_sum]
  | add _ _ _ _ => simp_all
  | mul _ _ _ _ => simp_all [CliffordAlgebra.reverse.map_mul]

/-- Spinor representation matrix of a rotor in `Spin(2 * n + 1)`. -/
noncomputable def oddSpinMatrixRep (n : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n + 1) 0)) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  oddRealRepHom n (R : CliffordAlgebra (TauCeti.realCliffordForm (2 * n + 1) 0))
theorem oddSpinMatrixRep_def (n : ℕ) (R : spinGroup (TauCeti.realCliffordForm (2 * n + 1) 0)) :
    oddSpinMatrixRep n R =
      oddRealRepHom n (R : CliffordAlgebra (TauCeti.realCliffordForm (2 * n + 1) 0)) := (rfl)
@[simp] theorem oddSpinMatrixRep_one (n : ℕ) : oddSpinMatrixRep n 1 = 1 := by
  rw [oddSpinMatrixRep_def, OneMemClass.coe_one, map_one]
@[simp] theorem oddSpinMatrixRep_mul (n : ℕ)
    (R₁ R₂ : spinGroup (TauCeti.realCliffordForm (2 * n + 1) 0)) :
    oddSpinMatrixRep n (R₁ * R₂) = oddSpinMatrixRep n R₁ * oddSpinMatrixRep n R₂ := by
  rw [oddSpinMatrixRep_def, Submonoid.coe_mul, map_mul]; rfl
private theorem odd_spinGroup_reverse_eq_star {N : ℕ}
    (R : spinGroup (TauCeti.realCliffordForm N 0)) :
    CliffordAlgebra.reverse (R : CliffordAlgebra (TauCeti.realCliffordForm N 0)) =
      star (R : CliffordAlgebra (TauCeti.realCliffordForm N 0)) :=
  CliffordAlgebra.reverse_eq_star_of_mem_even ⟨_, spinGroup.mem_even R.2⟩
/-- Right-inverse property `R * R̃ = 1` in the odd spinor representation `oddSpinMatrixRep`. -/
theorem oddSpinMatrixRep_mul_reverse (n : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n + 1) 0)) : oddSpinMatrixRep n R *
      oddRealRepHom n (CliffordAlgebra.reverse (R : CliffordAlgebra _)) = 1 := by
  rw [oddSpinMatrixRep_def, ← map_mul, odd_spinGroup_reverse_eq_star,
    spinGroup.mul_star_self_of_mem R.2, map_one]
/-- Left-inverse property `R̃ * R = 1` in the odd spinor representation `oddSpinMatrixRep`. -/
theorem oddSpinMatrixRep_reverse_mul (n : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n + 1) 0)) :
    oddRealRepHom n (CliffordAlgebra.reverse (R : CliffordAlgebra _)) *
      oddSpinMatrixRep n R = 1 := by
  rw [oddSpinMatrixRep_def, ← map_mul, odd_spinGroup_reverse_eq_star,
    spinGroup.star_mul_self_of_mem R.2, map_one]
@[simp] theorem oddSpinMatrixRep_inv (n : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n + 1) 0)) : oddSpinMatrixRep n R⁻¹ =
    oddRealRepHom n (CliffordAlgebra.reverse (R : CliffordAlgebra _)) := by
  rw [oddSpinMatrixRep_def, ← spinGroup.star_eq_inv, spinGroup.coe_star,
    odd_spinGroup_reverse_eq_star]
/-- Every rotor matrix `oddSpinMatrixRep n R` in `Spin(2n + 1)` is unitary. -/
theorem oddSpinMatrixRep_mem_unitary (n : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n + 1) 0)) :
    oddSpinMatrixRep n R ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, oddSpinMatrixRep_def,
    ← oddRealRepHom_reverse]; exact oddSpinMatrixRep_mul_reverse n R

/-- Surjectivity of `oddRepHom n` onto `Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ`. -/
theorem oddRepHom_surjective (n : ℕ) : Function.Surjective (oddRepHom n) := by
  change Function.Surjective (oddRepHom n).toLinearMap
  rw [← LinearMap.range_eq_top, ← top_le_iff, ← evenMultivectorMat_span_eq_top n,
    Submodule.span_le]
  rintro _ ⟨s, rfl⟩
  refine ⟨((s.sort (· ≤ ·)).map fun a ↦
    CliffordAlgebra.ι _ (Pi.single (Fin.castAdd 1 a) 1)).prod, ?_⟩
  rw [AlgHom.toLinearMap_apply, map_list_prod, List.map_map, evenMultivectorMat_def]
  congr 2; ext; simp

private def oddSplittingList (n : ℕ) : List (Fin (2 * n + 1) → ℂ) :=
  (List.finRange (2 * n + 1)).map fun a ↦ Pi.single a 1
private theorem oddSplittingList_props (n : ℕ) :
    (oddSplittingList n).Pairwise (euclidComplexForm (2 * n + 1)).IsOrtho ∧
    Odd (oddSplittingList n).length ∧
    Submodule.span ℂ {x : Fin (2 * n + 1) → ℂ | x ∈ oddSplittingList n} = ⊤ ∧
    (-Complex.I) ^ n * (-Complex.I) ^ n *
      ((-1 : ℂ) ^ (oddSplittingList n).length.choose 2 *
        ((oddSplittingList n).map (euclidComplexForm (2 * n + 1))).prod) = 1 ∧
    (-Complex.I) ^ n •
      ((oddSplittingList n).map (CliffordAlgebra.ι (euclidComplexForm (2 * n + 1)))).prod =
      chiralElemOdd n := by
  refine ⟨?_, by simp [oddSplittingList], ?_, ?_, ?_⟩
  · rw [oddSplittingList, List.pairwise_map]
    refine (List.nodup_finRange (2 * n + 1)).pairwise_of_forall_ne fun a _ b _ hab ↦ ?_
    rw [QuadraticMap.isOrtho_def, euclidComplexForm_single, euclidComplexForm_single,
      euclidComplexForm_apply]
    simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib, Pi.single_apply]
    simp [hab, hab.symm, Finset.sum_ite_eq']
  · refine Submodule.eq_top_iff'.mpr fun v ↦ (show v = ∑ a, v a • Pi.single a 1 from by
      ext i; simp [Pi.single_apply]) ▸ Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩))
  · have hprod : ((oddSplittingList n).map (euclidComplexForm (2 * n + 1))).prod = 1 :=
      List.prod_eq_one fun x hx ↦ by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv; simp
    have hch : (2 * n + 1).choose 2 = 2 * (n * n) + n := by
      rw [Nat.choose_two_right, show 2 * n + 1 - 1 = 2 * n by omega,
        show (2 * n + 1) * (2 * n) = 2 * ((2 * n + 1) * n) by ring,
        Nat.mul_div_right _ (by decide)]; ring
    rw [show (oddSplittingList n).length = 2 * n + 1 by simp [oddSplittingList], hprod, mul_one,
      hch, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, ← mul_pow,
      show (-Complex.I) * (-Complex.I) = -1 by simp [Complex.I_mul_I], ← mul_pow]; simp
  · rw [oddSplittingList, List.map_map, chiralElemOdd_def, volumeElemOdd_def]; rfl

/-- Splitting of `CliffordAlgebra (euclidComplexForm (2 * n + 1))` along `chiralElemOdd`. -/
noncomputable def oddSplittingEquiv (n : ℕ) :
    CliffordAlgebra (euclidComplexForm (2 * n + 1)) ≃ₐ[ℂ]
      ↥(CliffordAlgebra.even (euclidComplexForm (2 * n + 1))) ×
        ↥(CliffordAlgebra.even (euclidComplexForm (2 * n + 1))) :=
  let h := oddSplittingList_props n
  CliffordAlgebra.equivEvenProdOfOddLength h.1 h.2.1 h.2.2.1 h.2.2.2.1
@[simp] theorem oddSplittingEquiv_apply_snd (n : ℕ)
    (x : CliffordAlgebra (euclidComplexForm (2 * n + 1))) :
    ((oddSplittingEquiv n x).2 : CliffordAlgebra (euclidComplexForm (2 * n + 1))) =
      TauCeti.halfOneAdd ℂ (-(chiralElemOdd n)) * x +
        TauCeti.halfOneAdd ℂ (chiralElemOdd n) * CliffordAlgebra.involute x := by
  rw [oddSplittingEquiv, CliffordAlgebra.coe_equivEvenProdOfOddLength_apply_snd,
    (oddSplittingList_props n).2.2.2.2]
@[simp] theorem oddSplittingEquiv_symm_apply (n : ℕ)
    (p : ↥(CliffordAlgebra.even (euclidComplexForm (2 * n + 1))) ×
      ↥(CliffordAlgebra.even (euclidComplexForm (2 * n + 1)))) :
    (oddSplittingEquiv n).symm p =
      TauCeti.halfOneAdd ℂ (chiralElemOdd n) * (p.1 : CliffordAlgebra _) +
        TauCeti.halfOneAdd ℂ (-(chiralElemOdd n)) * (p.2 : CliffordAlgebra _) := by
  rw [oddSplittingEquiv, CliffordAlgebra.equivEvenProdOfOddLength_symm_apply,
    (oddSplittingList_props n).2.2.2.2]
private theorem oddRepHom_halfOneAdd_pair (n : ℕ) :
    oddRepHom n (TauCeti.halfOneAdd ℂ (chiralElemOdd n)) = 1 ∧
    oddRepHom n (TauCeti.halfOneAdd ℂ (-(chiralElemOdd n))) = 0 := by
  refine ⟨?_, by simp [TauCeti.halfOneAdd_def]⟩
  rw [TauCeti.halfOneAdd_def, map_smul, map_add, map_one, oddRepHom_chiralElemOdd,
    ← two_smul ℂ (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ), invOf_smul_smul]
/-- Projection onto the first component of `oddSplittingEquiv n` preserves `oddRepHom n`. -/
theorem oddRepHom_eq_fst (n : ℕ) (x : CliffordAlgebra (euclidComplexForm (2 * n + 1))) :
    oddRepHom n ((oddSplittingEquiv n x).1 : CliffordAlgebra (euclidComplexForm (2 * n + 1))) =
      oddRepHom n x := by
  conv_rhs => rw [← (oddSplittingEquiv n).symm_apply_apply x, oddSplittingEquiv_symm_apply]
  simp [(oddRepHom_halfOneAdd_pair n).1, (oddRepHom_halfOneAdd_pair n).2]
/-- Dimension of the even subalgebra of `Cl(2n + 1, ℂ)` is `2^(2n)`. -/
theorem finrank_even_oddDim (n : ℕ) :
    Module.finrank ℂ ↥(CliffordAlgebra.even (euclidComplexForm (2 * n + 1))) = 2 ^ (2 * n) := by
  have : Nontrivial (Fin (2 * n + 1) → ℂ) :=
    ⟨⟨Pi.single 0 1, 0, fun h ↦ one_ne_zero (congrFun h 0)⟩⟩
  rw [CliffordAlgebra.finrank_even, Module.finrank_pi, Fintype.card_fin, Nat.add_sub_cancel]

/-- Isomorphism `CliffordAlgebra.even (euclidComplexForm (2 * n + 1)) ≃ₐ[ℂ] M_{2^n}(ℂ)`. -/
noncomputable def evenOddDimEquivMatrix (n : ℕ) :
    ↥(CliffordAlgebra.even (euclidComplexForm (2 * n + 1))) ≃ₐ[ℂ]
      Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  AlgEquiv.ofBijective
    ((oddRepHom n).comp (CliffordAlgebra.even (euclidComplexForm (2 * n + 1))).val)
    (OrzechProperty.bijective_of_surjective_of_finrank_le
      ((oddRepHom n).comp (CliffordAlgebra.even (euclidComplexForm (2 * n + 1))).val).toLinearMap
      (fun M ↦ let ⟨y, hy⟩ := oddRepHom_surjective n M
        ⟨(oddSplittingEquiv n y).1, by simpa using (oddRepHom_eq_fst n y).trans hy⟩)
      (by rw [finrank_even_oddDim, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self,
            mul_one, ← pow_add, two_mul]))
@[simp] theorem evenOddDimEquivMatrix_apply (n : ℕ)
    (x : ↥(CliffordAlgebra.even (euclidComplexForm (2 * n + 1)))) :
    evenOddDimEquivMatrix n x =
      oddRepHom n (x : CliffordAlgebra (euclidComplexForm (2 * n + 1))) := (rfl)
/-- Isomorphism `CliffordAlgebra (euclidComplexForm (2 * n + 1)) ≃ₐ[ℂ] M_{2^n}(ℂ)²`. -/
noncomputable def oddCliffordEquivProd (n : ℕ) :
    CliffordAlgebra (euclidComplexForm (2 * n + 1)) ≃ₐ[ℂ]
      Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ × Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (oddSplittingEquiv n).trans
    (AlgEquiv.prodCongr (evenOddDimEquivMatrix n) (evenOddDimEquivMatrix n))
@[simp] theorem oddCliffordEquivProd_apply (n : ℕ)
    (x : CliffordAlgebra (euclidComplexForm (2 * n + 1))) :
    oddCliffordEquivProd n x = (oddRepHom n x, oddRepHom n (CliffordAlgebra.involute x)) := by
  refine Prod.ext (oddRepHom_eq_fst n x) ?_
  change evenOddDimEquivMatrix n (oddSplittingEquiv n x).2 =
    oddRepHom n (CliffordAlgebra.involute x)
  rw [evenOddDimEquivMatrix_apply, oddSplittingEquiv_apply_snd]
  simp [(oddRepHom_halfOneAdd_pair n).2, (oddRepHom_halfOneAdd_pair n).1]
/-- First component of `oddCliffordEquivProd n x` equals `oddRepHom n x`. -/
theorem oddCliffordEquivProd_fst (n : ℕ) (x : CliffordAlgebra (euclidComplexForm (2 * n + 1))) :
    (oddCliffordEquivProd n x).1 = oddRepHom n x := by simp
/-- The odd chiral element `chiralElemOdd n` is central in `Cl(2n + 1, ℂ)`. -/
theorem chiralElemOdd_mem_center (n : ℕ) :
    chiralElemOdd n ∈ Subalgebra.center ℂ (CliffordAlgebra (euclidComplexForm (2 * n + 1))) := by
  have h := oddSplittingList_props n; rw [← h.2.2.2.2]
  exact Subalgebra.smul_mem _
    (CliffordAlgebra.prod_map_ι_mem_center_of_odd_length h.1 h.2.1 h.2.2.1) _
/-- Kernel of `oddRepHom n` is the principal ideal generated by `\varkappa_{2n+1} - 1`. -/
theorem oddRepHom_ker (n : ℕ) :
    RingHom.ker (oddRepHom n) = Ideal.span {chiralElemOdd n - 1} := by
  apply le_antisymm
  · intro x hx
    have h := oddSplittingList_props n
    have hodd : chiralElemOdd n ∈ CliffordAlgebra.evenOdd (euclidComplexForm (2 * n + 1)) 1 :=
      h.2.2.2.2 ▸ Submodule.smul_mem _ _
        (CliffordAlgebra.prod_map_ι_mem_evenOdd_one_of_odd_length h.2.1)
    have hprod0 : oddCliffordEquivProd n ((1 + chiralElemOdd n) * x) = 0 := by
      simp [CliffordAlgebra.involute_eq_of_mem_odd hodd, show oddRepHom n x = 0 from hx]
    have hcx : chiralElemOdd n * x = -x := eq_neg_of_add_eq_zero_right (by
      simpa [add_mul, one_mul] using
        (oddCliffordEquivProd n).injective (hprod0.trans (map_zero _).symm))
    rw [show x = (-(1 / 2 : ℂ) • x) * (chiralElemOdd n - 1) by
      rw [smul_mul_assoc, mul_sub, mul_one,
        Subalgebra.mem_center_iff.mp (chiralElemOdd_mem_center n) x, hcx]; module]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    change oddRepHom n (chiralElemOdd n - 1) = 0; simp
/-- Two-sidedness of the principal ideal generated by `\varkappa_{2n+1} - 1`. -/
instance instIsTwoSided_spanChiralElemOddSubOne (n : ℕ) :
    (Ideal.span {chiralElemOdd n - 1}).IsTwoSided := by rw [← oddRepHom_ker n]; infer_instance
/-- Isomorphism `(CliffordAlgebra (euclidComplexForm (2 * n + 1)) ⧸ Ideal.span {κ - 1}) ≃ₐ[ℂ]
M_{2^n}(ℂ)`. -/
noncomputable def oddQuotAlgEquiv (n : ℕ) :
    (CliffordAlgebra (euclidComplexForm (2 * n + 1)) ⧸ Ideal.span {chiralElemOdd n - 1}) ≃ₐ[ℂ]
      Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (Ideal.quotientEquivAlgOfEq ℂ (oddRepHom_ker n).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (oddRepHom_surjective n))
@[simp] theorem oddQuotAlgEquiv_mk (n : ℕ) (x : CliffordAlgebra (euclidComplexForm (2 * n + 1))) :
    oddQuotAlgEquiv n (Ideal.Quotient.mk _ x) = oddRepHom n x := by
  rw [oddQuotAlgEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]

/-! ### 3. Odd Spinor Metrics, All-N Table 1 & Table 2, Period-8 Periodicity, and Basis Signs -/

/-- Standard odd spinor metric `\varepsilon_{2n+1} = \varepsilon_{2n} \varkappa_{2n}`. -/
def oddSpinorMetric (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  evenSpinorMetric n * evenChiralOpMat n
theorem oddSpinorMetric_def (n : ℕ) :
    oddSpinorMetric n = evenSpinorMetric n * evenChiralOpMat n := (rfl)
@[simp] theorem oddSpinorMetric_zero : oddSpinorMetric 0 = 1 := by simp [oddSpinorMetric_def]
@[simp] theorem oddSpinorMetric_succ (n : ℕ) : oddSpinorMetric (n + 1) =
    blockMat 0 (-(oddSpinorMetric n)) (((-1 : ℂ) ^ n) • oddSpinorMetric n) 0 := by
  rw [oddSpinorMetric_def, evenSpinorMetric_succ, evenChiralOpMat_succ, blockMat_mul]
  simp [oddSpinorMetric_def]
/-- `\varepsilon_{2n+1} = (-1)^n \varepsilon_{\mathrm{alt}, 2n}`. -/
theorem oddSpinorMetric_eq_sign_evenAltSpinorMetric (n : ℕ) :
    oddSpinorMetric n = (-1 : ℂ) ^ n • evenAltSpinorMetric n := by
  rw [evenAltSpinorMetric_eq_evenChiralOpMat_mul, evenChiralOpMat_mul_evenSpinorMetric, smul_smul,
    ← mul_pow]; simp [oddSpinorMetric_def]
@[simp] theorem oddSpinorMetric_map_conj (n : ℕ) :
    (oddSpinorMetric n).map (starRingEnd ℂ) = oddSpinorMetric n := by
  rw [oddSpinorMetric_eq_sign_evenAltSpinorMetric, Matrix.map_smul, evenAltSpinorMetric_map_conj]
  simp
@[simp] theorem oddSpinorMetric_mul_transpose (n : ℕ) :
    oddSpinorMetric n * (oddSpinorMetric n)ᵀ = 1 := by
  rw [oddSpinorMetric_eq_sign_evenAltSpinorMetric, Matrix.transpose_smul, smul_mul_smul_comm,
    evenAltSpinorMetric_mul_transpose, ← mul_pow]; simp
@[simp] theorem oddSpinorMetric_transpose_mul (n : ℕ) :
    (oddSpinorMetric n)ᵀ * oddSpinorMetric n = 1 := by
  rw [oddSpinorMetric_eq_sign_evenAltSpinorMetric, Matrix.transpose_smul, smul_mul_smul_comm,
    evenAltSpinorMetric_transpose_mul, ← mul_pow]; simp
/-- Square of `oddSpinorMetric n`: `\varepsilon_{2n+1}^2 = (-1)^{(2n+2)/4} \cdot 1`. -/
theorem oddSpinorMetric_mul_self (n : ℕ) : oddSpinorMetric n * oddSpinorMetric n =
    ((-1 : ℂ) ^ ((2 * n + 2) / 4)) • 1 := by
  rw [oddSpinorMetric_eq_sign_evenAltSpinorMetric, smul_mul_smul_comm,
    evenAltSpinorMetric_mul_self, ← mul_pow]; simp
/-- Transpose symmetry `\varepsilon_{2n+1}^\top = (-1)^{(2n+2)/4} \varepsilon_{2n+1}`. -/
theorem oddSpinorMetric_transpose_eq_sign_smul (n : ℕ) :
    (oddSpinorMetric n)ᵀ = ((-1 : ℂ) ^ ((2 * n + 2) / 4)) • oddSpinorMetric n := by
  have h := congrArg ((oddSpinorMetric n)ᵀ * ·) (oddSpinorMetric_mul_self n)
  rw [← mul_assoc, oddSpinorMetric_transpose_mul, one_mul, mul_smul_comm, mul_one] at h
  simpa [smul_smul, ← mul_pow] using congrArg (((-1 : ℂ) ^ ((2 * n + 2) / 4)) • ·) h.symm

/-- Uniform all-`N` standard spinor metric `\varepsilon_N`. -/
def chiralSpinorMetric (N : ℕ) : Matrix (Fin (2 ^ (N / 2))) (Fin (2 ^ (N / 2))) ℂ :=
  if N % 2 = 0 then evenSpinorMetric (N / 2) else oddSpinorMetric (N / 2)
/-- Uniform all-`N` alternative spinor metric. -/
def chiralAltSpinorMetric (N : ℕ) : Matrix (Fin (2 ^ (N / 2))) (Fin (2 ^ (N / 2))) ℂ :=
  evenAltSpinorMetric (N / 2)
theorem chiralSpinorMetric_def (N : ℕ) : chiralSpinorMetric N =
    if N % 2 = 0 then evenSpinorMetric (N / 2) else oddSpinorMetric (N / 2) := (rfl)
theorem chiralAltSpinorMetric_def (N : ℕ) :
    chiralAltSpinorMetric N = evenAltSpinorMetric (N / 2) := (rfl)
@[simp] theorem chiralSpinorMetric_mul_transpose (N : ℕ) :
    chiralSpinorMetric N * (chiralSpinorMetric N)ᵀ = 1 := by
  rw [chiralSpinorMetric_def]; split_ifs <;> simp
@[simp] theorem chiralSpinorMetric_transpose_mul (N : ℕ) :
    (chiralSpinorMetric N)ᵀ * chiralSpinorMetric N = 1 := by
  rw [chiralSpinorMetric_def]; split_ifs <;> simp
/-- All-`N` Table 1 for standard spinor metric. -/
theorem chiralSpinorMetric_mul_self (N : ℕ) :
    chiralSpinorMetric N * chiralSpinorMetric N = ((-1 : ℂ) ^ ((N + 1) / 4)) • 1 := by
  rw [chiralSpinorMetric_def]; split_ifs
  · rw [evenSpinorMetric_mul_self, show 2 * (N / 2) + 1 = N + 1 by omega]
  · rw [oddSpinorMetric_mul_self, show 2 * (N / 2) + 2 = N + 1 by omega]
/-- All-`N` Table 1 transpose symmetry `\varepsilon_N^\top = (-1)^{(N+1)/4} \varepsilon_N`. -/
theorem chiralSpinorMetric_transpose_eq (N : ℕ) :
    (chiralSpinorMetric N)ᵀ = ((-1 : ℂ) ^ ((N + 1) / 4)) • chiralSpinorMetric N := by
  rw [chiralSpinorMetric_def]; split_ifs
  · rw [evenSpinorMetric_transpose_eq_sign_smul, show 2 * (N / 2) + 1 = N + 1 by omega]
  · rw [oddSpinorMetric_transpose_eq_sign_smul, show 2 * (N / 2) + 2 = N + 1 by omega]
/-- All-`N` Table 1 for alternative spinor metric. -/
theorem chiralAltSpinorMetric_mul_self (N : ℕ) :
    chiralAltSpinorMetric N * chiralAltSpinorMetric N = ((-1 : ℂ) ^ ((N + 2) / 4)) • 1 := by
  rw [chiralAltSpinorMetric_def, evenAltSpinorMetric_mul_self,
    show (2 * (N / 2) + 2) / 4 = (N + 2) / 4 by omega]
/-- All-`N` Table 1 transpose symmetry `\varepsilon_{\mathrm{alt}, N}^\top`. -/
theorem chiralAltSpinorMetric_transpose_eq (N : ℕ) :
    (chiralAltSpinorMetric N)ᵀ = ((-1 : ℂ) ^ ((N + 2) / 4)) • chiralAltSpinorMetric N := by
  rw [chiralAltSpinorMetric_def, evenAltSpinorMetric_transpose_eq_sign_smul,
    show (2 * (N / 2) + 2) / 4 = (N + 2) / 4 by omega]

/-- Transpose-commutation law for `oddBasisVecMat n a` and `oddSpinorMetric n`. -/
theorem oddBasisVecMat_transpose_mul_oddSpinorMetric (n : ℕ) (a : Fin (2 * n + 1)) :
    (oddBasisVecMat n a)ᵀ * oddSpinorMetric n =
      ((-1 : ℂ) ^ n) • (oddSpinorMetric n * oddBasisVecMat n a) := by
  by_cases ha : a.val < 2 * n
  · rw [oddBasisVecMat_of_lt ha, oddSpinorMetric_eq_sign_evenAltSpinorMetric, mul_smul_comm,
      evenBasisVecMat_transpose_mul_evenAltSpinorMetric, show (2 * n) / 2 = n by omega,
      ← smul_mul_assoc]
  · obtain rfl : a = Fin.last (2 * n) := Fin.ext (by simp; omega)
    rw [oddBasisVecMat_last, evenChiralOpMat_transpose, oddSpinorMetric_def, ← mul_assoc,
      evenChiralOpMat_mul_evenSpinorMetric, smul_mul_assoc]
/-- Transpose-commutation law for `oddBasisVecMat n a` and `evenAltSpinorMetric n`. -/
theorem oddBasisVecMat_transpose_mul_evenAltSpinorMetric (n : ℕ) (a : Fin (2 * n + 1)) :
    (oddBasisVecMat n a)ᵀ * evenAltSpinorMetric n =
      ((-1 : ℂ) ^ n) • (evenAltSpinorMetric n * oddBasisVecMat n a) := by
  have halt : evenAltSpinorMetric n = (-1 : ℂ) ^ n • oddSpinorMetric n := by
    rw [oddSpinorMetric_eq_sign_evenAltSpinorMetric, smul_smul, ← mul_pow]; simp
  rw [halt, mul_smul_comm, oddBasisVecMat_transpose_mul_oddSpinorMetric, ← smul_mul_assoc]
/-- `oddMultivectorMat` vs. `\varepsilon_{2n+1}`. -/
theorem oddMultivectorMat_transpose_mul_oddSpinorMetric (n : ℕ) (s : Finset (Fin (2 * n + 1))) :
    (oddMultivectorMat n s)ᵀ * oddSpinorMetric n =
      (((-1 : ℂ) ^ n) ^ s.card) • (oddSpinorMetric n * oddMultivectorRevMat n s) := by
  have hlist : ∀ l : List (Fin (2 * n + 1)),
      ((l.map (oddBasisVecMat n)).prod)ᵀ * oddSpinorMetric n = ((-1 : ℂ) ^ n) ^ l.length •
        (oddSpinorMetric n * (l.reverse.map (oddBasisVecMat n)).prod) := fun l ↦ by
    induction l with | nil => simp | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, Matrix.transpose_mul, List.reverse_cons,
        List.map_append, List.prod_append, List.map_nil, List.prod_nil, mul_one, List.length_cons]
      rw [mul_assoc, oddBasisVecMat_transpose_mul_oddSpinorMetric n a, mul_smul_comm, ← mul_assoc,
        ih, smul_mul_assoc, smul_smul, mul_assoc, ← pow_succ']
  simpa [oddMultivectorMat_def, oddMultivectorRevMat_def] using hlist (s.sort (· ≤ ·))
/-- All-`N` Table 2 for standard spinor metric. -/
theorem chiralBasisVecMat_transpose_mul_chiralSpinorMetric (N : ℕ) (a : Fin N) :
    (chiralBasisVecMat N a)ᵀ * chiralSpinorMetric N =
      ((-1 : ℂ) ^ ((N + 3) / 2)) • (chiralSpinorMetric N * chiralBasisVecMat N a) := by
  rw [chiralBasisVecMat_def, chiralSpinorMetric_def]; split_ifs
  · rw [evenBasisVecMat_transpose_mul_evenSpinorMetric,
      show (2 * (N / 2) + 3) / 2 = (N + 3) / 2 by omega]
  · rw [oddBasisVecMat_transpose_mul_oddSpinorMetric, show (N + 3) / 2 = N / 2 + 2 by omega,
      pow_add, neg_one_sq, mul_one]
/-- All-`N` Table 2 for alternative spinor metric. -/
theorem chiralBasisVecMat_transpose_mul_chiralAltSpinorMetric (N : ℕ) (a : Fin N) :
    (chiralBasisVecMat N a)ᵀ * chiralAltSpinorMetric N =
      ((-1 : ℂ) ^ (N / 2)) • (chiralAltSpinorMetric N * chiralBasisVecMat N a) := by
  rw [chiralBasisVecMat_def, chiralAltSpinorMetric_def]; split_ifs
  · rw [evenBasisVecMat_transpose_mul_evenAltSpinorMetric,
      show (2 * (N / 2)) / 2 = N / 2 by omega]
  · exact oddBasisVecMat_transpose_mul_evenAltSpinorMetric _ _

/-- Period-8 periodicity of Tables 1--2 for `chiralSpinorMetric` and `chiralAltSpinorMetric`. -/
theorem period_eight_chiralSpinorMetric_mul_self (N : ℕ) :
    chiralSpinorMetric (N + 8) * chiralSpinorMetric (N + 8) = ((-1 : ℂ) ^ ((N + 1) / 4)) • 1 := by
  rw [chiralSpinorMetric_mul_self, show (N + 8 + 1) / 4 = (N + 1) / 4 + 2 by omega,
    pow_add, neg_one_sq, mul_one]
/-- Period-8 invariance of `chiralSpinorMetric` transpose symmetry. -/
theorem period_eight_chiralSpinorMetric_transpose_eq (N : ℕ) : (chiralSpinorMetric (N + 8))ᵀ =
    ((-1 : ℂ) ^ ((N + 1) / 4)) • chiralSpinorMetric (N + 8) := by
  rw [chiralSpinorMetric_transpose_eq, show (N + 8 + 1) / 4 = (N + 1) / 4 + 2 by omega,
    pow_add, neg_one_sq, mul_one]
/-- Period-8 invariance of `chiralAltSpinorMetric` square sign. -/
theorem period_eight_chiralAltSpinorMetric_mul_self (N : ℕ) :
    chiralAltSpinorMetric (N + 8) * chiralAltSpinorMetric (N + 8) =
      ((-1 : ℂ) ^ ((N + 2) / 4)) • 1 := by
  rw [chiralAltSpinorMetric_mul_self, show (N + 8 + 2) / 4 = (N + 2) / 4 + 2 by omega,
    pow_add, neg_one_sq, mul_one]
/-- Period-8 invariance of `chiralAltSpinorMetric` transpose symmetry. -/
theorem period_eight_chiralAltSpinorMetric_transpose_eq (N : ℕ) :
    (chiralAltSpinorMetric (N + 8))ᵀ =
      ((-1 : ℂ) ^ ((N + 2) / 4)) • chiralAltSpinorMetric (N + 8) := by
  rw [chiralAltSpinorMetric_transpose_eq, show (N + 8 + 2) / 4 = (N + 2) / 4 + 2 by omega,
    pow_add, neg_one_sq, mul_one]
/-- Period-8 invariance of Table 2 transpose commutation for `chiralSpinorMetric`. -/
theorem period_eight_chiralBasisVecMat_transpose_mul_chiralSpinorMetric (N : ℕ)
    (a : Fin (N + 8)) : (chiralBasisVecMat (N + 8) a)ᵀ * chiralSpinorMetric (N + 8) =
      ((-1 : ℂ) ^ ((N + 3) / 2)) •
        (chiralSpinorMetric (N + 8) * chiralBasisVecMat (N + 8) a) := by
  rw [chiralBasisVecMat_transpose_mul_chiralSpinorMetric,
    show (N + 8 + 3) / 2 = (N + 3) / 2 + 4 by omega, pow_add,
    show (-1 : ℂ) ^ 4 = 1 by norm_num, mul_one]
/-- Period-8 invariance of Table 2 transpose commutation for `chiralAltSpinorMetric`. -/
theorem period_eight_chiralBasisVecMat_transpose_mul_chiralAltSpinorMetric (N : ℕ)
    (a : Fin (N + 8)) : (chiralBasisVecMat (N + 8) a)ᵀ * chiralAltSpinorMetric (N + 8) =
      ((-1 : ℂ) ^ (N / 2)) •
        (chiralAltSpinorMetric (N + 8) * chiralBasisVecMat (N + 8) a) := by
  have hexp : (-1 : ℂ) ^ ((N + 8) / 2) = (-1 : ℂ) ^ (N / 2) := by
    rw [show (N + 8) / 2 = N / 2 + 4 by omega, pow_add, show (-1 : ℂ) ^ 4 = 1 by norm_num,
      mul_one]
  rw [chiralBasisVecMat_transpose_mul_chiralAltSpinorMetric, hexp]

/-- Even elements satisfy `(oddRealRepHom n x)ᵀ * E = E * oddRealRepHom n (reverse x)`. -/
theorem oddRealRepHom_even_transpose_mul_metric {n : ℕ}
    (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (s : ℂ) (hs : s * s = 1)
    (hE : ∀ a : Fin (2 * n + 1), (oddBasisVecMat n a)ᵀ * E = s • (E * oddBasisVecMat n a))
    {x : CliffordAlgebra (TauCeti.realCliffordForm (2 * n + 1) 0)}
    (hx : x ∈ CliffordAlgebra.even (TauCeti.realCliffordForm (2 * n + 1) 0)) :
    (oddRealRepHom n x)ᵀ * E = E * oddRealRepHom n (CliffordAlgebra.reverse x) := by
  have hι : ∀ v : Fin (2 * n + 1) → ℝ, (oddRealRepHom n (CliffordAlgebra.ι _ v))ᵀ * E =
      s • (E * oddRealRepHom n (CliffordAlgebra.ι _ v)) := fun v ↦ by
    rw [oddRealRepHom_ι, Matrix.transpose_sum, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [Matrix.transpose_smul, Matrix.smul_mul, hE a, Matrix.mul_smul, smul_comm]
  rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule] at hx
  induction x, hx using CliffordAlgebra.even_induction with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | add x y _ _ ihx ihy => simp [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, ihx, ihy]
  | ι_mul_ι_mul m₁ m₂ x _ ih =>
    rw [map_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    have hpair : (oddRealRepHom n (CliffordAlgebra.ι _ m₁ * CliffordAlgebra.ι _ m₂))ᵀ * E =
        E * oddRealRepHom n (CliffordAlgebra.ι _ m₂ * CliffordAlgebra.ι _ m₁) := by
      rw [map_mul, Matrix.transpose_mul, Matrix.mul_assoc, hι m₁, Matrix.mul_smul,
        ← Matrix.mul_assoc, hι m₂, Matrix.smul_mul, smul_smul, hs, one_smul, Matrix.mul_assoc,
        map_mul]
    rw [hpair, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← map_mul,
      CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse.map_mul,
      CliffordAlgebra.reverse_ι, CliffordAlgebra.reverse_ι]

/-- Invariance of `oddSpinorMetric n` under `Spin(2n + 1)` rotors. -/
theorem oddSpinMatrixRep_transpose_mul_oddSpinorMetric (n : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n + 1) 0)) :
    (oddSpinMatrixRep n R)ᵀ * oddSpinorMetric n =
      oddSpinorMetric n * oddRealRepHom n (CliffordAlgebra.reverse (R : CliffordAlgebra _)) :=
  oddRealRepHom_even_transpose_mul_metric _ _ (by rw [← mul_pow]; simp)
    (oddBasisVecMat_transpose_mul_oddSpinorMetric n) (spinGroup.mem_even R.2)
/-- Invariance of `evenAltSpinorMetric n` under `Spin(2n + 1)` rotors. -/
theorem oddSpinMatrixRep_transpose_mul_evenAltSpinorMetric (n : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n + 1) 0)) :
    (oddSpinMatrixRep n R)ᵀ * evenAltSpinorMetric n =
      evenAltSpinorMetric n * oddRealRepHom n (CliffordAlgebra.reverse (R : CliffordAlgebra _)) :=
  oddRealRepHom_even_transpose_mul_metric _ _ (by rw [← mul_pow]; simp)
    (oddBasisVecMat_transpose_mul_evenAltSpinorMetric n) (spinGroup.mem_even R.2)
/-- Transformation of `rowSpinor (oddSpinorMetric n)` under a `Spin(2n + 1)` rotor. -/
theorem rowSpinor_oddSpinorMetric_rotor_mulVec (n : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n + 1) 0)) (ψ : Fin (2 ^ n) → ℂ) :
    rowSpinor (oddSpinorMetric n) (oddSpinMatrixRep n R *ᵥ ψ) = rowSpinor (oddSpinorMetric n) ψ ᵥ*
      oddRealRepHom n (CliffordAlgebra.reverse (R : CliffordAlgebra _)) := by
  rw [rowSpinor_def, rowSpinor_def, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
    oddSpinMatrixRep_transpose_mul_oddSpinorMetric, ← Matrix.vecMul_vecMul]
/-- Generic `Spin(2n + 1)` rotor invariance of `spinorScalar E`. -/
theorem spinorScalar_odd_rotor_mulVec {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n + 1) 0)) (hE : (oddSpinMatrixRep n R)ᵀ * E =
      E * oddRealRepHom n (CliffordAlgebra.reverse (R : CliffordAlgebra _)))
    (ψ χ : Fin (2 ^ n) → ℂ) :
    spinorScalar E (oddSpinMatrixRep n R *ᵥ ψ) (oddSpinMatrixRep n R *ᵥ χ) =
      spinorScalar E ψ χ := by
  rw [spinorScalar_def, rowSpinor_def, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hE,
    ← Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    oddSpinMatrixRep_reverse_mul, Matrix.vecMul_one, ← rowSpinor_def, ← spinorScalar_def]
/-- `Spin(2n + 1)` invariance of the scalar product with respect to `oddSpinorMetric n`. -/
theorem spinorScalar_oddSpinorMetric_rotor_mulVec (n : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n + 1) 0)) (ψ χ : Fin (2 ^ n) → ℂ) :
    spinorScalar (oddSpinorMetric n) (oddSpinMatrixRep n R *ᵥ ψ) (oddSpinMatrixRep n R *ᵥ χ) =
      spinorScalar (oddSpinorMetric n) ψ χ :=
  spinorScalar_odd_rotor_mulVec _ R (oddSpinMatrixRep_transpose_mul_oddSpinorMetric n R) ψ χ
/-- `Spin(2n + 1)` invariance of the scalar product with respect to `evenAltSpinorMetric n`. -/
theorem spinorScalar_evenAltSpinorMetric_odd_rotor_mulVec (n : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n + 1) 0)) (ψ χ : Fin (2 ^ n) → ℂ) :
    spinorScalar (evenAltSpinorMetric n) (oddSpinMatrixRep n R *ᵥ ψ)
      (oddSpinMatrixRep n R *ᵥ χ) = spinorScalar (evenAltSpinorMetric n) ψ χ :=
  spinorScalar_odd_rotor_mulVec _ R (oddSpinMatrixRep_transpose_mul_evenAltSpinorMetric n R) ψ χ
/-- Corrected `\varepsilon_{2n+1}` action on basis spinors. -/
theorem oddSpinorMetric_mulVec_basisSpinor (n : ℕ) (a : Fin n → Bool) :
    oddSpinorMetric n *ᵥ basisSpinor n a =
      (∏ k : Fin n, if a k then (-1 : ℂ) ^ (k : ℕ) else (-1 : ℂ)) •
        basisSpinor n (bitFlip a) := by
  rw [oddSpinorMetric_eq_sign_evenAltSpinorMetric, Matrix.smul_mulVec,
    evenAltSpinorMetric_mulVec_basisSpinor, smul_smul]
  congr 1; rw [show (-1 : ℂ) ^ n = ∏ _k : Fin n, (-1 : ℂ) by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_; cases a k <;> simp [pow_succ']

/-! ### 4. Extra Symmetry and Rotations in Odd Dimensions -/

/-- Orthogonality of `e_a` and `e_{2n}` in `TauCeti.realCliffordForm (2 * n + 1) 0`. -/
theorem oddExtraSpinRotation_isOrtho (n : ℕ) (a : Fin (2 * n)) :
    (TauCeti.realCliffordForm (2 * n + 1) 0).IsOrtho
      (Pi.single ⟨a.val, by omega⟩ 1) (Pi.single ⟨2 * n, by omega⟩ 1) :=
  TauCeti.isOrtho_realCliffordForm_single
    (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega) 1 1
/-- Extra `Spin(2n + 1)` rotation by `θ` in `(e_a, e_{2n})`. -/
noncomputable def oddExtraSpinRotation (n : ℕ) (a : Fin (2 * n)) (θ : ℝ) :
    spinGroup (TauCeti.realCliffordForm (2 * n + 1) 0) :=
  CliffordAlgebra.spinRotation (TauCeti.realCliffordForm (2 * n + 1) 0)
    (Pi.single ⟨a.val, by omega⟩ 1) (Pi.single ⟨2 * n, by omega⟩ 1)
    (TauCeti.realCliffordForm_zero_single_one (2 * n + 1) ⟨a.val, by omega⟩)
    (TauCeti.realCliffordForm_zero_single_one (2 * n + 1) ⟨2 * n, by omega⟩)
    (oddExtraSpinRotation_isOrtho n a) (-θ / 2)
theorem oddExtraSpinRotation_def (n : ℕ) (a : Fin (2 * n)) (θ : ℝ) :
    oddExtraSpinRotation n a θ =
      CliffordAlgebra.spinRotation (TauCeti.realCliffordForm (2 * n + 1) 0)
        (Pi.single ⟨a.val, by omega⟩ 1) (Pi.single ⟨2 * n, by omega⟩ 1)
        (TauCeti.realCliffordForm_zero_single_one (2 * n + 1) ⟨a.val, by omega⟩)
        (TauCeti.realCliffordForm_zero_single_one (2 * n + 1) ⟨2 * n, by omega⟩)
        (oddExtraSpinRotation_isOrtho n a) (-θ / 2) := (rfl)
@[simp] theorem oddExtraSpinRotation_zero (n : ℕ) (a : Fin (2 * n)) :
    oddExtraSpinRotation n a 0 = 1 := by
  rw [oddExtraSpinRotation_def, neg_zero, zero_div, CliffordAlgebra.spinRotation_zero]
/-- Spinor matrix of an extra odd-dimensional rotation `oddExtraSpinRotation n a θ`. -/
theorem oddSpinMatrixRep_oddExtraSpinRotation (n : ℕ) (a : Fin (2 * n)) (θ : ℝ) :
    oddSpinMatrixRep n (oddExtraSpinRotation n a θ) = (Real.cos (θ / 2) : ℂ) • 1 -
      (Real.sin (θ / 2) : ℂ) • (evenBasisVecMat n a * evenChiralOpMat n) := by
  rw [oddSpinMatrixRep_def, oddExtraSpinRotation_def, CliffordAlgebra.coe_spinRotation, map_mul,
    map_add, map_smul, map_smul, map_add, map_smul, map_smul, oddRealRepHom_ι_single,
    oddRealRepHom_ι_single, show (⟨a.val, by omega⟩ : Fin (2 * n + 1)) = Fin.castAdd 1 a from rfl,
    show (⟨2 * n, by omega⟩ : Fin (2 * n + 1)) = Fin.last (2 * n) from rfl,
    oddBasisVecMat_castAdd, oddBasisVecMat_last, mul_add, mul_smul_comm, mul_smul_comm,
    evenBasisVecMat_mul_self, neg_div, Real.cos_neg, Real.sin_neg]
  rw [← algebraMap_smul ℂ (Real.cos _), ← algebraMap_smul ℂ (-Real.sin _)]
  simp [Complex.coe_algebraMap, sub_eq_add_neg]
/-- `ι e_a * ι e_{2n}` maps to `\bgamma_a \varkappa_{2n}`. -/
theorem oddRealRepHom_extraBivector (n : ℕ) (a : Fin (2 * n)) :
    oddRealRepHom n (CliffordAlgebra.ι _ (Pi.single ⟨a.val, by omega⟩ 1) *
      CliffordAlgebra.ι _ (Pi.single ⟨2 * n, by omega⟩ 1)) =
      evenRepHom n (CliffordAlgebra.ι _ (Pi.single a 1) * chiralElem n) := by
  rw [map_mul, map_mul, oddRealRepHom_ι_single, oddRealRepHom_ι_single,
    show (⟨a.val, by omega⟩ : Fin (2 * n + 1)) = Fin.castAdd 1 a from rfl,
    show (⟨2 * n, by omega⟩ : Fin (2 * n + 1)) = Fin.last (2 * n) from rfl,
    oddBasisVecMat_castAdd, oddBasisVecMat_last, evenRepHom_ι_single, evenRepHom_chiralElem]
/-- Vector action of `oddExtraSpinRotation n a θ` on `e_a` in `SO(2n + 1)`. -/
theorem spinVectorAction_oddExtraSpinRotation_left (n : ℕ) (a : Fin (2 * n)) (θ : ℝ) :
    CliffordAlgebra.spinVectorAction (TauCeti.realCliffordForm (2 * n + 1) 0)
        (oddExtraSpinRotation n a θ) (Pi.single ⟨a.val, by omega⟩ 1) =
      Real.cos θ • Pi.single ⟨a.val, by omega⟩ 1 +
        Real.sin θ • Pi.single ⟨2 * n, by omega⟩ 1 := by
  have hsq : ((Circle.exp (-θ / 2) : Circle) : ℂ) ^ 2 =
      Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [oddExtraSpinRotation_def, CliffordAlgebra.spinRotation_eq_spinCircle,
    CliffordAlgebra.spinVectorAction_spinCircle_left, hsq,
    TauCeti.realCliffordForm_zero_single_one, mul_one, Complex.exp_ofReal_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
/-- Bivector-dimension count: `2n(2n-1)/2 + 2n = (2n+1)(2n)/2`. -/
theorem bivectorCount_odd_eq (n : ℕ) :
    2 * n * (2 * n - 1) / 2 + 2 * n = (2 * n + 1) * (2 * n) / 2 := by
  have h : (2 * n).choose 2 + 2 * n = (2 * n + 1).choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  rwa [Nat.choose_two_right, Nat.choose_two_right, show 2 * n + 1 - 1 = 2 * n by omega] at h

end Papers.arxiv_2212_11998
