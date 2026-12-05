module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Sola, "A note on polydegree $(n,1)$
   rational inner functions, slice matrices, and singularities", arXiv:2207.08961,
   https://arxiv.org/abs/2207.08961, DOI: https://doi.org/10.1007/s00013-022-01812-3. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08961.LocalIntegrability
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Symmetric $d$-Variable Rational Inner Functions and Iterated Slice Matrix Powers

This module develops the canonical $d$-variable symmetric rational inner family ($d = m + 1 \ge 2$)
$$
\phi_d(z) = \frac{d \prod_{k=1}^d z_k - \sum_{j=1}^d \prod_{k \ne j} z_k}{d - \sum_{k=1}^d z_k},
$$
its slice matrix powers $M_{\phi_d}(\hat{\zeta})^N$, exact algebraic coprimality, irreducibility,
and full polydegree $(N, \dots, N, 1)$ via Chebyshev polynomials and a rotated-diagonal argument,
and the explicit three-variable $N = 2$ denominator $p_{3,2}$. All declarations live in
`namespace Papers.arxiv_2207_08961`.

## Main declarations

* **Symmetric family**: `symDenom`, `symNum`, `symRatInner`, `degreeOf_symDenom`,
  `reflection_symDenom`, `symRatInner_eq`, `irreducible_symDenom`,
  `isStableOnPolydisc_symDenom`, `isAtoral_symDenom`, `polydiscSingularitySet_symRatInner`,
  `isFiniteSingularityPoly_symDenom`.
* **Slice matrix, Chebyshev recurrence, coprimality, and polydegree**: `slicePoly₁_symDenom`,
  `slicePoly₂_symDenom`, `sliceRefl₁_symDenom`, `sliceRefl₂_symDenom`,
  `sliceMatrix_symDenom_one`, `sliceMatrix_symDenom_one_pow`,
  `sliceMatrix_symDenom_one_pow_apply_ne_zero`, `chebU`, `matrix_pow_succ_eq_chebU`,
  `dvd_chebU_succ_sub_pow`, `chebU_casorati`,
  `isRelPrime_reflectWith_of_ne_zero_closedBall`, `irreducible_trace_sliceMatrixPoly_symDenom`,
  `isRelPrime_det_trace_sliceMatrixPoly_symDenom`, `symIterDenom`, `symIterNum`,
  `isRelPrime_sliceMatrixPoly_symDenom_pow_bottom`, `irreducible_symIterDenom`,
  `isRelPrime_symIterNum_symIterDenom`, `degreeOf_symIterDenom_castSucc`,
  `degreeOf_symIterDenom_last`, `symIterDenom_three_two_eq`.

## Source correspondence

In `main.tex` (`arXiv:2207.08961`):

* Equation `\eqref{faveRIF}` (`main.tex:124-129`): `symDenom`, `symNum`, `symRatInner`,
  `reflection_symDenom`, `symRatInner_eq`, `polydiscSingularitySet_symRatInner`,
  `isFiniteSingularityPoly_symDenom`.
* Example `\label{dpowerex}` (`main.tex:272-293`): `sliceMatrix_symDenom_one_pow_apply_ne_zero`,
  `irreducible_symIterDenom`, `isRelPrime_symIterNum_symIterDenom`,
  `degreeOf_symIterDenom_castSucc`, `degreeOf_symIterDenom_last`,
  and `symIterDenom_three_two_eq` (`main.tex:291`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_08961

open MvPolynomial Complex Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology

/-! ### Section 1: The $d$-variable symmetric family -/

section SymFamily

/-- The $(m + 1)$-variable symmetric denominator polynomial $p_d(z) = d - \sum_{i=1}^d z_i$
with $d = m + 1$. -/
noncomputable def symDenom (m : ℕ) : MvPolynomial (Fin (m + 1)) ℂ :=
  C ((m + 1 : ℕ) : ℂ) - ∑ i : Fin (m + 1), X i

theorem symDenom_def (m : ℕ) :
    symDenom m = C ((m + 1 : ℕ) : ℂ) - ∑ i : Fin (m + 1), X i := by rfl

@[simp]
theorem eval_symDenom (m : ℕ) (z : Fin (m + 1) → ℂ) :
    eval z (symDenom m) = ((m + 1 : ℕ) : ℂ) - ∑ i : Fin (m + 1), z i := by
  simp [symDenom_def]

/-- The $(m + 1)$-variable symmetric reflection polynomial
$\tilde{p}_d(z) = d \prod_{k=1}^d z_k - \sum_{j=1}^d \prod_{k \ne j} z_k$ with $d = m + 1$. -/
noncomputable def symNum (m : ℕ) : MvPolynomial (Fin (m + 1)) ℂ :=
  C ((m + 1 : ℕ) : ℂ) * (∏ k : Fin (m + 1), X k) -
    ∑ j : Fin (m + 1), ∏ k ∈ Finset.univ.erase j, X k

theorem symNum_def (m : ℕ) :
    symNum m = C ((m + 1 : ℕ) : ℂ) * (∏ k : Fin (m + 1), X k) -
      ∑ j : Fin (m + 1), ∏ k ∈ Finset.univ.erase j, X k := by rfl

@[simp]
theorem eval_symNum (m : ℕ) (z : Fin (m + 1) → ℂ) :
    eval z (symNum m) = ((m + 1 : ℕ) : ℂ) * (∏ k : Fin (m + 1), z k) -
      ∑ j : Fin (m + 1), ∏ k ∈ Finset.univ.erase j, z k := by
  simp [symNum_def]

/-- The $(m + 1)$-variable symmetric rational inner function $\phi_{m+1}$. -/
noncomputable def symRatInner (m : ℕ) (z : Fin (m + 1) → ℂ) : ℂ :=
  ratInner (symDenom m) 1 0 z

theorem symRatInner_def (m : ℕ) :
    symRatInner m = ratInner (symDenom m) 1 0 := by rfl

@[simp]
theorem symRatInner_apply (m : ℕ) (z : Fin (m + 1) → ℂ) :
    symRatInner m z = ratInner (symDenom m) 1 0 z := by rfl

/-- For `m = 1` ($d = 2$), `symDenom 1` coincides with `bidiscExampleDenom`. -/
theorem symDenom_one_eq_bidiscExampleDenom : symDenom 1 = bidiscExampleDenom := by
  rw [symDenom_def, bidiscExampleDenom_def, Fin.sum_univ_two]
  push_cast
  ring

/-- For `m = 1` ($d = 2$), `symRatInner 1` coincides with `ratInner bidiscExampleDenom 1 0`. -/
theorem symRatInner_one_eq_bidiscExample :
    symRatInner 1 = ratInner bidiscExampleDenom 1 0 := by
  rw [symRatInner_def, symDenom_one_eq_bidiscExampleDenom]

/-- Every variable has degree `1` in `symDenom m`. -/
theorem degreeOf_symDenom (m : ℕ) (i : Fin (m + 1)) : (symDenom m).degreeOf i = 1 := by
  have hle : (symDenom m).degreeOf i ≤ 1 := by
    rw [symDenom_def]
    refine (degreeOf_sub_le i _ _).trans (max_le ?_ ?_)
    · rw [degreeOf_C]; exact zero_le_one
    · refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun j _ ↦ ?_)
      rw [degreeOf_X]; split_ifs <;> omega
  have hge : 1 ≤ (symDenom m).degreeOf i := by
    have hcoeff : (symDenom m).coeff (Finsupp.single i 1) = -1 := by
      rw [symDenom_def, coeff_sub, coeff_C, coeff_sum]
      have h0s : (0 : Fin (m + 1) →₀ ℕ) ≠ Finsupp.single i 1 := by
        intro h; have := congrArg (fun f : Fin (m + 1) →₀ ℕ ↦ f i) h; simp at this
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0s, zero_sub, Finset.sum_eq_single i]
      · simp [coeff_X]
      · intro j _ hji
        rw [coeff_X]
        refine ite_eq_right_iff.mpr fun h ↦ absurd ?_ hji
        have hval := congrArg (fun f : Fin (m + 1) →₀ ℕ ↦ f j) h
        simp only [Finsupp.single_eq_same, Finsupp.single_apply] at hval
        by_contra hne
        rw [ite_eq_right_iff.mpr fun h' ↦ absurd h'.symm hne] at hval
        norm_num at hval
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    calc (1 : ℕ) = (Finsupp.single i 1) i := by simp
      _ ≤ (symDenom m).degreeOf i :=
        monomial_le_degreeOf i (mem_support_iff.mpr (by rw [hcoeff]; norm_num))
  exact le_antisymm hle hge

private lemma star_mul_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
    Complex.ofReal_one]

/-- The reflection of `symDenom m` equals `symNum m`. -/
theorem reflection_symDenom (m : ℕ) : (symDenom m).reflection = symNum m := by
  refine eq_of_eval_eq_on_polytorus fun ζ hζ ↦ ?_
  rw [eval_reflection_polytorus _ hζ, eval_symDenom, eval_symNum]
  simp_rw [degreeOf_symDenom, pow_one]
  rw [star_sub, star_natCast, star_sum, mul_sub, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_conj : ζ j * star (ζ j) = 1 :=
      star_mul_eq_one_of_norm_eq_one (mem_polytorus_iff.mp hζ j)
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ ζ k) (Finset.mem_univ j)]
    calc (ζ j * ∏ k ∈ Finset.univ.erase j, ζ k) * star (ζ j)
        = (ζ j * star (ζ j)) * ∏ k ∈ Finset.univ.erase j, ζ k := by ring
      _ = ∏ k ∈ Finset.univ.erase j, ζ k := by rw [hj_conj, one_mul]

/-- Explicit rational formula for `symRatInner m`. -/
theorem symRatInner_eq (m : ℕ) (z : Fin (m + 1) → ℂ) :
    symRatInner m z =
      (((m + 1 : ℕ) : ℂ) * (∏ k : Fin (m + 1), z k) -
        ∑ j : Fin (m + 1), ∏ k ∈ Finset.univ.erase j, z k) /
      (((m + 1 : ℕ) : ℂ) - ∑ k : Fin (m + 1), z k) := by
  rw [symRatInner_apply, ratInner_apply, reflection_symDenom, eval_symNum, eval_symDenom]
  simp

/-- For `m = 1` ($d = 2$), `symRatInner 1` agrees everywhere with `bidiscExampleFun`. -/
theorem symRatInner_one_eq_bidiscExampleFun : symRatInner 1 = bidiscExampleFun := by
  ext z
  rw [symRatInner_eq, bidiscExampleFun_apply, Fin.prod_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  rw [he0, he1]
  simp
  ring

private lemma irreducible_C_mul_X_add_C_of_isRelPrime {R : Type*} [CommRing R] [IsDomain R]
    {a b : R} (ha : a ≠ 0) (hab : IsRelPrime a b) :
    Irreducible (Polynomial.C a * Polynomial.X + Polynomial.C b) := by
  have h1_deg : (Polynomial.C a * Polynomial.X).natDegree = 1 :=
    Polynomial.natDegree_C_mul_X a ha
  have hdeg_f : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact h1_deg
    · rw [h1_deg, Polynomial.natDegree_C]; exact zero_lt_one
  have hne_f : Polynomial.C a * Polynomial.X + Polynomial.C b ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.natDegree_zero] at hdeg_f; exact one_ne_zero hdeg_f.symm
  refine ⟨fun hu ↦ ?_, fun {u v} huv ↦ ?_⟩
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [hdeg_f] at h0; exact one_ne_zero h0
  · have hu0 : u ≠ 0 := fun h0 ↦ hne_f (by rw [huv, h0, zero_mul])
    have hv0 : v ≠ 0 := fun h0 ↦ hne_f (by rw [huv, h0, mul_zero])
    have hdeg_sum : u.natDegree + v.natDegree = 1 := by
      rw [← Polynomial.natDegree_mul hu0 hv0, ← huv, hdeg_f]
    rcases (by omega : u.natDegree = 0 ∨ v.natDegree = 0) with hu_deg | hv_deg
    · left
      have huC : u = Polynomial.C (u.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hu_deg
      rw [huC] at huv ⊢
      have hdvd_a : u.coeff 0 ∣ a := ⟨v.coeff 1, by
        have h := congrArg (fun p : Polynomial R ↦ p.coeff 1) huv
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
          mul_one, Polynomial.coeff_C, one_ne_zero, ↓reduceIte, add_zero] at h
        exact h⟩
      have hdvd_b : u.coeff 0 ∣ b := ⟨v.coeff 0, by
        have h := congrArg (fun p : Polynomial R ↦ p.coeff 0) huv
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero,
          mul_zero, Polynomial.coeff_C, ↓reduceIte, zero_add] at h
        exact h⟩
      exact IsUnit.map Polynomial.C (hab hdvd_a hdvd_b)
    · right
      have hvC : v = Polynomial.C (v.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hv_deg
      rw [hvC] at huv ⊢
      have hdvd_a : v.coeff 0 ∣ a := ⟨u.coeff 1, by
        have h := congrArg (fun p : Polynomial R ↦ p.coeff 1) huv
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
          mul_one, Polynomial.coeff_C, one_ne_zero, ↓reduceIte, add_zero,
          Polynomial.coeff_mul_C] at h
        rw [mul_comm] at h
        exact h⟩
      have hdvd_b : v.coeff 0 ∣ b := ⟨u.coeff 0, by
        have h := congrArg (fun p : Polynomial R ↦ p.coeff 0) huv
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero,
          mul_zero, Polynomial.coeff_C, ↓reduceIte, zero_add, Polynomial.coeff_mul_C] at h
        rw [mul_comm] at h
        exact h⟩
      exact IsUnit.map Polynomial.C (hab hdvd_a hdvd_b)

private lemma irreducible_rename_add_X_mul_rename {m : ℕ} {a b : MvPolynomial (Fin m) ℂ}
    (ha : a ≠ 0) (hab : IsRelPrime a b) :
    Irreducible (rename Fin.castSucc b + X (Fin.last m) * rename Fin.castSucc a) := by
  refine (MulEquiv.irreducible_iff (f := (finSuccEquiv' ℂ (Fin.last m)).toMulEquiv)).mp ?_
  change Irreducible (finSuccEquiv' ℂ (Fin.last m)
    (rename Fin.castSucc b + X (Fin.last m) * rename Fin.castSucc a))
  have hmap : finSuccEquiv' ℂ (Fin.last m)
      (rename Fin.castSucc b + X (Fin.last m) * rename Fin.castSucc a) =
      Polynomial.C a * Polynomial.X + Polynomial.C b := by
    rw [map_add, map_mul, finSuccEquiv'_X_self, ← Fin.succAbove_last,
      finSuccEquiv'_rename_succAbove, finSuccEquiv'_rename_succAbove]
    ring
  rw [hmap]
  exact irreducible_C_mul_X_add_C_of_isRelPrime ha hab

/-- `symDenom m` is irreducible for every `m : ℕ`. -/
theorem irreducible_symDenom (m : ℕ) : Irreducible (symDenom m) := by
  have heq : symDenom m =
      rename Fin.castSucc (C ((m + 1 : ℕ) : ℂ) - ∑ i : Fin m, X i) +
        X (Fin.last m) * rename Fin.castSucc (-1 : MvPolynomial (Fin m) ℂ) := by
    rw [symDenom_def, Fin.sum_univ_castSucc, map_sub, rename_C, map_sum, map_neg, map_one]
    simp only [rename_X]
    ring
  rw [heq]
  exact irreducible_rename_add_X_mul_rename (by norm_num) isUnit_neg_one.isRelPrime_left

/-- `symDenom m` is stable (zero-free) on `unitPolydisc (m + 1)` for every `m : ℕ`. -/
theorem isStableOnPolydisc_symDenom (m : ℕ) : (symDenom m).IsStableOnPolydisc := by
  intro z hz h0
  rw [eval_symDenom] at h0
  have hsum_eq : ∑ i : Fin (m + 1), z i = ((m + 1 : ℕ) : ℂ) := (sub_eq_zero.mp h0).symm
  have hlt : ‖∑ i : Fin (m + 1), z i‖ < (m + 1 : ℝ) := by
    calc ‖∑ i : Fin (m + 1), z i‖ ≤ ∑ i : Fin (m + 1), ‖z i‖ := norm_sum_le _ _
      _ < ∑ _i : Fin (m + 1), (1 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ mem_unitPolydisc_iff.mp hz i
      _ = (m + 1 : ℝ) := by simp
  rw [hsum_eq, Complex.norm_natCast] at hlt
  push_cast at hlt
  exact lt_irrefl _ hlt

/-- For `1 ≤ m` ($d \ge 2$), `symDenom m` is atoral. -/
theorem isAtoral_symDenom {m : ℕ} (hm : 1 ≤ m) : (symDenom m).IsAtoral := by
  refine isAtoral_of_irreducible_not_dvd (irreducible_symDenom m) fun hdvd ↦ ?_
  rw [reflection_symDenom] at hdvd
  obtain ⟨q, hq⟩ := hdvd
  let k₀ : Fin (m + 1) := ⟨0, by omega⟩
  have hk₀_ne : k₀ ≠ Fin.last m := by
    intro h; have := congrArg Fin.val h; simp [k₀] at this; omega
  let z : Fin (m + 1) → ℂ := fun k ↦
    if k = Fin.last m then 0 else if k = k₀ then 2 else 1
  have hz_denom : eval z (symDenom m) = 0 := by
    rw [eval_symDenom]
    have hsum : ∑ k : Fin (m + 1), z k = ((m + 1 : ℕ) : ℂ) := by
      rw [Fin.sum_univ_castSucc]
      have hlast : z (Fin.last m) = 0 := by simp [z]
      rw [hlast, add_zero]
      let i₀ : Fin m := ⟨0, by omega⟩
      have hcast : ∑ i : Fin m, z i.castSucc =
          2 + ∑ _i ∈ Finset.univ.erase i₀, (1 : ℂ) := by
        rw [← Finset.add_sum_erase Finset.univ (fun i : Fin m ↦ z i.castSucc) (Finset.mem_univ i₀)]
        congr 1
        · have hi₀_eq : i₀.castSucc = k₀ := Fin.ext rfl
          simp [z, hi₀_eq, hk₀_ne]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hne_last : i.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last i).ne
          have hne_k₀ : i.castSucc ≠ k₀ := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext (by
            simpa [i₀, k₀] using congrArg Fin.val h))
          simp [z, hne_last, hne_k₀]
      rw [hcast, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin,
        nsmul_eq_mul, mul_one]
      have hm_sub : ((m - 1 : ℕ) : ℂ) = (m : ℂ) - 1 := by
        rw [Nat.cast_sub hm, Nat.cast_one]
      rw [hm_sub]
      push_cast
      ring
    rw [hsum, sub_self]
  have hz_num : eval z (symNum m) = -2 := by
    rw [eval_symNum]
    have hprod_all : ∏ k : Fin (m + 1), z k = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (Fin.last m)) (by simp [z])
    have hsum_er : ∑ j : Fin (m + 1), ∏ k ∈ Finset.univ.erase j, z k = 2 := by
      rw [Finset.sum_eq_single (Fin.last m)]
      · rw [← Finset.mul_prod_erase (Finset.univ.erase (Fin.last m)) z
            (Finset.mem_erase.mpr ⟨hk₀_ne, Finset.mem_univ k₀⟩)]
        have hk₀_val : z k₀ = 2 := by simp [z, hk₀_ne]
        have hrest : ∏ k ∈ (Finset.univ.erase (Fin.last m)).erase k₀, z k = 1 :=
          Finset.prod_eq_one fun k hk ↦ by
            have hk1 := Finset.mem_erase.mp hk
            have hk2 := Finset.mem_erase.mp hk1.2
            simp [z, hk1.1, hk2.1]
        rw [hk₀_val, hrest, mul_one]
      · intro j _ hj
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ _⟩) (by simp [z])
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hprod_all, mul_zero, hsum_er, zero_sub]
  have hev := congrArg (eval z) hq
  rw [map_mul, hz_denom, zero_mul, hz_num] at hev
  norm_num at hev

/-- On `polytorus (Fin (m + 1))`, `symDenom m` vanishes if and only if every coordinate
equals `1`. -/
theorem eval_symDenom_eq_zero_iff_of_mem_polytorus {m : ℕ} {ζ : Fin (m + 1) → ℂ}
    (hζ : ζ ∈ polytorus (Fin (m + 1))) :
    eval ζ (symDenom m) = 0 ↔ ζ = fun _ ↦ 1 := by
  constructor
  · intro h0
    rw [eval_symDenom] at h0
    have hsum : ∑ k : Fin (m + 1), ζ k = ((m + 1 : ℕ) : ℂ) := (sub_eq_zero.mp h0).symm
    have hre_sum : ∑ k : Fin (m + 1), (ζ k).re = (m + 1 : ℝ) := by
      have h := congrArg Complex.re hsum
      simpa using h
    have hre_le : ∀ k : Fin (m + 1), (ζ k).re ≤ 1 := fun k ↦
      (Complex.re_le_norm (ζ k)).trans_eq (mem_polytorus_iff.mp hζ k)
    have hdiff_sum : ∑ k : Fin (m + 1), (1 - (ζ k).re) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
        hre_sum]
      push_cast
      ring
    have hre_eq : ∀ k : Fin (m + 1), (ζ k).re = 1 := fun k ↦ by
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hre_le j)).mp
        hdiff_sum k (Finset.mem_univ k)
      linarith
    ext k
    have hnorm_sq : (ζ k).re ^ 2 + (ζ k).im ^ 2 = 1 := by
      have hns := Complex.normSq_eq_norm_sq (ζ k)
      rw [mem_polytorus_iff.mp hζ k, one_pow, Complex.normSq_apply, ← sq, ← sq] at hns
      exact hns
    have him : (ζ k).im = 0 := by
      rw [hre_eq k, one_pow] at hnorm_sq
      nlinarith
    exact Complex.ext (hre_eq k) him
  · rintro rfl
    simp [eval_symDenom]

/-- For `1 ≤ m`, the boundary singularity set of `symRatInner m` is the singleton
`{(1, ..., 1)}`. -/
theorem polydiscSingularitySet_symRatInner {m : ℕ} (hm : 1 ≤ m) :
    polydiscSingularitySet (symRatInner m) = {(fun _ : Fin (m + 1) ↦ (1 : ℂ))} := by
  rw [symRatInner_def, polydiscSingularitySet_ratInner_eq (isStableOnPolydisc_symDenom m)
    (isAtoral_symDenom hm) norm_one 0 fun _ _ ↦ rfl]
  ext ζ
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun ⟨hζ, h0⟩ ↦ (eval_symDenom_eq_zero_iff_of_mem_polytorus hζ).mp h0,
    fun h ↦ h ▸ ⟨mem_polytorus_iff.mpr fun _ ↦ norm_one, by simp⟩⟩

/-- For `1 ≤ m` ($d \ge 2$), `symDenom m` satisfies `IsFiniteSingularityPoly`. -/
theorem isFiniteSingularityPoly_symDenom {m : ℕ} (hm : 1 ≤ m) :
    IsFiniteSingularityPoly (symDenom m) := by
  have hsing : polydiscSingularitySet (ratInner (symDenom m) 1 0) =
      {(fun _ : Fin (m + 1) ↦ (1 : ℂ))} :=
    polydiscSingularitySet_symRatInner hm
  refine ⟨irreducible_symDenom m, isStableOnPolydisc_symDenom m, isAtoral_symDenom hm,
    degreeOf_symDenom m (Fin.last m), ?_, ?_⟩
  · rw [hsing]; exact Set.singleton_nonempty _
  · rw [hsing]; exact Set.finite_singleton _

end SymFamily

/-! ### Section 2: Slice matrix, Chebyshev powers, coprimality, and full polydegree -/

section SliceMatrixPowers

/-- Exact formula for `slicePoly₁ (symDenom m)`. -/
theorem slicePoly₁_symDenom (m : ℕ) :
    slicePoly₁ (symDenom m) = C ((m + 1 : ℕ) : ℂ) - ∑ i : Fin m, X i := by
  refine eq_of_eval_eq_on_polytorus fun ζ' _ ↦ ?_
  rw [eval_slicePoly₁, eval_symDenom, Fin.sum_univ_castSucc]
  simp

/-- Exact formula for `slicePoly₂ (symDenom m)`. -/
theorem slicePoly₂_symDenom (m : ℕ) : slicePoly₂ (symDenom m) = -1 := by
  refine eq_of_eval_eq_on_polytorus fun ζ' _ ↦ ?_
  have h1 := eval_snoc_eq_of_degreeOf_last_le_one (degreeOf_symDenom m (Fin.last m)).le ζ' 1
  have h0 := eval_snoc_eq_of_degreeOf_last_le_one (degreeOf_symDenom m (Fin.last m)).le ζ' 0
  rw [eval_symDenom, Fin.sum_univ_castSucc] at h1 h0
  simp only [Fin.snoc_castSucc, Fin.snoc_last, one_mul, zero_mul, add_zero] at h1 h0
  simp only [map_neg, map_one]
  linear_combination h1.symm - h0.symm

/-- Exact formula for `sliceRefl₁ (symDenom m)`. -/
theorem sliceRefl₁_symDenom (m : ℕ) :
    sliceRefl₁ (symDenom m) =
      C ((m + 1 : ℕ) : ℂ) * (∏ i : Fin m, X i) -
        ∑ j : Fin m, ∏ k ∈ Finset.univ.erase j, X k := by
  refine eq_of_eval_eq_on_polytorus fun ζ' hζ ↦ ?_
  rw [eval_sliceRefl₁_polytorus _ hζ, slicePoly₁_symDenom]
  simp only [degreeOf_symDenom, pow_one, map_sub, map_mul, eval_C, map_sum, map_prod, eval_X]
  rw [star_sub, star_natCast, star_sum, mul_sub, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_conj : ζ' j * star (ζ' j) = 1 :=
      star_mul_eq_one_of_norm_eq_one (mem_polytorus_iff.mp hζ j)
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ ζ' k) (Finset.mem_univ j)]
    calc (ζ' j * ∏ k ∈ Finset.univ.erase j, ζ' k) * star (ζ' j)
        = (ζ' j * star (ζ' j)) * ∏ k ∈ Finset.univ.erase j, ζ' k := by ring
      _ = ∏ k ∈ Finset.univ.erase j, ζ' k := by rw [hj_conj, one_mul]

/-- Exact formula for `sliceRefl₂ (symDenom m)`. -/
theorem sliceRefl₂_symDenom (m : ℕ) :
    sliceRefl₂ (symDenom m) = -(∏ i : Fin m, X i) := by
  refine eq_of_eval_eq_on_polytorus fun ζ' hζ ↦ ?_
  rw [eval_sliceRefl₂_polytorus _ hζ, slicePoly₂_symDenom]
  simp [degreeOf_symDenom]

/-- At `vec1' = (1, ..., 1)`, the slice matrix `sliceMatrix (symDenom m) 1 vec1'` is the
rank-one symmetric matrix `[[1, -1], [-1, 1]]`. -/
theorem sliceMatrix_symDenom_one (m : ℕ) :
    sliceMatrix (symDenom m) 1 (fun _ : Fin m ↦ (1 : ℂ)) =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => (1 : ℂ)
        | 0, 1 => -1
        | 1, 0 => -1
        | 1, 1 => 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sliceMatrix_apply, slicePoly₁_symDenom, slicePoly₂_symDenom,
      sliceRefl₁_symDenom, sliceRefl₂_symDenom]

/-- For every `N ≥ 1`, `(sliceMatrix (symDenom m) 1 vec1') ^ N = 2 ^ (N - 1) • M(vec1')`. -/
theorem sliceMatrix_symDenom_one_pow (m : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (sliceMatrix (symDenom m) 1 (fun _ : Fin m ↦ (1 : ℂ))) ^ N =
      ((2 : ℂ) ^ (N - 1)) • sliceMatrix (symDenom m) 1 (fun _ : Fin m ↦ (1 : ℂ)) := by
  let M := sliceMatrix (symDenom m) 1 (fun _ : Fin m ↦ (1 : ℂ))
  have hsq : M * M = (2 : ℂ) • M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, sliceMatrix_symDenom_one, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  clear hN
  change M ^ (k + 1) = ((2 : ℂ) ^ (k + 1 - 1)) • M
  simp only [Nat.add_sub_cancel]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Matrix.smul_mul, hsq, smul_smul, pow_succ]

/-- Evaluating the entries of `(sliceMatrixPoly (symDenom m) 1) ^ N` at `(1, ..., 1)` yields the
entries of `(sliceMatrix (symDenom m) 1 (fun _ ↦ 1)) ^ N`. -/
theorem eval_one_sliceMatrixPoly_symDenom_pow (m N : ℕ) (i j : Fin 2) :
    eval (fun _ : Fin m ↦ (1 : ℂ)) (((sliceMatrixPoly (symDenom m) 1) ^ N) i j) =
      ((sliceMatrix (symDenom m) 1 (fun _ : Fin m ↦ (1 : ℂ))) ^ N) i j := by
  have hmap : ((sliceMatrixPoly (symDenom m) 1) ^ N).map
      (eval (fun _ : Fin m ↦ (1 : ℂ))) =
      (sliceMatrix (symDenom m) 1 (fun _ : Fin m ↦ (1 : ℂ))) ^ N := by
    change RingHom.mapMatrix (eval (fun _ : Fin m ↦ (1 : ℂ)))
        ((sliceMatrixPoly (symDenom m) 1) ^ N) =
      (RingHom.mapMatrix (eval (fun _ : Fin m ↦ (1 : ℂ))) (sliceMatrixPoly (symDenom m) 1)) ^ N
    exact map_pow _ _ N
  exact congrFun (congrFun hmap i) j

/-- Every entry of `(sliceMatrix (symDenom m) 1 (fun _ ↦ 1)) ^ N` is nonzero for `N ≥ 1`. -/
theorem sliceMatrix_symDenom_one_pow_apply_ne_zero (m : ℕ) {N : ℕ} (hN : 1 ≤ N) (i j : Fin 2) :
    ((sliceMatrix (symDenom m) 1 (fun _ : Fin m ↦ (1 : ℂ))) ^ N) i j ≠ 0 := by
  rw [sliceMatrix_symDenom_one_pow m hN, Matrix.smul_apply, smul_eq_mul, sliceMatrix_symDenom_one]
  have h2 : (2 : ℂ) ^ (N - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  fin_cases i <;> fin_cases j <;> simp [h2]

/-- Every entry of `(sliceMatrixPoly (symDenom m) 1) ^ N` is a nonzero polynomial for `N ≥ 1`. -/
theorem sliceMatrixPoly_symDenom_pow_apply_ne_zero (m : ℕ) {N : ℕ} (hN : 1 ≤ N) (i j : Fin 2) :
    ((sliceMatrixPoly (symDenom m) 1) ^ N) i j ≠ 0 := by
  intro h0
  have hev := eval_one_sliceMatrixPoly_symDenom_pow m N i j
  rw [h0, map_zero] at hev
  exact sliceMatrix_symDenom_one_pow_apply_ne_zero m hN i j hev.symm

/-- Chebyshev-type linear recurrence `U_0 = 0`, `U_1 = 1`, `U_{k+2} = t * U_{k+1} - D * U_k` over
any commutative ring. -/
def chebU {R : Type*} [CommRing R] (t D : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | k + 2 => t * chebU t D (k + 1) - D * chebU t D k

@[simp]
theorem chebU_zero {R : Type*} [CommRing R] (t D : R) : chebU t D 0 = 0 := by rfl

@[simp]
theorem chebU_one {R : Type*} [CommRing R] (t D : R) : chebU t D 1 = 1 := by rfl

@[simp]
theorem chebU_add_two {R : Type*} [CommRing R] (t D : R) (k : ℕ) :
    chebU t D (k + 2) = t * chebU t D (k + 1) - D * chebU t D k := by rfl

/-- $2 \times 2$ Cayley--Hamilton identity over any commutative ring. -/
theorem matrix_sq_eq_trace_sub_det {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M ^ 2 = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Matrix.trace_fin_two, Matrix.det_fin_two, Fin.sum_univ_two] <;>
    ring

/-- Chebyshev formula for powers of a $2 \times 2$ matrix over any commutative ring. -/
theorem matrix_pow_succ_eq_chebU {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) (N : ℕ) :
    M ^ (N + 1) =
      chebU M.trace M.det (N + 1) • M - (M.det * chebU M.trace M.det N) • (1 : Matrix _ _ R) := by
  induction N with
  | zero => simp
  | succ N ih =>
    calc M ^ (N + 2) = M ^ (N + 1) * M := pow_succ M (N + 1)
      _ = (chebU M.trace M.det (N + 1) • M -
            (M.det * chebU M.trace M.det N) • (1 : Matrix _ _ R)) * M := by rw [ih]
      _ = chebU M.trace M.det (N + 1) • (M ^ 2) -
            (M.det * chebU M.trace M.det N) • M := by
          rw [sub_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, sq]
      _ = chebU M.trace M.det (N + 1) • (M.trace • M - M.det • (1 : Matrix _ _ R)) -
            (M.det * chebU M.trace M.det N) • M := by
          rw [matrix_sq_eq_trace_sub_det]
      _ = chebU M.trace M.det (N + 2) • M -
            (M.det * chebU M.trace M.det (N + 1)) • (1 : Matrix _ _ R) := by
          ext i j; simp [chebU_add_two]; ring

/-- Divisibility congruence `D ∣ chebU t D (N + 1) - t ^ N`. -/
theorem dvd_chebU_succ_sub_pow {R : Type*} [CommRing R] (t D : R) (N : ℕ) :
    D ∣ chebU t D (N + 1) - t ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨t * c - chebU t D N, ?_⟩
    rw [chebU_add_two, pow_succ']
    linear_combination t * hc

/-- Casorati determinant identity `U_{N+1}^2 - t U_{N+1} U_N + D U_N^2 = D^N`. -/
theorem chebU_casorati {R : Type*} [CommRing R] (t D : R) (N : ℕ) :
    chebU t D (N + 1) ^ 2 - t * chebU t D (N + 1) * chebU t D N + D * chebU t D N ^ 2 =
      D ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [chebU_add_two, pow_succ']
    linear_combination D * ih

private lemma totalDegree_pos_of_ne_zero_of_not_isUnit {k : ℕ} {h : MvPolynomial (Fin k) ℂ}
    (h0 : h ≠ 0) (hnu : ¬ IsUnit h) : 1 ≤ h.totalDegree := by
  by_contra hlt
  have htd : h.totalDegree = 0 := by omega
  have hC : h = C (h.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp htd
  have hc0 : h.coeff 0 ≠ 0 := fun hc ↦ h0 (by rw [hC, hc, map_zero])
  exact hnu (by rw [hC]; exact IsUnit.map C (isUnit_iff_ne_zero.mpr hc0))

/-- **Rotated Diagonal Lemma**: if `B : MvPolynomial (Fin k) ℂ` has degree at most `1` in each
variable and no zeros on the closed unit polydisc `closedBall 0 1`, then `B` and
`B.reflectWith (fun _ ↦ 1)` are relatively prime. -/
theorem isRelPrime_reflectWith_of_ne_zero_closedBall {k : ℕ} {B : MvPolynomial (Fin k) ℂ}
    (hdeg : ∀ j : Fin k, B.degreeOf j ≤ 1)
    (hB : ∀ z ∈ closedBall (0 : Fin k → ℂ) 1, eval z B ≠ 0) :
    IsRelPrime B (B.reflectWith (fun _ ↦ 1)) := by
  intro h hB_dvd hA_dvd
  by_contra hnu
  have hB0 : B ≠ 0 := fun h0 ↦
    hB 0 (mem_closedBall_self zero_le_one) (by rw [h0, map_zero])
  have hh0 : h ≠ 0 := fun h0 ↦ hB0 (by obtain ⟨q, hq⟩ := hB_dvd; rw [hq, h0, zero_mul])
  have hr_pos : 1 ≤ h.totalDegree := totalDegree_pos_of_ne_zero_of_not_isUnit hh0 hnu
  let r : ℕ := h.totalDegree
  let P_r : MvPolynomial (Fin k) ℂ :=
    ∑ s ∈ h.support.filter (fun s : Fin k →₀ ℕ ↦ (s.sum fun _ e ↦ e) = r),
      monomial s (h.coeff s)
  have hPr_ne : P_r ≠ 0 := by
    have hsup_ne : h.support.Nonempty := support_nonempty.mpr hh0
    obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := Finset.exists_mem_eq_sup h.support hsup_ne
      (fun s : Fin k →₀ ℕ ↦ s.sum fun _ e ↦ e)
    have hcoeff_Pr : P_r.coeff s₀ = h.coeff s₀ := by
      dsimp [P_r]
      rw [coeff_sum, Finset.sum_eq_single s₀]
      · simp [coeff_monomial]
      · intro s _ hs; simp [coeff_monomial, hs]
      · intro hnot
        exact (hnot (Finset.mem_filter.mpr ⟨hs₀_mem, hs₀_eq.symm⟩)).elim
    intro h0
    have := congrArg (fun p : MvPolynomial (Fin k) ℂ ↦ p.coeff s₀) h0
    rw [hcoeff_Pr, AddMonoidAlgebra.coeff_zero] at this
    exact (mem_support_iff.mp hs₀_mem) this
  obtain ⟨θ, hθ⟩ := Complex.exists_polytorus_eval_ne_zero hPr_ne
  let ζ : Fin k → ℂ := polydiscChar θ
  have hζ_torus : ζ ∈ polytorus (Fin k) := polydiscChar_mem_polytorus θ
  have hζ_Pr : eval ζ P_r ≠ 0 := by simpa [ζ, polydiscChar_def] using hθ
  let φ : MvPolynomial (Fin k) ℂ →+* Polynomial ℂ :=
    eval₂Hom Polynomial.C (fun j ↦ Polynomial.C (ζ j) * Polynomial.X)
  let g : Polynomial ℂ := φ h
  have hφ_mon (s : Fin k →₀ ℕ) (a : ℂ) :
      φ (monomial s a) =
        Polynomial.C (a * ∏ j : Fin k, ζ j ^ s j) * Polynomial.X ^ (s.sum fun _ e ↦ e) := by
    rw [monomial_eq, map_mul, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _, map_prod]
    have hprod_eq : (∏ j : Fin k, φ (X j ^ s j)) =
        Polynomial.C (∏ j : Fin k, ζ j ^ s j) * Polynomial.X ^ (s.sum fun _ e ↦ e) := by
      rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
      have hterm (j : Fin k) : φ (X j ^ s j) =
          Polynomial.C (ζ j ^ s j) * Polynomial.X ^ s j := by
        rw [map_pow]; simp only [φ, eval₂Hom_X', mul_pow, map_pow]
      simp_rw [hterm, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
    rw [hprod_eq, show φ (C a) = Polynomial.C a from eval₂Hom_C _ _ _, ← mul_assoc, ← map_mul]
  have hg_coeff : g.coeff r = eval ζ P_r := by
    change (Polynomial.lcoeff ℂ r (φ h)) = eval ζ P_r
    conv_lhs => rw [h.as_sum, map_sum]
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply]
    dsimp [P_r]
    rw [map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hφ_mon, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h1 h2 h3
    · rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
    · exact absurd h1.symm h2
    · exact absurd h3.symm h1
    · rfl
  have hg_deg : 0 < g.degree := by
    have h1 : 1 ≤ g.natDegree := hr_pos.trans (Polynomial.le_natDegree_of_ne_zero (by
      rw [hg_coeff]; exact hζ_Pr))
    have hg0 : g ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at h1; omega
    rw [Polynomial.degree_eq_natDegree hg0]
    exact_mod_cast (by omega : 0 < g.natDegree)
  obtain ⟨w₀, hw₀⟩ := Complex.exists_root hg_deg
  have hφ_eval (w : ℂ) (q : MvPolynomial (Fin k) ℂ) :
      Polynomial.eval w (φ q) = eval (fun j ↦ w * ζ j) q := by
    have hcomp : (Polynomial.evalRingHom w).comp φ = eval (fun j ↦ w * ζ j) :=
      MvPolynomial.ringHom_ext (fun c ↦ by simp [φ]) fun j ↦ by
        simp only [RingHom.comp_apply, φ, eval₂Hom_X', Polynomial.coe_evalRingHom,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, eval_X]
        ring
    exact congrArg (fun f : MvPolynomial (Fin k) ℂ →+* ℂ ↦ f q) hcomp
  have hh_root : eval (fun j ↦ w₀ * ζ j) h = 0 := by
    rw [← hφ_eval w₀ h]; exact hw₀
  have hB_root : eval (fun j ↦ w₀ * ζ j) B = 0 := by
    obtain ⟨q, hq⟩ := hB_dvd
    rw [hq, map_mul, hh_root, zero_mul]
  have hA_root : eval (fun j ↦ w₀ * ζ j) (B.reflectWith (fun _ ↦ 1)) = 0 := by
    obtain ⟨q, hq⟩ := hA_dvd
    rw [hq, map_mul, hh_root, zero_mul]
  have hw₀_gt : 1 < ‖w₀‖ := by
    by_contra hle
    push Not at hle
    have hmem : (fun j ↦ w₀ * ζ j) ∈ closedBall (0 : Fin k → ℂ) 1 :=
      mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
        rw [norm_mul, mem_polytorus_iff.mp hζ_torus j, mul_one]; exact hle)
    exact hB _ hmem hB_root
  have hw₀_ne : w₀ ≠ 0 := norm_ne_zero_iff.mp (lt_trans zero_lt_one hw₀_gt).ne'
  have hwζ_ne : ∀ j : Fin k, w₀ * ζ j ≠ 0 := fun j ↦
    mul_ne_zero hw₀_ne (norm_ne_zero_iff.mp (by rw [mem_polytorus_iff.mp hζ_torus j]; norm_num))
  rw [eval_reflectWith hdeg hwζ_ne] at hA_root
  have hprod_ne : (∏ j : Fin k, (w₀ * ζ j) ^ (1 : ℕ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ by simpa using hwζ_ne j
  have hB_inv_root : eval (fun j ↦ (star (w₀ * ζ j))⁻¹) B = 0 :=
    star_eq_zero.mp ((mul_eq_zero.mp hA_root).resolve_left hprod_ne)
  have hinv_mem : (fun j ↦ (star (w₀ * ζ j))⁻¹) ∈ closedBall (0 : Fin k → ℂ) 1 :=
    mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
      rw [norm_inv, norm_star, norm_mul, mem_polytorus_iff.mp hζ_torus j, mul_one]
      exact inv_le_one_of_one_le₀ hw₀_gt.le)
  exact hB _ hinv_mem hB_inv_root

/-- The trace of `sliceMatrixPoly (symDenom m) 1` is irreducible for every `m ≥ 1`. -/
theorem irreducible_trace_sliceMatrixPoly_symDenom {m : ℕ} (hm : 1 ≤ m) :
    Irreducible (sliceMatrixPoly (symDenom m) 1).trace := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  cases k with
  | zero =>
    have htr : (sliceMatrixPoly (symDenom 1) 1).trace =
        rename Fin.castSucc (1 : MvPolynomial (Fin 0) ℂ) +
          X (Fin.last 0) * rename Fin.castSucc (1 : MvPolynomial (Fin 0) ℂ) := by
      have h0 : Fin.last 0 = (0 : Fin 1) := rfl
      rw [Matrix.trace_fin_two, sliceMatrixPoly_zero_zero, sliceMatrixPoly_one_one,
        sliceRefl₁_symDenom, slicePoly₁_symDenom, h0]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
        Finset.sum_singleton, Finset.erase_singleton, Finset.prod_empty, map_one, one_mul,
        Nat.cast_add, Nat.cast_one, map_add]
      ring
    rw [htr]
    exact irreducible_rename_add_X_mul_rename one_ne_zero isUnit_one.isRelPrime_left
  | succ k' =>
    let k : ℕ := k' + 1
    let B : MvPolynomial (Fin k) ℂ :=
      C ((k + 2 : ℕ) : ℂ) - ∑ j : Fin k, X j - ∏ j : Fin k, X j
    let A : MvPolynomial (Fin k) ℂ := B.reflectWith (fun _ ↦ 1)
    have hdeg_B : ∀ j : Fin k, B.degreeOf j ≤ 1 := fun j ↦ by
      dsimp [B]
      refine (degreeOf_sub_le j _ _).trans (max_le ((degreeOf_sub_le j _ _).trans
        (max_le (by rw [degreeOf_C]; exact zero_le_one)
          ((degreeOf_sum_le j _ _).trans (Finset.sup_le fun l _ ↦ by
            rw [degreeOf_X]; split_ifs <;> omega)))) ?_)
      refine (degreeOf_prod_le j _ _).trans ?_
      rw [Finset.sum_eq_single j]
      · rw [degreeOf_X]; simp
      · intro l _ hlj; rw [degreeOf_X]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hlj
      · intro h; exact (h (Finset.mem_univ j)).elim
    have hB_nz : ∀ z ∈ closedBall (0 : Fin k → ℂ) 1, eval z B ≠ 0 := by
      intro z hz h0
      have hz_le : ∀ j : Fin k, ‖z j‖ ≤ 1 := fun j ↦
        (norm_le_pi_norm z j).trans (mem_closedBall_zero_iff.mp hz)
      have hsum_eq : (∑ j : Fin k, z j) + ∏ j : Fin k, z j = ((k + 2 : ℕ) : ℂ) := by
        dsimp [B] at h0; simp only [map_sub, eval_C, map_sum, map_prod, eval_X] at h0
        linear_combination -h0
      have hprod_le : ∏ j : Fin k, ‖z j‖ ≤ 1 := by
        have hnn : ∏ j : Fin k, ‖z j‖₊ ≤ 1 :=
          Finset.prod_le_one fun j _ ↦ by exact_mod_cast hz_le j
        have hcast : (∏ j : Fin k, ‖z j‖) = ((∏ j : Fin k, ‖z j‖₊ : ℝ≥0) : ℝ) := by
          push_cast; rfl
        rw [hcast]
        exact_mod_cast hnn
      have hle : ‖(∑ j : Fin k, z j) + ∏ j : Fin k, z j‖ ≤ (k : ℝ) + 1 := by
        calc ‖(∑ j : Fin k, z j) + ∏ j : Fin k, z j‖
            ≤ ‖∑ j : Fin k, z j‖ + ‖∏ j : Fin k, z j‖ := norm_add_le _ _
          _ ≤ (∑ j : Fin k, ‖z j‖) + ∏ j : Fin k, ‖z j‖ := by
              rw [norm_prod]; exact add_le_add (norm_sum_le _ _) le_rfl
          _ ≤ (∑ _j : Fin k, (1 : ℝ)) + 1 :=
              add_le_add (Finset.sum_le_sum fun j _ ↦ hz_le j) hprod_le
          _ = (k : ℝ) + 1 := by simp
      rw [hsum_eq, Complex.norm_natCast] at hle
      push_cast at hle
      linarith
    have hAB_rp : IsRelPrime A B := (isRelPrime_reflectWith_of_ne_zero_closedBall hdeg_B hB_nz).symm
    have hA_ne : A ≠ 0 := by
      intro h0
      have hev := eval_reflectWith_polytorus hdeg_B (u := fun _ : Fin k ↦ (1 : ℂ))
        (mem_polytorus_iff.mpr fun _ ↦ norm_one)
      change eval (fun _ ↦ 1) A = _ at hev
      rw [h0, map_zero] at hev
      simp only [B, one_pow, Finset.prod_const_one, one_mul, map_sub, eval_C, map_sum, map_prod,
        eval_X, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, star_sub, star_natCast,
        star_one] at hev
      push_cast at hev
      have : (0 : ℂ) = 1 := by linear_combination hev
      norm_num at this
    have htr_eq : (sliceMatrixPoly (symDenom (k + 1)) 1).trace =
        rename Fin.castSucc B + X (Fin.last k) * rename Fin.castSucc A := by
      refine eq_of_eval_eq_on_polytorus fun ζ hζ ↦ ?_
      let ξ : Fin k → ℂ := Fin.init ζ
      let w : ℂ := ζ (Fin.last k)
      have hξ_torus : ξ ∈ polytorus (Fin k) :=
        mem_polytorus_iff.mpr fun i ↦ mem_polytorus_iff.mp hζ i.castSucc
      have hcomp : ζ ∘ Fin.castSucc = ξ := by ext i; rfl
      rw [Matrix.trace_fin_two, sliceMatrixPoly_zero_zero, sliceMatrixPoly_one_one, map_add,
        map_mul, eval_C, one_mul, map_add, map_mul, eval_rename, eval_rename, hcomp,
        eval_X, eval_sliceRefl₁_polytorus _ hζ, eval_reflectWith_polytorus hdeg_B hξ_torus]
      simp_rw [degreeOf_symDenom, pow_one, slicePoly₁_symDenom]
      have hprod_split : (∏ i : Fin (k + 1), ζ i) = (∏ i : Fin k, ξ i) * w := by
        rw [Fin.prod_univ_castSucc]; rfl
      have hsum_split : (∑ i : Fin (k + 1), ζ i) = (∑ i : Fin k, ξ i) + w := by
        rw [Fin.sum_univ_castSucc]; rfl
      have hw_conj : w * star w = 1 :=
        star_mul_eq_one_of_norm_eq_one (mem_polytorus_iff.mp hζ (Fin.last k))
      have hxi_conj : (∏ i : Fin k, ξ i) * (∏ i : Fin k, star (ξ i)) = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun i _ ↦
          star_mul_eq_one_of_norm_eq_one (mem_polytorus_iff.mp hξ_torus i)
      simp only [B, map_sub, eval_C, map_sum, map_prod, eval_X, hprod_split, hsum_split,
        star_sub, star_add, star_natCast, star_sum, star_prod]
      change ((∏ i : Fin k, ξ i) * w) *
            (((k + 2 : ℕ) : ℂ) - ((∑ i : Fin k, star (ξ i)) + star w)) +
          (((k + 2 : ℕ) : ℂ) - ((∑ i : Fin k, ξ i) + w)) =
        (((k + 2 : ℕ) : ℂ) - ∑ i : Fin k, ξ i - ∏ i : Fin k, ξ i) +
          w * ((∏ i : Fin k, ξ i) *
            (((k + 2 : ℕ) : ℂ) - ∑ i : Fin k, star (ξ i) - ∏ i : Fin k, star (ξ i)))
      linear_combination -(∏ i : Fin k, ξ i) * hw_conj + w * hxi_conj
    change Irreducible (sliceMatrixPoly (symDenom (k + 1)) 1).trace
    rw [htr_eq]
    exact irreducible_rename_add_X_mul_rename hA_ne hAB_rp

/-- For every `m ≥ 1`, the determinant and trace of `sliceMatrixPoly (symDenom m) 1` are
relatively prime. -/
theorem isRelPrime_det_trace_sliceMatrixPoly_symDenom {m : ℕ} (hm : 1 ≤ m) :
    IsRelPrime (sliceMatrixPoly (symDenom m) 1).det (sliceMatrixPoly (symDenom m) 1).trace := by
  have hirr := irreducible_trace_sliceMatrixPoly_symDenom hm
  have hndvd : ¬ (sliceMatrixPoly (symDenom m) 1).trace ∣ (sliceMatrixPoly (symDenom m) 1).det := by
    rintro ⟨q, hq⟩
    let i₀ : Fin m := ⟨0, hm⟩
    let z₀ : Fin m → ℂ := fun j ↦ if j = i₀ then -1 else 1
    have hz₀_torus : z₀ ∈ polytorus (Fin m) :=
      mem_polytorus_iff.mpr fun j ↦ by dsimp [z₀]; split_ifs <;> simp
    have hprod_z₀ : ∏ j : Fin m, z₀ j = -1 := by
      rw [← Finset.mul_prod_erase Finset.univ z₀ (Finset.mem_univ i₀)]
      have hi₀ : z₀ i₀ = -1 := by simp [z₀]
      have hrest : ∏ j ∈ Finset.univ.erase i₀, z₀ j = 1 :=
        Finset.prod_eq_one fun j hj ↦ by simp [z₀, (Finset.mem_erase.mp hj).1]
      rw [hi₀, hrest, mul_one]
    have hsum_z₀ : ∑ j : Fin m, z₀ j = (m : ℂ) - 2 := by
      rw [← Finset.add_sum_erase Finset.univ z₀ (Finset.mem_univ i₀)]
      have hi₀ : z₀ i₀ = -1 := by simp [z₀]
      have hrest : ∑ j ∈ Finset.univ.erase i₀, z₀ j = (m : ℂ) - 1 := by
        have h1 : ∑ j ∈ Finset.univ.erase i₀, z₀ j =
            ∑ _j ∈ Finset.univ.erase i₀, (1 : ℂ) :=
          Finset.sum_congr rfl fun j hj ↦ by simp [z₀, (Finset.mem_erase.mp hj).1]
        rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin,
          nsmul_eq_mul, mul_one, Nat.cast_sub hm, Nat.cast_one]
      rw [hi₀, hrest]; ring
    have hp1 : eval z₀ (slicePoly₁ (symDenom m)) = 3 := by
      rw [slicePoly₁_symDenom, map_sub, eval_C, map_sum]
      simp only [eval_X, hsum_z₀]; push_cast; ring
    have hp2 : eval z₀ (slicePoly₂ (symDenom m)) = -1 := by
      rw [slicePoly₂_symDenom]; simp
    have hr1 : eval z₀ (sliceRefl₁ (symDenom m)) = -3 := by
      rw [eval_sliceRefl₁_polytorus _ hz₀_torus]
      simp_rw [degreeOf_symDenom, pow_one, hprod_z₀, hp1]
      norm_num
    have hr2 : eval z₀ (sliceRefl₂ (symDenom m)) = 1 := by
      rw [sliceRefl₂_symDenom, map_neg, map_prod]
      simp [hprod_z₀]
    have htr0 : eval z₀ (sliceMatrixPoly (symDenom m) 1).trace = 0 := by
      rw [Matrix.trace_fin_two, sliceMatrixPoly_zero_zero, sliceMatrixPoly_one_one]
      simp [hr1, hp1]
    have hdet8 : eval z₀ (sliceMatrixPoly (symDenom m) 1).det = -8 := by
      rw [Matrix.det_fin_two, sliceMatrixPoly_zero_zero, sliceMatrixPoly_zero_one,
        sliceMatrixPoly_one_zero, sliceMatrixPoly_one_one]
      simp [hr1, hp1, hr2, hp2]
      norm_num
    have hev := congrArg (eval z₀) hq
    rw [map_mul, htr0, zero_mul, hdet8] at hev
    norm_num at hev
  intro d hdD hdt
  obtain ⟨e, he⟩ := hdt
  rcases hirr.isUnit_or_isUnit he with hu | hu
  · exact hu
  · exfalso
    obtain ⟨u, hu_eq⟩ := hu
    have ht_dvd_d : (sliceMatrixPoly (symDenom m) 1).trace ∣ d :=
      ⟨(u⁻¹ : _), by rw [he, ← hu_eq, mul_assoc, Units.mul_inv, mul_one]⟩
    exact hndvd (ht_dvd_d.trans hdD)

/-- The denominator polynomial of the $N$-th iterated slice matrix
`(sliceMatrixPoly (symDenom m) 1)^N`:
`rename Fin.castSucc ((M^N) 1 1) + X (Fin.last m) * rename Fin.castSucc ((M^N) 1 0)`. -/
noncomputable def symIterDenom (m N : ℕ) : MvPolynomial (Fin (m + 1)) ℂ :=
  rename Fin.castSucc (((sliceMatrixPoly (symDenom m) 1) ^ N) 1 1) +
    X (Fin.last m) * rename Fin.castSucc (((sliceMatrixPoly (symDenom m) 1) ^ N) 1 0)

theorem symIterDenom_def (m N : ℕ) :
    symIterDenom m N =
      rename Fin.castSucc (((sliceMatrixPoly (symDenom m) 1) ^ N) 1 1) +
        X (Fin.last m) * rename Fin.castSucc (((sliceMatrixPoly (symDenom m) 1) ^ N) 1 0) := by rfl

/-- The numerator polynomial of the $N$-th iterated slice matrix
`(sliceMatrixPoly (symDenom m) 1)^N`:
`rename Fin.castSucc ((M^N) 0 1) + X (Fin.last m) * rename Fin.castSucc ((M^N) 0 0)`. -/
noncomputable def symIterNum (m N : ℕ) : MvPolynomial (Fin (m + 1)) ℂ :=
  rename Fin.castSucc (((sliceMatrixPoly (symDenom m) 1) ^ N) 0 1) +
    X (Fin.last m) * rename Fin.castSucc (((sliceMatrixPoly (symDenom m) 1) ^ N) 0 0)

theorem symIterNum_def (m N : ℕ) :
    symIterNum m N =
      rename Fin.castSucc (((sliceMatrixPoly (symDenom m) 1) ^ N) 0 1) +
        X (Fin.last m) * rename Fin.castSucc (((sliceMatrixPoly (symDenom m) 1) ^ N) 0 0) := by rfl

/-- For every `m ≥ 1` and `N ≥ 1`, the bottom-row entries of `(sliceMatrixPoly (symDenom m) 1) ^ N`
are relatively prime. -/
theorem isRelPrime_sliceMatrixPoly_symDenom_pow_bottom {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    IsRelPrime (((sliceMatrixPoly (symDenom m) 1) ^ N) 1 0)
      (((sliceMatrixPoly (symDenom m) 1) ^ N) 1 1) := by
  let M := sliceMatrixPoly (symDenom m) 1
  let t := M.trace
  let D := M.det
  have hDt : IsRelPrime D t := isRelPrime_det_trace_sliceMatrixPoly_symDenom hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hpow := matrix_pow_succ_eq_chebU M k
  have h10 : (M ^ (k + 1)) 1 0 = -chebU t D (k + 1) := by
    have h := congrFun (congrFun hpow 1) 0
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne
      (by decide : (1 : Fin 2) ≠ 0), mul_zero, sub_zero, M, sliceMatrixPoly_one_zero,
      slicePoly₂_symDenom, mul_neg, mul_one] at h
    exact h
  have h11 : (M ^ (k + 1)) 1 1 =
      chebU t D (k + 1) * M 1 1 - D * chebU t D k := by
    have h := congrFun (congrFun hpow 1) 1
    simpa [M, t, D] using h
  change IsRelPrime ((M ^ (k + 1)) 1 0) ((M ^ (k + 1)) 1 1)
  rw [h10, h11]
  have hDU : IsRelPrime D (chebU t D (k + 1)) := by
    intro d hdD hdU
    have hd_sub : d ∣ chebU t D (k + 1) - t ^ k := hdD.trans (dvd_chebU_succ_sub_pow t D k)
    have hd_tk : d ∣ t ^ k := by
      have := dvd_sub hdU hd_sub
      rwa [sub_sub_cancel] at this
    exact (hDt.pow_right (n := k)) hdD hd_tk
  have hUU : IsRelPrime (chebU t D (k + 1)) (chebU t D k) := by
    intro d hd1 hd0
    have hd_Dk : d ∣ D ^ k := by
      rw [← chebU_casorati t D k]
      refine dvd_add (dvd_sub (dvd_pow hd1 (by norm_num)) ?_) ?_
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd1 t) _
      · exact dvd_mul_of_dvd_right (dvd_pow hd0 (by norm_num)) D
    exact (hDU.pow_left (m := k)) hd_Dk hd1
  have hU_mul : IsRelPrime (chebU t D (k + 1)) (D * chebU t D k) :=
    hDU.symm.mul_right hUU
  intro d hd1 hd2
  have hdU : d ∣ chebU t D (k + 1) := by simpa using dvd_neg.mp hd1
  have hdDU : d ∣ D * chebU t D k := by
    have h := dvd_sub (dvd_mul_of_dvd_left hdU (M 1 1)) hd2
    rwa [sub_sub_cancel] at h
  exact hU_mul hdU hdDU

/-- For every `m ≥ 1` and `N ≥ 1`, `symIterDenom m N` is irreducible. -/
theorem irreducible_symIterDenom {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    Irreducible (symIterDenom m N) := by
  rw [symIterDenom_def]
  exact irreducible_rename_add_X_mul_rename
    (sliceMatrixPoly_symDenom_pow_apply_ne_zero m hN 1 0)
    (isRelPrime_sliceMatrixPoly_symDenom_pow_bottom hm hN)

/-- For every `m ≥ 1` and `N ≥ 1`, `symIterNum m N` and `symIterDenom m N` are relatively prime. -/
theorem isRelPrime_symIterNum_symIterDenom {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    IsRelPrime (symIterNum m N) (symIterDenom m N) := by
  have hirr := irreducible_symIterDenom hm hN
  have hndvd : ¬ symIterDenom m N ∣ symIterNum m N := by
    intro hdvd
    let M := sliceMatrixPoly (symDenom m) 1
    let A := M ^ N
    have helim : rename Fin.castSucc (A 1 0) * symIterNum m N -
        rename Fin.castSucc (A 0 0) * symIterDenom m N =
        -rename Fin.castSucc A.det := by
      rw [symIterNum_def, symIterDenom_def, Matrix.det_fin_two, map_sub, map_mul, map_mul]
      ring
    have hdvd_det : symIterDenom m N ∣ rename Fin.castSucc A.det := by
      have h1 : symIterDenom m N ∣ -rename Fin.castSucc A.det := by
        rw [← helim]
        exact dvd_sub (dvd_mul_of_dvd_right hdvd _) (dvd_mul_left _ _)
      exact dvd_neg.mp h1
    obtain ⟨q, hq⟩ := hdvd_det
    have hmap := congrArg (finSuccEquiv' ℂ (Fin.last m)) hq
    rw [map_mul, ← Fin.succAbove_last, finSuccEquiv'_rename_succAbove] at hmap
    have hden_map : finSuccEquiv' ℂ (Fin.last m) (symIterDenom m N) =
        Polynomial.C (A 1 0) * Polynomial.X + Polynomial.C (A 1 1) := by
      rw [symIterDenom_def, map_add, map_mul, finSuccEquiv'_X_self, ← Fin.succAbove_last,
        finSuccEquiv'_rename_succAbove, finSuccEquiv'_rename_succAbove]
      ring
    rw [hden_map] at hmap
    have hA10_ne : A 1 0 ≠ 0 := sliceMatrixPoly_symDenom_pow_apply_ne_zero m hN 1 0
    have hdet_ne : A.det ≠ 0 := by
      have hdet_pow : A.det = M.det ^ N := Matrix.det_pow M N
      rw [hdet_pow]
      exact pow_ne_zero N (sliceDetPoly_ne_zero (isFiniteSingularityPoly_symDenom hm) one_ne_zero)
    have hC_ne : Polynomial.C A.det ≠ 0 := Polynomial.C_ne_zero.mpr hdet_ne
    have hq_ne : finSuccEquiv' ℂ (Fin.last m) q ≠ 0 := fun h0 ↦
      hC_ne (by rw [hmap, h0, mul_zero])
    have hlin_deg : (Polynomial.C (A 1 0) * Polynomial.X + Polynomial.C (A 1 1)).natDegree = 1 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_C_mul_X _ hA10_ne
      · rw [Polynomial.natDegree_C_mul_X _ hA10_ne, Polynomial.natDegree_C]; exact zero_lt_one
    have hlin_ne : Polynomial.C (A 1 0) * Polynomial.X + Polynomial.C (A 1 1) ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.natDegree_zero] at hlin_deg; exact one_ne_zero hlin_deg.symm
    have hdeg := congrArg Polynomial.natDegree hmap
    rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hlin_ne hq_ne, hlin_deg] at hdeg
    omega
  intro d hdN hdD
  obtain ⟨e, he⟩ := hdD
  rcases hirr.isUnit_or_isUnit he with hu | hu
  · exact hu
  · exfalso
    obtain ⟨u, hu_eq⟩ := hu
    have hD_dvd_d : symIterDenom m N ∣ d :=
      ⟨(u⁻¹ : _), by rw [he, ← hu_eq, mul_assoc, Units.mul_inv, mul_one]⟩
    exact hndvd (hD_dvd_d.trans hdN)

private lemma degreeOf_sliceMatrixPoly_symDenom_pow_le (m N : ℕ) (i : Fin m) (a b : Fin 2) :
    (((sliceMatrixPoly (symDenom m) 1) ^ N) a b).degreeOf i ≤ N := by
  induction N generalizing a b with
  | zero =>
    by_cases hab : a = b
    · subst hab; simp
    · simp [Matrix.one_apply_ne hab]
  | succ N ih =>
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
    have hstep (k : Fin 2) :
        (((sliceMatrixPoly (symDenom m) 1) ^ N) a k *
          sliceMatrixPoly (symDenom m) 1 k b).degreeOf i ≤ N + 1 := by
      refine (degreeOf_mul_le i _ _).trans (add_le_add (ih a k) ?_)
      have hdeg1 : (symDenom m).degreeOf i.castSucc = 1 := degreeOf_symDenom m i.castSucc
      fin_cases k <;> fin_cases b
      · simpa [hdeg1] using degreeOf_sliceRefl₁_le (symDenom m) i
      · simpa [hdeg1] using degreeOf_sliceRefl₂_le (symDenom m) i
      · simpa [hdeg1] using degreeOf_slicePoly₂_le (symDenom m) i
      · simpa [hdeg1] using degreeOf_slicePoly₁_le (symDenom m) i
    exact (degreeOf_add_le i _ _).trans (max_le (hstep 0) (hstep 1))

private lemma degreeOf_rename_castSucc_le {m : ℕ} (p : MvPolynomial (Fin m) ℂ) (i : Fin m) :
    (rename Fin.castSucc p).degreeOf i.castSucc ≤ p.degreeOf i := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (degreeOf_sum_le i.castSucc _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [rename_monomial]
  by_cases hcs : p.coeff s = 0
  · rw [hcs, map_zero, degreeOf_zero]; exact Nat.zero_le _
  · rw [degreeOf_monomial_eq _ _ hcs, Finsupp.mapDomain_apply,
      Finsupp.sum_fintype _ _ fun _ ↦ by simp, Finset.sum_eq_single i]
    · simp [monomial_le_degreeOf i hs]
    · intro j _ hji
      rw [Finsupp.single_apply]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.castSucc_inj.mp h) hji
    · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma degreeOf_rename_castSucc_last {m : ℕ} (p : MvPolynomial (Fin m) ℂ) :
    (rename Fin.castSucc p).degreeOf (Fin.last m) = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  conv_lhs => rw [p.as_sum, map_sum]
  refine (degreeOf_sum_le (Fin.last m) _ _).trans (Finset.sup_le fun s _ ↦ ?_)
  rw [rename_monomial]
  by_cases hc : p.coeff s = 0
  · rw [hc, map_zero, degreeOf_zero]
  · rw [degreeOf_monomial_eq _ _ hc, Finsupp.mapDomain_of_notMem_range]
    rintro ⟨j, hj⟩; exact (Fin.castSucc_lt_last j).ne hj

private lemma natDegree_aeval_single_X_le {m : ℕ} (i : Fin (m + 1)) (v : Fin (m + 1) → Polynomial ℂ)
    (hv_i : (v i).natDegree ≤ 1) (hv_ne : ∀ j, j ≠ i → (v j).natDegree = 0)
    (p : MvPolynomial (Fin (m + 1)) ℂ) :
    (aeval v p).natDegree ≤ p.degreeOf i := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [aeval_monomial, Polynomial.algebraMap_eq, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  rw [Finset.sum_eq_single i]
  · calc (v i ^ s i).natDegree ≤ s i * (v i).natDegree := Polynomial.natDegree_pow_le
      _ ≤ s i * 1 := Nat.mul_le_mul_left _ hv_i
      _ = s i := mul_one _
      _ ≤ p.degreeOf i := monomial_le_degreeOf i hs
  · intro j _ hji
    exact Nat.eq_zero_of_le_zero
      ((Polynomial.natDegree_pow_le).trans (by rw [hv_ne j hji, mul_zero]))
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- For every `m ≥ 1`, `N : ℕ`, and `i : Fin m`, the degree of `symIterDenom m N` in variable
`i.castSucc` equals `N`. -/
theorem degreeOf_symIterDenom_castSucc {m : ℕ} (hm : 1 ≤ m) (N : ℕ) (i : Fin m) :
    (symIterDenom m N).degreeOf i.castSucc = N := by
  have hle : (symIterDenom m N).degreeOf i.castSucc ≤ N := by
    rw [symIterDenom_def]
    refine (degreeOf_add_le i.castSucc _ _).trans (max_le ?_ ?_)
    · exact (degreeOf_rename_castSucc_le _ i).trans
        (degreeOf_sliceMatrixPoly_symDenom_pow_le m N i 1 1)
    · refine (degreeOf_mul_le i.castSucc _ _).trans ?_
      rw [degreeOf_X_of_ne (Fin.castSucc_lt_last i).ne, zero_add]
      exact (degreeOf_rename_castSucc_le _ i).trans
        (degreeOf_sliceMatrixPoly_symDenom_pow_le m N i 1 0)
  have hge : N ≤ (symIterDenom m N).degreeOf i.castSucc := by
    let φ : MvPolynomial (Fin m) ℂ →ₐ[ℂ] Polynomial ℂ :=
      aeval fun j : Fin m ↦ if j = i then Polynomial.X else 1
    let ψ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] Polynomial ℂ :=
      aeval fun k : Fin (m + 1) ↦
        if k = i.castSucc then Polynomial.X else if k = Fin.last m then 0 else 1
    have hψ_rename (q : MvPolynomial (Fin m) ℂ) : ψ (rename Fin.castSucc q) = φ q := by
      have hcomp : ψ.comp (rename Fin.castSucc) = φ := by
        ext j
        simp only [AlgHom.comp_apply, rename_X, ψ, φ, aeval_X]
        have hne : j.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last j).ne
        simp [hne, Fin.castSucc_inj]
      exact congrArg (fun f : MvPolynomial (Fin m) ℂ →ₐ[ℂ] Polynomial ℂ ↦ f q) hcomp
    have hψ_den : ψ (symIterDenom m N) = φ (((sliceMatrixPoly (symDenom m) 1) ^ N) 1 1) := by
      rw [symIterDenom_def, map_add, map_mul, hψ_rename, hψ_rename]
      have hXlast : ψ (X (Fin.last m)) = 0 := by
        simp [ψ, (Fin.castSucc_lt_last i).ne']
      rw [hXlast, zero_mul, add_zero]
    let M₁ : Matrix (Fin 2) (Fin 2) (Polynomial ℂ) :=
      Matrix.of fun a b ↦ match a, b with
        | 0, 0 => Polynomial.C 2 * Polynomial.X - 1
        | 0, 1 => -Polynomial.X
        | 1, 0 => -1
        | 1, 1 => Polynomial.C 2 - Polynomial.X
    have hφ_M : (sliceMatrixPoly (symDenom m) 1).map φ.toRingHom = M₁ := by
      have hsum_φ : ∑ j : Fin m, (if j = i then Polynomial.X else (1 : Polynomial ℂ)) =
          Polynomial.X + Polynomial.C ((m - 1 : ℕ) : ℂ) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [ite_true]
        have hrest : ∑ j ∈ Finset.univ.erase i,
            (if j = i then Polynomial.X else (1 : Polynomial ℂ)) =
            ∑ _j ∈ Finset.univ.erase i, (1 : Polynomial ℂ) :=
          Finset.sum_congr rfl fun j hj ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hj).1
        rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
          nsmul_eq_mul, mul_one, map_natCast]
      have hprod_φ : ∏ j : Fin m, (if j = i then Polynomial.X else (1 : Polynomial ℂ)) =
          Polynomial.X := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [ite_true]
        have hrest : ∏ j ∈ Finset.univ.erase i,
            (if j = i then Polynomial.X else (1 : Polynomial ℂ)) = 1 :=
          Finset.prod_eq_one fun j hj ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hj).1
        rw [hrest, mul_one]
      have hsum_er_φ : ∑ j : Fin m, ∏ l ∈ Finset.univ.erase j,
          (if l = i then Polynomial.X else (1 : Polynomial ℂ)) =
          1 + Polynomial.C ((m - 1 : ℕ) : ℂ) * Polynomial.X := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hi_term : ∏ l ∈ Finset.univ.erase i,
            (if l = i then Polynomial.X else (1 : Polynomial ℂ)) = 1 :=
          Finset.prod_eq_one fun l hl ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hl).1
        have hrest : ∑ j ∈ Finset.univ.erase i, ∏ l ∈ Finset.univ.erase j,
            (if l = i then Polynomial.X else (1 : Polynomial ℂ)) =
            ∑ _j ∈ Finset.univ.erase i, Polynomial.X := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hij : i ∈ Finset.univ.erase j :=
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, Finset.mem_univ i⟩
          rw [← Finset.mul_prod_erase _ _ hij]
          simp only [ite_true]
          have h1 : ∏ l ∈ (Finset.univ.erase j).erase i,
              (if l = i then Polynomial.X else (1 : Polynomial ℂ)) = 1 :=
            Finset.prod_eq_one fun l hl ↦
              ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hl).1
          rw [h1, mul_one]
        rw [hi_term, hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_fin, nsmul_eq_mul, map_natCast]
      have hm_cast : Polynomial.C ((m + 1 : ℕ) : ℂ) - Polynomial.C ((m - 1 : ℕ) : ℂ) =
          Polynomial.C (2 : ℂ) := by
        rw [← map_sub, Nat.cast_sub hm]
        push_cast
        ring_nf
      refine Matrix.ext fun a b ↦ ?_
      fin_cases a <;> fin_cases b
      · change φ (C 1 * sliceRefl₁ (symDenom m)) = Polynomial.C 2 * Polynomial.X - 1
        rw [map_one, one_mul, sliceRefl₁_symDenom, map_sub, map_mul, map_prod, map_sum]
        simp only [φ, aeval_C, aeval_X, Polynomial.algebraMap_eq, map_prod, hprod_φ, hsum_er_φ]
        linear_combination Polynomial.X * hm_cast
      · change φ (C 1 * sliceRefl₂ (symDenom m)) = -Polynomial.X
        rw [map_one, one_mul, sliceRefl₂_symDenom, map_neg, map_prod]
        simp only [φ, aeval_X, hprod_φ]
      · change φ (slicePoly₂ (symDenom m)) = -1
        rw [slicePoly₂_symDenom, map_neg, map_one]
      · change φ (slicePoly₁ (symDenom m)) = Polynomial.C 2 - Polynomial.X
        rw [slicePoly₁_symDenom, map_sub, map_sum]
        simp only [φ, aeval_C, aeval_X, Polynomial.algebraMap_eq, hsum_φ]
        linear_combination hm_cast
    have hφ_pow : (((sliceMatrixPoly (symDenom m) 1) ^ N).map φ.toRingHom) = M₁ ^ N := by
      change RingHom.mapMatrix φ.toRingHom ((sliceMatrixPoly (symDenom m) 1) ^ N) = M₁ ^ N
      rw [map_pow]
      exact congrArg (· ^ N) hφ_M
    let L : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun a b ↦ match a, b with
        | 0, 0 => (2 : ℂ)
        | 0, 1 => -1
        | 1, 0 => 0
        | 1, 1 => -1
    have hM₁_deg : ∀ a b : Fin 2, (M₁ a b).natDegree ≤ 1 := by
      intro a b
      fin_cases a <;> fin_cases b <;> dsimp [M₁]
      · exact (Polynomial.natDegree_sub_le _ _).trans (max_le
          ((Polynomial.natDegree_C_mul_X _ (by norm_num)).le) (by simp))
      · rw [Polynomial.natDegree_neg, Polynomial.natDegree_X]
      · simp
      · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    have hM₁_coeff1 : ∀ a b : Fin 2, (M₁ a b).coeff 1 = L a b := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [M₁, L, Polynomial.coeff_one]
    have hM₁_lead : ∀ n : ℕ,
        (∀ a b : Fin 2, ((M₁ ^ n) a b).natDegree ≤ n) ∧
        (∀ a b : Fin 2, ((M₁ ^ n) a b).coeff n = (L ^ n) a b) := by
      intro n
      induction n with
      | zero =>
        refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
        · by_cases hab : a = b <;> simp [hab]
        · by_cases hab : a = b <;> simp [hab]
      | succ n ihn =>
        have hdeg_succ : ∀ a b : Fin 2, ((M₁ ^ (n + 1)) a b).natDegree ≤ n + 1 := fun a b ↦ by
          rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · exact (Polynomial.natDegree_mul_le).trans (add_le_add (ihn.1 a 0) (hM₁_deg 0 b))
          · exact (Polynomial.natDegree_mul_le).trans (add_le_add (ihn.1 a 1) (hM₁_deg 1 b))
        refine ⟨hdeg_succ, fun a b ↦ ?_⟩
        rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
          Fin.sum_univ_two, Polynomial.coeff_add]
        have hmul_coeff (p q : Polynomial ℂ) (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ 1) :
            (p * q).coeff (n + 1) = p.coeff n * q.coeff 1 := by
          rw [Polynomial.coeff_mul, Finset.sum_eq_single (n, 1)]
          · intro x hx hxne
            rcases x with ⟨u, v⟩
            have huv : u + v = n + 1 := Finset.mem_antidiagonal.mp hx
            have hv_ne1 : v ≠ 1 := fun hv1 ↦ hxne (Prod.ext (by omega) hv1)
            rcases (by omega : v = 0 ∨ 1 < v) with rfl | hv1
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < u), zero_mul]
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < v), mul_zero]
          · intro h; exact (h (Finset.mem_antidiagonal.mpr rfl)).elim
        rw [hmul_coeff _ _ (ihn.1 a 0) (hM₁_deg 0 b), hmul_coeff _ _ (ihn.1 a 1) (hM₁_deg 1 b),
          ihn.2 a 0, ihn.2 a 1, hM₁_coeff1 0 b, hM₁_coeff1 1 b]
    have hL_bot : ∀ n : ℕ, (L ^ n) 1 0 = 0 ∧ (L ^ n) 1 1 = (-1 : ℂ) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [pow_succ, pow_succ]
        refine ⟨?_, ?_⟩
        · simp [Matrix.mul_apply, Fin.sum_univ_two, ihn.1, ihn.2, L]
        · simp [Matrix.mul_apply, Fin.sum_univ_two, ihn.1, ihn.2, L]
    have hcoeff_N : (ψ (symIterDenom m N)).coeff N = (-1 : ℂ) ^ N := by
      rw [hψ_den]
      have h11 := congrFun (congrFun hφ_pow 1) 1
      change φ (((sliceMatrixPoly (symDenom m) 1) ^ N) 1 1) = (M₁ ^ N) 1 1 at h11
      rw [h11, (hM₁_lead N).2 1 1, (hL_bot N).2]
    have hψ_deg_ge : N ≤ (ψ (symIterDenom m N)).natDegree :=
      Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_N]; exact pow_ne_zero N (by norm_num))
    have hψ_deg_le : (ψ (symIterDenom m N)).natDegree ≤ (symIterDenom m N).degreeOf i.castSucc :=
      natDegree_aeval_single_X_le i.castSucc _
        (by simp) (fun j hj ↦ by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
          split_ifs <;> simp) (symIterDenom m N)
    exact hψ_deg_ge.trans hψ_deg_le
  exact le_antisymm hle hge

/-- For every `N ≥ 1`, the degree of `symIterDenom m N` in the last variable `Fin.last m`
equals `1`. -/
theorem degreeOf_symIterDenom_last {m N : ℕ} (hN : 1 ≤ N) :
    (symIterDenom m N).degreeOf (Fin.last m) = 1 := by
  have hle : (symIterDenom m N).degreeOf (Fin.last m) ≤ 1 := by
    rw [symIterDenom_def]
    refine (degreeOf_add_le (Fin.last m) _ _).trans (max_le ?_ ?_)
    · rw [degreeOf_rename_castSucc_last]; exact zero_le_one
    · refine (degreeOf_mul_le (Fin.last m) _ _).trans ?_
      rw [degreeOf_X, degreeOf_rename_castSucc_last, add_zero]
      simp
  have hge : 1 ≤ (symIterDenom m N).degreeOf (Fin.last m) := by
    let ψ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] Polynomial ℂ :=
      aeval fun k : Fin (m + 1) ↦ if k = Fin.last m then Polynomial.X else 1
    have hψ_rename (q : MvPolynomial (Fin m) ℂ) :
        ψ (rename Fin.castSucc q) = Polynomial.C (eval (fun _ ↦ 1) q) := by
      have hcomp : ψ.comp (rename Fin.castSucc) =
          (Polynomial.CAlgHom (R := ℂ)).comp (aeval (fun _ : Fin m ↦ (1 : ℂ))) := by
        ext j
        simp [ψ, (Fin.castSucc_lt_last j).ne]
      simpa using congrArg (fun f : MvPolynomial (Fin m) ℂ →ₐ[ℂ] Polynomial ℂ ↦ f q) hcomp
    have hψ_den : ψ (symIterDenom m N) =
        Polynomial.C (eval (fun _ ↦ 1) (((sliceMatrixPoly (symDenom m) 1) ^ N) 1 1)) +
        Polynomial.X *
          Polynomial.C (eval (fun _ ↦ 1) (((sliceMatrixPoly (symDenom m) 1) ^ N) 1 0)) := by
      rw [symIterDenom_def, map_add, map_mul, hψ_rename, hψ_rename]
      simp [ψ]
    have hcoeff1 : (ψ (symIterDenom m N)).coeff 1 ≠ 0 := by
      rw [hψ_den, Polynomial.coeff_add, Polynomial.coeff_C,
        ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero, zero_add,
        mul_comm, Polynomial.coeff_C_mul_X, eval_one_sliceMatrixPoly_symDenom_pow]
      exact sliceMatrix_symDenom_one_pow_apply_ne_zero m hN 1 0
    have hge1 : 1 ≤ (ψ (symIterDenom m N)).natDegree := Polynomial.le_natDegree_of_ne_zero hcoeff1
    have hle1 : (ψ (symIterDenom m N)).natDegree ≤ (symIterDenom m N).degreeOf (Fin.last m) :=
      natDegree_aeval_single_X_le (Fin.last m) _
        (by simp) (fun j hj ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]; simp)
        (symIterDenom m N)
    exact hge1.trans hle1
  exact le_antisymm hle hge

/-- Explicit denominator polynomial $p_{3,2}$ for $d = 3$ ($m = 2$) and $N = 2$. -/
theorem symIterDenom_three_two_eq :
    rename Fin.castSucc ((sliceMatrixPoly (symDenom 2) 1 ^ 2) 1 1) +
      X (Fin.last 2) * rename Fin.castSucc ((sliceMatrixPoly (symDenom 2) 1 ^ 2) 1 0) =
    C 9 - C 6 * X 0 - C 6 * X 1 - C 3 * X 2 + X 0 ^ 2 + X 1 ^ 2 +
      C 3 * X 0 * X 1 + C 2 * X 0 * X 2 + C 2 * X 1 * X 2 - C 3 * X 0 * X 1 * X 2 := by
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  have hc0 : Fin.castSucc (0 : Fin 2) = (0 : Fin 3) := rfl
  have hc1 : Fin.castSucc (1 : Fin 2) = (1 : Fin 3) := rfl
  have hl2 : Fin.last 2 = (2 : Fin 3) := rfl
  rw [sq, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [sliceMatrixPoly_zero_zero, sliceMatrixPoly_zero_one, sliceMatrixPoly_one_zero,
    sliceMatrixPoly_one_one, slicePoly₁_symDenom, slicePoly₂_symDenom, sliceRefl₁_symDenom,
    sliceRefl₂_symDenom, Fin.sum_univ_two, Fin.prod_univ_two, he0, he1, Finset.prod_singleton,
    map_add, map_sub, map_mul, map_neg, map_one, rename_X, hc0, hc1, hl2, one_mul,
    Nat.reduceAdd, map_ofNat, map_natCast]
  ring

end SliceMatrixPowers

end Papers.arxiv_2207_08961
