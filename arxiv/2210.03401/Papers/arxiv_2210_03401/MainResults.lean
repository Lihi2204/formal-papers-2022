module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hua-Lin Huang, Lili Liao, Huajun Lu, Chi
   Zhang, "Harrison center and products of sums of powers", arXiv:2210.03401 (v1),
   https://arxiv.org/abs/2210.03401. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HarrisonCenter.Diagonalizability

import Papers.arxiv_2210_03401.LinearFormPowers
import Papers.arxiv_2210_03401.OneMoreCenter

/-!
# Main Theorems of *Harrison center and products of sums of powers* (`arXiv:2210.03401v1`)

This module formalizes the main propositions, theorems, remarks, and corollaries of Hua-Lin
Huang, Lili Liao, Huajun Lu, and Chi Zhang, *Harrison center and products of sums of powers*
(`arXiv:2210.03401v1`, `main.tex`), strictly inside
`namespace Papers.arxiv_2210_03401` and under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Proposition (`\label{pc}`, Section 2)**:
   - `Papers.arxiv_2210_03401.harrisonCenter_product_of_isDirectSumDecomp` (item (2) unpacked
     directly from `IsDirectSumDecomp`),
   - `Papers.arxiv_2210_03401.harrisonCenter_structure_proposition` (items (1)–(5) for any
     nondegenerate homogeneous form `f ∈ k[x_1, ..., x_n]` of degree `d ≥ 3` with
     `ringChar k = 0 ∨ d < ringChar k`).
2. **Theorem (`\label{mt1}`, Section 3) & Remark repairs**:
   - `Papers.arxiv_2210_03401.product_sum_powers_iff_eq_one`: for `1 ≤ r`, `1 ≤ n`, `2 < d`, and
     `ringChar k = 0 ∨ d < ringChar k`, `(∑ x_i^d)(∑ y_j^d) = ∑ z_k^d` with `z_k` homogeneous
     `k(x)`-linear forms in `y` holds if and only if `r = 1`.
   - `Papers.arxiv_2210_03401.product_sum_powers_polynomial_iff_eq_one_of_constantCoeff_eq_zero`,
     `Papers.arxiv_2210_03401.product_sum_powers_polynomial_iff_eq_one_of_totalDegree_le_one`,
     and `Papers.arxiv_2210_03401.product_sum_powers_polynomial_iff_eq_one_of_even`: repaired
     polynomial-argument versions of the Remark after `\label{mt1}`, complementing the explicit
     inhomogeneous cubic counterexample `exists_inhomogeneous_sum_cubes_mul_sum_cubes_rat`.
3. **Theorem (`\label{mt2}`, Section 3)**:
   - `Papers.arxiv_2210_03401.product_sum_powers_succ_impossible`: for `1 < r`, `1 < n`, `2 < d`,
     `(n, d) ≠ (2, 3)`, and `ringChar k = 0 ∨ d < ringChar k`, no identity
     `(∑ x_i^d)(∑ y_j^d) = ∑_{k=1}^{n+1} z_k^d` holds with `z_k` homogeneous `k(x)`-linear forms
     in `y`.
4. **Corollary (`\label{22n}`, Section 3) & Remark on Becker's conjecture**:
   - `Papers.arxiv_2210_03401.product_sum_powers_two_iff_three_lt`: for `3 < d` and
     `ringChar k = 0 ∨ d < ringChar k`, `(x_1^d + x_2^d)(y_1^d + y_2^d) = ∑_{k=1}^n z_k^d` with
     `z_k` homogeneous `k(x)`-linear forms in `y` holds if and only if `3 < n`.
   - Polynomial-in-`y` Becker-conjecture (`r = s = 2`, `d > 3`, `2 * 2 ≤ n`) special cases for
     zero constant coefficients, affine-linear polynomials (`totalDegree ≤ 1`), and even degree over
     linearly ordered fields (`product_sum_powers_two_polynomial_iff_of_*` and
     `becker_two_two_of_*`).
5. **Joint non-vacuity and concrete witnesses over `ℚ`**:
   - `Papers.arxiv_2210_03401.exists_harrisonCenter_structure_witness_rat`,
     `Papers.arxiv_2210_03401.exists_product_sum_powers_witness_rat`,
     `Papers.arxiv_2210_03401.exists_product_sum_powers_two_witness_rat`, and
     `Papers.arxiv_2210_03401.exists_product_sum_powers_two_polynomial_witness_rat`.

## Main declarations

- `Papers.arxiv_2210_03401.harrisonCenter_product_of_isDirectSumDecomp`
- `Papers.arxiv_2210_03401.harrisonCenter_structure_proposition`
- `Papers.arxiv_2210_03401.product_sum_powers_iff_eq_one`
- `Papers.arxiv_2210_03401.product_sum_powers_polynomial_iff_eq_one_of_constantCoeff_eq_zero`
- `Papers.arxiv_2210_03401.product_sum_powers_polynomial_iff_eq_one_of_totalDegree_le_one`
- `Papers.arxiv_2210_03401.product_sum_powers_polynomial_iff_eq_one_of_even`
- `Papers.arxiv_2210_03401.product_sum_powers_succ_impossible`
- `Papers.arxiv_2210_03401.product_sum_powers_two_iff_three_lt`
- `Papers.arxiv_2210_03401.product_sum_powers_two_polynomial_iff_of_constantCoeff_eq_zero`
- `Papers.arxiv_2210_03401.product_sum_powers_two_polynomial_iff_of_totalDegree_le_one`
- `Papers.arxiv_2210_03401.product_sum_powers_two_polynomial_iff_of_even`
- `Papers.arxiv_2210_03401.becker_two_two_of_constantCoeff_eq_zero`
- `Papers.arxiv_2210_03401.becker_two_two_of_totalDegree_le_one`
- `Papers.arxiv_2210_03401.becker_two_two_of_even`
- `Papers.arxiv_2210_03401.exists_harrisonCenter_structure_witness_rat`
- `Papers.arxiv_2210_03401.exists_product_sum_powers_witness_rat`
- `Papers.arxiv_2210_03401.exists_product_sum_powers_two_witness_rat`
- `Papers.arxiv_2210_03401.exists_product_sum_powers_two_polynomial_witness_rat`

## Source correspondence

`main.tex` (`arXiv:2210.03401v1`):
- Proposition `\label{pc}` (items (1)–(5)):
  `Papers.arxiv_2210_03401.harrisonCenter_product_of_isDirectSumDecomp`,
  `Papers.arxiv_2210_03401.harrisonCenter_structure_proposition`.
- Theorem `\label{mt1}`: `Papers.arxiv_2210_03401.product_sum_powers_iff_eq_one`.
- Remark following `\label{mt1}` (repaired for vanishing constant terms / affine-linear degree /
  even degree over ordered fields):
  `Papers.arxiv_2210_03401.product_sum_powers_polynomial_iff_eq_one_of_constantCoeff_eq_zero`,
  `Papers.arxiv_2210_03401.product_sum_powers_polynomial_iff_eq_one_of_totalDegree_le_one`,
  `Papers.arxiv_2210_03401.product_sum_powers_polynomial_iff_eq_one_of_even`.
- Theorem `\label{mt2}`: `Papers.arxiv_2210_03401.product_sum_powers_succ_impossible`.
- Corollary `\label{22n}`: `Papers.arxiv_2210_03401.product_sum_powers_two_iff_three_lt`.
- Remark following `\label{22n}` (Becker's conjecture for `r = s = 2`, `d > 3` with `z_k`
  polynomials in `y` under vanishing constant terms, affine-linear degree, or even degree over
  ordered fields):
  `Papers.arxiv_2210_03401.product_sum_powers_two_polynomial_iff_of_constantCoeff_eq_zero`,
  `Papers.arxiv_2210_03401.product_sum_powers_two_polynomial_iff_of_totalDegree_le_one`,
  `Papers.arxiv_2210_03401.product_sum_powers_two_polynomial_iff_of_even`,
  `Papers.arxiv_2210_03401.becker_two_two_of_constantCoeff_eq_zero`,
  `Papers.arxiv_2210_03401.becker_two_two_of_totalDegree_le_one`,
  `Papers.arxiv_2210_03401.becker_two_two_of_even`.

## Formalization Notes

See `README.md#formalization-notes` for details on the inhomogeneous `z_k ∈ k(x)[y]` remark
following `\label{mt1}`. For the remark following `\label{22n}` on Becker's conjecture (`r = s = 2`,
`d > 3`), the polynomial-in-`y` reduction is established under vanishing constant terms,
affine-linear degree (`totalDegree ≤ 1`), or even degree over ordered fields; higher-degree
inhomogeneous polynomials with nonzero constant terms in odd degree or over non-ordered fields are
not covered by the linear-form reduction.
-/

public section

namespace Papers.arxiv_2210_03401

open HarrisonCenter MvPolynomial
open scoped Matrix

/-! ### 1. Proposition `\label{pc}`: Structure of the Harrison Center -/

section CenterStructure

/-- Product decomposition of the Harrison center induced by any `Fin t`-indexed direct sum
decomposition `g` of a nondegenerate homogeneous form `f` (`3 ≤ d`,
`ringChar k = 0 ∨ d < ringChar k`), unpacking the invertible change of variables `P` and variable
partition `s`. -/
theorem harrisonCenter_product_of_isDirectSumDecomp {k : Type*} [Field k] {n t d : ℕ}
    (hd : 3 ≤ d) (hchar : ringChar k = 0 ∨ d < ringChar k) {f : MvPolynomial (Fin n) k}
    (hf : f.IsHomogeneous d) (hnd : f.IsNondegenerateForm) {g : Fin t → MvPolynomial (Fin n) k}
    (hg : f.IsDirectSumDecomp d g) :
    ∃ (P : Matrix.GeneralLinearGroup (Fin n) k) (s : Fin t → Finset (Fin n)),
      Pairwise (fun a b ↦ Disjoint (s a) (s b)) ∧
      Finset.univ.biUnion s = Finset.univ ∧
      (∀ a, (linearSubst P.1 (g a)).vars ⊆ s a) ∧
      (∀ a, (restrictedSubform (s a) (linearSubst P.1 (g a))).IsNondegenerateForm) ∧
      Nonempty
        (harrisonCenter hd (isUnit_factorial_iff_ringChar.mpr hchar) hf ≃ₐ[k]
          ∀ a : Fin t, harrisonCenter hd (isUnit_factorial_iff_ringChar.mpr hchar)
            (isHomogeneous_restrictedSubform (s a) ((hg.2.1 a).linearSubst P.1))) := by
  rcases hg with ⟨_, hg_hom, hg_sum, P, s, hdisj, huniv, hvars⟩
  refine ⟨P, s, hdisj, huniv, hvars, fun a ↦
    isNondegenerateForm_restrictedSubform hd hchar hf hnd hg_hom hg_sum P s hdisj huniv hvars a,
    ⟨harrisonCenterDirectSumAlgEquiv hd hchar hf hnd hg_hom hg_sum P s hdisj huniv hvars⟩⟩

/-- **Harrison center structure proposition** (`\label{pc}`, items (1)–(5)): for a nondegenerate
form `f ∈ k[x_1, ..., x_n]` of degree `d ≥ 3` with `ringChar k = 0 ∨ d < ringChar k`:
(1) `Z(f)` is a commutative `k`-subalgebra of `k^{n × n}`;
(2) any direct sum decomposition `f = ∑ f_a` gives `Z(f) ≃ₐ[k] ∏ Z(f̃_a)`;
(3) unordered direct sum decompositions of `f` are in bijection with complete sets of nonzero
    orthogonal idempotents in `Z(f)`;
(4) indecomposable direct sum decompositions of `f` are unique up to permutation;
(5) `f` is diagonalizable over `k` if and only if `Z(f) ≃ₐ[k] (Fin n → k)`. -/
theorem harrisonCenter_structure_proposition {k : Type*} [Field k] {n d : ℕ} (hd : 3 ≤ d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) {f : MvPolynomial (Fin n) k}
    (hf : f.IsHomogeneous d) (hnd : f.IsNondegenerateForm) :
    (∀ a b : harrisonCenter hd (isUnit_factorial_iff_ringChar.mpr hchar) hf, a * b = b * a) ∧
      (∀ {t : ℕ} {g : Fin t → MvPolynomial (Fin n) k} (hg : f.IsDirectSumDecomp d g),
        ∃ (P : Matrix.GeneralLinearGroup (Fin n) k) (s : Fin t → Finset (Fin n)),
          Pairwise (fun a b ↦ Disjoint (s a) (s b)) ∧
          Finset.univ.biUnion s = Finset.univ ∧
          (∀ a, (linearSubst P.1 (g a)).vars ⊆ s a) ∧
          (∀ a, (restrictedSubform (s a) (linearSubst P.1 (g a))).IsNondegenerateForm) ∧
          Nonempty
            (harrisonCenter hd (isUnit_factorial_iff_ringChar.mpr hchar) hf ≃ₐ[k]
              ∀ a : Fin t, harrisonCenter hd (isUnit_factorial_iff_ringChar.mpr hchar)
                (isHomogeneous_restrictedSubform (s a) ((hg.2.1 a).linearSubst P.1)))) ∧
      Nonempty
        ({E : Finset (harrisonCenter hd (isUnit_factorial_iff_ringChar.mpr hchar) hf) //
            (∀ e ∈ E, IsIdempotentElem e ∧ e ≠ 0) ∧
            (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → e₁ * e₂ = 0) ∧
            ∑ e ∈ E, e = 1} ≃
          {D : Finset (MvPolynomial (Fin n) k) // f.IsUnorderedDirectSumDecomp d D}) ∧
      (∀ {s t : ℕ} {g : Fin s → MvPolynomial (Fin n) k} {h : Fin t → MvPolynomial (Fin n) k},
        f.IsDirectSumDecomp d g → f.IsDirectSumDecomp d h →
        (∀ i, (g i).IsIndecomposableForm d) → (∀ j, (h j).IsIndecomposableForm d) →
        s = t ∧ ∃ π : Fin s ≃ Fin t, ∀ i, h (π i) = g i) ∧
      (f.IsDiagonalizableForm d ↔
        Nonempty
          (harrisonCenter hd (isUnit_factorial_iff_ringChar.mpr hchar) hf ≃ₐ[k] (Fin n → k))) :=
  ⟨fun a b ↦ mul_comm_harrisonCenter hd hchar hf hnd a b,
    fun hg ↦ harrisonCenter_product_of_isDirectSumDecomp hd hchar hf hnd hg,
    ⟨unorderedDirectSumDecompEquivIdempotentFinset hd hchar hf hnd⟩,
    fun hg hh hg_ind hh_ind ↦
      directSumDecomp_unique_of_indecomposable_fin hd hchar hf hnd hg hh hg_ind hh_ind,
    isDiagonalizableForm_iff_nonempty_harrisonCenter_algEquiv_pi hd hchar hf hnd⟩

end CenterStructure

/-! ### 2. Theorem `\label{mt1}` and Remark on Polynomial Solutions -/

section ProductSumPowersEq

/-- **Nonexistence of `n`-term higher-degree composition of sums of powers**:
for `1 ≤ r`, `1 ≤ n`, `2 < d`, and `ringChar k = 0 ∨ d < ringChar k`, there exist homogeneous
`k(x)`-linear forms `z_1, ..., z_n` in `y_1, ..., y_n` such that
`(x_1^d + ... + x_r^d)(y_1^d + ... + y_n^d) = z_1^d + ... + z_n^d` if and only if `r = 1`. -/
theorem product_sum_powers_iff_eq_one {k : Type*} [Field k] {r n d : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    (hd : 2 < d) (hchar : ringChar k = 0 ∨ d < ringChar k) :
    (∃ z : Fin n → MvPolynomial (Fin n) (FractionRing (MvPolynomial (Fin r) k)),
        (∀ j : Fin n, (z j).IsHomogeneous 1) ∧
        C (algebraMap (MvPolynomial (Fin r) k) (FractionRing (MvPolynomial (Fin r) k))
            (∑ i : Fin r, X i ^ d)) *
          (∑ j : Fin n, X j ^ d) =
        ∑ j : Fin n, z j ^ d) ↔ r = 1 := by
  let R := MvPolynomial (Fin r) k
  let K := FractionRing R
  let S : K := algebraMap R K (∑ i : Fin r, X i ^ d)
  have hS : S ≠ 0 := algebraMap_sum_X_pow_ne_zero hr (by omega)
  have hcharK : ringChar K = 0 ∨ d < ringChar K := by
    rwa [ringChar_fractionRing]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz_hom, heq⟩
    obtain ⟨P, hP⟩ := exists_gl_eq_linearSubst_X_of_sum_pow_eq hd hcharK hS hz_hom heq
    let f : MvPolynomial (Fin n) K := C S * ∑ j : Fin n, X j ^ d
    have hf_hom : f.IsHomogeneous d := by
      simpa only [zero_add] using
        (isHomogeneous_C (Fin n) S).mul (IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_X_pow j d)
    have hf_nd : f.IsNondegenerateForm := by
      rw [show f = ∑ j : Fin n, C S * X j ^ d by simp [f, Finset.mul_sum]]
      exact isNondegenerateForm_sum_C_mul_X_pow (by omega) hcharK (fun _ ↦ hS)
    let g : Fin n → MvPolynomial (Fin n) K := fun j ↦ C S * X j ^ d
    have hg_ne : ∀ j : Fin n, g j ≠ 0 := fun j ↦
      mul_ne_zero (C_ne_zero.mpr hS) (pow_ne_zero d (X_ne_zero j))
    have hg_hom : ∀ j : Fin n, (g j).IsHomogeneous d := fun j ↦ by
      simpa only [zero_add] using (isHomogeneous_C (Fin n) S).mul (isHomogeneous_X_pow j d)
    have hg_decomp : f.IsDirectSumDecomp d g := by
      refine ⟨hg_ne, hg_hom, (Finset.mul_sum Finset.univ (fun j : Fin n ↦ X j ^ d) (C S)).symm,
        1, fun j ↦ {j}, fun {a b} hab ↦ Finset.disjoint_singleton.mpr hab, ?_, fun j ↦ ?_⟩
      · ext i
        simp
      · have h1 : ((1 : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 :=
          Units.val_one
        rw [h1, linearSubst_one, AlgHom.id_apply]
        refine (vars_mul _ _).trans (Finset.union_subset (by simp) ?_)
        exact (vars_pow _ _).trans (by rw [vars_X])
    have hg_ind : ∀ j : Fin n, (g j).IsIndecomposableForm d := fun j ↦ by
      have hpi : linearForm (Pi.single j (1 : K)) = X j := by
        rw [linearForm_def, Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [Pi.single_eq_of_ne hij]
        · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
      rw [show g j = C S * linearForm (Pi.single j (1 : K)) ^ d by rw [hpi]]
      exact isIndecomposableForm_C_mul_linearForm_pow (by omega) hcharK hS
        (fun h0 ↦ (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h0 j))
    let h : Fin n → MvPolynomial (Fin n) K := fun j ↦ z j ^ d
    have hh_sub : ∀ j : Fin n, linearSubst (P⁻¹).1 (h j) = X j ^ d := fun j ↦ by
      simp only [h, map_pow, hP j, ← linearSubst_mul_apply, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, linearSubst_one, AlgHom.id_apply]
    have hh_ne : ∀ j : Fin n, h j ≠ 0 := fun j h0 ↦ by
      have h1 := congrArg (linearSubst (P⁻¹).1) h0
      rw [hh_sub j, map_zero] at h1
      exact pow_ne_zero d (X_ne_zero j) h1
    have hh_hom : ∀ j : Fin n, (h j).IsHomogeneous d := fun j ↦ by
      simpa only [one_mul] using (hz_hom j).pow d
    have hh_decomp : f.IsDirectSumDecomp d h := by
      refine ⟨hh_ne, hh_hom, heq.symm, P⁻¹, fun j ↦ {j},
        fun {a b} hab ↦ Finset.disjoint_singleton.mpr hab, ?_, fun j ↦ ?_⟩
      · ext i
        simp
      · rw [hh_sub j]
        exact (vars_pow _ _).trans (by rw [vars_X])
    have hh_ind : ∀ j : Fin n, (h j).IsIndecomposableForm d := fun j ↦ by
      obtain ⟨w, hw⟩ := exists_eq_linearForm_of_isHomogeneous_one.mp (hz_hom j)
      have hw_ne : w ≠ 0 := fun hw0 ↦ hh_ne j (by simp [h, hw, hw0, zero_pow (by omega : d ≠ 0)])
      rw [show h j = C 1 * linearForm w ^ d by simp [h, hw]]
      exact isIndecomposableForm_C_mul_linearForm_pow (by omega) hcharK one_ne_zero hw_ne
    obtain ⟨_, π, hπ⟩ :=
      directSumDecomp_unique_of_indecomposable_fin (by omega) hcharK hf_hom hf_nd
        hg_decomp hh_decomp hg_ind hh_ind
    let i₀ : Fin n := ⟨0, hn⟩
    have hmatch : C S * X i₀ ^ d = z (π i₀) ^ d := (hπ i₀).symm
    obtain ⟨c, _, hcS⟩ :=
      exists_eq_C_mul_X_of_C_mul_X_pow_eq_pow (by omega) (hz_hom (π i₀)) hmatch
    have hnot_gt : ¬ (1 < r) := fun hgt ↦
      not_exists_pow_eq_algebraMap_sum_X_pow hd hchar hgt ⟨c, hcS.symm⟩
    omega
  · rintro rfl
    let x₀ : FractionRing (MvPolynomial (Fin 1) k) :=
      algebraMap (MvPolynomial (Fin 1) k) (FractionRing (MvPolynomial (Fin 1) k))
        (X (0 : Fin 1))
    refine ⟨fun j : Fin n ↦ C x₀ * X j, fun j ↦ ?_, ?_⟩
    · simpa only [zero_add] using (isHomogeneous_C (Fin n) x₀).mul (isHomogeneous_X _ j)
    · simp only [Fin.sum_univ_one, map_pow, mul_pow, ← Finset.mul_sum, x₀]

private lemma isHomogeneous_C_algebraMap_sum_X_pow (k : Type*) [Field k] (r n d : ℕ) :
    (C (algebraMap (MvPolynomial (Fin r) k) (FractionRing (MvPolynomial (Fin r) k))
        (∑ i : Fin r, X i ^ d)) *
      (∑ j : Fin n, X j ^ d)).IsHomogeneous d := by
  simpa only [zero_add] using
    (isHomogeneous_C (Fin n)
        (algebraMap (MvPolynomial (Fin r) k) (FractionRing (MvPolynomial (Fin r) k))
          (∑ i : Fin r, X i ^ d))).mul
      (IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_X_pow j d)

/-- **Repaired polynomial remark (vanishing constant terms)**: for `1 ≤ r`, `1 ≤ n`, `2 < d`, and
`ringChar k = 0 ∨ d < ringChar k`, there exist arbitrary polynomials
`z_1, ..., z_n ∈ k(x)[y_1, ..., y_n]` with `constantCoeff (z_j) = 0` realizing
`(x_1^d + ... + x_r^d)(y_1^d + ... + y_n^d) = z_1^d + ... + z_n^d` if and only if `r = 1`. -/
theorem product_sum_powers_polynomial_iff_eq_one_of_constantCoeff_eq_zero {k : Type*} [Field k]
    {r n d : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) (hd : 2 < d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) :
    (∃ z : Fin n → MvPolynomial (Fin n) (FractionRing (MvPolynomial (Fin r) k)),
        (∀ j : Fin n, constantCoeff (z j) = 0) ∧
        C (algebraMap (MvPolynomial (Fin r) k) (FractionRing (MvPolynomial (Fin r) k))
            (∑ i : Fin r, X i ^ d)) *
          (∑ j : Fin n, X j ^ d) =
        ∑ j : Fin n, z j ^ d) ↔ r = 1 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz0, heq⟩
    have heq1 := sum_homogeneousComponent_one_pow_eq_of_constantCoeff_eq_zero (by omega)
      (isHomogeneous_C_algebraMap_sum_X_pow k r n d) hz0 heq
    exact (product_sum_powers_iff_eq_one hr hn hd hchar).mp
      ⟨fun j ↦ homogeneousComponent 1 (z j), fun j ↦ homogeneousComponent_isHomogeneous 1 (z j),
        heq1⟩
  · intro hr1
    obtain ⟨z, hz_hom, heq⟩ := (product_sum_powers_iff_eq_one hr hn hd hchar).mpr hr1
    exact ⟨z, fun j ↦ (hz_hom j).constantCoeff_eq_zero (by decide), heq⟩

/-- **Repaired polynomial remark (even degree over ordered fields)**: over a linearly ordered field
`k` (`[Field k] [LinearOrder k] [IsStrictOrderedRing k]`), for `1 ≤ r`, `1 ≤ n`, `2 < d`, and
`Even d`, there exist arbitrary polynomials `z_1, ..., z_n ∈ k(x)[y_1, ..., y_n]` realizing
`(x_1^d + ... + x_r^d)(y_1^d + ... + y_n^d) = z_1^d + ... + z_n^d` if and only if `r = 1`. -/
theorem product_sum_powers_polynomial_iff_eq_one_of_even {k : Type*} [Field k] [LinearOrder k]
    [IsStrictOrderedRing k] {r n d : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) (hd : 2 < d) (heven : Even d) :
    (∃ z : Fin n → MvPolynomial (Fin n) (FractionRing (MvPolynomial (Fin r) k)),
        C (algebraMap (MvPolynomial (Fin r) k) (FractionRing (MvPolynomial (Fin r) k))
            (∑ i : Fin r, X i ^ d)) *
          (∑ j : Fin n, X j ^ d) =
        ∑ j : Fin n, z j ^ d) ↔ r = 1 := by
  have hchar : ringChar k = 0 ∨ d < ringChar k := Or.inl ringChar.eq_zero
  refine ⟨?_, ?_⟩
  · rintro ⟨z, heq⟩
    have hz0 := constantCoeff_eq_zero_of_sum_pow_eq_of_even (by omega) heven
      (isHomogeneous_C_algebraMap_sum_X_pow k r n d) heq
    exact (product_sum_powers_polynomial_iff_eq_one_of_constantCoeff_eq_zero hr hn hd hchar).mp
      ⟨z, hz0, heq⟩
  · intro hr1
    obtain ⟨z, _, heq⟩ :=
      (product_sum_powers_polynomial_iff_eq_one_of_constantCoeff_eq_zero hr hn hd hchar).mpr hr1
    exact ⟨z, heq⟩

/-- **Repaired polynomial remark (affine-linear degree)**: for `1 ≤ r`, `1 ≤ n`, `2 < d`, and
`ringChar k = 0 ∨ d < ringChar k`, there exist affine-linear polynomials
`z_1, ..., z_n ∈ k(x)[y_1, ..., y_n]` (`totalDegree ≤ 1`) realizing
`(x_1^d + ... + x_r^d)(y_1^d + ... + y_n^d) = z_1^d + ... + z_n^d` if and only if `r = 1`. -/
theorem product_sum_powers_polynomial_iff_eq_one_of_totalDegree_le_one {k : Type*} [Field k]
    {r n d : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) (hd : 2 < d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) :
    (∃ z : Fin n → MvPolynomial (Fin n) (FractionRing (MvPolynomial (Fin r) k)),
        (∀ j : Fin n, (z j).totalDegree ≤ 1) ∧
        C (algebraMap (MvPolynomial (Fin r) k) (FractionRing (MvPolynomial (Fin r) k))
            (∑ i : Fin r, X i ^ d)) *
          (∑ j : Fin n, X j ^ d) =
        ∑ j : Fin n, z j ^ d) ↔ r = 1 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz_deg, heq⟩
    have heq1 := sum_homogeneousComponent_one_pow_eq_of_totalDegree_le_one
      (isHomogeneous_C_algebraMap_sum_X_pow k r n d) hz_deg heq
    exact (product_sum_powers_iff_eq_one hr hn hd hchar).mp
      ⟨fun j ↦ homogeneousComponent 1 (z j), fun j ↦ homogeneousComponent_isHomogeneous 1 (z j),
        heq1⟩
  · intro hr1
    obtain ⟨z, hz_hom, heq⟩ := (product_sum_powers_iff_eq_one hr hn hd hchar).mpr hr1
    exact ⟨z, fun j ↦ (hz_hom j).totalDegree_le, heq⟩

end ProductSumPowersEq

/-! ### 3. Theorem `\label{mt2}` and Corollary `\label{22n}` -/

section SuccImpossibleAndTwoVars

private lemma exists_pow_eq_of_sumPlusLinearPow_eq_sum_C_mul_X_pow {F : Type*} [Field F]
    {n d : ℕ} (hd : 2 < d) (hchar : ringChar F = 0 ∨ d < ringChar F)
    {S : F} (hS : S ≠ 0) (P : Matrix.GeneralLinearGroup (Fin n) F) {a : Fin n → F}
    (hlin : linearSubst P.1 (sumPlusLinearPow d a) = ∑ j : Fin n, C S * X j ^ d)
    {i₀ : Fin n} (ha₀ : a i₀ = 0) :
    ∃ c : F, S = c ^ d := by
  let hu : IsUnit (d.factorial : F) := isUnit_factorial_iff_ringChar.mpr hchar
  let hg := isHomogeneous_sumPlusLinearPow d a
  let hf := isHomogeneous_sum_C_mul_X_pow d (fun _ : Fin n ↦ S)
  have hf_nd : (∑ j : Fin n, C S * X j ^ d).IsNondegenerateForm :=
    isNondegenerateForm_sum_C_mul_X_pow (by omega) hchar (fun _ ↦ hS)
  let _ : CommRing (harrisonCenter (by omega : 3 ≤ d) hu hf) :=
    harrisonCenterCommRing (by omega) hchar hf hf_nd
  let E₀ : harrisonCenter (by omega : 3 ≤ d) hu hg :=
    ⟨Matrix.diagonal (Pi.single i₀ (1 : F)),
      diagonal_single_mem_harrisonCenter_sumPlusLinearPow_of_eq_zero (by omega) hu ha₀⟩
  have hE₀_idem : IsIdempotentElem E₀ := Subtype.ext <| by
    change Matrix.diagonal (Pi.single i₀ (1 : F)) * Matrix.diagonal (Pi.single i₀ (1 : F)) =
      Matrix.diagonal (Pi.single i₀ (1 : F))
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; by_cases hi : i = i₀ <;> simp [hi]
  have hE₀_ne : E₀ ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M : harrisonCenter (by omega : 3 ≤ d) hu hg ↦ M.1 i₀ i₀) h0
    simp [E₀] at h00
  let eqvP := harrisonCenterLinearSubstGLEquiv (by omega : 3 ≤ d) hu P hg
  let eqvEq :
      harrisonCenter (by omega : 3 ≤ d) hu (hg.linearSubst P.1) ≃ₐ[F]
        harrisonCenter (by omega : 3 ≤ d) hu hf :=
    { toFun := fun A ↦ ⟨A.1, by simpa only [mem_harrisonCenter_iff, hlin] using A.2⟩
      invFun := fun B ↦ ⟨B.1, by simpa only [mem_harrisonCenter_iff, hlin] using B.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl
      commutes' := fun _ ↦ Subtype.ext rfl }
  let E : harrisonCenter (by omega : 3 ≤ d) hu hf := eqvEq (eqvP E₀)
  have hE_idem : IsIdempotentElem E := hE₀_idem.map (eqvP.trans eqvEq).toRingHom
  have hE_ne : E ≠ 0 := fun h0 ↦ hE₀_ne ((eqvP.trans eqvEq).injective (h0.trans (map_zero _).symm))
  have hE_sub :
      linearSubst E.1 (∑ j : Fin n, C S * X j ^ d) = linearSubst P.1 (X i₀) ^ d := by
    have hE_mat : E.1 = (P⁻¹).1 * E₀.1 * P.1 :=
      coe_harrisonCenterLinearSubstGLEquiv_apply (by omega : 3 ≤ d) hu P hg E₀
    have hPE : P.1 * E.1 = E₀.1 * P.1 := by
      rw [hE_mat, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, Matrix.one_mul]
    calc linearSubst E.1 (∑ j : Fin n, C S * X j ^ d)
        = linearSubst E.1 (linearSubst P.1 (sumPlusLinearPow d a)) :=
            congrArg (linearSubst E.1) hlin.symm
      _ = linearSubst (P.1 * E.1) (sumPlusLinearPow d a) := by rw [← linearSubst_mul_apply]
      _ = linearSubst (E₀.1 * P.1) (sumPlusLinearPow d a) := by rw [hPE]
      _ = linearSubst P.1 (linearSubst E₀.1 (sumPlusLinearPow d a)) := by rw [linearSubst_mul_apply]
      _ = linearSubst P.1 (X i₀ ^ d) := by
        rw [linearSubst_diagonal_single_sumPlusLinearPow_of_eq_zero (by omega) ha₀]
      _ = linearSubst P.1 (X i₀) ^ d := map_pow _ _ _
  have hE_ind :
      (linearSubst E.1 (∑ j : Fin n, C S * X j ^ d)).IsIndecomposableForm d := by
    rw [hE_sub]
    obtain ⟨w, hw⟩ :=
      exists_eq_linearForm_of_isHomogeneous_one.mp ((isHomogeneous_X F i₀).linearSubst P.1)
    have hw_ne : w ≠ 0 := fun hw0 ↦ by
      have h0 : linearSubst P.1 (X i₀ : MvPolynomial (Fin n) F) = 0 := by
        rw [hw, hw0, linearForm_zero]
      have hx0 := (linearSubstGLEquiv P).injective (h0.trans (map_zero _).symm)
      exact X_ne_zero i₀ hx0
    rw [show linearSubst P.1 (X i₀) ^ d = C 1 * linearForm w ^ d by simp [hw]]
    exact isIndecomposableForm_C_mul_linearForm_pow (by omega) hchar one_ne_zero hw_ne
  have hE_prim : TauCeti.IsPrimitiveIdempotent E :=
    (isIndecomposableForm_linearSubst_iff_isPrimitiveIdempotent (by omega) hchar hf hf_nd
      hE_idem hE_ne).mp hE_ind
  let eqvDiag := harrisonCenterDiagonalAlgEquiv (by omega : 3 ≤ d) hchar (fun _ : Fin n ↦ hS)
  let e : Fin n → harrisonCenter (by omega : 3 ≤ d) hu hf :=
    fun j ↦ eqvDiag.symm (Pi.single j (1 : F))
  have he_sum : ∑ j : Fin n, e j = 1 := by
    have hsum1 : (∑ j : Fin n, Pi.single j (1 : F)) = (1 : Fin n → F) := by ext l; simp
    rw [← map_sum, hsum1, map_one]
  have hex_j : ∃ j : Fin n, E * e j ≠ 0 := by
    by_contra! hall
    have h0 : E = 0 := by
      calc E = E * 1 := (mul_one E).symm
        _ = E * ∑ j : Fin n, e j := by rw [he_sum]
        _ = ∑ j : Fin n, E * e j := Finset.mul_sum _ _ _
        _ = 0 := Finset.sum_eq_zero fun j _ ↦ hall j
    exact hE_ne h0
  obtain ⟨j, hj_ne⟩ := hex_j
  have hej_idem : IsIdempotentElem (e j) :=
    ((CompleteOrthogonalIdempotents.single (fun _ : Fin n ↦ F)).idem j).map
      eqvDiag.symm.toRingHom
  have hej_prim : TauCeti.IsPrimitiveIdempotent (e j) := by
    rw [TauCeti.isPrimitiveIdempotent_iff_eq_zero_or_eq]
    refine ⟨hej_idem, fun h0 ↦ ?_, fun y hy hy_l _ ↦ ?_⟩
    · have h1 := congrArg (fun x ↦ eqvDiag x j) h0
      simp [e] at h1
    · have hy_img :
          IsIdempotentElem (eqvDiag y) ∧
            Pi.single j (1 : F) * eqvDiag y = eqvDiag y := by
        refine ⟨hy.map eqvDiag.toRingHom, ?_⟩
        have h1 := congrArg eqvDiag hy_l
        simpa [e] using h1
      have hcases : eqvDiag y j = 0 ∨ eqvDiag y j = 1 := by
        have hsq : eqvDiag y j * (eqvDiag y j - 1) = 0 := by
          have hjj := congrFun hy_img.1.eq j
          simp only [Pi.mul_apply] at hjj
          rw [mul_sub, mul_one, hjj, sub_self]
        rcases mul_eq_zero.mp hsq with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (sub_eq_zero.mp h1)
      rcases hcases with hj0 | hj1
      · left
        apply eqvDiag.injective
        rw [map_zero]
        ext l
        by_cases hlj : l = j
        · subst hlj; exact hj0
        · have hl := congrFun hy_img.2 l
          simpa [Pi.single_eq_of_ne hlj] using hl.symm
      · right
        apply eqvDiag.injective
        simp only [e, AlgEquiv.apply_symm_apply]
        ext l
        by_cases hlj : l = j
        · subst hlj; simpa using hj1
        · have hl := congrFun hy_img.2 l
          simpa [Pi.single_eq_of_ne hlj] using hl.symm
  have hprod_idem : IsIdempotentElem (E * e j) :=
    hE_idem.mul_of_commute (mul_comm _ _) hej_idem
  have hprod_E : E * (E * e j) = E * e j := by rw [← mul_assoc, hE_idem.eq]
  have hprod_ej : e j * (E * e j) = E * e j := by rw [mul_left_comm, hej_idem.eq]
  have hE_eq_ej : E = e j := by
    have h1 : E * e j = E :=
      (hE_prim.eq_zero_or_eq hprod_idem hprod_E (by rw [mul_comm, hprod_E])).resolve_left hj_ne
    have h2 : E * e j = e j :=
      (hej_prim.eq_zero_or_eq hprod_idem hprod_ej (by rw [mul_comm, hprod_ej])).resolve_left hj_ne
    exact h1.symm.trans h2
  have hej_sub : linearSubst (e j).1 (∑ l : Fin n, C S * X l ^ d) = C S * X j ^ d := by
    have hmat : (e j).1 = Matrix.diagonal (Pi.single j (1 : F)) :=
      coe_harrisonCenterDiagonalAlgEquiv_symm_apply (by omega) hchar (fun _ ↦ hS) (Pi.single j 1)
    rw [hmat, map_sum, Finset.sum_eq_single j]
    · rw [map_mul, map_pow, linearSubst_C, linearSubst_diagonal, rescale_X,
        Pi.single_eq_same, map_one, one_mul]
    · intro l _ hlj
      rw [map_mul, map_pow, linearSubst_C, linearSubst_diagonal, rescale_X,
        Pi.single_eq_of_ne hlj, map_zero, zero_mul, zero_pow (by omega : d ≠ 0), mul_zero]
    · intro hj_mem
      exact False.elim (hj_mem (Finset.mem_univ j))
  have hpow_eq : C S * X j ^ d = linearSubst P.1 (X i₀) ^ d := by
    rw [← hej_sub, ← hE_eq_ej, hE_sub]
  obtain ⟨c, _, hcS⟩ :=
    exists_eq_C_mul_X_of_C_mul_X_pow_eq_pow (by omega) ((isHomogeneous_X F i₀).linearSubst P.1)
      hpow_eq
  exact ⟨c, hcS⟩

/-- **Nonexistence of `(n + 1)`-term composition**: for `1 < r`, `1 < n`, `2 < d`,
`(n, d) ≠ (2, 3)`, and `ringChar k = 0 ∨ d < ringChar k`, there is no identity
`(x_1^d + ... + x_r^d)(y_1^d + ... + y_n^d) = z_1^d + ... + z_{n+1}^d` with each `z_m` a
homogeneous `k(x)`-linear form in `y_1, ..., y_n`. -/
theorem product_sum_powers_succ_impossible {k : Type*} [Field k] {r n d : ℕ} (hr : 1 < r)
    (hn : 1 < n) (hd : 2 < d) (hnd : (n, d) ≠ (2, 3))
    (hchar : ringChar k = 0 ∨ d < ringChar k) :
    ¬ ∃ z : Fin (n + 1) → MvPolynomial (Fin n) (FractionRing (MvPolynomial (Fin r) k)),
        (∀ m : Fin (n + 1), (z m).IsHomogeneous 1) ∧
        C (algebraMap (MvPolynomial (Fin r) k) (FractionRing (MvPolynomial (Fin r) k))
            (∑ i : Fin r, X i ^ d)) *
          (∑ j : Fin n, X j ^ d) =
        ∑ m : Fin (n + 1), z m ^ d := by
  let R := MvPolynomial (Fin r) k
  let K := FractionRing R
  let S : K := algebraMap R K (∑ i : Fin r, X i ^ d)
  have hS : S ≠ 0 := algebraMap_sum_X_pow_ne_zero (by omega) (by omega)
  have hcharK : ringChar K = 0 ∨ d < ringChar K := by
    rwa [ringChar_fractionRing]
  rintro ⟨z, hz_hom, heq⟩
  obtain ⟨σ, P, a, hσ_cast, hσ_last⟩ :=
    exists_perm_gl_of_sum_pow_eq_succ hd hcharK hS hz_hom heq
  have hlin : linearSubst P.1 (sumPlusLinearPow d a) = ∑ j : Fin n, C S * X j ^ d := by
    have hperm : ∑ m : Fin (n + 1), z m ^ d = ∑ m : Fin (n + 1), z (σ m) ^ d :=
      (Equiv.sum_comp σ (fun m ↦ z m ^ d)).symm
    rw [← Finset.mul_sum, heq, hperm, Fin.sum_univ_castSucc, sumPlusLinearPow_def, map_add,
      map_sum, map_pow, hσ_last]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_pow, hσ_cast i]
  by_cases ha : ∀ i : Fin n, a i ≠ 0
  · have hg_nd : (sumPlusLinearPow d a).IsNondegenerateForm :=
      isNondegenerateForm_sumPlusLinearPow hn hd hcharK ha
    have hg_diag : (sumPlusLinearPow d a).IsDiagonalizableForm d :=
      ⟨P, fun _ ↦ S, hlin⟩
    have hiso :=
      (isDiagonalizableForm_iff_nonempty_harrisonCenter_algEquiv_pi (by omega) hcharK
        (isHomogeneous_sumPlusLinearPow d a) hg_nd).mp hg_diag
    exact not_nonempty_harrisonCenter_sumPlusLinearPow_algEquiv_pi hn hd hnd hcharK ha hiso
  · push Not at ha
    obtain ⟨i₀, ha₀⟩ := ha
    obtain ⟨c, hcS⟩ :=
      exists_pow_eq_of_sumPlusLinearPow_eq_sum_C_mul_X_pow hd hcharK hS P hlin ha₀
    exact not_exists_pow_eq_algebraMap_sum_X_pow hd hchar hr ⟨c, hcS.symm⟩

/-- **Composition of two-term higher-degree power sums**: for `3 < d` and
`ringChar k = 0 ∨ d < ringChar k`, there exist homogeneous `k(x)`-linear forms `z_1, ..., z_n` in
`y_1, y_2` such that `(x_1^d + x_2^d)(y_1^d + y_2^d) = z_1^d + ... + z_n^d` if and only if
`3 < n`. -/
theorem product_sum_powers_two_iff_three_lt {k : Type*} [Field k] {n d : ℕ} (hd : 3 < d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) :
    (∃ z : Fin n → MvPolynomial (Fin 2) (FractionRing (MvPolynomial (Fin 2) k)),
        (∀ m : Fin n, (z m).IsHomogeneous 1) ∧
        C (algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k))
            (X 0 ^ d + X 1 ^ d)) *
          (X 0 ^ d + X 1 ^ d) =
        ∑ m : Fin n, z m ^ d) ↔ 3 < n := by
  let R := MvPolynomial (Fin 2) k
  let K := FractionRing R
  have hsum2 : (∑ i : Fin 2, (X i : MvPolynomial (Fin 2) k) ^ d) = X 0 ^ d + X 1 ^ d :=
    Fin.sum_univ_two _
  have hsum2K : (∑ j : Fin 2, (X j : MvPolynomial (Fin 2) K) ^ d) = X 0 ^ d + X 1 ^ d :=
    Fin.sum_univ_two _
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz_hom, heq⟩
    by_contra hle
    have hcases : n ≤ 2 ∨ n = 3 := by omega
    rcases hcases with hn2 | rfl
    · let z' : Fin 2 → MvPolynomial (Fin 2) K :=
        fun j ↦ if h : j.1 < n then z ⟨j.1, h⟩ else 0
      have hz'_hom : ∀ j : Fin 2, (z' j).IsHomogeneous 1 := fun j ↦ by
        dsimp only [z']
        split_ifs with h
        · exact hz_hom ⟨j.1, h⟩
        · exact isHomogeneous_zero (Fin 2) K 1
      have hsum_eq : ∑ j : Fin 2, z' j ^ d = ∑ m : Fin n, z m ^ d := by
        have hn_cases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
        rcases hn_cases with rfl | rfl | rfl
        · simp [z', zero_pow (by omega : d ≠ 0)]
        · simp [z', zero_pow (by omega : d ≠ 0)]
        · simp [z', Fin.sum_univ_two]
      have h21 :=
        (product_sum_powers_iff_eq_one (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)
          (by omega : 2 < d) hchar).mp
          ⟨z', hz'_hom, by simpa only [hsum2, hsum2K, hsum_eq] using heq⟩
      omega
    · have hne23 : ((2 : ℕ), d) ≠ (2, 3) := fun h ↦
        absurd (congrArg Prod.snd h) (by omega)
      refine product_sum_powers_succ_impossible (by decide : 1 < 2) (by decide : 1 < 2)
        (by omega : 2 < d) hne23 hchar ⟨z, hz_hom, ?_⟩
      simpa only [hsum2, hsum2K] using heq
  · intro hn3
    let x₀ : K := algebraMap R K (X 0)
    let x₁ : K := algebraMap R K (X 1)
    let z : Fin n → MvPolynomial (Fin 2) K := fun m ↦
      if m.1 = 0 then C x₀ * X 0
      else if m.1 = 1 then C x₀ * X 1
      else if m.1 = 2 then C x₁ * X 0
      else if m.1 = 3 then C x₁ * X 1
      else 0
    refine ⟨z, fun m ↦ ?_, ?_⟩
    · dsimp only [z]
      split_ifs
      · simpa only [zero_add] using (isHomogeneous_C (Fin 2) x₀).mul (isHomogeneous_X _ 0)
      · simpa only [zero_add] using (isHomogeneous_C (Fin 2) x₀).mul (isHomogeneous_X _ 1)
      · simpa only [zero_add] using (isHomogeneous_C (Fin 2) x₁).mul (isHomogeneous_X _ 0)
      · simpa only [zero_add] using (isHomogeneous_C (Fin 2) x₁).mul (isHomogeneous_X _ 1)
      · exact isHomogeneous_zero (Fin 2) K 1
    · let idx : Fin 4 → Fin n := fun t ↦ ⟨t.1, by omega⟩
      have hidx_inj : Function.Injective idx := fun a b hab ↦
        Fin.ext (congrArg (Fin.val : Fin n → ℕ) hab)
      let I : Finset (Fin n) := Finset.univ.image idx
      have hsub : ∑ m : Fin n, z m ^ d = ∑ m ∈ I, z m ^ d := by
        rw [← Finset.sum_subset (Finset.subset_univ I)]
        intro m _ hm
        have hm4 : ¬ m.1 < 4 := fun hlt ↦
          hm (Finset.mem_image.mpr ⟨⟨m.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        have h0 : m.1 ≠ 0 := by omega
        have h1 : m.1 ≠ 1 := by omega
        have h2 : m.1 ≠ 2 := by omega
        have h3 : m.1 ≠ 3 := by omega
        simp [z, h0, h1, h2, h3, zero_pow (by omega : d ≠ 0)]
      rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ hidx_inj h), Fin.sum_univ_four]
      simp only [idx, z, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).1 = 3 from rfl, ↓reduceIte, one_ne_zero, map_add, map_pow, x₀, x₁]
      norm_num
      ring

private lemma isHomogeneous_C_algebraMap_two_pow (k : Type*) [Field k] (d : ℕ) :
    (C (algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k))
        (X 0 ^ d + X 1 ^ d)) *
      (X (0 : Fin 2) ^ d + X (1 : Fin 2) ^ d)).IsHomogeneous d := by
  simpa only [zero_add] using
    (isHomogeneous_C (Fin 2)
        (algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k))
          (X 0 ^ d + X 1 ^ d))).mul
      ((isHomogeneous_X_pow (0 : Fin 2) d).add (isHomogeneous_X_pow (1 : Fin 2) d))

/-- **Remark following `\label{22n}` (polynomials with zero constant terms)**: for `3 < d` and
`ringChar k = 0 ∨ d < ringChar k`, there exist arbitrary polynomials
`z_1, ..., z_n ∈ k(x_1, x_2)[y_1, y_2]` with `constantCoeff (z_m) = 0` realizing
`(x_1^d + x_2^d)(y_1^d + y_2^d) = z_1^d + ... + z_n^d` if and only if `3 < n`. -/
theorem product_sum_powers_two_polynomial_iff_of_constantCoeff_eq_zero {k : Type*}
    [Field k] {n d : ℕ} (hd : 3 < d) (hchar : ringChar k = 0 ∨ d < ringChar k) :
    (∃ z : Fin n → MvPolynomial (Fin 2) (FractionRing (MvPolynomial (Fin 2) k)),
        (∀ m : Fin n, constantCoeff (z m) = 0) ∧
        C (algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k))
            (X 0 ^ d + X 1 ^ d)) *
          (X 0 ^ d + X 1 ^ d) =
        ∑ m : Fin n, z m ^ d) ↔ 3 < n := by
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz0, heq⟩
    have heq1 := sum_homogeneousComponent_one_pow_eq_of_constantCoeff_eq_zero (by omega)
      (isHomogeneous_C_algebraMap_two_pow k d) hz0 heq
    exact (product_sum_powers_two_iff_three_lt hd hchar).mp
      ⟨fun m ↦ homogeneousComponent 1 (z m), fun m ↦ homogeneousComponent_isHomogeneous 1 (z m),
        heq1⟩
  · intro hn3
    obtain ⟨z, hz_hom, heq⟩ := (product_sum_powers_two_iff_three_lt hd hchar).mpr hn3
    exact ⟨z, fun m ↦ (hz_hom m).constantCoeff_eq_zero (by decide), heq⟩

/-- **Remark following `\label{22n}` (affine-linear polynomials)**: for `3 < d` and
`ringChar k = 0 ∨ d < ringChar k`, there exist affine-linear polynomials
`z_1, ..., z_n ∈ k(x_1, x_2)[y_1, y_2]` (`totalDegree ≤ 1`) realizing
`(x_1^d + x_2^d)(y_1^d + y_2^d) = z_1^d + ... + z_n^d` if and only if `3 < n`. -/
theorem product_sum_powers_two_polynomial_iff_of_totalDegree_le_one {k : Type*} [Field k]
    {n d : ℕ} (hd : 3 < d) (hchar : ringChar k = 0 ∨ d < ringChar k) :
    (∃ z : Fin n → MvPolynomial (Fin 2) (FractionRing (MvPolynomial (Fin 2) k)),
        (∀ m : Fin n, (z m).totalDegree ≤ 1) ∧
        C (algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k))
            (X 0 ^ d + X 1 ^ d)) *
          (X 0 ^ d + X 1 ^ d) =
        ∑ m : Fin n, z m ^ d) ↔ 3 < n := by
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz_deg, heq⟩
    have heq1 := sum_homogeneousComponent_one_pow_eq_of_totalDegree_le_one
      (isHomogeneous_C_algebraMap_two_pow k d) hz_deg heq
    exact (product_sum_powers_two_iff_three_lt hd hchar).mp
      ⟨fun m ↦ homogeneousComponent 1 (z m), fun m ↦ homogeneousComponent_isHomogeneous 1 (z m),
        heq1⟩
  · intro hn3
    obtain ⟨z, hz_hom, heq⟩ := (product_sum_powers_two_iff_three_lt hd hchar).mpr hn3
    exact ⟨z, fun m ↦ (hz_hom m).totalDegree_le, heq⟩

/-- **Remark following `\label{22n}` (even degree over ordered fields)**: over a linearly ordered
field `k` (`[Field k] [LinearOrder k] [IsStrictOrderedRing k]`), for `3 < d` and `Even d`, there
exist arbitrary polynomials `z_1, ..., z_n ∈ k(x_1, x_2)[y_1, y_2]` realizing
`(x_1^d + x_2^d)(y_1^d + y_2^d) = z_1^d + ... + z_n^d` if and only if `3 < n`. -/
theorem product_sum_powers_two_polynomial_iff_of_even {k : Type*} [Field k] [LinearOrder k]
    [IsStrictOrderedRing k] {n d : ℕ} (hd : 3 < d) (heven : Even d) :
    (∃ z : Fin n → MvPolynomial (Fin 2) (FractionRing (MvPolynomial (Fin 2) k)),
        C (algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k))
            (X 0 ^ d + X 1 ^ d)) *
          (X 0 ^ d + X 1 ^ d) =
        ∑ m : Fin n, z m ^ d) ↔ 3 < n := by
  have hchar : ringChar k = 0 ∨ d < ringChar k := Or.inl ringChar.eq_zero
  refine ⟨?_, ?_⟩
  · rintro ⟨z, heq⟩
    have hz0 := constantCoeff_eq_zero_of_sum_pow_eq_of_even (by omega) heven
      (isHomogeneous_C_algebraMap_two_pow k d) heq
    exact (product_sum_powers_two_polynomial_iff_of_constantCoeff_eq_zero hd hchar).mp
      ⟨z, hz0, heq⟩
  · intro hn3
    obtain ⟨z, _, heq⟩ :=
      (product_sum_powers_two_polynomial_iff_of_constantCoeff_eq_zero hd hchar).mpr hn3
    exact ⟨z, heq⟩

/-- **Becker's conjecture (`r = s = 2`, `d > 3`, zero constant terms)**: if
`(x_1^d + x_2^d)(y_1^d + y_2^d) = z_1^d + ... + z_n^d` with `z_m ∈ k(x)[y]` having
`constantCoeff (z_m) = 0`, `3 < d`, and `ringChar k = 0 ∨ d < ringChar k`, then `2 * 2 ≤ n`. -/
theorem becker_two_two_of_constantCoeff_eq_zero {k : Type*} [Field k] {n d : ℕ} (hd : 3 < d)
    (hchar : ringChar k = 0 ∨ d < ringChar k)
    {z : Fin n → MvPolynomial (Fin 2) (FractionRing (MvPolynomial (Fin 2) k))}
    (hz0 : ∀ m : Fin n, constantCoeff (z m) = 0)
    (heq :
      C (algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k))
          (∑ i : Fin 2, X i ^ d)) *
        (∑ j : Fin 2, X j ^ d) =
      ∑ m : Fin n, z m ^ d) :
    2 * 2 ≤ n := by
  have hlt :=
    (product_sum_powers_two_polynomial_iff_of_constantCoeff_eq_zero hd hchar).mp
      ⟨z, hz0, by simpa only [Fin.sum_univ_two] using heq⟩
  omega

/-- **Becker's conjecture (`r = s = 2`, `d > 3`, affine-linear polynomials)**: if
`(x_1^d + x_2^d)(y_1^d + y_2^d) = z_1^d + ... + z_n^d` with `z_m ∈ k(x)[y]` having
`(z m).totalDegree ≤ 1`, `3 < d`, and `ringChar k = 0 ∨ d < ringChar k`, then `2 * 2 ≤ n`. -/
theorem becker_two_two_of_totalDegree_le_one {k : Type*} [Field k] {n d : ℕ} (hd : 3 < d)
    (hchar : ringChar k = 0 ∨ d < ringChar k)
    {z : Fin n → MvPolynomial (Fin 2) (FractionRing (MvPolynomial (Fin 2) k))}
    (hz_deg : ∀ m : Fin n, (z m).totalDegree ≤ 1)
    (heq :
      C (algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k))
          (∑ i : Fin 2, X i ^ d)) *
        (∑ j : Fin 2, X j ^ d) =
      ∑ m : Fin n, z m ^ d) :
    2 * 2 ≤ n := by
  have hlt :=
    (product_sum_powers_two_polynomial_iff_of_totalDegree_le_one hd hchar).mp
      ⟨z, hz_deg, by simpa only [Fin.sum_univ_two] using heq⟩
  omega

/-- **Becker's conjecture (`r = s = 2`, `d > 3`, even degree over ordered fields)**: over a
linearly ordered field `k`, if `(x_1^d + x_2^d)(y_1^d + y_2^d) = z_1^d + ... + z_n^d` for
arbitrary polynomials `z_m ∈ k(x)[y]` with `3 < d` and `Even d`, then `2 * 2 ≤ n`. -/
theorem becker_two_two_of_even {k : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
    {n d : ℕ} (hd : 3 < d) (heven : Even d)
    {z : Fin n → MvPolynomial (Fin 2) (FractionRing (MvPolynomial (Fin 2) k))}
    (heq :
      C (algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k))
          (∑ i : Fin 2, X i ^ d)) *
        (∑ j : Fin 2, X j ^ d) =
      ∑ m : Fin n, z m ^ d) :
    2 * 2 ≤ n := by
  have hlt :=
    (product_sum_powers_two_polynomial_iff_of_even hd heven).mp
      ⟨z, by simpa only [Fin.sum_univ_two] using heq⟩
  omega

end SuccImpossibleAndTwoVars

/-! ### 4. Joint Non-Vacuity Witnesses over `ℚ` -/

section Witnesses

/-- **Joint non-vacuity witness for Proposition `\label{pc}`**: over `ℚ`, the diagonal cubic
`X 0 ^ 3 + X 1 ^ 3 : MvPolynomial (Fin 2) ℚ` satisfies all hypotheses of
`harrisonCenter_structure_proposition` and admits a `ℚ`-algebra isomorphism
`Z(f) ≃ₐ[ℚ] (Fin 2 → ℚ)`. -/
theorem exists_harrisonCenter_structure_witness_rat :
    let f : MvPolynomial (Fin 2) ℚ := ∑ i : Fin 2, C (1 : ℚ) * X i ^ 3
    let hchar : ringChar ℚ = 0 ∨ 3 < ringChar ℚ := Or.inl ringChar.eq_zero
    let hf : f.IsHomogeneous 3 := isHomogeneous_sum_C_mul_X_pow 3 (fun _ : Fin 2 ↦ (1 : ℚ))
    f.IsNondegenerateForm ∧
      Nonempty
        (harrisonCenter (by decide : 3 ≤ 3) (isUnit_factorial_iff_ringChar.mpr hchar) hf ≃ₐ[ℚ]
          (Fin 2 → ℚ)) := by
  intro f hchar hf
  have hnd : f.IsNondegenerateForm :=
    isNondegenerateForm_sum_C_mul_X_pow (by decide) hchar (fun _ ↦ one_ne_zero)
  refine ⟨hnd, ?_⟩
  exact (harrisonCenter_structure_proposition (by decide) hchar hf hnd).2.2.2.2.mp
    (isDiagonalizableForm_sum_C_mul_X_pow 3 (fun _ : Fin 2 ↦ (1 : ℚ)))

/-- **Joint non-vacuity witness for Theorem `\label{mt1}`**: over `ℚ` with `(r, n, d) = (1, 2, 3)`,
the positive branch holds with an explicit linear-form solution, while `(r, n, d) = (2, 2, 3)`
is ruled out. -/
theorem exists_product_sum_powers_witness_rat :
    (∃ z : Fin 2 → MvPolynomial (Fin 2) (FractionRing (MvPolynomial (Fin 1) ℚ)),
        (∀ j : Fin 2, (z j).IsHomogeneous 1) ∧
        C (algebraMap (MvPolynomial (Fin 1) ℚ) (FractionRing (MvPolynomial (Fin 1) ℚ))
            (∑ i : Fin 1, X i ^ 3)) *
          (∑ j : Fin 2, X j ^ 3) =
        ∑ j : Fin 2, z j ^ 3) ∧
      ¬ ∃ z : Fin 2 → MvPolynomial (Fin 2) (FractionRing (MvPolynomial (Fin 2) ℚ)),
          (∀ j : Fin 2, (z j).IsHomogeneous 1) ∧
          C (algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
              (∑ i : Fin 2, X i ^ 3)) *
            (∑ j : Fin 2, X j ^ 3) =
          ∑ j : Fin 2, z j ^ 3 := by
  have hchar : ringChar ℚ = 0 ∨ 3 < ringChar ℚ := Or.inl ringChar.eq_zero
  refine ⟨(product_sum_powers_iff_eq_one (by decide : 1 ≤ 1) (by decide : 1 ≤ 2)
    (by decide : 2 < 3) hchar).mpr rfl, fun h ↦ ?_⟩
  have h21 := (product_sum_powers_iff_eq_one (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)
    (by decide : 2 < 3) hchar).mp h
  omega

/-- **Joint non-vacuity witness for Corollary `\label{22n}`**: over `ℚ` with `d = 4`, an explicit
`4`-term linear-form identity exists for `(x_1^4 + x_2^4)(y_1^4 + y_2^4)`, whereas no `3`-term
identity exists. -/
theorem exists_product_sum_powers_two_witness_rat :
    (∃ z : Fin 4 → MvPolynomial (Fin 2) (FractionRing (MvPolynomial (Fin 2) ℚ)),
        (∀ m : Fin 4, (z m).IsHomogeneous 1) ∧
        C (algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
            (X 0 ^ 4 + X 1 ^ 4)) *
          (X 0 ^ 4 + X 1 ^ 4) =
        ∑ m : Fin 4, z m ^ 4) ∧
      ¬ ∃ z : Fin 3 → MvPolynomial (Fin 2) (FractionRing (MvPolynomial (Fin 2) ℚ)),
          (∀ m : Fin 3, (z m).IsHomogeneous 1) ∧
          C (algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
              (X 0 ^ 4 + X 1 ^ 4)) *
            (X 0 ^ 4 + X 1 ^ 4) =
          ∑ m : Fin 3, z m ^ 4 := by
  have hchar : ringChar ℚ = 0 ∨ 4 < ringChar ℚ := Or.inl ringChar.eq_zero
  refine ⟨(product_sum_powers_two_iff_three_lt (by decide : 3 < 4) hchar).mpr (by decide),
    fun h ↦ ?_⟩
  have hlt := (product_sum_powers_two_iff_three_lt (by decide : 3 < 4) hchar).mp h
  omega

/-- **Joint non-vacuity witness for the Remark following `\label{22n}`**: over `ℚ` with `d = 4`,
an explicit `4`-term polynomial identity exists for `(x_1^4 + x_2^4)(y_1^4 + y_2^4)`, whereas no
arbitrary `3`-term polynomial identity in `ℚ(x_1, x_2)[y_1, y_2]` exists. -/
theorem exists_product_sum_powers_two_polynomial_witness_rat :
    (∃ z : Fin 4 → MvPolynomial (Fin 2) (FractionRing (MvPolynomial (Fin 2) ℚ)),
        C (algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
            (X 0 ^ 4 + X 1 ^ 4)) *
          (X 0 ^ 4 + X 1 ^ 4) =
        ∑ m : Fin 4, z m ^ 4) ∧
      ¬ ∃ z : Fin 3 → MvPolynomial (Fin 2) (FractionRing (MvPolynomial (Fin 2) ℚ)),
          C (algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
              (X 0 ^ 4 + X 1 ^ 4)) *
            (X 0 ^ 4 + X 1 ^ 4) =
          ∑ m : Fin 3, z m ^ 4 := by
  refine ⟨(product_sum_powers_two_polynomial_iff_of_even (by decide : 3 < 4)
    (by decide : Even 4)).mpr (by decide), fun h ↦ ?_⟩
  have hlt := (product_sum_powers_two_polynomial_iff_of_even (by decide : 3 < 4)
    (by decide : Even 4)).mp h
  omega

end Witnesses

end Papers.arxiv_2210_03401
