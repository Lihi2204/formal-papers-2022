module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Panja, Sachchidanand Prasad, "The
   image of polynomials and Waring type problems on upper triangular matrix algebras",
   arXiv:2206.08827, https://arxiv.org/abs/2206.08827, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.04.027. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08827.MultiIndexFour
public import Papers.arxiv_2206_08827.MainImage
public import Papers.arxiv_2206_08827.ZariskiDensity

/-!
# Classification of Polynomial Images on `T_4(K)` and `T_3(K)`

Formalization of the complete order-based classification of images of zero-constant-term
noncommutative polynomials on `T_4(K)` (`sec_proof_for_4.tex`,
lines 314–910) and `T_3(K)` (`sec_intro.tex`, lines 84–94) for *The image of polynomials and
Waring type problems on upper triangular matrix algebras* (Saikat Panja and Sachchidanand
Prasad, `arXiv:2206.08827`), strictly inside `namespace Papers.arxiv_2206_08827` under
standard Lean axioms:

1. **Order-`2` image on `T_4(K)` over infinite fields**:
   `polyImage_four_eq_upperTriangularFilter_one_of_hasPolyOrder_two` proves
   `p(T_4(K)) = T_4(K)^{(1)}` for every zero-constant-term polynomial `p` of order `2` over an
   infinite field `K`, following the two-subcase (`i₀ = j₀` vs. `i₀ ≠ j₀` with all `p_{ii} = 0`)
   and `x_{0,2} ≠ 0` / `x_{0,2} = 0` explicit preimage construction in `sec_proof_for_4.tex`.
2. **Complete `T_4(K)` classification**: `image_upperTriangular_four_of_hasPolyOrder` combines
   the order `≥ 4`, `3`, `2`, `1`, and `0` cases over every algebraically closed field `K`.
3. **Complete `T_3(K)` classification**: `image_upperTriangular_three_of_hasPolyOrder` combines
   the order `≥ 3`, `2`, `1`, and `0` cases over every algebraically closed field `K`.

## Main declarations

- `Papers.arxiv_2206_08827.polyImage_four_eq_upperTriangularFilter_one_of_hasPolyOrder_two`
- `Papers.arxiv_2206_08827.image_upperTriangular_four_of_hasPolyOrder`
- `Papers.arxiv_2206_08827.image_upperTriangular_three_of_hasPolyOrder`

## Source correspondence

- `sec_proof_for_4.tex` (`\label{thm:mainThmFor_n=4}`, part (iii), lines 455–780):
  `polyImage_four_eq_upperTriangularFilter_one_of_hasPolyOrder_two`.
- `sec_proof_for_4.tex` (`\label{thm:mainThmFor_n=4}`, parts (i)–(v), lines 314–910):
  `image_upperTriangular_four_of_hasPolyOrder`.
- `sec_intro.tex` (Theorem 3.1 of `[WaZhLu22]`, lines 84–94):
  `image_upperTriangular_three_of_hasPolyOrder`.
-/

public section

namespace Papers.arxiv_2206_08827

open FreeAlgebra

/-! ### 1. Explicit `4 × 4` upper-triangular preimage builders and entry evaluations -/

section OrderTwoFourHelpers

private lemma eq_of_mem_upperTriangularFilter_four_one {K : Type*} [CommRing K]
    {A B : UpperTriangularAlg K 4}
    (hA : A ∈ Matrix.upperTriangularFilter K 4 1)
    (hB : B ∈ Matrix.upperTriangularFilter K 4 1)
    (h02 : (A : Matrix (Fin 4) (Fin 4) K) 0 2 = (B : Matrix (Fin 4) (Fin 4) K) 0 2)
    (h13 : (A : Matrix (Fin 4) (Fin 4) K) 1 3 = (B : Matrix (Fin 4) (Fin 4) K) 1 3)
    (h03 : (A : Matrix (Fin 4) (Fin 4) K) 0 3 = (B : Matrix (Fin 4) (Fin 4) K) 0 3) :
    A = B := by
  have hA0 := Matrix.mem_upperTriangularFilter_iff.mp hA
  have hB0 := Matrix.mem_upperTriangularFilter_iff.mp hB
  apply Subtype.ext
  ext α β
  fin_cases α <;> fin_cases β <;>
    first
    | exact h02
    | exact h13
    | exact h03
    | exact (hA0 _ _ (by decide)).trans (hB0 _ _ (by decide)).symm

private lemma lift_four_apply_02_of_satisfiesPoly_two {K : Type*} [CommRing K] {n : ℕ}
    {p : FreeAlgebra K (Fin n)} (hp : HasZeroConstTerm p)
    (hsat : Algebra.SatisfiesPoly K (UpperTriangularAlg K 2) p)
    (u : Fin n → UpperTriangularAlg K 4) :
    (FreeAlgebra.lift K u p : Matrix (Fin 4) (Fin 4) K) 0 2 =
      ∑ i : Fin n, ∑ j : Fin n,
        MvPolynomial.eval
          (Function.uncurry ![diagVec u 0, diagVec u 1, diagVec u 2]) (mipPoly p ![i, j]) *
          ((u i : Matrix (Fin 4) (Fin 4) K) 0 1 * (u j : Matrix (Fin 4) (Fin 4) K) 1 2) := by
  rw [lift_four_apply_02, Finset.sum_eq_zero (fun i _ ↦ by
    rw [eval_mipPoly_eq_zero_of_satisfiesPoly hp hsat (by decide) ![i], zero_mul]), zero_add]

private lemma lift_four_apply_13_of_satisfiesPoly_two {K : Type*} [CommRing K] {n : ℕ}
    {p : FreeAlgebra K (Fin n)} (hp : HasZeroConstTerm p)
    (hsat : Algebra.SatisfiesPoly K (UpperTriangularAlg K 2) p)
    (u : Fin n → UpperTriangularAlg K 4) :
    (FreeAlgebra.lift K u p : Matrix (Fin 4) (Fin 4) K) 1 3 =
      ∑ i : Fin n, ∑ j : Fin n,
        MvPolynomial.eval
          (Function.uncurry ![diagVec u 1, diagVec u 2, diagVec u 3]) (mipPoly p ![i, j]) *
          ((u i : Matrix (Fin 4) (Fin 4) K) 1 2 * (u j : Matrix (Fin 4) (Fin 4) K) 2 3) := by
  rw [lift_four_apply_13, Finset.sum_eq_zero (fun i _ ↦ by
    rw [eval_mipPoly_eq_zero_of_satisfiesPoly hp hsat (by decide) ![i], zero_mul]), zero_add]

private lemma lift_four_apply_03_of_satisfiesPoly_two {K : Type*} [CommRing K] {n : ℕ}
    {p : FreeAlgebra K (Fin n)} (hp : HasZeroConstTerm p)
    (hsat : Algebra.SatisfiesPoly K (UpperTriangularAlg K 2) p)
    (u : Fin n → UpperTriangularAlg K 4) :
    (FreeAlgebra.lift K u p : Matrix (Fin 4) (Fin 4) K) 0 3 =
      (∑ i : Fin n, ∑ j : Fin n,
        MvPolynomial.eval
          (Function.uncurry ![diagVec u 0, diagVec u 1, diagVec u 3]) (mipPoly p ![i, j]) *
          ((u i : Matrix (Fin 4) (Fin 4) K) 0 1 * (u j : Matrix (Fin 4) (Fin 4) K) 1 3)) +
      (∑ i : Fin n, ∑ j : Fin n,
        MvPolynomial.eval
          (Function.uncurry ![diagVec u 0, diagVec u 2, diagVec u 3]) (mipPoly p ![i, j]) *
          ((u i : Matrix (Fin 4) (Fin 4) K) 0 2 * (u j : Matrix (Fin 4) (Fin 4) K) 2 3)) +
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        MvPolynomial.eval
          (Function.uncurry ![diagVec u 0, diagVec u 1, diagVec u 2, diagVec u 3])
          (mipPoly p ![i, j, k]) *
          ((u i : Matrix (Fin 4) (Fin 4) K) 0 1 *
           (u j : Matrix (Fin 4) (Fin 4) K) 1 2 *
           (u k : Matrix (Fin 4) (Fin 4) K) 2 3) := by
  rw [lift_four_apply_03, Finset.sum_eq_zero (fun i _ ↦ by
    rw [eval_mipPoly_eq_zero_of_satisfiesPoly hp hsat (by decide) ![i], zero_mul]), zero_add]

private lemma sum_pair_eq_single {R : Type*} [AddCommMonoid R] {n : ℕ}
    (i₀ j₀ : Fin n) (f : Fin n → Fin n → R)
    (hi : ∀ i j, i ≠ i₀ → f i j = 0) (hj : ∀ j, j ≠ j₀ → f i₀ j = 0) :
    ∑ i : Fin n, ∑ j : Fin n, f i j = f i₀ j₀ := by
  rw [Finset.sum_eq_single i₀, Finset.sum_eq_single j₀]
  · intro j _ hne; exact hj j hne
  · intro h; exact absurd (Finset.mem_univ j₀) h
  · intro i _ hne; exact Finset.sum_eq_zero fun j _ ↦ hi i j hne
  · intro h; exact absurd (Finset.mem_univ i₀) h

private lemma sum_eq_add_of_pair {R : Type*} [AddCommMonoid R] {n : ℕ}
    {i₀ j₀ : Fin n} (hne : i₀ ≠ j₀) (f : Fin n → R)
    (hzero : ∀ i, i ≠ i₀ → i ≠ j₀ → f i = 0) :
    ∑ i : Fin n, f i = f i₀ + f j₀ := by
  rw [← Finset.sum_subset (Finset.subset_univ ({i₀, j₀} : Finset (Fin n)))]
  · exact Finset.sum_pair hne
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact hzero i hi.1 hi.2

/-- Build a `4 × 4` upper-triangular matrix with diagonal `d`, strictly upper entries
`e01, e02, e12, e13, e23`, and `(0, 3)` entry `0`. -/
private def mkUpperFour {R : Type*} [CommSemiring R]
    (d : Fin 4 → R) (e01 e02 e12 e13 e23 : R) : UpperTriangularAlg R 4 :=
  ⟨Matrix.of fun a b ↦
    if a = b then d a
    else if a = 0 ∧ b = 1 then e01
    else if a = 0 ∧ b = 2 then e02
    else if a = 1 ∧ b = 2 then e12
    else if a = 1 ∧ b = 3 then e13
    else if a = 2 ∧ b = 3 then e23
    else 0, by
    intro a b hab
    change b < a at hab
    fin_cases a <;> fin_cases b <;> simp_all⟩

/-- `n`-tuple in `T_4(R)` with diagonals `(a', b', c', d')`, strictly upper entries
`(e01, e02, e12, e13, e23)` at coordinate `i₀`, and diagonal matrices elsewhere. -/
private def oneActiveFour {R : Type*} [CommSemiring R] {n : ℕ}
    (a' b' c' d' : Fin n → R) (i₀ : Fin n) (e01 e02 e12 e13 e23 : R) :
    Fin n → UpperTriangularAlg R 4 :=
  fun i ↦
    if i = i₀ then mkUpperFour ![a' i, b' i, c' i, d' i] e01 e02 e12 e13 e23
    else mkUpperFour ![a' i, b' i, c' i, d' i] 0 0 0 0 0

section OneActiveEntries

variable {R : Type*} [CommSemiring R] {n : ℕ} (a' b' c' d' : Fin n → R)
  (i₀ : Fin n) (e01 e02 e12 e13 e23 : R)

private lemma diagVec_oneActiveFour (α : Fin 4) :
    diagVec (oneActiveFour a' b' c' d' i₀ e01 e02 e12 e13 e23) α = ![a', b', c', d'] α := by
  funext i; rw [diagVec_apply]; dsimp only [oneActiveFour]
  split_ifs <;> simp only [mkUpperFour, Matrix.of_apply, ↓reduceIte] <;> fin_cases α <;> rfl

private lemma oneActiveFour_apply_01 (i : Fin n) :
    (oneActiveFour a' b' c' d' i₀ e01 e02 e12 e13 e23 i : Matrix (Fin 4) (Fin 4) R) 0 1 =
      if i = i₀ then e01 else 0 := by
  dsimp only [oneActiveFour]; split_ifs <;> simp [mkUpperFour]

private lemma oneActiveFour_apply_02 (i : Fin n) :
    (oneActiveFour a' b' c' d' i₀ e01 e02 e12 e13 e23 i : Matrix (Fin 4) (Fin 4) R) 0 2 =
      if i = i₀ then e02 else 0 := by
  dsimp only [oneActiveFour]; split_ifs <;> simp [mkUpperFour]

private lemma oneActiveFour_apply_12 (i : Fin n) :
    (oneActiveFour a' b' c' d' i₀ e01 e02 e12 e13 e23 i : Matrix (Fin 4) (Fin 4) R) 1 2 =
      if i = i₀ then e12 else 0 := by
  dsimp only [oneActiveFour]; split_ifs <;> simp [mkUpperFour]

private lemma oneActiveFour_apply_13 (i : Fin n) :
    (oneActiveFour a' b' c' d' i₀ e01 e02 e12 e13 e23 i : Matrix (Fin 4) (Fin 4) R) 1 3 =
      if i = i₀ then e13 else 0 := by
  dsimp only [oneActiveFour]; split_ifs <;> simp [mkUpperFour]

private lemma oneActiveFour_apply_23 (i : Fin n) :
    (oneActiveFour a' b' c' d' i₀ e01 e02 e12 e13 e23 i : Matrix (Fin 4) (Fin 4) R) 2 3 =
      if i = i₀ then e23 else 0 := by
  dsimp only [oneActiveFour]; split_ifs <;> simp [mkUpperFour]

end OneActiveEntries

private lemma lift_oneActiveFour_apply_02 {K : Type*} [CommRing K] {n : ℕ}
    {p : FreeAlgebra K (Fin n)} (hp : HasZeroConstTerm p)
    (hsat : Algebra.SatisfiesPoly K (UpperTriangularAlg K 2) p)
    (a' b' c' d' : Fin n → K) (i₀ : Fin n) (e01 e02 e12 e13 e23 : K) :
    (FreeAlgebra.lift K (oneActiveFour a' b' c' d' i₀ e01 e02 e12 e13 e23) p :
        Matrix (Fin 4) (Fin 4) K) 0 2 =
      MvPolynomial.eval (Function.uncurry ![a', b', c']) (mipPoly p ![i₀, i₀]) * (e01 * e12) := by
  rw [lift_four_apply_02_of_satisfiesPoly_two hp hsat]
  simp only [diagVec_oneActiveFour, oneActiveFour_apply_01, oneActiveFour_apply_12,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [sum_pair_eq_single i₀ i₀]
  · simp
  · intro _ _ hi; simp [hi]
  · intro _ hj; simp [hj]

private lemma lift_oneActiveFour_apply_13 {K : Type*} [CommRing K] {n : ℕ}
    {p : FreeAlgebra K (Fin n)} (hp : HasZeroConstTerm p)
    (hsat : Algebra.SatisfiesPoly K (UpperTriangularAlg K 2) p)
    (a' b' c' d' : Fin n → K) (i₀ : Fin n) (e01 e02 e12 e13 e23 : K) :
    (FreeAlgebra.lift K (oneActiveFour a' b' c' d' i₀ e01 e02 e12 e13 e23) p :
        Matrix (Fin 4) (Fin 4) K) 1 3 =
      MvPolynomial.eval (Function.uncurry ![b', c', d']) (mipPoly p ![i₀, i₀]) * (e12 * e23) := by
  rw [lift_four_apply_13_of_satisfiesPoly_two hp hsat]
  simp only [diagVec_oneActiveFour, oneActiveFour_apply_12, oneActiveFour_apply_23,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [sum_pair_eq_single i₀ i₀]
  · simp
  · intro _ _ hi; simp [hi]
  · intro _ hj; simp [hj]

private lemma lift_oneActiveFour_apply_03 {K : Type*} [CommRing K] {n : ℕ}
    {p : FreeAlgebra K (Fin n)} (hp : HasZeroConstTerm p)
    (hsat : Algebra.SatisfiesPoly K (UpperTriangularAlg K 2) p)
    (a' b' c' d' : Fin n → K) (i₀ : Fin n) (e01 e02 e12 e13 e23 : K) :
    (FreeAlgebra.lift K (oneActiveFour a' b' c' d' i₀ e01 e02 e12 e13 e23) p :
        Matrix (Fin 4) (Fin 4) K) 0 3 =
      MvPolynomial.eval (Function.uncurry ![a', b', d']) (mipPoly p ![i₀, i₀]) * (e01 * e13) +
      MvPolynomial.eval (Function.uncurry ![a', c', d']) (mipPoly p ![i₀, i₀]) * (e02 * e23) +
      MvPolynomial.eval (Function.uncurry ![a', b', c', d']) (mipPoly p ![i₀, i₀, i₀]) *
        (e01 * e12 * e23) := by
  rw [lift_four_apply_03_of_satisfiesPoly_two hp hsat]
  simp only [diagVec_oneActiveFour, oneActiveFour_apply_01, oneActiveFour_apply_02,
    oneActiveFour_apply_12, oneActiveFour_apply_13, oneActiveFour_apply_23,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  congr 1
  · congr 1
    · rw [sum_pair_eq_single i₀ i₀]
      · simp
      · intro _ _ hi; simp [hi]
      · intro _ hj; simp [hj]
    · rw [sum_pair_eq_single i₀ i₀]
      · simp
      · intro _ _ hi; simp [hi]
      · intro _ hj; simp [hj]
  · rw [Finset.sum_eq_single i₀]
    · rw [sum_pair_eq_single i₀ i₀]
      · simp
      · intro _ _ hj; simp [hj]
      · intro _ hk; simp [hk]
    · intro _ _ hi
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi]
    · intro h; exact absurd (Finset.mem_univ i₀) h

/-- `n`-tuple in `T_4(R)` with diagonals `(a', b', c', d')`, strictly upper entries
`(e01, e02, e12, 0, 0)` at `i₀`, `(0, 0, f12, f13, f23)` at `j₀` (assumed distinct from `i₀`),
and diagonal matrices elsewhere. -/
private def twoActiveFour {R : Type*} [CommSemiring R] {n : ℕ}
    (a' b' c' d' : Fin n → R) (i₀ j₀ : Fin n) (e01 e02 e12 f12 f13 f23 : R) :
    Fin n → UpperTriangularAlg R 4 :=
  fun i ↦
    if i = i₀ then mkUpperFour ![a' i, b' i, c' i, d' i] e01 e02 e12 0 0
    else if i = j₀ then mkUpperFour ![a' i, b' i, c' i, d' i] 0 0 f12 f13 f23
    else mkUpperFour ![a' i, b' i, c' i, d' i] 0 0 0 0 0

section TwoActiveEntries

variable {R : Type*} [CommSemiring R] {n : ℕ} (a' b' c' d' : Fin n → R)
  (i₀ j₀ : Fin n) (e01 e02 e12 f12 f13 f23 : R)

private lemma diagVec_twoActiveFour (α : Fin 4) :
    diagVec (twoActiveFour a' b' c' d' i₀ j₀ e01 e02 e12 f12 f13 f23) α =
      ![a', b', c', d'] α := by
  funext i; rw [diagVec_apply]; dsimp only [twoActiveFour]
  split_ifs <;> simp only [mkUpperFour, Matrix.of_apply, ↓reduceIte] <;> fin_cases α <;> rfl

private lemma twoActiveFour_apply_01 (i : Fin n) :
    (twoActiveFour a' b' c' d' i₀ j₀ e01 e02 e12 f12 f13 f23 i : Matrix (Fin 4) (Fin 4) R) 0 1 =
      if i = i₀ then e01 else 0 := by
  dsimp only [twoActiveFour]; split_ifs <;> simp [mkUpperFour]

private lemma twoActiveFour_apply_02 (i : Fin n) :
    (twoActiveFour a' b' c' d' i₀ j₀ e01 e02 e12 f12 f13 f23 i : Matrix (Fin 4) (Fin 4) R) 0 2 =
      if i = i₀ then e02 else 0 := by
  dsimp only [twoActiveFour]; split_ifs <;> simp [mkUpperFour]

private lemma twoActiveFour_apply_12 (i : Fin n) :
    (twoActiveFour a' b' c' d' i₀ j₀ e01 e02 e12 f12 f13 f23 i : Matrix (Fin 4) (Fin 4) R) 1 2 =
      if i = i₀ then e12 else if i = j₀ then f12 else 0 := by
  dsimp only [twoActiveFour]; split_ifs <;> simp [mkUpperFour]

end TwoActiveEntries

private lemma twoActiveFour_apply_13 {R : Type*} [CommSemiring R] {n : ℕ}
    {a' b' c' d' : Fin n → R} {i₀ j₀ : Fin n} (hne : i₀ ≠ j₀)
    (e01 e02 e12 f12 f13 f23 : R) (i : Fin n) :
    (twoActiveFour a' b' c' d' i₀ j₀ e01 e02 e12 f12 f13 f23 i : Matrix (Fin 4) (Fin 4) R) 1 3 =
      if i = j₀ then f13 else 0 := by
  dsimp only [twoActiveFour]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) hne
  all_goals simp [mkUpperFour]

private lemma twoActiveFour_apply_23 {R : Type*} [CommSemiring R] {n : ℕ}
    {a' b' c' d' : Fin n → R} {i₀ j₀ : Fin n} (hne : i₀ ≠ j₀)
    (e01 e02 e12 f12 f13 f23 : R) (i : Fin n) :
    (twoActiveFour a' b' c' d' i₀ j₀ e01 e02 e12 f12 f13 f23 i : Matrix (Fin 4) (Fin 4) R) 2 3 =
      if i = j₀ then f23 else 0 := by
  dsimp only [twoActiveFour]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) hne
  all_goals simp [mkUpperFour]

private lemma lift_twoActiveFour_apply_02 {K : Type*} [CommRing K] {n : ℕ}
    {p : FreeAlgebra K (Fin n)} (hp : HasZeroConstTerm p)
    (hsat : Algebra.SatisfiesPoly K (UpperTriangularAlg K 2) p)
    (hii : ∀ (i : Fin n) (v : Fin 3 → Fin n → K),
      MvPolynomial.eval (Function.uncurry v) (mipPoly p ![i, i]) = 0)
    (a' b' c' d' : Fin n → K) {i₀ j₀ : Fin n} (hne : i₀ ≠ j₀)
    (e01 e02 e12 f12 f13 f23 : K) :
    (FreeAlgebra.lift K (twoActiveFour a' b' c' d' i₀ j₀ e01 e02 e12 f12 f13 f23) p :
        Matrix (Fin 4) (Fin 4) K) 0 2 =
      MvPolynomial.eval (Function.uncurry ![a', b', c']) (mipPoly p ![i₀, j₀]) * (e01 * f12) := by
  rw [lift_four_apply_02_of_satisfiesPoly_two hp hsat]
  simp only [diagVec_twoActiveFour, twoActiveFour_apply_01, twoActiveFour_apply_12,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [Finset.sum_eq_single i₀]
  · rw [sum_eq_add_of_pair hne]
    · simp [hii i₀ ![a', b', c'], hne.symm]
    · intro _ hj1 hj2; simp [hj1, hj2]
  · intro _ _ hi; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hi]
  · intro h; exact absurd (Finset.mem_univ i₀) h

private lemma lift_twoActiveFour_apply_13 {K : Type*} [CommRing K] {n : ℕ}
    {p : FreeAlgebra K (Fin n)} (hp : HasZeroConstTerm p)
    (hsat : Algebra.SatisfiesPoly K (UpperTriangularAlg K 2) p)
    (hii : ∀ (i : Fin n) (v : Fin 3 → Fin n → K),
      MvPolynomial.eval (Function.uncurry v) (mipPoly p ![i, i]) = 0)
    (a' b' c' d' : Fin n → K) {i₀ j₀ : Fin n} (hne : i₀ ≠ j₀)
    (e01 e02 e12 f12 f13 f23 : K) :
    (FreeAlgebra.lift K (twoActiveFour a' b' c' d' i₀ j₀ e01 e02 e12 f12 f13 f23) p :
        Matrix (Fin 4) (Fin 4) K) 1 3 =
      MvPolynomial.eval (Function.uncurry ![b', c', d']) (mipPoly p ![i₀, j₀]) * (e12 * f23) := by
  rw [lift_four_apply_13_of_satisfiesPoly_two hp hsat]
  simp only [diagVec_twoActiveFour, twoActiveFour_apply_12, twoActiveFour_apply_23 hne,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_eq_single j₀ (fun _ _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ j₀) h)]
  rw [sum_eq_add_of_pair hne]
  · simp [hii j₀ ![b', c', d']]
  · intro _ hi1 hi2; simp [hi1, hi2]

private lemma lift_twoActiveFour_apply_03 {K : Type*} [CommRing K] {n : ℕ}
    {p : FreeAlgebra K (Fin n)} (hp : HasZeroConstTerm p)
    (hsat : Algebra.SatisfiesPoly K (UpperTriangularAlg K 2) p)
    (a' b' c' d' : Fin n → K) {i₀ j₀ : Fin n} (hne : i₀ ≠ j₀)
    (e01 e02 e12 f12 f13 f23 : K) :
    (FreeAlgebra.lift K (twoActiveFour a' b' c' d' i₀ j₀ e01 e02 e12 f12 f13 f23) p :
        Matrix (Fin 4) (Fin 4) K) 0 3 =
      MvPolynomial.eval (Function.uncurry ![a', b', d']) (mipPoly p ![i₀, j₀]) * (e01 * f13) +
      MvPolynomial.eval (Function.uncurry ![a', c', d']) (mipPoly p ![i₀, j₀]) * (e02 * f23) +
      (MvPolynomial.eval (Function.uncurry ![a', b', c', d']) (mipPoly p ![i₀, i₀, j₀]) *
        (e01 * e12 * f23) +
       MvPolynomial.eval (Function.uncurry ![a', b', c', d']) (mipPoly p ![i₀, j₀, j₀]) *
        (e01 * f12 * f23)) := by
  rw [lift_four_apply_03_of_satisfiesPoly_two hp hsat]
  simp only [diagVec_twoActiveFour, twoActiveFour_apply_01, twoActiveFour_apply_02,
    twoActiveFour_apply_12, twoActiveFour_apply_13 hne, twoActiveFour_apply_23 hne,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  congr 1
  · congr 1
    · rw [sum_pair_eq_single i₀ j₀]
      · simp
      · intro _ _ hi; simp [hi]
      · intro _ hj; simp [hj]
    · rw [sum_pair_eq_single i₀ j₀]
      · simp
      · intro _ _ hi; simp [hi]
      · intro _ hj; simp [hj]
  · rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_eq_single j₀ (fun _ _ hk ↦ by simp [hk])
          (fun h ↦ absurd (Finset.mem_univ j₀) h)]
      rw [sum_eq_add_of_pair hne]
      · simp [hne.symm]
      · intro _ hj1 hj2; simp [hj1, hj2]
    · intro _ _ hi
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi]
    · intro h; exact absurd (Finset.mem_univ i₀) h

end OrderTwoFourHelpers

/-! ### 2. Order-`2` image characterization on `T_4(K)` -/

/-- Over an infinite field `K`, if a zero-constant-term noncommutative polynomial `p` has order
`2`, then `p(T_4(K)) = T_4(K)^{(1)}`. -/
theorem polyImage_four_eq_upperTriangularFilter_one_of_hasPolyOrder_two
    {K : Type*} [Field K] [Infinite K] {n : ℕ} {p : FreeAlgebra K (Fin n)}
    (hp : HasZeroConstTerm p) (hord : HasPolyOrder K p 2) :
    polyImage 4 p =
      (Matrix.upperTriangularFilter K 4 1 : Set (UpperTriangularAlg K 4)) := by
  have hsat : Algebra.SatisfiesPoly K (UpperTriangularAlg K 2) p :=
    hord.satisfiesPoly_of_le hp (by decide) le_rfl
  apply Set.Subset.antisymm
  · exact polyImage_subset_upperTriangularFilter_of_satisfiesPoly hp (by decide) hsat
  · intro X hX
    set x02 : K := (X : Matrix (Fin 4) (Fin 4) K) 0 2
    set x13 : K := (X : Matrix (Fin 4) (Fin 4) K) 1 3
    set x03 : K := (X : Matrix (Fin 4) (Fin 4) K) 0 3
    by_cases hdiag :
        ∃ (i₀ : Fin n) (v : Fin 3 → Fin n → K),
          MvPolynomial.eval (Function.uncurry v) (mipPoly p ![i₀, i₀]) ≠ 0
    · obtain ⟨i₀, v, hv⟩ := hdiag
      have hv_eq : v = ![v 0, v 1, v 2] := funext fun t ↦ by fin_cases t <;> rfl
      rw [hv_eq] at hv
      obtain ⟨a', b', c', d', hlam2, hlam1, hlam4, hlam3⟩ := exists_eval_ne_zero_three hv
      set lam1 : K := MvPolynomial.eval (Function.uncurry ![a', b', d']) (mipPoly p ![i₀, i₀])
      set lam2 : K := MvPolynomial.eval (Function.uncurry ![a', b', c']) (mipPoly p ![i₀, i₀])
      set lam3 : K := MvPolynomial.eval (Function.uncurry ![b', c', d']) (mipPoly p ![i₀, i₀])
      set lam4 : K := MvPolynomial.eval (Function.uncurry ![a', c', d']) (mipPoly p ![i₀, i₀])
      set α : K :=
        MvPolynomial.eval (Function.uncurry ![a', b', c', d']) (mipPoly p ![i₀, i₀, i₀])
      by_cases hx02 : x02 ≠ 0
      · let γ : K := lam1⁻¹ * lam2 * x02⁻¹ * (x03 - α * lam2⁻¹ * lam3⁻¹ * x02 * x13)
        let u := oneActiveFour a' b' c' d' i₀ (lam2⁻¹ * x02) 0 1 γ (lam3⁻¹ * x13)
        refine ⟨u, eq_of_mem_upperTriangularFilter_four_one
          (lift_mem_upperTriangularFilter_of_satisfiesPoly hp (by decide) hsat u) hX ?_ ?_ ?_⟩
        · rw [lift_oneActiveFour_apply_02 hp hsat]
          change lam2 * (lam2⁻¹ * x02 * 1) = x02
          field_simp
        · rw [lift_oneActiveFour_apply_13 hp hsat]
          change lam3 * (1 * (lam3⁻¹ * x13)) = x13
          field_simp
        · rw [lift_oneActiveFour_apply_03 hp hsat]
          change lam1 * (lam2⁻¹ * x02 * γ) + lam4 * (0 * (lam3⁻¹ * x13)) +
            α * (lam2⁻¹ * x02 * 1 * (lam3⁻¹ * x13)) = x03
          dsimp only [γ]
          field_simp
          ring
      · push Not at hx02
        let u := oneActiveFour a' b' c' d' i₀ 0 (lam4⁻¹ * x03) (lam3⁻¹ * x13) 0 1
        refine ⟨u, eq_of_mem_upperTriangularFilter_four_one
          (lift_mem_upperTriangularFilter_of_satisfiesPoly hp (by decide) hsat u) hX ?_ ?_ ?_⟩
        · rw [lift_oneActiveFour_apply_02 hp hsat]
          change lam2 * (0 * (lam3⁻¹ * x13)) = x02
          simp [hx02]
        · rw [lift_oneActiveFour_apply_13 hp hsat]
          change lam3 * (lam3⁻¹ * x13 * 1) = x13
          field_simp
        · rw [lift_oneActiveFour_apply_03 hp hsat]
          change lam1 * (0 * 0) + lam4 * (lam4⁻¹ * x03 * 1) + α * (0 * (lam3⁻¹ * x13) * 1) = x03
          simp only [mul_zero, zero_mul, zero_add, add_zero, mul_one]
          exact mul_inv_cancel_left₀ hlam4 x03
    · push Not at hdiag
      obtain ⟨idx, v, hv⟩ := exists_eval_mipPoly_ne_zero_of_hasPolyOrder hp (by decide) hord
      let i₀ : Fin n := idx 0
      let j₀ : Fin n := idx 1
      have hidx : idx = ![i₀, j₀] := funext fun t ↦ by fin_cases t <;> rfl
      rw [hidx] at hv
      have hne : i₀ ≠ j₀ := by
        intro heq
        rw [heq] at hv
        exact hv (hdiag j₀ v)
      have hv_eq : v = ![v 0, v 1, v 2] := funext fun t ↦ by fin_cases t <;> rfl
      rw [hv_eq] at hv
      obtain ⟨a', b', c', d', hlam2, hlam1, hlam4, hlam3⟩ := exists_eval_ne_zero_three hv
      set lam1 : K := MvPolynomial.eval (Function.uncurry ![a', b', d']) (mipPoly p ![i₀, j₀])
      set lam2 : K := MvPolynomial.eval (Function.uncurry ![a', b', c']) (mipPoly p ![i₀, j₀])
      set lam3 : K := MvPolynomial.eval (Function.uncurry ![b', c', d']) (mipPoly p ![i₀, j₀])
      set lam4 : K := MvPolynomial.eval (Function.uncurry ![a', c', d']) (mipPoly p ![i₀, j₀])
      set α₁ : K :=
        MvPolynomial.eval (Function.uncurry ![a', b', c', d']) (mipPoly p ![i₀, i₀, j₀])
      set α₂ : K :=
        MvPolynomial.eval (Function.uncurry ![a', b', c', d']) (mipPoly p ![i₀, j₀, j₀])
      by_cases hx02 : x02 ≠ 0
      · let β03 : K := (α₁ + α₂) * (lam2⁻¹ * x02 * (lam3⁻¹ * x13))
        let γ : K := lam1⁻¹ * lam2 * x02⁻¹ * (x03 - β03)
        let u := twoActiveFour a' b' c' d' i₀ j₀ (lam2⁻¹ * x02) 0 1 1 γ (lam3⁻¹ * x13)
        refine ⟨u, eq_of_mem_upperTriangularFilter_four_one
          (lift_mem_upperTriangularFilter_of_satisfiesPoly hp (by decide) hsat u) hX ?_ ?_ ?_⟩
        · rw [lift_twoActiveFour_apply_02 hp hsat hdiag _ _ _ _ hne]
          change lam2 * (lam2⁻¹ * x02 * 1) = x02
          field_simp
        · rw [lift_twoActiveFour_apply_13 hp hsat hdiag _ _ _ _ hne]
          change lam3 * (1 * (lam3⁻¹ * x13)) = x13
          field_simp
        · rw [lift_twoActiveFour_apply_03 hp hsat _ _ _ _ hne]
          change lam1 * (lam2⁻¹ * x02 * γ) + lam4 * (0 * (lam3⁻¹ * x13)) +
            (α₁ * (lam2⁻¹ * x02 * 1 * (lam3⁻¹ * x13)) +
              α₂ * (lam2⁻¹ * x02 * 1 * (lam3⁻¹ * x13))) = x03
          dsimp only [γ, β03]
          field_simp
          ring
      · push Not at hx02
        let u := twoActiveFour a' b' c' d' i₀ j₀ 0 (lam4⁻¹ * x03) (lam3⁻¹ * x13) 0 0 1
        refine ⟨u, eq_of_mem_upperTriangularFilter_four_one
          (lift_mem_upperTriangularFilter_of_satisfiesPoly hp (by decide) hsat u) hX ?_ ?_ ?_⟩
        · rw [lift_twoActiveFour_apply_02 hp hsat hdiag _ _ _ _ hne]
          change lam2 * (0 * 0) = x02
          simp [hx02]
        · rw [lift_twoActiveFour_apply_13 hp hsat hdiag _ _ _ _ hne]
          change lam3 * (lam3⁻¹ * x13 * 1) = x13
          field_simp
        · rw [lift_twoActiveFour_apply_03 hp hsat _ _ _ _ hne]
          change lam1 * (0 * 0) + lam4 * (lam4⁻¹ * x03 * 1) +
            (α₁ * (0 * (lam3⁻¹ * x13) * 1) + α₂ * (0 * 0 * 1)) = x03
          simp only [mul_zero, zero_mul, zero_add, add_zero, mul_one]
          exact mul_inv_cancel_left₀ hlam4 x03

/-! ### 3. Complete classifications on `T_4(K)` and `T_3(K)` -/

/-- Complete order-based classification of the image `p(T_4(K))` of a zero-constant-term
noncommutative polynomial `p` over an algebraically closed field `K`. -/
theorem image_upperTriangular_four_of_hasPolyOrder {K : Type*} [Field K] [IsAlgClosed K]
    {n t : ℕ} {p : FreeAlgebra K (Fin n)} (hp : HasZeroConstTerm p)
    (hord : HasPolyOrder K p t) :
    (4 ≤ t → polyImage 4 p = {0}) ∧
    (t = 3 → polyImage 4 p =
      (Matrix.upperTriangularFilter K 4 2 : Set (UpperTriangularAlg K 4))) ∧
    (t = 2 → polyImage 4 p =
      (Matrix.upperTriangularFilter K 4 1 : Set (UpperTriangularAlg K 4))) ∧
    (t = 1 → polyImage 4 p =
      (Matrix.upperTriangularFilter K 4 0 : Set (UpperTriangularAlg K 4))) ∧
    (t = 0 → @Dense (UpperTriangularAlg K 4)
      (Module.zariskiTopology K (UpperTriangularAlg K 4)) (polyImage 4 p)) := by
  refine ⟨fun h ↦ polyImage_eq_singleton_zero_of_le_order hp hord h, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    exact polyImage_eq_upperTriangularFilter_of_hasPolyOrder_sub_one (by decide) hp hord
  · rintro rfl
    exact polyImage_four_eq_upperTriangularFilter_one_of_hasPolyOrder_two hp hord
  · rintro rfl
    exact polyImage_eq_upperTriangularFilter_of_hasPolyOrder_one hp hord
  · rintro rfl
    exact dense_polyImage_of_hasPolyOrder_zero hp hord

/-- Complete order-based classification of the image `p(T_3(K))` of a zero-constant-term
noncommutative polynomial `p` over an algebraically closed field `K`. -/
theorem image_upperTriangular_three_of_hasPolyOrder {K : Type*} [Field K] [IsAlgClosed K]
    {n t : ℕ} {p : FreeAlgebra K (Fin n)} (hp : HasZeroConstTerm p)
    (hord : HasPolyOrder K p t) :
    (3 ≤ t → polyImage 3 p = {0}) ∧
    (t = 2 → polyImage 3 p =
      (Matrix.upperTriangularFilter K 3 1 : Set (UpperTriangularAlg K 3))) ∧
    (t = 1 → polyImage 3 p =
      (Matrix.upperTriangularFilter K 3 0 : Set (UpperTriangularAlg K 3))) ∧
    (t = 0 → @Dense (UpperTriangularAlg K 3)
      (Module.zariskiTopology K (UpperTriangularAlg K 3)) (polyImage 3 p)) := by
  refine ⟨fun h ↦ polyImage_eq_singleton_zero_of_le_order hp hord h, ?_, ?_, ?_⟩
  · rintro rfl
    exact polyImage_eq_upperTriangularFilter_of_hasPolyOrder_sub_one (by decide) hp hord
  · rintro rfl
    exact polyImage_eq_upperTriangularFilter_of_hasPolyOrder_one hp hord
  · rintro rfl
    exact dense_polyImage_of_hasPolyOrder_zero hp hord

end Papers.arxiv_2206_08827
