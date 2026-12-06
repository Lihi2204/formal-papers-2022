module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Teimoori Faal, "On
   Vertically-Recurrent Matrices and Their Algebraic Properties", arXiv:2206.02758,
   https://arxiv.org/abs/2206.02758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02758.VerticallyRecurrent

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.FinCases

/-!
# Matrix Powers of Vertically-Recurrent Matrices and Conjectures on Triangular Arrays

This module formalizes Section 3 and Section 6 of Hossein Teimoori Faal, *On Vertically-Recurrent
Matrices and Their Algebraic Properties* (`arXiv:2206.02758`), establishing the integer-parameter
Pascal power identities, the bilinear recurrence law for products of two-parameter Pascal-like
lower-triangular matrices, closed-form associated sequences and entries for arbitrary powers of
constant-sequence and geometric-sequence vertically-recurrent matrices, a counterexample and
complete characterization for the row-weighted Pascal conjecture, and an affirmative proof that the
Catalan array (along with every Raney $m$-Fuss–Catalan array) is vertically-recurrent.

## Main declarations

- **Powers of Pascal functional matrices**:
  `Papers.arxiv_2206_02758.pascalFunctionalMatrix_nat_eq_pascalMatrix_pow`,
  `Papers.arxiv_2206_02758.vertRecurrentMatrix_nat_pow_eq_pascalMatrix_pow`.
- **Two-term Pascal-like lower-triangular matrices and product recurrence**:
  `Papers.arxiv_2206_02758.IsPascalLikeMatrix`, `isPascalLikeMatrix_def`,
  `isPascalLikeMatrix_iff_fin`, `IsPascalLikeMatrix.isLowerTriangular`,
  `IsPascalLikeMatrix.diag`, `isPascalLikeMatrix_pascalMatrix`,
  `mul_recurrence_of_isPascalLikeMatrix`.
- **Powers of constant-sequence and geometric-sequence vertically-recurrent matrices**:
  `Papers.arxiv_2206_02758.vertRecurrentEntry_const`,
  `Papers.arxiv_2206_02758.vertRecurrentMatrix_const_pow_eq_geomSum`,
  `Papers.arxiv_2206_02758.vertRecurrentMatrix_const_pow_apply`,
  `Papers.arxiv_2206_02758.vertRecurrentMatrix_const_pow`,
  `Papers.arxiv_2206_02758.vertRecurrentMatrix_const_pow_recurrence`,
  `Papers.arxiv_2206_02758.vertRecurrentMatrix_const_pow_recurrence_field`,
  `Papers.arxiv_2206_02758.eq_3_1_literal_counterexample`,
  `Papers.arxiv_2206_02758.vertRecurrentMatrix_geom_pow`,
  `Papers.arxiv_2206_02758.vertRecurrentMatrix_geom_pow_recurrence`.
- **Row-weighted Pascal arrays, counterexample, and complete characterization**:
  `Papers.arxiv_2206_02758.rowWeightedPascalEntry`,
  `Papers.arxiv_2206_02758.rowWeightedPascalMatrix`,
  `Papers.arxiv_2206_02758.isPascalLikeMatrix_rowWeightedPascalMatrix_const`,
  `Papers.arxiv_2206_02758.conjecture63Seq`,
  `Papers.arxiv_2206_02758.conjecture_6_3_counterexample`,
  `Papers.arxiv_2206_02758.conjecture_6_3_counterexample_two`,
  `Papers.arxiv_2206_02758.rowWeightedPascalMatrix_eq_vertRecurrentMatrix_iff`,
  `Papers.arxiv_2206_02758.eq_pascalMatrix_of_rowWeightedPascalMatrix_eq_vertRecurrentMatrix`.
- **Catalan and Fuss–Catalan vertically-recurrent arrays and intended-domain witness**:
  `Papers.arxiv_2206_02758.catalan_entry_eq_vertRecurrentEntry`,
  `Papers.arxiv_2206_02758.catalan_leadPrincipal_eq_vertRecurrentMatrix`,
  `Papers.arxiv_2206_02758.fussCatalan_entry_eq_vertRecurrentEntry`,
  `Papers.arxiv_2206_02758.fussCatalan_leadPrincipal_eq_vertRecurrentMatrix`,
  `Papers.arxiv_2206_02758.catalan_vertRecurrentMatrix_three_int`,
  `Papers.arxiv_2206_02758.powers_intended_domain_witness_rat`.

## Source correspondence

Sections 3 and 6 of `VertRecuMatricesJune2022.tex`
(`arXiv:2206.02758v1`):
- Section 3 introductory Pascal power observation (lines 342–349):
  `pascalFunctionalMatrix_nat_eq_pascalMatrix_pow`,
  `vertRecurrentMatrix_nat_pow_eq_pascalMatrix_pow`.
- Proposition 3.1 and Equation (3.1) (lines 367–389): `vertRecurrentEntry_const`,
  `vertRecurrentMatrix_const_pow_eq_geomSum`, `vertRecurrentMatrix_const_pow_apply`,
  `vertRecurrentMatrix_const_pow`, `vertRecurrentMatrix_const_pow_recurrence`,
  `vertRecurrentMatrix_const_pow_recurrence_field`, `eq_3_1_literal_counterexample`.
- Lemma 3.2 and Equations (3.2)–(3.4) (lines 403–505): `IsPascalLikeMatrix`,
  `isPascalLikeMatrix_iff_fin`, `mul_recurrence_of_isPascalLikeMatrix`.
- Theorem 3.3 and Equation (3.6) (lines 525–544): `vertRecurrentMatrix_geom_pow`,
  `vertRecurrentMatrix_geom_pow_recurrence`.
- Section 6, Equation (6.1) and Conjecture 6.3 (lines 835–861): `rowWeightedPascalEntry`,
  `rowWeightedPascalMatrix`, `conjecture63Seq`, `conjecture_6_3_counterexample`,
  `conjecture_6_3_counterexample_two`, `rowWeightedPascalMatrix_eq_vertRecurrentMatrix_iff`,
  `eq_pascalMatrix_of_rowWeightedPascalMatrix_eq_vertRecurrentMatrix`.
- Section 6, Conjecture 6.4 (lines 866–871): `catalan_entry_eq_vertRecurrentEntry`,
  `catalan_leadPrincipal_eq_vertRecurrentMatrix`, `catalan_vertRecurrentMatrix_three_int`.

## Formalization Notes

Equation (3.1) (`VertRecuMatricesJune2022.tex:377-380`) contains a stray exponent $n$ on the
second coefficient $\left(\frac{\lambda^m - 1}{\lambda - 1}\right)^n$, which fails at
$n = 2, m = 2, \lambda = 2$ (`eq_3_1_literal_counterexample`); the corrected recurrence holds
with exponent $1$ (`vertRecurrentMatrix_const_pow_recurrence` and
`vertRecurrentMatrix_const_pow_recurrence_field`). In the proof display of Theorem 3.3
(`VertRecuMatricesJune2022.tex:536-543`), the second coefficient prints a stray factor of $2$
($(2m)\lambda$ instead of $m\lambda$); the stated power formula and corrected recurrence hold
without that factor (`vertRecurrentMatrix_geom_pow` and
`vertRecurrentMatrix_geom_pow_recurrence`). Conjecture 6.3 (lines 849–861) does not hold in
general: column $0$ of the recursively defined array in Equation (6.1) is identically $1$,
whereas the proposed sequence $\lambda_0 = 1$, $\lambda_i = \prod_{j=i}^n \alpha_j$ yields
column-$0$ entries $\prod_{j=i}^n \alpha_j$, and for $n \ge 2$ with $\alpha = 1, \alpha_m = 2$
the array is not vertically-recurrent for any sequence (`conjecture_6_3_counterexample`,
`conjecture_6_3_counterexample_two`, and `rowWeightedPascalMatrix_eq_vertRecurrentMatrix_iff`).
Conjecture 6.4 (lines 866–871) holds over every commutative ring
(`catalan_leadPrincipal_eq_vertRecurrentMatrix`).
-/

public section

namespace Papers.arxiv_2206_02758

/-! ### 1. Integer Pascal Functional Matrices as Powers of the Pascal Matrix -/

section PascalPowers

variable {R : Type*} [CommSemiring R]

/-- At any natural-number parameter `l`, the Pascal functional matrix `pascalFunctionalMatrix n l`
equals the `l`-th matrix power `pascalMatrix n R ^ l`. -/
theorem pascalFunctionalMatrix_nat_eq_pascalMatrix_pow (n l : ℕ) :
    pascalFunctionalMatrix n (l : R) = pascalMatrix n R ^ l := by
  rw [pascalMatrix_def, pascalFunctionalMatrix_pow, mul_one]

/-- The vertically-recurrent matrix associated with the natural-power sequence `k ↦ (l : R) ^ k`
equals the `l`-th power of `pascalMatrix n R`. -/
theorem vertRecurrentMatrix_nat_pow_eq_pascalMatrix_pow (n l : ℕ) :
    vertRecurrentMatrix n (fun k ↦ (l : R) ^ k) = pascalMatrix n R ^ l := by
  rw [vertRecurrentMatrix_geom, pascalFunctionalMatrix_nat_eq_pascalMatrix_pow]

end PascalPowers

/-! ### 2. Two-Term Pascal-Like Lower-Triangular Matrices and Product Recurrence -/

section PascalLikeMatrices

/-- A lower-triangular `(n + 1) × (n + 1)` matrix `A` is Pascal-like with parameters `(α, β)` when
column `0` is identically `1`, entries strictly above the main diagonal vanish, and lower-triangular
entries in positive columns satisfy
`A i'.succ j'.succ = α * A i'.castSucc j'.castSucc + β * A i'.castSucc j'.succ`. -/
def IsPascalLikeMatrix {R : Type*} [Semiring R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (α β : R) : Prop :=
  (∀ i' j' : Fin n, j' ≤ i' →
    A i'.succ j'.succ = α * A i'.castSucc j'.castSucc + β * A i'.castSucc j'.succ) ∧
  (∀ i : Fin (n + 1), A i 0 = 1) ∧
  (∀ i j : Fin (n + 1), i < j → A i j = 0)

/-- Definitional unfolding of `IsPascalLikeMatrix`. -/
theorem isPascalLikeMatrix_def {R : Type*} [Semiring R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (α β : R) :
    IsPascalLikeMatrix A α β =
      ((∀ i' j' : Fin n, j' ≤ i' →
        A i'.succ j'.succ = α * A i'.castSucc j'.castSucc + β * A i'.castSucc j'.succ) ∧
      (∀ i : Fin (n + 1), A i 0 = 1) ∧
      (∀ i j : Fin (n + 1), i < j → A i j = 0)) := by
  rfl

/-- Equivalent formulation of `IsPascalLikeMatrix` indexed directly by `i j : Fin (n + 1)` with
predecessor indices `i - 1` and `j - 1` for `1 ≤ j ≤ i`. -/
theorem isPascalLikeMatrix_iff_fin {R : Type*} [Semiring R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (α β : R) :
    IsPascalLikeMatrix A α β ↔
      (∀ (i j : Fin (n + 1)), 1 ≤ j.1 → j ≤ i →
        A i j = α * A ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ +
          β * A ⟨i.1 - 1, by omega⟩ j) ∧
      (∀ i : Fin (n + 1), A i 0 = 1) ∧
      (∀ i j : Fin (n + 1), i < j → A i j = 0) := by
  rw [isPascalLikeMatrix_def]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro hrec i j hj hji
    have hi : 1 ≤ i.1 := le_trans hj hji
    let i' : Fin n := ⟨i.1 - 1, by omega⟩
    let j' : Fin n := ⟨j.1 - 1, by omega⟩
    have hi_eq : i'.succ = i := Fin.ext (by simp [i']; omega)
    have hj_eq : j'.succ = j := Fin.ext (by simp [j']; omega)
    have hstep := hrec i' j' (Fin.le_def.mpr (by dsimp [i', j']; omega))
    rwa [hi_eq, hj_eq] at hstep
  · intro hrec i' j' hji
    have hstep := hrec i'.succ j'.succ (by simp) (Fin.succ_le_succ_iff.mpr hji)
    have hi_cast : ∀ p, (⟨i'.succ.1 - 1, p⟩ : Fin (n + 1)) = i'.castSucc :=
      fun _ ↦ Fin.ext (by simp)
    have hj_cast : ∀ p, (⟨j'.succ.1 - 1, p⟩ : Fin (n + 1)) = j'.castSucc :=
      fun _ ↦ Fin.ext (by simp)
    rwa [hi_cast, hj_cast] at hstep

/-- Every matrix satisfying `IsPascalLikeMatrix A α β` is lower triangular. -/
theorem IsPascalLikeMatrix.isLowerTriangular {R : Type*} [Semiring R] {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R} {α β : R}
    (hA : IsPascalLikeMatrix A α β) : A.IsLowerTriangular :=
  fun i j hij ↦ hA.2.2 i j (OrderDual.toDual_lt_toDual.mp hij)

/-- The two-term Pascal-like recurrence holds across all indices `i' j' : Fin n`, including strictly
above the diagonal where all three entries vanish. -/
theorem IsPascalLikeMatrix.succ_succ_all {R : Type*} [Semiring R] {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R} {α β : R}
    (hA : IsPascalLikeMatrix A α β) (i' j' : Fin n) :
    A i'.succ j'.succ = α * A i'.castSucc j'.castSucc + β * A i'.castSucc j'.succ := by
  by_cases hji : j' ≤ i'
  · exact hA.1 i' j' hji
  · have hij : i' < j' := lt_of_not_ge hji
    have h1 : A i'.succ j'.succ = 0 := hA.2.2 _ _ (Fin.succ_lt_succ_iff.mpr hij)
    have h2 : A i'.castSucc j'.castSucc = 0 := hA.2.2 _ _ (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have h3 : A i'.castSucc j'.succ = 0 :=
      hA.2.2 _ _ (lt_trans (Fin.castSucc_lt_castSucc_iff.mpr hij) Fin.castSucc_lt_succ)
    rw [h1, h2, h3, mul_zero, mul_zero, add_zero]

/-- Diagonal entries of a Pascal-like matrix with parameters `(α, β)` equal powers `α ^ k.1`. -/
theorem IsPascalLikeMatrix.diag {R : Type*} [Semiring R] {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R} {α β : R}
    (hA : IsPascalLikeMatrix A α β) (k : Fin (n + 1)) :
    A k k = α ^ k.1 := by
  obtain ⟨m, hm⟩ := k
  induction m with
  | zero => simpa using hA.2.1 0
  | succ m ih =>
    let m' : Fin n := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
    have hsucc : m'.succ = ⟨m + 1, hm⟩ := rfl
    have hcast : m'.castSucc = ⟨m, Nat.lt_of_succ_lt hm⟩ := rfl
    rw [← hsucc, hA.1 m' m' le_rfl, hA.2.2 _ _ Fin.castSucc_lt_succ, hcast,
      ih (Nat.lt_of_succ_lt hm), mul_zero, add_zero, ← pow_succ']
    rfl

/-- The Pascal matrix `pascalMatrix n R` is Pascal-like with parameters `(1, 1)`. -/
theorem isPascalLikeMatrix_pascalMatrix {R : Type*} [Semiring R] (n : ℕ) :
    IsPascalLikeMatrix (pascalMatrix n R) 1 1 := by
  refine ⟨fun i' j' hji ↦ ?_, fun i ↦ by simp, fun i j hij ↦ ?_⟩
  · simp only [pascalMatrix_apply, Fin.succ_le_succ_iff, Fin.castSucc_le_castSucc_iff, hji,
      ↓reduceIte, Fin.val_succ, Fin.val_castSucc, one_mul]
    rw [Nat.choose_succ_succ, Nat.cast_add]
    congr 1
    by_cases hlt : j'.1 + 1 ≤ i'.1
    · have hle : j'.succ ≤ i'.castSucc := Fin.le_def.mpr hlt
      rw [ite_eq_left hle]
    · have hnle : ¬ j'.succ ≤ i'.castSucc := fun h ↦ hlt (Fin.le_def.mp h)
      rw [ite_eq_right hnle, Nat.choose_eq_zero_of_lt (lt_of_not_ge hlt), Nat.cast_zero]
  · rw [pascalMatrix_apply, ite_eq_right (not_le_of_gt hij)]

private lemma mul_castSucc_left_of_isPascalLikeMatrix {R : Type*} [Semiring R] {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R} {α β : R}
    (hA : IsPascalLikeMatrix A α β) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i' : Fin n) (x : Fin (n + 1)) :
    (A * B) i'.castSucc x = ∑ m' : Fin n, A i'.castSucc m'.castSucc * B m'.castSucc x := by
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hA.2.2 _ _ (Fin.castSucc_lt_last i'), zero_mul,
    add_zero]

private lemma mul_succ_right_of_isPascalLikeMatrix {R : Type*} [Semiring R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    {B : Matrix (Fin (n + 1)) (Fin (n + 1)) R} {α' β' : R}
    (hB : IsPascalLikeMatrix B α' β') (x : Fin (n + 1)) (j' : Fin n) :
    (A * B) x j'.succ = ∑ m' : Fin n, A x m'.succ * B m'.succ j'.succ := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ, hB.2.2 _ _ (Fin.succ_pos j'), mul_zero, zero_add]

/-- Column `0` of `A * B` equals the full row sum of `A` whenever column `0` of `B` is `1`. -/
theorem IsPascalLikeMatrix.mul_col_zero_univ {R : Type*} [Semiring R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    {B : Matrix (Fin (n + 1)) (Fin (n + 1)) R} {α' β' : R}
    (hB : IsPascalLikeMatrix B α' β') (i : Fin (n + 1)) :
    (A * B) i 0 = ∑ k : Fin (n + 1), A i k := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hB.2.1 k, mul_one]

/-- Column `0` of `A * B` equals the lower-triangular row sum `∑ k ∈ Finset.Iic i, A i k` when
`A` and `B` are Pascal-like. -/
theorem IsPascalLikeMatrix.mul_col_zero {R : Type*} [Semiring R] {n : ℕ}
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R} {α β α' β' : R}
    (hA : IsPascalLikeMatrix A α β) (hB : IsPascalLikeMatrix B α' β') (i : Fin (n + 1)) :
    (A * B) i 0 = ∑ k ∈ Finset.Iic i, A i k := by
  rw [hB.mul_col_zero_univ A i]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
  exact hA.2.2 i k (lt_of_not_ge (Finset.mem_Iic.not.mp hk))

/-- Product recurrence law for two-parameter Pascal-like lower-triangular matrices: if `A` has
parameters `(α, β)` and `B` has parameters `(α', β')`, then `A * B` is lower triangular with
column `0` given by the row sums of `A` and positive-column entries satisfying the two-term
recurrence with parameters `α * α'` and `β + α * β'`. -/
theorem mul_recurrence_of_isPascalLikeMatrix {R : Type*} [CommSemiring R] {n : ℕ}
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R} {α β α' β' : R}
    (hA : IsPascalLikeMatrix A α β) (hB : IsPascalLikeMatrix B α' β') :
    (∀ i' j' : Fin n, j' ≤ i' →
      (A * B) i'.succ j'.succ =
        (α * α') * (A * B) i'.castSucc j'.castSucc +
          (β + α * β') * (A * B) i'.castSucc j'.succ) ∧
    (∀ i : Fin (n + 1), (A * B) i 0 = ∑ k ∈ Finset.Iic i, A i k) ∧
    (∀ i j : Fin (n + 1), i < j → (A * B) i j = 0) := by
  refine ⟨fun i' j' _ ↦ ?_, hA.mul_col_zero hB, fun i j hij ↦ ?_⟩
  · rw [mul_succ_right_of_isPascalLikeMatrix A hB i'.succ j']
    have hsplit :
        ∑ m' : Fin n, A i'.succ m'.succ * B m'.succ j'.succ =
          (α * α') * (∑ m' : Fin n, A i'.castSucc m'.castSucc * B m'.castSucc j'.castSucc) +
            (α * β') * (∑ m' : Fin n, A i'.castSucc m'.castSucc * B m'.castSucc j'.succ) +
              β * (∑ m' : Fin n, A i'.castSucc m'.succ * B m'.succ j'.succ) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      rw [hA.succ_succ_all i' m', add_mul]
      have hleft :
          α * A i'.castSucc m'.castSucc * B m'.succ j'.succ =
            α * α' * (A i'.castSucc m'.castSucc * B m'.castSucc j'.castSucc) +
              α * β' * (A i'.castSucc m'.castSucc * B m'.castSucc j'.succ) := by
        rw [hB.succ_succ_all m' j']
        ring
      rw [hleft]
      ring
    rw [hsplit, ← mul_castSucc_left_of_isPascalLikeMatrix hA B i' j'.castSucc,
      ← mul_castSucc_left_of_isPascalLikeMatrix hA B i' j'.succ,
      ← mul_succ_right_of_isPascalLikeMatrix A hB i'.castSucc j']
    ring
  · exact (hA.isLowerTriangular.mul hB.isLowerTriangular) (OrderDual.toDual_lt_toDual.mpr hij)

end PascalLikeMatrices

/-! ### 3. Powers of Constant-Sequence and Geometric-Sequence Vertically-Recurrent Matrices -/

section ConstantAndGeometricPowers

variable {R : Type*} [CommSemiring R]

private lemma vertRecurrentEntry_mul_geom (a s : R) (i j : ℕ) :
    vertRecurrentEntry (fun k ↦ a * s ^ k) i j =
      if j ≤ i then (i.choose j : R) * a ^ (j + 1) * s ^ (i - j) else 0 := by
  induction j generalizing i with
  | zero => simp
  | succ k ih =>
    by_cases hki : k + 1 ≤ i
    · rw [ite_eq_left hki, vertRecurrentEntry_eq_sum_Icc _ (by omega) hki,
        hockey_stick_choose i (k + 1) (by omega) hki]
      simp only [Nat.add_sub_cancel, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hkl : k ≤ l := (Finset.mem_Icc.mp hl).1
      have hli : l ≤ i - 1 := (Finset.mem_Icc.mp hl).2
      rw [ih l, ite_eq_left hkl]
      have hexp : i - 1 - l + (l - k) = i - (k + 1) := by omega
      calc
        a * s ^ (i - 1 - l) * ((l.choose k : R) * a ^ (k + 1) * s ^ (l - k))
            = (l.choose k : R) * (a * a ^ (k + 1)) * (s ^ (i - 1 - l) * s ^ (l - k)) := by ring
        _ = (l.choose k : R) * a ^ (k + 1 + 1) * s ^ (i - (k + 1)) := by
            rw [← pow_succ', ← pow_add, hexp]
    · rw [ite_eq_right hki, vertRecurrentEntry_eq_zero_of_lt _ (by omega)]

private lemma vertRecurrentMatrix_mul_geom_eq_mul_diagonal (n : ℕ) (a s : R) :
    vertRecurrentMatrix n (fun k ↦ a * s ^ k) =
      pascalFunctionalMatrix n s * Matrix.diagonal (fun j : Fin (n + 1) ↦ a ^ (j.1 + 1)) := by
  ext i j
  rw [vertRecurrentMatrix_apply, vertRecurrentEntry_mul_geom, Matrix.mul_diagonal,
    pascalFunctionalMatrix_apply]
  simp only [Fin.le_def]
  split_ifs with hji
  · ring
  · simp

private lemma diagonal_pow_succ_mul_pascalFunctionalMatrix (n : ℕ) (a t : R) :
    Matrix.diagonal (fun k : Fin (n + 1) ↦ a ^ (k.1 + 1)) * pascalFunctionalMatrix n t =
      pascalFunctionalMatrix n (a * t) *
        Matrix.diagonal (fun j : Fin (n + 1) ↦ a ^ (j.1 + 1)) := by
  ext k j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, pascalFunctionalMatrix_apply,
    pascalFunctionalMatrix_apply]
  split_ifs with hjk
  · have hexp : k.1 + 1 = (k.1 - j.1) + (j.1 + 1) := by
      have hle : j.1 ≤ k.1 := hjk
      omega
    rw [mul_pow, hexp, pow_add]
    ring
  · simp

private lemma vertRecurrentMatrix_mul_geom_mul (n : ℕ) (a s b t : R) :
    vertRecurrentMatrix n (fun k ↦ a * s ^ k) * vertRecurrentMatrix n (fun k ↦ b * t ^ k) =
      vertRecurrentMatrix n (fun k ↦ (a * b) * (s + a * t) ^ k) := by
  rw [vertRecurrentMatrix_mul_geom_eq_mul_diagonal n a s,
    vertRecurrentMatrix_mul_geom_eq_mul_diagonal n b t,
    vertRecurrentMatrix_mul_geom_eq_mul_diagonal n (a * b) (s + a * t)]
  calc
    pascalFunctionalMatrix n s * Matrix.diagonal (fun j : Fin (n + 1) ↦ a ^ (j.1 + 1)) *
        (pascalFunctionalMatrix n t * Matrix.diagonal (fun j : Fin (n + 1) ↦ b ^ (j.1 + 1)))
        = pascalFunctionalMatrix n s *
            (Matrix.diagonal (fun j : Fin (n + 1) ↦ a ^ (j.1 + 1)) *
              pascalFunctionalMatrix n t) *
            Matrix.diagonal (fun j : Fin (n + 1) ↦ b ^ (j.1 + 1)) := by
          simp only [Matrix.mul_assoc]
    _ = (pascalFunctionalMatrix n s * pascalFunctionalMatrix n (a * t)) *
          (Matrix.diagonal (fun j : Fin (n + 1) ↦ a ^ (j.1 + 1)) *
            Matrix.diagonal (fun j : Fin (n + 1) ↦ b ^ (j.1 + 1))) := by
        rw [diagonal_pow_succ_mul_pascalFunctionalMatrix]
        simp only [Matrix.mul_assoc]
    _ = pascalFunctionalMatrix n (s + a * t) *
          Matrix.diagonal (fun j : Fin (n + 1) ↦ (a * b) ^ (j.1 + 1)) := by
        rw [pascalFunctionalMatrix_mul, Matrix.diagonal_mul_diagonal]
        congr 2
        ext j
        rw [mul_pow]

/-- Vertically-recurrent entries for a constant sequence `fun _ ↦ c` evaluate to
`(i.choose j : R) * c ^ (j + 1)` on and below the main diagonal and `0` strictly above it. -/
theorem vertRecurrentEntry_const (c : R) (i j : ℕ) :
    vertRecurrentEntry (fun _ ↦ c) i j =
      if j ≤ i then (i.choose j : R) * c ^ (j + 1) else 0 := by
  simpa using vertRecurrentEntry_mul_geom c 1 i j

/-- Division-free power formula for constant-sequence vertically-recurrent matrices: for every
`n, m : ℕ` and `c : R`, the `m`-th power of `vertRecurrentMatrix n (fun _ ↦ c)` is the
vertically-recurrent matrix associated with `k ↦ c ^ m * (∑ r ∈ Finset.range m, c ^ r) ^ k`. -/
theorem vertRecurrentMatrix_const_pow_eq_geomSum (n m : ℕ) (c : R) :
    vertRecurrentMatrix n (fun _ ↦ c) ^ m =
      vertRecurrentMatrix n (fun k ↦ c ^ m * (∑ r ∈ Finset.range m, c ^ r) ^ k) := by
  induction m with
  | zero =>
    simp only [pow_zero, Finset.range_zero, Finset.sum_empty, one_mul]
    rw [vertRecurrentMatrix_geom, pascalFunctionalMatrix_zero]
  | succ m ih =>
    have hconst : (fun _ : ℕ ↦ c) = fun k ↦ c * (1 : R) ^ k := by ext k; simp
    rw [pow_succ, ih, hconst,
      vertRecurrentMatrix_mul_geom_mul n (c ^ m) (∑ r ∈ Finset.range m, c ^ r) c 1]
    simp only [← pow_succ, mul_one, ← Finset.sum_range_succ]

/-- Closed-form lower-triangular entry formula for the `m`-th power of a constant-sequence
vertically-recurrent matrix `vertRecurrentMatrix n (fun _ ↦ c)` when `j ≤ i`. -/
theorem vertRecurrentMatrix_const_pow_apply (n m : ℕ) (c : R) {i j : Fin (n + 1)} (hji : j ≤ i) :
    (vertRecurrentMatrix n (fun _ ↦ c) ^ m) i j =
      (i.1.choose j.1 : R) * c ^ (m * (j.1 + 1)) *
        (∑ r ∈ Finset.range m, c ^ r) ^ (i.1 - j.1) := by
  rw [vertRecurrentMatrix_const_pow_eq_geomSum, vertRecurrentMatrix_apply,
    vertRecurrentEntry_mul_geom, ite_eq_left (Fin.le_def.mp hji), ← pow_mul]

/-- Full entrywise evaluation for the `m`-th power of `vertRecurrentMatrix n (fun _ ↦ c)` across
all indices `i, j : Fin (n + 1)`. -/
theorem vertRecurrentMatrix_const_pow_apply_ite (n m : ℕ) (c : R) (i j : Fin (n + 1)) :
    (vertRecurrentMatrix n (fun _ ↦ c) ^ m) i j =
      if j ≤ i then
        (i.1.choose j.1 : R) * c ^ (m * (j.1 + 1)) *
          (∑ r ∈ Finset.range m, c ^ r) ^ (i.1 - j.1)
      else 0 := by
  rw [vertRecurrentMatrix_const_pow_eq_geomSum, vertRecurrentMatrix_apply,
    vertRecurrentEntry_mul_geom, ← pow_mul]
  simp only [Fin.le_def]

/-- Over a field `K`, for any `c ≠ 1`, the `m`-th power of `vertRecurrentMatrix n (fun _ ↦ c)` is
the vertically-recurrent matrix associated with `k ↦ c ^ m * ((c ^ m - 1) / (c - 1)) ^ k`. -/
theorem vertRecurrentMatrix_const_pow {K : Type*} [Field K] (n m : ℕ) {c : K} (hc : c ≠ 1) :
    vertRecurrentMatrix n (fun _ ↦ c) ^ m =
      vertRecurrentMatrix n (fun k ↦ c ^ m * ((c ^ m - 1) / (c - 1)) ^ k) := by
  rw [vertRecurrentMatrix_const_pow_eq_geomSum]
  simp only [geom_sum_eq hc]

/-- Division-free two-term entrywise recurrence for the `m`-th power of a constant-sequence
vertically-recurrent matrix `vertRecurrentMatrix n (fun _ ↦ c)` on lower-triangular positive
columns `j' ≤ i'`. -/
theorem vertRecurrentMatrix_const_pow_recurrence (n m : ℕ) (c : R) (i' j' : Fin n)
    (hji : j' ≤ i') :
    (vertRecurrentMatrix n (fun _ ↦ c) ^ m) i'.succ j'.succ =
      c ^ m * (vertRecurrentMatrix n (fun _ ↦ c) ^ m) i'.castSucc j'.castSucc +
        (∑ r ∈ Finset.range m, c ^ r) *
          (vertRecurrentMatrix n (fun _ ↦ c) ^ m) i'.castSucc j'.succ := by
  rw [vertRecurrentMatrix_const_pow_apply n m c (Fin.succ_le_succ_iff.mpr hji),
    vertRecurrentMatrix_const_pow_apply n m c (Fin.castSucc_le_castSucc_iff.mpr hji),
    vertRecurrentMatrix_const_pow_apply_ite]
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.succ_sub_succ_eq_sub]
  split_ifs with hlt
  · have hlt' : j'.1 + 1 ≤ i'.1 := Fin.le_def.mp hlt
    have hexp : i'.1 - j'.1 = (i'.1 - (j'.1 + 1)) + 1 := by omega
    have hpow : m * (j'.1 + 1 + 1) = m + m * (j'.1 + 1) := by ring
    rw [Nat.choose_succ_succ, Nat.cast_add, add_mul, add_mul, hpow, pow_add, hexp, pow_succ]
    ring
  · have hle : j'.1 ≤ i'.1 := Fin.le_def.mp hji
    have hnot : ¬ j'.1 + 1 ≤ i'.1 := fun h ↦ hlt (Fin.le_def.mpr h)
    have heq : i'.1 = j'.1 := by omega
    have hpow : m * (j'.1 + 1 + 1) = m + m * (j'.1 + 1) := by ring
    rw [heq, Nat.choose_self, Nat.choose_self, Nat.sub_self, pow_zero, mul_one, mul_one, mul_zero,
      add_zero, hpow, pow_add]
    ring

/-- Field-form two-term entrywise recurrence for the `m`-th power of a constant-sequence
vertically-recurrent matrix `vertRecurrentMatrix n (fun _ ↦ c)` with `c ≠ 1` on lower-triangular
positive columns `j' ≤ i'`. -/
theorem vertRecurrentMatrix_const_pow_recurrence_field {K : Type*} [Field K] (n m : ℕ) {c : K}
    (hc : c ≠ 1) (i' j' : Fin n) (hji : j' ≤ i') :
    (vertRecurrentMatrix n (fun _ ↦ c) ^ m) i'.succ j'.succ =
      c ^ m * (vertRecurrentMatrix n (fun _ ↦ c) ^ m) i'.castSucc j'.castSucc +
        ((c ^ m - 1) / (c - 1)) *
          (vertRecurrentMatrix n (fun _ ↦ c) ^ m) i'.castSucc j'.succ := by
  rw [← geom_sum_eq hc]
  exact vertRecurrentMatrix_const_pow_recurrence n m c i' j' hji

/-- Counterexample over `ℚ` at `n = 2, m = 2, c = 2` refuting the literal recurrence with an extra
exponent `n` on the geometric-ratio coefficient `(c ^ m - 1) / (c - 1)`. -/
theorem eq_3_1_literal_counterexample :
    (vertRecurrentMatrix 2 (fun _ ↦ (2 : ℚ)) ^ 2) 2 1 ≠
      (2 : ℚ) ^ 2 * (vertRecurrentMatrix 2 (fun _ ↦ (2 : ℚ)) ^ 2) 1 0 +
        (((2 : ℚ) ^ 2 - 1) / ((2 : ℚ) - 1)) ^ (2 : ℕ) *
          (vertRecurrentMatrix 2 (fun _ ↦ (2 : ℚ)) ^ 2) 1 1 := by
  have h21 : (vertRecurrentMatrix 2 (fun _ ↦ (2 : ℚ)) ^ 2) 2 1 = 96 := by
    rw [vertRecurrentMatrix_const_pow_apply 2 2 (2 : ℚ) (by decide)]
    norm_num [Fin.val_two, Fin.val_one, Finset.sum_range_succ]
  have h10 : (vertRecurrentMatrix 2 (fun _ ↦ (2 : ℚ)) ^ 2) 1 0 = 12 := by
    rw [vertRecurrentMatrix_const_pow_apply 2 2 (2 : ℚ) (by decide)]
    norm_num [Fin.val_one, Fin.val_zero, Finset.sum_range_succ]
  have h11 : (vertRecurrentMatrix 2 (fun _ ↦ (2 : ℚ)) ^ 2) 1 1 = 16 := by
    rw [vertRecurrentMatrix_const_pow_apply 2 2 (2 : ℚ) (by decide)]
    norm_num [Fin.val_one, Finset.sum_range_succ]
  rw [h21, h10, h11]
  norm_num

/-- Power formula for geometric-sequence vertically-recurrent matrices: for every `n, m : ℕ` and
`c : R`, the `m`-th power of `vertRecurrentMatrix n (fun k ↦ c ^ k)` is the vertically-recurrent
matrix associated with `k ↦ (c * (m : R)) ^ k`. -/
theorem vertRecurrentMatrix_geom_pow (n m : ℕ) (c : R) :
    vertRecurrentMatrix n (fun k ↦ c ^ k) ^ m =
      vertRecurrentMatrix n (fun k ↦ (c * (m : R)) ^ k) := by
  rw [vertRecurrentMatrix_geom, pascalFunctionalMatrix_pow, mul_comm (m : R) c,
    ← vertRecurrentMatrix_geom]

/-- Two-term entrywise recurrence for the `m`-th power of a geometric-sequence vertically-recurrent
matrix `vertRecurrentMatrix n (fun k ↦ c ^ k)` on lower-triangular positive columns `j' ≤ i'`. -/
theorem vertRecurrentMatrix_geom_pow_recurrence (n m : ℕ) (c : R) (i' j' : Fin n)
    (hji : j' ≤ i') :
    (vertRecurrentMatrix n (fun k ↦ c ^ k) ^ m) i'.succ j'.succ =
      (vertRecurrentMatrix n (fun k ↦ c ^ k) ^ m) i'.castSucc j'.castSucc +
        ((m : R) * c) *
          (vertRecurrentMatrix n (fun k ↦ c ^ k) ^ m) i'.castSucc j'.succ := by
  rw [vertRecurrentMatrix_geom, pascalFunctionalMatrix_pow]
  simp only [pascalFunctionalMatrix_apply, Fin.succ_le_succ_iff, Fin.castSucc_le_castSucc_iff, hji,
    ↓reduceIte, Fin.val_succ, Fin.val_castSucc, Nat.succ_sub_succ_eq_sub]
  split_ifs with hlt
  · have hlt' : j'.1 + 1 ≤ i'.1 := Fin.le_def.mp hlt
    have hexp : i'.1 - j'.1 = (i'.1 - (j'.1 + 1)) + 1 := by omega
    rw [Nat.choose_succ_succ, Nat.cast_add, add_mul, hexp, pow_succ]
    ring
  · have hle : j'.1 ≤ i'.1 := Fin.le_def.mp hji
    have hnot : ¬ j'.1 + 1 ≤ i'.1 := fun h ↦ hlt (Fin.le_def.mpr h)
    have heq : i'.1 = j'.1 := by omega
    rw [heq, Nat.choose_self, Nat.choose_self, Nat.sub_self, pow_zero, mul_zero, add_zero]

end ConstantAndGeometricPowers

/-! ### 4. Row-Weighted Pascal Arrays, Counterexample, and Complete Characterization -/

section RowWeightedPascal

/-- Entries of the infinite row-weighted Pascal array with diagonal parameter `α` and row-weight
sequence `αSeq : ℕ → R`: column `0` is identically `1`, row `0` vanishes in positive columns, and
row `m + 1`, column `k + 1` satisfies
`α * rowWeightedPascalEntry α αSeq m k + αSeq m * rowWeightedPascalEntry α αSeq m (k + 1)`. -/
def rowWeightedPascalEntry {R : Type*} [Semiring R] (α : R) (αSeq : ℕ → R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, k + 1 =>
      α * rowWeightedPascalEntry α αSeq m k + αSeq m * rowWeightedPascalEntry α αSeq m (k + 1)

/-- Definitional unfolding of `rowWeightedPascalEntry`. -/
theorem rowWeightedPascalEntry_def {R : Type*} [Semiring R] (α : R) (αSeq : ℕ → R) (i j : ℕ) :
    rowWeightedPascalEntry α αSeq i j =
      match i, j with
      | _, 0 => 1
      | 0, _ + 1 => 0
      | m + 1, k + 1 =>
          α * rowWeightedPascalEntry α αSeq m k +
            αSeq m * rowWeightedPascalEntry α αSeq m (k + 1) := by
  cases i <;> cases j <;> rfl

/-- Column `0` of `rowWeightedPascalEntry` is identically `1`. -/
@[simp, grind =]
theorem rowWeightedPascalEntry_zero_right {R : Type*} [Semiring R] (α : R) (αSeq : ℕ → R)
    (i : ℕ) : rowWeightedPascalEntry α αSeq i 0 = 1 := by
  cases i <;> rfl

/-- Row `0` of `rowWeightedPascalEntry` vanishes in positive columns. -/
@[simp, grind =]
theorem rowWeightedPascalEntry_zero_left_succ {R : Type*} [Semiring R] (α : R) (αSeq : ℕ → R)
    (k : ℕ) : rowWeightedPascalEntry α αSeq 0 (k + 1) = 0 := by
  rfl

/-- Two-term row-weighted recurrence for `rowWeightedPascalEntry` at `(m + 1, k + 1)`. -/
@[simp, grind =]
theorem rowWeightedPascalEntry_succ_succ {R : Type*} [Semiring R] (α : R) (αSeq : ℕ → R)
    (m k : ℕ) :
    rowWeightedPascalEntry α αSeq (m + 1) (k + 1) =
      α * rowWeightedPascalEntry α αSeq m k +
        αSeq m * rowWeightedPascalEntry α αSeq m (k + 1) := by
  rfl

/-- Entries strictly above the main diagonal of `rowWeightedPascalEntry` vanish. -/
theorem rowWeightedPascalEntry_eq_zero_of_lt {R : Type*} [Semiring R] (α : R) (αSeq : ℕ → R)
    {i j : ℕ} (hij : i < j) : rowWeightedPascalEntry α αSeq i j = 0 := by
  induction i generalizing j with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rfl
  | succ m ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [rowWeightedPascalEntry_succ_succ, ih (by omega), ih (by omega), mul_zero, mul_zero,
      add_zero]

/-- Diagonal entries of `rowWeightedPascalEntry` evaluate to powers `α ^ k`. -/
theorem rowWeightedPascalEntry_diag {R : Type*} [Semiring R] (α : R) (αSeq : ℕ → R) (k : ℕ) :
    rowWeightedPascalEntry α αSeq k k = α ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rowWeightedPascalEntry_succ_succ, ih,
      rowWeightedPascalEntry_eq_zero_of_lt α αSeq (Nat.lt_succ_self k), mul_zero, add_zero,
      ← pow_succ']

/-- The `(n + 1) × (n + 1)` leading principal matrix of `rowWeightedPascalEntry α αSeq`. -/
def rowWeightedPascalMatrix {R : Type*} [Semiring R] (n : ℕ) (α : R) (αSeq : ℕ → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦ rowWeightedPascalEntry α αSeq i.1 j.1

/-- Unfolding formula for `rowWeightedPascalMatrix`. -/
theorem rowWeightedPascalMatrix_def {R : Type*} [Semiring R] (n : ℕ) (α : R) (αSeq : ℕ → R) :
    rowWeightedPascalMatrix n α αSeq =
      Matrix.of fun i j ↦ rowWeightedPascalEntry α αSeq i.1 j.1 := by
  rfl

/-- Entry evaluation for `rowWeightedPascalMatrix`. -/
@[simp, grind =]
theorem rowWeightedPascalMatrix_apply {R : Type*} [Semiring R] (n : ℕ) (α : R) (αSeq : ℕ → R)
    (i j : Fin (n + 1)) :
    rowWeightedPascalMatrix n α αSeq i j = rowWeightedPascalEntry α αSeq i.1 j.1 := by
  rfl

/-- Every `rowWeightedPascalMatrix` is lower triangular. -/
theorem isLowerTriangular_rowWeightedPascalMatrix {R : Type*} [Semiring R] (n : ℕ) (α : R)
    (αSeq : ℕ → R) : (rowWeightedPascalMatrix n α αSeq).IsLowerTriangular :=
  fun _ _ hij ↦ rowWeightedPascalEntry_eq_zero_of_lt α αSeq (OrderDual.toDual_lt_toDual.mp hij)

/-- With a constant row-weight sequence `fun _ ↦ β`, `rowWeightedPascalMatrix n α (fun _ ↦ β)`
instantiates `IsPascalLikeMatrix` with parameters `(α, β)` for every `n : ℕ` and `α, β : R`. -/
theorem isPascalLikeMatrix_rowWeightedPascalMatrix_const {R : Type*} [Semiring R] (n : ℕ)
    (α β : R) : IsPascalLikeMatrix (rowWeightedPascalMatrix n α (fun _ ↦ β)) α β := by
  refine ⟨fun i' j' _ ↦ by simp, fun i ↦ by simp, fun i j hij ↦ ?_⟩
  exact rowWeightedPascalEntry_eq_zero_of_lt α (fun _ ↦ β) hij

/-- Candidate tail-product sequence `i ↦ if i = 0 then 1 else ∏ j ∈ Finset.Icc i n, αSeq j`
proposed for `rowWeightedPascalMatrix n α αSeq`. -/
def conjecture63Seq {R : Type*} [CommMonoid R] (n : ℕ) (αSeq : ℕ → R) : ℕ → R :=
  fun i ↦ if i = 0 then 1 else ∏ j ∈ Finset.Icc i n, αSeq j

/-- Definitional unfolding of `conjecture63Seq`. -/
theorem conjecture63Seq_def {R : Type*} [CommMonoid R] (n : ℕ) (αSeq : ℕ → R) :
    conjecture63Seq n αSeq = fun i ↦ if i = 0 then 1 else ∏ j ∈ Finset.Icc i n, αSeq j := by
  rfl

/-- Evaluation of `conjecture63Seq` at `0`. -/
@[simp, grind =]
theorem conjecture63Seq_zero {R : Type*} [CommMonoid R] (n : ℕ) (αSeq : ℕ → R) :
    conjecture63Seq n αSeq 0 = 1 := by
  rfl

/-- Evaluation of `conjecture63Seq` at positive indices `k + 1`. -/
@[simp, grind =]
theorem conjecture63Seq_succ {R : Type*} [CommMonoid R] (n : ℕ) (αSeq : ℕ → R) (k : ℕ) :
    conjecture63Seq n αSeq (k + 1) = ∏ j ∈ Finset.Icc (k + 1) n, αSeq j := by
  rfl

/-- Disproof of the tail-product vertical-recurrence claim at `n = 1`, `α = 1`, and
`αSeq = fun _ ↦ 2` over `ℤ`. -/
theorem conjecture_6_3_counterexample :
    rowWeightedPascalMatrix 1 1 (fun _ ↦ (2 : ℤ)) ≠
      vertRecurrentMatrix 1 (conjecture63Seq 1 (fun _ ↦ (2 : ℤ))) := by
  intro h
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 0) h
  simp at h10

/-- At `n = 2`, `α = 1`, and `αSeq = fun _ ↦ (2 : ℤ)`, not only does the proposed tail-product
sequence give column-`0` entry `4 ≠ 1`, but `rowWeightedPascalMatrix 2 1 (fun _ ↦ (2 : ℤ))` fails
to equal `vertRecurrentMatrix 2 Λ` for every sequence `Λ : ℕ → ℤ`. -/
theorem conjecture_6_3_counterexample_two :
    vertRecurrentMatrix 2 (conjecture63Seq 2 (fun _ ↦ (2 : ℤ))) 1 0 = 4 ∧
      rowWeightedPascalMatrix 2 1 (fun _ ↦ (2 : ℤ)) ≠
        vertRecurrentMatrix 2 (conjecture63Seq 2 (fun _ ↦ (2 : ℤ))) ∧
      ∀ Λ : ℕ → ℤ, rowWeightedPascalMatrix 2 1 (fun _ ↦ (2 : ℤ)) ≠ vertRecurrentMatrix 2 Λ := by
  have hval : vertRecurrentMatrix 2 (conjecture63Seq 2 (fun _ ↦ (2 : ℤ))) 1 0 = 4 := by
    rw [vertRecurrentMatrix_apply, Fin.val_one, Fin.val_zero, vertRecurrentEntry_zero_right,
      conjecture63Seq_succ]
    decide
  refine ⟨hval, ?_, fun Λ h ↦ ?_⟩
  · intro h
    have h10 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ ↦ M 1 0) h
    rw [hval] at h10
    simp at h10
  · have h00 : Λ 0 = 1 := by
      have e := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ ↦ M 0 0) h
      simpa using e.symm
    have h10 : Λ 1 = 1 := by
      have e := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ ↦ M 1 0) h
      simpa using e.symm
    have h21 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ ↦ M 2 1) h
    have hlhs : rowWeightedPascalMatrix 2 1 (fun _ ↦ (2 : ℤ)) 2 1 = 3 := by
      simp [rowWeightedPascalMatrix_apply]
    have hrhs : vertRecurrentMatrix 2 Λ 2 1 = 2 := by
      rw [vertRecurrentMatrix_apply]
      change vertRecurrentEntry Λ 2 1 = 2
      rw [vertRecurrentEntry_succ_succ]
      have hIcc : Finset.Icc 0 1 = ({0, 1} : Finset ℕ) := by decide
      rw [hIcc, Finset.sum_pair (by decide)]
      simp [h00, h10]
    omega

private lemma vertRecurrentEntry_congr_le {R : Type*} [Semiring R] {Λ₁ Λ₂ : ℕ → R} {i : ℕ}
    (hΛ : ∀ r ≤ i, Λ₁ r = Λ₂ r) (j : ℕ) :
    vertRecurrentEntry Λ₁ i j = vertRecurrentEntry Λ₂ i j := by
  induction i using Nat.strong_induction_on generalizing j with
  | ind i ih =>
    cases j with
    | zero => simpa using hΛ i le_rfl
    | succ k =>
      cases i with
      | zero => simp
      | succ m =>
        rw [vertRecurrentEntry_succ_succ, vertRecurrentEntry_succ_succ]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlm : l ≤ m := (Finset.mem_Icc.mp hl).2
        rw [hΛ (m - l) (by omega), ih l (by omega) (fun r hr ↦ hΛ r (by omega)) k]

private lemma rowWeightedPascalEntry_eq_choose_of_ones {R : Type*} [Semiring R]
    {αSeq : ℕ → R} {i : ℕ} (hSeq : ∀ k, 1 ≤ k → k < i → αSeq k = 1) (j : ℕ) :
    rowWeightedPascalEntry 1 αSeq i j = if j ≤ i then (i.choose j : R) else 0 := by
  induction i generalizing j with
  | zero => cases j <;> simp
  | succ m ih =>
    cases j with
    | zero => simp
    | succ k =>
      cases m with
      | zero => cases k <;> simp
      | succ m' =>
        have h1 : αSeq (m' + 1) = 1 := hSeq (m' + 1) (by omega) (by omega)
        have ihm : ∀ j', rowWeightedPascalEntry 1 αSeq (m' + 1) j' =
            if j' ≤ m' + 1 then ((m' + 1).choose j' : R) else 0 :=
          ih (fun r hr1 hr2 ↦ hSeq r hr1 (by omega))
        rw [rowWeightedPascalEntry_succ_succ, one_mul, h1, one_mul, ihm k, ihm (k + 1)]
        by_cases hk : k + 1 ≤ m' + 1 + 1
        · rw [ite_eq_left hk, ite_eq_left (by omega : k ≤ m' + 1)]
          by_cases hk2 : k + 1 ≤ m' + 1
          · rw [ite_eq_left hk2, ← Nat.cast_add, ← Nat.choose_succ_succ]
          · have hkeq : k = m' + 1 := by omega
            subst hkeq
            simp
        · rw [ite_eq_right hk, ite_eq_right (by omega : ¬ k ≤ m' + 1),
            ite_eq_right (by omega : ¬ k + 1 ≤ m' + 1), add_zero]

/-- Complete necessary and sufficient characterization of when `rowWeightedPascalMatrix n α αSeq`
coincides with `vertRecurrentMatrix n Λ` over any ring `R`: column `0` forces `Λ i = 1` for all
`i ≤ n`, entry `(1, 1)` forces `α = 1` whenever `1 ≤ n`, and subdiagonal entries `(k + 1, k)`
force `αSeq k = 1` for all `1 ≤ k < n` (while `αSeq 0` never enters any matrix entry). -/
theorem rowWeightedPascalMatrix_eq_vertRecurrentMatrix_iff {R : Type*} [Ring R]
    (n : ℕ) (α : R) (αSeq Λ : ℕ → R) :
    rowWeightedPascalMatrix n α αSeq = vertRecurrentMatrix n Λ ↔
      (∀ i ≤ n, Λ i = 1) ∧ (1 ≤ n → α = 1) ∧ (∀ k, 1 ≤ k → k < n → αSeq k = 1) := by
  have hPascal : (∀ i ≤ n, Λ i = 1) → vertRecurrentMatrix n Λ = pascalMatrix n R := by
    intro hΛ
    ext i j
    rw [vertRecurrentMatrix_apply,
      vertRecurrentEntry_congr_le (Λ₂ := fun _ ↦ (1 : R)) (fun r hr ↦ hΛ r (le_trans hr i.is_le)),
      vertRecurrentEntry_const_one, pascalMatrix_apply]
    simp only [Fin.le_def]
  constructor
  · intro h
    have hΛ : ∀ i ≤ n, Λ i = 1 := by
      intro i hi
      have hi0 := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) R ↦
        M ⟨i, Nat.lt_succ_of_le hi⟩ 0) h
      simpa using hi0.symm
    rw [hPascal hΛ] at h
    have hα : 1 ≤ n → α = 1 := by
      intro hn1
      have h11 := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) R ↦
        M ⟨1, Nat.succ_lt_succ hn1⟩ ⟨1, Nat.succ_lt_succ hn1⟩) h
      simpa [rowWeightedPascalMatrix_apply, rowWeightedPascalEntry_diag 1] using h11
    have hSeq : ∀ k, 1 ≤ k → k < n → αSeq k = 1 := by
      intro k hk1 hkn
      have hα1 : α = 1 := hα (by omega)
      subst hα1
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        have hprev : ∀ r, 1 ≤ r → r < k' + 1 → αSeq r = 1 :=
          fun r hr1 hr2 ↦ ih r hr2 hr1 (by omega)
        have hrow := rowWeightedPascalEntry_eq_choose_of_ones hprev
        have hsub := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) R ↦
          M ⟨k' + 1 + 1, by omega⟩ ⟨k' + 1, by omega⟩) h
        simp only [rowWeightedPascalMatrix_apply, pascalMatrix_apply, Fin.le_def] at hsub
        rw [ite_eq_left (by omega : k' + 1 ≤ k' + 1 + 1), rowWeightedPascalEntry_succ_succ,
          one_mul, hrow k', ite_eq_left (by omega : k' ≤ k' + 1), hrow (k' + 1),
          ite_eq_left (le_refl (k' + 1)), Nat.choose_self, Nat.cast_one, mul_one,
          Nat.choose_succ_self_right k', Nat.choose_succ_self_right (k' + 1)] at hsub
        push_cast at hsub
        exact add_left_cancel hsub
    exact ⟨hΛ, hα, hSeq⟩
  · rintro ⟨hΛ, hα, hSeq⟩
    rw [hPascal hΛ]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · ext i j
      fin_cases i
      fin_cases j
      simp
    · rw [hα hn]
      ext i j
      rw [rowWeightedPascalMatrix_apply, pascalMatrix_apply,
        rowWeightedPascalEntry_eq_choose_of_ones
          (fun k hk1 hki ↦ hSeq k hk1 (lt_of_lt_of_le hki i.is_le))]
      simp only [Fin.le_def]

/-- Whenever a row-weighted Pascal matrix `rowWeightedPascalMatrix n α αSeq` over a ring `R` is
vertically-recurrent, both matrices coincide with the ordinary Pascal matrix `pascalMatrix n R`. -/
theorem eq_pascalMatrix_of_rowWeightedPascalMatrix_eq_vertRecurrentMatrix {R : Type*} [Ring R]
    {n : ℕ} {α : R} {αSeq Λ : ℕ → R}
    (h : rowWeightedPascalMatrix n α αSeq = vertRecurrentMatrix n Λ) :
    rowWeightedPascalMatrix n α αSeq = pascalMatrix n R := by
  have hΛ := (rowWeightedPascalMatrix_eq_vertRecurrentMatrix_iff n α αSeq Λ).mp h |>.1
  rw [h]
  ext i j
  rw [vertRecurrentMatrix_apply,
    vertRecurrentEntry_congr_le (Λ₂ := fun _ ↦ (1 : R)) (fun r hr ↦ hΛ r (le_trans hr i.is_le)),
    vertRecurrentEntry_const_one, pascalMatrix_apply]
  simp only [Fin.le_def]

end RowWeightedPascal

/-! ### 5. Affirmative Proof for the Catalan and Fuss–Catalan Arrays and Witness -/

section CatalanAndWitness

/-- Every Raney `m`-Fuss–Catalan Riordan array has entries equal to the vertically-recurrent
entries associated with the Raney `m`-Fuss–Catalan sequence `k ↦ (Nat.raneyCatalan m k : R)`. -/
theorem fussCatalan_entry_eq_vertRecurrentEntry {R : Type*} [CommRing R] (m i j : ℕ) :
    (Combinatorics.RiordanArray.fussCatalan R m).entry i j =
      vertRecurrentEntry (fun k ↦ (Nat.raneyCatalan m k : R)) i j := by
  have hbell : (Combinatorics.RiordanArray.fussCatalan R m).f =
      PowerSeries.X * (Combinatorics.RiordanArray.fussCatalan R m).g := by
    rw [Combinatorics.RiordanArray.fussCatalan_f, Combinatorics.RiordanArray.fussCatalan_g]
  have hcoeff :
      (fun k ↦ PowerSeries.coeff k (Combinatorics.RiordanArray.fussCatalan R m).g) =
        fun k ↦ (Nat.raneyCatalan m k : R) := by
    ext k; simp
  rw [entry_eq_vertRecurrentEntry_of_bell _ hbell, hcoeff]

/-- Every `(n + 1) × (n + 1)` leading principal submatrix of the Raney `m`-Fuss–Catalan Riordan
array is vertically-recurrent with associated sequence `k ↦ (Nat.raneyCatalan m k : R)`. -/
theorem fussCatalan_leadPrincipal_eq_vertRecurrentMatrix {R : Type*} [CommRing R] (m n : ℕ) :
    (Combinatorics.RiordanArray.fussCatalan R m).toMatrix.leadPrincipal n =
      vertRecurrentMatrix n (fun k ↦ (Nat.raneyCatalan m k : R)) := by
  have hbell : (Combinatorics.RiordanArray.fussCatalan R m).f =
      PowerSeries.X * (Combinatorics.RiordanArray.fussCatalan R m).g := by
    rw [Combinatorics.RiordanArray.fussCatalan_f, Combinatorics.RiordanArray.fussCatalan_g]
  have hcoeff :
      (fun k ↦ PowerSeries.coeff k (Combinatorics.RiordanArray.fussCatalan R m).g) =
        fun k ↦ (Nat.raneyCatalan m k : R) := by
    ext k; simp
  rw [leadPrincipal_eq_vertRecurrentMatrix_of_bell _ hbell, hcoeff]

/-- Every entry of the Catalan Riordan array `Combinatorics.RiordanArray.catalan R` equals the
corresponding vertically-recurrent entry associated with the Catalan numbers
`m ↦ (catalan m : R)`. -/
theorem catalan_entry_eq_vertRecurrentEntry {R : Type*} [CommRing R] (i j : ℕ) :
    (Combinatorics.RiordanArray.catalan R).entry i j =
      vertRecurrentEntry (fun m ↦ (catalan m : R)) i j := by
  have hbell : (Combinatorics.RiordanArray.catalan R).f =
      PowerSeries.X * (Combinatorics.RiordanArray.catalan R).g := by
    rw [Combinatorics.RiordanArray.catalan_f, Combinatorics.RiordanArray.catalan_g]
  have hcoeff :
      (fun m ↦ PowerSeries.coeff m (Combinatorics.RiordanArray.catalan R).g) =
        fun m ↦ (catalan m : R) := by
    ext m; simp
  rw [entry_eq_vertRecurrentEntry_of_bell _ hbell, hcoeff]

/-- Affirmative resolution of the Catalan array vertical-recurrence problem: every `(n + 1) ×
(n + 1)` leading principal submatrix of `Combinatorics.RiordanArray.catalan R` equals
`vertRecurrentMatrix n (fun m ↦ (catalan m : R))`. -/
theorem catalan_leadPrincipal_eq_vertRecurrentMatrix {R : Type*} [CommRing R] (n : ℕ) :
    (Combinatorics.RiordanArray.catalan R).toMatrix.leadPrincipal n =
      vertRecurrentMatrix n (fun m ↦ (catalan m : R)) := by
  have hbell : (Combinatorics.RiordanArray.catalan R).f =
      PowerSeries.X * (Combinatorics.RiordanArray.catalan R).g := by
    rw [Combinatorics.RiordanArray.catalan_f, Combinatorics.RiordanArray.catalan_g]
  have hcoeff :
      (fun m ↦ PowerSeries.coeff m (Combinatorics.RiordanArray.catalan R).g) =
        fun m ↦ (catalan m : R) := by
    ext m; simp
  rw [leadPrincipal_eq_vertRecurrentMatrix_of_bell _ hbell, hcoeff]

/-- Concrete `4 × 4` evaluation of the Catalan vertically-recurrent matrix over `ℤ`. -/
theorem catalan_vertRecurrentMatrix_three_int :
    vertRecurrentMatrix 3 (fun m ↦ (catalan m : ℤ)) =
      Matrix.of ![![1, 0, 0, 0], ![1, 1, 0, 0], ![2, 2, 1, 0], ![5, 5, 3, 1]] := by
  ext i j
  rw [← catalan_leadPrincipal_eq_vertRecurrentMatrix, Matrix.leadPrincipal_apply,
    Combinatorics.RiordanArray.toMatrix_apply, Combinatorics.RiordanArray.catalan_entry]
  fin_cases i <;> fin_cases j <;> decide

/-- Joint intended-domain witness over `ℚ` at `n = 3, m = 2, c = 3`, simultaneously exercising
rational-fraction constant-sequence powers (`c ≠ 1`) with non-diagonal entry `648`, the Pascal-like
product recurrence on distinct two-parameter lower-triangular matrices, the exponential product law
for `pascalFunctionalMatrix 3 2` and `pascalFunctionalMatrix 3 5`, and geometric-sequence powers. -/
theorem powers_intended_domain_witness_rat :
    (3 : ℚ) ≠ 1 ∧
      vertRecurrentMatrix 3 (fun _ ↦ (3 : ℚ)) ^ 2 =
        vertRecurrentMatrix 3 (fun k ↦ (3 : ℚ) ^ 2 * (((3 : ℚ) ^ 2 - 1) / ((3 : ℚ) - 1)) ^ k) ∧
      (vertRecurrentMatrix 3 (fun _ ↦ (3 : ℚ)) ^ 2) 2 1 = 648 ∧
      (let A := rowWeightedPascalMatrix 3 (2 : ℚ) (fun _ ↦ (3 : ℚ))
       let B := rowWeightedPascalMatrix 3 (5 : ℚ) (fun _ ↦ (7 : ℚ))
       IsPascalLikeMatrix A 2 3 ∧ IsPascalLikeMatrix B 5 7 ∧
         (A * B) 2 1 = 10 * (A * B) 1 0 + 17 * (A * B) 1 1) ∧
      pascalFunctionalMatrix 3 (2 : ℚ) * pascalFunctionalMatrix 3 (5 : ℚ) =
        pascalFunctionalMatrix 3 (7 : ℚ) ∧
      vertRecurrentMatrix 3 (fun k ↦ (3 : ℚ) ^ k) ^ 2 =
        vertRecurrentMatrix 3 (fun k ↦ (6 : ℚ) ^ k) := by
  have hc : (3 : ℚ) ≠ 1 := by norm_num
  refine ⟨hc, vertRecurrentMatrix_const_pow 3 2 hc, ?_, ?_, ?_, ?_⟩
  · have hle : (1 : Fin 4) ≤ 2 := by decide
    rw [vertRecurrentMatrix_const_pow_apply 3 2 (3 : ℚ) hle]
    norm_num [Fin.val_two, Fin.val_one, Finset.sum_range_succ]
  · dsimp only
    have hA := isPascalLikeMatrix_rowWeightedPascalMatrix_const 3 (2 : ℚ) (3 : ℚ)
    have hB := isPascalLikeMatrix_rowWeightedPascalMatrix_const 3 (5 : ℚ) (7 : ℚ)
    refine ⟨hA, hB, ?_⟩
    have hrec := (mul_recurrence_of_isPascalLikeMatrix hA hB).1 ⟨1, by decide⟩ ⟨0, by decide⟩
      (by decide)
    have h2 : (⟨1, by decide⟩ : Fin 3).succ = (2 : Fin 4) := rfl
    have h1s : (⟨0, by decide⟩ : Fin 3).succ = (1 : Fin 4) := rfl
    have h1c : (⟨1, by decide⟩ : Fin 3).castSucc = (1 : Fin 4) := rfl
    have h0c : (⟨0, by decide⟩ : Fin 3).castSucc = (0 : Fin 4) := rfl
    rw [h2, h1s, h1c, h0c] at hrec
    norm_num at hrec
    exact hrec
  · simpa [show (2 : ℚ) + 5 = 7 by norm_num] using pascalFunctionalMatrix_mul 3 (2 : ℚ) (5 : ℚ)
  · rw [vertRecurrentMatrix_geom_pow]
    norm_num

end CatalanAndWitness

end Papers.arxiv_2206_02758
