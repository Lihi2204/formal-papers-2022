module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Di Scala, Martin Sombra, "A note
   on the determinant 308 in Proskuryakov's linear algebra book", arXiv:2201.13225 (v1),
   https://arxiv.org/abs/2201.13225. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Proskuryakov's Determinant 308

Formalization of the determinant formula for Problem 308 in Proskuryakov's linear algebra book
from Antonio J. Di Scala and Martín Sombra, *A note on the determinant 308 in Proskuryakov's
linear algebra book* (`arXiv:2201.13225v1`).

## Main declarations

- `Papers.arxiv_2201_13225.proskuryakovMatrix`: the matrix with diagonal entries `x i` and
  off-diagonal entries `a i * b j` (Eq. (1)).
- `Papers.arxiv_2201_13225.proskuryakovMatrix_eq_diagonal_add_col_mul_row`: decomposition
  $M = \mathrm{diag}(x_1 - a_1 b_1, \dots, x_n - a_n b_n) + a \cdot b^T$.
- `Papers.arxiv_2201_13225.det_proskuryakovMatrix`: division-free polynomial identity
  $\det(M) = \prod_k (x_k - a_k b_k) + \sum_k a_k b_k \prod_{l \ne k} (x_l - a_l b_l)$ over any
  commutative ring.
- `Papers.arxiv_2201_13225.det_proskuryakovMatrix_div`: rational formula (Eq. (2))
  for $\det(M)$ over a field when $x_k - a_k b_k \ne 0$ for all $k$.
- `Papers.arxiv_2201_13225.det_proskuryakovMatrix_ne_bookFormula`: explicit counterexample
  showing Proskuryakov's book formula with denominators $x_k$ differs from $\det(M)$.

## Source correspondence

From `Proskuryakov308-2022-01-18.tex` (`arXiv:2201.13225v1`):

- Eq. (1) (lines 94–103): `proskuryakovMatrix`.
- Eq. (2) (lines 105–108) and proof (lines 117–141):
  `proskuryakovMatrix_eq_diagonal_add_col_mul_row`, `det_proskuryakovMatrix_eq_sum`,
  `det_proskuryakovMatrix`, `det_proskuryakovMatrix_isUnit`, `det_proskuryakovMatrix_div`.
- Comparison with Proskuryakov's book formula (lines 109–110):
  `proskuryakovBookFormula`, `det_proskuryakovMatrix_ne_bookFormula`.

## Formalization Notes

None in this section; see `README.md#formalization-notes` for discrepancies in the
Fubini–Study section of `arXiv:2201.13225v1`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2201_13225

section Definition

/-- The square matrix of Problem 308 in Proskuryakov's linear algebra book, having diagonal
entries `x i` and off-diagonal entries `a i * b j` for `i ≠ j`. -/
def proskuryakovMatrix {n : Type*} [DecidableEq n] {R : Type*} [Mul R]
    (x a b : n → R) : Matrix n n R :=
  Matrix.of fun i j ↦ if i = j then x i else a i * b j

/-- Definitional unfolding of `proskuryakovMatrix`. -/
theorem proskuryakovMatrix_def {n : Type*} [DecidableEq n] {R : Type*} [Mul R]
    (x a b : n → R) :
    proskuryakovMatrix x a b = Matrix.of fun i j ↦ if i = j then x i else a i * b j := by
  rw [proskuryakovMatrix]

@[simp]
theorem proskuryakovMatrix_apply_same {n : Type*} [DecidableEq n] {R : Type*} [Mul R]
    (x a b : n → R) (i : n) :
    proskuryakovMatrix x a b i i = x i := by
  simp [proskuryakovMatrix_def]

@[simp]
theorem proskuryakovMatrix_apply_of_ne {n : Type*} [DecidableEq n] {R : Type*} [Mul R]
    (x a b : n → R) {i j : n} (hij : i ≠ j) :
    proskuryakovMatrix x a b i j = a i * b j := by
  simp [proskuryakovMatrix_def, hij]

/-- Decomposition of `proskuryakovMatrix x a b` as the sum of the diagonal matrix with entries
`x i - a i * b i` and the rank-one outer product `a ⬝ bᵀ`. -/
theorem proskuryakovMatrix_eq_diagonal_add_col_mul_row
    {n : Type*} [DecidableEq n] {R : Type*} [NonUnitalNonAssocRing R]
    (x a b : n → R) :
    proskuryakovMatrix x a b =
      Matrix.diagonal (fun i ↦ x i - a i * b i) +
        Matrix.replicateCol Unit a * Matrix.replicateRow Unit b := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply, h]

end Definition

section MultilinearityProof

private def colBranch {n : Type*} [DecidableEq n] {R : Type*} [CommRing R]
    (x a b : n → R) (j : n) : Bool → (n → R)
  | false => (x j - a j * b j) • Pi.single j 1
  | true => b j • a

private lemma colBranch_false_add_true {n : Type*} [DecidableEq n] {R : Type*} [CommRing R]
    (x a b : n → R) (j : n) :
    colBranch x a b j false + colBranch x a b j true = (proskuryakovMatrix x a b)ᵀ j := by
  ext i
  by_cases h : i = j
  · subst h
    simp [colBranch]
    ring
  · simp [colBranch, h, mul_comm]

private lemma detRowAlternating_colBranch_eq_zero_of_two_le
    {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (x a b : n → R) (c : n → Bool)
    (hc : 2 ≤ (Finset.univ.filter (fun j ↦ c j = true)).card) :
    Matrix.detRowAlternating (fun j ↦ colBranch x a b j (c j)) = 0 := by
  obtain ⟨j₁, hj₁, j₂, hj₂, hjne⟩ :=
    Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hc)
  have hc₁ : c j₁ = true := (Finset.mem_filter.mp hj₁).2
  have hc₂ : c j₂ = true := (Finset.mem_filter.mp hj₂).2
  let M : n → (n → R) := fun j ↦
    if j = j₁ then a else if j = j₂ then a else colBranch x a b j (c j)
  have hM₁ :
      (fun j ↦ colBranch x a b j (c j)) =
        Function.update (Function.update M j₁ (b j₁ • M j₁)) j₂ (b j₂ • M j₂) := by
    ext j i
    by_cases h2 : j = j₂
    · subst h2
      simp [M, hc₂, colBranch, hjne.symm]
    · by_cases h1 : j = j₁
      · subst h1
        simp [M, hc₁, colBranch, h2]
      · simp [M, h1, h2]
  have hM₂ :
      Function.update (Function.update M j₁ (b j₁ • M j₁)) j₂ (M j₂) =
        Function.update M j₁ (b j₁ • M j₁) := by
    ext j i
    by_cases h2 : j = j₂
    · subst h2
      simp [Function.update_of_ne hjne.symm]
    · simp [Function.update_of_ne h2]
  rw [hM₁]
  have hstep1 :
      Matrix.detRowAlternating
          (Function.update (Function.update M j₁ (b j₁ • M j₁)) j₂ (b j₂ • M j₂)) =
        b j₂ • Matrix.detRowAlternating
          (Function.update (Function.update M j₁ (b j₁ • M j₁)) j₂ (M j₂)) :=
    (Matrix.detRowAlternating : (n → R) [⋀^n]→ₗ[R] R).map_update_smul
      (Function.update M j₁ (b j₁ • M j₁)) j₂ (b j₂) (M j₂)
  rw [hstep1, hM₂]
  have hstep2 :
      Matrix.detRowAlternating (Function.update M j₁ (b j₁ • M j₁)) =
        b j₁ • Matrix.detRowAlternating (Function.update M j₁ (M j₁)) :=
    (Matrix.detRowAlternating : (n → R) [⋀^n]→ₗ[R] R).map_update_smul M j₁ (b j₁) (M j₁)
  rw [hstep2, Function.update_eq_self]
  have hzero : Matrix.detRowAlternating M = 0 := by
    refine Matrix.detRowAlternating.map_eq_zero_of_eq M ?_ hjne
    simp [M]
  rw [hzero, smul_zero, smul_zero]

private lemma detRowAlternating_colBranch_false
    {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (x a b : n → R) :
    Matrix.detRowAlternating (fun j ↦ colBranch x a b j false) =
      ∏ k : n, (x k - a k * b k) := by
  have hmat : (fun j ↦ colBranch x a b j false) =
      Matrix.diagonal (fun k ↦ x k - a k * b k) := by
    ext j i
    by_cases h : j = i
    · subst h
      simp [colBranch]
    · simp [colBranch, h, Ne.symm h]
  rw [hmat]
  change (Matrix.diagonal (fun k ↦ x k - a k * b k)).det = _
  exact Matrix.det_diagonal

private lemma detRowAlternating_single_update_row
    {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (a : n → R) (k : n) :
    Matrix.detRowAlternating
        (Function.update (fun j : n ↦ (Pi.single j (1 : R) : n → R)) k a) =
      a k := by
  change (Matrix.of
    (Function.update (fun j : n ↦ (Pi.single j (1 : R) : n → R)) k a)).det = a k
  rw [Matrix.det_apply']
  rw [Finset.sum_eq_single (1 : Equiv.Perm n)]
  · have hprod1 : ∏ i : n, Function.update (fun j : n ↦ (Pi.single j (1 : R) : n → R)) k a i i =
        a k := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i : n ↦ Function.update (fun j : n ↦ (Pi.single j (1 : R) : n → R)) k a i i)
        (Finset.mem_univ k)]
      have hrest :
          ∏ i ∈ Finset.univ.erase k,
              Function.update (fun j : n ↦ (Pi.single j (1 : R) : n → R)) k a i i =
            1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hik : i ≠ k := (Finset.mem_erase.mp hi).1
        simp [Function.update_of_ne hik]
      simp [hrest]
    simp [hprod1]
  · intro σ _ hσ
    have hex : ∃ m, σ m ≠ m := by
      by_contra hall
      push Not at hall
      exact hσ (Equiv.Perm.ext hall)
    obtain ⟨m, hm⟩ := hex
    have hex' : ∃ m' ≠ k, σ m' ≠ m' := by
      by_cases hmk : m = k
      · refine ⟨σ m, hmk ▸ hm, ?_⟩
        intro hfix
        exact hm (σ.injective hfix)
      · exact ⟨m, hmk, hm⟩
    obtain ⟨m', hm'k, hm'⟩ := hex'
    let i : n := σ⁻¹ m'
    have hσi : σ i = m' := σ.apply_symm_apply m'
    have hik : σ i ≠ k := hσi ▸ hm'k
    have hii : σ i ≠ i := by
      intro heq
      rw [hσi] at heq
      have hm'eq : m' = i := heq
      rw [← hm'eq] at hσi
      exact hm' hσi
    have hzero :
        Function.update (fun r : n ↦ (Pi.single r (1 : R) : n → R)) k a (σ i) i = 0 := by
      rw [Function.update_of_ne hik]
      exact Pi.single_eq_of_ne (Ne.symm hii) _
    have hprod :
        ∏ j : n,
          Function.update (fun r : n ↦ (Pi.single r (1 : R) : n → R)) k a (σ j) j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero
    simp [hprod]
  · intro h1
    exact absurd (Finset.mem_univ 1) h1

private lemma detRowAlternating_colBranch_single
    {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (x a b : n → R) (k : n) :
    Matrix.detRowAlternating
        (fun j ↦ colBranch x a b j (Function.update (fun _ ↦ false) k true j)) =
      a k * b k * ∏ l ∈ Finset.univ.erase k, (x l - a l * b l) := by
  let scale : n → R := fun j ↦ if j = k then b k else x j - a j * b j
  let base : n → (n → R) := Function.update (fun j : n ↦ (Pi.single j (1 : R) : n → R)) k a
  have hmat :
      (fun j ↦ colBranch x a b j (Function.update (fun _ ↦ false) k true j)) =
        fun j ↦ scale j • base j := by
    ext j i
    by_cases hjk : j = k
    · subst hjk
      simp [colBranch, scale, base]
    · simp [colBranch, scale, base, hjk]
  rw [hmat, Matrix.detRowAlternating.map_smul_univ, detRowAlternating_single_update_row]
  have hprod : (∏ j : n, scale j) = b k * ∏ l ∈ Finset.univ.erase k, (x l - a l * b l) := by
    rw [← Finset.mul_prod_erase Finset.univ scale (Finset.mem_univ k)]
    simp only [scale, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun l hl ↦ ?_
    have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
    simp [hlk]
  rw [hprod]
  ring

/-- Column-by-column multilinearity expansion of `det (proskuryakovMatrix x a b)` into the
all-diagonal term and the `n` single-rank-one-column terms. -/
theorem det_proskuryakovMatrix_eq_sum
    {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (x a b : n → R) :
    (proskuryakovMatrix x a b).det =
      Matrix.detRowAlternating (fun j ↦ (x j - a j * b j) • Pi.single j 1) +
        ∑ k : n, Matrix.detRowAlternating
          (Function.update (fun j ↦ (x j - a j * b j) • Pi.single j 1) k (b k • a)) := by
  rw [← Matrix.det_transpose]
  change Matrix.detRowAlternating (proskuryakovMatrix x a b)ᵀ = _
  have hrows : (proskuryakovMatrix x a b)ᵀ =
      fun j ↦ ∑ u ∈ (Finset.univ : Finset Bool), colBranch x a b j u := by
    ext j i
    rw [Fintype.sum_bool]
    simpa [add_comm] using (congrFun (colBranch_false_add_true x a b j) i).symm
  rw [hrows]
  have hmap :
      Matrix.detRowAlternating (fun j ↦ ∑ u ∈ (Finset.univ : Finset Bool), colBranch x a b j u) =
        ∑ c : n → Bool, Matrix.detRowAlternating (fun j ↦ colBranch x a b j (c j)) := by
    have hm :=
      (Matrix.detRowAlternating : (n → R) [⋀^n]→ₗ[R] R).toMultilinearMap.map_sum
        (fun (j : n) (u : Bool) ↦ colBranch x a b j u)
    simpa [Finset.univ_pi_univ] using hm
  rw [hmap]
  let S₀ : Finset (n → Bool) := {fun _ ↦ false}
  let S₁ : Finset (n → Bool) := Finset.univ.image (fun k ↦ Function.update (fun _ ↦ false) k true)
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_singleton_left, Finset.mem_image]
    rintro ⟨k, -, hk⟩
    have := congrFun hk k
    simp at this
  have hsplit : ∑ c : n → Bool, Matrix.detRowAlternating (fun j ↦ colBranch x a b j (c j)) =
      ∑ c ∈ S₀ ∪ S₁, Matrix.detRowAlternating (fun j ↦ colBranch x a b j (c j)) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_).symm
    rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hc
    push Not at hc
    obtain ⟨hc₀, hc₁⟩ := hc
    have hcard_ne_zero : (Finset.univ.filter (fun j ↦ c j = true)).card ≠ 0 := by
      intro h0
      apply hc₀
      ext j
      have hj : j ∉ Finset.univ.filter (fun j ↦ c j = true) := by
        rw [Finset.card_eq_zero.mp h0]
        exact Finset.notMem_empty j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hj
      exact hj
    have hcard_ne_one : (Finset.univ.filter (fun j ↦ c j = true)).card ≠ 1 := by
      intro h1
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1
      apply hc₁ k (Finset.mem_univ k)
      funext j
      by_cases hjk : j = k
      · subst hjk
        have hmem : j ∈ Finset.univ.filter (fun r ↦ c r = true) := by
          rw [hk]
          exact Finset.mem_singleton_self j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        simp [hmem]
      · have hnot : j ∉ Finset.univ.filter (fun r ↦ c r = true) := by
          rw [hk, Finset.mem_singleton]
          exact hjk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hnot
        simp [hjk, hnot]
    have htwo : 2 ≤ (Finset.univ.filter (fun j ↦ c j = true)).card := by
      omega
    exact detRowAlternating_colBranch_eq_zero_of_two_le x a b c htwo
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton]
  have hinj : Function.Injective (fun k : n ↦ Function.update (fun _ : n ↦ false) k true) := by
    intro k₁ k₂ hk
    have := congrFun hk k₁
    by_contra hne
    simp [hne] at this
  rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ hinj h)]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  ext j i
  by_cases hjk : j = k
  · subst hjk
    simp [colBranch]
  · simp [colBranch, hjk]

/-- Polynomial determinant identity for Proskuryakov's Problem 308 matrix over any commutative
ring `R`: `det M = ∏ k, (x k - a k * b k) + ∑ k, a k * b k * ∏ l ≠ k, (x l - a l * b l)`. -/
theorem det_proskuryakovMatrix
    {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (x a b : n → R) :
    (proskuryakovMatrix x a b).det =
      ∏ k : n, (x k - a k * b k) +
        ∑ k : n, a k * b k * ∏ l ∈ Finset.univ.erase k, (x l - a l * b l) := by
  rw [det_proskuryakovMatrix_eq_sum]
  have h0 : Matrix.detRowAlternating (fun j ↦ (x j - a j * b j) • Pi.single j 1) =
      ∏ k : n, (x k - a k * b k) := detRowAlternating_colBranch_false x a b
  rw [h0]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 :
      Function.update (fun j ↦ (x j - a j * b j) • (Pi.single j (1 : R) : n → R)) k (b k • a) =
        fun j ↦ colBranch x a b j (Function.update (fun _ ↦ false) k true j) := by
    ext j i
    by_cases hjk : j = k
    · subst hjk
      simp [colBranch]
    · simp [colBranch, hjk]
  rw [h1, detRowAlternating_colBranch_single]

/-- Multiplicative unit form of Proskuryakov's determinant formula over a commutative ring `R`
when every `x k - a k * b k` is a unit. -/
theorem det_proskuryakovMatrix_isUnit
    {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    {x a b : n → R} (hx : ∀ k : n, IsUnit (x k - a k * b k)) :
    (proskuryakovMatrix x a b).det =
      (∏ k : n, (x k - a k * b k)) *
        (1 + ∑ k : n, a k * b k * ((hx k).unit⁻¹ : Rˣ)) := by
  rw [det_proskuryakovMatrix, mul_add, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ x l - a l * b l) (Finset.mem_univ k)]
  have hunit : (x k - a k * b k) * (((hx k).unit⁻¹ : Rˣ) : R) = 1 := (hx k).mul_val_inv
  calc
    a k * b k * ∏ l ∈ Finset.univ.erase k, (x l - a l * b l)
      = a k * b k * ((x k - a k * b k) * (((hx k).unit⁻¹ : Rˣ) : R)) *
          ∏ l ∈ Finset.univ.erase k, (x l - a l * b l) := by rw [hunit, mul_one]
    _ = ((x k - a k * b k) * ∏ l ∈ Finset.univ.erase k, (x l - a l * b l)) *
          (a k * b k * (((hx k).unit⁻¹ : Rˣ) : R)) := by ring

/-- Rational determinant formula (Eq. (2)) for Proskuryakov's Problem 308 matrix over a
field `K` when `x k - a k * b k ≠ 0` for all `k`. -/
theorem det_proskuryakovMatrix_div
    {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]
    {x a b : n → K} (hx : ∀ k : n, x k - a k * b k ≠ 0) :
    (proskuryakovMatrix x a b).det =
      (∏ k : n, (x k - a k * b k)) *
        (1 + ∑ k : n, (a k * b k) / (x k - a k * b k)) := by
  have hu : ∀ k : n, IsUnit (x k - a k * b k) := fun k ↦ (hx k).isUnit
  rw [det_proskuryakovMatrix_isUnit hu]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [div_eq_mul_inv]
  congr 1
  exact (inv_eq_of_mul_eq_one_left (hu k).val_inv_mul).symm

end MultilinearityProof

section BookComparison

/-- The erroneous formula printed in Proskuryakov's book (`[MR797072, page 321]`), which retains
the prefactor `∏ k, (x k - a k * b k)` and uses denominators `x k` instead of `x k - a k * b k`. -/
def proskuryakovBookFormula {n : Type*} [Fintype n] {K : Type*} [Field K]
    (x a b : n → K) : K :=
  (∏ k : n, (x k - a k * b k)) * (1 + ∑ k : n, (a k * b k) / x k)

/-- Definitional unfolding of `proskuryakovBookFormula`. -/
theorem proskuryakovBookFormula_def {n : Type*} [Fintype n] {K : Type*} [Field K]
    (x a b : n → K) :
    proskuryakovBookFormula x a b =
      (∏ k : n, (x k - a k * b k)) * (1 + ∑ k : n, (a k * b k) / x k) := by
  rw [proskuryakovBookFormula]

/-- Explicit `2 × 2` rational witness showing that Proskuryakov's book formula (`2` at
`x = ![2, 2]`, `a = ![1, 1]`, `b = ![1, 1]`) differs from the actual determinant (`3`) of
`proskuryakovMatrix`. -/
theorem det_proskuryakovMatrix_ne_bookFormula :
    let x : Fin 2 → ℚ := ![2, 2]
    let a : Fin 2 → ℚ := ![1, 1]
    let b : Fin 2 → ℚ := ![1, 1]
    (proskuryakovMatrix x a b).det ≠ proskuryakovBookFormula x a b := by
  intro x a b
  have hdet : (proskuryakovMatrix x a b).det = 3 := by
    rw [det_proskuryakovMatrix]
    have h0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have h1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    simp only [Fin.prod_univ_two, Fin.isValue, Fin.sum_univ_two, h0, h1,
      Finset.prod_singleton]
    norm_num [x, a, b]
  have hbook : proskuryakovBookFormula x a b = 2 := by
    simp only [proskuryakovBookFormula, Fin.prod_univ_two, Fin.isValue, Fin.sum_univ_two]
    norm_num [x, a, b]
  rw [hdet, hbook]
  norm_num

end BookComparison

end Papers.arxiv_2201_13225
