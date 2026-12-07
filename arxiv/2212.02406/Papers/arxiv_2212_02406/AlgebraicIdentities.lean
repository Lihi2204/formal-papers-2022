module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Engsig, Qingjie Yang,
   "Generalization of Higher Order Methods for Fast Iterative Matrix Inversion Suitable for GPU
   Acceleration", arXiv:2212.02406 (v3), https://arxiv.org/abs/2212.02406. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02406.Defs
public import PaperLib.NumericalAnalysis.LinearAlgebra.BenIsrael

/-!
# Nested Neumann Matrix Inversion: Algebraic Identities

This module proves the exact ring-theoretic and field-theoretic algebraic identities for the
Nested Neumann matrix inversion iteration and its special cases under standard Lean axioms:

1. **Truncated Neumann telescoping and Nested Neumann residual power laws**:
   `1 - neumannSeries W φ L * W = (1 - φ * W) ^ (L + 1)` and
   `1 - nestedNeumann W φ₀ L i * W = (1 - φ₀ * W) ^ ((L + 1) ^ i)`.
2. **Non-recursive product-of-sums representation**:
   `nestedNeumann W φ₀ L (i + 1)` as an ordered noncommutative product of commuting matrix
   polynomials `∑ m ∈ Finset.range (L + 1), (1 - φ₀ * W) ^ (m * (L + 1) ^ j)` times `φ₀`.
3. **Single truncated Neumann series reduction**:
   `nestedNeumann W φ₀ L i = neumannSeries W φ₀ ((L + 1) ^ i - 1)` via base-`(L + 1)` geometric
   series decomposition.
4. **Newton, Chebyshev, Ben-Israel–Cohen, and hybrid series identifications**:
   scalar field derivations of Newton and Chebyshev steps for `z ↦ z⁻¹ - w`, equivalence of
   `nestedNeumann` at depths `L = 1` and `L = 2` with `newtonIter`, `Matrix.benIsraelIter`, and
   `chebyshevIter`, and single-series orders for `chebyshevNeumannSeries` and
   `newtonNeumannSeries`.
5. **Binary power-of-two factorization and algorithm correctness**:
   factorization of `neumannSeries W φ (2 ^ s - 1)` into `s` commuting `(1 + P ^ (2 ^ k))` factors
   and exact algebraic equivalence of `alg1DenseNN` and `alg2SparseFactorizedNS` with
   `nestedNeumann` and `neumannSeries`.

## Main declarations

- `geom_sum_mul_one_sub`, `one_sub_mul_geom_sum`, `one_sub_neumannSeries_mul`: truncated Neumann
  telescoping identities.
- `one_sub_nestedNeumann_succ_mul`, `one_sub_nestedNeumann_mul`: residual power laws for
  `nestedNeumann`.
- `nestedNeumann_succ_eq_sum_mul`, `commute_nestedNeumann_factor`,
  `nestedNeumann_succ_eq_prod_sum`, `nestedNeumann_succ_eq_listProd_sum`: non-recursive product
  forms.
- `geom_sum_pow_mul_eq_range`, `nestedNeumann_eq_neumannSeries`,
  `nestedNeumann_succ_eq_neumannSeries`: single truncated Neumann series expansions.
- `scalar_newtonStep_inv`, `scalar_chebyshevStep_inv`, `newtonStep_eq_sub_mul`,
  `newtonStep_eq_benIsraelStep`, `newtonStep_eq_neumannSeries_one`,
  `nestedNeumann_one_eq_newtonIter`, `newtonIter_eq_benIsraelIter`,
  `nestedNeumann_one_eq_benIsraelIter`, `chebyshevStep_eq_neumannSeries_two`,
  `nestedNeumann_two_eq_chebyshevIter`, `chebyshevNeumannSeries_eq_neumannSeries`,
  `newtonNeumannSeries_eq_neumannSeries`: Newton, Chebyshev, and hybrid series identities.
- `geom_sum_two_mul`, `geom_sum_two_pow_eq_noncommProd`, `geom_sum_two_pow_eq_listProd`,
  `neumannSeries_two_pow_sub_one_eq_prod`, `neumannSeries_chebyshevIter_two_pow_sub_one`:
  binary power-of-two factorizations.
- `alg1DenseNNLoop_eq_nestedNeumann`, `alg1DenseNN_eq_nestedNeumann`,
  `alg2SparseLoop_eq_geom_sum_mul`, `alg2SparseFactorizedNS_eq_neumannSeries_mul`:
  functional algorithm correctness.

## Source correspondence

- `nestedNeumann.tex` (`arXiv:2212.02406v3`):
  - §2.1 NS, §2.4 NN Theorem, Appendix 2 Proof (Eqs. (1), (9), lines 55–59, 104–114, 335–428):
    `one_sub_neumannSeries_mul`, `one_sub_nestedNeumann_succ_mul`, `one_sub_nestedNeumann_mul`.
  - Corollary 1 (Eqs. (11), (36), (37), Appendix 3 Proof, lines 124–130, 430–466):
    `nestedNeumann_succ_eq_sum_mul`, `commute_nestedNeumann_factor`,
    `nestedNeumann_succ_eq_prod_sum`, `nestedNeumann_succ_eq_listProd_sum`.
  - Corollary 2 (Eqs. (13), (39), Appendix 4 Proof, lines 140–147, 468–493):
    `geom_sum_pow_mul_eq_range`, `nestedNeumann_eq_neumannSeries`,
    `nestedNeumann_succ_eq_neumannSeries`.
  - Corollary 4 (Eqs. (4)–(7), (17)–(19), lines 74–97, 170–192):
    `scalar_newtonStep_inv`, `scalar_chebyshevStep_inv`, `newtonStep_eq_sub_mul`,
    `newtonStep_eq_benIsraelStep`, `newtonStep_eq_neumannSeries_one`,
    `nestedNeumann_one_eq_newtonIter`, `newtonIter_eq_benIsraelIter`,
    `nestedNeumann_one_eq_benIsraelIter`, `chebyshevStep_eq_neumannSeries_two`,
    `nestedNeumann_two_eq_chebyshevIter`, `newtonIter_succ_eq_neumannSeries`,
    `chebyshevIter_succ_eq_neumannSeries`, `chebyshevNeumannSeries_eq_neumannSeries`,
    `newtonNeumannSeries_eq_neumannSeries`.
  - Corollary 6 (Eqs. (22), (51), (52), Appendix 7 Proof, lines 209–231, 580–595):
    `geom_sum_two_mul`, `geom_sum_two_pow_eq_noncommProd`, `geom_sum_two_pow_eq_listProd`,
    `neumannSeries_two_pow_sub_one_eq_prod`, `neumannSeries_chebyshevIter_two_pow_sub_one`.
  - §3 Pseudo Code (Algorithms 1 & 2, lines 234–275): `alg1DenseNNLoop_eq_nestedNeumann`,
    `alg1DenseNN_eq_nestedNeumann`, `alg2SparseLoop_eq_geom_sum_mul`,
    `alg2SparseFactorizedNS_eq_neumannSeries_mul`.
-/

public section

namespace Papers.arxiv_2212_02406

open scoped Matrix

/-! ### Helper identities for finite sums and noncommutative products -/

section Helpers

private lemma sum_range_mul_sum_range_eq {α : Type*} [NonUnitalNonAssocSemiring α]
    (f : ℕ → α) (a b : ℕ) :
    (∑ m ∈ Finset.range a, ∑ r ∈ Finset.range b, f (m * b + r)) =
      ∑ k ∈ Finset.range (a * b), f k := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]

private lemma noncommProd_range_succ {M : Type*} [Monoid M] (m : ℕ) (f : ℕ → M)
    (hcomm : ∀ j k, Commute (f j) (f k)) :
    (Finset.range (m + 1)).noncommProd f (fun j _ k _ _ ↦ hcomm j k) =
      f m * (Finset.range m).noncommProd f (fun j _ k _ _ ↦ hcomm j k) := by
  have hmem : m ∉ Finset.range m := Finset.notMem_range_self
  have hstep :
      (Finset.range (m + 1)).noncommProd f (fun j _ k _ _ ↦ hcomm j k) =
        (insert m (Finset.range m)).noncommProd f (fun j _ k _ _ ↦ hcomm j k) := by
    congr 1
    exact Finset.range_add_one
  rw [hstep]
  exact Finset.noncommProd_insert_of_notMem (Finset.range m) m f
    (fun j _ k _ _ ↦ hcomm j k) hmem

private lemma noncommProd_range_eq_listProd {M : Type*} [Monoid M] (m : ℕ) (f : ℕ → M)
    (hcomm : ∀ j k, Commute (f j) (f k)) :
    (Finset.range m).noncommProd f (fun j _ k _ _ ↦ hcomm j k) = ((List.range m).map f).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hcomm_left : Commute (f m) (((List.range m).map f).prod) := by
      refine Commute.list_prod_right _ _ fun x hx ↦ ?_
      rw [List.mem_map] at hx
      obtain ⟨j, _, rfl⟩ := hx
      exact hcomm m j
    rw [noncommProd_range_succ, ih, hcomm_left.eq, List.range_succ, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton]

end Helpers

/-! ### Truncated Neumann telescoping and Nested Neumann residual power laws -/

section ResidualPowerLaws

variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]

/-- Right telescoping identity for finite geometric matrix sums:
`(∑ k ∈ Finset.range (L + 1), P ^ k) * (1 - P) = 1 - P ^ (L + 1)`. -/
theorem geom_sum_mul_one_sub (P : Matrix n n R) (L : ℕ) :
    (∑ k ∈ Finset.range (L + 1), P ^ k) * (1 - P) = 1 - P ^ (L + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, Matrix.add_mul, ih, Matrix.mul_sub, Matrix.mul_one, ← pow_succ,
      sub_add_sub_cancel]

/-- Left telescoping identity for finite geometric matrix sums:
`(1 - P) * (∑ k ∈ Finset.range (L + 1), P ^ k) = 1 - P ^ (L + 1)`. -/
theorem one_sub_mul_geom_sum (P : Matrix n n R) (L : ℕ) :
    (1 - P) * (∑ k ∈ Finset.range (L + 1), P ^ k) = 1 - P ^ (L + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, Matrix.mul_add, ih, Matrix.sub_mul, Matrix.one_mul, ← pow_succ',
      sub_add_sub_cancel]

/-- Right residual identity for the `L`-th order truncated Neumann series:
`1 - neumannSeries W φ L * W = (1 - φ * W) ^ (L + 1)`. -/
theorem one_sub_neumannSeries_mul (W φ : Matrix n n R) (L : ℕ) :
    1 - neumannSeries W φ L * W = (1 - φ * W) ^ (L + 1) := by
  have hgeom := geom_sum_mul_one_sub (1 - φ * W) L
  rw [sub_sub_cancel] at hgeom
  rw [neumannSeries_def, Matrix.mul_assoc, hgeom, sub_sub_cancel]

/-- Single-step residual power law for Nested Neumann iteration:
`1 - nestedNeumann W φ₀ L (i + 1) * W = (1 - nestedNeumann W φ₀ L i * W) ^ (L + 1)`. -/
theorem one_sub_nestedNeumann_succ_mul (W φ₀ : Matrix n n R) (L i : ℕ) :
    1 - nestedNeumann W φ₀ L (i + 1) * W = (1 - nestedNeumann W φ₀ L i * W) ^ (L + 1) := by
  rw [nestedNeumann_succ, one_sub_neumannSeries_mul]

/-- Closed-form residual power law after `i` nests of depth `L`:
`1 - nestedNeumann W φ₀ L i * W = (1 - φ₀ * W) ^ ((L + 1) ^ i)`. -/
theorem one_sub_nestedNeumann_mul (W φ₀ : Matrix n n R) (L i : ℕ) :
    1 - nestedNeumann W φ₀ L i * W = (1 - φ₀ * W) ^ ((L + 1) ^ i) := by
  induction i with
  | zero => rw [nestedNeumann_zero, pow_zero, pow_one]
  | succ i ih =>
    rw [one_sub_nestedNeumann_succ_mul, ih, ← pow_mul, ← pow_succ]

end ResidualPowerLaws

/-! ### Non-recursive product-of-sums representation -/

section ProductRepresentation

variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]

/-- Expressing the `(i + 1)`-th Nested Neumann iterate in terms of the initial residual `1 - φ₀ * W`
and the `i`-th iterate `nestedNeumann W φ₀ L i`. -/
theorem nestedNeumann_succ_eq_sum_mul (W φ₀ : Matrix n n R) (L i : ℕ) :
    nestedNeumann W φ₀ L (i + 1) =
      (∑ k ∈ Finset.range (L + 1), (1 - φ₀ * W) ^ (k * (L + 1) ^ i)) *
        nestedNeumann W φ₀ L i := by
  rw [nestedNeumann_succ, neumannSeries_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_sub_nestedNeumann_mul, ← pow_mul, Nat.mul_comm]

private lemma commute_sum_pow (P : Matrix n n R) (s₁ s₂ : Finset ℕ) (f₁ f₂ : ℕ → ℕ) :
    Commute (∑ m ∈ s₁, P ^ f₁ m) (∑ m ∈ s₂, P ^ f₂ m) :=
  Commute.sum_left s₁ _ _ fun m₁ _ ↦
    Commute.sum_right s₂ _ _ fun m₂ _ ↦ Commute.pow_pow_self P (f₁ m₁) (f₂ m₂)

/-- Pairwise commutativity of the polynomial factors appearing in the non-recursive Nested
Neumann product expansion. -/
theorem commute_nestedNeumann_factor (P : Matrix n n R) (L j k : ℕ) :
    Commute (∑ m ∈ Finset.range (L + 1), P ^ (m * (L + 1) ^ j))
      (∑ m ∈ Finset.range (L + 1), P ^ (m * (L + 1) ^ k)) :=
  commute_sum_pow P _ _ _ _

/-- Non-recursive representation of `nestedNeumann W φ₀ L (i + 1)` as an order-independent
noncommutative product of `i + 1` commuting matrix polynomials multiplied on the right by `φ₀`. -/
theorem nestedNeumann_succ_eq_prod_sum (W φ₀ : Matrix n n R) (L i : ℕ) :
    nestedNeumann W φ₀ L (i + 1) =
      ((Finset.range (i + 1)).noncommProd
        (fun j ↦ ∑ m ∈ Finset.range (L + 1), (1 - φ₀ * W) ^ (m * (L + 1) ^ j))
        (fun j _ k _ _ ↦ commute_nestedNeumann_factor (1 - φ₀ * W) L j k)) * φ₀ := by
  induction i with
  | zero =>
    rw [nestedNeumann_succ_eq_sum_mul, nestedNeumann_zero, Finset.range_one,
      Finset.noncommProd_singleton]
  | succ i ih =>
    rw [nestedNeumann_succ_eq_sum_mul, ih, ← Matrix.mul_assoc,
      noncommProd_range_succ (i + 1) _ (commute_nestedNeumann_factor (1 - φ₀ * W) L)]

/-- Ordered list-product form of the non-recursive Nested Neumann expansion. -/
theorem nestedNeumann_succ_eq_listProd_sum (W φ₀ : Matrix n n R) (L i : ℕ) :
    nestedNeumann W φ₀ L (i + 1) =
      ((List.range (i + 1)).map
        (fun j ↦ ∑ m ∈ Finset.range (L + 1), (1 - φ₀ * W) ^ (m * (L + 1) ^ j))).prod * φ₀ := by
  rw [nestedNeumann_succ_eq_prod_sum]
  exact congrArg (· * φ₀)
    (noncommProd_range_eq_listProd (i + 1) _ (commute_nestedNeumann_factor (1 - φ₀ * W) L))

end ProductRepresentation

/-! ### Reduction of Nested Neumann to a single truncated Neumann series -/

section SingleNeumannSeries

variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]

/-- Base-`(L + 1)` digit-grouping identity for geometric matrix sums: multiplying the `i`-th
level polynomial by the partial sum of length `(L + 1) ^ i` yields the partial sum of length
`(L + 1) ^ (i + 1)`. -/
theorem geom_sum_pow_mul_eq_range (P : Matrix n n R) (L i : ℕ) :
    (∑ m ∈ Finset.range (L + 1), P ^ (m * (L + 1) ^ i)) *
      (∑ r ∈ Finset.range ((L + 1) ^ i), P ^ r) =
    ∑ r ∈ Finset.range ((L + 1) ^ (i + 1)), P ^ r := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, ← pow_add]
  rw [sum_range_mul_sum_range_eq (fun k ↦ P ^ k) (L + 1) ((L + 1) ^ i), ← pow_succ']

/-- Exact equivalence between `i` nests of Nested Neumann at depth `L` and a single truncated
Neumann series of order `(L + 1) ^ i - 1`. -/
theorem nestedNeumann_eq_neumannSeries (W φ₀ : Matrix n n R) (L i : ℕ) :
    nestedNeumann W φ₀ L i = neumannSeries W φ₀ ((L + 1) ^ i - 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hpos_i : 1 ≤ (L + 1) ^ i := Nat.one_le_pow i (L + 1) (Nat.succ_pos L)
    have hpos_succ : 1 ≤ (L + 1) ^ (i + 1) := Nat.one_le_pow (i + 1) (L + 1) (Nat.succ_pos L)
    rw [nestedNeumann_succ_eq_sum_mul, ih, neumannSeries_def, neumannSeries_def,
      Nat.sub_add_cancel hpos_i, Nat.sub_add_cancel hpos_succ, ← Matrix.mul_assoc,
      geom_sum_pow_mul_eq_range]

/-- Shifted index form of `nestedNeumann_eq_neumannSeries` at `i + 1` nests:
`nestedNeumann W φ₀ L (i + 1) = neumannSeries W φ₀ ((L + 1) ^ (i + 1) - 1)`. -/
theorem nestedNeumann_succ_eq_neumannSeries (W φ₀ : Matrix n n R) (L i : ℕ) :
    nestedNeumann W φ₀ L (i + 1) = neumannSeries W φ₀ ((L + 1) ^ (i + 1) - 1) :=
  nestedNeumann_eq_neumannSeries W φ₀ L (i + 1)

end SingleNeumannSeries

/-! ### Newton, Chebyshev, Ben-Israel–Cohen, and hybrid series identities -/

section NewtonAndChebyshev

/-- Scalar Newton step applied to `f(z) = z⁻¹ - w` simplifies to `z * (2 - w * z)`. -/
theorem scalar_newtonStep_inv {K : Type*} [Field K] {z : K} (hz : z ≠ 0) (w : K) :
    z - (z⁻¹ - w) / (-(z⁻¹ ^ 2)) = z * (2 - w * z) := by
  field_simp
  ring

/-- Scalar third-order Chebyshev step applied to `f(z) = z⁻¹ - w` simplifies to
`z * (3 - w * z * (3 - w * z))`. -/
theorem scalar_chebyshevStep_inv {K : Type*} [Field K] [NeZero (2 : K)] {z : K}
    (hz : z ≠ 0) (w : K) :
    z - (z⁻¹ - w) / (-(z⁻¹ ^ 2)) -
        (2 * z⁻¹ ^ 3 / (2 * (-(z⁻¹ ^ 2)))) * ((z⁻¹ - w) / (-(z⁻¹ ^ 2))) ^ 2 =
      z * (3 - w * z * (3 - w * z)) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  field_simp
  ring

section MatrixNewtonChebyshev

variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]

/-- Left-factored form of the Newton–Schulz step: `newtonStep W Z = (2 • 1 - Z * W) * Z`. -/
theorem newtonStep_eq_sub_mul (W Z : Matrix n n R) :
    newtonStep W Z = (2 • (1 : Matrix n n R) - Z * W) * Z := by
  rw [newtonStep_def, Matrix.mul_sub, Matrix.sub_mul, two_smul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]

/-- Exact identification of `newtonStep` with `Matrix.benIsraelStep`. -/
theorem newtonStep_eq_benIsraelStep (W Z : Matrix n n R) :
    newtonStep W Z = Matrix.benIsraelStep W Z := by
  rw [newtonStep_def, Matrix.benIsraelStep_def]

/-- A single Newton–Schulz step coincides with the first-order truncated Neumann series
`neumannSeries W Z 1`. -/
theorem newtonStep_eq_neumannSeries_one (W Z : Matrix n n R) :
    newtonStep W Z = neumannSeries W Z 1 := by
  rw [neumannSeries_succ, neumannSeries_zero, pow_one, newtonStep_eq_sub_mul, two_smul,
    add_sub_assoc, Matrix.add_mul, Matrix.one_mul]

/-- Nested Neumann iteration of inception depth `L = 1` coincides with Newton iteration. -/
theorem nestedNeumann_one_eq_newtonIter (W φ₀ : Matrix n n R) (i : ℕ) :
    nestedNeumann W φ₀ 1 i = newtonIter W φ₀ i := by
  induction i with
  | zero => rw [nestedNeumann_zero, newtonIter_zero]
  | succ i ih => rw [nestedNeumann_succ, newtonIter_succ, ih, newtonStep_eq_neumannSeries_one]

/-- Iterated Newton step initialized at `(α : 𝕜) • Aᴴ` coincides with `Matrix.benIsraelIter`. -/
theorem newtonIter_eq_benIsraelIter {𝕜 : Type*} [RCLike 𝕜] (A : Matrix n n 𝕜) (α : ℝ) (i : ℕ) :
    newtonIter A ((α : 𝕜) • Aᴴ) i = Matrix.benIsraelIter A α i := by
  induction i with
  | zero => rw [newtonIter_zero, Matrix.benIsraelIter_zero]
  | succ i ih => rw [newtonIter_succ, Matrix.benIsraelIter_succ, ih, newtonStep_eq_benIsraelStep]

/-- Nested Neumann iteration of depth `L = 1` initialized at `(α : 𝕜) • Aᴴ` coincides with
`Matrix.benIsraelIter`. -/
theorem nestedNeumann_one_eq_benIsraelIter {𝕜 : Type*} [RCLike 𝕜] (A : Matrix n n 𝕜) (α : ℝ)
    (i : ℕ) :
    nestedNeumann A ((α : 𝕜) • Aᴴ) 1 i = Matrix.benIsraelIter A α i := by
  rw [nestedNeumann_one_eq_newtonIter, newtonIter_eq_benIsraelIter]

/-- A single third-order Chebyshev step coincides with the second-order truncated Neumann series
`neumannSeries W Z 2`. -/
theorem chebyshevStep_eq_neumannSeries_two (W Z : Matrix n n R) :
    chebyshevStep W Z = neumannSeries W Z 2 := by
  have h1 : (1 - Z * W) ^ 2 = 1 - Z * W - Z * W + Z * W * (Z * W) := by
    rw [sq, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
    abel
  rw [chebyshevStep_def, neumannSeries_succ, neumannSeries_succ, neumannSeries_zero, pow_one, h1,
    three_nsmul]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_assoc]
  abel

/-- Nested Neumann iteration of inception depth `L = 2` coincides with third-order Chebyshev
iteration. -/
theorem nestedNeumann_two_eq_chebyshevIter (W φ₀ : Matrix n n R) (i : ℕ) :
    nestedNeumann W φ₀ 2 i = chebyshevIter W φ₀ i := by
  induction i with
  | zero => rw [nestedNeumann_zero, chebyshevIter_zero]
  | succ i ih =>
    rw [nestedNeumann_succ, chebyshevIter_succ, ih, chebyshevStep_eq_neumannSeries_two]

/-- `i` steps of Newton iteration equal a truncated Neumann series of order `2 ^ i - 1`. -/
theorem newtonIter_eq_neumannSeries (W φ₀ : Matrix n n R) (i : ℕ) :
    newtonIter W φ₀ i = neumannSeries W φ₀ (2 ^ i - 1) := by
  rw [← nestedNeumann_one_eq_newtonIter, nestedNeumann_eq_neumannSeries]

/-- `i + 1` steps of Newton iteration equal a truncated Neumann series of order
`2 ^ (i + 1) - 1`. -/
theorem newtonIter_succ_eq_neumannSeries (W φ₀ : Matrix n n R) (i : ℕ) :
    newtonIter W φ₀ (i + 1) = neumannSeries W φ₀ (2 ^ (i + 1) - 1) :=
  newtonIter_eq_neumannSeries W φ₀ (i + 1)

/-- `i` steps of Chebyshev iteration equal a truncated Neumann series of order `3 ^ i - 1`. -/
theorem chebyshevIter_eq_neumannSeries (W φ₀ : Matrix n n R) (i : ℕ) :
    chebyshevIter W φ₀ i = neumannSeries W φ₀ (3 ^ i - 1) := by
  rw [← nestedNeumann_two_eq_chebyshevIter, nestedNeumann_eq_neumannSeries]

/-- `i + 1` steps of Chebyshev iteration equal a truncated Neumann series of order
`3 ^ (i + 1) - 1`. -/
theorem chebyshevIter_succ_eq_neumannSeries (W φ₀ : Matrix n n R) (i : ℕ) :
    chebyshevIter W φ₀ (i + 1) = neumannSeries W φ₀ (3 ^ (i + 1) - 1) :=
  chebyshevIter_eq_neumannSeries W φ₀ (i + 1)

/-- Composition law for truncated Neumann series: an outer `T`-order Neumann series using an
inner `M`-order Neumann series as preconditioner equals a single Neumann series of order
`(T + 1) * (M + 1) - 1`. -/
theorem neumannSeries_neumannSeries (W φ₀ : Matrix n n R) (T M : ℕ) :
    neumannSeries W (neumannSeries W φ₀ M) T = neumannSeries W φ₀ ((T + 1) * (M + 1) - 1) := by
  have hpos : 1 ≤ (T + 1) * (M + 1) :=
    Nat.mul_pos (Nat.succ_pos T) (Nat.succ_pos M)
  have houter := neumannSeries_def W (neumannSeries W φ₀ M) T
  have hinner := neumannSeries_def W φ₀ M
  have hres : ∀ k : ℕ, (1 - neumannSeries W φ₀ M * W) ^ k = (1 - φ₀ * W) ^ (k * (M + 1)) := by
    intro k
    rw [one_sub_neumannSeries_mul, ← pow_mul, Nat.mul_comm]
  rw [houter]
  simp_rw [hres]
  rw [hinner, ← Matrix.mul_assoc, neumannSeries_def, Nat.sub_add_cancel hpos]
  congr 1
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, ← pow_add]
  exact sum_range_mul_sum_range_eq (fun j ↦ (1 - φ₀ * W) ^ j) (T + 1) (M + 1)

/-- Hybrid Chebyshev–Neumann series (`chebyshevNeumannSeries W φ₀ i T`) equals a single
truncated Neumann series of order `(T + 1) * 3 ^ (i + 1) - 1`. -/
theorem chebyshevNeumannSeries_eq_neumannSeries (W φ₀ : Matrix n n R) (i T : ℕ) :
    chebyshevNeumannSeries W φ₀ i T = neumannSeries W φ₀ ((T + 1) * 3 ^ (i + 1) - 1) := by
  rw [chebyshevNeumannSeries_def, chebyshevIter_succ_eq_neumannSeries, neumannSeries_neumannSeries,
    Nat.sub_add_cancel (Nat.one_le_pow (i + 1) 3 (by decide))]

/-- Hybrid Newton–Neumann series (`newtonNeumannSeries W φ₀ i T`) equals a single truncated
Neumann series of order `(T + 1) * 2 ^ (i + 1) - 1`. -/
theorem newtonNeumannSeries_eq_neumannSeries (W φ₀ : Matrix n n R) (i T : ℕ) :
    newtonNeumannSeries W φ₀ i T = neumannSeries W φ₀ ((T + 1) * 2 ^ (i + 1) - 1) := by
  rw [newtonNeumannSeries_def, newtonIter_succ_eq_neumannSeries, neumannSeries_neumannSeries,
    Nat.sub_add_cancel (Nat.one_le_pow (i + 1) 2 (by decide))]

end MatrixNewtonChebyshev

end NewtonAndChebyshev

/-! ### Binary power-of-two factorization of truncated Neumann series -/

section BinaryFactorization

variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]

/-- Halving identity for finite geometric matrix sums of even length `2 * m`:
`∑ k ∈ Finset.range (2 * m), P ^ k = (1 + P ^ m) * ∑ k ∈ Finset.range m, P ^ k`. -/
theorem geom_sum_two_mul (P : Matrix n n R) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), P ^ k = (1 + P ^ m) * ∑ k ∈ Finset.range m, P ^ k := by
  rw [two_mul, Finset.sum_range_add, one_add_mul, Finset.mul_sum]
  simp_rw [pow_add]

/-- Commutativity of any two binomial factors `1 + P ^ a` and `1 + P ^ b`. -/
theorem commute_one_add_pow (P : Matrix n n R) (a b : ℕ) :
    Commute (1 + P ^ a) (1 + P ^ b) :=
  (Commute.one_left _).add_left ((Commute.one_right _).add_right (Commute.pow_pow_self P a b))

/-- Binary factorization of a geometric matrix sum of length `2 ^ s` as a noncommutative product
of `s` commuting factors `1 + P ^ (2 ^ k)`. -/
theorem geom_sum_two_pow_eq_noncommProd (P : Matrix n n R) (s : ℕ) :
    ∑ k ∈ Finset.range (2 ^ s), P ^ k =
      (Finset.range s).noncommProd (fun k ↦ 1 + P ^ (2 ^ k))
        (fun a _ b _ _ ↦ commute_one_add_pow P (2 ^ a) (2 ^ b)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', geom_sum_two_mul, ih,
      noncommProd_range_succ s _ (fun a b ↦ commute_one_add_pow P (2 ^ a) (2 ^ b))]

/-- Ordered list-product form of the binary geometric sum factorization. -/
theorem geom_sum_two_pow_eq_listProd (P : Matrix n n R) (s : ℕ) :
    ∑ k ∈ Finset.range (2 ^ s), P ^ k =
      ((List.range s).map (fun k ↦ 1 + P ^ (2 ^ k))).prod := by
  rw [geom_sum_two_pow_eq_noncommProd]
  exact noncommProd_range_eq_listProd s _ (fun a b ↦ commute_one_add_pow P (2 ^ a) (2 ^ b))

/-- Binary factorization of the `(2 ^ s - 1)`-th order truncated Neumann series into `s`
commuting factors `1 + (1 - φ * W) ^ (2 ^ k)` multiplied by `φ`. -/
theorem neumannSeries_two_pow_sub_one_eq_prod (W φ : Matrix n n R) (s : ℕ) :
    neumannSeries W φ (2 ^ s - 1) =
      ((Finset.range s).noncommProd (fun k ↦ 1 + (1 - φ * W) ^ (2 ^ k))
        (fun a _ b _ _ ↦ commute_one_add_pow (1 - φ * W) (2 ^ a) (2 ^ b))) * φ := by
  rw [neumannSeries_def, Nat.sub_add_cancel Nat.one_le_two_pow, geom_sum_two_pow_eq_noncommProd]

/-- Combined Chebyshev-preconditioned factorized Neumann series: applying a `(2 ^ s - 1)`-order
Neumann series after `i` Chebyshev steps yields a truncated Neumann series of order
`2 ^ s * 3 ^ i - 1`. -/
theorem neumannSeries_chebyshevIter_two_pow_sub_one (W φ₀ : Matrix n n R) (i s : ℕ) :
    neumannSeries W (chebyshevIter W φ₀ i) (2 ^ s - 1) =
      neumannSeries W φ₀ (2 ^ s * 3 ^ i - 1) := by
  rw [chebyshevIter_eq_neumannSeries, neumannSeries_neumannSeries,
    Nat.sub_add_cancel Nat.one_le_two_pow,
    Nat.sub_add_cancel (Nat.one_le_pow i 3 (by decide))]

end BinaryFactorization

/-! ### Algebraic correctness of Algorithms 1 and 2 -/

section Algorithms

variable {n k 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- The inner loop of the dense Nested Neumann algorithm (`alg1DenseNNLoop`) computes
`nestedNeumann Wtilde 1 L i`. -/
theorem alg1DenseNNLoop_eq_nestedNeumann (Wtilde : Matrix n n 𝕜) (L i : ℕ) :
    alg1DenseNNLoop Wtilde L i = nestedNeumann Wtilde 1 L i := by
  induction i with
  | zero => rw [alg1DenseNNLoop_zero, nestedNeumann_zero]
  | succ i ih => rw [alg1DenseNNLoop_succ, nestedNeumann_succ, neumannSeries_def, ih]

/-- Exact algebraic specification of `alg1DenseNN`: it returns
`nestedNeumann (W.trace⁻¹ • W) 1 L i * (W.trace⁻¹ • 1)`. -/
theorem alg1DenseNN_eq_nestedNeumann (W : Matrix n n 𝕜) (L i : ℕ) :
    alg1DenseNN W L i =
      nestedNeumann (W.trace⁻¹ • W) 1 L i * (W.trace⁻¹ • (1 : Matrix n n 𝕜)) := by
  rw [alg1DenseNN_def, alg1DenseNNLoop_eq_nestedNeumann]

/-- The squaring loop of the sparse binary-factored solver (`alg2SparseLoop`) multiplies `B` on
the left by `∑ m ∈ Finset.range (2 ^ s), (1 - Wtilde) ^ m`. -/
theorem alg2SparseLoop_eq_geom_sum_mul (Wtilde : Matrix n n 𝕜) (B : Matrix n k 𝕜) (s : ℕ) :
    alg2SparseLoop Wtilde B s = (∑ m ∈ Finset.range (2 ^ s), (1 - Wtilde) ^ m) * B := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [alg2SparseLoop_succ, ih, ← Matrix.mul_assoc, ← Matrix.add_mul, ← one_add_mul,
      ← geom_sum_two_mul, ← pow_succ']

/-- Exact algebraic specification of `alg2SparseFactorizedNS`: it returns
`neumannSeries (W.trace⁻¹ • W) 1 (2 ^ s - 1) * (W.trace⁻¹ • B)`. -/
theorem alg2SparseFactorizedNS_eq_neumannSeries_mul (W : Matrix n n 𝕜) (B : Matrix n k 𝕜)
    (s : ℕ) :
    alg2SparseFactorizedNS W B s =
      neumannSeries (W.trace⁻¹ • W) 1 (2 ^ s - 1) * (W.trace⁻¹ • B) := by
  rw [alg2SparseFactorizedNS_def, alg2SparseLoop_eq_geom_sum_mul, neumannSeries_def,
    Nat.sub_add_cancel Nat.one_le_two_pow, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_smul]

end Algorithms

end Papers.arxiv_2212_02406
