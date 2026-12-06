module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Battarbee, Delaram Kahrobaei,
   Siamak F. Shahandashti, "Semidirect Product Key Exchange: the State of Play",
   arXiv:2202.05178v1, https://arxiv.org/abs/2202.05178v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_05178.Semidirect
public import Papers.arxiv_2202_05178.Platforms
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# The Telescoping Equality, MAKE Cryptanalysis, and MOBS Cryptanalysis

This module formalizes Section 3.4 of
*Semidirect Product Key Exchange: the State of Play* (`arXiv:2202.05178v1`, `main.tex:149-180`):

- **Section 3.4.1 (`main.tex:150-162`)**:
  - Counterexample to the literal equation in `main.tex:154` (`monico_literal_identity_false`) and
    its sharp repair (`monico_identity_repaired`).
  - The MAKE telescoping equality `H₁ A H₂ + M = H₁^x M H₂^x + A` (`make_telescoping_eq`,
    `make_recover_conjugate`).
  - Column-stacking vectorization (`makeVec`, `makeUnvec`) and the linear operator `L(Y)`
    (`makeL`), Cayley-Hamilton power reduction (`matrix_pow_linear_comb`,
    `make_cayley_hamilton_vector`), the kernel-transfer intermediary lemma (`makeL_kernel_shift`,
    `makeL_kernel_exchange`), and complete MAKE key recovery (`make_key_recovery`).
  - Injective algebra embedding of group-ring matrices `M_d(R[Γ]) ↪ M_{d|Γ|}(R)`
    (`groupRingToMatrix`, `matrixGroupRingEmbed`, `matrixGroupRingEmbed_injective`) enabling
    the Cayley-Hamilton MAKE attack over group rings (`make_over_groupRing_key_recovery`).
- **Section 3.4.2 (`main.tex:163-171`)**:
  - The general telescoping equality `φ(A) g = φ^x(g) A` for semigroups and monoids
    (`sdpke_telescoping_eq_semigroup`, `sdpke_telescoping_eq`).
  - Unique recovery in groups and right-cancellative monoids
    (`telescoping_unique_of_isRightCancelMul`, `telescoping_unique_in_group`) contrasted with
    non-uniqueness in matrix/MOBS semigroups (`telescoping_nonunique_in_mobs`).
- **Section 3.4.3 (`main.tex:172-180`)**:
  - Monico's generalized telescoping attack (`generalized_telescoping_attack_semigroup`,
    `generalized_telescoping_attack`): any endomorphism `ψ` commuting with `φ` and satisfying
    `ψ(g) A = φ(A) g` recovers `K = ψ(B) A`.
  - MOBS telescoping equality (`mobs_telescoping_eq`), permutation recovery when `M` separates
    bit positions (`mobs_perm_recovery`), and the left principal ideal solution-count identity
    `∑_{Z ∈ SA} |{Y ∈ S : Y A = Z}| = |S|` (`sum_card_telescopingSolutions_eq_card`,
    `exists_many_telescopingSolutions`).
-/

public section

namespace Papers.arxiv_2202_05178

open Matrix

/-! ### Section 3.4.1: Cryptanalysis of MAKE (`main.tex:150-162`) -/

/-- Counterexample to the literal equation in `main.tex:154`
(`H^n A H^n + ∑_{i=0}^{n-1} H^i M H^i = H A H + M`): in `M_2(ℤ_5)` with invertible `H = 1`,
`M = 1`, and `n = 2`, the left-hand side equals `4 • I` while the right-hand side equals `3 • I`.
The intended first term is `H^n M H^n` (`monico_identity_repaired`). -/
theorem monico_literal_identity_false :
    let H : Matrix (Fin 2) (Fin 2) (ZMod 5) := 1
    let M : Matrix (Fin 2) (Fin 2) (ZMod 5) := 1
    let A := makeExchangeValue H H M 2
    IsUnit H ∧ H ^ 2 * A * H ^ 2 + makeExchangeValue H H M 2 ≠ H * A * H + M := by
  intro H M A
  refine ⟨isUnit_one, fun h ↦ ?_⟩
  have hA : makeExchangeValue H H M 2 = (2 : Matrix (Fin 2) (Fin 2) (ZMod 5)) := by
    rw [makeExchangeValue_two]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have h00 := congrFun (congrFun h 0) 0
  dsimp only [A] at h00
  rw [hA] at h00
  simp only [H, M, one_pow, one_mul, mul_one, Matrix.add_apply, Matrix.ofNat_apply,
    Matrix.one_apply_eq] at h00
  revert h00
  decide

/-- The MAKE telescoping equality (`main.tex:156`): for any semiring `R`, matrices `H₁, H₂, M`,
exponent `x : ℕ`, and `A = ∑_{i=0}^{x-1} H₁^i M H₂^i`, we have `H₁ A H₂ + M = H₁^x M H₂^x + A`.
-/
theorem make_telescoping_eq {R : Type*} [Semiring R] {n : ℕ}
    (H₁ H₂ M : Matrix (Fin n) (Fin n) R) (x : ℕ) :
    H₁ * makeExchangeValue H₁ H₂ M x * H₂ + M =
      H₁ ^ x * M * H₂ ^ x + makeExchangeValue H₁ H₂ M x := by
  rw [← makeExchangeValue_succ, makeExchangeValue_succ_right, add_comm]

/-- Repaired Monico identity (`main.tex:154` with `H^n M H^n` in place of `H^n A H^n`). -/
theorem monico_identity_repaired {R : Type*} [Semiring R] {d : ℕ}
    (H M : Matrix (Fin d) (Fin d) R) (n : ℕ) :
    H ^ n * M * H ^ n + makeExchangeValue H H M n =
      H * makeExchangeValue H H M n * H + M :=
  (make_telescoping_eq H H M n).symm

/-- Unique additive recovery of `H₁^x M H₂^x` from public MAKE data `(H₁, H₂, M, A)`
(`main.tex:156-157`). -/
theorem make_recover_conjugate {R : Type*} [Ring R] {n : ℕ}
    (H₁ H₂ M : Matrix (Fin n) (Fin n) R) (x : ℕ) :
    H₁ ^ x * M * H₂ ^ x =
      H₁ * makeExchangeValue H₁ H₂ M x * H₂ + M - makeExchangeValue H₁ H₂ M x :=
  eq_sub_of_add_eq (make_telescoping_eq H₁ H₂ M x).symm

/-- Column-stacking vectorization `vec : M_n(R) → (Fin n × Fin n → R)` sending `X` to
`(col, row) ↦ X row col` (`main.tex:158`). -/
def makeVec {R : Type*} {n : ℕ} (X : Matrix (Fin n) (Fin n) R) : Fin n × Fin n → R :=
  fun p ↦ X p.2 p.1

/-- Inverse of `makeVec`, reshaping a column-stacked vector into an `n × n` matrix. -/
def makeUnvec {R : Type*} {n : ℕ} (v : Fin n × Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ v (j, i)

/-- `makeUnvec` is left inverse to `makeVec`. -/
@[simp]
theorem makeUnvec_makeVec {R : Type*} {n : ℕ} (X : Matrix (Fin n) (Fin n) R) :
    makeUnvec (makeVec X) = X := by
  ext i j
  rfl

/-- `makeVec` is left inverse to `makeUnvec`. -/
@[simp]
theorem makeVec_makeUnvec {R : Type*} {n : ℕ} (v : Fin n × Fin n → R) :
    makeVec (makeUnvec v) = v := by
  ext ⟨j, i⟩
  rfl

/-- `makeVec` is injective. -/
theorem makeVec_injective {R : Type*} {n : ℕ} :
    Function.Injective (makeVec (R := R) (n := n)) :=
  Function.LeftInverse.injective makeUnvec_makeVec

/-- `makeVec 0 = 0`. -/
@[simp]
theorem makeVec_zero {R : Type*} [Zero R] {n : ℕ} :
    makeVec (0 : Matrix (Fin n) (Fin n) R) = 0 := by
  rfl

/-- `makeVec` preserves matrix addition. -/
@[simp]
theorem makeVec_add {R : Type*} [Add R] {n : ℕ} (X Y : Matrix (Fin n) (Fin n) R) :
    makeVec (X + Y) = makeVec X + makeVec Y := by
  rfl

/-- The `n² × n²` linear-system matrix `L(Y)` from Brown-Koblitz-LeGrow (`main.tex:158`):
its `(row, (i, j))` entry is `(H₁^i * Y * H₂^j)` at coordinate `row`, so that
`L(Y) *ᵥ s = vec (∑_{i,j} s_{i,j} • H₁^i Y H₂^j)`. -/
def makeL {R : Type*} [Semiring R] {n : ℕ} (H₁ H₂ Y : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) R :=
  Matrix.of fun row col ↦ (H₁ ^ col.1.val * Y * H₂ ^ col.2.val) row.2 row.1

/-- Action of `makeL H₁ H₂ Y` on a coefficient vector `v : Fin n × Fin n → R` (`main.tex:158`). -/
theorem makeL_mulVec {R : Type*} [CommSemiring R] {n : ℕ}
    (H₁ H₂ Y : Matrix (Fin n) (Fin n) R) (v : Fin n × Fin n → R) :
    makeL H₁ H₂ Y *ᵥ v =
      makeVec (∑ col : Fin n × Fin n, v col • (H₁ ^ col.1.val * Y * H₂ ^ col.2.val)) := by
  ext ⟨j, i⟩
  simp only [Matrix.mulVec, dotProduct, makeL, Matrix.of_apply, makeVec, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun col _ ↦ ?_
  exact mul_comm _ _

/-- `makeL H₁ H₂` is additive in `Y` (`main.tex:159`). -/
theorem makeL_add {R : Type*} [Semiring R] {n : ℕ}
    (H₁ H₂ Y₁ Y₂ : Matrix (Fin n) (Fin n) R) :
    makeL H₁ H₂ (Y₁ + Y₂) = makeL H₁ H₂ Y₁ + makeL H₁ H₂ Y₂ := by
  ext row col
  simp only [makeL, Matrix.of_apply, Matrix.add_apply, mul_add, add_mul]

/-- `makeL H₁ H₂ 0 = 0`. -/
@[simp]
theorem makeL_zero {R : Type*} [Semiring R] {n : ℕ} (H₁ H₂ : Matrix (Fin n) (Fin n) R) :
    makeL H₁ H₂ 0 = 0 := by
  ext row col
  simp [makeL]

/-- `makeL H₁ H₂` preserves finite sums in `Y`. -/
theorem makeL_sum {R ι : Type*} [Semiring R] {n : ℕ}
    (H₁ H₂ : Matrix (Fin n) (Fin n) R) (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) R) :
    makeL H₁ H₂ (∑ i ∈ s, f i) = ∑ i ∈ s, makeL H₁ H₂ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, makeL_add, ih, Finset.sum_insert ha]

/-- Consequence of the Cayley-Hamilton theorem (`main.tex:157`): over any commutative ring `R`,
every power `H^x` of an `n × n` matrix `H` is an `R`-linear combination of `I, H, ..., H^(n-1)`.
-/
theorem matrix_pow_linear_comb {R : Type*} [CommRing R] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) R) (x : ℕ) :
    ∃ c : Fin n → R, H ^ x = ∑ i : Fin n, c i • H ^ i.val := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · refine ⟨0, ?_⟩
    exact Subsingleton.elim _ _
  · by_cases hn : n = 0
    · subst hn
      refine ⟨Fin.elim0, ?_⟩
      ext i
      exact Fin.elim0 i
    · let r : Polynomial R := Polynomial.X ^ x %ₘ H.charpoly
      have hpow : H ^ x = Polynomial.aeval H r := Matrix.pow_eq_aeval_mod_charpoly H x
      have hdeg : r.degree < H.charpoly.degree :=
        Polynomial.degree_modByMonic_lt (Polynomial.X ^ x) (Matrix.charpoly_monic H)
      have hchar_deg : H.charpoly.degree = n := by
        rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic H).ne_zero,
          Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      refine ⟨fun i ↦ r.coeff i.val, ?_⟩
      rw [hpow, Polynomial.aeval_eq_sum_range' (n := n)]
      · rw [Fin.sum_univ_eq_sum_range (fun i ↦ r.coeff i • H ^ i)]
      · rcases eq_or_ne r 0 with hr0 | hrne
        · rw [hr0, Polynomial.natDegree_zero]
          omega
        · rw [Polynomial.degree_eq_natDegree hrne, hchar_deg] at hdeg
          exact WithBot.coe_lt_coe.mp hdeg

/-- Existence of the universal Cayley-Hamilton vector `s` (`main.tex:157-158`):
dependent only on `H₁, H₂, x`, `s` satisfies `L(Y) *ᵥ s = vec(H₁^x Y H₂^x)` for every
`Y ∈ M_n(R)`. -/
theorem make_cayley_hamilton_vector {R : Type*} [CommRing R] {n : ℕ}
    (H₁ H₂ : Matrix (Fin n) (Fin n) R) (x : ℕ) :
    ∃ s : Fin n × Fin n → R,
      ∀ Y : Matrix (Fin n) (Fin n) R, makeL H₁ H₂ Y *ᵥ s = makeVec (H₁ ^ x * Y * H₂ ^ x) := by
  rcases matrix_pow_linear_comb H₁ x with ⟨c₁, hc₁⟩
  rcases matrix_pow_linear_comb H₂ x with ⟨c₂, hc₂⟩
  refine ⟨fun p ↦ c₁ p.1 * c₂ p.2, fun Y ↦ ?_⟩
  rw [makeL_mulVec]
  congr 1
  rw [hc₁, hc₂, Finset.sum_mul, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_assoc, mul_comm (c₁ i) (c₂ j)]

/-- Technical intermediary lemma (`main.tex:159`): if `L(M) *ᵥ u = 0`, then
`L(H₁^k M H₂^k) *ᵥ u = 0` for every `k : ℕ`. -/
theorem makeL_kernel_shift {R : Type*} [CommRing R] {n : ℕ}
    (H₁ H₂ M : Matrix (Fin n) (Fin n) R) (u : Fin n × Fin n → R)
    (hu : makeL H₁ H₂ M *ᵥ u = 0) (k : ℕ) :
    makeL H₁ H₂ (H₁ ^ k * M * H₂ ^ k) *ᵥ u = 0 := by
  have hsum0 : ∑ col : Fin n × Fin n, u col • (H₁ ^ col.1.val * M * H₂ ^ col.2.val) = 0 := by
    apply makeVec_injective
    rw [makeVec_zero, ← makeL_mulVec, hu]
  rw [makeL_mulVec, ← makeVec_zero]
  congr 1
  have hfactor :
      ∑ col : Fin n × Fin n, u col • (H₁ ^ col.1.val * (H₁ ^ k * M * H₂ ^ k) * H₂ ^ col.2.val) =
        H₁ ^ k * (∑ col : Fin n × Fin n, u col • (H₁ ^ col.1.val * M * H₂ ^ col.2.val)) *
          H₂ ^ k := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun col _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    have hc1 : H₁ ^ col.1.val * H₁ ^ k = H₁ ^ k * H₁ ^ col.1.val := by
      rw [← pow_add, ← pow_add, add_comm]
    have hc2 : H₂ ^ k * H₂ ^ col.2.val = H₂ ^ col.2.val * H₂ ^ k := by
      rw [← pow_add, ← pow_add, add_comm]
    calc
      H₁ ^ col.1.val * (H₁ ^ k * M * H₂ ^ k) * H₂ ^ col.2.val
          = (H₁ ^ col.1.val * H₁ ^ k) * M * (H₂ ^ k * H₂ ^ col.2.val) := by simp only [mul_assoc]
      _ = (H₁ ^ k * H₁ ^ col.1.val) * M * (H₂ ^ col.2.val * H₂ ^ k) := by rw [hc1, hc2]
      _ = H₁ ^ k * (H₁ ^ col.1.val * M * H₂ ^ col.2.val) * H₂ ^ k := by simp only [mul_assoc]
  rw [hfactor, hsum0, Matrix.mul_zero, Matrix.zero_mul]

/-- Kernel transfer to Bob's exchange value (`main.tex:159`): if `L(M) *ᵥ u = 0`, then
`L(B) *ᵥ u = 0` for `B = makeExchangeValue H₁ H₂ M y`. -/
theorem makeL_kernel_exchange {R : Type*} [CommRing R] {n : ℕ}
    (H₁ H₂ M : Matrix (Fin n) (Fin n) R) (u : Fin n × Fin n → R)
    (hu : makeL H₁ H₂ M *ᵥ u = 0) (y : ℕ) :
    makeL H₁ H₂ (makeExchangeValue H₁ H₂ M y) *ᵥ u = 0 := by
  rw [makeExchangeValue_eq_sum, makeL_sum, Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  exact makeL_kernel_shift H₁ H₂ M u hu k

/-- Brown-Koblitz-LeGrow MAKE key recovery attack (`main.tex:156-160`):
for any solution `t` to the public linear system `L(M) *ᵥ t = vec(H₁ A H₂ + M - A)` (which always
exists by `make_cayley_hamilton_vector`), evaluating `L(B) *ᵥ t` recovers `vec(H₁^x B H₂^x)` and
hence `unvec(L(B) *ᵥ t) + A` equals the exact shared secret key `K = H₁^x B H₂^x + A`. -/
theorem make_key_recovery {R : Type*} [CommRing R] {n : ℕ}
    (H₁ H₂ M : Matrix (Fin n) (Fin n) R) (x y : ℕ) (t : Fin n × Fin n → R)
    (ht : makeL H₁ H₂ M *ᵥ t =
      makeVec (H₁ * makeExchangeValue H₁ H₂ M x * H₂ + M - makeExchangeValue H₁ H₂ M x)) :
    makeL H₁ H₂ (makeExchangeValue H₁ H₂ M y) *ᵥ t =
        makeVec (H₁ ^ x * makeExchangeValue H₁ H₂ M y * H₂ ^ x) ∧
      makeUnvec (makeL H₁ H₂ (makeExchangeValue H₁ H₂ M y) *ᵥ t) + makeExchangeValue H₁ H₂ M x =
        H₁ ^ x * makeExchangeValue H₁ H₂ M y * H₂ ^ x + makeExchangeValue H₁ H₂ M x := by
  rcases make_cayley_hamilton_vector H₁ H₂ x with ⟨s, hs⟩
  let u := t - s
  have hu : makeL H₁ H₂ M *ᵥ u = 0 := by
    dsimp only [u]
    rw [Matrix.mulVec_sub, ht, ← make_recover_conjugate H₁ H₂ M x, hs M, sub_self]
  have hBu : makeL H₁ H₂ (makeExchangeValue H₁ H₂ M y) *ᵥ u = 0 :=
    makeL_kernel_exchange H₁ H₂ M u hu y
  have hBt : makeL H₁ H₂ (makeExchangeValue H₁ H₂ M y) *ᵥ t =
      makeVec (H₁ ^ x * makeExchangeValue H₁ H₂ M y * H₂ ^ x) := by
    have hsplit : t = s + u := by simp [u]
    rw [hsplit, Matrix.mulVec_add, hs, hBu, add_zero]
  refine ⟨hBt, ?_⟩
  rw [hBt, makeUnvec_makeVec]

/-! ### Group-Ring Matrix Embedding (`main.tex:161`) -/

/-- Left regular matrix representation `R[Γ] →ₐ[R] M_Γ(R)` sending `x` to the matrix
`(g, h) ↦ x.coeff (g * h⁻¹)` (`main.tex:161`). -/
def groupRingToMatrix {R Γ : Type*} [CommRing R] [Group Γ] [Fintype Γ] [DecidableEq Γ] :
    MonoidAlgebra R Γ →ₐ[R] Matrix Γ Γ R where
  toFun x := Matrix.of fun g h ↦ x.coeff (g * h⁻¹)
  map_one' := by
    ext g h
    simp only [Matrix.of_apply, Matrix.one_apply, MonoidAlgebra.one_def,
      MonoidAlgebra.coeff_single, Finsupp.single_apply, eq_comm (a := (1 : Γ)),
      mul_inv_eq_one]
  map_mul' x y := by
    ext g h
    simp only [Matrix.of_apply, Matrix.mul_apply, MonoidAlgebra.coeff_mul_apply_left]
    rw [Finsupp.sum_fintype _ _ (by intro; simp)]
    refine (Fintype.sum_equiv ((Equiv.inv Γ).trans (Equiv.mulLeft g)) _ _ ?_).symm
    intro k
    simp [mul_assoc]
  map_zero' := by
    ext g h
    simp
  map_add' x y := by
    ext g h
    simp
  commutes' r := by
    ext g h
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.of_apply,
      Matrix.one_apply, smul_eq_mul, MonoidAlgebra.coeff_smul, MonoidAlgebra.one_def,
      MonoidAlgebra.coeff_single, Finsupp.smul_single, smul_eq_mul, mul_one]
    by_cases hgh : g = h
    · subst hgh
      simp
    · have hne : (1 : Γ) ≠ g * h⁻¹ := fun heq ↦ hgh (mul_inv_eq_one.mp heq.symm)
      simp [hgh, hne]

/-- `groupRingToMatrix` is injective (`main.tex:161`). -/
theorem groupRingToMatrix_injective {R Γ : Type*} [CommRing R] [Group Γ] [Fintype Γ]
    [DecidableEq Γ] :
    Function.Injective (groupRingToMatrix (R := R) (Γ := Γ)) := by
  intro x y h
  ext g
  have hg := congrFun (congrFun h g) 1
  simpa [groupRingToMatrix] using hg

/-- Entrywise block-matrix embedding `M_d(R[Γ]) →ₐ[R] M_{Fin d × Γ}(R)` replacing each group-ring
entry with its left-regular matrix (`main.tex:161`). -/
def matrixGroupRingEmbed {R Γ : Type*} [CommRing R] [Group Γ] [Fintype Γ] [DecidableEq Γ]
    (d : ℕ) :
    Matrix (Fin d) (Fin d) (MonoidAlgebra R Γ) →ₐ[R] Matrix (Fin d × Γ) (Fin d × Γ) R where
  toFun A := Matrix.of fun p q ↦ groupRingToMatrix (A p.1 q.1) p.2 q.2
  map_one' := by
    ext ⟨i, g⟩ ⟨j, h⟩
    by_cases hij : i = j
    · subst hij
      simp [Matrix.one_apply, Prod.ext_iff]
    · simp [Matrix.one_apply, hij]
  map_mul' A B := by
    ext ⟨i, g⟩ ⟨j, h⟩
    simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, map_sum,
      Matrix.sum_apply, map_mul]
  map_zero' := by
    ext ⟨i, g⟩ ⟨j, h⟩
    simp
  map_add' A B := by
    ext ⟨i, g⟩ ⟨j, h⟩
    simp
  commutes' r := by
    ext ⟨i, g⟩ ⟨j, h⟩
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.of_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp [Prod.ext_iff, Matrix.one_apply]
    · simp [hij]

/-- `matrixGroupRingEmbed` is an injective `R`-algebra homomorphism (`main.tex:161`). -/
theorem matrixGroupRingEmbed_injective {R Γ : Type*} [CommRing R] [Group Γ] [Fintype Γ]
    [DecidableEq Γ] (d : ℕ) :
    Function.Injective (matrixGroupRingEmbed (R := R) (Γ := Γ) d) := by
  intro A B h
  refine Matrix.ext fun i j ↦ ?_
  apply groupRingToMatrix_injective
  ext g h'
  exact congrFun (congrFun h (i, g)) (j, h')

/-- Battarbee-Kahrobaei-Shahandashti attack on MAKE over group-ring matrices `M_d(R[Γ])`
(`main.tex:161`): transporting `(H₁, H₂, M, A, B)` into `M_{d|Γ|}(R)` via
`matrixGroupRingEmbed` (reindexed to `Fin (d * |Γ|)`) yields an injective embedding into a matrix
algebra over the commutative ring `R`, where Cayley-Hamilton key recovery uniquely determines the
shared secret key `K ∈ M_d(R[Γ])`. -/
theorem make_over_groupRing_key_recovery {R Γ : Type*} [CommRing R] [Group Γ] [Fintype Γ]
    [DecidableEq Γ] (d : ℕ) (H₁ H₂ M : Matrix (Fin d) (Fin d) (MonoidAlgebra R Γ)) (x y : ℕ) :
    let e : Fin d × Γ ≃ Fin (d * Fintype.card Γ) :=
      (Fintype.equivFin (Fin d × Γ)).trans (finCongr (by simp))
    let Φ : Matrix (Fin d) (Fin d) (MonoidAlgebra R Γ) →ₐ[R]
        Matrix (Fin (d * Fintype.card Γ)) (Fin (d * Fintype.card Γ)) R :=
      (Matrix.reindexAlgEquiv R R e).toAlgHom.comp (matrixGroupRingEmbed d)
    Function.Injective Φ ∧
      (∃ t : Fin (d * Fintype.card Γ) × Fin (d * Fintype.card Γ) → R,
        makeL (Φ H₁) (Φ H₂) (Φ M) *ᵥ t =
          makeVec (Φ H₁ * Φ (makeExchangeValue H₁ H₂ M x) * Φ H₂ + Φ M -
            Φ (makeExchangeValue H₁ H₂ M x))) ∧
      (∀ t : Fin (d * Fintype.card Γ) × Fin (d * Fintype.card Γ) → R,
        makeL (Φ H₁) (Φ H₂) (Φ M) *ᵥ t =
          makeVec (Φ H₁ * Φ (makeExchangeValue H₁ H₂ M x) * Φ H₂ + Φ M -
            Φ (makeExchangeValue H₁ H₂ M x)) →
        makeUnvec (makeL (Φ H₁) (Φ H₂) (Φ (makeExchangeValue H₁ H₂ M y)) *ᵥ t) +
            Φ (makeExchangeValue H₁ H₂ M x) =
          Φ (H₁ ^ x * makeExchangeValue H₁ H₂ M y * H₂ ^ x + makeExchangeValue H₁ H₂ M x)) := by
  intro e Φ
  have hinj : Function.Injective Φ :=
    (Matrix.reindexAlgEquiv R R e).injective.comp (matrixGroupRingEmbed_injective d)
  have hΦex : ∀ k, Φ (makeExchangeValue H₁ H₂ M k) = makeExchangeValue (Φ H₁) (Φ H₂) (Φ M) k := by
    intro k
    rw [makeExchangeValue_eq_sum, makeExchangeValue_eq_sum]
    simp [map_sum, map_mul, map_pow]
  refine ⟨hinj, ?_, ?_⟩
  · rcases make_cayley_hamilton_vector (Φ H₁) (Φ H₂) x with ⟨s, hs⟩
    refine ⟨s, ?_⟩
    rw [hΦex x, ← make_recover_conjugate (Φ H₁) (Φ H₂) (Φ M) x, hs (Φ M)]
  · intro t ht
    rw [hΦex x] at ht
    have hrec := (make_key_recovery (Φ H₁) (Φ H₂) (Φ M) x y t ht).2
    rw [hΦex x, hΦex y, map_add, map_mul, map_mul, map_pow, map_pow, hΦex y, hΦex x]
    exact hrec

/-! ### Section 3.4.2: The General Telescoping Attack (`main.tex:163-171`) -/

/-- The general telescoping equality in an arbitrary semigroup `G` (`main.tex:165`):
for `A = a_{x+1}`, `φ(A) * g = φ^{x+1}(g) * A`. -/
theorem sdpke_telescoping_eq_semigroup {G : Type*} [Semigroup G] (g : G) (φ : G →ₙ* G) (x : ℕ) :
    φ (sdpkePowerPos g φ x) * g = (φ^[x + 1]) g * sdpkePowerPos g φ x := by
  rw [← sdpkePowerPos_succ, sdpkePowerPos_succ_left]

/-- The general telescoping equality in an arbitrary monoid `G` (`main.tex:165`):
for `A = a_x`, `φ(A) * g = φ^x(g) * A`. -/
theorem sdpke_telescoping_eq {G : Type*} [Monoid G] (g : G) (φ : G →* G) (x : ℕ) :
    φ (sdpkePower g φ x) * g = (φ^[x]) g * sdpkePower g φ x := by
  rw [← sdpkePower_succ, sdpkePower_succ_left]

/-- Uniqueness of solutions to the telescoping equality in any right-cancellative monoid
(`main.tex:168`): if `φ(A) * g = Y * A`, then `Y = φ^x(g)`. -/
theorem telescoping_unique_of_isRightCancelMul {G : Type*} [Monoid G] [IsRightCancelMul G]
    (g : G) (φ : G →* G) (x : ℕ) {Y : G}
    (hY : φ (sdpkePower g φ x) * g = Y * sdpkePower g φ x) :
    Y = (φ^[x]) g := by
  have h := (sdpke_telescoping_eq g φ x).symm.trans hY
  exact mul_right_cancel h.symm

/-- Uniqueness of solutions to the telescoping equality in every group (`main.tex:168`). -/
theorem telescoping_unique_in_group {G : Type*} [Group G] (g : G) (φ : G →* G) (x : ℕ) {Y : G}
    (hY : φ (sdpkePower g φ x) * g = Y * sdpkePower g φ x) :
    Y = (φ^[x]) g :=
  telescoping_unique_of_isRightCancelMul g φ x hY

/-- Non-uniqueness of solutions to the telescoping equality in a matrix semigroup (`main.tex:168`,
`179`): in `MobsMatrix 2 2` with nontrivial bit permutation `σ = swap 0 1`, there exist a nonzero
matrix `M`, `A = a_1 = M`, and `Y ≠ h_σ(M)` satisfying `h_σ(A) * M = Y * A`. -/
theorem telescoping_nonunique_in_mobs :
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let h := (mobsPermAut 2 σ).toRingHom.toMonoidHom
    let b₀ : BitStringSemiring 2 := ⟨fun i ↦ decide (i = 0)⟩
    let M : MobsMatrix 2 2 := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then b₀ else 0
    let A := sdpkePower M h 1
    ∃ Y : MobsMatrix 2 2, Y ≠ h M ∧ h A * M = Y * A := by
  intro σ h b₀ M A
  let Y : MobsMatrix 2 2 :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then bitStringPermEquiv σ b₀
      else if i = 0 ∧ j = 1 then 1 else 0
  refine ⟨Y, ?_, ?_⟩
  · intro heq
    have h01 := congrArg (fun X : MobsMatrix 2 2 ↦ (X 0 1).bits 0) heq
    have hL : (Y 0 1).bits 0 = true := by
      simp [Y]
    have hR : (h M 0 1).bits 0 = false := by
      change (mobsPermAut 2 σ M 0 1).bits 0 = false
      rw [mobsPermAut_apply, bitStringPermEquiv_bits]
      simp [M]
    rw [hL, hR] at h01
    exact Bool.noConfusion h01
  · have hA : A = M := sdpkePower_one M h
    rw [hA]
    ext i j t
    simp only [Matrix.mul_apply, Fin.sum_univ_two, BitStringSemiring.add_bits,
      BitStringSemiring.mul_bits]
    change (((mobsPermAut 2 σ M i 0).bits t && (M 0 j).bits t) ||
        ((mobsPermAut 2 σ M i 1).bits t && (M 1 j).bits t)) =
      (((Y i 0).bits t && (M 0 j).bits t) || ((Y i 1).bits t && (M 1 j).bits t))
    simp only [mobsPermAut_apply, bitStringPermEquiv_bits, Matrix.of_apply, Y, M, b₀]
    fin_cases i <;> fin_cases j <;> fin_cases t <;> simp [σ]

/-! ### Section 3.4.3: Generalized Telescoping Attack and MOBS Cryptanalysis (`main.tex:172-180`) -/

/-- Monico's generalized telescoping attack in an arbitrary semigroup (`main.tex:173-175`):
if `ψ` is any multiplicative endomorphism of `G` commuting with `φ` such that `ψ(g) * A = φ(A) * g`
(where `A = a_{x+1}`), then for every `B = a_{y+1}`, `ψ(B) * A` recovers the exact shared key
`K = φ^{x+1}(B) * A`. -/
theorem generalized_telescoping_attack_semigroup {G : Type*} [Semigroup G]
    (g : G) (φ ψ : G →ₙ* G) (x y : ℕ)
    (hcomm : ∀ u : G, ψ (φ u) = φ (ψ u))
    (htele : ψ g * sdpkePowerPos g φ x = φ (sdpkePowerPos g φ x) * g) :
    ψ (sdpkePowerPos g φ y) * sdpkePowerPos g φ x =
      (φ^[x + 1]) (sdpkePowerPos g φ y) * sdpkePowerPos g φ x := by
  induction y with
  | zero =>
    rw [sdpkePowerPos_zero, htele, sdpke_telescoping_eq_semigroup]
  | succ k ih =>
    calc
      ψ (sdpkePowerPos g φ (k + 1)) * sdpkePowerPos g φ x
          = ψ (φ (sdpkePowerPos g φ k)) * (ψ g * sdpkePowerPos g φ x) := by
            rw [sdpkePowerPos_succ, map_mul, mul_assoc]
      _ = φ (ψ (sdpkePowerPos g φ k)) * (φ (sdpkePowerPos g φ x) * g) := by
            rw [hcomm, htele]
      _ = φ (ψ (sdpkePowerPos g φ k) * sdpkePowerPos g φ x) * g := by
            rw [← mul_assoc, ← map_mul]
      _ = φ ((φ^[x + 1]) (sdpkePowerPos g φ k) * sdpkePowerPos g φ x) * g := by
            rw [ih]
      _ = φ ((φ^[x + 1]) (sdpkePowerPos g φ k)) * (φ (sdpkePowerPos g φ x) * g) := by
            rw [map_mul, mul_assoc]
      _ = (φ^[x + 1]) (φ (sdpkePowerPos g φ k)) * ((φ^[x + 1]) g * sdpkePowerPos g φ x) := by
            rw [← Function.iterate_succ_apply' φ (x + 1), Function.iterate_succ_apply,
              sdpke_telescoping_eq_semigroup]
      _ = (φ^[x + 1]) (sdpkePowerPos g φ (k + 1)) * sdpkePowerPos g φ x := by
            have hiter_mul : ∀ m (u v : G), (φ^[m]) (u * v) = (φ^[m]) u * (φ^[m]) v := by
              intro m u v
              induction m with
              | zero => rfl
              | succ r ihr =>
                rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                  Function.iterate_succ_apply', ihr, map_mul]
            rw [sdpkePowerPos_succ, hiter_mul, mul_assoc]

/-- Monico's generalized telescoping attack in an arbitrary monoid (`main.tex:173-175`):
if `ψ : G →* G` commutes with `φ` and satisfies `ψ(g) * A = φ(A) * g` (where `A = a_x`), then
for every `B = a_y`, `ψ(B) * A` recovers the exact shared secret key `K = φ^x(B) * A`. -/
theorem generalized_telescoping_attack {G : Type*} [Monoid G]
    (g : G) (φ ψ : G →* G) (x y : ℕ)
    (hcomm : ∀ u : G, ψ (φ u) = φ (ψ u))
    (htele : ψ g * sdpkePower g φ x = φ (sdpkePower g φ x) * g) :
    ψ (sdpkePower g φ y) * sdpkePower g φ x =
      (φ^[x]) (sdpkePower g φ y) * sdpkePower g φ x := by
  induction y with
  | zero =>
    have hiter1 : ∀ m : ℕ, (φ^[m]) (1 : G) = 1 := by
      intro m
      induction m with
      | zero => rfl
      | succ r ihr => rw [Function.iterate_succ_apply', ihr, map_one]
    simp [hiter1]
  | succ k ih =>
    calc
      ψ (sdpkePower g φ (k + 1)) * sdpkePower g φ x
          = ψ (φ (sdpkePower g φ k)) * (ψ g * sdpkePower g φ x) := by
            rw [sdpkePower_succ, map_mul, mul_assoc]
      _ = φ (ψ (sdpkePower g φ k)) * (φ (sdpkePower g φ x) * g) := by
            rw [hcomm, htele]
      _ = φ (ψ (sdpkePower g φ k) * sdpkePower g φ x) * g := by
            rw [← mul_assoc, ← map_mul]
      _ = φ ((φ^[x]) (sdpkePower g φ k) * sdpkePower g φ x) * g := by
            rw [ih]
      _ = φ ((φ^[x]) (sdpkePower g φ k)) * (φ (sdpkePower g φ x) * g) := by
            rw [map_mul, mul_assoc]
      _ = (φ^[x]) (φ (sdpkePower g φ k)) * ((φ^[x]) g * sdpkePower g φ x) := by
            rw [← Function.iterate_succ_apply' φ x, Function.iterate_succ_apply,
              sdpke_telescoping_eq]
      _ = (φ^[x]) (sdpkePower g φ (k + 1)) * sdpkePower g φ x := by
            have hiter_mul : ∀ m (u v : G), (φ^[m]) (u * v) = (φ^[m]) u * (φ^[m]) v := by
              intro m u v
              induction m with
              | zero => rfl
              | succ r ihr =>
                rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                  Function.iterate_succ_apply', ihr, map_mul]
            rw [sdpkePower_succ, hiter_mul, mul_assoc]

/-- The MOBS telescoping equality `h(A) * M = h^x(M) * A` (`main.tex:178`). -/
theorem mobs_telescoping_eq {n k : ℕ} (σ : Equiv.Perm (Fin k)) (M : MobsMatrix n k) (x : ℕ) :
    let h := (mobsPermAut n σ).toRingHom.toMonoidHom
    h (sdpkePower M h x) * M = (h^[x]) M * sdpkePower M h x :=
  sdpke_telescoping_eq M (mobsPermAut n σ).toRingHom.toMonoidHom x

/-- Iterating `mobsPermAut n σ` `x` times coincides with `mobsPermAut n (σ ^ x)`. -/
theorem mobsPermAut_iterate {n k : ℕ} (σ : Equiv.Perm (Fin k)) (x : ℕ) (M : MobsMatrix n k) :
    ((mobsPermAut n σ).toRingHom.toMonoidHom^[x]) M = mobsPermAut n (σ ^ x) M := by
  induction x with
  | zero =>
    ext i j t
    simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ']
    ext i j t
    simp [Equiv.Perm.mul_apply]

/-- MOBS permutation recovery from `h^x(M)` (`main.tex:179`): if the bitstring entries of `M`
separate all bit positions in `Fin k`, then any permutation `τ` with `h_τ(M) = h_σ^x(M)` equals
`σ^x`, and hence `h_τ(B) * A` recovers the exact MOBS shared key `K`. -/
theorem mobs_perm_recovery {n k : ℕ} (σ τ : Equiv.Perm (Fin k)) (M : MobsMatrix n k) (x y : ℕ)
    (hsep : ∀ t₁ t₂ : Fin k, (∀ i j : Fin n, (M i j).bits t₁ = (M i j).bits t₂) → t₁ = t₂)
    (hmatch : mobsPermAut n τ M = ((mobsPermAut n σ).toRingHom.toMonoidHom^[x]) M) :
    τ = σ ^ x ∧
      let h := (mobsPermAut n σ).toRingHom.toMonoidHom
      mobsPermAut n τ (sdpkePower M h y) * sdpkePower M h x =
        (h^[x]) (sdpkePower M h y) * sdpkePower M h x := by
  rw [mobsPermAut_iterate] at hmatch
  have hτ : τ = σ ^ x := by
    have hinv : τ⁻¹ = (σ ^ x)⁻¹ := by
      refine Equiv.Perm.ext fun t ↦ ?_
      apply hsep
      intro i j
      have hbit := congrArg (fun X : MobsMatrix n k ↦ (X i j).bits t) hmatch
      simpa [mobsPermAut_apply, bitStringPermEquiv_bits] using hbit
    exact inv_injective hinv
  refine ⟨hτ, ?_⟩
  dsimp only
  rw [mobsPermAut_iterate, hτ]

/-- The left principal semigroup ideal `S * A = {Y * A | Y ∈ S}` generated by `A` in a finite
semigroup `S` (`main.tex:179`). -/
def leftPrincipalIdeal {S : Type*} [Semigroup S] [Fintype S] [DecidableEq S] (A : S) :
    Finset S :=
  Finset.univ.image (fun Y : S ↦ Y * A)

/-- The set of all solutions `Y ∈ S` to the equation `Y * A = Z` (`main.tex:179`). -/
def telescopingSolutions {S : Type*} [Semigroup S] [Fintype S] [DecidableEq S] (A Z : S) :
    Finset S :=
  Finset.univ.filter (fun Y : S ↦ Y * A = Z)

/-- Fiber-counting identity for left principal semigroup ideals (`main.tex:179`):
the sum of solution counts `|{Y ∈ S : Y * A = Z}|` over all `Z ∈ S * A` equals `|S|`, so the
average number of telescoping solutions is `|S| / |S * A|`. -/
theorem sum_card_telescopingSolutions_eq_card {S : Type*} [Semigroup S] [Fintype S]
    [DecidableEq S] (A : S) :
    ∑ Z ∈ leftPrincipalIdeal A, (telescopingSolutions A Z).card = Fintype.card S := by
  unfold leftPrincipalIdeal telescopingSolutions
  rw [← Finset.card_univ]
  symm
  refine Finset.card_eq_sum_card_fiberwise (f := fun Y : S ↦ Y * A)
    (t := Finset.univ.image (fun Y : S ↦ Y * A)) ?_
  intro Y hY
  exact Finset.mem_image_of_mem (fun Y : S ↦ Y * A) hY

/-- Pigeonhole consequence of `sum_card_telescopingSolutions_eq_card` (`main.tex:179`):
whenever `|S * A| * m < |S|`, there exists `Z ∈ S * A` admitting strictly more than `m` solutions
`Y ∈ S` to `Y * A = Z`. -/
theorem exists_many_telescopingSolutions {S : Type*} [Semigroup S] [Fintype S]
    [DecidableEq S] (A : S) (m : ℕ)
    (hsmall : (leftPrincipalIdeal A).card * m < Fintype.card S) :
    ∃ Z ∈ leftPrincipalIdeal A, m < (telescopingSolutions A Z).card := by
  by_contra h
  push Not at h
  have hsum : ∑ Z ∈ leftPrincipalIdeal A, (telescopingSolutions A Z).card ≤
      (leftPrincipalIdeal A).card * m := by
    calc
      ∑ Z ∈ leftPrincipalIdeal A, (telescopingSolutions A Z).card
          ≤ ∑ _Z ∈ leftPrincipalIdeal A, m := Finset.sum_le_sum h
      _ = (leftPrincipalIdeal A).card * m := by simp
  rw [sum_card_telescopingSolutions_eq_card] at hsum
  omega

end Papers.arxiv_2202_05178
