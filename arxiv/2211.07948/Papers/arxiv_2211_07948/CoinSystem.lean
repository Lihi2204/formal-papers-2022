module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Wang, "The uniform measure for quantum
   walk on hypercube: A quantum Bernoulli noises approach", arXiv:2211.07948 (arXiv:2211.07948v1),
   https://arxiv.org/abs/2211.07948, DOI: https://doi.org/10.1063/5.0070451. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Coin Operator Systems on Hilbert Spaces

Formalization under standard Lean axioms of Subsection 3.2 (*Coin operator system*, lines 304–394
of `main.tex`) of Ce Wang, *The uniform measure for quantum walk on
hypercube: A quantum Bernoulli noises approach*, `arXiv:2211.07948v1`.

Although the paper states standing separability and dimension bounds
($\dim \mathcal{K} \ge n + 1$) for the coin space $\mathcal{K}$ in Subsection 3.2, none of the
definitions, algebraic identities, or characterization proofs in Subsection 3.2 use separability,
finite dimensionality, or a lower bound on the Hilbert dimension. All operator-theoretic
definitions and theorems in this module are therefore proved at full generality for an arbitrary
complex Hilbert space `K`, accompanied by the explicit standard-basis rank-one
coordinate-projection coin operator system on `EuclideanSpace ℂ (Fin (n + 1))`.

## Main declarations

* `isCoinOperatorSystem`: coin operator system predicate on `Fin (n + 1) → K →L[ℂ] K` requiring
  `∑ k, C k ∈ unitary (K →L[ℂ] K)` and pairwise orthogonality `star (C j) * C k = 0` and
  `C j * star (C k) = 0` for `j ≠ k`.
* `sum_star_mul_self_of_isCoinOperatorSystem`, `sum_mul_star_self_of_isCoinOperatorSystem`,
  `mul_star_mul_self_of_isCoinOperatorSystem`,
  `isStarProjection_star_mul_self_of_isCoinOperatorSystem`,
  `isStarProjection_mul_star_self_of_isCoinOperatorSystem`:
  partition-of-unity, partial-isometry, and star-projection identities for coin operator systems.
* `isResolutionOfIdentity`: finite resolution of the identity by pairwise orthogonal star
  projections summing to `1`.
* `isCoinOperatorSystem_iff_exists_unitary_resolution`: equivalence between coin operator systems
  `C` and factorizations `C k = P k * U` with `U` unitary and `P` a resolution of the identity.
* `hypercubeSign`: vertex sign function `ε_τ(k) = 2 * (if k ∈ τ then 1 else 0) - 1` taking values
  in `{-1, 1}`, together with `prod_hypercubeSign_eq_neg_one_pow`.
* `weightedCoinSum`, `weightedCoinSum_mem_unitary`, `weightedCoinSum_pow_mem_unitary`,
  `norm_eigenvalue_eq_one_of_isCoinOperatorSystem`,
  `conj_mul_eigenvalue_eq_one_of_isCoinOperatorSystem`:
  the `ε_τ`-weighted sum `U_τ^(C) = ∑ k, ε_τ(k) • C k`, its unitarity, unitarity of its powers,
  and unit-modulus properties of its eigenvalues.
* `coordProjCoin`, `isCoinOperatorSystem_coordProjCoin`, `coordProjCoin_ne_zero`,
  `hasEigenvector_weightedCoinSum_coordProjCoin`:
  concrete non-degenerate coordinate-projection coin operator system on
  `EuclideanSpace ℂ (Fin (n + 1))`.

## Source correspondence

* Subsection 3.2 (lines 304–394 of `main.tex`):
  - Definition 3.2 (lines 314–321): `isCoinOperatorSystem`.
  - Immediate identities and projection properties (lines 323–330):
    `sum_star_mul_self_of_isCoinOperatorSystem`, `sum_mul_star_self_of_isCoinOperatorSystem`,
    `mul_star_mul_self_of_isCoinOperatorSystem`,
    `isStarProjection_star_mul_self_of_isCoinOperatorSystem`,
    `isStarProjection_mul_star_self_of_isCoinOperatorSystem`.
  - Resolution of the identity (lines 331–333): `isResolutionOfIdentity`.
  - Theorem 3.4 (lines 337–359): `isCoinOperatorSystem_iff_exists_unitary_resolution`.
  - Vertex indicator sign $\varepsilon_\tau(k)$ (lines 361–366, 538–540):
    `hypercubeSign`, `prod_hypercubeSign_eq_neg_one_pow`.
  - Definition 3.3 (lines 368–374): `weightedCoinSum`.
  - Proposition 3.5 (lines 376–392): `weightedCoinSum_mem_unitary`.
-/

public section

namespace Papers.arxiv_2211_07948

/-! ### Coin operator systems and resolutions of the identity -/

section HilbertSpace

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A family `C : Fin (n + 1) → K →L[ℂ] K` of bounded linear operators on a complex Hilbert space
`K` is a coin operator system if its sum `∑ k, C k` is unitary and `star (C j) * C k = 0` and
`C j * star (C k) = 0` whenever `j ≠ k`. -/
def isCoinOperatorSystem {n : ℕ} (C : Fin (n + 1) → K →L[ℂ] K) : Prop :=
  (∑ k : Fin (n + 1), C k) ∈ unitary (K →L[ℂ] K) ∧
    ∀ j k : Fin (n + 1), j ≠ k →
      star (C j) * C k = 0 ∧ C j * star (C k) = 0

theorem isCoinOperatorSystem_def {n : ℕ} (C : Fin (n + 1) → K →L[ℂ] K) :
    isCoinOperatorSystem C ↔
      (∑ k : Fin (n + 1), C k) ∈ unitary (K →L[ℂ] K) ∧
        ∀ j k : Fin (n + 1), j ≠ k →
          star (C j) * C k = 0 ∧ C j * star (C k) = 0 := by
  rfl

@[simp, grind =]
theorem isCoinOperatorSystem_iff {n : ℕ} {C : Fin (n + 1) → K →L[ℂ] K} :
    isCoinOperatorSystem C ↔
      (∑ k : Fin (n + 1), C k) ∈ unitary (K →L[ℂ] K) ∧
        ∀ j k : Fin (n + 1), j ≠ k →
          star (C j) * C k = 0 ∧ C j * star (C k) = 0 := by
  rfl

/-- The sum `∑ k, C k` of a coin operator system `C` is a unitary operator. -/
theorem isCoinOperatorSystem.sum_mem_unitary {n : ℕ} {C : Fin (n + 1) → K →L[ℂ] K}
    (hC : isCoinOperatorSystem C) :
    (∑ k : Fin (n + 1), C k) ∈ unitary (K →L[ℂ] K) := by
  exact hC.1

/-- Distinct operators in a coin operator system satisfy `star (C j) * C k = 0`. -/
theorem isCoinOperatorSystem.star_mul_eq_zero {n : ℕ} {C : Fin (n + 1) → K →L[ℂ] K}
    (hC : isCoinOperatorSystem C) {j k : Fin (n + 1)} (hjk : j ≠ k) :
    star (C j) * C k = 0 := by
  exact (hC.2 j k hjk).1

/-- Distinct operators in a coin operator system satisfy `C j * star (C k) = 0`. -/
theorem isCoinOperatorSystem.mul_star_eq_zero {n : ℕ} {C : Fin (n + 1) → K →L[ℂ] K}
    (hC : isCoinOperatorSystem C) {j k : Fin (n + 1)} (hjk : j ≠ k) :
    C j * star (C k) = 0 := by
  exact (hC.2 j k hjk).2

/-- For any coin operator system `C`, the operators `star (C k) * C k` sum to the identity. -/
theorem sum_star_mul_self_of_isCoinOperatorSystem {n : ℕ} {C : Fin (n + 1) → K →L[ℂ] K}
    (hC : isCoinOperatorSystem C) :
    ∑ k : Fin (n + 1), star (C k) * C k = 1 := by
  have hunit : star (∑ j : Fin (n + 1), C j) * (∑ k : Fin (n + 1), C k) = 1 :=
    Unitary.star_mul_self_of_mem hC.sum_mem_unitary
  rw [star_sum, Finset.sum_mul] at hunit
  rw [← hunit]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  exact (Finset.sum_eq_single j (fun k _ hkj ↦ hC.star_mul_eq_zero hkj.symm)
    (fun hj ↦ absurd (Finset.mem_univ j) hj)).symm

/-- For any coin operator system `C`, the operators `C k * star (C k)` sum to the identity. -/
theorem sum_mul_star_self_of_isCoinOperatorSystem {n : ℕ} {C : Fin (n + 1) → K →L[ℂ] K}
    (hC : isCoinOperatorSystem C) :
    ∑ k : Fin (n + 1), C k * star (C k) = 1 := by
  have hunit : (∑ j : Fin (n + 1), C j) * star (∑ k : Fin (n + 1), C k) = 1 :=
    Unitary.mul_star_self_of_mem hC.sum_mem_unitary
  rw [star_sum, Finset.sum_mul] at hunit
  rw [← hunit]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  exact (Finset.sum_eq_single j (fun k _ hkj ↦ hC.mul_star_eq_zero hkj.symm)
    (fun hj ↦ absurd (Finset.mem_univ j) hj)).symm

/-- Every component `C k` of a coin operator system is a partial isometry satisfying
`C k * star (C k) * C k = C k`. -/
theorem mul_star_mul_self_of_isCoinOperatorSystem {n : ℕ} {C : Fin (n + 1) → K →L[ℂ] K}
    (hC : isCoinOperatorSystem C) (k : Fin (n + 1)) :
    C k * star (C k) * C k = C k := by
  calc
    C k * star (C k) * C k
      = ∑ j : Fin (n + 1), C k * (star (C j) * C j) := by
          symm
          rw [mul_assoc]
          refine Finset.sum_eq_single k (fun j _ hjk ↦ ?_)
            (fun hk ↦ absurd (Finset.mem_univ k) hk)
          rw [← mul_assoc, hC.mul_star_eq_zero hjk.symm, zero_mul]
    _ = C k * ∑ j : Fin (n + 1), star (C j) * C j := by rw [← Finset.mul_sum]
    _ = C k := by rw [sum_star_mul_self_of_isCoinOperatorSystem hC, mul_one]

/-- For each `k`, `star (C k) * C k` is an orthogonal projection whenever `C` is a coin operator
system. -/
theorem isStarProjection_star_mul_self_of_isCoinOperatorSystem {n : ℕ}
    {C : Fin (n + 1) → K →L[ℂ] K} (hC : isCoinOperatorSystem C) (k : Fin (n + 1)) :
    IsStarProjection (star (C k) * C k) := by
  refine ⟨?_, IsSelfAdjoint.star_mul_self (C k)⟩
  calc
    (star (C k) * C k) * (star (C k) * C k)
      = star (C k) * (C k * star (C k) * C k) := by simp only [mul_assoc]
    _ = star (C k) * C k := by rw [mul_star_mul_self_of_isCoinOperatorSystem hC k]

/-- For each `k`, `C k * star (C k)` is an orthogonal projection whenever `C` is a coin operator
system. -/
theorem isStarProjection_mul_star_self_of_isCoinOperatorSystem {n : ℕ}
    {C : Fin (n + 1) → K →L[ℂ] K} (hC : isCoinOperatorSystem C) (k : Fin (n + 1)) :
    IsStarProjection (C k * star (C k)) := by
  refine ⟨?_, IsSelfAdjoint.mul_star_self (C k)⟩
  rw [IsIdempotentElem, ← mul_assoc, mul_star_mul_self_of_isCoinOperatorSystem hC k]

/-- A family `P : Fin (n + 1) → K →L[ℂ] K` of bounded linear operators on a complex Hilbert space
`K` is a resolution of the identity if each `P k` is an orthogonal projection (`IsStarProjection`),
`∑ k, P k = 1`, and `P j * P k = 0` whenever `j ≠ k`. -/
def isResolutionOfIdentity {n : ℕ} (P : Fin (n + 1) → K →L[ℂ] K) : Prop :=
  (∀ k : Fin (n + 1), IsStarProjection (P k)) ∧
    (∑ k : Fin (n + 1), P k = 1) ∧
    ∀ j k : Fin (n + 1), j ≠ k → P j * P k = 0

theorem isResolutionOfIdentity_def {n : ℕ} (P : Fin (n + 1) → K →L[ℂ] K) :
    isResolutionOfIdentity P ↔
      (∀ k : Fin (n + 1), IsStarProjection (P k)) ∧
        (∑ k : Fin (n + 1), P k = 1) ∧
        ∀ j k : Fin (n + 1), j ≠ k → P j * P k = 0 := by
  rfl

@[simp, grind =]
theorem isResolutionOfIdentity_iff {n : ℕ} {P : Fin (n + 1) → K →L[ℂ] K} :
    isResolutionOfIdentity P ↔
      (∀ k : Fin (n + 1), IsStarProjection (P k)) ∧
        (∑ k : Fin (n + 1), P k = 1) ∧
        ∀ j k : Fin (n + 1), j ≠ k → P j * P k = 0 := by
  rfl

/-- Characterization of coin operator systems: `C` is a coin operator system if and only if there
exist a unitary operator `U` and a resolution of the identity `P` such that `C k = P k * U` for
every `k`. -/
theorem isCoinOperatorSystem_iff_exists_unitary_resolution {n : ℕ}
    (C : Fin (n + 1) → K →L[ℂ] K) :
    isCoinOperatorSystem C ↔
      ∃ (U : K →L[ℂ] K) (P : Fin (n + 1) → K →L[ℂ] K),
        U ∈ unitary (K →L[ℂ] K) ∧ isResolutionOfIdentity P ∧
          ∀ k : Fin (n + 1), C k = P k * U := by
  constructor
  · intro hC
    refine ⟨∑ j : Fin (n + 1), C j, fun k ↦ C k * star (C k), hC.sum_mem_unitary, ?_, ?_⟩
    · refine ⟨isStarProjection_mul_star_self_of_isCoinOperatorSystem hC,
        sum_mul_star_self_of_isCoinOperatorSystem hC, fun j k hjk ↦ ?_⟩
      calc
        (C j * star (C j)) * (C k * star (C k))
          = C j * (star (C j) * C k) * star (C k) := by simp only [mul_assoc]
        _ = 0 := by rw [hC.star_mul_eq_zero hjk, mul_zero, zero_mul]
    · intro k
      rw [Finset.mul_sum]
      refine (Finset.sum_eq_single k (fun j _ hjk ↦ ?_)
        (fun hk ↦ absurd (Finset.mem_univ k) hk)).trans
          (mul_star_mul_self_of_isCoinOperatorSystem hC k) |>.symm
      rw [mul_assoc, hC.star_mul_eq_zero hjk.symm, mul_zero]
  · rintro ⟨U, P, hU, ⟨hPproj, hPsum, hPorth⟩, hC⟩
    refine ⟨?_, fun j k hjk ↦ ⟨?_, ?_⟩⟩
    · have hsum : (∑ k : Fin (n + 1), C k) = U := by
        simp_rw [hC, ← Finset.sum_mul, hPsum, one_mul]
      rwa [hsum]
    · rw [hC j, hC k, star_mul, (hPproj j).isSelfAdjoint.star_eq]
      calc
        (star U * P j) * (P k * U) = star U * (P j * P k) * U := by simp only [mul_assoc]
        _ = 0 := by rw [hPorth j k hjk, mul_zero, zero_mul]
    · rw [hC j, hC k, star_mul, (hPproj k).isSelfAdjoint.star_eq]
      calc
        (P j * U) * (star U * P k) = P j * (U * star U) * P k := by simp only [mul_assoc]
        _ = P j * P k := by rw [Unitary.mul_star_self_of_mem hU, mul_one]
        _ = 0 := hPorth j k hjk

end HilbertSpace

/-! ### Hypercube vertex sign function -/

/-- For a finite subset `τ : Finset ℕ` and coordinate `k : ℕ`, `hypercubeSign τ k` is the sign
`2 * 1_τ(k) - 1 ∈ {-1, 1}`, equal to `1` when `k ∈ τ` and `-1` when `k ∉ τ`. -/
def hypercubeSign (τ : Finset ℕ) (k : ℕ) : ℤ :=
  2 * (if k ∈ τ then 1 else 0) - 1

theorem hypercubeSign_def (τ : Finset ℕ) (k : ℕ) :
    hypercubeSign τ k = 2 * (if k ∈ τ then 1 else 0) - 1 := by
  rfl

/-- When `k ∈ τ`, `hypercubeSign τ k` evaluates to `1`. -/
@[simp, grind =]
theorem hypercubeSign_of_mem {τ : Finset ℕ} {k : ℕ} (hk : k ∈ τ) :
    hypercubeSign τ k = 1 := by
  simp [hypercubeSign_def, hk]

/-- When `k ∉ τ`, `hypercubeSign τ k` evaluates to `-1`. -/
@[simp, grind =]
theorem hypercubeSign_of_notMem {τ : Finset ℕ} {k : ℕ} (hk : k ∉ τ) :
    hypercubeSign τ k = -1 := by
  simp [hypercubeSign_def, hk]

/-- The square of `hypercubeSign τ k` in `ℤ` is `1`. -/
@[simp, grind =]
theorem hypercubeSign_sq (τ : Finset ℕ) (k : ℕ) :
    hypercubeSign τ k ^ 2 = 1 := by
  by_cases hk : k ∈ τ <;> simp [hk]

/-- In any ring `R`, the cast of `hypercubeSign τ k` squares to `1`. -/
@[simp, grind =]
theorem hypercubeSign_cast_sq (R : Type*) [Ring R] (τ : Finset ℕ) (k : ℕ) :
    (hypercubeSign τ k : R) ^ 2 = 1 := by
  rw [← Int.cast_pow, hypercubeSign_sq, Int.cast_one]

/-- Every value `hypercubeSign τ k` lies in `{-1, 1}`. -/
theorem hypercubeSign_mem_pair (τ : Finset ℕ) (k : ℕ) :
    hypercubeSign τ k ∈ ({-1, 1} : Set ℤ) := by
  by_cases hk : k ∈ τ <;> simp [hk]

/-- On `{0, ..., n} = Finset.Iic n`, `hypercubeSign (Finset.Iic n) k` evaluates identically to
`1`. -/
theorem hypercubeSign_Iic (n k : ℕ) (hk : k ∈ Finset.Iic n) :
    hypercubeSign (Finset.Iic n) k = 1 :=
  hypercubeSign_of_mem hk

/-- The product of `(hypercubeSign τ k : ℂ)` over `k ∈ σ` equals `(-1) ^ (σ \ τ).card`. -/
theorem prod_hypercubeSign_eq_neg_one_pow (σ τ : Finset ℕ) :
    (∏ k ∈ σ, (hypercubeSign τ k : ℂ)) = (-1 : ℂ) ^ (σ \ τ).card := by
  rw [← Finset.sdiff_union_inter σ τ, Finset.prod_union (Finset.disjoint_sdiff_inter σ τ)]
  have hsdiff : (∏ k ∈ σ \ τ, (hypercubeSign τ k : ℂ)) = (-1 : ℂ) ^ (σ \ τ).card := by
    calc
      (∏ k ∈ σ \ τ, (hypercubeSign τ k : ℂ))
        = ∏ _k ∈ σ \ τ, (-1 : ℂ) := by
            refine Finset.prod_congr rfl fun k hk ↦ ?_
            rw [hypercubeSign_of_notMem (Finset.mem_sdiff.mp hk).2, Int.cast_neg, Int.cast_one]
      _ = (-1 : ℂ) ^ (σ \ τ).card := Finset.prod_const (-1 : ℂ)
  have hinter : (∏ k ∈ σ ∩ τ, (hypercubeSign τ k : ℂ)) = 1 := by
    refine Finset.prod_eq_one fun k hk ↦ ?_
    rw [hypercubeSign_of_mem (Finset.mem_inter.mp hk).2, Int.cast_one]
  rw [Finset.sdiff_union_inter, hsdiff, hinter, mul_one]

/-! ### Vertex-weighted sums of coin operator systems -/

section WeightedSum

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The `ε_τ`-weighted sum `U_τ^(C) = ∑ k, ε_τ(k) • C k` of an operator family
`C : Fin (n + 1) → K →L[ℂ] K` associated to a hypercube vertex `τ : Finset ℕ`. -/
def weightedCoinSum {n : ℕ} (C : Fin (n + 1) → K →L[ℂ] K) (τ : Finset ℕ) : K →L[ℂ] K :=
  ∑ k : Fin (n + 1), (hypercubeSign τ k : ℂ) • C k

theorem weightedCoinSum_def {n : ℕ} (C : Fin (n + 1) → K →L[ℂ] K) (τ : Finset ℕ) :
    weightedCoinSum C τ = ∑ k : Fin (n + 1), (hypercubeSign τ k : ℂ) • C k := by
  rfl

@[simp, grind =]
theorem weightedCoinSum_apply {n : ℕ} (C : Fin (n + 1) → K →L[ℂ] K) (τ : Finset ℕ) (v : K) :
    weightedCoinSum C τ v = ∑ k : Fin (n + 1), (hypercubeSign τ k : ℂ) • C k v := by
  simp [weightedCoinSum_def]

/-- At the top vertex `Finset.Iic n`, `weightedCoinSum C (Finset.Iic n)` equals the unweighted sum
`∑ k, C k`. -/
@[simp, grind =]
theorem weightedCoinSum_Iic {n : ℕ} (C : Fin (n + 1) → K →L[ℂ] K) :
    weightedCoinSum C (Finset.Iic n) = ∑ k : Fin (n + 1), C k := by
  rw [weightedCoinSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : (k : ℕ) ∈ Finset.Iic n := Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp k.isLt)
  rw [hypercubeSign_Iic n k hk, Int.cast_one, one_smul]

variable [CompleteSpace K]

/-- The Hilbert-space adjoint of `weightedCoinSum C τ` is the `ε_τ`-weighted sum of
`star (C k)`. -/
@[simp, grind =]
theorem star_weightedCoinSum {n : ℕ} (C : Fin (n + 1) → K →L[ℂ] K) (τ : Finset ℕ) :
    star (weightedCoinSum C τ) = ∑ k : Fin (n + 1), (hypercubeSign τ k : ℂ) • star (C k) := by
  simp [weightedCoinSum_def, star_sum, star_smul]

/-- For every coin operator system `C` and every hypercube vertex `τ`, the weighted sum
`weightedCoinSum C τ` is a unitary operator on `K`. -/
theorem weightedCoinSum_mem_unitary {n : ℕ} {C : Fin (n + 1) → K →L[ℂ] K}
    (hC : isCoinOperatorSystem C) (τ : Finset ℕ) :
    weightedCoinSum C τ ∈ unitary (K →L[ℂ] K) := by
  rw [Unitary.mem_iff]
  constructor
  · rw [star_weightedCoinSum, weightedCoinSum_def, Finset.sum_mul]
    calc
      (∑ j : Fin (n + 1), ((hypercubeSign τ j : ℂ) • star (C j)) *
          ∑ k : Fin (n + 1), (hypercubeSign τ k : ℂ) • C k)
        = ∑ j : Fin (n + 1), star (C j) * C j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine (Finset.sum_eq_single j (fun k _ hkj ↦ ?_)
              (fun hj ↦ absurd (Finset.mem_univ j) hj)).trans ?_
            · rw [smul_mul_smul_comm, hC.star_mul_eq_zero hkj.symm, smul_zero]
            · rw [smul_mul_smul_comm, ← sq, hypercubeSign_cast_sq, one_smul]
      _ = 1 := sum_star_mul_self_of_isCoinOperatorSystem hC
  · rw [star_weightedCoinSum, weightedCoinSum_def, Finset.sum_mul]
    calc
      (∑ j : Fin (n + 1), ((hypercubeSign τ j : ℂ) • C j) *
          ∑ k : Fin (n + 1), (hypercubeSign τ k : ℂ) • star (C k))
        = ∑ j : Fin (n + 1), C j * star (C j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine (Finset.sum_eq_single j (fun k _ hkj ↦ ?_)
              (fun hj ↦ absurd (Finset.mem_univ j) hj)).trans ?_
            · rw [smul_mul_smul_comm, hC.mul_star_eq_zero hkj.symm, smul_zero]
            · rw [smul_mul_smul_comm, ← sq, hypercubeSign_cast_sq, one_smul]
      _ = 1 := sum_mul_star_self_of_isCoinOperatorSystem hC

/-- Every natural-number power `(weightedCoinSum C τ) ^ t` of the weighted sum of a coin operator
system is unitary. -/
theorem weightedCoinSum_pow_mem_unitary {n : ℕ} {C : Fin (n + 1) → K →L[ℂ] K}
    (hC : isCoinOperatorSystem C) (τ : Finset ℕ) (t : ℕ) :
    (weightedCoinSum C τ) ^ t ∈ unitary (K →L[ℂ] K) :=
  Submonoid.pow_mem (unitary (K →L[ℂ] K)) (weightedCoinSum_mem_unitary hC τ) t

/-- Every eigenvalue `b` of `weightedCoinSum C τ` for a coin operator system `C` has norm `1`. -/
theorem norm_eigenvalue_eq_one_of_isCoinOperatorSystem {n : ℕ}
    {C : Fin (n + 1) → K →L[ℂ] K} (hC : isCoinOperatorSystem C) {τ : Finset ℕ} {b : ℂ} {v : K}
    (hv : Module.End.HasEigenvector (weightedCoinSum C τ).toLinearMap b v) :
    ‖b‖ = 1 := by
  have hmap : weightedCoinSum C τ v = b • v := hv.apply_eq_smul
  have hnorm : ‖weightedCoinSum C τ v‖ = ‖v‖ :=
    ContinuousLinearMap.norm_map_of_mem_unitary (weightedCoinSum_mem_unitary hC τ) v
  rw [hmap, norm_smul] at hnorm
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hv.2) (hnorm.trans (one_mul ‖v‖).symm)

/-- Every eigenvalue `b` of `weightedCoinSum C τ` for a coin operator system `C` satisfies
`starRingEnd ℂ b * b = 1`. -/
theorem conj_mul_eigenvalue_eq_one_of_isCoinOperatorSystem {n : ℕ}
    {C : Fin (n + 1) → K →L[ℂ] K} (hC : isCoinOperatorSystem C) {τ : Finset ℕ} {b : ℂ} {v : K}
    (hv : Module.End.HasEigenvector (weightedCoinSum C τ).toLinearMap b v) :
    starRingEnd ℂ b * b = 1 := by
  have hmap : weightedCoinSum C τ v = b • v := hv.apply_eq_smul
  have hinner :
      inner ℂ (weightedCoinSum C τ v) (weightedCoinSum C τ v) = inner ℂ v v :=
    ContinuousLinearMap.inner_map_map_of_mem_unitary (weightedCoinSum_mem_unitary hC τ) v v
  rw [hmap, inner_smul_left, inner_smul_right, ← mul_assoc] at hinner
  exact mul_right_cancel₀ (inner_self_ne_zero.mpr hv.2) (hinner.trans (one_mul _).symm)

end WeightedSum

/-! ### Non-degenerate coordinate-projection coin operator system on `ℂ^{n+1}` -/

/-- The standard rank-one coordinate-projection coin operator system on
`EuclideanSpace ℂ (Fin (n + 1))`, sending `k` to the orthogonal projection onto the `k`-th
standard basis vector `EuclideanSpace.single k 1`. -/
noncomputable def coordProjCoin (n : ℕ) (k : Fin (n + 1)) :
    EuclideanSpace ℂ (Fin (n + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (n + 1)) :=
  InnerProductSpace.rankOne ℂ (EuclideanSpace.single k (1 : ℂ)) (EuclideanSpace.single k (1 : ℂ))

theorem coordProjCoin_def (n : ℕ) (k : Fin (n + 1)) :
    coordProjCoin n k =
      InnerProductSpace.rankOne ℂ (EuclideanSpace.single k (1 : ℂ))
        (EuclideanSpace.single k (1 : ℂ)) := by
  rfl

@[simp, grind =]
theorem coordProjCoin_apply (n : ℕ) (k : Fin (n + 1)) (v : EuclideanSpace ℂ (Fin (n + 1))) :
    coordProjCoin n k v = v k • EuclideanSpace.single k (1 : ℂ) := by
  simp [coordProjCoin_def, EuclideanSpace.inner_single_left]

/-- Each rank-one coordinate projection `coordProjCoin n k` is self-adjoint. -/
@[simp, grind =]
theorem star_coordProjCoin (n : ℕ) (k : Fin (n + 1)) :
    star (coordProjCoin n k) = coordProjCoin n k := by
  rw [ContinuousLinearMap.star_eq_adjoint, coordProjCoin_def, InnerProductSpace.adjoint_rankOne]

/-- The rank-one coordinate projections `coordProjCoin n` sum to the identity operator on
`EuclideanSpace ℂ (Fin (n + 1))`. -/
@[simp, grind =]
theorem sum_coordProjCoin (n : ℕ) :
    (∑ k : Fin (n + 1), coordProjCoin n k) = 1 := by
  ext v i
  simp [Pi.single_apply]

/-- Distinct rank-one coordinate projections in `coordProjCoin n` compose to `0`. -/
theorem coordProjCoin_mul_eq_zero_of_ne {n : ℕ} {j k : Fin (n + 1)} (hjk : j ≠ k) :
    coordProjCoin n j * coordProjCoin n k = 0 := by
  rw [ContinuousLinearMap.mul_def, coordProjCoin_def, coordProjCoin_def,
    InnerProductSpace.rankOne_comp_rankOne, EuclideanSpace.orthonormal_single.2 hjk, zero_smul]

/-- The standard coordinate projections `coordProjCoin n` form a resolution of the identity on
`EuclideanSpace ℂ (Fin (n + 1))`. -/
theorem isResolutionOfIdentity_coordProjCoin (n : ℕ) :
    isResolutionOfIdentity (coordProjCoin n) := by
  refine ⟨fun k ↦ ?_, sum_coordProjCoin n, fun j k hjk ↦ coordProjCoin_mul_eq_zero_of_ne hjk⟩
  exact InnerProductSpace.isStarProjection_rankOne_self (EuclideanSpace.orthonormal_single.1 k)

/-- The standard coordinate projections `coordProjCoin n` form a coin operator system on
`EuclideanSpace ℂ (Fin (n + 1))`. -/
theorem isCoinOperatorSystem_coordProjCoin (n : ℕ) :
    isCoinOperatorSystem (coordProjCoin n) := by
  refine ⟨?_, fun j k hjk ↦ ?_⟩
  · rw [sum_coordProjCoin]
    exact one_mem _
  · rw [star_coordProjCoin, star_coordProjCoin]
    exact ⟨coordProjCoin_mul_eq_zero_of_ne hjk, coordProjCoin_mul_eq_zero_of_ne hjk⟩

/-- Every operator `coordProjCoin n k` in the standard coordinate-projection coin operator system
is nonzero. -/
theorem coordProjCoin_ne_zero (n : ℕ) (k : Fin (n + 1)) :
    coordProjCoin n k ≠ 0 := by
  have hne : EuclideanSpace.single k (1 : ℂ) ≠ 0 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin (n + 1))).ne_zero k
  exact InnerProductSpace.rankOne_ne_zero hne hne

/-- Each standard basis vector `EuclideanSpace.single k 1` is an eigenvector of
`weightedCoinSum (coordProjCoin n) τ` with eigenvalue `(hypercubeSign τ k : ℂ)`. -/
theorem hasEigenvector_weightedCoinSum_coordProjCoin (n : ℕ) (τ : Finset ℕ) (k : Fin (n + 1)) :
    Module.End.HasEigenvector (weightedCoinSum (coordProjCoin n) τ).toLinearMap
      (hypercubeSign τ k : ℂ) (EuclideanSpace.single k (1 : ℂ)) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  refine ⟨?_, (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin (n + 1))).ne_zero k⟩
  change weightedCoinSum (coordProjCoin n) τ (EuclideanSpace.single k (1 : ℂ)) = _
  rw [weightedCoinSum_apply]
  refine (Finset.sum_eq_single k (fun j _ hjk ↦ ?_)
    (fun hk ↦ absurd (Finset.mem_univ k) hk)).trans ?_
  · simp [coordProjCoin_apply, hjk]
  · simp [coordProjCoin_apply]

end Papers.arxiv_2211_07948

end
