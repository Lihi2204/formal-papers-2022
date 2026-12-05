module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinan Hu, Quanyan Zhu, "Quantum
   Man-in-the-middle Attacks: a Game-theoretic Approach with Applications to Radars",
   arXiv:2211.02228 (v1), https://arxiv.org/abs/2211.02228. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02228.Defs

/-!
# Equivalence of Kraus Operator-Sum Strategies and Distorted Density Pairs

This module formalizes the equivalence between the attacker's Kraus operator-sum strategies and
pairs of distorted quantum density matrices in Section 2.1 and Appendix 5.1 of Yinan Hu and
Quanyan Zhu, *Quantum Man-in-the-middle Attacks: a Game-theoretic Approach with Applications to
Radars* (`arXiv:2211.02228v1`), proved under standard Lean axioms over any `RCLike` scalar field
`𝕜` (`ℝ` or `ℂ`) and finite orthonormal basis index type `n`:

1. **Trace-preserving Kraus maps send density matrices to density matrices**: for any finite
   family `E : ι → Matrix n n 𝕜`, `Matrix.krausChannel E` preserves Hermiticity and positive
   semidefiniteness, and when `IsKrausFamily E` (`∑ k, (E k)ᴴ * E k = 1`) holds, it preserves
   trace and maps every density matrix to a density matrix.
2. **Spectral replacement Kraus construction**: given any target density matrix `ρ'`, the explicit
   `n × n`-indexed family `replacementKrausFamily ρ' hρ'` (of cardinality `d²` when `|n| = d`)
   satisfies `IsKrausFamily` and implements the replacement channel `X ↦ X.trace • ρ'`, mapping
   every source density matrix `ρ₁` (without requiring strict positivity of `ρ₁`) to `ρ'`.
3. **Strategy-space equivalence**: for all reference density matrices `ρ₀, ρ₁`, the image of
   `(ρ₀, ρ₁)` under attacker Kraus pairs `(E₀, E₁)` indexed by `n × n` coincides with the full
   product set of density matrix pairs `(ρ'₀, ρ'₁)`, inducing exact equality of the attacker's
   achievable cost sets and optimal values.
4. **Counterexamples to literal unital and Hermitian operator-sum restrictions**: concrete `2 × 2`
   real symmetric positive-definite simple-spectrum counterexamples refuting trace preservation and
   surjectivity under the unital operator-sum relation `∑ k, E k * (E k)ᴴ = 1`, as well as
   surjectivity when Kraus operators are restricted to Hermitian (or positive semidefinite)
   operators.

## Main declarations

- `Papers.«arxiv-2211.02228».trace_krausChannel_of_isKrausFamily`,
  `Papers.«arxiv-2211.02228».isHermitian_krausChannel`,
  `Papers.«arxiv-2211.02228».posSemidef_krausChannel`,
  `Papers.«arxiv-2211.02228».isDensityMatrix_krausChannel_of_isKrausFamily`
- `Papers.«arxiv-2211.02228».replacementKrausFamily`,
  `Papers.«arxiv-2211.02228».isKrausFamily_replacementKrausFamily`,
  `Papers.«arxiv-2211.02228».krausChannel_replacementKrausFamily_eq`,
  `Papers.«arxiv-2211.02228».krausChannel_replacementKrausFamily_of_isDensityMatrix`,
  `Papers.«arxiv-2211.02228».exists_isKrausFamily_krausChannel_eq`
- `Papers.«arxiv-2211.02228».exists_isAttackerKrausPair_eq`,
  `Papers.«arxiv-2211.02228».exists_isAttackerKrausPair_spectralDensity`,
  `Papers.«arxiv-2211.02228».attackerActionImage_eq_densityPairs`,
  `Papers.«arxiv-2211.02228».image_attackerCostEReal_krausPair_eq`
- `Papers.«arxiv-2211.02228».isUnitalKrausFamily_iff_isKrausFamily_of_isHermitian`,
  `Papers.«arxiv-2211.02228».exists_unitalKrausFamily_not_isDensityMatrix`,
  `Papers.«arxiv-2211.02228».exists_unitalKrausFamily_no_solution`,
  `Papers.«arxiv-2211.02228».exists_hermitian_kraus_no_solution`

## Source correspondence

- `MAIN_ICASSP_PAPER.tex`, Section 2.1 and Appendix 5.1:
  - Equation `\label{rho1_to_rho1prime}` (lines 449–504, Claim 2):
    `trace_krausChannel_of_isKrausFamily`, `isHermitian_krausChannel`, `posSemidef_krausChannel`,
    `isDensityMatrix_krausChannel_of_isKrausFamily`.
  - Equation `\label{rho1_prime}` (lines 413–446, Claim 1):
    `replacementKrausFamily`, `isKrausFamily_replacementKrausFamily`,
    `krausChannel_replacementKrausFamily_eq`, `exists_isKrausFamily_krausChannel_eq`.
  - Lemma `\label{lemma:equiv_attacker_action}` / `\label{lemma:existence_density_op}`
    (lines 253–257 and 505–506): `exists_isAttackerKrausPair_eq`,
    `exists_isAttackerKrausPair_spectralDensity`, `attackerActionImage_eq_densityPairs`,
    `image_attackerCostEReal_krausPair_eq`.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2211_02228

/-! ### Section 1: Kraus Operator-Sum Maps Preserve Density Matrices -/

section KrausPreservation

variable {𝕜 n ι : Type*} [RCLike 𝕜] [Fintype n] [Fintype ι]

/-- Any trace-preserving Kraus family `E` (`∑ k, (E k)ᴴ * E k = 1`) preserves the matrix trace of
every operator `X` under `Matrix.krausChannel E`. -/
theorem trace_krausChannel_of_isKrausFamily [DecidableEq n] {E : ι → Matrix n n 𝕜}
    (hE : IsKrausFamily E) (X : Matrix n n 𝕜) :
    (Matrix.krausChannel E X).trace = X.trace := by
  rw [Matrix.krausChannel_apply, Matrix.trace_sum]
  have hcyc (k : ι) : (E k * X * (E k)ᴴ).trace = ((E k)ᴴ * E k * X).trace := by
    rw [Matrix.trace_mul_cycle]
  simp_rw [hcyc, ← Matrix.trace_sum, ← Finset.sum_mul, isKrausFamily_iff.mp hE, Matrix.one_mul]

/-- Any Kraus operator-sum map preserves Hermiticity: if `ρ` is Hermitian, then
`Matrix.krausChannel E ρ` is Hermitian. -/
theorem isHermitian_krausChannel (E : ι → Matrix n n 𝕜) {ρ : Matrix n n 𝕜}
    (hρ : ρ.IsHermitian) :
    (Matrix.krausChannel E ρ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.krausChannel_apply, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hρ.eq, Matrix.mul_assoc]

/-- Any Kraus operator-sum map preserves positive semidefiniteness: if `ρ` is positive
semidefinite, then `Matrix.krausChannel E ρ` is positive semidefinite. -/
theorem posSemidef_krausChannel (E : ι → Matrix n n 𝕜) {ρ : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) :
    (Matrix.krausChannel E ρ).PosSemidef := by
  rw [Matrix.krausChannel_apply]
  exact Matrix.posSemidef_sum _ fun k _ ↦ hρ.mul_mul_conjTranspose_same (E k)

/-- Every trace-preserving Kraus family maps any density matrix `ρ₁` to a density matrix. -/
theorem isDensityMatrix_krausChannel_of_isKrausFamily [DecidableEq n] {E : ι → Matrix n n 𝕜}
    {ρ₁ : Matrix n n 𝕜} (hρ₁ : ρ₁.IsDensityMatrix) (hE : IsKrausFamily E) :
    (Matrix.krausChannel E ρ₁).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  exact ⟨posSemidef_krausChannel E hρ₁.posSemidef,
    (trace_krausChannel_of_isKrausFamily hE ρ₁).trans hρ₁.trace⟩

end KrausPreservation

/-! ### Section 2: Spectral Replacement Kraus Family -/

section ReplacementKraus

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Spectral replacement Kraus family indexed by `n × n` associated with a target density matrix
`ρ'`, sending each index pair `p = (a, b)` to `√(s a) • (U * Matrix.single a b 1)` where `U` is the
unitary eigenvector matrix of `ρ'` and `s` is its eigenvalue family. -/
def replacementKrausFamily (ρ' : Matrix n n 𝕜) (hρ' : ρ'.IsDensityMatrix) :
    (n × n) → Matrix n n 𝕜 :=
  fun p ↦
    (Real.sqrt (hρ'.isHermitian.eigenvalues p.1) : 𝕜) •
      ((hρ'.isHermitian.eigenvectorUnitary : Matrix n n 𝕜) * Matrix.single p.1 p.2 1)

/-- Unapplied definitional equation for `replacementKrausFamily`. -/
theorem replacementKrausFamily_def (ρ' : Matrix n n 𝕜) (hρ' : ρ'.IsDensityMatrix) :
    replacementKrausFamily ρ' hρ' =
      fun p ↦
        (Real.sqrt (hρ'.isHermitian.eigenvalues p.1) : 𝕜) •
          ((hρ'.isHermitian.eigenvectorUnitary : Matrix n n 𝕜) * Matrix.single p.1 p.2 1) := by
  rfl

/-- Pointwise evaluation of `replacementKrausFamily` at an index pair `p : n × n`. -/
@[simp]
theorem replacementKrausFamily_apply (ρ' : Matrix n n 𝕜) (hρ' : ρ'.IsDensityMatrix)
    (p : n × n) :
    replacementKrausFamily ρ' hρ' p =
      (Real.sqrt (hρ'.isHermitian.eigenvalues p.1) : 𝕜) •
        ((hρ'.isHermitian.eigenvectorUnitary : Matrix n n 𝕜) * Matrix.single p.1 p.2 1) := by
  rfl

private theorem sum_single_diag_one :
    (∑ b : n, Matrix.single b b (1 : 𝕜)) = (1 : Matrix n n 𝕜) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.sum_apply, Matrix.single_apply]
  · rw [Matrix.sum_apply, Matrix.one_apply_ne hij]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [Matrix.single_apply]
    split_ifs with h
    · exact (hij (h.1.symm.trans h.2)).elim
    · rfl

private theorem single_mul_mul_single (X : Matrix n n 𝕜) (a b : n) :
    Matrix.single a b (1 : 𝕜) * X * Matrix.single b a (1 : 𝕜) =
      X b b • Matrix.single a a (1 : 𝕜) := by
  ext i j
  by_cases hai : a = i
  · subst hai
    by_cases haj : a = j
    · subst haj; simp [Matrix.mul_apply, Matrix.single_apply]
    · simp [Matrix.mul_apply, haj]
  · simp [Matrix.mul_apply, hai]

private theorem sum_smul_single_eq_diagonal (s : n → ℝ) :
    (∑ a : n, (s a : 𝕜) • Matrix.single a a (1 : 𝕜)) =
      Matrix.diagonal (RCLike.ofReal ∘ s) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.sum_apply, Matrix.single_apply, RCLike.real_smul_eq_coe_mul]
  · rw [Matrix.sum_apply, Matrix.diagonal_apply_ne _ hij]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [Matrix.smul_apply, Matrix.single_apply]
    split_ifs with h
    · exact (hij (h.1.symm.trans h.2)).elim
    · exact smul_zero _

/-- For every density matrix `ρ'`, `replacementKrausFamily ρ' hρ'` satisfies the trace-preserving
completeness relation `IsKrausFamily`. -/
theorem isKrausFamily_replacementKrausFamily (ρ' : Matrix n n 𝕜) (hρ' : ρ'.IsDensityMatrix) :
    IsKrausFamily (replacementKrausFamily ρ' hρ') := by
  rw [isKrausFamily_iff, Fintype.sum_prod_type]
  let hH := hρ'.isHermitian
  let U : Matrix n n 𝕜 := hH.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hterm (a b : n) :
      (replacementKrausFamily ρ' hρ' (a, b))ᴴ * replacementKrausFamily ρ' hρ' (a, b) =
        (hH.eigenvalues a : 𝕜) • Matrix.single b b (1 : 𝕜) := by
    have hs_nonneg : 0 ≤ hH.eigenvalues a := hρ'.posSemidef.eigenvalues_nonneg a
    have hstar : star (Real.sqrt (hH.eigenvalues a) : 𝕜) = (Real.sqrt (hH.eigenvalues a) : 𝕜) := by
      rw [RCLike.star_def, RCLike.conj_ofReal]
    have hsq : (Real.sqrt (hH.eigenvalues a) : 𝕜) *
        (Real.sqrt (hH.eigenvalues a) : 𝕜) = (hH.eigenvalues a : 𝕜) := by
      rw [← RCLike.ofReal_mul, Real.mul_self_sqrt hs_nonneg]
    calc
      (replacementKrausFamily ρ' hρ' (a, b))ᴴ * replacementKrausFamily ρ' hρ' (a, b)
          = ((Real.sqrt (hH.eigenvalues a) : 𝕜) * (Real.sqrt (hH.eigenvalues a) : 𝕜)) •
              (((U * Matrix.single a b (1 : 𝕜))ᴴ) * (U * Matrix.single a b (1 : 𝕜))) := by
            simp only [replacementKrausFamily_apply, U, Matrix.conjTranspose_smul, hstar,
              Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = (hH.eigenvalues a : 𝕜) •
            ((Matrix.single a b (1 : 𝕜))ᴴ * (Uᴴ * U) * Matrix.single a b (1 : 𝕜)) := by
            rw [hsq, Matrix.conjTranspose_mul]
            simp only [Matrix.mul_assoc]
      _ = (hH.eigenvalues a : 𝕜) • Matrix.single b b (1 : 𝕜) := by
            rw [hU, Matrix.mul_one, Matrix.conjTranspose_single, star_one,
              Matrix.single_mul_single_same, mul_one]
  simp_rw [hterm, ← Finset.smul_sum, sum_single_diag_one, ← Finset.sum_smul]
  have hsum : (∑ a : n, (hH.eigenvalues a : 𝕜)) = 1 :=
    hH.trace_eq_sum_eigenvalues.symm.trans hρ'.trace
  rw [hsum, one_smul]

/-- Applying `Matrix.krausChannel (replacementKrausFamily ρ' hρ')` to any matrix `X` yields
`X.trace • ρ'`. -/
theorem krausChannel_replacementKrausFamily_eq (ρ' : Matrix n n 𝕜) (hρ' : ρ'.IsDensityMatrix)
    (X : Matrix n n 𝕜) :
    Matrix.krausChannel (replacementKrausFamily ρ' hρ') X = X.trace • ρ' := by
  rw [Matrix.krausChannel_apply, Fintype.sum_prod_type]
  let hH := hρ'.isHermitian
  let U : Matrix n n 𝕜 := hH.eigenvectorUnitary
  have hterm (a b : n) :
      replacementKrausFamily ρ' hρ' (a, b) * X * (replacementKrausFamily ρ' hρ' (a, b))ᴴ =
        (hH.eigenvalues a : 𝕜) •
          (U * (X b b • Matrix.single a a (1 : 𝕜)) * Uᴴ) := by
    have hs_nonneg : 0 ≤ hH.eigenvalues a := hρ'.posSemidef.eigenvalues_nonneg a
    have hstar : star (Real.sqrt (hH.eigenvalues a) : 𝕜) = (Real.sqrt (hH.eigenvalues a) : 𝕜) := by
      rw [RCLike.star_def, RCLike.conj_ofReal]
    have hsq : (Real.sqrt (hH.eigenvalues a) : 𝕜) *
        (Real.sqrt (hH.eigenvalues a) : 𝕜) = (hH.eigenvalues a : 𝕜) := by
      rw [← RCLike.ofReal_mul, Real.mul_self_sqrt hs_nonneg]
    calc
      replacementKrausFamily ρ' hρ' (a, b) * X * (replacementKrausFamily ρ' hρ' (a, b))ᴴ
          = ((Real.sqrt (hH.eigenvalues a) : 𝕜) * (Real.sqrt (hH.eigenvalues a) : 𝕜)) •
              ((U * Matrix.single a b (1 : 𝕜)) * X * (U * Matrix.single a b (1 : 𝕜))ᴴ) := by
            simp only [replacementKrausFamily_apply, U, Matrix.conjTranspose_smul, hstar,
              Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = (hH.eigenvalues a : 𝕜) •
            (U * (Matrix.single a b (1 : 𝕜) * X * Matrix.single b a (1 : 𝕜)) * Uᴴ) := by
            rw [hsq, Matrix.conjTranspose_mul, Matrix.conjTranspose_single, star_one]
            simp only [Matrix.mul_assoc]
      _ = (hH.eigenvalues a : 𝕜) • (U * (X b b • Matrix.single a a (1 : 𝕜)) * Uᴴ) := by
            rw [single_mul_mul_single]
  simp_rw [hterm]
  have hinner (a : n) :
      (∑ b : n, (hH.eigenvalues a : 𝕜) • (U * (X b b • Matrix.single a a (1 : 𝕜)) * Uᴴ)) =
        X.trace • (U * ((hH.eigenvalues a : 𝕜) • Matrix.single a a (1 : 𝕜)) * Uᴴ) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [← Finset.sum_smul]
    have htr : (∑ b : n, hH.eigenvalues a * X b b) = X.trace * hH.eigenvalues a := by
      rw [← Finset.mul_sum, mul_comm]
      rfl
    rw [htr]
  simp_rw [hinner, ← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_smul_single_eq_diagonal]
  have hspec : U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ = ρ' := by
    conv_rhs => rw [hH.spectral_theorem]
    rfl
  rw [hspec]

/-- The spectral replacement Kraus family `replacementKrausFamily ρ'₁ hρ'₁` maps any source
density matrix `ρ₁` directly to `ρ'₁`. -/
theorem krausChannel_replacementKrausFamily_of_isDensityMatrix {ρ₁ : Matrix n n 𝕜}
    (hρ₁ : ρ₁.IsDensityMatrix) (ρ'₁ : Matrix n n 𝕜) (hρ'₁ : ρ'₁.IsDensityMatrix) :
    Matrix.krausChannel (replacementKrausFamily ρ'₁ hρ'₁) ρ₁ = ρ'₁ := by
  rw [krausChannel_replacementKrausFamily_eq, hρ₁.trace, one_smul]

/-- For any source density matrix `ρ₁` and target density matrix `ρ'₁`, there exists a
trace-preserving Kraus family `E : (n × n) → Matrix n n 𝕜` mapping `ρ₁` to `ρ'₁`. -/
theorem exists_isKrausFamily_krausChannel_eq {ρ₁ ρ'₁ : Matrix n n 𝕜}
    (hρ₁ : ρ₁.IsDensityMatrix) (hρ'₁ : ρ'₁.IsDensityMatrix) :
    ∃ E : (n × n) → Matrix n n 𝕜, IsKrausFamily E ∧ Matrix.krausChannel E ρ₁ = ρ'₁ :=
  ⟨replacementKrausFamily ρ'₁ hρ'₁, isKrausFamily_replacementKrausFamily ρ'₁ hρ'₁,
    krausChannel_replacementKrausFamily_of_isDensityMatrix hρ₁ ρ'₁ hρ'₁⟩

end ReplacementKraus

/-! ### Section 3: Strategy Equivalence Between Kraus Pairs and Density Pairs -/

section StrategyEquivalence

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- For any reference density matrices `ρ₁, ρ₀` and any target density matrices `ρ'₁, ρ'₀`, there
exists a trace-preserving attacker Kraus pair `(E₀, E₁)` indexed by `n × n` mapping `ρ₁` to `ρ'₁`
and `ρ₀` to `ρ'₀`. -/
theorem exists_isAttackerKrausPair_eq {ρ₁ ρ₀ ρ'₁ ρ'₀ : Matrix n n 𝕜}
    (hρ₁ : ρ₁.IsDensityMatrix) (hρ₀ : ρ₀.IsDensityMatrix)
    (hρ'₁ : ρ'₁.IsDensityMatrix) (hρ'₀ : ρ'₀.IsDensityMatrix) :
    ∃ E₀ E₁ : (n × n) → Matrix n n 𝕜,
      IsAttackerKrausPair E₀ E₁ ∧
        Matrix.krausChannel E₁ ρ₁ = ρ'₁ ∧ Matrix.krausChannel E₀ ρ₀ = ρ'₀ :=
  ⟨replacementKrausFamily ρ'₀ hρ'₀, replacementKrausFamily ρ'₁ hρ'₁,
    isAttackerKrausPair_iff.mpr
      ⟨isKrausFamily_replacementKrausFamily ρ'₀ hρ'₀,
        isKrausFamily_replacementKrausFamily ρ'₁ hρ'₁⟩,
    krausChannel_replacementKrausFamily_of_isDensityMatrix hρ₁ ρ'₁ hρ'₁,
    krausChannel_replacementKrausFamily_of_isDensityMatrix hρ₀ ρ'₀ hρ'₀⟩

/-- Specialization of attacker Kraus-pair existence to reference spectral ensembles
`spectralDensity r₁ ψ₁` and `spectralDensity r₀ ψ₀` with nonnegative weights summing to `1`. -/
theorem exists_isAttackerKrausPair_spectralDensity
    {r₁ r₀ : n → ℝ} (ψ₁ ψ₀ : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n))
    (hr₁_nonneg : ∀ i, 0 ≤ r₁ i) (hr₁_sum : ∑ i, r₁ i = 1)
    (hr₀_nonneg : ∀ j, 0 ≤ r₀ j) (hr₀_sum : ∑ j, r₀ j = 1)
    {ρ'₁ ρ'₀ : Matrix n n 𝕜}
    (hρ'₁ : ρ'₁.IsDensityMatrix) (hρ'₀ : ρ'₀.IsDensityMatrix) :
    ∃ E₀ E₁ : (n × n) → Matrix n n 𝕜,
      IsAttackerKrausPair E₀ E₁ ∧
        Matrix.krausChannel E₁ (spectralDensity r₁ ψ₁) = ρ'₁ ∧
        Matrix.krausChannel E₀ (spectralDensity r₀ ψ₀) = ρ'₀ :=
  exists_isAttackerKrausPair_eq
    (isDensityMatrix_spectralDensity ψ₁ hr₁_nonneg hr₁_sum)
    (isDensityMatrix_spectralDensity ψ₀ hr₀_nonneg hr₀_sum)
    hρ'₁ hρ'₀

/-- For any reference density matrices `ρ₀` and `ρ₁`, the set of state pairs achievable by
trace-preserving attacker Kraus pairs `(E₀, E₁)` indexed by `n × n` equals the set of all pairs of
density matrices on `n`. -/
theorem attackerActionImage_eq_densityPairs {ρ₀ ρ₁ : Matrix n n 𝕜}
    (hρ₀ : ρ₀.IsDensityMatrix) (hρ₁ : ρ₁.IsDensityMatrix) :
    { p : Matrix n n 𝕜 × Matrix n n 𝕜 |
      ∃ E₀ E₁ : (n × n) → Matrix n n 𝕜,
        IsAttackerKrausPair E₀ E₁ ∧
          Matrix.krausChannel E₀ ρ₀ = p.1 ∧ Matrix.krausChannel E₁ ρ₁ = p.2 } =
      { p | p.1.IsDensityMatrix ∧ p.2.IsDensityMatrix } := by
  ext ⟨ρ'₀, ρ'₁⟩
  simp only [Set.mem_ofPred_eq, isAttackerKrausPair_iff]
  constructor
  · rintro ⟨E₀, E₁, ⟨hE₀, hE₁⟩, rfl, rfl⟩
    exact ⟨isDensityMatrix_krausChannel_of_isKrausFamily hρ₀ hE₀,
      isDensityMatrix_krausChannel_of_isKrausFamily hρ₁ hE₁⟩
  · rintro ⟨hρ'₀, hρ'₁⟩
    obtain ⟨E₀, E₁, hpair, h₁, h₀⟩ := exists_isAttackerKrausPair_eq hρ₁ hρ₀ hρ'₁ hρ'₀
    exact ⟨E₀, E₁, isAttackerKrausPair_iff.mp hpair, h₀, h₁⟩

/-- Equivalence of the set of extended-real attacker objective values `attackerCostEReal`
achievable over attacker Kraus pairs `(E₀, E₁)` and over density matrix pairs `(ρ'₁, ρ'₀)`. -/
theorem image_attackerCostEReal_krausPair_eq {ρ₁ ρ₀ : Matrix n n 𝕜}
    (hρ₁ : ρ₁.IsDensityMatrix) (hρ₀ : ρ₀.IsDensityMatrix) (lam : ℝ) (P : Matrix n n 𝕜) :
    { c : EReal |
      ∃ E₀ E₁ : (n × n) → Matrix n n 𝕜,
        IsAttackerKrausPair E₀ E₁ ∧
          attackerCostEReal ρ₁ ρ₀ lam (Matrix.krausChannel E₁ ρ₁)
            (Matrix.krausChannel E₀ ρ₀) P = c } =
      { c : EReal |
        ∃ ρ'₁ ρ'₀ : Matrix n n 𝕜,
          ρ'₁.IsDensityMatrix ∧ ρ'₀.IsDensityMatrix ∧
            attackerCostEReal ρ₁ ρ₀ lam ρ'₁ ρ'₀ P = c } := by
  ext c
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨E₀, E₁, hpair, rfl⟩
    obtain ⟨hE₀, hE₁⟩ := isAttackerKrausPair_iff.mp hpair
    exact ⟨Matrix.krausChannel E₁ ρ₁, Matrix.krausChannel E₀ ρ₀,
      isDensityMatrix_krausChannel_of_isKrausFamily hρ₁ hE₁,
      isDensityMatrix_krausChannel_of_isKrausFamily hρ₀ hE₀, rfl⟩
  · rintro ⟨ρ'₁, ρ'₀, hρ'₁, hρ'₀, rfl⟩
    obtain ⟨E₀, E₁, hpair, h₁, h₀⟩ := exists_isAttackerKrausPair_eq hρ₁ hρ₀ hρ'₁ hρ'₀
    exact ⟨E₀, E₁, hpair, by rw [h₁, h₀]⟩

end StrategyEquivalence

/-! ### Section 4: Counterexamples for Unital and Hermitian Kraus Restrictions -/

section Counterexamples

universe u

/-- For any family of Hermitian matrices `E`, the unital sum condition `IsUnitalKrausFamily E` is
equivalent to the trace-preserving condition `IsKrausFamily E`. -/
theorem isUnitalKrausFamily_iff_isKrausFamily_of_isHermitian
    {𝕜 n ι : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype ι]
    {E : ι → Matrix n n 𝕜} (hH : ∀ k, (E k).IsHermitian) :
    IsUnitalKrausFamily E ↔ IsKrausFamily E := by
  simp only [isUnitalKrausFamily_iff, isKrausFamily_iff]
  have hterm : ∀ k, E k * (E k)ᴴ = (E k)ᴴ * E k := fun k ↦ by rw [(hH k).eq]
  simp_rw [hterm]

private theorem injective_eigenvalues_diagonal_two {a b : ℝ} (hab : a ≠ b)
    (hH : (Matrix.diagonal ![a, b]).IsHermitian) :
    Function.Injective hH.eigenvalues := by
  intro i j hij
  by_contra hne
  have h01 : hH.eigenvalues 0 = hH.eigenvalues 1 := by
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · exact hij
    · exact hij.symm
    · exact (hne rfl).elim
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) =
      hH.eigenvalues 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext r s
    fin_cases r <;> fin_cases s <;> simp [h01]
  have hspec : Matrix.diagonal ![a, b] =
      (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) *
        Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
        (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᴴ := by
    conv_lhs => rw [hH.spectral_theorem]
    rfl
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul] at hspec
  have hU : (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) *
      (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᴴ = 1 :=
    Unitary.coe_mul_star_self hH.eigenvectorUnitary
  rw [Matrix.mul_one, hU] at hspec
  have ha : a = hH.eigenvalues 0 := by
    simpa using congr_fun (congr_fun hspec 0) 0
  have hb : b = hH.eigenvalues 0 := by
    simpa using congr_fun (congr_fun hspec 1) 1
  exact hab (ha.trans hb.symm)

private theorem diagonal_two_density_posDef_simple {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hsum : a + b = 1) (hab : a ≠ b) :
    (Matrix.diagonal ![a, b]).IsDensityMatrix ∧ (Matrix.diagonal ![a, b]).PosDef ∧
      (∃ hH : (Matrix.diagonal ![a, b]).IsHermitian, Function.Injective hH.eigenvalues) := by
  have hpos : (Matrix.diagonal ![a, b]).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> simp [ha, hb]
  have hdens : (Matrix.diagonal ![a, b]).IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨hpos.posSemidef, ?_⟩
    simpa [Matrix.trace, Fin.sum_univ_two] using hsum
  exact ⟨hdens, hpos, ⟨hpos.isHermitian, injective_eigenvalues_diagonal_two hab hpos.isHermitian⟩⟩

/-- There exist a `2 × 2` real positive-definite density matrix `ρ₁` with distinct eigenvalues and
a `4`-element family `E : (Fin 2 × Fin 2) → Matrix (Fin 2) (Fin 2) ℝ` satisfying the unital
completeness relation `IsUnitalKrausFamily E` (`∑ k, E k * (E k)ᴴ = 1`) such that
`Matrix.krausChannel E ρ₁` is not a density matrix. -/
theorem exists_unitalKrausFamily_not_isDensityMatrix :
    ∃ (ρ₁ : Matrix (Fin 2) (Fin 2) ℝ)
      (E : (Fin 2 × Fin 2) → Matrix (Fin 2) (Fin 2) ℝ),
      ρ₁.IsDensityMatrix ∧ ρ₁.PosDef ∧
        (∃ hH₁ : ρ₁.IsHermitian, Function.Injective hH₁.eigenvalues) ∧
        IsUnitalKrausFamily E ∧ ¬ (Matrix.krausChannel E ρ₁).IsDensityMatrix := by
  let ρ₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 4, 3 / 4]
  let E : (Fin 2 × Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun p ↦
    if p = (0, 0) then Matrix.single 0 0 1
    else if p = (1, 0) then Matrix.single 1 0 1
    else 0
  obtain ⟨hρ₁, hρ₁_pos, hInj₁⟩ :=
    diagonal_two_density_posDef_simple (a := 1 / 4) (b := 3 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hE : IsUnitalKrausFamily E := by
    rw [isUnitalKrausFamily_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mul_apply, Matrix.single]
  have hnot : ¬ (Matrix.krausChannel E ρ₁).IsDensityMatrix := by
    intro hd
    have htr := hd.trace
    simp [Matrix.krausChannel_apply, E, ρ₁, Matrix.trace, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.single] at htr
    norm_num at htr
  exact ⟨ρ₁, E, hρ₁, hρ₁_pos, hInj₁, hE, hnot⟩

private theorem unital_krausChannel_entry_bound {ι : Type u} [Fintype ι]
    {E : ι → Matrix (Fin 2) (Fin 2) ℝ} (hE : IsUnitalKrausFamily E) :
    Matrix.krausChannel E (Matrix.diagonal (![2 / 3, 1 / 3] : Fin 2 → ℝ)) 0 0 ≤ 2 / 3 := by
  let ρ₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2 / 3, 1 / 3]
  have hstep (k : ι) :
      (E k * ρ₁ * (E k)ᴴ) 0 0 ≤ (2 / 3 : ℝ) * (E k * (E k)ᴴ) 0 0 := by
    have hlhs : (E k * ρ₁ * (E k)ᴴ) 0 0 =
        (2 / 3 : ℝ) * (E k 0 0) ^ 2 + (1 / 3 : ℝ) * (E k 0 1) ^ 2 := by
      simp [ρ₁, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hrhs : (E k * (E k)ᴴ) 0 0 = (E k 0 0) ^ 2 + (E k 0 1) ^ 2 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [hlhs, hrhs]
    nlinarith [sq_nonneg (E k 0 1)]
  have hsum_le :
      (∑ k : ι, (E k * ρ₁ * (E k)ᴴ) 0 0) ≤ (∑ k : ι, (2 / 3 : ℝ) * (E k * (E k)ᴴ) 0 0) :=
    Finset.sum_le_sum fun k _ ↦ hstep k
  have hunital_00 : (∑ k : ι, (E k * (E k)ᴴ) 0 0) = 1 := by
    simpa [Matrix.sum_apply] using congr_fun (congr_fun (isUnitalKrausFamily_iff.mp hE) 0) 0
  rw [← Finset.mul_sum, hunital_00, mul_one] at hsum_le
  simpa [ρ₁, Matrix.krausChannel_apply, Matrix.sum_apply] using hsum_le

/-- There exist `2 × 2` real positive-definite density matrices `ρ₁` and `ρ'₁` with distinct
eigenvalues such that no finite unital operator-sum family `E` (`∑ k, E k * (E k)ᴴ = 1`) maps `ρ₁`
to `ρ'₁`. -/
theorem exists_unitalKrausFamily_no_solution :
    ∃ ρ₁ ρ'₁ : Matrix (Fin 2) (Fin 2) ℝ,
      ρ₁.IsDensityMatrix ∧ ρ₁.PosDef ∧
        (∃ hH₁ : ρ₁.IsHermitian, Function.Injective hH₁.eigenvalues) ∧
        ρ'₁.IsDensityMatrix ∧ ρ'₁.PosDef ∧
        (∃ hH'₁ : ρ'₁.IsHermitian, Function.Injective hH'₁.eigenvalues) ∧
        ∀ {ι : Type u} [Fintype ι] (E : ι → Matrix (Fin 2) (Fin 2) ℝ),
          IsUnitalKrausFamily E → Matrix.krausChannel E ρ₁ ≠ ρ'₁ := by
  let ρ₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2 / 3, 1 / 3]
  let ρ'₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![5 / 6, 1 / 6]
  obtain ⟨hρ₁, hρ₁_pos, hInj₁⟩ :=
    diagonal_two_density_posDef_simple (a := 2 / 3) (b := 1 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hρ'₁, hρ'₁_pos, hInj'₁⟩ :=
    diagonal_two_density_posDef_simple (a := 5 / 6) (b := 1 / 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨ρ₁, ρ'₁, hρ₁, hρ₁_pos, hInj₁, hρ'₁, hρ'₁_pos, hInj'₁, ?_⟩
  intro ι _ E hE hEq
  have hle : Matrix.krausChannel E ρ₁ 0 0 ≤ 2 / 3 := unital_krausChannel_entry_bound hE
  have hval : Matrix.krausChannel E ρ₁ 0 0 = 5 / 6 := by rw [hEq]; simp [ρ'₁]
  linarith

/-- There exist `2 × 2` real positive-definite density matrices `ρ₁` and `ρ'₁` with distinct
eigenvalues such that no finite family `E` of Hermitian matrices satisfying `IsKrausFamily E`
(equivalently `IsUnitalKrausFamily E`) maps `ρ₁` to `ρ'₁`. -/
theorem exists_hermitian_kraus_no_solution :
    ∃ ρ₁ ρ'₁ : Matrix (Fin 2) (Fin 2) ℝ,
      ρ₁.IsDensityMatrix ∧ ρ₁.PosDef ∧
        (∃ hH₁ : ρ₁.IsHermitian, Function.Injective hH₁.eigenvalues) ∧
        ρ'₁.IsDensityMatrix ∧ ρ'₁.PosDef ∧
        (∃ hH'₁ : ρ'₁.IsHermitian, Function.Injective hH'₁.eigenvalues) ∧
        ∀ {ι : Type u} [Fintype ι] (E : ι → Matrix (Fin 2) (Fin 2) ℝ),
          (∀ k, (E k).IsHermitian) → IsKrausFamily E →
            Matrix.krausChannel E ρ₁ ≠ ρ'₁ := by
  obtain ⟨ρ₁, ρ'₁, hρ₁, hρ₁_pos, hInj₁, hρ'₁, hρ'₁_pos, hInj'₁, hno⟩ :=
    exists_unitalKrausFamily_no_solution.{u}
  exact ⟨ρ₁, ρ'₁, hρ₁, hρ₁_pos, hInj₁, hρ'₁, hρ'₁_pos, hInj'₁, fun E hH hE ↦
    hno E ((isUnitalKrausFamily_iff_isKrausFamily_of_isHermitian hH).mpr hE)⟩

end Counterexamples

end Papers.arxiv_2211_02228
