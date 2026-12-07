module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Zhang, Giuseppe Mussardo, "Hidden
   Bethe states in a partially integrable model", arXiv:2205.03425 (v3),
   https://arxiv.org/abs/2205.03425v3, DOI: https://doi.org/10.1103/PhysRevB.106.134420. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03425.GroundState
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial
public import TauCeti.Analysis.Matrix.Entropy
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Bipartite Reduced Density Matrices and Slater Ground-State Entanglement Entropy

Formalization of the bipartite reduced density matrix formalism, block-diagonal von Neumann
entropy additivity, and Section V.A (`\label{sec:entropy}`, lines 472–490) of Zhang and Mussardo
(`arXiv:2205.03425v3`) under standard Lean axioms:

- Bipartite pure-state density matrices `pureStateDensityMatrix` and half-chain reduced density
  matrices `bipartiteReducedDensity`, plus `cfc_blockDiagonal'` and
  `vonNeumannEntropy_blockDiagonal'`.
- Exact Schmidt decomposition (`normSlaterGroundState_schmidt`) and reduced density matrix
  (`bipartiteReducedDensity_normSlaterGroundState`) of the normalized Slater ground state for
  $N \ge L = 2l$.
- Exact ground-state entanglement entropy
  $S_A = \log \binom{2l}{l} = -\binom{2l}{l}\frac{(l!)^2}{(2l)!}\log\frac{(l!)^2}{(2l)!}$ and
  Stirling volume-law thermodynamic limit $S_A / (2l) \to \log 2$.

## Main declarations

- **Bipartite density matrices and block-diagonal entropy**: `bipartiteSiteEquiv`,
  `bipartiteConfigEquiv`, `bipartiteKet`, `pureStateDensityMatrix`, `bipartiteReducedDensity`,
  `isDensityMatrix_bipartiteReducedDensity`, `posSemidef_blockDiagonal'`, `trace_blockDiagonal'`,
  `cfc_blockDiagonal'`, `vonNeumannEntropy_blockDiagonal'`,
  `bipartiteReducedDensity_eq_conj_blockDiagonal'`.
- **Section V.A (ground state)**: `normSlaterGroundState`, `norm_normSlaterGroundState`,
  `halfSlaterKet`, `halfSlaterComplKet`, `normSlaterGroundState_schmidt`,
  `bipartiteReducedDensity_normSlaterGroundState`, `vonNeumannEntropy_slaterGroundState`,
  `vonNeumannEntropy_slaterGroundState_eq_factorial_form`, `log_factorial_sub_stirling_bounds`,
  `tendsto_log_centralBinom_div_two_mul`, `tendsto_slaterEntropy_div_two_mul`.

## Source correspondence

- Source: `AFMXXZPRB2nd.tex` (`arXiv:2205.03425v3`), Section V.A
  (lines 472–490).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2205_03425

open Filter Topology
open scoped ComplexOrder Matrix

/-! ### 1. Bipartite Density Matrices, Block-Diagonal Entropy, and Schmidt Reduction -/

/-- Canonical bipartition equivalence `Fin (2 * l) ≃ Fin l ⊕ Fin l` splitting a chain of even
length `L = 2 * l` into left (`Fin l`) and right (`Fin l`) halves. -/
def bipartiteSiteEquiv (l : ℕ) : Fin (2 * l) ≃ Fin l ⊕ Fin l :=
  (finCongr (two_mul l)).trans finSumFinEquiv.symm

/-- Explicit value of `(bipartiteSiteEquiv l).symm (Sum.inl a)`. -/
theorem bipartiteSiteEquiv_symm_inl (l : ℕ) (a : Fin l) :
    (bipartiteSiteEquiv l).symm (Sum.inl a) = ⟨a.1, by omega⟩ := by
  ext; simp [bipartiteSiteEquiv]

/-- Explicit value of `(bipartiteSiteEquiv l).symm (Sum.inr b)`. -/
theorem bipartiteSiteEquiv_symm_inr (l : ℕ) (b : Fin l) :
    (bipartiteSiteEquiv l).symm (Sum.inr b) = ⟨l + b.1, by omega⟩ := by
  ext; simp [bipartiteSiteEquiv, add_comm]

/-- Canonical bipartition of spin configurations `(Fin (2 * l) → Fin N)` into left and right
half-chain configurations `(Fin l → Fin N) × (Fin l → Fin N)`. -/
def bipartiteConfigEquiv (l N : ℕ) :
    (Fin (2 * l) → Fin N) ≃ (Fin l → Fin N) × (Fin l → Fin N) where
  toFun c :=
    (fun a ↦ c ((bipartiteSiteEquiv l).symm (Sum.inl a)),
      fun b ↦ c ((bipartiteSiteEquiv l).symm (Sum.inr b)))
  invFun p j :=
    match bipartiteSiteEquiv l j with
    | Sum.inl a => p.1 a
    | Sum.inr b => p.2 b
  left_inv c := by
    ext j; dsimp only
    split <;> rename_i x hx <;> rw [(bipartiteSiteEquiv l).eq_symm_apply.mpr hx]
  right_inv p := by
    ext j <;> dsimp only <;> rw [Equiv.apply_symm_apply]

@[simp]
theorem bipartiteConfigEquiv_apply (l N : ℕ) (c : Fin (2 * l) → Fin N) :
    bipartiteConfigEquiv l N c =
      (fun a ↦ c ((bipartiteSiteEquiv l).symm (Sum.inl a)),
        fun b ↦ c ((bipartiteSiteEquiv l).symm (Sum.inr b))) := by
  rfl

@[simp]
theorem bipartiteConfigEquiv_symm_inl (l N : ℕ) (cA cB : Fin l → Fin N) (a : Fin l) :
    (bipartiteConfigEquiv l N).symm (cA, cB) ((bipartiteSiteEquiv l).symm (Sum.inl a)) =
      cA a := by
  change (match bipartiteSiteEquiv l ((bipartiteSiteEquiv l).symm (Sum.inl a)) with
    | Sum.inl x => cA x | Sum.inr y => cB y) = cA a
  rw [Equiv.apply_symm_apply]

@[simp]
theorem bipartiteConfigEquiv_symm_inr (l N : ℕ) (cA cB : Fin l → Fin N) (b : Fin l) :
    (bipartiteConfigEquiv l N).symm (cA, cB) ((bipartiteSiteEquiv l).symm (Sum.inr b)) =
      cB b := by
  change (match bipartiteSiteEquiv l ((bipartiteSiteEquiv l).symm (Sum.inr b)) with
    | Sum.inl x => cA x | Sum.inr y => cB y) = cB b
  rw [Equiv.apply_symm_apply]

/-- Tensor product ket $|\varphi\rangle_A \otimes |\chi\rangle_B$ in `SpinChainSpace (2 * l) N`. -/
noncomputable def bipartiteKet (l N : ℕ) (φ χ : SpinChainSpace l N) : SpinChainSpace (2 * l) N :=
  (WithLp.equiv 2 ((Fin (2 * l) → Fin N) → ℂ)).symm fun c ↦
    φ (bipartiteConfigEquiv l N c).1 * χ (bipartiteConfigEquiv l N c).2

@[simp]
theorem bipartiteKet_apply (l N : ℕ) (φ χ : SpinChainSpace l N) (c : Fin (2 * l) → Fin N) :
    bipartiteKet l N φ χ c =
      φ (bipartiteConfigEquiv l N c).1 * χ (bipartiteConfigEquiv l N c).2 := by
  rfl

/-- Tensor product of computational basis kets $|c_A\rangle \otimes |c_B\rangle$. -/
theorem bipartiteKet_basisKet (l N : ℕ) (cA cB : Fin l → Fin N) :
    bipartiteKet l N (basisKet cA) (basisKet cB) =
      basisKet ((bipartiteConfigEquiv l N).symm (cA, cB)) := by
  ext c
  simp only [bipartiteKet_apply, basisKet_apply]
  have hiff : (bipartiteConfigEquiv l N c).1 = cA ∧ (bipartiteConfigEquiv l N c).2 = cB ↔
      c = (bipartiteConfigEquiv l N).symm (cA, cB) :=
    ⟨fun ⟨h1, h2⟩ ↦ (bipartiteConfigEquiv l N).eq_symm_apply.mpr (Prod.ext h1 h2),
      fun hc ↦ hc ▸ by simp⟩
  by_cases hc : c = (bipartiteConfigEquiv l N).symm (cA, cB)
  · subst hc; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
    by_cases h1 : (bipartiteConfigEquiv l N c).1 = cA
    · have h2 : (bipartiteConfigEquiv l N c).2 ≠ cB := fun h ↦ hc (hiff.mp ⟨h1, h⟩)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, mul_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, zero_mul]

/-- Bilinearity of `bipartiteKet` over finite sums on both factors. -/
theorem bipartiteKet_sum_sum {l N : ℕ} {ι₁ ι₂ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (a : ι₁ → SpinChainSpace l N) (b : ι₂ → SpinChainSpace l N) :
    bipartiteKet l N (∑ i ∈ s₁, a i) (∑ j ∈ s₂, b j) =
      ∑ i ∈ s₁, ∑ j ∈ s₂, bipartiteKet l N (a i) (b j) := by
  ext c
  simp only [bipartiteKet_apply, spinChain_sum_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Scalar homogeneity of `bipartiteKet`. -/
theorem bipartiteKet_smul_smul (l N : ℕ) (z₁ z₂ : ℂ) (φ χ : SpinChainSpace l N) :
    bipartiteKet l N (z₁ • φ) (z₂ • χ) = (z₁ * z₂) • bipartiteKet l N φ χ := by
  ext c
  change (z₁ * φ (bipartiteConfigEquiv l N c).1) * (z₂ * χ (bipartiteConfigEquiv l N c).2) =
    (z₁ * z₂) * (φ (bipartiteConfigEquiv l N c).1 * χ (bipartiteConfigEquiv l N c).2)
  ring

/-- Pure-state density matrix $|\psi\rangle\langle\psi|$ on a finite Euclidean space. -/
def pureStateDensityMatrix {α : Type*} (ψ : EuclideanSpace ℂ α) : Matrix α α ℂ :=
  Matrix.of fun x y ↦ ψ x * star (ψ y)

/-- Defining matrix formula for `pureStateDensityMatrix`. -/
theorem pureStateDensityMatrix_def {α : Type*} (ψ : EuclideanSpace ℂ α) :
    pureStateDensityMatrix ψ = Matrix.of fun x y ↦ ψ x * star (ψ y) := by
  rfl

@[simp]
theorem pureStateDensityMatrix_apply {α : Type*} (ψ : EuclideanSpace ℂ α) (x y : α) :
    pureStateDensityMatrix ψ x y = ψ x * star (ψ y) := by
  rfl

/-- Every pure-state matrix $|\psi\rangle\langle\psi|$ is positive semidefinite. -/
theorem posSemidef_pureStateDensityMatrix {α : Type*} [Finite α]
    (ψ : EuclideanSpace ℂ α) : (pureStateDensityMatrix ψ).PosSemidef := by
  have := Fintype.ofFinite α
  let v : Matrix α Unit ℂ := Matrix.of fun x _ ↦ ψ x
  have hM : pureStateDensityMatrix ψ = v * vᴴ := by
    ext x y
    simp [pureStateDensityMatrix, v, Matrix.mul_apply]
  rw [hM]
  simpa only [Matrix.mul_one] using Matrix.PosSemidef.one.mul_mul_conjTranspose_same v

/-- The trace of `pureStateDensityMatrix ψ` equals $\|\psi\|^2$. -/
theorem trace_pureStateDensityMatrix {α : Type*} [Fintype α]
    (ψ : EuclideanSpace ℂ α) : (pureStateDensityMatrix ψ).trace = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change ψ x * star (ψ x) = ((‖ψ x‖ ^ 2 : ℝ) : ℂ)
  simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- If $\|\psi\| = 1$, then `pureStateDensityMatrix ψ` is a density matrix. -/
theorem isDensityMatrix_pureStateDensityMatrix {α : Type*} [Fintype α]
    {ψ : EuclideanSpace ℂ α} (hψ : ‖ψ‖ = 1) : (pureStateDensityMatrix ψ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  exact ⟨posSemidef_pureStateDensityMatrix ψ, by simp [trace_pureStateDensityMatrix, hψ]⟩

/-- Half-chain reduced density matrix $\rho_A = \mathrm{tr}_B |\psi\rangle\langle\psi|$ for a
state $\psi \in (\mathbb{C}^N)^{\otimes 2l}$. -/
def bipartiteReducedDensity (l N : ℕ) (ψ : SpinChainSpace (2 * l) N) :
    Matrix (Fin l → Fin N) (Fin l → Fin N) ℂ :=
  Matrix.partialTraceRight
    ((pureStateDensityMatrix ψ).submatrix
      (bipartiteConfigEquiv l N).symm (bipartiteConfigEquiv l N).symm)

/-- Defining partial-trace formula for `bipartiteReducedDensity`. -/
theorem bipartiteReducedDensity_def (l N : ℕ) (ψ : SpinChainSpace (2 * l) N) :
    bipartiteReducedDensity l N ψ =
      Matrix.partialTraceRight
        ((pureStateDensityMatrix ψ).submatrix
          (bipartiteConfigEquiv l N).symm (bipartiteConfigEquiv l N).symm) := by
  rfl

/-- Entrywise expansion of `bipartiteReducedDensity`. -/
theorem bipartiteReducedDensity_apply (l N : ℕ) (ψ : SpinChainSpace (2 * l) N)
    (cA cA' : Fin l → Fin N) :
    bipartiteReducedDensity l N ψ cA cA' =
      ∑ cB : Fin l → Fin N,
        ψ ((bipartiteConfigEquiv l N).symm (cA, cB)) *
          star (ψ ((bipartiteConfigEquiv l N).symm (cA', cB))) := by
  simp [bipartiteReducedDensity, Matrix.partialTraceRight_apply]

/-- For every unit vector $\psi \in (\mathbb{C}^N)^{\otimes 2l}$, the half-chain reduced density
matrix `bipartiteReducedDensity l N ψ` is a density matrix. -/
theorem isDensityMatrix_bipartiteReducedDensity (l N : ℕ) {ψ : SpinChainSpace (2 * l) N}
    (hψ : ‖ψ‖ = 1) : (bipartiteReducedDensity l N ψ).IsDensityMatrix := by
  have hfull : ((pureStateDensityMatrix ψ).submatrix
      (bipartiteConfigEquiv l N).symm (bipartiteConfigEquiv l N).symm).IsDensityMatrix :=
    (Matrix.isDensityMatrix_submatrix_equiv (bipartiteConfigEquiv l N).symm).mpr
      (isDensityMatrix_pureStateDensityMatrix hψ)
  rw [Matrix.isDensityMatrix_iff]
  exact ⟨hfull.posSemidef.partialTraceRight,
    (Matrix.trace_partialTraceRight _).trans hfull.trace⟩

private lemma isHermitian_blockDiagonal' {ι : Type*} [DecidableEq ι]
    {m' : ι → Type*} {M : ∀ i, Matrix (m' i) (m' i) ℂ} (hM : ∀ i, (M i).IsHermitian) :
    (Matrix.blockDiagonal' M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.blockDiagonal'_conjTranspose]
  congr 1; funext i; exact (hM i).eq

/-- Positive semidefiniteness of `Matrix.blockDiagonal'`. -/
theorem posSemidef_blockDiagonal' {ι : Type*} [Finite ι] [DecidableEq ι]
    {m' : ι → Type*} [∀ i, Finite (m' i)]
    {M : ∀ i, Matrix (m' i) (m' i) ℂ} (hM : ∀ i, (M i).PosSemidef) :
    (Matrix.blockDiagonal' M).PosSemidef := by
  have := Fintype.ofFinite ι
  have := fun i ↦ Fintype.ofFinite (m' i)
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_blockDiagonal' fun i ↦ (hM i).1) fun x ↦ ?_
  have hsum : star x ⬝ᵥ (Matrix.blockDiagonal' M *ᵥ x) =
      ∑ i : ι, star (fun a ↦ x ⟨i, a⟩) ⬝ᵥ (M i *ᵥ fun a ↦ x ⟨i, a⟩) := by
    simp only [dotProduct, Matrix.mulVec, ← Finset.univ_sigma_univ, Finset.sum_sigma,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [Matrix.blockDiagonal'_apply_eq]
    · intro j _ hji
      exact Finset.sum_eq_zero fun b _ ↦ by
        simp [Matrix.blockDiagonal'_apply_ne M a b hji.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [hsum]
  exact Finset.sum_nonneg fun i _ ↦ (hM i).dotProduct_mulVec_nonneg _

/-- Trace of `Matrix.blockDiagonal'` is the sum of block traces. -/
theorem trace_blockDiagonal' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m' : ι → Type*} [∀ i, Fintype (m' i)]
    {R : Type*} [AddCommMonoid R] (M : ∀ i, Matrix (m' i) (m' i) R) :
    (Matrix.blockDiagonal' M).trace = ∑ i : ι, (M i).trace := by
  change (∑ p : Σ i, m' i, Matrix.blockDiagonal' M p p) = ∑ i : ι, ∑ a : m' i, M i a a
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  exact Matrix.blockDiagonal'_apply_eq M i a a

/-- Functional calculus `cfc f` commutes with `Matrix.blockDiagonal'` for Hermitian blocks. -/
theorem cfc_blockDiagonal' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m' : ι → Type*} [∀ i, Fintype (m' i)] [∀ i, DecidableEq (m' i)]
    (M : ∀ i, Matrix (m' i) (m' i) ℂ) (hM : ∀ i, (M i).IsHermitian) (f : ℝ → ℝ) :
    cfc f (Matrix.blockDiagonal' M) = Matrix.blockDiagonal' (fun i ↦ cfc f (M i)) := by
  classical
  let B := Matrix.blockDiagonal' M
  have hB : B.IsHermitian := isHermitian_blockDiagonal' hM
  let W (i : ι) : Matrix (Σ j, m' j) (m' i) ℂ :=
    Matrix.of fun p b ↦ if p = ⟨i, b⟩ then (1 : ℂ) else 0
  have hWW_eq (i : ι) : (W i)ᴴ * W i = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.of_apply]
    rw [Finset.sum_eq_single ⟨i, a⟩]
    · simp only [↓reduceIte, star_one, one_mul]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : (⟨i, a⟩ : Σ k, m' k) ≠ ⟨i, b⟩ := fun h ↦ hab (by cases h; rfl)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, Matrix.one_apply_ne hab]
    · intro p _ hp
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp, star_zero, zero_mul]
    · intro hp; exact False.elim (hp (Finset.mem_univ _))
  have hWW_ne {i j : ι} (hij : i ≠ j) : (W i)ᴴ * W j = 0 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.of_apply]
    rw [Finset.sum_eq_single ⟨i, a⟩]
    · simp only [↓reduceIte, star_one, one_mul]
      have hne : (⟨i, a⟩ : Σ k, m' k) ≠ ⟨j, b⟩ := fun h ↦ hij (congrArg Sigma.fst h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, Matrix.zero_apply]
    · intro p _ hp
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp, star_zero, zero_mul]
    · intro hp; exact False.elim (hp (Finset.mem_univ _))
  have hBW (i : ι) : B * W i = W i * M i := by
    ext ⟨k, a⟩ b
    simp only [Matrix.mul_apply, W, Matrix.of_apply, B]
    rw [Fintype.sum_eq_single ⟨i, b⟩]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
      by_cases hki : k = i
      · subst hki
        rw [Matrix.blockDiagonal'_apply_eq, Finset.sum_eq_single a]
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul]
        · intro x _ hxa
          have hne : (⟨k, a⟩ : Σ j, m' j) ≠ ⟨k, x⟩ := fun h ↦ hxa (by cases h; rfl)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul]
        · intro ha; exact False.elim (ha (Finset.mem_univ a))
      · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hki]
        refine (Finset.sum_eq_zero fun x _ ↦ ?_).symm
        have hne : (⟨k, a⟩ : Σ j, m' j) ≠ ⟨i, x⟩ := fun h ↦ hki (congrArg Sigma.fst h)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul]
    · intro q hq
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq, mul_zero]
  have hcfc : ∀ i : ι, cfc f B * W i = W i * cfc f (M i) :=
    fun i ↦ hB.cfc_mul_eq_mul_cfc (hM i) (hBW i) f
  have hpick : ∀ (A : Matrix (Σ k, m' k) (Σ k, m' k) ℂ) (i j : ι) (a : m' i) (b : m' j),
      ((W i)ᴴ * (A * W j)) a b = A ⟨i, a⟩ ⟨j, b⟩ := by
    intro A i j a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.of_apply]
    rw [Finset.sum_eq_single ⟨i, a⟩]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, star_one, one_mul]
      rw [Finset.sum_eq_single ⟨j, b⟩]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
      · intro q _ hq
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq, mul_zero]
      · intro hq; exact False.elim (hq (Finset.mem_univ _))
    · intro p _ hp
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp, star_zero, zero_mul]
    · intro hp; exact False.elim (hp (Finset.mem_univ _))
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [← hpick (cfc f B) i j a b, hcfc j, ← Matrix.mul_assoc]
  by_cases hij : i = j
  · subst hij
    rw [hWW_eq i, Matrix.one_mul, Matrix.blockDiagonal'_apply_eq]
  · rw [hWW_ne hij, Matrix.zero_mul, Matrix.zero_apply, Matrix.blockDiagonal'_apply_ne _ _ _ hij]

/-- Additivity of von Neumann entropy across Hermitian blocks of `Matrix.blockDiagonal'`. -/
theorem vonNeumannEntropy_blockDiagonal' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m' : ι → Type*} [∀ i, Fintype (m' i)] [∀ i, DecidableEq (m' i)]
    (M : ∀ i, Matrix (m' i) (m' i) ℂ) (hM : ∀ i, (M i).IsHermitian) :
    (Matrix.blockDiagonal' M).vonNeumannEntropy = ∑ i : ι, (M i).vonNeumannEntropy := by
  rw [Matrix.vonNeumannEntropy_def, cfc_blockDiagonal' M hM, trace_blockDiagonal', map_sum]
  simp only [Matrix.vonNeumannEntropy_def]

/-- Isometric block-diagonal reduction of `bipartiteReducedDensity l N ψ` for any bipartite
expansion $\psi = \sum_{s,i,j} A_{s,i,j}\, |u_{s,i}\rangle_A \otimes |v_{s,j}\rangle_B$ over
orthonormal subsystem families $\{u_{s,i}\}$ and $\{v_{s,j}\}$. -/
theorem bipartiteReducedDensity_eq_conj_blockDiagonal'
    {l N : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ]
    {α β : σ → Type*} [∀ s, Fintype (α s)] [∀ s, DecidableEq (α s)]
    [∀ s, Fintype (β s)]
    (u : ∀ s, α s → SpinChainSpace l N) (v : ∀ s, β s → SpinChainSpace l N)
    (hu : Orthonormal ℂ (fun p : (Σ s, α s) ↦ u p.1 p.2))
    (hv : Orthonormal ℂ (fun q : (Σ s, β s) ↦ v q.1 q.2))
    (A : ∀ s, α s → β s → ℂ)
    {ψ : SpinChainSpace (2 * l) N}
    (hψ : ψ = ∑ s : σ, ∑ i : α s, ∑ j : β s, A s i j • bipartiteKet l N (u s i) (v s j)) :
    let W : Matrix (Fin l → Fin N) (Σ s, α s) ℂ := Matrix.of fun cA p ↦ u p.1 p.2 cA
    let B : ∀ s, Matrix (α s) (α s) ℂ :=
      fun s ↦ Matrix.of fun i i' ↦ ∑ j : β s, A s i j * star (A s i' j)
    Wᴴ * W = 1 ∧ bipartiteReducedDensity l N ψ = W * Matrix.blockDiagonal' B * Wᴴ := by
  classical
  intro W B
  have hu' := orthonormal_iff_ite.mp hu
  have hv' := orthonormal_iff_ite.mp hv
  have hW : Wᴴ * W = 1 := by
    ext ⟨s, i⟩ ⟨s', i'⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.of_apply,
      Matrix.one_apply]
    have hinner : (∑ cA : Fin l → Fin N, star (u s i cA) * u s' i' cA) =
        inner ℂ (u s i) (u s' i') := by
      simp [PiLp.inner_apply, mul_comm]
    rw [hinner]
    exact hu' ⟨s, i⟩ ⟨s', i'⟩
  refine ⟨hW, ?_⟩
  have hψ_eval : ∀ cA cB : Fin l → Fin N,
      ψ ((bipartiteConfigEquiv l N).symm (cA, cB)) =
        ∑ s : σ, ∑ i : α s, ∑ j : β s, A s i j * (u s i cA * v s j cB) := by
    intro cA cB
    rw [hψ]
    simp only [spinChain_sum_apply, PiLp.smul_apply, smul_eq_mul, bipartiteKet_apply,
      bipartiteConfigEquiv_apply, bipartiteConfigEquiv_symm_inl, bipartiteConfigEquiv_symm_inr]
  have hv_sum : ∀ s s' : σ, ∀ j : β s, ∀ j' : β s',
      (∑ cB : Fin l → Fin N, v s j cB * star (v s' j' cB)) =
        if (⟨s', j'⟩ : Σ t, β t) = ⟨s, j⟩ then 1 else 0 := by
    intro s s' j j'
    have hinner : (∑ cB : Fin l → Fin N, v s j cB * star (v s' j' cB)) =
        inner ℂ (v s' j') (v s j) := by
      simp [PiLp.inner_apply]
    rw [hinner]
    exact hv' ⟨s', j'⟩ ⟨s, j⟩
  ext cA cA'
  rw [bipartiteReducedDensity_apply]
  simp_rw [hψ_eval, star_sum, star_mul]
  calc ∑ cB : Fin l → Fin N,
        (∑ s, ∑ i, ∑ j, A s i j * (u s i cA * v s j cB)) *
          (∑ s', ∑ i', ∑ j', star (v s' j' cB) * star (u s' i' cA') * star (A s' i' j'))
      = ∑ s, ∑ i, ∑ j, ∑ s', ∑ i', ∑ j',
          (A s i j * star (A s' i' j') * u s i cA * star (u s' i' cA')) *
            (∑ cB : Fin l → Fin N, v s j cB * star (v s' j' cB)) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s' _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
          exact Finset.sum_congr rfl fun cB _ ↦ by ring
    _ = ∑ s, ∑ i, ∑ j, ∑ i',
          A s i j * star (A s i' j) * u s i cA * star (u s i' cA') := by
          simp_rw [hv_sum]
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single s]
          · refine Finset.sum_congr rfl fun i' _ ↦ ?_
            rw [Finset.sum_eq_single j]
            · simp
            · intro j' _ hj'; simp [hj']
            · intro hj; exact False.elim (hj (Finset.mem_univ j))
          · intro s' _ hs'
            exact Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun j' _ ↦ by
              have hne : (⟨s', j'⟩ : Σ t, β t) ≠ ⟨s, j⟩ := fun h ↦ hs' (congrArg Sigma.fst h)
              simp [hne]
          · intro hs; exact False.elim (hs (Finset.mem_univ s))
    _ = ∑ s, ∑ i, ∑ i', u s i cA * (∑ j, A s i j * star (A s i' j)) * star (u s i' cA') := by
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i' _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (W * Matrix.blockDiagonal' B * Wᴴ) cA cA' := by
          rw [Matrix.mul_assoc]
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.of_apply,
            Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_eq_single s]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i' _ ↦ ?_
            simp only [Matrix.blockDiagonal'_apply_eq, B, Matrix.of_apply]
            ring
          · intro s' _ hs'
            rw [Finset.mul_sum]
            exact Finset.sum_eq_zero fun i' _ ↦ by
              simp [Matrix.blockDiagonal'_apply_ne B i i' hs'.symm]
          · intro hs; exact False.elim (hs (Finset.mem_univ s))

/-! ### 2. Section V.A: Ground State Entanglement Entropy for $N \ge L = 2l$ -/

/-- Normalized Slater-determinant ground state $|\mathrm{GS}\rangle / \sqrt{(2l)!}$ on a chain
of length $L = 2l$ (`\eqref{eq:basis}`, Section V.A). -/
noncomputable def normSlaterGroundState (l N : ℕ) (c : Fin (2 * l) ↪ Fin N) :
    SpinChainSpace (2 * l) N :=
  (((Nat.factorial (2 * l) : ℝ)⁻¹.sqrt : ℝ) : ℂ) • slaterGroundState (2 * l) N c

/-- Defining formula for `normSlaterGroundState`. -/
theorem normSlaterGroundState_def (l N : ℕ) (c : Fin (2 * l) ↪ Fin N) :
    normSlaterGroundState l N c =
      (((Nat.factorial (2 * l) : ℝ)⁻¹.sqrt : ℝ) : ℂ) • slaterGroundState (2 * l) N c := by
  rfl

/-- `normSlaterGroundState` has unit norm for every $l, N$ and embedding $c$. -/
theorem norm_normSlaterGroundState (l N : ℕ) (c : Fin (2 * l) ↪ Fin N) :
    ‖normSlaterGroundState l N c‖ = 1 := by
  rw [normSlaterGroundState_def, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [← sq_eq_sq₀ (by positivity) zero_le_one, mul_pow,
    Real.sq_sqrt (by positivity), normSq_slaterGroundState, one_pow]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

private lemma card_powersetCard_compl {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (S : Finset.powersetCard k (Finset.univ : Finset α)) :
    S.1ᶜ.card = Fintype.card α - k := by
  rw [Finset.card_compl, (Finset.mem_powersetCard.mp S.2).2]

private lemma orderIsoOfFin_symm_val_eq {α : Type*} [LinearOrder α] {n : ℕ}
    {S₁ S₂ : Finset α} (h₁ : S₁.card = n) (h₂ : S₂.card = n) (h : S₁ = S₂)
    {x : α} (hx₁ : x ∈ S₁) (hx₂ : x ∈ S₂) :
    (S₁.orderIsoOfFin h₁).symm ⟨x, hx₁⟩ = (S₂.orderIsoOfFin h₂).symm ⟨x, hx₂⟩ := by
  subst h; rfl

theorem card_finset_compl_of_equiv {m a b : ℕ} (e : Fin m ≃ Fin a ⊕ Fin b)
    (S : Finset.powersetCard a (Finset.univ : Finset (Fin m))) : S.1ᶜ.card = b := by
  have hm := Fintype.card_congr e
  simp only [Fintype.card_sum, Fintype.card_fin] at hm
  rw [card_powersetCard_compl S, Fintype.card_fin]
  omega

/-- Canonical shuffle permutation in $\mathfrak{S}_m$ associated with a split equivalence
`e : Fin m ≃ Fin a ⊕ Fin b` and an $a$-element subset `S ⊆ Fin m`, mapping `e⁻¹ (inl p)`
increasingly onto `S` and `e⁻¹ (inr q)` increasingly onto `Sᶜ`. -/
noncomputable def splitPerm {m a b : ℕ} (e : Fin m ≃ Fin a ⊕ Fin b)
    (S : Finset.powersetCard a (Finset.univ : Finset (Fin m))) : Equiv.Perm (Fin m) :=
  let Sc : Finset (Fin m) := S.1ᶜ
  let hS : S.1.card = a := (Finset.mem_powersetCard.mp S.2).2
  let hSc : Sc.card = b := card_finset_compl_of_equiv e S
  let eL : Fin a ≃ S.1 := (S.1.orderIsoOfFin hS).toEquiv
  let eR : Fin b ≃ Sc := (Sc.orderIsoOfFin hSc).toEquiv
  let f : Fin m → Fin m := fun j ↦
    match e j with
    | Sum.inl p => (eL p : Fin m)
    | Sum.inr q => (eR q : Fin m)
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ hj
    change (match e j₁ with | Sum.inl p => (eL p : Fin m) | Sum.inr q => (eR q : Fin m)) =
      (match e j₂ with | Sum.inl p => (eL p : Fin m) | Sum.inr q => (eR q : Fin m)) at hj
    cases h1 : e j₁ with
    | inl p₁ =>
      cases h2 : e j₂ with
      | inl p₂ =>
        rw [h1, h2] at hj
        exact e.injective (h1.trans (eL.injective (Subtype.ext hj) ▸ h2.symm))
      | inr q₂ =>
        rw [h1, h2] at hj
        have hmem : (eL p₁ : Fin m) ∈ S.1 := (eL p₁).2
        have hmem' : (eR q₂ : Fin m) ∈ Sc := (eR q₂).2
        have heq : (eL p₁ : Fin m) = (eR q₂ : Fin m) := hj
        rw [heq] at hmem
        exact False.elim ((Finset.mem_compl.mp hmem') hmem)
    | inr q₁ =>
      cases h2 : e j₂ with
      | inl p₂ =>
        rw [h1, h2] at hj
        have hmem1 : (eR q₁ : Fin m) ∈ Sc := (eR q₁).2
        have hmem2 : (eL p₂ : Fin m) ∈ S.1 := (eL p₂).2
        have heq : (eR q₁ : Fin m) = (eL p₂ : Fin m) := hj
        rw [← heq] at hmem2
        exact False.elim ((Finset.mem_compl.mp hmem1) hmem2)
      | inr q₂ =>
        rw [h1, h2] at hj
        exact e.injective (h1.trans (eR.injective (Subtype.ext hj) ▸ h2.symm))
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)

/-- Left-half evaluation of `splitPerm`. -/
theorem splitPerm_inl {m a b : ℕ} (e : Fin m ≃ Fin a ⊕ Fin b)
    (S : Finset.powersetCard a (Finset.univ : Finset (Fin m))) (p : Fin a) :
    splitPerm e S (e.symm (Sum.inl p)) =
      S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 p := by
  simp only [splitPerm, Equiv.ofBijective_apply, Equiv.apply_symm_apply,
    RelIso.coe_fn_toEquiv, Finset.coe_orderIsoOfFin_apply]

/-- Right-half evaluation of `splitPerm`. -/
theorem splitPerm_inr {m a b : ℕ} (e : Fin m ≃ Fin a ⊕ Fin b)
    (S : Finset.powersetCard a (Finset.univ : Finset (Fin m))) (q : Fin b) :
    splitPerm e S (e.symm (Sum.inr q)) =
      S.1ᶜ.orderEmbOfFin (card_finset_compl_of_equiv e S) q := by
  simp only [splitPerm, Equiv.ofBijective_apply, Equiv.apply_symm_apply,
    RelIso.coe_fn_toEquiv, Finset.coe_orderIsoOfFin_apply]

/-- Coset decomposition equivalence $\mathfrak{S}_m \simeq \binom{\mathrm{Fin}\, m}{a} \times
\mathfrak{S}_a \times \mathfrak{S}_b$ induced by `e : Fin m ≃ Fin a ⊕ Fin b`. -/
noncomputable def splitPermEquiv {m a b : ℕ} (e : Fin m ≃ Fin a ⊕ Fin b) :
    Finset.powersetCard a (Finset.univ : Finset (Fin m)) ×
        Equiv.Perm (Fin a) × Equiv.Perm (Fin b) ≃ Equiv.Perm (Fin m) where
  toFun p := splitPerm e p.1 * Equiv.permCongr e.symm (Equiv.sumCongr p.2.1 p.2.2)
  invFun σ :=
    let S : Finset (Fin m) := Finset.univ.image fun p : Fin a ↦ σ (e.symm (Sum.inl p))
    have hS : S.card = a := by
      change (Finset.univ.image fun p : Fin a ↦ σ (e.symm (Sum.inl p))).card = a
      rw [Finset.card_image_of_injective Finset.univ (fun p₁ p₂ h ↦
        Sum.inl.inj (e.symm.injective (σ.injective h))), Finset.card_fin]
    let Sc : Finset (Fin m) := Sᶜ
    have hSc : Sc.card = b := by
      have hm := Fintype.card_congr e
      simp only [Fintype.card_sum, Fintype.card_fin] at hm
      dsimp only [Sc]; rw [Finset.card_compl, hS, Fintype.card_fin]; omega
    let S' : Finset.powersetCard a (Finset.univ : Finset (Fin m)) :=
      ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩⟩
    have hinS : ∀ p : Fin a, σ (e.symm (Sum.inl p)) ∈ S :=
      fun p ↦ Finset.mem_image_of_mem _ (Finset.mem_univ p)
    have hinSc : ∀ q : Fin b, σ (e.symm (Sum.inr q)) ∈ Sc := fun q ↦ by
      dsimp only [Sc, S]
      rw [Finset.mem_compl, Finset.mem_image]
      rintro ⟨p, _, hp⟩
      have heq := e.symm.injective (σ.injective hp)
      simp at heq
    let σA : Equiv.Perm (Fin a) :=
      Equiv.ofBijective
        (fun p ↦ (S.orderIsoOfFin hS).symm ⟨σ (e.symm (Sum.inl p)), hinS p⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun p₁ p₂ hp ↦ by
          have hp' := congrArg Subtype.val ((S.orderIsoOfFin hS).symm.injective hp)
          exact Sum.inl.inj (e.symm.injective (σ.injective hp')), rfl⟩)
    let σB : Equiv.Perm (Fin b) :=
      Equiv.ofBijective
        (fun q ↦ (Sc.orderIsoOfFin hSc).symm ⟨σ (e.symm (Sum.inr q)), hinSc q⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun q₁ q₂ hq ↦ by
          have hq' := congrArg Subtype.val ((Sc.orderIsoOfFin hSc).symm.injective hq)
          exact Sum.inr.inj (e.symm.injective (σ.injective hq')), rfl⟩)
    (S', σA, σB)
  left_inv p := by
    rcases p with ⟨S, σA, σB⟩
    let σ := splitPerm e S * Equiv.permCongr e.symm (Equiv.sumCongr σA σB)
    have hS : (Finset.univ.image fun p : Fin a ↦ σ (e.symm (Sum.inl p))) = S.1 := by
      ext x
      simp only [σ, Finset.mem_image, Finset.mem_univ, true_and, Equiv.Perm.mul_apply,
        Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.sumCongr_apply,
        Sum.map_inl, splitPerm_inl]
      refine ⟨fun ⟨p, hp⟩ ↦ hp ▸ Finset.orderEmbOfFin_mem S.1 _ _, fun hx ↦ ?_⟩
      let hSc := (Finset.mem_powersetCard.mp S.2).2
      refine ⟨σA.symm ((S.1.orderIsoOfFin hSc).symm ⟨x, hx⟩), ?_⟩
      rw [Equiv.apply_symm_apply, ← Finset.coe_orderIsoOfFin_apply]
      exact congrArg Subtype.val ((S.1.orderIsoOfFin hSc).apply_symm_apply ⟨x, hx⟩)
    have hS_card : (Finset.univ.image fun p : Fin a ↦ σ (e.symm (Sum.inl p))).card = a := by
      rw [hS]; exact (Finset.mem_powersetCard.mp S.2).2
    have hS' : (⟨Finset.univ.image fun p : Fin a ↦ σ (e.symm (Sum.inl p)),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card⟩⟩ :
        Finset.powersetCard a (Finset.univ : Finset (Fin m))) = S := Subtype.ext hS
    refine Prod.ext hS' (Prod.ext (Equiv.ext fun p ↦ ?_) (Equiv.ext fun q ↦ ?_))
    · simp only [Equiv.ofBijective_apply]
      have hp1 : σ (e.symm (Sum.inl p)) =
          S.1.orderIsoOfFin (Finset.mem_powersetCard.mp S.2).2 (σA p) := by
        simp [σ, Equiv.permCongr_apply, splitPerm_inl, Finset.coe_orderIsoOfFin_apply]
      have hp_mem : σ (e.symm (Sum.inl p)) ∈ S.1 := hp1 ▸ Finset.coe_mem _
      rw [orderIsoOfFin_symm_val_eq _ (Finset.mem_powersetCard.mp S.2).2 hS _ hp_mem]
      exact (S.1.orderIsoOfFin (Finset.mem_powersetCard.mp S.2).2).symm_apply_eq.mpr
        (Subtype.ext hp1)
    · have hSc : S.1ᶜ.card = b := card_finset_compl_of_equiv e S
      have hSc_eq : (Finset.univ.image fun p : Fin a ↦ σ (e.symm (Sum.inl p)))ᶜ = S.1ᶜ := by
        rw [hS]
      simp only [Equiv.ofBijective_apply]
      have hq1 : σ (e.symm (Sum.inr q)) = S.1ᶜ.orderIsoOfFin hSc (σB q) := by
        simp [σ, Equiv.permCongr_apply, splitPerm_inr, Finset.coe_orderIsoOfFin_apply]
      have hq_mem : σ (e.symm (Sum.inr q)) ∈ S.1ᶜ := hq1 ▸ Finset.coe_mem _
      rw [orderIsoOfFin_symm_val_eq _ hSc hSc_eq _ hq_mem]
      exact (S.1ᶜ.orderIsoOfFin hSc).symm_apply_eq.mpr (Subtype.ext hq1)
  right_inv σ := by
    refine Equiv.ext fun j ↦ ?_
    let T := Finset.univ.image fun p : Fin a ↦ σ (e.symm (Sum.inl p))
    have hT : T.card = a := by
      rw [Finset.card_image_of_injective Finset.univ (fun p₁ p₂ h ↦
        Sum.inl.inj (e.symm.injective (σ.injective h))), Finset.card_fin]
    have hTc : Tᶜ.card = b := by
      have hm := Fintype.card_congr e
      simp only [Fintype.card_sum, Fintype.card_fin] at hm
      rw [Finset.card_compl, hT, Fintype.card_fin]; omega
    simp only [Equiv.Perm.mul_apply, Equiv.permCongr_apply, Equiv.symm_symm]
    rcases hj : e j with p | q
    · rw [Equiv.sumCongr_apply, Sum.map_inl, splitPerm_inl, ← Finset.coe_orderIsoOfFin_apply]
      have hj' : j = e.symm (Sum.inl p) := e.eq_symm_apply.mpr hj
      simp only [Equiv.ofBijective_apply]
      have hcoe := congrArg Subtype.val
        ((T.orderIsoOfFin hT).apply_symm_apply
          ⟨σ (e.symm (Sum.inl p)),
            Finset.mem_image_of_mem (fun p : Fin a ↦ σ (e.symm (Sum.inl p))) (Finset.mem_univ p)⟩)
      exact hcoe.trans (congrArg σ hj'.symm)
    · rw [Equiv.sumCongr_apply, Sum.map_inr, splitPerm_inr, ← Finset.coe_orderIsoOfFin_apply]
      have hj' : j = e.symm (Sum.inr q) := e.eq_symm_apply.mpr hj
      simp only [Equiv.ofBijective_apply]
      have hin : σ (e.symm (Sum.inr q)) ∈ Tᶜ := by
        rw [Finset.mem_compl, Finset.mem_image]
        rintro ⟨p, _, hp⟩
        have heq := e.symm.injective (σ.injective hp)
        simp at heq
      have hcoe := congrArg Subtype.val
        ((Tᶜ.orderIsoOfFin hTc).apply_symm_apply ⟨σ (e.symm (Sum.inr q)), hin⟩)
      exact hcoe.trans (congrArg σ hj'.symm)

@[simp]
theorem splitPermEquiv_apply {m a b : ℕ} (e : Fin m ≃ Fin a ⊕ Fin b)
    (p : Finset.powersetCard a (Finset.univ : Finset (Fin m)) ×
      Equiv.Perm (Fin a) × Equiv.Perm (Fin b)) :
    splitPermEquiv e p =
      splitPerm e p.1 * Equiv.permCongr e.symm (Equiv.sumCongr p.2.1 p.2.2) := by
  rfl

/-- Canonical shuffle permutation in $\mathfrak{S}_{2l}$ mapping the left half `0..l-1`
increasingly onto `S` and the right half `l..2l-1` increasingly onto `Sᶜ`. -/
noncomputable def slaterSplitPerm (l : ℕ)
    (S : Finset.powersetCard l (Finset.univ : Finset (Fin (2 * l)))) :
    Equiv.Perm (Fin (2 * l)) :=
  splitPerm (bipartiteSiteEquiv l) S

private lemma slaterSplitPerm_inl (l : ℕ)
    (S : Finset.powersetCard l (Finset.univ : Finset (Fin (2 * l)))) (a : Fin l) :
    slaterSplitPerm l S ((bipartiteSiteEquiv l).symm (Sum.inl a)) =
      S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 a :=
  splitPerm_inl (bipartiteSiteEquiv l) S a

private lemma slaterSplitPerm_inr (l : ℕ)
    (S : Finset.powersetCard l (Finset.univ : Finset (Fin (2 * l)))) (b : Fin l) :
    slaterSplitPerm l S ((bipartiteSiteEquiv l).symm (Sum.inr b)) =
      S.1ᶜ.orderEmbOfFin (by rw [card_powersetCard_compl S, Fintype.card_fin]; omega) b :=
  splitPerm_inr (bipartiteSiteEquiv l) S b

private noncomputable def slaterSplitPermEquiv (l : ℕ) :
    Finset.powersetCard l (Finset.univ : Finset (Fin (2 * l))) ×
        Equiv.Perm (Fin l) × Equiv.Perm (Fin l) ≃
      Equiv.Perm (Fin (2 * l)) :=
  splitPermEquiv (bipartiteSiteEquiv l)

private def halfLeftEmb {l N : ℕ} (c : Fin (2 * l) ↪ Fin N)
    (S : Finset.powersetCard l (Finset.univ : Finset (Fin (2 * l)))) : Fin l ↪ Fin N :=
  (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2).toEmbedding.trans c

private def halfComplEmb {l N : ℕ} (c : Fin (2 * l) ↪ Fin N)
    (S : Finset.powersetCard l (Finset.univ : Finset (Fin (2 * l)))) : Fin l ↪ Fin N :=
  (S.1ᶜ.orderEmbOfFin
    (by rw [card_powersetCard_compl S, Fintype.card_fin]; omega)).toEmbedding.trans c

/-- Normalized half-chain Slater determinant basis ket $|i_1, \dots, i_l\rangle$ on the left
colors `S` of `Fin (2 * l)` (Section V.A). -/
noncomputable def halfSlaterKet (l N : ℕ) (c : Fin (2 * l) ↪ Fin N)
    (S : Finset.powersetCard l (Finset.univ : Finset (Fin (2 * l)))) : SpinChainSpace l N :=
  (((Nat.factorial l : ℝ)⁻¹.sqrt : ℝ) : ℂ) • slaterGroundState l N (halfLeftEmb c S)

/-- Normalized complementary half-chain Slater determinant basis ket on `Sᶜ`. -/
noncomputable def halfSlaterComplKet (l N : ℕ) (c : Fin (2 * l) ↪ Fin N)
    (S : Finset.powersetCard l (Finset.univ : Finset (Fin (2 * l)))) : SpinChainSpace l N :=
  (((Nat.factorial l : ℝ)⁻¹.sqrt : ℝ) : ℂ) • slaterGroundState l N (halfComplEmb c S)

private lemma inner_slaterGroundState_disjoint {l N : ℕ} (c₁ c₂ : Fin l ↪ Fin N)
    (hdisj : Finset.univ.image c₁ ≠ Finset.univ.image c₂) :
    inner ℂ (slaterGroundState l N c₁) (slaterGroundState l N c₂) = 0 := by
  classical
  simp only [slaterGroundState_def, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    inner_basisKet]
  refine Finset.sum_eq_zero fun σ _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun τ _ ↦ ?_)
  have hne : c₁ ∘ τ ≠ c₂ ∘ σ := by
    intro heq; apply hdisj; ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨σ (τ.symm a), by simpa [ha] using (congrFun heq (τ.symm a)).symm⟩,
      fun ⟨b, hb⟩ ↦ ⟨τ (σ.symm b), by simpa [hb] using congrFun heq (σ.symm b)⟩⟩
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]

private lemma image_trans_orderEmb {l N n : ℕ} (T : Finset (Fin l)) (hT : T.card = n)
    (c : Fin l ↪ Fin N) :
    Finset.univ.image ((T.orderEmbOfFin hT).toEmbedding.trans c) = T.image c := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
    RelEmbedding.coe_toEmbedding]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨_, Finset.orderEmbOfFin_mem T hT a, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    let e := T.orderIsoOfFin hT
    exact ⟨e.symm ⟨j, hj⟩, by
      rw [← Finset.coe_orderIsoOfFin_apply, congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)]⟩

/-- The half-chain Slater basis kets `halfSlaterKet l N c` form an orthonormal family. -/
theorem orthonormal_halfSlaterKet (l N : ℕ) (c : Fin (2 * l) ↪ Fin N) :
    Orthonormal ℂ (halfSlaterKet l N c) := by
  rw [orthonormal_iff_ite]
  intro S₁ S₂
  rw [halfSlaterKet, halfSlaterKet, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  by_cases hS : S₁ = S₂
  · subst hS
    have hsq : inner ℂ (slaterGroundState l N (halfLeftEmb c S₁))
        (slaterGroundState l N (halfLeftEmb c S₁)) = ((Nat.factorial l : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, ← normSq_slaterGroundState l N (halfLeftEmb c S₁)]
      push_cast; rfl
    rw [hsq, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity),
      ← Complex.ofReal_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)),
      Complex.ofReal_one, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · have hne_im : Finset.univ.image (halfLeftEmb c S₁) ≠ Finset.univ.image (halfLeftEmb c S₂) := by
      intro heq
      apply hS; apply Subtype.ext
      rw [halfLeftEmb, image_trans_orderEmb, halfLeftEmb, image_trans_orderEmb] at heq
      exact Finset.image_injective c.injective heq
    rw [inner_slaterGroundState_disjoint _ _ hne_im, mul_zero, mul_zero,
      ite_eq_right_iff.mpr fun h ↦ absurd h hS]

/-- The complementary half-chain Slater basis kets `halfSlaterComplKet l N c` are orthonormal. -/
theorem orthonormal_halfSlaterComplKet (l N : ℕ) (c : Fin (2 * l) ↪ Fin N) :
    Orthonormal ℂ (halfSlaterComplKet l N c) := by
  rw [orthonormal_iff_ite]
  intro S₁ S₂
  rw [halfSlaterComplKet, halfSlaterComplKet, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]
  by_cases hS : S₁ = S₂
  · subst hS
    have hsq : inner ℂ (slaterGroundState l N (halfComplEmb c S₁))
        (slaterGroundState l N (halfComplEmb c S₁)) = ((Nat.factorial l : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, ← normSq_slaterGroundState l N (halfComplEmb c S₁)]
      push_cast; rfl
    rw [hsq, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity),
      ← Complex.ofReal_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)),
      Complex.ofReal_one, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · have hne_im :
        Finset.univ.image (halfComplEmb c S₁) ≠ Finset.univ.image (halfComplEmb c S₂) := by
      intro heq
      apply hS; apply Subtype.ext
      rw [halfComplEmb, image_trans_orderEmb, halfComplEmb, image_trans_orderEmb] at heq
      exact compl_injective (Finset.image_injective c.injective heq)
    rw [inner_slaterGroundState_disjoint _ _ hne_im, mul_zero, mul_zero,
      ite_eq_right_iff.mpr fun h ↦ absurd h hS]

/-- Exact Schmidt decomposition of the normalized Slater ground state across the middle cut
(Section V.A, line 481). -/
theorem normSlaterGroundState_schmidt (l N : ℕ) (c : Fin (2 * l) ↪ Fin N) :
    normSlaterGroundState l N c =
      ∑ S : Finset.powersetCard l (Finset.univ : Finset (Fin (2 * l))),
        (((Equiv.Perm.sign (slaterSplitPerm l S) : ℤ) : ℂ) *
          (((Nat.choose (2 * l) l : ℝ)⁻¹.sqrt : ℝ) : ℂ)) •
            bipartiteKet l N (halfSlaterKet l N c S) (halfSlaterComplKet l N c S) := by
  rw [normSlaterGroundState_def, slaterGroundState_def, Finset.smul_sum]
  rw [← Fintype.sum_equiv (slaterSplitPermEquiv l) _ _ fun _ ↦ rfl]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have hterm : ∀ σA σB : Equiv.Perm (Fin l),
      (((Nat.factorial (2 * l) : ℝ)⁻¹.sqrt : ℝ) : ℂ) •
        ((Equiv.Perm.sign (slaterSplitPermEquiv l (S, σA, σB)) : ℂ) •
          basisKet (c ∘ slaterSplitPermEquiv l (S, σA, σB))) =
      ((((Equiv.Perm.sign (slaterSplitPerm l S) : ℤ) : ℂ) *
          (((Nat.choose (2 * l) l : ℝ)⁻¹.sqrt : ℝ) : ℂ)) *
        ((Equiv.Perm.sign σA : ℂ) * (((Nat.factorial l : ℝ)⁻¹.sqrt : ℝ) : ℂ)) *
        ((Equiv.Perm.sign σB : ℂ) * (((Nat.factorial l : ℝ)⁻¹.sqrt : ℝ) : ℂ))) •
          bipartiteKet l N
            (basisKet (halfLeftEmb c S ∘ σA)) (basisKet (halfComplEmb c S ∘ σB)) := by
    intro σA σB
    have hbasis : basisKet (c ∘ slaterSplitPermEquiv l (S, σA, σB)) =
        bipartiteKet l N
          (basisKet (halfLeftEmb c S ∘ σA)) (basisKet (halfComplEmb c S ∘ σB)) := by
      rw [bipartiteKet_basisKet]
      congr 1
      ext j
      rcases hj : bipartiteSiteEquiv l j with a | b
      · have hj' : j = (bipartiteSiteEquiv l).symm (Sum.inl a) :=
          (bipartiteSiteEquiv l).eq_symm_apply.mpr hj
        rw [hj']
        simp [slaterSplitPermEquiv, splitPerm_inl, halfLeftEmb]
      · have hj' : j = (bipartiteSiteEquiv l).symm (Sum.inr b) :=
          (bipartiteSiteEquiv l).eq_symm_apply.mpr hj
        rw [hj']
        simp [slaterSplitPermEquiv, splitPerm_inr, halfComplEmb]
    rw [hbasis, smul_smul]
    congr 1
    have hsgn : (Equiv.Perm.sign (slaterSplitPermEquiv l (S, σA, σB)) : ℂ) =
        ((Equiv.Perm.sign (slaterSplitPerm l S) : ℤ) : ℂ) *
          (Equiv.Perm.sign σA : ℂ) * (Equiv.Perm.sign σB : ℂ) := by
      dsimp [slaterSplitPermEquiv]
      rw [splitPermEquiv_apply, Equiv.Perm.sign_mul, Equiv.Perm.sign_permCongr,
        Equiv.Perm.sign_sumCongr,
        show splitPerm (bipartiteSiteEquiv l) S = slaterSplitPerm l S from rfl]
      push_cast; ring
    have hsqrt : (Nat.factorial (2 * l) : ℝ)⁻¹.sqrt =
        (Nat.choose (2 * l) l : ℝ)⁻¹.sqrt *
          ((Nat.factorial l : ℝ)⁻¹.sqrt * (Nat.factorial l : ℝ)⁻¹.sqrt) := by
      have hfac := Nat.choose_mul_factorial_mul_factorial (show l ≤ 2 * l by omega)
      rw [show 2 * l - l = l by omega] at hfac
      have hfac' : (Nat.factorial (2 * l) : ℝ) =
          (Nat.choose (2 * l) l : ℝ) * ((Nat.factorial l : ℝ) * (Nat.factorial l : ℝ)) := by
        have : (2 * l).factorial = (2 * l).choose l * (l.factorial * l.factorial) := by
          linarith [hfac]
        exact_mod_cast this
      rw [hfac', mul_inv, mul_inv, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    rw [hsgn, hsqrt]; push_cast; ring
  simp_rw [hterm]
  rw [halfSlaterKet, halfSlaterComplKet, slaterGroundState_def, slaterGroundState_def,
    Finset.smul_sum, Finset.smul_sum, bipartiteKet_sum_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σA _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun σB _ ↦ ?_
  rw [bipartiteKet_smul_smul, bipartiteKet_smul_smul, smul_smul, smul_smul]
  congr 1; ring

/-- Exact diagonal reduced density matrix of `normSlaterGroundState l N c` in the orthonormal
`halfSlaterKet` basis: $\rho_A = W \bigl(\binom{2l}{l}^{-1} I\bigr) W^\dagger$ with
$W^\dagger W = I$. -/
theorem bipartiteReducedDensity_normSlaterGroundState (l N : ℕ) (c : Fin (2 * l) ↪ Fin N) :
    let W : Matrix (Fin l → Fin N)
        (Finset.powersetCard l (Finset.univ : Finset (Fin (2 * l)))) ℂ :=
      Matrix.of fun cA S ↦ halfSlaterKet l N c S cA
    Wᴴ * W = 1 ∧
      bipartiteReducedDensity l N (normSlaterGroundState l N c) =
        W * ((Nat.choose (2 * l) l : ℝ)⁻¹ •
          (1 : Matrix (Finset.powersetCard l (Finset.univ : Finset (Fin (2 * l))))
            (Finset.powersetCard l (Finset.univ : Finset (Fin (2 * l)))) ℂ)) * Wᴴ := by
  intro W
  let u : Unit → Finset.powersetCard l (Finset.univ : Finset (Fin (2 * l))) → SpinChainSpace l N :=
    fun _ S ↦ halfSlaterKet l N c S
  let v : Unit → Finset.powersetCard l (Finset.univ : Finset (Fin (2 * l))) → SpinChainSpace l N :=
    fun _ S ↦ halfSlaterComplKet l N c S
  let A : Unit → Finset.powersetCard l (Finset.univ : Finset (Fin (2 * l))) →
      Finset.powersetCard l (Finset.univ : Finset (Fin (2 * l))) → ℂ :=
    fun _ S T ↦ if S = T then
      ((Equiv.Perm.sign (slaterSplitPerm l S) : ℤ) : ℂ) *
        (((Nat.choose (2 * l) l : ℝ)⁻¹.sqrt : ℝ) : ℂ) else 0
  have hu : Orthonormal ℂ (fun p : (Σ _ : Unit, _) ↦ u p.1 p.2) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_, S₁⟩ ⟨_, S₂⟩
    simpa [u] using orthonormal_iff_ite.mp (orthonormal_halfSlaterKet l N c) S₁ S₂
  have hv : Orthonormal ℂ (fun q : (Σ _ : Unit, _) ↦ v q.1 q.2) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_, S₁⟩ ⟨_, S₂⟩
    simpa [v] using orthonormal_iff_ite.mp (orthonormal_halfSlaterComplKet l N c) S₁ S₂
  have hψ : normSlaterGroundState l N c =
      ∑ s : Unit, ∑ S, ∑ T, A s S T • bipartiteKet l N (u s S) (v s T) := by
    rw [normSlaterGroundState_schmidt]
    symm
    rw [Fintype.sum_unique]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.sum_eq_single S]
    · simp [A, u, v]
    · intro T _ hTS; simp [A, hTS.symm]
    · intro hS; exact False.elim (hS (Finset.mem_univ S))
  obtain ⟨hW0, hred⟩ := bipartiteReducedDensity_eq_conj_blockDiagonal' u v hu hv A hψ
  have hW : Wᴴ * W = 1 := by
    ext S₁ S₂
    have h1 := congrFun (congrFun hW0 ⟨(), S₁⟩) ⟨(), S₂⟩
    simpa [W, u, Matrix.mul_apply, Matrix.one_apply] using h1
  refine ⟨hW, ?_⟩
  have hB_eq : ∀ T S : Finset.powersetCard l (Finset.univ : Finset (Fin (2 * l))),
      (∑ j, A () T j * star (A () S j)) =
        (Nat.choose (2 * l) l : ℝ)⁻¹ • (if T = S then (1 : ℂ) else 0) := by
    intro T S
    by_cases hTS : T = S
    · subst hTS
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_single T]
      · simp only [A, ↓reduceIte, star_mul, Complex.star_def, Complex.conj_ofReal,
          map_intCast]
        have hsgn : ((Equiv.Perm.sign (slaterSplitPerm l T) : ℤ) : ℂ) *
            ((Equiv.Perm.sign (slaterSplitPerm l T) : ℤ) : ℂ) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign (slaterSplitPerm l T)) with h | h <;>
            simp [h]
        have hsq : (((Nat.choose (2 * l) l : ℝ)⁻¹.sqrt : ℝ) : ℂ) *
            (((Nat.choose (2 * l) l : ℝ)⁻¹.sqrt : ℝ) : ℂ) =
            ((Nat.choose (2 * l) l : ℝ)⁻¹ : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_inv,
            Complex.ofReal_natCast]
        calc (((Equiv.Perm.sign (slaterSplitPerm l T) : ℤ) : ℂ) *
              (((Nat.choose (2 * l) l : ℝ)⁻¹.sqrt : ℝ) : ℂ)) *
              ((((Nat.choose (2 * l) l : ℝ)⁻¹.sqrt : ℝ) : ℂ) *
                ((Equiv.Perm.sign (slaterSplitPerm l T) : ℤ) : ℂ))
            = (((Equiv.Perm.sign (slaterSplitPerm l T) : ℤ) : ℂ) *
                ((Equiv.Perm.sign (slaterSplitPerm l T) : ℤ) : ℂ)) *
                ((((Nat.choose (2 * l) l : ℝ)⁻¹.sqrt : ℝ) : ℂ) *
                  (((Nat.choose (2 * l) l : ℝ)⁻¹.sqrt : ℝ) : ℂ)) := by ring
          _ = (Nat.choose (2 * l) l : ℝ)⁻¹ • (1 : ℂ) := by
                rw [hsgn, hsq, one_mul, Complex.real_smul, mul_one]
                push_cast; rfl
      · intro j _ hj; simp [A, hj.symm]
      · intro hT; exact False.elim (hT (Finset.mem_univ T))
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hTS, smul_zero]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hTj : T = j
      · subst hTj; simp [A, Ne.symm hTS]
      · simp [A, hTj]
  rw [hred]
  ext cA cA'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    W, Matrix.of_apply, Fintype.sum_sigma, Fintype.sum_unique, Matrix.blockDiagonal'_apply_eq,
    hB_eq]
  rfl

/-- Exact bipartite von Neumann entanglement entropy of the Slater ground state (Section V.A):
$S_A(|\mathrm{GS}\rangle) = \log \binom{2l}{l}$. -/
theorem vonNeumannEntropy_slaterGroundState (l N : ℕ) (c : Fin (2 * l) ↪ Fin N) :
    (bipartiteReducedDensity l N (normSlaterGroundState l N c)).vonNeumannEntropy =
      Real.log ((2 * l).choose l : ℝ) := by
  classical
  have hnonempty : Nonempty (Finset.powersetCard l (Finset.univ : Finset (Fin (2 * l)))) := by
    obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq
      (show l ≤ (Finset.univ : Finset (Fin (2 * l))).card by
        rw [Finset.card_univ, Fintype.card_fin]; omega)
    exact ⟨⟨S, Finset.mem_powersetCard.mpr hS⟩⟩
  have hcard : Fintype.card (Finset.powersetCard l (Finset.univ : Finset (Fin (2 * l)))) =
      (2 * l).choose l := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  obtain ⟨hW, hred⟩ := bipartiteReducedDensity_normSlaterGroundState l N c
  rw [hred, Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hW, ← hcard,
    Matrix.vonNeumannEntropy_inv_card_smul_one]

/-- Equivalence with the explicit factorial form of Section V.A (line 485):
$S = -\binom{2l}{l} \frac{(l!)^2}{(2l)!} \log \frac{(l!)^2}{(2l)!}$. -/
theorem vonNeumannEntropy_slaterGroundState_eq_factorial_form (l N : ℕ)
    (c : Fin (2 * l) ↪ Fin N) :
    (bipartiteReducedDensity l N (normSlaterGroundState l N c)).vonNeumannEntropy =
      -((2 * l).choose l : ℝ) * (((Nat.factorial l : ℝ) ^ 2) / (Nat.factorial (2 * l) : ℝ)) *
        Real.log (((Nat.factorial l : ℝ) ^ 2) / (Nat.factorial (2 * l) : ℝ)) := by
  rw [vonNeumannEntropy_slaterGroundState l N c]
  have hfac := Nat.choose_mul_factorial_mul_factorial (show l ≤ 2 * l by omega)
  rw [show 2 * l - l = l by omega] at hfac
  have hfacR : ((2 * l).choose l : ℝ) *
      (((Nat.factorial l : ℝ) ^ 2) / (Nat.factorial (2 * l) : ℝ)) = 1 := by
    have hfac' : ((2 * l).choose l : ℝ) * (Nat.factorial l : ℝ) ^ 2 =
        (Nat.factorial (2 * l) : ℝ) := by
      have : (2 * l).choose l * l.factorial ^ 2 = (2 * l).factorial := by
        linarith [hfac, show l.factorial ^ 2 = l.factorial * l.factorial from sq _]
      exact_mod_cast this
    have hden : (Nat.factorial (2 * l) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hden]
    exact hfac'
  have hinv : (((Nat.factorial l : ℝ) ^ 2) / (Nat.factorial (2 * l) : ℝ)) =
      ((2 * l).choose l : ℝ)⁻¹ := eq_inv_of_mul_eq_one_right hfacR
  rw [hinv, Real.log_inv]
  have hch : ((2 * l).choose l : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hneg : -((2 * l).choose l : ℝ) * ((2 * l).choose l : ℝ)⁻¹ = -1 := by field_simp [hch]
  rw [show -((2 * l).choose l : ℝ) * ((2 * l).choose l : ℝ)⁻¹ * -Real.log ↑((2 * l).choose l) =
      (-((2 * l).choose l : ℝ) * ((2 * l).choose l : ℝ)⁻¹) * -Real.log ↑((2 * l).choose l) by ring,
    hneg]
  ring

/-- Effective non-asymptotic Stirling error bound: for every $m : \mathbb{N}$,
$0 \le \log(m!) - (m \log m - m) \le \frac{1}{2}\log(2(m + 1)) + 1$. -/
theorem log_factorial_sub_stirling_bounds (m : ℕ) :
    0 ≤ Real.log (Nat.factorial m : ℝ) - ((m : ℝ) * Real.log (m : ℝ) - (m : ℝ)) ∧
      Real.log (Nat.factorial m : ℝ) - ((m : ℝ) * Real.log (m : ℝ) - (m : ℝ)) ≤
        (1 / 2 : ℝ) * Real.log (2 * ((m : ℝ) + 1)) + 1 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [Nat.factorial_zero, Nat.cast_one, Real.log_one, Nat.cast_zero, Real.log_zero,
      mul_zero, sub_self, le_refl, zero_add, mul_one, true_and]
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hform := Stirling.log_stirlingSeq_formula m
    have hlog_div : (m : ℝ) * Real.log ((m : ℝ) / Real.exp 1) =
        (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) := by
      rw [Real.log_div hm_pos.ne' (Real.exp_ne_zero 1), Real.log_exp]; ring
    rw [hlog_div] at hform
    have hdiff : Real.log (Nat.factorial m : ℝ) - ((m : ℝ) * Real.log (m : ℝ) - (m : ℝ)) =
        Real.log (Stirling.stirlingSeq m) + (1 / 2 : ℝ) * Real.log (2 * (m : ℝ)) := by linarith
    rw [hdiff]
    have hsqrt_pi : 1 ≤ Real.sqrt Real.pi := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
    have hst_lo : 1 ≤ Stirling.stirlingSeq m :=
      hsqrt_pi.trans (Stirling.sqrt_pi_le_stirlingSeq hm)
    have hst_hi : Stirling.stirlingSeq m ≤ Real.exp 1 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      have hant : Stirling.stirlingSeq (k + 1) ≤ Stirling.stirlingSeq 1 :=
        Stirling.stirlingSeq'_antitone (Nat.zero_le k)
      rw [Stirling.stirlingSeq_one] at hant
      have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      exact hant.trans (div_le_self (Real.exp_pos 1).le hsq2)
    have hst_pos : 0 < Stirling.stirlingSeq m := by linarith
    have hlog_lo : 0 ≤ Real.log (Stirling.stirlingSeq m) := Real.log_nonneg hst_lo
    have hlog_hi : Real.log (Stirling.stirlingSeq m) ≤ 1 := by
      rw [← Real.log_exp 1]; exact Real.log_le_log hst_pos hst_hi
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    have h2m_lo : 0 ≤ Real.log (2 * (m : ℝ)) := Real.log_nonneg (by linarith)
    have h2m_hi : Real.log (2 * (m : ℝ)) ≤ Real.log (2 * ((m : ℝ) + 1)) :=
      Real.log_le_log (by linarith) (by linarith)
    exact ⟨by linarith, by linarith⟩

/-- Stirling logarithmic error decay: $\frac{\log(2(2l+1)) + 2}{2l} \to 0$ as $l \to \infty$. -/
theorem tendsto_log_two_mul_add_one_div :
    Tendsto (fun l : ℕ ↦ (Real.log (2 * (2 * (l : ℝ) + 1)) + 2) / (2 * (l : ℝ)))
      atTop (nhds 0) := by
  have hlog_div : Tendsto (fun l : ℕ ↦ Real.log (2 * (2 * (l : ℝ) + 1)) / (2 * (l : ℝ)))
      atTop (nhds 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have hline : Tendsto (fun l : ℕ ↦ (l : ℝ) * 4 + 2) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num : (0 : ℝ) < 4)).atTop_add
        tendsto_const_nhds
    have h2 : Tendsto (fun l : ℕ ↦ ((l : ℝ) * 4 + 2) / (2 * (l : ℝ))) atTop (nhds 2) := by
      have hsub : Tendsto (fun l : ℕ ↦ (2 : ℝ) + (1 : ℝ) / (l : ℝ)) atTop (nhds (2 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 1)
      rw [add_zero] at hsub
      refine hsub.congr' (eventually_atTop.mpr ⟨1, fun l hl ↦ ?_⟩)
      have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hl0]; ring
    have hprod := (h0.comp hline).mul h2
    rw [zero_mul] at hprod
    refine hprod.congr' (eventually_atTop.mpr ⟨1, fun l hl ↦ ?_⟩)
    have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpos : (l : ℝ) * 4 + 2 ≠ 0 := by positivity
    dsimp only [Function.comp_apply]
    rw [show 2 * (2 * (l : ℝ) + 1) = (l : ℝ) * 4 + 2 by ring]
    field_simp [hl0, hpos]
  have h2_div : Tendsto (fun l : ℕ ↦ (2 : ℝ) / (2 * (l : ℝ))) atTop (nhds 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).congr'
      (eventually_atTop.mpr ⟨1, fun l hl ↦ by
        have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hl0]⟩)
  simpa [add_div] using hlog_div.add h2_div

/-- Stirling thermodynamic volume-law limit for the central binomial entropy:
$\lim_{l \to \infty} \frac{\log \binom{2l}{l}}{2l} = \log 2$ (Section V.A, line 489). -/
theorem tendsto_log_centralBinom_div_two_mul :
    Tendsto (fun l : ℕ ↦ Real.log ((2 * l).choose l : ℝ) / (2 * (l : ℝ)))
      atTop (nhds (Real.log 2)) := by
  have hbound : Tendsto (fun l : ℕ ↦
      Real.log (2 * ((2 * (l : ℝ)) + 1)) / (2 * (l : ℝ)) + 2 / (2 * (l : ℝ)))
      atTop (nhds 0) := by
    simpa [add_div] using tendsto_log_two_mul_add_one_div
  have hmain : Tendsto (fun l : ℕ ↦
      Real.log ((2 * l).choose l : ℝ) / (2 * (l : ℝ)) - Real.log 2) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hbound.neg) hbound ?_ ?_
    · refine eventually_atTop.mpr ⟨1, fun l hl ↦ ?_⟩
      have hlpos : (0 : ℝ) < 2 * (l : ℝ) := by positivity
      have hfac := Nat.choose_mul_factorial_mul_factorial (show l ≤ 2 * l by omega)
      rw [show 2 * l - l = l by omega] at hfac
      have hlog_eq : Real.log ((2 * l).choose l : ℝ) =
          Real.log (Nat.factorial (2 * l) : ℝ) - 2 * Real.log (Nat.factorial l : ℝ) := by
        have hfac' : (2 * l).choose l * (l.factorial * l.factorial) = (2 * l).factorial := by
          linarith [hfac]
        have hfacR : ((2 * l).choose l : ℝ) * ((Nat.factorial l : ℝ) * (Nat.factorial l : ℝ)) =
            (Nat.factorial (2 * l) : ℝ) := by exact_mod_cast hfac'
        rw [← hfacR, Real.log_mul (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
          (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l))
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l))),
          Real.log_mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l))
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l))]
        ring
      have h2l_bd := log_factorial_sub_stirling_bounds (2 * l)
      have hl_bd := log_factorial_sub_stirling_bounds l
      have hst : ((2 * l : ℕ) : ℝ) * Real.log ((2 * l : ℕ) : ℝ) - (2 * l : ℕ) -
          2 * ((l : ℝ) * Real.log (l : ℝ) - (l : ℝ)) = 2 * (l : ℝ) * Real.log 2 := by
        push_cast
        rw [Real.log_mul two_ne_zero (Nat.cast_ne_zero.mpr (by omega))]
        ring
      have hmono : Real.log (2 * ((l : ℝ) + 1)) ≤ Real.log (2 * ((2 * (l : ℝ)) + 1)) :=
        Real.log_le_log (by positivity) (by linarith)
      have hdiff : -(Real.log (2 * ((2 * (l : ℝ)) + 1)) + 2) ≤
          Real.log ((2 * l).choose l : ℝ) - 2 * (l : ℝ) * Real.log 2 := by
        linarith [hlog_eq, h2l_bd.1, hl_bd.2, hst, hmono]
      have hdiv := div_le_div_of_nonneg_right hdiff hlpos.le
      rw [sub_div, mul_div_cancel_left₀ _ hlpos.ne', neg_div, add_div] at hdiv
      linarith
    · refine eventually_atTop.mpr ⟨1, fun l hl ↦ ?_⟩
      have hlpos : (0 : ℝ) < 2 * (l : ℝ) := by positivity
      have hch_le : ((2 * l).choose l : ℝ) ≤ (2 : ℝ) ^ (2 * l) := by
        have hsum : (2 * l).choose l ≤ ∑ k ∈ Finset.range (2 * l + 1), (2 * l).choose k :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        rw [Nat.sum_range_choose] at hsum
        exact_mod_cast hsum
      have hlog_le : Real.log ((2 * l).choose l : ℝ) ≤ (2 * (l : ℝ)) * Real.log 2 := by
        calc Real.log ((2 * l).choose l : ℝ)
            ≤ Real.log ((2 : ℝ) ^ (2 * l)) :=
              Real.log_le_log (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) hch_le
          _ = (2 * (l : ℝ)) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
      have hdiv := div_le_div_of_nonneg_right hlog_le hlpos.le
      rw [mul_div_cancel_left₀ _ hlpos.ne'] at hdiv
      have hnonneg : 0 ≤ Real.log (2 * ((2 * (l : ℝ)) + 1)) / (2 * (l : ℝ)) +
          2 / (2 * (l : ℝ)) := by
        have h1 : 0 ≤ Real.log (2 * ((2 * (l : ℝ)) + 1)) := Real.log_nonneg (by linarith)
        positivity
      linarith
  simpa using hmain.add_const (Real.log 2)

/-- Thermodynamic volume-law entanglement entropy scaling for the Slater ground state on chains
$L = 2l$ with $N \ge 2l$: $\lim_{l \to \infty} S_A(|\mathrm{GS}\rangle) / (2l) = \log 2$. -/
theorem tendsto_slaterEntropy_div_two_mul (N : ℕ → ℕ) (c : ∀ l, Fin (2 * l) ↪ Fin (N l)) :
    Tendsto (fun l : ℕ ↦
      (bipartiteReducedDensity l (N l) (normSlaterGroundState l (N l) (c l))).vonNeumannEntropy /
        (2 * (l : ℝ)))
      atTop (nhds (Real.log 2)) := by
  simpa only [vonNeumannEntropy_slaterGroundState] using tendsto_log_centralBinom_div_two_mul

end Papers.arxiv_2205_03425

end
