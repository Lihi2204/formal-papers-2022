module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric R. Anschuetz, Andreas Bauer, Bobak T.
   Kiani, Seth Lloyd, "Efficient classical algorithms for simulating symmetric quantum systems",
   arXiv:2211.16998, https://arxiv.org/abs/2211.16998, DOI:
   https://doi.org/10.22331/q-2023-11-28-1189. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2211_16998.Defs
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Symmetry Algorithms (Section 3: Theorems 1 and 2)

This module proves the general symmetric Hamiltonian simulation results of Section 3 of
`arXiv:2211.16998`:

* **Theorem 1 (`thm:general_gse`)**: Finding the ground state energy of a Hamiltonian
  `H = ∑ i, h_i A_i` in a unital *-subalgebra `X` of dimension `N` via the left regular
  representation matrix `ĥ` (`regularMatrix`), proving exact spectrum equality
  `spectrum ℂ ĥ = spectrum ℂ H`, `groundStateEnergy H = groundStateEnergy ĥ`, Hermiticity of `ĥ`
  in any Hilbert–Schmidt-orthonormal basis, and the `O(N^ω)` eigendecomposition cost bound.
* **Block-diagonalization of finite-dimensional *-subalgebras (`exists_blockDiagBasis`)**:
  Unconditional existence of an orthonormal block-diagonal basis `BlockDiagBasis X` for every
  finite-dimensional unital *-subalgebra `X ⊆ Matrix V V ℂ`, and the commutant dimension identity
  `dim(X) = ∑_λ mult_R(λ)^2` (Eq. (213)).
* **Theorem 2 (`thm:general_gs`)**: Finding the ground state energy and a ground state of `H` in a
  block-diagonal basis `|λ, q_λ, p_λ⟩` via the reduced blocks `ĥ^λ`, proving
  `GSE(H) = min_λ GSE(ĥ^λ)`, constructing ground state eigenvectors `|λ_min, ψ*, p⟩` for every
  multiplicity index `p`, and bounding the total eigendecomposition cost by `O(n_λ n_q^ω)`.
-/

public section

namespace Papers.arxiv_2211_16998

open scoped Matrix ComplexOrder BigOperators InnerProductSpace
open Matrix

private theorem toEuclideanLin_mul_apply {V : Type*} [Fintype V] [DecidableEq V]
    (A B : Matrix V V ℂ) (v : EuclideanSpace ℂ V) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i
  change ((A * B) *ᵥ v.ofLp) i = (A *ᵥ (B *ᵥ v.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private theorem toEuclideanLin_one_apply {V : Type*} [Fintype V] [DecidableEq V]
    (v : EuclideanSpace ℂ V) :
    (1 : Matrix V V ℂ).toEuclideanLin v = v := by
  ext i
  change ((1 : Matrix V V ℂ) *ᵥ v.ofLp) i = v.ofLp i
  rw [Matrix.one_mulVec]

section SpectrumInvariance

/-- In any finite-dimensional unital algebra `A` over a field `k`, an injective unital algebra
homomorphism `φ : A →ₐ[k] B` preserves invertibility (`IsUnit (φ a) ↔ IsUnit a`). -/
theorem isUnit_map_iff_of_injective {k A B : Type*} [Field k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [FiniteDimensional k A]
    (φ : A →ₐ[k] B) (hφ : Function.Injective φ) (a : A) :
    IsUnit (φ a) ↔ IsUnit a := by
  constructor
  · intro hunit
    have hL_inj : Function.Injective (Algebra.lmul k A a) := by
      intro x y hxy
      have hxy' : a * x = a * y := hxy
      have hmap : φ a * φ x = φ a * φ y := by
        simpa [map_mul] using congrArg φ hxy'
      obtain ⟨u, hu⟩ := hunit
      rw [← hu] at hmap
      have hcancel := congrArg (u.inv * ·) hmap
      simp only [← mul_assoc, Units.inv_val, one_mul] at hcancel
      exact hφ hcancel
    have hL_surj : Function.Surjective (Algebra.lmul k A a) :=
      LinearMap.injective_iff_surjective.mp hL_inj
    obtain ⟨b, hab⟩ := hL_surj 1
    have hab' : a * b = 1 := hab
    have hba : b * a = 1 := by
      have h0 : a * (b * a) = a * 1 := by
        rw [← mul_assoc, hab', one_mul, mul_one]
      exact hL_inj h0
    exact ⟨⟨a, b, hab', hba⟩, rfl⟩
  · exact fun h => h.map φ

/-- For a finite-dimensional unital `k`-algebra `A`, any injective unital algebra homomorphism
`φ : A →ₐ[k] B` preserves the `k`-spectrum: `spectrum k (φ a) = spectrum k a`. -/
theorem spectrum_map_eq_of_injective {k A B : Type*} [Field k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [FiniteDimensional k A]
    (φ : A →ₐ[k] B) (hφ : Function.Injective φ) (a : A) :
    spectrum k (φ a) = spectrum k a := by
  ext r
  simp only [spectrum.mem_iff, not_iff_not]
  have hmap : algebraMap k B r - φ a = φ (algebraMap k A r - a) := by
    rw [map_sub, AlgHom.commutes]
  rw [hmap]
  exact isUnit_map_iff_of_injective φ hφ (algebraMap k A r - a)

end SpectrumInvariance

section Theorem1GeneralGSE

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The left regular representation `X →ₐ[ℂ] Matrix ι ι ℂ` with respect to a basis `b` of `X`. -/
noncomputable def leftRegularAlgHom {X : Type*} [Ring X] [Algebra ℂ X]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ X) :
    X →ₐ[ℂ] Matrix ι ι ℂ :=
  (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lmul ℂ X)

/-- The left regular representation of any unital algebra is faithful (injective). -/
theorem leftRegularAlgHom_injective {X : Type*} [Ring X] [Algebra ℂ X]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ X) :
    Function.Injective (leftRegularAlgHom b) := by
  intro x y hxy
  have hlmul : Algebra.lmul ℂ X x = Algebra.lmul ℂ X y :=
    (LinearMap.toMatrixAlgEquiv b).injective hxy
  have h1 : x * 1 = y * 1 := LinearMap.congr_fun hlmul 1
  simpa only [mul_one] using h1

/-- Evaluating `leftRegularAlgHom b` on `∑ i, h_i b_i` gives `regularMatrix b h` (Eq. (125)). -/
theorem leftRegularAlgHom_sum_eq_regularMatrix {X : Type*} [Ring X] [Algebra ℂ X]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ X) (h : ι → ℂ) :
    leftRegularAlgHom b (∑ i : ι, h i • b i) = regularMatrix b h := by
  ext k j
  rw [regularMatrix_apply, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Matrix.smul_apply, smul_eq_mul, structureConstants_eq]
  change h i * LinearMap.toMatrix b b (Algebra.lmul ℂ X (b i)) k j =
    h i * b.repr (b i * b j) k
  rw [LinearMap.toMatrix_apply]
  rfl

/-- Theorem 1 (complex spectrum invariance): For a finite-dimensional unital *-subalgebra
`X ⊆ Matrix V V ℂ` with basis `b : Module.Basis ι ℂ X`, the regular matrix `ĥ = regularMatrix b h`
has the exact same complex spectrum as `H = ∑ i, h_i A_i`. -/
theorem spectrum_complex_regularMatrix_eq (X : StarSubalgebra ℂ (Matrix V V ℂ))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ X) (h : ι → ℂ) :
    spectrum ℂ (regularMatrix b h) = spectrum ℂ (∑ i : ι, h i • (b i : Matrix V V ℂ)) := by
  have : FiniteDimensional ℂ X := Module.Finite.of_basis b
  let hX : X := ∑ i : ι, h i • b i
  have hval : (hX : Matrix V V ℂ) = ∑ i : ι, h i • (b i : Matrix V V ℂ) := by
    simp [hX]
  rw [← hval, ← leftRegularAlgHom_sum_eq_regularMatrix b h]
  have hreg := spectrum_map_eq_of_injective (leftRegularAlgHom b)
    (leftRegularAlgHom_injective b) hX
  have hsub := spectrum_map_eq_of_injective X.toSubalgebra.val Subtype.val_injective hX
  exact hreg.trans hsub.symm

/-- Theorem 1 (real spectrum invariance): `spectrum ℝ ĥ = spectrum ℝ H`. -/
theorem spectrum_real_regularMatrix_eq (X : StarSubalgebra ℂ (Matrix V V ℂ))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ X) (h : ι → ℂ) :
    spectrum ℝ (regularMatrix b h) = spectrum ℝ (∑ i : ι, h i • (b i : Matrix V V ℂ)) := by
  have : FiniteDimensional ℂ X := Module.Finite.of_basis b
  have : FiniteDimensional ℝ X := Module.Finite.trans ℂ X
  let hX : X := ∑ i : ι, h i • b i
  have hval : (hX : Matrix V V ℂ) = ∑ i : ι, h i • (b i : Matrix V V ℂ) := by
    simp [hX]
  rw [← hval, ← leftRegularAlgHom_sum_eq_regularMatrix b h]
  have hreg := spectrum_map_eq_of_injective ((leftRegularAlgHom b).restrictScalars ℝ)
    (leftRegularAlgHom_injective b) hX
  have hsub := spectrum_map_eq_of_injective (X.toSubalgebra.val.restrictScalars ℝ)
    Subtype.val_injective hX
  exact hreg.trans hsub.symm

/-- Theorem 1, Eq. (129): `GSE(H) = GSE(ĥ)` for any Hamiltonian `H = ∑ i, h_i A_i` in a unital
*-subalgebra `X` with basis `b`. -/
theorem groundStateEnergy_eq_regularMatrix (X : StarSubalgebra ℂ (Matrix V V ℂ))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ X) (h : ι → ℂ) :
    groundStateEnergy (∑ i : ι, h i • (b i : Matrix V V ℂ)) =
      groundStateEnergy (regularMatrix b h) :=
  groundStateEnergy_eq_of_spectrum_eq (spectrum_real_regularMatrix_eq X b h).symm

/-- If the basis `b` of `X` is orthonormal with respect to the Hilbert–Schmidt inner product
`⟨A, B⟩ = Tr(Aᴴ B)`, then the regular representation matrix `regularMatrix b h` of a Hermitian
Hamiltonian `H = ∑ i, h_i b_i` is itself Hermitian. -/
theorem regularMatrix_isHermitian_of_hsOrthonormal (X : StarSubalgebra ℂ (Matrix V V ℂ))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ X)
    (horth : ∀ i j : ι, ((b i : Matrix V V ℂ)ᴴ * (b j : Matrix V V ℂ)).trace =
      if i = j then 1 else 0)
    (h : ι → ℂ) (hH : (∑ i : ι, h i • (b i : Matrix V V ℂ)).IsHermitian) :
    (regularMatrix b h).IsHermitian := by
  let H : Matrix V V ℂ := ∑ i : ι, h i • (b i : Matrix V V ℂ)
  have hentry : ∀ k j : ι, regularMatrix b h k j =
      ((b k : Matrix V V ℂ)ᴴ * (H * (b j : Matrix V V ℂ))).trace := by
    intro k j
    have hmul : H * (b j : Matrix V V ℂ) =
        ∑ m : ι, regularMatrix b h m j • (b m : Matrix V V ℂ) := by
      have hX : (∑ i : ι, h i • b i) * b j =
          ∑ m : ι, regularMatrix b h m j • b m := by
        rw [Finset.sum_mul]
        simp_rw [smul_mul_assoc, basis_mul_eq_sum_structureConstants, Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [regularMatrix_apply, Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul]
      simpa [H] using congrArg Subtype.val hX
    rw [hmul, Finset.mul_sum, Matrix.trace_sum]
    simp_rw [Matrix.mul_smul, Matrix.trace_smul, horth, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hm
      simp [Ne.symm hm]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  ext k j
  rw [Matrix.conjTranspose_apply, hentry j k, hentry k j]
  have htr : star (((b j : Matrix V V ℂ)ᴴ * (H * (b k : Matrix V V ℂ))).trace) =
      (((b j : Matrix V V ℂ)ᴴ * (H * (b k : Matrix V V ℂ)))ᴴ).trace := by
    rw [Matrix.trace_conjTranspose]
  rw [htr, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hH.eq, Matrix.mul_assoc]

/-- **Theorem 1 (`thm:general_gse`, `main.tex:119-133`)**: For a unital *-subalgebra
`X ⊆ Matrix V V ℂ` of dimension `N = Module.finrank ℂ X` with known basis `b : Module.Basis ι ℂ X`
and structure constants `structureConstants b`, the ground state energy of any Hamiltonian
`H = ∑ i, h_i b_i` equals `groundStateEnergy (regularMatrix b h)`. Under an eigendecomposition
cost model `T_eig d ≤ C * d ^ ω`, computing the ground state energy of the `N × N` matrix
`regularMatrix b h` takes time at most `C * N ^ ω`. -/
theorem theorem1_general_gse (X : StarSubalgebra ℂ (Matrix V V ℂ))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ X) (h : ι → ℂ)
    (T_eig : ℕ → ℝ) (C ω : ℝ) (hcost : ∀ d : ℕ, T_eig d ≤ C * (d : ℝ) ^ ω) :
    groundStateEnergy (∑ i : ι, h i • (b i : Matrix V V ℂ)) =
        groundStateEnergy (regularMatrix b h) ∧
      Fintype.card ι = Module.finrank ℂ X ∧
      T_eig (Fintype.card ι) ≤ C * (Module.finrank ℂ X : ℝ) ^ ω := by
  have hdim : Fintype.card ι = Module.finrank ℂ X := (Module.finrank_eq_card_basis b).symm
  refine ⟨groundStateEnergy_eq_regularMatrix X b h, hdim, ?_⟩
  rw [← hdim]
  exact hcost (Fintype.card ι)

end Theorem1GeneralGSE

section Theorem2GeneralGS

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- When `V` is nonempty, any block-diagonal basis of `X ⊆ Matrix V V ℂ` has at least one sector. -/
theorem BlockDiagBasis.nonemptyIrrep [Nonempty V] {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) : Nonempty B.Irrep := by
  by_contra hempty
  have : IsEmpty B.Irrep := not_nonempty_iff.mp hempty
  have : IsEmpty (Σ l : B.Irrep, B.Internal l × B.Mult l) :=
    ⟨fun x => IsEmpty.false x.1⟩
  have hcard : Fintype.card (Σ l : B.Irrep, B.Internal l × B.Mult l) = Fintype.card V := by
    have h1 := Module.finrank_eq_card_basis B.basis.toBasis
    have h2 := finrank_euclideanSpace (𝕜 := ℂ) (ι := V)
    omega
  have h0 : Fintype.card V = 0 := by
    simpa [Fintype.card_eq_zero] using hcard.symm
  exact Fintype.card_ne_zero h0

/-- The reduced block map `B.block · l` is additive. -/
theorem BlockDiagBasis.block_add {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) (A₁ A₂ : X) (l : B.Irrep) :
    B.block (A₁ + A₂) l = B.block A₁ l + B.block A₂ l := by
  obtain ⟨p₀⟩ := B.nonemptyMult l
  ext q q'
  rw [Matrix.add_apply, B.block_eq_inner (A₁ + A₂) l q q' p₀,
    B.block_eq_inner A₁ l q q' p₀, B.block_eq_inner A₂ l q q' p₀]
  simp [inner_add_right]

/-- The reduced block map `B.block · l` is `ℂ`-homogeneous. -/
theorem BlockDiagBasis.block_smul {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) (c : ℂ) (A : X) (l : B.Irrep) :
    B.block (c • A) l = c • B.block A l := by
  obtain ⟨p₀⟩ := B.nonemptyMult l
  ext q q'
  rw [Matrix.smul_apply, B.block_eq_inner (c • A) l q q' p₀, B.block_eq_inner A l q q' p₀]
  simp [inner_smul_right]

/-- The reduced block map `B.block · l` preserves finite sums. -/
theorem BlockDiagBasis.block_sum {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) {ι : Type*} (s : Finset ι) (f : ι → X) (l : B.Irrep) :
    B.block (∑ i ∈ s, f i) l = ∑ i ∈ s, B.block (f i) l := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨p₀⟩ := B.nonemptyMult l
    ext q q'
    rw [Finset.sum_empty, Finset.sum_empty, B.block_eq_inner 0 l q q' p₀]
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, B.block_add, ih]

/-- Equation (145) equals the reduced block of `H = ∑ i, h_i A_i`. -/
theorem BlockDiagBasis.blockSum_eq_block {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) {ι : Type*} [Fintype ι] (A : ι → X) (h : ι → ℂ) (l : B.Irrep) :
    B.blockSum A h l = B.block (∑ i : ι, h i • A i) l := by
  rw [B.blockSum_eq_sum, B.block_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [B.block_smul]

/-- The action of `A ∈ X` on a single basis vector `|l, q', p'⟩` stays in sector `(l, p')`. -/
theorem BlockDiagBasis.toEuclideanLin_basis {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) (A : X) (l : B.Irrep) (q' : B.Internal l) (p' : B.Mult l) :
    (A : Matrix V V ℂ).toEuclideanLin (B.basis ⟨l, q', p'⟩) =
      ∑ q : B.Internal l, B.block A l q q' • B.basis ⟨l, q, p'⟩ := by
  rw [← B.basis.sum_repr' ((A : Matrix V V ℂ).toEuclideanLin (B.basis ⟨l, q', p'⟩))]
  rw [Fintype.sum_sigma, Finset.sum_eq_single l]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single p']
    · rw [B.matrix_elem]
      simp
    · intro p _ hp
      rw [B.matrix_elem]
      simp [hp]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro l' _ hl'
    refine Finset.sum_eq_zero fun qp _ => ?_
    rw [B.matrix_elem]
    simp [hl']
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- The reduced block map `B.block · l` is multiplicative. -/
theorem BlockDiagBasis.block_mul {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) (A₁ A₂ : X) (l : B.Irrep) :
    B.block (A₁ * A₂) l = B.block A₁ l * B.block A₂ l := by
  obtain ⟨p₀⟩ := B.nonemptyMult l
  ext q q'
  rw [B.block_eq_inner (A₁ * A₂) l q q' p₀, Matrix.mul_apply]
  change ⟪B.basis ⟨l, q, p₀⟩,
    ((A₁ : Matrix V V ℂ) * (A₂ : Matrix V V ℂ)).toEuclideanLin (B.basis ⟨l, q', p₀⟩)⟫_ℂ = _
  rw [toEuclideanLin_mul_apply, B.toEuclideanLin_basis A₂ l q' p₀, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun q'' _ => ?_
  rw [map_smul, inner_smul_right, ← B.block_eq_inner A₁ l q q'' p₀, mul_comm]

/-- The reduced block of the identity `1 ∈ X` is the identity matrix. -/
theorem BlockDiagBasis.block_one {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) (l : B.Irrep) :
    B.block 1 l = 1 := by
  obtain ⟨p₀⟩ := B.nonemptyMult l
  ext q q'
  rw [B.block_eq_inner 1 l q q' p₀, Matrix.one_apply]
  change ⟪B.basis ⟨l, q, p₀⟩, (1 : Matrix V V ℂ).toEuclideanLin (B.basis ⟨l, q', p₀⟩)⟫_ℂ = _
  rw [toEuclideanLin_one_apply]
  by_cases hq : q = q'
  · subst hq
    simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, B.basis.orthonormal.1 ⟨l, q, p₀⟩]
    simp
  · simp only [hq, ↓reduceIte]
    exact B.basis.orthonormal.2 fun h => hq (by cases h; rfl)

/-- The reduced block map commutes with conjugate transpose. -/
theorem BlockDiagBasis.block_conjTranspose {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) (A : X) (l : B.Irrep) :
    B.block (star A) l = (B.block A l)ᴴ := by
  obtain ⟨p₀⟩ := B.nonemptyMult l
  ext q q'
  rw [Matrix.conjTranspose_apply, B.block_eq_inner (star A) l q q' p₀,
    B.block_eq_inner A l q' q p₀]
  have hstar : ((star A : X) : Matrix V V ℂ) = (A : Matrix V V ℂ)ᴴ := by
    simp [Matrix.star_eq_conjTranspose]
  rw [hstar, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    ← inner_conj_symm]
  rfl

/-- Hermiticity of `A ∈ X` implies Hermiticity of every reduced block `B.block A l`. -/
theorem BlockDiagBasis.block_isHermitian {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) {A : X} (hA : (A : Matrix V V ℂ).IsHermitian) (l : B.Irrep) :
    (B.block A l).IsHermitian := by
  rw [Matrix.IsHermitian, ← B.block_conjTranspose]
  have hstar : star A = A := by
    ext i j
    simpa [Matrix.star_eq_conjTranspose] using congrFun (congrFun hA.eq i) j
  rw [hstar]

/-- Unitarity of `U ∈ X` implies unitarity of every reduced block `B.block U l`. -/
theorem BlockDiagBasis.block_mem_unitaryGroup {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) {U : X} (hU : (U : Matrix V V ℂ) ∈ Matrix.unitaryGroup V ℂ)
    (l : B.Irrep) :
    B.block U l ∈ Matrix.unitaryGroup (B.Internal l) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← B.block_conjTranspose,
    ← B.block_mul]
  have h1 : U * star U = 1 := by
    ext i j
    have hmem := Matrix.mem_unitaryGroup_iff.mp hU
    simpa [Matrix.star_eq_conjTranspose] using congrFun (congrFun hmem i) j
  rw [h1, B.block_one]

/-- The action of `A ∈ X` on an embedded state `|l, ψ, p⟩` is `|l, (B.block A l) ψ, p⟩`. -/
theorem BlockDiagBasis.toEuclideanLin_embedState {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) (A : X) (l : B.Irrep) (p : B.Mult l)
    (ψ : EuclideanSpace ℂ (B.Internal l)) :
    (A : Matrix V V ℂ).toEuclideanLin (B.embedState l p ψ) =
      B.embedState l p ((B.block A l).toEuclideanLin ψ) := by
  rw [B.embedState_eq_sum, B.embedState_eq_sum, map_sum]
  simp_rw [map_smul, B.toEuclideanLin_basis A l _ p, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hcoord : ((B.block A l).toEuclideanLin ψ).ofLp q =
      ∑ q' : B.Internal l, B.block A l q q' * ψ.ofLp q' := by
    rfl
  rw [hcoord, Finset.sum_smul]
  refine Finset.sum_congr rfl fun q' _ => ?_
  rw [smul_smul, mul_comm]

/-- Inner product of two embedded states in the same sector `(l, p)` equals the inner product in
`EuclideanSpace ℂ (B.Internal l)`. -/
theorem BlockDiagBasis.inner_embedState_embedState {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) (l : B.Irrep) (p : B.Mult l)
    (φ ψ : EuclideanSpace ℂ (B.Internal l)) :
    ⟪B.embedState l p φ, B.embedState l p ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  have hinner : ∀ q₁ q₂ : B.Internal l,
      ⟪B.basis ⟨l, q₁, p⟩, B.basis ⟨l, q₂, p⟩⟫_ℂ = if q₁ = q₂ then 1 else 0 := by
    intro q₁ q₂
    by_cases hq : q₁ = q₂
    · subst hq
      simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, B.basis.orthonormal.1 ⟨l, q₁, p⟩]
      simp
    · simp only [hq, ↓reduceIte]
      exact B.basis.orthonormal.2 fun h => hq (by cases h; rfl)
  rw [B.embedState_eq_sum, B.embedState_eq_sum, sum_inner,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun q₁ _ => ?_
  rw [inner_sum]
  simp_rw [inner_smul_left, inner_smul_right, hinner]
  rw [Finset.sum_eq_single q₁]
  · simp [mul_comm]
  · intro q₂ _ hq
    simp [Ne.symm hq]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Energy expectation of `A ∈ X` in an embedded state `|l, ψ, p⟩` equals the block expectation
`⟨ψ, (B.block A l) ψ⟩`. -/
theorem BlockDiagBasis.inner_embedState {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) (A : X) (l : B.Irrep) (p : B.Mult l)
    (ψ : EuclideanSpace ℂ (B.Internal l)) :
    ⟪B.embedState l p ψ, (A : Matrix V V ℂ).toEuclideanLin (B.embedState l p ψ)⟫_ℂ =
      ⟪ψ, (B.block A l).toEuclideanLin ψ⟫_ℂ := by
  rw [B.toEuclideanLin_embedState, B.inner_embedState_embedState]

private noncomputable def BlockDiagBasis.sectorVec {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) (ψ : EuclideanSpace ℂ V) (l : B.Irrep) (p : B.Mult l) :
    EuclideanSpace ℂ (B.Internal l) :=
  WithLp.toLp 2 fun q : B.Internal l => ⟪B.basis ⟨l, q, p⟩, ψ⟫_ℂ

private theorem BlockDiagBasis.sum_sq_norm_sectorVec {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) (ψ : EuclideanSpace ℂ V) :
    ∑ l : B.Irrep, ∑ p : B.Mult l, ‖B.sectorVec ψ l p‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [← B.basis.sum_sq_norm_inner_right ψ, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  rfl

private theorem BlockDiagBasis.inner_eq_sum_sectorVec {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) (A : X) (ψ : EuclideanSpace ℂ V) :
    ⟪ψ, (A : Matrix V V ℂ).toEuclideanLin ψ⟫_ℂ =
      ∑ l : B.Irrep, ∑ p : B.Mult l,
        ⟪B.sectorVec ψ l p, (B.block A l).toEuclideanLin (B.sectorVec ψ l p)⟫_ℂ := by
  have hrepr : ψ = ∑ l : B.Irrep, ∑ p : B.Mult l, B.embedState l p (B.sectorVec ψ l p) := by
    conv_lhs => rw [← B.basis.sum_repr' ψ]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [B.embedState_eq_sum]
    rfl
  conv_lhs => rw [hrepr]
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sum_inner]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [inner_sum]
  rw [Finset.sum_eq_single l]
  · rw [map_sum, inner_sum, Finset.sum_eq_single p]
    · exact B.inner_embedState A l p (B.sectorVec ψ l p)
    · intro p' _ hp'
      rw [B.toEuclideanLin_embedState, B.embedState_eq_sum, B.embedState_eq_sum, sum_inner]
      refine Finset.sum_eq_zero fun q₁ _ => ?_
      rw [inner_sum]
      refine Finset.sum_eq_zero fun q₂ _ => ?_
      rw [inner_smul_left, inner_smul_right]
      have horth : ⟪B.basis ⟨l, q₁, p⟩, B.basis ⟨l, q₂, p'⟩⟫_ℂ = 0 :=
        B.basis.orthonormal.2 fun h => hp' (by cases h; rfl)
      simp [horth]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro l' _ hl'
    rw [map_sum, inner_sum]
    refine Finset.sum_eq_zero fun p' _ => ?_
    rw [B.toEuclideanLin_embedState, B.embedState_eq_sum, B.embedState_eq_sum, sum_inner]
    refine Finset.sum_eq_zero fun q₁ _ => ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun q₂ _ => ?_
    rw [inner_smul_left, inner_smul_right]
    have horth : ⟪B.basis ⟨l, q₁, p⟩, B.basis ⟨l', q₂, p'⟩⟫_ℂ = 0 :=
      B.basis.orthonormal.2 fun h => hl' (by cases h; rfl)
    simp [horth]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Theorem 2, Eq. (149): For any Hermitian operator `H ∈ X`, its ground state energy equals the
minimum ground state energy over all irreducible blocks `B.block H l`. -/
theorem BlockDiagBasis.groundStateEnergy_eq_inf_block [Nonempty V]
    {X : StarSubalgebra ℂ (Matrix V V ℂ)} (B : BlockDiagBasis X)
    {H : X} (hH : (H : Matrix V V ℂ).IsHermitian) :
    have : Nonempty B.Irrep := B.nonemptyIrrep
    groundStateEnergy (H : Matrix V V ℂ) =
      Finset.univ.inf' Finset.univ_nonempty
        (fun l : B.Irrep => groundStateEnergy (B.block H l)) := by
  have : Nonempty B.Irrep := B.nonemptyIrrep
  set m := Finset.univ.inf' Finset.univ_nonempty
    (fun l : B.Irrep => groundStateEnergy (B.block H l))
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro l _
    obtain ⟨p₀⟩ := B.nonemptyMult l
    obtain ⟨ψ, hψ_gs, _⟩ := exists_groundState_eigenvector (B.block_isHermitian hH l)
    obtain ⟨hψ_norm, hψ_exp⟩ := (isGroundState_iff _ _).mp hψ_gs
    have hnorm : ‖B.embedState l p₀ ψ‖ = 1 := by rw [B.norm_embedState, hψ_norm]
    have hle := groundStateEnergy_le_expect hH hnorm
    rw [B.inner_embedState, hψ_exp] at hle
    exact hle
  · obtain ⟨ψ, hψ_gs, _⟩ := exists_groundState_eigenvector hH
    obtain ⟨hψ_norm, hψ_exp⟩ := (isGroundState_iff _ _).mp hψ_gs
    rw [← hψ_exp, B.inner_eq_sum_sectorVec H ψ, Complex.re_sum]
    have hsum_norm : ∑ l : B.Irrep, ∑ p : B.Mult l, ‖B.sectorVec ψ l p‖ ^ 2 = 1 := by
      rw [B.sum_sq_norm_sectorVec, hψ_norm, one_pow]
    calc
      m = m * 1 := (mul_one m).symm
      _ = m * ∑ l : B.Irrep, ∑ p : B.Mult l, ‖B.sectorVec ψ l p‖ ^ 2 := by rw [hsum_norm]
      _ = ∑ l : B.Irrep, ∑ p : B.Mult l, m * ‖B.sectorVec ψ l p‖ ^ 2 := by
        simp_rw [Finset.mul_sum]
      _ ≤ ∑ l : B.Irrep, (∑ p : B.Mult l,
            ⟪B.sectorVec ψ l p, (B.block H l).toEuclideanLin (B.sectorVec ψ l p)⟫_ℂ).re := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [Complex.re_sum]
        refine Finset.sum_le_sum fun p _ => ?_
        set v := B.sectorVec ψ l p
        by_cases hv : ‖v‖ = 0
        · have hv0 : v = 0 := norm_eq_zero.mp hv
          simp [hv0]
        · have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
          set u : EuclideanSpace ℂ (B.Internal l) := ((‖v‖⁻¹ : ℝ) : ℂ) • v
          have hu_norm : ‖u‖ = 1 := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le),
              inv_mul_cancel₀ hv]
          have hblock_le : m ≤ groundStateEnergy (B.block H l) :=
            Finset.inf'_le (fun l : B.Irrep => groundStateEnergy (B.block H l)) (Finset.mem_univ l)
          have hexp_u := groundStateEnergy_le_expect (B.block_isHermitian hH l) hu_norm
          have hscale : (⟪u, (B.block H l).toEuclideanLin u⟫_ℂ).re =
              (‖v‖ ^ 2)⁻¹ * (⟪v, (B.block H l).toEuclideanLin v⟫_ℂ).re := by
            simp only [u, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
            have hmul : ((‖v‖⁻¹ : ℝ) : ℂ) * (((‖v‖⁻¹ : ℝ) : ℂ) *
                ⟪v, (B.block H l).toEuclideanLin v⟫_ℂ) =
                (((‖v‖ ^ 2)⁻¹ : ℝ) : ℂ) * ⟪v, (B.block H l).toEuclideanLin v⟫_ℂ := by
              rw [← mul_assoc]
              congr 1
              push_cast
              ring
            rw [hmul, Complex.re_ofReal_mul]
          rw [hscale] at hexp_u
          have hmul_le := mul_le_mul_of_nonneg_right (hblock_le.trans hexp_u) (sq_nonneg ‖v‖)
          have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 hv
          rwa [mul_comm ((‖v‖ ^ 2)⁻¹), mul_assoc, inv_mul_cancel₀ hv2, mul_one] at hmul_le

/-- Theorem 2, Eqs. (157)–(166): If `l_min` minimizes `groundStateEnergy (B.block H l)` and `ψ*`
is a ground state of `B.block H l_min`, then for every multiplicity index `p : B.Mult l_min`, the
embedded state `|l_min, ψ*, p⟩` is a ground state and ground-energy eigenvector of `H`. -/
theorem BlockDiagBasis.isGroundState_embedState_of_min [Nonempty V]
    {X : StarSubalgebra ℂ (Matrix V V ℂ)} (B : BlockDiagBasis X)
    {H : X} (hH : (H : Matrix V V ℂ).IsHermitian)
    (l_min : B.Irrep)
    (hl_min : ∀ l : B.Irrep, groundStateEnergy (B.block H l_min) ≤ groundStateEnergy (B.block H l))
    {ψ : EuclideanSpace ℂ (B.Internal l_min)} (hψ : IsGroundState (B.block H l_min) ψ)
    (p : B.Mult l_min) :
    IsGroundState (H : Matrix V V ℂ) (B.embedState l_min p ψ) ∧
      (H : Matrix V V ℂ).toEuclideanLin (B.embedState l_min p ψ) =
        (groundStateEnergy (H : Matrix V V ℂ) : ℂ) • B.embedState l_min p ψ := by
  have : Nonempty B.Irrep := B.nonemptyIrrep
  obtain ⟨hψ_norm, hψ_exp⟩ := (isGroundState_iff _ _).mp hψ
  have hgse : groundStateEnergy (H : Matrix V V ℂ) = groundStateEnergy (B.block H l_min) := by
    rw [B.groundStateEnergy_eq_inf_block hH]
    apply le_antisymm
    · exact Finset.inf'_le (fun l : B.Irrep => groundStateEnergy (B.block H l))
        (Finset.mem_univ l_min)
    · rw [Finset.le_inf'_iff]
      intro l _
      exact hl_min l
  have hgs : IsGroundState (H : Matrix V V ℂ) (B.embedState l_min p ψ) := by
    rw [isGroundState_iff]
    refine ⟨by rw [B.norm_embedState, hψ_norm], ?_⟩
    rw [B.inner_embedState, hψ_exp, hgse]
  exact ⟨hgs, hgs.toEuclideanLin_eq hH⟩

/-- **Theorem 2 (`thm:general_gs`, `main.tex:138-168`)**: Given a block-diagonal basis `B` of
`X ⊆ Matrix V V ℂ` and a Hermitian Hamiltonian `H = ∑ i, h_i A_i`, the ground state energy equals
`min_λ GSE(ĥ^λ)`, a minimizing sector `λ_min` and internal ground state `ψ*` exist such that
`|λ_min, ψ*, p⟩` is a ground state eigenvector of `H` for every `p : B.Mult λ_min`, and the total
cost of diagonalizing all `n_λ` blocks of size `d_λ ≤ n_q` is at most `C * n_λ * n_q ^ ω`. -/
theorem theorem2_general_gs [Nonempty V] {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) {ι : Type*} [Fintype ι] (A : ι → X) (h : ι → ℂ)
    (hH : (∑ i : ι, h i • (A i : Matrix V V ℂ)).IsHermitian)
    (T_eig : ℕ → ℝ) (C ω : ℝ) (hC : 0 ≤ C) (hω : 0 ≤ ω)
    (hcost : ∀ d : ℕ, T_eig d ≤ C * (d : ℝ) ^ ω) :
    let H : X := ∑ i : ι, h i • A i
    have : Nonempty B.Irrep := B.nonemptyIrrep
    groundStateEnergy (H : Matrix V V ℂ) =
        Finset.univ.inf' Finset.univ_nonempty
          (fun l : B.Irrep => groundStateEnergy (B.blockSum A h l)) ∧
      (∃ (l_min : B.Irrep) (ψ : EuclideanSpace ℂ (B.Internal l_min)),
        groundStateEnergy (B.blockSum A h l_min) = groundStateEnergy (H : Matrix V V ℂ) ∧
        IsGroundState (B.blockSum A h l_min) ψ ∧
        ∀ p : B.Mult l_min,
          IsGroundState (H : Matrix V V ℂ) (B.embedState l_min p ψ) ∧
          (H : Matrix V V ℂ).toEuclideanLin (B.embedState l_min p ψ) =
            (groundStateEnergy (H : Matrix V V ℂ) : ℂ) • B.embedState l_min p ψ) ∧
      (∑ l : B.Irrep, T_eig (Fintype.card (B.Internal l))) ≤
        C * (B.numIrreps : ℝ) * (B.maxIrrepDim : ℝ) ^ ω := by
  intro H
  have : Nonempty B.Irrep := B.nonemptyIrrep
  have hH' : (H : Matrix V V ℂ).IsHermitian := by simpa [H] using hH
  have hblockEq : ∀ l : B.Irrep, B.blockSum A h l = B.block H l := fun l =>
    B.blockSum_eq_block A h l
  have hgse : groundStateEnergy (H : Matrix V V ℂ) =
      Finset.univ.inf' Finset.univ_nonempty
        (fun l : B.Irrep => groundStateEnergy (B.blockSum A h l)) := by
    simp_rw [hblockEq]
    exact B.groundStateEnergy_eq_inf_block hH'
  obtain ⟨l_min, _, hl_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun l : B.Irrep => groundStateEnergy (B.block H l))
  have hl_le : ∀ l : B.Irrep,
      groundStateEnergy (B.block H l_min) ≤ groundStateEnergy (B.block H l) := by
    intro l
    rw [← hl_min]
    exact Finset.inf'_le (fun l : B.Irrep => groundStateEnergy (B.block H l)) (Finset.mem_univ l)
  obtain ⟨ψ, hψ_gs, _⟩ := exists_groundState_eigenvector (B.block_isHermitian hH' l_min)
  refine ⟨hgse, ⟨l_min, ψ, ?_, ?_, fun p =>
    B.isGroundState_embedState_of_min hH' l_min hl_le hψ_gs p⟩, ?_⟩
  · rw [hblockEq l_min, B.groundStateEnergy_eq_inf_block hH', hl_min]
  · rwa [hblockEq l_min]
  · calc
      ∑ l : B.Irrep, T_eig (Fintype.card (B.Internal l))
          ≤ ∑ l : B.Irrep, C * (Fintype.card (B.Internal l) : ℝ) ^ ω :=
            Finset.sum_le_sum fun l _ => hcost _
      _ ≤ ∑ _l : B.Irrep, C * (B.maxIrrepDim : ℝ) ^ ω := by
            refine Finset.sum_le_sum fun l _ => ?_
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _)
                (Nat.cast_le.mpr (B.card_internal_le_maxIrrepDim l)) hω) hC
      _ = C * (B.numIrreps : ℝ) * (B.maxIrrepDim : ℝ) ^ ω := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, B.numIrreps_eq]
            ring

end Theorem2GeneralGS

section BicommutantAndExistence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An orthogonal decomposition of `EuclideanSpace ℂ V` into isotypic components of a unitary
group representation `R : G →* Matrix.unitaryGroup V ℂ`, where each sector `l` decomposes as
`Q l ⊗ P l` with `R(g)` acting irreducibly on `P l` and trivially on `Q l`, and distinct sectors
carry pairwise non-isomorphic irreps of `G`. -/
structure GroupIrrepDecomp {G : Type*} [Group G] (R : G →* Matrix.unitaryGroup V ℂ) where
  /-- Index type for distinct irreps `λ` occurring in `R`. -/
  Irrep : Type
  /-- Finiteness of `Irrep`. -/
  [fintypeIrrep : Fintype Irrep]
  /-- Decidable equality on `Irrep`. -/
  [decEqIrrep : DecidableEq Irrep]
  /-- Multiplicity space index type `Q λ` (`|Q λ| = mult_R(λ)`). -/
  Mult : Irrep → Type
  /-- Finiteness of each `Mult l`. -/
  [fintypeMult : ∀ l, Fintype (Mult l)]
  /-- Decidable equality on each `Mult l`. -/
  [decEqMult : ∀ l, DecidableEq (Mult l)]
  /-- Nonemptiness of each `Mult l`. -/
  [nonemptyMult : ∀ l, Nonempty (Mult l)]
  /-- Irrep basis index type `P λ` (`|P λ| = dim_G(λ)`). -/
  IrrepDim : Irrep → Type
  /-- Finiteness of each `IrrepDim l`. -/
  [fintypeIrrepDim : ∀ l, Fintype (IrrepDim l)]
  /-- Decidable equality on each `IrrepDim l`. -/
  [decEqIrrepDim : ∀ l, DecidableEq (IrrepDim l)]
  /-- Nonemptiness of each `IrrepDim l`. -/
  [nonemptyIrrepDim : ∀ l, Nonempty (IrrepDim l)]
  /-- Orthonormal basis `|λ, q_λ, p_λ⟩` separating multiplicity and irrep registers. -/
  basis : OrthonormalBasis (Σ l : Irrep, Mult l × IrrepDim l) ℂ (EuclideanSpace ℂ V)
  /-- Action of `R(g)` on the irrep factor `P λ`. -/
  irrepAction : (l : Irrep) → G → Matrix (IrrepDim l) (IrrepDim l) ℂ
  /-- `R(g)` acts block-diagonally on `IrrepDim l` and trivially on `Mult l`. -/
  matrix_elem : ∀ (g : G) (l l' : Irrep) (q : Mult l) (p : IrrepDim l)
      (q' : Mult l') (p' : IrrepDim l'),
      ⟪basis ⟨l, q, p⟩, (R g : Matrix V V ℂ).toEuclideanLin (basis ⟨l', q', p'⟩)⟫_ℂ =
        if h : l = l' then
          if q = h ▸ q' then irrepAction l g p (h ▸ p') else 0
        else 0
  /-- Schur's lemma (same irrep): any endomorphism of `P l` commuting with `irrepAction l` is a
  scalar multiple of `1`. -/
  schur_intertwiner_eq : ∀ (l : Irrep) (T : Matrix (IrrepDim l) (IrrepDim l) ℂ),
      (∀ g : G, irrepAction l g * T = T * irrepAction l g) →
        ∃ c : ℂ, T = c • (1 : Matrix (IrrepDim l) (IrrepDim l) ℂ)
  /-- Schur's lemma (distinct irreps): any intertwiner between `P l'` and `P l` (`l ≠ l'`)
  is `0`. -/
  schur_intertwiner_ne : ∀ {l l' : Irrep}, l ≠ l' →
      ∀ (T : Matrix (IrrepDim l) (IrrepDim l') ℂ),
        (∀ g : G, irrepAction l g * T = T * irrepAction l' g) → T = 0

instance GroupIrrepDecomp.instFintypeIrrep {G : Type*} [Group G]
    {R : G →* Matrix.unitaryGroup V ℂ} (D : GroupIrrepDecomp R) : Fintype D.Irrep :=
  D.fintypeIrrep

instance GroupIrrepDecomp.instDecidableEqIrrep {G : Type*} [Group G]
    {R : G →* Matrix.unitaryGroup V ℂ} (D : GroupIrrepDecomp R) : DecidableEq D.Irrep :=
  D.decEqIrrep

instance GroupIrrepDecomp.instFintypeMult {G : Type*} [Group G]
    {R : G →* Matrix.unitaryGroup V ℂ} (D : GroupIrrepDecomp R) (l : D.Irrep) :
    Fintype (D.Mult l) :=
  D.fintypeMult l

instance GroupIrrepDecomp.instDecidableEqMult {G : Type*} [Group G]
    {R : G →* Matrix.unitaryGroup V ℂ} (D : GroupIrrepDecomp R) (l : D.Irrep) :
    DecidableEq (D.Mult l) :=
  D.decEqMult l

instance GroupIrrepDecomp.instNonemptyMult {G : Type*} [Group G]
    {R : G →* Matrix.unitaryGroup V ℂ} (D : GroupIrrepDecomp R) (l : D.Irrep) :
    Nonempty (D.Mult l) :=
  D.nonemptyMult l

instance GroupIrrepDecomp.instFintypeIrrepDim {G : Type*} [Group G]
    {R : G →* Matrix.unitaryGroup V ℂ} (D : GroupIrrepDecomp R) (l : D.Irrep) :
    Fintype (D.IrrepDim l) :=
  D.fintypeIrrepDim l

instance GroupIrrepDecomp.instDecidableEqIrrepDim {G : Type*} [Group G]
    {R : G →* Matrix.unitaryGroup V ℂ} (D : GroupIrrepDecomp R) (l : D.Irrep) :
    DecidableEq (D.IrrepDim l) :=
  D.decEqIrrepDim l

instance GroupIrrepDecomp.instNonemptyIrrepDim {G : Type*} [Group G]
    {R : G →* Matrix.unitaryGroup V ℂ} (D : GroupIrrepDecomp R) (l : D.Irrep) :
    Nonempty (D.IrrepDim l) :=
  D.nonemptyIrrepDim l

/-- Given an isotypic decomposition `D` of a unitary group representation `R`, build the matrix in
`Matrix V V ℂ` acting as `M l` on `Mult l` and as the identity on `IrrepDim l`. -/
noncomputable def GroupIrrepDecomp.ofBlocks {G : Type*} [Group G]
    {R : G →* Matrix.unitaryGroup V ℂ} (D : GroupIrrepDecomp R)
    (M : ∀ l : D.Irrep, Matrix (D.Mult l) (D.Mult l) ℂ) : Matrix V V ℂ :=
  Matrix.toEuclideanLin.symm
    (D.basis.toBasis.constr ℂ fun x : Σ l : D.Irrep, D.Mult l × D.IrrepDim l =>
      ∑ q : D.Mult x.1, M x.1 q x.2.1 • D.basis ⟨x.1, q, x.2.2⟩)

private theorem GroupIrrepDecomp.ofBlocks_basis {G : Type*} [Group G]
    {R : G →* Matrix.unitaryGroup V ℂ} (D : GroupIrrepDecomp R)
    (M : ∀ l : D.Irrep, Matrix (D.Mult l) (D.Mult l) ℂ)
    (l' : D.Irrep) (q' : D.Mult l') (p' : D.IrrepDim l') :
    (D.ofBlocks M).toEuclideanLin (D.basis ⟨l', q', p'⟩) =
      ∑ q'' : D.Mult l', M l' q'' q' • D.basis ⟨l', q'', p'⟩ := by
  simp only [GroupIrrepDecomp.ofBlocks, LinearEquiv.apply_symm_apply]
  exact D.basis.toBasis.constr_basis ℂ _ ⟨l', q', p'⟩

private theorem GroupIrrepDecomp.inner_ofBlocks {G : Type*} [Group G]
    {R : G →* Matrix.unitaryGroup V ℂ} (D : GroupIrrepDecomp R)
    (M : ∀ l : D.Irrep, Matrix (D.Mult l) (D.Mult l) ℂ)
    (l l' : D.Irrep) (q : D.Mult l) (p : D.IrrepDim l)
    (q' : D.Mult l') (p' : D.IrrepDim l') :
    ⟪D.basis ⟨l, q, p⟩, (D.ofBlocks M).toEuclideanLin (D.basis ⟨l', q', p'⟩)⟫_ℂ =
      if h : l = l' then
        if p = h ▸ p' then M l q (h ▸ q') else 0
      else 0 := by
  rw [D.ofBlocks_basis, inner_sum]
  simp_rw [inner_smul_right]
  by_cases hl : l = l'
  · subst hl
    simp only [↓reduceDIte]
    by_cases hp : p = p'
    · subst hp
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single q]
      · simp only [inner_self_eq_norm_sq_to_K, D.basis.orthonormal.1]
        simp
      · intro q'' _ hq''
        have horth : ⟪D.basis ⟨l, q, p⟩, D.basis ⟨l, q'', p⟩⟫_ℂ = 0 :=
          D.basis.orthonormal.2 fun h => hq'' (by cases h; rfl)
        simp [horth]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hp, ↓reduceIte]
      refine Finset.sum_eq_zero fun q'' _ => ?_
      have horth : ⟪D.basis ⟨l, q, p⟩, D.basis ⟨l, q'', p'⟩⟫_ℂ = 0 :=
        D.basis.orthonormal.2 fun h => hp (by cases h; rfl)
      simp [horth]
  · simp only [hl, ↓reduceDIte]
    refine Finset.sum_eq_zero fun q'' _ => ?_
    have horth : ⟪D.basis ⟨l, q, p⟩, D.basis ⟨l', q'', p'⟩⟫_ℂ = 0 :=
      D.basis.orthonormal.2 fun h => hl (by cases h; rfl)
    simp [horth]

private theorem GroupIrrepDecomp.rep_basis {G : Type*} [Group G]
    {R : G →* Matrix.unitaryGroup V ℂ} (D : GroupIrrepDecomp R)
    (g : G) (l' : D.Irrep) (q' : D.Mult l') (p' : D.IrrepDim l') :
    (R g : Matrix V V ℂ).toEuclideanLin (D.basis ⟨l', q', p'⟩) =
      ∑ p'' : D.IrrepDim l', D.irrepAction l' g p'' p' • D.basis ⟨l', q', p''⟩ := by
  rw [← D.basis.sum_repr' ((R g : Matrix V V ℂ).toEuclideanLin (D.basis ⟨l', q', p'⟩)),
    Fintype.sum_sigma, Finset.sum_eq_single l']
  · rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun p'' _ => ?_
    rw [Finset.sum_eq_single q']
    · rw [D.matrix_elem]; simp
    · intro q'' _ hq''; rw [D.matrix_elem]; simp [hq'']
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro l'' _ hl''
    refine Finset.sum_eq_zero fun qp _ => ?_
    rw [D.matrix_elem]; simp [hl'']
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem GroupIrrepDecomp.intertwiner_of_invariant {G : Type*} [Group G]
    {R : G →* Matrix.unitaryGroup V ℂ} (D : GroupIrrepDecomp R)
    {A : Matrix V V ℂ} (hA : IsInvariantOperator R A)
    (l l' : D.Irrep) (q : D.Mult l) (q' : D.Mult l') :
    let T : Matrix (D.IrrepDim l) (D.IrrepDim l') ℂ :=
      Matrix.of fun r r' =>
        ⟪D.basis ⟨l, q, r⟩, A.toEuclideanLin (D.basis ⟨l', q', r'⟩)⟫_ℂ
    ∀ g : G, D.irrepAction l g * T = T * D.irrepAction l' g := by
  intro T g
  have hcomm : (R g : Matrix V V ℂ) * A = A * (R g : Matrix V V ℂ) :=
    (isInvariantOperator_iff_commute R A).mp hA g
  ext r r'
  have hcg := congrArg Matrix.toEuclideanLin hcomm
  have hact := LinearMap.congr_fun hcg (D.basis ⟨l', q', r'⟩)
  have hin := congrArg (fun w => ⟪D.basis ⟨l, q, r⟩, w⟫_ℂ) hact
  have hlhs : ⟪D.basis ⟨l, q, r⟩,
      ((R g : Matrix V V ℂ) * A).toEuclideanLin (D.basis ⟨l', q', r'⟩)⟫_ℂ =
      (D.irrepAction l g * T) r r' := by
    rw [toEuclideanLin_mul_apply, ← D.basis.sum_repr' (A.toEuclideanLin (D.basis ⟨l', q', r'⟩)),
      map_sum, inner_sum, Fintype.sum_sigma, Finset.sum_eq_single l]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single q]
      · rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r'' _ => ?_
        rw [map_smul, inner_smul_right, D.matrix_elem]
        simp [T, mul_comm]
      · intro q'' _ hq''
        refine Finset.sum_eq_zero fun r'' _ => ?_
        rw [map_smul, inner_smul_right, D.matrix_elem]
        simp [Ne.symm hq'']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro l'' _ hl''
      refine Finset.sum_eq_zero fun qp _ => ?_
      rw [map_smul, inner_smul_right, D.matrix_elem]
      simp [Ne.symm hl'']
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hrhs : ⟪D.basis ⟨l, q, r⟩,
      (A * (R g : Matrix V V ℂ)).toEuclideanLin (D.basis ⟨l', q', r'⟩)⟫_ℂ =
      (T * D.irrepAction l' g) r r' := by
    rw [toEuclideanLin_mul_apply, D.rep_basis, map_sum, inner_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r'' _ => ?_
    rw [map_smul, inner_smul_right]
    simp [T, mul_comm]
  rw [← hlhs, ← hrhs]
  exact hin

/-- Every block matrix `D.ofBlocks M` commutes with `R(g)` and hence lies in
`invariantSubalgebra R`. -/
theorem GroupIrrepDecomp.ofBlocks_mem_invariantSubalgebra {G : Type*} [Group G]
    {R : G →* Matrix.unitaryGroup V ℂ} (D : GroupIrrepDecomp R)
    (M : ∀ l : D.Irrep, Matrix (D.Mult l) (D.Mult l) ℂ) :
    D.ofBlocks M ∈ invariantSubalgebra R := by
  rw [mem_invariantSubalgebra_iff, isInvariantOperator_iff_commute]
  intro g
  apply Matrix.toEuclideanLin.injective
  apply D.basis.toBasis.ext
  rintro ⟨l', q', p'⟩
  apply ext_inner_left ℂ
  intro v
  rw [← D.basis.sum_repr' v, sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun ⟨l, q, p⟩ _ => ?_
  simp only [inner_smul_left]
  congr 1
  rw [OrthonormalBasis.coe_toBasis, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
    D.ofBlocks_basis, D.rep_basis, map_sum, map_sum, inner_sum, inner_sum]
  simp_rw [map_smul, inner_smul_right, D.matrix_elem, D.inner_ofBlocks]
  by_cases hl : l = l'
  · subst hl
    simp only [↓reduceDIte]
    rw [Finset.sum_eq_single q, Finset.sum_eq_single p]
    · simp [mul_comm]
    · intro p'' _ hp''; simp [Ne.symm hp'']
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro q'' _ hq''; simp [Ne.symm hq'']
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp [hl]

/-- **Bicommutant / Wedderburn Dimension Identity (Section 3, Eq. (213))**: For any unitary
representation `R` with isotypic decomposition `D` into pairwise non-isomorphic irreps `P_λ` with
multiplicity spaces `Q_λ`, the invariant *-subalgebra `X = invariantSubalgebra R` is isomorphic as
a `ℂ`-vector space to `∀ λ, Matrix (Q_λ) (Q_λ) ℂ`, and its dimension satisfies
`dim(X) = ∑_λ mult_R(λ)^2`. -/
theorem finrank_invariantSubalgebra_eq_sum_sq {G : Type*} [Group G]
    {R : G →* Matrix.unitaryGroup V ℂ} (D : GroupIrrepDecomp R) :
    Module.finrank ℂ (invariantSubalgebra R) =
      ∑ l : D.Irrep, (Fintype.card (D.Mult l)) ^ 2 := by
  let toBlocks : invariantSubalgebra R →ₗ[ℂ] (∀ l : D.Irrep, Matrix (D.Mult l) (D.Mult l) ℂ) :=
    { toFun := fun A l =>
        let p₀ : D.IrrepDim l := Classical.arbitrary (D.IrrepDim l)
        Matrix.of fun q q' =>
          ⟪D.basis ⟨l, q, p₀⟩, (A : Matrix V V ℂ).toEuclideanLin (D.basis ⟨l, q', p₀⟩)⟫_ℂ
      map_add' := fun A B => by
        ext l q q'
        simp [inner_add_right]
      map_smul' := fun c A => by
        ext l q q'
        simp [inner_smul_right] }
  let fromBlocks : (∀ l : D.Irrep, Matrix (D.Mult l) (D.Mult l) ℂ) →ₗ[ℂ] invariantSubalgebra R :=
    { toFun := fun M => ⟨D.ofBlocks M, D.ofBlocks_mem_invariantSubalgebra M⟩
      map_add' := fun M₁ M₂ => by
        apply Subtype.ext
        apply Matrix.toEuclideanLin.injective
        apply D.basis.toBasis.ext
        rintro ⟨l', q', p'⟩
        apply ext_inner_left ℂ
        intro v
        rw [← D.basis.sum_repr' v, sum_inner, sum_inner]
        refine Finset.sum_congr rfl fun ⟨l, q, p⟩ _ => ?_
        simp only [inner_smul_left]
        congr 1
        change ⟪D.basis ⟨l, q, p⟩,
            (D.ofBlocks (M₁ + M₂)).toEuclideanLin (D.basis ⟨l', q', p'⟩)⟫_ℂ =
          ⟪D.basis ⟨l, q, p⟩,
            (D.ofBlocks M₁ + D.ofBlocks M₂).toEuclideanLin (D.basis ⟨l', q', p'⟩)⟫_ℂ
        rw [map_add, LinearMap.add_apply, inner_add_right, D.inner_ofBlocks, D.inner_ofBlocks,
          D.inner_ofBlocks]
        by_cases hl : l = l'
        · subst hl
          by_cases hp : p = p'
          · subst hp; simp
          · simp [hp]
        · simp [hl]
      map_smul' := fun c M => by
        apply Subtype.ext
        apply Matrix.toEuclideanLin.injective
        apply D.basis.toBasis.ext
        rintro ⟨l', q', p'⟩
        apply ext_inner_left ℂ
        intro v
        rw [← D.basis.sum_repr' v, sum_inner, sum_inner]
        refine Finset.sum_congr rfl fun ⟨l, q, p⟩ _ => ?_
        simp only [inner_smul_left]
        congr 1
        change ⟪D.basis ⟨l, q, p⟩, (D.ofBlocks (c • M)).toEuclideanLin (D.basis ⟨l', q', p'⟩)⟫_ℂ =
          ⟪D.basis ⟨l, q, p⟩, (c • D.ofBlocks M).toEuclideanLin (D.basis ⟨l', q', p'⟩)⟫_ℂ
        rw [map_smul, LinearMap.smul_apply, inner_smul_right, D.inner_ofBlocks, D.inner_ofBlocks]
        by_cases hl : l = l'
        · subst hl
          by_cases hp : p = p'
          · subst hp; simp
          · simp [hp]
        · simp [hl] }
  have hright : ∀ M, toBlocks (fromBlocks M) = M := by
    intro M
    ext l q q'
    simp [toBlocks, fromBlocks, D.inner_ofBlocks]
  have hleft : ∀ A : invariantSubalgebra R, fromBlocks (toBlocks A) = A := by
    intro A
    apply Subtype.ext
    apply Matrix.toEuclideanLin.injective
    apply D.basis.toBasis.ext
    rintro ⟨l', q', p'⟩
    apply ext_inner_left ℂ
    intro v
    rw [← D.basis.sum_repr' v, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun ⟨l, q, p⟩ _ => ?_
    simp only [inner_smul_left]
    congr 1
    change ⟪D.basis ⟨l, q, p⟩, (D.ofBlocks (toBlocks A)).toEuclideanLin (D.basis ⟨l', q', p'⟩)⟫_ℂ =
      ⟪D.basis ⟨l, q, p⟩, (A : Matrix V V ℂ).toEuclideanLin (D.basis ⟨l', q', p'⟩)⟫_ℂ
    rw [D.inner_ofBlocks]
    let T : Matrix (D.IrrepDim l) (D.IrrepDim l') ℂ :=
      Matrix.of fun r r' =>
        ⟪D.basis ⟨l, q, r⟩, (A : Matrix V V ℂ).toEuclideanLin (D.basis ⟨l', q', r'⟩)⟫_ℂ
    have hT := D.intertwiner_of_invariant
      ((mem_invariantSubalgebra_iff R _).mp A.property) l l' q q'
    by_cases hl : l = l'
    · subst hl
      simp only [↓reduceDIte]
      obtain ⟨c, hc⟩ := D.schur_intertwiner_eq l T hT
      have hp0 := congrFun (congrFun hc (Classical.arbitrary (D.IrrepDim l)))
        (Classical.arbitrary (D.IrrepDim l))
      simp only [T, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one] at hp0
      have hpp' := congrFun (congrFun hc p) p'
      simp only [T, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero] at hpp'
      rw [hpp']
      by_cases hp : p = p'
      · subst hp; simpa [toBlocks] using hp0
      · simp [hp]
    · simp only [hl, ↓reduceDIte]
      have hzero := D.schur_intertwiner_ne hl T hT
      have hpp' := congrFun (congrFun hzero p) p'
      simpa [T] using hpp'.symm
  let e : invariantSubalgebra R ≃ₗ[ℂ] (∀ l : D.Irrep, Matrix (D.Mult l) (D.Mult l) ℂ) :=
    LinearEquiv.ofLinearMap toBlocks fromBlocks (LinearMap.ext hright) (LinearMap.ext hleft)
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, sq]

/-- Every `GroupIrrepDecomp R` induces a canonical `BlockDiagBasis (invariantSubalgebra R)` with
`Internal = D.Mult` and `Mult = D.IrrepDim`, realizing the bicommutant duality of Section 3. -/
noncomputable def GroupIrrepDecomp.toBlockDiagBasis {G : Type*} [Group G]
    {R : G →* Matrix.unitaryGroup V ℂ} (D : GroupIrrepDecomp R) :
    BlockDiagBasis (invariantSubalgebra R) where
  Irrep := D.Irrep
  Internal := D.Mult
  Mult := D.IrrepDim
  basis := D.basis
  block := fun A l =>
    let p₀ : D.IrrepDim l := Classical.arbitrary (D.IrrepDim l)
    Matrix.of fun q q' =>
      ⟪D.basis ⟨l, q, p₀⟩, (A : Matrix V V ℂ).toEuclideanLin (D.basis ⟨l, q', p₀⟩)⟫_ℂ
  matrix_elem := fun A l l' q p q' p' => by
    let T : Matrix (D.IrrepDim l) (D.IrrepDim l') ℂ :=
      Matrix.of fun r r' =>
        ⟪D.basis ⟨l, q, r⟩, (A : Matrix V V ℂ).toEuclideanLin (D.basis ⟨l', q', r'⟩)⟫_ℂ
    have hT := D.intertwiner_of_invariant
      ((mem_invariantSubalgebra_iff R _).mp A.property) l l' q q'
    by_cases hl : l = l'
    · subst hl
      simp only [↓reduceDIte]
      obtain ⟨c, hc⟩ := D.schur_intertwiner_eq l T hT
      have hp0 := congrFun (congrFun hc (Classical.arbitrary (D.IrrepDim l)))
        (Classical.arbitrary (D.IrrepDim l))
      simp only [T, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one] at hp0
      have hpp' := congrFun (congrFun hc p) p'
      simp only [T, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero] at hpp'
      rw [hpp']
      by_cases hp : p = p'
      · subst hp; simpa using hp0.symm
      · simp [hp]
    · simp only [hl, ↓reduceDIte]
      exact congrFun (congrFun (D.schur_intertwiner_ne hl T hT) p) p'

private def IsXInvariant (X : StarSubalgebra ℂ (Matrix V V ℂ))
    (W : Submodule ℂ (EuclideanSpace ℂ V)) : Prop :=
  ∀ A : X, ∀ v ∈ W, (A : Matrix V V ℂ).toEuclideanLin v ∈ W

private def IsXIrreducible (X : StarSubalgebra ℂ (Matrix V V ℂ))
    (W : Submodule ℂ (EuclideanSpace ℂ V)) : Prop :=
  IsXInvariant X W ∧ W ≠ ⊥ ∧ ∀ U : Submodule ℂ (EuclideanSpace ℂ V),
    U ≤ W → IsXInvariant X U → U = ⊥ ∨ U = W

private theorem isXInvariant_orthogonal {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    {W : Submodule ℂ (EuclideanSpace ℂ V)} (hW : IsXInvariant X W) :
    IsXInvariant X Wᗮ := by
  intro A v hv
  rw [Submodule.mem_orthogonal]
  intro w hw
  have hstar : ((star A : X) : Matrix V V ℂ) = (A : Matrix V V ℂ)ᴴ := by
    simp [Matrix.star_eq_conjTranspose]
  have hadj : ⟪w, (A : Matrix V V ℂ).toEuclideanLin v⟫_ℂ =
      ⟪((star A : X) : Matrix V V ℂ).toEuclideanLin w, v⟫_ℂ := by
    rw [hstar, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  rw [hadj]
  exact (Submodule.mem_orthogonal W v).mp hv _ (hW (star A) w hw)

private theorem isXInvariant_inf {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    {W₁ W₂ : Submodule ℂ (EuclideanSpace ℂ V)}
    (h₁ : IsXInvariant X W₁) (h₂ : IsXInvariant X W₂) :
    IsXInvariant X (W₁ ⊓ W₂) :=
  fun A v hv => ⟨h₁ A v hv.1, h₂ A v hv.2⟩

private theorem exists_irreducible_le {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    {W : Submodule ℂ (EuclideanSpace ℂ V)} (hW : IsXInvariant X W) (hne : W ≠ ⊥) :
    ∃ U : Submodule ℂ (EuclideanSpace ℂ V), U ≤ W ∧ IsXIrreducible X U := by
  suffices h : ∀ d : ℕ, ∀ W : Submodule ℂ (EuclideanSpace ℂ V),
      Module.finrank ℂ W = d → IsXInvariant X W → W ≠ ⊥ →
      ∃ U ≤ W, IsXIrreducible X U from h _ W rfl hW hne
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro W hd hW hne
    by_cases hirr : ∀ U ≤ W, IsXInvariant X U → U = ⊥ ∨ U = W
    · exact ⟨W, le_rfl, hW, hne, hirr⟩
    · push Not at hirr
      obtain ⟨U, hUW, hUinv, hUbot, hUneW⟩ := hirr
      have hlt : Module.finrank ℂ U < d := by
        rw [← hd]
        exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hUW hUneW)
      obtain ⟨U', hU'U, hU'irr⟩ := ih (Module.finrank ℂ U) hlt U rfl hUinv hUbot
      exact ⟨U', hU'U.trans hUW, hU'irr⟩

private theorem exists_orthogonal_irrep_decomp (X : StarSubalgebra ℂ (Matrix V V ℂ)) :
    ∀ W : Submodule ℂ (EuclideanSpace ℂ V), IsXInvariant X W →
      ∃ (m : ℕ) (U : Fin m → Submodule ℂ (EuclideanSpace ℂ V)),
        (∀ i, U i ≤ W ∧ IsXIrreducible X (U i)) ∧
        Pairwise (fun i j => U i ⟂ U j) ∧
        (⨆ i, U i) = W := by
  suffices h : ∀ d : ℕ, ∀ W : Submodule ℂ (EuclideanSpace ℂ V),
      Module.finrank ℂ W = d → IsXInvariant X W →
      ∃ (m : ℕ) (U : Fin m → Submodule ℂ (EuclideanSpace ℂ V)),
        (∀ i, U i ≤ W ∧ IsXIrreducible X (U i)) ∧
        Pairwise (fun i j => U i ⟂ U j) ∧
        (⨆ i, U i) = W from fun W hW => h _ W rfl hW
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro W hd hW
    by_cases hbot : W = ⊥
    · exact ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp [hbot]⟩
    · obtain ⟨U₀, hU₀W, hU₀irr⟩ := exists_irreducible_le hW hbot
      let W' : Submodule ℂ (EuclideanSpace ℂ V) := W ⊓ U₀ᗮ
      have hW'inv : IsXInvariant X W' := isXInvariant_inf hW (isXInvariant_orthogonal hU₀irr.1)
      have hsup : U₀ ⊔ W' = W := by
        apply le_antisymm (sup_le hU₀W inf_le_left)
        intro v hv
        obtain ⟨y, hy, z, hz, hv_eq⟩ := Submodule.exists_add_mem_mem_orthogonal (K := U₀) v
        have hzW : z ∈ W := by
          have hz_eq : z = v - y := by rw [hv_eq, add_sub_cancel_left]
          rw [hz_eq]
          exact W.sub_mem hv (hU₀W hy)
        rw [hv_eq]
        exact Submodule.add_mem_sup hy ⟨hzW, hz⟩
      have hdisj : Disjoint U₀ W' := by
        rw [Submodule.disjoint_def]
        intro v hv1 hv2
        have h0 : ⟪v, v⟫_ℂ = 0 := (Submodule.mem_orthogonal U₀ v).mp hv2.2 v hv1
        exact inner_self_eq_zero.mp h0
      have hU₀_pos : 0 < Module.finrank ℂ U₀ := by
        obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU₀irr.2.1
        exact Module.finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨v, hv⟩, fun h => hv0 (congrArg Subtype.val h)⟩
      have hfin_add : Module.finrank ℂ U₀ + Module.finrank ℂ W' = d := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq U₀ W'
        rw [hsup, hdisj.eq_bot, finrank_bot, add_zero, hd] at h1
        exact h1.symm
      have hW'lt : Module.finrank ℂ W' < d := by omega
      obtain ⟨m, U, hU, hpair, hU_sup⟩ := ih (Module.finrank ℂ W') hW'lt W' rfl hW'inv
      refine ⟨m + 1, Fin.cons U₀ U, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ⟨hU₀W, hU₀irr⟩ (fun j => ⟨(hU j).1.trans inf_le_left, (hU j).2⟩) i
      · intro i j hij
        let F : Fin (m + 1) → Submodule ℂ (EuclideanSpace ℂ V) := Fin.cons U₀ U
        change F i ⟂ F j
        refine Fin.cases (motive := fun i => i ≠ j → F i ⟂ F j)
          (fun h0 => ?_) (fun i' hi' => ?_) i hij
        · refine Fin.cases (motive := fun j => 0 ≠ j → F 0 ⟂ F j)
            (fun h => (h rfl).elim) (fun j' _ => ?_) j h0
          change U₀ ⟂ U j'
          rw [Submodule.isOrtho_iff_inner_eq]
          intro u hu w hw
          exact (Submodule.mem_orthogonal U₀ w).mp ((hU j').1 hw).2 u hu
        · refine Fin.cases (motive := fun j => i'.succ ≠ j → F i'.succ ⟂ F j)
            (fun _ => ?_) (fun j' hij' => ?_) j hi'
          · change U i' ⟂ U₀
            rw [Submodule.isOrtho_iff_le]
            exact (hU i').1.trans inf_le_right
          · change U i' ⟂ U j'
            exact hpair (fun h => hij' (congrArg Fin.succ h))
      · apply le_antisymm
        · rw [iSup_le_iff]
          intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · rw [Fin.cons_zero]; exact hU₀W
          · rw [Fin.cons_succ]; exact (hU j).1.trans inf_le_left
        · rw [← hsup, ← hU_sup]
          refine sup_le ?_ (iSup_le fun j => ?_)
          · exact le_iSup_of_le 0 (by simp)
          · exact le_iSup_of_le j.succ (by simp)

/-- **Existence of block-diagonal orthonormal bases (Section 3, L100)**: Every finite-dimensional
unital *-subalgebra `X ⊆ Matrix V V ℂ` admits an orthonormal block-diagonal basis
`BlockDiagBasis X` decomposing `EuclideanSpace ℂ V` into irreducible sectors. -/
theorem exists_blockDiagBasis (X : StarSubalgebra ℂ (Matrix V V ℂ)) :
    Nonempty (BlockDiagBasis X) := by
  classical
  have htop_inv : IsXInvariant X (⊤ : Submodule ℂ (EuclideanSpace ℂ V)) := fun _ _ _ => trivial
  obtain ⟨m, U, hU, hpair, hsup⟩ := exists_orthogonal_irrep_decomp X ⊤ htop_inv
  let bU : ∀ i : Fin m, OrthonormalBasis (Fin (Module.finrank ℂ (U i))) ℂ (U i) :=
    fun i => stdOrthonormalBasis ℂ (U i)
  let e_vec : (Σ i : Fin m, Fin (Module.finrank ℂ (U i)) × Unit) → EuclideanSpace ℂ V :=
    fun x => (bU x.1 x.2.1 : EuclideanSpace ℂ V)
  have horth : Orthonormal ℂ e_vec := by
    refine ⟨fun ⟨i, q, _⟩ => (bU i).orthonormal.1 q, ?_⟩
    rintro ⟨i₁, q₁, u₁⟩ ⟨i₂, q₂, u₂⟩ hne
    by_cases hi : i₁ = i₂
    · subst hi
      have hq : q₁ ≠ q₂ := by
        intro h; subst h
        have hu : u₁ = u₂ := Subsingleton.elim u₁ u₂
        subst hu
        exact hne rfl
      exact (bU i₁).orthonormal.2 hq
    · exact Submodule.isOrtho_iff_inner_eq.mp (hpair hi) _ (bU i₁ q₁).2 _ (bU i₂ q₂).2
  have hspan : Submodule.span ℂ (Set.range e_vec) = ⊤ := by
    rw [eq_top_iff, ← hsup, iSup_le_iff]
    intro i v hv
    have hrepr := (bU i).sum_repr' ⟨v, hv⟩
    have hval : v = ∑ q : Fin (Module.finrank ℂ (U i)),
        ⟪bU i q, ⟨v, hv⟩⟫_ℂ • e_vec ⟨i, q, ()⟩ := by
      simpa [e_vec] using (congrArg Subtype.val hrepr).symm
    rw [hval]
    exact Submodule.sum_mem _ fun q _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, q, ()⟩, rfl⟩)
  let bas : Module.Basis (Σ i : Fin m, Fin (Module.finrank ℂ (U i)) × Unit) ℂ
      (EuclideanSpace ℂ V) := Module.Basis.mk horth.linearIndependent (by rw [hspan])
  let ob : OrthonormalBasis (Σ i : Fin m, Fin (Module.finrank ℂ (U i)) × Unit) ℂ
      (EuclideanSpace ℂ V) :=
    bas.toOrthonormalBasis (by
      simpa [bas] using horth)
  have hob_apply : ∀ x, ob x = e_vec x := fun x => by
    simp [ob, bas]
  have hnonempty : ∀ i : Fin m, Nonempty (Fin (Module.finrank ℂ (U i))) := fun i => by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hU i).2.2.1
    have hpos : 0 < Module.finrank ℂ (U i) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hv⟩, fun h => hv0 (congrArg Subtype.val h)⟩
    exact ⟨⟨0, hpos⟩⟩
  refine ⟨{
    Irrep := Fin m
    Internal := fun i => Fin (Module.finrank ℂ (U i))
    nonemptyInternal := hnonempty
    Mult := fun _ => Unit
    basis := ob
    block := fun A i => Matrix.of fun q q' =>
      ⟪ob ⟨i, q, ()⟩, (A : Matrix V V ℂ).toEuclideanLin (ob ⟨i, q', ()⟩)⟫_ℂ
    matrix_elem := fun A i i' q u q' u' => by
      by_cases hi : i = i'
      · subst hi
        have hu : u = u' := Subsingleton.elim u u'
        subst hu
        have hu0 : u = () := Subsingleton.elim u ()
        subst hu0
        simp
      · simp only [hi, ↓reduceDIte]
        rw [hob_apply, hob_apply]
        have hmem : (A : Matrix V V ℂ).toEuclideanLin (e_vec ⟨i', q', u'⟩) ∈ U i' :=
          (hU i').2.1 A _ (bU i' q').2
        exact Submodule.isOrtho_iff_inner_eq.mp (hpair hi) _ (bU i q).2 _ hmem
  }⟩

end BicommutantAndExistence

end Papers.arxiv_2211_16998
