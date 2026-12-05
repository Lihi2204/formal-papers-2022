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

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Core Definitions for Symmetric Quantum Simulation

This module defines the fundamental mathematical objects from Sections 2 and 3 of
*Efficient classical algorithms for simulating symmetric quantum systems* (`arXiv:2211.16998`):

* **Invariant operators** (Definition 1, `def:inv_op`) and their *-subalgebra `invariantSubalgebra`.
* The **Reynolds / twirling superoperator** (`reynoldsOperator`, Eq. (2), `eq:reynolds_definition`)
  for finite symmetry groups.
* **Ground state energy** (`groundStateEnergy`) and **ground states** (`IsGroundState`) of
  Hermitian Hamiltonians on finite-dimensional complex Hilbert spaces.
* **Structure constants** and the **left regular representation matrix** (`regularMatrix`) for a
  basis of a finite-dimensional *-subalgebra (Section 3, Theorem 1).
* **Block-diagonal irrep bases** (`BlockDiagBasis`) and **symmetry transform operators**
  (`SymmetryTransformOperator`) used in Theorems 2 and 3.
-/

public section

namespace Papers.arxiv_2211_16998

open scoped Matrix ComplexOrder BigOperators InnerProductSpace
open Matrix Cslib.Quantum

section InvariantOperators

variable {G : Type*} [Group G] {V : Type*} [Fintype V] [DecidableEq V]

/-- Definition 1 (`def:inv_op`): A linear operator `H` on `ℂ^V` is *invariant* under a unitary
representation `R : G →* Matrix.unitaryGroup V ℂ` if `R g * H * (R g)ᴴ = H` for all `g : G`. -/
def IsInvariantOperator (R : G →* Matrix.unitaryGroup V ℂ) (H : Matrix V V ℂ) : Prop :=
  ∀ g : G, (R g : Matrix V V ℂ) * H * (R g : Matrix V V ℂ)ᴴ = H

/-- Characterization of `IsInvariantOperator`. -/
theorem isInvariantOperator_iff (R : G →* Matrix.unitaryGroup V ℂ) (H : Matrix V V ℂ) :
    IsInvariantOperator R H ↔ ∀ g : G, (R g : Matrix V V ℂ) * H * (R g : Matrix V V ℂ)ᴴ = H := by
  rfl

private theorem unitary_mul_conjTranspose {U : Matrix.unitaryGroup V ℂ} :
    (U : Matrix V V ℂ) * (U : Matrix V V ℂ)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.property

private theorem unitary_conjTranspose_mul {U : Matrix.unitaryGroup V ℂ} :
    (U : Matrix V V ℂ)ᴴ * (U : Matrix V V ℂ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property

/-- An operator is invariant under a unitary representation `R` if and only if it is equivariant
(commutes with `R g` for all `g : G`). -/
theorem isInvariantOperator_iff_commute (R : G →* Matrix.unitaryGroup V ℂ)
    (H : Matrix V V ℂ) :
    IsInvariantOperator R H ↔ ∀ g : G, (R g : Matrix V V ℂ) * H = H * (R g : Matrix V V ℂ) := by
  constructor
  · intro h g
    have hmul := congrArg (· * (R g : Matrix V V ℂ)) (h g)
    simpa [Matrix.mul_assoc, unitary_conjTranspose_mul] using hmul
  · intro h g
    calc
      (R g : Matrix V V ℂ) * H * (R g : Matrix V V ℂ)ᴴ
          = H * ((R g : Matrix V V ℂ) * (R g : Matrix V V ℂ)ᴴ) := by
            rw [h g, Matrix.mul_assoc]
      _ = H := by rw [unitary_mul_conjTranspose, Matrix.mul_one]

/-- The unital *-subalgebra of all operators on `ℂ^V` invariant under a unitary representation
`R : G →* Matrix.unitaryGroup V ℂ`. -/
def invariantSubalgebra (R : G →* Matrix.unitaryGroup V ℂ) :
    StarSubalgebra ℂ (Matrix V V ℂ) where
  carrier := {H | IsInvariantOperator R H}
  mul_mem' {A B} hA hB g := by
    calc
      (R g : Matrix V V ℂ) * (A * B) * (R g : Matrix V V ℂ)ᴴ
          = ((R g : Matrix V V ℂ) * A * (R g : Matrix V V ℂ)ᴴ) *
              ((R g : Matrix V V ℂ) * B * (R g : Matrix V V ℂ)ᴴ) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (R g : Matrix V V ℂ)ᴴ, unitary_conjTranspose_mul, Matrix.one_mul]
      _ = A * B := by rw [hA g, hB g]
  one_mem' g := by
    rw [Matrix.mul_one, unitary_mul_conjTranspose]
  add_mem' {A B} hA hB g := by
    rw [Matrix.mul_add, Matrix.add_mul, hA g, hB g]
  zero_mem' g := by simp
  algebraMap_mem' c g := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      unitary_mul_conjTranspose]
  star_mem' {A} hA g := by
    have h := congrArg Matrix.conjTranspose (hA g)
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using h

@[simp]
theorem mem_invariantSubalgebra_iff (R : G →* Matrix.unitaryGroup V ℂ)
    (H : Matrix V V ℂ) :
    H ∈ invariantSubalgebra R ↔ IsInvariantOperator R H :=
  Iff.rfl

/-- Equation (2) (`eq:reynolds_definition`): The Reynolds (twirling) superoperator for a finite
symmetry group `G` with unitary representation `R`,
`Re_R(M) = (1 / |G|) ∑_{g ∈ G} R(g) M R(g)ᴴ`. -/
noncomputable def reynoldsOperator [Fintype G] (R : G →* Matrix.unitaryGroup V ℂ) :
    Matrix V V ℂ →ₗ[ℂ] Matrix V V ℂ where
  toFun M :=
    ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, (R g : Matrix V V ℂ) * M * (R g : Matrix V V ℂ)ᴴ
  map_add' A B := by
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]
  map_smul' c A := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, smul_comm c,
      RingHom.id_apply]

/-- Entrywise formula for `reynoldsOperator`. -/
theorem reynoldsOperator_apply [Fintype G] (R : G →* Matrix.unitaryGroup V ℂ)
    (M : Matrix V V ℂ) :
    reynoldsOperator R M =
      ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, (R g : Matrix V V ℂ) * M * (R g : Matrix V V ℂ)ᴴ := by
  rfl

/-- The Reynolds operator maps every operator into the invariant subalgebra. -/
theorem reynoldsOperator_isInvariant [Fintype G] (R : G →* Matrix.unitaryGroup V ℂ)
    (M : Matrix V V ℂ) :
    IsInvariantOperator R (reynoldsOperator R M) := by
  intro h
  rw [reynoldsOperator_apply, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
  change (R h : Matrix V V ℂ) * ((R g : Matrix V V ℂ) * M * (R g : Matrix V V ℂ)ᴴ) *
      (R h : Matrix V V ℂ)ᴴ =
    (R (h * g) : Matrix V V ℂ) * M * (R (h * g) : Matrix V V ℂ)ᴴ
  rw [map_mul, Submonoid.coe_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The Reynolds operator fixes every invariant operator. -/
theorem reynoldsOperator_of_isInvariant [Fintype G] [Nonempty G]
    (R : G →* Matrix.unitaryGroup V ℂ) {M : Matrix V V ℂ} (hM : IsInvariantOperator R M) :
    reynoldsOperator R M = M := by
  rw [reynoldsOperator_apply]
  have hsum : (∑ g : G, (R g : Matrix V V ℂ) * M * (R g : Matrix V V ℂ)ᴴ) =
      (Fintype.card G : ℂ) • M := by
    have hM' : ∀ g : G, (R g : Matrix V V ℂ) * M * (R g : Matrix V V ℂ)ᴴ = M := hM
    simp_rw [hM']
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [hsum, smul_smul]
  have hne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [inv_mul_cancel₀ hne, one_smul]

/-- The Reynolds operator is idempotent (`Re_R ∘ Re_R = Re_R`). -/
theorem reynoldsOperator_idem [Fintype G] [Nonempty G]
    (R : G →* Matrix.unitaryGroup V ℂ) (M : Matrix V V ℂ) :
    reynoldsOperator R (reynoldsOperator R M) = reynoldsOperator R M :=
  reynoldsOperator_of_isInvariant R (reynoldsOperator_isInvariant R M)

/-- The Reynolds operator commutes with conjugate transpose (`*`). -/
theorem reynoldsOperator_conjTranspose [Fintype G]
    (R : G →* Matrix.unitaryGroup V ℂ) (M : Matrix V V ℂ) :
    (reynoldsOperator R M)ᴴ = reynoldsOperator R Mᴴ := by
  rw [reynoldsOperator_apply, reynoldsOperator_apply, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sum]
  have hinv : star ((Fintype.card G : ℂ)⁻¹) = ((Fintype.card G : ℂ)⁻¹) := by
    rw [star_inv₀, Complex.star_def, Complex.conj_natCast]
  rw [hinv]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The Reynolds operator preserves Hermiticity. -/
theorem reynoldsOperator_isHermitian [Fintype G]
    (R : G →* Matrix.unitaryGroup V ℂ) {M : Matrix V V ℂ} (hM : M.IsHermitian) :
    (reynoldsOperator R M).IsHermitian := by
  rw [Matrix.IsHermitian, reynoldsOperator_conjTranspose, hM.eq]

/-- The Reynolds operator preserves trace. -/
theorem trace_reynoldsOperator [Fintype G] [Nonempty G]
    (R : G →* Matrix.unitaryGroup V ℂ) (M : Matrix V V ℂ) :
    (reynoldsOperator R M).trace = M.trace := by
  rw [reynoldsOperator_apply, Matrix.trace_smul, Matrix.trace_sum]
  have hterm : ∀ g : G, ((R g : Matrix V V ℂ) * M * (R g : Matrix V V ℂ)ᴴ).trace = M.trace := by
    intro g
    rw [Matrix.trace_mul_cycle, unitary_conjTranspose_mul, Matrix.one_mul]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
  have hne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

end InvariantOperators

section GroundStateEnergy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The ground state energy `GSE(H)` of a matrix `H` on a finite-dimensional Hilbert space,
defined as the infimum of its real spectrum `sInf (spectrum ℝ H)`. For Hermitian `H` on a
nonempty index type `V`, this equals the minimum eigenvalue and the minimum Rayleigh quotient over
unit vectors. -/
noncomputable def groundStateEnergy (H : Matrix V V ℂ) : ℝ :=
  sInf (spectrum ℝ H)

/-- A unit vector `ψ : EuclideanSpace ℂ V` is a ground state of `H` if `‖ψ‖ = 1` and its
energy expectation equals `groundStateEnergy H`. -/
def IsGroundState (H : Matrix V V ℂ) (ψ : EuclideanSpace ℂ V) : Prop :=
  ‖ψ‖ = 1 ∧ (⟪ψ, H.toEuclideanLin ψ⟫_ℂ).re = groundStateEnergy H

/-- Characterization of `IsGroundState`. -/
theorem isGroundState_iff (H : Matrix V V ℂ) (ψ : EuclideanSpace ℂ V) :
    IsGroundState H ψ ↔ ‖ψ‖ = 1 ∧ (⟪ψ, H.toEuclideanLin ψ⟫_ℂ).re = groundStateEnergy H := by
  rfl

/-- Two matrices with equal real spectra have equal ground state energies. -/
theorem groundStateEnergy_eq_of_spectrum_eq {W : Type*} [Fintype W] [DecidableEq W]
    {H₁ : Matrix V V ℂ} {H₂ : Matrix W W ℂ} (h : spectrum ℝ H₁ = spectrum ℝ H₂) :
    groundStateEnergy H₁ = groundStateEnergy H₂ := by
  rw [groundStateEnergy, groundStateEnergy, h]

/-- Characterization of `groundStateEnergy H` as the minimum eigenvalue of a Hermitian matrix. -/
theorem groundStateEnergy_eq_min_eigenvalues [Nonempty V] {H : Matrix V V ℂ}
    (hH : H.IsHermitian) :
    groundStateEnergy H = Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues := by
  rw [groundStateEnergy, hH.spectrum_real_eq_range_eigenvalues]
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro i _
    exact csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩
  · apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨i, rfl⟩
    exact Finset.inf'_le _ (Finset.mem_univ i)

/-- For a Hermitian matrix `H` on a nonempty finite index type `V`, the ground state energy is a
real eigenvalue of `H` (`groundStateEnergy H ∈ spectrum ℝ H`). -/
theorem groundStateEnergy_mem_spectrum_real [Nonempty V] {H : Matrix V V ℂ}
    (hH : H.IsHermitian) :
    groundStateEnergy H ∈ spectrum ℝ H := by
  rw [groundStateEnergy_eq_min_eigenvalues hH, hH.spectrum_real_eq_range_eigenvalues]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hH.eigenvalues
  exact ⟨i, hi.symm⟩

/-- For a Hermitian matrix `H` on a nonempty finite index type `V`, `groundStateEnergy H` is at
most every eigenvalue `hH.eigenvalues i`. -/
theorem groundStateEnergy_le_eigenvalues [Nonempty V] {H : Matrix V V ℂ}
    (hH : H.IsHermitian) (i : V) :
    groundStateEnergy H ≤ hH.eigenvalues i := by
  rw [groundStateEnergy_eq_min_eigenvalues hH]
  exact Finset.inf'_le _ (Finset.mem_univ i)

/-- Every real expectation value `⟨ψ, H ψ⟩` of a Hermitian matrix `H` on a unit vector `ψ` is
bounded below by `groundStateEnergy H`. -/
theorem groundStateEnergy_le_expect [Nonempty V] {H : Matrix V V ℂ} (hH : H.IsHermitian)
    {ψ : EuclideanSpace ℂ V} (hψ : ‖ψ‖ = 1) :
    groundStateEnergy H ≤ (⟪ψ, H.toEuclideanLin ψ⟫_ℂ).re := by
  set b := hH.eigenvectorBasis
  set c : V → ℂ := fun i => ⟪b i, ψ⟫_ℂ
  have hrepr : ψ = ∑ i, c i • b i := (b.sum_repr' ψ).symm
  have hnorm_sum : ∑ i : V, ‖c i‖ ^ 2 = 1 := by
    have hsq := b.sum_sq_norm_inner_right ψ
    simpa [c, hψ] using hsq
  have hexp : ⟪ψ, H.toEuclideanLin ψ⟫_ℂ = ∑ i : V, (hH.eigenvalues i : ℂ) * (‖c i‖ : ℂ) ^ 2 := by
    conv_lhs => rw [hrepr]
    exact hH.inner_toEuclideanLin_sum_smul_eigenvectorBasis c
  have hre : (⟪ψ, H.toEuclideanLin ψ⟫_ℂ).re = ∑ i : V, hH.eigenvalues i * ‖c i‖ ^ 2 := by
    rw [hexp, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcast : ((hH.eigenvalues i : ℂ) * (‖c i‖ : ℂ) ^ 2) =
        ((hH.eigenvalues i * ‖c i‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.ofReal_re]
  rw [hre]
  calc
    groundStateEnergy H = groundStateEnergy H * 1 := (mul_one _).symm
    _ = groundStateEnergy H * ∑ i : V, ‖c i‖ ^ 2 := by rw [hnorm_sum]
    _ = ∑ i : V, groundStateEnergy H * ‖c i‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ ∑ i : V, hH.eigenvalues i * ‖c i‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul_of_nonneg_right (groundStateEnergy_le_eigenvalues hH i) (sq_nonneg _)

/-- Every Hermitian matrix `H` on a nonempty finite-dimensional Hilbert space admits a unit ground
state that is also an eigenvector with eigenvalue `groundStateEnergy H`. -/
theorem exists_groundState_eigenvector [Nonempty V] {H : Matrix V V ℂ} (hH : H.IsHermitian) :
    ∃ ψ : EuclideanSpace ℂ V,
      IsGroundState H ψ ∧ H.toEuclideanLin ψ = (groundStateEnergy H : ℂ) • ψ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hH.eigenvalues
  have heig : hH.eigenvalues i = groundStateEnergy H := by
    rw [groundStateEnergy_eq_min_eigenvalues hH, hi]
  refine ⟨hH.eigenvectorBasis i, ⟨hH.eigenvectorBasis.orthonormal.1 i, ?_⟩, ?_⟩
  · have hinner_one : ⟪hH.eigenvectorBasis i, hH.eigenvectorBasis i⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hH.eigenvectorBasis.orthonormal.1 i]
      simp
    rw [hH.toEuclideanLin_eigenvectorBasis i, inner_smul_right, hinner_one, mul_one, heig]
    simp
  · rw [hH.toEuclideanLin_eigenvectorBasis i, heig]
    rfl

/-- Variational (Rayleigh-Ritz) characterization of `groundStateEnergy H` over unit vectors. -/
theorem groundStateEnergy_eq_iInf_unit [Nonempty V] {H : Matrix V V ℂ} (hH : H.IsHermitian) :
    groundStateEnergy H =
      ⨅ ψ : {v : EuclideanSpace ℂ V // ‖v‖ = 1}, (⟪ψ.1, H.toEuclideanLin ψ.1⟫_ℂ).re := by
  obtain ⟨ψ₀, ⟨hψ₀_norm, hψ₀_exp⟩, _⟩ := exists_groundState_eigenvector hH
  have : Nonempty {v : EuclideanSpace ℂ V // ‖v‖ = 1} := ⟨⟨ψ₀, hψ₀_norm⟩⟩
  have hbdd : BddBelow (Set.range fun ψ : {v : EuclideanSpace ℂ V // ‖v‖ = 1} =>
      (⟪ψ.1, H.toEuclideanLin ψ.1⟫_ℂ).re) :=
    ⟨groundStateEnergy H, by rintro _ ⟨ψ, rfl⟩; exact groundStateEnergy_le_expect hH ψ.2⟩
  apply le_antisymm
  · exact le_ciInf fun ψ => groundStateEnergy_le_expect hH ψ.2
  · exact (ciInf_le hbdd ⟨ψ₀, hψ₀_norm⟩).trans_eq hψ₀_exp

/-- Every ground state of a Hermitian matrix `H` is an eigenvector with eigenvalue
`groundStateEnergy H`. -/
theorem IsGroundState.toEuclideanLin_eq [Nonempty V] {H : Matrix V V ℂ}
    (hH : H.IsHermitian) {ψ : EuclideanSpace ℂ V} (hψ : IsGroundState H ψ) :
    H.toEuclideanLin ψ = (groundStateEnergy H : ℂ) • ψ := by
  set b := hH.eigenvectorBasis
  set c : V → ℂ := fun i => ⟪b i, ψ⟫_ℂ
  have hrepr : ψ = ∑ i, c i • b i := (b.sum_repr' ψ).symm
  have hnorm_sum : ∑ i : V, ‖c i‖ ^ 2 = 1 := by
    have hsq := b.sum_sq_norm_inner_right ψ
    simpa [c, hψ.1] using hsq
  have hexp : (⟪ψ, H.toEuclideanLin ψ⟫_ℂ).re = ∑ i : V, hH.eigenvalues i * ‖c i‖ ^ 2 := by
    have h1 : ⟪ψ, H.toEuclideanLin ψ⟫_ℂ = ∑ i : V, (hH.eigenvalues i : ℂ) * (‖c i‖ : ℂ) ^ 2 := by
      conv_lhs => rw [hrepr]
      exact hH.inner_toEuclideanLin_sum_smul_eigenvectorBasis c
    rw [h1, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcast : ((hH.eigenvalues i : ℂ) * (‖c i‖ : ℂ) ^ 2) =
        ((hH.eigenvalues i * ‖c i‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.ofReal_re]
  have hdiff_zero :
      ∑ i : V, (hH.eigenvalues i - groundStateEnergy H) * ‖c i‖ ^ 2 = 0 := by
    have hsub : ∑ i : V, (hH.eigenvalues i - groundStateEnergy H) * ‖c i‖ ^ 2 =
        (∑ i : V, hH.eigenvalues i * ‖c i‖ ^ 2) -
          groundStateEnergy H * ∑ i : V, ‖c i‖ ^ 2 := by
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hsub, ← hexp, hψ.2, hnorm_sum, mul_one, sub_self]
  have hterm_zero : ∀ i : V, (hH.eigenvalues i - groundStateEnergy H) * ‖c i‖ ^ 2 = 0 := by
    intro i
    have hnonneg : ∀ j ∈ (Finset.univ : Finset V),
        0 ≤ (hH.eigenvalues j - groundStateEnergy H) * ‖c j‖ ^ 2 := fun j _ =>
      mul_nonneg (sub_nonneg.mpr (groundStateEnergy_le_eigenvalues hH j)) (sq_nonneg _)
    exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff_zero i (Finset.mem_univ i)
  conv_lhs => rw [hrepr]
  conv_rhs => rw [hrepr]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hH.toEuclideanLin_eigenvectorBasis i, smul_smul, smul_smul]
  rcases mul_eq_zero.mp (hterm_zero i) with hval | hc
  · have heq : hH.eigenvalues i = groundStateEnergy H := sub_eq_zero.mp hval
    rw [heq, mul_comm]
    rfl
  · have hc0 : c i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hc)
    simp [hc0]

/-- Unitary conjugation preserves `groundStateEnergy`. -/
theorem groundStateEnergy_conj_unitary {W : Type*} [Fintype W] [DecidableEq W]
    (H : Matrix V V ℂ) (U : Matrix W V ℂ) (hUV : Uᴴ * U = 1) (hVU : U * Uᴴ = 1) :
    groundStateEnergy (U * H * Uᴴ) = groundStateEnergy H := by
  have hspec : spectrum ℝ (U * H * Uᴴ) = spectrum ℝ H := by
    ext r
    simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, not_iff_not]
    constructor
    · rintro ⟨u, hu⟩
      have h1 : (r • (1 : Matrix V V ℂ) - H) * (Uᴴ * u.inv * U) = 1 := by
        have hu' : (r • (1 : Matrix W W ℂ) - U * H * Uᴴ) * u.inv = 1 := by
          rw [← hu]; exact u.val_inv
        have hstep : Uᴴ * (r • (1 : Matrix W W ℂ) - U * H * Uᴴ) * U = r • 1 - H := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
            hUV]
          congr 1
          calc
            Uᴴ * (U * H * Uᴴ) * U = (Uᴴ * U) * H * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
            _ = H := by rw [hUV, Matrix.one_mul, Matrix.mul_one]
        calc
          (r • (1 : Matrix V V ℂ) - H) * (Uᴴ * u.inv * U)
              = Uᴴ * (r • (1 : Matrix W W ℂ) - U * H * Uᴴ) * (U * Uᴴ) * u.inv * U := by
                rw [← hstep]; simp only [Matrix.mul_assoc]
          _ = Uᴴ * ((r • (1 : Matrix W W ℂ) - U * H * Uᴴ) * u.inv) * U := by
                rw [hVU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Uᴴ * (1 : Matrix W W ℂ) * U := by rw [hu']
          _ = 1 := by rw [Matrix.mul_one, hUV]
      have h2 : (Uᴴ * u.inv * U) * (r • (1 : Matrix V V ℂ) - H) = 1 := by
        have hu' : u.inv * (r • (1 : Matrix W W ℂ) - U * H * Uᴴ) = 1 := by
          rw [← hu]; exact u.inv_val
        have hstep : Uᴴ * (r • (1 : Matrix W W ℂ) - U * H * Uᴴ) * U = r • 1 - H := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
            hUV]
          congr 1
          calc
            Uᴴ * (U * H * Uᴴ) * U = (Uᴴ * U) * H * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
            _ = H := by rw [hUV, Matrix.one_mul, Matrix.mul_one]
        calc
          (Uᴴ * u.inv * U) * (r • (1 : Matrix V V ℂ) - H)
              = Uᴴ * u.inv * (U * Uᴴ) * (r • (1 : Matrix W W ℂ) - U * H * Uᴴ) * U := by
                rw [← hstep]; simp only [Matrix.mul_assoc]
          _ = Uᴴ * (u.inv * (r • (1 : Matrix W W ℂ) - U * H * Uᴴ)) * U := by
                rw [hVU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Uᴴ * (1 : Matrix W W ℂ) * U := by rw [hu']
          _ = 1 := by rw [Matrix.mul_one, hUV]
      exact ⟨⟨r • 1 - H, Uᴴ * u.inv * U, h1, h2⟩, rfl⟩
    · rintro ⟨u, hu⟩
      have hstep : U * (r • (1 : Matrix V V ℂ) - H) * Uᴴ = r • 1 - U * H * Uᴴ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVU]
      have h1 : (r • (1 : Matrix W W ℂ) - U * H * Uᴴ) * (U * u.inv * Uᴴ) = 1 := by
        have hu' : (r • (1 : Matrix V V ℂ) - H) * u.inv = 1 := by
          rw [← hu]; exact u.val_inv
        calc
          (r • (1 : Matrix W W ℂ) - U * H * Uᴴ) * (U * u.inv * Uᴴ)
              = U * (r • (1 : Matrix V V ℂ) - H) * (Uᴴ * U) * u.inv * Uᴴ := by
                rw [← hstep]; simp only [Matrix.mul_assoc]
          _ = U * ((r • (1 : Matrix V V ℂ) - H) * u.inv) * Uᴴ := by
                rw [hUV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U * (1 : Matrix V V ℂ) * Uᴴ := by rw [hu']
          _ = 1 := by rw [Matrix.mul_one, hVU]
      have h2 : (U * u.inv * Uᴴ) * (r • (1 : Matrix W W ℂ) - U * H * Uᴴ) = 1 := by
        have hu' : u.inv * (r • (1 : Matrix V V ℂ) - H) = 1 := by
          rw [← hu]; exact u.inv_val
        calc
          (U * u.inv * Uᴴ) * (r • (1 : Matrix W W ℂ) - U * H * Uᴴ)
              = U * u.inv * (Uᴴ * U) * (r • (1 : Matrix V V ℂ) - H) * Uᴴ := by
                rw [← hstep]; simp only [Matrix.mul_assoc]
          _ = U * (u.inv * (r • (1 : Matrix V V ℂ) - H)) * Uᴴ := by
                rw [hUV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U * (1 : Matrix V V ℂ) * Uᴴ := by rw [hu']
          _ = 1 := by rw [Matrix.mul_one, hVU]
      exact ⟨⟨r • 1 - U * H * Uᴴ, U * u.inv * Uᴴ, h1, h2⟩, rfl⟩
  rw [groundStateEnergy, groundStateEnergy, hspec]

end GroundStateEnergy

section GeneralSymmetryStructures

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Structure constants `X^{i,j}_k` of a finite-dimensional algebra `X` with respect to a basis
`b : Module.Basis ι ℂ X`, characterized by `b i * b j = ∑ k, structureConstants b i j k • b k`. -/
noncomputable def structureConstants {X : Type*} [Ring X] [Algebra ℂ X] {ι : Type*}
    (b : Module.Basis ι ℂ X) (i j k : ι) : ℂ :=
  b.repr (b i * b j) k

/-- Coordinate characterization of `structureConstants`. -/
theorem structureConstants_eq {X : Type*} [Ring X] [Algebra ℂ X] {ι : Type*}
    (b : Module.Basis ι ℂ X) (i j k : ι) :
    structureConstants b i j k = b.repr (b i * b j) k := by
  rfl

/-- Expansion of a product of basis elements in terms of `structureConstants`. -/
theorem basis_mul_eq_sum_structureConstants {X : Type*} [Ring X] [Algebra ℂ X]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ X) (i j : ι) :
    b i * b j = ∑ k : ι, structureConstants b i j k • b k := by
  simp [structureConstants]

/-- The left regular representation matrix `ĥ` of `h = ∑ i, h_i b_i` in the basis `b`,
with `(k, j)` entry `∑ i, h i * structureConstants b i j k` (Eq. (125) of `main.tex`). -/
noncomputable def regularMatrix {X : Type*} [Ring X] [Algebra ℂ X] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ X) (h : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun k j => ∑ i : ι, h i * structureConstants b i j k

@[simp]
theorem regularMatrix_apply {X : Type*} [Ring X] [Algebra ℂ X] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ X) (h : ι → ℂ) (k j : ι) :
    regularMatrix b h k j = ∑ i : ι, h i * structureConstants b i j k := by
  rfl

/-- An orthonormal block-diagonal decomposition of `EuclideanSpace ℂ V` for a *-subalgebra
`X : StarSubalgebra ℂ (Matrix V V ℂ)`:
`ℂ^V ≃ₗᵢ ⨁_{λ : Λ} (ℂ^{Q λ} ⊗ ℂ^{P λ})`
in which every `A ∈ X` acts block-diagonally on the `Q λ` register and trivially on the
multiplicity register `P λ` (Section 3, Eq. (102) of `main.tex`). -/
structure BlockDiagBasis (X : StarSubalgebra ℂ (Matrix V V ℂ)) where
  /-- Index type for the irreducible sectors `λ`. -/
  Irrep : Type
  /-- Finiteness of `Irrep`. -/
  [fintypeIrrep : Fintype Irrep]
  /-- Decidable equality on `Irrep`. -/
  [decEqIrrep : DecidableEq Irrep]
  /-- Internal basis index type `Q λ` of sector `λ`. -/
  Internal : Irrep → Type
  /-- Finiteness of each `Internal l`. -/
  [fintypeInternal : ∀ l, Fintype (Internal l)]
  /-- Decidable equality on each `Internal l`. -/
  [decEqInternal : ∀ l, DecidableEq (Internal l)]
  /-- Nonemptiness of each `Internal l`. -/
  [nonemptyInternal : ∀ l, Nonempty (Internal l)]
  /-- Multiplicity basis index type `P λ` of sector `λ`. -/
  Mult : Irrep → Type
  /-- Finiteness of each `Mult l`. -/
  [fintypeMult : ∀ l, Fintype (Mult l)]
  /-- Decidable equality on each `Mult l`. -/
  [decEqMult : ∀ l, DecidableEq (Mult l)]
  /-- Nonemptiness of each `Mult l`. -/
  [nonemptyMult : ∀ l, Nonempty (Mult l)]
  /-- Orthonormal block-diagonal basis `|λ, q_λ, p_λ⟩` of `EuclideanSpace ℂ V`. -/
  basis : OrthonormalBasis (Σ l : Irrep, Internal l × Mult l) ℂ (EuclideanSpace ℂ V)
  /-- Reduced block matrix `F(A, λ)` acting on `Internal l` for each `A ∈ X`. -/
  block : X → (l : Irrep) → Matrix (Internal l) (Internal l) ℂ
  /-- Every `A ∈ X` acts block-diagonally across `λ` and trivially on `Mult l`. -/
  matrix_elem : ∀ (A : X) (l l' : Irrep) (q : Internal l) (p : Mult l)
      (q' : Internal l') (p' : Mult l'),
      ⟪basis ⟨l, q, p⟩, (A : Matrix V V ℂ).toEuclideanLin (basis ⟨l', q', p'⟩)⟫_ℂ =
        if h : l = l' then
          if p = h ▸ p' then block A l q (h ▸ q') else 0
        else 0

instance BlockDiagBasis.instFintypeIrrep {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) : Fintype B.Irrep := B.fintypeIrrep

instance BlockDiagBasis.instDecidableEqIrrep {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) : DecidableEq B.Irrep := B.decEqIrrep

instance BlockDiagBasis.instFintypeInternal {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) (l : B.Irrep) : Fintype (B.Internal l) := B.fintypeInternal l

instance BlockDiagBasis.instDecidableEqInternal {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) (l : B.Irrep) : DecidableEq (B.Internal l) := B.decEqInternal l

instance BlockDiagBasis.instNonemptyInternal {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) (l : B.Irrep) : Nonempty (B.Internal l) := B.nonemptyInternal l

instance BlockDiagBasis.instFintypeMult {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) (l : B.Irrep) : Fintype (B.Mult l) := B.fintypeMult l

instance BlockDiagBasis.instDecidableEqMult {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) (l : B.Irrep) : DecidableEq (B.Mult l) := B.decEqMult l

instance BlockDiagBasis.instNonemptyMult {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) (l : B.Irrep) : Nonempty (B.Mult l) := B.nonemptyMult l

/-- Number of sectors `n_λ` in a block-diagonal basis. -/
def BlockDiagBasis.numIrreps {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) : ℕ :=
  Fintype.card B.Irrep

/-- `B.numIrreps` equals the cardinality of `B.Irrep`. -/
theorem BlockDiagBasis.numIrreps_eq {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) :
    B.numIrreps = Fintype.card B.Irrep := by
  rfl

/-- Maximum sector dimension `n_q = max_λ |Q_λ|` in a block-diagonal basis. -/
def BlockDiagBasis.maxIrrepDim {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) : ℕ :=
  Finset.univ.sup fun l : B.Irrep => Fintype.card (B.Internal l)

/-- `B.maxIrrepDim` equals the supremum of sector dimensions. -/
theorem BlockDiagBasis.maxIrrepDim_eq {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) :
    B.maxIrrepDim = Finset.univ.sup fun l : B.Irrep => Fintype.card (B.Internal l) := by
  rfl

/-- Dimension of sector `l` is bounded by `B.maxIrrepDim`. -/
theorem BlockDiagBasis.card_internal_le_maxIrrepDim
    {X : StarSubalgebra ℂ (Matrix V V ℂ)} (B : BlockDiagBasis X) (l : B.Irrep) :
    Fintype.card (B.Internal l) ≤ B.maxIrrepDim :=
  Finset.le_sup (f := fun l : B.Irrep => Fintype.card (B.Internal l)) (Finset.mem_univ l)

/-- Equation (102) (`eq:mat_el_def`): For any fixed multiplicity label `p₀ : B.Mult l`,
the reduced block entry equals `⟨λ, q, p₀ | A | λ, q', p₀⟩`. -/
theorem BlockDiagBasis.block_eq_inner {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) (A : X) (l : B.Irrep) (q q' : B.Internal l) (p₀ : B.Mult l) :
    B.block A l q q' =
      ⟪B.basis ⟨l, q, p₀⟩, (A : Matrix V V ℂ).toEuclideanLin (B.basis ⟨l, q', p₀⟩)⟫_ℂ := by
  simpa using (B.matrix_elem A l l q p₀ q' p₀).symm

/-- Embed a state `ψ : EuclideanSpace ℂ (B.Internal l)` into `EuclideanSpace ℂ V` in sector `l`
and multiplicity slot `p : B.Mult l`, producing `|l, ψ, p⟩`. -/
noncomputable def BlockDiagBasis.embedState {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) (l : B.Irrep) (p : B.Mult l)
    (ψ : EuclideanSpace ℂ (B.Internal l)) : EuclideanSpace ℂ V :=
  ∑ q : B.Internal l, ψ.ofLp q • B.basis ⟨l, q, p⟩

/-- Basis expansion of `B.embedState`. -/
theorem BlockDiagBasis.embedState_eq_sum {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) (l : B.Irrep) (p : B.Mult l)
    (ψ : EuclideanSpace ℂ (B.Internal l)) :
    B.embedState l p ψ = ∑ q : B.Internal l, ψ.ofLp q • B.basis ⟨l, q, p⟩ := by
  rfl

/-- Embedding preserves norm: `‖|l, ψ, p⟩‖ = ‖ψ‖`. -/
theorem BlockDiagBasis.norm_embedState {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) (l : B.Irrep) (p : B.Mult l)
    (ψ : EuclideanSpace ℂ (B.Internal l)) :
    ‖B.embedState l p ψ‖ = ‖ψ‖ := by
  have hsq : ‖B.embedState l p ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have hsub : Orthonormal ℂ (fun q : B.Internal l => B.basis ⟨l, q, p⟩) := by
      refine ⟨fun q => B.basis.orthonormal.1 ⟨l, q, p⟩, fun q₁ q₂ hq => ?_⟩
      exact B.basis.orthonormal.2 fun h => hq (by cases h; rfl)
    have hinner : ∀ q₁ q₂ : B.Internal l,
        ⟪B.basis ⟨l, q₁, p⟩, B.basis ⟨l, q₂, p⟩⟫_ℂ = if q₁ = q₂ then 1 else 0 := by
      intro q₁ q₂
      by_cases hq : q₁ = q₂
      · subst hq
        simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, hsub.1 q₁]
        simp
      · simp only [hq, ↓reduceIte]
        exact hsub.2 hq
    have hself : ⟪B.embedState l p ψ, B.embedState l p ψ⟫_ℂ =
        ∑ q : B.Internal l, ((‖ψ.ofLp q‖ ^ 2 : ℝ) : ℂ) := by
      rw [BlockDiagBasis.embedState, sum_inner]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [inner_sum]
      simp_rw [inner_smul_left, inner_smul_right, hinner]
      rw [Finset.sum_eq_single q₁]
      · simp only [↓reduceIte, mul_one, Complex.conj_mul', Complex.ofReal_pow]
      · intro q₂ _ hq
        simp [Ne.symm hq]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hre := congrArg Complex.re hself
    rw [inner_self_eq_norm_sq_to_K, Complex.re_sum] at hre
    simp only [Complex.ofReal_re, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] at hre
    rw [hre, EuclideanSpace.norm_sq_eq]
  nlinarith [norm_nonneg (B.embedState l p ψ), norm_nonneg ψ]

/-- Equation (145) of `main.tex`: Given basis elements `A : ι → X` and coefficients `h : ι → ℂ`,
the reduced block Hamiltonian in sector `l` is `ĥ^l = ∑ i, h_i F^{i, l}`. -/
noncomputable def BlockDiagBasis.blockSum {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) {ι : Type*} [Fintype ι]
    (A : ι → X) (h : ι → ℂ) (l : B.Irrep) :
    Matrix (B.Internal l) (B.Internal l) ℂ :=
  ∑ i : ι, h i • B.block (A i) l

/-- Sum formula for `B.blockSum`. -/
theorem BlockDiagBasis.blockSum_eq_sum {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) {ι : Type*} [Fintype ι]
    (A : ι → X) (h : ι → ℂ) (l : B.Irrep) :
    B.blockSum A h l = ∑ i : ι, h i • B.block (A i) l := by
  rfl

/-- A *symmetry transform operator* `V_{STO}` (Section 3, Eq. (108) of `main.tex`) associated to a
block-diagonal basis `B` of `X`, embedding `EuclideanSpace ℂ V` isometrically into bitstring
registers `(Fin rΛ → Bool) × (Fin rQ → Bool) × (Fin rP → Bool)` via injective bitstring encodings
of `λ`, `q_λ`, and `p_λ`. -/
structure SymmetryTransformOperator {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    (B : BlockDiagBasis X) where
  /-- Number of qubits in the `λ` register. -/
  rIrrep : ℕ
  /-- Number of qubits in the `q` register. -/
  rInternal : ℕ
  /-- Number of qubits in the `p` register. -/
  rMult : ℕ
  /-- Injective bitstring encoding of irrep labels `λ`. -/
  encIrrep : B.Irrep ↪ (Fin rIrrep → Bool)
  /-- Injective bitstring encoding of internal basis labels `q_λ` for each `λ`. -/
  encInternal : (l : B.Irrep) → B.Internal l ↪ (Fin rInternal → Bool)
  /-- Injective bitstring encoding of multiplicity labels `p_λ` for each `λ`. -/
  encMult : (l : B.Irrep) → B.Mult l ↪ (Fin rMult → Bool)

/-- The combined `(λ, q)` qubit register type of a symmetry transform operator. -/
abbrev SymmetryTransformOperator.LQReg {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    {B : BlockDiagBasis X} (S : SymmetryTransformOperator B) : Type :=
  (Fin S.rIrrep → Bool) × (Fin S.rInternal → Bool)

/-- The `p` qubit register type of a symmetry transform operator. -/
abbrev SymmetryTransformOperator.PReg {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    {B : BlockDiagBasis X} (S : SymmetryTransformOperator B) : Type :=
  Fin S.rMult → Bool

/-- Explicit isometry matrix `V_{STO} : Matrix (LQReg × PReg) V ℂ` satisfying
`V_{STO} |λ, q_λ, p_λ⟩ = |enc(λ), enc(q_λ), enc(p_λ)⟩` (Eq. (108)). -/
noncomputable def SymmetryTransformOperator.matrix {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    {B : BlockDiagBasis X} (S : SymmetryTransformOperator B) :
    Matrix (S.LQReg × S.PReg) V ℂ :=
  Matrix.of fun r v =>
    ∑ x : Σ l : B.Irrep, B.Internal l × B.Mult l,
      if r = ((S.encIrrep x.1, S.encInternal x.1 x.2.1), S.encMult x.1 x.2.2) then
        star ((B.basis x).ofLp v)
      else 0

/-- Entry formula for `S.matrix`. -/
theorem SymmetryTransformOperator.matrix_apply {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    {B : BlockDiagBasis X} (S : SymmetryTransformOperator B) (r : S.LQReg × S.PReg) (v : V) :
    S.matrix r v =
      ∑ x : Σ l : B.Irrep, B.Internal l × B.Mult l,
        if r = ((S.encIrrep x.1, S.encInternal x.1 x.2.1), S.encMult x.1 x.2.2) then
          star ((B.basis x).ofLp v)
        else 0 := by
  rfl

/-- The block-projected operator `Ã_{p_0}` on the `(λ, q)` register corresponding to `A ∈ X`
(Section 3, Theorem 3 proof, L188). -/
noncomputable def SymmetryTransformOperator.projectedOp {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    {B : BlockDiagBasis X} (S : SymmetryTransformOperator B) (A : X) :
    Matrix S.LQReg S.LQReg ℂ :=
  Matrix.of fun r r' =>
    ∑ l : B.Irrep, ∑ q : B.Internal l, ∑ q' : B.Internal l,
      if r = (S.encIrrep l, S.encInternal l q) ∧ r' = (S.encIrrep l, S.encInternal l q') then
        B.block A l q q'
      else 0

/-- Entry formula for `S.projectedOp`. -/
theorem SymmetryTransformOperator.projectedOp_apply {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    {B : BlockDiagBasis X} (S : SymmetryTransformOperator B) (A : X) (r r' : S.LQReg) :
    S.projectedOp A r r' =
      ∑ l : B.Irrep, ∑ q : B.Internal l, ∑ q' : B.Internal l,
        if r = (S.encIrrep l, S.encInternal l q) ∧ r' = (S.encIrrep l, S.encInternal l q') then
          B.block A l q q'
        else 0 := by
  rfl

omit [DecidableEq V] in
/-- Equation (182) (`eq:single_loss`): Expected value `ℓ(ρ) = Tr(O U ρ Uᴴ)` of observable `O`
after evolving state `ρ` under unitary `U`. -/
def equivariantExpectation (O U ρ : Matrix V V ℂ) : ℂ :=
  (O * U * ρ * Uᴴ).trace

omit [DecidableEq V] in
/-- Trace formula for `equivariantExpectation`. -/
theorem equivariantExpectation_eq (O U ρ : Matrix V V ℂ) :
    equivariantExpectation O U ρ = (O * U * ρ * Uᴴ).trace := by
  rfl

/-- Equation (194): Reduced state `ρ̃ = Tr_p(V_{STO} ρ V_{STO}ᴴ)` on the `(λ, q)` register. -/
noncomputable def SymmetryTransformOperator.reducedState {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    {B : BlockDiagBasis X} (S : SymmetryTransformOperator B) (ρ : Matrix V V ℂ) :
    Matrix S.LQReg S.LQReg ℂ :=
  partialTraceRight (S.matrix * ρ * S.matrixᴴ)

/-- Partial-trace formula for `S.reducedState`. -/
theorem SymmetryTransformOperator.reducedState_eq {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    {B : BlockDiagBasis X} (S : SymmetryTransformOperator B) (ρ : Matrix V V ℂ) :
    S.reducedState ρ = partialTraceRight (S.matrix * ρ * S.matrixᴴ) := by
  rfl

/-- Equation (190): Heisenberg-evolved block operator `M_{p_0} = Ũ_{p_0}ᴴ Õ_{p_0} Ũ_{p_0}` on
the `(λ, q)` register. -/
noncomputable def SymmetryTransformOperator.heisenbergOp {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    {B : BlockDiagBasis X} (S : SymmetryTransformOperator B) (O U : X) :
    Matrix S.LQReg S.LQReg ℂ :=
  (S.projectedOp U)ᴴ * S.projectedOp O * S.projectedOp U

/-- Matrix product formula for `S.heisenbergOp`. -/
theorem SymmetryTransformOperator.heisenbergOp_eq {X : StarSubalgebra ℂ (Matrix V V ℂ)}
    {B : BlockDiagBasis X} (S : SymmetryTransformOperator B) (O U : X) :
    S.heisenbergOp O U = (S.projectedOp U)ᴴ * S.projectedOp O * S.projectedOp U := by
  rfl

end GeneralSymmetryStructures

end Papers.arxiv_2211_16998
