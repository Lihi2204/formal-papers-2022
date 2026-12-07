module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Ben Geloun, Sanjaye Ramgoolam,
   "Kronecker coefficients from algebras of bi-partite ribbon graphs", arXiv:2211.02544 (v2),
   https://arxiv.org/abs/2211.02544, DOI: https://doi.org/10.1140/epjs/s11734-023-00850-4.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02544.RibbonAlgebra
public import Papers.arxiv_2211_02544.RibbonCounting
public import Papers.arxiv_2211_02544.SpectralProjection
public import TauCeti.Algebra.Module.ZLattice.RationalSubspace
public import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Existence

import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Hermite Normal Forms and Kronecker Coefficient Sub-Lattices

This module formalizes the Hermite Normal Form (HNF) lattice interpretation of the integer null
spaces arising from the bi-partite ribbon graph algebra $\mathcal{K}(n)$ (`arXiv:2211.02544v2`,
Section 4, under standard Lean axioms).

## Main declarations

* `Papers.arxiv_2211_02544.finrank_ker_mulVecLin_rat_eq_complex`,
  `finrank_ker_mulVecLin_int_eq_complex`, `span_complex_ker_mulVecLin_int`: rank and complex-span
  invariance between integer, rational, and complex kernels of an integer matrix.
* `kroneckerSqLattice`, `kroneckerSqRatSubspace`, `isoClassEquivFin`, `stackedMatrixIntFin`,
  `kroneckerSqLatticeFin`, `finrank_kroneckerSqLattice`, `finrank_kroneckerSqLatticeFin`,
  `span_orbitElem_kroneckerSqLattice`, `exists_hnf_decomposition_stackedMatrixTranspose`,
  `theorem_C2_hnf_sublattice`: Theorem 1 (`theo:C2`), realizing $g(R_0, R_1, R_2)^2$ as the rank
  of the integer null-vector sublattice of $\mathcal{L}_{R_0, R_1, R_2}$ with canonical HNF basis
  and genuine `IsZLattice ℝ` realization.
* `sInvMatrixInt`, `toMatrix_orbitBasis_SInvK`, `stackedPlusMatrixInt`, `stackedMinusMatrixInt`,
  `fourierBlockPlusEquivKerStackedPlus`, `fourierBlockMinusEquivKerStackedMinus`,
  `finrank_ker_stackedPlusMatrixInt_complex`, `finrank_ker_stackedMinusMatrixInt_complex`:
  integer matrix representation of $S$ and the augmented integer systems
  $[\mathcal{L}_R; S \mp I]$.
* `kroneckerPlusLattice`, `kroneckerMinusLattice`, `kroneckerPlusLatticeFin`,
  `kroneckerMinusLatticeFin`, `kroneckerLinearLatticeFin`, `theorem_addLatt_three_sublattices`:
  Theorem 2 (`addLatt`), constructing three explicit HNF sublattices of
  $\mathbb{Z}^{|\mathrm{Rib}(n)|}$ (with genuine `IsZLattice ℝ` realizations) of dimensions
  $C(C+1)/2$, $C(C-1)/2$, and $C$.

## Source correspondence

* Section 4 (`HNF-algo`), Theorem 1 (`theo:C2`), and Theorem 2 (`addLatt`) of
  `arXiv:2211.02544v2`.
-/

public section

namespace Papers.arxiv_2211_02544

open scoped Matrix RibbonAlgebra
open TauCeti

noncomputable section

/-! ### 1. Integer, rational, and complex kernel rank invariance -/

private theorem intCast_mulVec_eq_zero {m ι : Type*} [Fintype ι] (A : Matrix m ι ℤ)
    {z : ι → ℤ} (hz : A *ᵥ z = 0) :
    A.map (Int.cast (R := ℂ)) *ᵥ (fun i ↦ (z i : ℂ)) = 0 := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
  have hr : ∑ i : ι, A r i * z i = 0 := congrFun hz r
  calc ∑ i : ι, (A r i : ℂ) * (z i : ℂ)
      = ((∑ i : ι, A r i * z i : ℤ) : ℂ) := by push_cast; rfl
    _ = ((0 : ℤ) : ℂ) := by rw [hr]
    _ = 0 := Int.cast_zero

private theorem span_complex_intCast_basis_ker {m ι : Type*} [Fintype ι] (A : Matrix m ι ℤ) :
    let V := LinearMap.ker (A.map (Int.cast (R := ℚ))).mulVecLin
    let b := Module.finBasis ℤ V.intPoints
    Submodule.span ℂ (Set.range fun k j ↦ ((b k : ι → ℤ) j : ℂ)) =
      LinearMap.ker (A.map (Int.cast (R := ℂ))).mulVecLin := by
  intro V b
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hzk : (b k : ι → ℤ) ∈ LinearMap.ker A.mulVecLin := by
      rw [← Matrix.intPoints_ker_mulVecLin A]
      exact (b k).2
    exact intCast_mulVec_eq_zero A (LinearMap.mem_ker.mp hzk)
  · intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have hq_mem : ∀ q ∈ V,
        (fun i ↦ (q i : ℂ)) ∈ Submodule.span ℂ (Set.range fun k j ↦ ((b k : ι → ℤ) j : ℂ)) := by
      intro q hq
      rw [← Submodule.span_intCast_basis_intPoints b] at hq
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
      · rintro _ ⟨k, rfl⟩
        exact Submodule.subset_span ⟨k, funext fun j ↦ by simp⟩
      · have hzero : (fun i : ι ↦ (((0 : ι → ℚ) i : ℚ) : ℂ)) = 0 := funext fun _ ↦ Rat.cast_zero
        rw [hzero]
        exact Submodule.zero_mem _
      · intro x y _ _ hx hy
        have hadd :
            (fun i ↦ ((x + y) i : ℂ)) = (fun i ↦ (x i : ℂ)) + (fun i ↦ (y i : ℂ)) :=
          funext fun i ↦ by simp
        rw [hadd]
        exact Submodule.add_mem _ hx hy
      · intro c x _ hx
        have hsmul :
            (fun i ↦ ((c • x) i : ℂ)) = (c : ℂ) • (fun i ↦ (x i : ℂ)) :=
          funext fun i ↦ by simp
        rw [hsmul]
        exact Submodule.smul_mem _ _ hx
    let e := Module.Free.chooseBasis ℚ ℂ
    have hw_mem : ∀ α, (fun i ↦ e.repr (v i) α) ∈ V := by
      intro α
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext r
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
      have hsum :
          ∑ i : ι, (A r i : ℚ) * e.repr (v i) α =
            e.repr (∑ i : ι, (A r i : ℚ) • v i) α := by
        have hmap : e.repr (∑ i : ι, (A r i : ℚ) • v i) =
            ∑ i : ι, e.repr ((A r i : ℚ) • v i) :=
          map_sum e.repr.toLinearMap _ _
        rw [hmap, Finsupp.finsetSum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [e.repr.map_smul, Finsupp.smul_apply, smul_eq_mul]
      rw [hsum]
      have hzero_vec : ∑ i : ι, (A r i : ℚ) • v i = 0 := by
        have hr : (A.map (Int.cast (R := ℂ)) *ᵥ v) r = 0 := congrFun hv r
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hr
        simpa [Rat.smul_def] using hr
      rw [hzero_vec, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    let S := Finset.univ.biUnion fun i : ι ↦ (e.repr (v i)).support
    have hv_eq : v = ∑ α ∈ S, e α • fun i ↦ (e.repr (v i) α : ℂ) := by
      ext i
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      have hsub : (e.repr (v i)).support ⊆ S :=
        Finset.subset_biUnion_of_mem (fun j ↦ (e.repr (v j)).support) (Finset.mem_univ i)
      have hrepr : ∑ α ∈ (e.repr (v i)).support, e.repr (v i) α • e α = v i := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using e.linearCombination_repr (v i)
      calc v i
          = ∑ α ∈ (e.repr (v i)).support, e.repr (v i) α • e α := hrepr.symm
        _ = ∑ α ∈ S, e.repr (v i) α • e α := by
            refine Finset.sum_subset hsub fun α _ hnot ↦ ?_
            have h0 : e.repr (v i) α = 0 := Finsupp.notMem_support_iff.mp hnot
            rw [h0, zero_smul]
        _ = ∑ α ∈ S, e α * (e.repr (v i) α : ℂ) := by
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            rw [Rat.smul_def, mul_comm]
    rw [hv_eq]
    exact Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (hq_mem _ (hw_mem α))

/-- The complex kernel of an integer matrix is spanned over `ℂ` by its integer null vectors. -/
theorem span_complex_ker_mulVecLin_int {m ι : Type*} [Fintype ι] (A : Matrix m ι ℤ) :
    Submodule.span ℂ
        ((fun z : ι → ℤ ↦ fun i ↦ (z i : ℂ)) '' (LinearMap.ker A.mulVecLin : Set (ι → ℤ))) =
      LinearMap.ker (A.map (Int.cast (R := ℂ))).mulVecLin := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact intCast_mulVec_eq_zero A (LinearMap.mem_ker.mp hz)
  · rw [← span_complex_intCast_basis_ker A]
    refine Submodule.span_mono ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨(Module.finBasis ℤ
        (LinearMap.ker (A.map (Int.cast (R := ℚ))).mulVecLin).intPoints k : ι → ℤ), ?_, rfl⟩
    rw [SetLike.mem_coe, ← Matrix.intPoints_ker_mulVecLin A]
    exact (Module.finBasis ℤ
      (LinearMap.ker (A.map (Int.cast (R := ℚ))).mulVecLin).intPoints k).2

/-- The `ℤ`-rank of the integer kernel of an integer matrix equals the `ℂ`-dimension of its
complex kernel. -/
theorem finrank_ker_mulVecLin_int_eq_complex {m ι : Type*} [Fintype ι] (A : Matrix m ι ℤ) :
    Module.finrank ℤ (LinearMap.ker A.mulVecLin) =
      Module.finrank ℂ (LinearMap.ker (A.map (Int.cast (R := ℂ))).mulVecLin) := by
  let V := LinearMap.ker (A.map (Int.cast (R := ℚ))).mulVecLin
  let b := Module.finBasis ℤ V.intPoints
  have hspan := span_complex_intCast_basis_ker A
  have hli := Submodule.linearIndependent_intCast_basis_intPoints b ℂ
  have hdim : Module.finrank ℂ (LinearMap.ker (A.map (Int.cast (R := ℂ))).mulVecLin) =
      Module.finrank ℤ V.intPoints := by
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
  rw [hdim, Matrix.intPoints_ker_mulVecLin A]

/-- The `ℚ`-dimension of the rational kernel of an integer matrix equals the `ℂ`-dimension of its
complex kernel. -/
theorem finrank_ker_mulVecLin_rat_eq_complex {m ι : Type*} [Fintype ι] (A : Matrix m ι ℤ) :
    Module.finrank ℚ (LinearMap.ker (A.map (Int.cast (R := ℚ))).mulVecLin) =
      Module.finrank ℂ (LinearMap.ker (A.map (Int.cast (R := ℂ))).mulVecLin) := by
  rw [← Submodule.finrank_intPoints, Matrix.intPoints_ker_mulVecLin A,
    finrank_ker_mulVecLin_int_eq_complex A]

/-! ### 2. Theorem 1 (`theo:C2`): Integer null-vector lattice and HNF -/

/-- The integer null-vector sublattice of $\mathcal{L}_{R_0, R_1, R_2}$ in
$\mathbb{Z}^{\mathrm{IsoClass}(n)}$. -/
def kroneckerSqLattice (n kTil : ℕ)
    (R : Fin 3 → n.Partition) :
    Submodule ℤ (TauCeti.PermutationTriple.IsoClass n → ℤ) :=
  LinearMap.ker (stackedMatrixInt n kTil R).mulVecLin

theorem kroneckerSqLattice_def (n kTil : ℕ)
    (R : Fin 3 → n.Partition) :
    kroneckerSqLattice n kTil R = LinearMap.ker (stackedMatrixInt n kTil R).mulVecLin := by
  rfl

@[simp]
theorem mem_kroneckerSqLattice_iff {n kTil : ℕ}
    {R : Fin 3 → n.Partition} {v : TauCeti.PermutationTriple.IsoClass n → ℤ} :
    v ∈ kroneckerSqLattice n kTil R ↔ stackedMatrixInt n kTil R *ᵥ v = 0 := by
  rw [kroneckerSqLattice_def, LinearMap.mem_ker, Matrix.mulVecLin_apply]

/-- The rational nullspace of $\mathcal{L}_{R_0, R_1, R_2}$ in
$\mathbb{Q}^{\mathrm{IsoClass}(n)}$, providing a genuine `IsZLattice ℝ` realization via
`Submodule.intLattice`. -/
def kroneckerSqRatSubspace (n kTil : ℕ)
    (R : Fin 3 → n.Partition) :
    Submodule ℚ (TauCeti.PermutationTriple.IsoClass n → ℚ) :=
  LinearMap.ker ((stackedMatrixInt n kTil R).map (Int.cast (R := ℚ))).mulVecLin

theorem kroneckerSqRatSubspace_def (n kTil : ℕ)
    (R : Fin 3 → n.Partition) :
    kroneckerSqRatSubspace n kTil R =
      LinearMap.ker ((stackedMatrixInt n kTil R).map (Int.cast (R := ℚ))).mulVecLin := by
  rfl

@[simp]
theorem mem_kroneckerSqRatSubspace_iff {n kTil : ℕ}
    {R : Fin 3 → n.Partition} {v : TauCeti.PermutationTriple.IsoClass n → ℚ} :
    v ∈ kroneckerSqRatSubspace n kTil R ↔
      (stackedMatrixInt n kTil R).map (Int.cast (R := ℚ)) *ᵥ v = 0 := by
  rw [kroneckerSqRatSubspace_def, LinearMap.mem_ker, Matrix.mulVecLin_apply]

theorem intPoints_kroneckerSqRatSubspace (n kTil : ℕ)
    (R : Fin 3 → n.Partition) :
    (kroneckerSqRatSubspace n kTil R).intPoints = kroneckerSqLattice n kTil R :=
  Matrix.intPoints_ker_mulVecLin (stackedMatrixInt n kTil R)

/-- Explicit indexing of degree-`n` bipartite ribbon graph isomorphism classes by
`Fin (ribCount n)`. -/
def isoClassEquivFin (n : ℕ) :
    TauCeti.PermutationTriple.IsoClass n ≃ Fin (ribCount n) :=
  Fintype.equivFinOfCardEq (by rw [ribCount_def, Nat.card_eq_fintype_card])

theorem isoClassEquivFin_def (n : ℕ) :
    isoClassEquivFin n =
      Fintype.equivFinOfCardEq (by rw [ribCount_def, Nat.card_eq_fintype_card]) := by
  rfl

/-- Number of rows of the stacked integer matrix $\mathcal{L}_{R_0, R_1, R_2}$. -/
def stackedRowCount (n kTil : ℕ) : ℕ :=
  Fintype.card ((Fin 3 × CycleLengthIndex n kTil) × TauCeti.PermutationTriple.IsoClass n)

theorem stackedRowCount_def (n kTil : ℕ) :
    stackedRowCount n kTil =
      Fintype.card
        ((Fin 3 × CycleLengthIndex n kTil) × TauCeti.PermutationTriple.IsoClass n) := by
  rfl

/-- Explicit row indexing of `stackedMatrixInt n kTil R` by `Fin (stackedRowCount n kTil)`. -/
def stackedRowEquivFin (n kTil : ℕ) :
    ((Fin 3 × CycleLengthIndex n kTil) × TauCeti.PermutationTriple.IsoClass n) ≃
      Fin (stackedRowCount n kTil) :=
  Fintype.equivFinOfCardEq (stackedRowCount_def n kTil).symm

theorem stackedRowEquivFin_def (n kTil : ℕ) :
    stackedRowEquivFin n kTil = Fintype.equivFinOfCardEq (stackedRowCount_def n kTil).symm := by
  rfl

/-- Coordinate transport $\mathbb{Z}^{\mathrm{IsoClass}(n)} \simeq_{\mathbb{Z}}
\mathbb{Z}^{|\mathrm{Rib}(n)|}$ induced by `isoClassEquivFin n`. -/
def piIsoClassEquivFin (n : ℕ) :
    (TauCeti.PermutationTriple.IsoClass n → ℤ) ≃ₗ[ℤ] (Fin (ribCount n) → ℤ) :=
  LinearEquiv.piCongrLeft' ℤ (fun _ ↦ ℤ) (isoClassEquivFin n)

theorem piIsoClassEquivFin_def (n : ℕ) :
    piIsoClassEquivFin n = LinearEquiv.piCongrLeft' ℤ (fun _ ↦ ℤ) (isoClassEquivFin n) := by
  rfl

@[simp]
theorem piIsoClassEquivFin_apply (n : ℕ)
    (v : TauCeti.PermutationTriple.IsoClass n → ℤ) (j : Fin (ribCount n)) :
    piIsoClassEquivFin n v j = v ((isoClassEquivFin n).symm j) := by
  rfl

@[simp]
theorem piIsoClassEquivFin_symm_apply (n : ℕ)
    (w : Fin (ribCount n) → ℤ) (r : TauCeti.PermutationTriple.IsoClass n) :
    (piIsoClassEquivFin n).symm w r = w (isoClassEquivFin n r) := by
  simp [piIsoClassEquivFin]

/-- Rational coordinate transport $\mathbb{Q}^{\mathrm{IsoClass}(n)} \simeq_{\mathbb{Q}}
\mathbb{Q}^{|\mathrm{Rib}(n)|}$ induced by `isoClassEquivFin n`. -/
def piIsoClassEquivFinRat (n : ℕ) :
    (TauCeti.PermutationTriple.IsoClass n → ℚ) ≃ₗ[ℚ] (Fin (ribCount n) → ℚ) :=
  LinearEquiv.piCongrLeft' ℚ (fun _ ↦ ℚ) (isoClassEquivFin n)

theorem piIsoClassEquivFinRat_def (n : ℕ) :
    piIsoClassEquivFinRat n = LinearEquiv.piCongrLeft' ℚ (fun _ ↦ ℚ) (isoClassEquivFin n) := by
  rfl

@[simp]
theorem piIsoClassEquivFinRat_apply (n : ℕ)
    (v : TauCeti.PermutationTriple.IsoClass n → ℚ) (j : Fin (ribCount n)) :
    piIsoClassEquivFinRat n v j = v ((isoClassEquivFin n).symm j) := by
  rfl

@[simp]
theorem piIsoClassEquivFinRat_symm_apply (n : ℕ)
    (w : Fin (ribCount n) → ℚ) (r : TauCeti.PermutationTriple.IsoClass n) :
    (piIsoClassEquivFinRat n).symm w r = w (isoClassEquivFin n r) := by
  simp [piIsoClassEquivFinRat]

/-- The stacked integer matrix $\mathcal{L}_{R_0, R_1, R_2}$ indexed by finite `Fin` coordinates
for HNF decomposition. -/
def stackedMatrixIntFin (n kTil : ℕ)
    (R : Fin 3 → n.Partition) :
    Matrix (Fin (stackedRowCount n kTil)) (Fin (ribCount n)) ℤ :=
  (stackedMatrixInt n kTil R).submatrix
    (stackedRowEquivFin n kTil).symm (isoClassEquivFin n).symm

theorem stackedMatrixIntFin_def (n kTil : ℕ)
    (R : Fin 3 → n.Partition) :
    stackedMatrixIntFin n kTil R =
      (stackedMatrixInt n kTil R).submatrix
        (stackedRowEquivFin n kTil).symm (isoClassEquivFin n).symm := by
  rfl

@[simp]
theorem stackedMatrixIntFin_apply (n kTil : ℕ)
    (R : Fin 3 → n.Partition) (i : Fin (stackedRowCount n kTil)) (j : Fin (ribCount n)) :
    stackedMatrixIntFin n kTil R i j =
      stackedMatrixInt n kTil R ((stackedRowEquivFin n kTil).symm i)
        ((isoClassEquivFin n).symm j) := by
  rfl

/-- The integer null-vector sublattice of $\mathcal{L}_{R_0, R_1, R_2}$ transported to
$\mathbb{Z}^{|\mathrm{Rib}(n)|}$. -/
def kroneckerSqLatticeFin (n kTil : ℕ)
    (R : Fin 3 → n.Partition) : Submodule ℤ (Fin (ribCount n) → ℤ) :=
  Submodule.map (piIsoClassEquivFin n).toLinearMap (kroneckerSqLattice n kTil R)

theorem kroneckerSqLatticeFin_def (n kTil : ℕ)
    (R : Fin 3 → n.Partition) :
    kroneckerSqLatticeFin n kTil R =
      Submodule.map (piIsoClassEquivFin n).toLinearMap (kroneckerSqLattice n kTil R) := by
  rfl

theorem kroneckerSqLatticeFin_eq_ker_stackedMatrixIntFin (n kTil : ℕ)
    (R : Fin 3 → n.Partition) :
    kroneckerSqLatticeFin n kTil R = LinearMap.ker (stackedMatrixIntFin n kTil R).mulVecLin := by
  ext w
  rw [kroneckerSqLatticeFin_def, Submodule.mem_map, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [mem_kroneckerSqLattice_iff] at hv
    ext i
    simp only [Matrix.mulVec, dotProduct, LinearEquiv.coe_toLinearMap, piIsoClassEquivFin_apply,
      stackedMatrixIntFin_apply, Pi.zero_apply]
    rw [Equiv.sum_comp (isoClassEquivFin n).symm
      (fun r ↦ stackedMatrixInt n kTil R ((stackedRowEquivFin n kTil).symm i) r * v r)]
    exact congrFun hv ((stackedRowEquivFin n kTil).symm i)
  · intro hw
    refine ⟨(piIsoClassEquivFin n).symm w, ?_, (piIsoClassEquivFin n).apply_symm_apply w⟩
    rw [mem_kroneckerSqLattice_iff]
    ext p
    have hi := congrFun hw (stackedRowEquivFin n kTil p)
    simp only [Matrix.mulVec, dotProduct, stackedMatrixIntFin_apply, Equiv.symm_apply_apply,
      piIsoClassEquivFin_symm_apply, Pi.zero_apply] at hi ⊢
    rw [← Equiv.sum_comp (isoClassEquivFin n).symm
      (fun r ↦ stackedMatrixInt n kTil R p r * w (isoClassEquivFin n r))]
    simpa only [Equiv.apply_symm_apply] using hi

/-- The `ℤ`-rank of `kroneckerSqLattice n kTil R` equals $g(R_0, R_1, R_2)^2$. -/
theorem finrank_kroneckerSqLattice {n kTil : ℕ}
    (hkTil : kStar n ≤ kTil) (R : Fin 3 → n.Partition) :
    Module.finrank ℤ (kroneckerSqLattice n kTil R) =
      TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) ^ 2 := by
  rw [kroneckerSqLattice_def, finrank_ker_mulVecLin_int_eq_complex,
    finrank_ker_stackedMatrixInt_complex hkTil R]

/-- The `ℤ`-rank of `kroneckerSqLatticeFin n kTil R` equals $g(R_0, R_1, R_2)^2$. -/
theorem finrank_kroneckerSqLatticeFin {n kTil : ℕ}
    (hkTil : kStar n ≤ kTil) (R : Fin 3 → n.Partition) :
    Module.finrank ℤ (kroneckerSqLatticeFin n kTil R) =
      TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) ^ 2 := by
  rw [kroneckerSqLatticeFin_def,
    ← (Submodule.equivMapOfInjective (piIsoClassEquivFin n).toLinearMap
      (piIsoClassEquivFin n).injective (kroneckerSqLattice n kTil R)).finrank_eq,
    finrank_kroneckerSqLattice hkTil R]

theorem finrank_kroneckerSqRatSubspace_realSpan {n kTil : ℕ}
    (hkTil : kStar n ≤ kTil) (R : Fin 3 → n.Partition) :
    Module.finrank ℝ (kroneckerSqRatSubspace n kTil R).realSpan =
      TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) ^ 2 := by
  rw [Submodule.finrank_realSpan, ← Submodule.finrank_intPoints,
    intPoints_kroneckerSqRatSubspace, finrank_kroneckerSqLattice hkTil R]

/-- The complex span in $\mathcal{K}(n)$ of the integer null-vector lattice
`kroneckerSqLattice n kTil R` equals the Fourier block subspace
$V^{\mathrm{Rib}(n) : R_0, R_1, R_2}$. -/
theorem span_orbitElem_kroneckerSqLattice {n kTil : ℕ}
    (hkTil : kStar n ≤ kTil) (R : Fin 3 → n.Partition) :
    Submodule.span ℂ
        ((fun v : TauCeti.PermutationTriple.IsoClass n → ℤ ↦
          ∑ r : TauCeti.PermutationTriple.IsoClass n, (v r : ℂ) • orbitBasis n r) ''
          (kroneckerSqLattice n kTil R : Set (TauCeti.PermutationTriple.IsoClass n → ℤ))) =
      fourierBlock n R := by
  let φ : (TauCeti.PermutationTriple.IsoClass n → ℂ) ≃ₗ[ℂ] KAlgebra n :=
    (orbitBasis n).equivFun.symm
  have hφ_apply : ∀ c : TauCeti.PermutationTriple.IsoClass n → ℂ,
      φ c = ∑ r : TauCeti.PermutationTriple.IsoClass n, c r • orbitBasis n r := by
    intro c
    change (orbitBasis n).equivFun.symm c = _
    rw [Module.Basis.equivFun_symm_apply]
  have himg :
      (fun v : TauCeti.PermutationTriple.IsoClass n → ℤ ↦
          ∑ r : TauCeti.PermutationTriple.IsoClass n, (v r : ℂ) • orbitBasis n r) ''
        (kroneckerSqLattice n kTil R : Set (TauCeti.PermutationTriple.IsoClass n → ℤ)) =
      φ.toLinearMap '' ((fun z : TauCeti.PermutationTriple.IsoClass n → ℤ ↦ fun r ↦ (z r : ℂ)) ''
        (kroneckerSqLattice n kTil R : Set (TauCeti.PermutationTriple.IsoClass n → ℤ))) := by
    rw [← Set.image_comp]
    refine Set.image_congr fun v _ ↦ ?_
    exact (hφ_apply fun r ↦ (v r : ℂ)).symm
  rw [himg, ← Submodule.map_span φ.toLinearMap, kroneckerSqLattice_def,
    span_complex_ker_mulVecLin_int]
  ext x
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
    rw [mem_fourierBlock_iff_stackedMatrixInt_mulVec hkTil R]
    have hrepr : (fun r ↦ (orbitBasis n).repr (φ.toLinearMap c) r) = c := by
      ext r
      change (orbitBasis n).equivFun ((orbitBasis n).equivFun.symm c) r = c r
      rw [LinearEquiv.apply_symm_apply]
    rw [hrepr]
    exact hc
  · intro hx
    refine ⟨(orbitBasis n).equivFun x, ?_, (orbitBasis n).equivFun.symm_apply_apply x⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hfun : ((orbitBasis n).equivFun x : TauCeti.PermutationTriple.IsoClass n → ℂ) =
        fun r ↦ (orbitBasis n).repr x r :=
      funext fun r ↦ congrFun ((orbitBasis n).equivFun_apply x) r
    rw [hfun]
    exact (mem_fourierBlock_iff_stackedMatrixInt_mulVec hkTil R x).mp hx

/-- Unimodular Hermite Normal Form decomposition of the transposed stacked matrix
$A = X^T = \mathcal{L}_{R_0, R_1, R_2}^T$: there exists a unimodular integer matrix $U$ and an
HNF matrix $H$ such that $X^T U = [H \mid 0]$. -/
theorem exists_hnf_decomposition_stackedMatrixTranspose (n kTil : ℕ)
    (R : Fin 3 → n.Partition) :
    ∃ (k : ℕ) (H : Matrix (Fin (ribCount n)) (Fin k) ℤ)
      (U : Matrix.GeneralLinearGroup (Fin (stackedRowCount n kTil)) ℤ),
      Matrix.IsHermiteDecomposition (stackedMatrixIntFin n kTil R)ᵀ H U ↑U⁻¹ :=
  Matrix.exists_isHermiteDecomposition (stackedMatrixIntFin n kTil R)ᵀ

/-- **HNF Null-Vector Sub-Lattice Characterization** (`theo:C2`): for every triple of partitions
$(R_0, R_1, R_2)$ of $n$ and $\widetilde{k}_* \ge k_*(n)$, the integer null-vector sublattice of
$\mathcal{L}_{R_0, R_1, R_2}$ in $\mathbb{Z}^{|\mathrm{Rib}(n)|}$ has a canonical HNF basis whose
column range equals the sublattice, rank $g(R_0, R_1, R_2)^2$, a genuine `IsZLattice ℝ`
realization in its real span of dimension $g(R_0, R_1, R_2)^2$, and complex span equal to the
Fourier block $V^{\mathrm{Rib}(n) : R_0, R_1, R_2}$. -/
theorem theorem_C2_hnf_sublattice {n kTil : ℕ}
    (hkTil : kStar n ≤ kTil) (R : Fin 3 → n.Partition) :
    (kroneckerSqLatticeFin n kTil R).hermiteBasis.IsHermiteNormalForm ∧
      LinearMap.range (kroneckerSqLatticeFin n kTil R).hermiteBasis.mulVecLin =
        kroneckerSqLatticeFin n kTil R ∧
      Module.finrank ℤ (kroneckerSqLatticeFin n kTil R) =
        TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) ^ 2 ∧
      IsZLattice ℝ (kroneckerSqRatSubspace n kTil R).intLattice ∧
      Module.finrank ℝ (kroneckerSqRatSubspace n kTil R).realSpan =
        TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) ^ 2 ∧
      Submodule.span ℂ
          ((fun v : TauCeti.PermutationTriple.IsoClass n → ℤ ↦
            ∑ r : TauCeti.PermutationTriple.IsoClass n, (v r : ℂ) • orbitBasis n r) ''
            (kroneckerSqLattice n kTil R : Set (TauCeti.PermutationTriple.IsoClass n → ℤ))) =
        fourierBlock n R :=
  ⟨Submodule.isHermiteNormalForm_hermiteBasis _,
    Submodule.range_mulVecLin_hermiteBasis _,
    finrank_kroneckerSqLatticeFin hkTil R,
    Submodule.isZLattice_intLattice (kroneckerSqRatSubspace n kTil R),
    finrank_kroneckerSqRatSubspace_realSpan hkTil R,
    span_orbitElem_kroneckerSqLattice hkTil R⟩

/-! ### 3. Involution integer matrix $S$ and augmented systems $[\mathcal{L}_R; S \mp I]$ -/

/-- Integer matrix of the permutation-inversion involution $S$ in the geometric ribbon graph
basis $\{E_r\}$. -/
def sInvMatrixInt (n : ℕ) :
    Matrix (TauCeti.PermutationTriple.IsoClass n)
      (TauCeti.PermutationTriple.IsoClass n) ℤ :=
  fun s r ↦ if s = orbitConj r then 1 else 0

theorem sInvMatrixInt_def (n : ℕ) :
    sInvMatrixInt n = fun s r ↦ if s = orbitConj r then 1 else 0 := by
  rfl

@[simp]
theorem sInvMatrixInt_apply (n : ℕ) (s r : TauCeti.PermutationTriple.IsoClass n) :
    sInvMatrixInt n s r = if s = orbitConj r then 1 else 0 := by
  rfl

/-- The matrix of `SInvK n` in `orbitBasis n` equals `(sInvMatrixInt n).map Int.cast`. -/
theorem toMatrix_orbitBasis_SInvK (n : ℕ) :
    LinearMap.toMatrix (orbitBasis n) (orbitBasis n) (SInvK n) =
      (sInvMatrixInt n).map Int.cast := by
  ext s r
  rw [LinearMap.toMatrix_apply, Matrix.map_apply, sInvMatrixInt_apply, SInvK_orbitBasis,
    Module.Basis.repr_self_apply]
  by_cases h : s = orbitConj r
  · subst h; simp
  · have h' : orbitConj r ≠ s := Ne.symm h
    simp [h, h']

/-- The augmented stacked integer matrix $[\mathcal{L}_{R_0, R_1, R_2};\, S - I]$ cutting out the
$S = +1$ eigenspace within the Fourier block $R$. -/
def stackedPlusMatrixInt (n kTil : ℕ) (R : Fin 3 → n.Partition) :
    Matrix (((Fin 3 × CycleLengthIndex n kTil) × TauCeti.PermutationTriple.IsoClass n) ⊕
        TauCeti.PermutationTriple.IsoClass n)
      (TauCeti.PermutationTriple.IsoClass n) ℤ :=
  Matrix.of fun row r ↦
    match row with
    | Sum.inl p => stackedMatrixInt n kTil R p r
    | Sum.inr s => sInvMatrixInt n s r - if s = r then 1 else 0

theorem stackedPlusMatrixInt_def (n kTil : ℕ) (R : Fin 3 → n.Partition) :
    stackedPlusMatrixInt n kTil R =
      Matrix.of fun row r ↦
        match row with
        | Sum.inl p => stackedMatrixInt n kTil R p r
        | Sum.inr s => sInvMatrixInt n s r - if s = r then 1 else 0 := by
  rfl

@[simp]
theorem stackedPlusMatrixInt_apply_inl (n kTil : ℕ) (R : Fin 3 → n.Partition)
    (p : (Fin 3 × CycleLengthIndex n kTil) × TauCeti.PermutationTriple.IsoClass n)
    (r : TauCeti.PermutationTriple.IsoClass n) :
    stackedPlusMatrixInt n kTil R (Sum.inl p) r = stackedMatrixInt n kTil R p r := by
  rfl

@[simp]
theorem stackedPlusMatrixInt_apply_inr (n kTil : ℕ) (R : Fin 3 → n.Partition)
    (s r : TauCeti.PermutationTriple.IsoClass n) :
    stackedPlusMatrixInt n kTil R (Sum.inr s) r =
      sInvMatrixInt n s r - if s = r then 1 else 0 := by
  rfl

/-- The augmented stacked integer matrix $[\mathcal{L}_{R_0, R_1, R_2};\, S + I]$ cutting out the
$S = -1$ eigenspace within the Fourier block $R$. -/
def stackedMinusMatrixInt (n kTil : ℕ) (R : Fin 3 → n.Partition) :
    Matrix (((Fin 3 × CycleLengthIndex n kTil) × TauCeti.PermutationTriple.IsoClass n) ⊕
        TauCeti.PermutationTriple.IsoClass n)
      (TauCeti.PermutationTriple.IsoClass n) ℤ :=
  Matrix.of fun row r ↦
    match row with
    | Sum.inl p => stackedMatrixInt n kTil R p r
    | Sum.inr s => sInvMatrixInt n s r + if s = r then 1 else 0

theorem stackedMinusMatrixInt_def (n kTil : ℕ) (R : Fin 3 → n.Partition) :
    stackedMinusMatrixInt n kTil R =
      Matrix.of fun row r ↦
        match row with
        | Sum.inl p => stackedMatrixInt n kTil R p r
        | Sum.inr s => sInvMatrixInt n s r + if s = r then 1 else 0 := by
  rfl

@[simp]
theorem stackedMinusMatrixInt_apply_inl (n kTil : ℕ) (R : Fin 3 → n.Partition)
    (p : (Fin 3 × CycleLengthIndex n kTil) × TauCeti.PermutationTriple.IsoClass n)
    (r : TauCeti.PermutationTriple.IsoClass n) :
    stackedMinusMatrixInt n kTil R (Sum.inl p) r = stackedMatrixInt n kTil R p r := by
  rfl

@[simp]
theorem stackedMinusMatrixInt_apply_inr (n kTil : ℕ) (R : Fin 3 → n.Partition)
    (s r : TauCeti.PermutationTriple.IsoClass n) :
    stackedMinusMatrixInt n kTil R (Sum.inr s) r =
      sInvMatrixInt n s r + if s = r then 1 else 0 := by
  rfl

private theorem sInvMatrixInt_mulVec_repr {n : ℕ}
    (x : KAlgebra n) (s : TauCeti.PermutationTriple.IsoClass n) :
    ((sInvMatrixInt n).map (Int.cast (R := ℂ)) *ᵥ fun r ↦ (orbitBasis n).repr x r) s =
      (orbitBasis n).repr (SInvK n x) s := by
  have h := congrFun (LinearMap.toMatrix_mulVec_repr (orbitBasis n) (orbitBasis n) (SInvK n) x) s
  rw [toMatrix_orbitBasis_SInvK n] at h
  exact h

private theorem stackedPlusMatrixInt_mulVec_inr {n kTil : ℕ}
    (R : Fin 3 → n.Partition) (x : KAlgebra n) (s : TauCeti.PermutationTriple.IsoClass n) :
    ((stackedPlusMatrixInt n kTil R).map (Int.cast (R := ℂ)) *ᵥ
        fun r ↦ (orbitBasis n).repr x r) (Sum.inr s) =
      (orbitBasis n).repr (SInvK n x) s - (orbitBasis n).repr x s := by
  rw [← sInvMatrixInt_mulVec_repr x s]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, stackedPlusMatrixInt_apply_inr,
    Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single s]
  · simp
  · intro r _ hrs
    simp [Ne.symm hrs]
  · intro hnot
    exact (hnot (Finset.mem_univ s)).elim

private theorem stackedMinusMatrixInt_mulVec_inr {n kTil : ℕ}
    (R : Fin 3 → n.Partition) (x : KAlgebra n) (s : TauCeti.PermutationTriple.IsoClass n) :
    ((stackedMinusMatrixInt n kTil R).map (Int.cast (R := ℂ)) *ᵥ
        fun r ↦ (orbitBasis n).repr x r) (Sum.inr s) =
      (orbitBasis n).repr (SInvK n x) s + (orbitBasis n).repr x s := by
  rw [← sInvMatrixInt_mulVec_repr x s]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, stackedMinusMatrixInt_apply_inr,
    Int.cast_add, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single s]
  · simp
  · intro r _ hrs
    simp [Ne.symm hrs]
  · intro hnot
    exact (hnot (Finset.mem_univ s)).elim

/-- Coordinate kernel characterization of the $S = +1$ Fourier block subspace. -/
theorem mem_fourierBlockPlus_iff_stackedPlusMatrixInt_mulVec {n kTil : ℕ}
    (hkTil : kStar n ≤ kTil) (R : Fin 3 → n.Partition) (x : KAlgebra n) :
    x ∈ fourierBlockPlus n R ↔
      (stackedPlusMatrixInt n kTil R).map (Int.cast (R := ℂ)) *ᵥ
        (fun r ↦ (orbitBasis n).repr x r) = 0 := by
  rw [mem_fourierBlockPlus_iff, mem_fourierBlock_iff_stackedMatrixInt_mulVec hkTil R]
  constructor
  · rintro ⟨hxL, hxS⟩
    ext row
    cases row with
    | inl p =>
      simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, stackedPlusMatrixInt_apply_inl,
        Pi.zero_apply] using congrFun hxL p
    | inr s =>
      rw [Pi.zero_apply, stackedPlusMatrixInt_mulVec_inr R x s, hxS, sub_self]
  · intro hmul
    refine ⟨?_, ?_⟩
    · ext p
      simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, stackedPlusMatrixInt_apply_inl,
        Pi.zero_apply] using congrFun hmul (Sum.inl p)
    · apply (orbitBasis n).repr.injective
      ext s
      have hs := congrFun hmul (Sum.inr s)
      rw [Pi.zero_apply, stackedPlusMatrixInt_mulVec_inr R x s, sub_eq_zero] at hs
      exact hs

/-- Coordinate kernel characterization of the $S = -1$ Fourier block subspace. -/
theorem mem_fourierBlockMinus_iff_stackedMinusMatrixInt_mulVec {n kTil : ℕ}
    (hkTil : kStar n ≤ kTil) (R : Fin 3 → n.Partition) (x : KAlgebra n) :
    x ∈ fourierBlockMinus n R ↔
      (stackedMinusMatrixInt n kTil R).map (Int.cast (R := ℂ)) *ᵥ
        (fun r ↦ (orbitBasis n).repr x r) = 0 := by
  rw [mem_fourierBlockMinus_iff, mem_fourierBlock_iff_stackedMatrixInt_mulVec hkTil R]
  constructor
  · rintro ⟨hxL, hxS⟩
    ext row
    cases row with
    | inl p =>
      simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, stackedMinusMatrixInt_apply_inl,
        Pi.zero_apply] using congrFun hxL p
    | inr s =>
      have hneg : (orbitBasis n).repr (-x) = -((orbitBasis n).repr x) :=
        map_neg (orbitBasis n).repr.toLinearMap x
      rw [Pi.zero_apply, stackedMinusMatrixInt_mulVec_inr R x s, hxS, hneg,
        Finsupp.coe_neg, Pi.neg_apply, neg_add_cancel]
  · intro hmul
    refine ⟨?_, ?_⟩
    · ext p
      simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, stackedMinusMatrixInt_apply_inl,
        Pi.zero_apply] using congrFun hmul (Sum.inl p)
    · apply (orbitBasis n).repr.injective
      ext s
      have hs := congrFun hmul (Sum.inr s)
      have hneg : (orbitBasis n).repr (-x) = -((orbitBasis n).repr x) :=
        map_neg (orbitBasis n).repr.toLinearMap x
      rw [Pi.zero_apply, stackedMinusMatrixInt_mulVec_inr R x s, add_eq_zero_iff_eq_neg] at hs
      rw [hneg, Finsupp.coe_neg, Pi.neg_apply]
      exact hs

/-- Linear isomorphism between `fourierBlockPlus n R` and the complex kernel of
`stackedPlusMatrixInt n kTil R`. -/
def fourierBlockPlusEquivKerStackedPlus {n kTil : ℕ}
    (hkTil : kStar n ≤ kTil) (R : Fin 3 → n.Partition) :
    fourierBlockPlus n R ≃ₗ[ℂ]
      LinearMap.ker ((stackedPlusMatrixInt n kTil R).map (Int.cast (R := ℂ))).mulVecLin :=
  ((orbitBasis n).equivFun).ofSubmodules (fourierBlockPlus n R)
    (LinearMap.ker ((stackedPlusMatrixInt n kTil R).map (Int.cast (R := ℂ))).mulVecLin)
    (by
      ext v
      rw [Submodule.mem_map, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      have hfun (u : KAlgebra n) :
          (orbitBasis n).equivFun.toLinearMap u = fun r ↦ (orbitBasis n).repr u r :=
        funext fun r ↦ congrFun ((orbitBasis n).equivFun_apply u) r
      constructor
      · rintro ⟨x, hx, rfl⟩
        change _ *ᵥ ((orbitBasis n).equivFun.toLinearMap x) = 0
        rw [hfun x]
        exact (mem_fourierBlockPlus_iff_stackedPlusMatrixInt_mulVec hkTil R x).mp hx
      · intro hv
        refine ⟨(orbitBasis n).equivFun.symm v, ?_, (orbitBasis n).equivFun.apply_symm_apply v⟩
        rw [mem_fourierBlockPlus_iff_stackedPlusMatrixInt_mulVec hkTil R, ← hfun,
          LinearEquiv.coe_toLinearMap, (orbitBasis n).equivFun.apply_symm_apply v]
        exact hv)

/-- Linear isomorphism between `fourierBlockMinus n R` and the complex kernel of
`stackedMinusMatrixInt n kTil R`. -/
def fourierBlockMinusEquivKerStackedMinus {n kTil : ℕ}
    (hkTil : kStar n ≤ kTil) (R : Fin 3 → n.Partition) :
    fourierBlockMinus n R ≃ₗ[ℂ]
      LinearMap.ker ((stackedMinusMatrixInt n kTil R).map (Int.cast (R := ℂ))).mulVecLin :=
  ((orbitBasis n).equivFun).ofSubmodules (fourierBlockMinus n R)
    (LinearMap.ker ((stackedMinusMatrixInt n kTil R).map (Int.cast (R := ℂ))).mulVecLin)
    (by
      ext v
      rw [Submodule.mem_map, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      have hfun (u : KAlgebra n) :
          (orbitBasis n).equivFun.toLinearMap u = fun r ↦ (orbitBasis n).repr u r :=
        funext fun r ↦ congrFun ((orbitBasis n).equivFun_apply u) r
      constructor
      · rintro ⟨x, hx, rfl⟩
        change _ *ᵥ ((orbitBasis n).equivFun.toLinearMap x) = 0
        rw [hfun x]
        exact (mem_fourierBlockMinus_iff_stackedMinusMatrixInt_mulVec hkTil R x).mp hx
      · intro hv
        refine ⟨(orbitBasis n).equivFun.symm v, ?_, (orbitBasis n).equivFun.apply_symm_apply v⟩
        rw [mem_fourierBlockMinus_iff_stackedMinusMatrixInt_mulVec hkTil R, ← hfun,
          LinearEquiv.coe_toLinearMap, (orbitBasis n).equivFun.apply_symm_apply v]
        exact hv)

/-- The complex kernel of `stackedPlusMatrixInt n kTil R` has dimension $C(C+1)/2$. -/
theorem finrank_ker_stackedPlusMatrixInt_complex {n kTil : ℕ}
    (hkTil : kStar n ≤ kTil) (R : Fin 3 → n.Partition) :
    Module.finrank ℂ
        (LinearMap.ker ((stackedPlusMatrixInt n kTil R).map (Int.cast (R := ℂ))).mulVecLin) =
      TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) *
        (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) + 1) / 2 := by
  rw [← (fourierBlockPlusEquivKerStackedPlus hkTil R).finrank_eq, finrank_fourierBlockPlus]

/-- The complex kernel of `stackedMinusMatrixInt n kTil R` has dimension $C(C-1)/2$. -/
theorem finrank_ker_stackedMinusMatrixInt_complex {n kTil : ℕ}
    (hkTil : kStar n ≤ kTil) (R : Fin 3 → n.Partition) :
    Module.finrank ℂ
        (LinearMap.ker ((stackedMinusMatrixInt n kTil R).map (Int.cast (R := ℂ))).mulVecLin) =
      TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) *
        (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) - 1) / 2 := by
  rw [← (fourierBlockMinusEquivKerStackedMinus hkTil R).finrank_eq, finrank_fourierBlockMinus]

/-! ### 4. Theorem 2 (`addLatt`): Three constructible sub-lattices of dimensions
$C(C+1)/2$, $C(C-1)/2$, and $C$ -/

/-- The $S = +1$ integer null-vector sublattice in $\mathbb{Z}^{\mathrm{IsoClass}(n)}$. -/
def kroneckerPlusLattice (n kTil : ℕ)
    (R : Fin 3 → n.Partition) :
    Submodule ℤ (TauCeti.PermutationTriple.IsoClass n → ℤ) :=
  LinearMap.ker (stackedPlusMatrixInt n kTil R).mulVecLin

theorem kroneckerPlusLattice_def (n kTil : ℕ)
    (R : Fin 3 → n.Partition) :
    kroneckerPlusLattice n kTil R = LinearMap.ker (stackedPlusMatrixInt n kTil R).mulVecLin := by
  rfl

@[simp]
theorem mem_kroneckerPlusLattice_iff {n kTil : ℕ}
    {R : Fin 3 → n.Partition} {v : TauCeti.PermutationTriple.IsoClass n → ℤ} :
    v ∈ kroneckerPlusLattice n kTil R ↔ stackedPlusMatrixInt n kTil R *ᵥ v = 0 := by
  rw [kroneckerPlusLattice_def, LinearMap.mem_ker, Matrix.mulVecLin_apply]

/-- The $S = -1$ integer null-vector sublattice in $\mathbb{Z}^{\mathrm{IsoClass}(n)}$. -/
def kroneckerMinusLattice (n kTil : ℕ)
    (R : Fin 3 → n.Partition) :
    Submodule ℤ (TauCeti.PermutationTriple.IsoClass n → ℤ) :=
  LinearMap.ker (stackedMinusMatrixInt n kTil R).mulVecLin

theorem kroneckerMinusLattice_def (n kTil : ℕ)
    (R : Fin 3 → n.Partition) :
    kroneckerMinusLattice n kTil R =
      LinearMap.ker (stackedMinusMatrixInt n kTil R).mulVecLin := by
  rfl

@[simp]
theorem mem_kroneckerMinusLattice_iff {n kTil : ℕ}
    {R : Fin 3 → n.Partition} {v : TauCeti.PermutationTriple.IsoClass n → ℤ} :
    v ∈ kroneckerMinusLattice n kTil R ↔ stackedMinusMatrixInt n kTil R *ᵥ v = 0 := by
  rw [kroneckerMinusLattice_def, LinearMap.mem_ker, Matrix.mulVecLin_apply]

/-- The $S = +1$ integer null-vector sublattice transported to
$\mathbb{Z}^{|\mathrm{Rib}(n)|}$. -/
def kroneckerPlusLatticeFin (n kTil : ℕ)
    (R : Fin 3 → n.Partition) : Submodule ℤ (Fin (ribCount n) → ℤ) :=
  Submodule.map (piIsoClassEquivFin n).toLinearMap (kroneckerPlusLattice n kTil R)

theorem kroneckerPlusLatticeFin_def (n kTil : ℕ)
    (R : Fin 3 → n.Partition) :
    kroneckerPlusLatticeFin n kTil R =
      Submodule.map (piIsoClassEquivFin n).toLinearMap (kroneckerPlusLattice n kTil R) := by
  rfl

/-- The $S = -1$ integer null-vector sublattice transported to
$\mathbb{Z}^{|\mathrm{Rib}(n)|}$. -/
def kroneckerMinusLatticeFin (n kTil : ℕ)
    (R : Fin 3 → n.Partition) : Submodule ℤ (Fin (ribCount n) → ℤ) :=
  Submodule.map (piIsoClassEquivFin n).toLinearMap (kroneckerMinusLattice n kTil R)

theorem kroneckerMinusLatticeFin_def (n kTil : ℕ)
    (R : Fin 3 → n.Partition) :
    kroneckerMinusLatticeFin n kTil R =
      Submodule.map (piIsoClassEquivFin n).toLinearMap (kroneckerMinusLattice n kTil R) := by
  rfl

/-- The third constructible sublattice of $\mathbb{Z}^{|\mathrm{Rib}(n)|}$, spanned by the first
$\mathrm{rk}(L_+) - \mathrm{rk}(L_-)$ columns of the canonical HNF basis of $L_+$, having
dimension $C(R_0, R_1, R_2)$. -/
def kroneckerLinearLatticeFin (n kTil : ℕ)
    (R : Fin 3 → n.Partition) : Submodule ℤ (Fin (ribCount n) → ℤ) :=
  Submodule.span ℤ
    (Set.range fun j :
        Fin (Module.finrank ℤ (kroneckerPlusLatticeFin n kTil R) -
          Module.finrank ℤ (kroneckerMinusLatticeFin n kTil R)) ↦
      fun i ↦
        (kroneckerPlusLatticeFin n kTil R).hermiteBasis i
          ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩)

theorem kroneckerLinearLatticeFin_def (n kTil : ℕ)
    (R : Fin 3 → n.Partition) :
    kroneckerLinearLatticeFin n kTil R =
      Submodule.span ℤ
        (Set.range fun j :
            Fin (Module.finrank ℤ (kroneckerPlusLatticeFin n kTil R) -
              Module.finrank ℤ (kroneckerMinusLatticeFin n kTil R)) ↦
          fun i ↦
            (kroneckerPlusLatticeFin n kTil R).hermiteBasis i
              ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩) := by
  rfl

/-- Rational subspace in $\mathbb{Q}^{|\mathrm{Rib}(n)|}$ corresponding to
`kroneckerPlusLatticeFin`. -/
def kroneckerPlusRatSubspaceFin (n kTil : ℕ)
    (R : Fin 3 → n.Partition) : Submodule ℚ (Fin (ribCount n) → ℚ) :=
  Submodule.map (piIsoClassEquivFinRat n).toLinearMap
    (LinearMap.ker ((stackedPlusMatrixInt n kTil R).map (Int.cast (R := ℚ))).mulVecLin)

theorem kroneckerPlusRatSubspaceFin_def (n kTil : ℕ)
    (R : Fin 3 → n.Partition) :
    kroneckerPlusRatSubspaceFin n kTil R =
      Submodule.map (piIsoClassEquivFinRat n).toLinearMap
        (LinearMap.ker ((stackedPlusMatrixInt n kTil R).map (Int.cast (R := ℚ))).mulVecLin) := by
  rfl

/-- Rational subspace in $\mathbb{Q}^{|\mathrm{Rib}(n)|}$ corresponding to
`kroneckerMinusLatticeFin`. -/
def kroneckerMinusRatSubspaceFin (n kTil : ℕ)
    (R : Fin 3 → n.Partition) : Submodule ℚ (Fin (ribCount n) → ℚ) :=
  Submodule.map (piIsoClassEquivFinRat n).toLinearMap
    (LinearMap.ker ((stackedMinusMatrixInt n kTil R).map (Int.cast (R := ℚ))).mulVecLin)

theorem kroneckerMinusRatSubspaceFin_def (n kTil : ℕ)
    (R : Fin 3 → n.Partition) :
    kroneckerMinusRatSubspaceFin n kTil R =
      Submodule.map (piIsoClassEquivFinRat n).toLinearMap
        (LinearMap.ker ((stackedMinusMatrixInt n kTil R).map (Int.cast (R := ℚ))).mulVecLin) := by
  rfl

/-- Rational subspace in $\mathbb{Q}^{|\mathrm{Rib}(n)|}$ spanned by the generators of
`kroneckerLinearLatticeFin`. -/
def kroneckerLinearRatSubspaceFin (n kTil : ℕ)
    (R : Fin 3 → n.Partition) : Submodule ℚ (Fin (ribCount n) → ℚ) :=
  Submodule.span ℚ
    (Set.range fun j :
        Fin (Module.finrank ℤ (kroneckerPlusLatticeFin n kTil R) -
          Module.finrank ℤ (kroneckerMinusLatticeFin n kTil R)) ↦
      fun i ↦
        (((kroneckerPlusLatticeFin n kTil R).hermiteBasis i
          ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ : ℤ) : ℚ))

theorem kroneckerLinearRatSubspaceFin_def (n kTil : ℕ)
    (R : Fin 3 → n.Partition) :
    kroneckerLinearRatSubspaceFin n kTil R =
      Submodule.span ℚ
        (Set.range fun j :
            Fin (Module.finrank ℤ (kroneckerPlusLatticeFin n kTil R) -
              Module.finrank ℤ (kroneckerMinusLatticeFin n kTil R)) ↦
          fun i ↦
            (((kroneckerPlusLatticeFin n kTil R).hermiteBasis i
              ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ : ℤ) : ℚ)) := by
  rfl

theorem finrank_kroneckerPlusLattice {n kTil : ℕ}
    (hkTil : kStar n ≤ kTil) (R : Fin 3 → n.Partition) :
    Module.finrank ℤ (kroneckerPlusLattice n kTil R) =
      TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) *
        (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) + 1) / 2 := by
  rw [kroneckerPlusLattice_def, finrank_ker_mulVecLin_int_eq_complex,
    finrank_ker_stackedPlusMatrixInt_complex hkTil R]

theorem finrank_kroneckerMinusLattice {n kTil : ℕ}
    (hkTil : kStar n ≤ kTil) (R : Fin 3 → n.Partition) :
    Module.finrank ℤ (kroneckerMinusLattice n kTil R) =
      TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) *
        (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) - 1) / 2 := by
  rw [kroneckerMinusLattice_def, finrank_ker_mulVecLin_int_eq_complex,
    finrank_ker_stackedMinusMatrixInt_complex hkTil R]

/-- The `ℤ`-rank of `kroneckerPlusLatticeFin n kTil R` equals $C(C+1)/2$. -/
theorem finrank_kroneckerPlusLatticeFin {n kTil : ℕ}
    (hkTil : kStar n ≤ kTil) (R : Fin 3 → n.Partition) :
    Module.finrank ℤ (kroneckerPlusLatticeFin n kTil R) =
      TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) *
        (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) + 1) / 2 := by
  rw [kroneckerPlusLatticeFin_def,
    ← (Submodule.equivMapOfInjective (piIsoClassEquivFin n).toLinearMap
      (piIsoClassEquivFin n).injective (kroneckerPlusLattice n kTil R)).finrank_eq,
    finrank_kroneckerPlusLattice hkTil R]

/-- The `ℤ`-rank of `kroneckerMinusLatticeFin n kTil R` equals $C(C-1)/2$. -/
theorem finrank_kroneckerMinusLatticeFin {n kTil : ℕ}
    (hkTil : kStar n ≤ kTil) (R : Fin 3 → n.Partition) :
    Module.finrank ℤ (kroneckerMinusLatticeFin n kTil R) =
      TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) *
        (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) - 1) / 2 := by
  rw [kroneckerMinusLatticeFin_def,
    ← (Submodule.equivMapOfInjective (piIsoClassEquivFin n).toLinearMap
      (piIsoClassEquivFin n).injective (kroneckerMinusLattice n kTil R)).finrank_eq,
    finrank_kroneckerMinusLattice hkTil R]

private theorem linearIndependent_cols_hermiteBasis {m : ℕ} (L : Submodule ℤ (Fin m → ℤ)) :
    LinearIndependent ℤ (fun j : Fin (Module.finrank ℤ L) ↦ fun i ↦ L.hermiteBasis i j) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmul : L.hermiteBasis *ᵥ c = 0 := by
    ext i
    have hi := congrFun hc i
    rw [Finset.sum_apply, Pi.zero_apply] at hi
    simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_comm,
      Pi.zero_apply] using hi
  obtain ⟨u, _, hu⟩ := Submodule.mem_iff_hermite.mp (Submodule.zero_mem L)
  have hc_eq : c = 0 := (hu c hmul).trans (hu 0 (Matrix.mulVec_zero _)).symm
  intro j
  exact congrFun hc_eq j

private theorem col_hermiteBasis_mem {m : ℕ} (L : Submodule ℤ (Fin m → ℤ))
    (j : Fin (Module.finrank ℤ L)) :
    (fun i ↦ L.hermiteBasis i j) ∈ L := by
  have hmem : (fun i ↦ L.hermiteBasis i j) ∈ LinearMap.range L.hermiteBasis.mulVecLin := by
    refine ⟨Pi.single j 1, ?_⟩
    ext i
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Pi.single_eq_of_ne hkj]
    · intro hnot
      exact (hnot (Finset.mem_univ j)).elim
  rwa [Submodule.range_mulVecLin_hermiteBasis L] at hmem

private theorem triangular_sub_eq (C : ℕ) :
    C * (C + 1) / 2 - C * (C - 1) / 2 = C := by
  cases C with
  | zero => simp
  | succ k =>
    have hmul : (k + 1) * (k + 1 + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    rw [Nat.add_sub_cancel, hmul, Nat.add_mul_div_left _ _ (by decide), Nat.add_sub_cancel_left]

/-- The `ℤ`-rank of `kroneckerLinearLatticeFin n kTil R` equals $C(R_0, R_1, R_2)$. -/
theorem finrank_kroneckerLinearLatticeFin {n kTil : ℕ}
    (hkTil : kStar n ≤ kTil) (R : Fin 3 → n.Partition) :
    Module.finrank ℤ (kroneckerLinearLatticeFin n kTil R) =
      TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) := by
  let L := kroneckerPlusLatticeFin n kTil R
  let d := Module.finrank ℤ L - Module.finrank ℤ (kroneckerMinusLatticeFin n kTil R)
  have hli : LinearIndependent ℤ
      (fun j : Fin d ↦ fun i ↦ L.hermiteBasis i ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩) := by
    refine (linearIndependent_cols_hermiteBasis L).comp
      (fun j : Fin d ↦ (⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ : Fin (Module.finrank ℤ L)))
      ?_
    intro a b hab
    exact Fin.ext (congrArg (Fin.val : Fin (Module.finrank ℤ L) → ℕ) hab)
  rw [kroneckerLinearLatticeFin_def, finrank_span_eq_card hli, Fintype.card_fin]
  dsimp only [d, L]
  rw [finrank_kroneckerPlusLatticeFin hkTil R, finrank_kroneckerMinusLatticeFin hkTil R]
  exact triangular_sub_eq _

theorem kroneckerLinearLatticeFin_le_plus (n kTil : ℕ)
    (R : Fin 3 → n.Partition) :
    kroneckerLinearLatticeFin n kTil R ≤ kroneckerPlusLatticeFin n kTil R := by
  rw [kroneckerLinearLatticeFin_def, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact col_hermiteBasis_mem (kroneckerPlusLatticeFin n kTil R)
    ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩

theorem kroneckerPlusLattice_le_sq (n kTil : ℕ)
    (R : Fin 3 → n.Partition) :
    kroneckerPlusLattice n kTil R ≤ kroneckerSqLattice n kTil R := by
  intro v hv
  rw [mem_kroneckerPlusLattice_iff] at hv
  rw [mem_kroneckerSqLattice_iff]
  ext p
  simpa only [Matrix.mulVec, dotProduct, stackedPlusMatrixInt_apply_inl, Pi.zero_apply] using
    congrFun hv (Sum.inl p)

theorem kroneckerMinusLattice_le_sq (n kTil : ℕ)
    (R : Fin 3 → n.Partition) :
    kroneckerMinusLattice n kTil R ≤ kroneckerSqLattice n kTil R := by
  intro v hv
  rw [mem_kroneckerMinusLattice_iff] at hv
  rw [mem_kroneckerSqLattice_iff]
  ext p
  simpa only [Matrix.mulVec, dotProduct, stackedMinusMatrixInt_apply_inl, Pi.zero_apply] using
    congrFun hv (Sum.inl p)

theorem kroneckerPlusLatticeFin_le_sq (n kTil : ℕ)
    (R : Fin 3 → n.Partition) :
    kroneckerPlusLatticeFin n kTil R ≤ kroneckerSqLatticeFin n kTil R :=
  Submodule.map_mono (kroneckerPlusLattice_le_sq n kTil R)

theorem kroneckerMinusLatticeFin_le_sq (n kTil : ℕ)
    (R : Fin 3 → n.Partition) :
    kroneckerMinusLatticeFin n kTil R ≤ kroneckerSqLatticeFin n kTil R :=
  Submodule.map_mono (kroneckerMinusLattice_le_sq n kTil R)

theorem disjoint_kroneckerPlusLattice_minus (n kTil : ℕ)
    (R : Fin 3 → n.Partition) :
    Disjoint (kroneckerPlusLattice n kTil R) (kroneckerMinusLattice n kTil R) := by
  rw [disjoint_iff_inf_le]
  intro v ⟨hvP, hvM⟩
  change v ∈ kroneckerPlusLattice n kTil R at hvP
  change v ∈ kroneckerMinusLattice n kTil R at hvM
  rw [mem_kroneckerPlusLattice_iff] at hvP
  rw [mem_kroneckerMinusLattice_iff] at hvM
  rw [Submodule.mem_bot]
  ext s
  rw [Pi.zero_apply]
  have hP := congrFun hvP (Sum.inr s)
  have hM := congrFun hvM (Sum.inr s)
  simp only [Matrix.mulVec, dotProduct, stackedPlusMatrixInt_apply_inr,
    stackedMinusMatrixInt_apply_inr, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Pi.zero_apply] at hP hM
  have hdiag :
      (∑ r : TauCeti.PermutationTriple.IsoClass n,
        (if s = r then (1 : ℤ) else 0) * v r) = v s := by
    rw [Finset.sum_eq_single s]
    · simp
    · intro r _ hrs
      simp [Ne.symm hrs]
    · intro hnot
      exact (hnot (Finset.mem_univ s)).elim
  rw [hdiag] at hP hM
  omega

theorem disjoint_kroneckerPlusLatticeFin_minus (n kTil : ℕ)
    (R : Fin 3 → n.Partition) :
    Disjoint (kroneckerPlusLatticeFin n kTil R) (kroneckerMinusLatticeFin n kTil R) := by
  rw [disjoint_iff_inf_le]
  intro w ⟨hwP, hwM⟩
  change w ∈ kroneckerPlusLatticeFin n kTil R at hwP
  change w ∈ kroneckerMinusLatticeFin n kTil R at hwM
  rw [kroneckerPlusLatticeFin_def, Submodule.mem_map] at hwP
  rw [kroneckerMinusLatticeFin_def, Submodule.mem_map] at hwM
  rcases hwP with ⟨v₁, hv₁, rfl⟩
  rcases hwM with ⟨v₂, hv₂, hv₂_eq⟩
  have hv_eq : v₂ = v₁ := (piIsoClassEquivFin n).injective hv₂_eq
  subst hv_eq
  have hv_bot : v₂ ∈ (⊥ : Submodule ℤ (TauCeti.PermutationTriple.IsoClass n → ℤ)) :=
    (disjoint_iff_inf_le.mp (disjoint_kroneckerPlusLattice_minus n kTil R)) ⟨hv₁, hv₂⟩
  rw [Submodule.mem_bot] at hv_bot
  rw [Submodule.mem_bot, hv_bot, map_zero]

private theorem intPoints_map_piIsoClassEquivFinRat {n : ℕ}
    (V : Submodule ℚ (TauCeti.PermutationTriple.IsoClass n → ℚ)) :
    (Submodule.map (piIsoClassEquivFinRat n).toLinearMap V).intPoints =
      Submodule.map (piIsoClassEquivFin n).toLinearMap V.intPoints := by
  ext w
  rw [Submodule.mem_intPoints, Submodule.mem_map, Submodule.mem_map]
  constructor
  · rintro ⟨q, hq, hqw⟩
    refine ⟨(piIsoClassEquivFin n).symm w, ?_, (piIsoClassEquivFin n).apply_symm_apply w⟩
    rw [Submodule.mem_intPoints]
    have hq_eq : (fun r ↦ (((piIsoClassEquivFin n).symm w r : ℤ) : ℚ)) = q := by
      ext r
      have h := congrFun hqw (isoClassEquivFin n r)
      simpa only [LinearEquiv.coe_toLinearMap, piIsoClassEquivFinRat_apply,
        piIsoClassEquivFin_symm_apply, Equiv.symm_apply_apply] using h.symm
    rw [hq_eq]
    exact hq
  · rintro ⟨z, hz, rfl⟩
    rw [Submodule.mem_intPoints] at hz
    refine ⟨fun r ↦ (z r : ℚ), hz, ?_⟩
    ext j
    rfl

theorem intPoints_kroneckerPlusRatSubspaceFin (n kTil : ℕ)
    (R : Fin 3 → n.Partition) :
    (kroneckerPlusRatSubspaceFin n kTil R).intPoints = kroneckerPlusLatticeFin n kTil R := by
  rw [kroneckerPlusRatSubspaceFin, intPoints_map_piIsoClassEquivFinRat,
    Matrix.intPoints_ker_mulVecLin, kroneckerPlusLatticeFin_def, kroneckerPlusLattice_def]

theorem intPoints_kroneckerMinusRatSubspaceFin (n kTil : ℕ)
    (R : Fin 3 → n.Partition) :
    (kroneckerMinusRatSubspaceFin n kTil R).intPoints = kroneckerMinusLatticeFin n kTil R := by
  rw [kroneckerMinusRatSubspaceFin, intPoints_map_piIsoClassEquivFinRat,
    Matrix.intPoints_ker_mulVecLin, kroneckerMinusLatticeFin_def, kroneckerMinusLattice_def]

theorem intPoints_kroneckerLinearRatSubspaceFin (n kTil : ℕ)
    (R : Fin 3 → n.Partition) :
    (kroneckerLinearRatSubspaceFin n kTil R).intPoints = kroneckerLinearLatticeFin n kTil R := by
  let L := kroneckerPlusLatticeFin n kTil R
  let d := Module.finrank ℤ L - Module.finrank ℤ (kroneckerMinusLatticeFin n kTil R)
  apply le_antisymm
  · intro z hz
    rw [Submodule.mem_intPoints] at hz
    have hle_rat : kroneckerLinearRatSubspaceFin n kTil R ≤
        kroneckerPlusRatSubspaceFin n kTil R := by
      rw [kroneckerLinearRatSubspaceFin, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have hmemL :
          (fun i ↦ L.hermiteBasis i ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩) ∈
            (kroneckerPlusRatSubspaceFin n kTil R).intPoints := by
        rw [intPoints_kroneckerPlusRatSubspaceFin n kTil R]
        exact col_hermiteBasis_mem L ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩
      exact Submodule.mem_intPoints.mp hmemL
    have hzL : z ∈ L := by
      have hmem : z ∈ (kroneckerPlusRatSubspaceFin n kTil R).intPoints :=
        Submodule.mem_intPoints.mpr (hle_rat hz)
      rwa [intPoints_kroneckerPlusRatSubspaceFin n kTil R] at hmem
    rw [← Submodule.range_mulVecLin_hermiteBasis L] at hzL
    obtain ⟨c, hc⟩ := hzL
    have hq_span : (fun i ↦ (z i : ℚ)) ∈ Submodule.span ℚ
        (Set.range fun j : Fin d ↦
          fun i ↦ ((L.hermiteBasis i ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ : ℤ) : ℚ)) :=
      hz
    rw [Submodule.mem_span_range_iff_exists_fun] at hq_span
    obtain ⟨q, hq⟩ := hq_span
    let q' : Fin (Module.finrank ℤ L) → ℚ := fun k ↦
      if hk : k.1 < d then q ⟨k.1, hk⟩ else 0
    have hliQ : LinearIndependent ℚ
        (fun k : Fin (Module.finrank ℤ L) ↦ fun i ↦ ((L.hermiteBasis i k : ℤ) : ℚ)) := by
      have h := (linearIndependent_algebraMap_comp_iff (S := ℚ)
        (v := fun k : Fin (Module.finrank ℤ L) ↦ fun i ↦ L.hermiteBasis i k)).2
        (linearIndependent_cols_hermiteBasis L)
      simpa [Function.comp_def] using h
    have hcomb_eq :
        (∑ k : Fin (Module.finrank ℤ L), (c k : ℚ) • fun i ↦ ((L.hermiteBasis i k : ℤ) : ℚ)) =
          ∑ k : Fin (Module.finrank ℤ L), q' k • fun i ↦ ((L.hermiteBasis i k : ℤ) : ℚ) := by
      have h1 :
          (∑ k : Fin (Module.finrank ℤ L), (c k : ℚ) • fun i ↦ ((L.hermiteBasis i k : ℤ) : ℚ)) =
            fun i ↦ (z i : ℚ) := by
        ext i
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul]
        have hi := congrFun hc i
        rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at hi
        rw [← hi]
        push_cast
        refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      have h2 :
          (∑ k : Fin (Module.finrank ℤ L), q' k • fun i ↦ ((L.hermiteBasis i k : ℤ) : ℚ)) =
            ∑ j : Fin d, q j •
              fun i ↦
                ((L.hermiteBasis i ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ : ℤ) : ℚ) := by
        have hfilt :
            (∑ k : Fin (Module.finrank ℤ L), q' k • fun i ↦ ((L.hermiteBasis i k : ℤ) : ℚ)) =
              ∑ k ∈ Finset.univ.filter (fun k : Fin (Module.finrank ℤ L) ↦ k.1 < d),
                q' k • fun i ↦ ((L.hermiteBasis i k : ℤ) : ℚ) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hnot ↦ ?_
          rw [Finset.mem_filter] at hnot
          have hk_not : ¬ k.1 < d := fun h ↦ hnot ⟨Finset.mem_univ k, h⟩
          simp [q', hk_not]
        rw [hfilt]
        symm
        refine Finset.sum_bij (fun (j : Fin d) _ ↦ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩)
          (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
          (fun a _ b _ hab ↦ Fin.ext (congrArg (Fin.val : Fin (Module.finrank ℤ L) → ℕ) hab))
          (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
          (fun j _ ↦ by simp [q', j.2])
      rw [h1, h2, hq]
    have hc_eq : ∀ k : Fin (Module.finrank ℤ L), (c k : ℚ) = q' k := by
      have hsub :
          (∑ k : Fin (Module.finrank ℤ L),
            ((c k : ℚ) - q' k) • (fun i ↦ ((L.hermiteBasis i k : ℤ) : ℚ))) = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, hcomb_eq, sub_self]
      have h0 := Fintype.linearIndependent_iff.mp hliQ _ hsub
      intro k
      exact sub_eq_zero.mp (h0 k)
    have hz_eq :
        z = ∑ j : Fin d,
          c ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ •
            fun i ↦ L.hermiteBasis i ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ := by
      ext i
      rw [← hc, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      have hpad :
          ∑ k : Fin (Module.finrank ℤ L), L.hermiteBasis i k * c k =
            ∑ k ∈ Finset.univ.filter (fun k : Fin (Module.finrank ℤ L) ↦ k.1 < d),
              L.hermiteBasis i k * c k := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hnot ↦ ?_
        rw [Finset.mem_filter] at hnot
        have hk_not : ¬ k.1 < d := fun h ↦ hnot ⟨Finset.mem_univ k, h⟩
        have hck0 : (c k : ℚ) = 0 := by
          rw [hc_eq k]
          simp [q', hk_not]
        have hck : c k = 0 := by exact_mod_cast hck0
        rw [hck, mul_zero]
      rw [hpad]
      symm
      refine Finset.sum_bij (fun (j : Fin d) _ ↦ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
        (fun a _ b _ hab ↦ Fin.ext (congrArg (Fin.val : Fin (Module.finrank ℤ L) → ℕ) hab))
        (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
        (fun j _ ↦ mul_comm _ _)
    rw [hz_eq, kroneckerLinearLatticeFin_def]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨j, rfl⟩
  · rw [kroneckerLinearLatticeFin_def, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_intPoints, kroneckerLinearRatSubspaceFin]
    exact Submodule.subset_span ⟨j, rfl⟩

theorem finrank_kroneckerPlusRatSubspaceFin_realSpan {n kTil : ℕ}
    (hkTil : kStar n ≤ kTil) (R : Fin 3 → n.Partition) :
    Module.finrank ℝ (kroneckerPlusRatSubspaceFin n kTil R).realSpan =
      TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) *
        (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) + 1) / 2 := by
  rw [Submodule.finrank_realSpan, ← Submodule.finrank_intPoints,
    intPoints_kroneckerPlusRatSubspaceFin, finrank_kroneckerPlusLatticeFin hkTil R]

theorem finrank_kroneckerMinusRatSubspaceFin_realSpan {n kTil : ℕ}
    (hkTil : kStar n ≤ kTil) (R : Fin 3 → n.Partition) :
    Module.finrank ℝ (kroneckerMinusRatSubspaceFin n kTil R).realSpan =
      TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) *
        (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) - 1) / 2 := by
  rw [Submodule.finrank_realSpan, ← Submodule.finrank_intPoints,
    intPoints_kroneckerMinusRatSubspaceFin, finrank_kroneckerMinusLatticeFin hkTil R]

theorem finrank_kroneckerLinearRatSubspaceFin_realSpan {n kTil : ℕ}
    (hkTil : kStar n ≤ kTil) (R : Fin 3 → n.Partition) :
    Module.finrank ℝ (kroneckerLinearRatSubspaceFin n kTil R).realSpan =
      TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) := by
  rw [Submodule.finrank_realSpan, ← Submodule.finrank_intPoints,
    intPoints_kroneckerLinearRatSubspaceFin, finrank_kroneckerLinearLatticeFin hkTil R]

/-- **Three Constructible HNF Sub-Lattices** (`addLatt`): for every triple of partitions
$(R_0, R_1, R_2)$ of $n$ and $\widetilde{k}_* \ge k_*(n)$, the three explicitly constructed
sub-lattices $L_+$, $L_-$, and $L_{\mathrm{lin}}$ of $\mathbb{Z}^{|\mathrm{Rib}(n)|}$ have
canonical HNF bases, respective ranks $C(C+1)/2$, $C(C-1)/2$, and $C$, genuine `IsZLattice ℝ`
realizations in their real spans, and satisfy $L_{\mathrm{lin}} \le L_+ \le L_{\mathrm{sq}}$,
$L_- \le L_{\mathrm{sq}}$, and $\mathrm{Disjoint}\ L_+\ L_-$. -/
theorem theorem_addLatt_three_sublattices {n kTil : ℕ}
    (hkTil : kStar n ≤ kTil) (R : Fin 3 → n.Partition) :
    (kroneckerPlusLatticeFin n kTil R).hermiteBasis.IsHermiteNormalForm ∧
      LinearMap.range (kroneckerPlusLatticeFin n kTil R).hermiteBasis.mulVecLin =
        kroneckerPlusLatticeFin n kTil R ∧
      Module.finrank ℤ (kroneckerPlusLatticeFin n kTil R) =
        TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) *
          (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) + 1) / 2 ∧
      IsZLattice ℝ (kroneckerPlusRatSubspaceFin n kTil R).intLattice ∧
      (kroneckerMinusLatticeFin n kTil R).hermiteBasis.IsHermiteNormalForm ∧
      LinearMap.range (kroneckerMinusLatticeFin n kTil R).hermiteBasis.mulVecLin =
        kroneckerMinusLatticeFin n kTil R ∧
      Module.finrank ℤ (kroneckerMinusLatticeFin n kTil R) =
        TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) *
          (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) - 1) / 2 ∧
      IsZLattice ℝ (kroneckerMinusRatSubspaceFin n kTil R).intLattice ∧
      (kroneckerLinearLatticeFin n kTil R).hermiteBasis.IsHermiteNormalForm ∧
      LinearMap.range (kroneckerLinearLatticeFin n kTil R).hermiteBasis.mulVecLin =
        kroneckerLinearLatticeFin n kTil R ∧
      Module.finrank ℤ (kroneckerLinearLatticeFin n kTil R) =
        TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) ∧
      IsZLattice ℝ (kroneckerLinearRatSubspaceFin n kTil R).intLattice ∧
      kroneckerLinearLatticeFin n kTil R ≤ kroneckerPlusLatticeFin n kTil R ∧
      kroneckerPlusLatticeFin n kTil R ≤ kroneckerSqLatticeFin n kTil R ∧
      kroneckerMinusLatticeFin n kTil R ≤ kroneckerSqLatticeFin n kTil R ∧
      Disjoint (kroneckerPlusLatticeFin n kTil R) (kroneckerMinusLatticeFin n kTil R) :=
  ⟨Submodule.isHermiteNormalForm_hermiteBasis _,
    Submodule.range_mulVecLin_hermiteBasis _,
    finrank_kroneckerPlusLatticeFin hkTil R,
    Submodule.isZLattice_intLattice (kroneckerPlusRatSubspaceFin n kTil R),
    Submodule.isHermiteNormalForm_hermiteBasis _,
    Submodule.range_mulVecLin_hermiteBasis _,
    finrank_kroneckerMinusLatticeFin hkTil R,
    Submodule.isZLattice_intLattice (kroneckerMinusRatSubspaceFin n kTil R),
    Submodule.isHermiteNormalForm_hermiteBasis _,
    Submodule.range_mulVecLin_hermiteBasis _,
    finrank_kroneckerLinearLatticeFin hkTil R,
    Submodule.isZLattice_intLattice (kroneckerLinearRatSubspaceFin n kTil R),
    kroneckerLinearLatticeFin_le_plus n kTil R,
    kroneckerPlusLatticeFin_le_sq n kTil R,
    kroneckerMinusLatticeFin_le_sq n kTil R,
    disjoint_kroneckerPlusLatticeFin_minus n kTil R⟩

end

end Papers.arxiv_2211_02544
