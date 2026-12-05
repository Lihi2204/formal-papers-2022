module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, "Non-Uniqueness
   Theory in Sampled STFT Phase Retrieval", arXiv:2207.05628, https://arxiv.org/abs/2207.05628,
   DOI: https://doi.org/10.1137/22m1510224. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Cast.CharZero
public import Papers.arxiv_2207_05628.SymplecticMatrices
public import TauCeti.Algebra.Module.ZLattice.Covolume

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Euclidean and Phase-Space Lattices

This module develops Euclidean and phase-space lattices for sampled STFT phase retrieval under
standard Lean axioms, building on `Papers.«arxiv-2207.05628».SymplecticMatrices`: full lattices
`A ℤ^d`, reciprocal lattices `A^{-T} ℤ^d` and `ZLattice.dual`, generator-invariant lattice density
`|det A|⁻¹`, closed and half-open fundamental domains, symplectic/rectangular/separable phase-space
lattices in `ℝ^{2d}`, planar (`d = 1`) symplectic factorization, and rational lattice inclusions.

## Main declarations

* `Papers.«arxiv-2207.05628».intEuclidVec`, `Papers.«arxiv-2207.05628».matrixBasis`,
  `Papers.«arxiv-2207.05628».matrixLattice`, `Papers.«arxiv-2207.05628».IsEuclidLattice`,
  `Papers.«arxiv-2207.05628».reciprocalLattice`, `Papers.«arxiv-2207.05628».dual_matrixLattice`,
  `Papers.«arxiv-2207.05628».latticeDensity`: Euclidean lattices, reciprocal lattices, and density.
* `Papers.«arxiv-2207.05628».fundamentalDomain`,
  `Papers.«arxiv-2207.05628».halfOpenFundamentalDomain`,
  `Papers.«arxiv-2207.05628».isAddFundamentalDomain_fundamentalDomain`,
  `Papers.«arxiv-2207.05628».volume_fundamentalDomain`: fundamental domains, tiling, and volume.
* `Papers.«arxiv-2207.05628».phaseLattice`, `Papers.«arxiv-2207.05628».IsPhaseLattice`,
  `Papers.«arxiv-2207.05628».IsSymplecticFactorizableLattice`,
  `Papers.«arxiv-2207.05628».IsSymplecticPhaseLattice`,
  `Papers.«arxiv-2207.05628».IsSeparablePhaseLattice`,
  `Papers.«arxiv-2207.05628».IsRectangularPhaseLattice`,
  `Papers.«arxiv-2207.05628».scaledIntLattice`, `Papers.«arxiv-2207.05628».scaledIntPhaseLattice`,
  `Papers.«arxiv-2207.05628».exists_symplectic_factorization_fin_one`,
  `Papers.«arxiv-2207.05628».exists_rectangular_superset_of_rat`: phase-space lattices in `ℝ^{2d}`,
  planar symplectic factorization, and rational lattice supersets.

## Source correspondence

Corresponds to `arXiv:2207.05628` (`main.tex`): Section 1.2
(`\label{sec:contribution}`), Section 2.3 (Lattices), Section 3.1 (`\label{cor:1d_lattice}`),
Section 3.3 (Corollary after `\label{thm:phaseRetrieval_discB}`), and Section 3.5
(`\label{eq:LD}`).
-/

public section
noncomputable section

namespace Papers.arxiv_2207_05628

open MeasureTheory Filter Topology Set Module Matrix
open scoped ENNReal NNReal InnerProductSpace Pointwise

/-! ### 1. Lattices in `ℝ^d`, dual lattices, density, and fundamental domains -/

section EuclidLattices

variable {d : ℕ}

/-- Embedding of an integer coordinate vector `z : Fin d → ℤ` into `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def intEuclidVec (z : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (z i : ℝ))
theorem intEuclidVec_def (z : Fin d → ℤ) :
    intEuclidVec z = WithLp.toLp 2 (fun i ↦ (z i : ℝ)) := rfl
@[simp, grind =] theorem intEuclidVec_apply (z : Fin d → ℤ) (i : Fin d) :
    intEuclidVec z i = (z i : ℝ) := rfl
@[simp] theorem intEuclidVec_zero : intEuclidVec (0 : Fin d → ℤ) = 0 := by ext i; simp
theorem intEuclidVec_add (z w : Fin d → ℤ) :
    intEuclidVec (z + w) = intEuclidVec z + intEuclidVec w := by ext i; simp
theorem intEuclidVec_neg (z : Fin d → ℤ) : intEuclidVec (-z) = -intEuclidVec z := by ext i; simp
theorem intEuclidVec_sub (z w : Fin d → ℤ) :
    intEuclidVec (z - w) = intEuclidVec z - intEuclidVec w := by ext i; simp
theorem intEuclidVec_zsmul (n : ℤ) (z : Fin d → ℤ) :
    intEuclidVec (n • z) = n • intEuclidVec z := by ext i; simp
theorem intEuclidVec_injective : Function.Injective (intEuclidVec (d := d)) := fun _ _ h ↦
  funext fun i ↦ Int.cast_injective (α := ℝ) (congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h)

/-- Real basis of `EuclideanSpace ℝ (Fin d)` formed by the columns of `A ∈ GL_d(ℝ)`. -/
@[expose] def matrixBasis (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.map (euclidGeneralLinearEquiv A).toLinearEquiv
theorem matrixBasis_repr_apply (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (matrixBasis A).repr x i = euclidMatrixAct (A⁻¹).1 x i := by
  simp [matrixBasis, Basis.map_repr]

/-- Full `ℤ`-lattice `A ℤ^d` in `EuclideanSpace ℝ (Fin d)` generated by `A ∈ GL_d(ℝ)`. -/
@[expose] def matrixLattice (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℤ (Set.range (matrixBasis A))
theorem matrixLattice_def (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    matrixLattice A = Submodule.span ℤ (Set.range (matrixBasis A)) := rfl

/-- The `ℤ`-lattice `matrixLattice A` carries the discrete topology. -/
instance instDiscreteTopologyMatrixLattice (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    DiscreteTopology (matrixLattice A) := by rw [matrixLattice_def]; infer_instance

/-- The `ℤ`-lattice `matrixLattice A` spans `EuclideanSpace ℝ (Fin d)` over `ℝ`. -/
instance instIsZLatticeMatrixLattice (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    IsZLattice ℝ (matrixLattice A) where
  span_top := ZSpan.span_top (matrixBasis A)

/-- Membership characterization: `x ∈ A ℤ^d` if and only if `x = A z` for some `z ∈ ℤ^d`. -/
theorem mem_matrixLattice_iff {A : Matrix.GeneralLinearGroup (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ matrixLattice A ↔ ∃ z : Fin d → ℤ, x = euclidMatrixAct A.1 (intEuclidVec z) := by
  rw [matrixLattice_def, (matrixBasis A).mem_span_iff_repr_mem ℤ]
  simp only [Set.mem_range, eq_intCast, matrixBasis_repr_apply]
  refine ⟨fun h ↦ ?_, ?_⟩
  · choose z hz using h
    have hinv : euclidMatrixAct (A⁻¹).1 x = intEuclidVec z := by ext i; exact (hz i).symm
    exact ⟨z, by rw [← hinv, ← euclidMatrixAct_mul, Units.mul_inv, euclidMatrixAct_one]⟩
  · rintro ⟨z, rfl⟩ i
    exact ⟨z i, by rw [← euclidMatrixAct_mul, Units.inv_mul, euclidMatrixAct_one]; rfl⟩

theorem coe_matrixLattice (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    (matrixLattice A : Set (EuclideanSpace ℝ (Fin d))) =
      {x | ∃ z : Fin d → ℤ, x = euclidMatrixAct A.1 (intEuclidVec z)} := by
  ext x; exact mem_matrixLattice_iff

/-- Bijection `(Fin d → ℤ) ≃ ↥(matrixLattice A)` sending `z` to `A z`. -/
@[expose] def matrixLatticeEquiv (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    (Fin d → ℤ) ≃ ↥(matrixLattice A) where
  toFun z := ⟨euclidMatrixAct A.1 (intEuclidVec z), mem_matrixLattice_iff.mpr ⟨z, rfl⟩⟩
  invFun x := (mem_matrixLattice_iff.mp x.2).choose
  left_inv z := intEuclidVec_injective <| (euclidGeneralLinearEquiv A).injective <|
    (mem_matrixLattice_iff.mp (mem_matrixLattice_iff.mpr ⟨z, rfl⟩)).choose_spec.symm
  right_inv x := Subtype.ext (mem_matrixLattice_iff.mp x.2).choose_spec.symm
@[simp, grind =] theorem coe_matrixLatticeEquiv (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (z : Fin d → ℤ) :
    ((matrixLatticeEquiv A z : ↥(matrixLattice A)) : EuclideanSpace ℝ (Fin d)) =
      euclidMatrixAct A.1 (intEuclidVec z) := rfl

/-- A subset `Λ ⊆ ℝ^d` is a Euclidean lattice if `Λ = A ℤ^d` for some `A ∈ GL_d(ℝ)`. -/
@[expose] def IsEuclidLattice (Λ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ A : Matrix.GeneralLinearGroup (Fin d) ℝ, Λ = (matrixLattice A : Set (EuclideanSpace ℝ (Fin d)))
theorem isEuclidLattice_def (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsEuclidLattice Λ ↔
      ∃ A : Matrix.GeneralLinearGroup (Fin d) ℝ,
        Λ = (matrixLattice A : Set (EuclideanSpace ℝ (Fin d))) := Iff.rfl
theorem isEuclidLattice_matrixLattice (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    IsEuclidLattice (matrixLattice A : Set (EuclideanSpace ℝ (Fin d))) := ⟨A, rfl⟩

theorem countable_of_isEuclidLattice {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsEuclidLattice Λ) : Λ.Countable := by
  obtain ⟨A, rfl⟩ := hΛ
  exact Set.countable_coe_iff.mp (matrixLatticeEquiv A).symm.injective.countable

/-- Equivalence between matrix-generated Euclidean lattices `A ℤ^d` and full discrete `ℤ`-lattices
in `EuclideanSpace ℝ (Fin d)`. -/
theorem isEuclidLattice_iff_exists_isZLattice (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsEuclidLattice Λ ↔
      ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (_ : DiscreteTopology L)
        (_ : IsZLattice ℝ L), Λ = (L : Set (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨fun ⟨A, hA⟩ ↦ ⟨matrixLattice A, inferInstance, inferInstance, hA⟩, ?_⟩
  rintro ⟨L, hdisc, hlat, rfl⟩
  have hfree : Module.Free ℤ L := ZLattice.module_free ℝ L
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = Fintype.card (Fin d) := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L, finrank_euclideanSpace]
  let bZ : Basis (Fin d) ℤ L :=
    (Module.Free.chooseBasis ℤ L).reindex (Fintype.equivOfCardEq hcard)
  let b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) := bZ.ofZLatticeBasis ℝ L
  let b₀ : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let A : Matrix.GeneralLinearGroup (Fin d) ℝ :=
    Matrix.GeneralLinearGroup.mk'' (b₀.toMatrix b) (b₀.isUnit_det b)
  have hb : ∀ j : Fin d, matrixBasis A j = b j := fun j ↦ by
    ext i; change ((b₀.toMatrix b) *ᵥ (b₀ j).ofLp) i = b j i
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
    · have hbj : b₀ j j = 1 := by simp [b₀]
      have hrepr : b₀.repr (b j) i = b j i := by simp [b₀]
      rw [hbj, mul_one, Basis.toMatrix_apply, hrepr]
    · intro k _ hkj; have hbk : b₀ j k = 0 := by simp [b₀, Ne.symm hkj]
      rw [hbk, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hbeq : matrixBasis A = b := DFunLike.ext _ _ hb
  exact ⟨A, by rw [matrixLattice_def, hbeq, bZ.ofZLatticeBasis_span ℝ]⟩

/-- Reciprocal (dual) lattice `Λ^* = {y ∈ ℝ^d | ∀ x ∈ Λ, ⟪x, y⟫ ∈ ℤ}`. -/
@[expose] def reciprocalLattice (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ x ∈ Λ, ∃ m : ℤ, ⟪x, y⟫_ℝ = (m : ℝ)}
theorem reciprocalLattice_def (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    reciprocalLattice Λ = {y | ∀ x ∈ Λ, ∃ m : ℤ, ⟪x, y⟫_ℝ = (m : ℝ)} := rfl
@[simp, grind =] theorem mem_reciprocalLattice_iff {Λ : Set (EuclideanSpace ℝ (Fin d))}
    {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ reciprocalLattice Λ ↔ ∀ x ∈ Λ, ∃ m : ℤ, ⟪x, y⟫_ℝ = (m : ℝ) := Iff.rfl

/-- Underlying-set bridge between `ZLattice.dual` and `reciprocalLattice`. -/
theorem coe_dual_eq_reciprocalLattice (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) :
    (ZLattice.dual L : Set (EuclideanSpace ℝ (Fin d))) =
      reciprocalLattice (L : Set (EuclideanSpace ℝ (Fin d))) := by
  ext y; simp only [SetLike.mem_coe, ZLattice.mem_dual, mem_reciprocalLattice_iff]
  exact forall₂_congr fun x _ ↦ by rw [real_inner_comm]

/-- The `ℤ`-lattice dual of `matrixLattice A` is `matrixLattice (dualMatrix A)`. -/
theorem dual_matrixLattice (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    ZLattice.dual (matrixLattice A) = matrixLattice (dualMatrix A) := by
  ext y; rw [ZLattice.mem_dual, mem_matrixLattice_iff]
  refine ⟨fun hy ↦ ?_, ?_⟩
  · have hcoord : ∀ i : Fin d, ∃ m : ℤ, euclidMatrixAct A.1ᵀ y i = (m : ℝ) := fun i ↦ by
      let ei : Fin d → ℤ := Pi.single i 1
      obtain ⟨m, hm⟩ := hy _ (mem_matrixLattice_iff.mpr ⟨ei, rfl⟩)
      rw [real_inner_comm, inner_euclidMatrixAct, PiLp.inner_apply] at hm
      have hsum : (∑ k : Fin d, ⟪intEuclidVec ei k, euclidMatrixAct A.1ᵀ y k⟫_ℝ) =
          euclidMatrixAct A.1ᵀ y i := by
        rw [Finset.sum_eq_single i]
        · simp [ei]
        · intro k _ hki; simp [ei, Pi.single_eq_of_ne hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      exact ⟨m, hsum ▸ hm⟩
    choose w hw using hcoord
    have htw : euclidMatrixAct A.1ᵀ y = intEuclidVec w := by ext i; exact hw i
    refine ⟨w, ?_⟩
    calc y = euclidMatrixAct ((dualMatrix A).1 * ((dualMatrix A)⁻¹).1) y := by
          rw [Units.mul_inv, euclidMatrixAct_one]
      _ = euclidMatrixAct (dualMatrix A).1 (intEuclidVec w) := by
          rw [euclidMatrixAct_mul, val_inv_dualMatrix, htw]
  · rintro ⟨w, rfl⟩ x hx
    obtain ⟨z, rfl⟩ := mem_matrixLattice_iff.mp hx
    refine ⟨∑ i : Fin d, z i * w i, ?_⟩
    rw [real_inner_comm, inner_euclidMatrixAct, ← euclidMatrixAct_mul, coe_dualMatrix,
      Matrix.mul_nonsing_inv _ (by rw [Matrix.det_transpose]; exact A.det.isUnit),
      euclidMatrixAct_one, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]

/-- The reciprocal lattice of `A ℤ^d` is generated by `A^{-T} = (Aᵀ)⁻¹`. -/
theorem reciprocalLattice_matrixLattice (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    reciprocalLattice (matrixLattice A : Set (EuclideanSpace ℝ (Fin d))) =
      (matrixLattice (dualMatrix A) : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [← coe_dual_eq_reciprocalLattice, dual_matrixLattice]

theorem isEuclidLattice_reciprocalLattice {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsEuclidLattice Λ) : IsEuclidLattice (reciprocalLattice Λ) := by
  obtain ⟨A, rfl⟩ := hΛ
  rw [reciprocalLattice_matrixLattice]; exact isEuclidLattice_matrixLattice (dualMatrix A)

/-- Biduality of Euclidean lattices: `(Λ^*)^* = Λ`. -/
theorem reciprocalLattice_reciprocalLattice {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsEuclidLattice Λ) : reciprocalLattice (reciprocalLattice Λ) = Λ := by
  obtain ⟨A, rfl⟩ := hΛ
  rw [reciprocalLattice_matrixLattice, reciprocalLattice_matrixLattice, dualMatrix_dualMatrix]

theorem zero_mem_of_isEuclidLattice {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsEuclidLattice Λ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ Λ := by
  obtain ⟨A, rfl⟩ := hΛ; exact (matrixLattice A).zero_mem
theorem add_mem_of_isEuclidLattice {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsEuclidLattice Λ)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Λ) (hy : y ∈ Λ) : x + y ∈ Λ := by
  obtain ⟨A, rfl⟩ := hΛ; exact (matrixLattice A).add_mem hx hy
theorem neg_mem_of_isEuclidLattice {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsEuclidLattice Λ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Λ) : -x ∈ Λ := by
  obtain ⟨A, rfl⟩ := hΛ; exact (matrixLattice A).neg_mem hx
theorem sub_mem_of_isEuclidLattice {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsEuclidLattice Λ)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Λ) (hy : y ∈ Λ) : x - y ∈ Λ := by
  obtain ⟨A, rfl⟩ := hΛ; exact (matrixLattice A).sub_mem hx hy
theorem neg_eq_self_of_isEuclidLattice {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsEuclidLattice Λ) : -Λ = Λ := by
  ext x; exact ⟨fun hx ↦ by simpa using neg_mem_of_isEuclidLattice hΛ hx,
    fun hx ↦ Set.mem_neg.mpr (by simpa using neg_mem_of_isEuclidLattice hΛ hx)⟩

/-- Every Euclidean lattice in positive dimension contains a nonzero vector. -/
theorem exists_mem_ne_zero_of_isEuclidLattice {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hd : 0 < d) (hΛ : IsEuclidLattice Λ) : ∃ x ∈ Λ, x ≠ 0 := by
  obtain ⟨A, rfl⟩ := hΛ; let z : Fin d → ℤ := Pi.single ⟨0, hd⟩ 1
  refine ⟨euclidMatrixAct A.1 (intEuclidVec z), mem_matrixLattice_iff.mpr ⟨z, rfl⟩, fun h0 ↦ ?_⟩
  have hz0 : intEuclidVec z = 0 := (euclidGeneralLinearEquiv A).injective (by simpa using h0)
  have h10 : (1 : ℤ) = 0 := by
    simpa [z] using congrFun (intEuclidVec_injective (hz0.trans intEuclidVec_zero.symm)) ⟨0, hd⟩
  omega

/-- Every Euclidean lattice in positive dimension is infinite. -/
theorem infinite_of_isEuclidLattice {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hd : 0 < d) (hΛ : IsEuclidLattice Λ) : Λ.Infinite := by
  obtain ⟨A, rfl⟩ := hΛ
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℤ ↦ euclidMatrixAct A.1 (intEuclidVec (Pi.single ⟨0, hd⟩ n)))
    (fun m n hmn ↦ ?_) (fun n ↦ mem_matrixLattice_iff.mpr ⟨Pi.single ⟨0, hd⟩ n, rfl⟩)
  simpa using congrFun (intEuclidVec_injective ((euclidGeneralLinearEquiv A).injective hmn))
    ⟨0, hd⟩

/-- Closed fundamental domain `𝒫(Λ) = A [0, 1]^d` associated with a generating matrix `A`. -/
@[expose] def fundamentalDomain (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  euclidMatrixAct A.1 '' {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
theorem fundamentalDomain_def (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    fundamentalDomain A = euclidMatrixAct A.1 '' {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := rfl

/-- Half-open fundamental domain `A [0, 1)^d` associated with a generating matrix `A`. -/
@[expose] def halfOpenFundamentalDomain (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  euclidMatrixAct A.1 '' {x | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}
theorem halfOpenFundamentalDomain_def (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    halfOpenFundamentalDomain A = euclidMatrixAct A.1 '' {x | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1} := rfl

private theorem halfOpenFundamentalDomain_eq_zspan (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    halfOpenFundamentalDomain A = ZSpan.fundamentalDomain (matrixBasis A) := by
  have hstd : {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1} =
      ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin d) ℝ).toBasis := by
    ext x; simp [ZSpan.mem_fundamentalDomain]
  rw [halfOpenFundamentalDomain_def, hstd]
  exact ZSpan.map_fundamentalDomain (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (euclidGeneralLinearEquiv A).toLinearEquiv

private theorem fundamentalDomain_eq_parallelepiped (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    fundamentalDomain A = parallelepiped (matrixBasis A) := by
  ext y; rw [fundamentalDomain_def, parallelepiped_basis_eq, Set.mem_ofPred_eq]
  simp only [matrixBasis_repr_apply]
  refine ⟨?_, fun hy ↦ ⟨euclidMatrixAct (A⁻¹).1 y, hy, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩ i
    rw [← euclidMatrixAct_mul, Units.inv_mul, euclidMatrixAct_one]; exact hx i
  · rw [← euclidMatrixAct_mul, Units.mul_inv, euclidMatrixAct_one]

/-- The half-open parallelepiped `A [0, 1)^d` is an additive fundamental domain for `A ℤ^d`. -/
theorem isAddFundamentalDomain_halfOpenFundamentalDomain
    (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    MeasureTheory.IsAddFundamentalDomain (matrixLattice A)
      (halfOpenFundamentalDomain A) volume := by
  rw [matrixLattice_def, halfOpenFundamentalDomain_eq_zspan]
  exact ZSpan.isAddFundamentalDomain (matrixBasis A) volume

/-- The closed fundamental domain `A [0, 1]^d` agrees almost everywhere with `A [0, 1)^d`. -/
theorem fundamentalDomain_ae_eq_halfOpen (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    fundamentalDomain A =ᵐ[volume] halfOpenFundamentalDomain A := by
  rw [fundamentalDomain_eq_parallelepiped, halfOpenFundamentalDomain_eq_zspan]
  exact (ZSpan.fundamentalDomain_ae_parallelepiped (matrixBasis A) volume).symm

/-- Lattice translates of the closed fundamental domain `𝒫(Λ) = A [0, 1]^d` cover `ℝ^d`. -/
theorem iUnion_translate_fundamentalDomain (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    (⋃ l ∈ (matrixLattice A : Set (EuclideanSpace ℝ (Fin d))),
      (fun y ↦ l + y) '' fundamentalDomain A) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion₂.mpr ?_
  let l := ZSpan.floor (matrixBasis A) x
  refine ⟨(l : EuclideanSpace ℝ (Fin d)), l.2, x - (l : EuclideanSpace ℝ (Fin d)), ?_,
    add_sub_cancel _ _⟩
  have hsub : halfOpenFundamentalDomain A ⊆ fundamentalDomain A :=
    Set.image_mono fun _ hx i ↦ Set.Ico_subset_Icc_self (hx i)
  apply hsub; rw [halfOpenFundamentalDomain_eq_zspan]
  exact ZSpan.fract_mem_fundamentalDomain (matrixBasis A) x

private theorem vadd_set_eq_image_add (v : EuclideanSpace ℝ (Fin d))
    (s : Set (EuclideanSpace ℝ (Fin d))) : v +ᵥ s = (fun y ↦ v + y) '' s := by
  ext z; simp only [Set.mem_vadd_set, Set.mem_image, vadd_eq_add]

/-- Distinct lattice translates of `𝒫(Λ) = A [0, 1]^d` intersect in a Lebesgue-null set. -/
theorem volume_inter_translate_fundamentalDomain_eq_zero (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    {l l' : EuclideanSpace ℝ (Fin d)} (hl : l ∈ matrixLattice A) (hl' : l' ∈ matrixLattice A)
    (hne : l ≠ l') :
    volume (((fun y ↦ l + y) '' fundamentalDomain A) ∩
      ((fun y ↦ l' + y) '' fundamentalDomain A)) = 0 := by
  have hae : ∀ v : EuclideanSpace ℝ (Fin d),
      (fun y ↦ v + y) '' fundamentalDomain A =ᵐ[volume]
        (fun y ↦ v + y) '' halfOpenFundamentalDomain A := fun v ↦ by
    rw [Set.image_add_left, Set.image_add_left]
    exact (measurePreserving_add_left volume (-v)).quasiMeasurePreserving.preimage_ae_eq
      (fundamentalDomain_ae_eq_halfOpen A)
  rw [measure_congr ((hae l).inter (hae l'))]
  let g : matrixLattice A := ⟨l, hl⟩; let g' : matrixLattice A := ⟨l', hl'⟩
  have hne' : g ≠ g' := fun h ↦ hne (congrArg Subtype.val h)
  have hdisj : AEDisjoint volume (g +ᵥ halfOpenFundamentalDomain A)
      (g' +ᵥ halfOpenFundamentalDomain A) :=
    (isAddFundamentalDomain_halfOpenFundamentalDomain A).aedisjoint hne'
  change volume ((l +ᵥ halfOpenFundamentalDomain A) ∩ (l' +ᵥ halfOpenFundamentalDomain A)) = 0
    at hdisj
  rwa [vadd_set_eq_image_add, vadd_set_eq_image_add] at hdisj

/-- The closed fundamental domain `𝒫(Λ) = A [0, 1]^d` is also an additive fundamental domain for
`A ℤ^d` with respect to Lebesgue volume. -/
theorem isAddFundamentalDomain_fundamentalDomain (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    MeasureTheory.IsAddFundamentalDomain (matrixLattice A) (fundamentalDomain A) volume where
  nullMeasurableSet := (isAddFundamentalDomain_halfOpenFundamentalDomain A).nullMeasurableSet.congr
    (fundamentalDomain_ae_eq_halfOpen A).symm
  ae_covers := Filter.Eventually.of_forall fun x ↦ by
    let fl := ZSpan.floor (matrixBasis A) x
    refine ⟨⟨-(fl : EuclideanSpace ℝ (Fin d)), (matrixLattice A).neg_mem fl.2⟩, ?_⟩
    have hsub : halfOpenFundamentalDomain A ⊆ fundamentalDomain A :=
      Set.image_mono fun _ hx i ↦ Set.Ico_subset_Icc_self (hx i)
    apply hsub; rw [halfOpenFundamentalDomain_eq_zspan]
    exact (ZSpan.vadd_mem_fundamentalDomain (matrixBasis A) (-fl) x).mpr rfl
  aedisjoint g g' hne := by
    change volume (((g : EuclideanSpace ℝ (Fin d)) +ᵥ fundamentalDomain A) ∩
      ((g' : EuclideanSpace ℝ (Fin d)) +ᵥ fundamentalDomain A)) = 0
    rw [vadd_set_eq_image_add, vadd_set_eq_image_add]
    exact volume_inter_translate_fundamentalDomain_eq_zero A g.2 g'.2 (fun h ↦ hne (Subtype.ext h))

/-- Lebesgue volume of `A [0, 1)^d` equals `|det A|`. -/
theorem volume_halfOpenFundamentalDomain (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    volume (halfOpenFundamentalDomain A) = ENNReal.ofReal |A.1.det| := by
  have hstd : {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1} =
      ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin d) ℝ).toBasis := by
    ext x; simp [ZSpan.mem_fundamentalDomain]
  rw [halfOpenFundamentalDomain_def, hstd]
  change volume (euclidGeneralLinearEquiv A ''
    ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin d) ℝ).toBasis) = _
  rw [Measure.addHaar_image_continuousLinearEquiv, det_euclidGeneralLinearEquiv,
    OrthonormalBasis.volume_fundamentalDomain, mul_one]

/-- Lebesgue volume of `𝒫(Λ) = A [0, 1]^d` equals `|det A|`. -/
theorem volume_fundamentalDomain (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    volume (fundamentalDomain A) = ENNReal.ofReal |A.1.det| :=
  (measure_congr (fundamentalDomain_ae_eq_halfOpen A)).trans (volume_halfOpenFundamentalDomain A)

theorem volume_fundamentalDomain_pos (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    0 < volume (fundamentalDomain A) := by
  rw [volume_fundamentalDomain]; exact ENNReal.ofReal_pos.mpr (abs_pos.mpr A.det_ne_zero)

theorem volume_fundamentalDomain_lt_top (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    volume (fundamentalDomain A) < ⊤ := by
  rw [volume_fundamentalDomain]; exact ENNReal.ofReal_lt_top

/-- Two generating matrices of the same Euclidean lattice have equal absolute determinants. -/
theorem matrixLattice_eq_imp_abs_det_eq {A B : Matrix.GeneralLinearGroup (Fin d) ℝ}
    (h : (matrixLattice A : Set (EuclideanSpace ℝ (Fin d))) =
      (matrixLattice B : Set (EuclideanSpace ℝ (Fin d)))) :
    |A.1.det| = |B.1.det| := by
  have hsub : matrixLattice A = matrixLattice B := SetLike.ext' h
  have : MeasurableVAdd (matrixLattice A) (EuclideanSpace ℝ (Fin d)) :=
    (inferInstance : MeasurableVAdd (matrixLattice A).toAddSubgroup _)
  have : VAddInvariantMeasure (matrixLattice A) (EuclideanSpace ℝ (Fin d)) volume :=
    (inferInstance : VAddInvariantMeasure (matrixLattice A).toAddSubgroup _ volume)
  have hs := isAddFundamentalDomain_halfOpenFundamentalDomain A
  have ht : MeasureTheory.IsAddFundamentalDomain (matrixLattice A)
      (halfOpenFundamentalDomain B) volume :=
    hsub.symm ▸ isAddFundamentalDomain_halfOpenFundamentalDomain B
  have hvol : volume (halfOpenFundamentalDomain A) = volume (halfOpenFundamentalDomain B) :=
    hs.measure_eq ht
  rw [volume_halfOpenFundamentalDomain, volume_halfOpenFundamentalDomain] at hvol
  exact (ENNReal.ofReal_eq_ofReal_iff (abs_nonneg _) (abs_nonneg _)).mp hvol

/-- Density `|det A|⁻¹` of the Euclidean lattice generated by `A ∈ GL_d(ℝ)`. -/
@[expose] def matrixLatticeDensity (A : Matrix.GeneralLinearGroup (Fin d) ℝ) : ℝ := |A.1.det|⁻¹
theorem matrixLatticeDensity_def (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    matrixLatticeDensity A = |A.1.det|⁻¹ := rfl
theorem matrixLatticeDensity_pos (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    0 < matrixLatticeDensity A := inv_pos.mpr (abs_pos.mpr A.det_ne_zero)

/-- Generator-independent density of a Euclidean lattice `Λ ⊆ ℝ^d`. -/
@[expose] def latticeDensity (Λ : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  by classical exact if h : IsEuclidLattice Λ then matrixLatticeDensity h.choose else 0
theorem latticeDensity_matrixLattice (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    latticeDensity (matrixLattice A : Set (EuclideanSpace ℝ (Fin d))) = matrixLatticeDensity A := by
  classical rw [latticeDensity]; split_ifs with h
  · rw [matrixLatticeDensity_def, matrixLatticeDensity_def,
      matrixLattice_eq_imp_abs_det_eq h.choose_spec.symm]
  · exact absurd ⟨A, rfl⟩ h
theorem latticeDensity_pos {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsEuclidLattice Λ) : 0 < latticeDensity Λ := by
  obtain ⟨A, rfl⟩ := hΛ; rw [latticeDensity_matrixLattice]; exact matrixLatticeDensity_pos A

end EuclidLattices

/-! ### 2. Phase-space lattices, factorizations, planar repair, and rational lattices -/

section PhaseLattices

variable {d : ℕ}

/-- Embedding of an integer phase-space coordinate vector `z : Fin d ⊕ Fin d → ℤ` into
`ℝ^d × ℝ^d`. -/
@[expose] def intPhaseVec (z : Fin d ⊕ Fin d → ℤ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (intEuclidVec (z ∘ Sum.inl), intEuclidVec (z ∘ Sum.inr))
theorem intPhaseVec_def (z : Fin d ⊕ Fin d → ℤ) :
    intPhaseVec z = (intEuclidVec (z ∘ Sum.inl), intEuclidVec (z ∘ Sum.inr)) := rfl
@[simp] theorem phaseVecEquiv_intPhaseVec (z : Fin d ⊕ Fin d → ℤ) :
    phaseVecEquiv (intPhaseVec z) = fun i ↦ (z i : ℝ) := by ext k; cases k <;> rfl

/-- Phase-space lattice `ℒ = L ℤ^{2d} ⊆ ℝ^d × ℝ^d` generated by `L ∈ GL_{2d}(ℝ)`. -/
@[expose] def phaseLattice (L : Matrix.GeneralLinearGroup (Fin d ⊕ Fin d) ℝ) :
    Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  {p | ∃ z : Fin d ⊕ Fin d → ℤ, p = phaseMatrixAct L.1 (intPhaseVec z)}
theorem phaseLattice_def (L : Matrix.GeneralLinearGroup (Fin d ⊕ Fin d) ℝ) :
    phaseLattice L = {p | ∃ z : Fin d ⊕ Fin d → ℤ, p = phaseMatrixAct L.1 (intPhaseVec z)} := rfl
@[simp, grind =] theorem mem_phaseLattice_iff {L : Matrix.GeneralLinearGroup (Fin d ⊕ Fin d) ℝ}
    {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} :
    p ∈ phaseLattice L ↔ ∃ z : Fin d ⊕ Fin d → ℤ, p = phaseMatrixAct L.1 (intPhaseVec z) := Iff.rfl

/-- Predicate stating that `ℒ ⊆ ℝ^d × ℝ^d` is a full phase-space lattice `L ℤ^{2d}`. -/
@[expose] def IsPhaseLattice
    (ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ L : Matrix.GeneralLinearGroup (Fin d ⊕ Fin d) ℝ, ℒ = phaseLattice L
theorem isPhaseLattice_def (ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    IsPhaseLattice ℒ ↔ ∃ L : Matrix.GeneralLinearGroup (Fin d ⊕ Fin d) ℝ, ℒ = phaseLattice L :=
  Iff.rfl
theorem isPhaseLattice_phaseLattice (L : Matrix.GeneralLinearGroup (Fin d ⊕ Fin d) ℝ) :
    IsPhaseLattice (phaseLattice L) := ⟨L, rfl⟩

/-- Left multiplication in `GL_{2d}(ℝ)` acts on `phaseLattice` by `phaseMatrixAct`. -/
theorem phaseLattice_mul_eq_image (M N : Matrix.GeneralLinearGroup (Fin d ⊕ Fin d) ℝ) :
    phaseLattice (M * N) = phaseMatrixAct M.1 '' phaseLattice N := by
  ext p; refine ⟨?_, ?_⟩
  · rintro ⟨z, rfl⟩
    exact ⟨phaseMatrixAct N.1 (intPhaseVec z), ⟨z, rfl⟩, (phaseMatrixAct_mul M.1 N.1 _).symm⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩; exact ⟨z, (phaseMatrixAct_mul M.1 N.1 _).symm⟩

/-- Right multiplication by an integer unimodular matrix `U ∈ GL_{2d}(ℤ)` leaves `phaseLattice L`
unchanged. -/
theorem phaseLattice_mul_int_gl (L : Matrix.GeneralLinearGroup (Fin d ⊕ Fin d) ℝ)
    (U : Matrix.GeneralLinearGroup (Fin d ⊕ Fin d) ℤ) :
    phaseLattice (L * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) U) = phaseLattice L := by
  have hint : ∀ w : Fin d ⊕ Fin d → ℤ,
      phaseMatrixAct (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) U).1 (intPhaseVec w) =
        intPhaseVec (U.1 *ᵥ w) := fun w ↦ by
    have hmv : (U.1.map (Int.castRingHom ℝ)) *ᵥ (fun i ↦ (w i : ℝ)) =
        fun i ↦ ((U.1 *ᵥ w) i : ℝ) :=
      funext fun i ↦ (RingHom.map_mulVec (Int.castRingHom ℝ) U.1 w i).symm
    rw [phaseMatrixAct_def, phaseVecEquiv_intPhaseVec]
    change phaseVecEquiv.symm ((U.1.map (Int.castRingHom ℝ)) *ᵥ (fun i ↦ (w i : ℝ))) = _
    rw [hmv, ← phaseVecEquiv_intPhaseVec]; exact phaseVecEquiv.symm_apply_apply _
  ext p; refine ⟨?_, ?_⟩
  · rintro ⟨z, rfl⟩; rw [Units.val_mul, phaseMatrixAct_mul, hint]; exact ⟨U.1 *ᵥ z, rfl⟩
  · rintro ⟨z, rfl⟩; refine ⟨(U⁻¹).1 *ᵥ z, ?_⟩
    rw [Units.val_mul, phaseMatrixAct_mul, hint, mulVec_mulVec, Units.mul_inv, one_mulVec]

/-- Nonzero scalar multiple of the identity as an element of `GL_n(ℝ)`. -/
@[expose] def scalarGL (n : Type*) [DecidableEq n] [Fintype n] (α : ℝ) (hα : α ≠ 0) :
    Matrix.GeneralLinearGroup n ℝ :=
  Matrix.GeneralLinearGroup.scalar n (Units.mk0 α hα)
@[simp] theorem coe_scalarGL (n : Type*) [DecidableEq n] [Fintype n] (α : ℝ) (hα : α ≠ 0) :
    (scalarGL n α hα : Matrix n n ℝ) = α • (1 : Matrix n n ℝ) := by
  ext i j; by_cases hij : i = j <;> simp [scalarGL, hij]

/-- Invertible diagonal matrix `diag(δ) ∈ GL_n(ℝ)` from nowhere-vanishing entries `δ`. -/
@[expose] def diagonalGL {n : Type*} [DecidableEq n] [Fintype n]
    (δ : n → ℝ) (hδ : ∀ i, δ i ≠ 0) : Matrix.GeneralLinearGroup n ℝ where
  val := Matrix.diagonal δ
  inv := Matrix.diagonal fun i ↦ (δ i)⁻¹
  val_inv := by simp [Matrix.diagonal_mul_diagonal, mul_inv_cancel₀ (hδ _)]
  inv_val := by simp [Matrix.diagonal_mul_diagonal, inv_mul_cancel₀ (hδ _)]
@[simp] theorem coe_diagonalGL {n : Type*} [DecidableEq n] [Fintype n] (δ : n → ℝ)
    (hδ : ∀ i, δ i ≠ 0) : (diagonalGL δ hδ : Matrix n n ℝ) = Matrix.diagonal δ := rfl

/-- A phase-space lattice `ℒ ⊆ ℝ^{2d}` is symplectic-block-diagonal factorizable if
`ℒ = (S T) ℤ^{2d}` with `S ∈ Sp_{2d}(ℝ)` and `T = diag(A, B)` for `A, B ∈ GL_d(ℝ)`. -/
@[expose] def IsSymplecticFactorizableLattice
    (ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (S : Matrix.symplecticGroup (Fin d) ℝ) (A B : Matrix.GeneralLinearGroup (Fin d) ℝ),
    ℒ = phaseLattice (symplecticGroupToGL S * blockDiagGL A B)
theorem isSymplecticFactorizableLattice_def
    (ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    IsSymplecticFactorizableLattice ℒ ↔
      ∃ (S : Matrix.symplecticGroup (Fin d) ℝ) (A B : Matrix.GeneralLinearGroup (Fin d) ℝ),
        ℒ = phaseLattice (symplecticGroupToGL S * blockDiagGL A B) := Iff.rfl

/-- A phase-space lattice generated by `blockDiagGL A B` is the product `(A ℤ^d) × (B ℤ^d)`. -/
theorem phaseLattice_blockDiagGL (A B : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    phaseLattice (blockDiagGL A B) =
      (matrixLattice A : Set (EuclideanSpace ℝ (Fin d))) ×ˢ
        (matrixLattice B : Set (EuclideanSpace ℝ (Fin d))) := by
  ext ⟨x, ω⟩
  simp only [mem_phaseLattice_iff, Set.mem_prod, SetLike.mem_coe, mem_matrixLattice_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz⟩
    rw [coe_blockDiagGL, intPhaseVec_def, phaseMatrixAct_blockDiagMatrix, Prod.mk.injEq] at hz
    exact ⟨⟨z ∘ Sum.inl, hz.1⟩, ⟨z ∘ Sum.inr, hz.2⟩⟩
  · rintro ⟨⟨z₁, rfl⟩, ⟨z₂, rfl⟩⟩
    refine ⟨Sum.elim z₁ z₂, ?_⟩
    rw [coe_blockDiagGL, intPhaseVec_def, phaseMatrixAct_blockDiagMatrix]; rfl

/-- Image factorization `(S * diag(A, B)) ℤ^{2d} = S ((A ℤ^d) × (B ℤ^d))`. -/
theorem phaseLattice_symplectic_mul_blockDiagGL
    (S : Matrix.symplecticGroup (Fin d) ℝ) (A B : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    phaseLattice (symplecticGroupToGL S * blockDiagGL A B) =
      phaseMatrixAct S.1 ''
        ((matrixLattice A : Set (EuclideanSpace ℝ (Fin d))) ×ˢ
          (matrixLattice B : Set (EuclideanSpace ℝ (Fin d)))) := by
  rw [phaseLattice_mul_eq_image, coe_symplecticGroupToGL, phaseLattice_blockDiagGL]

/-- Ambient semi-discrete inclusion `(S * diag(A, B)) ℤ^{2d} ⊆ S (ℝ^d × (B ℤ^d))`. -/
theorem phaseLattice_symplectic_mul_blockDiagGL_subset
    (S : Matrix.symplecticGroup (Fin d) ℝ) (A B : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    phaseLattice (symplecticGroupToGL S * blockDiagGL A B) ⊆
      phaseMatrixAct S.1 '' (Set.univ ×ˢ (matrixLattice B : Set (EuclideanSpace ℝ (Fin d)))) := by
  rw [phaseLattice_symplectic_mul_blockDiagGL]
  exact Set.image_mono (Set.prod_mono (Set.subset_univ _) Subset.rfl)

/-- A phase-space lattice `ℒ ⊆ ℝ^{2d}` is symplectic if `ℒ = (α S) ℤ^{2d}` for some `α > 0` and
`S ∈ Sp_{2d}(ℝ)`. -/
@[expose] def IsSymplecticPhaseLattice
    (ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (α : ℝ) (hα : 0 < α) (S : Matrix.symplecticGroup (Fin d) ℝ),
    ℒ = phaseLattice (scalarGL (Fin d ⊕ Fin d) α hα.ne' * symplecticGroupToGL S)
theorem isSymplecticPhaseLattice_def
    (ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    IsSymplecticPhaseLattice ℒ ↔
      ∃ (α : ℝ) (hα : 0 < α) (S : Matrix.symplecticGroup (Fin d) ℝ),
        ℒ = phaseLattice (scalarGL (Fin d ⊕ Fin d) α hα.ne' * symplecticGroupToGL S) := Iff.rfl

theorem phaseLattice_scalarGL_mul_symplectic (α : ℝ) (hα : α ≠ 0)
    (S : Matrix.symplecticGroup (Fin d) ℝ) :
    phaseLattice (scalarGL (Fin d ⊕ Fin d) α hα * symplecticGroupToGL S) =
      {p | ∃ z : Fin d ⊕ Fin d → ℤ, p = phaseMatrixAct (α • S.1) (intPhaseVec z)} := by
  have hmat : (scalarGL (Fin d ⊕ Fin d) α hα * symplecticGroupToGL S).1 = α • S.1 := by
    rw [Units.val_mul, coe_scalarGL, coe_symplecticGroupToGL, smul_mul_assoc, one_mul]
  simp [phaseLattice_def, hmat]

/-- Allowing any nonzero real scale `α ≠ 0` defines the same class of symplectic phase-space
lattices as restricting to `α > 0`. -/
theorem isSymplecticPhaseLattice_iff_ne_zero
    (ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    IsSymplecticPhaseLattice ℒ ↔
      ∃ (α : ℝ) (hα : α ≠ 0) (S : Matrix.symplecticGroup (Fin d) ℝ),
        ℒ = phaseLattice (scalarGL (Fin d ⊕ Fin d) α hα * symplecticGroupToGL S) := by
  refine ⟨fun ⟨α, hα, S, hℒ⟩ ↦ ⟨α, hα.ne', S, hℒ⟩, fun ⟨α, hα, S, hℒ⟩ ↦ ?_⟩
  refine ⟨|α|, abs_pos.mpr hα, S, ?_⟩
  rw [hℒ, phaseLattice_scalarGL_mul_symplectic, phaseLattice_scalarGL_mul_symplectic]
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · rw [abs_of_neg hneg]
    have hmz : ∀ z : Fin d ⊕ Fin d → ℤ, intPhaseVec (-z) = -intPhaseVec z := fun z ↦ by
      ext i <;> simp [intPhaseVec_def]
    ext p; exact ⟨fun ⟨z, hz⟩ ↦ ⟨-z, by
        rw [hz, hmz, phaseMatrixAct_neg, phaseMatrixAct_smul_left, phaseMatrixAct_smul_left,
          neg_smul, neg_neg]⟩,
      fun ⟨z, hz⟩ ↦ ⟨-z, by
        rw [hz, hmz, phaseMatrixAct_neg, phaseMatrixAct_smul_left, phaseMatrixAct_smul_left,
          neg_smul]⟩⟩
  · rw [abs_of_pos hpos]

/-- Every symplectic phase-space lattice admits a symplectic-block-diagonal factorization
`L = S * diag(α I_d, α I_d)`. -/
theorem IsSymplecticPhaseLattice.isSymplecticFactorizableLattice
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hℒ : IsSymplecticPhaseLattice ℒ) : IsSymplecticFactorizableLattice ℒ := by
  obtain ⟨α, hα, S, rfl⟩ := hℒ
  refine ⟨S, scalarGL (Fin d) α hα.ne', scalarGL (Fin d) α hα.ne', ?_⟩
  have hblk : blockDiagGL (scalarGL (Fin d) α hα.ne') (scalarGL (Fin d) α hα.ne') =
      scalarGL (Fin d ⊕ Fin d) α hα.ne' := by
    apply Units.ext; rw [coe_blockDiagGL, coe_scalarGL, coe_scalarGL, blockDiagMatrix_def,
      ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
  rw [hblk, scalarGL, Matrix.GeneralLinearGroup.scalar_commute]

/-- A phase-space lattice `ℒ ⊆ ℝ^{2d}` is separable if `ℒ = Λ₁ × Λ₂` for Euclidean lattices
`Λ₁, Λ₂ ⊆ ℝ^d`. -/
@[expose] def IsSeparablePhaseLattice
    (ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ Λ₁ Λ₂ : Set (EuclideanSpace ℝ (Fin d)),
    IsEuclidLattice Λ₁ ∧ IsEuclidLattice Λ₂ ∧ ℒ = Λ₁ ×ˢ Λ₂
theorem isSeparablePhaseLattice_def
    (ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    IsSeparablePhaseLattice ℒ ↔
      ∃ Λ₁ Λ₂ : Set (EuclideanSpace ℝ (Fin d)),
        IsEuclidLattice Λ₁ ∧ IsEuclidLattice Λ₂ ∧ ℒ = Λ₁ ×ˢ Λ₂ := Iff.rfl

/-- Every separable phase-space lattice is symplectic-block-diagonal factorizable (`S = I_{2d}`). -/
theorem IsSeparablePhaseLattice.isSymplecticFactorizableLattice
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hℒ : IsSeparablePhaseLattice ℒ) : IsSymplecticFactorizableLattice ℒ := by
  obtain ⟨_, _, ⟨A, rfl⟩, ⟨B, rfl⟩, rfl⟩ := hℒ
  exact ⟨1, A, B, by rw [map_one, one_mul, phaseLattice_blockDiagGL]⟩

/-- A phase-space lattice `ℒ ⊆ ℝ^{2d}` is rectangular if it is generated by an invertible diagonal
matrix. -/
@[expose] def IsRectangularPhaseLattice
    (ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (δ : Fin d ⊕ Fin d → ℝ) (hδ : ∀ i, δ i ≠ 0), ℒ = phaseLattice (diagonalGL δ hδ)
theorem isRectangularPhaseLattice_def
    (ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    IsRectangularPhaseLattice ℒ ↔
      ∃ (δ : Fin d ⊕ Fin d → ℝ) (hδ : ∀ i, δ i ≠ 0), ℒ = phaseLattice (diagonalGL δ hδ) :=
  Iff.rfl

/-- Every rectangular phase-space lattice is separable. -/
theorem IsRectangularPhaseLattice.isSeparablePhaseLattice
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hℒ : IsRectangularPhaseLattice ℒ) : IsSeparablePhaseLattice ℒ := by
  obtain ⟨δ, hδ, rfl⟩ := hℒ
  let A := diagonalGL (δ ∘ Sum.inl) (fun i ↦ hδ (Sum.inl i))
  let B := diagonalGL (δ ∘ Sum.inr) (fun i ↦ hδ (Sum.inr i))
  have hdiag : diagonalGL δ hδ = blockDiagGL A B := by
    ext i j; cases i <;> cases j <;> simp [A, B, blockDiagMatrix_def, Matrix.diagonal_apply]
  exact ⟨matrixLattice A, matrixLattice B, isEuclidLattice_matrixLattice A,
    isEuclidLattice_matrixLattice B, by rw [hdiag, phaseLattice_blockDiagGL]⟩

/-- Every rectangular phase-space lattice is symplectic-block-diagonal factorizable. -/
theorem IsRectangularPhaseLattice.isSymplecticFactorizableLattice
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hℒ : IsRectangularPhaseLattice ℒ) : IsSymplecticFactorizableLattice ℒ :=
  hℒ.isSeparablePhaseLattice.isSymplecticFactorizableLattice

/-- Scaled integer lattice `α ℤ^d ⊆ ℝ^d`. -/
@[expose] def scaledIntLattice (d : ℕ) (α : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∃ z : Fin d → ℤ, x = α • intEuclidVec z}
theorem scaledIntLattice_def (d : ℕ) (α : ℝ) :
    scaledIntLattice d α = {x | ∃ z : Fin d → ℤ, x = α • intEuclidVec z} := rfl
@[simp, grind =] theorem mem_scaledIntLattice_iff {d : ℕ} {α : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ scaledIntLattice d α ↔ ∃ z : Fin d → ℤ, x = α • intEuclidVec z := Iff.rfl

/-- Scaled integer product lattice `α ℤ^d × β ℤ^d ⊆ ℝ^d × ℝ^d`. -/
@[expose] def scaledIntPhaseLattice (d : ℕ) (α β : ℝ) :
    Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  scaledIntLattice d α ×ˢ scaledIntLattice d β
theorem scaledIntPhaseLattice_def (d : ℕ) (α β : ℝ) :
    scaledIntPhaseLattice d α β = scaledIntLattice d α ×ˢ scaledIntLattice d β := rfl

theorem scaledIntLattice_eq_matrixLattice (d : ℕ) {α : ℝ} (hα : α ≠ 0) :
    scaledIntLattice d α =
      (matrixLattice (scalarGL (Fin d) α hα) : Set (EuclideanSpace ℝ (Fin d))) := by
  ext x; simp [scaledIntLattice, mem_matrixLattice_iff, euclidMatrixAct_smul_left]

theorem isEuclidLattice_scaledIntLattice (d : ℕ) {α : ℝ} (hα : α ≠ 0) :
    IsEuclidLattice (scaledIntLattice d α) := by
  rw [scaledIntLattice_eq_matrixLattice d hα]; exact isEuclidLattice_matrixLattice _

theorem reciprocalLattice_scaledIntLattice (d : ℕ) {α : ℝ} (hα : α ≠ 0) :
    reciprocalLattice (scaledIntLattice d α) = scaledIntLattice d α⁻¹ := by
  rw [scaledIntLattice_eq_matrixLattice d hα, reciprocalLattice_matrixLattice,
    scaledIntLattice_eq_matrixLattice d (inv_ne_zero hα)]
  have hdual : dualMatrix (scalarGL (Fin d) α hα) = scalarGL (Fin d) α⁻¹ (inv_ne_zero hα) := by
    apply Units.ext
    rw [coe_dualMatrix, coe_scalarGL, coe_scalarGL, Matrix.transpose_smul, Matrix.transpose_one]
    exact Matrix.inv_eq_right_inv
      (by rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hα, one_smul])
  rw [hdual]

/-- For nonzero `α, β`, the scaled integer product `α ℤ^d × β ℤ^d` is a separable phase-space
lattice. -/
theorem isSeparablePhaseLattice_scaledIntPhaseLattice (d : ℕ) {α β : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    IsSeparablePhaseLattice (scaledIntPhaseLattice d α β) :=
  ⟨scaledIntLattice d α, scaledIntLattice d β,
    isEuclidLattice_scaledIntLattice d hα, isEuclidLattice_scaledIntLattice d hβ, rfl⟩

/-- Counterexamples for planar lattices (`d = 1`) showing that `(det L)⁻¹ • L` need not lie in
`Sp_2(ℝ)` when `det L > 0`, and that when `det L < 0` no real scalar multiple of `L` lies in
`Sp_2(ℝ)`. -/
theorem exists_gl_two_inv_det_smul_not_symplectic :
    (∃ L : Matrix.GeneralLinearGroup (Fin 1 ⊕ Fin 1) ℝ,
      0 < L.1.det ∧ (L.1.det)⁻¹ • L.1 ∉ Matrix.symplecticGroup (Fin 1) ℝ) ∧
    (∃ L : Matrix.GeneralLinearGroup (Fin 1 ⊕ Fin 1) ℝ,
      L.1.det < 0 ∧ ∀ c : ℝ, c • L.1 ∉ Matrix.symplecticGroup (Fin 1) ℝ) := by
  constructor
  · let L := scalarGL (Fin 1 ⊕ Fin 1) 2 two_ne_zero
    have hdet : L.1.det = 4 := by simp [L]; norm_num
    refine ⟨L, by linarith, ?_⟩
    rw [symplecticGroup_fin_one_iff_det_eq_one, Matrix.det_smul, hdet]; norm_num
  · let δ : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
    have hδ : ∀ i, δ i ≠ 0 := by rintro (i | i) <;> simp [δ]
    let L := diagonalGL δ hδ
    have hdet : L.1.det = -1 := by simp [L, δ, Matrix.det_diagonal, Fintype.prod_sum_type]
    refine ⟨L, by linarith, fun c hc ↦ ?_⟩
    rw [symplecticGroup_fin_one_iff_det_eq_one, Matrix.det_smul, hdet] at hc
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.reduceAdd] at hc; nlinarith [sq_nonneg c]

/-- Repaired planar symplectic factorization (`d = 1`): for every `L ∈ GL_2(ℝ)`, setting
`β = √|det L| > 0`, there exists `S ∈ Sp_2(ℝ)` generating the same phase-space lattice
`L ℤ^2 = (β S) ℤ^2`. -/
theorem exists_symplectic_factorization_fin_one
    (L : Matrix.GeneralLinearGroup (Fin 1 ⊕ Fin 1) ℝ) :
    0 < Real.sqrt |L.1.det| ∧
      ∃ S : Matrix.symplecticGroup (Fin 1) ℝ,
        phaseLattice L =
          phaseLattice (scalarGL (Fin 1 ⊕ Fin 1) (Real.sqrt |L.1.det|)
            (Real.sqrt_pos.mpr (abs_pos.mpr L.det_ne_zero)).ne' * symplecticGroupToGL S) := by
  have habs : 0 < |L.1.det| := abs_pos.mpr L.det_ne_zero
  have hβ : 0 < Real.sqrt |L.1.det| := Real.sqrt_pos.mpr habs
  refine ⟨hβ, ?_⟩
  let δZ : Fin 1 ⊕ Fin 1 → ℤ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  let UZ : Matrix.GeneralLinearGroup (Fin 1 ⊕ Fin 1) ℤ :=
    { val := Matrix.diagonal δZ
      inv := Matrix.diagonal δZ
      val_inv := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [δZ]
      inv_val := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [δZ] }
  let L' : Matrix.GeneralLinearGroup (Fin 1 ⊕ Fin 1) ℝ :=
    if 0 < L.1.det then L else L * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) UZ
  have hlat : phaseLattice L = phaseLattice L' := by
    dsimp only [L']; split_ifs with hpos
    · rfl
    · exact (phaseLattice_mul_int_gl L UZ).symm
  have hdet' : L'.1.det = |L.1.det| := by
    dsimp only [L']; split_ifs with hpos
    · exact (abs_of_pos hpos).symm
    · have hneg : L.1.det < 0 := lt_of_le_of_ne (not_lt.mp hpos) L.det_ne_zero
      have hUdet : (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) UZ).1.det = -1 := by
        have hre := Matrix.det_reindex_self (finSumFinEquiv (m := 1) (n := 1))
          (UZ.1.map (Int.castRingHom ℝ))
        have h0 : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 := rfl
        have h1 : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 := rfl
        rw [Matrix.det_fin_two] at hre
        change (UZ.1.map (Int.castRingHom ℝ)).det = -1
        rw [← hre]; simp [UZ, δZ, h0, h1]
      rw [Units.val_mul, Matrix.det_mul, hUdet, abs_of_neg hneg]; ring
  let Smat : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := (Real.sqrt |L.1.det|)⁻¹ • L'.1
  have hS : Smat ∈ Matrix.symplecticGroup (Fin 1) ℝ := by
    rw [symplecticGroup_fin_one_iff_det_eq_one, Matrix.det_smul, hdet']
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.reduceAdd, inv_pow, Real.sq_sqrt habs.le]
    exact inv_mul_cancel₀ habs.ne'
  refine ⟨⟨Smat, hS⟩, ?_⟩
  rw [hlat]; congr 1; apply Units.ext
  rw [Units.val_mul, coe_scalarGL, coe_symplecticGroupToGL, smul_mul_assoc, one_mul]
  dsimp only [Smat]; rw [smul_smul, mul_inv_cancel₀ hβ.ne', one_smul]

/-- Every phase-space lattice in `ℝ^2` (`d = 1`) is a symplectic phase-space lattice. -/
theorem isSymplecticPhaseLattice_phaseLattice_fin_one
    (L : Matrix.GeneralLinearGroup (Fin 1 ⊕ Fin 1) ℝ) :
    IsSymplecticPhaseLattice (phaseLattice L) := by
  obtain ⟨hβ, S, hS⟩ := exists_symplectic_factorization_fin_one L
  exact ⟨Real.sqrt |L.1.det|, hβ, S, hS⟩

/-- Phase-space lattice in `ℝ^{2d}` generated by a rational invertible matrix `L ∈ GL_{2d}(ℚ)`. -/
@[expose] def phaseLatticeOfRat (L : Matrix.GeneralLinearGroup (Fin d ⊕ Fin d) ℚ) :
    Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  phaseLattice (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) L)
theorem phaseLatticeOfRat_def (L : Matrix.GeneralLinearGroup (Fin d ⊕ Fin d) ℚ) :
    phaseLatticeOfRat L = phaseLattice (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) L) := rfl

/-- Every phase-space lattice generated by a rational invertible matrix `L ∈ GL_{2d}(ℚ)` is
contained in a rectangular (and hence separable) phase-space lattice. -/
theorem exists_rectangular_superset_of_rat (L : Matrix.GeneralLinearGroup (Fin d ⊕ Fin d) ℚ) :
    ∃ 𝒟 : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      IsRectangularPhaseLattice 𝒟 ∧ IsSeparablePhaseLattice 𝒟 ∧ phaseLatticeOfRat L ⊆ 𝒟 := by
  let P : Fin d ⊕ Fin d → ℕ := fun i ↦ ∏ j : Fin d ⊕ Fin d, (L.1 i j).den
  have hPpos : ∀ i, 0 < P i := fun i ↦ Finset.prod_pos fun j _ ↦ (L.1 i j).den_pos
  let δ : Fin d ⊕ Fin d → ℝ := fun i ↦ ((P i : ℝ))⁻¹
  have hδ : ∀ i, δ i ≠ 0 := fun i ↦ inv_ne_zero (Nat.cast_ne_zero.mpr (hPpos i).ne')
  let C : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℤ :=
    Matrix.of fun i j ↦ (L.1 i j).num * ∏ k ∈ Finset.univ.erase j, ((L.1 i k).den : ℤ)
  have hentry : ∀ i j : Fin d ⊕ Fin d, (L.1 i j : ℝ) = δ i * (C i j : ℝ) := fun i j ↦ by
    have hsplit : (P i : ℝ) =
        ((L.1 i j).den : ℝ) * ∏ k ∈ Finset.univ.erase j, ((L.1 i k).den : ℝ) := by
      exact_mod_cast (Finset.mul_prod_erase Finset.univ (fun k ↦ (L.1 i k).den)
        (Finset.mem_univ j)).symm
    have herase : (∏ k ∈ Finset.univ.erase j, ((L.1 i k).den : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ Nat.cast_ne_zero.mpr (L.1 i k).den_pos.ne'
    have hden : ((L.1 i j).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (L.1 i j).den_pos.ne'
    rw [Rat.cast_def]; dsimp only [δ, C, Matrix.of_apply]; push_cast
    rw [hsplit]; field_simp [hden, herase]
  let 𝒟 := phaseLattice (diagonalGL δ hδ)
  have hrect : IsRectangularPhaseLattice 𝒟 := ⟨δ, hδ, rfl⟩
  refine ⟨𝒟, hrect, hrect.isSeparablePhaseLattice, ?_⟩
  rintro p ⟨z, rfl⟩; refine ⟨C *ᵥ z, ?_⟩
  rw [phaseMatrixAct_def, phaseMatrixAct_def, phaseVecEquiv_intPhaseVec,
    phaseVecEquiv_intPhaseVec]
  congr 1; ext i; rw [coe_diagonalGL, Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec, dotProduct]
  change ∑ j, ((L.1 i j : ℚ) : ℝ) * (z j : ℝ) = δ i * ((∑ j, C i j * z j : ℤ) : ℝ)
  push_cast; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hentry i j, mul_assoc]

end PhaseLattices

end Papers.arxiv_2207_05628
