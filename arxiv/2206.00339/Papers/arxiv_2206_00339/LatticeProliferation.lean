module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Per Lötstedt, Sonja Mathias, "Adaptive time integration of mechanical forces in center-based models
for biological cell populations", arXiv:2206.00339 (v3), https://arxiv.org/abs/2206.00339. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2206_00339.Integration
public import Mathlib.Data.Matrix.Block

/-!
# Cartesian Lattice Spectra and Two-Cell Relaxation Bridges

End-to-end center-based model bridges for:
1. 1D and general `d = d₀ + 1`-dimensional (`d = 1, 2, 3`) Cartesian equilibrium lattices with
   fixed boundary layers, coordinate-first block-diagonalization (`gp • blockDiagonal B`), and
   exact extremal eigenvalues (`eq:eiglarge`, `eq:eigsmall`), plus axial `unitDir3D` angles
   (`main.tex:789`) and a concrete 3D (`N = 2`) cubic CBM witness.
2. Clean two-cell 3D relaxation analytical stability step `Δt_s = 1 / g'(s)` (Section 4.1).

## Main declarations

- Spectral helpers: `minEigenvalue_reindex`, `maxEigenvalue_reindex`,
  `isSymm_blockDiagonal_const`, `minEigenvalue_blockDiagonal_const`,
  `maxEigenvalue_blockDiagonal_const`.
- 1D Cartesian lattice: `cartesianLattice1D`, `cartesianBdry1D`, `prodFinOneEquiv`,
  `cbmJacobian_cartesianLattice1D`, `systemForce_cartesianLattice1D_eq_zero`,
  `cartesianLattice1D_extremal_eigenvalues`.
- General `d = d₀ + 1` Cartesian lattice: `gridIndexEquiv`, `BdryGrid`, `cartesianLatticeGrid`,
  `cartesianBdryGrid`, `cartesianCoordEquiv`, `systemForce_cartesianLatticeGrid_eq_zero`,
  `cbmJacobian_cartesianLatticeGrid_blockDiagonal`, `cartesianLatticeGrid_extremal_eigenvalues`,
  `cartesianLattice2D_extremal_eigenvalues`, `cartesianLattice3D_extremal_eigenvalues`,
  `cartesian_axis_unitDir3D`, `witness_cartesianLattice3D_cubic`.
- Two-cell relaxation: `twoCell_rest_stability_dt`.

## Source correspondence

- `arXiv:2206.00339v3`: Section 3.1.2 (, ,
  `main.tex:787–808`) and Section 4.1 (`\Delta t_s = 1 / g'(s)`, `main.tex:1716`).

## Formalization Notes

None.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2206_00339

/-! ### 1. Spectral Helpers for Reindexing and Repeated Block-Diagonal Matrices -/

section SpectralHelpers

private lemma dotProduct_comp_equiv {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    (u v : n → ℝ) : dotProduct (u ∘ e) (v ∘ e) = dotProduct u v := by
  simp only [dotProduct, Function.comp_apply]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

private lemma dotProduct_reindex_mulVec {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    (A : Matrix m m ℝ) (c : n → ℝ) :
    dotProduct (c ∘ e) (A *ᵥ (c ∘ e)) = dotProduct c (A.reindex e e *ᵥ c) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp_apply]
  refine Fintype.sum_equiv e _ _ fun i ↦ ?_
  congr 1; exact Fintype.sum_equiv e _ _ fun j ↦ by simp

private lemma dotProduct_reindex_symm_mulVec {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    (A : Matrix m m ℝ) (c : m → ℝ) :
    dotProduct (c ∘ e.symm) (A.reindex e e *ᵥ (c ∘ e.symm)) = dotProduct c (A *ᵥ c) := by
  have h := (dotProduct_reindex_mulVec e A (c ∘ e.symm)).symm
  have hcomp : (c ∘ e.symm) ∘ e = c := funext fun i ↦ by simp
  rwa [hcomp] at h

/-- Reindexing a symmetric matrix by an index equivalence preserves `minEigenvalue`. -/
theorem minEigenvalue_reindex {m n : Type*} [Fintype m] [Fintype n] [Nonempty m]
    {A : Matrix m m ℝ} (hA : A.IsSymm) (e : m ≃ n) :
    have : Nonempty n := ⟨e (Classical.arbitrary m)⟩
    (hA.reindex e).minEigenvalue = hA.minEigenvalue := by
  have : Nonempty n := ⟨e (Classical.arbitrary m)⟩
  refine le_antisymm ?_ ?_
  · refine hA.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    have h := (hA.reindex e).minEigenvalue_mul_dotProduct_le (c ∘ e.symm)
    rwa [dotProduct_comp_equiv e.symm c c, dotProduct_reindex_symm_mulVec e A c] at h
  · refine (hA.reindex e).le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    have h := hA.minEigenvalue_mul_dotProduct_le (c ∘ e)
    rwa [dotProduct_comp_equiv e c c, dotProduct_reindex_mulVec e A c] at h

/-- Reindexing a symmetric matrix by an index equivalence preserves `maxEigenvalue`. -/
theorem maxEigenvalue_reindex {m n : Type*} [Fintype m] [Fintype n] [Nonempty m]
    {A : Matrix m m ℝ} (hA : A.IsSymm) (e : m ≃ n) :
    have : Nonempty n := ⟨e (Classical.arbitrary m)⟩
    (hA.reindex e).maxEigenvalue = hA.maxEigenvalue := by
  have : Nonempty n := ⟨e (Classical.arbitrary m)⟩
  refine le_antisymm ?_ ?_
  · refine (hA.reindex e).maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    have h := hA.dotProduct_mulVec_le_maxEigenvalue_mul (c ∘ e)
    rwa [dotProduct_comp_equiv e c c, dotProduct_reindex_mulVec e A c] at h
  · refine hA.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    have h := (hA.reindex e).dotProduct_mulVec_le_maxEigenvalue_mul (c ∘ e.symm)
    rwa [dotProduct_comp_equiv e.symm c c, dotProduct_reindex_symm_mulVec e A c] at h

/-- Symmetry of a constant block-diagonal matrix `Matrix.blockDiagonal (fun _ : o ↦ B)`. -/
theorem isSymm_blockDiagonal_const {m o : Type*} [DecidableEq o] {B : Matrix m m ℝ}
    (hB : B.IsSymm) : (Matrix.blockDiagonal (fun _ : o ↦ B)).IsSymm := by
  refine Matrix.IsSymm.ext fun ⟨i, k⟩ ⟨j, l⟩ ↦ ?_
  by_cases hkl : k = l
  · subst hkl; simp [Matrix.blockDiagonal_apply, hB.apply]
  · simp [Matrix.blockDiagonal_apply, hkl, Ne.symm hkl]

private lemma blockDiagonal_const_mulVec {m o : Type*} [Fintype m] [Fintype o] [DecidableEq o]
    (B : Matrix m m ℝ) (c : m × o → ℝ) (i : m) (k : o) :
    (Matrix.blockDiagonal (fun _ : o ↦ B) *ᵥ c) (i, k) = (B *ᵥ fun j ↦ c (j, k)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [hlk.symm]) (by simp)]
  simp

private lemma dotProduct_blockDiagonal_const {m o : Type*} [Fintype m] [Fintype o] [DecidableEq o]
    (B : Matrix m m ℝ) (c : m × o → ℝ) :
    dotProduct c (Matrix.blockDiagonal (fun _ : o ↦ B) *ᵥ c) =
      ∑ k : o, dotProduct (fun i ↦ c (i, k)) (B *ᵥ fun j ↦ c (j, k)) := by
  simp only [dotProduct, Fintype.sum_prod_type, blockDiagonal_const_mulVec]
  exact Finset.sum_comm

private lemma dotProduct_slice_one {m o : Type*} [Fintype m] [Fintype o] [DecidableEq o]
    (k₀ : o) {v : m → ℝ} (hv1 : dotProduct v v = 1) :
    let c : m × o → ℝ := fun p ↦ if p.2 = k₀ then v p.1 else 0
    dotProduct c c = 1 := by
  intro c
  simp only [dotProduct, Fintype.sum_prod_type, c]
  rw [Finset.sum_comm, Finset.sum_eq_single k₀ (fun x _ hx ↦ by simp [hx]) (by simp)]
  simpa [dotProduct] using hv1

/-- Minimum eigenvalue of a repeated block-diagonal matrix `Matrix.blockDiagonal (fun _ : o ↦ B)`
with nonempty `o` equals `hB.minEigenvalue`. -/
theorem minEigenvalue_blockDiagonal_const {m o : Type*} [Fintype m] [Fintype o] [DecidableEq o]
    [Nonempty m] [Nonempty o] {B : Matrix m m ℝ} (hB : B.IsSymm) :
    (isSymm_blockDiagonal_const (o := o) hB).minEigenvalue = hB.minEigenvalue := by
  let M := Matrix.blockDiagonal (fun _ : o ↦ B)
  have hM := isSymm_blockDiagonal_const (o := o) hB
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv1, heig⟩ := hB.exists_unit_eigenvector_minEigenvalue
    let k₀ : o := Classical.arbitrary o
    let c : m × o → ℝ := fun p ↦ if p.2 = k₀ then v p.1 else 0
    have hc1 : dotProduct c c = 1 := dotProduct_slice_one k₀ hv1
    have hMc : dotProduct c (M *ᵥ c) = hB.minEigenvalue := by
      rw [dotProduct_blockDiagonal_const,
        Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [c, hk]) (by simp)]
      have hslice : (fun j : m ↦ c (j, k₀)) = v := funext fun j ↦ by simp [c]
      simp only [hslice, heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
    have hle := hM.minEigenvalue_mul_dotProduct_le c
    rwa [hc1, mul_one, hMc] at hle
  · refine hM.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    rw [dotProduct_blockDiagonal_const]
    have hc : dotProduct c c = ∑ k : o, dotProduct (fun i ↦ c (i, k)) (fun i ↦ c (i, k)) := by
      simp only [dotProduct, Fintype.sum_prod_type]; exact Finset.sum_comm
    rw [hc, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ hB.minEigenvalue_mul_dotProduct_le (fun i ↦ c (i, k))

/-- Maximum eigenvalue of a repeated block-diagonal matrix `Matrix.blockDiagonal (fun _ : o ↦ B)`
with nonempty `o` equals `hB.maxEigenvalue`. -/
theorem maxEigenvalue_blockDiagonal_const {m o : Type*} [Fintype m] [Fintype o] [DecidableEq o]
    [Nonempty m] [Nonempty o] {B : Matrix m m ℝ} (hB : B.IsSymm) :
    (isSymm_blockDiagonal_const (o := o) hB).maxEigenvalue = hB.maxEigenvalue := by
  let M := Matrix.blockDiagonal (fun _ : o ↦ B)
  have hM := isSymm_blockDiagonal_const (o := o) hB
  refine le_antisymm ?_ ?_
  · refine hM.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    rw [dotProduct_blockDiagonal_const]
    have hc : dotProduct c c = ∑ k : o, dotProduct (fun i ↦ c (i, k)) (fun i ↦ c (i, k)) := by
      simp only [dotProduct, Fintype.sum_prod_type]; exact Finset.sum_comm
    rw [hc, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ hB.dotProduct_mulVec_le_maxEigenvalue_mul (fun i ↦ c (i, k))
  · obtain ⟨v, hv1, heig⟩ := hB.exists_unit_eigenvector_maxEigenvalue
    let k₀ : o := Classical.arbitrary o
    let c : m × o → ℝ := fun p ↦ if p.2 = k₀ then v p.1 else 0
    have hc1 : dotProduct c c = 1 := dotProduct_slice_one k₀ hv1
    have hMc : dotProduct c (M *ᵥ c) = hB.maxEigenvalue := by
      rw [dotProduct_blockDiagonal_const,
        Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [c, hk]) (by simp)]
      have hslice : (fun j : m ↦ c (j, k₀)) = v := funext fun j ↦ by simp [c]
      simp only [hslice, heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
    have hle := hM.dotProduct_mulVec_le_maxEigenvalue_mul c
    rwa [hc1, mul_one, hMc] at hle

end SpectralHelpers

/-! ### 2. Cartesian 1D CBM Lattice Bridge (`eq:eiglarge`, `eq:eigsmall`) -/

section Cartesian1D

/-- 1D Cartesian equilibrium cell positions `x_i = (i + 1) * s` (`i : Fin N`). -/
noncomputable def cartesianLattice1D (N : ℕ) (s : ℝ) : EuclideanSpace ℝ (Fin N × Fin 1) :=
  WithLp.toLp 2 fun p ↦ ((p.1 : ℕ) + 1 : ℝ) * s

theorem cartesianLattice1D_def (N : ℕ) (s : ℝ) :
    cartesianLattice1D N s = WithLp.toLp 2 fun p ↦ ((p.1 : ℕ) + 1 : ℝ) * s := by rfl

@[simp, grind =] theorem cartesianLattice1D_apply (N : ℕ) (s : ℝ) (p : Fin N × Fin 1) :
    cartesianLattice1D N s p = ((p.1 : ℕ) + 1 : ℝ) * s := by rfl

/-- 1D fixed boundary cells at `0` and `(N + 1) * s`. -/
noncomputable def cartesianBdry1D (N : ℕ) (s : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  fun m ↦ WithLp.toLp 2 fun _ ↦ if m = 0 then 0 else ((N : ℝ) + 1) * s

theorem cartesianBdry1D_def (N : ℕ) (s : ℝ) :
    cartesianBdry1D N s = fun m ↦ WithLp.toLp 2 fun _ ↦ if m = 0 then 0 else ((N : ℝ) + 1) * s :=
  by rfl

@[simp, grind =] theorem cartesianBdry1D_apply (N : ℕ) (s : ℝ) (m : Fin 2) (k : Fin 1) :
    cartesianBdry1D N s m k = if m = 0 then 0 else ((N : ℝ) + 1) * s := by rfl

/-- Index equivalence `Fin N × Fin 1 ≃ Fin N`. -/
@[expose] def prodFinOneEquiv (N : ℕ) : Fin N × Fin 1 ≃ Fin N where
  toFun p := p.1
  invFun i := (i, 0)
  left_inv _ := Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl

private lemma relDist_finOne_eq (a b : EuclideanSpace ℝ (Fin 1)) :
    relDist a b = |b 0 - a 0| := by
  rw [relDist_def, EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

private lemma cartesianLattice1D_coord_all {N : ℕ} (s : ℝ) (m : Fin (N + 2)) :
    cbmAllCoord (cartesianLattice1D N s) (cartesianBdry1D N s) m 0 =
      if m.1 < N then ((m.1 : ℝ) + 1) * s
      else if m.1 = N then 0 else ((N : ℝ) + 1) * s := by
  rw [cbmAllCoord_def]; split_ifs with hm1 hm2
  · simp [cellCoord_apply]
  · have hsub : (⟨m.1 - N, by omega⟩ : Fin 2) = 0 := Fin.ext (by simp; omega)
    simp [hsub]
  · have hsub : (⟨m.1 - N, by omega⟩ : Fin 2) = 1 := Fin.ext (by simp; omega)
    simp [hsub]

private lemma cartesianLattice1D_ne_allCoord {N : ℕ} {s : ℝ} (hs : 0 < s)
    (i : Fin N) (m : Fin (N + 2)) (hne : m.1 ≠ i.1) :
    cellCoord (cartesianLattice1D N s) i ≠
      cbmAllCoord (cartesianLattice1D N s) (cartesianBdry1D N s) m := fun heq ↦ by
  have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) heq
  have hxi : cellCoord (cartesianLattice1D N s) i 0 = ((i.1 : ℝ) + 1) * s := by
    simp [cellCoord_apply]
  rw [hxi, cartesianLattice1D_coord_all] at h0
  split_ifs at h0 with hm1 hm2
  · have h1 : (i.1 : ℝ) + 1 = (m.1 : ℝ) + 1 := mul_right_cancel₀ hs.ne' h0
    exact hne (by exact_mod_cast (by linarith : (m.1 : ℝ) = (i.1 : ℝ)))
  · have h1 : (i.1 : ℝ) + 1 = 0 := by nlinarith
    linarith [Nat.cast_nonneg (α := ℝ) i.1]
  · have h1 : (i.1 : ℝ) + 1 = (N : ℝ) + 1 := mul_right_cancel₀ hs.ne' h0
    have hiN : i.1 < N := i.2
    have hcast : (i.1 : ℕ) = N := by exact_mod_cast (by linarith : (i.1 : ℝ) = (N : ℝ))
    omega

private lemma cbmAllBlocks_cartesian1D_eq {N : ℕ} {g gp' : ℝ → ℝ} {s rA gp : ℝ}
    (hs : 0 < s) (hrA : rA < 2 * s) (hgp : gp' s = gp)
    (hgp_zero : ∀ r, rA ≤ r → gp' r = 0)
    (i : Fin N) (m : Fin (N + 2)) (hne : m.1 ≠ i.1) :
    cbmAllBlocks g gp' (cartesianBdry1D N s) (cartesianLattice1D N s) i m 0 0 =
      if m.1 + 1 = i.1 ∨ (i.1 + 1 = m.1 ∧ m.1 < N) ∨
          (i.1 = 0 ∧ m.1 = N) ∨ (i.1 + 1 = N ∧ m.1 = N + 1)
      then gp else 0 := by
  let x := cartesianLattice1D N s
  let x₀ := cartesianBdry1D N s
  have hxi : cellCoord x i 0 = ((i.1 : ℝ) + 1) * s := by simp [x, cellCoord_apply]
  rw [cbmAllBlocks_def, cbmPairSubJacobian_1D_eq,
    ite_eq_right (cartesianLattice1D_ne_allCoord hs i m hne),
    relDist_finOne_eq, hxi, cartesianLattice1D_coord_all]
  by_cases hadj : m.1 + 1 = i.1 ∨ (i.1 + 1 = m.1 ∧ m.1 < N) ∨
      (i.1 = 0 ∧ m.1 = N) ∨ (i.1 + 1 = N ∧ m.1 = N + 1)
  · rw [ite_eq_left hadj]
    have hdist_s : |(if m.1 < N then ((m.1 : ℝ) + 1) * s else
        if m.1 = N then 0 else ((N : ℝ) + 1) * s) - ((i.1 : ℝ) + 1) * s| = s := by
      have hiN : i.1 < N := i.2
      rcases hadj with h | ⟨h, hmN⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hmN : m.1 < N := by omega
        have hcast : (i.1 : ℝ) = (m.1 : ℝ) + 1 := by exact_mod_cast h.symm
        rw [ite_eq_left hmN, hcast, show ((m.1 : ℝ) + 1) * s - ((m.1 : ℝ) + 1 + 1) * s = -s by ring,
          abs_neg, abs_of_pos hs]
      · have hcast : (m.1 : ℝ) = (i.1 : ℝ) + 1 := by exact_mod_cast h.symm
        rw [ite_eq_left hmN, hcast, show ((i.1 : ℝ) + 1 + 1) * s - ((i.1 : ℝ) + 1) * s = s by ring,
          abs_of_pos hs]
      · rw [ite_eq_right (by omega : ¬m.1 < N), ite_eq_left h2]; simp [h1, abs_of_pos hs]
      · rw [ite_eq_right (by omega : ¬m.1 < N), ite_eq_right (by omega : m.1 ≠ N)]
        have hcast : (N : ℝ) = (i.1 : ℝ) + 1 := by exact_mod_cast h1.symm
        rw [hcast, show ((i.1 : ℝ) + 1 + 1) * s - ((i.1 : ℝ) + 1) * s = s by ring, abs_of_pos hs]
    rw [hdist_s, hgp]
  · rw [ite_eq_right hadj]
    refine hgp_zero _ (le_trans hrA.le ?_)
    have hiN : i.1 < N := i.2
    split_ifs with hmN hmEq
    · have hdiff : ((m.1 : ℝ) + 1) * s - ((i.1 : ℝ) + 1) * s = ((m.1 : ℝ) - (i.1 : ℝ)) * s := by
        ring
      rw [hdiff, abs_mul, abs_of_pos hs]
      by_cases him : i.1 ≤ m.1
      · have hc : ((i.1 + 2 : ℕ) : ℝ) ≤ (m.1 : ℝ) := by exact_mod_cast (by omega : i.1 + 2 ≤ m.1)
        push_cast at hc; rw [abs_of_nonneg (by linarith)]; nlinarith
      · have hc : ((m.1 + 2 : ℕ) : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast (by omega : m.1 + 2 ≤ i.1)
        push_cast at hc; rw [abs_of_nonpos (by linarith)]; nlinarith
    · rw [zero_sub, abs_neg, abs_mul, abs_of_pos hs]
      have hi_pos : (1 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ i.1)
      rw [abs_of_nonneg (by linarith)]; nlinarith
    · have hdiff : ((N : ℝ) + 1) * s - ((i.1 : ℝ) + 1) * s = ((N : ℝ) - (i.1 : ℝ)) * s := by ring
      have hc : ((i.1 + 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : i.1 + 2 ≤ N)
      push_cast at hc
      rw [hdiff, abs_mul, abs_of_pos hs, abs_of_nonneg (by linarith)]; nlinarith

/-- **Cartesian 1D CBM Jacobian identity**: when `0 < s`, `rA < 2 * s`, `gp' s = gp`, and `gp'`
vanishes for `r ≥ rA`, the reindexed CBM Jacobian at `cartesianLattice1D N s` with boundary
`cartesianBdry1D N s` equals `gp • cartesianBlock N`. -/
theorem cbmJacobian_cartesianLattice1D (N : ℕ) {g gp' : ℝ → ℝ} {s rA gp : ℝ}
    (hs : 0 < s) (hrA : rA < 2 * s) (hgp : gp' s = gp) (hgp_zero : ∀ r, rA ≤ r → gp' r = 0) :
    (cbmJacobian (cbmAllBlocks g gp' (cartesianBdry1D N s) (cartesianLattice1D N s))).reindex
        (prodFinOneEquiv N) (prodFinOneEquiv N) = gp • cartesianBlock N := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, prodFinOneEquiv, Equiv.coe_fn_symm_mk,
    cbmJacobian_apply, Matrix.smul_apply, smul_eq_mul, cartesianBlock_apply]
  have hiN : i.1 < N := i.2
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    let S : Finset (Fin (N + 2)) := Finset.univ.filter fun m : Fin (N + 2) ↦
      m.1 + 1 = i.1 ∨ (i.1 + 1 = m.1 ∧ m.1 < N) ∨
        (i.1 = 0 ∧ m.1 = N) ∨ (i.1 + 1 = N ∧ m.1 = N + 1)
    have hsum_eq : (∑ m : Fin (N + 2), if m.1 = i.1 then (0 : ℝ) else
          cbmAllBlocks g gp' (cartesianBdry1D N s) (cartesianLattice1D N s) i m 0 0) =
        ∑ _m ∈ S, gp := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : m.1 = i.1
      · rw [ite_eq_left hm, ite_eq_right (by omega)]
      · rw [ite_eq_right hm, cbmAllBlocks_cartesian1D_eq hs hrA hgp hgp_zero i m hm]
    let mL : Fin (N + 2) := if i.1 = 0 then ⟨N, by omega⟩ else ⟨i.1 - 1, by omega⟩
    let mR : Fin (N + 2) := if i.1 + 1 = N then ⟨N + 1, by omega⟩ else ⟨i.1 + 1, by omega⟩
    have hmLR : mL ≠ mR := fun heq ↦ by
      have hv := congrArg Fin.val heq
      dsimp [mL, mR] at hv; split_ifs at hv <;> simp only at hv <;> omega
    have hset : S = {mL, mR} := by
      ext m; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      dsimp [mL, mR]; split_ifs <;> simp only <;> omega
    rw [hsum_eq, Finset.sum_const, hset, Finset.card_pair hmLR, nsmul_eq_mul]; ring
  · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    rw [ite_eq_right hij, ite_eq_right hne,
      cbmAllBlocks_cartesian1D_eq hs hrA hgp hgp_zero i (Fin.castAdd 2 j) (by simp [hne.symm])]
    have hcond : ((Fin.castAdd 2 j).1 + 1 = i.1 ∨
        (i.1 + 1 = (Fin.castAdd 2 j).1 ∧ (Fin.castAdd 2 j).1 < N) ∨
        (i.1 = 0 ∧ (Fin.castAdd 2 j).1 = N) ∨
        (i.1 + 1 = N ∧ (Fin.castAdd 2 j).1 = N + 1)) ↔ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by
      rw [Fin.val_castAdd]; omega
    by_cases hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
    · rw [ite_eq_left (hcond.mpr hadj), ite_eq_left hadj, mul_one]
    · rw [ite_eq_right (fun h ↦ hadj (hcond.mp h)), ite_eq_right hadj, mul_zero]

/-- **Cartesian 1D CBM lattice equilibrium**: when `0 < s`, `rA < 2 * s`, `g s = 0`, and `g`
vanishes for `r ≥ rA`, `cartesianLattice1D N s` with fixed boundaries `cartesianBdry1D N s` is an
equilibrium configuration of `systemForce g`. -/
theorem systemForce_cartesianLattice1D_eq_zero (N : ℕ) {g : ℝ → ℝ} {s rA : ℝ}
    (hs : 0 < s) (hrA : rA < 2 * s) (hgs : g s = 0) (hg_zero : ∀ r, rA ≤ r → g r = 0) :
    systemForce g (cartesianBdry1D N s) (cartesianLattice1D N s) = 0 := by
  let x := cartesianLattice1D N s
  let x₀ := cartesianBdry1D N s
  have hg_all : ∀ i : Fin N, ∀ m : Fin (N + 2), m.1 ≠ i.1 →
      g (relDist (cellCoord x i) (cbmAllCoord x x₀ m)) = 0 := fun i m hm ↦ by
    have h0 := cbmAllBlocks_cartesian1D_eq (N := N) (g := fun _ ↦ 0) (gp' := g) (s := s) (rA := rA)
      (gp := 0) hs hrA hgs hg_zero i m hm
    rw [cbmAllBlocks_def, cbmPairSubJacobian_1D_eq,
      ite_eq_right (cartesianLattice1D_ne_allCoord hs i m hm)] at h0
    simpa using h0
  ext ⟨i, k⟩; have hk : k = 0 := Subsingleton.elim k 0; subst hk
  have hc := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) (cellCoord_systemForce g x₀ x i)
  rw [cellCoord_apply] at hc; rw [hc, PiLp.zero_apply, PiLp.add_apply]
  have h1 :
      (∑ j ∈ Finset.univ.erase i, pairForce g (cellCoord x i) (cellCoord x j)).ofLp 0 = 0 := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]; refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hgj := hg_all i (Fin.castAdd 2 j)
      (by rw [Fin.val_castAdd]; exact fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h))
    rw [cbmAllCoord_castAdd] at hgj; simp [pairForce_def, hgj]
  have h2 : (∑ m : Fin 2, pairForce g (cellCoord x i) (x₀ m)).ofLp 0 = 0 := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]; refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hgm := hg_all i (Fin.natAdd N m) (by simp; omega)
    rw [cbmAllCoord_natAdd] at hgm; simp [pairForce_def, hgm]
  rw [h1, h2, add_zero]

/-- **Cartesian 1D CBM extremal eigenvalues** (`eq:eiglarge`, `eq:eigsmall`): the extremal
eigenvalues of the CBM Jacobian on `cartesianLattice1D N s` match `(-2 + 2 cos(Nπ/(N+1))) g'(s)`
and `-2 (1 - cos(π/(N+1))) g'(s)`. -/
theorem cartesianLattice1D_extremal_eigenvalues (N : ℕ) [NeZero N] {g gp' : ℝ → ℝ}
    {s rA gp : ℝ} (hs : 0 < s) (hrA : rA < 2 * s) (hgp_nn : 0 ≤ gp)
    (hgp : gp' s = gp) (hgp_zero : ∀ r, rA ≤ r → gp' r = 0) :
    let A := cbmJacobian (cbmAllBlocks g gp' (cartesianBdry1D N s) (cartesianLattice1D N s))
    have hA : A.IsSymm := isSymm_cbmJacobian_of_systemForce g gp' _ _
    hA.minEigenvalue = (-2 + 2 * Real.cos ((N : ℝ) * Real.pi / ((N : ℝ) + 1))) * gp ∧
      hA.maxEigenvalue = -2 * (1 - Real.cos (Real.pi / ((N : ℝ) + 1))) * gp := by
  intro A hA
  have hre : A.reindex (prodFinOneEquiv N) (prodFinOneEquiv N) = gp • cartesianBlock N :=
    cbmJacobian_cartesianLattice1D N hs hrA hgp hgp_zero
  have : Nonempty (Fin N × Fin 1) := ⟨(⟨0, NeZero.pos N⟩, 0)⟩
  have hmin : hA.minEigenvalue = ((isSymm_cartesianBlock N).smul gp).minEigenvalue := by
    rw [← minEigenvalue_reindex hA (prodFinOneEquiv N)]; congr 1
  have hmax : hA.maxEigenvalue = ((isSymm_cartesianBlock N).smul gp).maxEigenvalue := by
    rw [← maxEigenvalue_reindex hA (prodFinOneEquiv N)]; congr 1
  exact ⟨hmin.trans (minEigenvalue_smul_cartesianBlock N hgp_nn),
    hmax.trans (maxEigenvalue_smul_cartesianBlock N hgp_nn)⟩

end Cartesian1D

/-! ### 3. General `d = d₀ + 1`-Dim. Cartesian Lattice Bridge (`eq:eiglarge`, `eq:eigsmall`) -/

section CartesianGeneralDim

/-- Bijection between `d`-dimensional grid indices `Fin d → Fin N` and `Fin (N ^ d)`. -/
@[expose] noncomputable def gridIndexEquiv (d N : ℕ) : (Fin d → Fin N) ≃ Fin (N ^ d) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Outer boundary grid indices in `{0, ..., N + 1} ^ (d₀ + 1)` with at least one boundary
coordinate (`0` or `N + 1`). -/
abbrev BdryGrid (d₀ N : ℕ) : Type :=
  {q : Fin (d₀ + 1) → Fin (N + 2) // ∃ l, (q l).1 = 0 ∨ (q l).1 = N + 1}

/-- `(d₀ + 1)`-dimensional Cartesian equilibrium cell positions at `((p l).1 + 1 : ℝ) * s`. -/
noncomputable def cartesianLatticeGrid (d₀ N : ℕ) (s : ℝ) :
    EuclideanSpace ℝ (Fin (N ^ (d₀ + 1)) × Fin (d₀ + 1)) :=
  WithLp.toLp 2 fun q ↦ ((((gridIndexEquiv (d₀ + 1) N).symm q.1 q.2).1 : ℝ) + 1) * s

theorem cartesianLatticeGrid_def (d₀ N : ℕ) (s : ℝ) :
    cartesianLatticeGrid d₀ N s =
      WithLp.toLp 2 fun q ↦ ((((gridIndexEquiv (d₀ + 1) N).symm q.1 q.2).1 : ℝ) + 1) * s :=
  by rfl

@[simp, grind =] theorem cartesianLatticeGrid_apply (d₀ N : ℕ) (s : ℝ)
    (q : Fin (N ^ (d₀ + 1)) × Fin (d₀ + 1)) :
    cartesianLatticeGrid d₀ N s q =
      ((((gridIndexEquiv (d₀ + 1) N).symm q.1 q.2).1 : ℝ) + 1) * s := by rfl

/-- Outer boundary cell centers `cartesianBdryGrid d₀ N s` at `((q l).1 : ℝ) * s`. -/
noncomputable def cartesianBdryGrid (d₀ N : ℕ) (s : ℝ) :
    Fin (Fintype.card (BdryGrid d₀ N)) → EuclideanSpace ℝ (Fin (d₀ + 1)) :=
  fun m ↦ WithLp.toLp 2 fun l ↦
    ((((Fintype.equivFin (BdryGrid d₀ N)).symm m).1 l).1 : ℝ) * s

theorem cartesianBdryGrid_def (d₀ N : ℕ) (s : ℝ) :
    cartesianBdryGrid d₀ N s = fun m ↦ WithLp.toLp 2 fun l ↦
      ((((Fintype.equivFin (BdryGrid d₀ N)).symm m).1 l).1 : ℝ) * s := by rfl

@[simp, grind =] theorem cartesianBdryGrid_apply (d₀ N : ℕ) (s : ℝ)
    (m : Fin (Fintype.card (BdryGrid d₀ N))) (l : Fin (d₀ + 1)) :
    cartesianBdryGrid d₀ N s m l =
      ((((Fintype.equivFin (BdryGrid d₀ N)).symm m).1 l).1 : ℝ) * s := by rfl

/-- Coordinate-first reindexing equivalence placing all axis-`0` coordinates first, then axis-`1`,
and so on (`Fin (N ^ (d₀ + 1)) × Fin (d₀ + 1) ≃ (Fin N × (Fin d₀ → Fin N)) × Fin (d₀ + 1)`). -/
@[expose] noncomputable def cartesianCoordEquiv (d₀ N : ℕ) :
    Fin (N ^ (d₀ + 1)) × Fin (d₀ + 1) ≃ (Fin N × (Fin d₀ → Fin N)) × Fin (d₀ + 1) where
  toFun q :=
    let p := (gridIndexEquiv (d₀ + 1) N).symm q.1
    ((p q.2, fun k ↦ p (q.2.succAbove k)), q.2)
  invFun r := (gridIndexEquiv (d₀ + 1) N (Fin.insertNth r.2 r.1.1 r.1.2), r.2)
  left_inv q := by
    refine Prod.ext ?_ rfl
    let p := (gridIndexEquiv (d₀ + 1) N).symm q.1
    have hfun : Fin.insertNth q.2 (p q.2) (fun k ↦ p (q.2.succAbove k)) = p := by
      funext j
      refine Fin.succAboveCases q.2 ?_ ?_ j
      · exact Fin.insertNth_apply_same (α := fun _ ↦ Fin N) q.2 (p q.2)
          (fun k ↦ p (q.2.succAbove k))
      · intro k
        exact Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin N) q.2 (p q.2)
          (fun k ↦ p (q.2.succAbove k)) k
    change gridIndexEquiv (d₀ + 1) N (Fin.insertNth q.2 (p q.2) (fun k ↦ p (q.2.succAbove k))) =
      q.1
    simp [hfun, p]
  right_inv r := by
    rcases r with ⟨⟨a, r'⟩, l⟩
    simp only [Equiv.symm_apply_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

private def freeToAllGrid {d₀ N : ℕ} (p : Fin (d₀ + 1) → Fin N) :
    Fin (d₀ + 1) → Fin (N + 2) :=
  fun l ↦ ⟨(p l).1 + 1, by omega⟩

private noncomputable def allGridEquiv (d₀ N : ℕ) :
    Fin (N ^ (d₀ + 1) + Fintype.card (BdryGrid d₀ N)) ≃ (Fin (d₀ + 1) → Fin (N + 2)) where
  toFun m :=
    if h : m.1 < N ^ (d₀ + 1) then freeToAllGrid ((gridIndexEquiv (d₀ + 1) N).symm ⟨m.1, h⟩)
    else ((Fintype.equivFin (BdryGrid d₀ N)).symm
      ⟨m.1 - N ^ (d₀ + 1), by have := m.isLt; omega⟩).1
  invFun q :=
    if h : ∃ l, (q l).1 = 0 ∨ (q l).1 = N + 1 then
      Fin.natAdd (N ^ (d₀ + 1)) (Fintype.equivFin (BdryGrid d₀ N) ⟨q, h⟩)
    else
      Fin.castAdd (Fintype.card (BdryGrid d₀ N))
        (gridIndexEquiv (d₀ + 1) N fun l ↦ ⟨(q l).1 - 1, by
          have hl := not_exists.mp h l; have hlt := (q l).isLt; omega⟩)
  left_inv m := by
    by_cases h : m.1 < N ^ (d₀ + 1)
    · have hnot : ¬∃ l, (freeToAllGrid ((gridIndexEquiv (d₀ + 1) N).symm ⟨m.1, h⟩) l).1 = 0 ∨
          (freeToAllGrid ((gridIndexEquiv (d₀ + 1) N).symm ⟨m.1, h⟩) l).1 = N + 1 := by
        rintro ⟨l, hl | hl⟩ <;> simp only [freeToAllGrid] at hl <;> omega
      simp only [h, hnot, ↓reduceDIte]
      have hback : (fun l ↦ (⟨(freeToAllGrid ((gridIndexEquiv (d₀ + 1) N).symm ⟨m.1, h⟩) l).1 - 1,
          by simp [freeToAllGrid]⟩ : Fin N)) = (gridIndexEquiv (d₀ + 1) N).symm ⟨m.1, h⟩ := by
        ext l; simp [freeToAllGrid]
      simp only [hback, Equiv.apply_symm_apply]; ext; simp
    · let mB : Fin (Fintype.card (BdryGrid d₀ N)) := ⟨m.1 - N ^ (d₀ + 1), by
        have := m.isLt; omega⟩
      let b := (Fintype.equivFin (BdryGrid d₀ N)).symm mB
      have hb : ∃ l, (b.1 l).1 = 0 ∨ (b.1 l).1 = N + 1 := b.2
      simp only [h, ↓reduceDIte]
      change (if h' : ∃ l, (b.1 l).1 = 0 ∨ (b.1 l).1 = N + 1 then _ else _) = m
      simp only [hb, ↓reduceDIte]
      have hb_eq : (⟨b.1, hb⟩ : BdryGrid d₀ N) = b := rfl
      rw [hb_eq]; dsimp [b]; rw [Equiv.apply_symm_apply]; ext; simp [mB]; omega
  right_inv q := by
    by_cases h : ∃ l, (q l).1 = 0 ∨ (q l).1 = N + 1
    · simp only [h, ↓reduceDIte]
      have hnot : ¬(Fin.natAdd (N ^ (d₀ + 1)) (Fintype.equivFin (BdryGrid d₀ N) ⟨q, h⟩)).1 <
          N ^ (d₀ + 1) := by simp
      simp only [hnot, ↓reduceDIte]
      have hsub : (⟨(Fin.natAdd (N ^ (d₀ + 1))
          (Fintype.equivFin (BdryGrid d₀ N) ⟨q, h⟩)).1 - N ^ (d₀ + 1),
          by simp⟩ : Fin (Fintype.card (BdryGrid d₀ N))) =
          Fintype.equivFin (BdryGrid d₀ N) ⟨q, h⟩ := by ext; simp
      rw [hsub, Equiv.symm_apply_apply]
    · simp only [h, ↓reduceDIte]
      have hlt : (Fin.castAdd (Fintype.card (BdryGrid d₀ N))
          (gridIndexEquiv (d₀ + 1) N fun l ↦ ⟨(q l).1 - 1, by
            have hl := not_exists.mp h l; have hq := (q l).isLt; omega⟩)).1 <
          N ^ (d₀ + 1) := by simp
      simp only [hlt, ↓reduceDIte]
      have hcast : (⟨(Fin.castAdd (Fintype.card (BdryGrid d₀ N))
          (gridIndexEquiv (d₀ + 1) N fun l ↦ ⟨(q l).1 - 1, by
            have hl := not_exists.mp h l; have hq := (q l).isLt; omega⟩)).1, hlt⟩ :
          Fin (N ^ (d₀ + 1))) =
          gridIndexEquiv (d₀ + 1) N fun l ↦ ⟨(q l).1 - 1, by
            have hl := not_exists.mp h l; have hq := (q l).isLt; omega⟩ := by ext; simp
      rw [hcast, Equiv.symm_apply_apply]
      ext l; have hl := not_exists.mp h l; simp only [freeToAllGrid]; omega

private lemma allGridEquiv_castAdd {d₀ N : ℕ} (i : Fin (N ^ (d₀ + 1))) :
    allGridEquiv d₀ N (Fin.castAdd (Fintype.card (BdryGrid d₀ N)) i) =
      freeToAllGrid ((gridIndexEquiv (d₀ + 1) N).symm i) := by
  have hi : (Fin.castAdd (Fintype.card (BdryGrid d₀ N)) i).1 < N ^ (d₀ + 1) := i.isLt
  simp only [allGridEquiv, Equiv.coe_fn_mk, hi, ↓reduceDIte]; rfl

private lemma cbmAllCoord_cartesianLatticeGrid {d₀ N : ℕ} (s : ℝ)
    (m : Fin (N ^ (d₀ + 1) + Fintype.card (BdryGrid d₀ N))) (l : Fin (d₀ + 1)) :
    cbmAllCoord (cartesianLatticeGrid d₀ N s) (cartesianBdryGrid d₀ N s) m l =
      (((allGridEquiv d₀ N m) l).1 : ℝ) * s := by
  rw [cbmAllCoord_def]
  by_cases hm : m.1 < N ^ (d₀ + 1)
  · simp only [hm, ↓reduceDIte, cellCoord_apply, cartesianLatticeGrid_apply, allGridEquiv,
      Equiv.coe_fn_mk, freeToAllGrid]
    push_cast; rfl
  · simp only [hm, ↓reduceDIte, cartesianBdryGrid_apply, allGridEquiv, Equiv.coe_fn_mk]

private def gridSqDist {d₀ N : ℕ} (q₁ q₂ : Fin (d₀ + 1) → Fin (N + 2)) : ℕ :=
  ∑ k : Fin (d₀ + 1), Int.natAbs (((q₂ k).1 : ℤ) - ((q₁ k).1 : ℤ)) ^ 2

private lemma gridSqDist_eq_zero_iff {d₀ N : ℕ} (q₁ q₂ : Fin (d₀ + 1) → Fin (N + 2)) :
    gridSqDist q₁ q₂ = 0 ↔ q₁ = q₂ := by
  simp only [gridSqDist, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left,
    pow_eq_zero_iff (by norm_num : 2 ≠ 0), Int.natAbs_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ funext fun k ↦ Fin.ext (by exact_mod_cast (h k).symm), fun h k ↦ by rw [h]⟩

private lemma gridSqDist_eq_one_iff {d₀ N : ℕ} (q₁ q₂ : Fin (d₀ + 1) → Fin (N + 2)) :
    gridSqDist q₁ q₂ = 1 ↔
      ∃ l : Fin (d₀ + 1), (∀ k, k ≠ l → q₂ k = q₁ k) ∧
        ((q₁ l).1 + 1 = (q₂ l).1 ∨ (q₂ l).1 + 1 = (q₁ l).1) := by
  constructor
  · intro h1
    have hne : q₁ ≠ q₂ := fun h ↦ by
      rw [(gridSqDist_eq_zero_iff q₁ q₂).mpr h] at h1; norm_num at h1
    have hex : ∃ l, q₂ l ≠ q₁ l := by
      by_contra hcon; push Not at hcon; exact hne (funext fun k ↦ (hcon k).symm)
    obtain ⟨l, hl⟩ := hex
    have hl_le : Int.natAbs (((q₂ l).1 : ℤ) - ((q₁ l).1 : ℤ)) ^ 2 ≤ 1 := by
      have ht := Finset.single_le_sum
        (f := fun k ↦ Int.natAbs (((q₂ k).1 : ℤ) - ((q₁ k).1 : ℤ)) ^ 2)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
      change _ ≤ gridSqDist q₁ q₂ at ht; omega
    have hl_ge : 1 ≤ Int.natAbs (((q₂ l).1 : ℤ) - ((q₁ l).1 : ℤ)) :=
      Int.natAbs_pos.mpr fun h0 ↦ hl (Fin.ext (by omega))
    have hl_eq : Int.natAbs (((q₂ l).1 : ℤ) - ((q₁ l).1 : ℤ)) = 1 := by nlinarith
    have hl_sq : Int.natAbs (((q₂ l).1 : ℤ) - ((q₁ l).1 : ℤ)) ^ 2 = 1 := by rw [hl_eq]; norm_num
    have hrest : ∑ k ∈ Finset.univ.erase l,
        Int.natAbs (((q₂ k).1 : ℤ) - ((q₁ k).1 : ℤ)) ^ 2 = 0 := by
      have hsum := Finset.add_sum_erase Finset.univ
        (fun k ↦ Int.natAbs (((q₂ k).1 : ℤ) - ((q₁ k).1 : ℤ)) ^ 2) (Finset.mem_univ l)
      change _ = gridSqDist q₁ q₂ at hsum; omega
    rw [Finset.sum_eq_zero_iff] at hrest
    refine ⟨l, fun k hk ↦ ?_, ?_⟩
    · have hk0 := hrest k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
      rw [pow_eq_zero_iff (by norm_num : 2 ≠ 0), Int.natAbs_eq_zero, sub_eq_zero] at hk0
      exact Fin.ext (by omega)
    · rcases Int.natAbs_eq_iff.mp hl_eq with h | h <;> omega
  · rintro ⟨l, hoff, hadj⟩
    rw [gridSqDist, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
    have hl : Int.natAbs (((q₂ l).1 : ℤ) - ((q₁ l).1 : ℤ)) ^ 2 = 1 := by
      rcases hadj with h | h <;> rw [← h] <;> simp
    have hrest : ∑ k ∈ Finset.univ.erase l,
        Int.natAbs (((q₂ k).1 : ℤ) - ((q₁ k).1 : ℤ)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [hoff k (Finset.mem_erase.mp hk).1]; simp
    rw [hl, hrest, add_zero]

private lemma relDist_cartesian_sq {d₀ N : ℕ} (s : ℝ)
    (q₁ q₂ : Fin (d₀ + 1) → Fin (N + 2))
    (u v : EuclideanSpace ℝ (Fin (d₀ + 1)))
    (hu : ∀ k, u k = ((q₁ k).1 : ℝ) * s) (hv : ∀ k, v k = ((q₂ k).1 : ℝ) * s) :
    relDist u v ^ 2 = (gridSqDist q₁ q₂ : ℝ) * s ^ 2 := by
  rw [relDist_def, EuclideanSpace.norm_sq_eq]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hu, hv, gridSqDist, Nat.cast_sum,
    Nat.cast_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcast : ((Int.natAbs (((q₂ k).1 : ℤ) - ((q₁ k).1 : ℤ)) : ℕ) : ℝ) ^ 2 =
      ((((q₂ k).1 : ℝ) - ((q₁ k).1 : ℝ)) ^ 2) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs]; push_cast; exact sq_abs _
  rw [hcast]; ring

private lemma relDist_cartesian_ge_of_two_le {d₀ N : ℕ} {s rA : ℝ} (hs : 0 < s)
    (hrA : if d₀ = 0 then rA < 2 * s else rA < Real.sqrt 2 * s)
    (q₁ q₂ : Fin (d₀ + 1) → Fin (N + 2))
    (u v : EuclideanSpace ℝ (Fin (d₀ + 1)))
    (hu : ∀ k, u k = ((q₁ k).1 : ℝ) * s) (hv : ∀ k, v k = ((q₂ k).1 : ℝ) * s)
    (hge : 2 ≤ gridSqDist q₁ q₂) : rA ≤ relDist u v := by
  have hsq := relDist_cartesian_sq s q₁ q₂ u v hu hv
  by_cases hd0 : d₀ = 0
  · subst hd0; rw [ite_eq_left rfl] at hrA
    have hge' := hge
    rw [gridSqDist, Fin.sum_univ_one] at hge'
    have h4 : 4 ≤ gridSqDist q₁ q₂ := by
      have h1 : 2 ≤ Int.natAbs (((q₂ 0).1 : ℤ) - ((q₁ 0).1 : ℤ)) := by
        by_contra hlt; push Not at hlt
        have hle1 : Int.natAbs (((q₂ 0).1 : ℤ) - ((q₁ 0).1 : ℤ)) ≤ 1 := by omega
        have : Int.natAbs (((q₂ 0).1 : ℤ) - ((q₁ 0).1 : ℤ)) ^ 2 ≤ 1 := by
          rw [sq]; exact Nat.mul_le_mul hle1 hle1
        omega
      rw [gridSqDist, Fin.sum_univ_one]; nlinarith
    have h4r : (4 : ℝ) ≤ (gridSqDist q₁ q₂ : ℝ) := by exact_mod_cast h4
    have hsq_ge : (2 * s) ^ 2 ≤ relDist u v ^ 2 := by nlinarith [sq_nonneg s]
    exact hrA.le.trans (by nlinarith [relDist_nonneg u v])
  · rw [ite_eq_right hd0] at hrA
    have h2r : (2 : ℝ) ≤ (gridSqDist q₁ q₂ : ℝ) := by exact_mod_cast hge
    have hsq_ge : (Real.sqrt 2 * s) ^ 2 ≤ relDist u v ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith [sq_nonneg s]
    exact hrA.le.trans (by nlinarith [relDist_nonneg u v, Real.sqrt_nonneg 2])

private lemma cbmAllBlocks_cartesianGrid_eq {d₀ N : ℕ} {g gp' : ℝ → ℝ} {s rA gp : ℝ}
    (hs : 0 < s) (hrA : if d₀ = 0 then rA < 2 * s else rA < Real.sqrt 2 * s)
    (hgs : g s = 0) (hg_zero : ∀ r, rA ≤ r → g r = 0)
    (hgp : gp' s = gp) (hgp_zero : ∀ r, rA ≤ r → gp' r = 0)
    (i : Fin (N ^ (d₀ + 1))) (m : Fin (N ^ (d₀ + 1) + Fintype.card (BdryGrid d₀ N)))
    (hne : m.1 ≠ i.1) (k k' : Fin (d₀ + 1)) :
    cbmAllBlocks g gp' (cartesianBdryGrid d₀ N s) (cartesianLatticeGrid d₀ N s) i m k k' =
      if k = k' ∧
          (∀ j, j ≠ k → allGridEquiv d₀ N m j =
            freeToAllGrid ((gridIndexEquiv (d₀ + 1) N).symm i) j) ∧
          ((allGridEquiv d₀ N m k).1 + 1 =
              (freeToAllGrid ((gridIndexEquiv (d₀ + 1) N).symm i) k).1 ∨
            (freeToAllGrid ((gridIndexEquiv (d₀ + 1) N).symm i) k).1 + 1 =
              (allGridEquiv d₀ N m k).1)
      then gp else 0 := by
  let pPlus := freeToAllGrid ((gridIndexEquiv (d₀ + 1) N).symm i)
  let q := allGridEquiv d₀ N m
  let u := cellCoord (cartesianLatticeGrid d₀ N s) i
  let v := cbmAllCoord (cartesianLatticeGrid d₀ N s) (cartesianBdryGrid d₀ N s) m
  have hu : ∀ j, u j = ((pPlus j).1 : ℝ) * s := fun j ↦ by
    simp only [u, cellCoord_apply, cartesianLatticeGrid_apply, pPlus, freeToAllGrid]; push_cast; rfl
  have hv : ∀ j, v j = ((q j).1 : ℝ) * s := fun j ↦ cbmAllCoord_cartesianLatticeGrid s m j
  have hne_q : pPlus ≠ q := fun heq ↦ by
    have heq' : q = freeToAllGrid ((gridIndexEquiv (d₀ + 1) N).symm i) := heq.symm
    rw [← allGridEquiv_castAdd i] at heq'
    exact hne (by simpa [Fin.ext_iff] using (allGridEquiv d₀ N).injective heq')
  have hsq_pos : 0 < gridSqDist pPlus q :=
    Nat.pos_of_ne_zero (fun h0 ↦ hne_q ((gridSqDist_eq_zero_iff pPlus q).mp h0))
  rw [cbmAllBlocks_def, cbmPairSubJacobian_def, subJacobian_apply]
  rcases Nat.lt_or_ge 1 (gridSqDist pPlus q) with hge2 | hle1
  · have hnot_cond : ¬(k = k' ∧ (∀ j, j ≠ k → q j = pPlus j) ∧
        ((q k).1 + 1 = (pPlus k).1 ∨ (pPlus k).1 + 1 = (q k).1)) := by
      rintro ⟨_, hoff, hadj⟩
      exact (by omega : gridSqDist pPlus q ≠ 1)
        ((gridSqDist_eq_one_iff pPlus q).mpr ⟨k, hoff, hadj.symm⟩)
    rw [ite_eq_right hnot_cond]
    have hr := relDist_cartesian_ge_of_two_le hs hrA pPlus q u v hu hv hge2
    rw [hg_zero _ hr, hgp_zero _ hr]; ring
  · have h1 : gridSqDist pPlus q = 1 := by omega
    obtain ⟨l, hoff, hadj⟩ := (gridSqDist_eq_one_iff pPlus q).mp h1
    have hdist_sq : relDist u v ^ 2 = s ^ 2 := by
      rw [relDist_cartesian_sq s pPlus q u v hu hv, h1]; simp
    have hdist : relDist u v = s := by nlinarith [relDist_nonneg u v]
    rw [hdist, hgs, hgp, zero_div, zero_mul, add_zero]
    have hdir : ∀ j, relDir u v j =
        if j = l then (if (pPlus l).1 + 1 = (q l).1 then (1 : ℝ) else -1) else 0 := fun j ↦ by
      rw [relDir_def, PiLp.smul_apply, smul_eq_mul, relPos_def, PiLp.sub_apply, hdist, hu, hv]
      by_cases hj : j = l
      · subst hj; rw [ite_eq_left rfl]
        rcases hadj with h | h
        · rw [ite_eq_left h, ← h]; push_cast; field_simp [hs.ne']; ring
        · rw [ite_eq_right (by omega : ¬(pPlus j).1 + 1 = (q j).1), ← h]
          push_cast; field_simp [hs.ne']; ring
      · rw [ite_eq_right hj, hoff j hj]; simp
    by_cases hcond : k = k' ∧ (∀ j, j ≠ k → q j = pPlus j) ∧
        ((q k).1 + 1 = (pPlus k).1 ∨ (pPlus k).1 + 1 = (q k).1)
    · rw [ite_eq_left hcond]
      rcases hcond with ⟨rfl, hoffk, _⟩
      have hkl : k = l := by
        by_contra hne_kl; have heq := hoffk l (Ne.symm hne_kl)
        rcases hadj with h | h <;> rw [heq] at h <;> omega
      subst hkl; rw [hdir k, ite_eq_left rfl]; split_ifs <;> ring
    · rw [ite_eq_right hcond]
      have hzero_mul : relDir u v k * relDir u v k' = 0 := by
        by_cases hk : k = l
        · subst hk
          have hk' : k' ≠ k := fun h ↦ by subst h; exact hcond ⟨rfl, hoff, hadj.symm⟩
          rw [hdir k', ite_eq_right hk', mul_zero]
        · rw [hdir k, ite_eq_right hk, zero_mul]
      rw [hzero_mul, mul_zero]

/-- **General `d = d₀ + 1`-dimensional Cartesian CBM lattice equilibrium**: when `0 < s`,
`rA < 2 s` (`d₀ = 0`) or `rA < √2 s` (`d₀ ≥ 1`), `g s = 0`, and `g` vanishes for `r ≥ rA`,
`cartesianLatticeGrid d₀ N s` with outer boundary layer `cartesianBdryGrid d₀ N s` is an
equilibrium of `systemForce g`. -/
theorem systemForce_cartesianLatticeGrid_eq_zero (d₀ N : ℕ) {g : ℝ → ℝ} {s rA : ℝ}
    (hs : 0 < s) (hrA : if d₀ = 0 then rA < 2 * s else rA < Real.sqrt 2 * s)
    (hgs : g s = 0) (hg_zero : ∀ r, rA ≤ r → g r = 0) :
    systemForce g (cartesianBdryGrid d₀ N s) (cartesianLatticeGrid d₀ N s) = 0 := by
  let x := cartesianLatticeGrid d₀ N s
  let x₀ := cartesianBdryGrid d₀ N s
  have hg_all : ∀ i : Fin (N ^ (d₀ + 1)),
      ∀ m : Fin (N ^ (d₀ + 1) + Fintype.card (BdryGrid d₀ N)), m.1 ≠ i.1 →
      g (relDist (cellCoord x i) (cbmAllCoord x x₀ m)) = 0 := fun i m hm ↦ by
    let pPlus := freeToAllGrid ((gridIndexEquiv (d₀ + 1) N).symm i)
    let q := allGridEquiv d₀ N m
    let u := cellCoord x i
    let v := cbmAllCoord x x₀ m
    have hu : ∀ j, u j = ((pPlus j).1 : ℝ) * s := fun j ↦ by
      simp only [u, x, cellCoord_apply, cartesianLatticeGrid_apply, pPlus, freeToAllGrid]
      push_cast; rfl
    have hv : ∀ j, v j = ((q j).1 : ℝ) * s := fun j ↦ cbmAllCoord_cartesianLatticeGrid s m j
    have hne_q : pPlus ≠ q := fun heq ↦ by
      have heq' : q = freeToAllGrid ((gridIndexEquiv (d₀ + 1) N).symm i) := heq.symm
      rw [← allGridEquiv_castAdd i] at heq'
      exact hm (by simpa [Fin.ext_iff] using (allGridEquiv d₀ N).injective heq')
    have hsq_pos : 0 < gridSqDist pPlus q :=
      Nat.pos_of_ne_zero (fun h0 ↦ hne_q ((gridSqDist_eq_zero_iff pPlus q).mp h0))
    rcases Nat.lt_or_ge 1 (gridSqDist pPlus q) with hge2 | hle1
    · exact hg_zero _ (relDist_cartesian_ge_of_two_le hs hrA pPlus q u v hu hv hge2)
    · have h1 : gridSqDist pPlus q = 1 := by omega
      have hdist_sq : relDist u v ^ 2 = s ^ 2 := by
        rw [relDist_cartesian_sq s pPlus q u v hu hv, h1]; simp
      have hdist : relDist u v = s := by nlinarith [relDist_nonneg u v]
      rwa [hdist]
  ext ⟨i, k⟩
  have hc := congrArg (fun w : EuclideanSpace ℝ (Fin (d₀ + 1)) ↦ w k)
    (cellCoord_systemForce g x₀ x i)
  rw [cellCoord_apply] at hc; rw [hc, PiLp.zero_apply, PiLp.add_apply]
  have h1 : (∑ j ∈ Finset.univ.erase i,
      pairForce g (cellCoord x i) (cellCoord x j)).ofLp k = 0 := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]; refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hgj := hg_all i (Fin.castAdd (Fintype.card (BdryGrid d₀ N)) j)
      (by rw [Fin.val_castAdd]; exact fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h))
    rw [cbmAllCoord_castAdd] at hgj; simp [pairForce_def, hgj]
  have h2 : (∑ m : Fin (Fintype.card (BdryGrid d₀ N)), pairForce g (cellCoord x i) (x₀ m)).ofLp k =
      0 := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]; refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hgm := hg_all i (Fin.natAdd (N ^ (d₀ + 1)) m) (by simp; omega)
    rw [cbmAllCoord_natAdd] at hgm; simp [pairForce_def, hgm]
  rw [h1, h2, add_zero]

/-- **General `d = d₀ + 1`-dimensional Cartesian CBM Jacobian block-diagonalization**:
reindexing by `cartesianCoordEquiv d₀ N` yields `d₀ + 1` diagonal blocks `gp • B`, each
consisting of `N ^ d₀` copies of `cartesianBlock N` (`main.tex:791–793`). -/
theorem cbmJacobian_cartesianLatticeGrid_blockDiagonal (d₀ N : ℕ) {g gp' : ℝ → ℝ}
    {s rA gp : ℝ} (hs : 0 < s)
    (hrA : if d₀ = 0 then rA < 2 * s else rA < Real.sqrt 2 * s)
    (hgs : g s = 0) (hg_zero : ∀ r, rA ≤ r → g r = 0)
    (hgp : gp' s = gp) (hgp_zero : ∀ r, rA ≤ r → gp' r = 0) :
    (cbmJacobian (cbmAllBlocks g gp' (cartesianBdryGrid d₀ N s)
        (cartesianLatticeGrid d₀ N s))).reindex
      (cartesianCoordEquiv d₀ N) (cartesianCoordEquiv d₀ N) =
    Matrix.blockDiagonal (fun _ : Fin (d₀ + 1) ↦
      gp • Matrix.blockDiagonal (fun _ : Fin d₀ → Fin N ↦ cartesianBlock N)) := by
  classical
  ext ⟨⟨a₁, r₁⟩, l₁⟩ ⟨⟨a₂, r₂⟩, l₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagonal_apply,
    Matrix.smul_apply, smul_eq_mul]
  let eG := gridIndexEquiv (d₀ + 1) N
  let p₁ : Fin (d₀ + 1) → Fin N := Fin.insertNth l₁ a₁ r₁
  let p₂ : Fin (d₀ + 1) → Fin N := Fin.insertNth l₂ a₂ r₂
  let i₁ : Fin (N ^ (d₀ + 1)) := eG p₁
  let i₂ : Fin (N ^ (d₀ + 1)) := eG p₂
  have hi₁_symm : (gridIndexEquiv (d₀ + 1) N).symm i₁ = p₁ := Equiv.symm_apply_apply _ _
  have hi₂_symm : (gridIndexEquiv (d₀ + 1) N).symm i₂ = p₂ := Equiv.symm_apply_apply _ _
  change cbmJacobian (cbmAllBlocks g gp' (cartesianBdryGrid d₀ N s) (cartesianLatticeGrid d₀ N s))
      (i₁, l₁) (i₂, l₂) = _
  rw [cbmJacobian_apply]
  by_cases hl : l₁ = l₂
  · subst hl
    rw [ite_eq_left rfl]
    by_cases hr : r₁ = r₂
    · subst hr
      rw [ite_eq_left rfl]
      by_cases ha : a₁ = a₂
      · subst ha
        have hi : i₁ = i₂ := rfl
        rw [ite_eq_left hi, cartesianBlock_apply, ite_eq_left rfl]
        let S : Finset (Fin (N ^ (d₀ + 1) + Fintype.card (BdryGrid d₀ N))) :=
          Finset.univ.filter fun m ↦
            (∀ j, j ≠ l₁ → allGridEquiv d₀ N m j = freeToAllGrid p₁ j) ∧
              ((allGridEquiv d₀ N m l₁).1 + 1 = (freeToAllGrid p₁ l₁).1 ∨
                (freeToAllGrid p₁ l₁).1 + 1 = (allGridEquiv d₀ N m l₁).1)
        have hsum_eq : (∑ m : Fin (N ^ (d₀ + 1) + Fintype.card (BdryGrid d₀ N)),
            if m.1 = i₁.1 then (0 : ℝ) else
              cbmAllBlocks g gp' (cartesianBdryGrid d₀ N s) (cartesianLatticeGrid d₀ N s)
                i₁ m l₁ l₁) = ∑ _m ∈ S, gp := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          by_cases hm : m.1 = i₁.1
          · rw [ite_eq_left hm, ite_eq_right (by
              have hm_eq : m = Fin.castAdd (Fintype.card (BdryGrid d₀ N)) i₁ := Fin.ext hm
              rw [hm_eq, allGridEquiv_castAdd, hi₁_symm]; omega)]
          · rw [ite_eq_right hm]
            simpa [hi₁_symm] using
              cbmAllBlocks_cartesianGrid_eq hs hrA hgs hg_zero hgp hgp_zero i₁ m hm l₁ l₁
        have ha1 : a₁.1 < N := a₁.isLt
        let qL := Function.update (freeToAllGrid p₁) l₁ ⟨a₁.1, by omega⟩
        let qR := Function.update (freeToAllGrid p₁) l₁ ⟨a₁.1 + 2, by omega⟩
        let mL := (allGridEquiv d₀ N).symm qL
        let mR := (allGridEquiv d₀ N).symm qR
        have hmLR : mL ≠ mR := fun h ↦ by
          have hq := congrArg (fun q ↦ (allGridEquiv d₀ N q l₁).1) h
          simp only [mL, mR, Equiv.apply_symm_apply, qL, qR, Function.update_self] at hq
          omega
        have hset : S = {mL, mR} := by
          ext m; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hoff, hlo | hhi⟩
            · left; apply (allGridEquiv d₀ N).injective; simp only [mL, Equiv.apply_symm_apply]
              funext j; by_cases hj : j = l₁
              · subst hj; apply Fin.ext
                simp only [qL, Function.update_self, freeToAllGrid, p₁,
                  Fin.insertNth_apply_same] at hlo ⊢; omega
              · simp only [qL, Function.update_of_ne hj]; exact hoff j hj
            · right; apply (allGridEquiv d₀ N).injective; simp only [mR, Equiv.apply_symm_apply]
              funext j; by_cases hj : j = l₁
              · subst hj; apply Fin.ext
                simp only [qR, Function.update_self, freeToAllGrid, p₁,
                  Fin.insertNth_apply_same] at hhi ⊢; omega
              · simp only [qR, Function.update_of_ne hj]; exact hoff j hj
          · rintro (rfl | rfl)
            · exact ⟨fun j hj ↦ by simp [mL, qL, hj], Or.inl <| by
                simp [mL, qL, freeToAllGrid, p₁, Fin.insertNth_apply_same]⟩
            · exact ⟨fun j hj ↦ by simp [mR, qR, hj], Or.inr <| by
                simp [mR, qR, freeToAllGrid, p₁, Fin.insertNth_apply_same]⟩
        rw [hsum_eq, Finset.sum_const, hset, Finset.card_pair hmLR, nsmul_eq_mul]; ring
      · have hi : i₁ ≠ i₂ := fun h ↦ ha <| by
          simpa [p₁, p₂, Fin.insertNth_apply_same] using congrFun (eG.injective h) l₁
        rw [ite_eq_right hi,
          cbmAllBlocks_cartesianGrid_eq hs hrA hgs hg_zero hgp hgp_zero i₁
            (Fin.castAdd (Fintype.card (BdryGrid d₀ N)) i₂)
            (by simpa [Fin.val_castAdd] using Fin.ext_iff.not.mp (Ne.symm hi)) l₁ l₁,
          allGridEquiv_castAdd, hi₁_symm, hi₂_symm]
        have heq_cond : ((∀ j, j ≠ l₁ → freeToAllGrid p₂ j = freeToAllGrid p₁ j) ∧
            ((freeToAllGrid p₂ l₁).1 + 1 = (freeToAllGrid p₁ l₁).1 ∨
              (freeToAllGrid p₁ l₁).1 + 1 = (freeToAllGrid p₂ l₁).1)) ↔
            (a₁.1 + 1 = a₂.1 ∨ a₂.1 + 1 = a₁.1) := by
          constructor
          · rintro ⟨_, h1 | h2⟩
            · right; simpa [freeToAllGrid, p₁, p₂, Fin.insertNth_apply_same] using h1
            · left; simpa [freeToAllGrid, p₁, p₂, Fin.insertNth_apply_same] using h2
          · intro hadj
            refine ⟨fun j hj ↦ ?_, ?_⟩
            · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
              simp [freeToAllGrid, p₁, p₂, Fin.insertNth_apply_succAbove]
            · rcases hadj with h | h <;>
                simp [freeToAllGrid, p₁, p₂, Fin.insertNth_apply_same] <;> omega
        rw [cartesianBlock_apply, ite_eq_right (fun h : a₁.1 = a₂.1 ↦ ha (Fin.ext h))]
        by_cases hadj : a₁.1 + 1 = a₂.1 ∨ a₂.1 + 1 = a₁.1
        · rw [ite_eq_left ⟨rfl, (heq_cond.mpr hadj).1, (heq_cond.mpr hadj).2⟩, ite_eq_left hadj,
            mul_one]
        · rw [ite_eq_right fun ⟨_, h1, h2⟩ ↦ hadj (heq_cond.mp ⟨h1, h2⟩), ite_eq_right hadj,
            mul_zero]
    · rw [ite_eq_right hr, mul_zero]
      have hi : i₁ ≠ i₂ := fun h ↦ hr <| funext fun k ↦ by
        simpa [p₁, p₂, Fin.insertNth_apply_succAbove] using
          congrFun (eG.injective h) (l₁.succAbove k)
      rw [ite_eq_right hi,
        cbmAllBlocks_cartesianGrid_eq hs hrA hgs hg_zero hgp hgp_zero i₁
          (Fin.castAdd (Fintype.card (BdryGrid d₀ N)) i₂)
          (by simpa [Fin.val_castAdd] using Fin.ext_iff.not.mp (Ne.symm hi)) l₁ l₁,
        allGridEquiv_castAdd, hi₁_symm, hi₂_symm]
      refine ite_eq_right fun ⟨_, hoff, _⟩ ↦ hr <| funext fun k ↦ ?_
      have hk := congrArg Fin.val (hoff (l₁.succAbove k) (Fin.succAbove_ne l₁ k))
      simp only [freeToAllGrid, p₁, p₂, Fin.insertNth_apply_succAbove] at hk
      exact Fin.ext (by omega)
  · rw [ite_eq_right hl]
    by_cases hi : i₁ = i₂
    · rw [ite_eq_left hi]
      refine neg_eq_zero.mpr (Finset.sum_eq_zero fun m _ ↦ ?_)
      by_cases hm : m.1 = i₁.1
      · rw [ite_eq_left hm]
      · rw [ite_eq_right hm,
          cbmAllBlocks_cartesianGrid_eq hs hrA hgs hg_zero hgp hgp_zero i₁ m hm l₁ l₂,
          ite_eq_right (fun h ↦ hl h.1)]
    · rw [ite_eq_right hi,
        cbmAllBlocks_cartesianGrid_eq hs hrA hgs hg_zero hgp hgp_zero i₁
          (Fin.castAdd (Fintype.card (BdryGrid d₀ N)) i₂)
          (by simpa [Fin.val_castAdd] using Fin.ext_iff.not.mp (Ne.symm hi)) l₁ l₂,
        ite_eq_right (fun h ↦ hl h.1)]

/-- **General `d = d₀ + 1`-dimensional Cartesian CBM extremal eigenvalues**
(`eq:eiglarge`, `eq:eigsmall`): the extremal eigenvalues of the full `(d₀ + 1)`-dimensional
Cartesian CBM Jacobian match `(-2 + 2 cos(Nπ/(N+1))) g'(s)` and
`-2 (1 - cos(π/(N+1))) g'(s)`. -/
theorem cartesianLatticeGrid_extremal_eigenvalues (d₀ N : ℕ) [NeZero N] {g gp' : ℝ → ℝ}
    {s rA gp : ℝ} (hs : 0 < s)
    (hrA : if d₀ = 0 then rA < 2 * s else rA < Real.sqrt 2 * s) (hgp_nn : 0 ≤ gp)
    (hgs : g s = 0) (hg_zero : ∀ r, rA ≤ r → g r = 0)
    (hgp : gp' s = gp) (hgp_zero : ∀ r, rA ≤ r → gp' r = 0) :
    let A := cbmJacobian (cbmAllBlocks g gp' (cartesianBdryGrid d₀ N s)
      (cartesianLatticeGrid d₀ N s))
    have hA : A.IsSymm := isSymm_cbmJacobian_of_systemForce g gp' _ _
    hA.minEigenvalue = (-2 + 2 * Real.cos ((N : ℝ) * Real.pi / ((N : ℝ) + 1))) * gp ∧
      hA.maxEigenvalue = -2 * (1 - Real.cos (Real.pi / ((N : ℝ) + 1))) * gp := by
  intro A hA
  classical
  have hN_pos : 0 < N := NeZero.pos N
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN_pos
  have : Nonempty (Fin d₀ → Fin N) := ⟨fun _ ↦ ⟨0, hN_pos⟩⟩
  have : Nonempty (Fin (N ^ (d₀ + 1)) × Fin (d₀ + 1)) := ⟨(⟨0, pow_pos hN_pos _⟩, 0)⟩
  let B : Matrix (Fin N × (Fin d₀ → Fin N)) (Fin N × (Fin d₀ → Fin N)) ℝ :=
    Matrix.blockDiagonal (fun _ : Fin d₀ → Fin N ↦ cartesianBlock N)
  have hB : B.IsSymm := isSymm_blockDiagonal_const (isSymm_cartesianBlock N)
  have hbd := cbmJacobian_cartesianLatticeGrid_blockDiagonal d₀ N hs hrA hgs hg_zero hgp hgp_zero
  have hmin : hA.minEigenvalue = (hB.smul gp).minEigenvalue := by
    rw [← minEigenvalue_reindex hA (cartesianCoordEquiv d₀ N)]
    have hre : (hA.reindex (cartesianCoordEquiv d₀ N)).minEigenvalue =
        (isSymm_blockDiagonal_const (o := Fin (d₀ + 1)) (hB.smul gp)).minEigenvalue := by
      congr 1
    rw [hre, minEigenvalue_blockDiagonal_const (hB.smul gp)]
  have hmax : hA.maxEigenvalue = (hB.smul gp).maxEigenvalue := by
    rw [← maxEigenvalue_reindex hA (cartesianCoordEquiv d₀ N)]
    have hre : (hA.reindex (cartesianCoordEquiv d₀ N)).maxEigenvalue =
        (isSymm_blockDiagonal_const (o := Fin (d₀ + 1)) (hB.smul gp)).maxEigenvalue := by
      congr 1
    rw [hre, maxEigenvalue_blockDiagonal_const (hB.smul gp)]
  rw [hmin, hmax, Matrix.IsSymm.minEigenvalue_smul hB hgp_nn,
    Matrix.IsSymm.maxEigenvalue_smul hB hgp_nn,
    minEigenvalue_blockDiagonal_const (isSymm_cartesianBlock N),
    maxEigenvalue_blockDiagonal_const (isSymm_cartesianBlock N),
    ← Matrix.IsSymm.minEigenvalue_smul (isSymm_cartesianBlock N) hgp_nn,
    ← Matrix.IsSymm.maxEigenvalue_smul (isSymm_cartesianBlock N) hgp_nn]
  exact ⟨minEigenvalue_smul_cartesianBlock N hgp_nn, maxEigenvalue_smul_cartesianBlock N hgp_nn⟩

/-- **2D Cartesian CBM extremal eigenvalues** (`d₀ = 1`, `eq:eiglarge`, `eq:eigsmall`). -/
theorem cartesianLattice2D_extremal_eigenvalues (N : ℕ) [NeZero N] {g gp' : ℝ → ℝ}
    {s rA gp : ℝ} (hs : 0 < s) (hrA : rA < Real.sqrt 2 * s) (hgp_nn : 0 ≤ gp)
    (hgs : g s = 0) (hg_zero : ∀ r, rA ≤ r → g r = 0)
    (hgp : gp' s = gp) (hgp_zero : ∀ r, rA ≤ r → gp' r = 0) :
    let A := cbmJacobian (cbmAllBlocks g gp' (cartesianBdryGrid 1 N s)
      (cartesianLatticeGrid 1 N s))
    have hA : A.IsSymm := isSymm_cbmJacobian_of_systemForce g gp' _ _
    hA.minEigenvalue = (-2 + 2 * Real.cos ((N : ℝ) * Real.pi / ((N : ℝ) + 1))) * gp ∧
      hA.maxEigenvalue = -2 * (1 - Real.cos (Real.pi / ((N : ℝ) + 1))) * gp :=
  cartesianLatticeGrid_extremal_eigenvalues 1 N hs (by simpa using hrA) hgp_nn hgs hg_zero
    hgp hgp_zero

/-- **3D Cartesian CBM extremal eigenvalues** (`d₀ = 2`, `eq:eiglarge`, `eq:eigsmall`). -/
theorem cartesianLattice3D_extremal_eigenvalues (N : ℕ) [NeZero N] {g gp' : ℝ → ℝ}
    {s rA gp : ℝ} (hs : 0 < s) (hrA : rA < Real.sqrt 2 * s) (hgp_nn : 0 ≤ gp)
    (hgs : g s = 0) (hg_zero : ∀ r, rA ≤ r → g r = 0)
    (hgp : gp' s = gp) (hgp_zero : ∀ r, rA ≤ r → gp' r = 0) :
    let A := cbmJacobian (cbmAllBlocks g gp' (cartesianBdryGrid 2 N s)
      (cartesianLatticeGrid 2 N s))
    have hA : A.IsSymm := isSymm_cbmJacobian_of_systemForce g gp' _ _
    hA.minEigenvalue = (-2 + 2 * Real.cos ((N : ℝ) * Real.pi / ((N : ℝ) + 1))) * gp ∧
      hA.maxEigenvalue = -2 * (1 - Real.cos (Real.pi / ((N : ℝ) + 1))) * gp :=
  cartesianLatticeGrid_extremal_eigenvalues 2 N hs (by simpa using hrA) hgp_nn hgs hg_zero
    hgp hgp_zero

/-- **Axial spherical unit directions** (`main.tex:789`): the six 3D Cartesian coordinate axis
directions `±e₀, ±e₁, ±e₂` equal `unitDir3D θ φ` at `θ ∈ {-π/2, 0, π/2}` and
`φ ∈ {0, π/2, π, 3π/2}`. -/
theorem cartesian_axis_unitDir3D :
    unitDir3D 0 0 = WithLp.toLp 2 ![1, 0, 0] ∧
    unitDir3D 0 (Real.pi / 2) = WithLp.toLp 2 ![0, 1, 0] ∧
    unitDir3D 0 Real.pi = WithLp.toLp 2 ![-1, 0, 0] ∧
    unitDir3D 0 (3 * Real.pi / 2) = WithLp.toLp 2 ![0, -1, 0] ∧
    (∀ φ, unitDir3D (Real.pi / 2) φ = WithLp.toLp 2 ![0, 0, 1]) ∧
    (∀ φ, unitDir3D (-(Real.pi / 2)) φ = WithLp.toLp 2 ![0, 0, -1]) := by
  have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.cos_add]; simp
  have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.sin_add]; simp
  refine ⟨?_, ?_, ?_, ?_, fun φ ↦ ?_, fun φ ↦ ?_⟩ <;> ext k <;> fin_cases k <;>
    simp [unitDir3D_def, hcos3, hsin3]

/-- **Concrete 3D (`d = 3, N = 2`) Cartesian cubic CBM witness** (`μ = 5.7, s = 1, r_A = 4/3 < √2`):
verifies `IsCBMForce`, derivative of `g`, lattice equilibrium `systemForce = 0`, Fréchet
differentiability `hasFDerivAt_systemForce`, and exact extremal eigenvalues `eq:eiglarge` and
`eq:eigsmall` (`-19/10` and `-19/30`) jointly. -/
theorem witness_cartesianLattice3D_cubic :
    let μ : ℝ := 57 / 10
    let s : ℝ := 1
    let rA : ℝ := 4 / 3
    let g := cubicForce μ s rA
    let gp' : ℝ → ℝ := fun r ↦ if r < rA then μ * (r - rA) * (3 * r - rA - 2 * s) else 0
    let x := cartesianLatticeGrid 2 2 s
    let x₀ := cartesianBdryGrid 2 2 s
    let A := cbmJacobian (cbmAllBlocks g gp' x₀ x)
    IsCBMForce g s rA ∧ (∀ r > 0, HasDerivAt g (gp' r) r) ∧
      rA < Real.sqrt 2 * s ∧ systemForce g x₀ x = 0 ∧
      HasFDerivAt (systemForce g x₀)
        (Matrix.toEuclideanCLM (n := Fin (2 ^ 3) × Fin 3) (𝕜 := ℝ) A) x ∧
      (isSymm_cbmJacobian_of_systemForce g gp' x₀ x).minEigenvalue = -(19 / 10 : ℝ) ∧
      (isSymm_cbmJacobian_of_systemForce g gp' x₀ x).maxEigenvalue = -(19 / 30 : ℝ) := by
  intro μ s rA g gp' x x₀ A
  have hg : IsCBMForce g s rA := cubicForce_isCBMForce (by norm_num [μ]) (by norm_num [s])
    (by norm_num [s, rA])
  have hrA : rA < Real.sqrt 2 * s := by
    rw [show s = 1 from rfl, mul_one, Real.lt_sqrt (by norm_num [rA])]; norm_num [rA]
  have hderiv : ∀ r > 0, HasDerivAt g (gp' r) r := fun r hr ↦ by
    by_cases hlt : r < rA
    · simpa [gp', hlt] using hasDerivAt_cubicForce_of_mem_Ioo (μ := μ) (s := s) (rA := rA) ⟨hr, hlt⟩
    · simpa [gp', hlt] using hasDerivAt_cubicForce_of_ge (μ := μ) (s := s) (rA := rA)
        (by norm_num [rA]) (not_lt.mp hlt)
  have hgs : g s = 0 := hg.apply_rest_eq_zero
  have hg_zero : ∀ r, rA ≤ r → g r = 0 := hg.2.2.2.2.2
  have hgp : gp' s = 19 / 30 := by dsimp [gp', μ, s, rA]; norm_num
  have hgp_zero : ∀ r, rA ≤ r → gp' r = 0 := fun r hr ↦ by simp [gp', not_lt.mpr hr]
  have heq : systemForce g x₀ x = 0 :=
    systemForce_cartesianLatticeGrid_eq_zero 2 2 (by norm_num [s]) (by simpa using hrA) hgs hg_zero
  have hne_all : ∀ (i : Fin (2 ^ 3)) (m : Fin (2 ^ 3 + Fintype.card (BdryGrid 2 2))),
      m.1 ≠ i.1 → cellCoord x i ≠ cbmAllCoord x x₀ m := fun i m hm he ↦ by
    let pPlus := freeToAllGrid ((gridIndexEquiv 3 2).symm i)
    let q := allGridEquiv 2 2 m
    have hq_ne : q ≠ pPlus := fun hq ↦ hm <| by
      simpa [Fin.ext_iff] using
        (allGridEquiv 2 2).injective (hq.trans (allGridEquiv_castAdd i).symm)
    have hex : ∃ l, q l ≠ pPlus l := by
      by_contra hcon; push Not at hcon; exact hq_ne (funext hcon)
    obtain ⟨l, hl⟩ := hex
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w l) he
    have hu : cellCoord x i l = ((pPlus l).1 : ℝ) * s := by
      simp [x, cellCoord_apply, cartesianLatticeGrid_apply, pPlus, freeToAllGrid]
    have hv : cbmAllCoord x x₀ m l = ((q l).1 : ℝ) * s := cbmAllCoord_cartesianLatticeGrid s m l
    rw [hu, hv, mul_one, mul_one] at h0
    exact hl (Fin.ext (by exact_mod_cast h0.symm))
  have hfree : ∀ i j : Fin (2 ^ 3), i ≠ j → cellCoord x i ≠ cellCoord x j := fun i j hij ↦ by
    simpa [cbmAllCoord_castAdd] using
      hne_all i (Fin.castAdd _ j) (by simp [Fin.ext_iff.not.mp hij.symm])
  have hfixed : ∀ (i : Fin (2 ^ 3)) (m : Fin (Fintype.card (BdryGrid 2 2))),
      cellCoord x i ≠ x₀ m := fun i m ↦ by
    simpa [cbmAllCoord_natAdd] using hne_all i (Fin.natAdd (2 ^ 3) m) (by simp; omega)
  have hfderiv : HasFDerivAt (systemForce g x₀)
      (Matrix.toEuclideanCLM (n := Fin (2 ^ 3) × Fin 3) (𝕜 := ℝ) A) x :=
    hasFDerivAt_systemForce x₀ hfree hfixed
      (fun i j hij ↦ hderiv _ (relDist_pos_of_ne (hfree i j hij)))
      (fun i m ↦ hderiv _ (relDist_pos_of_ne (hfixed i m)))
  have heig := cartesianLattice3D_extremal_eigenvalues 2 (g := g) (gp' := gp') (s := s)
    (rA := rA) (gp := 19 / 30) (by norm_num [s]) hrA (by norm_num) hgs hg_zero hgp hgp_zero
  have hcos1 : Real.cos (Real.pi / (((2 : ℕ) : ℝ) + 1)) = 1 / 2 := by
    rw [show Real.pi / (((2 : ℕ) : ℝ) + 1) = Real.pi / 3 by norm_num, Real.cos_pi_div_three]
  have hcos2 : Real.cos (((2 : ℕ) : ℝ) * Real.pi / (((2 : ℕ) : ℝ) + 1)) = -(1 / 2) := by
    rw [show ((2 : ℕ) : ℝ) * Real.pi / (((2 : ℕ) : ℝ) + 1) = Real.pi - Real.pi / 3 by
        norm_num; ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  refine ⟨hg, hderiv, hrA, heq, hfderiv, ?_, ?_⟩
  · have hmin := heig.1
    change (isSymm_cbmJacobian_of_systemForce g gp' x₀ x).minEigenvalue = _ at hmin
    rw [hmin, hcos2]; norm_num
  · have hmax := heig.2
    change (isSymm_cbmJacobian_of_systemForce g gp' x₀ x).maxEigenvalue = _ at hmax
    rw [hmax, hcos1]; norm_num

end CartesianGeneralDim

/-! ### 4. Two-Cell Relaxation Analytical Stability Step (Section 4.1) -/

section TwoCellRelaxation

/-- **Two-cell relaxation analytical stability step** (Section 4.1): for two free 3D cells at
rest separation `r = s` (`g(s) = 0`, `g'(s) = gp > 0`), the CBM Jacobian equals `prolifBlock n gp 0`
and `2 / |λ_min(A)| = 1 / gp`. -/
theorem twoCell_rest_stability_dt {g gp' : ℝ → ℝ} {s gp : ℝ} (hs : 0 < s) (hgp_pos : 0 < gp)
    (hgs : g s = 0) (hgp : gp' s = gp) {x : EuclideanSpace ℝ (Fin 2 × Fin 3)}
    (hdist : relDist (cellCoord x 0) (cellCoord x 1) = s) :
    let A := cbmJacobian (cbmAllBlocks g gp' Fin.elim0 x)
    let n : Fin 3 → ℝ := fun l ↦ relDir (cellCoord x 0) (cellCoord x 1) l
    A = prolifBlock n gp 0 ∧
      2 / |(isSymm_cbmJacobian_of_systemForce g gp' Fin.elim0 x).minEigenvalue| = 1 / gp := by
  intro A n
  have hne : cellCoord x 0 ≠ cellCoord x 1 := fun h0 ↦ by
    rw [h0, relDist_self] at hdist; linarith
  have hn : dotProduct n n = 1 := by
    have hsq : ‖relDir (cellCoord x 0) (cellCoord x 1)‖ ^ 2 = 1 := by
      rw [norm_relDir_of_ne hne, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [n, dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
  have hA01 : cbmAllBlocks g gp' Fin.elim0 x 0 (Fin.castAdd 0 1) = subJacobian n gp 0 := by
    rw [cbmAllBlocks_def, cbmAllCoord_castAdd, cbmPairSubJacobian_def, hdist, hgs, hgp, zero_div]
  have hA10 : cbmAllBlocks g gp' Fin.elim0 x 1 (Fin.castAdd 0 0) = subJacobian n gp 0 := by
    rw [cbmAllBlocks_def, cbmAllCoord_castAdd, cbmPairSubJacobian_swap, cbmPairSubJacobian_def,
      hdist, hgs, hgp, zero_div]
  have hAeq : A = prolifBlock n gp 0 := by
    ext ⟨i, k⟩ ⟨j, l⟩
    fin_cases i <;> fin_cases j <;> dsimp only [A] <;> rw [cbmJacobian_apply, prolifBlock_apply]
    · rw [ite_eq_left rfl, ite_eq_left rfl]
      change (-∑ m : Fin 2, if m.1 = 0 then (0 : ℝ) else
          cbmAllBlocks g gp' Fin.elim0 x 0 (Fin.castAdd 0 m) k l) = -subJacobian n gp 0 k l
      rw [Fin.sum_univ_two, ite_eq_left (by decide : ((0 : Fin (2 + 0)) : ℕ) = 0),
        ite_eq_right (by decide : ((1 : Fin (2 + 0)) : ℕ) ≠ 0), zero_add, hA01]
    · change (if (0 : Fin 2) = 1 then (0 : ℝ) else
          cbmAllBlocks g gp' Fin.elim0 x 0 (Fin.castAdd 0 1) k l) =
        if (0 : Fin 2) = 1 then -subJacobian n gp 0 k l else subJacobian n gp 0 k l
      rw [ite_eq_right (by decide : (0 : Fin 2) ≠ 1), ite_eq_right (by decide : (0 : Fin 2) ≠ 1),
        hA01]
    · change (if (1 : Fin 2) = 0 then (0 : ℝ) else
          cbmAllBlocks g gp' Fin.elim0 x 1 (Fin.castAdd 0 0) k l) =
        if (1 : Fin 2) = 0 then -subJacobian n gp 0 k l else subJacobian n gp 0 k l
      rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
        hA10]
    · rw [ite_eq_left rfl, ite_eq_left rfl]
      change (-∑ m : Fin 2, if m.1 = 1 then (0 : ℝ) else
          cbmAllBlocks g gp' Fin.elim0 x 1 (Fin.castAdd 0 m) k l) = -subJacobian n gp 0 k l
      rw [Fin.sum_univ_two, ite_eq_right (by decide : ((0 : Fin (2 + 0)) : ℕ) ≠ 1),
        ite_eq_left (by decide : ((1 : Fin (2 + 0)) : ℕ) = 1), add_zero, hA10]
  refine ⟨hAeq, ?_⟩
  have hmin_eq : (isSymm_cbmJacobian_of_systemForce g gp' Fin.elim0 x).minEigenvalue = -2 * gp := by
    have h1 := (prolifBlock_extremal_eigenvalues_3D hn hgp_pos le_rfl).1
    rw [show (isSymm_cbmJacobian_of_systemForce g gp' Fin.elim0 x).minEigenvalue =
        (isSymm_prolifBlock n gp 0).minEigenvalue by congr 1]
    exact h1
  rw [hmin_eq, abs_of_neg (by linarith), div_eq_div_iff (by linarith) hgp_pos.ne']; ring

end TwoCellRelaxation

end Papers.arxiv_2206_00339
