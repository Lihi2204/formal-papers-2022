module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunfei Song, "Positive Invariance Condition
   for Continuous Dynamical Systems Based on Nagumo Theorem", arXiv:2207.05429,
   https://arxiv.org/abs/2207.05429. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.Conic.SProcedure
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.LinearAlgebra.Matrix.Signature

import PaperLib.LinearAlgebra.QuadraticForm.Signature
import PaperLib.Optimization.Conic.FinitelyGenerated
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Matrix Inertia and Classical Convex Sets in Euclidean Space

This module formalizes the vector/matrix conventions and classical convex sets in
`EuclideanSpace ℝ (Fin n)` from Yunfei Song, *Positive Invariance Condition for Continuous
Dynamical Systems Based on Nagumo Theorem* (`arXiv:2207.05429v1`):

1. **Vector conventions and matrix inertia**: `Matrix.onesVec`, relations with
   `EuclideanSpace.single` and `Function.update`, and spectral inertia `Matrix.HasInertia Q a b c`
   with its dimension sum, unit-determinant criterion, and identification with `sigPos`, `sigNeg`,
   and `Matrix.signature`.
2. **Polyhedra, polytopes, polyhedral cones, and the nonnegative orthant**: `Convex.polyhedronH`
   and `Convex.activeConstraintsH` (via `TauCeti.IsConvexPolyhedron`), `Convex.polyhedronV` and
   `Convex.polytopeV` (with compactness and Minkowski's extreme-point theorem),
   `Convex.polyhedralConeH` and `Convex.polyhedralConeV` (closed via finitely generated proper
   cones), and `Convex.nonnegOrthantSet` with its H/V cone forms, interior, and boundary.
3. **Ellipsoids and Lorentz cones**: `Convex.ellipsoidSet` (via `Matrix.quadraticEllipsoid`),
   `Matrix.lorentzSignDiag`, `Convex.IsLorentzMatrix`, `Convex.lorentzConeSet`,
   `Convex.standardLorentzCone`, the factorization
   `Q = U * diagonal d * lorentzSignDiag n * diagonal d * Uᵀ`, the continuous linear equivalence
   `Convex.IsLorentzMatrix.toStandardLorentzEquiv`, and topological/witness theorems.

## Main declarations

- `Matrix.onesVec`, `Matrix.HasInertia`, `Matrix.HasInertia.add_eq`,
  `Matrix.HasInertia.isUnit_det_iff_zero_eq_zero`, `Matrix.HasInertia.sigPos_eq`,
  `Matrix.HasInertia.sigNeg_eq`, `Matrix.hasInertia_iff_sigPos_sigNeg_of_isUnit_det`,
  `Matrix.hasInertia_diagonal`, `Matrix.lorentzSignDiag`.
- `Convex.polyhedronH`, `Convex.activeConstraintsH`, `Convex.isConvexPolyhedron_polyhedronH`,
  `Convex.strict_subset_interior_polyhedronH`, `Convex.activeConstraintsH_nonempty_of_mem_frontier`,
  `Convex.polyhedronV`, `Convex.polytopeV`, `Convex.polytopeV_eq_convexHull_extremePoints`,
  `Convex.polyhedralConeH`, `Convex.polyhedralConeV`, `Convex.polyhedronV_eq_add`,
  `Convex.isClosed_polyhedronV`, `Convex.nonnegOrthantSet`, `Convex.interior_nonnegOrthantSet`,
  `Convex.frontier_nonnegOrthantSet`.
- `Convex.ellipsoidSet`, `Convex.convex_ellipsoidSet`, `Convex.isCompact_ellipsoidSet`,
  `Convex.interior_ellipsoidSet`, `Convex.frontier_ellipsoidSet`, `Convex.IsLorentzMatrix`,
  `Convex.lorentzConeSet`, `Convex.standardLorentzCone`,
  `Convex.IsLorentzMatrix.exists_spectral_factorization`,
  `Convex.IsLorentzMatrix.toStandardLorentzEquiv`, `Convex.IsLorentzMatrix.convex_lorentzConeSet`,
  `Convex.IsLorentzMatrix.interior_lorentzConeSet`,
  `Convex.IsLorentzMatrix.frontier_lorentzConeSet`, `Convex.isLorentzMatrix_lorentzSignDiag`,
  `Convex.exists_nonDiag_isLorentzMatrix_fin2`, `Convex.exists_nonDiag_isLorentzMatrix_fin3`.

## Source correspondence

- Section 1 (`invariancecondition.tex`, lines 165–178): `Matrix.HasInertia`, `Matrix.onesVec`,
  `Matrix.sum_single_ofLp_eq_onesVec`, `Matrix.onesVec_dotProduct_update`,
  `Convex.nonnegOrthantSet`.
- Section 2.2 (`\label{conset}`, lines 246–326): `\label{poly1}` (`Convex.polyhedronH`,
  `Convex.activeConstraintsH`), `\label{poly2}` (`Convex.polyhedronV`, `Convex.polytopeV`),
  `\label{polycone1}` (`Convex.polyhedralConeH`), `\label{polycone2}` (`Convex.polyhedralConeV`),
  `\label{elli}` (`Convex.ellipsoidSet`), `\label{ellicone}` and spectral decomposition (10)
  (`Matrix.lorentzSignDiag`, `Convex.IsLorentzMatrix`, `Convex.lorentzConeSet`,
  `Convex.standardLorentzCone`, `Convex.IsLorentzMatrix.exists_spectral_factorization`,
  `Convex.IsLorentzMatrix.toStandardLorentzEquiv`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_05429.Matrix

noncomputable section

open Set _root_.Matrix
open scoped Matrix MatrixOrder Pointwise InnerProductSpace

/-! ### Section 1: Vector Conventions, Matrix Inertia, and Lorentz Signature Diagonal -/

section OnesVec

/-- The all-ones coordinate vector $e = (1, \dots, 1)^\top \in \mathbb{R}^n$. -/
def onesVec (n : ℕ) : Fin n → ℝ := fun _ ↦ 1
lemma onesVec_def (n : ℕ) : onesVec n = fun _ ↦ 1 := by rfl
@[simp, grind =] lemma onesVec_apply (n : ℕ) (i : Fin n) : onesVec n i = 1 := by rfl
/-- Left dot product with `Matrix.onesVec n` sums the entries of `v`. -/
@[simp] theorem onesVec_dotProduct {n : ℕ} (v : Fin n → ℝ) : onesVec n ⬝ᵥ v = ∑ i, v i := by
  simp [dotProduct]
/-- Right dot product with `Matrix.onesVec n` sums the entries of `v`. -/
@[simp] theorem dotProduct_onesVec {n : ℕ} (v : Fin n → ℝ) : v ⬝ᵥ onesVec n = ∑ i, v i := by
  simp [dotProduct]
/-- The sum of the coordinate standard basis vectors equals `Matrix.onesVec n`. -/
theorem sum_single_ofLp_eq_onesVec (n : ℕ) :
    (∑ k : Fin n, (EuclideanSpace.single k (1 : ℝ)).ofLp) = onesVec n := by
  ext i; simp [Pi.single_apply]
/-- Updating entry $k$ of $v$ to $\alpha$ shifts $e^\top v$ by $\alpha - v_k$. -/
theorem onesVec_dotProduct_update {n : ℕ} (v : Fin n → ℝ) (k : Fin n) (α : ℝ) :
    onesVec n ⬝ᵥ Function.update v k α = onesVec n ⬝ᵥ v - v k + α := by
  rw [onesVec_dotProduct, onesVec_dotProduct, Finset.sum_update_of_mem (Finset.mem_univ k),
    Finset.sdiff_singleton_eq_erase]
  linarith [Finset.add_sum_erase Finset.univ v (Finset.mem_univ k)]

end OnesVec

section Inertia

variable {n : ℕ}

/-- Spectral inertia of a real square matrix: `Q.HasInertia a b c` means that `Q` is symmetric and
has `a` positive, `b` zero, and `c` negative eigenvalues (counted with multiplicity). -/
def HasInertia (Q : Matrix (Fin n) (Fin n) ℝ) (a b c : ℕ) : Prop :=
  ∃ hQ : Q.IsSymm,
    Fintype.card {i : Fin n // 0 < (isHermitian_iff_isSymm.mpr hQ).eigenvalues i} = a ∧
      Fintype.card {i : Fin n // (isHermitian_iff_isSymm.mpr hQ).eigenvalues i = 0} = b ∧
      Fintype.card {i : Fin n // (isHermitian_iff_isSymm.mpr hQ).eigenvalues i < 0} = c

lemma hasInertia_def (Q : Matrix (Fin n) (Fin n) ℝ) (a b c : ℕ) :
    Matrix.HasInertia Q a b c = ∃ hQ : Q.IsSymm,
      Fintype.card {i : Fin n // 0 < (isHermitian_iff_isSymm.mpr hQ).eigenvalues i} = a ∧
        Fintype.card {i : Fin n // (isHermitian_iff_isSymm.mpr hQ).eigenvalues i = 0} = b ∧
        Fintype.card {i : Fin n // (isHermitian_iff_isSymm.mpr hQ).eigenvalues i < 0} = c := by rfl
@[simp, grind =] lemma hasInertia_iff {Q : Matrix (Fin n) (Fin n) ℝ} {a b c : ℕ} :
    Matrix.HasInertia Q a b c ↔ ∃ hQ : Q.IsSymm,
      Fintype.card {i : Fin n // 0 < (isHermitian_iff_isSymm.mpr hQ).eigenvalues i} = a ∧
        Fintype.card {i : Fin n // (isHermitian_iff_isSymm.mpr hQ).eigenvalues i = 0} = b ∧
        Fintype.card {i : Fin n // (isHermitian_iff_isSymm.mpr hQ).eigenvalues i < 0} = c := by rfl
/-- Any matrix satisfying `Matrix.HasInertia` is symmetric. -/
theorem HasInertia.isSymm {Q : Matrix (Fin n) (Fin n) ℝ} {a b c : ℕ}
    (h : Matrix.HasInertia Q a b c) : Q.IsSymm := h.1
/-- The inertia triple `(a, b, c)` of a real symmetric matrix is uniquely determined. -/
theorem HasInertia.unique {Q : Matrix (Fin n) (Fin n) ℝ} {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (h₁ : Matrix.HasInertia Q a₁ b₁ c₁) (h₂ : Matrix.HasInertia Q a₂ b₂ c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  obtain ⟨hQ₁, ha₁, hb₁, hc₁⟩ := h₁
  obtain ⟨hQ₂, ha₂, hb₂, hc₂⟩ := h₂
  obtain rfl : hQ₁ = hQ₂ := Subsingleton.elim _ _
  exact ⟨ha₁.symm.trans ha₂, hb₁.symm.trans hb₂, hc₁.symm.trans hc₂⟩
private lemma card_pos_add_zero_add_neg (w : Fin n → ℝ) :
    Fintype.card {i : Fin n // 0 < w i} + Fintype.card {i : Fin n // w i = 0} +
      Fintype.card {i : Fin n // w i < 0} = n := by
  simp only [Fintype.card_subtype, Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hpt : ∀ i : Fin n,
      ((if 0 < w i then 1 else 0) + (if w i = 0 then 1 else 0)) +
        (if w i < 0 then 1 else 0) = 1 := fun i ↦ by
    rcases lt_trichotomy (w i) 0 with hneg | hzero | hpos
    · simp [hneg, hneg.ne, asymm hneg]
    · simp [hzero]
    · simp [hpos, hpos.ne', asymm hpos]
  simp [hpt]
/-- The positive, zero, and negative eigenvalue counts of a real `n × n` symmetric matrix sum to
`n`. -/
theorem HasInertia.add_eq {Q : Matrix (Fin n) (Fin n) ℝ} {a b c : ℕ}
    (h : Matrix.HasInertia Q a b c) : a + b + c = n := by
  obtain ⟨hQ, rfl, rfl, rfl⟩ := h
  exact card_pos_add_zero_add_neg (isHermitian_iff_isSymm.mpr hQ).eigenvalues
/-- A real symmetric matrix with inertia `(a, b, c)` has unit determinant if and only if `b = 0`. -/
theorem HasInertia.isUnit_det_iff_zero_eq_zero {Q : Matrix (Fin n) (Fin n) ℝ} {a b c : ℕ}
    (h : Matrix.HasInertia Q a b c) : IsUnit Q.det ↔ b = 0 := by
  obtain ⟨hQ, -, rfl, -⟩ := h
  let hH := isHermitian_iff_isSymm.mpr hQ
  have hdet : Q.det = ∏ i : Fin n, hH.eigenvalues i := by simpa using hH.det_eq_prod_eigenvalues
  rw [hdet, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff, Fintype.card_eq_zero_iff, isEmpty_subtype]
  simp
private lemma toQuadraticForm_equivalent_diagonal_eigenvalues
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) :
    Q.toQuadraticForm'.Equivalent
      (diagonal (isHermitian_iff_isSymm.mpr hQ).eigenvalues).toQuadraticForm' := by
  let hH := isHermitian_iff_isSymm.mpr hQ
  let d := hH.eigenvalues
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_star : (star U : Matrix (Fin n) (Fin n) ℝ) = Uᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hU_mul : U * Uᵀ = 1 := by
    rw [← hU_star]; exact Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : Q = U * diagonal d * Uᵀ := by
    have hst := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hst
    simpa [U, d, hU_star] using hst
  change Q.toQuadraticForm'.Equivalent (diagonal d).toQuadraticForm'
  rw [hspec]
  exact ⟨isometryEquivCongr (isUnit_det_of_mul_eq_one hU_mul) (diagonal d)⟩
/-- If `Matrix.HasInertia Q a b c`, then `sigPos Q.toQuadraticForm' = a`. -/
theorem HasInertia.sigPos_eq {Q : Matrix (Fin n) (Fin n) ℝ} {a b c : ℕ}
    (h : Matrix.HasInertia Q a b c) : _root_.sigPos Q.toQuadraticForm' = a := by
  obtain ⟨hQ, rfl, -, -⟩ := h
  rw [(toQuadraticForm_equivalent_diagonal_eigenvalues hQ).sigPos_eq, toQuadraticForm'_diagonal,
    QuadraticForm.sigPos_weightedSumSquares, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred,
    ← Fintype.card_subtype]
/-- If `Matrix.HasInertia Q a b c`, then `sigNeg Q.toQuadraticForm' = c`. -/
theorem HasInertia.sigNeg_eq {Q : Matrix (Fin n) (Fin n) ℝ} {a b c : ℕ}
    (h : Matrix.HasInertia Q a b c) : _root_.sigNeg Q.toQuadraticForm' = c := by
  obtain ⟨hQ, -, -, rfl⟩ := h
  rw [(toQuadraticForm_equivalent_diagonal_eigenvalues hQ).sigNeg_eq, toQuadraticForm'_diagonal,
    QuadraticForm.sigNeg_weightedSumSquares, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred,
    ← Fintype.card_subtype]
/-- If `Matrix.HasInertia Q a b c`, then `Q.signature = (a : ℤ) - (c : ℤ)`. -/
theorem HasInertia.signature_eq {Q : Matrix (Fin n) (Fin n) ℝ} {a b c : ℕ}
    (h : Matrix.HasInertia Q a b c) : Q.signature = (a : ℤ) - (c : ℤ) := by
  rw [Matrix.signature_def, h.sigPos_eq, h.sigNeg_eq]
/-- For a symmetric invertible real matrix `Q`, `Matrix.HasInertia Q a 0 c` holds if and only if
`sigPos Q.toQuadraticForm' = a` and `sigNeg Q.toQuadraticForm' = c`. -/
theorem hasInertia_iff_sigPos_sigNeg_of_isUnit_det {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQs : Q.IsSymm) (hQd : IsUnit Q.det) {a c : ℕ} :
    Matrix.HasInertia Q a 0 c ↔
      _root_.sigPos Q.toQuadraticForm' = a ∧ _root_.sigNeg Q.toQuadraticForm' = c := by
  refine ⟨fun h ↦ ⟨h.sigPos_eq, h.sigNeg_eq⟩, ?_⟩
  rintro ⟨ha, hc⟩
  let ev := (isHermitian_iff_isSymm.mpr hQs).eigenvalues
  have hcan : Matrix.HasInertia Q (Fintype.card {i // 0 < ev i}) (Fintype.card {i // ev i = 0})
      (Fintype.card {i // ev i < 0}) := ⟨hQs, rfl, rfl, rfl⟩
  exact ⟨hQs, hcan.sigPos_eq.symm.trans ha, (hcan.isUnit_det_iff_zero_eq_zero).mp hQd,
    hcan.sigNeg_eq.symm.trans hc⟩
/-- The spectral inertia of a real diagonal matrix `diagonal w` counts the positive, zero, and
negative entries of `w`. -/
theorem hasInertia_diagonal (w : Fin n → ℝ) :
    Matrix.HasInertia (diagonal w) (Fintype.card {i : Fin n // 0 < w i})
      (Fintype.card {i : Fin n // w i = 0}) (Fintype.card {i : Fin n // w i < 0}) := by
  have hsymm : (diagonal w).IsSymm := isSymm_diagonal w
  let ev := (isHermitian_iff_isSymm.mpr hsymm).eigenvalues
  have hcan : Matrix.HasInertia (diagonal w) (Fintype.card {i // 0 < ev i})
      (Fintype.card {i // ev i = 0}) (Fintype.card {i // ev i < 0}) := ⟨hsymm, rfl, rfl, rfl⟩
  have hpos : Fintype.card {i // 0 < ev i} = Fintype.card {i : Fin n // 0 < w i} := by
    rw [← hcan.sigPos_eq, toQuadraticForm'_diagonal, QuadraticForm.sigPos_weightedSumSquares,
      Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, ← Fintype.card_subtype]
  have hneg : Fintype.card {i // ev i < 0} = Fintype.card {i : Fin n // w i < 0} := by
    rw [← hcan.sigNeg_eq, toQuadraticForm'_diagonal, QuadraticForm.sigNeg_weightedSumSquares,
      Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, ← Fintype.card_subtype]
  have hsum₁ : Fintype.card {i // 0 < ev i} + Fintype.card {i // ev i = 0} +
      Fintype.card {i // ev i < 0} = n := hcan.add_eq
  have hsum₂ := card_pos_add_zero_add_neg w
  exact ⟨hsymm, hpos, by linarith, hneg⟩

end Inertia

section LorentzSignDiag

/-- The standard Lorentz signature diagonal matrix
$\tilde{I} = \mathrm{diag}(1, \dots, 1, -1) \in \mathbb{R}^{n \times n}$. -/
def lorentzSignDiag (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal fun i : Fin n ↦ if i.val + 1 = n then (-1 : ℝ) else 1
lemma lorentzSignDiag_def (n : ℕ) :
    lorentzSignDiag n = diagonal fun i : Fin n ↦ if i.val + 1 = n then (-1 : ℝ) else 1 := by rfl
@[simp, grind =] lemma lorentzSignDiag_apply (n : ℕ) (i j : Fin n) :
    lorentzSignDiag n i j = if i = j then (if i.val + 1 = n then (-1 : ℝ) else 1) else 0 := by
  rw [lorentzSignDiag_def, diagonal_apply]
/-- `Matrix.lorentzSignDiag n` is symmetric. -/
theorem isSymm_lorentzSignDiag (n : ℕ) : (lorentzSignDiag n).IsSymm := isSymm_diagonal _
/-- `Matrix.lorentzSignDiag n` is involutory: `lorentzSignDiag n * lorentzSignDiag n = 1`. -/
@[simp] theorem lorentzSignDiag_mul_self (n : ℕ) : lorentzSignDiag n * lorentzSignDiag n = 1 := by
  rw [lorentzSignDiag_def, diagonal_mul_diagonal]
  convert diagonal_one (n := Fin n) (α := ℝ) with i
  split_ifs <;> norm_num

end LorentzSignDiag

end

end Matrix

/-! ### Section 2.2: Polyhedra, Polytopes, Polyhedral Cones, and the Nonnegative Orthant -/

namespace Convex

noncomputable section

open Set _root_.Matrix
open scoped _root_.Matrix MatrixOrder Pointwise InnerProductSpace

section PolyhedronH

variable {m n : ℕ}

/-- Half-space (H-form) polyhedron $R[G, b] = \{x \in \mathbb{R}^n \mid G x \le b\}$. -/
def polyhedronH (G : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin m, (G *ᵥ x.ofLp) i ≤ b i}
lemma polyhedronH_def (G : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    polyhedronH G b = {x | ∀ i : Fin m, (G *ᵥ x.ofLp) i ≤ b i} := by rfl
@[simp, grind =] lemma mem_polyhedronH_iff {G : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ polyhedronH G b ↔ ∀ i : Fin m, (G *ᵥ x.ofLp) i ≤ b i := by
  rfl
/-- Set of active inequality indices $\{i \mid (G x)_i = b_i\}$ of `polyhedronH G b` at `x`. -/
def activeConstraintsH (G : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (Fin m) := {i : Fin m | (G *ᵥ x.ofLp) i = b i}
lemma activeConstraintsH_def (G : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    activeConstraintsH G b x = {i : Fin m | (G *ᵥ x.ofLp) i = b i} := by rfl
@[simp, grind =] lemma mem_activeConstraintsH_iff {G : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin m} :
    i ∈ activeConstraintsH G b x ↔ (G *ᵥ x.ofLp) i = b i := by rfl
private def rowLinearFunctional (G : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((EuclideanSpace.proj i).toLinearMap.comp G.toEuclideanLin)
private lemma rowLinearFunctional_apply (G : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) : rowLinearFunctional G i x = (G *ᵥ x.ofLp) i := by rfl
/-- Every H-polyhedron `polyhedronH G b` satisfies `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_polyhedronH (G : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    TauCeti.IsConvexPolyhedron (polyhedronH G b) := by
  let g : Fin m → (EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ) := fun i ↦
    (rowLinearFunctional G i).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin n)) (b i)
  have hEq : polyhedronH G b = {x | ∀ i : Fin m, g i x ≤ 0} := by
    ext x; simp [g, rowLinearFunctional_apply]
  exact hEq ▸ TauCeti.isConvexPolyhedron_setOf_forall g
/-- Every H-polyhedron `polyhedronH G b` is closed. -/
theorem isClosed_polyhedronH (G : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    IsClosed (polyhedronH G b) := (isConvexPolyhedron_polyhedronH G b).isClosed
/-- Every H-polyhedron `polyhedronH G b` is convex. -/
theorem convex_polyhedronH (G : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Convex ℝ (polyhedronH G b) := (isConvexPolyhedron_polyhedronH G b).convex
/-- The strict inequality locus $\{x \mid \forall i,\, (G x)_i < b_i\}$ lies in
`interior (polyhedronH G b)`. -/
theorem strict_subset_interior_polyhedronH (G : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin m, (G *ᵥ x.ofLp) i < b i} ⊆
      interior (polyhedronH G b) := by
  refine interior_maximal (fun x hx i ↦ (hx i).le) ?_
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt (rowLinearFunctional G i).continuous continuous_const
/-- Any boundary point `x ∈ frontier (polyhedronH G b)` belongs to `polyhedronH G b`. -/
theorem mem_polyhedronH_of_mem_frontier {G : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier (polyhedronH G b)) :
    x ∈ polyhedronH G b := ((isClosed_polyhedronH G b).frontier_eq ▸ hx).1
/-- At any boundary point `x ∈ frontier (polyhedronH G b)`, at least one defining linear inequality
is active (`(activeConstraintsH G b x).Nonempty`). -/
theorem activeConstraintsH_nonempty_of_mem_frontier {G : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier (polyhedronH G b)) :
    (activeConstraintsH G b x).Nonempty := by
  rw [(isClosed_polyhedronH G b).frontier_eq] at hx
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  refine hx.2 (strict_subset_interior_polyhedronH G b fun i ↦ lt_of_le_of_ne (hx.1 i) fun heq ↦ ?_)
  have hmem : i ∈ activeConstraintsH G b x := heq
  rwa [hemp] at hmem

end PolyhedronH

section PolyhedronVAndCones

variable {ℓ ℓ₁ ℓ₂ m n : ℕ}

/-- Vertex-ray (V-form) polyhedron generated by convex combinations of `x` plus conic combinations
of `xHat` in `EuclideanSpace ℝ (Fin n)`. -/
def polyhedronV (x : Fin ℓ₁ → EuclideanSpace ℝ (Fin n))
    (xHat : Fin ℓ₂ → EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∃ (θ : Fin ℓ₁ → ℝ) (θHat : Fin ℓ₂ → ℝ),
    (∀ i, 0 ≤ θ i) ∧ (∑ i, θ i = 1) ∧ (∀ j, 0 ≤ θHat j) ∧
      z = (∑ i, θ i • x i) + (∑ j, θHat j • xHat j)}
lemma polyhedronV_def (x : Fin ℓ₁ → EuclideanSpace ℝ (Fin n))
    (xHat : Fin ℓ₂ → EuclideanSpace ℝ (Fin n)) :
    polyhedronV x xHat = {z | ∃ (θ : Fin ℓ₁ → ℝ) (θHat : Fin ℓ₂ → ℝ),
      (∀ i, 0 ≤ θ i) ∧ (∑ i, θ i = 1) ∧ (∀ j, 0 ≤ θHat j) ∧
        z = (∑ i, θ i • x i) + (∑ j, θHat j • xHat j)} := by rfl
@[simp, grind =] lemma mem_polyhedronV_iff {x : Fin ℓ₁ → EuclideanSpace ℝ (Fin n)}
    {xHat : Fin ℓ₂ → EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ polyhedronV x xHat ↔ ∃ (θ : Fin ℓ₁ → ℝ) (θHat : Fin ℓ₂ → ℝ),
      (∀ i, 0 ≤ θ i) ∧ (∑ i, θ i = 1) ∧ (∀ j, 0 ≤ θHat j) ∧
        z = (∑ i, θ i • x i) + (∑ j, θHat j • xHat j) := by rfl
/-- Vertex (V-form) polytope generated by convex combinations of `x`. -/
def polytopeV (x : Fin ℓ₁ → EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∃ θ : Fin ℓ₁ → ℝ, (∀ i, 0 ≤ θ i) ∧ (∑ i, θ i = 1) ∧ z = ∑ i, θ i • x i}
lemma polytopeV_def (x : Fin ℓ₁ → EuclideanSpace ℝ (Fin n)) :
    polytopeV x = {z | ∃ θ : Fin ℓ₁ → ℝ, (∀ i, 0 ≤ θ i) ∧ (∑ i, θ i = 1) ∧ z = ∑ i, θ i • x i} := by
  rfl
@[simp, grind =] lemma mem_polytopeV_iff {x : Fin ℓ₁ → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ polytopeV x ↔ ∃ θ : Fin ℓ₁ → ℝ, (∀ i, 0 ≤ θ i) ∧ (∑ i, θ i = 1) ∧ z = ∑ i, θ i • x i := by
  rfl
/-- A V-polytope is the special case `ℓ₂ = 0` of `Convex.polyhedronV`. -/
theorem polytopeV_eq_polyhedronV_elim0 (x : Fin ℓ₁ → EuclideanSpace ℝ (Fin n)) :
    polytopeV x = polyhedronV x Fin.elim0 := by
  ext z; simp only [mem_polytopeV_iff, mem_polyhedronV_iff]
  exact ⟨fun ⟨θ, hθ0, hθ1, hz⟩ ↦ ⟨θ, Fin.elim0, hθ0, hθ1, fun j ↦ Fin.elim0 j, by simp [hz]⟩,
    fun ⟨θ, _, hθ0, hθ1, _, hz⟩ ↦ ⟨θ, hθ0, hθ1, by simpa using hz⟩⟩
/-- Every generator `x i` belongs to `Convex.polytopeV x`. -/
theorem mem_polytopeV_self (x : Fin ℓ₁ → EuclideanSpace ℝ (Fin n)) (i : Fin ℓ₁) :
    x i ∈ polytopeV x := by
  refine ⟨Pi.single i 1, fun j ↦ ?_, by simp, by simp [Pi.single_apply]⟩
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij]
/-- `Convex.polytopeV x` equals `convexHull ℝ (Set.range x)`. -/
theorem polytopeV_eq_convexHull_range (x : Fin ℓ₁ → EuclideanSpace ℝ (Fin n)) :
    polytopeV x = convexHull ℝ (Set.range x) := by
  apply Subset.antisymm
  · rintro z ⟨θ, hθ0, hθ1, rfl⟩
    exact mem_convexHull_of_exists_fintype θ x hθ0 hθ1 (fun i ↦ Set.mem_range_self i) rfl
  · refine convexHull_min (by rintro z ⟨i, rfl⟩; exact mem_polytopeV_self x i) ?_
    rintro u ⟨θ₁, hθ₁0, hθ₁1, rfl⟩ v ⟨θ₂, hθ₂0, hθ₂1, rfl⟩ a b ha hb hab
    refine ⟨fun i ↦ a * θ₁ i + b * θ₂ i,
      fun i ↦ add_nonneg (mul_nonneg ha (hθ₁0 i)) (mul_nonneg hb (hθ₂0 i)), ?_, ?_⟩
    · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hθ₁1, hθ₂1, mul_one, hab]
    · simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
/-- Every V-polytope `polytopeV x` is convex. -/
theorem convex_polytopeV (x : Fin ℓ₁ → EuclideanSpace ℝ (Fin n)) : Convex ℝ (polytopeV x) := by
  rw [polytopeV_eq_convexHull_range]; exact convex_convexHull ℝ _
/-- Every V-polytope `polytopeV x` is compact. -/
theorem isCompact_polytopeV (x : Fin ℓ₁ → EuclideanSpace ℝ (Fin n)) :
    IsCompact (polytopeV x) := by
  rw [polytopeV_eq_convexHull_range]; exact (Set.finite_range x).isCompact_convexHull ℝ
/-- Every V-polytope `polytopeV x` is closed. -/
theorem isClosed_polytopeV (x : Fin ℓ₁ → EuclideanSpace ℝ (Fin n)) :
    IsClosed (polytopeV x) := (isCompact_polytopeV x).isClosed
/-- Every V-polytope `polytopeV x` is bounded. -/
theorem isBounded_polytopeV (x : Fin ℓ₁ → EuclideanSpace ℝ (Fin n)) :
    Bornology.IsBounded (polytopeV x) := (isCompact_polytopeV x).isBounded
/-- Every extreme point of `polytopeV x` is one of the generating vertices `x i`. -/
theorem extremePoints_polytopeV_subset_range (x : Fin ℓ₁ → EuclideanSpace ℝ (Fin n)) :
    extremePoints ℝ (polytopeV x) ⊆ Set.range x := by
  rw [polytopeV_eq_convexHull_range]; exact extremePoints_convexHull_subset
/-- Minkowski's theorem for V-polytopes: `polytopeV x` equals the convex hull of its extreme
points. -/
theorem polytopeV_eq_convexHull_extremePoints (x : Fin ℓ₁ → EuclideanSpace ℝ (Fin n)) :
    polytopeV x = convexHull ℝ (extremePoints ℝ (polytopeV x)) := by
  have hfin : (extremePoints ℝ (polytopeV x)).Finite :=
    (Set.finite_range x).subset (extremePoints_polytopeV_subset_range x)
  have hclosed : IsClosed (convexHull ℝ (extremePoints ℝ (polytopeV x))) :=
    (hfin.isCompact_convexHull ℝ).isClosed
  have hkm := closure_convexHull_extremePoints (isCompact_polytopeV x) (convex_polytopeV x)
  rwa [hclosed.closure_eq, eq_comm] at hkm
/-- Half-space (H-form) polyhedral cone $R[G, 0] = \{x \in \mathbb{R}^n \mid G x \le 0\}$. -/
def polyhedralConeH (G : Matrix (Fin m) (Fin n) ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  polyhedronH G 0

lemma polyhedralConeH_def (G : Matrix (Fin m) (Fin n) ℝ) : polyhedralConeH G = polyhedronH G 0 := by
  rfl
@[simp, grind =] lemma mem_polyhedralConeH_iff {G : Matrix (Fin m) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ polyhedralConeH G ↔ ∀ i : Fin m, (G *ᵥ x.ofLp) i ≤ 0 := by rfl
/-- The origin belongs to `polyhedralConeH G`. -/
theorem zero_mem_polyhedralConeH (G : Matrix (Fin m) (Fin n) ℝ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ polyhedralConeH G := by simp
/-- Nonnegative scalar multiplication preserves `polyhedralConeH G`. -/
theorem smul_mem_polyhedralConeH {G : Matrix (Fin m) (Fin n) ℝ} {c : ℝ} (hc : 0 ≤ c)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ polyhedralConeH G) :
    c • z ∈ polyhedralConeH G := fun i ↦ by
  simpa [Matrix.mulVec_smul] using mul_nonpos_of_nonneg_of_nonpos hc (hz i)
/-- Every H-polyhedral cone `polyhedralConeH G` is closed. -/
theorem isClosed_polyhedralConeH (G : Matrix (Fin m) (Fin n) ℝ) : IsClosed (polyhedralConeH G) :=
  isClosed_polyhedronH G 0
/-- Every H-polyhedral cone `polyhedralConeH G` is convex. -/
theorem convex_polyhedralConeH (G : Matrix (Fin m) (Fin n) ℝ) : Convex ℝ (polyhedralConeH G) :=
  convex_polyhedronH G 0
/-- Every H-polyhedral cone satisfies `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_polyhedralConeH (G : Matrix (Fin m) (Fin n) ℝ) :
    TauCeti.IsConvexPolyhedron (polyhedralConeH G) := isConvexPolyhedron_polyhedronH G 0
/-- Ray-generated (V-form) polyhedral cone of nonnegative combinations of `xHat`. -/
def polyhedralConeV (xHat : Fin ℓ → EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∃ θHat : Fin ℓ → ℝ, (∀ j, 0 ≤ θHat j) ∧ z = ∑ j, θHat j • xHat j}
lemma polyhedralConeV_def (xHat : Fin ℓ → EuclideanSpace ℝ (Fin n)) :
    polyhedralConeV xHat =
      {z | ∃ θHat : Fin ℓ → ℝ, (∀ j, 0 ≤ θHat j) ∧ z = ∑ j, θHat j • xHat j} := by rfl
@[simp, grind =] lemma mem_polyhedralConeV_iff {xHat : Fin ℓ → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ polyhedralConeV xHat ↔
      ∃ θHat : Fin ℓ → ℝ, (∀ j, 0 ≤ θHat j) ∧ z = ∑ j, θHat j • xHat j := by rfl
private lemma polyhedralConeV_eq_coe_fgSpan (xHat : Fin ℓ → EuclideanSpace ℝ (Fin n)) :
    polyhedralConeV xHat = (ProperCone.fgSpan xHat : Set (EuclideanSpace ℝ (Fin n))) := by
  ext z; simp only [mem_polyhedralConeV_iff, SetLike.mem_coe, ProperCone.mem_fgSpan_iff, eq_comm]
/-- The origin belongs to `polyhedralConeV xHat`. -/
theorem zero_mem_polyhedralConeV (xHat : Fin ℓ → EuclideanSpace ℝ (Fin n)) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ polyhedralConeV xHat := ⟨0, fun _ ↦ le_rfl, by simp⟩
/-- Every generator ray vector `xHat j` belongs to `polyhedralConeV xHat`. -/
theorem mem_polyhedralConeV_self (xHat : Fin ℓ → EuclideanSpace ℝ (Fin n)) (j : Fin ℓ) :
    xHat j ∈ polyhedralConeV xHat :=
  (polyhedralConeV_eq_coe_fgSpan xHat).symm ▸ ProperCone.gen_mem_fgSpan xHat j
/-- Nonnegative scalar multiplication preserves `polyhedralConeV xHat`. -/
theorem smul_mem_polyhedralConeV {xHat : Fin ℓ → EuclideanSpace ℝ (Fin n)} {c : ℝ} (hc : 0 ≤ c)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ polyhedralConeV xHat) :
    c • z ∈ polyhedralConeV xHat := by
  obtain ⟨θHat, hθHat, rfl⟩ := mem_polyhedralConeV_iff.mp hz
  refine ⟨fun j ↦ c * θHat j, fun j ↦ mul_nonneg hc (hθHat j), ?_⟩
  simp_rw [mul_smul, ← Finset.smul_sum]
/-- Every V-polyhedral cone `polyhedralConeV xHat` is convex. -/
theorem convex_polyhedralConeV (xHat : Fin ℓ → EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (polyhedralConeV xHat) :=
  (polyhedralConeV_eq_coe_fgSpan xHat).symm ▸ (ProperCone.fgSpan xHat).convex
/-- Every V-polyhedral cone `polyhedralConeV xHat` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_polyhedralConeV (xHat : Fin ℓ → EuclideanSpace ℝ (Fin n)) :
    IsClosed (polyhedralConeV xHat) :=
  (polyhedralConeV_eq_coe_fgSpan xHat).symm ▸ (ProperCone.fgSpan xHat).isClosed
/-- Minkowski-sum decomposition `polyhedronV x xHat = polytopeV x + polyhedralConeV xHat`. -/
theorem polyhedronV_eq_add (x : Fin ℓ₁ → EuclideanSpace ℝ (Fin n))
    (xHat : Fin ℓ₂ → EuclideanSpace ℝ (Fin n)) :
    polyhedronV x xHat = polytopeV x + polyhedralConeV xHat := by
  ext z; simp only [mem_polyhedronV_iff, Set.mem_add, mem_polytopeV_iff, mem_polyhedralConeV_iff]
  exact ⟨fun ⟨θ, θHat, hθ0, hθ1, hθHat0, hz⟩ ↦
      ⟨∑ i, θ i • x i, ⟨θ, hθ0, hθ1, rfl⟩, ∑ j, θHat j • xHat j, ⟨θHat, hθHat0, rfl⟩, hz.symm⟩,
    fun ⟨_, ⟨θ, hθ0, hθ1, rfl⟩, _, ⟨θHat, hθHat0, rfl⟩, hz⟩ ↦ ⟨θ, θHat, hθ0, hθ1, hθHat0, hz.symm⟩⟩
/-- Every V-polyhedron `polyhedronV x xHat` is convex. -/
theorem convex_polyhedronV (x : Fin ℓ₁ → EuclideanSpace ℝ (Fin n))
    (xHat : Fin ℓ₂ → EuclideanSpace ℝ (Fin n)) : Convex ℝ (polyhedronV x xHat) :=
  polyhedronV_eq_add x xHat ▸ (convex_polytopeV x).add (convex_polyhedralConeV xHat)
/-- Every V-polyhedron `polyhedronV x xHat` is closed. -/
theorem isClosed_polyhedronV (x : Fin ℓ₁ → EuclideanSpace ℝ (Fin n))
    (xHat : Fin ℓ₂ → EuclideanSpace ℝ (Fin n)) : IsClosed (polyhedronV x xHat) :=
  polyhedronV_eq_add x xHat ▸
    (isClosed_polyhedralConeV xHat).add_left_of_isCompact (isCompact_polytopeV x)

end PolyhedronVAndCones

section NonnegOrthant

/-- The nonnegative orthant $\mathbb{R}^n_+ = \{x \in \mathbb{R}^n \mid \forall i,\, 0 \le x_i\}$.
-/
def nonnegOrthantSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i : Fin n, 0 ≤ x i}
lemma nonnegOrthantSet_def (n : ℕ) :
    nonnegOrthantSet n = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 ≤ x i} := by rfl
@[simp, grind =] lemma mem_nonnegOrthantSet_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ nonnegOrthantSet n ↔ ∀ i : Fin n, 0 ≤ x i := by rfl
/-- H-cone representation `nonnegOrthantSet n = polyhedralConeH (-1)`. -/
theorem nonnegOrthantSet_eq_polyhedralConeH (n : ℕ) :
    nonnegOrthantSet n = polyhedralConeH (-1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext x; simp [Matrix.neg_mulVec, Matrix.one_mulVec]
/-- V-cone representation of `nonnegOrthantSet n` from the standard Euclidean basis vectors. -/
theorem nonnegOrthantSet_eq_polyhedralConeV (n : ℕ) :
    nonnegOrthantSet n = polyhedralConeV (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)) := by
  ext x; simp only [mem_nonnegOrthantSet_iff, mem_polyhedralConeV_iff]
  exact ⟨fun hx ↦ ⟨fun i ↦ x i, hx, by ext k; simp [Pi.single_apply]⟩,
    by rintro ⟨θHat, hθHat, rfl⟩ i; simpa [Pi.single_apply] using hθHat i⟩
/-- The nonnegative orthant `nonnegOrthantSet n` is closed. -/
theorem isClosed_nonnegOrthantSet (n : ℕ) : IsClosed (nonnegOrthantSet n) :=
  nonnegOrthantSet_eq_polyhedralConeH n ▸ isClosed_polyhedralConeH (-1)
/-- The nonnegative orthant `nonnegOrthantSet n` is convex. -/
theorem convex_nonnegOrthantSet (n : ℕ) : Convex ℝ (nonnegOrthantSet n) :=
  nonnegOrthantSet_eq_polyhedralConeH n ▸ convex_polyhedralConeH (-1)
/-- The interior of `nonnegOrthantSet n` is $\{x \in \mathbb{R}^n \mid \forall i,\, 0 < x_i\}$. -/
theorem interior_nonnegOrthantSet (n : ℕ) :
    interior (nonnegOrthantSet n) = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 < x i} := by
  apply Subset.antisymm
  · intro x hx i
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    let y : EuclideanSpace ℝ (Fin n) := x - (r / 2) • EuclideanSpace.single i (1 : ℝ)
    have hy_mem : y ∈ nonnegOrthantSet n := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        EuclideanSpace.orthonormal_single.1 i, mul_one, Real.norm_of_nonneg (by positivity)]
      linarith
    have hyi : 0 ≤ y i := hy_mem i
    have hsi : (EuclideanSpace.single i (1 : ℝ)) i = 1 := by simp
    simp only [y, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hsi, mul_one] at hyi
    linarith
  · refine interior_maximal (fun x hx i ↦ (hx i).le) ?_
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const (EuclideanSpace.proj i).continuous
/-- The topological boundary of `nonnegOrthantSet n` consists of coordinatewise nonnegative vectors
with at least one zero coordinate. -/
theorem frontier_nonnegOrthantSet (n : ℕ) :
    frontier (nonnegOrthantSet n) =
      {x : EuclideanSpace ℝ (Fin n) | (∀ i : Fin n, 0 ≤ x i) ∧ ∃ i : Fin n, x i = 0} := by
  rw [(isClosed_nonnegOrthantSet n).frontier_eq, interior_nonnegOrthantSet]
  ext x; simp only [Set.mem_sdiff, mem_nonnegOrthantSet_iff, Set.mem_ofPred_eq]
  push Not
  exact and_congr_right fun hx ↦ exists_congr fun i ↦
    ⟨fun hle ↦ le_antisymm hle (hx i), fun heq ↦ heq.le⟩

end NonnegOrthant

/-! ### Section 2.2: Ellipsoids Centered at the Origin -/

section Ellipsoid

variable {n : ℕ}

/-- Origin-centered ellipsoid $\mathcal{E} = \{x \in \mathbb{R}^n \mid x^\top Q x \le 1\}$. -/
def ellipsoidSet (Q : Matrix (Fin n) (Fin n) ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) ≤ 1}
lemma ellipsoidSet_def (Q : Matrix (Fin n) (Fin n) ℝ) :
    ellipsoidSet Q = {x : EuclideanSpace ℝ (Fin n) | x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) ≤ 1} := by rfl
@[simp, grind =] lemma mem_ellipsoidSet_iff {Q : Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ ellipsoidSet Q ↔ x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) ≤ 1 := by rfl
private lemma continuous_quadForm (Q : Matrix (Fin n) (Fin n) ℝ) :
    Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) := by
  have hEq : (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) =
      fun x ↦ ⟪x, Q.toEuclideanLin x⟫_ℝ :=
    funext fun x ↦ (Matrix.inner_toEuclideanLin_eq_dotProduct Q x x).symm
  exact hEq ▸ continuous_id.inner (LinearMap.continuous_of_finiteDimensional Q.toEuclideanLin)
/-- Every quadratic sublevel set `ellipsoidSet Q` is closed. -/
theorem isClosed_ellipsoidSet (Q : Matrix (Fin n) (Fin n) ℝ) : IsClosed (ellipsoidSet Q) :=
  isClosed_le (continuous_quadForm Q) continuous_const

section PosDefEllipsoid

variable {Q : Matrix (Fin n) (Fin n) ℝ}

/-- For positive definite `Q`, `ellipsoidSet Q` coincides with `Matrix.quadraticEllipsoid 0 Q⁻¹`. -/
theorem ellipsoidSet_eq_quadraticEllipsoid (hQ : Q.PosDef) :
    ellipsoidSet Q = Matrix.quadraticEllipsoid 0 Q⁻¹ := by
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  ext x
  rw [mem_ellipsoidSet_iff, Matrix.mem_quadraticEllipsoid_iff_dotProduct, sub_zero,
    Matrix.nonsing_inv_nonsing_inv Q hdet]
/-- For positive definite `Q`, `ellipsoidSet Q` is convex. -/
theorem convex_ellipsoidSet (hQ : Q.PosDef) : Convex ℝ (ellipsoidSet Q) :=
  ellipsoidSet_eq_quadraticEllipsoid hQ ▸ Matrix.convex_quadraticEllipsoid 0 hQ.inv
/-- For positive definite `Q`, `ellipsoidSet Q` is compact. -/
theorem isCompact_ellipsoidSet (hQ : Q.PosDef) : IsCompact (ellipsoidSet Q) :=
  ellipsoidSet_eq_quadraticEllipsoid hQ ▸ Matrix.isCompact_quadraticEllipsoid 0 hQ.inv
/-- For positive definite `Q`, `ellipsoidSet Q` is bounded. -/
theorem isBounded_ellipsoidSet (hQ : Q.PosDef) : Bornology.IsBounded (ellipsoidSet Q) :=
  (isCompact_ellipsoidSet hQ).isBounded
/-- For positive definite `Q`, `interior (ellipsoidSet Q)` is
$\{x \in \mathbb{R}^n \mid x^\top Q x < 1\}$. -/
theorem interior_ellipsoidSet (hQ : Q.PosDef) :
    interior (ellipsoidSet Q) = {x : EuclideanSpace ℝ (Fin n) | x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) < 1} := by
  apply Subset.antisymm
  · intro x hx
    by_cases hx0 : x = 0
    · subst hx0; simp
    · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
      have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hx_ofLp : x.ofLp ≠ 0 := fun h0 ↦ hx0 (WithLp.ofLp_injective 2 h0)
      have hq_pos : 0 < x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) := by simpa using hQ.dotProduct_mulVec_pos hx_ofLp
      let ε : ℝ := r / (2 * ‖x‖)
      have hε : 0 < ε := div_pos hr (by positivity)
      have hy_mem : (1 + ε) • x ∈ ellipsoidSet Q := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, show (1 + ε) • x - x = ε • x by module, norm_smul,
          Real.norm_of_nonneg hε.le]
        have hmul : ε * ‖x‖ = r / 2 := by dsimp [ε]; field_simp [hnorm.ne']
        linarith
      rw [mem_ellipsoidSet_iff] at hy_mem
      have hscale : ((1 + ε) • x).ofLp ⬝ᵥ (Q *ᵥ ((1 + ε) • x).ofLp) =
          (1 + ε) ^ 2 * (x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) := by
        simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
          smul_eq_mul]; ring
      rw [hscale] at hy_mem
      exact (lt_mul_of_one_lt_left hq_pos (by nlinarith)).trans_le hy_mem
  · exact interior_maximal (fun _ hx ↦ mem_ellipsoidSet_iff.mpr (LT.lt.le hx))
      (isOpen_lt (continuous_quadForm Q) continuous_const)
/-- For positive definite `Q`, the origin belongs to `interior (ellipsoidSet Q)`. -/
theorem zero_mem_interior_ellipsoidSet (hQ : Q.PosDef) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (ellipsoidSet Q) := by
  rw [interior_ellipsoidSet hQ]; simp
/-- For positive definite `Q`, `frontier (ellipsoidSet Q)` is
$\{x \in \mathbb{R}^n \mid x^\top Q x = 1\}$. -/
theorem frontier_ellipsoidSet (hQ : Q.PosDef) :
    frontier (ellipsoidSet Q) = {x : EuclideanSpace ℝ (Fin n) | x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) = 1} := by
  rw [(isClosed_ellipsoidSet Q).frontier_eq, interior_ellipsoidSet hQ]
  ext x; simp only [Set.mem_sdiff, mem_ellipsoidSet_iff, Set.mem_ofPred_eq, not_lt]
  exact ⟨fun ⟨hle, hge⟩ ↦ le_antisymm hle hge, fun heq ↦ ⟨heq.le, heq.ge⟩⟩
/-- In positive dimension (`[NeZero n]`), `frontier (ellipsoidSet Q)` is nonempty. -/
theorem frontier_ellipsoidSet_nonempty [NeZero n] (hQ : Q.PosDef) :
    (frontier (ellipsoidSet Q)).Nonempty := by
  rw [frontier_ellipsoidSet hQ]
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1
  have he₀ : e₀.ofLp ≠ 0 := fun h0 ↦ by simpa [e₀] using congrFun h0 ⟨0, NeZero.pos n⟩
  have hq : 0 < e₀.ofLp ⬝ᵥ (Q *ᵥ e₀.ofLp) := by simpa using hQ.dotProduct_mulVec_pos he₀
  refine ⟨(Real.sqrt (e₀.ofLp ⬝ᵥ (Q *ᵥ e₀.ofLp)))⁻¹ • e₀, ?_⟩
  simp only [Set.mem_ofPred_eq, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  have hsq : (Real.sqrt (e₀.ofLp ⬝ᵥ (Q *ᵥ e₀.ofLp)))⁻¹ *
      ((Real.sqrt (e₀.ofLp ⬝ᵥ (Q *ᵥ e₀.ofLp)))⁻¹ * (e₀.ofLp ⬝ᵥ (Q *ᵥ e₀.ofLp))) =
      ((Real.sqrt (e₀.ofLp ⬝ᵥ (Q *ᵥ e₀.ofLp))) ^ 2)⁻¹ * (e₀.ofLp ⬝ᵥ (Q *ᵥ e₀.ofLp)) := by ring
  rw [hsq, Real.sq_sqrt hq.le, inv_mul_cancel₀ hq.ne']

end PosDefEllipsoid

end Ellipsoid

/-! ### Section 2.2: Lorentz Matrices, Spectral Factorization, and Lorentz Cones -/

section LorentzCone

variable {n : ℕ}

/-- Hypothesis predicate for a Lorentz cone shape pair `(Q, u)` in `ℝⁿ`: `Q` is symmetric and
nonsingular with inertia `(n - 1, 0, 1)`, and `u` is a unit eigenvector corresponding to the unique
negative eigenvalue of `Q`. -/
def IsLorentzMatrix (Q : Matrix (Fin n) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n)) : Prop :=
  Q.IsSymm ∧ IsUnit Q.det ∧ Matrix.HasInertia Q (n - 1) 0 1 ∧
    ‖u‖ = 1 ∧ ∃ lam : ℝ, lam < 0 ∧ Q *ᵥ u.ofLp = lam • u.ofLp
lemma isLorentzMatrix_def (Q : Matrix (Fin n) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    IsLorentzMatrix Q u = (Q.IsSymm ∧ IsUnit Q.det ∧ Matrix.HasInertia Q (n - 1) 0 1 ∧
      ‖u‖ = 1 ∧ ∃ lam : ℝ, lam < 0 ∧ Q *ᵥ u.ofLp = lam • u.ofLp) := by rfl
@[simp, grind =] lemma isLorentzMatrix_iff {Q : Matrix (Fin n) (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin n)} :
    IsLorentzMatrix Q u ↔ Q.IsSymm ∧ IsUnit Q.det ∧ Matrix.HasInertia Q (n - 1) 0 1 ∧
      ‖u‖ = 1 ∧ ∃ lam : ℝ, lam < 0 ∧ Q *ᵥ u.ofLp = lam • u.ofLp := by rfl
/-- Origin-vertex Lorentz cone $\mathcal{C}_L = \{x \in \mathbb{R}^n \mid x^\top Q x \le 0,\;
x^\top Q u \le 0\}$ in `EuclideanSpace ℝ (Fin n)`. -/
def lorentzConeSet (Q : Matrix (Fin n) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) ≤ 0 ∧ x.ofLp ⬝ᵥ (Q *ᵥ u.ofLp) ≤ 0}
lemma lorentzConeSet_def (Q : Matrix (Fin n) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    lorentzConeSet Q u =
      {x | x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) ≤ 0 ∧ x.ofLp ⬝ᵥ (Q *ᵥ u.ofLp) ≤ 0} := by rfl
@[simp, grind =] lemma mem_lorentzConeSet_iff {Q : Matrix (Fin n) (Fin n) ℝ}
    {u x : EuclideanSpace ℝ (Fin n)} :
    x ∈ lorentzConeSet Q u ↔ x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) ≤ 0 ∧ x.ofLp ⬝ᵥ (Q *ᵥ u.ofLp) ≤ 0 := by rfl
/-- The origin belongs to `lorentzConeSet Q u`. -/
theorem zero_mem_lorentzConeSet (Q : Matrix (Fin n) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ lorentzConeSet Q u := by simp
/-- Nonnegative scalar multiplication preserves `lorentzConeSet Q u`. -/
theorem smul_mem_lorentzConeSet {Q : Matrix (Fin n) (Fin n) ℝ} {u : EuclideanSpace ℝ (Fin n)}
    {c : ℝ} (hc : 0 ≤ c) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ lorentzConeSet Q u) :
    c • x ∈ lorentzConeSet Q u := by
  refine ⟨?_, by simpa [WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul] using
    mul_nonpos_of_nonneg_of_nonpos hc hx.2⟩
  have h1 : (c • x).ofLp ⬝ᵥ (Q *ᵥ (c • x).ofLp) = c ^ 2 * (x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) := by
    simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul]; ring
  exact h1 ▸ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hx.1
/-- Every Lorentz cone `lorentzConeSet Q u` is closed. -/
theorem isClosed_lorentzConeSet (Q : Matrix (Fin n) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    IsClosed (lorentzConeSet Q u) := by
  have hlin : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp ⬝ᵥ (Q *ᵥ u.ofLp) := by
    have hEq : (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp ⬝ᵥ (Q *ᵥ u.ofLp)) =
        fun x ↦ ⟪x, Q.toEuclideanLin u⟫_ℝ :=
      funext fun x ↦ (Matrix.inner_toEuclideanLin_eq_dotProduct Q x u).symm
    exact hEq ▸ continuous_id.inner continuous_const
  exact (isClosed_le (continuous_quadForm Q) continuous_const).inter
    (isClosed_le hlin continuous_const)
/-- The standard Lorentz cone $\mathcal{C}_L^* = \{x \in \mathbb{R}^n \mid x^\top \tilde{I} x \le 0,
\; x^\top \tilde{I} e_n \le 0\}$ with axis along the last standard basis vector $e_n$. -/
def standardLorentzCone (n : ℕ) [NeZero n] : Set (EuclideanSpace ℝ (Fin n)) :=
  lorentzConeSet (Matrix.lorentzSignDiag n)
    (EuclideanSpace.single ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ 1)
lemma standardLorentzCone_def (n : ℕ) [NeZero n] :
    standardLorentzCone n = lorentzConeSet (Matrix.lorentzSignDiag n)
      (EuclideanSpace.single ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ 1) := by rfl
private lemma lorentzSignDiag_quadForm (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    x.ofLp ⬝ᵥ (Matrix.lorentzSignDiag n *ᵥ x.ofLp) =
      ∑ i : Fin n, (if i.val + 1 = n then (-1 : ℝ) else 1) * (x i) ^ 2 := by
  simp only [Matrix.lorentzSignDiag_def, dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ by ring
private lemma lorentzSignDiag_dotProduct_last (n : ℕ) [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    x.ofLp ⬝ᵥ (Matrix.lorentzSignDiag n *ᵥ
      (EuclideanSpace.single ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ (1 : ℝ)).ofLp) =
      -x ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have hlast : lastIdx.val + 1 = n := Nat.sub_add_cancel (NeZero.pos n)
  change x.ofLp ⬝ᵥ (Matrix.lorentzSignDiag n *ᵥ (EuclideanSpace.single lastIdx (1 : ℝ)).ofLp) =
    -x lastIdx
  simp only [Matrix.lorentzSignDiag_def, dotProduct, Matrix.mulVec_diagonal]
  have hterm : ∀ i : Fin n,
      x.ofLp i * ((if i.val + 1 = n then (-1 : ℝ) else 1) *
        (EuclideanSpace.single lastIdx (1 : ℝ)).ofLp i) =
      if i = lastIdx then -x lastIdx else 0 := fun i ↦ by
    by_cases hi : i = lastIdx
    · subst hi; simp [hlast]
    · simp [hi]
  simp_rw [hterm]
  simp
/-- Coordinate membership characterization of `Convex.standardLorentzCone n`. -/
@[simp, grind =] theorem mem_standardLorentzCone_iff [NeZero n] {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ standardLorentzCone n ↔
      (∑ i : Fin n, (if i.val + 1 = n then (-1 : ℝ) else 1) * (x i) ^ 2 ≤ 0) ∧
        0 ≤ x ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
  rw [standardLorentzCone_def, mem_lorentzConeSet_iff, lorentzSignDiag_quadForm,
    lorentzSignDiag_dotProduct_last, neg_nonpos]

/-! #### Standard Lorentz Cone Norm-Slice Decomposition -/
private def lorentzSliceProj (n : ℕ) [NeZero n] :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
    (EuclideanSpace.proj lastIdx).smulRight (EuclideanSpace.single lastIdx (1 : ℝ))
private lemma lorentzSliceProj_apply_eq [NeZero n] (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    lorentzSliceProj n x i =
      if i = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ then 0 else x i := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  change x i - (x lastIdx • EuclideanSpace.single lastIdx (1 : ℝ)) i =
    if i = lastIdx then 0 else x i
  by_cases hi : i = lastIdx
  · subst hi; simp
  · simp [hi]
private lemma norm_sq_lorentzSliceProj_sub_last_sq [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    ‖lorentzSliceProj n x‖ ^ 2 - (x ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) ^ 2 =
      x.ofLp ⬝ᵥ (Matrix.lorentzSignDiag n *ᵥ x.ofLp) := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  rw [EuclideanSpace.norm_sq_eq, lorentzSignDiag_quadForm]
  have hsplit := (Finset.add_sum_erase Finset.univ
    (fun i : Fin n ↦ (if i.val + 1 = n then (-1 : ℝ) else 1) * (x i) ^ 2)
    (Finset.mem_univ lastIdx)).symm
  have hsplit_norm := (Finset.add_sum_erase Finset.univ
    (fun i : Fin n ↦ ‖lorentzSliceProj n x i‖ ^ 2) (Finset.mem_univ lastIdx)).symm
  have hlast : lastIdx.val + 1 = n := Nat.sub_add_cancel (NeZero.pos n)
  have herase : ∑ i ∈ Finset.univ.erase lastIdx, ‖lorentzSliceProj n x i‖ ^ 2 =
      ∑ i ∈ Finset.univ.erase lastIdx,
        (if i.val + 1 = n then (-1 : ℝ) else 1) * (x i) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i ≠ lastIdx := Finset.ne_of_mem_erase hi
    have hval : i.val + 1 ≠ n := fun h ↦ hne (Fin.ext (by dsimp [lastIdx]; omega))
    have hproj_i : lorentzSliceProj n x i = x i := by
      rw [lorentzSliceProj_apply_eq]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)
    rw [hproj_i, ite_eq_right_iff.mpr fun h ↦ False.elim (hval h), one_mul,
      Real.norm_eq_abs, sq_abs]
  have h0 : ‖lorentzSliceProj n x lastIdx‖ ^ 2 = 0 := by
    have hp0 : lorentzSliceProj n x lastIdx = 0 := by
      rw [lorentzSliceProj_apply_eq]; simp [lastIdx]
    simp [hp0]
  rw [hsplit, hsplit_norm, h0, zero_add, herase]
  simp only [hlast, ↓reduceIte]; ring
private lemma mem_standardLorentzCone_iff_norm_le [NeZero n] {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ standardLorentzCone n ↔
      ‖lorentzSliceProj n x‖ ≤ x ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
  rw [standardLorentzCone_def, mem_lorentzConeSet_iff, ← norm_sq_lorentzSliceProj_sub_last_sq,
    lorentzSignDiag_dotProduct_last, neg_nonpos]
  refine ⟨fun ⟨hsq, hnonneg⟩ ↦ ?_, fun hle ↦
    ⟨by nlinarith [norm_nonneg (lorentzSliceProj n x)], (norm_nonneg _).trans hle⟩⟩
  have habs := sq_le_sq.mp (by linarith :
    ‖lorentzSliceProj n x‖ ^ 2 ≤ (x ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) ^ 2)
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hnonneg] at habs
private lemma convex_standardLorentzCone (n : ℕ) [NeZero n] :
    Convex ℝ (standardLorentzCone n) := by
  intro x hx y hy a b ha hb _
  rw [mem_standardLorentzCone_iff_norm_le] at hx hy ⊢
  calc ‖lorentzSliceProj n (a • x + b • y)‖
      = ‖a • lorentzSliceProj n x + b • lorentzSliceProj n y‖ := by
        rw [map_add, map_smul, map_smul]
    _ ≤ ‖a • lorentzSliceProj n x‖ + ‖b • lorentzSliceProj n y‖ := norm_add_le _ _
    _ = a * ‖lorentzSliceProj n x‖ + b * ‖lorentzSliceProj n y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * x ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ +
          b * y ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by nlinarith
    _ = (a • x + b • y) ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by simp
private lemma salient_standardLorentzCone [NeZero n] {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ standardLorentzCone n) (hnx : -x ∈ standardLorentzCone n) : x = 0 := by
  rw [mem_standardLorentzCone_iff_norm_le] at hx hnx
  rw [map_neg, norm_neg, PiLp.neg_apply] at hnx
  have hlast0 : x ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ = 0 := by
    linarith [norm_nonneg (lorentzSliceProj n x)]
  have hproj0 : lorentzSliceProj n x = 0 := norm_le_zero_iff.mp (hx.trans_eq hlast0)
  ext i
  by_cases hi : i = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  · subst hi; simp [hlast0]
  · simpa [lorentzSliceProj_apply_eq, hi] using
      congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hproj0
private lemma interior_standardLorentzCone_eq (n : ℕ) [NeZero n] :
    interior (standardLorentzCone n) = {x : EuclideanSpace ℝ (Fin n) |
      x.ofLp ⬝ᵥ (Matrix.lorentzSignDiag n *ᵥ x.ofLp) < 0 ∧
        x.ofLp ⬝ᵥ (Matrix.lorentzSignDiag n *ᵥ
          (EuclideanSpace.single ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ 1).ofLp) < 0} := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have hnorm_lt_eq :
      {x : EuclideanSpace ℝ (Fin n) | ‖lorentzSliceProj n x‖ < x lastIdx} =
        {x : EuclideanSpace ℝ (Fin n) |
          x.ofLp ⬝ᵥ (Matrix.lorentzSignDiag n *ᵥ x.ofLp) < 0 ∧
            x.ofLp ⬝ᵥ (Matrix.lorentzSignDiag n *ᵥ
              (EuclideanSpace.single lastIdx 1).ofLp) < 0} := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← norm_sq_lorentzSliceProj_sub_last_sq,
      lorentzSignDiag_dotProduct_last n x, neg_lt_zero]
    refine ⟨fun hlt ↦ ⟨by nlinarith [norm_nonneg (lorentzSliceProj n x)],
      (norm_nonneg _).trans_lt hlt⟩, fun ⟨hsq, hpos⟩ ↦ ?_⟩
    have habs := sq_lt_sq.mp (by linarith : ‖lorentzSliceProj n x‖ ^ 2 < (x lastIdx) ^ 2)
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hpos] at habs
  rw [← hnorm_lt_eq]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    let y : EuclideanSpace ℝ (Fin n) := x - (r / 2) • EuclideanSpace.single lastIdx (1 : ℝ)
    have hy_mem : y ∈ standardLorentzCone n := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        EuclideanSpace.orthonormal_single.1 lastIdx, mul_one, Real.norm_of_nonneg (by positivity)]
      linarith
    rw [mem_standardLorentzCone_iff_norm_le] at hy_mem
    have hproj_y : lorentzSliceProj n y = lorentzSliceProj n x := by
      ext i; rw [lorentzSliceProj_apply_eq, lorentzSliceProj_apply_eq]
      by_cases hi : i = lastIdx <;> simp [y, lastIdx, hi]
    rw [hproj_y] at hy_mem
    have hlast_y : y ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ =
        x lastIdx - r / 2 := by simp [y, lastIdx]
    rw [hlast_y] at hy_mem
    change ‖lorentzSliceProj n x‖ < x lastIdx
    linarith
  · exact interior_maximal (fun _ hx ↦ mem_standardLorentzCone_iff_norm_le.mpr (LT.lt.le hx))
      (isOpen_lt (lorentzSliceProj n).continuous.norm (EuclideanSpace.proj lastIdx).continuous)
private lemma frontier_standardLorentzCone_eq (n : ℕ) [NeZero n] :
    frontier (standardLorentzCone n) = {x : EuclideanSpace ℝ (Fin n) |
      x.ofLp ⬝ᵥ (Matrix.lorentzSignDiag n *ᵥ x.ofLp) = 0 ∧
        x.ofLp ⬝ᵥ (Matrix.lorentzSignDiag n *ᵥ
          (EuclideanSpace.single ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ 1).ofLp) ≤ 0} := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  rw [standardLorentzCone_def, (isClosed_lorentzConeSet _ _).frontier_eq,
    ← standardLorentzCone_def, interior_standardLorentzCone_eq]
  ext x
  rw [Set.mem_sdiff, standardLorentzCone_def, mem_lorentzConeSet_iff, Set.mem_ofPred_eq,
    Set.mem_ofPred_eq, ← norm_sq_lorentzSliceProj_sub_last_sq,
    lorentzSignDiag_dotProduct_last n x]
  refine ⟨fun ⟨⟨hsq_le, hlast_le⟩, hnot⟩ ↦ ⟨?_, hlast_le⟩,
    fun ⟨hsq_eq, hlast_le⟩ ↦ ⟨⟨hsq_eq.le, hlast_le⟩, fun ⟨hlt, _⟩ ↦ hlt.ne hsq_eq⟩⟩
  by_contra hne
  have hsq_lt : ‖lorentzSliceProj n x‖ ^ 2 - (x lastIdx) ^ 2 < 0 := lt_of_le_of_ne hsq_le hne
  have hlast_ne : x lastIdx ≠ 0 := fun h0 ↦ by
    rw [h0] at hsq_lt; nlinarith [sq_nonneg ‖lorentzSliceProj n x‖]
  exact hnot ⟨hsq_lt, lt_of_le_of_ne hlast_le (neg_ne_zero.mpr hlast_ne)⟩

/-! #### Spectral Factorization (Eq. (10)) and Equivalence to `standardLorentzCone` -/

section SpectralLorentz

variable {Q : Matrix (Fin n) (Fin n) ℝ} {u : EuclideanSpace ℝ (Fin n)}

/-- Any space admitting a Lorentz matrix has dimension `1 ≤ n`. -/
theorem IsLorentzMatrix.pos_dim (hQ : IsLorentzMatrix Q u) : 1 ≤ n := by
  have hsum := hQ.2.2.1.add_eq; omega
/-- `NeZero n` extracted from `IsLorentzMatrix Q u`. -/
theorem IsLorentzMatrix.neZero (hQ : IsLorentzMatrix Q u) : NeZero n :=
  ⟨Nat.ne_of_gt hQ.pos_dim⟩
private lemma exists_unique_neg_eigenvalue_index (hQ : IsLorentzMatrix Q u) :
    let hH := Matrix.isHermitian_iff_isSymm.mpr hQ.1
    ∃ i₀ : Fin n, hH.eigenvalues i₀ < 0 ∧ ∀ i : Fin n, i ≠ i₀ → 0 < hH.eigenvalues i := by
  intro hH; obtain ⟨hQ_symm, -, hb, hc⟩ := hQ.2.2.1
  obtain rfl : hQ_symm = hQ.1 := Subsingleton.elim _ _
  obtain ⟨⟨i₀, hi₀⟩, huniq⟩ := Fintype.card_eq_one_iff.mp hc
  refine ⟨i₀, hi₀, fun i hne ↦ ?_⟩
  have hnot_neg : ¬ hH.eigenvalues i < 0 := fun hlt ↦ hne (Subtype.ext_iff.mp (huniq ⟨i, hlt⟩))
  have hne_zero : hH.eigenvalues i ≠ 0 := fun h0 ↦ (Fintype.card_eq_zero_iff.mp hb).false ⟨i, h0⟩
  rcases lt_trichotomy (hH.eigenvalues i) 0 with hlt | heq | hgt
  · exact False.elim (hnot_neg hlt)
  · exact False.elim (hne_zero heq)
  · exact hgt
private def negEigIdx (hQ : IsLorentzMatrix Q u) : Fin n :=
  (exists_unique_neg_eigenvalue_index hQ).choose
private lemma pos_of_ne_negEigIdx (hQ : IsLorentzMatrix Q u) {i : Fin n} (hi : i ≠ negEigIdx hQ) :
    0 < (Matrix.isHermitian_iff_isSymm.mpr hQ.1).eigenvalues i :=
  (exists_unique_neg_eigenvalue_index hQ).choose_spec.2 i hi
private lemma euclidean_inner_eq_dotProduct (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma inner_eigenvectorBasis_eq_zero_of_ne_negEigIdx (hQ : IsLorentzMatrix Q u)
    {i : Fin n} (hi : i ≠ negEigIdx hQ) :
    ⟪(Matrix.isHermitian_iff_isSymm.mpr hQ.1).eigenvectorBasis i, u⟫_ℝ = 0 := by
  obtain ⟨lam_u, hlam_u, hQu⟩ := hQ.2.2.2.2
  let hH := Matrix.isHermitian_iff_isSymm.mpr hQ.1
  have hQ_u : Q.toEuclideanLin u = lam_u • u := WithLp.ofLp_injective 2 hQu
  have hQ_bi :
      Q.toEuclideanLin (hH.eigenvectorBasis i) = hH.eigenvalues i • hH.eigenvectorBasis i :=
    WithLp.ofLp_injective 2 (hH.mulVec_eigenvectorBasis i)
  have hsym : ⟪hH.eigenvectorBasis i, Q.toEuclideanLin u⟫_ℝ =
      ⟪Q.toEuclideanLin (hH.eigenvectorBasis i), u⟫_ℝ := by
    rw [Matrix.inner_toEuclideanLin_eq_dotProduct, real_inner_comm,
      Matrix.inner_toEuclideanLin_eq_dotProduct, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hQ.1.eq, dotProduct_comm]
  rw [hQ_u, hQ_bi, real_inner_smul_right, real_inner_smul_left] at hsym
  have hne : hH.eigenvalues i - lam_u ≠ 0 := by linarith [pos_of_ne_negEigIdx hQ hi]
  exact (mul_eq_zero.mp (by linarith : (hH.eigenvalues i - lam_u) * ⟪_, u⟫_ℝ = 0)).resolve_left hne
private def lorentzBasisVec (hQ : IsLorentzMatrix Q u) (j : Fin n) : EuclideanSpace ℝ (Fin n) :=
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hQ.pos_dim Nat.one_pos⟩
  if j = lastIdx then u
  else (Matrix.isHermitian_iff_isSymm.mpr hQ.1).eigenvectorBasis
    (Equiv.swap (negEigIdx hQ) lastIdx j)
private lemma lorentzBasisVec_last (hQ : IsLorentzMatrix Q u) :
    lorentzBasisVec hQ ⟨n - 1, Nat.sub_lt hQ.pos_dim Nat.one_pos⟩ = u := by
  simp [lorentzBasisVec]
private lemma lorentzBasisVec_ne (hQ : IsLorentzMatrix Q u) {j : Fin n}
    (hj : j ≠ ⟨n - 1, Nat.sub_lt hQ.pos_dim Nat.one_pos⟩) :
    lorentzBasisVec hQ j = (Matrix.isHermitian_iff_isSymm.mpr hQ.1).eigenvectorBasis
      (Equiv.swap (negEigIdx hQ) ⟨n - 1, Nat.sub_lt hQ.pos_dim Nat.one_pos⟩ j) := by
  simp [lorentzBasisVec, hj]
private lemma orthonormal_lorentzBasisVec (hQ : IsLorentzMatrix Q u) :
    Orthonormal ℝ (lorentzBasisVec hQ) := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hQ.pos_dim Nat.one_pos⟩
  let σ : Fin n ≃ Fin n := Equiv.swap (negEigIdx hQ) lastIdx
  let hH := Matrix.isHermitian_iff_isSymm.mpr hQ.1
  refine ⟨fun j ↦ ?_, fun {j k} hjk ↦ ?_⟩
  · by_cases hj : j = lastIdx
    · rw [hj, lorentzBasisVec_last]; exact hQ.2.2.2.1
    · rw [lorentzBasisVec_ne hQ hj]; exact hH.eigenvectorBasis.orthonormal.1 (σ j)
  · dsimp [Function.onFun]
    have hsw := Equiv.swap_apply_right (negEigIdx hQ) lastIdx
    by_cases hj : j = lastIdx <;> by_cases hk : k = lastIdx
    · exact False.elim (hjk (hj.trans hk.symm))
    · rw [hj, lorentzBasisVec_last, lorentzBasisVec_ne hQ hk, real_inner_comm]
      exact inner_eigenvectorBasis_eq_zero_of_ne_negEigIdx hQ fun hσ ↦
        hk (σ.injective (hσ.trans hsw.symm))
    · rw [lorentzBasisVec_ne hQ hj, hk, lorentzBasisVec_last]
      exact inner_eigenvectorBasis_eq_zero_of_ne_negEigIdx hQ fun hσ ↦
        hj (σ.injective (hσ.trans hsw.symm))
    · rw [lorentzBasisVec_ne hQ hj, lorentzBasisVec_ne hQ hk]
      exact hH.eigenvectorBasis.orthonormal.2 (σ.injective.ne hjk)
/-- Canonical orthogonal eigenvector matrix `U` of a Lorentz pair `(Q, u)`, whose columns form an
orthonormal eigenbasis of `Q` with last column equal to `u`. -/
def IsLorentzMatrix.orthMatrix (hQ : IsLorentzMatrix Q u) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ lorentzBasisVec hQ j i
/-- Ordered eigenvalue vector $\lambda = (\lambda_1, \dots, \lambda_n)$ associated with the columns
of `hQ.orthMatrix`, with $\lambda_1, \dots, \lambda_{n-1} > 0$ and $\lambda_n < 0$. -/
def IsLorentzMatrix.eigenvalVec (hQ : IsLorentzMatrix Q u) : Fin n → ℝ :=
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hQ.pos_dim Nat.one_pos⟩
  fun j ↦
    if j = lastIdx then hQ.2.2.2.2.choose
    else (Matrix.isHermitian_iff_isSymm.mpr hQ.1).eigenvalues (Equiv.swap (negEigIdx hQ) lastIdx j)
/-- Positive spectral scale vector $d_i = \sqrt{|\lambda_i|}$ of a Lorentz pair `(Q, u)` appearing
in $\Lambda^{1/2} = \mathrm{diag}(d_1, \dots, d_n)$. -/
def IsLorentzMatrix.scaleVec (hQ : IsLorentzMatrix Q u) : Fin n → ℝ :=
  fun j ↦ Real.sqrt |hQ.eigenvalVec j|
/-- `hQ.orthMatrixᵀ * hQ.orthMatrix = 1`. -/
@[simp] theorem IsLorentzMatrix.transpose_orthMatrix_mul_self (hQ : IsLorentzMatrix Q u) :
    hQ.orthMatrixᵀ * hQ.orthMatrix = 1 := by
  have horth := orthonormal_lorentzBasisVec hQ
  ext j k; rw [Matrix.mul_apply, Matrix.one_apply]
  have hinner : ∑ i : Fin n, hQ.orthMatrixᵀ j i * hQ.orthMatrix i k =
      ⟪lorentzBasisVec hQ j, lorentzBasisVec hQ k⟫_ℝ := by
    rw [euclidean_inner_eq_dotProduct, dotProduct]
    rfl
  rw [hinner]
  by_cases hjk : j = k
  · subst hjk; simp [horth.1 j]
  · simp [hjk, horth.2 hjk]
/-- `hQ.orthMatrix * hQ.orthMatrixᵀ = 1`. -/
@[simp] theorem IsLorentzMatrix.orthMatrix_mul_transpose_self (hQ : IsLorentzMatrix Q u) :
    hQ.orthMatrix * hQ.orthMatrixᵀ = 1 :=
  mul_eq_one_comm.mp hQ.transpose_orthMatrix_mul_self
@[simp] lemma IsLorentzMatrix.orthMatrix_apply_last (hQ : IsLorentzMatrix Q u) (i : Fin n) :
    hQ.orthMatrix i ⟨n - 1, Nat.sub_lt hQ.pos_dim Nat.one_pos⟩ = u i := by
  change lorentzBasisVec hQ ⟨n - 1, Nat.sub_lt hQ.pos_dim Nat.one_pos⟩ i = u i
  rw [lorentzBasisVec_last]
/-- The last column of `hQ.orthMatrix` is `u.ofLp`. -/
theorem IsLorentzMatrix.orthMatrix_col_last (hQ : IsLorentzMatrix Q u) :
    (fun i : Fin n ↦ hQ.orthMatrix i ⟨n - 1, Nat.sub_lt hQ.pos_dim Nat.one_pos⟩) = u.ofLp := by
  ext i; exact hQ.orthMatrix_apply_last i
/-- Each column `j` of `hQ.orthMatrix` is an eigenvector of `Q` with eigenvalue
`hQ.eigenvalVec j`. -/
theorem IsLorentzMatrix.mulVec_orthMatrix_col (hQ : IsLorentzMatrix Q u) (j : Fin n) :
    Q *ᵥ (fun i ↦ hQ.orthMatrix i j) = hQ.eigenvalVec j • (fun i ↦ hQ.orthMatrix i j) := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hQ.pos_dim Nat.one_pos⟩
  by_cases hj : j = lastIdx
  · rw [hj, hQ.orthMatrix_col_last]
    have hev : hQ.eigenvalVec lastIdx = hQ.2.2.2.2.choose := by
      simp [IsLorentzMatrix.eigenvalVec, lastIdx]
    rw [hev]; exact hQ.2.2.2.2.choose_spec.2
  · have hcol : (fun i ↦ hQ.orthMatrix i j) =
        ⇑((Matrix.isHermitian_iff_isSymm.mpr hQ.1).eigenvectorBasis
          (Equiv.swap (negEigIdx hQ) lastIdx j)) := by
      ext i
      change lorentzBasisVec hQ j i = _
      rw [lorentzBasisVec_ne hQ hj]
    have heig : hQ.eigenvalVec j =
        (Matrix.isHermitian_iff_isSymm.mpr hQ.1).eigenvalues
          (Equiv.swap (negEigIdx hQ) lastIdx j) := by
      simp [IsLorentzMatrix.eigenvalVec, lastIdx, show j ≠ ⟨n - 1, _⟩ from hj]
    rw [hcol, heig]
    exact (Matrix.isHermitian_iff_isSymm.mpr hQ.1).mulVec_eigenvectorBasis _
/-- The first `n - 1` entries of `hQ.eigenvalVec` are strictly positive, and the last entry is
strictly negative. -/
theorem IsLorentzMatrix.eigenvalVec_sign (hQ : IsLorentzMatrix Q u) (j : Fin n) :
    if j.val + 1 = n then hQ.eigenvalVec j < 0 else 0 < hQ.eigenvalVec j := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hQ.pos_dim Nat.one_pos⟩
  by_cases hj : j = lastIdx
  · subst hj
    have hlast : lastIdx.val + 1 = n := Nat.sub_add_cancel hQ.pos_dim
    simpa [hlast, IsLorentzMatrix.eigenvalVec, lastIdx] using hQ.2.2.2.2.choose_spec.1
  · have hval : j.val + 1 ≠ n := fun h ↦ hj (Fin.ext (by dsimp [lastIdx]; omega))
    simp only [hval, ↓reduceIte, IsLorentzMatrix.eigenvalVec, show j ≠ ⟨n - 1, _⟩ from hj]
    refine pos_of_ne_negEigIdx hQ fun hσ ↦ hj ?_
    have hswap := Equiv.swap_apply_right (negEigIdx hQ) lastIdx
    exact (Equiv.swap (negEigIdx hQ) lastIdx).injective (hσ.trans hswap.symm)
/-- Every entry of `hQ.scaleVec` equals $\sqrt{|\lambda_j|}$. -/
theorem IsLorentzMatrix.scaleVec_eq_sqrt_abs (hQ : IsLorentzMatrix Q u) (j : Fin n) :
    hQ.scaleVec j = Real.sqrt |hQ.eigenvalVec j| := by rfl
/-- Every entry of `hQ.scaleVec` is strictly positive. -/
theorem IsLorentzMatrix.scaleVec_pos (hQ : IsLorentzMatrix Q u) (j : Fin n) :
    0 < hQ.scaleVec j := by
  rw [hQ.scaleVec_eq_sqrt_abs, Real.sqrt_pos, abs_pos]
  have hsign := hQ.eigenvalVec_sign j
  split_ifs at hsign
  · exact hsign.ne
  · exact hsign.ne'
private lemma diagonal_scaleVec_mul_lorentzSignDiag_mul_diagonal_scaleVec
    (hQ : IsLorentzMatrix Q u) :
    Matrix.diagonal hQ.scaleVec * Matrix.lorentzSignDiag n * Matrix.diagonal hQ.scaleVec =
      Matrix.diagonal hQ.eigenvalVec := by
  rw [Matrix.lorentzSignDiag_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext j
  have hsign := hQ.eigenvalVec_sign j
  rw [hQ.scaleVec_eq_sqrt_abs]
  split_ifs with hlast <;> simp only [hlast, ↓reduceIte] at hsign
  · have hsq : Real.sqrt |hQ.eigenvalVec j| * (-1) * Real.sqrt |hQ.eigenvalVec j| =
        -(Real.sqrt |hQ.eigenvalVec j|) ^ 2 := by ring
    rw [hsq, Real.sq_sqrt (abs_nonneg _), abs_of_neg hsign, neg_neg]
  · have hsq : Real.sqrt |hQ.eigenvalVec j| * 1 * Real.sqrt |hQ.eigenvalVec j| =
        (Real.sqrt |hQ.eigenvalVec j|) ^ 2 := by ring
    rw [hsq, Real.sq_sqrt (abs_nonneg _), abs_of_pos hsign]
/-- Spectral Lorentz factorization $Q = U \Lambda^{1/2} \tilde{I} \Lambda^{1/2} U^\top$. -/
theorem IsLorentzMatrix.spectral_factorization (hQ : IsLorentzMatrix Q u) :
    Q = hQ.orthMatrix * Matrix.diagonal hQ.scaleVec * Matrix.lorentzSignDiag n *
      Matrix.diagonal hQ.scaleVec * hQ.orthMatrixᵀ := by
  have hQU : Q * hQ.orthMatrix = hQ.orthMatrix * Matrix.diagonal hQ.eigenvalVec := by
    ext i j
    have hcol := congrFun (hQ.mulVec_orthMatrix_col j) i
    rw [Matrix.mul_diagonal]
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hcol
  calc Q
      = Q * (hQ.orthMatrix * hQ.orthMatrixᵀ) := by rw [hQ.orthMatrix_mul_transpose_self, mul_one]
    _ = (Q * hQ.orthMatrix) * hQ.orthMatrixᵀ := (Matrix.mul_assoc _ _ _).symm
    _ = hQ.orthMatrix * Matrix.diagonal hQ.eigenvalVec * hQ.orthMatrixᵀ := by rw [hQU]
    _ = hQ.orthMatrix *
          (Matrix.diagonal hQ.scaleVec * Matrix.lorentzSignDiag n *
            Matrix.diagonal hQ.scaleVec) * hQ.orthMatrixᵀ := by
        rw [diagonal_scaleVec_mul_lorentzSignDiag_mul_diagonal_scaleVec hQ]
    _ = hQ.orthMatrix * Matrix.diagonal hQ.scaleVec * Matrix.lorentzSignDiag n *
          Matrix.diagonal hQ.scaleVec * hQ.orthMatrixᵀ := by simp only [Matrix.mul_assoc]
/-- Existential form of the spectral Lorentz factorization: there exist an orthogonal matrix `U`
with last column `u`, eigenvalue vector `lam`, and positive scale vector `d = √|lam|` such that
`Q = U * diagonal d * lorentzSignDiag n * diagonal d * Uᵀ`. -/
theorem IsLorentzMatrix.exists_spectral_factorization (hQ : IsLorentzMatrix Q u) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (lam d : Fin n → ℝ),
      U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧
        (fun i : Fin n ↦ U i ⟨n - 1, Nat.sub_lt hQ.pos_dim Nat.one_pos⟩) = u.ofLp ∧
        (∀ j, Q *ᵥ (fun i ↦ U i j) = lam j • (fun i ↦ U i j)) ∧
        (∀ j, d j = Real.sqrt |lam j|) ∧ (∀ j, 0 < d j) ∧
        Q = U * Matrix.diagonal d * Matrix.lorentzSignDiag n * Matrix.diagonal d * Uᵀ :=
  ⟨hQ.orthMatrix, hQ.eigenvalVec, hQ.scaleVec, hQ.orthMatrix_mul_transpose_self,
    hQ.transpose_orthMatrix_mul_self, hQ.orthMatrix_col_last, hQ.mulVec_orthMatrix_col,
    hQ.scaleVec_eq_sqrt_abs, hQ.scaleVec_pos, hQ.spectral_factorization⟩
private def euclideanLinearEquivOfMulEqOne {M N : Matrix (Fin n) (Fin n) ℝ}
    (hMN : M * N = 1) (hNM : N * M = 1) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.ofLinearMap M.toEuclideanLin N.toEuclideanLin
    (LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, ← Matrix.mul_toEuclideanLin_apply, hMN,
        Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply])
    (LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, ← Matrix.mul_toEuclideanLin_apply, hNM,
        Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply])
/-- Orthogonal linear isometry equivalence `x ↦ Uᵀ x` on `EuclideanSpace ℝ (Fin n)` induced by
`hQ.orthMatrix`. -/
def IsLorentzMatrix.orthIsometryEquiv (hQ : IsLorentzMatrix Q u) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toLinearEquiv := euclideanLinearEquivOfMulEqOne
    hQ.transpose_orthMatrix_mul_self hQ.orthMatrix_mul_transpose_self
  norm_map' x := by
    let y : EuclideanSpace ℝ (Fin n) := hQ.orthMatrixᵀ.toEuclideanLin x
    have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        euclidean_inner_eq_dotProduct, euclidean_inner_eq_dotProduct]
      change (hQ.orthMatrixᵀ *ᵥ x.ofLp) ⬝ᵥ (hQ.orthMatrixᵀ *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
        hQ.orthMatrix_mul_transpose_self, Matrix.one_mulVec]
    have habs := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at habs
@[simp] lemma IsLorentzMatrix.orthIsometryEquiv_ofLp (hQ : IsLorentzMatrix Q u)
    (x : EuclideanSpace ℝ (Fin n)) :
    (hQ.orthIsometryEquiv x).ofLp = hQ.orthMatrixᵀ *ᵥ x.ofLp := by rfl
private lemma scaleOrth_mul_inv (hQ : IsLorentzMatrix Q u) :
    Matrix.diagonal hQ.scaleVec * hQ.orthMatrixᵀ *
      (hQ.orthMatrix * Matrix.diagonal (fun i ↦ (hQ.scaleVec i)⁻¹)) = 1 := by
  have hd_inv : Matrix.diagonal hQ.scaleVec * Matrix.diagonal (fun i ↦ (hQ.scaleVec i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin n) (α := ℝ) with i
    exact mul_inv_cancel₀ (hQ.scaleVec_pos i).ne'
  calc Matrix.diagonal hQ.scaleVec * hQ.orthMatrixᵀ *
        (hQ.orthMatrix * Matrix.diagonal (fun i ↦ (hQ.scaleVec i)⁻¹))
      = Matrix.diagonal hQ.scaleVec * (hQ.orthMatrixᵀ * hQ.orthMatrix) *
          Matrix.diagonal (fun i ↦ (hQ.scaleVec i)⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hQ.transpose_orthMatrix_mul_self, Matrix.mul_one, hd_inv]
private lemma inv_mul_scaleOrth (hQ : IsLorentzMatrix Q u) :
    hQ.orthMatrix * Matrix.diagonal (fun i ↦ (hQ.scaleVec i)⁻¹) *
      (Matrix.diagonal hQ.scaleVec * hQ.orthMatrixᵀ) = 1 :=
  mul_eq_one_comm.mp (scaleOrth_mul_inv hQ)
/-- Continuous linear equivalence $\Phi(x) = \Lambda^{1/2} U^\top x$ mapping `lorentzConeSet Q u`
onto `standardLorentzCone n` (and reducing to `hQ.orthIsometryEquiv` when `hQ.scaleVec = 1`). -/
def IsLorentzMatrix.toStandardLorentzEquiv (hQ : IsLorentzMatrix Q u) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    (euclideanLinearEquivOfMulEqOne (scaleOrth_mul_inv hQ) (inv_mul_scaleOrth hQ))
@[simp, grind =] lemma IsLorentzMatrix.toStandardLorentzEquiv_ofLp (hQ : IsLorentzMatrix Q u)
    (x : EuclideanSpace ℝ (Fin n)) :
    (hQ.toStandardLorentzEquiv x).ofLp = (Matrix.diagonal hQ.scaleVec * hQ.orthMatrixᵀ) *ᵥ x.ofLp :=
  by rfl
/-- When all spectral scale factors equal `1`, `hQ.toStandardLorentzEquiv` coincides with the
orthogonal linear isometry `hQ.orthIsometryEquiv`. -/
theorem IsLorentzMatrix.toStandardLorentzEquiv_eq_orthIsometryEquiv_of_scaleVec_eq_one
    (hQ : IsLorentzMatrix Q u) (hd : ∀ i, hQ.scaleVec i = 1) (x : EuclideanSpace ℝ (Fin n)) :
    hQ.toStandardLorentzEquiv x = hQ.orthIsometryEquiv x := by
  have hdiag : Matrix.diagonal hQ.scaleVec = 1 := by
    convert Matrix.diagonal_one (n := Fin n) (α := ℝ) with i; exact hd i
  apply WithLp.ofLp_injective 2
  rw [hQ.toStandardLorentzEquiv_ofLp, hQ.orthIsometryEquiv_ofLp, hdiag, Matrix.one_mul]
/-- `hQ.toStandardLorentzEquiv` intertwines the bilinear form of `Q` with that of
`Matrix.lorentzSignDiag n`. -/
theorem IsLorentzMatrix.toStandardLorentzEquiv_dotProduct (hQ : IsLorentzMatrix Q u)
    (x y : EuclideanSpace ℝ (Fin n)) :
    (hQ.toStandardLorentzEquiv x).ofLp ⬝ᵥ
        (Matrix.lorentzSignDiag n *ᵥ (hQ.toStandardLorentzEquiv y).ofLp) =
      x.ofLp ⬝ᵥ (Q *ᵥ y.ofLp) := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal hQ.scaleVec * hQ.orthMatrixᵀ
  rw [hQ.toStandardLorentzEquiv_ofLp, hQ.toStandardLorentzEquiv_ofLp]
  change (M *ᵥ x.ofLp) ⬝ᵥ (Matrix.lorentzSignDiag n *ᵥ (M *ᵥ y.ofLp)) = x.ofLp ⬝ᵥ (Q *ᵥ y.ofLp)
  rw [Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
  congr 2
  dsimp [M]
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
  symm
  simpa only [Matrix.mul_assoc] using hQ.spectral_factorization
/-- `hQ.toStandardLorentzEquiv` maps `u` to a positive multiple of the last basis vector $e_n$. -/
theorem IsLorentzMatrix.toStandardLorentzEquiv_self (hQ : IsLorentzMatrix Q u) :
    hQ.toStandardLorentzEquiv u =
      hQ.scaleVec ⟨n - 1, Nat.sub_lt hQ.pos_dim Nat.one_pos⟩ •
        EuclideanSpace.single ⟨n - 1, Nat.sub_lt hQ.pos_dim Nat.one_pos⟩ (1 : ℝ) := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hQ.pos_dim Nat.one_pos⟩
  have hUTu : hQ.orthMatrixᵀ *ᵥ u.ofLp = Pi.single lastIdx 1 := by
    have hcol : u.ofLp = hQ.orthMatrix *ᵥ Pi.single lastIdx 1 := by
      rw [Matrix.mulVec_single_one]; exact hQ.orthMatrix_col_last.symm
    rw [hcol, Matrix.mulVec_mulVec, hQ.transpose_orthMatrix_mul_self, Matrix.one_mulVec]
  apply WithLp.ofLp_injective 2
  rw [hQ.toStandardLorentzEquiv_ofLp, ← Matrix.mulVec_mulVec, hUTu, Matrix.diagonal_mulVec_single,
    mul_one]
  change Pi.single lastIdx (hQ.scaleVec lastIdx) =
    (hQ.scaleVec lastIdx • EuclideanSpace.single lastIdx (1 : ℝ)).ofLp
  ext i; simp [Pi.single_apply]
private lemma pos_mul_nonpos_iff {a b : ℝ} (ha : 0 < a) : a * b ≤ 0 ↔ b ≤ 0 :=
  ⟨fun h ↦ nonpos_of_mul_nonpos_right h ha, mul_nonpos_of_nonneg_of_nonpos ha.le⟩
private lemma pos_mul_neg_iff {a b : ℝ} (ha : 0 < a) : a * b < 0 ↔ b < 0 :=
  ⟨fun h ↦ neg_of_mul_neg_right h ha.le, mul_neg_of_pos_of_neg ha⟩
/-- Membership equivalence between `lorentzConeSet Q u` and `standardLorentzCone n` under
`hQ.toStandardLorentzEquiv`. -/
theorem IsLorentzMatrix.mem_lorentzConeSet_iff_toStandard [NeZero n] (hQ : IsLorentzMatrix Q u)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ lorentzConeSet Q u ↔ hQ.toStandardLorentzEquiv x ∈ standardLorentzCone n := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hQ.pos_dim Nat.one_pos⟩
  rw [mem_lorentzConeSet_iff, standardLorentzCone_def, mem_lorentzConeSet_iff,
    ← hQ.toStandardLorentzEquiv_dotProduct x x, ← hQ.toStandardLorentzEquiv_dotProduct x u,
    hQ.toStandardLorentzEquiv_self]
  simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  exact and_congr_right fun _ ↦ pos_mul_nonpos_iff (hQ.scaleVec_pos lastIdx)
/-- The image of `lorentzConeSet Q u` under `hQ.toStandardLorentzEquiv` is `standardLorentzCone n`.
-/
theorem IsLorentzMatrix.image_lorentzConeSet [NeZero n] (hQ : IsLorentzMatrix Q u) :
    hQ.toStandardLorentzEquiv '' lorentzConeSet Q u = standardLorentzCone n := by
  ext y
  refine ⟨by rintro ⟨x, hx, rfl⟩; exact hQ.mem_lorentzConeSet_iff_toStandard.mp hx, fun hy ↦ ?_⟩
  refine ⟨hQ.toStandardLorentzEquiv.symm y, ?_, hQ.toStandardLorentzEquiv.apply_symm_apply y⟩
  rw [hQ.mem_lorentzConeSet_iff_toStandard, hQ.toStandardLorentzEquiv.apply_symm_apply]; exact hy
private lemma preimage_standardLorentzCone [NeZero n] (hQ : IsLorentzMatrix Q u) :
    hQ.toStandardLorentzEquiv ⁻¹' standardLorentzCone n = lorentzConeSet Q u := by
  ext x; exact hQ.mem_lorentzConeSet_iff_toStandard.symm
/-- Every Lorentz cone `lorentzConeSet Q u` with `IsLorentzMatrix Q u` is convex. -/
theorem IsLorentzMatrix.convex_lorentzConeSet (hQ : IsLorentzMatrix Q u) :
    Convex ℝ (lorentzConeSet Q u) := by
  let _ : NeZero n := hQ.neZero
  rw [← preimage_standardLorentzCone hQ]
  exact (convex_standardLorentzCone n).linear_preimage hQ.toStandardLorentzEquiv.toLinearMap
/-- Every Lorentz cone `lorentzConeSet Q u` with `IsLorentzMatrix Q u` is salient (pointed):
`x ∈ lorentzConeSet Q u` and `-x ∈ lorentzConeSet Q u` imply `x = 0`. -/
theorem IsLorentzMatrix.eq_zero_of_mem_of_neg_mem_lorentzConeSet (hQ : IsLorentzMatrix Q u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ lorentzConeSet Q u)
    (hnx : -x ∈ lorentzConeSet Q u) : x = 0 := by
  let _ : NeZero n := hQ.neZero
  have hx' : hQ.toStandardLorentzEquiv x ∈ standardLorentzCone n :=
    hQ.mem_lorentzConeSet_iff_toStandard.mp hx
  have hnx' : -hQ.toStandardLorentzEquiv x ∈ standardLorentzCone n := by
    rw [← map_neg]; exact hQ.mem_lorentzConeSet_iff_toStandard.mp hnx
  exact hQ.toStandardLorentzEquiv.injective (by simpa using salient_standardLorentzCone hx' hnx')
/-- Interior characterization of `lorentzConeSet Q u`:
$\mathrm{int}(\mathcal{C}_L) = \{x \in \mathbb{R}^n \mid x^\top Q x < 0,\; x^\top Q u < 0\}$. -/
theorem IsLorentzMatrix.interior_lorentzConeSet (hQ : IsLorentzMatrix Q u) :
    interior (lorentzConeSet Q u) =
      {x : EuclideanSpace ℝ (Fin n) |
        x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) < 0 ∧ x.ofLp ⬝ᵥ (Q *ᵥ u.ofLp) < 0} := by
  let _ : NeZero n := hQ.neZero
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hQ.pos_dim Nat.one_pos⟩
  have hpre : lorentzConeSet Q u =
      (hQ.toStandardLorentzEquiv.toHomeomorph : EuclideanSpace ℝ (Fin n) → _) ⁻¹'
        standardLorentzCone n := (preimage_standardLorentzCone hQ).symm
  rw [hpre, ← hQ.toStandardLorentzEquiv.toHomeomorph.preimage_interior,
    interior_standardLorentzCone_eq]
  ext x
  simp only [Set.mem_preimage, ContinuousLinearEquiv.coe_toHomeomorph, Set.mem_ofPred_eq,
    ← hQ.toStandardLorentzEquiv_dotProduct x x, ← hQ.toStandardLorentzEquiv_dotProduct x u,
    hQ.toStandardLorentzEquiv_self, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul,
    smul_eq_mul]
  exact and_congr_right fun _ ↦ (pos_mul_neg_iff (hQ.scaleVec_pos lastIdx)).symm
/-- The axis vector `u` belongs to `interior (lorentzConeSet Q u)`. -/
theorem IsLorentzMatrix.self_mem_interior_lorentzConeSet (hQ : IsLorentzMatrix Q u) :
    u ∈ interior (lorentzConeSet Q u) := by
  rw [hQ.interior_lorentzConeSet]
  obtain ⟨lam, hlam, hQu⟩ := hQ.2.2.2.2
  have hu_dot : u.ofLp ⬝ᵥ u.ofLp = 1 := by
    rw [← euclidean_inner_eq_dotProduct, real_inner_self_eq_norm_sq, hQ.2.2.2.1, one_pow]
  have hquad : u.ofLp ⬝ᵥ (Q *ᵥ u.ofLp) = lam := by
    rw [hQu, dotProduct_smul, hu_dot, smul_eq_mul, mul_one]
  exact ⟨hquad.trans_lt hlam, hquad.trans_lt hlam⟩
/-- The axis vector `u` belongs to `lorentzConeSet Q u`. -/
theorem IsLorentzMatrix.self_mem_lorentzConeSet (hQ : IsLorentzMatrix Q u) :
    u ∈ lorentzConeSet Q u :=
  interior_subset hQ.self_mem_interior_lorentzConeSet
/-- Topological boundary characterization of `lorentzConeSet Q u`:
$\partial \mathcal{C}_L = \{x \in \mathbb{R}^n \mid x^\top Q x = 0,\; x^\top Q u \le 0\}$. -/
theorem IsLorentzMatrix.frontier_lorentzConeSet (hQ : IsLorentzMatrix Q u) :
    frontier (lorentzConeSet Q u) =
      {x : EuclideanSpace ℝ (Fin n) |
        x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) = 0 ∧ x.ofLp ⬝ᵥ (Q *ᵥ u.ofLp) ≤ 0} := by
  let _ : NeZero n := hQ.neZero
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hQ.pos_dim Nat.one_pos⟩
  have hpre : lorentzConeSet Q u =
      (hQ.toStandardLorentzEquiv.toHomeomorph : EuclideanSpace ℝ (Fin n) → _) ⁻¹'
        standardLorentzCone n := (preimage_standardLorentzCone hQ).symm
  rw [hpre, ← hQ.toStandardLorentzEquiv.toHomeomorph.preimage_frontier,
    frontier_standardLorentzCone_eq]
  ext x
  simp only [Set.mem_preimage, ContinuousLinearEquiv.coe_toHomeomorph, Set.mem_ofPred_eq,
    ← hQ.toStandardLorentzEquiv_dotProduct x x, ← hQ.toStandardLorentzEquiv_dotProduct x u,
    hQ.toStandardLorentzEquiv_self, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul,
    smul_eq_mul]
  exact and_congr_right fun _ ↦ (pos_mul_nonpos_iff (hQ.scaleVec_pos lastIdx)).symm
/-- For dimension `2 ≤ n`, `frontier (lorentzConeSet Q u)` contains a nonzero mantle vector. -/
theorem IsLorentzMatrix.exists_ne_zero_mem_frontier_lorentzConeSet
    (hQ : IsLorentzMatrix Q u) (hn : 2 ≤ n) :
    ∃ x ∈ frontier (lorentzConeSet Q u), x ≠ 0 := by
  let _ : NeZero n := hQ.neZero
  let idx0 : Fin n := ⟨0, by omega⟩
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hQ.pos_dim Nat.one_pos⟩
  have h0_ne : idx0 ≠ lastIdx := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [idx0, lastIdx] at hv; omega
  let y : EuclideanSpace ℝ (Fin n) :=
    EuclideanSpace.single idx0 (1 : ℝ) + EuclideanSpace.single lastIdx (1 : ℝ)
  have hy_ne : y ≠ 0 := fun h0 ↦ by
    have hv := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v lastIdx) h0
    simp [y, h0_ne.symm] at hv
  have hy_front : y ∈ frontier (standardLorentzCone n) := by
    rw [frontier_standardLorentzCone_eq]
    refine ⟨?_, ?_⟩
    · rw [← norm_sq_lorentzSliceProj_sub_last_sq]
      have hproj : lorentzSliceProj n y = EuclideanSpace.single idx0 (1 : ℝ) := by
        ext i; rw [lorentzSliceProj_apply_eq]
        by_cases hi : i = lastIdx
        · subst hi; simp [lastIdx, h0_ne.symm]
        · simp [y, lastIdx, show i ≠ ⟨n - 1, _⟩ from hi]
      have hlast_y : y lastIdx = 1 := by simp [y, h0_ne.symm]
      rw [hproj, EuclideanSpace.orthonormal_single.1 idx0]
      change (1 : ℝ) ^ 2 - (y lastIdx) ^ 2 = 0
      rw [hlast_y]; ring
    · rw [lorentzSignDiag_dotProduct_last n y]
      change -y lastIdx ≤ 0; simp [y, h0_ne.symm]
  have hpre : lorentzConeSet Q u =
      (hQ.toStandardLorentzEquiv.toHomeomorph : EuclideanSpace ℝ (Fin n) → _) ⁻¹'
        standardLorentzCone n := (preimage_standardLorentzCone hQ).symm
  refine ⟨hQ.toStandardLorentzEquiv.symm y, ?_, fun h0 ↦ hy_ne ?_⟩
  · rw [hpre, ← hQ.toStandardLorentzEquiv.toHomeomorph.preimage_frontier]
    simpa using hy_front
  · simpa [h0] using (hQ.toStandardLorentzEquiv.apply_symm_apply y).symm

end SpectralLorentz

/-! #### Non-Vacuity Witnesses for `IsLorentzMatrix` -/
/-- For every `n ≥ 1` (`[NeZero n]`), `Matrix.lorentzSignDiag n` and the last standard basis vector
satisfy `Convex.IsLorentzMatrix`. -/
theorem isLorentzMatrix_lorentzSignDiag (n : ℕ) [NeZero n] :
    IsLorentzMatrix (Matrix.lorentzSignDiag n)
      (EuclideanSpace.single ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ (1 : ℝ)) := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have hlast : lastIdx.val + 1 = n := Nat.sub_add_cancel (NeZero.pos n)
  let w : Fin n → ℝ := fun i ↦ if i.val + 1 = n then -1 else 1
  have hw_zero : Fintype.card {i : Fin n // w i = 0} = 0 := by
    rw [Fintype.card_eq_zero_iff, isEmpty_subtype]; intro i; dsimp [w]; split_ifs <;> norm_num
  have hw_neg : Fintype.card {i : Fin n // w i < 0} = 1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨⟨lastIdx, by simp [w, hlast]⟩, fun ⟨i, hi⟩ ↦ ?_⟩
    ext; dsimp [w] at hi
    by_cases h : i.val + 1 = n
    · dsimp [lastIdx]; omega
    · simp only [h, ↓reduceIte] at hi; linarith
  have hin := Matrix.hasInertia_diagonal w
  rw [hw_zero, hw_neg] at hin
  have hsum := hin.add_eq
  rw [show Fintype.card {i : Fin n // 0 < w i} = n - 1 by omega] at hin
  have hIn : Matrix.HasInertia (Matrix.lorentzSignDiag n) (n - 1) 0 1 := hin
  refine ⟨Matrix.isSymm_lorentzSignDiag n, (hIn.isUnit_det_iff_zero_eq_zero).mpr rfl, hIn,
    EuclideanSpace.orthonormal_single.1 lastIdx, -1, by norm_num, ?_⟩
  ext i; rw [Matrix.lorentzSignDiag_def, Matrix.mulVec_diagonal]
  by_cases hi : i = lastIdx
  · subst hi; simp [lastIdx, hlast]
  · simp [show i ≠ ⟨n - 1, _⟩ from hi]
private lemma hasInertia_of_congr_diagonal {m : ℕ} {Q P : Matrix (Fin m) (Fin m) ℝ}
    {w : Fin m → ℝ} {a c : ℕ} (hsymm : Q.IsSymm) (hQdet : IsUnit Q.det) (hPdet : IsUnit P.det)
    (hcong : P * Q * Pᵀ = Matrix.diagonal w)
    (hsig : (∑ i, if 0 < w i then (1 : ℤ) else if w i < 0 then -1 else 0) = (a : ℤ) - (c : ℤ))
    (hsum_ac : a + c = m) : Matrix.HasInertia Q a 0 c := by
  have hsigQ : Q.signature = (a : ℤ) - (c : ℤ) := by
    rw [Matrix.signature_eq_of_congr_diagonal hPdet hcong, hsig]
  have ⟨hdiff, hsum⟩ := Matrix.sigPos_and_sigNeg_of_signature hsymm hQdet
  rw [hsigQ, Fintype.card_fin] at *
  exact (Matrix.hasInertia_iff_sigPos_sigNeg_of_isUnit_det hsymm hQdet).mpr ⟨by omega, by omega⟩
/-- Concrete non-diagonal `2 × 2` Lorentz matrix witness `((7, 24), (24, -7))` with unit negative
eigenvector `(3/5, -4/5)` of eigenvalue `-25 < 0`. -/
theorem exists_nonDiag_isLorentzMatrix_fin2 :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (u : EuclideanSpace ℝ (Fin 2)),
      (∀ d : Fin 2 → ℝ, Q ≠ Matrix.diagonal d) ∧ IsLorentzMatrix Q u := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![7, 24], ![24, -7]]
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, -(4 / 5)]
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4 / 5, 3 / 5], ![3 / 5, -(4 / 5)]]
  have hnot_diag : ∀ d : Fin 2 → ℝ, Q ≠ Matrix.diagonal d := fun d hd ↦ by
    have h01 := congrFun (congrFun hd 0) 1; simp [Q] at h01
  have hsymm : Q.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
  have hdet_unit : IsUnit Q.det := by
    rw [Matrix.det_fin_two, isUnit_iff_ne_zero]; simp [Q]; norm_num
  have hP_det : IsUnit P.det := by rw [Matrix.det_fin_two, isUnit_iff_ne_zero]; simp [P]; norm_num
  have hcong : P * Q * Pᵀ = Matrix.diagonal ![25, -25] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hIn : Matrix.HasInertia Q 1 0 1 := hasInertia_of_congr_diagonal hsymm hdet_unit hP_det hcong
    (by rw [Fin.sum_univ_two]; norm_num) rfl
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [u]; norm_num
    simpa [Real.sqrt_sq (norm_nonneg u)] using congrArg Real.sqrt hsq
  have hQu : Q *ᵥ u.ofLp = (-25 : ℝ) • u.ofLp := by
    ext i; fin_cases i <;> simp [Q, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  exact ⟨Q, u, hnot_diag, hsymm, hdet_unit, hIn, hu_norm, ⟨-25, by norm_num, hQu⟩⟩
/-- Concrete non-diagonal `3 × 3` Lorentz matrix witness `((25, 0, 0), (0, 7, 24), (0, 24, -7))`
with inertia `(2, 0, 1)` and unit negative eigenvector `(0, 3/5, -4/5)` of eigenvalue `-25 < 0`. -/
theorem exists_nonDiag_isLorentzMatrix_fin3 :
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (u : EuclideanSpace ℝ (Fin 3)),
      (∀ d : Fin 3 → ℝ, Q ≠ Matrix.diagonal d) ∧ IsLorentzMatrix Q u := by
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![25, 0, 0], ![0, 7, 24], ![0, 24, -7]]
  let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 3 / 5, -(4 / 5)]
  let P : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1, 0, 0], ![0, 4 / 5, 3 / 5], ![0, 3 / 5, -(4 / 5)]]
  have hnot_diag : ∀ d : Fin 3 → ℝ, Q ≠ Matrix.diagonal d := fun d hd ↦ by
    have h12 := congrFun (congrFun hd 1) 2; simp [Q] at h12
  have hsymm : Q.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
  have hdet_unit : IsUnit Q.det := by
    rw [Matrix.det_fin_three, isUnit_iff_ne_zero]; simp [Q]; norm_num
  have hP_det : IsUnit P.det := by
    rw [Matrix.det_fin_three, isUnit_iff_ne_zero]; simp [P]; norm_num
  have hcong : P * Q * Pᵀ = Matrix.diagonal ![25, 25, -25] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hIn : Matrix.HasInertia Q 2 0 1 := hasInertia_of_congr_diagonal hsymm hdet_unit hP_det hcong
    (by rw [Fin.sum_univ_three]; norm_num) rfl
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [u]; norm_num
    simpa [Real.sqrt_sq (norm_nonneg u)] using congrArg Real.sqrt hsq
  have hQu : Q *ᵥ u.ofLp = (-25 : ℝ) • u.ofLp := by
    ext i; fin_cases i <;> simp [Q, u, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  exact ⟨Q, u, hnot_diag, hsymm, hdet_unit, hIn, hu_norm, ⟨-25, by norm_num, hQu⟩⟩

end LorentzCone

end

end Papers.arxiv_2207_05429.Convex
