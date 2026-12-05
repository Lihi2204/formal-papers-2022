module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: János Pach, Gábor Tardos, "Where have all
   the grasshoppers gone?", arXiv:2211.03870, https://arxiv.org/abs/2211.03870. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Regular.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Geometry.Polygon.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2211_03870.ReachabilityAndSimilarity
public import TauCeti.Geometry.Polygon.Basic

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2211_03870.CompanionPolygonMatrix

/-!
# Regular Polygons with Center, Polynomial-Move Conjecture, and Platonic Solids

This file formalizes Section 5 of János Pach and Gábor Tardos, *Where have all the grasshoppers
gone?* (`arXiv:2211.03870`), under standard Lean axioms:

* **Similarity invariance of enlargeability** (`IsSimilar.exists_reachable_isLargerSimilar_iff`):
  reaching a strictly larger similar configuration via legal jumps is invariant under `IsSimilar`.
* **Regular $N$-gon vertices together with the center** (`regularPolygonWithCenter`): for every
  regular $N$-gon ($N \ge 3$) with positive circumradius $r > 0$, the $(N + 1)$-piece configuration
  consisting of the center and the $N$ vertices reaches a strictly larger similar configuration via
  finitely many legal jumps iff $N \notin \{3, 4, 6\}$
  (`exists_reachable_isLargerSimilar_regularPolygonWithCenter`,
  `exists_reachable_isLargerSimilar_regularPolygonWithCenter_iff`).
* **Polynomial move-bound open conjecture** (`RegularPolygonPolyMovesConjecture`): open conjecture
  that there exists $p \in \mathbb{N}[X]$ such that every nondegenerate regular $N$-gon ($N > 6$)
  reaches a strictly larger similar configuration in at most $p(N)$ legal jumps.
* **Platonic solids in $\mathbb{R}^3$**: canonical vertex configurations of all five Platonic solids
  (`regularTetrahedronVertices`, `unitCubeVertices`, `regularOctahedronVertices`,
  `regularIcosahedronVertices`, `regularDodecahedronVertices`), verified to be injective,
  cospherical, and to attain their exact edge lengths as minimum nonzero pairwise distances;
  discrete-lattice impossibility theorems on $\mathbb{Z}^3$ (`cubicIntLattice`) and the even-sum
  face-centered cubic lattice (`fccIntLattice`) for the tetrahedron, cube, and octahedron; and
  similarity-invariant open conjecture `Prop` definitions for the dodecahedron and icosahedron
  (`DodecahedronReachableConjecture`, `IcosahedronReachableConjecture`,
  `PlatonicDodecahedronIcosahedronConjecture`).

## Main declarations

* `Papers.arxiv_2211_03870.IsSimilar.exists_reachable_isLargerSimilar_iff`.
* `Papers.arxiv_2211_03870.regularPolygonWithCenter`,
  `exists_reachable_isLargerSimilar_regularPolygonWithCenter`,
  `not_exists_reachable_isLargerSimilar_regularPolygonWithCenter_three`,
  `not_exists_reachable_isLargerSimilar_regularPolygonWithCenter_four`,
  `not_exists_reachable_isLargerSimilar_regularPolygonWithCenter_six`,
  `exists_reachable_isLargerSimilar_regularPolygonWithCenter_iff`.
* `Papers.arxiv_2211_03870.RegularPolygonPolyMovesConjecture`,
  `regularPolygonPolyMovesConjecture_def`, `regularPolygonPolyMovesConjecture_iff`.
* `Papers.arxiv_2211_03870.regularTetrahedronVertices`, `unitCubeVertices`,
  `regularOctahedronVertices`, `regularIcosahedronVertices`, `regularDodecahedronVertices`.
* `Papers.arxiv_2211_03870.cubicIntLattice`, `fccIntLattice`,
  `not_exists_reachable_isLargerSimilar_of_isSimilar_regularTetrahedron`,
  `not_exists_reachable_isLargerSimilar_of_isSimilar_unitCube`,
  `not_exists_reachable_isLargerSimilar_of_isSimilar_regularOctahedron`.
* `Papers.arxiv_2211_03870.DodecahedronReachableConjecture`,
  `IcosahedronReachableConjecture`, `PlatonicDodecahedronIcosahedronConjecture`,
  `regularPentagonWithCenter_and_platonic_benchmark`.

## Source correspondence

* Section 5B (, Problem 5.1 / , lines 292--296 of
  `pentagons050823arXiv.tex`): `regularPolygonWithCenter`,
  `exists_reachable_isLargerSimilar_regularPolygonWithCenter`,
  `exists_reachable_isLargerSimilar_regularPolygonWithCenter_iff`.
* Section 5B (Conjecture 5.2, lines 300--301): `RegularPolygonPolyMovesConjecture`.
* Section 5E (Problem 5.3, lines 314--319): `regularTetrahedronVertices`, `unitCubeVertices`,
  `regularOctahedronVertices`, `cubicIntLattice`, `fccIntLattice`,
  `not_exists_reachable_isLargerSimilar_of_isSimilar_regularTetrahedron`,
  `not_exists_reachable_isLargerSimilar_of_isSimilar_unitCube`,
  `not_exists_reachable_isLargerSimilar_of_isSimilar_regularOctahedron`.
* Section 5E (open conjecture on lines 320--321): `regularDodecahedronVertices`,
  `regularIcosahedronVertices`, `DodecahedronReachableConjecture`,
  `IcosahedronReachableConjecture`, `PlatonicDodecahedronIcosahedronConjecture`.

## Formalization Notes

None.
-/

public section

open scoped EuclideanGeometry EuclideanSpace Matrix Polynomial

namespace Papers.arxiv_2211_03870

/-! ### Similarity invariance of reaching a strictly larger similar configuration -/

private lemma exists_reachable_isLargerSimilar_of_isSimilar {d N : ℕ}
    {X Y : Fin N → EuclideanSpace ℝ (Fin d)} (hXY : IsSimilar X Y)
    (hX : ∃ Q, Reachable X Q ∧ IsLargerSimilar X Q) :
    ∃ Q', Reachable Y Q' ∧ IsLargerSimilar Y Q' := by
  rcases isSimilar_iff.mp hXY with ⟨π₀, r₀, S₀, u₀, hr₀, hS₀, hY⟩
  rcases hX with ⟨Q, hXQ, hlarger⟩
  rcases isLargerSimilar_iff.mp hlarger with ⟨⟨a, b, hab⟩, π₁, r₁, S₁, u₁, hr₁, hS₁, hQ⟩
  let T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    r₀ • orthogonalMulVecLinearMap S₀
  have hY_eq : (translateConfig u₀ (T ∘ X)) ∘ π₀.symm = Y := funext fun m ↦ by
    simpa [T, translateConfig_apply, Equiv.apply_symm_apply] using (hY (π₀.symm m)).symm
  let Q' : Fin N → EuclideanSpace ℝ (Fin d) := (translateConfig u₀ (T ∘ Q)) ∘ π₀.symm
  have hReach : Reachable Y Q' := by
    simpa [Q', hY_eq] using ((hXQ.comp_linearMap T).translateConfig u₀).perm π₀.symm
  have hS₀T : S₀.transpose ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simpa using (Matrix.mem_orthogonalGroup_iff' (A := S₀)).mp hS₀
  have hS₀_inv : ∀ v : EuclideanSpace ℝ (Fin d),
      orthogonalMulVec S₀.transpose (orthogonalMulVec S₀ v) = v := fun v ↦ by
    rw [← orthogonalMulVec_mul, (Matrix.mem_orthogonalGroup_iff' (A := S₀)).mp hS₀,
      orthogonalMulVec_one]
  let S' : Matrix (Fin d) (Fin d) ℝ := S₀ * S₁ * S₀.transpose
  have hS' : S' ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    (Matrix.orthogonalGroup (Fin d) ℝ).mul_mem
      ((Matrix.orthogonalGroup (Fin d) ℝ).mul_mem hS₀ hS₁) hS₀T
  have hY_ne : Y (π₀ a) ≠ Y (π₀ b) := fun heq ↦ by
    have hsub : r₀ • orthogonalMulVec S₀ (X a - X b) = 0 := by
      rw [orthogonalMulVec_sub, smul_sub, ← add_sub_add_right_eq_sub _ _ u₀, ← hY a, ← hY b,
        heq, sub_self]
    have hn : ‖r₀ • orthogonalMulVec S₀ (X a - X b)‖ = 0 := by rw [hsub, norm_zero]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀,
      norm_orthogonalMulVec_of_mem_orthogonalGroup hS₀, mul_eq_zero] at hn
    exact hab (sub_eq_zero.mp (norm_eq_zero.mp (hn.resolve_left hr₀.ne')))
  let u' : EuclideanSpace ℝ (Fin d) :=
    r₀ • orthogonalMulVec S₀ u₁ + u₀ - r₁ • orthogonalMulVec S' u₀
  refine ⟨Q', hReach, isLargerSimilar_iff.mpr ⟨⟨π₀ a, π₀ b, hY_ne⟩,
    π₀ * π₁ * π₀.symm, r₁, S', u', hr₁, hS', fun m ↦ ?_⟩⟩
  let k : Fin N := π₀.symm m
  have hX_from_Y : r₀ • X k = orthogonalMulVec S₀.transpose (Y m - u₀) := by
    have hm := hY k; rw [Equiv.apply_symm_apply] at hm
    rw [hm, add_sub_cancel_right, orthogonalMulVec_smul, hS₀_inv]
  have hQ'_eval : Q' ((π₀ * π₁ * π₀.symm) m) = r₀ • orthogonalMulVec S₀ (Q (π₁ k)) + u₀ := by
    simp [Q', T, k, Equiv.Perm.mul_apply, translateConfig_apply]
  rw [hQ'_eval, hQ k, orthogonalMulVec_add, smul_add]
  have hlin : r₀ • orthogonalMulVec S₀ (r₁ • orthogonalMulVec S₁ (X k)) =
      r₁ • orthogonalMulVec S' (Y m) - r₁ • orthogonalMulVec S' u₀ := by
    rw [orthogonalMulVec_smul S₀ r₁, smul_comm r₀ r₁, ← orthogonalMulVec_smul S₀ r₀,
      ← orthogonalMulVec_smul S₁ r₀, hX_from_Y]
    simp only [S', ← orthogonalMulVec_mul, Matrix.mul_assoc, orthogonalMulVec_sub, smul_sub]
  rw [hlin]; dsimp [u']; abel

/-- Reaching a strictly larger similar configuration via legal jumps is invariant under
`IsSimilar`. -/
theorem IsSimilar.exists_reachable_isLargerSimilar_iff {d N : ℕ}
    {X Y : Fin N → EuclideanSpace ℝ (Fin d)} (hXY : IsSimilar X Y) :
    (∃ Q, Reachable X Q ∧ IsLargerSimilar X Q) ↔
      (∃ Q, Reachable Y Q ∧ IsLargerSimilar Y Q) :=
  ⟨exists_reachable_isLargerSimilar_of_isSimilar hXY,
    exists_reachable_isLargerSimilar_of_isSimilar hXY.symm⟩

/-! ### Regular $N$-gon vertices together with the center -/

/-- The `(N + 1)`-piece planar configuration consisting of the center `c` at index `0` and the
`N` vertices of `Polygon.regular N c r θ₀` at indices `j.succ`. -/
noncomputable def regularPolygonWithCenter (N : ℕ) (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    Fin (N + 1) → EuclideanSpace ℝ (Fin 2) := Fin.cases c (Polygon.regular N c r θ₀).vertices

/-- Definitional expansion of `regularPolygonWithCenter`. -/
theorem regularPolygonWithCenter_def (N : ℕ) (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    regularPolygonWithCenter N c r θ₀ = Fin.cases c (Polygon.regular N c r θ₀).vertices := by rfl

/-- Evaluation of `regularPolygonWithCenter` at index `0` yields the center `c`. -/
@[simp, grind =] theorem regularPolygonWithCenter_zero (N : ℕ) (c : EuclideanSpace ℝ (Fin 2))
    (r θ₀ : ℝ) : regularPolygonWithCenter N c r θ₀ 0 = c := by simp [regularPolygonWithCenter]

/-- Evaluation of `regularPolygonWithCenter` at index `j.succ` yields vertex `j` of
`Polygon.regular N c r θ₀`. -/
@[simp, grind =] theorem regularPolygonWithCenter_succ (N : ℕ) (c : EuclideanSpace ℝ (Fin 2))
    (r θ₀ : ℝ) (j : Fin N) :
    regularPolygonWithCenter N c r θ₀ j.succ = Polygon.regular N c r θ₀ j := by
  simp [regularPolygonWithCenter]

/-- Every `regularPolygonWithCenter N c r θ₀` with positive circumradius `0 < r` is similar to
the canonical unit configuration `regularPolygonWithCenter N 0 1 0`. -/
theorem isSimilar_regularPolygonWithCenter (N : ℕ) (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    IsSimilar (regularPolygonWithCenter N 0 1 0) (regularPolygonWithCenter N c r θ₀) := by
  refine isSimilar_iff.mpr ⟨1, r, planarRotationMatrix θ₀, c, hr,
    planarRotationMatrix_mem_orthogonalGroup θ₀, fun k ↦ ?_⟩
  refine Fin.cases (by simp [orthogonalMulVec_zero]) (fun j ↦ ?_) k
  ext row; simp only [Equiv.Perm.one_apply, regularPolygonWithCenter_succ, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, orthogonalMulVec_apply, Fin.sum_univ_two,
    Polygon.regular_apply, PiLp.zero_apply, zero_add, one_mul]
  fin_cases row <;> simp [Real.cos_add, Real.sin_add] <;> ring

private noncomputable def unitPolygonVertexMatrix (N : ℕ) : Matrix (Fin 2) (Fin N) ℝ :=
  Matrix.of fun r k ↦ Polygon.regular N 0 1 0 k r

private lemma configOfMatrix_unitPolygonVertexMatrix (N : ℕ) :
    configOfMatrix (unitPolygonVertexMatrix N) = regularPolygonWithCenter N 0 1 0 := by
  ext k row; exact Fin.cases (by simp) (fun j ↦ by simp [unitPolygonVertexMatrix]) k

private lemma planarRotationMatrix_mul_unitPolygonVertexMatrix {m : ℕ}
    (r : Fin 2) (k : Fin (m + 1)) :
    (planarRotationMatrix (2 * Real.pi / (m + 1)) * unitPolygonVertexMatrix (m + 1)) r k =
      unitPolygonVertexMatrix (m + 1) r (finRotate (m + 1) k) := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [unitPolygonVertexMatrix, Matrix.of_apply, Polygon.regular_apply, PiLp.zero_apply,
    zero_add, one_mul, Fin.isValue, ↓reduceIte, one_ne_zero, Nat.cast_add, Nat.cast_one]
  rw [Fin.coe_finRotate_eq_ite]
  by_cases hlast : (k : ℕ) + 1 = m + 1
  · rw [ite_eq_left hlast, Nat.cast_zero, mul_zero, zero_div]
    have hN0 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hkN : (m : ℝ) + 1 = (k : ℝ) + 1 := by exact_mod_cast hlast.symm
    have hang : 2 * Real.pi * (k : ℝ) / ((m : ℝ) + 1) + 2 * Real.pi / ((m : ℝ) + 1) =
        2 * Real.pi := by rw [hkN]; field_simp [hN0]
    have hcos : Real.cos 0 =
        Real.cos (2 * Real.pi * (k : ℝ) / ((m : ℝ) + 1) + 2 * Real.pi / ((m : ℝ) + 1)) := by
      rw [hang, Real.cos_two_pi, Real.cos_zero]
    have hsin : Real.sin 0 =
        Real.sin (2 * Real.pi * (k : ℝ) / ((m : ℝ) + 1) + 2 * Real.pi / ((m : ℝ) + 1)) := by
      rw [hang, Real.sin_two_pi, Real.sin_zero]
    fin_cases r
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, planarRotationMatrix_zero_zero,
        planarRotationMatrix_zero_one]; rw [hcos, Real.cos_add]; ring
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, planarRotationMatrix_one_zero,
        planarRotationMatrix_one_one]; rw [hsin, Real.sin_add]; ring
  · rw [ite_eq_right hlast]
    have hang : 2 * Real.pi * (((k : ℕ) + 1 : ℕ) : ℝ) / ((m : ℝ) + 1) =
        2 * Real.pi * (k : ℝ) / ((m : ℝ) + 1) + 2 * Real.pi / ((m : ℝ) + 1) := by push_cast; ring
    fin_cases r
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, planarRotationMatrix_zero_zero,
        planarRotationMatrix_zero_one, hang, Real.cos_add]; ring
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, planarRotationMatrix_one_zero,
        planarRotationMatrix_one_one, hang, Real.sin_add]; ring

private lemma sum_unitPolygonVertexMatrix_eq_zero {m : ℕ} (hm : 2 ≤ m) (r : Fin 2) :
    (∑ k : Fin (m + 1), unitPolygonVertexMatrix (m + 1) r k) = 0 := by
  let θ : ℝ := 2 * Real.pi / (m + 1)
  let s₀ : ℝ := ∑ k : Fin (m + 1), unitPolygonVertexMatrix (m + 1) 0 k
  let s₁ : ℝ := ∑ k : Fin (m + 1), unitPolygonVertexMatrix (m + 1) 1 k
  have hrot : ∀ row : Fin 2,
      (∑ k : Fin (m + 1), (planarRotationMatrix θ * unitPolygonVertexMatrix (m + 1)) row k) =
        ∑ k : Fin (m + 1), unitPolygonVertexMatrix (m + 1) row k := fun row ↦
    (Finset.sum_congr rfl fun k _ ↦ planarRotationMatrix_mul_unitPolygonVertexMatrix row k).trans
      (Equiv.sum_comp (finRotate (m + 1)) fun k ↦ unitPolygonVertexMatrix (m + 1) row k)
  have heq0 : (Real.cos θ - 1) * s₀ - Real.sin θ * s₁ = 0 := by
    have h0 := hrot 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, planarRotationMatrix_zero_zero,
      planarRotationMatrix_zero_one, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum] at h0
    dsimp [s₀, s₁]; linarith
  have heq1 : Real.sin θ * s₀ + (Real.cos θ - 1) * s₁ = 0 := by
    have h1 := hrot 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, planarRotationMatrix_one_zero,
      planarRotationMatrix_one_one, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    dsimp [s₀, s₁]; linarith
  have hm3 : (3 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hm
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi
    (div_pos (by positivity) (by linarith))
    ((div_lt_iff₀ (by linarith)).mpr (by nlinarith [Real.pi_pos]))
  have hdet_pos : 0 < (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 := by positivity
  have hs₀ : s₀ = 0 := (mul_eq_zero.mp (by
    linear_combination (Real.cos θ - 1) * heq0 + Real.sin θ * heq1 :
      ((Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2) * s₀ = 0)).resolve_left hdet_pos.ne'
  have hs₁ : s₁ = 0 := (mul_eq_zero.mp (by
    linear_combination -Real.sin θ * heq0 + (Real.cos θ - 1) * heq1 :
      ((Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2) * s₁ = 0)).resolve_left hdet_pos.ne'
  fin_cases r <;> [exact hs₀; exact hs₁]

private def centerBasisMatrix (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  Matrix.of fun r c ↦ Fin.cases 1 (fun j ↦ if r = j.rev.succ then 1 else 0) c

private def centerBasisInvMatrix (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  Matrix.of fun r c ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ -1) r) (fun k ↦ if r = k.rev.succ then 1 else 0) c

private lemma centerBasisMatrix_mul_inv (m : ℕ) :
    centerBasisMatrix m * centerBasisInvMatrix m = 1 := by
  ext r c; rw [Matrix.mul_apply, Matrix.one_apply]
  refine Fin.cases ?_ (fun k ↦ ?_) c
  · refine Fin.cases ?_ (fun i ↦ ?_) r
    · rw [Fin.sum_univ_succ]
      simp [centerBasisMatrix, centerBasisInvMatrix, (Fin.succ_ne_zero _).symm]
    · rw [Fin.sum_univ_succ]
      have hsum : (∑ x : Fin m,
          centerBasisMatrix m i.succ x.succ * centerBasisInvMatrix m x.succ 0) = -1 := by
        rw [Finset.sum_eq_single i.rev]
        · simp [centerBasisMatrix, centerBasisInvMatrix]
        · intro x _ hx
          simp [centerBasisMatrix, show i ≠ x.rev from fun h ↦ hx (by rw [h, Fin.rev_rev])]
        · exact fun hi ↦ absurd (Finset.mem_univ _) hi
      rw [hsum]; simp [centerBasisMatrix, centerBasisInvMatrix]
  · rw [Fin.sum_univ_succ]
    have h0 : centerBasisMatrix m r 0 * centerBasisInvMatrix m 0 k.succ = 0 := by
      simp [centerBasisMatrix, centerBasisInvMatrix, (Fin.succ_ne_zero _).symm]
    rw [h0, zero_add]
    refine Fin.cases (by simp [centerBasisMatrix, (Fin.succ_ne_zero _).symm]) (fun i ↦ ?_) r
    rw [Finset.sum_eq_single i.rev]
    · simp [centerBasisMatrix, centerBasisInvMatrix, Fin.succ_inj, Fin.rev_eq_iff]
    · intro x _ hx
      simp [centerBasisMatrix, show i ≠ x.rev from fun h ↦ hx (by rw [h, Fin.rev_rev])]
    · exact fun hi ↦ absurd (Finset.mem_univ _) hi

private lemma abs_det_centerBasisMatrix (m : ℕ) :
    |(centerBasisMatrix m).det| = 1 ∧ |(centerBasisInvMatrix m).det| = 1 := by
  have h1 : |(centerBasisMatrix m).det| * |(centerBasisInvMatrix m).det| = 1 := by
    rw [← abs_mul, ← Matrix.det_mul, centerBasisMatrix_mul_inv, Matrix.det_one, abs_one]
  have hone : ∀ z : ℤ, |z| ≠ 0 → 1 ≤ |z| := fun z hz ↦ by have := abs_nonneg z; omega
  have ha : 1 ≤ |(centerBasisMatrix m).det| :=
    hone _ fun hz ↦ by rw [hz, zero_mul] at h1; norm_num at h1
  have hb : 1 ≤ |(centerBasisInvMatrix m).det| :=
    hone _ fun hz ↦ by rw [hz, mul_zero] at h1; norm_num at h1
  exact ⟨by nlinarith, by nlinarith⟩

private def extendBlockOne {m : ℕ} (D : Matrix (Fin m) (Fin m) ℤ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  Matrix.of fun r c ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) c) (fun i ↦ Fin.cases 0 (fun j ↦ D i j) c) r

private lemma det_extendBlockOne {m : ℕ} (D : Matrix (Fin m) (Fin m) ℤ) :
    (extendBlockOne D).det = D.det := by
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
  · have hsub : (extendBlockOne D).submatrix Fin.succ ((0 : Fin (m + 1)).succAbove) = D := by
      ext i j; simp [extendBlockOne]
    rw [hsub]; simp [extendBlockOne]
  · intro c _ hc0; rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨j, rfl⟩
    · exact absurd rfl hc0
    · simp [extendBlockOne]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private noncomputable def reversedTailVertexMatrix (m : ℕ) : Matrix (Fin 2) (Fin m) ℝ :=
  Matrix.of fun r j ↦ unitPolygonVertexMatrix (m + 1) r j.rev.succ

private lemma unitPolygonVertexMatrix_mul_centerBasisMatrix {m : ℕ} (hm : 2 ≤ m) :
    unitPolygonVertexMatrix (m + 1) * (centerBasisMatrix m).map (Int.castRingHom ℝ) =
      Matrix.of fun r c ↦ Fin.cases 0 (fun j ↦ reversedTailVertexMatrix m r j) c := by
  ext r c; rw [Matrix.mul_apply]
  refine Fin.cases (by simpa [centerBasisMatrix] using sum_unitPolygonVertexMatrix_eq_zero hm r)
    (fun j ↦ ?_) c
  rw [Finset.sum_eq_single j.rev.succ]
  · simp [centerBasisMatrix, reversedTailVertexMatrix]
  · intro k _ hk; simp [centerBasisMatrix, hk]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma reversedTailVertexMatrix_mul_companionTranspose {m : ℕ} (hm : 2 ≤ m) :
    reversedTailVertexMatrix m * ((polygonCompanion m).transpose).map (Int.castRingHom ℝ) =
      planarRotationMatrix (2 * Real.pi / (m + 1)) * reversedTailVertexMatrix m := by
  ext r j
  have hlhs_rot :
      (planarRotationMatrix (2 * Real.pi / (m + 1)) * reversedTailVertexMatrix m) r j =
        unitPolygonVertexMatrix (m + 1) r (finRotate (m + 1) j.rev.succ) := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, reversedTailVertexMatrix] using
      planarRotationMatrix_mul_unitPolygonVertexMatrix r j.rev.succ
  rw [hlhs_rot, Matrix.mul_apply]
  by_cases hj0 : (j : ℕ) = 0
  · have hrot : finRotate (m + 1) j.rev.succ = 0 := by
      ext; rw [Fin.coe_finRotate_eq_ite]
      have hj_lt := j.isLt
      have hlast : (j.rev.succ : ℕ) + 1 = m + 1 := by simp only [Fin.val_succ, Fin.val_rev]; omega
      rw [ite_eq_left hlast]; rfl
    rw [hrot]
    have hsum0 := sum_unitPolygonVertexMatrix_eq_zero hm r
    rw [Fin.sum_univ_succ] at hsum0
    have hrev_sum : (∑ l : Fin m, unitPolygonVertexMatrix (m + 1) r l.rev.succ) =
        ∑ l : Fin m, unitPolygonVertexMatrix (m + 1) r l.succ :=
      Equiv.sum_comp Fin.revPerm fun l ↦ unitPolygonVertexMatrix (m + 1) r l.succ
    have hcol : ∀ l : Fin m,
        (((polygonCompanion m).transpose).map (Int.castRingHom ℝ)) l j = -1 := fun l ↦ by
      simp [polygonCompanion_apply, hj0]
    simp_rw [hcol, reversedTailVertexMatrix, Matrix.of_apply, mul_neg_one, Finset.sum_neg_distrib,
      hrev_sum]
    linarith
  · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    let l₀ : Fin m := ⟨d, by have := j.isLt; omega⟩
    rw [Finset.sum_eq_single l₀]
    · have hrot : finRotate (m + 1) j.rev.succ = l₀.rev.succ := by
        ext; rw [Fin.coe_finRotate_eq_ite]
        have hj_lt := j.isLt
        rw [ite_eq_right (by simp only [Fin.val_succ, Fin.val_rev, hd]; omega)]
        simp only [Fin.val_succ, Fin.val_rev, hd, l₀]; omega
      rw [hrot]; simp [polygonCompanion_apply, hd, l₀, reversedTailVertexMatrix]
    · intro l _ hl
      simp [polygonCompanion_apply, hj0,
        show (j : ℕ) ≠ (l : ℕ) + 1 from fun h ↦ hl (Fin.ext (by dsimp [l₀]; omega))]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma reversedTailVertexMatrix_mul_companionTranspose_pow {m : ℕ} (hm : 2 ≤ m) (t : ℕ) :
    reversedTailVertexMatrix m *
        (((polygonCompanion m).transpose ^ t).map (Int.castRingHom ℝ)) =
      planarRotationMatrix (2 * Real.pi / (m + 1)) ^ t * reversedTailVertexMatrix m := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hmap : (((polygonCompanion m).transpose ^ (t + 1)).map (Int.castRingHom ℝ)) =
        (((polygonCompanion m).transpose ^ t).map (Int.castRingHom ℝ)) *
          ((polygonCompanion m).transpose).map (Int.castRingHom ℝ) := by
      change RingHom.mapMatrix (Int.castRingHom ℝ)
        ((polygonCompanion m).transpose ^ t * (polygonCompanion m).transpose) = _
      rw [map_mul]; rfl
    rw [hmap, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
      reversedTailVertexMatrix_mul_companionTranspose hm, ← Matrix.mul_assoc, ← pow_succ]

private lemma planarRotationMatrix_pow_mul_unitPolygonVertexMatrix_apply {m t : ℕ} :
    ∀ {k : ℕ} (hkt : k + t < m + 1) (r : Fin 2),
      (planarRotationMatrix (2 * Real.pi / (m + 1)) ^ t *
          unitPolygonVertexMatrix (m + 1)) r ⟨k, by omega⟩ =
        unitPolygonVertexMatrix (m + 1) r ⟨k + t, hkt⟩ := by
  induction t with
  | zero => intro k hkt r; simp
  | succ t ih =>
    intro k hkt r
    rw [pow_succ, Matrix.mul_assoc]
    have hstep :
        (planarRotationMatrix (2 * Real.pi / (m + 1)) ^ t *
            (planarRotationMatrix (2 * Real.pi / (m + 1)) *
              unitPolygonVertexMatrix (m + 1))) r ⟨k, by omega⟩ =
          (planarRotationMatrix (2 * Real.pi / (m + 1)) ^ t *
            unitPolygonVertexMatrix (m + 1)) r (finRotate (m + 1) ⟨k, by omega⟩) := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [planarRotationMatrix_mul_unitPolygonVertexMatrix]
    have hrot : finRotate (m + 1) ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ := by
      ext; rw [Fin.coe_finRotate_of_add_one_lt (by simp; omega)]
    rw [hstep, hrot, ih (by omega) r]; congr 2; omega

/-- Whenever `N = 5` or `6 < N` and `0 < r`, the `(N + 1)`-piece configuration
`regularPolygonWithCenter N c r θ₀` consisting of the center and vertices of a regular `N`-gon
reaches a strictly larger similar configuration in finitely many legal jumps. -/
theorem exists_reachable_isLargerSimilar_regularPolygonWithCenter {N : ℕ}
    (hN : N = 5 ∨ 6 < N) (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    ∃ Q : Fin (N + 1) → EuclideanSpace ℝ (Fin 2),
      Reachable (regularPolygonWithCenter N c r θ₀) Q ∧
        IsLargerSimilar (regularPolygonWithCenter N c r θ₀) Q := by
  rw [← (isSimilar_regularPolygonWithCenter N c hr θ₀).exists_reachable_isLargerSimilar_iff,
    ← configOfMatrix_unitPolygonVertexMatrix N]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, by omega⟩
  have hm4 : 4 ≤ m := by omega
  obtain ⟨i, hi1, him, hcop⟩ := exists_coprime_strict_between (by omega : 5 ≤ m + 1) (by omega)
  have him' : i < m := by omega
  let S : Matrix (Fin 2) (Fin 2) ℝ := planarRotationMatrix (2 * Real.pi / (m + 1))
  let D : Matrix (Fin m) (Fin m) ℤ := (polygonPartialSum m i).transpose
  have hdetD : |D.det| = 1 := by
    rw [Matrix.det_transpose]; exact abs_det_polygonPartialSum_of_coprime (by omega) hcop
  let R : Matrix (Fin 2) (Fin 2) ℝ := ∑ t ∈ Finset.range i, S ^ t
  have hR_def : R = ∑ t ∈ Finset.range i, S ^ t := rfl
  have hQD : reversedTailVertexMatrix m * D.map (Int.castRingHom ℝ) =
      R * reversedTailVertexMatrix m := by
    have hpow_tr : ∀ t : ℕ, ((polygonCompanion m) ^ t).transpose =
        (polygonCompanion m).transpose ^ t := fun t ↦ by
      induction t with
      | zero => simp
      | succ s ihs => rw [pow_succ, Matrix.transpose_mul, ihs, pow_succ']
    have hD_sum : D.map (Int.castRingHom ℝ) =
        ∑ t ∈ Finset.range i, (((polygonCompanion m).transpose ^ t).map (Int.castRingHom ℝ)) := by
      have htr : D = ∑ t ∈ Finset.range i, (polygonCompanion m).transpose ^ t := by
        rw [show D = (polygonPartialSum m i).transpose from rfl, polygonPartialSum_def]
        ext a b; simp only [Matrix.transpose_apply, Matrix.sum_apply]
        exact Finset.sum_congr rfl fun t _ ↦ congrFun (congrFun (hpow_tr t) a) b
      rw [htr]; ext a b; simp [Matrix.sum_apply]
    rw [hR_def, hD_sum, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun t _ ↦
      reversedTailVertexMatrix_mul_companionTranspose_pow (by omega) t
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := centerBasisMatrix m
  let U_inv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := centerBasisInvMatrix m
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := U * extendBlockOne D * U_inv
  have hdetA : |A.det| = 1 := by
    rcases abs_det_centerBasisMatrix m with ⟨hU, hUinv⟩
    rw [Matrix.det_mul, Matrix.det_mul, det_extendBlockOne, abs_mul, abs_mul, hU, hdetD, hUinv,
      mul_one, mul_one]
  let Z : Matrix (Fin 2) (Fin (m + 1)) ℝ :=
    Matrix.of fun r c ↦ Fin.cases 0 (fun j ↦ reversedTailVertexMatrix m r j) c
  have hPUD : (unitPolygonVertexMatrix (m + 1) * U.map (Int.castRingHom ℝ)) *
      (extendBlockOne D).map (Int.castRingHom ℝ) =
      R * (unitPolygonVertexMatrix (m + 1) * U.map (Int.castRingHom ℝ)) := by
    rw [unitPolygonVertexMatrix_mul_centerBasisMatrix (by omega)]
    change Z * (extendBlockOne D).map (Int.castRingHom ℝ) = R * Z
    ext row col; refine Fin.cases ?_ (fun j ↦ ?_) col
    · rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp [Z, extendBlockOne, Matrix.mul_apply]
    · rw [Matrix.mul_apply, Fin.sum_univ_succ]
      have h0 : Z row 0 * ((extendBlockOne D).map (Int.castRingHom ℝ)) 0 j.succ = 0 := by
        simp [Z, extendBlockOne]
      rw [h0, zero_add]
      have hlhs : (∑ x : Fin m, Z row x.succ *
            ((extendBlockOne D).map (Int.castRingHom ℝ)) x.succ j.succ) =
          (reversedTailVertexMatrix m * D.map (Int.castRingHom ℝ)) row j := by
        simp [Z, extendBlockOne, Matrix.mul_apply]
      have hrhs : (R * Z) row j.succ = (R * reversedTailVertexMatrix m) row j := by
        simp [Z, Matrix.mul_apply]
      rw [hlhs, hrhs]; exact congrFun (congrFun hQD row) j
  have hPA_R : unitPolygonVertexMatrix (m + 1) * A.map (Int.castRingHom ℝ) =
      R * unitPolygonVertexMatrix (m + 1) := by
    have hA_map : A.map (Int.castRingHom ℝ) =
        U.map (Int.castRingHom ℝ) * (extendBlockOne D).map (Int.castRingHom ℝ) *
          U_inv.map (Int.castRingHom ℝ) := by
      change RingHom.mapMatrix (Int.castRingHom ℝ) (U * extendBlockOne D * U_inv) = _
      rw [map_mul, map_mul]; rfl
    have hUU : U.map (Int.castRingHom ℝ) * U_inv.map (Int.castRingHom ℝ) = 1 := by
      change RingHom.mapMatrix (Int.castRingHom ℝ) U *
        RingHom.mapMatrix (Int.castRingHom ℝ) U_inv = 1
      rw [← map_mul, centerBasisMatrix_mul_inv, map_one]
    calc
      unitPolygonVertexMatrix (m + 1) * A.map (Int.castRingHom ℝ) =
          ((unitPolygonVertexMatrix (m + 1) * U.map (Int.castRingHom ℝ)) *
            (extendBlockOne D).map (Int.castRingHom ℝ)) * U_inv.map (Int.castRingHom ℝ) := by
        rw [hA_map]; simp [Matrix.mul_assoc]
      _ = (R * (unitPolygonVertexMatrix (m + 1) * U.map (Int.castRingHom ℝ))) *
          U_inv.map (Int.castRingHom ℝ) := by rw [hPUD]
      _ = R * unitPolygonVertexMatrix (m + 1) *
          (U.map (Int.castRingHom ℝ) * U_inv.map (Int.castRingHom ℝ)) := by
        simp [Matrix.mul_assoc]
      _ = R * unitPolygonVertexMatrix (m + 1) := by rw [hUU, Matrix.mul_one]
  obtain ⟨lam, T, hlam0, hT, haeval⟩ :=
    exists_nonneg_smul_orthogonalGroup_aeval_planarRotationMatrix (partialSumPoly i)
      (2 * Real.pi / (m + 1))
  have hR_eq : R = lam • T := by
    rw [← haeval, partialSumPoly_def, Polynomial.map_sum, map_sum, hR_def]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Polynomial.map_pow, Polynomial.map_X, map_pow, Polynomial.aeval_X]
  have hP₀_ne : unitPolygonVertexMatrix (m + 1) ≠ 0 := fun h0 ↦ by
    have hval := congrFun (congrFun h0 0) 0
    simp [unitPolygonVertexMatrix, Polygon.regular_apply] at hval
  have hlam1 : 1 < lam := by
    let C := Polygon.regular (m + 1) 0 1 0
    let u : EuclideanSpace ℝ (Fin 2) := C ⟨1, by omega⟩ - C 0
    let w : EuclideanSpace ℝ (Fin 2) := C ⟨i, by omega⟩ - C 0
    have htel : ∀ row : Fin 2,
        ((R * unitPolygonVertexMatrix (m + 1)) row ⟨1, by omega⟩ -
          (R * unitPolygonVertexMatrix (m + 1)) row 0) = w row := fun row ↦ by
      rw [hR_def, Matrix.sum_mul, Matrix.sum_apply, Matrix.sum_apply, ← Finset.sum_sub_distrib]
      let f : ℕ → ℝ := fun t ↦ C ⟨t % (m + 1), Nat.mod_lt t (Nat.succ_pos m)⟩ row
      have hf : ∀ t ∈ Finset.range i,
          (S ^ t * unitPolygonVertexMatrix (m + 1)) row ⟨1, by omega⟩ -
            (S ^ t * unitPolygonVertexMatrix (m + 1)) row 0 = f (t + 1) - f t := by
        intro t ht; rw [Finset.mem_range] at ht
        have h1 := planarRotationMatrix_pow_mul_unitPolygonVertexMatrix_apply (m := m) (t := t)
          (k := 1) (by omega) row
        have h0 := planarRotationMatrix_pow_mul_unitPolygonVertexMatrix_apply (m := m) (t := t)
          (k := 0) (by omega) row
        rw [show (⟨1 + t, by omega⟩ : Fin (m + 1)) = ⟨t + 1, by omega⟩ by ext; simp; omega] at h1
        rw [show (⟨0 + t, by omega⟩ : Fin (m + 1)) = ⟨t, by omega⟩ by ext; simp,
          show (⟨0, by omega⟩ : Fin (m + 1)) = 0 from rfl] at h0
        rw [h1, h0]; dsimp [f, C, unitPolygonVertexMatrix]
        simp only [Nat.mod_eq_of_lt (by omega : t + 1 < m + 1),
          Nat.mod_eq_of_lt (by omega : t < m + 1)]
      rw [Finset.sum_congr rfl hf, Finset.sum_range_sub f i]
      simp [f, w, C, Nat.mod_eq_of_lt (by omega : i < m + 1)]
    have hw_eq : w = lam • orthogonalMulVec T u := by
      ext row; rw [← htel row, hR_eq]
      simp only [u, C, unitPolygonVertexMatrix, Matrix.of_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul, orthogonalMulVec_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    have hw_norm : ‖w‖ = lam * ‖u‖ := by
      rw [hw_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam0,
        norm_orthogonalMulVec_of_mem_orthogonalGroup hT]
    have hpos_reg : C.IsPosRegular EuclideanGeometry.stdPlaneOrientation :=
      Polygon.isPosRegular_regular (m + 1) 0 zero_le_one 0
    have hnd_reg : C.HasNondegenerateEdges :=
      (Polygon.isStrictlyPosConvex_regular (n := m + 1) (by omega) 0 zero_lt_one
        0).isWeaklyPosConvex.hasNondegenerateEdges
    have hlt : ‖u‖ < ‖w‖ :=
      norm_side_lt_norm_diagonal_of_isPosRegular hm4 hpos_reg hnd_reg hi1 him'
    have hu_pos : 0 < ‖u‖ := by
      have hrot0 : finRotate (m + 1) 0 = (⟨1, by omega⟩ : Fin (m + 1)) := by
        ext; rw [Fin.coe_finRotate_of_add_one_lt (by simp; omega)]; simp
      exact norm_sub_pos_iff.mpr (by simpa [u, hrot0] using (hnd_reg 0).symm)
    nlinarith
  exact (exists_reachable_isLargerSimilar_iff_exists_unimodular_smul_orthogonal
    (unitPolygonVertexMatrix (m + 1))).mpr
    ⟨hP₀_ne, A, lam, T, hdetA, by rwa [abs_of_pos (zero_lt_one.trans hlam1)], hT, by
      rw [hPA_R, hR_eq, Matrix.smul_mul]⟩

/-! ### Impossibility for $N \in \{3, 4, 6\}$ with center and sharp classification -/

private lemma int_one_le_sq_of_ne_zero {z : ℤ} (hz : z ≠ 0) : (1 : ℤ) ≤ z ^ 2 := by
  have hpos : 0 < z ^ 2 := lt_of_le_of_ne (sq_nonneg z) (pow_ne_zero 2 hz).symm
  omega

private lemma euclideanSpace_fin_two_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private def planarIntLattice2D : AddSubgroup (EuclideanSpace ℝ (Fin 2)) where
  carrier := { v : EuclideanSpace ℝ (Fin 2) | ∀ r : Fin 2, ∃ z : ℤ, v r = (z : ℝ) }
  add_mem' {u v} hu hv r := by
    obtain ⟨zu, hzu⟩ := hu r; obtain ⟨zv, hzv⟩ := hv r
    exact ⟨zu + zv, by simp [PiLp.add_apply, hzu, hzv]⟩
  zero_mem' _ := ⟨0, by simp⟩
  neg_mem' {v} hv r := by obtain ⟨z, hz⟩ := hv r; exact ⟨-z, by simp [hz]⟩

private lemma one_le_norm_of_mem_planarIntLattice2D {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ planarIntLattice2D) (hne : v ≠ 0) : (1 : ℝ) ≤ ‖v‖ := by
  obtain ⟨z₀, hz₀⟩ := hv 0; obtain ⟨z₁, hz₁⟩ := hv 1
  have hnz : z₀ ≠ 0 ∨ z₁ ≠ 0 := by
    by_contra! h0; apply hne; ext r; fin_cases r <;> simp [hz₀, hz₁, h0.1, h0.2]
  have hq : (1 : ℤ) ≤ z₀ ^ 2 + z₁ ^ 2 :=
    hnz.elim (fun h ↦ by nlinarith [int_one_le_sq_of_ne_zero h, sq_nonneg z₁])
      (fun h ↦ by nlinarith [int_one_le_sq_of_ne_zero h, sq_nonneg z₀])
  have hsq : (1 : ℝ) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [euclideanSpace_fin_two_norm_sq, hz₀, hz₁, one_pow]; exact_mod_cast hq
  nlinarith [norm_nonneg v]

private def planarTriangularLattice : AddSubgroup (EuclideanSpace ℝ (Fin 2)) where
  carrier := { v : EuclideanSpace ℝ (Fin 2) |
    ∃ a b : ℤ, v 0 = (a : ℝ) - (b : ℝ) / 2 ∧ v 1 = (b : ℝ) * (Real.sqrt 3 / 2) }
  add_mem' {u v} := by
    rintro ⟨a₁, b₁, hu0, hu1⟩ ⟨a₂, b₂, hv0, hv1⟩
    exact ⟨a₁ + a₂, b₁ + b₂, by simp [PiLp.add_apply, hu0, hv0]; ring,
      by simp [PiLp.add_apply, hu1, hv1]; ring⟩
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  neg_mem' {v} := by rintro ⟨a, b, hv0, hv1⟩; exact ⟨-a, -b, by simp [hv0]; ring, by simp [hv1]⟩

private lemma one_le_norm_of_mem_planarTriangularLattice {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ planarTriangularLattice) (hne : v ≠ 0) : (1 : ℝ) ≤ ‖v‖ := by
  rcases hv with ⟨a, b, hv0, hv1⟩
  have hnz : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h0; apply hne; ext r; fin_cases r <;> simp [hv0, hv1, h0.1, h0.2]
  let q : ℤ := a ^ 2 - a * b + b ^ 2
  have h4q : 4 * q = (2 * a - b) ^ 2 + 3 * b ^ 2 := by dsimp [q]; ring
  have hq_pos : 0 < q := by
    by_contra! hq_le
    have hb0 : b = 0 := by nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
    have ha0 : a = 0 := by subst hb0; nlinarith [sq_nonneg (2 * a)]
    exact hnz.elim (fun h ↦ h ha0) (fun h ↦ h hb0)
  have hq1 : (1 : ℤ) ≤ q := by omega
  have hsq : (1 : ℝ) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [euclideanSpace_fin_two_norm_sq, hv0, hv1, one_pow]
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hnorm : ((a : ℝ) - (b : ℝ) / 2) ^ 2 + ((b : ℝ) * (Real.sqrt 3 / 2)) ^ 2 = (q : ℝ) := by
      dsimp [q]; push_cast
      calc
        ((a : ℝ) - (b : ℝ) / 2) ^ 2 + ((b : ℝ) * (Real.sqrt 3 / 2)) ^ 2 =
            ((a : ℝ) - (b : ℝ) / 2) ^ 2 + (b : ℝ) ^ 2 * (Real.sqrt 3 ^ 2) / 4 := by ring
        _ = (a : ℝ) ^ 2 - (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 := by rw [hs3]; ring
    rw [hnorm]; exact_mod_cast hq1
  nlinarith [norm_nonneg v]

private lemma regularPolygonWithCenter_four_mem_planarIntLattice2D (k : Fin 5) :
    regularPolygonWithCenter 4 0 1 0 k ∈ planarIntLattice2D := by
  refine Fin.cases planarIntLattice2D.zero_mem (fun j r ↦ ?_) k
  simp only [regularPolygonWithCenter_succ, Polygon.regular_apply, PiLp.zero_apply, zero_add,
    one_mul]
  fin_cases j <;> fin_cases r <;> dsimp
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by rw [show (2 * Real.pi * ((1 : ℕ) : ℝ) / 4 : ℝ) = Real.pi / 2 by
      push_cast; ring]; simp⟩
  · exact ⟨1, by rw [show (2 * Real.pi * ((1 : ℕ) : ℝ) / 4 : ℝ) = Real.pi / 2 by
      push_cast; ring]; simp⟩
  · exact ⟨-1, by rw [show (2 * Real.pi * 2 / 4 : ℝ) = Real.pi by ring]; simp⟩
  · exact ⟨0, by rw [show (2 * Real.pi * 2 / 4 : ℝ) = Real.pi by ring]; simp⟩
  · exact ⟨0, by rw [show (2 * Real.pi * 3 / 4 : ℝ) = Real.pi / 2 + Real.pi by ring,
      Real.cos_add_pi]; simp⟩
  · exact ⟨-1, by rw [show (2 * Real.pi * 3 / 4 : ℝ) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi]; simp⟩

private lemma cos_sin_two_pi_div_three :
    Real.cos (2 * Real.pi / 3) = -(1 / 2) ∧ Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_three, Real.sin_pi_div_three]; exact ⟨by ring, by ring⟩

private lemma cos_sin_four_pi_div_three :
    Real.cos (4 * Real.pi / 3) = -(1 / 2) ∧ Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi,
    Real.cos_pi_div_three, Real.sin_pi_div_three]; exact ⟨by ring, by ring⟩

private lemma cos_sin_five_pi_div_three :
    Real.cos (5 * Real.pi / 3) = 1 / 2 ∧ Real.sin (5 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  rw [show 5 * Real.pi / 3 = -(Real.pi / 3) + 2 * Real.pi by ring, Real.cos_add_two_pi,
    Real.sin_add_two_pi, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]
  exact ⟨by ring, by ring⟩

private lemma regularPolygonWithCenter_six_mem_planarTriangularLattice (k : Fin 7) :
    regularPolygonWithCenter 6 0 1 0 k ∈ planarTriangularLattice := by
  refine Fin.cases planarTriangularLattice.zero_mem (fun j ↦ ?_) k
  rw [regularPolygonWithCenter_succ]; fin_cases j <;> dsimp
  · exact ⟨1, 0, by simp [Polygon.regular_apply], by simp [Polygon.regular_apply]⟩
  · exact ⟨1, 1,
      by rw [Polygon.regular_apply]; dsimp; rw [show (0 + 2 * Real.pi * ((1 : ℕ) : ℝ) / 6 : ℝ) =
           Real.pi / 3 by push_cast; ring, Real.cos_pi_div_three]; norm_num,
      by rw [Polygon.regular_apply]; dsimp; rw [show (0 + 2 * Real.pi * ((1 : ℕ) : ℝ) / 6 : ℝ) =
           Real.pi / 3 by push_cast; ring, Real.sin_pi_div_three]; norm_num⟩
  · exact ⟨0, 1,
      by rw [Polygon.regular_apply]; dsimp; rw [show (0 + 2 * Real.pi * 2 / 6 : ℝ) =
           2 * Real.pi / 3 by ring, cos_sin_two_pi_div_three.1]; norm_num,
      by rw [Polygon.regular_apply]; dsimp; rw [show (0 + 2 * Real.pi * 2 / 6 : ℝ) =
           2 * Real.pi / 3 by ring, cos_sin_two_pi_div_three.2]; norm_num⟩
  · exact ⟨-1, 0,
      by rw [Polygon.regular_apply]; dsimp
         rw [show (0 + 2 * Real.pi * 3 / 6 : ℝ) = Real.pi by ring]; norm_num,
      by rw [Polygon.regular_apply]; dsimp
         rw [show (0 + 2 * Real.pi * 3 / 6 : ℝ) = Real.pi by ring]; norm_num⟩
  · exact ⟨-1, -1,
      by rw [Polygon.regular_apply]; dsimp; rw [show (0 + 2 * Real.pi * 4 / 6 : ℝ) =
           4 * Real.pi / 3 by ring, cos_sin_four_pi_div_three.1]; norm_num,
      by rw [Polygon.regular_apply]; dsimp; rw [show (0 + 2 * Real.pi * 4 / 6 : ℝ) =
           4 * Real.pi / 3 by ring, cos_sin_four_pi_div_three.2]; push_cast; ring⟩
  · exact ⟨0, -1,
      by rw [Polygon.regular_apply]; dsimp; rw [show (0 + 2 * Real.pi * 5 / 6 : ℝ) =
           5 * Real.pi / 3 by ring, cos_sin_five_pi_div_three.1]; norm_num,
      by rw [Polygon.regular_apply]; dsimp; rw [show (0 + 2 * Real.pi * 5 / 6 : ℝ) =
           5 * Real.pi / 3 by ring, cos_sin_five_pi_div_three.2]; push_cast; ring⟩

private lemma regularPolygonWithCenter_three_mem_planarTriangularLattice (k : Fin 4) :
    regularPolygonWithCenter 3 0 1 0 k ∈ planarTriangularLattice := by
  refine Fin.cases planarTriangularLattice.zero_mem (fun j ↦ ?_) k
  have heq : regularPolygonWithCenter 3 0 1 0 j.succ =
      regularPolygonWithCenter 6 0 1 0 (⟨2 * j.val, by omega⟩ : Fin 6).succ := by
    rw [regularPolygonWithCenter_succ, regularPolygonWithCenter_succ]
    ext r; fin_cases r <;> dsimp
    · simp only [Polygon.regular_apply, Fin.isValue, ↓reduceIte, PiLp.zero_apply, zero_add,
        one_mul]; congr 1; push_cast; ring
    · simp only [Polygon.regular_apply, Fin.isValue, one_ne_zero, ↓reduceIte, PiLp.zero_apply,
        zero_add, one_mul]; congr 1; push_cast; ring
  rw [heq]; exact regularPolygonWithCenter_six_mem_planarTriangularLattice _

private lemma dist_regularPolygonWithCenter_one_zero (m : ℕ) :
    regularPolygonWithCenter (m + 1) 0 1 0 1 ≠ regularPolygonWithCenter (m + 1) 0 1 0 0 ∧
      dist (regularPolygonWithCenter (m + 1) 0 1 0 1)
        (regularPolygonWithCenter (m + 1) 0 1 0 0) = 1 := by
  have hd : dist (regularPolygonWithCenter (m + 1) 0 1 0 (0 : Fin (m + 1)).succ)
      (regularPolygonWithCenter (m + 1) 0 1 0 0) = 1 := by
    rw [regularPolygonWithCenter_succ, regularPolygonWithCenter_zero]
    exact Polygon.dist_regular_center (m + 1) 0 zero_le_one 0 0
  have h1 : ((0 : Fin (m + 1)).succ : Fin (m + 2)) = 1 := rfl
  rw [h1] at hd; exact ⟨fun heq ↦ by rw [heq, dist_self] at hd; norm_num at hd, hd⟩

/-- For an equilateral triangle together with its center (`N = 3`, `0 < r`), no sequence of legal
jumps reaches a strictly larger similar configuration. -/
theorem not_exists_reachable_isLargerSimilar_regularPolygonWithCenter_three
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    ¬∃ Q : Fin 4 → EuclideanSpace ℝ (Fin 2), Reachable (regularPolygonWithCenter 3 c r θ₀) Q ∧
      IsLargerSimilar (regularPolygonWithCenter 3 c r θ₀) Q :=
  not_exists_reachable_isLargerSimilar_of_mem_addSubgroup_min_norm zero_lt_one
    (fun _ hv hne ↦ one_le_norm_of_mem_planarTriangularLattice hv hne)
    regularPolygonWithCenter_three_mem_planarTriangularLattice
    ⟨1, 0, (dist_regularPolygonWithCenter_one_zero 2).1,
      (dist_regularPolygonWithCenter_one_zero 2).2⟩ (isSimilar_regularPolygonWithCenter 3 c hr θ₀)

/-- For a square together with its center (`N = 4`, `0 < r`), no sequence of legal jumps reaches a
strictly larger similar configuration. -/
theorem not_exists_reachable_isLargerSimilar_regularPolygonWithCenter_four
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    ¬∃ Q : Fin 5 → EuclideanSpace ℝ (Fin 2), Reachable (regularPolygonWithCenter 4 c r θ₀) Q ∧
      IsLargerSimilar (regularPolygonWithCenter 4 c r θ₀) Q :=
  not_exists_reachable_isLargerSimilar_of_mem_addSubgroup_min_norm zero_lt_one
    (fun _ hv hne ↦ one_le_norm_of_mem_planarIntLattice2D hv hne)
    regularPolygonWithCenter_four_mem_planarIntLattice2D
    ⟨1, 0, (dist_regularPolygonWithCenter_one_zero 3).1,
      (dist_regularPolygonWithCenter_one_zero 3).2⟩ (isSimilar_regularPolygonWithCenter 4 c hr θ₀)

/-- For a regular hexagon together with its center (`N = 6`, `0 < r`), no sequence of legal jumps
reaches a strictly larger similar configuration. -/
theorem not_exists_reachable_isLargerSimilar_regularPolygonWithCenter_six
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    ¬∃ Q : Fin 7 → EuclideanSpace ℝ (Fin 2), Reachable (regularPolygonWithCenter 6 c r θ₀) Q ∧
      IsLargerSimilar (regularPolygonWithCenter 6 c r θ₀) Q :=
  not_exists_reachable_isLargerSimilar_of_mem_addSubgroup_min_norm zero_lt_one
    (fun _ hv hne ↦ one_le_norm_of_mem_planarTriangularLattice hv hne)
    regularPolygonWithCenter_six_mem_planarTriangularLattice
    ⟨1, 0, (dist_regularPolygonWithCenter_one_zero 5).1,
      (dist_regularPolygonWithCenter_one_zero 5).2⟩ (isSimilar_regularPolygonWithCenter 6 c hr θ₀)

/-- Complete classification for `3 ≤ N` and `0 < r`: the `(N + 1)`-piece configuration
`regularPolygonWithCenter N c r θ₀` reaches a strictly larger similar configuration via legal jumps
if and only if `N ≠ 3 ∧ N ≠ 4 ∧ N ≠ 6`. -/
theorem exists_reachable_isLargerSimilar_regularPolygonWithCenter_iff {N : ℕ} (hN : 3 ≤ N)
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    (∃ Q : Fin (N + 1) → EuclideanSpace ℝ (Fin 2), Reachable (regularPolygonWithCenter N c r θ₀) Q ∧
      IsLargerSimilar (regularPolygonWithCenter N c r θ₀) Q) ↔ N ≠ 3 ∧ N ≠ 4 ∧ N ≠ 6 := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨h3, h4, h6⟩ ↦
    exists_reachable_isLargerSimilar_regularPolygonWithCenter (by omega) c hr θ₀⟩
  · rintro rfl; exact not_exists_reachable_isLargerSimilar_regularPolygonWithCenter_three c hr θ₀ h
  · rintro rfl; exact not_exists_reachable_isLargerSimilar_regularPolygonWithCenter_four c hr θ₀ h
  · rintro rfl; exact not_exists_reachable_isLargerSimilar_regularPolygonWithCenter_six c hr θ₀ h

/-! ### Polynomial move-bound open conjecture for regular $N$-gons ($N > 6$) -/

/-- Open conjecture that there exists a polynomial $p \in \mathbb{N}[X]$ such that every
nondegenerate regular $N$-gon ($N > 6$) can be transformed into a strictly larger similar
configuration in at most $p(N)$ legal moves. -/
def RegularPolygonPolyMovesConjecture : Prop :=
  ∃ p : Polynomial ℕ, ∀ N : ℕ, 6 < N → ∀ C : Polygon (EuclideanSpace ℝ (Fin 2)) N,
    C.IsRegular EuclideanGeometry.stdPlaneOrientation → C.HasNondegenerateEdges →
    ∃ Q : Fin N → EuclideanSpace ℝ (Fin 2),
      ReachableWithin (p.eval N) C.vertices Q ∧ IsLargerSimilar C.vertices Q

/-- Definitional expansion of `RegularPolygonPolyMovesConjecture`. -/
theorem regularPolygonPolyMovesConjecture_def : RegularPolygonPolyMovesConjecture =
    (∃ p : Polynomial ℕ, ∀ N : ℕ, 6 < N → ∀ C : Polygon (EuclideanSpace ℝ (Fin 2)) N,
      C.IsRegular EuclideanGeometry.stdPlaneOrientation → C.HasNondegenerateEdges →
      ∃ Q : Fin N → EuclideanSpace ℝ (Fin 2),
        ReachableWithin (p.eval N) C.vertices Q ∧ IsLargerSimilar C.vertices Q) := by rfl

/-- Unfolding equivalence for `RegularPolygonPolyMovesConjecture`. -/
@[simp, grind =] theorem regularPolygonPolyMovesConjecture_iff : RegularPolygonPolyMovesConjecture ↔
    ∃ p : Polynomial ℕ, ∀ N : ℕ, 6 < N → ∀ C : Polygon (EuclideanSpace ℝ (Fin 2)) N,
      C.IsRegular EuclideanGeometry.stdPlaneOrientation → C.HasNondegenerateEdges →
      ∃ Q : Fin N → EuclideanSpace ℝ (Fin 2),
        ReachableWithin (p.eval N) C.vertices Q ∧ IsLargerSimilar C.vertices Q := by rfl

/-! ### Canonical vertex configurations of the five Platonic solids in $\mathbb{R}^3$ -/

private lemma euclideanSpace_fin_three_norm_sq (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

private lemma euclideanSpace_fin_three_dist_sq (u v : EuclideanSpace ℝ (Fin 3)) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 := by
  rw [dist_eq_norm, euclideanSpace_fin_three_norm_sq]; simp [PiLp.sub_apply]

private noncomputable def cyclicTriple (g : ℕ) (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun r : Fin 3 ↦
    if (r.val + g) % 3 = 0 then x else if (r.val + g) % 3 = 1 then y else z

private lemma norm_sq_cyclicTriple {g : ℕ} (hg : g < 3) (x y z : ℝ) :
    ‖cyclicTriple g x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  interval_cases g <;> rw [euclideanSpace_fin_three_norm_sq] <;> norm_num [cyclicTriple]
  · ring
  · ring

private lemma dist_sq_cyclicTriple_same {g : ℕ} (hg : g < 3) (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    dist (cyclicTriple g x₁ y₁ z₁) (cyclicTriple g x₂ y₂ z₂) ^ 2 =
      (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 + (z₁ - z₂) ^ 2 := by
  interval_cases g <;> rw [euclideanSpace_fin_three_dist_sq] <;> norm_num [cyclicTriple]
  · ring
  · ring

private lemma dist_sq_cyclicTriple_zero_of_ne {g₁ g₂ : ℕ} (hg₁ : g₁ < 3) (hg₂ : g₂ < 3)
    (hne : g₁ ≠ g₂) (a₁ b₁ a₂ b₂ : ℝ) :
    dist (cyclicTriple g₁ 0 a₁ b₁) (cyclicTriple g₂ 0 a₂ b₂) ^ 2 =
        a₂ ^ 2 + (a₁ - b₂) ^ 2 + b₁ ^ 2 ∨
      dist (cyclicTriple g₁ 0 a₁ b₁) (cyclicTriple g₂ 0 a₂ b₂) ^ 2 =
        a₁ ^ 2 + (b₁ - a₂) ^ 2 + b₂ ^ 2 := by
  interval_cases g₁ <;> interval_cases g₂ <;> try exact absurd rfl hne
  · left; rw [euclideanSpace_fin_three_dist_sq]; norm_num [cyclicTriple]
  · right; rw [euclideanSpace_fin_three_dist_sq]; norm_num [cyclicTriple]; ring
  · right; rw [euclideanSpace_fin_three_dist_sq]; norm_num [cyclicTriple]
  · left; rw [euclideanSpace_fin_three_dist_sq]; norm_num [cyclicTriple]; ring
  · left; rw [euclideanSpace_fin_three_dist_sq]; norm_num [cyclicTriple]; ring
  · right; rw [euclideanSpace_fin_three_dist_sq]; norm_num [cyclicTriple]; ring

private lemma sign_ite_sq (b : ℕ) : (if b % 2 = 0 then (1 : ℝ) else -1) ^ 2 = 1 := by
  by_cases h : b % 2 = 0 <;> simp [h]

private lemma sign_ite_diff_sq_of_ne {b₁ b₂ : ℕ} (h : b₁ % 2 ≠ b₂ % 2) :
    ((if b₁ % 2 = 0 then (1 : ℝ) else -1) - (if b₂ % 2 = 0 then (1 : ℝ) else -1)) ^ 2 = 4 := by
  have hb₁ : b₁ % 2 = 0 ∨ b₁ % 2 = 1 := by omega
  have hb₂ : b₂ % 2 = 0 ∨ b₂ % 2 = 1 := by omega
  rcases hb₁ with h1 | h1 <;> rcases hb₂ with h2 | h2 <;>
    first | exact absurd (h1.trans h2.symm) h | (simp [h1, h2]; norm_num)

private lemma bit_triple_eq {m n : ℕ} (hm : m < 8) (hn : n < 8)
    (h : ∀ r : Fin 3, (m / 2 ^ r.val) % 2 = (n / 2 ^ r.val) % 2) : m = n := by
  have h0 : m % 2 = n % 2 := by simpa using h 0
  have h1 : (m / 2) % 2 = (n / 2) % 2 := by simpa using h 1
  have h2 : (m / 4) % 2 = (n / 4) % 2 := by simpa using h 2
  omega

private lemma inv_goldenRatio_eq_sub_one : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
  have hne : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  apply mul_left_cancel₀ hne; rw [mul_inv_cancel₀ hne]
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [Real.goldenRatio]; nlinarith [hs5]

private lemma two_mul_inv_goldenRatio_eq : 2 * Real.goldenRatio⁻¹ = Real.sqrt 5 - 1 := by
  rw [inv_goldenRatio_eq_sub_one, Real.goldenRatio]; ring

private lemma dist_sq_cyclicTriple_golden_ge {m n : ℕ} (hm : m < 12) (hn : n < 12) (hmn : m ≠ n)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    (2 * a) ^ 2 ≤
      dist (cyclicTriple (m / 4) 0 ((if m % 2 = 0 then 1 else -1) * a)
          ((if (m / 2) % 2 = 0 then 1 else -1) * Real.goldenRatio))
        (cyclicTriple (n / 4) 0 ((if n % 2 = 0 then 1 else -1) * a)
          ((if (n / 2) % 2 = 0 then 1 else -1) * Real.goldenRatio)) ^ 2 := by
  have hφ1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφ_sq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  let si0 : ℝ := if m % 2 = 0 then 1 else -1
  let si1 : ℝ := if (m / 2) % 2 = 0 then 1 else -1
  let sj0 : ℝ := if n % 2 = 0 then 1 else -1
  let sj1 : ℝ := if (n / 2) % 2 = 0 then 1 else -1
  have hsi0 : si0 ^ 2 = 1 := sign_ite_sq m
  have hsi1 : si1 ^ 2 = 1 := sign_ite_sq (m / 2)
  have hsj0 : sj0 ^ 2 = 1 := sign_ite_sq n
  have hsj1 : sj1 ^ 2 = 1 := sign_ite_sq (n / 2)
  change (2 * a) ^ 2 ≤
    dist (cyclicTriple (m / 4) 0 (si0 * a) (si1 * Real.goldenRatio))
      (cyclicTriple (n / 4) 0 (sj0 * a) (sj1 * Real.goldenRatio)) ^ 2
  by_cases hg : m / 4 = n / 4
  · rw [hg, dist_sq_cyclicTriple_same (by omega)]
    have hbits : m % 2 ≠ n % 2 ∨ (m / 2) % 2 ≠ (n / 2) % 2 := by
      by_contra! hb; exact hmn (by omega)
    rcases hbits with hb0 | hb1
    · have hd0 : (si0 * a - sj0 * a) ^ 2 = 4 * a ^ 2 := by
        rw [← sub_mul, mul_pow, sign_ite_diff_sq_of_ne hb0]
      nlinarith [sq_nonneg (si1 * Real.goldenRatio - sj1 * Real.goldenRatio)]
    · have hd1 : (si1 * Real.goldenRatio - sj1 * Real.goldenRatio) ^ 2 =
          4 * Real.goldenRatio ^ 2 := by rw [← sub_mul, mul_pow, sign_ite_diff_sq_of_ne hb1]
      nlinarith [sq_nonneg (si0 * a - sj0 * a), mul_nonneg (sub_nonneg.mpr ha1) ha0.le]
  · rcases dist_sq_cyclicTriple_zero_of_ne (by omega) (by omega) hg
      (si0 * a) (si1 * Real.goldenRatio) (sj0 * a) (sj1 * Real.goldenRatio) with hd | hd
    · rw [hd]; nlinarith [sq_nonneg (si0 - sj1), mul_pos ha0 (zero_lt_one.trans hφ1),
        mul_nonneg (sub_nonneg.mpr ha1) (zero_lt_one.trans hφ1).le]
    · rw [hd]; nlinarith [sq_nonneg (si1 - sj0), mul_pos ha0 (zero_lt_one.trans hφ1),
        mul_nonneg (sub_nonneg.mpr ha1) (zero_lt_one.trans hφ1).le]

/-- Canonical `4`-vertex configuration of the regular tetrahedron in `EuclideanSpace ℝ (Fin 3)`
inscribed in `{0, 1}³`: `(0, 0, 0)`, `(1, 1, 0)`, `(1, 0, 1)`, and `(0, 1, 1)`. -/
noncomputable def regularTetrahedronVertices (k : Fin 4) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun r : Fin 3 ↦
    if k.val = 0 then 0 else if r.val + k.val = 3 then 0 else 1

/-- Definitional expansion of `regularTetrahedronVertices`. -/
theorem regularTetrahedronVertices_def (k : Fin 4) :
    regularTetrahedronVertices k = WithLp.toLp 2 fun r : Fin 3 ↦
      if k.val = 0 then 0 else if r.val + k.val = 3 then 0 else 1 := by rfl

/-- Coordinate evaluation of `regularTetrahedronVertices`. -/
@[simp, grind =] theorem regularTetrahedronVertices_apply (k : Fin 4) (r : Fin 3) :
    regularTetrahedronVertices k r =
      if k.val = 0 then 0 else if r.val + k.val = 3 then 0 else 1 := by rfl

/-- All six pairwise distances between distinct vertices of `regularTetrahedronVertices` equal
`Real.sqrt 2`. -/
theorem dist_regularTetrahedronVertices_of_ne {i j : Fin 4} (hij : i ≠ j) :
    dist (regularTetrahedronVertices i) (regularTetrahedronVertices j) = Real.sqrt 2 := by
  refine (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg 2)).mp ?_
  rw [Real.sq_sqrt (by norm_num), euclideanSpace_fin_three_dist_sq]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num

/-- `regularTetrahedronVertices` is injective. -/
theorem regularTetrahedronVertices_injective : Function.Injective regularTetrahedronVertices := by
  intro i j hij; by_contra hne
  have hd := dist_regularTetrahedronVertices_of_ne hne
  rw [hij, dist_self] at hd; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

/-- `regularTetrahedronVertices` is cospherical about `(1/2, 1/2, 1/2)` of radius `√3 / 2`. -/
theorem dist_regularTetrahedronVertices_center (k : Fin 4) :
    dist (regularTetrahedronVertices k) (WithLp.toLp 2 fun _ : Fin 3 ↦ (1 / 2 : ℝ)) =
      Real.sqrt 3 / 2 := by
  refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
  rw [euclideanSpace_fin_three_dist_sq, div_pow, Real.sq_sqrt (by norm_num)]
  fin_cases k <;> norm_num

/-- Canonical `8`-vertex configuration `{0, 1}³` of the unit cube in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def unitCubeVertices (k : Fin 8) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun r : Fin 3 ↦ (((k.val / 2 ^ r.val) % 2 : ℕ) : ℝ)

/-- Definitional expansion of `unitCubeVertices`. -/
theorem unitCubeVertices_def (k : Fin 8) :
    unitCubeVertices k = WithLp.toLp 2 fun r : Fin 3 ↦ (((k.val / 2 ^ r.val) % 2 : ℕ) : ℝ) := by rfl

/-- Coordinate evaluation of `unitCubeVertices`. -/
@[simp, grind =] theorem unitCubeVertices_apply (k : Fin 8) (r : Fin 3) :
    unitCubeVertices k r = (((k.val / 2 ^ r.val) % 2 : ℕ) : ℝ) := by rfl

/-- `unitCubeVertices` is injective on `Fin 8`. -/
theorem unitCubeVertices_injective : Function.Injective unitCubeVertices := fun i j hij ↦
  Fin.ext (bit_triple_eq i.isLt j.isLt fun r ↦ by
    simpa [unitCubeVertices_apply] using congrArg (fun v ↦ v r) hij)

/-- `unitCubeVertices` is cospherical about `(1/2, 1/2, 1/2)` of radius `√3 / 2`. -/
theorem dist_unitCubeVertices_center (k : Fin 8) :
    dist (unitCubeVertices k) (WithLp.toLp 2 fun _ : Fin 3 ↦ (1 / 2 : ℝ)) = Real.sqrt 3 / 2 := by
  let ctr : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun _ : Fin 3 ↦ (1 / 2 : ℝ)
  change dist (unitCubeVertices k) ctr = Real.sqrt 3 / 2
  refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
  have hbit : ∀ r : Fin 3, (unitCubeVertices k r - ctr r) ^ 2 = 1 / 4 := fun r ↦ by
    change ((((k.val / 2 ^ r.val) % 2 : ℕ) : ℝ) - 1 / 2) ^ 2 = 1 / 4
    have hb : (k.val / 2 ^ r.val) % 2 = 0 ∨ (k.val / 2 ^ r.val) % 2 = 1 := by omega
    rcases hb with h | h <;> simp [h] <;> norm_num
  rw [euclideanSpace_fin_three_dist_sq, div_pow, Real.sq_sqrt (by norm_num),
    hbit 0, hbit 1, hbit 2]; norm_num

/-- Minimum nonzero pairwise distance of `unitCubeVertices` is `1`, attained at `(1, 0)`. -/
theorem min_dist_unitCubeVertices :
    (∀ {i j : Fin 8}, i ≠ j → 1 ≤ dist (unitCubeVertices i) (unitCubeVertices j)) ∧
      dist (unitCubeVertices 1) (unitCubeVertices 0) = 1 := by
  refine ⟨fun {i j} hij ↦ ?_, ?_⟩
  · have hdiff : ∃ r : Fin 3, (i.val / 2 ^ r.val) % 2 ≠ (j.val / 2 ^ r.val) % 2 := by
      by_contra! hall; exact hij (Fin.ext (bit_triple_eq i.isLt j.isLt hall))
    rcases hdiff with ⟨r, hr⟩
    have hsq1 : (unitCubeVertices i r - unitCubeVertices j r) ^ 2 = 1 := by
      rw [unitCubeVertices_apply, unitCubeVertices_apply]
      have hb₁ : (i.val / 2 ^ r.val) % 2 = 0 ∨ (i.val / 2 ^ r.val) % 2 = 1 := by omega
      have hb₂ : (j.val / 2 ^ r.val) % 2 = 0 ∨ (j.val / 2 ^ r.val) % 2 = 1 := by omega
      rcases hb₁ with h1 | h1 <;> rcases hb₂ with h2 | h2 <;>
        first | exact absurd (h1.trans h2.symm) hr | simp [h1, h2]
    have hsq_ge : 1 ^ 2 ≤ dist (unitCubeVertices i) (unitCubeVertices j) ^ 2 := by
      rw [euclideanSpace_fin_three_dist_sq]; fin_cases r <;> dsimp at hsq1
      · nlinarith [hsq1, sq_nonneg (unitCubeVertices i 1 - unitCubeVertices j 1),
          sq_nonneg (unitCubeVertices i 2 - unitCubeVertices j 2)]
      · nlinarith [hsq1, sq_nonneg (unitCubeVertices i 0 - unitCubeVertices j 0),
          sq_nonneg (unitCubeVertices i 2 - unitCubeVertices j 2)]
      · nlinarith [hsq1, sq_nonneg (unitCubeVertices i 0 - unitCubeVertices j 0),
          sq_nonneg (unitCubeVertices i 1 - unitCubeVertices j 1)]
    nlinarith [dist_nonneg (x := unitCubeVertices i) (y := unitCubeVertices j)]
  · refine (sq_eq_sq₀ dist_nonneg zero_le_one).mp ?_
    rw [euclideanSpace_fin_three_dist_sq]; norm_num

/-- Canonical `6`-vertex configuration `(±1, 0, 0)`, `(0, ±1, 0)`, `(0, 0, ±1)` of the regular
octahedron in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def regularOctahedronVertices (k : Fin 6) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun r : Fin 3 ↦
    if r.val = k.val / 2 then (if k.val % 2 = 0 then 1 else -1) else 0

/-- Definitional expansion of `regularOctahedronVertices`. -/
theorem regularOctahedronVertices_def (k : Fin 6) :
    regularOctahedronVertices k = WithLp.toLp 2 fun r : Fin 3 ↦
      if r.val = k.val / 2 then (if k.val % 2 = 0 then 1 else -1) else 0 := by rfl

/-- Coordinate evaluation of `regularOctahedronVertices`. -/
@[simp, grind =] theorem regularOctahedronVertices_apply (k : Fin 6) (r : Fin 3) :
    regularOctahedronVertices k r =
      if r.val = k.val / 2 then (if k.val % 2 = 0 then 1 else -1) else 0 := by rfl

/-- `regularOctahedronVertices` is cospherical of radius `1` about the origin. -/
theorem norm_regularOctahedronVertices (k : Fin 6) : ‖regularOctahedronVertices k‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [euclideanSpace_fin_three_norm_sq]; fin_cases k <;> norm_num

/-- Distinct vertices of `regularOctahedronVertices` have distance `√2` (for the 12 adjacent edges)
or `2` (for the 3 antipodal pairs), so the minimum nonzero pairwise distance is `√2`. -/
theorem min_dist_regularOctahedronVertices :
    (∀ {i j : Fin 6}, i ≠ j →
      Real.sqrt 2 ≤ dist (regularOctahedronVertices i) (regularOctahedronVertices j)) ∧
    dist (regularOctahedronVertices 2) (regularOctahedronVertices 0) = Real.sqrt 2 := by
  refine ⟨fun {i j} hij ↦ ?_, ?_⟩
  · have hsq : Real.sqrt 2 ^ 2 ≤
        dist (regularOctahedronVertices i) (regularOctahedronVertices j) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num), euclideanSpace_fin_three_dist_sq]
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num
    nlinarith [dist_nonneg (x := regularOctahedronVertices i) (y := regularOctahedronVertices j),
      Real.sqrt_nonneg 2]
  · refine (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg 2)).mp ?_
    rw [Real.sq_sqrt (by norm_num), euclideanSpace_fin_three_dist_sq]; norm_num

/-- `regularOctahedronVertices` is injective on `Fin 6`. -/
theorem regularOctahedronVertices_injective : Function.Injective regularOctahedronVertices := by
  intro i j hij; by_contra hne
  have hd := min_dist_regularOctahedronVertices.1 hne
  rw [hij, dist_self] at hd; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

/-- Canonical `12`-vertex configuration of the regular icosahedron in `EuclideanSpace ℝ (Fin 3)`,
consisting of the cyclic permutations `(0, ±1, ±φ)`, `(±1, ±φ, 0)`, and `(±φ, 0, ±1)` where
`φ = Real.goldenRatio = (1 + √5) / 2`. -/
noncomputable def regularIcosahedronVertices (k : Fin 12) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun r : Fin 3 ↦
    if (r.val + k.val / 4) % 3 = 0 then 0
    else if (r.val + k.val / 4) % 3 = 1 then (if k.val % 2 = 0 then 1 else -1)
    else (if (k.val / 2) % 2 = 0 then 1 else -1) * Real.goldenRatio

/-- Definitional expansion of `regularIcosahedronVertices`. -/
theorem regularIcosahedronVertices_def (k : Fin 12) :
    regularIcosahedronVertices k = WithLp.toLp 2 fun r : Fin 3 ↦
      if (r.val + k.val / 4) % 3 = 0 then 0
      else if (r.val + k.val / 4) % 3 = 1 then (if k.val % 2 = 0 then 1 else -1)
      else (if (k.val / 2) % 2 = 0 then 1 else -1) * Real.goldenRatio := by rfl

/-- Coordinate evaluation of `regularIcosahedronVertices`. -/
@[simp, grind =] theorem regularIcosahedronVertices_apply (k : Fin 12) (r : Fin 3) :
    regularIcosahedronVertices k r =
      if (r.val + k.val / 4) % 3 = 0 then 0
      else if (r.val + k.val / 4) % 3 = 1 then (if k.val % 2 = 0 then 1 else -1)
      else (if (k.val / 2) % 2 = 0 then 1 else -1) * Real.goldenRatio := by rfl

private lemma regularIcosahedronVertices_eq_cyclicTriple (k : Fin 12) :
    regularIcosahedronVertices k =
      cyclicTriple (k.val / 4) 0 ((if k.val % 2 = 0 then 1 else -1) * 1)
        ((if (k.val / 2) % 2 = 0 then 1 else -1) * Real.goldenRatio) := by
  ext r; simp [regularIcosahedronVertices, cyclicTriple]

/-- `regularIcosahedronVertices` is cospherical of squared radius `1 + φ ^ 2` about `0`. -/
theorem norm_sq_regularIcosahedronVertices (k : Fin 12) :
    ‖regularIcosahedronVertices k‖ ^ 2 = 1 + Real.goldenRatio ^ 2 := by
  rw [regularIcosahedronVertices_eq_cyclicTriple,
    norm_sq_cyclicTriple (by have := k.isLt; omega), mul_one, mul_pow, sign_ite_sq, sign_ite_sq]
  ring

/-- Minimum nonzero pairwise distance of `regularIcosahedronVertices` is `2` (at `(0, 1)`). -/
theorem min_dist_regularIcosahedronVertices :
    (∀ {i j : Fin 12}, i ≠ j →
      2 ≤ dist (regularIcosahedronVertices i) (regularIcosahedronVertices j)) ∧
    dist (regularIcosahedronVertices 0) (regularIcosahedronVertices 1) = 2 := by
  refine ⟨fun {i j} hij ↦ ?_, ?_⟩
  · have hsq := dist_sq_cyclicTriple_golden_ge i.isLt j.isLt (Fin.val_ne_of_ne hij)
      zero_lt_one le_rfl
    rw [← regularIcosahedronVertices_eq_cyclicTriple,
      ← regularIcosahedronVertices_eq_cyclicTriple, mul_one] at hsq
    nlinarith [dist_nonneg (x := regularIcosahedronVertices i) (y := regularIcosahedronVertices j)]
  · refine (sq_eq_sq₀ dist_nonneg (by norm_num)).mp ?_
    rw [regularIcosahedronVertices_eq_cyclicTriple, regularIcosahedronVertices_eq_cyclicTriple]
    change dist (cyclicTriple 0 0 (1 * 1) (1 * Real.goldenRatio))
      (cyclicTriple 0 0 ((-1) * 1) (1 * Real.goldenRatio)) ^ 2 = 2 ^ 2
    rw [dist_sq_cyclicTriple_same (by omega)]; ring

/-- `regularIcosahedronVertices` is injective on `Fin 12`. -/
theorem regularIcosahedronVertices_injective : Function.Injective regularIcosahedronVertices := by
  intro i j hij; by_contra hne
  have hd := min_dist_regularIcosahedronVertices.1 hne; rw [hij, dist_self] at hd; linarith

/-- Canonical `20`-vertex configuration of the regular dodecahedron in `EuclideanSpace ℝ (Fin 3)`,
consisting of the `8` cube vertices `(±1, ±1, ±1)` (`k < 8`) and the `12` cyclic permutations
`(0, ±φ⁻¹, ±φ)`, `(±φ⁻¹, ±φ, 0)`, `(±φ, 0, ±φ⁻¹)` (`8 ≤ k`), where `φ = Real.goldenRatio`. -/
noncomputable def regularDodecahedronVertices (k : Fin 20) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun r : Fin 3 ↦
    if k.val < 8 then if (k.val / 2 ^ r.val) % 2 = 0 then 1 else -1
    else if (r.val + (k.val - 8) / 4) % 3 = 0 then 0
    else if (r.val + (k.val - 8) / 4) % 3 = 1 then
      (if (k.val - 8) % 2 = 0 then 1 else -1) * Real.goldenRatio⁻¹
    else (if ((k.val - 8) / 2) % 2 = 0 then 1 else -1) * Real.goldenRatio

/-- Definitional expansion of `regularDodecahedronVertices`. -/
theorem regularDodecahedronVertices_def (k : Fin 20) :
    regularDodecahedronVertices k = WithLp.toLp 2 fun r : Fin 3 ↦
      if k.val < 8 then if (k.val / 2 ^ r.val) % 2 = 0 then 1 else -1
      else if (r.val + (k.val - 8) / 4) % 3 = 0 then 0
      else if (r.val + (k.val - 8) / 4) % 3 = 1 then
        (if (k.val - 8) % 2 = 0 then 1 else -1) * Real.goldenRatio⁻¹
      else (if ((k.val - 8) / 2) % 2 = 0 then 1 else -1) * Real.goldenRatio := by rfl

/-- Coordinate evaluation of `regularDodecahedronVertices`. -/
@[simp, grind =] theorem regularDodecahedronVertices_apply (k : Fin 20) (r : Fin 3) :
    regularDodecahedronVertices k r =
      if k.val < 8 then if (k.val / 2 ^ r.val) % 2 = 0 then 1 else -1
      else if (r.val + (k.val - 8) / 4) % 3 = 0 then 0
      else if (r.val + (k.val - 8) / 4) % 3 = 1 then
        (if (k.val - 8) % 2 = 0 then 1 else -1) * Real.goldenRatio⁻¹
      else (if ((k.val - 8) / 2) % 2 = 0 then 1 else -1) * Real.goldenRatio := by rfl

private lemma regularDodecahedronVertices_of_ge_eight {k : Fin 20} (hk : ¬k.val < 8) :
    regularDodecahedronVertices k = cyclicTriple ((k.val - 8) / 4) 0
      ((if (k.val - 8) % 2 = 0 then 1 else -1) * Real.goldenRatio⁻¹)
      ((if ((k.val - 8) / 2) % 2 = 0 then 1 else -1) * Real.goldenRatio) := by
  ext r; simp [regularDodecahedronVertices, hk, cyclicTriple]

/-- `regularDodecahedronVertices` is cospherical of squared radius `3` about `0`. -/
theorem norm_sq_regularDodecahedronVertices (k : Fin 20) :
    ‖regularDodecahedronVertices k‖ ^ 2 = 3 := by
  by_cases hk : k.val < 8
  · rw [euclideanSpace_fin_three_norm_sq]
    simp only [regularDodecahedronVertices_apply, hk, ↓reduceIte, sign_ite_sq]; norm_num
  · rw [regularDodecahedronVertices_of_ge_eight hk,
      norm_sq_cyclicTriple (by have := k.isLt; omega),
      mul_pow, mul_pow, sign_ite_sq, sign_ite_sq, inv_goldenRatio_eq_sub_one]
    nlinarith [Real.goldenRatio_sq]

private lemma dist_sq_cube_golden_ge {i j : Fin 20} (hi : i.val < 8) (hj : ¬j.val < 8) :
    (2 * Real.goldenRatio⁻¹) ^ 2 ≤
      dist (regularDodecahedronVertices i) (regularDodecahedronVertices j) ^ 2 := by
  let g : ℕ := (j.val - 8) / 4; have hg : g < 3 := by have := j.isLt; dsimp [g]; omega
  let s₀ : ℝ := if (j.val - 8) % 2 = 0 then 1 else -1
  let s₁ : ℝ := if ((j.val - 8) / 2) % 2 = 0 then 1 else -1
  let u0 : ℝ := regularDodecahedronVertices i 0; let u1 : ℝ := regularDodecahedronVertices i 1
  let u2 : ℝ := regularDodecahedronVertices i 2
  have hu0 : u0 ^ 2 = 1 := by
    dsimp [u0]; rw [regularDodecahedronVertices_apply, ite_eq_left hi]; exact sign_ite_sq _
  have hu1 : u1 ^ 2 = 1 := by
    dsimp [u1]; rw [regularDodecahedronVertices_apply, ite_eq_left hi]; exact sign_ite_sq _
  have hu2 : u2 ^ 2 = 1 := by
    dsimp [u2]; rw [regularDodecahedronVertices_apply, ite_eq_left hi]; exact sign_ite_sq _
  have hs₀ : s₀ ^ 2 = 1 := sign_ite_sq (j.val - 8)
  have hs₁ : s₁ ^ 2 = 1 := sign_ite_sq ((j.val - 8) / 2)
  have hφ1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφ_sq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  rw [regularDodecahedronVertices_of_ge_eight hj, euclideanSpace_fin_three_dist_sq,
    inv_goldenRatio_eq_sub_one]
  change (2 * (Real.goldenRatio - 1)) ^ 2 ≤
    (u0 - cyclicTriple g 0 (s₀ * (Real.goldenRatio - 1)) (s₁ * Real.goldenRatio) 0) ^ 2 +
    (u1 - cyclicTriple g 0 (s₀ * (Real.goldenRatio - 1)) (s₁ * Real.goldenRatio) 1) ^ 2 +
    (u2 - cyclicTriple g 0 (s₀ * (Real.goldenRatio - 1)) (s₁ * Real.goldenRatio) 2) ^ 2
  interval_cases g
  · norm_num [cyclicTriple]; nlinarith [sq_nonneg (u1 - s₀), sq_nonneg (u2 - s₁)]
  · norm_num [cyclicTriple]; nlinarith [sq_nonneg (u0 - s₀), sq_nonneg (u1 - s₁)]
  · norm_num [cyclicTriple]; nlinarith [sq_nonneg (u2 - s₀), sq_nonneg (u0 - s₁)]

/-- Minimum nonzero pairwise distance of `regularDodecahedronVertices` is
`2 * Real.goldenRatio⁻¹ = Real.sqrt 5 - 1`, attained at `(8, 9)`. -/
theorem min_dist_regularDodecahedronVertices :
    (∀ {i j : Fin 20}, i ≠ j →
      2 * Real.goldenRatio⁻¹ ≤
        dist (regularDodecahedronVertices i) (regularDodecahedronVertices j)) ∧
    dist (regularDodecahedronVertices 8) (regularDodecahedronVertices 9) = Real.sqrt 5 - 1 := by
  have hφ1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφ2 : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
  have hφ_sq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hinv_pos : 0 < Real.goldenRatio⁻¹ := by rw [inv_goldenRatio_eq_sub_one]; linarith
  refine ⟨fun {i j} hij ↦ ?_, ?_⟩
  · have hsq : (2 * Real.goldenRatio⁻¹) ^ 2 ≤
        dist (regularDodecahedronVertices i) (regularDodecahedronVertices j) ^ 2 := by
      by_cases hi : i.val < 8 <;> by_cases hj : j.val < 8
      · have hdiff : ∃ r : Fin 3, (i.val / 2 ^ r.val) % 2 ≠ (j.val / 2 ^ r.val) % 2 := by
          by_contra! hall; exact hij (Fin.ext (bit_triple_eq hi hj hall))
        rcases hdiff with ⟨r, hr⟩
        have hr4 : (regularDodecahedronVertices i r - regularDodecahedronVertices j r) ^ 2 = 4 := by
          simp only [regularDodecahedronVertices_apply, hi, hj, ↓reduceIte]
          exact sign_ite_diff_sq_of_ne hr
        have hge4 : 4 ≤
            dist (regularDodecahedronVertices i) (regularDodecahedronVertices j) ^ 2 := by
          rw [euclideanSpace_fin_three_dist_sq]; fin_cases r <;> dsimp at hr4
          · nlinarith [hr4,
              sq_nonneg (regularDodecahedronVertices i 1 - regularDodecahedronVertices j 1),
              sq_nonneg (regularDodecahedronVertices i 2 - regularDodecahedronVertices j 2)]
          · nlinarith [hr4,
              sq_nonneg (regularDodecahedronVertices i 0 - regularDodecahedronVertices j 0),
              sq_nonneg (regularDodecahedronVertices i 2 - regularDodecahedronVertices j 2)]
          · nlinarith [hr4,
              sq_nonneg (regularDodecahedronVertices i 0 - regularDodecahedronVertices j 0),
              sq_nonneg (regularDodecahedronVertices i 1 - regularDodecahedronVertices j 1)]
        rw [inv_goldenRatio_eq_sub_one]; nlinarith
      · exact dist_sq_cube_golden_ge hi hj
      · rw [dist_comm]; exact dist_sq_cube_golden_ge hj hi
      · rw [regularDodecahedronVertices_of_ge_eight hi, regularDodecahedronVertices_of_ge_eight hj]
        exact dist_sq_cyclicTriple_golden_ge (by have := i.isLt; omega) (by have := j.isLt; omega)
          (by have := Fin.val_ne_of_ne hij; omega) hinv_pos
          (by rw [inv_goldenRatio_eq_sub_one]; linarith)
    have hd0 : 0 ≤ dist (regularDodecahedronVertices i) (regularDodecahedronVertices j) :=
      dist_nonneg
    nlinarith
  · rw [← two_mul_inv_goldenRatio_eq]
    refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
    rw [regularDodecahedronVertices_of_ge_eight (by decide),
      regularDodecahedronVertices_of_ge_eight (by decide)]
    change dist (cyclicTriple 0 0 (1 * Real.goldenRatio⁻¹) (1 * Real.goldenRatio))
      (cyclicTriple 0 0 ((-1) * Real.goldenRatio⁻¹) (1 * Real.goldenRatio)) ^ 2 =
        (2 * Real.goldenRatio⁻¹) ^ 2
    rw [dist_sq_cyclicTriple_same (by omega)]; ring

/-- `regularDodecahedronVertices` is injective on `Fin 20`. -/
theorem regularDodecahedronVertices_injective : Function.Injective regularDodecahedronVertices := by
  intro i j hij; by_contra hne
  have hd := min_dist_regularDodecahedronVertices.1 hne
  rw [hij, dist_self, inv_goldenRatio_eq_sub_one] at hd; linarith [Real.one_lt_goldenRatio]

/-! ### Three-dimensional cubic and face-centered cubic lattices and impossibility theorems -/

/-- The cubic integer lattice $\mathbb{Z}^3 \subset \mathbb{R}^3$. -/
def cubicIntLattice : AddSubgroup (EuclideanSpace ℝ (Fin 3)) where
  carrier := { v : EuclideanSpace ℝ (Fin 3) | ∀ r : Fin 3, ∃ z : ℤ, v r = (z : ℝ) }
  add_mem' {u v} hu hv r := by
    obtain ⟨zu, hzu⟩ := hu r; obtain ⟨zv, hzv⟩ := hv r
    exact ⟨zu + zv, by simp [PiLp.add_apply, hzu, hzv]⟩
  zero_mem' _ := ⟨0, by simp⟩
  neg_mem' {v} hv r := by obtain ⟨z, hz⟩ := hv r; exact ⟨-z, by simp [hz]⟩

/-- Definitional expansion of the carrier of `cubicIntLattice`. -/
theorem cubicIntLattice_def : (cubicIntLattice : Set (EuclideanSpace ℝ (Fin 3))) =
    { v : EuclideanSpace ℝ (Fin 3) | ∀ r : Fin 3, ∃ z : ℤ, v r = (z : ℝ) } := by rfl

/-- Membership characterization for `cubicIntLattice`. -/
@[simp, grind =] theorem mem_cubicIntLattice_iff {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ cubicIntLattice ↔ ∀ r : Fin 3, ∃ z : ℤ, v r = (z : ℝ) := Iff.rfl

/-- Every nonzero vector in `cubicIntLattice` has Euclidean norm at least `1`. -/
theorem one_le_norm_of_mem_cubicIntLattice {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ cubicIntLattice) (hne : v ≠ 0) : (1 : ℝ) ≤ ‖v‖ := by
  obtain ⟨x, hx⟩ := hv 0; obtain ⟨y, hy⟩ := hv 1; obtain ⟨z, hz⟩ := hv 2
  have hnz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := by
    by_contra! h0; apply hne; ext r; fin_cases r <;> simp [hx, hy, hz, h0.1, h0.2.1, h0.2.2]
  have hq1 : (1 : ℤ) ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
    rcases hnz with h | h | h
    · nlinarith [int_one_le_sq_of_ne_zero h, sq_nonneg y, sq_nonneg z]
    · nlinarith [int_one_le_sq_of_ne_zero h, sq_nonneg x, sq_nonneg z]
    · nlinarith [int_one_le_sq_of_ne_zero h, sq_nonneg x, sq_nonneg y]
  have hsq : (1 : ℝ) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [euclideanSpace_fin_three_norm_sq, hx, hy, hz, one_pow]; exact_mod_cast hq1
  nlinarith [norm_nonneg v]

/-- The even-sum face-centered cubic integer lattice
$\{(x, y, z) \in \mathbb{Z}^3 \mid x + y + z \text{ is even}\} \subset \mathbb{R}^3$. -/
def fccIntLattice : AddSubgroup (EuclideanSpace ℝ (Fin 3)) where
  carrier := { v : EuclideanSpace ℝ (Fin 3) |
    ∃ x y z : ℤ, Even (x + y + z) ∧ v 0 = (x : ℝ) ∧ v 1 = (y : ℝ) ∧ v 2 = (z : ℝ) }
  add_mem' {u v} := by
    rintro ⟨x₁, y₁, z₁, ⟨k₁, hk₁⟩, hx₁, hy₁, hz₁⟩ ⟨x₂, y₂, z₂, ⟨k₂, hk₂⟩, hx₂, hy₂, hz₂⟩
    exact ⟨x₁ + x₂, y₁ + y₂, z₁ + z₂, ⟨k₁ + k₂, by linarith⟩, by simp [PiLp.add_apply, hx₁, hx₂],
      by simp [PiLp.add_apply, hy₁, hy₂], by simp [PiLp.add_apply, hz₁, hz₂]⟩
  zero_mem' := ⟨0, 0, 0, ⟨0, rfl⟩, by simp, by simp, by simp⟩
  neg_mem' {v} := by
    rintro ⟨x, y, z, ⟨k, hk⟩, hx, hy, hz⟩
    exact ⟨-x, -y, -z, ⟨-k, by linarith⟩, by simp [hx], by simp [hy], by simp [hz]⟩

/-- Definitional expansion of the carrier of `fccIntLattice`. -/
theorem fccIntLattice_def : (fccIntLattice : Set (EuclideanSpace ℝ (Fin 3))) =
    { v : EuclideanSpace ℝ (Fin 3) |
      ∃ x y z : ℤ, Even (x + y + z) ∧ v 0 = (x : ℝ) ∧ v 1 = (y : ℝ) ∧ v 2 = (z : ℝ) } := by rfl

/-- Membership characterization for `fccIntLattice`. -/
@[simp, grind =] theorem mem_fccIntLattice_iff {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ fccIntLattice ↔
      ∃ x y z : ℤ, Even (x + y + z) ∧ v 0 = (x : ℝ) ∧ v 1 = (y : ℝ) ∧ v 2 = (z : ℝ) := Iff.rfl

/-- Every nonzero vector in `fccIntLattice` has Euclidean norm at least `Real.sqrt 2`. -/
theorem sqrt_two_le_norm_of_mem_fccIntLattice {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ fccIntLattice) (hne : v ≠ 0) : Real.sqrt 2 ≤ ‖v‖ := by
  rcases hv with ⟨x, y, z, ⟨k, hk⟩, hx, hy, hz⟩
  have hnz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := by
    by_contra! h0; apply hne; ext r; fin_cases r <;> simp [hx, hy, hz, h0.1, h0.2.1, h0.2.2]
  have hq1 : (1 : ℤ) ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
    rcases hnz with h | h | h
    · nlinarith [int_one_le_sq_of_ne_zero h, sq_nonneg y, sq_nonneg z]
    · nlinarith [int_one_le_sq_of_ne_zero h, sq_nonneg x, sq_nonneg z]
    · nlinarith [int_one_le_sq_of_ne_zero h, sq_nonneg x, sq_nonneg y]
  let m : ℤ := 2 * k ^ 2 - (x * y + y * z + z * x)
  have h2m : x ^ 2 + y ^ 2 + z ^ 2 = 2 * m := by
    have hsq : (x + y + z) ^ 2 = (k + k) ^ 2 := by rw [hk]
    dsimp [m]; linear_combination hsq
  have hq2 : (2 : ℤ) ≤ x ^ 2 + y ^ 2 + z ^ 2 := by omega
  have hsq : Real.sqrt 2 ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [Real.sq_sqrt (by norm_num), euclideanSpace_fin_three_norm_sq, hx, hy, hz]
    exact_mod_cast hq2
  nlinarith [norm_nonneg v, Real.sqrt_nonneg 2]

private lemma regularTetrahedronVertices_mem_fccIntLattice (k : Fin 4) :
    regularTetrahedronVertices k ∈ fccIntLattice := by
  fin_cases k
  · exact ⟨0, 0, 0, ⟨0, rfl⟩, by simp, by simp, by simp⟩
  · exact ⟨1, 1, 0, ⟨1, rfl⟩, by simp, by simp, by simp⟩
  · exact ⟨1, 0, 1, ⟨1, rfl⟩, by simp, by simp, by simp⟩
  · exact ⟨0, 1, 1, ⟨1, rfl⟩, by simp, by simp, by simp⟩

private lemma unitCubeVertices_mem_cubicIntLattice (k : Fin 8) :
    unitCubeVertices k ∈ cubicIntLattice := fun r ↦
  ⟨(((k.val / 2 ^ r.val) % 2 : ℕ) : ℤ), by rw [unitCubeVertices_apply, Int.cast_natCast]⟩

private lemma shifted_regularOctahedronVertices_mem_fccIntLattice (k : Fin 6) :
    translateConfig (-regularOctahedronVertices 0) regularOctahedronVertices k ∈ fccIntLattice := by
  fin_cases k
  · exact ⟨0, 0, 0, ⟨0, rfl⟩, by simp, by simp, by simp⟩
  · exact ⟨-2, 0, 0, ⟨-1, rfl⟩, by norm_num [translateConfig_apply],
      by norm_num [translateConfig_apply], by norm_num [translateConfig_apply]⟩
  · exact ⟨-1, 1, 0, ⟨0, rfl⟩, by norm_num [translateConfig_apply],
      by norm_num [translateConfig_apply], by norm_num [translateConfig_apply]⟩
  · exact ⟨-1, -1, 0, ⟨-1, rfl⟩, by norm_num [translateConfig_apply],
      by norm_num [translateConfig_apply], by norm_num [translateConfig_apply]⟩
  · exact ⟨-1, 0, 1, ⟨0, rfl⟩, by norm_num [translateConfig_apply],
      by norm_num [translateConfig_apply], by norm_num [translateConfig_apply]⟩
  · exact ⟨-1, 0, -1, ⟨-1, rfl⟩, by norm_num [translateConfig_apply],
      by norm_num [translateConfig_apply], by norm_num [translateConfig_apply]⟩

/-- No configuration `X` similar to a regular tetrahedron (`regularTetrahedronVertices`) can reach
a strictly larger similar configuration via legal jumps. -/
theorem not_exists_reachable_isLargerSimilar_of_isSimilar_regularTetrahedron
    {X : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hX : IsSimilar regularTetrahedronVertices X) :
    ¬∃ Q, Reachable X Q ∧ IsLargerSimilar X Q :=
  not_exists_reachable_isLargerSimilar_of_mem_addSubgroup_min_norm (Real.sqrt_pos.mpr (by norm_num))
    (fun _ hv hne ↦ sqrt_two_le_norm_of_mem_fccIntLattice hv hne)
    regularTetrahedronVertices_mem_fccIntLattice
    ⟨1, 0, regularTetrahedronVertices_injective.ne (by decide),
      dist_regularTetrahedronVertices_of_ne (by decide)⟩ hX

/-- No configuration `X` similar to a cube (`unitCubeVertices`) can reach a strictly larger similar
configuration via legal jumps. -/
theorem not_exists_reachable_isLargerSimilar_of_isSimilar_unitCube
    {X : Fin 8 → EuclideanSpace ℝ (Fin 3)} (hX : IsSimilar unitCubeVertices X) :
    ¬∃ Q, Reachable X Q ∧ IsLargerSimilar X Q :=
  not_exists_reachable_isLargerSimilar_of_mem_addSubgroup_min_norm zero_lt_one
    (fun _ hv hne ↦ one_le_norm_of_mem_cubicIntLattice hv hne)
    unitCubeVertices_mem_cubicIntLattice
    ⟨1, 0, unitCubeVertices_injective.ne (by decide), min_dist_unitCubeVertices.2⟩ hX

/-- No configuration `X` similar to a regular octahedron (`regularOctahedronVertices`) can reach a
strictly larger similar configuration via legal jumps. -/
theorem not_exists_reachable_isLargerSimilar_of_isSimilar_regularOctahedron
    {X : Fin 6 → EuclideanSpace ℝ (Fin 3)} (hX : IsSimilar regularOctahedronVertices X) :
    ¬∃ Q, Reachable X Q ∧ IsLargerSimilar X Q := by
  let X₀ := translateConfig (-regularOctahedronVertices 0) regularOctahedronVertices
  have hsim₀ : IsSimilar X₀ regularOctahedronVertices :=
    isSimilar_iff.mpr ⟨1, 1, 1, regularOctahedronVertices 0, one_pos,
      (Matrix.orthogonalGroup (Fin 3) ℝ).one_mem, fun k ↦ by simp [X₀, translateConfig_apply]⟩
  have hdist₀ : dist (X₀ 2) (X₀ 0) = Real.sqrt 2 := by
    have heq : dist (X₀ 2) (X₀ 0) =
        dist (regularOctahedronVertices 2) (regularOctahedronVertices 0) := by
      simp [X₀, dist_eq_norm, translateConfig_apply, ← sub_eq_add_neg]
    rw [heq, min_dist_regularOctahedronVertices.2]
  have hne₀ : X₀ 2 ≠ X₀ 0 := fun h ↦ by
    rw [h, dist_self] at hdist₀; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  exact not_exists_reachable_isLargerSimilar_of_mem_addSubgroup_min_norm
    (Real.sqrt_pos.mpr (by norm_num)) (fun _ hv hne ↦ sqrt_two_le_norm_of_mem_fccIntLattice hv hne)
    shifted_regularOctahedronVertices_mem_fccIntLattice ⟨2, 0, hne₀, hdist₀⟩ (hsim₀.trans hX)

/-! ### Open conjectures for the regular dodecahedron and regular icosahedron -/

/-- Open conjecture that starting from the `20` vertices of a regular dodecahedron
(`regularDodecahedronVertices`), a finite sequence of legal jumps reaches a strictly larger similar
configuration. -/
def DodecahedronReachableConjecture : Prop :=
  ∃ Q : Fin 20 → EuclideanSpace ℝ (Fin 3),
    Reachable regularDodecahedronVertices Q ∧ IsLargerSimilar regularDodecahedronVertices Q

/-- Definitional expansion of `DodecahedronReachableConjecture`. -/
theorem dodecahedronReachableConjecture_def : DodecahedronReachableConjecture =
    (∃ Q : Fin 20 → EuclideanSpace ℝ (Fin 3),
      Reachable regularDodecahedronVertices Q ∧ IsLargerSimilar regularDodecahedronVertices Q) := by
  rfl

/-- Unfolding equivalence for `DodecahedronReachableConjecture`. -/
@[simp, grind =] theorem dodecahedronReachableConjecture_iff : DodecahedronReachableConjecture ↔
    ∃ Q : Fin 20 → EuclideanSpace ℝ (Fin 3),
      Reachable regularDodecahedronVertices Q ∧ IsLargerSimilar regularDodecahedronVertices Q := by
  rfl

/-- Similarity invariance of `DodecahedronReachableConjecture`: replacing
`regularDodecahedronVertices` by any similar copy `X` yields an equivalent statement. -/
theorem dodecahedronReachableConjecture_iff_of_isSimilar
    {X : Fin 20 → EuclideanSpace ℝ (Fin 3)} (hX : IsSimilar regularDodecahedronVertices X) :
    DodecahedronReachableConjecture ↔ ∃ Q, Reachable X Q ∧ IsLargerSimilar X Q :=
  hX.exists_reachable_isLargerSimilar_iff

/-- Open conjecture that starting from the `12` vertices of a regular icosahedron
(`regularIcosahedronVertices`), a finite sequence of legal jumps reaches a strictly larger similar
configuration. -/
def IcosahedronReachableConjecture : Prop :=
  ∃ Q : Fin 12 → EuclideanSpace ℝ (Fin 3),
    Reachable regularIcosahedronVertices Q ∧ IsLargerSimilar regularIcosahedronVertices Q

/-- Definitional expansion of `IcosahedronReachableConjecture`. -/
theorem icosahedronReachableConjecture_def : IcosahedronReachableConjecture =
    (∃ Q : Fin 12 → EuclideanSpace ℝ (Fin 3),
      Reachable regularIcosahedronVertices Q ∧
        IsLargerSimilar regularIcosahedronVertices Q) := by rfl

/-- Unfolding equivalence for `IcosahedronReachableConjecture`. -/
@[simp, grind =] theorem icosahedronReachableConjecture_iff : IcosahedronReachableConjecture ↔
    ∃ Q : Fin 12 → EuclideanSpace ℝ (Fin 3),
      Reachable regularIcosahedronVertices Q ∧
        IsLargerSimilar regularIcosahedronVertices Q := by rfl

/-- Similarity invariance of `IcosahedronReachableConjecture`: replacing
`regularIcosahedronVertices` by any similar copy `X` yields an equivalent statement. -/
theorem icosahedronReachableConjecture_iff_of_isSimilar
    {X : Fin 12 → EuclideanSpace ℝ (Fin 3)} (hX : IsSimilar regularIcosahedronVertices X) :
    IcosahedronReachableConjecture ↔ ∃ Q, Reachable X Q ∧ IsLargerSimilar X Q :=
  hX.exists_reachable_isLargerSimilar_iff

/-- Combined open conjecture that both remaining Platonic solids (the regular dodecahedron and the
regular icosahedron) can be transformed into strictly larger similar configurations by finite
sequences of legal jumps. -/
def PlatonicDodecahedronIcosahedronConjecture : Prop :=
  DodecahedronReachableConjecture ∧ IcosahedronReachableConjecture

/-- Definitional expansion of `PlatonicDodecahedronIcosahedronConjecture`. -/
theorem platonicDodecahedronIcosahedronConjecture_def : PlatonicDodecahedronIcosahedronConjecture =
    (DodecahedronReachableConjecture ∧ IcosahedronReachableConjecture) := by rfl

/-- Unfolding equivalence for `PlatonicDodecahedronIcosahedronConjecture`. -/
@[simp, grind =] theorem platonicDodecahedronIcosahedronConjecture_iff :
    PlatonicDodecahedronIcosahedronConjecture ↔
      DodecahedronReachableConjecture ∧ IcosahedronReachableConjecture := by rfl

/-! ### Joint non-vacuity benchmark -/

/-- Joint non-vacuity benchmark on the unit regular pentagon with center (`N = 5`) and the three
cubic-lattice Platonic solids (`regularTetrahedronVertices`, `unitCubeVertices`,
`regularOctahedronVertices`). -/
theorem regularPentagonWithCenter_and_platonic_benchmark :
    (∃ Q : Fin 6 → EuclideanSpace ℝ (Fin 2),
      Reachable (regularPolygonWithCenter 5 0 1 0) Q ∧
        IsLargerSimilar (regularPolygonWithCenter 5 0 1 0) Q) ∧
    (¬∃ Q : Fin 4 → EuclideanSpace ℝ (Fin 3),
      Reachable regularTetrahedronVertices Q ∧ IsLargerSimilar regularTetrahedronVertices Q) ∧
    (¬∃ Q : Fin 8 → EuclideanSpace ℝ (Fin 3),
      Reachable unitCubeVertices Q ∧ IsLargerSimilar unitCubeVertices Q) ∧
    (¬∃ Q : Fin 6 → EuclideanSpace ℝ (Fin 3),
      Reachable regularOctahedronVertices Q ∧ IsLargerSimilar regularOctahedronVertices Q) :=
  ⟨exists_reachable_isLargerSimilar_regularPolygonWithCenter (Or.inl rfl) 0 zero_lt_one 0,
    not_exists_reachable_isLargerSimilar_of_isSimilar_regularTetrahedron
      (IsSimilar.refl regularTetrahedronVertices),
    not_exists_reachable_isLargerSimilar_of_isSimilar_unitCube (IsSimilar.refl unitCubeVertices),
    not_exists_reachable_isLargerSimilar_of_isSimilar_regularOctahedron
      (IsSimilar.refl regularOctahedronVertices)⟩

end Papers.arxiv_2211_03870
