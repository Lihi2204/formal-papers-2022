module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Brissette, Andy Huang, George
   Slota, "Parallel coarsening of graph data with spectral guarantees", arXiv:2204.11757 (v1),
   https://arxiv.org/abs/2204.11757. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2204_11757.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Spectral Lifting, Isometric Conjugation, Weyl Perturbation, and Edge-Work Identity

This module establishes the spectral linear-algebra infrastructure for `arXiv:2204.11757v1`
(`main.tex:117-120`):

- **Column-orthonormal lift isometry**: `liftIsometry π` (`Qᵀ Q = 1`) and the exact matrix
  factorization `(G.lift π).normAdjMatrix = Q * (G.coarsen π).normAdjMatrix * Qᵀ`.
- **Exact spectral lifting (`main.tex:117`, Jin–Loukas 2020)**:
  - `charpoly_normLaplacian_lift`:
    `(G.lift π).normLaplacian.charpoly =`
    `(G.coarsen π).normLaplacian.charpoly * (X - 1)^(|V| - |Vc|)`.
  - `mem_range_normLapEigenvalue_lift_of_mem_coarsen`: every normalized Laplacian eigenvalue of
    the coarsened graph `G.coarsen π` is an eigenvalue of the lifted graph `G.lift π` (with
    explicit eigenvector lift `liftIsometry π *ᵥ y`).
  - `eigenvalues₀_one_sub_conj_isometry_eq` & `eigenvalues₀_conj_orthogonal`: spectral invariance
    under isometric/orthogonal conjugation via `Matrix.charpoly_mul_comm_of_le`.
- **Weyl quadratic-form perturbation**: `abs_eigenvalues₀_sub_le_of_quad_bound` and its
  isometric-conjugation corollary `quad_bound_conj_isometry`.
- **Inner-loop edge-work identity (`main.tex:120`)**:
  `sum_edgeFinset_degree_add_eq_sum_sq_degree`, proving `∑_{e = {u, v} ∈ E} (d_u + d_v) = ∑_v d_v²`.
-/

public section

open Finset Matrix Polynomial

namespace Papers.arxiv_2204_11757

/-! ### 1. Characteristic Polynomial & Eigenvalue Invariance Under Isometries -/

section IsometricSpectrum

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- For a matrix `M : Matrix V V ℝ`, `(1 - M).charpoly = (-1)^|V| * M.charpoly.comp (1 - X)`. -/
theorem charpoly_one_sub (M : Matrix V V ℝ) :
    (1 - M).charpoly = (-1 : ℝ[X]) ^ Fintype.card V * M.charpoly.comp (1 - X) := by
  have hcm : (1 - M).charmatrix =
      -((Matrix.scalar V (1 - X : ℝ[X]) - (C : ℝ →+* ℝ[X]).mapMatrix M)) := by
    ext i j
    simp only [Matrix.charmatrix, Matrix.neg_apply, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h
      simp
      ring
    · simp [h]
  have hdet : (1 - M).charpoly =
      (-1 : ℝ[X]) ^ Fintype.card V *
        (Matrix.scalar V (1 - X : ℝ[X]) - (C : ℝ →+* ℝ[X]).mapMatrix M).det := by
    rw [Matrix.charpoly, hcm, Matrix.det_neg]
  rw [hdet]
  congr 1
  rw [Matrix.charpoly, Matrix.det_apply, Matrix.det_apply, Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Polynomial.smul_comp, Polynomial.prod_comp]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply]
  split_ifs <;> simp

omit [DecidableEq V] in
/-- If `Qᵀ * Q = 1`, then `Fintype.card W ≤ Fintype.card V`. -/
theorem card_le_of_transpose_mul_eq_one {Q : Matrix V W ℝ} (hQ : Qᵀ * Q = 1) :
    Fintype.card W ≤ Fintype.card V := by
  have hinj : Function.Injective (Matrix.toLin' Q) := by
    intro x y hxy
    have h1 : Qᵀ *ᵥ (Q *ᵥ x) = Qᵀ *ᵥ (Q *ᵥ y) := congrArg (Qᵀ *ᵥ ·) hxy
    simpa [Matrix.mulVec_mulVec, hQ] using h1
  have hfr := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_pi] using hfr

/-- If `Qᵀ * Q = 1`, then `(Q * A * Qᵀ).charpoly = X^(|V| - |W|) * A.charpoly`. -/
theorem charpoly_conj_isometry {Q : Matrix V W ℝ} (hQ : Qᵀ * Q = 1) (A : Matrix W W ℝ) :
    (Q * A * Qᵀ).charpoly = X ^ (Fintype.card V - Fintype.card W) * A.charpoly := by
  have hle : Fintype.card W ≤ Fintype.card V := card_le_of_transpose_mul_eq_one hQ
  rw [Matrix.charpoly_mul_comm_of_le (Q * A) Qᵀ hle, ← Matrix.mul_assoc, hQ, Matrix.one_mul]

/-- If `Qᵀ * Q = 1`, then `(1 - Q * A * Qᵀ).charpoly = (1 - A).charpoly * (X - 1)^(|V| - |W|)`. -/
theorem charpoly_one_sub_conj_isometry {Q : Matrix V W ℝ} (hQ : Qᵀ * Q = 1) (A : Matrix W W ℝ) :
    (1 - Q * A * Qᵀ).charpoly =
      (1 - A).charpoly * (X - 1 : ℝ[X]) ^ (Fintype.card V - Fintype.card W) := by
  have hle : Fintype.card W ≤ Fintype.card V := card_le_of_transpose_mul_eq_one hQ
  have hpow : (-1 : ℝ[X]) ^ Fintype.card V =
      (-1 : ℝ[X]) ^ (Fintype.card V - Fintype.card W) * (-1 : ℝ[X]) ^ Fintype.card W := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hneg : (-1 : ℝ[X]) ^ (Fintype.card V - Fintype.card W) *
      (1 - X : ℝ[X]) ^ (Fintype.card V - Fintype.card W) =
      (X - 1 : ℝ[X]) ^ (Fintype.card V - Fintype.card W) := by
    rw [← mul_pow]
    congr 1
    ring
  rw [charpoly_one_sub (Q * A * Qᵀ), charpoly_conj_isometry hQ A, Polynomial.mul_comp,
    Polynomial.pow_comp, Polynomial.X_comp, hpow]
  calc (-1 : ℝ[X]) ^ (Fintype.card V - Fintype.card W) * (-1 : ℝ[X]) ^ Fintype.card W *
        ((1 - X : ℝ[X]) ^ (Fintype.card V - Fintype.card W) * A.charpoly.comp (1 - X))
      = ((-1 : ℝ[X]) ^ Fintype.card W * A.charpoly.comp (1 - X)) *
        ((-1 : ℝ[X]) ^ (Fintype.card V - Fintype.card W) *
          (1 - X : ℝ[X]) ^ (Fintype.card V - Fintype.card W)) := by ring
    _ = (1 - A).charpoly * (X - 1 : ℝ[X]) ^ (Fintype.card V - Fintype.card W) := by
        rw [← charpoly_one_sub A, hneg]

/-- Two Hermitian matrices with equal characteristic polynomials have identical sorted
eigenvalues. -/
theorem eigenvalues₀_eq_of_charpoly_eq {A B : Matrix V V ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hchar : A.charpoly = B.charpoly) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  have hlist : List.ofFn hA.eigenvalues₀ = List.ofFn hB.eigenvalues₀ := by
    rw [← hA.sort_roots_charpoly_eq_eigenvalues₀, ← hB.sort_roots_charpoly_eq_eigenvalues₀, hchar]
  funext i
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  simpa using hget

omit [Fintype V] [DecidableEq V] [DecidableEq W] in
/-- Isometric conjugation preserves Hermiticity. -/
theorem isHermitian_conj_isometry (Q : Matrix V W ℝ) {A : Matrix W W ℝ} (hA : A.IsHermitian) :
    (Q * A * Qᵀ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose, Matrix.isHermitian_iff_isSymm.mp hA, Matrix.mul_assoc,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Any two column-orthonormal embeddings `Q₁, Q₂ : Matrix V W ℝ` yield identical sorted
eigenvalues for `1 - Qᵢ * A * Qᵢᵀ`. -/
theorem eigenvalues₀_one_sub_conj_isometry_eq {Q₁ Q₂ : Matrix V W ℝ}
    (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₂ : Q₂ᵀ * Q₂ = 1) {A : Matrix W W ℝ} (hA : A.IsHermitian) :
    (Matrix.isHermitian_one.sub (isHermitian_conj_isometry Q₁ hA)).eigenvalues₀ =
      (Matrix.isHermitian_one.sub (isHermitian_conj_isometry Q₂ hA)).eigenvalues₀ := by
  refine eigenvalues₀_eq_of_charpoly_eq _ _ ?_
  rw [charpoly_one_sub_conj_isometry hQ₁ A, charpoly_one_sub_conj_isometry hQ₂ A]

/-- Conjugating a Hermitian matrix `A : Matrix V V ℝ` by an orthogonal matrix `U` (`Uᵀ * U = 1`)
preserves all sorted eigenvalues. -/
theorem eigenvalues₀_conj_orthogonal {U A : Matrix V V ℝ} (hU : Uᵀ * U = 1) (hA : A.IsHermitian) :
    (isHermitian_conj_isometry U hA).eigenvalues₀ = hA.eigenvalues₀ := by
  refine eigenvalues₀_eq_of_charpoly_eq _ _ ?_
  rw [charpoly_conj_isometry hU A, Nat.sub_self, pow_zero, one_mul]

/-- Adding a scalar multiple of the identity shifts every sorted eigenvalue by that scalar. -/
theorem eigenvalues₀_add_smul_one {A : Matrix V V ℝ} (hA : A.IsHermitian) (c : ℝ)
    (i : Fin (Fintype.card V)) :
    (hA.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all c))).eigenvalues₀ i =
      hA.eigenvalues₀ i + c := by
  let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (hA.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all c)))
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
    hA.eigenvectorBasis.reindex e.symm
  let μ : Fin (Fintype.card V) → ℝ := fun k ↦ hA.eigenvalues₀ k + c
  have hμ : Antitone μ := fun a b hab ↦ by
    dsimp only [μ]
    linarith [hA.eigenvalues₀_antitone hab]
  have hB : ∀ k, Matrix.toEuclideanLin (A + c • 1) (B k) = μ k • B k := by
    intro k
    ext v
    have hmul := hA.mulVec_eigenvectorBasis (e k)
    rw [hA.eigenvalues_apply_equivOfCardEq k] at hmul
    have hv := congr_fun hmul v
    simp only [B, μ, OrthonormalBasis.coe_reindex, Function.comp_apply, Equiv.symm_symm,
      Matrix.toLpLin_apply, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hv]
    ring
  have heq : (hA.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all c))).eigenvalues₀ = μ := by
    simpa only [Matrix.IsHermitian.eigenvalues₀] using
      hS.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace B hμ hB
  exact congr_fun heq i

/-- Weyl Loewner monotonicity via `TauCeti`'s additive Weyl inequality. -/
private lemma eigenvalues₀_le_of_posSemidef_sub {A B : Matrix V V ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hBA : (B - A).PosSemidef)
    (i : Fin (Fintype.card V)) :
    hA.eigenvalues₀ i ≤ hB.eigenvalues₀ i := by
  have hadd : A + (B - A) = B := add_sub_cancel A B
  have hC : (B - A).IsHermitian := hBA.isHermitian
  let lastIdx : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt i.pos Nat.one_pos⟩
  have hle_sum : (i : ℕ) + Fintype.card V ≤ (i : ℕ) + (lastIdx : ℕ) + 1 := by
    dsimp [lastIdx]
    omega
  have hweyl := hA.le_eigenvalues₀_add hC hle_sum
  have hnn : 0 ≤ hC.eigenvalues₀ lastIdx := hBA.eigenvalues₀_nonneg lastIdx
  have heq : (hA.add hC).eigenvalues₀ i = hB.eigenvalues₀ i := by
    congr 2
  linarith

/-- **Weyl quadratic-form perturbation bound**: if `A, B : Matrix V V ℝ` are Hermitian and
`|xᵀ (A - B) x| ≤ C * (xᵀ x)` for all `x : V → ℝ` (with `0 ≤ C`), then every sorted eigenvalue
pair satisfies `|λᵢ(A) - λᵢ(B)| ≤ C`. -/
theorem abs_eigenvalues₀_sub_le_of_quad_bound {A B : Matrix V V ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {C : ℝ}
    (hquad : ∀ x : V → ℝ, |x ⬝ᵥ ((A - B) *ᵥ x)| ≤ C * (x ⬝ᵥ x))
    (i : Fin (Fintype.card V)) :
    |hA.eigenvalues₀ i - hB.eigenvalues₀ i| ≤ C := by
  have hH_BC : (B + C • (1 : Matrix V V ℝ)).IsHermitian :=
    hB.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all C))
  have hH_AC : (A + C • (1 : Matrix V V ℝ)).IsHermitian :=
    hA.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all C))
  have hpsd₁ : (B + C • (1 : Matrix V V ℝ) - A).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH_BC.sub hA, fun x ↦ ?_⟩
    rw [star_trivial]
    have hq := (abs_le.mp (hquad x)).2
    have hid : x ⬝ᵥ ((B + C • (1 : Matrix V V ℝ) - A) *ᵥ x) =
        C * (x ⬝ᵥ x) - x ⬝ᵥ ((A - B) *ᵥ x) := by
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    linarith
  have hpsd₂ : (A + C • (1 : Matrix V V ℝ) - B).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH_AC.sub hB, fun x ↦ ?_⟩
    rw [star_trivial]
    have hq := (abs_le.mp (hquad x)).1
    have hid : x ⬝ᵥ ((A + C • (1 : Matrix V V ℝ) - B) *ᵥ x) =
        C * (x ⬝ᵥ x) + x ⬝ᵥ ((A - B) *ᵥ x) := by
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    linarith
  have hle₁ : hA.eigenvalues₀ i ≤ hB.eigenvalues₀ i + C := by
    simpa only [eigenvalues₀_add_smul_one hB C i] using
      eigenvalues₀_le_of_posSemidef_sub hA hH_BC hpsd₁ i
  have hle₂ : hB.eigenvalues₀ i ≤ hA.eigenvalues₀ i + C := by
    simpa only [eigenvalues₀_add_smul_one hA C i] using
      eigenvalues₀_le_of_posSemidef_sub hB hH_AC hpsd₂ i
  exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [DecidableEq V] in
/-- An isometry `Q` (`Qᵀ * Q = 1`) does not increase quadratic-form operator bounds:
`|xᵀ (Q E Qᵀ) x| ≤ C * (xᵀ x)` follows from `|yᵀ E y| ≤ C * (yᵀ y)` for `0 ≤ C`. -/
theorem quad_bound_conj_isometry {Q : Matrix V W ℝ} (hQ : Qᵀ * Q = 1) {E : Matrix W W ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hE : ∀ y : W → ℝ, |y ⬝ᵥ (E *ᵥ y)| ≤ C * (y ⬝ᵥ y)) (x : V → ℝ) :
    |x ⬝ᵥ ((Q * E * Qᵀ) *ᵥ x)| ≤ C * (x ⬝ᵥ x) := by
  let y : W → ℝ := Qᵀ *ᵥ x
  have hquad : x ⬝ᵥ ((Q * E * Qᵀ) *ᵥ x) = y ⬝ᵥ (E *ᵥ y) := by
    calc x ⬝ᵥ ((Q * E * Qᵀ) *ᵥ x)
        = x ⬝ᵥ (Q *ᵥ (E *ᵥ y)) := by simp [y, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = (x ᵥ* Q) ⬝ᵥ (E *ᵥ y) := Matrix.dotProduct_mulVec _ _ _
      _ = (Qᵀ *ᵥ x) ⬝ᵥ (E *ᵥ y) := by rw [← Matrix.mulVec_transpose]
      _ = y ⬝ᵥ (E *ᵥ y) := rfl
  have hnorm_le : y ⬝ᵥ y ≤ x ⬝ᵥ x := by
    let r : V → ℝ := x - Q *ᵥ y
    have hr : 0 ≤ r ⬝ᵥ r :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (r i)
    have hQy_Qy : (Q *ᵥ y) ⬝ᵥ (Q *ᵥ y) = y ⬝ᵥ y := by
      calc (Q *ᵥ y) ⬝ᵥ (Q *ᵥ y)
          = (y ᵥ* Qᵀ) ⬝ᵥ (Q *ᵥ y) := by rw [Matrix.vecMul_transpose]
        _ = y ⬝ᵥ (Qᵀ *ᵥ (Q *ᵥ y)) := by rw [← Matrix.dotProduct_mulVec]
        _ = y ⬝ᵥ ((Qᵀ * Q) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
        _ = y ⬝ᵥ y := by rw [hQ, Matrix.one_mulVec]
    have hx_Qy : x ⬝ᵥ (Q *ᵥ y) = y ⬝ᵥ y := by
      calc x ⬝ᵥ (Q *ᵥ y)
          = (x ᵥ* Q) ⬝ᵥ y := Matrix.dotProduct_mulVec _ _ _
        _ = (Qᵀ *ᵥ x) ⬝ᵥ y := by rw [← Matrix.mulVec_transpose]
        _ = y ⬝ᵥ y := rfl
    have hQy_x : (Q *ᵥ y) ⬝ᵥ x = y ⬝ᵥ y := by rw [dotProduct_comm, hx_Qy]
    have hrr : r ⬝ᵥ r = x ⬝ᵥ x - y ⬝ᵥ y := by
      simp only [r, dotProduct_sub, sub_dotProduct, hx_Qy, hQy_x, hQy_Qy]
      ring
    linarith
  calc |x ⬝ᵥ ((Q * E * Qᵀ) *ᵥ x)|
      = |y ⬝ᵥ (E *ᵥ y)| := by rw [hquad]
    _ ≤ C * (y ⬝ᵥ y) := hE y
    _ ≤ C * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_left hnorm_le hC

/-- Sorted ascending eigenvalues of a real diagonal matrix `Matrix.diagonal d` arranged by an
equivalence `e : Fin (Fintype.card V) ≃ V` making `d ∘ e` monotone. -/
theorem eigenvalues₀_diagonal_rev (d : V → ℝ) (e : Fin (Fintype.card V) ≃ V)
    (hmono : Monotone (d ∘ e)) (i : Fin (Fintype.card V)) :
    (Matrix.isHermitian_diagonal_iff.mpr fun x ↦ star_trivial (d x)).eigenvalues₀ i.rev =
      d (e i) := by
  let D : Matrix V V ℝ := Matrix.diagonal d
  have hD : D.IsHermitian := Matrix.isHermitian_diagonal_iff.mpr fun x ↦ star_trivial (d x)
  let B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
    (EuclideanSpace.basisFun V ℝ).reindex (e.symm.trans Fin.revPerm)
  let μ : Fin (Fintype.card V) → ℝ := fun k ↦ d (e k.rev)
  have hμ : Antitone μ := fun a b hab ↦ hmono (Fin.rev_le_rev.mpr hab)
  have hS : (Matrix.toEuclideanLin D).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hD
  have hB : ∀ k, Matrix.toEuclideanLin D (B k) = μ k • B k := by
    intro k
    ext x
    simp only [B, μ, D, OrthonormalBasis.coe_reindex, Function.comp_apply, Equiv.symm_trans_apply,
      Equiv.symm_symm, Fin.revPerm_symm, Fin.revPerm_apply, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal, EuclideanSpace.basisFun_apply]
    by_cases hx : x = e k.rev
    · subst hx; simp
    · simp [hx]
  have heq : hD.eigenvalues₀ = μ := by
    simpa only [Matrix.IsHermitian.eigenvalues₀] using
      hS.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace B hμ hB
  simpa [μ] using congr_fun heq i.rev

/-- Characteristic polynomial of a `4 × 4` block-diagonal matrix made of two `2 × 2` blocks
on `{0, 1}` and `{2, 3}`. -/
theorem charpoly_fin_four_twoBlocks {R : Type*} [CommRing R]
    (a b c d p q r s : R) :
    let M : Matrix (Fin 4) (Fin 4) R := Matrix.of fun i j ↦
      match i.val, j.val with
      | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d
      | 2, 2 => p | 2, 3 => q | 3, 2 => r | 3, 3 => s
      | _, _ => 0
    M.charpoly =
      ((X - C a) * (X - C d) - C (b * c)) * ((X - C p) * (X - C s) - C (q * r)) := by
  intro M
  let e : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
    { toFun := fun i ↦ match i with
        | ⟨0, _⟩ => Sum.inl 0 | ⟨1, _⟩ => Sum.inl 1
        | ⟨2, _⟩ => Sum.inr 0 | ⟨3, _⟩ => Sum.inr 1
      invFun := fun x ↦ match x with
        | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inr 0 => 2 | Sum.inr 1 => 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by rcases x with i | i <;> fin_cases i <;> rfl }
  let M₁ : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦
    match i.val, j.val with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d | _, _ => 0
  let M₂ : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦
    match i.val, j.val with | 0, 0 => p | 0, 1 => q | 1, 0 => r | 1, 1 => s | _, _ => 0
  have hre : M.reindex e e = Matrix.fromBlocks M₁ 0 0 M₂ := by
    ext x y
    rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [e, M, M₁, M₂]
  have hcp : M.charpoly = M₁.charpoly * M₂.charpoly := by
    rw [← Matrix.charpoly_reindex e M, hre, Matrix.charpoly_fromBlocks_zero₁₂]
  rw [hcp]
  have h1 : M₁.charpoly = (X - C a) * (X - C d) - C (b * c) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp [M₁, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, map_mul]
  have h2 : M₂.charpoly = (X - C p) * (X - C s) - C (q * r) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp [M₂, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, map_mul]
  rw [h1, h2]

end IsometricSpectrum

/-! ### 2. Exact Spectral Lifting (`main.tex:117`, Jin–Loukas 2020) -/

namespace SymmetricWeightGraph

variable {V Vc : Type*} [Fintype V] [Fintype Vc]

omit [Fintype Vc] in
/-- The column-orthonormal lift matrix `Q_π : Matrix V Vc ℝ` sending each supernode `c ∈ Vc` to
the unit indicator vector `|fiber π c|^{-1/2} · 1_{fiber π c}`. -/
@[nolint defsWithUnderscore]
noncomputable def liftIsometry (π : V → Vc) : Matrix V Vc ℝ :=
  let _ := Classical.decEq Vc
  Matrix.of fun u c ↦ if π u = c then (Real.sqrt ((fiber π c).card : ℝ))⁻¹ else 0

omit [Fintype Vc] in
theorem liftIsometry_apply [DecidableEq Vc] (π : V → Vc) (u : V) (c : Vc) :
    liftIsometry π u c = if π u = c then (Real.sqrt ((fiber π c).card : ℝ))⁻¹ else 0 := by
  classical
  unfold liftIsometry
  simp only [Matrix.of_apply]
  congr!

omit [Fintype Vc] in
/-- For any surjective coarsening map `π : V → Vc`, `Q_πᵀ * Q_π = 1`. -/
theorem liftIsometry_transpose_mul [DecidableEq Vc] {π : V → Vc} (hπ : Function.Surjective π) :
    (liftIsometry π)ᵀ * liftIsometry π = 1 := by
  ext c₁ c₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, liftIsometry_apply]
  by_cases h : c₁ = c₂
  · subst h
    simp only [↓reduceIte]
    have hpos : (0 : ℝ) < ((fiber π c₁).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (fiber_nonempty_of_surjective hπ c₁))
    calc ∑ u : V, (if π u = c₁ then (Real.sqrt ((fiber π c₁).card : ℝ))⁻¹ else 0) *
            (if π u = c₁ then (Real.sqrt ((fiber π c₁).card : ℝ))⁻¹ else 0)
        = ∑ u : V, if π u = c₁ then ((Real.sqrt ((fiber π c₁).card : ℝ))⁻¹) ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            split_ifs <;> simp [sq]
      _ = ∑ u ∈ fiber π c₁, ((Real.sqrt ((fiber π c₁).card : ℝ))⁻¹) ^ 2 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext u; simp [mem_fiber]
      _ = ((fiber π c₁).card : ℝ) * (((fiber π c₁).card : ℝ)⁻¹) := by
            rw [Finset.sum_const, nsmul_eq_mul, inv_pow, Real.sq_sqrt hpos.le]
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) h
    · simp
    · simp
    · simp

/-- Exact factorization of the lifted normalized adjacency matrix:
`M(G.lift π) = Q_π * M(G.coarsen π) * Q_πᵀ`. -/
theorem normAdjMatrix_lift_eq (G : SymmetricWeightGraph V) {π : V → Vc} :
    (G.lift π).normAdjMatrix =
      liftIsometry π * (G.coarsen π).normAdjMatrix * (liftIsometry π)ᵀ := by
  classical
  ext u v
  rw [normAdjMatrix_apply, lift_weight, lift_weightedDegree, lift_weightedDegree,
    Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, liftIsometry_apply]
  have hsum₂ :
      ∑ c₂ : Vc, (∑ c₁ : Vc,
          (if π u = c₁ then (Real.sqrt ((fiber π c₁).card : ℝ))⁻¹ else 0) *
            (G.coarsen π).normAdjMatrix c₁ c₂) *
        (if π v = c₂ then (Real.sqrt ((fiber π c₂).card : ℝ))⁻¹ else 0) =
      (Real.sqrt ((fiber π (π u)).card : ℝ))⁻¹ *
        (G.coarsen π).normAdjMatrix (π u) (π v) *
        (Real.sqrt ((fiber π (π v)).card : ℝ))⁻¹ := by
    rw [Finset.sum_eq_single (π v)]
    · simp only [↓reduceIte]
      congr 1
      rw [Finset.sum_eq_single (π u)]
      · simp
      · intro c₁ _ hc₁; simp [Ne.symm hc₁]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro c₂ _ hc₂; simp [Ne.symm hc₂]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum₂, normAdjMatrix_apply]
  have hcu : (0 : ℝ) < ((fiber π (π u)).card : ℝ) := Nat.cast_pos.mpr (fiber_card_pos π u)
  have hcv : (0 : ℝ) < ((fiber π (π v)).card : ℝ) := Nat.cast_pos.mpr (fiber_card_pos π v)
  have hsu : Real.sqrt ((fiber π (π u)).card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hcu).ne'
  have hsv : Real.sqrt ((fiber π (π v)).card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hcv).ne'
  have hdu : 0 ≤ (G.coarsen π).weightedDegree (π u) := (G.coarsen π).weightedDegree_nonneg (π u)
  have hdv : 0 ≤ (G.coarsen π).weightedDegree (π v) := (G.coarsen π).weightedDegree_nonneg (π v)
  rw [Real.sqrt_div hdu, Real.sqrt_div hdv]
  by_cases hdu0 : Real.sqrt ((G.coarsen π).weightedDegree (π u)) = 0
  · simp [hdu0]
  · by_cases hdv0 : Real.sqrt ((G.coarsen π).weightedDegree (π v)) = 0
    · simp [hdv0]
    · have halg : ∀ (a b c d e : ℝ), a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
          (e / ((a * a) * (b * b))) / (c / a * (d / b)) = a⁻¹ * (e / (c * d)) * b⁻¹ := by
        intro a b c d e ha hb hc hd; field_simp
      have hmain := halg (Real.sqrt ((fiber π (π u)).card : ℝ))
        (Real.sqrt ((fiber π (π v)).card : ℝ))
        (Real.sqrt ((G.coarsen π).weightedDegree (π u)))
        (Real.sqrt ((G.coarsen π).weightedDegree (π v)))
        ((G.coarsen π).weight (π u) (π v)) hsu hsv hdu0 hdv0
      rwa [Real.mul_self_sqrt hcu.le, Real.mul_self_sqrt hcv.le] at hmain

/-- Exact characteristic polynomial factorization of the lifted normalized Laplacian
(`main.tex:117`, Jin–Loukas 2020):
`charpoly(ℒ(Ĝ)) = charpoly(ℒ(G_c)) * (X - 1)^(|V| - |V_c|)`. -/
theorem charpoly_normLaplacian_lift [DecidableEq V] [DecidableEq Vc]
    {G : SymmetricWeightGraph V} {π : V → Vc}
    (hpos : G.HasPosDegrees) (hπ : Function.Surjective π) :
    (G.lift π).normLaplacian.charpoly =
      (G.coarsen π).normLaplacian.charpoly *
        (X - 1 : ℝ[X]) ^ (Fintype.card V - Fintype.card Vc) := by
  rw [normLaplacian_eq_one_sub (lift_hasPosDegrees hpos),
    normLaplacian_eq_one_sub (coarsen_hasPosDegrees hpos hπ),
    normAdjMatrix_lift_eq,
    charpoly_one_sub_conj_isometry (liftIsometry_transpose_mul hπ)]

/-- Exact eigenvector lifting (`main.tex:117`, Jin–Loukas 2020): if `y` is an eigenvector of
`ℒ(G_c)` with eigenvalue `μ`, then `Q_π *ᵥ y` is an eigenvector of `ℒ(Ĝ)` with eigenvalue `μ`. -/
theorem normLaplacian_lift_mulVec_liftIsometry {G : SymmetricWeightGraph V} {π : V → Vc}
    (hpos : G.HasPosDegrees) (hπ : Function.Surjective π) {y : Vc → ℝ} {μ : ℝ}
    (hy : (G.coarsen π).normLaplacian *ᵥ y = μ • y) :
    (G.lift π).normLaplacian *ᵥ (liftIsometry π *ᵥ y) = μ • (liftIsometry π *ᵥ y) := by
  classical
  rw [normLaplacian_eq_one_sub (lift_hasPosDegrees hpos), normAdjMatrix_lift_eq,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc (liftIsometry π * (G.coarsen π).normAdjMatrix),
    liftIsometry_transpose_mul hπ, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  rw [normLaplacian_eq_one_sub (coarsen_hasPosDegrees hpos hπ), Matrix.sub_mulVec,
    Matrix.one_mulVec] at hy
  calc liftIsometry π *ᵥ y - liftIsometry π *ᵥ ((G.coarsen π).normAdjMatrix *ᵥ y)
      = liftIsometry π *ᵥ (y - (G.coarsen π).normAdjMatrix *ᵥ y) := (Matrix.mulVec_sub _ _ _).symm
    _ = liftIsometry π *ᵥ (μ • y) := by rw [hy]
    _ = μ • (liftIsometry π *ᵥ y) := Matrix.mulVec_smul _ _ _

/-- **Spectral inclusion property** (`main.tex:117`, citing Jin–Loukas 2020): every eigenvalue of
the normalized Laplacian of the coarsened graph `G.coarsen π` is also an eigenvalue of the
normalized Laplacian of its lift `G.lift π`. -/
theorem mem_range_normLapEigenvalue_lift_of_mem_coarsen {G : SymmetricWeightGraph V} {π : V → Vc}
    (hpos : G.HasPosDegrees) (hπ : Function.Surjective π) {μ : ℝ}
    (hμ : μ ∈ Set.range (G.coarsen π).normLapEigenvalue) :
    μ ∈ Set.range (G.lift π).normLapEigenvalue := by
  classical
  rw [mem_range_normLapEigenvalue_iff] at hμ ⊢
  obtain ⟨y, hy0, hy⟩ := hμ
  refine ⟨liftIsometry π *ᵥ y, ?_, normLaplacian_lift_mulVec_liftIsometry hpos hπ hy⟩
  intro h0
  apply hy0
  have h1 : (liftIsometry π)ᵀ *ᵥ (liftIsometry π *ᵥ y) = 0 := by rw [h0, Matrix.mulVec_zero]
  rwa [Matrix.mulVec_mulVec, liftIsometry_transpose_mul hπ, Matrix.one_mulVec] at h1

end SymmetricWeightGraph

/-! ### 3. Inner-Loop Edge-Work Identity (`main.tex:120`) -/

section EdgeWork

variable {V : Type*} [Fintype V]

/-- **Exact inner-loop work identity** (`main.tex:120`): summing the sparse-vector norm-computation
work `d_u + d_v` over all undirected edges `{u, v} ∈ E` of a finite simple graph `H` equals
`∑_{v ∈ V} d_v^2 = |V| · ⟨d^2⟩`. -/
theorem sum_edgeFinset_degree_add_eq_sum_sq_degree (H : SimpleGraph V) [DecidableRel H.Adj] :
    ∑ e ∈ H.edgeFinset,
        Sym2.lift ⟨fun u v ↦ H.degree u + H.degree v, fun _ _ ↦ add_comm _ _⟩ e =
      ∑ v : V, (H.degree v) ^ 2 := by
  classical
  have h2 :
      2 * ∑ e ∈ H.edgeFinset,
          Sym2.lift ⟨fun u v ↦ H.degree u + H.degree v, fun _ _ ↦ add_comm _ _⟩ e =
        2 * ∑ v : V, (H.degree v) ^ 2 := by
    have hdart :
        ∑ d : H.Dart, (H.degree d.fst + H.degree d.snd) =
          2 * ∑ e ∈ H.edgeFinset,
            Sym2.lift ⟨fun u v ↦ H.degree u + H.degree v, fun _ _ ↦ add_comm _ _⟩ e := by
      have hfib :
          ∑ d : H.Dart, (H.degree d.fst + H.degree d.snd) =
            ∑ e ∈ H.edgeFinset, ∑ d ∈ Finset.univ.filter (fun d : H.Dart ↦ d.edge = e),
              (H.degree d.fst + H.degree d.snd) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : H.Dart ↦ d.edge)]
        intro d _
        exact H.mem_edgeFinset.mpr d.edge_mem
      rw [hfib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      induction e using Sym2.ind with
      | _ u v =>
          have huv : H.Adj u v := H.mem_edgeFinset.mp he
          have hne : u ≠ v := huv.ne
          let d₁ : H.Dart := ⟨(u, v), huv⟩
          let d₂ : H.Dart := ⟨(v, u), huv.symm⟩
          have hd_ne : d₁ ≠ d₂ := by
            intro h
            exact hne (congrArg (fun d : H.Dart ↦ d.fst) h)
          have hset : Finset.univ.filter (fun d : H.Dart ↦ d.edge = s(u, v)) = {d₁, d₂} := by
            ext d
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            change s(d.fst, d.snd) = s(u, v) ↔ d = d₁ ∨ d = d₂
            rw [Sym2.eq_iff]
            constructor
            · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · left; cases d with | mk p hp => cases p; simp_all [d₁]
              · right; cases d with | mk p hp => cases p; simp_all [d₂]
            · rintro (rfl | rfl)
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩
          rw [hset, Finset.sum_pair hd_ne]
          simp [d₁, d₂, two_mul, add_comm]
    have hsum_darts :
        ∑ d : H.Dart, (H.degree d.fst + H.degree d.snd) = 2 * ∑ v : V, (H.degree v) ^ 2 := by
      rw [Finset.sum_add_distrib]
      have hsymm : ∑ d : H.Dart, H.degree d.snd = ∑ d : H.Dart, H.degree d.fst :=
        Fintype.sum_equiv (Equiv.ofBijective (fun d : H.Dart ↦ d.symm)
          ⟨fun _ _ h ↦ by simpa using congrArg SimpleGraph.Dart.symm h,
           fun d ↦ ⟨d.symm, by simp⟩⟩) _ _ fun _ ↦ rfl
      rw [hsymm, ← two_mul]
      congr 1
      have hfib :
          ∑ d : H.Dart, H.degree d.fst =
            ∑ v : V, ∑ d ∈ Finset.univ.filter (fun d : H.Dart ↦ d.fst = v), H.degree d.fst := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : H.Dart ↦ d.fst)]
        intro _ _; exact Finset.mem_univ _
      rw [hfib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hconst : ∑ d ∈ Finset.univ.filter (fun d : H.Dart ↦ d.fst = v), H.degree d.fst =
          (Finset.univ.filter (fun d : H.Dart ↦ d.fst = v)).card * H.degree v := by
        calc ∑ d ∈ Finset.univ.filter (fun d : H.Dart ↦ d.fst = v), H.degree d.fst
            = ∑ _d ∈ Finset.univ.filter (fun d : H.Dart ↦ d.fst = v), H.degree v :=
                Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
          _ = (Finset.univ.filter (fun d : H.Dart ↦ d.fst = v)).card * H.degree v := by
                rw [Finset.sum_const, smul_eq_mul]
      rw [hconst, sq]
      congr 1
      refine Finset.card_bij (fun d _ ↦ d.snd) ?_ ?_ ?_
      · intro d hd
        rw [SimpleGraph.mem_neighborFinset, ← (Finset.mem_filter.mp hd).2]
        exact d.adj
      · intro d₁ hd₁ d₂ hd₂ hEq
        have hf₁ := (Finset.mem_filter.mp hd₁).2
        have hf₂ := (Finset.mem_filter.mp hd₂).2
        cases d₁ with | mk p₁ hp₁ => cases d₂ with | mk p₂ hp₂ =>
        cases p₁; cases p₂; simp_all
      · intro w hw
        have hadj : H.Adj v w := (SimpleGraph.mem_neighborFinset H v w).mp hw
        exact ⟨⟨(v, w), hadj⟩, by simp, rfl⟩
    omega
  omega

end EdgeWork

end Papers.arxiv_2204_11757
