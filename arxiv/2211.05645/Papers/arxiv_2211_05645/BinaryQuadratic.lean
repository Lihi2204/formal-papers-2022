module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Julia Lindberg and Jose Israel Rodriguez, "Invariants of SDP exactness in quadratic programming",
arXiv:2211.05645 (v2), https://arxiv.org/abs/2211.05645. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05645.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Order.KrullDimension
import Mathlib.Tactic.FinCases

/-!
# SDP Exact Regions for Binary Quadratic Programs

This module formalizes Section 4.1 of Julia Lindberg and Jose Israel Rodriguez,
"Invariants of SDP exactness in quadratic programming" (`arXiv:2211.05645v2`), under standard
Lean axioms, including:

1. **BQP constraint system, varieties, and generator invariance (`\label{QBP}`, line 658)**:
   - `bqpSystem n` ($f_i(x) = x_i^2 - 1$), real variety $\{-1, +1\}^n \subseteq \mathbb{R}^n$ of
     cardinality $2^n$, complex variety $\{-1, +1\}^n \subseteq \mathbb{C}^n$, and
     zero-dimensionality of the top-degree component $\mathcal{V}_{\mathbb{C}}(x_1^2,\dots,x_n^2)$.
   - Coordinate-difference characterization of polynomials of total degree at most `2` vanishing on
     $\{-1, +1\}^n$, showing they lie in the $\mathbb{R}$-linear span of `bqpSystem n`, and
     resulting invariance of `sdpExactRegion` across all quadratic generator systems cutting out
     either the same real ideal (`sdpExactRegion_bqpSystem_eq_of_polyIdeal_eq`) or the same complex
     variety $\{-1, +1\}^n$ (`sdpExactRegion_bqpSystem_eq_of_complexVariety_eq`).
2. **Classification of the BQP SDP exact region (`\label{thm:qbp_exact}`)**:
   - Reduced Hessian `bqpHessian`, exactness characterizations
     `mem_spectrahedralShadow_bqpSystem_iff` and `mem_sdpExactRegion_bqpSystem_iff`, and diagonal
     independence `mem_sdpExactRegion_bqpSystem_iff_of_offDiag_eq`.
   - Nonemptiness and pairwise distinctness of all $2^n$ spectrahedral shadows
     (`spectrahedralShadow_bqpSystem_nonempty`, `spectrahedralShadow_bqpSystem_injOn`,
     `ncard_spectrahedralShadow_image_bqpSystem`).
   - Reduced coordinate space `BqpCoord n` of size `n * (n + 1) / 2`, reference spectrahedron
     `bqpRefSpectrahedron n`, diagonal sign-flip subgroup `bqpSignGroup n ≤ GL (BqpCoord n) ℝ`,
     group isomorphism `bqpSignGroup n ≃* (Fin n → Multiplicative (ZMod 2))` for all `n : ℕ`,
     linear equivalence `spectrahedralShadow_bqpSystem_eq_image`, and reduced-space orbit
     decomposition `bqpToCoord_image_sdpExactRegion`.
3. **Two-variable example (`n = 2`, Section 4.1)**: explicit $2 \times 2$ Hessians at
   $(\pm 1, \pm 1)$, explicit $3 \times 3$ diagonal sign-flip group `bqpSignGroupFinThree` and
   isomorphism `bqpSignGroupFinThreeEquiv`, and off-diagonal sign-flip invariance
   `posDef_finTwo_neg_offDiag_iff`.

## Main declarations

- `Papers.«arxiv-2211.05645».bqpSystem`,
  `Papers.«arxiv-2211.05645».mem_realVariety_bqpSystem_iff`,
  `Papers.«arxiv-2211.05645».ncard_realVariety_bqpSystem`,
  `Papers.«arxiv-2211.05645».complexVariety_bqpSystem`,
  `Papers.«arxiv-2211.05645».complexVarietyDim_bqpSystem_topDegree`.
- `Papers.«arxiv-2211.05645».eq_sum_bqpSystem_of_totalDegree_le_two_of_eval_eq_zero`,
  `Papers.«arxiv-2211.05645».mem_span_bqpSystem_of_totalDegree_le_two_of_eval_eq_zero`,
  `Papers.«arxiv-2211.05645».sdpExactRegion_bqpSystem_eq_of_polyIdeal_eq`,
  `Papers.«arxiv-2211.05645».sdpExactRegion_bqpSystem_eq_of_complexVariety_eq`.
- `Papers.«arxiv-2211.05645».bqpHessian`,
  `Papers.«arxiv-2211.05645».mem_spectrahedralShadow_bqpSystem_iff`,
  `Papers.«arxiv-2211.05645».mem_sdpExactRegion_bqpSystem_iff`,
  `Papers.«arxiv-2211.05645».mem_sdpExactRegion_bqpSystem_iff_of_offDiag_eq`,
  `Papers.«arxiv-2211.05645».spectrahedralShadow_bqpSystem_nonempty`,
  `Papers.«arxiv-2211.05645».ncard_spectrahedralShadow_image_bqpSystem`.
- `Papers.«arxiv-2211.05645».BqpCoord`, `Papers.«arxiv-2211.05645».card_bqpCoord`,
  `Papers.«arxiv-2211.05645».bqpRefSpectrahedron`, `Papers.«arxiv-2211.05645».bqpActPair`,
  `Papers.«arxiv-2211.05645».spectrahedralShadow_bqpSystem_eq_image`,
  `Papers.«arxiv-2211.05645».bqpSignGroup`, `Papers.«arxiv-2211.05645».bqpSignGroupEquiv`,
  `Papers.«arxiv-2211.05645».bqpToCoord_image_sdpExactRegion`.
- `Papers.«arxiv-2211.05645».bqpHessian_finTwo_one_one`,
  `Papers.«arxiv-2211.05645».bqpHessian_finTwo_negOne_one`,
  `Papers.«arxiv-2211.05645».bqpHessian_finTwo_negOne_negOne`,
  `Papers.«arxiv-2211.05645».bqpHessian_finTwo_one_negOne`,
  `Papers.«arxiv-2211.05645».bqpSignGroupFinThree`,
  `Papers.«arxiv-2211.05645».bqpSignGroupFinThreeEquiv`,
  `Papers.«arxiv-2211.05645».posDef_finTwo_neg_offDiag_iff`.

## Source correspondence

Compiled source: `arXiv:2211.05645v2` (`revision1-arxiv.tex`):
- `\label{QBP}` and generator-invariance remark (Section 4.1, lines 651–658): `bqpSystem`,
  `mem_realVariety_bqpSystem_iff`, `complexVariety_bqpSystem`,
  `mem_span_bqpSystem_of_totalDegree_le_two_of_eval_eq_zero`,
  `sdpExactRegion_bqpSystem_eq_of_polyIdeal_eq`,
  `sdpExactRegion_bqpSystem_eq_of_complexVariety_eq`.
- `\label{thm:qbp_exact}`, `\label{H_QBP}` (Section 4.1, lines 660–689): `bqpHessian`,
  `mem_spectrahedralShadow_bqpSystem_iff`, `mem_sdpExactRegion_bqpSystem_iff`,
  `spectrahedralShadow_bqpSystem_nonempty`, `ncard_spectrahedralShadow_image_bqpSystem`,
  `BqpCoord`, `card_bqpCoord`, `bqpRefSpectrahedron`, `bqpSignMap`, `bqpSignGroup`,
  `bqpSignGroupEquiv`, `spectrahedralShadow_bqpSystem_eq_image`, `bqpToCoord_image_sdpExactRegion`.
- Section 4.1 `n = 2` example (lines 698–737): `mem_sdpExactRegion_bqpSystem_iff_of_offDiag_eq`,
  `bqpHessian_finTwo_one_one`, `bqpHessian_finTwo_negOne_one`, `bqpHessian_finTwo_negOne_negOne`,
  `bqpHessian_finTwo_one_negOne`, `bqpSignGroupFinThree`, `bqpSignGroupFinThreeEquiv`,
  `posDef_finTwo_neg_offDiag_iff`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2211_05645

/-! ### BQP polynomial system, variety, and Lagrangian Hessian -/

section BqpSystem

/-- The binary quadratic program constraint system $f_i(x) = x_i^2 - 1$ for
$i \in \mathrm{Fin}\,n$. -/
noncomputable def bqpSystem (n : ℕ) : Fin n → MvPolynomial (Fin n) ℝ :=
  fun i ↦ MvPolynomial.X i ^ 2 - 1

/-- Definitional formula for `bqpSystem`. -/
lemma bqpSystem_def (n : ℕ) :
    bqpSystem n = fun i ↦ MvPolynomial.X i ^ 2 - 1 := (rfl)

/-- Coordinate formula for `bqpSystem`. -/
@[simp] lemma bqpSystem_apply (n : ℕ) (i : Fin n) :
    bqpSystem n i = MvPolynomial.X i ^ 2 - 1 := (rfl)

/-- Each constraint `bqpSystem n i` written in canonical `quadPoly` form. -/
theorem bqpSystem_eq_quadPoly (n : ℕ) (i : Fin n) :
    bqpSystem n i = quadPoly (Matrix.SymmFrobenius.symmSingle i i).toMatrix 0 (-1) := by
  rw [bqpSystem_apply, quadPoly_def]
  simp only [Pi.zero_apply, mul_zero, map_zero, zero_mul, Finset.sum_const_zero, add_zero,
    Matrix.SymmFrobenius.toMatrix_symmSingle_self, Matrix.single_apply, map_neg, map_one]
  have hsum :
      ∑ k : Fin n, ∑ l : Fin n,
        MvPolynomial.C (if i = k ∧ i = l then (1 : ℝ) else 0) *
          MvPolynomial.X k * MvPolynomial.X l = MvPolynomial.X i ^ 2 := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp [sq]
      · intro l _ hli; simp [Ne.symm hli]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · intro k _ hki
      exact Finset.sum_eq_zero fun l _ ↦ by simp [Ne.symm hki]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hsum, sub_eq_add_neg]

/-- The quadratic matrix of `bqpSystem n i` is the diagonal unit `symmSingle i i`. -/
theorem quadMatrix_bqpSystem (n : ℕ) (i : Fin n) :
    quadMatrix (bqpSystem n i) = Matrix.SymmFrobenius.symmSingle i i := by
  rw [bqpSystem_eq_quadPoly, quadMatrix_quadPoly]

/-- Every constraint `bqpSystem n i` has zero linear term. -/
theorem quadLinear_bqpSystem (n : ℕ) (i : Fin n) :
    quadLinear (bqpSystem n i) = 0 := by
  rw [bqpSystem_eq_quadPoly, quadLinear_quadPoly]

/-- Every constraint `bqpSystem n i` has constant term `-1`. -/
theorem quadConst_bqpSystem (n : ℕ) (i : Fin n) :
    quadConst (bqpSystem n i) = -1 := by
  rw [bqpSystem_eq_quadPoly, quadConst_quadPoly]

/-- Every constraint `bqpSystem n i` has total degree at most `2`. -/
theorem totalDegree_bqpSystem_le (n : ℕ) (i : Fin n) :
    (bqpSystem n i).totalDegree ≤ 2 := by
  rw [bqpSystem_eq_quadPoly]
  exact totalDegree_quadPoly_le _ _ _

/-- The degree-two homogeneous component of `bqpSystem n i` is $X_i^2$. -/
theorem homogeneousComponent_two_bqpSystem (n : ℕ) (i : Fin n) :
    MvPolynomial.homogeneousComponent 2 (bqpSystem n i) = MvPolynomial.X i ^ 2 := by
  rw [homogeneousComponent_two_eq_quadPoly, quadMatrix_bqpSystem]
  have h0 : (bqpSystem n i + 1 : MvPolynomial (Fin n) ℝ) = MvPolynomial.X i ^ 2 := by
    rw [bqpSystem_apply]; ring
  rw [← h0, bqpSystem_eq_quadPoly, quadPoly_def, quadPoly_def]
  simp

/-- The real variety of `bqpSystem n` is $\{-1, +1\}^n$. -/
theorem mem_realVariety_bqpSystem_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ realVariety (bqpSystem n) ↔ ∀ i : Fin n, x i = 1 ∨ x i = -1 := by
  simp only [mem_realVariety_iff, bqpSystem_apply, map_sub, map_pow, MvPolynomial.eval_X,
    map_one, sub_eq_zero, sq_eq_one_iff]

/-- Every coordinate of a point in `realVariety (bqpSystem n)` is nonzero. -/
lemma realVariety_bqpSystem_ne_zero {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ realVariety (bqpSystem n)) (i : Fin n) : x i ≠ 0 := by
  rcases mem_realVariety_bqpSystem_iff.mp hx i with h | h <;> simp [h]

/-- Every coordinate of a point in `realVariety (bqpSystem n)` squares to `1`. -/
lemma realVariety_bqpSystem_mul_self {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ realVariety (bqpSystem n)) (i : Fin n) : x i * x i = 1 := by
  rcases mem_realVariety_bqpSystem_iff.mp hx i with h | h <;> simp [h]

/-- On `realVariety (bqpSystem n)`, `1 / x i = x i`. -/
lemma realVariety_bqpSystem_one_div {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ realVariety (bqpSystem n)) (i : Fin n) : 1 / x i = x i := by
  rcases mem_realVariety_bqpSystem_iff.mp hx i with h | h <;> simp [h]

/-- Equivalence between `realVariety (bqpSystem n)` and `Fin n → Bool`. -/
noncomputable def realVarietyBqpSystemEquiv (n : ℕ) :
    realVariety (bqpSystem n) ≃ (Fin n → Bool) where
  toFun x i := decide (x.1 i = 1)
  invFun b := ⟨fun i ↦ if b i then 1 else -1, mem_realVariety_bqpSystem_iff.mpr fun i ↦ by
    cases b i <;> simp⟩
  left_inv x := Subtype.ext <| funext fun i ↦ by
    rcases mem_realVariety_bqpSystem_iff.mp x.2 i with h | h <;> norm_num [h]
  right_inv b := funext fun i ↦ by rcases Bool.dichotomy (b i) with h | h <;> norm_num [h]

/-- Coordinate evaluation of `realVarietyBqpSystemEquiv`. -/
@[simp] lemma realVarietyBqpSystemEquiv_apply {n : ℕ} (x : realVariety (bqpSystem n)) (i : Fin n) :
    realVarietyBqpSystemEquiv n x i = decide (x.1 i = 1) := (rfl)

/-- Coordinate evaluation of `(realVarietyBqpSystemEquiv n).symm`. -/
@[simp] lemma realVarietyBqpSystemEquiv_symm_apply {n : ℕ} (b : Fin n → Bool) (i : Fin n) :
    ((realVarietyBqpSystemEquiv n).symm b).1 i = if b i then 1 else -1 := (rfl)

/-- `realVariety (bqpSystem n)` is finite. -/
theorem finite_realVariety_bqpSystem (n : ℕ) : (realVariety (bqpSystem n)).Finite := by
  rw [← Set.finite_coe_iff]
  exact Finite.of_equiv (Fin n → Bool) (realVarietyBqpSystemEquiv n).symm

/-- Canonical `Fintype` instance on `realVariety (bqpSystem n)`. -/
noncomputable instance instFintypeRealVarietyBqpSystem (n : ℕ) :
    Fintype (realVariety (bqpSystem n)) :=
  Fintype.ofEquiv (Fin n → Bool) (realVarietyBqpSystemEquiv n).symm

/-- The real variety `realVariety (bqpSystem n)` has `Fintype.card` equal to $2^n$. -/
theorem card_realVariety_bqpSystem (n : ℕ) [Fintype (realVariety (bqpSystem n))] :
    Fintype.card (realVariety (bqpSystem n)) = 2 ^ n := by
  rw [Fintype.card_congr (realVarietyBqpSystemEquiv n), Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

/-- The real variety `realVariety (bqpSystem n)` has `Set.ncard` equal to $2^n$. -/
theorem ncard_realVariety_bqpSystem (n : ℕ) :
    (realVariety (bqpSystem n)).ncard = 2 ^ n := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (realVarietyBqpSystemEquiv n)]
  simp

/-- Membership in `complexVariety (bqpSystem n)` characterizes
$\{-1, +1\}^n \subseteq \mathbb{C}^n$. -/
theorem mem_complexVariety_bqpSystem_iff {n : ℕ} {z : Fin n → ℂ} :
    z ∈ complexVariety (bqpSystem n) ↔ ∀ i : Fin n, z i = 1 ∨ z i = -1 := by
  simp only [mem_complexVariety_iff, bqpSystem_apply, map_sub, map_pow, MvPolynomial.aeval_X,
    map_one, sub_eq_zero, sq_eq_one_iff]

/-- The complex variety of `bqpSystem n` is $\{-1, +1\}^n \subseteq \mathbb{C}^n$. -/
theorem complexVariety_bqpSystem (n : ℕ) :
    complexVariety (bqpSystem n) = { z : Fin n → ℂ | ∀ i : Fin n, z i = 1 ∨ z i = -1 } := by
  ext z
  exact mem_complexVariety_bqpSystem_iff

/-- The complex variety of the degree-two homogeneous components of `bqpSystem n` is `{0}`. -/
theorem complexVariety_bqpSystem_topDegree (n : ℕ) :
    complexVariety (fun i ↦ MvPolynomial.homogeneousComponent 2 (bqpSystem n i)) = {0} := by
  ext x
  simp only [mem_complexVariety_iff, homogeneousComponent_two_bqpSystem, map_pow,
    MvPolynomial.aeval_X, pow_eq_zero_iff (by decide : 2 ≠ 0), Set.mem_singleton_iff, funext_iff,
    Pi.zero_apply]

/-- The complex variety of the degree-two homogeneous components of `bqpSystem n` has affine
Zariski Krull dimension `0`. -/
theorem complexVarietyDim_bqpSystem_topDegree (n : ℕ) :
    complexVarietyDim (fun i ↦ MvPolynomial.homogeneousComponent 2 (bqpSystem n i)) =
      (0 : WithBot ℕ∞) := by
  rw [complexVarietyDim_def, complexVariety_bqpSystem_topDegree]
  let _ : TopologicalSpace ({0} : Set (Fin n → ℂ)) :=
    @instTopologicalSpaceSubtype _ _ (AlgebraicGeometry.affineZariskiTopology ℂ (Fin n))
  have hsing : Subsingleton ({0} : Set (Fin n → ℂ)) :=
    ⟨fun a b ↦ Subtype.ext ((Set.mem_singleton_iff.mp a.2).trans
      (Set.mem_singleton_iff.mp b.2).symm)⟩
  have hirr : IsIrreducible (Set.univ : Set ({0} : Set (Fin n → ℂ))) :=
    ⟨⟨⟨0, Set.mem_singleton 0⟩, Set.mem_univ _⟩, fun u v _ _ hu hv ↦ by
      obtain ⟨a, _, ha⟩ := hu; obtain ⟨b, _, hb⟩ := hv
      exact ⟨a, Set.mem_univ a, ha, Subsingleton.elim a b ▸ hb⟩⟩
  have hne : Nonempty (TopologicalSpace.IrreducibleCloseds ({0} : Set (Fin n → ℂ))) :=
    ⟨⟨Set.univ, hirr, isClosed_univ⟩⟩
  have hsub : Subsingleton (TopologicalSpace.IrreducibleCloseds ({0} : Set (Fin n → ℂ))) :=
    ⟨fun Z W ↦ TopologicalSpace.IrreducibleCloseds.ext
      ((Z.isIrreducible.nonempty.eq_univ).trans W.isIrreducible.nonempty.eq_univ.symm)⟩
  exact Order.krullDim_eq_zero

private lemma univ_erase_eq_filter {n : ℕ} (i : Fin n) :
    Finset.univ.erase i = Finset.univ.filter (· ≠ i) := by
  ext k; simp

/-- The reduced BQP Lagrangian Hessian $H(x) \in \mathrm{Sym}_n(\mathbb{R})$ at
$x \in \mathbb{R}^n$: diagonal entry $(i, i)$ is
$-\frac{1}{x_i}(c_i + \sum_{k \ne i} C_{ik} x_k)$ and off-diagonal entry $(i, j)$ ($i \ne j$)
is $C_{ij}$. -/
noncomputable def bqpHessian {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then -(1 / x i) * (c i + ∑ k ∈ Finset.univ.filter (· ≠ i), C.toMatrix i k * x k)
    else C.toMatrix i j

/-- Definitional formula for `bqpHessian`. -/
lemma bqpHessian_def {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    (x : Fin n → ℝ) :
    bqpHessian C c x =
      Matrix.of fun i j ↦
        if i = j then -(1 / x i) * (c i + ∑ k ∈ Finset.univ.filter (· ≠ i), C.toMatrix i k * x k)
        else C.toMatrix i j := (rfl)

/-- Diagonal entry formula for `bqpHessian`. -/
@[simp] lemma bqpHessian_apply_diag {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    bqpHessian C c x i i =
      -(1 / x i) * (c i + ∑ k ∈ Finset.univ.filter (· ≠ i), C.toMatrix i k * x k) := by
  simp [bqpHessian_def]

/-- Off-diagonal entry formula for `bqpHessian`. -/
@[simp] lemma bqpHessian_apply_ne {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    (x : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    bqpHessian C c x i j = C.toMatrix i j := by
  simp [bqpHessian_def, hij]

/-- `bqpHessian C c x` is a symmetric matrix. -/
theorem isSymm_bqpHessian {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    (x : Fin n → ℝ) : (bqpHessian C c x).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, bqpHessian_def, Matrix.of_apply, Matrix.of_apply]
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij, Ne.symm hij, C.toMatrix_apply_comm]

/-- `bqpHessian C c x` depends only on the off-diagonal entries of `C`. -/
theorem bqpHessian_eq_of_offDiag_eq {n : ℕ} {C₁ C₂ : Matrix.SymmFrobenius (Fin n)}
    (h : ∀ i j : Fin n, i ≠ j → C₁.toMatrix i j = C₂.toMatrix i j)
    (c : Fin n → ℝ) (x : Fin n → ℝ) :
    bqpHessian C₁ c x = bqpHessian C₂ c x := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [bqpHessian_apply_diag]
    congr 2
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [h i k (Finset.mem_filter.mp hk).2.symm]
  · simp only [bqpHessian_apply_ne C₁ c x hij, bqpHessian_apply_ne C₂ c x hij, h i j hij]

private lemma lagrangianHessian_bqpSystem_apply {n : ℕ} (C : Matrix.SymmFrobenius (Fin n))
    (lam : Fin n → ℝ) (i j : Fin n) :
    lagrangianHessian (bqpSystem n) C lam i j =
      if i = j then C.toMatrix i i - lam i else C.toMatrix i j := by
  rw [lagrangianHessian_apply]
  simp only [quadMatrix_bqpSystem, Matrix.SymmFrobenius.toMatrix_symmSingle_self,
    Matrix.single_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right hij, sub_eq_self]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with h
    · exact (hij (h.1.symm.trans h.2)).elim
    · simp

/-- For $x \in \{-1, +1\}^n$, `(C, c)` belongs to `spectrahedralShadow (bqpSystem n) x` if and
only if the reduced Hessian `bqpHessian C c x` is positive definite. -/
theorem mem_spectrahedralShadow_bqpSystem_iff {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ realVariety (bqpSystem n)) {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ} :
    (C, c) ∈ spectrahedralShadow (bqpSystem n) x ↔ (bqpHessian C c x).PosDef := by
  rw [mem_spectrahedralShadow_iff]
  refine ⟨fun ⟨_, lam, hpos, hstat⟩ ↦ ?_, fun hpos ↦ ?_⟩
  · have hH : lagrangianHessian (bqpSystem n) C lam = bqpHessian C c x := by
      ext i j
      rw [lagrangianHessian_bqpSystem_apply]
      by_cases hij : i = j
      · subst hij
        simp only [ite_true, bqpHessian_apply_diag]
        have hi := congrFun hstat i
        simp only [Pi.add_apply, quadLinear_bqpSystem, smul_zero, Finset.sum_const_zero,
          sub_zero, Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
        have hmul :
            ∑ k : Fin n, lagrangianHessian (bqpSystem n) C lam i k * x k =
              (C.toMatrix i i - lam i) * x i +
                ∑ k ∈ Finset.univ.filter (· ≠ i), C.toMatrix i k * x k := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            lagrangianHessian_bqpSystem_apply, univ_erase_eq_filter]
          simp only [ite_true]
          congr 1
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [lagrangianHessian_bqpSystem_apply,
            ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.mem_filter.mp hk).2]
        rw [hmul] at hi
        have hx0 := realVariety_bqpSystem_ne_zero hx i
        have hdiag : (C.toMatrix i i - lam i) * x i =
            -(c i + ∑ k ∈ Finset.univ.filter (· ≠ i), C.toMatrix i k * x k) := by linarith
        calc C.toMatrix i i - lam i
          _ = (1 / x i) * ((C.toMatrix i i - lam i) * x i) := by field_simp [hx0]
          _ = -(1 / x i) * (c i + ∑ k ∈ Finset.univ.filter (· ≠ i), C.toMatrix i k * x k) := by
              rw [hdiag]; ring
      · simp [hij]
    rwa [← hH]
  · let lam : Fin n → ℝ := fun i ↦
      C.toMatrix i i + (1 / x i) * (c i + ∑ k ∈ Finset.univ.filter (· ≠ i), C.toMatrix i k * x k)
    refine ⟨hx, lam, ?_, ?_⟩
    · have hH : lagrangianHessian (bqpSystem n) C lam = bqpHessian C c x := by
        ext i j
        rw [lagrangianHessian_bqpSystem_apply]
        by_cases hij : i = j
        · subst hij
          simp only [ite_true, bqpHessian_apply_diag, lam]
          ring
        · simp [hij]
      rwa [hH]
    · ext i
      simp only [Pi.add_apply, quadLinear_bqpSystem, smul_zero, Finset.sum_const_zero,
        sub_zero, Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        lagrangianHessian_bqpSystem_apply, univ_erase_eq_filter]
      simp only [ite_true]
      have hrest :
          ∑ k ∈ Finset.univ.filter (· ≠ i), lagrangianHessian (bqpSystem n) C lam i k * x k =
            ∑ k ∈ Finset.univ.filter (· ≠ i), C.toMatrix i k * x k :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [lagrangianHessian_bqpSystem_apply,
            ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.mem_filter.mp hk).2]
      rw [hrest]
      have hx0 := realVariety_bqpSystem_ne_zero hx i
      dsimp [lam]
      field_simp [hx0]
      ring

/-- `(C, c)` lies in the BQP SDP exact region `sdpExactRegion (bqpSystem n)` if and only if
`bqpHessian C c x` is positive definite for some $x \in \{-1, +1\}^n$. -/
theorem mem_sdpExactRegion_bqpSystem_iff {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)}
    {c : Fin n → ℝ} :
    (C, c) ∈ sdpExactRegion (bqpSystem n) ↔
      ∃ x ∈ realVariety (bqpSystem n), (bqpHessian C c x).PosDef := by
  rw [sdpExactRegion_eq_iUnion_spectrahedralShadow]
  simp only [Set.mem_iUnion, exists_prop]
  exact exists_congr fun x ↦ and_congr_right fun hx ↦ mem_spectrahedralShadow_bqpSystem_iff hx

/-- Membership in `sdpExactRegion (bqpSystem n)` is independent of the diagonal entries of `C`. -/
theorem mem_sdpExactRegion_bqpSystem_iff_of_offDiag_eq {n : ℕ}
    {C₁ C₂ : Matrix.SymmFrobenius (Fin n)}
    (h : ∀ i j : Fin n, i ≠ j → C₁.toMatrix i j = C₂.toMatrix i j) (c : Fin n → ℝ) :
    (C₁, c) ∈ sdpExactRegion (bqpSystem n) ↔ (C₂, c) ∈ sdpExactRegion (bqpSystem n) := by
  simp only [mem_sdpExactRegion_bqpSystem_iff]
  exact exists_congr fun x ↦ and_congr_right fun _ ↦ by
    rw [bqpHessian_eq_of_offDiag_eq h c x]

/-- For every $x \in \{-1, +1\}^n$, the reduced Hessian `bqpHessian 0 (-x) x` is the identity
matrix. -/
theorem bqpHessian_zero_neg_self {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ realVariety (bqpSystem n)) :
    bqpHessian (0 : Matrix.SymmFrobenius (Fin n)) (-x) x = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [bqpHessian_apply_diag, Matrix.one_apply_eq, realVariety_bqpSystem_one_div hx i]
    simp only [Pi.neg_apply, map_zero, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero, neg_mul, mul_neg, neg_neg, realVariety_bqpSystem_mul_self hx i]
  · simp [bqpHessian_apply_ne _ _ _ hij, Matrix.one_apply_ne hij]

/-- Every spectrahedral shadow `spectrahedralShadow (bqpSystem n) x` for $x \in \{-1, +1\}^n$ is
nonempty. -/
theorem spectrahedralShadow_bqpSystem_nonempty {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ realVariety (bqpSystem n)) :
    (spectrahedralShadow (bqpSystem n) x).Nonempty := by
  refine ⟨(0, -x), (mem_spectrahedralShadow_bqpSystem_iff hx).mpr ?_⟩
  rw [bqpHessian_zero_neg_self hx]
  exact Matrix.PosDef.one

/-- Distinct points of `realVariety (bqpSystem n)` determine distinct spectrahedral shadows. -/
theorem spectrahedralShadow_bqpSystem_injOn (n : ℕ) :
    Set.InjOn (spectrahedralShadow (bqpSystem n)) (realVariety (bqpSystem n)) := by
  intro x hx y hy hxy_eq
  by_contra hne
  have hdisj := spectrahedralShadow_disjoint (totalDegree_bqpSystem_le n) hne
  rw [hxy_eq, disjoint_self] at hdisj
  obtain ⟨p, hp⟩ := spectrahedralShadow_bqpSystem_nonempty hy
  rw [hdisj] at hp
  exact Set.notMem_empty p hp

/-- The family of spectrahedral shadows $\{S_x : x \in \{-1, +1\}^n\}$ consists of exactly $2^n$
distinct nonempty spectrahedra. -/
theorem ncard_spectrahedralShadow_image_bqpSystem (n : ℕ) :
    (spectrahedralShadow (bqpSystem n) '' realVariety (bqpSystem n)).ncard = 2 ^ n := by
  rw [(spectrahedralShadow_bqpSystem_injOn n).ncard_image, ncard_realVariety_bqpSystem]

private def singleFlipVec {n : ℕ} (k : Fin n) : Fin n → ℝ :=
  fun i ↦ if i = k then -1 else 1

private lemma singleFlipVec_mem_realVariety {n : ℕ} (k : Fin n) :
    singleFlipVec k ∈ realVariety (bqpSystem n) := by
  rw [mem_realVariety_bqpSystem_iff]
  intro i
  dsimp [singleFlipVec]
  split_ifs <;> simp

private lemma mul_singleFlipVec_mem_realVariety {n : ℕ} (j k : Fin n) :
    (fun i ↦ singleFlipVec j i * singleFlipVec k i) ∈ realVariety (bqpSystem n) := by
  rw [mem_realVariety_bqpSystem_iff]
  intro i
  dsimp [singleFlipVec]
  split_ifs <;> norm_num

private lemma sum_sum_ite_pair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j k : Fin n) :
    (∑ i : Fin n, ∑ l : Fin n, if i = j ∧ l = k then A i l else 0) = A j k := by
  have h1 : ∀ i : Fin n,
      (∑ l : Fin n, if i = j ∧ l = k then A i l else 0) = if i = j then A j k else 0 :=
    fun i ↦ by by_cases hij : i = j <;> simp [hij]
  simp [h1]

private lemma singleFlipVec_lin_diff {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (i : Fin n) :
    (1 : ℝ) - singleFlipVec k i - singleFlipVec j i +
      singleFlipVec j i * singleFlipVec k i = 0 := by
  dsimp [singleFlipVec]
  split_ifs with hik hij
  · exact (hjk (hij.symm.trans hik)).elim
  · ring
  · ring
  · ring

private lemma singleFlipVec_quad_diff {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (i l : Fin n) :
    (1 : ℝ) - singleFlipVec k i * singleFlipVec k l -
      singleFlipVec j i * singleFlipVec j l +
      singleFlipVec j i * singleFlipVec k i *
        (singleFlipVec j l * singleFlipVec k l) =
    (if i = j ∧ l = k then 4 else 0) + (if i = k ∧ l = j then 4 else 0) := by
  have hfac :
      (1 : ℝ) - singleFlipVec k i * singleFlipVec k l - singleFlipVec j i * singleFlipVec j l +
        singleFlipVec j i * singleFlipVec k i * (singleFlipVec j l * singleFlipVec k l) =
      (1 - singleFlipVec j i * singleFlipVec j l) *
        (1 - singleFlipVec k i * singleFlipVec k l) := by ring
  have hj_term : 1 - singleFlipVec j i * singleFlipVec j l =
      if (i = j ∧ l ≠ j) ∨ (i ≠ j ∧ l = j) then 2 else 0 := by
    dsimp [singleFlipVec]; split_ifs <;> simp_all <;> norm_num
  have hk_term : 1 - singleFlipVec k i * singleFlipVec k l =
      if (i = k ∧ l ≠ k) ∨ (i ≠ k ∧ l = k) then 2 else 0 := by
    dsimp [singleFlipVec]; split_ifs <;> simp_all <;> norm_num
  rw [hfac, hj_term, hk_term]
  by_cases h1 : i = j ∧ l = k
  · rcases h1 with ⟨rfl, rfl⟩; simp [hjk, Ne.symm hjk]; norm_num
  · by_cases h2 : i = k ∧ l = j
    · rcases h2 with ⟨rfl, rfl⟩; simp [hjk, Ne.symm hjk]; norm_num
    · rw [ite_eq_right h1, ite_eq_right h2, add_zero]
      split_ifs with ha hb
      · rcases ha with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> rcases hb with ⟨hik, hlk⟩ | ⟨hik, hlk⟩
        · exact (hjk hik).elim
        · exact (h1 ⟨rfl, hlk⟩).elim
        · exact (h2 ⟨hik, rfl⟩).elim
        · exact (hjk hlk).elim
      all_goals ring

private lemma quadPoly_eq_zero_of_zero_diag_of_eval_bqp_eq_zero {n : ℕ}
    {A : Matrix.SymmFrobenius (Fin n)} {a : Fin n → ℝ} {α : ℝ}
    (hdiag : ∀ i : Fin n, A.toMatrix i i = 0)
    (hvan : ∀ x ∈ realVariety (bqpSystem n),
      MvPolynomial.eval x (quadPoly A.toMatrix a α) = 0) :
    quadPoly A.toMatrix a α = 0 := by
  have h1mem : (fun _ : Fin n ↦ (1 : ℝ)) ∈ realVariety (bqpSystem n) :=
    mem_realVariety_bqpSystem_iff.mpr fun _ ↦ Or.inl rfl
  have hA : A = 0 := by
    ext j k
    rw [map_zero, Matrix.zero_apply]
    by_cases hjk : j = k
    · subst hjk; exact hdiag j
    · have he1 := hvan _ h1mem
      have hej := hvan _ (singleFlipVec_mem_realVariety j)
      have hek := hvan _ (singleFlipVec_mem_realVariety k)
      have hejk := hvan _ (mul_singleFlipVec_mem_realVariety j k)
      simp only [quadPoly_eval, dotProduct, Matrix.mulVec, Finset.mul_sum] at he1 hej hek hejk
      have hdiff :
          (∑ i : Fin n, ∑ l : Fin n,
            A.toMatrix i l * (1 - singleFlipVec k i * singleFlipVec k l -
              singleFlipVec j i * singleFlipVec j l +
              singleFlipVec j i * singleFlipVec k i *
                (singleFlipVec j l * singleFlipVec k l))) +
          2 * ∑ i : Fin n, a i * (1 - singleFlipVec k i - singleFlipVec j i +
            singleFlipVec j i * singleFlipVec k i) = 0 := by
        have hq :
            (∑ i : Fin n, ∑ l : Fin n, (1 : ℝ) * (A.toMatrix i l * 1)) -
            (∑ i : Fin n, ∑ l : Fin n, singleFlipVec k i * (A.toMatrix i l * singleFlipVec k l)) -
            (∑ i : Fin n, ∑ l : Fin n, singleFlipVec j i * (A.toMatrix i l * singleFlipVec j l)) +
            (∑ i : Fin n, ∑ l : Fin n,
              (singleFlipVec j i * singleFlipVec k i) *
                (A.toMatrix i l * (singleFlipVec j l * singleFlipVec k l))) =
            ∑ i : Fin n, ∑ l : Fin n,
              A.toMatrix i l * (1 - singleFlipVec k i * singleFlipVec k l -
                singleFlipVec j i * singleFlipVec j l +
                singleFlipVec j i * singleFlipVec k i *
                  (singleFlipVec j l * singleFlipVec k l)) := by
          simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
        have hl :
            (∑ i : Fin n, 2 * (a i * (1 : ℝ))) - (∑ i : Fin n, 2 * (a i * singleFlipVec k i)) -
            (∑ i : Fin n, 2 * (a i * singleFlipVec j i)) +
            (∑ i : Fin n, 2 * (a i * (singleFlipVec j i * singleFlipVec k i))) =
            2 * ∑ i : Fin n, a i * (1 - singleFlipVec k i - singleFlipVec j i +
              singleFlipVec j i * singleFlipVec k i) := by
          rw [Finset.mul_sum]; simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        linarith [he1, hej, hek, hejk, hq, hl]
      have hl0 : (∑ i : Fin n, a i * (1 - singleFlipVec k i - singleFlipVec j i +
          singleFlipVec j i * singleFlipVec k i)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [singleFlipVec_lin_diff hjk i, mul_zero]
      have hq_eval :
          (∑ i : Fin n, ∑ l : Fin n,
            A.toMatrix i l * (1 - singleFlipVec k i * singleFlipVec k l -
              singleFlipVec j i * singleFlipVec j l +
              singleFlipVec j i * singleFlipVec k i *
                (singleFlipVec j l * singleFlipVec k l))) =
          4 * A.toMatrix j k + 4 * A.toMatrix k j := by
        have hterm : ∀ i l : Fin n,
            A.toMatrix i l * (1 - singleFlipVec k i * singleFlipVec k l -
              singleFlipVec j i * singleFlipVec j l +
              singleFlipVec j i * singleFlipVec k i *
                (singleFlipVec j l * singleFlipVec k l)) =
            (if i = j ∧ l = k then 4 * A.toMatrix i l else 0) +
              (if i = k ∧ l = j then 4 * A.toMatrix i l else 0) := fun i l ↦ by
          rw [singleFlipVec_quad_diff hjk i l, mul_add]; split_ifs <;> ring
        simp_rw [hterm, Finset.sum_add_distrib]
        rw [sum_sum_ite_pair (fun i l ↦ 4 * A.toMatrix i l) j k,
          sum_sum_ite_pair (fun i l ↦ 4 * A.toMatrix i l) k j]
      rw [hl0, mul_zero, add_zero, hq_eval, A.toMatrix_apply_comm k j] at hdiff
      linarith
  have ha : a = 0 := by
    ext k; rw [Pi.zero_apply]
    have he1 := hvan _ h1mem
    have hek := hvan _ (singleFlipVec_mem_realVariety k)
    rw [hA] at he1 hek
    simp only [quadPoly_eval, map_zero, Matrix.zero_mulVec, dotProduct, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_add] at he1 hek
    have hs : (∑ i : Fin n, a i * (1 : ℝ)) - (∑ i : Fin n, a i * singleFlipVec k i) =
        ∑ i : Fin n, a i * (1 - singleFlipVec k i) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum : (∑ i : Fin n, a i * (1 - singleFlipVec k i)) = 2 * a k := by
      rw [Finset.sum_eq_single k]
      · simp [singleFlipVec]; ring
      · intro i _ hik; simp [singleFlipVec, hik]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    linarith [he1, hek, hs, hsum]
  have hα : α = 0 := by
    have he1 := hvan _ h1mem; rw [hA, ha] at he1; simpa using he1
  exact (quadPoly_eq_zero_iff A a α).mpr ⟨hA, ha, hα⟩

/-- Every polynomial `g` of total degree at most `2` vanishing on `realVariety (bqpSystem n)`
equals `∑ i, (quadMatrix g).toMatrix i i • bqpSystem n i`. -/
theorem eq_sum_bqpSystem_of_totalDegree_le_two_of_eval_eq_zero {n : ℕ}
    {g : MvPolynomial (Fin n) ℝ} (hg : g.totalDegree ≤ 2)
    (hvan : ∀ x ∈ realVariety (bqpSystem n), MvPolynomial.eval x g = 0) :
    g = ∑ i : Fin n, (quadMatrix g).toMatrix i i • bqpSystem n i := by
  let s : MvPolynomial (Fin n) ℝ := ∑ i : Fin n, (quadMatrix g).toMatrix i i • bqpSystem n i
  have hs_deg : s.totalDegree ≤ 2 := by
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
    rw [MvPolynomial.smul_eq_C_mul]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact totalDegree_bqpSystem_le n i
  have hh_deg : (g - s).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le hg hs_deg)
  have hh_diag : ∀ i : Fin n, (quadMatrix (g - s)).toMatrix i i = 0 := fun i ↦ by
    simp only [s, map_sub, map_sum, map_smul, Matrix.sub_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, quadMatrix_bqpSystem,
      Matrix.SymmFrobenius.toMatrix_symmSingle_self, Matrix.single_apply]
    have hsum : (∑ k : Fin n, (quadMatrix g).toMatrix k k *
        if k = i ∧ k = i then (1 : ℝ) else 0) = (quadMatrix g).toMatrix i i := by
      simp
    rw [hsum, sub_self]
  have hh_van : ∀ x ∈ realVariety (bqpSystem n),
      MvPolynomial.eval x (quadPoly (quadMatrix (g - s)).toMatrix (quadLinear (g - s))
        (quadConst (g - s))) = 0 := fun x hx ↦ by
    rw [quadPoly_quadMatrix_quadLinear_quadConst hh_deg, map_sub, hvan x hx, zero_sub,
      neg_eq_zero]
    simp only [s, map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [(mem_realVariety_iff.mp hx) i, mul_zero]
  have hh0 : g - s = 0 := by
    rw [← quadPoly_quadMatrix_quadLinear_quadConst hh_deg]
    exact quadPoly_eq_zero_of_zero_diag_of_eval_bqp_eq_zero hh_diag hh_van
  exact sub_eq_zero.mp hh0

/-- Every polynomial `g` of total degree at most `2` vanishing on `realVariety (bqpSystem n)`
belongs to `Submodule.span ℝ (Set.range (bqpSystem n))`. -/
theorem mem_span_bqpSystem_of_totalDegree_le_two_of_eval_eq_zero {n : ℕ}
    {g : MvPolynomial (Fin n) ℝ} (hg : g.totalDegree ≤ 2)
    (hvan : ∀ x ∈ realVariety (bqpSystem n), MvPolynomial.eval x g = 0) :
    g ∈ Submodule.span ℝ (Set.range (bqpSystem n)) := by
  rw [eq_sum_bqpSystem_of_totalDegree_le_two_of_eval_eq_zero hg hvan]
  exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private noncomputable def complexSqrtReal (r : ℝ) : ℂ :=
  if 0 ≤ r then (Real.sqrt r : ℂ) else (Real.sqrt (-r) : ℂ) * Complex.I

private lemma complexSqrtReal_sq (r : ℝ) : complexSqrtReal r ^ 2 = (r : ℂ) := by
  unfold complexSqrtReal
  split_ifs with hr
  · rw [← Complex.ofReal_pow, Real.sq_sqrt hr]
  · rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast; ring

private lemma polyIdeal_and_sdpExactRegion_of_span_eq {n m N : ℕ}
    {F : Fin m → MvPolynomial (Fin n) ℝ} {G : Fin N → MvPolynomial (Fin n) ℝ}
    (hspan : Submodule.span ℝ (Set.range F) = Submodule.span ℝ (Set.range G)) :
    polyIdeal F = polyIdeal G ∧ sdpExactRegion F = sdpExactRegion G := by
  have hle_ideal : ∀ {a b : ℕ} {A : Fin a → MvPolynomial (Fin n) ℝ}
      {B : Fin b → MvPolynomial (Fin n) ℝ},
      Submodule.span ℝ (Set.range A) ≤ Submodule.span ℝ (Set.range B) →
        polyIdeal A ≤ polyIdeal B := by
    intro a b A B hAB
    rw [polyIdeal_le_iff]; intro i
    obtain ⟨c, hc⟩ :=
      (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hAB (Submodule.subset_span ⟨i, rfl⟩))
    rw [← hc]
    refine sum_mem fun j _ ↦ ?_
    rw [MvPolynomial.smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ (mem_polyIdeal_self B j)
  have hId : polyIdeal F = polyIdeal G :=
    le_antisymm (hle_ideal hspan.le) (hle_ideal hspan.ge)
  have hsub_sdp : ∀ {a b : ℕ} {A : Fin a → MvPolynomial (Fin n) ℝ}
      {B : Fin b → MvPolynomial (Fin n) ℝ},
      Submodule.span ℝ (Set.range A) ≤ Submodule.span ℝ (Set.range B) →
      realVariety A = realVariety B →
      sdpExactRegion A ⊆ sdpExactRegion B := by
    rintro a b A B hAB hV ⟨C, c⟩ hmem
    rcases mem_sdpExactRegion_iff.mp hmem with ⟨x, hx, lam, hpos, hstat⟩
    have hcoeff : ∀ i : Fin a, ∃ r : Fin b → ℝ, ∑ j : Fin b, r j • B j = A i := fun i ↦
      (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hAB (Submodule.subset_span ⟨i, rfl⟩))
    choose r hr using hcoeff
    let μ : Fin b → ℝ := fun j ↦ ∑ i : Fin a, lam i * r i j
    have hH : lagrangianHessian B C μ = lagrangianHessian A C lam := by
      rw [lagrangianHessian_def, lagrangianHessian_def]
      congr 1
      have lhs : ∑ j : Fin b, μ j • (quadMatrix (B j)).toMatrix =
          ∑ i : Fin a, ∑ j : Fin b, (lam i * r i j) • (quadMatrix (B j)).toMatrix := by
        simp_rw [μ, Finset.sum_smul]
        exact Finset.sum_comm
      rw [lhs]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hr i, map_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, map_smul, smul_smul]
    have hL : ∑ j : Fin b, μ j • quadLinear (B j) = ∑ i : Fin a, lam i • quadLinear (A i) := by
      have lhs : ∑ j : Fin b, μ j • quadLinear (B j) =
          ∑ i : Fin a, ∑ j : Fin b, (lam i * r i j) • quadLinear (B j) := by
        simp_rw [μ, Finset.sum_smul]
        exact Finset.sum_comm
      rw [lhs]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hr i, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_smul]
    exact mem_sdpExactRegion_iff.mpr ⟨x, hV ▸ hx, μ, hH ▸ hpos, by rwa [hH, hL]⟩
  have hV : realVariety F = realVariety G := realVariety_eq_of_polyIdeal_eq hId
  exact ⟨hId, Set.Subset.antisymm (hsub_sdp hspan.le hV) (hsub_sdp hspan.ge hV.symm)⟩

/-- Any quadratic polynomial system `G` whose complex variety equals
`complexVariety (bqpSystem n)` has the same `ℝ`-linear span as `bqpSystem n`. -/
theorem span_bqpSystem_eq_of_complexVariety_eq {n N : ℕ}
    {G : Fin N → MvPolynomial (Fin n) ℝ}
    (hG : ∀ j : Fin N, (G j).totalDegree ≤ 2)
    (hV : complexVariety G = complexVariety (bqpSystem n)) :
    Submodule.span ℝ (Set.range G) = Submodule.span ℝ (Set.range (bqpSystem n)) := by
  have hvanG : ∀ (j : Fin N), ∀ x ∈ realVariety (bqpSystem n),
      MvPolynomial.eval x (G j) = 0 := by
    intro j x hx
    let z : Fin n → ℂ := fun i ↦ algebraMap ℝ ℂ (x i)
    have hz_bqp : z ∈ complexVariety (bqpSystem n) := by
      rw [mem_complexVariety_bqpSystem_iff]
      intro i
      rcases mem_realVariety_bqpSystem_iff.mp hx i with h | h <;> simp [z, h]
    rw [← hV] at hz_bqp
    have haev := (mem_complexVariety_iff.mp hz_bqp) j
    have hcomp : MvPolynomial.aeval z = (Algebra.ofId ℝ ℂ).comp (MvPolynomial.aeval x) := by
      apply MvPolynomial.algHom_ext
      intro i; simp [z]
    have hmap : MvPolynomial.aeval z (G j) = algebraMap ℝ ℂ (MvPolynomial.eval x (G j)) :=
      DFunLike.congr_fun hcomp (G j)
    rw [hmap] at haev
    exact (map_eq_zero_iff (algebraMap ℝ ℂ) (RingHom.injective (algebraMap ℝ ℂ))).mp haev
  have hle1 : Submodule.span ℝ (Set.range G) ≤ Submodule.span ℝ (Set.range (bqpSystem n)) := by
    rw [Submodule.span_le, Set.range_subset_iff]
    intro j
    exact mem_span_bqpSystem_of_totalDegree_le_two_of_eval_eq_zero (hG j) (hvanG j)
  let L : Matrix (Fin N) (Fin n) ℝ := Matrix.of fun j i ↦ (quadMatrix (G j)).toMatrix i i
  have hG_eq : ∀ j : Fin N, G j = ∑ i : Fin n, L j i • bqpSystem n i := fun j ↦
    eq_sum_bqpSystem_of_totalDegree_le_two_of_eval_eq_zero (hG j) (hvanG j)
  have hker : LinearMap.ker L.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    let z : Fin n → ℂ := fun i ↦ complexSqrtReal (1 + v i)
    have hzG : z ∈ complexVariety G := by
      rw [mem_complexVariety_iff]
      intro j
      rw [hG_eq j, map_sum]
      have hterm : ∀ i : Fin n,
          MvPolynomial.aeval z (L j i • bqpSystem n i) = ((L j i * v i : ℝ) : ℂ) := fun i ↦ by
        rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.aeval_C, bqpSystem_apply,
          map_sub, map_pow, MvPolynomial.aeval_X, map_one]
        dsimp [z]
        rw [complexSqrtReal_sq]
        push_cast; ring
      simp_rw [hterm]
      rw [← Complex.ofReal_sum]
      have hvj : (L.mulVec v) j = 0 := congrFun hv j
      simp only [Matrix.mulVec, dotProduct] at hvj
      rw [hvj, Complex.ofReal_zero]
    rw [hV, mem_complexVariety_bqpSystem_iff] at hzG
    ext i
    rw [Pi.zero_apply]
    have hzi_sq : z i ^ 2 = 1 := by
      rcases hzG i with h | h <;> simp [h]
    have hvi : (1 : ℂ) + (v i : ℂ) = 1 := by
      have hsq := complexSqrtReal_sq (1 + v i)
      push_cast at hsq
      rw [← hsq, hzi_sq]
    have hvi0 : (v i : ℂ) = 0 := by linear_combination hvi
    exact Complex.ofReal_eq_zero.mp hvi0
  have hsurj : LinearMap.range Lᵀ.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hrk : Module.finrank ℝ (LinearMap.range Lᵀ.mulVecLin) =
        Module.finrank ℝ (LinearMap.range L.mulVecLin) := Matrix.rank_transpose L
    have hrn := LinearMap.finrank_range_add_finrank_ker L.mulVecLin
    rw [hker, finrank_bot, add_zero] at hrn
    exact hrk.trans hrn
  have hle2 : Submodule.span ℝ (Set.range (bqpSystem n)) ≤ Submodule.span ℝ (Set.range G) := by
    rw [Submodule.span_le, Set.range_subset_iff]
    intro k
    have hmem : (Pi.single k (1 : ℝ) : Fin n → ℝ) ∈ LinearMap.range Lᵀ.mulVecLin := by
      rw [hsurj]; trivial
    obtain ⟨w, hw⟩ := hmem
    have hsum : ∑ j : Fin N, w j • G j = bqpSystem n k := by
      simp_rw [hG_eq, Finset.smul_sum]
      rw [Finset.sum_comm]
      have hswap : ∀ i : Fin n,
          ∑ j : Fin N, w j • (L j i • bqpSystem n i) =
            (Lᵀ.mulVecLin w i) • bqpSystem n i := fun i ↦ by
        simp only [smul_smul, ← Finset.sum_smul, Matrix.mulVecLin_apply, Matrix.mulVec,
          dotProduct, Matrix.transpose_apply]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      simp_rw [hswap, hw]
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [hik]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    rw [← hsum]
    exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact le_antisymm hle1 hle2

/-- Generator invariance of the BQP SDP exact region under complex variety equality: any quadratic
system `G` cutting out $\{-1, +1\}^n \subseteq \mathbb{C}^n$ generates the same real polynomial
ideal and has the same `sdpExactRegion` as `bqpSystem n`. -/
theorem sdpExactRegion_bqpSystem_eq_of_complexVariety_eq {n N : ℕ}
    {G : Fin N → MvPolynomial (Fin n) ℝ}
    (hG : ∀ j : Fin N, (G j).totalDegree ≤ 2)
    (hV : complexVariety G = complexVariety (bqpSystem n)) :
    polyIdeal G = polyIdeal (bqpSystem n) ∧
      sdpExactRegion G = sdpExactRegion (bqpSystem n) :=
  polyIdeal_and_sdpExactRegion_of_span_eq (span_bqpSystem_eq_of_complexVariety_eq hG hV)

/-- Generator invariance of the BQP SDP exact region under real ideal equality: any quadratic
system `G` with `polyIdeal G = polyIdeal (bqpSystem n)` has the same `ℝ`-linear span and the same
`sdpExactRegion` as `bqpSystem n`. -/
theorem sdpExactRegion_bqpSystem_eq_of_polyIdeal_eq {n N : ℕ}
    {G : Fin N → MvPolynomial (Fin n) ℝ}
    (hG : ∀ j : Fin N, (G j).totalDegree ≤ 2)
    (hI : polyIdeal G = polyIdeal (bqpSystem n)) :
    Submodule.span ℝ (Set.range G) = Submodule.span ℝ (Set.range (bqpSystem n)) ∧
      sdpExactRegion G = sdpExactRegion (bqpSystem n) := by
  have hspan := span_bqpSystem_eq_of_complexVariety_eq hG (complexVariety_eq_of_polyIdeal_eq hI)
  exact ⟨hspan, (polyIdeal_and_sdpExactRegion_of_span_eq hspan).2⟩

end BqpSystem

/-! ### Reduced coordinate space, sign-flip group, and spectrahedral classification -/

section BqpSignGroup

/-- Reduced coordinate index type `(c_{i,j})_{i < j}` and `(c_i)_i` of size `n * (n + 1) / 2`. -/
abbrev BqpCoord (n : ℕ) : Type :=
  { p : Fin n × Fin n // p.1 < p.2 } ⊕ Fin n

private def upperTriSigmaEquiv (n : ℕ) :
    { p : Fin n × Fin n // p.1 < p.2 } ≃ Σ j : Fin n, Fin j.1 where
  toFun p := ⟨p.1.2, ⟨p.1.1.1, p.2⟩⟩
  invFun q := ⟨(⟨q.2.1, lt_trans q.2.2 q.1.2⟩, q.1), q.2.2⟩
  left_inv _ := Subtype.ext (Prod.ext (Fin.ext rfl) rfl)
  right_inv _ := Sigma.ext rfl (heq_of_eq (Fin.ext rfl))

/-- The reduced coordinate space `BqpCoord n` has cardinality `n * (n + 1) / 2`. -/
theorem card_bqpCoord (n : ℕ) : Fintype.card (BqpCoord n) = n * (n + 1) / 2 := by
  rw [Fintype.card_sum, Fintype.card_congr (upperTriSigmaEquiv n), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum : (∑ j : Fin n, (j : ℕ)) = n * (n - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (f := fun i : ℕ ↦ i), Finset.sum_range_id]
  rw [hsum, ← Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  cases n with
  | zero => simp
  | succ k =>
    have hmul : (k + 1) * (k + 1 - 1) + 2 * (k + 1) = (k + 1) * (k + 1 + 1) := by
      rw [Nat.succ_sub_one]; ring
    rw [hmul]

/-- The reference spectrahedron $\mathcal{S} = S_{(1,\dots,1)}$ in $\mathrm{Sym}_n(\mathbb{R})
\times \mathbb{R}^n$. -/
noncomputable def bqpRefSpectrahedron (n : ℕ) :
    Set (Matrix.SymmFrobenius (Fin n) × (Fin n → ℝ)) :=
  spectrahedralShadow (bqpSystem n) (fun _ ↦ 1)

/-- Membership in `bqpRefSpectrahedron n` is positive definiteness of
`bqpHessian C c (fun _ ↦ 1)`. -/
@[simp] theorem mem_bqpRefSpectrahedron_iff {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)}
    {c : Fin n → ℝ} :
    (C, c) ∈ bqpRefSpectrahedron n ↔ (bqpHessian C c (fun _ ↦ 1)).PosDef :=
  mem_spectrahedralShadow_bqpSystem_iff (mem_realVariety_bqpSystem_iff.mpr fun _ ↦ Or.inl rfl)

/-- Linear projection from `(C, c)` to the reduced coordinate space `BqpCoord n → ℝ`. -/
noncomputable def bqpToCoord (n : ℕ) :
    (Matrix.SymmFrobenius (Fin n) × (Fin n → ℝ)) →ₗ[ℝ] (BqpCoord n → ℝ) where
  toFun p := Sum.elim (fun q ↦ p.1.toMatrix q.1.1 q.1.2) p.2
  map_add' _ _ := funext fun k ↦ by cases k <;> rfl
  map_smul' _ _ := funext fun k ↦ by cases k <;> rfl

private def bqpFromCoordMat {n : ℕ} (v : BqpCoord n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if h : i < j then v (Sum.inl ⟨(i, j), h⟩)
    else if h' : j < i then v (Sum.inl ⟨(j, i), h'⟩)
    else 0

private lemma isSymm_bqpFromCoordMat {n : ℕ} (v : BqpCoord n → ℝ) :
    (bqpFromCoordMat v).IsSymm := by
  ext i j
  simp only [bqpFromCoordMat, Matrix.transpose_apply, Matrix.of_apply]
  by_cases h1 : i < j
  · simp [h1, not_lt.mpr h1.le]
  · by_cases h2 : j < i
    · simp [h1, h2]
    · have hij : i = j := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      subst hij; simp

/-- Canonical right-inverse embedding from `BqpCoord n → ℝ` into zero-diagonal symmetric matrices
and linear vectors. -/
noncomputable def bqpFromCoord (n : ℕ) :
    (BqpCoord n → ℝ) →ₗ[ℝ] (Matrix.SymmFrobenius (Fin n) × (Fin n → ℝ)) where
  toFun v :=
    (Matrix.SymmFrobenius.ofIsSymm (bqpFromCoordMat v) (isSymm_bqpFromCoordMat v),
      fun i ↦ v (Sum.inr i))
  map_add' u v := Prod.ext (Matrix.SymmFrobenius.toMatrix_injective <| by
    ext i j
    simp only [Prod.fst_add, map_add, Matrix.add_apply, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
      bqpFromCoordMat, Matrix.of_apply, Pi.add_apply]
    split_ifs <;> simp) rfl
  map_smul' r v := Prod.ext (Matrix.SymmFrobenius.toMatrix_injective <| by
    ext i j
    simp only [Prod.smul_fst, map_smul, Matrix.smul_apply, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
      bqpFromCoordMat, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp) rfl

/-- `bqpFromCoord n` is a right inverse to `bqpToCoord n`. -/
@[simp] lemma bqpToCoord_bqpFromCoord (n : ℕ) (v : BqpCoord n → ℝ) :
    bqpToCoord n (bqpFromCoord n v) = v := by
  ext k
  rcases k with ⟨⟨i, j⟩, hij⟩ | i
  · simp [bqpToCoord, bqpFromCoord, bqpFromCoordMat, hij]
  · rfl

private noncomputable def bqpActPairMat {n : ℕ} (x : Fin n → ℝ)
    (C : Matrix.SymmFrobenius (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ x i * C.toMatrix i j * x j

private lemma isSymm_bqpActPairMat {n : ℕ} (x : Fin n → ℝ)
    (C : Matrix.SymmFrobenius (Fin n)) : (bqpActPairMat x C).IsSymm := by
  ext i j
  simp only [bqpActPairMat, Matrix.transpose_apply, Matrix.of_apply, C.toMatrix_apply_comm j i]
  ring

/-- Invertible linear action of $x \in \mathbb{R}^n$ on `(C, c)` sending
`C_{ij} ↦ x_i x_j C_{ij}` and `c_i ↦ x_i c_i`. -/
noncomputable def bqpActPair {n : ℕ} (x : Fin n → ℝ) :
    (Matrix.SymmFrobenius (Fin n) × (Fin n → ℝ)) →ₗ[ℝ]
      (Matrix.SymmFrobenius (Fin n) × (Fin n → ℝ)) where
  toFun p :=
    (Matrix.SymmFrobenius.ofIsSymm (bqpActPairMat x p.1) (isSymm_bqpActPairMat x p.1),
      fun i ↦ x i * p.2 i)
  map_add' p q := Prod.ext (Matrix.SymmFrobenius.toMatrix_injective <| by
    ext i j
    simp only [Prod.fst_add, map_add, Matrix.add_apply, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
      bqpActPairMat, Matrix.of_apply]
    ring) (funext fun i ↦ by simp [mul_add])
  map_smul' r p := Prod.ext (Matrix.SymmFrobenius.toMatrix_injective <| by
    ext i j
    simp only [Prod.smul_fst, map_smul, Matrix.smul_apply, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
      bqpActPairMat, Matrix.of_apply, smul_eq_mul, RingHom.id_apply]
    ring) (funext fun i ↦ by simp [mul_left_comm])

/-- Matrix-component entry formula for `bqpActPair x p`. -/
@[simp] lemma bqpActPair_fst_apply {n : ℕ} (x : Fin n → ℝ)
    (p : Matrix.SymmFrobenius (Fin n) × (Fin n → ℝ)) (i j : Fin n) :
    (bqpActPair x p).1.toMatrix i j = x i * p.1.toMatrix i j * x j := by
  simp [bqpActPair, bqpActPairMat]

/-- Vector-component entry formula for `bqpActPair x p`. -/
@[simp] lemma bqpActPair_snd_apply {n : ℕ} (x : Fin n → ℝ)
    (p : Matrix.SymmFrobenius (Fin n) × (Fin n → ℝ)) (i : Fin n) :
    (bqpActPair x p).2 i = x i * p.2 i := by
  simp [bqpActPair]

/-- For $x \in \{-1, +1\}^n$, `bqpActPair x` is an involution. -/
lemma bqpActPair_involutive {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ realVariety (bqpSystem n))
    (p : Matrix.SymmFrobenius (Fin n) × (Fin n → ℝ)) :
    bqpActPair x (bqpActPair x p) = p := by
  refine Prod.ext (Matrix.SymmFrobenius.toMatrix_injective ?_) (funext fun i ↦ ?_)
  · ext i j
    simp only [bqpActPair_fst_apply]
    calc x i * (x i * p.1.toMatrix i j * x j) * x j
      _ = (x i * x i) * p.1.toMatrix i j * (x j * x j) := by ring
      _ = p.1.toMatrix i j := by
          rw [realVariety_bqpSystem_mul_self hx i, realVariety_bqpSystem_mul_self hx j,
            one_mul, mul_one]
  · simp only [bqpActPair_snd_apply, ← mul_assoc, realVariety_bqpSystem_mul_self hx i, one_mul]

/-- Diagonal congruence formula relating `bqpHessian` at `x ∈ {-1, +1}^n` after `bqpActPair x`
to `bqpHessian` at `(1, …, 1)`. -/
lemma bqpHessian_bqpActPair {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ realVariety (bqpSystem n))
    (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) :
    bqpHessian (bqpActPair x (C, c)).1 (bqpActPair x (C, c)).2 x =
      Matrix.diagonal x * bqpHessian C c (fun _ ↦ 1) * Matrix.diagonal x := by
  ext i j
  rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hij : i = j
  · subst hij
    rw [bqpHessian_apply_diag, bqpHessian_apply_diag]
    simp only [bqpActPair_snd_apply, bqpActPair_fst_apply, realVariety_bqpSystem_one_div hx i,
      div_one, mul_one]
    have hsum :
        (∑ k ∈ Finset.univ.filter (· ≠ i), x i * C.toMatrix i k * x k * x k) =
          x i * ∑ k ∈ Finset.univ.filter (· ≠ i), C.toMatrix i k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc, mul_assoc, realVariety_bqpSystem_mul_self hx k, mul_one]
    rw [hsum]
    ring
  · rw [bqpHessian_apply_ne _ _ _ hij, bqpHessian_apply_ne _ _ _ hij, bqpActPair_fst_apply]
    dsimp
    ring

/-- Conjugation by `Matrix.diagonal x` for $x \in \{-1, +1\}^n$ preserves positive definiteness. -/
lemma posDef_diagonal_congr_iff {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ realVariety (bqpSystem n))
    {H : Matrix (Fin n) (Fin n) ℝ} :
    (Matrix.diagonal x * H * Matrix.diagonal x).PosDef ↔ H.PosDef := by
  have hinj : Function.Injective (Matrix.diagonal x).mulVec := fun u v huv ↦ by
    ext i
    have hi := congrFun huv i
    simp only [Matrix.mulVec_diagonal] at hi
    exact mul_left_cancel₀ (realVariety_bqpSystem_ne_zero hx i) hi
  have hdiagH : (Matrix.diagonal x)ᴴ = Matrix.diagonal x := by
    ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := h.conjTranspose_mul_mul_same (B := Matrix.diagonal x) hinj
    rw [hdiagH] at h'
    have hsq : Matrix.diagonal x * Matrix.diagonal x = 1 := by
      ext i j
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp [realVariety_bqpSystem_mul_self hx i]
      · simp [hij]
    have hmul :
        Matrix.diagonal x * (Matrix.diagonal x * H * Matrix.diagonal x) * Matrix.diagonal x =
          H := by
      calc Matrix.diagonal x * (Matrix.diagonal x * H * Matrix.diagonal x) * Matrix.diagonal x
        _ = (Matrix.diagonal x * Matrix.diagonal x) * H *
              (Matrix.diagonal x * Matrix.diagonal x) := by
            simp only [Matrix.mul_assoc]
        _ = H := by rw [hsq, one_mul, mul_one]
    rwa [hmul] at h'
  · simpa only [hdiagH] using h.conjTranspose_mul_mul_same (B := Matrix.diagonal x) hinj

/-- Each spectrahedral shadow `spectrahedralShadow (bqpSystem n) x` ($x \in \{-1, +1\}^n$) is the
invertible linear image of `bqpRefSpectrahedron n` under `bqpActPair x`. -/
theorem spectrahedralShadow_bqpSystem_eq_image {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ realVariety (bqpSystem n)) :
    spectrahedralShadow (bqpSystem n) x = bqpActPair x '' bqpRefSpectrahedron n := by
  ext ⟨C, c⟩
  rw [mem_spectrahedralShadow_bqpSystem_iff hx, Set.mem_image]
  refine ⟨fun hpos ↦ ⟨bqpActPair x (C, c), ?_, bqpActPair_involutive hx (C, c)⟩, ?_⟩
  · rw [mem_bqpRefSpectrahedron_iff]
    have hinv : bqpHessian (bqpActPair x (bqpActPair x (C, c))).1
        (bqpActPair x (bqpActPair x (C, c))).2 x = bqpHessian C c x := by
      rw [bqpActPair_involutive hx]
    rw [bqpHessian_bqpActPair hx] at hinv
    rwa [← hinv, posDef_diagonal_congr_iff hx] at hpos
  · rintro ⟨⟨C', c'⟩, hp, heq⟩
    rw [mem_bqpRefSpectrahedron_iff] at hp
    have hC : C = (bqpActPair x (C', c')).1 := congrArg Prod.fst heq.symm
    have hc : c = (bqpActPair x (C', c')).2 := congrArg Prod.snd heq.symm
    rw [hC, hc, bqpHessian_bqpActPair hx, posDef_diagonal_congr_iff hx]
    exact hp

/-- Diagonal weights on `BqpCoord n`: `x i * x j` on `(i, j)` and `x i` on `i`. -/
def bqpSignWeight {n : ℕ} (x : Fin n → ℝ) : BqpCoord n → ℝ :=
  Sum.elim (fun p ↦ x p.1.1 * x p.1.2) x

/-- Sign-flip linear map on `BqpCoord n → ℝ` scaling `(i, j)` by `x i * x j` and `i` by `x i`. -/
def bqpSignMap {n : ℕ} (x : Fin n → ℝ) (v : BqpCoord n → ℝ) : BqpCoord n → ℝ :=
  fun k ↦ bqpSignWeight x k * v k

/-- Definitional formula for `bqpSignMap`. -/
lemma bqpSignMap_def {n : ℕ} (x : Fin n → ℝ) (v : BqpCoord n → ℝ) :
    bqpSignMap x v = fun k ↦ bqpSignWeight x k * v k := (rfl)

/-- Action of `bqpSignMap x` on off-diagonal coordinate `(i, j)`. -/
@[simp] lemma bqpSignMap_apply_inl {n : ℕ} (x : Fin n → ℝ) (v : BqpCoord n → ℝ)
    (p : { p : Fin n × Fin n // p.1 < p.2 }) :
    bqpSignMap x v (Sum.inl p) = x p.1.1 * x p.1.2 * v (Sum.inl p) := (rfl)

/-- Action of `bqpSignMap x` on linear coordinate `i`. -/
@[simp] lemma bqpSignMap_apply_inr {n : ℕ} (x : Fin n → ℝ) (v : BqpCoord n → ℝ) (i : Fin n) :
    bqpSignMap x v (Sum.inr i) = x i * v (Sum.inr i) := (rfl)

/-- `bqpToCoord n` intertwines `bqpActPair x` with `bqpSignMap x`. -/
lemma bqpToCoord_bqpActPair {n : ℕ} (x : Fin n → ℝ)
    (p : Matrix.SymmFrobenius (Fin n) × (Fin n → ℝ)) :
    bqpToCoord n (bqpActPair x p) = bqpSignMap x (bqpToCoord n p) := by
  ext k
  rcases k with q | i
  · simp only [bqpToCoord, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, bqpActPair_fst_apply,
      bqpSignMap_apply_inl]
    ring
  · simp [bqpToCoord, bqpSignMap_apply_inr]

private def zmodTwoValSign (a : ZMod 2) : ℝ :=
  if a = 0 then 1 else -1

private lemma zmodTwoValSign_zero : zmodTwoValSign 0 = 1 := rfl

private lemma zmodTwoValSign_one : zmodTwoValSign 1 = -1 := ite_eq_right one_ne_zero

private def zmodTwoSign (z : Multiplicative (ZMod 2)) : ℝ :=
  zmodTwoValSign (Multiplicative.toAdd z)

private lemma zmodTwoSign_ofAdd (a : ZMod 2) :
    zmodTwoSign (Multiplicative.ofAdd a) = zmodTwoValSign a := rfl

private lemma zmodTwoSign_one : zmodTwoSign 1 = 1 := rfl

private lemma zmodTwoSign_mul (a b : Multiplicative (ZMod 2)) :
    zmodTwoSign (a * b) = zmodTwoSign a * zmodTwoSign b := by
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective a
  obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective b
  rw [← ofAdd_add, zmodTwoSign_ofAdd, zmodTwoSign_ofAdd, zmodTwoSign_ofAdd]
  fin_cases a <;> fin_cases b
  · change zmodTwoValSign (0 + 0) = zmodTwoValSign 0 * zmodTwoValSign 0
    norm_num [zmodTwoValSign_zero]
  · change zmodTwoValSign (0 + 1) = zmodTwoValSign 0 * zmodTwoValSign 1
    norm_num [zmodTwoValSign_zero, zmodTwoValSign_one]
  · change zmodTwoValSign (1 + 0) = zmodTwoValSign 1 * zmodTwoValSign 0
    norm_num [zmodTwoValSign_zero, zmodTwoValSign_one]
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    change zmodTwoValSign (1 + 1) = zmodTwoValSign 1 * zmodTwoValSign 1
    rw [h11, zmodTwoValSign_zero, zmodTwoValSign_one]
    norm_num

private lemma zmodTwoSign_mul_self (a : Multiplicative (ZMod 2)) :
    zmodTwoSign a * zmodTwoSign a = 1 := by
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective a
  rw [zmodTwoSign_ofAdd]
  fin_cases a
  · exact mul_one 1
  · change zmodTwoValSign 1 * zmodTwoValSign 1 = 1
    norm_num [zmodTwoValSign_one]

private lemma zmodTwoSign_injective : Function.Injective zmodTwoSign := by
  intro a b h
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective a
  obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective b
  rw [zmodTwoSign_ofAdd, zmodTwoSign_ofAdd] at h
  fin_cases a <;> fin_cases b
  · rfl
  · change zmodTwoValSign 0 = zmodTwoValSign 1 at h
    norm_num [zmodTwoValSign_zero, zmodTwoValSign_one] at h
  · change zmodTwoValSign 1 = zmodTwoValSign 0 at h
    norm_num [zmodTwoValSign_zero, zmodTwoValSign_one] at h
  · rfl

private lemma zmodTwoSign_eq_one_or_neg_one (z : Multiplicative (ZMod 2)) :
    zmodTwoSign z = 1 ∨ zmodTwoSign z = -1 := by
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective z
  rw [zmodTwoSign_ofAdd]
  fin_cases a
  · exact Or.inl zmodTwoValSign_zero
  · exact Or.inr zmodTwoValSign_one

private lemma diagonal_bqpSignWeight_sq {n : ℕ} (z : Fin n → Multiplicative (ZMod 2)) :
    Matrix.diagonal (bqpSignWeight fun i ↦ zmodTwoSign (z i)) *
      Matrix.diagonal (bqpSignWeight fun i ↦ zmodTwoSign (z i)) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with k
  rcases k with q | i
  · simp only [bqpSignWeight, Sum.elim_inl]
    calc zmodTwoSign (z q.1.1) * zmodTwoSign (z q.1.2) *
        (zmodTwoSign (z q.1.1) * zmodTwoSign (z q.1.2))
      _ = (zmodTwoSign (z q.1.1) * zmodTwoSign (z q.1.1)) *
          (zmodTwoSign (z q.1.2) * zmodTwoSign (z q.1.2)) := by ring
      _ = 1 := by rw [zmodTwoSign_mul_self, zmodTwoSign_mul_self, mul_one]
  · exact zmodTwoSign_mul_self (z i)

/-- Group homomorphism from `(Fin n → Multiplicative (ZMod 2))` into `GL (BqpCoord n) ℝ` realizing
the diagonal sign-flip group $\mathfrak{G}$ on reduced BQP coordinates. -/
noncomputable def bqpSignHom (n : ℕ) :
    (Fin n → Multiplicative (ZMod 2)) →* Matrix.GeneralLinearGroup (BqpCoord n) ℝ where
  toFun z :=
    { val := Matrix.diagonal (bqpSignWeight fun i ↦ zmodTwoSign (z i))
      inv := Matrix.diagonal (bqpSignWeight fun i ↦ zmodTwoSign (z i))
      val_inv := diagonal_bqpSignWeight_sq z
      inv_val := diagonal_bqpSignWeight_sq z }
  map_one' := Units.ext <| by
    simp only [Units.val_one]
    convert Matrix.diagonal_one with k
    rcases k with q | i <;> simp [bqpSignWeight, zmodTwoSign_one]
  map_mul' a b := Units.ext <| by
    simp only [Units.val_mul, Matrix.diagonal_mul_diagonal]
    congr 1; ext k
    rcases k with q | i
    · simp only [bqpSignWeight, Sum.elim_inl, Pi.mul_apply, zmodTwoSign_mul]; ring
    · simp only [bqpSignWeight, Sum.elim_inr, Pi.mul_apply, zmodTwoSign_mul]

/-- The group homomorphism `bqpSignHom n` is injective. -/
lemma bqpSignHom_injective (n : ℕ) : Function.Injective (bqpSignHom n) := by
  intro a b hab
  ext1 i
  have hdiag : (bqpSignHom n a).val (Sum.inr i) (Sum.inr i) =
      (bqpSignHom n b).val (Sum.inr i) (Sum.inr i) :=
    congrArg (fun g : Matrix.GeneralLinearGroup (BqpCoord n) ℝ ↦ g.val (Sum.inr i) (Sum.inr i)) hab
  simp only [bqpSignHom, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.diagonal_apply_eq,
    bqpSignWeight, Sum.elim_inr] at hdiag
  exact zmodTwoSign_injective hdiag

/-- The diagonal matrix subgroup $\mathfrak{G} \le \mathrm{GL}_{\frac{n(n+1)}{2}}(\mathbb{R})$ of
sign-flip transformations on `BqpCoord n`. -/
noncomputable def bqpSignGroup (n : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (BqpCoord n) ℝ) :=
  (bqpSignHom n).range

private lemma zmodTwoSign_encode_eq {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ realVariety (bqpSystem n)) (i : Fin n) :
    zmodTwoSign (Multiplicative.ofAdd (if x i = 1 then (0 : ZMod 2) else 1)) = x i := by
  rw [zmodTwoSign_ofAdd]
  rcases mem_realVariety_bqpSystem_iff.mp hx i with h | h
  · rw [h, ite_eq_left rfl, zmodTwoValSign_zero]
  · rw [h, ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1), zmodTwoValSign_one]

/-- An invertible matrix `g : GL (BqpCoord n) ℝ` lies in `bqpSignGroup n` if and only if it is
the diagonal sign matrix `Matrix.diagonal (bqpSignWeight x)` for some $x \in \{-1, +1\}^n$. -/
theorem mem_bqpSignGroup_iff {n : ℕ} {g : Matrix.GeneralLinearGroup (BqpCoord n) ℝ} :
    g ∈ bqpSignGroup n ↔
      ∃ x ∈ realVariety (bqpSystem n),
        g.val = Matrix.diagonal (bqpSignWeight x) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨z, rfl⟩
    exact ⟨fun i ↦ zmodTwoSign (z i),
      mem_realVariety_bqpSystem_iff.mpr fun i ↦ zmodTwoSign_eq_one_or_neg_one (z i), rfl⟩
  · rintro ⟨x, hx, hg⟩
    refine ⟨fun i ↦ Multiplicative.ofAdd (if x i = 1 then 0 else 1), Units.ext ?_⟩
    rw [hg]
    have hfun : (fun i ↦ zmodTwoSign (Multiplicative.ofAdd (if x i = 1 then (0 : ZMod 2) else 1))) =
        x := funext (zmodTwoSign_encode_eq hx)
    change Matrix.diagonal (bqpSignWeight fun i ↦
        zmodTwoSign (Multiplicative.ofAdd (if x i = 1 then (0 : ZMod 2) else 1))) =
      Matrix.diagonal (bqpSignWeight x)
    rw [hfun]

/-- Group isomorphism `bqpSignGroup n ≃* (Fin n → Multiplicative (ZMod 2))` for all `n : ℕ`. -/
noncomputable def bqpSignGroupEquiv (n : ℕ) :
    bqpSignGroup n ≃* (Fin n → Multiplicative (ZMod 2)) :=
  (MulEquiv.ofBijective
    ((bqpSignHom n).codRestrict (bqpSignGroup n) fun z ↦ ⟨z, rfl⟩)
    ⟨fun _ _ h ↦ bqpSignHom_injective n (congrArg Subtype.val h),
      fun ⟨_, z, hz⟩ ↦ ⟨z, Subtype.ext hz⟩⟩).symm

/-- Reduced-space decomposition of the BQP SDP exact region as the orbit of the projected
reference spectrahedron `bqpToCoord n '' bqpRefSpectrahedron n` under `bqpSignGroup n`. -/
theorem bqpToCoord_image_sdpExactRegion (n : ℕ) :
    bqpToCoord n '' sdpExactRegion (bqpSystem n) =
      ⋃ g ∈ bqpSignGroup n,
        (fun v : BqpCoord n → ℝ ↦ g.val.mulVec v) ''
          (bqpToCoord n '' bqpRefSpectrahedron n) := by
  rw [sdpExactRegion_eq_iUnion_spectrahedralShadow]
  ext w
  simp only [Set.mem_image, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨p, ⟨x, hx, hp⟩, rfl⟩
    rw [spectrahedralShadow_bqpSystem_eq_image hx] at hp
    rcases hp with ⟨q, hq, rfl⟩
    let z : Fin n → Multiplicative (ZMod 2) := fun i ↦
      Multiplicative.ofAdd (if x i = 1 then 0 else 1)
    have hz : (fun i ↦ zmodTwoSign (z i)) = x := funext (zmodTwoSign_encode_eq hx)
    refine ⟨bqpSignHom n z, ⟨z, rfl⟩, bqpToCoord n q, ⟨q, hq, rfl⟩, ?_⟩
    rw [bqpToCoord_bqpActPair, bqpSignMap_def]
    ext k
    simp only [Matrix.mulVec_diagonal, bqpSignHom, MonoidHom.coe_mk, OneHom.coe_mk, hz]
  · rintro ⟨g, hg, v, ⟨q, hq, rfl⟩, rfl⟩
    rcases mem_bqpSignGroup_iff.mp hg with ⟨x, hx, hgx⟩
    refine ⟨bqpActPair x q, ⟨x, hx, ?_⟩, ?_⟩
    · rw [spectrahedralShadow_bqpSystem_eq_image hx]
      exact ⟨q, hq, rfl⟩
    · rw [bqpToCoord_bqpActPair, bqpSignMap_def, hgx]
      ext k
      simp [Matrix.mulVec_diagonal]

end BqpSignGroup

/-! ### Two-variable example ($n = 2$) -/

section ExampleTwo

/-- Explicit $2 \times 2$ Hessian at $x = (1, 1)$ for `n = 2`. -/
theorem bqpHessian_finTwo_one_one (C : Matrix.SymmFrobenius (Fin 2)) (c : Fin 2 → ℝ) :
    bqpHessian C c ![1, 1] =
      !![-C.toMatrix 0 1 - c 0, C.toMatrix 0 1;
        C.toMatrix 0 1, -C.toMatrix 0 1 - c 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bqpHessian_apply_diag, bqpHessian_apply_ne, Finset.sum_filter, Fin.sum_univ_two,
      C.toMatrix_apply_comm] <;> ring

/-- Explicit $2 \times 2$ Hessian at $x = (-1, 1)$ for `n = 2`. -/
theorem bqpHessian_finTwo_negOne_one (C : Matrix.SymmFrobenius (Fin 2)) (c : Fin 2 → ℝ) :
    bqpHessian C c ![-1, 1] =
      !![C.toMatrix 0 1 + c 0, C.toMatrix 0 1;
        C.toMatrix 0 1, C.toMatrix 0 1 - c 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bqpHessian_apply_diag, bqpHessian_apply_ne, Finset.sum_filter, Fin.sum_univ_two,
      C.toMatrix_apply_comm] <;> ring

/-- Explicit $2 \times 2$ Hessian at $x = (-1, -1)$ for `n = 2`. -/
theorem bqpHessian_finTwo_negOne_negOne (C : Matrix.SymmFrobenius (Fin 2)) (c : Fin 2 → ℝ) :
    bqpHessian C c ![-1, -1] =
      !![-C.toMatrix 0 1 + c 0, C.toMatrix 0 1;
        C.toMatrix 0 1, -C.toMatrix 0 1 + c 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bqpHessian_apply_diag, bqpHessian_apply_ne, Finset.sum_filter, Fin.sum_univ_two,
      C.toMatrix_apply_comm] <;> ring

/-- Explicit $2 \times 2$ Hessian at $x = (1, -1)$ for `n = 2`. -/
theorem bqpHessian_finTwo_one_negOne (C : Matrix.SymmFrobenius (Fin 2)) (c : Fin 2 → ℝ) :
    bqpHessian C c ![1, -1] =
      !![C.toMatrix 0 1 - c 0, C.toMatrix 0 1;
        C.toMatrix 0 1, C.toMatrix 0 1 + c 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bqpHessian_apply_diag, bqpHessian_apply_ne, Finset.sum_filter, Fin.sum_univ_two,
      C.toMatrix_apply_comm] <;> ring

/-- Explicit equivalence between `BqpCoord 2` and `Fin 3` matching the ordering `(c₁₂, c₁, c₂)`. -/
def bqpCoordFinTwoEquiv : BqpCoord 2 ≃ Fin 3 where
  toFun
    | Sum.inl _ => 0
    | Sum.inr 0 => 1
    | Sum.inr 1 => 2
  invFun
    | 0 => Sum.inl ⟨(0, 1), by decide⟩
    | 1 => Sum.inr 0
    | 2 => Sum.inr 1
  left_inv k := by
    rcases k with ⟨⟨i, j⟩, hij⟩ | i
    · fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · fin_cases i <;> rfl
  right_inv m := by fin_cases m <;> rfl

/-- Explicit $3 \times 3$ diagonal sign-flip subgroup in $\mathrm{GL}_3(\mathbb{R})$ for `n = 2`. -/
noncomputable def bqpSignGroupFinThree : Subgroup (Matrix.GeneralLinearGroup (Fin 3) ℝ) :=
  (bqpSignGroup 2).map (Units.mapEquiv (Matrix.reindexAlgEquiv ℝ ℝ bqpCoordFinTwoEquiv).toMulEquiv)

/-- Group isomorphism between the explicit $3 \times 3$ subgroup `bqpSignGroupFinThree` and
`Fin 2 → Multiplicative (ZMod 2)`. -/
noncomputable def bqpSignGroupFinThreeEquiv :
    bqpSignGroupFinThree ≃* (Fin 2 → Multiplicative (ZMod 2)) :=
  ((Subgroup.equivMapOfInjective _ _ (MulEquiv.injective _)).symm).trans (bqpSignGroupEquiv 2)

/-- Membership in `bqpSignGroupFinThree` lists the four explicit $3 \times 3$ diagonal matrices
$\mathrm{diag}(1, 1, 1)$, $\mathrm{diag}(1, -1, -1)$, $\mathrm{diag}(-1, -1, 1)$, and
$\mathrm{diag}(-1, 1, -1)$. -/
theorem mem_bqpSignGroupFinThree_iff {g : Matrix.GeneralLinearGroup (Fin 3) ℝ} :
    g ∈ bqpSignGroupFinThree ↔
      g.val = Matrix.diagonal ![1, 1, 1] ∨ g.val = Matrix.diagonal ![1, -1, -1] ∨
        g.val = Matrix.diagonal ![-1, -1, 1] ∨ g.val = Matrix.diagonal ![-1, 1, -1] := by
  let reidx : Matrix.GeneralLinearGroup (BqpCoord 2) ℝ ≃*
      Matrix.GeneralLinearGroup (Fin 3) ℝ :=
    Units.mapEquiv (Matrix.reindexAlgEquiv ℝ ℝ bqpCoordFinTwoEquiv).toMulEquiv
  have hreidx : ∀ (h : Matrix.GeneralLinearGroup (BqpCoord 2) ℝ) (d : BqpCoord 2 → ℝ),
      h.val = Matrix.diagonal d →
        (reidx h).val = Matrix.diagonal fun i : Fin 3 ↦ d (bqpCoordFinTwoEquiv.symm i) := by
    intro h d hd
    change Matrix.reindex bqpCoordFinTwoEquiv bqpCoordFinTwoEquiv h.val = _
    rw [hd]
    ext i j
    simp [Matrix.diagonal_apply]
  change g ∈ (bqpSignGroup 2).map reidx ↔ _
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨h, hh, rfl⟩
    rcases mem_bqpSignGroup_iff.mp hh with ⟨x, hx, hhx⟩
    change (reidx h).val = Matrix.diagonal ![1, 1, 1] ∨
      (reidx h).val = Matrix.diagonal ![1, -1, -1] ∨
      (reidx h).val = Matrix.diagonal ![-1, -1, 1] ∨
      (reidx h).val = Matrix.diagonal ![-1, 1, -1]
    rw [hreidx h _ hhx]
    rcases mem_realVariety_bqpSystem_iff.mp hx 0 with h0 | h0 <;>
      rcases mem_realVariety_bqpSystem_iff.mp hx 1 with h1 | h1
    · left; ext i j; fin_cases i <;> fin_cases j <;>
        simp [bqpCoordFinTwoEquiv, bqpSignWeight, h0, h1]
    · right; right; right; ext i j; fin_cases i <;> fin_cases j <;>
        simp [bqpCoordFinTwoEquiv, bqpSignWeight, h0, h1]
    · right; right; left; ext i j; fin_cases i <;> fin_cases j <;>
        simp [bqpCoordFinTwoEquiv, bqpSignWeight, h0, h1]
    · right; left; ext i j; fin_cases i <;> fin_cases j <;>
        simp [bqpCoordFinTwoEquiv, bqpSignWeight, h0, h1]
  · have hof : ∀ x ∈ realVariety (bqpSystem 2),
        g.val = Matrix.diagonal ![x 0 * x 1, x 0, x 1] →
          ∃ h ∈ bqpSignGroup 2, reidx h = g := fun x hx hg ↦ by
      let z : Fin 2 → Multiplicative (ZMod 2) := fun i ↦
        Multiplicative.ofAdd (if x i = 1 then 0 else 1)
      have hz : ∀ i, zmodTwoSign (z i) = x i := zmodTwoSign_encode_eq hx
      refine ⟨bqpSignHom 2 z, ⟨z, rfl⟩, Units.ext ?_⟩
      rw [hreidx (bqpSignHom 2 z) _ rfl, hg]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [bqpCoordFinTwoEquiv, bqpSignWeight, hz]
    rintro (hg | hg | hg | hg)
    · exact hof ![1, 1] (mem_realVariety_bqpSystem_iff.mpr fun i ↦ by fin_cases i <;> simp)
        (by simpa using hg)
    · exact hof ![-1, -1] (mem_realVariety_bqpSystem_iff.mpr fun i ↦ by fin_cases i <;> simp)
        (by simpa using hg)
    · exact hof ![-1, 1] (mem_realVariety_bqpSystem_iff.mpr fun i ↦ by fin_cases i <;> simp)
        (by simpa using hg)
    · exact hof ![1, -1] (mem_realVariety_bqpSystem_iff.mpr fun i ↦ by fin_cases i <;> simp)
        (by simpa using hg)

/-- Flipping the sign of the off-diagonal entry $c_{12}$ preserves positive definiteness of a
$2 \times 2$ real symmetric matrix. -/
theorem posDef_finTwo_neg_offDiag_iff (c11 c12 c22 : ℝ) :
    (!![c11, c12; c12, c22]).PosDef ↔ (!![c11, -c12; -c12, c22]).PosDef := by
  have heq :
      Matrix.diagonal ![1, -1] * !![c11, c12; c12, c22] * Matrix.diagonal ![1, -1] =
        !![c11, -c12; -c12, c22] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [← heq]
  have hx : (![1, -1] : Fin 2 → ℝ) ∈ realVariety (bqpSystem 2) :=
    mem_realVariety_bqpSystem_iff.mpr fun i ↦ by fin_cases i <;> simp
  exact (posDef_diagonal_congr_iff hx).symm

end ExampleTwo

end Papers.arxiv_2211_05645
