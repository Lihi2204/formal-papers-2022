module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Julia Lindberg and Jose Israel Rodriguez, "Invariants of SDP exactness in quadratic programming",
arXiv:2211.05645 (v1), https://arxiv.org/abs/2211.05645. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05645.BinaryQuadratic
public import PaperLib.AlgebraicGeometry.Variety.AffineZariski

import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FinCases

/-!
# Polyhedral Cones and Pairwise Intersections for Binary Quadratic Programs

This module formalizes the open polyhedral cones $P_x$, global-minimizer containment
(`\label{prop:Px_global}`), Zariski-open density of generic BQP objectives, pairwise cone
intersections (`\label{prop:nontrivial_Px_intersect}`), and the complete classification of the
cone-overlap conjecture from Section 4.2 of Julia Lindberg and Jose Israel Rodriguez,
"Invariants of SDP exactness in quadratic programming" (`arXiv:2211.05645v1`), under standard
Lean axioms:

1. **Polyhedral cones $P_x$, global minimizers, and Zariski-open genericness**:
   - Linear forms `bqpLinearForm` and open polyhedral cones `bqpCone`, with spectrahedral shadow
     inclusion `spectrahedralShadow_subset_bqpCone`.
   - Single-coordinate negation `flipCoord`, exact objective increment `qcqpObj_flipCoord_sub`,
     and cone membership `mem_bqpCone_of_isUniqueGlobalMin` for strict global minimizers.
   - Generic BQP objectives `IsBqpGeneric`, existence and uniqueness of a strict global minimizer
     `existsUnique_globalMin_of_isBqpGeneric`, and Zariski openness and density
     (`isOpen_affineZariski_isBqpGeneric`, `dense_affineZariski_isBqpGeneric`,
     `nonempty_isBqpGeneric`).
2. **Pairwise intersections of $P_x$ (`\label{prop:nontrivial_Px_intersect}`)**:
   - Equivalence `bqpCone_inter_nonempty_iff_of_ne` for distinct $x \ne x' \in \{-1, +1\}^n$
     between $P_x \cap P_{x'} \ne \emptyset$ and Hamming distance at least `2`, full
     characterization `bqpCone_inter_nonempty_iff`, and self-intersection boundary witnesses
     `bqpCone_inter_self_nonempty_erratum` and `bqpCone_inter_self_nonempty_finTwo`.
3. **Complete characterization of maximum cone overlap**:
   - Formalization of `BqpMaxConeOverlapConjecture` and `BqpMaxConeOverlapUnrestricted`.
   - Proof for `1 ≤ n ≤ 3` (`bqpMaxConeOverlapConjecture_of_le_three`,
     `bqpMaxConeOverlapUnrestricted_of_le_three`), refutation for `n = 0`
     (`not_bqpMaxConeOverlapConjecture_zero`) and all `n ≥ 4` via an explicit generic objective
     attaining $\binom{2 \lfloor n/2 \rfloor}{\lfloor n/2 \rfloor} > n$ overlapping cones
     (`not_bqpMaxConeOverlapConjecture`), and sharp `iff` characterization
     `bqpMaxConeOverlapConjecture_iff`.

## Main declarations

- `Papers.«arxiv-2211.05645».bqpLinearForm`, `Papers.«arxiv-2211.05645».bqpCone`,
  `Papers.«arxiv-2211.05645».spectrahedralShadow_subset_bqpCone`,
  `Papers.«arxiv-2211.05645».flipCoord`, `Papers.«arxiv-2211.05645».qcqpObj_flipCoord_sub`,
  `Papers.«arxiv-2211.05645».mem_bqpCone_of_isUniqueGlobalMin`.
- `Papers.«arxiv-2211.05645».IsBqpGeneric`,
  `Papers.«arxiv-2211.05645».IsBqpGeneric.bqpLinearForm_ne_zero`,
  `Papers.«arxiv-2211.05645».existsUnique_globalMin_of_isBqpGeneric`,
  `Papers.«arxiv-2211.05645».SymmLinCoord`, `Papers.«arxiv-2211.05645».symmLinCoordEquiv`,
  `Papers.«arxiv-2211.05645».bqpGenericPoly`,
  `Papers.«arxiv-2211.05645».isOpen_affineZariski_isBqpGeneric`,
  `Papers.«arxiv-2211.05645».dense_affineZariski_isBqpGeneric`,
  `Papers.«arxiv-2211.05645».nonempty_isBqpGeneric`.
- `Papers.«arxiv-2211.05645».bqpCone_inter_nonempty_iff_of_ne`,
  `Papers.«arxiv-2211.05645».bqpCone_inter_nonempty_iff`,
  `Papers.«arxiv-2211.05645».bqpCone_inter_self_nonempty_erratum`,
  `Papers.«arxiv-2211.05645».bqpCone_inter_self_nonempty_finTwo`.
- `Papers.«arxiv-2211.05645».BqpMaxConeOverlapConjecture`,
  `Papers.«arxiv-2211.05645».BqpMaxConeOverlapUnrestricted`,
  `Papers.«arxiv-2211.05645».bqpMaxConeOverlapConjecture_of_le_three`,
  `Papers.«arxiv-2211.05645».not_bqpMaxConeOverlapConjecture_zero`,
  `Papers.«arxiv-2211.05645».bqpOverlapCounterexampleC`,
  `Papers.«arxiv-2211.05645».bqpOverlapCounterexamplec`,
  `Papers.«arxiv-2211.05645».isBqpGeneric_bqpOverlapCounterexample`,
  `Papers.«arxiv-2211.05645».not_bqpMaxConeOverlapConjecture`,
  `Papers.«arxiv-2211.05645».bqpMaxConeOverlapConjecture_iff`.

## Source correspondence

Compiled source: `arXiv:2211.05645v1` (`revision1-arxiv.tex`):
- Polyhedral cone definition and `\label{prop:Px_global}` (Section 4.2, lines 747–776):
  `bqpLinearForm`, `bqpCone`, `spectrahedralShadow_subset_bqpCone`, `flipCoord`,
  `qcqpObj_flipCoord_sub`, `mem_bqpCone_of_isUniqueGlobalMin`.
- Genericness remark (Section 4.2, lines 778–780): `IsBqpGeneric`,
  `existsUnique_globalMin_of_isBqpGeneric`, `isOpen_affineZariski_isBqpGeneric`,
  `dense_affineZariski_isBqpGeneric`, `nonempty_isBqpGeneric`.
- `\label{prop:nontrivial_Px_intersect}` (Section 4.2, lines 914–927):
  `bqpCone_inter_nonempty_iff_of_ne`, `bqpCone_inter_nonempty_iff`,
  `bqpCone_inter_self_nonempty_erratum`, `bqpCone_inter_self_nonempty_finTwo`.
- Cone-overlap conjecture (Section 4.2, lines 929–934): `BqpMaxConeOverlapConjecture`,
  `BqpMaxConeOverlapUnrestricted`, `bqpMaxConeOverlapConjecture_of_le_three`,
  `not_bqpMaxConeOverlapConjecture_zero`, `not_bqpMaxConeOverlapConjecture`,
  `bqpMaxConeOverlapConjecture_iff`.

## Formalization notes

- In `arXiv:2211.05645v1`, Section 4.2 (`\label{prop:nontrivial_Px_intersect}`, line 915 of
  `revision1-arxiv.tex`), the statement writes: "For fixed $x, x' \in \{-1, +1\}^n$,
  $P_x \cap P_{x'} \neq \emptyset$ if and only if $x'$ differs from $x$ in more than one place,"
  leaving the distinctness assumption $x \neq x'$ implicit: when $x = x'$, the intersection
  $P_x \cap P_x = P_x$ is nonempty (containing $(0, -x)$) even though $x$ and $x'$ differ in $0$
  coordinates. Here `bqpCone_inter_nonempty_iff_of_ne` proves the intended equivalence for distinct
  $x \neq x'$, `bqpCone_inter_nonempty_iff` gives the unconditional characterization for all
  $x, x' \in \{-1, +1\}^n$, and `bqpCone_inter_self_nonempty_erratum` together with
  `bqpCone_inter_self_nonempty_finTwo` record the $x = x'$ boundary case.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2211_05645

/-! ### Polyhedral cones $P_x$, global minimizers, and Zariski-open genericness -/

section BqpConesAndGlobalMin

private lemma univ_erase_eq_filter {n : ℕ} (i : Fin n) :
    Finset.univ.erase i = Finset.univ.filter (· ≠ i) := by
  ext k; simp

/-- The $j$-th linear functional $\ell_j(x) = -\frac{1}{x_j}(c_j + \sum_{i \ne j} C_{ij} x_i)$
defining the open polyhedral cone $P_x$. -/
noncomputable def bqpLinearForm {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    (x : Fin n → ℝ) (j : Fin n) : ℝ :=
  -(1 / x j) * (c j + ∑ i ∈ Finset.univ.filter (· ≠ j), C.toMatrix i j * x i)

/-- Definitional formula for `bqpLinearForm`. -/
lemma bqpLinearForm_def {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    (x : Fin n → ℝ) (j : Fin n) :
    bqpLinearForm C c x j =
      -(1 / x j) * (c j + ∑ i ∈ Finset.univ.filter (· ≠ j), C.toMatrix i j * x i) := (rfl)

/-- Applied formula for `bqpLinearForm`. -/
@[simp] lemma bqpLinearForm_apply {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    (x : Fin n → ℝ) (j : Fin n) :
    bqpLinearForm C c x j =
      -(1 / x j) * (c j + ∑ i ∈ Finset.univ.filter (· ≠ j), C.toMatrix i j * x i) := (rfl)

/-- The $j$-th diagonal entry of `bqpHessian C c x` equals `bqpLinearForm C c x j`. -/
lemma bqpHessian_diag_eq_bqpLinearForm {n : ℕ} (C : Matrix.SymmFrobenius (Fin n))
    (c : Fin n → ℝ) (x : Fin n → ℝ) (j : Fin n) :
    bqpHessian C c x j j = bqpLinearForm C c x j := by
  rw [bqpHessian_apply_diag, bqpLinearForm_apply]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [C.toMatrix_apply_comm j i]

/-- The open polyhedral cone $P_x = \{(C, c) \mid \forall j, \ell_j(x) > 0\}$. -/
def bqpCone (n : ℕ) (x : Fin n → ℝ) : Set (Matrix.SymmFrobenius (Fin n) × (Fin n → ℝ)) :=
  { p | ∀ j : Fin n, 0 < bqpLinearForm p.1 p.2 x j }

/-- Definitional formula for `bqpCone`. -/
lemma bqpCone_def (n : ℕ) (x : Fin n → ℝ) :
    bqpCone n x = { p | ∀ j : Fin n, 0 < bqpLinearForm p.1 p.2 x j } := (rfl)

/-- Membership characterization for `bqpCone`. -/
@[simp] lemma mem_bqpCone_iff {n : ℕ} {x : Fin n → ℝ}
    {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ} :
    (C, c) ∈ bqpCone n x ↔ ∀ j : Fin n, 0 < bqpLinearForm C c x j := Iff.rfl

/-- Every spectrahedral shadow $S_x$ is contained in the polyhedral cone $P_x$. -/
theorem spectrahedralShadow_subset_bqpCone {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ realVariety (bqpSystem n)) :
    spectrahedralShadow (bqpSystem n) x ⊆ bqpCone n x := by
  rintro ⟨C, c⟩ hmem j
  have hpos := (mem_spectrahedralShadow_bqpSystem_iff hx).mp hmem
  rw [← bqpHessian_diag_eq_bqpLinearForm]
  exact hpos.diag_pos

/-- Coordinate flip $\hat{x}$ obtained from $x$ by negating the $k$-th entry. -/
def flipCoord {n : ℕ} (x : Fin n → ℝ) (k : Fin n) : Fin n → ℝ :=
  Function.update x k (-x k)

/-- Definitional formula for `flipCoord`. -/
lemma flipCoord_def {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    flipCoord x k = Function.update x k (-x k) := (rfl)

/-- The $k$-th entry of `flipCoord x k` is `-x k`. -/
@[simp] lemma flipCoord_apply_same {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    flipCoord x k k = -x k := by
  simp [flipCoord]

/-- Every entry `i ≠ k` of `flipCoord x k` equals `x i`. -/
@[simp] lemma flipCoord_apply_ne {n : ℕ} (x : Fin n → ℝ) {k i : Fin n} (hik : i ≠ k) :
    flipCoord x k i = x i := by
  simp [flipCoord, hik]

/-- Flipping one coordinate of $x \in \{-1, +1\}^n$ remains in $\{-1, +1\}^n$. -/
lemma flipCoord_mem_realVariety_bqpSystem {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ realVariety (bqpSystem n)) (k : Fin n) :
    flipCoord x k ∈ realVariety (bqpSystem n) := by
  rw [mem_realVariety_bqpSystem_iff]
  intro i
  by_cases hik : i = k
  · subst hik
    rw [flipCoord_apply_same]
    rcases mem_realVariety_bqpSystem_iff.mp hx i with h | h <;> simp [h]
  · rw [flipCoord_apply_ne _ hik]
    exact mem_realVariety_bqpSystem_iff.mp hx i

/-- For $x \in \{-1, +1\}^n$, `flipCoord x k` differs from `x`. -/
lemma flipCoord_ne_self {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ realVariety (bqpSystem n))
    (k : Fin n) : flipCoord x k ≠ x := fun h ↦ by
  have hk := congrFun h k
  rw [flipCoord_apply_same] at hk
  exact realVariety_bqpSystem_ne_zero hx k (by linarith)

/-- Exact objective increment under flipping coordinate $k$ on $x \in \{-1, +1\}^n$:
$f_0(\hat{x}) - f_0(x) = 4 \ell_k(x)$. -/
theorem qcqpObj_flipCoord_sub {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    {x : Fin n → ℝ} (hx : x ∈ realVariety (bqpSystem n)) (k : Fin n) :
    qcqpObj C c (flipCoord x k) - qcqpObj C c x = 4 * bqpLinearForm C c x k := by
  let S : Finset (Fin n) := Finset.univ.filter (· ≠ k)
  have hsplit : ∀ y : Fin n → ℝ,
      dotProduct y (C.toMatrix.mulVec y) =
        y k * (C.toMatrix k k * y k) +
          (y k * ∑ j ∈ S, C.toMatrix k j * y j + y k * ∑ i ∈ S, C.toMatrix i k * y i) +
          ∑ i ∈ S, y i * ∑ j ∈ S, C.toMatrix i j * y j := fun y ↦ by
    simp only [dotProduct, Matrix.mulVec]
    have h1 := Finset.add_sum_erase Finset.univ (fun i ↦ y i * ∑ j : Fin n, C.toMatrix i j * y j)
      (Finset.mem_univ k)
    have h2 := Finset.add_sum_erase Finset.univ (fun j ↦ C.toMatrix k j * y j) (Finset.mem_univ k)
    have h3 : ∀ i ∈ S,
        (y i * ∑ j : Fin n, C.toMatrix i j * y j) =
          y i * (C.toMatrix i k * y k) + y i * ∑ j ∈ S, C.toMatrix i j * y j := fun i _ ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), univ_erase_eq_filter, mul_add]
    rw [← h1, ← h2, univ_erase_eq_filter]
    change y k * (C.toMatrix k k * y k + ∑ j ∈ S, C.toMatrix k j * y j) +
      ∑ i ∈ S, y i * ∑ j : Fin n, C.toMatrix i j * y j = _
    rw [Finset.sum_congr rfl h3, Finset.sum_add_distrib]
    have hswap : ∑ i ∈ S, y i * (C.toMatrix i k * y k) = y k * ∑ i ∈ S, C.toMatrix i k * y i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hswap]; ring
  have hyS : ∀ i ∈ S, flipCoord x k i = x i := fun i hi ↦
    flipCoord_apply_ne x (Finset.mem_filter.mp hi).2
  have hlin : (2 * dotProduct c (flipCoord x k)) - (2 * dotProduct c x) = -4 * x k * c k := by
    simp only [dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k), univ_erase_eq_filter]
    have htail :
        ∑ i ∈ S, c i * flipCoord x k i = ∑ i ∈ S, c i * x i :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hyS i hi]
    rw [htail, flipCoord_apply_same]; ring
  have hq : dotProduct (flipCoord x k) (C.toMatrix.mulVec (flipCoord x k)) -
      dotProduct x (C.toMatrix.mulVec x) = -4 * x k * ∑ i ∈ S, C.toMatrix i k * x i := by
    rw [hsplit (flipCoord x k), hsplit x, flipCoord_apply_same]
    have hs1 : ∑ j ∈ S, C.toMatrix k j * flipCoord x k j = ∑ j ∈ S, C.toMatrix k j * x j :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hyS j hj]
    have hs2 : ∑ i ∈ S, C.toMatrix i k * flipCoord x k i = ∑ i ∈ S, C.toMatrix i k * x i :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hyS i hi]
    have hs3 : ∑ i ∈ S, flipCoord x k i * ∑ j ∈ S, C.toMatrix i j * flipCoord x k j =
        ∑ i ∈ S, x i * ∑ j ∈ S, C.toMatrix i j * x j :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [hyS i hi]; congr 1; exact Finset.sum_congr rfl fun j hj ↦ by rw [hyS j hj]
    have hsymm : ∑ j ∈ S, C.toMatrix k j * x j = ∑ i ∈ S, C.toMatrix i k * x i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [C.toMatrix_apply_comm]
    rw [hs1, hs2, hs3, hsymm]; ring
  rw [qcqpObj_def, qcqpObj_def, bqpLinearForm_apply, realVariety_bqpSystem_one_div hx k]
  linarith [hq, hlin]

/-- If $x^* \in \{-1, +1\}^n$ is a strict global minimizer of `qcqpObj C c` on `{-1, +1}^n`, then
$(C, c) \in P_{x^*}$. -/
theorem mem_bqpCone_of_isUniqueGlobalMin {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)}
    {c : Fin n → ℝ} {xStar : Fin n → ℝ} (hx : xStar ∈ realVariety (bqpSystem n))
    (hmin : ∀ y ∈ realVariety (bqpSystem n), y ≠ xStar → qcqpObj C c xStar < qcqpObj C c y) :
    (C, c) ∈ bqpCone n xStar := by
  intro k
  have hlt := hmin (flipCoord xStar k) (flipCoord_mem_realVariety_bqpSystem hx k)
    (flipCoord_ne_self hx k)
  have hdiff : 0 < qcqpObj C c (flipCoord xStar k) - qcqpObj C c xStar := sub_pos.mpr hlt
  rw [qcqpObj_flipCoord_sub C c hx k] at hdiff
  linarith

/-- An objective pair `(C, c)` is generic for BQP if distinct binary points have distinct
objective values. -/
def IsBqpGeneric {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) : Prop :=
  ∀ x ∈ realVariety (bqpSystem n), ∀ y ∈ realVariety (bqpSystem n),
    x ≠ y → qcqpObj C c x ≠ qcqpObj C c y

/-- Definitional formula for `IsBqpGeneric`. -/
lemma isBqpGeneric_def {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) :
    IsBqpGeneric C c ↔
      ∀ x ∈ realVariety (bqpSystem n), ∀ y ∈ realVariety (bqpSystem n),
        x ≠ y → qcqpObj C c x ≠ qcqpObj C c y := Iff.rfl

/-- For any generic objective `(C, c)`, every linear form `bqpLinearForm C c x k` is nonzero. -/
theorem IsBqpGeneric.bqpLinearForm_ne_zero {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)}
    {c : Fin n → ℝ} (hg : IsBqpGeneric C c) {x : Fin n → ℝ}
    (hx : x ∈ realVariety (bqpSystem n)) (k : Fin n) :
    bqpLinearForm C c x k ≠ 0 := by
  intro h0
  have hne := hg (flipCoord x k) (flipCoord_mem_realVariety_bqpSystem hx k) x hx
    (flipCoord_ne_self hx k)
  have hdiff := qcqpObj_flipCoord_sub C c hx k
  rw [h0, mul_zero, sub_eq_zero] at hdiff
  exact hne hdiff

/-- Every generic BQP objective `(C, c)` admits a unique strict global minimizer
$x^* \in \{-1, +1\}^n$. -/
theorem existsUnique_globalMin_of_isBqpGeneric {n : ℕ}
    {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ} (hg : IsBqpGeneric C c) :
    ∃! xStar : Fin n → ℝ,
      xStar ∈ realVariety (bqpSystem n) ∧
        ∀ y ∈ realVariety (bqpSystem n), y ≠ xStar → qcqpObj C c xStar < qcqpObj C c y := by
  have hne : (Finset.univ : Finset (realVariety (bqpSystem n))).Nonempty :=
    ⟨⟨fun _ ↦ 1, mem_realVariety_bqpSystem_iff.mpr fun _ ↦ Or.inl rfl⟩, Finset.mem_univ _⟩
  obtain ⟨z, _, hzmin⟩ := Finset.exists_min_image
    (Finset.univ : Finset (realVariety (bqpSystem n)))
    (fun w : realVariety (bqpSystem n) ↦ qcqpObj C c w.1) hne
  refine ⟨z.1, ⟨z.2, fun y hy hyz ↦ ?_⟩, fun y ⟨hy, hymin⟩ ↦ ?_⟩
  · exact lt_of_le_of_ne (hzmin ⟨y, hy⟩ (Finset.mem_univ _))
      (hg z.1 z.2 y hy hyz.symm)
  · by_contra hne'
    exact lt_asymm (hymin z.1 z.2 (Ne.symm hne'))
      (lt_of_le_of_ne (hzmin ⟨y, hy⟩ (Finset.mem_univ _)) (hg z.1 z.2 y hy (Ne.symm hne')))

/-- Affine coordinate index type `{ p : Fin n × Fin n // p.1 ≤ p.2 } ⊕ Fin n` parameterizing
$\mathrm{Sym}_n(\mathbb{R}) \times \mathbb{R}^n$. -/
abbrev SymmLinCoord (n : ℕ) : Type :=
  { p : Fin n × Fin n // p.1 ≤ p.2 } ⊕ Fin n

private def symmLinCoordMat {n : ℕ} (v : SymmLinCoord n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if h : i ≤ j then v (Sum.inl ⟨(i, j), h⟩)
    else v (Sum.inl ⟨(j, i), le_of_not_ge h⟩)

private lemma isSymm_symmLinCoordMat {n : ℕ} (v : SymmLinCoord n → ℝ) :
    (symmLinCoordMat v).IsSymm := by
  ext i j
  simp only [symmLinCoordMat, Matrix.transpose_apply, Matrix.of_apply]
  by_cases h1 : i ≤ j
  · by_cases h2 : j ≤ i
    · have hij : i = j := le_antisymm h1 h2; subst hij; simp
    · simp [h1, h2]
  · simp [h1, le_of_not_ge h1]

/-- Linear equivalence identifying $\mathrm{Sym}_n(\mathbb{R}) \times \mathbb{R}^n$ with
`SymmLinCoord n → ℝ`. -/
noncomputable def symmLinCoordEquiv (n : ℕ) :
    (Matrix.SymmFrobenius (Fin n) × (Fin n → ℝ)) ≃ₗ[ℝ] (SymmLinCoord n → ℝ) where
  toFun p := Sum.elim (fun q ↦ p.1.toMatrix q.1.1 q.1.2) p.2
  invFun v :=
    (Matrix.SymmFrobenius.ofIsSymm (symmLinCoordMat v) (isSymm_symmLinCoordMat v),
      fun i ↦ v (Sum.inr i))
  map_add' _ _ := funext fun k ↦ by cases k <;> rfl
  map_smul' _ _ := funext fun k ↦ by cases k <;> rfl
  left_inv p := Prod.ext (Matrix.SymmFrobenius.toMatrix_injective <| by
    ext i j
    simp only [Matrix.SymmFrobenius.toMatrix_ofIsSymm, symmLinCoordMat, Matrix.of_apply]
    split_ifs with h
    · rfl
    · exact p.1.toMatrix_apply_comm j i) rfl
  right_inv v := funext fun k ↦ by
    rcases k with ⟨⟨i, j⟩, hij⟩ | i
    · simp [symmLinCoordMat, hij]
    · rfl

private lemma sum_prod_symm_eq {n : ℕ} (g : Fin n → Fin n → ℝ) (hg : ∀ i j, g i j = g j i) :
    (∑ i : Fin n, ∑ j : Fin n, g i j) =
      ∑ p : { p : Fin n × Fin n // p.1 ≤ p.2 },
        (if p.1.1 = p.1.2 then (1 : ℝ) else 2) * g p.1.1 p.1.2 := by
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  have hsub :
      (∑ p : { p : Fin n × Fin n // p.1 ≤ p.2 },
        (if p.1.1 = p.1.2 then (1 : ℝ) else 2) * g p.1.1 p.1.2) =
      ∑ p ∈ S, (if p.1 = p.2 then (1 : ℝ) else 2) * g p.1 p.2 :=
    (Finset.sum_subtype S (fun p ↦ by simp [S])
      (fun p ↦ (if p.1 = p.2 then (1 : ℝ) else 2) * g p.1 p.2)).symm
  rw [hsub, Finset.sum_filter, ← Fintype.sum_prod_type']
  have hswap :
      (∑ p : Fin n × Fin n, if p.2 < p.1 then g p.1 p.2 else 0) =
        ∑ p : Fin n × Fin n, if p.1 < p.2 then g p.1 p.2 else 0 :=
    Fintype.sum_equiv (Equiv.prodComm (Fin n) (Fin n)) _ _ fun p ↦ by
      by_cases hp : p.2 < p.1 <;> simp [hp, hg p.1 p.2]
  have hsum :
      (∑ p : Fin n × Fin n, g p.1 p.2) =
        (∑ p : Fin n × Fin n, if p.1 < p.2 then g p.1 p.2 else 0) +
        (∑ p : Fin n × Fin n, if p.1 = p.2 then g p.1 p.2 else 0) +
        (∑ p : Fin n × Fin n, if p.2 < p.1 then g p.1 p.2 else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [h, ne_of_lt h, not_lt.mpr h.le]
    · simp [h]
    · simp [h, ne_of_gt h, not_lt.mpr h.le]
  rw [hsum, hswap, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases lt_trichotomy p.1 p.2 with h | h | h
  · simp [h, h.le, ne_of_lt h]; ring
  · simp [h]
  · simp [not_le.mpr h, not_lt.mpr h.le, ne_of_gt h]

/-- Polynomial on `SymmLinCoord n` computing `qcqpObj C c x - qcqpObj C c y`. -/
noncomputable def bqpDiffPoly {n : ℕ} (x y : Fin n → ℝ) : MvPolynomial (SymmLinCoord n) ℝ :=
  ∑ i : Fin n, MvPolynomial.C (2 * (x i - y i)) * MvPolynomial.X (Sum.inr i) +
    ∑ p : { p : Fin n × Fin n // p.1 ≤ p.2 },
      MvPolynomial.C
        ((if p.1.1 = p.1.2 then (1 : ℝ) else 2) * (x p.1.1 * x p.1.2 - y p.1.1 * y p.1.2)) *
        MvPolynomial.X (Sum.inl p)

/-- Evaluating `bqpDiffPoly x y` at `symmLinCoordEquiv n (C, c)` computes
`qcqpObj C c x - qcqpObj C c y`. -/
lemma eval_bqpDiffPoly {n : ℕ} (x y : Fin n → ℝ)
    (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) :
    MvPolynomial.eval (symmLinCoordEquiv n (C, c)) (bqpDiffPoly x y) =
      qcqpObj C c x - qcqpObj C c y := by
  rw [bqpDiffPoly, map_add, map_sum, map_sum]
  simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, symmLinCoordEquiv,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr, Sum.elim_inl]
  have hquad : ∀ z : Fin n → ℝ,
      dotProduct z (C.toMatrix.mulVec z) =
        ∑ p : { p : Fin n × Fin n // p.1 ≤ p.2 },
          (if p.1.1 = p.1.2 then (1 : ℝ) else 2) * (z p.1.1 * z p.1.2) *
            C.toMatrix p.1.1 p.1.2 := fun z ↦ by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [sum_prod_symm_eq (fun i j ↦ z i * (C.toMatrix i j * z j))
      (fun i j ↦ by rw [C.toMatrix_apply_comm]; ring)]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [qcqpObj_def, qcqpObj_def, hquad x, hquad y]
  simp only [dotProduct]
  have hl :
      (∑ i : Fin n, 2 * (x i - y i) * c i) =
        2 * (∑ i : Fin n, c i * x i) - 2 * (∑ i : Fin n, c i * y i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hq :
      (∑ p : { p : Fin n × Fin n // p.1 ≤ p.2 },
        (if p.1.1 = p.1.2 then (1 : ℝ) else 2) * (x p.1.1 * x p.1.2 - y p.1.1 * y p.1.2) *
          C.toMatrix p.1.1 p.1.2) =
      (∑ p : { p : Fin n × Fin n // p.1 ≤ p.2 },
        (if p.1.1 = p.1.2 then (1 : ℝ) else 2) * (x p.1.1 * x p.1.2) * C.toMatrix p.1.1 p.1.2) -
      (∑ p : { p : Fin n × Fin n // p.1 ≤ p.2 },
        (if p.1.1 = p.1.2 then (1 : ℝ) else 2) * (y p.1.1 * y p.1.2) *
          C.toMatrix p.1.1 p.1.2) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hl, hq]; ring

/-- For distinct vectors `x ≠ y`, the linear difference polynomial `bqpDiffPoly x y` is nonzero. -/
lemma bqpDiffPoly_ne_zero {n : ℕ} {x y : Fin n → ℝ} (hxy : x ≠ y) :
    bqpDiffPoly x y ≠ 0 := by
  have hi : ∃ i : Fin n, x i ≠ y i := by
    by_contra h; push Not at h; exact hxy (funext h)
  obtain ⟨i₀, hi₀⟩ := hi
  let v : SymmLinCoord n → ℝ := fun k ↦ if k = Sum.inr i₀ then 1 else 0
  intro h0
  have hev : MvPolynomial.eval v (bqpDiffPoly x y) = 0 := by rw [h0, map_zero]
  rw [bqpDiffPoly, map_add, map_sum, map_sum] at hev
  simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, v] at hev
  have hsum1 :
      (∑ i : Fin n, 2 * (x i - y i) * if (Sum.inr i : SymmLinCoord n) = Sum.inr i₀ then 1 else 0) =
        2 * (x i₀ - y i₀) := by
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hii; simp [hii]
    · intro hm; exact (hm (Finset.mem_univ i₀)).elim
  have hsum2 :
      (∑ p : { p : Fin n × Fin n // p.1 ≤ p.2 },
        (if p.1.1 = p.1.2 then (1 : ℝ) else 2) * (x p.1.1 * x p.1.2 - y p.1.1 * y p.1.2) *
          if (Sum.inl p : SymmLinCoord n) = Sum.inr i₀ then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ by simp
  rw [hsum1, hsum2, add_zero] at hev
  exact hi₀ (sub_eq_zero.mp ((mul_eq_zero.mp hev).resolve_left (by norm_num)))

/-- Single nonzero polynomial on `SymmLinCoord n` whose nonvanishing characterizes
`IsBqpGeneric`. -/
noncomputable def bqpGenericPoly (n : ℕ) : MvPolynomial (SymmLinCoord n) ℝ :=
  ∏ p ∈
    (Finset.univ : Finset (realVariety (bqpSystem n) × realVariety (bqpSystem n))).filter
      (fun p ↦ p.1 ≠ p.2),
    bqpDiffPoly p.1.1 p.2.1

/-- `bqpGenericPoly n` is a nonzero polynomial for every `n : ℕ`. -/
theorem bqpGenericPoly_ne_zero (n : ℕ) : bqpGenericPoly n ≠ 0 := by
  rw [bqpGenericPoly, Finset.prod_ne_zero_iff]
  intro p hp
  exact bqpDiffPoly_ne_zero (fun h ↦ (Finset.mem_filter.mp hp).2 (Subtype.ext h))

/-- Nonvanishing of `bqpGenericPoly n` at `v` characterizes `IsBqpGeneric` on
`(symmLinCoordEquiv n).symm v`. -/
lemma eval_bqpGenericPoly_ne_zero_iff {n : ℕ} (v : SymmLinCoord n → ℝ) :
    MvPolynomial.eval v (bqpGenericPoly n) ≠ 0 ↔
      IsBqpGeneric ((symmLinCoordEquiv n).symm v).1 ((symmLinCoordEquiv n).symm v).2 := by
  rw [bqpGenericPoly, map_prod, Finset.prod_ne_zero_iff]
  have hv : v = symmLinCoordEquiv n ((symmLinCoordEquiv n).symm v) :=
    ((symmLinCoordEquiv n).apply_symm_apply v).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, isBqpGeneric_def]
  constructor
  · intro h x hx y hy hxy
    have hp := h (⟨x, hx⟩, ⟨y, hy⟩) fun heq ↦ hxy (congrArg Subtype.val heq)
    rw [hv, eval_bqpDiffPoly] at hp
    exact sub_ne_zero.mp hp
  · intro h ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ hxy
    rw [hv, eval_bqpDiffPoly]
    exact sub_ne_zero.mpr (h x hx y hy fun heq ↦ hxy (Subtype.ext heq))

/-- In the classical affine Zariski topology on `SymmLinCoord n → ℝ`, the locus of generic
objective functions `IsBqpGeneric` is Zariski-open. -/
theorem isOpen_affineZariski_isBqpGeneric (n : ℕ) :
    @IsOpen (SymmLinCoord n → ℝ) (AlgebraicGeometry.affineZariskiTopology ℝ (SymmLinCoord n))
      { v | IsBqpGeneric ((symmLinCoordEquiv n).symm v).1 ((symmLinCoordEquiv n).symm v).2 } := by
  rw [AlgebraicGeometry.isOpen_affineZariski_iff]
  refine ⟨Ideal.span {bqpGenericPoly n}, ?_⟩
  ext v
  rw [MvPolynomial.zeroLocus_span, Set.mem_compl_iff]
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq]
  change MvPolynomial.eval v (bqpGenericPoly n) = 0 ↔
    ¬ IsBqpGeneric ((symmLinCoordEquiv n).symm v).1 ((symmLinCoordEquiv n).symm v).2
  exact (not_iff_comm.mp (eval_bqpGenericPoly_ne_zero_iff v)).symm

/-- In `SymmLinCoord n → ℝ`, the locus of generic objective functions `IsBqpGeneric` is
Zariski-dense (hence nonempty, and its complement is a proper Zariski-closed set). -/
theorem dense_affineZariski_isBqpGeneric (n : ℕ) :
    @Dense (SymmLinCoord n → ℝ) (AlgebraicGeometry.affineZariskiTopology ℝ (SymmLinCoord n))
      { v | IsBqpGeneric ((symmLinCoordEquiv n).symm v).1 ((symmLinCoordEquiv n).symm v).2 } := by
  rw [AlgebraicGeometry.dense_affineZariski_iff_vanishingIdeal_eq_bot, eq_bot_iff]
  intro q hq
  have hmul : q * bqpGenericPoly n ∈
      MvPolynomial.vanishingIdeal ℝ (Set.univ : Set (SymmLinCoord n → ℝ)) := by
    intro v _
    rw [map_mul]
    change MvPolynomial.eval v q * MvPolynomial.eval v (bqpGenericPoly n) = 0
    by_cases hv : MvPolynomial.eval v (bqpGenericPoly n) = 0
    · rw [hv, mul_zero]
    · have hv' : MvPolynomial.eval v q = 0 := hq v ((eval_bqpGenericPoly_ne_zero_iff v).mp hv)
      rw [hv', zero_mul]
  rw [MvPolynomial.vanishingIdeal_univ, Ideal.mem_bot, mul_eq_zero] at hmul
  exact hmul.elim id fun h0 ↦ (bqpGenericPoly_ne_zero n h0).elim

/-- Generic objective functions `(C, c)` exist for every `n : ℕ`. -/
theorem nonempty_isBqpGeneric (n : ℕ) :
    ∃ (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ), IsBqpGeneric C c := by
  have hd := dense_affineZariski_isBqpGeneric n
  let _ : TopologicalSpace (SymmLinCoord n → ℝ) :=
    AlgebraicGeometry.affineZariskiTopology ℝ (SymmLinCoord n)
  obtain ⟨v, hv⟩ := hd.nonempty
  exact ⟨((symmLinCoordEquiv n).symm v).1, ((symmLinCoordEquiv n).symm v).2, hv⟩

end BqpConesAndGlobalMin

/-! ### Pairwise cone intersections and diagonal boundary case -/

section BqpConeIntersections

/-- For distinct $x \ne x'$ in $\{-1, +1\}^n$, $P_x \cap P_{x'} \ne \emptyset$ if and only if
$x$ and $x'$ differ in at least two coordinates. -/
theorem bqpCone_inter_nonempty_iff_of_ne {n : ℕ} {x x' : Fin n → ℝ}
    (hx : x ∈ realVariety (bqpSystem n)) (hx' : x' ∈ realVariety (bqpSystem n))
    (hne : x ≠ x') :
    (bqpCone n x ∩ bqpCone n x').Nonempty ↔
      2 ≤ (Finset.univ.filter fun i : Fin n ↦ x i ≠ x' i).card := by
  let D := Finset.univ.filter fun i : Fin n ↦ x i ≠ x' i
  have hDne : D.Nonempty := by
    by_contra hD
    rw [Finset.not_nonempty_iff_eq_empty] at hD
    apply hne; ext i
    by_contra hi
    have : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [hD] at this; exact Finset.notMem_empty i this
  refine ⟨fun ⟨⟨C, c⟩, hcx, hcx'⟩ ↦ ?_, fun h2 ↦ ?_⟩
  · by_contra hlt
    push Not at hlt
    change D.card < 2 at hlt
    have h1 : D.card = 1 := by have hpos : 1 ≤ D.card := Finset.one_le_card.mpr hDne; omega
    obtain ⟨k, hkD⟩ := Finset.card_eq_one.mp h1
    have hkmem : k ∈ D := hkD ▸ Finset.mem_singleton_self k
    have hxk : x k ≠ x' k := (Finset.mem_filter.mp hkmem).2
    have hxk_neg : x' k = -x k := by
      rcases mem_realVariety_bqpSystem_iff.mp hx k with h | h <;>
        rcases mem_realVariety_bqpSystem_iff.mp hx' k with h' | h' <;> simp_all
    have hother : ∀ i : Fin n, i ≠ k → x' i = x i := fun i hik ↦ by
      by_contra hdiff
      have hiD : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ i, Ne.symm hdiff⟩
      rw [hkD, Finset.mem_singleton] at hiD; exact hik hiD
    have hpos1 : 0 < bqpLinearForm C c x k := hcx k
    have hpos2 : 0 < bqpLinearForm C c x' k := hcx' k
    have hneg : bqpLinearForm C c x' k = -bqpLinearForm C c x k := by
      rw [bqpLinearForm_apply, bqpLinearForm_apply, hxk_neg]
      have hsum :
          (∑ i ∈ Finset.univ.filter (· ≠ k), C.toMatrix i k * x' i) =
            ∑ i ∈ Finset.univ.filter (· ≠ k), C.toMatrix i k * x i :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hother i (Finset.mem_filter.mp hi).2]
      rw [hsum]; ring
    linarith
  · let Cmat : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j ↦
        if i ≠ j ∧ x i * x j = x' i * x' j then -(x i * x j) else 0
    have hCsymm : Cmat.IsSymm := by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.of_apply, Cmat]
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij, Ne.symm hij, mul_comm (x j) (x i), mul_comm (x' j) (x' i)]
    let C : Matrix.SymmFrobenius (Fin n) := Matrix.SymmFrobenius.ofIsSymm Cmat hCsymm
    let c : Fin n → ℝ := fun i ↦ if x i = x' i then -x i else 0
    have hcheck : ∀ y ∈ realVariety (bqpSystem n),
        (∀ i, x i = x' i → y i = x i) →
        (∀ i j, x j * x i = x' j * x' i → y j * y i = x j * x i) →
        ∀ i : Fin n, 0 < bqpLinearForm C c y i := by
      intro y hy hy1 hy2 i
      rw [bqpLinearForm_apply, realVariety_bqpSystem_one_div hy i]
      have hc : -y i * c i = if x i = x' i then 1 else 0 := by
        dsimp [c]
        split_ifs with h
        · rw [hy1 i h]; simpa using realVariety_bqpSystem_mul_self hx i
        · ring
      have hterm : ∀ j ∈ Finset.univ.filter (· ≠ i),
          -y i * (C.toMatrix j i * y j) =
            if x j * x i = x' j * x' i then 1 else 0 := fun j hj ↦ by
        have hji : j ≠ i := (Finset.mem_filter.mp hj).2
        simp only [C, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.of_apply, Cmat, hji, ne_eq,
          not_false_eq_true, true_and]
        split_ifs with h
        · calc -y i * (-(x j * x i) * y j)
            _ = (x j * x i) * (y j * y i) := by ring
            _ = (x j * x i) * (x j * x i) := by rw [hy2 i j h]
            _ = (x j * x j) * (x i * x i) := by ring
            _ = 1 := by
                rw [realVariety_bqpSystem_mul_self hx j, realVariety_bqpSystem_mul_self hx i,
                  mul_one]
        · ring
      rw [mul_add, Finset.mul_sum, hc, Finset.sum_congr rfl hterm]
      by_cases heq : x i = x' i
      · rw [ite_eq_left heq]
        have hnonneg : 0 ≤ ∑ j ∈ Finset.univ.filter (· ≠ i),
            if x j * x i = x' j * x' i then (1 : ℝ) else 0 :=
          Finset.sum_nonneg fun j _ ↦ by split_ifs <;> norm_num
        linarith
      · have hne_mem : (D.erase i).Nonempty := by
          rw [← Finset.card_pos]
          have h2D : 2 ≤ D.card := h2
          have hcard : D.card - 1 ≤ (D.erase i).card := Finset.pred_card_le_card_erase
          omega
        obtain ⟨j, hj⟩ := hne_mem
        have hj' := Finset.mem_erase.mp hj
        have hji : j ≠ i := hj'.1
        have hxj : x j ≠ x' j := (Finset.mem_filter.mp hj'.2).2
        have hxi_neg : x' i = -x i := by
          rcases mem_realVariety_bqpSystem_iff.mp hx i with h | h <;>
            rcases mem_realVariety_bqpSystem_iff.mp hx' i with h' | h' <;>
            rw [h, h'] at heq ⊢ <;> first | exact absurd rfl heq | norm_num
        have hxj_neg : x' j = -x j := by
          rcases mem_realVariety_bqpSystem_iff.mp hx j with h | h <;>
            rcases mem_realVariety_bqpSystem_iff.mp hx' j with h' | h' <;>
            simp only [h, h'] at hxj ⊢ <;> first | exact absurd rfl hxj | norm_num
        have hprod : x j * x i = x' j * x' i := by rw [hxi_neg, hxj_neg]; ring
        have hjf : j ∈ Finset.univ.filter (· ≠ i) := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩
        have hle :
            (if x j * x i = x' j * x' i then (1 : ℝ) else 0) ≤
              ∑ k ∈ Finset.univ.filter (· ≠ i),
                if x k * x i = x' k * x' i then (1 : ℝ) else 0 :=
          Finset.single_le_sum
            (f := fun k : Fin n ↦ if x k * x i = x' k * x' i then (1 : ℝ) else 0)
            (fun k _ ↦ by split_ifs <;> norm_num) hjf
        rw [ite_eq_left hprod] at hle
        rw [ite_eq_right heq, zero_add]
        linarith
    refine ⟨(C, c), ?_, ?_⟩
    · exact hcheck x hx (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    · exact hcheck x' hx' (fun i h ↦ h.symm) (fun i j h ↦ h.symm)

/-- Full characterization of nonempty pairwise cone intersection for arbitrary
$x, x' \in \{-1, +1\}^n$. -/
theorem bqpCone_inter_nonempty_iff {n : ℕ} {x x' : Fin n → ℝ}
    (hx : x ∈ realVariety (bqpSystem n)) (hx' : x' ∈ realVariety (bqpSystem n)) :
    (bqpCone n x ∩ bqpCone n x').Nonempty ↔
      x = x' ∨ 2 ≤ (Finset.univ.filter fun i : Fin n ↦ x i ≠ x' i).card := by
  by_cases heq : x = x'
  · subst heq
    refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ?_⟩
    refine ⟨(0, -x), ?_, ?_⟩ <;> intro j <;>
      rw [bqpLinearForm_apply, realVariety_bqpSystem_one_div hx j] <;>
      simp [realVariety_bqpSystem_mul_self hx j]
  · simp only [heq, false_or]
    exact bqpCone_inter_nonempty_iff_of_ne hx hx' heq

/-- Diagonal self-intersection boundary witness: for every `n : ℕ`, `x = fun _ ↦ 1` has
`bqpCone n x ∩ bqpCone n x` nonempty even though `x` and `x` differ in `0` coordinates. -/
theorem bqpCone_inter_self_nonempty_erratum (n : ℕ) :
    let x : Fin n → ℝ := fun _ ↦ 1
    x ∈ realVariety (bqpSystem n) ∧
      (bqpCone n x ∩ bqpCone n x).Nonempty ∧
      (Finset.univ.filter fun i : Fin n ↦ x i ≠ x i).card = 0 := by
  refine ⟨mem_realVariety_bqpSystem_iff.mpr fun _ ↦ Or.inl rfl, ?_, by simp⟩
  exact (bqpCone_inter_nonempty_iff
    (mem_realVariety_bqpSystem_iff.mpr fun _ ↦ Or.inl rfl)
    (mem_realVariety_bqpSystem_iff.mpr fun _ ↦ Or.inl rfl)).mpr (Or.inl rfl)

/-- Concrete `n = 2` instance of `bqpCone_inter_self_nonempty_erratum` on the non-degenerate
hypercube $\{-1, +1\}^2$: `x = ![1, 1]` satisfies `(bqpCone 2 x ∩ bqpCone 2 x).Nonempty` while
differing from itself in `0` coordinates. -/
theorem bqpCone_inter_self_nonempty_finTwo :
    (![1, 1] : Fin 2 → ℝ) ∈ realVariety (bqpSystem 2) ∧
      (bqpCone 2 ![1, 1] ∩ bqpCone 2 ![1, 1]).Nonempty ∧
      (Finset.univ.filter
        fun i : Fin 2 ↦ (![1, 1] : Fin 2 → ℝ) i ≠ (![1, 1] : Fin 2 → ℝ) i).card = 0 := by
  have h11 : (![1, 1] : Fin 2 → ℝ) = fun _ ↦ 1 := by ext i; fin_cases i <;> rfl
  rw [h11]
  exact bqpCone_inter_self_nonempty_erratum 2

end BqpConeIntersections

/-! ### Complete characterization of maximum cone overlap -/

section BqpMaxConeOverlap

/-- The conjecture that for every generic BQP objective `(C, c)`, at most `n` points
$x \in \{-1, +1\}^n$ satisfy $(C, c) \in P_x$. -/
def BqpMaxConeOverlapConjecture (n : ℕ) : Prop :=
  ∀ (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ),
    IsBqpGeneric C c → ({ x ∈ realVariety (bqpSystem n) | (C, c) ∈ bqpCone n x }.ncard ≤ n)

/-- Unrestricted version of `BqpMaxConeOverlapConjecture` without the `IsBqpGeneric` hypothesis. -/
def BqpMaxConeOverlapUnrestricted (n : ℕ) : Prop :=
  ∀ (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ),
    { x ∈ realVariety (bqpSystem n) | (C, c) ∈ bqpCone n x }.ncard ≤ n

/-- At `n = 0`, `BqpMaxConeOverlapConjecture 0` fails because the unique point of
`realVariety (bqpSystem 0)` vacuously belongs to `bqpCone 0`, giving `ncard = 1 > 0`. -/
theorem not_bqpMaxConeOverlapConjecture_zero : ¬ BqpMaxConeOverlapConjecture 0 := by
  intro h0
  obtain ⟨C, c, hg⟩ := nonempty_isBqpGeneric 0
  have hle := h0 C c hg
  have hne : { x ∈ realVariety (bqpSystem 0) | (C, c) ∈ bqpCone 0 x }.Nonempty :=
    ⟨Fin.elim0, mem_realVariety_bqpSystem_iff.mpr fun i ↦ i.elim0, fun j ↦ j.elim0⟩
  have hfin : { x ∈ realVariety (bqpSystem 0) | (C, c) ∈ bqpCone 0 x }.Finite :=
    (finite_realVariety_bqpSystem 0).subset fun _ hx ↦ hx.1
  have hpos : 0 < { x ∈ realVariety (bqpSystem 0) | (C, c) ∈ bqpCone 0 x }.ncard :=
    hne.ncard_pos hfin
  omega

private def boolToVec {n : ℕ} (b : Fin n → Bool) : Fin n → ℝ :=
  fun i ↦ if b i then 1 else -1

private lemma boolToVec_mem_realVariety {n : ℕ} (b : Fin n → Bool) :
    boolToVec b ∈ realVariety (bqpSystem n) :=
  mem_realVariety_bqpSystem_iff.mpr fun i ↦ by dsimp [boolToVec]; cases b i <;> simp

private lemma boolToVec_injective {n : ℕ} : Function.Injective (boolToVec (n := n)) := by
  intro b₁ b₂ h
  ext i
  have hi := congrFun h i
  cases hb₁ : b₁ i <;> cases hb₂ : b₂ i <;>
    simp only [boolToVec, hb₁, hb₂] at hi ⊢ <;> norm_num at hi

private noncomputable def coneBoolFinset {n : ℕ} (C : Matrix.SymmFrobenius (Fin n))
    (c : Fin n → ℝ) : Finset (Fin n → Bool) :=
  let _ : DecidablePred fun b : Fin n → Bool ↦ (C, c) ∈ bqpCone n (boolToVec b) :=
    Classical.decPred _
  Finset.univ.filter fun b ↦ (C, c) ∈ bqpCone n (boolToVec b)

private lemma mem_coneBoolFinset_iff {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ}
    {b : Fin n → Bool} :
    b ∈ coneBoolFinset C c ↔ (C, c) ∈ bqpCone n (boolToVec b) := by
  simp [coneBoolFinset]

private lemma ncard_coneSet_eq_card_coneBoolFinset {n : ℕ}
    (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) :
    { x ∈ realVariety (bqpSystem n) | (C, c) ∈ bqpCone n x }.ncard =
      (coneBoolFinset C c).card := by
  have himg : { x ∈ realVariety (bqpSystem n) | (C, c) ∈ bqpCone n x } =
      boolToVec '' (coneBoolFinset C c : Set (Fin n → Bool)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, mem_coneBoolFinset_iff]
    refine ⟨fun ⟨hx, hcone⟩ ↦ ?_, ?_⟩
    · let _ : DecidablePred fun i : Fin n ↦ x i = 1 := Classical.decPred _
      let b : Fin n → Bool := fun i ↦ decide (x i = 1)
      have hxb : boolToVec b = x := by
        ext i
        rcases mem_realVariety_bqpSystem_iff.mp hx i with h | h <;> norm_num [boolToVec, b, h]
      exact ⟨b, hxb.symm ▸ hcone, hxb⟩
    · rintro ⟨b, hcone, rfl⟩
      exact ⟨boolToVec_mem_realVariety b, hcone⟩
  rw [himg, Set.ncard_image_of_injective _ boolToVec_injective, Set.ncard_coe_finset]

private lemma two_le_hamming_of_mem_coneBoolFinset {n : ℕ}
    {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ}
    {b₁ b₂ : Fin n → Bool} (hb₁ : b₁ ∈ coneBoolFinset C c) (hb₂ : b₂ ∈ coneBoolFinset C c)
    (hne : b₁ ≠ b₂) :
    2 ≤ (Finset.univ.filter fun i : Fin n ↦ b₁ i ≠ b₂ i).card := by
  have hxne : boolToVec b₁ ≠ boolToVec b₂ := fun h ↦ hne (boolToVec_injective h)
  have hinter : (bqpCone n (boolToVec b₁) ∩ bqpCone n (boolToVec b₂)).Nonempty :=
    ⟨(C, c), mem_coneBoolFinset_iff.mp hb₁, mem_coneBoolFinset_iff.mp hb₂⟩
  have h2 := (bqpCone_inter_nonempty_iff_of_ne (boolToVec_mem_realVariety b₁)
    (boolToVec_mem_realVariety b₂) hxne).mp hinter
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ boolToVec b₁ i ≠ boolToVec b₂ i) =
      Finset.univ.filter fun i : Fin n ↦ b₁ i ≠ b₂ i := by
    ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    dsimp [boolToVec]
    cases b₁ i <;> cases b₂ i <;> norm_num
  rwa [hfilt] at h2

private lemma finThree_bool_same_xor (b₀ b : Fin 3 → Bool) :
    (b = b₀ ∨ (Finset.univ.filter fun i : Fin 3 ↦ b₀ i ≠ b i).card = 2) →
      xor (xor (b 0) (b 1)) (b 2) = xor (xor (b₀ 0) (b₀ 1)) (b₀ 2) := by
  decide +revert

private lemma card_finThree_xor_eq (p : Bool) :
    (Finset.univ.filter fun b : Fin 3 → Bool ↦ xor (xor (b 0) (b 1)) (b 2) = p).card = 4 := by
  cases p <;> decide

private lemma bqpLinearForm_sum_four_parity (C : Matrix.SymmFrobenius (Fin 3)) (c : Fin 3 → ℝ)
    {s : ℝ} (hs : s * s = 1) :
    bqpLinearForm C c ![s, 1, 1] 0 + bqpLinearForm C c ![s, -1, -1] 0 +
      bqpLinearForm C c ![-s, 1, -1] 0 + bqpLinearForm C c ![-s, -1, 1] 0 = 0 := by
  have hs_div : 1 / s = s := by
    have hs0 : s ≠ 0 := fun h ↦ by rw [h, mul_zero] at hs; exact zero_ne_one hs
    field_simp [hs0]; rw [sq]; exact hs.symm
  have hns_div : 1 / (-s) = -s := by rw [div_neg, hs_div]
  simp only [bqpLinearForm_apply, Finset.sum_filter, Fin.sum_univ_three, Fin.isValue,
    ne_eq, not_true_eq_false, ite_false, Fin.reduceEq, not_false_eq_true, ite_true,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, hs_div, hns_div]
  ring

/-- For `1 ≤ n ≤ 3`, every BQP objective `(C, c)` (even without genericness) belongs to at most
`n` polyhedral cones `bqpCone n x` for $x \in \{-1, +1\}^n$. -/
theorem bqpMaxConeOverlapUnrestricted_of_le_three {n : ℕ} (h1 : 1 ≤ n) (h3 : n ≤ 3) :
    BqpMaxConeOverlapUnrestricted n := by
  have hn_cases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hn_cases with rfl | rfl | rfl
  · intro C c
    rw [ncard_coneSet_eq_card_coneBoolFinset, Finset.card_le_one]
    intro b₁ hb₁ b₂ hb₂
    by_contra hne
    have h2 := two_le_hamming_of_mem_coneBoolFinset hb₁ hb₂ hne
    have hle1 : (Finset.univ.filter fun i : Fin 1 ↦ b₁ i ≠ b₂ i).card ≤ 1 :=
      (Finset.card_le_univ _).trans (by simp)
    omega
  · intro C c
    rw [ncard_coneSet_eq_card_coneBoolFinset]
    by_cases hneT : (coneBoolFinset C c).Nonempty
    · obtain ⟨b₀, hb₀⟩ := hneT
      have hsub : coneBoolFinset C c ⊆ ({b₀, fun i ↦ !b₀ i} : Finset (Fin 2 → Bool)) := by
        intro b hb
        rw [Finset.mem_insert, Finset.mem_singleton]
        by_cases hbb : b = b₀
        · exact Or.inl hbb
        · right
          have h2 := two_le_hamming_of_mem_coneBoolFinset hb₀ hb (Ne.symm hbb)
          have hall : Finset.univ.filter (fun i : Fin 2 ↦ b₀ i ≠ b i) = Finset.univ :=
            Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using h2)
          ext i
          have hi : i ∈ Finset.univ.filter (fun j : Fin 2 ↦ b₀ j ≠ b j) := by rw [hall]; simp
          have hnei := (Finset.mem_filter.mp hi).2
          cases hb0i : b₀ i <;> cases hbi : b i <;> simp_all
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hneT]; simp
  · intro C c
    rw [ncard_coneSet_eq_card_coneBoolFinset]
    by_contra hgt
    have hcard4 : 4 ≤ (coneBoolFinset C c).card := by omega
    have hno_anti : ∀ b ∈ coneBoolFinset C c, (fun i ↦ !b i) ∉ coneBoolFinset C c := by
      intro b₀ hb₀ hanti
      have hrem_ne : (((coneBoolFinset C c).erase b₀).erase (fun i ↦ !b₀ i)).Nonempty := by
        rw [← Finset.card_pos]
        have hc1 := Finset.pred_card_le_card_erase (s := coneBoolFinset C c) (a := b₀)
        have hc2 := Finset.pred_card_le_card_erase
          (s := (coneBoolFinset C c).erase b₀) (a := fun i ↦ !b₀ i)
        omega
      obtain ⟨b', hb'⟩ := hrem_ne
      have hb'1 := Finset.mem_erase.mp hb'
      have hb'2 := Finset.mem_erase.mp hb'1.2
      have hd1 := two_le_hamming_of_mem_coneBoolFinset hb₀ hb'2.2 hb'2.1.symm
      have hd2 := two_le_hamming_of_mem_coneBoolFinset hanti hb'2.2 hb'1.1.symm
      have hcomp : (Finset.univ.filter fun i : Fin 3 ↦ (!b₀ i) ≠ b' i) =
          Finset.univ.filter fun i : Fin 3 ↦ ¬ (b₀ i ≠ b' i) := by
        ext i; cases b₀ i <;> cases b' i <;> simp
      rw [hcomp] at hd2
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin 3))) (fun i : Fin 3 ↦ b₀ i ≠ b' i)
      have huniv : (Finset.univ : Finset (Fin 3)).card = 3 := by simp
      omega
    have hneT : (coneBoolFinset C c).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b₀, hb₀⟩ := hneT
    let p : Bool := xor (xor (b₀ 0) (b₀ 1)) (b₀ 2)
    let P : Finset (Fin 3 → Bool) :=
      Finset.univ.filter fun b : Fin 3 → Bool ↦ xor (xor (b 0) (b 1)) (b 2) = p
    have hsubP : coneBoolFinset C c ⊆ P := by
      intro b hb
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, finThree_bool_same_xor b₀ b ?_⟩
      by_cases hbb : b = b₀
      · exact Or.inl hbb
      · right
        have h2 := two_le_hamming_of_mem_coneBoolFinset hb₀ hb (Ne.symm hbb)
        have hle3 : (Finset.univ.filter fun i : Fin 3 ↦ b₀ i ≠ b i).card ≤ 3 :=
          (Finset.card_le_univ _).trans (by simp)
        have hne3 : (Finset.univ.filter fun i : Fin 3 ↦ b₀ i ≠ b i).card ≠ 3 := by
          intro h3eq
          have hall : Finset.univ.filter (fun i : Fin 3 ↦ b₀ i ≠ b i) = Finset.univ :=
            Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [h3eq])
          have hbeq : b = fun i ↦ !b₀ i := by
            ext i
            have hi : i ∈ Finset.univ.filter (fun j : Fin 3 ↦ b₀ j ≠ b j) := by rw [hall]; simp
            have hnei := (Finset.mem_filter.mp hi).2
            cases hb0i : b₀ i <;> cases hbi : b i <;> simp_all
          exact hno_anti b₀ hb₀ (hbeq ▸ hb)
        omega
    have heqP : coneBoolFinset C c = P :=
      Finset.eq_of_subset_of_card_le hsubP (by rw [card_finThree_xor_eq p]; exact hcard4)
    have hmem_cone : ∀ b : Fin 3 → Bool, xor (xor (b 0) (b 1)) (b 2) = p →
        0 < bqpLinearForm C c (boolToVec b) 0 := by
      intro b hbp
      have hbT : b ∈ coneBoolFinset C c := by
        rw [heqP]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbp⟩
      exact mem_coneBoolFinset_iff.mp hbT 0
    cases hp : p
    · have h1 := hmem_cone ![false, false, false] (by rw [hp]; decide)
      have h2 := hmem_cone ![false, true, true] (by rw [hp]; decide)
      have h3' := hmem_cone ![true, false, true] (by rw [hp]; decide)
      have h4 := hmem_cone ![true, true, false] (by rw [hp]; decide)
      have he1 : boolToVec ![false, false, false] = ![-1, -1, -1] := by
        ext i; fin_cases i <;> rfl
      have he2 : boolToVec ![false, true, true] = ![-1, 1, 1] := by
        ext i; fin_cases i <;> rfl
      have he3 : boolToVec ![true, false, true] = ![1, -1, 1] := by
        ext i; fin_cases i <;> rfl
      have he4 : boolToVec ![true, true, false] = ![1, 1, -1] := by
        ext i; fin_cases i <;> rfl
      rw [he1] at h1; rw [he2] at h2; rw [he3] at h3'; rw [he4] at h4
      have hsum0 := bqpLinearForm_sum_four_parity C c (s := -1) (by norm_num)
      rw [neg_neg] at hsum0
      linarith
    · have h1 := hmem_cone ![true, true, true] (by rw [hp]; decide)
      have h2 := hmem_cone ![true, false, false] (by rw [hp]; decide)
      have h3' := hmem_cone ![false, true, false] (by rw [hp]; decide)
      have h4 := hmem_cone ![false, false, true] (by rw [hp]; decide)
      have he1 : boolToVec ![true, true, true] = ![1, 1, 1] := by
        ext i; fin_cases i <;> rfl
      have he2 : boolToVec ![true, false, false] = ![1, -1, -1] := by
        ext i; fin_cases i <;> rfl
      have he3 : boolToVec ![false, true, false] = ![-1, 1, -1] := by
        ext i; fin_cases i <;> rfl
      have he4 : boolToVec ![false, false, true] = ![-1, -1, 1] := by
        ext i; fin_cases i <;> rfl
      rw [he1] at h1; rw [he2] at h2; rw [he3] at h3'; rw [he4] at h4
      have hsum0 := bqpLinearForm_sum_four_parity C c (s := 1) (by norm_num)
      linarith

/-- For `1 ≤ n ≤ 3`, `BqpMaxConeOverlapConjecture n` holds: every generic BQP objective `(C, c)`
belongs to at most `n` polyhedral cones `bqpCone n x` for $x \in \{-1, +1\}^n$. -/
theorem bqpMaxConeOverlapConjecture_of_le_three {n : ℕ} (h1 : 1 ≤ n) (h3 : n ≤ 3) :
    BqpMaxConeOverlapConjecture n :=
  fun C c _ ↦ bqpMaxConeOverlapUnrestricted_of_le_three h1 h3 C c

private def bqpOverlapCounterexampleCMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    if i ≠ j ∧ (i : ℕ) < 2 * (n / 2) ∧ (j : ℕ) < 2 * (n / 2) then (1 : ℝ) else 0

private lemma isSymm_bqpOverlapCounterexampleCMat (n : ℕ) :
    (bqpOverlapCounterexampleCMat n).IsSymm := by
  ext i j
  simp only [bqpOverlapCounterexampleCMat, Matrix.transpose_apply, Matrix.of_apply]
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij, Ne.symm hij, and_comm]

/-- Symmetric clique matrix of size `2 * (n / 2)` with off-diagonal `1` on `i, j < 2 * (n / 2)`
and `0` elsewhere. -/
noncomputable def bqpOverlapCounterexampleC (n : ℕ) : Matrix.SymmFrobenius (Fin n) :=
  Matrix.SymmFrobenius.ofIsSymm (bqpOverlapCounterexampleCMat n)
    (isSymm_bqpOverlapCounterexampleCMat n)

/-- Entrywise formula for `(bqpOverlapCounterexampleC n).toMatrix`. -/
@[simp] lemma bqpOverlapCounterexampleC_apply (n : ℕ) (i j : Fin n) :
    (bqpOverlapCounterexampleC n).toMatrix i j =
      if i ≠ j ∧ (i : ℕ) < 2 * (n / 2) ∧ (j : ℕ) < 2 * (n / 2) then (1 : ℝ) else 0 := by
  simp [bqpOverlapCounterexampleC, bqpOverlapCounterexampleCMat]

/-- Perturbed linear vector $c_i = (\text{if } \mathrm{Odd}(n) \wedge i = n - 1 \text{ then } -1
\text{ else } 0) + 2^i / 2^{n+3}$. -/
noncomputable def bqpOverlapCounterexamplec (n : ℕ) : Fin n → ℝ :=
  fun i ↦ (if Odd n ∧ (i : ℕ) = n - 1 then (-1 : ℝ) else 0) + (2 : ℝ) ^ (i : ℕ) / (2 : ℝ) ^ (n + 3)

private lemma nat_geom_sum_lt (n : ℕ) : (∑ i ∈ Finset.range n, 2 ^ i) < 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

private lemma dyadic_signed_sum_ne_zero {n : ℕ} (δ : Fin n → ℤ)
    (hbd : ∀ i, δ i = 0 ∨ δ i = 1 ∨ δ i = -1) (hne : ∃ i, δ i ≠ 0) :
    (∑ i : Fin n, (2 : ℤ) ^ (i : ℕ) * δ i) ≠ 0 := by
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ δ i ≠ 0
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i₀ : Fin n := S.min' hSne
  have hi₀S : i₀ ∈ S := S.min'_mem hSne
  have hi₀_ne : δ i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
  have hsumS :
      (∑ i : Fin n, (2 : ℤ) ^ (i : ℕ) * δ i) = ∑ i ∈ S, (2 : ℤ) ^ (i : ℕ) * δ i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ δ i ≠ 0)]
    have hzero :
        (∑ i ∈ Finset.univ.filter (fun i ↦ ¬ (δ i ≠ 0)), (2 : ℤ) ^ (i : ℕ) * δ i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp [not_not.mp (Finset.mem_filter.mp hi).2]
    rw [hzero, add_zero]
  rw [hsumS, ← Finset.add_sum_erase S _ hi₀S]
  have hfactor :
      ∑ i ∈ S.erase i₀, (2 : ℤ) ^ (i : ℕ) * δ i =
        (2 : ℤ) ^ (i₀ : ℕ) *
          (2 * ∑ i ∈ S.erase i₀, (2 : ℤ) ^ ((i : ℕ) - (i₀ : ℕ) - 1) * δ i) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne' : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    have hiS : i ∈ S := (Finset.mem_erase.mp hi).2
    have hlt : i₀ < i := lt_of_le_of_ne (S.min'_le i hiS) hne'.symm
    have hlt_val : (i₀ : ℕ) < (i : ℕ) := hlt
    have hexp : (i₀ : ℕ) + (1 + ((i : ℕ) - (i₀ : ℕ) - 1)) = (i : ℕ) := by omega
    calc (2 : ℤ) ^ (i : ℕ) * δ i
      _ = (2 : ℤ) ^ ((i₀ : ℕ) + (1 + ((i : ℕ) - (i₀ : ℕ) - 1))) * δ i := by rw [hexp]
      _ = (2 : ℤ) ^ (i₀ : ℕ) * (2 * ((2 : ℤ) ^ ((i : ℕ) - (i₀ : ℕ) - 1) * δ i)) := by
          rw [pow_add, pow_add, pow_one]; ring
  rw [hfactor, ← mul_add]
  intro hzero
  have hp0 : (2 : ℤ) ^ (i₀ : ℕ) ≠ 0 := pow_ne_zero _ (by decide)
  have heven : δ i₀ + 2 * ∑ i ∈ S.erase i₀, (2 : ℤ) ^ ((i : ℕ) - (i₀ : ℕ) - 1) * δ i = 0 :=
    (mul_eq_zero.mp hzero).resolve_left hp0
  rcases hbd i₀ with h0 | h1 | hm1
  · exact hi₀_ne h0
  · omega
  · omega

/-- The counterexample `(bqpOverlapCounterexampleC n, bqpOverlapCounterexamplec n)` is generic
for every `n : ℕ`. -/
theorem isBqpGeneric_bqpOverlapCounterexample (n : ℕ) :
    IsBqpGeneric (bqpOverlapCounterexampleC n) (bqpOverlapCounterexamplec n) := by
  intro x hx y hy hxy heq
  let sx : Fin n → ℤ := fun i ↦ if x i = 1 then 1 else -1
  let sy : Fin n → ℤ := fun i ↦ if y i = 1 then 1 else -1
  have hsx : ∀ i, (sx i : ℝ) = x i := fun i ↦ by
    rcases mem_realVariety_bqpSystem_iff.mp hx i with h | h <;> norm_num [sx, h]
  have hsy : ∀ i, (sy i : ℝ) = y i := fun i ↦ by
    rcases mem_realVariety_bqpSystem_iff.mp hy i with h | h <;> norm_num [sy, h]
  let Cint : Fin n → Fin n → ℤ := fun i j ↦
    if i ≠ j ∧ (i : ℕ) < 2 * (n / 2) ∧ (j : ℕ) < 2 * (n / 2) then 1 else 0
  let c0int : Fin n → ℤ := fun i ↦ if Odd n ∧ (i : ℕ) = n - 1 then -1 else 0
  let intPart : (Fin n → ℤ) → ℤ := fun s ↦
    (∑ i : Fin n, ∑ j : Fin n, s i * (Cint i j * s j)) + 2 * ∑ i : Fin n, c0int i * s i
  have hCint : ∀ i j, ((Cint i j : ℤ) : ℝ) = (bqpOverlapCounterexampleC n).toMatrix i j := by
    intro i j; dsimp [Cint]; rw [bqpOverlapCounterexampleC_apply]; split_ifs <;> norm_num
  have hobj_eq : ∀ (v : Fin n → ℝ) (s : Fin n → ℤ), (∀ i, (s i : ℝ) = v i) →
      qcqpObj (bqpOverlapCounterexampleC n) (bqpOverlapCounterexamplec n) v =
        (intPart s : ℝ) +
          2 * ∑ i : Fin n, ((2 : ℝ) ^ (i : ℕ) / (2 : ℝ) ^ (n + 3)) * v i := by
    intro v s hsv
    rw [qcqpObj_def]
    simp only [dotProduct, Matrix.mulVec, bqpOverlapCounterexamplec, add_mul,
      Finset.sum_add_distrib, mul_add]
    have hq :
        (∑ i : Fin n, v i * ∑ j : Fin n, (bqpOverlapCounterexampleC n).toMatrix i j * v j) =
          ((∑ i : Fin n, ∑ j : Fin n, s i * (Cint i j * s j) : ℤ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, ← hsv i]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← hCint i j, ← hsv j]
    have hl0 :
        2 * ∑ i : Fin n, (if Odd n ∧ (i : ℕ) = n - 1 then (-1 : ℝ) else 0) * v i =
          ((2 * ∑ i : Fin n, c0int i * s i : ℤ) : ℝ) := by
      push_cast; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hsv i]; dsimp [c0int]; split_ifs <;> norm_num
    rw [hq, hl0]; dsimp [intPart]; push_cast; ring
  have hdiff :
      ((intPart sx - intPart sy : ℤ) : ℝ) +
        2 * ∑ i : Fin n, ((2 : ℝ) ^ (i : ℕ) / (2 : ℝ) ^ (n + 3)) * (x i - y i) = 0 := by
    rw [hobj_eq x sx hsx, hobj_eq y sy hsy] at heq
    have hsum :
        (∑ i : Fin n, ((2 : ℝ) ^ (i : ℕ) / (2 : ℝ) ^ (n + 3)) * x i) -
          (∑ i : Fin n, ((2 : ℝ) ^ (i : ℕ) / (2 : ℝ) ^ (n + 3)) * y i) =
        ∑ i : Fin n, ((2 : ℝ) ^ (i : ℕ) / (2 : ℝ) ^ (n + 3)) * (x i - y i) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    push_cast; linarith [hsum]
  let δ : Fin n → ℤ := fun i ↦ if x i = y i then 0 else if x i = 1 then 1 else -1
  have hxy_d : ∀ i, x i - y i = 2 * (δ i : ℝ) := fun i ↦ by
    rcases mem_realVariety_bqpSystem_iff.mp hx i with hxi | hxi <;>
      rcases mem_realVariety_bqpSystem_iff.mp hy i with hyi | hyi <;>
      simp [δ, hxi, hyi] <;> norm_num
  let pert : ℝ := 2 * ∑ i : Fin n, ((2 : ℝ) ^ (i : ℕ) / (2 : ℝ) ^ (n + 3)) * (x i - y i)
  have hpert_eq :
      pert = (4 / (2 : ℝ) ^ (n + 3)) * ((∑ i : Fin n, (2 : ℤ) ^ (i : ℕ) * δ i : ℤ) : ℝ) := by
    dsimp [pert]; simp_rw [hxy_d]; push_cast; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hpert_lt : |pert| < 1 / 2 := by
    dsimp [pert]
    have htri :
        |2 * ∑ i : Fin n, ((2 : ℝ) ^ (i : ℕ) / (2 : ℝ) ^ (n + 3)) * (x i - y i)| ≤
          2 * ∑ i : Fin n, |((2 : ℝ) ^ (i : ℕ) / (2 : ℝ) ^ (n + 3)) * (x i - y i)| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    have hterm : ∀ i : Fin n,
        |((2 : ℝ) ^ (i : ℕ) / (2 : ℝ) ^ (n + 3)) * (x i - y i)| ≤
          ((2 : ℝ) ^ (i : ℕ) / (2 : ℝ) ^ (n + 3)) * 2 := fun i ↦ by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases mem_realVariety_bqpSystem_iff.mp hx i with hxi | hxi <;>
        rcases mem_realVariety_bqpSystem_iff.mp hy i with hyi | hyi <;>
        simp [hxi, hyi] <;> norm_num
    have hsum_le :
        (2 : ℝ) * ∑ i : Fin n, |((2 : ℝ) ^ (i : ℕ) / (2 : ℝ) ^ (n + 3)) * (x i - y i)| ≤
          (4 / (2 : ℝ) ^ (n + 3)) * ∑ i : Fin n, (2 : ℝ) ^ (i : ℕ) := by
      calc (2 : ℝ) * ∑ i : Fin n, |((2 : ℝ) ^ (i : ℕ) / (2 : ℝ) ^ (n + 3)) * (x i - y i)|
        _ ≤ 2 * ∑ i : Fin n, ((2 : ℝ) ^ (i : ℕ) / (2 : ℝ) ^ (n + 3)) * 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by norm_num)
        _ = (4 / (2 : ℝ) ^ (n + 3)) * ∑ i : Fin n, (2 : ℝ) ^ (i : ℕ) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hgeom : (∑ i : Fin n, (2 : ℝ) ^ (i : ℕ)) < (2 : ℝ) ^ n := by
      have hnat : ((∑ i ∈ Finset.range n, 2 ^ i : ℕ) : ℝ) < ((2 ^ n : ℕ) : ℝ) :=
        Nat.cast_lt.mpr (nat_geom_sum_lt n)
      push_cast at hnat
      rwa [Fin.sum_univ_eq_sum_range (f := fun i : ℕ ↦ (2 : ℝ) ^ i)]
    calc |pert|
      _ ≤ (4 / (2 : ℝ) ^ (n + 3)) * ∑ i : Fin n, (2 : ℝ) ^ (i : ℕ) := htri.trans hsum_le
      _ < (4 / (2 : ℝ) ^ (n + 3)) * (2 : ℝ) ^ n := mul_lt_mul_of_pos_left hgeom (by positivity)
      _ = 1 / 2 := by rw [pow_add, show (2 : ℝ) ^ 3 = 8 by norm_num]; field_simp; ring
  have hM_abs : ((|intPart sx - intPart sy| : ℤ) : ℝ) < 1 := by
    rw [Int.cast_abs,
      show ((intPart sx - intPart sy : ℤ) : ℝ) = -pert by dsimp [pert]; linarith, abs_neg]
    linarith [hpert_lt]
  have hM_zero : intPart sx - intPart sy = 0 := by
    have hlt1 : |intPart sx - intPart sy| < 1 := by exact_mod_cast hM_abs
    rw [abs_lt] at hlt1
    omega
  have hpert_zero : pert = 0 := by rw [hM_zero, Int.cast_zero, zero_add] at hdiff; exact hdiff
  rw [hpert_eq] at hpert_zero
  have hsum_int : (∑ i : Fin n, (2 : ℤ) ^ (i : ℕ) * δ i) = 0 := by
    have h := (mul_eq_zero.mp hpert_zero).resolve_left (by positivity)
    exact_mod_cast h
  have hne_d : ∃ i : Fin n, δ i ≠ 0 := by
    have hi : ∃ i : Fin n, x i ≠ y i := by by_contra h; push Not at h; exact hxy (funext h)
    obtain ⟨i, hi⟩ := hi
    exact ⟨i, by dsimp [δ]; split_ifs <;> simp_all⟩
  exact dyadic_signed_sum_ne_zero δ (fun i ↦ by dsimp [δ]; split_ifs <;> simp) hne_d hsum_int

private def bqpPrefixFilter (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < 2 * (n / 2)

private lemma card_bqpPrefixFilter (n : ℕ) : (bqpPrefixFilter n).card = 2 * (n / 2) := by
  have hmap : Finset.map ⟨Fin.val, Fin.val_injective⟩ (bqpPrefixFilter n) =
      Finset.range (2 * (n / 2)) := by
    ext m
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, bqpPrefixFilter, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_range]
    refine ⟨?_, fun hm ↦ ⟨⟨m, by omega⟩, hm, rfl⟩⟩
    rintro ⟨i, hi, rfl⟩; exact hi
  rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hmap, Finset.card_range]

private lemma bqpOverlapCounterexample_mem_cone {n : ℕ}
    (A : Finset (Fin n)) (hAsub : A ⊆ bqpPrefixFilter n) (hAcard : A.card = n / 2) :
    let x : Fin n → ℝ := fun i ↦
      if (i : ℕ) < 2 * (n / 2) then (if i ∈ A then 1 else -1) else 1
    x ∈ realVariety (bqpSystem n) ∧
      (bqpOverlapCounterexampleC n, bqpOverlapCounterexamplec n) ∈ bqpCone n x := by
  intro x
  have hx : x ∈ realVariety (bqpSystem n) := mem_realVariety_bqpSystem_iff.mpr fun i ↦ by
    dsimp [x]; split_ifs <;> simp
  refine ⟨hx, fun j ↦ ?_⟩
  dsimp only
  rw [bqpLinearForm_apply, realVariety_bqpSystem_one_div hx j]
  have heps : (2 : ℝ) ^ (j : ℕ) / (2 : ℝ) ^ (n + 3) ≤ 1 / 16 := by
    have hj_lt : (j : ℕ) < n := j.2
    have hle : (2 : ℝ) ^ (j : ℕ) ≤ (2 : ℝ) ^ (n - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    calc (2 : ℝ) ^ (j : ℕ) / (2 : ℝ) ^ (n + 3)
      _ ≤ (2 : ℝ) ^ (n - 1) / (2 : ℝ) ^ (n + 3) :=
          div_le_div_of_nonneg_right hle (by positivity)
      _ = 1 / 16 := by
          have hexp : n + 3 = (n - 1) + 4 := by omega
          rw [hexp, pow_add, show (2 : ℝ) ^ 4 = 16 by norm_num]; field_simp
  by_cases hj : (j : ℕ) < 2 * (n / 2)
  · have hnot_last : ¬ (Odd n ∧ (j : ℕ) = n - 1) := by
      rintro ⟨⟨k, hk⟩, _⟩; omega
    have hc_eq : bqpOverlapCounterexamplec n j = (2 : ℝ) ^ (j : ℕ) / (2 : ℝ) ^ (n + 3) := by
      simp [bqpOverlapCounterexamplec, hnot_last]
    let B := bqpPrefixFilter n
    have hBcard : B.card = 2 * (n / 2) := card_bqpPrefixFilter n
    have hbal : ∑ i ∈ B, x i = 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not B (fun i ↦ i ∈ A)]
      have hBA : B.filter (fun i ↦ i ∈ A) = A := by
        ext i; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hi ↦ hAsub hi
      have hBcA : (B.filter (fun i ↦ i ∉ A)).card = n / 2 := by
        have hs := Finset.card_filter_add_card_filter_not (s := B) (fun i ↦ i ∈ A)
        rw [hBA, hAcard, hBcard] at hs; omega
      have hpos_sum : ∑ i ∈ B.filter (fun i ↦ i ∈ A), x i = ((n / 2 : ℕ) : ℝ) := by
        rw [hBA]
        calc ∑ i ∈ A, x i
          _ = ∑ _i ∈ A, (1 : ℝ) := Finset.sum_congr rfl fun i hi ↦ by
              have hiB : (i : ℕ) < 2 * (n / 2) := (Finset.mem_filter.mp (hAsub hi)).2
              simp [x, hiB, hi]
          _ = ((n / 2 : ℕ) : ℝ) := by simp [hAcard]
      have hneg_sum : ∑ i ∈ B.filter (fun i ↦ i ∉ A), x i = -((n / 2 : ℕ) : ℝ) := by
        calc ∑ i ∈ B.filter (fun i ↦ i ∉ A), x i
          _ = ∑ _i ∈ B.filter (fun i ↦ i ∉ A), (-1 : ℝ) :=
              Finset.sum_congr rfl fun i hi ↦ by
                have hi' := Finset.mem_filter.mp hi
                have hiB : (i : ℕ) < 2 * (n / 2) := (Finset.mem_filter.mp hi'.1).2
                simp [x, hiB, hi'.2]
          _ = -((n / 2 : ℕ) : ℝ) := by simp [hBcA]
      rw [hpos_sum, hneg_sum, add_neg_cancel]
    have hjB : j ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    have hsum_off :
        (∑ i ∈ Finset.univ.filter (· ≠ j),
          (bqpOverlapCounterexampleC n).toMatrix i j * x i) = -x j := by
      have hsub : B.erase j ⊆ Finset.univ.filter (· ≠ j) := fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_erase.mp hi).1⟩
      have hsplit :
          (∑ i ∈ Finset.univ.filter (· ≠ j),
            (bqpOverlapCounterexampleC n).toMatrix i j * x i) = ∑ i ∈ B.erase j, x i := by
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi' := Finset.mem_erase.mp hi
          have hiB : (i : ℕ) < 2 * (n / 2) := (Finset.mem_filter.mp hi'.2).2
          simp [hi'.1, hiB, hj]
        · intro i hi hiB
          have hne : i ≠ j := (Finset.mem_filter.mp hi).2
          have hnotB : ¬ ((i : ℕ) < 2 * (n / 2)) := fun hlt ↦
            hiB (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩⟩)
          simp [hnotB]
      rw [hsplit]
      linarith [hbal, Finset.add_sum_erase B x hjB]
    rw [hc_eq, hsum_off]
    have hval :
        -x j * ((2 : ℝ) ^ (j : ℕ) / (2 : ℝ) ^ (n + 3) + -x j) =
          1 - x j * ((2 : ℝ) ^ (j : ℕ) / (2 : ℝ) ^ (n + 3)) := by
      have hsq : x j * x j = 1 := realVariety_bqpSystem_mul_self hx j
      linarith [show -x j * ((2 : ℝ) ^ (j : ℕ) / (2 : ℝ) ^ (n + 3) + -x j) =
        x j * x j - x j * ((2 : ℝ) ^ (j : ℕ) / (2 : ℝ) ^ (n + 3)) by ring]
    rw [hval]
    have hbound : x j * ((2 : ℝ) ^ (j : ℕ) / (2 : ℝ) ^ (n + 3)) ≤ 1 / 16 := by
      rcases mem_realVariety_bqpSystem_iff.mp hx j with h | h <;> rw [h]
      · simpa using heps
      · have hpos : 0 ≤ (2 : ℝ) ^ (j : ℕ) / (2 : ℝ) ^ (n + 3) := by positivity
        linarith
    linarith
  · have hodd_last : Odd n ∧ (j : ℕ) = n - 1 := by
      have hj_lt : (j : ℕ) < n := j.2
      have hmod := Nat.div_add_mod n 2
      exact ⟨Nat.odd_iff.mpr (by omega), by omega⟩
    have hc_eq :
        bqpOverlapCounterexamplec n j = -1 + (2 : ℝ) ^ (j : ℕ) / (2 : ℝ) ^ (n + 3) := by
      simp [bqpOverlapCounterexamplec, hodd_last]
    have hsum_zero :
        (∑ i ∈ Finset.univ.filter (· ≠ j),
          (bqpOverlapCounterexampleC n).toMatrix i j * x i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hj]
    have hxj : x j = 1 := by simp [x, hj]
    rw [hc_eq, hsum_zero, hxj]
    linarith [heps]

/-- For every `m ≥ 2`, `2 * m + 1 < Nat.centralBinom m`. -/
theorem two_mul_add_one_lt_centralBinom {m : ℕ} (hm : 2 ≤ m) :
    2 * m + 1 < Nat.centralBinom m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hrec := Nat.succ_mul_centralBinom_succ k
    have hstep : 3 * Nat.centralBinom k ≤ Nat.centralBinom (k + 1) := by
      have h1 : 3 * (k + 1) ≤ 2 * (2 * k + 1) := by omega
      have h2 : (k + 1) * (3 * Nat.centralBinom k) ≤ (k + 1) * Nat.centralBinom (k + 1) := by
        rw [hrec]
        calc (k + 1) * (3 * Nat.centralBinom k)
          _ = 3 * (k + 1) * Nat.centralBinom k := by ring
          _ ≤ 2 * (2 * k + 1) * Nat.centralBinom k := Nat.mul_le_mul_right _ h1
      exact Nat.le_of_mul_le_mul_left h2 (by omega)
    omega

/-- For every `n ≥ 4`, `n < Nat.choose (2 * (n / 2)) (n / 2)`. -/
theorem lt_choose_two_mul_half {n : ℕ} (hn : 4 ≤ n) :
    n < (2 * (n / 2)).choose (n / 2) := by
  rw [← Nat.centralBinom_eq_two_mul_choose]
  have hlt := two_mul_add_one_lt_centralBinom (by omega : 2 ≤ n / 2)
  omega

/-- Refutation of `BqpMaxConeOverlapConjecture` for every `n ≥ 4`: there exists a generic
objective `(C, c)` belonging to `(2 * (n / 2)).choose (n / 2) > n` distinct polyhedral cones
`bqpCone n x`. -/
theorem not_bqpMaxConeOverlapConjecture {n : ℕ} (hn : 4 ≤ n) :
    ¬ BqpMaxConeOverlapConjecture n := by
  intro hconj
  have hle := hconj (bqpOverlapCounterexampleC n) (bqpOverlapCounterexamplec n)
    (isBqpGeneric_bqpOverlapCounterexample n)
  let B := bqpPrefixFilter n
  let φ : Finset (Fin n) → (Fin n → ℝ) := fun A i ↦
    if (i : ℕ) < 2 * (n / 2) then (if i ∈ A then 1 else -1) else 1
  let T : Finset (Fin n → ℝ) := (B.powersetCard (n / 2)).image φ
  have hinj : Set.InjOn φ ↑(B.powersetCard (n / 2)) := by
    intro A₁ hA₁ A₂ hA₂ heq
    have hA₁B : A₁ ⊆ B := (Finset.mem_powersetCard.mp hA₁).1
    have hA₂B : A₂ ⊆ B := (Finset.mem_powersetCard.mp hA₂).1
    ext i
    constructor
    · intro hi
      have hiB : (i : ℕ) < 2 * (n / 2) := (Finset.mem_filter.mp (hA₁B hi)).2
      have hfi := congrFun heq i
      simp only [φ, hiB, ite_true, hi] at hfi
      by_contra hnot; simp only [hnot, ite_false] at hfi; norm_num at hfi
    · intro hi
      have hiB : (i : ℕ) < 2 * (n / 2) := (Finset.mem_filter.mp (hA₂B hi)).2
      have hfi := congrFun heq i
      simp only [φ, hiB, ite_true, hi] at hfi
      by_contra hnot; simp only [hnot, ite_false] at hfi; norm_num at hfi
  have hTcard : T.card = (2 * (n / 2)).choose (n / 2) := by
    dsimp [T]; rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard, card_bqpPrefixFilter]
  have hTsub : (T : Set (Fin n → ℝ)) ⊆
      { x ∈ realVariety (bqpSystem n) |
        (bqpOverlapCounterexampleC n, bqpOverlapCounterexamplec n) ∈ bqpCone n x } := by
    intro x hx
    simp only [Finset.mem_coe, T, Finset.mem_image, Finset.mem_powersetCard] at hx
    rcases hx with ⟨A, ⟨hAB, hAc⟩, rfl⟩
    exact bqpOverlapCounterexample_mem_cone A hAB hAc
  have hfin :
      { x ∈ realVariety (bqpSystem n) |
        (bqpOverlapCounterexampleC n, bqpOverlapCounterexamplec n) ∈ bqpCone n x }.Finite :=
    (finite_realVariety_bqpSystem n).subset fun x hx ↦ hx.1
  have hncard_le : T.card ≤
      { x ∈ realVariety (bqpSystem n) |
        (bqpOverlapCounterexampleC n, bqpOverlapCounterexamplec n) ∈ bqpCone n x }.ncard := by
    rw [← Set.ncard_coe_finset T]; exact Set.ncard_le_ncard hTsub hfin
  have hlt := lt_choose_two_mul_half hn
  omega

/-- Refutation of `BqpMaxConeOverlapUnrestricted` for every `n ≥ 4`. -/
theorem not_bqpMaxConeOverlapUnrestricted {n : ℕ} (hn : 4 ≤ n) :
    ¬ BqpMaxConeOverlapUnrestricted n := fun h ↦
  not_bqpMaxConeOverlapConjecture hn fun C c _ ↦ h C c

/-- Complete characterization of `BqpMaxConeOverlapConjecture n` across all dimensions `n : ℕ`:
the conjecture holds if and only if `1 ≤ n ∧ n ≤ 3`. -/
theorem bqpMaxConeOverlapConjecture_iff {n : ℕ} :
    BqpMaxConeOverlapConjecture n ↔ 1 ≤ n ∧ n ≤ 3 := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h3⟩ ↦ bqpMaxConeOverlapConjecture_of_le_three h1 h3⟩
  by_contra hnot
  rcases eq_or_ne n 0 with rfl | hne0
  · exact not_bqpMaxConeOverlapConjecture_zero h
  · exact not_bqpMaxConeOverlapConjecture (by omega) h

end BqpMaxConeOverlap

end Papers.arxiv_2211_05645
