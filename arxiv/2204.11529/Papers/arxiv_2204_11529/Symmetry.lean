/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob Führer, "Filling space with
   hypercubes of two sizes -- The pythagorean tiling in higher dimensions", arXiv:2204.11529v2,
   https://arxiv.org/abs/2204.11529v2, DOI: https://doi.org/10.1112/mtk.12152. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.HypercubeTiling.Basic
public import Papers.arxiv_2204_11529.Defs
public import Papers.arxiv_2204_11529.Existence

import Mathlib.Data.Set.Card

/-!
# Section 3 (Symmetries) of Führer's Higher-Dimensional Pythagorean Tiling

Formalizes under standard Lean axioms the symmetry part of Section 3 of Jakob Führer, *Filling
space with hypercubes of two sizes -- The pythagorean tiling in higher dimensions*
(`arXiv:2204.11529v2`):

**Theorem 3** (stabilizer in the hyperoctahedral group `B'_n`):
`IsNegacyclicToeplitz` characterizes the signed-permutation matrices `S ∈ B'_n` that stabilize
the Pythagorean lattice `A ℤⁿ` (equivalently `(SA) X = A` has an integer solution `X`, or
`S` extends to an affine symmetry `(S, v)` of `standardPythagoreanTiling n p q`). These are
precisely the `2 n` matrices `± J^k` (`k : Fin n`), where `J = negacyclicShift n`.

## Main declarations

- `Papers.arxiv_2204_11529.IsNegacyclicToeplitz`,
  `Papers.arxiv_2204_11529.isNegacyclicToeplitz_iff_comm_negacyclicShift`,
  `Papers.arxiv_2204_11529.isNegacyclicToeplitz_iff_exists_pm_pow_negacyclicShift`.
- `Papers.arxiv_2204_11529.theorem3_lattice_stabilizer_iff`,
  `Papers.arxiv_2204_11529.pythagoreanStabilizerEquiv`,
  `Papers.arxiv_2204_11529.card_pythagoreanStabilizer`.

## Source correspondence

- `paper.tex`: Section 3 (Theorem 3).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_11529

open EuclideanGeometry
open scoped Matrix Pointwise

/-! ### Negacyclic-Toeplitz matrices and Theorem 3 (stabilizer in `B'_n`) -/

/-- A real `n × n` matrix `S` is *negacyclic-Toeplitz* if it is constant along diagonals and
negates upon wrapping across the last row or column, with `S (n - 1) (n - 1) = S 0 0`. -/
@[expose] def IsNegacyclicToeplitz {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ (i j : Fin n) (hi : i.val + 1 < n) (hj : j.val + 1 < n),
    S i j = S ⟨i.val + 1, hi⟩ ⟨j.val + 1, hj⟩) ∧
  (∀ (i : Fin n) (hi : i.val + 1 < n),
    ∀ (hn : 0 < n), S i ⟨n - 1, by omega⟩ = -S ⟨i.val + 1, hi⟩ ⟨0, hn⟩) ∧
  (∀ (j : Fin n) (hj : j.val + 1 < n),
    ∀ (hn : 0 < n), S ⟨n - 1, by omega⟩ j = -S ⟨0, hn⟩ ⟨j.val + 1, hj⟩) ∧
  (∀ (hn : 0 < n), S ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = S ⟨0, hn⟩ ⟨0, hn⟩)

theorem isNegacyclicToeplitz_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    IsNegacyclicToeplitz S =
      ((∀ (i j : Fin n) (hi : i.val + 1 < n) (hj : j.val + 1 < n),
        S i j = S ⟨i.val + 1, hi⟩ ⟨j.val + 1, hj⟩) ∧
      (∀ (i : Fin n) (hi : i.val + 1 < n),
        ∀ (hn : 0 < n), S i ⟨n - 1, by omega⟩ = -S ⟨i.val + 1, hi⟩ ⟨0, hn⟩) ∧
      (∀ (j : Fin n) (hj : j.val + 1 < n),
        ∀ (hn : 0 < n), S ⟨n - 1, by omega⟩ j = -S ⟨0, hn⟩ ⟨j.val + 1, hj⟩) ∧
      (∀ (hn : 0 < n), S ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = S ⟨0, hn⟩ ⟨0, hn⟩)) := rfl

@[simp, grind =]
theorem isNegacyclicToeplitz_iff {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} :
    IsNegacyclicToeplitz S ↔
      (∀ (i j : Fin n) (hi : i.val + 1 < n) (hj : j.val + 1 < n),
        S i j = S ⟨i.val + 1, hi⟩ ⟨j.val + 1, hj⟩) ∧
      (∀ (i : Fin n) (hi : i.val + 1 < n),
        ∀ (hn : 0 < n), S i ⟨n - 1, by omega⟩ = -S ⟨i.val + 1, hi⟩ ⟨0, hn⟩) ∧
      (∀ (j : Fin n) (hj : j.val + 1 < n),
        ∀ (hn : 0 < n), S ⟨n - 1, by omega⟩ j = -S ⟨0, hn⟩ ⟨j.val + 1, hj⟩) ∧
      (∀ (hn : 0 < n), S ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = S ⟨0, hn⟩ ⟨0, hn⟩) := Iff.rfl

private lemma mul_negacyclicShift_apply {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (S * negacyclicShift n) i j =
      if hj : j.val + 1 < n then S i ⟨j.val + 1, hj⟩
      else -S i ⟨0, Nat.pos_of_ne_zero (by omega)⟩ := by
  rw [Matrix.mul_apply]
  split_ifs with hj
  · rw [Finset.sum_eq_single (⟨j.val + 1, hj⟩ : Fin n)]
    · rw [negacyclicShift_apply, ite_eq_left rfl, mul_one]
    · intro k _ hk
      have h1 : k.val ≠ j.val + 1 := fun h ↦ hk (Fin.ext h)
      have h2 : ¬ (k.val = 0 ∧ j.val + 1 = n) := fun h ↦ by omega
      rw [negacyclicShift_apply, ite_eq_right h1, ite_eq_right h2, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have hn : 0 < n := Nat.pos_of_ne_zero (by omega)
    have hjlast : j.val + 1 = n := by omega
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · have h1 : (0 : ℕ) ≠ j.val + 1 := by omega
      rw [negacyclicShift_apply, ite_eq_right h1, ite_eq_left ⟨rfl, hjlast⟩, mul_neg_one]
    · intro k _ hk
      have hk0 : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
      have h1 : k.val ≠ j.val + 1 := by omega
      have h2 : ¬ (k.val = 0 ∧ j.val + 1 = n) := fun h ↦ hk0 h.1
      rw [negacyclicShift_apply, ite_eq_right h1, ite_eq_right h2, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim

private lemma negacyclicShift_mul_apply {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (negacyclicShift n * S) i j =
      if hi : i.val = 0 then -S ⟨n - 1, by omega⟩ j
      else S ⟨i.val - 1, by omega⟩ j := by
  rw [Matrix.mul_apply]
  split_ifs with hi
  · have hn : 0 < n := Nat.pos_of_ne_zero (by omega)
    rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
    · have h1 : i.val ≠ (n - 1) + 1 := by omega
      have h2 : i.val = 0 ∧ (n - 1) + 1 = n := ⟨hi, by omega⟩
      rw [negacyclicShift_apply, ite_eq_right h1, ite_eq_left h2, neg_one_mul]
    · intro k _ hk
      have hkl : k.val ≠ n - 1 := fun h ↦ hk (Fin.ext h)
      have h1 : i.val ≠ k.val + 1 := by omega
      have h2 : ¬ (i.val = 0 ∧ k.val + 1 = n) := fun h ↦ hkl (by omega)
      rw [negacyclicShift_apply, ite_eq_right h1, ite_eq_right h2, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin n)]
    · have h1 : i.val = (i.val - 1) + 1 := by omega
      rw [negacyclicShift_apply, ite_eq_left h1, one_mul]
    · intro k _ hk
      have hkn : k.val ≠ i.val - 1 := fun h ↦ hk (Fin.ext h)
      have h1 : i.val ≠ k.val + 1 := by omega
      have h2 : ¬ (i.val = 0 ∧ k.val + 1 = n) := fun h ↦ hi h.1
      rw [negacyclicShift_apply, ite_eq_right h1, ite_eq_right h2, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- A matrix is negacyclic-Toeplitz if and only if it commutes with `negacyclicShift n`. -/
theorem isNegacyclicToeplitz_iff_comm_negacyclicShift {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    IsNegacyclicToeplitz S ↔ S * negacyclicShift n = negacyclicShift n * S := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    ext i j
    rw [mul_negacyclicShift_apply, negacyclicShift_mul_apply]
    split_ifs with hj hi hi
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
      simp only [hi0, h3 j hj (by omega), neg_neg]
    · have hi' : (i.val - 1) + 1 < n := by omega
      have heq : (⟨(i.val - 1) + 1, hi'⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
      simpa [heq] using (h1 ⟨i.val - 1, by omega⟩ j hi' hj).symm
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
      have hjlast : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [hi0, hjlast, h4 (by omega)]
    · have hi' : (i.val - 1) + 1 < n := by omega
      have heq : (⟨(i.val - 1) + 1, hi'⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
      have hjlast : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [hjlast]
      simpa [heq] using (h2 ⟨i.val - 1, by omega⟩ hi' (by omega)).symm
  · intro hcomm
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hi hj
      have h := congr_fun (congr_fun hcomm ⟨i.val + 1, hi⟩) j
      rw [mul_negacyclicShift_apply, negacyclicShift_mul_apply] at h
      have hi0 : (i.val + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero i.val
      simp only [hj, hi0, ↓reduceDIte] at h
      have heq : (⟨(i.val + 1) - 1, by omega⟩ : Fin n) = i := Fin.ext (Nat.add_sub_cancel i.val 1)
      simpa [heq] using h.symm
    · intro i hi hn
      have h := congr_fun (congr_fun hcomm ⟨i.val + 1, hi⟩) ⟨n - 1, by omega⟩
      rw [mul_negacyclicShift_apply, negacyclicShift_mul_apply] at h
      have hlast : ¬ ((n - 1) + 1 < n) := by omega
      have hi0 : (i.val + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero i.val
      simp only [hlast, hi0, ↓reduceDIte] at h
      have heq : (⟨(i.val + 1) - 1, by omega⟩ : Fin n) = i := Fin.ext (Nat.add_sub_cancel i.val 1)
      simpa [heq] using h.symm
    · intro j hj hn
      have h := congr_fun (congr_fun hcomm ⟨0, hn⟩) j
      rw [mul_negacyclicShift_apply, negacyclicShift_mul_apply] at h
      simp only [hj, ↓reduceDIte] at h
      linarith
    · intro hn
      have h := congr_fun (congr_fun hcomm ⟨0, hn⟩) ⟨n - 1, by omega⟩
      rw [mul_negacyclicShift_apply, negacyclicShift_mul_apply] at h
      have hlast : ¬ ((n - 1) + 1 < n) := by omega
      simp only [hlast, ↓reduceDIte] at h
      linarith

/-- Every negacyclic-Toeplitz matrix commutes with `negacyclicShift n`. -/
theorem IsNegacyclicToeplitz.comm_negacyclicShift {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsNegacyclicToeplitz S) : S * negacyclicShift n = negacyclicShift n * S :=
  (isNegacyclicToeplitz_iff_comm_negacyclicShift S).mp hS

/-- Every negacyclic-Toeplitz matrix commutes with `pythagoreanMatrix n p q`. -/
theorem IsNegacyclicToeplitz.comm_pythagoreanMatrix {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsNegacyclicToeplitz S) (p q : ℝ) :
    S * pythagoreanMatrix n p q = pythagoreanMatrix n p q * S := by
  rw [pythagoreanMatrix_def, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, hS.comm_negacyclicShift]

private lemma negacyclicShift_mulVec_single {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    negacyclicShift n *ᵥ Pi.single j (1 : ℝ) =
      if hj : j.val + 1 < n then Pi.single ⟨j.val + 1, hj⟩ (1 : ℝ)
      else -Pi.single ⟨0, hn⟩ (1 : ℝ) := by
  by_cases hj : j.val + 1 < n
  · rw [dite_eq_left hj]; ext i
    rw [Matrix.mulVec_single_one, Matrix.col_apply, negacyclicShift_apply, Pi.single_apply]
    have hne : j.val + 1 ≠ n := by omega
    by_cases hi : i = ⟨j.val + 1, hj⟩
    · subst hi; simp
    · have h1 : i.val ≠ j.val + 1 := fun h ↦ hi (Fin.ext h)
      have h2 : ¬ (i.val = 0 ∧ j.val + 1 = n) := fun h ↦ hne h.2
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hi]
  · rw [dite_eq_right hj]; ext i
    rw [Matrix.mulVec_single_one, Matrix.col_apply, negacyclicShift_apply, Pi.neg_apply,
      Pi.single_apply]
    have hlast : j.val + 1 = n := by omega
    have h1 : i.val ≠ j.val + 1 := by omega
    by_cases hi0 : i = ⟨0, hn⟩
    · subst hi0; rw [ite_eq_right h1, ite_eq_left ⟨rfl, hlast⟩, ite_eq_left rfl]
    · have h0 : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      have h2 : ¬ (i.val = 0 ∧ j.val + 1 = n) := fun h ↦ h0 h.1
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hi0, neg_zero]

/-- Applying `(negacyclicShift n) ^ k` to the first standard basis vector `e_0` yields `e_k`. -/
theorem negacyclicShift_pow_mulVec_single_zero {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    ((negacyclicShift n) ^ k.val) *ᵥ Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ) =
      Pi.single k (1 : ℝ) := by
  have h : ∀ (m : ℕ) (hm : m < n),
      ((negacyclicShift n) ^ m) *ᵥ Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ) =
        Pi.single ⟨m, hm⟩ (1 : ℝ) := fun m ↦ by
    induction m with
    | zero => intro _; rw [pow_zero, Matrix.one_mulVec]
    | succ m ih =>
      intro hm
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega), negacyclicShift_mulVec_single hn]
      simp [hm]
  exact h k.val k.isLt

/-- A signed-permutation matrix `S ∈ B'_n` (`n ≥ 1`) is negacyclic-Toeplitz if and only if
`S = ± (negacyclicShift n) ^ k` for some `k : Fin n`. -/
theorem isNegacyclicToeplitz_iff_exists_pm_pow_negacyclicShift {n : ℕ} (hn : 1 ≤ n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsSignedPermMatrix S) :
    IsNegacyclicToeplitz S ↔
      ∃ (s : Bool) (k : Fin n),
        S = (if s then (-1 : ℝ) else 1) • (negacyclicShift n) ^ k.val := by
  constructor
  · intro hnt
    obtain ⟨σ, ε, hSspec⟩ := hS
    let s : Bool := ε ⟨0, hn⟩
    let k : Fin n := σ ⟨0, hn⟩
    let T : Matrix (Fin n) (Fin n) ℝ := (if s then (-1 : ℝ) else 1) • (negacyclicShift n) ^ k.val
    refine ⟨s, k, ?_⟩
    have hTcomm : T * negacyclicShift n = negacyclicShift n * T := by
      dsimp only [T]; rw [Matrix.smul_mul, Matrix.mul_smul, Commute.pow_self]
    have hScomm : S * negacyclicShift n = negacyclicShift n * S := hnt.comm_negacyclicShift
    have hcol0 : S *ᵥ Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ) =
        T *ᵥ Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ) := by
      ext i
      rw [Matrix.mulVec_single_one, Matrix.col_apply, hSspec i ⟨0, hn⟩,
        Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
        negacyclicShift_pow_mulVec_single_zero hn k, Pi.single_apply]
      by_cases hik : i = k <;> simp [hik, s, k]
    have hcol : ∀ (m : ℕ) (hm : m < n),
        S *ᵥ Pi.single (⟨m, hm⟩ : Fin n) (1 : ℝ) =
          T *ᵥ Pi.single (⟨m, hm⟩ : Fin n) (1 : ℝ) := fun m ↦ by
      induction m with
      | zero => intro _; exact hcol0
      | succ m ih =>
        intro hm
        have hstep : Pi.single (⟨m + 1, hm⟩ : Fin n) (1 : ℝ) =
            negacyclicShift n *ᵥ Pi.single (⟨m, by omega⟩ : Fin n) (1 : ℝ) := by
          rw [negacyclicShift_mulVec_single hn]; simp [hm]
        rw [hstep, Matrix.mulVec_mulVec, hScomm, ← Matrix.mulVec_mulVec, ih (by omega),
          Matrix.mulVec_mulVec, ← hTcomm, ← Matrix.mulVec_mulVec]
    change S = T
    ext i j
    have hj := congr_fun (hcol j.val j.isLt) i
    simpa [Matrix.mulVec_single_one] using hj
  · rintro ⟨s, k, rfl⟩
    rw [isNegacyclicToeplitz_iff_comm_negacyclicShift, Matrix.smul_mul, Matrix.mul_smul,
      Commute.pow_self]

/-- Every nonzero vector with all entries strictly smaller than `q` in absolute value lies outside
`matrixLattice (pythagoreanMatrix n p q)`. -/
private lemma not_mem_lattice_of_abs_lt_q {n : ℕ} (hn : 2 ≤ n) {p q : ℝ} (hp : 0 < p)
    (hpq : p < q) {w : Fin n → ℝ} (hw0 : w ≠ 0) (hw : ∀ k : Fin n, |w k| < q) :
    w ∉ matrixLattice (pythagoreanMatrix n p q) := by
  intro hw_mem
  have hsub : openHypercube (pythagoreanBigCenter n q) q ⊆
      interior (pythagoreanDomain n p q) := by
    rw [← interior_closedHypercube, closedHypercube_eq_cornerHypercube, pythagoreanDomain_def]
    have hcorner : (fun i : Fin n ↦ pythagoreanBigCenter n q i - q / 2) = 0 := by
      ext i; simp [pythagoreanBigCenter_apply]
    rw [hcorner]
    exact interior_mono Set.subset_union_left
  let x : Fin n → ℝ := fun k ↦ (q - w k) / 2
  have hx : x ∈ interior (pythagoreanDomain n p q) := by
    refine hsub (mem_openHypercube_iff.mpr fun k ↦ ?_)
    have hk := abs_lt.mp (hw k)
    rw [pythagoreanBigCenter_apply]; dsimp only [x]
    exact ⟨by linarith, by linarith⟩
  have hwx : w +ᵥ x ∈ interior (pythagoreanDomain n p q) := by
    refine hsub (mem_openHypercube_iff.mpr fun k ↦ ?_)
    have hk := abs_lt.mp (hw k)
    rw [pythagoreanBigCenter_apply, vadd_eq_add, Pi.add_apply]; dsimp only [x]
    exact ⟨by linarith, by linarith⟩
  exact Set.disjoint_left.mp (remark3_disjoint_interior_vadd hn hp hpq hw_mem hw0) hwx
    (Set.vadd_mem_vadd_set hx)

/-- Unified formula for column `i` of `pythagoreanMatrix n p q` (`n ≥ 2`). -/
private lemma pythagoreanColA_eq_comb {n : ℕ} (hn : 2 ≤ n) (p q : ℝ) (i : Fin n) :
    pythagoreanColA n p q i =
      q • Pi.single i (1 : ℝ) +
        ((if i.val + 1 < n then (-1 : ℝ) else 1) * p) •
          Pi.single ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ (1 : ℝ) := by
  by_cases hi : i.val + 1 < n
  · rw [pythagoreanColA_def, pythagoreanMatrix_col_lt p q i hi, ite_eq_left hi]
    have hidx : (⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨i.val + 1, hi⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hi)
    rw [hidx]; ext k; simp; ring
  · have hlast : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hlast, pythagoreanColA_def, pythagoreanMatrix_col_last hn p q]
    have hnotlt : ¬ ((n - 1) + 1 < n) := by omega
    rw [ite_eq_right hnotlt]
    have hidx : (⟨((n - 1) + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ := by
      apply Fin.ext; dsimp; rw [show (n - 1) + 1 = n by omega, Nat.mod_self]
    rw [hidx]; ext k; simp; ring

/-- For `n ≥ 2`, `0 < p < q`, `i, j : Fin n`, and `s ∈ {1, -1}`, if
`q • e_i + (s * p) • e_j ≠ pythagoreanColA n p q i`, then `q • e_i + (s * p) • e_j` does not
belong to `matrixLattice (pythagoreanMatrix n p q)`. -/
private lemma not_mem_lattice_q_pm_p {n : ℕ} (hn : 2 ≤ n) {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    {i j : Fin n} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hv_ne : q • Pi.single i (1 : ℝ) + (s * p) • Pi.single j (1 : ℝ) ≠ pythagoreanColA n p q i) :
    q • Pi.single i (1 : ℝ) + (s * p) • Pi.single j (1 : ℝ) ∉
      matrixLattice (pythagoreanMatrix n p q) := by
  intro hv_mem
  let v : Fin n → ℝ := q • Pi.single i (1 : ℝ) + (s * p) • Pi.single j (1 : ℝ)
  let i' : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  let δi : ℝ := if i.val + 1 < n then -1 else 1
  have hδi : δi = 1 ∨ δi = -1 := by dsimp [δi]; split_ifs <;> simp
  have hai : pythagoreanColA n p q i =
      q • Pi.single i (1 : ℝ) + (δi * p) • Pi.single i' (1 : ℝ) :=
    pythagoreanColA_eq_comb hn p q i
  have hdiff_mem : pythagoreanColA n p q i - v ∈ matrixLattice (pythagoreanMatrix n p q) :=
    (matrixLattice _).sub_mem (pythagoreanColA_mem_matrixLattice p q i) hv_mem
  have hdiff_eq : pythagoreanColA n p q i - v =
      (δi * p) • Pi.single i' (1 : ℝ) - (s * p) • Pi.single j (1 : ℝ) := by
    rw [hai]; dsimp only [v]; abel
  by_cases hji' : j = i'
  · have hs_ne : s ≠ δi := fun h ↦ hv_ne (by rw [hai, h, hji'])
    have hs_eq : s = -δi := by
      rcases hs with rfl | rfl <;> rcases hδi with h | h
      · exact (hs_ne h.symm).elim
      · linarith
      · linarith
      · exact (hs_ne h.symm).elim
    have h2p_mem : (2 * p) • Pi.single j (1 : ℝ) ∈ matrixLattice (pythagoreanMatrix n p q) := by
      have hscale : pythagoreanColA n p q i - v = δi • ((2 * p) • Pi.single j (1 : ℝ)) := by
        rw [hdiff_eq, hs_eq, hji']; ext k; simp; ring
      rcases hδi with h | h
      · rw [h, one_smul] at hscale; exact hscale ▸ hdiff_mem
      · rw [h, neg_one_smul] at hscale
        have hneg := (matrixLattice _).neg_mem (hscale ▸ hdiff_mem)
        rwa [neg_neg] at hneg
    let j' : Fin n := ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    let δj : ℝ := if j.val + 1 < n then -1 else 1
    have hj'_ne : j' ≠ j := by
      intro h; have hv := congr_arg Fin.val h; dsimp [j'] at hv
      by_cases hjl : j.val + 1 < n
      · rw [Nat.mod_eq_of_lt hjl] at hv; omega
      · rw [show j.val + 1 = n by omega, Nat.mod_self] at hv; omega
    let w : Fin n → ℝ := pythagoreanColA n p q j - (2 * p) • Pi.single j (1 : ℝ)
    have hw_mem : w ∈ matrixLattice (pythagoreanMatrix n p q) :=
      (matrixLattice _).sub_mem (pythagoreanColA_mem_matrixLattice p q j) h2p_mem
    have hw_eq : w = (q - 2 * p) • Pi.single j (1 : ℝ) + (δj * p) • Pi.single j' (1 : ℝ) := by
      dsimp only [w, j', δj]; rw [pythagoreanColA_eq_comb hn p q j]
      ext k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hw0 : w ≠ 0 := by
      intro h0
      have hval := congr_fun h0 j'
      rw [hw_eq] at hval
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hj'_ne, ↓reduceIte,
        mul_zero, zero_add, mul_one, Pi.zero_apply] at hval
      dsimp [δj] at hval; split_ifs at hval <;> linarith
    have hw_lt : ∀ k : Fin n, |w k| < q := fun k ↦ by
      rw [hw_eq, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        Pi.single_apply, Pi.single_apply]
      by_cases hkj : k = j
      · subst hkj; rw [ite_eq_left rfl, ite_eq_right hj'_ne.symm, mul_one, mul_zero, add_zero]
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      · by_cases hkj' : k = j'
        · subst hkj'; rw [ite_eq_right hkj, ite_eq_left rfl, mul_zero, zero_add, mul_one]
          dsimp [δj]; split_ifs <;> exact abs_lt.mpr ⟨by linarith, by linarith⟩
        · rw [ite_eq_right hkj, ite_eq_right hkj', mul_zero, mul_zero, add_zero, abs_zero]
          linarith
    exact not_mem_lattice_of_abs_lt_q hn hp hpq hw0 hw_lt hw_mem
  · have hdiff0 : pythagoreanColA n p q i - v ≠ 0 := by
      intro h0
      have hval := congr_fun h0 j
      rw [hdiff_eq] at hval
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hji', ↓reduceIte,
        mul_zero, zero_sub, mul_one, Pi.zero_apply] at hval
      rcases hs with rfl | rfl <;> linarith
    have hdiff_lt : ∀ k : Fin n, |(pythagoreanColA n p q i - v) k| < q := fun k ↦ by
      rw [hdiff_eq, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        Pi.single_apply, Pi.single_apply]
      by_cases hki' : k = i'
      · subst hki'; rw [ite_eq_left rfl, ite_eq_right (Ne.symm hji'), mul_one, mul_zero, sub_zero]
        rcases hδi with h | h <;> rw [h] <;> exact abs_lt.mpr ⟨by linarith, by linarith⟩
      · by_cases hkj : k = j
        · subst hkj; rw [ite_eq_right hki', ite_eq_left rfl, mul_zero, zero_sub, mul_one]
          rcases hs with rfl | rfl <;> exact abs_lt.mpr ⟨by linarith, by linarith⟩
        · rw [ite_eq_right hki', ite_eq_right hkj, mul_zero, mul_zero, sub_self, abs_zero]
          linarith
    exact not_mem_lattice_of_abs_lt_q hn hp hpq hdiff0 hdiff_lt hdiff_mem

private lemma negacyclicShift_mulVec_lattice_subset {n : ℕ} (hn : 1 ≤ n) (p q : ℝ) :
    (negacyclicShift n).mulVec '' (matrixLattice (pythagoreanMatrix n p q) : Set (Fin n → ℝ)) ⊆
      (matrixLattice (pythagoreanMatrix n p q) : Set (Fin n → ℝ)) := by
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
  have hcomm : negacyclicShift n * pythagoreanMatrix n p q =
      pythagoreanMatrix n p q * negacyclicShift n :=
    ((isNegacyclicToeplitz_iff_comm_negacyclicShift _).mpr rfl).comm_pythagoreanMatrix p q
  rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec]
  let z' : Fin n → ℤ := fun i ↦
    if _ : i.val = 0 then -z ⟨n - 1, by omega⟩ else z ⟨i.val - 1, by omega⟩
  refine ⟨z', ?_⟩
  dsimp only
  congr 1; ext i
  rw [negacyclicShift_mulVec_apply hn]
  dsimp only [z']
  split_ifs <;> simp

private lemma negacyclicShift_mulVec_diff_centers_mem {n : ℕ} (hn : 2 ≤ n) (p q : ℝ) :
    negacyclicShift n *ᵥ (pythagoreanSmallCenter n p q - pythagoreanBigCenter n q) -
      (pythagoreanSmallCenter n p q - pythagoreanBigCenter n q) ∈
      matrixLattice (pythagoreanMatrix n p q) := by
  have heq : negacyclicShift n *ᵥ (pythagoreanSmallCenter n p q - pythagoreanBigCenter n q) -
      (pythagoreanSmallCenter n p q - pythagoreanBigCenter n q) =
      -pythagoreanColA n p q ⟨n - 1, by omega⟩ := by
    ext i
    rw [Pi.sub_apply, negacyclicShift_mulVec_apply (by omega), Pi.neg_apply,
      pythagoreanColA_apply, congr_fun (pythagoreanMatrix_col_last hn p q) i]
    by_cases hi0 : i.val = 0
    · rw [dite_eq_left hi0]
      have hi0' : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi0']
      have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
        have := congr_arg Fin.val h; dsimp at this; omega
      have hlast : (n - 1) + 1 = n := by omega
      have hnotlast : (0 : ℕ) + 1 ≠ n := by omega
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        pythagoreanSmallCenter_apply, pythagoreanBigCenter_apply, hne, hlast, hnotlast,
        ↓reduceIte, mul_one, mul_zero, add_zero]
      ring
    · rw [dite_eq_right hi0]
      by_cases hil : i = ⟨n - 1, by omega⟩
      · subst hil
        have hne0 : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := fun h ↦ by
          have := congr_arg Fin.val h; dsimp at this; omega
        have hlast : (n - 1) + 1 = n := by omega
        have hprev : (n - 1 - 1) + 1 ≠ n := by omega
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          pythagoreanSmallCenter_apply, pythagoreanBigCenter_apply, hne0, hlast, hprev,
          ↓reduceIte, mul_one, mul_zero, zero_add]
        ring
      · have hne0 : i ≠ ⟨0, by omega⟩ := fun h ↦ hi0 (congr_arg Fin.val h)
        have hnotlast : i.val + 1 ≠ n := fun h ↦ hil (Fin.ext (by dsimp; omega))
        have hprev : (i.val - 1) + 1 ≠ n := by omega
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          pythagoreanSmallCenter_apply, pythagoreanBigCenter_apply, hne0, hil, hnotlast, hprev,
          ↓reduceIte, mul_zero, add_zero, sub_self, neg_zero]
  rw [heq]
  exact (matrixLattice _).neg_mem (pythagoreanColA_mem_matrixLattice p q ⟨n - 1, by omega⟩)

private lemma neg_one_mulVec_diff_centers_mem {n : ℕ} (hn : 2 ≤ n) (p q : ℝ) :
    (-1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ
        (pythagoreanSmallCenter n p q - pythagoreanBigCenter n q) -
      (pythagoreanSmallCenter n p q - pythagoreanBigCenter n q) ∈
      matrixLattice (pythagoreanMatrix n p q) := by
  have heq : (-1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ
        (pythagoreanSmallCenter n p q - pythagoreanBigCenter n q) -
      (pythagoreanSmallCenter n p q - pythagoreanBigCenter n q) =
      -pythagoreanColB n p q ⟨n - 1, by omega⟩ := by
    ext i
    rw [Pi.sub_apply, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.neg_apply,
      pythagoreanColB_apply, Pi.sub_apply, pythagoreanSmallCenter_apply,
      pythagoreanBigCenter_apply]
    by_cases hil : i.val + 1 = n
    · have h1 : ¬ (i.val < n - 1) := by omega
      have h2 : i.val = n - 1 := by omega
      rw [ite_eq_left hil, ite_eq_right h1, ite_eq_left h2]; ring
    · have h1 : i.val < n - 1 := by omega
      rw [ite_eq_right hil, ite_eq_left h1]; ring
  rw [heq]
  exact (matrixLattice _).neg_mem (pythagoreanColB_mem_matrixLattice hn p q ⟨n - 1, by omega⟩)

/-- For `n ≥ 2`, `0 < p < q`, and a signed-permutation matrix `S`, the following four stabilizer
conditions are equivalent:
1. `S` is negacyclic-Toeplitz (`IsNegacyclicToeplitz S`),
2. `S` fixes `matrixLattice (pythagoreanMatrix n p q)` setwise,
3. `(S * pythagoreanMatrix n p q) * X = pythagoreanMatrix n p q` has an integer matrix solution
   `X : Matrix (Fin n) (Fin n) ℤ`,
4. `S` extends to an affine symmetry `(S, v)` preserving `standardPythagoreanTiling n p q`. -/
theorem theorem3_lattice_stabilizer_iff {n : ℕ} (hn : 2 ≤ n) {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsSignedPermMatrix S) :
    (IsNegacyclicToeplitz S ↔
      S.mulVec '' (matrixLattice (pythagoreanMatrix n p q) : Set (Fin n → ℝ)) =
        (matrixLattice (pythagoreanMatrix n p q) : Set (Fin n → ℝ))) ∧
    (S.mulVec '' (matrixLattice (pythagoreanMatrix n p q) : Set (Fin n → ℝ)) =
        (matrixLattice (pythagoreanMatrix n p q) : Set (Fin n → ℝ)) ↔
      ∃ X : Matrix (Fin n) (Fin n) ℤ,
        (S * pythagoreanMatrix n p q) * X.map Int.cast = pythagoreanMatrix n p q) ∧
    (IsNegacyclicToeplitz S ↔
      ∃ v : Fin n → ℝ,
        hypercubeTilingSymmetry S v (standardPythagoreanTiling n p q) =
          standardPythagoreanTiling n p q) := by
  have hn1 : 1 ≤ n := by omega
  have hq : 0 < q := hp.trans hpq
  let A := pythagoreanMatrix n p q
  let L := matrixLattice A
  let cB := pythagoreanBigCenter n q
  let cS := pythagoreanSmallCenter n p q
  let d := cS - cB
  -- (A) ⇒ (D)
  have hA_to_D : IsNegacyclicToeplitz S →
      ∃ v : Fin n → ℝ,
        hypercubeTilingSymmetry S v (standardPythagoreanTiling n p q) =
          standardPythagoreanTiling n p q := by
    intro hnt
    obtain ⟨s, k, rfl⟩ := (isNegacyclicToeplitz_iff_exists_pm_pow_negacyclicShift hn1 hS).mp hnt
    have hJpow_lat : ∀ (m : ℕ) {w : Fin n → ℝ}, w ∈ L → ((negacyclicShift n) ^ m) *ᵥ w ∈ L := by
      intro m
      induction m with
      | zero => intro w hw; simpa using hw
      | succ m ih =>
        intro w hw
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        exact negacyclicShift_mulVec_lattice_subset hn1 p q ⟨_, ih hw, rfl⟩
    have hJpow_d : ∀ m : ℕ, ((negacyclicShift n) ^ m) *ᵥ d - d ∈ L := by
      intro m
      induction m with
      | zero => simp [L.zero_mem]
      | succ m ih =>
        have hsplit : ((negacyclicShift n) ^ (m + 1)) *ᵥ d - d =
            negacyclicShift n *ᵥ (((negacyclicShift n) ^ m) *ᵥ d - d) +
              (negacyclicShift n *ᵥ d - d) := by
          rw [pow_succ', ← Matrix.mulVec_mulVec,
            Matrix.mulVec_sub (A := negacyclicShift n) (x := ((negacyclicShift n) ^ m) *ᵥ d)
              (y := d),
            sub_add_sub_cancel]
        rw [hsplit]
        exact L.add_mem (negacyclicShift_mulVec_lattice_subset hn1 p q ⟨_, ih, rfl⟩)
          (negacyclicShift_mulVec_diff_centers_mem hn p q)
    let M : Matrix (Fin n) (Fin n) ℝ := (if s then (-1 : ℝ) else 1) • (negacyclicShift n) ^ k.val
    have hM_lat : ∀ {w : Fin n → ℝ}, w ∈ L → M *ᵥ w ∈ L := by
      intro w hw
      dsimp only [M]
      cases s
      · simp only [Bool.false_eq_true, ↓reduceIte, one_smul]; exact hJpow_lat k.val hw
      · rw [ite_eq_left rfl, Matrix.smul_mulVec, neg_one_smul]
        exact L.neg_mem (hJpow_lat k.val hw)
    have hM_inv : M * ((if s then (-1 : ℝ) else 1) •
        (-(negacyclicShift n) ^ (n - k.val))) = 1 := by
      dsimp only [M]
      have hpow : (negacyclicShift n) ^ k.val * (negacyclicShift n) ^ (n - k.val) =
          -(1 : Matrix (Fin n) (Fin n) ℝ) := by
        rw [← pow_add, Nat.add_sub_of_le k.isLt.le, negacyclicShift_pow_self hn1]
      cases s <;> simp [hpow]
    have hMinv_lat : ∀ {w : Fin n → ℝ}, w ∈ L →
        ((if s then (-1 : ℝ) else 1) • (-(negacyclicShift n) ^ (n - k.val))) *ᵥ w ∈ L := by
      intro w hw
      cases s
      · simp only [Bool.false_eq_true, ↓reduceIte, one_smul, Matrix.neg_mulVec]
        exact L.neg_mem (hJpow_lat (n - k.val) hw)
      · simp only [↓reduceIte, smul_neg, neg_one_smul, neg_neg]
        exact hJpow_lat (n - k.val) hw
    have hM_d : M *ᵥ d - d ∈ L := by
      dsimp only [M]
      cases s
      · simp only [Bool.false_eq_true, ↓reduceIte, one_smul]; exact hJpow_d k.val
      · simp only [↓reduceIte]
        have hsplit : ((-1 : ℝ) • (negacyclicShift n) ^ k.val) *ᵥ d - d =
            -((negacyclicShift n) ^ k.val *ᵥ d - d) +
              ((-1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ d - d) := by
          rw [Matrix.smul_mulVec, neg_one_smul, Matrix.neg_mulVec, Matrix.one_mulVec]; abel
        rw [hsplit]
        exact L.add_mem (L.neg_mem (hJpow_d k.val)) (neg_one_mulVec_diff_centers_mem hn p q)
    refine ⟨cB - M *ᵥ cB, ?_⟩
    ext ⟨c, r⟩
    simp only [mem_hypercubeTilingSymmetry_iff, mem_standardPythagoreanTiling_iff]
    constructor
    · rintro ⟨⟨c', r'⟩, (⟨hr', w, hw, hc'⟩ | ⟨hr', w, hw, hc'⟩), hEq⟩
      · dsimp only at hr' hc'
        rcases Prod.mk.inj hEq with ⟨hc_eq, hr_eq⟩
        dsimp only at hc_eq hr_eq
        refine Or.inl ⟨hr_eq.symm.trans hr', M *ᵥ w, hM_lat hw, ?_⟩
        rw [← hc_eq, hc', Matrix.mulVec_add]
        change M *ᵥ w + M *ᵥ cB + (cB - M *ᵥ cB) = M *ᵥ w + cB
        abel
      · dsimp only at hr' hc'
        rcases Prod.mk.inj hEq with ⟨hc_eq, hr_eq⟩
        dsimp only at hc_eq hr_eq
        refine Or.inr
          ⟨hr_eq.symm.trans hr', M *ᵥ w + (M *ᵥ d - d), L.add_mem (hM_lat hw) hM_d, ?_⟩
        have hcS : cS = d + cB := by dsimp only [d]; abel
        rw [← hc_eq, hc', Matrix.mulVec_add]
        change M *ᵥ w + M *ᵥ cS + (cB - M *ᵥ cB) = M *ᵥ w + (M *ᵥ d - d) + cS
        rw [hcS, Matrix.mulVec_add]; abel
    · rintro (⟨hr_eq, u, hu, hc_eq⟩ | ⟨hr_eq, u, hu, hc_eq⟩)
      · let w := ((if s then (-1 : ℝ) else 1) • (-(negacyclicShift n) ^ (n - k.val))) *ᵥ u
        refine ⟨(w + cB, q), Or.inl ⟨rfl, w, hMinv_lat hu, rfl⟩, Prod.ext ?_ hr_eq.symm⟩
        change M *ᵥ (w + cB) + (cB - M *ᵥ cB) = c
        rw [hc_eq, Matrix.mulVec_add]
        have hMw : M *ᵥ w = u := by
          dsimp only [w]; rw [Matrix.mulVec_mulVec, hM_inv, Matrix.one_mulVec]
        rw [hMw]; change u + M *ᵥ cB + (cB - M *ᵥ cB) = u + cB; abel
      · let u' := u - (M *ᵥ d - d)
        let w := ((if s then (-1 : ℝ) else 1) • (-(negacyclicShift n) ^ (n - k.val))) *ᵥ u'
        refine ⟨(w + cS, p), Or.inr ⟨rfl, w, hMinv_lat (L.sub_mem hu hM_d), rfl⟩,
          Prod.ext ?_ hr_eq.symm⟩
        change M *ᵥ (w + cS) + (cB - M *ᵥ cB) = c
        have hcS : cS = d + cB := by dsimp only [d]; abel
        have hMw : M *ᵥ w = u' := by
          dsimp only [w]; rw [Matrix.mulVec_mulVec, hM_inv, Matrix.one_mulVec]
        rw [hc_eq, Matrix.mulVec_add, hMw]
        change u' + M *ᵥ cS + (cB - M *ᵥ cB) = u + cS
        rw [hcS, Matrix.mulVec_add]; dsimp only [u']; abel
  -- (D) ⇒ (B)
  have hD_to_B : (∃ v : Fin n → ℝ,
      hypercubeTilingSymmetry S v (standardPythagoreanTiling n p q) =
        standardPythagoreanTiling n p q) →
      S.mulVec '' (L : Set (Fin n → ℝ)) = (L : Set (Fin n → ℝ)) := by
    rintro ⟨v, hv⟩
    have hcB_mem : (S *ᵥ cB + v, q) ∈ standardPythagoreanTiling n p q := by
      rw [← hv]
      exact ⟨(cB, q), mem_standardPythagoreanTiling_iff.mpr
        (Or.inl ⟨rfl, 0, L.zero_mem, by change cB = 0 + cB; simp⟩), rfl⟩
    rcases mem_standardPythagoreanTiling_iff.mp hcB_mem with ⟨_, w₀, hw₀, hw₀_eq⟩ | ⟨hqp, _⟩
    · have hw₀_eq' : S *ᵥ cB + v = w₀ + cB := hw₀_eq
      ext u
      simp only [Set.mem_image, SetLike.mem_coe]
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hmem : (S *ᵥ (w + cB) + v, q) ∈ standardPythagoreanTiling n p q := by
          rw [← hv]; exact ⟨(w + cB, q),
            mem_standardPythagoreanTiling_iff.mpr (Or.inl ⟨rfl, w, hw, rfl⟩), rfl⟩
        rcases mem_standardPythagoreanTiling_iff.mp hmem with ⟨_, w', hw', hw'_eq⟩ | ⟨hqp, _⟩
        · have hw'_eq' : S *ᵥ (w + cB) + v = w' + cB := hw'_eq
          have hdiff : S *ᵥ w = w' - w₀ := by
            rw [Matrix.mulVec_add] at hw'_eq'
            have h1 : S *ᵥ w + (w₀ + cB) = w' + cB := by
              calc S *ᵥ w + (w₀ + cB) = S *ᵥ w + (S *ᵥ cB + v) := by rw [hw₀_eq']
                _ = S *ᵥ w + S *ᵥ cB + v := by abel
                _ = w' + cB := hw'_eq'
            exact eq_sub_of_add_eq (add_right_cancel (by simpa [add_assoc] using h1))
          exact hdiff ▸ L.sub_mem hw' hw₀
        · exact (hpq.ne' hqp).elim
      · intro hu
        have hmem : (u + w₀ + cB, q) ∈ hypercubeTilingSymmetry S v
            (standardPythagoreanTiling n p q) := by
          rw [hv]
          exact mem_standardPythagoreanTiling_iff.mpr
            (Or.inl ⟨rfl, u + w₀, L.add_mem hu hw₀, rfl⟩)
        rcases mem_hypercubeTilingSymmetry_iff.mp hmem with ⟨⟨c', r'⟩, hc', hEq⟩
        rcases Prod.mk.inj hEq with ⟨hc_eq, hr'_eq⟩
        dsimp only at hc_eq hr'_eq
        rcases mem_standardPythagoreanTiling_iff.mp hc' with ⟨_, w, hw, hc'_eq⟩ | ⟨hr'p, _⟩
        · have hc'_eq' : c' = w + cB := hc'_eq
          refine ⟨w, hw, ?_⟩
          rw [hc'_eq', Matrix.mulVec_add] at hc_eq
          have h1 : S *ᵥ w + (w₀ + cB) = u + (w₀ + cB) := by
            calc S *ᵥ w + (w₀ + cB) = S *ᵥ w + (S *ᵥ cB + v) := by rw [hw₀_eq']
              _ = S *ᵥ w + S *ᵥ cB + v := by abel
              _ = u + w₀ + cB := hc_eq
              _ = u + (w₀ + cB) := by abel
          exact add_right_cancel h1
        · exact (hpq.ne' (hr'_eq.symm.trans hr'p)).elim
    · exact (hpq.ne' hqp).elim
  -- (B) ⇒ (A)
  have hB_to_A : S.mulVec '' (L : Set (Fin n → ℝ)) = (L : Set (Fin n → ℝ)) →
      IsNegacyclicToeplitz S := by
    intro hstab
    obtain ⟨σ, ε, hSspec⟩ := hS
    let bsign : Fin n → ℝ := fun k ↦ if ε k then -1 else 1
    have hbsign_pm : ∀ k, bsign k = 1 ∨ bsign k = -1 := fun k ↦ by
      dsimp [bsign]; cases ε k <;> simp
    have hbsign_sq : ∀ k, bsign k * bsign k = 1 := fun k ↦ by
      rcases hbsign_pm k with h | h <;> rw [h] <;> norm_num
    have hS_single : ∀ k : Fin n,
        S *ᵥ Pi.single k (1 : ℝ) = bsign k • Pi.single (σ k) (1 : ℝ) := by
      intro k; ext i
      rw [Matrix.mulVec_single_one, Matrix.col_apply, hSspec i k, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply]
      by_cases hik : i = σ k <;> simp [hik, bsign]
    have hSJ : S * negacyclicShift n = negacyclicShift n * S := by
      suffices hcol : ∀ j : Fin n,
          (S * negacyclicShift n) *ᵥ Pi.single j (1 : ℝ) =
            (negacyclicShift n * S) *ᵥ Pi.single j (1 : ℝ) by
        ext i j
        have hj := congr_fun (hcol j) i
        simpa [Matrix.mulVec_single_one] using hj
      intro j
      let j' : Fin n := ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      let δj : ℝ := if j.val + 1 < n then -1 else 1
      have hj'_ne : j' ≠ j := by
        intro h; have hv := congr_arg Fin.val h; dsimp [j'] at hv
        by_cases hjl : j.val + 1 < n
        · rw [Nat.mod_eq_of_lt hjl] at hv; omega
        · rw [show j.val + 1 = n by omega, Nat.mod_self] at hv; omega
      have hSaj_mem : S *ᵥ pythagoreanColA n p q j ∈ L := by
        rw [← SetLike.mem_coe, ← hstab]
        exact ⟨pythagoreanColA n p q j, pythagoreanColA_mem_matrixLattice p q j, rfl⟩
      let s : ℝ := bsign j * bsign j' * δj
      have hs_pm : s = 1 ∨ s = -1 := by
        dsimp only [s, δj]
        rcases hbsign_pm j with h1 | h1 <;> rcases hbsign_pm j' with h2 | h2 <;>
          split_ifs <;> simp [h1, h2]
      let v : Fin n → ℝ :=
        q • Pi.single (σ j) (1 : ℝ) + (s * p) • Pi.single (σ j') (1 : ℝ)
      have hv_eq : v = bsign j • (S *ᵥ pythagoreanColA n p q j) := by
        rw [pythagoreanColA_eq_comb hn p q j, Matrix.mulVec_add, Matrix.mulVec_smul,
          Matrix.mulVec_smul, hS_single j, hS_single j']
        dsimp only [v, s, δj, j']
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hsq := hbsign_sq j
        let a : ℝ := Pi.single (M := fun _ ↦ ℝ) (σ j) 1 i
        let b : ℝ := Pi.single (M := fun _ ↦ ℝ)
          (σ ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩) 1 i
        change q * a + bsign j * bsign ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ *
            (if j.val + 1 < n then -1 else 1) * p * b =
          bsign j * (q * (bsign j * a) +
            (if j.val + 1 < n then -1 else 1) * p *
              (bsign ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ * b))
        calc q * a + bsign j * bsign ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ *
              (if j.val + 1 < n then -1 else 1) * p * b
            = (bsign j * bsign j) * (q * a) +
              bsign j * bsign ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ *
                (if j.val + 1 < n then -1 else 1) * p * b := by rw [hsq, one_mul]
          _ = bsign j * (q * (bsign j * a) +
              (if j.val + 1 < n then -1 else 1) * p *
                (bsign ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ * b)) := by ring
      have hv_mem : v ∈ L := by
        rw [hv_eq]
        rcases hbsign_pm j with h | h
        · rw [h, one_smul]; exact hSaj_mem
        · rw [h, neg_one_smul]; exact L.neg_mem hSaj_mem
      have hσ_ne : σ j ≠ σ j' := fun h ↦ hj'_ne (σ.injective h).symm
      have hv_col : v = pythagoreanColA n p q (σ j) := by
        by_contra hne
        exact not_mem_lattice_q_pm_p hn hp hpq hs_pm hne hv_mem
      let sj' : Fin n := ⟨((σ j).val + 1) % n, Nat.mod_lt _ (by omega)⟩
      let δsj : ℝ := if (σ j).val + 1 < n then -1 else 1
      have hcol_eq : v = q • Pi.single (σ j) (1 : ℝ) + (δsj * p) • Pi.single sj' (1 : ℝ) :=
        hv_col.trans (pythagoreanColA_eq_comb hn p q (σ j))
      have hidx_eq : σ j' = sj' := by
        by_contra hne
        have hval := congr_fun hcol_eq (σ j')
        dsimp only [v] at hval
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hσ_ne.symm,
          ↓reduceIte, mul_zero, zero_add, mul_one, hne, add_zero] at hval
        rcases hs_pm with hs1 | hs1 <;> rw [hs1] at hval <;> linarith
      have hs_eq : s = δsj := by
        rw [← hidx_eq] at hcol_eq
        have hval := congr_fun hcol_eq (σ j')
        dsimp only [v] at hval
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hσ_ne.symm,
          ↓reduceIte, mul_zero, zero_add, mul_one] at hval
        nlinarith
      have hJ_single : ∀ k : Fin n,
          negacyclicShift n *ᵥ Pi.single k (1 : ℝ) =
            (-(if k.val + 1 < n then (-1 : ℝ) else 1)) •
              Pi.single ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩ (1 : ℝ) := fun k ↦ by
        rw [negacyclicShift_mulVec_single hn1]
        split_ifs with hk
        · have hmod : (⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨k.val + 1, hk⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hk)
          rw [hmod]; simp
        · have hmod : (⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, hn1⟩ := by
            apply Fin.ext; dsimp; rw [show k.val + 1 = n by omega, Nat.mod_self]
          rw [hmod]; simp
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hJ_single j, hS_single j,
        Matrix.mulVec_smul, Matrix.mulVec_smul, hS_single j', hJ_single (σ j),
        smul_smul, smul_smul, hidx_eq]
      congr 1
      have hsq := hbsign_sq j
      dsimp only [s] at hs_eq
      calc -(if j.val + 1 < n then (-1 : ℝ) else 1) * bsign j'
          = -(bsign j * bsign j) * (δj * bsign j') := by rw [hsq]; dsimp [δj]; ring
        _ = -(bsign j * (bsign j * bsign j' * δj)) := by ring
        _ = -(bsign j * δsj) := by rw [hs_eq]
        _ = bsign j * -(if (σ j).val + 1 < n then (-1 : ℝ) else 1) := by dsimp [δsj]; ring
    exact (isNegacyclicToeplitz_iff_comm_negacyclicShift S).mpr hSJ
  -- (B) ↔ (C)
  have hB_iff_C : (S.mulVec '' (L : Set (Fin n → ℝ)) = (L : Set (Fin n → ℝ))) ↔
      ∃ X : Matrix (Fin n) (Fin n) ℤ,
        (S * A) * X.map Int.cast = A := by
    constructor
    · intro hstab
      have hcol : ∀ j : Fin n, ∃ z : Fin n → ℤ, (S * A) *ᵥ (fun k ↦ (z k : ℝ)) =
          pythagoreanColA n p q j := fun j ↦ by
        have hmem : pythagoreanColA n p q j ∈ S.mulVec '' (L : Set (Fin n → ℝ)) := by
          rw [hstab]; exact pythagoreanColA_mem_matrixLattice p q j
        rcases hmem with ⟨_, ⟨z, rfl⟩, hEq⟩
        exact ⟨z, by rw [← Matrix.mulVec_mulVec]; exact hEq⟩
      choose z hz using hcol
      refine ⟨Matrix.of fun i j ↦ z j i, ?_⟩
      ext i j
      have hmul : ((S * A) * (Matrix.of fun r c ↦ z c r).map (Int.cast : ℤ → ℝ)) i j =
          ((S * A) *ᵥ fun k ↦ (z j k : ℝ)) i := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [hmul, hz j, pythagoreanColA_apply]
    · rintro ⟨X, hX⟩
      have hdet_eq : S.det * A.det * (X.det : ℝ) = A.det := by
        have h := congr_arg Matrix.det hX
        have hmap : X.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix X := rfl
        rw [Matrix.det_mul, Matrix.det_mul, hmap, ← RingHom.map_det] at h
        simpa using h
      have hAdet : A.det ≠ 0 := pythagoreanMatrix_det_ne_zero hn1 hp hq
      have hSX : S.det * (X.det : ℝ) = 1 :=
        mul_right_cancel₀ hAdet (by linarith)
      have hXdet_pm : X.det = 1 ∨ X.det = -1 := by
        rcases hS.det_eq_pm_one with h1 | h1 <;> rw [h1] at hSX
        · left; exact_mod_cast (by linarith : (X.det : ℝ) = 1)
        · right; exact_mod_cast (by linarith : (X.det : ℝ) = -1)
      have hXdet_sq : X.det * X.det = 1 := by rcases hXdet_pm with h | h <;> rw [h] <;> decide
      let Y : Matrix (Fin n) (Fin n) ℤ := X.det • X.adjugate
      have hXY : X * Y = 1 := by
        dsimp only [Y]; rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hXdet_sq, one_smul]
      have hXY_real : X.map (Int.cast : ℤ → ℝ) * Y.map (Int.cast : ℤ → ℝ) = 1 := by
        have hmap : X.map (Int.cast : ℤ → ℝ) * Y.map (Int.cast : ℤ → ℝ) =
            (X * Y).map (Int.cast : ℤ → ℝ) := by
          ext i j; simp [Matrix.mul_apply]
        rw [hmap, hXY]; ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
      have hSA : S * A = A * Y.map Int.cast := by
        calc S * A = (S * A) * (1 : Matrix (Fin n) (Fin n) ℝ) := (Matrix.mul_one _).symm
          _ = (S * A) * (X.map Int.cast * Y.map Int.cast) := by rw [hXY_real]
          _ = ((S * A) * X.map Int.cast) * Y.map Int.cast := (Matrix.mul_assoc _ _ _).symm
          _ = A * Y.map Int.cast := by rw [hX]
      ext u
      simp only [Set.mem_image, SetLike.mem_coe]
      constructor
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        refine ⟨Y *ᵥ z, ?_⟩
        rw [Matrix.mulVec_mulVec, hSA, ← Matrix.mulVec_mulVec]
        ext i
        simp [Matrix.mulVec, dotProduct]
      · rintro ⟨z, rfl⟩
        refine ⟨A *ᵥ fun i ↦ ((X *ᵥ z) i : ℝ), ⟨X *ᵥ z, rfl⟩, ?_⟩
        rw [Matrix.mulVec_mulVec]
        have hcast : (fun i ↦ ((X *ᵥ z) i : ℝ)) = X.map Int.cast *ᵥ fun i ↦ (z i : ℝ) := by
          ext i; simp [Matrix.mulVec, dotProduct]
        rw [hcast, Matrix.mulVec_mulVec, hX]
  have hA_iff_B : IsNegacyclicToeplitz S ↔
      S.mulVec '' (L : Set (Fin n → ℝ)) = (L : Set (Fin n → ℝ)) :=
    ⟨fun h ↦ hD_to_B (hA_to_D h), hB_to_A⟩
  have hA_iff_D : IsNegacyclicToeplitz S ↔
      ∃ v : Fin n → ℝ,
        hypercubeTilingSymmetry S v (standardPythagoreanTiling n p q) =
          standardPythagoreanTiling n p q :=
    ⟨hA_to_D, fun h ↦ hB_to_A (hD_to_B h)⟩
  exact ⟨hA_iff_B, hB_iff_C, hA_iff_D⟩

/-- Explicit bijection between `Bool × Fin n` and the stabilizer
`{S ∈ B'_n | IsNegacyclicToeplitz S}` (`n ≥ 1`), sending `(s, k)` to `± J^k`. -/
def pythagoreanStabilizerEquiv {n : ℕ} (hn : 1 ≤ n) :
    Bool × Fin n ≃
      {S : Matrix (Fin n) (Fin n) ℝ // IsSignedPermMatrix S ∧ IsNegacyclicToeplitz S} := by
  have hJ_sp : ∀ k : ℕ, IsSignedPermMatrix ((negacyclicShift n) ^ k) := fun k ↦ by
    induction k with
    | zero => simpa using isSignedPermMatrix_one (n := n)
    | succ k ih =>
      rw [pow_succ]; exact isSignedPermMatrix_mul ih (isSignedPermMatrix_negacyclicShift hn)
  refine Equiv.ofBijective
    (fun p ↦ ⟨(if p.1 then (-1 : ℝ) else 1) • (negacyclicShift n) ^ p.2.val,
      ⟨by cases p.1
          · simpa using hJ_sp p.2.val
          · simpa using isSignedPermMatrix_neg (hJ_sp p.2.val),
       (isNegacyclicToeplitz_iff_comm_negacyclicShift _).mpr
         (by rw [Matrix.smul_mul, Matrix.mul_smul, Commute.pow_self])⟩⟩) ⟨?_, ?_⟩
  · rintro ⟨s₁, k₁⟩ ⟨s₂, k₂⟩ h
    have hmat : ((if s₁ then (-1 : ℝ) else 1) • (negacyclicShift n) ^ k₁.val) =
        ((if s₂ then (-1 : ℝ) else 1) • (negacyclicShift n) ^ k₂.val) := congr_arg Subtype.val h
    have hcol := congr_arg (fun M ↦ M *ᵥ Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) hmat
    simp only [Matrix.smul_mulVec, negacyclicShift_pow_mulVec_single_zero hn] at hcol
    have hk : k₁ = k₂ := by
      by_contra hne
      have hval := congr_fun hcol k₁
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte, mul_one, hne,
        mul_zero] at hval
      cases s₁ <;> norm_num at hval
    subst hk
    have hs : s₁ = s₂ := by
      have hval := congr_fun hcol k₁
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte, mul_one] at hval
      cases s₁ <;> cases s₂ <;> simp at hval ⊢ <;> norm_num at hval
    rw [hs]
  · rintro ⟨S, hS, hnt⟩
    obtain ⟨s, k, hEq⟩ := (isNegacyclicToeplitz_iff_exists_pm_pow_negacyclicShift hn hS).mp hnt
    exact ⟨(s, k), Subtype.ext hEq.symm⟩

/-- For every `n ≥ 1`, the set of negacyclic-Toeplitz signed-permutation `n × n` matrices is
finite of cardinality `2 * n`. -/
theorem card_pythagoreanStabilizer {n : ℕ} (hn : 1 ≤ n) :
    ({S : Matrix (Fin n) (Fin n) ℝ | IsSignedPermMatrix S ∧ IsNegacyclicToeplitz S}).Finite ∧
      Nat.card {S : Matrix (Fin n) (Fin n) ℝ // IsSignedPermMatrix S ∧ IsNegacyclicToeplitz S} =
        2 * n := by
  have heq := pythagoreanStabilizerEquiv hn
  refine ⟨Set.finite_coe_iff.mp (Finite.of_equiv (Bool × Fin n) heq), ?_⟩
  rw [← Nat.card_congr heq, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_bool, Fintype.card_fin]

end Papers.arxiv_2204_11529
