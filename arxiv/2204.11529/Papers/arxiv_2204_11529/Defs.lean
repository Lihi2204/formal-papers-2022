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

/-!
# Shared Definitions for Higher-Dimensional Pythagorean Hypercube Tilings

Shared canonical definitions and basic matrix identities for Jakob Führer, *Filling space with
hypercubes of two sizes -- The pythagorean tiling in higher dimensions* (`arXiv:2204.11529v2`),
proved under standard Lean axioms:

1. `negacyclicShift n`: the `n × n` negacyclic shift matrix `J` with `J (i + 1) i = 1` for
   `i < n - 1`, `J 0 (n - 1) = -1`, and `0` elsewhere, satisfying `J ^ n = -1`.
2. `pythagoreanMatrix n p q`: the `n × n` matrix `A = q • 1 - p • J`, whose columns are
   `a_k = q e_k - p e_{k+1}` (`k < n - 1`) and `a_{n-1} = p e_0 + q e_{n-1}`.
3. `pythagoreanBigCenter`, `pythagoreanSmallCenter`, `pythagoreanDomain`,
   `pythagoreanHalfOpenDomain`: the fundamental domain `[0, q]^n ∪ ([0, p]^{n-1} × [q, q + p])`
   and its half-open counterpart.
4. `standardPythagoreanTiling n p q`: the lattice tiling of `Fin n → ℝ` by translates along
   `matrixLattice (pythagoreanMatrix n p q)` of the big cube `[0, q]^n` and the small cube
   `[0, p]^{n-1} × [q, q + p]`.

## Main declarations

- `Papers.arxiv_2204_11529.negacyclicShift`, `Papers.arxiv_2204_11529.pythagoreanMatrix`
- `Papers.arxiv_2204_11529.pythagoreanBigCenter`,
  `Papers.arxiv_2204_11529.pythagoreanSmallCenter`
- `Papers.arxiv_2204_11529.pythagoreanDomain`,
  `Papers.arxiv_2204_11529.pythagoreanHalfOpenDomain`
- `Papers.arxiv_2204_11529.standardPythagoreanTiling`

## Source correspondence

- `paper.tex`: Section 2 (`A` matrix,
  `C = [0,q)^n ∪ [0,p)^{n-1} × [q,q+p)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2204_11529

open EuclideanGeometry
open scoped Matrix Pointwise

/-! ### Negacyclic shift matrix `J` and Pythagorean matrix `A = q I - p J` -/

/-- The `n × n` negacyclic shift matrix `J`: for `i, j : Fin n`, `J i j = 1` if `i.val = j.val + 1`,
`J i j = -1` if `i.val = 0 ∧ j.val + 1 = n`, and `0` otherwise. -/
@[expose] def negacyclicShift (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.val = j.val + 1 then 1
    else if i.val = 0 ∧ j.val + 1 = n then -1
    else 0

theorem negacyclicShift_def (n : ℕ) :
    negacyclicShift n = Matrix.of fun i j ↦
      if i.val = j.val + 1 then (1 : ℝ)
      else if i.val = 0 ∧ j.val + 1 = n then -1
      else 0 := rfl

@[simp, grind =]
theorem negacyclicShift_apply {n : ℕ} (i j : Fin n) :
    negacyclicShift n i j =
      if i.val = j.val + 1 then 1
      else if i.val = 0 ∧ j.val + 1 = n then -1
      else 0 := rfl

/-- The `n × n` Pythagorean lattice matrix `A = q I - p J`, with diagonal entries `q`,
subdiagonal entries `-p`, and top-right entry `p` when `n ≥ 2`. -/
@[expose] def pythagoreanMatrix (n : ℕ) (p q : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  q • (1 : Matrix (Fin n) (Fin n) ℝ) - p • negacyclicShift n

theorem pythagoreanMatrix_def (n : ℕ) (p q : ℝ) :
    pythagoreanMatrix n p q = q • (1 : Matrix (Fin n) (Fin n) ℝ) - p • negacyclicShift n := rfl

@[simp, grind =]
theorem pythagoreanMatrix_apply {n : ℕ} (p q : ℝ) (i j : Fin n) :
    pythagoreanMatrix n p q i j =
      q * (if i = j then 1 else 0) -
        p * (if i.val = j.val + 1 then 1 else if i.val = 0 ∧ j.val + 1 = n then -1 else 0) := by
  simp [pythagoreanMatrix, Matrix.one_apply]

/-- For `n ≥ 2` and `j < n - 1`, column `j` of `pythagoreanMatrix n p q` is
`q e_j - p e_{j + 1}`. -/
theorem pythagoreanMatrix_col_lt {n : ℕ} (p q : ℝ) (j : Fin n) (hj : j.val + 1 < n) :
    (fun i ↦ pythagoreanMatrix n p q i j) =
      q • Pi.single j (1 : ℝ) - p • Pi.single (⟨j.val + 1, hj⟩ : Fin n) (1 : ℝ) := by
  ext i
  have hneq : (⟨j.val + 1, hj⟩ : Fin n) ≠ j := fun h ↦ by
    have := congr_arg Fin.val h; dsimp at this; omega
  have hjne : j.val + 1 ≠ n := by omega
  simp only [pythagoreanMatrix_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases hij : i = j
  · subst hij
    simp [hjne, Ne.symm hneq]
  · by_cases hi1 : i = ⟨j.val + 1, hj⟩
    · subst hi1; simp [hij]
    · have h1 : i.val ≠ j.val + 1 := fun h ↦ hi1 (Fin.ext h)
      simp [hij, h1, hjne, hi1]

/-- For `n ≥ 2`, the last column `n - 1` of `pythagoreanMatrix n p q` is
`p e_0 + q e_{n - 1}`. -/
theorem pythagoreanMatrix_col_last {n : ℕ} (hn : 2 ≤ n) (p q : ℝ) :
    (fun i ↦ pythagoreanMatrix n p q i ⟨n - 1, by omega⟩) =
      p • Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℝ) +
        q • Pi.single (⟨n - 1, by omega⟩ : Fin n) (1 : ℝ) := by
  ext i
  have hlast : (n - 1) + 1 = n := by omega
  simp only [pythagoreanMatrix_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    hlast, and_true]
  by_cases hi0 : i = ⟨0, by omega⟩
  · subst hi0
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
      have := congr_arg Fin.val h; dsimp at this; omega
    have h1 : (0 : ℕ) ≠ n := by omega
    simp [hne, h1]
  · by_cases hil : i = ⟨n - 1, by omega⟩
    · subst hil
      have h1 : n - 1 ≠ n := by omega
      have h0 : n - 1 ≠ 0 := by omega
      simp [hi0, h1, h0]
    · have h1 : i.val ≠ n := by omega
      have h0 : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      simp [hi0, hil, h1, h0]

/-- `negacyclicShift n` is a signed-permutation matrix for every `n ≥ 1`. -/
theorem isSignedPermMatrix_negacyclicShift {n : ℕ} (hn : 1 ≤ n) :
    IsSignedPermMatrix (negacyclicShift n) := by
  let σ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective (fun j : Fin n ↦ ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩)
      (Finite.injective_iff_bijective.mp fun j₁ j₂ h ↦ by
        have hv : (j₁.val + 1) % n = (j₂.val + 1) % n := congr_arg Fin.val h
        by_cases h1 : j₁.val + 1 < n <;> by_cases h2 : j₂.val + 1 < n
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; exact Fin.ext (by omega)
        · have : j₂.val + 1 = n := by omega
          rw [Nat.mod_eq_of_lt h1, this, Nat.mod_self] at hv; omega
        · have : j₁.val + 1 = n := by omega
          rw [this, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
        · exact Fin.ext (by omega))
  refine ⟨σ, fun j ↦ decide (j.val + 1 = n), fun i j ↦ ?_⟩
  rw [negacyclicShift_apply]
  by_cases hj : j.val + 1 < n
  · have hσj : σ j = ⟨j.val + 1, hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
    have hne : j.val + 1 ≠ n := by omega
    by_cases hi : i.val = j.val + 1
    · have his : i = σ j := Fin.ext (by rw [hσj]; exact hi)
      rw [ite_eq_left hi, ite_eq_left his]; simp [hne]
    · have his : i ≠ σ j := fun h ↦ hi (by rw [h, hσj])
      have hf : ¬ (i.val = 0 ∧ j.val + 1 = n) := fun h ↦ hne h.2
      rw [ite_eq_right hi, ite_eq_right hf, ite_eq_right his]
  · have hlast : j.val + 1 = n := by omega
    have hσj : σ j = ⟨0, hn⟩ := Fin.ext (by change (j.val + 1) % n = 0; rw [hlast, Nat.mod_self])
    have hi_ne : i.val ≠ j.val + 1 := by omega
    by_cases hi0 : i.val = 0
    · have his : i = σ j := Fin.ext (by rw [hσj]; exact hi0)
      rw [ite_eq_right hi_ne, ite_eq_left ⟨hi0, hlast⟩, ite_eq_left his]; simp [hlast]
    · have his : i ≠ σ j := fun h ↦ hi0 (by rw [h, hσj])
      have hf : ¬ (i.val = 0 ∧ j.val + 1 = n) := fun h ↦ hi0 h.1
      rw [ite_eq_right hi_ne, ite_eq_right hf, ite_eq_right his]

/-- Action of `negacyclicShift n` on a vector `x : Fin n → ℝ`. -/
theorem negacyclicShift_mulVec_apply {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (i : Fin n) :
    (negacyclicShift n *ᵥ x) i =
      if _ : i.val = 0 then -x ⟨n - 1, by omega⟩ else x ⟨i.val - 1, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct]
  split_ifs with hi
  · rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
    · have h1 : i.val ≠ (⟨n - 1, by omega⟩ : Fin n).val + 1 := by dsimp; omega
      have h2 : i.val = 0 ∧ (⟨n - 1, by omega⟩ : Fin n).val + 1 = n := ⟨hi, by dsimp; omega⟩
      rw [negacyclicShift_apply, ite_eq_right h1, ite_eq_left h2, neg_one_mul]
    · intro j _ hj
      have hjv : j.val ≠ n - 1 := fun h ↦ hj (Fin.ext h)
      have hjl : j.val < n := j.isLt
      have h1 : i.val ≠ j.val + 1 := by omega
      have h2 : ¬ (i.val = 0 ∧ j.val + 1 = n) := fun h ↦ hjv (by omega)
      rw [negacyclicShift_apply, ite_eq_right h1, ite_eq_right h2, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin n)]
    · have h1 : i.val = (⟨i.val - 1, by omega⟩ : Fin n).val + 1 := by dsimp; omega
      rw [negacyclicShift_apply, ite_eq_left h1, one_mul]
    · intro j _ hj
      have hjv : j.val ≠ i.val - 1 := fun h ↦ hj (Fin.ext h)
      have h1 : i.val ≠ j.val + 1 := by omega
      have h2 : ¬ (i.val = 0 ∧ j.val + 1 = n) := fun h ↦ hi h.1
      rw [negacyclicShift_apply, ite_eq_right h1, ite_eq_right h2, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Powers of `negacyclicShift n` satisfy `J ^ n = -1` for every `n ≥ 1`. -/
theorem negacyclicShift_pow_self {n : ℕ} (hn : 1 ≤ n) :
    (negacyclicShift n) ^ n = -(1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hpow : ∀ (k : ℕ) (hk : k ≤ n) (x : Fin n → ℝ) (i : Fin n),
      (((negacyclicShift n) ^ k) *ᵥ x) i =
        if _ : k ≤ i.val then x ⟨i.val - k, by omega⟩
        else -x ⟨i.val + n - k, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro _ x i
      simp
    | succ k ih =>
      intro hk x i
      rw [pow_succ', ← Matrix.mulVec_mulVec, negacyclicShift_mulVec_apply hn]
      split_ifs with hi0 hle
      · omega
      · rw [ih (by omega)]
        have hk' : k ≤ n - 1 := by omega
        simp only [hk', ↓reduceDIte, neg_inj]
        exact congr_arg x (Fin.ext (by dsimp; omega))
      · rw [ih (by omega)]
        have hk' : k ≤ i.val - 1 := by omega
        simp only [hk', ↓reduceDIte]
        exact congr_arg x (Fin.ext (by dsimp; omega))
      · rw [ih (by omega)]
        have hk' : ¬ k ≤ i.val - 1 := by omega
        simp only [hk', ↓reduceDIte, neg_inj]
        exact congr_arg x (Fin.ext (by dsimp; omega))
  ext i j
  have h := congr_fun (funext fun r ↦ hpow n le_rfl (Pi.single j (1 : ℝ)) r) i
  have hlt : ¬ n ≤ i.val := not_le.mpr i.isLt
  simp only [hlt, ↓reduceDIte, Matrix.mulVec_single_one, Matrix.col_apply] at h
  rw [h, Matrix.neg_apply, Matrix.one_apply]
  have hidx : (⟨i.val + n - n, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
  rw [hidx, Pi.single_apply]

/-- Explicit algebraic inverse identity:
`(q I - p J) * (∑_{k=0}^{n-1} q^{n-1-k} p^k J^k) = (q^n + p^n) I` for `n ≥ 1`. -/
theorem pythagoreanMatrix_mul_adjugate {n : ℕ} (hn : 1 ≤ n) (p q : ℝ) :
    pythagoreanMatrix n p q *
      (∑ k ∈ Finset.range n, (q ^ (n - 1 - k) * p ^ k) • (negacyclicShift n) ^ k) =
      (q ^ n + p ^ n) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  let J := negacyclicShift n
  have htel :
      (q • (1 : Matrix (Fin n) (Fin n) ℝ) - p • J) *
        (∑ k ∈ Finset.range n, (q ^ (n - 1 - k) * p ^ k) • J ^ k) =
      ∑ k ∈ Finset.range n,
        ((q ^ (n - k) * p ^ k) • J ^ k - (q ^ (n - 1 - k) * p ^ (k + 1)) • J ^ (k + 1)) := by
    rw [sub_mul, Finset.sum_sub_distrib]
    have h1 : (q • (1 : Matrix (Fin n) (Fin n) ℝ)) *
        (∑ k ∈ Finset.range n, (q ^ (n - 1 - k) * p ^ k) • J ^ k) =
        ∑ k ∈ Finset.range n, (q ^ (n - k) * p ^ k) • J ^ k := by
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      congr 1
      have hexp : n - k = (n - 1 - k) + 1 := by omega
      rw [hexp, pow_succ]; ring
    have h2 : (p • J) *
        (∑ k ∈ Finset.range n, (q ^ (n - 1 - k) * p ^ k) • J ^ k) =
        ∑ k ∈ Finset.range n, (q ^ (n - 1 - k) * p ^ (k + 1)) • J ^ (k + 1) := by
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ']
      congr 1; rw [pow_succ]; ring
    rw [h1, h2]
  rw [pythagoreanMatrix, htel]
  let f : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ (q ^ (n - k) * p ^ k) • J ^ k
  have hsum :
      ∑ k ∈ Finset.range n,
        ((q ^ (n - k) * p ^ k) • J ^ k - (q ^ (n - 1 - k) * p ^ (k + 1)) • J ^ (k + 1)) =
      ∑ k ∈ Finset.range n, (f k - f (k + 1)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [f, show n - (k + 1) = n - 1 - k by omega]
  rw [hsum, Finset.sum_range_sub' f n]
  dsimp only [f]
  rw [Nat.sub_zero, pow_zero, mul_one, pow_zero, Nat.sub_self, pow_zero, one_mul,
    show J ^ n = -(1 : Matrix (Fin n) (Fin n) ℝ) from negacyclicShift_pow_self hn,
    smul_neg, sub_neg_eq_add, add_smul]

/-! ### Fundamental domain and standard Pythagorean tiling -/

/-- Lower corner of the small cube `[0, p]^{n-1} × [q, q + p]`: `q` in the last coordinate
(`n - 1`) and `0` in all other coordinates. -/
@[expose] def pythagoreanSmallCorner (n : ℕ) (q : ℝ) : Fin n → ℝ :=
  fun i ↦ if i.val + 1 = n then q else 0

theorem pythagoreanSmallCorner_def (n : ℕ) (q : ℝ) :
    pythagoreanSmallCorner n q = fun i ↦ if i.val + 1 = n then q else 0 := rfl

@[simp, grind =]
theorem pythagoreanSmallCorner_apply {n : ℕ} (q : ℝ) (i : Fin n) :
    pythagoreanSmallCorner n q i = if i.val + 1 = n then q else 0 := rfl

/-- Center of the big cube `[0, q]^n`. -/
@[expose] def pythagoreanBigCenter (n : ℕ) (q : ℝ) : Fin n → ℝ :=
  fun _ ↦ q / 2

theorem pythagoreanBigCenter_def (n : ℕ) (q : ℝ) :
    pythagoreanBigCenter n q = fun _ ↦ q / 2 := rfl

@[simp, grind =]
theorem pythagoreanBigCenter_apply {n : ℕ} (q : ℝ) (i : Fin n) :
    pythagoreanBigCenter n q i = q / 2 := rfl

/-- Center of the small cube `[0, p]^{n-1} × [q, q + p]`. -/
@[expose] def pythagoreanSmallCenter (n : ℕ) (p q : ℝ) : Fin n → ℝ :=
  fun i ↦ pythagoreanSmallCorner n q i + p / 2

theorem pythagoreanSmallCenter_def (n : ℕ) (p q : ℝ) :
    pythagoreanSmallCenter n p q = fun i ↦ pythagoreanSmallCorner n q i + p / 2 := rfl

@[simp, grind =]
theorem pythagoreanSmallCenter_apply {n : ℕ} (p q : ℝ) (i : Fin n) :
    pythagoreanSmallCenter n p q i = (if i.val + 1 = n then q else 0) + p / 2 := rfl

/-- The closed fundamental domain `[0, q]^n ∪ ([0, p]^{n-1} × [q, q + p])`. -/
@[expose] def pythagoreanDomain (n : ℕ) (p q : ℝ) : Set (Fin n → ℝ) :=
  cornerHypercube (0 : Fin n → ℝ) q ∪ cornerHypercube (pythagoreanSmallCorner n q) p

theorem pythagoreanDomain_def (n : ℕ) (p q : ℝ) :
    pythagoreanDomain n p q =
      cornerHypercube (0 : Fin n → ℝ) q ∪ cornerHypercube (pythagoreanSmallCorner n q) p := rfl

/-- The half-open fundamental domain `[0, q)^n ∪ ([0, p)^{n-1} × [q, q + p))`. -/
@[expose] def pythagoreanHalfOpenDomain (n : ℕ) (p q : ℝ) : Set (Fin n → ℝ) :=
  halfOpenCornerHypercube (0 : Fin n → ℝ) q ∪
    halfOpenCornerHypercube (pythagoreanSmallCorner n q) p

theorem pythagoreanHalfOpenDomain_def (n : ℕ) (p q : ℝ) :
    pythagoreanHalfOpenDomain n p q =
      halfOpenCornerHypercube (0 : Fin n → ℝ) q ∪
        halfOpenCornerHypercube (pythagoreanSmallCorner n q) p := rfl

/-- The standard higher-dimensional Pythagorean lattice tiling of `Fin n → ℝ` with small side `p`
and big side `q` (for `0 < p < q`), generated by `matrixLattice (pythagoreanMatrix n p q)` acting
on the two base cubes `[0, q]^n` and `[0, p]^{n-1} × [q, q + p]`. -/
@[expose] def standardPythagoreanTiling (n : ℕ) (p q : ℝ) : Set ((Fin n → ℝ) × ℝ) :=
  {t | (t.2 = q ∧ ∃ v ∈ matrixLattice (pythagoreanMatrix n p q),
          t.1 = v + pythagoreanBigCenter n q) ∨
       (t.2 = p ∧ ∃ v ∈ matrixLattice (pythagoreanMatrix n p q),
          t.1 = v + pythagoreanSmallCenter n p q)}

theorem standardPythagoreanTiling_def (n : ℕ) (p q : ℝ) :
    standardPythagoreanTiling n p q =
      {t | (t.2 = q ∧ ∃ v ∈ matrixLattice (pythagoreanMatrix n p q),
              t.1 = v + pythagoreanBigCenter n q) ∨
           (t.2 = p ∧ ∃ v ∈ matrixLattice (pythagoreanMatrix n p q),
              t.1 = v + pythagoreanSmallCenter n p q)} := rfl

@[simp, grind =]
theorem mem_standardPythagoreanTiling_iff {n : ℕ} {p q : ℝ} {t : (Fin n → ℝ) × ℝ} :
    t ∈ standardPythagoreanTiling n p q ↔
      (t.2 = q ∧ ∃ v ∈ matrixLattice (pythagoreanMatrix n p q),
        t.1 = v + pythagoreanBigCenter n q) ∨
      (t.2 = p ∧ ∃ v ∈ matrixLattice (pythagoreanMatrix n p q),
        t.1 = v + pythagoreanSmallCenter n p q) := Iff.rfl

end Papers.arxiv_2204_11529
