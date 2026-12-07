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
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2204_11529.Defs
public import Papers.arxiv_2204_11529.Existence

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Set.Card

/-!
# Section 3 (Periodicity and Torus Tiling) of Führer's Higher-Dimensional Pythagorean Tiling

Formalizes under standard Lean axioms the periodicity and discrete torus tiling part of Section 3
of Jakob Führer, *Filling space with hypercubes of two sizes -- The pythagorean tiling in higher
dimensions* (`arXiv:2204.11529v2`):

**Theorem 4** (coordinate periodicity and discrete torus tiling):
For coprime positive integers `p, q : ℕ`, the minimal positive axis period of the Pythagorean
lattice along every coordinate axis `e_i` is `p ^ n + q ^ n`. For `n ≥ 2` and `0 < p < q` with
`Nat.Coprime p q`, this induces a unilateral lattice tiling of the discrete torus
`(Fin n → ZMod (p ^ n + q ^ n))` by `(p ^ n + q ^ n) ^ (n - 1)` big hypercubes of side `q` and
`(p ^ n + q ^ n) ^ (n - 1)` small hypercubes of side `p` (yielding for `p = 1, q = 2` the
optimal packing of `(2 ^ n + 1) ^ (n - 1)` cubes of side `2` in `(ZMod (2 ^ n + 1)) ^ n`).

## Main declarations

- `Papers.arxiv_2204_11529.negacyclicShiftInt`,
  `Papers.arxiv_2204_11529.pythagoreanIntMatrix`,
  `Papers.arxiv_2204_11529.pythagoreanIntMatrix_map_cast`.
- `Papers.arxiv_2204_11529.theorem4_axis_period_mem`,
  `Papers.arxiv_2204_11529.theorem4_axis_period_dvd`,
  `Papers.arxiv_2204_11529.theorem4_min_axis_period`.
- `Papers.arxiv_2204_11529.torusHypercube`,
  `Papers.arxiv_2204_11529.torusShareFullFacet`,
  `Papers.arxiv_2204_11529.pythagoreanTorusLattice`,
  `Papers.arxiv_2204_11529.pythagoreanTorusSmallCorner`,
  `Papers.arxiv_2204_11529.theorem4_torus_tiling`,
  `Papers.arxiv_2204_11529.card_pythagoreanTorusLattice`,
  `Papers.arxiv_2204_11529.remark_packing_p1_q2`.

## Source correspondence

- `paper.tex`: Section 3 (Theorem 4 and Remark on `q = 2, p = 1`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_11529

open EuclideanGeometry
open scoped Matrix Pointwise

/-! ### Theorem 4 (Coordinate periodicity and discrete torus tiling) -/

/-- The integer `n × n` negacyclic shift matrix `J_ℤ` over `ℤ`. -/
@[expose] def negacyclicShiftInt (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦
    if i.val = j.val + 1 then 1
    else if i.val = 0 ∧ j.val + 1 = n then -1
    else 0

theorem negacyclicShiftInt_def (n : ℕ) :
    negacyclicShiftInt n =
      Matrix.of fun i j ↦
        if i.val = j.val + 1 then (1 : ℤ)
        else if i.val = 0 ∧ j.val + 1 = n then -1
        else 0 := rfl

@[simp, grind =]
theorem negacyclicShiftInt_apply {n : ℕ} (i j : Fin n) :
    negacyclicShiftInt n i j =
      if i.val = j.val + 1 then 1
      else if i.val = 0 ∧ j.val + 1 = n then -1
      else 0 := rfl

/-- The integer Pythagorean lattice matrix `A_ℤ = q I - p J_ℤ` over `ℤ`. -/
@[expose] def pythagoreanIntMatrix (n p q : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  (q : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - (p : ℤ) • negacyclicShiftInt n

theorem pythagoreanIntMatrix_def (n p q : ℕ) :
    pythagoreanIntMatrix n p q =
      (q : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - (p : ℤ) • negacyclicShiftInt n := rfl

@[simp, grind =]
theorem pythagoreanIntMatrix_apply {n : ℕ} (p q : ℕ) (i j : Fin n) :
    pythagoreanIntMatrix n p q i j =
      (q : ℤ) * (if i = j then 1 else 0) -
        (p : ℤ) *
          (if i.val = j.val + 1 then 1 else if i.val = 0 ∧ j.val + 1 = n then -1 else 0) := by
  rw [pythagoreanIntMatrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.one_apply, negacyclicShiftInt, Matrix.of_apply, smul_eq_mul, smul_eq_mul]

private lemma negacyclicShiftInt_map_cast (n : ℕ) :
    (negacyclicShiftInt n).map (Int.cast : ℤ → ℝ) = negacyclicShift n := by
  ext i j
  simp only [Matrix.map_apply, negacyclicShiftInt, Matrix.of_apply, negacyclicShift_apply]
  split_ifs <;> simp

private lemma negacyclicShiftInt_pow_map_cast (n k : ℕ) :
    ((negacyclicShiftInt n) ^ k).map (Int.cast : ℤ → ℝ) = (negacyclicShift n) ^ k := by
  induction k with
  | zero => ext i j; by_cases hij : i = j <;> simp [hij]
  | succ k ih =>
    have hmul : ((negacyclicShiftInt n) ^ k * negacyclicShiftInt n).map (Int.cast : ℤ → ℝ) =
        ((negacyclicShiftInt n) ^ k).map (Int.cast : ℤ → ℝ) *
          (negacyclicShiftInt n).map (Int.cast : ℤ → ℝ) := by ext i j; simp [Matrix.mul_apply]
    rw [pow_succ, pow_succ, hmul, ih, negacyclicShiftInt_map_cast]

/-- Casting `pythagoreanIntMatrix n p q` to `ℝ` recovers `pythagoreanMatrix n p q`. -/
theorem pythagoreanIntMatrix_map_cast (n p q : ℕ) :
    (pythagoreanIntMatrix n p q).map (Int.cast : ℤ → ℝ) =
      pythagoreanMatrix n (p : ℝ) (q : ℝ) := by
  ext i j
  simp only [Matrix.map_apply, pythagoreanIntMatrix_apply, pythagoreanMatrix_apply]
  push_cast; split_ifs <;> simp

private def pythagoreanIntAdjugate (n p q : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  ∑ k ∈ Finset.range n,
    (((q : ℤ) ^ (n - 1 - k) * (p : ℤ) ^ k) • (negacyclicShiftInt n) ^ k)

private lemma pythagoreanIntAdjugate_map_cast (n p q : ℕ) :
    (pythagoreanIntAdjugate n p q).map (Int.cast : ℤ → ℝ) =
      ∑ k ∈ Finset.range n,
        (((q : ℝ) ^ (n - 1 - k) * (p : ℝ) ^ k) • (negacyclicShift n) ^ k) := by
  ext i j
  simp only [Matrix.map_apply, pythagoreanIntAdjugate, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h := congr_fun (congr_fun (negacyclicShiftInt_pow_map_cast n k) i) j
  simp only [Matrix.map_apply] at h; rw [h]

private lemma pythagoreanIntMatrix_mul_adjugate {n : ℕ} (hn : 1 ≤ n) (p q : ℕ) :
    pythagoreanIntMatrix n p q * pythagoreanIntAdjugate n p q =
      ((p ^ n + q ^ n : ℕ) : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  ext i j; apply Int.cast_injective (α := ℝ)
  have hmul : ((pythagoreanIntMatrix n p q * pythagoreanIntAdjugate n p q) i j : ℝ) =
      ((pythagoreanIntMatrix n p q).map (Int.cast : ℤ → ℝ) *
        (pythagoreanIntAdjugate n p q).map (Int.cast : ℤ → ℝ)) i j := by simp [Matrix.mul_apply]
  rw [hmul, pythagoreanIntMatrix_map_cast, pythagoreanIntAdjugate_map_cast,
    pythagoreanMatrix_mul_adjugate hn (p : ℝ) (q : ℝ)]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Nat.cast_add, Nat.cast_pow,
    Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_natCast]
  by_cases hij : i = j <;> simp [hij, add_comm]

private lemma pythagoreanIntAdjugate_mul_matrix {n : ℕ} (hn : 1 ≤ n) (p q : ℕ) :
    pythagoreanIntAdjugate n p q * pythagoreanIntMatrix n p q =
      ((p ^ n + q ^ n : ℕ) : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  have hcomm : pythagoreanIntAdjugate n p q * pythagoreanIntMatrix n p q =
      pythagoreanIntMatrix n p q * pythagoreanIntAdjugate n p q := by
    let J := negacyclicShiftInt n
    change (∑ k ∈ Finset.range n, (((q : ℤ) ^ (n - 1 - k) * (p : ℤ) ^ k) • J ^ k)) *
        ((q : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - (p : ℤ) • J) =
      ((q : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - (p : ℤ) • J) *
        (∑ k ∈ Finset.range n, (((q : ℤ) ^ (n - 1 - k) * (p : ℤ) ^ k) • J ^ k))
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hJk : J ^ k * J = J * J ^ k := Commute.pow_self J k
    simp only [mul_sub, sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul,
      hJk, smul_smul]
    rw [mul_comm _ (q : ℤ), mul_comm _ (p : ℤ)]
  rw [hcomm, pythagoreanIntMatrix_mul_adjugate hn]

private lemma negacyclicShift_pow_mulVec_apply {n : ℕ} (hn : 1 ≤ n) :
    ∀ (k : ℕ), k ≤ n → ∀ (x : Fin n → ℝ) (i : Fin n),
      (((negacyclicShift n) ^ k) *ᵥ x) i =
        if _ : k ≤ i.val then x ⟨i.val - k, by omega⟩
        else -x ⟨i.val + n - k, by omega⟩ := fun k ↦ by
  induction k with
  | zero => intro _ x i; simp
  | succ k ih =>
    intro hk x i
    rw [pow_succ', ← Matrix.mulVec_mulVec, negacyclicShift_mulVec_apply hn]
    split_ifs with hi0 hle
    · omega
    · rw [ih (by omega)]; have hk' : k ≤ n - 1 := by omega
      simp only [hk', ↓reduceDIte, neg_inj]; exact congr_arg x (Fin.ext (by dsimp; omega))
    · rw [ih (by omega)]; have hk' : k ≤ i.val - 1 := by omega
      simp only [hk', ↓reduceDIte]; exact congr_arg x (Fin.ext (by dsimp; omega))
    · rw [ih (by omega)]; have hk' : ¬ k ≤ i.val - 1 := by omega
      simp only [hk', ↓reduceDIte, neg_inj]; exact congr_arg x (Fin.ext (by dsimp; omega))

private lemma pythagoreanIntAdjugate_diag {n : ℕ} (hn : 1 ≤ n) (p q : ℕ) (i : Fin n) :
    pythagoreanIntAdjugate n p q i i = (q : ℤ) ^ (n - 1) := by
  apply Int.cast_injective (α := ℝ)
  have hcast : ((pythagoreanIntAdjugate n p q i i : ℤ) : ℝ) =
      (pythagoreanIntAdjugate n p q).map (Int.cast : ℤ → ℝ) i i := rfl
  rw [hcast, pythagoreanIntAdjugate_map_cast, Matrix.sum_apply, Finset.sum_eq_single 0]
  · simp
  · intro k hk hk0
    have hkn : k < n := Finset.mem_range.mp hk
    have hdiag : ((negacyclicShift n) ^ k) i i = 0 := by
      have h := negacyclicShift_pow_mulVec_apply hn k hkn.le (Pi.single i (1 : ℝ)) i
      rw [Matrix.mulVec_single_one, Matrix.col_apply] at h; rw [h]
      split_ifs with hle
      · have hne : (⟨i.val - k, by omega⟩ : Fin n) ≠ i := fun he ↦ by
          have := congr_arg Fin.val he; dsimp at this; omega
        simp [hne]
      · have hne : (⟨i.val + n - k, by omega⟩ : Fin n) ≠ i := fun he ↦ by
          have := congr_arg Fin.val he; dsimp at this; omega
        simp [hne]
    simp [Matrix.smul_apply, hdiag]
  · intro h0; exact (h0 (Finset.mem_range.mpr hn)).elim

/-- For every `n ≥ 1`, `p, q : ℕ`, and coordinate `i : Fin n`, `(p ^ n + q ^ n) • e_i` belongs
to `matrixLattice (pythagoreanMatrix n p q)`. -/
theorem theorem4_axis_period_mem {n : ℕ} (hn : 1 ≤ n) (p q : ℕ) (i : Fin n) :
    ((p ^ n + q ^ n : ℕ) : ℝ) • Pi.single i (1 : ℝ) ∈
      matrixLattice (pythagoreanMatrix n (p : ℝ) (q : ℝ)) := by
  rw [mem_matrixLattice_iff]
  refine ⟨pythagoreanIntAdjugate n p q *ᵥ Pi.single i (1 : ℤ), ?_⟩
  ext r
  have hmul : (pythagoreanMatrix n (p : ℝ) (q : ℝ) *ᵥ
      fun k ↦ ((pythagoreanIntAdjugate n p q *ᵥ Pi.single i (1 : ℤ)) k : ℝ)) r =
      (((pythagoreanIntMatrix n p q * pythagoreanIntAdjugate n p q) *ᵥ
        Pi.single i (1 : ℤ)) r : ℝ) := by
    rw [← Matrix.mulVec_mulVec, ← pythagoreanIntMatrix_map_cast]
    simp [Matrix.mulVec, dotProduct]
  rw [hmul, pythagoreanIntMatrix_mul_adjugate hn, Matrix.smul_mulVec, Matrix.one_mulVec]
  by_cases hri : r = i <;> simp [hri]

/-- For `n ≥ 1`, coprime `p, q : ℕ`, and `i : Fin n`, every positive integer `l` such that
`l • e_i` belongs to `matrixLattice (pythagoreanMatrix n p q)` is divisible by `p ^ n + q ^ n`. -/
theorem theorem4_axis_period_dvd {n : ℕ} (hn : 1 ≤ n) {p q : ℕ} (hcop : Nat.Coprime p q)
    (i : Fin n) :
    ∀ l : ℕ, 0 < l →
      (l : ℝ) • Pi.single i (1 : ℝ) ∈ matrixLattice (pythagoreanMatrix n (p : ℝ) (q : ℝ)) →
      (p ^ n + q ^ n) ∣ l := by
  intro l _ hl
  rcases mem_matrixLattice_iff.mp hl with ⟨z, hz⟩
  have hz_int : pythagoreanIntMatrix n p q *ᵥ z = (l : ℤ) • Pi.single i (1 : ℤ) := by
    ext r; apply Int.cast_injective (α := ℝ)
    have hr := congr_fun hz r; rw [← pythagoreanIntMatrix_map_cast] at hr
    have hL : ((pythagoreanIntMatrix n p q *ᵥ z) r : ℝ) =
        ((pythagoreanIntMatrix n p q).map (Int.cast : ℤ → ℝ) *ᵥ fun k ↦ (z k : ℝ)) r := by
      simp [Matrix.mulVec, dotProduct]
    rw [hL, hr]; by_cases hri : r = i <;> simp [hri]
  have hmul := congr_arg (fun v ↦ (pythagoreanIntAdjugate n p q *ᵥ v) i) hz_int
  rw [Matrix.mulVec_mulVec, pythagoreanIntAdjugate_mul_matrix hn, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Matrix.mulVec_single_one, Matrix.col_apply, pythagoreanIntAdjugate_diag hn] at hmul
  have hdvd_nat : (p ^ n + q ^ n) ∣ l * q ^ (n - 1) :=
    Int.ofNat_dvd.mp ⟨z i, by push_cast at hmul ⊢; linarith⟩
  have hcop_q : Nat.Coprime (p ^ n + q ^ n) q := by
    rcases dvd_pow_self q (show n ≠ 0 by omega) with ⟨m, hm⟩
    rw [Nat.Coprime, hm, Nat.gcd_add_mul_left_left]; exact hcop.pow_left n
  exact (hcop_q.pow_right (n - 1)).dvd_of_dvd_mul_right hdvd_nat

/-- For `n ≥ 1`, coprime positive integers `p, q : ℕ`, and `i : Fin n`, the least positive
integer `l` with `l • e_i ∈ matrixLattice (pythagoreanMatrix n p q)` equals `p ^ n + q ^ n`. -/
theorem theorem4_min_axis_period {n : ℕ} (hn : 1 ≤ n) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) (i : Fin n) :
    sInf {l : ℕ | 0 < l ∧
      (l : ℝ) • Pi.single i (1 : ℝ) ∈ matrixLattice (pythagoreanMatrix n (p : ℝ) (q : ℝ))} =
      p ^ n + q ^ n := by
  have hmem : p ^ n + q ^ n ∈ {l : ℕ | 0 < l ∧
      (l : ℝ) • Pi.single i (1 : ℝ) ∈ matrixLattice (pythagoreanMatrix n (p : ℝ) (q : ℝ))} :=
    ⟨add_pos (pow_pos hp n) (pow_pos hq n), theorem4_axis_period_mem hn p q i⟩
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ fun l ⟨hl0, hlmem⟩ ↦ ?_)
  exact Nat.le_of_dvd hl0 (theorem4_axis_period_dvd hn hcop i l hl0 hlmem)

/-! ### Discrete torus hypercubes, torus lattice, and Theorem 4 (torus tiling) -/

/-- A discrete axis-aligned hypercube of side length `r` and lower corner `c` in the discrete
torus `Fin n → ZMod N`. -/
@[expose] def torusHypercube {n : ℕ} (N : ℕ) (c : Fin n → ZMod N) (r : ℕ) : Set (Fin n → ZMod N) :=
  {x | ∀ i, ∃ k : Fin r, x i = c i + (k.val : ZMod N)}

theorem torusHypercube_def {n : ℕ} (N : ℕ) (c : Fin n → ZMod N) (r : ℕ) :
    torusHypercube N c r = {x | ∀ i, ∃ k : Fin r, x i = c i + (k.val : ZMod N)} := rfl

@[simp, grind =]
theorem mem_torusHypercube_iff {n : ℕ} {N : ℕ} {c x : Fin n → ZMod N} {r : ℕ} :
    x ∈ torusHypercube N c r ↔ ∀ i, ∃ k : Fin r, x i = c i + (k.val : ZMod N) := Iff.rfl

/-- Two discrete hypercubes of equal side length `r` in `Fin n → ZMod N` share a full facet if
their lower corners differ by `± r • e_i`. -/
@[expose] def torusShareFullFacet {n : ℕ} (N : ℕ) (c₁ c₂ : Fin n → ZMod N) (r : ℕ) : Prop :=
  ∃ i : Fin n,
    c₂ = c₁ + (r : ZMod N) • Pi.single i 1 ∨ c₁ = c₂ + (r : ZMod N) • Pi.single i 1

theorem torusShareFullFacet_def {n : ℕ} (N : ℕ) (c₁ c₂ : Fin n → ZMod N) (r : ℕ) :
    torusShareFullFacet N c₁ c₂ r =
      (∃ i : Fin n,
        c₂ = c₁ + (r : ZMod N) • Pi.single i 1 ∨ c₁ = c₂ + (r : ZMod N) • Pi.single i 1) := rfl

@[simp, grind =]
theorem torusShareFullFacet_iff {n : ℕ} {N : ℕ} {c₁ c₂ : Fin n → ZMod N} {r : ℕ} :
    torusShareFullFacet N c₁ c₂ r ↔
      ∃ i : Fin n,
        c₂ = c₁ + (r : ZMod N) • Pi.single i 1 ∨ c₁ = c₂ + (r : ZMod N) • Pi.single i 1 := Iff.rfl

/-- The image of the integer Pythagorean lattice `A_ℤ ℤⁿ` in the discrete torus
`Fin n → ZMod (p ^ n + q ^ n)`. -/
@[expose] def pythagoreanTorusLattice (n p q : ℕ) : AddSubgroup (Fin n → ZMod (p ^ n + q ^ n)) where
  carrier := Set.range fun z : Fin n → ℤ ↦
    fun i ↦ ((pythagoreanIntMatrix n p q *ᵥ z) i : ZMod (p ^ n + q ^ n))
  add_mem' := by
    rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩
    refine ⟨z₁ + z₂, ?_⟩
    ext i; simp [Matrix.mulVec_add]
  zero_mem' := ⟨0, by ext i; simp⟩
  neg_mem' := by
    rintro _ ⟨z, rfl⟩
    refine ⟨-z, ?_⟩
    ext i; simp [Matrix.mulVec_neg]

theorem pythagoreanTorusLattice_def (n p q : ℕ) :
    (pythagoreanTorusLattice n p q : Set (Fin n → ZMod (p ^ n + q ^ n))) =
      Set.range fun z : Fin n → ℤ ↦
        fun i ↦ ((pythagoreanIntMatrix n p q *ᵥ z) i : ZMod (p ^ n + q ^ n)) := rfl

@[simp, grind =]
theorem mem_pythagoreanTorusLattice_iff {n p q : ℕ} {v : Fin n → ZMod (p ^ n + q ^ n)} :
    v ∈ pythagoreanTorusLattice n p q ↔
      ∃ z : Fin n → ℤ,
        (fun i ↦ ((pythagoreanIntMatrix n p q *ᵥ z) i : ZMod (p ^ n + q ^ n))) = v := Iff.rfl

/-- Lower corner of the base small hypercube `[0, p)^{n-1} × [q, q + p)` on the discrete torus
`Fin n → ZMod (p ^ n + q ^ n)`. -/
@[expose] def pythagoreanTorusSmallCorner (n p q : ℕ) : Fin n → ZMod (p ^ n + q ^ n) :=
  fun i ↦ if i.val + 1 = n then (q : ZMod (p ^ n + q ^ n)) else 0

theorem pythagoreanTorusSmallCorner_def (n p q : ℕ) :
    pythagoreanTorusSmallCorner n p q =
      fun i ↦ if i.val + 1 = n then (q : ZMod (p ^ n + q ^ n)) else 0 := rfl

@[simp, grind =]
theorem pythagoreanTorusSmallCorner_apply {n p q : ℕ} (i : Fin n) :
    pythagoreanTorusSmallCorner n p q i =
      if i.val + 1 = n then (q : ZMod (p ^ n + q ^ n)) else 0 := rfl

/-- Reduction mod `p ^ n + q ^ n` maps an integer vector into `pythagoreanTorusLattice n p q` if
and only if its real embedding belongs to `matrixLattice (pythagoreanMatrix n p q)`. -/
private lemma intCast_mem_pythagoreanTorusLattice_iff {n p q : ℕ} (hn : 1 ≤ n) (x : Fin n → ℤ) :
    (fun i ↦ (x i : ZMod (p ^ n + q ^ n))) ∈ pythagoreanTorusLattice n p q ↔
      (fun i ↦ (x i : ℝ)) ∈ matrixLattice (pythagoreanMatrix n (p : ℝ) (q : ℝ)) := by
  constructor
  · rintro ⟨z, hz⟩
    have hdvd : ∀ i : Fin n,
        ((p ^ n + q ^ n : ℕ) : ℤ) ∣ x i - (pythagoreanIntMatrix n p q *ᵥ z) i :=
      fun i ↦ (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congr_fun hz i)
    choose k hk using hdvd
    refine mem_matrixLattice_iff.mpr ⟨z + pythagoreanIntAdjugate n p q *ᵥ k, ?_⟩
    have hx_eq : pythagoreanIntMatrix n p q *ᵥ (z + pythagoreanIntAdjugate n p q *ᵥ k) = x := by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, pythagoreanIntMatrix_mul_adjugate hn,
        Matrix.smul_mulVec, Matrix.one_mulVec]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hk i]
    ext i
    rw [← pythagoreanIntMatrix_map_cast]
    have hL : ((pythagoreanIntMatrix n p q).map (Int.cast : ℤ → ℝ) *ᵥ
        fun j ↦ ((z + pythagoreanIntAdjugate n p q *ᵥ k) j : ℝ)) i =
        ((pythagoreanIntMatrix n p q *ᵥ (z + pythagoreanIntAdjugate n p q *ᵥ k)) i : ℝ) := by
      simp [Matrix.mulVec, dotProduct]
    rw [hL, hx_eq]
  · intro hx
    rcases mem_matrixLattice_iff.mp hx with ⟨z, hz⟩
    refine ⟨z, ?_⟩; ext i; dsimp only
    have hzeq : (pythagoreanIntMatrix n p q *ᵥ z) i = x i := by
      apply Int.cast_injective (α := ℝ)
      have hi := congr_fun hz i; rw [← pythagoreanIntMatrix_map_cast] at hi
      have hL : ((pythagoreanIntMatrix n p q *ᵥ z) i : ℝ) =
          ((pythagoreanIntMatrix n p q).map (Int.cast : ℤ → ℝ) *ᵥ fun j ↦ (z j : ℝ)) i := by
        simp [Matrix.mulVec, dotProduct]
      rw [hL, hi]
    rw [hzeq]

/-- Helper for torus disjointness: integer points inside the two base cubes whose difference lifts
to `matrixLattice A` must lie in the same cube at the same integer offset. -/
private lemma torus_overlap_eq {n p q : ℕ} (hn : 2 ≤ n) (hp : 0 < p) (hpq : p < q)
    {v₁ v₂ : Fin n → ZMod (p ^ n + q ^ n)}
    (hv₁ : v₁ ∈ pythagoreanTorusLattice n p q) (hv₂ : v₂ ∈ pythagoreanTorusLattice n p q)
    {c₁ c₂ : Fin n → ℤ} {r₁ r₂ : ℕ} {k₁ : Fin n → Fin r₁} {k₂ : Fin n → Fin r₂}
    (hpt₁ : (fun i ↦ ((c₁ i + (k₁ i).val : ℤ) : ℝ) + 1 / 2) ∈
      interior (pythagoreanDomain n (p : ℝ) (q : ℝ)))
    (hpt₂ : (fun i ↦ ((c₂ i + (k₂ i).val : ℤ) : ℝ) + 1 / 2) ∈
      interior (pythagoreanDomain n (p : ℝ) (q : ℝ)))
    (heq : ∀ i, v₁ i + ((c₁ i : ZMod (p ^ n + q ^ n)) + ((k₁ i).val : ZMod (p ^ n + q ^ n))) =
      v₂ i + ((c₂ i : ZMod (p ^ n + q ^ n)) + ((k₂ i).val : ZMod (p ^ n + q ^ n)))) :
    v₁ = v₂ ∧ ∀ i, c₁ i + (k₁ i).val = c₂ i + (k₂ i).val := by
  have hp_r : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hpq_r : (p : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hpq
  let d : Fin n → ℤ := fun i ↦ (c₂ i + (k₂ i).val) - (c₁ i + (k₁ i).val)
  have hd_torus : (fun i ↦ (d i : ZMod (p ^ n + q ^ n))) = v₁ - v₂ := by
    ext i; have hi := heq i; dsimp only [d]; push_cast; rw [Pi.sub_apply]; linear_combination -hi
  have hd_lat : (fun i ↦ (d i : ℝ)) ∈ matrixLattice (pythagoreanMatrix n (p : ℝ) (q : ℝ)) :=
    (intCast_mem_pythagoreanTorusLattice_iff (by omega) d).mp
      (hd_torus ▸ (pythagoreanTorusLattice n p q).sub_mem hv₁ hv₂)
  have hd_zero : (fun i ↦ (d i : ℝ)) = 0 := by
    by_contra hd0
    have hdisj := remark3_disjoint_interior_vadd hn hp_r hpq_r hd_lat hd0
    have hmem : (fun i ↦ ((c₂ i + (k₂ i).val : ℤ) : ℝ) + 1 / 2) ∈
        (fun i ↦ (d i : ℝ)) +ᵥ interior (pythagoreanDomain n (p : ℝ) (q : ℝ)) := by
      refine Set.mem_vadd_set.mpr ⟨_, hpt₁, ?_⟩
      ext i; simp only [vadd_eq_add, Pi.add_apply, d]; push_cast; ring
    exact Set.disjoint_left.mp hdisj hpt₂ hmem
  have hd_int : ∀ i, d i = 0 := fun i ↦
    Int.cast_injective (α := ℝ) (by simpa using congr_fun hd_zero i)
  refine ⟨sub_eq_zero.mp (by rw [← hd_torus]; ext i; simp [hd_int i]),
    fun i ↦ by have := hd_int i; dsimp only [d] at this; omega⟩

/-- For `n ≥ 2` and `0 < p < q` in `ℕ`, translates of the discrete hypercube of side `q` and the
shifted discrete hypercube of side `p` along `pythagoreanTorusLattice n p q` form a pairwise
disjoint, unilateral covering of `Fin n → ZMod (p ^ n + q ^ n)`. -/
theorem theorem4_torus_tiling {n p q : ℕ} (hn : 2 ≤ n) (hp : 0 < p) (hpq : p < q) :
    (∀ x : Fin n → ZMod (p ^ n + q ^ n),
      (∃ v ∈ pythagoreanTorusLattice n p q, x ∈ torusHypercube (p ^ n + q ^ n) v q) ∨
      (∃ v ∈ pythagoreanTorusLattice n p q,
        x ∈ torusHypercube (p ^ n + q ^ n) (v + pythagoreanTorusSmallCorner n p q) p)) ∧
    (∀ v₁ ∈ pythagoreanTorusLattice n p q, ∀ v₂ ∈ pythagoreanTorusLattice n p q, v₁ ≠ v₂ →
      Disjoint (torusHypercube (p ^ n + q ^ n) v₁ q) (torusHypercube (p ^ n + q ^ n) v₂ q)) ∧
    (∀ v₁ ∈ pythagoreanTorusLattice n p q, ∀ v₂ ∈ pythagoreanTorusLattice n p q, v₁ ≠ v₂ →
      Disjoint (torusHypercube (p ^ n + q ^ n) (v₁ + pythagoreanTorusSmallCorner n p q) p)
        (torusHypercube (p ^ n + q ^ n) (v₂ + pythagoreanTorusSmallCorner n p q) p)) ∧
    (∀ v₁ ∈ pythagoreanTorusLattice n p q, ∀ v₂ ∈ pythagoreanTorusLattice n p q,
      Disjoint (torusHypercube (p ^ n + q ^ n) v₁ q)
        (torusHypercube (p ^ n + q ^ n) (v₂ + pythagoreanTorusSmallCorner n p q) p)) ∧
    (∀ v₁ ∈ pythagoreanTorusLattice n p q, ∀ v₂ ∈ pythagoreanTorusLattice n p q,
      ¬ torusShareFullFacet (p ^ n + q ^ n) v₁ v₂ q) ∧
    (∀ v₁ ∈ pythagoreanTorusLattice n p q, ∀ v₂ ∈ pythagoreanTorusLattice n p q,
      ¬ torusShareFullFacet (p ^ n + q ^ n)
        (v₁ + pythagoreanTorusSmallCorner n p q) (v₂ + pythagoreanTorusSmallCorner n p q) p) := by
  have hp_r : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hpq_r : (p : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hpq
  have hbig_int : ∀ k : Fin n → Fin q,
      (fun i ↦ (((0 : Fin n → ℤ) i + (k i).val : ℤ) : ℝ) + 1 / 2) ∈
        interior (pythagoreanDomain n (p : ℝ) (q : ℝ)) := fun k ↦ by
    have hsub : openHypercube (pythagoreanBigCenter n (q : ℝ)) (q : ℝ) ⊆
        interior (pythagoreanDomain n (p : ℝ) (q : ℝ)) := by
      rw [← interior_closedHypercube, closedHypercube_eq_cornerHypercube, pythagoreanDomain_def]
      have hc : (fun i : Fin n ↦ pythagoreanBigCenter n (q : ℝ) i - (q : ℝ) / 2) = 0 := by
        ext i; simp [pythagoreanBigCenter_apply]
      rw [hc]; exact interior_mono Set.subset_union_left
    refine hsub (mem_openHypercube_iff.mpr fun i ↦ ?_)
    have hki : ((k i).val : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (k i).isLt
    have hk0 : (0 : ℝ) ≤ ((k i).val : ℝ) := Nat.cast_nonneg _
    rw [pythagoreanBigCenter_apply]; simp only [Pi.zero_apply, zero_add, Int.cast_natCast]
    exact ⟨by linarith, by linarith⟩
  let scZ : Fin n → ℤ := fun i ↦ if i.val + 1 = n then (q : ℤ) else 0
  have hscZ_mod : ∀ i : Fin n,
      (scZ i : ZMod (p ^ n + q ^ n)) = pythagoreanTorusSmallCorner n p q i := fun i ↦ by
    dsimp only [scZ]; rw [pythagoreanTorusSmallCorner_apply]; split_ifs <;> simp
  have hsmall_int : ∀ k : Fin n → Fin p,
      (fun i ↦ ((scZ i + (k i).val : ℤ) : ℝ) + 1 / 2) ∈
        interior (pythagoreanDomain n (p : ℝ) (q : ℝ)) := fun k ↦ by
    have hsub : openHypercube (pythagoreanSmallCenter n (p : ℝ) (q : ℝ)) (p : ℝ) ⊆
        interior (pythagoreanDomain n (p : ℝ) (q : ℝ)) := by
      rw [← interior_closedHypercube, closedHypercube_eq_cornerHypercube, pythagoreanDomain_def]
      have hc : (fun i : Fin n ↦ pythagoreanSmallCenter n (p : ℝ) (q : ℝ) i - (p : ℝ) / 2) =
          pythagoreanSmallCorner n (q : ℝ) := by ext i; simp [pythagoreanSmallCenter_apply]
      rw [hc]; exact interior_mono Set.subset_union_right
    refine hsub (mem_openHypercube_iff.mpr fun i ↦ ?_)
    have hki : ((k i).val : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (k i).isLt
    have hk0 : (0 : ℝ) ≤ ((k i).val : ℝ) := Nat.cast_nonneg _
    rw [pythagoreanSmallCenter_apply]; dsimp only [scZ]
    split_ifs <;> push_cast <;> exact ⟨by linarith, by linarith⟩
  have hbasis_not_mem : ∀ (r : ℕ) (i : Fin n),
      (r : ℝ) • Pi.single i (1 : ℝ) ∉ matrixLattice (pythagoreanMatrix n (p : ℝ) (q : ℝ)) →
      (r : ZMod (p ^ n + q ^ n)) • Pi.single (M := fun _ ↦ ZMod (p ^ n + q ^ n)) i 1 ∉
        pythagoreanTorusLattice n p q := fun r i hnot hmem ↦ by
    let vZ : Fin n → ℤ := (r : ℤ) • Pi.single (M := fun _ ↦ ℤ) i (1 : ℤ)
    have hcast : (fun j ↦ (vZ j : ZMod (p ^ n + q ^ n))) =
        (r : ZMod (p ^ n + q ^ n)) • Pi.single (M := fun _ ↦ ZMod (p ^ n + q ^ n)) i 1 := by
      ext j; dsimp only [vZ]; by_cases hji : j = i <;> simp [hji]
    have hreal := (intCast_mem_pythagoreanTorusLattice_iff (by omega) vZ).mp (hcast.symm ▸ hmem)
    exact hnot <| by
      convert hreal using 1
      ext j; dsimp only [vZ]; by_cases hji : j = i <;> simp [hji]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Covering
    intro x
    have : NeZero (p ^ n + q ^ n) := ⟨by positivity⟩
    let y : Fin n → ℤ := fun i ↦ ((x i).val : ℤ)
    obtain ⟨w, hw_lat, hwy⟩ :=
      exists_vadd_mem_pythagoreanHalfOpenDomain hn hp_r hpq_r (fun i ↦ (y i : ℝ))
    rcases mem_matrixLattice_iff.mp hw_lat with ⟨z, rfl⟩
    let wZ : Fin n → ℤ := pythagoreanIntMatrix n p q *ᵥ z
    have hw_cast : ∀ i, (pythagoreanMatrix n (p : ℝ) (q : ℝ) *ᵥ fun j ↦ (z j : ℝ)) i =
        (wZ i : ℝ) := fun i ↦ by
      rw [← pythagoreanIntMatrix_map_cast]; simp [wZ, Matrix.mulVec, dotProduct]
    let u : Fin n → ℤ := fun i ↦ wZ i + y i
    have hu_cast : ∀ i, ((pythagoreanMatrix n (p : ℝ) (q : ℝ) *ᵥ fun j ↦ (z j : ℝ)) +ᵥ
        fun j ↦ (y j : ℝ)) i = (u i : ℝ) := fun i ↦ by simp [u, vadd_eq_add, hw_cast]
    have hv_mem : (fun i ↦ (-wZ i : ZMod (p ^ n + q ^ n))) ∈ pythagoreanTorusLattice n p q :=
      ⟨-z, by ext i; simp [wZ, Matrix.mulVec_neg]⟩
    rw [pythagoreanHalfOpenDomain_def] at hwy
    rcases hwy with hbig | hsmall
    · left; refine ⟨fun i ↦ (-wZ i : ZMod (p ^ n + q ^ n)), hv_mem, fun i ↦ ?_⟩
      have hi := mem_halfOpenCornerHypercube_iff.mp hbig i
      rw [hu_cast i, Pi.zero_apply, zero_add] at hi
      have h0 : 0 ≤ u i := by exact_mod_cast hi.1
      have hq' : u i < (q : ℤ) := by exact_mod_cast hi.2
      refine ⟨⟨(u i).toNat, by omega⟩, ?_⟩
      have hu_eq : ((u i).toNat : ZMod (p ^ n + q ^ n)) = (u i : ZMod (p ^ n + q ^ n)) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
      rw [hu_eq]; dsimp only [u, y]; push_cast; rw [ZMod.natCast_zmod_val]; ring
    · right; refine ⟨fun i ↦ (-wZ i : ZMod (p ^ n + q ^ n)), hv_mem, fun i ↦ ?_⟩
      have hi := mem_halfOpenCornerHypercube_iff.mp hsmall i
      rw [hu_cast i, pythagoreanSmallCorner_apply] at hi
      have h0 : 0 ≤ u i - scZ i := by
        dsimp only [scZ]; split_ifs at hi ⊢
        · have : (q : ℤ) ≤ u i := by exact_mod_cast hi.1
          omega
        · have : (0 : ℤ) ≤ u i := by exact_mod_cast hi.1
          omega
      have hp' : u i - scZ i < (p : ℤ) := by
        dsimp only [scZ]; split_ifs at hi ⊢
        · have : u i < (q : ℤ) + (p : ℤ) := by exact_mod_cast hi.2
          omega
        · have : u i < (p : ℤ) := by exact_mod_cast (by linarith [hi.2] : (u i : ℝ) < (p : ℝ))
          omega
      refine ⟨⟨(u i - scZ i).toNat, by omega⟩, ?_⟩
      have hu_eq : ((u i - scZ i).toNat : ZMod (p ^ n + q ^ n)) =
          ((u i - scZ i : ℤ) : ZMod (p ^ n + q ^ n)) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
      rw [Pi.add_apply, ← hscZ_mod i, hu_eq]; dsimp only [u, y]; push_cast
      rw [ZMod.natCast_zmod_val]; ring
  · -- Big/big disjointness
    intro v₁ hv₁ v₂ hv₂ hne
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    choose k₁ hk₁ using mem_torusHypercube_iff.mp hx₁
    choose k₂ hk₂ using mem_torusHypercube_iff.mp hx₂
    exact hne (torus_overlap_eq hn hp hpq hv₁ hv₂ (hbig_int k₁) (hbig_int k₂) fun i ↦ by
      simp only [Pi.zero_apply, Int.cast_zero, zero_add]; rw [← hk₁ i, ← hk₂ i]).1
  · -- Small/small disjointness
    intro v₁ hv₁ v₂ hv₂ hne
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    choose k₁ hk₁ using mem_torusHypercube_iff.mp hx₁
    choose k₂ hk₂ using mem_torusHypercube_iff.mp hx₂
    exact hne (torus_overlap_eq hn hp hpq hv₁ hv₂ (hsmall_int k₁) (hsmall_int k₂) fun i ↦ by
      have h1 := hk₁ i; have h2 := hk₂ i; rw [Pi.add_apply] at h1 h2
      rw [hscZ_mod i]; linear_combination -h1 + h2).1
  · -- Big/small disjointness
    intro v₁ hv₁ v₂ hv₂
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    choose k₁ hk₁ using mem_torusHypercube_iff.mp hx₁
    choose k₂ hk₂ using mem_torusHypercube_iff.mp hx₂
    have hres := torus_overlap_eq hn hp hpq hv₁ hv₂ (hbig_int k₁) (hsmall_int k₂) fun i ↦ by
      have h1 := hk₁ i; have h2 := hk₂ i; rw [Pi.add_apply] at h2
      simp only [Pi.zero_apply, Int.cast_zero, zero_add]; rw [hscZ_mod i]
      linear_combination -h1 + h2
    have hlast := hres.2 ⟨n - 1, by omega⟩
    have hlt := (k₁ ⟨n - 1, by omega⟩).isLt
    simp only [Pi.zero_apply, zero_add, scZ, show (n - 1) + 1 = n by omega, ↓reduceIte] at hlast
    omega
  · -- Unilaterality (big/big)
    intro v₁ hv₁ v₂ hv₂ hshare
    rcases torusShareFullFacet_iff.mp hshare with ⟨i, hEq | hEq⟩
    · exact hbasis_not_mem q i (lemma2_scaled_basis_not_mem_lattice hn hp_r hpq_r i).2
        ((show v₂ - v₁ = (q : ZMod (p ^ n + q ^ n)) • Pi.single i 1 by rw [hEq]; abel) ▸
          (pythagoreanTorusLattice n p q).sub_mem hv₂ hv₁)
    · exact hbasis_not_mem q i (lemma2_scaled_basis_not_mem_lattice hn hp_r hpq_r i).2
        ((show v₁ - v₂ = (q : ZMod (p ^ n + q ^ n)) • Pi.single i 1 by rw [hEq]; abel) ▸
          (pythagoreanTorusLattice n p q).sub_mem hv₁ hv₂)
  · -- Unilaterality (small/small)
    intro v₁ hv₁ v₂ hv₂ hshare
    rcases torusShareFullFacet_iff.mp hshare with ⟨i, hEq | hEq⟩
    · exact hbasis_not_mem p i (lemma2_scaled_basis_not_mem_lattice hn hp_r hpq_r i).1
        ((show v₂ - v₁ = (p : ZMod (p ^ n + q ^ n)) • Pi.single i 1 by
            have := congr_arg (· - (v₁ + pythagoreanTorusSmallCorner n p q)) hEq
            simpa [add_sub_add_right_eq_sub, add_sub_cancel_left] using this) ▸
          (pythagoreanTorusLattice n p q).sub_mem hv₂ hv₁)
    · exact hbasis_not_mem p i (lemma2_scaled_basis_not_mem_lattice hn hp_r hpq_r i).1
        ((show v₁ - v₂ = (p : ZMod (p ^ n + q ^ n)) • Pi.single i 1 by
            have := congr_arg (· - (v₂ + pythagoreanTorusSmallCorner n p q)) hEq
            simpa [add_sub_add_right_eq_sub, add_sub_cancel_left] using this) ▸
          (pythagoreanTorusLattice n p q).sub_mem hv₁ hv₂)

/-- For `n ≥ 2` and `0 < p < q` in `ℕ`, `pythagoreanTorusLattice n p q` has cardinality
`(p ^ n + q ^ n) ^ (n - 1)`. -/
theorem card_pythagoreanTorusLattice {n p q : ℕ} (hn : 2 ≤ n) (hp : 0 < p) (hpq : p < q) :
    Nat.card (pythagoreanTorusLattice n p q) = (p ^ n + q ^ n) ^ (n - 1) := by
  have hq : 0 < q := hp.trans hpq
  have hNpos : 0 < p ^ n + q ^ n := add_pos (pow_pos hp n) (pow_pos hq n)
  have : NeZero (p ^ n + q ^ n) := ⟨hNpos.ne'⟩
  have hq_le : q ≤ p ^ n + q ^ n :=
    le_trans (Nat.le_self_pow (by omega) q) (Nat.le_add_left _ _)
  have hp_le : p ≤ p ^ n + q ^ n := hpq.le.trans hq_le
  obtain ⟨hcov, hdisj_bb, hdisj_ss, hdisj_bs, _, _⟩ := theorem4_torus_tiling hn hp hpq
  let L := pythagoreanTorusLattice n p q
  let Φ : (L × (Fin n → Fin q)) ⊕ (L × (Fin n → Fin p)) → (Fin n → ZMod (p ^ n + q ^ n)) :=
    Sum.elim
      (fun vk i ↦ vk.1.1 i + ((vk.2 i).val : ZMod (p ^ n + q ^ n)))
      (fun vk i ↦ (vk.1.1 + pythagoreanTorusSmallCorner n p q) i +
        ((vk.2 i).val : ZMod (p ^ n + q ^ n)))
  have hfin_inj : ∀ {r : ℕ} (_ : r ≤ p ^ n + q ^ n) {c : Fin n → ZMod (p ^ n + q ^ n)}
      {k₁ k₂ : Fin n → Fin r},
      (fun i ↦ c i + ((k₁ i).val : ZMod (p ^ n + q ^ n))) =
        (fun i ↦ c i + ((k₂ i).val : ZMod (p ^ n + q ^ n))) → k₁ = k₂ := by
    intro r hr c k₁ k₂ h; ext i
    have h1 := congr_arg ZMod.val (add_left_cancel (congr_fun h i))
    rwa [ZMod.val_natCast_of_lt ((k₁ i).isLt.trans_le hr),
      ZMod.val_natCast_of_lt ((k₂ i).isLt.trans_le hr)] at h1
  have hΦ_bij : Function.Bijective Φ := by
    refine ⟨?_, ?_⟩
    · rintro (⟨v₁, k₁⟩ | ⟨v₁, k₁⟩) (⟨v₂, k₂⟩ | ⟨v₂, k₂⟩) h
      · have hv : v₁ = v₂ := by
          by_contra hne
          exact Set.disjoint_left.mp
            (hdisj_bb v₁.1 v₁.2 v₂.1 v₂.2 (fun h1 ↦ hne (Subtype.ext h1)))
            (fun i ↦ ⟨k₁ i, rfl⟩) (fun i ↦ ⟨k₂ i, congr_fun h i⟩)
        subst hv; exact congr_arg (fun k ↦ Sum.inl (v₁, k)) (hfin_inj hq_le h)
      · exact (Set.disjoint_left.mp (hdisj_bs v₁.1 v₁.2 v₂.1 v₂.2)
          (fun i ↦ ⟨k₁ i, rfl⟩) (fun i ↦ ⟨k₂ i, congr_fun h i⟩)).elim
      · exact (Set.disjoint_left.mp (hdisj_bs v₂.1 v₂.2 v₁.1 v₁.2)
          (fun i ↦ ⟨k₂ i, congr_fun h i⟩) (fun i ↦ ⟨k₁ i, rfl⟩)).elim
      · have hv : v₁ = v₂ := by
          by_contra hne
          exact Set.disjoint_left.mp
            (hdisj_ss v₁.1 v₁.2 v₂.1 v₂.2 (fun h1 ↦ hne (Subtype.ext h1)))
            (fun i ↦ ⟨k₁ i, rfl⟩) (fun i ↦ ⟨k₂ i, congr_fun h i⟩)
        subst hv; exact congr_arg (fun k ↦ Sum.inr (v₁, k)) (hfin_inj hp_le h)
    · intro x
      rcases hcov x with ⟨v, hv, hxv⟩ | ⟨v, hv, hxv⟩
      · choose k hk using mem_torusHypercube_iff.mp hxv
        exact ⟨Sum.inl (⟨v, hv⟩, k), funext fun i ↦ (hk i).symm⟩
      · choose k hk using mem_torusHypercube_iff.mp hxv
        exact ⟨Sum.inr (⟨v, hv⟩, k), funext fun i ↦ (hk i).symm⟩
  have hcard := Nat.card_congr (Equiv.ofBijective Φ hΦ_bij)
  have hfq : Nat.card (Fin n → Fin q) = q ^ n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hfp : Nat.card (Fin n → Fin p) = p ^ n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hLHS : Nat.card ((L × (Fin n → Fin q)) ⊕ (L × (Fin n → Fin p))) =
      Nat.card L * (p ^ n + q ^ n) := by
    rw [Nat.card_sum, Nat.card_prod, Nat.card_prod, hfq, hfp]; ring
  have hRHS : Nat.card (Fin n → ZMod (p ^ n + q ^ n)) =
      (p ^ n + q ^ n) ^ (n - 1) * (p ^ n + q ^ n) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      ← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [hLHS, hRHS] at hcard
  exact Nat.eq_of_mul_eq_mul_right hNpos hcard

/-- For every `n ≥ 2`, `pythagoreanTorusLattice n 1 2` has cardinality `(2 ^ n + 1) ^ (n - 1)`
and yields a unilateral packing of pairwise disjoint discrete hypercubes of side length `2` in
`Fin n → ZMod (1 ^ n + 2 ^ n)`. -/
theorem remark_packing_p1_q2 {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (pythagoreanTorusLattice n 1 2) = (2 ^ n + 1) ^ (n - 1) ∧
    (∀ v₁ ∈ pythagoreanTorusLattice n 1 2, ∀ v₂ ∈ pythagoreanTorusLattice n 1 2, v₁ ≠ v₂ →
      Disjoint (torusHypercube (1 ^ n + 2 ^ n) v₁ 2) (torusHypercube (1 ^ n + 2 ^ n) v₂ 2)) ∧
    (∀ v₁ ∈ pythagoreanTorusLattice n 1 2, ∀ v₂ ∈ pythagoreanTorusLattice n 1 2,
      ¬ torusShareFullFacet (1 ^ n + 2 ^ n) v₁ v₂ 2) := by
  have hcard := card_pythagoreanTorusLattice hn (p := 1) (q := 2) (by decide) (by decide)
  obtain ⟨_, hdisj, _, _, hunil, _⟩ := theorem4_torus_tiling hn (p := 1) (q := 2)
    (by decide) (by decide)
  exact ⟨hcard.trans (by rw [one_pow, add_comm]), hdisj, hunil⟩

end Papers.arxiv_2204_11529
