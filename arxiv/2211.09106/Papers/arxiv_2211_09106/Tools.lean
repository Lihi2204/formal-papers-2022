module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinrui Jia, Ola Svensson, Weiqiang Yuan,
   "The Exact Bipartite Matching Polytope Has Exponential Extension Complexity",
   arXiv:2211.09106, https://arxiv.org/abs/2211.09106. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.NonnegRank
public import CslibFrontier.Probability.Entropy
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
import Cslib.Probability.PMF
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Tools: Hyperplane Separation, Balas's Union Bound, and Biased Coordinates

This module proves three general, paper-independent theorems unconditionally under standard Lean
axioms, corresponding to the external tools cited in `arXiv:2211.09106`:

1. **Hyperplane separation lower bound on nonnegative rank** (`lem:hyperplane`, Rothvoss 2017):
   for any nonnegative matrix `S` and real weight matrix `W`,
   `⟨W, S⟩ ≤ rank₊(S) * ‖S‖_∞ * max_{u,v ∈ {0,1}} ⟨W, u vᵀ⟩`.
2. **Balas's disjunctive programming bound** (`parts/introduction.tex:42-44`, Balas 1998):
   for finitely many bounded nontrivial sets `P i ⊆ ℝ^ι`,
   `xc(conv(⋃ i, P i)) ≤ ∑ i, xc(P i)` (and `≤ ∑ i, max (xc (P i)) 1` for arbitrary bounded
   nonempty sets).
3. **Biased-coordinates entropy lemma** (`lem:biased`, Razborov 1992 / Rothvoss 2017):
   if `Y ⊆ ∏ i, X i` has density at least `2^(-δ m)` with `|X i| ≤ q`, then at most `β m`
   coordinates are `α`-biased.

## Main definitions

* `Papers.arxiv_2211_09106.frobInner`: Frobenius inner product `⟨W, S⟩ = ∑ i, ∑ j, W i j * S i j`.
* `Papers.arxiv_2211_09106.rectInner`: Frobenius inner product of `W` with a Boolean rectangle.
* `Papers.arxiv_2211_09106.matrixLInfNorm`: `‖S‖_∞ = max_{i,j} |S i j|` (and `0` if empty).
* `Papers.arxiv_2211_09106.maxRectInner`: `max { ⟨W, u vᵀ⟩ : u ∈ {0,1}^l, v ∈ {0,1}^m }`.
* `Papers.arxiv_2211_09106.IsUnbiasedCoord`: the `α`-unbiasedness condition on coordinate `i`
  of a subset `Y ⊆ ∏ i, X i`.

## Main results

* `Papers.arxiv_2211_09106.lemma_hyperplane_mul`: denominator-free hyperplane separation bound.
* `Papers.arxiv_2211_09106.lemma_hyperplane`: Lemma `lem:hyperplane` in quotient form.
* `Papers.arxiv_2211_09106.balas_union_bound`: Fact (`Balas1998`) for nontrivial bounded
  polytopes.
* `Papers.arxiv_2211_09106.balas_union_bound_general`: Balas's bound allowing singleton
  polytopes.
* `Papers.arxiv_2211_09106.lemma_biased`: Lemma `lem:biased` (Razborov–Rothvoss entropy bound).
-/

public section

namespace Papers.arxiv_2211_09106

open Finset Matrix Cslib.Probability.PMF

/-! ### Part 1: Hyperplane Separation Lower Bound (`lem:hyperplane`) -/

section HyperplaneSeparation

variable {l m : Type*} [Fintype l] [Fintype m]

/-- Frobenius inner product `⟨W, S⟩ = ∑ i, ∑ j, W i j * S i j` (`parts/preliminaries.tex:31`). -/
def frobInner (W S : Matrix l m ℝ) : ℝ :=
  ∑ i : l, ∑ j : m, W i j * S i j

/-- Frobenius inner product of `W` with the `0/1` rank-one rectangle `u vᵀ` encoded by
`u : l → Bool` and `v : m → Bool`. -/
def rectInner (W : Matrix l m ℝ) (u : l → Bool) (v : m → Bool) : ℝ :=
  ∑ i : l, ∑ j : m, if u i = true ∧ v j = true then W i j else 0

/-- Entrywise infinity norm `‖S‖_∞ = max(0, max_{i,j} |S i j|)` of a finite real matrix. -/
noncomputable def matrixLInfNorm (S : Matrix l m ℝ) : ℝ :=
  (insert (0 : ℝ) (Finset.univ.image fun p : l × m ↦ |S p.1 p.2|)).max'
    (Finset.insert_nonempty _ _)

/-- `matrixLInfNorm S` is nonnegative. -/
theorem matrixLInfNorm_nonneg (S : Matrix l m ℝ) : 0 ≤ matrixLInfNorm S :=
  Finset.le_max' _ 0 (Finset.mem_insert_self _ _)

/-- Every entry satisfies `|S i j| ≤ matrixLInfNorm S`. -/
theorem abs_entry_le_matrixLInfNorm (S : Matrix l m ℝ) (i : l) (j : m) :
    |S i j| ≤ matrixLInfNorm S := by
  refine Finset.le_max' _ |S i j| (Finset.mem_insert_of_mem ?_)
  exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩

/-- Upper bound criterion for `matrixLInfNorm S`. -/
theorem matrixLInfNorm_le {S : Matrix l m ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hS : ∀ i j, |S i j| ≤ M) : matrixLInfNorm S ≤ M := by
  refine Finset.max'_le _ _ _ fun x hx ↦ ?_
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact hM
  · rcases Finset.mem_image.mp hx with ⟨⟨i, j⟩, _, rfl⟩
    exact hS i j

/-- Maximum of `⟨W, u vᵀ⟩` over all Boolean rectangles `(u, v) ∈ {0,1}^l × {0,1}^m`. -/
noncomputable def maxRectInner (W : Matrix l m ℝ) : ℝ :=
  sSup (Set.range fun p : (l → Bool) × (m → Bool) ↦ rectInner W p.1 p.2)

/-- Every Boolean rectangle satisfies `rectInner W u v ≤ maxRectInner W`. -/
theorem rectInner_le_maxRectInner (W : Matrix l m ℝ) (u : l → Bool) (v : m → Bool) :
    rectInner W u v ≤ maxRectInner W :=
  le_csSup (Set.finite_range _).bddAbove ⟨(u, v), rfl⟩

/-- `maxRectInner W` is always nonnegative (taking the empty rectangle `u = 0, v = 0`). -/
theorem maxRectInner_nonneg (W : Matrix l m ℝ) : 0 ≤ maxRectInner W := by
  have h0 : rectInner W (fun _ ↦ false) (fun _ ↦ false) = 0 := by
    simp [rectInner]
  rw [← h0]
  exact rectInner_le_maxRectInner W _ _

/-- If `W` has a positive entry `W i₀ j₀ > 0`, then `maxRectInner W > 0`. -/
theorem maxRectInner_pos_of_exists_pos {W : Matrix l m ℝ} (hpos : ∃ i j, 0 < W i j) :
    0 < maxRectInner W := by
  classical
  rcases hpos with ⟨i₀, j₀, hij⟩
  let u : l → Bool := fun i ↦ decide (i = i₀)
  let v : m → Bool := fun j ↦ decide (j = j₀)
  have hval : rectInner W u v = W i₀ j₀ := by
    simp only [rectInner, u, v, decide_eq_true_eq]
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  exact hij.trans_le (hval ▸ rectInner_le_maxRectInner W u v)

/-- Upper bound criterion for `maxRectInner W`. -/
theorem maxRectInner_le {W : Matrix l m ℝ} {B : ℝ}
    (hB : ∀ u v, rectInner W u v ≤ B) : maxRectInner W ≤ B :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨⟨u, v⟩, rfl⟩; exact hB u v)

/-- Bilinear maximization on `[0, 1]^l × [0, 1]^m`: any `a ∈ [0, 1]^l` and `b ∈ [0, 1]^m` satisfy
`∑ i, ∑ j, W i j * (a i * b j) ≤ maxRectInner W`. -/
private theorem bilinear_unitCube_le_maxRectInner (W : Matrix l m ℝ)
    {a : l → ℝ} {b : m → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1)
    (hb0 : ∀ j, 0 ≤ b j) (hb1 : ∀ j, b j ≤ 1) :
    ∑ i : l, ∑ j : m, W i j * (a i * b j) ≤ maxRectInner W := by
  classical
  let u : l → Bool := fun i ↦ decide (0 ≤ ∑ j : m, W i j * b j)
  let v : m → Bool := fun j ↦ decide (0 ≤ ∑ i : l, if u i = true then W i j else 0)
  have hstep1 : ∑ i : l, a i * (∑ j : m, W i j * b j) ≤
      ∑ i : l, (if u i = true then (1 : ℝ) else 0) * (∑ j : m, W i j * b j) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases h : 0 ≤ ∑ j : m, W i j * b j
    · simp only [u, decide_eq_true h, ↓reduceIte, one_mul]
      exact mul_le_of_le_one_left h (ha1 i)
    · simp only [u, decide_eq_false h, Bool.false_eq_true, ↓reduceIte, zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (ha0 i) (le_of_not_ge h)
  have hstep2 : ∑ j : m, b j * (∑ i : l, if u i = true then W i j else 0) ≤
      ∑ j : m, (if v j = true then (1 : ℝ) else 0) *
        (∑ i : l, if u i = true then W i j else 0) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases h : 0 ≤ ∑ i : l, if u i = true then W i j else 0
    · simp only [v, decide_eq_true h, ↓reduceIte, one_mul]
      exact mul_le_of_le_one_left h (hb1 j)
    · simp only [v, decide_eq_false h, Bool.false_eq_true, ↓reduceIte, zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (hb0 j) (le_of_not_ge h)
  have heq1 : ∑ i : l, ∑ j : m, W i j * (a i * b j) =
      ∑ i : l, a i * (∑ j : m, W i j * b j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have heq2 : ∑ i : l, (if u i = true then (1 : ℝ) else 0) * (∑ j : m, W i j * b j) =
      ∑ j : m, b j * (∑ i : l, if u i = true then W i j else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    cases u i <;> simp [mul_comm]
  have heq3 : ∑ j : m, (if v j = true then (1 : ℝ) else 0) *
      (∑ i : l, if u i = true then W i j else 0) = rectInner W u v := by
    simp_rw [Finset.mul_sum, rectInner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    cases u i <;> cases v j <;> simp
  calc ∑ i : l, ∑ j : m, W i j * (a i * b j)
      = ∑ i : l, a i * (∑ j : m, W i j * b j) := heq1
    _ ≤ ∑ i : l, (if u i = true then (1 : ℝ) else 0) * (∑ j : m, W i j * b j) := hstep1
    _ = ∑ j : m, b j * (∑ i : l, if u i = true then W i j else 0) := heq2
    _ ≤ ∑ j : m, (if v j = true then (1 : ℝ) else 0) *
          (∑ i : l, if u i = true then W i j else 0) := hstep2
    _ = rectInner W u v := heq3
    _ ≤ maxRectInner W := rectInner_le_maxRectInner W u v

/-- Single rank-one term bound: for nonnegative `a : l → ℝ`, `b : m → ℝ` bounded entrywise by
`a i * b j ≤ M`, we have `∑ i, ∑ j, W i j * (a i * b j) ≤ M * maxRectInner W`. -/
private theorem rankOne_frobInner_le (W : Matrix l m ℝ) {a : l → ℝ} {b : m → ℝ} {M : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hM : 0 ≤ M) (hab : ∀ i j, a i * b j ≤ M) :
    ∑ i : l, ∑ j : m, W i j * (a i * b j) ≤ M * maxRectInner W := by
  let α : ℝ := (insert (0 : ℝ) (Finset.univ.image a)).max' (Finset.insert_nonempty _ _)
  let β : ℝ := (insert (0 : ℝ) (Finset.univ.image b)).max' (Finset.insert_nonempty _ _)
  have hα0 : 0 ≤ α := Finset.le_max' _ 0 (Finset.mem_insert_self _ _)
  have hβ0 : 0 ≤ β := Finset.le_max' _ 0 (Finset.mem_insert_self _ _)
  have hα_le : ∀ i, a i ≤ α := fun i ↦
    Finset.le_max' _ (a i)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem a (Finset.mem_univ i)))
  have hβ_le : ∀ j, b j ≤ β := fun j ↦
    Finset.le_max' _ (b j)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem b (Finset.mem_univ j)))
  by_cases hαβ : α = 0 ∨ β = 0
  · have hzero : ∀ i j, a i * b j = 0 := by
      intro i j
      rcases hαβ with hα | hβ
      · have : a i = 0 := le_antisymm (hα ▸ hα_le i) (ha i)
        simp [this]
      · have : b j = 0 := le_antisymm (hβ ▸ hβ_le j) (hb j)
        simp [this]
    simp only [hzero, mul_zero, Finset.sum_const_zero]
    exact mul_nonneg hM (maxRectInner_nonneg W)
  · push Not at hαβ
    have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαβ.1)
    have hβ_pos : 0 < β := lt_of_le_of_ne hβ0 (Ne.symm hαβ.2)
    have hα_mem : α ∈ Finset.univ.image a := by
      have hm := Finset.max'_mem (insert (0 : ℝ) (Finset.univ.image a))
        (Finset.insert_nonempty _ _)
      rcases Finset.mem_insert.mp hm with h0 | hmem
      · exact absurd h0 hαβ.1
      · exact hmem
    have hβ_mem : β ∈ Finset.univ.image b := by
      have hm := Finset.max'_mem (insert (0 : ℝ) (Finset.univ.image b))
        (Finset.insert_nonempty _ _)
      rcases Finset.mem_insert.mp hm with h0 | hmem
      · exact absurd h0 hαβ.2
      · exact hmem
    rcases Finset.mem_image.mp hα_mem with ⟨i₀, _, hi₀⟩
    rcases Finset.mem_image.mp hβ_mem with ⟨j₀, _, hj₀⟩
    have hαβ_le : α * β ≤ M := by
      rw [← hi₀, ← hj₀]
      exact hab i₀ j₀
    have hscale : ∑ i : l, ∑ j : m, W i j * (a i * b j) =
        (α * β) * ∑ i : l, ∑ j : m, W i j * ((a i / α) * (b j / β)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [hα_pos.ne', hβ_pos.ne']
    rw [hscale]
    have hcube := bilinear_unitCube_le_maxRectInner W
      (a := fun i ↦ a i / α) (b := fun j ↦ b j / β)
      (fun i ↦ div_nonneg (ha i) hα0)
      (fun i ↦ (div_le_one hα_pos).mpr (hα_le i))
      (fun j ↦ div_nonneg (hb j) hβ0)
      (fun j ↦ (div_le_one hβ_pos).mpr (hβ_le j))
    calc (α * β) * ∑ i : l, ∑ j : m, W i j * ((a i / α) * (b j / β))
        ≤ (α * β) * maxRectInner W :=
          mul_le_mul_of_nonneg_left hcube (mul_nonneg hα0 hβ0)
      _ ≤ M * maxRectInner W :=
          mul_le_mul_of_nonneg_right hαβ_le (maxRectInner_nonneg W)

/-- **Hyperplane separation lower bound on nonnegative rank (multiplicative form)**
(`lem:hyperplane`, `parts/preliminaries.tex:26-32`, Rothvoss 2017):
if `S` has a nonnegative factorization of inner dimension `r`, then
`⟨W, S⟩ ≤ r * ‖S‖_∞ * max_{u,v ∈ {0,1}} ⟨W, u vᵀ⟩`. -/
theorem lemma_hyperplane_mul (S W : Matrix l m ℝ) {r : ℕ}
    (hfac : S.HasNonnegFactorization (Fin r)) :
    frobInner W S ≤ (r : ℝ) * matrixLInfNorm S * maxRectInner W := by
  rcases hfac with ⟨T, U, hT, hU, hTU⟩
  have hS : ∀ i j, S i j = ∑ k : Fin r, T i k * U k j := fun i j ↦ by
    rw [← hTU, Matrix.mul_apply]
  have hdecomp : frobInner W S =
      ∑ k : Fin r, ∑ i : l, ∑ j : m, W i j * (T i k * U k j) := by
    simp only [frobInner, hS, Finset.mul_sum]
    calc ∑ i : l, ∑ j : m, ∑ k : Fin r, W i j * (T i k * U k j)
        = ∑ i : l, ∑ k : Fin r, ∑ j : m, W i j * (T i k * U k j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ k : Fin r, ∑ i : l, ∑ j : m, W i j * (T i k * U k j) := Finset.sum_comm
  rw [hdecomp]
  have hterm : ∀ k : Fin r,
      ∑ i : l, ∑ j : m, W i j * (T i k * U k j) ≤ matrixLInfNorm S * maxRectInner W := by
    intro k
    refine rankOne_frobInner_le W (fun i ↦ hT i k) (fun j ↦ hU k j) (matrixLInfNorm_nonneg S)
      fun i j ↦ ?_
    have hle : T i k * U k j ≤ S i j := by
      rw [hS i j]
      exact Finset.single_le_sum (fun k' _ ↦ mul_nonneg (hT i k') (hU k' j)) (Finset.mem_univ k)
    exact hle.trans ((le_abs_self _).trans (abs_entry_le_matrixLInfNorm S i j))
  calc ∑ k : Fin r, ∑ i : l, ∑ j : m, W i j * (T i k * U k j)
      ≤ ∑ _k : Fin r, matrixLInfNorm S * maxRectInner W :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (r : ℝ) * matrixLInfNorm S * maxRectInner W := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- **Lemma (`lem:hyperplane`, `parts/preliminaries.tex:26-32`, Rothvoss 2017)**:
for any entrywise nonnegative real matrix `S` with `‖S‖_∞ > 0` and any real weight matrix `W`
with at least one positive entry, every nonnegative factorization of `S` of inner dimension `r`
satisfies `⟨W, S⟩ / (‖S‖_∞ * max_{u,v} ⟨W, u vᵀ⟩) ≤ r`. -/
theorem lemma_hyperplane (S W : Matrix l m ℝ) (hS_pos : 0 < matrixLInfNorm S)
    (hW_pos : ∃ i j, 0 < W i j) {r : ℕ} (hfac : S.HasNonnegFactorization (Fin r)) :
    frobInner W S / (matrixLInfNorm S * maxRectInner W) ≤ (r : ℝ) := by
  have hrect_pos : 0 < maxRectInner W := maxRectInner_pos_of_exists_pos hW_pos
  have hden_pos : 0 < matrixLInfNorm S * maxRectInner W := mul_pos hS_pos hrect_pos
  rw [div_le_iff₀ hden_pos]
  calc frobInner W S
      ≤ (r : ℝ) * matrixLInfNorm S * maxRectInner W := lemma_hyperplane_mul S W hfac
    _ = (r : ℝ) * (matrixLInfNorm S * maxRectInner W) := by ring

/-- `ℕ∞`-valued version of `lemma_hyperplane`: for any real lower bound `L ≤ ⟨W, S⟩ / ...`,
if `(N : ℝ) ≤ frobInner W S / (matrixLInfNorm S * maxRectInner W)` then `(N : ℕ∞) ≤ S.nonnegRank`.
-/
theorem natCast_le_nonnegRank_of_hyperplane (S W : Matrix l m ℝ) (hS_pos : 0 < matrixLInfNorm S)
    (hW_pos : ∃ i j, 0 < W i j) {N : ℕ}
    (hN : (N : ℝ) ≤ frobInner W S / (matrixLInfNorm S * maxRectInner W)) :
    (N : ℕ∞) ≤ S.nonnegRank := by
  refine Matrix.le_nonnegRank_iff.mpr fun r hr ↦ ?_
  have hle : (N : ℝ) ≤ (r : ℝ) := hN.trans (lemma_hyperplane S W hS_pos hW_pos hr)
  exact_mod_cast hle

end HyperplaneSeparation

/-! ### Part 2: Balas's Disjunctive Programming Bound (`Balas1998`) -/

section BalasUnion

variable {ι α : Type*} [Fintype ι] [Fintype α]

/-- An extended formulation of a bounded set has trivial recession projection: if `P` is nonempty
and coordinatewise bounded, then any homogeneous solution `E *ᵥ x + F *ᵥ y ≤ 0`,
`E' *ᵥ x + F' *ᵥ y = 0` has `x = 0`. -/
private theorem recession_eq_zero_of_bounded {σ κ τ : Type*} [Fintype κ]
    {P : Set (ι → ℝ)} {E : Matrix σ ι ℝ} {F : Matrix σ κ ℝ} {g : σ → ℝ}
    {E' : Matrix τ ι ℝ} {F' : Matrix τ κ ℝ} {g' : τ → ℝ}
    (hEF : IsExtendedFormulation P E F g E' F' g')
    (hne : P.Nonempty) (hbdd : ∃ B : ℝ, ∀ x ∈ P, ∀ j : ι, |x j| ≤ B)
    {x : ι → ℝ} {y : κ → ℝ} (h1 : E *ᵥ x + F *ᵥ y ≤ 0) (h2 : E' *ᵥ x + F' *ᵥ y = 0) :
    x = 0 := by
  rcases hne with ⟨x₀, hx₀⟩
  rcases (hEF x₀).mp hx₀ with ⟨y₀, hy₀1, hy₀2⟩
  rcases hbdd with ⟨B, hB⟩
  ext j
  by_contra hne0
  have habs : 0 < |x j| := abs_pos.mpr hne0
  let B' : ℝ := max B 0
  have hB' : ∀ z ∈ P, |z j| ≤ B' := fun z hz ↦ (hB z hz j).trans (le_max_left _ _)
  let t : ℝ := (B' + 1 + |x₀ j|) / |x j|
  have ht0 : 0 ≤ t := by
    have : 0 ≤ B' := le_max_right _ _
    positivity
  have hmem : x₀ + t • x ∈ P := by
    refine (hEF (x₀ + t • x)).mpr ⟨y₀ + t • y, ?_, ?_⟩
    · intro i
      have hi1 := hy₀1 i
      have hi2 := h1 i
      simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hi1 hi2 ⊢
      nlinarith
    · ext i
      have hi1 := congrFun hy₀2 i
      have hi2 := congrFun h2 i
      simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hi1 hi2 ⊢
      nlinarith
  have hbound := hB' (x₀ + t • x) hmem
  have hlow : B' + 1 ≤ |(x₀ + t • x) j| := by
    have htri : |t * x j| - |x₀ j| ≤ |x₀ j + t * x j| := by
      have := abs_sub_abs_le_abs_sub (t * x j) (-x₀ j)
      simpa [sub_neg_eq_add, add_comm, abs_neg] using this
    have htx : |t * x j| = B' + 1 + |x₀ j| := by
      rw [abs_mul, abs_of_nonneg ht0]
      dsimp only [t]
      field_simp [habs.ne']
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  linarith

/-- For a nontrivial bounded set `P` with an extended formulation `(E, F, g, E', F', g')`,
any homogenized feasible triple `(x, y, lam)` with `E *ᵥ x + F *ᵥ y ≤ lam • g` and
`E' *ᵥ x + F' *ᵥ y = lam • g'` automatically satisfies `0 ≤ lam`. -/
private theorem lam_nonneg_of_homog_of_nontrivial {σ κ τ : Type*}
    [Finite σ] [Fintype κ] [Finite τ]
    {P : Set (ι → ℝ)} {E : Matrix σ ι ℝ} {F : Matrix σ κ ℝ} {g : σ → ℝ}
    {E' : Matrix τ ι ℝ} {F' : Matrix τ κ ℝ} {g' : τ → ℝ}
    (hEF : IsExtendedFormulation P E F g E' F' g')
    (hnt : P.Nontrivial) (hbdd : ∃ B : ℝ, ∀ x ∈ P, ∀ j : ι, |x j| ≤ B)
    {x : ι → ℝ} {y : κ → ℝ} {lam : ℝ}
    (h1 : E *ᵥ x + F *ᵥ y ≤ lam • g) (h2 : E' *ᵥ x + F' *ᵥ y = lam • g') :
    0 ≤ lam := by
  classical
  have := Fintype.ofFinite σ
  rcases hnt with ⟨x₁, hx₁, x₂, hx₂, hne⟩
  rcases Function.ne_iff.mp hne with ⟨j₀, hj₀⟩
  rcases hbdd with ⟨B, hB⟩
  obtain ⟨u, xA, xB, hxA, hxB, hlt⟩ :
      ∃ (u : ι → ℝ) (xA xB : ι → ℝ), xA ∈ P ∧ xB ∈ P ∧ u ⬝ᵥ xA < u ⬝ᵥ xB := by
    rcases lt_or_gt_of_ne hj₀ with hlt | hgt
    · exact ⟨Pi.single j₀ 1, x₁, x₂, hx₁, hx₂, by simpa [single_dotProduct] using hlt⟩
    · exact ⟨Pi.single j₀ 1, x₂, x₁, hx₂, hx₁, by simpa [single_dotProduct] using hgt⟩
  have hB0 : 0 ≤ B := (abs_nonneg (x₁ j₀)).trans (hB x₁ hx₁ j₀)
  obtain ⟨w, hw0, hw1⟩ := hEF.exists_nonneg_dotProduct_eq_one u
    (β := ∑ j : ι, |u j| * B) (β' := -(∑ j : ι, |u j| * B))
    (fun z hz ↦ by
      change ∑ j : ι, u j * z j ≤ ∑ j : ι, |u j| * B
      refine Finset.sum_le_sum fun j _ ↦ ?_
      calc u j * z j ≤ |u j * z j| := le_abs_self _
        _ = |u j| * |z j| := abs_mul _ _
        _ ≤ |u j| * B := mul_le_mul_of_nonneg_left (hB z hz j) (abs_nonneg _))
    (fun z hz ↦ by
      change -(∑ j : ι, |u j| * B) ≤ ∑ j : ι, u j * z j
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 : |u j * z j| ≤ |u j| * B := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hB z hz j) (abs_nonneg _)
      linarith [(neg_abs_le (u j * z j))])
    hxA hxB hlt
  by_contra hneg
  push Not at hneg
  have hlam_ne : lam ≠ 0 := hneg.ne
  have hscaled_eq : E' *ᵥ (lam⁻¹ • x) + F' *ᵥ (lam⁻¹ • y) = g' := by
    rw [mulVec_smul, mulVec_smul, ← smul_add, h2, inv_smul_smul₀ hlam_ne]
  have hw_eq := hw1 (lam⁻¹ • x) (lam⁻¹ • y) hscaled_eq
  have hdot : w ⬝ᵥ (lam • g - (E *ᵥ x + F *ᵥ y)) = lam := by
    have hvec : lam • g - (E *ᵥ x + F *ᵥ y) =
        lam • (g - (E *ᵥ (lam⁻¹ • x) + F *ᵥ (lam⁻¹ • y))) := by
      rw [smul_sub, mulVec_smul, mulVec_smul, ← smul_add, smul_inv_smul₀ hlam_ne]
    rw [hvec, dotProduct_smul, hw_eq, smul_eq_mul, mul_one]
  have hnonneg : 0 ≤ w ⬝ᵥ (lam • g - (E *ᵥ x + F *ᵥ y)) :=
    dotProduct_nonneg_of_nonneg hw0 (sub_nonneg.mpr h1)
  linarith

/-- Explicit disjunctive extended formulation for `convexHull ℝ (⋃ a, P a)` using `∑ a, r a`
inequalities when every `P a` is nontrivial and bounded. -/
private theorem hasExtendedFormulation_convexHull_iUnion_of_nontrivial
    (P : α → Set (ι → ℝ)) (r : α → ℕ)
    (hnt : ∀ a, (P a).Nontrivial)
    (hbdd : ∀ a, ∃ B : ℝ, ∀ x ∈ P a, ∀ j : ι, |x j| ≤ B)
    (hEF : ∀ a, HasExtendedFormulation (P a) (r a)) :
    HasExtendedFormulation (convexHull ℝ (⋃ a : α, P a)) (∑ a : α, r a) := by
  classical
  choose d e E F g E' F' g' hsys using hEF
  let σ := Σ a : α, Fin (r a)
  let κIdx := (α × ι) ⊕ (Σ a : α, Fin (d a)) ⊕ α
  let τIdx := ι ⊕ Unit ⊕ (Σ a : α, Fin (e a))
  let E_all : Matrix σ ι ℝ := 0
  let F_all : Matrix σ κIdx ℝ := Matrix.of fun ⟨a, i⟩ k ↦
    match k with
    | .inl (a', j) => if a' = a then E a i j else 0
    | .inr (.inl ⟨a', l⟩) => if h : a' = a then F a i (h ▸ l) else 0
    | .inr (.inr a') => if a' = a then -g a i else 0
  let g_all : σ → ℝ := 0
  let E'_all : Matrix τIdx ι ℝ := Matrix.of fun t j ↦
    match t with
    | .inl j' => if j' = j then -1 else 0
    | .inr (.inl ()) => 0
    | .inr (.inr _) => 0
  let F'_all : Matrix τIdx κIdx ℝ := Matrix.of fun t k ↦
    match t, k with
    | .inl j', .inl (_, j) => if j' = j then 1 else 0
    | .inr (.inl ()), .inr (.inr _) => 1
    | .inr (.inr ⟨a, i⟩), .inl (a', j) => if a' = a then E' a i j else 0
    | .inr (.inr ⟨a, i⟩), .inr (.inl ⟨a', l⟩) => if h : a' = a then F' a i (h ▸ l) else 0
    | .inr (.inr ⟨a, i⟩), .inr (.inr a') => if a' = a then -g' a i else 0
    | _, _ => 0
  let g'_all : τIdx → ℝ := fun t ↦
    match t with
    | .inl _ => 0
    | .inr (.inl ()) => 1
    | .inr (.inr _) => 0
  -- Helper unpacking `w : κIdx → ℝ` into `(xs, ys, lam)`
  let unpackX (w : κIdx → ℝ) (a : α) (j : ι) : ℝ := w (.inl (a, j))
  let unpackY (w : κIdx → ℝ) (a : α) (l : Fin (d a)) : ℝ := w (.inr (.inl ⟨a, l⟩))
  let unpackL (w : κIdx → ℝ) (a : α) : ℝ := w (.inr (.inr a))
  have hineq (x : ι → ℝ) (w : κIdx → ℝ) :
      (E_all *ᵥ x + F_all *ᵥ w ≤ g_all) ↔
        ∀ a : α, E a *ᵥ unpackX w a + F a *ᵥ unpackY w a ≤ unpackL w a • g a := by
    constructor
    · intro h a i
      have hi := h ⟨a, i⟩
      simp only [E_all, g_all, zero_mulVec, zero_add, Pi.zero_apply, mulVec, dotProduct,
        F_all, Matrix.of_apply] at hi
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hi
      have h1 : (∑ p : α × ι, (if p.1 = a then E a i p.2 else 0) * w (.inl p)) =
          (E a *ᵥ unpackX w a) i := by
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a]
        · simp [mulVec, dotProduct, unpackX]
        · intro a' _ ha'; simp [ha']
        · intro ha; exact absurd (Finset.mem_univ a) ha
      have h2 : (∑ p : Σ a' : α, Fin (d a'),
          (if h : p.1 = a then F a i (h ▸ p.2) else 0) * w (.inr (.inl p))) =
          (F a *ᵥ unpackY w a) i := by
        rw [Fintype.sum_sigma]
        rw [Finset.sum_eq_single a]
        · simp [mulVec, dotProduct, unpackY]
        · intro a' _ ha'; simp [ha']
        · intro ha; exact absurd (Finset.mem_univ a) ha
      have h3 : (∑ a' : α, (if a' = a then -g a i else 0) * w (.inr (.inr a'))) =
          -(unpackL w a * g a i) := by
        rw [Finset.sum_eq_single a]
        · simp [unpackL]; ring
        · intro a' _ ha'; simp [ha']
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [h1, h2, h3] at hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · intro h ⟨a, i⟩
      have hi := h a i
      simp only [E_all, g_all, zero_mulVec, zero_add, Pi.zero_apply, mulVec, dotProduct,
        F_all, Matrix.of_apply]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      have h1 : (∑ p : α × ι, (if p.1 = a then E a i p.2 else 0) * w (.inl p)) =
          (E a *ᵥ unpackX w a) i := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
        · simp [mulVec, dotProduct, unpackX]
        · intro a' _ ha'; simp [ha']
        · intro ha; exact absurd (Finset.mem_univ a) ha
      have h2 : (∑ p : Σ a' : α, Fin (d a'),
          (if h : p.1 = a then F a i (h ▸ p.2) else 0) * w (.inr (.inl p))) =
          (F a *ᵥ unpackY w a) i := by
        rw [Fintype.sum_sigma, Finset.sum_eq_single a]
        · simp [mulVec, dotProduct, unpackY]
        · intro a' _ ha'; simp [ha']
        · intro ha; exact absurd (Finset.mem_univ a) ha
      have h3 : (∑ a' : α, (if a' = a then -g a i else 0) * w (.inr (.inr a'))) =
          -(unpackL w a * g a i) := by
        rw [Finset.sum_eq_single a]
        · simp [unpackL]; ring
        · intro a' _ ha'; simp [ha']
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [h1, h2, h3]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
      linarith
  have heq (x : ι → ℝ) (w : κIdx → ℝ) :
      (E'_all *ᵥ x + F'_all *ᵥ w = g'_all) ↔
        (∑ a : α, unpackX w a = x) ∧ (∑ a : α, unpackL w a = 1) ∧
          ∀ a : α, E' a *ᵥ unpackX w a + F' a *ᵥ unpackY w a = unpackL w a • g' a := by
    have hE'F' : ∀ t : τIdx, (E'_all *ᵥ x + F'_all *ᵥ w) t = g'_all t ↔
        match t with
        | .inl j' => ∑ a : α, unpackX w a j' = x j'
        | .inr (.inl ()) => ∑ a : α, unpackL w a = 1
        | .inr (.inr ⟨a, i⟩) =>
            (E' a *ᵥ unpackX w a + F' a *ᵥ unpackY w a) i = unpackL w a * g' a i := by
      intro t
      cases t with
      | inl j' =>
        simp only [Pi.add_apply, mulVec, dotProduct, E'_all, F'_all, g'_all, Matrix.of_apply]
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        have hEx : (∑ j : ι, (if j' = j then (-1 : ℝ) else 0) * x j) = -x j' := by
          rw [Finset.sum_eq_single j']
          · simp
          · intro j _ hj; simp [Ne.symm hj]
          · intro h; exact absurd (Finset.mem_univ j') h
        have hF1 : (∑ p : α × ι, (if j' = p.2 then (1 : ℝ) else 0) * w (.inl p)) =
            ∑ a : α, unpackX w a j' := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_eq_single j']
          · simp [unpackX]
          · intro j _ hj; simp [Ne.symm hj]
          · intro h; exact absurd (Finset.mem_univ j') h
        rw [hEx, hF1]
        simp only [zero_mul, Finset.sum_const_zero, add_zero]
        constructor <;> intro h <;> linarith
      | inr t' =>
        cases t' with
        | inl u =>
          cases u
          simp only [Pi.add_apply, mulVec, dotProduct, E'_all, F'_all, g'_all, Matrix.of_apply,
            zero_mul, Finset.sum_const_zero, zero_add]
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
          simp [unpackL]
        | inr ai =>
          rcases ai with ⟨a, i⟩
          simp only [Pi.add_apply, mulVec, dotProduct, E'_all, F'_all, g'_all, Matrix.of_apply,
            zero_mul, Finset.sum_const_zero, zero_add]
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
          have h1 : (∑ p : α × ι, (if p.1 = a then E' a i p.2 else 0) * w (.inl p)) =
              (E' a *ᵥ unpackX w a) i := by
            rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
            · simp [mulVec, dotProduct, unpackX]
            · intro a' _ ha'; simp [ha']
            · intro ha; exact absurd (Finset.mem_univ a) ha
          have h2 : (∑ p : Σ a' : α, Fin (d a'),
              (if h : p.1 = a then F' a i (h ▸ p.2) else 0) * w (.inr (.inl p))) =
              (F' a *ᵥ unpackY w a) i := by
            rw [Fintype.sum_sigma, Finset.sum_eq_single a]
            · simp [mulVec, dotProduct, unpackY]
            · intro a' _ ha'; simp [ha']
            · intro ha; exact absurd (Finset.mem_univ a) ha
          have h3 : (∑ a' : α, (if a' = a then -g' a i else 0) * w (.inr (.inr a'))) =
              -(unpackL w a * g' a i) := by
            rw [Finset.sum_eq_single a]
            · simp [unpackL]; ring
            · intro a' _ ha'; simp [ha']
            · intro ha; exact absurd (Finset.mem_univ a) ha
          dsimp only [mulVec, dotProduct] at h1 h2
          rw [h1, h2, h3]
          constructor <;> intro h <;> linarith
    constructor
    · intro h
      refine ⟨funext fun j ↦ ?_, (hE'F' (.inr (.inl ()))).mp (congrFun h _),
        fun a ↦ funext fun i ↦ ?_⟩
      · simpa only [Finset.sum_apply] using (hE'F' (.inl j)).mp (congrFun h (.inl j))
      · simpa only [Pi.smul_apply, smul_eq_mul] using
          (hE'F' (.inr (.inr ⟨a, i⟩))).mp (congrFun h (.inr (.inr ⟨a, i⟩)))
    · rintro ⟨hx, hl, hsys'⟩
      ext t
      rw [hE'F' t]
      cases t with
      | inl j' => simpa only [Finset.sum_apply] using congrFun hx j'
      | inr t' =>
        cases t' with
        | inl u => cases u; exact hl
        | inr ai =>
          rcases ai with ⟨a, i⟩
          simpa only [Pi.smul_apply, smul_eq_mul] using congrFun (hsys' a) i
  have hEF_all : IsExtendedFormulation (convexHull ℝ (⋃ a : α, P a))
      E_all F_all g_all E'_all F'_all g'_all := by
    intro x
    constructor
    · intro hx
      rw [mem_convexHull_iff_exists_fintype] at hx
      rcases hx with ⟨γ, _, wt, z, hwt0, hwt1, hz, rfl⟩
      have hidx : ∀ k : γ, ∃ a : α, z k ∈ P a := fun k ↦ Set.mem_iUnion.mp (hz k)
      choose idx hidx_mem using hidx
      choose yz hyz using fun k : γ ↦ (hsys (idx k) (z k)).mp (hidx_mem k)
      let w : κIdx → ℝ := fun
        | .inl (a, j) => ∑ k : γ, if idx k = a then wt k * z k j else 0
        | .inr (.inl ⟨a, l⟩) =>
            ∑ k : γ, if h : idx k = a then wt k * yz k (h ▸ l) else 0
        | .inr (.inr a) => ∑ k : γ, if idx k = a then wt k else 0
      refine ⟨w, (hineq _ w).mpr fun a i ↦ ?_, (heq _ w).mpr ⟨?_, ?_, fun a ↦ funext fun i ↦ ?_⟩⟩
      · have hEsum : (E a *ᵥ unpackX w a) i =
            ∑ k : γ, if idx k = a then wt k * (E a *ᵥ z k) i else 0 := by
          simp only [mulVec, dotProduct, unpackX, w, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk : idx k = a
          · simp only [hk, ↓reduceIte]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          · simp [hk]
        have hFsum : (F a *ᵥ unpackY w a) i =
            ∑ k : γ, if h : idx k = a then wt k * (F a *ᵥ (fun l ↦ yz k (h ▸ l))) i else 0 := by
          simp only [mulVec, dotProduct, unpackY, w, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk : idx k = a
          · simp only [hk, ↓reduceDIte]
            exact Finset.sum_congr rfl fun l _ ↦ by ring
          · simp [hk]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hEsum, hFsum, unpackL, w,
          Finset.sum_mul]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hk : idx k = a
        · subst hk
          simp only [↓reduceIte, ↓reduceDIte]
          have hle := (hyz k).1 i
          simp only [Pi.add_apply] at hle
          nlinarith [hwt0 k]
        · simp [hk]
      · ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, unpackX, w]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      · simp only [unpackL, w]
        rw [Finset.sum_comm]
        simpa [Finset.sum_ite_eq] using hwt1
      · have hEsum : (E' a *ᵥ unpackX w a) i =
            ∑ k : γ, if idx k = a then wt k * (E' a *ᵥ z k) i else 0 := by
          simp only [mulVec, dotProduct, unpackX, w, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk : idx k = a
          · simp only [hk, ↓reduceIte]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          · simp [hk]
        have hFsum : (F' a *ᵥ unpackY w a) i =
            ∑ k : γ, if h : idx k = a then wt k * (F' a *ᵥ (fun l ↦ yz k (h ▸ l))) i else 0 := by
          simp only [mulVec, dotProduct, unpackY, w, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk : idx k = a
          · simp only [hk, ↓reduceDIte]
            exact Finset.sum_congr rfl fun l _ ↦ by ring
          · simp [hk]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hEsum, hFsum, unpackL, w,
          Finset.sum_mul]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : idx k = a
        · subst hk
          simp only [↓reduceIte, ↓reduceDIte]
          have heqk := congrFun (hyz k).2 i
          simp only [Pi.add_apply] at heqk
          rw [← mul_add, heqk]
        · simp [hk]
    · rintro ⟨w, hw1, hw2⟩
      have h1 := (hineq x w).mp hw1
      rcases (heq x w).mp hw2 with ⟨hxsum, hlsum, h2⟩
      have hlam0 : ∀ a : α, 0 ≤ unpackL w a := fun a ↦
        lam_nonneg_of_homog_of_nontrivial (hsys a) (hnt a) (hbdd a) (h1 a) (h2 a)
      let S : Finset α := Finset.univ.filter fun a ↦ unpackL w a ≠ 0
      have hS_sum : ∑ a ∈ S, unpackL w a = 1 := by
        rw [Finset.sum_filter_ne_zero]
        exact hlsum
      have hzero : ∀ a : α, unpackL w a = 0 → unpackX w a = 0 := fun a ha ↦ by
        have h1a := h1 a
        have h2a := h2 a
        rw [ha, zero_smul] at h1a h2a
        exact recession_eq_zero_of_bounded (hsys a) (hnt a).nonempty (hbdd a) h1a h2a
      have hmemP : ∀ a ∈ S, (unpackL w a)⁻¹ • unpackX w a ∈ P a := by
        intro a ha
        have hne : unpackL w a ≠ 0 := (Finset.mem_filter.mp ha).2
        have hpos : 0 < unpackL w a := lt_of_le_of_ne (hlam0 a) (Ne.symm hne)
        refine (hsys a _).mpr ⟨(unpackL w a)⁻¹ • unpackY w a, ?_, ?_⟩
        · intro i
          have hi := h1 a i
          simp only [mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
          have hinv : 0 ≤ (unpackL w a)⁻¹ := inv_nonneg.mpr hpos.le
          have hmul := mul_le_mul_of_nonneg_left hi hinv
          rw [mul_add, inv_mul_cancel_left₀ hne] at hmul
          exact hmul
        · rw [mulVec_smul, mulVec_smul, ← smul_add, h2 a, inv_smul_smul₀ hne]
      have hx_eq : S.centerMass (unpackL w) (fun a ↦ (unpackL w a)⁻¹ • unpackX w a) = x := by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hS_sum]
        rw [← hxsum]
        calc ∑ a ∈ S, unpackL w a • (unpackL w a)⁻¹ • unpackX w a
            = ∑ a ∈ S, unpackX w a := by
              refine Finset.sum_congr rfl fun a ha ↦ ?_
              rw [smul_inv_smul₀ (Finset.mem_filter.mp ha).2]
          _ = ∑ a : α, unpackX w a := by
              refine Finset.sum_subset (Finset.subset_univ S) fun a _ ha ↦ ?_
              have : unpackL w a = 0 := by
                by_contra hne
                exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩)
              exact hzero a this
      rw [← hx_eq]
      exact S.centerMass_mem_convexHull (fun a _ ↦ hlam0 a) (hS_sum ▸ zero_lt_one)
        fun a ha ↦ Set.mem_iUnion.mpr ⟨a, hmemP a ha⟩
  have hcard : Fintype.card σ = ∑ a : α, r a := by
    simp [σ, Fintype.card_sigma, Fintype.card_fin]
  simpa only [hcard] using hEF_all.hasExtendedFormulation

/-- Extract an explicit extended formulation attaining `extensionComplexity P` whenever it is
finite. -/
private theorem exists_hasExtendedFormulation_of_ne_top {P : Set (ι → ℝ)}
    (h : extensionComplexity P ≠ ⊤) :
    ∃ r : ℕ, (r : ℕ∞) = extensionComplexity P ∧ HasExtendedFormulation P r := by
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp h
  refine ⟨r, hr, ?_⟩
  have hex_le : ∃ s : ℕ, HasExtendedFormulation P s ∧ s ≤ r := by
    by_contra hno
    push Not at hno
    have hge : ((r + 1 : ℕ) : ℕ∞) ≤ extensionComplexity P := by
      rw [le_extensionComplexity_iff]
      intro s hs
      have hgt : r < s := hno s hs
      exact_mod_cast Nat.succ_le_of_lt hgt
    rw [← hr] at hge
    have hnat : r + 1 ≤ r := by exact_mod_cast hge
    omega
  rcases hex_le with ⟨s, hs, hsr⟩
  have hle : extensionComplexity P ≤ s := by
    rcases hs with ⟨_, _, _, _, _, _, _, _, hsys⟩
    simpa only [Fintype.card_fin] using hsys.extensionComplexity_le
  rw [← hr] at hle
  have hrs : r ≤ s := by exact_mod_cast hle
  exact (le_antisymm hsr hrs) ▸ hs

/-- **Fact (`Balas1998`, `parts/introduction.tex:42-44`)**:
for finitely many bounded nontrivial sets `P a ⊆ ℝ^ι`, the extension complexity of the convex hull
of their union satisfies `xc(conv(⋃ a, P a)) ≤ ∑ a, xc(P a)`. -/
theorem balas_union_bound (P : α → Set (ι → ℝ))
    (hnt : ∀ a, (P a).Nontrivial)
    (hbdd : ∀ a, ∃ B : ℝ, ∀ x ∈ P a, ∀ j : ι, |x j| ≤ B) :
    extensionComplexity (convexHull ℝ (⋃ a : α, P a)) ≤ ∑ a : α, extensionComplexity (P a) := by
  by_cases htop : ∃ a : α, extensionComplexity (P a) = ⊤
  · rcases htop with ⟨a, ha⟩
    have hsum : ∑ b : α, extensionComplexity (P b) = ⊤ :=
      top_le_iff.mp (ha ▸ Finset.single_le_sum (f := fun b ↦ extensionComplexity (P b))
        (fun _ _ ↦ bot_le) (Finset.mem_univ a))
    rw [hsum]
    exact le_top
  · push Not at htop
    choose r hr_eq hr_EF using fun a ↦ exists_hasExtendedFormulation_of_ne_top (htop a)
    have hsum : (∑ a : α, extensionComplexity (P a)) = ((∑ a : α, r a : ℕ) : ℕ∞) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun a _ ↦ (hr_eq a).symm
    rw [hsum]
    have hEF := hasExtendedFormulation_convexHull_iUnion_of_nontrivial P r hnt hbdd hr_EF
    rcases hEF with ⟨_, _, _, _, _, _, _, _, hsys⟩
    simpa only [Fintype.card_fin] using hsys.extensionComplexity_le

/-- General version of Balas's union bound allowing singleton bounded sets (`max (xc (P a)) 1`
per component, matching the paper's convention `xc(P) ≥ 1` for nonempty polytopes):
`xc(conv(⋃ a, P a)) ≤ ∑ a, max (xc (P a)) 1`. -/
theorem balas_union_bound_general (P : α → Set (ι → ℝ))
    (hne : ∀ a, (P a).Nonempty)
    (hbdd : ∀ a, ∃ B : ℝ, ∀ x ∈ P a, ∀ j : ι, |x j| ≤ B) :
    extensionComplexity (convexHull ℝ (⋃ a : α, P a)) ≤
      ∑ a : α, max (extensionComplexity (P a)) 1 := by
  classical
  -- Add `0 ≤ λ_a` for singleton components (1 inequality), reuse nontrivial components as-is.
  by_cases htop : ∃ a : α, extensionComplexity (P a) = ⊤
  · rcases htop with ⟨a, ha⟩
    have hsum : ∑ b : α, max (extensionComplexity (P b)) 1 = ⊤ :=
      top_le_iff.mp ((by simp [ha] : (⊤ : ℕ∞) = max (extensionComplexity (P a)) 1) ▸
        Finset.single_le_sum (f := fun b ↦ max (extensionComplexity (P b)) 1)
          (fun _ _ ↦ bot_le) (Finset.mem_univ a))
    rw [hsum]
    exact le_top
  · push Not at htop
    have hex : ∀ a : α, ∃ r : ℕ, (r : ℕ∞) = max (extensionComplexity (P a)) 1 ∧
        1 ≤ r ∧ HasExtendedFormulation (P a) r := by
      intro a
      obtain ⟨r₀, hr₀, hEF₀⟩ := exists_hasExtendedFormulation_of_ne_top (htop a)
      rcases eq_or_ne r₀ 0 with rfl | hr0
      · -- Pad 0 inequalities with the redundant `0 ≤ 0` inequality to get 1 inequality
        rcases hEF₀ with ⟨d, e, E, F, g, E', F', g', hsys⟩
        refine ⟨1, by simp [← hr₀], le_rfl, d, e, 0, 0, 0, E', F', g', fun x ↦ ?_⟩
        rw [hsys x]
        refine exists_congr fun y ↦ and_congr ?_ Iff.rfl
        simp
      · refine ⟨r₀, ?_, Nat.pos_of_ne_zero hr0, hEF₀⟩
        rw [← hr₀]
        have h1 : (1 : ℕ∞) ≤ (r₀ : ℕ∞) := by exact_mod_cast Nat.pos_of_ne_zero hr0
        exact (max_eq_left h1).symm
    choose r hr_eq hr_pos hr_EF using hex
    have hnorm : ∀ a : α, ∃ (d e : ℕ) (E : Matrix (Fin (r a)) ι ℝ)
        (F : Matrix (Fin (r a)) (Fin d) ℝ)
        (g : Fin (r a) → ℝ) (E' : Matrix (Fin e) ι ℝ) (F' : Matrix (Fin e) (Fin d) ℝ)
        (g' : Fin e → ℝ),
        IsExtendedFormulation (P a) E F g E' F' g' ∧
        ∀ x y (lam : ℝ), E *ᵥ x + F *ᵥ y ≤ lam • g → E' *ᵥ x + F' *ᵥ y = lam • g' → 0 ≤ lam := by
      intro a
      rcases (P a).subsingleton_or_nontrivial with hsub | hnt
      · rcases hne a with ⟨p, hp⟩
        refine ⟨0, Fintype.card ι, 0, 0, (fun _ ↦ 1),
          Matrix.of (fun i j ↦ if (Fintype.equivFin ι).symm i = j then 1 else 0), 0,
          (fun i ↦ p ((Fintype.equivFin ι).symm i)), ?_, ?_⟩
        · intro x
          have hlin : (Matrix.of (fun i j ↦ if (Fintype.equivFin ι).symm i = j then (1 : ℝ) else 0))
              *ᵥ x = fun i ↦ x ((Fintype.equivFin ι).symm i) := by
            ext i
            simp [mulVec, dotProduct]
          constructor
          · intro hx
            have hxp : x = p := hsub hx hp
            refine ⟨0, fun _ ↦ by simp, ?_⟩
            rw [hlin, zero_mulVec, add_zero, hxp]
          · rintro ⟨_, _, h2⟩
            rw [hlin, zero_mulVec, add_zero] at h2
            have hxp : x = p := funext fun j ↦ by
              simpa using congrFun h2 (Fintype.equivFin ι j)
            exact hxp ▸ hp
        · intro x y lam h1 _
          have h0 := h1 ⟨0, hr_pos a⟩
          simp only [zero_mulVec, add_zero, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
            mul_one] at h0
          exact h0
      · rcases hr_EF a with ⟨d, e, E, F, g, E', F', g', hsys⟩
        exact ⟨d, e, E, F, g, E', F', g', hsys, fun x y lam h1 h2 ↦
          lam_nonneg_of_homog_of_nontrivial hsys hnt (hbdd a) h1 h2⟩
    -- Repeat the exact disjunctive construction using `hnorm`!
    choose d e E F g E' F' g' hsys hlam_pos using hnorm
    let σ := Σ a : α, Fin (r a)
    let κIdx := (α × ι) ⊕ (Σ a : α, Fin (d a)) ⊕ α
    let τIdx := ι ⊕ Unit ⊕ (Σ a : α, Fin (e a))
    let E_all : Matrix σ ι ℝ := 0
    let F_all : Matrix σ κIdx ℝ := Matrix.of fun ⟨a, i⟩ k ↦
      match k with
      | .inl (a', j) => if a' = a then E a i j else 0
      | .inr (.inl ⟨a', l⟩) => if h : a' = a then F a i (h ▸ l) else 0
      | .inr (.inr a') => if a' = a then -g a i else 0
    let g_all : σ → ℝ := 0
    let E'_all : Matrix τIdx ι ℝ := Matrix.of fun t j ↦
      match t with
      | .inl j' => if j' = j then -1 else 0
      | .inr (.inl ()) => 0
      | .inr (.inr _) => 0
    let F'_all : Matrix τIdx κIdx ℝ := Matrix.of fun t k ↦
      match t, k with
      | .inl j', .inl (_, j) => if j' = j then 1 else 0
      | .inr (.inl ()), .inr (.inr _) => 1
      | .inr (.inr ⟨a, i⟩), .inl (a', j) => if a' = a then E' a i j else 0
      | .inr (.inr ⟨a, i⟩), .inr (.inl ⟨a', l⟩) => if h : a' = a then F' a i (h ▸ l) else 0
      | .inr (.inr ⟨a, i⟩), .inr (.inr a') => if a' = a then -g' a i else 0
      | _, _ => 0
    let g'_all : τIdx → ℝ := fun t ↦
      match t with
      | .inl _ => 0
      | .inr (.inl ()) => 1
      | .inr (.inr _) => 0
    let unpackX (w : κIdx → ℝ) (a : α) (j : ι) : ℝ := w (.inl (a, j))
    let unpackY (w : κIdx → ℝ) (a : α) (l : Fin (d a)) : ℝ := w (.inr (.inl ⟨a, l⟩))
    let unpackL (w : κIdx → ℝ) (a : α) : ℝ := w (.inr (.inr a))
    have hineq (x : ι → ℝ) (w : κIdx → ℝ) :
        (E_all *ᵥ x + F_all *ᵥ w ≤ g_all) ↔
          ∀ a : α, E a *ᵥ unpackX w a + F a *ᵥ unpackY w a ≤ unpackL w a • g a := by
      constructor
      · intro h a i
        have hi := h ⟨a, i⟩
        simp only [E_all, g_all, zero_mulVec, zero_add, Pi.zero_apply, mulVec, dotProduct,
          F_all, Matrix.of_apply] at hi
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hi
        have h1 : (∑ p : α × ι, (if p.1 = a then E a i p.2 else 0) * w (.inl p)) =
            (E a *ᵥ unpackX w a) i := by
          rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
          · simp [mulVec, dotProduct, unpackX]
          · intro a' _ ha'; simp [ha']
          · intro ha; exact absurd (Finset.mem_univ a) ha
        have h2 : (∑ p : Σ a' : α, Fin (d a'),
            (if h : p.1 = a then F a i (h ▸ p.2) else 0) * w (.inr (.inl p))) =
            (F a *ᵥ unpackY w a) i := by
          rw [Fintype.sum_sigma, Finset.sum_eq_single a]
          · simp [mulVec, dotProduct, unpackY]
          · intro a' _ ha'; simp [ha']
          · intro ha; exact absurd (Finset.mem_univ a) ha
        have h3 : (∑ a' : α, (if a' = a then -g a i else 0) * w (.inr (.inr a'))) =
            -(unpackL w a * g a i) := by
          rw [Finset.sum_eq_single a]
          · simp [unpackL]; ring
          · intro a' _ ha'; simp [ha']
          · intro ha; exact absurd (Finset.mem_univ a) ha
        rw [h1, h2, h3] at hi
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      · intro h ⟨a, i⟩
        have hi := h a i
        simp only [E_all, g_all, zero_mulVec, zero_add, Pi.zero_apply, mulVec, dotProduct,
          F_all, Matrix.of_apply]
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        have h1 : (∑ p : α × ι, (if p.1 = a then E a i p.2 else 0) * w (.inl p)) =
            (E a *ᵥ unpackX w a) i := by
          rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
          · simp [mulVec, dotProduct, unpackX]
          · intro a' _ ha'; simp [ha']
          · intro ha; exact absurd (Finset.mem_univ a) ha
        have h2 : (∑ p : Σ a' : α, Fin (d a'),
            (if h : p.1 = a then F a i (h ▸ p.2) else 0) * w (.inr (.inl p))) =
            (F a *ᵥ unpackY w a) i := by
          rw [Fintype.sum_sigma, Finset.sum_eq_single a]
          · simp [mulVec, dotProduct, unpackY]
          · intro a' _ ha'; simp [ha']
          · intro ha; exact absurd (Finset.mem_univ a) ha
        have h3 : (∑ a' : α, (if a' = a then -g a i else 0) * w (.inr (.inr a'))) =
            -(unpackL w a * g a i) := by
          rw [Finset.sum_eq_single a]
          · simp [unpackL]; ring
          · intro a' _ ha'; simp [ha']
          · intro ha; exact absurd (Finset.mem_univ a) ha
        rw [h1, h2, h3]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
        linarith
    have heq (x : ι → ℝ) (w : κIdx → ℝ) :
        (E'_all *ᵥ x + F'_all *ᵥ w = g'_all) ↔
          (∑ a : α, unpackX w a = x) ∧ (∑ a : α, unpackL w a = 1) ∧
            ∀ a : α, E' a *ᵥ unpackX w a + F' a *ᵥ unpackY w a = unpackL w a • g' a := by
      have hE'F' : ∀ t : τIdx, (E'_all *ᵥ x + F'_all *ᵥ w) t = g'_all t ↔
          match t with
          | .inl j' => ∑ a : α, unpackX w a j' = x j'
          | .inr (.inl ()) => ∑ a : α, unpackL w a = 1
          | .inr (.inr ⟨a, i⟩) =>
              (E' a *ᵥ unpackX w a + F' a *ᵥ unpackY w a) i = unpackL w a * g' a i := by
        intro t
        cases t with
        | inl j' =>
          simp only [Pi.add_apply, mulVec, dotProduct, E'_all, F'_all, g'_all, Matrix.of_apply]
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
          have hEx : (∑ j : ι, (if j' = j then (-1 : ℝ) else 0) * x j) = -x j' := by
            rw [Finset.sum_eq_single j']
            · simp
            · intro j _ hj; simp [Ne.symm hj]
            · intro h; exact absurd (Finset.mem_univ j') h
          have hF1 : (∑ p : α × ι, (if j' = p.2 then (1 : ℝ) else 0) * w (.inl p)) =
              ∑ a : α, unpackX w a j' := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_eq_single j']
            · simp [unpackX]
            · intro j _ hj; simp [Ne.symm hj]
            · intro h; exact absurd (Finset.mem_univ j') h
          rw [hEx, hF1]
          simp only [zero_mul, Finset.sum_const_zero, add_zero]
          constructor <;> intro h <;> linarith
        | inr t' =>
          cases t' with
          | inl u =>
            cases u
            simp only [Pi.add_apply, mulVec, dotProduct, E'_all, F'_all, g'_all, Matrix.of_apply,
              zero_mul, Finset.sum_const_zero, zero_add]
            rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
            simp [unpackL]
          | inr ai =>
            rcases ai with ⟨a, i⟩
            simp only [Pi.add_apply, mulVec, dotProduct, E'_all, F'_all, g'_all, Matrix.of_apply,
              zero_mul, Finset.sum_const_zero, zero_add]
            rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
            have h1 : (∑ p : α × ι, (if p.1 = a then E' a i p.2 else 0) * w (.inl p)) =
                (E' a *ᵥ unpackX w a) i := by
              rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
              · simp [mulVec, dotProduct, unpackX]
              · intro a' _ ha'; simp [ha']
              · intro ha; exact absurd (Finset.mem_univ a) ha
            have h2 : (∑ p : Σ a' : α, Fin (d a'),
                (if h : p.1 = a then F' a i (h ▸ p.2) else 0) * w (.inr (.inl p))) =
                (F' a *ᵥ unpackY w a) i := by
              rw [Fintype.sum_sigma, Finset.sum_eq_single a]
              · simp [mulVec, dotProduct, unpackY]
              · intro a' _ ha'; simp [ha']
              · intro ha; exact absurd (Finset.mem_univ a) ha
            have h3 : (∑ a' : α, (if a' = a then -g' a i else 0) * w (.inr (.inr a'))) =
                -(unpackL w a * g' a i) := by
              rw [Finset.sum_eq_single a]
              · simp [unpackL]; ring
              · intro a' _ ha'; simp [ha']
              · intro ha; exact absurd (Finset.mem_univ a) ha
            dsimp only [mulVec, dotProduct] at h1 h2
            rw [h1, h2, h3]
            constructor <;> intro h <;> linarith
      constructor
      · intro h
        refine ⟨funext fun j ↦ ?_, (hE'F' (.inr (.inl ()))).mp (congrFun h _),
          fun a ↦ funext fun i ↦ ?_⟩
        · simpa only [Finset.sum_apply] using (hE'F' (.inl j)).mp (congrFun h (.inl j))
        · simpa only [Pi.smul_apply, smul_eq_mul] using
            (hE'F' (.inr (.inr ⟨a, i⟩))).mp (congrFun h (.inr (.inr ⟨a, i⟩)))
      · rintro ⟨hx, hl, hsys'⟩
        ext t
        rw [hE'F' t]
        cases t with
        | inl j' => simpa only [Finset.sum_apply] using congrFun hx j'
        | inr t' =>
          cases t' with
          | inl u => cases u; exact hl
          | inr ai =>
            rcases ai with ⟨a, i⟩
            simpa only [Pi.smul_apply, smul_eq_mul] using congrFun (hsys' a) i
    have hEF_all : IsExtendedFormulation (convexHull ℝ (⋃ a : α, P a))
        E_all F_all g_all E'_all F'_all g'_all := by
      intro x
      constructor
      · intro hx
        rw [mem_convexHull_iff_exists_fintype] at hx
        rcases hx with ⟨γ, _, wt, z, hwt0, hwt1, hz, rfl⟩
        have hidx : ∀ k : γ, ∃ a : α, z k ∈ P a := fun k ↦ Set.mem_iUnion.mp (hz k)
        choose idx hidx_mem using hidx
        choose yz hyz using fun k : γ ↦ (hsys (idx k) (z k)).mp (hidx_mem k)
        let w : κIdx → ℝ := fun
          | .inl (a, j) => ∑ k : γ, if idx k = a then wt k * z k j else 0
          | .inr (.inl ⟨a, l⟩) =>
              ∑ k : γ, if h : idx k = a then wt k * yz k (h ▸ l) else 0
          | .inr (.inr a) => ∑ k : γ, if idx k = a then wt k else 0
        refine ⟨w, (hineq _ w).mpr fun a i ↦ ?_, (heq _ w).mpr ⟨?_, ?_, fun a ↦ funext fun i ↦ ?_⟩⟩
        · have hEsum : (E a *ᵥ unpackX w a) i =
              ∑ k : γ, if idx k = a then wt k * (E a *ᵥ z k) i else 0 := by
            simp only [mulVec, dotProduct, unpackX, w, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            by_cases hk : idx k = a
            · simp only [hk, ↓reduceIte]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
            · simp [hk]
          have hFsum : (F a *ᵥ unpackY w a) i =
              ∑ k : γ, if h : idx k = a then wt k * (F a *ᵥ (fun l ↦ yz k (h ▸ l))) i else 0 := by
            simp only [mulVec, dotProduct, unpackY, w, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            by_cases hk : idx k = a
            · simp only [hk, ↓reduceDIte]
              exact Finset.sum_congr rfl fun l _ ↦ by ring
            · simp [hk]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hEsum, hFsum, unpackL, w,
            Finset.sum_mul]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun k _ ↦ ?_
          by_cases hk : idx k = a
          · subst hk
            simp only [↓reduceIte, ↓reduceDIte]
            have hle := (hyz k).1 i
            simp only [Pi.add_apply] at hle
            nlinarith [hwt0 k]
          · simp [hk]
        · ext j
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, unpackX, w]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        · simp only [unpackL, w]
          rw [Finset.sum_comm]
          simpa [Finset.sum_ite_eq] using hwt1
        · have hEsum : (E' a *ᵥ unpackX w a) i =
              ∑ k : γ, if idx k = a then wt k * (E' a *ᵥ z k) i else 0 := by
            simp only [mulVec, dotProduct, unpackX, w, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            by_cases hk : idx k = a
            · simp only [hk, ↓reduceIte]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
            · simp [hk]
          have hFsum : (F' a *ᵥ unpackY w a) i =
              ∑ k : γ, if h : idx k = a then wt k * (F' a *ᵥ (fun l ↦ yz k (h ▸ l))) i else 0 := by
            simp only [mulVec, dotProduct, unpackY, w, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            by_cases hk : idx k = a
            · simp only [hk, ↓reduceDIte]
              exact Finset.sum_congr rfl fun l _ ↦ by ring
            · simp [hk]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hEsum, hFsum, unpackL, w,
            Finset.sum_mul]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk : idx k = a
          · subst hk
            simp only [↓reduceIte, ↓reduceDIte]
            have heqk := congrFun (hyz k).2 i
            simp only [Pi.add_apply] at heqk
            rw [← mul_add, heqk]
          · simp [hk]
      · rintro ⟨w, hw1, hw2⟩
        have h1 := (hineq x w).mp hw1
        rcases (heq x w).mp hw2 with ⟨hxsum, hlsum, h2⟩
        have hlam0 : ∀ a : α, 0 ≤ unpackL w a := fun a ↦ hlam_pos a _ _ _ (h1 a) (h2 a)
        let S : Finset α := Finset.univ.filter fun a ↦ unpackL w a ≠ 0
        have hS_sum : ∑ a ∈ S, unpackL w a = 1 := by
          rw [Finset.sum_filter_ne_zero]
          exact hlsum
        have hzero : ∀ a : α, unpackL w a = 0 → unpackX w a = 0 := fun a ha ↦ by
          have h1a := h1 a
          have h2a := h2 a
          rw [ha, zero_smul] at h1a h2a
          exact recession_eq_zero_of_bounded (hsys a) (hne a) (hbdd a) h1a h2a
        have hmemP : ∀ a ∈ S, (unpackL w a)⁻¹ • unpackX w a ∈ P a := by
          intro a ha
          have hne' : unpackL w a ≠ 0 := (Finset.mem_filter.mp ha).2
          have hpos : 0 < unpackL w a := lt_of_le_of_ne (hlam0 a) (Ne.symm hne')
          refine (hsys a _).mpr ⟨(unpackL w a)⁻¹ • unpackY w a, ?_, ?_⟩
          · intro i
            have hi := h1 a i
            simp only [mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
            have hinv : 0 ≤ (unpackL w a)⁻¹ := inv_nonneg.mpr hpos.le
            have hmul := mul_le_mul_of_nonneg_left hi hinv
            rw [mul_add, inv_mul_cancel_left₀ hne'] at hmul
            exact hmul
          · rw [mulVec_smul, mulVec_smul, ← smul_add, h2 a, inv_smul_smul₀ hne']
        have hx_eq : S.centerMass (unpackL w) (fun a ↦ (unpackL w a)⁻¹ • unpackX w a) = x := by
          rw [Finset.centerMass_eq_of_sum_1 _ _ hS_sum, ← hxsum]
          calc ∑ a ∈ S, unpackL w a • (unpackL w a)⁻¹ • unpackX w a
              = ∑ a ∈ S, unpackX w a :=
                Finset.sum_congr rfl fun a ha ↦ smul_inv_smul₀ (Finset.mem_filter.mp ha).2 _
            _ = ∑ a : α, unpackX w a :=
                Finset.sum_subset (Finset.subset_univ S) fun a _ ha ↦
                  hzero a (by
                    by_contra hne'
                    exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne'⟩))
        rw [← hx_eq]
        exact S.centerMass_mem_convexHull (fun a _ ↦ hlam0 a) (hS_sum ▸ zero_lt_one)
          fun a ha ↦ Set.mem_iUnion.mpr ⟨a, hmemP a ha⟩
    have hsum : (∑ a : α, max (extensionComplexity (P a)) 1) = ((∑ a : α, r a : ℕ) : ℕ∞) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun a _ ↦ (hr_eq a).symm
    rw [hsum]
    have hcard : Fintype.card σ = ∑ a : α, r a := by
      simp [σ, Fintype.card_sigma, Fintype.card_fin]
    simpa only [hcard] using hEF_all.extensionComplexity_le

end BalasUnion

/-! ### Part 3: Entropy & Biased-Coordinates Lemma (`lem:biased`, Razborov 1992 / Rothvoss 2017) -/

section BiasedCoordinates

/-- Multi-coordinate subadditivity of finite Shannon entropy on a product space `∀ i : Fin m, X i`:
`H(P) ≤ ∑ i : Fin m, H(P.map (fun y ↦ y i))`. -/
theorem entropy_le_sum_entropy_map_eval {m : ℕ} {X : Fin m → Type*} [∀ i, Finite (X i)]
    (P : PMF (∀ i : Fin m, X i)) :
    entropy P ≤ ∑ i : Fin m, entropy (P.map fun y ↦ y i) := by
  induction m with
  | zero =>
    have hsub : P.support.Subsingleton := fun a _ b _ ↦ Subsingleton.elim a b
    rw [entropy_eq_zero_of_subsingleton_support P hsub]
    simp
  | succ m ih =>
    let split : (∀ i : Fin (m + 1), X i) ≃ X 0 × (∀ i : Fin m, X i.succ) :=
      { toFun := fun y ↦ (y 0, fun i ↦ y i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun y ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp }
    let Q : PMF (X 0 × (∀ i : Fin m, X i.succ)) := P.map split
    have hQ : entropy Q = entropy P := entropy_map_of_injective P split.injective
    have hsub := entropy_le_entropy_map_fst_add_entropy_map_snd Q
    have hfst : Q.map Prod.fst = P.map (fun y ↦ y 0) := by
      rw [PMF.map_comp]; rfl
    have hsnd : Q.map Prod.snd = P.map (fun y (i : Fin m) ↦ y i.succ) := by
      rw [PMF.map_comp]; rfl
    have hih := ih (P.map fun y (i : Fin m) ↦ y i.succ)
    have hmap_succ : ∀ i : Fin m,
        ((P.map fun y (j : Fin m) ↦ y j.succ).map fun z ↦ z i) = P.map (fun y ↦ y i.succ) :=
      fun i ↦ by rw [PMF.map_comp]; rfl
    simp_rw [hmap_succ] at hih
    rw [hfst, hsnd] at hsub
    rw [Fin.sum_univ_succ]
    linarith [hQ, hsub, hih]

/-- Coordinate `i` of a subset `Y ⊆ ∀ i : Fin m, X i` is `α`-unbiased (`parts/proof.tex:921-925`)
if for every `j : X i`, the conditional density `Pr[y ∈ Y | y i = j]` lies within a factor of
`1 + α` of the overall density `Pr[y ∈ Y]`. Written in equivalent denominator-free counting form:
`(|Y| : ℝ) ≤ (1 + α) * (|X i| * |{y ∈ Y | y i = j}|)` and
`(|X i| * |{y ∈ Y | y i = j}| : ℝ) ≤ (1 + α) * |Y|`. -/
def IsUnbiasedCoord {m : ℕ} {X : Fin m → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (Y : Finset (∀ i : Fin m, X i)) (α : ℝ) (i : Fin m) : Prop :=
  ∀ j : X i,
    (Y.card : ℝ) ≤ (1 + α) * ((Fintype.card (X i) : ℝ) * (Y.filter fun y ↦ y i = j).card) ∧
    ((Fintype.card (X i) : ℝ) * (Y.filter fun y ↦ y i = j).card) ≤ (1 + α) * (Y.card : ℝ)

/-- Equivalence of `IsUnbiasedCoord` with the ratio form in `parts/proof.tex:923` when `α > 0`
and all `X i` are nonempty. -/
theorem isUnbiasedCoord_iff_prob {m : ℕ} {X : Fin m → Type*} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
    {Y : Finset (∀ i : Fin m, X i)} {α : ℝ} (hα : 0 < α) (i : Fin m) :
    IsUnbiasedCoord Y α i ↔
      ∀ j : X i,
        (1 / (1 + α)) * ((Y.card : ℝ) / Fintype.card (∀ r, X r)) ≤
          ((Y.filter fun y ↦ y i = j).card : ℝ) /
            ((Fintype.card (∀ r, X r) : ℝ) / Fintype.card (X i)) ∧
        ((Y.filter fun y ↦ y i = j).card : ℝ) /
            ((Fintype.card (∀ r, X r) : ℝ) / Fintype.card (X i)) ≤
          (1 + α) * ((Y.card : ℝ) / Fintype.card (∀ r, X r)) := by
  have h1α : (0 : ℝ) < 1 + α := by linarith
  have hXi : (0 : ℝ) < Fintype.card (X i) := by exact_mod_cast Fintype.card_pos (α := X i)
  have hX : (0 : ℝ) < Fintype.card (∀ r, X r) := by
    exact_mod_cast Fintype.card_pos (α := ∀ r, X r)
  constructor <;> intro h j
  · rcases h j with ⟨hlo, hhi⟩
    constructor
    · rw [div_div_eq_mul_div, one_div, inv_mul_eq_div, div_div, div_le_div_iff₀
        (mul_pos hX h1α) hX]
      nlinarith
    · rw [div_div_eq_mul_div, mul_div_assoc', div_le_div_iff₀ hX hX]
      nlinarith
  · rcases h j with ⟨hlo, hhi⟩
    constructor
    · rw [div_div_eq_mul_div, one_div, inv_mul_eq_div, div_div, div_le_div_iff₀
        (mul_pos hX h1α) hX] at hlo
      nlinarith
    · rw [div_div_eq_mul_div, mul_div_assoc', div_le_div_iff₀ hX hX] at hhi
      nlinarith

/-- **Lemma (`lem:biased`, `parts/proof.tex:920-926`, Rothvoss 2017 / Razborov 1992)**:
for every `α, β > 0` and `q ∈ ℕ`, there exists `δ > 0` such that for any finite product
`X = ∏_{i : Fin m} X i` with `|X i| ≤ q` and any `Y ⊆ X` with `|Y| ≥ 2^(-δ m) |X|`,
at most `β m` coordinates `i : Fin m` fail to be `α`-unbiased. -/
theorem lemma_biased {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (q : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (m : ℕ) (X : Fin m → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
        [∀ i, Nonempty (X i)],
        (∀ i, Fintype.card (X i) ≤ q) →
        ∀ (Y : Finset (∀ i : Fin m, X i)),
          (2 : ℝ) ^ (-δ * (m : ℝ)) * (Fintype.card (∀ i : Fin m, X i) : ℝ) ≤ (Y.card : ℝ) →
          ∀ B : Finset (Fin m), (∀ i ∈ B, ¬ IsUnbiasedCoord Y α i) →
            (B.card : ℝ) ≤ β * (m : ℝ) := by
  classical
  let q' : ℕ := max q 1
  have hq'_pos : (0 : ℝ) < (q' : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right q 1)
  have h1α : (0 : ℝ) < 1 + α := by linarith
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := α / ((1 + α) * (q' : ℝ))
  have hc_pos : 0 < c := div_pos hα (mul_pos h1α hq'_pos)
  let δ : ℝ := β * (2 * c ^ 2) / Real.log 2
  have hδ_pos : 0 < δ := div_pos (mul_pos hβ (by positivity)) hlog2
  refine ⟨δ, hδ_pos, fun m X _ _ _ hq Y hY B hB ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hB0 : B = ∅ := Finset.eq_empty_of_isEmpty B
    simp [hB0]
  have hX_pos : (0 : ℝ) < Fintype.card (∀ i : Fin m, X i) := by
    exact_mod_cast Fintype.card_pos (α := ∀ i : Fin m, X i)
  have hY_pos_real : (0 : ℝ) < (Y.card : ℝ) :=
    lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hX_pos) hY
  have hY_ne : Y.Nonempty := Finset.card_pos.mp (by exact_mod_cast hY_pos_real)
  let P : PMF (∀ i : Fin m, X i) := uniformOfFinset Y hY_ne
  let P_i (i : Fin m) : PMF (X i) := P.map fun y ↦ y i
  let U_i (i : Fin m) : PMF (X i) := uniformOfFintype (X i)
  -- Step 1: Total entropy lower bound `H(P) ≥ ∑ i, log₂ |X i| - δ m`
  have hHP : entropy P = Real.logb 2 (Y.card : ℝ) := entropy_uniformOfFinset Y hY_ne
  have hcard_prod : (Fintype.card (∀ i : Fin m, X i) : ℝ) =
      ∏ i : Fin m, (Fintype.card (X i) : ℝ) := by
    rw [Fintype.card_pi, Nat.cast_prod]
  have hlogX : Real.logb 2 (Fintype.card (∀ i : Fin m, X i) : ℝ) =
      ∑ i : Fin m, Real.logb 2 (Fintype.card (X i) : ℝ) := by
    rw [hcard_prod]
    exact Real.logb_prod Finset.univ (fun i : Fin m ↦ (Fintype.card (X i) : ℝ)) fun i _ ↦ by
      exact_mod_cast (Fintype.card_pos (α := X i)).ne'
  have hHP_ge : ∑ i : Fin m, Real.logb 2 (Fintype.card (X i) : ℝ) - δ * (m : ℝ) ≤ entropy P := by
    rw [hHP, ← hlogX]
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hX_pos) hY
    rw [Real.logb_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' hX_pos.ne',
      Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    linarith
  -- Step 2: Subadditivity + KL decomposition gives `∑ i, D(P_i ‖ U_i) ≤ (δ * log 2) * m`
  let : ∀ i : Fin m, MeasurableSpace (X i) := fun _ ↦ ⊤
  have : ∀ i : Fin m, MeasurableSingletonClass (X i) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  have hKL_i : ∀ i : Fin m,
      entropy (P_i i) = Real.logb 2 (Fintype.card (X i)) -
        (InformationTheory.klDiv (P_i i).toMeasure (U_i i).toMeasure).toReal / Real.log 2 :=
    fun i ↦ entropy_eq_logb_card_sub_klDiv (P_i i)
  have hsub := entropy_le_sum_entropy_map_eval P
  have hsum_KL : ∑ i : Fin m,
      (InformationTheory.klDiv (P_i i).toMeasure (U_i i).toMeasure).toReal ≤
      (δ * Real.log 2) * (m : ℝ) := by
    have h1 : ∑ i : Fin m,
        (InformationTheory.klDiv (P_i i).toMeasure (U_i i).toMeasure).toReal / Real.log 2 ≤
        δ * (m : ℝ) := by
      have h2 : ∑ i : Fin m, entropy (P_i i) =
          (∑ i : Fin m, Real.logb 2 (Fintype.card (X i))) -
          ∑ i : Fin m,
            (InformationTheory.klDiv (P_i i).toMeasure (U_i i).toMeasure).toReal / Real.log 2 := by
        simp_rw [hKL_i, Finset.sum_sub_distrib]
      linarith
    rw [← Finset.sum_div, div_le_iff₀ hlog2] at h1
    linarith
  -- Step 3: Pinsker gives `2 * dist (P_i i) (U_i i) ^ 2 ≤ klDiv (P_i i) (U_i i)`
  have hPinsker : ∀ i : Fin m,
      2 * dist (P_i i) (U_i i) ^ 2 ≤
        (InformationTheory.klDiv (P_i i).toMeasure (U_i i).toMeasure).toReal := by
    intro i
    have hsupp : (P_i i).support ⊆ (U_i i).support := fun a _ ↦ by
      simp [U_i, PMF.mem_support_iff]
    rw [toReal_klDiv_toMeasure hsupp]
    exact two_mul_dist_sq_le_sum_mul_log_div hsupp
  -- Step 4: Every α-biased coordinate has `c ≤ dist (P_i i) (U_i i)`
  have hbiased_dist : ∀ i : Fin m, ¬ IsUnbiasedCoord Y α i → c ≤ dist (P_i i) (U_i i) := by
    intro i hbi
    rw [IsUnbiasedCoord] at hbi
    push Not at hbi
    rcases hbi with ⟨j, hj⟩
    have hPij : ((P_i i).toOuterMeasure {j}).toReal =
        ((Y.filter fun y ↦ y i = j).card : ℝ) / (Y.card : ℝ) := by
      rw [PMF.toOuterMeasure_apply_singleton]
      simp only [P_i, PMF.map_apply, P, uniformOfFinset_apply]
      have hY_ne0 : (Y.card : ENNReal) ≠ 0 := by exact_mod_cast hY_ne.card_pos.ne'
      rw [tsum_fintype, ENNReal.toReal_sum fun y _ ↦ by
        split_ifs <;> simp [hY_ne0]]
      calc _ = ∑ y : (∀ r : Fin m, X r), if y ∈ Y ∧ y i = j then (Y.card : ℝ)⁻¹ else 0 := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            by_cases h1 : y ∈ Y <;> by_cases h2 : y i = j
            · simp [h1, h2]
            · simp [h1, h2, Ne.symm h2]
            · simp [h1, h2]
            · simp [h1, h2, Ne.symm h2]
        _ = ((Y.filter fun y ↦ y i = j).card : ℝ) / (Y.card : ℝ) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
              div_eq_mul_inv]
            have hfilt : (Finset.univ.filter fun y : ∀ r : Fin m, X r ↦ y ∈ Y ∧ y i = j) =
                Y.filter fun y ↦ y i = j := by ext y; simp
            rw [hfilt]
    have hUij : ((U_i i).toOuterMeasure {j}).toReal = (Fintype.card (X i) : ℝ)⁻¹ := by
      rw [PMF.toOuterMeasure_apply_singleton]
      simp only [U_i, uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hdist := abs_toOuterMeasure_toReal_sub_le_dist (P_i i) (U_i i) {j}
    rw [hPij, hUij] at hdist
    have hXi_pos : (0 : ℝ) < (Fintype.card (X i) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := X i)
    have hXi_le : (Fintype.card (X i) : ℝ) ≤ (q' : ℝ) := by
      exact_mod_cast (hq i).trans (le_max_left q 1)
    let cnt : ℝ := ((Y.filter fun y ↦ y i = j).card : ℝ)
    by_cases hlt : (1 + α) * ((Fintype.card (X i) : ℝ) * cnt) < (Y.card : ℝ)
    · -- Under-represented: `1/|X i| - cnt/|Y| > α / ((1+α) |X i|) ≥ c`
      have h1 : α / ((1 + α) * (Fintype.card (X i) : ℝ)) ≤
          (Fintype.card (X i) : ℝ)⁻¹ - cnt / (Y.card : ℝ) := by
        rw [inv_eq_one_div, div_sub_div _ _ hXi_pos.ne' hY_pos_real.ne',
          div_le_div_iff₀ (mul_pos h1α hXi_pos) (mul_pos hXi_pos hY_pos_real)]
        nlinarith
      have h2 : c ≤ α / ((1 + α) * (Fintype.card (X i) : ℝ)) := by
        dsimp only [c]
        exact div_le_div_of_nonneg_left hα.le (mul_pos h1α hXi_pos)
          (mul_le_mul_of_nonneg_left hXi_le h1α.le)
      have h3 : (Fintype.card (X i) : ℝ)⁻¹ - cnt / (Y.card : ℝ) ≤
          |cnt / (Y.card : ℝ) - (Fintype.card (X i) : ℝ)⁻¹| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      exact (h2.trans h1).trans (h3.trans hdist)
    · -- Over-represented: `cnt/|Y| - 1/|X i| > α / |X i| ≥ c`
      have hgt : (1 + α) * (Y.card : ℝ) < (Fintype.card (X i) : ℝ) * cnt := hj (not_lt.mp hlt)
      have h1 : α / (Fintype.card (X i) : ℝ) ≤
          cnt / (Y.card : ℝ) - (Fintype.card (X i) : ℝ)⁻¹ := by
        rw [inv_eq_one_div, div_sub_div _ _ hY_pos_real.ne' hXi_pos.ne',
          div_le_div_iff₀ hXi_pos (mul_pos hY_pos_real hXi_pos)]
        nlinarith
      have h2 : c ≤ α / (Fintype.card (X i) : ℝ) := by
        dsimp only [c]
        have hden : (Fintype.card (X i) : ℝ) ≤ (1 + α) * (q' : ℝ) := by
          nlinarith
        exact div_le_div_of_nonneg_left hα.le hXi_pos hden
      have h3 : cnt / (Y.card : ℝ) - (Fintype.card (X i) : ℝ)⁻¹ ≤
          |cnt / (Y.card : ℝ) - (Fintype.card (X i) : ℝ)⁻¹| := le_abs_self _
      exact (h2.trans h1).trans (h3.trans hdist)
  -- Step 5: Markov inequality over biased coordinates
  have hmarkov : (B.card : ℝ) * (2 * c ^ 2) ≤ (δ * Real.log 2) * (m : ℝ) := by
    calc (B.card : ℝ) * (2 * c ^ 2)
        = ∑ _i ∈ B, (2 * c ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ B, 2 * dist (P_i i) (U_i i) ^ 2 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hd := hbiased_dist i (hB i hi)
          have hsq : c ^ 2 ≤ dist (P_i i) (U_i i) ^ 2 :=
            sq_le_sq' (by linarith [dist_nonneg (x := P_i i) (y := U_i i)]) hd
          linarith
      _ ≤ ∑ i : Fin m, 2 * dist (P_i i) (U_i i) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun _ _ _ ↦ by positivity
      _ ≤ ∑ i : Fin m,
            (InformationTheory.klDiv (P_i i).toMeasure (U_i i).toMeasure).toReal :=
          Finset.sum_le_sum fun i _ ↦ hPinsker i
      _ ≤ (δ * Real.log 2) * (m : ℝ) := hsum_KL
  have hδ_mul : δ * Real.log 2 = β * (2 * c ^ 2) := by
    dsimp only [δ]
    field_simp [hlog2.ne']
  rw [hδ_mul] at hmarkov
  have h2c : (0 : ℝ) < 2 * c ^ 2 := by positivity
  nlinarith

/-- Formula for `frobInner W S`. -/
theorem frobInner_eq {l m : Type*} [Fintype l] [Fintype m] (W S : Matrix l m ℝ) :
    frobInner W S = ∑ i : l, ∑ j : m, W i j * S i j := by rfl

/-- Formula for `rectInner W u v`. -/
theorem rectInner_eq {l m : Type*} [Fintype l] [Fintype m] (W : Matrix l m ℝ)
    (u : l → Bool) (v : m → Bool) :
    rectInner W u v = ∑ i : l, ∑ j : m, if u i = true ∧ v j = true then W i j else 0 := by rfl

/-- Characterization of `IsUnbiasedCoord`. -/
theorem isUnbiasedCoord_iff {m : ℕ} {X : Fin m → Type*} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (Y : Finset (∀ i : Fin m, X i)) (α : ℝ) (i : Fin m) :
    IsUnbiasedCoord Y α i ↔
      ∀ j : X i,
        (Y.card : ℝ) ≤ (1 + α) * ((Fintype.card (X i) : ℝ) * (Y.filter fun y ↦ y i = j).card) ∧
        ((Fintype.card (X i) : ℝ) * (Y.filter fun y ↦ y i = j).card) ≤ (1 + α) * (Y.card : ℝ) := by
  rfl

end BiasedCoordinates

end Papers.arxiv_2211_09106
