module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Gao, Siman Yang, "Some results on
   locally repairable codes with minimum distance $7$ and locality $2$", arXiv:2207.02994 (v1),
   https://arxiv.org/abs/2207.02994. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2207_02994.Preliminaries
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Finite.Four

/-!
# Explicit Almost Optimal Locally Repairable Code Examples over $\mathbb{F}_4$ and $\mathbb{F}_7$

This module formalizes the two explicit Magma-verified code constructions in Section 3.3 and the
dimension-bound attainment remark in Section 3.1 of Yuan Gao and Siman Yang, *Some results on
locally repairable codes with minimum distance $7$ and locality $2$* (`arXiv:2207.02994v1`):

* **Example 1**: over $\mathbb{F}_4 = \mathbb{F}_2[X] / (X^2 + X + 1)$ with root $\gamma$, the
  $7 \times 9$ parity-check matrix $H_1$ defines a $(9, 2, 7, 2)_4$ almost optimal LRC with
  disjoint local repair groups attaining the best possible minimum distance for its length,
  dimension, locality, and field size, as well as equality in the dimension upper bound.
* **Example 2**: over $\mathbb{F}_7 = \mathbb{Z} / 7\mathbb{Z}$, the $10 \times 18$ parity-check
  matrix $H_2$ defines an $(18, 8, 7, 2)_7$ almost optimal LRC with disjoint local repair groups
  attaining the best possible minimum distance for its length, dimension, locality, and field
  size.

## Main declarations

* `Papers.arxiv_2207_02994.FieldFour`, `Papers.arxiv_2207_02994.gamma4`: the finite field
  $\mathbb{F}_4$ of cardinality $4$ and its generator $\gamma$ with $\gamma^2 + \gamma + 1 = 0$.
* `Papers.arxiv_2207_02994.example1_u₁` (`example1_u₁_def`),
  `Papers.arxiv_2207_02994.example1_u₂` (`example1_u₂_def`),
  `Papers.arxiv_2207_02994.example1_parityCheckMatrix` (`example1_parityCheckMatrix_def`),
  `Papers.arxiv_2207_02994.example1_code` (`example1_code_def`),
  `Papers.arxiv_2207_02994.example1_params`,
  `Papers.arxiv_2207_02994.example1_almost_optimal`,
  `Papers.arxiv_2207_02994.example1_best_min_dist`,
  `Papers.arxiv_2207_02994.example1_attains_dimension_bound`: parity block vectors, $7 \times 9$
  parity-check matrix $H_1$, $(9, 2, 7, 2)_4$ disjoint-repair-group LRC parameters, almost
  optimality, minimum-distance optimality, and attainment of the dimension upper bound.
* `Papers.arxiv_2207_02994.example2_u₁` (`example2_u₁_def`),
  `Papers.arxiv_2207_02994.example2_u₂` (`example2_u₂_def`),
  `Papers.arxiv_2207_02994.example2_parityCheckMatrix` (`example2_parityCheckMatrix_def`),
  `Papers.arxiv_2207_02994.example2_code` (`example2_code_def`),
  `Papers.arxiv_2207_02994.example2_params`,
  `Papers.arxiv_2207_02994.example2_almost_optimal`,
  `Papers.arxiv_2207_02994.example2_best_min_dist`: parity block vectors, $10 \times 18$
  parity-check matrix $H_2$, $(18, 8, 7, 2)_7$ disjoint-repair-group LRC parameters, almost
  optimality, and minimum-distance optimality.

## Source correspondence

* `Engversion,d=7,r=2.tex` (`arXiv:2207.02994v1`):
  * `\label{rem2}` (L594--602): `Papers.arxiv_2207_02994.example1_attains_dimension_bound`.
  * `\label{exma1}` (L1044--1061): `Papers.arxiv_2207_02994.FieldFour`,
    `Papers.arxiv_2207_02994.gamma4`, `Papers.arxiv_2207_02994.example1_parityCheckMatrix`,
    `Papers.arxiv_2207_02994.example1_code`, `Papers.arxiv_2207_02994.example1_params`,
    `Papers.arxiv_2207_02994.example1_almost_optimal`,
    `Papers.arxiv_2207_02994.example1_best_min_dist`.
  * `\label{exam2}` (L1063--1083): `Papers.arxiv_2207_02994.example2_parityCheckMatrix`,
    `Papers.arxiv_2207_02994.example2_code`, `Papers.arxiv_2207_02994.example2_params`,
    `Papers.arxiv_2207_02994.example2_almost_optimal`,
    `Papers.arxiv_2207_02994.example2_best_min_dist`.
-/

public section

open Matrix Polynomial TauCeti InformationTheory
open PaperLib.InformationTheory.Coding (wordSupport mem_wordSupport card_wordSupport)

namespace Papers.arxiv_2207_02994

scoped instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. Minor-Determinant Linear Independence and Reindexing Helpers -/

private def det2 {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) : R :=
  A 0 0 * A 1 1 - A 0 1 * A 1 0

private lemma det2_eq_det {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    det2 A = A.det := by
  simp [det2, Matrix.det_fin_two]

private def det3 {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) : R :=
  A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
    A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
    A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)

private lemma det3_eq_det {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    det3 A = A.det := by
  rw [Matrix.det_fin_three]
  simp only [det3]
  ring

private def det4 {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) : R :=
  A 0 0 * det3 (A.submatrix Fin.succ (Fin.succAbove 0)) -
    A 0 1 * det3 (A.submatrix Fin.succ (Fin.succAbove 1)) +
    A 0 2 * det3 (A.submatrix Fin.succ (Fin.succAbove 2)) -
    A 0 3 * det3 (A.submatrix Fin.succ (Fin.succAbove 3))

private lemma det4_eq_det {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    det4 A = A.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [det4, det3_eq_det, Fin.coe_ofNat_eq_mod]
  ring

private lemma linearIndependent_of_det_submatrix_ne_zero {F : Type*} [Field F] {m n : ℕ}
    {v : Fin m → Fin n → F} (e : Fin m → Fin n)
    (hdet : ((Matrix.of v).submatrix id e).det ≠ 0) :
    LinearIndependent F v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let A : Matrix (Fin m) (Fin m) F := (Matrix.of v).submatrix id e
  have hcA : c ᵥ* A = 0 := by
    ext j
    have hj := congrFun hc (e j)
    simpa [A, Matrix.vecMul, dotProduct] using hj
  have hadj : (c ᵥ* A) ᵥ* A.adjugate = 0 := by simp [hcA]
  rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one] at hadj
  have hi : A.det * c i = 0 := by simpa using congrFun hadj i
  exact (mul_eq_zero.mp hi).resolve_left hdet

private lemma finrank_span_pair_eq_two_of_linearIndependent {F : Type*} [Field F]
    {v₀ v₁ : Fin 4 → F} (hli : LinearIndependent F ![v₀, v₁]) :
    Module.finrank F (Submodule.span F ({v₀, v₁} : Set (Fin 4 → F))) = 2 := by
  have hset : ({v₀, v₁} : Set (Fin 4 → F)) = Set.range ![v₀, v₁] := by
    simp [Set.pair_comm]
  rw [hset, finrank_span_eq_card hli, Fintype.card_fin]

private lemma finrank_span_triple_eq_three_of_linearIndependent {F : Type*} [Field F]
    {v₀ v₁ v₂ : Fin 4 → F} (hli : LinearIndependent F ![v₀, v₁, v₂]) :
    Module.finrank F (Submodule.span F ({v₀, v₁, v₂} : Set (Fin 4 → F))) = 3 := by
  have hset : ({v₀, v₁, v₂} : Set (Fin 4 → F)) = Set.range ![v₀, v₁, v₂] := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨k, rfl⟩
      fin_cases k <;> simp
  rw [hset, finrank_span_eq_card hli, Fintype.card_fin]

private lemma span_pair_inf_eq_bot_of_linearIndependent {F : Type*} [Field F]
    {v₀ v₁ w₀ w₁ : Fin 4 → F} (hli : LinearIndependent F ![v₀, v₁, w₀, w₁]) :
    Submodule.span F ({v₀, v₁} : Set (Fin 4 → F)) ⊓
        Submodule.span F ({w₀, w₁} : Set (Fin 4 → F)) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_inf] at hx
  rcases hx with ⟨hx₁, hx₂⟩
  rw [Submodule.mem_span_pair] at hx₁ hx₂
  rcases hx₁ with ⟨a₀, a₁, rfl⟩
  rcases hx₂ with ⟨b₀, b₁, hbeq⟩
  have hsum : ∑ k : Fin 4, (![a₀, a₁, -b₀, -b₁] k) • (![v₀, v₁, w₀, w₁] k) = 0 := by
    rw [Fin.sum_univ_four]
    change a₀ • v₀ + a₁ • v₁ + (-b₀) • w₀ + (-b₁) • w₁ = 0
    ext s
    have hs := congrFun hbeq s
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hs ⊢
    linear_combination -hs
  have hc := Fintype.linearIndependent_iff.mp hli ![a₀, a₁, -b₀, -b₁] hsum
  have ha₀ : a₀ = 0 := by simpa using hc 0
  have ha₁ : a₁ = 0 := by simpa using hc 1
  simp [ha₀, ha₁]

private def blockTripleVec {R : Type*} [Sub R] {L : ℕ}
    (u₁ u₂ : Fin L → Fin 4 → R) (a : Fin 3) (i : Fin L) : Fin 4 → R :=
  match a with
  | ⟨0, _⟩ => u₁ i - u₂ i
  | ⟨1, _⟩ => u₁ i
  | ⟨2, _⟩ => u₂ i

private def checkC1C2C3 {K : Type*} [CommRing K] [DecidableEq K] {L : ℕ}
    (u₁ u₂ : Fin L → Fin 4 → K) : Bool :=
  decide
    ((∀ i : Fin L, ∃ p : Fin 4 × Fin 4,
        det2 ((Matrix.of ![u₁ i, u₂ i]).submatrix id ![p.1, p.2]) ≠ 0) ∧
      (∀ i j : Fin L, i < j →
        det4 (Matrix.of ![u₁ i, u₂ i, u₁ j, u₂ j]) ≠ 0) ∧
      (∀ i j t : Fin L, i < j → j < t → ∀ a b c : Fin 3, ∃ d : Fin 4,
        det3 ((Matrix.of ![blockTripleVec u₁ u₂ a i, blockTripleVec u₁ u₂ b j,
          blockTripleVec u₁ u₂ c t]).submatrix id d.succAbove) ≠ 0))

private lemma map_det_submatrix_ne_zero {K F : Type*} [CommRing K] [Field F] (φ : K →+* F)
    (hφ : Function.Injective φ) {m : ℕ} (w : Fin m → Fin 4 → K) (e : Fin m → Fin 4)
    (hdet : ((Matrix.of w).submatrix id e).det ≠ 0) :
    ((Matrix.of fun k ↦ φ ∘ w k).submatrix id e).det ≠ 0 := by
  have hmap : (Matrix.of fun k ↦ φ ∘ w k).submatrix id e =
      φ.mapMatrix ((Matrix.of w).submatrix id e) := by
    ext k j
    rfl
  rw [hmap, ← φ.map_det]
  intro h0
  exact hdet (hφ (h0.trans φ.map_zero.symm))

private lemma c1_c2_c3_of_checkC1C2C3 {K F : Type*} [CommRing K] [Field F] [DecidableEq K]
    (φ : K →+* F) (hφ : Function.Injective φ) {L : ℕ} {u₁K u₂K : Fin L → Fin 4 → K}
    {u₁ u₂ : Fin L → Fin 4 → F}
    (hu₁ : ∀ i, u₁ i = φ ∘ u₁K i) (hu₂ : ∀ i, u₂ i = φ ∘ u₂K i)
    (hcheck : checkC1C2C3 u₁K u₂K = true) :
    (∀ i : Fin L, Module.finrank F (Submodule.span F ({u₁ i, u₂ i} : Set (Fin 4 → F))) = 2) ∧
      (∀ i j : Fin L, i < j →
        Submodule.span F ({u₁ i, u₂ i} : Set (Fin 4 → F)) ⊓
          Submodule.span F ({u₁ j, u₂ j} : Set (Fin 4 → F)) = ⊥) ∧
      (∀ i j t : Fin L, i < j → j < t → ∀ a b c : Fin 3,
        Module.finrank F (Submodule.span F
          ({blockTripleVec u₁ u₂ a i, blockTripleVec u₁ u₂ b j,
            blockTripleVec u₁ u₂ c t} : Set (Fin 4 → F))) = 3) := by
  have hdec := of_decide_eq_true hcheck
  rcases hdec with ⟨hC1, hC2, hC3⟩
  have hbt : ∀ (a : Fin 3) (i : Fin L),
      blockTripleVec u₁ u₂ a i = φ ∘ blockTripleVec u₁K u₂K a i := by
    intro a i
    ext s
    fin_cases a <;> simp [blockTripleVec, hu₁, hu₂]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    obtain ⟨p, hp⟩ := hC1 i
    rw [det2_eq_det] at hp
    apply finrank_span_pair_eq_two_of_linearIndependent
    apply linearIndependent_of_det_submatrix_ne_zero ![p.1, p.2]
    have hw : ![u₁ i, u₂ i] = fun k ↦ φ ∘ (![u₁K i, u₂K i] k) := by
      ext k s
      fin_cases k <;> simp [hu₁, hu₂]
    rw [hw]
    exact map_det_submatrix_ne_zero φ hφ ![u₁K i, u₂K i] ![p.1, p.2] hp
  · intro i j hij
    have hp := hC2 i j hij
    rw [det4_eq_det] at hp
    apply span_pair_inf_eq_bot_of_linearIndependent
    apply linearIndependent_of_det_submatrix_ne_zero id
    have hw : ![u₁ i, u₂ i, u₁ j, u₂ j] =
        fun k ↦ φ ∘ (![u₁K i, u₂K i, u₁K j, u₂K j] k) := by
      ext k s
      fin_cases k <;> simp [hu₁, hu₂]
    rw [hw]
    exact map_det_submatrix_ne_zero φ hφ ![u₁K i, u₂K i, u₁K j, u₂K j] id (by simpa using hp)
  · intro i j t hij hjt a b c
    obtain ⟨d, hd⟩ := hC3 i j t hij hjt a b c
    rw [det3_eq_det] at hd
    apply finrank_span_triple_eq_three_of_linearIndependent
    apply linearIndependent_of_det_submatrix_ne_zero d.succAbove
    have hw : ![blockTripleVec u₁ u₂ a i, blockTripleVec u₁ u₂ b j,
        blockTripleVec u₁ u₂ c t] =
        fun k ↦ φ ∘ (![blockTripleVec u₁K u₂K a i, blockTripleVec u₁K u₂K b j,
          blockTripleVec u₁K u₂K c t] k) := by
      ext k s
      fin_cases k <;> simp [hbt]
    rw [hw]
    exact map_det_submatrix_ne_zero φ hφ _ d.succAbove hd

private lemma isAlmostOptimalLRC_of_seven {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : LinearCode F ι} {L : ℕ} (hL : 3 ≤ L)
    (hC : IsLRCWithParameters C (3 * L) (2 * L - 4) 7 2) :
    IsAlmostOptimalLRC C (3 * L) (2 * L - 4) 7 2 := by
  rw [isAlmostOptimalLRC_iff]
  refine ⟨hC, ?_⟩
  have hceil_nat : ⌈((2 * L - 4 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)⌉₊ = L - 2 := by
    rw [ceil_rat_div_eq _ (by decide)]
    omega
  have hnn : (0 : ℚ) ≤ ((2 * L - 4 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) := by positivity
  have hceil_int : (⌈((2 * L - 4 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)⌉ : ℤ) = ((L - 2 : ℕ) : ℤ) := by
    rw [← Int.natCast_ceil_eq_ceil hnn, hceil_nat]
  rw [hceil_int]
  omega

private def checkParityMatrixEntries {K : Type*} [Zero K] [One K] [DecidableEq K] {L : ℕ}
    (H : Matrix (Fin (L + 4)) (Fin (L * 3)) K) (u₁ u₂ : Fin L → Fin 4 → K) : Bool :=
  decide
    ((∀ (t' t : Fin L) (a : Fin 3),
        H (finSumFinEquiv (Sum.inl t')) (finProdFinEquiv (t, a)) =
          if t' = t then 1 else 0) ∧
      (∀ (s : Fin 4) (t : Fin L),
        H (finSumFinEquiv (Sum.inr s)) (finProdFinEquiv (t, 0)) = u₁ t s ∧
        H (finSumFinEquiv (Sum.inr s)) (finProdFinEquiv (t, 1)) = u₂ t s ∧
        H (finSumFinEquiv (Sum.inr s)) (finProdFinEquiv (t, 2)) = 0))

private lemma eq_disjointRepairParityMatrixFin_of_check {K F : Type*} [CommRing K] [Field F]
    [DecidableEq K] (φ : K →+* F) {L : ℕ}
    {HK : Matrix (Fin (L + 4)) (Fin (L * 3)) K} {H : Matrix (Fin (L + 4)) (Fin (L * 3)) F}
    {u₁K u₂K : Fin L → Fin 4 → K} {u₁ u₂ : Fin L → Fin 4 → F}
    (hH : H = HK.map φ) (hu₁ : ∀ t, u₁ t = φ ∘ u₁K t) (hu₂ : ∀ t, u₂ t = φ ∘ u₂K t)
    (hcheck : checkParityMatrixEntries HK u₁K u₂K = true) :
    H = disjointRepairParityMatrixFin L 2 4 (fun t ↦ ![u₁ t, u₂ t]) := by
  rcases of_decide_eq_true hcheck with ⟨htop, hbot⟩
  ext i j
  obtain ⟨r, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨⟨t, a⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [disjointRepairParityMatrixFin_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hH,
    Matrix.map_apply]
  rcases r with t' | s
  · rw [htop t' t a, disjointRepairParityMatrix_inl]
    split_ifs <;> simp
  · have ha : a = 0 ∨ a = 1 ∨ a = 2 := by
      revert a
      decide
    rcases ha with rfl | rfl | rfl
    · have h0 : (0 : Fin 3) = Fin.castSucc (0 : Fin 2) := rfl
      rw [(hbot s t).1, h0, disjointRepairParityMatrix_inr_castSucc]
      simp [hu₁]
    · have h1 : (1 : Fin 3) = Fin.castSucc (1 : Fin 2) := rfl
      rw [(hbot s t).2.1, h1, disjointRepairParityMatrix_inr_castSucc]
      simp [hu₂]
    · have h2 : (2 : Fin 3) = Fin.last 2 := rfl
      rw [(hbot s t).2.2, map_zero, h2, disjointRepairParityMatrix_inr_last]

private lemma pair_linearCombination_eq_zero_of_finrank_eq_two
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {v₁ v₂ : V}
    (h : Module.finrank F (Submodule.span F ({v₁, v₂} : Set V)) = 2)
    {c₁ c₂ : F} (hc : c₁ • v₁ + c₂ • v₂ = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  have hli : LinearIndependent F ![v₁, v₂] := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    have hr : Set.range ![v₁, v₂] = ({v₁, v₂} : Set V) := by simp [Set.pair_comm]
    rw [Set.finrank, hr, h]
  have hcoeff := Fintype.linearIndependent_iff.mp hli ![c₁, c₂] (by rw [Fin.sum_univ_two]; exact hc)
  exact ⟨by simpa using hcoeff 0, by simpa using hcoeff 1⟩

private lemma triple_linearCombination_eq_zero_of_finrank_eq_three
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {v₁ v₂ v₃ : V}
    (h : Module.finrank F (Submodule.span F ({v₁, v₂, v₃} : Set V)) = 3)
    {c₁ c₂ c₃ : F} (hc : c₁ • v₁ + c₂ • v₂ + c₃ • v₃ = 0) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  have hli : LinearIndependent F ![v₁, v₂, v₃] := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    have hr : Set.range ![v₁, v₂, v₃] = ({v₁, v₂, v₃} : Set V) := by
      ext x
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨k, rfl⟩; fin_cases k <;> simp,
        by rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩
    rw [Set.finrank, hr, h]
  have hcoeff := Fintype.linearIndependent_iff.mp hli ![c₁, c₂, c₃]
    (by rw [Fin.sum_univ_three]; exact hc)
  exact ⟨by simpa using hcoeff 0, by simpa using hcoeff 1, by simpa using hcoeff 2⟩

private lemma block_pair_eq_zero_of_raw_c1_c2
    {F : Type*} [Field F] {L : ℕ} {u₁ u₂ : Fin L → Fin 4 → F}
    (hC1 : ∀ i : Fin L,
      Module.finrank F (Submodule.span F ({u₁ i, u₂ i} : Set (Fin 4 → F))) = 2)
    (hC2 : ∀ i j : Fin L, i < j →
      Submodule.span F ({u₁ i, u₂ i} : Set (Fin 4 → F)) ⊓
        Submodule.span F ({u₁ j, u₂ j} : Set (Fin 4 → F)) = ⊥)
    {i j : Fin L} (hij : i ≠ j) {c₁ c₂ c₃ c₄ : F}
    (hc : c₁ • u₁ i + c₂ • u₂ i + c₃ • u₁ j + c₄ • u₂ j = 0) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 := by
  have hinf : Submodule.span F ({u₁ i, u₂ i} : Set (Fin 4 → F)) ⊓
      Submodule.span F ({u₁ j, u₂ j} : Set (Fin 4 → F)) = ⊥ := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hC2 i j hlt
    · rw [inf_comm]; exact hC2 j i hgt
  have hmem_i : c₁ • u₁ i + c₂ • u₂ i ∈ Submodule.span F ({u₁ i, u₂ i} : Set (Fin 4 → F)) :=
    Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert (u₁ i) {u₂ i})))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem (u₁ i) rfl)))
  have hmem_j : c₃ • u₁ j + c₄ • u₂ j ∈ Submodule.span F ({u₁ j, u₂ j} : Set (Fin 4 → F)) :=
    Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert (u₁ j) {u₂ j})))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem (u₁ j) rfl)))
  have heq_neg : c₁ • u₁ i + c₂ • u₂ i = -(c₃ • u₁ j + c₄ • u₂ j) :=
    eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using hc)
  have hmem_both : c₁ • u₁ i + c₂ • u₂ i ∈
      Submodule.span F ({u₁ i, u₂ i} : Set (Fin 4 → F)) ⊓
        Submodule.span F ({u₁ j, u₂ j} : Set (Fin 4 → F)) :=
    ⟨hmem_i, heq_neg ▸ Submodule.neg_mem _ hmem_j⟩
  rw [hinf, Submodule.mem_bot] at hmem_both
  have hzero_j : c₃ • u₁ j + c₄ • u₂ j = 0 := by
    rw [hmem_both] at heq_neg; exact neg_eq_zero.mp heq_neg.symm
  rcases pair_linearCombination_eq_zero_of_finrank_eq_two (hC1 i) hmem_both with ⟨hc1, hc2⟩
  rcases pair_linearCombination_eq_zero_of_finrank_eq_two (hC1 j) hzero_j with ⟨hc3, hc4⟩
  exact ⟨hc1, hc2, hc3, hc4⟩

private lemma block_triple_factor_of_weight_eq_two
    {F : Type*} [Field F] {L : ℕ} (u₁ u₂ : Fin L → Fin 4 → F)
    {w0 w1 w2 : F} (hsum : w0 + w1 + w2 = 0) (hne : w0 ≠ 0 ∨ w1 ≠ 0 ∨ w2 ≠ 0)
    (hw2 : w0 = 0 ∨ w1 = 0 ∨ w2 = 0) (i : Fin L) :
    ∃ (a : Fin 3) (c : F), c ≠ 0 ∧ w0 • u₁ i + w1 • u₂ i = c • blockTripleVec u₁ u₂ a i := by
  rcases hw2 with h0 | h1 | h2
  · have hw1_ne : w1 ≠ 0 := by
      intro h10; rw [h0, h10, zero_add, zero_add] at hsum; tauto
    exact ⟨2, w1, hw1_ne, by simp [blockTripleVec, h0]⟩
  · have hw0_ne : w0 ≠ 0 := by
      intro h00; rw [h00, h1, zero_add, zero_add] at hsum; tauto
    exact ⟨1, w0, hw0_ne, by simp [blockTripleVec, h1]⟩
  · have hw0_ne : w0 ≠ 0 := by
      intro h00; rw [h00, h2, zero_add, add_zero] at hsum; tauto
    have hw1_eq : w1 = -w0 := eq_neg_of_add_eq_zero_right (by rwa [h2, add_zero] at hsum)
    exact ⟨0, w0, hw0_ne, by simp [blockTripleVec, hw1_eq, neg_smul, sub_eq_add_neg, smul_add]⟩

private lemma seven_le_hammingNorm_of_c1_c2_c3
    {F : Type*} [Field F] [DecidableEq F] {L : ℕ} {u₁ u₂ : Fin L → Fin 4 → F}
    (h : (∀ i : Fin L,
        Module.finrank F (Submodule.span F ({u₁ i, u₂ i} : Set (Fin 4 → F))) = 2) ∧
      (∀ i j : Fin L, i < j →
        Submodule.span F ({u₁ i, u₂ i} : Set (Fin 4 → F)) ⊓
          Submodule.span F ({u₁ j, u₂ j} : Set (Fin 4 → F)) = ⊥) ∧
      (∀ i j t : Fin L, i < j → j < t → ∀ a b c : Fin 3,
        Module.finrank F (Submodule.span F
          ({blockTripleVec u₁ u₂ a i, blockTripleVec u₁ u₂ b j,
            blockTripleVec u₁ u₂ c t} : Set (Fin 4 → F))) = 3))
    {w : Fin (L * 3) → F}
    (hw : w ∈ (disjointRepairParityMatrixFin L 2 4 (fun t ↦ ![u₁ t, u₂ t])).checkedBy)
    (hw0 : w ≠ 0) :
    7 ≤ hammingNorm w := by
  rcases h with ⟨hC1, hC2, hC3⟩
  let B : Fin L → Fin 2 → Fin 4 → F := fun t ↦ ![u₁ t, u₂ t]
  obtain ⟨e, he⟩ := isPermutationEquivalent_iff.mp
    (isPermutationEquivalent_checkedBy_disjointRepairParityMatrixFin L 2 4 B)
  have hw_map : w ∈ Submodule.map (LinearEquiv.funCongrLeft F F e.symm).toLinearMap
      (disjointRepairParityMatrix L 2 4 B).checkedBy := by rwa [he]
  rw [Submodule.mem_map] at hw_map
  rcases hw_map with ⟨v, hv, rfl⟩
  have hv0 : v ≠ 0 := fun h0 ↦ hw0 (by ext j; simp [h0])
  change 7 ≤ hammingNorm (v ∘ e.symm)
  rw [Equiv.hammingNorm_comp e.symm v]
  rw [Matrix.mem_checkedBy_iff] at hv
  have hsum_blk : ∀ i : Fin L, v (i, 0) + v (i, 1) + v (i, 2) = 0 := fun i ↦ by
    have hi := congrFun hv (Sum.inl i)
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.zero_apply] at hi
    have hrow : ∑ x : Fin L, ∑ y : Fin 3,
        disjointRepairParityMatrix L 2 4 B (Sum.inl i) (x, y) * v (x, y) =
        ∑ x : Fin L, if i = x then v (x, 0) + v (x, 1) + v (x, 2) else 0 :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [Fin.sum_univ_three]; simp only [disjointRepairParityMatrix_inl]; split_ifs <;> ring
    rwa [hrow, Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_univ i))]
      at hi
  have hvec_sum : ∑ i : Fin L, (v (i, 0) • u₁ i + v (i, 1) • u₂ i) = 0 := by
    ext s
    have hs := congrFun hv (Sum.inr s)
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.zero_apply] at hs
    have h0 : (0 : Fin 3) = Fin.castSucc (0 : Fin 2) := rfl
    have h1 : (1 : Fin 3) = Fin.castSucc (1 : Fin 2) := rfl
    have h2 : (2 : Fin 3) = Fin.last 2 := rfl
    have hrow : ∑ i : Fin L, ∑ a : Fin 3, disjointRepairParityMatrix L 2 4 B (Sum.inr s) (i, a) *
        v (i, a) = ∑ i : Fin L, (v (i, 0) * u₁ i s + v (i, 1) * u₂ i s) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Fin.sum_univ_three, h0, h1, h2, disjointRepairParityMatrix_inr_castSucc,
          disjointRepairParityMatrix_inr_castSucc, disjointRepairParityMatrix_inr_last]
        simp only [B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    rw [hrow] at hs
    simpa [Finset.sum_apply] using hs
  let bwt : Fin L → ℕ := fun i ↦ (Finset.univ.filter (fun a : Fin 3 ↦ v (i, a) ≠ 0)).card
  have hbwt_le : ∀ i : Fin L, bwt i ≤ 3 := fun i ↦
    (Finset.card_filter_le _ _).trans (by simp)
  have hbwt_zero_iff : ∀ i : Fin L, bwt i = 0 ↔ v (i, 0) = 0 ∧ v (i, 1) = 0 ∧ v (i, 2) = 0 := by
    intro i
    simp only [bwt, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, not_not]
    exact ⟨fun h0 ↦ ⟨@h0 0 trivial, @h0 1 trivial, @h0 2 trivial⟩,
      fun ⟨h0, h1, h2⟩ x _ ↦ by fin_cases x <;> assumption⟩
  have hbwt_ne_one : ∀ i : Fin L, bwt i ≠ 1 := by
    intro i h1
    rcases Finset.card_eq_one.mp h1 with ⟨a, ha⟩
    have ha_mem : a ∈ Finset.univ.filter (fun x : Fin 3 ↦ v (i, x) ≠ 0) :=
      ha ▸ Finset.mem_singleton_self a
    have ha_ne : v (i, a) ≠ 0 := (Finset.mem_filter.mp ha_mem).2
    have hother : ∀ x : Fin 3, x ≠ a → v (i, x) = 0 := by
      intro x hxa; by_contra hx0
      have hm : x ∈ Finset.univ.filter (fun y : Fin 3 ↦ v (i, y) ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx0⟩
      rw [ha, Finset.mem_singleton] at hm; exact hxa hm
    have hs := hsum_blk i
    fin_cases a
    · rw [hother 1 (by decide), hother 2 (by decide), add_zero, add_zero] at hs; exact ha_ne hs
    · rw [hother 0 (by decide), hother 2 (by decide), zero_add, add_zero] at hs; exact ha_ne hs
    · rw [hother 0 (by decide), hother 1 (by decide), zero_add, zero_add] at hs; exact ha_ne hs
  have hnorm_eq : hammingNorm v = ∑ i : Fin L, bwt i := by
    rw [← card_wordSupport]
    have hsupp : wordSupport v = Finset.univ.filter (fun p : Fin L × Fin 3 ↦ v p ≠ 0) := by
      ext p; simp [mem_wordSupport]
    rw [hsupp, Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.card_filter _ _).symm
  let active : Finset (Fin L) := Finset.univ.filter (fun i ↦ bwt i ≠ 0)
  have hsum_active : hammingNorm v = ∑ i ∈ active, bwt i := by
    rw [hnorm_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ bwt i ≠ 0)]
    have hrest : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ bwt i ≠ 0), bwt i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ not_not.mp (Finset.mem_filter.mp hi).2
    rw [hrest, add_zero]
  have hvec_active : ∑ i ∈ active, (v (i, 0) • u₁ i + v (i, 1) • u₂ i) = 0 := by
    rw [← hvec_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ bwt i ≠ 0)]
    have hrest : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ bwt i ≠ 0),
        (v (i, 0) • u₁ i + v (i, 1) • u₂ i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have h0 := (hbwt_zero_iff i).mp (not_not.mp (Finset.mem_filter.mp hi).2)
      simp [h0.1, h0.2.1]
    rw [hrest, add_zero]
  have htwo_le : ∀ i ∈ active, 2 ≤ bwt i := fun i hi ↦ by
    have hne0 := (Finset.mem_filter.mp hi).2; have hne1 := hbwt_ne_one i; omega
  have hactive_ne : active.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hv0; ext ⟨i, a⟩
    have hi0 : bwt i = 0 := by
      by_contra hne0
      have hm : i ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne0⟩
      rw [hempty] at hm; exact Finset.notMem_empty i hm
    rcases (hbwt_zero_iff i).mp hi0 with ⟨h0, h1, h2⟩
    fin_cases a <;> assumption
  by_cases hcard4 : 4 ≤ active.card
  · rw [hsum_active]
    have hle : ∑ _i ∈ active, 2 ≤ ∑ i ∈ active, bwt i := Finset.sum_le_sum htwo_le
    rw [Finset.sum_const, smul_eq_mul] at hle; omega
  · have hcard_le3 : active.card ≤ 3 := by omega
    have hcard_pos : 1 ≤ active.card := Finset.card_pos.mpr hactive_ne
    interval_cases hcard : active.card
    · rcases Finset.card_eq_one.mp hcard with ⟨i, hi_eq⟩
      rw [hi_eq, Finset.sum_singleton] at hvec_active
      rcases pair_linearCombination_eq_zero_of_finrank_eq_two (hC1 i) hvec_active with ⟨hv0', hv1'⟩
      have hv2' : v (i, 2) = 0 := by simpa [hv0', hv1'] using hsum_blk i
      have hi_mem : i ∈ active := hi_eq ▸ Finset.mem_singleton_self i
      exact absurd ((hbwt_zero_iff i).mpr ⟨hv0', hv1', hv2'⟩) (Finset.mem_filter.mp hi_mem).2
    · rcases Finset.card_eq_two.mp hcard with ⟨i, j, hij, hij_eq⟩
      rw [hij_eq, Finset.sum_pair hij, ← add_assoc] at hvec_active
      rcases block_pair_eq_zero_of_raw_c1_c2 hC1 hC2 hij hvec_active with ⟨hv0', hv1', _, _⟩
      have hv2' : v (i, 2) = 0 := by simpa [hv0', hv1'] using hsum_blk i
      have hi_mem : i ∈ active := hij_eq ▸ Finset.mem_insert_self i {j}
      exact absurd ((hbwt_zero_iff i).mpr ⟨hv0', hv1', hv2'⟩) (Finset.mem_filter.mp hi_mem).2
    · by_cases h3 : ∃ i ∈ active, bwt i = 3
      · rcases h3 with ⟨k, hk_act, hk3⟩
        rw [hsum_active, ← Finset.add_sum_erase active bwt hk_act, hk3]
        have herase_card : (active.erase k).card = 2 := by
          rw [Finset.card_erase_of_mem hk_act, hcard]
        have hle : ∑ _i ∈ active.erase k, 2 ≤ ∑ i ∈ active.erase k, bwt i :=
          Finset.sum_le_sum fun i hi ↦ htwo_le i (Finset.mem_of_mem_erase hi)
        rw [Finset.sum_const, herase_card, smul_eq_mul] at hle; omega
      · push Not at h3
        let iso := active.orderIsoOfFin hcard
        have hsum3 : ∑ i ∈ active, (v (i, 0) • u₁ i + v (i, 1) • u₂ i) =
            (v ((iso 0).1, 0) • u₁ (iso 0).1 + v ((iso 0).1, 1) • u₂ (iso 0).1) +
            (v ((iso 1).1, 0) • u₁ (iso 1).1 + v ((iso 1).1, 1) • u₂ (iso 1).1) +
            (v ((iso 2).1, 0) • u₁ (iso 2).1 + v ((iso 2).1, 1) • u₂ (iso 2).1) := by
          rw [← Finset.sum_coe_sort active, ← Equiv.sum_comp iso.toEquiv, Fin.sum_univ_three]
          rfl
        have hfac : ∀ r : Fin 3, ∃ (a : Fin 3) (c : F), c ≠ 0 ∧
            v ((iso r).1, 0) • u₁ (iso r).1 + v ((iso r).1, 1) • u₂ (iso r).1 =
              c • blockTripleVec u₁ u₂ a (iso r).1 := by
          intro r
          have hr_mem : (iso r).1 ∈ active := (iso r).2
          have hr_ne : v ((iso r).1, 0) ≠ 0 ∨ v ((iso r).1, 1) ≠ 0 ∨ v ((iso r).1, 2) ≠ 0 := by
            by_contra hall0; push Not at hall0
            exact (Finset.mem_filter.mp hr_mem).2
              ((hbwt_zero_iff (iso r).1).mpr ⟨hall0.1, hall0.2.1, hall0.2.2⟩)
          have hr_le2 : v ((iso r).1, 0) = 0 ∨ v ((iso r).1, 1) = 0 ∨ v ((iso r).1, 2) = 0 := by
            by_contra hnone; push Not at hnone
            have hsub : (Finset.univ : Finset (Fin 3)) ⊆
                Finset.univ.filter (fun a : Fin 3 ↦ v ((iso r).1, a) ≠ 0) := by
              intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, by fin_cases a <;> tauto⟩
            have hge : 3 ≤ bwt (iso r).1 := by
              simpa [bwt] using Finset.card_le_card hsub
            have hb3 := hbwt_le (iso r).1
            exact h3 (iso r).1 hr_mem (by omega)
          exact block_triple_factor_of_weight_eq_two u₁ u₂ (hsum_blk (iso r).1) hr_ne hr_le2 _
        obtain ⟨a₀, c₀, hc₀, hf₀⟩ := hfac 0
        obtain ⟨a₁, c₁, hc₁, hf₁⟩ := hfac 1
        obtain ⟨a₂, c₂, hc₂, hf₂⟩ := hfac 2
        rw [hsum3, hf₀, hf₁, hf₂] at hvec_active
        have h01 : (iso 0).1 < (iso 1).1 := iso.strictMono (by decide)
        have h12 : (iso 1).1 < (iso 2).1 := iso.strictMono (by decide)
        exact False.elim (hc₀ (triple_linearCombination_eq_zero_of_finrank_eq_three
          (hC3 _ _ _ h01 h12 a₀ a₁ a₂) hvec_active).1)

private lemma isLRCWithDisjointRepairGroups_of_c1_c2_c3
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {L : ℕ}
    (hL : 3 ≤ L) (hq : Fintype.card F + 4 < 3 * L) {u₁ u₂ : Fin L → Fin 4 → F}
    (h : (∀ i : Fin L,
        Module.finrank F (Submodule.span F ({u₁ i, u₂ i} : Set (Fin 4 → F))) = 2) ∧
      (∀ i j : Fin L, i < j →
        Submodule.span F ({u₁ i, u₂ i} : Set (Fin 4 → F)) ⊓
          Submodule.span F ({u₁ j, u₂ j} : Set (Fin 4 → F)) = ⊥) ∧
      (∀ i j t : Fin L, i < j → j < t → ∀ a b c : Fin 3,
        Module.finrank F (Submodule.span F
          ({blockTripleVec u₁ u₂ a i, blockTripleVec u₁ u₂ b j,
            blockTripleVec u₁ u₂ c t} : Set (Fin 4 → F))) = 3)) :
    IsLRCWithDisjointRepairGroups
      (disjointRepairParityMatrixFin L 2 4 (fun t ↦ ![u₁ t, u₂ t])).checkedBy
      (3 * L) (2 * L - 4) 7 2 := by
  let H := disjointRepairParityMatrixFin L 2 4 (fun t ↦ ![u₁ t, u₂ t])
  let C : LinearCode F (Fin (L * 3)) := H.checkedBy
  have hcard : Fintype.card (Fin (L * 3)) = 3 * L := by rw [Fintype.card_fin]; ring
  have hdim_ge : 2 * L - 4 ≤ Module.finrank F C := by
    have hdim : Module.finrank F C = Fintype.card (Fin (L * 3)) - H.rank :=
      Matrix.finrank_checkedBy H
    rw [hcard] at hdim
    have hrank : H.rank ≤ L + 4 := by
      simpa [Fintype.card_fin] using Matrix.rank_le_card_height H
    omega
  have hC_ne : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim_ge; omega
  have hdisj : HasDisjointRepairGroups C 2 :=
    hasDisjointRepairGroups_checkedBy_disjointRepairParityMatrixFin L 2 4 (fun t ↦ ![u₁ t, u₂ t])
  have hdisj_loc : HasDisjointLocalRepairGroups C 2 :=
    (hasDisjointLocalRepairGroups_iff_hasDisjointRepairGroups C 2).mpr hdisj
  have hcoord : HasCoordinateRepairGroups C 2 :=
    (hasCoordinateRepairGroups_iff_hasBoundedLocality C 2).mpr
      hdisj.isLocallyRepairable.hasBoundedLocality
  have hd_ge7 : 7 ≤ (C : Set (Fin (L * 3) → F)).hammingMinDist := by
    obtain ⟨w, hw, hw0, hdist⟩ := Set.exists_hammingNorm_eq_hammingMinDist
      (E := C.toAddSubgroup) (by intro hbot; exact hC_ne (Submodule.toAddSubgroup_injective hbot))
    exact hdist ▸ seven_le_hammingNorm_of_c1_c2_c3 h hw hw0
  have hbound := hammingMinDist_add_finrank_add_ceil_le_of_hasBoundedLocality (by omega)
    (by decide : 1 ≤ 2) hdisj.isLocallyRepairable.hasBoundedLocality
  rw [hcard] at hbound
  have hdim_eq : Module.finrank F C = 2 * L - 4 := by
    by_contra hne_dim
    have hk_ge : 2 * L - 3 ≤ Module.finrank F C := by omega
    have hceil_ge : L - 1 ≤ ⌈(Module.finrank F C : ℚ) / ((2 : ℕ) : ℚ)⌉₊ := by
      rw [ceil_rat_div_eq _ (by decide)]; omega
    omega
  have hd_eq7 : (C : Set (Fin (L * 3) → F)).hammingMinDist = 7 := by
    have hLRC : IsLRCWithParameters C (3 * L) (2 * L - 4)
        (C : Set (Fin (L * 3) → F)).hammingMinDist 2 :=
      isLRCWithParameters_iff.mpr ⟨hC_ne, hcard, hdim_eq, rfl, by decide, hcoord⟩
    have hd_le7 := cor_min_dist_le_seven (L := L) hLRC rfl rfl hq (by omega)
    omega
  exact isLRCWithDisjointRepairGroups_iff.mpr
    ⟨isLRCWithParameters_iff.mpr ⟨hC_ne, hcard, hdim_eq, hd_eq7, by decide, hcoord⟩, hdisj_loc⟩

/-! ### 2. The Finite Field $\mathbb{F}_4$ and Example 1 -/

/-- The irreducible polynomial `X^2 + X + 1` over `ZMod 2` defining `FieldFour`. -/
noncomputable def fieldFourPoly : (ZMod 2)[X] :=
  X ^ 2 + X + 1

/-- Definitional expansion of `fieldFourPoly`. -/
theorem fieldFourPoly_def : fieldFourPoly = X ^ 2 + X + 1 := by
  rfl

/-- The polynomial `fieldFourPoly` has degree `2`. -/
theorem natDegree_fieldFourPoly : fieldFourPoly.natDegree = 2 := by
  rw [fieldFourPoly_def]
  compute_degree!

/-- The polynomial `fieldFourPoly` is monic. -/
theorem monic_fieldFourPoly : fieldFourPoly.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_fieldFourPoly, fieldFourPoly_def]
  simp [coeff_X, coeff_one]

/-- The polynomial `X^2 + X + 1` is irreducible over `ZMod 2`. -/
theorem irreducible_fieldFourPoly : Irreducible fieldFourPoly := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_fieldFourPoly]
    decide
  · intro x
    have hx : x = 0 ∨ x = 1 := by
      revert x
      decide
    rcases hx with rfl | rfl
    · simp [fieldFourPoly_def, Polynomial.IsRoot]
    · simp only [fieldFourPoly_def, Polynomial.IsRoot]
      rw [eval_add, eval_add, eval_pow, eval_X, eval_one]
      decide

instance instFactIrreducibleFieldFourPoly : Fact (Irreducible fieldFourPoly) :=
  ⟨irreducible_fieldFourPoly⟩

/-- The finite field $\mathbb{F}_4 = \mathbb{F}_2[X] / (X^2 + X + 1)$ of four elements. -/
abbrev FieldFour : Type :=
  AdjoinRoot fieldFourPoly

noncomputable instance instFintypeFieldFour : Fintype FieldFour :=
  Fintype.ofEquiv (Fin fieldFourPoly.natDegree → ZMod 2)
    (AdjoinRoot.powerBasisAux' monic_fieldFourPoly).equivFun.symm.toEquiv

noncomputable instance instDecidableEqFieldFour : DecidableEq FieldFour :=
  (AdjoinRoot.powerBasisAux' monic_fieldFourPoly).equivFun.toEquiv.decidableEq

/-- The field `FieldFour` has cardinality `4`. -/
@[simp]
theorem card_fieldFour : Fintype.card FieldFour = 4 := by
  rw [Fintype.card_congr (AdjoinRoot.powerBasisAux' monic_fieldFourPoly).equivFun.toEquiv,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, natDegree_fieldFourPoly]
  norm_num

/-- The primitive root $\gamma \in \mathbb{F}_4$ of $X^2 + X + 1 = 0$. -/
noncomputable def gamma4 : FieldFour :=
  AdjoinRoot.root fieldFourPoly

/-- Definitional characterization of `gamma4`. -/
theorem gamma4_def : gamma4 = AdjoinRoot.root fieldFourPoly := by
  rfl

/-- The generator `gamma4` satisfies `gamma4 ^ 2 + gamma4 + 1 = 0` in `FieldFour`. -/
theorem gamma4_sq_add_gamma4_add_one : gamma4 ^ 2 + gamma4 + 1 = 0 := by
  have h1 : Polynomial.eval₂ (AdjoinRoot.of fieldFourPoly) gamma4 fieldFourPoly = 0 := by
    rw [gamma4_def]
    exact AdjoinRoot.eval₂_root fieldFourPoly
  have h2 := congrArg (Polynomial.eval₂ (AdjoinRoot.of fieldFourPoly) gamma4) fieldFourPoly_def
  rw [h1, eval₂_add, eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at h2
  exact h2.symm

private structure F4Rep where
  a : ZMod 2
  b : ZMod 2
  deriving DecidableEq

private instance instFintypeF4Rep : Fintype F4Rep :=
  Fintype.ofEquiv (ZMod 2 × ZMod 2)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun x ↦ (x.a, x.b)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private instance instZeroF4Rep : Zero F4Rep := ⟨⟨0, 0⟩⟩
private instance instOneF4Rep : One F4Rep := ⟨⟨1, 0⟩⟩
private instance instAddF4Rep : Add F4Rep := ⟨fun x y ↦ ⟨x.a + y.a, x.b + y.b⟩⟩
private instance instNegF4Rep : Neg F4Rep := ⟨fun x ↦ ⟨-x.a, -x.b⟩⟩
private instance instSubF4Rep : Sub F4Rep := ⟨fun x y ↦ ⟨x.a - y.a, x.b - y.b⟩⟩
private instance instMulF4Rep : Mul F4Rep :=
  ⟨fun x y ↦ ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩⟩

private instance instCommRingF4Rep : CommRing F4Rep where
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  sub := (· - ·)
  mul := (· * ·)
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  nsmul_zero := fun _ ↦ rfl
  nsmul_succ := fun _ _ ↦ rfl
  zsmul_zero' := fun _ ↦ rfl
  zsmul_succ' := fun _ _ ↦ rfl
  zsmul_neg' := fun _ _ ↦ rfl
  neg_add_cancel := by decide
  add_comm := by decide
  sub_eq_add_neg := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  zero_mul := by decide
  mul_zero := by decide
  left_distrib := by decide
  right_distrib := by decide
  mul_comm := by decide

private lemma f4Rep_zero_a : (0 : F4Rep).a = 0 := rfl
private lemma f4Rep_zero_b : (0 : F4Rep).b = 0 := rfl
private lemma f4Rep_one_a : (1 : F4Rep).a = 1 := rfl
private lemma f4Rep_one_b : (1 : F4Rep).b = 0 := rfl
private lemma f4Rep_add_a (x y : F4Rep) : (x + y).a = x.a + y.a := rfl
private lemma f4Rep_add_b (x y : F4Rep) : (x + y).b = x.b + y.b := rfl
private lemma f4Rep_mul_a (x y : F4Rep) : (x * y).a = x.a * y.a + x.b * y.b := rfl
private lemma f4Rep_mul_b (x y : F4Rep) :
    (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl

private noncomputable def f4RepToFieldFour : F4Rep →+* FieldFour where
  toFun x := algebraMap (ZMod 2) FieldFour x.a + algebraMap (ZMod 2) FieldFour x.b * gamma4
  map_one' := by simp [f4Rep_one_a, f4Rep_one_b]
  map_zero' := by simp [f4Rep_zero_a, f4Rep_zero_b]
  map_add' x y := by
    simp only [f4Rep_add_a, f4Rep_add_b, map_add]
    ring
  map_mul' x y := by
    have hchar : (2 : FieldFour) = 0 :=
      two_eq_zero_of_natCard_eq_four (Nat.card_eq_fintype_card.trans card_fieldFour)
    have hγ := gamma4_sq_add_gamma4_add_one
    have hsq : gamma4 ^ 2 = 1 + gamma4 := by
      linear_combination hγ - (1 + gamma4) * hchar
    simp only [f4Rep_mul_a, f4Rep_mul_b, map_add, map_mul]
    calc
      (algebraMap (ZMod 2) FieldFour x.a * algebraMap (ZMod 2) FieldFour y.a +
          algebraMap (ZMod 2) FieldFour x.b * algebraMap (ZMod 2) FieldFour y.b) +
        (algebraMap (ZMod 2) FieldFour x.a * algebraMap (ZMod 2) FieldFour y.b +
          algebraMap (ZMod 2) FieldFour x.b * algebraMap (ZMod 2) FieldFour y.a +
          algebraMap (ZMod 2) FieldFour x.b * algebraMap (ZMod 2) FieldFour y.b) * gamma4
        = (algebraMap (ZMod 2) FieldFour x.a * algebraMap (ZMod 2) FieldFour y.a +
            (algebraMap (ZMod 2) FieldFour x.a * algebraMap (ZMod 2) FieldFour y.b +
              algebraMap (ZMod 2) FieldFour x.b * algebraMap (ZMod 2) FieldFour y.a) * gamma4 +
            algebraMap (ZMod 2) FieldFour x.b * algebraMap (ZMod 2) FieldFour y.b *
              (1 + gamma4)) := by ring
      _ = (algebraMap (ZMod 2) FieldFour x.a + algebraMap (ZMod 2) FieldFour x.b * gamma4) *
            (algebraMap (ZMod 2) FieldFour y.a + algebraMap (ZMod 2) FieldFour y.b * gamma4) := by
        rw [← hsq]
        ring

private lemma f4RepToFieldFour_zero : f4RepToFieldFour ⟨0, 0⟩ = 0 := by
  simp [f4RepToFieldFour]

private lemma f4RepToFieldFour_one : f4RepToFieldFour ⟨1, 0⟩ = 1 := by
  simp [f4RepToFieldFour]

private lemma f4RepToFieldFour_gamma : f4RepToFieldFour ⟨0, 1⟩ = gamma4 := by
  simp [f4RepToFieldFour]

private lemma f4RepToFieldFour_gamma_sq : f4RepToFieldFour ⟨1, 1⟩ = gamma4 ^ 2 := by
  have hchar : (2 : FieldFour) = 0 :=
    two_eq_zero_of_natCard_eq_four (Nat.card_eq_fintype_card.trans card_fieldFour)
  have hγ := gamma4_sq_add_gamma4_add_one
  change algebraMap (ZMod 2) FieldFour 1 + algebraMap (ZMod 2) FieldFour 1 * gamma4 = gamma4 ^ 2
  simp only [map_one, one_mul]
  linear_combination -hγ + (1 + gamma4) * hchar

private lemma f4RepToFieldFour_injective : Function.Injective f4RepToFieldFour := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨xa, xb⟩ hz
  have hγ0 : gamma4 ≠ 0 := by
    intro h0
    have h := gamma4_sq_add_gamma4_add_one
    rw [h0] at h
    norm_num at h
  have hcases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases hcases xa with rfl | rfl <;> rcases hcases xb with rfl | rfl
  · rfl
  · rw [f4RepToFieldFour_gamma] at hz
    exact False.elim (hγ0 hz)
  · rw [f4RepToFieldFour_one] at hz
    exact False.elim (one_ne_zero hz)
  · rw [f4RepToFieldFour_gamma_sq] at hz
    exact False.elim (pow_ne_zero 2 hγ0 hz)

/-- First column-block vectors $\boldsymbol{u}_1^{(1)}, \boldsymbol{u}_1^{(2)},
\boldsymbol{u}_1^{(3)} \in \mathbb{F}_4^4$ for Example 1. -/
noncomputable def example1_u₁ : Fin 3 → Fin 4 → FieldFour :=
  ![![1, 0, 0, 0],
    ![0, 1, 0, 0],
    ![0, 0, gamma4, 0]]

/-- Definitional expansion of `example1_u₁`. -/
theorem example1_u₁_def :
    example1_u₁ =
      ![![1, 0, 0, 0],
        ![0, 1, 0, 0],
        ![0, 0, gamma4, 0]] := by
  rfl

/-- Second column-block vectors $\boldsymbol{u}_2^{(1)}, \boldsymbol{u}_2^{(2)},
\boldsymbol{u}_2^{(3)} \in \mathbb{F}_4^4$ for Example 1. -/
noncomputable def example1_u₂ : Fin 3 → Fin 4 → FieldFour :=
  ![![gamma4 ^ 2, gamma4, 0, gamma4],
    ![gamma4 ^ 2, 0, 1, gamma4],
    ![gamma4 ^ 2, 0, gamma4 ^ 2, gamma4 ^ 2]]

/-- Definitional expansion of `example1_u₂`. -/
theorem example1_u₂_def :
    example1_u₂ =
      ![![gamma4 ^ 2, gamma4, 0, gamma4],
        ![gamma4 ^ 2, 0, 1, gamma4],
        ![gamma4 ^ 2, 0, gamma4 ^ 2, gamma4 ^ 2]] := by
  rfl

private def example1_u₁_rep : Fin 3 → Fin 4 → F4Rep :=
  ![![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
    ![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
    ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩]]

private def example1_u₂_rep : Fin 3 → Fin 4 → F4Rep :=
  ![![⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩],
    ![⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩],
    ![⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩]]

private lemma example1_checkC1C2C3 : checkC1C2C3 example1_u₁_rep example1_u₂_rep = true := by
  decide

private lemma example1_c1_c2_c3_raw :
    (∀ i : Fin 3,
      Module.finrank FieldFour
        (Submodule.span FieldFour ({example1_u₁ i, example1_u₂ i} : Set (Fin 4 → FieldFour))) =
        2) ∧
      (∀ i j : Fin 3, i < j →
        Submodule.span FieldFour ({example1_u₁ i, example1_u₂ i} : Set (Fin 4 → FieldFour)) ⊓
          Submodule.span FieldFour ({example1_u₁ j, example1_u₂ j} : Set (Fin 4 → FieldFour)) =
          ⊥) ∧
      (∀ i j t : Fin 3, i < j → j < t → ∀ a b c : Fin 3,
        Module.finrank FieldFour (Submodule.span FieldFour
          ({blockTripleVec example1_u₁ example1_u₂ a i,
            blockTripleVec example1_u₁ example1_u₂ b j,
            blockTripleVec example1_u₁ example1_u₂ c t} : Set (Fin 4 → FieldFour))) = 3) := by
  refine c1_c2_c3_of_checkC1C2C3 f4RepToFieldFour f4RepToFieldFour_injective
    ?_ ?_ example1_checkC1C2C3
  · intro i
    ext s
    fin_cases i <;> fin_cases s <;>
      simp [example1_u₁_def, example1_u₁_rep, f4RepToFieldFour_zero, f4RepToFieldFour_one,
        f4RepToFieldFour_gamma]
  · intro i
    ext s
    fin_cases i <;> fin_cases s <;>
      simp [example1_u₂_def, example1_u₂_rep, f4RepToFieldFour_zero, f4RepToFieldFour_one,
        f4RepToFieldFour_gamma, f4RepToFieldFour_gamma_sq]

/-- The $7 \times 9$ parity-check matrix $H_1$ over $\mathbb{F}_4$ for Example 1. -/
noncomputable def example1_parityCheckMatrix : Matrix (Fin 7) (Fin 9) FieldFour :=
  !![1, 1, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 1, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 1, 1;
     1, gamma4 ^ 2, 0, 0, gamma4 ^ 2, 0, 0, gamma4 ^ 2, 0;
     0, gamma4, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, gamma4, gamma4 ^ 2, 0;
     0, gamma4, 0, 0, gamma4, 0, 0, gamma4 ^ 2, 0]

/-- Definitional expansion of `example1_parityCheckMatrix`. -/
theorem example1_parityCheckMatrix_def :
    example1_parityCheckMatrix =
      !![1, 1, 1, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 1, 1, 1, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 1, 1, 1;
         1, gamma4 ^ 2, 0, 0, gamma4 ^ 2, 0, 0, gamma4 ^ 2, 0;
         0, gamma4, 0, 1, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 1, 0, gamma4, gamma4 ^ 2, 0;
         0, gamma4, 0, 0, gamma4, 0, 0, gamma4 ^ 2, 0] := by
  rfl

private def example1_parityCheckMatrix_rep : Matrix (Fin 7) (Fin 9) F4Rep :=
  !![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
     ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
     ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
     ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩;
     ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
     ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩;
     ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩]

private lemma example1_checkMatrixEntries :
    checkParityMatrixEntries example1_parityCheckMatrix_rep example1_u₁_rep example1_u₂_rep =
      true := by
  decide

private lemma example1_parityCheckMatrix_eq_disjointRepairParityMatrixFin :
    example1_parityCheckMatrix =
      disjointRepairParityMatrixFin 3 2 4 (fun t ↦ ![example1_u₁ t, example1_u₂ t]) := by
  refine eq_disjointRepairParityMatrixFin_of_check f4RepToFieldFour ?_ ?_ ?_
    example1_checkMatrixEntries
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [example1_parityCheckMatrix_def, example1_parityCheckMatrix_rep,
        f4RepToFieldFour_zero, f4RepToFieldFour_one, f4RepToFieldFour_gamma,
        f4RepToFieldFour_gamma_sq]
  · intro t
    ext s
    fin_cases t <;> fin_cases s <;>
      simp [example1_u₁_def, example1_u₁_rep, f4RepToFieldFour_zero, f4RepToFieldFour_one,
        f4RepToFieldFour_gamma]
  · intro t
    ext s
    fin_cases t <;> fin_cases s <;>
      simp [example1_u₂_def, example1_u₂_rep, f4RepToFieldFour_zero, f4RepToFieldFour_one,
        f4RepToFieldFour_gamma, f4RepToFieldFour_gamma_sq]

/-- The $(9, 2, 7, 2)_4$ linear code checked by $H_1$ in Example 1. -/
noncomputable def example1_code : LinearCode FieldFour (Fin 9) :=
  example1_parityCheckMatrix.checkedBy

/-- Definitional characterization of `example1_code`. -/
theorem example1_code_def : example1_code = example1_parityCheckMatrix.checkedBy := by
  rfl

/-- The code `example1_code` over `FieldFour` is a `(9, 2, 7, 2)_4` locally repairable code with
disjoint local repair groups. -/
theorem example1_params : IsLRCWithDisjointRepairGroups example1_code 9 2 7 2 := by
  rw [example1_code_def, example1_parityCheckMatrix_eq_disjointRepairParityMatrixFin]
  exact isLRCWithDisjointRepairGroups_of_c1_c2_c3 (L := 3) (by decide)
    (by rw [card_fieldFour]; decide) example1_c1_c2_c3_raw

/-- The code `example1_code` over `FieldFour` is an almost optimal `(9, 2, 7, 2)_4` locally
repairable code. -/
theorem example1_almost_optimal : IsAlmostOptimalLRC example1_code 9 2 7 2 :=
  isAlmostOptimalLRC_of_seven (L := 3) (by decide) example1_params.isLRCWithParameters

/-- Any $(9, 2, d, 2)_4$ locally repairable code over a field of cardinality $4$ has minimum
distance $d \le 7$, establishing optimality of the minimum distance of `example1_code`. -/
theorem example1_best_min_dist {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]
    {C : LinearCode F ι} {d : ℕ} (hq : Fintype.card F = 4)
    (hC : IsLRCWithParameters C 9 2 d 2) :
    d ≤ 7 :=
  cor_min_dist_le_seven (L := 3) hC rfl rfl (by omega) rfl

/-- The $(9, 2, 7, 2)_4$ code `example1_code` attains equality in the dimension upper bound
`k = 2 * n / 3 - ⌈log_q(q + (q - 1) * q * ((2 / 2) * n - 2))⌉` (`2 = 6 - ⌈log_4(88)⌉`) while
strictly falling below the unrounded Wang--Zhang--Lin bound (`2 < 6 - log_4(46)`). -/
theorem example1_attains_dimension_bound :
    IsLRCWithDisjointRepairGroups example1_code 9 2 7 2 ∧
      ((2 : ℤ) = ((2 * 9 / (2 + 1) : ℕ) : ℤ) -
        ⌈Real.logb (Fintype.card FieldFour : ℝ)
          ((Fintype.card FieldFour : ℝ) +
            ((Fintype.card FieldFour : ℝ) - 1) * (Fintype.card FieldFour : ℝ) *
              (((2 : ℝ) / 2) * (9 : ℝ) - (2 : ℝ)))⌉) ∧
      ((2 : ℝ) < (2 : ℝ) * (9 : ℝ) / ((2 : ℝ) + 1) -
        Real.logb (Fintype.card FieldFour : ℝ)
          (1 + ((Fintype.card FieldFour : ℝ) - 1) * ((2 : ℝ) * (9 : ℝ) / 2) +
            ((2 : ℝ) - 1) * (2 : ℝ) * ((Fintype.card FieldFour : ℝ) - 1) *
              ((Fintype.card FieldFour : ℝ) - 2) * (9 : ℝ) / 6)) := by
  refine ⟨example1_params, ?_, ?_⟩
  · rw [card_fieldFour]
    have harg : (4 : ℝ) + ((4 : ℝ) - 1) * (4 : ℝ) * (((2 : ℝ) / 2) * (9 : ℝ) - (2 : ℝ)) = 88 := by
      norm_num
    have hgt : ((4 : ℤ) : ℝ) - 1 < Real.logb 4 88 := by
      have h3 : ((4 : ℤ) : ℝ) - 1 = ((3 : ℕ) : ℝ) := by norm_num
      rw [h3, Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num), Real.rpow_natCast]; norm_num
    have hle : Real.logb 4 88 ≤ ((4 : ℤ) : ℝ) := by
      have h4 : ((4 : ℤ) : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
      rw [h4, Real.logb_le_iff_le_rpow (by norm_num) (by norm_num), Real.rpow_natCast]; norm_num
    have hceil : ⌈Real.logb (4 : ℝ) 88⌉ = 4 := Int.ceil_eq_iff.mpr ⟨hgt, hle⟩
    push_cast; rw [harg, hceil]; norm_num
  · rw [card_fieldFour]
    have hwz : (1 : ℝ) + ((4 : ℝ) - 1) * ((2 : ℝ) * (9 : ℝ) / 2) +
        ((2 : ℝ) - 1) * (2 : ℝ) * ((4 : ℝ) - 1) * ((4 : ℝ) - 2) * (9 : ℝ) / 6 = 46 := by norm_num
    have hlt : Real.logb 4 46 < ((4 : ℕ) : ℝ) := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num), Real.rpow_natCast]; norm_num
    push_cast at hlt ⊢; rw [hwz]; linarith

/-! ### 3. Example 2 over $\mathbb{F}_7$ -/

/-- First column-block vectors $\boldsymbol{u}_1^{(1)}, \dots, \boldsymbol{u}_1^{(6)} \in
\mathbb{F}_7^4$ for Example 2. -/
def example2_u₁ : Fin 6 → Fin 4 → ZMod 7 :=
  ![![0, 2, 0, 2],
    ![6, 4, 4, 0],
    ![5, 5, 6, 0],
    ![2, 2, 2, 0],
    ![5, 2, 3, 3],
    ![4, 0, 6, 6]]

/-- Definitional expansion of `example2_u₁`. -/
theorem example2_u₁_def :
    example2_u₁ =
      ![![0, 2, 0, 2],
        ![6, 4, 4, 0],
        ![5, 5, 6, 0],
        ![2, 2, 2, 0],
        ![5, 2, 3, 3],
        ![4, 0, 6, 6]] := by
  rfl

/-- Second column-block vectors $\boldsymbol{u}_2^{(1)}, \dots, \boldsymbol{u}_2^{(6)} \in
\mathbb{F}_7^4$ for Example 2. -/
def example2_u₂ : Fin 6 → Fin 4 → ZMod 7 :=
  ![![5, 3, 6, 1],
    ![1, 2, 3, 3],
    ![3, 4, 2, 4],
    ![3, 5, 1, 0],
    ![4, 6, 0, 2],
    ![1, 2, 6, 5]]

/-- Definitional expansion of `example2_u₂`. -/
theorem example2_u₂_def :
    example2_u₂ =
      ![![5, 3, 6, 1],
        ![1, 2, 3, 3],
        ![3, 4, 2, 4],
        ![3, 5, 1, 0],
        ![4, 6, 0, 2],
        ![1, 2, 6, 5]] := by
  rfl

private lemma example2_checkC1C2C3 : checkC1C2C3 example2_u₁ example2_u₂ = true := by
  decide

private lemma example2_c1_c2_c3_raw :
    (∀ i : Fin 6,
      Module.finrank (ZMod 7)
        (Submodule.span (ZMod 7) ({example2_u₁ i, example2_u₂ i} : Set (Fin 4 → ZMod 7))) =
        2) ∧
      (∀ i j : Fin 6, i < j →
        Submodule.span (ZMod 7) ({example2_u₁ i, example2_u₂ i} : Set (Fin 4 → ZMod 7)) ⊓
          Submodule.span (ZMod 7) ({example2_u₁ j, example2_u₂ j} : Set (Fin 4 → ZMod 7)) =
          ⊥) ∧
      (∀ i j t : Fin 6, i < j → j < t → ∀ a b c : Fin 3,
        Module.finrank (ZMod 7) (Submodule.span (ZMod 7)
          ({blockTripleVec example2_u₁ example2_u₂ a i,
            blockTripleVec example2_u₁ example2_u₂ b j,
            blockTripleVec example2_u₁ example2_u₂ c t} : Set (Fin 4 → ZMod 7))) = 3) :=
  c1_c2_c3_of_checkC1C2C3 (RingHom.id (ZMod 7)) Function.injective_id (fun _ ↦ rfl) (fun _ ↦ rfl)
    example2_checkC1C2C3

/-- The $10 \times 18$ parity-check matrix $H_2$ over $\mathbb{F}_7$ for Example 2. -/
def example2_parityCheckMatrix : Matrix (Fin 10) (Fin 18) (ZMod 7) :=
  !![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1;
     0, 5, 0, 6, 1, 0, 5, 3, 0, 2, 3, 0, 5, 4, 0, 4, 1, 0;
     2, 3, 0, 4, 2, 0, 5, 4, 0, 2, 5, 0, 2, 6, 0, 0, 2, 0;
     0, 6, 0, 4, 3, 0, 6, 2, 0, 2, 1, 0, 3, 0, 0, 6, 6, 0;
     2, 1, 0, 0, 3, 0, 0, 4, 0, 0, 0, 0, 3, 2, 0, 6, 5, 0]

/-- Definitional expansion of `example2_parityCheckMatrix`. -/
theorem example2_parityCheckMatrix_def :
    example2_parityCheckMatrix =
      !![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1;
         0, 5, 0, 6, 1, 0, 5, 3, 0, 2, 3, 0, 5, 4, 0, 4, 1, 0;
         2, 3, 0, 4, 2, 0, 5, 4, 0, 2, 5, 0, 2, 6, 0, 0, 2, 0;
         0, 6, 0, 4, 3, 0, 6, 2, 0, 2, 1, 0, 3, 0, 0, 6, 6, 0;
         2, 1, 0, 0, 3, 0, 0, 4, 0, 0, 0, 0, 3, 2, 0, 6, 5, 0] := by
  rfl

private lemma example2_checkMatrixEntries :
    checkParityMatrixEntries example2_parityCheckMatrix example2_u₁ example2_u₂ = true := by
  decide

private lemma example2_parityCheckMatrix_eq_disjointRepairParityMatrixFin :
    example2_parityCheckMatrix =
      disjointRepairParityMatrixFin 6 2 4 (fun t ↦ ![example2_u₁ t, example2_u₂ t]) :=
  eq_disjointRepairParityMatrixFin_of_check (RingHom.id (ZMod 7))
    (by ext; rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) example2_checkMatrixEntries

/-- The $(18, 8, 7, 2)_7$ linear code checked by $H_2$ in Example 2. -/
def example2_code : LinearCode (ZMod 7) (Fin 18) :=
  example2_parityCheckMatrix.checkedBy

/-- Definitional characterization of `example2_code`. -/
theorem example2_code_def : example2_code = example2_parityCheckMatrix.checkedBy := by
  rfl

/-- The code `example2_code` over `ZMod 7` is an `(18, 8, 7, 2)_7` locally repairable code with
disjoint local repair groups. -/
theorem example2_params : IsLRCWithDisjointRepairGroups example2_code 18 8 7 2 := by
  rw [example2_code_def, example2_parityCheckMatrix_eq_disjointRepairParityMatrixFin]
  exact isLRCWithDisjointRepairGroups_of_c1_c2_c3 (L := 6) (by decide)
    (by rw [ZMod.card]; decide) example2_c1_c2_c3_raw

/-- The code `example2_code` over `ZMod 7` is an almost optimal `(18, 8, 7, 2)_7` locally
repairable code. -/
theorem example2_almost_optimal : IsAlmostOptimalLRC example2_code 18 8 7 2 :=
  isAlmostOptimalLRC_of_seven (L := 6) (by decide) example2_params.isLRCWithParameters

/-- Any $(18, 8, d, 2)_7$ locally repairable code over a field of cardinality $7$ has minimum
distance $d \le 7$, establishing optimality of the minimum distance of `example2_code`. -/
theorem example2_best_min_dist {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]
    {C : LinearCode F ι} {d : ℕ} (hq : Fintype.card F = 7)
    (hC : IsLRCWithParameters C 18 8 d 2) :
    d ≤ 7 :=
  cor_min_dist_le_seven (L := 6) hC rfl rfl (by omega) rfl

end Papers.arxiv_2207_02994
