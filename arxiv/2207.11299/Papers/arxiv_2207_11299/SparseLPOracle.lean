module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Dai, Lek-Heng Lim, "Rank-constrained
   Hyperbolic Programming", arXiv:2207.11299, https://arxiv.org/abs/2207.11299. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction.Turing
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Papers.arxiv_2207_11299.SparseLPComplexity

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Data.List.GetD

/-!
# Oracle Polynomial-Time Decision for Fixed-Sparsity Linear Programming (Theorem 3.1)

This module formalizes the polynomial-time Turing reduction of fixed-sparsity linear programming
to standard linear programming (`Cslib.Complexity.PolyTimeTuringReducible` and
`Cslib.Complexity.PWithOracle`) from Section 3, Theorem 3.1 (`thm:lp:complexity`) of Zhen Dai and
Lek-Heng Lim, *"Rank-constrained Hyperbolic Programming"* (`arXiv:2207.11299`), under standard
Lean axioms.

Given any fixed sparsity constant `κ : ℕ`, a rational sparsity-constrained LP threshold instance
`(rows, b, c, γ)` with `n = c.length` variables is reduced in polynomial time to at most
`∑_{j ≤ κ} n^j` standard LP threshold queries (one per column tuple in `sparseKeepLists n κ`),
using `Cslib.Complexity.computableInPolyTimeWithOracle_map_mem`.

## Main declarations

- `Papers.arxiv_2207_11299.RatLPInstance`, `Papers.arxiv_2207_11299.encRatLPInstance`,
  `Papers.arxiv_2207_11299.ratLPThresholdSet`,
  `Papers.arxiv_2207_11299.ratSparseLPThresholdSet`,
  `Papers.arxiv_2207_11299.sparseKeepLists`,
  `Papers.arxiv_2207_11299.ratSubLPInstance`,
  `Papers.arxiv_2207_11299.mem_ratSparseLPThresholdSet_iff_exists_sparseKeepLists`,
  `Papers.arxiv_2207_11299.ratSparseLPThresholdSet_mem_PWithOracle`,
  `Papers.arxiv_2207_11299.polyTimeTuringReducible_ratSparseLP_ratLP`.

## Source correspondence

- `main.tex`, Section 3, Theorem 3.1 (`thm:lp:complexity`):
  `ratSparseLPThresholdSet_mem_PWithOracle`, `polyTimeTuringReducible_ratSparseLP_ratLP`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2207_11299

open Turing.MultiTapeTM ComputableInPolyTime

/-- Rational linear program threshold instance `(rows, b, c, γ)`:
`m = b.length` equality constraints with matrix `A_{r, j} = (rows.getD r []).getD j 0`,
`n = c.length` primal variables, right-hand side `b`, objective `c`, and threshold `γ`. -/
@[ext]
structure RatLPInstance where
  /-- Matrix rows `A : List (List ℚ)`. -/
  rows : List (List ℚ)
  /-- Right-hand side `b : List ℚ`. -/
  b : List ℚ
  /-- Objective vector `c : List ℚ`. -/
  c : List ℚ
  /-- Objective threshold `γ : ℚ`. -/
  γ : ℚ
  deriving DecidableEq, Repr

/-- Canonical binary encoding of `RatLPInstance` via `CslibFrontier`'s `enc_structure`. -/
enc_structure encRatLPInstance : RatLPInstance where
  rows : (encList (encList encRat)),
  b : (encList encRat),
  c : (encList encRat),
  γ : encRat

attribute [local fun_prop] encRatLPInstance_rows_polyTime encRatLPInstance_b_polyTime
  encRatLPInstance_c_polyTime encRatLPInstance_γ_polyTime encRatLPInstance_mk_polyTime

/-- Matrix associated to `I : RatLPInstance` over `ℝ`. -/
def RatLPInstance.matrix (I : RatLPInstance) : Matrix (Fin I.b.length) (Fin I.c.length) ℝ :=
  Matrix.of fun r j ↦ (((I.rows.getD r.1 []).getD j.1 0 : ℚ) : ℝ)

/-- Right-hand side vector associated to `I : RatLPInstance` over `ℝ`. -/
def RatLPInstance.rhs (I : RatLPInstance) : Fin I.b.length → ℝ :=
  fun r ↦ ((I.b[r.1] : ℚ) : ℝ)

/-- Objective vector associated to `I : RatLPInstance` over `ℝ`. -/
def RatLPInstance.cost (I : RatLPInstance) : Fin I.c.length → ℝ :=
  fun j ↦ ((I.c[j.1] : ℚ) : ℝ)

/-- Standard-form LP threshold decision language: instances admitting `x ≥ 0` with `A x = b` and
`cᵀ x ≤ γ`. -/
def ratLPThresholdSet : Set RatLPInstance :=
  {I | ∃ x : Fin I.c.length → ℝ, IsStdLPFeasible I.matrix I.rhs x ∧ I.cost ⬝ᵥ x ≤ (I.γ : ℝ)}

/-- Sparsity-constrained LP threshold decision language at fixed constant `κ`: instances admitting
`x ≥ 0` with `A x = b`, `vecCard x ≤ κ`, and `cᵀ x ≤ γ`. -/
def ratSparseLPThresholdSet (κ : ℕ) : Set RatLPInstance :=
  {I | ∃ x : Fin I.c.length → ℝ,
    IsSparseLPFeasible I.matrix I.rhs κ x ∧ I.cost ⬝ᵥ x ≤ (I.γ : ℝ)}

/-- All column-index lists of length at most `κ` with entries in `0, …, n - 1`. -/
def sparseKeepLists (n : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | κ + 1 => [] :: (List.range n).flatMap fun i ↦ (sparseKeepLists n κ).map fun t ↦ i :: t

/-- Subproblem LP obtained from `I` by retaining the columns listed in `cols`. -/
def ratSubLPInstance (I : RatLPInstance) (cols : List ℕ) : RatLPInstance :=
  ⟨I.rows.map fun row ↦ cols.map fun j ↦ row.getD j 0,
   I.b,
   cols.map fun j ↦ I.c.getD j 0,
   I.γ⟩

private lemma mem_sparseKeepLists_bounds {n : ℕ} :
    ∀ {κ : ℕ} {cols : List ℕ}, cols ∈ sparseKeepLists n κ →
      cols.length ≤ κ ∧ ∀ j ∈ cols, j < n
  | 0, cols, h => by
    simp only [sparseKeepLists, List.mem_singleton] at h
    subst h; simp
  | κ + 1, cols, h => by
    simp only [sparseKeepLists, List.mem_cons, List.mem_flatMap, List.mem_range,
      List.mem_map] at h
    rcases h with rfl | ⟨i, hi, t, ht, rfl⟩
    · simp
    · obtain ⟨hlen, hmem⟩ := mem_sparseKeepLists_bounds ht
      refine ⟨by simpa using Nat.succ_le_succ hlen, fun j hj ↦ ?_⟩
      rcases List.mem_cons.mp hj with rfl | hjt
      · exact hi
      · exact hmem j hjt

private lemma exists_sparseKeepLists_of_finset {n : ℕ} :
    ∀ {κ : ℕ} (T : Finset (Fin n)), T.card ≤ κ →
      ∃ cols ∈ sparseKeepLists n κ, ∀ j : Fin n, j ∈ T ↔ j.1 ∈ cols
  | 0, T, hT => by
    have h0 : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hT)
    subst h0
    exact ⟨[], by simp [sparseKeepLists], fun j ↦ by simp⟩
  | κ + 1, T, hT => by
    classical
    by_cases hne : T.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hne
      have hcard : (T.erase i₀).card ≤ κ := by
        have := Finset.card_erase_of_mem hi₀
        omega
      obtain ⟨t, ht, hmem⟩ := exists_sparseKeepLists_of_finset (T.erase i₀) hcard
      refine ⟨i₀.1 :: t, ?_, fun j ↦ ?_⟩
      · simp only [sparseKeepLists, List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map]
        exact Or.inr ⟨i₀.1, i₀.2, t, ht, rfl⟩
      · rw [List.mem_cons, ← hmem j, Finset.mem_erase]
        by_cases hji : j = i₀
        · subst hji; simp [hi₀]
        · have hne' : j.1 ≠ i₀.1 := fun h ↦ hji (Fin.ext h)
          simp [hji, hne']
    · have h0 : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst h0
      exact ⟨[], by simp [sparseKeepLists], fun j ↦ by simp⟩

private lemma ratSubLPInstance_matrix_apply (I : RatLPInstance) (cols : List ℕ)
    (r : Fin I.b.length) (p : Fin cols.length) :
    (ratSubLPInstance I cols).matrix r (Fin.cast (List.length_map _).symm p) =
      (((I.rows.getD r.1 []).getD cols[p.1] 0 : ℚ) : ℝ) := by
  change ((((I.rows.map fun row ↦ cols.map fun j ↦ row.getD j 0).getD r.1 []).getD p.1 0 : ℚ) : ℝ)
    = _
  congr 1
  by_cases hr : r.1 < I.rows.length
  · have hrow_eq :
        (I.rows.map fun row ↦ cols.map fun j ↦ row.getD j 0).getD r.1 [] =
          cols.map fun j ↦ I.rows[r.1].getD j 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_map]
    rw [hrow_eq, List.getD_eq_getElem _ _ (by simp [p.2]), List.getElem_map,
      List.getD_eq_getElem _ _ hr]
  · have h1 : (I.rows.map fun row ↦ cols.map fun j ↦ row.getD j 0).length ≤ r.1 := by
      simpa using Nat.le_of_not_lt hr
    rw [List.getD_eq_default _ _ h1, List.getD_eq_default _ _ (Nat.zero_le _),
      List.getD_eq_default _ _ (Nat.le_of_not_lt hr),
      List.getD_eq_default _ _ (Nat.zero_le _)]

private lemma ratSubLPInstance_cost_apply (I : RatLPInstance) (cols : List ℕ)
    (p : Fin cols.length) (hp : cols[p.1] < I.c.length) :
    (ratSubLPInstance I cols).cost (Fin.cast (List.length_map _).symm p) =
      I.cost ⟨cols[p.1], hp⟩ := by
  simp only [RatLPInstance.cost, ratSubLPInstance, List.getElem_map, Fin.val_cast]
  rw [List.getD_eq_getElem _ _ hp]

/-- **Exact column-tuple reduction for rational sparsity-constrained LP**: `I` satisfies the
`κ`-sparse LP threshold condition iff at least one subproblem `ratSubLPInstance I cols` with
`cols ∈ sparseKeepLists I.c.length κ` satisfies the standard LP threshold condition. -/
theorem mem_ratSparseLPThresholdSet_iff_exists_sparseKeepLists (κ : ℕ) (I : RatLPInstance) :
    I ∈ ratSparseLPThresholdSet κ ↔
      ∃ cols ∈ sparseKeepLists I.c.length κ, ratSubLPInstance I cols ∈ ratLPThresholdSet := by
  classical
  constructor
  · rintro ⟨x, ⟨hAx, hnn, hcard⟩, hcost⟩
    let T : Finset (Fin I.c.length) := Finset.univ.filter fun j ↦ x j ≠ 0
    have hTcard : T.card ≤ κ := hcard
    obtain ⟨cols, hcols_mem, hcols_iff⟩ := exists_sparseKeepLists_of_finset T hTcard
    obtain ⟨_, hcols_lt⟩ := mem_sparseKeepLists_bounds hcols_mem
    have hfirst : ∀ j ∈ T, ∃ p : Fin cols.length, cols[p.1] = j.1 := fun j hj ↦ by
      obtain ⟨p, hp, hpeq⟩ := List.getElem_of_mem ((hcols_iff j).mp hj)
      exact ⟨⟨p, hp⟩, hpeq⟩
    let chosenIdx : ∀ j : Fin I.c.length, j ∈ T → Fin cols.length :=
      fun j hj ↦ Classical.choose (hfirst j hj)
    have hchosen_eq : ∀ (j : Fin I.c.length) (hj : j ∈ T), cols[(chosenIdx j hj).1] = j.1 :=
      fun j hj ↦ Classical.choose_spec (hfirst j hj)
    let x0 : Fin cols.length → ℝ := fun p ↦
      ∑ j ∈ T.attach, if chosenIdx j.1 j.2 = p then x j.1 else 0
    have hx0_nn : ∀ p : Fin cols.length, 0 ≤ x0 p := fun p ↦
      Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact hnn j.1; exact le_rfl]
    have hsum_x0 : ∀ f : Fin I.c.length → ℝ,
        (∑ p : Fin cols.length, f ⟨cols[p.1], hcols_lt _ (List.getElem_mem p.2)⟩ * x0 p) =
          ∑ j : Fin I.c.length, f j * x j := fun f ↦ by
      have h1 : (∑ p : Fin cols.length, f ⟨cols[p.1], hcols_lt _ (List.getElem_mem p.2)⟩ * x0 p) =
          ∑ j ∈ T.attach, f j.1 * x j.1 := by
        simp_rw [x0, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single (chosenIdx j.1 j.2)]
        · simp only [↓reduceIte]
          congr 2
          exact Fin.ext (hchosen_eq j.1 j.2)
        · intro p _ hp; simp [Ne.symm hp]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [h1, Finset.sum_attach T (fun j ↦ f j * x j)]
      refine Finset.sum_subset (Finset.subset_univ T) fun j _ hj ↦ ?_
      have hxj : x j = 0 := by simpa [T] using hj
      simp [hxj]
    let e : Fin (ratSubLPInstance I cols).c.length ≃ Fin cols.length :=
      finCongr (by simp [ratSubLPInstance])
    let x' : Fin (ratSubLPInstance I cols).c.length → ℝ := fun q ↦ x0 (e q)
    have hsum_e : ∀ g : Fin (ratSubLPInstance I cols).c.length → ℝ,
        (∑ q, g q * x' q) = ∑ p : Fin cols.length, g (e.symm p) * x0 p := fun g ↦
      Fintype.sum_equiv e (fun q ↦ g q * x' q) (fun p ↦ g (e.symm p) * x0 p) fun q ↦ by
        simp [x']
    refine ⟨cols, hcols_mem, x', ⟨funext fun r ↦ ?_, fun q ↦ hx0_nn (e q)⟩, ?_⟩
    · have hrow : ((ratSubLPInstance I cols).matrix *ᵥ x') r = (I.matrix *ᵥ x) r := by
        simp only [Matrix.mulVec, dotProduct]
        rw [hsum_e]
        have hmat : ∀ p : Fin cols.length,
            (ratSubLPInstance I cols).matrix r (e.symm p) =
              I.matrix r ⟨cols[p.1], hcols_lt _ (List.getElem_mem p.2)⟩ := fun p ↦
          ratSubLPInstance_matrix_apply I cols r p
        simp_rw [hmat]
        exact hsum_x0 fun j ↦ I.matrix r j
      rw [hrow]; exact congrFun hAx r
    · have hc' : (ratSubLPInstance I cols).cost ⬝ᵥ x' = I.cost ⬝ᵥ x := by
        simp only [dotProduct]
        rw [hsum_e]
        have hce : ∀ p : Fin cols.length,
            (ratSubLPInstance I cols).cost (e.symm p) =
              I.cost ⟨cols[p.1], hcols_lt _ (List.getElem_mem p.2)⟩ := fun p ↦
          ratSubLPInstance_cost_apply I cols p (hcols_lt _ (List.getElem_mem p.2))
        simp_rw [hce]
        exact hsum_x0 I.cost
      rw [hc']; exact hcost
  · rintro ⟨cols, hcols_mem, x', ⟨hAx', hx'_nn⟩, hcost'⟩
    obtain ⟨hcols_len, hcols_lt⟩ := mem_sparseKeepLists_bounds hcols_mem
    let e : Fin (ratSubLPInstance I cols).c.length ≃ Fin cols.length :=
      finCongr (by simp [ratSubLPInstance])
    let x0 : Fin cols.length → ℝ := fun p ↦ x' (e.symm p)
    let x : Fin I.c.length → ℝ := fun j ↦
      ∑ p : Fin cols.length, if cols[p.1] = j.1 then x0 p else 0
    have hsum_x : ∀ f : Fin I.c.length → ℝ,
        (∑ j : Fin I.c.length, f j * x j) =
          ∑ p : Fin cols.length, f ⟨cols[p.1], hcols_lt _ (List.getElem_mem p.2)⟩ * x0 p :=
      fun f ↦ by
        simp_rw [x, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_eq_single ⟨cols[p.1], hcols_lt _ (List.getElem_mem p.2)⟩]
        · simp
        · intro j _ hj
          have hne : cols[p.1] ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
          simp [hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hsum_e : ∀ g : Fin (ratSubLPInstance I cols).c.length → ℝ,
        (∑ q, g q * x' q) = ∑ p : Fin cols.length, g (e.symm p) * x0 p := fun g ↦
      Fintype.sum_equiv e (fun q ↦ g q * x' q) (fun p ↦ g (e.symm p) * x0 p) fun q ↦ by
        simp [x0]
    have hx_nn : ∀ j, 0 ≤ x j := fun j ↦
      Finset.sum_nonneg fun p _ ↦ by split_ifs <;> [exact hx'_nn (e.symm p); exact le_rfl]
    have hx_card : vecCard x ≤ κ := by
      have hsub : (Finset.univ.filter fun j : Fin I.c.length ↦ x j ≠ 0) ⊆
          Finset.univ.image fun p : Fin cols.length ↦
            (⟨cols[p.1], hcols_lt _ (List.getElem_mem p.2)⟩ : Fin I.c.length) := by
        intro j hj
        have hxj : x j ≠ 0 := (Finset.mem_filter.mp hj).2
        by_contra hnot
        apply hxj
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        split_ifs with hpeq
        · exfalso
          exact hnot (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, Fin.ext hpeq⟩)
        · rfl
      calc vecCard x
          ≤ (Finset.univ.image fun p : Fin cols.length ↦
              (⟨cols[p.1], hcols_lt _ (List.getElem_mem p.2)⟩ : Fin I.c.length)).card := by
            simpa [vecCard_def] using Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin cols.length)).card := Finset.card_image_le
        _ = cols.length := by simp
        _ ≤ κ := hcols_len
    have hAx : I.matrix *ᵥ x = I.rhs := by
      ext r
      have hr := congrFun hAx' r
      simp only [Matrix.mulVec, dotProduct] at hr ⊢
      rw [hsum_e] at hr
      rw [hsum_x]
      have hmat : ∀ p : Fin cols.length,
          (ratSubLPInstance I cols).matrix r (e.symm p) =
            I.matrix r ⟨cols[p.1], hcols_lt _ (List.getElem_mem p.2)⟩ := fun p ↦
        ratSubLPInstance_matrix_apply I cols r p
      simp_rw [hmat] at hr
      exact hr
    have hcost : I.cost ⬝ᵥ x ≤ (I.γ : ℝ) := by
      simp only [dotProduct] at hcost' ⊢
      rw [hsum_e] at hcost'
      rw [hsum_x]
      have hce : ∀ p : Fin cols.length,
          (ratSubLPInstance I cols).cost (e.symm p) =
            I.cost ⟨cols[p.1], hcols_lt _ (List.getElem_mem p.2)⟩ := fun p ↦
        ratSubLPInstance_cost_apply I cols p (hcols_lt _ (List.getElem_mem p.2))
      simp_rw [hce] at hcost'
      exact hcost'
    exact ⟨x, ⟨hAx, hx_nn, hx_card⟩, hcost⟩

section PolyTime
attribute [local irreducible] encRatLPInstance encRat encUnary encNat encPair encList encBool
  encBits

/-- For every fixed constant `κ : ℕ`, generating `sparseKeepLists n κ` is computable in polynomial
time in unary `n`. -/
@[fun_prop]
theorem computableInPolyTime_sparseKeepLists (κ : ℕ) :
    ComputableInPolyTime (fun n : ℕ ↦ sparseKeepLists n κ) encUnary
      (encList (encList encUnary)) := by
  induction κ with
  | zero =>
    unfold sparseKeepLists
    fun_prop
  | succ κ ih =>
    unfold sparseKeepLists
    have hprev : ComputableInPolyTime (fun p : ℕ × ℕ ↦ sparseKeepLists p.1 κ)
        (encPair encUnary encUnary) (encList (encList encUnary)) :=
      ih.comp (fst' (id' (encIn := encPair encUnary encUnary)))
    have h1 : ComputableInPolyTime
        (fun p : ℕ × ℕ ↦ (sparseKeepLists p.1 κ).map fun t ↦ p.2 :: t)
        (encPair encUnary encUnary) (encList (encList encUnary)) := by
      have hcons : ComputableInPolyTime (fun q : (ℕ × ℕ) × List ℕ ↦ q.1.2 :: q.2)
          (encPair (encPair encUnary encUnary) (encList encUnary)) (encList encUnary) := by
        fun_prop
      exact ComputableInPolyTime.mapWithInput hprev hcons
    have h2 : ComputableInPolyTime
        (fun n : ℕ ↦ (List.range n).flatMap fun i ↦ (sparseKeepLists n κ).map fun t ↦ i :: t)
        encUnary (encList (encList encUnary)) :=
      ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.range h1
    exact (const ([] : List ℕ)).cons' h2

/-- Forming a column subproblem `ratSubLPInstance I cols` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_ratSubLPInstance :
    ComputableInPolyTime (fun p : RatLPInstance × List ℕ ↦ ratSubLPInstance p.1 p.2)
      (encPair encRatLPInstance (encList encUnary)) encRatLPInstance := by
  have hget : ComputableInPolyTime (fun q : List ℚ × ℕ ↦ q.1.getD q.2 0)
      (encPair (encList encRat) encUnary) encRat := by fun_prop
  have hsel : ComputableInPolyTime
      (fun q : List ℚ × List ℕ ↦ q.2.map fun j ↦ q.1.getD j 0)
      (encPair (encList encRat) (encList encUnary)) (encList encRat) :=
    ComputableInPolyTime.mapWithInput (by fun_prop)
      (hget.comp ((fst' (fst' id')).prod (snd' id')))
  have hrows : ComputableInPolyTime
      (fun p : RatLPInstance × List ℕ ↦ p.1.rows.map fun row ↦ p.2.map fun j ↦ row.getD j 0)
      (encPair encRatLPInstance (encList encUnary)) (encList (encList encRat)) :=
    ComputableInPolyTime.mapWithInput (by fun_prop)
      (hsel.comp ((snd' id').prod (snd' (fst' id'))))
  have hc : ComputableInPolyTime
      (fun p : RatLPInstance × List ℕ ↦ p.2.map fun j ↦ p.1.c.getD j 0)
      (encPair encRatLPInstance (encList encUnary)) (encList encRat) :=
    hsel.comp ((by fun_prop : ComputableInPolyTime (fun p : RatLPInstance × List ℕ ↦ p.1.c)
      (encPair encRatLPInstance (encList encUnary)) (encList encRat)).prod (by fun_prop))
  have hb : ComputableInPolyTime (fun p : RatLPInstance × List ℕ ↦ p.1.b)
      (encPair encRatLPInstance (encList encUnary)) (encList encRat) := by fun_prop
  have hγ : ComputableInPolyTime (fun p : RatLPInstance × List ℕ ↦ p.1.γ)
      (encPair encRatLPInstance (encList encUnary)) encRat := by fun_prop
  exact encRatLPInstance_mk_polyTime hrows hb hc hγ

/-- **Theorem 3.1 (`thm:lp:complexity`) — Oracle polynomial-time decidability**: for every fixed
constant `κ : ℕ`, the sparsity-constrained LP threshold language `ratSparseLPThresholdSet κ` is
decidable in polynomial time with an oracle for the standard LP threshold language
`ratLPThresholdSet`. -/
theorem ratSparseLPThresholdSet_mem_PWithOracle (κ : ℕ) :
    ratSparseLPThresholdSet κ ∈
      Cslib.Complexity.PWithOracle (encRatLPInstance '' ratLPThresholdSet) encRatLPInstance := by
  classical
  let O : Set (List Bool) := encRatLPInstance '' ratLPThresholdSet
  have hlen : ComputableInPolyTime (fun I : RatLPInstance ↦ I.c.length)
      encRatLPInstance encUnary := by fun_prop
  have hbatch : ComputableInPolyTime
      (fun I : RatLPInstance ↦
        (sparseKeepLists I.c.length κ).map fun cols ↦ encRatLPInstance (ratSubLPInstance I cols))
      encRatLPInstance (encList encBits) := by
    have hlists : ComputableInPolyTime (fun I : RatLPInstance ↦ sparseKeepLists I.c.length κ)
        encRatLPInstance (encList (encList encUnary)) :=
      (computableInPolyTime_sparseKeepLists κ).comp hlen
    have hsub : ComputableInPolyTime
        (fun p : RatLPInstance × List ℕ ↦ encRatLPInstance (ratSubLPInstance p.1 p.2))
        (encPair encRatLPInstance (encList encUnary)) encBits :=
      computableInPolyTime_ratSubLPInstance.encoding_comp
    exact ComputableInPolyTime.mapWithInput hlists hsub
  have hquery := (Cslib.Complexity.computableInPolyTimeWithOracle_map_mem O).preprocess hbatch
  have hany : ComputableInPolyTime (fun bs : List Bool ↦ bs.any (fun b ↦ b)) encBits encBool :=
    ComputableInPolyTime.bitsAnyWithInput id' (snd' id')
  refine (Cslib.Complexity.mem_PWithOracle).mpr
    ⟨fun I ↦ ((sparseKeepLists I.c.length κ).map fun cols ↦
        decide (encRatLPInstance (ratSubLPInstance I cols) ∈ O)).any (fun b ↦ b),
      ?_, fun I ↦ ?_⟩
  · have hcomp := hquery.map hany
    convert hcomp using 1
    funext I
    simp [List.map_map, Function.comp_def]
  · rw [mem_ratSparseLPThresholdSet_iff_exists_sparseKeepLists]
    simp only [List.any_eq_true, List.mem_map, O, encRatLPInstance.injective.mem_set_image]
    constructor
    · rintro ⟨cols, hcols, hmem⟩
      exact ⟨true, ⟨cols, hcols, decide_eq_true hmem⟩, rfl⟩
    · rintro ⟨_, ⟨cols, hcols, hdec⟩, rfl⟩
      exact ⟨cols, hcols, of_decide_eq_true hdec⟩

/-- **Theorem 3.1 (`thm:lp:complexity`) — Polynomial-time Turing reduction**: for every fixed
constant `κ : ℕ`, `ratSparseLPThresholdSet κ` is polynomial-time Turing reducible to
`ratLPThresholdSet`. -/
theorem polyTimeTuringReducible_ratSparseLP_ratLP (κ : ℕ) :
    Cslib.Complexity.PolyTimeTuringReducible encRatLPInstance encRatLPInstance
      (ratSparseLPThresholdSet κ) ratLPThresholdSet :=
  ratSparseLPThresholdSet_mem_PWithOracle κ

end PolyTime

end Papers.arxiv_2207_11299
