module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobler, Martin Nöllenburg, "On
   Computing Optimal Linear Diagrams", arXiv:2206.08631, https://arxiv.org/abs/2206.08631.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08631.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# TSP Formulation, Priority Constraints, and Weighted Model

This module formalizes Section 4.1 (`lemma:tour` and identical-column collapsing), Section 4.2
(`lemma:hierarchical`, two-row C1P, three-row non-C1P counterexample, and two-row priority
forcing), and Section 4.3 (the weighted consecutive-block minimization TSP model) of
Alexander Dobler and Martin Nöllenburg, "On Computing Optimal Linear Diagrams" (`arXiv:2206.08631`).

## Main definitions

- `weightedHammingDist`, `weightedCons1`: row-weighted Hamming distance and weighted consecutive
  block count (Section 4.3).
- `ColsConsecutive`: predicate that a column subset appears consecutively under a permutation.
- `numOnes`: total number of `true` entries in a binary matrix.
- `priorityDist`: penalized Hamming distance matrix of Lemma 2 (`lemma:hierarchical`).

## Main results

- `tourLength_hamming_eq_two_mul_cons1`: Lemma 1 (`lemma:tour`, lines 301–306).
- `min_tourLength_hamming_iff_min_cons1`: optimality of the TSP reduction (lines 310–316).
- `collapseIdenticalCols_cons1_eq`, `collapseIdenticalCols_optimal`: identical-column collapsing
  optimization (lines 321–324).
- `tourLength_weightedHamming_eq_two_mul_weightedCons1`, `min_tourLength_weightedHamming_iff`:
  weighted consecutive-block minimization via TSP (Section 4.3, lines 367–376).
- `min_tour_priority_consecutive_and_optimal`: Lemma 2 (`lemma:hierarchical`, lines 335–360).
- `two_row_hasC1P`, `exists_three_row_not_hasC1P`, `two_priority_rows_optimal`: C1P boundary
  results and two-priority-row application (Section 4.2, lines 333, 361–363).
-/

public section

namespace Papers.arxiv_2206_08631

open scoped BigOperators

/-! ### Core single-row cyclic transition identity -/

/-- Extend a binary row `r : Fin n → Bool` by placing `false` at position `0` and shifting `r` to
positions `1, …, n`. -/
@[expose] def extendZeroHead {n : ℕ} (r : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun k ↦ if h : k.val = 0 then false else r ⟨k.val - 1, by omega⟩

private lemma extendZeroHead_zero {n : ℕ} (r : Fin n → Bool) : extendZeroHead r 0 = false := by
  simp [extendZeroHead]

private lemma extendZeroHead_succ {n : ℕ} (r : Fin n → Bool) (j : Fin n) :
    extendZeroHead r j.succ = r j := by
  simp [extendZeroHead]

/-- Along a cyclic loop starting at a zero sentinel followed by `r 0, …, r (n - 1)`, the number of
transitions between unequal adjacent entries equals `2 * cons1Row r`. -/
theorem row_cyclic_transitions_eq_two_mul_cons1 {n : ℕ} (r : Fin n → Bool) :
    (∑ k : Fin (n + 1),
      if extendZeroHead r k ≠ extendZeroHead r (nextCyclic k) then 1 else 0) =
    2 * cons1Row r := by
  let e := extendZeroHead r
  let up : ℕ := ∑ k : Fin (n + 1), if e k = false ∧ e (nextCyclic k) = true then 1 else 0
  let down : ℕ := ∑ k : Fin (n + 1), if e k = true ∧ e (nextCyclic k) = false then 1 else 0
  -- Step 1: every inequality splits disjointly into an up-transition or a down-transition.
  have hsplit :
      (∑ k : Fin (n + 1), if e k ≠ e (nextCyclic k) then 1 else 0) = up + down := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases e k <;> cases e (nextCyclic k) <;> rfl
  -- Step 2: `up = down` by telescoping `g (nextCyclic k) - g k` over `ℤ`.
  have hup_eq_down : up = down := by
    let g : Fin (n + 1) → ℤ := fun k ↦ if e k = true then 1 else 0
    have htele : ∑ k : Fin (n + 1), (g (nextCyclic k) - g k) = 0 := by
      rw [Finset.sum_sub_distrib]
      have hshift : (∑ k : Fin (n + 1), g (nextCyclic k)) = ∑ k : Fin (n + 1), g k := by
        refine Fintype.sum_equiv (cyclicShift 1) _ _ fun k ↦ ?_
        rfl
      rw [hshift, sub_self]
    have hdiff :
        (∑ k : Fin (n + 1), (g (nextCyclic k) - g k)) = (up : ℤ) - (down : ℤ) := by
      simp only [up, down, Nat.cast_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [g]
      cases e k <;> cases e (nextCyclic k) <;> norm_num
    have hsub : (up : ℤ) - (down : ℤ) = 0 := hdiff.symm.trans htele
    omega
  -- Step 3: `up = cons1Row r` via the shift `k ↦ nextCyclic k`.
  have hup_eq_cons1 : up = cons1Row r := by
    rw [cons1Row_eq_sum]
    have hreidx : up = ∑ k : Fin (n + 1),
        if e ((cyclicShift 1).symm k) = false ∧ e k = true then 1 else 0 := by
      refine Fintype.sum_equiv (cyclicShift 1) _ _ fun k ↦ ?_
      have h1 : (cyclicShift 1) k = nextCyclic k := rfl
      rw [Equiv.symm_apply_apply, h1]
    rw [hreidx, Fin.sum_univ_succ]
    have hzero : e 0 = false := extendZeroHead_zero r
    simp only [hzero, Bool.false_eq_true, and_false, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hprev : (cyclicShift 1).symm j.succ = j.castSucc := cyclicShift_one_symm_succ j
    rw [hprev]
    have hcur : e j.succ = r j := extendZeroHead_succ r j
    by_cases hj0 : j.val = 0
    · have hcast : j.castSucc = 0 := Fin.ext hj0
      rw [hcast, hzero, hcur, isBlockStart_of_val_zero r hj0]
      cases r j <;> rfl
    · have hcast : e j.castSucc = r ⟨j.val - 1, by omega⟩ := by
        simp [e, extendZeroHead, hj0]
      rw [hcast, hcur]
      have hjpos : 0 < j.val := by omega
      rw [isBlockStart_of_pos r hjpos]
      cases r j <;> cases r ⟨j.val - 1, by omega⟩ <;> rfl
  change (∑ k : Fin (n + 1), if e k ≠ e (nextCyclic k) then 1 else 0) = 2 * cons1Row r
  omega

/-- Row-level transition count along `embedTour π` equals `2 * cons1Row (fun j ↦ r (π j))`. -/
theorem row_embedTour_transitions_eq_two_mul_cons1 {n : ℕ} (r : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) :
    (∑ k : Fin (n + 1),
      if (if h : (embedTour π k).val < n then r ⟨(embedTour π k).val, h⟩ else false) ≠
        (if h : (embedTour π (nextCyclic k)).val < n
          then r ⟨(embedTour π (nextCyclic k)).val, h⟩ else false)
      then 1 else 0) =
    2 * cons1Row (fun j ↦ r (π j)) := by
  have heq : ∀ k : Fin (n + 1),
      (if h : (embedTour π k).val < n then r ⟨(embedTour π k).val, h⟩ else false) =
      extendZeroHead (fun j ↦ r (π j)) k := by
    intro k
    by_cases hk : k.val = 0
    · have hk0 : k = 0 := Fin.ext hk
      subst hk0
      simp [extendZeroHead]
    · have hk_succ : k = (⟨k.val - 1, by omega⟩ : Fin n).succ := by ext; simp; omega
      conv_lhs => rw [hk_succ, embedTour_succ]
      conv_rhs => rw [hk_succ, extendZeroHead_succ]
      simp
  simpa only [heq] using row_cyclic_transitions_eq_two_mul_cons1 (fun j ↦ r (π j))

/-! ### Section 4.3: Weighted Hamming distance model (and Section 4.1 Lemma 1 as `f ≡ 1`) -/

/-- Weighted Hamming distance `D_{i,j} = ∑ k, f k * |A_{k,i} - A_{k,j}|` between columns of a
binary matrix (`arXiv:2206.08631`, Section 4.3). -/
@[expose] def weightedHammingDist {m n : ℕ} (A : BinaryMatrix m n) (f : Fin m → ℕ)
    (j₁ j₂ : Fin n) : ℕ :=
  ∑ i : Fin m, f i * if A i j₁ ≠ A i j₂ then 1 else 0

/-- Weighted consecutive-ones block count `∑ i, f i * cons1(r_i)` (`arXiv:2206.08631`,
Section 4.3). -/
@[expose] def weightedCons1 {m n : ℕ} (A : BinaryMatrix m n) (f : Fin m → ℕ) : ℕ :=
  ∑ i : Fin m, f i * cons1Row (A i)

theorem weightedHammingDist_one {m n : ℕ} (A : BinaryMatrix m n) (j₁ j₂ : Fin n) :
    weightedHammingDist A (fun _ ↦ 1) j₁ j₂ = colHammingDist A j₁ j₂ := by
  simp [weightedHammingDist, colHammingDist_eq_sum]

theorem weightedCons1_one {m n : ℕ} (A : BinaryMatrix m n) :
    weightedCons1 A (fun _ ↦ 1) = cons1Matrix A := by
  simp [weightedCons1, cons1Matrix_eq_sum]

/-- **Weighted TSP-tour identity (`arXiv:2206.08631`, Section 4.3, lines 371–376)**:
For any binary matrix `A`, row weights `f : Fin m → ℕ`, and tour `T` of `G(A')` under the weighted
Hamming distance matrix, the length of `T` equals `2 * ∑ i, f i * cons1(r_i^{π(A)})`, where `π` is
obtained from `T` by rotating past the appended zero column. -/
theorem tourLength_weightedHamming_eq_two_mul_weightedCons1 {m n : ℕ} (A : BinaryMatrix m n)
    (f : Fin m → ℕ) (T : Equiv.Perm (Fin (n + 1))) :
    tourLength (weightedHammingDist (appendZeroCol A) f) T =
      2 * weightedCons1 (permuteCols A (extractPerm T)) f := by
  rw [tourLength_eq_embedTour_extractPerm]
  set π := extractPerm T
  rw [tourLength_eq_sum]
  unfold weightedHammingDist weightedCons1
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum]
  have hrow := row_embedTour_transitions_eq_two_mul_cons1 (A i) π
  have hval : ∀ x : Fin (n + 1), appendZeroCol A i x =
      if h : x.val < n then A i ⟨x.val, h⟩ else false := fun x ↦ by
    refine Fin.lastCases ?_ ?_ x
    · simp
    · intro j; simp [j.isLt]
  have hmatch :
      (∑ k : Fin (n + 1),
        if appendZeroCol A i (embedTour π k) ≠ appendZeroCol A i (embedTour π (nextCyclic k))
        then 1 else 0) =
      2 * cons1Row (permuteCols A π i) := by
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hrow
    rw [hval, hval]
  rw [hmatch]
  ring

/-- **Weighted optimality (`arXiv:2206.08631`, Section 4.3)**:
A tour `T` of `G(A')` has minimum weighted Hamming length if and only if `extractPerm T` minimizes
the weighted consecutive-ones count `∑ i, f i * cons1(r_i^{π(A)})`. -/
theorem min_tourLength_weightedHamming_iff {m n : ℕ} (A : BinaryMatrix m n) (f : Fin m → ℕ)
    (T : Equiv.Perm (Fin (n + 1))) :
    (∀ T' : Equiv.Perm (Fin (n + 1)),
        tourLength (weightedHammingDist (appendZeroCol A) f) T ≤
          tourLength (weightedHammingDist (appendZeroCol A) f) T') ↔
      (∀ π' : Equiv.Perm (Fin n),
        weightedCons1 (permuteCols A (extractPerm T)) f ≤
          weightedCons1 (permuteCols A π') f) := by
  constructor
  · intro hmin π'
    have h := hmin (embedTour π')
    rw [tourLength_weightedHamming_eq_two_mul_weightedCons1,
      tourLength_weightedHamming_eq_two_mul_weightedCons1, extractPerm_embedTour] at h
    omega
  · intro hmin T'
    rw [tourLength_weightedHamming_eq_two_mul_weightedCons1,
      tourLength_weightedHamming_eq_two_mul_weightedCons1]
    have h := hmin (extractPerm T')
    omega

/-! ### Section 4.1: Lemma 1 (`lemma:tour`) and identical-column collapsing -/

/-- **Lemma 1 (`lemma:tour`, `arXiv:2206.08631`, lines 301–306; citing Haddadi–Layouni 2008)**:
Let `A` be a binary matrix with `n` columns, `A'` be obtained from `A` by appending a column of
zeros, and `T` be a tour of `G(A')` under the Hamming distance matrix `D_{i,j} = d_h(c_i^{A'},
c_j^{A'})`. Then the length of `T` equals `2 * cons1(π(A))`, where `π = extractPerm T` is obtained
by cyclically starting immediately after the appended zero column. -/
theorem tourLength_hamming_eq_two_mul_cons1 {m n : ℕ} (A : BinaryMatrix m n)
    (T : Equiv.Perm (Fin (n + 1))) :
    tourLength (colHammingDist (appendZeroCol A)) T =
      2 * cons1Matrix (permuteCols A (extractPerm T)) := by
  have h := tourLength_weightedHamming_eq_two_mul_weightedCons1 A (fun _ ↦ 1) T
  have hD : weightedHammingDist (appendZeroCol A) (fun _ ↦ 1) =
      colHammingDist (appendZeroCol A) := by
    ext j₁ j₂; exact weightedHammingDist_one _ _ _
  rw [hD, weightedCons1_one] at h
  exact h

/-- **Optimality of the TSP reduction (`arXiv:2206.08631`, Section 4.1, lines 310–316)**:
A tour `T` minimizes Hamming tour length in `G(A')` if and only if `extractPerm T` minimizes
`cons1(π(A))` over all permutations `π ∈ Π_n`. -/
theorem min_tourLength_hamming_iff_min_cons1 {m n : ℕ} (A : BinaryMatrix m n)
    (T : Equiv.Perm (Fin (n + 1))) :
    (∀ T' : Equiv.Perm (Fin (n + 1)),
        tourLength (colHammingDist (appendZeroCol A)) T ≤
          tourLength (colHammingDist (appendZeroCol A)) T') ↔
      (∀ π' : Equiv.Perm (Fin n),
        cons1Matrix (permuteCols A (extractPerm T)) ≤ cons1Matrix (permuteCols A π')) := by
  have h := min_tourLength_weightedHamming_iff A (fun _ ↦ 1) T
  have hD : weightedHammingDist (appendZeroCol A) (fun _ ↦ 1) =
      colHammingDist (appendZeroCol A) := by
    ext j₁ j₂; exact weightedHammingDist_one _ _ _
  simp only [hD, weightedCons1_one] at h
  exact h

/-- Helper: collapsing consecutive identical entries in a binary row preserves `cons1Row`.
Specifically, if `g : Fin n → Fin k` is monotone and surjective, then `cons1Row (r ∘ g) =
cons1Row r`. -/
theorem cons1Row_comp_monotone_surjective {n k : ℕ} (r : Fin k → Bool) {g : Fin n → Fin k}
    (hmono : Monotone g) (hsurj : Function.Surjective g) :
    cons1Row (r ∘ g) = cons1Row r := by
  -- Bijection between block starts of `r` and block starts of `r ∘ g`:
  -- each block start `c` of `r` maps to the minimum index `j` with `g j = c`.
  rw [cons1Row_eq_card_blockStarts, cons1Row_eq_card_blockStarts]
  classical
  have hne : ∀ c : Fin k, (Finset.univ.filter fun j : Fin n ↦ g j = c).Nonempty := fun c ↦ by
    obtain ⟨j, hj⟩ := hsurj c
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩
  let firstOf : Fin k → Fin n := fun c ↦
    (Finset.univ.filter fun j : Fin n ↦ g j = c).min' (hne c)
  have hfirst_eq : ∀ c : Fin k, g (firstOf c) = c := fun c ↦
    (Finset.mem_filter.1 (Finset.min'_mem _ (hne c))).2
  have hfirst_le : ∀ {c : Fin k} {j : Fin n}, g j = c → firstOf c ≤ j := fun {c j} hgj ↦
    Finset.min'_le (Finset.univ.filter fun x : Fin n ↦ g x = c) j
      (Finset.mem_filter.2 ⟨Finset.mem_univ j, hgj⟩)
  refine (Finset.card_bij (fun c _ ↦ firstOf c) ?_ ?_ ?_).symm
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isBlockStart_eq_true_iff] at hc ⊢
    refine ⟨by simpa [Function.comp, hfirst_eq c] using hc.1, fun hpos ↦ ?_⟩
    set j := firstOf c
    let jprev : Fin n := ⟨j.val - 1, by omega⟩
    have hjlt : jprev < j := Fin.lt_def.2 (by dsimp [jprev]; omega)
    have hgle : g jprev ≤ g j := hmono (le_of_lt hjlt)
    have hgne : g jprev ≠ c := fun h ↦ by
      have := hfirst_le h
      exact not_lt_of_ge this hjlt
    rw [hfirst_eq c] at hgle
    have hglt : g jprev < c := lt_of_le_of_ne hgle hgne
    have hcpos : 0 < c.val := by have := Fin.lt_def.1 hglt; omega
    have hgjprev : g jprev = ⟨c.val - 1, by omega⟩ := by
      have hle_cm1 : (g jprev).val ≤ c.val - 1 := by have := Fin.lt_def.1 hglt; omega
      obtain ⟨j', hj'⟩ := hsurj ⟨c.val - 1, by omega⟩
      have hj'_lt : j' < j := by
        by_contra hge
        push Not at hge
        have := hmono hge
        rw [hfirst_eq c, hj'] at this
        have := Fin.le_def.1 this
        dsimp at this; omega
      have hj'_le : j' ≤ jprev :=
        Fin.le_def.2 (by have := Fin.lt_def.1 hj'_lt; dsimp [jprev]; omega)
      have hge_cm1 : (⟨c.val - 1, by omega⟩ : Fin k) ≤ g jprev := by
        rw [← hj']; exact hmono hj'_le
      exact Fin.ext (le_antisymm hle_cm1 (Fin.le_def.1 hge_cm1))
    change r (g jprev) = false
    rw [hgjprev]
    exact hc.2 hcpos
  · intro c₁ _ c₂ _ heq
    rw [← hfirst_eq c₁, ← hfirst_eq c₂, heq]
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isBlockStart_eq_true_iff] at hj
    refine ⟨g j, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, isBlockStart_eq_true_iff]
      refine ⟨hj.1, fun hcpos ↦ ?_⟩
      have hjpos : 0 < j.val := by
        obtain ⟨j', hj'⟩ := hsurj ⟨(g j).val - 1, by omega⟩
        have hj'_lt : j' < j := by
          by_contra hge
          push Not at hge
          have := hmono hge
          rw [hj'] at this
          have := Fin.le_def.1 this
          dsimp at this; omega
        have := Fin.lt_def.1 hj'_lt
        omega
      let jprev : Fin n := ⟨j.val - 1, by omega⟩
      have hfalse : r (g jprev) = false := hj.2 hjpos
      have hgne : g jprev ≠ g j := fun heq ↦ by
        have : r (g jprev) = true := by rw [heq]; exact hj.1
        rw [this] at hfalse
        contradiction
      have hgle : g jprev ≤ g j := hmono (Fin.le_def.2 (by dsimp [jprev]; omega))
      have hglt : g jprev < g j := lt_of_le_of_ne hgle hgne
      have hgjprev : g jprev = ⟨(g j).val - 1, by omega⟩ := by
        have hle_cm1 : (g jprev).val ≤ (g j).val - 1 := by have := Fin.lt_def.1 hglt; omega
        obtain ⟨j', hj'⟩ := hsurj ⟨(g j).val - 1, by omega⟩
        have hj'_lt : j' < j := by
          by_contra hge
          push Not at hge
          have := hmono hge
          rw [hj'] at this
          have := Fin.le_def.1 this
          dsimp at this; omega
        have hj'_le : j' ≤ jprev := Fin.le_def.2 (by
          have := Fin.lt_def.1 hj'_lt; dsimp [jprev]; omega)
        have hge_cm1 : (⟨(g j).val - 1, by omega⟩ : Fin k) ≤ g jprev := by
          rw [← hj']; exact hmono hj'_le
        exact Fin.ext (le_antisymm hle_cm1 (Fin.le_def.1 hge_cm1))
      rw [← hgjprev]
      exact hfalse
    · apply le_antisymm (hfirst_le rfl)
      by_contra hlt
      push Not at hlt
      have hjpos : 0 < j.val := by have := Fin.lt_def.1 hlt; omega
      let jprev : Fin n := ⟨j.val - 1, by omega⟩
      have hfirst_le_prev : firstOf (g j) ≤ jprev :=
        Fin.le_def.2 (by have := Fin.lt_def.1 hlt; dsimp [jprev]; omega)
      have hprev_le_j : jprev ≤ j := Fin.le_def.2 (by dsimp [jprev]; omega)
      have hgjprev : g jprev = g j :=
        le_antisymm (hmono hprev_le_j) (by rw [← hfirst_eq (g j)]; exact hmono hfirst_le_prev)
      have hfalse : r (g jprev) = false := hj.2 hjpos
      have htrue : r (g jprev) = true := by rw [hgjprev]; exact hj.1
      rw [htrue] at hfalse
      contradiction

/-- Helper: restricting a binary row along any strictly monotone injection `ι : Fin k → Fin n`
cannot increase `cons1Row`. -/
theorem cons1Row_comp_strictMono_le {n k : ℕ} (r : Fin n → Bool) {ι : Fin k → Fin n}
    (hmono : StrictMono ι) :
    cons1Row (r ∘ ι) ≤ cons1Row r := by
  classical
  -- Map each block start `c` of `r ∘ ι` to the start of the maximal block of `r` containing `ι c`.
  have hex_start : ∀ c : Fin k, r (ι c) = true →
      ∃ p : Fin n, p ≤ ι c ∧ isBlockStart r p = true ∧
        ∀ j : Fin n, p ≤ j → j ≤ ι c → r j = true := by
    intro c hc
    -- Walk left from `ι c` to the earliest `p ≤ ι c` with all `true` in `[p, ι c]`.
    suffices h : ∀ d : ℕ, ∀ p : Fin n, p.val = d → p ≤ ι c →
        (∀ j : Fin n, p ≤ j → j ≤ ι c → r j = true) →
        ∃ p' : Fin n, p' ≤ ι c ∧ isBlockStart r p' = true ∧
          ∀ j : Fin n, p' ≤ j → j ≤ ι c → r j = true by
      exact h (ι c).val (ι c) rfl le_rfl (fun j h1 h2 ↦ by
        have : j = ι c := le_antisymm h2 h1
        simpa [this] using hc)
    intro d
    induction d with
    | zero =>
      intro p hp hple hall
      refine ⟨p, hple, ?_, hall⟩
      rw [isBlockStart_eq_true_iff]
      exact ⟨hall p le_rfl hple, fun hpos ↦ by omega⟩
    | succ d ih =>
      intro p hp hple hall
      have hpos : 0 < p.val := by omega
      cases hprev : r ⟨p.val - 1, by omega⟩ with
      | false =>
        refine ⟨p, hple, ?_, hall⟩
        rw [isBlockStart_eq_true_iff]
        exact ⟨hall p le_rfl hple, fun _ ↦ hprev⟩
      | true =>
        apply ih ⟨p.val - 1, by omega⟩ (by dsimp; omega)
          (le_trans (Fin.le_def.2 (by dsimp; omega)) hple)
        intro j h1 h2
        by_cases heq : j.val = p.val - 1
        · have : j = ⟨p.val - 1, by omega⟩ := Fin.ext heq
          simpa [this] using hprev
        · exact hall j (Fin.le_def.2 (by have := Fin.le_def.1 h1; dsimp at this; omega)) h2
  rw [cons1Row_eq_card_blockStarts, cons1Row_eq_card_blockStarts]
  let S := Finset.univ.filter fun c : Fin k ↦ isBlockStart (r ∘ ι) c = true
  let T := Finset.univ.filter fun p : Fin n ↦ isBlockStart r p = true
  have hmap : ∀ c : Fin k, c ∈ S → ∃ p ∈ T, p ≤ ι c ∧
      ∀ j : Fin n, p ≤ j → j ≤ ι c → r j = true := by
    intro c hc
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, isBlockStart_eq_true_iff] at hc
    obtain ⟨p, hple, hstart, hall⟩ := hex_start c hc.1
    exact ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, hstart⟩, hple, hall⟩
  choose f hfT hfle hfall using hmap
  refine Finset.card_le_card_of_injOn (s := S) (t := T) (fun c ↦ if h : c ∈ S then f c h else ⟨0, by
      by_contra hn0
      have : n = 0 := by omega
      subst this
      exact (Fin.elim0 (ι c))⟩) ?_ ?_
  · intro c hc
    have hcS : c ∈ S := hc
    simp only [Finset.mem_coe, hcS, ↓reduceDIte]
    exact hfT c hcS
  · intro c₁ hc₁ c₂ hc₂ heq
    have hc₁S : c₁ ∈ S := hc₁
    have hc₂S : c₂ ∈ S := hc₂
    simp only [hc₁S, hc₂S, ↓reduceDIte] at heq
    have hcontra : ∀ (a b : Fin k) (ha : a ∈ S) (hb : b ∈ S),
        f a ha = f b hb → a < b → False := by
      intro a b ha hb hab hlt
      have hb_spec := (isBlockStart_eq_true_iff (r ∘ ι) b).1 (Finset.mem_filter.1 hb).2
      have hbpos : 0 < b.val := by have := Fin.lt_def.1 hlt; omega
      let bprev : Fin k := ⟨b.val - 1, by omega⟩
      have ha_le : a ≤ bprev := Fin.le_def.2 (by have := Fin.lt_def.1 hlt; dsimp [bprev]; omega)
      have hbprev_lt : bprev < b := Fin.lt_def.2 (by dsimp [bprev]; omega)
      have hmid_ge : f b hb ≤ ι bprev := by
        rw [← hab]
        exact le_trans (hfle a ha) (hmono.monotone ha_le)
      have hmid_le : ι bprev ≤ ι b := hmono.monotone (le_of_lt hbprev_lt)
      have htrue : r (ι bprev) = true := hfall b hb (ι bprev) hmid_ge hmid_le
      have hfalse : r (ι bprev) = false := hb_spec.2 hbpos
      rw [htrue] at hfalse
      contradiction
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hcontra c₁ c₂ hc₁S hc₂S heq hlt
    · exact hcontra c₂ c₁ hc₂S hc₁S heq.symm hlt

/-- Private helper: sort `Fin n` by any `ℕ`-valued key, yielding a permutation `π` with
`Monotone (key ∘ π)`. -/
private lemma exists_perm_monotone_nat {n : ℕ} (key : Fin n → ℕ) :
    ∃ π : Equiv.Perm (Fin n), Monotone (fun j : Fin n ↦ key (π j)) := by
  classical
  cases n with
  | zero => exact ⟨1, fun x ↦ Fin.elim0 x⟩
  | succ m =>
    let N := m + 1
    let code : Fin N → ℕ := fun j ↦ N * key j + j.val
    have hcode_inj : Function.Injective code := fun j₁ j₂ h ↦ by
      have hmod := congrArg (· % N) h
      simp only [code, Nat.mul_add_mod, Nat.mod_eq_of_lt j₁.isLt,
        Nat.mod_eq_of_lt j₂.isLt] at hmod
      exact Fin.ext hmod
    let S : Finset ℕ := Finset.univ.image code
    have hcard : S.card = N := by
      rw [Finset.card_image_of_injective _ hcode_inj, Finset.card_fin]
    let e : Fin N ↪o ℕ := S.orderEmbOfFin hcard
    have he_mem : ∀ j : Fin N, e j ∈ S := fun j ↦ Finset.orderEmbOfFin_mem S hcard j
    have he_mod : ∀ j : Fin N, e j % N < N := fun j ↦ Nat.mod_lt _ (Nat.succ_pos m)
    let toFun : Fin N → Fin N := fun j ↦ ⟨e j % N, he_mod j⟩
    have hcode_toFun : ∀ j : Fin N, code (toFun j) = e j := by
      intro j
      obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (he_mem j)
      have hxmod : e j % N = x.val := by
        rw [← hx]
        simp [code, Nat.mod_eq_of_lt x.isLt]
      have hto : toFun j = x := Fin.ext hxmod
      rw [hto, hx]
    have hinj : Function.Injective toFun := fun j₁ j₂ h ↦ by
      apply e.injective
      rw [← hcode_toFun j₁, ← hcode_toFun j₂, h]
    let π : Equiv.Perm (Fin N) := Equiv.ofBijective toFun (Finite.injective_iff_bijective.1 hinj)
    have hkey_eq : ∀ j : Fin N, key (π j) = e j / N := by
      intro j
      have hπj : π j = toFun j := rfl
      rw [hπj]
      have hdiv := congrArg (· / N) (hcode_toFun j)
      have hdef : code (toFun j) = N * key (toFun j) + (toFun j).val := rfl
      rw [hdef, Nat.mul_add_div (Nat.succ_pos m), Nat.div_eq_of_lt (toFun j).isLt, add_zero] at hdiv
      exact hdiv
    refine ⟨π, fun j₁ j₂ hle ↦ ?_⟩
    dsimp only
    rw [hkey_eq j₁, hkey_eq j₂]
    exact Nat.div_le_div_right (e.monotone hle)

/-- **Identical-column collapsing (`arXiv:2206.08631`, Section 4.1, lines 321–324)**:
If `A` factors through a reduced matrix `B` via a surjection `f : Fin n → Fin k` (so columns with
the same `f`-image are identical), then expanding any permutation `σ` of `B` into a permutation `π`
of `A` that places identical columns consecutively in the order of `σ` preserves `cons1`:
`cons1(π(A)) = cons1(σ(B))`. -/
theorem collapseIdenticalCols_cons1_eq {m n k : ℕ} (A : BinaryMatrix m n) (B : BinaryMatrix m k)
    {f : Fin n → Fin k} (hf_surj : Function.Surjective f) (hfac : ∀ i j, A i j = B i (f j))
    (σ : Equiv.Perm (Fin k)) (π : Equiv.Perm (Fin n))
    (hexpand : Monotone (fun j : Fin n ↦ σ.symm (f (π j)))) :
    cons1Matrix (permuteCols A π) = cons1Matrix (permuteCols B σ) := by
  rw [cons1Matrix_eq_sum, cons1Matrix_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow : permuteCols A π i = (permuteCols B σ i) ∘ (fun j ↦ σ.symm (f (π j))) := by
    ext j
    simp [permuteCols_apply, hfac]
  rw [hrow]
  exact cons1Row_comp_monotone_surjective (permuteCols B σ i) hexpand
    (σ.symm.surjective.comp (hf_surj.comp π.surjective))

/-- **Existence of expansion and global optimality of identical-column collapsing
(`arXiv:2206.08631`, Section 4.1, lines 321–324)**:
Given a factorization `A i j = B i (f j)` with `f : Fin n → Fin k` surjective:
1. Any permutation `σ` of `B` expands to a permutation `π` of `A` with `cons1(π(A)) = cons1(σ(B))`.
2. If `σ` minimizes `cons1` on `B`, its expansion `π` minimizes `cons1` on `A`. -/
theorem collapseIdenticalCols_optimal {m n k : ℕ} (A : BinaryMatrix m n) (B : BinaryMatrix m k)
    {f : Fin n → Fin k} (hf_surj : Function.Surjective f) (hfac : ∀ i j, A i j = B i (f j))
    (σ : Equiv.Perm (Fin k))
    (hopt : ∀ σ' : Equiv.Perm (Fin k),
      cons1Matrix (permuteCols B σ) ≤ cons1Matrix (permuteCols B σ')) :
    ∃ π : Equiv.Perm (Fin n),
      cons1Matrix (permuteCols A π) = cons1Matrix (permuteCols B σ) ∧
      ∀ π' : Equiv.Perm (Fin n),
        cons1Matrix (permuteCols A π) ≤ cons1Matrix (permuteCols A π') := by
  classical
  -- Step 1: Sort `Fin n` by `(σ.symm (f x)).val` to construct a monotone expansion `π`.
  obtain ⟨π, hmono_val⟩ := exists_perm_monotone_nat (fun x : Fin n ↦ (σ.symm (f x)).val)
  have hmono : Monotone (fun j : Fin n ↦ σ.symm (f (π j))) :=
    fun j₁ j₂ hle ↦ Fin.le_def.2 (hmono_val hle)
  have heq_cons : cons1Matrix (permuteCols A π) = cons1Matrix (permuteCols B σ) :=
    collapseIdenticalCols_cons1_eq A B hf_surj hfac σ π hmono
  refine ⟨π, heq_cons, fun π' ↦ ?_⟩
  -- Step 2: Pick one representative position per class in `Fin k` for `π'`, then sort those `k`
  -- positions to obtain `σ'` with `cons1(σ'(B)) ≤ cons1(π'(A))`.
  have hsurj' : Function.Surjective (fun j : Fin n ↦ f (π' j)) := hf_surj.comp π'.surjective
  choose rep hrep using hsurj'
  have hrep_inj : Function.Injective rep := fun c₁ c₂ h ↦ by
    have := congrArg (fun j ↦ f (π' j)) h
    simpa [hrep] using this
  obtain ⟨σ', hσ'_mono⟩ := exists_perm_monotone_nat (fun c : Fin k ↦ (rep c).val)
  let ι : Fin k → Fin n := fun j ↦ rep (σ' j)
  have hι_strict : StrictMono ι := by
    intro j₁ j₂ hlt
    have hle : rep (σ' j₁) ≤ rep (σ' j₂) := Fin.le_def.2 (hσ'_mono (le_of_lt hlt))
    have hne : rep (σ' j₁) ≠ rep (σ' j₂) := fun h ↦
      ne_of_lt hlt (σ'.injective (hrep_inj h))
    exact lt_of_le_of_ne hle hne
  have hle_cons : cons1Matrix (permuteCols B σ') ≤ cons1Matrix (permuteCols A π') := by
    rw [cons1Matrix_eq_sum, cons1Matrix_eq_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hrow : permuteCols B σ' i = (permuteCols A π' i) ∘ ι := by
      ext j
      simp [permuteCols_apply, hfac, ι, hrep]
    rw [hrow]
    exact cons1Row_comp_strictMono_le (permuteCols A π' i) hι_strict
  exact le_trans (by rw [heq_cons]; exact hopt σ') hle_cons

/-! ### Section 4.2: Lemma 2 (`lemma:hierarchical`) and C1P boundary results -/

/-- A subset of columns `C ⊆ Fin n` appears consecutively in `π(A)` iff its indicator row under `π`
has at most one block of consecutive ones (`arXiv:2206.08631`, Lemma 2). -/
@[expose] def ColsConsecutive {n : ℕ} (C : Finset (Fin n)) (π : Equiv.Perm (Fin n)) : Prop :=
  cons1Row (fun j : Fin n ↦ decide (π j ∈ C)) ≤ 1

/-- Equivalent interval characterization: a non-empty column set `C` appears consecutively under `π`
if and only if `{j | π j ∈ C}` is a contiguous interval `[a, b]`. -/
theorem colsConsecutive_iff_interval {n : ℕ} {C : Finset (Fin n)} (hC : C.Nonempty)
    (π : Equiv.Perm (Fin n)) :
    ColsConsecutive C π ↔
      ∃ a b : Fin n, a ≤ b ∧ ∀ j : Fin n, π j ∈ C ↔ a ≤ j ∧ j ≤ b := by
  let r : Fin n → Bool := fun j ↦ decide (π j ∈ C)
  have hpos : 0 < cons1Row r := by
    rw [cons1Row_pos_iff]
    obtain ⟨c, hc⟩ := hC
    exact ⟨π.symm c, by simp [r, hc]⟩
  constructor
  · intro hcons
    have hcard :
        (Finset.univ.filter fun pq : Fin n × Fin n ↦
          IsConsecutiveOnesBlock r pq.1 pq.2).card = 1 := by
      rw [card_isConsecutiveOnesBlock_eq_cons1Row]
      have hle : cons1Row r ≤ 1 := hcons
      omega
    obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_eq_one.1 hcard
    have hblock : IsConsecutiveOnesBlock r a b := by
      have : (a, b) ∈ Finset.univ.filter fun pq : Fin n × Fin n ↦
          IsConsecutiveOnesBlock r pq.1 pq.2 := by rw [hab]; simp
      exact (Finset.mem_filter.1 this).2
    refine ⟨a, b, hblock.1, fun j ↦ ⟨fun hj ↦ ?_, fun ⟨h1, h2⟩ ↦ by
      have := hblock.2.1 j h1 h2
      simpa [r] using this⟩⟩
    -- If `j` is outside `[a, b]`, its maximal block is a different block, contradicting `card = 1`.
    have hrj : r j = true := by simp [r, hj]
    -- Find start `p` of the maximal block containing `j`.
    have h_ex : ∃ p : Fin n, p ≤ j ∧ isBlockStart r p = true ∧
        ∀ x : Fin n, p ≤ x → x ≤ j → r x = true := by
      suffices h : ∀ d : ℕ, ∀ p : Fin n, p.val = d → p ≤ j →
          (∀ x : Fin n, p ≤ x → x ≤ j → r x = true) →
          ∃ p' : Fin n, p' ≤ j ∧ isBlockStart r p' = true ∧
            ∀ x : Fin n, p' ≤ x → x ≤ j → r x = true by
        exact h j.val j rfl le_rfl (fun x h1 h2 ↦ by
          have : x = j := le_antisymm h2 h1
          simpa [this] using hrj)
      intro d
      induction d with
      | zero =>
        intro p hp hple hall
        exact ⟨p, hple, (isBlockStart_eq_true_iff r p).2 ⟨hall p le_rfl hple, fun h ↦ by omega⟩,
          hall⟩
      | succ d ih =>
        intro p hp hple hall
        cases hprev : r ⟨p.val - 1, by omega⟩ with
        | false =>
          exact ⟨p, hple, (isBlockStart_eq_true_iff r p).2 ⟨hall p le_rfl hple, fun _ ↦ hprev⟩,
            hall⟩
        | true =>
          apply ih ⟨p.val - 1, by omega⟩ (by dsimp; omega)
            (le_trans (Fin.le_def.2 (by dsimp; omega)) hple)
          intro x h1 h2
          by_cases hx : x.val = p.val - 1
          · have : x = ⟨p.val - 1, by omega⟩ := Fin.ext hx
            simpa [this] using hprev
          · exact hall x (Fin.le_def.2 (by have := Fin.le_def.1 h1; dsimp at this; omega)) h2
    obtain ⟨p, hpj, hpstart, hpall⟩ := h_ex
    -- Extend `p` right to its block end `q`.
    have hq_ex : ∃ q : Fin n, IsConsecutiveOnesBlock r p q ∧ j ≤ q := by
      suffices h : ∀ d : ℕ, ∀ q : Fin n, n - q.val = d → j ≤ q →
          (∀ x : Fin n, p ≤ x → x ≤ q → r x = true) →
          ∃ q' : Fin n, IsConsecutiveOnesBlock r p q' ∧ j ≤ q' by
        exact h (n - j.val) j rfl le_rfl hpall
      intro d
      induction d with
      | zero => intro q hq _ _; omega
      | succ d ih =>
        intro q hq hjq hall
        by_cases hlt : q.val + 1 < n
        · cases hnext : r ⟨q.val + 1, hlt⟩ with
          | false =>
            exact ⟨q, ⟨le_trans hpj hjq, hall, ((isBlockStart_eq_true_iff r p).1 hpstart).2,
              fun _ ↦ hnext⟩, hjq⟩
          | true =>
            apply ih ⟨q.val + 1, hlt⟩ (by dsimp; omega)
              (le_trans hjq (Fin.le_def.2 (by dsimp; omega)))
            intro x h1 h2
            by_cases hx : x.val = q.val + 1
            · have : x = ⟨q.val + 1, hlt⟩ := Fin.ext hx
              simpa [this] using hnext
            · exact hall x h1 (Fin.le_def.2 (by have := Fin.le_def.1 h2; dsimp at this; omega))
        · exact ⟨q, ⟨le_trans hpj hjq, hall, ((isBlockStart_eq_true_iff r p).1 hpstart).2,
            fun h ↦ absurd h hlt⟩, hjq⟩
    obtain ⟨q, hpq, hjq⟩ := hq_ex
    have hpq_mem : (p, q) ∈ ({(a, b)} : Finset (Fin n × Fin n)) := by
      rw [← hab]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hpq⟩
    simp only [Finset.mem_singleton, Prod.mk.injEq] at hpq_mem
    exact ⟨hpq_mem.1 ▸ hpj, hpq_mem.2 ▸ hjq⟩
  · rintro ⟨a, b, hab, hiff⟩
    unfold ColsConsecutive
    change cons1Row r ≤ 1
    rw [cons1Row_eq_card_blockStarts]
    refine Finset.card_le_one.2 fun j₁ hj₁ j₂ hj₂ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isBlockStart_eq_true_iff] at hj₁ hj₂
    have h1 : j₁ = a := by
      have hr1 : a ≤ j₁ ∧ j₁ ≤ b := (hiff j₁).1 (by simpa [r] using hj₁.1)
      by_contra hne
      have hgt : a < j₁ := lt_of_le_of_ne hr1.1 (Ne.symm hne)
      have hpos : 0 < j₁.val := by have := Fin.lt_def.1 hgt; omega
      have hprev_in : a ≤ ⟨j₁.val - 1, by omega⟩ ∧ ⟨j₁.val - 1, by omega⟩ ≤ b := by
        constructor
        · exact Fin.le_def.2 (by have := Fin.lt_def.1 hgt; dsimp; omega)
        · exact le_trans (Fin.le_def.2 (by dsimp; omega)) hr1.2
      have htrue : r ⟨j₁.val - 1, by omega⟩ = true := by
        simp [r, (hiff _).2 hprev_in]
      have hfalse := hj₁.2 hpos
      rw [htrue] at hfalse
      contradiction
    have h2 : j₂ = a := by
      have hr2 : a ≤ j₂ ∧ j₂ ≤ b := (hiff j₂).1 (by simpa [r] using hj₂.1)
      by_contra hne
      have hgt : a < j₂ := lt_of_le_of_ne hr2.1 (Ne.symm hne)
      have hpos : 0 < j₂.val := by have := Fin.lt_def.1 hgt; omega
      have hprev_in : a ≤ ⟨j₂.val - 1, by omega⟩ ∧ ⟨j₂.val - 1, by omega⟩ ≤ b := by
        constructor
        · exact Fin.le_def.2 (by have := Fin.lt_def.1 hgt; dsimp; omega)
        · exact le_trans (Fin.le_def.2 (by dsimp; omega)) hr2.2
      have htrue : r ⟨j₂.val - 1, by omega⟩ = true := by
        simp [r, (hiff _).2 hprev_in]
      have hfalse := hj₂.2 hpos
      rw [htrue] at hfalse
      contradiction
    rw [h1, h2]

/-- Total number of `true` entries `p` in a binary matrix `A` (`arXiv:2206.08631`, Lemma 2). -/
@[expose] def numOnes {m n : ℕ} (A : BinaryMatrix m n) : ℕ :=
  ∑ i : Fin m, (Finset.univ.filter fun j ↦ A i j = true).card

/-- Column-set indicator extended to `Fin (n + 1)` (the appended zero column `Fin.last n` is not in
any column subset `C ⊆ Fin n`). -/
@[expose] def colSetIndicator {n : ℕ} (C : Finset (Fin n)) (j : Fin (n + 1)) : Bool :=
  if h : j.val < n then decide (⟨j.val, h⟩ ∈ C) else false

/-- Distance matrix `D_{i,j} = d_h(c_i, c_j) + (2p + 1) * ∑_{k=1}^q |𝟙_{C_k}(c_i) - 𝟙_{C_k}(c_j)|`
on `G(A')` from Lemma 2 (`lemma:hierarchical`, `arXiv:2206.08631`, line 340). -/
@[expose] def priorityDist {m n q : ℕ} (A : BinaryMatrix m n) (C : Fin q → Finset (Fin n))
    (j₁ j₂ : Fin (n + 1)) : ℕ :=
  colHammingDist (appendZeroCol A) j₁ j₂ +
    (2 * numOnes A + 1) *
      ∑ k : Fin q, if colSetIndicator (C k) j₁ ≠ colSetIndicator (C k) j₂ then 1 else 0

/-- Exact formula for the tour length under `priorityDist A C` in terms of `cons1Matrix` and the
`cons1Row` counts of the indicator rows `C k`. -/
theorem tourLength_priorityDist_eq {m n q : ℕ} (A : BinaryMatrix m n)
    (C : Fin q → Finset (Fin n)) (T : Equiv.Perm (Fin (n + 1))) :
    tourLength (priorityDist A C) T =
      2 * cons1Matrix (permuteCols A (extractPerm T)) +
        (2 * numOnes A + 1) *
          (2 * ∑ k : Fin q, cons1Row (fun j : Fin n ↦ decide (extractPerm T j ∈ C k))) := by
  have hsum :
      tourLength (priorityDist A C) T =
        tourLength (colHammingDist (appendZeroCol A)) T +
          (2 * numOnes A + 1) *
            ∑ k : Fin q,
              tourLength (fun j₁ j₂ ↦
                if colSetIndicator (C k) j₁ ≠ colSetIndicator (C k) j₂ then 1 else 0) T := by
    rw [tourLength_eq_sum, tourLength_eq_sum]
    simp_rw [tourLength_eq_sum]
    unfold priorityDist
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  rw [hsum, tourLength_hamming_eq_two_mul_cons1]
  congr 2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [tourLength_eq_embedTour_extractPerm, tourLength_eq_sum]
  have hrow := row_embedTour_transitions_eq_two_mul_cons1
    (fun j : Fin n ↦ decide (j ∈ C k)) (extractPerm T)
  refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans hrow
  simp only [colSetIndicator]
  split_ifs <;> rfl

/-- **Lemma 2 (`lemma:hierarchical`, `arXiv:2206.08631`, lines 335–360)**:
Let `A` be an `m × n` binary matrix with `p = numOnes A` ones, and let `C_1, …, C_q` be non-empty
sets of columns of `A` such that some column permutation makes every `C_k` consecutive.
For any minimum-length tour `T` of `G(A')` under `priorityDist A C`, the extracted permutation
`π = extractPerm T` satisfies:
1. For every `k : Fin q`, the columns in `C k` appear consecutively in `π(A)`.
2. Among all permutations `π'` satisfying (1), `π` minimizes `cons1(π(A))`. -/
theorem min_tour_priority_consecutive_and_optimal {m n q : ℕ} (A : BinaryMatrix m n)
    (C : Fin q → Finset (Fin n))
    (hC_ne : ∀ k : Fin q, (C k).Nonempty)
    (hfeas : ∃ π' : Equiv.Perm (Fin n), ∀ k : Fin q, ColsConsecutive (C k) π')
    (T : Equiv.Perm (Fin (n + 1)))
    (hmin : ∀ T' : Equiv.Perm (Fin (n + 1)),
      tourLength (priorityDist A C) T ≤ tourLength (priorityDist A C) T') :
    (∀ k : Fin q, ColsConsecutive (C k) (extractPerm T)) ∧
      ∀ π' : Equiv.Perm (Fin n), (∀ k : Fin q, ColsConsecutive (C k) π') →
        cons1Matrix (permuteCols A (extractPerm T)) ≤ cons1Matrix (permuteCols A π') := by
  set p := numOnes A
  have hcons_le_p : ∀ σ : Equiv.Perm (Fin n), cons1Matrix (permuteCols A σ) ≤ p := by
    intro σ
    calc cons1Matrix (permuteCols A σ)
        ≤ ∑ i : Fin m, (Finset.univ.filter fun j ↦ A i (σ j) = true).card :=
          cons1Matrix_le_card_ones (permuteCols A σ)
      _ = p := by
        unfold p numOnes
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        refine Finset.card_bij (fun j _ ↦ σ j) ?_ ?_ ?_
        · intro j hj; simpa using hj
        · intro j₁ _ j₂ _ heq; exact σ.injective heq
        · intro j hj; exact ⟨σ.symm j, by simpa using hj, σ.apply_symm_apply j⟩
  have hrow_pos : ∀ (k : Fin q) (σ : Equiv.Perm (Fin n)),
      1 ≤ cons1Row (fun j : Fin n ↦ decide (σ j ∈ C k)) := by
    intro k σ
    have hpos : 0 < cons1Row (fun j : Fin n ↦ decide (σ j ∈ C k)) := by
      rw [cons1Row_pos_iff]
      obtain ⟨c, hc⟩ := hC_ne k
      exact ⟨σ.symm c, by simp [hc]⟩
    omega
  have hrow_eq_one : ∀ (σ : Equiv.Perm (Fin n)), (∀ k : Fin q, ColsConsecutive (C k) σ) →
      (∑ k : Fin q, cons1Row (fun j : Fin n ↦ decide (σ j ∈ C k))) = q := by
    intro σ hσ
    have h1 : ∀ k : Fin q, cons1Row (fun j : Fin n ↦ decide (σ j ∈ C k)) = 1 := fun k ↦
      le_antisymm (hσ k) (hrow_pos k σ)
    simp [h1]
  -- Part (1): `extractPerm T` makes every `C k` consecutive.
  have hpart1 : ∀ k : Fin q, ColsConsecutive (C k) (extractPerm T) := by
    by_contra hnot
    push Not at hnot
    obtain ⟨k₀, hk₀⟩ := hnot
    unfold ColsConsecutive at hk₀
    have hk₀_ge : 2 ≤ cons1Row (fun j : Fin n ↦ decide (extractPerm T j ∈ C k₀)) := by omega
    have hsum_ge : q + 1 ≤ ∑ k : Fin q,
        cons1Row (fun j : Fin n ↦ decide (extractPerm T j ∈ C k)) := by
      have h1 : (∑ k : Fin q, if k = k₀ then 2 else 1) ≤
          ∑ k : Fin q, cons1Row (fun j : Fin n ↦ decide (extractPerm T j ∈ C k)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        split_ifs with hk
        · subst hk; exact hk₀_ge
        · exact hrow_pos k (extractPerm T)
      have h2 : (∑ k : Fin q, if k = k₀ then (2 : ℕ) else 1) = q + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
        simp only [↓reduceIte]
        have herase : (∑ x ∈ Finset.univ.erase k₀, if x = k₀ then (2 : ℕ) else 1) = q - 1 := by
          have : ∀ x ∈ Finset.univ.erase k₀, (if x = k₀ then (2 : ℕ) else 1) = 1 := by
            intro x hx
            simp [(Finset.mem_erase.1 hx).1]
          rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_erase_of_mem
            (Finset.mem_univ k₀), Finset.card_fin, smul_eq_mul, mul_one]
        rw [herase]
        have hqpos : 0 < q := Nat.zero_lt_of_lt k₀.isLt
        omega
      omega
    obtain ⟨π', hπ'⟩ := hfeas
    have hT_ge : 2 * (q + 1) * (2 * p + 1) ≤ tourLength (priorityDist A C) T := by
      rw [tourLength_priorityDist_eq]
      nlinarith
    have hT'_le : tourLength (priorityDist A C) (embedTour π') ≤
        2 * q * (2 * p + 1) + 2 * p := by
      rw [tourLength_priorityDist_eq, extractPerm_embedTour, hrow_eq_one π' hπ']
      have := hcons_le_p π'
      nlinarith
    have hle := hmin (embedTour π')
    nlinarith
  -- Part (2): `extractPerm T` minimizes `cons1` among all permutations satisfying (1).
  refine ⟨hpart1, fun π' hπ' ↦ ?_⟩
  have hle := hmin (embedTour π')
  rw [tourLength_priorityDist_eq, tourLength_priorityDist_eq, extractPerm_embedTour,
    hrow_eq_one (extractPerm T) hpart1, hrow_eq_one π' hπ'] at hle
  omega

/-- **Two-row C1P (`arXiv:2206.08631`, Section 4.2, line 363)**:
Every binary matrix with two rows has the consecutive ones property. -/
theorem two_row_hasC1P {n : ℕ} (A : BinaryMatrix 2 n) : HasC1P A := by
  classical
  -- Group columns into four buckets ordered `(false, false) < (true, false) < (true, true) <
  -- (false, true)`: row 0 is `true` on buckets `{1, 2}` and row 1 is `true` on buckets `{2, 3}`.
  let bucket : Fin n → ℕ := fun j ↦
    match A 0 j, A 1 j with
    | false, false => 0
    | true, false => 1
    | true, true => 2
    | false, true => 3
  obtain ⟨π, hmono⟩ := exists_perm_monotone_nat bucket
  refine ⟨π, ?_⟩
  rw [splitsMatrix_eq_zero_iff]
  intro i
  -- In any row `i : Fin 2`, `A i (π j) = true` holds on a contiguous range of `bucket (π j)`
  -- (`{1, 2}` for `i = 0`, `{2, 3}` for `i = 1`), hence at most one block start can occur.
  have hconvex : ∀ j₁ j₂ j₃ : Fin n, j₁ ≤ j₂ → j₂ ≤ j₃ →
      A i (π j₁) = true → A i (π j₃) = true → A i (π j₂) = true := by
    intro j₁ j₂ j₃ h12 h23 h1 h3
    have hb12 := hmono h12
    have hb23 := hmono h23
    fin_cases i
    · dsimp [bucket] at hb12 hb23
      cases h01 : A 0 (π j₁) <;> cases h11 : A 1 (π j₁) <;>
      cases h02 : A 0 (π j₂) <;> cases h12' : A 1 (π j₂) <;>
      cases h03 : A 0 (π j₃) <;> cases h13 : A 1 (π j₃) <;>
      simp_all
    · dsimp [bucket] at hb12 hb23
      cases h01 : A 0 (π j₁) <;> cases h11 : A 1 (π j₁) <;>
      cases h02 : A 0 (π j₂) <;> cases h12' : A 1 (π j₂) <;>
      cases h03 : A 0 (π j₃) <;> cases h13 : A 1 (π j₃) <;>
      simp_all
  rw [cons1Row_eq_card_blockStarts]
  refine Finset.card_le_one.2 fun j₁ hj₁ j₂ hj₂ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isBlockStart_eq_true_iff,
    permuteCols_apply] at hj₁ hj₂
  have hcontra : ∀ a b : Fin n,
      (A i (π a) = true ∧ ∀ h : 0 < a.val, A i (π ⟨a.val - 1, by omega⟩) = false) →
      (A i (π b) = true ∧ ∀ h : 0 < b.val, A i (π ⟨b.val - 1, by omega⟩) = false) →
      a < b → False := by
    intro a b ha hb hlt
    have hbpos : 0 < b.val := by have := Fin.lt_def.1 hlt; omega
    let bprev : Fin n := ⟨b.val - 1, by omega⟩
    have htrue : A i (π bprev) = true :=
      hconvex a bprev b (Fin.le_def.2 (by have := Fin.lt_def.1 hlt; dsimp [bprev]; omega))
        (Fin.le_def.2 (by dsimp [bprev]; omega)) ha.1 hb.1
    have hfalse : A i (π bprev) = false := hb.2 hbpos
    rw [htrue] at hfalse
    contradiction
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hcontra j₁ j₂ hj₁ hj₂ hlt
  · exact hcontra j₂ j₁ hj₂ hj₁ hlt

/-- **Three-row non-C1P counterexample (`arXiv:2206.08631`, Section 4.2, line 333)**:
There exists a binary matrix with 3 rows (namely the `3 × 3` matrix with columns `011`, `101`,
`110`, i.e., `A i j = decide (i ≠ j)`) that does not have the consecutive ones property. -/
theorem exists_three_row_not_hasC1P : ∃ A : BinaryMatrix 3 3, ¬ HasC1P A := by
  let A : BinaryMatrix 3 3 := fun i j ↦ decide (i ≠ j)
  refine ⟨A, ?_⟩
  rintro ⟨π, hsplits⟩
  rw [splitsMatrix_eq_zero_iff] at hsplits
  have hrow := hsplits (π 1)
  have h0 : A (π 1) (π 0) = true := by
    simp only [A, decide_eq_true_eq]
    exact fun h ↦ absurd (π.injective h) (by decide)
  have h1 : A (π 1) (π 1) = false := by
    simp [A]
  have h2 : A (π 1) (π 2) = true := by
    simp only [A, decide_eq_true_eq]
    exact fun h ↦ absurd (π.injective h) (by decide)
  have hs0 : isBlockStart (permuteCols A π (π 1)) 0 = true := by
    rw [isBlockStart_of_val_zero _ rfl, permuteCols_apply, h0]
  have hs2 : isBlockStart (permuteCols A π (π 1)) 2 = true := by
    rw [isBlockStart_of_pos _ (by decide : 0 < (2 : Fin 3).val), permuteCols_apply, h2,
      show (⟨(2 : Fin 3).val - 1, by omega⟩ : Fin 3) = 1 from rfl, permuteCols_apply, h1]
    rfl
  have hcard : 2 ≤ cons1Row (permuteCols A π (π 1)) := by
    rw [cons1Row_eq_card_blockStarts]
    have hsub : ({(0 : Fin 3), (2 : Fin 3)} : Finset (Fin 3)) ⊆
        Finset.univ.filter fun j ↦ isBlockStart (permuteCols A π (π 1)) j = true := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [hs0, hs2]
    have := Finset.card_le_card hsub
    simpa using this
  omega

/-- **Forcing two priority rows (`arXiv:2206.08631`, Section 4.2, lines 361–363)**:
Given any binary matrix `A` and two rows `i₁, i₂` each containing at least one `true` entry, the
TSP model of Lemma 2 with `C 0 = {j | A i₁ j = true}` and `C 1 = {j | A i₂ j = true}` produces a
permutation `π = extractPerm T` with `cons1(r_{i₁}^{π(A)}) = cons1(r_{i₂}^{π(A)}) = 1` that
minimizes `cons1(π(A))` among all such permutations. -/
theorem two_priority_rows_optimal {m n : ℕ} (A : BinaryMatrix m n) (i₁ i₂ : Fin m)
    (h₁ : ∃ j : Fin n, A i₁ j = true) (h₂ : ∃ j : Fin n, A i₂ j = true)
    (T : Equiv.Perm (Fin (n + 1)))
    (hmin : ∀ T' : Equiv.Perm (Fin (n + 1)),
      tourLength (priorityDist A
        (fun k : Fin 2 ↦ Finset.univ.filter fun j ↦ A (if k = 0 then i₁ else i₂) j = true)) T ≤
      tourLength (priorityDist A
        (fun k : Fin 2 ↦ Finset.univ.filter fun j ↦ A (if k = 0 then i₁ else i₂) j = true)) T') :
    cons1Row (permuteCols A (extractPerm T) i₁) = 1 ∧
    cons1Row (permuteCols A (extractPerm T) i₂) = 1 ∧
    ∀ π' : Equiv.Perm (Fin n),
      cons1Row (permuteCols A π' i₁) = 1 →
      cons1Row (permuteCols A π' i₂) = 1 →
      cons1Matrix (permuteCols A (extractPerm T)) ≤ cons1Matrix (permuteCols A π') := by
  let C : Fin 2 → Finset (Fin n) :=
    fun k ↦ Finset.univ.filter fun j ↦ A (if k = 0 then i₁ else i₂) j = true
  have hC_ne : ∀ k : Fin 2, (C k).Nonempty := by
    intro k
    fin_cases k
    · obtain ⟨j, hj⟩ := h₁; exact ⟨j, by simp [C, hj]⟩
    · obtain ⟨j, hj⟩ := h₂; exact ⟨j, by simp [C, hj]⟩
  have hrow_eq : ∀ (k : Fin 2) (σ : Equiv.Perm (Fin n)),
      (fun j : Fin n ↦ decide (σ j ∈ C k)) = permuteCols A σ (if k = 0 then i₁ else i₂) := by
    intro k σ
    ext j
    simp [C, permuteCols_apply]
  have hfeas : ∃ π' : Equiv.Perm (Fin n), ∀ k : Fin 2, ColsConsecutive (C k) π' := by
    let B : BinaryMatrix 2 n := fun k j ↦ A (if k = 0 then i₁ else i₂) j
    obtain ⟨π', hπ'⟩ := two_row_hasC1P B
    rw [splitsMatrix_eq_zero_iff] at hπ'
    refine ⟨π', fun k ↦ ?_⟩
    unfold ColsConsecutive
    rw [hrow_eq k π']
    exact hπ' k
  obtain ⟨hp1, hp2⟩ := min_tour_priority_consecutive_and_optimal A C hC_ne hfeas T hmin
  have hcons1 : cons1Row (permuteCols A (extractPerm T) i₁) = 1 := by
    have hle : cons1Row (permuteCols A (extractPerm T) i₁) ≤ 1 := by
      have := hp1 0
      unfold ColsConsecutive at this
      simpa [hrow_eq 0 (extractPerm T)] using this
    have hpos : 0 < cons1Row (permuteCols A (extractPerm T) i₁) := by
      rw [cons1Row_pos_iff]
      obtain ⟨j, hj⟩ := h₁
      exact ⟨(extractPerm T).symm j, by simp [hj]⟩
    omega
  have hcons2 : cons1Row (permuteCols A (extractPerm T) i₂) = 1 := by
    have hle : cons1Row (permuteCols A (extractPerm T) i₂) ≤ 1 := by
      have := hp1 1
      unfold ColsConsecutive at this
      simpa [hrow_eq 1 (extractPerm T)] using this
    have hpos : 0 < cons1Row (permuteCols A (extractPerm T) i₂) := by
      rw [cons1Row_pos_iff]
      obtain ⟨j, hj⟩ := h₂
      exact ⟨(extractPerm T).symm j, by simp [hj]⟩
    omega
  refine ⟨hcons1, hcons2, fun π' hπ1 hπ2 ↦ hp2 π' fun k ↦ ?_⟩
  unfold ColsConsecutive
  rw [hrow_eq k π']
  fin_cases k
  · simp [hπ1]
  · simp [hπ2]

end Papers.arxiv_2206_08631
