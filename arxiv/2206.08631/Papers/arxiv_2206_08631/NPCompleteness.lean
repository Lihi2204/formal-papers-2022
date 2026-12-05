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
public import Papers.arxiv_2206_08631.CubicHamPath
public import CslibFrontier.Computability.Complexity.Reduction
public import Mathlib.Combinatorics.SimpleGraph.Finite
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup

/-!
# Theorem 1: NP-Completeness of Consecutive Block Minimization on (2,3)-Matrices

This module formalizes Section 3, Theorem 1 of `arXiv:2206.08631`:
`CONSECUTIVE BLOCK MINIMIZATION` is `NP`-complete even when restricted to binary matrices with
exactly two ones per row and three ones per column.

We formalize both:
1. The paper's pure graph-theoretic equivalence on Mathlib `SimpleGraph`: a finite simple graph
   `G` on `Fin n` (`n ≥ 1`, `n - 1 ≤ 2 * m`) has a Hamiltonian path if and only if its vertex–edge
   incidence matrix `incidenceMatrix G e` admits a column permutation `π` with
   `cons1Matrix (permuteCols (incidenceMatrix G e) π) ≤ 2 * m - (n - 1)`.
2. The full complexity-theoretic `NP`-completeness results
   `ConsecutiveBlockMinimization23_npComplete` and `ConsecutiveBlockMinimization_npComplete` in
   `Cslib.Complexity.NPComplete`, obtained by polynomial-time reduction from `CubicHamPath`.

## Main definitions

- `CBMInstance`, `encCBMInstance`: decision instances `(A, k)` of Consecutive Block Minimization.
- `CBMInstance.IsRectangular`, `CBMInstance.IsTwoThreeMatrix`: rectangular and `(2, 3)`-matrix
  predicates.
- `ConsecutiveBlockMinimization`, `ConsecutiveBlockMinimization23`: the unrestricted and
  `(2, 3)`-restricted decision languages.
- `incidenceMatrix`: vertex–edge incidence `BinaryMatrix` of a finite Mathlib `SimpleGraph`.
- `cubicGraphToCBM23`: polynomial-time incidence-matrix reduction from `CubicHamPath`.

## Main results

- `cons1Row_of_two_ones`: a row with exactly two ones at positions `a ≠ b` has `cons1Row = 1` iff
  `a` and `b` are adjacent columns, and `2` otherwise.
- `incidenceMatrix_two_ones_per_row`, `incidenceMatrix_three_ones_per_col`.
- `hamPath_iff_incidence_cons1_le`: exact bijection between Hamiltonian paths of a simple graph
  and column permutations achieving `≤ 2 * m - (n - 1)` consecutive-ones blocks.
- `ConsecutiveBlockMinimization.mem_NP`, `ConsecutiveBlockMinimization23.mem_NP`.
- `ConsecutiveBlockMinimization23_npComplete` (Theorem 1 of `arXiv:2206.08631`) and
  `ConsecutiveBlockMinimization_npComplete`.
-/

public section

namespace Papers.arxiv_2206_08631

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Part 1: Pure `SimpleGraph` incidence-matrix equivalence (`main.tex`, L257–277) -/

/-- A row with exactly two `true` entries at distinct indices `a ≠ b` has `1` consecutive-ones
block if `a` and `b` are adjacent (`a.val + 1 = b.val ∨ b.val + 1 = a.val`), and `2` otherwise. -/
theorem cons1Row_of_two_ones {n : ℕ} {r : Fin n → Bool} {a b : Fin n} (hab : a ≠ b)
    (hr : ∀ j : Fin n, r j = true ↔ j = a ∨ j = b) :
    cons1Row r = if a.val + 1 = b.val ∨ b.val + 1 = a.val then 1 else 2 := by
  have hba : ∀ {x y : Fin n}, x ≠ y → (∀ j, r j = true ↔ j = x ∨ j = y) → x.val < y.val →
      cons1Row r = if x.val + 1 = y.val then 1 else 2 := by
    intro x y hxy hrx hlt
    have hx_t : r x = true := (hrx x).2 (Or.inl rfl)
    have hy_t : r y = true := (hrx y).2 (Or.inr rfl)
    have hx_start : isBlockStart r x = true := by
      rw [isBlockStart_eq_true_iff]
      refine ⟨hx_t, fun h0 ↦ Bool.eq_false_iff.2 fun ht ↦ ?_⟩
      rcases (hrx ⟨x.val - 1, by omega⟩).1 ht with heq | heq <;>
        have := congrArg Fin.val heq <;> dsimp at this <;> omega
    have hother : ∀ j : Fin n, j ≠ x → j ≠ y → isBlockStart r j = false := by
      intro j hjx hjy
      have hf : r j = false := Bool.eq_false_iff.2 fun ht ↦ by
        rcases (hrx j).1 ht with rfl | rfl
        · exact hjx rfl
        · exact hjy rfl
      exact isBlockStart_of_false hf
    have hy_start : isBlockStart r y = decide (x.val + 1 ≠ y.val) := by
      have hy_pos : 0 < y.val := by omega
      rw [isBlockStart_of_pos r hy_pos, hy_t, Bool.true_and]
      by_cases hadj : x.val + 1 = y.val
      · have hprev : (⟨y.val - 1, by omega⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
        rw [hprev, hx_t]; simp [hadj]
      · have hprev_f : r ⟨y.val - 1, by omega⟩ = false := Bool.eq_false_iff.2 fun ht ↦ by
          rcases (hrx ⟨y.val - 1, by omega⟩).1 ht with heq | heq <;>
            have := congrArg Fin.val heq <;> dsimp at this <;> omega
        rw [hprev_f]; simp [hadj]
    rw [cons1Row_eq_card_blockStarts]
    by_cases hadj : x.val + 1 = y.val
    · simp only [hadj, ↓reduceIte]
      have hfilt : (Finset.univ.filter fun j : Fin n ↦ isBlockStart r j = true) = {x} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hj
          by_contra hjx
          by_cases hjy : j = y
          · subst hjy; simp [hy_start, hadj] at hj
          · simp [hother j hjx hjy] at hj
        · rintro rfl; exact hx_start
      rw [hfilt, Finset.card_singleton]
    · simp only [hadj, ↓reduceIte]
      have hfilt : (Finset.univ.filter fun j : Fin n ↦ isBlockStart r j = true) = {x, y} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hj
          by_cases hjx : j = x
          · exact Or.inl hjx
          · by_cases hjy : j = y
            · exact Or.inr hjy
            · simp [hother j hjx hjy] at hj
        · rintro (rfl | rfl)
          · exact hx_start
          · simp [hy_start, hadj]
      rw [hfilt, Finset.card_pair hxy]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
  · have hno : ¬(b.val + 1 = a.val) := by omega
    simpa [hno] using hba hab hr hlt
  · have hno : ¬(a.val + 1 = b.val) := by omega
    have hr' : ∀ j, r j = true ↔ j = b ∨ j = a := fun j ↦ (hr j).trans or_comm
    simpa [hno] using hba hab.symm hr' hgt

/-- Vertex–edge incidence matrix of a simple graph `G` on `Fin n`, with rows indexed by an
enumeration `e : Fin m ≃ G.edgeFinset`. -/
@[expose] def incidenceMatrix {m n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin m ≃ G.edgeFinset) : BinaryMatrix m n :=
  fun i j ↦ decide (j ∈ (e i).1)

/-- Every row of `incidenceMatrix G e` contains exactly 2 ones (since each edge of a simple graph
consists of two distinct vertices). -/
theorem incidenceMatrix_two_ones_per_row {m n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin m ≃ G.edgeFinset) (i : Fin m) :
    (Finset.univ.filter fun j : Fin n ↦ incidenceMatrix G e i j = true).card = 2 := by
  have he : (e i).1 ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.1 (e i).2
  rcases hpair : (e i).1 with ⟨u, v⟩
  rw [hpair] at he
  have huv : u ≠ v := G.ne_of_adj he
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ incidenceMatrix G e i j = true) = {u, v} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, incidenceMatrix, hpair,
      decide_eq_true_eq, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
  rw [hfilt]
  exact Finset.card_pair huv

/-- Every column of `incidenceMatrix G e` for a 3-regular graph `G` contains exactly 3 ones. -/
theorem incidenceMatrix_three_ones_per_col {m n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (e : Fin m ≃ G.edgeFinset) (j : Fin n) :
    (Finset.univ.filter fun i : Fin m ↦ incidenceMatrix G e i j = true).card = 3 := by
  have hbij : (Finset.univ.filter fun i : Fin m ↦ incidenceMatrix G e i j = true).card =
      (G.neighborFinset j).card := by
    refine Finset.card_bij (fun i hi ↦ ?_) ?_ ?_ ?_
    · have hj : j ∈ (e i).1 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, incidenceMatrix,
          decide_eq_true_eq] at hi
        exact hi
      exact Sym2.Mem.other hj
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, incidenceMatrix,
        decide_eq_true_eq] at hi
      have hmem : (e i).1 ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.1 (e i).2
      have hspec : s(j, Sym2.Mem.other hi) = (e i).1 := Sym2.other_spec hi
      rw [← hspec] at hmem
      exact (G.mem_neighborFinset j _).2 hmem
    · intro i1 hi1 i2 hi2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, incidenceMatrix,
        decide_eq_true_eq] at hi1 hi2
      have h1 : s(j, Sym2.Mem.other hi1) = (e i1).1 := Sym2.other_spec hi1
      have h2 : s(j, Sym2.Mem.other hi2) = (e i2).1 := Sym2.other_spec hi2
      apply e.injective
      apply Subtype.ext
      rw [← h1, ← h2, heq]
    · intro w hw
      have hadj : G.Adj j w := (G.mem_neighborFinset j w).1 hw
      have hedge : s(j, w) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.2 hadj
      let i := e.symm ⟨s(j, w), hedge⟩
      have hei : (e i).1 = s(j, w) := by simp [i]
      have hi : i ∈ Finset.univ.filter fun i : Fin m ↦ incidenceMatrix G e i j = true := by
        simp [incidenceMatrix, hei]
      refine ⟨i, hi, ?_⟩
      have hj : j ∈ (e i).1 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, incidenceMatrix,
          decide_eq_true_eq] at hi
        exact hi
      have hspec : s(j, Sym2.Mem.other hj) = s(j, w) := (Sym2.other_spec hj).trans hei
      exact (Sym2.eq_iff.1 hspec).elim (fun h ↦ h.2) (fun h ↦ absurd h.1 (G.ne_of_adj hadj))
  rw [hbij, ← SimpleGraph.degree, hreg j]

/-- Core graph-theoretic equivalence from Theorem 1 (`arXiv:2206.08631`, Section 3, proof lines
261–276): for a simple graph `G` on `Fin n` with `m` edges satisfying `n - 1 ≤ 2 * m`, a column
permutation `π` yields a Hamiltonian path `π 0, …, π (n - 1)` in `G` if and only if
`cons1Matrix (permuteCols (incidenceMatrix G e) π) ≤ 2 * m - (n - 1)`. -/
theorem hamPath_perm_iff_incidence_cons1_le {m n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin m ≃ G.edgeFinset) (hbound : n - 1 ≤ 2 * m) (π : Equiv.Perm (Fin n)) :
    (∀ k (hk : k + 1 < n), G.Adj (π ⟨k, by omega⟩) (π ⟨k + 1, hk⟩)) ↔
      cons1Matrix (permuteCols (incidenceMatrix G e) π) ≤ 2 * m - (n - 1) := by
  classical
  let A := permuteCols (incidenceMatrix G e) π
  let adjRows : Finset (Fin m) := Finset.univ.filter fun i ↦ cons1Row (A i) = 1
  -- Every row has `cons1Row = 1` or `2`, so `cons1Matrix A + adjRows.card = 2 * m`.
  have hrow_val : ∀ i : Fin m,
      cons1Row (A i) = 1 ∨ cons1Row (A i) = 2 := by
    intro i
    have he : (e i).1 ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.1 (e i).2
    rcases hpair : (e i).1 with ⟨u, v⟩
    rw [hpair] at he
    have huv : u ≠ v := G.ne_of_adj he
    have hne : π.symm u ≠ π.symm v := fun h ↦ huv (π.symm.injective h)
    have hcons : cons1Row (A i) =
        if (π.symm u).val + 1 = (π.symm v).val ∨ (π.symm v).val + 1 = (π.symm u).val then 1
        else 2 := by
      refine cons1Row_of_two_ones hne fun j ↦ ?_
      simp only [A, permuteCols_apply, incidenceMatrix, hpair, decide_eq_true_eq, Sym2.mem_iff,
        Equiv.eq_symm_apply]
    rw [hcons]; split_ifs <;> simp
  have hsum : cons1Matrix A + adjRows.card = 2 * m := by
    have hstep : ∀ i : Fin m, cons1Row (A i) + (if i ∈ adjRows then 1 else 0) = 2 := by
      intro i
      rcases hrow_val i with h1 | h2
      · simp [adjRows, h1]
      · simp [adjRows, h2]
    have htot := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hstep i
    rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, Nat.mul_comm] at htot
    simpa [cons1Matrix_eq_sum, adjRows, Finset.filter_mem_eq_inter] using htot
  -- Characterize `i ∈ adjRows` via `∃ k, k + 1 < n ∧ (e i).1 = s(π k, π (k + 1))`.
  have hadjRow_iff : ∀ i : Fin m,
      i ∈ adjRows ↔ ∃ k, ∃ hk : k + 1 < n, (e i).1 = s(π ⟨k, by omega⟩, π ⟨k + 1, hk⟩) := by
    intro i
    simp only [adjRows, Finset.mem_filter, Finset.mem_univ, true_and]
    have he : (e i).1 ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.1 (e i).2
    rcases hpair : (e i).1 with ⟨u, v⟩
    rw [hpair] at he
    have huv : u ≠ v := G.ne_of_adj he
    have hne : π.symm u ≠ π.symm v := fun h ↦ huv (π.symm.injective h)
    have hcons : cons1Row (A i) =
        if (π.symm u).val + 1 = (π.symm v).val ∨ (π.symm v).val + 1 = (π.symm u).val then 1
        else 2 := by
      refine cons1Row_of_two_ones hne fun j ↦ ?_
      simp only [A, permuteCols_apply, incidenceMatrix, hpair, decide_eq_true_eq, Sym2.mem_iff,
        Equiv.eq_symm_apply]
    rw [hcons]
    constructor
    · intro h1
      have hcond : (π.symm u).val + 1 = (π.symm v).val ∨ (π.symm v).val + 1 = (π.symm u).val := by
        by_contra hc; simp [hc] at h1
      rcases hcond with h | h
      · refine ⟨(π.symm u).val, by omega, ?_⟩
        have hA : (⟨(π.symm u).val, by omega⟩ : Fin n) = π.symm u := Fin.ext rfl
        have hB : (⟨(π.symm u).val + 1, by omega⟩ : Fin n) = π.symm v := Fin.ext h
        rw [hA, hB, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      · refine ⟨(π.symm v).val, by omega, ?_⟩
        have hA : (⟨(π.symm v).val, by omega⟩ : Fin n) = π.symm v := Fin.ext rfl
        have hB : (⟨(π.symm v).val + 1, by omega⟩ : Fin n) = π.symm u := Fin.ext h
        rw [hA, hB, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Sym2.eq_swap]
    · rintro ⟨k, hk, hseq⟩
      rcases Sym2.eq_iff.1 hseq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · simp
  -- Count `adjRows` via bijection with positions `k : Fin (n - 1)` where `G.Adj (π k) (π (k+1))`.
  let goodPos : Finset (Fin (n - 1)) := Finset.univ.filter fun k ↦
    G.Adj (π ⟨k.val, by omega⟩) (π ⟨k.val + 1, by omega⟩)
  have hcard_eq : adjRows.card = goodPos.card := by
    refine Finset.card_bij (fun i hi ↦ ?_) ?_ ?_ ?_
    · have hex := (hadjRow_iff i).1 hi
      exact ⟨hex.choose, by have := hex.choose_spec.choose; omega⟩
    · intro i hi
      simp only [goodPos, Finset.mem_filter, Finset.mem_univ, true_and]
      have hex := (hadjRow_iff i).1 hi
      have heq := hex.choose_spec.choose_spec
      have hedge : (e i).1 ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.1 (e i).2
      rw [heq] at hedge
      exact hedge
    · intro i1 hi1 i2 hi2 hval
      have hex1 := (hadjRow_iff i1).1 hi1
      have hex2 := (hadjRow_iff i2).1 hi2
      have hk_eq : hex1.choose = hex2.choose := congrArg Fin.val hval
      apply e.injective
      apply Subtype.ext
      rw [hex1.choose_spec.choose_spec, hex2.choose_spec.choose_spec]
      simp [hk_eq]
    · intro k hk
      simp only [goodPos, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hedge : s(π ⟨k.val, by omega⟩, π ⟨k.val + 1, by omega⟩) ∈ G.edgeFinset :=
        SimpleGraph.mem_edgeFinset.2 hk
      let i := e.symm ⟨s(π ⟨k.val, by omega⟩, π ⟨k.val + 1, by omega⟩), hedge⟩
      have hei : (e i).1 = s(π ⟨k.val, by omega⟩, π ⟨k.val + 1, by omega⟩) := by simp [i]
      have hi : i ∈ adjRows := (hadjRow_iff i).2 ⟨k.val, by omega, hei⟩
      refine ⟨i, hi, Fin.ext ?_⟩
      have hex := (hadjRow_iff i).1 hi
      have hseq := hex.choose_spec.choose_spec.symm.trans hei
      rcases Sym2.eq_iff.1 hseq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hval : hex.choose = k.val := congrArg Fin.val (π.injective h1)
        exact hval
      · have hv1 := congrArg Fin.val (π.injective h1)
        have hv2 := congrArg Fin.val (π.injective h2)
        dsimp at hv1 hv2; omega
  have hle_iff : cons1Matrix A ≤ 2 * m - (n - 1) ↔ goodPos.card = n - 1 := by
    have hcard_le : goodPos.card ≤ n - 1 := by
      simpa using Finset.card_le_univ goodPos
    omega
  rw [hle_iff]
  constructor
  · intro hpath
    have hall : goodPos = Finset.univ := by
      ext k
      simp only [goodPos, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hpath k.val (by omega)
    simp [hall]
  · intro hcard k hk
    have hall : goodPos = Finset.univ := Finset.eq_univ_of_card goodPos (by simpa using hcard)
    have hmem : (⟨k, by omega⟩ : Fin (n - 1)) ∈ goodPos := by rw [hall]; exact Finset.mem_univ _
    simpa [goodPos] using hmem

/-- For any 3-regular finite simple graph `G` on `Fin n`, `n - 1 ≤ 2 * G.edgeFinset.card`. -/
theorem sub_one_le_two_mul_card_edges_of_cubic {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) :
    n - 1 ≤ 2 * G.edgeFinset.card := by
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : Fin n, G.degree v = 3 * n := by
    simp [hreg.degree_eq, Nat.mul_comm]
  omega

/-- Pure graph-theoretic form of Theorem 1's reduction (`arXiv:2206.08631`, Section 3): a 3-regular
finite simple graph `G` on `Fin n` admits a Hamiltonian-path vertex ordering iff its `(2, 3)`
incidence matrix admits a column permutation with `≤ 2 * m - (n - 1)` consecutive-ones blocks. -/
theorem cubic_hamPath_iff_incidence_cons1_le {m n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (e : Fin m ≃ G.edgeFinset) :
    (∃ π : Equiv.Perm (Fin n), ∀ k (hk : k + 1 < n), G.Adj (π ⟨k, by omega⟩) (π ⟨k + 1, hk⟩)) ↔
      ∃ π : Equiv.Perm (Fin n),
        cons1Matrix (permuteCols (incidenceMatrix G e) π) ≤ 2 * m - (n - 1) := by
  have hm : m = G.edgeFinset.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr e
  have hb : n - 1 ≤ 2 * m := by
    rw [hm]; exact sub_one_le_two_mul_card_edges_of_cubic G hreg
  exact exists_congr fun π ↦ hamPath_perm_iff_incidence_cons1_le G e hb π

/-! ### Part 2: Decision problem `CBMInstance`, encoding, and `NP` membership -/

/-- A decision instance `(A, k)` of `CONSECUTIVE BLOCK MINIMIZATION` (`arXiv:2206.08631`,
Section 3): `rows` encodes the rows of the binary matrix `A`, and `bound` is the integer threshold
`k`. -/
@[ext]
structure CBMInstance where
  /-- Rows of the binary matrix `A`. -/
  rows : List (List Bool)
  /-- Upper bound `k` on the total number of blocks of consecutive ones. -/
  bound : ℕ

/-- Column count of a `CBMInstance` (the length of its first row, or `0` if there are no rows). -/
@[expose] def CBMInstance.numCols (x : CBMInstance) : ℕ :=
  (x.rows.headD []).length

/-- A `CBMInstance` is rectangular when every row has length `x.numCols`. -/
@[expose] def CBMInstance.IsRectangular (x : CBMInstance) : Prop :=
  ∀ r ∈ x.rows, r.length = x.numCols

/-- View a `CBMInstance` as a `BinaryMatrix x.rows.length x.numCols`. -/
@[expose] def CBMInstance.toBinaryMatrix (x : CBMInstance) :
    BinaryMatrix x.rows.length x.numCols :=
  fun i j ↦ (x.rows[i.val]'i.isLt).getD j.val false

/-- A `CBMInstance` is a `(2, 3)`-matrix when it is rectangular, every row contains exactly two
ones, and every column contains exactly three ones (`arXiv:2206.08631`, Theorem 1). -/
@[expose] def CBMInstance.IsTwoThreeMatrix (x : CBMInstance) : Prop :=
  x.IsRectangular ∧
    (∀ r ∈ x.rows, r.countP id = 2) ∧
    (∀ j < x.numCols, x.rows.countP (fun r ↦ r.getD j false) = 3)

/-- Equivalence between `CBMInstance` and `List (List Bool) × ℕ` for canonical polynomial-time
bit-string encoding. -/
@[expose] def cbmToPair : CBMInstance ≃ List (List Bool) × ℕ where
  toFun x := (x.rows, x.bound)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical bit-string encoding of `CBMInstance`: framed list of framed Boolean rows paired with
the binary-encoded threshold `bound`. -/
@[expose] def encCBMInstance : CBMInstance ↪ List Bool :=
  cbmToPair.toEmbedding.trans (encPair (encList (encList encBool)) encNat)

/-- Unrestricted `CONSECUTIVE BLOCK MINIMIZATION` decision language (`arXiv:2206.08631`, Section 3):
rectangular binary matrices `A` and thresholds `k` admitting a column permutation `π` with
`cons1Matrix (permuteCols A π) ≤ k`. -/
@[expose] def ConsecutiveBlockMinimization : Set CBMInstance :=
  {x | x.IsRectangular ∧ ∃ π : Equiv.Perm (Fin x.numCols),
    cons1Matrix (permuteCols x.toBinaryMatrix π) ≤ x.bound}

/-- `(2, 3)`-restricted `CONSECUTIVE BLOCK MINIMIZATION` decision language (`arXiv:2206.08631`,
Theorem 1): binary matrices with two ones per row and three ones per column admitting a column
permutation `π` with `cons1Matrix (permuteCols A π) ≤ k`. -/
@[expose] def ConsecutiveBlockMinimization23 : Set CBMInstance :=
  {x | x.IsTwoThreeMatrix ∧ x ∈ ConsecutiveBlockMinimization}

/-! ### Executable checks and polynomial-time `NP` verifiers -/

/-- Executable count of consecutive-ones blocks in a Boolean row `r`, matching `cons1Row`. -/
@[expose] def rowCons1Bool (r : List Bool) : ℕ :=
  (List.range r.length).countP fun i ↦
    r.getD i false && (decide (i = 0) || !r.getD (i - 1) false)

private theorem rowCons1Bool_eq_cons1Row {n : ℕ} (r : List Bool) (hr : r.length = n) :
    rowCons1Bool r = cons1Row (fun j : Fin n ↦ r.getD j.val false) := by
  unfold rowCons1Bool
  rw [cons1Row_eq_card_blockStarts]
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine Finset.card_bij (fun i hi ↦ ⟨i, ?_⟩) ?_ ?_ ?_
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hi; omega
  · intro i hi
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isBlockStart_eq_true_iff]
    refine ⟨hi.2.1, fun h0 ↦ hi.2.2.resolve_left (by omega)⟩
  · intro i1 _ i2 _ heq; exact congrArg Fin.val heq
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isBlockStart_eq_true_iff] at hj
    refine ⟨j.val, ?_, Fin.ext rfl⟩
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    refine ⟨by omega, hj.1, ?_⟩
    by_cases h0 : j.val = 0
    · exact Or.inl h0
    · exact Or.inr (hj.2 (by omega))

/-- Executable total `cons1` count of `x` under column ordering `p : List ℕ`. -/
@[expose] def totalCons1Ordering (x : CBMInstance) (p : List ℕ) : ℕ :=
  (x.rows.map fun r ↦ rowCons1Bool (p.map fun j ↦ r.getD j false)).sum

/-- Executable rectangularity check. -/
@[expose] def isRectangularBool (x : CBMInstance) : Bool :=
  x.rows.all fun r ↦ decide (r.length = x.numCols)

/-- Executable `(2, 3)`-matrix check. -/
@[expose] def isTwoThreeBool (x : CBMInstance) : Bool :=
  isRectangularBool x &&
    (x.rows.all fun r ↦ decide (r.countP id = 2)) &&
    ((List.range x.numCols).all fun j ↦ decide (x.rows.countP (fun r ↦ r.getD j false) = 3))

theorem isRectangularBool_eq_true_iff (x : CBMInstance) :
    isRectangularBool x = true ↔ x.IsRectangular := by
  simp [isRectangularBool, CBMInstance.IsRectangular]

theorem isTwoThreeBool_eq_true_iff (x : CBMInstance) :
    isTwoThreeBool x = true ↔ x.IsTwoThreeMatrix := by
  simp [isTwoThreeBool, CBMInstance.IsTwoThreeMatrix, isRectangularBool_eq_true_iff, and_assoc]

private theorem exists_perm_iff_exists_ordering (n : ℕ) (P : Equiv.Perm (Fin n) → Prop) :
    (∃ π : Equiv.Perm (Fin n), P π) ↔
      ∃ p : List ℕ, p.Nodup ∧ (∀ v, v ∈ p ↔ v ∈ List.range n) ∧
        ∃ π : Equiv.Perm (Fin n), (∀ j : Fin n, p.getD j.val 0 = (π j).val) ∧ P π := by
  constructor
  · rintro ⟨π, hP⟩
    let p : List ℕ := (List.finRange n).map fun j ↦ (π j).val
    refine ⟨p, ?_, ?_, π, ?_, hP⟩
    · exact (List.nodup_finRange n).map fun a b h ↦ π.injective (Fin.ext h)
    · intro v
      simp only [p, List.mem_map, List.mem_finRange, true_and, List.mem_range]
      constructor
      · rintro ⟨j, rfl⟩; exact (π j).isLt
      · intro hv; exact ⟨π.symm ⟨v, hv⟩, by simp⟩
    · intro j
      have hlt : j.val < p.length := by simp [p]
      rw [List.getD_eq_getElem _ _ hlt]
      simp [p]
  · rintro ⟨_, _, _, π, _, hP⟩; exact ⟨π, hP⟩

private theorem list_sum_eq_fin_sum : ∀ l : List ℕ, l.sum = ∑ i : Fin l.length, l[i.val]
  | [] => by simp
  | a :: t => by
    simp only [List.sum_cons, List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ]
    rw [list_sum_eq_fin_sum t]

private theorem totalCons1Ordering_eq_cons1Matrix (x : CBMInstance) {p : List ℕ}
    (hnd : p.Nodup) (hcov : ∀ v, v ∈ p ↔ v ∈ List.range x.numCols) :
    ∃ π : Equiv.Perm (Fin x.numCols),
      (∀ j : Fin x.numCols, p.getD j.val 0 = (π j).val) ∧
      totalCons1Ordering x p = cons1Matrix (permuteCols x.toBinaryMatrix π) := by
  have hlen : p.length = x.numCols := by
    rw [← List.toFinset_card_of_nodup hnd]
    have hset : p.toFinset = (List.range x.numCols).toFinset := by
      ext v; simp [hcov]
    rw [hset, List.toFinset_card_of_nodup List.nodup_range, List.length_range]
  let f : Fin x.numCols → Fin x.numCols := fun j ↦
    ⟨p[j.val]'(by omega), List.mem_range.1 ((hcov _).1 (List.getElem_mem (by omega)))⟩
  have hinj : Function.Injective f := fun a b hab ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 (congrArg Fin.val hab))
  let π : Equiv.Perm (Fin x.numCols) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)
  have hπ : ∀ j : Fin x.numCols, p.getD j.val 0 = (π j).val := fun j ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]; rfl
  refine ⟨π, hπ, ?_⟩
  unfold totalCons1Ordering
  rw [cons1Matrix_eq_sum, list_sum_eq_fin_sum]
  refine Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun i ↦ ?_
  simp only [List.getElem_map, finCongr_apply]
  rw [rowCons1Bool_eq_cons1Row (n := x.numCols) _ (by simp [hlen])]
  congr 1
  funext j
  have hlt :
      j.val < (p.map fun k ↦ (x.rows[i.val]'(by simpa using i.isLt)).getD k false).length := by
    simp [hlen]
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_map]
  simp [permuteCols_apply, CBMInstance.toBinaryMatrix, π, f]

/-! ### Polynomial-time certificates for `CBMInstance` projections and verifiers -/

private theorem computableInPolyTime_cbmRows :
    ComputableInPolyTime CBMInstance.rows encCBMInstance (encList (encList encBool)) :=
  (fst (encList (encList encBool)) encNat).comp
    (of_eq (f := cbmToPair) (encIn := encCBMInstance)
      (encOut := encPair (encList (encList encBool)) encNat) fun _ ↦ rfl)

private theorem computableInPolyTime_cbmBound :
    ComputableInPolyTime CBMInstance.bound encCBMInstance encNat :=
  (snd (encList (encList encBool)) encNat).comp
    (of_eq (f := cbmToPair) (encIn := encCBMInstance)
      (encOut := encPair (encList (encList encBool)) encNat) fun _ ↦ rfl)

private theorem computableInPolyTime_cbmMk {γ : Type} {enc : γ ↪ List Bool}
    {rows : γ → List (List Bool)} {bound : γ → ℕ}
    (hrows : ComputableInPolyTime rows enc (encList (encList encBool)))
    (hbound : ComputableInPolyTime bound enc encNat) :
    ComputableInPolyTime (fun x ↦ CBMInstance.mk (rows x) (bound x)) enc encCBMInstance :=
  (of_eq (f := cbmToPair.symm)
    (encIn := encPair (encList (encList encBool)) encNat) (encOut := encCBMInstance)
    fun _ ↦ rfl).comp (hrows.prod hbound)

private theorem computableInPolyTime_numCols :
    ComputableInPolyTime CBMInstance.numCols encCBMInstance encUnary := by
  unfold CBMInstance.numCols
  exact (length_list encBool).comp
    (listHeadDWithInput computableInPolyTime_cbmRows (const []))

private theorem computableInPolyTime_isRectangularBool :
    ComputableInPolyTime isRectangularBool encCBMInstance encBool := by
  unfold isRectangularBool
  refine allWithInput computableInPolyTime_cbmRows ?_
  have hlen : ComputableInPolyTime (fun q : CBMInstance × List Bool ↦ q.2.length)
      (encPair encCBMInstance (encList encBool)) encUnary :=
    (length_list encBool).comp (snd _ _)
  exact beq hlen (computableInPolyTime_numCols.comp (fst _ _))

private theorem computableInPolyTime_isTwoThreeBool :
    ComputableInPolyTime isTwoThreeBool encCBMInstance encBool := by
  unfold isTwoThreeBool
  have h2 : ComputableInPolyTime (fun x : CBMInstance ↦ x.rows.all fun r ↦ decide (r.countP id = 2))
      encCBMInstance encBool := by
    refine allWithInput computableInPolyTime_cbmRows ?_
    have hcnt : ComputableInPolyTime (fun q : CBMInstance × List Bool ↦ q.2.countP id)
        (encPair encCBMInstance (encList encBool)) encUnary :=
      countPWithInput (encA := encBool) (snd _ _) (snd _ _)
    exact beq hcnt (const 2)
  have h3 : ComputableInPolyTime
      (fun x : CBMInstance ↦ (List.range x.numCols).all fun j ↦
        decide (x.rows.countP (fun r ↦ r.getD j false) = 3))
      encCBMInstance encBool := by
    refine allWithInput (range.comp computableInPolyTime_numCols) ?_
    have hcnt : ComputableInPolyTime
        (fun q : CBMInstance × ℕ ↦ q.1.rows.countP fun r ↦ r.getD q.2 false)
        (encPair encCBMInstance encUnary) encUnary := by
      refine countPWithInput (encA := encList encBool)
        (computableInPolyTime_cbmRows.comp (fst _ _)) ?_
      exact listGetDWithInput (snd _ _) ((snd _ _).comp (fst _ _)) false
    exact beq hcnt (const 3)
  exact bool_and' (bool_and' computableInPolyTime_isRectangularBool h2) h3

private theorem computableInPolyTime_rowCons1Bool :
    ComputableInPolyTime rowCons1Bool (encList encBool) encUnary := by
  unfold rowCons1Bool
  refine countPWithInput (encA := encUnary) (range.comp (length_list encBool)) ?_
  let encQ := encPair (encList encBool) encUnary
  have hr : ComputableInPolyTime (fun q : List Bool × ℕ ↦ q.1) encQ (encList encBool) := fst _ _
  have hi : ComputableInPolyTime (fun q : List Bool × ℕ ↦ q.2) encQ encUnary := snd _ _
  have hcur : ComputableInPolyTime (fun q : List Bool × ℕ ↦ q.1.getD q.2 false) encQ encBool :=
    listGetDWithInput hr hi false
  have hprev : ComputableInPolyTime (fun q : List Bool × ℕ ↦ q.1.getD (q.2 - 1) false)
      encQ encBool :=
    listGetDWithInput hr (unary_sub.comp (hi.prod (const 1))) false
  exact bool_and' hcur (bool_or.comp ((beq hi (const 0)).prod (bool_not.comp hprev)))

private theorem computableInPolyTime_totalCons1Ordering :
    ComputableInPolyTime (fun q : CBMInstance × List ℕ ↦ totalCons1Ordering q.1 q.2)
      (encPair encCBMInstance (encList encNat)) encNat := by
  unfold totalCons1Ordering
  refine binary_sum.comp ?_
  refine mapWithInput (computableInPolyTime_cbmRows.comp (fst _ _)) ?_
  have hpermRow : ComputableInPolyTime
      (fun q : (CBMInstance × List ℕ) × List Bool ↦ q.1.2.map fun j ↦ q.2.getD j false)
      (encPair (encPair encCBMInstance (encList encNat)) (encList encBool))
      (encList encBool) := by
    refine mapWithInput ((snd _ _).comp (fst _ _)) ?_
    exact listGetD_binary false ((snd _ _).comp (fst _ _)) (snd _ _)
  exact unary_to_binary.comp (computableInPolyTime_rowCons1Bool.comp hpermRow)

private theorem length_range_numCols_le_enc (x : CBMInstance) :
    (List.range x.numCols).length ≤ (encCBMInstance x).length := by
  rw [List.length_range]
  have hpair : (encList (encList encBool) x.rows).length ≤ (encCBMInstance x).length := by
    change (encList (encList encBool) x.rows).length ≤
      (encPair (encList (encList encBool)) encNat (x.rows, x.bound)).length
    exact length_le_encPair_left (encList (encList encBool)) encNat (x.rows, x.bound)
  cases hr : x.rows with
  | nil => simp [CBMInstance.numCols, hr]
  | cons r rs =>
    have h1 : r.length ≤ (encList encBool r).length := length_le_length_encList encBool r
    have h2 : (encList encBool r).length ≤ (encList (encList encBool) (r :: rs)).length := by
      simp only [encList_cons, List.length_append, length_frame]; omega
    have hnum : x.numCols = r.length := by simp [CBMInstance.numCols, hr]
    rw [hnum]
    rw [← hr] at h2
    exact (h1.trans h2).trans hpair

namespace ConsecutiveBlockMinimization

/-- Polynomial-time verifier for `ConsecutiveBlockMinimization`. -/
@[expose] def verifier : CBMInstance × List Bool → Bool :=
  Graph.verifyOrdering (fun x ↦ List.range x.numCols) fun x p ↦
    isRectangularBool x && decide (totalCons1Ordering x p ≤ x.bound)

theorem isVerifier :
    IsVerifier encCBMInstance (Polynomial.X ^ 2) verifier ConsecutiveBlockMinimization := by
  have hset : ConsecutiveBlockMinimization =
      {x | ∃ p : List ℕ, p.Nodup ∧ (∀ v, v ∈ p ↔ v ∈ List.range x.numCols) ∧
        (x.IsRectangular ∧ totalCons1Ordering x p ≤ x.bound)} := by
    ext x
    simp only [ConsecutiveBlockMinimization, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hrect, π, hle⟩
      obtain ⟨p, hnd, hcov, π', hπ', _⟩ :=
        (exists_perm_iff_exists_ordering x.numCols fun π' ↦ π' = π).1 ⟨π, rfl⟩
      obtain ⟨π₂, hπ₂, htot⟩ := totalCons1Ordering_eq_cons1Matrix x hnd hcov
      have hπeq : π₂ = π := by
        ext j
        have := (hπ₂ j).symm.trans (hπ' j)
        simpa [← ‹π' = π›] using this
      exact ⟨p, hnd, hcov, hrect, by rw [htot, hπeq]; exact hle⟩
    · rintro ⟨p, hnd, hcov, hrect, hle⟩
      obtain ⟨π, _, htot⟩ := totalCons1Ordering_eq_cons1Matrix x hnd hcov
      exact ⟨hrect, π, htot ▸ hle⟩
  rw [hset]
  refine Graph.isVerifier_verifyOrdering
    (V := fun x : CBMInstance ↦ List.range x.numCols)
    (P := fun x p ↦ x.IsRectangular ∧ totalCons1Ordering x p ≤ x.bound)
    length_range_numCols_le_enc fun x p ↦ ?_
  simp [isRectangularBool_eq_true_iff]

@[fun_prop]
theorem computableInPolyTime_verifier :
    ComputableInPolyTime verifier (encPair encCBMInstance encBits) encBool := by
  have hV : ComputableInPolyTime (fun x : CBMInstance ↦ List.range x.numCols)
      encCBMInstance (encList encNat) := by
    have hmap : (fun x : CBMInstance ↦ List.range x.numCols) =
        fun x ↦ (List.range x.numCols).map id := by funext x; simp
    rw [hmap]
    exact mapWithInput (range.comp computableInPolyTime_numCols)
      (unary_to_binary.comp (snd encCBMInstance encUnary))
  refine Graph.computableInPolyTime_verifyOrdering hV ?_
  exact bool_and' (computableInPolyTime_isRectangularBool.comp (fst _ _))
    (binary_le' computableInPolyTime_totalCons1Ordering
      (computableInPolyTime_cbmBound.comp (fst _ _)))

/-- `ConsecutiveBlockMinimization` belongs to `NP`. -/
theorem mem_NP : ConsecutiveBlockMinimization ∈ NP encCBMInstance :=
  ⟨Polynomial.X ^ 2, verifier, computableInPolyTime_verifier, isVerifier⟩

end ConsecutiveBlockMinimization

/-- `ConsecutiveBlockMinimization23` (two ones per row, three ones per column) belongs to `NP`. -/
theorem ConsecutiveBlockMinimization23.mem_NP :
    ConsecutiveBlockMinimization23 ∈ NP encCBMInstance :=
  mem_NP_of_guard computableInPolyTime_isTwoThreeBool ConsecutiveBlockMinimization.mem_NP
    fun x ↦ by simp [ConsecutiveBlockMinimization23, isTwoThreeBool_eq_true_iff]

/-! ### Part 3: Polynomial-time incidence-matrix reduction `CubicHamPath → CBM23` (Theorem 1) -/

/-- Ordered index pairs `(i, j)` (`0 ≤ i < j < n`) corresponding to edges of `G.induced`. -/
@[expose] def graphEdgePairs (G : Graph) : List (ℕ × ℕ) :=
  let V := G.distinctVertices
  let n := V.length
  ((List.range n).flatMap fun i ↦ (List.range n).map fun j ↦ (i, j)).filter fun ij ↦
    decide (ij.1 < ij.2) && G.adjBool (V.getD ij.1 0) (V.getD ij.2 0)

/-- Incidence matrix rows of `G.induced` with columns ordered by `G.distinctVertices`. -/
@[expose] def graphIncidenceRows (G : Graph) : List (List Bool) :=
  let n := G.distinctVertices.length
  (graphEdgePairs G).map fun ij ↦
    (List.range n).map fun k ↦ decide (k = ij.1) || decide (k = ij.2)

/-- A valid `(2, 3)` no-instance: the incidence matrix of `K₄` with threshold `0`. -/
@[expose] def cbm23NoInstance : CBMInstance :=
  ⟨graphIncidenceRows k4Graph, 0⟩

/-- Polynomial-time reduction from `CubicHamPath` to `ConsecutiveBlockMinimization23`
(`arXiv:2206.08631`, Theorem 1). -/
@[expose] def cubicGraphToCBM23 (G : Graph) : CBMInstance :=
  if isCubicGraphBool G && !G.distinctVertices.isEmpty then
    let rows := graphIncidenceRows G
    let n := G.distinctVertices.length
    ⟨rows, 2 * rows.length - (n - 1)⟩
  else
    cbm23NoInstance

private theorem computableInPolyTime_graphEdgePairs :
    ComputableInPolyTime graphEdgePairs encGraph (encList (encPair encUnary encUnary)) := by
  unfold graphEdgePairs
  have hn : ComputableInPolyTime (fun G : Graph ↦ G.distinctVertices.length) encGraph encUnary :=
    (length_list encNat).comp Graph.computableInPolyTime_distinctVertices
  have hpairs : ComputableInPolyTime
      (fun G : Graph ↦ (List.range G.distinctVertices.length).flatMap fun i ↦
        (List.range G.distinctVertices.length).map fun j ↦ (i, j))
      encGraph (encList (encPair encUnary encUnary)) := by
    refine flatMapWithInput (encA := encUnary) (encB := encPair encUnary encUnary)
      (range.comp hn) ?_
    refine mapWithInput (range.comp (hn.comp (fst _ _))) ?_
    exact ((snd _ _).comp (fst _ _)).prod (snd _ _)
  refine filterWithInput hpairs ?_
  let encQ := encPair encGraph (encPair encUnary encUnary)
  have hG : ComputableInPolyTime (fun q : Graph × (ℕ × ℕ) ↦ q.1) encQ encGraph := fst _ _
  have hV : ComputableInPolyTime (fun q : Graph × (ℕ × ℕ) ↦ q.1.distinctVertices)
      encQ (encList encNat) := Graph.computableInPolyTime_distinctVertices.comp hG
  have hi : ComputableInPolyTime (fun q : Graph × (ℕ × ℕ) ↦ q.2.1) encQ encUnary :=
    (fst encUnary encUnary).comp (snd _ _)
  have hj : ComputableInPolyTime (fun q : Graph × (ℕ × ℕ) ↦ q.2.2) encQ encUnary :=
    (snd encUnary encUnary).comp (snd _ _)
  have hvi := listGetDWithInput hV hi 0
  have hvj := listGetDWithInput hV hj 0
  exact bool_and' (unary_lt.comp (hi.prod hj)) (Graph.computableInPolyTime_adjBool_comp hG hvi hvj)

private theorem computableInPolyTime_graphIncidenceRows :
    ComputableInPolyTime graphIncidenceRows encGraph (encList (encList encBool)) := by
  unfold graphIncidenceRows
  have hn : ComputableInPolyTime (fun G : Graph ↦ G.distinctVertices.length) encGraph encUnary :=
    (length_list encNat).comp Graph.computableInPolyTime_distinctVertices
  refine mapWithInput computableInPolyTime_graphEdgePairs ?_
  refine mapWithInput (range.comp (hn.comp (fst _ _))) ?_
  let encQ := encPair (encPair encGraph (encPair encUnary encUnary)) encUnary
  have hk : ComputableInPolyTime (fun q : (Graph × (ℕ × ℕ)) × ℕ ↦ q.2) encQ encUnary := snd _ _
  have hi : ComputableInPolyTime (fun q : (Graph × (ℕ × ℕ)) × ℕ ↦ q.1.2.1) encQ encUnary :=
    (fst encUnary encUnary).comp ((snd _ _).comp (fst _ _))
  have hj : ComputableInPolyTime (fun q : (Graph × (ℕ × ℕ)) × ℕ ↦ q.1.2.2) encQ encUnary :=
    (snd encUnary encUnary).comp ((snd _ _).comp (fst _ _))
  exact bool_or.comp ((beq hk hi).prod (beq hk hj))

/-- `cubicGraphToCBM23` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_cubicGraphToCBM23 :
    ComputableInPolyTime cubicGraphToCBM23 encGraph encCBMInstance := by
  unfold cubicGraphToCBM23
  have hcond : ComputableInPolyTime
      (fun G : Graph ↦ isCubicGraphBool G && !G.distinctVertices.isEmpty) encGraph encBool :=
    bool_and' computableInPolyTime_isCubicGraphBool
      (bool_not.comp ((listIsEmpty' encNat).comp Graph.computableInPolyTime_distinctVertices))
  have hm : ComputableInPolyTime (fun G : Graph ↦ (graphIncidenceRows G).length)
      encGraph encUnary :=
    (length_list (encList encBool)).comp computableInPolyTime_graphIncidenceRows
  have hn : ComputableInPolyTime (fun G : Graph ↦ G.distinctVertices.length) encGraph encUnary :=
    (length_list encNat).comp Graph.computableInPolyTime_distinctVertices
  have hbound : ComputableInPolyTime
      (fun G : Graph ↦ 2 * (graphIncidenceRows G).length - (G.distinctVertices.length - 1))
      encGraph encNat :=
    unary_to_binary.comp (unary_sub.comp
      ((unary_mul.comp ((const 2).prod hm)).prod (unary_sub.comp (hn.prod (const 1)))))
  exact ite' hcond (computableInPolyTime_cbmMk computableInPolyTime_graphIncidenceRows hbound)
    (const cbm23NoInstance)

private theorem cbm23NoInstance_notMem : cbm23NoInstance ∉ ConsecutiveBlockMinimization := by
  rintro ⟨_, π, hle⟩
  have hrow0 : (cbm23NoInstance.rows.length : ℕ) = 6 := by decide
  have hpos : 1 ≤ cons1Matrix (permuteCols cbm23NoInstance.toBinaryMatrix π) := by
    have h0lt : 0 < cbm23NoInstance.rows.length := by omega
    have hle_sum : cons1Row (permuteCols cbm23NoInstance.toBinaryMatrix π ⟨0, h0lt⟩) ≤
        cons1Matrix (permuteCols cbm23NoInstance.toBinaryMatrix π) :=
      Finset.single_le_sum
        (f := fun i ↦ cons1Row (permuteCols cbm23NoInstance.toBinaryMatrix π i))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    have hrow_pos : 0 < cons1Row (permuteCols cbm23NoInstance.toBinaryMatrix π ⟨0, h0lt⟩) := by
      rw [cons1Row_pos_iff]
      let c0 : Fin cbm23NoInstance.numCols := ⟨0, by decide⟩
      have h0true : cbm23NoInstance.toBinaryMatrix ⟨0, h0lt⟩ c0 = true := rfl
      exact ⟨π.symm c0, by simp [permuteCols_apply, h0true]⟩
    omega
  change cons1Matrix (permuteCols cbm23NoInstance.toBinaryMatrix π) ≤ 0 at hle
  omega

/-- Transport a `Cslib.Complexity.Graph` onto a Mathlib `SimpleGraph (Fin n)` via its
`distinctVertices` list. -/
private def graphToFinSimpleGraph (G : Graph) : SimpleGraph (Fin G.distinctVertices.length) :=
  SimpleGraph.comap (fun a : Fin G.distinctVertices.length ↦ G.distinctVertices[a.val])
    G.toSimpleGraph

private instance (G : Graph) : DecidableRel (graphToFinSimpleGraph G).Adj := fun a b ↦
  decidable_of_iff (G.adjBool G.distinctVertices[a.val] G.distinctVertices[b.val] = true)
    (Graph.adjBool_eq_true_iff G _ _)

private def graphFinIsoInduced (G : Graph) :
    graphToFinSimpleGraph G ≃g G.induced where
  toFun a := ⟨G.distinctVertices[a.val], Graph.mem_distinctVertices.1 (List.getElem_mem a.isLt)⟩
  invFun u :=
    have hmem : u.1 ∈ G.distinctVertices := Graph.mem_distinctVertices.2 u.2
    ⟨G.distinctVertices.idxOf u.1, List.idxOf_lt_length_iff.2 hmem⟩
  left_inv a := by
    ext; dsimp
    exact List.Nodup.idxOf_getElem G.nodup_distinctVertices a.val a.isLt
  right_inv u := by
    ext; dsimp
    exact List.getElem_idxOf (List.idxOf_lt_length_iff.2 (Graph.mem_distinctVertices.2 u.2))
  map_rel_iff' := Iff.rfl

private theorem mem_graphEdgePairs_iff (G : Graph) {ij : ℕ × ℕ} :
    ij ∈ graphEdgePairs G ↔
      ∃ (hi : ij.1 < G.distinctVertices.length) (hj : ij.2 < G.distinctVertices.length),
        ij.1 < ij.2 ∧ (graphToFinSimpleGraph G).Adj ⟨ij.1, hi⟩ ⟨ij.2, hj⟩ := by
  simp only [graphEdgePairs, List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map,
    Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
  constructor
  · rintro ⟨⟨i, hi, j, hj, heq⟩, hlt, hadj⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq.symm
    refine ⟨hi, hj, hlt, ?_⟩
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hadj
    exact hadj
  · rintro ⟨hi, hj, hlt, hadj⟩
    refine ⟨⟨ij.1, hi, ij.2, hj, rfl⟩, hlt, ?_⟩
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
    exact hadj

private theorem graphEdgePairs_nodup (G : Graph) : (graphEdgePairs G).Nodup := by
  refine List.Nodup.filter _ (List.nodup_flatMap.2 ⟨?_, ?_⟩)
  · intro i _; exact List.nodup_range.map fun a b h ↦ (Prod.mk.inj h).2
  · refine List.nodup_range.imp_of_mem ?_
    intro i1 i2 _ _ hne p hp1 hp2
    simp only [List.mem_map] at hp1 hp2
    obtain ⟨_, _, rfl⟩ := hp1
    obtain ⟨_, _, h2⟩ := hp2
    exact hne (Prod.mk.inj h2).1.symm

private noncomputable def graphEdgePairsEquiv (G : Graph) :
    Fin (graphEdgePairs G).length ≃ (graphToFinSimpleGraph G).edgeFinset := by
  classical
  let f : Fin (graphEdgePairs G).length → (graphToFinSimpleGraph G).edgeFinset := fun i ↦
    have hmem := (mem_graphEdgePairs_iff G).1 (List.getElem_mem i.isLt)
    ⟨s(⟨(graphEdgePairs G)[i.val].1, hmem.1⟩, ⟨(graphEdgePairs G)[i.val].2, hmem.2.1⟩),
      SimpleGraph.mem_edgeFinset.2 hmem.2.2.2⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i1 i2 heq
    have h1 := (mem_graphEdgePairs_iff G).1 (List.getElem_mem i1.isLt)
    have h2 := (mem_graphEdgePairs_iff G).1 (List.getElem_mem i2.isLt)
    have hsym := congrArg Subtype.val heq
    dsimp [f] at hsym
    have hp : (graphEdgePairs G)[i1.val] = (graphEdgePairs G)[i2.val] := by
      rcases Sym2.eq_iff.1 hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext (congrArg Fin.val ha) (congrArg Fin.val hb)
      · have hlt1 := h1.2.2.1
        have hlt2 := h2.2.2.1
        have hva := congrArg Fin.val ha
        have hvb := congrArg Fin.val hb
        dsimp at hva hvb; omega
    exact Fin.ext ((List.Nodup.getElem_inj_iff (graphEdgePairs_nodup G)).1 hp)
  · rintro ⟨e, he⟩
    have hedge : e ∈ (graphToFinSimpleGraph G).edgeSet := SimpleGraph.mem_edgeFinset.1 he
    rcases e with ⟨u, v⟩
    have huv : u ≠ v := (graphToFinSimpleGraph G).ne_of_adj hedge
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt | hgt
    · have hmem : (u.val, v.val) ∈ graphEdgePairs G :=
        (mem_graphEdgePairs_iff G).2 ⟨u.isLt, v.isLt, hlt, hedge⟩
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
      refine ⟨⟨i, hi⟩, Subtype.ext ?_⟩
      dsimp [f]; simp [hget]
    · have hmem : (v.val, u.val) ∈ graphEdgePairs G :=
        (mem_graphEdgePairs_iff G).2 ⟨v.isLt, u.isLt, hgt, hedge.symm⟩
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
      refine ⟨⟨i, hi⟩, Subtype.ext ?_⟩
      dsimp [f]; simp [hget, Sym2.eq_swap]

private theorem graphEdgePairsEquiv_val (G : Graph) (i : Fin (graphEdgePairs G).length) :
    (graphEdgePairsEquiv G i).1 =
      s(⟨(graphEdgePairs G)[i.val].1,
          ((mem_graphEdgePairs_iff G).1 (List.getElem_mem i.isLt)).1⟩,
        ⟨(graphEdgePairs G)[i.val].2,
          ((mem_graphEdgePairs_iff G).1 (List.getElem_mem i.isLt)).2.1⟩) :=
  rfl

/-- Exact correctness of `cubicGraphToCBM23` for both `ConsecutiveBlockMinimization23` and
`ConsecutiveBlockMinimization`. -/
theorem cubicGraphToCBM23_mem_iff (G : Graph) :
    (cubicGraphToCBM23 G ∈ ConsecutiveBlockMinimization23 ↔ G ∈ CubicHamPath) ∧
    (cubicGraphToCBM23 G ∈ ConsecutiveBlockMinimization ↔ G ∈ CubicHamPath) := by
  classical
  unfold cubicGraphToCBM23
  by_cases hcond : (isCubicGraphBool G && !G.distinctVertices.isEmpty) = true
  · simp only [hcond, ↓reduceIte]
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      isCubicGraphBool_eq_true_iff] at hcond
    obtain ⟨hreg, hne⟩ := hcond
    let H := graphToFinSimpleGraph G
    let n := G.distinctVertices.length
    have hn_pos : 0 < n := List.length_pos_iff.2 hne
    have hregH : H.IsRegularOfDegree 3 := fun a ↦ by
      rw [← (graphFinIsoInduced G).degree_eq a]; exact hreg _
    have hpairs_ne : graphEdgePairs G ≠ [] := by
      have hm_pos : 0 < H.edgeFinset.card := by
        have hhand := H.sum_degrees_eq_twice_card_edges
        have hsum : ∑ v : Fin n, H.degree v = 3 * n := by
          simp [hregH.degree_eq, Nat.mul_comm]
        change ∑ v : Fin n, H.degree v = 2 * H.edgeFinset.card at hhand
        omega
      have hlen : (graphEdgePairs G).length = H.edgeFinset.card := by
        simpa only [Fintype.card_fin, Fintype.card_coe] using
          Fintype.card_congr (graphEdgePairsEquiv G)
      exact List.length_pos_iff.1 (by omega)
    let x : CBMInstance := ⟨graphIncidenceRows G, 2 * (graphIncidenceRows G).length - (n - 1)⟩
    have hx_cols : x.numCols = n := by
      unfold CBMInstance.numCols
      rcases hps : graphEdgePairs G with _ | ⟨ij, rest⟩
      · exact absurd hps hpairs_ne
      · simp [x, graphIncidenceRows, hps, n]
    have hx_rect : x.IsRectangular := by
      intro r hr
      simp only [x, graphIncidenceRows, List.mem_map] at hr
      obtain ⟨_, _, rfl⟩ := hr
      simp [hx_cols, n]
    have hx_len : x.rows.length = (graphEdgePairs G).length := by
      simp [x, graphIncidenceRows]
    -- Show `x.toBinaryMatrix` agrees with `incidenceMatrix H (graphEdgePairsEquiv G)`
    have hmat_eq : ∀ (i : Fin x.rows.length) (j : Fin x.numCols),
        x.toBinaryMatrix i j =
          incidenceMatrix H (graphEdgePairsEquiv G) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ := by
      intro i j
      have hi' : i.val < (graphEdgePairs G).length := by omega
      have hj' : j.val < n := by omega
      have hget : x.rows[i.val]'i.isLt =
          (List.range n).map fun k ↦
            decide (k = (graphEdgePairs G)[i.val].1) ||
              decide (k = (graphEdgePairs G)[i.val].2) := by
        simp [x, graphIncidenceRows, n]
      rw [CBMInstance.toBinaryMatrix, hget, List.getD_eq_getElem _ _ (by simp [hj']),
        List.getElem_map, List.getElem_range, incidenceMatrix, graphEdgePairsEquiv_val]
      by_cases h1 : j.val = (graphEdgePairs G)[i.val].1 <;>
      by_cases h2 : j.val = (graphEdgePairs G)[i.val].2 <;>
        simp [Sym2.mem_iff, Fin.ext_iff, h1, h2]
    -- Show `x.IsTwoThreeMatrix` using `incidenceMatrix_two_ones_per_row` & `three_ones_per_col`
    have hx_23 : x.IsTwoThreeMatrix := by
      refine ⟨hx_rect, ?_, ?_⟩
      · intro r hr
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
        have hlen_r : (x.rows[i]'hi).length = x.numCols := hx_rect _ (List.getElem_mem hi)
        have hcnt : (x.rows[i]'hi).countP id =
            (Finset.univ.filter fun j : Fin n ↦
              incidenceMatrix H (graphEdgePairsEquiv G) ⟨i, by omega⟩ j = true).card := by
          rw [List.countP_eq_length_filter]
          have h1 : ((x.rows[i]'hi).filter id).length =
              ((List.range n).filter fun k ↦ (x.rows[i]'hi).getD k false).length := by
            have hmap : x.rows[i] = (List.range n).map fun k ↦ (x.rows[i]'hi).getD k false := by
              apply List.ext_getElem (by simp [hlen_r, hx_cols])
              intro k hk _
              rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ (by omega)]
            conv_lhs => rw [hmap]
            rw [List.filter_map, List.length_map]; rfl
          rw [h1, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
          refine Finset.card_bij (fun k hk ↦ ⟨k, by
            simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hk; exact hk.1⟩)
            ?_ (fun _ _ _ _ h ↦ congrArg Fin.val h) ?_
          · intro k hk
            simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have := hmat_eq ⟨i, hi⟩ ⟨k, by omega⟩
            simpa [CBMInstance.toBinaryMatrix, ← this] using hk.2
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            refine ⟨j.val, ?_, Fin.ext rfl⟩
            simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
            have hmeq := hmat_eq ⟨i, hi⟩ ⟨j.val, by omega⟩
            rw [CBMInstance.toBinaryMatrix] at hmeq
            exact ⟨j.isLt, by rw [hmeq]; exact hj⟩
        rw [hcnt]
        exact incidenceMatrix_two_ones_per_row H (graphEdgePairsEquiv G) ⟨i, by omega⟩
      · intro j hj
        have hcnt : x.rows.countP (fun r ↦ r.getD j false) =
            (Finset.univ.filter fun i : Fin (graphEdgePairs G).length ↦
              incidenceMatrix H (graphEdgePairsEquiv G) i ⟨j, by omega⟩ = true).card := by
          rw [List.countP_eq_length_filter]
          have h1 : (x.rows.filter fun r ↦ r.getD j false).length =
              ((List.range x.rows.length).filter fun i ↦
                (x.rows.getD i []).getD j false).length := by
            have hmap : x.rows = (List.range x.rows.length).map fun i ↦ x.rows.getD i [] := by
              apply List.ext_getElem (by simp)
              intro i hi _
              rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi]
            conv_lhs => rw [hmap]
            rw [List.filter_map, List.length_map]; rfl
          rw [h1, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
          refine Finset.card_bij (fun i hi ↦ ⟨i, by
            simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hi; omega⟩)
            ?_ (fun _ _ _ _ h ↦ congrArg Fin.val h) ?_
          · intro i hi
            simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have := hmat_eq ⟨i, hi.1⟩ ⟨j, hj⟩
            rw [List.getD_eq_getElem _ _ hi.1] at hi
            simpa [CBMInstance.toBinaryMatrix, ← this] using hi.2
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            refine ⟨i.val, ?_, Fin.ext rfl⟩
            simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
            have hi' : i.val < x.rows.length := by omega
            have hmeq := hmat_eq ⟨i.val, hi'⟩ ⟨j, hj⟩
            rw [CBMInstance.toBinaryMatrix] at hmeq
            refine ⟨hi', ?_⟩
            rw [List.getD_eq_getElem _ _ hi', hmeq]
            exact hi
        rw [hcnt]
        exact incidenceMatrix_three_ones_per_col H hregH (graphEdgePairsEquiv G) ⟨j, by omega⟩
    -- Equivalence between `G ∈ CubicHamPath` and Hamiltonian-path permutation of `H`
    have hham_iff : G ∈ CubicHamPath ↔
        ∃ π : Equiv.Perm (Fin n),
          ∀ k (hk : k + 1 < n), H.Adj (π ⟨k, by omega⟩) (π ⟨k + 1, hk⟩) := by
      rw [mem_CubicHamPath_iff, and_iff_right hreg]
      constructor
      · rintro ⟨p, hnd, hcov, _, hch⟩
        have hlen : p.length = n := by
          rw [← List.toFinset_card_of_nodup hnd]
          change p.toFinset.card = G.distinctVertices.length
          rw [← List.toFinset_card_of_nodup G.nodup_distinctVertices]
          congr 1; ext v; simp [hcov, Graph.mem_distinctVertices]
        let f : Fin n → Fin n := fun k ↦
          have hmem : p[k.val]'(by omega) ∈ G.distinctVertices :=
            Graph.mem_distinctVertices.2 ((hcov _).1 (List.getElem_mem (by omega)))
          ⟨G.distinctVertices.idxOf (p[k.val]'(by omega)), List.idxOf_lt_length_iff.2 hmem⟩
        have hf_get : ∀ k : Fin n, G.distinctVertices[(f k).val] = p[k.val]'(by omega) :=
          fun k ↦ List.getElem_idxOf _
        have hinj : Function.Injective f := fun a b hab ↦ by
          have hv : p[a.val]'(by omega) = p[b.val]'(by omega) := by
            rw [← hf_get a, ← hf_get b, hab]
          exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hv)
        refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), fun k hk ↦ ?_⟩
        change G.toSimpleGraph.Adj G.distinctVertices[(f ⟨k, by omega⟩).val]
          G.distinctVertices[(f ⟨k + 1, hk⟩).val]
        rw [hf_get, hf_get]
        exact List.isChain_iff_getElem.1 hch k (by omega)
      · rintro ⟨π, hpath⟩
        let p : List ℕ := (List.finRange n).map fun k ↦ G.distinctVertices[(π k).val]
        refine ⟨p, ?_, ?_, by simp [p, List.finRange_eq_nil_iff, show n ≠ 0 by omega], ?_⟩
        · refine (List.nodup_finRange n).map fun a b hab ↦ ?_
          exact π.injective (Fin.ext ((List.Nodup.getElem_inj_iff G.nodup_distinctVertices).1 hab))
        · intro v
          simp only [p, List.mem_map, List.mem_finRange, true_and, ← Graph.mem_distinctVertices]
          constructor
          · rintro ⟨k, rfl⟩; exact List.getElem_mem _
          · intro hv
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
            exact ⟨π.symm ⟨i, hi⟩, by simp⟩
        · rw [List.isChain_iff_getElem]
          intro k hk
          simp only [p, List.length_map, List.length_finRange] at hk
          simp only [p, List.getElem_map, List.getElem_finRange]
          exact hpath k hk
    -- Equivalence between `x ∈ ConsecutiveBlockMinimization` and `incidenceMatrix` bound
    have hcbm_iff : x ∈ ConsecutiveBlockMinimization ↔
        ∃ π : Equiv.Perm (Fin n),
          cons1Matrix (permuteCols (incidenceMatrix H (graphEdgePairsEquiv G)) π) ≤
            2 * (graphEdgePairs G).length - (n - 1) := by
      simp only [ConsecutiveBlockMinimization, Set.mem_ofPred_eq, and_iff_right hx_rect]
      have hcast : ∀ π : Equiv.Perm (Fin n),
          let π' : Equiv.Perm (Fin x.numCols) :=
            ((finCongr hx_cols).trans π).trans (finCongr hx_cols).symm
          cons1Matrix (permuteCols x.toBinaryMatrix π') =
            cons1Matrix (permuteCols (incidenceMatrix H (graphEdgePairsEquiv G)) π) := by
        intro π π'
        rw [cons1Matrix_eq_sum, cons1Matrix_eq_sum]
        refine Fintype.sum_equiv (finCongr hx_len) _ _ fun i ↦ ?_
        rw [cons1Row_eq_card_blockStarts, cons1Row_eq_card_blockStarts]
        have hEq : ∀ k : Fin x.numCols,
            permuteCols x.toBinaryMatrix π' i k =
              permuteCols (incidenceMatrix H (graphEdgePairsEquiv G)) π (finCongr hx_len i)
                ⟨k.val, by omega⟩ := fun k ↦ by
          have hk : π' k = (finCongr hx_cols).symm (π ⟨k.val, by omega⟩) := rfl
          have hval : (π' k).val = (π ⟨k.val, by omega⟩).val := by
            rw [hk]; simp
          rw [permuteCols_apply, permuteCols_apply, hmat_eq i (π' k)]
          exact congrArg (incidenceMatrix H (graphEdgePairsEquiv G) (finCongr hx_len i))
            (Fin.ext hval)
        refine Finset.card_bij (fun j _ ↦ ⟨j.val, by omega⟩) ?_
          (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)) ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, isBlockStart_eq_true_iff] at hj ⊢
          exact ⟨by rw [← hEq j]; exact hj.1,
            fun h0 ↦ by rw [← hEq ⟨j.val - 1, by omega⟩]; exact hj.2 h0⟩
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, isBlockStart_eq_true_iff] at hj
          refine ⟨⟨j.val, by omega⟩, ?_, Fin.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, isBlockStart_eq_true_iff]
          exact ⟨by rw [hEq ⟨j.val, by omega⟩]; exact hj.1,
            fun h0 ↦ by rw [hEq ⟨j.val - 1, by omega⟩]; exact hj.2 h0⟩
      constructor
      · rintro ⟨π', hle⟩
        let π : Equiv.Perm (Fin n) :=
          ((finCongr hx_cols).symm.trans π').trans (finCongr hx_cols)
        have hπ_back : (((finCongr hx_cols).trans π).trans (finCongr hx_cols).symm) = π' := by
          ext j; simp [π]
        have heq := hcast π
        rw [hπ_back] at heq
        exact ⟨π, by rw [← heq]; simpa [x, hx_len] using hle⟩
      · rintro ⟨π, hle⟩
        refine ⟨((finCongr hx_cols).trans π).trans (finCongr hx_cols).symm, ?_⟩
        rw [hcast π]; simpa [x, hx_len] using hle
    have hmain : x ∈ ConsecutiveBlockMinimization ↔ G ∈ CubicHamPath :=
      hcbm_iff.trans ((cubic_hamPath_iff_incidence_cons1_le H hregH
        (graphEdgePairsEquiv G)).symm.trans hham_iff.symm)
    have hmain23 : x ∈ ConsecutiveBlockMinimization23 ↔ G ∈ CubicHamPath := by
      change (x.IsTwoThreeMatrix ∧ x ∈ ConsecutiveBlockMinimization) ↔ _
      rw [and_iff_right hx_23]
      exact hmain
    exact ⟨hmain23, hmain⟩
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hnot : G ∉ CubicHamPath := by
      intro hmem
      have ⟨hreg, u, _, _, _⟩ := hmem
      have hne : G.distinctVertices ≠ [] := fun h ↦ by
        have := Graph.mem_distinctVertices.2 u.2
        rw [h] at this; exact List.not_mem_nil this
      have hc : (isCubicGraphBool G && !G.distinctVertices.isEmpty) = true := by
        simp [isCubicGraphBool_eq_true_iff, hreg, hne]
      exact hcond hc
    refine ⟨⟨fun h ↦ absurd h.2 cbm23NoInstance_notMem, fun h ↦ absurd h hnot⟩,
      ⟨fun h ↦ absurd h cbm23NoInstance_notMem, fun h ↦ absurd h hnot⟩⟩

/-- `CubicHamPath` polynomial-time reduces to `ConsecutiveBlockMinimization23`. -/
theorem polyTimeReducible_CubicHamPath_CBM23 :
    PolyTimeReducible encGraph encCBMInstance CubicHamPath ConsecutiveBlockMinimization23 :=
  ⟨cubicGraphToCBM23, computableInPolyTime_cubicGraphToCBM23,
    fun G ↦ (cubicGraphToCBM23_mem_iff G).1.symm⟩

/-- `CubicHamPath` polynomial-time reduces to `ConsecutiveBlockMinimization`. -/
theorem polyTimeReducible_CubicHamPath_CBM :
    PolyTimeReducible encGraph encCBMInstance CubicHamPath ConsecutiveBlockMinimization :=
  ⟨cubicGraphToCBM23, computableInPolyTime_cubicGraphToCBM23,
    fun G ↦ (cubicGraphToCBM23_mem_iff G).2.symm⟩

/-- **Theorem 1 (`arXiv:2206.08631`, Section 3)**: `CONSECUTIVE BLOCK MINIMIZATION` is
`NP`-complete for binary matrices with two ones per row and three ones per column. -/
theorem ConsecutiveBlockMinimization23_npComplete :
    NPComplete encCBMInstance ConsecutiveBlockMinimization23 :=
  ⟨ConsecutiveBlockMinimization23.mem_NP,
    CubicHamPath_npHard.trans polyTimeReducible_CubicHamPath_CBM23⟩

/-- Unrestricted `CONSECUTIVE BLOCK MINIMIZATION` is `NP`-complete (`arXiv:2206.08631`,
Section 3). -/
theorem ConsecutiveBlockMinimization_npComplete :
    NPComplete encCBMInstance ConsecutiveBlockMinimization :=
  ⟨ConsecutiveBlockMinimization.mem_NP,
    CubicHamPath_npHard.trans polyTimeReducible_CubicHamPath_CBM⟩

end Papers.arxiv_2206_08631
