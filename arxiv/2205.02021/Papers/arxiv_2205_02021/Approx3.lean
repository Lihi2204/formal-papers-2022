module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishwanath R. Singireddy, Manjanna Basappa,
   "Max-Min $k$-Dispersion on a Convex Polygon", arXiv:2205.02021,
   https://arxiv.org/abs/2205.02021. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import Papers.arxiv_2205_02021.Approx3Geom

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5: Sublinear-Time `1 / (2 √2)`-Approximation for Max-Min 3-Dispersion

This module completes the formalization of Section 5 (`main.tex:807-936`) of Singireddy and
Basappa, *"Max-Min $k$-Dispersion on a Convex Polygon"* (`arXiv:2205.02021`), combining the
geometric approximation bounds from `Approx3Geom` with an `O(log n)`-query binary-search algorithm
built directly on `Cslib.Query.lowerBoundBy` (`CslibFrontier.Algorithms.Lean.Query.BinarySearch`).

## Main definitions

* `PolyQuery`, `polyOracle`, `askVertex`: vertex-access query signature for a convex `n`-gon.
* `modIdx`, `revModIdx`: forward and reverse cyclic vertex indices.
* `findMaxLinearQ`: `O(log n)`-query extreme-vertex finder for any linear functional `φ`.
* `findMinAbsAffQ`: `O(log n)`-query nearest-to-line vertex finder minimizing `|φ (P i) - c|`.
* `approx3QueryProg`: the `O(log n)`-query `1 / (2 √2)`-approximation algorithm for `k = 3`.

## Main results

* `countQueries_findMaxLinearQ_le`, `eval_findMaxLinearQ_max`: query bound and optimality of
  `findMaxLinearQ`.
* `countQueries_findMinAbsAffQ_le`, `eval_findMinAbsAffQ_min`: query bound and optimality of
  `findMinAbsAffQ`.
* `theorem_5_1`: full correctness, feasibility, `1 / (2 √2)` approximation guarantee, and
  `O(log n)` query-complexity bound (`≤ 18 * (Nat.log 2 n + 1) + 37`) for `approx3QueryProg`.
-/

public section

namespace Papers.arxiv_2205_02021

open Cslib.Algorithms.Lean (lowerBound lowerBound_spec)
open Cslib.Query (lowerBoundBy eval_lowerBoundBy countQueries_lowerBoundBy_le)

/-- Query signature for oracle access to the vertices of an `n`-gon in `Plane`. -/
inductive PolyQuery (n : ℕ) : Type → Type where
  /-- Read the coordinates of vertex `i : Fin n`. -/
  | readVertex (i : Fin n) : PolyQuery n Plane

/-- Oracle interpreting `PolyQuery n` on a concrete polygon `P`. -/
@[expose] def polyOracle {n : ℕ} (P : Polygon Plane n) : {ι : Type} → PolyQuery n ι → ι
  | _, .readVertex i => P i

/-- Lift a single vertex read into `Cslib.FreeM`. -/
@[expose] def askVertex {n : ℕ} (i : Fin n) : Cslib.FreeM (PolyQuery n) Plane :=
  Cslib.FreeM.lift (.readVertex i)

/-- Cyclic index helper `(k % n : Fin n)`. -/
@[expose] def modIdx {n : ℕ} (hn : 0 < n) (k : ℕ) : Fin n :=
  ⟨k % n, Nat.mod_lt k hn⟩

/-- Reverse cyclic index helper `((n - k % n) % n : Fin n)`. -/
@[expose] def revModIdx {n : ℕ} (hn : 0 < n) (k : ℕ) : Fin n :=
  ⟨(n - k % n) % n, Nat.mod_lt _ hn⟩

private theorem cwOff_eq {n : ℕ} (a b : Fin n) :
    (b.val + n - a.val) % n = if a.val ≤ b.val then b.val - a.val else b.val + n - a.val := by
  have ha := a.isLt; have hb := b.isLt
  split_ifs with hle
  · have h1 : b.val + n - a.val = (b.val - a.val) + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

private theorem modIdx_add_cwOff {n : ℕ} (hn : 0 < n) (a b : Fin n) :
    modIdx hn (a.val + (b.val + n - a.val) % n) = b := by
  apply Fin.ext
  simp only [modIdx, cwOff_eq]
  have ha := a.isLt; have hb := b.isLt
  split_ifs with hle
  · have h1 : a.val + (b.val - a.val) = b.val := by omega
    rw [h1, Nat.mod_eq_of_lt hb]
  · have h1 : a.val + (b.val + n - a.val) = b.val + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private theorem cwOff_split {n : ℕ} {a b i : Fin n}
    (hab : a ≠ b) (hia : i ≠ a) (hib : i ≠ b) :
    (i.val + n - a.val) % n < (b.val + n - a.val) % n ∨
    (i.val + n - b.val) % n < (a.val + n - b.val) % n := by
  have ha := a.isLt; have hb := b.isLt; have hi := i.isLt
  have h1 : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have h2 : i.val ≠ a.val := fun h => hia (Fin.ext h)
  have h3 : i.val ≠ b.val := fun h => hib (Fin.ext h)
  rw [cwOff_eq a i, cwOff_eq a b, cwOff_eq b i, cwOff_eq b a]
  split_ifs <;> omega

/-- Strict trichotomy for a linear functional agreeing on two adjacent vertices of a strictly
convex CW polygon: either `φ ∘ P` is constant, or every non-incident vertex lies strictly below
`φ (P i)`, or every non-incident vertex lies strictly above `φ (P i)`. -/
private theorem linear_eq_adj_strict {n : ℕ} {P : Polygon Plane n}
    (hP : IsStrictlyConvexCW P) (φ : Plane →ₗ[ℝ] ℝ) {i j : Fin n}
    (hj : (j : ℕ) = ((i : ℕ) + 1) % n) (heq : φ (P i) = φ (P j)) :
    (∀ l : Fin n, φ (P l) = φ (P i)) ∨
    (∀ l : Fin n, l ≠ i → l ≠ j → φ (P l) < φ (P i)) ∨
    (∀ l : Fin n, l ≠ i → l ≠ j → φ (P i) < φ (P l)) := by
  have hn : 3 ≤ n := hP.1
  have hij_ne : i ≠ j := by
    intro h; subst h
    have hi := i.isLt
    by_cases hlast : (i : ℕ) + 1 = n
    · rw [hlast, Nat.mod_self] at hj; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hj; omega
  have hcyc : ∀ l : Fin n, l ≠ i → l ≠ j → IsCyclicOrder i j l := by
    intro l hli hlj
    rw [isCyclicOrder_iff_val]
    have hi := i.isLt; have hl := l.isLt
    have hli_v : (l : ℕ) ≠ (i : ℕ) := fun h => hli (Fin.ext h)
    have hlj_v : (l : ℕ) ≠ (j : ℕ) := fun h => hlj (Fin.ext h)
    by_cases hlast : (i : ℕ) + 1 = n
    · have hj0 : (j : ℕ) = 0 := by rw [hj, hlast, Nat.mod_self]
      omega
    · have hj1 : (j : ℕ) = (i : ℕ) + 1 := by rw [hj, Nat.mod_eq_of_lt (by omega)]
      omega
  set a := φ (mkPt 1 0)
  set b := φ (mkPt 0 1)
  have hφ_eval : ∀ p : Plane, φ p = a * p 0 + b * p 1 := by
    intro p
    have hp : p = p 0 • mkPt 1 0 + p 1 • mkPt 0 1 := by
      ext k; fin_cases k <;> simp [mkPt_zero, mkPt_one]
    conv_lhs => rw [hp]
    simp only [map_add, map_smul, smul_eq_mul, a, b]
    ring
  have hdiff : a * (P j 0 - P i 0) + b * (P j 1 - P i 1) = 0 := by
    have h1 := hφ_eval (P i); have h2 := hφ_eval (P j); linarith
  have hvec_ne : (P j 0 - P i 0) ^ 2 + (P j 1 - P i 1) ^ 2 ≠ 0 := by
    intro h0
    have hdist0 : dist (P j) (P i) ^ 2 = 0 := by rw [dist_sq_eq]; exact h0
    exact hij_ne.symm (hP.injective (dist_eq_zero.mp (sq_eq_zero_iff.mp hdist0)))
  set dx := P j 0 - P i 0
  set dy := P j 1 - P i 1
  set lam := (b * dx - a * dy) / (dx ^ 2 + dy ^ 2)
  have hprop : ∀ l : Fin n, φ (P l) - φ (P i) = lam * cross2 (P i) (P j) (P l) := by
    intro l
    rw [hφ_eval (P l), hφ_eval (P i)]
    have hnum : (dx ^ 2 + dy ^ 2) * ((a * P l 0 + b * P l 1) - (a * P i 0 + b * P i 1)) =
        (b * dx - a * dy) * cross2 (P i) (P j) (P l) := by
      rw [cross2_coords]
      have hgoal :
          (dx ^ 2 + dy ^ 2) * (a * (P l 0 - P i 0) + b * (P l 1 - P i 1)) -
          (b * dx - a * dy) * (dx * (P l 1 - P i 1) - dy * (P l 0 - P i 0)) =
          (a * dx + b * dy) * (dx * (P l 0 - P i 0) + dy * (P l 1 - P i 1)) := by ring
      rw [hdiff, zero_mul] at hgoal
      have h1 : (dx ^ 2 + dy ^ 2) * (a * (P l 0 - P i 0) + b * (P l 1 - P i 1)) =
          (b * dx - a * dy) * (dx * (P l 1 - P i 1) - dy * (P l 0 - P i 0)) := by linarith
      have heq1 : (a * P l 0 + b * P l 1) - (a * P i 0 + b * P i 1) =
          a * (P l 0 - P i 0) + b * (P l 1 - P i 1) := by ring
      rw [heq1]; exact h1
    have hmul : (dx ^ 2 + dy ^ 2) * (lam * cross2 (P i) (P j) (P l)) =
        (b * dx - a * dy) * cross2 (P i) (P j) (P l) := by
      dsimp only [lam]; field_simp
    exact mul_left_cancel₀ hvec_ne (hnum.trans hmul.symm)
  rcases lt_trichotomy lam 0 with hlam | hlam | hlam
  · right; right
    intro l hli hlj
    have hc := hP.2 i j l (hcyc l hli hlj)
    have hpos : 0 < lam * cross2 (P i) (P j) (P l) := mul_pos_of_neg_of_neg hlam hc
    linarith [hprop l]
  · left
    intro l
    have hp := hprop l
    rw [hlam, zero_mul] at hp
    linarith
  · right; left
    intro l hli hlj
    have hc := hP.2 i j l (hcyc l hli hlj)
    have hneg : lam * cross2 (P i) (P j) (P l) < 0 := mul_neg_of_pos_of_neg hlam hc
    linarith [hprop l]

private structure CyclicUnimodal (g : ℕ → ℝ) (n : ℕ) : Prop where
  hn : 3 ≤ n
  period : ∀ k, g (k + n) = g k
  no_alt : ∀ a b c d, a < b → b < c → c < d → d < n →
    ¬ (g a < g b ∧ g c < g b ∧ g a < g d ∧ g c < g d)
  no_alt_min : ∀ a b c d, a < b → b < c → c < d → d < n →
    ¬ (g b < g a ∧ g b < g c ∧ g d < g a ∧ g d < g c)
  adj_strict : ∀ m, m < n → g m = g (m + 1) →
    (∀ j, j < n → g j = g m) ∨
    (∀ j, j < n → j ≠ m → j ≠ (m + 1) % n → g j < g m) ∨
    (∀ j, j < n → j ≠ m → j ≠ (m + 1) % n → g m < g j)

private theorem cyclicUnimodal_of_linear_fwd {n : ℕ} {P : Polygon Plane n}
    (hP : IsStrictlyConvexCW P) (φ : Plane →ₗ[ℝ] ℝ) :
    CyclicUnimodal (fun k => φ (P (modIdx (by have := hP.1; omega) k))) n := by
  have hn : 3 ≤ n := hP.1
  have hn0 : 0 < n := by omega
  refine ⟨hn, ?_, ?_, ?_, ?_⟩
  · intro k
    have hmod : modIdx hn0 (k + n) = modIdx hn0 k := Fin.ext (Nat.add_mod_right k n)
    rw [hmod]
  · intro a b c d hab hbc hcd hdn
    have h4 : IsCyclic4 (modIdx hn0 a) (modIdx hn0 b) (modIdx hn0 c) (modIdx hn0 d) := by
      refine isCyclic4_of_val_lt ?_ ?_ ?_
      · simp only [modIdx, Nat.mod_eq_of_lt (by omega : a < n),
          Nat.mod_eq_of_lt (by omega : b < n)]; exact hab
      · simp only [modIdx, Nat.mod_eq_of_lt (by omega : b < n),
          Nat.mod_eq_of_lt (by omega : c < n)]; exact hbc
      · simp only [modIdx, Nat.mod_eq_of_lt (by omega : c < n),
          Nat.mod_eq_of_lt hdn]; exact hcd
    exact hP.linear_no_alternation φ h4
  · intro a b c d hab hbc hcd hdn
    have h4 : IsCyclic4 (modIdx hn0 a) (modIdx hn0 b) (modIdx hn0 c) (modIdx hn0 d) := by
      refine isCyclic4_of_val_lt ?_ ?_ ?_
      · simp only [modIdx, Nat.mod_eq_of_lt (by omega : a < n),
          Nat.mod_eq_of_lt (by omega : b < n)]; exact hab
      · simp only [modIdx, Nat.mod_eq_of_lt (by omega : b < n),
          Nat.mod_eq_of_lt (by omega : c < n)]; exact hbc
      · simp only [modIdx, Nat.mod_eq_of_lt (by omega : c < n),
          Nat.mod_eq_of_lt hdn]; exact hcd
    exact hP.linear_no_alternation_min φ h4
  · intro m hm heq
    have hj : (modIdx hn0 (m + 1) : ℕ) = ((modIdx hn0 m : ℕ) + 1) % n := by
      simp [modIdx, Nat.mod_eq_of_lt hm]
    rcases linear_eq_adj_strict hP φ hj heq with hconst | hmax | hmin
    · left; intro j _; exact hconst (modIdx hn0 j)
    · right; left; intro j hjlt hjm hjm1
      refine hmax (modIdx hn0 j) ?_ ?_
      · intro h
        have hv := congrArg Fin.val h
        simp only [modIdx, Nat.mod_eq_of_lt hjlt, Nat.mod_eq_of_lt hm] at hv
        exact hjm hv
      · intro h
        have hv := congrArg Fin.val h
        simp only [modIdx, Nat.mod_eq_of_lt hjlt] at hv
        exact hjm1 hv
    · right; right; intro j hjlt hjm hjm1
      refine hmin (modIdx hn0 j) ?_ ?_
      · intro h
        have hv := congrArg Fin.val h
        simp only [modIdx, Nat.mod_eq_of_lt hjlt, Nat.mod_eq_of_lt hm] at hv
        exact hjm hv
      · intro h
        have hv := congrArg Fin.val h
        simp only [modIdx, Nat.mod_eq_of_lt hjlt] at hv
        exact hjm1 hv

private theorem cyclicUnimodal_of_linear_rev {n : ℕ} {P : Polygon Plane n}
    (hP : IsStrictlyConvexCW P) (φ : Plane →ₗ[ℝ] ℝ) :
    CyclicUnimodal (fun k => φ (P (revModIdx (by have := hP.1; omega) k))) n := by
  have hn : 3 ≤ n := hP.1
  have hn0 : 0 < n := by omega
  have hrev_cyc4 : ∀ a b c d, a < b → b < c → c < d → d < n →
      IsCyclic4 (revModIdx hn0 c) (revModIdx hn0 b) (revModIdx hn0 a) (revModIdx hn0 d) := by
    intro a b c d hab hbc hcd hdn
    have h4 : IsCyclic4 (revModIdx hn0 d) (revModIdx hn0 c)
        (revModIdx hn0 b) (revModIdx hn0 a) := by
      have hd : (revModIdx hn0 d).val = n - d := by
        simp only [revModIdx, Nat.mod_eq_of_lt hdn, Nat.mod_eq_of_lt (by omega : n - d < n)]
      have hc : (revModIdx hn0 c).val = n - c := by
        simp only [revModIdx, Nat.mod_eq_of_lt (by omega : c < n),
          Nat.mod_eq_of_lt (by omega : n - c < n)]
      have hb : (revModIdx hn0 b).val = n - b := by
        simp only [revModIdx, Nat.mod_eq_of_lt (by omega : b < n),
          Nat.mod_eq_of_lt (by omega : n - b < n)]
      by_cases ha0 : a = 0
      · subst ha0
        have ha' : (revModIdx hn0 0).val = 0 := by simp [revModIdx]
        exact (isCyclic4_of_val_lt (a := revModIdx hn0 0) (b := revModIdx hn0 d)
          (c := revModIdx hn0 c) (d := revModIdx hn0 b)
          (by omega) (by omega) (by omega)).rotate
      · have ha' : (revModIdx hn0 a).val = n - a := by
          simp only [revModIdx, Nat.mod_eq_of_lt (by omega : a < n),
            Nat.mod_eq_of_lt (by omega : n - a < n)]
        exact isCyclic4_of_val_lt (by omega) (by omega) (by omega)
    exact h4.rotate
  refine ⟨hn, ?_, ?_, ?_, ?_⟩
  · intro k
    have hmod : revModIdx hn0 (k + n) = revModIdx hn0 k := Fin.ext (by simp [revModIdx])
    rw [hmod]
  · intro a b c d hab hbc hcd hdn ⟨h1, h2, h3, h4'⟩
    exact hP.linear_no_alternation φ (hrev_cyc4 a b c d hab hbc hcd hdn) ⟨h2, h1, h4', h3⟩
  · intro a b c d hab hbc hcd hdn ⟨h1, h2, h3, h4'⟩
    exact hP.linear_no_alternation_min φ (hrev_cyc4 a b c d hab hbc hcd hdn) ⟨h2, h1, h4', h3⟩
  · intro m hm heq
    have hj : (revModIdx hn0 m : ℕ) = ((revModIdx hn0 (m + 1) : ℕ) + 1) % n := by
      simp only [revModIdx]
      by_cases hm0 : m = 0
      · subst hm0
        rw [Nat.zero_mod, Nat.sub_zero, Nat.mod_self, zero_add,
          Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : n - 1 < n),
          Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
      · by_cases hmlast : m + 1 = n
        · rw [hmlast, Nat.mod_self, Nat.sub_zero, Nat.mod_self, zero_add,
            Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt (by omega : 1 < n)]
          have hsub : n - m = 1 := by omega
          rw [hsub, Nat.mod_eq_of_lt (by omega)]
        · rw [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt (by omega : m + 1 < n),
            Nat.mod_eq_of_lt (by omega : n - m < n),
            Nat.mod_eq_of_lt (by omega : n - (m + 1) < n)]
          have hsub : n - (m + 1) + 1 = n - m := by omega
          rw [hsub, Nat.mod_eq_of_lt (by omega)]
    have hrev_inj : ∀ a b, a < n → b < n → revModIdx hn0 a = revModIdx hn0 b → a = b := by
      intro a b ha hb h
      have hv := congrArg Fin.val h
      simp only [revModIdx, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
      by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
      · omega
      · subst ha0; simp [Nat.mod_eq_of_lt (by omega : n - b < n)] at hv; omega
      · subst hb0; simp [Nat.mod_eq_of_lt (by omega : n - a < n)] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega : n - a < n),
          Nat.mod_eq_of_lt (by omega : n - b < n)] at hv; omega
    have hrev_mod : revModIdx hn0 ((m + 1) % n) = revModIdx hn0 (m + 1) := by
      apply Fin.ext; simp [revModIdx]
    rcases linear_eq_adj_strict hP φ hj heq.symm with hconst | hmax | hmin
    · left; intro j _; rw [heq]; exact hconst (revModIdx hn0 j)
    · right; left; intro j hjlt hjm hjm1
      rw [heq]
      refine hmax (revModIdx hn0 j) ?_ ?_
      · intro h; rw [← hrev_mod] at h
        exact hjm1 (hrev_inj j ((m + 1) % n) hjlt (Nat.mod_lt _ hn0) h)
      · intro h; exact hjm (hrev_inj j m hjlt hm h)
    · right; right; intro j hjlt hjm hjm1
      rw [heq]
      refine hmin (revModIdx hn0 j) ?_ ?_
      · intro h; rw [← hrev_mod] at h
        exact hjm1 (hrev_inj j ((m + 1) % n) hjlt (Nat.mod_lt _ hn0) h)
      · intro h; exact hjm (hrev_inj j m hjlt hm h)

private theorem cyclicUnimodal_lowerBound_max {g : ℕ → ℝ} {n : ℕ}
    (hg : CyclicUnimodal g n) (h01 : g 0 < g 1) :
    let t : ℕ → Bool := fun m => decide (g 0 ≤ g m ∧ g m < g (m + 1))
    lowerBound t 0 n < n ∧ ∀ j, j < n → g j ≤ g (lowerBound t 0 n) := by
  classical
  have hn0 : 0 < n := by have := hg.hn; omega
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn0⟩, Finset.mem_univ _⟩
  obtain ⟨pmax, _, hpmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun (i : Fin n) => g i.val) hne
  set Smax := (Finset.univ : Finset (Fin n)).filter fun (i : Fin n) => g i.val = g pmax.val
  have hSmax_ne : Smax.Nonempty := ⟨pmax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  set p := Smax.min' hSmax_ne
  have hp_mem : p ∈ Smax := Finset.min'_mem Smax hSmax_ne
  have hp_eq : g p.val = g pmax.val := (Finset.mem_filter.mp hp_mem).2
  have hp_max : ∀ j, j < n → g j ≤ g p.val := by
    intro j hj
    rw [hp_eq]
    exact hpmax ⟨j, hj⟩ (Finset.mem_univ _)
  have hp_first : ∀ j, j < p.val → g j < g p.val := by
    intro j hj
    have hle := hp_max j (lt_trans hj p.isLt)
    refine lt_of_le_of_ne hle fun heq => ?_
    have hmem : (⟨j, lt_trans hj p.isLt⟩ : Fin n) ∈ Smax :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans hp_eq⟩
    have hmin := Finset.min'_le Smax _ hmem
    change p.val ≤ j at hmin
    omega
  have hp_pos : 0 < p.val := by
    by_contra h0
    have hp0 : p.val = 0 := by omega
    have h1 := hp_max 1 (by have := hg.hn; omega)
    rw [hp0] at h1; linarith
  set t : ℕ → Bool := fun m => decide (g 0 ≤ g m ∧ g m < g (m + 1))
  have ht_true : ∀ m, m < p.val → t m = true := by
    intro m hm
    simp only [t, decide_eq_true_eq]
    have h0m : g 0 ≤ g m := by
      by_cases hm0 : m = 0
      · subst hm0; exact le_rfl
      · by_cases hm1 : m = 1
        · subst hm1; exact h01.le
        · by_contra hlt
          push Not at hlt
          have h1p : g 1 ≤ g p.val := hp_max 1 (by have := hg.hn; omega)
          exact hg.no_alt 0 1 m p.val (by omega) (by omega) hm p.isLt
            ⟨h01, by linarith, by linarith, by linarith⟩
    refine ⟨h0m, ?_⟩
    by_cases hm0 : m = 0
    · subst hm0; exact h01
    · by_cases hm1 : m + 1 = p.val
      · rw [hm1]; exact hp_first m hm
      · by_contra hge
        push Not at hge
        have hmp : g m < g p.val := hp_first m hm
        have hm1p : g (m + 1) < g p.val := hp_first (m + 1) (by omega)
        rcases lt_or_eq_of_le hge with hlt | heq
        · rcases lt_or_eq_of_le h0m with h0m_lt | h0m_eq
          · exact hg.no_alt 0 m (m + 1) p.val (by omega) (by omega) (by omega) p.isLt
              ⟨h0m_lt, hlt, by linarith, hm1p⟩
          · have hm_gt1 : 1 < m := by
              by_contra hle1
              have hm1' : m = 1 := by omega
              subst hm1'; linarith
            exact hg.no_alt 0 1 (m + 1) p.val (by omega) (by omega) (by omega) p.isLt
              ⟨h01, by linarith, by linarith, hm1p⟩
        · rcases hg.adj_strict m (lt_trans hm p.isLt) heq.symm with hconst | hmax' | hmin'
          · linarith [hconst p.val p.isLt]
          · have hpm_ne : p.val ≠ m := by omega
            have hpm1_ne : p.val ≠ (m + 1) % n := by
              rw [Nat.mod_eq_of_lt (by omega : m + 1 < n)]; omega
            linarith [hmax' p.val p.isLt hpm_ne hpm1_ne]
          · have h0m_ne : 0 ≠ m := by omega
            have h0m1_ne : 0 ≠ (m + 1) % n := by
              rw [Nat.mod_eq_of_lt (by omega : m + 1 < n)]; omega
            linarith [hmin' 0 hn0 h0m_ne h0m1_ne]
  have ht_false : ∀ m, p.val ≤ m → m < n → t m = false := by
    intro m hpm hmn
    simp only [t, decide_eq_false_iff_not, not_and, not_lt]
    intro h0m
    by_cases hmp : m = p.val
    · subst hmp
      by_cases hlast : p.val + 1 = n
      · rw [hlast]; have hp0 := hg.period 0; rw [zero_add] at hp0; rw [hp0]; linarith
      · exact hp_max (p.val + 1) (by omega)
    · by_cases hlast : m + 1 = n
      · rw [hlast]; have hp0 := hg.period 0; rw [zero_add] at hp0; rw [hp0]; exact h0m
      · by_contra hlt
        push Not at hlt
        have h1p : g 1 ≤ g p.val := hp_max 1 (by have := hg.hn; omega)
        have hmp' : g m < g p.val := lt_of_lt_of_le hlt (hp_max (m + 1) (by omega))
        exact hg.no_alt 0 p.val m (m + 1) hp_pos (by omega) (by omega) (by omega)
          ⟨by linarith, hmp', by linarith, hlt⟩
  have hmono : ∀ m m', 0 ≤ m → m ≤ m' → m' < n → t m' = true → t m = true := by
    intro m m' _ hmm' hm'n htm'
    by_cases hm'p : m' < p.val
    · exact ht_true m (by omega)
    · rw [ht_false m' (by omega) hm'n] at htm'; cases htm'
  obtain ⟨_, _, hlt_t, hge_f⟩ := lowerBound_spec t hmono
  have hlb_eq : lowerBound t 0 n = p.val := by
    rcases lt_trichotomy (lowerBound t 0 n) p.val with hlt | heq | hgt
    · have hf := hge_f (lowerBound t 0 n) le_rfl (lt_trans hlt p.isLt)
      rw [ht_true _ hlt] at hf; cases hf
    · exact heq
    · have ht := hlt_t p.val (Nat.zero_le _) hgt
      rw [ht_false p.val le_rfl p.isLt] at ht; cases ht
  dsimp only
  rw [hlb_eq]
  exact ⟨p.isLt, hp_max⟩

private theorem cyclicUnimodal_zero_max {g : ℕ → ℝ} {n : ℕ}
    (hg : CyclicUnimodal g n) (h1 : g 1 ≤ g 0) (hlast : g (n - 1) ≤ g 0) :
    ∀ j, j < n → g j ≤ g 0 := by
  have hn := hg.hn
  intro j hj
  by_contra hgt
  push Not at hgt
  have hj0 : j ≠ 0 := fun h => by subst h; linarith
  have hj1 : j ≠ 1 := fun h => by subst h; linarith
  have hjlast : j ≠ n - 1 := fun h => by subst h; linarith
  rcases lt_or_eq_of_le h1 with h1lt | h1eq
  · rcases lt_or_eq_of_le hlast with hllt | hleq
    · exact hg.no_alt_min 0 1 j (n - 1) (by omega) (by omega) (by omega) (by omega)
        ⟨h1lt, by linarith, hllt, by linarith⟩
    · have hper : g (n - 1) = g ((n - 1) + 1) := by
        rw [Nat.sub_add_cancel (by omega)]; have := hg.period 0; rw [zero_add] at this; linarith
      rcases hg.adj_strict (n - 1) (by omega) hper with hconst | hmax | hmin
      · linarith [hconst j hj]
      · have hjmod : j ≠ ((n - 1) + 1) % n := by
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self]; exact hj0
        linarith [hmax j hj hjlast hjmod]
      · have h1mod : 1 ≠ ((n - 1) + 1) % n := by
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self]; omega
        linarith [hmin 1 (by omega) (by omega) h1mod]
  · rcases hg.adj_strict 0 (by omega) h1eq.symm with hconst | hmax | hmin
    · linarith [hconst j hj]
    · have hjmod : j ≠ (0 + 1) % n := by rw [zero_add, Nat.mod_eq_of_lt (by omega)]; exact hj1
      linarith [hmax j hj hj0 hjmod]
    · have hlmod : n - 1 ≠ (0 + 1) % n := by rw [zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      linarith [hmin (n - 1) (by omega) (by omega) hlmod]

/-- `O(log n)`-query program finding a vertex index maximizing a linear functional `φ` on any
strictly convex clockwise `n`-gon (`3 ≤ n`), built directly on `Cslib.Query.lowerBoundBy`. -/
@[expose] noncomputable def findMaxLinearQ {n : ℕ} (hn : 3 ≤ n) (φ : Plane →ₗ[ℝ] ℝ) :
    Cslib.FreeM (PolyQuery n) (Fin n) := by
  classical
  have hn0 : 0 < n := by omega
  exact do
    let v0 ← askVertex ⟨0, hn0⟩
    let v1 ← askVertex ⟨1, by omega⟩
    let vLast ← askVertex ⟨n - 1, by omega⟩
    if φ v0 < φ v1 then
      let k ← lowerBoundBy (fun m => do
        let vm ← askVertex (modIdx hn0 m)
        let vm1 ← askVertex (modIdx hn0 (m + 1))
        pure (decide (φ v0 ≤ φ vm ∧ φ vm < φ vm1))) 0 n
      pure (modIdx hn0 k)
    else if φ v0 < φ vLast then
      let k ← lowerBoundBy (fun m => do
        let vm ← askVertex (revModIdx hn0 m)
        let vm1 ← askVertex (revModIdx hn0 (m + 1))
        pure (decide (φ v0 ≤ φ vm ∧ φ vm < φ vm1))) 0 n
      pure (revModIdx hn0 k)
    else
      pure ⟨0, hn0⟩

theorem countQueries_findMaxLinearQ_le {n : ℕ} (hn : 3 ≤ n) (φ : Plane →ₗ[ℝ] ℝ)
    (oracle : {ι : Type} → PolyQuery n ι → ι) :
    (findMaxLinearQ hn φ).countQueries oracle ≤ 2 * (Nat.log 2 n + 1) + 3 := by
  classical
  have hn0 : 0 < n := by omega
  unfold findMaxLinearQ
  simp only [Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_lift,
    Cslib.FreeM.eval_lift, askVertex]
  by_cases h01 : φ (oracle (.readVertex ⟨0, hn0⟩)) < φ (oracle (.readVertex ⟨1, by omega⟩))
  · simp only [h01, ↓reduceIte, Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_pure,
      Nat.add_zero]
    refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
      (?_ : _ ≤ 2 * (Nat.log 2 n + 1)) 1) 1) 1) (by omega)
    refine le_trans (countQueries_lowerBoundBy_le oracle _ (c := 2) (lo := 0) (hi := n) ?_)
      (by simp)
    intro _ _ _
    simp [Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_lift]
  · simp only [h01, ↓reduceIte]
    by_cases h0L : φ (oracle (.readVertex ⟨0, hn0⟩)) < φ (oracle (.readVertex ⟨n - 1, by omega⟩))
    · simp only [h0L, ↓reduceIte, Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_pure,
        Nat.add_zero]
      refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
        (?_ : _ ≤ 2 * (Nat.log 2 n + 1)) 1) 1) 1) (by omega)
      refine le_trans (countQueries_lowerBoundBy_le oracle _ (c := 2) (lo := 0) (hi := n) ?_)
        (by simp)
      intro _ _ _
      simp [Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_lift]
    · simp only [h0L, ↓reduceIte, Cslib.FreeM.countQueries_pure]
      omega

theorem eval_findMaxLinearQ_max {n : ℕ} {P : Polygon Plane n} (hP : IsStrictlyConvexCW P)
    (φ : Plane →ₗ[ℝ] ℝ) :
    ∀ i : Fin n, φ (P i) ≤ φ (P ((findMaxLinearQ hP.1 φ).eval (polyOracle P))) := by
  classical
  have hn := hP.1
  have hn0 : 0 < n := by omega
  unfold findMaxLinearQ
  simp only [Cslib.FreeM.eval_bind, Cslib.FreeM.eval_lift, askVertex, polyOracle]
  by_cases h01 : φ (P ⟨0, hn0⟩) < φ (P ⟨1, by omega⟩)
  · simp only [h01, ↓reduceIte, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure, eval_lowerBoundBy,
      Cslib.FreeM.eval_lift, polyOracle]
    have hg := cyclicUnimodal_of_linear_fwd hP φ
    have h01' : φ (P (modIdx hn0 0)) < φ (P (modIdx hn0 1)) := by
      have h0 : modIdx hn0 0 = ⟨0, hn0⟩ := Fin.ext (by simp [modIdx])
      have h1 : modIdx hn0 1 = ⟨1, by omega⟩ :=
        Fin.ext (by simp [modIdx, Nat.mod_eq_of_lt (by omega : 1 < n)])
      rwa [h0, h1]
    have hres := cyclicUnimodal_lowerBound_max hg h01'
    have h0eq : modIdx hn0 0 = ⟨0, hn0⟩ := Fin.ext (by simp [modIdx])
    simp only [h0eq] at hres
    intro i
    have hi := hres.2 i.val i.isLt
    have hieq : modIdx hn0 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rwa [hieq] at hi
  · simp only [h01, ↓reduceIte]
    by_cases h0L : φ (P ⟨0, hn0⟩) < φ (P ⟨n - 1, by omega⟩)
    · simp only [h0L, ↓reduceIte, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure, eval_lowerBoundBy,
        Cslib.FreeM.eval_lift, polyOracle]
      have hg := cyclicUnimodal_of_linear_rev hP φ
      have h01' : φ (P (revModIdx hn0 0)) < φ (P (revModIdx hn0 1)) := by
        have h0 : revModIdx hn0 0 = ⟨0, hn0⟩ := Fin.ext (by simp [revModIdx])
        have h1 : revModIdx hn0 1 = ⟨n - 1, by omega⟩ := Fin.ext (by
          simp [revModIdx, Nat.mod_eq_of_lt (by omega : 1 < n),
            Nat.mod_eq_of_lt (by omega : n - 1 < n)])
        rwa [h0, h1]
      have hres := cyclicUnimodal_lowerBound_max hg h01'
      have h0eq : revModIdx hn0 0 = ⟨0, hn0⟩ := Fin.ext (by simp [revModIdx])
      simp only [h0eq] at hres
      intro i
      set k := (n - i.val) % n
      have hklt : k < n := Nat.mod_lt _ hn0
      have hki : revModIdx hn0 k = i := by
        apply Fin.ext
        simp only [revModIdx, k]
        by_cases hi0 : i.val = 0
        · simp [hi0]
        · have hi := i.isLt
          rw [Nat.mod_eq_of_lt (by omega : n - i.val < n),
            Nat.mod_eq_of_lt (by omega : n - i.val < n)]
          have hsub : n - (n - i.val) = i.val := by omega
          rw [hsub, Nat.mod_eq_of_lt hi]
      have hi := hres.2 k hklt
      rwa [hki] at hi
    · simp only [h0L, ↓reduceIte, Cslib.FreeM.eval_pure]
      push Not at h01 h0L
      have hg := cyclicUnimodal_of_linear_fwd hP φ
      have h0eq : modIdx hn0 0 = ⟨0, hn0⟩ := Fin.ext (by simp [modIdx])
      have h1eq : modIdx hn0 1 = ⟨1, by omega⟩ :=
        Fin.ext (by simp [modIdx, Nat.mod_eq_of_lt (by omega : 1 < n)])
      have hLeq : modIdx hn0 (n - 1) = ⟨n - 1, by omega⟩ :=
        Fin.ext (by simp [modIdx, Nat.mod_eq_of_lt (by omega : n - 1 < n)])
      have hmax := cyclicUnimodal_zero_max hg (by rwa [h0eq, h1eq]) (by rwa [h0eq, hLeq])
      rw [h0eq] at hmax
      intro i
      have hi := hmax i.val i.isLt
      have hieq : modIdx hn0 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      rwa [hieq] at hi

/-- Monotonicity of a linear functional along the two clockwise chains between its global minimum
`iMin` and global maximum `iMax` on a strictly convex polygon. -/
private theorem linear_chains_monotone {n : ℕ} {P : Polygon Plane n}
    (hP : IsStrictlyConvexCW P) (φ : Plane →ₗ[ℝ] ℝ) {iMin iMax : Fin n}
    (hmin : ∀ i : Fin n, φ (P iMin) ≤ φ (P i))
    (hmax : ∀ i : Fin n, φ (P i) ≤ φ (P iMax)) :
    let hn0 : 0 < n := by have := hP.1; omega
    let len1 := (iMax.val + n - iMin.val) % n
    let len2 := (iMin.val + n - iMax.val) % n
    (∀ k₁ k₂, k₁ ≤ k₂ → k₂ ≤ len1 →
      φ (P (modIdx hn0 (iMin.val + k₁))) ≤ φ (P (modIdx hn0 (iMin.val + k₂)))) ∧
    (∀ k₁ k₂, k₁ ≤ k₂ → k₂ ≤ len2 →
      φ (P (modIdx hn0 (iMax.val + k₂))) ≤ φ (P (modIdx hn0 (iMax.val + k₁)))) := by
  have hn0 : 0 < n := by have := hP.1; omega
  have hmod_wrap : ∀ (s : Fin n) (x : ℕ), x < n → ¬ s.val + x < n →
      (s.val + x) % n = s.val + x - n := by
    intro s x hx hge
    have hs := s.isLt
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hcyc_arc : ∀ (s : Fin n) (a b c : ℕ), 0 < a → a < b → b < c → c < n →
      IsCyclic4 s (modIdx hn0 (s.val + a)) (modIdx hn0 (s.val + b)) (modIdx hn0 (s.val + c)) := by
    intro s a b c ha hab hbc hcn
    have htri : ∀ x y z : ℕ, x < y → y < z → z < n →
        IsCyclicOrder (modIdx hn0 (s.val + x)) (modIdx hn0 (s.val + y))
          (modIdx hn0 (s.val + z)) := by
      intro x y z hxy hyz hzn
      rw [isCyclicOrder_iff_val]
      simp only [modIdx]
      have hs := s.isLt
      by_cases hx : s.val + x < n <;> by_cases hy : s.val + y < n <;> by_cases hz : s.val + z < n
      · rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hz]; omega
      · rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, hmod_wrap s z hzn hz]; omega
      · omega
      · rw [Nat.mod_eq_of_lt hx, hmod_wrap s y (by omega) hy, hmod_wrap s z hzn hz]; omega
      · omega
      · omega
      · omega
      · rw [hmod_wrap s x (by omega) hx, hmod_wrap s y (by omega) hy, hmod_wrap s z hzn hz]; omega
    have hs0 : modIdx hn0 (s.val + 0) = s := Fin.ext (by simp [modIdx, Nat.mod_eq_of_lt s.isLt])
    have h1 := htri 0 a b ha hab (by omega); rw [hs0] at h1
    have h2 := (htri 0 b c (by omega) hbc hcn).rotate; rw [hs0] at h2
    have h3 := (htri 0 a c ha (by omega) hcn).rotate.rotate; rw [hs0] at h3
    exact ⟨h1, htri a b c hab hbc hcn, h2, h3⟩
  constructor
  · intro k₁ k₂ h12 h2len
    by_contra hgt
    push Not at hgt
    have hlen_lt : (iMax.val + n - iMin.val) % n < n := Nat.mod_lt _ hn0
    have hk12 : k₁ < k₂ := lt_of_le_of_ne h12 fun h => by subst h; linarith
    have hk1_pos : 0 < k₁ := by
      by_contra h0
      have hk10 : k₁ = 0 := by omega
      subst hk10
      have h0eq : modIdx hn0 (iMin.val + 0) = iMin :=
        Fin.ext (by simp [modIdx, Nat.mod_eq_of_lt iMin.isLt])
      have hle := hmin (modIdx hn0 (iMin.val + k₂))
      rw [h0eq] at hgt
      linarith
    have hk2_lt : k₂ < (iMax.val + n - iMin.val) % n := by
      by_contra hge
      have heq : k₂ = (iMax.val + n - iMin.val) % n := by omega
      subst heq
      have hmax_eq : modIdx hn0 (iMin.val + (iMax.val + n - iMin.val) % n) = iMax :=
        modIdx_add_cwOff hn0 iMin iMax
      have hle := hmax (modIdx hn0 (iMin.val + k₁))
      rw [hmax_eq] at hgt
      linarith
    have h4 := hcyc_arc iMin k₁ k₂ ((iMax.val + n - iMin.val) % n) hk1_pos hk12 hk2_lt hlen_lt
    rw [modIdx_add_cwOff hn0 iMin iMax] at h4
    have hmin_le := hmin (modIdx hn0 (iMin.val + k₂))
    have hmax_ge := hmax (modIdx hn0 (iMin.val + k₁))
    exact hP.linear_no_alternation φ h4 ⟨by linarith, hgt, by linarith, by linarith⟩
  · intro k₁ k₂ h12 h2len
    by_contra hgt
    push Not at hgt
    have hlen_lt : (iMin.val + n - iMax.val) % n < n := Nat.mod_lt _ hn0
    have hk12 : k₁ < k₂ := lt_of_le_of_ne h12 fun h => by subst h; linarith
    have hk1_pos : 0 < k₁ := by
      by_contra h0
      have hk10 : k₁ = 0 := by omega
      subst hk10
      have h0eq : modIdx hn0 (iMax.val + 0) = iMax :=
        Fin.ext (by simp [modIdx, Nat.mod_eq_of_lt iMax.isLt])
      have hle := hmax (modIdx hn0 (iMax.val + k₂))
      rw [h0eq] at hgt
      linarith
    have hk2_lt : k₂ < (iMin.val + n - iMax.val) % n := by
      by_contra hge
      have heq : k₂ = (iMin.val + n - iMax.val) % n := by omega
      subst heq
      have hmin_eq : modIdx hn0 (iMax.val + (iMin.val + n - iMax.val) % n) = iMin :=
        modIdx_add_cwOff hn0 iMax iMin
      have hle := hmin (modIdx hn0 (iMax.val + k₁))
      rw [hmin_eq] at hgt
      linarith
    have h4 := hcyc_arc iMax k₁ k₂ ((iMin.val + n - iMax.val) % n) hk1_pos hk12 hk2_lt hlen_lt
    rw [modIdx_add_cwOff hn0 iMax iMin] at h4
    have hmin_le := hmin (modIdx hn0 (iMax.val + k₁))
    have hmax_ge := hmax (modIdx hn0 (iMax.val + k₂))
    exact hP.linear_no_alternation_min φ h4 ⟨by linarith, hgt, by linarith, by linarith⟩

/-- Pick whichever index from a non-empty list minimizes `|φ (P i) - c|`. -/
@[expose] noncomputable def pickMinAbs {n : ℕ} (φ : Plane →ₗ[ℝ] ℝ) (c : ℝ) :
    (Fin n × Plane) → List (Fin n × Plane) → Fin n × Plane
  | best, [] => best
  | best, x :: xs =>
    if |φ x.2 - c| ≤ |φ best.2 - c| then pickMinAbs φ c x xs else pickMinAbs φ c best xs

private theorem pickMinAbs_le {n : ℕ} (φ : Plane →ₗ[ℝ] ℝ) (c : ℝ)
    (b : Fin n × Plane) (l : List (Fin n × Plane)) :
    |φ (pickMinAbs φ c b l).2 - c| ≤ |φ b.2 - c| ∧
    ∀ x ∈ l, |φ (pickMinAbs φ c b l).2 - c| ≤ |φ x.2 - c| := by
  induction l generalizing b with
  | nil => simp [pickMinAbs]
  | cons y ys ih =>
    unfold pickMinAbs
    split_ifs with h
    · obtain ⟨h1, h2⟩ := ih y
      refine ⟨le_trans h1 h, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact h1
      · exact h2 x hmem
    · obtain ⟨h1, h2⟩ := ih b
      refine ⟨h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · linarith
      · exact h2 x hmem

private theorem pickMinAbs_snd_eq {n : ℕ} {P : Polygon Plane n} (φ : Plane →ₗ[ℝ] ℝ) (c : ℝ)
    (b : Fin n × Plane) (l : List (Fin n × Plane))
    (hb : b.2 = P b.1) (hl : ∀ x ∈ l, x.2 = P x.1) :
    (pickMinAbs φ c b l).2 = P (pickMinAbs φ c b l).1 := by
  induction l generalizing b with
  | nil => exact hb
  | cons y ys ih =>
    unfold pickMinAbs
    split_ifs
    · exact ih y (hl y (List.mem_cons_self ..)) (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    · exact ih b hb (fun x hx => hl x (List.mem_cons_of_mem _ hx))

/-- `O(log n)`-query program finding a vertex index `f : Fin n` minimizing `|φ (P f) - c|` on any
strictly convex clockwise `n`-gon (`3 ≤ n`), using `findMaxLinearQ` and two monotone chain
bisections via `Cslib.Query.lowerBoundBy`. -/
@[expose] noncomputable def findMinAbsAffQ {n : ℕ} (hn : 3 ≤ n) (φ : Plane →ₗ[ℝ] ℝ) (c : ℝ) :
    Cslib.FreeM (PolyQuery n) (Fin n) := by
  classical
  have hn0 : 0 < n := by omega
  exact do
    let iMax ← findMaxLinearQ hn φ
    let iMin ← findMaxLinearQ hn (-φ)
    let len1 := (iMax.val + n - iMin.val) % n
    let len2 := (iMin.val + n - iMax.val) % n
    let k1 ← lowerBoundBy (fun m => do
      let vm ← askVertex (modIdx hn0 (iMin.val + m))
      pure (decide (φ vm < c))) 0 len1
    let k2 ← lowerBoundBy (fun m => do
      let vm ← askVertex (modIdx hn0 (iMax.val + m))
      pure (decide (c < φ vm))) 0 len2
    let j1 := modIdx hn0 (iMin.val + k1)
    let j2 := modIdx hn0 (iMin.val + (k1 - 1))
    let j3 := modIdx hn0 (iMax.val + k2)
    let j4 := modIdx hn0 (iMax.val + (k2 - 1))
    let pMin ← askVertex iMin
    let pMax ← askVertex iMax
    let p1 ← askVertex j1
    let p2 ← askVertex j2
    let p3 ← askVertex j3
    let p4 ← askVertex j4
    pure (pickMinAbs φ c (iMin, pMin)
      [(iMax, pMax), (j1, p1), (j2, p2), (j3, p3), (j4, p4)]).1

theorem countQueries_findMinAbsAffQ_le {n : ℕ} (hn : 3 ≤ n) (φ : Plane →ₗ[ℝ] ℝ) (c : ℝ)
    (oracle : {ι : Type} → PolyQuery n ι → ι) :
    (findMinAbsAffQ hn φ c).countQueries oracle ≤ 6 * (Nat.log 2 n + 1) + 12 := by
  classical
  have hn0 : 0 < n := by omega
  unfold findMinAbsAffQ
  simp only [Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_lift,
    Cslib.FreeM.countQueries_pure, askVertex]
  have h1 := countQueries_findMaxLinearQ_le hn φ oracle
  have h2 := countQueries_findMaxLinearQ_le hn (-φ) oracle
  set iMax := (findMaxLinearQ hn φ).eval oracle
  set iMin := (findMaxLinearQ hn (-φ)).eval oracle
  have hlen1 : (iMax.val + n - iMin.val) % n ≤ n := le_of_lt (Nat.mod_lt _ hn0)
  have hlen2 : (iMin.val + n - iMax.val) % n ≤ n := le_of_lt (Nat.mod_lt _ hn0)
  have h3 := countQueries_lowerBoundBy_le oracle
    (fun m => do
      let vm ← Cslib.FreeM.lift (PolyQuery.readVertex (modIdx hn0 (iMin.val + m)))
      pure (decide (φ vm < c)))
    (c := 1) (lo := 0) (hi := (iMax.val + n - iMin.val) % n) fun _ _ _ => by
      simp [Cslib.FreeM.countQueries_lift]
  have h4 := countQueries_lowerBoundBy_le oracle
    (fun m => do
      let vm ← Cslib.FreeM.lift (PolyQuery.readVertex (modIdx hn0 (iMax.val + m)))
      pure (decide (c < φ vm)))
    (c := 1) (lo := 0) (hi := (iMin.val + n - iMax.val) % n) fun _ _ _ => by
      simp [Cslib.FreeM.countQueries_lift]
  simp only [Nat.sub_zero, one_mul] at h3 h4
  have hlog1 : Nat.log 2 ((iMax.val + n - iMin.val) % n) ≤ Nat.log 2 n := Nat.log_mono_right hlen1
  have hlog2 : Nat.log 2 ((iMin.val + n - iMax.val) % n) ≤ Nat.log 2 n := Nat.log_mono_right hlen2
  omega

theorem eval_findMinAbsAffQ_min {n : ℕ} {P : Polygon Plane n} (hP : IsStrictlyConvexCW P)
    (φ : Plane →ₗ[ℝ] ℝ) (c : ℝ) :
    ∀ i : Fin n,
      |φ (P ((findMinAbsAffQ hP.1 φ c).eval (polyOracle P))) - c| ≤ |φ (P i) - c| := by
  classical
  have hn := hP.1
  have hn0 : 0 < n := by omega
  unfold findMinAbsAffQ
  simp only [Cslib.FreeM.eval_bind, Cslib.FreeM.eval_lift, Cslib.FreeM.eval_pure,
    eval_lowerBoundBy, askVertex, polyOracle]
  set iMax := (findMaxLinearQ hn φ).eval (polyOracle P)
  set iMin := (findMaxLinearQ hn (-φ)).eval (polyOracle P)
  have hmax : ∀ i : Fin n, φ (P i) ≤ φ (P iMax) := eval_findMaxLinearQ_max hP φ
  have hmin : ∀ i : Fin n, φ (P iMin) ≤ φ (P i) := fun i => by
    have h := eval_findMaxLinearQ_max hP (-φ) i
    simp only [LinearMap.neg_apply, neg_le_neg_iff] at h
    exact h
  obtain ⟨hchain1, hchain2⟩ := linear_chains_monotone hP φ hmin hmax
  set len1 := (iMax.val + n - iMin.val) % n
  set len2 := (iMin.val + n - iMax.val) % n
  set t1 : ℕ → Bool := fun m => decide (φ (P (modIdx hn0 (iMin.val + m))) < c)
  set t2 : ℕ → Bool := fun m => decide (c < φ (P (modIdx hn0 (iMax.val + m))))
  set k1 := lowerBound t1 0 len1
  set k2 := lowerBound t2 0 len2
  set j1 := modIdx hn0 (iMin.val + k1)
  set j2 := modIdx hn0 (iMin.val + (k1 - 1))
  set j3 := modIdx hn0 (iMax.val + k2)
  set j4 := modIdx hn0 (iMax.val + (k2 - 1))
  set res := pickMinAbs φ c (iMin, P iMin)
    [(iMax, P iMax), (j1, P j1), (j2, P j2), (j3, P j3), (j4, P j4)]
  have hres_snd : res.2 = P res.1 := pickMinAbs_snd_eq φ c _ _ rfl (by simp)
  obtain ⟨hres_min, hres_list⟩ := pickMinAbs_le φ c (iMin, P iMin)
    [(iMax, P iMax), (j1, P j1), (j2, P j2), (j3, P j3), (j4, P j4)]
  rw [hres_snd] at hres_min hres_list
  have hres_max : |φ (P res.1) - c| ≤ |φ (P iMax) - c| := hres_list (iMax, P iMax) (by simp)
  have hres_j1 : |φ (P res.1) - c| ≤ |φ (P j1) - c| := hres_list (j1, P j1) (by simp)
  have hres_j2 : |φ (P res.1) - c| ≤ |φ (P j2) - c| := hres_list (j2, P j2) (by simp)
  have hres_j3 : |φ (P res.1) - c| ≤ |φ (P j3) - c| := hres_list (j3, P j3) (by simp)
  have hres_j4 : |φ (P res.1) - c| ≤ |φ (P j4) - c| := hres_list (j4, P j4) (by simp)
  have ht1_mono : ∀ m m', 0 ≤ m → m ≤ m' → m' < len1 → t1 m' = true → t1 m = true := by
    intro m m' _ hmm' hm' hm't
    simp only [t1, decide_eq_true_eq] at hm't ⊢
    exact lt_of_le_of_lt (hchain1 m m' hmm' (le_of_lt hm')) hm't
  have ht2_mono : ∀ m m', 0 ≤ m → m ≤ m' → m' < len2 → t2 m' = true → t2 m = true := by
    intro m m' _ hmm' hm' hm't
    simp only [t2, decide_eq_true_eq] at hm't ⊢
    exact lt_of_lt_of_le hm't (hchain2 m m' hmm' (le_of_lt hm'))
  obtain ⟨_, hk1_le, hk1_lt, hk1_ge⟩ := lowerBound_spec t1 ht1_mono
  obtain ⟨_, hk2_le, hk2_lt, hk2_ge⟩ := lowerBound_spec t2 ht2_mono
  simp only [Nat.max_eq_right (Nat.zero_le _)] at hk1_le hk2_le
  intro i
  by_cases hiMin : i = iMin
  · subst hiMin; exact hres_min
  · by_cases hiMax : i = iMax
    · subst hiMax; exact hres_max
    · by_cases heq : iMin = iMax
      · have hconst : φ (P i) = φ (P iMin) := by
          have h1 := hmin i; have h2 := hmax i; rw [← heq] at h2; linarith
        rw [hconst]; exact hres_min
      · set d1 := (i.val + n - iMin.val) % n
        set d2 := (i.val + n - iMax.val) % n
        have hd1_eq : modIdx hn0 (iMin.val + d1) = i := modIdx_add_cwOff hn0 iMin i
        have hd2_eq : modIdx hn0 (iMax.val + d2) = i := modIdx_add_cwOff hn0 iMax i
        rcases cwOff_split heq hiMin hiMax with hd1 | hd2
        · -- `i` lies on monotone-increasing chain 1 (`d1 < len1`).
          rcases lt_or_ge d1 k1 with hlt | hge
          · have h1 := hchain1 d1 (k1 - 1) (by omega) (by omega)
            have hlt_c : φ (P j2) < c := by
              have ht := hk1_lt (k1 - 1) (Nat.zero_le _) (by omega)
              simpa only [t1, decide_eq_true_eq, j2] using ht
            rw [hd1_eq] at h1
            have habs : |φ (P j2) - c| ≤ |φ (P i) - c| := by
              rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
            exact le_trans hres_j2 habs
          · have h1 := hchain1 k1 d1 hge (le_of_lt hd1)
            have hge_c : c ≤ φ (P j1) := by
              have hf := hk1_ge k1 le_rfl (by omega)
              simpa only [t1, decide_eq_false_iff_not, not_lt, j1] using hf
            rw [hd1_eq] at h1
            have habs : |φ (P j1) - c| ≤ |φ (P i) - c| := by
              rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
            exact le_trans hres_j1 habs
        · -- `i` lies on monotone-decreasing chain 2 (`d2 < len2`).
          rcases lt_or_ge d2 k2 with hlt | hge
          · have h1 := hchain2 d2 (k2 - 1) (by omega) (by omega)
            have hgt_c : c < φ (P j4) := by
              have ht := hk2_lt (k2 - 1) (Nat.zero_le _) (by omega)
              simpa only [t2, decide_eq_true_eq, j4] using ht
            rw [hd2_eq] at h1
            have habs : |φ (P j4) - c| ≤ |φ (P i) - c| := by
              rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
            exact le_trans hres_j4 habs
          · have h1 := hchain2 k2 d2 hge (le_of_lt hd2)
            have hle_c : φ (P j3) ≤ c := by
              have hf := hk2_ge k2 le_rfl (by omega)
              simpa only [t2, decide_eq_false_iff_not, not_lt, j3] using hf
            rw [hd2_eq] at h1
            have habs : |φ (P j3) - c| ≤ |φ (P i) - c| := by
              rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
            exact le_trans hres_j3 habs

/-- Coordinate projection linear functional `p ↦ p j`. -/
@[expose] def coordLin (j : Fin 2) : Plane →ₗ[ℝ] ℝ where
  toFun p := p j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Linear part of `perpLineVal p u v`: `p ↦ (v 0 - u 0) * p 1 - (v 1 - u 1) * p 0`. -/
@[expose] def perpLineLin (u v : Plane) : Plane →ₗ[ℝ] ℝ where
  toFun p := (v 0 - u 0) * p 1 - (v 1 - u 1) * p 0
  map_add' p q := by simp only [PiLp.add_apply]; ring
  map_smul' r p := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Linear part of `bisectorVal p u v`: `p ↦ (v 0 - u 0) * p 0 + (v 1 - u 1) * p 1`. -/
@[expose] def bisectorLin (u v : Plane) : Plane →ₗ[ℝ] ℝ where
  toFun p := (v 0 - u 0) * p 0 + (v 1 - u 1) * p 1
  map_add' p q := by simp only [PiLp.add_apply]; ring
  map_smul' r p := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private theorem perpLineVal_eq_sub (p u v : Plane) :
    perpLineVal p u v = perpLineLin u v p - perpLineLin u v u := by
  rw [perpLineVal_coords]; unfold perpLineLin; dsimp; ring

private theorem bisectorVal_eq_sub (p u v : Plane) :
    bisectorVal p u v =
      bisectorLin u v p - ((u 0 + v 0) / 2 * (v 0 - u 0) + (u 1 + v 1) / 2 * (v 1 - u 1)) := by
  rw [bisectorVal_coords]; unfold bisectorLin; dsimp; ring

/-- Pick whichever of `(ePos, pePos)` or `(eNeg, peNeg)` has larger `|perpLineVal · pu pv|`. -/
@[expose] noncomputable def pickFarPair {n : ℕ} (pu pv : Plane)
    (ePos : Fin n) (pePos : Plane) (eNeg : Fin n) (peNeg : Plane) : Fin n × Plane :=
  if |perpLineVal peNeg pu pv| ≤ |perpLineVal pePos pu pv| then (ePos, pePos) else (eNeg, peNeg)

/-- Pick whichever of `(u, v, e)` or `(u, v, f)` gives the valid triple of larger radius. -/
@[expose] noncomputable def pickBestTriple {n : ℕ} (u v e f : Fin n)
    (pu pv pe pf : Plane) : Fin n × Fin n × Fin n :=
  if tripleRadius pu pv pf ≤ tripleRadius pu pv pe ∧ u ≠ v ∧ e ≠ u ∧ e ≠ v then
    (u, v, e)
  else
    (u, v, f)

/-- Given a dominant bounding-box diagonal `(u, v)` and its coordinates `(pu, pv)`, find the
farthest vertex `e` from the line `uv` (Case 1) and the nearest vertex `f` to the perpendicular
bisector of `uv` (Case 2) in `O(log n)` queries and return the better triple. -/
@[expose] noncomputable def approx3FromPairQ {n : ℕ} (hn : 3 ≤ n) (u v : Fin n)
    (pu pv : Plane) : Cslib.FreeM (PolyQuery n) (Fin n × Fin n × Fin n) := by
  classical
  exact do
    let ePos ← findMaxLinearQ hn (perpLineLin pu pv)
    let eNeg ← findMaxLinearQ hn (-perpLineLin pu pv)
    let pePos ← askVertex ePos
    let peNeg ← askVertex eNeg
    let (e, pe) := pickFarPair pu pv ePos pePos eNeg peNeg
    let midC := (pu 0 + pv 0) / 2 * (pv 0 - pu 0) + (pu 1 + pv 1) / 2 * (pv 1 - pu 1)
    let f ← findMinAbsAffQ hn (bisectorLin pu pv) midC
    let pf ← askVertex f
    pure (pickBestTriple u v e f pu pv pe pf)

private theorem countQueries_approx3FromPairQ_le {n : ℕ} (hn : 3 ≤ n) (u v : Fin n)
    (pu pv : Plane) (oracle : {ι : Type} → PolyQuery n ι → ι) :
    (approx3FromPairQ hn u v pu pv).countQueries oracle ≤ 10 * (Nat.log 2 n + 1) + 21 := by
  classical
  unfold approx3FromPairQ
  simp only [Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_lift,
    Cslib.FreeM.countQueries_pure, askVertex]
  have he1 := countQueries_findMaxLinearQ_le hn (perpLineLin pu pv) oracle
  have he2 := countQueries_findMaxLinearQ_le hn (-perpLineLin pu pv) oracle
  have hf := countQueries_findMinAbsAffQ_le hn (bisectorLin pu pv)
    ((pu 0 + pv 0) / 2 * (pv 0 - pu 0) + (pu 1 + pv 1) / 2 * (pv 1 - pu 1)) oracle
  omega

private theorem eval_approx3FromPairQ_spec {n : ℕ} {P : Polygon Plane n}
    (hP : IsStrictlyConvexCW P) (u v : Fin n) (hrMax_pos : 0 < rMax P 3)
    (hbound :
      ∀ {e f : Fin n},
        (∀ i : Fin n, |perpLineVal (P i) (P u) (P v)| ≤ |perpLineVal (P e) (P u) (P v)|) →
        (∀ i : Fin n, |bisectorVal (P f) (P u) (P v)| ≤ |bisectorVal (P i) (P u) (P v)|) →
        (u ≠ v ∧ e ≠ u ∧ e ≠ v ∧
          rMax P 3 / (2 * Real.sqrt 2) ≤ tripleRadius (P u) (P v) (P e)) ∨
        (u ≠ v ∧ f ≠ u ∧ f ≠ v ∧
          rMax P 3 / (2 * Real.sqrt 2) ≤ tripleRadius (P u) (P v) (P f))) :
    let res := (approx3FromPairQ hP.1 u v (P u) (P v)).eval (polyOracle P)
    res.1 ≠ res.2.1 ∧ res.1 ≠ res.2.2 ∧ res.2.1 ≠ res.2.2 ∧
    rMax P 3 / (2 * Real.sqrt 2) ≤ tripleRadius (P res.1) (P res.2.1) (P res.2.2) := by
  classical
  have hn := hP.1
  dsimp only [approx3FromPairQ]
  simp only [Cslib.FreeM.eval_bind, Cslib.FreeM.eval_lift, Cslib.FreeM.eval_pure, askVertex,
    polyOracle]
  set ePos := (findMaxLinearQ hn (perpLineLin (P u) (P v))).eval (polyOracle P)
  set eNeg := (findMaxLinearQ hn (-perpLineLin (P u) (P v))).eval (polyOracle P)
  set e := if |perpLineVal (P eNeg) (P u) (P v)| ≤ |perpLineVal (P ePos) (P u) (P v)|
           then ePos else eNeg
  set midC := (P u 0 + P v 0) / 2 * (P v 0 - P u 0) + (P u 1 + P v 1) / 2 * (P v 1 - P u 1)
  set f := (findMinAbsAffQ hn (bisectorLin (P u) (P v)) midC).eval (polyOracle P)
  have he_opt : ∀ i : Fin n, |perpLineVal (P i) (P u) (P v)| ≤ |perpLineVal (P e) (P u) (P v)| := by
    intro i
    have hpos_max : ∀ j : Fin n,
        perpLineVal (P j) (P u) (P v) ≤ perpLineVal (P ePos) (P u) (P v) := by
      intro j
      rw [perpLineVal_eq_sub (P j), perpLineVal_eq_sub (P ePos)]
      linarith [eval_findMaxLinearQ_max hP (perpLineLin (P u) (P v)) j]
    have hneg_min : ∀ j : Fin n,
        perpLineVal (P eNeg) (P u) (P v) ≤ perpLineVal (P j) (P u) (P v) := by
      intro j
      rw [perpLineVal_eq_sub (P j), perpLineVal_eq_sub (P eNeg)]
      have h := eval_findMaxLinearQ_max hP (-perpLineLin (P u) (P v)) j
      simp only [LinearMap.neg_apply, neg_le_neg_iff] at h
      linarith
    have h1 : perpLineVal (P i) (P u) (P v) ≤ |perpLineVal (P ePos) (P u) (P v)| :=
      le_trans (hpos_max i) (le_abs_self _)
    have h2 : -perpLineVal (P i) (P u) (P v) ≤ |perpLineVal (P eNeg) (P u) (P v)| :=
      le_trans (neg_le_neg (hneg_min i)) (neg_le_abs _)
    dsimp only [e]
    split_ifs with hcmp
    · exact abs_le.mpr ⟨by linarith, h1⟩
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hf_opt : ∀ i : Fin n, |bisectorVal (P f) (P u) (P v)| ≤ |bisectorVal (P i) (P u) (P v)| := by
    intro i
    rw [bisectorVal_eq_sub (P f), bisectorVal_eq_sub (P i)]
    exact eval_findMinAbsAffQ_min hP (bisectorLin (P u) (P v)) midC i
  have hor := hbound he_opt hf_opt
  have hpair : pickFarPair (P u) (P v) ePos (P ePos) eNeg (P eNeg) = (e, P e) := by
    unfold pickFarPair; dsimp only [e]; split_ifs <;> rfl
  rw [hpair]
  unfold pickBestTriple
  dsimp only
  split_ifs with hcond
  · rcases hor with ⟨huv, heu, hev, hre⟩ | ⟨_, _, _, hrf⟩
    · exact ⟨huv, heu.symm, hev.symm, hre⟩
    · exact ⟨hcond.2.1, hcond.2.2.1.symm, hcond.2.2.2.symm, le_trans hrf hcond.1⟩
  · rcases hor with ⟨huv, heu, hev, hre⟩ | ⟨huv, hfu, hfv, hrf⟩
    · have hlt : tripleRadius (P u) (P v) (P e) < tripleRadius (P u) (P v) (P f) := by
        by_contra hle; push Not at hle
        exact hcond ⟨hle, huv, heu, hev⟩
      have hrf_pos : 0 < tripleRadius (P u) (P v) (P f) := by
        have hbound_pos : 0 < rMax P 3 / (2 * Real.sqrt 2) := by positivity
        linarith
      have hfu : f ≠ u := by
        intro h; rw [h] at hrf_pos; linarith [tripleRadius_self_left (P u) (P v)]
      have hfv : f ≠ v := by
        intro h; rw [h] at hrf_pos; linarith [tripleRadius_self_right (P u) (P v)]
      exact ⟨huv, hfu.symm, hfv.symm, le_trans hre hlt.le⟩
    · exact ⟨huv, hfu.symm, hfv.symm, hrf⟩

/-- **The `O(log n)`-Query `1 / (2 √2)`-Approximation Algorithm for Max-Min 3-Dispersion**
(Section 5, `main.tex:871-936`): locates the four extreme vertices `(a, b, c, d)` via four
`findMaxLinearQ` calls, selects the dominant bounding-box diagonal `(u, v) ∈ {(a, c), (d, b)}`,
and runs `approx3FromPairQ` to return whichever of `(u, v, e)` (Case 1) or `(u, v, f)` (Case 2)
achieves the larger packing radius. -/
@[expose] noncomputable def approx3QueryProg (n : ℕ) (hn : 3 ≤ n) :
    Cslib.FreeM (PolyQuery n) (Fin n × Fin n × Fin n) := by
  classical
  exact do
    let a ← findMaxLinearQ hn (-coordLin 0)
    let b ← findMaxLinearQ hn (coordLin 1)
    let c ← findMaxLinearQ hn (coordLin 0)
    let d ← findMaxLinearQ hn (-coordLin 1)
    let pa ← askVertex a
    let pb ← askVertex b
    let pc ← askVertex c
    let pd ← askVertex d
    if pb 1 - pd 1 ≤ pc 0 - pa 0 then
      approx3FromPairQ hn a c pa pc
    else
      approx3FromPairQ hn d b pd pb

/-- **Theorem 5.1 (Query Complexity & Approximation Guarantee)** (`main.tex:901-936`):
for every strictly convex clockwise `n`-gon `P` (`3 ≤ n`), `approx3QueryProg n hn`
1. makes at most `18 * (Nat.log 2 n + 1) + 37` vertex queries (`O(log n)`), and
2. outputs three pairwise distinct vertex indices `(i, j, l)` forming a valid congruent 3-disk
   packing of radius `r = tripleRadius (P i) (P j) (P l)` satisfying
   `rMax P 3 / (2 * Real.sqrt 2) ≤ r`. -/
theorem theorem_5_1 {n : ℕ} {P : Polygon Plane n} (hP : IsStrictlyConvexCW P) :
    let prog := approx3QueryProg n hP.1
    let res := prog.eval (polyOracle P)
    prog.countQueries (polyOracle P) ≤ 18 * (Nat.log 2 n + 1) + 37 ∧
    res.1 ≠ res.2.1 ∧ res.1 ≠ res.2.2 ∧ res.2.1 ≠ res.2.2 ∧
    IsDiskPacking P {res.1, res.2.1, res.2.2} (tripleRadius (P res.1) (P res.2.1) (P res.2.2)) ∧
    rMax P 3 / (2 * Real.sqrt 2) ≤ tripleRadius (P res.1) (P res.2.1) (P res.2.2) := by
  classical
  have hn := hP.1
  -- 1. Query count bound.
  have hqueries :
      (approx3QueryProg n hn).countQueries (polyOracle P) ≤ 18 * (Nat.log 2 n + 1) + 37 := by
    unfold approx3QueryProg
    simp only [Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_lift,
      Cslib.FreeM.eval_lift, askVertex, polyOracle]
    have ha := countQueries_findMaxLinearQ_le hn (-coordLin 0) (polyOracle P)
    have hb := countQueries_findMaxLinearQ_le hn (coordLin 1) (polyOracle P)
    have hc := countQueries_findMaxLinearQ_le hn (coordLin 0) (polyOracle P)
    have hd := countQueries_findMaxLinearQ_le hn (-coordLin 1) (polyOracle P)
    set a := (findMaxLinearQ hn (-coordLin 0)).eval (polyOracle P)
    set b := (findMaxLinearQ hn (coordLin 1)).eval (polyOracle P)
    set c := (findMaxLinearQ hn (coordLin 0)).eval (polyOracle P)
    set d := (findMaxLinearQ hn (-coordLin 1)).eval (polyOracle P)
    by_cases haxis : P b 1 - P d 1 ≤ P c 0 - P a 0
    · simp only [haxis, ↓reduceIte]
      have hp := countQueries_approx3FromPairQ_le hn a c (P a) (P c) (polyOracle P)
      omega
    · simp only [haxis, ↓reduceIte]
      have hp := countQueries_approx3FromPairQ_le hn d b (P d) (P b) (polyOracle P)
      omega
  -- 2. Strict positivity of `rMax P 3` (since `P.vertices` is injective and `3 ≤ n`).
  have hrMax_pos : 0 < rMax P 3 := by
    obtain ⟨S, hScard, hSopt⟩ := exists_optimal_subset P (k := 3) hn
    have hmem := minPairDist_mem_pairDists P (by omega : 2 ≤ S.card)
    obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hmem
    obtain ⟨_, _, hne⟩ := Finset.mem_offDiag.mp hp
    have hdpos : 0 < dist (P p.1) (P p.2) :=
      dist_pos.mpr fun heq => hne (hP.injective heq)
    linarith
  -- 3. Approximation ratio & distinctness of returned triple.
  have heval :
      let res := (approx3QueryProg n hn).eval (polyOracle P)
      res.1 ≠ res.2.1 ∧ res.1 ≠ res.2.2 ∧ res.2.1 ≠ res.2.2 ∧
      rMax P 3 / (2 * Real.sqrt 2) ≤ tripleRadius (P res.1) (P res.2.1) (P res.2.2) := by
    dsimp only [approx3QueryProg]
    simp only [Cslib.FreeM.eval_bind, Cslib.FreeM.eval_lift, askVertex, polyOracle]
    set a := (findMaxLinearQ hn (-coordLin 0)).eval (polyOracle P)
    set b := (findMaxLinearQ hn (coordLin 1)).eval (polyOracle P)
    set c := (findMaxLinearQ hn (coordLin 0)).eval (polyOracle P)
    set d := (findMaxLinearQ hn (-coordLin 1)).eval (polyOracle P)
    have ha : ∀ i : Fin n, P a 0 ≤ P i 0 := fun i =>
      neg_le_neg_iff.mp (eval_findMaxLinearQ_max hP (-coordLin 0) i)
    have hb : ∀ i : Fin n, P i 1 ≤ P b 1 := fun i =>
      eval_findMaxLinearQ_max hP (coordLin 1) i
    have hc : ∀ i : Fin n, P i 0 ≤ P c 0 := fun i =>
      eval_findMaxLinearQ_max hP (coordLin 0) i
    have hd : ∀ i : Fin n, P d 1 ≤ P i 1 := fun i =>
      neg_le_neg_iff.mp (eval_findMaxLinearQ_max hP (-coordLin 1) i)
    by_cases haxis : P b 1 - P d 1 ≤ P c 0 - P a 0
    · simp only [haxis, ↓reduceIte]
      have hHW : ∀ i j : Fin n, |P i 1 - P j 1| ≤ P c 0 - P a 0 := fun i j => by
        rw [abs_le]; constructor <;> linarith [hd i, hd j, hb i, hb j]
      exact eval_approx3FromPairQ_spec hP a c hrMax_pos fun he hf =>
        approx3_axis_pair_bound P hn ha hc hHW he hf hrMax_pos
    · simp only [haxis, ↓reduceIte]
      have hWH : ∀ i j : Fin n, |P i 0 - P j 0| ≤ P b 1 - P d 1 := fun i j => by
        rw [abs_le]; constructor <;> linarith [ha i, ha j, hc i, hc j]
      exact eval_approx3FromPairQ_spec hP d b hrMax_pos fun he hf =>
        approx3_yaxis_pair_bound P hn hd hb hWH he hf hrMax_pos
  -- 4. Packing feasibility of `{res.1, res.2.1, res.2.2}` at radius `tripleRadius`.
  obtain ⟨h12, h13, h23, hratio⟩ := heval
  refine ⟨hqueries, h12, h13, h23, ?_, hratio⟩
  set res := (approx3QueryProg n hn).eval (polyOracle P)
  refine ⟨tripleRadius_nonneg _ _ _, fun i hi j hj hne => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact tripleRadius_le_left (P res.1) (P res.2.1) (P res.2.2)
  · exact tripleRadius_le_mid (P res.1) (P res.2.1) (P res.2.2)
  · rw [dist_comm]; exact tripleRadius_le_left (P res.1) (P res.2.1) (P res.2.2)
  · exact absurd rfl hne
  · exact tripleRadius_le_right (P res.1) (P res.2.1) (P res.2.2)
  · rw [dist_comm]; exact tripleRadius_le_mid (P res.1) (P res.2.1) (P res.2.2)
  · rw [dist_comm]; exact tripleRadius_le_right (P res.1) (P res.2.1) (P res.2.2)
  · exact absurd rfl hne

end Papers.arxiv_2205_02021
