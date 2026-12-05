module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Acharya, David M. Mount, "Optimally
   Tracking Labels on an Evolving Tree", arXiv:2203.16264, https://arxiv.org/abs/2203.16264.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith

/-!
# Problem Formulation for Tracking Labels on an Evolving Tree

This module formalizes Section 2 (`sec:formulation`) of Aditya Acharya and David M. Mount,
*Optimally Tracking Labels on an Evolving Tree* (`arXiv:2203.16264`).

## Main definitions

* `overallDist`: sum of tree distances `∑ l, T.dist (M_T l) (M_H l)` between true and
  hypothesized labelings.
* `swapSym2` and `swapLabels`: swapping the labels of the two endpoints of an edge in `T`.
* `treeOracle`: directional tree oracle `O(l, u)` returning `none` if `M_T l = u`, or `some v`
  for the unique neighbor `v` of `u` on the shortest path to `M_T l`.
* `ClassCAlgorithm`: class `C` of oracle-guided tracking algorithms moving at most one label
  by at most one edge per step.
* `evolverSteps`, `AdversarialEvolver`, `ExecState`, and `runExec`: discrete-time execution
  with speedup factor `c > 0`.

## Main results

* Metric properties and quadratic upper bound `overallDist_le_card_mul_pred`.
* Path-reversal witness `overallDist_pathGraph_rev` achieving `n ^ 2 / 2`.
* Single-step sensitivity bounds `overallDist_swapLabels_le_add_two` and
  `overallDist_algStep_le_add_one`.
* Interval sensitivity bound `overallDist_runExec_sub_le`.
-/

public section

namespace Papers.arxiv_2203_16264

open SimpleGraph

section Distance

variable {V L : Type*} [Fintype L]

/-- Overall distance `D(T, H) = ∑ l, d_T(M_T(l), M_H(l))` between two labelings on a graph `T`. -/
noncomputable def overallDist (T : SimpleGraph V) (M_T M_H : L → V) : ℕ :=
  ∑ l : L, T.dist (M_T l) (M_H l)

/-- Explicit sum characterization of `overallDist`. -/
theorem overallDist_eq_sum (T : SimpleGraph V) (M_T M_H : L → V) :
    overallDist T M_T M_H = ∑ l : L, T.dist (M_T l) (M_H l) := by rfl

/-- Distance from a labeling to itself is zero. -/
@[simp]
theorem overallDist_self (T : SimpleGraph V) (M : L → V) :
    overallDist T M M = 0 := by
  simp [overallDist]

/-- Overall distance is symmetric. -/
theorem overallDist_comm (T : SimpleGraph V) (M₁ M₂ : L → V) :
    overallDist T M₁ M₂ = overallDist T M₂ M₁ := by
  simp only [overallDist, SimpleGraph.dist_comm]

/-- On a connected graph, overall distance vanishes iff the two labelings are equal. -/
theorem overallDist_eq_zero_iff {T : SimpleGraph V} (hconn : T.Connected) {M₁ M₂ : L → V} :
    overallDist T M₁ M₂ = 0 ↔ M₁ = M₂ := by
  simp only [overallDist, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies,
    hconn.dist_eq_zero_iff, funext_iff]

/-- Overall distance satisfies the triangle inequality on a connected graph. -/
theorem overallDist_triangle {T : SimpleGraph V} (hconn : T.Connected) (M₁ M₂ M₃ : L → V) :
    overallDist T M₁ M₃ ≤ overallDist T M₁ M₂ + overallDist T M₂ M₃ := by
  simpa only [overallDist, Finset.sum_add_distrib] using
    Finset.sum_le_sum fun l _ ↦ hconn.dist_triangle (u := M₁ l) (v := M₂ l) (w := M₃ l)

/-- On a finite connected graph, any simple path has length at most `|V| - 1`, hence every pairwise
distance is at most `|V| - 1`. -/
theorem dist_le_card_pred [Fintype V] {T : SimpleGraph V} (hconn : T.Connected) (u v : V) :
    T.dist u v ≤ Fintype.card V - 1 := by
  classical
  obtain ⟨p, hp, hlen⟩ := hconn.exists_path_of_dist u v
  have hcard : p.support.length ≤ Fintype.card V := by
    have hnd := hp.support_nodup
    simpa [List.toFinset_card_of_nodup hnd] using
      Finset.card_le_univ p.support.toFinset
  have hsup : p.support.length = p.length + 1 := Walk.length_support p
  omega

/-- Overall distance is bounded above by `|L| * (|V| - 1)`. -/
theorem overallDist_le_card_mul_pred [Fintype V] {T : SimpleGraph V} (hconn : T.Connected)
    (M_T M_H : L → V) :
    overallDist T M_T M_H ≤ Fintype.card L * (Fintype.card V - 1) := by
  calc
    overallDist T M_T M_H ≤ ∑ _ : L, (Fintype.card V - 1) :=
      Finset.sum_le_sum fun l _ ↦ dist_le_card_pred hconn (M_T l) (M_H l)
    _ = Fintype.card L * (Fintype.card V - 1) := by simp

/-- When `M_T : L ≃ V` is bijective, overall distance is at most `|V| * (|V| - 1) ≤ |V| ^ 2`. -/
theorem overallDist_le_sq [Fintype V] {T : SimpleGraph V} (hconn : T.Connected)
    (M_T : L ≃ V) (M_H : L → V) :
    overallDist T M_T M_H ≤ Fintype.card V ^ 2 := by
  have hcard : Fintype.card L = Fintype.card V := Fintype.card_congr M_T
  calc
    overallDist T M_T M_H ≤ Fintype.card L * (Fintype.card V - 1) :=
      overallDist_le_card_mul_pred hconn M_T M_H
    _ = Fintype.card V * (Fintype.card V - 1) := by rw [hcard]
    _ ≤ Fintype.card V * Fintype.card V := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = Fintype.card V ^ 2 := by rw [sq]

/-- The number of displaced labels is at most the overall distance. -/
theorem card_displaced_le_overallDist [DecidableEq V] {T : SimpleGraph V} (hconn : T.Connected)
    (M_T M_H : L → V) :
    (Finset.univ.filter fun l : L ↦ M_T l ≠ M_H l).card ≤ overallDist T M_T M_H := by
  calc
    (Finset.univ.filter fun l : L ↦ M_T l ≠ M_H l).card
        = ∑ _ ∈ Finset.univ.filter (fun l : L ↦ M_T l ≠ M_H l), 1 := by simp
    _ ≤ ∑ l ∈ Finset.univ.filter (fun l : L ↦ M_T l ≠ M_H l), T.dist (M_T l) (M_H l) := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        have hne : M_T l ≠ M_H l := (Finset.mem_filter.mp hl).2
        exact hconn.pos_dist_of_ne hne
    _ ≤ overallDist T M_T M_H :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- Moving a single label `l` to an adjacent (or identical) vertex changes `overallDist` by at
most `1`. -/
theorem overallDist_update_adj_le [DecidableEq L] {T : SimpleGraph V} (hconn : T.Connected)
    (M_T M_H : L → V) (l : L) {v : V} (hv : v = M_H l ∨ T.Adj (M_H l) v) :
    overallDist T M_T (Function.update M_H l v) ≤ overallDist T M_T M_H + 1 ∧
      overallDist T M_T M_H ≤ overallDist T M_T (Function.update M_H l v) + 1 := by
  have hstep : T.dist (M_T l) v ≤ T.dist (M_T l) (M_H l) + 1 ∧
      T.dist (M_T l) (M_H l) ≤ T.dist (M_T l) v + 1 := by
    rcases hv with rfl | hadj
    · omega
    · have h1 := hconn.dist_triangle (u := M_T l) (v := M_H l) (w := v)
      have h2 := hconn.dist_triangle (u := M_T l) (v := v) (w := M_H l)
      have hd : T.dist (M_H l) v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      have hd' : T.dist v (M_H l) = 1 := by rw [SimpleGraph.dist_comm, hd]
      omega
  have hdecomp (M : L → V) :
      overallDist T M_T M =
        T.dist (M_T l) (M l) + ∑ x ∈ Finset.univ.erase l, T.dist (M_T x) (M x) := by
    rw [overallDist, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
  have hrest :
      ∑ x ∈ Finset.univ.erase l, T.dist (M_T x) (Function.update M_H l v x) =
        ∑ x ∈ Finset.univ.erase l, T.dist (M_T x) (M_H x) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [hdecomp (Function.update M_H l v), hdecomp M_H, hrest, Function.update_self]
  omega

/-- Updating a single label `l` to a vertex strictly one step closer to `M_T l` reduces
`overallDist` by exactly `1`. -/
theorem overallDist_update_closer [DecidableEq L] (T : SimpleGraph V)
    (M_T M_H : L → V) (l : L) {v : V} (hv : T.dist (M_T l) v + 1 = T.dist (M_T l) (M_H l)) :
    overallDist T M_T (Function.update M_H l v) + 1 = overallDist T M_T M_H := by
  have hdecomp (M : L → V) :
      overallDist T M_T M =
        T.dist (M_T l) (M l) + ∑ x ∈ Finset.univ.erase l, T.dist (M_T x) (M x) := by
    rw [overallDist, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
  have hrest :
      ∑ x ∈ Finset.univ.erase l, T.dist (M_T x) (Function.update M_H l v x) =
        ∑ x ∈ Finset.univ.erase l, T.dist (M_T x) (M_H x) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [hdecomp (Function.update M_H l v), hdecomp M_H, hrest, Function.update_self]
  omega

/-- Exact tree distance on `pathGraph n`. -/
theorem dist_pathGraph (n : ℕ) (u v : Fin n) :
    (pathGraph n).dist u v = ((u : ℤ) - (v : ℤ)).natAbs := by
  classical
  have hle : ∀ a b : Fin n, (pathGraph n).dist a b ≤ ((a : ℤ) - (b : ℤ)).natAbs := by
    intro a b
    suffices ∀ d : ℕ, ∀ x y : Fin n, y.val = x.val + d → (pathGraph n).dist x y ≤ d by
      by_cases hab : a.val ≤ b.val
      · have hd := this (b.val - a.val) a b (by omega)
        have hnat : ((a : ℤ) - (b : ℤ)).natAbs = b.val - a.val := by omega
        omega
      · have hd := this (a.val - b.val) b a (by omega)
        rw [SimpleGraph.dist_comm] at hd
        have hnat : ((a : ℤ) - (b : ℤ)).natAbs = a.val - b.val := by omega
        omega
    intro d
    induction d with
    | zero =>
      intro x y hxy
      have : x = y := Fin.ext (by omega)
      subst this
      simp
    | succ d ih =>
      intro x y hxy
      let z : Fin n := ⟨x.val + d, by omega⟩
      have hxz : (pathGraph n).dist x z ≤ d := ih x z rfl
      have hzy : (pathGraph n).Adj z y := by
        rw [pathGraph_adj]
        left
        dsimp [z]
        omega
      have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
      have htri := hconn.dist_triangle (u := x) (v := z) (w := y)
      have h1 : (pathGraph n).dist z y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hzy
      omega
  have hge : ∀ (x y : Fin n) (p : (pathGraph n).Walk x y),
      ((x : ℤ) - (y : ℤ)).natAbs ≤ p.length := by
    intro x y p
    induction p with
    | nil => simp
    | @cons a b c hab q ih =>
      rw [pathGraph_adj] at hab
      simp only [Walk.length_cons]
      omega
  refine le_antisymm (hle u v) ?_
  have hn : n ≠ 0 := by have := u.isLt; omega
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr hn
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  rw [← hp]
  exact hge u v p

/-- Reversing the labeling on `pathGraph n` yields overall distance `n ^ 2 / 2` (`Ω(n^2)`),
formalizing the quadratic lower-bound example in Section 2 (`main.tex:135`). -/
theorem overallDist_pathGraph_rev (n : ℕ) :
    overallDist (pathGraph n) id Fin.rev = n ^ 2 / 2 := by
  simp only [overallDist, id_eq, dist_pathGraph]
  have hsum : ∀ m : ℕ, ∑ i ∈ Finset.range m, ((i : ℤ) - (m - 1 - i : ℤ)).natAbs = m ^ 2 / 2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      match m with
      | 0 => simp
      | 1 => simp
      | m + 2 =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        have hshift :
            ∑ k ∈ Finset.range m,
              (((k + 1 : ℕ) : ℤ) - ((m + 2 : ℕ) - 1 - ((k + 1 : ℕ) : ℤ))).natAbs =
              ∑ k ∈ Finset.range m, ((k : ℤ) - ((m : ℕ) - 1 - (k : ℤ))).natAbs := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1
          omega
        rw [hshift, ih m (by omega)]
        have h0 : ((0 : ℕ) - ((m + 2 : ℕ) - 1 - (0 : ℕ)) : ℤ).natAbs = m + 1 := by omega
        have h1 : (((m + 1 : ℕ) : ℤ) - ((m + 2 : ℕ) - 1 - ((m + 1 : ℕ) : ℤ))).natAbs = m + 1 := by
          omega
        rw [h0, h1]
        have hsq : (m + 2) ^ 2 = m ^ 2 + 4 * m + 4 := by ring
        omega
  rw [← hsum n]
  have hfun :
      (∑ x : Fin n, ((x.val : ℤ) - (x.rev.val : ℤ)).natAbs) =
        ∑ x : Fin n, ((x.val : ℤ) - ((n : ℤ) - 1 - (x.val : ℤ))).natAbs := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Fin.val_rev]
    congr 1
    omega
  rw [hfun]
  exact Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ((i : ℤ) - ((n : ℤ) - 1 - (i : ℤ))).natAbs) n

end Distance

section EdgeSwap

variable {V L : Type*} [DecidableEq V]

/-- The transposition permutation on `V` associated to an unordered pair `e : Sym2 V`. -/
def swapSym2 : Sym2 V → Equiv.Perm V :=
  Sym2.lift ⟨Equiv.swap, fun _ _ ↦ Equiv.swap_comm _ _⟩

/-- Evaluating `swapSym2` on an explicit unordered pair `s(u, v)`. -/
@[simp]
theorem swapSym2_mk (u v : V) : swapSym2 s(u, v) = Equiv.swap u v := by rfl

/-- `swapSym2 e` is an involution. -/
@[simp]
theorem swapSym2_involutive (e : Sym2 V) (x : V) : swapSym2 e (swapSym2 e x) = x := by
  induction e using Sym2.ind with
  | _ u v => simp

/-- `swapSym2 e` fixes every vertex not incident to `e`. -/
theorem swapSym2_apply_of_not_mem {e : Sym2 V} {x : V} (hx : x ∉ e) :
    swapSym2 e x = x := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Sym2.mem_iff, not_or] at hx
    exact Equiv.swap_apply_of_ne_of_ne hx.1 hx.2

/-- If `e ∈ T.edgeSet` and `x ∈ e`, then `swapSym2 e x` is adjacent to `x` in `T`. -/
theorem swapSym2_adj {T : SimpleGraph V} {e : Sym2 V} (he : e ∈ T.edgeSet) {x : V} (hx : x ∈ e) :
    T.Adj x (swapSym2 e x) := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeSet] at he
    rw [Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · simpa using he
    · simpa using he.symm

/-- Applying an evolver swap across edge `e` to a bijective true labeling `M_T : L ≃ V`. -/
def swapLabels (e : Sym2 V) (M_T : L ≃ V) : L ≃ V :=
  M_T.trans (swapSym2 e)

/-- Evaluating `swapLabels`. -/
@[simp]
theorem swapLabels_apply (e : Sym2 V) (M_T : L ≃ V) (l : L) :
    swapLabels e M_T l = swapSym2 e (M_T l) := by rfl

/-- Applying the same edge swap twice restores `M_T`. -/
@[simp]
theorem swapLabels_swapLabels (e : Sym2 V) (M_T : L ≃ V) :
    swapLabels e (swapLabels e M_T) = M_T := by
  ext l
  simp

/-- Each label's distance changes by at most `1` under an edge swap, and by `0` if its true
vertex is not an endpoint of `e`. -/
theorem dist_swapLabels_of_not_mem {T : SimpleGraph V} {e : Sym2 V} (M_T : L ≃ V) (M_H : L → V)
    {l : L} (hl : M_T l ∉ e) :
    T.dist (swapLabels e M_T l) (M_H l) = T.dist (M_T l) (M_H l) := by
  rw [swapLabels_apply, swapSym2_apply_of_not_mem hl]

/-- For a label at an endpoint of `e ∈ T.edgeSet`, its distance changes by at most `1`. -/
theorem dist_swapLabels_sub_le {T : SimpleGraph V} (hconn : T.Connected) {e : Sym2 V}
    (he : e ∈ T.edgeSet) (M_T : L ≃ V) (M_H : L → V) (l : L) :
    T.dist (swapLabels e M_T l) (M_H l) ≤ T.dist (M_T l) (M_H l) + 1 ∧
      T.dist (M_T l) (M_H l) ≤ T.dist (swapLabels e M_T l) (M_H l) + 1 := by
  by_cases hl : M_T l ∈ e
  · have hadj : T.Adj (M_T l) (swapSym2 e (M_T l)) := swapSym2_adj he hl
    have hd : T.dist (M_T l) (swapSym2 e (M_T l)) = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    have hd' : T.dist (swapSym2 e (M_T l)) (M_T l) = 1 := by
      rw [SimpleGraph.dist_comm, hd]
    have h1 := hconn.dist_triangle (u := swapSym2 e (M_T l)) (v := M_T l) (w := M_H l)
    have h2 := hconn.dist_triangle (u := M_T l) (v := swapSym2 e (M_T l)) (w := M_H l)
    rw [hd'] at h1
    rw [hd] at h2
    simp only [swapLabels_apply]
    omega
  · rw [dist_swapLabels_of_not_mem M_T M_H hl]
    omega

/-- An evolver swap across `e ∈ T.edgeSet` changes `overallDist` by at most `2`. -/
theorem overallDist_swapLabels_le_add_two [Fintype L] {T : SimpleGraph V} (hconn : T.Connected)
    {e : Sym2 V} (he : e ∈ T.edgeSet) (M_T : L ≃ V) (M_H : L → V) :
    overallDist T (swapLabels e M_T) M_H ≤ overallDist T M_T M_H + 2 ∧
      overallDist T M_T M_H ≤ overallDist T (swapLabels e M_T) M_H + 2 := by
  classical
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : T.Adj u v := (mem_edgeSet (G := T)).mp he
    have huv : u ≠ v := hadj.ne
    let lu : L := M_T.symm u
    let lv : L := M_T.symm v
    have hlu_ne : lu ≠ lv := fun h ↦ huv (by simpa [lu, lv] using congrArg M_T h)
    have hpair : ∀ l : L, l ≠ lu → l ≠ lv → M_T l ∉ s(u, v) := by
      intro l h1 h2 hmem
      rw [Sym2.mem_iff] at hmem
      rcases hmem with hu | hv
      · exact h1 (M_T.injective (by simpa [lu] using hu))
      · exact h2 (M_T.injective (by simpa [lv] using hv))
    have hsplit (M : L → V) :
        overallDist T M M_H =
          T.dist (M lu) (M_H lu) + T.dist (M lv) (M_H lv) +
            ∑ l ∈ (Finset.univ.erase lu).erase lv, T.dist (M l) (M_H l) := by
      rw [overallDist, ← Finset.add_sum_erase _ _ (Finset.mem_univ lu)]
      have hlv_mem : lv ∈ Finset.univ.erase lu :=
        Finset.mem_erase.mpr ⟨hlu_ne.symm, Finset.mem_univ lv⟩
      rw [← Finset.add_sum_erase _ _ hlv_mem, add_assoc]
    have hrest :
        ∑ l ∈ (Finset.univ.erase lu).erase lv, T.dist (swapLabels s(u, v) M_T l) (M_H l) =
          ∑ l ∈ (Finset.univ.erase lu).erase lv, T.dist (M_T l) (M_H l) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlv' : l ≠ lv := (Finset.mem_erase.mp hl).1
      have hlu' : l ≠ lu := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      exact dist_swapLabels_of_not_mem M_T M_H (hpair l hlu' hlv')
    have hu_b := dist_swapLabels_sub_le hconn he M_T M_H lu
    have hv_b := dist_swapLabels_sub_le hconn he M_T M_H lv
    rw [hsplit (swapLabels s(u, v) M_T), hsplit M_T, hrest]
    omega

end EdgeSwap

section Oracle

variable {V L : Type*}

/-- In a tree `T`, for distinct vertices `u ≠ w`, there is a unique neighbor `v` of `u` that
lies one step closer to `w`. -/
theorem existsUnique_step_toward {T : SimpleGraph V} (hT : T.IsTree) {u w : V} (hne : u ≠ w) :
    ∃! v : V, T.Adj u v ∧ T.dist v w + 1 = T.dist u w := by
  obtain ⟨p, hp_path, hp_len⟩ := hT.connected.exists_path_of_dist u w
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ v _ hadj q =>
    have hq_dist : T.dist v w + 1 = T.dist u w := by
      have hle : T.dist v w ≤ q.length := SimpleGraph.dist_le q
      have htri := hT.connected.dist_triangle (u := u) (v := v) (w := w)
      have h1 : T.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      simp only [Walk.length_cons] at hp_len
      omega
    refine ⟨v, ⟨hadj, hq_dist⟩, ?_⟩
    intro v' ⟨hadj', hdist'⟩
    obtain ⟨q', _, hq'_len⟩ := hT.connected.exists_path_of_dist v' w
    have hp'_len : (Walk.cons hadj' q').length = T.dist u w := by
      simp only [Walk.length_cons, hq'_len, hdist']
    have hp'_path : (Walk.cons hadj' q').IsPath :=
      Walk.isPath_of_length_eq_dist (Walk.cons hadj' q') hp'_len
    have heq : (⟨Walk.cons hadj' q', hp'_path⟩ : T.Path u w) =
        ⟨Walk.cons hadj q, hp_path⟩ :=
      (hT.isAcyclic.subsingleton_path u w).elim _ _
    have hwalk : Walk.cons hadj' q' = Walk.cons hadj q := congrArg Subtype.val heq
    have hsnd := congrArg Walk.snd hwalk
    simpa using hsnd

/-- Directional tree oracle `O(l, u)` from Section 2 (`main.tex:129`): returns `none` if
`M_T l = u`, and otherwise returns `some v` for the unique neighbor `v` of `u` along the
shortest path in `T` from `u` to `M_T l`. -/
noncomputable def treeOracle (T : SimpleGraph V) (hT : T.IsTree) (M_T : L ≃ V)
    (l : L) (u : V) : Option V := by
  classical
  exact if h : u = M_T l then none else some (existsUnique_step_toward hT h).choose

/-- The oracle returns `none` iff the label truly resides at the queried vertex. -/
theorem treeOracle_eq_none_iff {T : SimpleGraph V} (hT : T.IsTree) (M_T : L ≃ V)
    (l : L) (u : V) :
    treeOracle T hT M_T l u = none ↔ u = M_T l := by
  classical
  simp [treeOracle]

/-- The oracle returns `some v` iff `v` is adjacent to `u` and one step closer to `M_T l`. -/
theorem treeOracle_eq_some_iff {T : SimpleGraph V} (hT : T.IsTree) (M_T : L ≃ V)
    (l : L) (u v : V) :
    treeOracle T hT M_T l u = some v ↔
      T.Adj u v ∧ T.dist v (M_T l) + 1 = T.dist u (M_T l) := by
  classical
  unfold treeOracle
  split_ifs with h
  · constructor
    · intro hcontr
      cases hcontr
    · rintro ⟨_, hdist⟩
      subst h
      simp at hdist
  · constructor
    · intro heq
      have hv : (existsUnique_step_toward hT h).choose = v := Option.some.inj heq
      rw [← hv]
      exact (existsUnique_step_toward hT h).choose_spec.1
    · intro hspec
      congr 1
      exact ((existsUnique_step_toward hT h).choose_spec.2 v hspec).symm

/-- If the oracle returns `some v`, then `v` is adjacent to `u`. -/
theorem treeOracle_eq_some_adj {T : SimpleGraph V} {hT : T.IsTree} {M_T : L ≃ V}
    {l : L} {u v : V} (h : treeOracle T hT M_T l u = some v) :
    T.Adj u v :=
  ((treeOracle_eq_some_iff hT M_T l u v).mp h).1

/-- If the oracle returns `some v`, then moving `u` to `v` reduces the distance to `M_T l` by
exactly `1`. -/
theorem treeOracle_eq_some_dist {T : SimpleGraph V} {hT : T.IsTree} {M_T : L ≃ V}
    {l : L} {u v : V} (h : treeOracle T hT M_T l u = some v) :
    T.dist v (M_T l) + 1 = T.dist u (M_T l) :=
  ((treeOracle_eq_some_iff hT M_T l u v).mp h).2

end Oracle

section Execution

/-- Class `C` of oracle-guided tracking algorithms (Section 2, `main.tex:131`). Each step selects
a label-vertex pair `(l, u)`, queries `O(l, u)`, updates its internal state, and moves `l` in
`M_H` either to itself or to an adjacent vertex in `T`. -/
structure ClassCAlgorithm {V L : Type*} (T : SimpleGraph V) where
  /-- Internal algorithm state type. -/
  State : Type*
  /-- Initial internal state. -/
  init : State
  /-- Chooses `(l, u)` to query at the current step. -/
  query : State → (L → V) → L × V
  /-- Chooses the updated vertex for the queried label given the oracle answer. -/
  move : State → (L → V) → Option V → V
  /-- Updates internal state given the oracle answer. -/
  nextState : State → (L → V) → Option V → State
  /-- The queried label either stays at `M_H l` or moves to an adjacent vertex in `T`. -/
  move_valid : ∀ s M_H ans,
    let l := (query s M_H).1
    move s M_H ans = M_H l ∨ T.Adj (M_H l) (move s M_H ans)

/-- Joint configuration of true labeling, hypothesized labeling, and algorithm state. -/
@[ext]
structure ExecState {V L : Type*} (T : SimpleGraph V) (A : ClassCAlgorithm (L := L) T) where
  /-- True bijective labeling `M_T : L ≃ V`. -/
  trueLabeling : L ≃ V
  /-- Hypothesized labeling `M_H : L → V`. -/
  hypLabeling : L → V
  /-- Internal state of the algorithm `A`. -/
  algState : A.State

/-- Cumulative number of evolver swaps performed up to integer time `t` under speedup factor `c`. -/
noncomputable def evolverSteps (c : ℝ) (t : ℕ) : ℕ :=
  ⌊(t : ℝ) / c⌋₊

/-- Zero evolver steps have occurred at time `0`. -/
@[simp]
theorem evolverSteps_zero (c : ℝ) : evolverSteps c 0 = 0 := by
  simp [evolverSteps]

/-- `evolverSteps c` is monotone in time for `c ≥ 0`. -/
theorem evolverSteps_mono {c : ℝ} (hc : 0 ≤ c) : Monotone (evolverSteps c) := by
  intro a b hab
  unfold evolverSteps
  exact Nat.floor_mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) hc)

/-- For speedup `c ≥ 1`, at most one evolver swap occurs in any unit time tick. -/
theorem evolverSteps_sub_le_one {c : ℝ} (hc : 1 ≤ c) (t : ℕ) :
    evolverSteps c (t + 1) - evolverSteps c t ≤ 1 := by
  unfold evolverSteps
  have hcpos : (0 : ℝ) < c := by linarith
  have h1 : ((t + 1 : ℕ) : ℝ) / c ≤ (t : ℝ) / c + 1 := by
    rw [Nat.cast_add, Nat.cast_one, add_div]
    have : 1 / c ≤ 1 := (div_le_one hcpos).mpr hc
    linarith
  have h2 : ⌊((t + 1 : ℕ) : ℝ) / c⌋₊ ≤ ⌊(t : ℝ) / c + 1⌋₊ := Nat.floor_mono h1
  have h3 : ⌊(t : ℝ) / c + 1⌋₊ = ⌊(t : ℝ) / c⌋₊ + 1 :=
    Nat.floor_add_one (div_nonneg (Nat.cast_nonneg t) hcpos.le)
  omega

/-- Strict upper bound on the number of evolver swaps in `[t₁, t₂)`: `< (t₂ - t₁) / c + 1`. -/
theorem evolverSteps_sub_lt_div_add_one {c : ℝ} (hc : 0 < c) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    ((evolverSteps c t₂ - evolverSteps c t₁ : ℕ) : ℝ) < ((t₂ - t₁ : ℕ) : ℝ) / c + 1 := by
  have hmono : evolverSteps c t₁ ≤ evolverSteps c t₂ := evolverSteps_mono hc.le h
  rw [Nat.cast_sub hmono, Nat.cast_sub h]
  have h2 : (evolverSteps c t₂ : ℝ) ≤ (t₂ : ℝ) / c :=
    Nat.floor_le (div_nonneg (Nat.cast_nonneg t₂) hc.le)
  have h1 : (t₁ : ℝ) / c - 1 < (evolverSteps c t₁ : ℝ) := by
    have := Nat.lt_floor_add_one ((t₁ : ℝ) / c)
    unfold evolverSteps
    linarith
  rw [sub_div]
  linarith

/-- Strict lower bound on the number of evolver swaps in `[t₁, t₂)`: `> (t₂ - t₁) / c - 1`. -/
theorem div_sub_one_lt_evolverSteps_sub {c : ℝ} (hc : 0 < c) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    ((t₂ - t₁ : ℕ) : ℝ) / c - 1 < ((evolverSteps c t₂ - evolverSteps c t₁ : ℕ) : ℝ) := by
  have hmono : evolverSteps c t₁ ≤ evolverSteps c t₂ := evolverSteps_mono hc.le h
  rw [Nat.cast_sub hmono, Nat.cast_sub h]
  have h1 : (evolverSteps c t₁ : ℝ) ≤ (t₁ : ℝ) / c :=
    Nat.floor_le (div_nonneg (Nat.cast_nonneg t₁) hc.le)
  have h2 : (t₂ : ℝ) / c - 1 < (evolverSteps c t₂ : ℝ) := by
    have := Nat.lt_floor_add_one ((t₂ : ℝ) / c)
    unfold evolverSteps
    linarith
  rw [sub_div]
  linarith

/-- For any positive natural speedup `k`, `evolverSteps k t = t / k`. -/
theorem evolverSteps_nat {k : ℕ} (hk : 0 < k) (t : ℕ) :
    evolverSteps (k : ℝ) t = t / k := by
  unfold evolverSteps
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1 : (t / k : ℕ) ≤ ⌊(t : ℝ) / k⌋₊ := Nat.le_floor (by
    rw [le_div_iff₀ hkR]
    have hq : t / k * k ≤ t := Nat.div_mul_le_self t k
    exact_mod_cast hq)
  have h2 : ⌊(t : ℝ) / k⌋₊ < t / k + 1 := by
    rw [Nat.floor_lt (by positivity), div_lt_iff₀ hkR]
    have hq : t < (t / k + 1) * k := by
      have := Nat.lt_div_mul_add hk (a := t)
      rw [Nat.add_mul, one_mul]
      omega
    exact_mod_cast hq
  omega

/-- At speedup `c = 2`, `evolverSteps 2 t = t / 2`. -/
theorem evolverSteps_two (t : ℕ) : evolverSteps 2 t = t / 2 := by
  simpa using evolverSteps_nat (k := 2) (by decide) t

/-- An (arbitrarily adaptive) adversarial evolver chooses an edge of `T` to swap given the current
joint state and the swap index. -/
structure AdversarialEvolver {V L : Type*} (T : SimpleGraph V) (A : ClassCAlgorithm (L := L) T)
    where
  /-- Edge selected at swap index `r` from the current execution state. -/
  chooseEdge : ExecState T A → ℕ → T.edgeSet

/-- View an oblivious sequence of edges `swaps : ℕ → T.edgeSet` (such as a sample path of the
uniform random evolver or a fixed adversarial schedule) as an `AdversarialEvolver`. -/
def AdversarialEvolver.ofSeq {V L : Type*} {T : SimpleGraph V} {A : ClassCAlgorithm (L := L) T}
    (swaps : ℕ → T.edgeSet) : AdversarialEvolver T A where
  chooseEdge _ r := swaps r

/-- `AdversarialEvolver.ofSeq` always selects `swaps r` regardless of state. -/
@[simp]
theorem AdversarialEvolver.ofSeq_chooseEdge {V L : Type*} {T : SimpleGraph V}
    {A : ClassCAlgorithm (L := L) T} (swaps : ℕ → T.edgeSet) (st : ExecState T A) (r : ℕ) :
    (AdversarialEvolver.ofSeq swaps).chooseEdge st r = swaps r := by rfl

/-- Single step of a class-`C` algorithm `A` on an execution state. -/
noncomputable def algStep {V L : Type*} [DecidableEq L] {T : SimpleGraph V} (hT : T.IsTree)
    (A : ClassCAlgorithm (L := L) T) (st : ExecState T A) : ExecState T A :=
  let q := A.query st.algState st.hypLabeling
  let ans := treeOracle T hT st.trueLabeling q.1 q.2
  { trueLabeling := st.trueLabeling
    hypLabeling := Function.update st.hypLabeling q.1 (A.move st.algState st.hypLabeling ans)
    algState := A.nextState st.algState st.hypLabeling ans }

/-- Single evolver swap step at swap index `r`. -/
def evolverStep {V L : Type*} [DecidableEq V] {T : SimpleGraph V} {A : ClassCAlgorithm (L := L) T}
    (E : AdversarialEvolver T A) (r : ℕ) (st : ExecState T A) : ExecState T A :=
  let e := E.chooseEdge st r
  { trueLabeling := swapLabels e.1 st.trueLabeling
    hypLabeling := st.hypLabeling
    algState := st.algState }

/-- Apply `m` consecutive evolver swaps starting from swap index `r₀`. -/
def applyEvolverSwaps {V L : Type*} [DecidableEq V] {T : SimpleGraph V}
    {A : ClassCAlgorithm (L := L) T} (E : AdversarialEvolver T A) :
    ℕ → ℕ → ExecState T A → ExecState T A
  | _, 0, st => st
  | r₀, m + 1, st => applyEvolverSwaps E (r₀ + 1) m (evolverStep E r₀ st)

/-- One discrete time tick from `t` to `t + 1` under speedup `c`: one algorithm step followed by
all evolver swaps whose indices fall in `[evolverSteps c t, evolverSteps c (t + 1))`. -/
noncomputable def tickStep {V L : Type*} [DecidableEq V] [DecidableEq L] {T : SimpleGraph V}
    (hT : T.IsTree) (A : ClassCAlgorithm (L := L) T) (E : AdversarialEvolver T A) (c : ℝ)
    (t : ℕ) (st : ExecState T A) : ExecState T A :=
  let st₁ := algStep hT A st
  let r₀ := evolverSteps c t
  let m := evolverSteps c (t + 1) - r₀
  applyEvolverSwaps E r₀ m st₁

/-- Full execution trajectory `t ↦ ExecState` starting from initial state `st₀`. -/
noncomputable def runExec {V L : Type*} [DecidableEq V] [DecidableEq L] {T : SimpleGraph V}
    (hT : T.IsTree) (A : ClassCAlgorithm (L := L) T) (E : AdversarialEvolver T A) (c : ℝ)
    (st₀ : ExecState T A) : ℕ → ExecState T A
  | 0 => st₀
  | t + 1 => tickStep hT A E c t (runExec hT A E c st₀ t)

/-- Execution state at time `0` is `st₀`. -/
@[simp]
theorem runExec_zero {V L : Type*} [DecidableEq V] [DecidableEq L] {T : SimpleGraph V}
    (hT : T.IsTree) (A : ClassCAlgorithm (L := L) T) (E : AdversarialEvolver T A) (c : ℝ)
    (st₀ : ExecState T A) :
    runExec hT A E c st₀ 0 = st₀ := by rfl

/-- Step recurrence for `runExec`. -/
theorem runExec_succ {V L : Type*} [DecidableEq V] [DecidableEq L] {T : SimpleGraph V}
    (hT : T.IsTree) (A : ClassCAlgorithm (L := L) T) (E : AdversarialEvolver T A) (c : ℝ)
    (st₀ : ExecState T A) (t : ℕ) :
    runExec hT A E c st₀ (t + 1) = tickStep hT A E c t (runExec hT A E c st₀ t) := by rfl

/-- `algStep` preserves `trueLabeling`. -/
@[simp]
theorem algStep_trueLabeling {V L : Type*} [DecidableEq L] {T : SimpleGraph V} (hT : T.IsTree)
    (A : ClassCAlgorithm (L := L) T) (st : ExecState T A) :
    (algStep hT A st).trueLabeling = st.trueLabeling := by rfl

/-- `algStep` updates `hypLabeling` at the queried label. -/
theorem algStep_hypLabeling {V L : Type*} [DecidableEq L] {T : SimpleGraph V} (hT : T.IsTree)
    (A : ClassCAlgorithm (L := L) T) (st : ExecState T A) :
    (algStep hT A st).hypLabeling =
      Function.update st.hypLabeling (A.query st.algState st.hypLabeling).1
        (A.move st.algState st.hypLabeling
          (treeOracle T hT st.trueLabeling
            (A.query st.algState st.hypLabeling).1
            (A.query st.algState st.hypLabeling).2)) := by rfl

/-- `algStep` updates `algState`. -/
theorem algStep_algState {V L : Type*} [DecidableEq L] {T : SimpleGraph V} (hT : T.IsTree)
    (A : ClassCAlgorithm (L := L) T) (st : ExecState T A) :
    (algStep hT A st).algState =
      A.nextState st.algState st.hypLabeling
        (treeOracle T hT st.trueLabeling
          (A.query st.algState st.hypLabeling).1
          (A.query st.algState st.hypLabeling).2) := by rfl

/-- `evolverStep` updates `trueLabeling` via `swapLabels`. -/
theorem evolverStep_trueLabeling {V L : Type*} [DecidableEq V] {T : SimpleGraph V}
    {A : ClassCAlgorithm (L := L) T} (E : AdversarialEvolver T A) (r : ℕ)
    (st : ExecState T A) :
    (evolverStep E r st).trueLabeling = swapLabels (E.chooseEdge st r).1 st.trueLabeling := by
  rfl

/-- `evolverStep` preserves `hypLabeling`. -/
@[simp]
theorem evolverStep_hypLabeling {V L : Type*} [DecidableEq V] {T : SimpleGraph V}
    {A : ClassCAlgorithm (L := L) T} (E : AdversarialEvolver T A) (r : ℕ)
    (st : ExecState T A) :
    (evolverStep E r st).hypLabeling = st.hypLabeling := by rfl

/-- `evolverStep` preserves `algState`. -/
@[simp]
theorem evolverStep_algState {V L : Type*} [DecidableEq V] {T : SimpleGraph V}
    {A : ClassCAlgorithm (L := L) T} (E : AdversarialEvolver T A) (r : ℕ)
    (st : ExecState T A) :
    (evolverStep E r st).algState = st.algState := by rfl

/-- Zero evolver swaps leave the state unchanged. -/
@[simp]
theorem applyEvolverSwaps_zero {V L : Type*} [DecidableEq V] {T : SimpleGraph V}
    {A : ClassCAlgorithm (L := L) T} (E : AdversarialEvolver T A) (r₀ : ℕ)
    (st : ExecState T A) :
    applyEvolverSwaps E r₀ 0 st = st := by rfl

/-- Step recurrence for `applyEvolverSwaps`. -/
theorem applyEvolverSwaps_succ {V L : Type*} [DecidableEq V] {T : SimpleGraph V}
    {A : ClassCAlgorithm (L := L) T} (E : AdversarialEvolver T A) (r₀ m : ℕ)
    (st : ExecState T A) :
    applyEvolverSwaps E r₀ (m + 1) st =
      applyEvolverSwaps E (r₀ + 1) m (evolverStep E r₀ st) := by rfl

/-- `applyEvolverSwaps` preserves `hypLabeling`. -/
@[simp]
theorem applyEvolverSwaps_hypLabeling {V L : Type*} [DecidableEq V] {T : SimpleGraph V}
    {A : ClassCAlgorithm (L := L) T} (E : AdversarialEvolver T A) (r₀ m : ℕ)
    (st : ExecState T A) :
    (applyEvolverSwaps E r₀ m st).hypLabeling = st.hypLabeling := by
  induction m generalizing r₀ st with
  | zero => rfl
  | succ m ih => exact ih (r₀ + 1) (evolverStep E r₀ st)

/-- `applyEvolverSwaps` preserves `algState`. -/
@[simp]
theorem applyEvolverSwaps_algState {V L : Type*} [DecidableEq V] {T : SimpleGraph V}
    {A : ClassCAlgorithm (L := L) T} (E : AdversarialEvolver T A) (r₀ m : ℕ)
    (st : ExecState T A) :
    (applyEvolverSwaps E r₀ m st).algState = st.algState := by
  induction m generalizing r₀ st with
  | zero => rfl
  | succ m ih => exact ih (r₀ + 1) (evolverStep E r₀ st)

/-- Expanding `tickStep`. -/
theorem tickStep_eq {V L : Type*} [DecidableEq V] [DecidableEq L] {T : SimpleGraph V}
    (hT : T.IsTree) (A : ClassCAlgorithm (L := L) T) (E : AdversarialEvolver T A) (c : ℝ)
    (t : ℕ) (st : ExecState T A) :
    tickStep hT A E c t st =
      applyEvolverSwaps E (evolverSteps c t) (evolverSteps c (t + 1) - evolverSteps c t)
        (algStep hT A st) := by rfl

/-- `applyEvolverSwaps` changes `overallDist` by at most `2 * m`. -/
theorem overallDist_applyEvolverSwaps_le {V L : Type*} [DecidableEq V] [Fintype L]
    {T : SimpleGraph V} (hconn : T.Connected) {A : ClassCAlgorithm (L := L) T}
    (E : AdversarialEvolver T A) (r₀ m : ℕ) (st : ExecState T A) :
    overallDist T (applyEvolverSwaps E r₀ m st).trueLabeling
        (applyEvolverSwaps E r₀ m st).hypLabeling ≤
      overallDist T st.trueLabeling st.hypLabeling + 2 * m ∧
    overallDist T st.trueLabeling st.hypLabeling ≤
      overallDist T (applyEvolverSwaps E r₀ m st).trueLabeling
        (applyEvolverSwaps E r₀ m st).hypLabeling + 2 * m := by
  induction m generalizing r₀ st with
  | zero => simp [applyEvolverSwaps]
  | succ m ih =>
    have hstep := overallDist_swapLabels_le_add_two hconn (E.chooseEdge st r₀).2
      st.trueLabeling st.hypLabeling
    have hrec := ih (r₀ + 1) (evolverStep E r₀ st)
    simp only [applyEvolverSwaps_succ, evolverStep_trueLabeling, evolverStep_hypLabeling] at hrec ⊢
    omega

/-- A single step of a class-`C` algorithm changes `overallDist` by at most `1`. -/
theorem overallDist_algStep_le_add_one {V L : Type*} [DecidableEq L] [Fintype L]
    {T : SimpleGraph V} (hT : T.IsTree) (A : ClassCAlgorithm (L := L) T) (st : ExecState T A) :
    overallDist T (algStep hT A st).trueLabeling (algStep hT A st).hypLabeling ≤
      overallDist T st.trueLabeling st.hypLabeling + 1 ∧
    overallDist T st.trueLabeling st.hypLabeling ≤
      overallDist T (algStep hT A st).trueLabeling (algStep hT A st).hypLabeling + 1 := by
  exact overallDist_update_adj_le hT.connected st.trueLabeling st.hypLabeling
    (A.query st.algState st.hypLabeling).1
    (A.move_valid st.algState st.hypLabeling _)

/-- Over any time interval `[t₁, t₂)`, the algorithm changes `hypLabeling` by at most `t₂ - t₁`
in `overallDist`. -/
theorem overallDist_hyp_runExec_le {V L : Type*} [DecidableEq V] [DecidableEq L] [Fintype L]
    {T : SimpleGraph V} (hT : T.IsTree) (A : ClassCAlgorithm (L := L) T)
    (E : AdversarialEvolver T A) (c : ℝ) (st₀ : ExecState T A) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    overallDist T (runExec hT A E c st₀ t₁).hypLabeling (runExec hT A E c st₀ t₂).hypLabeling ≤
      t₂ - t₁ := by
  induction t₂ with
  | zero =>
    have : t₁ = 0 := Nat.eq_zero_of_le_zero h
    subst this
    simp
  | succ t₂ ih =>
    by_cases hlt : t₁ ≤ t₂
    · have hih := ih hlt
      have htri := overallDist_triangle hT.connected
        (runExec hT A E c st₀ t₁).hypLabeling
        (runExec hT A E c st₀ t₂).hypLabeling
        (runExec hT A E c st₀ (t₂ + 1)).hypLabeling
      have hstep :
          overallDist T (runExec hT A E c st₀ t₂).hypLabeling
            (runExec hT A E c st₀ (t₂ + 1)).hypLabeling ≤ 1 := by
        rw [runExec_succ, tickStep_eq, applyEvolverSwaps_hypLabeling, algStep_hypLabeling]
        let st := runExec hT A E c st₀ t₂
        let q := A.query st.algState st.hypLabeling
        let ans := treeOracle T hT st.trueLabeling q.1 q.2
        have hup := overallDist_update_adj_le hT.connected st.hypLabeling st.hypLabeling q.1
          (A.move_valid st.algState st.hypLabeling ans)
        simpa [st, q, ans] using hup.1
      omega
    · have : t₁ = t₂ + 1 := by omega
      subst this
      simp

/-- Over any time interval `[t₁, t₂)` with `c > 0`, `overallDist` changes by at most
`(t₂ - t₁) + 2 * (evolverSteps c t₂ - evolverSteps c t₁)`. -/
theorem overallDist_runExec_sub_le {V L : Type*} [DecidableEq V] [DecidableEq L] [Fintype L]
    {T : SimpleGraph V} (hT : T.IsTree) (A : ClassCAlgorithm (L := L) T)
    (E : AdversarialEvolver T A) {c : ℝ} (hc : 0 < c) (st₀ : ExecState T A)
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    overallDist T (runExec hT A E c st₀ t₂).trueLabeling (runExec hT A E c st₀ t₂).hypLabeling ≤
      overallDist T (runExec hT A E c st₀ t₁).trueLabeling (runExec hT A E c st₀ t₁).hypLabeling +
        (t₂ - t₁) + 2 * (evolverSteps c t₂ - evolverSteps c t₁) ∧
    overallDist T (runExec hT A E c st₀ t₁).trueLabeling (runExec hT A E c st₀ t₁).hypLabeling ≤
      overallDist T (runExec hT A E c st₀ t₂).trueLabeling (runExec hT A E c st₀ t₂).hypLabeling +
        (t₂ - t₁) + 2 * (evolverSteps c t₂ - evolverSteps c t₁) := by
  induction t₂ with
  | zero =>
    have : t₁ = 0 := Nat.eq_zero_of_le_zero h
    subst this
    simp
  | succ t₂ ih =>
    by_cases hlt : t₁ ≤ t₂
    · have hih := ih hlt
      have halg := overallDist_algStep_le_add_one hT A (runExec hT A E c st₀ t₂)
      have hev := overallDist_applyEvolverSwaps_le hT.connected E (evolverSteps c t₂)
        (evolverSteps c (t₂ + 1) - evolverSteps c t₂) (algStep hT A (runExec hT A E c st₀ t₂))
      have hmono1 : evolverSteps c t₁ ≤ evolverSteps c t₂ := evolverSteps_mono hc.le hlt
      have hmono2 : evolverSteps c t₂ ≤ evolverSteps c (t₂ + 1) :=
        evolverSteps_mono hc.le (Nat.le_succ t₂)
      rw [runExec_succ, tickStep_eq]
      omega
    · have : t₁ = t₂ + 1 := by omega
      subst this
      simp

end Execution

end Papers.arxiv_2203_16264

end
