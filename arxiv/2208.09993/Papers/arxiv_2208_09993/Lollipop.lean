module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sakander Hayat, Muhammad Arshad, Kinkar
   Chandra Das, "On the Sombor index of graphs with given connectivity and number of bridges",
   arXiv:2208.09993, https://arxiv.org/abs/2208.09993. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2208_09993.Preliminaries
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Extremal Lollipop Family $\mathbb{P}_n^k$ and Exact Sombor Index Formulas

Formalizes the extremal graph family $\mathbb{P}_n^k$ and exact Sombor index
evaluations from Section 4 of Sakander Hayat, Muhammad Arshad, and Kinkar Chandra Das,
*On the Sombor index of graphs with given connectivity and number of bridges*
(`arXiv:2208.09993`):

- Construction of `lollipopGraph n k` ($\mathbb{P}_n^k$), obtained by attaching a pendant path
  of length `k` to a vertex of `cycleGraph (n - k)` for `0 ≤ k ≤ n - 3`, and equal to
  `pathGraph n` for `k = n - 1`.
- Isomorphisms `lollipopGraphZeroIsoCycleGraph` ($\mathbb{P}_n^0 \cong C_n$) and
  `lollipopGraph_sub_one_eq_pathGraph` ($\mathbb{P}_n^{n-1} = P_n$).
- Exact Sombor index formulas `somborIndex_cycleGraph`, `somborIndex_lollipopGraph_one`,
  `somborIndex_lollipopGraph_middle`, and `somborIndex_pathGraph`.

## Main declarations

- `Papers.arxiv_2208_09993.lollipopCyclicAdj`,
  `Papers.arxiv_2208_09993.lollipopGraph`
- `Papers.arxiv_2208_09993.lollipopGraphZeroIsoCycleGraph`,
  `Papers.arxiv_2208_09993.lollipopGraph_sub_one_eq_pathGraph`
- `Papers.arxiv_2208_09993.somborIndex_cycleGraph`,
  `Papers.arxiv_2208_09993.somborIndex_eq_sum_boundary_add_two_regular`,
  `Papers.arxiv_2208_09993.somborIndex_pathGraph`,
  `Papers.arxiv_2208_09993.lollipopGraph_degrees`,
  `Papers.arxiv_2208_09993.card_edgeFinset_lollipopGraph`,
  `Papers.arxiv_2208_09993.somborIndex_lollipopGraph_one`,
  `Papers.arxiv_2208_09993.somborIndex_lollipopGraph_middle`

## Source correspondence

Compiled source `Sombor-index--R0.tex` (`arXiv:2208.09993`):
- Section 4: extremal family $\mathbb{P}_n^k$ (`lollipopGraph n k`).
- Section 4: `somborIndex_cycleGraph`.
- Section 4: `somborIndex_lollipopGraph_one`.
- Section 4: `somborIndex_lollipopGraph_middle`.
- Section 4: `somborIndex_pathGraph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_09993

open SimpleGraph

/-! ### 1. The Extremal Graph Family $\mathbb{P}_n^k$ -/

section LollipopDef

/-- Adjacency predicate for `lollipopGraph n k` when `k < n - 1`: a cycle on `{0, ..., n - k - 1}`
joined at `0` to a path `{n - k, ..., n - 1}` (when `1 ≤ k`). -/
def lollipopCyclicAdj (n k : ℕ) (i j : Fin n) : Prop :=
  let c := n - k
  ((i : ℕ) < c ∧ (j : ℕ) < c ∧ (((i : ℕ) + 1) % c = (j : ℕ) ∨ ((j : ℕ) + 1) % c = (i : ℕ))) ∨
  (0 < c ∧ (((i : ℕ) = 0 ∧ (j : ℕ) = c) ∨ ((j : ℕ) = 0 ∧ (i : ℕ) = c))) ∨
  (c ≤ (i : ℕ) ∧ c ≤ (j : ℕ) ∧ ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)))

instance instDecidableLollipopCyclicAdj (n k : ℕ) (i j : Fin n) :
    Decidable (lollipopCyclicAdj n k i j) := by
  unfold lollipopCyclicAdj
  infer_instance

/-- The extremal family $\mathbb{P}_n^k$ (`Sombor-index--R0.tex` Section 4): `pathGraph n` when
`k = n - 1`, and `cycleGraph (n - k)` with a pendant path of length `k` attached at vertex `0`
when `0 ≤ k ≤ n - 3`. -/
def lollipopGraph (n k : ℕ) : SimpleGraph (Fin n) :=
  if h : k = n - 1 then
    pathGraph n
  else
    { Adj := lollipopCyclicAdj n k
      symm := ⟨by
        intro i j hij
        unfold lollipopCyclicAdj at hij ⊢
        tauto⟩
      loopless := ⟨by
        intro i hii
        unfold lollipopCyclicAdj at hii
        rcases hii with ⟨hi, _, hmod | hmod⟩ | ⟨_, ⟨h0, hc⟩ | ⟨h0, hc⟩⟩ | ⟨_, _, h1 | h1⟩
        · rcases eq_or_lt_of_le (show (i : ℕ) + 1 ≤ n - k by omega) with heq | hlt1
          · rw [heq, Nat.mod_self] at hmod; omega
          · rw [Nat.mod_eq_of_lt hlt1] at hmod; omega
        · rcases eq_or_lt_of_le (show (i : ℕ) + 1 ≤ n - k by omega) with heq | hlt1
          · rw [heq, Nat.mod_self] at hmod; omega
          · rw [Nat.mod_eq_of_lt hlt1] at hmod; omega
        · omega
        · omega
        · omega
        · omega⟩ }

instance instDecidableRelLollipopGraphAdj (n k : ℕ) : DecidableRel (lollipopGraph n k).Adj := by
  intro i j
  unfold lollipopGraph
  split
  · infer_instance
  · infer_instance

/-- Adjacency characterization of `lollipopGraph n k` when `k ≠ n - 1`. -/
theorem lollipopGraph_adj_of_ne {n k : ℕ} (hk : k ≠ n - 1) (i j : Fin n) :
    (lollipopGraph n k).Adj i j ↔ lollipopCyclicAdj n k i j := by
  simp [lollipopGraph, hk]

/-- Unfolding characterization of `lollipopCyclicAdj`. -/
theorem lollipopCyclicAdj_iff (n k : ℕ) (i j : Fin n) :
    lollipopCyclicAdj n k i j ↔
      let c := n - k
      ((i : ℕ) < c ∧ (j : ℕ) < c ∧ (((i : ℕ) + 1) % c = (j : ℕ) ∨ ((j : ℕ) + 1) % c = (i : ℕ))) ∨
      (0 < c ∧ (((i : ℕ) = 0 ∧ (j : ℕ) = c) ∨ ((j : ℕ) = 0 ∧ (i : ℕ) = c))) ∨
      (c ≤ (i : ℕ) ∧ c ≤ (j : ℕ) ∧ ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ))) :=
  Iff.rfl

/-- Adjacency characterization of `lollipopGraph n k`. -/
@[simp] theorem lollipopGraph_adj (n k : ℕ) (i j : Fin n) :
    (lollipopGraph n k).Adj i j ↔
      if k = n - 1 then (pathGraph n).Adj i j else lollipopCyclicAdj n k i j := by
  unfold lollipopGraph
  split <;> rfl

/-- For `k = 0` and `3 ≤ n`, `lollipopGraph n 0` is isomorphic to `cycleGraph n`. -/
def lollipopGraphZeroIsoCycleGraph {n : ℕ} (hn : 3 ≤ n) :
    lollipopGraph n 0 ≃g cycleGraph n where
  toEquiv := Equiv.refl (Fin n)
  map_rel_iff' := by
    intro i j
    simp only [Equiv.refl_apply, lollipopGraph_adj_of_ne (show (0 : ℕ) ≠ n - 1 by omega),
      lollipopCyclicAdj, Nat.sub_zero, i.isLt, j.isLt, true_and]
    have h1 : ¬ (0 < n ∧ (((i : ℕ) = 0 ∧ (j : ℕ) = n) ∨ ((j : ℕ) = 0 ∧ (i : ℕ) = n))) := by
      have := i.isLt; have := j.isLt; omega
    have h2 : ¬ (n ≤ (i : ℕ) ∧ n ≤ (j : ℕ) ∧
        ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ))) := by
      have := i.isLt; omega
    simp only [h1, h2, or_false]
    obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    subst hm
    have hsub_one : ∀ a b : Fin (m + 2), a - b = 1 ↔ (a : ℕ) = ((b : ℕ) + 1) % (m + 2) := by
      intro a b
      rw [Fin.ext_iff, Fin.val_sub, Fin.val_one']
      rw [Nat.mod_eq_of_lt (show 1 < m + 2 by omega)]
      have ha : (a : ℕ) < m + 2 := a.isLt
      have hb : (b : ℕ) < m + 2 := b.isLt
      by_cases hb0 : (b : ℕ) = 0
      · simp [hb0, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show 1 < m + 2 by omega)]
      · by_cases hba : (b : ℕ) ≤ (a : ℕ)
        · have hlt : (m + 2 - (b : ℕ)) + (a : ℕ) - (m + 2) < m + 2 := by omega
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt]
          rcases eq_or_lt_of_le (show (b : ℕ) + 1 ≤ m + 2 by omega) with heq | hlt2
          · rw [heq, Nat.mod_self]; omega
          · rw [Nat.mod_eq_of_lt hlt2]; omega
        · have hlt : (m + 2 - (b : ℕ)) + (a : ℕ) < m + 2 := by omega
          rw [Nat.mod_eq_of_lt hlt]
          rcases eq_or_lt_of_le (show (b : ℕ) + 1 ≤ m + 2 by omega) with heq | hlt2
          · rw [heq, Nat.mod_self]; omega
          · rw [Nat.mod_eq_of_lt hlt2]; omega
    rw [cycleGraph_adj, hsub_one, hsub_one]
    tauto

/-- For `k = n - 1` and `1 ≤ n`, `lollipopGraph n (n - 1)` is `pathGraph n`. -/
theorem lollipopGraph_sub_one_eq_pathGraph (n : ℕ) :
    lollipopGraph n (n - 1) = pathGraph n := by
  simp [lollipopGraph]

end LollipopDef

/-! ### 2. Exact Sombor Index Formulas for $C_n$, $\mathbb{P}_n^k$, and $P_n$ -/

section LollipopSombor

/-- Exact Sombor index of the cycle $C_n$ ($n \ge 3$): $SO(C_n) = \sqrt{8}\,n$. -/
theorem somborIndex_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).somborIndex = Real.sqrt 8 * (n : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hreg : (cycleGraph (m + 3)).IsRegularOfDegree 2 := fun v ↦ cycleGraph_degree_three_le
  rw [hreg.somborIndex_eq]
  have hcard : (cycleGraph (m + 3)).edgeFinset.card = m + 3 := by
    have hsum := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
    simp only [hreg _, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega
  rw [hcard]
  push_cast
  have h8 : Real.sqrt 8 = Real.sqrt 2 * 2 := by
    rw [show (8 : ℝ) = 2 * 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h8]
  ring

/-- Helper: splitting a graph's Sombor index along a subset `B ⊆ G.edgeFinset` where every edge
outside `B` has both endpoints of degree `2`. -/
theorem somborIndex_eq_sum_boundary_add_two_regular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset (Sym2 V))
    (hB : B ⊆ G.edgeFinset)
    (hout : ∀ u v, s(u, v) ∈ G.edgeFinset \ B → G.degree u = 2 ∧ G.degree v = 2) :
    G.somborIndex =
      (∑ e ∈ B, Sym2.lift ⟨fun u v ↦
        Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2),
        fun _ _ ↦ by dsimp only; rw [add_comm ((_ : ℝ) ^ 2)]⟩ e) +
      2 * ((G.edgeFinset.card - B.card : ℕ) : ℝ) * Real.sqrt 2 := by
  let w : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦
    Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2),
    fun _ _ ↦ by dsimp only; rw [add_comm ((_ : ℝ) ^ 2)]⟩
  have hsplit : G.somborIndex = ∑ e ∈ B, w e + ∑ e ∈ G.edgeFinset \ B, w e := by
    change ∑ e ∈ G.edgeFinset, w e = _
    rw [← Finset.sum_sdiff hB, add_comm]
  have hconst : ∀ e ∈ G.edgeFinset \ B, w e = 2 * Real.sqrt 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨hu, hv⟩ := hout u v he
      simp only [w, Sym2.lift_mk, hu, hv]
      norm_num only [Nat.cast_ofNat]
      rw [show (8 : ℝ) = 2 * 2 ^ 2 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      ring
  rw [hsplit, Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_sdiff,
    Finset.inter_eq_left.mpr hB, nsmul_eq_mul]
  ring

/-- Exact Sombor index of the path $P_n$ ($n \ge 3$): $SO(P_n) = 2(n - 3)\sqrt{2} + 2\sqrt{5}$. -/
theorem somborIndex_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph n).somborIndex = 2 * ((n - 3 : ℕ) : ℝ) * Real.sqrt 2 + 2 * Real.sqrt 5 := by
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let vn2 : Fin n := ⟨n - 2, by omega⟩
  let vn1 : Fin n := ⟨n - 1, by omega⟩
  have hadj01 : (pathGraph n).Adj v0 v1 := by simp [pathGraph_adj, v0, v1]
  have hadjn : (pathGraph n).Adj vn2 vn1 := by
    simp only [pathGraph_adj, vn2, vn1]; left; omega
  have hdeg0 : (pathGraph n).degree v0 = 1 := by
    rw [← (pathGraph n).card_neighborFinset_eq_degree]
    have hset : (pathGraph n).neighborFinset v0 = {v1} := by
      ext x; simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff,
        v0, v1]; omega
    rw [hset, Finset.card_singleton]
  have hdegn1 : (pathGraph n).degree vn1 = 1 := by
    rw [← (pathGraph n).card_neighborFinset_eq_degree]
    have hset : (pathGraph n).neighborFinset vn1 = {vn2} := by
      ext x; simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff,
        vn1, vn2]; omega
    rw [hset, Finset.card_singleton]
  have hdeg_mid : ∀ x : Fin n, x ≠ v0 → x ≠ vn1 → (pathGraph n).degree x = 2 := by
    intro x hx0 hxn
    have hx0' : (x : ℕ) ≠ 0 := fun h ↦ hx0 (Fin.ext h)
    have hxn' : (x : ℕ) ≠ n - 1 := fun h ↦ hxn (Fin.ext h)
    let xprev : Fin n := ⟨(x : ℕ) - 1, by omega⟩
    let xnext : Fin n := ⟨(x : ℕ) + 1, by omega⟩
    have hne : xprev ≠ xnext := by simp [Fin.ext_iff, xprev, xnext]
    rw [← (pathGraph n).card_neighborFinset_eq_degree]
    have hset : (pathGraph n).neighborFinset x = {xprev, xnext} := by
      ext y; simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, xprev, xnext]; omega
    rw [hset, Finset.card_pair hne]
  let B : Finset (Sym2 (Fin n)) := {s(v0, v1), s(vn2, vn1)}
  have hB_sub : B ⊆ (pathGraph n).edgeFinset := by
    intro e he
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> exact mem_edgeFinset.mpr (by assumption)
  have hB_ne : s(v0, v1) ≠ s(vn2, vn1) := by
    simp only [ne_eq, Sym2.eq_iff, Fin.ext_iff, v0, v1, vn2, vn1]; omega
  have hB_card : B.card = 2 := Finset.card_pair hB_ne
  have hout : ∀ u w, s(u, w) ∈ (pathGraph n).edgeFinset \ B →
      (pathGraph n).degree u = 2 ∧ (pathGraph n).degree w = 2 := by
    intro u w huw
    rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, pathGraph_adj] at huw
    obtain ⟨_, hnotB⟩ := huw
    simp only [B, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Fin.ext_iff,
      v0, v1, vn2, vn1, not_or] at hnotB
    refine ⟨hdeg_mid u ?_ ?_, hdeg_mid w ?_ ?_⟩
    · intro h; have := congrArg Fin.val h; simp [v0] at this; omega
    · intro h; have := congrArg Fin.val h; simp [vn1] at this; omega
    · intro h; have := congrArg Fin.val h; simp [v0] at this; omega
    · intro h; have := congrArg Fin.val h; simp [vn1] at this; omega
  have hedge_card : (pathGraph n).edgeFinset.card = n - 1 := by
    have hsum := (pathGraph n).sum_degrees_eq_twice_card_edges
    have hsum_deg : ∑ x : Fin n, (pathGraph n).degree x = 2 * (n - 1) := by
      have hsub : ({v0, vn1} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_sdiff hsub]
      have hne0n : v0 ≠ vn1 := by simp [Fin.ext_iff, v0, vn1]; omega
      rw [Finset.sum_pair hne0n, hdeg0, hdegn1]
      have hconst : ∀ x ∈ (Finset.univ \ ({v0, vn1} : Finset (Fin n))),
          (pathGraph n).degree x = 2 := by
        intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and, not_or] at hx
        exact hdeg_mid x hx.1 hx.2
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hne0n, smul_eq_mul]
      omega
    omega
  rw [somborIndex_eq_sum_boundary_add_two_regular (pathGraph n) B hB_sub hout,
    hedge_card, hB_card]
  have hsub3 : n - 1 - 2 = n - 3 := by omega
  rw [hsub3]
  simp only [B]
  rw [Finset.sum_insert (by simp [hB_ne]), Finset.sum_singleton]
  simp only [Sym2.lift_mk, hdeg0, hdegn1,
    hdeg_mid v1 (by simp [Fin.ext_iff, v0, v1]) (by simp [Fin.ext_iff, vn1, v1]; omega),
    hdeg_mid vn2 (by simp [Fin.ext_iff, v0, vn2]; omega) (by simp [Fin.ext_iff, vn1, vn2]; omega)]
  norm_num only [Nat.cast_one, Nat.cast_ofNat]
  ring

/-- Degree profile of `lollipopGraph n k` for `1 ≤ k ≤ n - 3`: vertex `0` has degree `3`,
vertex `n - 1` has degree `1`, and every other vertex has degree `2`. -/
theorem lollipopGraph_degrees {n k : ℕ} (hk1 : 1 ≤ k) (hkn3 : k ≤ n - 3) :
    (lollipopGraph n k).degree ⟨0, by omega⟩ = 3 ∧
    (lollipopGraph n k).degree ⟨n - 1, by omega⟩ = 1 ∧
    (∀ x : Fin n, (x : ℕ) ≠ 0 → (x : ℕ) ≠ n - 1 → (lollipopGraph n k).degree x = 2) := by
  let G := lollipopGraph n k
  have hk_ne : k ≠ n - 1 := by omega
  have hadj_iff : ∀ a b : Fin n, G.Adj a b ↔ lollipopCyclicAdj n k a b :=
    lollipopGraph_adj_of_ne hk_ne
  have hdeg0 : G.degree ⟨0, by omega⟩ = 3 := by
    rw [← G.card_neighborFinset_eq_degree]
    let a1 : Fin n := ⟨1, by omega⟩
    let a2 : Fin n := ⟨n - k - 1, by omega⟩
    let a3 : Fin n := ⟨n - k, by omega⟩
    have hset : G.neighborFinset ⟨0, by omega⟩ = {a1, a2, a3} := by
      ext y
      rw [mem_neighborFinset, hadj_iff]
      simp only [lollipopCyclicAdj, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
        a1, a2, a3]
      have hy_lt := y.isLt
      constructor
      · rintro (⟨_, hyc, hmod | hmod⟩ | ⟨_, ⟨_, hya3⟩ | ⟨hy0, _⟩⟩ | ⟨h0c, _, _⟩)
        · rcases eq_or_lt_of_le (show 0 + 1 ≤ n - k by omega) with heq | hlt1
          · omega
          · rw [Nat.mod_eq_of_lt hlt1] at hmod; exact Or.inl (by omega)
        · rcases eq_or_lt_of_le (show (y : ℕ) + 1 ≤ n - k by omega) with heq | hlt1
          · exact Or.inr (Or.inl (by omega))
          · rw [Nat.mod_eq_of_lt hlt1] at hmod; omega
        · exact Or.inr (Or.inr hya3)
        · omega
        · omega
      · rintro (hy1 | hy2 | hy3)
        · left; refine ⟨by omega, by omega, Or.inl ?_⟩
          rw [hy1, Nat.mod_eq_of_lt (by omega)]
        · left; refine ⟨by omega, by omega, Or.inr ?_⟩
          rw [hy2, show n - k - 1 + 1 = n - k by omega, Nat.mod_self]
        · right; left; exact ⟨by omega, Or.inl ⟨by simp, hy3⟩⟩
    have h12 : a1 ≠ a2 := by simp [Fin.ext_iff, a1, a2]; omega
    have h13 : a1 ≠ a3 := by simp [Fin.ext_iff, a1, a3]; omega
    have h23 : a2 ≠ a3 := by simp [Fin.ext_iff, a2, a3]; omega
    rw [hset, Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hdegn1 : G.degree ⟨n - 1, by omega⟩ = 1 := by
    rw [← G.card_neighborFinset_eq_degree]
    let p_prev : Fin n := if k = 1 then ⟨0, by omega⟩ else ⟨n - 2, by omega⟩
    have hset : G.neighborFinset ⟨n - 1, by omega⟩ = {p_prev} := by
      ext y
      rw [mem_neighborFinset, hadj_iff]
      simp only [lollipopCyclicAdj, Finset.mem_singleton, Fin.ext_iff, p_prev]
      have hy_lt := y.isLt
      constructor
      · rintro (⟨hnc, _, _⟩ | ⟨_, ⟨hn0, _⟩ | ⟨hy0, hnc⟩⟩ | ⟨_, hyc, h1 | h1⟩) <;>
          split <;> dsimp only <;> omega
      · intro hy_eq
        split at hy_eq
        · next hk1_eq =>
          right; left; exact ⟨by omega, Or.inr ⟨hy_eq, by omega⟩⟩
        · right; right; dsimp only at hy_eq; exact ⟨by omega, by omega, Or.inr (by omega)⟩
    rw [hset, Finset.card_singleton]
  refine ⟨hdeg0, hdegn1, fun x hx0 hxn1 ↦ ?_⟩
  rw [← G.card_neighborFinset_eq_degree]
  by_cases hxc : (x : ℕ) < n - k
  · let b1 : Fin n := ⟨(x : ℕ) - 1, by omega⟩
    let b2 : Fin n := ⟨((x : ℕ) + 1) % (n - k), lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩
    have hset : G.neighborFinset x = {b1, b2} := by
      ext y
      rw [mem_neighborFinset, hadj_iff]
      simp only [lollipopCyclicAdj, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, b1, b2]
      have hy_lt := y.isLt
      constructor
      · rintro (⟨_, hyc, hmod | hmod⟩ | ⟨_, ⟨hx0', _⟩ | ⟨_, hxc'⟩⟩ | ⟨hxc', _, _⟩)
        · exact Or.inr hmod.symm
        · rcases eq_or_lt_of_le (show (y : ℕ) + 1 ≤ n - k by omega) with heq | hlt1
          · rw [heq, Nat.mod_self] at hmod; omega
          · rw [Nat.mod_eq_of_lt hlt1] at hmod; exact Or.inl (by omega)
        · omega
        · omega
        · omega
      · rintro (hy1 | hy2)
        · left; refine ⟨hxc, by omega, Or.inr ?_⟩
          rw [hy1, show (x : ℕ) - 1 + 1 = (x : ℕ) by omega, Nat.mod_eq_of_lt hxc]
        · left
          rw [hy2]
          exact ⟨hxc, Nat.mod_lt _ (by omega), Or.inl rfl⟩
    have h12 : b1 ≠ b2 := by
      simp only [ne_eq, Fin.ext_iff, b1, b2]
      rcases eq_or_lt_of_le (show (x : ℕ) + 1 ≤ n - k by omega) with heq | hlt1
      · rw [heq, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt hlt1]; omega
    rw [hset, Finset.card_pair h12]
  · let b1 : Fin n := if (x : ℕ) = n - k then ⟨0, by omega⟩ else ⟨(x : ℕ) - 1, by omega⟩
    let b2 : Fin n := ⟨(x : ℕ) + 1, by omega⟩
    have hset : G.neighborFinset x = {b1, b2} := by
      ext y
      rw [mem_neighborFinset, hadj_iff]
      simp only [lollipopCyclicAdj, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, b1, b2]
      have hy_lt := y.isLt
      constructor
      · rintro (⟨hxc', _, _⟩ | ⟨_, ⟨hxc', _⟩ | ⟨hy0, hxc'⟩⟩ | ⟨_, hyc, h1 | h1⟩)
        · omega
        · omega
        · left; simp [hxc', hy0]
        · exact Or.inr h1.symm
        · left; split <;> dsimp only <;> omega
      · rintro (hy1 | hy2)
        · by_cases hxc_eq : (x : ℕ) = n - k
          · simp only [hxc_eq, ↓reduceIte] at hy1
            right; left; exact ⟨by omega, Or.inr ⟨hy1, hxc_eq⟩⟩
          · simp only [hxc_eq, ↓reduceIte] at hy1
            right; right; exact ⟨by omega, by omega, Or.inr (by omega)⟩
        · right; right; exact ⟨by omega, by omega, Or.inl hy2.symm⟩
    have h12 : b1 ≠ b2 := by
      simp only [ne_eq, Fin.ext_iff, b1, b2]
      split <;> dsimp only <;> omega
    rw [hset, Finset.card_pair h12]

/-- Edge count of `lollipopGraph n k` for `1 ≤ k ≤ n - 3` equals `n`. -/
theorem card_edgeFinset_lollipopGraph {n k : ℕ} (hk1 : 1 ≤ k) (hkn3 : k ≤ n - 3) :
    (lollipopGraph n k).edgeFinset.card = n := by
  obtain ⟨hd0, hdn1, hdmid⟩ := lollipopGraph_degrees hk1 hkn3
  let v0 : Fin n := ⟨0, by omega⟩
  let vn1 : Fin n := ⟨n - 1, by omega⟩
  have hne0n : v0 ≠ vn1 := by simp [Fin.ext_iff, v0, vn1]; omega
  have hsum := (lollipopGraph n k).sum_degrees_eq_twice_card_edges
  have hsum_deg : ∑ x : Fin n, (lollipopGraph n k).degree x = 2 * n := by
    have hsub : ({v0, vn1} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_sdiff hsub, Finset.sum_pair hne0n, hd0, hdn1]
    have hconst : ∀ x ∈ (Finset.univ \ ({v0, vn1} : Finset (Fin n))),
        (lollipopGraph n k).degree x = 2 := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hx
      exact hdmid x (fun h ↦ hx.1 (Fin.ext h)) (fun h ↦ hx.2 (Fin.ext h))
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_sdiff,
      Finset.inter_eq_left.mpr hsub, Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hne0n, smul_eq_mul]
    omega
  omega

/-- Exact Sombor index of $\mathbb{P}_n^1$ ($n \ge 4$):
$SO(\mathbb{P}_n^1) = 2(n - 3)\sqrt{2} + \sqrt{10} + 2\sqrt{13}$. -/
theorem somborIndex_lollipopGraph_one {n : ℕ} (hn : 4 ≤ n) :
    (lollipopGraph n 1).somborIndex =
      2 * ((n - 3 : ℕ) : ℝ) * Real.sqrt 2 + Real.sqrt 10 + 2 * Real.sqrt 13 := by
  let G := lollipopGraph n 1
  obtain ⟨hd0, hdn1, hdmid⟩ :=
    lollipopGraph_degrees (show 1 ≤ 1 by norm_num) (show 1 ≤ n - 3 by omega)
  have hk_ne : (1 : ℕ) ≠ n - 1 := by omega
  have hadj_iff : ∀ a b : Fin n, G.Adj a b ↔ lollipopCyclicAdj n 1 a b :=
    lollipopGraph_adj_of_ne hk_ne
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let vn2 : Fin n := ⟨n - 2, by omega⟩
  let vn1 : Fin n := ⟨n - 1, by omega⟩
  have hadj01 : G.Adj v0 v1 := by
    rw [hadj_iff]; left; dsimp only [v0, v1]
    refine ⟨by omega, by omega, Or.inl ?_⟩
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  have hadj0n2 : G.Adj v0 vn2 := by
    rw [hadj_iff]; left; dsimp only [v0, vn2]
    refine ⟨by omega, by omega, Or.inr ?_⟩
    rw [show n - 2 + 1 = n - 1 by omega, Nat.mod_self]
  have hadj0n1 : G.Adj v0 vn1 := by
    rw [hadj_iff]; right; left; exact ⟨by omega, Or.inl ⟨rfl, rfl⟩⟩
  let B : Finset (Sym2 (Fin n)) := {s(v0, v1), s(v0, vn2), s(v0, vn1)}
  have hB_sub : B ⊆ G.edgeFinset := by
    intro e he; simp only [B, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> exact G.mem_edgeFinset.mpr (by assumption)
  have h12 : s(v0, v1) ≠ s(v0, vn2) := by
    simp only [ne_eq, Sym2.eq_iff, Fin.ext_iff, v0, v1, vn2]; omega
  have h13 : s(v0, v1) ≠ s(v0, vn1) := by
    simp only [ne_eq, Sym2.eq_iff, Fin.ext_iff, v0, v1, vn1]; omega
  have h23 : s(v0, vn2) ≠ s(v0, vn1) := by
    simp only [ne_eq, Sym2.eq_iff, Fin.ext_iff, v0, vn2, vn1]; omega
  have hB_card : B.card = 3 := by
    simp only [B]
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hout : ∀ u w, s(u, w) ∈ G.edgeFinset \ B → G.degree u = 2 ∧ G.degree w = 2 := by
    intro u w huw
    rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, hadj_iff] at huw
    obtain ⟨hadj, hnotB⟩ := huw
    simp only [B, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Fin.ext_iff,
      v0, v1, vn2, vn1, not_or] at hnotB
    have hu_ne0 : (u : ℕ) ≠ 0 := by
      intro hu0
      have hw_lt := w.isLt
      rcases hadj with ⟨_, hwc, hmod | hmod⟩ | ⟨_, ⟨_, hw_eq⟩ | ⟨hw0, _⟩⟩ | ⟨h0c, _, _⟩
      · rcases eq_or_lt_of_le (show 0 + 1 ≤ n - 1 by omega) with heq | hlt1
        · omega
        · rw [hu0, Nat.zero_add, Nat.mod_eq_of_lt hlt1] at hmod; omega
      · rcases eq_or_lt_of_le (show (w : ℕ) + 1 ≤ n - 1 by omega) with heq | hlt1
        · omega
        · rw [Nat.mod_eq_of_lt hlt1] at hmod; omega
      · omega
      · omega
      · omega
    have hw_ne0 : (w : ℕ) ≠ 0 := by
      intro hw0
      have hu_lt := u.isLt
      rcases hadj with ⟨huc, _, hmod | hmod⟩ | ⟨_, ⟨hu0, _⟩ | ⟨_, huc⟩⟩ | ⟨_, h0c, _⟩
      · rcases eq_or_lt_of_le (show (u : ℕ) + 1 ≤ n - 1 by omega) with heq | hlt1
        · omega
        · rw [Nat.mod_eq_of_lt hlt1] at hmod; omega
      · rcases eq_or_lt_of_le (show 0 + 1 ≤ n - 1 by omega) with heq | hlt1
        · omega
        · rw [hw0, Nat.zero_add, Nat.mod_eq_of_lt hlt1] at hmod; omega
      · omega
      · omega
      · omega
    have hu_nen : (u : ℕ) ≠ n - 1 := by
      intro hun
      have hw_lt := w.isLt
      rcases hadj with ⟨hnc, _, _⟩ | ⟨_, ⟨hn0, _⟩ | ⟨hw0, _⟩⟩ | ⟨_, hwc, h1 | h1⟩ <;> omega
    have hw_nen : (w : ℕ) ≠ n - 1 := by
      intro hwn
      have hu_lt := u.isLt
      rcases hadj with ⟨_, hnc, _⟩ | ⟨_, ⟨hu0, _⟩ | ⟨hn0, _⟩⟩ | ⟨huc, _, h1 | h1⟩ <;> omega
    exact ⟨hdmid u hu_ne0 hu_nen, hdmid w hw_ne0 hw_nen⟩
  rw [somborIndex_eq_sum_boundary_add_two_regular G B hB_sub hout,
    card_edgeFinset_lollipopGraph (show 1 ≤ 1 by norm_num) (show 1 ≤ n - 3 by omega), hB_card]
  simp only [B]
  rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton]
  dsimp only [G, v0, v1, vn2, vn1]
  simp only [Sym2.lift_mk, hd0, hdn1,
    hdmid ⟨1, by omega⟩ (by simp) (by simp; omega),
    hdmid ⟨n - 2, by omega⟩ (by simp; omega) (by simp; omega)]
  norm_num only [Nat.cast_ofNat, Nat.cast_one]
  have h13 : Real.sqrt 13 = Real.sqrt (3 ^ 2 + 2 ^ 2) := by norm_num
  have h10 : Real.sqrt 10 = Real.sqrt (3 ^ 2 + 1 ^ 2) := by norm_num
  rw [h13, h10]
  ring

/-- Exact Sombor index of $\mathbb{P}_n^k$ for $2 \le k \le n - 3$:
$SO(\mathbb{P}_n^k) = 2(n - 4)\sqrt{2} + \sqrt{5} + 3\sqrt{13}$. -/
theorem somborIndex_lollipopGraph_middle {n k : ℕ} (hk2 : 2 ≤ k) (hkn3 : k ≤ n - 3) :
    (lollipopGraph n k).somborIndex =
      2 * ((n - 4 : ℕ) : ℝ) * Real.sqrt 2 + Real.sqrt 5 + 3 * Real.sqrt 13 := by
  let G := lollipopGraph n k
  obtain ⟨hd0, hdn1, hdmid⟩ := lollipopGraph_degrees (by omega) hkn3
  have hk_ne : k ≠ n - 1 := by omega
  have hadj_iff : ∀ a b : Fin n, G.Adj a b ↔ lollipopCyclicAdj n k a b :=
    lollipopGraph_adj_of_ne hk_ne
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let vc1 : Fin n := ⟨n - k - 1, by omega⟩
  let vc : Fin n := ⟨n - k, by omega⟩
  let vn2 : Fin n := ⟨n - 2, by omega⟩
  let vn1 : Fin n := ⟨n - 1, by omega⟩
  have hadj01 : G.Adj v0 v1 := by
    rw [hadj_iff]; left; dsimp only [v0, v1]
    refine ⟨by omega, by omega, Or.inl ?_⟩
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  have hadj0c1 : G.Adj v0 vc1 := by
    rw [hadj_iff]; left; dsimp only [v0, vc1]
    refine ⟨by omega, by omega, Or.inr ?_⟩
    rw [show n - k - 1 + 1 = n - k by omega, Nat.mod_self]
  have hadj0c : G.Adj v0 vc := by
    rw [hadj_iff]; right; left; exact ⟨by omega, Or.inl ⟨rfl, rfl⟩⟩
  have hadjn : G.Adj vn2 vn1 := by
    rw [hadj_iff]; right; right; dsimp only [vn2, vn1]
    exact ⟨by omega, by omega, Or.inl (by omega)⟩
  let B : Finset (Sym2 (Fin n)) := {s(v0, v1), s(v0, vc1), s(v0, vc), s(vn2, vn1)}
  have hB_sub : B ⊆ G.edgeFinset := by
    intro e he; simp only [B, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact G.mem_edgeFinset.mpr (by assumption)
  have h12 : s(v0, v1) ≠ s(v0, vc1) := by
    simp only [ne_eq, Sym2.eq_iff, Fin.ext_iff, v0, v1, vc1]; omega
  have h13 : s(v0, v1) ≠ s(v0, vc) := by
    simp only [ne_eq, Sym2.eq_iff, Fin.ext_iff, v0, v1, vc]; omega
  have h14 : s(v0, v1) ≠ s(vn2, vn1) := by
    simp only [ne_eq, Sym2.eq_iff, Fin.ext_iff, v0, v1, vn2, vn1]; omega
  have h23 : s(v0, vc1) ≠ s(v0, vc) := by
    simp only [ne_eq, Sym2.eq_iff, Fin.ext_iff, v0, vc1, vc]; omega
  have h24 : s(v0, vc1) ≠ s(vn2, vn1) := by
    simp only [ne_eq, Sym2.eq_iff, Fin.ext_iff, v0, vc1, vn2, vn1]; omega
  have h34 : s(v0, vc) ≠ s(vn2, vn1) := by
    simp only [ne_eq, Sym2.eq_iff, Fin.ext_iff, v0, vc, vn2, vn1]; omega
  have hB_card : B.card = 4 := by
    simp only [B]
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
  have hout : ∀ u w, s(u, w) ∈ G.edgeFinset \ B → G.degree u = 2 ∧ G.degree w = 2 := by
    intro u w huw
    rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, hadj_iff] at huw
    obtain ⟨hadj, hnotB⟩ := huw
    simp only [B, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Fin.ext_iff,
      v0, v1, vc1, vc, vn2, vn1, not_or] at hnotB
    have hu_ne0 : (u : ℕ) ≠ 0 := by
      intro hu0
      have hw_lt := w.isLt
      rcases hadj with ⟨_, hwc, hmod | hmod⟩ | ⟨_, ⟨_, hw_eq⟩ | ⟨hw0, _⟩⟩ | ⟨h0c, _, _⟩
      · rcases eq_or_lt_of_le (show 0 + 1 ≤ n - k by omega) with heq | hlt1
        · omega
        · rw [hu0, Nat.zero_add, Nat.mod_eq_of_lt hlt1] at hmod; omega
      · rcases eq_or_lt_of_le (show (w : ℕ) + 1 ≤ n - k by omega) with heq | hlt1
        · omega
        · rw [Nat.mod_eq_of_lt hlt1] at hmod; omega
      · omega
      · omega
      · omega
    have hw_ne0 : (w : ℕ) ≠ 0 := by
      intro hw0
      have hu_lt := u.isLt
      rcases hadj with ⟨huc, _, hmod | hmod⟩ | ⟨_, ⟨hu0, _⟩ | ⟨_, huc⟩⟩ | ⟨_, h0c, _⟩
      · rcases eq_or_lt_of_le (show (u : ℕ) + 1 ≤ n - k by omega) with heq | hlt1
        · omega
        · rw [Nat.mod_eq_of_lt hlt1] at hmod; omega
      · rcases eq_or_lt_of_le (show 0 + 1 ≤ n - k by omega) with heq | hlt1
        · omega
        · rw [hw0, Nat.zero_add, Nat.mod_eq_of_lt hlt1] at hmod; omega
      · omega
      · omega
      · omega
    have hu_nen : (u : ℕ) ≠ n - 1 := by
      intro hun
      have hw_lt := w.isLt
      rcases hadj with ⟨hnc, _, _⟩ | ⟨_, ⟨hn0, _⟩ | ⟨hw0, _⟩⟩ | ⟨_, hwc, h1 | h1⟩ <;> omega
    have hw_nen : (w : ℕ) ≠ n - 1 := by
      intro hwn
      have hu_lt := u.isLt
      rcases hadj with ⟨_, hnc, _⟩ | ⟨_, ⟨hu0, _⟩ | ⟨hn0, _⟩⟩ | ⟨huc, _, h1 | h1⟩ <;> omega
    exact ⟨hdmid u hu_ne0 hu_nen, hdmid w hw_ne0 hw_nen⟩
  rw [somborIndex_eq_sum_boundary_add_two_regular G B hB_sub hout,
    card_edgeFinset_lollipopGraph (by omega) hkn3, hB_card]
  simp only [B]
  rw [Finset.sum_insert (by simp [h12, h13, h14]),
    Finset.sum_insert (by simp [h23, h24]), Finset.sum_insert (by simp [h34]),
    Finset.sum_singleton]
  dsimp only [G, v0, v1, vc1, vc, vn2, vn1]
  simp only [Sym2.lift_mk, hd0, hdn1,
    hdmid ⟨1, by omega⟩ (by simp) (by simp; omega),
    hdmid ⟨n - k - 1, by omega⟩ (by simp; omega) (by simp; omega),
    hdmid ⟨n - k, by omega⟩ (by simp; omega) (by simp; omega),
    hdmid ⟨n - 2, by omega⟩ (by simp; omega) (by simp; omega)]
  norm_num only [Nat.cast_ofNat, Nat.cast_one]
  have h13 : Real.sqrt 13 = Real.sqrt (3 ^ 2 + 2 ^ 2) := by norm_num
  rw [h13]
  ring

end LollipopSombor

end Papers.arxiv_2208_09993
