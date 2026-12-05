module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Dunajski, "Maximising the number of
   regions when embedding a N-cycle graph", arXiv:2208.02324, https://arxiv.org/abs/2208.02324.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_02324.ChordGeometry
public import Papers.arxiv_2208_02324.IntersectionBounds

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Even-Cycle Bipartite Coloring, Splitter Bound, and Region Upper Bound

Formalizes the even-`N` (`4 ≤ N`) upper-bound argument of `arXiv:2208.02324`:

1. **Bipartite parity coloring**: for even `N`, `SimpleGraph.cycleGraph.bicoloring_of_even` and
   `SimpleGraph.IsBipartite.cycleGraph_of_even` give the even/odd vertex bipartition of
   `cycleGraph N`, so every cycle edge has one even and one odd endpoint.
2. **Half-plane separation across a splitter**: stepping along the complementary `N - 1`-edge path
   between the endpoints of a splitter `s(u, v)` (`Even u.val`, `Odd v.val`) and applying
   `lineEval_mul_lt_zero_of_inter` separates all remaining even corners from all remaining odd
   corners into opposite strict half-planes of `lineEval (ν u) (ν v)`.
3. **Disjointness and at most two splitters**: no two distinct splitters share a corner (their
   neighbor edges lie on opposite sides of the splitter line), and a 2D linear-dependence sign
   contradiction (`cross2D_linear_comb`) rules out three distinct splitters, giving
   `{e ∈ (cycleGraph N).edgeSet | IsSplitter ν e}.ncard ≤ 2`.
4. **Even-`N` intersection and region upper bounds**: double-counting edge intersections across at
   most `2` splitters and at least `N - 2` non-splitters yields
   `2 * (intersectingEdgePairs N ν).ncard ≤ N * (N - 2) + 2` and
   `enclosedRegionCount (cycleGraph N) ν (straightLineArc ν) ≤ N ^ 2 / 2 - 2 * N + 2` (both in
   `ℕ` and over `ℝ`).

## Main declarations

- Bipartite parity coloring: `cycleGraph_bicoloring_even_odd`, `isBipartiteWith_cycleGraph_of_even`,
  `adj_even_iff_odd_of_even`, `adj_odd_iff_even_of_even`, `exists_even_odd_of_mem_edgeSet`.
- Half-plane separation and splitter disjointness: `IsSplitter.exists_sign_lineEval_pos_neg`,
  `IsSplitter.disjoint_neighbor_segments`, `IsSplitter.not_isSplitter_of_shared_corner`,
  `IsSplitter.disjoint_of_ne`, `IsSplitter.inter_openEdgeSegment_nonempty_of_ne`.
- Splitter count and even-`N` upper bounds: `ncard_splitters_le_two_of_even`,
  `ncard_intersectingEdgePairs_le_of_even`, `enclosedRegionCount_le_of_even`,
  `cast_enclosedRegionCount_le_of_even`, `maxCycleRegions_le_of_even`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.02324`), Section
"$N$ is even" (lines 108–120 and the upper-bound half of lines 136–149, together with Figure
).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_02324

open SimpleGraph Complex Function Set
open scoped unitInterval

/-! ### 1. Bipartite Parity Coloring of Even Cycles -/

section EvenBipartite

/-- Every adjacent pair `(u, v)` in `cycleGraph N` for even `N` receives distinct Bool colors under
`SimpleGraph.cycleGraph.bicoloring_of_even` and has opposite vertex parities. -/
theorem cycleGraph_bicoloring_even_odd {N : ℕ} (heven : Even N) {u v : Fin N}
    (hadj : (cycleGraph N).Adj u v) :
    cycleGraph.bicoloring_of_even N heven u ≠ cycleGraph.bicoloring_of_even N heven v ∧
      (Even u.val ↔ Odd v.val) := by
  have _hbip : (cycleGraph N).IsBipartite := IsBipartite.cycleGraph_of_even heven
  have hvalid : cycleGraph.bicoloring_of_even N heven u ≠
      cycleGraph.bicoloring_of_even N heven v :=
    (cycleGraph.bicoloring_of_even N heven).valid hadj
  refine ⟨hvalid, ?_⟩
  change decide (u.val % 2 = 0) ≠ decide (v.val % 2 = 0) at hvalid
  simp only [ne_eq, decide_eq_decide, ← Nat.even_iff] at hvalid
  rw [not_iff, Nat.not_even_iff_odd] at hvalid
  rw [← not_iff_not, Nat.not_even_iff_odd, Nat.not_odd_iff_even]
  exact hvalid

/-- If `N` is even and `u` and `v` are adjacent in `cycleGraph N`, then `u.val` is even iff
`v.val` is odd. -/
theorem adj_even_iff_odd_of_even {N : ℕ} (heven : Even N) {u v : Fin N}
    (hadj : (cycleGraph N).Adj u v) : Even u.val ↔ Odd v.val :=
  (cycleGraph_bicoloring_even_odd heven hadj).2

/-- If `N` is even and `u` and `v` are adjacent in `cycleGraph N`, then `u.val` is odd iff
`v.val` is even. -/
theorem adj_odd_iff_even_of_even {N : ℕ} (heven : Even N) {u v : Fin N}
    (hadj : (cycleGraph N).Adj u v) : Odd u.val ↔ Even v.val :=
  (adj_even_iff_odd_of_even heven hadj.symm).symm

/-- For even `N`, `cycleGraph N` is explicitly bipartite between its even-index and odd-index
vertices. -/
theorem isBipartiteWith_cycleGraph_of_even {N : ℕ} (heven : Even N) :
    (cycleGraph N).IsBipartiteWith {u : Fin N | Even u.val} {u : Fin N | Odd u.val} := by
  refine ⟨Set.disjoint_left.mpr fun u hu ho ↦ Nat.not_odd_iff_even.mpr hu ho, ?_⟩
  intro u v hadj
  rcases Nat.even_or_odd u.val with hu | hu
  · exact Or.inl ⟨hu, (adj_even_iff_odd_of_even heven hadj).mp hu⟩
  · exact Or.inr ⟨hu, (adj_odd_iff_even_of_even heven hadj).mp hu⟩

/-- Every edge of `cycleGraph N` for even `N` can be oriented as `s(u, v)` with `Even u.val` and
`Odd v.val`. -/
theorem exists_even_odd_of_mem_edgeSet {N : ℕ} (heven : Even N) {e : Sym2 (Fin N)}
    (he : e ∈ (cycleGraph N).edgeSet) :
    ∃ u v : Fin N, e = s(u, v) ∧ (cycleGraph N).Adj u v ∧ Even u.val ∧ Odd v.val := by
  induction e using Sym2.ind with | _ a b =>
  have hadj : (cycleGraph N).Adj a b := he
  rcases Nat.even_or_odd a.val with ha | ha
  · exact ⟨a, b, rfl, hadj, ha, (adj_even_iff_odd_of_even heven hadj).mp ha⟩
  · exact ⟨b, a, Sym2.eq_swap, hadj.symm, (adj_odd_iff_even_of_even heven hadj).mp ha, ha⟩

end EvenBipartite

/-! ### 2. Half-Plane Separation Across a Splitter -/

section HalfPlaneSeparation

private lemma one_add_one_ne_zero_fin {m : ℕ} : (1 : Fin (m + 4)) + 1 ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < m + 4)] at hv

private lemma fin_add_one_ne_sub_one {m : ℕ} (u : Fin (m + 4)) : u + 1 ≠ u - 1 := by
  intro h
  have h11 : (1 : Fin (m + 4)) + 1 = 0 := by
    calc
      (1 : Fin (m + 4)) + 1 = (u + 1) - (u - 1) := by abel
      _ = 0 := sub_eq_zero.mpr h
  exact one_add_one_ne_zero_fin h11

private lemma val_nsmul_one {m k : ℕ} : (k • (1 : Fin (m + 4))).val = k % (m + 4) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [add_nsmul, one_nsmul, Fin.val_add, ih, Fin.val_one, Nat.mod_add_mod]

private lemma nsmul_one_eq_zero_imp {m k : ℕ} (hk : k < m + 4)
    (h : k • (1 : Fin (m + 4)) = 0) : k = 0 := by
  have hv := congrArg Fin.val h
  rwa [val_nsmul_one, Fin.val_zero, Nat.mod_eq_of_lt hk] at hv

private lemma m3_nsmul_one_eq_neg_one {m : ℕ} : (m + 3) • (1 : Fin (m + 4)) = -1 := by
  refine eq_neg_of_add_eq_zero_left (Fin.ext ?_)
  have h : (m + 3) • (1 : Fin (m + 4)) + 1 = (m + 4) • (1 : Fin (m + 4)) := by
    rw [← succ_nsmul]
  rw [h, val_nsmul_one, Nat.mod_self, Fin.val_zero]

private lemma val_nsmul_one_eq_self {m : ℕ} (x : Fin (m + 4)) :
    x.val • (1 : Fin (m + 4)) = x := by
  apply Fin.ext
  rw [val_nsmul_one, Nat.mod_eq_of_lt x.isLt]

private def cycleStep (m : ℕ) (u v : Fin (m + 4)) : Fin (m + 4) :=
  if v - u = 1 then -1 else 1

private def cycleWalkVert (m : ℕ) (u v : Fin (m + 4)) (k : ℕ) : Fin (m + 4) :=
  u + k • cycleStep m u v

private lemma cycleStep_cases (m : ℕ) (u v : Fin (m + 4)) :
    cycleStep m u v = -1 ∨ cycleStep m u v = 1 := by
  dsimp only [cycleStep]
  split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma sub_cycleStep_eq {m : ℕ} {u v : Fin (m + 4)}
    (hadj : (cycleGraph (m + 4)).Adj u v) : v = u - cycleStep m u v := by
  rcases cycleGraph_adj.mp hadj with huv | hvu
  · have hne : v - u ≠ 1 := fun h1 ↦ one_add_one_ne_zero_fin <| by
      calc (1 : Fin (m + 4)) + 1 = (u - v) + (v - u) := by rw [huv, h1]
        _ = 0 := by abel
    simp only [cycleStep, hne, ↓reduceIte]
    calc v = u - (u - v) := (sub_sub_self u v).symm
      _ = u - 1 := by rw [huv]
  · simp only [cycleStep, hvu, ↓reduceIte, sub_neg_eq_add]
    calc v = u + (v - u) := (add_sub_cancel u v).symm
      _ = u + 1 := by rw [hvu]

private lemma cycleWalkVert_zero (m : ℕ) (u v : Fin (m + 4)) :
    cycleWalkVert m u v 0 = u := by
  simp [cycleWalkVert]

private lemma cycleWalkVert_adj (m : ℕ) (u v : Fin (m + 4)) (k : ℕ) :
    (cycleGraph (m + 4)).Adj (cycleWalkVert m u v k) (cycleWalkVert m u v (k + 1)) := by
  rw [cycleGraph_adj]
  have h1 : cycleWalkVert m u v (k + 1) - cycleWalkVert m u v k = cycleStep m u v := by
    simp only [cycleWalkVert, add_nsmul, one_nsmul, ← add_assoc, add_sub_cancel_left]
  have h2 : cycleWalkVert m u v k - cycleWalkVert m u v (k + 1) = -cycleStep m u v := by
    rw [← neg_sub (cycleWalkVert m u v (k + 1)) (cycleWalkVert m u v k), h1]
  rcases cycleStep_cases m u v with hd | hd
  · exact Or.inl (by rw [h2, hd, neg_neg])
  · exact Or.inr (by rw [h1, hd])

private lemma nsmul_cycleStep_eq_zero {m : ℕ} {u v : Fin (m + 4)} {k : ℕ}
    (hk : k < m + 4) (hkd : k • cycleStep m u v = 0) : k = 0 := by
  rcases cycleStep_cases m u v with hd | hd <;> rw [hd] at hkd
  · rw [smul_neg, neg_eq_zero] at hkd
    exact nsmul_one_eq_zero_imp hk hkd
  · exact nsmul_one_eq_zero_imp hk hkd

private lemma cycleWalkVert_notMem {m : ℕ} {u v : Fin (m + 4)}
    (hadj : (cycleGraph (m + 4)).Adj u v) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ m + 2) :
    cycleWalkVert m u v k ∉ ({u, v} : Set (Fin (m + 4))) := by
  rintro (hpu | hpv)
  · have hkd : k • cycleStep m u v = 0 := by
      have h1 : (u + k • cycleStep m u v) - u = u - u := congrArg (· - u) hpu
      rwa [add_sub_cancel_left, sub_self] at h1
    have hk0 := nsmul_cycleStep_eq_zero (by omega) hkd
    omega
  · rw [Set.mem_singleton_iff] at hpv
    have hkd : (k + 1) • cycleStep m u v = 0 := by
      have h1 : u + k • cycleStep m u v = u - cycleStep m u v :=
        hpv.trans (sub_cycleStep_eq hadj)
      calc (k + 1) • cycleStep m u v = k • cycleStep m u v + cycleStep m u v := by
            rw [add_nsmul, one_nsmul]
        _ = (u + k • cycleStep m u v) - (u - cycleStep m u v) := by abel
        _ = 0 := sub_eq_zero.mpr h1
    have hk0 := nsmul_cycleStep_eq_zero (by omega) hkd
    omega

private lemma exists_cycleWalkVert_eq {m : ℕ} {u v : Fin (m + 4)}
    (hadj : (cycleGraph (m + 4)).Adj u v) {w : Fin (m + 4)}
    (hw : w ∉ ({u, v} : Set (Fin (m + 4)))) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m + 2 ∧ cycleWalkVert m u v k = w := by
  have hv_eq := sub_cycleStep_eq hadj
  rcases cycleStep_cases m u v with hd | hd
  · let k : ℕ := (u - w).val
    have hklt : k < m + 4 := (u - w).isLt
    have hpk : cycleWalkVert m u v k = w := by
      change u + (u - w).val • cycleStep m u v = w
      rw [hd, smul_neg, val_nsmul_one_eq_self, ← sub_eq_add_neg, sub_sub_self]
    have hk0 : k ≠ 0 := by
      intro h
      rw [h, cycleWalkVert_zero] at hpk
      exact hw (Or.inl hpk.symm)
    have hk3 : k ≠ m + 3 := by
      intro h
      rw [h] at hpk
      apply hw
      right
      rw [Set.mem_singleton_iff, ← hpk]
      calc u + (m + 3) • cycleStep m u v = u - cycleStep m u v := by
            rw [hd, smul_neg, m3_nsmul_one_eq_neg_one, neg_neg, sub_neg_eq_add]
        _ = v := hv_eq.symm
    exact ⟨k, by omega, by omega, hpk⟩
  · let k : ℕ := (w - u).val
    have hklt : k < m + 4 := (w - u).isLt
    have hpk : cycleWalkVert m u v k = w := by
      change u + (w - u).val • cycleStep m u v = w
      rw [hd, val_nsmul_one_eq_self, add_sub_cancel]
    have hk0 : k ≠ 0 := by
      intro h
      rw [h, cycleWalkVert_zero] at hpk
      exact hw (Or.inl hpk.symm)
    have hk3 : k ≠ m + 3 := by
      intro h
      rw [h] at hpk
      apply hw
      right
      rw [Set.mem_singleton_iff, ← hpk]
      calc u + (m + 3) • cycleStep m u v = u - cycleStep m u v := by
            rw [hd, m3_nsmul_one_eq_neg_one, sub_eq_add_neg]
        _ = v := hv_eq.symm
    exact ⟨k, by omega, by omega, hpk⟩

private lemma lineEval_cycleWalkVert_mul_lt_zero {m : ℕ} {ν : Fin (m + 4) → ℂ}
    {u v : Fin (m + 4)} (hs : IsSplitter ν s(u, v))
    (hD : IsStraightLineCycleDrawing (m + 4) ν) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ m + 1) :
    lineEval (ν u) (ν v) (ν (cycleWalkVert m u v k)) *
      lineEval (ν u) (ν v) (ν (cycleWalkVert m u v (k + 1))) < 0 := by
  have hadj : (cycleGraph (m + 4)).Adj u v := hs.mem_edgeSet
  have hpk_not := cycleWalkVert_notMem hadj (k := k) hk1 (by omega)
  have hpk1_not := cycleWalkVert_notMem hadj (k := k + 1) (by omega) (by omega)
  have hadj_k := cycleWalkVert_adj m u v k
  have he_k : s(cycleWalkVert m u v k, cycleWalkVert m u v (k + 1)) ∈
      (cycleGraph (m + 4)).edgeSet := hadj_k
  have hne_e : s(cycleWalkVert m u v k, cycleWalkVert m u v (k + 1)) ≠ s(u, v) := by
    intro heq
    have hmem : cycleWalkVert m u v k ∈ s(u, v) := heq ▸ Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.mp hmem with h1 | h1 <;> exact hpk_not (by simp [h1])
  have hint : (segment ℝ (ν u) (ν v) ∩
      segment ℝ (ν (cycleWalkVert m u v k)) (ν (cycleWalkVert m u v (k + 1)))).Nonempty := by
    rw [← edgeSegment_mk ν u v, ← edgeSegment_mk ν _ _]
    exact hs.inter_nonempty he_k hne_e
  have hnot_mem : ∀ x y : Fin (m + 4), x ∉ ({u, v} : Set (Fin (m + 4))) →
      y ∉ ({u, v} : Set (Fin (m + 4))) → s(x, y) ∈ (cycleGraph (m + 4)).edgeSet →
      ν u ∉ segment ℝ (ν x) (ν y) ∧ ν v ∉ segment ℝ (ν x) (ν y) ∧
      ν x ∉ segment ℝ (ν u) (ν v) := by
    intro x y hx hy hexy
    refine ⟨?_, ?_, ?_⟩
    · rw [← edgeSegment_mk]
      refine hD.vertex_notMem_edgeSegment hexy fun hm ↦ ?_
      rcases Sym2.mem_iff.mp hm with h1 | h1
      · exact hx (Or.inl h1.symm)
      · exact hy (Or.inl h1.symm)
    · rw [← edgeSegment_mk]
      refine hD.vertex_notMem_edgeSegment hexy fun hm ↦ ?_
      rcases Sym2.mem_iff.mp hm with h1 | h1
      · exact hx (Or.inr h1.symm)
      · exact hy (Or.inr h1.symm)
    · rw [← edgeSegment_mk]
      refine hD.vertex_notMem_edgeSegment hs.mem_edgeSet fun hm ↦ ?_
      rcases Sym2.mem_iff.mp hm with h1 | h1
      · exact hx (Or.inl h1)
      · exact hx (Or.inr h1)
  obtain ⟨hu_n, hv_n, hpk_n⟩ :=
    hnot_mem (cycleWalkVert m u v k) (cycleWalkVert m u v (k + 1)) hpk_not hpk1_not he_k
  obtain ⟨_, _, hpk1_n⟩ :=
    hnot_mem (cycleWalkVert m u v (k + 1)) (cycleWalkVert m u v k) hpk1_not hpk_not hadj_k.symm
  exact lineEval_mul_lt_zero_of_inter (hD.injective_vertex.ne hadj.ne) hint
    hu_n hv_n hpk_n hpk1_n

private lemma pos_of_mul_neg_of_neg {a b : ℝ} (hab : a * b < 0) (ha : a < 0) : 0 < b := by
  by_contra hle
  push Not at hle
  have hnonneg : 0 ≤ a * b := mul_nonneg_of_nonpos_of_nonpos ha.le hle
  exact not_lt_of_ge hnonneg hab

private lemma neg_of_mul_neg_of_pos {a b : ℝ} (hab : a * b < 0) (ha : 0 < a) : b < 0 := by
  by_contra hge
  push Not at hge
  have hnonneg : 0 ≤ a * b := mul_nonneg ha.le hge
  exact not_lt_of_ge hnonneg hab

/-- **Half-plane parity separation across a splitter**: in a straight-line cycle drawing of
`cycleGraph N` with `Even N` and `4 ≤ N`, any splitter `s(u, v)` with `Even u.val` admits a sign
`sgn ∈ {1, -1}` such that all other even corners satisfy `0 < sgn * lineEval (ν u) (ν v) (ν w)`
and all other odd corners satisfy `sgn * lineEval (ν u) (ν v) (ν w) < 0`. -/
theorem IsSplitter.exists_sign_lineEval_pos_neg {N : ℕ} {ν : Fin N → ℂ}
    {u v : Fin N} (hs : IsSplitter ν s(u, v)) (hD : IsStraightLineCycleDrawing N ν)
    (heven : Even N) (hN : 4 ≤ N) (hu : Even u.val) :
    ∃ sgn ∈ ({1, -1} : Set ℝ), ∀ w : Fin N, w ∉ ({u, v} : Set (Fin N)) →
      (Even w.val → 0 < sgn * lineEval (ν u) (ν v) (ν w)) ∧
      (Odd w.val → sgn * lineEval (ν u) (ν v) (ν w) < 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 4 := ⟨N - 4, by omega⟩
  have hadj : (cycleGraph (m + 4)).Adj u v := hs.mem_edgeSet
  let sgn : ℝ := if lineEval (ν u) (ν v) (ν (cycleWalkVert m u v 1)) < 0 then 1 else -1
  have hsgn_mem : sgn ∈ ({1, -1} : Set ℝ) := by
    dsimp only [sgn]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hsgn_sq : sgn * sgn = 1 := by
    rcases hsgn_mem with h | h <;> rw [h] <;> ring
  have h1_lt : sgn * lineEval (ν u) (ν v) (ν (cycleWalkVert m u v 1)) < 0 := by
    have h12 := lineEval_cycleWalkVert_mul_lt_zero hs hD (k := 1) le_rfl (by omega)
    have hne0 : lineEval (ν u) (ν v) (ν (cycleWalkVert m u v 1)) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at h12; exact lt_irrefl 0 h12
    dsimp only [sgn]
    split_ifs with hlt
    · linarith
    · have hgt : 0 < lineEval (ν u) (ν v) (ν (cycleWalkVert m u v 1)) :=
        lt_of_le_of_ne (not_lt.mp hlt) hne0.symm
      linarith
  have hp1_odd : Odd (cycleWalkVert m u v 1).val := by
    have hadj0 : (cycleGraph (m + 4)).Adj u (cycleWalkVert m u v 1) := by
      simpa only [cycleWalkVert_zero] using cycleWalkVert_adj m u v 0
    exact (adj_even_iff_odd_of_even heven hadj0).mp hu
  have hind : ∀ k : ℕ, 1 ≤ k → k ≤ m + 2 →
      (Even k → 0 < sgn * lineEval (ν u) (ν v) (ν (cycleWalkVert m u v k)) ∧
        Even (cycleWalkVert m u v k).val) ∧
      (Odd k → sgn * lineEval (ν u) (ν v) (ν (cycleWalkVert m u v k)) < 0 ∧
        Odd (cycleWalkVert m u v k).val) := by
    intro k hk1
    induction k, hk1 using Nat.le_induction with
    | base =>
      intro _
      exact ⟨fun h ↦ ((Nat.not_even_iff_odd.mpr odd_one) h).elim, fun _ ↦ ⟨h1_lt, hp1_odd⟩⟩
    | succ k hk1 ih =>
      intro hk2
      obtain ⟨ih_even, ih_odd⟩ := ih (by omega)
      have hmul : (sgn * lineEval (ν u) (ν v) (ν (cycleWalkVert m u v k))) *
          (sgn * lineEval (ν u) (ν v) (ν (cycleWalkVert m u v (k + 1)))) < 0 := by
        have hstep := lineEval_cycleWalkVert_mul_lt_zero hs hD hk1 (by omega)
        calc
          (sgn * lineEval (ν u) (ν v) (ν (cycleWalkVert m u v k))) *
              (sgn * lineEval (ν u) (ν v) (ν (cycleWalkVert m u v (k + 1))))
            = (sgn * sgn) * (lineEval (ν u) (ν v) (ν (cycleWalkVert m u v k)) *
                lineEval (ν u) (ν v) (ν (cycleWalkVert m u v (k + 1)))) := by ring
          _ < 0 := by rw [hsgn_sq, one_mul]; exact hstep
      have hadj_k := cycleWalkVert_adj m u v k
      refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
      · obtain ⟨hlt, hpk_odd⟩ := ih_odd (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev))
        exact ⟨pos_of_mul_neg_of_neg hmul hlt,
          (adj_odd_iff_even_of_even heven hadj_k).mp hpk_odd⟩
      · obtain ⟨hgt, hpk_even⟩ := ih_even (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd))
        exact ⟨neg_of_mul_neg_of_pos hmul hgt,
          (adj_even_iff_odd_of_even heven hadj_k).mp hpk_even⟩
  refine ⟨sgn, hsgn_mem, fun w hw ↦ ?_⟩
  obtain ⟨k, hk1, hk2, rfl⟩ := exists_cycleWalkVert_eq hadj hw
  obtain ⟨hk_even, hk_odd⟩ := hind k hk1 hk2
  rcases Nat.even_or_odd k with hk | hk
  · obtain ⟨hgt, hp_ev⟩ := hk_even hk
    exact ⟨fun _ ↦ hgt, fun ho ↦ (Nat.not_odd_iff_even.mpr hp_ev ho).elim⟩
  · obtain ⟨hlt, hp_od⟩ := hk_odd hk
    exact ⟨fun hev ↦ (Nat.not_even_iff_odd.mpr hp_od hev).elim, fun _ ↦ hlt⟩

end HalfPlaneSeparation

/-! ### 3. Disjointness of Neighbor Edges and Splitters -/

section SplitterDisjointness

private lemma exists_other_neighbor {m : ℕ} {u v : Fin (m + 4)}
    (hadj : (cycleGraph (m + 4)).Adj u v) :
    ∃ u' : Fin (m + 4), (cycleGraph (m + 4)).Adj u u' ∧ u' ≠ v := by
  rcases cycleGraph_adj.mp hadj with huv | hvu
  · refine ⟨u + 1, cycleGraph_adj.mpr (Or.inr (add_sub_cancel_left u 1)), fun heq ↦ ?_⟩
    have hv : v = u - 1 := by rw [← huv, sub_sub_self]
    exact fin_add_one_ne_sub_one u (heq.trans hv)
  · refine ⟨u - 1, cycleGraph_adj.mpr (Or.inl (sub_sub_self u 1)), fun heq ↦ ?_⟩
    have hv : v = u + 1 := by rw [← hvu, add_sub_cancel]
    exact (fin_add_one_ne_sub_one u).symm (heq.trans hv)

private lemma disjoint_neighbor_segments_of_even {N : ℕ} {ν : Fin N → ℂ}
    {u v u' v' : Fin N} (hs : IsSplitter ν s(u, v)) (hD : IsStraightLineCycleDrawing N ν)
    (heven : Even N) (hN : 4 ≤ N) (hu : Even u.val)
    (hu' : (cycleGraph N).Adj u u') (hu'v : u' ≠ v)
    (hv' : (cycleGraph N).Adj v v') (hv'u : v' ≠ u) :
    Disjoint (edgeSegment ν s(u, u')) (edgeSegment ν s(v, v')) := by
  obtain ⟨sgn, _, hsep⟩ := hs.exists_sign_lineEval_pos_neg hD heven hN hu
  have hadj : (cycleGraph N).Adj u v := hs.mem_edgeSet
  have hv_odd : Odd v.val := (adj_even_iff_odd_of_even heven hadj).mp hu
  have hu'_odd : Odd u'.val := (adj_even_iff_odd_of_even heven hu').mp hu
  have hv'_even : Even v'.val := (adj_odd_iff_even_of_even heven hv').mp hv_odd
  have hu'_not : u' ∉ ({u, v} : Set (Fin N)) := by
    rintro (rfl | rfl) <;> [exact hu'.ne rfl; exact hu'v rfl]
  have hv'_not : v' ∉ ({u, v} : Set (Fin N)) := by
    rintro (rfl | rfl) <;> [exact hv'u rfl; exact hv'.ne rfl]
  have hneg : sgn * lineEval (ν u) (ν v) (ν u') < 0 := (hsep u' hu'_not).2 hu'_odd
  have hpos : 0 < sgn * lineEval (ν u) (ν v) (ν v') := (hsep v' hv'_not).1 hv'_even
  rw [Set.disjoint_left]
  intro z hzu hzv
  rw [edgeSegment_mk, segment_eq_image_lineMap] at hzu hzv
  obtain ⟨t₁, ht₁, rfl⟩ := hzu
  obtain ⟨t₂, ht₂, hzeq⟩ := hzv
  have hle0 : sgn * lineEval (ν u) (ν v) (AffineMap.lineMap (ν u) (ν u') t₁) =
      t₁ * (sgn * lineEval (ν u) (ν v) (ν u')) := by
    rw [lineEval_lineMap, lineEval_self_left]; ring
  have hge0 : sgn * lineEval (ν u) (ν v) (AffineMap.lineMap (ν v) (ν v') t₂) =
      t₂ * (sgn * lineEval (ν u) (ν v) (ν v')) := by
    rw [lineEval_lineMap, lineEval_self_right]; ring
  have hprod1 : t₁ * (sgn * lineEval (ν u) (ν v) (ν u')) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ht₁.1 hneg.le
  have hprod2 : 0 ≤ t₂ * (sgn * lineEval (ν u) (ν v) (ν v')) :=
    mul_nonneg ht₂.1 hpos.le
  have heq_val : t₁ * (sgn * lineEval (ν u) (ν v) (ν u')) =
      t₂ * (sgn * lineEval (ν u) (ν v) (ν v')) := by
    rw [← hle0, ← hge0, hzeq]
  have ht1_zero : t₁ = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hneg.ne
  have ht2_zero : t₂ = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hpos.ne'
  rw [ht1_zero, ht2_zero, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_zero] at hzeq
  exact hD.injective_vertex.ne hadj.ne hzeq.symm

/-- The two neighboring cycle edge segments attached to the opposite endpoints of a splitter
`s(u, v)` lie on opposite sides of `lineEval (ν u) (ν v)` and are therefore disjoint. -/
theorem IsSplitter.disjoint_neighbor_segments {N : ℕ} {ν : Fin N → ℂ}
    {u v u' v' : Fin N} (hs : IsSplitter ν s(u, v)) (hD : IsStraightLineCycleDrawing N ν)
    (heven : Even N) (hN : 4 ≤ N) (hu' : (cycleGraph N).Adj u u') (hu'v : u' ≠ v)
    (hv' : (cycleGraph N).Adj v v') (hv'u : v' ≠ u) :
    Disjoint (edgeSegment ν s(u, u')) (edgeSegment ν s(v, v')) := by
  rcases Nat.even_or_odd u.val with hu | hu
  · exact disjoint_neighbor_segments_of_even hs hD heven hN hu hu' hu'v hv' hv'u
  · have hv : Even v.val := (adj_odd_iff_even_of_even heven hs.mem_edgeSet).mp hu
    have hs' : IsSplitter ν s(v, u) := by rwa [Sym2.eq_swap]
    exact (disjoint_neighbor_segments_of_even hs' hD heven hN hv hv' hv'u hu' hu'v).symm

/-- No cycle edge sharing a corner with a splitter can itself be a splitter. -/
theorem IsSplitter.not_isSplitter_of_shared_corner {N : ℕ} {ν : Fin N → ℂ}
    {e₁ e₂ : Sym2 (Fin N)} (hs : IsSplitter ν e₁) (hD : IsStraightLineCycleDrawing N ν)
    (heven : Even N) (hN : 4 ≤ N) (he₂ : e₂ ∈ (cycleGraph N).edgeSet) (hne : e₂ ≠ e₁)
    (hshare : ∃ w : Fin N, w ∈ e₁ ∧ w ∈ e₂) :
    ¬ IsSplitter ν e₂ := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 4 := ⟨N - 4, by omega⟩
  obtain ⟨w, hw₁, hw₂⟩ := hshare
  obtain ⟨x, hx⟩ := Sym2.mem_iff_exists.mp hw₁
  obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hw₂
  subst hx; subst hy
  have hadj_wx : (cycleGraph (m + 4)).Adj w x := hs.mem_edgeSet
  have hadj_wy : (cycleGraph (m + 4)).Adj w y := he₂
  have hxy : y ≠ x := fun h ↦ hne (by rw [h])
  obtain ⟨x', hadj_xx', hx'w⟩ := exists_other_neighbor hadj_wx.symm
  have hdisj := hs.disjoint_neighbor_segments hD heven hN hadj_wy hxy hadj_xx' hx'w
  have he₃ : s(x, x') ∈ (cycleGraph (m + 4)).edgeSet := hadj_xx'
  have hne32 : s(x, x') ≠ s(w, y) := fun heq ↦ by
    have hx_mem : x ∈ s(w, y) := heq ▸ Sym2.mem_mk_left x x'
    rcases Sym2.mem_iff.mp hx_mem with hxw | hxy'
    · exact hadj_wx.ne hxw.symm
    · exact hxy hxy'.symm
  intro hs₂
  exact Set.not_disjoint_iff_nonempty_inter.mpr (hs₂.inter_nonempty he₃ hne32) hdisj

/-- Two distinct splitters in an even cycle (`4 ≤ N`) cannot share a corner. -/
theorem IsSplitter.disjoint_of_ne {N : ℕ} {ν : Fin N → ℂ} {e₁ e₂ : Sym2 (Fin N)}
    (hs₁ : IsSplitter ν e₁) (hs₂ : IsSplitter ν e₂) (hD : IsStraightLineCycleDrawing N ν)
    (heven : Even N) (hN : 4 ≤ N) (hne : e₁ ≠ e₂) :
    ∀ w : Fin N, ¬ (w ∈ e₁ ∧ w ∈ e₂) :=
  fun w hw ↦ hs₁.not_isSplitter_of_shared_corner hD heven hN hs₂.mem_edgeSet hne.symm ⟨w, hw⟩ hs₂

/-- Two distinct splitters in an even cycle (`4 ≤ N`) cross in their open segment interiors. -/
theorem IsSplitter.inter_openEdgeSegment_nonempty_of_ne {N : ℕ} {ν : Fin N → ℂ}
    {e₁ e₂ : Sym2 (Fin N)} (hs₁ : IsSplitter ν e₁) (hs₂ : IsSplitter ν e₂)
    (hD : IsStraightLineCycleDrawing N ν) (heven : Even N) (hN : 4 ≤ N) (hne : e₁ ≠ e₂) :
    (openEdgeSegment ν e₁ ∩ openEdgeSegment ν e₂).Nonempty := by
  obtain ⟨z, hz⟩ := hs₁.inter_nonempty hs₂.mem_edgeSet hne.symm
  exact ⟨z, hD.inter_edgeSegment_subset_open hs₁.mem_edgeSet hs₂.mem_edgeSet
    (hs₁.disjoint_of_ne hs₂ hD heven hN hne) hz⟩

end SplitterDisjointness

/-! ### 4. At Most Two Splitters for Even `N` -/

section AtMostTwoSplitters

private lemma exists_sign_cross2D_pos_of_splitters {N : ℕ} {ν : Fin N → ℂ}
    (hD : IsStraightLineCycleDrawing N ν) (heven : Even N) (hN : 4 ≤ N)
    {u₁ v₁ : Fin N} (hs₁ : IsSplitter ν s(u₁, v₁)) (hu₁ : Even u₁.val) :
    ∃ sgn : ℝ, ∀ u' v' : Fin N, s(u₁, v₁) ≠ s(u', v') → Even u'.val → Odd v'.val →
      IsSplitter ν s(u', v') → 0 < sgn * cross2D (ν v₁ - ν u₁) (ν u' - ν v') := by
  obtain ⟨sgn, _, hsep⟩ := hs₁.exists_sign_lineEval_pos_neg hD heven hN hu₁
  refine ⟨sgn, fun u' v' hne' hu' hv' hs' ↦ ?_⟩
  have hdisj := hs₁.disjoint_of_ne hs' hD heven hN hne'
  have hu'_not : u' ∉ ({u₁, v₁} : Set (Fin N)) := by
    rintro (rfl | rfl)
    · exact hdisj u' ⟨Sym2.mem_mk_left u' v₁, Sym2.mem_mk_left u' v'⟩
    · exact hdisj u' ⟨Sym2.mem_mk_right u₁ u', Sym2.mem_mk_left u' v'⟩
  have hv'_not : v' ∉ ({u₁, v₁} : Set (Fin N)) := by
    rintro (rfl | rfl)
    · exact hdisj v' ⟨Sym2.mem_mk_left v' v₁, Sym2.mem_mk_right u' v'⟩
    · exact hdisj v' ⟨Sym2.mem_mk_right u₁ v', Sym2.mem_mk_right u' v'⟩
  have h1 : 0 < sgn * lineEval (ν u₁) (ν v₁) (ν u') := (hsep u' hu'_not).1 hu'
  have h2 : sgn * lineEval (ν u₁) (ν v₁) (ν v') < 0 := (hsep v' hv'_not).2 hv'
  rw [← lineEval_sub (ν u₁) (ν v₁) (ν u') (ν v')]
  linarith

private lemma false_of_three_splitters {N : ℕ} {ν : Fin N → ℂ}
    (hD : IsStraightLineCycleDrawing N ν) (heven : Even N) (hN : 4 ≤ N)
    {e₁ e₂ e₃ : Sym2 (Fin N)} (hs₁ : IsSplitter ν e₁) (hs₂ : IsSplitter ν e₂)
    (hs₃ : IsSplitter ν e₃) (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) : False := by
  obtain ⟨u₁, v₁, rfl, _, hu₁, hv₁⟩ := exists_even_odd_of_mem_edgeSet heven hs₁.mem_edgeSet
  obtain ⟨u₂, v₂, rfl, _, hu₂, hv₂⟩ := exists_even_odd_of_mem_edgeSet heven hs₂.mem_edgeSet
  obtain ⟨u₃, v₃, rfl, _, hu₃, hv₃⟩ := exists_even_odd_of_mem_edgeSet heven hs₃.mem_edgeSet
  obtain ⟨s₁, hs₁_pos⟩ := exists_sign_cross2D_pos_of_splitters hD heven hN hs₁ hu₁
  obtain ⟨s₂, hs₂_pos⟩ := exists_sign_cross2D_pos_of_splitters hD heven hN hs₂ hu₂
  obtain ⟨s₃, hs₃_pos⟩ := exists_sign_cross2D_pos_of_splitters hD heven hN hs₃ hu₃
  let w₁ : ℂ := ν u₁ - ν v₁
  let w₂ : ℂ := ν u₂ - ν v₂
  let w₃ : ℂ := ν u₃ - ν v₃
  let α₁ : ℂ → ℝ := fun z ↦ s₁ * cross2D (ν v₁ - ν u₁) z
  let α₂ : ℂ → ℝ := fun z ↦ s₂ * cross2D (ν v₂ - ν u₂) z
  let α₃ : ℂ → ℝ := fun z ↦ s₃ * cross2D (ν v₃ - ν u₃) z
  have h12_pos : 0 < α₁ w₂ := hs₁_pos u₂ v₂ h12 hu₂ hv₂ hs₂
  have h13_pos : 0 < α₁ w₃ := hs₁_pos u₃ v₃ h13 hu₃ hv₃ hs₃
  have h21_pos : 0 < α₂ w₁ := hs₂_pos u₁ v₁ h12.symm hu₁ hv₁ hs₁
  have h23_pos : 0 < α₂ w₃ := hs₂_pos u₃ v₃ h23 hu₃ hv₃ hs₃
  have h31_pos : 0 < α₃ w₁ := hs₃_pos u₁ v₁ h13.symm hu₁ hv₁ hs₁
  have h32_pos : 0 < α₃ w₂ := hs₃_pos u₂ v₂ h23.symm hu₂ hv₂ hs₂
  have h11_zero : α₁ w₁ = 0 := by
    have hneg : ν v₁ - ν u₁ = -w₁ := by simp only [w₁]; ring
    simp only [α₁, hneg, cross2D_neg_left, cross2D_self, neg_zero, mul_zero]
  have h22_zero : α₂ w₂ = 0 := by
    have hneg : ν v₂ - ν u₂ = -w₂ := by simp only [w₂]; ring
    simp only [α₂, hneg, cross2D_neg_left, cross2D_self, neg_zero, mul_zero]
  have h33_zero : α₃ w₃ = 0 := by
    have hneg : ν v₃ - ν u₃ = -w₃ := by simp only [w₃]; ring
    simp only [α₃, hneg, cross2D_neg_left, cross2D_self, neg_zero, mul_zero]
  have hcross12 : cross2D w₁ w₂ ≠ 0 := by
    intro h0
    have hneg : ν v₁ - ν u₁ = -w₁ := by simp only [w₁]; ring
    have hzero : α₁ w₂ = 0 := by
      simp only [α₁, hneg, cross2D_neg_left, h0, neg_zero, mul_zero]
    linarith
  let c₁ : ℝ := cross2D w₃ w₂ / cross2D w₁ w₂
  let c₂ : ℝ := cross2D w₁ w₃ / cross2D w₁ w₂
  have hw₃_comb : w₃ = c₁ • w₁ + c₂ • w₂ := cross2D_linear_comb hcross12
  have hlin : ∀ (s : ℝ) (r : ℂ),
      s * cross2D r (c₁ • w₁ + c₂ • w₂) = c₁ * (s * cross2D r w₁) + c₂ * (s * cross2D r w₂) := by
    intro s r
    rw [cross2D_add_right, cross2D_smul_right, cross2D_smul_right]
    ring
  have hc1_pos : 0 < c₁ := by
    have hval := congrArg α₂ hw₃_comb
    change α₂ w₃ = s₂ * cross2D (ν v₂ - ν u₂) (c₁ • w₁ + c₂ • w₂) at hval
    rw [hlin] at hval
    change α₂ w₃ = c₁ * α₂ w₁ + c₂ * α₂ w₂ at hval
    rw [h22_zero, mul_zero, add_zero] at hval
    nlinarith
  have hc2_pos : 0 < c₂ := by
    have hval := congrArg α₁ hw₃_comb
    change α₁ w₃ = s₁ * cross2D (ν v₁ - ν u₁) (c₁ • w₁ + c₂ • w₂) at hval
    rw [hlin] at hval
    change α₁ w₃ = c₁ * α₁ w₁ + c₂ * α₁ w₂ at hval
    rw [h11_zero, mul_zero, zero_add] at hval
    nlinarith
  have hcontra : α₃ w₃ = c₁ * α₃ w₁ + c₂ * α₃ w₂ := by
    have hval := congrArg α₃ hw₃_comb
    change α₃ w₃ = s₃ * cross2D (ν v₃ - ν u₃) (c₁ • w₁ + c₂ • w₂) at hval
    rwa [hlin] at hval
  nlinarith

/-- **At most two splitters for even `N`**: any straight-line drawing of `cycleGraph N` with
`Even N` and `4 ≤ N` has at most `2` splitter edges. -/
theorem ncard_splitters_le_two_of_even {N : ℕ} {ν : Fin N → ℂ}
    (hD : IsStraightLineCycleDrawing N ν) (heven : Even N) (hN : 4 ≤ N) :
    {e ∈ (cycleGraph N).edgeSet | IsSplitter ν e}.ncard ≤ 2 := by
  by_contra hgt
  let S : Set (Sym2 (Fin N)) := {e ∈ (cycleGraph N).edgeSet | IsSplitter ν e}
  have hS_fin : S.Finite := Set.toFinite _
  have h2lt : 2 < S.ncard := Nat.lt_of_not_le hgt
  obtain ⟨e₁, he₁⟩ := (Set.ncard_pos hS_fin).mp (by omega : 0 < S.ncard)
  have hrem := Set.ncard_sdiff_singleton_add_one he₁ hS_fin
  obtain ⟨e₂, he₂, e₃, he₃, h23⟩ :=
    (Set.one_lt_ncard hS_fin.sdiff).mp (by omega : 1 < (S \ {e₁}).ncard)
  have h12 : e₁ ≠ e₂ := fun h ↦ he₂.2 (h.symm ▸ rfl)
  have h13 : e₁ ≠ e₃ := fun h ↦ he₃.2 (h.symm ▸ rfl)
  exact false_of_three_splitters hD heven hN he₁.2 he₂.1.2 he₃.1.2 h12 h13 h23

end AtMostTwoSplitters

/-! ### 5. Even-`N` Intersection and Enclosed Region Upper Bounds -/

section EvenUpperBounds

/-- **Even-`N` intersection pair bound**: in any straight-line drawing of `cycleGraph N` with
`Even N` and `4 ≤ N`, `2 * (intersectingEdgePairs N ν).ncard ≤ N * (N - 2) + 2`. -/
theorem ncard_intersectingEdgePairs_le_of_even {N : ℕ} {ν : Fin N → ℂ}
    (hD : IsStraightLineCycleDrawing N ν) (heven : Even N) (hN : 4 ≤ N) :
    2 * (intersectingEdgePairs N ν).ncard ≤ N * (N - 2) + 2 := by
  classical
  have h2 := twice_ncard_intersectingEdgePairs N ν
  let E_fin := (cycleGraph N).edgeFinset
  let g : Sym2 (Fin N) → ℕ := fun e ↦
    {e' ∈ (cycleGraph N).edgeSet |
      e' ≠ e ∧ (edgeSegment ν e ∩ edgeSegment ν e').Nonempty}.ncard
  let S_fin := E_fin.filter (IsSplitter ν)
  let N_fin := E_fin.filter (fun e ↦ ¬ IsSplitter ν e)
  have hsplit : ∑ e ∈ E_fin, g e = ∑ e ∈ S_fin, g e + ∑ e ∈ N_fin, g e :=
    (Finset.sum_filter_add_sum_filter_not E_fin (IsSplitter ν) g).symm
  have hE_card : E_fin.card = N := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset, ncard_edgeSet_cycleGraph hD.three_le]
  have hS_set : (S_fin : Set (Sym2 (Fin N))) = {e ∈ (cycleGraph N).edgeSet | IsSplitter ν e} := by
    ext e
    simp [S_fin, E_fin]
  have hS_le : S_fin.card ≤ 2 := by
    rw [← Set.ncard_coe_finset, hS_set]
    exact ncard_splitters_le_two_of_even hD heven hN
  have hcard_sum : S_fin.card + N_fin.card = N := by
    simpa [S_fin, N_fin, hE_card] using
      Finset.sum_filter_add_sum_filter_not E_fin (IsSplitter ν) (fun _ ↦ (1 : ℕ))
  have hsum_S : ∑ e ∈ S_fin, g e ≤ S_fin.card * (N - 1) := by
    calc
      ∑ e ∈ S_fin, g e ≤ ∑ _e ∈ S_fin, (N - 1) :=
          Finset.sum_le_sum fun e he ↦
            ncard_edgeSet_inter_le hD.three_le ν (mem_edgeFinset.mp (Finset.mem_filter.mp he).1)
      _ = S_fin.card * (N - 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hsum_N : ∑ e ∈ N_fin, g e ≤ N_fin.card * (N - 2) := by
    calc
      ∑ e ∈ N_fin, g e ≤ ∑ _e ∈ N_fin, (N - 2) :=
          Finset.sum_le_sum fun e he ↦ by
            obtain ⟨heE, hns⟩ := Finset.mem_filter.mp he
            exact ncard_edgeSet_inter_le_of_not_isSplitter hD.three_le (mem_edgeFinset.mp heE) hns
      _ = N_fin.card * (N - 2) := by rw [Finset.sum_const, smul_eq_mul]
  have hN_sub : N - 1 = (N - 2) + 1 := by omega
  have halg : S_fin.card * (N - 1) + N_fin.card * (N - 2) =
      (S_fin.card + N_fin.card) * (N - 2) + S_fin.card := by
    rw [hN_sub]
    ring
  rw [h2, hsplit]
  rw [hcard_sum] at halg
  omega

/-- **Even-`N` enclosed region upper bound (in `ℕ`)**: every straight-line drawing of
`cycleGraph N` with `Even N` and `4 ≤ N` encloses at most `N ^ 2 / 2 - 2 * N + 2` regions. -/
theorem enclosedRegionCount_le_of_even {N : ℕ} {ν : Fin N → ℂ}
    (hD : IsStraightLineCycleDrawing N ν) (heven : Even N) (hN : 4 ≤ N) :
    enclosedRegionCount (cycleGraph N) ν (straightLineArc ν) ≤ N ^ 2 / 2 - 2 * N + 2 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, N = 2 * k := even_iff_two_dvd.mp heven
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
  have hadd := hD.enclosedRegionCount_add_le_intersectingEdgePairs
  have hinter := ncard_intersectingEdgePairs_le_of_even hD heven hN
  have hinter' : 2 * (intersectingEdgePairs (2 * (m + 2)) ν).ncard ≤
      2 * (2 * m ^ 2 + 6 * m + 5) := by
    have hmul : (2 * (m + 2)) * (2 * (m + 2) - 2) + 2 = 2 * (2 * m ^ 2 + 6 * m + 5) := by
      have hsub : 2 * (m + 2) - 2 = 2 * m + 2 := by omega
      rw [hsub]
      ring
    linarith
  have hle_pairs : (intersectingEdgePairs (2 * (m + 2)) ν).ncard ≤ 2 * m ^ 2 + 6 * m + 5 := by
    omega
  have hpow : (2 * (m + 2)) ^ 2 / 2 = 2 * (m + 2) ^ 2 := by
    rw [show (2 * (m + 2)) ^ 2 = 2 * (2 * (m + 2) ^ 2) by ring,
      Nat.mul_div_cancel_left _ (by omega)]
  have hsub : 2 * (m + 2) ^ 2 - 2 * (2 * (m + 2)) = 2 * m ^ 2 + 4 * m := by
    have h1 : 2 * (m + 2) ^ 2 = (2 * m ^ 2 + 4 * m) + 2 * (2 * (m + 2)) := by ring
    omega
  rw [hpow, hsub]
  omega

/-- **Even-`N` enclosed region upper bound (in `ℝ`)**: for any straight-line drawing of
`cycleGraph N` with `Even N` and `4 ≤ N`,
`(F : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ) ^ 2 - 2 * (N : ℝ) + 2`. -/
theorem cast_enclosedRegionCount_le_of_even {N : ℕ} {ν : Fin N → ℂ}
    (hD : IsStraightLineCycleDrawing N ν) (heven : Even N) (hN : 4 ≤ N) :
    (enclosedRegionCount (cycleGraph N) ν (straightLineArc ν) : ℝ) ≤
      (1 / 2 : ℝ) * (N : ℝ) ^ 2 - 2 * (N : ℝ) + 2 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, N = 2 * k := even_iff_two_dvd.mp heven
  have hk2 : 2 ≤ k := by omega
  have hnat := enclosedRegionCount_le_of_even hD heven hN
  have hpow : (2 * k) ^ 2 / 2 = 2 * k ^ 2 := by
    rw [show (2 * k) ^ 2 = 2 * (2 * k ^ 2) by ring, Nat.mul_div_cancel_left _ (by omega)]
  rw [hpow] at hnat
  have h4k : 2 * (2 * k) ≤ 2 * k ^ 2 := by nlinarith
  have hnat' : enclosedRegionCount (cycleGraph (2 * k)) ν (straightLineArc ν) + 2 * (2 * k) ≤
      2 * k ^ 2 + 2 := by
    omega
  have hreal : (enclosedRegionCount (cycleGraph (2 * k)) ν (straightLineArc ν) : ℝ) +
      ((2 * (2 * k) : ℕ) : ℝ) ≤ ((2 * k ^ 2 + 2 : ℕ) : ℝ) := by
    exact_mod_cast hnat'
  push_cast at hreal ⊢
  linarith

/-- For even `N` with `4 ≤ N`, the maximal enclosed region count satisfies
`maxCycleRegions N ≤ N ^ 2 / 2 - 2 * N + 2`. -/
theorem maxCycleRegions_le_of_even {N : ℕ} (heven : Even N) (hN : 4 ≤ N) :
    maxCycleRegions N ≤ N ^ 2 / 2 - 2 * N + 2 :=
  maxCycleRegions_le_of_forall (by omega) fun _ hD ↦
    enclosedRegionCount_le_of_even hD heven hN

end EvenUpperBounds

end Papers.arxiv_2208_02324

end
