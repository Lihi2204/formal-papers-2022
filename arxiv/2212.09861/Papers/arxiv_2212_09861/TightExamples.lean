module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebekah Herrman, Stephen G. Z. Smith,
   "Extending Grundy domination to $k$-Grundy domination", arXiv:2212.09861,
   https://arxiv.org/abs/2212.09861. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.KGrundy
public import Papers.arxiv_2212_09861.CyclesComplete
public import Papers.arxiv_2212_09861.DegreeBounds

/-!
# Tightness Examples for the Minimum-Degree $k$-$L$-Grundy Domination Bound

Formalization of the Section 2 tightness examples and minimum-degree necessity/sufficiency
analysis from *Extending Grundy domination to $k$-Grundy domination* (`arXiv:2212.09861`).

## Main declarations

- **Complete-graph tightness**: `kLGrundyDominationNumber_top_eq_card_sub_minDegree_add`,
  `kLGrundyDominationNumber_top_fin_eq_card_sub_minDegree_add`, and
  `kLGrundyDominationNumber_top_fin_eq_add_one`.
- **14-vertex example (Figure 1)**: `tightExampleFig1`, `tightExampleFig1_minDegree`,
  `isKLGrundySeq_two_tightExampleFig1`, `tightExampleFig1_kLGrundyDominationNumber`, and
  `tightExampleFig1_tight`.
- **General height-$h$ binary-tree-pair family**: `tightTreePairGraph`, `tightTreePairGraph_card`,
  `tightTreePairGraph_degree_root`, `tightTreePairGraph_degree_internal`,
  `tightTreePairGraph_degree_leaf`, `tightTreePairGraph_minDegree`, `tightTreePairSeq`,
  `tightTreePairSeq_nodup`, `tightTreePairSeq_length`, `isKLGrundySeq_two_tightTreePairSeq`,
  `tightTreePairGraph_kLGrundyDominationNumber`, `tightTreePairGraph_tight`, and
  `tightTreePairGraph_three_iso_tightExampleFig1`.
- **Necessity vs. sufficiency of $\delta(G) = k$**: `thm_degreeL_necessary_delta_eq_k`,
  `minDegreeEqNotTightGraph`, `minDegreeEqNotTightGraph_minDegree`,
  `minDegreeEqNotTightGraph_kLGrundyDominationNumber_lt_card`,
  `minDegreeEqNotTightGraph_two_kLGrundyDominationNumber`, and
  `minDegree_eq_k_not_sufficient`.

## Source correspondence

Formalizes Section 2 of `Main.tex` (complete-graph tightness remark, the height $h \ge 3$
binary-tree-pair construction, Figure 1, and the necessity/sufficiency remark on $\delta = k$)
under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2212_09861

/-! ### 1. Complete-Graph Tightness -/

section CompleteGraphTightness

/-- For any finite vertex type `V` with `1 ≤ k < Fintype.card V`, the complete graph `⊤` achieves
equality in the minimum-degree bound for $\gamma_{\mathrm{gr}}^{L, k}$:
$\gamma_{\mathrm{gr}}^{L, k}(K_V) = |V| - \delta(K_V) + k$. -/
theorem kLGrundyDominationNumber_top_eq_card_sub_minDegree_add {V : Type*} [Fintype V]
    [DecidableEq V] {k : ℕ} (hk : 1 ≤ k) (hkV : k < Fintype.card V) :
    (⊤ : SimpleGraph V).kLGrundyDominationNumber k =
      Fintype.card V - (⊤ : SimpleGraph V).minDegree + k := by
  have hk_card : k < Nat.card V := by simpa [Nat.card_eq_fintype_card] using hkV
  rw [kLGrundyDominationNumber_top hk hk_card, SimpleGraph.minDegree_top]
  omega

/-- Complete-graph tightness on `Fin n` for $1 \le k < n$:
$\gamma_{\mathrm{gr}}^{L, k}(K_n) = |V(K_n)| - \delta(K_n) + k$. -/
theorem kLGrundyDominationNumber_top_fin_eq_card_sub_minDegree_add {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k < n) :
    (⊤ : SimpleGraph (Fin n)).kLGrundyDominationNumber k =
      Fintype.card (Fin n) - (⊤ : SimpleGraph (Fin n)).minDegree + k :=
  kLGrundyDominationNumber_top_eq_card_sub_minDegree_add hk (by simpa [Fintype.card_fin] using hkn)

/-- Complete-graph evaluation on `Fin n` for $1 \le k < n$:
$\gamma_{\mathrm{gr}}^{L, k}(K_n) = k + 1$. -/
theorem kLGrundyDominationNumber_top_fin_eq_add_one {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (⊤ : SimpleGraph (Fin n)).kLGrundyDominationNumber k = k + 1 :=
  kLGrundyDominationNumber_top hk (by simpa [Nat.card_fin] using hkn)

end CompleteGraphTightness

/-! ### 2. Figure 1: The 14-Vertex Tight Example -/

section Fig1Example

private lemma isKLGrundySeq_of_fin_witness {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {S : List V} (hnd : S.Nodup) (w : Fin S.length → V)
    (hmem : ∀ i : Fin S.length, S[i] = w i ∨ G.Adj S[i] (w i))
    (hcnt : ∀ i : Fin S.length,
      (Finset.univ.filter fun j : Fin S.length ↦ j < i ∧ G.Adj S[j] (w i)).card < k) :
    G.IsKLGrundySeq k S := by
  classical
  rw [SimpleGraph.isKLGrundySeq_iff]
  refine ⟨hnd, fun i ↦ ⟨w i, (SimpleGraph.mem_kLGrundyFootprint_iff G k S i (w i)).mpr ⟨?_, ?_⟩⟩⟩
  · rcases hmem i with heq | hadj
    · rw [← heq]; exact G.self_mem_closedNeighborSet S[i]
    · exact G.neighborSet_subset_closedNeighborSet S[i] hadj
  · have heq : ({j : Fin S.length | j < i ∧ w i ∈ G.neighborSet S[j]} : Set (Fin S.length)) =
        ↑(Finset.univ.filter fun j : Fin S.length ↦ j < i ∧ G.Adj S[j] (w i)) := by
      ext j; simp [SimpleGraph.mem_neighborSet]
    rw [heq, Set.ncard_coe_finset]
    exact hcnt i

/-- The 14-vertex graph of Figure 1 (`A = 0, ..., N = 13`): two height-3 complete binary trees
(roots `0` and `13`) whose leaves `{3, 4, 5, 6}` and `{7, 8, 9, 10}` are joined in an 8-cycle. -/
def tightExampleFig1 : SimpleGraph (Fin 14) where
  Adj u v := (min u.1 v.1, max u.1 v.1) ∈
    ([(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6),
      (3, 9), (3, 10), (4, 7), (4, 9), (5, 8), (5, 10), (6, 7), (6, 8),
      (7, 11), (8, 11), (9, 12), (10, 12), (11, 13), (12, 13)] : List (ℕ × ℕ))
  symm := ⟨fun u v h ↦ by simpa only [min_comm u.1 v.1, max_comm u.1 v.1] using h⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

instance : DecidableRel tightExampleFig1.Adj := fun u v ↦
  inferInstanceAs (Decidable ((min u.1 v.1, max u.1 v.1) ∈
    ([(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6),
      (3, 9), (3, 10), (4, 7), (4, 9), (5, 8), (5, 10), (6, 7), (6, 8),
      (7, 11), (8, 11), (9, 12), (10, 12), (11, 13), (12, 13)] : List (ℕ × ℕ))))

@[simp, grind =]
lemma tightExampleFig1_adj (u v : Fin 14) :
    tightExampleFig1.Adj u v ↔ (min u.1 v.1, max u.1 v.1) ∈
      ([(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6),
        (3, 9), (3, 10), (4, 7), (4, 9), (5, 8), (5, 10), (6, 7), (6, 8),
        (7, 11), (8, 11), (9, 12), (10, 12), (11, 13), (12, 13)] : List (ℕ × ℕ)) := Iff.rfl

/-- The 14-vertex graph `tightExampleFig1` has minimum degree `2`. -/
theorem tightExampleFig1_minDegree : tightExampleFig1.minDegree = 2 := by decide

/-- The red-green-unfilled vertex sequence `[3, 4, 5, 6, 7, 8, 9, 10, 0, 13, 1, 2, 11, 12]`
is a valid $2$-$L$-sequence of `tightExampleFig1`. -/
theorem isKLGrundySeq_two_tightExampleFig1 :
    tightExampleFig1.IsKLGrundySeq 2 [3, 4, 5, 6, 7, 8, 9, 10, 0, 13, 1, 2, 11, 12] := by
  let W : List (Fin 14) := [1, 1, 2, 2, 11, 11, 12, 12, 0, 13, 0, 0, 13, 13]
  exact isKLGrundySeq_of_fin_witness tightExampleFig1 (by decide)
    (fun i ↦ W.getD i.1 0) (by decide) (by decide)

/-- The 14-vertex graph `tightExampleFig1` satisfies $\gamma_{\mathrm{gr}}^{L, 2}(G) = 14$. -/
theorem tightExampleFig1_kLGrundyDominationNumber :
    tightExampleFig1.kLGrundyDominationNumber 2 = 14 := by
  refine le_antisymm ?_ ?_
  · simpa [Fintype.card_fin] using tightExampleFig1.kLGrundyDominationNumber_le_card 2
  · simpa using isKLGrundySeq_two_tightExampleFig1.length_le_kLGrundyDominationNumber

/-- Equality holds in the minimum-degree upper bound for `tightExampleFig1` at $k = 2$. -/
theorem tightExampleFig1_tight :
    tightExampleFig1.kLGrundyDominationNumber 2 =
      Fintype.card (Fin 14) - tightExampleFig1.minDegree + 2 := by
  rw [tightExampleFig1_kLGrundyDominationNumber, tightExampleFig1_minDegree, Fintype.card_fin]

end Fig1Example

/-! ### 3. General Height-$h$ Binary-Tree-Pair Family -/

section TightTreePair

/-- The height-`h` complete-binary-tree pair graph on `Bool × (Σ l : Fin h, Fin (2 ^ l.1))`.
Each tree `t : Bool` connects `(t, l, i)` to `(t, l + 1, 2 * i)` and `(t, l + 1, 2 * i + 1)`, and
the leaves at level `h - 1` form a single $2^h$-cycle alternating between `false` and `true` via
`(false, h - 1, i) ~ (true, h - 1, i)` and `(true, h - 1, (i + 1) % 2 ^ (h - 1))`. -/
def tightTreePairGraph (h : ℕ) : SimpleGraph (Bool × (Σ l : Fin h, Fin (2 ^ l.1))) where
  Adj u v :=
    (u.1 = v.1 ∧ u.2.1.1 + 1 = v.2.1.1 ∧
      (v.2.2.1 = 2 * u.2.2.1 ∨ v.2.2.1 = 2 * u.2.2.1 + 1)) ∨
    (v.1 = u.1 ∧ v.2.1.1 + 1 = u.2.1.1 ∧
      (u.2.2.1 = 2 * v.2.2.1 ∨ u.2.2.1 = 2 * v.2.2.1 + 1)) ∨
    (u.1 = false ∧ v.1 = true ∧ u.2.1.1 = h - 1 ∧ v.2.1.1 = h - 1 ∧
      (v.2.2.1 = u.2.2.1 ∨ v.2.2.1 = (u.2.2.1 + 1) % 2 ^ (h - 1))) ∨
    (v.1 = false ∧ u.1 = true ∧ v.2.1.1 = h - 1 ∧ u.2.1.1 = h - 1 ∧
      (u.2.2.1 = v.2.2.1 ∨ u.2.2.1 = (v.2.2.1 + 1) % 2 ^ (h - 1)))
  symm := ⟨fun u v huv ↦ by tauto⟩
  loopless := ⟨fun u hu ↦ by
    rcases hu with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · omega
    · omega
    · exact Bool.false_ne_true (h1.symm.trans h2)
    · exact Bool.false_ne_true (h1.symm.trans h2)⟩

instance (h : ℕ) : DecidableRel (tightTreePairGraph h).Adj := fun u v ↦
  inferInstanceAs (Decidable (
    (u.1 = v.1 ∧ u.2.1.1 + 1 = v.2.1.1 ∧
      (v.2.2.1 = 2 * u.2.2.1 ∨ v.2.2.1 = 2 * u.2.2.1 + 1)) ∨
    (v.1 = u.1 ∧ v.2.1.1 + 1 = u.2.1.1 ∧
      (u.2.2.1 = 2 * v.2.2.1 ∨ u.2.2.1 = 2 * v.2.2.1 + 1)) ∨
    (u.1 = false ∧ v.1 = true ∧ u.2.1.1 = h - 1 ∧ v.2.1.1 = h - 1 ∧
      (v.2.2.1 = u.2.2.1 ∨ v.2.2.1 = (u.2.2.1 + 1) % 2 ^ (h - 1))) ∨
    (v.1 = false ∧ u.1 = true ∧ v.2.1.1 = h - 1 ∧ u.2.1.1 = h - 1 ∧
      (u.2.2.1 = v.2.2.1 ∨ u.2.2.1 = (v.2.2.1 + 1) % 2 ^ (h - 1)))))

@[simp, grind =]
lemma tightTreePairGraph_adj {h : ℕ} (u v : Bool × (Σ l : Fin h, Fin (2 ^ l.1))) :
    (tightTreePairGraph h).Adj u v ↔
      (u.1 = v.1 ∧ u.2.1.1 + 1 = v.2.1.1 ∧
        (v.2.2.1 = 2 * u.2.2.1 ∨ v.2.2.1 = 2 * u.2.2.1 + 1)) ∨
      (v.1 = u.1 ∧ v.2.1.1 + 1 = u.2.1.1 ∧
        (u.2.2.1 = 2 * v.2.2.1 ∨ u.2.2.1 = 2 * v.2.2.1 + 1)) ∨
      (u.1 = false ∧ v.1 = true ∧ u.2.1.1 = h - 1 ∧ v.2.1.1 = h - 1 ∧
        (v.2.2.1 = u.2.2.1 ∨ v.2.2.1 = (u.2.2.1 + 1) % 2 ^ (h - 1))) ∨
      (v.1 = false ∧ u.1 = true ∧ v.2.1.1 = h - 1 ∧ u.2.1.1 = h - 1 ∧
        (u.2.2.1 = v.2.2.1 ∨ u.2.2.1 = (v.2.2.1 + 1) % 2 ^ (h - 1))) := Iff.rfl

/-- Number of vertices in `tightTreePairGraph h`: $2(2^h - 1)$. -/
theorem tightTreePairGraph_card (h : ℕ) :
    Fintype.card (Bool × (Σ l : Fin h, Fin (2 ^ l.1))) = 2 * (2 ^ h - 1) := by
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma]
  have hsum : ∀ n : ℕ, (∑ l : Fin n, 2 ^ l.1) = 2 ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ']
      omega
  simp [hsum]

private lemma treePairVertex_ext {h : ℕ} {u v : Bool × (Σ l : Fin h, Fin (2 ^ l.1))}
    (ht : u.1 = v.1) (hl : u.2.1.1 = v.2.1.1) (hi : u.2.2.1 = v.2.2.1) : u = v := by
  rcases u with ⟨t₁, ⟨l₁, i₁⟩⟩
  rcases v with ⟨t₂, ⟨l₂, i₂⟩⟩
  dsimp at ht hl hi
  subst ht
  obtain rfl : l₁ = l₂ := Fin.ext hl
  congr 2
  exact Fin.ext hi

private lemma div_two_lt_pow_pred {l i : ℕ} (hl : 0 < l) (hi : i < 2 ^ l) :
    i / 2 < 2 ^ (l - 1) := by
  have hpow : 2 ^ l = 2 * 2 ^ (l - 1) := by
    conv_lhs => rw [show l = (l - 1) + 1 by omega, Nat.pow_succ']
  exact Nat.div_lt_of_lt_mul (hpow ▸ hi)

private lemma two_mul_lt_pow_succ {l i : ℕ} (hi : i < 2 ^ l) : 2 * i < 2 ^ (l + 1) := by
  rw [Nat.pow_succ']; omega

private lemma two_mul_add_one_lt_pow_succ {l i : ℕ} (hi : i < 2 ^ l) :
    2 * i + 1 < 2 ^ (l + 1) := by
  rw [Nat.pow_succ']; omega

private lemma succ_mod_eq_iff_eq_pred_mod {a b L : ℕ} (hL : 2 ≤ L) (ha : a < L) (hb : b < L) :
    a = (b + 1) % L ↔ b = (a + L - 1) % L := by
  by_cases hb1 : b + 1 < L
  · rw [Nat.mod_eq_of_lt hb1]
    by_cases ha0 : a = 0
    · subst ha0; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · have ha_lt : a + L - 1 = L + (a - 1) := by omega
      rw [ha_lt, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
  · have hb_eq : b + 1 = L := by omega
    rw [hb_eq, Nat.mod_self]
    by_cases ha0 : a = 0
    · subst ha0; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · have ha_lt : a + L - 1 = L + (a - 1) := by omega
      rw [ha_lt, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega

private lemma tightTreePairGraph_neighborFinset_root {h : ℕ} (hh : 3 ≤ h)
    {u : Bool × (Σ l : Fin h, Fin (2 ^ l.1))} (hu : u.2.1.1 = 0) :
    (tightTreePairGraph h).neighborFinset u =
      {(u.1, ⟨⟨1, by omega⟩, ⟨0, by simp⟩⟩), (u.1, ⟨⟨1, by omega⟩, ⟨1, by simp⟩⟩)} := by
  have hu_idx : u.2.2.1 = 0 := by
    have hlt : u.2.2.1 < 1 := lt_of_lt_of_eq u.2.2.2 (by rw [hu, pow_zero])
    omega
  ext v
  simp only [SimpleGraph.mem_neighborFinset, tightTreePairGraph_adj, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun h_adj ↦ ?_, fun hv ↦ ?_⟩
  · rcases h_adj with ⟨ht, hl, hi⟩ | ⟨_, hl, _⟩ | ⟨_, _, hl, _⟩ | ⟨_, _, _, hl, _⟩
    · have hl1 : v.2.1.1 = 1 := by omega
      rcases hi with hi0 | hi1
      · exact Or.inl (treePairVertex_ext ht.symm hl1 (by dsimp; omega))
      · exact Or.inr (treePairVertex_ext ht.symm hl1 (by dsimp; omega))
    · omega
    · omega
    · omega
  · rcases hv with rfl | rfl <;> exact Or.inl ⟨rfl, by simp [hu], by simp [hu_idx]⟩

/-- For $h \ge 3$, every root (`level = 0`) of `tightTreePairGraph h` has degree `2`. -/
theorem tightTreePairGraph_degree_root {h : ℕ} (hh : 3 ≤ h)
    (u : Bool × (Σ l : Fin h, Fin (2 ^ l.1))) (hu : u.2.1.1 = 0) :
    (tightTreePairGraph h).degree u = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, tightTreePairGraph_neighborFinset_root hh hu]
  refine Finset.card_pair ?_
  intro h_eq
  have hval := congrArg (fun x : Bool × (Σ l : Fin h, Fin (2 ^ l.1)) ↦ x.2.2.1) h_eq
  simp at hval

private lemma tightTreePairGraph_neighborFinset_internal {h : ℕ} (hh : 3 ≤ h)
    {u : Bool × (Σ l : Fin h, Fin (2 ^ l.1))} (hpos : 0 < u.2.1.1) (hlt : u.2.1.1 < h - 1) :
    (tightTreePairGraph h).neighborFinset u =
      {(u.1, ⟨⟨u.2.1.1 - 1, by omega⟩, ⟨u.2.2.1 / 2, div_two_lt_pow_pred hpos u.2.2.2⟩⟩),
       (u.1, ⟨⟨u.2.1.1 + 1, by omega⟩, ⟨2 * u.2.2.1, two_mul_lt_pow_succ u.2.2.2⟩⟩),
       (u.1, ⟨⟨u.2.1.1 + 1, by omega⟩,
         ⟨2 * u.2.2.1 + 1, two_mul_add_one_lt_pow_succ u.2.2.2⟩⟩)} := by
  ext v
  simp only [SimpleGraph.mem_neighborFinset, tightTreePairGraph_adj, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun h_adj ↦ ?_, fun hv ↦ ?_⟩
  · rcases h_adj with ⟨ht, hl, hi⟩ | ⟨ht, hl, hi⟩ | ⟨_, _, hl, _⟩ | ⟨_, _, _, hl, _⟩
    · rcases hi with hi0 | hi1
      · exact Or.inr (Or.inl (treePairVertex_ext ht.symm hl.symm hi0))
      · exact Or.inr (Or.inr (treePairVertex_ext ht.symm hl.symm hi1))
    · exact Or.inl (treePairVertex_ext ht (by dsimp; omega) (by dsimp; omega))
    · omega
    · omega
  · rcases hv with rfl | rfl | rfl
    · refine Or.inr (Or.inl ⟨rfl, by simp; omega, ?_⟩)
      dsimp; omega
    · exact Or.inl ⟨rfl, rfl, Or.inl rfl⟩
    · exact Or.inl ⟨rfl, rfl, Or.inr rfl⟩

/-- For $h \ge 3$, every strictly internal non-root vertex (`0 < level < h - 1`) of
`tightTreePairGraph h` has degree `3`. -/
theorem tightTreePairGraph_degree_internal {h : ℕ} (hh : 3 ≤ h)
    (u : Bool × (Σ l : Fin h, Fin (2 ^ l.1))) (hpos : 0 < u.2.1.1) (hlt : u.2.1.1 < h - 1) :
    (tightTreePairGraph h).degree u = 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    tightTreePairGraph_neighborFinset_internal hh hpos hlt]
  let p : Bool × (Σ l : Fin h, Fin (2 ^ l.1)) :=
    (u.1, ⟨⟨u.2.1.1 - 1, by omega⟩, ⟨u.2.2.1 / 2, div_two_lt_pow_pred hpos u.2.2.2⟩⟩)
  let c₀ : Bool × (Σ l : Fin h, Fin (2 ^ l.1)) :=
    (u.1, ⟨⟨u.2.1.1 + 1, by omega⟩, ⟨2 * u.2.2.1, two_mul_lt_pow_succ u.2.2.2⟩⟩)
  let c₁ : Bool × (Σ l : Fin h, Fin (2 ^ l.1)) :=
    (u.1, ⟨⟨u.2.1.1 + 1, by omega⟩, ⟨2 * u.2.2.1 + 1, two_mul_add_one_lt_pow_succ u.2.2.2⟩⟩)
  change ({p, c₀, c₁} : Finset _).card = 3
  have h12 : c₀ ≠ c₁ := by
    intro heq
    have hval := congrArg (fun x : Bool × (Σ l : Fin h, Fin (2 ^ l.1)) ↦ x.2.2.1) heq
    dsimp [c₀, c₁] at hval; omega
  have h01 : p ∉ ({c₀, c₁} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (heq | heq) <;>
      · have hval := congrArg (fun x : Bool × (Σ l : Fin h, Fin (2 ^ l.1)) ↦ x.2.1.1) heq
        dsimp [p, c₀, c₁] at hval; omega
  rw [Finset.card_insert_of_notMem h01, Finset.card_pair h12]

private lemma tightTreePairGraph_neighborFinset_leaf {h : ℕ} (hh : 3 ≤ h)
    {u : Bool × (Σ l : Fin h, Fin (2 ^ l.1))} (hleaf : u.2.1.1 = h - 1) :
    (tightTreePairGraph h).neighborFinset u =
      {(u.1, ⟨⟨u.2.1.1 - 1, by omega⟩, ⟨u.2.2.1 / 2, div_two_lt_pow_pred (by omega) u.2.2.2⟩⟩),
       (!u.1, ⟨⟨h - 1, by omega⟩,
         ⟨u.2.2.1, lt_of_lt_of_eq u.2.2.2 (by simp [hleaf])⟩⟩),
       (!u.1, ⟨⟨h - 1, by omega⟩,
         ⟨if u.1 = false then (u.2.2.1 + 1) % 2 ^ (h - 1)
           else (u.2.2.1 + 2 ^ (h - 1) - 1) % 2 ^ (h - 1),
          by split_ifs <;> exact Nat.mod_lt _ (Nat.two_pow_pos _)⟩⟩)} := by
  have hL : 2 ≤ 2 ^ (h - 1) := by
    have : 2 ^ 1 ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  have hu_lt : u.2.2.1 < 2 ^ (h - 1) := lt_of_lt_of_eq u.2.2.2 (by rw [hleaf])
  ext v
  simp only [SimpleGraph.mem_neighborFinset, tightTreePairGraph_adj, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun h_adj ↦ ?_, fun hv ↦ ?_⟩
  · rcases h_adj with ⟨_, hl, _⟩ | ⟨ht, hl, hi⟩ | ⟨ht1, ht2, _, hl2, hi⟩ |
        ⟨ht1, ht2, hl1, _, hi⟩
    · have := v.2.1.2; omega
    · exact Or.inl (treePairVertex_ext ht (by dsimp; omega) (by dsimp; omega))
    · have ht_ne : (!u.1) = v.1 := by rw [ht1, ht2]; rfl
      rcases hi with hi0 | hi1
      · exact Or.inr (Or.inl (treePairVertex_ext ht_ne.symm hl2 hi0))
      · exact Or.inr (Or.inr (treePairVertex_ext ht_ne.symm hl2 (by simp [ht1, hi1])))
    · have ht_ne : (!u.1) = v.1 := by rw [ht1, ht2]; rfl
      have hv_lt : v.2.2.1 < 2 ^ (h - 1) := lt_of_lt_of_eq v.2.2.2 (by rw [hl1])
      rcases hi with hi0 | hi1
      · exact Or.inr (Or.inl (treePairVertex_ext ht_ne.symm hl1 hi0.symm))
      · have hmod := (succ_mod_eq_iff_eq_pred_mod hL hu_lt hv_lt).mp hi1
        exact Or.inr (Or.inr (treePairVertex_ext ht_ne.symm hl1 (by simp [ht2, hmod])))
  · rcases hv with rfl | rfl | rfl
    · refine Or.inr (Or.inl ⟨rfl, by simp; omega, ?_⟩)
      dsimp; omega
    · cases hu1 : u.1
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hleaf, rfl, Or.inl rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, hleaf, Or.inl rfl⟩))
    · cases hu1 : u.1
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hleaf, rfl, Or.inr (by simp)⟩))
      · refine Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, hleaf, Or.inr ?_⟩))
        have hv_lt : (u.2.2.1 + 2 ^ (h - 1) - 1) % 2 ^ (h - 1) < 2 ^ (h - 1) :=
          Nat.mod_lt _ (Nat.two_pow_pos _)
        have hmod := (succ_mod_eq_iff_eq_pred_mod hL hu_lt hv_lt).mpr rfl
        simpa using hmod

/-- For $h \ge 3$, every leaf (`level = h - 1`) of `tightTreePairGraph h` has degree `3`. -/
theorem tightTreePairGraph_degree_leaf {h : ℕ} (hh : 3 ≤ h)
    (u : Bool × (Σ l : Fin h, Fin (2 ^ l.1))) (hleaf : u.2.1.1 = h - 1) :
    (tightTreePairGraph h).degree u = 3 := by
  have hL : 2 ≤ 2 ^ (h - 1) := by
    have : 2 ^ 1 ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  have hu_lt : u.2.2.1 < 2 ^ (h - 1) := lt_of_lt_of_eq u.2.2.2 (by rw [hleaf])
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    tightTreePairGraph_neighborFinset_leaf hh hleaf]
  let p : Bool × (Σ l : Fin h, Fin (2 ^ l.1)) :=
    (u.1, ⟨⟨u.2.1.1 - 1, by omega⟩, ⟨u.2.2.1 / 2, div_two_lt_pow_pred (by omega) u.2.2.2⟩⟩)
  let q₀ : Bool × (Σ l : Fin h, Fin (2 ^ l.1)) :=
    (!u.1, ⟨⟨h - 1, by omega⟩, ⟨u.2.2.1, hu_lt⟩⟩)
  let q₁ : Bool × (Σ l : Fin h, Fin (2 ^ l.1)) :=
    (!u.1, ⟨⟨h - 1, by omega⟩,
      ⟨if u.1 = false then (u.2.2.1 + 1) % 2 ^ (h - 1)
        else (u.2.2.1 + 2 ^ (h - 1) - 1) % 2 ^ (h - 1),
       by split_ifs <;> exact Nat.mod_lt _ (Nat.two_pow_pos _)⟩⟩)
  change ({p, q₀, q₁} : Finset _).card = 3
  have h12 : q₀ ≠ q₁ := by
    intro heq
    have hval := congrArg (fun x : Bool × (Σ l : Fin h, Fin (2 ^ l.1)) ↦ x.2.2.1) heq
    dsimp [q₀, q₁] at hval
    split_ifs at hval with hu1
    · by_cases hu_inc : u.2.2.1 + 1 < 2 ^ (h - 1)
      · rw [Nat.mod_eq_of_lt hu_inc] at hval; omega
      · have : u.2.2.1 + 1 = 2 ^ (h - 1) := by omega
        rw [this, Nat.mod_self] at hval; omega
    · by_cases hu0 : u.2.2.1 = 0
      · rw [hu0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hval; omega
      · have hadd : u.2.2.1 + 2 ^ (h - 1) - 1 = 2 ^ (h - 1) + (u.2.2.1 - 1) := by omega
        rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hval; omega
  have h01 : p ∉ ({q₀, q₁} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (heq | heq) <;>
      · have hval := congrArg Prod.fst heq
        dsimp [p, q₀, q₁] at hval; cases hu1 : u.1 <;> simp_all
  rw [Finset.card_insert_of_notMem h01, Finset.card_pair h12]

/-- Every vertex of `tightTreePairGraph h` ($h \ge 3$) has degree `2` (at the two roots) or `3`
(at all non-root vertices). -/
theorem tightTreePairGraph_degree_eq {h : ℕ} (hh : 3 ≤ h)
    (u : Bool × (Σ l : Fin h, Fin (2 ^ l.1))) :
    (tightTreePairGraph h).degree u = if u.2.1.1 = 0 then 2 else 3 := by
  by_cases hu0 : u.2.1.1 = 0
  · simp [hu0, tightTreePairGraph_degree_root hh u hu0]
  · by_cases hleaf : u.2.1.1 = h - 1
    · simp [hu0, tightTreePairGraph_degree_leaf hh u hleaf]
    · have hlt : u.2.1.1 < h - 1 := by have := u.2.1.2; omega
      simp [hu0, tightTreePairGraph_degree_internal hh u (Nat.pos_of_ne_zero hu0) hlt]

/-- For every $h \ge 3$, `tightTreePairGraph h` has minimum degree `2`. -/
theorem tightTreePairGraph_minDegree {h : ℕ} (hh : 3 ≤ h) :
    (tightTreePairGraph h).minDegree = 2 := by
  let root : Bool × (Σ l : Fin h, Fin (2 ^ l.1)) := (false, ⟨⟨0, by omega⟩, ⟨0, by simp⟩⟩)
  have hle : (tightTreePairGraph h).minDegree ≤ 2 := by
    have h1 := (tightTreePairGraph h).minDegree_le_degree root
    rwa [tightTreePairGraph_degree_root hh root rfl] at h1
  have hge : 2 ≤ (tightTreePairGraph h).minDegree := by
    have : Nonempty (Bool × (Σ l : Fin h, Fin (2 ^ l.1))) := ⟨root⟩
    refine (tightTreePairGraph h).le_minDegree_of_forall_le_degree 2 fun u ↦ ?_
    rw [tightTreePairGraph_degree_eq hh u]
    split_ifs <;> omega
  exact le_antisymm hle hge

/-- Explicit vertex sequence for `tightTreePairGraph h` ($h \ge 3$): levels $h - 1$ down to $2$
(starting with the leaves), followed by the two roots (level $0$), followed by the root children
(level $1$). -/
def tightTreePairSeq (h : ℕ) (hh : 3 ≤ h) :
    List (Bool × (Σ l : Fin h, Fin (2 ^ l.1))) :=
  ((((List.finRange h).drop 2).reverse ++
    ([⟨0, by omega⟩, ⟨1, by omega⟩] : List (Fin h))).flatMap
      fun l ↦ [false, true].flatMap
        fun t ↦ (List.finRange (2 ^ l.1)).map fun i ↦ (t, ⟨l, i⟩))

private lemma mem_drop_finRange_two_le {h : ℕ} {l : Fin h}
    (hl : l ∈ (List.finRange h).drop 2) : 2 ≤ l.1 := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hl
  rw [List.getElem_drop, List.getElem_finRange] at hget
  subst hget
  dsimp
  omega

private lemma tightLevelOrder_nodup (h : ℕ) (hh : 3 ≤ h) :
    (((List.finRange h).drop 2).reverse ++
      ([⟨0, by omega⟩, ⟨1, by omega⟩] : List (Fin h))).Nodup := by
  refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr (List.nodup_finRange h).drop, ?_, ?_⟩
  · rw [List.nodup_cons]; simp [Fin.ext_iff]
  · intro l₁ hl₁ l₂ hl₂ heq
    have hge := mem_drop_finRange_two_le (List.mem_reverse.mp hl₁)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl₂
    rcases hl₂ with rfl | rfl <;> subst heq <;> dsimp at hge <;> omega

private lemma mem_tightLevelOrder {h : ℕ} (hh : 3 ≤ h) (l : Fin h) :
    l ∈ ((List.finRange h).drop 2).reverse ++
      ([⟨0, by omega⟩, ⟨1, by omega⟩] : List (Fin h)) := by
  by_cases hl : 2 ≤ l.1
  · refine List.mem_append_left _ (List.mem_reverse.mpr ?_)
    have hlt : l.1 - 2 < ((List.finRange h).drop 2).length := by
      rw [List.length_drop, List.length_finRange]; have := l.2; omega
    have hget : ((List.finRange h).drop 2)[l.1 - 2] = l := by
      ext; simp [List.getElem_drop]; omega
    exact hget ▸ List.getElem_mem hlt
  · refine List.mem_append_right _ ?_
    have hl01 : l.1 = 0 ∨ l.1 = 1 := by omega
    rcases hl01 with h0 | h1
    · exact List.mem_cons.mpr (Or.inl (Fin.ext h0))
    · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr (Fin.ext h1))

/-- The explicit vertex sequence `tightTreePairSeq h hh` has no duplicate vertices. -/
theorem tightTreePairSeq_nodup {h : ℕ} (hh : 3 ≤ h) :
    (tightTreePairSeq h hh).Nodup := by
  rw [tightTreePairSeq, List.nodup_flatMap]
  refine ⟨fun l _ ↦ List.nodup_flatMap.mpr ⟨fun t _ ↦ ?_, ?_⟩, ?_⟩
  · refine (List.nodup_finRange (2 ^ l.1)).map fun a b hab ↦ ?_
    exact Fin.ext (congrArg (fun x : Bool × (Σ l : Fin h, Fin (2 ^ l.1)) ↦ x.2.2.1) hab)
  · refine List.Pairwise.cons (fun t ht v hv1 hv2 ↦ ?_) (List.pairwise_singleton _ _)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    simp only [List.mem_map] at hv1 hv2
    obtain ⟨_, _, rfl⟩ := hv1
    obtain ⟨_, _, hfalse⟩ := hv2
    exact Bool.false_ne_true (congrArg Prod.fst hfalse).symm
  · refine (tightLevelOrder_nodup h hh).imp_of_mem ?_
    intro l₁ l₂ _ _ hne v hv1 hv2
    simp only [List.mem_flatMap, List.mem_map] at hv1 hv2
    obtain ⟨t₁, _, i₁, _, rfl⟩ := hv1
    obtain ⟨t₂, _, i₂, _, heq⟩ := hv2
    exact hne (congrArg (fun x : Bool × (Σ l : Fin h, Fin (2 ^ l.1)) ↦ x.2.1) heq).symm

/-- Every vertex of `tightTreePairGraph h` ($h \ge 3$) appears in `tightTreePairSeq h hh`. -/
theorem mem_tightTreePairSeq {h : ℕ} (hh : 3 ≤ h)
    (v : Bool × (Σ l : Fin h, Fin (2 ^ l.1))) : v ∈ tightTreePairSeq h hh := by
  rcases v with ⟨t, ⟨l, i⟩⟩
  rw [tightTreePairSeq, List.mem_flatMap]
  refine ⟨l, mem_tightLevelOrder hh l, List.mem_flatMap.mpr ⟨t, by cases t <;> simp, ?_⟩⟩
  exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

/-- The explicit vertex sequence `tightTreePairSeq h hh` covers all $2(2^h - 1)$ vertices. -/
theorem tightTreePairSeq_length {h : ℕ} (hh : 3 ≤ h) :
    (tightTreePairSeq h hh).length = 2 * (2 ^ h - 1) := by
  have huniv : (tightTreePairSeq h hh).toFinset = Finset.univ := by
    ext v; simp [mem_tightTreePairSeq hh v]
  rw [← List.toFinset_card_of_nodup (tightTreePairSeq_nodup hh), huniv, Finset.card_univ,
    tightTreePairGraph_card]

private lemma pairwise_lt_finRange (n : ℕ) :
    (List.finRange n).Pairwise (fun a b : Fin n ↦ a.1 < b.1) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa using hij

private lemma tightTreePairSeq_pairwise {h : ℕ} (hh : 3 ≤ h) :
    (tightTreePairSeq h hh).Pairwise
      (fun u v : Bool × (Σ l : Fin h, Fin (2 ^ l.1)) ↦
        (2 ≤ v.2.1.1 → v.2.1.1 ≤ u.2.1.1) ∧ (v.2.1.1 = 0 → u.2.1.1 ≠ 1)) := by
  let Rlvl : Fin h → Fin h → Prop :=
    fun a b ↦ (2 ≤ b.1 → b.1 ≤ a.1) ∧ (b.1 = 0 → a.1 ≠ 1)
  have hrev : (((List.finRange h).drop 2).reverse).Pairwise Rlvl := by
    have h1 : ((List.finRange h).drop 2).Pairwise (fun a b : Fin h ↦ a.1 < b.1) :=
      (pairwise_lt_finRange h).drop
    have h2 : (((List.finRange h).drop 2).reverse).Pairwise (fun a b : Fin h ↦ b.1 < a.1) :=
      List.pairwise_reverse.mpr h1
    refine h2.imp_of_mem ?_
    intro a b _ hb hlt
    have hb2 : 2 ≤ b.1 := mem_drop_finRange_two_le (List.mem_reverse.mp hb)
    exact ⟨fun _ ↦ le_of_lt hlt, fun hb0 ↦ absurd hb0 (by omega)⟩
  have htail : ([⟨0, by omega⟩, ⟨1, by omega⟩] : List (Fin h)).Pairwise Rlvl := by
    refine List.Pairwise.cons (fun b hb ↦ ?_) (List.pairwise_singleton _ _)
    simp only [List.mem_singleton] at hb
    subst hb
    exact ⟨fun h2 ↦ by simp at h2, fun h0 ↦ by simp at h0⟩
  have hlvl : (((List.finRange h).drop 2).reverse ++
      ([⟨0, by omega⟩, ⟨1, by omega⟩] : List (Fin h))).Pairwise Rlvl := by
    refine List.pairwise_append.mpr ⟨hrev, htail, fun a ha b hb ↦ ?_⟩
    have ha2 : 2 ≤ a.1 := mem_drop_finRange_two_le (List.mem_reverse.mp ha)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨fun h2 ↦ by simp at h2, fun _ ↦ by omega⟩
    · exact ⟨fun h2 ↦ by simp at h2, fun h0 ↦ by simp at h0⟩
  rw [tightTreePairSeq, List.pairwise_flatMap]
  refine ⟨fun l _ ↦ ?_, ?_⟩
  · refine List.pairwise_flatMap.mpr ⟨fun t _ ↦ ?_, ?_⟩
    · rw [List.pairwise_map]
      refine (pairwise_lt_finRange (2 ^ l.1)).imp fun {a b} _ ↦ ?_
      dsimp; exact ⟨fun _ ↦ le_rfl, fun hl0 ↦ by omega⟩
    · refine List.Pairwise.cons (fun t₂ ht₂ u hu v hv ↦ ?_) (List.pairwise_singleton _ _)
      simp only [List.mem_map] at hu hv
      obtain ⟨_, _, rfl⟩ := hu
      obtain ⟨_, _, rfl⟩ := hv
      dsimp; exact ⟨fun _ ↦ le_rfl, fun hl0 ↦ by omega⟩
  · refine hlvl.imp fun {a b} hab u hu v hv ↦ ?_
    simp only [List.mem_flatMap, List.mem_map] at hu hv
    obtain ⟨_, _, _, _, rfl⟩ := hu
    obtain ⟨_, _, _, _, rfl⟩ := hv
    exact hab

/-- For every $h \ge 3$, `tightTreePairSeq h hh` is a valid $2$-$L$-sequence of
`tightTreePairGraph h`. -/
theorem isKLGrundySeq_two_tightTreePairSeq {h : ℕ} (hh : 3 ≤ h) :
    (tightTreePairGraph h).IsKLGrundySeq 2 (tightTreePairSeq h hh) := by
  let S := tightTreePairSeq h hh
  have hnd : S.Nodup := tightTreePairSeq_nodup hh
  have hpw := (List.pairwise_iff_getElem.mp (tightTreePairSeq_pairwise hh))
  rw [SimpleGraph.isKLGrundySeq_iff]
  refine ⟨hnd, fun pos ↦ ?_⟩
  let x := S[pos]
  have hsub_of_subsingleton (w : Bool × (Σ l : Fin h, Fin (2 ^ l.1)))
      (hw : w ∈ (tightTreePairGraph h).closedNeighborSet x)
      (hss : ({j : Fin S.length | j < pos ∧
        w ∈ (tightTreePairGraph h).neighborSet S[j]} : Set (Fin S.length)).Subsingleton) :
      ((tightTreePairGraph h).kLGrundyFootprint 2 S pos).Nonempty := by
    refine ⟨w, (SimpleGraph.mem_kLGrundyFootprint_iff _ 2 S pos w).mpr ⟨hw, ?_⟩⟩
    exact lt_of_le_of_lt ((Set.ncard_le_one (Set.toFinite _)).mpr hss) (by decide)
  by_cases hx0 : x.2.1.1 = 0
  · refine hsub_of_subsingleton x ((tightTreePairGraph h).self_mem_closedNeighborSet x) ?_
    intro j₁ hj₁ j₂ _
    exfalso
    have hrel := hpw j₁.1 pos.1 j₁.2 pos.2 hj₁.1
    have hadj : (tightTreePairGraph h).Adj x S[j₁] :=
      ((SimpleGraph.mem_neighborSet _ _ _).mp hj₁.2).symm
    rw [tightTreePairGraph_adj] at hadj
    have hj_lvl1 : S[j₁].2.1.1 = 1 := by
      rcases hadj with ⟨_, hl, _⟩ | ⟨_, hl, _⟩ | ⟨_, _, hl, _⟩ | ⟨_, _, _, hl, _⟩
      · omega
      · omega
      · omega
      · omega
    exact (hrel.2 hx0) hj_lvl1
  · by_cases hx1 : x.2.1.1 = 1
    · let w : Bool × (Σ l : Fin h, Fin (2 ^ l.1)) := (x.1, ⟨⟨0, by omega⟩, ⟨0, by simp⟩⟩)
      have hw0 : w.2.1.1 = 0 := rfl
      have hwi : w.2.2.1 = 0 := rfl
      have hx_lt2 : x.2.2.1 < 2 := lt_of_lt_of_eq x.2.2.2 (by rw [hx1, pow_one])
      have hwx : (tightTreePairGraph h).Adj w x := by
        rw [tightTreePairGraph_adj]
        exact Or.inl ⟨rfl, by rw [hw0]; omega, by rw [hwi]; omega⟩
      refine hsub_of_subsingleton w
        ((tightTreePairGraph h).neighborSet_subset_closedNeighborSet x hwx.symm) ?_
      intro j₁ hj₁ j₂ hj₂
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have hadj_root : ∀ {j : Fin S.length}, j < pos →
          w ∈ (tightTreePairGraph h).neighborSet S[j] →
          S[j].1 = x.1 ∧ S[j].2.1.1 = 1 ∧ (S[j].2.2.1 = 0 ∨ S[j].2.2.1 = 1) ∧
            S[j].2.2.1 ≠ x.2.2.1 := by
        intro j hjlt hjmem
        have hadj : (tightTreePairGraph h).Adj w S[j] :=
          ((SimpleGraph.mem_neighborSet _ _ _).mp hjmem).symm
        rw [tightTreePairGraph_adj] at hadj
        rcases hadj with ⟨ht, hl, hi⟩ | ⟨_, hl, _⟩ | ⟨_, _, hl, _⟩ | ⟨_, _, _, hl, _⟩
        · have hne : S[j] ≠ x := fun heq ↦ by
            have := congrArg Fin.val (hinj heq)
            change j.1 < pos.1 at hjlt; omega
          rw [hw0] at hl; rw [hwi] at hi
          have hidx : S[j].2.2.1 = 0 ∨ S[j].2.2.1 = 1 := by omega
          have hl1 : S[j].2.1.1 = 1 := by omega
          refine ⟨ht.symm, hl1, hidx, fun hxeq ↦ hne (treePairVertex_ext ht.symm (by omega) hxeq)⟩
        · rw [hw0] at hl; omega
        · rw [hw0] at hl; omega
        · rw [hw0] at hl; omega
      obtain ⟨ht1, hl1, hi1, hne1⟩ := hadj_root hj₁.1 hj₁.2
      obtain ⟨ht2, hl2, hi2, hne2⟩ := hadj_root hj₂.1 hj₂.2
      have hidx_eq : S[j₁].2.2.1 = S[j₂].2.2.1 := by omega
      exact hinj (treePairVertex_ext (ht1.trans ht2.symm) (hl1.trans hl2.symm) hidx_eq)
    · have hx2 : 2 ≤ x.2.1.1 := by omega
      let w : Bool × (Σ l : Fin h, Fin (2 ^ l.1)) :=
        (x.1, ⟨⟨x.2.1.1 - 1, by omega⟩, ⟨x.2.2.1 / 2, div_two_lt_pow_pred (by omega) x.2.2.2⟩⟩)
      have hw_lvl : w.2.1.1 = x.2.1.1 - 1 := rfl
      have hw_idx : w.2.2.1 = x.2.2.1 / 2 := rfl
      have hwx : (tightTreePairGraph h).Adj w x := by
        rw [tightTreePairGraph_adj]
        exact Or.inl ⟨rfl, by rw [hw_lvl]; omega, by rw [hw_idx]; omega⟩
      refine hsub_of_subsingleton w
        ((tightTreePairGraph h).neighborSet_subset_closedNeighborSet x hwx.symm) ?_
      intro j₁ hj₁ j₂ hj₂
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have hw_lt : w.2.1.1 < h - 1 := by rw [hw_lvl]; have := x.2.1.2; omega
      have hadj_parent : ∀ {j : Fin S.length}, j < pos →
          w ∈ (tightTreePairGraph h).neighborSet S[j] →
          S[j].1 = x.1 ∧ S[j].2.1.1 = x.2.1.1 ∧
            (S[j].2.2.1 = 2 * (x.2.2.1 / 2) ∨ S[j].2.2.1 = 2 * (x.2.2.1 / 2) + 1) ∧
            S[j].2.2.1 ≠ x.2.2.1 := by
        intro j hjlt hjmem
        have hrel : x.2.1.1 ≤ S[j].2.1.1 := (hpw j.1 pos.1 j.2 pos.2 hjlt).1 hx2
        have hadj : (tightTreePairGraph h).Adj w S[j] :=
          ((SimpleGraph.mem_neighborSet _ _ _).mp hjmem).symm
        rw [tightTreePairGraph_adj] at hadj
        rcases hadj with ⟨ht, hl, hi⟩ | ⟨_, hl, _⟩ | ⟨_, _, hl, _⟩ | ⟨_, _, _, hl, _⟩
        · have hne : S[j] ≠ x := fun heq ↦ by
            have := congrArg Fin.val (hinj heq)
            change j.1 < pos.1 at hjlt; omega
          rw [hw_lvl] at hl; rw [hw_idx] at hi
          have hlx : S[j].2.1.1 = x.2.1.1 := by omega
          refine ⟨ht.symm, hlx, hi, fun hxeq ↦ hne (treePairVertex_ext ht.symm hlx hxeq)⟩
        · rw [hw_lvl] at hl; omega
        · omega
        · omega
      obtain ⟨ht1, hl1, hi1, hne1⟩ := hadj_parent hj₁.1 hj₁.2
      obtain ⟨ht2, hl2, hi2, hne2⟩ := hadj_parent hj₂.1 hj₂.2
      have hidx_eq : S[j₁].2.2.1 = S[j₂].2.2.1 := by omega
      exact hinj (treePairVertex_ext (ht1.trans ht2.symm) (hl1.trans hl2.symm) hidx_eq)

/-- For every $h \ge 3$,
$\gamma_{\mathrm{gr}}^{L, 2}(\mathrm{tightTreePairGraph}\ h) = 2(2^h - 1)$. -/
theorem tightTreePairGraph_kLGrundyDominationNumber {h : ℕ} (hh : 3 ≤ h) :
    (tightTreePairGraph h).kLGrundyDominationNumber 2 = 2 * (2 ^ h - 1) := by
  refine le_antisymm ?_ ?_
  · simpa [tightTreePairGraph_card h] using
      (tightTreePairGraph h).kLGrundyDominationNumber_le_card 2
  · have hge := (isKLGrundySeq_two_tightTreePairSeq hh).length_le_kLGrundyDominationNumber
    rwa [tightTreePairSeq_length hh] at hge

/-- For every $h \ge 3$, `tightTreePairGraph h` achieves equality in the minimum-degree bound at
$k = 2$: $\gamma_{\mathrm{gr}}^{L, 2}(G) = |V(G)| - \delta(G) + 2$. -/
theorem tightTreePairGraph_tight {h : ℕ} (hh : 3 ≤ h) :
    (tightTreePairGraph h).kLGrundyDominationNumber 2 =
      Fintype.card (Bool × (Σ l : Fin h, Fin (2 ^ l.1))) -
        (tightTreePairGraph h).minDegree + 2 := by
  rw [tightTreePairGraph_kLGrundyDominationNumber hh, tightTreePairGraph_minDegree hh,
    tightTreePairGraph_card h]
  have hge2 : 2 ≤ 2 * (2 ^ h - 1) := by
    have : 2 ^ 3 ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hh
    omega
  omega

/-- Explicit graph isomorphism showing that `tightTreePairGraph 3` is isomorphic to the 14-vertex
graph `tightExampleFig1` of Figure 1. -/
def tightTreePairGraph_three_iso_tightExampleFig1 :
    tightTreePairGraph 3 ≃g tightExampleFig1 where
  toFun u := match u with
    | (false, ⟨⟨0, _⟩, ⟨0, _⟩⟩) => 0
    | (false, ⟨⟨1, _⟩, ⟨0, _⟩⟩) => 1
    | (false, ⟨⟨1, _⟩, ⟨1, _⟩⟩) => 2
    | (false, ⟨⟨2, _⟩, ⟨0, _⟩⟩) => 3
    | (false, ⟨⟨2, _⟩, ⟨1, _⟩⟩) => 4
    | (false, ⟨⟨2, _⟩, ⟨2, _⟩⟩) => 6
    | (false, ⟨⟨2, _⟩, ⟨3, _⟩⟩) => 5
    | (true,  ⟨⟨0, _⟩, ⟨0, _⟩⟩) => 13
    | (true,  ⟨⟨1, _⟩, ⟨0, _⟩⟩) => 12
    | (true,  ⟨⟨1, _⟩, ⟨1, _⟩⟩) => 11
    | (true,  ⟨⟨2, _⟩, ⟨0, _⟩⟩) => 10
    | (true,  ⟨⟨2, _⟩, ⟨1, _⟩⟩) => 9
    | (true,  ⟨⟨2, _⟩, ⟨2, _⟩⟩) => 7
    | (true,  ⟨⟨2, _⟩, ⟨3, _⟩⟩) => 8
  invFun x := match x with
    | 0  => (false, ⟨0, 0⟩)
    | 1  => (false, ⟨1, 0⟩)
    | 2  => (false, ⟨1, 1⟩)
    | 3  => (false, ⟨2, 0⟩)
    | 4  => (false, ⟨2, 1⟩)
    | 5  => (false, ⟨2, 3⟩)
    | 6  => (false, ⟨2, 2⟩)
    | 7  => (true,  ⟨2, 2⟩)
    | 8  => (true,  ⟨2, 3⟩)
    | 9  => (true,  ⟨2, 1⟩)
    | 10 => (true,  ⟨2, 0⟩)
    | 11 => (true,  ⟨1, 1⟩)
    | 12 => (true,  ⟨1, 0⟩)
    | 13 => (true,  ⟨0, 0⟩)
  left_inv u := by
    rcases u with ⟨t, ⟨l, i⟩⟩
    fin_cases t <;> fin_cases l <;> fin_cases i <;> rfl
  right_inv x := by fin_cases x <;> rfl
  map_rel_iff' {u v} := by
    rcases u with ⟨t₁, ⟨l₁, i₁⟩⟩
    rcases v with ⟨t₂, ⟨l₂, i₂⟩⟩
    fin_cases t₁ <;> fin_cases t₂ <;> fin_cases l₁ <;> fin_cases l₂ <;>
      fin_cases i₁ <;> fin_cases i₂ <;> decide

end TightTreePair

/-! ### 4. Necessity vs. Sufficiency of $\delta(G) = k$ -/

section NecessityVsSufficiency

/-- Necessity of $\delta(G) = k$ for equality $\gamma_{\mathrm{gr}}^{L, k}(G) = |V(G)|$:
if $k \le \delta(G)$ and $\gamma_{\mathrm{gr}}^{L, k}(G) = |V(G)|$ on a finite nonempty graph `G`,
then necessarily $\delta(G) = k$. -/
theorem thm_degreeL_necessary_delta_eq_k {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : k ≤ G.minDegree)
    (heq : G.kLGrundyDominationNumber k = Fintype.card V) : G.minDegree = k := by
  have hle := kLGrundyDominationNumber_le_card_sub_minDegree_add G k
  have hlt := G.minDegree_lt_card
  omega

/-- Counterexample graph on `2 * k + 3` vertices demonstrating that $\delta(G) = k$ does not imply
$\gamma_{\mathrm{gr}}^{L, k}(G) = |V(G)|$: vertex `0` has neighbors `{1, ..., k}` (degree `k`),
and `{1, ..., 2 * k + 2}` induces a clique $K_{2k + 2}$. -/
def minDegreeEqNotTightGraph (k : ℕ) : SimpleGraph (Fin (2 * k + 3)) where
  Adj u v := u ≠ v ∧
    ((u.1 = 0 ∧ 1 ≤ v.1 ∧ v.1 ≤ k) ∨
     (v.1 = 0 ∧ 1 ≤ u.1 ∧ u.1 ≤ k) ∨
     (1 ≤ u.1 ∧ 1 ≤ v.1))
  symm := ⟨fun u v h ↦ by tauto⟩
  loopless := ⟨fun u h ↦ h.1 rfl⟩

instance (k : ℕ) : DecidableRel (minDegreeEqNotTightGraph k).Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧
    ((u.1 = 0 ∧ 1 ≤ v.1 ∧ v.1 ≤ k) ∨
     (v.1 = 0 ∧ 1 ≤ u.1 ∧ u.1 ≤ k) ∨
     (1 ≤ u.1 ∧ 1 ≤ v.1))))

@[simp, grind =]
lemma minDegreeEqNotTightGraph_adj (k : ℕ) (u v : Fin (2 * k + 3)) :
    (minDegreeEqNotTightGraph k).Adj u v ↔ u ≠ v ∧
      ((u.1 = 0 ∧ 1 ≤ v.1 ∧ v.1 ≤ k) ∨
       (v.1 = 0 ∧ 1 ≤ u.1 ∧ u.1 ≤ k) ∨
       (1 ≤ u.1 ∧ 1 ≤ v.1)) := Iff.rfl

/-- For every $k \in \mathbb{N}$, `minDegreeEqNotTightGraph k` has minimum degree `k`. -/
theorem minDegreeEqNotTightGraph_minDegree (k : ℕ) :
    (minDegreeEqNotTightGraph k).minDegree = k := by
  have h0_deg : (minDegreeEqNotTightGraph k).degree 0 = k := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    let f : Fin k → Fin (2 * k + 3) := fun m ↦ ⟨m.1 + 1, by omega⟩
    have hfinj : Function.Injective f := fun a b hab ↦
      Fin.ext (by have := congrArg Fin.val hab; dsimp [f] at this; omega)
    have hset : (minDegreeEqNotTightGraph k).neighborFinset 0 =
        Finset.univ.image f := by
      ext v
      have h0val : (0 : Fin (2 * k + 3)).1 = 0 := Fin.val_zero (2 * k + 2)
      simp only [SimpleGraph.mem_neighborFinset, minDegreeEqNotTightGraph_adj, Finset.mem_image,
        Finset.mem_univ, true_and, h0val, ne_eq]
      refine ⟨fun ⟨hne, h⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
      · rcases h with ⟨h1, hk⟩ | ⟨hv0, _⟩ | ⟨h0, _⟩
        · refine ⟨⟨v.1 - 1, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
        · exact absurd hv0.symm (Fin.val_ne_of_ne hne)
        · omega
      · subst v
        exact ⟨Fin.ne_of_val_ne (by dsimp [f]; omega),
          Or.inl ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩⟩
    rw [hset, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  have hle : (minDegreeEqNotTightGraph k).minDegree ≤ k := by
    have h := (minDegreeEqNotTightGraph k).minDegree_le_degree 0
    rwa [h0_deg] at h
  have hge : k ≤ (minDegreeEqNotTightGraph k).minDegree := by
    refine (minDegreeEqNotTightGraph k).le_minDegree_of_forall_le_degree k fun v ↦ ?_
    by_cases hv0 : v = 0
    · rw [hv0, h0_deg]
    · rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hv_pos : 1 ≤ v.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hv0)
      let Ssub : Finset (Fin (2 * k + 3)) :=
        Finset.univ.filter fun u : Fin (2 * k + 3) ↦ 1 ≤ u.1 ∧ u ≠ v
      have hsub : Ssub ⊆ (minDegreeEqNotTightGraph k).neighborFinset v := by
        intro u hu
        simp only [Ssub, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp only [SimpleGraph.mem_neighborFinset, minDegreeEqNotTightGraph_adj]
        exact ⟨hu.2.symm, Or.inr (Or.inr ⟨hv_pos, hu.1⟩)⟩
      have hcard_Ssub : Ssub.card = 2 * k + 1 := by
        have h0val : (0 : Fin (2 * k + 3)).1 = 0 := Fin.val_zero (2 * k + 2)
        have heq : Ssub = (Finset.univ.erase (0 : Fin (2 * k + 3))).erase v := by
          ext u
          simp only [Ssub, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
            Finset.mem_erase, ne_eq]
          exact ⟨fun ⟨hu1, huv⟩ ↦ ⟨huv, fun hu0 ↦ by rw [hu0, h0val] at hu1; omega⟩,
            fun ⟨huv, hu0⟩ ↦ ⟨Nat.pos_of_ne_zero fun h ↦ hu0 (Fin.ext (by rw [h, h0val])), huv⟩⟩
        rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv0, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      calc
        k ≤ 2 * k + 1 := by omega
        _ = Ssub.card := hcard_Ssub.symm
        _ ≤ ((minDegreeEqNotTightGraph k).neighborFinset v).card := Finset.card_le_card hsub
  exact le_antisymm hle hge

/-- For every $k \ge 1$, `minDegreeEqNotTightGraph k` satisfies
$\gamma_{\mathrm{gr}}^{L, k}(G) < 2k + 3 = |V(G)|$. -/
theorem minDegreeEqNotTightGraph_kLGrundyDominationNumber_lt_card {k : ℕ} (hk : 1 ≤ k) :
    (minDegreeEqNotTightGraph k).kLGrundyDominationNumber k < Fintype.card (Fin (2 * k + 3)) := by
  classical
  let G := minDegreeEqNotTightGraph k
  by_contra hnot
  push Not at hnot
  have heq_card : G.kLGrundyDominationNumber k = 2 * k + 3 :=
    le_antisymm (by simpa [Fintype.card_fin] using G.kLGrundyDominationNumber_le_card k)
      (by simpa [Fintype.card_fin] using hnot)
  obtain ⟨S, hS, hSlen⟩ := G.exists_isKLGrundySeq_length_eq k
  have hlen : S.length = 2 * k + 3 := hSlen.trans heq_card
  have hmem_all : ∀ x : Fin (2 * k + 3), x ∈ S := by
    have huniv : S.toFinset = Finset.univ := Finset.eq_univ_of_card _ (by
      rw [List.toFinset_card_of_nodup hS.nodup, hlen, Fintype.card_fin])
    intro x
    simpa [← List.mem_toFinset] using huniv ▸ Finset.mem_univ x
  let v : Fin (k + 2) → Fin (2 * k + 3) := fun m ↦ ⟨k + 1 + m.1, by omega⟩
  have hv_inj : Function.Injective v := fun a b hab ↦
    Fin.ext (by have := congrArg Fin.val hab; dsimp [v] at this; omega)
  choose idx hidx_lt hidx_get using fun m : Fin (k + 2) ↦ List.getElem_of_mem (hmem_all (v m))
  let idxFin : Fin (k + 2) → Fin S.length := fun m ↦ ⟨idx m, hidx_lt m⟩
  have hidx_inj : Function.Injective idxFin := fun a b hab ↦ by
    apply hv_inj
    have h1 := hidx_get a
    have h2 := hidx_get b
    have hidx_eq : idx a = idx b := congrArg Fin.val hab
    simp_all
  obtain ⟨m₀, -, hm₀_max⟩ :=
    Finset.univ.exists_max_image (fun m : Fin (k + 2) ↦ (idxFin m).1) Finset.univ_nonempty
  let i₀ : Fin S.length := idxFin m₀
  have hSi₀ : S[i₀] = v m₀ := hidx_get m₀
  obtain ⟨w, hw⟩ := ((SimpleGraph.isKLGrundySeq_iff G k S).mp hS).2 i₀
  rw [SimpleGraph.mem_kLGrundyFootprint_iff] at hw
  have hw_pos : 1 ≤ w.1 := by
    rcases (SimpleGraph.mem_closedNeighborSet G S[i₀] w).mp hw.1 with heq | hadj
    · rw [heq, hSi₀]; dsimp [v]; omega
    · rw [hSi₀] at hadj
      rcases ((minDegreeEqNotTightGraph_adj k (v m₀) w).mp hadj).2 with ⟨h0, _⟩ | ⟨hw0, hle⟩ |
          ⟨_, hw1⟩
      · dsimp [v] at h0; omega
      · dsimp [v] at hle; omega
      · exact hw1
  let bad : Finset (Fin (k + 2)) :=
    Finset.univ.filter fun m : Fin (k + 2) ↦ m ≠ m₀ ∧ v m ≠ w
  have hbad_card : k ≤ bad.card := by
    let hitW : Finset (Fin (k + 2)) := Finset.univ.filter fun m : Fin (k + 2) ↦ v m = w
    have hhitW_le : hitW.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
      simp only [hitW, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact hv_inj (ha.trans hb.symm)
    have hsub_compl : (Finset.univ \ (insert m₀ hitW)) ⊆ bad := by
      intro m hm
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, hitW, Finset.mem_filter,
        true_and, not_or] at hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm.1, hm.2⟩
    have hdiff_ge : k ≤ (Finset.univ \ (insert m₀ hitW)).card := by
      have h1 := Finset.card_insert_le m₀ hitW
      have h2 := Finset.card_sdiff_add_card_inter Finset.univ (insert m₀ hitW)
      rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h2
      omega
    exact hdiff_ge.trans (Finset.card_le_card hsub_compl)
  let B : Finset (Fin S.length) := bad.image idxFin
  have hB_card : k ≤ B.card := by
    rwa [Finset.card_image_of_injective bad hidx_inj]
  have hB_sub : (B : Set (Fin S.length)) ⊆
      {j : Fin S.length | j < i₀ ∧ w ∈ G.neighborSet S[j]} := by
    intro j hj
    rw [Finset.mem_coe, Finset.mem_image] at hj
    obtain ⟨m, hm, rfl⟩ := hj
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    have hlt_val : (idxFin m).1 ≤ i₀.1 := hm₀_max m (Finset.mem_univ m)
    have hne_idx : idxFin m ≠ i₀ := fun heq ↦ hm.1 (hidx_inj heq)
    have hlt_fin : idxFin m < i₀ := lt_of_le_of_ne hlt_val hne_idx
    have hSjm : S[idxFin m] = v m := hidx_get m
    refine ⟨hlt_fin, ?_⟩
    rw [SimpleGraph.mem_neighborSet, hSjm]
    exact (minDegreeEqNotTightGraph_adj k (v m) w).mpr
      ⟨hm.2, Or.inr (Or.inr ⟨by dsimp [v]; omega, hw_pos⟩)⟩
  have hle := Set.ncard_le_ncard hB_sub (Set.toFinite _)
  rw [Set.ncard_coe_finset] at hle
  exact absurd (hB_card.trans hle) (not_le_of_gt hw.2)

/-- Exact evaluation at $k = 2$ on the 7-vertex non-tightness example:
$\gamma_{\mathrm{gr}}^{L, 2}(\mathrm{minDegreeEqNotTightGraph}\ 2) = 6 < 7$. -/
theorem minDegreeEqNotTightGraph_two_kLGrundyDominationNumber :
    (minDegreeEqNotTightGraph 2).kLGrundyDominationNumber 2 = 6 := by
  have hlt : (minDegreeEqNotTightGraph 2).kLGrundyDominationNumber 2 < 7 := by
    simpa [Fintype.card_fin] using
      minDegreeEqNotTightGraph_kLGrundyDominationNumber_lt_card (k := 2) (by decide)
  have hseq : (minDegreeEqNotTightGraph 2).IsKLGrundySeq 2 [0, 3, 4, 5, 1, 2] := by
    let W : List (Fin 7) := [0, 3, 3, 3, 0, 0]
    exact isKLGrundySeq_of_fin_witness (minDegreeEqNotTightGraph 2) (by decide)
      (fun i ↦ W.getD i.1 0) (by decide) (by decide)
  have hge : 6 ≤ (minDegreeEqNotTightGraph 2).kLGrundyDominationNumber 2 := by
    simpa using hseq.length_le_kLGrundyDominationNumber
  omega

/-- Negative sufficiency witness for $\delta(G) = k$: for every $k \ge 1$, there exists a finite
nonempty graph `G` with $\delta(G) = k$ and $\gamma_{\mathrm{gr}}^{L, k}(G) < |V(G)|$. -/
theorem minDegree_eq_k_not_sufficient {k : ℕ} (hk : 1 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.minDegree = k ∧ G.kLGrundyDominationNumber k < Fintype.card V :=
  ⟨Fin (2 * k + 3), inferInstance, inferInstance, minDegreeEqNotTightGraph k, inferInstance,
    minDegreeEqNotTightGraph_minDegree k,
    minDegreeEqNotTightGraph_kLGrundyDominationNumber_lt_card hk⟩

end NecessityVsSufficiency

end Papers.arxiv_2212_09861
