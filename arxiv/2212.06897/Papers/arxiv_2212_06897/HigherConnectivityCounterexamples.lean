module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Kostochka, Ruth Luo, Grace
   McCourt, "On a property of $2$-connected graphs and Dirac's Theorem", arXiv:2212.06897 (v2),
   https://arxiv.org/abs/2212.06897. Original paper copyright (c) 2022-2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.AlignedPaths

/-!
# Higher-Connectivity Counterexamples to Three Aligned Paths (Remark 3)

We formalize the `k`-connected counterexample family from Kostochka, Luo, and McCourt
(`arXiv:2212.06897v2`, Section 1, Remark 3, `diracnote4.tex:136-138`, and Figure 1
`\label{aligned3}` `aligned3.pdf`) under standard Lean axioms. For every positive integer
`k ≥ 1`, there exists a `k`-vertex-connected graph `G` with distinct vertices `x ≠ y` and an
`x`–`y` path `P` such that `G` has no three internally disjoint `x`–`y` paths all aligned with `P`
(`K₂` for `k = 1`, and `kostochkaKConnGraph k` on `Fin (2 * k)` for `k ≥ 2`, specializing to
`kostochkaFiveConnGraph` at `k = 5`).

See `Papers/arxiv_2212_06897/ZeroAlignedCounterexamples.lean` for Remark 4 (`k`-connected graphs
with zero aligned Menger paths).

## Main declarations

* `Papers.arxiv_2212_06897.kostochkaKConnGraph`,
  `Papers.arxiv_2212_06897.kostochkaKConnSpinePath`,
  `Papers.arxiv_2212_06897.kostochkaKConnGraph_isVertexConnected`,
  `Papers.arxiv_2212_06897.kostochkaKConnGraph_mem_edge_of_isAlignedWith`,
  `Papers.arxiv_2212_06897.kostochkaKConnGraph_mem_support_of_isAlignedWith`,
  `Papers.arxiv_2212_06897.not_exists_three_aligned_internallyDisjoint_kostochkaKConnGraph`,
  `Papers.arxiv_2212_06897.not_exists_three_aligned_areInternallyDisjoint_kostochkaKConnGraph`,
  `Papers.arxiv_2212_06897.kostochkaFiveConnGraph`,
  `Papers.arxiv_2212_06897.kostochkaFiveConnGraph_isVertexConnected_five`,
  `Papers.arxiv_2212_06897.not_exists_three_aligned_kostochkaFiveConnGraph`,
  `Papers.arxiv_2212_06897.exists_kConnected_not_exists_three_aligned_paths`, and its
  `AreInternallyDisjoint` variant
  `exists_kConnected_not_exists_three_aligned_areInternallyDisjoint_paths`.
-/

public section

namespace Papers.arxiv_2212_06897

open SimpleGraph
open scoped List

/-! ### List, walk, and connectivity helpers -/

section Helpers

private lemma not_two_sublist_swap_of_nodup {α : Type*} {l : List α} (hl : l.Nodup) {u v : α}
    (h₁ : [u, v] <+ l) (h₂ : [v, u] <+ l) : False := by
  induction l with
  | nil => cases h₁
  | cons a t ih =>
    obtain ⟨hat, ht⟩ := List.nodup_cons.mp hl
    rcases List.sublist_cons_iff.mp h₁ with h₁t | ⟨_, h₁eq, h₁sub⟩
    · rcases List.sublist_cons_iff.mp h₂ with h₂t | ⟨_, h₂eq, _⟩
      · exact ih ht h₁t h₂t
      · obtain rfl := (List.cons.inj h₂eq).1
        exact hat (h₁t.subset (by simp))
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h₁eq
      rcases List.sublist_cons_iff.mp h₂ with h₂t | ⟨_, h₂eq, _⟩
      · exact hat (h₂t.subset (by simp))
      · obtain rfl := (List.cons.inj h₂eq).1
        exact hat (List.singleton_sublist.mp h₁sub)

private lemma two_sublist_of_lt {α : Type*} {l : List α} {i j : ℕ}
    (hi : i < j) (hj : j < l.length) : [l[i], l[j]] <+ l := by
  induction l generalizing i j with
  | nil => simp at hj
  | cons a t ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        exact List.cons_sublist_cons.mpr (List.singleton_sublist.mpr (List.getElem_mem _))
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        exact (ih (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)).trans
          (List.sublist_cons_self _ _)

private lemma head_two_sublist_support {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) {v : V} (hv : v ∈ p.support) (hva : v ≠ a) : [a, v] <+ p.support := by
  rw [← Walk.cons_tail_support p] at hv ⊢
  exact List.cons_sublist_cons.mpr
    (List.singleton_sublist.mpr ((List.mem_cons.mp hv).resolve_left hva))

private lemma reachable_induce_of_adj_or_eq {V : Type*} {G : SimpleGraph V} {s : Set V}
    {u v : ↑sᶜ} (h : u = v ∨ G.Adj u.1 v.1) : (G.induce sᶜ).Reachable u v := by
  rcases h with rfl | hadj
  · exact .rfl
  · exact (induce_adj.mpr hadj).reachable

private lemma walk_cons_of_ne {V : Type*} {G : SimpleGraph V} {x y : V} (hxy : x ≠ y)
    (W : G.Walk x y) :
    ∃ (u : V) (hxu : G.Adj x u) (R : G.Walk u y),
      W = Walk.cons hxu R ∧ s(x, u) ∈ W.edges ∧ u ∈ W.support := by
  cases W with
  | nil => exact (hxy rfl).elim
  | cons hxu R =>
    exact ⟨_, hxu, R, rfl, List.mem_cons_self, List.mem_cons_of_mem _ R.start_mem_support⟩

end Helpers

/-! ### Remark 3: `k`-connected graphs with no three aligned `x`–`y` paths -/

section RemarkThree

/-- The `2 * k`-vertex graph `G_k` from Remark 3 (`diracnote4.tex:138`): vertex `0` is `x`,
`1..k-1` are `b₁..b_{k-1}`, `k..2k-2` are `a_{k-1}..a₁`, and `2k-1` is `y`. The middle `2k - 2`
vertices `{1..2k-2}` induce a clique, `N(x) = {1} ∪ {k..2k-2}`, and
`N(y) = {1..k-1} ∪ {2k-2}`. -/
def kostochkaKConnGraph (k : ℕ) : SimpleGraph (Fin (2 * k)) where
  Adj u v := u ≠ v ∧
    ((0 < u.val ∧ u.val + 1 < 2 * k ∧ 0 < v.val ∧ v.val + 1 < 2 * k) ∨
     (u.val = 0 ∧ (v.val = 1 ∨ (k ≤ v.val ∧ v.val + 1 < 2 * k))) ∨
     (v.val = 0 ∧ (u.val = 1 ∨ (k ≤ u.val ∧ u.val + 1 < 2 * k))) ∨
     (u.val + 1 = 2 * k ∧ ((0 < v.val ∧ v.val < k) ∨ v.val + 2 = 2 * k)) ∨
     (v.val + 1 = 2 * k ∧ ((0 < u.val ∧ u.val < k) ∨ u.val + 2 = 2 * k)))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with ⟨h1, h2, h3, h4⟩ | h | h | h | h
    · exact .inl ⟨h3, h4, h1, h2⟩
    · exact .inr (.inr (.inl h))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (.inr h)))
    · exact .inr (.inr (.inr (.inl h)))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `kostochkaKConnGraph k`. -/
@[simp, grind =] theorem kostochkaKConnGraph_adj (k : ℕ) (u v : Fin (2 * k)) :
    (kostochkaKConnGraph k).Adj u v ↔ u ≠ v ∧
      ((0 < u.val ∧ u.val + 1 < 2 * k ∧ 0 < v.val ∧ v.val + 1 < 2 * k) ∨
       (u.val = 0 ∧ (v.val = 1 ∨ (k ≤ v.val ∧ v.val + 1 < 2 * k))) ∨
       (v.val = 0 ∧ (u.val = 1 ∨ (k ≤ u.val ∧ u.val + 1 < 2 * k))) ∨
       (u.val + 1 = 2 * k ∧ ((0 < v.val ∧ v.val < k) ∨ v.val + 2 = 2 * k)) ∨
       (v.val + 1 = 2 * k ∧ ((0 < u.val ∧ u.val < k) ∨ u.val + 2 = 2 * k))) := Iff.rfl

/-- Decidability of adjacency in `kostochkaKConnGraph k`. -/
instance instDecidableRelKostochkaKConnGraphAdj (k : ℕ) :
    DecidableRel (kostochkaKConnGraph k).Adj := fun u v ↦
  decidable_of_iff _ (kostochkaKConnGraph_adj k u v).symm

private lemma kostochkaKConnGraph_adj_succ {k m : ℕ} (hm : m + 1 < 2 * k) :
    (kostochkaKConnGraph k).Adj ⟨m + 1, hm⟩ ⟨m, Nat.lt_of_succ_lt hm⟩ := by
  rw [kostochkaKConnGraph_adj]
  refine ⟨by simp [Fin.ext_iff], ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · exact .inr (.inr (.inl ⟨rfl, .inl rfl⟩))
  · by_cases hm1 : m + 2 < 2 * k
    · exact .inl ⟨Nat.succ_pos m, hm1, hmpos, hm⟩
    · exact .inr (.inr (.inr (.inl ⟨by dsimp; omega, .inr (by dsimp; omega)⟩)))

private def spineDown (k : ℕ) :
    ∀ m : ℕ, (hm : m < 2 * k) → (kostochkaKConnGraph k).Walk ⟨m, hm⟩ ⟨0, Nat.zero_lt_of_lt hm⟩
  | 0, _ => Walk.nil
  | m + 1, hm =>
    Walk.cons (kostochkaKConnGraph_adj_succ hm) (spineDown k m (Nat.lt_of_succ_lt hm))

private lemma map_val_support_reverse_spineDown (k m : ℕ) (hm : m < 2 * k) :
    (spineDown k m hm).support.reverse.map Fin.val = List.range (m + 1) := by
  induction m with
  | zero => simp [spineDown]
  | succ m ih => simp [spineDown, List.range_succ, ih (Nat.lt_of_succ_lt hm)]

/-- The spanning path `0 → 1 → ⋯ → 2k - 1` in `kostochkaKConnGraph k` for `1 ≤ k`. -/
def kostochkaKConnSpinePath (k : ℕ) (hk : 1 ≤ k) :
    (kostochkaKConnGraph k).Walk ⟨0, by omega⟩ ⟨2 * k - 1, by omega⟩ :=
  (spineDown k (2 * k - 1) (by omega)).reverse

/-- Vertex support of `kostochkaKConnSpinePath k hk`. -/
@[simp] theorem support_kostochkaKConnSpinePath (k : ℕ) (hk : 1 ≤ k) :
    (kostochkaKConnSpinePath k hk).support = List.finRange (2 * k) := by
  apply List.map_injective_iff.mpr Fin.val_injective
  have hlen : 2 * k - 1 + 1 = 2 * k := by omega
  simpa [kostochkaKConnSpinePath, Walk.support_reverse, hlen] using
    map_val_support_reverse_spineDown k (2 * k - 1) (by omega)

/-- The spanning walk `kostochkaKConnSpinePath k hk` is a simple path. -/
theorem kostochkaKConnSpinePath_isPath (k : ℕ) (hk : 1 ≤ k) :
    (kostochkaKConnSpinePath k hk).IsPath := by
  rw [Walk.isPath_def, support_kostochkaKConnSpinePath]
  exact List.nodup_finRange (2 * k)

/-- For every `k ≥ 2`, `kostochkaKConnGraph k` is `k`-vertex-connected. -/
theorem kostochkaKConnGraph_isVertexConnected {k : ℕ} (hk : 2 ≤ k) :
    (kostochkaKConnGraph k).IsVertexConnected k := by
  classical
  refine isVertexConnected_iff.mpr ⟨?_, fun s hs u v ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact_mod_cast (by omega : k + 1 ≤ 2 * k)
  · lift s to Finset (Fin (2 * k)) using Set.encard_lt_top_iff.1 (hs.trans (ENat.natCast_lt_top k))
    rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt] at hs
    let f₀ : Fin k → Fin (2 * k) := fun i ↦
      if i.val = 0 then ⟨1, by omega⟩ else ⟨k + (i.val - 1), by omega⟩
    have hf₀_inj : Function.Injective f₀ := by
      intro i j hij
      ext
      dsimp only [f₀] at hij
      split_ifs at hij with hi hj hj <;> simp only [Fin.mk.injEq] at hij <;> omega
    have hf₀_mid (i : Fin k) : 0 < (f₀ i).val ∧ (f₀ i).val + 1 < 2 * k := by
      dsimp only [f₀]; split_ifs <;> simp <;> omega
    have hf₀_adj (i : Fin k) : (kostochkaKConnGraph k).Adj ⟨0, by omega⟩ (f₀ i) := by
      rw [kostochkaKConnGraph_adj]
      dsimp only [f₀]
      split_ifs with hi
      · exact ⟨by simp [Fin.ext_iff], .inr (.inl ⟨rfl, .inl rfl⟩)⟩
      · exact ⟨by simp [Fin.ext_iff]; omega,
          .inr (.inl ⟨rfl, .inr ⟨by dsimp; omega, by dsimp; omega⟩⟩)⟩
    let f₁ : Fin k → Fin (2 * k) := fun i ↦
      if i.val + 1 = k then ⟨2 * k - 2, by omega⟩ else ⟨i.val + 1, by omega⟩
    have hf₁_inj : Function.Injective f₁ := by
      intro i j hij
      ext
      dsimp only [f₁] at hij
      split_ifs at hij with hi hj hj <;> simp only [Fin.mk.injEq] at hij <;> omega
    have hf₁_mid (i : Fin k) : 0 < (f₁ i).val ∧ (f₁ i).val + 1 < 2 * k := by
      dsimp only [f₁]; split_ifs <;> simp <;> omega
    have hf₁_adj (i : Fin k) : (kostochkaKConnGraph k).Adj ⟨2 * k - 1, by omega⟩ (f₁ i) := by
      rw [kostochkaKConnGraph_adj]
      dsimp only [f₁]
      split_ifs with hi
      · exact ⟨by simp [Fin.ext_iff]; omega,
          .inr (.inr (.inr (.inl ⟨Nat.sub_add_cancel (by omega),
            .inr (by change 2 * k - 2 + 2 = 2 * k; omega)⟩)))⟩
      · exact ⟨by simp [Fin.ext_iff]; omega,
          .inr (.inr (.inr (.inl ⟨Nat.sub_add_cancel (by omega),
            .inl ⟨by change 0 < i.val + 1; omega, by change i.val + 1 < k; omega⟩⟩)))⟩
    have hex_notMem {g : Fin k → Fin (2 * k)} (hg : Function.Injective g) :
        ∃ i : Fin k, g i ∉ s := by
      by_contra! hall
      have hcard : k ≤ s.card := by
        calc k = (Finset.univ : Finset (Fin k)).card := (Fintype.card_fin k).symm
          _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hg).symm
          _ ≤ s.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ ↦ hall i)
      omega
    have hto_mid (x : ↑(s : Set (Fin (2 * k)))ᶜ) :
        ∃ w : ↑(s : Set (Fin (2 * k)))ᶜ, 0 < w.1.val ∧ w.1.val + 1 < 2 * k ∧
          ((kostochkaKConnGraph k).induce sᶜ).Reachable x w := by
      by_cases hx0 : x.1.val = 0
      · obtain ⟨i, hi⟩ := hex_notMem hf₀_inj
        refine ⟨⟨f₀ i, hi⟩, (hf₀_mid i).1, (hf₀_mid i).2, (induce_adj.mpr ?_).reachable⟩
        simpa [Fin.ext_iff, hx0] using hf₀_adj i
      · by_cases hx1 : x.1.val + 1 = 2 * k
        · obtain ⟨i, hi⟩ := hex_notMem hf₁_inj
          refine ⟨⟨f₁ i, hi⟩, (hf₁_mid i).1, (hf₁_mid i).2, (induce_adj.mpr ?_).reachable⟩
          have hx_eq : x.1 = ⟨2 * k - 1, by omega⟩ :=
            Fin.ext (by change x.1.val = 2 * k - 1; omega)
          simpa [hx_eq] using hf₁_adj i
        · exact ⟨x, by omega, by omega, .rfl⟩
    obtain ⟨wu, hwu1, hwu2, hru⟩ := hto_mid u
    obtain ⟨wv, hwv1, hwv2, hrv⟩ := hto_mid v
    have hmid : ((kostochkaKConnGraph k).induce (s : Set (Fin (2 * k)))ᶜ).Reachable wu wv := by
      refine reachable_induce_of_adj_or_eq ?_
      by_cases heq : wu = wv
      · exact .inl heq
      · exact .inr ((kostochkaKConnGraph_adj _ _ _).mpr
          ⟨fun h ↦ heq (Subtype.ext h), .inl ⟨hwu1, hwu2, hwv1, hwv2⟩⟩)
    exact (hru.trans hmid).trans hrv.symm

/-- Every `0`–`2k-1` path in `kostochkaKConnGraph k` (`2 ≤ k`) aligned with
`kostochkaKConnSpinePath k` uses the initial edge `s(0, 1)` or the terminal edge
`s(2k-2, 2k-1)`. -/
theorem kostochkaKConnGraph_mem_edge_of_isAlignedWith {k : ℕ} (hk : 2 ≤ k)
    {Q : (kostochkaKConnGraph k).Walk ⟨0, by omega⟩ ⟨2 * k - 1, by omega⟩}
    (hQ : Q.IsPath) (hal : Walk.IsAlignedWith Q (kostochkaKConnSpinePath k (by omega))) :
    s(⟨0, by omega⟩, ⟨1, by omega⟩) ∈ Q.edges ∨
      s(⟨2 * k - 2, by omega⟩, ⟨2 * k - 1, by omega⟩) ∈ Q.edges := by
  by_contra! hnot
  rcases hnot with ⟨h01, h21⟩
  have hne_ends : (⟨0, by omega⟩ : Fin (2 * k)) ≠ ⟨2 * k - 1, by omega⟩ := by
    simp only [ne_eq, Fin.ext_iff]; omega
  obtain ⟨u, h0u, R, hQeq, h0u_edge, _⟩ := walk_cons_of_ne hne_ends Q
  have hu1 : u ≠ ⟨1, by omega⟩ := fun heq ↦ h01 (heq ▸ h0u_edge)
  have huk : k ≤ u.val ∧ u.val + 1 < 2 * k := by
    rw [kostochkaKConnGraph_adj] at h0u
    rcases h0u.2 with ⟨h0, -⟩ | ⟨-, h⟩ | ⟨hu0, -⟩ | ⟨h0, -⟩ | ⟨-, h⟩
    · simp at h0
    · exact h.resolve_left (fun h1 ↦ hu1 (Fin.ext h1))
    · exact (h0u.1 (Fin.ext hu0.symm)).elim
    · simp at h0; omega
    · rcases h with ⟨h0, -⟩ | h0
      · simp at h0
      · simp at h0; omega
  obtain ⟨v, hlv, _, hQr, hlv_edge, hvQr⟩ := walk_cons_of_ne hne_ends.symm Q.reverse
  have hvQ : v ∈ Q.support := by
    rwa [Walk.support_reverse, List.mem_reverse] at hvQr
  have hvedge : s(⟨2 * k - 1, by omega⟩, v) ∈ Q.edges := by
    simpa [Walk.edges_reverse] using hlv_edge
  have hv2 : v ≠ ⟨2 * k - 2, by omega⟩ := fun heq ↦ h21 (by
    rw [heq, Sym2.eq_swap] at hvedge
    exact hvedge)
  have hvk : 0 < v.val ∧ v.val < k := by
    rw [kostochkaKConnGraph_adj] at hlv
    rcases hlv.2 with ⟨_, hlt, -⟩ | ⟨h0, -⟩ | ⟨_, h⟩ | ⟨-, h⟩ | ⟨hv0, -⟩
    · dsimp at hlt; omega
    · dsimp at h0; omega
    · rcases h with h1 | ⟨-, h1⟩ <;> dsimp at h1 <;> omega
    · exact h.resolve_right (fun h2 ↦ hv2 (Fin.ext (Nat.eq_sub_of_add_eq h2)))
    · exact (hlv.1 (Fin.ext (Nat.eq_sub_of_add_eq hv0).symm)).elim
  have hvR : v ∈ R.support := by
    have hv' := hvQ
    rw [hQeq, Walk.support_cons, List.mem_cons] at hv'
    exact hv'.resolve_left (fun h ↦ by simp [Fin.ext_iff] at h; omega)
  have hvu : v ≠ u := fun h ↦ by subst h; omega
  have huv_Q : [u, v] <+ Q.support := by
    rw [hQeq, Walk.support_cons]
    exact (head_two_sublist_support R hvR hvu).trans (List.sublist_cons_self _ _)
  have hvu_spine : [v, u] <+ (kostochkaKConnSpinePath k (by omega)).support := by
    rw [support_kostochkaKConnSpinePath]
    have hlt := two_sublist_of_lt (l := List.finRange (2 * k)) (i := v.val) (j := u.val)
      (by omega) (by simp)
    simpa [List.getElem_finRange] using hlt
  have hvu_Q : [v, u] <+ Q.support :=
    Walk.isAlignedWith_def.mp hal hvQ (by rw [hQeq, Walk.support_cons]; simp) hvu_spine
  exact not_two_sublist_swap_of_nodup hQ.support_nodup hvu_Q huv_Q

/-- Every `0`–`2k-1` path in `kostochkaKConnGraph k` (`2 ≤ k`) aligned with
`kostochkaKConnSpinePath k` contains vertex `1` or vertex `2k - 2`. -/
theorem kostochkaKConnGraph_mem_support_of_isAlignedWith {k : ℕ} (hk : 2 ≤ k)
    {Q : (kostochkaKConnGraph k).Walk ⟨0, by omega⟩ ⟨2 * k - 1, by omega⟩}
    (hQ : Q.IsPath) (hal : Walk.IsAlignedWith Q (kostochkaKConnSpinePath k (by omega))) :
    (⟨1, by omega⟩ : Fin (2 * k)) ∈ Q.support ∨
      (⟨2 * k - 2, by omega⟩ : Fin (2 * k)) ∈ Q.support := by
  rcases kostochkaKConnGraph_mem_edge_of_isAlignedWith hk hQ hal with he | he
  · exact .inl (Q.snd_mem_support_of_mem_edges he)
  · exact .inr (Q.fst_mem_support_of_mem_edges he)

private lemma not_exists_three_aligned_kostochkaKConnGraph_aux {k : ℕ} (hk : 2 ≤ k) :
    ¬∃ Q : Fin 3 → (kostochkaKConnGraph k).Walk ⟨0, by omega⟩ ⟨2 * k - 1, by omega⟩,
      (∀ i, (Q i).IsPath) ∧
        Pairwise (fun i j ↦ (Q i).InternallyDisjoint (Q j)) ∧
        ∀ i, Walk.IsAlignedWith (Q i) (kostochkaKConnSpinePath k (by omega)) := by
  rintro ⟨Q, hpath, hdisj, hal⟩
  have hshare1 {i j : Fin 3} (hij : i ≠ j)
      (hi : (⟨1, by omega⟩ : Fin (2 * k)) ∈ (Q i).support)
      (hj : (⟨1, by omega⟩ : Fin (2 * k)) ∈ (Q j).support) : False := by
    rcases Walk.internallyDisjoint_def.mp (hdisj hij) _ hi hj with h | h
    · simp [Fin.ext_iff] at h
    · simp [Fin.ext_iff] at h; omega
  have hshare2 {i j : Fin 3} (hij : i ≠ j)
      (hi : (⟨1, by omega⟩ : Fin (2 * k)) ∉ (Q i).support)
      (hj : (⟨1, by omega⟩ : Fin (2 * k)) ∉ (Q j).support) : False := by
    have hi2 :=
      (kostochkaKConnGraph_mem_support_of_isAlignedWith hk (hpath i) (hal i)).resolve_left hi
    have hj2 :=
      (kostochkaKConnGraph_mem_support_of_isAlignedWith hk (hpath j) (hal j)).resolve_left hj
    rcases Walk.internallyDisjoint_def.mp (hdisj hij) _ hi2 hj2 with h | h
    · simp [Fin.ext_iff] at h; omega
    · simp [Fin.ext_iff] at h; omega
  by_cases h0 : (⟨1, by omega⟩ : Fin (2 * k)) ∈ (Q 0).support <;>
    by_cases h1 : (⟨1, by omega⟩ : Fin (2 * k)) ∈ (Q 1).support <;>
    by_cases h2 : (⟨1, by omega⟩ : Fin (2 * k)) ∈ (Q 2).support
  · exact hshare1 (by decide) h0 h1
  · exact hshare1 (by decide) h0 h1
  · exact hshare1 (by decide) h0 h2
  · exact hshare2 (by decide) h1 h2
  · exact hshare1 (by decide) h1 h2
  · exact hshare2 (by decide) h0 h2
  · exact hshare2 (by decide) h0 h1
  · exact hshare2 (by decide) h0 h1

/-- For `k ≥ 2`, `kostochkaKConnGraph k` has no three distinct internally disjoint `0`–`2k-1`
paths all aligned with `kostochkaKConnSpinePath k`. -/
theorem not_exists_three_aligned_internallyDisjoint_kostochkaKConnGraph {k : ℕ} (hk : 2 ≤ k) :
    ¬∃ Q : Fin 3 → (kostochkaKConnGraph k).Walk ⟨0, by omega⟩ ⟨2 * k - 1, by omega⟩,
      Function.Injective Q ∧ (∀ i, (Q i).IsPath) ∧
        Pairwise (fun i j ↦ (Q i).InternallyDisjoint (Q j)) ∧
        ∀ i, Walk.IsAlignedWith (Q i) (kostochkaKConnSpinePath k (by omega)) :=
  fun ⟨Q, _, hpath, hdisj, hal⟩ ↦
    not_exists_three_aligned_kostochkaKConnGraph_aux hk ⟨Q, hpath, hdisj, hal⟩

/-- `Walk.AreInternallyDisjoint` form of
`not_exists_three_aligned_internallyDisjoint_kostochkaKConnGraph`. -/
theorem not_exists_three_aligned_areInternallyDisjoint_kostochkaKConnGraph {k : ℕ} (hk : 2 ≤ k) :
    ¬∃ Q : Fin 3 → (kostochkaKConnGraph k).Walk ⟨0, by omega⟩ ⟨2 * k - 1, by omega⟩,
      (∀ i, (Q i).IsPath) ∧
        Pairwise (fun i j ↦ Walk.AreInternallyDisjoint (Q i) (Q j)) ∧
        ∀ i, Walk.IsAlignedWith (Q i) (kostochkaKConnSpinePath k (by omega)) := by
  rintro ⟨Q, hpath, hdisj, hal⟩
  refine not_exists_three_aligned_kostochkaKConnGraph_aux hk ⟨Q, hpath, fun i j hij ↦ ?_, hal⟩
  exact ((hpath i).areInternallyDisjoint_iff (hpath j) (by simp [Fin.ext_iff]; omega)).mp
    (hdisj hij) |>.2

/-- The `10`-vertex `5`-connected graph from Figure 1, specialized at
`k = 5`. -/
abbrev kostochkaFiveConnGraph : SimpleGraph (Fin (2 * 5)) := kostochkaKConnGraph 5

/-- The `10`-vertex graph `kostochkaFiveConnGraph` (Figure 1 `\label{aligned3}`) is
`5`-connected. -/
theorem kostochkaFiveConnGraph_isVertexConnected_five :
    kostochkaFiveConnGraph.IsVertexConnected 5 :=
  kostochkaKConnGraph_isVertexConnected (k := 5) (by decide)

/-- `kostochkaFiveConnGraph` (Figure 1 `\label{aligned3}`) has no three internally disjoint `0`–`9`
paths all aligned with `kostochkaKConnSpinePath 5`. -/
theorem not_exists_three_aligned_kostochkaFiveConnGraph :
    ¬∃ Q : Fin 3 → kostochkaFiveConnGraph.Walk 0 9,
      Function.Injective Q ∧ (∀ i, (Q i).IsPath) ∧
        Pairwise (fun i j ↦ (Q i).InternallyDisjoint (Q j)) ∧
        ∀ i, Walk.IsAlignedWith (Q i) (kostochkaKConnSpinePath 5 (by decide)) :=
  not_exists_three_aligned_internallyDisjoint_kostochkaKConnGraph (k := 5) (by decide)

/-- For every integer `k ≥ 1` (Remark 3, `diracnote4.tex:136-138`), there exist a
`k`-vertex-connected graph `G` and an `x`–`y` path `P` such that `G` has no three distinct
internally disjoint `x`–`y` paths all aligned with `P`. -/
theorem exists_kConnected_not_exists_three_aligned_paths {k : ℕ} (hk : 1 ≤ k) :
    ∃ (V : Type) (G : SimpleGraph V) (x y : V) (P : G.Walk x y),
      x ≠ y ∧ G.IsVertexConnected k ∧ P.IsPath ∧
        ¬∃ Q : Fin 3 → G.Walk x y,
          Function.Injective Q ∧ (∀ i, (Q i).IsPath) ∧
            Pairwise (fun i j ↦ (Q i).InternallyDisjoint (Q j)) ∧
            ∀ i, Walk.IsAlignedWith (Q i) P := by
  by_cases hk1 : k = 1
  · subst hk1
    let hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    refine ⟨Fin 2, (⊤ : SimpleGraph (Fin 2)), 0, 1, hadj.toWalk, by decide,
      isVertexConnected_top_iff.mpr (by rw [ENat.card_eq_coe_fintype_card]; decide),
      hadj.isPath_toWalk, fun ⟨Q, hinj, hpath, _, _⟩ ↦ ?_⟩
    have huniq : ∀ W : (⊤ : SimpleGraph (Fin 2)).Walk 0 1, W.IsPath → W = hadj.toWalk := by
      intro W hW
      cases W with
      | @cons _ w _ h0w R =>
        have hw : w = 1 := Fin.ext (by
          have := w.isLt; have hne : w.val ≠ 0 := fun h ↦ h0w.ne (Fin.ext h.symm); omega)
        subst hw
        cases R with
        | nil => rfl
        | @cons _ z _ h1z R' =>
          have hz : z = 0 := Fin.ext (by
            have := z.isLt
            have hne : z.val ≠ 1 := fun h ↦ h1z.ne (Fin.ext (by simpa using h.symm))
            omega)
          subst hz
          exact (((Walk.cons_isPath_iff h0w _).mp hW).2 (by simp)).elim
    exact absurd ((huniq (Q 0) (hpath 0)).trans (huniq (Q 1) (hpath 1)).symm)
      (hinj.ne (by decide))
  · have hk2 : 2 ≤ k := by omega
    exact ⟨Fin (2 * k), kostochkaKConnGraph k, ⟨0, by omega⟩, ⟨2 * k - 1, by omega⟩,
      kostochkaKConnSpinePath k hk, by simp [Fin.ext_iff]; omega,
      kostochkaKConnGraph_isVertexConnected hk2, kostochkaKConnSpinePath_isPath k hk,
      not_exists_three_aligned_internallyDisjoint_kostochkaKConnGraph hk2⟩

/-- `Walk.AreInternallyDisjoint` form of `exists_kConnected_not_exists_three_aligned_paths`. -/
theorem exists_kConnected_not_exists_three_aligned_areInternallyDisjoint_paths
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ (V : Type) (G : SimpleGraph V) (x y : V) (P : G.Walk x y),
      x ≠ y ∧ G.IsVertexConnected k ∧ P.IsPath ∧
        ¬∃ Q : Fin 3 → G.Walk x y,
          (∀ i, (Q i).IsPath) ∧
            Pairwise (fun i j ↦ Walk.AreInternallyDisjoint (Q i) (Q j)) ∧
            ∀ i, Walk.IsAlignedWith (Q i) P := by
  obtain ⟨V, G, x, y, P, hxy, hconn, hP, hno⟩ :=
    exists_kConnected_not_exists_three_aligned_paths hk
  refine ⟨V, G, x, y, P, hxy, hconn, hP, fun ⟨Q, hpath, hdisj, hal⟩ ↦ hno ?_⟩
  refine ⟨Q, fun i j hij ↦ ?_, hpath, fun i j hij ↦ ?_, hal⟩
  · by_contra hne
    exact (((hpath i).areInternallyDisjoint_iff (hpath j) hxy).mp (hdisj hne)).1 hij
  · exact (((hpath i).areInternallyDisjoint_iff (hpath j) hxy).mp (hdisj hij)).2

end RemarkThree

end Papers.arxiv_2212_06897
