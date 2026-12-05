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
# Zero-Aligned Menger Paths in `k`-Connected Graphs (Remark 4)

We formalize the `k`-connected counterexample family from Kostochka, Luo, and McCourt
(`arXiv:2212.06897v2`, Section 1, Remark 4, `diracnote4.tex:162-176`, and Figure 2
`\label{alignedpath1}` `alignedpath1.pdf`) under standard Lean axioms. For every integer
`k ≥ 3`, there exist a `k`-vertex-connected graph `G` with distinct vertices `x ≠ y` and an
`x`–`y` path `P` such that among *every* family of `k` internally disjoint `x`–`y` paths
guaranteed by Menger's Theorem, **zero** of them are aligned with `P`.

In `kostochkaZeroAlignedGraph k` (`V = Fin 2 ⊕ (Fin (2 * k) × Fin k)`), the `2k` columns
`Fin (2 * k)` induce cliques `K_k`, consecutive columns are joined by horizontal matchings along
each row `j : Fin k`, `.inl 0` (`x`) joins column `0`, and `.inl 1` (`y`) joins column
`2k - 1`. This graph is `k`-connected and admits the `k` row paths `kostochkaZeroAlignedRowPath`
as its unique family of `k` internally disjoint `x`–`y` paths, while an explicit `x`–`y` path
(`kostochkaZeroAlignedSpineThree`, Hamiltonian for `k = 3`; `kostochkaZeroAlignedSpine k hk` for
`k ≥ 3`) traverses every row in reverse order across at least one edge.

## Main declarations

* `kostochkaZeroAlignedGraph`, `kostochkaZeroAlignedGraph_adj`,
  `instDecidableRelKostochkaZeroAlignedGraphAdj`, `kostochkaZeroAlignedRowPath`,
  `support_kostochkaZeroAlignedRowPath`, `kostochkaZeroAlignedRowPath_isPath`.
* `kostochkaZeroAlignedGraph_isVertexConnected`, `kostochkaZeroAlignedGraph_unique_paths`.
* `kostochkaZeroAlignedThreeGraph`, `kostochkaZeroAlignedThreeGraph_isVertexConnected_three`,
  `kostochkaZeroAlignedSpineThree`, `kostochkaZeroAlignedSpineThree_isPath`,
  `not_isAlignedWith_rowPath_kostochkaZeroAlignedSpineThree`,
  `zero_aligned_of_three_internallyDisjoint_kostochkaZeroAlignedThreeGraph`,
  `zero_aligned_of_three_areInternallyDisjoint_kostochkaZeroAlignedThreeGraph`.
* `kostochkaZeroAlignedSpine`, `kostochkaZeroAlignedSpine_isPath`,
  `not_isAlignedWith_rowPath_kostochkaZeroAlignedSpine`,
  `exists_kConnected_zero_aligned_menger_paths`,
  `exists_kConnected_zero_aligned_areInternallyDisjoint_paths`.
-/

public section

namespace Papers.arxiv_2212_06897

open SimpleGraph
open scoped List

/-! ### List, modular arithmetic, and walk helpers -/

private lemma not_two_sublist_swap_of_nodup {α : Type*} {l : List α} (hl : l.Nodup) {u v : α}
    (h₁ : [u, v] <+ l) (h₂ : [v, u] <+ l) : False := by
  induction l with
  | nil => cases h₁
  | cons a t ih =>
    obtain ⟨hat, ht⟩ := List.nodup_cons.mp hl
    rcases List.sublist_cons_iff.mp h₁ with h₁t | ⟨_, h₁eq, h₁sub⟩
    · rcases List.sublist_cons_iff.mp h₂ with h₂t | ⟨_, h₂eq, _⟩
      · exact ih ht h₁t h₂t
      · obtain rfl := (List.cons.inj h₂eq).1; exact hat (h₁t.subset (by simp))
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h₁eq
      rcases List.sublist_cons_iff.mp h₂ with h₂t | ⟨_, h₂eq, _⟩
      · exact hat (h₂t.subset (by simp))
      · obtain rfl := (List.cons.inj h₂eq).1; exact hat (List.singleton_sublist.mp h₁sub)

private lemma two_sublist_of_lt {α : Type*} {l : List α} {i j : ℕ}
    (hi : i < j) (hj : j < l.length) : [l[i], l[j]] <+ l := by
  induction l generalizing i j with
  | nil => simp at hj
  | cons a t ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ _ => exact List.cons_sublist_cons.mpr (List.singleton_sublist.mpr (List.getElem_mem _))
    | succ _ =>
      cases j with
      | zero => omega
      | succ _ =>
        exact (ih (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)).trans
          (List.sublist_cons_self _ _)

private lemma two_sublist_finRange {n i₁ i₂ : ℕ} (h₁ : i₁ < i₂) (h₂ : i₂ < n) :
    [(⟨i₁, by omega⟩ : Fin n), ⟨i₂, h₂⟩] <+ List.finRange n := by
  have hlt := two_sublist_of_lt (l := List.finRange n) h₁ (by simpa using h₂)
  simpa [List.getElem_finRange] using hlt

private lemma mod_add_ne_of_lt {k a d : ℕ} (hd1 : 1 ≤ d) (hd : d < k) :
    (a + d) % k ≠ a % k := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt hd]
  intro h
  by_cases hlt : a % k + d < k
  · rw [Nat.mod_eq_of_lt hlt] at h; omega
  · have hmod_lt : a % k < k := Nat.mod_lt a (by omega)
    have hsub : a % k + d - k < k := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub] at h; omega

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by omega
private lemma fin3_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by omega

private lemma walk_loop_isPath_eq_nil {V : Type*} {G : SimpleGraph V} {a : V}
    {W : G.Walk a a} (hW : W.IsPath) : W = Walk.nil := by
  cases W with
  | nil => rfl
  | cons h W' => exact absurd W'.end_mem_support ((Walk.cons_isPath_iff h W').mp hW).2

/-! ### Graph construction `H_k` (`kostochkaZeroAlignedGraph k`) -/

/-- The `(2k^2 + 2)`-vertex graph `H_k` from Remark 4 (`diracnote4.tex:166-175`):
`.inl 0` is `x`, `.inl 1` is `y`, and `.inr (i, j)` represents `v_{i+1, j+1}` for
`i : Fin (2 * k)` and `j : Fin k`. Each column `i` induces a clique `K_k`, consecutive columns
are joined horizontally along each row `j`, `x` joins column `0`, and `y` joins `2k - 1`. -/
def kostochkaZeroAlignedGraph (k : ℕ) : SimpleGraph (Fin 2 ⊕ (Fin (2 * k) × Fin k)) where
  Adj u v := u ≠ v ∧ match u, v with
    | .inl 0, .inr (i, _) => i.val = 0
    | .inr (i, _), .inl 0 => i.val = 0
    | .inl 1, .inr (i, _) => i.val + 1 = 2 * k
    | .inr (i, _), .inl 1 => i.val + 1 = 2 * k
    | .inr (i₁, j₁), .inr (i₂, j₂) =>
        (i₁ = i₂ ∧ j₁ ≠ j₂) ∨ (j₁ = j₂ ∧ (i₁.val + 1 = i₂.val ∨ i₂.val + 1 = i₁.val))
    | _, _ => False
  symm := ⟨fun u v ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases u with a | ⟨i₁, j₁⟩ <;> rcases v with b | ⟨i₂, j₂⟩
    · rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;> simp at h
    · rcases fin2_cases a with rfl | rfl <;> simpa using h
    · rcases fin2_cases b with rfl | rfl <;> simpa using h
    · rcases h with ⟨rfl, hj⟩ | ⟨rfl, hi⟩
      · exact .inl ⟨rfl, hj.symm⟩
      · exact .inr ⟨rfl, hi.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `kostochkaZeroAlignedGraph k`. -/
@[simp, grind =] theorem kostochkaZeroAlignedGraph_adj (k : ℕ)
    (u v : Fin 2 ⊕ (Fin (2 * k) × Fin k)) :
    (kostochkaZeroAlignedGraph k).Adj u v ↔ u ≠ v ∧ match u, v with
      | .inl 0, .inr (i, _) => i.val = 0
      | .inr (i, _), .inl 0 => i.val = 0
      | .inl 1, .inr (i, _) => i.val + 1 = 2 * k
      | .inr (i, _), .inl 1 => i.val + 1 = 2 * k
      | .inr (i₁, j₁), .inr (i₂, j₂) =>
          (i₁ = i₂ ∧ j₁ ≠ j₂) ∨ (j₁ = j₂ ∧ (i₁.val + 1 = i₂.val ∨ i₂.val + 1 = i₁.val))
      | _, _ => False := Iff.rfl

/-- Decidability of adjacency in `kostochkaZeroAlignedGraph k`. -/
instance instDecidableRelKostochkaZeroAlignedGraphAdj (k : ℕ) :
    DecidableRel (kostochkaZeroAlignedGraph k).Adj
  | .inl a, .inl b => isFalse fun h ↦ by
      rw [kostochkaZeroAlignedGraph_adj] at h
      rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;> simp at h
  | .inl a, .inr (i, _) =>
      decidable_of_iff ((a = 0 ∧ i.val = 0) ∨ (a = 1 ∧ i.val + 1 = 2 * k)) <| by
        rw [kostochkaZeroAlignedGraph_adj]; rcases fin2_cases a with rfl | rfl <;> simp
  | .inr (i, _), .inl b =>
      decidable_of_iff ((b = 0 ∧ i.val = 0) ∨ (b = 1 ∧ i.val + 1 = 2 * k)) <| by
        rw [kostochkaZeroAlignedGraph_adj]; rcases fin2_cases b with rfl | rfl <;> simp
  | .inr (i₁, j₁), .inr (i₂, j₂) =>
      decidable_of_iff ((i₁ = i₂ ∧ j₁ ≠ j₂) ∨
          (j₁ = j₂ ∧ (i₁.val + 1 = i₂.val ∨ i₂.val + 1 = i₁.val))) <| by
        rw [kostochkaZeroAlignedGraph_adj]
        refine ⟨fun h ↦ ⟨fun heq ↦ ?_, h⟩, fun h ↦ h.2⟩
        obtain ⟨hi, hj⟩ := Prod.mk.inj (Sum.inr.inj heq)
        rcases h with ⟨-, hne⟩ | ⟨-, hi' | hi'⟩
        · exact hne hj
        · have := congrArg Fin.val hi; omega
        · have := congrArg Fin.val hi; omega

private lemma adj_inl_zero {k : ℕ} (hk : 1 ≤ k) (j : Fin k) :
    (kostochkaZeroAlignedGraph k).Adj (.inl 0) (.inr (⟨0, by omega⟩, j)) := by
  rw [kostochkaZeroAlignedGraph_adj]; exact ⟨by simp, rfl⟩

private lemma adj_inl_one {k : ℕ} (hk : 1 ≤ k) (j : Fin k) :
    (kostochkaZeroAlignedGraph k).Adj (.inr (⟨2 * k - 1, by omega⟩, j)) (.inl 1) := by
  rw [kostochkaZeroAlignedGraph_adj]; exact ⟨by simp, by change 2 * k - 1 + 1 = 2 * k; omega⟩

private lemma adj_horiz {k : ℕ} {i₁ i₂ : Fin (2 * k)} (h : i₁.val + 1 = i₂.val) (j : Fin k) :
    (kostochkaZeroAlignedGraph k).Adj (.inr (i₁, j)) (.inr (i₂, j)) := by
  rw [kostochkaZeroAlignedGraph_adj]
  refine ⟨fun heq ↦ ?_, .inr ⟨rfl, .inl h⟩⟩
  have := congrArg Fin.val (Prod.mk.inj (Sum.inr.inj heq)).1; omega

private lemma adj_vert {k : ℕ} (i : Fin (2 * k)) {j₁ j₂ : Fin k} (h : j₁ ≠ j₂) :
    (kostochkaZeroAlignedGraph k).Adj (.inr (i, j₁)) (.inr (i, j₂)) := by
  rw [kostochkaZeroAlignedGraph_adj]
  exact ⟨fun heq ↦ h (Prod.mk.inj (Sum.inr.inj heq)).2, .inl ⟨rfl, h⟩⟩

/-! ### Horizontal row paths `P_j` -/

private def rowSuffixWalk (k : ℕ) (j : Fin k) :
    ∀ d m : ℕ, (hm : m + d + 1 = 2 * k) →
      (kostochkaZeroAlignedGraph k).Walk (.inr (⟨m, by omega⟩, j)) (.inl 1)
  | 0, m, hm => Walk.cons (by rw [kostochkaZeroAlignedGraph_adj]; exact ⟨by simp, by dsimp; omega⟩)
      .nil
  | d + 1, m, hm => Walk.cons (adj_horiz rfl j) (rowSuffixWalk k j d (m + 1) (by omega))

private lemma support_rowSuffixWalk (k : ℕ) (j : Fin k) :
    ∀ (d m : ℕ) (hm : m + d + 1 = 2 * k),
      (rowSuffixWalk k j d m hm).support =
        (List.finRange (d + 1)).map (fun t ↦ .inr (⟨m + t.val, by omega⟩, j)) ++ [.inl 1]
  | 0, m, hm => by simp [rowSuffixWalk, List.finRange_succ]
  | d + 1, m, hm => by
    have ih := support_rowSuffixWalk k j d (m + 1) (by omega)
    rw [rowSuffixWalk, Walk.support_cons, ih]
    conv_rhs => rw [List.finRange_succ, List.map_cons, List.map_map]
    simp only [Fin.val_zero, Nat.add_zero, List.cons_append, List.cons.injEq, true_and,
      List.append_cancel_right_eq, Function.comp_def, Fin.val_succ]
    refine List.map_congr_left fun t _ ↦ ?_
    congr 2; exact Fin.ext (by dsimp; omega)

private lemma map_finRange_zero_add {k : ℕ} (j : Fin k) :
    ∀ (n : ℕ) (hn : n = 2 * k),
      (List.finRange n).map (fun t ↦
          (.inr (⟨0 + t.val, by omega⟩, j) : Fin 2 ⊕ (Fin (2 * k) × Fin k))) =
        (List.finRange (2 * k)).map (fun i ↦ .inr (i, j))
  | _, rfl => by simp

/-- The `j`-th horizontal `x`–`y` row path `P_{j+1}` in `kostochkaZeroAlignedGraph k`. -/
def kostochkaZeroAlignedRowPath (k : ℕ) (hk : 1 ≤ k) (j : Fin k) :
    (kostochkaZeroAlignedGraph k).Walk (.inl 0) (.inl 1) :=
  Walk.cons (adj_inl_zero hk j) (rowSuffixWalk k j (2 * k - 1) 0 (by omega))

/-- Vertex support of `kostochkaZeroAlignedRowPath k hk j`. -/
@[simp] theorem support_kostochkaZeroAlignedRowPath (k : ℕ) (hk : 1 ≤ k) (j : Fin k) :
    (kostochkaZeroAlignedRowPath k hk j).support =
      [.inl 0] ++ (List.finRange (2 * k)).map (fun i ↦ .inr (i, j)) ++ [.inl 1] := by
  rw [kostochkaZeroAlignedRowPath, Walk.support_cons, support_rowSuffixWalk,
    map_finRange_zero_add j (2 * k - 1 + 1) (by omega)]
  simp

/-- Each row walk `kostochkaZeroAlignedRowPath k hk j` is a simple path. -/
theorem kostochkaZeroAlignedRowPath_isPath (k : ℕ) (hk : 1 ≤ k) (j : Fin k) :
    (kostochkaZeroAlignedRowPath k hk j).IsPath := by
  rw [Walk.isPath_def, support_kostochkaZeroAlignedRowPath]
  have hmid : ((List.finRange (2 * k)).map (fun i ↦
      (.inr (i, j) : Fin 2 ⊕ (Fin (2 * k) × Fin k)))).Nodup :=
    (List.nodup_finRange (2 * k)).map fun a b h ↦ (Prod.mk.inj (Sum.inr.inj h)).1
  rw [List.append_assoc, List.singleton_append, List.nodup_cons]
  refine ⟨by simp, (List.nodup_append).mpr ⟨hmid, List.nodup_singleton _, ?_⟩⟩
  intro w hw₁ b hb hne
  rcases List.mem_map.mp hw₁ with ⟨_, -, rfl⟩
  rcases List.mem_singleton.mp hb with rfl; cases hne

private lemma two_sublist_rowPath_support {k : ℕ} (hk : 1 ≤ k) (j : Fin k) {i₁ i₂ : ℕ}
    (h₁ : i₁ < i₂) (h₂ : i₂ < 2 * k) :
    [.inr (⟨i₁, by omega⟩, j), .inr (⟨i₂, h₂⟩, j)] <+
      (kostochkaZeroAlignedRowPath k hk j).support := by
  rw [support_kostochkaZeroAlignedRowPath]
  have hsub := (two_sublist_finRange h₁ h₂).map (fun i ↦ (.inr (i, j) : Fin 2 ⊕ _))
  simpa using (hsub.trans (List.sublist_append_left _ [.inl 1])).trans (List.sublist_cons_self _ _)

/-! ### `k`-vertex-connectivity of `kostochkaZeroAlignedGraph k` -/

/-- For every `k ≥ 1`, `kostochkaZeroAlignedGraph k` is `k`-vertex-connected. -/
theorem kostochkaZeroAlignedGraph_isVertexConnected {k : ℕ} (hk : 1 ≤ k) :
    (kostochkaZeroAlignedGraph k).IsVertexConnected k := by
  classical
  refine isVertexConnected_iff.mpr ⟨?_, fun s hs u v ↦ ?_⟩
  · simp only [ENat.card_eq_coe_fintype_card, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin]
    have hmul : 2 * k ≤ (2 * k) * k := Nat.le_mul_of_pos_right (2 * k) hk
    exact_mod_cast (by omega : k + 1 ≤ 2 + (2 * k) * k)
  · lift s to Finset (Fin 2 ⊕ (Fin (2 * k) × Fin k)) using
      Set.encard_lt_top_iff.1 (hs.trans (ENat.natCast_lt_top k))
    rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt] at hs
    let rowOf : Fin 2 ⊕ (Fin (2 * k) × Fin k) → Finset (Fin k)
      | .inl _ => ∅
      | .inr (_, j) => {j}
    let badRows : Finset (Fin k) := s.biUnion rowOf
    have hbad : badRows.card ≤ s.card := by
      calc badRows.card
        _ ≤ ∑ w ∈ s, (rowOf w).card := Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ s, 1 := Finset.sum_le_sum fun w _ ↦ by cases w <;> simp [rowOf]
        _ = s.card := by simp
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin k, j₀ ∉ badRows := by
      by_contra! hall
      have hcard : k ≤ badRows.card := by
        calc k = (Finset.univ : Finset (Fin k)).card := (Fintype.card_fin k).symm
          _ ≤ badRows.card := Finset.card_le_card fun j _ ↦ hall j
      omega
    have hrow_free (i : Fin (2 * k)) :
        (.inr (i, j₀) : Fin 2 ⊕ (Fin (2 * k) × Fin k)) ∉ s := fun his ↦
      hj₀ (Finset.mem_biUnion.mpr ⟨.inr (i, j₀), his, Finset.mem_singleton_self j₀⟩)
    let base : ↑(s : Set (Fin 2 ⊕ (Fin (2 * k) × Fin k)))ᶜ :=
      ⟨.inr (⟨0, by omega⟩, j₀), hrow_free ⟨0, by omega⟩⟩
    have hrow_reach : ∀ (m : ℕ) (hm : m < 2 * k),
        ((kostochkaZeroAlignedGraph k).induce (s : Set _)ᶜ).Reachable base
          ⟨.inr (⟨m, hm⟩, j₀), hrow_free ⟨m, hm⟩⟩ := by
      intro m; induction m with
      | zero => intro _; exact .rfl
      | succ m ih =>
        intro hm; exact (ih (by omega)).trans (induce_adj.mpr (adj_horiz rfl j₀)).reachable
    have hreach_base (w : ↑(s : Set (Fin 2 ⊕ (Fin (2 * k) × Fin k)))ᶜ) :
        ((kostochkaZeroAlignedGraph k).induce (s : Set _)ᶜ).Reachable base w := by
      rcases hw : w.1 with a | ⟨i, j⟩
      · rcases fin2_cases a with rfl | rfl
        · exact (induce_adj.mpr (hw ▸ adj_inl_zero hk j₀)).reachable.symm
        · refine (hrow_reach (2 * k - 1) (by omega)).trans (induce_adj.mpr ?_).reachable
          exact hw ▸ adj_inl_one hk j₀
      · by_cases hjj : j = j₀
        · subst hjj
          have : w = ⟨.inr (⟨i.val, i.isLt⟩, j), hrow_free ⟨i.val, i.isLt⟩⟩ :=
            Subtype.ext (by simp [hw])
          exact this ▸ hrow_reach i.val i.isLt
        · refine (hrow_reach i.val i.isLt).trans (induce_adj.mpr ?_).reachable
          exact hw ▸ adj_vert i (Ne.symm hjj)
    exact (hreach_base u).symm.trans (hreach_base v)

/-! ### Uniqueness of `k` internally disjoint `x`–`y` paths -/

private def colIdx (k : ℕ) : Fin 2 ⊕ (Fin (2 * k) × Fin k) → ℕ
  | .inl a => if a = 0 then 0 else 2 * k + 1
  | .inr (i, _) => i.val + 1

private lemma colIdx_adj_le {k : ℕ} {u v : Fin 2 ⊕ (Fin (2 * k) × Fin k)}
    (h : (kostochkaZeroAlignedGraph k).Adj u v) : colIdx k v ≤ colIdx k u + 1 := by
  rw [kostochkaZeroAlignedGraph_adj] at h
  rcases u with a | ⟨i₁, j₁⟩ <;> rcases v with b | ⟨i₂, j₂⟩
  · rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;> simp at h
  · rcases fin2_cases a with rfl | rfl
    · have hi : i₂.val = 0 := h.2; simp [colIdx, hi]
    · have hi : i₂.val + 1 = 2 * k := h.2; simp [colIdx]; omega
  · rcases fin2_cases b with rfl | rfl
    · have hi : i₁.val = 0 := h.2; simp [colIdx, hi]
    · have hi : i₁.val + 1 = 2 * k := h.2; simp [colIdx]; omega
  · rcases h.2 with ⟨rfl, -⟩ | ⟨rfl, hi | hi⟩ <;> simp [colIdx] <;> omega

private lemma exists_mem_support_colIdx_eq {k : ℕ} {a b : Fin 2 ⊕ (Fin (2 * k) × Fin k)}
    (W : (kostochkaZeroAlignedGraph k).Walk a b) {m : ℕ} (ha : colIdx k a ≤ m)
    (hb : m ≤ colIdx k b) : ∃ w ∈ W.support, colIdx k w = m := by
  induction W with
  | nil => exact ⟨_, Walk.start_mem_support _, by omega⟩
  | @cons a c b hadj W' ih =>
    by_cases hma : m = colIdx k a
    · exact ⟨a, Walk.start_mem_support _, hma.symm⟩
    · obtain ⟨w, hw, hwm⟩ := ih (by have := colIdx_adj_le hadj; omega) hb
      exact ⟨w, List.mem_cons_of_mem _ hw, hwm⟩

private lemma rowSuffix_support_eq {k : ℕ} (c : Fin (2 * k) → Fin k) :
    ∀ (d m : ℕ) (hm : m + d + 1 = 2 * k) (j₀ : Fin k)
      (W : (kostochkaZeroAlignedGraph k).Walk (.inr (⟨m, by omega⟩, j₀)) (.inl 1)),
      W.IsPath → .inl 0 ∉ W.support →
        (∀ (i : Fin (2 * k)) (j : Fin k), .inr (i, j) ∈ W.support → m ≤ i.val) →
        (∀ (i : Fin (2 * k)) (j : Fin k), .inr (i, j) ∈ W.support → j = c i) →
        W.support =
          (List.finRange (d + 1)).map (fun t ↦ .inr (⟨m + t.val, by omega⟩, j₀)) ++ [.inl 1]
  | d, m, hm, j₀, W, hW, h0, hge, hcol => by
    have hj₀ : j₀ = c ⟨m, by omega⟩ := hcol ⟨m, by omega⟩ j₀ W.start_mem_support
    cases W with
    | @cons _ v _ hadj W' =>
      obtain ⟨hW', hhead⟩ := (Walk.cons_isPath_iff hadj W').mp hW
      have hadj' := (kostochkaZeroAlignedGraph_adj k _ _).mp hadj
      rcases v with b | ⟨i', j'⟩
      · rcases fin2_cases b with rfl | rfl
        · exact absurd (List.mem_cons_of_mem _ W'.start_mem_support) h0
        · have hm1 : m + 1 = 2 * k := hadj'.2
          obtain rfl : d = 0 := by omega
          rw [walk_loop_isPath_eq_nil hW']; simp [List.finRange_succ]
      · have hv_mem : (.inr (i', j') : Fin 2 ⊕ (Fin (2 * k) × Fin k)) ∈
            (Walk.cons hadj W').support := List.mem_cons_of_mem _ W'.start_mem_support
        have hj' : j' = c i' := hcol i' j' hv_mem
        have hmle : m ≤ i'.val := hge i' j' hv_mem
        rcases hadj'.2 with ⟨hi', hne⟩ | ⟨hjeq, hi_adj⟩
        · exact (hne (by rw [hj', ← hi', ← hj₀])).elim
        · have him : i'.val = m + 1 := by
            rcases hi_adj with h1 | h1; exacts [h1.symm, by dsimp at h1; omega]
          obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
          have hm_lt : m + 1 < 2 * k := by omega
          have hi'_eq : i' = ⟨m + 1, hm_lt⟩ := Fin.ext him
          subst hi'_eq; subst j'
          have ih := rowSuffix_support_eq c d' (m + 1) (by omega) j₀ W' hW'
            (fun h ↦ h0 (List.mem_cons_of_mem _ h))
            (fun i j hij ↦ by
              have hle := hge i j (List.mem_cons_of_mem _ hij)
              by_cases him_eq : i.val = m
              · exfalso; apply hhead
                have hi_eq : i = ⟨m, by omega⟩ := Fin.ext him_eq
                have hj_eq : j = j₀ := by rw [hcol i j (List.mem_cons_of_mem _ hij), hi_eq, ← hj₀]
                rwa [hi_eq, hj_eq] at hij
              · omega)
            (fun i j hij ↦ hcol i j (List.mem_cons_of_mem _ hij))
          rw [Walk.support_cons, ih]
          conv_rhs => rw [List.finRange_succ, List.map_cons, List.map_map]
          simp only [Fin.val_zero, Nat.add_zero, List.cons_append, List.cons.injEq, true_and,
            List.append_cancel_right_eq, Function.comp_def, Fin.val_succ]
          refine List.map_congr_left fun t _ ↦ ?_
          congr 2; exact Fin.ext (by dsimp; omega)

/-- For every `k ≥ 1`, any `k` internally disjoint `x`–`y` paths in
`kostochkaZeroAlignedGraph k` must be a permutation of the `k` row paths
`kostochkaZeroAlignedRowPath k hk`. -/
theorem kostochkaZeroAlignedGraph_unique_paths {k : ℕ} (hk : 1 ≤ k)
    (Q : Fin k → (kostochkaZeroAlignedGraph k).Walk (.inl 0) (.inl 1))
    (hpath : ∀ r, (Q r).IsPath)
    (hdisj : Pairwise fun r₁ r₂ ↦ (Q r₁).InternallyDisjoint (Q r₂)) :
    ∃ σ : Fin k ≃ Fin k, ∀ r, Q r = kostochkaZeroAlignedRowPath k hk (σ r) := by
  classical
  have hex_col : ∀ (i : Fin (2 * k)) (r : Fin k),
      ∃ j : Fin k, (.inr (i, j) : Fin 2 ⊕ (Fin (2 * k) × Fin k)) ∈ (Q r).support := by
    intro i r
    obtain ⟨w, hw, hcol⟩ := exists_mem_support_colIdx_eq (Q r) (m := i.val + 1)
      (by simp [colIdx]) (by simp [colIdx])
    rcases w with a | ⟨i', j'⟩
    · rcases fin2_cases a with rfl | rfl <;> simp [colIdx] at hcol; omega
    · simp only [colIdx, Nat.add_right_cancel_iff] at hcol
      exact ⟨j', (Fin.ext hcol.symm) ▸ hw⟩
  let f : Fin (2 * k) → Fin k → Fin k := fun i r ↦ Classical.choose (hex_col i r)
  have hf_mem (i : Fin (2 * k)) (r : Fin k) :
      (.inr (i, f i r) : Fin 2 ⊕ (Fin (2 * k) × Fin k)) ∈ (Q r).support :=
    Classical.choose_spec (hex_col i r)
  have hf_inj (i : Fin (2 * k)) : Function.Injective (f i) := by
    intro r₁ r₂ heq; by_contra hne
    rcases (Walk.internallyDisjoint_def.mp (hdisj hne)) _ (hf_mem i r₁)
      (heq ▸ hf_mem i r₂) with h | h <;> simp at h
  have hf_only (r : Fin k) (i : Fin (2 * k)) (j : Fin k)
      (hmem : (.inr (i, j) : Fin 2 ⊕ (Fin (2 * k) × Fin k)) ∈ (Q r).support) : j = f i r := by
    obtain ⟨r', hr'⟩ := (Finite.injective_iff_surjective).mp (hf_inj i) j
    by_cases hrr' : r = r'
    · exact hrr' ▸ hr'.symm
    · rcases (Walk.internallyDisjoint_def.mp (hdisj hrr')) _ hmem
        (hr' ▸ hf_mem i r') with h | h <;> simp at h
  refine ⟨Equiv.ofBijective (f ⟨0, by omega⟩) (Finite.injective_iff_bijective.mp (hf_inj _)),
    fun r ↦ ?_⟩
  apply Walk.ext_support
  cases hQr : Q r with
  | @cons _ v _ hadj R =>
    obtain ⟨hR, h0_not⟩ := (Walk.cons_isPath_iff hadj R).mp (hQr ▸ hpath r)
    have hadj' := (kostochkaZeroAlignedGraph_adj k _ _).mp hadj
    rcases v with b | ⟨i₀, j₀⟩
    · rcases fin2_cases b with rfl | rfl <;> simp at hadj'
    · have hi₀_eq : i₀ = ⟨0, by omega⟩ := Fin.ext hadj'.2
      subst hi₀_eq
      have hj₀ : j₀ = f ⟨0, by omega⟩ r :=
        hf_only r ⟨0, by omega⟩ j₀ (by rw [hQr, Walk.support_cons]; simp)
      subst hj₀
      have hR_sup := rowSuffix_support_eq (fun i ↦ f i r) (2 * k - 1) 0 (by omega)
        (f ⟨0, by omega⟩ r) R hR h0_not (fun _ _ _ ↦ Nat.zero_le _) fun i j hij ↦
          hf_only r i j (by rw [hQr, Walk.support_cons]; exact List.mem_cons_of_mem _ hij)
      rw [Walk.support_cons, hR_sup, support_kostochkaZeroAlignedRowPath,
        map_finRange_zero_add _ (2 * k - 1 + 1) (by omega)]
      simp [Equiv.ofBijective]

/-! ### Exact `H₃` (`k = 3`, Figure 2 `\label{alignedpath1}`, `diracnote4.tex:169-174`) -/

/-- The `20`-vertex `3`-connected graph `H_3` (`k = 3`) from Figure 2 (`\label{alignedpath1}`,
`diracnote4.tex:166-174`). -/
abbrev kostochkaZeroAlignedThreeGraph : SimpleGraph (Fin 2 ⊕ (Fin (2 * 3) × Fin 3)) :=
  kostochkaZeroAlignedGraph 3

/-- `kostochkaZeroAlignedThreeGraph` (`H_3`, Figure 2 `\label{alignedpath1}`) is
`3`-vertex-connected. -/
theorem kostochkaZeroAlignedThreeGraph_isVertexConnected_three :
    kostochkaZeroAlignedThreeGraph.IsVertexConnected 3 :=
  kostochkaZeroAlignedGraph_isVertexConnected (k := 3) (by decide)

/-- The exact `20`-vertex `x`–`y` path `P_0` in `H_3` from `diracnote4.tex:169-170`. -/
def kostochkaZeroAlignedSpineThree : kostochkaZeroAlignedThreeGraph.Walk (.inl 0) (.inl 1) :=
  Walk.cons (by decide : kostochkaZeroAlignedThreeGraph.Adj (.inl 0) (.inr (0, 0))) <|
  Walk.cons (by decide : kostochkaZeroAlignedThreeGraph.Adj (.inr (0, 0)) (.inr (1, 0))) <|
  Walk.cons (by decide : kostochkaZeroAlignedThreeGraph.Adj (.inr (1, 0)) (.inr (1, 1))) <|
  Walk.cons (by decide : kostochkaZeroAlignedThreeGraph.Adj (.inr (1, 1)) (.inr (0, 1))) <|
  Walk.cons (by decide : kostochkaZeroAlignedThreeGraph.Adj (.inr (0, 1)) (.inr (0, 2))) <|
  Walk.cons (by decide : kostochkaZeroAlignedThreeGraph.Adj (.inr (0, 2)) (.inr (1, 2))) <|
  Walk.cons (by decide : kostochkaZeroAlignedThreeGraph.Adj (.inr (1, 2)) (.inr (2, 2))) <|
  Walk.cons (by decide : kostochkaZeroAlignedThreeGraph.Adj (.inr (2, 2)) (.inr (3, 2))) <|
  Walk.cons (by decide : kostochkaZeroAlignedThreeGraph.Adj (.inr (3, 2)) (.inr (3, 0))) <|
  Walk.cons (by decide : kostochkaZeroAlignedThreeGraph.Adj (.inr (3, 0)) (.inr (2, 0))) <|
  Walk.cons (by decide : kostochkaZeroAlignedThreeGraph.Adj (.inr (2, 0)) (.inr (2, 1))) <|
  Walk.cons (by decide : kostochkaZeroAlignedThreeGraph.Adj (.inr (2, 1)) (.inr (3, 1))) <|
  Walk.cons (by decide : kostochkaZeroAlignedThreeGraph.Adj (.inr (3, 1)) (.inr (4, 1))) <|
  Walk.cons (by decide : kostochkaZeroAlignedThreeGraph.Adj (.inr (4, 1)) (.inr (5, 1))) <|
  Walk.cons (by decide : kostochkaZeroAlignedThreeGraph.Adj (.inr (5, 1)) (.inr (5, 2))) <|
  Walk.cons (by decide : kostochkaZeroAlignedThreeGraph.Adj (.inr (5, 2)) (.inr (4, 2))) <|
  Walk.cons (by decide : kostochkaZeroAlignedThreeGraph.Adj (.inr (4, 2)) (.inr (4, 0))) <|
  Walk.cons (by decide : kostochkaZeroAlignedThreeGraph.Adj (.inr (4, 0)) (.inr (5, 0))) <|
  Walk.cons (by decide : kostochkaZeroAlignedThreeGraph.Adj (.inr (5, 0)) (.inl 1)) .nil

/-- Vertex support of `kostochkaZeroAlignedSpineThree`. -/
@[simp] theorem support_kostochkaZeroAlignedSpineThree :
    kostochkaZeroAlignedSpineThree.support =
      [.inl 0, .inr (0, 0), .inr (1, 0), .inr (1, 1), .inr (0, 1), .inr (0, 2), .inr (1, 2),
       .inr (2, 2), .inr (3, 2), .inr (3, 0), .inr (2, 0), .inr (2, 1), .inr (3, 1), .inr (4, 1),
       .inr (5, 1), .inr (5, 2), .inr (4, 2), .inr (4, 0), .inr (5, 0), .inl 1] := by
  unfold kostochkaZeroAlignedSpineThree; rfl

/-- `kostochkaZeroAlignedSpineThree` is a simple path. -/
theorem kostochkaZeroAlignedSpineThree_isPath : kostochkaZeroAlignedSpineThree.IsPath := by
  rw [Walk.isPath_def, support_kostochkaZeroAlignedSpineThree]
  let tag : Fin 2 ⊕ (Fin (2 * 3) × Fin 3) → ℕ
    | .inl a => a.val
    | .inr (i, j) => 2 + 3 * i.val + j.val
  refine List.Nodup.of_map tag ?_
  have hmap :
      ([.inl 0, .inr (0, 0), .inr (1, 0), .inr (1, 1), .inr (0, 1), .inr (0, 2), .inr (1, 2),
        .inr (2, 2), .inr (3, 2), .inr (3, 0), .inr (2, 0), .inr (2, 1), .inr (3, 1), .inr (4, 1),
        .inr (5, 1), .inr (5, 2), .inr (4, 2), .inr (4, 0), .inr (5, 0), .inl 1] :
          List (Fin 2 ⊕ (Fin (2 * 3) × Fin 3))).map tag =
        [0, 2, 5, 6, 3, 4, 7, 10, 13, 11, 8, 9, 12, 15, 18, 19, 16, 14, 17, 1] := rfl
  rw [hmap]; decide

private lemma not_aligned_three_of_swap {j : Fin 3} {a b : Fin 2 ⊕ (Fin (2 * 3) × Fin 3)}
    (hrow : [a, b] <+ (kostochkaZeroAlignedRowPath 3 (by decide) j).support)
    (hspine : [b, a] <+ kostochkaZeroAlignedSpineThree.support) :
    ¬Walk.IsAlignedWith (kostochkaZeroAlignedRowPath 3 (by decide) j)
      kostochkaZeroAlignedSpineThree := fun hal ↦
  not_two_sublist_swap_of_nodup (kostochkaZeroAlignedRowPath_isPath 3 (by decide) j).support_nodup
    hrow (Walk.isAlignedWith_def.mp hal (hrow.subset (by simp)) (hrow.subset (by simp)) hspine)

/-- None of the three row paths `P_1, P_2, P_3` in `H_3` is aligned with
`kostochkaZeroAlignedSpineThree` (`P_0`). -/
theorem not_isAlignedWith_rowPath_kostochkaZeroAlignedSpineThree (j : Fin 3) :
    ¬Walk.IsAlignedWith (kostochkaZeroAlignedRowPath 3 (by decide) j)
      kostochkaZeroAlignedSpineThree := by
  rcases fin3_cases j with rfl | rfl | rfl
  · refine not_aligned_three_of_swap
      (two_sublist_rowPath_support (by decide) 0 (i₁ := 2) (i₂ := 3) (by decide) (by decide)) ?_
    rw [support_kostochkaZeroAlignedSpineThree]
    repeat (first | exact List.nil_sublist _ | refine List.cons_sublist_cons.mpr ?_ |
      refine List.Sublist.cons _ ?_)
  · refine not_aligned_three_of_swap
      (two_sublist_rowPath_support (by decide) 1 (i₁ := 0) (i₂ := 1) (by decide) (by decide)) ?_
    rw [support_kostochkaZeroAlignedSpineThree]
    repeat (first | exact List.nil_sublist _ | refine List.cons_sublist_cons.mpr ?_ |
      refine List.Sublist.cons _ ?_)
  · refine not_aligned_three_of_swap
      (two_sublist_rowPath_support (by decide) 2 (i₁ := 4) (i₂ := 5) (by decide) (by decide)) ?_
    rw [support_kostochkaZeroAlignedSpineThree]
    repeat (first | exact List.nil_sublist _ | refine List.cons_sublist_cons.mpr ?_ |
      refine List.Sublist.cons _ ?_)

/-- For every triple of internally disjoint `x`–`y` paths in `H_3`, zero of them are aligned
with `kostochkaZeroAlignedSpineThree`. -/
theorem zero_aligned_of_three_internallyDisjoint_kostochkaZeroAlignedThreeGraph
    (Q : Fin 3 → kostochkaZeroAlignedThreeGraph.Walk (.inl 0) (.inl 1))
    (hpath : ∀ r, (Q r).IsPath)
    (hdisj : Pairwise fun r₁ r₂ ↦ (Q r₁).InternallyDisjoint (Q r₂)) :
    ∀ r, ¬Walk.IsAlignedWith (Q r) kostochkaZeroAlignedSpineThree := by
  obtain ⟨σ, hσ⟩ := kostochkaZeroAlignedGraph_unique_paths (k := 3) (by decide) Q hpath hdisj
  intro r; rw [hσ r]; exact not_isAlignedWith_rowPath_kostochkaZeroAlignedSpineThree (σ r)

/-- `Walk.AreInternallyDisjoint` form of
`zero_aligned_of_three_internallyDisjoint_kostochkaZeroAlignedThreeGraph`. -/
theorem zero_aligned_of_three_areInternallyDisjoint_kostochkaZeroAlignedThreeGraph
    (Q : Fin 3 → kostochkaZeroAlignedThreeGraph.Walk (.inl 0) (.inl 1))
    (hpath : ∀ r, (Q r).IsPath)
    (hdisj : Pairwise fun r₁ r₂ ↦ Walk.AreInternallyDisjoint (Q r₁) (Q r₂)) :
    ∀ r, ¬Walk.IsAlignedWith (Q r) kostochkaZeroAlignedSpineThree :=
  zero_aligned_of_three_internallyDisjoint_kostochkaZeroAlignedThreeGraph Q hpath
    fun r₁ r₂ hne ↦ ((hpath r₁).areInternallyDisjoint_iff (hpath r₂) (by decide)).mp
      (hdisj hne) |>.2

/-! ### General `k ≥ 3` construction (`diracnote4.tex:175`) -/

private lemma spine_row_ne_01 {k m : ℕ} (hk : 3 ≤ k) (hm : m < k) :
    (⟨(m + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) ≠ ⟨m, hm⟩ := fun h ↦
  mod_add_ne_of_lt (d := 1) (by decide) (by omega)
    ((congrArg Fin.val h).trans (Nat.mod_eq_of_lt hm).symm)

private lemma spine_row_ne_12 {k m : ℕ} (hk : 3 ≤ k) (hm : m < k) :
    (⟨m, hm⟩ : Fin k) ≠ ⟨(m + 2) % k, Nat.mod_lt _ (by omega)⟩ := fun h ↦
  mod_add_ne_of_lt (d := 2) (by decide) (by omega)
    ((Nat.mod_eq_of_lt hm).trans (congrArg Fin.val h)).symm

private lemma spine_row_ne_02 {k m : ℕ} (hk : 3 ≤ k) :
    (⟨(m + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) ≠
      ⟨(m + 2) % k, Nat.mod_lt _ (by omega)⟩ := fun h ↦
  mod_add_ne_of_lt (a := m + 1) (d := 1) (by decide) (by omega) (congrArg Fin.val h).symm

private def spineBlock (k : ℕ) (hk : 3 ≤ k) (m : ℕ) (hm : m < k) :
    (kostochkaZeroAlignedGraph k).Walk
      (.inr (⟨2 * m, by omega⟩, ⟨(m + 1) % k, Nat.mod_lt _ (by omega)⟩))
      (.inr (⟨2 * m + 1, by omega⟩, ⟨(m + 2) % k, Nat.mod_lt _ (by omega)⟩)) :=
  Walk.cons (adj_horiz (i₁ := ⟨2 * m, by omega⟩) (i₂ := ⟨2 * m + 1, by omega⟩) rfl _) <|
  Walk.cons (adj_vert ⟨2 * m + 1, by omega⟩ (spine_row_ne_01 hk hm)) <|
  Walk.cons (adj_horiz (i₁ := ⟨2 * m, by omega⟩) (i₂ := ⟨2 * m + 1, by omega⟩) rfl _).symm <|
  Walk.cons (adj_vert ⟨2 * m, by omega⟩ (spine_row_ne_12 hk hm)) <|
  Walk.cons (adj_horiz (i₁ := ⟨2 * m, by omega⟩) (i₂ := ⟨2 * m + 1, by omega⟩) rfl _) .nil

private lemma spineBlock_support_nodup (k : ℕ) (hk : 3 ≤ k) (m : ℕ) (hm : m < k) :
    (spineBlock k hk m hm).support.Nodup := by
  have hc : (⟨2 * m, by omega⟩ : Fin (2 * k)) ≠ ⟨2 * m + 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have h01 := spine_row_ne_01 hk hm
  have h12 := spine_row_ne_12 hk hm
  have h02 := spine_row_ne_02 (m := m) hk
  have hsup : (spineBlock k hk m hm).support =
      [.inr (⟨2 * m, by omega⟩, ⟨(m + 1) % k, Nat.mod_lt _ (by omega)⟩),
       .inr (⟨2 * m + 1, by omega⟩, ⟨(m + 1) % k, Nat.mod_lt _ (by omega)⟩),
       .inr (⟨2 * m + 1, by omega⟩, ⟨m, hm⟩), .inr (⟨2 * m, by omega⟩, ⟨m, hm⟩),
       .inr (⟨2 * m, by omega⟩, ⟨(m + 2) % k, Nat.mod_lt _ (by omega)⟩),
       .inr (⟨2 * m + 1, by omega⟩, ⟨(m + 2) % k, Nat.mod_lt _ (by omega)⟩)] := rfl
  rw [hsup]
  simp [List.nodup_cons, hc, hc.symm, h01, h12, h02]

private lemma spineBlock_col_bounds (k : ℕ) (hk : 3 ≤ k) (m : ℕ) (hm : m < k) :
    ∀ w ∈ (spineBlock k hk m hm).support,
      ∃ (i : Fin (2 * k)) (j : Fin k), w = .inr (i, j) ∧ (i.val = 2 * m ∨ i.val = 2 * m + 1) := by
  intro w hw; unfold spineBlock at hw
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl, by dsimp; omega⟩

private lemma spineBlock_pair_sublist (k : ℕ) (hk : 3 ≤ k) (m : ℕ) (hm : m < k) :
    [(.inr (⟨2 * m + 1, by omega⟩, ⟨m, hm⟩) : Fin 2 ⊕ (Fin (2 * k) × Fin k)),
      .inr (⟨2 * m, by omega⟩, ⟨m, hm⟩)] <+ (spineBlock k hk m hm).support := by
  unfold spineBlock; dsimp only [Walk.support_cons, Walk.support_nil]
  exact .cons _ (.cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _))))

private def spineSuffix (k : ℕ) (hk : 3 ≤ k) :
    ∀ d m : ℕ, (hm : m + d + 1 = k) →
      (kostochkaZeroAlignedGraph k).Walk
        (.inr (⟨2 * m, by omega⟩, ⟨(m + 1) % k, Nat.mod_lt _ (by omega)⟩)) (.inl 1)
  | 0, m, hm =>
    have hidx : (⟨2 * m + 1, by omega⟩ : Fin (2 * k)) = ⟨2 * k - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    (spineBlock k hk m (by omega)).append
      (Walk.cons (hidx ▸ adj_inl_one (by omega : 1 ≤ k) _) .nil)
  | d + 1, m, hm =>
    have hadj : (kostochkaZeroAlignedGraph k).Adj
        (.inr (⟨2 * m + 1, by omega⟩, ⟨(m + 2) % k, Nat.mod_lt _ (by omega)⟩))
        (.inr (⟨2 * (m + 1), by omega⟩, ⟨((m + 1) + 1) % k, Nat.mod_lt _ (by omega)⟩)) :=
      adj_horiz (by dsimp; omega) _
    (spineBlock k hk m (by omega)).append (Walk.cons hadj (spineSuffix k hk d (m + 1) (by omega)))

private lemma spineSuffix_mem_bounds (k : ℕ) (hk : 3 ≤ k) :
    ∀ (d m : ℕ) (hm : m + d + 1 = k) (w : Fin 2 ⊕ (Fin (2 * k) × Fin k)),
      w ∈ (spineSuffix k hk d m hm).support →
      w = .inl 1 ∨ ∃ (i : Fin (2 * k)) (j : Fin k), w = .inr (i, j) ∧ 2 * m ≤ i.val
  | 0, m, hm, w, hw => by
    rw [spineSuffix, Walk.support_append] at hw
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_append,
      List.mem_singleton] at hw
    rcases hw with hw | rfl
    · obtain ⟨i, j, rfl, _⟩ := spineBlock_col_bounds k hk m (by omega) w hw
      exact .inr ⟨i, j, rfl, by omega⟩
    · exact .inl rfl
  | d + 1, m, hm, w, hw => by
    rw [spineSuffix, Walk.support_append] at hw
    simp only [Walk.support_cons, List.tail_cons, List.mem_append] at hw
    rcases hw with hw | hw
    · obtain ⟨i, j, rfl, _⟩ := spineBlock_col_bounds k hk m (by omega) w hw
      exact .inr ⟨i, j, rfl, by omega⟩
    · rcases spineSuffix_mem_bounds k hk d (m + 1) (by omega) w hw with rfl | ⟨i, j, rfl, hi⟩
      · exact .inl rfl
      · exact .inr ⟨i, j, rfl, by omega⟩

private lemma spineSuffix_isPath (k : ℕ) (hk : 3 ≤ k) :
    ∀ (d m : ℕ) (hm : m + d + 1 = k), (spineSuffix k hk d m hm).IsPath
  | 0, m, hm => by
    rw [Walk.isPath_def, spineSuffix, Walk.support_append]
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_append]
    refine ⟨spineBlock_support_nodup k hk m (by omega), List.nodup_singleton _, ?_⟩
    intro a ha b hb hne
    obtain ⟨i, j, rfl, _⟩ := spineBlock_col_bounds k hk m (by omega) a ha
    rcases List.mem_singleton.mp hb with rfl; cases hne
  | d + 1, m, hm => by
    have ih := (Walk.isPath_def _).mp (spineSuffix_isPath k hk d (m + 1) (by omega))
    rw [Walk.isPath_def, spineSuffix, Walk.support_append]
    simp only [Walk.support_cons, List.tail_cons, List.nodup_append]
    refine ⟨spineBlock_support_nodup k hk m (by omega), ih, ?_⟩
    intro a ha b hb hne
    obtain ⟨i₁, j₁, rfl, hi₁⟩ := spineBlock_col_bounds k hk m (by omega) a ha
    subst hne
    rcases spineSuffix_mem_bounds k hk d (m + 1) (by omega) _ hb with h | ⟨i₂, j₂, heq, hi₂⟩
    · cases h
    · have := congrArg Fin.val (Prod.mk.inj (Sum.inr.inj heq)).1; omega

private lemma spineBlock_sublist_spineSuffix (k : ℕ) (hk : 3 ≤ k) :
    ∀ (d m t : ℕ) (hm : m + d + 1 = k) (_ht1 : m ≤ t) (ht2 : t < k),
      (spineBlock k hk t ht2).support <+ (spineSuffix k hk d m hm).support
  | 0, m, t, hm, _ht1, ht2 => by
    obtain rfl : t = m := by omega
    rw [spineSuffix, Walk.support_append]; exact List.sublist_append_left _ _
  | d + 1, m, t, hm, _ht1, ht2 => by
    rw [spineSuffix, Walk.support_append]; simp only [Walk.support_cons, List.tail_cons]
    by_cases htm : t = m
    · subst htm; exact List.sublist_append_left _ _
    · exact (spineBlock_sublist_spineSuffix k hk d (m + 1) t (by omega) (by omega) ht2).trans
        (List.sublist_append_right _ _)

/-- The explicit `x`–`y` path `P_0` in `kostochkaZeroAlignedGraph k` for `k ≥ 3`
(`diracnote4.tex:175`). -/
def kostochkaZeroAlignedSpine (k : ℕ) (hk : 3 ≤ k) :
    (kostochkaZeroAlignedGraph k).Walk (.inl 0) (.inl 1) :=
  Walk.cons (adj_inl_zero (by omega) _) (spineSuffix k hk (k - 1) 0 (by omega))

/-- `kostochkaZeroAlignedSpine k hk` is a simple path. -/
theorem kostochkaZeroAlignedSpine_isPath (k : ℕ) (hk : 3 ≤ k) :
    (kostochkaZeroAlignedSpine k hk).IsPath := by
  rw [kostochkaZeroAlignedSpine, Walk.cons_isPath_iff]
  refine ⟨spineSuffix_isPath k hk (k - 1) 0 (by omega), fun hmem ↦ ?_⟩
  rcases spineSuffix_mem_bounds k hk (k - 1) 0 (by omega) (.inl 0) hmem with
    h | ⟨_, _, h, _⟩ <;> cases h

/-- None of the `k` row paths `kostochkaZeroAlignedRowPath k _ j` is aligned with
`kostochkaZeroAlignedSpine k hk`. -/
theorem not_isAlignedWith_rowPath_kostochkaZeroAlignedSpine (k : ℕ) (hk : 3 ≤ k) (j : Fin k) :
    ¬Walk.IsAlignedWith (kostochkaZeroAlignedRowPath k (by omega) j)
      (kostochkaZeroAlignedSpine k hk) := by
  intro hal
  have hnodup := (kostochkaZeroAlignedRowPath_isPath k (by omega) j).support_nodup
  have hsub_row :
      [(.inr (⟨2 * j.val, by omega⟩, j) : Fin 2 ⊕ (Fin (2 * k) × Fin k)),
        .inr (⟨2 * j.val + 1, by omega⟩, j)] <+
        (kostochkaZeroAlignedRowPath k (by omega) j).support :=
    two_sublist_rowPath_support (by omega) j (by omega) (by omega)
  have hsub_block := spineBlock_pair_sublist k hk j.val j.isLt
  simp only [Fin.eta] at hsub_block
  have hsub_spine :
      [(.inr (⟨2 * j.val + 1, by omega⟩, j) : Fin 2 ⊕ (Fin (2 * k) × Fin k)),
        .inr (⟨2 * j.val, by omega⟩, j)] <+ (kostochkaZeroAlignedSpine k hk).support := by
    rw [kostochkaZeroAlignedSpine, Walk.support_cons]
    exact (hsub_block.trans (spineBlock_sublist_spineSuffix k hk (k - 1) 0 j.val (by omega)
      (Nat.zero_le _) j.isLt)).trans (List.sublist_cons_self _ _)
  exact not_two_sublist_swap_of_nodup hnodup hsub_row
    (Walk.isAlignedWith_def.mp hal (hsub_row.subset (by simp)) (hsub_row.subset (by simp))
      hsub_spine)

/-- For every integer `k ≥ 3` (Remark 4, `diracnote4.tex:162-176`), there exist a
`k`-vertex-connected graph `G`, distinct vertices `x ≠ y`, and an `x`–`y` path `P` such that
among any `k` internally disjoint `x`–`y` paths in `G`, zero are aligned with `P`. -/
theorem exists_kConnected_zero_aligned_menger_paths {k : ℕ} (hk : 3 ≤ k) :
    ∃ (V : Type) (G : SimpleGraph V) (x y : V) (P : G.Walk x y),
      x ≠ y ∧ G.IsVertexConnected k ∧ P.IsPath ∧
        ∀ Q : Fin k → G.Walk x y, (∀ r, (Q r).IsPath) →
          Pairwise (fun r₁ r₂ ↦ (Q r₁).InternallyDisjoint (Q r₂)) →
          ∀ r, ¬Walk.IsAlignedWith (Q r) P := by
  refine ⟨Fin 2 ⊕ (Fin (2 * k) × Fin k), kostochkaZeroAlignedGraph k, .inl 0, .inl 1,
    kostochkaZeroAlignedSpine k hk, by simp,
    kostochkaZeroAlignedGraph_isVertexConnected (by omega),
    kostochkaZeroAlignedSpine_isPath k hk, fun Q hpath hdisj r ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := kostochkaZeroAlignedGraph_unique_paths (by omega) Q hpath hdisj
  rw [hσ r]; exact not_isAlignedWith_rowPath_kostochkaZeroAlignedSpine k hk (σ r)

/-- `Walk.AreInternallyDisjoint` form of `exists_kConnected_zero_aligned_menger_paths`. -/
theorem exists_kConnected_zero_aligned_areInternallyDisjoint_paths {k : ℕ} (hk : 3 ≤ k) :
    ∃ (V : Type) (G : SimpleGraph V) (x y : V) (P : G.Walk x y),
      x ≠ y ∧ G.IsVertexConnected k ∧ P.IsPath ∧
        ∀ Q : Fin k → G.Walk x y, (∀ r, (Q r).IsPath) →
          Pairwise (fun r₁ r₂ ↦ Walk.AreInternallyDisjoint (Q r₁) (Q r₂)) →
          ∀ r, ¬Walk.IsAlignedWith (Q r) P := by
  obtain ⟨V, G, x, y, P, hxy, hconn, hP, hno⟩ := exists_kConnected_zero_aligned_menger_paths hk
  refine ⟨V, G, x, y, P, hxy, hconn, hP, fun Q hpath hdisj ↦ hno Q hpath fun r₁ r₂ hne ↦ ?_⟩
  exact ((hpath r₁).areInternallyDisjoint_iff (hpath r₂) hxy).mp (hdisj hne) |>.2

end Papers.arxiv_2212_06897
