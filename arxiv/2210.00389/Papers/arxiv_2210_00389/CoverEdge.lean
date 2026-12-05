module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David A. Bader, Fuhuan Li, Anya Ganeshan,
   Ahmet Gundogdu, Jason Lew, Oliver Alvarado Rodriguez, Zhihui Du, "Triangle Counting Through
   Cover-Edges", arXiv:2210.00389, https://arxiv.org/abs/2210.00389. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00389.Defs

import Mathlib.Data.Set.Card

/-!
# Cover-Edge Set Generation and Horizontal-Edge Cardinality in Triangles

Formalization of the structural theorems from Section 2 of
*"Triangle Counting Through Cover-Edges"* (`arXiv:2210.00389`, `main.tex:175-217`):

- **Lemma 1 (`lem:H-E`, `main.tex:175-187`)**: Every triangle `{u, v, w}` in a graph contains at
  least one horizontal-edge (`triangle_exists_horizontalEdge`,
  `triangle_exists_forestHorizontalEdge`).
- **Theorem 1 (`theo:Gen-CES`, `main.tex:190-197`)**: All horizontal-edges form a valid cover-edge
  set (`isCoverEdgeSet_horizontalEdges`, `isCoverEdgeSet_forestHorizontalEdges`).
- **Lemma 2 (`lem:HE2`, `main.tex:204-217`)**: Every triangle `{u, v, w}` contains either one or
  three horizontal-edges (and equivalently either zero or two tree- or strut-edges)
  (`ncard_horizontalEdges_in_triangle`, `ncard_forestHorizontalEdges_in_triangle`,
  `ncard_nonHorizontalEdges_in_triangle`).
-/

public section

open SimpleGraph

namespace Papers.arxiv_2210_00389

section TriangleLevelParity

variable {V : Type*}

/-- For any valid BFS leveling `L` and any triangle `{u, v, w}`, either all three vertices lie on
the same level or exactly two share a level while the third lies on an adjacent level. -/
theorem validLeveling_triangle_dichotomy {G : SimpleGraph V} {L : V → ℕ}
    (hL : ValidLeveling G L) {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) :
    (L u = L v ∧ L v = L w) ∨
    (L u = L v ∧ L u ≠ L w) ∨
    (L v = L w ∧ L v ≠ L u) ∨
    (L w = L u ∧ L w ≠ L v) := by
  have h1 := hL.adj_level_diff huv
  have h2 := hL.adj_level_diff hvw
  have h3 := hL.adj_level_diff hwu
  omega

/-- For any valid BFS leveling `L`, no triangle can have three pairwise distinct levels
(level-parity obstruction along a 3-cycle, `lem:H-E`, `main.tex:180-187`). -/
theorem validLeveling_triangle_exists_eq_level {G : SimpleGraph V} {L : V → ℕ}
    (hL : ValidLeveling G L) {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) :
    L u = L v ∨ L v = L w ∨ L w = L u := by
  have h1 := hL.adj_level_diff huv
  have h2 := hL.adj_level_diff hvw
  have h3 := hL.adj_level_diff hwu
  omega

private lemma triangle_edges_eq_three {G : SimpleGraph V} {Δ : Finset V} {u v w : V}
    (hΔ : G.IsNClique 3 Δ) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hmem : ∀ x : V, x ∈ Δ ↔ x = u ∨ x = v ∨ x = w) :
    {e : Sym2 V | IsCoverEdge G Δ e} = {s(u, v), s(v, w), s(w, u)} := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    rw [Set.mem_ofPred_eq, isCoverEdge_mk_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hmem]
    constructor
    · rintro ⟨_, hab, ha, hb⟩
      have hne : a ≠ b := hab.ne
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hne
      · left; rfl
      · right; right; exact Sym2.eq_swap
      · left; exact Sym2.eq_swap
      · exact absurd rfl hne
      · right; left; rfl
      · right; right; rfl
      · right; left; exact Sym2.eq_swap
      · exact absurd rfl hne
    · intro h
      have hu : u ∈ Δ := (hmem u).mpr (Or.inl rfl)
      have hv : v ∈ Δ := (hmem v).mpr (Or.inr (Or.inl rfl))
      have hw : w ∈ Δ := (hmem w).mpr (Or.inr (Or.inr rfl))
      rcases h with h | h | h
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hΔ, hΔ.isClique hu hv huv, Or.inl rfl, Or.inr (Or.inl rfl)⟩
        · exact ⟨hΔ, hΔ.isClique hv hu huv.symm, Or.inr (Or.inl rfl), Or.inl rfl⟩
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hΔ, hΔ.isClique hv hw hvw, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
        · exact ⟨hΔ, hΔ.isClique hw hv hvw.symm, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hΔ, hΔ.isClique hw hu huw.symm, Or.inr (Or.inr rfl), Or.inl rfl⟩
        · exact ⟨hΔ, hΔ.isClique hu hw huw, Or.inl rfl, Or.inr (Or.inr rfl)⟩

private lemma sym2_pair_ne_of_triple {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    s(u, v) ≠ s(v, w) ∧ s(u, v) ≠ s(w, u) ∧ s(v, w) ≠ s(w, u) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact huv h1
    · exact huw h1
  · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact huw h1
    · exact hvw h2
  · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hvw h1
    · exact huv h1.symm

private lemma ncard_filter_triple_eq_one_or_three {P : Sym2 V → Prop} {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hcases : (P s(u, v) ∧ P s(v, w) ∧ P s(w, u)) ∨
      (P s(u, v) ∧ ¬ P s(v, w) ∧ ¬ P s(w, u)) ∨
      (¬ P s(u, v) ∧ P s(v, w) ∧ ¬ P s(w, u)) ∨
      (¬ P s(u, v) ∧ ¬ P s(v, w) ∧ P s(w, u))) :
    ({e : Sym2 V | e ∈ ({s(u, v), s(v, w), s(w, u)} : Set (Sym2 V)) ∧ P e}).ncard = 1 ∨
    ({e : Sym2 V | e ∈ ({s(u, v), s(v, w), s(w, u)} : Set (Sym2 V)) ∧ P e}).ncard = 3 := by
  obtain ⟨hne1, hne2, hne3⟩ := sym2_pair_ne_of_triple huv huw hvw
  rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · right
    have hset : {e : Sym2 V | e ∈ ({s(u, v), s(v, w), s(w, u)} : Set (Sym2 V)) ∧ P e} =
        {s(u, v), s(v, w), s(w, u)} := by
      ext e; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
      rcases h with rfl | rfl | rfl <;> assumption
    rw [hset, Set.ncard_insert_of_notMem (by simp [hne1, hne2]),
      Set.ncard_insert_of_notMem (by simp [hne3]), Set.ncard_singleton]
  · left
    have hset : {e : Sym2 V | e ∈ ({s(u, v), s(v, w), s(w, u)} : Set (Sym2 V)) ∧ P e} =
        {s(u, v)} := by
      ext e; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl, hp⟩
        · rfl
        · exact absurd hp h2
        · exact absurd hp h3
      · rintro rfl; exact ⟨Or.inl rfl, h1⟩
    rw [hset, Set.ncard_singleton]
  · left
    have hset : {e : Sym2 V | e ∈ ({s(u, v), s(v, w), s(w, u)} : Set (Sym2 V)) ∧ P e} =
        {s(v, w)} := by
      ext e; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl, hp⟩
        · exact absurd hp h1
        · rfl
        · exact absurd hp h3
      · rintro rfl; exact ⟨Or.inr (Or.inl rfl), h2⟩
    rw [hset, Set.ncard_singleton]
  · left
    have hset : {e : Sym2 V | e ∈ ({s(u, v), s(v, w), s(w, u)} : Set (Sym2 V)) ∧ P e} =
        {s(w, u)} := by
      ext e; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl, hp⟩
        · exact absurd hp h1
        · exact absurd hp h2
        · rfl
      · rintro rfl; exact ⟨Or.inr (Or.inr rfl), h3⟩
    rw [hset, Set.ncard_singleton]

end TriangleLevelParity

/-! ### Lemma 1 (`lem:H-E`), Theorem 1 (`theo:Gen-CES`), and Lemma 2 (`lem:HE2`) -/

section MainStructuralResults

variable {V : Type*}

/-- **Lemma 1 (`lem:H-E`, `main.tex:175-187`)**: Every triangle `Δ` in a graph `G` with a BFS
spanning tree `T` rooted at `r` contains at least one horizontal-edge. -/
theorem triangle_exists_horizontalEdge {G T : SimpleGraph V} {r : V}
    (hBFS : G.IsBFSTree T r) {Δ : Finset V} (hΔ : G.IsNClique 3 Δ) :
    ∃ e : Sym2 V, IsCoverEdge G Δ e ∧ IsHorizontalEdge G T r e := by
  classical
  obtain ⟨u, v, w, huv, huw, hvw, hΔeq⟩ := Finset.card_eq_three.mp hΔ.card_eq
  have hu : u ∈ Δ := hΔeq ▸ by simp
  have hv : v ∈ Δ := hΔeq ▸ by simp
  have hw : w ∈ Δ := hΔeq ▸ by simp
  have hadj_uv : G.Adj u v := hΔ.isClique hu hv huv
  have hadj_vw : G.Adj v w := hΔ.isClique hv hw hvw
  have hadj_wu : G.Adj w u := hΔ.isClique hw hu huw.symm
  rcases validLeveling_triangle_exists_eq_level (validLeveling_bfsLayer G r)
      hadj_uv hadj_vw hadj_wu with h | h | h
  · exact ⟨s(u, v), isCoverEdge_mk_iff.mpr ⟨hΔ, hadj_uv, hu, hv⟩,
      (isHorizontalEdge_iff_isIntraLayer hBFS).mpr ⟨hadj_uv, h⟩⟩
  · exact ⟨s(v, w), isCoverEdge_mk_iff.mpr ⟨hΔ, hadj_vw, hv, hw⟩,
      (isHorizontalEdge_iff_isIntraLayer hBFS).mpr ⟨hadj_vw, h⟩⟩
  · exact ⟨s(w, u), isCoverEdge_mk_iff.mpr ⟨hΔ, hadj_wu, hw, hu⟩,
      (isHorizontalEdge_iff_isIntraLayer hBFS).mpr ⟨hadj_wu, h⟩⟩

/-- **Lemma 1 (`lem:H-E`, component-wise BFS forest version)**: Every triangle `Δ` in an arbitrary
(possibly disconnected) graph `G` with a BFS spanning forest `F` contains at least one
horizontal-edge. -/
theorem triangle_exists_forestHorizontalEdge {G F : SimpleGraph V} {roots : ComponentRoots G}
    (hF : IsBFSForest G F roots) {Δ : Finset V} (hΔ : G.IsNClique 3 Δ) :
    ∃ e : Sym2 V, IsCoverEdge G Δ e ∧ IsForestHorizontalEdge G F roots e := by
  classical
  obtain ⟨u, v, w, huv, huw, hvw, hΔeq⟩ := Finset.card_eq_three.mp hΔ.card_eq
  have hu : u ∈ Δ := hΔeq ▸ by simp
  have hv : v ∈ Δ := hΔeq ▸ by simp
  have hw : w ∈ Δ := hΔeq ▸ by simp
  have hadj_uv : G.Adj u v := hΔ.isClique hu hv huv
  have hadj_vw : G.Adj v w := hΔ.isClique hv hw hvw
  have hadj_wu : G.Adj w u := hΔ.isClique hw hu huw.symm
  rcases validLeveling_triangle_exists_eq_level (validLeveling_bfsLevel G roots)
      hadj_uv hadj_vw hadj_wu with h | h | h
  · exact ⟨s(u, v), isCoverEdge_mk_iff.mpr ⟨hΔ, hadj_uv, hu, hv⟩,
      (isForestHorizontalEdge_iff_eq_level hF).mpr ⟨hadj_uv, h⟩⟩
  · exact ⟨s(v, w), isCoverEdge_mk_iff.mpr ⟨hΔ, hadj_vw, hv, hw⟩,
      (isForestHorizontalEdge_iff_eq_level hF).mpr ⟨hadj_vw, h⟩⟩
  · exact ⟨s(w, u), isCoverEdge_mk_iff.mpr ⟨hΔ, hadj_wu, hw, hu⟩,
      (isForestHorizontalEdge_iff_eq_level hF).mpr ⟨hadj_wu, h⟩⟩

/-- **Theorem 1 (Cover-Edge Set Generation, `theo:Gen-CES`, `main.tex:190-197`)**: All
horizontal-edges from a BFS spanning tree `T` rooted at `r` form a valid cover-edge set. -/
theorem isCoverEdgeSet_horizontalEdges {G T : SimpleGraph V} {r : V}
    (hBFS : G.IsBFSTree T r) : IsCoverEdgeSet G (horizontalEdges G T r) := by
  rw [isCoverEdgeSet_iff]
  refine ⟨fun e he ↦ (mem_horizontalEdges_iff.mp he).mem_edgeSet, fun Δ hΔ ↦ ?_⟩
  obtain ⟨e, hcov, hhor⟩ := triangle_exists_horizontalEdge hBFS hΔ
  exact ⟨e, mem_horizontalEdges_iff.mpr hhor, hcov⟩

/-- **Theorem 1 (Cover-Edge Set Generation, component-wise BFS forest version)**: All
horizontal-edges from a BFS spanning forest `F` of an arbitrary graph `G` form a valid cover-edge
set. -/
theorem isCoverEdgeSet_forestHorizontalEdges {G F : SimpleGraph V} {roots : ComponentRoots G}
    (hF : IsBFSForest G F roots) : IsCoverEdgeSet G (forestHorizontalEdges G F roots) := by
  rw [isCoverEdgeSet_iff]
  refine ⟨fun e he ↦ (mem_forestHorizontalEdges_iff.mp he).mem_edgeSet, fun Δ hΔ ↦ ?_⟩
  obtain ⟨e, hcov, hhor⟩ := triangle_exists_forestHorizontalEdge hF hΔ
  exact ⟨e, mem_forestHorizontalEdges_iff.mpr hhor, hcov⟩

/-- **Lemma 2 (`lem:HE2`, `main.tex:204-217`)**: Each triangle `Δ` in a graph `G` with a BFS
spanning tree `T` rooted at `r` contains either `1` or `3` horizontal-edges. -/
theorem ncard_horizontalEdges_in_triangle {G T : SimpleGraph V} {r : V}
    (hBFS : G.IsBFSTree T r) {Δ : Finset V} (hΔ : G.IsNClique 3 Δ) :
    {e : Sym2 V | IsCoverEdge G Δ e ∧ IsHorizontalEdge G T r e}.ncard = 1 ∨
    {e : Sym2 V | IsCoverEdge G Δ e ∧ IsHorizontalEdge G T r e}.ncard = 3 := by
  classical
  obtain ⟨u, v, w, huv, huw, hvw, hΔeq⟩ := Finset.card_eq_three.mp hΔ.card_eq
  have hmem : ∀ x : V, x ∈ Δ ↔ x = u ∨ x = v ∨ x = w := fun x ↦ by
    rw [hΔeq]; simp
  have hu : u ∈ Δ := (hmem u).mpr (Or.inl rfl)
  have hv : v ∈ Δ := (hmem v).mpr (Or.inr (Or.inl rfl))
  have hw : w ∈ Δ := (hmem w).mpr (Or.inr (Or.inr rfl))
  have hadj_uv : G.Adj u v := hΔ.isClique hu hv huv
  have hadj_vw : G.Adj v w := hΔ.isClique hv hw hvw
  have hadj_wu : G.Adj w u := hΔ.isClique hw hu huw.symm
  have hcov_eq := triangle_edges_eq_three hΔ huv huw hvw hmem
  have hset_eq : {e : Sym2 V | IsCoverEdge G Δ e ∧ IsHorizontalEdge G T r e} =
      {e : Sym2 V | e ∈ ({s(u, v), s(v, w), s(w, u)} : Set (Sym2 V)) ∧
        IsHorizontalEdge G T r e} := by
    ext e
    simp only [Set.mem_ofPred_eq, ← hcov_eq]
  rw [hset_eq]
  apply ncard_filter_triple_eq_one_or_three huv huw hvw
  have h1 := isHorizontalEdge_iff_isIntraLayer hBFS (u := u) (v := v)
  have h2 := isHorizontalEdge_iff_isIntraLayer hBFS (u := v) (v := w)
  have h3 := isHorizontalEdge_iff_isIntraLayer hBFS (u := w) (v := u)
  rcases validLeveling_triangle_dichotomy (validLeveling_bfsLayer G r)
      hadj_uv hadj_vw hadj_wu with
      ⟨huvL, hvwL⟩ | ⟨huvL, huwL⟩ | ⟨hvwL, hvuL⟩ | ⟨hwuL, hwu_v⟩
  · left
    exact ⟨h1.mpr ⟨hadj_uv, huvL⟩, h2.mpr ⟨hadj_vw, hvwL⟩, h3.mpr ⟨hadj_wu, (huvL.trans hvwL).symm⟩⟩
  · right; left
    refine ⟨h1.mpr ⟨hadj_uv, huvL⟩, ?_, ?_⟩
    · rw [h2]; exact fun h ↦ huwL (huvL.trans h.2)
    · rw [h3]; exact fun h ↦ huwL h.2.symm
  · right; right; left
    refine ⟨?_, h2.mpr ⟨hadj_vw, hvwL⟩, ?_⟩
    · rw [h1]; exact fun h ↦ hvuL h.2.symm
    · rw [h3]; exact fun h ↦ hvuL (hvwL.trans h.2)
  · right; right; right
    refine ⟨?_, ?_, h3.mpr ⟨hadj_wu, hwuL⟩⟩
    · rw [h1]; exact fun h ↦ hwu_v (hwuL.trans h.2)
    · rw [h2]; exact fun h ↦ hwu_v h.2.symm

/-- **Lemma 2 (`lem:HE2`, component-wise BFS forest version)**: Each triangle `Δ` in an arbitrary
(possibly disconnected) graph `G` with a BFS spanning forest `F` contains either `1` or `3`
horizontal-edges. -/
theorem ncard_forestHorizontalEdges_in_triangle {G F : SimpleGraph V} {roots : ComponentRoots G}
    (hF : IsBFSForest G F roots) {Δ : Finset V} (hΔ : G.IsNClique 3 Δ) :
    {e : Sym2 V | IsCoverEdge G Δ e ∧ IsForestHorizontalEdge G F roots e}.ncard = 1 ∨
    {e : Sym2 V | IsCoverEdge G Δ e ∧ IsForestHorizontalEdge G F roots e}.ncard = 3 := by
  classical
  obtain ⟨u, v, w, huv, huw, hvw, hΔeq⟩ := Finset.card_eq_three.mp hΔ.card_eq
  have hmem : ∀ x : V, x ∈ Δ ↔ x = u ∨ x = v ∨ x = w := fun x ↦ by
    rw [hΔeq]; simp
  have hu : u ∈ Δ := (hmem u).mpr (Or.inl rfl)
  have hv : v ∈ Δ := (hmem v).mpr (Or.inr (Or.inl rfl))
  have hw : w ∈ Δ := (hmem w).mpr (Or.inr (Or.inr rfl))
  have hadj_uv : G.Adj u v := hΔ.isClique hu hv huv
  have hadj_vw : G.Adj v w := hΔ.isClique hv hw hvw
  have hadj_wu : G.Adj w u := hΔ.isClique hw hu huw.symm
  have hcov_eq := triangle_edges_eq_three hΔ huv huw hvw hmem
  have hset_eq : {e : Sym2 V | IsCoverEdge G Δ e ∧ IsForestHorizontalEdge G F roots e} =
      {e : Sym2 V | e ∈ ({s(u, v), s(v, w), s(w, u)} : Set (Sym2 V)) ∧
        IsForestHorizontalEdge G F roots e} := by
    ext e
    simp only [Set.mem_ofPred_eq, ← hcov_eq]
  rw [hset_eq]
  apply ncard_filter_triple_eq_one_or_three huv huw hvw
  have h1 := isForestHorizontalEdge_iff_eq_level hF (u := u) (v := v)
  have h2 := isForestHorizontalEdge_iff_eq_level hF (u := v) (v := w)
  have h3 := isForestHorizontalEdge_iff_eq_level hF (u := w) (v := u)
  rcases validLeveling_triangle_dichotomy (validLeveling_bfsLevel G roots)
      hadj_uv hadj_vw hadj_wu with
      ⟨huvL, hvwL⟩ | ⟨huvL, huwL⟩ | ⟨hvwL, hvuL⟩ | ⟨hwuL, hwu_v⟩
  · left
    exact ⟨h1.mpr ⟨hadj_uv, huvL⟩, h2.mpr ⟨hadj_vw, hvwL⟩, h3.mpr ⟨hadj_wu, (huvL.trans hvwL).symm⟩⟩
  · right; left
    refine ⟨h1.mpr ⟨hadj_uv, huvL⟩, ?_, ?_⟩
    · rw [h2]; exact fun h ↦ huwL (huvL.trans h.2)
    · rw [h3]; exact fun h ↦ huwL h.2.symm
  · right; right; left
    refine ⟨?_, h2.mpr ⟨hadj_vw, hvwL⟩, ?_⟩
    · rw [h1]; exact fun h ↦ hvuL h.2.symm
    · rw [h3]; exact fun h ↦ hvuL (hvwL.trans h.2)
  · right; right; right
    refine ⟨?_, ?_, h3.mpr ⟨hadj_wu, hwuL⟩⟩
    · rw [h1]; exact fun h ↦ hwu_v (hwuL.trans h.2)
    · rw [h2]; exact fun h ↦ hwu_v h.2.symm

/-- Complementary statement from the proof of Lemma 2 (`main.tex:210`): every triangle contains
either `0` or `2` non-horizontal (i.e. tree- or strut-) edges. -/
theorem ncard_nonHorizontalEdges_in_triangle {G T : SimpleGraph V} {r : V}
    (hBFS : G.IsBFSTree T r) {Δ : Finset V} (hΔ : G.IsNClique 3 Δ) :
    {e : Sym2 V | IsCoverEdge G Δ e ∧ (IsTreeEdge G T e ∨ IsStrutEdge G T r e)}.ncard = 0 ∨
    {e : Sym2 V | IsCoverEdge G Δ e ∧ (IsTreeEdge G T e ∨ IsStrutEdge G T r e)}.ncard = 2 := by
  classical
  obtain ⟨u, v, w, huv, huw, hvw, hΔeq⟩ := Finset.card_eq_three.mp hΔ.card_eq
  have hmem : ∀ x : V, x ∈ Δ ↔ x = u ∨ x = v ∨ x = w := fun x ↦ by
    rw [hΔeq]; simp
  obtain ⟨hne1, hne2, hne3⟩ := sym2_pair_ne_of_triple huv huw hvw
  have hcov_eq := triangle_edges_eq_three hΔ huv huw hvw hmem
  have hfin_all : {e : Sym2 V | IsCoverEdge G Δ e}.Finite := by
    rw [hcov_eq]
    exact (Set.finite_singleton _).insert _ |>.insert _
  have hcard_all : {e : Sym2 V | IsCoverEdge G Δ e}.ncard = 3 := by
    rw [hcov_eq, Set.ncard_insert_of_notMem (by simp [hne1, hne2]),
      Set.ncard_insert_of_notMem (by simp [hne3]), Set.ncard_singleton]
  have hdisj : Disjoint
      {e : Sym2 V | IsCoverEdge G Δ e ∧ IsHorizontalEdge G T r e}
      {e : Sym2 V | IsCoverEdge G Δ e ∧ (IsTreeEdge G T e ∨ IsStrutEdge G T r e)} := by
    rw [Set.disjoint_left]
    rintro e ⟨hcov, hhor⟩ ⟨_, hts⟩
    rcases edge_classification G T r hcov.mem_edgeSet with
      ⟨_, _, hnh⟩ | ⟨_, _, hnh⟩ | ⟨hnt, hns, _⟩
    · exact hnh hhor
    · exact hnh hhor
    · rcases hts with ht | hs
      · exact hnt ht
      · exact hns hs
  have hunion :
      {e : Sym2 V | IsCoverEdge G Δ e ∧ IsHorizontalEdge G T r e} ∪
      {e : Sym2 V | IsCoverEdge G Δ e ∧ (IsTreeEdge G T e ∨ IsStrutEdge G T r e)} =
      {e : Sym2 V | IsCoverEdge G Δ e} := by
    ext e
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hcov ↦ ?_⟩
    rcases edge_classification G T r hcov.mem_edgeSet with
      ⟨ht, _, _⟩ | ⟨_, hs, _⟩ | ⟨_, _, hh⟩
    · exact Or.inr ⟨hcov, Or.inl ht⟩
    · exact Or.inr ⟨hcov, Or.inr hs⟩
    · exact Or.inl ⟨hcov, hh⟩
  have hsum :
      {e : Sym2 V | IsCoverEdge G Δ e ∧ IsHorizontalEdge G T r e}.ncard +
      {e : Sym2 V | IsCoverEdge G Δ e ∧ (IsTreeEdge G T e ∨ IsStrutEdge G T r e)}.ncard = 3 := by
    rw [← Set.ncard_union_eq hdisj (hfin_all.subset fun _ h ↦ h.1)
      (hfin_all.subset fun _ h ↦ h.1), hunion, hcard_all]
  rcases ncard_horizontalEdges_in_triangle hBFS hΔ with h1 | h3
  · right; omega
  · left; omega

end MainStructuralResults

end Papers.arxiv_2210_00389
