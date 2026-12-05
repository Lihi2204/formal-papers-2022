module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Krivelevich, "The choosability
   version of Brooks' theorem -- a short proof", arXiv:2205.08326,
   https://arxiv.org/abs/2205.08326. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GallaiTree
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring

/-!
# List-Coloring Extension Primitives and the Non-Hamiltonian Cycle Case

Formalizes the foundational list-coloring extension lemmas and the special non-Hamiltonian cycle
reduction from Michael Krivelevich's proof of the choosability version of Brooks' theorem
(`arXiv:2205.08326`, `main.tex`, lines 38–50).

## Main declarations

- `Papers.arxiv_2205_08326.hasListColoring_iff_isListColorable`,
  `Papers.arxiv_2205_08326.isChoosable_of_forall_hasListColoring`,
  `Papers.arxiv_2205_08326.exists_sublist_card_eq`,
  `Papers.arxiv_2205_08326.hasListColoring_mono`
- `Papers.arxiv_2205_08326.hasListColoring_of_card_le`
- `Papers.arxiv_2205_08326.hasListColoring_induce_of_components`,
  `Papers.arxiv_2205_08326.hasListColoring_of_induce_compl_singleton_of_deg_lt`
- `Papers.arxiv_2205_08326.exists_color_inter_pair_le_one`,
  `Papers.arxiv_2205_08326.hasListColoring_extend_last_vertex_of_inter_le_one`,
  `Papers.arxiv_2205_08326.hasListColoring_extend_list_and_final`
- `Papers.arxiv_2205_08326.hasListColoring_of_nonHamCycle_with_internal_vertex`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2205.08326`):
- Base case $|V(G)| \le \Delta$ (line 39): `hasListColoring_of_card_le`.
- Trimming lists to exact size $\Delta$ (line 41): `exists_sublist_card_eq`.
- Extending from components of $G - v$ when $d(v) < \Delta$ (line 43):
  `hasListColoring_induce_of_components`,
  `hasListColoring_of_induce_compl_singleton_of_deg_lt`.
- Three-case list-intersection bound `eq1` and extension along a non-Hamiltonian cycle $C$ with
  an internal vertex (lines 45–50): `exists_color_inter_pair_le_one`,
  `hasListColoring_extend_last_vertex_of_inter_le_one`,
  `hasListColoring_extend_list_and_final`,
  `hasListColoring_of_nonHamCycle_with_internal_vertex`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2205_08326

open SimpleGraph

/-! ### 1. Carrier Bridges and List Trimming -/

section Bridges

variable {V α : Type*}

/-- On `ℕ`-valued lists, polymorphic `SimpleGraph.HasListColoring` coincides with
`SimpleGraph.IsListColorable`. -/
theorem hasListColoring_iff_isListColorable (G : SimpleGraph V) (L : V → Finset ℕ) :
    G.HasListColoring L ↔ G.IsListColorable L := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, hc, fun _ _ huv ↦ c.valid huv⟩
  · rintro ⟨c, hcL, hcadj⟩
    exact ⟨Coloring.mk c fun huv ↦ hcadj huv, hcL⟩

/-- Derives `SimpleGraph.IsChoosable G k` from `SimpleGraph.HasListColoring` on `ℕ`-valued
lists. -/
theorem isChoosable_of_forall_hasListColoring {G : SimpleGraph V} {k : ℕ}
    (h : ∀ L : V → Finset ℕ, (∀ v : V, k ≤ (L v).card) → G.HasListColoring L) :
    G.IsChoosable k := fun L hL ↦
  (hasListColoring_iff_isListColorable G L).mp (h L hL)

/-- Monotonicity of `SimpleGraph.HasListColoring` with respect to list inclusion. -/
theorem hasListColoring_mono {G : SimpleGraph V} {L₁ L₂ : V → Finset α}
    (hsub : ∀ v : V, L₁ v ⊆ L₂ v) (hcol : G.HasListColoring L₁) : G.HasListColoring L₂ := by
  obtain ⟨c, hc⟩ := hasListColoring_iff.mp hcol
  exact hasListColoring_iff.mpr ⟨c, fun v ↦ hsub v (hc v)⟩

/-- Every list assignment with `(L v).card ≥ Δ` admits a sub-assignment with exact card `Δ`. -/
theorem exists_sublist_card_eq {Δ : ℕ} (L : V → Finset α) (hL : ∀ v : V, Δ ≤ (L v).card) :
    ∃ L' : V → Finset α, ∀ v : V, L' v ⊆ L v ∧ (L' v).card = Δ := by
  choose L' hL' using fun v ↦ Finset.exists_subset_card_eq (hL v)
  exact ⟨L', hL'⟩

end Bridges

/-! ### 2. Base Case and Non-Regular Component Extension -/

section BaseAndComponents

variable {V α : Type*}

private lemma exists_distinct_list_coloring_prefix {n Δ : ℕ} (L : Fin n → Finset α)
    (hn : n ≤ Δ) (hL : ∀ i : Fin n, Δ ≤ (L i).card) :
    ∀ (k : ℕ) (hk : k ≤ n),
      ∃ f : Fin k → α,
        (∀ i : Fin k, f i ∈ L ⟨i.1, Nat.lt_of_lt_of_le i.isLt hk⟩) ∧
          Function.Injective f := by
  intro k hk
  induction k with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ k ih =>
    classical
    obtain ⟨f, hfL, hfinj⟩ := ih (Nat.le_of_succ_le hk)
    let used : Finset α := Finset.univ.image f
    have hlt : used.card < (L ⟨k, hk⟩).card := calc
      used.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := Fintype.card_fin k
      _ < n := hk
      _ ≤ Δ := hn
      _ ≤ (L ⟨k, hk⟩).card := hL ⟨k, hk⟩
    obtain ⟨c₀, hc₀L, hc₀used⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨Fin.snoc f c₀, fun i ↦ ?_, fun a b hab ↦ ?_⟩
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · simpa using hfL j
      · simpa using hc₀L
    · rcases Fin.eq_castSucc_or_eq_last a with ⟨i, rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
      · simp only [Fin.snoc_castSucc] at hab
        exact congrArg Fin.castSucc (hfinj hab)
      · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hab
        exact (hc₀used (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hab⟩)).elim
      · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hab
        exact (hc₀used (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hab.symm⟩)).elim
      · rfl

/-- Base case (`|V| ≤ Δ`): any graph on at most `Δ` vertices admits an `L`-list coloring
whenever `Δ ≤ (L v).card` for all `v` (by choosing pairwise distinct colors). -/
theorem hasListColoring_of_card_le [Fintype V] (G : SimpleGraph V) {Δ : ℕ}
    (hcard : Fintype.card V ≤ Δ) {L : V → Finset α} (hL : ∀ v : V, Δ ≤ (L v).card) :
    G.HasListColoring L := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  obtain ⟨f, hfL, hfinj⟩ := exists_distinct_list_coloring_prefix
    (fun i ↦ L (e.symm i)) hcard (fun i ↦ hL (e.symm i)) (Fintype.card V) le_rfl
  refine hasListColoring_iff.mpr ⟨Coloring.mk (fun v ↦ f (e v)) ?_, fun v ↦ ?_⟩
  · intro u v huv heq
    exact huv.ne (e.injective (hfinj heq))
  · change f (e v) ∈ L v
    simpa [e.symm_apply_apply] using hfL (e v)

/-- If every connected component of `G` admits an `L`-list coloring, then `G` admits an `L`-list
coloring. -/
theorem hasListColoring_induce_of_components {G : SimpleGraph V} {L : V → Finset α}
    (hcomp : ∀ C : G.ConnectedComponent,
      C.toSimpleGraph.HasListColoring (fun x ↦ L x.1)) :
    G.HasListColoring L := by
  choose col hcol using fun C : G.ConnectedComponent ↦ hasListColoring_iff.mp (hcomp C)
  have hcast : ∀ {C₁ C₂ : G.ConnectedComponent} (hC : C₁ = C₂) {v : V}
      (hv₁ : v ∈ C₁) (hv₂ : v ∈ C₂), col C₁ ⟨v, hv₁⟩ = col C₂ ⟨v, hv₂⟩ := by
    intro C₁ C₂ hC v hv₁ hv₂; subst hC; rfl
  refine hasListColoring_iff.mpr
    ⟨Coloring.mk (fun v ↦ col (G.connectedComponentMk v) ⟨v, rfl⟩) ?_, fun v ↦ ?_⟩
  · intro u v huv heq
    have hsame : G.connectedComponentMk u = G.connectedComponentMk v :=
      ConnectedComponent.eq.mpr huv.reachable
    have hadj : (G.connectedComponentMk u).toSimpleGraph.Adj ⟨u, rfl⟩ ⟨v, hsame.symm⟩ := huv
    have heq' : col (G.connectedComponentMk u) ⟨u, rfl⟩ =
        col (G.connectedComponentMk u) ⟨v, hsame.symm⟩ := by
      change col (G.connectedComponentMk u) ⟨u, rfl⟩ =
        col (G.connectedComponentMk v) ⟨v, rfl⟩ at heq
      exact heq.trans (hcast hsame.symm rfl hsame.symm)
    exact (col (G.connectedComponentMk u)).valid hadj heq'
  · exact hcol (G.connectedComponentMk v) ⟨v, rfl⟩

/-- Greedy extension to a single vertex `v` with `G.degree v < (L v).card` from an `L`-list
coloring of `G - v`. -/
theorem hasListColoring_of_induce_compl_singleton_of_deg_lt [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} {L : V → Finset α} (hlt : G.degree v < (L v).card)
    (hcompl : (G.induce ({v}ᶜ : Set V)).HasListColoring (fun x ↦ L x.1)) :
    G.HasListColoring L := by
  classical
  obtain ⟨c, hcL⟩ := hasListColoring_iff.mp hcompl
  let used : Finset α := (G.neighborFinset v).attach.image
    fun w ↦ c ⟨w.1, (G.ne_of_adj ((G.mem_neighborFinset v w.1).mp w.2)).symm⟩
  have hused : used.card < (L v).card := calc
    used.card ≤ (G.neighborFinset v).attach.card := Finset.card_image_le
    _ = G.degree v := by rw [Finset.card_attach, G.card_neighborFinset_eq_degree]
    _ < (L v).card := hlt
  obtain ⟨c₀, hc₀L, hc₀used⟩ := Finset.exists_mem_notMem_of_card_lt_card hused
  refine hasListColoring_iff.mpr
    ⟨Coloring.mk (fun x ↦ if hx : x = v then c₀ else c ⟨x, hx⟩) ?_, fun x ↦ ?_⟩
  · intro a b hab
    by_cases ha : a = v <;> by_cases hb : b = v
    · exact (hab.ne (ha.trans hb.symm)).elim
    · subst ha
      simp only [↓reduceDIte, hb]
      intro heq
      exact hc₀used (Finset.mem_image.mpr
        ⟨⟨b, (G.mem_neighborFinset a b).mpr hab⟩, Finset.mem_attach _ _, heq.symm⟩)
    · subst hb
      simp only [ha, ↓reduceDIte]
      intro heq
      exact hc₀used (Finset.mem_image.mpr
        ⟨⟨a, (G.mem_neighborFinset b a).mpr hab.symm⟩, Finset.mem_attach _ _, heq⟩)
    · simp only [ha, hb, ↓reduceDIte]
      exact c.valid hab
  · change (if hx : x = v then c₀ else c ⟨x, hx⟩) ∈ L x
    by_cases hx : x = v
    · subst hx; simp [hc₀L]
    · simp only [hx, ↓reduceDIte]; exact hcL ⟨x, hx⟩

end BaseAndComponents

/-! ### 3. List-Intersection Lemma and Greedy Ordering Extension -/

section GreedyExtension

variable {V α : Type*}

/-- Three-case color selection (`eq1` / `eq2`): given `u v : V`, equal-size lists `(L u).card = Δ`
and `(L v).card = Δ` with `1 ≤ Δ`, and a forbidden/partner color `cw : α`, there exists
`cv ∈ L v` such that `(L u ∩ {cv, cw}).card ≤ 1`. -/
theorem exists_color_inter_pair_le_one [DecidableEq α] {L : V → Finset α} {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (u v : V) (hLu : (L u).card = Δ) (hLv : (L v).card = Δ) (cw : α) :
    ∃ cv ∈ L v, (L u ∩ ({cv, cw} : Finset α)).card ≤ 1 := by
  by_cases hcw_u : cw ∈ L u
  · by_cases hcw_v : cw ∈ L v
    · refine ⟨cw, hcw_v, ?_⟩
      rw [Finset.pair_eq_singleton]
      exact Finset.card_le_one.mpr fun a ha b hb ↦
        (Finset.mem_singleton.mp (Finset.mem_inter.mp ha).2).trans
          (Finset.mem_singleton.mp (Finset.mem_inter.mp hb).2).symm
    · have hnot_sub : ¬ (L v ⊆ L u) := fun hsub ↦ by
        have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
        exact hcw_v (heq ▸ hcw_u)
      obtain ⟨cv, hcv_v, hcv_u⟩ := Finset.not_subset.mp hnot_sub
      refine ⟨cv, hcv_v, ?_⟩
      have hsub : L u ∩ ({cv, cw} : Finset α) ⊆ ({cw} : Finset α) := by
        intro x hx
        rcases Finset.mem_insert.mp (Finset.mem_inter.mp hx).2 with rfl | hxw
        · exact (hcv_u (Finset.mem_inter.mp hx).1).elim
        · exact hxw
      exact (Finset.card_le_card hsub).trans (by simp)
  · obtain ⟨cv, hcv_v⟩ := Finset.card_pos.mp (by omega : 0 < (L v).card)
    refine ⟨cv, hcv_v, ?_⟩
    have hsub : L u ∩ ({cv, cw} : Finset α) ⊆ ({cv} : Finset α) := by
      intro x hx
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hx).2 with rfl | hxw
      · exact Finset.mem_singleton_self _
      · rw [Finset.mem_singleton.mp hxw] at hx
        exact (hcw_u (Finset.mem_inter.mp hx).1).elim
    exact (Finset.card_le_card hsub).trans (by simp)

/-- Extends a proper `L`-coloring of `V \ {u}` to all of `V` when `u` has degree at most `Δ`,
list size `Δ`, and two distinct neighbors `a ≠ b` satisfying `(L u ∩ {f a, f b}).card ≤ 1`. -/
theorem hasListColoring_extend_last_vertex_of_inter_le_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableEq α] {L : V → Finset α} {Δ : ℕ} {u a b : V}
    (hdu : G.degree u ≤ Δ) (hLu : (L u).card = Δ) (hab : a ≠ b) (hua : G.Adj u a)
    (hub : G.Adj u b) (f : V → α) (hfL : ∀ x : V, x ≠ u → f x ∈ L x)
    (hfadj : ∀ x y : V, x ≠ u → y ≠ u → G.Adj x y → f x ≠ f y)
    (hinter : (L u ∩ ({f a, f b} : Finset α)).card ≤ 1) :
    G.HasListColoring L := by
  classical
  let rest : Finset V := ((G.neighborFinset u).erase a).erase b
  let used : Finset α := L u ∩ (G.neighborFinset u).image f
  have ha_nbr : a ∈ G.neighborFinset u := (G.mem_neighborFinset u a).mpr hua
  have hb_nbr : b ∈ (G.neighborFinset u).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, (G.mem_neighborFinset u b).mpr hub⟩
  have hrest_card : rest.card = G.degree u - 2 := by
    rw [Finset.card_erase_of_mem hb_nbr, Finset.card_erase_of_mem ha_nbr,
      G.card_neighborFinset_eq_degree]
    omega
  have hsub : used ⊆ (L u ∩ ({f a, f b} : Finset α)) ∪ rest.image f := by
    intro c hc
    obtain ⟨hcLu, hcImg⟩ := Finset.mem_inter.mp hc
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hcImg
    by_cases hwa : w = a
    · subst hwa
      exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hcLu, Finset.mem_insert_self _ _⟩)
    · by_cases hwb : w = b
      · subst hwb
        exact Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨hcLu, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hwb, Finset.mem_erase.mpr ⟨hwa, hw⟩⟩,
            rfl⟩)
  have hdeg_ge : 2 ≤ G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    have hpair : ({a, b} : Finset V) ⊆ G.neighborFinset u := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxb
      · exact ha_nbr
      · rw [Finset.mem_singleton.mp hxb]; exact (G.mem_neighborFinset u b).mpr hub
    calc 2 = ({a, b} : Finset V).card := (Finset.card_pair hab).symm
      _ ≤ (G.neighborFinset u).card := Finset.card_le_card hpair
  have hused_lt : used.card < (L u).card := calc
    used.card ≤ ((L u ∩ ({f a, f b} : Finset α)) ∪ rest.image f).card :=
      Finset.card_le_card hsub
    _ ≤ (L u ∩ ({f a, f b} : Finset α)).card + (rest.image f).card := Finset.card_union_le _ _
    _ ≤ 1 + rest.card := Nat.add_le_add hinter Finset.card_image_le
    _ = 1 + (G.degree u - 2) := by rw [hrest_card]
    _ < Δ := by omega
    _ = (L u).card := hLu.symm
  obtain ⟨c₀, hc₀Lu, hc₀used⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
  refine hasListColoring_iff.mpr
    ⟨Coloring.mk (fun x ↦ if x = u then c₀ else f x) ?_, fun x ↦ ?_⟩
  · intro x y hxy
    by_cases hxu : x = u <;> by_cases hyu : y = u
    · exact (hxy.ne (hxu.trans hyu.symm)).elim
    · subst hxu
      simp only [↓reduceIte, hyu]
      intro heq
      exact hc₀used (Finset.mem_inter.mpr
        ⟨hc₀Lu, Finset.mem_image.mpr ⟨y, (G.mem_neighborFinset x y).mpr hxy, heq.symm⟩⟩)
    · subst hyu
      simp only [hxu, ↓reduceIte]
      intro heq
      exact hc₀used (Finset.mem_inter.mpr
        ⟨hc₀Lu, Finset.mem_image.mpr ⟨x, (G.mem_neighborFinset y x).mpr hxy.symm, heq⟩⟩)
    · simp only [hxu, hyu, ↓reduceIte]
      exact hfadj x y hxu hyu hxy
  · change (if x = u then c₀ else f x) ∈ L x
    by_cases hxu : x = u
    · simp [hxu, hc₀Lu]
    · simp [hxu, hfL x hxu]

private lemma extend_list_greedy [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (hL : ∀ v : V, (L v).card = Δ) (u : V) :
    ∀ (M : List V) (S : Finset V) (f : V → α),
      M.Nodup → u ∉ S → u ∉ M → (∀ x ∈ M, x ∉ S) →
      (∀ i : Fin M.length, ∃ y : V,
        G.Adj M[i] y ∧ (y = u ∨ ∃ j : Fin M.length, i < j ∧ M[j] = y)) →
      (∀ x ∈ S, f x ∈ L x) →
      (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y) →
      ∃ g : V → α,
        (∀ x ∈ S, g x = f x) ∧
        (∀ x, x ∈ S ∨ x ∈ M → g x ∈ L x) ∧
        (∀ x, ∀ y, (x ∈ S ∨ x ∈ M) → (y ∈ S ∨ y ∈ M) → G.Adj x y → g x ≠ g y) := by
  classical
  intro M
  induction M with
  | nil =>
    intro S f _ _ _ _ _ hfL hfadj
    exact ⟨f, fun _ _ ↦ rfl, fun x hx ↦ hfL x (hx.resolve_right List.not_mem_nil),
      fun x y hx hy ↦ hfadj x (hx.resolve_right List.not_mem_nil) y
        (hy.resolve_right List.not_mem_nil)⟩
  | cons x xs ih =>
    intro S f hnd huS huM hdisj hnext hfL hfadj
    have hx_notS : x ∉ S := hdisj x List.mem_cons_self
    have hx_not_xs : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hxs_nd : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hux : u ≠ x := fun h ↦ huM (h ▸ List.mem_cons_self)
    have hu_xs : u ∉ xs := fun h ↦ huM (List.mem_cons_of_mem x h)
    obtain ⟨y₀, hxy₀, hy₀_pos⟩ := hnext ⟨0, by simp⟩
    have hxy₀' : G.Adj x y₀ := hxy₀
    have hy₀_notS : y₀ ∉ S := by
      rcases hy₀_pos with rfl | ⟨j, hj0, hyj⟩
      · exact huS
      · cases j using Fin.cases with
        | zero => exact absurd hj0 (lt_irrefl _)
        | succ j' =>
          have hyj' : xs[j'] = y₀ := by simpa using hyj
          exact hdisj y₀ (List.mem_cons_of_mem x (hyj' ▸ List.getElem_mem _))
    let nbrS : Finset V := (G.neighborFinset x).filter (· ∈ S)
    let used : Finset α := nbrS.image f
    have hss : nbrS ⊂ G.neighborFinset x := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun heq ↦
        hy₀_notS (Finset.mem_filter.mp (heq.symm ▸ (G.mem_neighborFinset x y₀).mpr hxy₀')).2⟩
    have hused_lt : used.card < (L x).card := calc
      used.card ≤ nbrS.card := Finset.card_image_le
      _ < (G.neighborFinset x).card := Finset.card_lt_card hss
      _ = G.degree x := G.card_neighborFinset_eq_degree x
      _ ≤ Δ := hdeg x
      _ = (L x).card := (hL x).symm
    obtain ⟨c₀, hc₀L, hc₀used⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
    let S' : Finset V := insert x S
    let f' : V → α := fun z ↦ if z = x then c₀ else f z
    have hf'_S' : ∀ z ∈ S', f' z ∈ L z := fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hzS
      · simp [f', hc₀L]
      · have hzx : z ≠ x := fun h ↦ hx_notS (h ▸ hzS)
        simp [f', hzx, hfL z hzS]
    have hf'_adj : ∀ a ∈ S', ∀ b ∈ S', G.Adj a b → f' a ≠ f' b := by
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | haS <;>
        rcases Finset.mem_insert.mp hb with rfl | hbS
      · exact (hab.ne rfl).elim
      · have hba : b ≠ a := fun h ↦ hx_notS (h ▸ hbS)
        simp only [f', ↓reduceIte, hba]
        intro heq
        exact hc₀used (Finset.mem_image.mpr
          ⟨b, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset a b).mpr hab, hbS⟩, heq.symm⟩)
      · have hab_ne : a ≠ b := fun h ↦ hx_notS (h ▸ haS)
        simp only [f', ↓reduceIte, hab_ne]
        intro heq
        exact hc₀used (Finset.mem_image.mpr
          ⟨a, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset b a).mpr hab.symm, haS⟩, heq⟩)
      · have hax : a ≠ x := fun h ↦ hx_notS (h ▸ haS)
        have hbx : b ≠ x := fun h ↦ hx_notS (h ▸ hbS)
        simp only [f', hax, hbx, ↓reduceIte]
        exact hfadj a haS b hbS hab
    have hnext' : ∀ i : Fin xs.length, ∃ y : V,
        G.Adj xs[i] y ∧ (y = u ∨ ∃ j : Fin xs.length, i < j ∧ xs[j] = y) := by
      intro i
      obtain ⟨y, hxy, hy⟩ := hnext i.succ
      refine ⟨y, hxy, hy.imp id ?_⟩
      rintro ⟨j, hij, rfl⟩
      cases j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ j' => exact ⟨j', Fin.succ_lt_succ_iff.mp hij, rfl⟩
    have hdisj' : ∀ z ∈ xs, z ∉ S' := fun z hz hzx ↦ by
      rcases Finset.mem_insert.mp hzx with rfl | hzS
      · exact hx_not_xs hz
      · exact hdisj z (List.mem_cons_of_mem x hz) hzS
    obtain ⟨g, hg_eq, hgL, hgadj⟩ := ih S' f' hxs_nd
      (fun h ↦ Finset.mem_insert.mp h |>.elim hux huS) hu_xs hdisj' hnext' hf'_S' hf'_adj
    refine ⟨g, fun z hz ↦ ?_, fun z hz ↦ ?_, fun a b ha hb hab ↦ ?_⟩
    · have hzx : z ≠ x := fun h ↦ hx_notS (h ▸ hz)
      rw [hg_eq z (Finset.mem_insert_of_mem hz)]
      simp [f', hzx]
    · refine hgL z ?_
      rcases hz with hzS | hzM
      · exact Or.inl (Finset.mem_insert_of_mem hzS)
      · rcases List.mem_cons.mp hzM with rfl | hzxs
        · exact Or.inl (Finset.mem_insert_self _ _)
        · exact Or.inr hzxs
    · have ha' : a ∈ S' ∨ a ∈ xs := by
        rcases ha with haS | haM
        · exact Or.inl (Finset.mem_insert_of_mem haS)
        · rcases List.mem_cons.mp haM with rfl | haxs
          · exact Or.inl (Finset.mem_insert_self _ _)
          · exact Or.inr haxs
      have hb' : b ∈ S' ∨ b ∈ xs := by
        rcases hb with hbS | hbM
        · exact Or.inl (Finset.mem_insert_of_mem hbS)
        · rcases List.mem_cons.mp hbM with rfl | hbxs
          · exact Or.inl (Finset.mem_insert_self _ _)
          · exact Or.inr hbxs
      exact hgadj a b ha' hb' hab

/-- Greedy extension along an ordering `M` ending at `u`: given an initial `L`-coloring `f₀` of
`S` (containing two distinct neighbors `a ≠ b` of `u` with `|L(u) ∩ {f₀ a, f₀ b}| ≤ 1`) and a
duplicate-free list `M` partitioning `V \ (S ∪ {u})` in which every vertex has a later neighbor in
`M` or at `u`, `G` admits a full `L`-list coloring. -/
theorem hasListColoring_extend_list_and_final [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableEq α] {L : V → Finset α} {Δ : ℕ}
    (hdeg : ∀ v : V, G.degree v ≤ Δ) (hL : ∀ v : V, (L v).card = Δ)
    {u a b : V} (S : Finset V) (M : List V) (f₀ : V → α)
    (hnd : M.Nodup) (huS : u ∉ S) (huM : u ∉ M) (hdisj : ∀ x ∈ M, x ∉ S)
    (hcov : ∀ x : V, x ∈ S ∨ x ∈ M ∨ x = u)
    (hnext : ∀ i : Fin M.length, ∃ y : V,
      G.Adj M[i] y ∧ (y = u ∨ ∃ j : Fin M.length, i < j ∧ M[j] = y))
    (hf₀L : ∀ x ∈ S, f₀ x ∈ L x) (hf₀adj : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f₀ x ≠ f₀ y)
    (hab : a ≠ b) (hua : G.Adj u a) (hub : G.Adj u b) (haS : a ∈ S) (hbS : b ∈ S)
    (hinter : (L u ∩ ({f₀ a, f₀ b} : Finset α)).card ≤ 1) :
    G.HasListColoring L := by
  classical
  obtain ⟨g, hg_eq, hgL, hgadj⟩ :=
    extend_list_greedy hdeg hL u M S f₀ hnd huS huM hdisj hnext hf₀L hf₀adj
  have hmem_compl : ∀ x : V, x ≠ u → x ∈ S ∨ x ∈ M := fun x hxu ↦
    (hcov x).imp_right fun h ↦ h.resolve_right hxu
  refine hasListColoring_extend_last_vertex_of_inter_le_one (hdeg u) (hL u) hab hua hub g
    (fun x hxu ↦ hgL x (hmem_compl x hxu))
    (fun x y hxu hyu ↦ hgadj x y (hmem_compl x hxu) (hmem_compl y hyu)) ?_
  rwa [hg_eq a haS, hg_eq b hbS]

end GreedyExtension

/-! ### 4. Special Case: Non-Hamiltonian Cycle with an Internal Vertex -/

section NonHamCycle

variable {V α : Type*}

private lemma exists_adj_mem_notMem_of_walk {G : SimpleGraph V} {S : Set V} {a b : V}
    (p : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) : ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v w hadj q ih =>
    by_cases hv : v ∈ S
    · exact ih hv hb
    · exact ⟨u, ha, v, hv, hadj⟩

private lemma exists_cycle_adj_internal_external {G : SimpleGraph V} (hconn : G.Connected)
    {k : ℕ} [NeZero k] (cyc : Fin k ↪ V)
    (hex_out : ∃ w : V, w ∉ Set.range cyc)
    (i₀ : Fin k) (hi₀ : ∀ z : V, G.Adj (cyc i₀) z → z ∈ Set.range cyc) :
    ∃ r : Fin k, (∀ z : V, G.Adj (cyc r) z → z ∈ Set.range cyc) ∧
      ∃ w ∉ Set.range cyc, G.Adj (cyc (r - 1)) w := by
  classical
  obtain ⟨w₀, hw₀⟩ := hex_out
  obtain ⟨p⟩ := hconn (cyc i₀) w₀
  obtain ⟨_, ⟨j, rfl⟩, w₁, hw₁, hjw₁⟩ :=
    exists_adj_mem_notMem_of_walk (S := Set.range cyc) p ⟨i₀, rfl⟩ hw₀
  let step : ℕ → Fin k := fun m ↦ ⟨m % k, Nat.mod_lt _ (NeZero.pos k)⟩
  let P : ℕ → Prop := fun m ↦ ∃ w ∉ Set.range cyc, G.Adj (cyc (i₀ - step m)) w
  have hstep_val : step (i₀ - j).val = i₀ - j :=
    Fin.ext (Nat.mod_eq_of_lt (i₀ - j).isLt)
  have hex : ∃ m : ℕ, P m := ⟨(i₀ - j).val, w₁, hw₁, by simpa [hstep_val] using hjw₁⟩
  let m : ℕ := Nat.find hex
  have hm_spec : P m := Nat.find_spec hex
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    obtain ⟨w, hw, hadj⟩ := hm_spec
    have hstep0 : step 0 = 0 := Fin.ext (Nat.zero_mod k)
    rw [hm_zero, hstep0, sub_zero] at hadj
    exact hw (hi₀ w hadj)
  have hm_prev : ¬ P (m - 1) := Nat.find_min hex (Nat.sub_lt hm_pos one_pos)
  refine ⟨i₀ - step (m - 1), ?_, ?_⟩
  · intro z hz
    by_contra hz_out
    exact hm_prev ⟨z, hz_out, hz⟩
  · have hcast : step (m - 1) + 1 = step m := Fin.ext (by
      dsimp only [step]
      rw [Fin.val_add, Fin.val_one' k, Nat.add_mod_mod, Nat.mod_add_mod,
        Nat.sub_add_cancel hm_pos])
    have hsub : i₀ - step (m - 1) - 1 = i₀ - step m := by
      rw [sub_sub, hcast]
    simpa only [hsub] using hm_spec

/-- Special case (`main.tex` lines 45–50): if `G` is connected with all degrees at most `Δ`
(`1 ≤ Δ`), lists have cardinality `Δ`, `cyc : Fin k ↪ V` is a non-Hamiltonian cycle (`3 ≤ k < |V|`)
having a vertex `cyc i₀` with all neighbors in `cyc`, and `G - V(cyc)` admits an `L`-list coloring,
then `G` admits an `L`-list coloring. -/
theorem hasListColoring_of_nonHamCycle_with_internal_vertex [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hconn : G.Connected) (hdeg : ∀ v : V, G.degree v ≤ Δ) (hL : ∀ v : V, (L v).card = Δ)
    {k : ℕ} (hk3 : 3 ≤ k) (hkn : k < Fintype.card V) (cyc : Fin k ↪ V)
    (hcyc : ∀ i : Fin k, G.Adj (cyc i) (cyc ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩))
    (hi₀ : ∃ i₀ : Fin k, ∀ z : V, G.Adj (cyc i₀) z → z ∈ Set.range cyc)
    (hcompl : (G.induce (Set.range cyc)ᶜ).HasListColoring (fun x ↦ L x.1)) :
    G.HasListColoring L := by
  classical
  have : NeZero k := ⟨by omega⟩
  have hcyc' : ∀ i : Fin k, G.Adj (cyc i) (cyc (i + 1)) := fun i ↦ by
    have hidx : i + 1 = ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by
      rw [Fin.val_add, Fin.val_one' k, Nat.mod_eq_of_lt (by omega : 1 < k)])
    rw [hidx]; exact hcyc i
  have hex_out : ∃ w : V, w ∉ Set.range cyc := by
    by_contra hall; push Not at hall
    have hcard : Fintype.card V ≤ k := by
      have hsub : (Finset.univ : Finset V) ⊆ Finset.univ.image cyc := fun x _ ↦
        let ⟨i, hi⟩ := hall x; Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
      calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
        _ ≤ (Finset.univ.image cyc).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
        _ = k := Finset.card_fin k
    omega
  obtain ⟨i₀, hi₀'⟩ := hi₀
  obtain ⟨r, hr_int, w, hw_out, hrw⟩ :=
    exists_cycle_adj_internal_external hconn cyc hex_out i₀ hi₀'
  let v : Fin k ↪ V :=
    ⟨fun t ↦ cyc (r + t), fun a b hab ↦ add_left_cancel (cyc.injective hab)⟩
  have hv_apply : ∀ t : Fin k, v t = cyc (r + t) := fun _ ↦ rfl
  have hv_range : Set.range v = Set.range cyc := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨r + t, rfl⟩
    · rintro ⟨t, rfl⟩; exact ⟨t - r, by simp [hv_apply]⟩
  have hv_adj : ∀ t : Fin k, G.Adj (v t) (v (t + 1)) := fun t ↦ by
    simpa [hv_apply, add_assoc] using hcyc' (r + t)
  have hw_not_v : w ∉ Set.range v := hv_range.symm ▸ hw_out
  let kLast : Fin k := ⟨k - 1, by omega⟩
  have hkLast_add : kLast + 1 = 0 := Fin.ext (by
    rw [Fin.val_add, Fin.val_one' k, Nat.mod_eq_of_lt (by omega : 1 < k)]
    change (k - 1 + 1) % k = 0
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.mod_self])
  have hkLast_eq : r + kLast = r - 1 := by
    have : kLast = -1 := eq_neg_of_add_eq_zero_left hkLast_add
    rw [this, ← sub_eq_add_neg]
  let v₀ : V := v 0
  let u : V := v kLast
  have huw : G.Adj u w := by simpa only [u, hv_apply, hkLast_eq] using hrw
  have huv₀ : G.Adj u v₀ := by
    have h := hv_adj kLast; rwa [hkLast_add] at h
  have hv₀_int : ∀ z : V, G.Adj v₀ z → z ∈ Set.range v := fun z hz ↦
    hv_range.symm ▸ hr_int z (by simpa [v₀, hv_apply] using hz)
  obtain ⟨c_out, hc_outL⟩ := hasListColoring_iff.mp hcompl
  have hw_compl : w ∈ (Set.range cyc)ᶜ := hw_out
  obtain ⟨cv₀, hcv₀L, hinter⟩ :=
    exists_color_inter_pair_le_one hΔ u v₀ (hL u) (hL v₀) (c_out ⟨w, hw_compl⟩)
  let S : Finset V := insert v₀ (Finset.univ.filter (· ∉ Set.range v))
  let f₀ : V → α := fun x ↦ if hx : x ∈ Set.range v then cv₀ else c_out ⟨x, hv_range ▸ hx⟩
  let M : List V := List.ofFn fun i : Fin (k - 2) ↦ v ⟨i.1 + 1, by omega⟩
  have hM_nd : M.Nodup := by
    refine List.nodup_ofFn.mpr fun a b hab ↦ ?_
    have hab' := congrArg Fin.val (v.injective hab)
    dsimp only at hab'
    exact Fin.ext (by omega)
  have hu_ne_v₀ : u ≠ v₀ := fun h ↦ by
    have := congrArg Fin.val (v.injective h)
    change k - 1 = 0 at this; omega
  have huS : u ∉ S := fun h ↦ by
    rcases Finset.mem_insert.mp h with heq | hflt
    · exact hu_ne_v₀ heq
    · exact (Finset.mem_filter.mp hflt).2 ⟨kLast, rfl⟩
  have huM : u ∉ M := fun h ↦ by
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
    have := congrArg Fin.val (v.injective hi)
    change i.1 + 1 = k - 1 at this
    have := i.isLt; omega
  have hdisj : ∀ x ∈ M, x ∉ S := fun x hxM hxS ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hxM
    rcases Finset.mem_insert.mp hxS with heq | hflt
    · have := congrArg Fin.val (v.injective heq)
      change i.1 + 1 = 0 at this; omega
    · exact (Finset.mem_filter.mp hflt).2 ⟨⟨i.1 + 1, by omega⟩, rfl⟩
  have hcov : ∀ x : V, x ∈ S ∨ x ∈ M ∨ x = u := fun x ↦ by
    by_cases hx : x ∈ Set.range v
    · obtain ⟨t, rfl⟩ := hx
      by_cases ht0 : t.1 = 0
      · exact Or.inl (Finset.mem_insert.mpr (Or.inl (by congr 1; exact Fin.ext ht0)))
      · by_cases htlast : t.1 = k - 1
        · exact Or.inr (Or.inr (by congr 1; exact Fin.ext htlast))
        · refine Or.inr (Or.inl (List.mem_ofFn.mpr ⟨⟨t.1 - 1, by omega⟩, ?_⟩))
          congr 1; exact Fin.ext (by dsimp; omega)
    · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩))
  have hM_len : M.length = k - 2 := List.length_ofFn
  have hnext : ∀ i : Fin M.length, ∃ y : V,
      G.Adj M[i] y ∧ (y = u ∨ ∃ j : Fin M.length, i < j ∧ M[j] = y) := by
    intro i
    let i' : Fin (k - 2) := ⟨i.1, hM_len ▸ i.2⟩
    have hi' : i'.1 < k - 2 := i'.isLt
    have hMi : M[i] = v ⟨i'.1 + 1, by omega⟩ := by simp [M, i']
    have hsucc : (⟨i'.1 + 1, by omega⟩ : Fin k) + 1 = ⟨i'.1 + 2, by omega⟩ :=
      Fin.ext (by
        simp only [Fin.val_add, Fin.val_one' k, Nat.mod_eq_of_lt (by omega : 1 < k)]
        exact Nat.mod_eq_of_lt (by omega))
    have hadj : G.Adj M[i] (v ⟨i'.1 + 2, by omega⟩) := by
      rw [hMi, ← hsucc]; exact hv_adj _
    refine ⟨v ⟨i'.1 + 2, by omega⟩, hadj, ?_⟩
    by_cases hlast : i'.1 + 1 = k - 2
    · left; congr 1; exact Fin.ext (by dsimp [kLast]; omega)
    · right
      refine ⟨⟨i'.1 + 1, by rw [hM_len]; omega⟩,
        Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1), ?_⟩
      simp [M, i', Nat.add_assoc]
  have hf₀L : ∀ x ∈ S, f₀ x ∈ L x := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hflt
    · simp [f₀, v₀, hcv₀L]
    · have hx_not : x ∉ Set.range v := (Finset.mem_filter.mp hflt).2
      simp only [f₀, hx_not, ↓reduceDIte]
      exact hc_outL ⟨x, hv_range ▸ hx_not⟩
  have hf₀adj : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f₀ x ≠ f₀ y := fun x hx y hy hxy ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hxflt <;>
      rcases Finset.mem_insert.mp hy with rfl | hyflt
    · exact (hxy.ne rfl).elim
    · exact ((Finset.mem_filter.mp hyflt).2 (hv₀_int y hxy)).elim
    · exact ((Finset.mem_filter.mp hxflt).2 (hv₀_int x hxy.symm)).elim
    · have hx_not : x ∉ Set.range v := (Finset.mem_filter.mp hxflt).2
      have hy_not : y ∉ Set.range v := (Finset.mem_filter.mp hyflt).2
      simp only [f₀, hx_not, hy_not, ↓reduceDIte]
      exact c_out.valid hxy
  have hv₀_S : v₀ ∈ S := Finset.mem_insert_self _ _
  have hw_S : w ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_not_v⟩)
  have hf₀_v₀ : f₀ v₀ = cv₀ := by simp [f₀, v₀]
  have hf₀_w : f₀ w = c_out ⟨w, hw_compl⟩ := by
    simp only [f₀, hw_not_v, ↓reduceDIte]
  refine hasListColoring_extend_list_and_final hdeg hL S M f₀ hM_nd huS huM hdisj hcov hnext
    hf₀L hf₀adj (fun h ↦ hw_not_v ⟨0, h⟩) huv₀ huw hv₀_S hw_S ?_
  rw [hf₀_v₀, hf₀_w]
  exact hinter

end NonHamCycle

end Papers.arxiv_2205_08326
