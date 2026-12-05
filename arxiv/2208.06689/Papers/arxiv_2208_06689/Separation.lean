module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Weilacher, "Computable vs Descriptive
   Combinatorics of Local Problems on Trees", arXiv:2208.06689,
   https://arxiv.org/abs/2208.06689, DOI: https://doi.org/10.1017/jsl.2023.47. Original paper
   copyright (c) 2024 Felix Weilacher, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06689.Defs
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Homomorphism LCLs and Separation of `CONTINUOUS` from `COMPUTABLE`

This module characterizes greedy homomorphism LCLs via the existence of a `(Δ + 1)`-clique,
constructs the finite graphs `H_Δ` (`sepGraph Δ`) having no `(Δ + 1)`-clique, proves that
every acyclic continuous graph of bounded degree `Δ` with continuous degree admits a locally
constant homomorphism to `H_Δ`, and deduces that `homLCL Δ (sepGraph Δ) ∈ CONTINUOUS`. All
results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2208_06689

open Set SimpleGraph

/-! ### Homomorphism LCLs and Greediness -/

private lemma multiset_map_const_eq_replicate {α β : Type*} (m : Multiset α) (b : β) :
    m.map (fun _ ↦ b) = Multiset.replicate m.card b := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma pair_multiset_eq_adj {V : Type*} {H : SimpleGraph V} {a b u v : V}
    (hadj : H.Adj u v) (heq : ({a, b} : Multiset V) = {u, v}) : H.Adj a b := by
  have hmem : a ∈ ({u, v} : Multiset V) := heq ▸ by simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
  rcases hmem with hau | hav
  · subst hau
    have hcons : ({b} : Multiset V) = {v} := by
      simpa only [Multiset.insert_eq_cons] using (Multiset.cons_inj_right a).mp heq
    have hb : b = v := by simpa using hcons
    exact hb ▸ hadj
  · subst hav
    have heq' : ({a, b} : Multiset V) = {a, u} := heq.trans (Multiset.pair_comm u a)
    have hcons : ({b} : Multiset V) = {u} := by
      simpa only [Multiset.insert_eq_cons] using (Multiset.cons_inj_right a).mp heq'
    have hb : b = u := by simpa using hcons
    exact hb ▸ hadj.symm

private lemma exists_virtual_edge_at_none {Δ : ℕ} (hΔ : 2 ≤ Δ) {k : ℕ} (hk : k ≤ Δ)
    (hlt : k < Δ) :
    ∃ e : RegStarEdge Δ k, (regStar hΔ k hk).inc none e ∧
      (regStar hΔ k hk).IsVirtualEdge e := by
  classical
  let trueSet : Finset (RegStarEdge Δ k) := Finset.univ.image Sum.inl
  have hcard_true : trueSet.card = k := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]
  have hne : ((regStar hΔ k hk).incidentEdges none \ trueSet).Nonempty := by
    rw [← Finset.card_pos]
    have hle := Finset.le_card_sdiff trueSet ((regStar hΔ k hk).incidentEdges none)
    rw [(regStar hΔ k hk).card_incidentEdges none, hcard_true] at hle
    omega
  obtain ⟨e, he⟩ := hne
  rw [Finset.mem_sdiff] at he
  refine ⟨e, ((regStar hΔ k hk).mem_incidentEdges).mp he.1, ?_⟩
  rw [RegGraph.isVirtualEdge_iff_not_isTrueEdge, regStar_isTrueEdge_iff]
  rintro ⟨i, rfl⟩
  exact he.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

/-- A graph-homomorphism LCL `homLCL Δ H` is greedy if and only if `H` contains a clique of size
`Δ + 1`. -/
theorem isGreedy_homLCL_iff_exists_clique {Δ : ℕ} (hΔ : 2 ≤ Δ) {V : Type*}
    (H : SimpleGraph V) :
    IsGreedy hΔ (homLCL Δ H) ↔
      ∃ s : Finset V, H.IsClique (s : Set V) ∧ s.card = Δ + 1 := by
  classical
  rw [isGreedy_iff]
  constructor
  · rintro ⟨S, hS⟩
    rw [isGreedySet_iff] at hS
    have hstep : ∀ n : ℕ, n ≤ Δ + 1 →
        ∃ f : Fin n → V,
          (∀ i : Fin n, i.val < Δ → f i ∈ S) ∧
          ∀ i j : Fin n, i ≠ j → H.Adj (f i) (f j) := by
      intro n
      induction n with
      | zero =>
        intro _
        exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
      | succ n ih =>
        intro hn
        obtain ⟨f, hfS, hfadj⟩ := ih (by omega)
        have hnk : n ≤ Δ := by omega
        obtain ⟨c, hc_pre, hc_col, hc_virt⟩ :=
          hS n hnk f (fun i ↦ hfS i (by omega))
        rw [LCL.isColoring_iff] at hc_col
        obtain ⟨v, hv_eq⟩ := (mem_homLCL_V).mp (hc_col.1 none)
        have hc_none : ∀ (e : RegStarEdge Δ n) (he : (regStar hΔ n hnk).inc none e),
            c ⟨(none, e), he⟩ = v := by
          intro e he
          have hmem : c ⟨(none, e), he⟩ ∈ LCL.vertexColors (regStar hΔ n hnk) c none :=
            (LCL.mem_vertexColors (regStar hΔ n hnk) c none).mpr ⟨e, he, rfl⟩
          rw [hv_eq] at hmem
          exact Multiset.eq_of_mem_replicate hmem
        have hv_adj : ∀ i : Fin n, H.Adj v (f i) := by
          intro i
          have hnone_inc := (regStar_inc_inl hΔ n hnk none i).mpr (Or.inl rfl)
          have hsome_inc := (regStar_inc_inl hΔ n hnk (some i) i).mpr (Or.inr rfl)
          have he := hc_col.2 (Sum.inl i) none (some i) hnone_inc hsome_inc (by simp)
          obtain ⟨a, b, hab, heq⟩ := (mem_homLCL_E).mp he
          have hleaf :
              (⟨(some i, Sum.inl i), hsome_inc⟩ : (regStar hΔ n hnk).HalfEdge) =
                regStarLeafHalfEdge hΔ n hnk i :=
            Subtype.ext (regStarLeafHalfEdge_val hΔ n hnk i).symm
          rw [hc_none _ _, hleaf, hc_pre i] at heq
          exact pair_multiset_eq_adj hab heq
        have hvS : n < Δ → v ∈ S := by
          intro hlt
          obtain ⟨e₀, he₀_inc, he₀_virt⟩ := exists_virtual_edge_at_none hΔ hnk hlt
          have hmem := hc_virt e₀ he₀_inc he₀_virt
          rwa [hc_none e₀ he₀_inc] at hmem
        refine ⟨Fin.snoc f v, ?_, ?_⟩
        · intro i hi
          cases i using Fin.lastCases with
          | last =>
            simp only [Fin.snoc_last]
            exact hvS (by simpa using hi)
          | cast i =>
            simp only [Fin.snoc_castSucc]
            exact hfS i (by omega)
        · intro i j hij
          cases i using Fin.lastCases with
          | last =>
            cases j using Fin.lastCases with
            | last => exact False.elim (hij rfl)
            | cast j =>
              simp only [Fin.snoc_last, Fin.snoc_castSucc]
              exact hv_adj j
          | cast i =>
            cases j using Fin.lastCases with
            | last =>
              simp only [Fin.snoc_castSucc, Fin.snoc_last]
              exact (hv_adj i).symm
            | cast j =>
              simp only [Fin.snoc_castSucc]
              exact hfadj i j (fun h ↦ hij (congrArg Fin.castSucc h))
    obtain ⟨f, -, hfadj⟩ := hstep (Δ + 1) le_rfl
    have hfinj : Function.Injective f := by
      intro i j hij
      by_contra hne
      exact (hfadj i j hne).ne hij
    refine ⟨Finset.univ.image f, ?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hy
      exact hfadj i j (fun h ↦ hxy (congrArg f h))
    · rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
  · rintro ⟨s, hs, hcard⟩
    refine ⟨(s : Set V), ?_⟩
    rw [isGreedySet_iff]
    intro k hk pre hpre
    let used : Finset V := Finset.univ.image pre
    have hused_card : used.card ≤ k := by
      calc used.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
        _ = k := Finset.card_fin k
    have hne : (s \ used).Nonempty := by
      rw [← Finset.card_pos]
      have hsub : s.card - used.card ≤ (s \ used).card := Finset.le_card_sdiff used s
      omega
    obtain ⟨v, hv⟩ := hne
    rw [Finset.mem_sdiff] at hv
    have hv_ne : ∀ i : Fin k, v ≠ pre i := by
      intro i heq
      exact hv.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.symm⟩)
    let c : (regStar hΔ k hk).HalfEdge → V := fun he ↦
      match he.1.1 with
      | none => v
      | some i => pre i
    refine ⟨c, fun i ↦ ?_, ?_, fun e he _ ↦ hv.1⟩
    · simp only [c, regStarLeafHalfEdge_val]
    · rw [LCL.isColoring_iff]
      refine ⟨fun x ↦ ?_, fun e x y hx hy hxy ↦ ?_⟩
      · cases x with
        | none =>
          refine (mem_homLCL_V).mpr ⟨v, ?_⟩
          rw [LCL.vertexColors_def]
          have hmap : (((regStar hΔ k hk).incidentEdges none).attach.val.map
              fun p ↦ c ⟨(none, p.1), ((regStar hΔ k hk).mem_incidentEdges).mp p.2⟩) =
              ((regStar hΔ k hk).incidentEdges none).attach.val.map (fun _ ↦ v) := rfl
          rw [hmap, multiset_map_const_eq_replicate, Finset.card_val, Finset.card_attach,
            (regStar hΔ k hk).card_incidentEdges none]
        | some i =>
          refine (mem_homLCL_V).mpr ⟨pre i, ?_⟩
          rw [LCL.vertexColors_def]
          have hmap : (((regStar hΔ k hk).incidentEdges (some i)).attach.val.map
              fun p ↦ c ⟨(some i, p.1), ((regStar hΔ k hk).mem_incidentEdges).mp p.2⟩) =
              ((regStar hΔ k hk).incidentEdges (some i)).attach.val.map (fun _ ↦ pre i) := rfl
          rw [hmap, multiset_map_const_eq_replicate, Finset.card_val, Finset.card_attach,
            (regStar hΔ k hk).card_incidentEdges (some i)]
      · have htrue : (regStar hΔ k hk).IsTrueEdge e :=
          ((regStar hΔ k hk).isTrueEdge_iff_exists_ne).mpr ⟨x, y, hxy, hx, hy⟩
        obtain ⟨i, rfl⟩ := (regStar_isTrueEdge_iff hΔ k hk e).mp htrue
        rcases (regStar_inc_inl hΔ k hk x i).mp hx with rfl | rfl <;>
          rcases (regStar_inc_inl hΔ k hk y i).mp hy with rfl | rfl
        · exact False.elim (hxy rfl)
        · exact (mem_homLCL_E).mpr ⟨v, pre i, hs hv.1 (hpre i) (hv_ne i), rfl⟩
        · exact (mem_homLCL_E).mpr ⟨pre i, v, hs (hpre i) hv.1 (hv_ne i).symm, rfl⟩
        · exact False.elim (hxy rfl)

/-! ### The Separating Graphs `H_Δ` -/

/-- The finite graph `H_Δ` on `Δ + 3` vertices: vertices `0, 1, 2, 3, 4` form a `5`-cycle `C_5`,
and every vertex `w` with `5 ≤ w.val` is adjacent to all other vertices. -/
def sepGraph (Δ : ℕ) : SimpleGraph (Fin (Δ + 3)) where
  Adj u v :=
    u ≠ v ∧ (5 ≤ u.val ∨ 5 ≤ v.val ∨
      (u.val + 1) % 5 = v.val % 5 ∨ (v.val + 1) % 5 = u.val % 5)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp] lemma sepGraph_adj {Δ : ℕ} {u v : Fin (Δ + 3)} :
    (sepGraph Δ).Adj u v ↔
      u ≠ v ∧ (5 ≤ u.val ∨ 5 ≤ v.val ∨
        (u.val + 1) % 5 = v.val % 5 ∨ (v.val + 1) % 5 = u.val % 5) := Iff.rfl

lemma sepGraph_adj_castSucc {Δ : ℕ} {u v : Fin (Δ + 3)} :
    (sepGraph (Δ + 1)).Adj u.castSucc v.castSucc ↔ (sepGraph Δ).Adj u v := by
  simp [sepGraph_adj, Fin.castSucc_inj]

lemma sepGraph_adj_last_castSucc {Δ : ℕ} (hΔ : 2 ≤ Δ) (u : Fin (Δ + 3)) :
    (sepGraph (Δ + 1)).Adj (Fin.last (Δ + 3)) u.castSucc := by
  rw [sepGraph_adj]
  refine ⟨(Fin.castSucc_lt_last u).ne', Or.inl ?_⟩
  simp only [Fin.val_last]
  omega

lemma sepGraph_adj_castSucc_last {Δ : ℕ} (hΔ : 2 ≤ Δ) (u : Fin (Δ + 3)) :
    (sepGraph (Δ + 1)).Adj u.castSucc (Fin.last (Δ + 3)) :=
  (sepGraph_adj_last_castSucc hΔ u).symm

/-- For every `Δ ≥ 2`, the graph `sepGraph Δ` contains no `(Δ + 1)`-clique. -/
theorem not_exists_clique_sepGraph {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    ¬ ∃ s : Finset (Fin (Δ + 3)),
      (sepGraph Δ).IsClique (s : Set (Fin (Δ + 3))) ∧ s.card = Δ + 1 := by
  induction Δ, hΔ using Nat.le_induction with
  | base =>
    rintro ⟨s, hs, hcard⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
    have h1 : (sepGraph 2).Adj a b := hs (by simp) (by simp) hab
    have h2 : (sepGraph 2).Adj a c := hs (by simp) (by simp) hac
    have h3 : (sepGraph 2).Adj b c := hs (by simp) (by simp) hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [sepGraph_adj]
  | succ Δ hΔ ih =>
    rintro ⟨s, hs, hcard⟩
    let t : Finset (Fin (Δ + 3)) := Finset.univ.filter fun y ↦ y.castSucc ∈ s
    have himg : t.image Fin.castSucc = s.erase (Fin.last (Δ + 3)) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, t]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(Fin.castSucc_lt_last y).ne, hy⟩
      · rintro ⟨hne, hx⟩
        obtain ⟨y, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
        exact ⟨y, hx, rfl⟩
    have ht_card : Δ + 1 ≤ t.card := by
      have heq : t.card = (s.erase (Fin.last (Δ + 3))).card := by
        rw [← himg, Finset.card_image_of_injective _ (Fin.castSucc_injective _)]
      have hge : s.card - 1 ≤ (s.erase (Fin.last (Δ + 3))).card :=
        Finset.pred_card_le_card_erase
      omega
    obtain ⟨t', ht'_sub, ht'_card⟩ := Finset.exists_subset_card_eq ht_card
    refine ih ⟨t', ?_, ht'_card⟩
    intro x hx y hy hxy
    have hx' : x.castSucc ∈ s := (Finset.mem_filter.mp (ht'_sub hx)).2
    have hy' : y.castSucc ∈ s := (Finset.mem_filter.mp (ht'_sub hy)).2
    exact (sepGraph_adj_castSucc).mp (hs hx' hy' ((Fin.castSucc_injective _).ne hxy))

/-- For every `Δ ≥ 2`, the homomorphism LCL `homLCL Δ (sepGraph Δ)` is not greedy. -/
theorem not_isGreedy_homLCL_sepGraph {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    ¬ IsGreedy hΔ (homLCL Δ (sepGraph Δ)) := by
  rw [isGreedy_homLCL_iff_exists_clique hΔ]
  exact not_exists_clique_sepGraph hΔ

/-! ### Continuous Homomorphisms into `H_Δ` -/

private lemma isAcyclic_induce {X : Type*} {G : SimpleGraph X} (hacyc : G.IsAcyclic)
    (S : Set X) : (G.induce S).IsAcyclic := by
  intro v c hc
  exact hacyc (c.map (Embedding.induce (G := G) S).toHom)
    (hc.map (Embedding.induce (G := G) S).injective)

private lemma hasBoundedDegree_induce {X : Type*} {G : SimpleGraph X} {Δ : ℕ}
    (hbdd : G.HasBoundedDegree Δ) (S : Set X) : (G.induce S).HasBoundedDegree Δ := by
  rw [SimpleGraph.hasBoundedDegree_iff_finite_ncard_le] at hbdd ⊢
  intro x
  have hsub : Subtype.val '' ((G.induce S).neighborSet x) ⊆ G.neighborSet x.1 := by
    rintro y ⟨⟨z, hz⟩, hzm, rfl⟩
    exact hzm
  have hfin : ((G.induce S).neighborSet x).Finite :=
    ((hbdd x.1).1.subset hsub).of_finite_image Subtype.val_injective.injOn
  refine ⟨hfin, ?_⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  exact (Set.ncard_le_ncard hsub (hbdd x.1).1).trans (hbdd x.1).2

private lemma hasBoundedDegree_induce_compl_of_maximal_isIndepSet {X : Type*} {G : SimpleGraph X}
    {Δ : ℕ} (hbdd : G.HasBoundedDegree (Δ + 1)) {I : Set X}
    (hImax : ∀ x : X, x ∉ I → ∃ y ∈ I, G.Adj x y) :
    (G.induce Iᶜ).HasBoundedDegree Δ := by
  rw [SimpleGraph.hasBoundedDegree_iff_finite_ncard_le] at hbdd ⊢
  intro x
  obtain ⟨y, hyI, hxy⟩ := hImax x.1 x.2
  have hsub : Subtype.val '' ((G.induce Iᶜ).neighborSet x) ⊆ G.neighborSet x.1 \ {y} := by
    rintro z ⟨⟨w, hw⟩, hwm, rfl⟩
    refine ⟨hwm, fun hzy ↦ hw ?_⟩
    have hwy : w = y := mem_singleton_iff.mp hzy
    exact hwy ▸ hyI
  have hfin : ((G.induce Iᶜ).neighborSet x).Finite :=
    (((hbdd x.1).1.sdiff).subset hsub).of_finite_image Subtype.val_injective.injOn
  refine ⟨hfin, ?_⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  have hle := Set.ncard_le_ncard hsub (hbdd x.1).1.sdiff
  have hy_mem : y ∈ G.neighborSet x.1 := hxy
  have hdiff : (G.neighborSet x.1 \ {y}).ncard = (G.neighborSet x.1).ncard - 1 :=
    Set.ncard_sdiff_singleton_of_mem hy_mem
  have hcard := (hbdd x.1).2
  omega

private lemma eq_or_eq_of_adj_of_hasBoundedDegree_two {Y : Type*} {G : SimpleGraph Y}
    (hbdd : G.HasBoundedDegree 2) {v u₁ u₂ w : Y} (h1 : G.Adj v u₁) (h2 : G.Adj v u₂)
    (hne : u₁ ≠ u₂) (hw : G.Adj v w) : w = u₁ ∨ w = u₂ := by
  rw [SimpleGraph.hasBoundedDegree_iff_finite_ncard_le] at hbdd
  by_contra h
  push Not at h
  have hsub : ({u₁, u₂, w} : Set Y) ⊆ G.neighborSet v := by
    intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hcard3 : ({u₁, u₂, w} : Set Y).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_pair h.2.symm]
    simp [hne, h.1.symm]
  have hle := Set.ncard_le_ncard hsub (hbdd v).1
  have h2le := (hbdd v).2
  omega

private lemma ncard_neighborSet_eq_one_or_two {Y : Type*} {G : SimpleGraph Y}
    (hbdd : G.HasBoundedDegree 2) {u v : Y} (huv : G.Adj u v) :
    (G.neighborSet v).ncard = 1 ∨ (G.neighborSet v).ncard = 2 := by
  rw [SimpleGraph.hasBoundedDegree_iff_finite_ncard_le] at hbdd
  have hpos : 0 < (G.neighborSet v).ncard :=
    Set.ncard_pos (hbdd v).1 |>.mpr ⟨u, huv.symm⟩
  have hle := (hbdd v).2
  omega

private lemma exists_other_neighbor_iff_ncard_eq_two {Y : Type*} {G : SimpleGraph Y}
    (hbdd : G.HasBoundedDegree 2) {u v : Y} (huv : G.Adj u v) :
    (∃ w : Y, G.Adj v w ∧ w ≠ u) ↔ (G.neighborSet v).ncard = 2 := by
  rw [SimpleGraph.hasBoundedDegree_iff_finite_ncard_le] at hbdd
  constructor
  · rintro ⟨w, hvw, hwu⟩
    have hsub : ({u, w} : Set Y) ⊆ G.neighborSet v := by
      intro z hz
      simp only [mem_insert_iff, mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact huv.symm
      · exact hvw
    have hle := Set.ncard_le_ncard hsub (hbdd v).1
    rw [Set.ncard_pair hwu.symm] at hle
    have h2le := (hbdd v).2
    omega
  · intro hcard
    by_contra hno
    push Not at hno
    have hsub : G.neighborSet v ⊆ {u} := fun w hw ↦ by
      simp only [mem_singleton_iff]
      exact hno w hw
    have hle := Set.ncard_le_ncard hsub (Set.finite_singleton u)
    rw [Set.ncard_singleton] at hle
    omega

private lemma exists_two_neighbors_of_ncard_eq_two {Y : Type*} {G : SimpleGraph Y}
    (hbdd : G.HasBoundedDegree 2) {v : Y} (hv : (G.neighborSet v).ncard = 2) :
    ∃ u₁ u₂ : Y, G.Adj v u₁ ∧ G.Adj v u₂ ∧ u₁ ≠ u₂ := by
  classical
  rw [SimpleGraph.hasBoundedDegree_iff_finite_ncard_le] at hbdd
  have hfin := (hbdd v).1
  rw [Set.ncard_eq_toFinset_card _ hfin, Finset.card_eq_two] at hv
  obtain ⟨u₁, u₂, hne, heq⟩ := hv
  refine ⟨u₁, u₂, ?_, ?_, hne⟩
  · exact (hfin.mem_toFinset).mp (heq ▸ Finset.mem_insert_self u₁ {u₂})
  · exact (hfin.mem_toFinset).mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂))

private lemma exists_unique_neighbor_of_ncard_eq_one {Y : Type*} {G : SimpleGraph Y}
    {v : Y} (hv : (G.neighborSet v).ncard = 1) :
    ∃! u : Y, G.Adj v u := by
  obtain ⟨u, hu⟩ := (Set.ncard_eq_one (s := G.neighborSet v)).mp hv
  refine ⟨u, ?_, fun w hw ↦ ?_⟩
  · have : u ∈ G.neighborSet v := hu ▸ mem_singleton u
    exact this
  · have : w ∈ ({u} : Set Y) := hu ▸ hw
    exact mem_singleton_iff.mp this

private def pathColor (m i : ℕ) (u₀AdjA : Bool) : Fin 5 :=
  if m = 0 then 1
  else if m = 1 then
    if u₀AdjA then (if i = 0 then 1 else 0)
    else (if i = 0 then 0 else 1)
  else if m % 2 = 0 then
    if i % 2 = 0 then 1 else 0
  else
    match i with
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | 3 => 4
    | _ => if i % 2 = 0 then 0 else 4

private lemma pathColor_adj_succ {m i : ℕ} {b : Bool} (hi : i + 1 ≤ m) :
    (sepGraph 2).Adj (pathColor m i b) (pathColor m (i + 1) b) := by
  unfold pathColor
  by_cases hm0 : m = 0
  · omega
  · simp only [hm0, ↓reduceIte]
    by_cases hm1 : m = 1
    · have hi0 : i = 0 := by omega
      subst hm1 hi0
      cases b <;> simp [sepGraph_adj]
    · simp only [hm1, ↓reduceIte]
      by_cases hmev : m % 2 = 0
      · simp only [hmev, ↓reduceIte]
        have hpar : (i % 2 = 0 ∧ (i + 1) % 2 = 1) ∨ (i % 2 = 1 ∧ (i + 1) % 2 = 0) := by omega
        rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, sepGraph_adj]
      · simp only [hmev, ↓reduceIte]
        match i with
        | 0 => simp [sepGraph_adj]
        | 1 => simp [sepGraph_adj]
        | 2 => simp [sepGraph_adj]
        | 3 => simp [sepGraph_adj]
        | k + 4 =>
          have hpar : ((k + 4) % 2 = 0 ∧ (k + 5) % 2 = 1) ∨
              ((k + 4) % 2 = 1 ∧ (k + 5) % 2 = 0) := by omega
          rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, sepGraph_adj]

private lemma pathColor_zero_adj_zero {m : ℕ} {b : Bool} (hb : m = 1 → b = true) :
    (sepGraph 2).Adj (pathColor m 0 b) 0 := by
  unfold pathColor
  by_cases hm0 : m = 0
  · simp [hm0, sepGraph_adj]
  · simp only [hm0, ↓reduceIte]
    by_cases hm1 : m = 1
    · simp [hm1, hb hm1, sepGraph_adj]
    · simp only [hm1, ↓reduceIte]
      by_cases hmev : m % 2 = 0
      · simp [hmev, sepGraph_adj]
      · simp [hmev, sepGraph_adj]

private lemma pathColor_last_adj_zero {m : ℕ} {b : Bool} (hb : m = 1 → b = false) :
    (sepGraph 2).Adj (pathColor m m b) 0 := by
  unfold pathColor
  by_cases hm0 : m = 0
  · simp [hm0, sepGraph_adj]
  · simp only [hm0, ↓reduceIte]
    by_cases hm1 : m = 1
    · simp [hm1, hb hm1, sepGraph_adj]
    · simp only [hm1, ↓reduceIte]
      by_cases hmev : m % 2 = 0
      · simp [hmev, sepGraph_adj]
      · simp only [hmev, ↓reduceIte]
        match m with
        | 0 => omega
        | 1 => omega
        | 2 => omega
        | 3 => simp [sepGraph_adj]
        | k + 4 =>
          simp [sepGraph_adj]

private def orientColor {Y : Type*} (d : Y → ℕ) (adjA : Y → Bool)
    (p₁ : ℕ) (e₁ : Y) (p₂ : ℕ) (e₂ : Y) : Fin 5 :=
  if d e₁ < d e₂ then
    pathColor (p₁ + p₂) p₁ (adjA e₁)
  else
    pathColor (p₁ + p₂) p₂ (adjA e₂)

private lemma orientColor_comm {Y : Type*} (d : Y → ℕ) (adjA : Y → Bool)
    (p₁ : ℕ) (e₁ : Y) (p₂ : ℕ) (e₂ : Y) (hne : d e₁ ≠ d e₂) :
    orientColor d adjA p₁ e₁ p₂ e₂ = orientColor d adjA p₂ e₂ p₁ e₁ := by
  unfold orientColor
  by_cases hlt : d e₁ < d e₂
  · have hnot : ¬ d e₂ < d e₁ := Nat.not_lt.mpr hlt.le
    simp only [hlt, hnot, ↓reduceIte, Nat.add_comm]
  · have hlt2 : d e₂ < d e₁ := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm
    simp only [hlt, hlt2, ↓reduceIte, Nat.add_comm]

private lemma orientColor_adj_step {Y : Type*} (d : Y → ℕ) (adjA : Y → Bool)
    (a b : ℕ) (e₁ e₂ : Y) :
    (sepGraph 2).Adj (orientColor d adjA a e₁ (b + 1) e₂)
      (orientColor d adjA (a + 1) e₁ b e₂) := by
  unfold orientColor
  have hsum : a + (b + 1) = a + 1 + b := by omega
  by_cases hlt : d e₁ < d e₂
  · simp only [hlt, ↓reduceIte, hsum]
    exact pathColor_adj_succ (by omega)
  · simp only [hlt, ↓reduceIte, hsum]
    exact (pathColor_adj_succ (by omega)).symm

private noncomputable def nextOnPath {Y : Type*} (G' : SimpleGraph Y) (u v : Y) : Option Y := by
  classical
  exact if h : ∃ w : Y, G'.Adj v w ∧ w ≠ u then some (Classical.choose h) else none

private lemma nextOnPath_eq_some_iff {Y : Type*} {G' : SimpleGraph Y}
    (hbdd' : G'.HasBoundedDegree 2) {u v w : Y} (huv : G'.Adj u v) :
    nextOnPath G' u v = some w ↔ G'.Adj v w ∧ w ≠ u := by
  classical
  unfold nextOnPath
  constructor
  · intro h
    by_cases hex : ∃ w' : Y, G'.Adj v w' ∧ w' ≠ u
    · simp only [hex, ↓reduceDIte, Option.some.injEq] at h
      subst h
      exact Classical.choose_spec hex
    · simp only [hex, ↓reduceDIte] at h
      cases h
  · intro ⟨hvw, hwu⟩
    have hex : ∃ w' : Y, G'.Adj v w' ∧ w' ≠ u := ⟨w, hvw, hwu⟩
    simp only [hex, ↓reduceDIte, Option.some.injEq]
    have hspec := Classical.choose_spec hex
    rcases eq_or_eq_of_adj_of_hasBoundedDegree_two hbdd' huv.symm hvw hwu.symm hspec.1 with
      heq | heq
    · exact False.elim (hspec.2 heq)
    · exact heq

private lemma nextOnPath_eq_none_iff {Y : Type*} {G' : SimpleGraph Y}
    (hbdd' : G'.HasBoundedDegree 2) {u v : Y} (huv : G'.Adj u v) :
    nextOnPath G' u v = none ↔ (G'.neighborSet v).ncard = 1 := by
  classical
  unfold nextOnPath
  rw [← not_iff_not]
  have h12 := ncard_neighborSet_eq_one_or_two hbdd' huv
  constructor
  · intro hne
    have hex : ∃ w : Y, G'.Adj v w ∧ w ≠ u := by
      by_contra hno
      exact hne (by simp [hno])
    have h2 := (exists_other_neighbor_iff_ncard_eq_two hbdd' huv).mp hex
    omega
  · intro hne1
    have h2 : (G'.neighborSet v).ncard = 2 := by omega
    have hex := (exists_other_neighbor_iff_ncard_eq_two hbdd' huv).mpr h2
    simp [hex]

private noncomputable def rayData {Y : Type*} (G' : SimpleGraph Y) : ℕ → Y → Y → ℕ × Y
  | 0, _, v => (1, v)
  | n + 1, u, v =>
    match nextOnPath G' u v with
    | none => (1, v)
    | some w =>
      let r := rayData G' n v w
      (r.1 + 1, r.2)

private lemma notMem_support_of_adj_ne_first {Y : Type*} {G' : SimpleGraph Y}
    (hacyc' : G'.IsAcyclic) {u v w e : Y} (huv : G'.Adj u v) (hvw : G'.Adj v w) (hwu : w ≠ u)
    {q : G'.Walk w e} (hpath : (Walk.cons hvw q).IsPath) :
    u ∉ (Walk.cons hvw q).support := by
  classical
  intro hu
  have htake_path : ((Walk.cons hvw q).takeUntil u hu).IsPath := hpath.takeUntil hu
  have h1_path : (Walk.cons huv.symm Walk.nil).IsPath :=
    Walk.IsPath.cons Walk.IsPath.nil (by simp [huv.ne'])
  have heq : (Walk.cons hvw q).takeUntil u hu = Walk.cons huv.symm Walk.nil :=
    congrArg Subtype.val ((hacyc'.subsingleton_path v u).elim
      ⟨_, htake_path⟩ ⟨_, h1_path⟩)
  have huq : u ∈ q.support := by
    simp only [Walk.support_cons, List.mem_cons] at hu
    exact hu.resolve_left huv.ne
  have htake_cons : (Walk.cons hvw q).takeUntil u hu =
      Walk.cons hvw (q.takeUntil u huq) := by
    rw [Walk.takeUntil_cons huq huv.ne']
  rw [htake_cons] at heq
  have h1 := congrArg (fun p : G'.Walk v u ↦ p.getVert 1) heq
  simp only [Walk.getVert_cons_succ, Walk.getVert_zero] at h1
  exact hwu h1

private lemma rayData_spec {Y : Type*} {G' : SimpleGraph Y} (hbdd' : G'.HasBoundedDegree 2)
    (hacyc' : G'.IsAcyclic) :
    ∀ (n : ℕ) {u v : Y} (huv : G'.Adj u v),
      1 ≤ (rayData G' n u v).1 ∧ (rayData G' n u v).1 ≤ n + 1 ∧
      ∃ q : G'.Walk v (rayData G' n u v).2,
        (Walk.cons huv q).IsPath ∧ q.length + 1 = (rayData G' n u v).1
  | 0, u, v, huv =>
    ⟨le_rfl, le_rfl, Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [rayData, huv.ne]), rfl⟩
  | n + 1, u, v, huv => by
    rw [rayData]
    cases hnext : nextOnPath G' u v with
    | none =>
      dsimp only
      exact ⟨le_rfl, by omega, Walk.nil,
        Walk.IsPath.cons Walk.IsPath.nil (by simp [huv.ne]), rfl⟩
    | some w =>
      dsimp only
      obtain ⟨hvw, hwu⟩ := (nextOnPath_eq_some_iff hbdd' huv).mp hnext
      obtain ⟨hge, hle, q, hq_path, hq_len⟩ := rayData_spec hbdd' hacyc' n hvw
      have hu_notMem : u ∉ (Walk.cons hvw q).support :=
        notMem_support_of_adj_ne_first hacyc' huv hvw hwu hq_path
      refine ⟨by omega, by omega, Walk.cons hvw q, ?_, by simp [hq_len]⟩
      exact Walk.IsPath.cons hq_path hu_notMem

private lemma exists_path_of_rayData_ne {Y : Type*} {G' : SimpleGraph Y}
    (hbdd' : G'.HasBoundedDegree 2) (hacyc' : G'.IsAcyclic) :
    ∀ (n : ℕ) {u v : Y} (huv : G'.Adj u v),
      rayData G' (n + 1) u v ≠ rayData G' n u v →
      ∃ (e : Y) (q : G'.Walk v e), (Walk.cons huv q).IsPath ∧ (Walk.cons huv q).length = n + 2
  | 0, u, v, huv, hne => by
    rw [rayData, rayData] at hne
    cases hnext : nextOnPath G' u v with
    | none => simp [hnext] at hne
    | some w =>
      obtain ⟨hvw, hwu⟩ := (nextOnPath_eq_some_iff hbdd' huv).mp hnext
      have hpath1 : (Walk.cons hvw Walk.nil).IsPath :=
        Walk.IsPath.cons Walk.IsPath.nil (by simp [hvw.ne])
      have hu_not : u ∉ (Walk.cons hvw Walk.nil).support :=
        notMem_support_of_adj_ne_first hacyc' huv hvw hwu hpath1
      exact ⟨w, Walk.cons hvw Walk.nil, Walk.IsPath.cons hpath1 hu_not, rfl⟩
  | n + 1, u, v, huv, hne => by
    rw [rayData, rayData] at hne
    cases hnext : nextOnPath G' u v with
    | none => simp [hnext] at hne
    | some w =>
      simp only [hnext] at hne
      have hne' : rayData G' (n + 1) v w ≠ rayData G' n v w := by
        intro heq
        exact hne (by rw [heq])
      obtain ⟨hvw, hwu⟩ := (nextOnPath_eq_some_iff hbdd' huv).mp hnext
      obtain ⟨e, q, hq_path, hq_len⟩ :=
        exists_path_of_rayData_ne hbdd' hacyc' n hvw hne'
      have hu_not : u ∉ (Walk.cons hvw q).support :=
        notMem_support_of_adj_ne_first hacyc' huv hvw hwu hq_path
      exact ⟨e, Walk.cons hvw q, Walk.IsPath.cons hq_path hu_not, by simp [hq_len]⟩

private lemma getVert_ne_of_isPath {Y : Type*} {G : SimpleGraph Y} {u v : Y}
    {p : G.Walk u v} (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (hij : i ≠ j) : p.getVert i ≠ p.getVert j := by
  intro heq
  have hlen : p.support.length = p.length + 1 := Walk.length_support p
  have hi' : i < p.support.length := by omega
  have hj' : j < p.support.length := by omega
  have hget : p.support[i]'hi' = p.support[j]'hj' := by
    simpa [Walk.getVert_eq_support_getElem, hi, hj] using heq
  exact hij ((List.Nodup.getElem_inj_iff hp.support_nodup).mp hget)

private lemma path_length_le_seven_of_four_covering {X : Type*} {G : SimpleGraph X}
    (hbdd : G.HasBoundedDegree 2) {A : Set X}
    (hA_cov : ∀ x : X, ∃ a ∈ A, G.edist x a ≤ (4 : ℕ))
    {u v : ↥(Aᶜ)} (p : (G.induce Aᶜ).Walk u v) (hp : p.IsPath) : p.length ≤ 7 := by
  classical
  by_contra hgt
  have h8 : 8 ≤ p.length := by omega
  obtain ⟨a, haA, hed⟩ := hA_cov (p.getVert 4).1
  have hne_top : G.edist (p.getVert 4).1 a ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top 4) hed
  cases hdist : G.edist (p.getVert 4).1 a with
  | top => exact hne_top hdist
  | coe L =>
    rw [hdist] at hed
    have hL : L ≤ 4 := Nat.cast_le.mp hed
    obtain ⟨q₀, hq₀_len⟩ := G.exists_walk_of_edist_eq_coe hdist
    let q := q₀.bypass
    have hq_path : q.IsPath := q₀.bypass_isPath
    have hq_len : q.length ≤ 4 := (q₀.length_bypass_le_length.trans_eq hq₀_len).trans hL
    have hnbr : ∀ k : ℕ, 1 ≤ k → k ≤ 7 → ∀ z : X,
        G.Adj (p.getVert k).1 z →
          z = (p.getVert (k - 1)).1 ∨ z = (p.getVert (k + 1)).1 := by
      intro k hk1 hk7 z hz
      have hadj1 : G.Adj (p.getVert k).1 (p.getVert (k - 1)).1 := by
        have h' : (G.induce Aᶜ).Adj (p.getVert (k - 1)) (p.getVert ((k - 1) + 1)) :=
          p.adj_getVert_succ (by omega)
        have hkm : (k - 1) + 1 = k := by omega
        rw [hkm] at h'
        exact h'.symm
      have hadj2 : G.Adj (p.getVert k).1 (p.getVert (k + 1)).1 :=
        p.adj_getVert_succ (by omega)
      have hne : (p.getVert (k - 1)).1 ≠ (p.getVert (k + 1)).1 := fun heq ↦
        getVert_ne_of_isPath hp (by omega) (by omega) (by omega) (Subtype.ext heq)
      exact eq_or_eq_of_adj_of_hasBoundedDegree_two hbdd hadj1 hadj2 hne hz
    by_cases hq0 : q.length = 0
    · have hget0 : q.getVert 0 = (p.getVert 4).1 := Walk.getVert_zero q
      have hgetL : q.getVert q.length = a := Walk.getVert_length q
      rw [hq0, hget0] at hgetL
      exact (p.getVert 4).2 (hgetL ▸ haA)
    · have hq1_adj : G.Adj (p.getVert 4).1 (q.getVert 1) := by
        have h := q.adj_getVert_succ (i := 0) (by omega)
        simpa [Walk.getVert_zero] using h
      rcases hnbr 4 (by omega) (by omega) (q.getVert 1) hq1_adj with hleft | hright
      · have htrack : ∀ t : ℕ, t ≤ q.length → q.getVert t = (p.getVert (4 - t)).1 := by
          intro t
          induction t using Nat.strong_induction_on with
          | ind t ih =>
            intro ht
            rcases t with _ | _ | m
            · simp [Walk.getVert_zero]
            · exact hleft
            · have hm1 := ih (m + 1) (by omega) (by omega)
              have hm0 := ih m (by omega) (by omega)
              have hadj : G.Adj (p.getVert (4 - (m + 1))).1 (q.getVert (m + 2)) := by
                rw [← hm1]
                exact q.adj_getVert_succ (by omega)
              rcases hnbr (4 - (m + 1)) (by omega) (by omega) _ hadj with h1 | h2
              · exact h1
              · have hsame : q.getVert (m + 2) = q.getVert m := by
                  rw [h2, hm0]; congr 2; omega
                exact False.elim (getVert_ne_of_isPath hq_path (by omega) (by omega)
                  (by omega) hsame)
        have ha_eq : a = (p.getVert (4 - q.length)).1 :=
          (Walk.getVert_length q).symm.trans (htrack q.length le_rfl)
        exact (p.getVert (4 - q.length)).2 (ha_eq ▸ haA)
      · have htrack : ∀ t : ℕ, t ≤ q.length → q.getVert t = (p.getVert (4 + t)).1 := by
          intro t
          induction t using Nat.strong_induction_on with
          | ind t ih =>
            intro ht
            rcases t with _ | _ | m
            · simp [Walk.getVert_zero]
            · exact hright
            · have hm1 := ih (m + 1) (by omega) (by omega)
              have hm0 := ih m (by omega) (by omega)
              have hadj : G.Adj (p.getVert (4 + (m + 1))).1 (q.getVert (m + 2)) := by
                rw [← hm1]
                exact q.adj_getVert_succ (by omega)
              rcases hnbr (4 + (m + 1)) (by omega) (by omega) _ hadj with h1 | h2
              · have hsame : q.getVert (m + 2) = q.getVert m := by
                  rw [h1, hm0]; congr 2
                exact False.elim (getVert_ne_of_isPath hq_path (by omega) (by omega)
                  (by omega) hsame)
              · exact h2
        have ha_eq : a = (p.getVert (4 + q.length)).1 :=
          (Walk.getVert_length q).symm.trans (htrack q.length le_rfl)
        exact (p.getVert (4 + q.length)).2 (ha_eq ▸ haA)

private lemma glue_paths_across_edge {Y : Type*} {G' : SimpleGraph Y} (hacyc' : G'.IsAcyclic)
    {x y e₁ e₂ : Y} (hxy : G'.Adj x y)
    {q₁ : G'.Walk y e₁} (hp₁ : (Walk.cons hxy q₁).IsPath)
    {q₂ : G'.Walk x e₂} (hp₂ : (Walk.cons hxy.symm q₂).IsPath) :
    (q₂.reverse.append (Walk.cons hxy q₁)).IsPath := by
  classical
  have hq₁_path : q₁.IsPath := hp₁.of_cons
  have hq₂_path : q₂.IsPath := hp₂.of_cons
  have hx_not_q₁ : x ∉ q₁.support := (Walk.cons_isPath_iff hxy q₁).mp hp₁ |>.2
  have hy_not_q₂ : y ∉ q₂.support := (Walk.cons_isPath_iff hxy.symm q₂).mp hp₂ |>.2
  have hdisj : ∀ z : Y, z ∈ q₂.support → z ∈ q₁.support → False := by
    intro z hz₂ hz₁
    have ht₂ : (q₂.takeUntil z hz₂).IsPath := hq₂_path.takeUntil hz₂
    have ht₁_sub : (q₁.takeUntil z hz₁).IsPath := hq₁_path.takeUntil hz₁
    have hx_not_t₁ : x ∉ (q₁.takeUntil z hz₁).support := fun hx ↦
      hx_not_q₁ (Walk.support_takeUntil_subset_support q₁ hz₁ hx)
    have ht₁ : (Walk.cons hxy (q₁.takeUntil z hz₁)).IsPath :=
      Walk.IsPath.cons ht₁_sub hx_not_t₁
    have heq : q₂.takeUntil z hz₂ = Walk.cons hxy (q₁.takeUntil z hz₁) :=
      congrArg Subtype.val ((hacyc'.subsingleton_path x z).elim ⟨_, ht₂⟩ ⟨_, ht₁⟩)
    have hy_mem : y ∈ (q₂.takeUntil z hz₂).support := by
      rw [heq]
      simp
    exact hy_not_q₂ (Walk.support_takeUntil_subset_support q₂ hz₂ hy_mem)
  rw [Walk.isPath_def, Walk.support_append]
  have htail : (Walk.cons hxy q₁).support.tail = q₁.support := rfl
  rw [htail, List.nodup_append]
  refine ⟨hq₂_path.reverse.support_nodup, hq₁_path.support_nodup, fun a ha b hb hab ↦ ?_⟩
  rw [Walk.support_reverse, List.mem_reverse] at ha
  exact hdisj a ha (hab ▸ hb)

private lemma glue_paths_at_vertex {Y : Type*} {G' : SimpleGraph Y} (hacyc' : G'.IsAcyclic)
    {x y z e₁ e₂ : Y} (hxy : G'.Adj x y) (hxz : G'.Adj x z) (hyz : y ≠ z)
    {q₁ : G'.Walk y e₁} (hp₁ : (Walk.cons hxy q₁).IsPath)
    {q₂ : G'.Walk z e₂} (hp₂ : (Walk.cons hxz q₂).IsPath) :
    ((Walk.cons hxy q₁).reverse.append (Walk.cons hxz q₂)).IsPath := by
  classical
  have hq₁_path : q₁.IsPath := hp₁.of_cons
  have hq₂_path : q₂.IsPath := hp₂.of_cons
  have hx_not_q₁ : x ∉ q₁.support := (Walk.cons_isPath_iff hxy q₁).mp hp₁ |>.2
  have hx_not_q₂ : x ∉ q₂.support := (Walk.cons_isPath_iff hxz q₂).mp hp₂ |>.2
  have hdisj : ∀ w : Y, w ∈ (Walk.cons hxy q₁).support → w ∈ q₂.support → False := by
    intro w hw₁ hw₂
    simp only [Walk.support_cons, List.mem_cons] at hw₁
    rcases hw₁ with rfl | hw₁
    · exact hx_not_q₂ hw₂
    · have ht₁ : (Walk.cons hxy (q₁.takeUntil w hw₁)).IsPath :=
        Walk.IsPath.cons (hq₁_path.takeUntil hw₁)
          (fun hx ↦ hx_not_q₁ (Walk.support_takeUntil_subset_support q₁ hw₁ hx))
      have ht₂ : (Walk.cons hxz (q₂.takeUntil w hw₂)).IsPath :=
        Walk.IsPath.cons (hq₂_path.takeUntil hw₂)
          (fun hx ↦ hx_not_q₂ (Walk.support_takeUntil_subset_support q₂ hw₂ hx))
      have heq : Walk.cons hxy (q₁.takeUntil w hw₁) = Walk.cons hxz (q₂.takeUntil w hw₂) :=
        congrArg Subtype.val ((hacyc'.subsingleton_path x w).elim ⟨_, ht₁⟩ ⟨_, ht₂⟩)
      have h1 := congrArg (fun p : G'.Walk x w ↦ p.getVert 1) heq
      simp only [Walk.getVert_cons_succ, Walk.getVert_zero] at h1
      exact hyz h1
  rw [Walk.isPath_def, Walk.support_append]
  have htail : (Walk.cons hxz q₂).support.tail = q₂.support := rfl
  rw [htail, List.nodup_append]
  refine ⟨hp₁.reverse.support_nodup, hq₂_path.support_nodup, fun a ha b hb hab ↦ ?_⟩
  rw [Walk.support_reverse, List.mem_reverse] at ha
  exact hdisj a ha (hab ▸ hb)

private lemma exists_clopen_rayData_continuous {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {G' : SimpleGraph Y} (hG' : G'.IsContinuousGraph) (hdeg' : G'.HasContinuousDegree)
    (hbdd' : G'.HasBoundedDegree 2) :
    ∀ (n : ℕ) {U : Set Y} (_hUc : IsClopen U) {x₀ : Y} (hx₀ : x₀ ∈ U)
      (prev curr : U → Y) (_hprev : Continuous prev) (_hcurr : Continuous curr)
      (_hadj : ∀ z : U, G'.Adj (prev z) (curr z)),
      ∃ (W : Set Y) (hWU : W ⊆ U), IsClopen W ∧ x₀ ∈ W ∧
        (∀ z : W, (rayData G' n (prev ⟨z.1, hWU z.2⟩) (curr ⟨z.1, hWU z.2⟩)).1 =
          (rayData G' n (prev ⟨x₀, hx₀⟩) (curr ⟨x₀, hx₀⟩)).1) ∧
        Continuous (fun z : W ↦
          (rayData G' n (prev ⟨z.1, hWU z.2⟩) (curr ⟨z.1, hWU z.2⟩)).2)
  | 0, U, hUc, x₀, hx₀, _, curr, _, hcurr, _ =>
    ⟨U, Subset.rfl, hUc, hx₀, fun _ ↦ rfl, hcurr⟩
  | n + 1, U, hUc, x₀, hx₀, prev, curr, hprev, hcurr, hadj => by
    let z₀ : U := ⟨x₀, hx₀⟩
    rcases ncard_neighborSet_eq_one_or_two hbdd' (hadj z₀) with hcard1 | hcard2
    · let S : Set U := curr ⁻¹' {y : Y | (G'.neighborSet y).ncard = 1}
      have hSc : IsClopen S :=
        (hdeg'.isLocallyConstant_ncard.isClopen_fiber 1).preimage hcurr
      let W : Set Y := Subtype.val '' S
      have hWU : W ⊆ U := by rintro y ⟨u, _, rfl⟩; exact u.2
      have hWc : IsClopen W :=
        ⟨hUc.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ hSc.isClosed,
          hUc.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hSc.isOpen⟩
      have hx₀W : x₀ ∈ W := ⟨z₀, hcard1, rfl⟩
      have hnone : ∀ z : W, nextOnPath G' (prev ⟨z.1, hWU z.2⟩) (curr ⟨z.1, hWU z.2⟩) = none := by
        intro z
        rcases z.2 with ⟨u, huS, huz⟩
        have heq : (⟨z.1, hWU z.2⟩ : U) = u := Subtype.ext huz.symm
        rw [heq]
        exact (nextOnPath_eq_none_iff hbdd' (hadj u)).mpr huS
      have hray : ∀ z : W,
          rayData G' (n + 1) (prev ⟨z.1, hWU z.2⟩) (curr ⟨z.1, hWU z.2⟩) =
            (1, curr ⟨z.1, hWU z.2⟩) := by
        intro z
        simp only [rayData, hnone z]
      refine ⟨W, hWU, hWc, hx₀W, ?_, ?_⟩
      · intro z
        rw [hray z, hray ⟨x₀, hx₀W⟩]
      · have hfn : (fun z : W ↦
            (rayData G' (n + 1) (prev ⟨z.1, hWU z.2⟩) (curr ⟨z.1, hWU z.2⟩)).2) =
            fun z : W ↦ curr ⟨z.1, hWU z.2⟩ := by
          ext z
          rw [hray z]
        rw [hfn]
        exact hcurr.comp (continuous_subtype_val.subtype_mk _)
    · obtain ⟨O, V, ν, hOc, hv₀O, hVc, hV_disj, -, hν_cont, hν_spec⟩ :=
        hG'.exists_local_continuous_neighbor_selectors hdeg' (curr z₀) hcard2
      have hu₀_in : prev z₀ ∈ G'.neighborSet (curr z₀) := (hadj z₀).symm
      rw [(hν_spec ⟨curr z₀, hv₀O⟩).2.2] at hu₀_in
      obtain ⟨i₀, hi₀⟩ := hu₀_in
      let i₁ : Fin 2 := if i₀ = 0 then 1 else 0
      have hi_ne : i₀ ≠ i₁ := by fin_cases i₀ <;> decide
      let S₁ : Set U := curr ⁻¹' O ∩ prev ⁻¹' V i₀
      have hS₁c : IsClopen S₁ := (hOc.preimage hcurr).inter ((hVc i₀).preimage hprev)
      have hz₀S₁ : z₀ ∈ S₁ := by
        refine ⟨hv₀O, ?_⟩
        change prev z₀ ∈ V i₀
        have hi₀' : ν i₀ ⟨curr z₀, hv₀O⟩ = prev z₀ := hi₀
        rw [← hi₀']
        exact (hν_spec ⟨curr z₀, hv₀O⟩).1 i₀
      let W₁ : Set Y := Subtype.val '' S₁
      have hW₁U : W₁ ⊆ U := by rintro y ⟨u, _, rfl⟩; exact u.2
      have hW₁c : IsClopen W₁ :=
        ⟨hUc.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ hS₁c.isClosed,
          hUc.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hS₁c.isOpen⟩
      have hx₀W₁ : x₀ ∈ W₁ := ⟨z₀, hz₀S₁, rfl⟩
      have hW₁_O : ∀ z : W₁, curr ⟨z.1, hW₁U z.2⟩ ∈ O := by
        intro z
        rcases z.2 with ⟨u, huS, huz⟩
        have heq : (⟨z.1, hW₁U z.2⟩ : U) = u := Subtype.ext huz.symm
        exact heq ▸ huS.1
      have hW₁_V : ∀ z : W₁, prev ⟨z.1, hW₁U z.2⟩ ∈ V i₀ := by
        intro z
        rcases z.2 with ⟨u, huS, huz⟩
        have heq : (⟨z.1, hW₁U z.2⟩ : U) = u := Subtype.ext huz.symm
        exact heq ▸ huS.2
      let curr₁ : W₁ → Y := fun z ↦ curr ⟨z.1, hW₁U z.2⟩
      let nxt : W₁ → Y := fun z ↦ ν i₁ ⟨curr₁ z, hW₁_O z⟩
      have hcurr₁_cont : Continuous curr₁ := hcurr.comp (continuous_subtype_val.subtype_mk _)
      have hnxt_cont : Continuous nxt := (hν_cont i₁).comp (hcurr₁_cont.subtype_mk _)
      have hnxt_adj : ∀ z : W₁, G'.Adj (curr₁ z) (nxt z) := by
        intro z
        change nxt z ∈ G'.neighborSet (curr₁ z)
        rw [(hν_spec ⟨curr₁ z, hW₁_O z⟩).2.2]
        exact ⟨i₁, rfl⟩
      have hnxt_ne : ∀ z : W₁, nxt z ≠ prev ⟨z.1, hW₁U z.2⟩ := by
        intro z heq
        exact Set.disjoint_left.mp (hV_disj hi_ne) (hW₁_V z)
          (heq ▸ (hν_spec ⟨curr₁ z, hW₁_O z⟩).1 i₁)
      have hnext_some : ∀ z : W₁,
          nextOnPath G' (prev ⟨z.1, hW₁U z.2⟩) (curr₁ z) = some (nxt z) := fun z ↦
        (nextOnPath_eq_some_iff hbdd' (hadj ⟨z.1, hW₁U z.2⟩)).mpr ⟨hnxt_adj z, hnxt_ne z⟩
      obtain ⟨W, hWW₁, hWc, hx₀W, hlen_const, hend_cont⟩ :=
        exists_clopen_rayData_continuous hG' hdeg' hbdd' n hW₁c hx₀W₁
          curr₁ nxt hcurr₁_cont hnxt_cont hnxt_adj
      have hWU : W ⊆ U := hWW₁.trans hW₁U
      have hstep : ∀ z : W,
          rayData G' (n + 1) (prev ⟨z.1, hWU z.2⟩) (curr ⟨z.1, hWU z.2⟩) =
            ((rayData G' n (curr₁ ⟨z.1, hWW₁ z.2⟩) (nxt ⟨z.1, hWW₁ z.2⟩)).1 + 1,
              (rayData G' n (curr₁ ⟨z.1, hWW₁ z.2⟩) (nxt ⟨z.1, hWW₁ z.2⟩)).2) := by
        intro z
        rw [rayData]
        have hs := hnext_some ⟨z.1, hWW₁ z.2⟩
        change (match nextOnPath G' (prev ⟨z.1, hW₁U (hWW₁ z.2)⟩) (curr₁ ⟨z.1, hWW₁ z.2⟩) with
          | none => (1, curr₁ ⟨z.1, hWW₁ z.2⟩)
          | some w =>
            let r := rayData G' n (curr₁ ⟨z.1, hWW₁ z.2⟩) w
            (r.1 + 1, r.2)) = _
        rw [hs]
      refine ⟨W, hWU, hWc, hx₀W, ?_, ?_⟩
      · intro z
        rw [hstep z, hstep ⟨x₀, hx₀W⟩]
        dsimp only
        rw [hlen_const z]
      · have hfn : (fun z : W ↦
            (rayData G' (n + 1) (prev ⟨z.1, hWU z.2⟩) (curr ⟨z.1, hWU z.2⟩)).2) =
            fun z : W ↦ (rayData G' n (curr₁ ⟨z.1, hWW₁ z.2⟩) (nxt ⟨z.1, hWW₁ z.2⟩)).2 := by
          ext z
          rw [hstep z]
        rw [hfn]
        exact hend_cont

private lemma exists_locallyConstant_hom_sepGraph_two
    {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {G : SimpleGraph X} (hG : G.IsContinuousGraph) (hacyc : G.IsAcyclic)
    (hdeg : G.HasContinuousDegree) (hbdd : G.HasBoundedDegree 2) :
    ∃ f : X → Fin 5, IsLocallyConstant f ∧
      ∀ ⦃x y : X⦄, G.Adj x y → (sepGraph 2).Adj (f x) (f y) := by
  classical
  obtain ⟨A, hAc, hA_disc, hA_cov⟩ := hG.exists_isClopen_maximal_rDiscrete hacyc hdeg 4
  let Ac : Set X := Aᶜ
  let G' : SimpleGraph Ac := G.induce Ac
  have hG' : G'.IsContinuousGraph := hG.induce_of_isClopen hAc.compl
  have hacyc' : G'.IsAcyclic := isAcyclic_induce hacyc Ac
  have hdeg' : G'.HasContinuousDegree := hdeg.induce_of_isClopen hG hAc.compl
  have hbdd' : G'.HasBoundedDegree 2 := hasBoundedDegree_induce hbdd Ac
  obtain ⟨d, hd_lc, hd_sep⟩ := hG'.exists_locallyConstant_rDiscrete_coloring hacyc' hdeg' 7
  let adjA : Ac → Bool := fun x ↦ decide (x.1 ∈ G.neighborSetUnion A)
  have hadjA_lc : IsLocallyConstant adjA := by
    have hcl : IsClopen ((Subtype.val : Ac → X) ⁻¹' G.neighborSetUnion A) :=
      (hG.isClopen_neighborSetUnion hAc).preimage continuous_subtype_val
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro b
    cases b
    · have hpre : adjA ⁻¹' {false} = ((Subtype.val : Ac → X) ⁻¹' G.neighborSetUnion A)ᶜ := by
        ext x; simp [adjA]
      rw [hpre]; exact hcl.compl.isOpen
    · have hpre : adjA ⁻¹' {true} = (Subtype.val : Ac → X) ⁻¹' G.neighborSetUnion A := by
        ext x; simp [adjA]
      rw [hpre]; exact hcl.isOpen
  have hray7_eq_6 : ∀ {u v : Ac}, G'.Adj u v → rayData G' 7 u v = rayData G' 6 u v := by
    intro u v huv
    by_contra hne
    obtain ⟨e, q, hq_path, hq_len⟩ := exists_path_of_rayData_ne hbdd' hacyc' 6 huv hne
    have hle := path_length_le_seven_of_four_covering hbdd hA_cov (Walk.cons huv q) hq_path
    omega
  have hd_edge : ∀ {x y : Ac}, G'.Adj x y →
      d (rayData G' 7 y x).2 ≠ d (rayData G' 7 x y).2 := by
    intro x y hxy
    obtain ⟨_, _, q₁, hp₁, hl₁⟩ := rayData_spec hbdd' hacyc' 7 hxy
    obtain ⟨_, _, q₂, hp₂, hl₂⟩ := rayData_spec hbdd' hacyc' 7 hxy.symm
    let P := q₂.reverse.append (Walk.cons hxy q₁)
    have hP_path : P.IsPath := glue_paths_across_edge hacyc' hxy hp₁ hp₂
    have hP_len : P.length ≤ 7 := path_length_le_seven_of_four_covering hbdd hA_cov P hP_path
    have hne : (rayData G' 7 y x).2 ≠ (rayData G' 7 x y).2 := by
      intro heq
      have hlen_pos : 0 < P.length := by simp [P]
      have h0 : P.getVert 0 = P.getVert P.length := by
        rw [Walk.getVert_zero, Walk.getVert_length]; exact heq
      exact getVert_ne_of_isPath hP_path (Nat.zero_le _) le_rfl (by omega) h0
    have hed : G'.edist (rayData G' 7 y x).2 (rayData G' 7 x y).2 ≤ (7 : ℕ) :=
      P.edist_le.trans (Nat.cast_le.mpr hP_len)
    exact hd_sep hne hed
  have hd_two : ∀ {x y z : Ac}, G'.Adj x y → G'.Adj x z → y ≠ z →
      d (rayData G' 7 x y).2 ≠ d (rayData G' 7 x z).2 := by
    intro x y z hxy hxz hyz
    obtain ⟨_, _, q₁, hp₁, _⟩ := rayData_spec hbdd' hacyc' 7 hxy
    obtain ⟨_, _, q₂, hp₂, _⟩ := rayData_spec hbdd' hacyc' 7 hxz
    let P := (Walk.cons hxy q₁).reverse.append (Walk.cons hxz q₂)
    have hP_path : P.IsPath := glue_paths_at_vertex hacyc' hxy hxz hyz hp₁ hp₂
    have hP_len : P.length ≤ 7 := path_length_le_seven_of_four_covering hbdd hA_cov P hP_path
    have hne : (rayData G' 7 x y).2 ≠ (rayData G' 7 x z).2 := by
      intro heq
      have hlen_pos : 0 < P.length := by simp [P]
      have h0 : P.getVert 0 = P.getVert P.length := by
        rw [Walk.getVert_zero, Walk.getVert_length]; exact heq
      exact getVert_ne_of_isPath hP_path (Nat.zero_le _) le_rfl (by omega) h0
    have hed : G'.edist (rayData G' 7 x y).2 (rayData G' 7 x z).2 ≤ (7 : ℕ) :=
      P.edist_le.trans (Nat.cast_le.mpr hP_len)
    exact hd_sep hne hed
  let fComp : Ac → Fin 5 := fun x ↦
    if h1 : (G'.neighborSet x).ncard = 1 then
      let y := Classical.choose (exists_unique_neighbor_of_ncard_eq_one h1)
      let r := rayData G' 7 x y
      orientColor d adjA 0 x r.1 r.2
    else if h2 : (G'.neighborSet x).ncard = 2 then
      let h := exists_two_neighbors_of_ncard_eq_two hbdd' h2
      let y := Classical.choose h
      let z := Classical.choose (Classical.choose_spec h)
      let r₁ := rayData G' 7 x y
      let r₂ := rayData G' 7 x z
      orientColor d adjA r₁.1 r₁.2 r₂.1 r₂.2
    else 1
  have hfComp_deg1 : ∀ {x y : Ac}, (G'.neighborSet x).ncard = 1 → G'.Adj x y →
      fComp x = orientColor d adjA 0 x (rayData G' 7 x y).1 (rayData G' 7 x y).2 := by
    intro x y h1 hxy
    simp only [fComp, h1, ↓reduceDIte]
    have hy_eq : Classical.choose (exists_unique_neighbor_of_ncard_eq_one h1) = y :=
      ((Classical.choose_spec (exists_unique_neighbor_of_ncard_eq_one h1)).2 y hxy).symm
    rw [hy_eq]
  have hfComp_deg2 : ∀ {x y z : Ac}, (G'.neighborSet x).ncard = 2 →
      G'.Adj x y → G'.Adj x z → y ≠ z →
      fComp x = orientColor d adjA (rayData G' 7 x y).1 (rayData G' 7 x y).2
        (rayData G' 7 x z).1 (rayData G' 7 x z).2 := by
    intro x y z h2 hxy hxz hyz
    have h1 : (G'.neighborSet x).ncard ≠ 1 := by omega
    dsimp only [fComp]
    split_ifs with h1'
    · exact False.elim (h1 h1')
    · set h := exists_two_neighbors_of_ncard_eq_two hbdd' h2
      set y₀ := Classical.choose h
      set z₀ := Classical.choose (Classical.choose_spec h)
      have hspec : G'.Adj x y₀ ∧ G'.Adj x z₀ ∧ y₀ ≠ z₀ :=
        Classical.choose_spec (Classical.choose_spec h)
      change orientColor d adjA (rayData G' 7 x y₀).1 (rayData G' 7 x y₀).2
        (rayData G' 7 x z₀).1 (rayData G' 7 x z₀).2 = _
      rcases eq_or_eq_of_adj_of_hasBoundedDegree_two hbdd' hxy hxz hyz hspec.1 with hy0 | hy0 <;>
        rcases eq_or_eq_of_adj_of_hasBoundedDegree_two hbdd' hxy hxz hyz hspec.2.1 with hz0 | hz0
      · exact False.elim (hspec.2.2 (hy0.trans hz0.symm))
      · rw [hy0, hz0]
      · rw [hy0, hz0]
        exact orientColor_comm d adjA _ _ _ _ (hd_two hxz hxy hyz.symm)
      · exact False.elim (hspec.2.2 (hy0.trans hz0.symm))
  have hfComp_edge_formula : ∀ {x y : Ac}, G'.Adj x y →
      fComp x = orientColor d adjA ((rayData G' 7 y x).1 - 1) (rayData G' 7 y x).2
        (rayData G' 7 x y).1 (rayData G' 7 x y).2 := by
    intro x y hxy
    rcases ncard_neighborSet_eq_one_or_two hbdd' hxy.symm with h1 | h2
    · rw [hfComp_deg1 h1 hxy]
      have hnone : nextOnPath G' y x = none := (nextOnPath_eq_none_iff hbdd' hxy.symm).mpr h1
      have hray : rayData G' 7 y x = (1, x) := by rw [rayData, hnone]
      rw [hray]
      rfl
    · obtain ⟨z, hxz, hzy⟩ := (exists_other_neighbor_iff_ncard_eq_two hbdd' hxy.symm).mpr h2
      rw [hfComp_deg2 h2 hxz hxy hzy]
      have hsome : nextOnPath G' y x = some z :=
        (nextOnPath_eq_some_iff hbdd' hxy.symm).mpr ⟨hxz, hzy⟩
      have hray : rayData G' 7 y x = ((rayData G' 7 x z).1 + 1, (rayData G' 7 x z).2) := by
        rw [rayData, hsome]
        dsimp only
        rw [← hray7_eq_6 hxz]
      rw [hray]
      simp
  have hfComp_hom : ∀ {x y : Ac}, G'.Adj x y → (sepGraph 2).Adj (fComp x) (fComp y) := by
    intro x y hxy
    rw [hfComp_edge_formula hxy, hfComp_edge_formula hxy.symm]
    rw [orientColor_comm d adjA ((rayData G' 7 x y).1 - 1) (rayData G' 7 x y).2
      (rayData G' 7 y x).1 (rayData G' 7 y x).2 (hd_edge hxy).symm]
    have hge1 : 1 ≤ (rayData G' 7 y x).1 := (rayData_spec hbdd' hacyc' 7 hxy.symm).1
    have hge2 : 1 ≤ (rayData G' 7 x y).1 := (rayData_spec hbdd' hacyc' 7 hxy).1
    set a := (rayData G' 7 y x).1 - 1
    set b := (rayData G' 7 x y).1 - 1
    have ha : (rayData G' 7 y x).1 = a + 1 := by omega
    have hb : (rayData G' 7 x y).1 = b + 1 := by omega
    rw [ha, hb]
    exact orientColor_adj_step d adjA a b (rayData G' 7 y x).2 (rayData G' 7 x y).2
  have hfComp_lc : IsLocallyConstant fComp := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x₀
    have hcard_le : (G'.neighborSet x₀).ncard ≤ 2 :=
      ((SimpleGraph.hasBoundedDegree_iff_finite_ncard_le).mp hbdd' x₀).2
    by_cases h0 : (G'.neighborSet x₀).ncard = 0
    · filter_upwards [(hdeg'.isLocallyConstant_ncard.isOpen_fiber 0).mem_nhds h0] with x hx
      have hx0 : (G'.neighborSet x).ncard = 0 := hx
      dsimp only [fComp]
      split_ifs <;> omega
    · by_cases h1 : (G'.neighborSet x₀).ncard = 1
      · obtain ⟨U₀, _, ν, hU₀c, hx₀U₀, -, -, -, hν_cont, hν_spec⟩ :=
          hG'.exists_local_continuous_neighbor_selectors hdeg' x₀ h1
        have hadj₀ : ∀ z : U₀, G'.Adj z.1 (ν 0 z) := by
          intro z
          change ν 0 z ∈ G'.neighborSet z.1
          rw [(hν_spec z).2.2]
          exact ⟨0, rfl⟩
        obtain ⟨W, hWU₀, hWc, hx₀W, hlen_const, hend_cont⟩ :=
          exists_clopen_rayData_continuous hG' hdeg' hbdd' 7 hU₀c hx₀U₀
            Subtype.val (ν 0) continuous_subtype_val (hν_cont 0) hadj₀
        let e : W → Ac := fun z ↦ (rayData G' 7 z.1 (ν 0 ⟨z.1, hWU₀ z.2⟩)).2
        let z₀ : W := ⟨x₀, hx₀W⟩
        let S : Set W :=
          (fun z : W ↦ d z.1) ⁻¹' {d x₀} ∩
          (fun z : W ↦ d (e z)) ⁻¹' {d (e z₀)} ∩
          (fun z : W ↦ adjA z.1) ⁻¹' {adjA x₀} ∩
          (fun z : W ↦ adjA (e z)) ⁻¹' {adjA (e z₀)}
        have hSo : IsOpen S :=
          ((((hd_lc.isOpen_fiber (d x₀)).preimage continuous_subtype_val).inter
            ((hd_lc.isOpen_fiber (d (e z₀))).preimage hend_cont)).inter
            ((hadjA_lc.isOpen_fiber (adjA x₀)).preimage continuous_subtype_val)).inter
            ((hadjA_lc.isOpen_fiber (adjA (e z₀))).preimage hend_cont)
        have hU_open : IsOpen ((Subtype.val : W → Ac) '' S) :=
          hWc.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hSo
        have hx₀_mem : x₀ ∈ (Subtype.val : W → Ac) '' S :=
          ⟨z₀, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        filter_upwards [hU_open.mem_nhds hx₀_mem] with x hx
        rcases hx with ⟨z, hzS, rfl⟩
        have hz_card : (G'.neighborSet z.1).ncard = 1 := by
          rw [(hν_spec ⟨z.1, hWU₀ z.2⟩).2.2,
            Set.ncard_range_of_injective (hν_spec ⟨z.1, hWU₀ z.2⟩).2.1]
          simp
        rw [hfComp_deg1 hz_card (hadj₀ ⟨z.1, hWU₀ z.2⟩),
          hfComp_deg1 h1 (hadj₀ ⟨x₀, hx₀U₀⟩)]
        have hdz : d z.1 = d x₀ := hzS.1.1.1
        have hde : d (e z) = d (e z₀) := hzS.1.1.2
        have haz : adjA z.1 = adjA x₀ := hzS.1.2
        have hae : adjA (e z) = adjA (e z₀) := hzS.2
        dsimp only [e, z₀] at hde hae
        have hlen := hlen_const z
        simp only [orientColor, hdz, hde, haz, hae, hlen]
      · have h2 : (G'.neighborSet x₀).ncard = 2 := by omega
        obtain ⟨U₀, _, ν, hU₀c, hx₀U₀, -, -, -, hν_cont, hν_spec⟩ :=
          hG'.exists_local_continuous_neighbor_selectors hdeg' x₀ h2
        have hadj₀ : ∀ i : Fin 2, ∀ z : U₀, G'.Adj z.1 (ν i z) := by
          intro i z
          change ν i z ∈ G'.neighborSet z.1
          rw [(hν_spec z).2.2]
          exact ⟨i, rfl⟩
        obtain ⟨W₁, hW₁U₀, hW₁c, hx₀W₁, hlen₁_const, hend₁_cont⟩ :=
          exists_clopen_rayData_continuous hG' hdeg' hbdd' 7 hU₀c hx₀U₀
            Subtype.val (ν 0) continuous_subtype_val (hν_cont 0) (hadj₀ 0)
        obtain ⟨W₂, hW₂W₁, hW₂c, hx₀W₂, hlen₂_const, hend₂_cont⟩ :=
          exists_clopen_rayData_continuous hG' hdeg' hbdd' 7 hW₁c hx₀W₁
            Subtype.val (fun z : W₁ ↦ ν 1 ⟨z.1, hW₁U₀ z.2⟩) continuous_subtype_val
            ((hν_cont 1).comp (continuous_subtype_val.subtype_mk _))
            (fun z : W₁ ↦ hadj₀ 1 ⟨z.1, hW₁U₀ z.2⟩)
        have hW₂U₀ : W₂ ⊆ U₀ := hW₂W₁.trans hW₁U₀
        let e₁ : W₂ → Ac := fun z ↦ (rayData G' 7 z.1 (ν 0 ⟨z.1, hW₂U₀ z.2⟩)).2
        let e₂ : W₂ → Ac := fun z ↦ (rayData G' 7 z.1 (ν 1 ⟨z.1, hW₂U₀ z.2⟩)).2
        have he₁_cont : Continuous e₁ :=
          hend₁_cont.comp (continuous_subtype_val.subtype_mk (fun z ↦ hW₂W₁ z.2))
        have he₂_cont : Continuous e₂ := hend₂_cont
        let z₀ : W₂ := ⟨x₀, hx₀W₂⟩
        let S : Set W₂ :=
          (fun z : W₂ ↦ d (e₁ z)) ⁻¹' {d (e₁ z₀)} ∩
          (fun z : W₂ ↦ d (e₂ z)) ⁻¹' {d (e₂ z₀)} ∩
          (fun z : W₂ ↦ adjA (e₁ z)) ⁻¹' {adjA (e₁ z₀)} ∩
          (fun z : W₂ ↦ adjA (e₂ z)) ⁻¹' {adjA (e₂ z₀)}
        have hSo : IsOpen S :=
          ((((hd_lc.isOpen_fiber (d (e₁ z₀))).preimage he₁_cont).inter
            ((hd_lc.isOpen_fiber (d (e₂ z₀))).preimage he₂_cont)).inter
            ((hadjA_lc.isOpen_fiber (adjA (e₁ z₀))).preimage he₁_cont)).inter
            ((hadjA_lc.isOpen_fiber (adjA (e₂ z₀))).preimage he₂_cont)
        have hU_open : IsOpen ((Subtype.val : W₂ → Ac) '' S) :=
          hW₂c.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hSo
        have hx₀_mem : x₀ ∈ (Subtype.val : W₂ → Ac) '' S :=
          ⟨z₀, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        filter_upwards [hU_open.mem_nhds hx₀_mem] with x hx
        rcases hx with ⟨z, hzS, rfl⟩
        have hz_card : (G'.neighborSet z.1).ncard = 2 := by
          rw [(hν_spec ⟨z.1, hW₂U₀ z.2⟩).2.2,
            Set.ncard_range_of_injective (hν_spec ⟨z.1, hW₂U₀ z.2⟩).2.1]
          simp
        have hne_z : ν 0 ⟨z.1, hW₂U₀ z.2⟩ ≠ ν 1 ⟨z.1, hW₂U₀ z.2⟩ :=
          (hν_spec ⟨z.1, hW₂U₀ z.2⟩).2.1.ne (by decide)
        have hne_0 : ν 0 ⟨x₀, hx₀U₀⟩ ≠ ν 1 ⟨x₀, hx₀U₀⟩ :=
          (hν_spec ⟨x₀, hx₀U₀⟩).2.1.ne (by decide)
        rw [hfComp_deg2 hz_card (hadj₀ 0 ⟨z.1, hW₂U₀ z.2⟩) (hadj₀ 1 ⟨z.1, hW₂U₀ z.2⟩) hne_z,
          hfComp_deg2 h2 (hadj₀ 0 ⟨x₀, hx₀U₀⟩) (hadj₀ 1 ⟨x₀, hx₀U₀⟩) hne_0]
        have hde₁ : d (e₁ z) = d (e₁ z₀) := hzS.1.1.1
        have hde₂ : d (e₂ z) = d (e₂ z₀) := hzS.1.1.2
        have hae₁ : adjA (e₁ z) = adjA (e₁ z₀) := hzS.1.2
        have hae₂ : adjA (e₂ z) = adjA (e₂ z₀) := hzS.2
        dsimp only [e₁, e₂, z₀] at hde₁ hde₂ hae₁ hae₂
        have hlen₁ := hlen₁_const ⟨z.1, hW₂W₁ z.2⟩
        have hlen₂ := hlen₂_const z
        simp only [orientColor, hde₁, hde₂, hae₁, hae₂, hlen₁, hlen₂]
  have hfComp_adj_zero : ∀ {u : Ac} {a : X}, a ∈ A → G.Adj u.1 a →
      (sepGraph 2).Adj (fComp u) 0 := by
    intro u a haA hua
    have hu_card : (G'.neighborSet u).ncard ≤ 1 := by
      have hsub : Subtype.val '' (G'.neighborSet u) ⊆ G.neighborSet u.1 \ {a} := by
        rintro z ⟨⟨w, hw⟩, hwm, rfl⟩
        refine ⟨hwm, fun hza ↦ hw ?_⟩
        have hwa : w = a := mem_singleton_iff.mp hza
        exact hwa ▸ haA
      have hfin := ((SimpleGraph.hasBoundedDegree_iff_finite_ncard_le).mp hbdd u.1).1
      have hle2 := ((SimpleGraph.hasBoundedDegree_iff_finite_ncard_le).mp hbdd u.1).2
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
      have hle := Set.ncard_le_ncard hsub hfin.sdiff
      have ha_mem : a ∈ G.neighborSet u.1 := hua
      rw [Set.ncard_sdiff_singleton_of_mem ha_mem] at hle
      omega
    by_cases hu0 : (G'.neighborSet u).ncard = 0
    · have : fComp u = 1 := by
        dsimp only [fComp]
        split_ifs <;> omega
      rw [this]; simp [sepGraph_adj]
    · have hu1 : (G'.neighborSet u).ncard = 1 := by omega
      obtain ⟨z, huz, _⟩ := exists_unique_neighbor_of_ncard_eq_one hu1
      rw [hfComp_deg1 hu1 huz]
      unfold orientColor
      by_cases hlt : d u < d (rayData G' 7 u z).2
      · simp only [hlt, ↓reduceIte, Nat.zero_add]
        refine pathColor_zero_adj_zero (fun _ ↦ ?_)
        simp only [adjA, decide_eq_true_eq]
        exact ⟨a, haA, hua.symm⟩
      · simp only [hlt, ↓reduceIte, Nat.zero_add]
        refine pathColor_last_adj_zero (fun hp1 ↦ ?_)
        simp only [adjA, decide_eq_false_iff_not]
        rintro ⟨a', ha'A, ha'e⟩
        obtain ⟨_, _, q, _, hq_len⟩ := rayData_spec hbdd' hacyc' 7 huz
        have hq0 : q.length = 0 := by omega
        have hez : (rayData G' 7 u z).2 = z := by
          have h0 := Walk.getVert_zero q
          have hL := Walk.getVert_length q
          rw [hq0, h0] at hL
          exact hL.symm
        rw [hez] at ha'e
        have ha_ne_a' : a ≠ a' := by
          rintro rfl
          let c : G.Walk a a :=
            Walk.cons hua.symm (Walk.cons huz (Walk.cons ha'e.symm Walk.nil))
          have hc : c.IsCycle := by
            have hau : a ≠ u.1 := fun h ↦ u.2 (h ▸ haA)
            have haz : a ≠ z.1 := fun h ↦ z.2 (h ▸ haA)
            have huz' : u.1 ≠ z.1 := fun h ↦ huz.ne (Subtype.ext h)
            rw [Walk.isCycle_def]
            refine ⟨?_, by simp [c], ?_⟩
            · rw [Walk.isTrail_def]
              have hedges : c.edges = [s(a, u.1), s(u.1, z.1), s(z.1, a)] := rfl
              simp [hedges, hau, haz, huz', hau.symm, haz.symm]
            · have hsupp : c.support.tail = [u.1, z.1, a] := rfl
              simp [hsupp, huz', hau.symm, haz.symm]
          exact hacyc c hc
        have hgt := hA_disc a haA a' ha'A ha_ne_a'
        let w : G.Walk a a' :=
          Walk.cons hua.symm (Walk.cons huz (Walk.cons ha'e.symm Walk.nil))
        have hed : G.edist a a' ≤ (3 : ℕ) := w.edist_le
        exact not_lt.mpr (hed.trans (by decide : ((3 : ℕ) : ℕ∞) ≤ (4 : ℕ))) hgt
  let f : X → Fin 5 := fun x ↦ if hx : x ∈ A then 0 else fComp ⟨x, hx⟩
  refine ⟨f, ?_, ?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : x ∈ A
    · filter_upwards [hAc.isOpen.mem_nhds hx] with y hy
      simp [f, hx, hy]
    · have hVo : IsOpen (fComp ⁻¹' {fComp ⟨x, hx⟩}) := hfComp_lc.isOpen_fiber _
      have hUo : IsOpen ((Subtype.val : Ac → X) '' (fComp ⁻¹' {fComp ⟨x, hx⟩})) :=
        hAc.compl.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hVo
      filter_upwards [hUo.mem_nhds ⟨⟨x, hx⟩, rfl, rfl⟩] with y hy
      rcases hy with ⟨z, hzV, rfl⟩
      have hzn : z.1 ∉ A := z.2
      simp only [f, hzn, hx, ↓reduceDIte]
      exact hzV
  · intro x y hxy
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · have hgt := hA_disc x hx y hy hxy.ne
      have h1 : G.edist x y = 1 := G.edist_eq_one_iff_adj.mpr hxy
      rw [h1] at hgt
      exact False.elim (not_lt.mpr (show (1 : ℕ∞) ≤ (4 : ℕ) by decide) hgt)
    · simp only [f, hx, hy, ↓reduceDIte]
      exact (hfComp_adj_zero (u := ⟨y, hy⟩) hx hxy.symm).symm
    · simp only [f, hx, hy, ↓reduceDIte]
      exact hfComp_adj_zero (u := ⟨x, hx⟩) hy hxy
    · simp only [f, hx, hy, ↓reduceDIte]
      exact hfComp_hom (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) hxy

/-- Every acyclic continuous graph of bounded degree `Δ ≥ 2` with continuous degree on a
second-countable Hausdorff space admits a locally constant homomorphism to `sepGraph Δ`. -/
theorem exists_locallyConstant_hom_sepGraph {Δ : ℕ} (hΔ : 2 ≤ Δ)
    {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {G : SimpleGraph X} (hG : G.IsContinuousGraph) (hacyc : G.IsAcyclic)
    (hdeg : G.HasContinuousDegree) (hbdd : G.HasBoundedDegree Δ) :
    ∃ f : X → Fin (Δ + 3), IsLocallyConstant f ∧
      ∀ ⦃x y : X⦄, G.Adj x y → (sepGraph Δ).Adj (f x) (f y) := by
  classical
  induction Δ, hΔ using Nat.le_induction generalizing X with
  | base =>
    exact exists_locallyConstant_hom_sepGraph_two hG hacyc hdeg hbdd
  | succ Δ hΔ ih =>
    obtain ⟨I, hIc, hIi, hImax⟩ :=
      hG.exists_isClopen_maximal_isIndepSet_of_hasBoundedDegree hbdd
    let Ic : Set X := Iᶜ
    have hG' : (G.induce Ic).IsContinuousGraph := hG.induce_of_isClopen hIc.compl
    have hacyc' : (G.induce Ic).IsAcyclic := isAcyclic_induce hacyc Ic
    have hdeg' : (G.induce Ic).HasContinuousDegree := hdeg.induce_of_isClopen hG hIc.compl
    have hbdd' : (G.induce Ic).HasBoundedDegree Δ :=
      hasBoundedDegree_induce_compl_of_maximal_isIndepSet hbdd hImax
    obtain ⟨f', hf'_lc, hf'_hom⟩ := ih hG' hacyc' hdeg' hbdd'
    let f : X → Fin (Δ + 4) := fun x ↦
      if hx : x ∈ I then Fin.last (Δ + 3) else (f' ⟨x, hx⟩).castSucc
    refine ⟨f, ?_, ?_⟩
    · rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      by_cases hx : x ∈ I
      · filter_upwards [hIc.isOpen.mem_nhds hx] with y hy
        simp [f, hx, hy]
      · have hVo : IsOpen (f' ⁻¹' {f' ⟨x, hx⟩}) := hf'_lc.isOpen_fiber _
        have hUo : IsOpen ((Subtype.val : Ic → X) '' (f' ⁻¹' {f' ⟨x, hx⟩})) :=
          hIc.compl.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hVo
        filter_upwards [hUo.mem_nhds ⟨⟨x, hx⟩, rfl, rfl⟩] with y hy
        rcases hy with ⟨z, hzV, rfl⟩
        have hzn : z.1 ∉ I := z.2
        simp only [f, hzn, hx, ↓reduceDIte]
        exact congrArg Fin.castSucc hzV
    · intro x y hxy
      by_cases hx : x ∈ I <;> by_cases hy : y ∈ I
      · exact False.elim (hIi hx hy hxy.ne hxy)
      · simp only [f, hx, hy, ↓reduceDIte]
        exact sepGraph_adj_last_castSucc hΔ (f' ⟨y, hy⟩)
      · simp only [f, hx, hy, ↓reduceDIte]
        exact sepGraph_adj_castSucc_last hΔ (f' ⟨x, hx⟩)
      · simp only [f, hx, hy, ↓reduceDIte]
        exact (sepGraph_adj_castSucc).mpr (hf'_hom (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) hxy)

/-- For every `Δ ≥ 2`, the homomorphism LCL `homLCL Δ (sepGraph Δ)` belongs to `CONTINUOUS`. -/
theorem inCONTINUOUS_homLCL_sepGraph {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    InCONTINUOUS (homLCL Δ (sepGraph Δ)) := by
  rw [inCONTINUOUS_iff]
  intro X _ _ G hreg hacyc hG
  obtain ⟨f, hf_lc, hf_hom⟩ := exists_locallyConstant_hom_sepGraph hΔ hG hacyc
    hreg.hasContinuousDegree hreg.hasBoundedDegree
  let c : RegGraph.DirectedEdge G → Fin (Δ + 3) := fun e ↦ f e.1.1
  refine ⟨c, ?_, ?_⟩
  · rw [isContinuousColoring_iff]
    intro σ
    have hpre : c ⁻¹' {σ} =
        (fun e : RegGraph.DirectedEdge G ↦ e.1.1) ⁻¹' (f ⁻¹' {σ}) := rfl
    rw [hpre]
    exact (hf_lc.isOpen_fiber σ).preimage (continuous_fst.comp continuous_subtype_val)
  · rw [LCL.isSimpleGraphColoring_iff]
    refine ⟨fun x ↦ ?_, fun x y h ↦ ?_⟩
    · refine (mem_homLCL_V).mpr ⟨f x, ?_⟩
      rw [LCL.sgVertexColors_def]
      have hmap : ((hreg.finite_neighborSet x).toFinset.attach.val.map
          fun p ↦ c ⟨(x, p.1), (Set.Finite.mem_toFinset _).mp p.2⟩) =
          (hreg.finite_neighborSet x).toFinset.attach.val.map (fun _ ↦ f x) := rfl
      rw [hmap, multiset_map_const_eq_replicate]
      have hcard : ((hreg.finite_neighborSet x).toFinset.attach.val).card = Δ := by
        simp only [Finset.card_val, Finset.card_attach]
        rw [← Set.ncard_eq_toFinset_card _ (hreg.finite_neighborSet x), hreg.ncard_neighborSet x]
      rw [hcard]
    · exact (mem_homLCL_E).mpr ⟨f x, f y, hf_hom h, rfl⟩

end Papers.arxiv_2208_06689
