module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Dubroff, António Girão, Eoin
   Hurley, Corrine Yap, "Tower Gaps in Multicolour Ramsey Numbers", arXiv:2202.14032 (v2),
   https://arxiv.org/abs/2202.14032, DOI: https://doi.org/10.1017/fms.2023.89. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_14032.Defs
import Mathlib.Data.Finset.Interval
import Mathlib.Combinatorics.Pigeonhole

/-!
# Burr–Erdős Counterexample for 3-Uniform Hypergraphs

Formalizes the counterexample to the hypergraph Burr–Erdős conjecture for 2-coloured
3-uniform hypergraphs (Proposition `nbe` in Dubroff–Girão–Hurley–Yap, `arXiv:2202.14032v2`):

* `burrErdosGraph` and `card_burrErdosGraph_verts` — the 3-uniform hypergraph $H$ on
  $n + \binom{n}{2} + 1$ vertices formed from an $n$-vertex set $V$ and an ordered backbone
  $B$ of $\binom{n}{2} + 1$ vertices, with two edge-to-backbone triples per pair in $V$ and
  all 3-subsets within each 5-vertex window along $B$.
* `burrErdosGraph_isDegenerate` — proof that $H$ is 8-degenerate.
* `burrErdosGraph_ramsey_lower` — proof that $r_3(H; 2, 2) > \lfloor n / 4 \rfloor \cdot
  \lfloor n^2 / 2 \rfloor$ for all $n \ge 8$.
* `proposition_burr_erdos_counterexample` — rescaled single-constant statement showing that
  for $C = 137$ and every $n \ge 1$, there exists an 8-degenerate 3-uniform hypergraph on
  $C n^2$ vertices with 2-colour Ramsey number at least $C n^3$.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2202_14032

open Finset

/-! ### Construction of the Burr–Erdős Hypergraph -/

private lemma card_pairs (n : ℕ) :
    Fintype.card {e : Finset (Fin n) // e.card = 2} = n.choose 2 := by
  have h : (Finset.univ.filter fun e : Finset (Fin n) => e.card = 2) =
      (Finset.univ : Finset (Fin n)).powersetCard 2 := by
    ext e
    simp [Finset.mem_powersetCard]
  rw [Fintype.card_subtype, h, Finset.card_powersetCard, Finset.card_fin]

private noncomputable def edgeEquiv (n : ℕ) :
    {e : Finset (Fin n) // e.card = 2} ≃ Fin (n.choose 2) :=
  Fintype.equivOfCardEq (by rw [card_pairs, Fintype.card_fin])

private def inlEmb (n : ℕ) : Fin n ↪ Fin n ⊕ Fin (n.choose 2 + 1) :=
  ⟨Sum.inl, Sum.inl_injective⟩

private def inrEmb (n : ℕ) : Fin (n.choose 2 + 1) ↪ Fin n ⊕ Fin (n.choose 2 + 1) :=
  ⟨Sum.inr, Sum.inr_injective⟩

private noncomputable def type1Edge (n : ℕ) (i : Fin (n.choose 2))
    (j : Fin (n.choose 2 + 1)) : Finset (Fin n ⊕ Fin (n.choose 2 + 1)) :=
  insert (Sum.inr j) (((edgeEquiv n).symm i).1.map (inlEmb n))

private lemma card_type1Edge (n : ℕ) (i : Fin (n.choose 2))
    (j : Fin (n.choose 2 + 1)) : (type1Edge n i j).card = 3 := by
  unfold type1Edge
  have hnot : Sum.inr j ∉ ((edgeEquiv n).symm i).1.map (inlEmb n) := by
    simp [inlEmb]
  rw [Finset.card_insert_of_notMem hnot, Finset.card_map, ((edgeEquiv n).symm i).2]

private lemma sum_inr_mem_type1Edge_iff (n : ℕ) (i : Fin (n.choose 2))
    (j j₀ : Fin (n.choose 2 + 1)) :
    Sum.inr j₀ ∈ type1Edge n i j ↔ j₀ = j := by
  unfold type1Edge
  simp [inlEmb]

private noncomputable def type1EdgesLeft (n : ℕ) :
    Finset (Finset (Fin n ⊕ Fin (n.choose 2 + 1))) :=
  Finset.univ.image fun i : Fin (n.choose 2) => type1Edge n i i.castSucc

private noncomputable def type1EdgesRight (n : ℕ) :
    Finset (Finset (Fin n ⊕ Fin (n.choose 2 + 1))) :=
  Finset.univ.image fun i : Fin (n.choose 2) => type1Edge n i i.succ

private noncomputable def type1Edges (n : ℕ) :
    Finset (Finset (Fin n ⊕ Fin (n.choose 2 + 1))) :=
  type1EdgesLeft n ∪ type1EdgesRight n

private def InWindow (m : ℕ) (s : Finset (Fin (m + 1))) : Prop :=
  ∃ a : Fin (m + 1), a.val + 4 < m + 1 ∧ ∀ x ∈ s, a.val ≤ x.val ∧ x.val ≤ a.val + 4

private instance instDecidablePredInWindow (m : ℕ) :
    DecidablePred (InWindow m) := by
  intro s
  unfold InWindow
  infer_instance

private def type2Subsets (m : ℕ) : Finset (Finset (Fin (m + 1))) :=
  ((Finset.univ : Finset (Fin (m + 1))).powersetCard 3).filter (InWindow m)

private def type2Edges (n : ℕ) :
    Finset (Finset (Fin n ⊕ Fin (n.choose 2 + 1))) :=
  (type2Subsets (n.choose 2)).image (Finset.map (inrEmb n))

/-- The 3-uniform hypergraph on `Fin n ⊕ Fin (n.choose 2 + 1)` with edge-to-backbone triples
for every pair in `Fin n` and all 3-subsets within every 5-vertex window of the backbone. -/
noncomputable def burrErdosGraph (n : ℕ) :
    TauCeti.UniformHypergraph 3 (Fin n ⊕ Fin (n.choose 2 + 1)) where
  edges := type1Edges n ∪ type2Edges n
  edge_card := by
    intro e he
    rw [Finset.mem_union] at he
    rcases he with h1 | h2
    · rw [type1Edges, Finset.mem_union] at h1
      rcases h1 with hL | hR
      · rw [type1EdgesLeft, Finset.mem_image] at hL
        obtain ⟨i, -, rfl⟩ := hL
        exact card_type1Edge n i i.castSucc
      · rw [type1EdgesRight, Finset.mem_image] at hR
        obtain ⟨i, -, rfl⟩ := hR
        exact card_type1Edge n i i.succ
    · rw [type2Edges, Finset.mem_image] at h2
      obtain ⟨s, hs, rfl⟩ := h2
      rw [type2Subsets, Finset.mem_filter, Finset.mem_powersetCard] at hs
      rw [Finset.card_map, hs.1.2]

/-- The number of vertices of `burrErdosGraph n` is `n + n.choose 2 + 1`. -/
theorem card_burrErdosGraph_verts (n : ℕ) :
    Fintype.card (Fin n ⊕ Fin (n.choose 2 + 1)) = n + n.choose 2 + 1 := by
  simp [Fintype.card_sum, Nat.add_assoc]

private lemma type1Edge_castSucc_mem (n : ℕ) (i : Fin (n.choose 2)) :
    type1Edge n i i.castSucc ∈ (burrErdosGraph n).edges :=
  Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))

private lemma type1Edge_succ_mem (n : ℕ) (i : Fin (n.choose 2)) :
    type1Edge n i i.succ ∈ (burrErdosGraph n).edges :=
  Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))

private lemma type2Edge_mem {n : ℕ} {s : Finset (Fin (n.choose 2 + 1))}
    (hcard : s.card = 3) (hwin : InWindow (n.choose 2) s) :
    s.map (inrEmb n) ∈ (burrErdosGraph n).edges := by
  refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, ?_, rfl⟩)
  rw [type2Subsets, Finset.mem_filter, Finset.mem_powersetCard]
  exact ⟨⟨Finset.subset_univ s, hcard⟩, hwin⟩

/-! ### 8-Degeneracy -/

private lemma exists_inr_mem_of_mem_edges {n : ℕ}
    {e : Finset (Fin n ⊕ Fin (n.choose 2 + 1))} (he : e ∈ (burrErdosGraph n).edges) :
    ∃ j : Fin (n.choose 2 + 1), Sum.inr j ∈ e := by
  change e ∈ type1Edges n ∪ type2Edges n at he
  rw [Finset.mem_union] at he
  rcases he with h1 | h2
  · rw [type1Edges, Finset.mem_union] at h1
    rcases h1 with hL | hR
    · rw [type1EdgesLeft, Finset.mem_image] at hL
      obtain ⟨i, -, rfl⟩ := hL
      exact ⟨i.castSucc, (sum_inr_mem_type1Edge_iff n i i.castSucc i.castSucc).mpr rfl⟩
    · rw [type1EdgesRight, Finset.mem_image] at hR
      obtain ⟨i, -, rfl⟩ := hR
      exact ⟨i.succ, (sum_inr_mem_type1Edge_iff n i i.succ i.succ).mpr rfl⟩
  · rw [type2Edges, Finset.mem_image] at h2
    obtain ⟨s, hs, rfl⟩ := h2
    rw [type2Subsets, Finset.mem_filter, Finset.mem_powersetCard] at hs
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j, hj⟩ := hne
    exact ⟨j, Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩

private lemma card_type1_incident_le (n : ℕ) (j₀ : Fin (n.choose 2 + 1))
    (U : Finset (Fin n ⊕ Fin (n.choose 2 + 1))) :
    ((type1Edges n).filter fun e => Sum.inr j₀ ∈ e ∧ e ⊆ U).card ≤ 2 := by
  rw [type1Edges, Finset.filter_union]
  have hL : ((type1EdgesLeft n).filter fun e => Sum.inr j₀ ∈ e ∧ e ⊆ U).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    rw [Finset.mem_filter, type1EdgesLeft, Finset.mem_image] at he₁ he₂
    obtain ⟨⟨i₁, -, rfl⟩, hmem₁, -⟩ := he₁
    obtain ⟨⟨i₂, -, rfl⟩, hmem₂, -⟩ := he₂
    rw [sum_inr_mem_type1Edge_iff] at hmem₁ hmem₂
    have hi : i₁ = i₂ := Fin.castSucc_injective _ (hmem₁.symm.trans hmem₂)
    rw [hi]
  have hR : ((type1EdgesRight n).filter fun e => Sum.inr j₀ ∈ e ∧ e ⊆ U).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    rw [Finset.mem_filter, type1EdgesRight, Finset.mem_image] at he₁ he₂
    obtain ⟨⟨i₁, -, rfl⟩, hmem₁, -⟩ := he₁
    obtain ⟨⟨i₂, -, rfl⟩, hmem₂, -⟩ := he₂
    rw [sum_inr_mem_type1Edge_iff] at hmem₁ hmem₂
    have hi : i₁ = i₂ := Fin.succ_injective _ (hmem₁.symm.trans hmem₂)
    rw [hi]
  calc
    (((type1EdgesLeft n).filter fun e => Sum.inr j₀ ∈ e ∧ e ⊆ U) ∪
      ((type1EdgesRight n).filter fun e => Sum.inr j₀ ∈ e ∧ e ⊆ U)).card
      ≤ ((type1EdgesLeft n).filter fun e => Sum.inr j₀ ∈ e ∧ e ⊆ U).card +
        ((type1EdgesRight n).filter fun e => Sum.inr j₀ ∈ e ∧ e ⊆ U).card :=
          Finset.card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add hL hR
    _ = 2 := rfl

private lemma card_type2_incident_le (n : ℕ) (U : Finset (Fin n ⊕ Fin (n.choose 2 + 1)))
    (j₀ : Fin (n.choose 2 + 1)) (hmin : ∀ j : Fin (n.choose 2 + 1), Sum.inr j ∈ U → j₀ ≤ j) :
    ((type2Edges n).filter fun e => Sum.inr j₀ ∈ e ∧ e ⊆ U).card ≤ 6 := by
  let m := n.choose 2
  let win : Finset ℕ := Finset.Ioc j₀.val (j₀.val + 4)
  let extract : Finset (Fin n ⊕ Fin (m + 1)) → Finset ℕ := fun e =>
    win.filter fun k => ∃ hk : k < m + 1, Sum.inr ⟨k, hk⟩ ∈ e
  have hextract_eq : ∀ s : Finset (Fin (m + 1)),
      s ∈ type2Subsets m → j₀ ∈ s → s.map (inrEmb n) ⊆ U →
      extract (s.map (inrEmb n)) = (s.erase j₀).image Fin.val := by
    intro s hs hj₀ hsub
    rw [type2Subsets, Finset.mem_filter, Finset.mem_powersetCard] at hs
    obtain ⟨⟨-, -⟩, ⟨a, -, ha⟩⟩ := hs
    ext k
    simp only [extract, win, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_map, inrEmb,
      Function.Embedding.coeFn_mk, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hgt, -⟩, hk, x, hx, hEq⟩
      have hxv : x = ⟨k, hk⟩ := Sum.inr.inj hEq
      subst hxv
      refine ⟨⟨k, hk⟩, ⟨?_, hx⟩, rfl⟩
      intro heq
      have : k = j₀.val := congrArg Fin.val heq
      omega
    · rintro ⟨x, ⟨hne, hx⟩, rfl⟩
      have hle : j₀ ≤ x := hmin x (hsub (Finset.mem_map.mpr ⟨x, hx, rfl⟩))
      have hlt : j₀.val < x.val := lt_of_le_of_ne hle (fun heq => hne (Fin.ext heq.symm))
      have ha_j₀ : a.val ≤ j₀.val := (ha j₀ hj₀).1
      have ha_x : x.val ≤ a.val + 4 := (ha x hx).2
      exact ⟨⟨hlt, by omega⟩, x.isLt, x, hx, rfl⟩
  have hmaps : ∀ e ∈ (type2Edges n).filter (fun e => Sum.inr j₀ ∈ e ∧ e ⊆ U),
      extract e ∈ win.powersetCard 2 := by
    intro e he
    rw [Finset.mem_filter, type2Edges, Finset.mem_image] at he
    obtain ⟨⟨s, hs, rfl⟩, hmem, hsub⟩ := he
    have hj₀ : j₀ ∈ s := by
      rw [Finset.mem_map] at hmem
      obtain ⟨x, hx, hxEq⟩ := hmem
      exact (Sum.inr.inj hxEq) ▸ hx
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    rw [hextract_eq s hs hj₀ hsub, Finset.card_image_of_injective _ Fin.val_injective]
    rw [type2Subsets, Finset.mem_filter, Finset.mem_powersetCard] at hs
    rw [Finset.card_erase_of_mem hj₀, hs.1.2]
  have hinj : Set.InjOn extract
      ↑((type2Edges n).filter fun e => Sum.inr j₀ ∈ e ∧ e ⊆ U) := by
    intro e₁ he₁ e₂ he₂ hEq
    simp only [Finset.mem_coe, Finset.mem_filter, type2Edges, Finset.mem_image] at he₁ he₂
    obtain ⟨⟨s₁, hs₁, rfl⟩, hmem₁, hsub₁⟩ := he₁
    obtain ⟨⟨s₂, hs₂, rfl⟩, hmem₂, hsub₂⟩ := he₂
    have hj₁ : j₀ ∈ s₁ := by
      rw [Finset.mem_map] at hmem₁
      obtain ⟨x, hx, hxEq⟩ := hmem₁
      exact (Sum.inr.inj hxEq) ▸ hx
    have hj₂ : j₀ ∈ s₂ := by
      rw [Finset.mem_map] at hmem₂
      obtain ⟨x, hx, hxEq⟩ := hmem₂
      exact (Sum.inr.inj hxEq) ▸ hx
    rw [hextract_eq s₁ hs₁ hj₁ hsub₁, hextract_eq s₂ hs₂ hj₂ hsub₂] at hEq
    have herase : s₁.erase j₀ = s₂.erase j₀ := by
      ext x
      have hx := Finset.ext_iff.mp hEq x.val
      simp only [Finset.mem_image] at hx
      constructor
      · intro h1
        obtain ⟨y, hy, hyEq⟩ := hx.mp ⟨x, h1, rfl⟩
        exact (Fin.ext hyEq) ▸ hy
      · intro h2
        obtain ⟨y, hy, hyEq⟩ := hx.mpr ⟨x, h2, rfl⟩
        exact (Fin.ext hyEq) ▸ hy
    have hsEq : s₁ = s₂ := by
      rw [← Finset.insert_erase hj₁, ← Finset.insert_erase hj₂, herase]
    rw [hsEq]
  calc
    ((type2Edges n).filter fun e => Sum.inr j₀ ∈ e ∧ e ⊆ U).card
      ≤ (win.powersetCard 2).card := Finset.card_le_card_of_injOn extract hmaps hinj
    _ = win.card.choose 2 := Finset.card_powersetCard 2 win
    _ = 6 := by
      have hcard : win.card = 4 := by
        simp [win, Nat.card_Ioc]
      rw [hcard]
      decide

private lemma degree_induce_eq {k : ℕ} {α : Type*} [DecidableEq α]
    (G : TauCeti.UniformHypergraph k α) (S : Finset α) (x : α) :
    (G.induce S).degree x = (G.edges.filter fun e => x ∈ e ∧ e ⊆ S).card := by
  rw [TauCeti.UniformHypergraph.degree_def, TauCeti.UniformHypergraph.incEdges_def,
    TauCeti.UniformHypergraph.edges_induce, Finset.filter_filter]
  congr 1
  ext e
  simp [and_comm]

/-- The hypergraph `burrErdosGraph n` is 8-degenerate for every `n : ℕ`. -/
theorem burrErdosGraph_isDegenerate (n : ℕ) : (burrErdosGraph n).IsDegenerate 8 := by
  rw [TauCeti.UniformHypergraph.isDegenerate_iff_isSubhypergraphDegenerate,
    TauCeti.UniformHypergraph.isSubhypergraphDegenerate_iff]
  intro U hU
  let m := n.choose 2
  let UB : Finset (Fin (m + 1)) := Finset.univ.filter fun j => Sum.inr j ∈ U
  by_cases hUB : UB.Nonempty
  · let j₀ := UB.min' hUB
    have hj₀U : Sum.inr j₀ ∈ U := by
      have hmem := Finset.min'_mem UB hUB
      simp only [UB, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hmem
    have hmin : ∀ j : Fin (m + 1), Sum.inr j ∈ U → j₀ ≤ j := by
      intro j hj
      exact Finset.min'_le UB j (by simp [UB, hj])
    refine ⟨Sum.inr j₀, hj₀U, ?_⟩
    rw [degree_induce_eq]
    have hsplit :
        ((burrErdosGraph n).edges.filter fun e => Sum.inr j₀ ∈ e ∧ e ⊆ U) =
          ((type1Edges n).filter fun e => Sum.inr j₀ ∈ e ∧ e ⊆ U) ∪
          ((type2Edges n).filter fun e => Sum.inr j₀ ∈ e ∧ e ⊆ U) := by
      change ((type1Edges n ∪ type2Edges n).filter _) = _
      exact Finset.filter_union _ _ _
    rw [hsplit]
    calc
      (((type1Edges n).filter fun e => Sum.inr j₀ ∈ e ∧ e ⊆ U) ∪
        ((type2Edges n).filter fun e => Sum.inr j₀ ∈ e ∧ e ⊆ U)).card
        ≤ ((type1Edges n).filter fun e => Sum.inr j₀ ∈ e ∧ e ⊆ U).card +
          ((type2Edges n).filter fun e => Sum.inr j₀ ∈ e ∧ e ⊆ U).card :=
            Finset.card_union_le _ _
      _ ≤ 2 + 6 := Nat.add_le_add (card_type1_incident_le n j₀ U)
            (card_type2_incident_le n U j₀ hmin)
      _ = 8 := rfl
  · obtain ⟨v, hv⟩ := hU
    refine ⟨v, hv, ?_⟩
    rw [degree_induce_eq]
    have hempty : ((burrErdosGraph n).edges.filter fun e => v ∈ e ∧ e ⊆ U) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [Finset.mem_filter] at he
      obtain ⟨j, hj⟩ := exists_inr_mem_of_mem_edges he.1
      have hjUB : j ∈ UB := by simp [UB, he.2.2 hj]
      exact hUB ⟨j, hjUB⟩
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le 8

/-! ### Ramsey Lower Bound -/

private def partOf (p w : ℕ) (x : Fin (p * w)) : Fin p :=
  ⟨x.val / w, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x.isLt (mul_comm p w))⟩

private lemma card_partOf_fiber_le {p w : ℕ} (hw : 0 < w) (i : Fin p) :
    (Finset.univ.filter fun x : Fin (p * w) => partOf p w x = i).card ≤ w := by
  let modMap : Fin (p * w) → Fin w := fun x => ⟨x.val % w, Nat.mod_lt x.val hw⟩
  have hinj : Set.InjOn modMap
      ↑(Finset.univ.filter fun x : Fin (p * w) => partOf p w x = i) := by
    intro x hx y hy hEq
    rw [Finset.mem_coe, Finset.mem_filter] at hx hy
    have hdiv : x.val / w = y.val / w :=
      (congrArg Fin.val hx.2).trans (congrArg Fin.val hy.2).symm
    have hmod : x.val % w = y.val % w := congrArg Fin.val hEq
    apply Fin.ext
    rw [← Nat.div_add_mod x.val w, ← Nat.div_add_mod y.val w, hdiv, hmod]
  calc
    (Finset.univ.filter fun x : Fin (p * w) => partOf p w x = i).card
      ≤ (Finset.univ : Finset (Fin w)).card :=
        Finset.card_le_card_of_injOn modMap (fun _ _ => Finset.mem_univ _) hinj
    _ = w := Finset.card_fin w

private lemma exists_blue_edge_of_five_window {n N p : ℕ} (hm : 4 ≤ n.choose 2)
    (part : Fin N → Fin p)
    (f : (Fin n ⊕ Fin (n.choose 2 + 1)) ↪ Fin N) :
    (1 : Fin 2) ∈ colorSet (burrErdosGraph n)
      (fun e => if (e.1.image part).card = 2 then 0 else 1) f := by
  classical
  let m := n.choose 2
  let χ : {e : Finset (Fin N) // e.card = 3} → Fin 2 :=
    fun e => if (e.1.image part).card = 2 then 0 else 1
  let g : Fin (m + 1) → Fin p := fun r => part (f (Sum.inr r))
  let T : Finset (Fin (m + 1)) :=
    {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩}
  have hTcard : T.card = 5 := by
    have hne : ∀ a b : ℕ, (ha : a < m + 1) → (hb : b < m + 1) → a ≠ b →
        (⟨a, ha⟩ : Fin (m + 1)) ≠ ⟨b, hb⟩ := fun _ _ _ _ h heq => h (congrArg Fin.val heq)
    simp [T, hne]
  have hT_win : ∀ s : Finset (Fin (m + 1)), s ⊆ T → InWindow m s := by
    intro s hs
    refine ⟨⟨0, by omega⟩, by dsimp only; omega, fun x hx => ?_⟩
    have hxT := hs hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hxT
    rcases hxT with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  have himage_eq : ∀ s : Finset (Fin (m + 1)),
      ((s.map (inrEmb n)).map f).image part = s.image g := by
    intro s
    ext c
    simp only [Finset.mem_image, Finset.mem_map, inrEmb, Function.Embedding.coeFn_mk, g]
    constructor
    · rintro ⟨y, ⟨x, ⟨r, hr, rfl⟩, rfl⟩, rfl⟩
      exact ⟨r, hr, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨f (Sum.inr r), ⟨Sum.inr r, ⟨r, hr, rfl⟩, rfl⟩, rfl⟩
  let I := T.image g
  by_cases hI : 3 ≤ I.card
  · obtain ⟨I₃, hI₃sub, hI₃card⟩ := Finset.exists_subset_card_eq hI
    have hpre : ∀ c ∈ I₃, ∃ r ∈ T, g r = c := fun c hc => Finset.mem_image.mp (hI₃sub hc)
    let pick : Fin p → Fin (m + 1) := fun c =>
      if h : c ∈ I₃ then (hpre c h).choose else ⟨0, by omega⟩
    let s := I₃.image pick
    have hsT : s ⊆ T := by
      intro r hr
      rw [Finset.mem_image] at hr
      obtain ⟨c, hc, rfl⟩ := hr
      simp only [pick, hc, ↓reduceDIte]
      exact (hpre c hc).choose_spec.1
    have hgp : ∀ c ∈ I₃, g (pick c) = c := by
      intro c hc
      simp only [pick, hc, ↓reduceDIte]
      exact (hpre c hc).choose_spec.2
    have hscard : s.card = 3 := by
      rw [Finset.card_image_of_injOn]
      · exact hI₃card
      · intro c₁ hc₁ c₂ hc₂ heq
        rw [← hgp c₁ hc₁, ← hgp c₂ hc₂, heq]
    have hsg : s.image g = I₃ := by
      ext c
      simp only [s, Finset.mem_image]
      constructor
      · rintro ⟨r, ⟨c', hc', rfl⟩, rfl⟩
        rw [hgp c' hc']
        exact hc'
      · intro hc
        exact ⟨pick c, ⟨c, hc, rfl⟩, hgp c hc⟩
    rw [mem_colorSet_iff]
    refine ⟨s.map (inrEmb n), type2Edge_mem hscard (hT_win s hsT), ?_⟩
    change χ ⟨(s.map (inrEmb n)).map f, _⟩ = 1
    simp only [χ, himage_eq s, hsg, hI₃card]
    decide
  · push Not at hI
    have hmul : I.card * 2 < T.card := by omega
    obtain ⟨c, -, hc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (fun r hr => Finset.mem_image_of_mem g hr) hmul
    obtain ⟨s, hssub, hscard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hc)
    have hsT : s ⊆ T := fun r hr => (Finset.mem_filter.mp (hssub hr)).1
    have hsg : s.image g = {c} := by
      ext c'
      simp only [Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact (Finset.mem_filter.mp (hssub hr)).2
      · rintro rfl
        have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨r, hr⟩ := hsne
        exact ⟨r, hr, (Finset.mem_filter.mp (hssub hr)).2⟩
    rw [mem_colorSet_iff]
    refine ⟨s.map (inrEmb n), type2Edge_mem hscard (hT_win s hsT), ?_⟩
    change χ ⟨(s.map (inrEmb n)).map f, _⟩ = 1
    simp only [χ, himage_eq s, hsg, Finset.card_singleton]
    decide

private lemma third_part_eq_of_no_red {n N p : ℕ}
    (part : Fin N → Fin p)
    (f : (Fin n ⊕ Fin (n.choose 2 + 1)) ↪ Fin N)
    (hno : (0 : Fin 2) ∉ colorSet (burrErdosGraph n)
      (fun e => if (e.1.image part).card = 2 then 0 else 1) f)
    {a b c : Fin n ⊕ Fin (n.choose 2 + 1)}
    (he : ({a, b, c} : Finset _) ∈ (burrErdosGraph n).edges)
    (hab : part (f a) = part (f b)) :
    part (f c) = part (f a) := by
  by_contra hne
  apply hno
  rw [mem_colorSet_iff]
  refine ⟨{a, b, c}, he, ?_⟩
  have himg : (({a, b, c} : Finset _).map f).image part = {part (f a), part (f c)} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨y, ⟨z, rfl | rfl | rfl, rfl⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inl hab.symm
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨f a, ⟨a, Or.inl rfl, rfl⟩, rfl⟩
      · exact ⟨f c, ⟨c, Or.inr (Or.inr rfl), rfl⟩, rfl⟩
  have hcard : ((({a, b, c} : Finset _).map f).image part).card = 2 := by
    rw [himg, Finset.card_pair (Ne.symm hne)]
  exact ite_eq_left_iff.mpr fun h => absurd hcard h

private lemma consecutive_triple_mem {n : ℕ} (hm : 4 ≤ n.choose 2) {r : ℕ}
    (hr : r + 2 < n.choose 2 + 1) :
    ({Sum.inr ⟨r, by omega⟩, Sum.inr ⟨r + 1, by omega⟩, Sum.inr ⟨r + 2, hr⟩} :
      Finset (Fin n ⊕ Fin (n.choose 2 + 1))) ∈ (burrErdosGraph n).edges := by
  let m := n.choose 2
  let s : Finset (Fin (m + 1)) := {⟨r, by omega⟩, ⟨r + 1, by omega⟩, ⟨r + 2, hr⟩}
  have hscard : s.card = 3 := by
    have h1 : (⟨r, by omega⟩ : Fin (m + 1)) ≠ ⟨r + 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    have h2 : (⟨r, by omega⟩ : Fin (m + 1)) ≠ ⟨r + 2, hr⟩ := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    have h3 : (⟨r + 1, by omega⟩ : Fin (m + 1)) ≠ ⟨r + 2, hr⟩ := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    simp [s, h1, h2, h3]
  have hwin : InWindow m s := by
    by_cases h : r + 4 < m + 1
    · refine ⟨⟨r, by omega⟩, h, fun x hx => ?_⟩
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> dsimp only <;> omega
    · refine ⟨⟨m - 4, by omega⟩, by dsimp only; omega, fun x hx => ?_⟩
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> dsimp only <;> omega
  have hmap : s.map (inrEmb n) =
      {Sum.inr ⟨r, by omega⟩, Sum.inr ⟨r + 1, by omega⟩, Sum.inr ⟨r + 2, hr⟩} := by
    ext x
    simp [s, inrEmb]
  rw [← hmap]
  exact type2Edge_mem hscard hwin

private lemma type1Edge_eq_triple {n : ℕ} {v w : Fin n} (hvw : v ≠ w)
    (j : Fin (n.choose 2 + 1)) :
    type1Edge n (edgeEquiv n ⟨{v, w}, Finset.card_pair hvw⟩) j =
      {Sum.inl v, Sum.inl w, Sum.inr j} := by
  unfold type1Edge
  rw [(edgeEquiv n).symm_apply_apply]
  ext x
  simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_singleton, inlEmb,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro (rfl | ⟨a, rfl | rfl, rfl⟩)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | rfl)
    · exact Or.inr ⟨v, Or.inl rfl, rfl⟩
    · exact Or.inr ⟨w, Or.inr rfl, rfl⟩
    · exact Or.inl rfl

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  have heven : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
  exact Nat.mul_div_cancel' heven

private lemma exists_red_edge {n : ℕ} (hn : 8 ≤ n)
    (f : (Fin n ⊕ Fin (n.choose 2 + 1)) ↪ Fin ((n / 4) * (n ^ 2 / 2))) :
    (0 : Fin 2) ∈ colorSet (burrErdosGraph n)
      (fun e => if (e.1.image (partOf (n / 4) (n ^ 2 / 2))).card = 2 then 0 else 1) f := by
  let p := n / 4
  let w := n ^ 2 / 2
  let m := n.choose 2
  have hw_pos : 0 < w := by
    have : 64 ≤ n ^ 2 := by nlinarith
    omega
  have hm4 : 4 ≤ m := by
    have h2m := two_mul_choose_two n
    have : 56 ≤ n * (n - 1) := by
      have : 7 ≤ n - 1 := by omega
      nlinarith
    omega
  let part : Fin (p * w) → Fin p := partOf p w
  by_contra hno
  -- Step 1: By pigeonhole on `V = Fin n`, two distinct vertices map to the same part `i₀`.
  have hlt_card : Fintype.card (Fin p) < Fintype.card (Fin n) := by
    simp only [Fintype.card_fin, p]
    omega
  obtain ⟨v, w', hvw, hpart_vw⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun x : Fin n => part (f (Sum.inl x))) hlt_card
  let i₀ := part (f (Sum.inl v))
  let j := edgeEquiv n ⟨{v, w'}, Finset.card_pair hvw⟩
  -- Step 2: `j.castSucc` and `j.succ` lie in part `i₀`.
  have hj0 : part (f (Sum.inr j.castSucc)) = i₀ := by
    have he := type1Edge_castSucc_mem n j
    rw [type1Edge_eq_triple hvw j.castSucc] at he
    exact third_part_eq_of_no_red part f hno he hpart_vw
  have hj1 : part (f (Sum.inr j.succ)) = i₀ := by
    have he := type1Edge_succ_mem n j
    rw [type1Edge_eq_triple hvw j.succ] at he
    exact third_part_eq_of_no_red part f hno he hpart_vw
  -- Step 3: Propagate along the backbone `Fin (m + 1)` both upward and downward.
  have hup : ∀ d : ℕ, (hd : j.val + d < m + 1) →
      part (f (Sum.inr ⟨j.val + d, hd⟩)) = i₀ := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro hd
      match d with
      | 0 => exact hj0
      | 1 => exact hj1
      | d' + 2 =>
        have h1 : part (f (Sum.inr ⟨j.val + d', by omega⟩)) = i₀ :=
          ih d' (by omega) (by omega)
        have h2 : part (f (Sum.inr ⟨j.val + d' + 1, by omega⟩)) = i₀ :=
          ih (d' + 1) (by omega) (by omega)
        have he := consecutive_triple_mem hm4 (r := j.val + d') (by omega)
        have h3 := third_part_eq_of_no_red part f hno he (h1.trans h2.symm)
        simpa [Nat.add_assoc] using h3.trans h1
  have hdown : ∀ d : ℕ, d ≤ j.val + 1 →
      part (f (Sum.inr ⟨j.val + 1 - d, by omega⟩)) = i₀ := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro hd
      match d with
      | 0 => exact hj1
      | 1 =>
        have heq : (⟨j.val + 1 - 1, by omega⟩ : Fin (m + 1)) = j.castSucc := by
          apply Fin.ext; simp
        rw [heq]; exact hj0
      | d' + 2 =>
        let r := j.val + 1 - (d' + 2)
        have hr2 : r + 2 < m + 1 := by omega
        have h1 : part (f (Sum.inr ⟨r + 1, by omega⟩)) = i₀ := by
          have hfin : (⟨r + 1, by omega⟩ : Fin (m + 1)) =
              ⟨j.val + 1 - (d' + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hfin]
          exact ih (d' + 1) (by omega) (by omega)
        have h2 : part (f (Sum.inr ⟨r + 2, hr2⟩)) = i₀ := by
          have hfin : (⟨r + 2, hr2⟩ : Fin (m + 1)) =
              ⟨j.val + 1 - d', by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hfin]
          exact ih d' (by omega) (by omega)
        have he : ({Sum.inr ⟨r + 1, by omega⟩, Sum.inr ⟨r + 2, hr2⟩,
            Sum.inr ⟨r, by omega⟩} : Finset _) ∈ (burrErdosGraph n).edges := by
          have hset :
              ({Sum.inr ⟨r + 1, by omega⟩, Sum.inr ⟨r + 2, hr2⟩, Sum.inr ⟨r, by omega⟩} :
                Finset (Fin n ⊕ Fin (m + 1))) =
              {Sum.inr ⟨r, by omega⟩, Sum.inr ⟨r + 1, by omega⟩, Sum.inr ⟨r + 2, hr2⟩} := by
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          rw [hset]
          exact consecutive_triple_mem hm4 hr2
        have h3 := third_part_eq_of_no_red part f hno he (h1.trans h2.symm)
        exact h3.trans h1
  have hallB : ∀ r : Fin (m + 1), part (f (Sum.inr r)) = i₀ := by
    intro r
    by_cases hr : j.val ≤ r.val
    · have hfin : r = ⟨j.val + (r.val - j.val), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin]
      exact hup (r.val - j.val) (by omega)
    · have hfin : r = ⟨j.val + 1 - (j.val + 1 - r.val), by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hfin]
      exact hdown (j.val + 1 - r.val) (by omega)
  -- Step 4: Count vertices of `V` outside part `i₀`.
  let Vin : Finset (Fin n) := Finset.univ.filter fun x => part (f (Sum.inl x)) = i₀
  let Vout : Finset (Fin n) := Finset.univ.filter fun x => part (f (Sum.inl x)) ≠ i₀
  have hVsum : Vin.card + Vout.card = n := by
    have hdisj : Disjoint Vin Vout := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
    have hunion : Vin ∪ Vout = Finset.univ := by
      ext x
      simp only [Vin, Vout, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact em _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  let Sin : Finset (Fin (p * w)) :=
    (Vin.map (inlEmb n) ∪ (Finset.univ : Finset (Fin (m + 1))).map (inrEmb n)).map f
  have hSin_card : Sin.card = Vin.card + (m + 1) := by
    rw [Finset.card_map, Finset.card_union_of_disjoint]
    · rw [Finset.card_map, Finset.card_map, Finset.card_fin]
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_map] at hx1 hx2
      obtain ⟨_, _, rfl⟩ := hx1
      obtain ⟨_, _, h⟩ := hx2
      exact Sum.inl_ne_inr h.symm
  have hSin_sub : Sin ⊆ Finset.univ.filter (fun x : Fin (p * w) => part x = i₀) := by
    intro y hy
    simp only [Sin, Finset.mem_map, Finset.mem_union, Finset.mem_univ, true_and,
      Finset.mem_filter] at hy ⊢
    obtain ⟨x, hx1 | hx2, rfl⟩ := hy
    · obtain ⟨v', hv', rfl⟩ := hx1
      exact (Finset.mem_filter.mp hv').2
    · obtain ⟨r, -, rfl⟩ := hx2
      exact hallB r
  have hVin_le : Vin.card + (m + 1) ≤ w := by
    calc Vin.card + (m + 1) = Sin.card := hSin_card.symm
      _ ≤ (Finset.univ.filter fun x : Fin (p * w) => part x = i₀).card :=
          Finset.card_le_card hSin_sub
      _ ≤ w := card_partOf_fiber_le hw_pos i₀
  -- Arithmetic: `p - 1 < Vout.card`.
  have h2m : 2 * m = n * (n - 1) := two_mul_choose_two n
  have hn_sq : n ^ 2 = n * (n - 1) + n := by
    have h1 : n = (n - 1) + 1 := by omega
    calc n ^ 2 = n * n := sq n
      _ = n * ((n - 1) + 1) := by nth_rw 2 [h1]
      _ = n * (n - 1) + n := by ring
  have h2w : 2 * w ≤ 2 * m + n := by
    have : 2 * w ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) 2
    omega
  have hp_lt_Vout : (Finset.univ.erase i₀ : Finset (Fin p)).card < Vout.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
    omega
  -- Step 5: Two distinct vertices `z, u ∈ Vout` lie in the same part `i₁ ≠ i₀`,
  -- giving a red edge.
  obtain ⟨z, hz, u, hu, hzu, hpart_zu⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hp_lt_Vout
      (fun x hx => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hx).2, Finset.mem_univ _⟩)
  let k := edgeEquiv n ⟨{z, u}, Finset.card_pair hzu⟩
  have he := type1Edge_castSucc_mem n k
  rw [type1Edge_eq_triple hzu k.castSucc] at he
  have hcol := third_part_eq_of_no_red part f hno he hpart_zu
  have hi0 : part (f (Sum.inr k.castSucc)) = i₀ := hallB k.castSucc
  have hne : part (f (Sum.inl z)) ≠ i₀ := (Finset.mem_filter.mp hz).2
  exact hne (hcol.symm.trans hi0)

/-- The 2-colour Ramsey number of `burrErdosGraph n` strictly exceeds `(n / 4) * (n ^ 2 / 2)`
whenever `8 ≤ n`. -/
theorem burrErdosGraph_ramsey_lower {n : ℕ} (hn : 8 ≤ n) :
    (n / 4) * (n ^ 2 / 2) < rainbowRamsey 3 (burrErdosGraph n) 2 2 := by
  rw [lt_rainbowRamsey_iff (by norm_num : 2 ≤ 2)]
  let p := n / 4
  let w := n ^ 2 / 2
  let χ : {e : Finset (Fin (p * w)) // e.card = 3} → Fin 2 :=
    fun e => if (e.1.image (partOf p w)).card = 2 then 0 else 1
  refine ⟨χ, fun f => ?_⟩
  have hm4 : 4 ≤ n.choose 2 := by
    have h2m := two_mul_choose_two n
    have : 56 ≤ n * (n - 1) := by
      have : 7 ≤ n - 1 := by omega
      nlinarith
    omega
  have h0 : (0 : Fin 2) ∈ colorSet (burrErdosGraph n) χ f := exists_red_edge hn f
  have h1 : (1 : Fin 2) ∈ colorSet (burrErdosGraph n) χ f :=
    exists_blue_edge_of_five_window hm4 (partOf p w) f
  have hsub : ({0, 1} : Finset (Fin 2)) ⊆ colorSet (burrErdosGraph n) χ f := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact h0
    · exact h1
  calc 2 = ({0, 1} : Finset (Fin 2)).card := by decide
    _ ≤ (colorSet (burrErdosGraph n) χ f).card := Finset.card_le_card hsub

/-! ### Single-Constant Rescaled Form (Proposition `nbe`) -/

private lemma mapEmb_isDegenerate {k d : ℕ} {V W : Type*}
    [Finite V] [Finite W] [DecidableEq V] [DecidableEq W]
    (H : TauCeti.UniformHypergraph k V) (emb : V ↪ W)
    (hdeg : H.IsDegenerate d) :
    (H.mapEmb emb).IsDegenerate d := by
  have := Fintype.ofFinite V
  rw [TauCeti.UniformHypergraph.isDegenerate_iff_isSubhypergraphDegenerate,
    TauCeti.UniformHypergraph.isSubhypergraphDegenerate_iff] at hdeg ⊢
  intro U hU
  by_cases hiso : ∃ w ∈ U, ∀ v : V, emb v ≠ w
  · obtain ⟨w, hwU, hw⟩ := hiso
    refine ⟨w, hwU, ?_⟩
    rw [degree_induce_eq]
    have hempty : ((H.mapEmb emb).edges.filter fun e => w ∈ e ∧ e ⊆ U) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [Finset.mem_filter, TauCeti.UniformHypergraph.mem_mapEmb_edges_iff] at he
      obtain ⟨⟨e₀, -, rfl⟩, hwe, -⟩ := he
      rw [Finset.mem_map] at hwe
      obtain ⟨v, -, hv⟩ := hwe
      exact hw v hv
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le d
  · push Not at hiso
    let U₀ : Finset V := Finset.univ.filter fun v => emb v ∈ U
    have hU₀ : U₀.Nonempty := by
      obtain ⟨w, hwU⟩ := hU
      obtain ⟨v, hv⟩ := hiso w hwU
      exact ⟨v, by simp [U₀, hv, hwU]⟩
    obtain ⟨v₀, hv₀, hv₀deg⟩ := hdeg U₀ hU₀
    rw [degree_induce_eq] at hv₀deg
    have hv₀U : emb v₀ ∈ U := (Finset.mem_filter.mp hv₀).2
    refine ⟨emb v₀, hv₀U, ?_⟩
    rw [degree_induce_eq]
    have hsub :
        ((H.mapEmb emb).edges.filter fun e => emb v₀ ∈ e ∧ e ⊆ U) ⊆
          (H.edges.filter fun e₀ => v₀ ∈ e₀ ∧ e₀ ⊆ U₀).image (Finset.map emb) := by
      intro e he
      rw [Finset.mem_filter, TauCeti.UniformHypergraph.mem_mapEmb_edges_iff] at he
      obtain ⟨⟨e₀, he₀, rfl⟩, hv₀e, heU⟩ := he
      refine Finset.mem_image.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀, ?_, ?_⟩, rfl⟩
      · rw [Finset.mem_map] at hv₀e
        obtain ⟨x, hx, hxEq⟩ := hv₀e
        exact (emb.injective hxEq) ▸ hx
      · intro x hx
        simp only [U₀, Finset.mem_filter, Finset.mem_univ, true_and]
        exact heU (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
    calc
      ((H.mapEmb emb).edges.filter fun e => emb v₀ ∈ e ∧ e ⊆ U).card
        ≤ ((H.edges.filter fun e₀ => v₀ ∈ e₀ ∧ e₀ ⊆ U₀).image (Finset.map emb)).card :=
            Finset.card_le_card hsub
      _ ≤ (H.edges.filter fun e₀ => v₀ ∈ e₀ ∧ e₀ ⊆ U₀).card := Finset.card_image_le
      _ ≤ d := hv₀deg

private lemma rainbowRamsey_le_mapEmb {k q p : ℕ} {V W : Type*}
    [Finite V] [Finite W]
    (H : TauCeti.UniformHypergraph k V) (emb : V ↪ W) (hp : 2 ≤ p) :
    rainbowRamsey k H q p ≤ rainbowRamsey k (H.mapEmb emb) q p := by
  let N := rainbowRamsey k (H.mapEmb emb) q p
  have hN : IsRainbowRamsey k (H.mapEmb emb) q p N :=
    (rainbowRamsey_le_iff hp).mp le_rfl
  rw [rainbowRamsey_le_iff hp, isRainbowRamsey_iff]
  intro c
  obtain ⟨f, hf⟩ := (isRainbowRamsey_iff.mp hN) c
  refine ⟨emb.trans f, ?_⟩
  rw [spansFewColors_iff] at hf ⊢
  have hEq : colorSet H c (emb.trans f) = colorSet (H.mapEmb emb) c f := by
    ext col
    simp only [mem_colorSet_iff]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      refine ⟨e₀.map emb, TauCeti.UniformHypergraph.map_mem_mapEmb_edges_iff.mpr he₀, ?_⟩
      congr 1
      exact Subtype.ext (by ext x; simp [Finset.mem_map, Function.Embedding.trans_apply])
    · rintro ⟨e, he, rfl⟩
      rw [TauCeti.UniformHypergraph.mem_mapEmb_edges_iff] at he
      obtain ⟨e₀, he₀, rfl⟩ := he
      refine ⟨e₀, he₀, ?_⟩
      congr 1
      exact Subtype.ext (by ext x; simp [Finset.mem_map, Function.Embedding.trans_apply])
  rwa [hEq]

/-- There exists a positive constant `C` such that for every `n ≥ 1`, there is an 8-degenerate
3-uniform hypergraph on `C * n ^ 2` vertices whose 2-colour Ramsey number is at least
`C * n ^ 3`. -/
theorem proposition_burr_erdos_counterexample :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ H : TauCeti.UniformHypergraph 3 (Fin (C * n ^ 2)),
        H.IsDegenerate 8 ∧ C * n ^ 3 ≤ rainbowRamsey 3 H 2 2 := by
  refine ⟨137, by norm_num, fun n hn => ?_⟩
  let N₀ := 16 * n
  have hN₀ : 8 ≤ N₀ := by omega
  have h2c : 2 * N₀.choose 2 = N₀ * (N₀ - 1) := two_mul_choose_two N₀
  have hchoose_le : N₀.choose 2 ≤ 128 * n ^ 2 - 8 * n := by
    have : N₀ * (N₀ - 1) = 2 * (128 * n ^ 2 - 8 * n) := by
      have h1 : 1 ≤ N₀ := by omega
      have h2 : 8 * n ≤ 128 * n ^ 2 := by nlinarith
      zify [h1, h2]
      dsimp [N₀]
      ring
    omega
  have hcard_le :
      Fintype.card (Fin N₀ ⊕ Fin (N₀.choose 2 + 1)) ≤ 137 * n ^ 2 := by
    rw [card_burrErdosGraph_verts]
    have hn_le : n ≤ n ^ 2 := by nlinarith
    have h1_le : 1 ≤ n ^ 2 := by nlinarith
    have h8_le : 8 * n ≤ 128 * n ^ 2 := by nlinarith
    omega
  let emb : (Fin N₀ ⊕ Fin (N₀.choose 2 + 1)) ↪ Fin (137 * n ^ 2) :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hcard_le)
  refine ⟨(burrErdosGraph N₀).mapEmb emb,
    mapEmb_isDegenerate (burrErdosGraph N₀) emb (burrErdosGraph_isDegenerate N₀),
    ?_⟩
  have hlow := burrErdosGraph_ramsey_lower hN₀
  have hmono :=
    rainbowRamsey_le_mapEmb (burrErdosGraph N₀) emb (q := 2) (p := 2) (by norm_num)
  have hbound : 137 * n ^ 3 ≤ (N₀ / 4) * (N₀ ^ 2 / 2) := by
    have hdiv1 : N₀ / 4 = 4 * n := by omega
    have hdiv2 : N₀ ^ 2 / 2 = 128 * n ^ 2 := by
      have : N₀ ^ 2 = 2 * (128 * n ^ 2) := by dsimp [N₀]; ring
      omega
    rw [hdiv1, hdiv2]
    nlinarith
  omega

end Papers.arxiv_2202_14032

end
