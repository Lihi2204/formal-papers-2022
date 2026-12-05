module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fran Herr, Legrand Jones, "Iterated Jump
   Graphs", arXiv:2205.01796, https://arxiv.org/abs/2205.01796. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01796.UsefulGraphs
public import Papers.arxiv_2205_01796.DissipatingGraphs

import Mathlib.Tactic.FinCases

/-!
# Edge-Count Explosion and Support Propagation Lemmas

Section 5 edge-count explosion and support propagation lemmas (`arXiv:2205.01796`, `Paper.tex`
lines 1968–2092) under standard Lean axioms, using `cycleFive_exists_edge_avoiding` and
`cycleFive_exists_edge_avoiding_option`. Source discrepancies: None.
-/

namespace Papers.arxiv_2205_01796

open SimpleGraph Finset
open PaperLib.Combinatorics.IntervalGraph (netGraph)

public section

/-! ### 1. Edge-Count Containment and Support Isomorphism Criterion -/

/-- If `H ⊑ G` and `G` is finite, then `|E(H)| ≤ |E(G)|`. -/
theorem isContained_card_edgeSet_le {V W : Type*} [Finite V] {G : SimpleGraph V}
    {H : SimpleGraph W} (h : H ⊑ G) : Nat.card H.edgeSet ≤ Nat.card G.edgeSet :=
  Nat.card_le_card_of_injective h.some.toJumpGraphEmbedding h.some.toJumpGraphEmbedding.injective

/-- If `H` has no isolated vertices, `H ⊑ G`, and `|E(G)| = |E(H)|` on finite vertex types, then
`G[supp(G)] ≃g H`. -/
theorem nonempty_induce_support_iso_of_isContained_of_card_edgeSet_eq
    {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hsupp : ∀ w : W, w ∈ H.support) (hHG : H ⊑ G)
    (hcard : Nat.card G.edgeSet = Nat.card H.edgeSet) : Nonempty (G.induce G.support ≃g H) := by
  classical
  let _ := Fintype.ofFinite H.edgeSet; let _ := Fintype.ofFinite G.edgeSet; obtain ⟨f⟩ := hHG
  have hbij : Function.Bijective f.toJumpGraphEmbedding :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨f.toJumpGraphEmbedding.injective, by simp only [← Nat.card_eq_fintype_card, hcard]⟩
  have hadj {x y : V} : G.Adj x y ↔ ∃ u v : W, H.Adj u v ∧ f u = x ∧ f v = y := by
    refine ⟨fun hxy ↦ ?_, fun ⟨u, v, huv, hu, hv⟩ ↦ hu ▸ hv ▸ f.toHom.map_rel huv⟩
    obtain ⟨⟨z, hz⟩, hze⟩ := hbij.2 ⟨s(x, y), hxy⟩
    induction z using Sym2.ind with | _ a b =>
    rcases Sym2.eq_iff.mp (show s(f a, f b) = s(x, y) from by
      simpa [Copy.toJumpGraphEmbedding_apply, Sym2.map_mk] using congrArg Subtype.val hze) with
      ⟨ha, hb⟩ | ⟨ha, hb⟩
    exacts [⟨a, b, hz, ha, hb⟩, ⟨b, a, hz.symm, hb, ha⟩]
  let toSupp : W → G.support := fun w ↦
    ⟨f w, G.mem_support.mpr ⟨_, f.toHom.map_rel (H.mem_support.mp (hsupp w)).choose_spec⟩⟩
  refine ⟨SimpleGraph.Iso.symm {
    toEquiv := Equiv.ofBijective toSupp ⟨fun _ _ h ↦ f.injective (congrArg Subtype.val h),
      fun ⟨x, hx⟩ ↦ let ⟨u, _, _, hu, _⟩ := hadj.mp (G.mem_support.mp hx).choose_spec
        ⟨u, Subtype.ext hu⟩⟩
    map_rel_iff' := fun {u v} ↦ by
      simp only [induce_adj, toSupp]
      refine ⟨fun huv ↦ ?_, fun huv ↦ f.toHom.map_rel huv⟩
      obtain ⟨a, b, _, ha, hb⟩ := hadj.mp huv; rwa [← f.injective ha, ← f.injective hb] }⟩

private lemma card_edgeSet_lt_of_strict {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hsupp : ∀ w : W, w ∈ H.support)
    (hHG : H ⊑ G) (hne : ¬ Nonempty (G.induce G.support ≃g H)) :
    Nat.card H.edgeSet < Nat.card G.edgeSet := by
  have := isContained_card_edgeSet_le hHG; by_contra
  exact hne (nonempty_induce_support_iso_of_isContained_of_card_edgeSet_eq hsupp hHG (by omega))

/-- If `C_5 ⊑ G` and `G[supp(G)] ≄ C_5`, then `5 < |E(G)|`. -/
theorem five_lt_card_edgeSet_of_strict_cycleFive {V : Type*} [Finite V] {G : SimpleGraph V}
    (hc5 : cycleGraph 5 ⊑ G) (hne : ¬ Nonempty (G.induce G.support ≃g cycleGraph 5)) :
    5 < Nat.card G.edgeSet :=
  (by rw [Nat.card_eq_fintype_card]; decide : Nat.card (cycleGraph 5).edgeSet = 5) ▸
    card_edgeSet_lt_of_strict (by decide) hc5 hne

/-- If `N ⊑ G` and `G[supp(G)] ≄ N`, then `6 < |E(G)|`. -/
theorem six_lt_card_edgeSet_of_strict_netGraph {V : Type*} [Finite V] {G : SimpleGraph V}
    (hN : netGraph ⊑ G) (hne : ¬ Nonempty (G.induce G.support ≃g netGraph)) :
    6 < Nat.card G.edgeSet :=
  (by rw [Nat.card_eq_fintype_card]; decide : Nat.card netGraph.edgeSet = 6) ▸
    card_edgeSet_lt_of_strict (by decide) hN hne

/-! ### 2. `C_5` Vertex-Cover Avoidance and Edge-Growth Lemma -/

/-- `cycleGraph 5` has no vertex cover of size `≤ 2`. -/
theorem cycleFive_exists_edge_avoiding :
    ∀ a b : Fin 5, ∃ i j : Fin 5,
      (cycleGraph 5).Adj i j ∧ i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b := by decide

/-- Option-valued form of `cycleFive_exists_edge_avoiding`. -/
theorem cycleFive_exists_edge_avoiding_option :
    ∀ a b : Option (Fin 5), ∃ i j : Fin 5,
      (cycleGraph 5).Adj i j ∧ some i ≠ a ∧ some i ≠ b ∧ some j ≠ a ∧ some j ≠ b := by decide

private noncomputable def pullOpt {U V : Type*} (h : U → V) (x : V) : Option U :=
  let _ := Classical.propDecidable; if hx : ∃ i : U, h i = x then some hx.choose else none

private lemma pullOpt_apply {U V : Type*} {h : U → V} (hi : Function.Injective h) (i : U) :
    pullOpt h (h i) = some i := by
  dsimp only [pullOpt]; split_ifs with hx
  exacts [congrArg some (hi hx.choose_spec), (hx ⟨i, rfl⟩).elim]

private lemma pullOpt_eq_some {U V : Type*} {h : U → V} {x : V} {i : U}
    (h0 : pullOpt h x = some i) : h i = x := by
  dsimp only [pullOpt] at h0; split_ifs at h0 with hx; cases h0; exact hx.choose_spec

private lemma pullOpt_none {U V : Type*} {h : U → V} {x : V} (hx : x ∉ Set.range h) :
    pullOpt h x = none := by
  dsimp only [pullOpt]; split_ifs with h'; exacts [(hx h').elim, rfl]

private lemma card_edgeSet_jumpGraph_ge_of_witnesses
    {W V ι : Type*} [Finite W] [Finite V] [Fintype ι] {H : SimpleGraph W} {K : SimpleGraph V}
    (f : Copy H K)
    (hw : ∀ e : K.edgeSet, e ∉ Set.range f.toJumpGraphEmbedding →
      ∃ w : ι → K.edgeSet, Function.Injective w ∧
        (∀ i, w i ∈ Set.range f.toJumpGraphEmbedding) ∧ (∀ i, K.jumpGraph.Adj e (w i))) :
    Nat.card H.jumpGraph.edgeSet + Fintype.card ι * (Nat.card K.edgeSet - Nat.card H.edgeSet) ≤
      Nat.card K.jumpGraph.edgeSet := by
  classical
  let _ := Fintype.ofFinite W; let _ := Fintype.ofFinite V; let φ := f.toJumpGraphEmbedding
  let E_H : Finset K.edgeSet := univ.image φ
  let E_JH : Finset K.jumpGraph.edgeSet := univ.image f.jumpGraph.toJumpGraphEmbedding
  have he_not : ∀ e : {e : K.edgeSet // e ∈ univ \ E_H}, e.1 ∉ Set.range φ := fun e hm ↦
    (mem_sdiff.mp e.2).2 (mem_image.mpr (let ⟨a, ha⟩ := hm; ⟨a, mem_univ _, ha⟩))
  let w : {e : K.edgeSet // e ∈ univ \ E_H} → ι → K.edgeSet := fun e ↦ (hw e.1 (he_not e)).choose
  have hw_s : ∀ e, Function.Injective (w e) ∧ (∀ i, w e i ∈ Set.range φ) ∧
      (∀ i, K.jumpGraph.Adj e.1 (w e i)) := fun e ↦ (hw e.1 (he_not e)).choose_spec
  let θ : {e : K.edgeSet // e ∈ univ \ E_H} × ι →
      {p : K.jumpGraph.edgeSet // p ∈ univ \ E_JH} := fun ei ↦
    ⟨⟨s(ei.1.1, w ei.1 ei.2), (hw_s ei.1).2.2 ei.2⟩, mem_sdiff.mpr ⟨mem_univ _, fun hm ↦ by
      obtain ⟨⟨zJ, hzJ⟩, _, heJ⟩ := mem_image.mp hm
      induction zJ using Sym2.ind with | _ h₁ h₂ =>
      have hval : (f.jumpGraph.toJumpGraphEmbedding ⟨s(h₁, h₂), hzJ⟩ : Sym2 K.edgeSet) =
          s(ei.1.1, w ei.1 ei.2) := congrArg Subtype.val heJ
      have hfg (h : H.edgeSet) : f.jumpGraph h = φ h :=
        Subtype.ext (by rw [Copy.jumpGraph_apply, Copy.toJumpGraphEmbedding_apply])
      rw [Copy.toJumpGraphEmbedding_apply, Sym2.map_mk, hfg h₁, hfg h₂] at hval
      rcases Sym2.eq_iff.mp hval with ⟨heq, _⟩ | ⟨_, heq⟩
      exacts [he_not ei.1 ⟨h₁, heq⟩, he_not ei.1 ⟨h₂, heq⟩]⟩⟩
  have hθ_inj : Function.Injective θ := fun ⟨e₁, i₁⟩ ⟨e₂, i₂⟩ h ↦ by
    rcases Sym2.eq_iff.mp (congrArg (fun x ↦ x.1.1) h) with ⟨heq, hweq⟩ | ⟨heq, _⟩
    · have : e₁ = e₂ := Subtype.ext heq; subst this; exact congrArg (e₁, ·) ((hw_s e₁).1 hweq)
    · exact (he_not e₁ (heq ▸ (hw_s e₂).2.1 i₂)).elim
  have hcard_le : #(univ \ E_H) * Fintype.card ι ≤ #(univ \ E_JH) := by
    simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective θ hθ_inj
  dsimp only [E_H, E_JH] at hcard_le
  rw [card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _), card_univ,
    card_univ, card_image_of_injective univ φ.injective,
    card_image_of_injective univ f.jumpGraph.toJumpGraphEmbedding.injective, card_univ,
    card_univ] at hcard_le
  have hJle := isContained_card_edgeSet_le (IsContained.jumpGraph ⟨f⟩)
  simp only [Nat.card_eq_fintype_card] at hJle ⊢; rw [mul_comm] at hcard_le; omega

/-- If `f : Copy H K` on finite graphs and `C_5 ⊑ H`, then
`|E(J(H))| + (|E(K)| - |E(H)|) ≤ |E(J(K))|`. -/
theorem card_edgeSet_jumpGraph_ge_of_copy_of_cycleFive
    {W V : Type*} [Finite W] [Finite V] {H : SimpleGraph W} {K : SimpleGraph V}
    (f : Copy H K) (hc5 : cycleGraph 5 ⊑ H) :
    Nat.card H.jumpGraph.edgeSet + (Nat.card K.edgeSet - Nat.card H.edgeSet) ≤
      Nat.card K.jumpGraph.edgeSet := by
  obtain ⟨g⟩ := hc5; let comp : Fin 5 → V := fun i ↦ f (g i)
  have hcomp_inj : Function.Injective comp := f.injective.comp g.injective
  simpa using card_edgeSet_jumpGraph_ge_of_witnesses (ι := Unit) f fun ⟨z, _⟩ _ ↦ by
    induction z using Sym2.ind with | _ u v =>
    obtain ⟨i, j, hij, hia, hib, hja, hjb⟩ :=
      cycleFive_exists_edge_avoiding_option (pullOpt comp u) (pullOpt comp v)
    let eH : H.edgeSet := ⟨s(g i, g j), g.toHom.map_rel hij⟩
    refine ⟨fun _ ↦ f.toJumpGraphEmbedding eH, fun _ _ _ ↦ rfl, fun _ ↦ ⟨eH, rfl⟩, fun _ ↦ ?_⟩
    rw [jumpGraph_adj, Set.disjoint_left]; intro x hx1 hx2
    have hx2' : x = comp i ∨ x = comp j := by
      simpa [eH, comp, Copy.toJumpGraphEmbedding_apply, Sym2.map_mk, Sym2.mem_iff] using hx2
    rcases Sym2.mem_iff.mp hx1 with rfl | rfl <;> rcases hx2' with rfl | rfl
    exacts [hia (pullOpt_apply hcomp_inj i).symm, hja (pullOpt_apply hcomp_inj j).symm,
      hib (pullOpt_apply hcomp_inj i).symm, hjb (pullOpt_apply hcomp_inj j).symm]

/-- Subgraph-containment version of `card_edgeSet_jumpGraph_ge_of_copy_of_cycleFive`. -/
theorem card_edgeSet_jumpGraph_ge_of_isContained_of_cycleFive
    {W V : Type*} [Finite W] [Finite V] {H : SimpleGraph W} {K : SimpleGraph V}
    (hHK : H ⊑ K) (hc5 : cycleGraph 5 ⊑ H) :
    Nat.card H.jumpGraph.edgeSet + (Nat.card K.edgeSet - Nat.card H.edgeSet) ≤
      Nat.card K.jumpGraph.edgeSet :=
  card_edgeSet_jumpGraph_ge_of_copy_of_cycleFive hHK.some hc5

/-! ### 3. Edge-Count Explosion of `gammaGraph` -/

private def gammaJump1 : SimpleGraph (Fin 6) where
  Adj u v := s(u, v) ∈
    ({s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0), s(4, 5)} : Finset (Sym2 (Fin 6)))
  symm := ⟨fun u v h ↦ by have := Sym2.eq_swap (a := v) (b := u); rwa [this]⟩
  loopless := ⟨by decide⟩
private instance instDecidableRelGammaJump1 : DecidableRel gammaJump1.Adj :=
  fun _ _ ↦ Finset.decidableMem _ _

private def gammaJump1Iso : gammaJump1 ≃g gammaGraph.jumpGraph where
  toEquiv :=
    { toFun := ![⟨s(0, 1), by decide⟩, ⟨s(2, 3), by decide⟩, ⟨s(4, 0), by decide⟩,
        ⟨s(1, 2), by decide⟩, ⟨s(3, 4), by decide⟩, ⟨s(0, 2), by decide⟩]
      invFun := fun e ↦ if e.1 = s(0, 1) then 0 else if e.1 = s(2, 3) then 1 else
        if e.1 = s(4, 0) then 2 else if e.1 = s(1, 2) then 3 else if e.1 = s(3, 4) then 4 else 5
      left_inv := fun i ↦ by fin_cases i <;> decide
      right_inv := by rintro ⟨z, hz⟩; induction z using Sym2.ind with | _ u v =>
        fin_cases u <;> fin_cases v <;> revert hz <;> decide }
  map_rel_iff' := by intro i j; fin_cases i <;> fin_cases j <;> decide

private lemma gammaGraph_base_one_two :
    (iteratedJumpGraph gammaGraph 1 ⊑ iteratedJumpGraph gammaGraph 2) ∧
      Nat.card (iteratedJumpGraph gammaGraph 1).edgeSet = 6 ∧
      Nat.card (iteratedJumpGraph gammaGraph 1).edgeSet + 2 ≤
        Nat.card (iteratedJumpGraph gammaGraph 2).edgeSet := by
  let iso1 : gammaJump1 ≃g iteratedJumpGraph gammaGraph 1 := gammaJump1Iso
  let iso2 : gammaJump1.jumpGraph ≃g iteratedJumpGraph gammaGraph 2 := gammaJump1Iso.jumpGraph
  let emb : Fin 6 → gammaJump1.edgeSet := ![⟨s(2, 3), by decide⟩, ⟨s(4, 0), by decide⟩,
    ⟨s(1, 2), by decide⟩, ⟨s(3, 4), by decide⟩, ⟨s(0, 1), by decide⟩, ⟨s(4, 5), by decide⟩]
  have h12 : gammaJump1 ⊑ gammaJump1.jumpGraph := ⟨⟨⟨emb, @fun a b ↦ (by decide : ∀ x y : Fin 6,
    gammaJump1.Adj x y → gammaJump1.jumpGraph.Adj (emb x) (emb y)) a b⟩,
    (by decide : ∀ x y : Fin 6, emb x = emb y → x = y)⟩⟩
  have hc1 : Nat.card (iteratedJumpGraph gammaGraph 1).edgeSet = 6 := by
    rw [← Nat.card_congr iso1.mapEdgeSet, Nat.card_eq_fintype_card]; decide
  let e8 : Fin 8 → gammaJump1.jumpGraph.edgeSet :=
    ![⟨s(emb 4, emb 0), by decide⟩, ⟨s(emb 4, emb 3), by decide⟩, ⟨s(emb 4, emb 5), by decide⟩,
      ⟨s(emb 2, emb 3), by decide⟩, ⟨s(emb 2, emb 1), by decide⟩, ⟨s(emb 2, emb 5), by decide⟩,
      ⟨s(emb 0, emb 1), by decide⟩, ⟨s(emb 0, emb 5), by decide⟩]
  have hc2 : 8 ≤ Nat.card (iteratedJumpGraph gammaGraph 2).edgeSet := by
    rw [← Nat.card_congr iso2.mapEdgeSet, ← Nat.card_fin 8]
    exact Nat.card_le_card_of_injective e8 (by decide : Function.Injective e8)
  exact ⟨IsContained.trans (SimpleGraph.Iso.isContained iso1.symm)
    (IsContained.trans h12 (SimpleGraph.Iso.isContained iso2)), hc1, by omega⟩

/-- For all `k ≥ 1`, `J^k(Γ) ⊑ J^{k+1}(Γ)` and `|E(J^k(Γ))| + 2 ≤ |E(J^{k+1}(Γ))|`. -/
theorem gammaGraph_iteratedJump_mono_and_card (k : ℕ) (hk : 1 ≤ k) :
    (iteratedJumpGraph gammaGraph k ⊑ iteratedJumpGraph gammaGraph (k + 1)) ∧
      Nat.card (iteratedJumpGraph gammaGraph k).edgeSet + 2 ≤
        Nat.card (iteratedJumpGraph gammaGraph (k + 1)).edgeSet := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · exact ⟨gammaGraph_base_one_two.1, gammaGraph_base_one_two.2.2⟩
    · obtain ⟨hsub, hcard⟩ := ih (by omega); refine ⟨IsContained.jumpGraph hsub, ?_⟩
      have hc5 : cycleGraph 5 ⊑ iteratedJumpGraph gammaGraph (m + 1) :=
        IsContained.trans (SimpleGraph.Iso.isContained (iteratedJumpCycleFiveIso (m + 1)).symm)
          (IsContained.iteratedJump isContained_cycleFive_gammaGraph (m + 1))
      have hgrow := card_edgeSet_jumpGraph_ge_of_isContained_of_cycleFive hsub hc5
      change Nat.card (iteratedJumpGraph gammaGraph (m + 1)).edgeSet + 2 ≤
        Nat.card (iteratedJumpGraph gammaGraph (m + 1)).jumpGraph.edgeSet at hcard
      change Nat.card (iteratedJumpGraph gammaGraph (m + 1)).jumpGraph.edgeSet + _ ≤ _ at hgrow
      change _ + 2 ≤ Nat.card (iteratedJumpGraph gammaGraph (m + 1 + 1)).jumpGraph.edgeSet; omega

/-- The edge counts `|E(J^k(Γ))|` tend to infinity as `k → ∞`. -/
theorem tendsto_card_edgeSet_iteratedJump_gammaGraph :
    Filter.Tendsto (fun k ↦ Nat.card (iteratedJumpGraph gammaGraph k).edgeSet)
      Filter.atTop Filter.atTop := by
  have hle (k : ℕ) (hk : 1 ≤ k) : k ≤ Nat.card (iteratedJumpGraph gammaGraph k).edgeSet := by
    induction k with
    | zero => omega
    | succ m ih =>
      rcases m with _ | m
      · rw [show (0 + 1 : ℕ) = 1 from rfl, gammaGraph_base_one_two.2.1]; decide
      · have h1 := ih (by omega)
        have h2 := (gammaGraph_iteratedJump_mono_and_card (m + 1) (by omega)).2; omega
  exact Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨max b 1, fun k hk ↦
    le_trans (le_max_left b 1) (le_trans hk (hle k (le_trans (le_max_right b 1) hk)))⟩

/-! ### 4. Strict `C_5` and Strict `N` Subgraphs -/

private lemma isSnippedSubgraph_gammaGraph_of_outside_edge {V : Type*} {G : SimpleGraph V}
    (f : Copy (cycleGraph 5) G) (i : Fin 5) {u v : V} (huv : G.Adj u v)
    (hu : u = f i ∨ u ∉ Set.range f) (hv : v ∉ Set.range f) : IsSnippedSubgraph gammaGraph G := by
  classical
  let tag : V → Fin 5 := fun x ↦
    match pullOpt f x with | some k => k - i | none => if x = v then 2 else 0
  let R : V → V → Prop := fun x y ↦
    (∃ a b : Fin 5, (cycleGraph 5).Adj a b ∧ x = f a ∧ y = f b) ∨
      (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  have htag_f (k : Fin 5) : tag (f k) = k - i := by
    dsimp only [tag]; rw [pullOpt_apply (h := ⇑f) f.injective]
  have htag_v : tag v = 2 := by dsimp only [tag]; rw [pullOpt_none hv]; simp
  have htag_u : tag u = 0 := by
    rcases hu with rfl | hn; · rw [htag_f, sub_self]
    dsimp only [tag]; rw [pullOpt_none hn]; simp [huv.ne]
  refine isSnippedSubgraph_of_rel_tag R ?_ tag (fun k ↦ ⟨f (i + k), by rw [htag_f]; simp⟩) ?_ ?_
  · rintro x y (⟨a, b, hab, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [f.toHom.map_rel hab, huv, huv.symm]
  · rintro x y (⟨a, b, hab, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [htag_f, htag_f]
      exact Or.inl (by simpa [cycleGraph_adj, sub_sub_sub_cancel_right] using hab)
    exacts [by rw [htag_u, htag_v]; decide, by rw [htag_u, htag_v]; decide]
  · rintro a b (hc | hs)
    · exact ⟨f (i + a), f (i + b), Or.inl ⟨i + a, i + b, by simpa [cycleGraph_adj,
        add_sub_add_left_eq_sub] using hc, rfl, rfl⟩, by rw [htag_f]; simp, by rw [htag_f]; simp⟩
    · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨u, v, Or.inr (Or.inl ⟨rfl, rfl⟩), htag_u, htag_v⟩,
        ⟨v, u, Or.inr (Or.inr ⟨rfl, rfl⟩), htag_v, htag_u⟩]

/-- If `C_5 ⊑ G` and `G[supp(G)] ≄ C_5` on finite `V`, then `Γ` is a snipped subgraph of `G`. -/
theorem isSnippedSubgraph_gammaGraph_of_strict_cycleFive {V : Type*} [Finite V]
    {G : SimpleGraph V} (hc5 : cycleGraph 5 ⊑ G)
    (hne : ¬ Nonempty (G.induce G.support ≃g cycleGraph 5)) : IsSnippedSubgraph gammaGraph G := by
  classical
  let _ := Fintype.ofFinite V; obtain ⟨f⟩ := hc5
  have h5lt : 5 < Nat.card G.edgeSet := five_lt_card_edgeSet_of_strict_cycleFive ⟨f⟩ hne
  let E_C : Finset G.edgeSet := univ.image f.toJumpGraphEmbedding
  obtain ⟨⟨z, hz⟩, he_mem⟩ := Finset.card_pos.mp (by
    rw [card_sdiff_of_subset (subset_univ _), card_univ,
      card_image_of_injective univ f.toJumpGraphEmbedding.injective, card_univ,
      ← Nat.card_eq_fintype_card]; have : Fintype.card (cycleGraph 5).edgeSet = 5 := by decide
    omega : 0 < #(univ \ E_C))
  have he_not : (⟨z, hz⟩ : G.edgeSet) ∉ E_C := (mem_sdiff.mp he_mem).2
  induction z using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := hz
  by_cases hu : u ∈ Set.range f <;> by_cases hv : v ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hu; obtain ⟨j, rfl⟩ := hv
    have hij_not : ¬ (cycleGraph 5).Adj i j := fun hc ↦ he_not <| mem_image.mpr
      ⟨⟨s(i, j), hc⟩, mem_univ _, by ext1; simp [Copy.toJumpGraphEmbedding_apply, Sym2.map_mk]⟩
    have hchord : j = i + 2 ∨ j = i - 2 := (by decide : ∀ a b : Fin 5, a ≠ b →
      ¬ (cycleGraph 5).Adj a b → b = a + 2 ∨ b = a - 2) i j (fun h ↦ huv.ne (congrArg f h)) hij_not
    have mkCopy (σ : Fin 5 → Fin 5) (hσ_inj : Function.Injective σ)
        (hσ_adj : ∀ x y, (cycleGraph 5).Adj x y → (cycleGraph 5).Adj (σ x) (σ y))
        (hσ02 : s(σ 0, σ 2) = s(i, j)) : IsSnippedSubgraph gammaGraph G :=
      IsContained.isSnippedSubgraph ⟨⟨⟨f ∘ σ, fun {x y} hxy ↦ by
        rcases hxy with hc | hs; · exact f.toHom.map_rel (hσ_adj x y hc)
        rcases Sym2.eq_iff.mp (show s(σ x, σ y) = s(i, j) from by
            rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [hσ02, Sym2.eq_swap.trans hσ02]) with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · simpa [Function.comp_apply, hx, hy] using huv
        · simpa [Function.comp_apply, hx, hy] using huv.symm⟩, f.injective.comp hσ_inj⟩⟩
    rcases hchord with rfl | rfl
    · exact mkCopy (fun k ↦ i + k) (add_right_injective i)
        (fun x y h ↦ by simpa [cycleGraph_adj, add_sub_add_left_eq_sub] using h) (by simp)
    · exact mkCopy (fun k ↦ i - k) (fun x y h ↦ by simpa using congrArg (i - ·) h)
        (fun x y h ↦ by simpa [cycleGraph_adj, sub_sub_sub_cancel_left, or_comm] using h) (by simp)
  · obtain ⟨i, rfl⟩ := hu
    exact isSnippedSubgraph_gammaGraph_of_outside_edge f i huv (Or.inl rfl) hv
  · obtain ⟨j, rfl⟩ := hv
    exact isSnippedSubgraph_gammaGraph_of_outside_edge f j huv.symm (Or.inl rfl) hu
  · exact isSnippedSubgraph_gammaGraph_of_outside_edge f 0 huv (Or.inr hu) hv

/-- If `C_5 ⊑ G` and `G[supp(G)] ≄ C_5` on finite `V`, then `|E(J^k(G))| → ∞`. -/
theorem tendsto_card_edgeSet_iteratedJump_of_strict_cycleFive
    {V : Type*} [Finite V] {G : SimpleGraph V} (hc5 : cycleGraph 5 ⊑ G)
    (hne : ¬ Nonempty (G.induce G.support ≃g cycleGraph 5)) :
    Filter.Tendsto (fun k ↦ Nat.card (iteratedJumpGraph G k).edgeSet)
      Filter.atTop Filter.atTop := by
  have h1 := isContained_jumpGraph_of_isSnippedSubgraph
    (isSnippedSubgraph_gammaGraph_of_strict_cycleFive hc5 hne)
  have hle (k : ℕ) : Nat.card (iteratedJumpGraph gammaGraph (k + 1)).edgeSet ≤
      Nat.card (iteratedJumpGraph G (k + 1)).edgeSet :=
    @isContained_card_edgeSet_le _ _ (instFiniteIteratedJumpVert G (k + 1)) _ _
      (IsContained.trans (SimpleGraph.Iso.isContained (iteratedJumpSuccIso gammaGraph k))
        (IsContained.trans (IsContained.iteratedJump h1 k)
          (SimpleGraph.Iso.isContained (iteratedJumpSuccIso G k).symm)))
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  exact Filter.tendsto_atTop_mono hle
    ((Filter.tendsto_add_atTop_iff_nat 1).mpr tendsto_card_edgeSet_iteratedJump_gammaGraph)

private lemma netGraph_jump_mono_and_card {V : Type*} [Finite V] {G : SimpleGraph V}
    (hN : netGraph ⊑ G) (hlt : 6 < Nat.card G.edgeSet) :
    netGraph ⊑ G.jumpGraph ∧ Nat.card G.edgeSet + 1 ≤ Nat.card G.jumpGraph.edgeSet := by
  have hsubJ : netGraph ⊑ G.jumpGraph :=
    IsContained.trans (SimpleGraph.Iso.isContained jumpGraphNetGraphIso.symm)
      (IsContained.jumpGraph hN)
  obtain ⟨f⟩ := hN
  have hgrow := card_edgeSet_jumpGraph_ge_of_witnesses (ι := Bool) f fun ⟨z, hz⟩ he_not ↦ by
    induction z using Sym2.ind with | _ u v =>
    let ab : Fin 6 × Fin 6 := match pullOpt f u, pullOpt f v with
      | some i, some j => (i, j) | some i, none => (i, i)
      | none, some j => (j, j) | none, none => (0, 0)
    have hnot_adj : ¬ netGraph.Adj ab.1 ab.2 := by
      cases hpu : pullOpt f u <;> cases hpv : pullOpt f v <;> simp only [ab, hpu, hpv]
      exacts [netGraph.loopless.irrefl 0, netGraph.loopless.irrefl _, netGraph.loopless.irrefl _,
        fun hadj ↦ he_not ⟨⟨s(_, _), hadj⟩, Subtype.ext (by
          simpa [Copy.toJumpGraphEmbedding_apply, Sym2.map_mk] using
            congrArg₂ Sym2.mk (pullOpt_eq_some hpu) (pullOpt_eq_some hpv))⟩]
    obtain ⟨u₁, v₁, u₂, v₂, h1, h2, hne, hua, hvb⟩ :=
      (by decide : ∀ a b : Fin 6, ¬ netGraph.Adj a b → ∃ u₁ v₁ u₂ v₂ : Fin 6,
        netGraph.Adj u₁ v₁ ∧ netGraph.Adj u₂ v₂ ∧ s(u₁, v₁) ≠ s(u₂, v₂) ∧
        (a ≠ u₁ ∧ a ≠ v₁ ∧ a ≠ u₂ ∧ a ≠ v₂) ∧ (b ≠ u₁ ∧ b ≠ v₁ ∧ b ≠ u₂ ∧ b ≠ v₂))
        ab.1 ab.2 hnot_adj
    have hadj (a₁ a₂ : Fin 6) (h : netGraph.Adj a₁ a₂) (hna : ab.1 ≠ a₁ ∧ ab.1 ≠ a₂)
        (hnb : ab.2 ≠ a₁ ∧ ab.2 ≠ a₂) :
        G.jumpGraph.Adj ⟨s(u, v), hz⟩ (f.toJumpGraphEmbedding ⟨s(a₁, a₂), h⟩) := by
      rw [jumpGraph_adj, Set.disjoint_left]; intro x hx1 hx2
      have hx2' : x = f a₁ ∨ x = f a₂ := by
        simpa [Copy.toJumpGraphEmbedding_apply, Sym2.map_mk, Sym2.mem_iff] using hx2
      have h1u {c} (hc : u = f c) : ab.1 = c := by
        dsimp only [ab]; rw [hc, pullOpt_apply (h := ⇑f) f.injective]; cases pullOpt (⇑f) v <;> rfl
      have h2v {c} (hc : v = f c) : ab.2 = c := by
        dsimp only [ab]; rw [hc, pullOpt_apply (h := ⇑f) f.injective]; cases pullOpt (⇑f) u <;> rfl
      rcases Sym2.mem_iff.mp hx1 with rfl | rfl <;> rcases hx2' with rfl | rfl
      exacts [hna.1 (h1u rfl), hna.2 (h1u rfl), hnb.1 (h2v rfl), hnb.2 (h2v rfl)]
    refine ⟨fun flag ↦ f.toJumpGraphEmbedding (if flag then ⟨s(u₁, v₁), h1⟩ else ⟨s(u₂, v₂), h2⟩),
      fun b₁ b₂ hbb ↦ ?_, fun _ ↦ ⟨_, rfl⟩, fun flag ↦ ?_⟩
    · cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hbb
      exacts [rfl, (hne.symm (congrArg Subtype.val (f.toJumpGraphEmbedding.injective hbb))).elim,
        (hne (congrArg Subtype.val (f.toJumpGraphEmbedding.injective hbb))).elim, rfl]
    · cases flag
      exacts [hadj u₂ v₂ h2 ⟨hua.2.2.1, hua.2.2.2⟩ ⟨hvb.2.2.1, hvb.2.2.2⟩,
        hadj u₁ v₁ h1 ⟨hua.1, hua.2.1⟩ ⟨hvb.1, hvb.2.1⟩]
  have h6N : Nat.card netGraph.edgeSet = 6 := by rw [Nat.card_eq_fintype_card]; decide
  have h6JN : Nat.card netGraph.jumpGraph.edgeSet = 6 := by
    rw [Nat.card_congr jumpGraphNetGraphIso.mapEdgeSet, h6N]
  rw [h6N, h6JN, Fintype.card_bool] at hgrow; exact ⟨hsubJ, by omega⟩

/-- If `N ⊑ G` and `G[supp(G)] ≄ N` on finite `V`, then `|E(J^k(G))| → ∞`. -/
theorem tendsto_card_edgeSet_iteratedJump_of_strict_netGraph
    {V : Type*} [Finite V] {G : SimpleGraph V} (hN : netGraph ⊑ G)
    (hne : ¬ Nonempty (G.induce G.support ≃g netGraph)) :
    Filter.Tendsto (fun k ↦ Nat.card (iteratedJumpGraph G k).edgeSet)
      Filter.atTop Filter.atTop := by
  have h6 : 6 < Nat.card G.edgeSet := six_lt_card_edgeSet_of_strict_netGraph hN hne
  have hind (k : ℕ) : netGraph ⊑ iteratedJumpGraph G k ∧
      Nat.card G.edgeSet + k ≤ Nat.card (iteratedJumpGraph G k).edgeSet := by
    induction k with
    | zero => exact ⟨hN, le_rfl⟩
    | succ m ih =>
      obtain ⟨hmN, hmcard⟩ := ih; have hstep := netGraph_jump_mono_and_card hmN (by omega)
      have hs : Nat.card (iteratedJumpGraph G (m + 1)).edgeSet =
          Nat.card (iteratedJumpGraph G m).jumpGraph.edgeSet := rfl
      rw [hs]; exact ⟨hstep.1, by omega⟩
  exact Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by have := (hind k).2; omega⟩

/-- Lemma (`\ref{Lemma: c5-P_strict_subgraph}`): if `G` strictly contains `C_5` or `N` (up to
isolated vertices), then `|E(J^k(G))| → ∞` as `k → ∞`. -/
theorem strict_cycleFive_or_netGraph_tendsto {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : (cycleGraph 5 ⊑ G ∧ ¬ Nonempty (G.induce G.support ≃g cycleGraph 5)) ∨
      (netGraph ⊑ G ∧ ¬ Nonempty (G.induce G.support ≃g netGraph))) :
    Filter.Tendsto (fun k ↦ Nat.card (iteratedJumpGraph G k).edgeSet)
      Filter.atTop Filter.atTop := by
  rcases h with ⟨hc5, hne⟩ | ⟨hN, hne⟩
  exacts [tendsto_card_edgeSet_iteratedJump_of_strict_cycleFive hc5 hne,
    tendsto_card_edgeSet_iteratedJump_of_strict_netGraph hN hne]

/-! ### 5. Support Non-Isomorphism Propagation and Snipped Corollary -/

private lemma nonempty_induce_support_iso_of_jumpGraph_of_no_cover_two
    {V W : Type*} [Finite V] [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hcov : ∀ a b : W, ∃ u v : W, H.Adj u v ∧ u ≠ a ∧ u ≠ b ∧ v ≠ a ∧ v ≠ b)
    (hiff : ∀ K : SimpleGraph V, Nonempty (K.jumpGraph ≃g H) ↔ Nonempty (K.induce K.support ≃g H))
    (hJG : Nonempty (G.jumpGraph.induce G.jumpGraph.support ≃g H)) :
    Nonempty (G.induce G.support ≃g H) := by
  classical
  let _ := Fintype.ofFinite V
  let E_H : Finset (Sym2 V) :=
    G.edgeFinset.filter (fun z ↦ ∃ hz : z ∈ G.edgeSet, ⟨z, hz⟩ ∈ G.jumpGraph.support)
  let K : SimpleGraph V := SimpleGraph.fromEdgeSet (E_H : Set (Sym2 V))
  have hK_adj {x y : V} : K.Adj x y ↔ s(x, y) ∈ E_H := by
    rw [fromEdgeSet_adj, Finset.mem_coe, and_iff_left_iff_imp]
    intro hs; exact G.ne_of_adj (mem_edgeFinset.mp (mem_filter.mp hs).1)
  have hK_edgeSet (z : Sym2 V) : z ∈ K.edgeSet ↔ z ∈ E_H := by
    induction z using Sym2.ind with | _ x y => exact hK_adj
  have hKJ : K.jumpGraph ≃g G.jumpGraph.induce G.jumpGraph.support :=
    { toFun := fun ⟨z, hz⟩ ↦ ⟨⟨z, (mem_filter.mp ((hK_edgeSet z).mp hz)).2.choose⟩,
        (mem_filter.mp ((hK_edgeSet z).mp hz)).2.choose_spec⟩
      invFun := fun ⟨⟨z, hz⟩, hsupp⟩ ↦
        ⟨z, (hK_edgeSet z).mpr (mem_filter.mpr ⟨mem_edgeFinset.mpr hz, ⟨hz, hsupp⟩⟩)⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      map_rel_iff' := fun {_ _} ↦ by simp only [induce_adj, jumpGraph_adj]; rfl }
  obtain ⟨isoJG⟩ := hJG; obtain ⟨φ0⟩ := (hiff K).mp ⟨hKJ.trans isoJG⟩
  let φ : H ≃g K.induce K.support := φ0.symm
  have hEH_eq : E_H = G.edgeFinset := by
    by_contra hne
    obtain ⟨z₀, hz₀⟩ := Finset.sdiff_nonempty.mpr fun hs ↦
      hne (Subset.antisymm (filter_subset _ _) hs)
    have hz₀_G : z₀ ∈ G.edgeSet := mem_edgeFinset.mp (mem_sdiff.mp hz₀).1
    have he₀_not : (⟨z₀, hz₀_G⟩ : G.edgeSet) ∉ G.jumpGraph.support := fun hs ↦
      (mem_sdiff.mp hz₀).2 (mem_filter.mpr ⟨mem_edgeFinset.mpr hz₀_G, ⟨hz₀_G, hs⟩⟩)
    induction z₀ using Sym2.ind with | _ a₀ b₀ =>
    let pick (c : V) : W :=
      if hc : c ∈ K.support then φ.symm ⟨c, hc⟩ else Classical.arbitrary W
    obtain ⟨u, v, huv, hua, hub, hva, hvb⟩ := hcov (pick a₀) (pick b₀)
    let e₁ : G.edgeSet := ⟨s((φ u).1, (φ v).1),
      (mem_filter.mp (hK_adj.mp (φ.toHom.map_rel huv))).2.choose⟩
    obtain ⟨x, hx1, hx2⟩ := Set.not_disjoint_iff.mp (mt jumpGraph_adj.mpr fun hadj ↦
      he₀_not (G.jumpGraph.mem_support.mpr ⟨e₁, hadj⟩))
    have hit {c : V} {w : W} (hcw : c = (φ w).1) : pick c = w := by
      dsimp only [pick]; split_ifs with hs
      · rw [show (⟨c, hs⟩ : K.support) = φ w from Subtype.ext hcw, φ.symm_apply_apply]
      · exact (hs (hcw ▸ (φ w).2)).elim
    rcases Sym2.mem_iff.mp hx1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hx2 with hxu | hxv
    exacts [hua (hit hxu).symm, hva (hit hxv).symm, hub (hit hxu).symm, hvb (hit hxv).symm]
  have hKG : K = G := by ext x y; rw [hK_adj, hEH_eq, mem_edgeFinset, mem_edgeSet]
  let isoGK : G.induce G.support ≃g K.induce K.support :=
    { toEquiv := Equiv.subtypeEquivRight fun x ↦ by simp [hKG]
      map_rel_iff' := fun {_ _} ↦ by simp [hKG] }
  exact ⟨isoGK.trans φ0⟩

/-- If `J(G)[supp(J(G))] ≃g C_5`, then `G[supp(G)] ≃g C_5`. -/
theorem nonempty_induce_support_iso_cycleFive_of_jumpGraph {V : Type*} [Finite V]
    {G : SimpleGraph V} (h : Nonempty (G.jumpGraph.induce G.jumpGraph.support ≃g cycleGraph 5)) :
    Nonempty (G.induce G.support ≃g cycleGraph 5) :=
  nonempty_induce_support_iso_of_jumpGraph_of_no_cover_two cycleFive_exists_edge_avoiding
    nonempty_jumpGraph_iso_cycleFive_iff h

/-- If `J(G)[supp(J(G))] ≃g N`, then `G[supp(G)] ≃g N`. -/
theorem nonempty_induce_support_iso_netGraph_of_jumpGraph {V : Type*} [Finite V]
    {G : SimpleGraph V} (h : Nonempty (G.jumpGraph.induce G.jumpGraph.support ≃g netGraph)) :
    Nonempty (G.induce G.support ≃g netGraph) :=
  nonempty_induce_support_iso_of_jumpGraph_of_no_cover_two
    (by decide : ∀ a b : Fin 6, ∃ i j : Fin 6, netGraph.Adj i j ∧ i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b)
    nonempty_jumpGraph_iso_netGraph_iff h

/-- Non-isomorphism of `G[supp(G)]` to `C_5` propagates to every `J^k(G)`. -/
theorem not_nonempty_induce_support_cycleFive_iteratedJump
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hne : ¬ Nonempty (G.induce G.support ≃g cycleGraph 5)) :
    ∀ k : ℕ, ¬ Nonempty ((iteratedJumpGraph G k).induce (iteratedJumpGraph G k).support ≃g
      cycleGraph 5)
  | 0 => hne
  | k + 1 => fun h ↦ not_nonempty_induce_support_cycleFive_iteratedJump hne k
      (nonempty_induce_support_iso_cycleFive_of_jumpGraph h)

/-- Non-isomorphism of `G[supp(G)]` to `N` propagates to every `J^k(G)`. -/
theorem not_nonempty_induce_support_netGraph_iteratedJump
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hne : ¬ Nonempty (G.induce G.support ≃g netGraph)) :
    ∀ k : ℕ, ¬ Nonempty ((iteratedJumpGraph G k).induce (iteratedJumpGraph G k).support ≃g
      netGraph)
  | 0 => hne
  | k + 1 => fun h ↦ not_nonempty_induce_support_netGraph_iteratedJump hne k
      (nonempty_induce_support_iso_netGraph_of_jumpGraph h)

/-- Corollary (`Paper.tex:2090-2092`): if `G` has `C_5` or `N` as a snipped subgraph and
`G[supp(G)]` is not isomorphic to `C_5` or `N` respectively, then `|E(J^k(G))| → ∞`. -/
theorem snipped_cycleFive_or_netGraph_tendsto {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : (IsSnippedSubgraph (cycleGraph 5) G ∧ ¬ Nonempty (G.induce G.support ≃g cycleGraph 5)) ∨
      (IsSnippedSubgraph netGraph G ∧ ¬ Nonempty (G.induce G.support ≃g netGraph))) :
    Filter.Tendsto (fun k ↦ Nat.card (iteratedJumpGraph G k).edgeSet)
      Filter.atTop Filter.atTop := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  refine (strict_cycleFive_or_netGraph_tendsto ?_).congr fun k ↦
    Nat.card_congr (iteratedJumpSuccIso G k).symm.mapEdgeSet
  rcases h with ⟨hsn, hne⟩ | ⟨hsn, hne⟩
  · exact Or.inl ⟨IsContained.trans (SimpleGraph.Iso.isContained jumpGraphCycleFiveIso.symm)
      (isContained_jumpGraph_of_isSnippedSubgraph hsn),
      not_nonempty_induce_support_cycleFive_iteratedJump hne 1⟩
  · exact Or.inr ⟨IsContained.trans (SimpleGraph.Iso.isContained jumpGraphNetGraphIso.symm)
      (isContained_jumpGraph_of_isSnippedSubgraph hsn),
      not_nonempty_induce_support_netGraph_iteratedJump hne 1⟩

end

end Papers.arxiv_2205_01796
