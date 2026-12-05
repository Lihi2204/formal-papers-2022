/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Liu, Jianping Li, Zheng Xie, "The
   minimum spectral radius of graphs with a given domination number", arXiv:2212.01017,
   https://arxiv.org/abs/2212.01017, DOI: https://doi.org/10.1016/j.laa.2023.04.029. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01017.DistanceMin
public import Papers.arxiv_2212_01017.GammaThreeAnalysis

import PaperLib.Combinatorics.StructuralDecomposition.TreeMedian

/-!
# Section 4: Minimizer Graph in $\mathbb{G}_{n,3}$ (Lemma 4.1, Lemma 4.2, and Theorem 4.3)

Formalization of Section 4 ($\gamma = 3$) of Chang Liu, Jianping Li, and Zheng Xie, *The minimum
spectral radius of graphs with a given domination number* (`arXiv:2212.01017`,
`Manuscript_radomin_0812.tex`, lines 371–885):

- **Tree classification for $\gamma = 3$**:
  `isTree_three_dom_iso_gammaThreePathTree_or_gammaThreeStarTree` classifies every tree
  admitting a `3`-element support-containing dominating set with pairwise distances `≥ 3` as either
  `gammaThreePathTree a b c` ($G_2(a, b, c)$) with `1 ≤ a, 1 ≤ c`, `a + b + c = n - 7`, or
  `gammaThreeStarTree a b c` ($G_1(a, b, c)$) with `1 ≤ a, 1 ≤ b, 1 ≤ c`, `a + b + c = n - 6`.
- **Lemma 4.1**:
  `exists_iso_gammaThreePathTree_of_isDominationSpectralMinimizer`
  eliminates `G₁(a, b, c)` via `adjSpectralRadius_gammaThreePathTree_lt_gammaThreeStarTree`.
- **Lemma 4.2**: `exists_iso_gammaThreePathTree_symm_of_isDominationSpectralMinimizer` restricts
  every spectral minimizer in $\mathbb{G}_{n,3}$ (`11 ≤ n`) to a symmetric tree
  `G₂(a, n - 2a - 7, a)`.
- **Theorem 4.3**:
  - General characterization: `inDominationClass_gammaThreeMin`,
    `isDominationSpectralMinimizer_gammaThreeMin`,
    `adjSpectralRadius_gammaThreeMin_le_of_inDominationClass`,
    `adjSpectralRadius_eq_gammaThreeMin_iff_of_inDominationClass`,
    `isDominationSpectralMinimizer_gamma_three_iff`.
  - Part (i) (`n = 3m`, `4 ≤ m`): `adjSpectralRadius_gammaThree_mod_zero_le`,
    `adjSpectralRadius_gammaThree_mod_zero_eq_iff`.
  - Part (ii) (`n = 3m + 1`, `4 ≤ m`): `adjSpectralRadius_gammaThree_mod_one_le`,
    `adjSpectralRadius_gammaThree_mod_one_eq_iff`.
  - Part (iii) (`n = 3m + 2`, `3 ≤ m`): `adjSpectralRadius_gammaThree_mod_two_le`,
    `adjSpectralRadius_gammaThree_mod_two_eq_iff`.
  - Joint non-vacuity witnesses (`n = 11, 12, 13`): `exists_witness_gammaThree_minimizers`.

All proofs rely solely on standard Lean axioms.

## Source correspondence

Corresponds to `Manuscript_radomin_0812.tex` (`arXiv:2212.01017`,
Section 4, lines 371–885):
- Lemma 4.1 (`\label{lemform}`, lines 393–402):
  `isTree_three_dom_iso_gammaThreePathTree_or_gammaThreeStarTree`,
  `exists_iso_gammaThreePathTree_of_isDominationSpectralMinimizer`.
- Lemma 4.2 (lines 404–671): `exists_iso_gammaThreePathTree_symm_of_isDominationSpectralMinimizer`.
- Theorem 4.3 (lines 673–884): `isDominationSpectralMinimizer_gammaThreeMin`,
  `isDominationSpectralMinimizer_gamma_three_iff`, `adjSpectralRadius_gammaThree_mod_zero_le`,
  `adjSpectralRadius_gammaThree_mod_zero_eq_iff`, `adjSpectralRadius_gammaThree_mod_one_le`,
  `adjSpectralRadius_gammaThree_mod_one_eq_iff`, `adjSpectralRadius_gammaThree_mod_two_le`,
  `adjSpectralRadius_gammaThree_mod_two_eq_iff`, and `exists_witness_gammaThree_minimizers`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_01017

open SimpleGraph

/-! ### 1. Tree Classification for 3-Element Distance-≥3 Dominating Sets -/

section TreeClassification

private lemma dist_start_getVert_le {V : Type*} {G : SimpleGraph V} (hG : G.Connected) :
    ∀ {a b : V} (p : G.Walk a b) (k : ℕ), G.dist a (p.getVert k) ≤ k
  | _, _, .nil, _ => by simp
  | a, _, .cons _ _, 0 => by simp
  | a, _, .cons (v := w) hxy q, k + 1 => by
    have h1 : G.dist a w = 1 := dist_eq_one_iff_adj.mpr hxy
    have h2 := dist_start_getVert_le hG q k
    have htr := hG.dist_triangle (u := a) (v := w) (w := q.getVert k)
    simpa [Walk.getVert_cons_succ] using by omega

private lemma dist_getVert_end_le {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b) (k : ℕ), G.dist (p.getVert k) b ≤ p.length - k
  | _, _, .nil, _ => by simp
  | _, _, .cons hxy q, 0 => by simpa using G.dist_le (Walk.cons hxy q)
  | _, _, .cons _ q, k + 1 => by simpa [Walk.getVert_cons_succ] using dist_getVert_end_le q k

private lemma dist_uniquePath_getVert {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    (a b : V) {k : ℕ} (hk : k ≤ G.dist a b) :
    G.dist a ((hT.uniquePath a b).getVert k) = k ∧
      G.dist ((hT.uniquePath a b).getVert k) b = G.dist a b - k := by
  let p := hT.uniquePath a b
  have hlen : p.length = G.dist a b := hT.uniquePath_length_eq_dist a b
  have h1 : G.dist a (p.getVert k) ≤ k := dist_start_getVert_le hT.connected p k
  have h2 : G.dist (p.getVert k) b ≤ G.dist a b - k :=
    (dist_getVert_end_le p k).trans (by omega)
  have htr := hT.connected.dist_triangle (u := a) (v := p.getVert k) (w := b)
  dsimp only [p] at h1 h2 htr
  omega

private lemma uniquePath_getVert_inj {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    (a b : V) {i j : ℕ} (hi : i ≤ G.dist a b) (hj : j ≤ G.dist a b)
    (heq : (hT.uniquePath a b).getVert i = (hT.uniquePath a b).getVert j) : i = j := by
  have h1 := (dist_uniquePath_getVert hT a b hi).1
  have h2 := (dist_uniquePath_getVert hT a b hj).1
  rw [heq] at h1
  omega

private lemma dist_eq_add_of_mem_uniquePath_leg {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {a b m z : V} (hm : m ∈ (hT.uniquePath a b).support)
    (hz : z ∈ (hT.uniquePath m a).support) :
    G.dist z b = G.dist z m + G.dist m b := by
  have hz' : z ∈ (hT.uniquePath a m).support := by
    rw [← hT.uniquePath_reverse m a, Walk.support_reverse, List.mem_reverse]
    exact hz
  have hd1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hm
  have hd2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hz'
  have htr1 := hT.connected.dist_triangle (u := a) (v := z) (w := b)
  have htr2 := hT.connected.dist_triangle (u := z) (v := m) (w := b)
  omega

private lemma uniquePath_supports_inter_eq {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {a b m z : V} (hm : m ∈ (hT.uniquePath a b).support)
    (hza : z ∈ (hT.uniquePath m a).support) (hzb : z ∈ (hT.uniquePath m b).support) :
    z = m := by
  have hd1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hm
  have hd2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hza
  have hd3 := hT.dist_add_dist_eq_of_mem_uniquePath_support hzb
  have htr := hT.connected.dist_triangle (u := a) (v := z) (w := b)
  rw [SimpleGraph.dist_comm (u := m) (v := a)] at hd2
  rw [SimpleGraph.dist_comm (u := z) (v := a)] at hd2
  have h0 : G.dist m z = 0 := by omega
  exact (hT.connected.dist_eq_zero_iff.mp h0).symm

private lemma mem_uniquePath_split_at_median {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {a b m z : V} (hm : m ∈ (hT.uniquePath a b).support) (hz : z ∈ (hT.uniquePath a b).support) :
    z ∈ (hT.uniquePath m a).support ∨ z ∈ (hT.uniquePath m b).support := by
  rw [← hT.uniquePath_append_of_mem_support hm, Walk.mem_support_append_iff] at hz
  rcases hz with hz | hz
  · left
    rw [← hT.uniquePath_reverse a m, Walk.support_reverse, List.mem_reverse]
    exact hz
  · exact Or.inr hz

private lemma adj_iff_of_inj_hom_to_tree {W V : Type*} {C : SimpleGraph W} {T : SimpleGraph V}
    (hC : C.Connected) (hT : T.IsTree) (f : C →g T) (hf : Function.Injective f) (i j : W) :
    T.Adj (f i) (f j) ↔ C.Adj i j := by
  refine ⟨fun hadj ↦ ?_, fun h ↦ f.map_rel h⟩
  by_contra hnadj
  have hij : i ≠ j := fun h ↦ hadj.ne (congrArg f h)
  obtain ⟨p, hp⟩ := hC.exists_isPath i j
  have hp2 : 2 ≤ p.length := by
    cases p with
    | nil => exact absurd rfl hij
    | cons h q =>
      cases q with
      | nil => exact absurd h hnadj
      | cons _ _ => simp [Walk.length_cons]
  have hpmap : (p.map f).IsPath :=
    Walk.IsPath.mk' (by rw [Walk.support_map]; exact hp.support_nodup.map hf)
  have h1 : (Walk.cons hadj .nil : T.Walk (f i) (f j)).IsPath := by
    simp [Walk.isPath_def, hadj.ne]
  have heq := (hT.uniquePath_eq_of_isPath hpmap).trans (hT.uniquePath_eq_of_isPath h1).symm
  have hlen := congrArg Walk.length heq
  rw [Walk.length_map] at hlen
  simp at hlen
  omega

private def starCore : SimpleGraph (Fin 6) where
  Adj i j :=
    (i.val + 1 = j.val ∧ j.val ≤ 4) ∨ (j.val + 1 = i.val ∧ i.val ≤ 4) ∨
      (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun i h ↦ by
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> [omega; omega; cases h; cases h]⟩

private instance instDecidableRelStarCoreAdj : DecidableRel starCore.Adj :=
  fun a b ↦ inferInstanceAs (Decidable ((a.val + 1 = b.val ∧ b.val ≤ 4) ∨ _))

private lemma starCore_connected : starCore.Connected := by
  refine (connected_iff _).mpr ⟨fun i j ↦ ?_, ⟨0⟩⟩
  have hreach : ∀ x : Fin 6, starCore.Reachable 2 x := fun x ↦ by
    fin_cases x
    · exact Adj.reachable (by decide : starCore.Adj 2 1) |>.trans
        (Adj.reachable (by decide : starCore.Adj 1 0))
    · exact Adj.reachable (by decide : starCore.Adj 2 1)
    · exact Reachable.refl 2
    · exact Adj.reachable (by decide : starCore.Adj 2 3)
    · exact Adj.reachable (by decide : starCore.Adj 2 3) |>.trans
        (Adj.reachable (by decide : starCore.Adj 3 4))
    · exact Adj.reachable (by decide : starCore.Adj 2 5)
  exact (hreach i).symm.trans (hreach j)

private lemma leaf_behavior_outside_spine {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {u₁ u₂ u₃ : V} (h12 : 3 ≤ G.dist u₁ u₂) (h13 : 3 ≤ G.dist u₁ u₃) (h23 : 3 ≤ G.dist u₂ u₃)
    (hdom : G.IsDominatingSet ({u₁, u₂, u₃} : Set V))
    (S : Set V)
    (hSu : u₁ ∈ S ∧ u₂ ∈ S ∧ u₃ ∈ S)
    (hSp : (∀ z ∈ (hT.uniquePath u₁ u₂).support, z ∈ S) ∧
      (∀ z ∈ (hT.uniquePath u₂ u₃).support, z ∈ S) ∧
      (∀ z ∈ (hT.uniquePath u₁ u₃).support, z ∈ S))
    {w : V} (hw : w ∉ S) :
    ∃ d : V, (d = u₁ ∨ d = u₂ ∨ d = u₃) ∧ ∀ y : V, G.Adj w y ↔ y = d := by
  classical
  have hwD : w ∉ ({u₁, u₂, u₃} : Set V) := by
    rintro (rfl | rfl | rfl) <;> [exact hw hSu.1; exact hw hSu.2.1; exact hw hSu.2.2]
  obtain ⟨d, hdD, hwd⟩ := hdom w hwD
  have hdist_ne : ∀ {x y : V}, x ∈ ({u₁, u₂, u₃} : Set V) → y ∈ ({u₁, u₂, u₃} : Set V) →
      x ≠ y → 3 ≤ G.dist x y := by
    rintro x y (rfl | rfl | rfl) (rfl | rfl | rfl) hne <;>
      first | exact absurd rfl hne | exact h12 | exact h13 | exact h23 |
        (rw [SimpleGraph.dist_comm]; first | exact h12 | exact h13 | exact h23)
  refine ⟨d, by simpa using hdD, fun y ↦ ⟨fun hwy ↦ ?_, fun hy ↦ hy ▸ hwd⟩⟩
  by_contra hyd
  have hyD : y ∉ ({u₁, u₂, u₃} : Set V) := fun hy_mem ↦ by
    have hle : G.dist d y ≤ 2 := by
      have h1 : G.dist d w = 1 := dist_eq_one_iff_adj.mpr hwd.symm
      have h2 : G.dist w y = 1 := dist_eq_one_iff_adj.mpr hwy
      have htr := hT.connected.dist_triangle (u := d) (v := w) (w := y)
      omega
    have := hdist_ne hdD hy_mem (Ne.symm hyd)
    omega
  obtain ⟨d', hd'D, hyd'⟩ := hdom y hyD
  by_cases hdd' : d' = d
  · rw [hdd'] at hyd'
    exact hT.isAcyclic.cliqueFree_three ({d, w, y} : Finset V) ⟨by
      intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      exacts [absurd rfl hab, hwd.symm, hyd'.symm, hwd, absurd rfl hab, hwy,
        hyd', hwy.symm, absurd rfl hab], by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hwy.ne]
      simp [hwd.ne', hyd'.ne']⟩
  · let q : G.Walk d d' := Walk.cons hwd.symm (Walk.cons hwy (Walk.cons hyd' .nil))
    have hq_path : q.IsPath := by
      rw [Walk.isPath_def]
      simp only [q, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, not_false_eq_true, not_or, List.nodup_nil, and_true]
      refine ⟨⟨hwd.ne', Ne.symm hyd, Ne.symm hdd'⟩, ⟨hwy.ne, fun h ↦ hwD (by rw [h]; exact hd'D)⟩,
        hyd'.ne⟩
    have hw_on : w ∈ (hT.uniquePath d d').support := by
      rw [← hT.uniquePath_eq_of_isPath hq_path]
      simp [q]
    have hsupp_in : ∀ {x z : V}, x ∈ ({u₁, u₂, u₃} : Set V) → z ∈ ({u₁, u₂, u₃} : Set V) →
        x ≠ z → w ∈ (hT.uniquePath x z).support → False := by
      intro x z hx hz hxz hwxz
      have hrev : ∀ {p₁ q₁ : V}, w ∈ (hT.uniquePath p₁ q₁).support →
          w ∈ (hT.uniquePath q₁ p₁).support := by
        intro p₁ q₁ h
        rw [← hT.uniquePath_reverse p₁ q₁, Walk.support_reverse, List.mem_reverse]
        exact h
      rcases hx with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
      · exact hxz rfl
      · exact hw (hSp.1 w hwxz)
      · exact hw (hSp.2.2 w hwxz)
      · exact hw (hSp.1 w (hrev hwxz))
      · exact hxz rfl
      · exact hw (hSp.2.1 w hwxz)
      · exact hw (hSp.2.2 w (hrev hwxz))
      · exact hw (hSp.2.1 w (hrev hwxz))
      · exact hxz rfl
    exact hsupp_in hdD hd'D (Ne.symm hdd') hw_on

private def threeLeafAdj {k : ℕ} (C : SimpleGraph (Fin k)) (i₁ i₂ i₃ : Fin k)
    (a b c : ℕ) (x y : Fin k ⊕ Fin a ⊕ Fin b ⊕ Fin c) : Prop :=
  match x, y with
  | .inl i, .inl j => C.Adj i j
  | .inl i, .inr (.inl _) => i = i₁
  | .inr (.inl _), .inl j => j = i₁
  | .inl i, .inr (.inr (.inl _)) => i = i₂
  | .inr (.inr (.inl _)), .inl j => j = i₂
  | .inl i, .inr (.inr (.inr _)) => i = i₃
  | .inr (.inr (.inr _)), .inl j => j = i₃
  | .inr _, .inr _ => False

private lemma build_three_leaf_iso {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (C : SimpleGraph (Fin k)) {u₁ u₂ u₃ : V} (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃)
    (h23 : u₂ ≠ u₃) (i₁ i₂ i₃ : Fin k)
    {s : Fin k → V} (hs_inj : Function.Injective s) (hs1 : s i₁ = u₁) (hs2 : s i₂ = u₂)
    (hs3 : s i₃ = u₃) (hs_adj : ∀ i j : Fin k, G.Adj (s i) (s j) ↔ C.Adj i j)
    (H : ∀ a b c : ℕ, SimpleGraph (Fin k ⊕ Fin a ⊕ Fin b ⊕ Fin c))
    (hH : ∀ (a b c : ℕ) (x y : Fin k ⊕ Fin a ⊕ Fin b ⊕ Fin c),
      (H a b c).Adj x y ↔ threeLeafAdj C i₁ i₂ i₃ a b c x y)
    (hleaf : ∀ w : V, w ∉ Set.range s →
      ∃ d : V, (d = u₁ ∨ d = u₂ ∨ d = u₃) ∧ ∀ y : V, G.Adj w y ↔ y = d) :
    ∃ a b c : ℕ, k + a + b + c = Fintype.card V ∧
      ∃ φ : G ≃g H a b c, φ u₁ = .inl i₁ ∧ φ u₂ = .inl i₂ ∧ φ u₃ = .inl i₃ := by
  classical
  let L₁ : Finset V := Finset.univ.filter fun w ↦ w ∉ Set.range s ∧ G.Adj w u₁
  let L₂ : Finset V := Finset.univ.filter fun w ↦ w ∉ Set.range s ∧ G.Adj w u₂
  let L₃ : Finset V := Finset.univ.filter fun w ↦ w ∉ Set.range s ∧ G.Adj w u₃
  let a := L₁.card
  let b := L₂.card
  let c := L₃.card
  let e₁ : Fin a ≃ L₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe L₁)).symm
  let e₂ : Fin b ≃ L₂ := (Fintype.equivFinOfCardEq (Fintype.card_coe L₂)).symm
  let e₃ : Fin c ≃ L₃ := (Fintype.equivFinOfCardEq (Fintype.card_coe L₃)).symm
  let toFun : Fin k ⊕ Fin a ⊕ Fin b ⊕ Fin c → V := fun
    | .inl i => s i
    | .inr (.inl x) => (e₁ x).1
    | .inr (.inr (.inl y)) => (e₂ y).1
    | .inr (.inr (.inr z)) => (e₃ z).1
  have hL₁_mem : ∀ x : Fin a, (e₁ x).1 ∉ Set.range s ∧ G.Adj (e₁ x).1 u₁ := fun x ↦
    (Finset.mem_filter.mp (e₁ x).2).2
  have hL₂_mem : ∀ y : Fin b, (e₂ y).1 ∉ Set.range s ∧ G.Adj (e₂ y).1 u₂ := fun y ↦
    (Finset.mem_filter.mp (e₂ y).2).2
  have hL₃_mem : ∀ z : Fin c, (e₃ z).1 ∉ Set.range s ∧ G.Adj (e₃ z).1 u₃ := fun z ↦
    (Finset.mem_filter.mp (e₃ z).2).2
  have hnb_unique : ∀ {w u u' : V}, w ∉ Set.range s → G.Adj w u →
      G.Adj w u' → u = u' := by
    intro w u u' hw hwu hwu'
    obtain ⟨d, _, hd⟩ := hleaf w hw
    exact ((hd u).mp hwu).trans ((hd u').mp hwu').symm
  have hbij : Function.Bijective toFun := by
    refine ⟨fun x y hxy ↦ ?_, fun w ↦ ?_⟩
    · rcases x with ix | (x | (y' | z)) <;> rcases y with iy | (x₂ | (y₂ | z₂)) <;>
        dsimp only [toFun] at hxy
      · exact congrArg Sum.inl (hs_inj hxy)
      · exact absurd ⟨ix, hxy⟩ (hL₁_mem x₂).1
      · exact absurd ⟨ix, hxy⟩ (hL₂_mem y₂).1
      · exact absurd ⟨ix, hxy⟩ (hL₃_mem z₂).1
      · exact absurd ⟨iy, hxy.symm⟩ (hL₁_mem x).1
      · exact congrArg (Sum.inr ∘ Sum.inl) (e₁.injective (Subtype.ext hxy))
      · have h := (hL₂_mem y₂).2; rw [← hxy] at h
        exact absurd (hnb_unique (hL₁_mem x).1 (hL₁_mem x).2 h) h12
      · have h := (hL₃_mem z₂).2; rw [← hxy] at h
        exact absurd (hnb_unique (hL₁_mem x).1 (hL₁_mem x).2 h) h13
      · exact absurd ⟨iy, hxy.symm⟩ (hL₂_mem y').1
      · have h := (hL₁_mem x₂).2; rw [← hxy] at h
        exact absurd (hnb_unique (hL₂_mem y').1 (hL₂_mem y').2 h) h12.symm
      · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (e₂.injective (Subtype.ext hxy))
      · have h := (hL₃_mem z₂).2; rw [← hxy] at h
        exact absurd (hnb_unique (hL₂_mem y').1 (hL₂_mem y').2 h) h23
      · exact absurd ⟨iy, hxy.symm⟩ (hL₃_mem z).1
      · have h := (hL₁_mem x₂).2; rw [← hxy] at h
        exact absurd (hnb_unique (hL₃_mem z).1 (hL₃_mem z).2 h) h13.symm
      · have h := (hL₂_mem y₂).2; rw [← hxy] at h
        exact absurd (hnb_unique (hL₃_mem z).1 (hL₃_mem z).2 h) h23.symm
      · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr) (e₃.injective (Subtype.ext hxy))
    · by_cases hw : w ∈ Set.range s
      · obtain ⟨i, rfl⟩ := hw
        exact ⟨.inl i, rfl⟩
      · obtain ⟨d, hd, hnb⟩ := hleaf w hw
        rcases hd with hd1 | hd2 | hd3
        · have hw1 : w ∈ L₁ := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hw, (hnb u₁).mpr hd1.symm⟩
          exact ⟨.inr (.inl (e₁.symm ⟨w, hw1⟩)), congrArg Subtype.val (e₁.apply_symm_apply _)⟩
        · have hw2 : w ∈ L₂ := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hw, (hnb u₂).mpr hd2.symm⟩
          exact ⟨.inr (.inr (.inl (e₂.symm ⟨w, hw2⟩))),
            congrArg Subtype.val (e₂.apply_symm_apply _)⟩
        · have hw3 : w ∈ L₃ := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hw, (hnb u₃).mpr hd3.symm⟩
          exact ⟨.inr (.inr (.inr (e₃.symm ⟨w, hw3⟩))),
            congrArg Subtype.val (e₃.apply_symm_apply _)⟩
  let eqv : (Fin k ⊕ Fin a ⊕ Fin b ⊕ Fin c) ≃ V := Equiv.ofBijective toFun hbij
  have hleaf_adj : ∀ {w u : V} {i₀ : Fin k}, w ∉ Set.range s → G.Adj w u →
      s i₀ = u → ∀ i : Fin k, G.Adj (s i) w ↔ i = i₀ := by
    intro w u i₀ hw hwu hs0 i
    obtain ⟨d, _, hd⟩ := hleaf w hw
    have hud : u = d := (hd u).mp hwu
    rw [G.adj_comm, hd (s i), ← hud, ← hs0]
    exact hs_inj.eq_iff
  have hno_leaf_adj : ∀ {w₁ w₂ : V}, w₁ ∉ Set.range s → w₂ ∉ Set.range s →
      ¬ G.Adj w₁ w₂ := fun {w₁ w₂} hw₁ hw₂ hadj ↦ by
    obtain ⟨d, hd, hnb⟩ := hleaf w₁ hw₁
    have hwd := (hnb w₂).mp hadj
    apply hw₂
    rcases hd with rfl | rfl | rfl
    · exact ⟨i₁, by rw [hs1, hwd]⟩
    · exact ⟨i₂, by rw [hs2, hwd]⟩
    · exact ⟨i₃, by rw [hs3, hwd]⟩
  let iso : H a b c ≃g G :=
    { toEquiv := eqv
      map_rel_iff' := fun {x y} ↦ by
        rw [hH a b c x y]
        change G.Adj (toFun x) (toFun y) ↔ threeLeafAdj C i₁ i₂ i₃ a b c x y
        rcases x with ix | (x | (y' | z)) <;> rcases y with iy | (x₂ | (y₂ | z₂)) <;>
          dsimp only [toFun, threeLeafAdj]
        · exact hs_adj ix iy
        · exact hleaf_adj (hL₁_mem x₂).1 (hL₁_mem x₂).2 hs1 ix
        · exact hleaf_adj (hL₂_mem y₂).1 (hL₂_mem y₂).2 hs2 ix
        · exact hleaf_adj (hL₃_mem z₂).1 (hL₃_mem z₂).2 hs3 ix
        · rw [G.adj_comm]
          exact hleaf_adj (hL₁_mem x).1 (hL₁_mem x).2 hs1 iy
        · exact iff_of_false (hno_leaf_adj (hL₁_mem x).1 (hL₁_mem x₂).1) id
        · exact iff_of_false (hno_leaf_adj (hL₁_mem x).1 (hL₂_mem y₂).1) id
        · exact iff_of_false (hno_leaf_adj (hL₁_mem x).1 (hL₃_mem z₂).1) id
        · rw [G.adj_comm]
          exact hleaf_adj (hL₂_mem y').1 (hL₂_mem y').2 hs2 iy
        · exact iff_of_false (hno_leaf_adj (hL₂_mem y').1 (hL₁_mem x₂).1) id
        · exact iff_of_false (hno_leaf_adj (hL₂_mem y').1 (hL₂_mem y₂).1) id
        · exact iff_of_false (hno_leaf_adj (hL₂_mem y').1 (hL₃_mem z₂).1) id
        · rw [G.adj_comm]
          exact hleaf_adj (hL₃_mem z).1 (hL₃_mem z).2 hs3 iy
        · exact iff_of_false (hno_leaf_adj (hL₃_mem z).1 (hL₁_mem x₂).1) id
        · exact iff_of_false (hno_leaf_adj (hL₃_mem z).1 (hL₂_mem y₂).1) id
        · exact iff_of_false (hno_leaf_adj (hL₃_mem z).1 (hL₃_mem z₂).1) id }
  have hcard : k + a + b + c = Fintype.card V := by
    have hc := Fintype.card_congr eqv
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin] at hc
    omega
  refine ⟨a, b, c, hcard, iso.symm, ?_, ?_, ?_⟩
  · exact iso.symm_apply_eq.mpr hs1.symm
  · exact iso.symm_apply_eq.mpr hs2.symm
  · exact iso.symm_apply_eq.mpr hs3.symm

private lemma one_le_of_two_le_degree_gammaThreePath_left {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b c : ℕ} {u : V}
    (φ : G ≃g gammaThreePathTree a b c) (hφ : φ u = .inl 0) (hdeg : 2 ≤ G.degree u) :
    1 ≤ a := by
  classical
  by_contra ha0
  have ha_eq : a = 0 := by omega
  subst ha_eq
  have hsub : (gammaThreePathTree 0 b c).neighborFinset (.inl 0) ⊆ {.inl 1} := by
    intro y hy
    rw [mem_neighborFinset, gammaThreePathTree_adj] at hy
    rcases y with j | (x | (y' | z))
    · simp only [pathGraph_adj, Fin.val_zero, zero_add] at hy
      have hj1 : j = 1 := Fin.ext (by omega)
      simp [hj1]
    · exact Fin.elim0 x
    · simp at hy
    · simp at hy
  have hle : (gammaThreePathTree 0 b c).degree (.inl 0) ≤ 1 := by
    rw [← (gammaThreePathTree 0 b c).card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
  have hdeg_eq : G.degree u = (gammaThreePathTree 0 b c).degree (.inl 0) := by
    rw [← hφ]
    exact (φ.degree_eq u).symm
  omega

private lemma one_le_of_two_le_degree_gammaThreePath_right {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b c : ℕ} {u : V}
    (φ : G ≃g gammaThreePathTree a b c) (hφ : φ u = .inl 6) (hdeg : 2 ≤ G.degree u) :
    1 ≤ c := by
  classical
  by_contra hc0
  have hc_eq : c = 0 := by omega
  subst hc_eq
  have hsub : (gammaThreePathTree a b 0).neighborFinset (.inl 6) ⊆ {.inl 5} := by
    intro y hy
    rw [mem_neighborFinset, gammaThreePathTree_adj] at hy
    rcases y with j | (x | (y' | z))
    · fin_cases j <;> simp [pathGraph_adj] at hy ⊢
    · simp at hy
    · simp at hy
    · exact Fin.elim0 z
  have hle : (gammaThreePathTree a b 0).degree (.inl 6) ≤ 1 := by
    rw [← (gammaThreePathTree a b 0).card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
  have hdeg_eq : G.degree u = (gammaThreePathTree a b 0).degree (.inl 6) := by
    rw [← hφ]
    exact (φ.degree_eq u).symm
  omega

private lemma one_le_of_two_le_degree_gammaThreeStar_left {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b c : ℕ} {u : V}
    (φ : G ≃g gammaThreeStarTree a b c) (hφ : φ u = .inl 0) (hdeg : 2 ≤ G.degree u) :
    1 ≤ a := by
  classical
  by_contra ha0
  have ha_eq : a = 0 := by omega
  subst ha_eq
  have hsub : (gammaThreeStarTree 0 b c).neighborFinset (.inl 0) ⊆ {.inl 1} := by
    intro y hy
    rw [mem_neighborFinset, gammaThreeStarTree_adj] at hy
    rcases y with j | (x | (y' | z))
    · fin_cases j <;> simp at hy ⊢
    · exact Fin.elim0 x
    · simp at hy
    · simp at hy
  have hle : (gammaThreeStarTree 0 b c).degree (.inl 0) ≤ 1 := by
    rw [← (gammaThreeStarTree 0 b c).card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
  have hdeg_eq : G.degree u = (gammaThreeStarTree 0 b c).degree (.inl 0) := by
    rw [← hφ]
    exact (φ.degree_eq u).symm
  omega

private lemma one_le_of_two_le_degree_gammaThreeStar_mid {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b c : ℕ} {u : V}
    (φ : G ≃g gammaThreeStarTree a b c) (hφ : φ u = .inl 5) (hdeg : 2 ≤ G.degree u) :
    1 ≤ b := by
  classical
  by_contra hb0
  have hb_eq : b = 0 := by omega
  subst hb_eq
  have hsub : (gammaThreeStarTree a 0 c).neighborFinset (.inl 5) ⊆ {.inl 2} := by
    intro y hy
    rw [mem_neighborFinset, gammaThreeStarTree_adj] at hy
    rcases y with j | (x | (y' | z))
    · fin_cases j <;> simp at hy ⊢
    · simp at hy
    · exact Fin.elim0 y'
    · simp at hy
  have hle : (gammaThreeStarTree a 0 c).degree (.inl 5) ≤ 1 := by
    rw [← (gammaThreeStarTree a 0 c).card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
  have hdeg_eq : G.degree u = (gammaThreeStarTree a 0 c).degree (.inl 5) := by
    rw [← hφ]
    exact (φ.degree_eq u).symm
  omega

private lemma one_le_of_two_le_degree_gammaThreeStar_right {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b c : ℕ} {u : V}
    (φ : G ≃g gammaThreeStarTree a b c) (hφ : φ u = .inl 4) (hdeg : 2 ≤ G.degree u) :
    1 ≤ c := by
  classical
  by_contra hc0
  have hc_eq : c = 0 := by omega
  subst hc_eq
  have hsub : (gammaThreeStarTree a b 0).neighborFinset (.inl 4) ⊆ {.inl 3} := by
    intro y hy
    rw [mem_neighborFinset, gammaThreeStarTree_adj] at hy
    rcases y with j | (x | (y' | z))
    · fin_cases j <;> simp at hy ⊢
    · simp at hy
    · simp at hy
    · exact Fin.elim0 z
  have hle : (gammaThreeStarTree a b 0).degree (.inl 4) ≤ 1 := by
    rw [← (gammaThreeStarTree a b 0).card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
  have hdeg_eq : G.degree u = (gammaThreeStarTree a b 0).degree (.inl 4) := by
    rw [← hφ]
    exact (φ.degree_eq u).symm
  omega

private lemma tree_structure_of_median_dist_le_one
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) {u₁ u₂ u₃ m : V}
    (h12 : 3 ≤ G.dist u₁ u₂) (h13 : 3 ≤ G.dist u₁ u₃) (h23 : 3 ≤ G.dist u₂ u₃)
    (hdom : G.IsDominatingSet ({u₁, u₂, u₃} : Set V))
    (hdeg1 : 2 ≤ G.degree u₁) (hdeg2 : 2 ≤ G.degree u₂) (hdeg3 : 2 ≤ G.degree u₃)
    (hm12 : m ∈ (hT.uniquePath u₁ u₂).support)
    (hm13 : m ∈ (hT.uniquePath u₁ u₃).support)
    (hm23 : m ∈ (hT.uniquePath u₂ u₃).support)
    (hm_dist : G.dist m u₂ ≤ 1) :
    (∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ 7 + a + b + c = Fintype.card V ∧
      Nonempty (G ≃g gammaThreePathTree a b c)) ∨
    (∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 6 + a + b + c = Fintype.card V ∧
      Nonempty (G ≃g gammaThreeStarTree a b c)) := by
  have hu12 : u₁ ≠ u₂ := fun h ↦ by subst h; simp at h12
  have hu13 : u₁ ≠ u₃ := fun h ↦ by subst h; simp at h13
  have hu23 : u₂ ≠ u₃ := fun h ↦ by subst h; simp at h23
  have hd12 := hT.dist_add_dist_eq_of_mem_uniquePath_support hm12
  have hd13 := hT.dist_add_dist_eq_of_mem_uniquePath_support hm13
  have hd23 := hT.dist_add_dist_eq_of_mem_uniquePath_support hm23
  let S : Set V := {z | z ∈ (hT.uniquePath u₁ u₂).support ∨
    z ∈ (hT.uniquePath u₂ u₃).support ∨ z ∈ (hT.uniquePath u₁ u₃).support}
  have hSu : u₁ ∈ S ∧ u₂ ∈ S ∧ u₃ ∈ S :=
    ⟨Or.inl (Walk.start_mem_support _), Or.inl (Walk.end_mem_support _),
      Or.inr (Or.inl (Walk.end_mem_support _))⟩
  have hSp : (∀ z ∈ (hT.uniquePath u₁ u₂).support, z ∈ S) ∧
      (∀ z ∈ (hT.uniquePath u₂ u₃).support, z ∈ S) ∧
      (∀ z ∈ (hT.uniquePath u₁ u₃).support, z ∈ S) :=
    ⟨fun _ h ↦ Or.inl h, fun _ h ↦ Or.inr (Or.inl h), fun _ h ↦ Or.inr (Or.inr h)⟩
  have hleaf_S := fun {w : V} (hw : w ∉ S) ↦
    leaf_behavior_outside_spine hT h12 h13 h23 hdom S hSu hSp hw
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm_dist with hm0 | hm1
  · left
    have hmu2 : m = u₂ := hT.connected.dist_eq_zero_iff.mp hm0
    have hdu23_eq : G.dist m u₃ = G.dist u₂ u₃ := by rw [hmu2]
    have hdu12_3 : G.dist u₁ m = 3 := by
      by_contra hne
      have hmu1_ge4 : 4 ≤ G.dist m u₁ := by
        rw [SimpleGraph.dist_comm, hmu2]; omega
      let x := (hT.uniquePath m u₁).getVert 2
      have hx_mem : x ∈ (hT.uniquePath m u₁).support := Walk.getVert_mem_support _ 2
      have hdxm : G.dist m x = 2 := (dist_uniquePath_getVert hT m u₁ (by omega)).1
      have hdx1 : G.dist x u₁ = G.dist m u₁ - 2 :=
        (dist_uniquePath_getVert hT m u₁ (by omega)).2
      have hdx3 : G.dist x u₃ = G.dist x m + G.dist m u₃ :=
        dist_eq_add_of_mem_uniquePath_leg hT hm13 hx_mem
      have hx_notD : x ∉ ({u₁, u₂, u₃} : Set V) := by
        rintro (hx1 | hx2 | hx3)
        · rw [hx1, G.dist_self] at hdx1; omega
        · rw [hx2, ← hmu2, G.dist_self] at hdxm; omega
        · rw [hx3, G.dist_self] at hdx3; omega
      obtain ⟨d, hdD, hxd⟩ := hdom x hx_notD
      have hdist_dx : G.dist x d = 1 := dist_eq_one_iff_adj.mpr hxd
      rcases hdD with hd1' | hd2' | hd3'
      · rw [hd1'] at hdist_dx; omega
      · rw [hd2', ← hmu2, SimpleGraph.dist_comm] at hdist_dx; omega
      · rw [hd3'] at hdist_dx; rw [SimpleGraph.dist_comm (u := x) (v := m)] at hdx3
        rw [hmu2] at hdx3; omega
    have hdu23_3 : G.dist m u₃ = 3 := by
      by_contra hne
      have hge4 : 4 ≤ G.dist m u₃ := by rw [hdu23_eq] at hne ⊢; omega
      let x := (hT.uniquePath m u₃).getVert 2
      have hx_mem : x ∈ (hT.uniquePath m u₃).support := Walk.getVert_mem_support _ 2
      have hdxm : G.dist m x = 2 := (dist_uniquePath_getVert hT m u₃ (by omega)).1
      have hdx3 : G.dist x u₃ = G.dist m u₃ - 2 := (dist_uniquePath_getVert hT m u₃ (by omega)).2
      have hdx1 : G.dist x u₁ = G.dist x m + G.dist m u₁ :=
        dist_eq_add_of_mem_uniquePath_leg hT
          (by rw [← hT.uniquePath_reverse, Walk.support_reverse, List.mem_reverse]; exact hm13)
          hx_mem
      have hx_notD : x ∉ ({u₁, u₂, u₃} : Set V) := by
        rintro (hx1 | hx2 | hx3)
        · rw [hx1, G.dist_self] at hdx1; omega
        · rw [hx2, ← hmu2, G.dist_self] at hdxm; omega
        · rw [hx3, G.dist_self] at hdx3; omega
      obtain ⟨d, hdD, hxd⟩ := hdom x hx_notD
      have hdist_dx : G.dist x d = 1 := dist_eq_one_iff_adj.mpr hxd
      rcases hdD with hd1' | hd2' | hd3'
      · rw [hd1'] at hdist_dx; rw [SimpleGraph.dist_comm (u := x) (v := m)] at hdx1; omega
      · rw [hd2', ← hmu2, SimpleGraph.dist_comm] at hdist_dx; omega
      · rw [hd3'] at hdist_dx; omega
    have hdu13_6 : G.dist u₁ u₃ = 6 := by omega
    let p := hT.uniquePath u₁ u₃
    have hp_len : p.length = 6 := by rw [hT.uniquePath_length_eq_dist, hdu13_6]
    let s : Fin 7 → V := fun i ↦ p.getVert i.val
    have hs_inj : Function.Injective s := fun i j hij ↦ Fin.ext
      (uniquePath_getVert_inj hT u₁ u₃ (by omega) (by omega) hij)
    have hs0 : s 0 = u₁ := Walk.getVert_zero p
    have hs6 : s 6 = u₃ := by
      change p.getVert 6 = u₃
      rw [← hp_len, p.getVert_length]
    have hs3 : s 3 = u₂ := by
      dsimp only [s]
      change (hT.uniquePath u₁ u₃).getVert 3 = u₂
      obtain ⟨k, hgk, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hm13
      have hdk := (dist_uniquePath_getVert hT u₁ u₃ (k := k)
        (by rw [← hT.uniquePath_length_eq_dist]; exact hk)).1
      rw [hgk, hdu12_3] at hdk
      have hk3 : k = 3 := hdk.symm
      rw [← hk3, hgk, hmu2]
    let hs_hom : pathGraph 7 →g G :=
      { toFun := s
        map_rel' := fun {i j} hij ↦ by
          rw [pathGraph_adj] at hij
          rcases hij with h | h
          · change G.Adj (p.getVert i.val) (p.getVert j.val)
            rw [← h]; exact p.adj_getVert_succ (i := i.val) (by omega)
          · change G.Adj (p.getVert i.val) (p.getVert j.val)
            rw [← h]; exact (p.adj_getVert_succ (i := j.val) (by omega)).symm }
    have hs_adj : ∀ i j : Fin 7, G.Adj (s i) (s j) ↔ (pathGraph 7).Adj i j :=
      adj_iff_of_inj_hom_to_tree (connected_pathGraph.mpr (by omega)) hT hs_hom
        (fun _ _ h ↦ hs_inj h)
    have hS_sub : S ⊆ Set.range s := by
      intro z hz
      have hmem13 : z ∈ p.support := by
        rcases hz with hz | hz | hz
        · have hz1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hz
          have htr := hT.connected.dist_triangle (u := z) (v := u₂) (w := u₃)
          have htr2 := hT.connected.dist_triangle (u := u₁) (v := z) (w := u₃)
          rw [← hmu2] at hz1 htr
          exact (hT.isAncestor_iff_dist_add_dist_eq).mpr (by omega)
        · have hz2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hz
          have htr := hT.connected.dist_triangle (u := u₁) (v := u₂) (w := z)
          have htr2 := hT.connected.dist_triangle (u := u₁) (v := z) (w := u₃)
          rw [← hmu2] at hz2 htr
          exact (hT.isAncestor_iff_dist_add_dist_eq).mpr (by omega)
        · exact hz
      obtain ⟨k, hgk, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hmem13
      exact ⟨⟨k, by omega⟩, hgk⟩
    have hPath_adj : ∀ (a b c : ℕ) (x y : Fin 7 ⊕ Fin a ⊕ Fin b ⊕ Fin c),
        (gammaThreePathTree a b c).Adj x y ↔ threeLeafAdj (pathGraph 7) 0 3 6 a b c x y :=
      fun a b c x y ↦ by
        rw [gammaThreePathTree_adj]
        rcases x with _ | (_ | (_ | _)) <;> rcases y with _ | (_ | (_ | _)) <;> rfl
    obtain ⟨a, b, c, hcard, φ, hφ1, _, hφ3⟩ := build_three_leaf_iso (pathGraph 7) hu12 hu13 hu23
      0 3 6 hs_inj hs0 hs3 hs6 hs_adj gammaThreePathTree hPath_adj
      (fun w hw ↦ hleaf_S fun h ↦ hw (hS_sub h))
    exact ⟨a, b, c, one_le_of_two_le_degree_gammaThreePath_left φ hφ1 hdeg1,
      one_le_of_two_le_degree_gammaThreePath_right φ hφ3 hdeg3, hcard, ⟨φ⟩⟩
  · right
    have hmu2_1 : G.dist u₂ m = 1 := by rw [SimpleGraph.dist_comm]; exact hm1
    have hdm1_2 : G.dist m u₁ = 2 := by
      by_contra hne
      have hge3 : 3 ≤ G.dist m u₁ := by
        rw [SimpleGraph.dist_comm (u := u₁) (v := m)] at hd12; omega
      let x := (hT.uniquePath m u₁).getVert 1
      have hx_mem : x ∈ (hT.uniquePath m u₁).support := Walk.getVert_mem_support _ 1
      have hdxm : G.dist m x = 1 := (dist_uniquePath_getVert hT m u₁ (by omega)).1
      have hdx1 : G.dist x u₁ = G.dist m u₁ - 1 := (dist_uniquePath_getVert hT m u₁ (by omega)).2
      have hdx2 : G.dist x u₂ = G.dist x m + G.dist m u₂ :=
        dist_eq_add_of_mem_uniquePath_leg hT hm12 hx_mem
      have hdx3 : G.dist x u₃ = G.dist x m + G.dist m u₃ :=
        dist_eq_add_of_mem_uniquePath_leg hT hm13 hx_mem
      have hx_notD : x ∉ ({u₁, u₂, u₃} : Set V) := by
        rintro (hx1 | hx2 | hx3)
        · rw [hx1, G.dist_self] at hdx1; omega
        · rw [hx2, G.dist_self] at hdx2; omega
        · rw [hx3, G.dist_self] at hdx3; omega
      obtain ⟨d, hdD, hxd⟩ := hdom x hx_notD
      have hdist_dx : G.dist x d = 1 := dist_eq_one_iff_adj.mpr hxd
      rcases hdD with hd1' | hd2' | hd3'
      · rw [hd1'] at hdist_dx; omega
      · rw [hd2'] at hdist_dx; rw [SimpleGraph.dist_comm (u := x) (v := m)] at hdx2; omega
      · rw [hd3'] at hdist_dx; rw [SimpleGraph.dist_comm (u := x) (v := m)] at hdx3; omega
    have hdm3_2 : G.dist m u₃ = 2 := by
      by_contra hne
      have hge3 : 3 ≤ G.dist m u₃ := by
        rw [SimpleGraph.dist_comm (u := u₂) (v := m)] at hd23; omega
      let x := (hT.uniquePath m u₃).getVert 1
      have hx_mem : x ∈ (hT.uniquePath m u₃).support := Walk.getVert_mem_support _ 1
      have hdxm : G.dist m x = 1 := (dist_uniquePath_getVert hT m u₃ (by omega)).1
      have hdx3 : G.dist x u₃ = G.dist m u₃ - 1 := (dist_uniquePath_getVert hT m u₃ (by omega)).2
      have hdx1 : G.dist x u₁ = G.dist x m + G.dist m u₁ :=
        dist_eq_add_of_mem_uniquePath_leg hT
          (by rw [← hT.uniquePath_reverse, Walk.support_reverse, List.mem_reverse]; exact hm13)
          hx_mem
      have hdx2 : G.dist x u₂ = G.dist x m + G.dist m u₂ :=
        dist_eq_add_of_mem_uniquePath_leg hT
          (by rw [← hT.uniquePath_reverse, Walk.support_reverse, List.mem_reverse]; exact hm23)
          hx_mem
      have hx_notD : x ∉ ({u₁, u₂, u₃} : Set V) := by
        rintro (hx1 | hx2 | hx3)
        · rw [hx1, G.dist_self] at hdx1; omega
        · rw [hx2, G.dist_self] at hdx2; omega
        · rw [hx3, G.dist_self] at hdx3; omega
      obtain ⟨d, hdD, hxd⟩ := hdom x hx_notD
      have hdist_dx : G.dist x d = 1 := dist_eq_one_iff_adj.mpr hxd
      rcases hdD with hd1' | hd2' | hd3'
      · rw [hd1'] at hdist_dx; rw [SimpleGraph.dist_comm (u := x) (v := m)] at hdx1; omega
      · rw [hd2'] at hdist_dx; rw [SimpleGraph.dist_comm (u := x) (v := m)] at hdx2; omega
      · rw [hd3'] at hdist_dx; omega
    let p₁ := hT.uniquePath m u₁
    let p₃ := hT.uniquePath m u₃
    let p₂ := hT.uniquePath m u₂
    have hp1_len : p₁.length = 2 := by rw [hT.uniquePath_length_eq_dist, hdm1_2]
    have hp3_len : p₃.length = 2 := by rw [hT.uniquePath_length_eq_dist, hdm3_2]
    have hp2_len : p₂.length = 1 := by rw [hT.uniquePath_length_eq_dist, hm1]
    let s : Fin 6 → V := fun
      | 0 => u₁
      | 1 => p₁.getVert 1
      | 2 => m
      | 3 => p₃.getVert 1
      | 4 => u₃
      | 5 => u₂
    let starDist : Fin 6 → ℕ
      | 0 => 2
      | 1 => 1
      | 2 => 0
      | 3 => 1
      | 4 => 2
      | 5 => 1
    have hs_dist : ∀ i : Fin 6, G.dist m (s i) = starDist i := fun i ↦ by
      fin_cases i
      · exact hdm1_2
      · exact (dist_uniquePath_getVert hT m u₁ (by omega)).1
      · exact G.dist_self
      · exact (dist_uniquePath_getVert hT m u₃ (by omega)).1
      · exact hdm3_2
      · exact hm1
    have hp1_s0 : s 0 ∈ p₁.support := by simp [s]
    have hp1_s1 : s 1 ∈ p₁.support := p₁.getVert_mem_support 1
    have hp3_s3 : s 3 ∈ p₃.support := p₃.getVert_mem_support 1
    have hp3_s4 : s 4 ∈ p₃.support := by simp [s]
    have hp2_s5 : s 5 ∈ p₂.support := by simp [s]
    have hs_m_ne : s 0 ≠ m ∧ s 1 ≠ m ∧ s 3 ≠ m ∧ s 4 ≠ m ∧ s 5 ≠ m := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
        [have := hs_dist 0; have := hs_dist 1; have := hs_dist 3;
          have := hs_dist 4; have := hs_dist 5] <;>
        · rw [h, G.dist_self] at this; simp [starDist] at this
    have hs04 : s 0 ≠ s 4 := fun h ↦
      hs_m_ne.1 (uniquePath_supports_inter_eq hT hm13 hp1_s0 (h ▸ hp3_s4))
    have hs13 : s 1 ≠ s 3 := fun h ↦
      hs_m_ne.2.1 (uniquePath_supports_inter_eq hT hm13 hp1_s1 (h ▸ hp3_s3))
    have hs15 : s 1 ≠ s 5 := fun h ↦
      hs_m_ne.2.1 (uniquePath_supports_inter_eq hT hm12 hp1_s1 (h ▸ hp2_s5))
    have hs35 : s 3 ≠ s 5 := fun h ↦
      hs_m_ne.2.2.2.2 (uniquePath_supports_inter_eq hT hm23 hp2_s5 (h ▸ hp3_s3))
    have hs_inj : Function.Injective s := fun i j hij ↦ by
      have hd : starDist i = starDist j := by
        rw [← hs_dist i, ← hs_dist j, hij]
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd hij hs04
        | exact absurd hij.symm hs04
        | exact absurd hij hs13
        | exact absurd hij.symm hs13
        | exact absurd hij hs15
        | exact absurd hij.symm hs15
        | exact absurd hij hs35
        | exact absurd hij.symm hs35
        | (exfalso; simp [starDist] at hd)
    have h01 : G.Adj (s 1) (s 0) := by
      have h := p₁.adj_getVert_succ (i := 1) (by omega)
      have h2 : p₁.getVert 2 = u₁ := by simp [← hp1_len]
      simpa [s, h2] using h
    have h21 : G.Adj (s 2) (s 1) := by
      have h := p₁.adj_getVert_succ (i := 0) (by omega)
      simpa [s, Walk.getVert_zero] using h
    have h23' : G.Adj (s 2) (s 3) := by
      have h := p₃.adj_getVert_succ (i := 0) (by omega)
      simpa [s, Walk.getVert_zero] using h
    have h34 : G.Adj (s 3) (s 4) := by
      have h := p₃.adj_getVert_succ (i := 1) (by omega)
      have h2 : p₃.getVert 2 = u₃ := by simp [← hp3_len]
      simpa [s, h2] using h
    have h25 : G.Adj (s 2) (s 5) := dist_eq_one_iff_adj.mp hm1
    let hs_hom : starCore →g G :=
      { toFun := s
        map_rel' := fun {i j} hij ↦ by
          fin_cases i <;> fin_cases j <;> simp only [starCore] at hij <;>
            first
              | exact absurd hij (by decide)
              | exact h01 | exact h01.symm
              | exact h21 | exact h21.symm
              | exact h23' | exact h23'.symm
              | exact h34 | exact h34.symm
              | exact h25 | exact h25.symm }
    have hs_adj : ∀ i j : Fin 6, G.Adj (s i) (s j) ↔ starCore.Adj i j :=
      adj_iff_of_inj_hom_to_tree starCore_connected hT hs_hom (fun _ _ h ↦ hs_inj h)
    have hS_sub : S ⊆ Set.range s := by
      intro z hz
      have htri : z ∈ p₁.support ∨ z ∈ p₂.support ∨ z ∈ p₃.support := by
        rcases hz with hz | hz | hz
        · rcases mem_uniquePath_split_at_median hT hm12 hz with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rcases mem_uniquePath_split_at_median hT hm23 hz with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        · rcases mem_uniquePath_split_at_median hT hm13 hz with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
      rcases htri with hz1 | hz2 | hz3
      · obtain ⟨k, hgk, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hz1
        have hk2 : k ≤ 2 := by omega
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
        · exact ⟨2, by simpa [s, Walk.getVert_zero] using hgk⟩
        · exact ⟨1, hgk⟩
        · exact ⟨0, by simpa [s, ← hp1_len, p₁.getVert_length] using hgk⟩
      · obtain ⟨k, hgk, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hz2
        have hk1 : k ≤ 1 := by omega
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · exact ⟨2, by simpa [s, Walk.getVert_zero] using hgk⟩
        · exact ⟨5, by simpa [s, ← hp2_len, p₂.getVert_length] using hgk⟩
      · obtain ⟨k, hgk, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hz3
        have hk2 : k ≤ 2 := by omega
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
        · exact ⟨2, by simpa [s, Walk.getVert_zero] using hgk⟩
        · exact ⟨3, hgk⟩
        · exact ⟨4, by simpa [s, ← hp3_len, p₃.getVert_length] using hgk⟩
    have hStar_adj : ∀ (a b c : ℕ) (x y : Fin 6 ⊕ Fin a ⊕ Fin b ⊕ Fin c),
        (gammaThreeStarTree a b c).Adj x y ↔ threeLeafAdj starCore 0 5 4 a b c x y :=
      fun a b c x y ↦ by
        rw [gammaThreeStarTree_adj]
        rcases x with _ | (_ | (_ | _)) <;> rcases y with _ | (_ | (_ | _)) <;> rfl
    obtain ⟨a, b, c, hcard, φ, hφ1, hφ2, hφ3⟩ := build_three_leaf_iso starCore hu12 hu13 hu23
      0 5 4 hs_inj rfl rfl rfl hs_adj gammaThreeStarTree hStar_adj
      (fun w hw ↦ hleaf_S fun h ↦ hw (hS_sub h))
    exact ⟨a, b, c, one_le_of_two_le_degree_gammaThreeStar_left φ hφ1 hdeg1,
      one_le_of_two_le_degree_gammaThreeStar_mid φ hφ2 hdeg2,
      one_le_of_two_le_degree_gammaThreeStar_right φ hφ3 hdeg3, hcard, ⟨φ⟩⟩

/-- Classification of finite trees admitting a `3`-element dominating set `D` containing all
support vertices with pairwise distances `≥ 3`: every such tree `G` on `n` vertices is
isomorphic either to `gammaThreePathTree a b c` (`1 ≤ a, 1 ≤ c`, `a + b + c = n - 7`) or to
`gammaThreeStarTree a b c` (`1 ≤ a, 1 ≤ b, 1 ≤ c`, `a + b + c = n - 6`). -/
theorem isTree_three_dom_iso_gammaThreePathTree_or_gammaThreeStarTree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (hT : G.IsTree) (hcard : Fintype.card V = n) {D : Finset V}
    (hD : G.IsDominatingSet (D : Set V)) (hDcard : D.card = 3)
    (hsupp : ∀ u v : V, G.degree v = 1 → G.Adj u v → u ∈ D)
    (hdist : ∀ u ∈ D, ∀ v ∈ D, u ≠ v → 3 ≤ G.dist u v) :
    (∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ a + b + c = n - 7 ∧
      Nonempty (G ≃g gammaThreePathTree a b c)) ∨
    (∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ a + b + c = n - 6 ∧
      Nonempty (G ≃g gammaThreeStarTree a b c)) := by
  classical
  obtain ⟨v₁, v₂, v₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hDcard
  have h2card : 2 ≤ Fintype.card V := by
    have : ({v₁, v₂, v₃} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  have hdeg : ∀ d ∈ ({v₁, v₂, v₃} : Finset V), 2 ≤ G.degree d := fun d hd ↦ by
    have hd1 := hT.one_le_degree h2card d
    by_contra hlt
    have hdeq1 : G.degree d = 1 := by omega
    obtain ⟨u, hdu, _⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeq1
    have huD : u ∈ ({v₁, v₂, v₃} : Finset V) := hsupp u d hdeq1 hdu.symm
    have hd3 := hdist d hd u huD hdu.ne
    have hd1' : G.dist d u = 1 := dist_eq_one_iff_adj.mpr hdu
    omega
  have hd12 : 3 ≤ G.dist v₁ v₂ := hdist v₁ (by simp) v₂ (by simp) h12
  have hd13 : 3 ≤ G.dist v₁ v₃ := hdist v₁ (by simp) v₃ (by simp) h13
  have hd23 : 3 ≤ G.dist v₂ v₃ := hdist v₂ (by simp) v₃ (by simp) h23
  have hdeg1 : 2 ≤ G.degree v₁ := hdeg v₁ (by simp)
  have hdeg2 : 2 ≤ G.degree v₂ := hdeg v₂ (by simp)
  have hdeg3 : 2 ≤ G.degree v₃ := hdeg v₃ (by simp)
  let m := hT.median v₁ v₂ v₃
  have hm12 : m ∈ (hT.uniquePath v₁ v₂).support := hT.median_mem_uniquePath_left v₁ v₂ v₃
  have hm23 : m ∈ (hT.uniquePath v₂ v₃).support := hT.median_mem_uniquePath_mid v₁ v₂ v₃
  have hm13 : m ∈ (hT.uniquePath v₁ v₃).support := hT.median_mem_uniquePath_right v₁ v₂ v₃
  have hdom_coe : G.IsDominatingSet ({v₁, v₂, v₃} : Set V) := by simpa using hD
  have hm_near : G.dist m v₁ ≤ 1 ∨ G.dist m v₂ ≤ 1 ∨ G.dist m v₃ ≤ 1 := by
    by_cases hmD : m ∈ ({v₁, v₂, v₃} : Set V)
    · rcases hmD with hm1 | hm2 | hm3
      · exact Or.inl (by rw [hm1, G.dist_self]; omega)
      · exact Or.inr (Or.inl (by rw [hm2, G.dist_self]; omega))
      · exact Or.inr (Or.inr (by rw [hm3, G.dist_self]; omega))
    · obtain ⟨d, hdD, hmd⟩ := hdom_coe m hmD
      have h1 : G.dist m d = 1 := dist_eq_one_iff_adj.mpr hmd
      rcases hdD with hd1' | hd2' | hd3'
      · exact Or.inl (by rw [← hd1']; exact h1.le)
      · exact Or.inr (Or.inl (by rw [← hd2']; exact h1.le))
      · exact Or.inr (Or.inr (by rw [← hd3']; exact h1.le))
  have hrev : ∀ {x y : V}, m ∈ (hT.uniquePath x y).support →
      m ∈ (hT.uniquePath y x).support := by
    intro x y h
    rw [← hT.uniquePath_reverse x y, Walk.support_reverse, List.mem_reverse]
    exact h
  have hmain : ((∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ 7 + a + b + c = Fintype.card V ∧
        Nonempty (G ≃g gammaThreePathTree a b c)) ∨
      (∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 6 + a + b + c = Fintype.card V ∧
        Nonempty (G ≃g gammaThreeStarTree a b c))) := by
    rcases hm_near with h1 | h2 | h3
    · have hset : ({v₂, v₁, v₃} : Set V) = ({v₁, v₂, v₃} : Set V) := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      exact tree_structure_of_median_dist_le_one hT
        (by rw [SimpleGraph.dist_comm]; exact hd12) hd23 hd13
        (hset ▸ hdom_coe) hdeg2 hdeg1 hdeg3 (hrev hm12) hm23 hm13 h1
    · exact tree_structure_of_median_dist_le_one hT hd12 hd13 hd23
        hdom_coe hdeg1 hdeg2 hdeg3 hm12 hm13 hm23 h2
    · have hset : ({v₁, v₃, v₂} : Set V) = ({v₁, v₂, v₃} : Set V) := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      exact tree_structure_of_median_dist_le_one hT
        hd13 hd12 (by rw [SimpleGraph.dist_comm]; exact hd23)
        (hset ▸ hdom_coe) hdeg1 hdeg3 hdeg2 hm13 hm12 (hrev hm23) h3
  rcases hmain with ⟨a, b, c, ha, hc, hc_eq, e⟩ | ⟨a, b, c, ha, hb, hc, hc_eq, e⟩
  · exact Or.inl ⟨a, b, c, ha, hc, by omega, e⟩
  · exact Or.inr ⟨a, b, c, ha, hb, hc, by omega, e⟩

end TreeClassification

/-! ### 2. Lemma 4.1 (`lemform`) and Lemma 4.2 (Symmetric Reduction) -/

section Lemma41And42

/-- Path-center reduction: every spectral minimizer `G` in $\mathbb{G}_{n,3}$ with `11 ≤ n` is
isomorphic to `gammaThreePathTree a b c` for some `1 ≤ a`, `1 ≤ c`, and `a + b + c = n - 7`. -/
theorem exists_iso_gammaThreePathTree_of_isDominationSpectralMinimizer
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (hn : 11 ≤ n) (hmin : IsDominationSpectralMinimizer G n 3) :
    ∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ a + b + c = n - 7 ∧
      Nonempty (G ≃g gammaThreePathTree a b c) := by
  have hT := isTree_of_isDominationSpectralMinimizer hmin
  obtain ⟨D, hD, hDcard, hsupp, hdist⟩ :=
    exists_minDominatingSet_three_le_dist_of_isDominationSpectralMinimizer
      hmin (by omega) (by omega)
  rcases isTree_three_dom_iso_gammaThreePathTree_or_gammaThreeStarTree
      hT hmin.1.2.1 hD hDcard hsupp hdist with
    hpath | ⟨a, b, c, ha, hb, hc, hsum, ⟨e⟩⟩
  · exact hpath
  · exfalso
    have hcard_eq : 6 + a + b + c = n := by
      have := (Fintype.card_congr e.toEquiv).symm.trans hmin.1.2.1
      rwa [card_gammaThreeStarTree] at this
    have h_in : InDominationClass (gammaThreePathTree a (b - 1) c) n 3 := by
      have h := inDominationClass_gammaThreePathTree (b := b - 1) ha hc
      rwa [show 7 + a + (b - 1) + c = n by omega] at h
    have hle := adjSpectralRadius_le_of_isDominationSpectralMinimizer hmin h_in
    have hlt := adjSpectralRadius_gammaThreePathTree_lt_gammaThreeStarTree (a := a) (c := c) hb
    rw [e.adjSpectralRadius_eq] at hle
    linarith

/-- Symmetric path-center reduction: every spectral minimizer `G` in $\mathbb{G}_{n,3}$ with
`11 ≤ n` is isomorphic to `gammaThreePathTree a (n - 2 * a - 7) a` for some `1 ≤ a` with
`2 * a + 7 ≤ n`. -/
theorem exists_iso_gammaThreePathTree_symm_of_isDominationSpectralMinimizer
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (hn : 11 ≤ n) (hmin : IsDominationSpectralMinimizer G n 3) :
    ∃ a : ℕ, 1 ≤ a ∧ 2 * a + 7 ≤ n ∧
      Nonempty (G ≃g gammaThreePathTree a (n - 2 * a - 7) a) := by
  obtain ⟨a₀, b, c₀, ha₀, hc₀, hsum, ⟨e₀⟩⟩ :=
    exists_iso_gammaThreePathTree_of_isDominationSpectralMinimizer hn hmin
  have hmain : ∀ {a c : ℕ}, 1 ≤ a → 1 ≤ c → c ≤ a → a + b + c = n - 7 →
      (G ≃g gammaThreePathTree a b c) →
      ∃ a' : ℕ, 1 ≤ a' ∧ 2 * a' + 7 ≤ n ∧
        Nonempty (G ≃g gammaThreePathTree a' (n - 2 * a' - 7) a') := by
    intro a c ha hc hca hsum' e
    by_cases heq : c = a
    · have h2a : 2 * a + 7 ≤ n := by omega
      have hb_eq : b = n - 2 * a - 7 := by omega
      rw [heq, hb_eq] at e
      exact ⟨a, ha, h2a, ⟨e⟩⟩
    · by_cases h2 : c + 2 ≤ a
      · exfalso
        let s := a + c
        have hs_eq : a + c = s := rfl
        have hne : ¬ ((a = s / 2 ∧ c = (s + 1) / 2) ∨ (a = (s + 1) / 2 ∧ c = s / 2)) := by
          dsimp only [s]; omega
        have hlt := adjSpectralRadius_gammaThreePathTree_balanced_lt (b := b) hs_eq hne
        have h_in : InDominationClass (gammaThreePathTree (s / 2) b ((s + 1) / 2)) n 3 := by
          have h := inDominationClass_gammaThreePathTree (a := s / 2) (b := b) (c := (s + 1) / 2)
            (by dsimp only [s]; omega) (by dsimp only [s]; omega)
          rwa [show 7 + s / 2 + b + (s + 1) / 2 = n by dsimp only [s]; omega] at h
        have hle := adjSpectralRadius_le_of_isDominationSpectralMinimizer hmin h_in
        rw [e.adjSpectralRadius_eq] at hle
        linarith
      · exfalso
        have hca1 : c = a - 1 := by omega
        have ha2 : 2 ≤ a := by omega
        have h2a6 : 2 * a + 6 ≤ n := by omega
        have hb_eq : b = n - 2 * a - 6 := by omega
        have e' : G ≃g gammaThreePathTree a (n - 2 * a - 6) (a - 1) := by
          rw [← hca1, ← hb_eq]; exact e
        rcases exists_symm_adjSpectralRadius_lt_asymm hn ha2 h2a6 with ⟨h2a7, hlt⟩ | hlt
        · have h_in : InDominationClass (gammaThreePathTree a (n - 2 * a - 7) a) n 3 := by
            have h := inDominationClass_gammaThreePathTree (b := n - 2 * a - 7) ha ha
            rwa [show 7 + a + (n - 2 * a - 7) + a = n by omega] at h
          have hle := adjSpectralRadius_le_of_isDominationSpectralMinimizer hmin h_in
          rw [e'.adjSpectralRadius_eq] at hle
          linarith
        · have h_in : InDominationClass
              (gammaThreePathTree (a - 1) (n - 2 * a - 5) (a - 1)) n 3 := by
            have h := inDominationClass_gammaThreePathTree
              (a := a - 1) (b := n - 2 * a - 5) (c := a - 1) (by omega) (by omega)
            rwa [show 7 + (a - 1) + (n - 2 * a - 5) + (a - 1) = n by omega] at h
          have hle := adjSpectralRadius_le_of_isDominationSpectralMinimizer hmin h_in
          rw [e'.adjSpectralRadius_eq] at hle
          linarith
  rcases le_or_gt c₀ a₀ with hle | hgt
  · exact hmain ha₀ hc₀ hle hsum e₀
  · exact hmain hc₀ ha₀ hgt.le (by omega) (e₀.trans (gammaThreePathTreeSymmIso a₀ b c₀))

end Lemma41And42

/-! ### 3. Theorem 4.3: General Minimizer and Residue Classes Modulo 3 -/

section Theorem43

private def gammaThreePathTreeCongr {a a' b b' c c' : ℕ}
    (ha : a = a') (hb : b = b') (hc : c = c') :
    gammaThreePathTree a b c ≃g gammaThreePathTree a' b' c' := by
  subst ha hb hc
  exact Iso.refl

/-- For `11 ≤ n`, the canonical minimizer `gammaThreePathTree (gammaThreeMinA n)
(n - 2 * gammaThreeMinA n - 7) (gammaThreeMinA n)` belongs to $\mathbb{G}_{n, 3}$. -/
theorem inDominationClass_gammaThreeMin {n : ℕ} (hn : 11 ≤ n) :
    InDominationClass
      (gammaThreePathTree (gammaThreeMinA n) (n - 2 * gammaThreeMinA n - 7) (gammaThreeMinA n))
      n 3 := by
  have ha := one_le_gammaThreeMinA hn
  have hba := two_mul_gammaThreeMinA_add_seven_le hn
  have h := inDominationClass_gammaThreePathTree (b := n - 2 * gammaThreeMinA n - 7) ha ha
  rwa [show 7 + gammaThreeMinA n + (n - 2 * gammaThreeMinA n - 7) + gammaThreeMinA n = n by omega]
    at h

/-- Minimizer existence for `γ = 3`: for `11 ≤ n`,
`gammaThreePathTree (gammaThreeMinA n) (n - 2 * gammaThreeMinA n - 7) (gammaThreeMinA n)` is a
spectral minimizer in $\mathbb{G}_{n, 3}$. -/
theorem isDominationSpectralMinimizer_gammaThreeMin {n : ℕ} (hn : 11 ≤ n) :
    IsDominationSpectralMinimizer
      (gammaThreePathTree (gammaThreeMinA n) (n - 2 * gammaThreeMinA n - 7) (gammaThreeMinA n))
      n 3 := by
  classical
  have hM := inDominationClass_gammaThreeMin hn
  let e : (Fin 7 ⊕ Fin (gammaThreeMinA n) ⊕ Fin (n - 2 * gammaThreeMinA n - 7) ⊕
      Fin (gammaThreeMinA n)) ≃ Fin n := Fintype.equivFinOfCardEq hM.2.1
  let H₀ : SimpleGraph (Fin n) :=
    (gammaThreePathTree (gammaThreeMinA n) (n - 2 * gammaThreeMinA n - 7)
      (gammaThreeMinA n)).comap e.symm
  have hH₀ : InDominationClass H₀ n 3 :=
    (inDominationClass_iff_of_iso
      ⟨e, fun {x y} ↦ by simp only [H₀, comap_adj, Equiv.symm_apply_apply]⟩ n 3).mp hM
  obtain ⟨G₀, dG₀, hmin₀⟩ := exists_isDominationSpectralMinimizer_of_nonempty n 3 ⟨H₀, hH₀⟩
  obtain ⟨a, ha, hba, ⟨φ⟩⟩ :=
    exists_iso_gammaThreePathTree_symm_of_isDominationSpectralMinimizer hn hmin₀
  have hle_min : (gammaThreePathTree (gammaThreeMinA n) (n - 2 * gammaThreeMinA n - 7)
      (gammaThreeMinA n)).adjSpectralRadius ≤ G₀.adjSpectralRadius := by
    rw [φ.adjSpectralRadius_eq]
    exact adjSpectralRadius_gammaThreeMin_le hn ha hba
  have hge_min : G₀.adjSpectralRadius ≤
      (gammaThreePathTree (gammaThreeMinA n) (n - 2 * gammaThreeMinA n - 7)
        (gammaThreeMinA n)).adjSpectralRadius :=
    adjSpectralRadius_le_of_isDominationSpectralMinimizer hmin₀ hM
  have heq_min : (gammaThreePathTree (gammaThreeMinA n) (n - 2 * gammaThreeMinA n - 7)
      (gammaThreeMinA n)).adjSpectralRadius = G₀.adjSpectralRadius := le_antisymm hle_min hge_min
  refine (isDominationSpectralMinimizer_iff _ n 3).mpr ⟨hM, fun H _ hH ↦ ?_⟩
  rw [heq_min]
  exact adjSpectralRadius_le_of_isDominationSpectralMinimizer hmin₀ hH

/-- General spectral radius lower bound for `γ = 3`: for `11 ≤ n` and any
`InDominationClass G n 3`, the canonical tree `gammaThreePathTree (gammaThreeMinA n)
(n - 2 * gammaThreeMinA n - 7) (gammaThreeMinA n)` bounds `G.adjSpectralRadius` from below. -/
theorem adjSpectralRadius_gammaThreeMin_le_of_inDominationClass {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (hn : 11 ≤ n)
    (hG : InDominationClass G n 3) :
    (gammaThreePathTree (gammaThreeMinA n) (n - 2 * gammaThreeMinA n - 7)
      (gammaThreeMinA n)).adjSpectralRadius ≤ G.adjSpectralRadius :=
  adjSpectralRadius_le_of_isDominationSpectralMinimizer
    (isDominationSpectralMinimizer_gammaThreeMin hn) hG

/-- General equality characterization for `γ = 3`: for `11 ≤ n` and `InDominationClass G n 3`,
`G` attains the minimum adjacency spectral radius if and only if
`G ≃g gammaThreePathTree (gammaThreeMinA n) (n - 2 * gammaThreeMinA n - 7) (gammaThreeMinA n)`. -/
theorem adjSpectralRadius_eq_gammaThreeMin_iff_of_inDominationClass {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (hn : 11 ≤ n)
    (hG : InDominationClass G n 3) :
    G.adjSpectralRadius =
        (gammaThreePathTree (gammaThreeMinA n) (n - 2 * gammaThreeMinA n - 7)
          (gammaThreeMinA n)).adjSpectralRadius ↔
      Nonempty (G ≃g gammaThreePathTree (gammaThreeMinA n) (n - 2 * gammaThreeMinA n - 7)
        (gammaThreeMinA n)) := by
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ φ.adjSpectralRadius_eq⟩
  have hmin : IsDominationSpectralMinimizer G n 3 := by
    refine (isDominationSpectralMinimizer_iff G n 3).mpr ⟨hG, fun H _ hH ↦ ?_⟩
    rw [heq]
    exact adjSpectralRadius_gammaThreeMin_le_of_inDominationClass hn hH
  obtain ⟨a, ha, hba, ⟨φ⟩⟩ :=
    exists_iso_gammaThreePathTree_symm_of_isDominationSpectralMinimizer hn hmin
  by_cases ha_eq : a = gammaThreeMinA n
  · subst ha_eq
    exact ⟨φ⟩
  · exfalso
    have hlt := adjSpectralRadius_gammaThreeMin_lt hn ha hba ha_eq
    rw [← φ.adjSpectralRadius_eq, heq] at hlt
    exact lt_irrefl _ hlt

/-- Full minimizer characterization for `γ = 3`: for `11 ≤ n`, a graph `G` is a spectral
minimizer in $\mathbb{G}_{n, 3}$ if and only if `InDominationClass G n 3` and
`G ≃g gammaThreePathTree (gammaThreeMinA n) (n - 2 * gammaThreeMinA n - 7) (gammaThreeMinA n)`. -/
theorem isDominationSpectralMinimizer_gamma_three_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (hn : 11 ≤ n) :
    IsDominationSpectralMinimizer G n 3 ↔
      InDominationClass G n 3 ∧
        Nonempty (G ≃g gammaThreePathTree (gammaThreeMinA n) (n - 2 * gammaThreeMinA n - 7)
          (gammaThreeMinA n)) := by
  refine ⟨fun hmin ↦ ?_, fun ⟨_, ⟨φ⟩⟩ ↦ ?_⟩
  · have hG := hmin.1
    have hM := inDominationClass_gammaThreeMin hn
    have heq : G.adjSpectralRadius =
        (gammaThreePathTree (gammaThreeMinA n) (n - 2 * gammaThreeMinA n - 7)
          (gammaThreeMinA n)).adjSpectralRadius :=
      le_antisymm (adjSpectralRadius_le_of_isDominationSpectralMinimizer hmin hM)
        (adjSpectralRadius_gammaThreeMin_le_of_inDominationClass hn hG)
    exact ⟨hG, (adjSpectralRadius_eq_gammaThreeMin_iff_of_inDominationClass hn hG).mp heq⟩
  · exact (isDominationSpectralMinimizer_iff_of_iso φ n 3).mpr
      (isDominationSpectralMinimizer_gammaThreeMin hn)

private def modZeroCongr {m : ℕ} (hm : 4 ≤ m) :
    gammaThreePathTree (gammaThreeMinA (3 * m)) (3 * m - 2 * gammaThreeMinA (3 * m) - 7)
      (gammaThreeMinA (3 * m)) ≃g gammaThreePathTree (m - 2) (m - 3) (m - 2) := by
  have ha : gammaThreeMinA (3 * m) = m - 2 := by
    simp [gammaThreeMinA_apply, Nat.mul_mod_right, Nat.mul_div_right _ (by omega : 0 < 3)]
  have hb : 3 * m - 2 * gammaThreeMinA (3 * m) - 7 = m - 3 := by rw [ha]; omega
  exact gammaThreePathTreeCongr ha hb ha

private def modOneCongr {m : ℕ} (hm : 4 ≤ m) :
    gammaThreePathTree (gammaThreeMinA (3 * m + 1)) (3 * m + 1 - 2 * gammaThreeMinA (3 * m + 1) - 7)
      (gammaThreeMinA (3 * m + 1)) ≃g gammaThreePathTree (m - 1) (m - 4) (m - 1) := by
  have ha : gammaThreeMinA (3 * m + 1) = m - 1 := by
    have hmod : (3 * m + 1) % 3 = 1 := by omega
    have hdiv : (3 * m + 1) / 3 = m := by omega
    simp [gammaThreeMinA_apply, hmod, hdiv]
  have hb : 3 * m + 1 - 2 * gammaThreeMinA (3 * m + 1) - 7 = m - 4 := by rw [ha]; omega
  exact gammaThreePathTreeCongr ha hb ha

private def modTwoCongr {m : ℕ} (hm : 3 ≤ m) :
    gammaThreePathTree (gammaThreeMinA (3 * m + 2)) (3 * m + 2 - 2 * gammaThreeMinA (3 * m + 2) - 7)
      (gammaThreeMinA (3 * m + 2)) ≃g gammaThreePathTree (m - 1) (m - 3) (m - 1) := by
  have ha : gammaThreeMinA (3 * m + 2) = m - 1 := by
    have hmod : (3 * m + 2) % 3 = 2 := by omega
    have hdiv : (3 * m + 2) / 3 = m := by omega
    simp [gammaThreeMinA_apply, hmod, hdiv]
  have hb : 3 * m + 2 - 2 * gammaThreeMinA (3 * m + 2) - 7 = m - 3 := by rw [ha]; omega
  exact gammaThreePathTreeCongr ha hb ha

/-- Lower bound in the residue class `n = 3 * m` (`4 ≤ m`): for any `G ∈ 𝔾_{3 * m, 3}`,
`(gammaThreePathTree (m - 2) (m - 3) (m - 2)).adjSpectralRadius ≤ G.adjSpectralRadius`. -/
theorem adjSpectralRadius_gammaThree_mod_zero_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} (hm : 4 ≤ m) (hG : InDominationClass G (3 * m) 3) :
    (gammaThreePathTree (m - 2) (m - 3) (m - 2)).adjSpectralRadius ≤ G.adjSpectralRadius := by
  rw [← (modZeroCongr hm).adjSpectralRadius_eq]
  exact adjSpectralRadius_gammaThreeMin_le_of_inDominationClass (by omega) hG

/-- Equality characterization in the residue class `n = 3 * m` (`4 ≤ m`): for
`G ∈ 𝔾_{3 * m, 3}`, `G.adjSpectralRadius = (gammaThreePathTree (m - 2) (m - 3)
(m - 2)).adjSpectralRadius` if and only if `G ≃g gammaThreePathTree (m - 2) (m - 3) (m - 2)`. -/
theorem adjSpectralRadius_gammaThree_mod_zero_eq_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} (hm : 4 ≤ m) (hG : InDominationClass G (3 * m) 3) :
    G.adjSpectralRadius = (gammaThreePathTree (m - 2) (m - 3) (m - 2)).adjSpectralRadius ↔
      Nonempty (G ≃g gammaThreePathTree (m - 2) (m - 3) (m - 2)) := by
  let c := modZeroCongr hm
  rw [← c.adjSpectralRadius_eq, adjSpectralRadius_eq_gammaThreeMin_iff_of_inDominationClass
    (by omega) hG]
  exact ⟨fun ⟨φ⟩ ↦ ⟨φ.trans c⟩, fun ⟨ψ⟩ ↦ ⟨ψ.trans c.symm⟩⟩

/-- Lower bound in the residue class `n = 3 * m + 1` (`4 ≤ m`): for any
`G ∈ 𝔾_{3 * m + 1, 3}`, `(gammaThreePathTree (m - 1) (m - 4) (m - 1)).adjSpectralRadius ≤
G.adjSpectralRadius`. -/
theorem adjSpectralRadius_gammaThree_mod_one_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} (hm : 4 ≤ m) (hG : InDominationClass G (3 * m + 1) 3) :
    (gammaThreePathTree (m - 1) (m - 4) (m - 1)).adjSpectralRadius ≤ G.adjSpectralRadius := by
  rw [← (modOneCongr hm).adjSpectralRadius_eq]
  exact adjSpectralRadius_gammaThreeMin_le_of_inDominationClass (by omega) hG

/-- Equality characterization in the residue class `n = 3 * m + 1` (`4 ≤ m`): for
`G ∈ 𝔾_{3 * m + 1, 3}`, `G.adjSpectralRadius = (gammaThreePathTree (m - 1) (m - 4)
(m - 1)).adjSpectralRadius` if and only if `G ≃g gammaThreePathTree (m - 1) (m - 4) (m - 1)`. -/
theorem adjSpectralRadius_gammaThree_mod_one_eq_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} (hm : 4 ≤ m) (hG : InDominationClass G (3 * m + 1) 3) :
    G.adjSpectralRadius = (gammaThreePathTree (m - 1) (m - 4) (m - 1)).adjSpectralRadius ↔
      Nonempty (G ≃g gammaThreePathTree (m - 1) (m - 4) (m - 1)) := by
  let c := modOneCongr hm
  rw [← c.adjSpectralRadius_eq, adjSpectralRadius_eq_gammaThreeMin_iff_of_inDominationClass
    (by omega) hG]
  exact ⟨fun ⟨φ⟩ ↦ ⟨φ.trans c⟩, fun ⟨ψ⟩ ↦ ⟨ψ.trans c.symm⟩⟩

/-- Lower bound in the residue class `n = 3 * m + 2` (`3 ≤ m`): for any
`G ∈ 𝔾_{3 * m + 2, 3}`, `(gammaThreePathTree (m - 1) (m - 3) (m - 1)).adjSpectralRadius ≤
G.adjSpectralRadius`. -/
theorem adjSpectralRadius_gammaThree_mod_two_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} (hm : 3 ≤ m) (hG : InDominationClass G (3 * m + 2) 3) :
    (gammaThreePathTree (m - 1) (m - 3) (m - 1)).adjSpectralRadius ≤ G.adjSpectralRadius := by
  rw [← (modTwoCongr hm).adjSpectralRadius_eq]
  exact adjSpectralRadius_gammaThreeMin_le_of_inDominationClass (by omega) hG

/-- Equality characterization in the residue class `n = 3 * m + 2` (`3 ≤ m`): for
`G ∈ 𝔾_{3 * m + 2, 3}`, `G.adjSpectralRadius = (gammaThreePathTree (m - 1) (m - 3)
(m - 1)).adjSpectralRadius` if and only if `G ≃g gammaThreePathTree (m - 1) (m - 3) (m - 1)`. -/
theorem adjSpectralRadius_gammaThree_mod_two_eq_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} (hm : 3 ≤ m) (hG : InDominationClass G (3 * m + 2) 3) :
    G.adjSpectralRadius = (gammaThreePathTree (m - 1) (m - 3) (m - 1)).adjSpectralRadius ↔
      Nonempty (G ≃g gammaThreePathTree (m - 1) (m - 3) (m - 1)) := by
  let c := modTwoCongr hm
  rw [← c.adjSpectralRadius_eq, adjSpectralRadius_eq_gammaThreeMin_iff_of_inDominationClass
    (by omega) hG]
  exact ⟨fun ⟨φ⟩ ↦ ⟨φ.trans c⟩, fun ⟨ψ⟩ ↦ ⟨ψ.trans c.symm⟩⟩

/-- Joint non-vacuity witnesses for the `γ = 3` spectral minimizer across all three residue classes
modulo `3` at `n = 11` (`3 * 3 + 2`), `n = 12` (`3 * 4`), and `n = 13` (`3 * 4 + 1`). -/
theorem exists_witness_gammaThree_minimizers :
    IsDominationSpectralMinimizer (gammaThreePathTree 2 0 2) 11 3 ∧
      IsDominationSpectralMinimizer (gammaThreePathTree 2 1 2) 12 3 ∧
      IsDominationSpectralMinimizer (gammaThreePathTree 3 0 3) 13 3 := by
  have h11 : IsDominationSpectralMinimizer (gammaThreePathTree 2 0 2) 11 3 := by
    have h := isDominationSpectralMinimizer_gammaThreeMin (n := 11) (by decide)
    exact (isDominationSpectralMinimizer_iff_of_iso (modTwoCongr (m := 3) (by decide)) 11 3).mp h
  have h12 : IsDominationSpectralMinimizer (gammaThreePathTree 2 1 2) 12 3 := by
    have h := isDominationSpectralMinimizer_gammaThreeMin (n := 12) (by decide)
    exact (isDominationSpectralMinimizer_iff_of_iso (modZeroCongr (m := 4) (by decide)) 12 3).mp h
  have h13 : IsDominationSpectralMinimizer (gammaThreePathTree 3 0 3) 13 3 := by
    have h := isDominationSpectralMinimizer_gammaThreeMin (n := 13) (by decide)
    exact (isDominationSpectralMinimizer_iff_of_iso (modOneCongr (m := 4) (by decide)) 13 3).mp h
  exact ⟨h11, h12, h13⟩

end Theorem43

end Papers.arxiv_2212_01017
