module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neethu P. K., Ullas Chandran S. V.,
   Julliano R. Nascimento, "On the monophonic convexity in complementary prisms",
   arXiv:2208.10215 (v1), https://arxiv.org/abs/2208.10215. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10215.Preliminaries
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Monophonic Number of Complementary Prisms

This module formalizes Section 4 of *On the monophonic convexity in
complementary prisms* (`arXiv:2208.10215v1`) by Neethu P. K., Ullas Chandran S. V., and
Julliano R. Nascimento under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_10215.monophonicNum_complementaryPrism_of_disconnected`: Theorem 4.1.
- `Papers.arxiv_2208_10215.monophonicNum_complementaryPrism_of_three_le_diam`: Lemma 4.2
  (`\label{lemma:monophonic_diam3}`, generalized by dropping the redundant `Gᶜ.Connected`
  assumption).
- `Papers.arxiv_2208_10215.eccent_eq_two_and_exists_not_adj_of_diam_eq_two`: Remark 4.3
  (`\label{rmk:diam2}`, generalized to arbitrary vertex types without finiteness).
- `Papers.arxiv_2208_10215.monophonicNum_complementaryPrism_cycleGraph_five`: Lemma 4.4.
- `Papers.arxiv_2208_10215.monophonicNum_complementaryPrism_of_diam_eq_two_of_not_iso_c5`:
  Lemma 4.5.
- `Papers.arxiv_2208_10215.monophonicNum_complementaryPrism_of_connected`: Theorem 4.6.

## Source correspondence

- `main.tex` (`arXiv:2208.10215v1`, Section `\label{monophonic}`):
  `\label{thm:monophonic_disconnected}` (`monophonicNum_complementaryPrism_of_disconnected`),
  `\label{lemma:monophonic_diam3}` (`monophonicNum_complementaryPrism_of_three_le_diam`),
  `\label{rmk:diam2}` (`eccent_eq_two_and_exists_not_adj_of_diam_eq_two`),
  `\label{lemma:monophonic_c5}` (`monophonicNum_complementaryPrism_cycleGraph_five`),
  `\label{lemma:monophonic_diam2}`
  (`monophonicNum_complementaryPrism_of_diam_eq_two_of_not_iso_c5`),
  `\label{thm:monophonic_connected}` (`monophonicNum_complementaryPrism_of_connected`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_10215

open SimpleGraph

section Disconnected

/-- If `S` is a monophonic set of `G.complementaryPrism`, then `S` intersects
`Sum.inl '' C.supp ∪ Sum.inr '' C.supp` for every connected component `C` of `G`. -/
private lemma exists_mem_supp_of_isMonophonicSet_complementaryPrism {V : Type*} {G : SimpleGraph V}
    {S : Set (V ⊕ V)} (hS : G.complementaryPrism.IsMonophonicSet S)
    (C : G.ConnectedComponent) :
    ∃ v ∈ C.supp, Sum.inl v ∈ S ∨ Sum.inr v ∈ S := by
  classical
  by_contra! hdisj
  obtain ⟨v, hvC⟩ := C.nonempty_supp
  have hmem : Sum.inl v ∈ G.complementaryPrism.monophonicStep S :=
    (isMonophonicSet_iff.mp hS).symm ▸ Set.mem_univ _
  obtain ⟨x, hxS, y, hyS, hp_int⟩ := mem_monophonicStep_iff.mp hmem
  obtain ⟨p, hp, hvp⟩ := mem_monophonicInterval_iff.mp hp_int
  let inComp : V ⊕ V → Prop := Sum.elim (· ∈ C.supp) (· ∈ C.supp)
  have hx_out : ¬ inComp x := by
    rcases x with u | u; exacts [fun hu ↦ (hdisj u hu).1 hxS, fun hu ↦ (hdisj u hu).2 hxS]
  have hy_out : ¬ inComp y := by
    rcases y with u | u; exacts [fun hu ↦ (hdisj u hu).1 hyS, fun hu ↦ (hdisj u hu).2 hyS]
  obtain ⟨iv, hiv_eq, hiv_le⟩ := Walk.mem_support_iff_exists_getVert.mp hvp
  let idx : Finset ℕ := (Finset.Icc 0 p.length).filter (fun k ↦ inComp (p.getVert k))
  have hiv_idx : iv ∈ idx := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hiv_le⟩, by simpa [inComp, hiv_eq] using hvC⟩
  have hidx_ne : idx.Nonempty := ⟨iv, hiv_idx⟩
  let a := idx.min' hidx_ne
  let b := idx.max' hidx_ne
  have ha_mem := Finset.mem_filter.mp (idx.min'_mem hidx_ne)
  have hb_mem := Finset.mem_filter.mp (idx.max'_mem hidx_ne)
  have ha_le := Finset.mem_Icc.mp ha_mem.1
  have hb_le := Finset.mem_Icc.mp hb_mem.1
  have ha_pos : 0 < a := Nat.pos_of_ne_zero fun ha0' ↦
    hx_out (by have h : inComp (p.getVert a) := ha_mem.2; rwa [ha0', Walk.getVert_zero] at h)
  have hb_lt : b < p.length := lt_of_le_of_ne hb_le.2 fun hbl' ↦
    hy_out (by have h : inComp (p.getVert b) := hb_mem.2; rwa [hbl', Walk.getVert_length] at h)
  have ha_prev_out : ¬ inComp (p.getVert (a - 1)) := fun h ↦ by
    have := idx.min'_le (a - 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, h⟩); omega
  have hb_next_out : ¬ inComp (p.getVert (b + 1)) := fun h ↦ by
    have := idx.le_max' (b + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, h⟩); omega
  have hadj_a : G.complementaryPrism.Adj (p.getVert (a - 1)) (p.getVert a) := by
    simpa [show a - 1 + 1 = a by omega] using p.adj_getVert_succ (i := a - 1) (by omega)
  have hcross_inr {z₁ z₂ : V ⊕ V} (hz₁ : ¬ inComp z₁) (hz₂ : inComp z₂)
      (hadj : G.complementaryPrism.Adj z₁ z₂) :
      ∃ u₁ u₂ : V, z₁ = .inr u₁ ∧ z₂ = .inr u₂ ∧ u₁ ∉ C.supp ∧ u₂ ∈ C.supp := by
    rcases z₁ with u₁ | u₁ <;> rcases z₂ with u₂ | u₂
    · rw [complementaryPrism_adj_inl] at hadj
      exact (hz₁ (C.mem_supp_of_adj_mem_supp hz₂ hadj.symm)).elim
    · rw [complementaryPrism_adj_inl_inr] at hadj; subst hadj; exact (hz₁ hz₂).elim
    · rw [complementaryPrism_adj_inr_inl] at hadj; subst hadj; exact (hz₁ hz₂).elim
    · exact ⟨u₁, u₂, rfl, rfl, hz₁, hz₂⟩
  obtain ⟨u₁, u₂, hga1, hga, hu₁C, _⟩ := hcross_inr ha_prev_out ha_mem.2 hadj_a
  obtain ⟨_, _, _, hgb, _, hw₂C⟩ := hcross_inr hb_next_out hb_mem.2 (p.adj_getVert_succ hb_lt).symm
  have ha_lt_iv : a < iv := (eq_or_lt_of_le (idx.min'_le iv hiv_idx)).resolve_left
    fun h ↦ by rw [h, hiv_eq] at hga; cases hga
  have hiv_lt_b : iv < b := (eq_or_lt_of_le (idx.le_max' iv hiv_idx)).resolve_left
    fun h ↦ by rw [← h, hiv_eq] at hgb; cases hgb
  have hchord : G.complementaryPrism.Adj (p.getVert (a - 1)) (p.getVert b) := by
    rw [hga1, hgb, complementaryPrism_adj_inr, compl_adj]
    exact ⟨fun heq ↦ hu₁C (heq ▸ hw₂C),
      fun hadj ↦ hu₁C (C.mem_supp_of_adj_mem_supp hw₂C hadj.symm)⟩
  have := (hp.adj_getVert_iff (by omega) hb_le.2).mp hchord; omega

/-- If `G` is a disconnected graph on a finite vertex type `V`, then the monophonic number of its
complementary prism `G.complementaryPrism` equals the number of connected components of `G`. -/
theorem monophonicNum_complementaryPrism_of_disconnected {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : ¬ G.Connected) :
    G.complementaryPrism.monophonicNum = Nat.card G.ConnectedComponent := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite G.ConnectedComponent
  rw [Nat.card_eq_fintype_card]
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · have : IsEmpty G.ConnectedComponent := G.isEmpty_connectedComponent_iff.mpr hEmpty
    rw [Fintype.card_eq_zero]
    have h0 : G.complementaryPrism.IsMonophonicSet ((∅ : Finset (V ⊕ V)) : Set (V ⊕ V)) :=
      isMonophonicSet_iff.mpr <| Set.eq_univ_of_forall fun x ↦ by
        rcases x with v | v <;> exact (hEmpty.false v).elim
    exact Nat.eq_zero_of_le_zero (by simpa using h0.monophonicNum_le_card)
  · have hnontriv_cc : Nontrivial G.ConnectedComponent := by
      rw [← not_subsingleton_iff_nontrivial, G.subsingleton_connectedComponent_iff]
      exact fun hpre ↦ hG ⟨hpre⟩
    let rep : G.ConnectedComponent → V := fun C ↦ C.nonempty_supp.some
    have hrep_mem : ∀ C, rep C ∈ C.supp := fun C ↦ C.nonempty_supp.some_mem
    have hrep_mk : ∀ C, G.connectedComponentMk (rep C) = C :=
      fun C ↦ (C.mem_supp_iff (rep C)).mp (hrep_mem C)
    have hrep_inj : Function.Injective rep := fun C₁ C₂ h ↦ by
      rw [← hrep_mk C₁, ← hrep_mk C₂, h]
    apply le_antisymm
    · let S : Finset (V ⊕ V) :=
        Finset.univ.map ⟨fun C ↦ Sum.inl (rep C), Sum.inl_injective.comp hrep_inj⟩
      have hScard : S.card = Fintype.card G.ConnectedComponent := by simp [S]
      have hSmono : G.complementaryPrism.IsMonophonicSet (S : Set (V ⊕ V)) := by
        rw [isMonophonicSet_iff]
        have cover (u : V) :
            Sum.inl u ∈ G.complementaryPrism.monophonicStep (S : Set (V ⊕ V)) ∧
              Sum.inr u ∈ G.complementaryPrism.monophonicStep (S : Set (V ⊕ V)) := by
          let Cu := G.connectedComponentMk u
          obtain ⟨Cj, hCj_ne⟩ := exists_ne Cu
          have hCu_mem : u ∈ Cu.supp := ConnectedComponent.connectedComponentMk_mem
          obtain ⟨p, hp, -⟩ :=
            (Cu.reachable_of_mem_supp (hrep_mem Cu) hCu_mem).exists_isInducedPath_length_eq_dist
          have hp_supp : ∀ x ∈ p.support, x ∈ Cu.supp := fun x hx ↦
            (Cu.mem_supp_iff x).mpr <|
              (ConnectedComponent.sound (p.reachable_of_mem_support hx p.end_mem_support)).trans
                ((Cu.mem_supp_iff u).mp hCu_mem)
          have hnot_mem : ∀ x ∈ p.support, x ≠ rep Cj := fun x hx heq ↦
            hCj_ne ((hrep_mk Cj).symm.trans (heq ▸ (Cu.mem_supp_iff x).mp (hp_supp x hx)))
          have hno_adj : ∀ x ∈ p.support, ¬ G.Adj x (rep Cj) := fun x hx hadj ↦
            hCj_ne ((hrep_mk Cj).symm.trans
              ((Cu.mem_supp_iff _).mp (Cu.mem_supp_of_adj_mem_supp (hp_supp x hx) hadj)))
          have hq := isInducedPath_complementaryPrism_append_inr_inr_inl hp
            (hnot_mem u p.end_mem_support) (hno_adj u p.end_mem_support) hnot_mem hno_adj
          have hCuS : Sum.inl (rep Cu) ∈ (S : Set (V ⊕ V)) := by simp [S]
          have hCjS : Sum.inl (rep Cj) ∈ (S : Set (V ⊕ V)) := by simp [S]
          refine ⟨mem_monophonicStep_iff.mpr ⟨_, hCuS, _, hCjS, mem_monophonicInterval_iff.mpr
              ⟨_, hq, (Walk.mem_support_append_iff _ _).mpr (.inr (by simp))⟩⟩,
            mem_monophonicStep_iff.mpr ⟨_, hCuS, _, hCjS, mem_monophonicInterval_iff.mpr
              ⟨_, hq, (Walk.mem_support_append_iff _ _).mpr (.inr (by simp))⟩⟩⟩
        exact Set.eq_univ_of_forall fun z ↦ by
          rcases z with u | u; exacts [(cover u).1, (cover u).2]
      exact hScard ▸ hSmono.monophonicNum_le_card
    · obtain ⟨S, hS, hScard⟩ := G.complementaryPrism.exists_finset_isMonophonicSet_card_eq
      rw [← hScard]
      have hhit (C : G.ConnectedComponent) :
          ∃ x ∈ S, G.connectedComponentMk (Sum.elim id id x) = C := by
        obtain ⟨v, hvC, hvS⟩ := exists_mem_supp_of_isMonophonicSet_complementaryPrism hS C
        rcases hvS with h | h
        · exact ⟨.inl v, Finset.mem_coe.mp h, (C.mem_supp_iff v).mp hvC⟩
        · exact ⟨.inr v, Finset.mem_coe.mp h, (C.mem_supp_iff v).mp hvC⟩
      choose f hf_mem hf_comp using hhit
      have hf_inj : Function.Injective f := fun C₁ C₂ h ↦ by rw [← hf_comp C₁, ← hf_comp C₂, h]
      calc Fintype.card G.ConnectedComponent
          = (Finset.univ.image f).card := by
            rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
        _ ≤ S.card := Finset.card_le_card fun x hx ↦ by
            obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp hx; exact hf_mem C

end Disconnected

section DiamThree

/-- If `G` is a connected finite simple graph and `3 ≤ G.diam`, then
`G.complementaryPrism.monophonicNum = 2`. -/
theorem monophonicNum_complementaryPrism_of_three_le_diam {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (hdiam : 3 ≤ G.diam) :
    G.complementaryPrism.monophonicNum = 2 := by
  classical
  let _ := Fintype.ofFinite V
  have hne : Nonempty V := hG.nonempty
  obtain ⟨u₀, v₀, huv₀⟩ := G.exists_dist_eq_diam
  obtain ⟨p₀, hp₀_len⟩ := (hG u₀ v₀).exists_walk_length_eq_dist
  let u := p₀.getVert 0
  let v := p₀.getVert 3
  have htake_len : (p₀.take 3).length = 3 := by rw [Walk.take_length]; omega
  have hdist_uv : G.dist u v = 3 := by
    have h1 := G.length_eq_dist_of_subwalk hp₀_len (p₀.isSubwalk_take 3)
    have hstart : (p₀.take 3).getVert 0 = u := by simp [u]
    have hend : (p₀.take 3).getVert (p₀.take 3).length = v := by
      rw [htake_len, p₀.take_getVert, Nat.min_eq_left le_rfl]
    rw [Walk.getVert_zero] at hstart; rw [Walk.getVert_length] at hend
    simpa [hstart, hend, htake_len] using h1.symm
  have huv_ne : u ≠ v := fun h ↦ by rw [h, dist_self] at hdist_uv; omega
  have huv_nadj : ¬ G.Adj u v := fun hadj ↦ by rw [dist_eq_one_iff_adj.mpr hadj] at hdist_uv; omega
  have hno_common : ∀ x : V, ¬ (G.Adj u x ∧ G.Adj v x) := fun x ⟨hux, hvx⟩ ↦ by
    have hle := G.dist_le (Walk.cons hux (Walk.cons hvx.symm .nil))
    simp only [Walk.length_cons, Walk.length_nil] at hle; omega
  have hcard_prism : 2 ≤ Nat.card (V ⊕ V) := by
    rw [Nat.card_sum]; have := Nat.card_pos (α := V); omega
  refine le_antisymm ?_ (G.complementaryPrism.two_le_monophonicNum hcard_prism)
  let S : Finset (V ⊕ V) := {.inl u, .inl v}
  have hSu : Sum.inl u ∈ (S : Set (V ⊕ V)) := by simp [S]
  have hSv : Sum.inl v ∈ (S : Set (V ⊕ V)) := by simp [S]
  have hSmono : G.complementaryPrism.IsMonophonicSet (S : Set (V ⊕ V)) := by
    rw [isMonophonicSet_iff]
    have cover (z : V) :
        Sum.inl z ∈ G.complementaryPrism.monophonicInterval (.inl u) (.inl v) ∧
          Sum.inr z ∈ G.complementaryPrism.monophonicInterval (.inl u) (.inl v) := by
      by_cases hzuv : z = u ∨ z = v
      · rcases hzuv with rfl | rfl <;>
          have hq := isInducedPath_complementaryPrism_four_of_not_adj huv_ne huv_nadj <;>
          exact ⟨mem_monophonicInterval_iff.mpr ⟨_, hq, by simp⟩,
            mem_monophonicInterval_iff.mpr ⟨_, hq, by simp⟩⟩
      push Not at hzuv
      rcases hzuv with ⟨hzu, hzv⟩
      by_cases hux : G.Adj u z
      · have hq := isInducedPath_complementaryPrism_inl_inr_inr_inl hux hzv
          (fun hzv' ↦ hno_common z ⟨hux, hzv'.symm⟩) huv_ne huv_nadj
        exact ⟨mem_monophonicInterval_iff.mpr ⟨_, hq, by simp⟩,
          mem_monophonicInterval_iff.mpr ⟨_, hq, by simp⟩⟩
      by_cases hvz : G.Adj v z
      · have hq := isInducedPath_complementaryPrism_inl_inr_inr_inl hvz hzu
          (fun hzu' ↦ hno_common z ⟨hzu'.symm, hvz⟩) huv_ne.symm (fun h ↦ huv_nadj h.symm)
        rw [G.complementaryPrism.monophonicInterval_comm (.inl u) (.inl v)]
        exact ⟨mem_monophonicInterval_iff.mpr ⟨_, hq, by simp⟩,
          mem_monophonicInterval_iff.mpr ⟨_, hq, by simp⟩⟩
      · have step_outside {w w' : V} (hw_ne : w ≠ w') (hw_nadj : ¬ G.Adj w w')
            (hzw_le : G.dist z w ≤ G.dist z w') (hz_ne_w' : z ≠ w') (hz_nadj_w' : ¬ G.Adj z w')
            (hno_comm : ∀ x : V, ¬ (G.Adj w x ∧ G.Adj w' x)) :
            Sum.inl z ∈ G.complementaryPrism.monophonicInterval (.inl w) (.inl w') ∧
              Sum.inr z ∈ G.complementaryPrism.monophonicInterval (.inl w) (.inl w') := by
          obtain ⟨p, hp, hp_len⟩ := hG.exists_isInducedPath_length_eq_dist w z
          have hp_len' : p.length = G.dist z w := by rw [hp_len, G.dist_comm]
          have hdist_drop {x : V} {k : ℕ} (hgk : p.getVert k = x) : G.dist z x = p.length - k := by
            have hlen_z := G.length_eq_dist_of_subwalk hp_len (p.isSubwalk_drop k)
            have hd0 : (p.drop k).getVert 0 = x := by rw [Walk.drop_getVert, Nat.add_zero, hgk]
            rw [Walk.getVert_zero] at hd0
            rw [G.dist_comm, ← hd0, ← hlen_z, Walk.drop_length]
          have hw'_not_mem : ∀ x ∈ p.support, x ≠ w' := fun x hx hxw' ↦ by
            subst hxw'
            obtain ⟨k, hgk, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx
            have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ hw_ne (by simpa [hk0] using hgk)
            have := hdist_drop hgk; omega
          have hw'_no_adj : ∀ x ∈ p.support, ¬ G.Adj x w' := fun x hx hadj ↦ by
            obtain ⟨k, hgk, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx
            have hk1 : 1 < k := by
              by_contra! hk_le1
              rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
              · rw [Walk.getVert_zero] at hgk; exact hw_nadj (hgk ▸ hadj)
              · exact hno_comm x ⟨by simpa [hgk] using p.adj_getVert_succ (i := 0) (by omega),
                  hadj.symm⟩
            have h1 := hG.dist_triangle (u := z) (v := x) (w := w')
            rw [dist_eq_one_iff_adj.mpr hadj, hdist_drop hgk] at h1; omega
          have hq := isInducedPath_complementaryPrism_append_inr_inr_inl hp hz_ne_w' hz_nadj_w'
            hw'_not_mem hw'_no_adj
          exact ⟨mem_monophonicInterval_iff.mpr
              ⟨_, hq, (Walk.mem_support_append_iff _ _).mpr (.inr (by simp))⟩,
            mem_monophonicInterval_iff.mpr
              ⟨_, hq, (Walk.mem_support_append_iff _ _).mpr (.inr (by simp))⟩⟩
        rcases le_total (G.dist z u) (G.dist z v) with hle | hle
        · exact step_outside huv_ne huv_nadj hle hzv (fun h ↦ hvz h.symm) hno_common
        · rw [G.complementaryPrism.monophonicInterval_comm (.inl u) (.inl v)]
          exact step_outside huv_ne.symm (fun h ↦ huv_nadj h.symm) hle hzu (fun h ↦ hux h.symm)
            fun x ⟨h1, h2⟩ ↦ hno_common x ⟨h2, h1⟩
    exact Set.eq_univ_of_forall fun w ↦ by
      rcases w with z | z
      exacts [mem_monophonicStep_iff.mpr ⟨_, hSu, _, hSv, (cover z).1⟩,
        mem_monophonicStep_iff.mpr ⟨_, hSu, _, hSv, (cover z).2⟩]
  exact hSmono.monophonicNum_le_card.trans (Finset.card_insert_le _ _)

end DiamThree

section DiamTwo

private lemma exists_common_neighbor_of_diam_eq_two {V : Type*} {G : SimpleGraph V}
    (hdiam : G.diam = 2) {u v : V} (huv_ne : u ≠ v) (huv_nadj : ¬ G.Adj u v) :
    ∃ w : V, G.Adj u w ∧ G.Adj v w := by
  have hnontriv : Nontrivial V := G.nontrivial_of_diam_ne_zero (by omega)
  have _ : Nonempty V := hnontriv.to_nonempty
  have hediam : G.ediam ≠ ⊤ := G.ediam_ne_top_of_diam_ne_zero (by omega)
  have hconn : G.Connected := G.connected_of_ediam_ne_top hediam
  have hdist : G.dist u v = 2 := by
    have hle : G.dist u v ≤ 2 := hdiam ▸ G.dist_le_diam hediam
    have hgt : 1 < G.dist u v := hconn.one_lt_dist_of_ne_of_not_adj huv_ne huv_nadj
    omega
  have hed : G.edist u v = 2 := by rw [← (hconn u v).coe_dist_eq_edist, hdist]; rfl
  obtain ⟨_, _, ⟨w, hw⟩⟩ := G.edist_eq_two_iff.mp hed
  rw [mem_commonNeighbors] at hw
  exact ⟨w, hw.1, hw.2⟩

/-- If `G` is a simple graph with `G.diam = 2` and `Gᶜ.diam = 2`, then for every edge
`G.Adj u v`, both `u` and `v` have eccentricity `2` in `G` and there exists a vertex `x`
non-adjacent in `G` to both `u` and `v`. -/
theorem eccent_eq_two_and_exists_not_adj_of_diam_eq_two {V : Type*}
    {G : SimpleGraph V} (hdiam : G.diam = 2) (hdiam_c : Gᶜ.diam = 2) {u v : V} (huv : G.Adj u v) :
    G.eccent u = 2 ∧ G.eccent v = 2 ∧ ∃ x : V, ¬ G.Adj u x ∧ ¬ G.Adj v x := by
  have hnontriv : Nontrivial V := G.nontrivial_of_diam_ne_zero (by omega)
  have _ : Nonempty V := hnontriv.to_nonempty
  have hediam : G.ediam ≠ ⊤ := G.ediam_ne_top_of_diam_ne_zero (by omega)
  have hediam_c : Gᶜ.ediam ≠ ⊤ := Gᶜ.ediam_ne_top_of_diam_ne_zero (by omega)
  have hG_ediam : G.ediam = 2 := by
    have h := G.natCast_diam_eq_ediam_iff.mpr hediam
    rwa [hdiam, eq_comm] at h
  have hGc_conn : Gᶜ.Connected := Gᶜ.connected_of_ediam_ne_top hediam_c
  have hecc {w : V} : G.eccent w = 2 := by
    have hle : G.eccent w ≤ 2 := hG_ediam ▸ G.eccent_le_ediam
    have hne0 : G.eccent w ≠ 0 := G.eccent_ne_zero w
    have hne1 : G.eccent w ≠ 1 := fun h1 ↦ by
      have hall := (G.eccent_eq_one_iff w).mp h1
      obtain ⟨z, hne_wz⟩ := exists_ne w
      obtain ⟨p, _⟩ := (hGc_conn w z).exists_isPath
      cases p with
      | nil => exact hne_wz rfl
      | cons hadj _ => rw [compl_adj] at hadj; exact hadj.2 (hall _ hadj.1)
    have hnot_top : G.eccent w ≠ ⊤ := fun htop ↦ absurd (htop ▸ hle) (by decide)
    have hcast : ((G.eccent w).toNat : ℕ∞) = G.eccent w := ENat.natCast_toNat hnot_top
    rw [← hcast] at hle hne0 hne1 ⊢
    have hk_le : (G.eccent w).toNat ≤ 2 := by exact_mod_cast hle
    have hk0 : (G.eccent w).toNat ≠ 0 := fun h ↦ hne0 (by simp [h])
    have hk1 : (G.eccent w).toNat ≠ 1 := fun h ↦ hne1 (by simp [h])
    simp [show (G.eccent w).toNat = 2 by omega]
  obtain ⟨x, hux, hvx⟩ := exists_common_neighbor_of_diam_eq_two hdiam_c huv.ne
    (by simp [compl_adj, huv])
  rw [compl_adj] at hux hvx
  exact ⟨hecc, hecc, x, hux.2, hvx.2⟩

end DiamTwo

section CycleFive

private lemma isInducedPath_c5_claw_exclusion {x y : Fin 5 ⊕ Fin 5}
    {p : (cycleGraph 5).complementaryPrism.Walk x y} (hp : p.IsInducedPath)
    {c a b d : Fin 5 ⊕ Fin 5}
    (hca : (cycleGraph 5).complementaryPrism.Adj c a)
    (hcb : (cycleGraph 5).complementaryPrism.Adj c b)
    (hcd : (cycleGraph 5).complementaryPrism.Adj c d)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hc : c ∈ p.support) (ha : a ∈ p.support) (hb : b ∈ p.support) (hd : d ∈ p.support) :
    False := by
  obtain ⟨ic, hgc, hic⟩ := Walk.mem_support_iff_exists_getVert.mp hc
  obtain ⟨ia, hga, hia⟩ := Walk.mem_support_iff_exists_getVert.mp ha
  obtain ⟨ib, hgb, hib⟩ := Walk.mem_support_iff_exists_getVert.mp hb
  obtain ⟨id, hgd, hid⟩ := Walk.mem_support_iff_exists_getVert.mp hd
  have h1 := (hp.adj_getVert_iff hic hia).mp (by simpa [hgc, hga] using hca)
  have h2 := (hp.adj_getVert_iff hic hib).mp (by simpa [hgc, hgb] using hcb)
  have h3 := (hp.adj_getVert_iff hic hid).mp (by simpa [hgc, hgd] using hcd)
  have : ia ≠ ib := fun h ↦ hab (hga.symm.trans (h ▸ hgb))
  have : ia ≠ id := fun h ↦ had (hga.symm.trans (h ▸ hgd))
  have : ib ≠ id := fun h ↦ hbd (hgb.symm.trans (h ▸ hgd))
  omega

private lemma isInducedPath_c5_deg2_forced {x y : Fin 5 ⊕ Fin 5}
    {p : (cycleGraph 5).complementaryPrism.Walk x y} (hp : p.IsInducedPath)
    {a : Fin 5 ⊕ Fin 5} (b c : Fin 5 ⊕ Fin 5) (ha : a ∈ p.support) (hax : a ≠ x) (hay : a ≠ y)
    (hnbrs : ∀ z : Fin 5 ⊕ Fin 5,
      (cycleGraph 5).complementaryPrism.Adj a z → z ∉ p.support ∨ z = b ∨ z = c) :
    b ∈ p.support ∧ c ∈ p.support := by
  obtain ⟨k, hgk, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp ha
  have hk0 : k ≠ 0 := fun h0 ↦ hax (by simpa [h0] using hgk.symm)
  have hkl : k ≠ p.length := fun hl ↦ hay (by simpa [hl] using hgk.symm)
  have hadj_prev : (cycleGraph 5).complementaryPrism.Adj a (p.getVert (k - 1)) := by
    have h := (p.adj_getVert_succ (i := k - 1) (by omega)).symm
    rwa [show k - 1 + 1 = k by omega, hgk] at h
  have hadj_next : (cycleGraph 5).complementaryPrism.Adj a (p.getVert (k + 1)) := by
    have h := p.adj_getVert_succ (i := k) (by omega)
    rwa [hgk] at h
  have hp_ne : p.getVert (k - 1) ≠ p.getVert (k + 1) := fun heq ↦ by
    have := hp.isPath.getVert_injOn
      (by rw [Set.mem_ofPred_eq]; omega) (by rw [Set.mem_ofPred_eq]; omega) heq
    omega
  have hm1 : p.getVert (k - 1) = b ∨ p.getVert (k - 1) = c :=
    (hnbrs _ hadj_prev).resolve_left fun h ↦ h (p.getVert_mem_support _)
  have hm2 : p.getVert (k + 1) = b ∨ p.getVert (k + 1) = c :=
    (hnbrs _ hadj_next).resolve_left fun h ↦ h (p.getVert_mem_support _)
  rcases hm1 with hb1 | hc1 <;> rcases hm2 with hb2 | hc2
  · exact (hp_ne (hb1.trans hb2.symm)).elim
  · exact ⟨hb1 ▸ p.getVert_mem_support _, hc2 ▸ p.getVert_mem_support _⟩
  · exact ⟨hb2 ▸ p.getVert_mem_support _, hc1 ▸ p.getVert_mem_support _⟩
  · exact (hp_ne (hc1.trans hc2.symm)).elim

private lemma isInducedPath_c5_endpoint_nbr {x y : Fin 5 ⊕ Fin 5}
    (p : (cycleGraph 5).complementaryPrism.Walk x y) (hxy : x ≠ y) :
    (∃ z ∈ p.support, (cycleGraph 5).complementaryPrism.Adj x z) ∧
      (∃ w ∈ p.support, (cycleGraph 5).complementaryPrism.Adj y w) := by
  have hpos : 0 < p.length :=
    Nat.pos_of_ne_zero fun hl0 ↦ hxy (Walk.eq_of_length_eq_zero hl0)
  refine ⟨⟨p.getVert 1, p.getVert_mem_support 1, by simpa using p.adj_getVert_succ hpos⟩,
    ⟨p.getVert (p.length - 1), p.getVert_mem_support _, ?_⟩⟩
  have h := (p.adj_getVert_succ (i := p.length - 1) (by omega)).symm
  rwa [show p.length - 1 + 1 = p.length by omega, p.getVert_length] at h

private lemma not_mem_monophonicInterval_c5_inl_zero_three :
    (Sum.inr 4 : Fin 5 ⊕ Fin 5) ∉
      (cycleGraph 5).complementaryPrism.monophonicInterval (.inl 0) (.inl 3) := by
  rintro ⟨p, hp, hmem⟩
  have h0_mem := p.start_mem_support
  have h3_mem := p.end_mem_support
  have h_not_inl4 : (Sum.inl 4 : Fin 5 ⊕ Fin 5) ∉ p.support := fun h4 ↦
    isInducedPath_c5_claw_exclusion hp (c := .inl 4) (a := .inl 0) (b := .inl 3) (d := .inr 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      h4 h0_mem h3_mem hmem
  have hinr12 := isInducedPath_c5_deg2_forced hp (.inr 1) (.inr 2) hmem (by decide) (by decide)
    fun z hz ↦ by
      rcases z with u | u <;> fin_cases u <;>
        first | exact absurd hz (by decide) | exact .inl h_not_inl4 | simp
  by_cases hinl1 : (Sum.inl 1 : Fin 5 ⊕ Fin 5) ∈ p.support
  · have h_not_inr3 : (Sum.inr 3 : Fin 5 ⊕ Fin 5) ∉ p.support := fun hr3 ↦
      isInducedPath_c5_claw_exclusion hp (c := .inr 1) (a := .inl 1) (b := .inr 4) (d := .inr 3)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hinr12.1 hinl1 hmem hr3
    have h_not_inl2 : (Sum.inl 2 : Fin 5 ⊕ Fin 5) ∉ p.support := fun hl2 ↦
      isInducedPath_c5_claw_exclusion hp (c := .inl 1) (a := .inl 0) (b := .inl 2) (d := .inr 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hinl1 h0_mem hl2 hinr12.1
    obtain ⟨_, ⟨w, hw_mem, hw_adj⟩⟩ := isInducedPath_c5_endpoint_nbr p (by decide)
    rcases w with u | u <;> fin_cases u <;>
      first | exact absurd hw_adj (by decide) | exact h_not_inl2 hw_mem
            | exact h_not_inl4 hw_mem | exact h_not_inr3 hw_mem
  · have hinr3_mem := (isInducedPath_c5_deg2_forced hp (.inr 4) (.inr 3) hinr12.1
      (by decide) (by decide) fun z hz ↦ by
        rcases z with u | u <;> fin_cases u <;>
          first | exact absurd hz (by decide) | exact .inl hinl1 | simp).2
    obtain ⟨⟨z, hz_mem, hz_adj⟩, _⟩ := isInducedPath_c5_endpoint_nbr p (by decide)
    have h_not_inr0 : (Sum.inr 0 : Fin 5 ⊕ Fin 5) ∉ p.support := fun hr0 ↦
      isInducedPath_c5_claw_exclusion hp (c := .inr 0) (a := .inl 0) (b := .inr 2) (d := .inr 3)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hr0 h0_mem hinr12.2 hinr3_mem
    rcases z with u | u <;> fin_cases u <;>
      first | exact absurd hz_adj (by decide) | exact hinl1 hz_mem
            | exact h_not_inl4 hz_mem | exact h_not_inr0 hz_mem

private lemma not_mem_monophonicInterval_c5_inl_zero_inr_one :
    (Sum.inl 2 : Fin 5 ⊕ Fin 5) ∉
      (cycleGraph 5).complementaryPrism.monophonicInterval (.inl 0) (.inr 1) := by
  rintro ⟨p, hp, hmem⟩
  have h0_mem := p.start_mem_support
  have hr1_mem := p.end_mem_support
  have h_not_inl1 : (Sum.inl 1 : Fin 5 ⊕ Fin 5) ∉ p.support := fun h1 ↦
    isInducedPath_c5_claw_exclusion hp (c := .inl 1) (a := .inl 0) (b := .inl 2) (d := .inr 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      h1 h0_mem hmem hr1_mem
  have h2_nbrs := isInducedPath_c5_deg2_forced hp (.inl 3) (.inr 2) hmem (by decide) (by decide)
    fun z hz ↦ by
      rcases z with u | u <;> fin_cases u <;>
        first | exact absurd hz (by decide) | exact .inl h_not_inl1 | simp
  by_cases hinl4 : (Sum.inl 4 : Fin 5 ⊕ Fin 5) ∈ p.support
  · have h_not_inr4 : (Sum.inr 4 : Fin 5 ⊕ Fin 5) ∉ p.support := fun hr4 ↦
      isInducedPath_c5_claw_exclusion hp (c := .inl 4) (a := .inl 0) (b := .inl 3) (d := .inr 4)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hinl4 h0_mem h2_nbrs.1 hr4
    obtain ⟨_, ⟨w, hw_mem, hw_adj⟩⟩ := isInducedPath_c5_endpoint_nbr p (by decide)
    have h_not_inr3 : (Sum.inr 3 : Fin 5 ⊕ Fin 5) ∉ p.support := fun hr3 ↦
      isInducedPath_c5_claw_exclusion hp (c := .inl 3) (a := .inl 2) (b := .inl 4) (d := .inr 3)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        h2_nbrs.1 hmem hinl4 hr3
    rcases w with u | u <;> fin_cases u <;>
      first | exact absurd hw_adj (by decide) | exact h_not_inl1 hw_mem
            | exact h_not_inr3 hw_mem | exact h_not_inr4 hw_mem
  · obtain ⟨⟨z, hz_mem, hz_adj⟩, _⟩ := isInducedPath_c5_endpoint_nbr p (by decide)
    have h_not_inr0 : (Sum.inr 0 : Fin 5 ⊕ Fin 5) ∉ p.support := fun hr0 ↦ by
      have h_not_inr4 : (Sum.inr 4 : Fin 5 ⊕ Fin 5) ∉ p.support := fun hr4 ↦
        isInducedPath_c5_claw_exclusion hp (c := .inr 2) (a := .inl 2) (b := .inr 0) (d := .inr 4)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h2_nbrs.2 hmem hr0 hr4
      obtain ⟨_, ⟨w, hw_mem, hw_adj⟩⟩ := isInducedPath_c5_endpoint_nbr p (by decide)
      have hinr3_mem : (Sum.inr 3 : Fin 5 ⊕ Fin 5) ∈ p.support := by
        rcases w with u | u <;> fin_cases u <;>
          first | exact absurd hw_adj (by decide) | exact (h_not_inl1 hw_mem).elim
                | exact hw_mem | exact (h_not_inr4 hw_mem).elim
      exact isInducedPath_c5_claw_exclusion hp (c := .inr 0) (a := .inl 0) (b := .inr 2)
        (d := .inr 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hr0 h0_mem h2_nbrs.2 hinr3_mem
    rcases z with u | u <;> fin_cases u <;>
      first | exact absurd hz_adj (by decide) | exact h_not_inl1 hz_mem
            | exact hinl4 hz_mem | exact h_not_inr0 hz_mem

private def c5ShiftIso (a : Fin 5) : cycleGraph 5 ≃g cycleGraph 5 where
  toEquiv := Equiv.addRight a
  map_rel_iff' {u v} := by
    change (cycleGraph 5).Adj (u + a) (v + a) ↔ (cycleGraph 5).Adj u v
    rw [cycleGraph_adj, cycleGraph_adj, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

@[simp]
private lemma c5ShiftIso_apply (a x : Fin 5) : c5ShiftIso a x = x + a := rfl

private def c5NegIso : cycleGraph 5 ≃g cycleGraph 5 where
  toEquiv := Equiv.neg (Fin 5)
  map_rel_iff' {u v} := by
    change (cycleGraph 5).Adj (-u) (-v) ↔ (cycleGraph 5).Adj u v
    rw [cycleGraph_adj, cycleGraph_adj, neg_sub_neg, neg_sub_neg, or_comm]

@[simp]
private lemma c5NegIso_apply (x : Fin 5) : c5NegIso x = -x := rfl

private def c5DoubleIso : (cycleGraph 5)ᶜ ≃g cycleGraph 5 where
  toEquiv :=
    { toFun := fun x ↦ 2 * x
      invFun := fun x ↦ 3 * x
      left_inv := fun x ↦ by fin_cases x <;> decide
      right_inv := fun x ↦ by fin_cases x <;> decide }
  map_rel_iff' {u v} := by fin_cases u <;> fin_cases v <;> decide

@[simp]
private lemma c5DoubleIso_apply (x : Fin 5) : c5DoubleIso x = 2 * x := rfl

private lemma iso_not_monophonicInterval_univ {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {x y : V} {z : W} (hz : z ∉ H.monophonicInterval (e x) (e y)) :
    G.monophonicInterval x y ≠ Set.univ := fun huniv ↦ by
  have hmem : e.symm z ∈ G.monophonicInterval x y := huniv ▸ Set.mem_univ _
  obtain ⟨p, hp, hp_mem⟩ := mem_monophonicInterval_iff.mp hmem
  exact hz ⟨p.map e.toHom, hp.map_embedding e.toEmbedding,
    (Walk.support_map _ _).symm ▸ List.mem_map.mpr ⟨e.symm z, hp_mem, by simp⟩⟩

/-- The complementary prism of the `5`-cycle `SimpleGraph.cycleGraph 5` (the Petersen graph) has
monophonic number `3`. -/
theorem monophonicNum_complementaryPrism_cycleGraph_five :
    (SimpleGraph.cycleGraph 5).complementaryPrism.monophonicNum = 3 := by
  let H := (cycleGraph 5).complementaryPrism
  apply le_antisymm
  · let S : Finset (Fin 5 ⊕ Fin 5) := {.inl 0, .inl 3, .inr 4}
    have h0S : (Sum.inl 0 : Fin 5 ⊕ Fin 5) ∈ (S : Set (Fin 5 ⊕ Fin 5)) := by simp [S]
    have h3S : (Sum.inl 3 : Fin 5 ⊕ Fin 5) ∈ (S : Set (Fin 5 ⊕ Fin 5)) := by simp [S]
    have hr4S : (Sum.inr 4 : Fin 5 ⊕ Fin 5) ∈ (S : Set (Fin 5 ⊕ Fin 5)) := by simp [S]
    let p4 : (cycleGraph 5).Walk 0 3 :=
      Walk.cons (by decide : (cycleGraph 5).Adj 0 1)
        (Walk.cons (by decide : (cycleGraph 5).Adj 1 2)
          (Walk.cons (by decide : (cycleGraph 5).Adj 2 3) .nil))
    have hp4 : p4.IsInducedPath := by
      rw [Walk.isInducedPath_iff_getVert]
      refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [p4],
        fun i j hi hj hadj ↦ ?_⟩
      simp only [p4, Walk.length_cons, Walk.length_nil] at hi hj
      interval_cases i <;> interval_cases j <;> first | omega | exact absurd hadj (by decide)
    have hp4_sub := monophonic_p4_subset_monophonicInterval hp4 rfl
    let p_short : (cycleGraph 5).Walk 0 3 :=
      Walk.cons (by decide : (cycleGraph 5).Adj 0 4)
        (Walk.cons (by decide : (cycleGraph 5).Adj 4 3) .nil)
    have hp_short : (p_short.map (cycleGraph 5).complementaryPrismInl.toHom).IsInducedPath :=
      ((Walk.isInducedPath_cons_cons_nil_iff _ _).mpr ⟨by decide, by decide⟩).map_embedding _
    have h4_supp : (Sum.inl 4 : Fin 5 ⊕ Fin 5) ∈
        (p_short.map (cycleGraph 5).complementaryPrismInl.toHom).support := by
      rw [Walk.support_map, List.mem_map]; exact ⟨4, by simp [p_short], rfl⟩
    have h03 {z : Fin 5 ⊕ Fin 5} (hz : z ∈ H.monophonicInterval (.inl 0) (.inl 3)) :
        z ∈ H.monophonicStep (S : Set (Fin 5 ⊕ Fin 5)) :=
      mem_monophonicStep_iff.mpr ⟨_, h0S, _, h3S, hz⟩
    have hSmono : H.IsMonophonicSet (S : Set (Fin 5 ⊕ Fin 5)) := by
      rw [isMonophonicSet_iff]
      refine Set.eq_univ_of_forall fun z ↦ ?_
      rcases z with u | u <;> fin_cases u
      exacts [h03 (hp4_sub (.inl ⟨0, by simp [p4], rfl⟩)),
        h03 (hp4_sub (.inl ⟨1, by simp [p4], rfl⟩)), h03 (hp4_sub (.inl ⟨2, by simp [p4], rfl⟩)),
        h03 (hp4_sub (.inl ⟨3, by simp [p4], rfl⟩)),
        h03 (mem_monophonicInterval_iff.mpr ⟨_, hp_short, h4_supp⟩),
        h03 (hp4_sub (.inr ⟨0, by simp [p4], rfl⟩)), h03 (hp4_sub (.inr ⟨1, by simp [p4], rfl⟩)),
        h03 (hp4_sub (.inr ⟨2, by simp [p4], rfl⟩)), h03 (hp4_sub (.inr ⟨3, by simp [p4], rfl⟩)),
        H.subset_monophonicStep _ hr4S]
    exact hSmono.monophonicNum_le_card.trans (by decide : S.card ≤ 3)
  · obtain ⟨S, hS, hScard⟩ := H.exists_finset_isMonophonicSet_card_eq
    rw [← hScard]
    have hge2 : 2 ≤ S.card := hScard ▸ H.two_le_monophonicNum (by simp)
    by_contra! hlt3
    obtain ⟨x, y, hxy_ne, rfl⟩ := Finset.card_eq_two.mp (show S.card = 2 by omega)
    have hconnH : H.Connected := (cycleGraph 5).connected_complementaryPrism
    have hint_eq : H.monophonicInterval x y = Set.univ := by
      ext w
      refine ⟨fun _ ↦ Set.mem_univ w, fun _ ↦ ?_⟩
      have hw : w ∈ H.monophonicStep ({x, y} : Set (Fin 5 ⊕ Fin 5)) := by
        have hcoe : (({x, y} : Finset (Fin 5 ⊕ Fin 5)) : Set (Fin 5 ⊕ Fin 5)) = {x, y} := by simp
        rw [← hcoe, isMonophonicSet_iff.mp hS]; exact Set.mem_univ w
      obtain ⟨a, ha, b, hb, hab_int⟩ := mem_monophonicStep_iff.mp hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hab_int
      · rw [H.monophonicInterval_self, Set.mem_singleton_iff] at hab_int
        exact hab_int ▸ (hconnH x y).left_mem_monophonicInterval
      · exact hab_int
      · rwa [H.monophonicInterval_comm]
      · rw [H.monophonicInterval_self, Set.mem_singleton_iff] at hab_int
        exact hab_int ▸ (hconnH x y).right_mem_monophonicInterval
    have hnadj_xy : ¬ H.Adj x y := fun hadj ↦ by
      have heq := hint_eq.symm.trans hadj.monophonicInterval_eq
      have hcard_univ : (Set.univ : Set (Fin 5 ⊕ Fin 5)).ncard = 10 := by simp
      rw [heq] at hcard_univ
      have hle2 : ({x, y} : Set (Fin 5 ⊕ Fin 5)).ncard ≤ 2 := by
        simpa using Set.ncard_insert_le x {y}
      omega
    have compl_map_apply (φ : (cycleGraph 5)ᶜ ≃g cycleGraph 5) (a b : Fin 5) :
        ((cycleGraph 5).complementaryPrismComplEquiv.trans (complementaryPrismMap φ)) (.inr a) =
          .inl (φ a) ∧
        ((cycleGraph 5).complementaryPrismComplEquiv.trans (complementaryPrismMap φ)) (.inl b) =
          .inr (φ b) :=
      ⟨by change complementaryPrismMap φ ((cycleGraph 5).complementaryPrismComplEquiv (.inr a)) = _
          rw [complementaryPrismComplEquiv_apply_inr, complementaryPrismMap_apply_inl],
       by change complementaryPrismMap φ ((cycleGraph 5).complementaryPrismComplEquiv (.inl b)) = _
          rw [complementaryPrismComplEquiv_apply_inl, complementaryPrismMap_apply_inr]⟩
    have no_inl_inl (u v : Fin 5) (huv_ne : u ≠ v) (huv_nadj : ¬ (cycleGraph 5).Adj u v) :
        H.monophonicInterval (.inl u) (.inl v) ≠ Set.univ := by
      have hd : v - u = 2 ∨ v - u = 3 := by
        fin_cases u <;> fin_cases v <;>
          first | exact (huv_ne rfl).elim | exact (huv_nadj (by decide)).elim | decide
      rcases hd with hd2 | hd3
      · refine iso_not_monophonicInterval_univ
          (complementaryPrismMap ((c5ShiftIso (-u)).trans c5NegIso)) (z := .inr 4) ?_
        have hv : -(v + -u) = (3 : Fin 5) := by rw [← sub_eq_add_neg, hd2]; decide
        simpa [hv] using not_mem_monophonicInterval_c5_inl_zero_three
      · refine iso_not_monophonicInterval_univ
          (complementaryPrismMap (c5ShiftIso (-u))) (z := .inr 4) ?_
        have hv : v + -u = (3 : Fin 5) := by rwa [← sub_eq_add_neg]
        simpa [hv] using not_mem_monophonicInterval_c5_inl_zero_three
    have no_inl_inr (u v : Fin 5) (huv_ne : u ≠ v) :
        H.monophonicInterval (.inl u) (.inr v) ≠ Set.univ := by
      have hd : v - u = 1 ∨ v - u = 2 ∨ v - u = 3 ∨ v - u = 4 := by
        fin_cases u <;> fin_cases v <;> first | exact (huv_ne rfl).elim | decide
      rcases hd with hd1 | hd2 | hd3 | hd4
      · refine iso_not_monophonicInterval_univ
          (complementaryPrismMap (c5ShiftIso (-u))) (z := .inl 2) ?_
        have hv : v + -u = (1 : Fin 5) := by rwa [← sub_eq_add_neg]
        simpa [hv] using not_mem_monophonicInterval_c5_inl_zero_inr_one
      · let φ := c5DoubleIso.trans (c5ShiftIso (-(2 * v)))
        rw [H.monophonicInterval_comm]
        refine iso_not_monophonicInterval_univ
          ((cycleGraph 5).complementaryPrismComplEquiv.trans (complementaryPrismMap φ))
          (z := .inl 2) ?_
        have hu : φ u = 1 := by
          have huv2 : u - v = 3 := by
            fin_cases u <;> fin_cases v <;> first | exact absurd hd2 (by decide) | decide
          change 2 * u + -(2 * v) = 1; rw [← sub_eq_add_neg, ← mul_sub, huv2]; decide
        rw [(compl_map_apply φ v u).1, (compl_map_apply φ v u).2, hu]
        simpa [φ] using not_mem_monophonicInterval_c5_inl_zero_inr_one
      · let φ := (c5DoubleIso.trans (c5ShiftIso (-(2 * v)))).trans c5NegIso
        rw [H.monophonicInterval_comm]
        refine iso_not_monophonicInterval_univ
          ((cycleGraph 5).complementaryPrismComplEquiv.trans (complementaryPrismMap φ))
          (z := .inl 2) ?_
        have hu : φ u = 1 := by
          change -(2 * u + -(2 * v)) = 1
          rw [show -(2 * u + -(2 * v)) = 2 * (v - u) by
            rw [neg_add, neg_neg, add_comm, ← sub_eq_add_neg, mul_sub], hd3]; decide
        rw [(compl_map_apply φ v u).1, (compl_map_apply φ v u).2, hu]
        simpa [φ] using not_mem_monophonicInterval_c5_inl_zero_inr_one
      · refine iso_not_monophonicInterval_univ
          (complementaryPrismMap ((c5ShiftIso (-u)).trans c5NegIso)) (z := .inl 2) ?_
        have hv : -(v + -u) = (1 : Fin 5) := by rw [← sub_eq_add_neg, hd4]; decide
        simpa [hv] using not_mem_monophonicInterval_c5_inl_zero_inr_one
    rcases x with u | u <;> rcases y with v | v
    · exact no_inl_inl u v (fun h ↦ hxy_ne (congrArg Sum.inl h))
        (by simpa [H] using hnadj_xy) hint_eq
    · exact no_inl_inr u v (by simpa [H] using hnadj_xy) hint_eq
    · rw [H.monophonicInterval_comm] at hint_eq
      exact no_inl_inr v u (fun h ↦ hnadj_xy (by simp [H, h])) hint_eq
    · have hne_uv : u ≠ v := fun h ↦ hxy_ne (congrArg Sum.inr h)
      have hnadj_c : ¬ (cycleGraph 5)ᶜ.Adj u v := by simpa [H] using hnadj_xy
      obtain ⟨z, hz⟩ :
          ∃ z, z ∉ H.monophonicInterval (.inl (c5DoubleIso u)) (.inl (c5DoubleIso v)) := by
        by_contra! hall
        exact no_inl_inl _ _ (c5DoubleIso.injective.ne hne_uv)
          (fun h ↦ hnadj_c (c5DoubleIso.map_adj_iff.mp h)) (Set.eq_univ_of_forall hall)
      refine iso_not_monophonicInterval_univ
        ((cycleGraph 5).complementaryPrismComplEquiv.trans (complementaryPrismMap c5DoubleIso))
        (z := z) ?_ hint_eq
      rwa [(compl_map_apply c5DoubleIso u v).1, (compl_map_apply c5DoubleIso v u).1]

end CycleFive

section DiamTwoNotC5

private lemma isInducedPath_complementaryPrism_inl_inl_inr_inr {V : Type*} {G : SimpleGraph V}
    {u a b v : V} (hua : G.Adj u a) (hab : G.Adj a b) (hub_ne : u ≠ b) (hub_nadj : ¬ G.Adj u b)
    (huv_ne : u ≠ v) (hav_ne : a ≠ v) (hbv_ne : b ≠ v) (hbv_nadj : ¬ G.Adj b v) :
    (Walk.cons (by simp [hua] : G.complementaryPrism.Adj (.inl u) (.inl a))
      (Walk.cons (by simp [hab] : G.complementaryPrism.Adj (.inl a) (.inl b))
        (Walk.cons (by simp : G.complementaryPrism.Adj (.inl b) (.inr b))
          (Walk.cons (by simp [hbv_ne, hbv_nadj] :
            G.complementaryPrism.Adj (.inr b) (.inr v)) .nil)))).IsInducedPath := by
  have hua_ne := hua.ne
  have hab_ne := hab.ne
  rw [Walk.isInducedPath_iff_getVert]
  refine ⟨fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        simp_all [hua_ne.symm, hab_ne.symm, hub_ne.symm, hbv_ne.symm],
    fun i j hi hj hadj ↦ ?_⟩
  simp only [Walk.length_cons, Walk.length_nil] at hi hj
  interval_cases i <;> interval_cases j <;>
    simp_all [hab_ne.symm, hub_ne.symm, huv_ne.symm, hav_ne.symm, hbv_ne.symm, G.adj_comm]

private lemma isInducedPath_complementaryPrism_inl_inl_inr_inr_inr {V : Type*} {G : SimpleGraph V}
    {u y w v : V} (huy : G.Adj u y) (hyv : G.Adj y v)
    (huw_ne : u ≠ w) (hyw_ne : y ≠ w) (hyw_nadj : ¬ G.Adj y w)
    (hvw_ne : v ≠ w) (hvw_nadj : ¬ G.Adj v w) (huv_ne : u ≠ v) :
    (Walk.cons (by simp [huy] : G.complementaryPrism.Adj (.inl u) (.inl y))
      (Walk.cons (by simp : G.complementaryPrism.Adj (.inl y) (.inr y))
        (Walk.cons (by simp [hyw_ne, hyw_nadj] : G.complementaryPrism.Adj (.inr y) (.inr w))
          (Walk.cons (by
              rw [complementaryPrism_adj_inr, compl_adj]
              exact ⟨hvw_ne.symm, fun h ↦ hvw_nadj h.symm⟩ :
            G.complementaryPrism.Adj (.inr w) (.inr v)) .nil)))).IsInducedPath := by
  have huy_ne := huy.ne
  have hyv_ne := hyv.ne
  rw [Walk.isInducedPath_iff_getVert]
  refine ⟨fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        simp_all [huy_ne.symm, hyv_ne.symm, hyw_ne.symm, hvw_ne.symm],
    fun i j hi hj hadj ↦ ?_⟩
  simp only [Walk.length_cons, Walk.length_nil] at hi hj
  interval_cases i <;> interval_cases j <;>
    simp_all [huy_ne.symm, hyv_ne.symm, huw_ne.symm, hyw_ne.symm, hvw_ne.symm, huv_ne.symm,
      G.adj_comm]

private lemma isInducedPath_complementaryPrism_six_common {V : Type*} {G : SimpleGraph V}
    {u y w w' v : V} (huy : G.Adj u y) (hyv : G.Adj y v) (hvw : G.Adj v w) (hyw' : G.Adj y w')
    (huw_ne : u ≠ w) (huw'_ne : u ≠ w') (huv_ne : u ≠ v)
    (hyw_ne : y ≠ w) (hyw_nadj : ¬ G.Adj y w)
    (hww'_ne : w ≠ w') (hww'_nadj : ¬ G.Adj w w')
    (hvw'_ne : v ≠ w') (hvw'_nadj : ¬ G.Adj v w') :
    (Walk.cons (by simp [huy] : G.complementaryPrism.Adj (.inl u) (.inl y))
      (Walk.cons (by simp : G.complementaryPrism.Adj (.inl y) (.inr y))
        (Walk.cons (by simp [hyw_ne, hyw_nadj] : G.complementaryPrism.Adj (.inr y) (.inr w))
          (Walk.cons (by simp [hww'_ne, hww'_nadj] : G.complementaryPrism.Adj (.inr w) (.inr w'))
            (Walk.cons (by
                rw [complementaryPrism_adj_inr, compl_adj]
                exact ⟨hvw'_ne.symm, fun h ↦ hvw'_nadj h.symm⟩ :
              G.complementaryPrism.Adj (.inr w') (.inr v)) .nil))))).IsInducedPath := by
  have huy_ne := huy.ne; have hyv_ne := hyv.ne; have hvw_ne := hvw.ne; have hyw'_ne := hyw'.ne
  rw [Walk.isInducedPath_iff_getVert]
  refine ⟨fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        simp_all [huy_ne.symm, hyv_ne.symm, hvw_ne.symm, hyw'_ne.symm, hyw_ne.symm, hww'_ne.symm,
          hvw'_ne.symm],
    fun i j hi hj hadj ↦ ?_⟩
  simp only [Walk.length_cons, Walk.length_nil] at hi hj
  interval_cases i <;> interval_cases j <;>
    simp_all [huy_ne.symm, hyv_ne.symm, hvw_ne.symm, hyw'_ne.symm, huw_ne.symm, huw'_ne.symm,
      huv_ne.symm, hyw_ne.symm, hww'_ne.symm, hvw'_ne.symm, G.adj_comm]

private lemma mem_interval_append_inr_inr_inr {V : Type*} {G : SimpleGraph V}
    {u v₁ u₂ v : V} {p : G.Walk u v₁} (hp : p.IsInducedPath)
    (hv₁u₂_ne : v₁ ≠ u₂) (hv₁u₂_nadj : ¬ G.Adj v₁ u₂)
    (hu₂v_ne : u₂ ≠ v) (hu₂v_nadj : ¬ G.Adj u₂ v) (hv₁v : G.Adj v₁ v)
    (hu₂_not_mem : ∀ x ∈ p.support, x ≠ u₂) (hv_not_mem : ∀ x ∈ p.support, x ≠ v) :
    Sum.inl v₁ ∈ G.complementaryPrism.monophonicInterval (.inl u) (.inr v) ∧
      Sum.inr v₁ ∈ G.complementaryPrism.monophonicInterval (.inl u) (.inr v) := by
  have hp_left : (p.map G.complementaryPrismInl.toHom).IsInducedPath :=
    hp.map_embedding G.complementaryPrismInl
  have hv₁v_ne := hv₁v.ne
  let tail : G.complementaryPrism.Walk (.inl v₁) (.inr v) :=
    Walk.cons (by simp : G.complementaryPrism.Adj (.inl v₁) (.inr v₁))
      (Walk.cons (by simp [hv₁u₂_ne, hv₁u₂_nadj] : G.complementaryPrism.Adj (.inr v₁) (.inr u₂))
        (Walk.cons (by simp [hu₂v_ne, hu₂v_nadj] :
          G.complementaryPrism.Adj (.inr u₂) (.inr v)) .nil))
  have htail : tail.IsInducedPath := by
    rw [Walk.isInducedPath_iff_getVert]
    refine ⟨fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [tail, hv₁u₂_ne.symm, hu₂v_ne.symm, hv₁v_ne.symm],
      fun i j hi hj hadj ↦ ?_⟩
    simp only [tail, Walk.length_cons, Walk.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;>
      simp_all [tail, hv₁u₂_ne.symm, hu₂v_ne.symm, hv₁v_ne.symm, G.adj_comm]
  have hq : ((p.map G.complementaryPrismInl.toHom).append tail).IsInducedPath := by
    refine hp_left.append htail (fun x hx y hy hxy ↦ ?_) (fun x hx hxv₁ y hy hyv₁ hadj ↦ ?_)
    · subst hxy
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp (Walk.support_map _ _ ▸ hx)
      have hy' : G.complementaryPrismInl.toHom a ∈ [.inl v₁, .inr v₁, .inr u₂, .inr v] := hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy'
      rcases hy' with h | h | h | h
      · exact congrArg _ (Sum.inl.inj h)
      all_goals cases h
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (Walk.support_map _ _ ▸ hx)
      change Sum.inl a ≠ Sum.inl v₁ at hxv₁
      have hy' : y ∈ [.inl v₁, .inr v₁, .inr u₂, .inr v] := hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy'
      rcases hy' with rfl | rfl | rfl | rfl
      · exact hyv₁ rfl
      · change G.complementaryPrism.Adj (.inl a) (.inr v₁) at hadj
        exact hxv₁ (congrArg Sum.inl (by rwa [complementaryPrism_adj_inl_inr] at hadj))
      · change G.complementaryPrism.Adj (.inl a) (.inr u₂) at hadj
        exact hu₂_not_mem a ha (by rwa [complementaryPrism_adj_inl_inr] at hadj)
      · change G.complementaryPrism.Adj (.inl a) (.inr v) at hadj
        exact hv_not_mem a ha (by rwa [complementaryPrism_adj_inl_inr] at hadj)
  exact ⟨mem_monophonicInterval_iff.mpr ⟨_, hq,
      (Walk.mem_support_append_iff _ _).mpr (.inr (by simp [tail]))⟩,
    mem_monophonicInterval_iff.mpr ⟨_, hq,
      (Walk.mem_support_append_iff _ _).mpr (.inr (by simp [tail]))⟩⟩

/-- If `G.diam = 2`, `Gᶜ.diam = 2`, and there exists an edge `G.Adj u v` with at least two
neighbors of `u` distinct from `v` and non-adjacent to `v`, then `S = {.inl u, .inr v}` is a
monophonic set of `G.complementaryPrism`, so `G.complementaryPrism.monophonicNum = 2`. -/
private lemma monophonicNum_eq_two_of_two_le_ncard_sdiff {V : Type*} [Finite V] {G : SimpleGraph V}
    (hdiam : G.diam = 2) (hdiam_c : Gᶜ.diam = 2) {u v : V} (huv : G.Adj u v)
    {u₁ u₂ : V} (hu₁_adj : G.Adj u u₁) (hu₁_nv : ¬ G.Adj v u₁) (hu₁v_ne : u₁ ≠ v)
    (hu₂_adj : G.Adj u u₂) (hu₂_nv : ¬ G.Adj v u₂) (hu₂v_ne : u₂ ≠ v) (hu₁u₂_ne : u₁ ≠ u₂) :
    G.complementaryPrism.monophonicNum = 2 := by
  classical
  let _ := Fintype.ofFinite V
  have hnontriv : Nontrivial V := G.nontrivial_of_diam_ne_zero (by omega)
  have _ : Nonempty V := hnontriv.to_nonempty
  have huv_ne : u ≠ v := huv.ne
  have hcard_prism : 2 ≤ Nat.card (V ⊕ V) := by
    rw [Nat.card_sum]; have := Nat.card_pos (α := V); omega
  refine le_antisymm ?_ (G.complementaryPrism.two_le_monophonicNum hcard_prism)
  let S : Finset (V ⊕ V) := {.inl u, .inr v}
  have hSu : Sum.inl u ∈ (S : Set (V ⊕ V)) := by simp [S]
  have hSv : Sum.inr v ∈ (S : Set (V ⊕ V)) := by simp [S]
  have hSmono : G.complementaryPrism.IsMonophonicSet (S : Set (V ⊕ V)) := by
    rw [isMonophonicSet_iff]
    have cover (z : V) :
        Sum.inl z ∈ G.complementaryPrism.monophonicInterval (.inl u) (.inr v) ∧
          Sum.inr z ∈ G.complementaryPrism.monophonicInterval (.inl u) (.inr v) := by
      by_cases hzu : z = u
      · subst hzu
        obtain ⟨_, _, ⟨x, hux_nadj, hvx_nadj⟩⟩ :=
          eccent_eq_two_and_exists_not_adj_of_diam_eq_two hdiam hdiam_c huv
        have hux_ne : z ≠ x := fun h ↦ hvx_nadj (h ▸ huv.symm)
        have hvx_ne : v ≠ x := fun h ↦ hux_nadj (h ▸ huv)
        let q : G.complementaryPrism.Walk (.inl z) (.inr v) :=
          Walk.cons (by simp : G.complementaryPrism.Adj (.inl z) (.inr z))
            (Walk.cons (by simp [hux_ne, hux_nadj] : G.complementaryPrism.Adj (.inr z) (.inr x))
              (Walk.cons (by
                  rw [complementaryPrism_adj_inr, compl_adj]
                  exact ⟨hvx_ne.symm, fun h ↦ hvx_nadj h.symm⟩ :
                G.complementaryPrism.Adj (.inr x) (.inr v)) .nil))
        have hq : q.IsInducedPath := by
          rw [Walk.isInducedPath_iff_getVert]
          refine ⟨fun i j hij ↦ by
              fin_cases i <;> fin_cases j <;> simp_all [q, hux_ne.symm, hvx_ne.symm, huv_ne.symm],
            fun i j hi hj hadj ↦ ?_⟩
          simp only [q, Walk.length_cons, Walk.length_nil] at hi hj
          interval_cases i <;> interval_cases j <;>
            simp_all [q, hux_ne.symm, hvx_ne.symm, huv_ne.symm, G.adj_comm]
        exact ⟨mem_monophonicInterval_iff.mpr ⟨q, hq, by simp [q]⟩,
          mem_monophonicInterval_iff.mpr ⟨q, hq, by simp [q]⟩⟩
      by_cases hzv : z = v
      · subst hzv
        let q : G.complementaryPrism.Walk (.inl u) (.inr z) :=
          Walk.cons (by simp [huv] : G.complementaryPrism.Adj (.inl u) (.inl z))
            (Walk.cons (by simp : G.complementaryPrism.Adj (.inl z) (.inr z)) .nil)
        have hq : q.IsInducedPath :=
          (Walk.isInducedPath_cons_cons_nil_iff _ _).mpr ⟨by simp, by simp [huv_ne]⟩
        exact ⟨mem_monophonicInterval_iff.mpr ⟨q, hq, by simp [q]⟩,
          mem_monophonicInterval_iff.mpr ⟨q, hq, by simp [q]⟩⟩
      by_cases huz : G.Adj u z
      · by_cases hvz : G.Adj v z
        · obtain ⟨_, _, ⟨w, huw_nadj, hzw_nadj⟩⟩ :=
            eccent_eq_two_and_exists_not_adj_of_diam_eq_two hdiam hdiam_c huz
          have huw_ne : u ≠ w := fun h ↦ hzw_nadj (h ▸ huz.symm)
          have hzw_ne : z ≠ w := fun h ↦ huw_nadj (h ▸ huz)
          by_cases hvw : G.Adj v w
          · obtain ⟨_, _, ⟨w', hvw'_nadj, hww'_nadj⟩⟩ :=
              eccent_eq_two_and_exists_not_adj_of_diam_eq_two hdiam hdiam_c hvw
            have hvw'_ne : v ≠ w' := fun h ↦ hww'_nadj (h ▸ hvw.symm)
            have hww'_ne : w ≠ w' := fun h ↦ hvw'_nadj (h ▸ hvw)
            have huw'_ne : u ≠ w' := fun h ↦ hvw'_nadj (h ▸ huv.symm)
            by_cases hzw' : G.Adj z w'
            · have hq := isInducedPath_complementaryPrism_six_common huz hvz.symm hvw hzw'
                huw_ne huw'_ne huv_ne hzw_ne hzw_nadj hww'_ne hww'_nadj hvw'_ne hvw'_nadj
              exact ⟨mem_monophonicInterval_iff.mpr ⟨_, hq, by simp⟩,
                mem_monophonicInterval_iff.mpr ⟨_, hq, by simp⟩⟩
            · have hq := isInducedPath_complementaryPrism_inl_inl_inr_inr_inr huz hvz.symm
                huw'_ne (fun h ↦ hvw'_nadj (h ▸ hvz)) hzw' hvw'_ne hvw'_nadj huv_ne
              exact ⟨mem_monophonicInterval_iff.mpr ⟨_, hq, by simp⟩,
                mem_monophonicInterval_iff.mpr ⟨_, hq, by simp⟩⟩
          · have hq := isInducedPath_complementaryPrism_inl_inl_inr_inr_inr huz hvz.symm
              huw_ne hzw_ne hzw_nadj (fun h ↦ huw_nadj (h ▸ huv)) hvw huv_ne
            exact ⟨mem_monophonicInterval_iff.mpr ⟨_, hq, by simp⟩,
              mem_monophonicInterval_iff.mpr ⟨_, hq, by simp⟩⟩
        · have hq := isInducedPath_complementaryPrism_inl_inr_inr huz hzv (fun h ↦ hvz h.symm)
          exact ⟨mem_monophonicInterval_iff.mpr ⟨_, hq, by simp⟩,
            mem_monophonicInterval_iff.mpr ⟨_, hq, by simp⟩⟩
      · by_cases hvz : G.Adj v z
        · have p2_mem {m b : V} (hum : G.Adj u m) (hmz : G.Adj m z) (hmv_ne : m ≠ v)
              (hmb_ne : m ≠ b) (hzb_ne : z ≠ b) (hzb_nadj : ¬ G.Adj z b)
              (hub_ne : u ≠ b) (hbv_ne : b ≠ v) (hbv_nadj : ¬ G.Adj b v) :
              Sum.inl z ∈ G.complementaryPrism.monophonicInterval (.inl u) (.inr v) ∧
                Sum.inr z ∈ G.complementaryPrism.monophonicInterval (.inl u) (.inr v) := by
            let p : G.Walk u z := Walk.cons hum (Walk.cons hmz .nil)
            have hp : p.IsInducedPath :=
              (Walk.isInducedPath_cons_cons_nil_iff hum hmz).mpr ⟨Ne.symm hzu, huz⟩
            exact mem_interval_append_inr_inr_inr hp hzb_ne hzb_nadj hbv_ne hbv_nadj hvz.symm
              (fun y hy ↦ by
                simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at hy
                rcases hy with rfl | rfl | rfl; exacts [hub_ne, hmb_ne, hzb_ne])
              (fun y hy ↦ by
                simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at hy
                rcases hy with rfl | rfl | rfl; exacts [huv_ne, hmv_ne, hzv])
          have step_v1 {a b : V} (hua : G.Adj u a) (hva : ¬ G.Adj v a) (hav_ne : a ≠ v)
              (hub : G.Adj u b) (hvb : ¬ G.Adj v b) (hbv_ne : b ≠ v)
              (hab_ne : a ≠ b) (hzb_nadj : ¬ G.Adj z b) :
              Sum.inl z ∈ G.complementaryPrism.monophonicInterval (.inl u) (.inr v) ∧
                Sum.inr z ∈ G.complementaryPrism.monophonicInterval (.inl u) (.inr v) := by
            have hzb_ne : z ≠ b := fun h ↦ huz (h ▸ hub)
            have hbv_nadj : ¬ G.Adj b v := fun h ↦ hvb h.symm
            by_cases haz : G.Adj a z
            · exact p2_mem hua haz hav_ne hab_ne hzb_ne hzb_nadj hub.ne hbv_ne hbv_nadj
            · have haz_ne : a ≠ z := fun h ↦ huz (h ▸ hua)
              obtain ⟨c, hac, hzc⟩ := exists_common_neighbor_of_diam_eq_two hdiam haz_ne haz
              have hcb_ne : c ≠ b := fun h ↦ hzb_nadj (h ▸ hzc)
              have hcv_ne : c ≠ v := fun h ↦ hva (h ▸ hac.symm)
              by_cases huc : G.Adj u c
              · exact p2_mem huc hzc.symm hcv_ne hcb_ne hzb_ne hzb_nadj hub.ne hbv_ne hbv_nadj
              · have huc_ne : u ≠ c := fun h ↦ huz (h ▸ hzc.symm)
                let p : G.Walk u z := Walk.cons hua (Walk.cons hac (Walk.cons hzc.symm .nil))
                have hp : p.IsInducedPath := by
                  rw [Walk.isInducedPath_iff_getVert]
                  refine ⟨fun i j hij ↦ by
                      fin_cases i <;> fin_cases j <;>
                        simp_all [p, hua.ne, hua.ne.symm, hac.ne, hac.ne.symm, hzc.ne, hzc.ne.symm,
                          huc_ne.symm, haz_ne.symm, Ne.symm hzu],
                    fun i j hi hj hadj ↦ ?_⟩
                  simp only [p, Walk.length_cons, Walk.length_nil] at hi hj
                  interval_cases i <;> interval_cases j <;> simp_all [p, G.adj_comm]
                exact mem_interval_append_inr_inr_inr hp hzb_ne hzb_nadj hbv_ne hbv_nadj hvz.symm
                  (fun y hy ↦ by
                    simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons,
                      List.not_mem_nil, or_false] at hy
                    rcases hy with rfl | rfl | rfl | rfl; exacts [hub.ne, hab_ne, hcb_ne, hzb_ne])
                  (fun y hy ↦ by
                    simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons,
                      List.not_mem_nil, or_false] at hy
                    rcases hy with rfl | rfl | rfl | rfl; exacts [huv_ne, hav_ne, hcv_ne, hzv])
          by_cases hzu₁ : G.Adj z u₁
          · by_cases hzu₂ : G.Adj z u₂
            · obtain ⟨_, _, ⟨x, hvx_nadj, hzx_nadj⟩⟩ :=
                eccent_eq_two_and_exists_not_adj_of_diam_eq_two hdiam hdiam_c hvz
              have hvx_ne : v ≠ x := fun h ↦ hzx_nadj (h ▸ hvz.symm)
              have hzx_ne : z ≠ x := fun h ↦ hvx_nadj (h ▸ hvz)
              have hux_ne : u ≠ x := fun h ↦ hvx_nadj (h ▸ huv.symm)
              have hu₁x_ne : u₁ ≠ x := fun h ↦ hzx_nadj (h ▸ hzu₁)
              exact p2_mem hu₁_adj hzu₁.symm hu₁v_ne hu₁x_ne hzx_ne hzx_nadj hux_ne hvx_ne.symm
                (fun h ↦ hvx_nadj h.symm)
            · exact step_v1 hu₁_adj hu₁_nv hu₁v_ne hu₂_adj hu₂_nv hu₂v_ne hu₁u₂_ne hzu₂
          · exact step_v1 hu₂_adj hu₂_nv hu₂v_ne hu₁_adj hu₁_nv hu₁v_ne hu₁u₂_ne.symm hzu₁
        · obtain ⟨u', huu', hzu'⟩ :=
            exists_common_neighbor_of_diam_eq_two hdiam (Ne.symm hzu) huz
          have hq := isInducedPath_complementaryPrism_inl_inl_inr_inr huu' hzu'.symm
            (Ne.symm hzu) huz huv_ne (fun h ↦ hvz (h ▸ hzu'.symm)) hzv (fun h ↦ hvz h.symm)
          exact ⟨mem_monophonicInterval_iff.mpr ⟨_, hq, by simp⟩,
            mem_monophonicInterval_iff.mpr ⟨_, hq, by simp⟩⟩
    exact Set.eq_univ_of_forall fun w ↦ by
      rcases w with z | z
      exacts [mem_monophonicStep_iff.mpr ⟨_, hSu, _, hSv, (cover z).1⟩,
        mem_monophonicStep_iff.mpr ⟨_, hSu, _, hSv, (cover z).2⟩]
  exact hSmono.monophonicNum_le_card.trans (Finset.card_insert_le _ _)

/-- If `G` is a finite simple graph with `G.diam = 2`, `Gᶜ.diam = 2`, and `G` is not isomorphic to
`SimpleGraph.cycleGraph 5`, then `G.complementaryPrism.monophonicNum = 2`. -/
theorem monophonicNum_complementaryPrism_of_diam_eq_two_of_not_iso_c5 {V : Type*} [Finite V]
    {G : SimpleGraph V} (hdiam : G.diam = 2) (hdiam_c : Gᶜ.diam = 2)
    (hnc5 : IsEmpty (G ≃g SimpleGraph.cycleGraph 5)) :
    G.complementaryPrism.monophonicNum = 2 := by
  classical
  let _ := Fintype.ofFinite V
  by_cases hex_edge : ∃ u v u₁ u₂ : V, G.Adj u v ∧
      G.Adj u u₁ ∧ ¬ G.Adj v u₁ ∧ u₁ ≠ v ∧
      G.Adj u u₂ ∧ ¬ G.Adj v u₂ ∧ u₂ ≠ v ∧ u₁ ≠ u₂
  · obtain ⟨u, v, u₁, u₂, huv, hu₁, hvu₁, hu₁v, hu₂, hvu₂, hu₂v, hne⟩ := hex_edge
    exact monophonicNum_eq_two_of_two_le_ncard_sdiff hdiam hdiam_c huv
      hu₁ hvu₁ hu₁v hu₂ hvu₂ hu₂v hne
  · push Not at hex_edge
    have hnontriv : Nontrivial V := G.nontrivial_of_diam_ne_zero (by omega)
    have _ : Nonempty V := hnontriv.to_nonempty
    have hediam : G.ediam ≠ ⊤ := G.ediam_ne_top_of_diam_ne_zero (by omega)
    have hG_conn : G.Connected := G.connected_of_ediam_ne_top hediam
    have no_two_sdiff {u v a b : V} (huv : G.Adj u v)
        (hua : G.Adj u a) (hva : ¬ G.Adj v a) (hav : a ≠ v)
        (hub : G.Adj u b) (hvb : ¬ G.Adj v b) (hbv : b ≠ v) (hab_ne : a ≠ b) : False :=
      hab_ne (hex_edge u v a b huv hua hva hav hub hvb hbv)
    have htri_free : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c := by
      intro a b c hab hbc hac
      obtain ⟨_, _, ⟨x, hax_nadj, hbx_nadj⟩⟩ :=
        eccent_eq_two_and_exists_not_adj_of_diam_eq_two hdiam hdiam_c hab
      have hax_ne : a ≠ x := fun h ↦ hbx_nadj (h ▸ hab.symm)
      have hbx_ne : b ≠ x := fun h ↦ hax_nadj (h ▸ hab)
      obtain ⟨y, hay, hxy⟩ := exists_common_neighbor_of_diam_eq_two hdiam hax_ne hax_nadj
      by_cases hby : G.Adj b y
      · exact no_two_sdiff hxy.symm hay.symm (fun h ↦ hax_nadj h.symm) hax_ne
          hby.symm (fun h ↦ hbx_nadj h.symm) hbx_ne hab.ne
      · by_cases hcy : G.Adj c y
        · by_cases hcx : G.Adj c x
          · exact no_two_sdiff hcx hac.symm (fun h ↦ hax_nadj h.symm) hax_ne
              hbc.symm (fun h ↦ hbx_nadj h.symm) hbx_ne hab.ne
          · exact no_two_sdiff hxy.symm hay.symm (fun h ↦ hax_nadj h.symm) hax_ne
              hcy.symm (fun h ↦ hcx h.symm) (fun h ↦ hax_nadj (h ▸ hac)) hac.ne
        · exact no_two_sdiff hay hab (fun h ↦ hby h.symm) (fun h ↦ hbx_nadj (h ▸ hxy.symm))
            hac (fun h ↦ hcy h.symm)
            (fun hcy_eq : c = y ↦ no_two_sdiff hxy.symm hay.symm (fun h ↦ hax_nadj h.symm)
              hax_ne (hcy_eq ▸ hbc.symm) (fun h ↦ hbx_nadj h.symm) hbx_ne hab.ne)
            hbc.ne
    have hsdiff_one : ∀ {u v : V}, G.Adj u v → (G.neighborSet u \ {v}).ncard = 1 := by
      intro u v huv
      have hlt2 : (G.neighborSet u \ {v}).ncard < 2 := by
        by_contra! hge2
        obtain ⟨a, ⟨hua, hav⟩, b, ⟨hub, hbv⟩, hab⟩ := (Set.one_lt_ncard_iff_nontrivial).mp hge2
        rw [mem_neighborSet] at hua hub; rw [Set.mem_singleton_iff] at hav hbv
        exact no_two_sdiff huv hua (fun hva ↦ htri_free u a v hua hva.symm huv) hav
          hub (fun hvb ↦ htri_free u b v hub hvb.symm huv) hbv hab
      by_contra hne1
      have hempty : G.neighborSet u \ {v} = ∅ := (Set.ncard_eq_zero).mp (by omega)
      obtain ⟨_, _, ⟨x, hux_nadj, hvx_nadj⟩⟩ :=
        eccent_eq_two_and_exists_not_adj_of_diam_eq_two hdiam hdiam_c huv
      have hux_ne : u ≠ x := fun h ↦ hvx_nadj (h ▸ huv.symm)
      obtain ⟨w, huw, hxw⟩ := exists_common_neighbor_of_diam_eq_two hdiam hux_ne hux_nadj
      have hwv : w = v := by
        by_contra hw_ne
        have hmem : w ∈ G.neighborSet u \ {v} := ⟨huw, hw_ne⟩
        rw [hempty] at hmem; exact hmem
      exact hvx_nadj (hwv ▸ hxw.symm)
    have hnbr_eq_pair : ∀ {a b c : V}, G.Adj a b → G.Adj a c → b ≠ c →
        G.neighborSet a = {b, c} := by
      intro a b c hab hac hbc
      have hsub : ({c} : Set V) ⊆ G.neighborSet a \ {b} :=
        Set.singleton_subset_iff.mpr ⟨hac, hbc.symm⟩
      have heq_diff : G.neighborSet a \ {b} = {c} :=
        (Set.eq_of_subset_of_ncard_le hsub (by rw [hsdiff_one hab, Set.ncard_singleton])).symm
      ext z; simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
      by_cases hzb : z = b
      · subst hzb; exact ⟨fun _ ↦ .inl rfl, fun _ ↦ hab⟩
      · refine ⟨fun haz ↦ .inr ?_, by rintro (rfl | rfl); exacts [(hzb rfl).elim, hac]⟩
        have hz_mem : z ∈ G.neighborSet a \ {b} := ⟨haz, hzb⟩
        rwa [heq_diff, Set.mem_singleton_iff] at hz_mem
    obtain ⟨v₀⟩ := hG_conn.nonempty
    obtain ⟨v₁, hv₀₁⟩ := hG_conn.preconnected.exists_adj_of_nontrivial v₀
    obtain ⟨v₄, hv₀₄, hv₄₁_ne⟩ : (G.neighborSet v₀ \ {v₁}).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by rw [hsdiff_one hv₀₁]; omega)
    obtain ⟨v₂, hv₁₂, hv₂₀_ne⟩ : (G.neighborSet v₁ \ {v₀}).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by rw [hsdiff_one hv₀₁.symm]; omega)
    obtain ⟨v₃, hv₄₃, hv₃₀_ne⟩ : (G.neighborSet v₄ \ {v₀}).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by rw [hsdiff_one hv₀₄.symm]; omega)
    rw [mem_neighborSet] at hv₀₄ hv₁₂ hv₄₃
    have hv₄₁_ne : v₄ ≠ v₁ := Set.mem_singleton_iff.not.mp hv₄₁_ne
    have hv₂₀_ne : v₂ ≠ v₀ := Set.mem_singleton_iff.not.mp hv₂₀_ne
    have hv₃₀_ne : v₃ ≠ v₀ := Set.mem_singleton_iff.not.mp hv₃₀_ne
    have hv₀_nbr : G.neighborSet v₀ = {v₁, v₄} := hnbr_eq_pair hv₀₁ hv₀₄ hv₄₁_ne.symm
    have hv₁_nbr : G.neighborSet v₁ = {v₀, v₂} := hnbr_eq_pair hv₀₁.symm hv₁₂ hv₂₀_ne.symm
    have hv₄_nbr : G.neighborSet v₄ = {v₀, v₃} := hnbr_eq_pair hv₀₄.symm hv₄₃ hv₃₀_ne.symm
    have hv₂₄_ne : v₂ ≠ v₄ := fun h ↦ htri_free v₀ v₁ v₄ hv₀₁ (h ▸ hv₁₂) hv₀₄
    have hv₃₁_ne : v₃ ≠ v₁ := fun h ↦ htri_free v₀ v₄ v₁ hv₀₄ (h ▸ hv₄₃) hv₀₁
    have hv₀₂_nadj : ¬ G.Adj v₀ v₂ := fun h ↦ htri_free v₀ v₁ v₂ hv₀₁ hv₁₂ h
    have hv₀₃_nadj : ¬ G.Adj v₀ v₃ := fun h ↦ htri_free v₀ v₄ v₃ hv₀₄ hv₄₃ h
    have hv₁₄_nadj : ¬ G.Adj v₁ v₄ := fun h ↦ htri_free v₀ v₁ v₄ hv₀₁ h hv₀₄
    have hv₂₃_ne : v₂ ≠ v₃ := fun h ↦ by
      subst h
      obtain ⟨_, _, ⟨x, hv₀x, hv₁x⟩⟩ :=
        eccent_eq_two_and_exists_not_adj_of_diam_eq_two hdiam hdiam_c hv₀₁
      have hv₀x_ne : v₀ ≠ x := fun h ↦ hv₁x (h ▸ hv₀₁.symm)
      obtain ⟨w, hw₀, hwx⟩ := exists_common_neighbor_of_diam_eq_two hdiam hv₀x_ne hv₀x
      rcases (hv₀_nbr ▸ hw₀ : w ∈ ({v₁, v₄} : Set V)) with rfl | rfl
      · exact hv₁x hwx.symm
      · rcases (hv₄_nbr ▸ hwx.symm : x ∈ ({v₀, v₂} : Set V)) with rfl | rfl
        exacts [hv₀x_ne rfl, hv₁x hv₁₂]
    have hv₂₄_nadj : ¬ G.Adj v₂ v₄ := fun h ↦ by
      rcases (hv₄_nbr ▸ h.symm : v₂ ∈ ({v₀, v₃} : Set V)) with rfl | rfl
      exacts [hv₂₀_ne rfl, hv₂₃_ne rfl]
    have hv₂₃ : G.Adj v₂ v₃ := by
      obtain ⟨w, hw₂, hw₄⟩ := exists_common_neighbor_of_diam_eq_two hdiam hv₂₄_ne hv₂₄_nadj
      rcases (hv₄_nbr ▸ hw₄ : w ∈ ({v₀, v₃} : Set V)) with rfl | rfl
      exacts [(hv₀₂_nadj hw₂.symm).elim, hw₂]
    have hv₁₃_nadj : ¬ G.Adj v₁ v₃ := fun h ↦ htri_free v₁ v₂ v₃ hv₁₂ hv₂₃ h
    have huniv (z : V) : z = v₀ ∨ z = v₁ ∨ z = v₂ ∨ z = v₃ ∨ z = v₄ := by
      by_cases hz0 : z = v₀; · exact .inl hz0
      by_cases hadj0 : G.Adj v₀ z
      · rcases (hv₀_nbr ▸ hadj0 : z ∈ ({v₁, v₄} : Set V)) with rfl | rfl
        exacts [.inr (.inl rfl), .inr (.inr (.inr (.inr rfl)))]
      · obtain ⟨w, hw₀, hwz⟩ := exists_common_neighbor_of_diam_eq_two hdiam (Ne.symm hz0) hadj0
        rcases (hv₀_nbr ▸ hw₀ : w ∈ ({v₁, v₄} : Set V)) with rfl | rfl
        · rcases (hv₁_nbr ▸ hwz.symm : z ∈ ({v₀, v₂} : Set V)) with rfl | rfl
          exacts [.inl rfl, .inr (.inr (.inl rfl))]
        · rcases (hv₄_nbr ▸ hwz.symm : z ∈ ({v₀, v₃} : Set V)) with rfl | rfl
          exacts [.inl rfl, .inr (.inr (.inr (.inl rfl)))]
    let toV : Fin 5 → V | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | 4 => v₄
    have htoV_inj : Function.Injective toV := fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      all_goals first
        | rfl
        | exact (hv₀₁.ne hij).elim | exact (hv₀₁.ne hij.symm).elim
        | exact (hv₂₀_ne hij.symm).elim | exact (hv₂₀_ne hij).elim
        | exact (hv₃₀_ne hij.symm).elim | exact (hv₃₀_ne hij).elim
        | exact (hv₀₄.ne hij).elim | exact (hv₀₄.ne hij.symm).elim
        | exact (hv₁₂.ne hij).elim | exact (hv₁₂.ne hij.symm).elim
        | exact (hv₃₁_ne hij.symm).elim | exact (hv₃₁_ne hij).elim
        | exact (hv₄₁_ne hij.symm).elim | exact (hv₄₁_ne hij).elim
        | exact (hv₂₃_ne hij).elim | exact (hv₂₃_ne hij.symm).elim
        | exact (hv₂₄_ne hij).elim | exact (hv₂₄_ne hij.symm).elim
        | exact (hv₄₃.ne hij.symm).elim | exact (hv₄₃.ne hij).elim
    have hf {P Q : Prop} (hp : ¬ P) (hq : ¬ Q) : P ↔ Q := ⟨fun h ↦ (hp h).elim, fun h ↦ (hq h).elim⟩
    let iso : cycleGraph 5 ≃g G :=
      { toEquiv := Equiv.ofBijective toV ⟨htoV_inj, fun z ↦ by
          rcases huniv z with rfl | rfl | rfl | rfl | rfl
          exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]⟩
        map_rel_iff' := fun {i j} ↦ by
          change G.Adj (toV i) (toV j) ↔ (cycleGraph 5).Adj i j
          fin_cases i <;> fin_cases j <;> simp only [toV]
          all_goals first
            | exact hf (G.loopless.irrefl _) (by decide)
            | exact ⟨fun _ ↦ by decide, fun _ ↦ hv₀₁⟩ | exact ⟨fun _ ↦ by decide, fun _ ↦ hv₀₁.symm⟩
            | exact ⟨fun _ ↦ by decide, fun _ ↦ hv₁₂⟩ | exact ⟨fun _ ↦ by decide, fun _ ↦ hv₁₂.symm⟩
            | exact ⟨fun _ ↦ by decide, fun _ ↦ hv₂₃⟩ | exact ⟨fun _ ↦ by decide, fun _ ↦ hv₂₃.symm⟩
            | exact ⟨fun _ ↦ by decide, fun _ ↦ hv₄₃.symm⟩ | exact ⟨fun _ ↦ by decide, fun _ ↦ hv₄₃⟩
            | exact ⟨fun _ ↦ by decide, fun _ ↦ hv₀₄⟩ | exact ⟨fun _ ↦ by decide, fun _ ↦ hv₀₄.symm⟩
            | exact hf hv₀₂_nadj (by decide) | exact hf (mt Adj.symm hv₀₂_nadj) (by decide)
            | exact hf hv₀₃_nadj (by decide) | exact hf (mt Adj.symm hv₀₃_nadj) (by decide)
            | exact hf hv₁₃_nadj (by decide) | exact hf (mt Adj.symm hv₁₃_nadj) (by decide)
            | exact hf hv₁₄_nadj (by decide) | exact hf (mt Adj.symm hv₁₄_nadj) (by decide)
            | exact hf hv₂₄_nadj (by decide) | exact hf (mt Adj.symm hv₂₄_nadj) (by decide) }
    exact (hnc5.false iso.symm).elim

end DiamTwoNotC5

section ConnectedClassification

attribute [local instance] Classical.propDecidable in
/-- If `G` and `Gᶜ` are connected finite simple graphs, then `G.complementaryPrism.monophonicNum`
equals `3` when `G` is isomorphic to `SimpleGraph.cycleGraph 5`, and `2` otherwise. -/
theorem monophonicNum_complementaryPrism_of_connected {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hGc : Gᶜ.Connected) :
    G.complementaryPrism.monophonicNum =
      if Nonempty (G ≃g SimpleGraph.cycleGraph 5) then 3 else 2 := by
  classical
  let _ := Fintype.ofFinite V
  have hne : Nonempty V := hG.nonempty
  split_ifs with hiso
  · obtain ⟨e⟩ := hiso
    rw [(complementaryPrismMap e).monophonicNum_eq]
    exact monophonicNum_complementaryPrism_cycleGraph_five
  · have hnc5 : IsEmpty (G ≃g SimpleGraph.cycleGraph 5) := not_nonempty_iff.mp hiso
    rcases subsingleton_or_nontrivial V with hsub | hnontriv
    · have hc : 2 ≤ Nat.card (V ⊕ V) := by rw [Nat.card_sum]; have := Nat.card_pos (α := V); omega
      refine le_antisymm ?_ (G.complementaryPrism.two_le_monophonicNum hc)
      obtain ⟨v₀⟩ := hne
      let S : Finset (V ⊕ V) := {.inl v₀, .inr v₀}
      have hSmono : G.complementaryPrism.IsMonophonicSet (S : Set (V ⊕ V)) := by
        rw [isMonophonicSet_iff]
        refine Set.eq_univ_of_forall fun z ↦ G.complementaryPrism.subset_monophonicStep _ ?_
        rcases z with u | u <;> simp [S, Subsingleton.elim u v₀]
      exact hSmono.monophonicNum_le_card.trans (Finset.card_insert_le _ _)
    · have hG_top : G ≠ ⊤ := fun h ↦ by rw [h, compl_top] at hGc; exact not_connected_bot hGc
      have hGc_top : Gᶜ ≠ ⊤ := fun h ↦
        not_connected_bot (compl_inj_iff.mp (h.trans compl_bot.symm) ▸ hG)
      have := G.connected_iff_diam_ne_zero.mp hG; have := Gᶜ.connected_iff_diam_ne_zero.mp hGc
      have := mt G.diam_eq_one.mp hG_top; have := mt Gᶜ.diam_eq_one.mp hGc_top
      by_cases hG3 : 3 ≤ G.diam
      · exact monophonicNum_complementaryPrism_of_three_le_diam hG hG3
      · by_cases hGc3 : 3 ≤ Gᶜ.diam
        · rw [G.complementaryPrismComplEquiv.monophonicNum_eq]
          exact monophonicNum_complementaryPrism_of_three_le_diam hGc hGc3
        · exact monophonicNum_complementaryPrism_of_diam_eq_two_of_not_iso_c5
            (by omega) (by omega) hnc5

end ConnectedClassification

end Papers.arxiv_2208_10215
