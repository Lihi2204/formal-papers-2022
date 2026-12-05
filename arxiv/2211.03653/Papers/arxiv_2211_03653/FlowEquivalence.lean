module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianlorenzo D'Angelo, Esmaeil Delfaraz,
   "Approximation algorithms for Node-weighted Steiner Problems: Digraphs with Additive Prizes
   and Graphs with Submodular Prizes", arXiv:2211.03653, https://arxiv.org/abs/2211.03653.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03653.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix A: Equivalence of Path-Flow and Arc-Flow Constraints (`arXiv:2211.03653`)

Under standard Lean axioms, this module formalizes Appendix A (`Appendix.tex:7-34`) of
Gianlorenzo D'Angelo and Esmaeil Delfaraz (`arXiv:2211.03653`), proving the
exact equivalence between the exponential-variable path-flow constraints `SatisfiesConst1`
(`\eqref{const1}`) and the polynomial-variable node-capacitated multi-commodity arc-flow
constraints `SatisfiesConst2` (`\eqref{const2}`) via directed cycle cancellation and simple-path
flow decomposition (`exists_const1_iff_exists_const2`).
-/

public section

namespace Papers.arxiv_2211_03653

section ZipHelpers

variable {V : Type*}

/-- Whether directed arc `(w, u)` appears consecutively along `P.verts`. -/
def SimpleDirPath.hasArc {D : _root_.Digraph V} {a b : V} (P : SimpleDirPath D a b)
    (w u : V) : Prop :=
  (w, u) ∈ P.verts.zip P.verts.tail

private lemma mem_of_mem_zip {α β : Type*} {l₁ : List α} {l₂ : List β} {a : α} {b : β}
    (h : (a, b) ∈ l₁.zip l₂) : a ∈ l₁ ∧ b ∈ l₂ := by
  induction l₁ generalizing l₂ with
  | nil => simp at h
  | cons x xs ih =>
    rcases l₂ with _ | ⟨y, ys⟩
    · simp at h
    · rcases List.mem_cons.mp h with h_eq | h_tl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h_eq
        exact ⟨List.mem_cons_self, List.mem_cons_self⟩
      · obtain ⟨ha, hb⟩ := ih h_tl
        exact ⟨List.mem_cons_of_mem x ha, List.mem_cons_of_mem y hb⟩

private lemma zip_append_left_of_le {α β : Type*} {l₁ l₂ : List α} {l₃ : List β}
    (hle : l₃.length ≤ l₁.length) : (l₁ ++ l₂).zip l₃ = l₁.zip l₃ := by
  induction l₁ generalizing l₃ with
  | nil =>
    rcases l₃ with _ | ⟨_, _⟩
    · simp
    · simp at hle
  | cons x xs ih =>
    rcases l₃ with _ | ⟨y, ys⟩
    · simp
    · simp only [List.length_cons, Nat.add_le_add_iff_right] at hle
      simp [ih hle]

private lemma nodup_zip_properties {l : List V} (hne : l ≠ []) (hnd : l.Nodup) :
    (∀ w u, (w, u) ∈ l.zip l.tail → w ∈ l ∧ u ∈ l) ∧
    (∀ u, ¬ (l.getLast hne, u) ∈ l.zip l.tail) ∧
    (∀ w, ¬ (w, l.head hne) ∈ l.zip l.tail) ∧
    (l.head hne ≠ l.getLast hne → ∃! w, (w, l.getLast hne) ∈ l.zip l.tail) ∧
    (∀ x ∈ l, x ≠ l.getLast hne → ∃! u, (x, u) ∈ l.zip l.tail) ∧
    (∀ x ∈ l, x ≠ l.head hne → ∃! w, (w, x) ∈ l.zip l.tail) := by
  induction l with
  | nil => exact absurd rfl hne
  | cons x₀ rest ih =>
    rcases rest with _ | ⟨b, rest'⟩
    · simp [List.tail]
    · have hne' : b :: rest' ≠ [] := List.cons_ne_nil b rest'
      obtain ⟨hx₀_not, hnd'⟩ := List.nodup_cons.mp hnd
      obtain ⟨hmem', hno_out_last', hno_in_head', h_in_last', h_out', h_in'⟩ := ih hne' hnd'
      have hx₀b : x₀ ≠ b := fun h ↦ hx₀_not (h ▸ List.mem_cons_self)
      have hx₀_not_zip : ∀ z, ¬ (z, x₀) ∈ (b :: rest').zip rest' :=
        fun z hz ↦ hx₀_not (hmem' z x₀ hz).2
      have hx₀_not_src : ∀ z, ¬ (x₀, z) ∈ (b :: rest').zip rest' :=
        fun z hz ↦ hx₀_not (hmem' x₀ z hz).1
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro w u hwu
        rcases List.mem_cons.mp hwu with h_eq | hwu'
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h_eq
          exact ⟨List.mem_cons_self, List.mem_cons_of_mem w List.mem_cons_self⟩
        · exact ⟨List.mem_cons_of_mem x₀ (hmem' w u hwu').1,
            List.mem_cons_of_mem x₀ (hmem' w u hwu').2⟩
      · intro u hu
        rw [List.getLast_cons hne'] at hu
        rcases List.mem_cons.mp hu with h_eq | hu'
        · obtain ⟨halast, _⟩ := Prod.mk.inj h_eq
          exact hx₀_not (halast.symm ▸ List.getLast_mem hne')
        · exact hno_out_last' u hu'
      · intro w hw
        rw [List.head_cons] at hw
        rcases List.mem_cons.mp hw with h_eq | hw'
        · obtain ⟨_, hbx₀⟩ := Prod.mk.inj h_eq
          exact hx₀b hbx₀
        · exact hx₀_not_zip w hw'
      · intro _
        rw [List.getLast_cons hne']
        simp only [List.tail_cons, List.zip_cons_cons]
        by_cases hblast : b = (b :: rest').getLast hne'
        · refine ⟨x₀, List.mem_cons.mpr (Or.inl (Prod.ext rfl hblast.symm)), fun w hw ↦ ?_⟩
          rcases List.mem_cons.mp hw with h_eq | hw'
          · exact (Prod.mk.inj h_eq).1
          · have hno_b : ¬ (w, b) ∈ (b :: rest').zip rest' := hno_in_head' w
            rw [← hblast] at hw'
            exact absurd hw' hno_b
        · obtain ⟨w₀, hw₀, huniq₀⟩ := h_in_last' hblast
          refine ⟨w₀, List.mem_cons_of_mem _ hw₀, fun w hw ↦ ?_⟩
          rcases List.mem_cons.mp hw with h_eq | hw'
          · exact absurd (Prod.mk.inj h_eq).2.symm hblast
          · exact huniq₀ w hw'
      · intro x hx hxl
        rw [List.getLast_cons hne'] at hxl
        simp only [List.tail_cons, List.zip_cons_cons]
        rcases List.mem_cons.mp hx with rfl | hx'
        · refine ⟨b, List.mem_cons_self, fun u hu ↦ ?_⟩
          rcases List.mem_cons.mp hu with h_eq | hu'
          · exact (Prod.mk.inj h_eq).2
          · exact absurd hu' (hx₀_not_src u)
        · obtain ⟨u₀, hu₀, huniq₀⟩ := h_out' x hx' hxl
          refine ⟨u₀, List.mem_cons_of_mem _ hu₀, fun u hu ↦ ?_⟩
          rcases List.mem_cons.mp hu with h_eq | hu'
          · obtain ⟨hxx₀, _⟩ := Prod.mk.inj h_eq
            exact absurd (hxx₀ ▸ hx') hx₀_not
          · exact huniq₀ u hu'
      · intro x hx hxh
        rw [List.head_cons] at hxh
        have hx' : x ∈ b :: rest' := (List.mem_cons.mp hx).resolve_left hxh
        simp only [List.tail_cons, List.zip_cons_cons]
        by_cases hxb : x = b
        · subst x
          refine ⟨x₀, List.mem_cons_self, fun w hw ↦ ?_⟩
          rcases List.mem_cons.mp hw with h_eq | hw'
          · exact (Prod.mk.inj h_eq).1
          · exact absurd hw' (hno_in_head' w)
        · obtain ⟨w₀, hw₀, huniq₀⟩ := h_in' x hx' hxb
          refine ⟨w₀, List.mem_cons_of_mem _ hw₀, fun w hw ↦ ?_⟩
          rcases List.mem_cons.mp hw with h_eq | hw'
          · exact absurd (Prod.mk.inj h_eq).2 hxb
          · exact huniq₀ w hw'

private lemma hasArc_adj {D : _root_.Digraph V} {a b w u : V} (P : SimpleDirPath D a b)
    (h : P.hasArc w u) : D.Adj w u := by
  have hchain : ∀ (l : List V), l.IsChain D.Adj → ∀ x y, (x, y) ∈ l.zip l.tail → D.Adj x y := by
    intro l hl x y hxy
    induction l with
    | nil => simp at hxy
    | cons c rest ih =>
      rcases rest with _ | ⟨d, rest'⟩
      · simp at hxy
      · obtain ⟨hcd, hrest⟩ := List.isChain_cons_cons.mp hl
        rcases List.mem_cons.mp hxy with h_eq | hxy'
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h_eq
          exact hcd
        · exact ih hrest hxy'
  exact hchain P.verts P.isChain w u h

end ZipHelpers

section AppendixAEquivalence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exponential-variable path-flow constraints `(Const1)` (`Appendix.tex:13-18`). -/
@[expose]
def SatisfiesConst1 (D : _root_.Digraph V) (r : V) (x : V → ℝ)
    (fPath : ∀ v : V, SimpleDirPath D r v → ℝ) : Prop :=
  (∀ v : V, v ≠ r → ∀ P : SimpleDirPath D r v, 0 ≤ fPath v P ∧ fPath v P ≤ 1) ∧
  (∀ v : V, v ≠ r → ∑ P : SimpleDirPath D r v, fPath v P = x v) ∧
  (∀ v : V, v ≠ r → ∀ w : V, w ≠ v →
    (∑ P ∈ Finset.univ.filter (fun P : SimpleDirPath D r v ↦ w ∈ P.vertSet), fPath v P) ≤ x w)

/-- Polynomial-variable arc-flow constraints `(Const2)` (`Appendix.tex:20-28`), where `fArc v w u`
is the commodity-`v` flow on directed arc `(w, u)` of `D` (`0` off `D.Adj` and `0` leaving sink
`v`, per `Appendix.tex:27-28`). -/
@[expose]
def SatisfiesConst2 (D : _root_.Digraph V) (r : V) (x : V → ℝ)
    (fArc : V → V → V → ℝ) : Prop :=
  (∀ v w u : V, v ≠ r → 0 ≤ fArc v w u ∧ fArc v w u ≤ 1) ∧
  (∀ v w u : V, v ≠ r → ¬ D.Adj w u → fArc v w u = 0) ∧
  (∀ v u : V, v ≠ r → fArc v v u = 0) ∧
  (∀ v : V, v ≠ r → ∑ w : V, fArc v w v = x v) ∧
  (∀ v : V, v ≠ r → ∀ w : V, w ≠ v → ∑ u : V, fArc v w u ≤ x w) ∧
  (∀ v : V, v ≠ r → ∀ w : V, w ≠ r → w ≠ v → ∑ u : V, fArc v w u = ∑ u : V, fArc v u w)

/-- Forward direction of Appendix A (`\label{apx:lp}`, `Appendix.tex:13-34`): any path-flow
assignment satisfying `(Const1)` (with `x w ≤ 1`) induces a polynomial-size arc-flow assignment
satisfying `(Const2)`. -/
theorem exists_const2_of_const1 {D : _root_.Digraph V} {r : V} {x : V → ℝ}
    (hx_le1 : ∀ w : V, x w ≤ 1) {fPath : ∀ v : V, SimpleDirPath D r v → ℝ}
    (h1 : SatisfiesConst1 D r x fPath) :
    ∃ fArc : V → V → V → ℝ, SatisfiesConst2 D r x fArc := by
  classical
  obtain ⟨hf_bounds, hf_tot, hf_cap⟩ := h1
  let fArc : V → V → V → ℝ := fun v w u ↦
    if v = r then 0
    else ∑ P : SimpleDirPath D r v, if P.hasArc w u then fPath v P else 0
  have hsum_out : ∀ (v : V), v ≠ r → ∀ w : V, w ≠ v →
      ∑ u : V, fArc v w u =
        ∑ P ∈ Finset.univ.filter (fun P : SimpleDirPath D r v ↦ w ∈ P.vertSet), fPath v P := by
    intro v hvr w hwv
    simp only [fArc, hvr, ↓reduceIte]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    obtain ⟨hmem, _, _, _, hout, _⟩ := nodup_zip_properties P.ne_nil P.nodup
    by_cases hwP : w ∈ P.vertSet
    · rw [ite_eq_left hwP]
      have hw_l : w ∈ P.verts := List.mem_toFinset.mp hwP
      have hw_nl : w ≠ P.verts.getLast P.ne_nil := by rwa [P.getLast_eq]
      obtain ⟨u₀, hu₀, huniq⟩ := hout w hw_l hw_nl
      rw [Finset.sum_eq_single u₀]
      · exact ite_eq_left hu₀
      · intro u _ hne
        exact ite_eq_right fun hwu ↦ hne (huniq u hwu)
      · intro habs
        exact absurd (Finset.mem_univ u₀) habs
    · rw [ite_eq_right hwP]
      refine Finset.sum_eq_zero fun u _ ↦ ite_eq_right fun hwu ↦ hwP ?_
      exact List.mem_toFinset.mpr (hmem w u hwu).1
  have hsum_in : ∀ (v : V), v ≠ r → ∀ w : V, w ≠ r →
      ∑ u : V, fArc v u w =
        ∑ P ∈ Finset.univ.filter (fun P : SimpleDirPath D r v ↦ w ∈ P.vertSet), fPath v P := by
    intro v hvr w hwr
    simp only [fArc, hvr, ↓reduceIte]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    obtain ⟨hmem, _, _, _, _, hin⟩ := nodup_zip_properties P.ne_nil P.nodup
    by_cases hwP : w ∈ P.vertSet
    · rw [ite_eq_left hwP]
      have hw_l : w ∈ P.verts := List.mem_toFinset.mp hwP
      have hw_nh : w ≠ P.verts.head P.ne_nil := by rwa [P.head_eq]
      obtain ⟨u₀, hu₀, huniq⟩ := hin w hw_l hw_nh
      rw [Finset.sum_eq_single u₀]
      · exact ite_eq_left hu₀
      · intro u _ hne
        exact ite_eq_right fun huw ↦ hne (huniq u huw)
      · intro habs
        exact absurd (Finset.mem_univ u₀) habs
    · rw [ite_eq_right hwP]
      refine Finset.sum_eq_zero fun u _ ↦ ite_eq_right fun huw ↦ hwP ?_
      exact List.mem_toFinset.mpr (hmem u w huw).2
  refine ⟨fArc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v w u hvr
    have hnn : 0 ≤ fArc v w u := by
      simp only [fArc, hvr, ↓reduceIte]
      exact Finset.sum_nonneg fun P _ ↦ by
        by_cases h : P.hasArc w u
        · rw [ite_eq_left h]; exact (hf_bounds v hvr P).1
        · rw [ite_eq_right h]
    refine ⟨hnn, ?_⟩
    by_cases hwv : w = v
    · subst w
      simp only [fArc, hvr, ↓reduceIte]
      have h0 : (∑ P : SimpleDirPath D r v, if P.hasArc v u then fPath v P else 0) = 0 := by
        refine Finset.sum_eq_zero fun P _ ↦ ite_eq_right fun hvu ↦ ?_
        obtain ⟨_, hno_out, _, _, _, _⟩ := nodup_zip_properties P.ne_nil P.nodup
        exact hno_out u (P.getLast_eq.symm ▸ hvu)
      linarith
    · have hle_sum : fArc v w u ≤ ∑ z : V, fArc v w z :=
        Finset.single_le_sum (fun z _ ↦ by
          simp only [fArc, hvr, ↓reduceIte]
          exact Finset.sum_nonneg fun P _ ↦ by
            by_cases h : P.hasArc w z
            · rw [ite_eq_left h]; exact (hf_bounds v hvr P).1
            · rw [ite_eq_right h]) (Finset.mem_univ u)
      exact hle_sum.trans
        ((hsum_out v hvr w hwv).trans_le ((hf_cap v hvr w hwv).trans (hx_le1 w)))
  · intro v w u hvr hnot_adj
    simp only [fArc, hvr, ↓reduceIte]
    exact Finset.sum_eq_zero fun P _ ↦ ite_eq_right fun hwu ↦ hnot_adj (hasArc_adj P hwu)
  · intro v u hvr
    simp only [fArc, hvr, ↓reduceIte]
    refine Finset.sum_eq_zero fun P _ ↦ ite_eq_right fun hvu ↦ ?_
    obtain ⟨_, hno_out, _, _, _, _⟩ := nodup_zip_properties P.ne_nil P.nodup
    exact hno_out u (P.getLast_eq.symm ▸ hvu)
  · intro v hvr
    rw [hsum_in v hvr v hvr]
    have hall : Finset.univ.filter (fun P : SimpleDirPath D r v ↦ v ∈ P.vertSet) = Finset.univ :=
      Finset.filter_eq_self.mpr fun P _ ↦ P.end_mem_vertSet
    rw [hall, hf_tot v hvr]
  · intro v hvr w hwv
    rw [hsum_out v hvr w hwv]
    exact hf_cap v hvr w hwv
  · intro v hvr w hwr hwv
    rw [hsum_out v hvr w hwv, hsum_in v hvr w hwr]

private lemma decompose_single_commodity {D : _root_.Digraph V} {r v : V} (hvr : v ≠ r) :
    ∀ (k : ℕ) (g : V → V → ℝ) (cap : V → ℝ) (val : ℝ),
      ((Finset.univ ×ˢ Finset.univ).filter fun e : V × V ↦ 0 < g e.1 e.2).card ≤ k →
      (∀ w u, 0 ≤ g w u) →
      (∀ w u, ¬ D.Adj w u → g w u = 0) →
      (∀ u, g v u = 0) →
      ∑ w : V, g w v = val →
      (∀ w, w ≠ v → ∑ u : V, g w u ≤ cap w) →
      (∀ w, w ≠ r → w ≠ v → ∑ u : V, g w u = ∑ u : V, g u w) →
      ∃ fp : SimpleDirPath D r v → ℝ,
        (∀ P, 0 ≤ fp P) ∧
        ∑ P : SimpleDirPath D r v, fp P = val ∧
        ∀ w, w ≠ v →
          (∑ P ∈ Finset.univ.filter (fun P : SimpleDirPath D r v ↦ w ∈ P.vertSet), fp P) ≤
            cap w := by
  classical
  intro k
  induction k with
  | zero =>
    intro g cap val hk hg_nn _ _ hval hcap _
    have hg0 : ∀ w u, g w u = 0 := by
      intro w u
      by_contra hne
      have hpos : 0 < g w u := lt_of_le_of_ne (hg_nn w u) (Ne.symm hne)
      have hmem : (w, u) ∈ (Finset.univ ×ˢ Finset.univ).filter fun e : V × V ↦ 0 < g e.1 e.2 :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ w, Finset.mem_univ u⟩, hpos⟩
      have hcpos := Finset.card_pos.mpr ⟨(w, u), hmem⟩
      omega
    have hval0 : val = 0 := by
      rw [← hval]
      exact Finset.sum_eq_zero fun w _ ↦ hg0 w v
    refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, by simp [hval0], fun w hwv ↦ ?_⟩
    simp only [Finset.sum_const_zero]
    have hc0 : 0 ≤ cap w := by
      have hle := hcap w hwv
      simpa [hg0] using hle
    exact hc0
  | succ k' ih =>
    intro g cap val hk hg_nn hg_adj hg_sink hval hcap hcons
    let posAdj : V → V → Prop := fun a b ↦ 0 < g a b
    by_cases hcyc : ∃ z₀ : V, Relation.TransGen posAdj z₀ z₀
    · obtain ⟨z₀, htg⟩ := hcyc
      have hex_simple_cyc : ∃ cList : List V, ∃ hne : cList ≠ [],
          cList.Nodup ∧
          ∀ a b, (a, b) ∈ cList.zip (cList.tail ++ [cList.head hne]) → 0 < g a b := by
        have hex_walk : ∃ n : ℕ, ∃ x : V, ∃ mid : List V,
            mid.length = n ∧ ((x :: mid) ++ [x]).IsChain posAdj := by
          have hwalk : ∀ {a b : V}, Relation.TransGen posAdj a b →
              ∃ mid : List V, ((a :: mid) ++ [b]).IsChain posAdj := by
            intro a b hab
            induction hab with
            | single h => exact ⟨[], List.isChain_cons_cons.mpr ⟨h, List.isChain_singleton _⟩⟩
            | @tail d e _ hde ihw =>
              obtain ⟨mid, hmid⟩ := ihw
              refine ⟨mid ++ [d], ?_⟩
              have heq_l : (a :: (mid ++ [d])) ++ [e] = ((a :: mid) ++ [d]) ++ [e] := by
                simp [List.append_assoc]
              rw [heq_l]
              refine hmid.append (List.isChain_singleton e) fun p hp q hq ↦ ?_
              have hpd : p = d := by
                rw [Option.mem_def, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil d [])] at hp
                simp only [List.getLast?_singleton, Option.some.injEq] at hp
                exact hp.symm
              have hqe : q = e := by
                simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hq
                exact hq.symm
              exact hpd ▸ hqe ▸ hde
          obtain ⟨mid, hmid⟩ := hwalk htg
          exact ⟨mid.length, z₀, mid, rfl, hmid⟩
        let n₀ := Nat.find hex_walk
        obtain ⟨x, mid, hlen, hch⟩ := Nat.find_spec hex_walk
        have hnd : (x :: mid).Nodup := by
          by_contra hnot_nd
          rw [List.nodup_iff_injective_get] at hnot_nd
          unfold Function.Injective at hnot_nd
          push Not at hnot_nd
          obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, hij_eq, hij_ne⟩ := hnot_nd
          have hij_val : i ≠ j := fun h ↦ hij_ne (Fin.ext h)
          wlog hlt : i < j generalizing i j
          · exact this j hj i hi hij_eq.symm hij_ne.symm hij_val.symm (by omega)
          let W := (x :: mid) ++ [x]
          have hW_len : W.length = n₀ + 2 := by
            dsimp only [W, n₀]
            simp [hlen]
          let sub := (W.drop i).take (j - i + 1)
          have hsub_len : sub.length = j - i + 1 := by
            simp only [sub, List.length_take, List.length_drop, hW_len]
            simp only [List.length_cons, hlen] at hj
            dsimp only [n₀] at *
            omega
          have hsub_ch : sub.IsChain posAdj := (hch.drop i).take (j - i + 1)
          have h0 : sub[0]'(by rw [hsub_len]; omega) = (x :: mid)[i] := by
            simp only [sub, List.getElem_take, List.getElem_drop, Nat.add_zero]
            exact List.getElem_append_left hi
          have hlast_idx : sub[j - i]'(by rw [hsub_len]; omega) = (x :: mid)[j] := by
            simp only [sub, List.getElem_take, List.getElem_drop, Nat.add_sub_cancel' hlt.le]
            exact List.getElem_append_left hj
          have hy_eq : sub[0]'(by rw [hsub_len]; omega) =
              sub[j - i]'(by rw [hsub_len]; omega) :=
            h0.trans (hij_eq.trans hlast_idx.symm)
          let y := sub[0]'(by rw [hsub_len]; omega)
          have hsub_decomp : sub = (y :: sub.tail.dropLast) ++ [y] := by
            rcases hsub_c : sub with _ | ⟨s₀, srest⟩
            · simp [hsub_c] at hsub_len
            · rcases srest.eq_nil_or_concat with hnil | ⟨mid', slast, hcat⟩
              · simp [hsub_c, hnil] at hsub_len; omega
              · rw [List.concat_eq_append] at hcat
                have hs₀ : s₀ = y := by simp [y, hsub_c]
                have hslast : slast = y := by
                  have hlast_get : sub[j - i]'(by rw [hsub_len]; omega) = slast := by
                    have hlen_cat : (s₀ :: (mid' ++ [slast])).length = j - i + 1 := by
                      simpa [hsub_c, hcat] using hsub_len
                    have hji : j - i = mid'.length + 1 := by
                      simp only [List.length_cons, List.length_append,
                        List.length_nil] at hlen_cat
                      omega
                    simp [hsub_c, hcat, hji]
                  exact hlast_get.symm.trans hy_eq.symm
                simp [hs₀, hcat, hslast]
          have hmid'_len : sub.tail.dropLast.length < n₀ := by
            simp only [List.length_dropLast, List.length_tail, hsub_len]
            simp only [List.length_cons, hlen] at hj
            omega
          rw [hsub_decomp] at hsub_ch
          exact Nat.find_min hex_walk hmid'_len ⟨y, sub.tail.dropLast, rfl, hsub_ch⟩
        refine ⟨x :: mid, List.cons_ne_nil x mid, hnd, ?_⟩
        intro a b hab
        simp only [List.tail_cons, List.head_cons] at hab
        have hchain_zip : ∀ (l : List V), l.IsChain posAdj →
            ∀ p q, (p, q) ∈ l.zip l.tail → posAdj p q := by
          intro l hl p q hpq
          induction l with
          | nil => simp at hpq
          | cons c rest ihc =>
            rcases rest with _ | ⟨d, rest'⟩
            · simp at hpq
            · obtain ⟨hcd, hrest⟩ := List.isChain_cons_cons.mp hl
              rcases List.mem_cons.mp hpq with h_eq | hpq'
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h_eq
                exact hcd
              · exact ihc hrest hpq'
        have hzip_eq :
            ((x :: mid) ++ [x]).zip (((x :: mid) ++ [x]).tail) = (x :: mid).zip (mid ++ [x]) :=
          zip_append_left_of_le (by simp)
        exact hchain_zip ((x :: mid) ++ [x]) hch a b (hzip_eq.symm ▸ hab)
      obtain ⟨cList, hc_ne, hc_nd, hc_pos⟩ := hex_simple_cyc
      let cycArcs : Finset (V × V) := (cList.zip (cList.tail ++ [cList.head hc_ne])).toFinset
      have hcyc_ne : cycArcs.Nonempty := by
        rcases hc_eq : cList with _ | ⟨a, rest⟩
        · exact absurd hc_eq hc_ne
        · rcases rest with _ | ⟨b, rest'⟩
          · exact ⟨(a, a), by simp [cycArcs, hc_eq]⟩
          · exact ⟨(a, b), by simp [cycArcs, hc_eq]⟩
      obtain ⟨e₀, he₀, hmin⟩ := cycArcs.exists_min_image (fun e ↦ g e.1 e.2) hcyc_ne
      let δ := g e₀.1 e₀.2
      have hδ_pos : 0 < δ := hc_pos e₀.1 e₀.2 (List.mem_toFinset.mp he₀)
      let g' : V → V → ℝ := fun w u ↦ if (w, u) ∈ cycArcs then g w u - δ else g w u
      have hg'_nn : ∀ w u, 0 ≤ g' w u := fun w u ↦ by
        dsimp only [g']
        by_cases h : (w, u) ∈ cycArcs
        · rw [ite_eq_left h]
          exact sub_nonneg.mpr (hmin (w, u) h)
        · rw [ite_eq_right h]
          exact hg_nn w u
      have hcard_lt :
          ((Finset.univ ×ˢ Finset.univ).filter fun e : V × V ↦ 0 < g' e.1 e.2).card ≤ k' := by
        have hssub :
            ((Finset.univ ×ˢ Finset.univ).filter fun e : V × V ↦ 0 < g' e.1 e.2) ⊂
              ((Finset.univ ×ˢ Finset.univ).filter fun e : V × V ↦ 0 < g e.1 e.2) := by
          refine ⟨fun e he ↦ ?_, fun hsub ↦ ?_⟩
          · have hp : 0 < g' e.1 e.2 := (Finset.mem_filter.mp he).2
            refine Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
            dsimp only [g'] at hp
            by_cases h : e ∈ cycArcs
            · rw [ite_eq_left h] at hp; linarith
            · rwa [ite_eq_right h] at hp
          · have he₀_old : e₀ ∈ (Finset.univ ×ˢ Finset.univ).filter
                fun e : V × V ↦ 0 < g e.1 e.2 :=
              Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hδ_pos⟩
            have he₀_new := (Finset.mem_filter.mp (hsub he₀_old)).2
            dsimp only [g'] at he₀_new
            rw [ite_eq_left he₀] at he₀_new
            dsimp only [δ] at he₀_new
            linarith
        have hlt := Finset.card_lt_card hssub
        omega
      have hcyc_deg : ∀ w : V,
          (Finset.univ.filter fun u ↦ (w, u) ∈ cycArcs).card = (if w ∈ cList then 1 else 0) ∧
          (Finset.univ.filter fun u ↦ (u, w) ∈ cycArcs).card = (if w ∈ cList then 1 else 0) := by
        intro w
        let rot := cList.tail ++ [cList.head hc_ne]
        have hlen_rot : rot.length = cList.length := by
          rcases h_cl : cList with _ | ⟨a, rest⟩
          · exact absurd h_cl hc_ne
          · simp [rot, h_cl]
        have hperm : rot.Perm cList := by
          rcases h_cl : cList with _ | ⟨a, rest⟩
          · exact absurd h_cl hc_ne
          · simp only [rot, h_cl, List.tail_cons, List.head_cons]
            exact List.perm_append_singleton a rest
        have hnd_rot : rot.Nodup := hperm.nodup_iff.mpr hc_nd
        by_cases hw : w ∈ cList
        · rw [ite_eq_left hw]
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
          have hi_rot : i < rot.length := hlen_rot ▸ hi
          have hout_eq : (Finset.univ.filter fun u ↦ (cList[i], u) ∈ cycArcs) = {rot[i]} := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              cycArcs, List.mem_toFinset, List.mem_iff_getElem, List.getElem_zip,
              List.length_zip]
            constructor
            · rintro ⟨j, hj, h_eq⟩
              obtain ⟨hj1, hj2⟩ := Prod.mk.inj h_eq
              have hj_cl : j < cList.length := (Nat.lt_min.mp hj).1
              have hji : j = i := (hc_nd.getElem_inj_iff (i := j) (j := i)).mp hj1
              rw [← hj2]
              congr 1
            · rintro rfl
              exact ⟨i, Nat.lt_min.mpr ⟨hi, hi_rot⟩, rfl⟩
          have hw_rot : cList[i] ∈ rot := hperm.mem_iff.mpr (List.getElem_mem hi)
          obtain ⟨j, hj, hrot_j⟩ := List.getElem_of_mem hw_rot
          have hj_cl : j < cList.length := hlen_rot ▸ hj
          have hin_eq : (Finset.univ.filter fun u ↦ (u, cList[i]) ∈ cycArcs) = {cList[j]} := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              cycArcs, List.mem_toFinset, List.mem_iff_getElem, List.getElem_zip,
              List.length_zip]
            constructor
            · rintro ⟨k, hk, h_eq⟩
              obtain ⟨hk1, hk2⟩ := Prod.mk.inj h_eq
              have hk_rot : k < rot.length := (Nat.lt_min.mp hk).2
              have hkj : k = j := (hnd_rot.getElem_inj_iff (i := k) (j := j)).mp
                (hk2.trans hrot_j.symm)
              rw [← hk1]
              congr 1
            · rintro rfl
              exact ⟨j, Nat.lt_min.mpr ⟨hj_cl, hj⟩, Prod.ext rfl hrot_j⟩
          rw [hout_eq, hin_eq, Finset.card_singleton]
          exact ⟨rfl, rfl⟩
        · rw [ite_eq_right hw]
          have hout_empty : (Finset.univ.filter fun u ↦ (w, u) ∈ cycArcs) = ∅ := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, cycArcs, List.mem_toFinset]
            exact fun hmem ↦ hw (mem_of_mem_zip hmem).1
          have hin_empty : (Finset.univ.filter fun u ↦ (u, w) ∈ cycArcs) = ∅ := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, cycArcs, List.mem_toFinset]
            exact fun hmem ↦ hw (hperm.mem_iff.mp (mem_of_mem_zip hmem).2)
          rw [hout_empty, hin_empty, Finset.card_empty]
          exact ⟨rfl, rfl⟩
      have hsum_out_g' : ∀ w : V,
          ∑ u : V, g' w u = ∑ u : V, g w u - (if w ∈ cList then δ else 0) := by
        intro w
        have hrew : ∀ u : V, g' w u = g w u - (if (w, u) ∈ cycArcs then δ else 0) := fun u ↦ by
          dsimp only [g']
          by_cases h : (w, u) ∈ cycArcs <;> simp [h]
        simp only [hrew, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const,
          (hcyc_deg w).1]
        by_cases hw : w ∈ cList <;> simp [hw]
      have hsum_in_g' : ∀ w : V,
          ∑ u : V, g' u w = ∑ u : V, g u w - (if w ∈ cList then δ else 0) := by
        intro w
        have hrew : ∀ u : V, g' u w = g u w - (if (u, w) ∈ cycArcs then δ else 0) := fun u ↦ by
          dsimp only [g']
          by_cases h : (u, w) ∈ cycArcs <;> simp [h]
        simp only [hrew, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const,
          (hcyc_deg w).2]
        by_cases hw : w ∈ cList <;> simp [hw]
      have hv_not_cyc : v ∉ cList := by
        intro hv_mem
        obtain ⟨u, hu⟩ :=
          Finset.card_pos.mp (by rw [(hcyc_deg v).1, ite_eq_left hv_mem]; norm_num)
        have huv : (v, u) ∈ cycArcs := (Finset.mem_filter.mp hu).2
        have hpos_vu : 0 < g v u := hc_pos v u (List.mem_toFinset.mp huv)
        linarith [hg_sink u]
      refine ih g' cap val hcard_lt hg'_nn ?_ ?_ ?_ ?_ ?_
      · intro w u hna
        dsimp only [g']
        by_cases h : (w, u) ∈ cycArcs
        · exfalso
          exact hna (by
            by_contra hna'
            linarith [hg_adj w u hna', hc_pos w u (List.mem_toFinset.mp h)])
        · rw [ite_eq_right h]; exact hg_adj w u hna
      · intro u
        dsimp only [g']
        have hnot : (v, u) ∉ cycArcs := fun h ↦
          hv_not_cyc (mem_of_mem_zip (List.mem_toFinset.mp h)).1
        rw [ite_eq_right hnot, hg_sink u]
      · rw [hsum_in_g' v, ite_eq_right hv_not_cyc, sub_zero, hval]
      · intro w hwv
        rw [hsum_out_g' w]
        have hsub_nn : 0 ≤ (if w ∈ cList then δ else 0) := by
          by_cases hw : w ∈ cList <;> simp [hw, hδ_pos.le]
        linarith [hcap w hwv]
      · intro w hwr hwv
        rw [hsum_out_g' w, hsum_in_g' w, hcons w hwr hwv]
    · push Not at hcyc
      by_cases hval_pos : val ≤ 0
      · have hval0 : val = 0 := le_antisymm hval_pos (hval ▸ Finset.sum_nonneg fun w _ ↦ hg_nn w v)
        refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, by simp [hval0], fun w hwv ↦ ?_⟩
        simp only [Finset.sum_const_zero]
        exact (Finset.sum_nonneg fun u _ ↦ hg_nn w u).trans (hcap w hwv)
      · push Not at hval_pos
        have hpred : ∀ y : V, (∃ x, posAdj x y) →
            Relation.ReflTransGen posAdj r y := by
          intro y hex
          have hstep : ∀ m : ℕ,
              Relation.ReflTransGen posAdj r y ∨
              ∃ z : V, (z = r ∨ ∃ x, posAdj x z) ∧
                ∃ suf : List V, suf.length = m ∧ (z :: suf).Nodup ∧
                  (z :: suf).IsChain posAdj ∧
                  (z :: suf).getLast (List.cons_ne_nil z suf) = y := by
            intro m
            induction m with
            | zero =>
              exact Or.inr ⟨y, Or.inr hex, [], rfl, List.nodup_singleton y,
                List.isChain_singleton y, rfl⟩
            | succ m' ihm =>
              rcases ihm with hr_done | ⟨z, hzr_or, suf, hsuf_len, hnd_zs, hch_zs, hlast_zs⟩
              · exact Or.inl hr_done
              · by_cases hzr : z = r
                · subst z
                  left
                  have hchain_rtg : ∀ (a : V) (l : List V),
                      (a :: l).IsChain posAdj →
                      Relation.ReflTransGen posAdj a
                        ((a :: l).getLast (List.cons_ne_nil a l)) := by
                    intro a l hl
                    induction l generalizing a with
                    | nil => exact .refl
                    | cons b l' ihl =>
                      obtain ⟨hab, hbl⟩ := List.isChain_cons_cons.mp hl
                      exact Relation.ReflTransGen.head hab (ihl b hbl)
                  exact hlast_zs ▸ hchain_rtg r suf hch_zs
                · obtain ⟨x, hxz⟩ := hzr_or.resolve_left hzr
                  have hx_not : x ∉ z :: suf := by
                    intro hx_mem
                    have htg_walk : ∀ (a : V) (l : List V),
                        (a :: l).IsChain posAdj →
                        ∀ q ∈ l, Relation.TransGen posAdj a q := by
                      intro a l hl q hq
                      induction l generalizing a with
                      | nil => simp at hq
                      | cons b l' ihl =>
                        obtain ⟨hab, hbl⟩ := List.isChain_cons_cons.mp hl
                        rcases List.mem_cons.mp hq with rfl | hq'
                        · exact .single hab
                        · exact Relation.TransGen.head hab (ihl b hbl hq')
                    have hcyc_x : Relation.TransGen posAdj x x :=
                      htg_walk x (z :: suf) (List.isChain_cons_cons.mpr ⟨hxz, hch_zs⟩) x hx_mem
                    exact hcyc x hcyc_x
                  have hx_pred : x = r ∨ ∃ x', posAdj x' x := by
                    by_cases hxr : x = r
                    · exact Or.inl hxr
                    · right
                      have hxv : x ≠ v := fun h ↦ by
                        rw [h] at hxz
                        have hp : 0 < g v z := hxz
                        linarith [hg_sink z]
                      have hout_pos : 0 < ∑ u : V, g x u :=
                        lt_of_lt_of_le hxz
                          (Finset.single_le_sum (fun u _ ↦ hg_nn x u) (Finset.mem_univ z))
                      rw [hcons x hxr hxv] at hout_pos
                      by_contra hno
                      push Not at hno
                      have hin0 : ∑ u : V, g u x = 0 :=
                        Finset.sum_eq_zero fun u _ ↦
                          le_antisymm (not_lt.mp (hno u)) (hg_nn u x)
                      linarith
                  exact Or.inr ⟨x, hx_pred, z :: suf, by simp [hsuf_len],
                    List.nodup_cons.mpr ⟨hx_not, hnd_zs⟩,
                    List.isChain_cons_cons.mpr ⟨hxz, hch_zs⟩,
                    by simp [hlast_zs]⟩
          rcases hstep (Fintype.card V) with hr_done | ⟨z, _, suf, hsuf_len, hnd_zs, _, _⟩
          · exact hr_done
          · exfalso
            have hle := hnd_zs.length_le_card
            simp [hsuf_len] at hle
        have hv_in_pos : ∃ x, posAdj x v := by
          by_contra hno
          push Not at hno
          have h0 : ∑ w : V, g w v = 0 :=
            Finset.sum_eq_zero fun w _ ↦ le_antisymm (not_lt.mp (hno w)) (hg_nn w v)
          linarith
        have hrv_pos : Relation.ReflTransGen posAdj r v := hpred v hv_in_pos
        obtain ⟨P_pos⟩ := exists_simpleDirPath_of_reflTransGen (D := ⟨posAdj⟩) hrv_pos
        have hle_pos : (⟨posAdj⟩ : _root_.Digraph V) ≤ D := fun a b hab ↦ by
          by_contra hna
          have h0 := hg_adj a b hna
          have hp : 0 < g a b := hab
          linarith
        let P₀ : SimpleDirPath D r v := P_pos.mono hle_pos
        let pathArcs : Finset (V × V) := (P₀.verts.zip P₀.verts.tail).toFinset
        obtain ⟨hmem_zip, hno_out_last, _, h_in_last, hout_zip, hin_zip⟩ :=
          nodup_zip_properties P₀.ne_nil P₀.nodup
        have hpath_ne : pathArcs.Nonempty := by
          obtain ⟨w_last, hw_last, _⟩ :=
            h_in_last (by rw [P₀.head_eq, P₀.getLast_eq]; exact hvr.symm)
          exact ⟨(w_last, P₀.verts.getLast P₀.ne_nil), List.mem_toFinset.mpr hw_last⟩
        obtain ⟨e₀, he₀, hmin⟩ := pathArcs.exists_min_image (fun e ↦ g e.1 e.2) hpath_ne
        let δ := g e₀.1 e₀.2
        have hδ_pos : 0 < δ := hasArc_adj P_pos (List.mem_toFinset.mp he₀)
        let g' : V → V → ℝ := fun w u ↦ if (w, u) ∈ pathArcs then g w u - δ else g w u
        let cap' : V → ℝ := fun w ↦ if w ∈ P₀.vertSet ∧ w ≠ v then cap w - δ else cap w
        have hg'_nn : ∀ w u, 0 ≤ g' w u := fun w u ↦ by
          dsimp only [g']
          by_cases h : (w, u) ∈ pathArcs
          · rw [ite_eq_left h]
            exact sub_nonneg.mpr (hmin (w, u) h)
          · rw [ite_eq_right h]
            exact hg_nn w u
        have hcard_lt :
            ((Finset.univ ×ˢ Finset.univ).filter fun e : V × V ↦ 0 < g' e.1 e.2).card ≤ k' := by
          have hssub :
              ((Finset.univ ×ˢ Finset.univ).filter fun e : V × V ↦ 0 < g' e.1 e.2) ⊂
                ((Finset.univ ×ˢ Finset.univ).filter fun e : V × V ↦ 0 < g e.1 e.2) := by
            refine ⟨fun e he ↦ ?_, fun hsub ↦ ?_⟩
            · have hp : 0 < g' e.1 e.2 := (Finset.mem_filter.mp he).2
              refine Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
              dsimp only [g'] at hp
              by_cases h : e ∈ pathArcs
              · rw [ite_eq_left h] at hp; linarith
              · rwa [ite_eq_right h] at hp
            · have he₀_old : e₀ ∈ (Finset.univ ×ˢ Finset.univ).filter
                  fun e : V × V ↦ 0 < g e.1 e.2 :=
                Finset.mem_filter.mpr
                  ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hδ_pos⟩
              have he₀_new := (Finset.mem_filter.mp (hsub he₀_old)).2
              dsimp only [g'] at he₀_new
              rw [ite_eq_left he₀] at he₀_new
              dsimp only [δ] at he₀_new
              linarith
          have hlt := Finset.card_lt_card hssub
          omega
        have hout_deg : ∀ w : V, w ≠ v →
            (Finset.univ.filter fun u ↦ (w, u) ∈ pathArcs).card =
              if w ∈ P₀.vertSet then 1 else 0 := by
          intro w hwv
          by_cases hw : w ∈ P₀.vertSet
          · rw [ite_eq_left hw]
            obtain ⟨u₀, hu₀, huniq⟩ :=
              hout_zip w (List.mem_toFinset.mp hw) (by rwa [P₀.getLast_eq])
            have heq : (Finset.univ.filter fun u ↦ (w, u) ∈ pathArcs) = {u₀} := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                pathArcs, List.mem_toFinset]
              exact ⟨fun h ↦ huniq u h, fun h ↦ h ▸ hu₀⟩
            rw [heq, Finset.card_singleton]
          · rw [ite_eq_right hw]
            have heq : (Finset.univ.filter fun u ↦ (w, u) ∈ pathArcs) = ∅ := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, pathArcs, List.mem_toFinset]
              exact fun h ↦ hw (List.mem_toFinset.mpr (hmem_zip w u h).1)
            rw [heq, Finset.card_empty]
        have hin_deg : ∀ w : V, w ≠ r →
            (Finset.univ.filter fun u ↦ (u, w) ∈ pathArcs).card =
              if w ∈ P₀.vertSet then 1 else 0 := by
          intro w hwr
          by_cases hw : w ∈ P₀.vertSet
          · rw [ite_eq_left hw]
            obtain ⟨u₀, hu₀, huniq⟩ :=
              hin_zip w (List.mem_toFinset.mp hw) (by rwa [P₀.head_eq])
            have heq : (Finset.univ.filter fun u ↦ (u, w) ∈ pathArcs) = {u₀} := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                pathArcs, List.mem_toFinset]
              exact ⟨fun h ↦ huniq u h, fun h ↦ h ▸ hu₀⟩
            rw [heq, Finset.card_singleton]
          · rw [ite_eq_right hw]
            have heq : (Finset.univ.filter fun u ↦ (u, w) ∈ pathArcs) = ∅ := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, pathArcs, List.mem_toFinset]
              exact fun h ↦ hw (List.mem_toFinset.mpr (hmem_zip u w h).2)
            rw [heq, Finset.card_empty]
        have hsum_out_g' : ∀ w : V, w ≠ v →
            ∑ u : V, g' w u = ∑ u : V, g w u - (if w ∈ P₀.vertSet then δ else 0) := by
          intro w hwv
          have hrew : ∀ u : V, g' w u = g w u - (if (w, u) ∈ pathArcs then δ else 0) :=
            fun u ↦ by
              dsimp only [g']
              by_cases h : (w, u) ∈ pathArcs <;> simp [h]
          simp only [hrew, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const,
            hout_deg w hwv]
          by_cases hw : w ∈ P₀.vertSet <;> simp [hw]
        have hsum_in_g' : ∀ w : V, w ≠ r →
            ∑ u : V, g' u w = ∑ u : V, g u w - (if w ∈ P₀.vertSet then δ else 0) := by
          intro w hwr
          have hrew : ∀ u : V, g' u w = g u w - (if (u, w) ∈ pathArcs then δ else 0) :=
            fun u ↦ by
              dsimp only [g']
              by_cases h : (u, w) ∈ pathArcs <;> simp [h]
          simp only [hrew, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const,
            hin_deg w hwr]
          by_cases hw : w ∈ P₀.vertSet <;> simp [hw]
        obtain ⟨fp', hfp'_nn, hfp'_tot, hfp'_cap⟩ :=
          ih g' cap' (val - δ) hcard_lt hg'_nn
            (fun w u hna ↦ by
              dsimp only [g']
              by_cases h : (w, u) ∈ pathArcs
              · exact absurd (hasArc_adj P₀ (List.mem_toFinset.mp h)) hna
              · rw [ite_eq_right h]; exact hg_adj w u hna)
            (fun u ↦ by
              dsimp only [g']
              have hnot : (v, u) ∉ pathArcs := fun h ↦
                hno_out_last u (P₀.getLast_eq.symm ▸ List.mem_toFinset.mp h)
              rw [ite_eq_right hnot, hg_sink u])
            (by rw [hsum_in_g' v hvr, ite_eq_left P₀.end_mem_vertSet, hval])
            (fun w hwv ↦ by
              rw [hsum_out_g' w hwv]
              dsimp only [cap']
              by_cases hw : w ∈ P₀.vertSet
              · rw [ite_eq_left hw, ite_eq_left ⟨hw, hwv⟩]
                linarith [hcap w hwv]
              · rw [ite_eq_right hw, ite_eq_right (fun h ↦ hw h.1)]
                exact (sub_zero _).trans_le (hcap w hwv))
            (fun w hwr hwv ↦ by
              rw [hsum_out_g' w hwv, hsum_in_g' w hwr, hcons w hwr hwv])
        let fp : SimpleDirPath D r v → ℝ := fun P ↦ fp' P + if P = P₀ then δ else 0
        refine ⟨fp, ?_, ?_, ?_⟩
        · intro P
          dsimp only [fp]
          by_cases h : P = P₀
          · rw [ite_eq_left h]
            linarith [hfp'_nn P, hδ_pos]
          · rw [ite_eq_right h, add_zero]
            exact hfp'_nn P
        · dsimp only [fp]
          have hP₀_sum : (∑ P : SimpleDirPath D r v, if P = P₀ then δ else 0) = δ := by
            rw [Finset.sum_eq_single P₀]
            · simp
            · intro P _ hne
              exact ite_eq_right hne
            · intro habs
              exact absurd (Finset.mem_univ P₀) habs
          rw [Finset.sum_add_distrib, hfp'_tot, hP₀_sum]
          ring
        · intro w hwv
          dsimp only [fp]
          rw [Finset.sum_add_distrib]
          have hcap'_w := hfp'_cap w hwv
          by_cases hw : w ∈ P₀.vertSet
          · have hP₀_mem : P₀ ∈ Finset.univ.filter
                (fun P : SimpleDirPath D r v ↦ w ∈ P.vertSet) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ P₀, hw⟩
            have h_add : (∑ P ∈ Finset.univ.filter
                (fun P : SimpleDirPath D r v ↦ w ∈ P.vertSet),
                  if P = P₀ then δ else 0) = δ := by
              rw [Finset.sum_eq_single P₀]
              · simp
              · intro P _ hne
                exact ite_eq_right hne
              · intro habs
                exact absurd hP₀_mem habs
            have hcap'_eq : cap' w = cap w - δ := ite_eq_left ⟨hw, hwv⟩
            rw [hcap'_eq] at hcap'_w
            linarith
          · have h_add : (∑ P ∈ Finset.univ.filter
                (fun P : SimpleDirPath D r v ↦ w ∈ P.vertSet),
                  if P = P₀ then δ else 0) = 0 := by
              refine Finset.sum_eq_zero fun P hP ↦ ite_eq_right fun hPP₀ ↦ hw ?_
              exact hPP₀ ▸ (Finset.mem_filter.mp hP).2
            have hcap'_eq : cap' w = cap w := ite_eq_right fun h ↦ hw h.1
            rw [hcap'_eq] at hcap'_w
            linarith

/-- Reverse direction of Appendix A (`\label{apx:lp}`, `Appendix.tex:13-34`): any polynomial-size
arc-flow assignment satisfying `(Const2)` (with `x w ≤ 1`) decomposes into a path-flow assignment
satisfying `(Const1)`. -/
theorem exists_const1_of_const2 {D : _root_.Digraph V} {r : V} {x : V → ℝ}
    (hx_le1 : ∀ w : V, x w ≤ 1) {fArc : V → V → V → ℝ}
    (h2 : SatisfiesConst2 D r x fArc) :
    ∃ fPath : ∀ v : V, SimpleDirPath D r v → ℝ, SatisfiesConst1 D r x fPath := by
  classical
  obtain ⟨hf_bounds, hf_adj, hf_sink, hf_in, hf_cap, hf_cons⟩ := h2
  have hex_v : ∀ v : V, v ≠ r →
      ∃ fp : SimpleDirPath D r v → ℝ,
        (∀ P, 0 ≤ fp P) ∧
        ∑ P : SimpleDirPath D r v, fp P = x v ∧
        ∀ w, w ≠ v →
          (∑ P ∈ Finset.univ.filter (fun P : SimpleDirPath D r v ↦ w ∈ P.vertSet), fp P) ≤ x w :=
    fun v hvr ↦
      decompose_single_commodity hvr ((Finset.univ ×ˢ Finset.univ).card) (fArc v) x (x v)
        (Finset.card_filter_le _ _)
        (fun w u ↦ (hf_bounds v w u hvr).1)
        (fun w u hna ↦ hf_adj v w u hvr hna)
        (fun u ↦ hf_sink v u hvr)
        (hf_in v hvr)
        (hf_cap v hvr)
        (hf_cons v hvr)
  let fPath : ∀ v : V, SimpleDirPath D r v → ℝ := fun v ↦
    if hvr : v ≠ r then Classical.choose (hex_v v hvr) else fun _ ↦ 0
  refine ⟨fPath, ?_, ?_, ?_⟩
  · intro v hvr P
    have hf_eq : fPath v = Classical.choose (hex_v v hvr) := dite_eq_left hvr
    rw [hf_eq]
    obtain ⟨hnn, htot, _⟩ := Classical.choose_spec (hex_v v hvr)
    refine ⟨hnn P, ?_⟩
    have hle_tot : Classical.choose (hex_v v hvr) P ≤
        ∑ Q : SimpleDirPath D r v, Classical.choose (hex_v v hvr) Q :=
      Finset.single_le_sum (fun Q _ ↦ hnn Q) (Finset.mem_univ P)
    exact hle_tot.trans (htot.trans_le (hx_le1 v))
  · intro v hvr
    have hf_eq : fPath v = Classical.choose (hex_v v hvr) := dite_eq_left hvr
    rw [hf_eq]
    exact (Classical.choose_spec (hex_v v hvr)).2.1
  · intro v hvr w hwv
    have hf_eq : fPath v = Classical.choose (hex_v v hvr) := dite_eq_left hvr
    rw [hf_eq]
    exact (Classical.choose_spec (hex_v v hvr)).2.2 w hwv

/-- Exact equivalence of the exponential path-flow constraints `(Const1)` and polynomial arc-flow
constraints `(Const2)` (`Appendix.tex:13-34`). -/
theorem exists_const1_iff_exists_const2 {D : _root_.Digraph V} {r : V} {x : V → ℝ}
    (hx_le1 : ∀ w : V, x w ≤ 1) :
    (∃ fPath : ∀ v : V, SimpleDirPath D r v → ℝ, SatisfiesConst1 D r x fPath) ↔
      (∃ fArc : V → V → V → ℝ, SatisfiesConst2 D r x fArc) :=
  ⟨fun ⟨_, h1⟩ ↦ exists_const2_of_const1 hx_le1 h1,
    fun ⟨_, h2⟩ ↦ exists_const1_of_const2 hx_le1 h2⟩

end AppendixAEquivalence

end Papers.arxiv_2211_03653
