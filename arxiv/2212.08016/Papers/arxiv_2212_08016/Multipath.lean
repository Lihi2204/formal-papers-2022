module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Lebedeva, Anton Petrunin, "Graph
   comparison meets Alexandrov", arXiv:2212.08016, https://arxiv.org/abs/2212.08016, DOI:
   https://doi.org/10.1134/S0037446623030102. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import «Papers».arxiv_2212_08016.MultipathDefs
public import «Papers».arxiv_2212_08016.VertexFusion

import Mathlib.Data.Fin.VecNotation

/-!
# Multipath Characterization of Graphs Avoiding `C₄` and `T₃` (`arXiv:2212.08016`)

This module proves the structural graph-theoretic characterization of connected finite graphs
avoiding the four-cycle `cycleGraph 4` (`C₄`) and tripod `starGraph (0 : Fin 4)` (`T₃`) under
multi-step adjacent vertex fusion from Nina Lebedeva and Anton Petrunin, *Graph comparison meets
Alexandrov* (`arXiv:2212.08016v1`, `graph-alexandrov-en.tex`,
lines 257–391).

## Main declarations

* `Papers.arxiv_2212_08016.dist_eq_add_of_ge_two`: shortest-path additivity `(*)` for triples
  of vertices at
  pairwise distance at least `2` in connected finite graphs avoiding `C₄` and `T₃`
  (`graph-alexandrov-en.tex`, lines 265–280).
* `Papers.arxiv_2212_08016.isMultipath_of_not_vertexFusesTo`: every connected finite graph
  avoiding `C₄` and
  `T₃` under vertex fusion is a multipath (`graph-alexandrov-en.tex`, lines 257–260).
* `Papers.arxiv_2212_08016.isTrivialMultipathSeq_of_not_vertexFusesTo`,
  `Papers.arxiv_2212_08016.multipath_level_eq_one_of_four_le`,
  `Papers.arxiv_2212_08016.multipath_level_eq_one_of_eq_three`, and
  `Papers.arxiv_2212_08016.multipath_level_eq_one_of_eq_two`: level-sequence constraints on
  multipaths avoiding
  `C₄` and `T₃` under vertex fusion (`graph-alexandrov-en.tex`, lines 361–371).

## Source correspondence

* Shortest-path additivity `(*)` — `graph-alexandrov-en.tex`, lines 265–280:
  `Papers.arxiv_2212_08016.dist_eq_add_of_ge_two`.
* Multipath lemma — `graph-alexandrov-en.tex`, lines 257–260:
  `Papers.arxiv_2212_08016.isMultipath_of_not_vertexFusesTo`.
* Level-sequence proposition — `graph-alexandrov-en.tex`, lines 361–371:
  `Papers.arxiv_2212_08016.isTrivialMultipathSeq_of_not_vertexFusesTo`,
  `Papers.arxiv_2212_08016.multipath_level_eq_one_of_four_le`,
  `Papers.arxiv_2212_08016.multipath_level_eq_one_of_eq_three`,
  `Papers.arxiv_2212_08016.multipath_level_eq_one_of_eq_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_08016

open SimpleGraph

/-! ### Section 1: Shortest-Path Additivity `(*)` -/

section ShortestPathAdditivity

private lemma cycleGraph_adj_val_of_four_le {k : ℕ} (hk : 4 ≤ k) {a b : Fin k} :
    (cycleGraph k).Adj a b ↔
      a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
        (a.val = 0 ∧ b.val = k - 1) ∨ (b.val = 0 ∧ a.val = k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hcast : 4 + m = (m + 1) + 3 := by omega
  rcases hcast with _
  rw [cycleGraph_adj']
  have hsub (x y : Fin (4 + m)) :
      (x - y).val = 1 ↔ y.val + 1 = x.val ∨ (x.val = 0 ∧ y.val = 4 + m - 1) := by
    have hx := x.isLt
    have hy := y.isLt
    rcases le_or_gt y.val x.val with hle | hlt
    · rw [Fin.sub_val_of_le hle]; omega
    · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)]; omega
  rw [hsub a b, hsub b a]
  tauto

private noncomputable def cycleGraphIsoInduce {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : 4 ≤ k) (f : Fin k → V) (hinj : Function.Injective f)
    (hadj : ∀ i j : Fin k, G.Adj (f i) (f j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val = 0 ∧ j.val = k - 1) ∨ (j.val = 0 ∧ i.val = k - 1)) :
    cycleGraph k ≃g G.induce (Set.range f) := by
  classical
  let φ : Fin k → Set.range f := fun i ↦ ⟨f i, ⟨i, rfl⟩⟩
  have hbij : Function.Bijective φ :=
    ⟨fun i j h ↦ hinj (congrArg Subtype.val h),
      fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩
  refine { toEquiv := Equiv.ofBijective φ hbij, map_rel_iff' := fun {i j} ↦ ?_ }
  change G.Adj (f i) (f j) ↔ (cycleGraph k).Adj i j
  rw [hadj i j, cycleGraph_adj_val_of_four_le hk]

private lemma dist_getVert_of_le {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {a b : V} {P : G.Walk a b} (hP : P.length = G.dist a b) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ P.length) :
    G.dist (P.getVert i) (P.getVert j) = j - i := by
  let q : G.Walk (P.getVert i) (P.getVert j) :=
    ((P.drop i).take (j - i)).copy rfl (by rw [Walk.drop_getVert, Nat.add_sub_of_le hij])
  have hq_len : q.length = j - i := by
    simp only [q, Walk.length_copy, Walk.take_length, Walk.drop_length]
    omega
  have hle : G.dist (P.getVert i) (P.getVert j) ≤ j - i := hq_len ▸ G.dist_le q
  have htri1 : G.dist a b ≤ G.dist a (P.getVert i) + G.dist (P.getVert i) b := hconn.dist_triangle
  have htri2 : G.dist (P.getVert i) b ≤
      G.dist (P.getVert i) (P.getVert j) + G.dist (P.getVert j) b := hconn.dist_triangle
  have h1 : G.dist a (P.getVert i) ≤ i := by
    have := G.dist_le (P.take i)
    rw [Walk.take_length] at this
    omega
  have h2 : G.dist (P.getVert j) b ≤ P.length - j := by
    have := G.dist_le (P.drop j)
    rwa [Walk.drop_length] at this
  omega

private lemma getVert_injOn_of_length_eq_dist {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {a b : V} {P : G.Walk a b} (hP : P.length = G.dist a b)
    {i j : ℕ} (hi : i ≤ P.length) (hj : j ≤ P.length)
    (heq : P.getVert i = P.getVert j) : i = j := by
  rcases le_total i j with hij | hji
  · have hd := dist_getVert_of_le hconn hP hij hj
    rw [heq, dist_self] at hd
    omega
  · have hd := dist_getVert_of_le hconn hP hji hi
    rw [heq, dist_self] at hd
    omega

private lemma adj_getVert_iff_of_length_eq_dist {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {a b : V} {P : G.Walk a b} (hP : P.length = G.dist a b)
    {i j : ℕ} (hi : i ≤ P.length) (hj : j ≤ P.length) :
    G.Adj (P.getVert i) (P.getVert j) ↔ i + 1 = j ∨ j + 1 = i := by
  rw [← dist_eq_one_iff_adj]
  rcases le_total i j with hij | hji
  · rw [dist_getVert_of_le hconn hP hij hj]; omega
  · rw [dist_comm, dist_getVert_of_le hconn hP hji hi]; omega

private def walkInternal {V : Type*} {G : SimpleGraph V} {a b : V} (P : G.Walk a b) : Set V :=
  {x | ∃ i, 1 ≤ i ∧ i < P.length ∧ P.getVert i = x}

private lemma walkInternal_nonempty {V : Type*} {G : SimpleGraph V} {a b : V}
    {P : G.Walk a b} (hlen : 2 ≤ P.length) : (walkInternal P).Nonempty :=
  ⟨P.getVert 1, 1, le_rfl, hlen, rfl⟩

private lemma walkInternal_touch_left {V : Type*} {G : SimpleGraph V} {a b : V}
    {P : G.Walk a b} (hlen : 2 ≤ P.length) :
    ∃ x ∈ walkInternal P, G.Adj x a := by
  refine ⟨P.getVert 1, ⟨1, le_rfl, hlen, rfl⟩, ?_⟩
  have hadj := P.adj_getVert_succ (i := 0) (by omega)
  rwa [Walk.getVert_zero, adj_comm] at hadj

private lemma walkInternal_touch_right {V : Type*} {G : SimpleGraph V} {a b : V}
    {P : G.Walk a b} (hlen : 2 ≤ P.length) :
    ∃ x ∈ walkInternal P, G.Adj x b := by
  refine ⟨P.getVert (P.length - 1), ⟨P.length - 1, by omega, by omega, rfl⟩, ?_⟩
  have hadj := P.adj_getVert_succ (i := P.length - 1) (by omega)
  rwa [show P.length - 1 + 1 = P.length by omega, Walk.getVert_length] at hadj

private lemma preconnected_induce_walkInternal {V : Type*} {G : SimpleGraph V} {a b : V}
    (P : G.Walk a b) : (G.induce (walkInternal P)).Preconnected := by
  have hstep : ∀ (d i : ℕ) (hi1 : 1 ≤ i) (hid : i + d < P.length),
      (G.induce (walkInternal P)).Reachable
        ⟨P.getVert i, i, hi1, by omega, rfl⟩
        ⟨P.getVert (i + d), i + d, by omega, hid, rfl⟩ := by
    intro d
    induction d with
    | zero => intro i _ _; exact .refl _
    | succ d ih =>
      intro i hi1 hid
      refine (ih i hi1 (by omega)).trans (Adj.reachable ?_)
      change G.Adj (P.getVert (i + d)) (P.getVert (i + (d + 1)))
      rw [show i + (d + 1) = (i + d) + 1 by omega]
      exact P.adj_getVert_succ (by omega)
  rintro ⟨x, i, hi1, hi2, rfl⟩ ⟨y, j, hj1, hj2, rfl⟩
  rcases le_total i j with hij | hji
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    exact hstep d i hi1 hj2
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hji
    exact (hstep d j hj1 hi2).symm

private lemma preconnected_induce_union_of_cross {V : Type*} {G : SimpleGraph V}
    {A B : Set V} (hA : (G.induce A).Preconnected) (hB : (G.induce B).Preconnected)
    (hcross : ∃ x ∈ A, ∃ y ∈ B, x = y ∨ G.Adj x y) :
    (G.induce (A ∪ B)).Preconnected := by
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy⟩ := hcross
  let embA : G.induce A →g G.induce (A ∪ B) :=
    { toFun := fun u ↦ ⟨u.1, Or.inl u.2⟩, map_rel' := id }
  let embB : G.induce B →g G.induce (A ∪ B) :=
    { toFun := fun u ↦ ⟨u.1, Or.inr u.2⟩, map_rel' := id }
  have hreachA : ∀ x (hx : x ∈ A),
      (G.induce (A ∪ B)).Reachable ⟨x, Or.inl hx⟩ ⟨x₀, Or.inl hx₀⟩ :=
    fun x hx ↦ Reachable.map embA (hA ⟨x, hx⟩ ⟨x₀, hx₀⟩)
  have hreachB : ∀ y (hy : y ∈ B),
      (G.induce (A ∪ B)).Reachable ⟨y₀, Or.inr hy₀⟩ ⟨y, Or.inr hy⟩ :=
    fun y hy ↦ Reachable.map embB (hB ⟨y₀, hy₀⟩ ⟨y, hy⟩)
  have hbridge : (G.induce (A ∪ B)).Reachable ⟨x₀, Or.inl hx₀⟩ ⟨y₀, Or.inr hy₀⟩ := by
    rcases hxy with rfl | hadj
    · exact .refl _
    · exact Adj.reachable hadj
  rintro ⟨u, hu | hu⟩ ⟨v, hv | hv⟩
  · exact (hreachA u hu).trans (hreachA v hv).symm
  · exact ((hreachA u hu).trans hbridge).trans (hreachB v hv)
  · exact (((hreachA v hv).trans hbridge).trans (hreachB u hu)).symm
  · exact (hreachB u hu).symm.trans (hreachB v hv)

private lemma endpoint_not_mem_walkInternal {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {a b : V} {P : G.Walk a b} (hP : P.length = G.dist a b) :
    a ∉ walkInternal P ∧ b ∉ walkInternal P := by
  constructor
  · rintro ⟨i, hi1, hi2, heq⟩
    have := getVert_injOn_of_length_eq_dist hconn hP (by omega) (le_of_lt hi2)
      ((Walk.getVert_zero P).trans heq.symm)
    omega
  · rintro ⟨i, hi1, hi2, heq⟩
    have := getVert_injOn_of_length_eq_dist hconn hP (le_of_lt hi2) le_rfl
      (heq.trans (Walk.getVert_length P).symm)
    omega

private lemma inducedCycle_of_three_walks {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {u v w : V} (hne_vw : v ≠ w) (hne_uw : u ≠ w)
    {P₁ : G.Walk u v} {P₂ : G.Walk v w} {P₃ : G.Walk u w}
    (hP₁ : P₁.length = G.dist u v) (hP₂ : P₂.length = G.dist v w) (hP₃ : P₃.length = G.dist u w)
    (hlen₁ : 2 ≤ P₁.length) (hlen₂ : 2 ≤ P₂.length) (hlen₃ : 2 ≤ P₃.length)
    (hw_not₁ : w ∉ walkInternal P₁) (hu_not₂ : u ∉ walkInternal P₂) (hv_not₃ : v ∉ walkInternal P₃)
    (hnadj_w₁ : ∀ x ∈ walkInternal P₁, ¬ G.Adj x w)
    (hnadj_u₂ : ∀ x ∈ walkInternal P₂, ¬ G.Adj x u)
    (hnadj_v₃ : ∀ x ∈ walkInternal P₃, ¬ G.Adj x v)
    (hdisj₁₂ : ∀ x ∈ walkInternal P₁, ∀ y ∈ walkInternal P₂, x ≠ y ∧ ¬ G.Adj x y)
    (hdisj₂₃ : ∀ x ∈ walkInternal P₂, ∀ y ∈ walkInternal P₃, x ≠ y ∧ ¬ G.Adj x y)
    (hdisj₃₁ : ∀ x ∈ walkInternal P₃, ∀ y ∈ walkInternal P₁, x ≠ y ∧ ¬ G.Adj x y) :
    (VertexFusesTo (cycleGraph 4)) G := by
  let L₁ := P₁.length; let L₂ := P₂.length; let L₃ := P₃.length
  let k := L₁ + L₂ + L₃
  have hk : 4 ≤ k := by omega
  let W : G.Walk u u := P₁.append (P₂.append P₃.reverse)
  have hW_len : W.length = k := by simp [W, L₁, L₂, L₃, k, Nat.add_assoc]
  let f : Fin k → V := fun i ↦ W.getVert i.val
  have hf_seg1 : ∀ i : Fin k, i.val ≤ L₁ → f i = P₁.getVert i.val := fun i hi ↦ by
    simp only [f, W, Walk.getVert_append', show P₁.length = L₁ from rfl, hi, ↓reduceIte]
  have hf_seg2 : ∀ i : Fin k, L₁ ≤ i.val → i.val ≤ L₁ + L₂ → f i = P₂.getVert (i.val - L₁) := by
    intro i hlo hhi
    rcases eq_or_lt_of_le hlo with heq | hlt
    · rw [hf_seg1 i (by omega), show i.val - L₁ = 0 by omega, ← heq,
        Walk.getVert_length, Walk.getVert_zero]
    · dsimp only [f, W]
      rw [Walk.getVert_append, ite_eq_right (by omega), Walk.getVert_append',
        ite_eq_left (by omega)]
  have hf_seg3 : ∀ i : Fin k, L₁ + L₂ ≤ i.val → f i = P₃.getVert (k - i.val) := by
    intro i hlo
    rcases eq_or_lt_of_le hlo with heq | hlt
    · rw [hf_seg2 i (by omega) (by omega), show i.val - L₁ = P₂.length by omega,
        Walk.getVert_length, show k - i.val = P₃.length by omega, Walk.getVert_length]
    · have hnot1 : ¬ i.val < P₁.length := by omega
      have hnot2 : ¬ (i.val - P₁.length) < P₂.length := by omega
      have hrem : P₃.length - (i.val - P₁.length - P₂.length) = k - i.val := by omega
      simp only [f, W, Walk.getVert_append, hnot1, hnot2, ↓reduceIte, Walk.getVert_reverse, hrem]
  have hf_mem1 : ∀ i : Fin k, 1 ≤ i.val → i.val < L₁ → f i ∈ walkInternal P₁ := fun i h1 h2 ↦
    ⟨i.val, h1, h2, (hf_seg1 i (le_of_lt h2)).symm⟩
  have hf_mem2 : ∀ i : Fin k, L₁ < i.val → i.val < L₁ + L₂ → f i ∈ walkInternal P₂ :=
    fun i h1 h2 ↦ ⟨i.val - L₁, by omega, by omega, (hf_seg2 i (le_of_lt h1) (le_of_lt h2)).symm⟩
  have hf_mem3 : ∀ i : Fin k, L₁ + L₂ < i.val → f i ∈ walkInternal P₃ := fun i h1 ↦ by
    have := i.isLt
    exact ⟨k - i.val, by omega, by omega, (hf_seg3 i (le_of_lt h1)).symm⟩
  have hfL1 : ∀ i : Fin k, i.val = L₁ → f i = v := fun i hi ↦ by
    rw [hf_seg1 i (by omega), hi]; exact Walk.getVert_length P₁
  have hfL12 : ∀ i : Fin k, i.val = L₁ + L₂ → f i = w := fun i hi ↦ by
    rw [hf_seg2 i (by omega) (by omega), show i.val - L₁ = L₂ by omega]
    exact Walk.getVert_length P₂
  have hinj_le : ∀ i j : Fin k, i.val ≤ j.val → f i = f j → i = j := by
    intro i j hij heq
    have := i.isLt; have := j.isLt
    apply Fin.ext
    rcases le_or_gt j.val L₁ with hj1 | hj1
    · rw [hf_seg1 i (by omega), hf_seg1 j hj1] at heq
      exact getVert_injOn_of_length_eq_dist hconn hP₁ (by omega) hj1 heq
    · rcases le_or_gt i.val L₁ with hi1 | hi1
      · rcases eq_or_lt_of_le hi1 with hi_eq | hi_lt1
        · rw [hfL1 i hi_eq] at heq
          rcases lt_or_ge j.val (L₁ + L₂) with hj2 | hj2
          · exfalso; have hm := hf_mem2 j hj1 hj2; rw [← heq] at hm
            exact (endpoint_not_mem_walkInternal hconn hP₂).1 hm
          · rcases eq_or_lt_of_le hj2 with hj_eq | hj_lt2
            · exfalso; exact hne_vw (heq.trans (hfL12 j hj_eq.symm))
            · exfalso; have hm := hf_mem3 j hj_lt2; rw [← heq] at hm; exact hv_not₃ hm
        · rcases eq_or_lt_of_le (Nat.zero_le i.val) with hi0 | hi_pos
          · have hfi : f i = u := by rw [hf_seg1 i (by omega), ← hi0, Walk.getVert_zero]
            rw [hfi] at heq
            rcases lt_or_ge j.val (L₁ + L₂) with hj2 | hj2
            · exfalso; have hm := hf_mem2 j hj1 hj2; rw [← heq] at hm; exact hu_not₂ hm
            · rcases eq_or_lt_of_le hj2 with hj_eq | hj_lt2
              · exfalso; exact hne_uw (heq.trans (hfL12 j hj_eq.symm))
              · exfalso; have hm := hf_mem3 j hj_lt2; rw [← heq] at hm
                exact (endpoint_not_mem_walkInternal hconn hP₃).1 hm
          · have hmem1 := hf_mem1 i (by omega) hi_lt1
            rcases lt_or_ge j.val (L₁ + L₂) with hj2 | hj2
            · exfalso; exact (hdisj₁₂ _ hmem1 _ (hf_mem2 j hj1 hj2)).1 heq
            · rcases eq_or_lt_of_le hj2 with hj_eq | hj_lt2
              · exfalso; have hfw := heq.trans (hfL12 j hj_eq.symm); rw [hfw] at hmem1
                exact hw_not₁ hmem1
              · exfalso; exact (hdisj₃₁ _ (hf_mem3 j hj_lt2) _ hmem1).1 heq.symm
      · rcases le_or_gt j.val (L₁ + L₂) with hj2 | hj2
        · rw [hf_seg2 i (by omega) (by omega), hf_seg2 j (by omega) hj2] at heq
          have := getVert_injOn_of_length_eq_dist hconn hP₂ (by omega) (by omega) heq; omega
        · rcases le_or_gt i.val (L₁ + L₂) with hi2 | hi2
          · rcases eq_or_lt_of_le hi2 with hi_eq | hi_lt2
            · rw [hfL12 i hi_eq] at heq; exfalso
              have hm := hf_mem3 j hj2; rw [← heq] at hm
              exact (endpoint_not_mem_walkInternal hconn hP₃).2 hm
            · exfalso; exact (hdisj₂₃ _ (hf_mem2 i hi1 hi_lt2) _ (hf_mem3 j hj2)).1 heq
          · rw [hf_seg3 i (by omega), hf_seg3 j (by omega)] at heq
            have := getVert_injOn_of_length_eq_dist hconn hP₃ (by omega) (by omega) heq; omega
  have hinj : Function.Injective f := fun i j heq ↦ by
    rcases le_total i.val j.val with hij | hji
    · exact hinj_le i j hij heq
    · exact (hinj_le j i hji heq.symm).symm
  have hadj_le : ∀ i j : Fin k, i.val < j.val →
      (G.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ (i.val = 0 ∧ j.val = k - 1)) := by
    intro i j hij
    have hj_lt := j.isLt
    constructor
    · intro hadj
      rcases le_or_gt j.val L₁ with hj1 | hj1
      · rw [hf_seg1 i (by omega), hf_seg1 j hj1,
          adj_getVert_iff_of_length_eq_dist hconn hP₁ (by omega) hj1] at hadj; omega
      · rcases le_or_gt i.val L₁ with hi1 | hi1
        · rcases eq_or_lt_of_le hi1 with hi_eq | hi_lt1
          · rcases le_or_gt j.val (L₁ + L₂) with hj2 | hj2
            · rw [hf_seg2 i (by omega) (by omega), hf_seg2 j (by omega) hj2,
                adj_getVert_iff_of_length_eq_dist hconn hP₂ (by omega) (by omega)] at hadj; omega
            · exfalso; rw [hfL1 i hi_eq] at hadj; exact hnadj_v₃ _ (hf_mem3 j hj2) hadj.symm
          · rcases eq_or_lt_of_le (Nat.zero_le i.val) with hi0 | hi_pos
            · have hfi : f i = u := by rw [hf_seg1 i (by omega), ← hi0, Walk.getVert_zero]
              rcases lt_or_ge j.val (L₁ + L₂) with hj2 | hj2
              · exfalso; rw [hfi] at hadj; exact hnadj_u₂ _ (hf_mem2 j hj1 hj2) hadj.symm
              · rw [hfi, hf_seg3 j hj2] at hadj
                have hadj' : G.Adj (P₃.getVert 0) (P₃.getVert (k - j.val)) := by
                  rwa [Walk.getVert_zero]
                rw [adj_getVert_iff_of_length_eq_dist hconn hP₃ (by omega) (by omega)] at hadj'
                omega
            · exfalso
              have hmem1 := hf_mem1 i (by omega) hi_lt1
              rcases lt_or_ge j.val (L₁ + L₂) with hj2 | hj2
              · exact (hdisj₁₂ _ hmem1 _ (hf_mem2 j hj1 hj2)).2 hadj
              · rcases eq_or_lt_of_le hj2 with hj_eq | hj_lt2
                · rw [hfL12 j hj_eq.symm] at hadj; exact hnadj_w₁ _ hmem1 hadj
                · exact (hdisj₃₁ _ (hf_mem3 j hj_lt2) _ hmem1).2 hadj.symm
        · rcases le_or_gt j.val (L₁ + L₂) with hj2 | hj2
          · rw [hf_seg2 i (by omega) (by omega), hf_seg2 j (by omega) hj2,
              adj_getVert_iff_of_length_eq_dist hconn hP₂ (by omega) (by omega)] at hadj; omega
          · rcases le_or_gt i.val (L₁ + L₂) with hi2 | hi2
            · rcases eq_or_lt_of_le hi2 with hi_eq | hi_lt2
              · rw [hf_seg3 i (by omega), hf_seg3 j (by omega),
                  adj_getVert_iff_of_length_eq_dist hconn hP₃ (by omega) (by omega)] at hadj; omega
              · exfalso; exact (hdisj₂₃ _ (hf_mem2 i hi1 hi_lt2) _ (hf_mem3 j hj2)).2 hadj
            · rw [hf_seg3 i (by omega), hf_seg3 j (by omega),
                adj_getVert_iff_of_length_eq_dist hconn hP₃ (by omega) (by omega)] at hadj; omega
    · rintro (hstep | ⟨hi0, hjk⟩)
      · dsimp only [f]; rw [← hstep]; exact W.adj_getVert_succ (by rw [hW_len]; omega)
      · have hfi : f i = P₃.getVert 0 := by
          rw [hf_seg1 i (by omega), hi0, Walk.getVert_zero, Walk.getVert_zero]
        have hfj : f j = P₃.getVert 1 := by rw [hf_seg3 j (by omega)]; congr 1; omega
        rw [hfi, hfj]; exact P₃.adj_getVert_succ (by omega)
  have hadj_all : ∀ i j : Fin k, G.Adj (f i) (f j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val = 0 ∧ j.val = k - 1) ∨ (j.val = 0 ∧ i.val = k - 1) := fun i j ↦ by
    rcases lt_trichotomy i.val j.val with hij | heq | hji
    · rw [hadj_le i j hij]; omega
    · obtain rfl : i = j := Fin.ext heq; simp only [G.loopless.irrefl, false_iff]; omega
    · rw [adj_comm, hadj_le j i hji]; omega
  exact vertexFusesTo_cycleGraph_four_of_induce hconn hk ⟨cycleGraphIsoInduce hk f hinj hadj_all⟩

/-- Shortest-path additivity `(*)` (`graph-alexandrov-en.tex`, lines 265–280): in a connected
finite graph `G` avoiding `cycleGraph 4` and `starGraph (0 : Fin 4)` under vertex fusion, any three
vertices `u, v, w` with `2 ≤ G.dist v w ≤ G.dist u v ≤ G.dist u w` satisfy
`G.dist u w = G.dist u v + G.dist v w`. -/
theorem dist_eq_add_of_ge_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected)
    (hC4 : ¬ (VertexFusesTo (cycleGraph 4)) G)
    (hT3 : ¬ (VertexFusesTo (starGraph (0 : Fin 4))) G)
    {u v w : V}
    (hvw : 2 ≤ G.dist v w) (huv : G.dist v w ≤ G.dist u v) (huw : G.dist u v ≤ G.dist u w) :
    G.dist u w = G.dist u v + G.dist v w := by
  have htri : G.dist u w ≤ G.dist u v + G.dist v w := hconn.dist_triangle
  by_contra hne_sum
  have hlt_sum : G.dist u w < G.dist u v + G.dist v w := lt_of_le_of_ne htri hne_sum
  have hne_uv : u ≠ v := by rintro rfl; rw [dist_self] at huv; omega
  have hne_vw : v ≠ w := by rintro rfl; rw [dist_self] at hvw; omega
  have hne_uw : u ≠ w := by rintro rfl; rw [dist_self] at huw; omega
  have hnadj_uv : ¬ G.Adj u v := fun h ↦ by rw [dist_eq_one_iff_adj.mpr h] at huv; omega
  have hnadj_vw : ¬ G.Adj v w := fun h ↦ by rw [dist_eq_one_iff_adj.mpr h] at hvw; omega
  have hnadj_uw : ¬ G.Adj u w := fun h ↦ by rw [dist_eq_one_iff_adj.mpr h] at huw; omega
  obtain ⟨P₁, hP₁⟩ := hconn.exists_walk_length_eq_dist u v
  obtain ⟨P₂, hP₂⟩ := hconn.exists_walk_length_eq_dist v w
  obtain ⟨P₃, hP₃⟩ := hconn.exists_walk_length_eq_dist u w
  have hlen₁ : 2 ≤ P₁.length := by omega
  have hlen₂ : 2 ≤ P₂.length := by omega
  have hlen₃ : 2 ≤ P₃.length := by omega
  have hw_not₁ : w ∉ walkInternal P₁ := by
    rintro ⟨i, hi1, hi2, heq⟩
    have hd1 := dist_getVert_of_le hconn hP₁ (Nat.zero_le i) (le_of_lt hi2)
    have hd2 := dist_getVert_of_le hconn hP₁ (le_of_lt hi2) le_rfl
    rw [Walk.getVert_zero, heq] at hd1
    rw [heq, Walk.getVert_length, dist_comm] at hd2
    omega
  have hu_not₂ : u ∉ walkInternal P₂ := by
    rintro ⟨i, hi1, hi2, heq⟩
    have hd1 := dist_getVert_of_le hconn hP₂ (Nat.zero_le i) (le_of_lt hi2)
    have hd2 := dist_getVert_of_le hconn hP₂ (le_of_lt hi2) le_rfl
    rw [Walk.getVert_zero, heq, dist_comm] at hd1
    rw [heq, Walk.getVert_length] at hd2
    omega
  have hv_not₃ : v ∉ walkInternal P₃ := by
    rintro ⟨i, hi1, hi2, heq⟩
    have hd1 := dist_getVert_of_le hconn hP₃ (Nat.zero_le i) (le_of_lt hi2)
    have hd2 := dist_getVert_of_le hconn hP₃ (le_of_lt hi2) le_rfl
    rw [Walk.getVert_zero, heq] at hd1
    rw [heq, Walk.getVert_length] at hd2
    omega
  obtain ⟨hu_not₁, hv_not₁⟩ := endpoint_not_mem_walkInternal hconn hP₁
  obtain ⟨hv_not₂, hw_not₂⟩ := endpoint_not_mem_walkInternal hconn hP₂
  obtain ⟨hu_not₃, hw_not₃⟩ := endpoint_not_mem_walkInternal hconn hP₃
  by_cases hw₁ : ∃ x ∈ walkInternal P₁, G.Adj x w
  · exact hT3 (vertexFusesTo_starGraph_of_connected_touching hconn
      hne_uv hne_vw hne_uw hnadj_uv hnadj_vw hnadj_uw
      (walkInternal_nonempty hlen₁) hu_not₁ hv_not₁ hw_not₁
      (preconnected_induce_walkInternal P₁)
      (walkInternal_touch_left hlen₁) (walkInternal_touch_right hlen₁) hw₁)
  by_cases hu₂ : ∃ x ∈ walkInternal P₂, G.Adj x u
  · exact hT3 (vertexFusesTo_starGraph_of_connected_touching hconn
      hne_vw hne_uw.symm hne_uv.symm hnadj_vw (fun h ↦ hnadj_uw h.symm) (fun h ↦ hnadj_uv h.symm)
      (walkInternal_nonempty hlen₂) hv_not₂ hw_not₂ hu_not₂
      (preconnected_induce_walkInternal P₂)
      (walkInternal_touch_left hlen₂) (walkInternal_touch_right hlen₂) hu₂)
  by_cases hv₃ : ∃ x ∈ walkInternal P₃, G.Adj x v
  · exact hT3 (vertexFusesTo_starGraph_of_connected_touching hconn
      hne_uw hne_vw.symm hne_uv hnadj_uw (fun h ↦ hnadj_vw h.symm) hnadj_uv
      (walkInternal_nonempty hlen₃) hu_not₃ hw_not₃ hv_not₃
      (preconnected_induce_walkInternal P₃)
      (walkInternal_touch_left hlen₃) (walkInternal_touch_right hlen₃) hv₃)
  by_cases h12 : ∃ x ∈ walkInternal P₁, ∃ y ∈ walkInternal P₂, x = y ∨ G.Adj x y
  · obtain ⟨x₁, hx₁, ha₁⟩ := walkInternal_touch_left hlen₁
    obtain ⟨x₂, hx₂, ha₂⟩ := walkInternal_touch_right hlen₁
    obtain ⟨x₃, hx₃, ha₃⟩ := walkInternal_touch_right hlen₂
    exact hT3 (vertexFusesTo_starGraph_of_connected_touching hconn
      hne_uv hne_vw hne_uw hnadj_uv hnadj_vw hnadj_uw
      ((walkInternal_nonempty hlen₁).mono Set.subset_union_left)
      (fun h ↦ h.elim hu_not₁ hu_not₂)
      (fun h ↦ h.elim hv_not₁ hv_not₂)
      (fun h ↦ h.elim hw_not₁ hw_not₂)
      (preconnected_induce_union_of_cross
        (preconnected_induce_walkInternal P₁) (preconnected_induce_walkInternal P₂) h12)
      ⟨x₁, Or.inl hx₁, ha₁⟩ ⟨x₂, Or.inl hx₂, ha₂⟩ ⟨x₃, Or.inr hx₃, ha₃⟩)
  by_cases h23 : ∃ x ∈ walkInternal P₂, ∃ y ∈ walkInternal P₃, x = y ∨ G.Adj x y
  · obtain ⟨x₁, hx₁, ha₁⟩ := walkInternal_touch_left hlen₃
    obtain ⟨x₂, hx₂, ha₂⟩ := walkInternal_touch_left hlen₂
    obtain ⟨x₃, hx₃, ha₃⟩ := walkInternal_touch_right hlen₂
    exact hT3 (vertexFusesTo_starGraph_of_connected_touching hconn
      hne_uv hne_vw hne_uw hnadj_uv hnadj_vw hnadj_uw
      ((walkInternal_nonempty hlen₂).mono Set.subset_union_left)
      (fun h ↦ h.elim hu_not₂ hu_not₃)
      (fun h ↦ h.elim hv_not₂ hv_not₃)
      (fun h ↦ h.elim hw_not₂ hw_not₃)
      (preconnected_induce_union_of_cross
        (preconnected_induce_walkInternal P₂) (preconnected_induce_walkInternal P₃) h23)
      ⟨x₁, Or.inr hx₁, ha₁⟩ ⟨x₂, Or.inl hx₂, ha₂⟩ ⟨x₃, Or.inl hx₃, ha₃⟩)
  by_cases h31 : ∃ x ∈ walkInternal P₃, ∃ y ∈ walkInternal P₁, x = y ∨ G.Adj x y
  · obtain ⟨x₁, hx₁, ha₁⟩ := walkInternal_touch_left hlen₁
    obtain ⟨x₂, hx₂, ha₂⟩ := walkInternal_touch_right hlen₁
    obtain ⟨x₃, hx₃, ha₃⟩ := walkInternal_touch_right hlen₃
    exact hT3 (vertexFusesTo_starGraph_of_connected_touching hconn
      hne_uv hne_vw hne_uw hnadj_uv hnadj_vw hnadj_uw
      ((walkInternal_nonempty hlen₃).mono Set.subset_union_left)
      (fun h ↦ h.elim hu_not₃ hu_not₁)
      (fun h ↦ h.elim hv_not₃ hv_not₁)
      (fun h ↦ h.elim hw_not₃ hw_not₁)
      (preconnected_induce_union_of_cross
        (preconnected_induce_walkInternal P₃) (preconnected_induce_walkInternal P₁) h31)
      ⟨x₁, Or.inr hx₁, ha₁⟩ ⟨x₂, Or.inr hx₂, ha₂⟩ ⟨x₃, Or.inl hx₃, ha₃⟩)
  push Not at hw₁ hu₂ hv₃ h12 h23 h31
  exact hC4 (inducedCycle_of_three_walks hconn
    hne_vw hne_uw
    hP₁ hP₂ hP₃ hlen₁ hlen₂ hlen₃
    hw_not₁ hu_not₂ hv_not₃ hw₁ hu₂ hv₃ h12 h23 h31)

end ShortestPathAdditivity

/-! ### Section 2: Multipath Lemma -/

section MultipathLemma

private lemma injective_fin5 {V : Type*} {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄) :
    Function.Injective (![v₀, v₁, v₂, v₃, v₄] : Fin 5 → V) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all

private lemma vertexFusesTo_cycleGraph_four_of_vertices {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) {v₀ v₁ v₂ v₃ : V}
    (hne02 : v₀ ≠ v₂) (hne13 : v₁ ≠ v₃)
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h30 : G.Adj v₃ v₀)
    (hn02 : ¬ G.Adj v₀ v₂) (hn13 : ¬ G.Adj v₁ v₃) :
    (VertexFusesTo (cycleGraph 4)) G := by
  let f : Fin 4 → V := ![v₀, v₁, v₂, v₃]
  have hne01 := h01.ne; have hne12 := h12.ne; have hne23 := h23.ne; have hne30 := h30.ne
  have hinj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have hadj : ∀ i j : Fin 4, G.Adj (f i) (f j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val = 0 ∧ j.val = 4 - 1) ∨ (j.val = 0 ∧ i.val = 4 - 1) := by
    have hn20 : ¬ G.Adj v₂ v₀ := fun h ↦ hn02 h.symm
    have hn31 : ¬ G.Adj v₃ v₁ := fun h ↦ hn13 h.symm
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f, h01, h01.symm, h12, h12.symm, h23, h23.symm, h30, h30.symm,
        hn02, hn20, hn13, hn31]
  exact vertexFusesTo_cycleGraph_four_of_induce hconn (by omega)
    ⟨cycleGraphIsoInduce (by omega) f hinj hadj⟩

private lemma vertexFusesTo_cycleGraph_four_of_five_vertices {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h40 : G.Adj v₄ v₀)
    (hn02 : ¬ G.Adj v₀ v₂) (hn03 : ¬ G.Adj v₀ v₃) (hn13 : ¬ G.Adj v₁ v₃)
    (hn14 : ¬ G.Adj v₁ v₄) (hn24 : ¬ G.Adj v₂ v₄) :
    (VertexFusesTo (cycleGraph 4)) G := by
  let f : Fin 5 → V := ![v₀, v₁, v₂, v₃, v₄]
  have hinj : Function.Injective f := injective_fin5
    h01.ne (fun h ↦ by subst h; exact hn03 h23) (fun h ↦ by subst h; exact hn02 h23.symm)
    h40.ne.symm h12.ne (fun h ↦ by subst h; exact hn14 h34)
    (fun h ↦ by subst h; exact hn13 h34.symm) h23.ne (fun h ↦ by subst h; exact hn02 h40.symm)
    h34.ne
  have hadj : ∀ i j : Fin 5, G.Adj (f i) (f j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val = 0 ∧ j.val = 5 - 1) ∨ (j.val = 0 ∧ i.val = 5 - 1) := by
    have hn20 : ¬ G.Adj v₂ v₀ := fun h ↦ hn02 h.symm
    have hn30 : ¬ G.Adj v₃ v₀ := fun h ↦ hn03 h.symm
    have hn31 : ¬ G.Adj v₃ v₁ := fun h ↦ hn13 h.symm
    have hn41 : ¬ G.Adj v₄ v₁ := fun h ↦ hn14 h.symm
    have hn42 : ¬ G.Adj v₄ v₂ := fun h ↦ hn24 h.symm
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f, h01, h01.symm, h12, h12.symm, h23, h23.symm, h34, h34.symm, h40, h40.symm,
        hn02, hn20, hn03, hn30, hn13, hn31, hn14, hn41, hn24, hn42]
  exact vertexFusesTo_cycleGraph_four_of_induce hconn (by omega)
    ⟨cycleGraphIsoInduce (by omega) f hinj hadj⟩

private lemma vertexFusesTo_starGraph_of_fan_vertices {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) {a v₁ v₂ v₃ v₄ : V}
    (ha1 : G.Adj a v₁) (ha2 : G.Adj a v₂) (ha3 : G.Adj a v₃) (ha4 : G.Adj a v₄)
    (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h34 : G.Adj v₃ v₄)
    (hn13 : ¬ G.Adj v₁ v₃) (hn14 : ¬ G.Adj v₁ v₄) (hn24 : ¬ G.Adj v₂ v₄) :
    (VertexFusesTo (starGraph (0 : Fin 4))) G := by
  let f : Fin 5 → V := ![a, v₁, v₂, v₃, v₄]
  have hinj : Function.Injective f := injective_fin5
    ha1.ne ha2.ne ha3.ne ha4.ne h12.ne (fun h ↦ by subst h; exact hn14 h34)
    (fun h ↦ by subst h; exact hn13 h34.symm) h23.ne (fun h ↦ by subst h; exact hn14 h12) h34.ne
  let φ : Fin 5 → Set.range f := fun i ↦ ⟨f i, ⟨i, rfl⟩⟩
  have hbij : Function.Bijective φ :=
    ⟨fun i j h ↦ hinj (congrArg Subtype.val h), fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩
  have hiso : fanGraph5 ≃g G.induce (Set.range f) := by
    classical
    refine { toEquiv := Equiv.ofBijective φ hbij, map_rel_iff' := fun {i j} ↦ ?_ }
    change G.Adj (f i) (f j) ↔ fanGraph5.Adj i j
    have hn31 : ¬ G.Adj v₃ v₁ := fun h ↦ hn13 h.symm
    have hn41 : ¬ G.Adj v₄ v₁ := fun h ↦ hn14 h.symm
    have hn42 : ¬ G.Adj v₄ v₂ := fun h ↦ hn24 h.symm
    fin_cases i <;> fin_cases j <;>
      simp [f, ha1, ha1.symm, ha2, ha2.symm, ha3, ha3.symm, ha4, ha4.symm,
        h12, h12.symm, h23, h23.symm, h34, h34.symm, hn13, hn31, hn14, hn41, hn24, hn42]
  exact vertexFusesTo_starGraph_of_induce_fanGraph5 hconn ⟨hiso⟩

private lemma exists_midvertex_of_dist_eq_two {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {a b : V} (hd : G.dist a b = 2) :
    ∃ m : V, G.Adj a m ∧ G.Adj m b := by
  obtain ⟨P, hP⟩ := hconn.exists_walk_length_eq_dist a b
  refine ⟨P.getVert 1, ?_, ?_⟩
  · have h0 := P.adj_getVert_succ (i := 0) (by omega)
    rwa [Walk.getVert_zero] at h0
  · have h1 := P.adj_getVert_succ (i := 1) (by omega)
    rwa [show 1 + 1 = P.length by omega, Walk.getVert_length] at h1

private lemma dist_eq_sum_of_ge_two_max {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected)
    (hC4 : ¬ (VertexFusesTo (cycleGraph 4)) G)
    (hT3 : ¬ (VertexFusesTo (starGraph (0 : Fin 4))) G)
    {u v w : V} (huv : 2 ≤ G.dist u v) (hvw : 2 ≤ G.dist v w)
    (hmax1 : G.dist u v ≤ G.dist u w) (hmax2 : G.dist v w ≤ G.dist u w) :
    G.dist u w = G.dist u v + G.dist v w := by
  rcases le_total (G.dist v w) (G.dist u v) with hle | hle
  · exact dist_eq_add_of_ge_two hconn hC4 hT3 hvw hle hmax1
  · have hsym := dist_eq_add_of_ge_two hconn hC4 hT3 (u := w) (v := v) (w := u)
      (by rw [dist_comm]; exact huv)
      (by rw [dist_comm (u := w) (v := v), dist_comm (u := v) (v := u)]; exact hle)
      (by rw [dist_comm (u := w) (v := v), dist_comm (u := w) (v := u)]; exact hmax2)
    rw [dist_comm (u := w) (v := u), dist_comm (u := w) (v := v),
      dist_comm (u := v) (v := u)] at hsym
    omega

private lemma dist_eq_sum_of_both_ge_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected)
    (hC4 : ¬ (VertexFusesTo (cycleGraph 4)) G)
    (hT3 : ¬ (VertexFusesTo (starGraph (0 : Fin 4))) G)
    {d : ℕ} (hd_max : ∀ a b, G.dist a b ≤ d)
    {u v w : V} (huv : 2 ≤ G.dist u v) (hvw : 2 ≤ G.dist v w) (huw : G.dist u w = d) :
    G.dist u w = G.dist u v + G.dist v w :=
  dist_eq_sum_of_ge_two_max hconn hC4 hT3 huv hvw (huw ▸ hd_max u v) (huw ▸ hd_max v w)

private lemma no_triple_dist_ge_two_lt_sum {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected)
    (hC4 : ¬ (VertexFusesTo (cycleGraph 4)) G)
    (hT3 : ¬ (VertexFusesTo (starGraph (0 : Fin 4))) G)
    {r u v : V} (hru : 2 ≤ G.dist r u) (hrv : 2 ≤ G.dist r v) (huv : 2 ≤ G.dist u v)
    (hlt_uv : G.dist u v < G.dist r u + G.dist r v)
    (hlt_ru : G.dist r u < G.dist r v + G.dist u v)
    (hlt_rv : G.dist r v < G.dist r u + G.dist u v) : False := by
  by_cases h1 : G.dist r u ≤ G.dist u v ∧ G.dist r v ≤ G.dist u v
  · have := dist_eq_sum_of_ge_two_max hconn hC4 hT3 (u := u) (v := r) (w := v)
      (by rw [dist_comm]; exact hru) hrv
      (by rw [dist_comm]; exact h1.1) h1.2
    rw [dist_comm (u := u) (v := r)] at this
    omega
  · by_cases h2 : G.dist r v ≤ G.dist r u
    · have hu_max : G.dist u v ≤ G.dist r u := by omega
      have := dist_eq_sum_of_ge_two_max hconn hC4 hT3 (u := r) (v := v) (w := u)
        hrv (by rw [dist_comm]; exact huv) h2 (by rw [dist_comm]; exact hu_max)
      rw [dist_comm (u := v) (v := u)] at this
      omega
    · have hv_max1 : G.dist r u ≤ G.dist r v := by omega
      have hv_max2 : G.dist u v ≤ G.dist r v := by omega
      have := dist_eq_sum_of_ge_two_max hconn hC4 hT3 (u := r) (v := u) (w := v)
        hru huv hv_max1 hv_max2
      omega

private lemma adj_of_dist_ge_two_sum_gt {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected)
    (hC4 : ¬ (VertexFusesTo (cycleGraph 4)) G)
    (hT3 : ¬ (VertexFusesTo (starGraph (0 : Fin 4))) G)
    {d : ℕ} (hd_max : ∀ a b, G.dist a b ≤ d)
    {r u v : V} (hne : u ≠ v) (hru : 2 ≤ G.dist r u) (hrv : 2 ≤ G.dist r v)
    (hdiff1 : G.dist r u ≤ G.dist r v + 1) (hdiff2 : G.dist r v ≤ G.dist r u + 1)
    (hsum : d < G.dist r u + G.dist r v) : G.Adj u v := by
  by_contra hnadj
  have huv : 2 ≤ G.dist u v := hconn.one_lt_dist_of_ne_of_not_adj hne hnadj
  have hmax_uv := hd_max u v
  exact no_triple_dist_ge_two_lt_sum hconn hC4 hT3 hru hrv huv (by omega) (by omega) (by omega)

private noncomputable def diamLevel {V : Type*} (G : SimpleGraph V) (p q : V) (d : ℕ)
    (w : V) : ℤ :=
  if 2 ≤ G.dist p w then (G.dist p w : ℤ)
  else if 2 ≤ G.dist q w then (d : ℤ) - (G.dist q w : ℤ)
  else 1

private lemma isMultipathLevel_diam_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected)
    (hC4 : ¬ (VertexFusesTo (cycleGraph 4)) G)
    (hT3 : ¬ (VertexFusesTo (starGraph (0 : Fin 4))) G)
    {p q : V} (hpq : G.dist p q = 2) (hd_max : ∀ a b, G.dist a b ≤ 2) :
    (IsMultipathLevel G) (diamLevel G p q 2) := by
  let ℓ := diamLevel G p q 2
  have hchar : ∀ x,
      (ℓ x = 0 ∧ G.dist q x = 2 ∧ G.dist p x ≤ 1) ∨
      (ℓ x = 1 ∧ G.Adj p x ∧ G.Adj q x) ∨
      (ℓ x = 2 ∧ G.dist p x = 2 ∧ G.dist q x ≤ 1) := by
    intro x
    have hpx_le := hd_max p x
    have hqx_le := hd_max q x
    by_cases hpx2 : 2 ≤ G.dist p x
    · have hpx_eq : G.dist p x = 2 := by omega
      have hqx1 : G.dist q x ≤ 1 := by
        by_contra hqx2
        have := dist_eq_sum_of_both_ge_two hconn hC4 hT3 hd_max hpx2
          (by rw [dist_comm]; omega) hpq
        rw [dist_comm (u := x)] at this
        omega
      exact Or.inr (Or.inr ⟨by simp [ℓ, diamLevel, hpx_eq], hpx_eq, hqx1⟩)
    · by_cases hqx2 : 2 ≤ G.dist q x
      · have hqx_eq : G.dist q x = 2 := by omega
        exact Or.inl ⟨by simp [ℓ, diamLevel, hpx2, hqx_eq], hqx_eq, by omega⟩
      · have hpx_ne0 : G.dist p x ≠ 0 := fun h ↦ by
          obtain rfl := hconn.dist_eq_zero_iff.mp h
          rw [dist_comm] at hpq; omega
        have hqx_ne0 : G.dist q x ≠ 0 := fun h ↦ by
          obtain rfl := hconn.dist_eq_zero_iff.mp h
          omega
        have hpx1 : G.Adj p x := dist_eq_one_iff_adj.mp (by omega)
        have hqx1 : G.Adj q x := dist_eq_one_iff_adj.mp (by omega)
        exact Or.inr (Or.inl ⟨by simp [ℓ, diamLevel, hpx2, hqx2], hpx1, hqx1⟩)
  have hclique0 : ∀ u v, u ≠ v → ℓ u = 0 → ℓ v = 0 → G.Adj u v := by
    intro u v hne hu hv
    have hqu : G.dist q u = 2 := by rcases hchar u with h | h | h <;> omega
    have hqv : G.dist q v = 2 := by rcases hchar v with h | h | h <;> omega
    exact adj_of_dist_ge_two_sum_gt hconn hC4 hT3 hd_max hne
      (r := q) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hclique2 : ∀ u v, u ≠ v → ℓ u = 2 → ℓ v = 2 → G.Adj u v := by
    intro u v hne hu hv
    have hpu : G.dist p u = 2 := by rcases hchar u with h | h | h <;> omega
    have hpv : G.dist p v = 2 := by rcases hchar v with h | h | h <;> omega
    exact adj_of_dist_ge_two_sum_gt hconn hC4 hT3 hd_max hne
      (r := p) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hclique1 : ∀ u v, u ≠ v → ℓ u = 1 → ℓ v = 1 → G.Adj u v := by
    intro u v hne hu hv
    have ⟨hpu, hqu⟩ : G.Adj p u ∧ G.Adj q u := by
      rcases hchar u with ⟨h, _⟩ | ⟨_, h1, h2⟩ | ⟨h, _⟩ <;> [omega; exact ⟨h1, h2⟩; omega]
    have ⟨hpv, hqv⟩ : G.Adj p v ∧ G.Adj q v := by
      rcases hchar v with ⟨h, _⟩ | ⟨_, h1, h2⟩ | ⟨h, _⟩ <;> [omega; exact ⟨h1, h2⟩; omega]
    by_contra hnadj
    have hpq_ne : p ≠ q := by rintro rfl; rw [dist_self] at hpq; omega
    have hnpq : ¬ G.Adj p q := fun h ↦ by rw [dist_eq_one_iff_adj.mpr h] at hpq; omega
    exact hC4 (vertexFusesTo_cycleGraph_four_of_vertices hconn hpq_ne hne
      hpu hqu.symm hqv hpv.symm hnpq hnadj)
  have hnadj02 : ∀ u w, ℓ u = 0 → ℓ w = 2 → ¬ G.Adj u w := by
    intro u w hu hw hadj_uw
    have ⟨hqu, hpu_le⟩ : G.dist q u = 2 ∧ G.dist p u ≤ 1 := by
      rcases hchar u with ⟨_, h1, h2⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> [exact ⟨h1, h2⟩; omega; omega]
    have ⟨hpw, hqw_le⟩ : G.dist p w = 2 ∧ G.dist q w ≤ 1 := by
      rcases hchar w with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h1, h2⟩ <;> [omega; omega; exact ⟨h1, h2⟩]
    have hpu_ne : p ≠ u := fun h ↦ by subst h; rw [dist_eq_one_iff_adj.mpr hadj_uw] at hpw; omega
    have hqw_ne : q ≠ w := fun h ↦ by
      subst h; rw [dist_comm, dist_eq_one_iff_adj.mpr hadj_uw] at hqu; omega
    have hpu_adj : G.Adj p u :=
      dist_eq_one_iff_adj.mp (by have := hconn.pos_dist_of_ne hpu_ne; omega)
    have hqw_adj : G.Adj q w :=
      dist_eq_one_iff_adj.mp (by have := hconn.pos_dist_of_ne hqw_ne; omega)
    have hnpq : ¬ G.Adj p q := fun h ↦ by rw [dist_eq_one_iff_adj.mpr h] at hpq; omega
    have hpw_ne : p ≠ w := by rintro rfl; rw [dist_self] at hpw; omega
    have hqu_ne : q ≠ u := by rintro rfl; rw [dist_self] at hqu; omega
    have hnpw : ¬ G.Adj p w := fun h ↦ by rw [dist_eq_one_iff_adj.mpr h] at hpw; omega
    have hnqu : ¬ G.Adj q u := fun h ↦ by rw [dist_eq_one_iff_adj.mpr h] at hqu; omega
    obtain ⟨v, hpv, hvq⟩ := exists_midvertex_of_dist_eq_two hconn hpq
    have hv_u : G.Adj v u := by
      by_contra hnvu
      have hvu_ne : u ≠ v := fun h ↦ by subst h; exact hnqu hvq.symm
      by_cases hvw : G.Adj v w
      · exact hC4 (vertexFusesTo_cycleGraph_four_of_vertices hconn hpw_ne hvu_ne
          hpu_adj hadj_uw hvw.symm hpv.symm hnpw (fun h ↦ hnvu h.symm))
      · exact hC4 (vertexFusesTo_cycleGraph_four_of_five_vertices hconn
          hpu_adj hadj_uw hqw_adj.symm hvq.symm hpv.symm
          hnpw hnpq (fun h ↦ hnqu h.symm) (fun h ↦ hnvu h.symm) (fun h ↦ hvw h.symm))
    have hv_w : G.Adj v w := by
      by_contra hnvw
      have hvw_ne : v ≠ w := fun h ↦ by subst h; exact hnpw hpv
      exact hC4 (vertexFusesTo_cycleGraph_four_of_vertices hconn hvw_ne hqu_ne.symm
        hv_u hadj_uw hqw_adj.symm hvq.symm hnvw (fun h ↦ hnqu h.symm))
    exact hT3 (vertexFusesTo_starGraph_of_fan_vertices hconn
      hpv.symm hv_u hv_w hvq hpu_adj hadj_uw hqw_adj.symm hnpw hnpq (fun h ↦ hnqu h.symm))
  have hadj12 : ∀ v w, ℓ v = 1 → ℓ w = 2 → G.Adj v w := by
    intro v w hv hw
    have ⟨hpv, hqv⟩ : G.Adj p v ∧ G.Adj q v := by
      rcases hchar v with ⟨h, _⟩ | ⟨_, h1, h2⟩ | ⟨h, _⟩ <;> [omega; exact ⟨h1, h2⟩; omega]
    have ⟨hpw, hqw_le⟩ : G.dist p w = 2 ∧ G.dist q w ≤ 1 := by
      rcases hchar w with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h1, h2⟩ <;> [omega; omega; exact ⟨h1, h2⟩]
    by_contra hnvw
    have hqw_ne : q ≠ w := fun h ↦ by subst h; exact hnvw hqv.symm
    have hqw_adj : G.Adj q w :=
      dist_eq_one_iff_adj.mp (by have := hconn.pos_dist_of_ne hqw_ne; omega)
    obtain ⟨m, hpm, hmw⟩ := exists_midvertex_of_dist_eq_two hconn hpw
    have hm_not0 : ℓ m ≠ 0 := fun hm0 ↦ hnadj02 m w hm0 hw hmw
    have hm_not2 : ℓ m ≠ 2 := fun hm2 ↦ by
      have hpm2 : G.dist p m = 2 := by rcases hchar m with h | h | h <;> omega
      rw [dist_eq_one_iff_adj.mpr hpm] at hpm2; omega
    have hm1 : ℓ m = 1 := by rcases hchar m with h | h | h <;> omega
    have hmv_ne : m ≠ v := fun h ↦ by subst h; exact hnvw hmw
    have hmv : G.Adj m v := hclique1 m v hmv_ne hm1 hv
    have hqm : G.Adj q m := by
      rcases hchar m with ⟨h, _⟩ | ⟨_, _, h2⟩ | ⟨h, _⟩ <;> [omega; exact h2; omega]
    have hnpq : ¬ G.Adj p q := fun h ↦ by rw [dist_eq_one_iff_adj.mpr h] at hpq; omega
    have hnpw : ¬ G.Adj p w := fun h ↦ by rw [dist_eq_one_iff_adj.mpr h] at hpw; omega
    exact hT3 (vertexFusesTo_starGraph_of_fan_vertices hconn
      hpm.symm hmv hqm.symm hmw hpv hqv.symm hqw_adj hnpq hnpw hnvw)
  have hadj01 : ∀ u v, ℓ u = 0 → ℓ v = 1 → G.Adj u v := by
    intro u v hu hv
    have ⟨hqu, hpu_le⟩ : G.dist q u = 2 ∧ G.dist p u ≤ 1 := by
      rcases hchar u with ⟨_, h1, h2⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> [exact ⟨h1, h2⟩; omega; omega]
    have ⟨hpv, hqv⟩ : G.Adj p v ∧ G.Adj q v := by
      rcases hchar v with ⟨h, _⟩ | ⟨_, h1, h2⟩ | ⟨h, _⟩ <;> [omega; exact ⟨h1, h2⟩; omega]
    by_contra hnuv
    have hpu_ne : p ≠ u := fun h ↦ by subst h; exact hnuv hpv
    have hpu_adj : G.Adj p u :=
      dist_eq_one_iff_adj.mp (by have := hconn.pos_dist_of_ne hpu_ne; omega)
    obtain ⟨m, hqm, hmu⟩ := exists_midvertex_of_dist_eq_two hconn hqu
    have hm_not2 : ℓ m ≠ 2 := fun hm2 ↦ hnadj02 u m hu hm2 hmu.symm
    have hm_not0 : ℓ m ≠ 0 := fun hm0 ↦ by
      have hqm2 : G.dist q m = 2 := by rcases hchar m with h | h | h <;> omega
      rw [dist_eq_one_iff_adj.mpr hqm] at hqm2; omega
    have hm1 : ℓ m = 1 := by rcases hchar m with h | h | h <;> omega
    have hmv_ne : m ≠ v := fun h ↦ by subst h; exact hnuv hmu.symm
    have hmv : G.Adj m v := hclique1 m v hmv_ne hm1 hv
    have hpm : G.Adj p m := by
      rcases hchar m with ⟨h, _⟩ | ⟨_, h1, _⟩ | ⟨h, _⟩ <;> [omega; exact h1; omega]
    have hnpq : ¬ G.Adj p q := fun h ↦ by rw [dist_eq_one_iff_adj.mpr h] at hpq; omega
    have hnqu : ¬ G.Adj q u := fun h ↦ by rw [dist_eq_one_iff_adj.mpr h] at hqu; omega
    exact hT3 (vertexFusesTo_starGraph_of_fan_vertices hconn
      hqm.symm hmv hpm.symm hmu hqv hpv.symm hpu_adj
      (fun h ↦ hnpq h.symm) hnqu (fun h ↦ hnuv h.symm))
  rw [isMultipathLevel_iff]
  intro u v hne
  change G.Adj u v ↔ |ℓ u - ℓ v| ≤ 1
  rcases hchar u with ⟨hu, _⟩ | ⟨hu, _⟩ | ⟨hu, _⟩ <;>
    rcases hchar v with ⟨hv, _⟩ | ⟨hv, _⟩ | ⟨hv, _⟩
  · simp [hu, hv, hclique0 u v hne hu hv]
  · simp [hu, hv, hadj01 u v hu hv]
  · simp [hu, hv, hnadj02 u v hu hv]
  · simp [hu, hv, (hadj01 v u hv hu).symm]
  · simp [hu, hv, hclique1 u v hne hu hv]
  · simp [hu, hv, hadj12 u v hu hv]
  · have hn20 : ¬ G.Adj u v := fun h ↦ hnadj02 v u hv hu h.symm
    simp [hu, hv, hn20]
  · simp [hu, hv, (hadj12 v u hv hu).symm]
  · simp [hu, hv, hclique2 u v hne hu hv]

private lemma isMultipathLevel_diam_three {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected)
    (hC4 : ¬ (VertexFusesTo (cycleGraph 4)) G)
    (hT3 : ¬ (VertexFusesTo (starGraph (0 : Fin 4))) G)
    {p q : V} (hpq : G.dist p q = 3) (hd_max : ∀ a b, G.dist a b ≤ 3) :
    (IsMultipathLevel G) (diamLevel G p q 3) := by
  let ℓ := diamLevel G p q 3
  have hchar : ∀ x,
      (ℓ x = 0 ∧ G.dist q x = 3 ∧ G.dist p x ≤ 1) ∨
      (ℓ x = 1 ∧ G.dist q x = 2 ∧ G.dist p x = 1) ∨
      (ℓ x = 2 ∧ G.dist p x = 2 ∧ G.dist q x = 1) ∨
      (ℓ x = 3 ∧ G.dist p x = 3 ∧ G.dist q x ≤ 1) := by
    intro x
    have hpx_le := hd_max p x
    have hqx_le := hd_max q x
    have htri : 3 ≤ G.dist p x + G.dist q x := by
      have := hconn.dist_triangle (u := p) (v := x) (w := q)
      rw [hpq, dist_comm (u := x)] at this
      exact this
    by_cases hpx2 : 2 ≤ G.dist p x
    · rcases (show G.dist p x = 2 ∨ G.dist p x = 3 by omega) with hpx_eq | hpx_eq
      · have hqx_eq : G.dist q x = 1 := by
          by_contra hqx_ne1
          have hqx2 : 2 ≤ G.dist q x := by omega
          have := dist_eq_sum_of_both_ge_two hconn hC4 hT3 hd_max hpx2
            (by rw [dist_comm]; exact hqx2) hpq
          rw [dist_comm (u := x)] at this
          omega
        exact Or.inr (Or.inr (Or.inl ⟨by simp [ℓ, diamLevel, hpx_eq], hpx_eq, hqx_eq⟩))
      · have hqx_le1 : G.dist q x ≤ 1 := by
          by_contra hqx2
          have := dist_eq_sum_of_both_ge_two hconn hC4 hT3 hd_max hpx2
            (by rw [dist_comm]; omega) hpq
          rw [dist_comm (u := x)] at this
          omega
        exact Or.inr (Or.inr (Or.inr ⟨by simp [ℓ, diamLevel, hpx_eq], hpx_eq, hqx_le1⟩))
    · have hqx2 : 2 ≤ G.dist q x := by omega
      rcases (show G.dist q x = 2 ∨ G.dist q x = 3 by omega) with hqx_eq | hqx_eq
      · have hpx_eq : G.dist p x = 1 := by omega
        exact Or.inr (Or.inl ⟨by simp [ℓ, diamLevel, hpx2, hqx_eq], hqx_eq, hpx_eq⟩)
      · exact Or.inl ⟨by simp [ℓ, diamLevel, hpx2, hqx_eq], hqx_eq, by omega⟩
  have hadj12 : ∀ u v, ℓ u = 1 → ℓ v = 2 → G.Adj u v := by
    intro u v hu hv
    have ⟨hqu, hpu1⟩ : G.dist q u = 2 ∧ G.dist p u = 1 := by
      rcases hchar u with ⟨h, _⟩ | ⟨_, h1, h2⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        [omega; exact ⟨h1, h2⟩; omega; omega]
    have ⟨hpv, hqv1⟩ : G.dist p v = 2 ∧ G.dist q v = 1 := by
      rcases hchar v with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h1, h2⟩ | ⟨h, _⟩ <;>
        [omega; omega; exact ⟨h1, h2⟩; omega]
    by_contra hnuv
    obtain ⟨u', hqu', hu'u⟩ := exists_midvertex_of_dist_eq_two hconn hqu
    obtain ⟨v', hpv', hv'v⟩ := exists_midvertex_of_dist_eq_two hconn hpv
    have hpu'_ge2 : 2 ≤ G.dist p u' := by
      have htri := hconn.dist_triangle (u := p) (v := u') (w := q)
      rw [hpq, dist_comm (u := u'), dist_eq_one_iff_adj.mpr hqu'] at htri; omega
    have hpu'_le : G.dist p u' ≤ 3 := hd_max p u'
    have hqv'_ge2 : 2 ≤ G.dist q v' := by
      have htri := hconn.dist_triangle (u := p) (v := v') (w := q)
      rw [hpq, dist_eq_one_iff_adj.mpr hpv', dist_comm (u := v')] at htri; omega
    have hqv'_le : G.dist q v' ≤ 3 := hd_max q v'
    have hu'v : G.Adj u' v := adj_of_dist_ge_two_sum_gt hconn hC4 hT3 hd_max
      (fun h ↦ by subst h; exact hnuv hu'u.symm) (r := p) hpu'_ge2
      (by omega) (by omega) (by omega) (by omega)
    have hv'u : G.Adj v' u := adj_of_dist_ge_two_sum_gt hconn hC4 hT3 hd_max
      (fun h ↦ by subst h; exact hnuv hv'v) (r := q) hqv'_ge2
      (by omega) (by omega) (by omega) (by omega)
    by_cases hv'u' : G.Adj v' u'
    · exact hT3 (vertexFusesTo_starGraph_of_fan_vertices hconn
        hpv'.symm hv'u hv'u' hv'v (dist_eq_one_iff_adj.mp hpu1) hu'u.symm hu'v
        (fun h ↦ by rw [dist_eq_one_iff_adj.mpr h] at hpu'_ge2; omega)
        (fun h ↦ by rw [dist_eq_one_iff_adj.mpr h] at hpv; omega) hnuv)
    · exact hC4 (vertexFusesTo_cycleGraph_four_of_vertices hconn
        (fun h ↦ by subst h; omega)
        (fun h ↦ by subst h; rw [dist_eq_one_iff_adj.mpr hpv'] at hpu'_ge2; omega)
        hu'u.symm hu'v hv'v.symm hv'u hnuv (fun h ↦ hv'u' h.symm))
  rw [isMultipathLevel_iff]
  intro u v hne
  change G.Adj u v ↔ |ℓ u - ℓ v| ≤ 1
  constructor
  · intro hadj
    have htri_p1 : G.dist p u ≤ G.dist p v + 1 := by
      simpa [dist_eq_one_iff_adj.mpr hadj.symm] using hconn.dist_triangle (u := p) (v := v) (w := u)
    have htri_p2 : G.dist p v ≤ G.dist p u + 1 := by
      simpa [dist_eq_one_iff_adj.mpr hadj] using hconn.dist_triangle (u := p) (v := u) (w := v)
    have htri_q1 : G.dist q u ≤ G.dist q v + 1 := by
      simpa [dist_eq_one_iff_adj.mpr hadj.symm] using hconn.dist_triangle (u := q) (v := v) (w := u)
    have htri_q2 : G.dist q v ≤ G.dist q u + 1 := by
      simpa [dist_eq_one_iff_adj.mpr hadj] using hconn.dist_triangle (u := q) (v := u) (w := v)
    rw [abs_le]
    rcases hchar u with ⟨hu, _, _⟩ | ⟨hu, _, _⟩ | ⟨hu, _, _⟩ | ⟨hu, _, _⟩ <;>
      rcases hchar v with ⟨hv, _, _⟩ | ⟨hv, _, _⟩ | ⟨hv, _, _⟩ | ⟨hv, _, _⟩ <;> omega
  · intro hle
    rw [abs_le] at hle
    rcases hchar u with ⟨hu, hqu, _⟩ | ⟨hu, hqu, _⟩ | ⟨hu, hpu, _⟩ | ⟨hu, hpu, _⟩ <;>
      rcases hchar v with ⟨hv, hqv, _⟩ | ⟨hv, hqv, _⟩ | ⟨hv, hpv, _⟩ | ⟨hv, hpv, _⟩ <;>
      first
      | omega
      | exact hadj12 u v hu hv
      | exact (hadj12 v u hv hu).symm
      | exact adj_of_dist_ge_two_sum_gt hconn hC4 hT3 hd_max hne (r := q)
          (by omega) (by omega) (by omega) (by omega) (by omega)
      | exact adj_of_dist_ge_two_sum_gt hconn hC4 hT3 hd_max hne (r := p)
          (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma isMultipathLevel_diam_four_le {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected)
    (hC4 : ¬ (VertexFusesTo (cycleGraph 4)) G)
    (hT3 : ¬ (VertexFusesTo (starGraph (0 : Fin 4))) G)
    {d : ℕ} (hd4 : 4 ≤ d) {p q : V} (hpq : G.dist p q = d) (hd_max : ∀ a b, G.dist a b ≤ d) :
    (IsMultipathLevel G) (diamLevel G p q d) := by
  let ℓ := diamLevel G p q d
  have hchar : ∀ x,
      0 ≤ ℓ x ∧ ℓ x ≤ (d : ℤ) ∧
      (2 ≤ ℓ x → (G.dist p x : ℤ) = ℓ x) ∧
      (ℓ x ≤ (d : ℤ) - 2 → (G.dist q x : ℤ) = (d : ℤ) - ℓ x) ∧
      (ℓ x ≤ 1 → G.dist p x ≤ 1) ∧
      ((d : ℤ) - 1 ≤ ℓ x → G.dist q x ≤ 1) := by
    intro x
    have hpx_le := hd_max p x
    have hqx_le := hd_max q x
    have htri : d ≤ G.dist p x + G.dist q x := by
      have := hconn.dist_triangle (u := p) (v := x) (w := q)
      rw [hpq, dist_comm (u := x)] at this
      exact this
    by_cases hpx2 : 2 ≤ G.dist p x
    · have hℓx : ℓ x = (G.dist p x : ℤ) := by simp [ℓ, diamLevel, hpx2]
      refine ⟨by omega, by omega, fun _ ↦ hℓx.symm, fun hle ↦ ?_, fun hle ↦ by omega, fun hge ↦ ?_⟩
      · have hqx2 : 2 ≤ G.dist q x := by omega
        have hsum := dist_eq_sum_of_both_ge_two hconn hC4 hT3 hd_max hpx2
          (by rw [dist_comm]; exact hqx2) hpq
        rw [dist_comm (u := x)] at hsum
        omega
      · by_contra hqx2
        have hsum := dist_eq_sum_of_both_ge_two hconn hC4 hT3 hd_max hpx2
          (by rw [dist_comm]; omega) hpq
        rw [dist_comm (u := x)] at hsum
        omega
    · have hqx2 : 2 ≤ G.dist q x := by omega
      have hℓx : ℓ x = (d : ℤ) - (G.dist q x : ℤ) := by simp [ℓ, diamLevel, hpx2, hqx2]
      refine ⟨by omega, by omega, fun hge ↦ by omega, fun _ ↦ by omega,
        fun _ ↦ by omega, fun _ ↦ by omega⟩
  rw [isMultipathLevel_iff]
  intro u v hne
  change G.Adj u v ↔ |ℓ u - ℓ v| ≤ 1
  constructor
  · intro hadj
    have htri_p1 : G.dist p u ≤ G.dist p v + 1 := by
      simpa [dist_eq_one_iff_adj.mpr hadj.symm] using hconn.dist_triangle (u := p) (v := v) (w := u)
    have htri_p2 : G.dist p v ≤ G.dist p u + 1 := by
      simpa [dist_eq_one_iff_adj.mpr hadj] using hconn.dist_triangle (u := p) (v := u) (w := v)
    have htri_q1 : G.dist q u ≤ G.dist q v + 1 := by
      simpa [dist_eq_one_iff_adj.mpr hadj.symm] using hconn.dist_triangle (u := q) (v := v) (w := u)
    have htri_q2 : G.dist q v ≤ G.dist q u + 1 := by
      simpa [dist_eq_one_iff_adj.mpr hadj] using hconn.dist_triangle (u := q) (v := u) (w := v)
    have htri_pq : d ≤ G.dist p u + 1 + G.dist q v := by
      have h1 := hconn.dist_triangle (u := p) (v := u) (w := q)
      have h2 := hconn.dist_triangle (u := u) (v := v) (w := q)
      rw [hpq] at h1
      rw [dist_eq_one_iff_adj.mpr hadj, dist_comm (u := v)] at h2
      omega
    have htri_qp : d ≤ G.dist p v + 1 + G.dist q u := by
      have h1 := hconn.dist_triangle (u := p) (v := v) (w := q)
      have h2 := hconn.dist_triangle (u := v) (v := u) (w := q)
      rw [hpq] at h1
      rw [dist_eq_one_iff_adj.mpr hadj.symm, dist_comm (u := u)] at h2
      omega
    obtain ⟨hu0, hud, hu_p, hu_q, hu_p1, hu_q1⟩ := hchar u
    obtain ⟨hv0, hvd, hv_p, hv_q, hv_p1, hv_q1⟩ := hchar v
    rw [abs_le]
    by_cases hu2 : 2 ≤ ℓ u <;> by_cases hv2 : 2 ≤ ℓ v
    · have := hu_p hu2; have := hv_p hv2; omega
    · have hvp1 := hv_p1 (by omega)
      have hqv := hv_q (by omega)
      by_cases hud2 : ℓ u ≤ (d : ℤ) - 2
      · have hqu := hu_q hud2; omega
      · have := hu_q1 (by omega); omega
    · have hup1 := hu_p1 (by omega)
      have hqu := hu_q (by omega)
      by_cases hvd2 : ℓ v ≤ (d : ℤ) - 2
      · have hqv := hv_q hvd2; omega
      · have := hv_q1 (by omega); omega
    · omega
  · intro hle
    rw [abs_le] at hle
    by_contra hnadj
    suffices ∀ x y : V, x ≠ y → ℓ x ≤ ℓ y → ℓ y ≤ ℓ x + 1 → ¬ G.Adj x y → False by
      rcases le_total (ℓ u) (ℓ v) with huv | hvu
      · exact this u v hne huv (by omega) hnadj
      · exact this v u hne.symm hvu (by omega) (fun h ↦ hnadj h.symm)
    intro x y hxy hxy1 hxy2 hnxy
    obtain ⟨hx0, hxd, hx_p, hx_q, _, _⟩ := hchar x
    obtain ⟨hy0, hyd, hy_p, hy_q, _, _⟩ := hchar y
    by_cases hx1 : ℓ x ≤ 1
    · have hqx := hx_q (by omega)
      have hqy := hy_q (by omega)
      exact hnxy (adj_of_dist_ge_two_sum_gt hconn hC4 hT3 hd_max hxy
        (r := q) (by omega) (by omega) (by omega) (by omega) (by omega))
    by_cases hyd1 : (d : ℤ) - 1 ≤ ℓ y
    · have hpx := hx_p (by omega)
      have hpy := hy_p (by omega)
      exact hnxy (adj_of_dist_ge_two_sum_gt hconn hC4 hT3 hd_max hxy
        (r := p) (by omega) (by omega) (by omega) (by omega) (by omega))
    have hpx := hx_p (by omega)
    have hpy := hy_p (by omega)
    have hqx := hx_q (by omega)
    have hqy := hy_q (by omega)
    by_cases hsum_gt : (d : ℤ) < ℓ x + ℓ y
    · exact hnxy (adj_of_dist_ge_two_sum_gt hconn hC4 hT3 hd_max hxy
        (r := p) (by omega) (by omega) (by omega) (by omega) (by omega))
    by_cases hsum_lt : ℓ x + ℓ y < (d : ℤ)
    · exact hnxy (adj_of_dist_ge_two_sum_gt hconn hC4 hT3 hd_max hxy
        (r := q) (by omega) (by omega) (by omega) (by omega) (by omega))
    have hsum_eq : ℓ x + ℓ y = (d : ℤ) := by omega
    have hdist_xy : G.dist x y = d := by
      have hdxy_ge2 : 2 ≤ G.dist x y := hconn.one_lt_dist_of_ne_of_not_adj hxy hnxy
      have hdxy_le := hd_max x y
      by_contra hne_d
      exact no_triple_dist_ge_two_lt_sum hconn hC4 hT3 (r := p) (u := x) (v := y)
        (by omega) (by omega) hdxy_ge2 (by omega) (by omega) (by omega)
    obtain ⟨P, hP⟩ := hconn.exists_walk_length_eq_dist p x
    let a := P.getVert 1
    have hpa : G.Adj p a := by
      have h0 := P.adj_getVert_succ (i := 0) (by omega)
      rwa [Walk.getVert_zero] at h0
    have hax : G.dist a x = G.dist p x - 1 := by
      have hd := dist_getVert_of_le hconn hP (i := 1) (j := P.length) (by omega) le_rfl
      rw [Walk.getVert_length, hP] at hd
      exact hd
    have haq : G.dist a q = d - 1 := by
      have h1 : d ≤ 1 + G.dist a q := by
        simpa [hpq, dist_eq_one_iff_adj.mpr hpa] using
          hconn.dist_triangle (u := p) (v := a) (w := q)
      have h2 : G.dist a q ≤ G.dist a x + G.dist x q := hconn.dist_triangle
      rw [dist_comm (u := x)] at h2
      omega
    have hay : G.dist a y = G.dist p y + 1 := by
      have h1 : G.dist a y ≤ 1 + G.dist p y := by
        simpa [dist_eq_one_iff_adj.mpr hpa.symm] using
          hconn.dist_triangle (u := a) (v := p) (w := y)
      have h2 : d ≤ G.dist x a + G.dist a y := by
        simpa [hdist_xy] using hconn.dist_triangle (u := x) (v := a) (w := y)
      rw [dist_comm (u := x)] at h2
      omega
    have h_avq := dist_eq_add_of_ge_two hconn hC4 hT3 (u := a) (v := y) (w := q)
      (by rw [dist_comm]; omega) (by rw [dist_comm]; omega) (by omega)
    rw [dist_comm (u := y)] at h_avq
    omega

/-- Multipath lemma (`graph-alexandrov-en.tex`, lines 257–260): every connected finite graph `G`
avoiding `cycleGraph 4` and `starGraph (0 : Fin 4)` under vertex fusion is a multipath. -/
theorem isMultipath_of_not_vertexFusesTo {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected)
    (hC4 : ¬ (VertexFusesTo (cycleGraph 4)) G)
    (hT3 : ¬ (VertexFusesTo (starGraph (0 : Fin 4))) G) :
    (IsMultipath G) := by
  classical
  cases nonempty_fintype V
  have : Nonempty V := hconn.nonempty
  let S : Finset ℕ := Finset.univ.image (fun ab : V × V ↦ G.dist ab.1 ab.2)
  have hS : S.Nonempty := Finset.univ_nonempty.image _
  let d : ℕ := S.max' hS
  have hd_max : ∀ a b : V, G.dist a b ≤ d := fun a b ↦
    S.le_max' _ (Finset.mem_image_of_mem _ (Finset.mem_univ (a, b)))
  obtain ⟨⟨p, q⟩, -, hpq⟩ := Finset.mem_image.mp (S.max'_mem hS)
  have hpq' : G.dist p q = d := hpq
  rw [isMultipath_iff]
  refine ⟨hconn, ?_⟩
  rcases (show d ≤ 1 ∨ d = 2 ∨ d = 3 ∨ 4 ≤ d by omega) with hd1 | hd2 | hd3 | hd4
  · refine ⟨fun _ ↦ 0, isMultipathLevel_iff.mpr fun u v hne ↦ ?_⟩
    have huv_pos := hconn.pos_dist_of_ne hne
    have huv_le := hd_max u v
    have hadj : G.Adj u v := dist_eq_one_iff_adj.mp (by omega)
    simp [hadj]
  · exact ⟨diamLevel G p q 2,
      isMultipathLevel_diam_two hconn hC4 hT3 (hd2 ▸ hpq') (fun a b ↦ hd2 ▸ hd_max a b)⟩
  · exact ⟨diamLevel G p q 3,
      isMultipathLevel_diam_three hconn hC4 hT3 (hd3 ▸ hpq') (fun a b ↦ hd3 ▸ hd_max a b)⟩
  · exact ⟨diamLevel G p q d, isMultipathLevel_diam_four_le hconn hC4 hT3 hd4 hpq' hd_max⟩

end MultipathLemma

/-! ### Section 3: Multipath Level-Sequence Proposition -/

section MultipathProposition

private def finSixMultipathAdj (s : Fin 6 → ℕ) (i j : Fin 6) : Prop :=
  i ≠ j ∧ |(s i : ℤ) - (s j : ℤ)| ≤ 1

private def finSixMultipath (s : Fin 6 → ℕ) : SimpleGraph (Fin 6) where
  Adj := finSixMultipathAdj s
  symm := ⟨fun _ _ ⟨hne, hle⟩ ↦ ⟨hne.symm, by rwa [abs_sub_comm]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance instDecidableRelFinSixMultipathAdj (s : Fin 6 → ℕ) :
    DecidableRel (finSixMultipath s).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ |(s i : ℤ) - (s j : ℤ)| ≤ 1))

private noncomputable def finSixMultipathIsoInduce {m : ℕ} {k : Fin (m + 1) → ℕ}
    {s : Fin 6 → ℕ} (f : Fin 6 → Σ i : Fin (m + 1), Fin (k i))
    (hinj : Function.Injective f) (c : ℕ)
    (hlvl : ∀ x : Fin 6, (f x).1.val = c + s x) :
    finSixMultipath s ≃g (multipathOfSeq k).induce (Set.range f) := by
  classical
  let φ : Fin 6 → Set.range f := fun x ↦ ⟨f x, ⟨x, rfl⟩⟩
  have hbij : Function.Bijective φ :=
    ⟨fun x y h ↦ hinj (congrArg Subtype.val h),
      fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  refine { toEquiv := Equiv.ofBijective φ hbij, map_rel_iff' := fun {x y} ↦ ?_ }
  change (multipathOfSeq k).Adj (f x) (f y) ↔ x ≠ y ∧ |(s x : ℤ) - (s y : ℤ)| ≤ 1
  rw [multipathOfSeq_adj, hinj.ne_iff, hlvl x, hlvl y]
  have hsub : ((c + s x : ℕ) : ℤ) - ((c + s y : ℕ) : ℤ) = (s x : ℤ) - (s y : ℤ) := by omega
  rw [hsub]

private lemma twoStepFuseSix {H : SimpleGraph (Fin 6)}
    {W : Type*} (T : SimpleGraph W)
    (v₁ v₂ v₃ v₄ : Fin 6)
    (hne13 : v₃ ≠ v₁) (hne23 : v₃ ≠ v₂)
    (hne14 : v₄ ≠ v₁) (hne24 : v₄ ≠ v₂)
    (hadj12 : H.Adj v₁ v₂) (hadj34 : H.Adj v₃ v₄)
    (S₁ : Fin 6 → Bool) (S₂ : Option (Fin 6) → Bool)
    (hS₁ : ∀ u : Fin 6, u ≠ v₁ → u ≠ v₂ →
      (H.Adj u v₁ ∧ H.Adj u v₂ → S₁ u = true) ∧
      (¬ H.Adj u v₁ ∧ ¬ H.Adj u v₂ → S₁ u = false))
    (hS₂_none :
      (S₁ v₃ = true ∧ S₁ v₄ = true → S₂ none = true) ∧
      (S₁ v₃ = false ∧ S₁ v₄ = false → S₂ none = false))
    (hS₂_some : ∀ u : Fin 6, u ≠ v₁ → u ≠ v₂ → u ≠ v₃ → u ≠ v₄ →
      (H.Adj u v₃ ∧ H.Adj u v₄ → S₂ (some u) = true) ∧
      (¬ H.Adj u v₃ ∧ ¬ H.Adj u v₄ → S₂ (some u) = false))
    (r₁ r₂ : Fin 6)
    (hr₁ : r₁ ≠ v₁ ∧ r₁ ≠ v₂ ∧ r₁ ≠ v₃ ∧ r₁ ≠ v₄)
    (hr₂ : r₂ ≠ v₁ ∧ r₂ ≠ v₂ ∧ r₂ ≠ v₃ ∧ r₂ ≠ v₄)
    (hr12 : r₁ ≠ r₂)
    (hcov : ∀ u : Fin 6, u = v₁ ∨ u = v₂ ∨ u = v₃ ∨ u = v₄ ∨ u = r₁ ∨ u = r₂)
    (g : W ≃ Fin 4)
    (hT : ∀ x y : W, T.Adj x y ↔
      match g x, g y with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ => False
      | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => S₂ none = true
      | ⟨0, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨0, _⟩ => S₂ (some r₁) = true
      | ⟨0, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨0, _⟩ => S₂ (some r₂) = true
      | ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨1, _⟩ => S₁ r₁ = true
      | ⟨1, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨1, _⟩ => S₁ r₂ = true
      | ⟨2, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨2, _⟩ => H.Adj r₁ r₂) :
    (VertexFusesTo T) H := by
  let P₁ : {u : Fin 6 // u ≠ v₁ ∧ u ≠ v₂} → Prop := fun u ↦ S₁ u.1 = true
  have hP₁ : (IsValidFusionPred H) v₁ v₂ P₁ := by
    rw [isValidFusionPred_iff]
    intro u
    obtain ⟨h1, h2⟩ := hS₁ u.1 u.2.1 u.2.2
    exact ⟨h1, fun hn hs ↦ by have := h2 hn; dsimp [P₁] at hs; rw [hs] at this; cases this⟩
  let H₁ := (fuseVertices H) v₁ v₂ P₁
  let w₃ : Option {u : Fin 6 // u ≠ v₁ ∧ u ≠ v₂} := some ⟨v₃, hne13, hne23⟩
  let w₄ : Option {u : Fin 6 // u ≠ v₁ ∧ u ≠ v₂} := some ⟨v₄, hne14, hne24⟩
  have hadj_w : H₁.Adj w₃ w₄ := fuseVertices_adj_some_some.mpr hadj34
  let P₂ : {z : Option {u : Fin 6 // u ≠ v₁ ∧ u ≠ v₂} // z ≠ w₃ ∧ z ≠ w₄} → Prop :=
    fun z ↦ match z.1 with
      | none => S₂ none = true
      | some u => S₂ (some u.1) = true
  have hP₂ : (IsValidFusionPred H₁) w₃ w₄ P₂ := by
    rw [isValidFusionPred_iff]
    rintro ⟨none | u, hz3, hz4⟩
    · simp only [w₃, w₄, H₁, fuseVertices_adj_none_some, P₁, P₂]
      refine ⟨hS₂_none.1, fun ⟨hn3, hn4⟩ hs ↦ ?_⟩
      have hb3 : S₁ v₃ = false := Bool.eq_false_iff.mpr hn3
      have hb4 : S₁ v₄ = false := Bool.eq_false_iff.mpr hn4
      have := hS₂_none.2 ⟨hb3, hb4⟩
      rw [hs] at this; cases this
    · have hu3 : u.1 ≠ v₃ := fun h ↦ hz3 (congrArg some (Subtype.ext h))
      have hu4 : u.1 ≠ v₄ := fun h ↦ hz4 (congrArg some (Subtype.ext h))
      simp only [w₃, w₄, H₁, fuseVertices_adj_some_some, P₂]
      obtain ⟨h1, h2⟩ := hS₂_some u.1 u.2.1 u.2.2 hu3 hu4
      exact ⟨h1, fun hn hs ↦ by have := h2 hn; rw [hs] at this; cases this⟩
  let H₂ := (fuseVertices H₁) w₃ w₄ P₂
  let z_uR : Option {z : Option {u : Fin 6 // u ≠ v₁ ∧ u ≠ v₂} // z ≠ w₃ ∧ z ≠ w₄} := none
  let z_uL : Option {z : Option {u : Fin 6 // u ≠ v₁ ∧ u ≠ v₂} // z ≠ w₃ ∧ z ≠ w₄} :=
    some ⟨none, by simp [w₃], by simp [w₄]⟩
  let z_r₁ : Option {z : Option {u : Fin 6 // u ≠ v₁ ∧ u ≠ v₂} // z ≠ w₃ ∧ z ≠ w₄} :=
    some ⟨some ⟨r₁, hr₁.1, hr₁.2.1⟩,
      fun h ↦ hr₁.2.2.1 (congrArg Subtype.val (Option.some.inj h)),
      fun h ↦ hr₁.2.2.2 (congrArg Subtype.val (Option.some.inj h))⟩
  let z_r₂ : Option {z : Option {u : Fin 6 // u ≠ v₁ ∧ u ≠ v₂} // z ≠ w₃ ∧ z ≠ w₄} :=
    some ⟨some ⟨r₂, hr₂.1, hr₂.2.1⟩,
      fun h ↦ hr₂.2.2.1 (congrArg Subtype.val (Option.some.inj h)),
      fun h ↦ hr₂.2.2.2 (congrArg Subtype.val (Option.some.inj h))⟩
  let ψ : Fin 4 → Option {z : Option {u : Fin 6 // u ≠ v₁ ∧ u ≠ v₂} // z ≠ w₃ ∧ z ≠ w₄} :=
    fun
      | ⟨0, _⟩ => z_uR
      | ⟨1, _⟩ => z_uL
      | ⟨2, _⟩ => z_r₁
      | ⟨3, _⟩ => z_r₂
  let ψ_inv : Option {z : Option {u : Fin 6 // u ≠ v₁ ∧ u ≠ v₂} // z ≠ w₃ ∧ z ≠ w₄} → Fin 4 :=
    fun
      | none => 0
      | some ⟨none, _⟩ => 1
      | some ⟨some u, _⟩ => if u.1 = r₁ then 2 else 3
  have hleft_ψ : Function.LeftInverse ψ_inv ψ := fun i ↦ by
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp [ψ, ψ_inv, z_uR, z_uL, z_r₁]
    | ⟨3, _⟩ => simp [ψ, ψ_inv, z_r₂, hr12.symm]
  have hright_ψ : Function.RightInverse ψ_inv ψ := by
    rintro (none | ⟨none | ⟨u, hu1, hu2⟩, hz3, hz4⟩)
    · rfl
    · rfl
    · rcases hcov u with rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hu1 rfl)
      · exact False.elim (hu2 rfl)
      · exact False.elim (hz3 rfl)
      · exact False.elim (hz4 rfl)
      · simp [ψ, ψ_inv, z_r₁]
      · simp [ψ, ψ_inv, z_r₂, hr12.symm]
  let e : T ≃g H₂ :=
    { toEquiv := g.trans ⟨ψ, ψ_inv, hleft_ψ, hright_ψ⟩
      map_rel_iff' := fun {x y} ↦ by
        change H₂.Adj (ψ (g x)) (ψ (g y)) ↔ T.Adj x y
        rw [hT x y]
        generalize g x = i, g y = j
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => exact fuseVertices_adj_none_none
        | ⟨1, _⟩, ⟨1, _⟩ =>
          simp only [ψ, z_uL, H₂, fuseVertices_adj_some_some, H₁, fuseVertices_adj_none_none]
        | ⟨2, _⟩, ⟨2, _⟩ =>
          simp only [ψ, z_r₁, H₂, fuseVertices_adj_some_some, H₁, H.loopless.irrefl]
        | ⟨3, _⟩, ⟨3, _⟩ =>
          simp only [ψ, z_r₂, H₂, fuseVertices_adj_some_some, H₁, H.loopless.irrefl]
        | ⟨0, _⟩, ⟨1, _⟩ => simp only [ψ, z_uR, z_uL, H₂, fuseVertices_adj_none_some, P₂]
        | ⟨1, _⟩, ⟨0, _⟩ => simp only [ψ, z_uR, z_uL, H₂, fuseVertices_adj_some_none, P₂]
        | ⟨0, _⟩, ⟨2, _⟩ => simp only [ψ, z_uR, z_r₁, H₂, fuseVertices_adj_none_some, P₂]
        | ⟨2, _⟩, ⟨0, _⟩ => simp only [ψ, z_uR, z_r₁, H₂, fuseVertices_adj_some_none, P₂]
        | ⟨0, _⟩, ⟨3, _⟩ => simp only [ψ, z_uR, z_r₂, H₂, fuseVertices_adj_none_some, P₂]
        | ⟨3, _⟩, ⟨0, _⟩ => simp only [ψ, z_uR, z_r₂, H₂, fuseVertices_adj_some_none, P₂]
        | ⟨1, _⟩, ⟨2, _⟩ =>
          simp only [ψ, z_uL, z_r₁, H₂, fuseVertices_adj_some_some, H₁,
            fuseVertices_adj_none_some, P₁]
        | ⟨2, _⟩, ⟨1, _⟩ =>
          simp only [ψ, z_uL, z_r₁, H₂, fuseVertices_adj_some_some, H₁,
            fuseVertices_adj_some_none, P₁]
        | ⟨1, _⟩, ⟨3, _⟩ =>
          simp only [ψ, z_uL, z_r₂, H₂, fuseVertices_adj_some_some, H₁,
            fuseVertices_adj_none_some, P₁]
        | ⟨3, _⟩, ⟨1, _⟩ =>
          simp only [ψ, z_uL, z_r₂, H₂, fuseVertices_adj_some_some, H₁,
            fuseVertices_adj_some_none, P₁]
        | ⟨2, _⟩, ⟨3, _⟩ =>
          simp only [ψ, z_r₁, z_r₂, H₂, fuseVertices_adj_some_some, H₁]
        | ⟨3, _⟩, ⟨2, _⟩ =>
          simp only [ψ, z_r₁, z_r₂, H₂, fuseVertices_adj_some_some, H₁]
          exact adj_comm H r₂ r₁ }
  exact (VertexFusesTo.of_iso e).trans
    ((VertexFusesTo.of_fuseVertices hadj_w hP₂).trans
      (VertexFusesTo.of_fuseVertices hadj12 hP₁))

private lemma vertexFusesTo_starGraph_11211 :
    (VertexFusesTo (starGraph (0 : Fin 4))) (finSixMultipath ![0, 1, 2, 2, 3, 4]) := by
  let s : Fin 6 → ℕ := ![0, 1, 2, 2, 3, 4]
  let S₁ : Fin 6 → Bool := fun u ↦ decide (u = 2)
  let S₂ : Option (Fin 6) → Bool := fun
    | none => false
    | some u => decide (u = 2)
  let g : Fin 4 ≃ Fin 4 :=
    { toFun := ![2, 0, 1, 3]
      invFun := ![1, 2, 0, 3]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  refine twoStepFuseSix (H := finSixMultipath s) (starGraph (0 : Fin 4))
    0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    S₁ S₂ ?_ ?_ ?_ 2 3 (by decide) (by decide) (by decide) ?_ g ?_
  · intro u hu1 hu2
    fin_cases u <;> simp_all [s, S₁, finSixMultipath, finSixMultipathAdj]
  · simp [S₁, S₂]
  · intro u hu1 hu2 hu3 hu4
    fin_cases u <;> simp_all [s, S₂, finSixMultipath, finSixMultipathAdj]
  · intro u; fin_cases u <;> simp
  · intro x y
    fin_cases x <;> fin_cases y <;> simp [g, s, S₁, S₂, finSixMultipath, finSixMultipathAdj]

private lemma vertexFusesTo_cycleGraph_1221 :
    (VertexFusesTo (cycleGraph 4)) (finSixMultipath ![0, 1, 1, 2, 2, 3]) := by
  let s : Fin 6 → ℕ := ![0, 1, 1, 2, 2, 3]
  let S₁ : Fin 6 → Bool := fun u ↦ decide (u = 2 ∨ u = 4)
  let S₂ : Option (Fin 6) → Bool := fun
    | none => true
    | some u => decide (u = 3)
  refine twoStepFuseSix (H := finSixMultipath s) (cycleGraph 4)
    0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    S₁ S₂ ?_ ?_ ?_ 2 3 (by decide) (by decide) (by decide) ?_ (Equiv.refl (Fin 4)) ?_
  · intro u hu1 hu2
    fin_cases u <;> simp_all [s, S₁, finSixMultipath, finSixMultipathAdj]
  · simp [S₁, S₂]
  · intro u hu1 hu2 hu3 hu4
    fin_cases u <;> simp_all [s, S₂, finSixMultipath, finSixMultipathAdj]
  · intro u; fin_cases u <;> simp
  · intro x y; fin_cases x <;> fin_cases y <;> dsimp [s, S₁, S₂] <;> decide

private lemma vertexFusesTo_cycleGraph_222 :
    (VertexFusesTo (cycleGraph 4)) (finSixMultipath ![0, 0, 1, 1, 2, 2]) := by
  let s : Fin 6 → ℕ := ![0, 0, 1, 1, 2, 2]
  let S₁ : Fin 6 → Bool := fun u ↦ decide (u = 1 ∨ u = 3 ∨ u = 4)
  let S₂ : Option (Fin 6) → Bool := fun
    | none => false
    | some u => decide (u = 1 ∨ u = 4)
  let g : Fin 4 ≃ Fin 4 :=
    { toFun := ![1, 2, 0, 3]
      invFun := ![2, 0, 1, 3]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  refine twoStepFuseSix (H := finSixMultipath s) (cycleGraph 4)
    0 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    S₁ S₂ ?_ ?_ ?_ 1 4 (by decide) (by decide) (by decide) ?_ g ?_
  · intro u hu1 hu2
    fin_cases u <;> simp_all [s, S₁, finSixMultipath, finSixMultipathAdj]
  · simp [S₁, S₂]
  · intro u hu1 hu2 hu3 hu4
    fin_cases u <;> simp_all [s, S₂, finSixMultipath, finSixMultipathAdj]
  · intro u; fin_cases u <;> simp
  · intro x y; fin_cases x <;> fin_cases y <;> dsimp [g, s, S₁, S₂] <;> decide

private lemma multipathSeq_level_eq_one_of_four_le {m : ℕ} {k : Fin (m + 1) → ℕ}
    (hk : ∀ j, 0 < k j)
    (hT3 : ¬ (VertexFusesTo (starGraph (0 : Fin 4))) (multipathOfSeq k))
    (hm : 4 ≤ m) (i : Fin (m + 1)) (hlo : 2 ≤ i.val) (hhi : i.val ≤ m - 2) :
    k i = 1 := by
  have hpos := hk i
  by_contra hne1
  have hge2 : 2 ≤ k i := by omega
  let c : ℕ := i.val - 2
  let f : Fin 6 → Σ j : Fin (m + 1), Fin (k j) := fun
    | ⟨0, _⟩ => ⟨⟨c + 0, by omega⟩, ⟨0, hk _⟩⟩
    | ⟨1, _⟩ => ⟨⟨c + 1, by omega⟩, ⟨0, hk _⟩⟩
    | ⟨2, _⟩ => ⟨i, ⟨0, by omega⟩⟩
    | ⟨3, _⟩ => ⟨i, ⟨1, by omega⟩⟩
    | ⟨4, _⟩ => ⟨⟨c + 3, by omega⟩, ⟨0, hk _⟩⟩
    | ⟨5, _⟩ => ⟨⟨c + 4, by omega⟩, ⟨0, hk _⟩⟩
  have hlvl : ∀ x : Fin 6, (f x).1.val = c + (![0, 1, 2, 2, 3, 4] : Fin 6 → ℕ) x := by
    intro x
    fin_cases x <;> dsimp [f, c] <;> omega
  have hinj : Function.Injective f := fun x y hxy ↦ by
    have h1 := congrArg (fun z : Σ j : Fin (m + 1), Fin (k j) ↦ z.1.val) hxy
    rw [hlvl x, hlvl y] at h1
    fin_cases x <;> fin_cases y <;> simp_all [f, Fin.ext_iff]
  have hiso := finSixMultipathIsoInduce (s := ![0, 1, 2, 2, 3, 4]) f hinj c hlvl
  have hconn := connected_multipathOfSeq hk
  have hind := vertexFusesTo_induce_of_connected hconn (s := Set.range f) ⟨f 0, ⟨0, rfl⟩⟩
  exact hT3 ((VertexFusesTo.trans vertexFusesTo_starGraph_11211) ((VertexFusesTo.of_iso hiso).trans
  hind))

private lemma multipathSeq_level_eq_one_of_eq_three {m : ℕ} {k : Fin (m + 1) → ℕ}
    (hk : ∀ j, 0 < k j)
    (hC4 : ¬ (VertexFusesTo (cycleGraph 4)) (multipathOfSeq k))
    (hm : m = 3) :
    k ⟨1, by omega⟩ = 1 ∨ k ⟨2, by omega⟩ = 1 := by
  subst hm
  have hk0 : 0 < k 0 := hk 0
  have hk1 : 0 < k 1 := hk 1
  have hk2 : 0 < k 2 := hk 2
  have hk3 : 0 < k 3 := hk 3
  change k 1 = 1 ∨ k 2 = 1
  by_contra hnot
  push Not at hnot
  let f : Fin 6 → Σ j : Fin 4, Fin (k j) := fun
    | ⟨0, _⟩ => ⟨0, ⟨0, hk0⟩⟩
    | ⟨1, _⟩ => ⟨1, ⟨0, hk1⟩⟩
    | ⟨2, _⟩ => ⟨1, ⟨1, by omega⟩⟩
    | ⟨3, _⟩ => ⟨2, ⟨0, hk2⟩⟩
    | ⟨4, _⟩ => ⟨2, ⟨1, by omega⟩⟩
    | ⟨5, _⟩ => ⟨3, ⟨0, hk3⟩⟩
  have hlvl : ∀ x : Fin 6, (f x).1.val = 0 + (![0, 1, 1, 2, 2, 3] : Fin 6 → ℕ) x := by
    intro x; fin_cases x <;> rfl
  have hinj : Function.Injective f := fun x y hxy ↦ by
    have h1 := congrArg (fun z : Σ j : Fin 4, Fin (k j) ↦ z.1.val) hxy
    rw [hlvl x, hlvl y] at h1
    fin_cases x <;> fin_cases y <;> simp_all [f, Fin.ext_iff]
  have hiso := finSixMultipathIsoInduce (s := ![0, 1, 1, 2, 2, 3]) f hinj 0 hlvl
  have hconn := connected_multipathOfSeq hk
  have hind := vertexFusesTo_induce_of_connected hconn (s := Set.range f) ⟨f 0, ⟨0, rfl⟩⟩
  exact hC4 ((VertexFusesTo.trans vertexFusesTo_cycleGraph_1221) ((VertexFusesTo.of_iso hiso).trans
  hind))

private lemma multipathSeq_level_eq_one_of_eq_two {m : ℕ} {k : Fin (m + 1) → ℕ}
    (hk : ∀ j, 0 < k j)
    (hC4 : ¬ (VertexFusesTo (cycleGraph 4)) (multipathOfSeq k))
    (hm : m = 2) :
    k ⟨0, by omega⟩ = 1 ∨ k ⟨1, by omega⟩ = 1 ∨ k ⟨2, by omega⟩ = 1 := by
  subst hm
  have hk0 : 0 < k 0 := hk 0
  have hk1 : 0 < k 1 := hk 1
  have hk2 : 0 < k 2 := hk 2
  change k 0 = 1 ∨ k 1 = 1 ∨ k 2 = 1
  by_contra hnot
  push Not at hnot
  let f : Fin 6 → Σ j : Fin 3, Fin (k j) := fun
    | ⟨0, _⟩ => ⟨0, ⟨0, hk0⟩⟩
    | ⟨1, _⟩ => ⟨0, ⟨1, by omega⟩⟩
    | ⟨2, _⟩ => ⟨1, ⟨0, hk1⟩⟩
    | ⟨3, _⟩ => ⟨1, ⟨1, by omega⟩⟩
    | ⟨4, _⟩ => ⟨2, ⟨0, hk2⟩⟩
    | ⟨5, _⟩ => ⟨2, ⟨1, by omega⟩⟩
  have hlvl : ∀ x : Fin 6, (f x).1.val = 0 + (![0, 0, 1, 1, 2, 2] : Fin 6 → ℕ) x := by
    intro x; fin_cases x <;> rfl
  have hinj : Function.Injective f := fun x y hxy ↦ by
    have h1 := congrArg (fun z : Σ j : Fin 3, Fin (k j) ↦ z.1.val) hxy
    rw [hlvl x, hlvl y] at h1
    fin_cases x <;> fin_cases y <;> simp_all [f, Fin.ext_iff]
  have hiso := finSixMultipathIsoInduce (s := ![0, 0, 1, 1, 2, 2]) f hinj 0 hlvl
  have hconn := connected_multipathOfSeq hk
  have hind := vertexFusesTo_induce_of_connected hconn (s := Set.range f) ⟨f 0, ⟨0, rfl⟩⟩
  exact hC4 ((VertexFusesTo.trans vertexFusesTo_cycleGraph_222) ((VertexFusesTo.of_iso hiso).trans
  hind))

/-- Multipath level-sequence proposition (`graph-alexandrov-en.tex`, lines 361–371): every
multipath `G` with level-size sequence `k : Fin (m + 1) → ℕ` avoiding `cycleGraph 4` and
`starGraph (0 : Fin 4)` under vertex fusion satisfies
`Papers.arxiv_2212_08016.IsTrivialMultipathSeq k`. -/
theorem isTrivialMultipathSeq_of_not_vertexFusesTo {V : Type*} {G : SimpleGraph V}
    {m : ℕ} {k : Fin (m + 1) → ℕ}
    (hmp : (IsMultipathWithSeq G) k)
    (hC4 : ¬ (VertexFusesTo (cycleGraph 4)) G)
    (hT3 : ¬ (VertexFusesTo (starGraph (0 : Fin 4))) G) :
    IsTrivialMultipathSeq k := by
  obtain ⟨hk, ⟨e⟩⟩ := isMultipathWithSeq_iff.mp hmp
  have hC4' : ¬ (VertexFusesTo (cycleGraph 4)) (multipathOfSeq k) :=
    fun h ↦ hC4 ((Iso.vertexFusesTo_iff_right e).mpr h)
  have hT3' : ¬ (VertexFusesTo (starGraph (0 : Fin 4))) (multipathOfSeq k) :=
    fun h ↦ hT3 ((Iso.vertexFusesTo_iff_right e).mpr h)
  rw [isTrivialMultipathSeq_iff]
  exact ⟨multipathSeq_level_eq_one_of_four_le hk hT3',
    multipathSeq_level_eq_one_of_eq_three hk hC4',
    multipathSeq_level_eq_one_of_eq_two hk hC4'⟩

/-- Item (a) of the multipath level-sequence proposition (`graph-alexandrov-en.tex`, line 366): if
a graph `G` is a multipath with sequence `k : Fin (m + 1) → ℕ` avoiding `cycleGraph 4` and
`starGraph (0 : Fin 4)` under vertex fusion and `4 ≤ m`, then every interior level
`2 ≤ i ≤ m - 2` satisfies `k i = 1`. -/
theorem multipath_level_eq_one_of_four_le {V : Type*} {G : SimpleGraph V}
    {m : ℕ} {k : Fin (m + 1) → ℕ}
    (hmp : (IsMultipathWithSeq G) k)
    (hC4 : ¬ (VertexFusesTo (cycleGraph 4)) G)
    (hT3 : ¬ (VertexFusesTo (starGraph (0 : Fin 4))) G)
    (hm : 4 ≤ m) (i : Fin (m + 1)) (hlo : 2 ≤ i.val) (hhi : i.val ≤ m - 2) :
    k i = 1 :=
  (isTrivialMultipathSeq_iff.mp (isTrivialMultipathSeq_of_not_vertexFusesTo hmp hC4 hT3)).1
    hm i hlo hhi

/-- Item (b) of the multipath level-sequence proposition (`graph-alexandrov-en.tex`, line 367): if
a graph `G` is a multipath with sequence `k : Fin (m + 1) → ℕ` avoiding `cycleGraph 4` and
`starGraph (0 : Fin 4)` under vertex fusion and `m = 3`, then `k 1 = 1` or `k 2 = 1`. -/
theorem multipath_level_eq_one_of_eq_three {V : Type*} {G : SimpleGraph V}
    {m : ℕ} {k : Fin (m + 1) → ℕ}
    (hmp : (IsMultipathWithSeq G) k)
    (hC4 : ¬ (VertexFusesTo (cycleGraph 4)) G)
    (hT3 : ¬ (VertexFusesTo (starGraph (0 : Fin 4))) G)
    (hm : m = 3) :
    k ⟨1, by omega⟩ = 1 ∨ k ⟨2, by omega⟩ = 1 :=
  (isTrivialMultipathSeq_iff.mp (isTrivialMultipathSeq_of_not_vertexFusesTo hmp hC4 hT3)).2.1 hm

/-- Item (c) of the multipath level-sequence proposition (`graph-alexandrov-en.tex`, line 368): if
a graph `G` is a multipath with sequence `k : Fin (m + 1) → ℕ` avoiding `cycleGraph 4` and
`starGraph (0 : Fin 4)` under vertex fusion and `m = 2`, then `k 0 = 1`, `k 1 = 1`, or `k 2 = 1`. -/
theorem multipath_level_eq_one_of_eq_two {V : Type*} {G : SimpleGraph V}
    {m : ℕ} {k : Fin (m + 1) → ℕ}
    (hmp : (IsMultipathWithSeq G) k)
    (hC4 : ¬ (VertexFusesTo (cycleGraph 4)) G)
    (hT3 : ¬ (VertexFusesTo (starGraph (0 : Fin 4))) G)
    (hm : m = 2) :
    k ⟨0, by omega⟩ = 1 ∨ k ⟨1, by omega⟩ = 1 ∨ k ⟨2, by omega⟩ = 1 :=
  (isTrivialMultipathSeq_iff.mp (isTrivialMultipathSeq_of_not_vertexFusesTo hmp hC4 hT3)).2.2 hm

end MultipathProposition

end Papers.arxiv_2212_08016
