module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shenwei Huang, Yiao Ju, T. Karthick,
   "Coloring ($P_5$, kite)-free graphs", arXiv:2204.08631 (v1), https://arxiv.org/abs/2204.08631v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08631.C5Partition

import Papers.arxiv_2204_08631.C5Case1
import Papers.arxiv_2204_08631.C5Case2
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Maximal $C_5$ Blowup Case 3 and Lemma `thm:ghasc5`

Formalizes Case 3 of Lemma `\label{thm:ghasc5}` and the combined Lemma
`\label{thm:ghasc5}` of `arXiv:2204.08631v1` (*Coloring ($P_5$, kite)-free graphs*,
Huang–Ju–Karthick):

- Case 3 (`colorable_seven_of_case3`): if `G` is `(2K_2, K_3 + K_1, C_5 + K_1, K_6)`-free with
  maximal `C_5`-blowup `P` and `G[P.D]` is `(C_5, \overline{C_6})`-free, then `G` is `7`-colorable
  (covering both the `K_3`-free bipartite subcase and the triangle `R ⊆ D` decomposition with
  properties `(i)`–`(vii)` and Cases 3.1–3.2).
- Lemma `\label{thm:ghasc5}` (`colorable_seven_of_ghasc5`): every finite
  `(2K_2, K_3 + K_1, C_5 + K_1, K_6)`-free graph containing an induced `C_5` is `7`-colorable.

## Main declarations

- `Papers.arxiv_2204_08631.C5Blowup.colorable_seven_of_case3` (Case 3)
- `Papers.arxiv_2204_08631.colorable_seven_of_ghasc5` (Lemma `\label{thm:ghasc5}`)

## Source correspondence

- `main.tex`, Section 2.2, Case 3 (`\label{c5-case3}`,
  ll. 806–894) and Lemma `\label{thm:ghasc5}` (ll. 267–269, 540–666).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_08631

open SimpleGraph

namespace C5Blowup

section Case3

variable {V : Type*} {G : SimpleGraph V}

private def S3 (P : C5Blowup G) (r : Fin 3 → V) (j : Fin 3) : Set V :=
  {u ∈ P.D \ Set.range r | ∀ k : Fin 3, G.Adj u (r k) ↔ k = j}

private def T3 (P : C5Blowup G) (r : Fin 3 → V) (j : Fin 3) : Set V :=
  {u ∈ P.D \ Set.range r | ∀ k : Fin 3, G.Adj u (r k) ↔ k ≠ j}

private def W3 (P : C5Blowup G) (r : Fin 3 → V) (j : Fin 3) : Set V :=
  {b ∈ P.BSet | ∀ k : Fin 3, G.Adj b (r k) ↔ k ≠ j}

private lemma fin3_ne_add_one (j : Fin 3) : j ≠ j + 1 := by fin_cases j <;> decide
private lemma fin3_ne_add_two (j : Fin 3) : j ≠ j + 2 := by fin_cases j <;> decide
private lemma fin3_add1_ne_add2 (j : Fin 3) : j + 1 ≠ j + 2 := by fin_cases j <;> decide

private lemma fin3_cases (j k : Fin 3) : k = j ∨ k = j + 1 ∨ k = j + 2 := by
  fin_cases j <;> fin_cases k <;> decide

private lemma S3_adj_self {P : C5Blowup G} {r : Fin 3 → V} {j : Fin 3} {u : V}
    (hu : u ∈ S3 P r j) : G.Adj u (r j) :=
  (hu.2 j).mpr rfl

private lemma S3_nadj_of_ne {P : C5Blowup G} {r : Fin 3 → V} {j k : Fin 3} {u : V}
    (hu : u ∈ S3 P r j) (hjk : k ≠ j) : ¬ G.Adj u (r k) :=
  fun h ↦ hjk ((hu.2 k).mp h)

private lemma T3_nadj_self {P : C5Blowup G} {r : Fin 3 → V} {j : Fin 3} {u : V}
    (hu : u ∈ T3 P r j) : ¬ G.Adj u (r j) :=
  fun h ↦ ((hu.2 j).mp h) rfl

private lemma T3_adj_of_ne {P : C5Blowup G} {r : Fin 3 → V} {j k : Fin 3} {u : V}
    (hu : u ∈ T3 P r j) (hjk : k ≠ j) : G.Adj u (r k) :=
  (hu.2 k).mpr hjk

private lemma W3_nadj_self {P : C5Blowup G} {r : Fin 3 → V} {j : Fin 3} {b : V}
    (hb : b ∈ W3 P r j) : ¬ G.Adj b (r j) :=
  fun h ↦ ((hb.2 j).mp h) rfl

private lemma W3_adj_of_ne {P : C5Blowup G} {r : Fin 3 → V} {j k : Fin 3} {b : V}
    (hb : b ∈ W3 P r j) (hjk : k ≠ j) : G.Adj b (r k) :=
  (hb.2 k).mpr hjk

private lemma W3_disj {P : C5Blowup G} (r : Fin 3 → V) {j k : Fin 3} (hjk : j ≠ k) :
    Disjoint (W3 P r j) (W3 P r k) :=
  Set.disjoint_left.mpr fun _ hj hk ↦ W3_nadj_self hj (W3_adj_of_ne hk hjk)

private lemma third_fin3 {a b : Fin 3} (hab : a ≠ b) :
    ∃ c : Fin 3, c ≠ a ∧ c ≠ b ∧ (a = c + 1 ∧ b = c + 2 ∨ a = c + 2 ∧ b = c + 1) := by
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · exact ⟨2, by decide, by decide, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨1, by decide, by decide, .inr ⟨rfl, rfl⟩⟩
  · exact ⟨2, by decide, by decide, .inr ⟨rfl, rfl⟩⟩
  · exact absurd rfl hab
  · exact ⟨0, by decide, by decide, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨1, by decide, by decide, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨0, by decide, by decide, .inr ⟨rfl, rfl⟩⟩
  · exact absurd rfl hab

private lemma mem_S3_or_T3_of_D_sdiff_range {P : C5Blowup G} (hG : IsReducedP5KiteFree G)
    (hK6 : G.CliqueFree 6) {r : Fin 3 → V} (hrD : ∀ j : Fin 3, r j ∈ P.D)
    (hr_adj : ∀ {j k : Fin 3}, j ≠ k → G.Adj (r j) (r k))
    {u : V} (hu : u ∈ P.D \ Set.range r) :
    (∃ j : Fin 3, u ∈ S3 P r j) ∨ (∃ j : Fin 3, u ∈ T3 P r j) := by
  have hdom : G.Adj u (r 0) ∨ G.Adj u (r 1) ∨ G.Adj u (r 2) :=
    triangle_dominating hG.k3PlusP1
      (hr_adj (by decide : (0 : Fin 3) ≠ 1))
      (hr_adj (by decide : (0 : Fin 3) ≠ 2))
      (hr_adj (by decide : (1 : Fin 3) ≠ 2)) u
  have hnot_all : ¬ (G.Adj u (r 0) ∧ G.Adj u (r 1) ∧ G.Adj u (r 2)) := by
    rintro ⟨h0, h1, h2⟩
    exact CliqueFree.not_four (P.D_cliqueFree_four hG hK6)
      (show (G.induce P.D).Adj ⟨u, hu.1⟩ ⟨r 0, hrD 0⟩ from h0)
      (show (G.induce P.D).Adj ⟨u, hu.1⟩ ⟨r 1, hrD 1⟩ from h1)
      (show (G.induce P.D).Adj ⟨u, hu.1⟩ ⟨r 2, hrD 2⟩ from h2)
      (show (G.induce P.D).Adj ⟨r 0, hrD 0⟩ ⟨r 1, hrD 1⟩ from hr_adj (by decide))
      (show (G.induce P.D).Adj ⟨r 0, hrD 0⟩ ⟨r 2, hrD 2⟩ from hr_adj (by decide))
      (show (G.induce P.D).Adj ⟨r 1, hrD 1⟩ ⟨r 2, hrD 2⟩ from hr_adj (by decide))
  by_cases h0 : G.Adj u (r 0) <;> by_cases h1 : G.Adj u (r 1) <;> by_cases h2 : G.Adj u (r 2)
  · exact absurd ⟨h0, h1, h2⟩ hnot_all
  · exact .inr ⟨2, hu, fun k ↦ by fin_cases k <;> simp [h0, h1, h2]⟩
  · exact .inr ⟨1, hu, fun k ↦ by fin_cases k <;> simp [h0, h1, h2]⟩
  · exact .inl ⟨0, hu, fun k ↦ by fin_cases k <;> simp [h0, h1, h2]⟩
  · exact .inr ⟨0, hu, fun k ↦ by fin_cases k <;> simp [h0, h1, h2]⟩
  · exact .inl ⟨1, hu, fun k ↦ by fin_cases k <;> simp [h0, h1, h2]⟩
  · exact .inl ⟨2, hu, fun k ↦ by fin_cases k <;> simp [h0, h1, h2]⟩
  · exact absurd hdom (by tauto)

private lemma mem_W3_of_BSet {P : C5Blowup G} (hG : IsReducedP5KiteFree G)
    (hK6 : G.CliqueFree 6) {r : Fin 3 → V} (hrD : ∀ j : Fin 3, r j ∈ P.D)
    (hr_adj : ∀ {j k : Fin 3}, j ≠ k → G.Adj (r j) (r k))
    {b : V} (hbB : b ∈ P.BSet) : ∃ j : Fin 3, b ∈ W3 P r j := by
  obtain ⟨_, hbi⟩ := Set.mem_iUnion.mp hbB
  have htwo := (P.B_adj_two_of_triangle_in_D hG hK6 (hrD 0) (hrD 1) (hrD 2)
    (hr_adj (by decide : (0 : Fin 3) ≠ 1))
    (hr_adj (by decide : (0 : Fin 3) ≠ 2))
    (hr_adj (by decide : (1 : Fin 3) ≠ 2)) hbi).1
  rcases htwo with ⟨hn0, ha1, ha2⟩ | ⟨ha0, hn1, ha2⟩ | ⟨ha0, ha1, hn2⟩
  · exact ⟨0, hbB, fun k ↦ by fin_cases k <;> simp [hn0, ha1, ha2]⟩
  · exact ⟨1, hbB, fun k ↦ by fin_cases k <;> simp [ha0, hn1, ha2]⟩
  · exact ⟨2, hbB, fun k ↦ by fin_cases k <;> simp [ha0, ha1, hn2]⟩

private lemma S3_isIndepSet {P : C5Blowup G} (hG : IsReducedP5KiteFree G) {r : Fin 3 → V}
    (hr_adj : ∀ {j k : Fin 3}, j ≠ k → G.Adj (r j) (r k)) (j : Fin 3) :
    G.IsIndepSet (S3 P r j) := by
  intro x hx y hy _ hxy
  exact hG.not_twoK2 hxy (hr_adj (fin3_add1_ne_add2 j))
    (S3_nadj_of_ne hx (fin3_ne_add_one j).symm) (S3_nadj_of_ne hx (fin3_ne_add_two j).symm)
    (S3_nadj_of_ne hy (fin3_ne_add_one j).symm) (S3_nadj_of_ne hy (fin3_ne_add_two j).symm)

private lemma T3_isIndepSet {P : C5Blowup G} (hG : IsReducedP5KiteFree G) (hK6 : G.CliqueFree 6)
    {r : Fin 3 → V} (hrD : ∀ j : Fin 3, r j ∈ P.D)
    (hr_adj : ∀ {j k : Fin 3}, j ≠ k → G.Adj (r j) (r k)) (j : Fin 3) :
    G.IsIndepSet (T3 P r j) := by
  intro x hx y hy _ hxy
  exact CliqueFree.not_four (P.D_cliqueFree_four hG hK6)
    (show (G.induce P.D).Adj ⟨x, hx.1.1⟩ ⟨y, hy.1.1⟩ from hxy)
    (show (G.induce P.D).Adj ⟨x, hx.1.1⟩ ⟨r (j + 1), hrD _⟩ from
      T3_adj_of_ne hx (fin3_ne_add_one j).symm)
    (show (G.induce P.D).Adj ⟨x, hx.1.1⟩ ⟨r (j + 2), hrD _⟩ from
      T3_adj_of_ne hx (fin3_ne_add_two j).symm)
    (show (G.induce P.D).Adj ⟨y, hy.1.1⟩ ⟨r (j + 1), hrD _⟩ from
      T3_adj_of_ne hy (fin3_ne_add_one j).symm)
    (show (G.induce P.D).Adj ⟨y, hy.1.1⟩ ⟨r (j + 2), hrD _⟩ from
      T3_adj_of_ne hy (fin3_ne_add_two j).symm)
    (show (G.induce P.D).Adj ⟨r (j + 1), hrD _⟩ ⟨r (j + 2), hrD _⟩ from
      hr_adj (fin3_add1_ne_add2 j))

private lemma W3_isBipartite {P : C5Blowup G} (hG : IsReducedP5KiteFree G) {r : Fin 3 → V}
    (hrD : ∀ j : Fin 3, r j ∈ P.D) (j : Fin 3) :
    (G.induce (W3 P r j)).IsBipartite := by
  have hsub : W3 P r j ⊆ nonNeighborSet G (r j) := fun b hb ↦ by
    obtain ⟨i, hbi⟩ := Set.mem_iUnion.mp hb.1
    refine ⟨fun heq ↦ Set.disjoint_left.mp (P.B_disj_D i) hbi (heq ▸ hrD j), ?_⟩
    exact fun h ↦ W3_nadj_self hb h.symm
  exact (isBipartite_induce_nonNeighborSet hG (r j)).induce_mono hsub

private lemma not_colorable_two_of_triangle {W : Type*} {H : SimpleGraph W} {a b c : W}
    (hab : H.Adj a b) (hac : H.Adj a c) (hbc : H.Adj b c) : ¬ H.Colorable 2 := by
  intro ⟨col⟩
  have h01 : col a ≠ col b := col.valid hab
  have h02 : col a ≠ col c := col.valid hac
  have h12 : col b ≠ col c := col.valid hbc
  have hfin : ∀ x y z : Fin 2, x ≠ y → x ≠ z → y ≠ z → False := by decide
  exact hfin (col a) (col b) (col c) h01 h02 h12

private lemma not_colorable_two_cycleGraph_five : ¬ (cycleGraph 5).Colorable 2 := by
  intro ⟨col⟩
  have hfin : ∀ c0 c1 c2 c3 c4 : Fin 2,
      c0 = c1 ∨ c1 = c2 ∨ c2 = c3 ∨ c3 = c4 ∨ c4 = c0 := by decide
  rcases hfin (col 0) (col 1) (col 2) (col 3) (col 4) with h | h | h | h | h
  · exact col.valid (by decide : (cycleGraph 5).Adj 0 1) h
  · exact col.valid (by decide : (cycleGraph 5).Adj 1 2) h
  · exact col.valid (by decide : (cycleGraph 5).Adj 2 3) h
  · exact col.valid (by decide : (cycleGraph 5).Adj 3 4) h
  · exact col.valid (by decide : (cycleGraph 5).Adj 4 0) h

private lemma W3_inter_B_empty {P : C5Blowup G} (hG : IsReducedP5KiteFree G) {r : Fin 3 → V}
    (hrD : ∀ j : Fin 3, r j ∈ P.D) (j : Fin 3) :
    ∃ i : Fin 5, W3 P r j ∩ P.B i = ∅ := by
  by_contra! hne
  choose b hb using hne
  have hb_succ : ∀ i : Fin 5, G.Adj (b i) (b (i + 1)) := fun i ↦
    P.B_complete_B_succ hG i (hb i).2 (hb (i + 1)).2
  have h2col : (G.induce (W3 P r j)).Colorable 2 := W3_isBipartite hG hrD j
  by_cases hdiag : ∃ i : Fin 5, G.Adj (b i) (b (i + 2))
  · obtain ⟨i, hadj⟩ := hdiag
    exact not_colorable_two_of_triangle
      (show (G.induce (W3 P r j)).Adj ⟨b i, (hb i).1⟩ ⟨b (i + 1), (hb (i + 1)).1⟩ from
        hb_succ i)
      (show (G.induce (W3 P r j)).Adj ⟨b i, (hb i).1⟩ ⟨b (i + 2), (hb (i + 2)).1⟩ from hadj)
      (show (G.induce (W3 P r j)).Adj ⟨b (i + 1), (hb (i + 1)).1⟩ ⟨b (i + 2), (hb (i + 2)).1⟩
        from by simpa [add_assoc] using hb_succ (i + 1))
      h2col
  · push Not at hdiag
    let fC5 : cycleGraph 5 ↪g G.induce (W3 P r j) :=
      cycleGraphFiveEmbedding
        (show (G.induce (W3 P r j)).Adj ⟨b 0, (hb 0).1⟩ ⟨b 1, (hb 1).1⟩ from hb_succ 0)
        (show (G.induce (W3 P r j)).Adj ⟨b 1, (hb 1).1⟩ ⟨b 2, (hb 2).1⟩ from hb_succ 1)
        (show (G.induce (W3 P r j)).Adj ⟨b 2, (hb 2).1⟩ ⟨b 3, (hb 3).1⟩ from hb_succ 2)
        (show (G.induce (W3 P r j)).Adj ⟨b 3, (hb 3).1⟩ ⟨b 4, (hb 4).1⟩ from hb_succ 3)
        (show (G.induce (W3 P r j)).Adj ⟨b 4, (hb 4).1⟩ ⟨b 0, (hb 0).1⟩ from hb_succ 4)
        (fun h ↦ hdiag 0 h) (fun h ↦ hdiag 3 h.symm)
        (fun h ↦ hdiag 1 h) (fun h ↦ hdiag 4 h.symm) (fun h ↦ hdiag 2 h)
    exact not_colorable_two_cycleGraph_five (h2col.of_hom fC5.toHom)

private lemma W3_inter_B_anticomplete {P : C5Blowup G} (hG : IsReducedP5KiteFree G)
    {r : Fin 3 → V} (hrD : ∀ j : Fin 3, r j ∈ P.D) (j : Fin 3) (i : Fin 5) :
    IsAntiCompleteBetween G (W3 P r j ∩ P.B i) (W3 P r j ∩ P.B (i + 2)) := by
  intro b hb b' hb' hbb'
  rcases P.B_adj_pair_dominates_D hG hb.2 hb'.2 hbb' (hrD j) with h | h
  · exact W3_nadj_self hb.1 h
  · exact W3_nadj_self hb'.1 h

private lemma W3_inter_B_union_isIndepSet {P : C5Blowup G} (hG : IsReducedP5KiteFree G)
    {r : Fin 3 → V} (hrD : ∀ j : Fin 3, r j ∈ P.D) (j : Fin 3) (i : Fin 5) :
    G.IsIndepSet (W3 P r j ∩ (P.B i ∪ P.B (i + 2))) := by
  rintro x ⟨hxW, hxB | hxB⟩ y ⟨hyW, hyB | hyB⟩ hne hadj
  · exact P.B_isIndepSet hG i hxB hyB hne hadj
  · exact W3_inter_B_anticomplete hG hrD j i ⟨hxW, hxB⟩ ⟨hyW, hyB⟩ hadj
  · exact W3_inter_B_anticomplete hG hrD j i ⟨hyW, hyB⟩ ⟨hxW, hxB⟩ hadj.symm
  · exact P.B_isIndepSet hG (i + 2) hxB hyB hne hadj

private lemma S3_complete_T3_union_W3 {P : C5Blowup G} (hG : IsReducedP5KiteFree G)
    {r : Fin 3 → V} (hr_adj : ∀ {j k : Fin 3}, j ≠ k → G.Adj (r j) (r k))
    (j : Fin 3) {s x : V} (hs : s ∈ S3 P r j) (hx : x ∈ T3 P r j ∪ W3 P r j) :
    G.Adj s x := by
  by_contra hna
  have hx1 : G.Adj x (r (j + 1)) := hx.elim (fun h ↦ T3_adj_of_ne h (fin3_ne_add_one j).symm)
    (fun h ↦ W3_adj_of_ne h (fin3_ne_add_one j).symm)
  have hx2 : G.Adj x (r (j + 2)) := hx.elim (fun h ↦ T3_adj_of_ne h (fin3_ne_add_two j).symm)
    (fun h ↦ W3_adj_of_ne h (fin3_ne_add_two j).symm)
  exact hG.not_k3PlusP1 hx1 hx2 (hr_adj (fin3_add1_ne_add2 j))
    (fun h ↦ hna h.symm)
    (fun h ↦ S3_nadj_of_ne hs (fin3_ne_add_one j).symm h.symm)
    (fun h ↦ S3_nadj_of_ne hs (fin3_ne_add_two j).symm h.symm)

private lemma T3_anticomplete_W3 {P : C5Blowup G} (hG : IsReducedP5KiteFree G)
    (hK6 : G.CliqueFree 6) {r : Fin 3 → V} (hrD : ∀ j : Fin 3, r j ∈ P.D)
    (hr_adj : ∀ {j k : Fin 3}, j ≠ k → G.Adj (r j) (r k))
    (j : Fin 3) {t b : V} (ht : t ∈ T3 P r j) (hb : b ∈ W3 P r j) :
    ¬ G.Adj t b := by
  intro htb
  obtain ⟨_, hbi⟩ := Set.mem_iUnion.mp hb.1
  exact CliqueFree.not_three (P.D_N_b_cliqueFree_three hG hK6 hbi)
    (show (G.induce (P.D ∩ G.neighborSet b)).Adj
        ⟨t, ht.1.1, htb.symm⟩ ⟨r (j + 1), hrD _, (W3_adj_of_ne hb (fin3_ne_add_one j).symm)⟩ from
      T3_adj_of_ne ht (fin3_ne_add_one j).symm)
    (show (G.induce (P.D ∩ G.neighborSet b)).Adj
        ⟨t, ht.1.1, htb.symm⟩ ⟨r (j + 2), hrD _, (W3_adj_of_ne hb (fin3_ne_add_two j).symm)⟩ from
      T3_adj_of_ne ht (fin3_ne_add_two j).symm)
    (show (G.induce (P.D ∩ G.neighborSet b)).Adj
        ⟨r (j + 1), hrD _, (W3_adj_of_ne hb (fin3_ne_add_one j).symm)⟩
        ⟨r (j + 2), hrD _, (W3_adj_of_ne hb (fin3_ne_add_two j).symm)⟩ from
      hr_adj (fin3_add1_ne_add2 j))

private lemma exists_S3_empty_or_isIndepSet {P : C5Blowup G} (hG : IsReducedP5KiteFree G)
    (hDC5free : (G.induce P.D).IsInducedSubgraphFree (cycleGraph 5))
    (hDC6barFree : (G.induce P.D).IsInducedSubgraphFree (cycleGraph 6)ᶜ)
    {r : Fin 3 → V} (hrD : ∀ j : Fin 3, r j ∈ P.D)
    (hr_adj : ∀ {j k : Fin 3}, j ≠ k → G.Adj (r j) (r k)) :
    (∃ j : Fin 3, S3 P r j = ∅) ∨ G.IsIndepSet (⋃ j : Fin 3, S3 P r j) := by
  by_cases hemp : ∃ j : Fin 3, S3 P r j = ∅
  · exact .inl hemp
  · right
    push Not at hemp
    have hne : ∀ j : Fin 3, (S3 P r j).Nonempty := hemp
    intro x hx y hy _ hxy
    obtain ⟨a, hxa⟩ := Set.mem_iUnion.mp hx
    obtain ⟨b, hyb⟩ := Set.mem_iUnion.mp hy
    have hab : a ≠ b := fun h ↦ S3_isIndepSet hG hr_adj a hxa (h ▸ hyb) hxy.ne hxy
    obtain ⟨c, hca, hcb, _⟩ := third_fin3 hab
    obtain ⟨z, hzc⟩ := hne c
    have hadj_ab : ∀ {x y : V} {a b : Fin 3}, c ≠ a → c ≠ b → a ≠ b →
        x ∈ S3 P r a → y ∈ S3 P r b → G.Adj x y → G.Adj x z → ¬ G.Adj y z → False :=
      fun {x y a b} hca hcb hab hxa hyb hxy hxz hnyz ↦
        not_c5_of_free hDC5free
          (show (G.induce P.D).Adj ⟨x, hxa.1.1⟩ ⟨y, hyb.1.1⟩ from hxy)
          (show (G.induce P.D).Adj ⟨y, hyb.1.1⟩ ⟨r b, hrD b⟩ from S3_adj_self hyb)
          (show (G.induce P.D).Adj ⟨r b, hrD b⟩ ⟨r c, hrD c⟩ from hr_adj hcb.symm)
          (show (G.induce P.D).Adj ⟨r c, hrD c⟩ ⟨z, hzc.1.1⟩ from (S3_adj_self hzc).symm)
          (show (G.induce P.D).Adj ⟨z, hzc.1.1⟩ ⟨x, hxa.1.1⟩ from hxz.symm)
          (fun h ↦ S3_nadj_of_ne hxa hab.symm h)
          (fun h ↦ S3_nadj_of_ne hxa hca h)
          (fun h ↦ S3_nadj_of_ne hyb hcb h)
          (fun h ↦ hnyz h)
          (fun h ↦ S3_nadj_of_ne hzc hcb.symm h.symm)
    by_cases hxz : G.Adj x z <;> by_cases hyz : G.Adj y z
    · let v : Fin 6 → ↑P.D := ![⟨x, hxa.1.1⟩, ⟨r b, hrD b⟩, ⟨z, hzc.1.1⟩,
        ⟨r a, hrD a⟩, ⟨y, hyb.1.1⟩, ⟨r c, hrD c⟩]
      have emb : (cycleGraph 6)ᶜ ↪g G.induce P.D :=
        complCycleGraphEmbedding (by decide) v
          (fun i j _ h0 h1 h2 ↦ by
            fin_cases i <;> fin_cases j <;> simp only [Fin.isValue] at h0 h1 h2 ⊢
            · exact absurd rfl h0
            · exact absurd rfl h1
            · exact hxz
            · exact S3_adj_self hxa
            · exact hxy
            · exact absurd rfl h2
            · exact absurd rfl h2
            · exact absurd rfl h0
            · exact absurd rfl h1
            · exact hr_adj hab.symm
            · exact (S3_adj_self hyb).symm
            · exact hr_adj hcb.symm
            · exact hxz.symm
            · exact absurd rfl h2
            · exact absurd rfl h0
            · exact absurd rfl h1
            · exact hyz.symm
            · exact S3_adj_self hzc
            · exact (S3_adj_self hxa).symm
            · exact hr_adj hab
            · exact absurd rfl h2
            · exact absurd rfl h0
            · exact absurd rfl h1
            · exact hr_adj hca.symm
            · exact hxy.symm
            · exact S3_adj_self hyb
            · exact hyz
            · exact absurd rfl h2
            · exact absurd rfl h0
            · exact absurd rfl h1
            · exact absurd rfl h1
            · exact hr_adj hcb
            · exact (S3_adj_self hzc).symm
            · exact hr_adj hca
            · exact absurd rfl h2
            · exact absurd rfl h0)
          (fun i _ ↦ by
            fin_cases i
            · exact S3_nadj_of_ne hxa hab.symm
            · exact fun h ↦ S3_nadj_of_ne hzc hcb.symm h.symm
            · exact S3_nadj_of_ne hzc hca.symm
            · exact fun h ↦ S3_nadj_of_ne hyb hab h.symm
            · exact S3_nadj_of_ne hyb hcb
            · exact fun h ↦ S3_nadj_of_ne hxa hca h.symm)
      exact ((isInducedSubgraphFree_iff _ _).mp hDC6barFree).false emb
    · exact hadj_ab hca hcb hab hxa hyb hxy hxz hyz
    · exact hadj_ab hcb hca hab.symm hyb hxa hxy.symm hyz hxz
    · exact hG.not_twoK2 (v₀ := x) (v₁ := y) (v₂ := z) (v₃ := r c)
        hxy (S3_adj_self hzc) hxz (S3_nadj_of_ne hxa hca)
        hyz (S3_nadj_of_ne hyb hcb)

private lemma W3_nadj_complete_S3 {P : C5Blowup G} (hG : IsReducedP5KiteFree G)
    {r : Fin 3 → V} (hr_adj : ∀ {j k : Fin 3}, j ≠ k → G.Adj (r j) (r k))
    (hs_ne : ∀ j : Fin 3, (S3 P r j).Nonempty)
    (hs_ind : G.IsIndepSet (⋃ j : Fin 3, S3 P r j))
    (j : Fin 3) {b b' : V} (hb : b ∈ W3 P r (j + 1)) (hb' : b' ∈ W3 P r (j + 2))
    (hnbb' : ¬ G.Adj b b') :
    ∀ s ∈ ⋃ k : Fin 3, S3 P r k, G.Adj b s ∧ G.Adj b' s := by
  have hs_nadj : ∀ {a c : Fin 3} {u v : V},
      u ∈ S3 P r a → v ∈ S3 P r c → ¬ G.Adj u v := fun {a c u v} hu hv hadj ↦
    hs_ind (Set.mem_iUnion.mpr ⟨a, hu⟩) (Set.mem_iUnion.mpr ⟨c, hv⟩) hadj.ne hadj
  have step : ∀ {s₁ s₂ s₀ : V},
      s₁ ∈ S3 P r (j + 1) → s₂ ∈ S3 P r (j + 2) → s₀ ∈ S3 P r j →
      G.Adj b s₁ ∧ G.Adj b' s₁ ∧ G.Adj b s₂ ∧ G.Adj b' s₂ ∧ G.Adj b s₀ ∧ G.Adj b' s₀ := by
    intro s₁ s₂ s₀ hs₁ hs₂ hs₀
    have hbs1 : G.Adj b s₁ := (S3_complete_T3_union_W3 hG hr_adj (j + 1) hs₁ (.inr hb)).symm
    have hb's2 : G.Adj b' s₂ := (S3_complete_T3_union_W3 hG hr_adj (j + 2) hs₂ (.inr hb')).symm
    have hor : G.Adj s₁ b' ∨ G.Adj s₂ b := by
      by_contra! hna
      exact hG.not_twoK2 (v₀ := b) (v₁ := s₁) (v₂ := b') (v₃ := s₂) hbs1 hb's2
        hnbb' (fun h ↦ hna.2 h.symm) hna.1 (hs_nadj hs₁ hs₂)
    rcases hor with hs1b' | hs2b
    · have hs0b' : G.Adj s₀ b' := by
        by_contra hna
        exact hG.not_k3PlusP1 (v₀ := b') (v₁ := s₁) (v₂ := r (j + 1)) (v₃ := s₀)
          hs1b'.symm (W3_adj_of_ne hb' (fin3_add1_ne_add2 j)) (S3_adj_self hs₁)
          (fun h ↦ hna h.symm) (hs_nadj hs₁ hs₀)
          (fun h ↦ S3_nadj_of_ne hs₀ (fin3_ne_add_one j).symm h.symm)
      have hs0b : G.Adj s₀ b := by
        by_contra hna
        exact hG.not_twoK2 (v₀ := s₀) (v₁ := b') (v₂ := b) (v₃ := r (j + 2))
          hs0b' (W3_adj_of_ne hb (fin3_add1_ne_add2 j).symm)
          hna (S3_nadj_of_ne hs₀ (fin3_ne_add_two j).symm)
          (fun h ↦ hnbb' h.symm) (W3_nadj_self hb')
      have hs2b : G.Adj s₂ b := by
        by_contra hna
        exact hG.not_k3PlusP1 (v₀ := s₀) (v₁ := b) (v₂ := r j) (v₃ := s₂)
          hs0b (S3_adj_self hs₀) (W3_adj_of_ne hb (fin3_ne_add_one j))
          (hs_nadj hs₀ hs₂) (fun h ↦ hna h.symm)
          (fun h ↦ S3_nadj_of_ne hs₂ (fin3_ne_add_two j) h.symm)
      exact ⟨hbs1, hs1b'.symm, hs2b.symm, hb's2, hs0b.symm, hs0b'.symm⟩
    · have hs0b : G.Adj s₀ b := by
        by_contra hna
        exact hG.not_k3PlusP1 (v₀ := b) (v₁ := s₂) (v₂ := r (j + 2)) (v₃ := s₀)
          hs2b.symm (W3_adj_of_ne hb (fin3_add1_ne_add2 j).symm) (S3_adj_self hs₂)
          (fun h ↦ hna h.symm) (hs_nadj hs₂ hs₀)
          (fun h ↦ S3_nadj_of_ne hs₀ (fin3_ne_add_two j).symm h.symm)
      have hs0b' : G.Adj s₀ b' := by
        by_contra hna
        exact hG.not_twoK2 (v₀ := s₀) (v₁ := b) (v₂ := b') (v₃ := r (j + 1))
          hs0b (W3_adj_of_ne hb' (fin3_add1_ne_add2 j))
          hna (S3_nadj_of_ne hs₀ (fin3_ne_add_one j).symm)
          hnbb' (W3_nadj_self hb)
      have hs1b' : G.Adj s₁ b' := by
        by_contra hna
        exact hG.not_k3PlusP1 (v₀ := s₀) (v₁ := b') (v₂ := r j) (v₃ := s₁)
          hs0b' (S3_adj_self hs₀) (W3_adj_of_ne hb' (fin3_ne_add_two j))
          (hs_nadj hs₀ hs₁) (fun h ↦ hna h.symm)
          (fun h ↦ S3_nadj_of_ne hs₁ (fin3_ne_add_one j) h.symm)
      exact ⟨hbs1, hs1b'.symm, hs2b.symm, hb's2, hs0b.symm, hs0b'.symm⟩
  obtain ⟨s₁₀, hs₁₀⟩ := hs_ne (j + 1)
  obtain ⟨s₂₀, hs₂₀⟩ := hs_ne (j + 2)
  obtain ⟨s₀₀, hs₀₀⟩ := hs_ne j
  intro s hs
  obtain ⟨k, hsk⟩ := Set.mem_iUnion.mp hs
  rcases fin3_cases j k with rfl | rfl | rfl
  · have h := step hs₁₀ hs₂₀ hsk; exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
  · have h := step hsk hs₂₀ hs₀₀; exact ⟨h.1, h.2.1⟩
  · have h := step hs₁₀ hsk hs₀₀; exact ⟨h.2.2.1, h.2.2.2.1⟩

private lemma rTW_isIndepSet {P : C5Blowup G} (hG : IsReducedP5KiteFree G)
    (hK6 : G.CliqueFree 6) {r : Fin 3 → V} (hrD : ∀ j : Fin 3, r j ∈ P.D)
    (hr_adj : ∀ {j k : Fin 3}, j ≠ k → G.Adj (r j) (r k))
    (j : Fin 3) {S : Set V} (hS_sub : S ⊆ W3 P r j) (hS_ind : G.IsIndepSet S) :
    G.IsIndepSet ({r j} ∪ T3 P r j ∪ S) := by
  rintro x ((rfl | hxT) | hxS) y ((hyR | hyT) | hyS) hne hadj
  · exact hne hyR.symm
  · exact T3_nadj_self hyT hadj.symm
  · exact W3_nadj_self (hS_sub hyS) hadj.symm
  · rw [Set.mem_singleton_iff] at hyR; subst hyR; exact T3_nadj_self hxT hadj
  · exact T3_isIndepSet hG hK6 hrD hr_adj j hxT hyT hne hadj
  · exact T3_anticomplete_W3 hG hK6 hrD hr_adj j hxT (hS_sub hyS) hadj
  · rw [Set.mem_singleton_iff] at hyR; subst hyR; exact W3_nadj_self (hS_sub hxS) hadj
  · exact T3_anticomplete_W3 hG hK6 hrD hr_adj j hyT (hS_sub hxS) hadj.symm
  · exact hS_ind hxS hyS hne hadj

private lemma colorable_seven_of_case3_empty {P : C5Blowup G} (hG : IsReducedP5KiteFree G)
    (hK6 : G.CliqueFree 6) {r : Fin 3 → V} (hrD : ∀ j : Fin 3, r j ∈ P.D)
    (hr_adj : ∀ {j k : Fin 3}, j ≠ k → G.Adj (r j) (r k))
    (hD_cov : ∀ u ∈ P.D, u ∈ Set.range r ∨
      (∃ j : Fin 3, u ∈ S3 P r j) ∨ (∃ j : Fin 3, u ∈ T3 P r j))
    (hB_cov : ∀ b ∈ P.BSet, ∃ j : Fin 3, b ∈ W3 P r j)
    (j₀ : Fin 3) (hS0 : S3 P r j₀ = ∅) : G.Colorable 7 := by
  obtain ⟨i₀, hi₀⟩ := W3_inter_B_empty hG hrD (j₀ + 1)
  let H1 : Set V := P.D ∪ (W3 P r (j₀ + 1) ∩ (P.B (i₀ + 1) ∪ P.B (i₀ - 1))) ∪
    (W3 P r (j₀ + 2) ∩ P.B i₀) ∪ W3 P r j₀
  let X1 : Set V := insert (r j₀)
    (T3 P r j₀ ∪ W3 P r j₀ ∪ S3 P r (j₀ + 1) ∪ S3 P r (j₀ + 2))
  let X2 : Set V := {r (j₀ + 1)} ∪ T3 P r (j₀ + 1) ∪
    (W3 P r (j₀ + 1) ∩ (P.B (i₀ + 1) ∪ P.B (i₀ - 1)))
  let X3 : Set V := {r (j₀ + 2)} ∪ T3 P r (j₀ + 2) ∪ (W3 P r (j₀ + 2) ∩ P.B i₀)
  have hX1_sub : X1 ⊆ insert (r j₀) (nonNeighborSet G (r j₀)) := by
    rintro u (rfl | (((huT | huW) | huS1) | huS2))
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨fun h ↦ huT.1.2 ⟨j₀, h.symm⟩, fun h ↦ T3_nadj_self huT h.symm⟩
    · obtain ⟨i, hbi⟩ := Set.mem_iUnion.mp huW.1
      exact Set.mem_insert_of_mem _ ⟨fun h ↦ Set.disjoint_left.mp (P.B_disj_D i) hbi (h ▸ hrD j₀),
        fun h ↦ W3_nadj_self huW h.symm⟩
    · exact Set.mem_insert_of_mem _ ⟨fun h ↦ huS1.1.2 ⟨j₀, h.symm⟩,
        fun h ↦ S3_nadj_of_ne huS1 (fin3_ne_add_one j₀) h.symm⟩
    · exact Set.mem_insert_of_mem _ ⟨fun h ↦ huS2.1.2 ⟨j₀, h.symm⟩,
        fun h ↦ S3_nadj_of_ne huS2 (fin3_ne_add_two j₀) h.symm⟩
  have hX1_col : (G.induce X1).Colorable 2 :=
    (colorable_two_induce_insert_nonNeighborSet hG (r j₀)).induce_mono hX1_sub
  have hX2_ind : G.IsIndepSet X2 := by
    have hsub : W3 P r (j₀ + 1) ∩ (P.B (i₀ + 1) ∪ P.B (i₀ - 1)) ⊆
        W3 P r (j₀ + 1) ∩ (P.B (i₀ - 1) ∪ P.B ((i₀ - 1) + 2)) := fun x ⟨hxW, hxB⟩ ↦
      ⟨hxW, hxB.elim (fun h ↦ .inr (by rwa [show (i₀ - 1) + 2 = i₀ + 1 by fin_cases i₀ <;> decide]))
        .inl⟩
    exact rTW_isIndepSet hG hK6 hrD hr_adj (j₀ + 1) Set.inter_subset_left
      ((W3_inter_B_union_isIndepSet hG hrD (j₀ + 1) (i₀ - 1)).mono hsub)
  have hX3_ind : G.IsIndepSet X3 :=
    rTW_isIndepSet hG hK6 hrD hr_adj (j₀ + 2) Set.inter_subset_left
      ((P.B_isIndepSet hG i₀).mono Set.inter_subset_right)
  have hX2_col : (G.induce X2).Colorable 1 := colorable_one_induce_of_isIndepSet hX2_ind
  have hX3_col : (G.induce X3).Colorable 1 := colorable_one_induce_of_isIndepSet hX3_ind
  have hX23_col : (G.induce (X2 ∪ X3)).Colorable 2 :=
    colorable_induce_of_subset_union (fun _ h ↦ h) hX2_col hX3_col
  have hH1_cov : H1 ⊆ X1 ∪ (X2 ∪ X3) := by
    rintro u (((huD | huW1) | huW2) | huW0)
    · rcases hD_cov u huD with ⟨k, rfl⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
      · rcases fin3_cases j₀ k with rfl | rfl | rfl
        · exact .inl (Set.mem_insert _ _)
        · exact .inr (.inl (.inl (.inl rfl)))
        · exact .inr (.inr (.inl (.inl rfl)))
      · rcases fin3_cases j₀ k with rfl | rfl | rfl
        · rw [hS0] at hk; exact hk.elim
        · exact .inl (Set.mem_insert_of_mem _ (.inl (.inr hk)))
        · exact .inl (Set.mem_insert_of_mem _ (.inr hk))
      · rcases fin3_cases j₀ k with rfl | rfl | rfl
        · exact .inl (Set.mem_insert_of_mem _ (.inl (.inl (.inl hk))))
        · exact .inr (.inl (.inl (.inr hk)))
        · exact .inr (.inr (.inl (.inr hk)))
    · exact .inr (.inl (.inr huW1))
    · exact .inr (.inr (.inr huW2))
    · exact .inl (Set.mem_insert_of_mem _ (.inl (.inl (.inr huW0))))
  have hH1_col : (G.induce H1).Colorable 4 :=
    colorable_induce_of_subset_union hH1_cov hX1_col hX23_col
  have hH2_sub : H1ᶜ ⊆ P.ASet ∪ P.BSet := fun u hu ↦ by
    rcases P.part_mem hG u with huA | huB | huD
    · exact .inl huA
    · exact .inr huB
    · exact absurd (.inl (.inl (.inl huD))) hu
  have hdisj : Disjoint H1ᶜ (P.B ((i₀ - 1) + 1)) := by
    rw [show (i₀ - 1) + 1 = i₀ by abel]
    refine Set.disjoint_left.mpr fun b hbH2 hbBi0 ↦ ?_
    obtain ⟨k, hk⟩ := hB_cov b (Set.mem_iUnion.mpr ⟨i₀, hbBi0⟩)
    rcases fin3_cases j₀ k with rfl | rfl | rfl
    · exact hbH2 (.inr hk)
    · exact (Set.eq_empty_iff_forall_notMem.mp hi₀ b ⟨hk, hbBi0⟩).elim
    · exact hbH2 (.inl (.inr ⟨hk, hbBi0⟩))
  have hanti : IsAntiCompleteBetween G (H1ᶜ ∩ P.B (i₀ - 1)) (H1ᶜ ∩ P.B ((i₀ - 1) + 2)) := by
    intro b ⟨hbH2, hbB1⟩ b' ⟨hb'H2, hb'B2⟩
    have hbW2 : b ∈ W3 P r (j₀ + 2) := by
      obtain ⟨k, hk⟩ := hB_cov b (Set.mem_iUnion.mpr ⟨i₀ - 1, hbB1⟩)
      rcases fin3_cases j₀ k with rfl | rfl | rfl
      · exact absurd (.inr hk) hbH2
      · exact absurd (.inl (.inl (.inr ⟨hk, .inr hbB1⟩))) hbH2
      · exact hk
    have hb'W2 : b' ∈ W3 P r (j₀ + 2) := by
      have hb'p1 : b' ∈ P.B (i₀ + 1) := by
        rwa [show (i₀ - 1) + 2 = i₀ + 1 by fin_cases i₀ <;> decide] at hb'B2
      obtain ⟨k, hk⟩ := hB_cov b' (Set.mem_iUnion.mpr ⟨i₀ + 1, hb'p1⟩)
      rcases fin3_cases j₀ k with rfl | rfl | rfl
      · exact absurd (.inr hk) hb'H2
      · exact absurd (.inl (.inl (.inr ⟨hk, .inl hb'p1⟩))) hb'H2
      · exact hk
    exact W3_inter_B_anticomplete hG hrD (j₀ + 2) (i₀ - 1) ⟨hbW2, hbB1⟩ ⟨hb'W2, hb'B2⟩
  have hH2_col : (G.induce H1ᶜ).Colorable 3 :=
    (P.colorable_three_or_four_of_sub_AB hG hH2_sub (i₀ - 1) hanti).2 hdisj
  exact colorable_add_induce_compl H1 hH1_col hH2_col

private lemma colorable_seven_of_case3_sub {P : C5Blowup G} (hG : IsReducedP5KiteFree G)
    (hK6 : G.CliqueFree 6) {r : Fin 3 → V} (hrD : ∀ j : Fin 3, r j ∈ P.D)
    (hr_adj : ∀ {j k : Fin 3}, j ≠ k → G.Adj (r j) (r k))
    (hD_cov : ∀ u ∈ P.D, u ∈ Set.range r ∨
      (∃ j : Fin 3, u ∈ S3 P r j) ∨ (∃ j : Fin 3, u ∈ T3 P r j))
    (hB_cov : ∀ b ∈ P.BSet, ∃ j : Fin 3, b ∈ W3 P r j)
    (hs_ind : G.IsIndepSet (⋃ j : Fin 3, S3 P r j))
    (i₀ : Fin 5) (j₀ : Fin 3) (hsub : P.B i₀ ⊆ W3 P r j₀) : G.Colorable 7 := by
  let H1 : Set V := P.D ∪ ((W3 P r (j₀ + 1) ∪ W3 P r (j₀ + 2)) ∩
    (P.B (i₀ + 1) ∪ P.B (i₀ - 1))) ∪ P.B i₀
  let Y0 : Set V := {r (j₀ + 1)} ∪ T3 P r (j₀ + 1) ∪
    (W3 P r (j₀ + 1) ∩ (P.B (i₀ + 1) ∪ P.B (i₀ - 1)))
  let Y1 : Set V := {r (j₀ + 2)} ∪ T3 P r (j₀ + 2) ∪
    (W3 P r (j₀ + 2) ∩ (P.B (i₀ + 1) ∪ P.B (i₀ - 1)))
  let Y2 : Set V := {r j₀} ∪ T3 P r j₀ ∪ P.B i₀
  let Y3 : Set V := ⋃ j : Fin 3, S3 P r j
  have hY0 : G.IsIndepSet Y0 := by
    have hsub1 : W3 P r (j₀ + 1) ∩ (P.B (i₀ + 1) ∪ P.B (i₀ - 1)) ⊆
        W3 P r (j₀ + 1) ∩ (P.B (i₀ - 1) ∪ P.B ((i₀ - 1) + 2)) := fun x ⟨hxW, hxB⟩ ↦
      ⟨hxW, hxB.elim (fun h ↦ .inr (by rwa [show (i₀ - 1) + 2 = i₀ + 1 by fin_cases i₀ <;> decide]))
        .inl⟩
    exact rTW_isIndepSet hG hK6 hrD hr_adj (j₀ + 1) Set.inter_subset_left
      ((W3_inter_B_union_isIndepSet hG hrD (j₀ + 1) (i₀ - 1)).mono hsub1)
  have hY1 : G.IsIndepSet Y1 := by
    have hsub2 : W3 P r (j₀ + 2) ∩ (P.B (i₀ + 1) ∪ P.B (i₀ - 1)) ⊆
        W3 P r (j₀ + 2) ∩ (P.B (i₀ - 1) ∪ P.B ((i₀ - 1) + 2)) := fun x ⟨hxW, hxB⟩ ↦
      ⟨hxW, hxB.elim (fun h ↦ .inr (by rwa [show (i₀ - 1) + 2 = i₀ + 1 by fin_cases i₀ <;> decide]))
        .inl⟩
    exact rTW_isIndepSet hG hK6 hrD hr_adj (j₀ + 2) Set.inter_subset_left
      ((W3_inter_B_union_isIndepSet hG hrD (j₀ + 2) (i₀ - 1)).mono hsub2)
  have hY2 : G.IsIndepSet Y2 := rTW_isIndepSet hG hK6 hrD hr_adj j₀ hsub (P.B_isIndepSet hG i₀)
  have hH1_cov : ∀ u ∈ H1, ∃ c : Fin 4, u ∈ ![Y0, Y1, Y2, Y3] c := by
    rintro u ((huD | ⟨huW1 | huW2, huB⟩) | huBi0)
    · rcases hD_cov u huD with ⟨k, rfl⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
      · rcases fin3_cases j₀ k with rfl | rfl | rfl
        · exact ⟨2, .inl (.inl rfl)⟩
        · exact ⟨0, .inl (.inl rfl)⟩
        · exact ⟨1, .inl (.inl rfl)⟩
      · exact ⟨3, Set.mem_iUnion.mpr ⟨k, hk⟩⟩
      · rcases fin3_cases j₀ k with rfl | rfl | rfl
        · exact ⟨2, .inl (.inr hk)⟩
        · exact ⟨0, .inl (.inr hk)⟩
        · exact ⟨1, .inl (.inr hk)⟩
    · exact ⟨0, .inr ⟨huW1, huB⟩⟩
    · exact ⟨1, .inr ⟨huW2, huB⟩⟩
    · exact ⟨2, .inr huBi0⟩
  have hH1_col : (G.induce H1).Colorable 4 :=
    colorable_induce_of_fin_partition ![Y0, Y1, Y2, Y3] hH1_cov fun c ↦ by
      fin_cases c <;> assumption
  have hH2_sub : H1ᶜ ⊆ P.ASet ∪ P.BSet := fun u hu ↦ by
    rcases P.part_mem hG u with huA | huB | huD
    · exact .inl huA
    · exact .inr huB
    · exact absurd (.inl (.inl huD)) hu
  have hdisj : Disjoint H1ᶜ (P.B ((i₀ - 1) + 1)) := by
    rw [show (i₀ - 1) + 1 = i₀ by abel]
    exact Set.disjoint_left.mpr fun _ hbH2 hbBi0 ↦ hbH2 (.inr hbBi0)
  have hanti : IsAntiCompleteBetween G (H1ᶜ ∩ P.B (i₀ - 1)) (H1ᶜ ∩ P.B ((i₀ - 1) + 2)) := by
    intro b ⟨hbH2, hbB1⟩ b' ⟨hb'H2, hb'B2⟩
    have hbW0 : b ∈ W3 P r j₀ := by
      obtain ⟨k, hk⟩ := hB_cov b (Set.mem_iUnion.mpr ⟨i₀ - 1, hbB1⟩)
      rcases fin3_cases j₀ k with rfl | rfl | rfl
      · exact hk
      · exact absurd (.inl (.inr ⟨.inl hk, .inr hbB1⟩)) hbH2
      · exact absurd (.inl (.inr ⟨.inr hk, .inr hbB1⟩)) hbH2
    have hb'W0 : b' ∈ W3 P r j₀ := by
      have hb'p1 : b' ∈ P.B (i₀ + 1) := by
        rwa [show (i₀ - 1) + 2 = i₀ + 1 by fin_cases i₀ <;> decide] at hb'B2
      obtain ⟨k, hk⟩ := hB_cov b' (Set.mem_iUnion.mpr ⟨i₀ + 1, hb'p1⟩)
      rcases fin3_cases j₀ k with rfl | rfl | rfl
      · exact hk
      · exact absurd (.inl (.inr ⟨.inl hk, .inl hb'p1⟩)) hb'H2
      · exact absurd (.inl (.inr ⟨.inr hk, .inl hb'p1⟩)) hb'H2
    exact W3_inter_B_anticomplete hG hrD j₀ (i₀ - 1) ⟨hbW0, hbB1⟩ ⟨hb'W0, hb'B2⟩
  have hH2_col : (G.induce H1ᶜ).Colorable 3 :=
    (P.colorable_three_or_four_of_sub_AB hG hH2_sub (i₀ - 1) hanti).2 hdisj
  exact colorable_add_induce_compl H1 hH1_col hH2_col

private lemma colorable_seven_of_case3_not_sub {P : C5Blowup G} (hG : IsReducedP5KiteFree G)
    (hK6 : G.CliqueFree 6) {r : Fin 3 → V} (hrD : ∀ j : Fin 3, r j ∈ P.D)
    (hr_adj : ∀ {j k : Fin 3}, j ≠ k → G.Adj (r j) (r k))
    (hD_cov : ∀ u ∈ P.D, u ∈ Set.range r ∨
      (∃ j : Fin 3, u ∈ S3 P r j) ∨ (∃ j : Fin 3, u ∈ T3 P r j))
    (hB_cov : ∀ b ∈ P.BSet, ∃ j : Fin 3, b ∈ W3 P r j)
    (hs_ne : ∀ j : Fin 3, (S3 P r j).Nonempty)
    (hs_ind : G.IsIndepSet (⋃ j : Fin 3, S3 P r j))
    (hnotsub : ∀ i : Fin 5, ∀ j : Fin 3, ¬ (P.B i ⊆ W3 P r j)) : G.Colorable 7 := by
  have hBS_comp : ∀ b ∈ P.BSet, ∀ s ∈ ⋃ j : Fin 3, S3 P r j, G.Adj b s := by
    intro b hbB s hs
    obtain ⟨i, hbi⟩ := Set.mem_iUnion.mp hbB
    obtain ⟨j, hbj⟩ := hB_cov b hbB
    have hnot : ¬ (P.B i ⊆ W3 P r j) := hnotsub i j
    rw [Set.not_subset] at hnot
    obtain ⟨b', hb'i, hb'nj⟩ := hnot
    obtain ⟨k, hb'k⟩ := hB_cov b' (Set.mem_iUnion.mpr ⟨i, hb'i⟩)
    have hjk : j ≠ k := fun h ↦ hb'nj (h ▸ hb'k)
    have hne_bb' : b ≠ b' := fun h ↦ hb'nj (h ▸ hbj)
    have hnbb' : ¬ G.Adj b b' := P.B_isIndepSet hG i hbi hb'i hne_bb'
    obtain ⟨m, _, _, hmk | hmk⟩ := third_fin3 hjk
    · exact (W3_nadj_complete_S3 hG hr_adj hs_ne hs_ind m (hmk.1 ▸ hbj) (hmk.2 ▸ hb'k)
        hnbb' s hs).1
    · exact (W3_nadj_complete_S3 hG hr_adj hs_ne hs_ind m (hmk.2 ▸ hb'k) (hmk.1 ▸ hbj)
        (fun h ↦ hnbb' h.symm) s hs).2
  have hW_ind : ∀ j : Fin 3, G.IsIndepSet (W3 P r j) := by
    intro j b hb b' hb' _ hbb'
    obtain ⟨s, hs⟩ := hs_ne (j + 1)
    have hsU : s ∈ ⋃ k : Fin 3, S3 P r k := Set.mem_iUnion.mpr ⟨j + 1, hs⟩
    exact hG.not_k3PlusP1 hbb' (hBS_comp b hb.1 s hsU) (hBS_comp b' hb'.1 s hsU)
      (W3_nadj_self hb) (W3_nadj_self hb') (S3_nadj_of_ne hs (fin3_ne_add_one j))
  let H1 : Set V := P.D ∪ P.BSet
  have hH1_cov : ∀ u ∈ H1,
      ∃ c : Fin 4, u ∈ ![{r 0} ∪ T3 P r 0 ∪ W3 P r 0, {r 1} ∪ T3 P r 1 ∪ W3 P r 1,
        {r 2} ∪ T3 P r 2 ∪ W3 P r 2, ⋃ j : Fin 3, S3 P r j] c := by
    rintro u (huD | huB)
    · rcases hD_cov u huD with ⟨k, rfl⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
      · fin_cases k
        · exact ⟨0, .inl (.inl rfl)⟩
        · exact ⟨1, .inl (.inl rfl)⟩
        · exact ⟨2, .inl (.inl rfl)⟩
      · exact ⟨3, Set.mem_iUnion.mpr ⟨k, hk⟩⟩
      · fin_cases k
        · exact ⟨0, .inl (.inr hk)⟩
        · exact ⟨1, .inl (.inr hk)⟩
        · exact ⟨2, .inl (.inr hk)⟩
    · obtain ⟨k, hk⟩ := hB_cov u huB
      fin_cases k
      · exact ⟨0, .inr hk⟩
      · exact ⟨1, .inr hk⟩
      · exact ⟨2, .inr hk⟩
  have hH1_col : (G.induce H1).Colorable 4 :=
    colorable_induce_of_fin_partition
      ![{r 0} ∪ T3 P r 0 ∪ W3 P r 0, {r 1} ∪ T3 P r 1 ∪ W3 P r 1,
        {r 2} ∪ T3 P r 2 ∪ W3 P r 2, ⋃ j : Fin 3, S3 P r j]
      hH1_cov fun c ↦ by
        fin_cases c
        · exact rTW_isIndepSet hG hK6 hrD hr_adj 0 Set.Subset.rfl (hW_ind 0)
        · exact rTW_isIndepSet hG hK6 hrD hr_adj 1 Set.Subset.rfl (hW_ind 1)
        · exact rTW_isIndepSet hG hK6 hrD hr_adj 2 Set.Subset.rfl (hW_ind 2)
        · exact hs_ind
  have hH2_sub : H1ᶜ ⊆ P.ASet ∪ P.BSet := fun u hu ↦ by
    rcases P.part_mem hG u with huA | huB | huD
    · exact .inl huA
    · exact absurd (.inr huB) hu
    · exact absurd (.inl huD) hu
  have hH2_disj : ∀ i : Fin 5, Disjoint H1ᶜ (P.B i) := fun i ↦
    Set.disjoint_left.mpr fun _ hu huB ↦ hu (.inr (Set.mem_iUnion.mpr ⟨i, huB⟩))
  have hH2_anti : IsAntiCompleteBetween G (H1ᶜ ∩ P.B 0) (H1ᶜ ∩ P.B (0 + 2)) := by
    intro b ⟨hb, hb0⟩
    exact absurd (.inr (Set.mem_iUnion.mpr ⟨0, hb0⟩)) hb
  have hH2_col : (G.induce H1ᶜ).Colorable 3 :=
    (P.colorable_three_or_four_of_sub_AB hG hH2_sub 0 hH2_anti).2 (hH2_disj 1)
  exact colorable_add_induce_compl H1 hH1_col hH2_col

/-- **Case 3 of Lemma `\label{thm:ghasc5}`**: if `G` is
`(2K_2, K_3 + K_1, C_5 + K_1, K_6)`-free, `P : C5Blowup G`, and `G[P.D]` is
`(C_5, \overline{C_6})`-free, then `G` is `7`-colorable. -/
theorem colorable_seven_of_case3 {P : C5Blowup G} (hG : IsReducedP5KiteFree G)
    (hK6 : G.CliqueFree 6)
    (hDC5free : (G.induce P.D).IsInducedSubgraphFree (cycleGraph 5))
    (hDC6barFree : (G.induce P.D).IsInducedSubgraphFree (cycleGraph 6)ᶜ) :
    G.Colorable 7 := by
  classical
  by_cases hDK3 : (G.induce P.D).CliqueFree 3
  · have hD_2col : (G.induce P.D).Colorable 2 :=
      isBipartite_of_twoK2_free_of_cliqueFree_three_of_c5_free
        (hG.twoK2.induce P.D) hDK3 hDC5free
    have hAB_5col : (G.induce (P.ASet ∪ P.BSet)).Colorable 5 := by
      refine colorable_induce_of_fin_partition (fun i : Fin 5 ↦ P.A (i + 1) ∪ P.B i)
        (fun u hu ↦ ?_) (fun i ↦ ?_)
      · rcases hu with huA | huB
        · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp huA
          exact ⟨j - 1, .inl (by rwa [sub_add_cancel])⟩
        · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp huB
          exact ⟨j, .inr hj⟩
      · exact (P.A_union_B_isIndepSet hG i).mono
          (Set.union_subset (Set.subset_union_right.trans Set.subset_union_left)
            Set.subset_union_right)
    refine colorable_of_union_induce (fun u ↦ ?_) hAB_5col hD_2col
    rcases P.part_mem hG u with huA | huB | huD
    · exact .inl (.inl huA)
    · exact .inl (.inr huB)
    · exact .inr huD
  · rw [CliqueFree] at hDK3
    push Not at hDK3
    obtain ⟨s, hs⟩ := hDK3
    rcases Finset.card_eq_three.mp hs.2 with ⟨x₀, x₁, x₂, h01, h02, h12, hs_eq⟩
    have hx_adj : ∀ a b : ↑P.D, a ∈ s → b ∈ s → a ≠ b → G.Adj a.1 b.1 :=
      fun a b ha hb hab ↦ hs.1 ha hb hab
    have m0 : x₀ ∈ s := by simp [hs_eq]
    have m1 : x₁ ∈ s := by simp [hs_eq]
    have m2 : x₂ ∈ s := by simp [hs_eq]
    let r : Fin 3 → V := ![x₀.1, x₁.1, x₂.1]
    have hrD : ∀ j : Fin 3, r j ∈ P.D := fun j ↦ by
      fin_cases j <;> simp [r, x₀.2, x₁.2, x₂.2]
    have hr_adj : ∀ {j k : Fin 3}, j ≠ k → G.Adj (r j) (r k) := fun {j k} hjk ↦ by
      fin_cases j <;> fin_cases k
      · exact absurd rfl hjk
      · exact hx_adj _ _ m0 m1 h01
      · exact hx_adj _ _ m0 m2 h02
      · exact (hx_adj _ _ m0 m1 h01).symm
      · exact absurd rfl hjk
      · exact hx_adj _ _ m1 m2 h12
      · exact (hx_adj _ _ m0 m2 h02).symm
      · exact (hx_adj _ _ m1 m2 h12).symm
      · exact absurd rfl hjk
    have hD_cov : ∀ u ∈ P.D, u ∈ Set.range r ∨
        (∃ j : Fin 3, u ∈ S3 P r j) ∨ (∃ j : Fin 3, u ∈ T3 P r j) := fun u huD ↦ by
      by_cases hur : u ∈ Set.range r
      · exact .inl hur
      · exact .inr (mem_S3_or_T3_of_D_sdiff_range hG hK6 hrD hr_adj ⟨huD, hur⟩)
    have hB_cov : ∀ b ∈ P.BSet, ∃ j : Fin 3, b ∈ W3 P r j := fun _ hbB ↦
      mem_W3_of_BSet hG hK6 hrD hr_adj hbB
    rcases exists_S3_empty_or_isIndepSet hG hDC5free hDC6barFree hrD hr_adj with
        ⟨j₀, hS0⟩ | hs_ind
    · exact colorable_seven_of_case3_empty hG hK6 hrD hr_adj hD_cov hB_cov j₀ hS0
    · by_cases hemp : ∃ j : Fin 3, S3 P r j = ∅
      · obtain ⟨j₀, hS0⟩ := hemp
        exact colorable_seven_of_case3_empty hG hK6 hrD hr_adj hD_cov hB_cov j₀ hS0
      · push Not at hemp
        have hs_ne : ∀ j : Fin 3, (S3 P r j).Nonempty := hemp
        by_cases hsub : ∃ (i : Fin 5) (j : Fin 3), P.B i ⊆ W3 P r j
        · obtain ⟨i₀, j₀, hij⟩ := hsub
          exact colorable_seven_of_case3_sub hG hK6 hrD hr_adj hD_cov hB_cov hs_ind i₀ j₀ hij
        · push Not at hsub
          exact colorable_seven_of_case3_not_sub hG hK6 hrD hr_adj hD_cov hB_cov hs_ne
            hs_ind hsub

end Case3

end C5Blowup

section HasC5

variable {V : Type*} {G : SimpleGraph V}

/-- **Lemma**: every finite `(2K_2, K_3 + K_1, C_5 + K_1, K_6)`-free graph
that contains an induced `C_5` is `7`-colorable. -/
theorem colorable_seven_of_ghasc5 [Finite V]
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph)
    (hC5K1 : G.IsInducedSubgraphFree c5PlusK1Graph) (hK6 : G.CliqueFree 6)
    (hC5 : Nonempty (cycleGraph 5 ↪g G)) : G.Colorable 7 := by
  have hG : IsReducedP5KiteFree G := (isReducedP5KiteFree_iff G).mpr ⟨h2K2, hK3P1, hC5K1⟩
  obtain ⟨f⟩ := hC5
  obtain ⟨P⟩ := C5Blowup.exists_maximal_c5Blowup f
  by_cases hD : P.D = ∅
  · exact P.colorable_seven_of_D_empty hG hD
  · by_cases hBanti : ∃ i : Fin 5, IsAntiCompleteBetween G (P.B i) (P.B (i + 2))
    · obtain ⟨i, hi⟩ := hBanti
      exact P.colorable_seven_of_B_anticomplete hG hK6 hi
    · push Not at hBanti
      by_cases hDC5 : Nonempty (cycleGraph 5 ↪g G.induce P.D)
      · exact P.colorable_seven_of_case1 hG hK6 hBanti hDC5
      · have hDC5free : (G.induce P.D).IsInducedSubgraphFree (cycleGraph 5) :=
          (isInducedSubgraphFree_iff _ _).mpr (not_nonempty_iff.mp hDC5)
        by_cases hDC6bar : Nonempty ((cycleGraph 6)ᶜ ↪g G.induce P.D)
        · exact P.colorable_seven_of_case2 hG hK6 hBanti hDC5free hDC6bar
        · have hDC6barFree : (G.induce P.D).IsInducedSubgraphFree (cycleGraph 6)ᶜ :=
            (isInducedSubgraphFree_iff _ _).mpr (not_nonempty_iff.mp hDC6bar)
          exact P.colorable_seven_of_case3 hG hK6 hDC5free hDC6barFree

/-- Convenience wrapper for `\label{thm:ghasc5}` taking `IsReducedP5KiteFree G`. -/
theorem colorable_seven_of_isReducedP5KiteFree_of_cliqueFree_six_of_hasC5 [Finite V]
    (hG : IsReducedP5KiteFree G) (hK6 : G.CliqueFree 6)
    (hC5 : Nonempty (cycleGraph 5 ↪g G)) : G.Colorable 7 :=
  colorable_seven_of_ghasc5 hG.twoK2 hG.k3PlusP1 hG.c5PlusK1 hK6 hC5

end HasC5

end Papers.arxiv_2204_08631
