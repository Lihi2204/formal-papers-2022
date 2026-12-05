module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Reza Daneshpajouh, "On the number of
   star-shaped classes in optimal colorings of Kneser graphs", arXiv:2201.05605 (v2),
   https://arxiv.org/abs/2201.05605. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Kneser

import PaperLib.Combinatorics.SimpleGraph.Schrijver.Chromatic
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Remark Coloring: Optimal `KG(n, 2)` Coloring Without Colorful Cycles or `K_{k,l,m}`

This module formalizes the sharpness remark at the end of Section 2 of
*On the number of star-shaped classes in optimal colorings of Kneser graphs*
(`main.tex`), establishing:

1. **Chromatic number of `KG(Fin n, 2)` (`SimpleGraph.chromaticNumber_kneserGraph_fin_two`)**:
   for every `3 ≤ n`, `(kneserGraph (Fin n) 2).chromaticNumber = (n - 2 : ℕ)` (handling `n = 3`
   as the edgeless case alongside Lovász's theorem for `n ≥ 4`).
2. **Remark edge and vertex colorings (`SimpleGraph.remarkEdgeColor`,
   `SimpleGraph.remarkColoring`)**: the explicit `(n - 2)`-coloring of `⊤ : SimpleGraph (Fin n)`
   edges and `kneserGraph (Fin n) 2` vertices, together with definitional expansions,
   `@[simp, grind =]` evaluation lemmas, branch evaluations, surjectivity, and optimality
   (`SimpleGraph.remarkColoring_colorClasses_encard`).
3. **Absence of colorful cycles (`SimpleGraph.exists_ne_edges_remarkEdgeColor_eq_of_isCycle`,
   `SimpleGraph.not_nodup_map_remarkEdgeColor_of_isCycle`)**: every cycle in
   `⊤ : SimpleGraph (Fin n)` repeats a color under `remarkEdgeColor` (at the smallest vertex
   exceeding `2`, or at any two edges when all vertices are `< 3`).
4. **Sharpness for complete tripartite subgraphs
   (`SimpleGraph.not_injective_remarkColoring_completeTripartite`)**: no copy of `K_{k, l, m}`
   with `k, l, m ≥ 1` and `k + l + m = n - 2` in `kneserGraph (Fin n) 2` is colorful under
   `remarkColoring`, showing that `k + l + m = n - 3` cannot be relaxed to `n - 2`.

## Main declarations

- `Papers.arxiv_2201_05605.chromaticNumber_kneserGraph_fin_two`
- `Papers.arxiv_2201_05605.remarkEdgeColor`, `Papers.arxiv_2201_05605.remarkEdgeColor_def`,
  `Papers.arxiv_2201_05605.remarkEdgeColor_mk`,
  `Papers.arxiv_2201_05605.remarkEdgeColor_mk_of_lt_three`,
  `Papers.arxiv_2201_05605.remarkEdgeColor_mk_of_lt_three_of_three_le`,
  `Papers.arxiv_2201_05605.remarkEdgeColor_mk_of_three_le_of_lt_three`,
  `Papers.arxiv_2201_05605.remarkEdgeColor_mk_of_three_le_of_le`,
  `Papers.arxiv_2201_05605.remarkEdgeColor_mk_of_three_le`
- `Papers.arxiv_2201_05605.remarkColoring`, `Papers.arxiv_2201_05605.remarkColoring_def`,
  `Papers.arxiv_2201_05605.remarkColoring_apply_of_mem`,
  `Papers.arxiv_2201_05605.remarkColoring_apply_pair`,
  `Papers.arxiv_2201_05605.remarkColoring_apply_toFinset`,
  `Papers.arxiv_2201_05605.remarkColoring_surjective`,
  `Papers.arxiv_2201_05605.remarkColoring_colorClasses_encard`
- `Papers.arxiv_2201_05605.exists_ne_edges_remarkEdgeColor_eq_of_isCycle`,
  `Papers.arxiv_2201_05605.not_nodup_map_remarkEdgeColor_of_isCycle`
- `Papers.arxiv_2201_05605.not_injective_remarkColoring_completeTripartite`

## Source correspondence

- `main.tex` (Section 2, Remark, lines 256–268).
-/

@[expose] public section

namespace Papers.arxiv_2201_05605

open SimpleGraph

/-! ### 1. Chromatic Number of `KG(Fin n, 2)` -/

/-- For `3 ≤ n`, the chromatic number of `kneserGraph (Fin n) 2` equals `n - 2`. -/
theorem chromaticNumber_kneserGraph_fin_two {n : ℕ} (hn : 3 ≤ n) :
    (kneserGraph (Fin n) 2).chromaticNumber = (n - 2 : ℕ) := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · have hbot : kneserGraph (Fin 3) 2 = ⊥ :=
      kneserGraph_eq_bot_of_card_lt_two_mul (by decide)
    have hne : Nonempty {s : Finset (Fin 3) // s.card = 2} :=
      ⟨⟨{0, 1}, by decide⟩⟩
    rw [hbot, chromaticNumber_bot]
    norm_num
  · rw [chromaticNumber_kneserGraph_fin (by decide) (by omega)]
    congr 1
    omega

/-! ### 2. The Remark Edge Coloring and Optimal Vertex Coloring -/

/-- The symmetric edge coloring of `⊤ : SimpleGraph (Fin n)` (`3 ≤ n`) from the sharpness remark:
shifting 1-based vertices `{1, ..., n}` and colors `{3, ..., n}` to `Fin n` and `Fin (n - 2)`, an
unordered pair `s(x, y)` with `a = min x.1 y.1` and `b = max x.1 y.1` gets color `0` if `b < 3`,
`b - 2` if `a < 3 ≤ b`, and `a - 2` if `3 ≤ a`. -/
def remarkEdgeColor (n : ℕ) (hn : 3 ≤ n) : Sym2 (Fin n) → Fin (n - 2) :=
  Sym2.lift
    ⟨fun x y ↦
      if hb : max x.1 y.1 < 3 then ⟨0, by omega⟩
      else if ha : min x.1 y.1 < 3 then ⟨max x.1 y.1 - 2, by omega⟩
      else ⟨min x.1 y.1 - 2, by omega⟩,
     fun x y ↦ by simp only [min_comm, max_comm]⟩

/-- Definitional expansion of `SimpleGraph.remarkEdgeColor`. -/
theorem remarkEdgeColor_def (n : ℕ) (hn : 3 ≤ n) :
    remarkEdgeColor n hn =
      Sym2.lift
        ⟨fun x y ↦
          if hb : max x.1 y.1 < 3 then ⟨0, by omega⟩
          else if ha : min x.1 y.1 < 3 then ⟨max x.1 y.1 - 2, by omega⟩
          else ⟨min x.1 y.1 - 2, by omega⟩,
         fun x y ↦ by simp only [min_comm, max_comm]⟩ := rfl

/-- Evaluation of `SimpleGraph.remarkEdgeColor` on an unordered pair `s(x, y)`. -/
@[simp, grind =]
theorem remarkEdgeColor_mk (n : ℕ) (hn : 3 ≤ n) (x y : Fin n) :
    remarkEdgeColor n hn s(x, y) =
      if hb : max x.1 y.1 < 3 then ⟨0, by omega⟩
      else if ha : min x.1 y.1 < 3 then ⟨max x.1 y.1 - 2, by omega⟩
      else ⟨min x.1 y.1 - 2, by omega⟩ := rfl

/-- Evaluation of `remarkEdgeColor` when both endpoints lie below `3`. -/
theorem remarkEdgeColor_mk_of_lt_three {n : ℕ} (hn : 3 ≤ n) {x y : Fin n}
    (hx : x.1 < 3) (hy : y.1 < 3) :
    remarkEdgeColor n hn s(x, y) = ⟨0, by omega⟩ := by
  simp only [remarkEdgeColor_mk]
  have hmax : max x.1 y.1 < 3 := max_lt hx hy
  split_ifs
  exact rfl

/-- Evaluation of `remarkEdgeColor` when `x.1 < 3 ≤ y.1`. -/
theorem remarkEdgeColor_mk_of_lt_three_of_three_le {n : ℕ} (hn : 3 ≤ n) {x y : Fin n}
    (hx : x.1 < 3) (hy : 3 ≤ y.1) :
    remarkEdgeColor n hn s(x, y) = ⟨y.1 - 2, by omega⟩ := by
  simp only [remarkEdgeColor_mk]
  have hmax : max x.1 y.1 = y.1 := max_eq_right (by omega)
  have hmin : min x.1 y.1 = x.1 := min_eq_left (by omega)
  split_ifs <;> exact Fin.ext (by dsimp; omega)

/-- Evaluation of `remarkEdgeColor` when `y.1 < 3 ≤ x.1`. -/
theorem remarkEdgeColor_mk_of_three_le_of_lt_three {n : ℕ} (hn : 3 ≤ n) {x y : Fin n}
    (hx : 3 ≤ x.1) (hy : y.1 < 3) :
    remarkEdgeColor n hn s(x, y) = ⟨x.1 - 2, by omega⟩ := by
  rw [Sym2.eq_swap]
  exact remarkEdgeColor_mk_of_lt_three_of_three_le hn hy hx

/-- Evaluation of `remarkEdgeColor` when `3 ≤ x.1 ≤ y.1`. -/
theorem remarkEdgeColor_mk_of_three_le_of_le {n : ℕ} (hn : 3 ≤ n) {x y : Fin n}
    (hx : 3 ≤ x.1) (hxy : x.1 ≤ y.1) :
    remarkEdgeColor n hn s(x, y) = ⟨x.1 - 2, by omega⟩ := by
  simp only [remarkEdgeColor_mk]
  have hmax : max x.1 y.1 = y.1 := max_eq_right hxy
  have hmin : min x.1 y.1 = x.1 := min_eq_left hxy
  split_ifs <;> exact Fin.ext (by dsimp; omega)

/-- Evaluation of `remarkEdgeColor` when both endpoints are at least `3`. -/
theorem remarkEdgeColor_mk_of_three_le {n : ℕ} (hn : 3 ≤ n) {x y : Fin n}
    (hx : 3 ≤ x.1) (hy : 3 ≤ y.1) :
    remarkEdgeColor n hn s(x, y) = ⟨min x.1 y.1 - 2, by omega⟩ := by
  rcases le_total x.1 y.1 with hxy | hyx
  · rw [remarkEdgeColor_mk_of_three_le_of_le hn hx hxy]
    exact Fin.ext (by simp [min_eq_left hxy])
  · rw [Sym2.eq_swap, remarkEdgeColor_mk_of_three_le_of_le hn hy hyx]
    exact Fin.ext (by simp [min_eq_right hyx])

private lemma remarkEdgeColor_mk_val_eq_zero_iff {n : ℕ} (hn : 3 ≤ n) (x y : Fin n) :
    (remarkEdgeColor n hn s(x, y)).1 = 0 ↔ x.1 < 3 ∧ y.1 < 3 := by
  constructor
  · intro h0
    simp only [remarkEdgeColor_mk] at h0
    split_ifs at h0 with hb ha
    · exact max_lt_iff.mp hb
    · dsimp at h0
      omega
    · dsimp at h0
      omega
  · rintro ⟨hx, hy⟩
    simp [remarkEdgeColor_mk_of_lt_three hn hx hy]

private lemma exists_mem_of_remarkEdgeColor_val_ne_zero {n : ℕ} (hn : 3 ≤ n) {e : Sym2 (Fin n)}
    (hne : (remarkEdgeColor n hn e).1 ≠ 0) :
    ∃ hlt : (remarkEdgeColor n hn e).1 + 2 < n,
      (⟨(remarkEdgeColor n hn e).1 + 2, hlt⟩ : Fin n) ∈ e := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [remarkEdgeColor_mk] at hne ⊢
    split_ifs with hb ha
    · simp_all
    · have hmax_lt : max x.1 y.1 < n := max_lt x.isLt y.isLt
      have hsub : max x.1 y.1 - 2 + 2 = max x.1 y.1 := by omega
      refine ⟨by simp [hsub, hmax_lt], ?_⟩
      rcases max_choice x.1 y.1 with hm | hm
      · exact Sym2.mem_iff.mpr (.inl (Fin.ext (by dsimp; omega)))
      · exact Sym2.mem_iff.mpr (.inr (Fin.ext (by dsimp; omega)))
    · have hmin_lt : min x.1 y.1 < n := lt_of_le_of_lt (min_le_left _ _) x.isLt
      have hsub : min x.1 y.1 - 2 + 2 = min x.1 y.1 := by omega
      refine ⟨by simp [hsub, hmin_lt], ?_⟩
      rcases min_choice x.1 y.1 with hm | hm
      · exact Sym2.mem_iff.mpr (.inl (Fin.ext (by dsimp; omega)))
      · exact Sym2.mem_iff.mpr (.inr (Fin.ext (by dsimp; omega)))

private lemma min'_lt_max' {n : ℕ} (s : {s : Finset (Fin n) // s.card = 2}) :
    s.1.min' (Finset.card_pos.mp (by omega)) < s.1.max' (Finset.card_pos.mp (by omega)) := by
  have hne : s.1.Nonempty := Finset.card_pos.mp (by omega)
  by_contra! hle
  have hsub1 : s.1 ⊆ {s.1.min' hne} := fun z hz ↦ Finset.mem_singleton.mpr
    (le_antisymm (le_trans (Finset.le_max' s.1 z hz) hle) (Finset.min'_le s.1 z hz))
  have hcard1 := Finset.card_le_card hsub1
  rw [s.2, Finset.card_singleton] at hcard1
  omega

private lemma eq_pair_min'_max' {n : ℕ} (s : {s : Finset (Fin n) // s.card = 2}) :
    s.1 = {s.1.min' (Finset.card_pos.mp (by omega)),
           s.1.max' (Finset.card_pos.mp (by omega))} := by
  have hne : s.1.Nonempty := Finset.card_pos.mp (by omega)
  have hsub : {s.1.min' hne, s.1.max' hne} ⊆ s.1 := Finset.insert_subset_iff.mpr
    ⟨Finset.min'_mem _ hne, Finset.singleton_subset_iff.mpr (Finset.max'_mem _ hne)⟩
  have hpair : ({s.1.min' hne, s.1.max' hne} : Finset (Fin n)).card = 2 :=
    Finset.card_pair (min'_lt_max' s).ne
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [s.2, hpair])).symm

private lemma min_max_sym2_eq_of_mem {n : ℕ} {s : {s : Finset (Fin n) // s.card = 2}}
    {x y : Fin n} (hx : x ∈ s.1) (hy : y ∈ s.1) (hxy : x ≠ y) :
    s(s.1.min' (Finset.card_pos.mp (by omega)),
      s.1.max' (Finset.card_pos.mp (by omega))) = s(x, y) := by
  have hsub : {x, y} ⊆ s.1 := Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩
  have hcard : ({x, y} : Finset (Fin n)).card = 2 := Finset.card_pair hxy
  have heq : s.1 = {x, y} := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hne : s.1.Nonempty := Finset.card_pos.mp (by omega)
  have hlt := min'_lt_max' s
  have hmin_pair : s.1.min' hne ∈ ({x, y} : Finset (Fin n)) := heq ▸ Finset.min'_mem s.1 hne
  have hmax_pair : s.1.max' hne ∈ ({x, y} : Finset (Fin n)) := heq ▸ Finset.max'_mem s.1 hne
  rcases Finset.mem_insert.mp hmin_pair with hminx | hminy <;>
    rcases Finset.mem_insert.mp hmax_pair with hmaxx | hmaxy
  · exact absurd (hminx.trans hmaxx.symm) hlt.ne
  · rw [Finset.mem_singleton] at hmaxy
    rw [hminx, hmaxy]
  · rw [Finset.mem_singleton] at hminy
    rw [hminy, hmaxx, Sym2.eq_swap]
  · rw [Finset.mem_singleton] at hminy hmaxy
    exact absurd (hminy.trans hmaxy.symm) hlt.ne

/-- The proper `(n - 2)`-coloring of `kneserGraph (Fin n) 2` (`3 ≤ n`) induced by
`remarkEdgeColor n hn`. -/
def remarkColoring (n : ℕ) (hn : 3 ≤ n) : (kneserGraph (Fin n) 2).Coloring (Fin (n - 2)) :=
  Coloring.mk
    (fun s ↦
      have hne : s.1.Nonempty := Finset.card_pos.mp (by omega)
      remarkEdgeColor n hn s(s.1.min' hne, s.1.max' hne))
    (fun {s t} hadj hcol ↦ by
      have hdisj : Disjoint s.1 t.1 := (kneserGraph_adj_iff_disjoint (by decide) s t).mp hadj
      have hs_ne : s.1.Nonempty := Finset.card_pos.mp (by omega)
      have ht_ne : t.1.Nonempty := Finset.card_pos.mp (by omega)
      let a₁ := s.1.min' hs_ne
      let b₁ := s.1.max' hs_ne
      let a₂ := t.1.min' ht_ne
      let b₂ := t.1.max' ht_ne
      have hval : (remarkEdgeColor n hn s(a₁, b₁)).1 =
          (remarkEdgeColor n hn s(a₂, b₂)).1 := congrArg Fin.val hcol
      by_cases h0 : (remarkEdgeColor n hn s(a₁, b₁)).1 = 0
      · have h0' : (remarkEdgeColor n hn s(a₂, b₂)).1 = 0 := hval.symm.trans h0
        obtain ⟨_, hb₁⟩ := (remarkEdgeColor_mk_val_eq_zero_iff hn a₁ b₁).mp h0
        obtain ⟨_, hb₂⟩ := (remarkEdgeColor_mk_val_eq_zero_iff hn a₂ b₂).mp h0'
        let T : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.1 < 3)
        have hsub : s.1 ∪ t.1 ⊆ T := by
          intro z hz
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases Finset.mem_union.mp hz with hzs | hzt
          · exact lt_of_le_of_lt (Finset.le_max' s.1 z hzs) hb₁
          · exact lt_of_le_of_lt (Finset.le_max' t.1 z hzt) hb₂
        have hT : T.card ≤ 3 := by
          have hinj : Set.InjOn Fin.val (T : Set (Fin n)) := fun _ _ _ _ h ↦ Fin.ext h
          have himg : ∀ i ∈ T, i.1 ∈ Finset.range 3 := fun i hi ↦
            Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          simpa using Finset.card_le_card_of_injOn Fin.val himg hinj
        have hunion : (s.1 ∪ t.1).card = 4 := by
          rw [Finset.card_union_of_disjoint hdisj, s.2, t.2]
        have hle := (Finset.card_le_card hsub).trans hT
        omega
      · have h0' : (remarkEdgeColor n hn s(a₂, b₂)).1 ≠ 0 := hval ▸ h0
        obtain ⟨hlt₁, hmem₁⟩ := exists_mem_of_remarkEdgeColor_val_ne_zero hn h0
        obtain ⟨hlt₂, hmem₂⟩ := exists_mem_of_remarkEdgeColor_val_ne_zero hn h0'
        have hveq : (⟨(remarkEdgeColor n hn s(a₁, b₁)).1 + 2, hlt₁⟩ : Fin n) =
            ⟨(remarkEdgeColor n hn s(a₂, b₂)).1 + 2, hlt₂⟩ :=
          Fin.ext (congrArg (· + 2) hval)
        have hv_s : (⟨(remarkEdgeColor n hn s(a₁, b₁)).1 + 2, hlt₁⟩ : Fin n) ∈ s.1 := by
          rcases Sym2.mem_iff.mp hmem₁ with h | h
          · rw [h]; exact Finset.min'_mem s.1 hs_ne
          · rw [h]; exact Finset.max'_mem s.1 hs_ne
        have hv_t : (⟨(remarkEdgeColor n hn s(a₁, b₁)).1 + 2, hlt₁⟩ : Fin n) ∈ t.1 := by
          rw [hveq]
          rcases Sym2.mem_iff.mp hmem₂ with h | h
          · rw [h]; exact Finset.min'_mem t.1 ht_ne
          · rw [h]; exact Finset.max'_mem t.1 ht_ne
        exact Finset.disjoint_left.mp hdisj hv_s hv_t)

/-- Definitional expansion of `SimpleGraph.remarkColoring`. -/
theorem remarkColoring_def (n : ℕ) (hn : 3 ≤ n) :
    ⇑(remarkColoring n hn) = fun s : {s : Finset (Fin n) // s.card = 2} ↦
      remarkEdgeColor n hn
        s(s.1.min' (Finset.card_pos.mp (by omega)),
          s.1.max' (Finset.card_pos.mp (by omega))) := rfl

/-- Evaluating `remarkColoring` on any `2`-subset containing distinct elements `x` and `y`. -/
theorem remarkColoring_apply_of_mem {n : ℕ} (hn : 3 ≤ n)
    {s : {s : Finset (Fin n) // s.card = 2}} {x y : Fin n}
    (hx : x ∈ s.1) (hy : y ∈ s.1) (hxy : x ≠ y) :
    remarkColoring n hn s = remarkEdgeColor n hn s(x, y) := by
  change remarkEdgeColor n hn s(_, _) = remarkEdgeColor n hn s(x, y)
  rw [min_max_sym2_eq_of_mem hx hy hxy]

/-- Evaluation of `remarkColoring` on an explicit `2`-element subset `{x, y}`. -/
@[simp, grind =]
theorem remarkColoring_apply_pair {n : ℕ} (hn : 3 ≤ n) {x y : Fin n}
    (h : ({x, y} : Finset (Fin n)).card = 2) :
    remarkColoring n hn ⟨{x, y}, h⟩ = remarkEdgeColor n hn s(x, y) := by
  have hxy : x ≠ y := by
    rintro rfl
    simp at h
  exact remarkColoring_apply_of_mem hn (Finset.mem_insert_self x {y})
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)) hxy

/-- Evaluation of `remarkColoring` on `e.toFinset` for a non-diagonal pair `e`. -/
@[simp, grind =]
theorem remarkColoring_apply_toFinset {n : ℕ} (hn : 3 ≤ n) {e : Sym2 (Fin n)}
    (h : e.toFinset.card = 2) :
    remarkColoring n hn ⟨e.toFinset, h⟩ = remarkEdgeColor n hn e := by
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := by
      rintro rfl
      simp [Sym2.toFinset_mk_eq] at h
    exact remarkColoring_apply_of_mem hn (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y))
      (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right x y)) hxy

/-- `remarkColoring n hn` is surjective onto `Fin (n - 2)` for every `3 ≤ n`. -/
theorem remarkColoring_surjective {n : ℕ} (hn : 3 ≤ n) :
    Function.Surjective (remarkColoring n hn) := by
  intro c
  rcases Nat.eq_zero_or_pos c.1 with hc0 | hcpos
  · refine ⟨⟨{⟨0, by omega⟩, ⟨1, by omega⟩}, Finset.card_pair (by simp [Fin.ext_iff])⟩, ?_⟩
    rw [remarkColoring_apply_pair, remarkEdgeColor_mk_of_lt_three hn (by simp) (by simp)]
    exact Fin.ext hc0.symm
  · refine ⟨⟨{⟨0, by omega⟩, ⟨c.1 + 2, by omega⟩},
      Finset.card_pair (by simp [Fin.ext_iff])⟩, ?_⟩
    rw [remarkColoring_apply_pair,
      remarkEdgeColor_mk_of_lt_three_of_three_le hn (by simp) (by dsimp; omega)]
    exact Fin.ext (by simp)

/-- `remarkColoring n hn` uses exactly `(kneserGraph (Fin n) 2).chromaticNumber` color classes. -/
theorem remarkColoring_colorClasses_encard {n : ℕ} (hn : 3 ≤ n) :
    (remarkColoring n hn).colorClasses.encard = (kneserGraph (Fin n) 2).chromaticNumber := by
  let C := remarkColoring n hn
  have hsurj : Function.Surjective C := remarkColoring_surjective hn
  let φ : Fin (n - 2) → C.colorClasses := fun c ↦
    ⟨C.colorClass c, by obtain ⟨v, rfl⟩ := hsurj c; exact C.mem_colorClasses⟩
  have hbij : Function.Bijective φ := by
    constructor
    · intro c₁ c₂ h
      have hset : C.colorClass c₁ = C.colorClass c₂ := congrArg Subtype.val h
      obtain ⟨v, hv⟩ := hsurj c₁
      have hv_mem : v ∈ C.colorClass c₁ := hv
      rw [hset] at hv_mem
      exact hv.symm.trans hv_mem
    · rintro ⟨S, v, hv⟩
      refine ⟨C v, Subtype.ext ?_⟩
      simpa [φ, Coloring.colorClass] using hv.symm
  rw [Set.encard, ENat.card_congr (Equiv.ofBijective φ hbij).symm, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin, chromaticNumber_kneserGraph_fin_two hn]

/-! ### 3. Absence of Colorful Cycles Under `remarkEdgeColor` -/

/-- Every cycle in `⊤ : SimpleGraph (Fin n)` (`3 ≤ n`) contains two distinct edges assigned the
same color by `remarkEdgeColor n hn`. -/
theorem exists_ne_edges_remarkEdgeColor_eq_of_isCycle {n : ℕ} (hn : 3 ≤ n) {u : Fin n}
    {p : (⊤ : SimpleGraph (Fin n)).Walk u u} (hp : p.IsCycle) :
    ∃ e₁ ∈ p.edges, ∃ e₂ ∈ p.edges,
      e₁ ≠ e₂ ∧ remarkEdgeColor n hn e₁ = remarkEdgeColor n hn e₂ := by
  classical
  by_cases hall : ∀ v ∈ p.support, v.1 < 3
  · refine ⟨s(u, p.snd), p.mk_start_snd_mem_edges hp.not_nil,
      s(p.penultimate, u), p.mk_penultimate_end_mem_edges hp.not_nil, ?_, ?_⟩
    · intro heq
      rcases Sym2.eq_iff.mp heq with ⟨_, hsp⟩ | ⟨_, hsp⟩
      · exact (p.adj_snd hp.not_nil).ne hsp.symm
      · exact hp.snd_ne_penultimate hsp
    · rw [remarkEdgeColor_mk_of_lt_three hn (hall u p.start_mem_support)
          (hall p.snd (p.getVert_mem_support 1)),
        remarkEdgeColor_mk_of_lt_three hn (hall p.penultimate (p.getVert_mem_support _))
          (hall u p.start_mem_support)]
  · push Not at hall
    let S : Finset (Fin n) := p.support.toFinset.filter (fun v : Fin n ↦ 3 ≤ v.1)
    have hS : S.Nonempty := by
      obtain ⟨v, hv, hv3⟩ := hall
      exact ⟨v, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv, hv3⟩⟩
    let q : Fin n := S.min' hS
    have hq_mem_S : q ∈ S := Finset.min'_mem S hS
    have hq_mem : q ∈ p.support := List.mem_toFinset.mp (Finset.mem_filter.mp hq_mem_S).1
    have hq3 : 3 ≤ q.1 := (Finset.mem_filter.mp hq_mem_S).2
    have hq_min : ∀ v ∈ p.support, 3 ≤ v.1 → q.1 ≤ v.1 := fun v hv hv3 ↦
      Fin.le_def.mp (Finset.min'_le S v (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv, hv3⟩))
    let c := p.rotate q hq_mem
    have hc : c.IsCycle := hp.rotate hq_mem
    have hrot := (p.rotate_edges q hq_mem).perm
    have hsnd_mem : c.snd ∈ p.support :=
      (p.mem_support_rotate_iff q hq_mem).mp (c.getVert_mem_support 1)
    have hpen_mem : c.penultimate ∈ p.support :=
      (p.mem_support_rotate_iff q hq_mem).mp (c.getVert_mem_support (c.length - 1))
    have hcolor_of_mem : ∀ v ∈ p.support,
        remarkEdgeColor n hn s(q, v) = ⟨q.1 - 2, by omega⟩ := fun v hv ↦ by
      by_cases hv3 : v.1 < 3
      · exact remarkEdgeColor_mk_of_three_le_of_lt_three hn hq3 hv3
      · exact remarkEdgeColor_mk_of_three_le_of_le hn hq3 (hq_min v hv (by omega))
    refine ⟨s(q, c.snd), hrot.subset (c.mk_start_snd_mem_edges hc.not_nil),
      s(c.penultimate, q), hrot.subset (c.mk_penultimate_end_mem_edges hc.not_nil), ?_, ?_⟩
    · intro heq
      rcases Sym2.eq_iff.mp heq with ⟨_, hsp⟩ | ⟨_, hsp⟩
      · exact (c.adj_snd hc.not_nil).ne hsp.symm
      · exact hc.snd_ne_penultimate hsp
    · rw [hcolor_of_mem c.snd hsnd_mem, Sym2.eq_swap, hcolor_of_mem c.penultimate hpen_mem]

private lemma injOn_of_nodup_map {α β : Type*} {l : List α} {f : α → β}
    (hl : l.Nodup) (hm : (l.map f).Nodup) : Set.InjOn f {x | x ∈ l} := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons a t ih =>
    simp only [List.nodup_cons, List.map_cons, List.mem_map] at hl hm
    intro x hx y hy hxy
    rcases List.mem_cons.mp hx with rfl | hxt <;>
      rcases List.mem_cons.mp hy with rfl | hyt
    · rfl
    · exact absurd ⟨y, hyt, hxy.symm⟩ hm.1
    · exact absurd ⟨x, hxt, hxy⟩ hm.1
    · exact ih hl.2 hm.2 hxt hyt hxy

/-- There is no colorful cycle in `⊤ : SimpleGraph (Fin n)` (`3 ≤ n`) under
`remarkEdgeColor n hn`. -/
theorem not_nodup_map_remarkEdgeColor_of_isCycle {n : ℕ} (hn : 3 ≤ n) {u : Fin n}
    {p : (⊤ : SimpleGraph (Fin n)).Walk u u} (hp : p.IsCycle) :
    ¬ (p.edges.map (remarkEdgeColor n hn)).Nodup := by
  intro hnodup
  obtain ⟨e₁, he₁, e₂, he₂, hne, heq⟩ := exists_ne_edges_remarkEdgeColor_eq_of_isCycle hn hp
  exact hne (injOn_of_nodup_map hp.isTrail.edges_nodup hnodup he₁ he₂ heq)

/-! ### 4. Absence of Colorful `K_{k, l, m}` with `k + l + m = n - 2` -/

private lemma card_add_one_le_biUnion_card_of_injOn {n : ℕ} (hn : 3 ≤ n)
    {I : Type*} [Fintype I] [Nonempty I]
    (g : I → {s : Finset (Fin n) // s.card = 2})
    (hginj : Function.Injective g)
    (hc : Function.Injective (remarkColoring n hn ∘ g)) :
    Fintype.card I + 1 ≤ (Finset.univ.biUnion fun x : I ↦ (g x).1).card := by
  classical
  let U : Finset (Fin n) := Finset.univ.biUnion fun x : I ↦ (g x).1
  have hU_ne : Nonempty U := by
    let x₀ := Classical.arbitrary I
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (g x₀).1.card by rw [(g x₀).2]; decide)
    exact ⟨⟨v, Finset.mem_biUnion.mpr ⟨x₀, Finset.mem_univ _, hv⟩⟩⟩
  let H : SimpleGraph U :=
    { Adj := fun a b ↦ a ≠ b ∧ ∃ x : I, (g x).1 = {a.1, b.1}
      symm := ⟨fun a b ⟨hne, x, hx⟩ ↦ ⟨hne.symm, x, by rwa [Finset.pair_comm]⟩⟩
      loopless := ⟨fun a ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hH_acyc : H.IsAcyclic := by
    intro u c hc_cyc
    let φ : H →g (⊤ : SimpleGraph (Fin n)) := ⟨Subtype.val, fun hab ↦ Subtype.coe_ne_coe.mpr hab.1⟩
    have hc' : (c.map φ).IsCycle := hc_cyc.map Subtype.val_injective
    obtain ⟨e₁', he₁', e₂', he₂', hne', heq'⟩ :=
      exists_ne_edges_remarkEdgeColor_eq_of_isCycle hn hc'
    rw [Walk.edges_map] at he₁' he₂'
    obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp he₁'
    obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp he₂'
    have hmem₁ : e₁ ∈ H.edgeSet := c.edges_subset_edgeSet he₁
    have hmem₂ : e₂ ∈ H.edgeSet := c.edges_subset_edgeSet he₂
    induction e₁ using Sym2.ind with | _ a₁ b₁
    induction e₂ using Sym2.ind with | _ a₂ b₂
    obtain ⟨ha₁b₁, x₁, hx₁⟩ := hmem₁
    obtain ⟨ha₂b₂, x₂, hx₂⟩ := hmem₂
    have hpair₁ : ({a₁.1, b₁.1} : Finset (Fin n)).card = 2 := hx₁ ▸ (g x₁).2
    have hpair₂ : ({a₂.1, b₂.1} : Finset (Fin n)).card = 2 := hx₂ ▸ (g x₂).2
    have hc₁ : remarkColoring n hn (g x₁) = remarkEdgeColor n hn s(a₁.1, b₁.1) := by
      have hgx₁ : g x₁ = ⟨{a₁.1, b₁.1}, hpair₁⟩ := Subtype.ext hx₁
      rw [hgx₁, remarkColoring_apply_pair]
    have hc₂ : remarkColoring n hn (g x₂) = remarkEdgeColor n hn s(a₂.1, b₂.1) := by
      have hgx₂ : g x₂ = ⟨{a₂.1, b₂.1}, hpair₂⟩ := Subtype.ext hx₂
      rw [hgx₂, remarkColoring_apply_pair]
    have hx_eq : x₁ = x₂ := hc (hc₁.trans (heq'.trans hc₂.symm))
    have hset_eq : ({a₁.1, b₁.1} : Finset (Fin n)) = {a₂.1, b₂.1} := by
      rw [← hx₁, ← hx₂, hx_eq]
    have ha₁_mem : a₁.1 ∈ ({a₂.1, b₂.1} : Finset (Fin n)) :=
      hset_eq ▸ Finset.mem_insert_self a₁.1 {b₁.1}
    have hb₁_mem : b₁.1 ∈ ({a₂.1, b₂.1} : Finset (Fin n)) :=
      hset_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁.1)
    have hs_eq : s(a₁.1, b₁.1) = s(a₂.1, b₂.1) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁_mem hb₁_mem
      rcases ha₁_mem with ha | ha <;> rcases hb₁_mem with hb | hb
      · exact absurd (Subtype.ext (ha.trans hb.symm)) ha₁b₁
      · rw [ha, hb]
      · rw [ha, hb, Sym2.eq_swap]
      · exact absurd (Subtype.ext (ha.trans hb.symm)) ha₁b₁
    exact hne' (by simpa [φ] using hs_eq)
  let toEdge : I → Sym2 U := fun x ↦
    let hne : (g x).1.Nonempty := Finset.card_pos.mp (by rw [(g x).2]; decide)
    s(⟨(g x).1.min' hne, Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, Finset.min'_mem _ hne⟩⟩,
      ⟨(g x).1.max' hne, Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, Finset.max'_mem _ hne⟩⟩)
  have hmem_edge : ∀ x : I, toEdge x ∈ H.edgeFinset := fun x ↦ by
    rw [mem_edgeFinset]
    exact ⟨fun heqU ↦ (min'_lt_max' (g x)).ne (congrArg Subtype.val heqU), x,
      eq_pair_min'_max' (g x)⟩
  have htoEdge_inj : Function.Injective toEdge := fun x₁ x₂ h ↦ by
    have hfin : (Sym2.map Subtype.val (toEdge x₁)).toFinset =
        (Sym2.map Subtype.val (toEdge x₂)).toFinset :=
      congrArg (fun e ↦ (e.map Subtype.val).toFinset) h
    have heq_set : ∀ x : I, (Sym2.map Subtype.val (toEdge x)).toFinset = (g x).1 := fun x ↦ by
      dsimp only [toEdge]
      rw [Sym2.map_mk, Sym2.toFinset_mk_eq]
      exact (eq_pair_min'_max' (g x)).symm
    rw [heq_set x₁, heq_set x₂] at hfin
    exact hginj (Subtype.ext hfin)
  have hcard_edge : Fintype.card I ≤ H.edgeSet.ncard := by
    rw [← H.coe_edgeFinset, Set.ncard_coe_finset, ← Finset.card_univ]
    exact Finset.card_le_card_of_injOn toEdge (fun x _ ↦ hmem_edge x)
      (fun x _ y _ h ↦ htoEdge_inj h)
  have hforest := hH_acyc.ncard_edgeSet_add_one_le_card
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hforest
  exact le_trans (Nat.add_le_add_right hcard_edge 1) hforest

/-- Under `remarkColoring n hn`, no copy of the complete tripartite graph `K_{k, l, m}` with
`k, l, m ≥ 1` and `k + l + m = n - 2` in `kneserGraph (Fin n) 2` is colorful. -/
theorem not_injective_remarkColoring_completeTripartite {n k l m : ℕ} (hn : 3 ≤ n)
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m) (hsum : k + l + m = n - 2)
    (f : Copy (completeMultipartiteGraph
      (fun i : Fin 3 ↦ match i with | 0 => Fin k | 1 => Fin l | 2 => Fin m))
      (kneserGraph (Fin n) 2)) :
    ¬ Function.Injective (remarkColoring n hn ∘ f) := by
  intro hinj
  let Vpart : Fin 3 → Type := fun i ↦ match i with | 0 => Fin k | 1 => Fin l | 2 => Fin m
  let U0 : Finset (Fin n) := Finset.univ.biUnion fun x : Fin k ↦ (f ⟨0, x⟩).1
  let U1 : Finset (Fin n) := Finset.univ.biUnion fun x : Fin l ↦ (f ⟨1, x⟩).1
  let U2 : Finset (Fin n) := Finset.univ.biUnion fun x : Fin m ↦ (f ⟨2, x⟩).1
  have hk_ne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hl_ne : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  have hm_ne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hU0 : k + 1 ≤ U0.card := by
    simpa [U0] using card_add_one_le_biUnion_card_of_injOn hn (I := Fin k) (fun x ↦ f ⟨0, x⟩)
      (fun _ _ h ↦ by have h' : (⟨0, _⟩ : Σ j, Vpart j) = ⟨0, _⟩ := f.injective h; cases h'; rfl)
      (fun _ _ h ↦ by have h' : (⟨0, _⟩ : Σ j, Vpart j) = ⟨0, _⟩ := hinj h; cases h'; rfl)
  have hU1 : l + 1 ≤ U1.card := by
    simpa [U1] using card_add_one_le_biUnion_card_of_injOn hn (I := Fin l) (fun x ↦ f ⟨1, x⟩)
      (fun _ _ h ↦ by have h' : (⟨1, _⟩ : Σ j, Vpart j) = ⟨1, _⟩ := f.injective h; cases h'; rfl)
      (fun _ _ h ↦ by have h' : (⟨1, _⟩ : Σ j, Vpart j) = ⟨1, _⟩ := hinj h; cases h'; rfl)
  have hU2 : m + 1 ≤ U2.card := by
    simpa [U2] using card_add_one_le_biUnion_card_of_injOn hn (I := Fin m) (fun x ↦ f ⟨2, x⟩)
      (fun _ _ h ↦ by have h' : (⟨2, _⟩ : Σ j, Vpart j) = ⟨2, _⟩ := f.injective h; cases h'; rfl)
      (fun _ _ h ↦ by have h' : (⟨2, _⟩ : Σ j, Vpart j) = ⟨2, _⟩ := hinj h; cases h'; rfl)
  have hdisj_part : ∀ {i j : Fin 3} (hij : i ≠ j) (x : Vpart i) (y : Vpart j),
      Disjoint (f ⟨i, x⟩).1 (f ⟨j, y⟩).1 := fun {i j} hij x y ↦
    (kneserGraph_adj_iff_disjoint (by decide) _ _).mp
      (f.toHom.map_adj (show (completeMultipartiteGraph Vpart).Adj ⟨i, x⟩ ⟨j, y⟩ from hij))
  have h01 : Disjoint U0 U1 := Finset.disjoint_left.mpr fun v hv0 hv1 ↦ by
    obtain ⟨x, _, hvx⟩ := Finset.mem_biUnion.mp hv0
    obtain ⟨y, _, hvy⟩ := Finset.mem_biUnion.mp hv1
    exact Finset.disjoint_left.mp (hdisj_part (i := 0) (j := 1) (by decide) x y) hvx hvy
  have h02 : Disjoint U0 U2 := Finset.disjoint_left.mpr fun v hv0 hv2 ↦ by
    obtain ⟨x, _, hvx⟩ := Finset.mem_biUnion.mp hv0
    obtain ⟨y, _, hvy⟩ := Finset.mem_biUnion.mp hv2
    exact Finset.disjoint_left.mp (hdisj_part (i := 0) (j := 2) (by decide) x y) hvx hvy
  have h12 : Disjoint U1 U2 := Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
    obtain ⟨x, _, hvx⟩ := Finset.mem_biUnion.mp hv1
    obtain ⟨y, _, hvy⟩ := Finset.mem_biUnion.mp hv2
    exact Finset.disjoint_left.mp (hdisj_part (i := 1) (j := 2) (by decide) x y) hvx hvy
  have h01_2 : Disjoint (U0 ∪ U1) U2 := Finset.disjoint_union_left.mpr ⟨h02, h12⟩
  have htot : U0.card + U1.card + U2.card ≤ n := by
    rw [← Finset.card_union_of_disjoint h01, ← Finset.card_union_of_disjoint h01_2]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  omega

end Papers.arxiv_2201_05605
