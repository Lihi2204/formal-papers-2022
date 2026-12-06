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

public import Papers.arxiv_2204_08631.C7BarFree
public import Papers.arxiv_2204_08631.C5Case3
public import PaperLib.Combinatorics.HereditaryGraph.P5KiteReduction

/-!
# Main Theorems and $\chi$-Binding Bounds for $(P_5, \mathrm{kite})$-Free Graphs

This module combines the `C_5`-free (`C7BarFree.lean`) and `C_5`-containing (`C5Case3.lean`)
cases together with Lemma `\label{lem:omega+2}` (`OmegaPlusTwo.lean`) and the Brause–Geißer
reduction (`\label{thm:binding}`, `PaperLib.Combinatorics.HereditaryGraph.P5KiteReduction`)
to formalize all headline theorems and corollaries of `arXiv:2204.08631v1` (*Coloring
($P_5$, kite)-free graphs*, Huang–Ju–Karthick):

- Theorem `\label{thm:main}` (`colorable_seven_of_twoK2_k3P1_c5K1_k6`): every finite
  `(2K_2, K_3 + K_1, C_5 + K_1, K_6)`-free graph is `7`-colorable.
- Piecewise $\chi$-binding function `chiBoundP5Kite` (`ω ↦ if ω ≤ 6 then ⌊3ω/2⌋ else 2ω - 3`),
  proven valid for both `reducedP5KiteGraphClass` and `p5KiteGraphClass`.
- Theorem `\label{thm:p5k-w5}` (`colorable_seven_of_p5KiteFree_of_cliqueFree_six`): every finite
  `(P_5, kite, K_6)`-free graph is `7`-colorable.
- Theorem `\label{thm:p5k-w6}` (`colorable_nine_of_p5KiteFree_of_cliqueFree_seven`): every finite
  `(P_5, kite, K_7)`-free graph is `9`-colorable.
- Theorem `\label{thm:omega6}` (`chromaticNumber_le_three_halves_cliqueNum_of_p5KiteFree`): every
  finite `(P_5, kite)`-free graph with `ω(G) ≤ 6` satisfies `χ(G) ≤ ⌊3ω(G) / 2⌋`.
- Corollary `\label{thm:2omega-3}` (`chromaticNumber_le_two_mul_cliqueNum_sub_three_of_p5KiteFree`):
  every finite `(P_5, kite)`-free graph with `ω(G) ≥ 5` satisfies `χ(G) ≤ 2ω(G) - 3`.
- Small-`ω` bounds noted in Section 1 (`K_3`-free `3`-colorable, `K_4`-free `4`-colorable,
  `K_5`-free `6`-colorable) and the `ω ≤ 6` instance of Conjecture `\label{con:bound}`.

## Main declarations

- `Papers.arxiv_2204_08631.colorable_seven_of_twoK2_k3P1_c5K1_k6`
- `Papers.arxiv_2204_08631.chiBoundP5Kite`
- `Papers.arxiv_2204_08631.isChiBindingFunction_reducedP5Kite_chiBoundP5Kite`
- `Papers.arxiv_2204_08631.isChiBindingFunction_p5Kite_chiBoundP5Kite`
- `Papers.arxiv_2204_08631.colorable_seven_of_p5KiteFree_of_cliqueFree_six`
- `Papers.arxiv_2204_08631.colorable_nine_of_p5KiteFree_of_cliqueFree_seven`
- `Papers.arxiv_2204_08631.chromaticNumber_le_three_halves_cliqueNum_of_p5KiteFree`
- `Papers.arxiv_2204_08631.chromaticNumber_le_two_mul_cliqueNum_sub_three_of_p5KiteFree`

## Source correspondence

- `main.tex`, Section 1 (`\label{thm:p5k-w5}`, ll. 143–182) and Section 2
  (`\label{thm:main}`, ll. 252–260).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_08631

open SimpleGraph

section ReducedMain

private lemma cliqueNum_le_of_cliqueFree {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (ht : 1 ≤ t) (hKt : G.CliqueFree t) : G.cliqueNum ≤ t - 1 := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  by_contra! hgt
  obtain ⟨u, hus, hu⟩ := Finset.exists_subset_card_eq (by rw [hs.2]; omega : t ≤ s.card)
  exact hKt u ⟨fun a ha b hb hab ↦ hs.1 (hus ha) (hus hb) hab, hu⟩

private lemma isEmpty_of_cliqueFree_one {V : Type*} {G : SimpleGraph V} (hK1 : G.CliqueFree 1) :
    IsEmpty V := by
  refine ⟨fun v ↦ hK1 {v} ⟨?_, Finset.card_singleton v⟩⟩
  intro a ha b hb hab
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
  exact absurd (ha.trans hb.symm) hab

/-- **Theorem**: every finite `(2K_2, K_3 + K_1, C_5 + K_1, K_6)`-free graph
is `7`-colorable (splitting into `C_5`-free via `\label{thm:c5-free}` and `C_5`-containing via
`\label{thm:ghasc5}`). -/
theorem colorable_seven_of_twoK2_k3P1_c5K1_k6 {V : Type*} [Finite V] {G : SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph)
    (hC5K1 : G.IsInducedSubgraphFree c5PlusK1Graph) (hK6 : G.CliqueFree 6) :
    G.Colorable 7 := by
  by_cases hC5 : Nonempty (cycleGraph 5 ↪g G)
  · exact colorable_seven_of_ghasc5 h2K2 hK3P1 hC5K1 hK6 hC5
  · have hC5free : G.IsInducedSubgraphFree (cycleGraph 5) :=
      (isInducedSubgraphFree_iff _ _).mpr (not_nonempty_iff.mp hC5)
    exact colorable_seven_of_twoK2_k3P1_c5_k6 h2K2 hK3P1 hC5free hK6

/-- Convenience wrapper for `\label{thm:main}` taking `IsReducedP5KiteFree G`. -/
theorem colorable_seven_of_isReducedP5KiteFree_of_cliqueFree_six {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsReducedP5KiteFree G) (hK6 : G.CliqueFree 6) :
    G.Colorable 7 :=
  colorable_seven_of_twoK2_k3P1_c5K1_k6 hG.twoK2 hG.k3PlusP1 hG.c5PlusK1 hK6

/-- Every finite `(2K_2, K_3 + K_1, C_5 + K_1, K_7)`-free graph is `9`-colorable (via Lemma
`\label{lem:omega+2}` and Theorem `\label{thm:main}`). -/
theorem colorable_nine_of_isReducedP5KiteFree_of_cliqueFree_seven {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsReducedP5KiteFree G) (hK7 : G.CliqueFree 7) :
    G.Colorable 9 :=
  colorable_add_two_of_isReducedP5KiteFree_of_cliqueFree_finite (m := 6) (q := 7)
    (fun hH hK6 ↦ colorable_seven_of_isReducedP5KiteFree_of_cliqueFree_six hH hK6) hG hK7

end ReducedMain

section ChiBindingBounds

/-- Piecewise $\chi$-binding function establishing Theorems `\label{thm:p5k-w5}`,
`\label{thm:p5k-w6}`, `\label{thm:omega6}`, and Corollary `\label{thm:2omega-3}` uniformly:
`ω ↦ ⌊3ω / 2⌋` for `ω ≤ 6`, and `ω ↦ 2ω - 3` for `ω ≥ 7` (agreeing at `ω = 5, 6`). -/
@[expose] def chiBoundP5Kite (ω : ℕ) : ℕ :=
  if ω ≤ 6 then (3 * ω) / 2 else 2 * ω - 3

lemma chiBoundP5Kite_def (ω : ℕ) :
    chiBoundP5Kite ω = if ω ≤ 6 then (3 * ω) / 2 else 2 * ω - 3 := rfl

@[simp]
theorem chiBoundP5Kite_one : chiBoundP5Kite 1 = 1 := by decide

theorem chiBoundP5Kite_eq_three_halves {ω : ℕ} (hω : ω ≤ 6) :
    chiBoundP5Kite ω = (3 * ω) / 2 := by
  simp [chiBoundP5Kite, hω]

theorem chiBoundP5Kite_eq_two_mul_sub_three {ω : ℕ} (hω : 5 ≤ ω) :
    chiBoundP5Kite ω = 2 * ω - 3 := by
  dsimp only [chiBoundP5Kite]
  split_ifs with h
  · omega
  · rfl

theorem self_le_chiBoundP5Kite (ω : ℕ) : ω ≤ chiBoundP5Kite ω := by
  dsimp only [chiBoundP5Kite]
  split_ifs with h <;> omega

theorem chiBoundP5Kite_mono {m n : ℕ} (hmn : m ≤ n) :
    chiBoundP5Kite m ≤ chiBoundP5Kite n := by
  dsimp only [chiBoundP5Kite]
  split_ifs <;> omega

private theorem colorable_chiBoundP5Kite_of_isReducedP5KiteFree.{u} :
    ∀ ω : ℕ, ∀ {V : Type u} [Finite V] {G : SimpleGraph V},
      IsReducedP5KiteFree G → G.CliqueFree (ω + 1) → G.Colorable (chiBoundP5Kite ω)
  | 0, V, _, G, _, hK1 => by
    have : IsEmpty V := isEmpty_of_cliqueFree_one hK1
    exact Colorable.of_isEmpty 0
  | 1, _, _, _, _, hK2 => by
    simpa [chiBoundP5Kite] using PaperLib.SimpleGraph.colorable_one_of_cliqueFree_two hK2
  | 2, _, _, _, hG, hK3 => by
    simpa [chiBoundP5Kite] using colorable_three_of_isReducedP5KiteFree_of_cliqueFree_three hG hK3
  | 3, _, _, _, hG, hK4 => by
    simpa [chiBoundP5Kite] using colorable_four_of_isReducedP5KiteFree_of_cliqueFree_four hG hK4
  | 4, _, _, _, hG, hK5 => by
    simpa [chiBoundP5Kite] using colorable_six_of_isReducedP5KiteFree_of_cliqueFree_five hG hK5
  | 5, _, _, _, hG, hK6 => by
    simpa [chiBoundP5Kite] using colorable_seven_of_isReducedP5KiteFree_of_cliqueFree_six hG hK6
  | 6, _, _, _, hG, hK7 => by
    simpa [chiBoundP5Kite] using colorable_nine_of_isReducedP5KiteFree_of_cliqueFree_seven hG hK7
  | ω + 7, _, _, _, hG, hKm => by
    have ih := fun {W : Type u} [Finite W] {H : SimpleGraph W}
      (hH : IsReducedP5KiteFree H) (hHK : H.CliqueFree ((ω + 6) + 1)) ↦
        colorable_chiBoundP5Kite_of_isReducedP5KiteFree (ω + 6) hH hHK
    have hstep := colorable_add_two_of_isReducedP5KiteFree_of_cliqueFree_finite
      (m := (ω + 6) + 1) (q := chiBoundP5Kite (ω + 6)) ih hG hKm
    rwa [show chiBoundP5Kite (ω + 6) + 2 = chiBoundP5Kite (ω + 7) by
      dsimp only [chiBoundP5Kite]
      split_ifs <;> omega] at hstep

/-- `chiBoundP5Kite` is a $\chi$-binding function for the reduced hereditary class
`reducedP5KiteGraphClass` (`(2K_2, K_3 + K_1, C_5 + K_1)`-free graphs). -/
theorem isChiBindingFunction_reducedP5Kite_chiBoundP5Kite :
    IsChiBindingFunction reducedP5KiteGraphClass chiBoundP5Kite := by
  refine IsChiBindingFunction.of_forall_cliqueFree_colorable
    chiBoundP5Kite_one self_le_chiBoundP5Kite fun V _ G ω hG hcf ↦ ?_
  exact colorable_chiBoundP5Kite_of_isReducedP5KiteFree ω
    ((isReducedP5KiteFree_iff_reducedP5KiteGraphClass G).mpr hG) hcf

/-- By Brause–Geißer, `chiBoundP5Kite` is also a $\chi$-binding function
for `p5KiteGraphClass` (`(P_5, kite)`-free graphs). -/
theorem isChiBindingFunction_p5Kite_chiBoundP5Kite :
    IsChiBindingFunction p5KiteGraphClass chiBoundP5Kite :=
  PaperLib.SimpleGraph.isChiBindingFunction_p5Kite_of_reducedP5Kite chiBoundP5Kite
    isChiBindingFunction_reducedP5Kite_chiBoundP5Kite

end ChiBindingBounds

section P5KiteMainTheorems

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- Every finite `(P_5, kite)`-free graph satisfies `χ(G) ≤ chiBoundP5Kite ω(G)`. -/
theorem chromaticNumber_le_chiBoundP5Kite_of_p5KiteFree (hG : IsP5KiteFree G) :
    G.chromaticNumber ≤ (chiBoundP5Kite G.cliqueNum : ℕ∞) := by
  rw [isP5KiteFree_iff] at hG
  exact PaperLib.SimpleGraph.chromaticNumber_le_of_p5KiteGraphClass_of_chiBindingFunction
    isChiBindingFunction_reducedP5Kite_chiBoundP5Kite hG.1 hG.2

/-- Every finite `(P_5, kite)`-free graph is `chiBoundP5Kite ω(G)`-colorable. -/
theorem colorable_chiBoundP5Kite_of_p5KiteFree (hG : IsP5KiteFree G) :
    G.Colorable (chiBoundP5Kite G.cliqueNum) :=
  chromaticNumber_le_iff_colorable.mp (chromaticNumber_le_chiBoundP5Kite_of_p5KiteFree hG)

/-- Known small-`ω` bound (Section 1): every finite `(P_5, kite, K_3)`-free graph is
`3`-colorable. -/
theorem colorable_three_of_p5KiteFree_of_cliqueFree_three
    (hG : IsP5KiteFree G) (hK3 : G.CliqueFree 3) : G.Colorable 3 := by
  have hω : G.cliqueNum ≤ 2 := cliqueNum_le_of_cliqueFree (by decide) hK3
  have hle : chiBoundP5Kite G.cliqueNum ≤ 3 :=
    (chiBoundP5Kite_mono hω).trans (by decide)
  exact (colorable_chiBoundP5Kite_of_p5KiteFree hG).mono hle

/-- Known small-`ω` bound (Section 1): every finite `(P_5, kite, K_4)`-free graph is
`4`-colorable. -/
theorem colorable_four_of_p5KiteFree_of_cliqueFree_four
    (hG : IsP5KiteFree G) (hK4 : G.CliqueFree 4) : G.Colorable 4 := by
  have hω : G.cliqueNum ≤ 3 := cliqueNum_le_of_cliqueFree (by decide) hK4
  have hle : chiBoundP5Kite G.cliqueNum ≤ 4 :=
    (chiBoundP5Kite_mono hω).trans (by decide)
  exact (colorable_chiBoundP5Kite_of_p5KiteFree hG).mono hle

/-- Known small-`ω` bound (Section 1): every finite `(P_5, kite, K_5)`-free graph is
`6`-colorable. -/
theorem colorable_six_of_p5KiteFree_of_cliqueFree_five
    (hG : IsP5KiteFree G) (hK5 : G.CliqueFree 5) : G.Colorable 6 := by
  have hω : G.cliqueNum ≤ 4 := cliqueNum_le_of_cliqueFree (by decide) hK5
  have hle : chiBoundP5Kite G.cliqueNum ≤ 6 :=
    (chiBoundP5Kite_mono hω).trans (by decide)
  exact (colorable_chiBoundP5Kite_of_p5KiteFree hG).mono hle

/-- **Theorem**: every finite `(P_5, kite, K_6)`-free graph is
`7`-colorable. -/
theorem colorable_seven_of_p5KiteFree_of_cliqueFree_six
    (hG : IsP5KiteFree G) (hK6 : G.CliqueFree 6) : G.Colorable 7 := by
  have hω : G.cliqueNum ≤ 5 := cliqueNum_le_of_cliqueFree (by decide) hK6
  have hle : chiBoundP5Kite G.cliqueNum ≤ 7 :=
    (chiBoundP5Kite_mono hω).trans (by decide)
  exact (colorable_chiBoundP5Kite_of_p5KiteFree hG).mono hle

/-- **Theorem**: every finite `(P_5, kite, K_7)`-free graph is
`9`-colorable. -/
theorem colorable_nine_of_p5KiteFree_of_cliqueFree_seven
    (hG : IsP5KiteFree G) (hK7 : G.CliqueFree 7) : G.Colorable 9 := by
  have hω : G.cliqueNum ≤ 6 := cliqueNum_le_of_cliqueFree (by decide) hK7
  have hle : chiBoundP5Kite G.cliqueNum ≤ 9 :=
    (chiBoundP5Kite_mono hω).trans (by decide)
  exact (colorable_chiBoundP5Kite_of_p5KiteFree hG).mono hle

/-- **Theorem**: every finite `(P_5, kite)`-free graph `G` with
`ω(G) ≤ 6` satisfies `χ(G) ≤ ⌊3ω(G) / 2⌋`. -/
theorem chromaticNumber_le_three_halves_cliqueNum_of_p5KiteFree
    (hG : IsP5KiteFree G) (hω : G.cliqueNum ≤ 6) :
    G.chromaticNumber ≤ (((3 * G.cliqueNum) / 2 : ℕ) : ℕ∞) := by
  have h := chromaticNumber_le_chiBoundP5Kite_of_p5KiteFree hG
  rwa [chiBoundP5Kite_eq_three_halves hω] at h

/-- Colorability formulation of **Theorem**: every finite `(P_5, kite)`-free
graph `G` with `ω(G) ≤ 6` is `⌊3ω(G) / 2⌋`-colorable. -/
theorem colorable_three_halves_cliqueNum_of_p5KiteFree
    (hG : IsP5KiteFree G) (hω : G.cliqueNum ≤ 6) :
    G.Colorable ((3 * G.cliqueNum) / 2) :=
  chromaticNumber_le_iff_colorable.mp
    (chromaticNumber_le_three_halves_cliqueNum_of_p5KiteFree hG hω)

/-- **Corollary**: every finite `(P_5, kite)`-free graph `G` with
`ω(G) ≥ 5` satisfies `χ(G) ≤ 2ω(G) - 3`. -/
theorem chromaticNumber_le_two_mul_cliqueNum_sub_three_of_p5KiteFree
    (hG : IsP5KiteFree G) (hω : 5 ≤ G.cliqueNum) :
    G.chromaticNumber ≤ ((2 * G.cliqueNum - 3 : ℕ) : ℕ∞) := by
  have h := chromaticNumber_le_chiBoundP5Kite_of_p5KiteFree hG
  rwa [chiBoundP5Kite_eq_two_mul_sub_three hω] at h

/-- Colorability formulation of **Corollary**: every finite
`(P_5, kite)`-free graph `G` with `ω(G) ≥ 5` is `(2ω(G) - 3)`-colorable. -/
theorem colorable_two_mul_cliqueNum_sub_three_of_p5KiteFree
    (hG : IsP5KiteFree G) (hω : 5 ≤ G.cliqueNum) :
    G.Colorable (2 * G.cliqueNum - 3) :=
  chromaticNumber_le_iff_colorable.mp
    (chromaticNumber_le_two_mul_cliqueNum_sub_three_of_p5KiteFree hG hω)

/-- Partial verification of Conjecture `\label{con:bound}` (`P5KiteChiBoundConjecture`):
every finite `(P_5, kite)`-free graph `H` with `ω(H) ≤ 6` satisfies
`χ(H) ≤ ⌊3 * ω(H) / 2⌋`. -/
theorem p5KiteChiBoundConjecture_holds_for_cliqueNum_le_six
    (W : Type*) [Finite W] (H : SimpleGraph W)
    (hP5 : H.IsInducedSubgraphFree (pathGraph 5))
    (hKite : H.IsInducedSubgraphFree kiteGraphP4) (hω : H.cliqueNum ≤ 6) :
    H.chromaticNumber ≤ (((3 * H.cliqueNum) / 2 : ℕ) : ℕ∞) :=
  chromaticNumber_le_three_halves_cliqueNum_of_p5KiteFree
    ((isP5KiteFree_iff H).mpr ⟨hP5, hKite⟩) hω

end P5KiteMainTheorems

end Papers.arxiv_2204_08631
