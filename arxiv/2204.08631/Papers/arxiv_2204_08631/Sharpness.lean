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

public import Papers.arxiv_2204_08631.Defs
public import PaperLib.Combinatorics.HereditaryGraph.P5Kite

/-!
# Tightness Constructions and Intended-Domain Non-Vacuity

Formalizes the sharpness constructions `\overline{n C_5}` and `\overline{n C_5} \vee K_1` from
Section 1 (Abstract and p. 3) of `arXiv:2204.08631v1` (*Coloring
($P_5$, kite)-free graphs*, Huang–Ju–Karthick):

- For every `t : ℕ`, there exists a finite `(2K_2, K_3 + K_1, C_5 + K_1)`-free (hence
  `(P_5, kite)`-free) graph `G` with `ω(G) = t` and `χ(G) = ⌊3t / 2⌋`, proving optimality of
  the conjectured bound `⌊3ω / 2⌋`.
- Tightness of the `K_6`-free `7`-coloring bound via
  `\overline{2 C_5} \vee K_1` (`ω = 5`, `χ = 7`, not `6`-colorable).
- Tightness of the `K_7`-free `9`-coloring bound via `\overline{3 C_5}`
  (`ω = 6`, `χ = 9`, not `8`-colorable).
- Joint-hypothesis non-vacuity checks on non-degenerate finite `(P_5, kite)`-free and
  `(2K_2, K_3 + K_1, C_5 + K_1)`-free graphs containing an induced `C_5`.

## Main declarations

- `Papers.arxiv_2204_08631.exists_isReducedP5KiteFree_cliqueNum_eq_chromaticNumber_eq`
- `Papers.arxiv_2204_08631.exists_isP5KiteFree_cliqueNum_eq_chromaticNumber_eq`
- `Papers.arxiv_2204_08631.optimal_chiBindingFunction_p5Kite_ge`
- `Papers.arxiv_2204_08631.tightness_p5Kite_cliqueFree_six`
- `Papers.arxiv_2204_08631.tightness_p5Kite_cliqueFree_seven`
- `Papers.arxiv_2204_08631.nonvacuous_reducedP5KiteFree_hasC5_cliqueFree_six`

## Source correspondence

- `main.tex`, Abstract (ll. 87–90) and Section 1 (l. 171).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_08631

open SimpleGraph

section SharpnessAndNonVacuity

private lemma cliqueFree_of_cliqueNum_lt {V : Type*} [Finite V] {G : SimpleGraph V} {t : ℕ}
    (hω : G.cliqueNum < t) : G.CliqueFree t := by
  intro s hs
  have hle := hs.isClique.card_le_cliqueNum
  rw [hs.card_eq] at hle
  omega

private lemma not_colorable_of_lt_chromaticNumber {V : Type*} {G : SimpleGraph V} {c : ℕ}
    (hχ : (c : ℕ∞) < G.chromaticNumber) : ¬ G.Colorable c := by
  intro hc
  have hle := chromaticNumber_le_iff_colorable.mpr hc
  exact not_le_of_gt hχ hle

/-- For every `t : ℕ`, there exists a finite `(2K_2, K_3 + K_1, C_5 + K_1)`-free graph `G` with
`ω(G) = t` and `χ(G) = ⌊3t / 2⌋` (using `\overline{n C_5}` for even `t = 2n` and
`\overline{n C_5} \vee K_1` for odd `t = 2n + 1`). -/
theorem exists_isReducedP5KiteFree_cliqueNum_eq_chromaticNumber_eq (t : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      IsReducedP5KiteFree G ∧ G.cliqueNum = t ∧ G.chromaticNumber = (((3 * t) / 2 : ℕ) : ℕ∞) := by
  rcases Nat.even_or_odd' t with ⟨n, rfl | rfl⟩
  · refine ⟨Fin n × Fin 5, inferInstance, complSumCycleFive n, ?_, ?_, ?_⟩
    · exact (isReducedP5KiteFree_iff_reducedP5KiteGraphClass _).mpr
        (reducedP5KiteGraphClass_complSumCycleFive n)
    · exact cliqueNum_complSumCycleFive n
    · rw [chromaticNumber_complSumCycleFive n]
      congr 1
      omega
  · refine ⟨(Fin n × Fin 5) ⊕ Unit, inferInstance,
      (complSumCycleFive n).join (⊤ : SimpleGraph Unit), ?_, ?_, ?_⟩
    · exact (isReducedP5KiteFree_iff_reducedP5KiteGraphClass _).mpr
        (reducedP5KiteGraphClass_complSumCycleFiveJoinUnit n)
    · exact cliqueNum_complSumCycleFiveJoinUnit n
    · rw [chromaticNumber_complSumCycleFiveJoinUnit n]
      congr 1
      omega

/-- For every `t : ℕ`, there exists a finite `(P_5, kite)`-free graph `G` with `ω(G) = t` and
`χ(G) = ⌊3t / 2⌋`. -/
theorem exists_isP5KiteFree_cliqueNum_eq_chromaticNumber_eq (t : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      IsP5KiteFree G ∧ G.cliqueNum = t ∧ G.chromaticNumber = (((3 * t) / 2 : ℕ) : ℕ∞) := by
  obtain ⟨V, inst, G, hRed, hω, hχ⟩ :=
    exists_isReducedP5KiteFree_cliqueNum_eq_chromaticNumber_eq t
  exact ⟨V, inst, G, isReducedP5KiteFree_imp_isP5KiteFree hRed, hω, hχ⟩

/-- Lower-bound optimality for Conjecture `\label{con:bound}`: any $\chi$-binding function `g` for
the class of `(P_5, kite)`-free graphs (or for `reducedP5KiteGraphClass`) must satisfy
`⌊3t / 2⌋ ≤ g t` for all `t : ℕ`. -/
theorem optimal_chiBindingFunction_p5Kite_ge {g : ℕ → ℕ}
    (hg : IsChiBindingFunction p5KiteGraphClass g) (t : ℕ) :
    (3 * t) / 2 ≤ g t := by
  obtain ⟨V, _, G, hP5K, hω, hχ⟩ := exists_isP5KiteFree_cliqueNum_eq_chromaticNumber_eq t
  have hmem : p5KiteGraphClass G := (isP5KiteFree_iff_p5KiteGraphClass G).mp hP5K
  have hle := hg.chromaticNumber_le hmem
  rw [hω, hχ] at hle
  exact Nat.cast_le.mp hle

/-- Tightness of the `K_6`-free `7`-coloring bound:
`\overline{2 C_5} \vee K_1` is finite, `(2K_2, K_3 + K_1, C_5 + K_1)`-free, `(P_5, kite)`-free,
and `K_6`-free (`ω = 5`), yet has `χ = 7` and is not `6`-colorable. -/
theorem tightness_p5Kite_cliqueFree_six :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      IsReducedP5KiteFree G ∧ IsP5KiteFree G ∧ G.CliqueFree 6 ∧
      G.cliqueNum = 5 ∧ G.chromaticNumber = 7 ∧ ¬ G.Colorable 6 := by
  let G := (complSumCycleFive 2).join (⊤ : SimpleGraph Unit)
  have hRed : IsReducedP5KiteFree G :=
    (isReducedP5KiteFree_iff_reducedP5KiteGraphClass G).mpr
      (reducedP5KiteGraphClass_complSumCycleFiveJoinUnit 2)
  have hω : G.cliqueNum = 5 := cliqueNum_complSumCycleFiveJoinUnit 2
  have hχ : G.chromaticNumber = 7 := by
    dsimp only [G]
    rw [chromaticNumber_complSumCycleFiveJoinUnit 2]
    norm_num
  refine ⟨_, inferInstance, G, hRed, isReducedP5KiteFree_imp_isP5KiteFree hRed,
    cliqueFree_of_cliqueNum_lt (by omega), hω, hχ,
    not_colorable_of_lt_chromaticNumber (by rw [hχ]; decide)⟩

/-- Tightness of the `K_7`-free `9`-coloring bound:
`\overline{3 C_5}` is finite, `(2K_2, K_3 + K_1, C_5 + K_1)`-free, `(P_5, kite)`-free, and
`K_7`-free (`ω = 6`), yet has `χ = 9` and is not `8`-colorable. -/
theorem tightness_p5Kite_cliqueFree_seven :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      IsReducedP5KiteFree G ∧ IsP5KiteFree G ∧ G.CliqueFree 7 ∧
      G.cliqueNum = 6 ∧ G.chromaticNumber = 9 ∧ ¬ G.Colorable 8 := by
  let G := complSumCycleFive 3
  have hRed : IsReducedP5KiteFree G :=
    (isReducedP5KiteFree_iff_reducedP5KiteGraphClass G).mpr
      (reducedP5KiteGraphClass_complSumCycleFive 3)
  have hω : G.cliqueNum = 6 := cliqueNum_complSumCycleFive 3
  have hχ : G.chromaticNumber = 9 := by
    simpa using chromaticNumber_complSumCycleFive 3
  refine ⟨_, inferInstance, G, hRed, isReducedP5KiteFree_imp_isP5KiteFree hRed,
    cliqueFree_of_cliqueNum_lt (by omega), hω, hχ,
    not_colorable_of_lt_chromaticNumber (by rw [hχ]; decide)⟩

/-- Non-vacuity witness for the main `C_5`-containing hypothesis bundle:
`\overline{2 C_5}` is a non-degenerate finite `(2K_2, K_3 + K_1, C_5 + K_1, K_6)`-free graph with
`ω = 4`, `χ = 6`, and an induced `C_5`. -/
theorem nonvacuous_reducedP5KiteFree_hasC5_cliqueFree_six :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      IsReducedP5KiteFree G ∧ G.CliqueFree 6 ∧ Nonempty (cycleGraph 5 ↪g G) ∧
      G.cliqueNum = 4 ∧ G.chromaticNumber = 6 := by
  let G := complSumCycleFive 2
  have hRed : IsReducedP5KiteFree G :=
    (isReducedP5KiteFree_iff_reducedP5KiteGraphClass G).mpr
      (reducedP5KiteGraphClass_complSumCycleFive 2)
  have hω : G.cliqueNum = 4 := cliqueNum_complSumCycleFive 2
  have hχ : G.chromaticNumber = 6 := by
    simpa using chromaticNumber_complSumCycleFive 2
  have hc5 : Nonempty (cycleGraph 5 ↪g G) := by
    refine ⟨cycleGraphFiveEmbedding (G := G)
      (v₀ := ((0 : Fin 2), (0 : Fin 5))) (v₁ := (0, 2)) (v₂ := (0, 4))
      (v₃ := (0, 1)) (v₄ := (0, 3))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> decide
  exact ⟨_, inferInstance, G, hRed, cliqueFree_of_cliqueNum_lt (by omega), hc5, hω, hχ⟩

end SharpnessAndNonVacuity

end Papers.arxiv_2204_08631
